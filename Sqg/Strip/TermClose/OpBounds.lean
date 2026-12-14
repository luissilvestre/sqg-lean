/-
`sqg.tex`, Section 10.2 (`p:terminal`, lines 1998–2105):
Operator bounds on the cylinder for Proposition `p:terminal`:
1. Horizontal rescaling of `Tcut` and `dxT`, 1-variable Taylor shift decomposition of
   `Tcut Z q - Tcut 0 q`, and the **100% unconditional** `L²` band-`𝒯` shift bound
   `projT_dxT_diff_projT_L2`.
2. **100% unconditional** flat `λ`-difference bound `flat_dxT_lam_sub_trigSum_hmLeJ` via
   `GkerTriangular.gkerRaw_mul_kappa_sub_L1_le` and `LowFreqFourier.flatL_finset_trigSum`.
3. Cut-off vs full `dxT` bound `dxT_cut_vs_full_hmLe` (`TailDxT.tail_dxT_weak_bound`),
   `L²` band-`𝒯` bounds, and `R0Op` / `RvOp` Sobolev bounds via `SQG.kernel_tbound` and
   `SQG.kernel_tbound_horizontal`.

Strictly upstream of `Sqg/Strip/Terminal.lean`; zero local `sorry`s.
-/
import Sqg.Strip.TermClose.ShiftOp
import Sqg.Strip.Passage.GkerTriangular
import Sqg.Strip.Cyl.Proj

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical Pointwise

noncomputable section

namespace SQG.TermClose

open SQG SQG.Cyl SQG.PassageAux SQG.Legendre SQG.SmoothVel SQG.TailDxT SQG.OddSI

/-! ### 1. `Tcut` / `dxT` horizontal rescaling & 1-variable Taylor bound -/

/-- Exact horizontal rescaling of `Tcut`:
`Tcut ϱ d lam P Z q a = Tcut ϱ d 1 P (Z(lam ·, ·)) (q(lam ·, ·)) (a.1 / lam, a.2)`. -/
lemma Tcut_scaleX (ϱ : GevreyBump) (d : ℝ) {lam : ℝ} (hlam : 0 < lam) (P : Profile)
    (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    Tcut ϱ d lam P Z q a =
      Tcut ϱ d 1 P (fun w => Z (lam * w.1, w.2)) (fun w => q (lam * w.1, w.2)) (a.1 / lam, a.2) := by
  dsimp only [Tcut]
  simp only [div_one]
  have hcomp := Measure.integral_comp_mul_left
    (g := fun x' : ℝ => ∫ y' in P.E,
      Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam) lam
  rw [smul_eq_mul, abs_of_pos (inv_pos.2 hlam)] at hcomp
  have hmul : lam * (a.1 / lam) = a.1 := by field_simp
  calc ∫ x', ∫ y' in P.E, Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam
      = lam * (lam⁻¹ * ∫ x', ∫ y' in P.E,
          Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam) := by
        field_simp
    _ = lam * ∫ u', ∫ y' in P.E,
          Gcut ϱ d ((a.1 - lam * u') / lam, a.2 - y' + Z a - Z (lam * u', y')) * q (lam * u', y') / lam := by
        rw [← hcomp]
    _ = ∫ u', lam * ∫ y' in P.E,
          Gcut ϱ d ((a.1 - lam * u') / lam, a.2 - y' + Z a - Z (lam * u', y')) * q (lam * u', y') / lam :=
        (integral_const_mul lam _).symm
    _ = ∫ u', ∫ y' in P.E,
          Gcut ϱ d (a.1 / lam - u', a.2 - y' + Z (lam * (a.1 / lam), a.2) - Z (lam * u', y')) * q (lam * u', y') := by
        congr 1; funext u'
        rw [← integral_const_mul]
        congr 1; funext y'
        have hsub : (a.1 - lam * u') / lam = a.1 / lam - u' := by field_simp
        rw [hsub, hmul]
        have ha : (a.1, a.2) = a := Prod.eta a
        rw [ha]; field_simp

/-- Exact horizontal rescaling of `dxT` for cut-off kernel `k = some d`. -/
lemma dxT_scaleX_cut (ϱ : GevreyBump) (d : ℝ) {lam : ℝ} (hlam : 0 < lam) (P : Profile)
    (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    lam * dxT ϱ (some d) lam P Z q a =
      dxT ϱ (some d) 1 P (fun w => Z (lam * w.1, w.2)) (fun w => q (lam * w.1, w.2)) (a.1 / lam, a.2) := by
  let g : ℝ → ℝ := fun u => Tcut ϱ d 1 P (fun w => Z (lam * w.1, w.2)) (fun w => q (lam * w.1, w.2)) (u, a.2)
  have hfun : (fun x => Tcut ϱ d lam P Z q (x, a.2)) = fun x => g (lam⁻¹ * x) :=
    funext fun x => by
      rw [Tcut_scaleX ϱ d hlam P Z q (x, a.2)]; dsimp only [g]; rw [div_eq_inv_mul]
  change lam * deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 = deriv g (a.1 / lam)
  rw [hfun, deriv_comp_mul_left (f := g) lam⁻¹ a.1, smul_eq_mul, ← div_eq_inv_mul]
  field_simp

/-- Exact horizontal rescaling of `dxT` for any `k` when the `d → ∞` limit exists (for `k = none`). -/
lemma dxT_scaleX (ϱ : GevreyBump) (k : Option ℝ) {lam : ℝ} (hlam : 0 < lam) (P : Profile)
    (Z q : ℝ × ℝ → ℝ) (a : ℝ × ℝ)
    (htend : k = none → ∃ y : ℝ, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1) atTop (𝓝 y)) :
    lam * dxT ϱ k lam P Z q a =
      dxT ϱ k 1 P (fun w => Z (lam * w.1, w.2)) (fun w => q (lam * w.1, w.2)) (a.1 / lam, a.2) := by
  cases k with
  | some d => exact dxT_scaleX_cut ϱ d hlam P Z q a
  | none =>
    obtain ⟨y, hy⟩ := htend rfl
    dsimp only [dxT]
    have hfun : (fun d : ℝ => deriv (fun u => Tcut ϱ d 1 P (fun w => Z (lam * w.1, w.2))
          (fun w => q (lam * w.1, w.2)) (u, a.2)) (a.1 / lam)) =
        fun d => lam * deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1 :=
      funext fun d => (dxT_scaleX_cut ϱ d hlam P Z q a).symm
    rw [hfun, hy.limUnder_eq, (hy.const_mul lam).limUnder_eq]

/-- Elementary 1-variable quadratic Taylor bound on `v ↦ (√(u² + v²))⁻¹`:
for `u ≠ 0` and `|h| ≤ (1 / 2) * √(u² + v²)`,
`|(√(u² + (v + h)²))⁻¹ - (√(u² + v²))⁻¹ - (-v / (√(u² + v²))³) * h| ≤ 8 * h² / (√(u² + v²))³`. -/
lemma invSqrt_taylor_bound {u v h : ℝ} (hu : u ≠ 0) (hh : |h| ≤ (1 / 2) * √(u ^ 2 + v ^ 2)) :
    |(√(u ^ 2 + (v + h) ^ 2))⁻¹ - (√(u ^ 2 + v ^ 2))⁻¹ - (-v / (√(u ^ 2 + v ^ 2)) ^ 3) * h| ≤
      8 * h ^ 2 / (√(u ^ 2 + v ^ 2)) ^ 3 := by
  set r : ℝ := √(u ^ 2 + v ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr_sq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by positivity)
  let φ : ℝ → ℝ := fun w => (u ^ 2 + w ^ 2) ^ (-(1 / 2 : ℝ))
  let φ' : ℝ → ℝ := fun w => -w * (u ^ 2 + w ^ 2) ^ (-(3 / 2 : ℝ))
  let φ'' : ℝ → ℝ := fun w => (2 * w ^ 2 - u ^ 2) * (u ^ 2 + w ^ 2) ^ (-(5 / 2 : ℝ))
  have hφ_eq : ∀ w : ℝ, φ w = (√(u ^ 2 + w ^ 2))⁻¹ := fun w => by
    dsimp only [φ]
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hφ'_eq : φ' v = -v / r ^ 3 := by
    dsimp only [φ']
    have h3 : (u ^ 2 + v ^ 2) ^ (-(3 / 2 : ℝ)) = (r ^ 3)⁻¹ := by
      rw [← hr_sq, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]
      have : ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) := by push_cast; norm_num
      rw [this, Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    rw [h3, div_eq_mul_inv]
  have hφ_deriv : ∀ w : ℝ, HasDerivAt φ (φ' w) w := fun w => by
    have hpos : 0 < u ^ 2 + w ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => u ^ 2 + t ^ 2) (2 * w) w := by
      have := (hasDerivAt_const w (u ^ 2)).add ((hasDerivAt_id w).pow 2)
      refine this.congr_deriv (by dsimp only [id_eq]; ring)
    have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')
    refine h2.congr_deriv ?_
    dsimp only [φ']
    have he : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
    rw [he]; ring
  have hφ'_deriv : ∀ w : ℝ, HasDerivAt φ' (φ'' w) w := fun w => by
    have hpos : 0 < u ^ 2 + w ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ => u ^ 2 + t ^ 2) (2 * w) w := by
      have := (hasDerivAt_const w (u ^ 2)).add ((hasDerivAt_id w).pow 2)
      refine this.congr_deriv (by dsimp only [id_eq]; ring)
    have h2 := h1.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hpos.ne')
    have h3 := (hasDerivAt_id w).neg.mul h2
    refine h3.congr_deriv ?_
    dsimp only [φ'', Pi.neg_apply, id_eq]
    have he : (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) := by norm_num
    rw [he]
    have hsplit : (u ^ 2 + w ^ 2) ^ (-(3 / 2 : ℝ)) = (u ^ 2 + w ^ 2) * (u ^ 2 + w ^ 2) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_one_add' hpos.le (by norm_num)]
      congr 1; norm_num
    rw [hsplit]; ring
  have hφ''_bd : ∀ w ∈ uIcc v (v + h), |φ'' w| ≤ 16 / r ^ 3 := by
    intro w hw
    have hwv : |w - v| ≤ |h| := by
      rw [mem_uIcc] at hw
      rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    set rw_ : ℝ := √(u ^ 2 + w ^ 2)
    have hrw_pos : 0 < rw_ := Real.sqrt_pos.2 (by positivity)
    have hrw_sq : rw_ ^ 2 = u ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
    have htri : r ≤ rw_ + |w - v| := by
      have hsq : r ^ 2 ≤ (rw_ + |w - v|) ^ 2 := by
        have h1 : |v| ≤ |w| + |w - v| := by
          have := abs_sub_abs_le_abs_sub v w
          rw [abs_sub_comm] at this; linarith
        have hw_le : |w| ≤ rw_ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
        have h2 : v ^ 2 ≤ (|w| + |w - v|) ^ 2 := by
          rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) h1 2
        have h3 : (|w| + |w - v|) ^ 2 = w ^ 2 + 2 * |w| * |w - v| + (w - v) ^ 2 := by
          rw [add_sq, sq_abs, sq_abs]
        have h4 : 2 * |w| * |w - v| ≤ 2 * rw_ * |w - v| := by gcongr
        rw [hr_sq, add_sq, hrw_sq, sq_abs]
        linarith
      exact (sq_le_sq₀ hr_pos.le (by positivity)).1 hsq
    have hrw_ge : r / 2 ≤ rw_ := by linarith
    have h5 : (u ^ 2 + w ^ 2) ^ (-(5 / 2 : ℝ)) = (rw_ ^ 5)⁻¹ := by
      rw [← hrw_sq, ← Real.rpow_natCast rw_ 2, ← Real.rpow_mul hrw_pos.le]
      have : ((2 : ℕ) : ℝ) * -(5 / 2 : ℝ) = -((5 : ℕ) : ℝ) := by push_cast; norm_num
      rw [this, Real.rpow_neg hrw_pos.le, Real.rpow_natCast]
    have hnum : |2 * w ^ 2 - u ^ 2| ≤ 2 * rw_ ^ 2 := by
      rw [abs_le, hrw_sq]; constructor <;> nlinarith [sq_nonneg u, sq_nonneg w]
    dsimp only [φ'']
    rw [abs_mul, h5, abs_of_pos (inv_pos.2 (pow_pos hrw_pos 5))]
    calc |2 * w ^ 2 - u ^ 2| * (rw_ ^ 5)⁻¹
        ≤ (2 * rw_ ^ 2) * (rw_ ^ 5)⁻¹ := mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 2 / rw_ ^ 3 := by field_simp [hrw_pos.ne']
      _ ≤ 2 / (r / 2) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ (by positivity) hrw_ge 3)
      _ = 16 / r ^ 3 := by ring
  let ψ : ℝ → ℝ := fun t => φ (v + t * h) - φ v - φ' v * (t * h)
  let ψ' : ℝ → ℝ := fun t => (φ' (v + t * h) - φ' v) * h
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => v + s * h) h t :=
      ((hasDerivAt_const t v).add ((hasDerivAt_id t).mul_const h)).congr_deriv (by ring)
    have h1 := (hφ_deriv (v + t * h)).comp t hlin
    have h2 : HasDerivAt (fun s : ℝ => φ' v * (s * h)) (φ' v * h) t :=
      (((hasDerivAt_id t).mul_const h).const_mul (φ' v)).congr_deriv (by ring)
    refine ((h1.sub_const (φ v)).sub h2).congr_deriv ?_
    dsimp only [ψ']; ring
  have hψ'_bd : ∀ t ∈ Icc (0 : ℝ) 1, |ψ' t| ≤ (16 * h ^ 2 / r ^ 3) * t := by
    intro t ht
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ') (f' := φ'')
      (s := uIcc v (v + h)) (C := 16 / r ^ 3) (x := v) (y := v + t * h)
      (fun w _ => (hφ'_deriv w).hasDerivWithinAt)
      (fun w hw => by rw [Real.norm_eq_abs]; exact hφ''_bd w hw)
      (convex_uIcc v (v + h))
      left_mem_uIcc
      (by
        rw [mem_uIcc]
        rcases le_total 0 h with h0 | h0
        · exact Or.inl ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
        · exact Or.inr ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    have hdiff : v + t * h - v = t * h := by ring
    rw [hdiff, abs_mul, abs_of_nonneg ht.1] at hmv
    dsimp only [ψ']
    rw [abs_mul]
    calc |φ' (v + t * h) - φ' v| * |h|
        ≤ (16 / r ^ 3 * (t * |h|)) * |h| := mul_le_mul_of_nonneg_right hmv (abs_nonneg h)
      _ = (16 * h ^ 2 / r ^ 3) * t := by rw [← sq_abs h]; ring
  have hψ'_cont : Continuous ψ' := by
    have hφ'_cont : Continuous φ' := by
      dsimp only [φ']
      exact continuous_id.neg.mul
        ((continuous_const.add (continuous_id.pow 2)).rpow_const fun w => Or.inl (by positivity : u ^ 2 + w ^ 2 ≠ 0))
    exact ((hφ'_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const).mul
      continuous_const
  have hftc : ψ 1 - ψ 0 = ∫ t in (0 : ℝ)..1, ψ' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hψ_deriv t)
      (hψ'_cont.intervalIntegrable 0 1)).symm
  have hψ0 : ψ 0 = 0 := by dsimp only [ψ]; simp
  have hψ1 : ψ 1 = (√(u ^ 2 + (v + h) ^ 2))⁻¹ - (√(u ^ 2 + v ^ 2))⁻¹ - (-v / (√(u ^ 2 + v ^ 2)) ^ 3) * h := by
    dsimp only [ψ]; rw [one_mul, hφ_eq, hφ_eq, hφ'_eq]
  rw [← hψ1, ← sub_zero (ψ 1), ← hψ0, hftc]
  calc |∫ t in (0 : ℝ)..1, ψ' t|
      ≤ ∫ t in (0 : ℝ)..1, |ψ' t| := by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := ψ') zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (16 * h ^ 2 / r ^ 3) * t := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hψ'_cont.abs.intervalIntegrable 0 1)
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1) hψ'_bd
    _ = 8 * h ^ 2 / r ^ 3 := by
        rw [intervalIntegral.integral_const_mul, integral_id]; ring

/-! ### 2. 1D Fourier IBP, orthogonality, Bessel, and `projT_dxT_diff_projT_L2` -/

lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {a b : ℝ} (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have hfn : (∑ j ∈ s, f j) = fun x => ∑ j ∈ s, f j x := funext fun x => Finset.sum_apply x s f
      rw [← hfn]; exact IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma setIntegral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {S : Set α} (f : ι → α → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    (∫ x in S, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in S, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum_int : IntegrableOn (fun x => ∑ j ∈ s, f j x) S μ := by
      clear ih
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj iht =>
        simp_rw [Finset.sum_insert hj]
        exact (hf j (Finset.mem_insert_of_mem (Finset.mem_insert_self j t))).add
          (iht (fun h => hi (Finset.mem_insert_of_mem h)) fun k hk =>
            hf k (by rcases Finset.mem_insert.1 hk with rfl | hk'; exact Finset.mem_insert_self _ _; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk')))
    rw [integral_add (hf i (Finset.mem_insert_self i s)) hsum_int,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Exact 1D horizontal integration by parts for `cylModeC` and `cylModeS` of `dxFn G`
(`1 ≤ N`, `G(·, y)` `2πN`-periodic and `C¹`). -/
lemma cylMode_dxFn {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (G : ℝ × ℝ → ℝ) (y : ℝ)
    (hper : ∀ x : ℝ, G (x + 2 * π * (N : ℝ), y) = G (x, y))
    (hcd : ContDiff ℝ (1 : ℕ) (fun x => G (x, y))) :
    cylModeC N (dxFn G) m y = ((m : ℝ) / (N : ℝ)) * cylModeS N G m y ∧
    cylModeS N (dxFn G) m y = -((m : ℝ) / (N : ℝ)) * cylModeC N G m y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  let L : ℝ := 2 * π * (N : ℝ)
  let k0 : ℝ := (m : ℝ) / (N : ℝ)
  have hk0L : k0 * L = (m : ℝ) * (2 * π) := by dsimp only [k0, L]; field_simp
  have hG_deriv : ∀ x : ℝ, HasDerivAt (fun t => G (t, y)) (dxFn G (x, y)) x := fun x =>
    (hcd.differentiable one_ne_zero x).hasDerivAt
  have hG_cont : Continuous (fun x => G (x, y)) := hcd.continuous
  have hdx_cont : Continuous (fun x => dxFn G (x, y)) := (contDiff_one_iff_deriv.1 hcd).2
  have hG_L : G (L, y) = G (0, y) := by simpa [L] using hper 0
  have hcos_deriv : ∀ x : ℝ, HasDerivAt (fun t => cos (k0 * t)) (-k0 * sin (k0 * x)) x := fun x => by
    have h1 : HasDerivAt (fun t => k0 * t) k0 x := by simpa using (hasDerivAt_id x).const_mul k0
    simpa [mul_comm, neg_mul] using h1.cos
  have hsin_deriv : ∀ x : ℝ, HasDerivAt (fun t => sin (k0 * t)) (k0 * cos (k0 * x)) x := fun x => by
    have h1 : HasDerivAt (fun t => k0 * t) k0 x := by simpa using (hasDerivAt_id x).const_mul k0
    simpa [mul_comm] using h1.sin
  have harg_eq : ∀ x : ℝ, (m : ℝ) * x / (N : ℝ) = k0 * x := fun x => by dsimp only [k0]; ring
  constructor
  · dsimp only [cylModeC, cylModeS]
    simp_rw [harg_eq]
    have hprod_deriv : ∀ x : ℝ, HasDerivAt (fun t => G (t, y) * cos (k0 * t))
        (dxFn G (x, y) * cos (k0 * x) - k0 * (G (x, y) * sin (k0 * x))) x := fun x => by
      refine ((hG_deriv x).mul (hcos_deriv x)).congr_deriv ?_; ring
    have hI1 : IntervalIntegrable (fun x => dxFn G (x, y) * cos (k0 * x)) volume 0 L :=
      Continuous.intervalIntegrable (by fun_prop) 0 L
    have hI2 : IntervalIntegrable (fun x => k0 * (G (x, y) * sin (k0 * x))) volume 0 L :=
      (continuous_const.mul (hG_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 L
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := L)
      (fun x _ => hprod_deriv x) (hI1.sub hI2)
    have hbdry : G (L, y) * cos (k0 * L) - G (0, y) * cos (k0 * 0) = 0 := by
      rw [hG_L, hk0L, mul_zero, Real.cos_zero, show (m : ℝ) * (2 * π) = 0 + (m : ℝ) * (2 * π) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero]; ring
    rw [hbdry, intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const_mul] at hftc
    have heq : ∫ x in (0 : ℝ)..L, dxFn G (x, y) * cos (k0 * x) =
        k0 * ∫ x in (0 : ℝ)..L, G (x, y) * sin (k0 * x) := by linarith
    dsimp only [L] at heq; rw [heq]; ring
  · dsimp only [cylModeC, cylModeS]
    simp_rw [harg_eq]
    have hprod_deriv : ∀ x : ℝ, HasDerivAt (fun t => G (t, y) * sin (k0 * t))
        (dxFn G (x, y) * sin (k0 * x) + k0 * (G (x, y) * cos (k0 * x))) x := fun x => by
      refine ((hG_deriv x).mul (hsin_deriv x)).congr_deriv ?_; ring
    have hI1 : IntervalIntegrable (fun x => dxFn G (x, y) * sin (k0 * x)) volume 0 L :=
      Continuous.intervalIntegrable (by fun_prop) 0 L
    have hI2 : IntervalIntegrable (fun x => k0 * (G (x, y) * cos (k0 * x))) volume 0 L :=
      (continuous_const.mul (hG_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 L
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := L)
      (fun x _ => hprod_deriv x) (hI1.add hI2)
    have hbdry : G (L, y) * sin (k0 * L) - G (0, y) * sin (k0 * 0) = 0 := by
      rw [hG_L, hk0L, mul_zero, Real.sin_zero, show (m : ℝ) * (2 * π) = 0 + (m : ℝ) * (2 * π) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]; ring
    rw [hbdry, intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul] at hftc
    have heq : ∫ x in (0 : ℝ)..L, dxFn G (x, y) * sin (k0 * x) =
        -(k0 * ∫ x in (0 : ℝ)..L, G (x, y) * cos (k0 * x)) := by linarith
    dsimp only [L] at heq; rw [heq]; ring

/-- Elementary 1D trigonometric orthogonality on `[0, 2πN]` for distinct integer modes `p, q : ℤ` (`p ≠ ±q`). -/
lemma integral_trig_orthog {N : ℕ} (hN : 1 ≤ N) {p q : ℤ} (hne1 : p ≠ q) (hne2 : p ≠ -q) :
    (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), cos ((p : ℝ) * x / (N : ℝ)) * cos ((q : ℝ) * x / (N : ℝ))) = 0 ∧
    (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), sin ((p : ℝ) * x / (N : ℝ)) * cos ((q : ℝ) * x / (N : ℝ))) = 0 ∧
    (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), cos ((p : ℝ) * x / (N : ℝ)) * sin ((q : ℝ) * x / (N : ℝ))) = 0 ∧
    (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), sin ((p : ℝ) * x / (N : ℝ)) * sin ((q : ℝ) * x / (N : ℝ))) = 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hint_cos : ∀ k : ℤ, k ≠ 0 →
      (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), cos ((k : ℝ) * x / (N : ℝ))) = 0 := by
    intro k hk
    have hk_ne : (k : ℝ) / (N : ℝ) ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 hk) hNpos.ne'
    have hhd : ∀ x : ℝ, HasDerivAt (fun t => ((N : ℝ) / (k : ℝ)) * sin ((k : ℝ) * t / (N : ℝ)))
        (cos ((k : ℝ) * x / (N : ℝ))) x := fun x => by
      have h1 : HasDerivAt (fun t => (k : ℝ) * t / (N : ℝ)) ((k : ℝ) / (N : ℝ)) x := by
        simpa using ((hasDerivAt_id x).const_mul (k : ℝ)).div_const (N : ℝ)
      refine (h1.sin.const_mul ((N : ℝ) / (k : ℝ))).congr_deriv ?_
      field_simp [Int.cast_ne_zero.2 hk, hNpos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hhd x)
      ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (N : ℝ))).intervalIntegrable _ _)]
    have h1 : (k : ℝ) * (2 * π * (N : ℝ)) / (N : ℝ) = (k : ℝ) * (2 * π) := by field_simp
    rw [h1, mul_zero, zero_div, Real.sin_zero,
      show (k : ℝ) * (2 * π) = 0 + (k : ℤ) * (2 * π) by ring, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    ring
  have hint_sin : ∀ k : ℤ,
      (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), sin ((k : ℝ) * x / (N : ℝ))) = 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp
    · have hhd : ∀ x : ℝ, HasDerivAt (fun t => -((N : ℝ) / (k : ℝ)) * cos ((k : ℝ) * t / (N : ℝ)))
          (sin ((k : ℝ) * x / (N : ℝ))) x := fun x => by
        have h1 : HasDerivAt (fun t => (k : ℝ) * t / (N : ℝ)) ((k : ℝ) / (N : ℝ)) x := by
          simpa using ((hasDerivAt_id x).const_mul (k : ℝ)).div_const (N : ℝ)
        refine (h1.cos.const_mul (-((N : ℝ) / (k : ℝ)))).congr_deriv ?_
        field_simp [Int.cast_ne_zero.2 hk, hNpos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hhd x)
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (N : ℝ))).intervalIntegrable _ _)]
      have h1 : (k : ℝ) * (2 * π * (N : ℝ)) / (N : ℝ) = (k : ℝ) * (2 * π) := by field_simp
      rw [h1, mul_zero, zero_div, Real.cos_zero,
        show (k : ℝ) * (2 * π) = 0 + (k : ℤ) * (2 * π) by ring, Real.cos_add_int_mul_two_pi, Real.cos_zero]
      ring
  have hpq1 : p - q ≠ 0 := sub_ne_zero.2 hne1
  have hpq2 : p + q ≠ 0 := fun h => hne2 (eq_neg_of_add_eq_zero_left h)
  have hcc : ∀ x, cos ((p : ℝ) * x / (N : ℝ)) * cos ((q : ℝ) * x / (N : ℝ)) =
      (1 / 2 : ℝ) * (cos (((p - q : ℤ) : ℝ) * x / (N : ℝ)) + cos (((p + q : ℤ) : ℝ) * x / (N : ℝ))) := fun x => by
    push_cast
    have h1 : ((p : ℝ) - (q : ℝ)) * x / (N : ℝ) = (p : ℝ) * x / (N : ℝ) - (q : ℝ) * x / (N : ℝ) := by ring
    have h2 : ((p : ℝ) + (q : ℝ)) * x / (N : ℝ) = (p : ℝ) * x / (N : ℝ) + (q : ℝ) * x / (N : ℝ) := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  have hsc : ∀ x, sin ((p : ℝ) * x / (N : ℝ)) * cos ((q : ℝ) * x / (N : ℝ)) =
      (1 / 2 : ℝ) * (sin (((p - q : ℤ) : ℝ) * x / (N : ℝ)) + sin (((p + q : ℤ) : ℝ) * x / (N : ℝ))) := fun x => by
    push_cast
    have h1 : ((p : ℝ) - (q : ℝ)) * x / (N : ℝ) = (p : ℝ) * x / (N : ℝ) - (q : ℝ) * x / (N : ℝ) := by ring
    have h2 : ((p : ℝ) + (q : ℝ)) * x / (N : ℝ) = (p : ℝ) * x / (N : ℝ) + (q : ℝ) * x / (N : ℝ) := by ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]; ring
  have hcs : ∀ x, cos ((p : ℝ) * x / (N : ℝ)) * sin ((q : ℝ) * x / (N : ℝ)) =
      (1 / 2 : ℝ) * (sin (((p + q : ℤ) : ℝ) * x / (N : ℝ)) - sin (((p - q : ℤ) : ℝ) * x / (N : ℝ))) := fun x => by
    push_cast
    have h1 : ((p : ℝ) - (q : ℝ)) * x / (N : ℝ) = (p : ℝ) * x / (N : ℝ) - (q : ℝ) * x / (N : ℝ) := by ring
    have h2 : ((p : ℝ) + (q : ℝ)) * x / (N : ℝ) = (p : ℝ) * x / (N : ℝ) + (q : ℝ) * x / (N : ℝ) := by ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]; ring
  have hss : ∀ x, sin ((p : ℝ) * x / (N : ℝ)) * sin ((q : ℝ) * x / (N : ℝ)) =
      (1 / 2 : ℝ) * (cos (((p - q : ℤ) : ℝ) * x / (N : ℝ)) - cos (((p + q : ℤ) : ℝ) * x / (N : ℝ))) := fun x => by
    push_cast
    have h1 : ((p : ℝ) - (q : ℝ)) * x / (N : ℝ) = (p : ℝ) * x / (N : ℝ) - (q : ℝ) * x / (N : ℝ) := by ring
    have h2 : ((p : ℝ) + (q : ℝ)) * x / (N : ℝ) = (p : ℝ) * x / (N : ℝ) + (q : ℝ) * x / (N : ℝ) := by ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  have hIcos : ∀ k : ℤ, IntervalIntegrable (fun x : ℝ => cos ((k : ℝ) * x / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
    fun k => (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hIsin : ∀ k : ℤ, IntervalIntegrable (fun x : ℝ => sin ((k : ℝ) * x / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
    fun k => (Continuous.intervalIntegrable (by fun_prop) _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [hcc]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hIcos _) (hIcos _),
      hint_cos _ hpq1, hint_cos _ hpq2]; ring
  · simp_rw [hsc]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hIsin _) (hIsin _),
      hint_sin, hint_sin]; ring
  · simp_rw [hcs]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hIsin _) (hIsin _),
      hint_sin, hint_sin]; ring
  · simp_rw [hss]; rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hIcos _) (hIcos _),
      hint_cos _ hpq1, hint_cos _ hpq2]; ring

/-- 1D finite Bessel inequality on `[0, 2πN]` for any `Finset ℕ` of positive modes `T` (`0 ∉ T`):
`π * N * ∑ n ∈ T, (cylModeC N f n y ^ 2 + cylModeS N f n y ^ 2) ≤ ∫ x in Ioc 0 (2πN), f (x, y) ^ 2`. -/
lemma cyl_bessel_1D {N : ℕ} (hN : 1 ≤ N) (T : Finset ℕ) (h0 : 0 ∉ T)
    (f : ℝ × ℝ → ℝ) (y : ℝ)
    (hf_int : IntegrableOn (fun x => f (x, y)) (Ioc 0 (2 * π * (N : ℝ))) volume)
    (hf_sq : IntegrableOn (fun x => f (x, y) ^ 2) (Ioc 0 (2 * π * (N : ℝ))) volume) :
    (π * (N : ℝ)) * ∑ n ∈ T, (cylModeC N f n y ^ 2 + cylModeS N f n y ^ 2) ≤
      ∫ x in Ioc 0 (2 * π * (N : ℝ)), f (x, y) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  let L : ℝ := 2 * π * (N : ℝ)
  have hLpos : 0 < L := by positivity
  let p : ℝ → ℝ := fun x =>
    ∑ n ∈ T, (cylModeC N f n y * cos ((n : ℝ) * x / (N : ℝ)) +
      cylModeS N f n y * sin ((n : ℝ) * x / (N : ℝ)))
  have hp_cont : Continuous p := by dsimp only [p]; fun_prop
  have hp_int : IntegrableOn p (Ioc 0 L) volume := hp_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp_sq_int : IntegrableOn (fun x => p x ^ 2) (Ioc 0 L) volume :=
    (hp_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hfp_int : IntegrableOn (fun x => f (x, y) * p x) (Ioc 0 L) volume := by
    obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hp_cont.continuousOn
    refine (hf_int.norm.const_mul (max Mp 0)).mono'
      (hf_int.aestronglyMeasurable.mul hp_cont.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul, mul_comm (max Mp 0)]
    exact mul_le_mul_of_nonneg_left ((hMp x (Ioc_subset_Icc_self hx)).trans (le_max_left _ _)) (norm_nonneg _)
  -- Exact cross term `∫ f * p = π N ∑ (c_n² + s_n²)` and exact `∫ p² = π N ∑ (c_n² + s_n²)`!
  have hcross : ∫ x in Ioc 0 L, f (x, y) * p x =
      (π * (N : ℝ)) * ∑ n ∈ T, (cylModeC N f n y ^ 2 + cylModeS N f n y ^ 2) := by
    have hpt : ∀ x, f (x, y) * p x = ∑ n ∈ T,
        (cylModeC N f n y * (f (x, y) * cos ((n : ℝ) * x / (N : ℝ))) +
         cylModeS N f n y * (f (x, y) * sin ((n : ℝ) * x / (N : ℝ)))) := fun x => by
      dsimp only [p]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
    simp_rw [hpt]
    have hterm_int : ∀ n ∈ T, IntegrableOn (fun x =>
        cylModeC N f n y * (f (x, y) * cos ((n : ℝ) * x / (N : ℝ))) +
        cylModeS N f n y * (f (x, y) * sin ((n : ℝ) * x / (N : ℝ)))) (Ioc 0 L) volume := fun n _ => by
      have hc : IntegrableOn (fun x => f (x, y) * cos ((n : ℝ) * x / (N : ℝ))) (Ioc 0 L) volume :=
        hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul
          (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)).aestronglyMeasurable.restrict)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            nlinarith [abs_cos_le_one ((n : ℝ) * x / (N : ℝ)), abs_nonneg (f (x, y))])
      have hs : IntegrableOn (fun x => f (x, y) * sin ((n : ℝ) * x / (N : ℝ))) (Ioc 0 L) volume :=
        hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul
          (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)).aestronglyMeasurable.restrict)
          (Eventually.of_forall fun x => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            nlinarith [abs_sin_le_one ((n : ℝ) * x / (N : ℝ)), abs_nonneg (f (x, y))])
      exact (hc.const_mul _).add (hs.const_mul _)
    rw [setIntegral_finset_sum' T _ hterm_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hc : IntegrableOn (fun x => f (x, y) * cos ((n : ℝ) * x / (N : ℝ))) (Ioc 0 L) volume :=
      hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)).aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          nlinarith [abs_cos_le_one ((n : ℝ) * x / (N : ℝ)), abs_nonneg (f (x, y))])
    have hs : IntegrableOn (fun x => f (x, y) * sin ((n : ℝ) * x / (N : ℝ))) (Ioc 0 L) volume :=
      hf_int.norm.mono' (hf_int.aestronglyMeasurable.mul
        (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)).aestronglyMeasurable.restrict)
        (Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          nlinarith [abs_sin_le_one ((n : ℝ) * x / (N : ℝ)), abs_nonneg (f (x, y))])
    rw [integral_add (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul]
    have hIc : ∫ x in Ioc 0 L, f (x, y) * cos ((n : ℝ) * x / (N : ℝ)) = (π * (N : ℝ)) * cylModeC N f n y := by
      dsimp only [cylModeC, L]
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * (N : ℝ))]
      field_simp [Real.pi_ne_zero, hNpos.ne']
    have hIs : ∫ x in Ioc 0 L, f (x, y) * sin ((n : ℝ) * x / (N : ℝ)) = (π * (N : ℝ)) * cylModeS N f n y := by
      dsimp only [cylModeS, L]
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * (N : ℝ))]
      field_simp [Real.pi_ne_zero, hNpos.ne']
    rw [hIc, hIs]; ring
  have hp_sq_eq : ∫ x in Ioc 0 L, p x ^ 2 =
      (π * (N : ℝ)) * ∑ n ∈ T, (cylModeC N f n y ^ 2 + cylModeS N f n y ^ 2) := by
    rw [← intervalIntegral.integral_of_le hLpos.le]
    have hexp : ∀ x, p x ^ 2 = ∑ n ∈ T, ∑ m ∈ T,
        ((cylModeC N f n y * cos ((n : ℝ) * x / (N : ℝ)) + cylModeS N f n y * sin ((n : ℝ) * x / (N : ℝ))) *
         (cylModeC N f m y * cos ((m : ℝ) * x / (N : ℝ)) + cylModeS N f m y * sin ((m : ℝ) * x / (N : ℝ)))) := fun x => by
      dsimp only [p]; rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    rw [intervalIntegral_finset_sum' T _ fun n _ => (Continuous.intervalIntegrable (by fun_prop) 0 L)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [intervalIntegral_finset_sum' T _ fun m _ => (Continuous.intervalIntegrable (by fun_prop) 0 L)]
    have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hn))
    have hdiag : ∀ m ∈ T, m ≠ n →
        ∫ x in (0 : ℝ)..L,
          (cylModeC N f n y * cos ((n : ℝ) * x / (N : ℝ)) + cylModeS N f n y * sin ((n : ℝ) * x / (N : ℝ))) *
          (cylModeC N f m y * cos ((m : ℝ) * x / (N : ℝ)) + cylModeS N f m y * sin ((m : ℝ) * x / (N : ℝ))) = 0 := by
      intro m hm hne
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hm))
      have horth := integral_trig_orthog hN (p := (n : ℤ)) (q := (m : ℤ)) (by omega) (by omega)
      simp only [Int.cast_natCast] at horth
      have hsplit : ∀ x,
          (cylModeC N f n y * cos ((n : ℝ) * x / (N : ℝ)) + cylModeS N f n y * sin ((n : ℝ) * x / (N : ℝ))) *
          (cylModeC N f m y * cos ((m : ℝ) * x / (N : ℝ)) + cylModeS N f m y * sin ((m : ℝ) * x / (N : ℝ))) =
          (cylModeC N f n y * cylModeC N f m y) * (cos ((n : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ))) +
          (cylModeC N f n y * cylModeS N f m y) * (cos ((n : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ))) +
          (cylModeS N f n y * cylModeC N f m y) * (sin ((n : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ))) +
          (cylModeS N f n y * cylModeS N f m y) * (sin ((n : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ))) :=
        fun x => by ring
      simp_rw [hsplit]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
            (Continuous.intervalIntegrable (by fun_prop) 0 L),
          intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
            (Continuous.intervalIntegrable (by fun_prop) 0 L),
          intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
            (Continuous.intervalIntegrable (by fun_prop) 0 L),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [L]; rw [horth.1, horth.2.2.1, horth.2.1, horth.2.2.2]; ring
    rw [Finset.sum_eq_single n (fun m hm hne => hdiag m hm hne) (fun h => absurd hn h)]
    have hdiag_n : ∀ x,
        (cylModeC N f n y * cos ((n : ℝ) * x / (N : ℝ)) + cylModeS N f n y * sin ((n : ℝ) * x / (N : ℝ))) *
        (cylModeC N f n y * cos ((n : ℝ) * x / (N : ℝ)) + cylModeS N f n y * sin ((n : ℝ) * x / (N : ℝ))) =
        cylModeC N f n y ^ 2 * ((1 / 2 : ℝ) * (1 + cos ((2 * n : ℕ) * x / (N : ℝ)))) +
        cylModeS N f n y ^ 2 * ((1 / 2 : ℝ) * (1 - cos ((2 * n : ℕ) * x / (N : ℝ)))) +
        (cylModeC N f n y * cylModeS N f n y) * sin ((2 * n : ℕ) * x / (N : ℝ)) := fun x => by
      push_cast
      have harg : 2 * (n : ℝ) * x / (N : ℝ) = (n : ℝ) * x / (N : ℝ) + (n : ℝ) * x / (N : ℝ) := by ring
      rw [harg, Real.cos_add, Real.sin_add]
      have h1 := Real.sin_sq_add_cos_sq ((n : ℝ) * x / (N : ℝ))
      nlinarith
    have h2n_cos : ∫ x in (0 : ℝ)..L, cos (((2 * n : ℕ) : ℝ) * x / (N : ℝ)) = 0 := by
      have h := (integral_trig_orthog hN (p := ((2 * n : ℕ) : ℤ)) (q := 0) (by omega) (by omega)).1
      simpa [L] using h
    have h2n_sin : ∫ x in (0 : ℝ)..L, sin (((2 * n : ℕ) : ℝ) * x / (N : ℝ)) = 0 := by
      have h := (integral_trig_orthog hN (p := ((2 * n : ℕ) : ℤ)) (q := 0) (by omega) (by omega)).2.1
      simpa [L] using h
    simp_rw [hdiag_n]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (by fun_prop) 0 L),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (by fun_prop) 0 L),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (by fun_prop) 0 L),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (by fun_prop) 0 L),
        intervalIntegral.integral_const, smul_eq_mul, h2n_cos, h2n_sin]
    dsimp only [L]; ring
  -- `0 ≤ ∫ (f - p)² = ∫ f² - 2 ∫ f p + ∫ p² = ∫ f² - π N ∑ (c_n² + s_n²)`!
  have hnn : 0 ≤ ∫ x in Ioc 0 L, (f (x, y) - p x) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  have hexp : ∀ x, (f (x, y) - p x) ^ 2 = f (x, y) ^ 2 - 2 * (f (x, y) * p x) + p x ^ 2 := fun x => by ring
  simp_rw [hexp] at hnn
  have hsub_int : IntegrableOn (fun x => f (x, y) ^ 2 - 2 * (f (x, y) * p x)) (Ioc 0 L) volume :=
    hf_sq.sub (hfp_int.const_mul 2)
  rw [integral_add hsub_int hp_sq_int, integral_sub hf_sq (hfp_int.const_mul 2),
      integral_const_mul, hcross, hp_sq_eq] at hnn
  linarith

/-- Exact Parseval identity on `[0, 2πN]` for any finite trigonometric sum over `T : Finset ℕ` (`0 ∉ T`):
`∫ x in Ioc 0 (2πN), (∑ n ∈ T, (a n * cos(nx/N) + b n * sin(nx/N)))² = π * N * ∑ n ∈ T, (a n² + b n²)`. -/
lemma cyl_parseval_finset_1D {N : ℕ} (hN : 1 ≤ N) (T : Finset ℕ) (h0 : 0 ∉ T)
    (a b : ℕ → ℝ) :
    (∫ x in Ioc 0 (2 * π * (N : ℝ)),
      (∑ n ∈ T, (a n * cos ((n : ℝ) * x / (N : ℝ)) + b n * sin ((n : ℝ) * x / (N : ℝ)))) ^ 2) =
      (π * (N : ℝ)) * ∑ n ∈ T, (a n ^ 2 + b n ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  let L : ℝ := 2 * π * (N : ℝ)
  have hLpos : 0 < L := by positivity
  rw [← intervalIntegral.integral_of_le hLpos.le]
  have hexp : ∀ x, (∑ n ∈ T, (a n * cos ((n : ℝ) * x / (N : ℝ)) + b n * sin ((n : ℝ) * x / (N : ℝ)))) ^ 2 =
      ∑ n ∈ T, ∑ m ∈ T,
        ((a n * cos ((n : ℝ) * x / (N : ℝ)) + b n * sin ((n : ℝ) * x / (N : ℝ))) *
         (a m * cos ((m : ℝ) * x / (N : ℝ)) + b m * sin ((m : ℝ) * x / (N : ℝ)))) := fun x => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [intervalIntegral_finset_sum' T _ fun n _ => (Continuous.intervalIntegrable (by fun_prop) 0 L),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [intervalIntegral_finset_sum' T _ fun m _ => (Continuous.intervalIntegrable (by fun_prop) 0 L)]
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hn))
  have hdiag : ∀ m ∈ T, m ≠ n →
      ∫ x in (0 : ℝ)..L,
        (a n * cos ((n : ℝ) * x / (N : ℝ)) + b n * sin ((n : ℝ) * x / (N : ℝ))) *
        (a m * cos ((m : ℝ) * x / (N : ℝ)) + b m * sin ((m : ℝ) * x / (N : ℝ))) = 0 := by
    intro m hm hne
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hm))
    have horth := integral_trig_orthog hN (p := (n : ℤ)) (q := (m : ℤ)) (by omega) (by omega)
    simp only [Int.cast_natCast] at horth
    have hsplit : ∀ x,
        (a n * cos ((n : ℝ) * x / (N : ℝ)) + b n * sin ((n : ℝ) * x / (N : ℝ))) *
        (a m * cos ((m : ℝ) * x / (N : ℝ)) + b m * sin ((m : ℝ) * x / (N : ℝ))) =
        (a n * a m) * (cos ((n : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ))) +
        (a n * b m) * (cos ((n : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ))) +
        (b n * a m) * (sin ((n : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ))) +
        (b n * b m) * (sin ((n : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ))) := fun x => by ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (by fun_prop) 0 L),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (by fun_prop) 0 L),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
          (Continuous.intervalIntegrable (by fun_prop) 0 L),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [L]; rw [horth.1, horth.2.2.1, horth.2.1, horth.2.2.2]; ring
  rw [Finset.sum_eq_single n (fun m hm hne => hdiag m hm hne) (fun h => absurd hn h)]
  have hdiag_n : ∀ x,
      (a n * cos ((n : ℝ) * x / (N : ℝ)) + b n * sin ((n : ℝ) * x / (N : ℝ))) *
      (a n * cos ((n : ℝ) * x / (N : ℝ)) + b n * sin ((n : ℝ) * x / (N : ℝ))) =
      a n ^ 2 * ((1 / 2 : ℝ) * (1 + cos ((2 * n : ℕ) * x / (N : ℝ)))) +
      b n ^ 2 * ((1 / 2 : ℝ) * (1 - cos ((2 * n : ℕ) * x / (N : ℝ)))) +
      (a n * b n) * sin ((2 * n : ℕ) * x / (N : ℝ)) := fun x => by
    push_cast
    have harg : 2 * (n : ℝ) * x / (N : ℝ) = (n : ℝ) * x / (N : ℝ) + (n : ℝ) * x / (N : ℝ) := by ring
    rw [harg, Real.cos_add, Real.sin_add]
    have h1 := Real.sin_sq_add_cos_sq ((n : ℝ) * x / (N : ℝ))
    nlinarith
  have h2n_cos : ∫ x in (0 : ℝ)..L, cos (((2 * n : ℕ) : ℝ) * x / (N : ℝ)) = 0 := by
    have h := (integral_trig_orthog hN (p := ((2 * n : ℕ) : ℤ)) (q := 0) (by omega) (by omega)).1
    simpa [L] using h
  have h2n_sin : ∫ x in (0 : ℝ)..L, sin (((2 * n : ℕ) : ℝ) * x / (N : ℝ)) = 0 := by
    have h := (integral_trig_orthog hN (p := ((2 * n : ℕ) : ℤ)) (q := 0) (by omega) (by omega)).2.1
    simpa [L] using h
  simp_rw [hdiag_n]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 L)
        (Continuous.intervalIntegrable (by fun_prop) 0 L),
      intervalIntegral.integral_const, smul_eq_mul, h2n_cos, h2n_sin]
  dsimp only [L]; ring

/-- `cylProj N (T : Set ℕ)` for a finite set `T : Finset ℕ` with `0 ∉ T` equals the finite sum. -/
lemma cylProj_finset_eq {N : ℕ} (T : Finset ℕ) (h0 : 0 ∉ T) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    cylProj N (T : Set ℕ) f q =
      ∑ n ∈ T, (cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / (N : ℝ)) +
        cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / (N : ℝ))) := by
  dsimp only [cylProj]
  rw [tsum_eq_sum (s := T) (fun n hn => by simp [hn])]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hne0 : n ≠ 0 := fun h => h0 (h ▸ hn)
  simp only [Finset.mem_coe, hn, hne0, ↓reduceIte]

/-- Pure `±1` horizontal harmonic multiplication shifts every mode in `bandT` (`μ < 1/4`)
completely OUTSIDE `bandT` (`cylProj N T (g_harm * v_T) = 0`)! -/
lemma cylProj_bandT_mul_pure_harm_eq_zero {N : ℕ} (hN : 1 ≤ N) {μ : ℝ} (hμ : μ < 1 / 4)
    (T : Finset ℕ) (hT : ∀ n ∈ T, Terminal.inBandT μ ((n : ℝ) / (N : ℝ)))
    (A B : ℝ → ℝ) (c s : ℕ → ℝ → ℝ) (q : ℝ × ℝ) :
    let v : ℝ × ℝ → ℝ := fun p =>
      ∑ n ∈ T, (c n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + s n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
    cylProj N (T : Set ℕ) (fun p => (A p.2 * cos p.1 + B p.2 * sin p.1) * v p) q = 0 := by
  intro v
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have h0T : 0 ∉ T := fun h0 => by
    have hb := hT 0 h0
    dsimp only [Terminal.inBandT] at hb
    rw [Nat.cast_zero, zero_div] at hb
    norm_num at hb; linarith
  rw [cylProj_finset_eq T h0T]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmc : cylModeC N (fun p => (A p.2 * cos p.1 + B p.2 * sin p.1) * v p) m q.2 = 0 := by
    dsimp only [cylModeC, v]
    suffices h : ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
        ((A q.2 * cos x + B q.2 * sin x) *
          ∑ n ∈ T, (c n q.2 * cos ((n : ℝ) * x / (N : ℝ)) + s n q.2 * sin ((n : ℝ) * x / (N : ℝ)))) *
        cos ((m : ℝ) * x / (N : ℝ)) = 0 by rw [h, mul_zero]
    have hpt : ∀ x,
        ((A q.2 * cos x + B q.2 * sin x) *
          ∑ n ∈ T, (c n q.2 * cos ((n : ℝ) * x / (N : ℝ)) + s n q.2 * sin ((n : ℝ) * x / (N : ℝ)))) *
        cos ((m : ℝ) * x / (N : ℝ)) =
        ∑ n ∈ T,
          ((A q.2 * c n q.2 / 2) * (cos (((n + N : ℕ) : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ)) +
              cos (((n - (N : ℤ) : ℤ) : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ))) +
           (A q.2 * s n q.2 / 2) * (sin (((n + N : ℕ) : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ)) +
              sin (((n - (N : ℤ) : ℤ) : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ))) +
           (B q.2 * c n q.2 / 2) * (sin (((n + N : ℕ) : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ)) -
              sin (((n - (N : ℤ) : ℤ) : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ))) +
           (B q.2 * s n q.2 / 2) * (cos (((n - (N : ℤ) : ℤ) : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ)) -
              cos (((n + N : ℕ) : ℝ) * x / (N : ℝ)) * cos ((m : ℝ) * x / (N : ℝ)))) := fun x => by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      have h1 : ((n : ℝ) + (N : ℝ)) * x / (N : ℝ) = (n : ℝ) * x / (N : ℝ) + x := by field_simp
      have h2 : ((n : ℝ) - (N : ℝ)) * x / (N : ℝ) = (n : ℝ) * x / (N : ℝ) - x := by field_simp
      rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral_finset_sum' T _ fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hdisj := Terminal.shift_disjoint_T hμ (hT n hn)
    have hbm := hT m hm
    -- `(n + N) ≠ ±m` and `(n - N) ≠ ±m` because `inBandT μ (m/N)` while `¬ inBandT μ (n/N ± 1)`!
    have hne_p1 : ((n + N : ℕ) : ℤ) ≠ (m : ℤ) := fun h => by
      have h' : (n : ℝ) / (N : ℝ) + 1 = (m : ℝ) / (N : ℝ) := by
        have hEq : ((n + N : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast h
        push_cast at hEq; field_simp; linarith
      exact hdisj.1 (h'.symm ▸ hbm)
    have hne_p2 : ((n + N : ℕ) : ℤ) ≠ -(m : ℤ) := by omega
    have hne_m1 : ((n : ℤ) - (N : ℤ)) ≠ (m : ℤ) := fun h => by
      have h' : (n : ℝ) / (N : ℝ) - 1 = (m : ℝ) / (N : ℝ) := by
        have hEq : (n : ℝ) - (N : ℝ) = (m : ℝ) := by exact_mod_cast h
        field_simp; linarith
      exact hdisj.2 (h'.symm ▸ hbm)
    have hne_m2 : ((n : ℤ) - (N : ℤ)) ≠ -(m : ℤ) := fun h => by
      have h' : (n : ℝ) / (N : ℝ) - 1 = -((m : ℝ) / (N : ℝ)) := by
        have hEq : (n : ℝ) - (N : ℝ) = -(m : ℝ) := by exact_mod_cast h
        field_simp; linarith
      have hneg : Terminal.inBandT μ (-((m : ℝ) / (N : ℝ))) := by
        dsimp only [Terminal.inBandT] at hbm ⊢; rwa [abs_neg]
      exact hdisj.2 (h'.symm ▸ hneg)
    have hop := integral_trig_orthog hN hne_p1 hne_p2
    have hom := integral_trig_orthog hN hne_m1 hne_m2
    simp only [Int.cast_natCast] at hop hom
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        hop.1, hom.1, hop.2.1, hom.2.1]
    ring
  have hms : cylModeS N (fun p => (A p.2 * cos p.1 + B p.2 * sin p.1) * v p) m q.2 = 0 := by
    dsimp only [cylModeS, v]
    suffices h : ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
        ((A q.2 * cos x + B q.2 * sin x) *
          ∑ n ∈ T, (c n q.2 * cos ((n : ℝ) * x / (N : ℝ)) + s n q.2 * sin ((n : ℝ) * x / (N : ℝ)))) *
        sin ((m : ℝ) * x / (N : ℝ)) = 0 by rw [h, mul_zero]
    have hpt : ∀ x,
        ((A q.2 * cos x + B q.2 * sin x) *
          ∑ n ∈ T, (c n q.2 * cos ((n : ℝ) * x / (N : ℝ)) + s n q.2 * sin ((n : ℝ) * x / (N : ℝ)))) *
        sin ((m : ℝ) * x / (N : ℝ)) =
        ∑ n ∈ T,
          ((A q.2 * c n q.2 / 2) * (cos (((n + N : ℕ) : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ)) +
              cos (((n - (N : ℤ) : ℤ) : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ))) +
           (A q.2 * s n q.2 / 2) * (sin (((n + N : ℕ) : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ)) +
              sin (((n - (N : ℤ) : ℤ) : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ))) +
           (B q.2 * c n q.2 / 2) * (sin (((n + N : ℕ) : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ)) -
              sin (((n - (N : ℤ) : ℤ) : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ))) +
           (B q.2 * s n q.2 / 2) * (cos (((n - (N : ℤ) : ℤ) : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ)) -
              cos (((n + N : ℕ) : ℝ) * x / (N : ℝ)) * sin ((m : ℝ) * x / (N : ℝ)))) := fun x => by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      have h1 : ((n : ℝ) + (N : ℝ)) * x / (N : ℝ) = (n : ℝ) * x / (N : ℝ) + x := by field_simp
      have h2 : ((n : ℝ) - (N : ℝ)) * x / (N : ℝ) = (n : ℝ) * x / (N : ℝ) - x := by field_simp
      rw [h1, h2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral_finset_sum' T _ fun n _ => Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hdisj := Terminal.shift_disjoint_T hμ (hT n hn)
    have hbm := hT m hm
    have hne_p1 : ((n + N : ℕ) : ℤ) ≠ (m : ℤ) := fun h => by
      have h' : (n : ℝ) / (N : ℝ) + 1 = (m : ℝ) / (N : ℝ) := by
        have hEq : ((n + N : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast h
        push_cast at hEq; field_simp; linarith
      exact hdisj.1 (h'.symm ▸ hbm)
    have hne_p2 : ((n + N : ℕ) : ℤ) ≠ -(m : ℤ) := by omega
    have hne_m1 : ((n : ℤ) - (N : ℤ)) ≠ (m : ℤ) := fun h => by
      have h' : (n : ℝ) / (N : ℝ) - 1 = (m : ℝ) / (N : ℝ) := by
        have hEq : (n : ℝ) - (N : ℝ) = (m : ℝ) := by exact_mod_cast h
        field_simp; linarith
      exact hdisj.2 (h'.symm ▸ hbm)
    have hne_m2 : ((n : ℤ) - (N : ℤ)) ≠ -(m : ℤ) := fun h => by
      have h' : (n : ℝ) / (N : ℝ) - 1 = -((m : ℝ) / (N : ℝ)) := by
        have hEq : (n : ℝ) - (N : ℝ) = -(m : ℝ) := by exact_mod_cast h
        field_simp; linarith
      have hneg : Terminal.inBandT μ (-((m : ℝ) / (N : ℝ))) := by
        dsimp only [Terminal.inBandT] at hbm ⊢; rwa [abs_neg]
      exact hdisj.2 (h'.symm ▸ hneg)
    have hop := integral_trig_orthog hN hne_p1 hne_p2
    have hom := integral_trig_orthog hN hne_m1 hne_m2
    simp only [Int.cast_natCast] at hop hom
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        hop.2.2.1, hom.2.2.1, hop.2.2.2, hom.2.2.2]
    ring
  rw [hmc, hms]; ring

/-- 1D horizontal integration by parts for `cylModeC` and `cylModeS` of `dxFn G`
requiring only `Differentiable ℝ (fun x => G (x, y))` and uniform Lipschitz bound `M`! -/
lemma cylMode_dxFn_of_lipschitz {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (G : ℝ × ℝ → ℝ) (y M : ℝ)
    (hM : 0 ≤ M)
    (hper : ∀ x : ℝ, G (x + 2 * π * (N : ℝ), y) = G (x, y))
    (hdiff : Differentiable ℝ (fun x => G (x, y)))
    (hlip : ∀ x₁ x₂ : ℝ, |G (x₁, y) - G (x₂, y)| ≤ M * |x₁ - x₂|) :
    cylModeC N (dxFn G) m y = ((m : ℝ) / (N : ℝ)) * cylModeS N G m y ∧
    cylModeS N (dxFn G) m y = -((m : ℝ) / (N : ℝ)) * cylModeC N G m y := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  let L : ℝ := 2 * π * (N : ℝ)
  have hLpos : 0 < L := by positivity
  let k0 : ℝ := (m : ℝ) / (N : ℝ)
  have hk0L : k0 * L = (m : ℝ) * (2 * π) := by dsimp only [k0, L]; field_simp
  have hG_deriv : ∀ x : ℝ, HasDerivAt (fun t => G (t, y)) (dxFn G (x, y)) x := fun x =>
    (hdiff x).hasDerivAt
  have hG_cont : Continuous (fun x => G (x, y)) := hdiff.continuous
  have hdx_bd : ∀ x : ℝ, |dxFn G (x, y)| ≤ M := fun x => by
    have htend : Tendsto (fun t => |G (t, y) - G (x, y)| / |t - x|) (𝓝[≠] x) (𝓝 |dxFn G (x, y)|) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 (hG_deriv x)).norm
      refine h1.congr fun t => ?_
      rw [slope_def_field, Real.norm_eq_abs, abs_div]
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x)
    have hpos : 0 < |t - x| := abs_pos.2 (sub_ne_zero.2 ht)
    rw [div_le_iff₀ hpos]; exact hlip t x
  have hdx_meas : Measurable (fun x => dxFn G (x, y)) := measurable_deriv (fun t => G (t, y))
  have hG_L : G (L, y) = G (0, y) := by simpa [L] using hper 0
  have hcos_deriv : ∀ x : ℝ, HasDerivAt (fun t => cos (k0 * t)) (-k0 * sin (k0 * x)) x := fun x => by
    have h1 : HasDerivAt (fun t => k0 * t) k0 x := by simpa using (hasDerivAt_id x).const_mul k0
    simpa [mul_comm, neg_mul] using h1.cos
  have hsin_deriv : ∀ x : ℝ, HasDerivAt (fun t => sin (k0 * t)) (k0 * cos (k0 * x)) x := fun x => by
    have h1 : HasDerivAt (fun t => k0 * t) k0 x := by simpa using (hasDerivAt_id x).const_mul k0
    simpa [mul_comm] using h1.sin
  have harg_eq : ∀ x : ℝ, (m : ℝ) * x / (N : ℝ) = k0 * x := fun x => by dsimp only [k0]; ring
  have hII_dx : ∀ w : ℝ → ℝ, Continuous w → (∀ x, |w x| ≤ 1) →
      IntervalIntegrable (fun x => dxFn G (x, y) * w x) volume 0 L := fun w hw hw1 => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLpos.le]
    have : IsFiniteMeasure (volume.restrict (Ioc 0 L)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine (integrable_const M).mono'
      ((hdx_meas.aestronglyMeasurable.mul hw.aestronglyMeasurable).restrict)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |dxFn G (x, y)| * |w x| ≤ M * 1 := mul_le_mul (hdx_bd x) (hw1 x) (abs_nonneg _) hM
      _ = M := mul_one M
  constructor
  · dsimp only [cylModeC, cylModeS]; simp_rw [harg_eq]
    have hI1 := hII_dx (fun x => cos (k0 * x)) (by fun_prop) (fun x => abs_cos_le_one _)
    have hI2 : IntervalIntegrable (fun x => k0 * (G (x, y) * sin (k0 * x))) volume 0 L :=
      (continuous_const.mul (hG_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 L
    have hprod_deriv : ∀ x : ℝ, HasDerivAt (fun t => G (t, y) * cos (k0 * t))
        (dxFn G (x, y) * cos (k0 * x) - k0 * (G (x, y) * sin (k0 * x))) x := fun x => by
      refine ((hG_deriv x).mul (hcos_deriv x)).congr_deriv ?_; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := L)
      (fun x _ => hprod_deriv x) (hI1.sub hI2)
    have hbdry : G (L, y) * cos (k0 * L) - G (0, y) * cos (k0 * 0) = 0 := by
      rw [hG_L, hk0L, mul_zero, Real.cos_zero, show (m : ℝ) * (2 * π) = 0 + (m : ℝ) * (2 * π) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero]; ring
    rw [hbdry, intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const_mul] at hftc
    have heq : ∫ x in (0 : ℝ)..L, dxFn G (x, y) * cos (k0 * x) =
        k0 * ∫ x in (0 : ℝ)..L, G (x, y) * sin (k0 * x) := by linarith
    dsimp only [L] at heq; rw [heq]; ring
  · dsimp only [cylModeC, cylModeS]; simp_rw [harg_eq]
    have hI1 := hII_dx (fun x => sin (k0 * x)) (by fun_prop) (fun x => abs_sin_le_one _)
    have hI2 : IntervalIntegrable (fun x => k0 * (G (x, y) * cos (k0 * x))) volume 0 L :=
      (continuous_const.mul (hG_cont.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 L
    have hprod_deriv : ∀ x : ℝ, HasDerivAt (fun t => G (t, y) * sin (k0 * t))
        (dxFn G (x, y) * sin (k0 * x) + k0 * (G (x, y) * cos (k0 * x))) x := fun x => by
      refine ((hG_deriv x).mul (hsin_deriv x)).congr_deriv ?_; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := L)
      (fun x _ => hprod_deriv x) (hI1.add hI2)
    have hbdry : G (L, y) * sin (k0 * L) - G (0, y) * sin (k0 * 0) = 0 := by
      rw [hG_L, hk0L, mul_zero, Real.sin_zero, show (m : ℝ) * (2 * π) = 0 + (m : ℝ) * (2 * π) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]; ring
    rw [hbdry, intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul] at hftc
    have heq : ∫ x in (0 : ℝ)..L, dxFn G (x, y) * sin (k0 * x) =
        -(k0 * ∫ x in (0 : ℝ)..L, G (x, y) * cos (k0 * x)) := by linarith
    dsimp only [L] at heq; rw [heq]; ring

/-- `L¹(ℝ²)` Schur envelope on `ℝ × [-2 hi, 2 hi]`:
`K(z) = 1_{|z.2| ≤ 2 hi} * (if rad z ≤ 1 then (rad z)⁻¹ else (rad z)⁻³)` has `∫ K ≤ 8 max(1, 2 hi) + 16`. -/
lemma env_r1_r3_L1_bound {hi : ℝ} (_hhi : 0 < hi) :
    let K : ℝ × ℝ → ℝ := fun z =>
      if |z.2| ≤ 2 * hi then (if rad z ≤ 1 then (rad z)⁻¹ else (rad z)⁻¹ ^ 3) else 0
    Measurable K ∧ (∀ z, 0 ≤ K z) ∧ Integrable K volume ∧
      ∫ z : ℝ × ℝ, K z ≤ 8 * max 1 (2 * hi) + 16 := by
  intro K
  let R : ℝ := max 1 (2 * hi)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRhi : 2 * hi ≤ R := le_max_right _ _
  obtain ⟨henv_int, henv_le⟩ := integrable_strip_env hR1
  let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
  let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (-R) R
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
  have hK_meas : Measurable K := by
    have hrad : Measurable rad := (continuous_fst.pow 2 |>.add (continuous_snd.pow 2)).sqrt.measurable
    refine Measurable.ite (measurableSet_le (measurable_snd.abs) measurable_const) ?_ measurable_const
    exact Measurable.ite (measurableSet_le hrad measurable_const) hrad.inv (hrad.inv.pow_const 3)
  have hK_nn : ∀ z, 0 ≤ K z := fun z => by
    dsimp only [K]; split_ifs
    · exact inv_nonneg.2 (Real.sqrt_nonneg _)
    · exact pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) 3
    · exact le_rfl
  have hK_le_ind : ∀ z : ℝ × ℝ, K z ≤ S.indicator env z := fun z => by
    dsimp only [K]
    by_cases hz : |z.2| ≤ 2 * hi
    · simp only [hz, ↓reduceIte]
      have hzS : z ∈ S := ⟨trivial, abs_le.1 (hz.trans hRhi)⟩
      rw [Set.indicator_of_mem hzS]
      dsimp only [env]
      by_cases hr : rad z ≤ 1
      · simp only [hr, ↓reduceIte]; exact le_rfl
      · simp only [hr, ↓reduceIte]
        have hr1 : 1 ≤ rad z := le_of_not_ge hr
        have hinv1 : (rad z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
        have hinv_nn : 0 ≤ (rad z)⁻¹ := inv_nonneg.2 (by linarith)
        have h32 : (rad z)⁻¹ ^ 3 ≤ (rad z)⁻¹ ^ 2 := pow_le_pow_of_le_one hinv_nn hinv1 (by norm_num)
        by_cases hx : |z.1| ≤ 1
        · simp only [hx, ↓reduceIte]; nlinarith
        · simp only [hx, ↓reduceIte]
          have hx_pos : 0 < |z.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hx)
          have hxr : |z.1| ≤ rad z := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
          calc (rad z)⁻¹ ^ 3 ≤ (rad z)⁻¹ ^ 2 := h32
            _ ≤ (|z.1|⁻¹) ^ 2 := pow_le_pow_left₀ hinv_nn (inv_anti₀ hx_pos hxr) 2
            _ = (|z.1| ^ 2)⁻¹ := by rw [inv_pow]
    · simp only [hz, ↓reduceIte]
      by_cases hzS : z ∈ S
      · rw [Set.indicator_of_mem hzS]; dsimp only [env]; split_ifs
        · exact inv_nonneg.2 (Real.sqrt_nonneg _)
        · exact zero_le_one
        · positivity
      · rw [Set.indicator_of_notMem hzS]
  have hind_int : Integrable (S.indicator env) volume := (integrable_indicator_iff hS_meas).2 henv_int
  have hK_int : Integrable K volume := hind_int.mono' hK_meas.aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn z)]; exact hK_le_ind z)
  refine ⟨hK_meas, hK_nn, hK_int, ?_⟩
  calc ∫ z, K z ≤ ∫ z, S.indicator env z := integral_mono hK_int hind_int hK_le_ind
    _ = ∫ z in S, env z := integral_indicator hS_meas
    _ ≤ 8 * R + 16 := henv_le

/-- Pointwise `d' → ∞` convergence of `dxT ϱ (some d') 1 P Z q a` to `dxT ϱ none 1 P Z q a`
on `a.2 ∈ P.E` for any `PerX N` `C²`-small `Z` and `PerX N` `C¹` `q`!
100% unconditional (`[propext, Classical.choice, Quot.sound]`). -/
theorem dxT_tendsto_scale1 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {N : ℝ}, 0 < N →
        ∀ {Z q : ℝ × ℝ → ℝ} {δ : ℝ},
          PerX N Z → 0 ≤ δ → δ ≤ ε → CmLe P 2 Z δ →
          PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
          (∀ a : ℝ × ℝ, a.2 ∈ P.E →
            Tendsto (fun d' : ℝ => dxT ϱ (some d') 1 P Z q a) atTop
              (𝓝 (dxT ϱ none 1 P Z q a))) ∧
          ∃ C_c : ℝ, 0 ≤ C_c ∧ ∀ d₁ d₂ : ℝ, max (4 * (P.hi + 1)) 12 ≤ d₁ → d₁ ≤ d₂ →
            ∀ a : ℝ × ℝ, a.2 ∈ P.E →
              |dxT ϱ (some d₁) 1 P Z q a - dxT ϱ (some d₂) 1 P Z q a| ≤ C_c / d₁ := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_ext2, hC_ext2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2
  obtain ⟨C_ext1, hC_ext1_pos, hExt1⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 1
  obtain ⟨C_ker, hC_ker_pos, hKer⟩ := tailKernel_contDiff_and_bound ϱ hhi_pos 0
  obtain ⟨_, hγ_eq, _, _⟩ := clampY_props hhi_pos
  let ε : ℝ := (4 * C_ext2)⁻¹
  refine ⟨ε, by dsimp only [ε]; positivity, ?_⟩
  intro N hN Z q δ hZ_per hδ0 hδε hZ_cm hq_per hq_cd1
  have hP_pos : 0 < 2 * π * N := by positivity
  -- Global `C²` extension `Ze` of `Z` with `‖D^i Ze‖ ≤ 1/4` (`i ≤ 2`)
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 Z
  have hZe_res := hExt2 Z δ hδ0 (by rw [← hE]; exact hZ_cm.1) (by rw [← hE]; exact hZ_cm.2)
  have hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4 := fun i hi p => by
    calc ‖iteratedFDeriv ℝ i Ze p‖ ≤ C_ext2 * δ := hZe_res.2 i hi p
      _ ≤ C_ext2 * ε := mul_le_mul_of_nonneg_left hδε hC_ext2_pos.le
      _ = 1 / 4 := by dsimp only [ε]; field_simp [hC_ext2_pos.ne']
  have hZe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, Ze p = Z p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 Z (by rw [← hE]; exact hp.2)
  -- Uniform `C¹` bound on `q` over `univ ×ˢ P.E` via `PerX N q` + compactness of `[0, 2πN] × P.E`
  have hq_c1_bdd : ∃ Mq : ℝ, 0 ≤ Mq ∧
      ∀ i ≤ 1, ∀ p ∈ (univ : Set ℝ) ×ˢ P.E,
        ‖iteratedFDerivWithin ℝ i q (univ ×ˢ P.E) p‖ ≤ Mq := by
    have hK_comp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
      isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
    have hE_ud : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
      rw [hE]
      exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
        (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
        (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right))
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn
      ((hq_cd1.continuousOn_iteratedFDerivWithin (m := 0) (by simp) hE_ud).norm.mono
        (Set.prod_mono (subset_univ _) Subset.rfl))
    obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn
      ((hq_cd1.continuousOn_iteratedFDerivWithin (m := 1) le_rfl hE_ud).norm.mono
        (Set.prod_mono (subset_univ _) Subset.rfl))
    refine ⟨max 0 (max M0 M1), le_max_left _ _, fun i hi p hp => ?_⟩
    let k : ℤ := ⌊p.1 / (2 * π * N)⌋
    let r : ℝ := p.1 - (k : ℝ) * (2 * π * N)
    have hr0 : 0 ≤ r := by
      have := (le_div_iff₀ hP_pos).1 (Int.floor_le (p.1 / (2 * π * N))); dsimp only [r]; linarith
    have hrP : r ≤ 2 * π * N := by
      have := (div_lt_iff₀ hP_pos).1 (Int.lt_floor_add_one (p.1 / (2 * π * N))); dsimp only [r]; linarith
    have hper_shift : ∀ w : ℝ × ℝ, q (w + ((k : ℝ) * (2 * π * N), (0 : ℝ))) = q w := fun w => by
      have hp_per : Function.Periodic (fun x => q (x, w.2)) (2 * π * N) := fun x => hq_per (x, w.2)
      simpa [Prod.add_def, zsmul_eq_mul, add_comm] using hp_per.int_mul k w.1
    have hvadd_eq : (((k : ℝ) * (2 * π * N), (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ P.E)) = (univ : Set ℝ) ×ˢ P.E := by
      ext w; constructor
      · rintro ⟨v, ⟨_, hvE⟩, rfl⟩; exact ⟨trivial, by simpa using hvE⟩
      · rintro ⟨_, hwE⟩; exact ⟨(w.1 - (k : ℝ) * (2 * π * N), w.2), ⟨trivial, hwE⟩, by ext <;> simp⟩
    have hder_shift : iteratedFDerivWithin ℝ i q ((univ : Set ℝ) ×ˢ P.E) p =
        iteratedFDerivWithin ℝ i q ((univ : Set ℝ) ×ˢ P.E) (r, p.2) := by
      have hcomp := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (n := i) (f := q)
        (s := (univ : Set ℝ) ×ˢ P.E) (a := ((k : ℝ) * (2 * π * N), (0 : ℝ))) (x := (r, p.2))
      rw [hvadd_eq, show (fun w : ℝ × ℝ => q (w + ((k : ℝ) * (2 * π * N), (0 : ℝ)))) = q from funext hper_shift,
        show ((r, p.2) + ((k : ℝ) * (2 * π * N), (0 : ℝ))) = p from by ext <;> simp [r]] at hcomp
      exact hcomp.symm
    rw [hder_shift]
    have hrp_K : (r, p.2) ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ P.E := ⟨⟨hr0, hrP⟩, hp.2⟩
    interval_cases i
    · have h1 := hM0 (r, p.2) hrp_K; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 := hM1 (r, p.2) hrp_K; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Mq, hMq_nn, hMq1⟩ := hq_c1_bdd
  have hMq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, |q p| ≤ Mq := fun p hp => by
    simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hMq1 0 (Nat.zero_le 1) p hp
  let qe : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 1 q
  have hqe_res := hExt1 q Mq hMq_nn (by rw [← hE]; exact hq_cd1) (by rw [← hE]; exact hMq1)
  have hqe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, qe p = q p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 1 q (by rw [← hE]; exact hp.2)
  let d₀ : ℝ := max (4 * (P.hi + 1)) 12
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  -- Horizontal differentiability of `Tcut ϱ d' 1 P Z q` on `a.2 ∈ P.E`
  have hT_diff : ∀ d' : ℝ, d₀ ≤ d' → ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      DifferentiableAt ℝ (fun x => Tcut ϱ d' 1 P Z q (x, a.2)) a.1 := by
    intro d' hd' a haE
    have ha_abs : |a.2| ≤ P.hi := haE.2
    have hdiff := Tcut_differentiableAt_x ϱ hP.lo_pos hP.lo_lt_hi ((le_max_left _ _).trans hd')
      hZe_res.1 hZe_bd hqe_res.1 (mul_nonneg hC_ext1_pos.le hMq_nn) hqe_res.2 ha_abs
    refine hdiff.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    dsimp only [Tcut]; simp_rw [div_one]; congr 1; ext x'
    rw [hE]
    refine setIntegral_congr_ae (measurableSet_Icc.union measurableSet_Icc) (Eventually.of_forall fun y' hy' => ?_)
    have hy'E : y' ∈ P.E := by rw [hE]; exact hy'
    change Gcut ϱ d' (x - x', a.2 - y' + Z (x, a.2) - Z (x', y')) * q (x', y') =
      Gcut ϱ d' (x - x', a.2 - y' + Ze (x, a.2) - Ze (x', y')) * qe (x', y')
    rw [hZe_eq (x, a.2) ⟨trivial, haE⟩, hZe_eq (x', y') ⟨trivial, hy'E⟩, hqe_eq (x', y') ⟨trivial, hy'E⟩]
  -- Uniform Cauchy bound on `dxT ϱ (some d) 1 P Z q a` for `d₀ ≤ d₁ ≤ d₂`
  have hD_cauchy : ∀ d₁ d₂ : ℝ, d₀ ≤ d₁ → d₁ ≤ d₂ → ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      |dxT ϱ (some d₁) 1 P Z q a - dxT ϱ (some d₂) 1 P Z q a| ≤ C_ker * Mq * (12 * P.hi) / d₁ := by
    intro d₁ d₂ hd₁ hd12 a haE
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le hd₀_pos hd₁
    have hd₂_pos : 0 < d₂ := lt_of_lt_of_le hd₁_pos hd12
    have hd₁_hi : 4 * (P.hi + 1) ≤ d₁ := (le_max_left _ _).trans hd₁
    have hd₂_hi : 4 * (P.hi + 1) ≤ d₂ := hd₁_hi.trans hd12
    have ha_abs : |a.2| ≤ P.hi := haE.2
    let μE : Measure (ℝ × ℝ) := volume.prod (volume.restrict P.E)
    let K : ℝ × ℝ → ℝ × ℝ → ℝ := fun x q' =>
      (2 * π)⁻¹ * (ϱ.toFun ((x.1 - q'.1) / d₁) - ϱ.toFun ((x.1 - q'.1) / d₂)) *
        invRad (x.1 - q'.1, clampY P.hi hhi_pos x.2 - q'.2 + Ze (x.1, clampY P.hi hhi_pos x.2) - Ze q')
    let F : ℝ → ℝ × ℝ → ℝ := fun x q' => K (x, a.2) q' * qe q'
    let F' : ℝ → ℝ × ℝ → ℝ := fun x q' => (fderiv ℝ (fun w => K w q') (x, a.2) (1, 0)) * qe q'
    -- Equality `∫ F x q' ∂μE = Tcut d₁ (x, a.2) - Tcut d₂ (x, a.2)` for all `x`!
    have hT_int_sub : ∀ x : ℝ, (∫ q', F x q' ∂μE) =
        Tcut ϱ d₁ 1 P Z q (x, a.2) - Tcut ϱ d₂ 1 P Z q (x, a.2) := by
      intro x
      have hT_int : ∀ d' : ℝ, d₀ ≤ d' →
          Integrable (fun q' : ℝ × ℝ => Gcut ϱ d' (x - q'.1, a.2 - q'.2 + Z (x, a.2) - Z q') * q q') μE := by
        intro d' hd'
        have hd'_pos : 0 < d' := lt_of_lt_of_le hd₀_pos hd'
        have hZe_lip : ∀ p₁ p₂ : ℝ × ℝ, |Ze p₁ - Ze p₂| ≤ (1 / 4) * ‖p₁ - p₂‖ := fun p₁ p₂ => by
          have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Ze) (f' := fderiv ℝ Ze)
            (s := univ) (C := 1 / 4) (x := p₂) (y := p₁)
            (fun w _ => (hZe_res.1.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
            (fun w _ => by rw [← norm_iteratedFDeriv_one]; exact hZe_bd 1 (by omega) w)
            convex_univ trivial trivial
          simpa [Real.norm_eq_abs] using h
        -- Use `IntegrableOn` of `(2π)⁻¹ * 1_{|x-x'| ≤ d'} * 2 * (rad (x-x', a.2-y'))⁻¹ * Mq`!
        have hinv_int : Integrable (fun q' : ℝ × ℝ =>
            if |x - q'.1| ≤ d' then (rad (x - q'.1, a.2 - q'.2))⁻¹ else 0) μE := by
          have hR1 : 1 ≤ max 1 (max d' (2 * P.hi)) := le_max_left _ _
          have hd'R : d' ≤ max 1 (max d' (2 * P.hi)) := (le_max_left _ _).trans (le_max_right _ _)
          have h2hiR : 2 * P.hi ≤ max 1 (max d' (2 * P.hi)) := (le_max_right _ _).trans (le_max_right _ _)
          obtain ⟨henv_int, _⟩ := integrable_strip_env hR1
          have hshift : IntegrableOn (fun q' : ℝ × ℝ =>
              if rad (x - q'.1, a.2 - q'.2) ≤ 1 then (rad (x - q'.1, a.2 - q'.2))⁻¹
              else if |x - q'.1| ≤ 1 then 1 else (|x - q'.1| ^ 2)⁻¹)
              ((univ : Set ℝ) ×ˢ P.E) volume := by
            let env : ℝ × ℝ → ℝ := fun z =>
              if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
            have h1 : Integrable (fun z : ℝ × ℝ => ((univ : Set ℝ) ×ˢ Icc (-max 1 (max d' (2 * P.hi))) (max 1 (max d' (2 * P.hi)))).indicator env z) volume :=
              (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).2 henv_int
            have h2 := h1.comp_sub_left (x, a.2)
            refine (h2.integrableOn (s := (univ : Set ℝ) ×ˢ P.E)).congr_fun (fun q' hq' => ?_) (MeasurableSet.univ.prod hE_meas)
            have hmem : (x, a.2) - q' ∈ (univ : Set ℝ) ×ˢ Icc (-max 1 (max d' (2 * P.hi))) (max 1 (max d' (2 * P.hi))) := by
              refine ⟨trivial, abs_le.1 ?_⟩
              have : |a.2 - q'.2| ≤ 2 * P.hi := (abs_sub a.2 q'.2).trans (by linarith [ha_abs, hq'.2.2])
              exact this.trans h2hiR
            exact Set.indicator_of_mem hmem env
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hshift
          have hmeas : Measurable (fun q' : ℝ × ℝ => if |x - q'.1| ≤ d' then (rad (x - q'.1, a.2 - q'.2))⁻¹ else 0) := by
            have hrad : Measurable (fun q' : ℝ × ℝ => rad (x - q'.1, a.2 - q'.2)) :=
              (((continuous_const.sub continuous_fst).pow 2).add ((continuous_const.sub continuous_snd).pow 2)).sqrt.measurable
            exact Measurable.ite (measurableSet_le (continuous_abs.comp (continuous_const.sub continuous_fst)).measurable measurable_const)
              hrad.inv measurable_const
          refine (hshift.const_mul (max 1 (d' ^ 2))).mono' hmeas.aestronglyMeasurable ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q' hq'
          have hnn : 0 ≤ (if |x - q'.1| ≤ d' then (rad (x - q'.1, a.2 - q'.2))⁻¹ else 0) := by
            split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          by_cases hx : |x - q'.1| ≤ d'
          · simp only [hx, ↓reduceIte]
            by_cases hr : rad (x - q'.1, a.2 - q'.2) ≤ 1
            · simp only [hr, ↓reduceIte]
              exact le_mul_of_one_le_left (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_max_left _ _)
            · simp only [hr, ↓reduceIte]
              have hr1 : 1 ≤ rad (x - q'.1, a.2 - q'.2) := le_of_not_ge hr
              have hinv1 : (rad (x - q'.1, a.2 - q'.2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
              by_cases hx1 : |x - q'.1| ≤ 1
              · simp only [hx1, ↓reduceIte]; linarith [le_max_left (1 : ℝ) (d' ^ 2)]
              · simp only [hx1, ↓reduceIte]
                have hx_pos : 0 < |x - q'.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hx1)
                have hsq_le : |x - q'.1| ^ 2 ≤ d' ^ 2 := pow_le_pow_left₀ hx_pos.le hx 2
                calc (rad (x - q'.1, a.2 - q'.2))⁻¹ ≤ 1 := hinv1
                  _ = |x - q'.1| ^ 2 * (|x - q'.1| ^ 2)⁻¹ := by field_simp [hx_pos.ne']
                  _ ≤ d' ^ 2 * (|x - q'.1| ^ 2)⁻¹ := by gcongr
                  _ ≤ max 1 (d' ^ 2) * (|x - q'.1| ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
          · simp only [hx, ↓reduceIte]
            refine mul_nonneg (by positivity) ?_
            split_ifs
            · exact inv_nonneg.2 (Real.sqrt_nonneg _)
            · exact zero_le_one
            · positivity
        have hmeas_g : AEStronglyMeasurable
            (fun q' : ℝ × ℝ => Gcut ϱ d' (x - q'.1, a.2 - q'.2 + Z (x, a.2) - Z q') * q q') μE := by
          have h1 : AEStronglyMeasurable
              (fun q' : ℝ × ℝ => Gcut ϱ d' (x - q'.1, a.2 - q'.2 + Ze (x, a.2) - Ze q') * qe q') μE := by
            have hc1 : Continuous (fun q' : ℝ × ℝ => (x - q'.1, a.2 - q'.2 + Ze (x, a.2) - Ze q')) :=
              (continuous_const.sub continuous_fst).prodMk
                (((continuous_const.sub continuous_snd).add continuous_const).sub hZe_res.1.continuous)
            have hG_meas : Measurable (Gcut ϱ d') := by
              unfold Gcut
              exact ((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d')).mul
                (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d'))).div
                (measurable_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable)
            exact ((hG_meas.comp hc1.measurable).mul hqe_res.1.continuous.measurable).aestronglyMeasurable
          refine h1.congr ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q' hq'
          rw [hZe_eq (x, a.2) ⟨trivial, haE⟩, hZe_eq q' ⟨trivial, hq'⟩, hqe_eq q' ⟨trivial, hq'⟩]
        refine (hinv_int.const_mul (2 * (2 * π)⁻¹ * Mq)).mono' hmeas_g ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q' hq'
        rw [Real.norm_eq_abs, abs_mul]
        have hG_le : |Gcut ϱ d' (x - q'.1, a.2 - q'.2 + Z (x, a.2) - Z q')| ≤
            2 * (2 * π)⁻¹ * (if |x - q'.1| ≤ d' then (rad (x - q'.1, a.2 - q'.2))⁻¹ else 0) := by
          dsimp only [Gcut]
          by_cases hx : |x - q'.1| ≤ d'
          · simp only [hx, ↓reduceIte]
            have hϱ1 : |ϱ.toFun ((x - q'.1) / d')| ≤ 1 := by
              rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
            have hϱ2 : |ϱ.toFun ((a.2 - q'.2 + Z (x, a.2) - Z q') / d')| ≤ 1 := by
              rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
            have hZd : |Z (x, a.2) - Z q'| ≤ (1 / 2) * rad (x - q'.1, a.2 - q'.2) := by
              rw [← hZe_eq (x, a.2) ⟨trivial, haE⟩, ← hZe_eq q' ⟨trivial, hq'⟩]
              have h1 := hZe_lip (x, a.2) q'
              have h2 : ‖(x, a.2) - q'‖ ≤ rad (x - q'.1, a.2 - q'.2) := by
                rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
                dsimp only [rad]
                refine max_le ?_ ?_
                · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.2 - q'.2)])
                · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - q'.1)])
              have hr0 : 0 ≤ rad (x - q'.1, a.2 - q'.2) := Real.sqrt_nonneg _
              linarith
            have hrad_ge : rad (x - q'.1, a.2 - q'.2) / 2 ≤ rad (x - q'.1, a.2 - q'.2 + Z (x, a.2) - Z q') := by
              have hr0 : 0 ≤ rad (x - q'.1, a.2 - q'.2) := Real.sqrt_nonneg _
              have hr2 : 0 ≤ rad (x - q'.1, a.2 - q'.2 + Z (x, a.2) - Z q') := Real.sqrt_nonneg _
              have htri : rad (x - q'.1, a.2 - q'.2) ≤
                  rad (x - q'.1, a.2 - q'.2 + Z (x, a.2) - Z q') + |Z (x, a.2) - Z q'| := by
                have hsq : rad (x - q'.1, a.2 - q'.2) ^ 2 ≤
                    (rad (x - q'.1, a.2 - q'.2 + Z (x, a.2) - Z q') + |Z (x, a.2) - Z q'|) ^ 2 := by
                  set u := x - q'.1; set v := a.2 - q'.2; set h := Z (x, a.2) - Z q'
                  have h1 : |v| ≤ |v + h| + |h| := by simpa [add_sub_cancel_right] using abs_sub (v + h) h
                  have h2 : |v + h| ≤ rad (u, v + h) := by
                    dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
                  have h3 : v ^ 2 ≤ (|v + h| + |h|) ^ 2 := by
                    rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) h1 2
                  have h4 : (|v + h| + |h|) ^ 2 = (v + h) ^ 2 + 2 * |v + h| * |h| + h ^ 2 := by
                    rw [add_sq, sq_abs, sq_abs]
                  dsimp only [rad] at h2 ⊢
                  have hvh : v + Z (x, a.2) - Z q' = v + h := by dsimp only [h]; ring
                  rw [hvh]
                  have h5 : 2 * |v + h| * |h| ≤ 2 * √(u ^ 2 + (v + h) ^ 2) * |h| := by gcongr
                  rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), sq_abs]
                  nlinarith [abs_nonneg h]
                exact (sq_le_sq₀ hr0 (by positivity)).1 hsq
              linarith
            have hinv_le : (√((x - q'.1) ^ 2 + (a.2 - q'.2 + Z (x, a.2) - Z q') ^ 2))⁻¹ ≤
                2 * (rad (x - q'.1, a.2 - q'.2))⁻¹ := by
              by_cases hr0 : rad (x - q'.1, a.2 - q'.2) = 0
              · dsimp only [rad] at hr0
                have hsum0 : (x - q'.1) ^ 2 + (a.2 - q'.2) ^ 2 = 0 :=
                  (Real.sqrt_eq_zero (by positivity)).1 hr0
                have hu0 : x - q'.1 = 0 := by nlinarith [sq_nonneg (a.2 - q'.2)]
                have hv0 : a.2 - q'.2 = 0 := by nlinarith [sq_nonneg (x - q'.1)]
                have hq_eq : q' = (x, a.2) := Prod.ext (by linarith) (by linarith)
                simp [hq_eq, rad]
              · have hrpos : 0 < rad (x - q'.1, a.2 - q'.2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
                have h1 := inv_anti₀ (by positivity : 0 < rad (x - q'.1, a.2 - q'.2) / 2) hrad_ge
                simpa [div_eq_mul_inv, mul_comm, rad] using h1
            rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
              abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_inv]
            calc |ϱ.toFun ((x - q'.1) / d')| * |ϱ.toFun ((a.2 - q'.2 + Z (x, a.2) - Z q') / d')| *
                  ((2 * π)⁻¹ * (√((x - q'.1) ^ 2 + (a.2 - q'.2 + Z (x, a.2) - Z q') ^ 2))⁻¹)
                ≤ 1 * 1 * ((2 * π)⁻¹ * (2 * (rad (x - q'.1, a.2 - q'.2))⁻¹)) := by
                  gcongr
              _ = 2 * (2 * π)⁻¹ * (rad (x - q'.1, a.2 - q'.2))⁻¹ := by ring
          · simp only [hx, ↓reduceIte, mul_zero]
            obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
            have h0 : ϱ.toFun ((x - q'.1) / d') = 0 := hsupp _ (le_of_lt (by
              rw [abs_div, abs_of_pos hd'_pos]; exact lt_of_lt_of_le hr0 ((one_le_div hd'_pos).2 (le_of_not_ge hx))))
            simp [h0]
        have hfac_nn : 0 ≤ 2 * (2 * π)⁻¹ * (if |x - q'.1| ≤ d' then (rad (x - q'.1, a.2 - q'.2))⁻¹ else 0) :=
          mul_nonneg (by positivity) (by split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl)
        calc |Gcut ϱ d' (x - q'.1, a.2 - q'.2 + Z (x, a.2) - Z q')| * |q q'|
            ≤ (2 * (2 * π)⁻¹ * (if |x - q'.1| ≤ d' then (rad (x - q'.1, a.2 - q'.2))⁻¹ else 0)) * Mq :=
              mul_le_mul hG_le (hMq q' ⟨trivial, hq'⟩) (abs_nonneg _) hfac_nn
          _ = 2 * (2 * π)⁻¹ * Mq * (if |x - q'.1| ≤ d' then (rad (x - q'.1, a.2 - q'.2))⁻¹ else 0) := by ring
      have hT1 := hT_int d₁ hd₁
      have hT2 := hT_int d₂ (hd₁.trans hd12)
      dsimp only [Tcut]; simp_rw [div_one]
      rw [← integral_prod _ hT1, ← integral_prod _ hT2, ← integral_sub hT1 hT2]
      refine integral_congr_ae ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q' hq'
      have hγa : clampY P.hi hhi_pos a.2 = a.2 := hγ_eq a.2 (by linarith)
      have hv_bd : |a.2 - q'.2 + Z (x, a.2) - Z q'| ≤ 2 * P.hi + 1 / 2 := by
        have hZa : |Z (x, a.2)| ≤ 1 / 4 := by
          rw [← hZe_eq (x, a.2) ⟨trivial, haE⟩]
          simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) (x, a.2)
        have hZq : |Z q'| ≤ 1 / 4 := by
          rw [← hZe_eq q' ⟨trivial, hq'⟩]
          simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) q'
        have := abs_sub (a.2 - q'.2 + Z (x, a.2)) (Z q')
        have := abs_add_le (a.2 - q'.2) (Z (x, a.2))
        have := abs_sub a.2 q'.2
        linarith [ha_abs, hq'.2]
      have hϱ1 : ϱ.toFun ((a.2 - q'.2 + Z (x, a.2) - Z q') / d₁) = 1 :=
        ϱ.one _ (by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith)
      have hϱ2 : ϱ.toFun ((a.2 - q'.2 + Z (x, a.2) - Z q') / d₂) = 1 :=
        ϱ.one _ (by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith)
      dsimp only [F, K, Gcut]
      rw [hγa, hZe_eq (x, a.2) ⟨trivial, haE⟩, hZe_eq q' ⟨trivial, hq'⟩, hqe_eq q' ⟨trivial, hq'⟩,
        hϱ1, hϱ2, invRad_eq_inv_sqrt]; ring
    -- Apply 1D `hasDerivAt_integral_of_dominated_loc_of_deriv_le` on `Metric.ball a.1 1`!
    let bound : ℝ × ℝ → ℝ := fun q' =>
      C_ker * Mq * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹)
    have htail := FlatCut.tail_inv_sq_integrable_and_eq (show 0 < d₁ / 3 by positivity)
    have hconstE : IntegrableOn (fun _ : ℝ => (1 : ℝ)) P.E volume :=
      integrableOn_const (hs := by
        rw [hE]; exact ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)).ne)
    have htail_int : Integrable (fun q' : ℝ × ℝ =>
        if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) μE :=
      ((htail.1.comp_sub_left a.1).mul_prod hconstE).congr (Eventually.of_forall fun z => by dsimp only; rw [mul_one])
    have hbound_int : Integrable bound μE := htail_int.const_mul (C_ker * Mq)
    have hF_meas : ∀ x : ℝ, AEStronglyMeasurable (F x) μE := fun x => by
      -- Continuous on `|x - q'.1| ≠ 0` and vanishes on `|x - q'.1| < d₁ / 2`, hence continuous in `q'`!
      have hKc : Continuous (fun q' : ℝ × ℝ => K (x, a.2) q') := by
        rw [continuous_iff_continuousAt]; intro q'
        by_cases hlt : |x - q'.1| < d₁ / 2
        · have hopen : IsOpen {p : ℝ × ℝ | |x - p.1| < d₁ / 2} :=
            isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_fst)) continuous_const
          have hloc : (fun p => K (x, a.2) p) =ᶠ[𝓝 q'] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hlt] with p hp
            dsimp only [K]
            rw [ϱ.one _ (by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith),
              ϱ.one _ (by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith)]
            ring
          exact continuousAt_const.congr hloc.symm
        · push Not at hlt
          have hne : x - q'.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hlt; linarith
          have hc1 : ContinuousAt (fun p : ℝ × ℝ =>
              (2 * π)⁻¹ * (ϱ.toFun ((x - p.1) / d₁) - ϱ.toFun ((x - p.1) / d₂))) q' := by
            exact (continuous_const.mul ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d₁)).sub
              (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d₂)))).continuousAt
          have hc2 : ContinuousAt (fun p : ℝ × ℝ =>
              invRad (x - p.1, clampY P.hi hhi_pos a.2 - p.2 + Ze (x, clampY P.hi hhi_pos a.2) - Ze p)) q' :=
            (contDiffOn_invRad.continuousOn.continuousAt ((isOpen_ne.preimage continuous_fst).mem_nhds hne)).comp
              ((continuous_const.sub continuous_fst).prodMk
                (((continuous_const.sub continuous_snd).add continuous_const).sub hZe_res.1.continuous)).continuousAt
          exact hc1.mul hc2
      exact (hKc.mul hqe_res.1.continuous).aestronglyMeasurable
    have hF_int0 : Integrable (F a.1) μE := by
      have hbox_int : Integrable (fun q' : ℝ × ℝ =>
          if |a.1 - q'.1| ≤ d₂ + 2 then (1 : ℝ) else 0) μE := by
        have h1d : Integrable (fun u : ℝ => if |a.1 - u| ≤ d₂ + 2 then (1 : ℝ) else 0) volume := by
          have heq : (fun u : ℝ => if |a.1 - u| ≤ d₂ + 2 then (1 : ℝ) else 0) =
              (Icc (a.1 - (d₂ + 2)) (a.1 + (d₂ + 2))).indicator (fun _ => (1 : ℝ)) := by
            ext u; by_cases h : |a.1 - u| ≤ d₂ + 2
            · simp only [h, ↓reduceIte]; rw [Set.indicator_of_mem (by rw [abs_le] at h; constructor <;> linarith)]
            · simp only [h, ↓reduceIte]; rw [Set.indicator_of_notMem (fun hm => h (abs_le.2 ⟨by linarith [hm.2], by linarith [hm.1]⟩))]
          rw [heq]; exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
        exact (h1d.mul_prod hconstE).congr (Eventually.of_forall fun z => by dsimp only; rw [mul_one])
      refine (hbox_int.const_mul ((2 * π)⁻¹ * 2 * Mq)).mono' (hF_meas a.1) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q' hq'
      have hK_bd := (hKer hd₁ hd12 hZe_res.1 hZe_bd q' hq'.2).2.1 a a (Metric.mem_ball_self zero_lt_one)
      rw [Real.norm_eq_abs, abs_mul, hqe_eq q' ⟨trivial, hq'⟩]
      calc |K a q'| * |q q'|
          ≤ (if |a.1 - q'.1| ≤ d₂ + 2 then (2 * π)⁻¹ * 2 else 0) * Mq :=
            mul_le_mul hK_bd (hMq q' ⟨trivial, hq'⟩) (abs_nonneg _) (by split_ifs <;> positivity)
        _ = (2 * π)⁻¹ * 2 * Mq * (if |a.1 - q'.1| ≤ d₂ + 2 then 1 else 0) := by split_ifs <;> ring
    have hF'_meas : AEStronglyMeasurable (F' a.1) μE := by
      -- `q' ↦ fderiv (fun w => K w q') a (1, 0)` is continuous on `ℝ²` (vanishes on `|a.1 - q'.1| < d₁ / 2`)!
      have hK'c : Continuous (fun q' : ℝ × ℝ => fderiv ℝ (fun w => K w q') a (1, 0)) := by
        rw [continuous_iff_continuousAt]; intro q'
        by_cases hlt : |a.1 - q'.1| < d₁ / 2
        · have hopen : IsOpen {p : ℝ × ℝ | |a.1 - p.1| < d₁ / 2} :=
            isOpen_lt (continuous_abs.comp (continuous_const.sub continuous_fst)) continuous_const
          have hloc : (fun p => fderiv ℝ (fun w => K w p) a (1, 0)) =ᶠ[𝓝 q'] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hlt] with p hp
            have hopen_w : IsOpen {w : ℝ × ℝ | |w.1 - p.1| < d₁ / 2} :=
              isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
            have hloc_w : (fun w => K w p) =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
              filter_upwards [hopen_w.mem_nhds hp] with w hw
              dsimp only [K]
              rw [ϱ.one _ (by rw [abs_div, abs_of_pos hd₁_pos, div_le_iff₀ hd₁_pos]; linarith),
                ϱ.one _ (by rw [abs_div, abs_of_pos hd₂_pos, div_le_iff₀ hd₂_pos]; linarith)]
              ring
            rw [hloc_w.fderiv_eq]; simp
          exact continuousAt_const.congr hloc.symm
        · push Not at hlt
          have hne : a.1 - q'.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hlt; linarith
          let H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => K z.1 z.2
          let U : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {p | p.1.1 - p.2.1 ≠ 0}
          have hU_open : IsOpen U := isOpen_ne.preimage ((continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd))
          have hH_cd_on : ContDiffOn ℝ (1 : ℕ) H U := by
            have hdiff : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 - p.2.1) :=
              (contDiff_fst.comp contDiff_fst).sub (contDiff_fst.comp contDiff_snd)
            have hw : ContDiffOn ℝ (1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
                (2 * π)⁻¹ * (ϱ.toFun ((p.1.1 - p.2.1) / d₁) - ϱ.toFun ((p.1.1 - p.2.1) / d₂))) U :=
              ((contDiff_const.mul ((ϱ.smooth.comp (hdiff.div_const d₁)).sub
                (ϱ.smooth.comp (hdiff.div_const d₂)))).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
            have hγ_c := (clampY_props hhi_pos).1
            have hg : ContDiffOn ℝ (1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
                (p.1.1 - p.2.1, clampY P.hi hhi_pos p.1.2 - p.2.2 + Ze (p.1.1, clampY P.hi hhi_pos p.1.2) - Ze p.2)) U := by
              have h1 : ContDiff ℝ (1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 - p.2.1) :=
                hdiff.of_le (WithTop.coe_le_coe.2 le_top)
              have h2 : ContDiff ℝ (1 : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
                  clampY P.hi hhi_pos p.1.2 - p.2.2 + Ze (p.1.1, clampY P.hi hhi_pos p.1.2) - Ze p.2) :=
                ((((hγ_c.comp (contDiff_snd.comp contDiff_fst)).of_le (WithTop.coe_le_coe.2 le_top)).sub
                  ((contDiff_snd.comp contDiff_snd).of_le (WithTop.coe_le_coe.2 le_top))).add
                  ((hZe_res.1.of_le (Nat.cast_le.2 (by omega))).comp
                    (((contDiff_fst.comp contDiff_fst).prodMk (hγ_c.comp (contDiff_snd.comp contDiff_fst))).of_le
                      (WithTop.coe_le_coe.2 le_top)))).sub
                  ((hZe_res.1.of_le (Nat.cast_le.2 (by omega))).comp (contDiff_snd.of_le (WithTop.coe_le_coe.2 le_top)))
              exact (h1.prodMk h2).contDiffOn
            exact hw.mul ((contDiffOn_invRad.of_le (WithTop.coe_le_coe.2 le_top)).comp hg fun p hp => hp)
          have hH_fd_cont : ContinuousAt (fun p : ℝ × ℝ => fderiv ℝ H (a, p) ((1, 0), (0, 0))) q' := by
            have h1 := ((hH_cd_on.contDiffAt (hU_open.mem_nhds hne)).continuousAt_fderiv (by simp)).comp
              (continuousAt_const.prodMk continuousAt_id)
            exact (ContinuousLinearMap.apply ℝ ℝ (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)))).continuous.continuousAt.comp h1
          refine hH_fd_cont.congr ?_
          have hopen_p : IsOpen {p : ℝ × ℝ | a.1 - p.1 ≠ 0} := isOpen_ne.preimage (continuous_const.sub continuous_fst)
          filter_upwards [hopen_p.mem_nhds hne] with p hp
          have hd1 : HasFDerivAt (fun w : ℝ × ℝ => H (w, p))
              ((fderiv ℝ H (a, p)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))) a :=
            ((hH_cd_on.contDiffAt (hU_open.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.comp a
              ((hasFDerivAt_id a).prodMk (hasFDerivAt_const p a))
          rw [hd1.fderiv]; rfl
      exact (hK'c.mul hqe_res.1.continuous).aestronglyMeasurable
    have hF_deriv : ∀ᵐ q' ∂μE, ∀ x ∈ Metric.ball a.1 1, HasDerivAt (fun t => F t q') (F' x q') x := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q' hq' x _
      have hK_cd := (hKer hd₁ hd12 hZe_res.1 hZe_bd q' hq'.2).1
      have h1 : HasDerivAt (fun t : ℝ => K (t, a.2) q') (fderiv ℝ (fun w => K w q') (x, a.2) (1, 0)) x := by
        have h0 := (hK_cd.differentiable (by norm_num : ((0 + 1 : ℕ) : WithTop ℕ∞) ≠ 0) (x, a.2)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x a.2))
        exact h0
      exact h1.mul_const (qe q')
    have hF'_bd : ∀ᵐ q' ∂μE, ∀ x ∈ Metric.ball a.1 1, ‖F' x q'‖ ≤ bound q' := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with q' hq' x hx
      have hxa : (x, a.2) ∈ Metric.ball a 1 := by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
        simpa [Metric.mem_ball, Real.dist_eq] using hx
      have hK_bd := (hKer hd₁ hd12 hZe_res.1 hZe_bd q' hq'.2).2.2 a (x, a.2) hxa 1 le_rfl le_rfl
      rw [norm_iteratedFDeriv_one] at hK_bd
      dsimp only [F', bound]
      rw [Real.norm_eq_abs, abs_mul, hqe_eq q' ⟨trivial, hq'⟩]
      have h1 : |fderiv ℝ (fun w => K w q') (x, a.2) (1, 0)| ≤
          C_ker * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹) := by
        calc |fderiv ℝ (fun w => K w q') (x, a.2) (1, 0)|
            = ‖fderiv ℝ (fun w => K w q') (x, a.2) (1, 0)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fun w => K w q') (x, a.2)‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ (fun w => K w q') (x, a.2)‖ := by simp [Prod.norm_def]
          _ ≤ C_ker * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹) := hK_bd
      calc |fderiv ℝ (fun w => K w q') (x, a.2) (1, 0)| * |q q'|
          ≤ (C_ker * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹)) * Mq :=
            mul_le_mul h1 (hMq q' ⟨trivial, hq'⟩) (abs_nonneg _) (by split_ifs <;> positivity)
        _ = C_ker * Mq * (if |a.1 - q'.1| ≤ d₁ / 3 then 0 else (|a.1 - q'.1| ^ 2)⁻¹) := by ring
    have hD_has := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a.1 zero_lt_one)
      (Eventually.of_forall hF_meas) hF_int0 hF'_meas hF'_bd hbound_int hF_deriv).2
    have hD_eq : dxT ϱ (some d₁) 1 P Z q a - dxT ϱ (some d₂) 1 P Z q a = ∫ q', F' a.1 q' ∂μE := by
      have h1 : HasDerivAt (fun x => Tcut ϱ d₁ 1 P Z q (x, a.2) - Tcut ϱ d₂ 1 P Z q (x, a.2))
          (dxT ϱ (some d₁) 1 P Z q a - dxT ϱ (some d₂) 1 P Z q a) a.1 :=
        (hT_diff d₁ hd₁ a haE).hasDerivAt.sub (hT_diff d₂ (hd₁.trans hd12) a haE).hasDerivAt
      have h2 : HasDerivAt (fun x => Tcut ϱ d₁ 1 P Z q (x, a.2) - Tcut ϱ d₂ 1 P Z q (x, a.2))
          (∫ q', F' a.1 q' ∂μE) a.1 :=
        hD_has.congr_of_eventuallyEq (Eventually.of_forall fun x => (hT_int_sub x).symm)
      exact h1.unique h2
    rw [hD_eq]
    have htail_val : ∫ q', (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) ∂μE ≤ 12 * P.hi / d₁ := by
      have hrew : (fun q' : ℝ × ℝ => if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) =
          fun q' => (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) * (1 : ℝ) := by
        ext q'; ring
      rw [hrew, integral_prod_mul (f := fun u => if |a.1 - u| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - u| ^ 2)⁻¹)
        (g := fun _ => (1 : ℝ)),
        integral_sub_left_eq_self (fun u => if |u| ≤ d₁ / 3 then (0 : ℝ) else (|u| ^ 2)⁻¹) volume a.1,
        htail.2, integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
      have hE_vol : (volume P.E).toReal ≤ 2 * P.hi := by
        have hsub : P.E ⊆ Icc (-P.hi) P.hi := fun y hy => abs_le.1 hy.2
        calc (volume P.E).toReal ≤ (volume (Icc (-P.hi) P.hi)).toReal :=
              ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono hsub)
          _ = 2 * P.hi := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
      calc (2 / (d₁ / 3)) * (volume P.E).toReal ≤ (2 / (d₁ / 3)) * (2 * P.hi) := by gcongr
        _ = 12 * P.hi / d₁ := by field_simp [hd₁_pos.ne']; ring
    calc |∫ q', F' a.1 q' ∂μE|
        ≤ ∫ q', ‖F' a.1 q'‖ ∂μE := (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)
      _ ≤ ∫ q', bound q' ∂μE :=
          integral_mono_ae (hbound_int.mono' hF'_meas (hF'_bd.mono fun q' hq' => hq' a.1 (Metric.mem_ball_self zero_lt_one))).norm
            hbound_int (hF'_bd.mono fun q' hq' => hq' a.1 (Metric.mem_ball_self zero_lt_one))
      _ = C_ker * Mq * ∫ q', (if |a.1 - q'.1| ≤ d₁ / 3 then (0 : ℝ) else (|a.1 - q'.1| ^ 2)⁻¹) ∂μE :=
          integral_const_mul _ _
      _ ≤ C_ker * Mq * (12 * P.hi / d₁) := mul_le_mul_of_nonneg_left htail_val (by positivity)
      _ = C_ker * Mq * (12 * P.hi) / d₁ := by ring
  -- Cauchy implies `Tendsto` to `limUnder = dxT ϱ none 1 P Z q a`!
  refine ⟨?_, C_ker * Mq * (12 * P.hi), by positivity, hD_cauchy⟩
  intro a haE
  let M_c : ℝ := C_ker * Mq * (12 * P.hi)
  have hC : Cauchy (Filter.map (fun d' => dxT ϱ (some d') 1 P Z q a) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨atTop_neBot.map _, fun r hr => ?_⟩
    let R0 : ℝ := max d₀ (M_c / r + 1)
    refine ⟨(fun d' => dxT ϱ (some d') 1 P Z q a) '' Ici R0, Filter.image_mem_map (Filter.mem_atTop R0), ?_⟩
    rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
    have hdist : ∀ u v : ℝ, R0 ≤ u → u ≤ v →
        dist (dxT ϱ (some u) 1 P Z q a) (dxT ϱ (some v) 1 P Z q a) < r := fun u v hu huv => by
      have hu0 : d₀ ≤ u := (le_max_left _ _).trans hu
      have hu_pos : 0 < u := lt_of_lt_of_le hd₀_pos hu0
      rw [Real.dist_eq]
      have h1 := hD_cauchy u v hu0 huv a haE
      have h2 : M_c / u < r := by
        rw [div_lt_iff₀ hu_pos]
        have : M_c / r < u := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hu)
        linarith [(div_lt_iff₀ hr).1 this]
      exact h1.trans_lt h2
    rcases le_total d₁ d₂ with h12 | h21
    · exact hdist d₁ d₂ hd₁ h12
    · rw [dist_comm]; exact hdist d₂ d₁ hd₂ h21
  obtain ⟨L, hL⟩ := CompleteSpace.complete hC
  have hEq : dxT ϱ none 1 P Z q a = L := Filter.Tendsto.limUnder_eq hL
  rw [hEq]; exact hL

/-- Helper: `IsTest N P ψ` implies bounded `dxy i j ψ` on `ℝ²` (mirrors `Graphs.lean`). -/
private lemma isTest_bdd_dxy {N : ℝ} {P : Profile} (hN : 0 < N) (hP : P.IsStrip)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsTest N P ψ) (i j : ℕ) :
    ∃ M : ℝ, ∀ q : ℝ × ℝ, |dxy i j ψ q| ≤ M := by
  obtain ⟨hsm, hper, δ, hδ, hzero⟩ := hψ
  let e : Fin (i + j) → ℝ × ℝ := fun l => if (l : ℕ) < i then (1, 0) else (0, 1)
  have hcont : Continuous (fun q : ℝ × ℝ => |dxy i j ψ q|) :=
    ((hsm.continuous_iteratedFDeriv (by simp)).eval_const e).abs
  let K : Set (ℝ × ℝ) := Icc 0 (2 * π * N) ×ˢ Icc (-P.hi) P.hi
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, by positivity⟩,
    ⟨by linarith [hP.lo_pos, hP.lo_lt_hi], by linarith [hP.lo_pos, hP.lo_lt_hi]⟩⟩
  obtain ⟨q₀, _, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont.continuousOn
  refine ⟨max 0 |dxy i j ψ q₀|, fun q => ?_⟩
  by_cases hy : |q.2| ≤ P.hi
  · have hPpos : 0 < 2 * π * N := by positivity
    let k : ℤ := ⌊q.1 / (2 * π * N)⌋
    let x₀ : ℝ := q.1 - (k : ℝ) * (2 * π * N)
    have hx₀_Icc : x₀ ∈ Icc 0 (2 * π * N) :=
      ⟨by have := (le_div_iff₀ hPpos).1 (Int.floor_le (q.1 / (2 * π * N))); dsimp only [x₀]; linarith,
       by have := (div_lt_iff₀ hPpos).1 (Int.lt_floor_add_one (q.1 / (2 * π * N))); dsimp only [x₀]; linarith⟩
    have hq'_K : (x₀, q.2) ∈ K := ⟨hx₀_Icc, abs_le.1 hy⟩
    have hshift : dxy i j ψ q = dxy i j ψ (x₀, q.2) := by
      have hpeq : (fun a : ℝ × ℝ => ψ (a + ((k : ℝ) * (2 * π * N), (0 : ℝ)))) = ψ := by
        ext a
        have hp_per : Function.Periodic (fun x => ψ (x, a.2)) (2 * π * N) := fun x => hper (x, a.2)
        simpa [Prod.add_def, zsmul_eq_mul, add_comm] using hp_per.int_mul k a.1
      have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (i + j) (f := ψ)
        ((k : ℝ) * (2 * π * N), (0 : ℝ)) (x₀, q.2)
      rw [hpeq, show ((x₀, q.2) + ((k : ℝ) * (2 * π * N), (0 : ℝ))) = q from by ext <;> simp [x₀]] at h
      unfold dxy; rw [← h]
    rw [hshift]; exact (hmax hq'_K).trans (le_max_right _ _)
  · push Not at hy
    have hloc : ψ =ᶠ[𝓝 q] (fun _ => (0 : ℝ)) := by
      have hopen : IsOpen {a : ℝ × ℝ | P.hi - δ < |a.2|} :=
        isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
      filter_upwards [hopen.mem_nhds (by change P.hi - δ < |q.2|; linarith)] with a ha
      exact hzero a (Or.inr ha.le)
    have h0 : dxy i j ψ q = 0 := by
      unfold dxy; rw [(hloc.iteratedFDeriv ℝ (i + j)).eq_of_nhds]
      rcases eq_or_ne (i + j) 0 with h0 | hne
      · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 h0; simp
      · rw [iteratedFDeriv_const_of_ne hne]; simp
    rw [h0, abs_zero]; exact le_max_left _ _

/-- Wrapper for `TailDxT.tail_dxT_weak_bound` into `HmLe (N : ℝ) P m` for ANY `m : ℕ` (including `m = 0`),
ANY `lam ∈ [1/2, 2]`, and ANY `C¹` `PerX N` function `q` with `∫ q² ∂(cylMeasure N P) ≤ A²`!
100% unconditional (`[propext, Classical.choice, Quot.sound]`). -/
theorem dxT_cut_vs_full_hmLe (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) (m : ℕ) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N d lam : ℝ}, 0 < N → d₀ ≤ d → (1 / 2 ≤ lam ∧ lam ≤ 2) →
        ∀ {Z q : ℝ × ℝ → ℝ} {δ A : ℝ},
          PerX N Z → 0 ≤ δ → δ ≤ ε → CmLe P (m + 2) Z δ →
          PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) → 0 ≤ A →
          ∫ p, q p ^ 2 ∂(cylMeasure N P) ≤ A ^ 2 →
          (∀ p : ℝ × ℝ, p.2 ∈ P.E →
            Tendsto (fun d' : ℝ => deriv (fun x => Tcut ϱ d' lam P Z q (x, p.2)) p.1) atTop
              (𝓝 (dxT ϱ none lam P Z q p))) ∧
          HmLe N P m (fun a => lam * dxT ϱ (some d) lam P Z q a - lam * dxT ϱ none lam P Z q a)
            (C * A / d) := by
  obtain ⟨C_t, ε_t, hC_t_pos, hε_t_pos, hTail⟩ := tail_dxT_weak_bound ϱ hP.lo_pos hP.lo_lt_hi m
  obtain ⟨ε_td, hε_td_pos, hTend1⟩ := dxT_tendsto_scale1 ϱ hP
  obtain ⟨C_sc, hC_sc_pos, hSc⟩ := cmLe_scaleX hP (m + 2)
  let K_sc : ℝ := C_sc * (2 : ℝ) ^ (m + 2)
  have hK_sc_pos : 0 < K_sc := by dsimp only [K_sc]; positivity
  let ε : ℝ := min ε_t ε_td / K_sc
  have hε_pos : 0 < ε := div_pos (lt_min hε_t_pos hε_td_pos) hK_sc_pos
  let d₀ : ℝ := max (4 * (P.hi + 1)) 12
  have hd₀_ge : max (4 * (P.hi + 1)) 12 ≤ d₀ := le_rfl
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let C : ℝ := ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 3) * C_t
  refine ⟨C, ε, d₀, by dsimp only [C]; positivity, hε_pos, hd₀_ge, ?_⟩
  intro N d lam hN hd ⟨hlam_lo, hlam_hi⟩ Z q δ A hZ_per hδ0 hδε hZ_cm hq_per hq_cd1 hA0 hq_L2
  have hlam_pos : 0 < lam := by linarith
  have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  let Zs : ℝ × ℝ → ℝ := fun w => Z (lam * w.1, w.2)
  let qs : ℝ × ℝ → ℝ := fun w => q (lam * w.1, w.2)
  have hZs_per : PerX (N / lam) Zs := fun w => by
    dsimp only [Zs]; have hmul : lam * (w.1 + 2 * π * (N / lam)) = lam * w.1 + 2 * π * N := by field_simp
    rw [hmul]; exact hZ_per (lam * w.1, w.2)
  have hqs_per : PerX (N / lam) qs := fun w => by
    dsimp only [qs]; have hmul : lam * (w.1 + 2 * π * (N / lam)) = lam * w.1 + 2 * π * N := by field_simp
    rw [hmul]; exact hq_per (lam * w.1, w.2)
  have hZs_cm : CmLe P (m + 2) Zs (K_sc * δ) :=
    cmLe_mono (hSc hlam_pos hδ0 hZ_cm) (by
      have hpow : (max 1 lam) ^ (m + 2) ≤ (2 : ℝ) ^ (m + 2) :=
        pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le (by norm_num) hlam_hi) _
      dsimp only [K_sc]; gcongr)
  have hqs_cd1 : ContDiffOn ℝ (1 : ℕ) qs (univ ×ˢ P.E) := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact hq_cd1.comp L.contDiff.contDiffOn fun w hw => ⟨trivial, hw.2⟩
  have hδs_min : K_sc * δ ≤ min ε_t ε_td := by
    have h1 := (le_div_iff₀' hK_sc_pos).1 hδε; linarith
  -- Part 1: Pointwise `Tendsto` at scale `lam` from `hTend1` + `dxT_scaleX_cut`!
  have htend_s : ∀ w : ℝ × ℝ, w.2 ∈ P.E →
      Tendsto (fun d'' : ℝ => dxT ϱ (some d'') 1 P Zs qs w) atTop (𝓝 (dxT ϱ none 1 P Zs qs w)) :=
    (hTend1 (div_pos hN hlam_pos) hZs_per (mul_nonneg hK_sc_pos.le hδ0) (hδs_min.trans (min_le_right _ _))
      ⟨hZs_cm.1.of_le (Nat.cast_le.2 (by omega)), fun i hi p hp => hZs_cm.2 i (by omega) p hp⟩
      hqs_per hqs_cd1).1
  have htend_lam : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      Tendsto (fun d' : ℝ => deriv (fun x => Tcut ϱ d' lam P Z q (x, p.2)) p.1) atTop
        (𝓝 (lam⁻¹ * dxT ϱ none 1 P Zs qs (p.1 / lam, p.2))) := fun p hp => by
    have h1 := (htend_s (p.1 / lam, p.2) hp).const_mul lam⁻¹
    refine h1.congr fun d' => ?_
    have hsc := dxT_scaleX_cut ϱ d' hlam_pos P Z q p
    change lam⁻¹ * dxT ϱ (some d') 1 P Zs qs (p.1 / lam, p.2) = dxT ϱ (some d') lam P Z q p
    rw [← hsc, inv_mul_cancel_left₀ hlam_pos.ne']
  have hdxT_none_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      dxT ϱ none lam P Z q p = lam⁻¹ * dxT ϱ none 1 P Zs qs (p.1 / lam, p.2) := fun p hp =>
    Filter.Tendsto.limUnder_eq (htend_lam p hp)
  refine ⟨fun p hp => by rw [hdxT_none_eq p hp]; exact htend_lam p hp, ?_⟩
  -- Part 2: `HmLe (N / lam) P m (dxT (some d) 1 - dxT none 1) (C1 * A / d)` via `tail_dxT_weak_bound`,
  -- then scale back down via `Rescale.test_scale_down` with `K = 1`!
  have hE_fin : IsFiniteMeasure (volume.restrict P.E) :=
    ⟨by
      rw [Measure.restrict_apply_univ, hE]
      exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
  have hqs_L2 : ∫ p, qs p ^ 2 ∂((volume.restrict (Ioc 0 (2 * π * (N / lam)))).prod
      (volume.restrict (Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi))) ≤ (√2 * A) ^ 2 := by
    rw [← hE]
    have hfin_N : IsFiniteMeasure (cylMeasure N P) := by
      dsimp only [cylMeasure]
      have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
      infer_instance
    have hq_sq_int : Integrable (fun p => q p ^ 2) (cylMeasure N P) := by
      have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
        isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
      obtain ⟨Mq, hMq⟩ := hcomp.exists_bound_of_continuousOn
        ((hq_cd1.continuousOn.pow 2).mono fun p hp => ⟨trivial, hp.2⟩)
      refine (integrable_const (max Mq 0)).mono' ?_ ?_
      · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
        exact ((hq_cd1.continuousOn.pow 2).mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
          (measurableSet_Ioc.prod hE_meas)
      · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
        exact (hMq p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩).trans (le_max_left _ _)
    have hqs_sq_int : Integrable (fun p => qs p ^ 2) (cylMeasure (N / lam) P) := by
      have hfin_s : IsFiniteMeasure (cylMeasure (N / lam) P) := by
        dsimp only [cylMeasure]
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N / lam)))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        infer_instance
      have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * (N / lam)) ×ˢ P.E) :=
        isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
      obtain ⟨Ms, hMs⟩ := hcomp.exists_bound_of_continuousOn
        ((hqs_cd1.continuousOn.pow 2).mono fun p hp => ⟨trivial, hp.2⟩)
      refine (integrable_const (max Ms 0)).mono' ?_ ?_
      · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
        exact ((hqs_cd1.continuousOn.pow 2).mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
          (measurableSet_Ioc.prod hE_meas)
      · dsimp only [cylMeasure]; rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hE_meas)] with p hp
        exact (hMs p ⟨Ioc_subset_Icc_self hp.1, hp.2⟩).trans (le_max_left _ _)
    have hch : ∫ p, qs p ^ 2 ∂(cylMeasure (N / lam) P) = lam⁻¹ * ∫ p, q p ^ 2 ∂(cylMeasure N P) := by
      dsimp only [cylMeasure, qs]
      rw [integral_prod _ hqs_sq_int, integral_prod _ hq_sq_int]
      have h1d := intervalIntegral.integral_comp_mul_left
        (f := fun x : ℝ => ∫ y in P.E, q (x, y) ^ 2) (a := (0 : ℝ)) (b := 2 * π * (N / lam)) (c := lam)
      rw [mul_zero, show lam * (2 * π * (N / lam)) = 2 * π * N by field_simp,
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * (N / lam)),
        intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N), smul_eq_mul] at h1d
      exact h1d hlam_pos.ne'
    change ∫ p, qs p ^ 2 ∂(cylMeasure (N / lam) P) ≤ (√2 * A) ^ 2
    rw [hch]
    have hinv : lam⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith
    calc lam⁻¹ * ∫ p, q p ^ 2 ∂(cylMeasure N P) ≤ 2 * A ^ 2 := mul_le_mul hinv hq_L2
          (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
      _ = (√2 * A) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  obtain ⟨hgt_int, hgt_weak⟩ := hTail (div_pos hN hlam_pos) hd hZs_per (hδs_min.trans (min_le_left _ _))
    (by rw [← hE]; exact hZs_cm.1) (by rw [← hE]; exact hZs_cm.2) hqs_per
    (by rw [← hE]; exact hqs_cd1) hqs_L2
  let gt : ℝ × ℝ → ℝ := fun a => dxT ϱ (some d) 1 P Zs qs a - dxT ϱ none 1 P Zs qs a
  have hgt_eq : gt = fun a =>
      deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
        Gcut ϱ d (x - x', a.2 - y' + Zs (x, a.2) - Zs (x', y')) * qs (x', y')) a.1 -
      limUnder atTop (fun d' =>
        deriv (fun x => ∫ x', ∫ y' in Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi,
          Gcut ϱ d' (x - x', a.2 - y' + Zs (x, a.2) - Zs (x', y')) * qs (x', y')) a.1) := by
    ext a; dsimp only [gt, dxT, Tcut]; simp_rw [div_one, ← hE]
  have hgt_int' : Integrable gt (cylMeasure (N / lam) P) := by
    rw [hgt_eq]; dsimp only [cylMeasure]; rwa [hE]
  have hgt_per : PerX (N / lam) gt := by
    have hT_per : ∀ d' : ℝ, PerX (N / lam) (Tcut ϱ d' 1 P Zs qs) := fun d' a => by
      dsimp only [Tcut]; simp_rw [div_one, hZs_per a]
      have hfn : (fun x' => ∫ y' in P.E, Gcut ϱ d' (a.1 + 2 * π * (N / lam) - x', a.2 - y' + Zs a - Zs (x', y')) * qs (x', y')) =
          fun x' => (fun u => ∫ y' in P.E, Gcut ϱ d' (a.1 - u, a.2 - y' + Zs a - Zs (u, y')) * qs (u, y'))
            (x' - 2 * π * (N / lam)) := by
        ext x'; congr 1; ext y'
        have h1 : a.1 + 2 * π * (N / lam) - x' = a.1 - (x' - 2 * π * (N / lam)) := by ring
        have h2 : Zs (x', y') = Zs (x' - 2 * π * (N / lam), y') := by
          have := hZs_per (x' - 2 * π * (N / lam), y'); dsimp only at this; rwa [sub_add_cancel] at this
        have h3 : qs (x', y') = qs (x' - 2 * π * (N / lam), y') := by
          have := hqs_per (x' - 2 * π * (N / lam), y'); dsimp only at this; rwa [sub_add_cancel] at this
        rw [h1, h2, h3]
      rw [hfn]
      exact integral_sub_right_eq_self (fun u => ∫ y' in P.E,
        Gcut ϱ d' (a.1 - u, a.2 - y' + Zs a - Zs (u, y')) * qs (u, y')) (2 * π * (N / lam))
    have hD_per : ∀ d' : ℝ, PerX (N / lam) (dxT ϱ (some d') 1 P Zs qs) := fun d' a => by
      dsimp only [dxT]
      have hfn : (fun x => Tcut ϱ d' 1 P Zs qs (x + 2 * π * (N / lam), a.2)) =
          fun x => Tcut ϱ d' 1 P Zs qs (x, a.2) := funext fun x => hT_per d' (x, a.2)
      have h := deriv_comp_add_const (f := fun x => Tcut ϱ d' 1 P Zs qs (x, a.2)) (2 * π * (N / lam)) a.1
      rw [hfn] at h; exact h.symm
    intro a; dsimp only [gt]
    rw [hD_per d a]
    congr 1; dsimp only [dxT]; congr 1; funext d'; exact hD_per d' a
  -- On `a.2 ∈ P.E`, `lam * dxT (some d) lam - lam * dxT none lam = gt (a.1 / lam, a.2)`!
  have hf_ae : (fun a : ℝ × ℝ => lam * dxT ϱ (some d) lam P Z q a - lam * dxT ϱ none lam P Z q a) =ᵐ[cylMeasure N P]
      (fun a => gt (a.1 / lam, a.2)) := by
    have haeE : ∀ᵐ a : ℝ × ℝ ∂(cylMeasure N P), a.2 ∈ P.E :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
    filter_upwards [haeE] with a haE
    dsimp only [gt]
    rw [dxT_scaleX_cut ϱ d hlam_pos P Z q a, hdxT_none_eq a haE, mul_inv_cancel_left₀ hlam_pos.ne']
  have hPpos : 0 < 2 * π * N := by positivity
  have hgt_per' : ∀ x y, gt (x + 2 * π * N / lam, y) = gt (x, y) := fun x y => by
    rw [show 2 * π * N / lam = 2 * π * (N / lam) by ring]; exact hgt_per (x, y)
  have hgt_int_1 : Integrable gt ((volume.restrict (Ioc 0 ((1 : ℕ) * (2 * π * N / lam)))).prod (volume.restrict P.E)) := by
    rw [show (1 : ℕ) * (2 * π * N / lam) = 2 * π * (N / lam) by simp; ring]; exact hgt_int'
  have hfin_N : IsFiniteMeasure (cylMeasure N P) := by
    dsimp only [cylMeasure]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    infer_instance
  -- Integrability via `Rescale.test_scale_down` at `K = 1, φ = 0`
  have hint_gt_sc : Integrable (fun a => gt (a.1 / lam, a.2)) (cylMeasure N P) :=
    (Rescale.test_scale_down hPpos hlam_pos (K := 1) le_rfl hE_meas hgt_per' hgt_int_1
      (φ := fun _ => (0 : ℝ)) contDiff_const (fun _ _ => rfl) (by simp) (by simp)
      (fun _ _ => ⟨0, fun _ => by simp⟩)).2.2.2.2.1
  refine ⟨hint_gt_sc.congr hf_ae.symm, ?_⟩
  -- Bound each `weakL2 N P i j` for `i + j ≤ m`!
  have hw_le : ∀ i j : ℕ, i + j ≤ m →
      weakL2 N P i j (fun a => lam * dxT ϱ (some d) lam P Z q a - lam * dxT ϱ none lam P Z q a) ^ 2 ≤
        ENNReal.ofReal (((2 : ℝ) ^ (m + 3) * C_t * A / d) ^ 2) := by
    intro i j hij
    have h1 : weakL2 N P i j (fun a => lam * dxT ϱ (some d) lam P Z q a - lam * dxT ϱ none lam P Z q a) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (m + 3) * C_t * A / d) := by
      refine iSup_le fun ⟨φ, htest, hL2⟩ => ?_
      have hcongr : ∫ a, (lam * dxT ϱ (some d) lam P Z q a - lam * dxT ϱ none lam P Z q a) * dxy i j φ a ∂(cylMeasure N P) =
          ∫ a, gt (a.1 / lam, a.2) * dxy i j φ a ∂(cylMeasure N P) :=
        integral_congr_ae (hf_ae.mono fun a ha => by dsimp only at ha ⊢; rw [ha])
      rw [hcongr]
      obtain ⟨M0, hM0⟩ := isTest_bdd_dxy hN hP htest 0 0
      have hφ_sq_int : Integrable (fun a => φ a ^ 2) (cylMeasure N P) :=
        Integrable.of_bound (htest.1.continuous.pow 2).aestronglyMeasurable ((max 0 M0) ^ 2)
          (Eventually.of_forall fun a => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((show |φ a| ≤ M0 by simpa [dxy] using hM0 a).trans (le_max_right _ _)) 2)
      obtain ⟨hsm_t, hper_t, hzero_t, hL2_t, _, hid_t⟩ :=
        Rescale.test_scale_down hPpos hlam_pos (K := 1) le_rfl hE_meas hgt_per' hgt_int_1
          htest.1 (fun x y => htest.2.1 (x, y)) hL2 hφ_sq_int (fun a b => isTest_bdd_dxy hN hP htest a b)
      let φt : ℝ × ℝ → ℝ := fun a => (√((1 : ℕ) / lam))⁻¹ * φ (lam * a.1, a.2)
      have hid := hid_t i j
      rw [show (1 : ℕ) * (2 * π * N / lam) = 2 * π * (N / lam) by simp; ring] at hper_t hL2_t hid
      have hweak_t : |∫ a, gt a * dxy i j φt a ∂(cylMeasure (N / lam) P)| ≤ C_t * |√2 * A| / d := by
        rw [hgt_eq]
        dsimp only [cylMeasure]; rw [hE]
        refine hgt_weak i j hij φt hsm_t (fun a => hper_t a.1 a.2) ?_ (by rw [← hE]; exact hL2_t)
        obtain ⟨δφ, hδφ, hzφ⟩ := htest.2.2
        exact ⟨δφ, hδφ, fun a ha => hzero_t a (fun x => hzφ (x, a.2) ha)⟩
      refine ENNReal.ofReal_le_ofReal ?_
      change |∫ a, gt (a.1 / lam, a.2) * iteratedFDeriv ℝ (i + j) φ a _ ∂_| ≤ _
      dsimp only [cylMeasure]
      rw [hid, abs_mul, abs_of_nonneg (by positivity)]
      have hfac1 : (√((1 : ℕ) : ℝ))⁻¹ * (√lam / lam ^ i) ≤ √2 * (2 : ℝ) ^ m := by
        simp only [Nat.cast_one, Real.sqrt_one, inv_one, one_mul]
        have hrt : √lam ≤ √2 := Real.sqrt_le_sqrt hlam_hi
        have hpow : (lam ^ i)⁻¹ ≤ (2 : ℝ) ^ m := by
          rw [← inv_pow]
          have hinv2 : lam⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith
          calc lam⁻¹ ^ i ≤ (2 : ℝ) ^ i := pow_le_pow_left₀ (by positivity) hinv2 i
            _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_eq_mul_inv]; exact mul_le_mul hrt hpow (by positivity) (by positivity)
      have hfac2 : C_t * |√2 * A| / d = √2 * C_t * A / d := by
        rw [abs_of_nonneg (by positivity : 0 ≤ √2 * A)]; ring
      calc (√((1 : ℕ) : ℝ))⁻¹ * (√lam / lam ^ i) * |∫ a, gt a * dxy i j φt a ∂(cylMeasure (N / lam) P)|
          ≤ (√2 * (2 : ℝ) ^ m) * (√2 * C_t * A / d) :=
            mul_le_mul hfac1 (by rwa [hfac2] at hweak_t) (abs_nonneg _) (by positivity)
        _ = (√2 * √2) * ((2 : ℝ) ^ m * C_t * A / d) := by ring
        _ = 2 * (2 : ℝ) ^ m * C_t * A / d := by rw [Real.mul_self_sqrt (by norm_num)]; ring
        _ ≤ (2 : ℝ) ^ (m + 3) * C_t * A / d := by
            have : (2 : ℝ) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 3) := by rw [pow_add]; norm_num; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m]
            gcongr
    calc weakL2 N P i j _ ^ 2
        ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 3) * C_t * A / d) ^ 2 := pow_le_pow_left h1 2
      _ = ENNReal.ofReal (((2 : ℝ) ^ (m + 3) * C_t * A / d) ^ 2) := (ENNReal.ofReal_pow (by positivity) 2).symm
  unfold hmSq
  have hsum_le : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        weakL2 N P i j (fun a => lam * dxT ϱ (some d) lam P Z q a - lam * dxT ϱ none lam P Z q a) ^ 2 ≤
      ∑ _i ∈ Finset.range (m + 1), ∑ _j ∈ Finset.range (m + 1), ENNReal.ofReal (((2 : ℝ) ^ (m + 3) * C_t * A / d) ^ 2) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_le : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    calc ∑ j ∈ Finset.range (min m (m - i) + 1), _
        ≤ ∑ _j ∈ Finset.range (min m (m - i) + 1), ENNReal.ofReal (((2 : ℝ) ^ (m + 3) * C_t * A / d) ^ 2) :=
          Finset.sum_le_sum fun j hj => hw_le i j (by
            have hj_le : j ≤ min m (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            have : j ≤ m - i := hj_le.trans (min_le_right _ _); omega)
      _ ≤ ∑ _j ∈ Finset.range (m + 1), ENNReal.ofReal (((2 : ℝ) ^ (m + 3) * C_t * A / d) ^ 2) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _)))
  refine hsum_le.trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  dsimp only [C]; ring_nf; exact le_rfl

/-! ### 3. Horizontal Lipschitz bound for `Tcut` and 100% unconditional `projT_dxT_diff_projT_L2` -/

/-- Elementary triangle bound: if `|h| ≤ rad (u, v) / 2`, then `rad (u, v) / 2 ≤ rad (u, v + h)`. -/
lemma rad_add_ge_half {u v h : ℝ} (hh : |h| ≤ rad (u, v) / 2) :
    rad (u, v) / 2 ≤ rad (u, v + h) := by
  have hr0 : 0 ≤ rad (u, v) := Real.sqrt_nonneg _
  have hsq : rad (u, v) ^ 2 ≤ (rad (u, v + h) + |h|) ^ 2 := by
    have h1 : |v| ≤ |v + h| + |h| := by simpa [add_sub_cancel_right] using abs_sub (v + h) h
    have h2 : |v + h| ≤ rad (u, v + h) := by
      dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
    have h3 : v ^ 2 ≤ (|v + h| + |h|) ^ 2 := by rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg v) h1 2
    have h4 : (|v + h| + |h|) ^ 2 = (v + h) ^ 2 + 2 * |v + h| * |h| + h ^ 2 := by rw [add_sq, sq_abs, sq_abs]
    dsimp only [rad] at h2 ⊢
    have h5 : 2 * |v + h| * |h| ≤ 2 * √(u ^ 2 + (v + h) ^ 2) * |h| := by gcongr
    rw [Real.sq_sqrt (by positivity), add_sq, Real.sq_sqrt (by positivity), sq_abs]
    nlinarith [abs_nonneg h]
  have h2 : 0 ≤ rad (u, v + h) + |h| := add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  linarith [(sq_le_sq₀ hr0 h2).1 hsq]

/-- Elementary MVT bound for `t ↦ (rad (u, v + t))⁻¹` on `|t| ≤ rad (u, v) / 2`:
`|(rad (u, v + h₁))⁻¹ - (rad (u, v + h₂))⁻¹| ≤ 4 * (rad (u, v))⁻¹ ^ 2 * |h₁ - h₂|`. -/
lemma invRad_sub_le_of_half {u v h₁ h₂ : ℝ}
    (hh₁ : |h₁| ≤ rad (u, v) / 2) (hh₂ : |h₂| ≤ rad (u, v) / 2) :
    |(rad (u, v + h₁))⁻¹ - (rad (u, v + h₂))⁻¹| ≤ 4 * (rad (u, v))⁻¹ ^ 2 * |h₁ - h₂| := by
  set r := rad (u, v)
  by_cases hr0 : r = 0
  · have hh10 : h₁ = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
    have hh20 : h₂ = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
    rw [hh10, hh20, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (abs_nonneg _)
  · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let ψ : ℝ → ℝ := fun t => (u ^ 2 + (v + t) ^ 2) ^ (-(1 / 2 : ℝ))
    let ψ' : ℝ → ℝ := fun t => -(v + t) * (u ^ 2 + (v + t) ^ 2) ^ (-(3 / 2 : ℝ))
    have hrad_t : ∀ t ∈ Icc (-(r / 2)) (r / 2), r / 2 ≤ rad (u, v + t) :=
      fun t ht => rad_add_ge_half (abs_le.2 ht)
    have hψ_hd : ∀ t ∈ Icc (-(r / 2)) (r / 2), HasDerivAt ψ (ψ' t) t := fun t ht => by
      have hrt : 0 < √(u ^ 2 + (v + t) ^ 2) := lt_of_lt_of_le (div_pos hrpos two_pos) (hrad_t t ht)
      have hpos_t : 0 < u ^ 2 + (v + t) ^ 2 := by
        by_contra hle; push Not at hle; rw [Real.sqrt_eq_zero_of_nonpos hle] at hrt; exact lt_irrefl 0 hrt
      have hg : HasDerivAt (fun s => u ^ 2 + (v + s) ^ 2) (2 * (v + t)) t := by
        have h1 : HasDerivAt (fun s => v + s) 1 t := by simpa using (hasDerivAt_id t).const_add v
        simpa [mul_one, pow_one] using (h1.pow 2).const_add (u ^ 2)
      refine (hg.rpow_const (Or.inl hpos_t.ne')).congr_deriv ?_
      dsimp only [ψ']; norm_num; ring
    have hψ'_bd : ∀ t ∈ Icc (-(r / 2)) (r / 2), ‖ψ' t‖ ≤ 4 * r⁻¹ ^ 2 := fun t ht => by
      have hrt : r / 2 ≤ √(u ^ 2 + (v + t) ^ 2) := hrad_t t ht
      have hrt_pos : 0 < √(u ^ 2 + (v + t) ^ 2) := lt_of_lt_of_le (by positivity) hrt
      have hvt : |v + t| ≤ √(u ^ 2 + (v + t) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
      have hrp : (u ^ 2 + (v + t) ^ 2) ^ (-(3 / 2 : ℝ)) = (√(u ^ 2 + (v + t) ^ 2) ^ 3)⁻¹ := by
        have hsq : u ^ 2 + (v + t) ^ 2 = √(u ^ 2 + (v + t) ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        conv_lhs => rw [hsq]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Real.sqrt_nonneg _)]
        have : ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((3 : ℕ) : ℝ) := by push_cast; norm_num
        rw [this, Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_natCast]
      rw [Real.norm_eq_abs]; dsimp only [ψ']
      rw [abs_mul, abs_neg, hrp, abs_of_pos (inv_pos.2 (pow_pos hrt_pos 3))]
      calc |v + t| * (√(u ^ 2 + (v + t) ^ 2) ^ 3)⁻¹
          ≤ √(u ^ 2 + (v + t) ^ 2) * (√(u ^ 2 + (v + t) ^ 2) ^ 3)⁻¹ := by gcongr
        _ = (√(u ^ 2 + (v + t) ^ 2) ^ 2)⁻¹ := by field_simp [hrt_pos.ne']
        _ ≤ ((r / 2) ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hrt 2)
        _ = 4 * r⁻¹ ^ 2 := by field_simp [hrpos.ne']; ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := ψ) (f' := ψ')
      (s := Icc (-(r / 2)) (r / 2)) (C := 4 * r⁻¹ ^ 2) (x := h₂) (y := h₁)
      (fun t ht => (hψ_hd t ht).hasDerivWithinAt) hψ'_bd (convex_Icc _ _) (abs_le.1 hh₂) (abs_le.1 hh₁)
    have hψ_eq : ∀ t : ℝ, ψ t = (rad (u, v + t))⁻¹ := fun t => by
      dsimp only [ψ, rad]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    simpa [hψ_eq, Real.norm_eq_abs] using hmv

/-- Horizontal differentiability and uniform Lipschitz bound in `x` for `Tcut ϱ d lam P Z q (·, y)`
at `y ∈ P.E`, for `d ≥ max (4 * (P.hi + 1)) 12`, `lam ∈ [1/2, 2]`, `PerX N` `C²`-small `Z`,
and `PerX N` `C¹` `q`. -/
theorem Tcut_diff_and_lip_x (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {N d lam : ℝ}, 0 < N → max (4 * (P.hi + 1)) 12 ≤ d → (1 / 2 ≤ lam ∧ lam ≤ 2) →
        ∀ {Z q : ℝ × ℝ → ℝ} {δ : ℝ},
          PerX N Z → 0 ≤ δ → δ ≤ ε → CmLe P 2 Z δ →
          PerX N q → ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) →
          ∀ y ∈ P.E,
            Differentiable ℝ (fun x => Tcut ϱ d lam P Z q (x, y)) ∧
            ∃ M : ℝ, 0 ≤ M ∧ ∀ x₁ x₂ : ℝ,
              |Tcut ϱ d lam P Z q (x₁, y) - Tcut ϱ d lam P Z q (x₂, y)| ≤ M * |x₁ - x₂| := by
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨C_ext2, hC_ext2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2
  obtain ⟨C_ext1, hC_ext1_pos, hExt1⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 1
  obtain ⟨C_sc, hC_sc_pos, hSc⟩ := cmLe_scaleX hP 2
  let K_sc : ℝ := C_sc * (2 : ℝ) ^ 2
  have hK_sc_pos : 0 < K_sc := by dsimp only [K_sc]; positivity
  let ε : ℝ := (4 * C_ext2 * K_sc)⁻¹
  refine ⟨ε, by dsimp only [ε]; positivity, ?_⟩
  intro N d lam hN hd ⟨hlam_lo, hlam_hi⟩ Z q δ hZ_per hδ0 hδε hZ_cm hq_per hq_cd1 y hyE
  have hlam_pos : 0 < lam := by linarith
  have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hd)
  let Zs : ℝ × ℝ → ℝ := fun w => Z (lam * w.1, w.2)
  let qs : ℝ × ℝ → ℝ := fun w => q (lam * w.1, w.2)
  have hZs_per : PerX (N / lam) Zs := fun w => by
    dsimp only [Zs]; rw [show lam * (w.1 + 2 * π * (N / lam)) = lam * w.1 + 2 * π * N by field_simp]
    exact hZ_per (lam * w.1, w.2)
  have hqs_per : PerX (N / lam) qs := fun w => by
    dsimp only [qs]; rw [show lam * (w.1 + 2 * π * (N / lam)) = lam * w.1 + 2 * π * N by field_simp]
    exact hq_per (lam * w.1, w.2)
  have hZs_cm : CmLe P 2 Zs (K_sc * δ) :=
    cmLe_mono (hSc hlam_pos hδ0 hZ_cm) (by
      have hpow : (max 1 lam) ^ 2 ≤ (2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le (by norm_num) hlam_hi) 2
      dsimp only [K_sc]; gcongr)
  have hqs_cd1 : ContDiffOn ℝ (1 : ℕ) qs (univ ×ˢ P.E) := by
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    exact hq_cd1.comp L.contDiff.contDiffOn fun w hw => ⟨trivial, hw.2⟩
  let Ze : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 Zs
  have hZe_res := hExt2 Zs (K_sc * δ) (mul_nonneg hK_sc_pos.le hδ0) (by rw [← hE]; exact hZs_cm.1) (by rw [← hE]; exact hZs_cm.2)
  have hZe_bd : ∀ i ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i Ze p‖ ≤ 1 / 4 := fun i hi p => by
    calc ‖iteratedFDeriv ℝ i Ze p‖ ≤ C_ext2 * (K_sc * δ) := hZe_res.2 i hi p
      _ ≤ C_ext2 * (K_sc * ε) := by gcongr
      _ = 1 / 4 := by dsimp only [ε]; field_simp [hC_ext2_pos.ne', hK_sc_pos.ne']
  have hZe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, Ze p = Zs p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 Zs (by rw [← hE]; exact hp.2)
  have hP_pos : 0 < 2 * π * (N / lam) := by positivity
  have hqs_c1_bdd : ∃ Mq : ℝ, 0 ≤ Mq ∧
      ∀ i ≤ 1, ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ i qs (univ ×ˢ P.E) p‖ ≤ Mq := by
    have hK_comp : IsCompact (Icc (0 : ℝ) (2 * π * (N / lam)) ×ˢ P.E) :=
      isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
    have hE_ud : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
      rw [hE]
      exact uniqueDiffOn_univ.prod (fun y' hy' => hy'.elim
        (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y' h).mono subset_union_left)
        (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y' h).mono subset_union_right))
    obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn
      ((hqs_cd1.continuousOn_iteratedFDerivWithin (m := 0) (by simp) hE_ud).norm.mono (Set.prod_mono (subset_univ _) Subset.rfl))
    obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn
      ((hqs_cd1.continuousOn_iteratedFDerivWithin (m := 1) le_rfl hE_ud).norm.mono (Set.prod_mono (subset_univ _) Subset.rfl))
    refine ⟨max 0 (max M0 M1), le_max_left _ _, fun i hi p hp => ?_⟩
    let k : ℤ := ⌊p.1 / (2 * π * (N / lam))⌋
    let r : ℝ := p.1 - (k : ℝ) * (2 * π * (N / lam))
    have hr0 : 0 ≤ r := by
      have := (le_div_iff₀ hP_pos).1 (Int.floor_le (p.1 / (2 * π * (N / lam)))); dsimp only [r]; linarith
    have hrP : r ≤ 2 * π * (N / lam) := by
      have := (div_lt_iff₀ hP_pos).1 (Int.lt_floor_add_one (p.1 / (2 * π * (N / lam)))); dsimp only [r]; linarith
    have hper_shift : ∀ w : ℝ × ℝ, qs (w + ((k : ℝ) * (2 * π * (N / lam)), (0 : ℝ))) = qs w := fun w => by
      have hp_per : Function.Periodic (fun x => qs (x, w.2)) (2 * π * (N / lam)) := fun x => hqs_per (x, w.2)
      simpa [Prod.add_def, zsmul_eq_mul, add_comm] using hp_per.int_mul k w.1
    have hvadd_eq : (((k : ℝ) * (2 * π * (N / lam)), (0 : ℝ)) +ᵥ ((univ : Set ℝ) ×ˢ P.E)) = (univ : Set ℝ) ×ˢ P.E := by
      ext w; constructor
      · rintro ⟨v, ⟨_, hvE⟩, rfl⟩; exact ⟨trivial, by simpa using hvE⟩
      · rintro ⟨_, hwE⟩; exact ⟨(w.1 - (k : ℝ) * (2 * π * (N / lam)), w.2), ⟨trivial, hwE⟩, by ext <;> simp⟩
    have hder_shift : iteratedFDerivWithin ℝ i qs ((univ : Set ℝ) ×ˢ P.E) p =
        iteratedFDerivWithin ℝ i qs ((univ : Set ℝ) ×ˢ P.E) (r, p.2) := by
      have hcomp := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (n := i) (f := qs)
        (s := (univ : Set ℝ) ×ˢ P.E) (a := ((k : ℝ) * (2 * π * (N / lam)), (0 : ℝ))) (x := (r, p.2))
      rw [hvadd_eq, show (fun w : ℝ × ℝ => qs (w + ((k : ℝ) * (2 * π * (N / lam)), (0 : ℝ)))) = qs from funext hper_shift,
        show ((r, p.2) + ((k : ℝ) * (2 * π * (N / lam)), (0 : ℝ))) = p from by ext <;> simp [r]] at hcomp
      exact hcomp.symm
    rw [hder_shift]
    have hrp_K : (r, p.2) ∈ Icc (0 : ℝ) (2 * π * (N / lam)) ×ˢ P.E := ⟨⟨hr0, hrP⟩, hp.2⟩
    interval_cases i
    · have h1 := hM0 (r, p.2) hrp_K; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 := hM1 (r, p.2) hrp_K; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨Mq, hMq_nn, hMq1⟩ := hqs_c1_bdd
  let qe : ℝ × ℝ → ℝ := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 1 qs
  have hqe_res := hExt1 qs Mq hMq_nn (by rw [← hE]; exact hqs_cd1) (by rw [← hE]; exact hMq1)
  have hqe_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, qe p = qs p := fun p hp =>
    StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 1 qs (by rw [← hE]; exact hp.2)
  have hT1_diff : Differentiable ℝ (fun u => Tcut ϱ d 1 P Zs qs (u, y)) := fun u => by
    have hdiff := Tcut_differentiableAt_x ϱ hP.lo_pos hP.lo_lt_hi ((le_max_left _ _).trans hd)
      hZe_res.1 hZe_bd hqe_res.1 (mul_nonneg hC_ext1_pos.le hMq_nn) hqe_res.2 (a := (u, y)) hyE.2
    refine hdiff.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    dsimp only [Tcut]; simp_rw [div_one]; congr 1; ext x'
    rw [hE]
    refine setIntegral_congr_ae (measurableSet_Icc.union measurableSet_Icc) (Eventually.of_forall fun y' hy' => ?_)
    have hy'E : y' ∈ P.E := by rw [hE]; exact hy'
    change Gcut ϱ d (x - x', y - y' + Zs (x, y) - Zs (x', y')) * qs (x', y') =
      Gcut ϱ d (x - x', y - y' + Ze (x, y) - Ze (x', y')) * qe (x', y')
    rw [hZe_eq (x, y) ⟨trivial, hyE⟩, hZe_eq (x', y') ⟨trivial, hy'E⟩, hqe_eq (x', y') ⟨trivial, hy'E⟩]
  have hTlam_eq : (fun x => Tcut ϱ d lam P Z q (x, y)) = fun x => Tcut ϱ d 1 P Zs qs (x / lam, y) :=
    funext fun x => Tcut_scaleX ϱ d hlam_pos P Z q (x, y)
  refine ⟨by rw [hTlam_eq]; exact hT1_diff.comp (differentiable_id.div_const lam), ?_⟩
  let μE : Measure (ℝ × ℝ) := volume.prod (volume.restrict P.E)
  have hZe_lip : ∀ p₁ p₂ : ℝ × ℝ, |Ze p₁ - Ze p₂| ≤ (1 / 4) * ‖p₁ - p₂‖ := fun p₁ p₂ => by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := Ze) (f' := fderiv ℝ Ze)
      (s := univ) (C := 1 / 4) (x := p₂) (y := p₁)
      (fun w _ => (hZe_res.1.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      (fun w _ => by rw [← norm_iteratedFDeriv_one]; exact hZe_bd 1 (by omega) w)
      convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using h
  have hZe_d2_lip : ∀ p₁ p₂ : ℝ × ℝ, ‖fderiv ℝ Ze p₁ - fderiv ℝ Ze p₂‖ ≤ (1 / 4) * ‖p₁ - p₂‖ := fun p₁ p₂ =>
    Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fderiv ℝ Ze) (f' := fderiv ℝ (fderiv ℝ Ze))
      (s := univ) (C := 1 / 4) (x := p₂) (y := p₁)
      (fun w _ => ((hZe_res.1.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      (fun w _ => by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hZe_bd 2 le_rfl w)
      convex_univ trivial trivial
  have hqe_lip : ∀ p₁ p₂ : ℝ × ℝ, |qe p₁ - qe p₂| ≤ (C_ext1 * Mq) * ‖p₁ - p₂‖ := fun p₁ p₂ => by
    have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := qe) (f' := fderiv ℝ qe)
      (s := univ) (C := C_ext1 * Mq) (x := p₂) (y := p₁)
      (fun w _ => (hqe_res.1.differentiable (by simp) w).hasFDerivAt.hasFDerivWithinAt)
      (fun w _ => by rw [← norm_iteratedFDeriv_one]; exact hqe_res.2 1 le_rfl w)
      convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using h
  have hqe_bd0 : ∀ p : ℝ × ℝ, |qe p| ≤ C_ext1 * Mq := fun p => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hqe_res.2 0 (Nat.zero_le 1) p
  let Ed : ℝ × ℝ → ℝ := fun z => if |z.1| ≤ d then (rad (z.1, y - z.2))⁻¹ else 0
  have hEd_int : Integrable Ed μE := by
    have hR1 : 1 ≤ max 1 (max d (2 * P.hi)) := le_max_left _ _
    have h2hiR : 2 * P.hi ≤ max 1 (max d (2 * P.hi)) := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨henv_int, _⟩ := integrable_strip_env hR1
    let env : ℝ × ℝ → ℝ := fun z =>
      if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
    have hshift : Integrable (fun z : ℝ × ℝ => env (z.1, y - z.2)) μE := by
      have h1 : Integrable (fun z : ℝ × ℝ => ((univ : Set ℝ) ×ˢ Icc (-max 1 (max d (2 * P.hi))) (max 1 (max d (2 * P.hi)))).indicator env z) volume :=
        (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).2 henv_int
      have h2 := h1.comp_sub_left (0, y)
      have h3 : IntegrableOn (fun z : ℝ × ℝ => env (-z.1, y - z.2)) ((univ : Set ℝ) ×ˢ P.E) volume := by
        refine (h2.integrableOn (s := (univ : Set ℝ) ×ˢ P.E)).congr_fun (fun z hz => ?_) (MeasurableSet.univ.prod hE_meas)
        have hmem : (0, y) - z ∈ (univ : Set ℝ) ×ˢ Icc (-max 1 (max d (2 * P.hi))) (max 1 (max d (2 * P.hi))) := by
          refine ⟨trivial, abs_le.1 ?_⟩
          have : |y - z.2| ≤ 2 * P.hi := (abs_sub y z.2).trans (by linarith [hyE.2, hz.2.2])
          exact this.trans h2hiR
        simpa [Prod.sub_def] using Set.indicator_of_mem hmem env
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h3
      refine h3.congr (Eventually.of_forall fun z => ?_)
      dsimp only [env, rad]; simp only [neg_sq, abs_neg]
      rfl
    have hmeas : Measurable Ed := by
      have hrad : Measurable (fun z : ℝ × ℝ => rad (z.1, y - z.2)) :=
        ((continuous_fst.pow 2).add ((continuous_const.sub continuous_snd).pow 2)).sqrt.measurable
      exact Measurable.ite (measurableSet_le measurable_fst.abs measurable_const) hrad.inv measurable_const
    refine (hshift.const_mul (max 1 (d ^ 2))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z _
    have hnn : 0 ≤ Ed z := by dsimp only [Ed]; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [Ed, env]
    by_cases hx : |z.1| ≤ d
    · simp only [hx, ↓reduceIte]
      by_cases hr : rad (z.1, y - z.2) ≤ 1
      · simp only [hr, ↓reduceIte]; exact le_mul_of_one_le_left (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_max_left _ _)
      · simp only [hr, ↓reduceIte]
        have hinv1 : (rad (z.1, y - z.2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hr)
        by_cases hx1 : |z.1| ≤ 1
        · simp only [hx1, ↓reduceIte]; linarith [le_max_left (1 : ℝ) (d ^ 2)]
        · simp only [hx1, ↓reduceIte]
          have hx_pos : 0 < |z.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hx1)
          have hsq : |z.1| ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hx_pos.le hx 2
          calc (rad (z.1, y - z.2))⁻¹ ≤ 1 := hinv1
            _ = |z.1| ^ 2 * (|z.1| ^ 2)⁻¹ := by field_simp [hx_pos.ne']
            _ ≤ d ^ 2 * (|z.1| ^ 2)⁻¹ := by gcongr
            _ ≤ max 1 (d ^ 2) * (|z.1| ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
    · simp only [hx, ↓reduceIte]
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact inv_nonneg.2 (Real.sqrt_nonneg _)
      · exact zero_le_one
      · positivity
  have hnorm_le_rad : ∀ (u : ℝ) (z : ℝ × ℝ), ‖(u, y) - (u - z.1, z.2)‖ ≤ rad (z.1, y - z.2) := fun u z => by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_sub_cancel, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [rad]; refine max_le ?_ ?_
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - z.2)])
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])
  have hh_half : ∀ (u : ℝ) (z : ℝ × ℝ), |Ze (u, y) - Ze (u - z.1, z.2)| ≤ rad (z.1, y - z.2) / 2 := fun u z => by
    have h1 := hZe_lip (u, y) (u - z.1, z.2)
    have h2 := hnorm_le_rad u z
    have hr0 : 0 ≤ rad (z.1, y - z.2) := Real.sqrt_nonneg _
    linarith
  have hGcut_le : ∀ (u : ℝ) (z : ℝ × ℝ),
      |Gcut ϱ d (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2)))| ≤ 2 * (2 * π)⁻¹ * Ed z := fun u z => by
    dsimp only [Gcut, Ed]
    by_cases hx : |z.1| ≤ d
    · simp only [hx, ↓reduceIte]
      have hϱ1 : |ϱ.toFun (z.1 / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
      have hϱ2 : |ϱ.toFun ((y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))) / d)| ≤ 1 := by
        rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
      have hinv_le : (rad (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))))⁻¹ ≤ 2 * (rad (z.1, y - z.2))⁻¹ := by
        by_cases hr0 : rad (z.1, y - z.2) = 0
        · have hz1 : z.1 = 0 := by
            have := (Real.sqrt_eq_zero (by positivity)).1 (show √(z.1 ^ 2 + (y - z.2) ^ 2) = 0 from hr0)
            nlinarith [sq_nonneg (y - z.2)]
          have hz2 : z.2 = y := by
            have := (Real.sqrt_eq_zero (by positivity)).1 (show √(z.1 ^ 2 + (y - z.2) ^ 2) = 0 from hr0)
            nlinarith [sq_nonneg z.1]
          simp [hz1, hz2, rad]
        · have hrpos : 0 < rad (z.1, y - z.2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
          simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (div_pos hrpos two_pos) (rad_add_ge_half (hh_half u z))
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
        abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_inv]
      change |ϱ.toFun (z.1 / d)| * |ϱ.toFun _| * ((2 * π)⁻¹ * (rad (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))))⁻¹) ≤ _
      have hinv_nn : 0 ≤ (rad (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
      calc |ϱ.toFun (z.1 / d)| * |ϱ.toFun _| * ((2 * π)⁻¹ * (rad _)⁻¹)
          ≤ 1 * 1 * ((2 * π)⁻¹ * (2 * (rad (z.1, y - z.2))⁻¹)) :=
            mul_le_mul (mul_le_mul hϱ1 hϱ2 (abs_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left hinv_le (by positivity))
              (mul_nonneg (by positivity) hinv_nn) (by norm_num)
        _ = 2 * (2 * π)⁻¹ * (rad (z.1, y - z.2))⁻¹ := by ring
    · simp only [hx, ↓reduceIte, mul_zero]
      obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
      have h0 : ϱ.toFun (z.1 / d) = 0 := hsupp _ (le_of_lt (by
        rw [abs_div, abs_of_pos hd_pos]; exact lt_of_lt_of_le hr0 ((one_le_div hd_pos).2 (le_of_not_ge hx))))
      simp [h0]
  let Gf : ℝ → ℝ × ℝ → ℝ := fun u z =>
    Gcut ϱ d (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))) * qe (u - z.1, z.2)
  have hEd_nn : ∀ z, 0 ≤ Ed z := fun z => by dsimp only [Ed]; split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl
  have hGf_int : ∀ u : ℝ, Integrable (Gf u) μE := fun u => by
    have hmeas : AEStronglyMeasurable (Gf u) μE := by
      have hG_meas : Measurable (Gcut ϱ d) := by
        unfold Gcut
        exact ((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).div
          (measurable_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable)
      have hc : Continuous (fun z : ℝ × ℝ => (z.1, y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2)))) :=
        continuous_fst.prodMk ((continuous_const.sub continuous_snd).add (continuous_const.sub
          (hZe_res.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd))))
      exact ((hG_meas.comp hc.measurable).mul
        (hqe_res.1.continuous.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).measurable).aestronglyMeasurable
    refine (hEd_int.const_mul (2 * (2 * π)⁻¹ * (C_ext1 * Mq))).mono' hmeas (Eventually.of_forall fun z => ?_)
    dsimp only [Gf]; rw [Real.norm_eq_abs, abs_mul]
    calc |Gcut ϱ d _| * |qe _|
        ≤ (2 * (2 * π)⁻¹ * Ed z) * (C_ext1 * Mq) :=
          mul_le_mul (hGcut_le u z) (hqe_bd0 _) (abs_nonneg _) (mul_nonneg (by positivity) (hEd_nn z))
      _ = 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * Ed z := by ring
  have hT1_eq : ∀ u : ℝ, Tcut ϱ d 1 P Zs qs (u, y) = ∫ z, Gf u z ∂μE := fun u => by
    rw [integral_prod _ (hGf_int u)]
    dsimp only [Tcut]; simp_rw [div_one]
    have hsub := integral_sub_left_eq_self
      (fun x' => ∫ y' in P.E, Gcut ϱ d (x', y - y' + (Ze (u, y) - Ze (u - x', y'))) * qe (u - x', y')) volume u
    rw [← hsub]
    congr 1; funext x'
    refine setIntegral_congr_ae hE_meas (Eventually.of_forall fun y' hy' => ?_)
    rw [sub_sub_cancel, hZe_eq (u, y) ⟨trivial, hyE⟩, hZe_eq (x', y') ⟨trivial, hy'⟩, hqe_eq (x', y') ⟨trivial, hy'⟩,
      add_sub_assoc]
  let C_lip : ℝ := 4 * (2 * π)⁻¹ * (C_ext1 * Mq)
  let M1 : ℝ := C_lip * ∫ z, Ed z ∂μE
  have hM1_nn : 0 ≤ M1 := mul_nonneg (by dsimp only [C_lip]; positivity) (integral_nonneg hEd_nn)
  refine ⟨M1 / lam, div_nonneg hM1_nn hlam_pos.le, fun x₁ x₂ => ?_⟩
  rw [Tcut_scaleX ϱ d hlam_pos P Z q (x₁, y), Tcut_scaleX ϱ d hlam_pos P Z q (x₂, y)]
  set u₁ := x₁ / lam; set u₂ := x₂ / lam
  rw [hT1_eq u₁, hT1_eq u₂, ← integral_sub (hGf_int u₁) (hGf_int u₂)]
  have hh_diff : ∀ z : ℝ × ℝ,
      |(Ze (u₁, y) - Ze (u₁ - z.1, z.2)) - (Ze (u₂, y) - Ze (u₂ - z.1, z.2))| ≤
        (1 / 4) * rad (z.1, y - z.2) * |u₁ - u₂| := fun z => by
    let φ : ℝ → ℝ := fun u => Ze (u, y) - Ze (u - z.1, z.2)
    let φ' : ℝ → ℝ := fun u => fderiv ℝ Ze (u, y) (1, 0) - fderiv ℝ Ze (u - z.1, z.2) (1, 0)
    have hφ_hd : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u => by
      have ha : HasDerivAt (fun t : ℝ => Ze (t, y)) (fderiv ℝ Ze (u, y) (1, 0)) u := by
        have h0 := (hZe_res.1.differentiable (by simp) (u, y)).hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
        exact h0
      have hb : HasDerivAt (fun t : ℝ => Ze (t - z.1, z.2)) (fderiv ℝ Ze (u - z.1, z.2) (1, 0)) u := by
        have h0 := (hZe_res.1.differentiable (by simp) (u - z.1, z.2)).hasFDerivAt.comp_hasDerivAt u
          (((hasDerivAt_id u).sub_const z.1).prodMk (hasDerivAt_const u z.2))
        exact h0
      exact ha.sub hb
    have hφ'_bd : ∀ u : ℝ, ‖φ' u‖ ≤ (1 / 4) * rad (z.1, y - z.2) := fun u => by
      rw [Real.norm_eq_abs]
      calc |φ' u| = ‖(fderiv ℝ Ze (u, y) - fderiv ℝ Ze (u - z.1, z.2)) (1, 0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ Ze (u, y) - fderiv ℝ Ze (u - z.1, z.2)‖ * ‖((1 : ℝ), (0 : ℝ))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ Ze (u, y) - fderiv ℝ Ze (u - z.1, z.2)‖ := by simp [Prod.norm_def]
        _ ≤ (1 / 4) * ‖(u, y) - (u - z.1, z.2)‖ := hZe_d2_lip _ _
        _ ≤ (1 / 4) * rad (z.1, y - z.2) := by gcongr; exact hnorm_le_rad u z
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ') (s := univ)
      (C := (1 / 4) * rad (z.1, y - z.2)) (x := u₂) (y := u₁) (fun u _ => (hφ_hd u).hasDerivWithinAt)
      (fun u _ => hφ'_bd u) convex_univ trivial trivial
    simpa [φ, Real.norm_eq_abs] using hmv
  have hpt_lip : ∀ᵐ z ∂μE, ‖Gf u₁ z - Gf u₂ z‖ ≤ (C_lip * |u₁ - u₂|) * Ed z := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hzE
    rw [Real.norm_eq_abs]
    have hsplit : Gf u₁ z - Gf u₂ z =
        Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) * (qe (u₁ - z.1, z.2) - qe (u₂ - z.1, z.2)) +
        (Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) -
          Gcut ϱ d (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2)))) * qe (u₂ - z.1, z.2) := by
      dsimp only [Gf]; ring
    rw [hsplit]
    have hT1 : |Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) *
          (qe (u₁ - z.1, z.2) - qe (u₂ - z.1, z.2))| ≤
        2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := by
      rw [abs_mul]
      have hq_d : |qe (u₁ - z.1, z.2) - qe (u₂ - z.1, z.2)| ≤ (C_ext1 * Mq) * |u₁ - u₂| := by
        have h := hqe_lip (u₁ - z.1, z.2) (u₂ - z.1, z.2)
        have hn : ‖(u₁ - z.1, z.2) - (u₂ - z.1, z.2)‖ = |u₁ - u₂| := by
          rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, max_eq_left (norm_nonneg _),
            show u₁ - z.1 - (u₂ - z.1) = u₁ - u₂ by ring, Real.norm_eq_abs]
        rwa [hn] at h
      calc |Gcut ϱ d _| * |qe _ - qe _|
          ≤ (2 * (2 * π)⁻¹ * Ed z) * ((C_ext1 * Mq) * |u₁ - u₂|) :=
            mul_le_mul (hGcut_le u₁ z) hq_d (abs_nonneg _) (mul_nonneg (by positivity) (hEd_nn z))
        _ = 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := by ring
    have hT2 : |(Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) -
          Gcut ϱ d (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2)))) * qe (u₂ - z.1, z.2)| ≤
        2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := by
      rw [abs_mul]
      have hGdiff : |Gcut ϱ d (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) -
            Gcut ϱ d (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2)))| ≤ (2 * π)⁻¹ * |u₁ - u₂| * Ed z := by
        dsimp only [Ed]
        by_cases hx : |z.1| ≤ d
        · simp only [hx, ↓reduceIte]
          have hv_bd : ∀ u : ℝ, |y - z.2 + (Ze (u, y) - Ze (u - z.1, z.2))| ≤ 2 * P.hi + 1 / 2 := fun u => by
            have hza : |Ze (u, y)| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) _
            have hzb : |Ze (u - z.1, z.2)| ≤ 1 / 4 := by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hZe_bd 0 (Nat.zero_le 2) _
            have := abs_add_le (y - z.2) (Ze (u, y) - Ze (u - z.1, z.2))
            have := abs_sub (Ze (u, y)) (Ze (u - z.1, z.2)); have := abs_sub y z.2
            linarith [hyE.2, hzE.2]
          have hd_hi : 4 * (P.hi + 1) ≤ d := (le_max_left _ _).trans hd
          have hϱ_1 : ϱ.toFun ((y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))) / d) = 1 :=
            ϱ.one _ (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith [hv_bd u₁])
          have hϱ_2 : ϱ.toFun ((y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2))) / d) = 1 :=
            ϱ.one _ (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith [hv_bd u₂])
          dsimp only [Gcut]; rw [hϱ_1, hϱ_2, mul_one]
          have hfac : ϱ.toFun (z.1 / d) / (2 * π * rad (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2)))) -
              ϱ.toFun (z.1 / d) / (2 * π * rad (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2)))) =
              (2 * π)⁻¹ * ϱ.toFun (z.1 / d) *
                ((rad (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))))⁻¹ -
                 (rad (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2))))⁻¹) := by ring
          change |ϱ.toFun (z.1 / d) / (2 * π * rad (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2)))) -
              ϱ.toFun (z.1 / d) / (2 * π * rad (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2))))| ≤ _
          rw [hfac, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 * π)⁻¹)]
          have hϱx : |ϱ.toFun (z.1 / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
          have hinv_d : |(rad (z.1, y - z.2 + (Ze (u₁, y) - Ze (u₁ - z.1, z.2))))⁻¹ -
              (rad (z.1, y - z.2 + (Ze (u₂, y) - Ze (u₂ - z.1, z.2))))⁻¹| ≤ |u₁ - u₂| * (rad (z.1, y - z.2))⁻¹ := by
            have h1 := invRad_sub_le_of_half (hh_half u₁ z) (hh_half u₂ z)
            have h2 := hh_diff z
            calc _ ≤ 4 * (rad (z.1, y - z.2))⁻¹ ^ 2 * ((1 / 4) * rad (z.1, y - z.2) * |u₁ - u₂|) :=
                  h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
              _ = |u₁ - u₂| * ((rad (z.1, y - z.2))⁻¹ * ((rad (z.1, y - z.2))⁻¹ * rad (z.1, y - z.2))) := by ring
              _ ≤ |u₁ - u₂| * ((rad (z.1, y - z.2))⁻¹ * 1) := by
                  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Real.sqrt_nonneg _))) (abs_nonneg _)
                  by_cases hr0 : rad (z.1, y - z.2) = 0
                  · simp [hr0]
                  · rw [inv_mul_cancel₀ hr0]
              _ = |u₁ - u₂| * (rad (z.1, y - z.2))⁻¹ := by ring
          calc (2 * π)⁻¹ * |ϱ.toFun (z.1 / d)| * |_ - _|
              ≤ (2 * π)⁻¹ * 1 * (|u₁ - u₂| * (rad (z.1, y - z.2))⁻¹) := by gcongr
            _ = (2 * π)⁻¹ * |u₁ - u₂| * (rad (z.1, y - z.2))⁻¹ := by ring
        · simp only [hx, ↓reduceIte, mul_zero]
          obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
          have h0 : ϱ.toFun (z.1 / d) = 0 := hsupp _ (le_of_lt (by
            rw [abs_div, abs_of_pos hd_pos]; exact lt_of_lt_of_le hr0 ((one_le_div hd_pos).2 (le_of_not_ge hx))))
          simp [Gcut, h0]
      calc |Gcut ϱ d _ - Gcut ϱ d _| * |qe _|
          ≤ ((2 * π)⁻¹ * |u₁ - u₂| * Ed z) * (C_ext1 * Mq) :=
            mul_le_mul hGdiff (hqe_bd0 _) (abs_nonneg _) (mul_nonneg (by positivity) (hEd_nn z))
        _ ≤ 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := by
            have h0 : 0 ≤ (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z :=
              mul_nonneg (by positivity) (hEd_nn z)
            linarith
    calc |Gcut ϱ d _ * _ + (_ - _) * _|
        ≤ |Gcut ϱ d _ * _| + |(_ - _) * _| := abs_add_le _ _
      _ ≤ 2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z +
          2 * (2 * π)⁻¹ * (C_ext1 * Mq) * |u₁ - u₂| * Ed z := add_le_add hT1 hT2
      _ = C_lip * |u₁ - u₂| * Ed z := by dsimp only [C_lip]; ring
  calc |∫ z, (Gf u₁ z - Gf u₂ z) ∂μE|
      ≤ ∫ z, ‖Gf u₁ z - Gf u₂ z‖ ∂μE := (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)
    _ ≤ ∫ z, (C_lip * |u₁ - u₂|) * Ed z ∂μE :=
        integral_mono_ae ((hGf_int u₁).sub (hGf_int u₂)).norm (hEd_int.const_mul _) hpt_lip
    _ = C_lip * |u₁ - u₂| * ∫ z, Ed z ∂μE := integral_const_mul _ _
    _ = M1 * |x₁ / lam - x₂ / lam| := by dsimp only [M1, u₁, u₂]; ring
    _ = M1 / lam * |x₁ - x₂| := by rw [← sub_div, abs_div, abs_of_pos hlam_pos]; ring

/-- Global Lipschitz bound on `univ ×ˢ P.E` (both within each band and across the two bands
`[-P.hi, -P.lo]` and `[P.lo, P.hi]`) from `CmLe P 1 f δ`. -/
lemma cmLe1_strip_lip {P : Profile} (hP : P.IsStrip) {f : ℝ × ℝ → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hf : CmLe P 1 f δ) {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁.2 ∈ P.E) (hp₂ : p₂.2 ∈ P.E) :
    |f p₁ - f p₂| ≤ max 2 (2 / P.lo) * δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hbd0 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |f q| ≤ δ := fun q hq => by
    simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hf.2 0 (Nat.zero_le 1) q ⟨trivial, hq⟩
  have hnorm_le : ‖p₁ - p₂‖ ≤ rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [rad]; refine max_le ?_ ?_
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p₁.2 - p₂.2)])
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p₁.1 - p₂.1)])
  have hband : ∀ (a b : ℝ), a < b → Icc a b ⊆ P.E → p₁.2 ∈ Icc a b → p₂.2 ∈ Icc a b →
      |f p₁ - f p₂| ≤ δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := fun a b hab hsub h1 h2 => by
    have hs_sub : (univ : Set ℝ) ×ˢ Icc a b ⊆ univ ×ˢ P.E := Set.prod_mono Subset.rfl hsub
    have hcd_s : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ Icc a b) := hf.1.mono hs_sub
    have hud_s : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc a b) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
    have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := f)
      (f' := fun q => fderivWithin ℝ f (univ ×ˢ Icc a b) q) (s := univ ×ˢ Icc a b) (C := δ) (x := p₂) (y := p₁)
      (fun q hq => (hcd_s.differentiableOn (by simp) q hq).hasFDerivWithinAt)
      (fun q hq => by
        rw [fderivWithin_subset hs_sub (hud_s q hq) (hf.1.differentiableOn (by simp) q (hs_sub hq)),
          ← norm_iteratedFDerivWithin_one (f := f) (uniqueDiffOn_univ.prod (fun y hy => by
            rw [hE] at hy; rcases hy with h | h
            · exact (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h).mono (by rw [hE]; exact subset_union_left)
            · exact (uniqueDiffOn_Icc hlt y h).mono (by rw [hE]; exact subset_union_right)) q (hs_sub hq))]
        exact hf.2 1 le_rfl q (hs_sub hq))
      (convex_univ.prod (convex_Icc a b)) ⟨trivial, h2⟩ ⟨trivial, h1⟩
    rw [Real.norm_eq_abs] at hmv
    exact hmv.trans (mul_le_mul_of_nonneg_left hnorm_le hδ)
  have h1E := hp₁; have h2E := hp₂; rw [hE] at h1E h2E
  rcases h1E with h1n | h1p <;> rcases h2E with h2n | h2p
  · have h := hband (-P.hi) (-P.lo) (by linarith) (by rw [hE]; exact subset_union_left) h1n h2n
    have h12 : (1 : ℝ) ≤ max 2 (2 / P.lo) := le_trans (by norm_num) (le_max_left 2 (2 / P.lo))
    calc |f p₁ - f p₂| ≤ 1 * δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by rwa [one_mul]
      _ ≤ max 2 (2 / P.lo) * δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hδ) (Real.sqrt_nonneg _)
  · have hdy : 2 * P.lo ≤ |p₁.2 - p₂.2| := by rw [abs_of_neg (by linarith [h1n.2, h2p.1])]; linarith [h1n.2, h2p.1]
    have hr : 2 * P.lo ≤ rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by
      calc 2 * P.lo ≤ |p₁.2 - p₂.2| := hdy
        _ ≤ rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by
            dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p₁.1 - p₂.1)])
    calc |f p₁ - f p₂| ≤ |f p₁| + |f p₂| := abs_sub _ _
      _ ≤ δ + δ := add_le_add (hbd0 p₁ hp₁) (hbd0 p₂ hp₂)
      _ = (1 / P.lo) * δ * (2 * P.lo) := by field_simp [hlo.ne']; ring
      _ ≤ (2 / P.lo) * δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by
          have : 1 / P.lo ≤ 2 / P.lo := by gcongr; norm_num
          gcongr
      _ ≤ max 2 (2 / P.lo) * δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ) (Real.sqrt_nonneg _)
  · have hdy : 2 * P.lo ≤ |p₁.2 - p₂.2| := by rw [abs_of_pos (by linarith [h1p.1, h2n.2])]; linarith [h1p.1, h2n.2]
    have hr : 2 * P.lo ≤ rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by
      calc 2 * P.lo ≤ |p₁.2 - p₂.2| := hdy
        _ ≤ rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by
            dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (p₁.1 - p₂.1)])
    calc |f p₁ - f p₂| ≤ |f p₁| + |f p₂| := abs_sub _ _
      _ ≤ δ + δ := add_le_add (hbd0 p₁ hp₁) (hbd0 p₂ hp₂)
      _ = (1 / P.lo) * δ * (2 * P.lo) := by field_simp [hlo.ne']; ring
      _ ≤ (2 / P.lo) * δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by
          have : 1 / P.lo ≤ 2 / P.lo := by gcongr; norm_num
          gcongr
      _ ≤ max 2 (2 / P.lo) * δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ) (Real.sqrt_nonneg _)
  · have h := hband P.lo P.hi hlt (by rw [hE]; exact subset_union_right) h1p h2p
    have h12 : (1 : ℝ) ≤ max 2 (2 / P.lo) := le_trans (by norm_num) (le_max_left 2 (2 / P.lo))
    calc |f p₁ - f p₂| ≤ 1 * δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) := by rwa [one_mul]
      _ ≤ max 2 (2 / P.lo) * δ * rad (p₁.1 - p₂.1, p₁.2 - p₂.2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hδ) (Real.sqrt_nonneg _)

/-- Scaling comparison between `rad (u / lam, v)` and `rad (u, v)` for `lam ∈ [1/2, 2]`:
`(1/2) * rad (u, v) ≤ rad (u / lam, v) ≤ 2 * rad (u, v)`. -/
lemma rad_div_lam_bounds {u v lam : ℝ} (hlo : 1 / 2 ≤ lam) (hhi : lam ≤ 2) :
    rad (u, v) / 2 ≤ rad (u / lam, v) ∧ rad (u / lam, v) ≤ 2 * rad (u, v) := by
  have hlam : 0 < lam := by linarith
  have hinv_lo : 1 / 2 ≤ lam⁻¹ := by rw [one_div, inv_le_inv₀ (by norm_num) hlam]; linarith
  have hinv_hi : lam⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam (by norm_num)]; linarith
  dsimp only [rad]
  constructor
  · rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = √((1 / 2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]; norm_num,
      ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (1 / 2 : ℝ) ^ 2 * u ^ 2 ≤ (u / lam) ^ 2 := by
      conv_rhs => rw [div_eq_mul_inv, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hinv_lo 2) (sq_nonneg u)
    nlinarith [sq_nonneg v]
  · rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (u / lam) ^ 2 ≤ 2 ^ 2 * u ^ 2 := by
      rw [div_eq_mul_inv, mul_pow, mul_comm (u ^ 2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hinv_hi 2) (sq_nonneg u)
    nlinarith [sq_nonneg v]

/-- Comparison of the `r_lam⁻¹ / r_lam⁻³` envelope against the `lam = 1` envelope `env_r1_r3`. -/
lemma env_r1_r3_lam_le {u v lam hi : ℝ} (hlo : 1 / 2 ≤ lam) (hhi : lam ≤ 2) (hv : |v| ≤ 2 * hi) :
    (if rad (u / lam, v) ≤ 1 then (rad (u / lam, v))⁻¹ else (rad (u / lam, v))⁻¹ ^ 3) ≤
      16 * (if |v| ≤ 2 * hi then (if rad (u, v) ≤ 1 then (rad (u, v))⁻¹ else (rad (u, v))⁻¹ ^ 3) else 0) := by
  simp only [hv, ↓reduceIte]
  obtain ⟨hr_lo, hr_hi⟩ := rad_div_lam_bounds (u := u) (v := v) hlo hhi
  have hr_nn : 0 ≤ rad (u, v) := Real.sqrt_nonneg _
  have hrl_nn : 0 ≤ rad (u / lam, v) := Real.sqrt_nonneg _
  by_cases hrl : rad (u / lam, v) ≤ 1
  · simp only [hrl, ↓reduceIte]
    by_cases hr : rad (u, v) ≤ 1
    · simp only [hr, ↓reduceIte]
      by_cases hr0 : rad (u, v) = 0
      · have hu0 : u = 0 := by
          have := (Real.sqrt_eq_zero (by positivity)).1 (show √(u ^ 2 + v ^ 2) = 0 from hr0)
          nlinarith [sq_nonneg v]
        have hv0 : v = 0 := by
          have := (Real.sqrt_eq_zero (by positivity)).1 (show √(u ^ 2 + v ^ 2) = 0 from hr0)
          nlinarith [sq_nonneg u]
        simp [hu0, hv0, rad]
      · have hrp : 0 < rad (u, v) := lt_of_le_of_ne hr_nn (Ne.symm hr0)
        have h1 : (rad (u / lam, v))⁻¹ ≤ 2 * (rad (u, v))⁻¹ := by
          simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (div_pos hrp two_pos) hr_lo
        linarith [inv_nonneg.2 hr_nn]
    · simp only [hr, ↓reduceIte]
      have hr1 : 1 < rad (u, v) := lt_of_not_ge hr
      have hr2 : rad (u, v) ≤ 2 := by linarith
      have hrl_ge : 1 / 2 ≤ rad (u / lam, v) := by linarith
      have h1 : (rad (u / lam, v))⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have h2 : (1 / 2 : ℝ) ^ 3 ≤ (rad (u, v))⁻¹ ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by rw [one_div, inv_le_inv₀ (by norm_num) (by linarith)]; linarith) 3
      linarith [show (16 : ℝ) * (1 / 2 : ℝ) ^ 3 = 2 by norm_num]
  · simp only [hrl, ↓reduceIte]
    have hrl1 : 1 < rad (u / lam, v) := lt_of_not_ge hrl
    by_cases hr : rad (u, v) ≤ 1
    · simp only [hr, ↓reduceIte]
      have hinv1 : (rad (u / lam, v))⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.2 hrl_nn) (inv_le_one_of_one_le₀ hrl1.le)
      have hr_pos : 0 < rad (u, v) := by linarith
      have h1 : 1 ≤ (rad (u, v))⁻¹ := one_le_inv₀ hr_pos |>.2 hr
      linarith
    · simp only [hr, ↓reduceIte]
      have hrp : 0 < rad (u, v) := lt_of_lt_of_le zero_lt_one (le_of_not_ge hr)
      have h1 : (rad (u / lam, v))⁻¹ ≤ 2 * (rad (u, v))⁻¹ := by
        simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (div_pos hrp two_pos) hr_lo
      have h2 : (rad (u / lam, v))⁻¹ ^ 3 ≤ 8 * (rad (u, v))⁻¹ ^ 3 := by
        calc (rad (u / lam, v))⁻¹ ^ 3 ≤ (2 * (rad (u, v))⁻¹) ^ 3 :=
              pow_le_pow_left₀ (inv_nonneg.2 hrl_nn) h1 3
          _ = 8 * (rad (u, v))⁻¹ ^ 3 := by ring
      linarith [pow_nonneg (inv_nonneg.2 hr_nn) 3]

/-- Finite sum pulls out of Bochner integral (general measure). -/
lemma integral_finset_sum_mu {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  suffices h : Integrable (fun a => ∑ i ∈ s, f i a) μ ∧
      (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert i s hi ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hi_int := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hi_int.add hs_int, by rw [integral_add hi_int hs_int, hs_eq]⟩

/-- 2D quadratic Taylor bound for `(rad (u, v + h))⁻¹` around `h = 0` for ALL `(u, v) ∈ ℝ²`
(including `u = 0` and `(u, v) = (0, 0)`) whenever `|h| ≤ rad (u, v) / 2`. -/
lemma invRad_taylor_bound {u v h : ℝ} (hh : |h| ≤ rad (u, v) / 2) :
    |(rad (u, v + h))⁻¹ - (rad (u, v))⁻¹ - (-v / rad (u, v) ^ 3) * h| ≤
      8 * h ^ 2 / rad (u, v) ^ 3 := by
  by_cases hrl0 : rad (u, v) = 0
  · have hh0 : h = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
    rw [hh0, add_zero, sub_self, mul_zero, sub_zero, abs_zero]
    exact div_nonneg (by positivity) (pow_nonneg (Real.sqrt_nonneg _) 3)
  · by_cases hu0 : u = 0
    · have hv_ne : v ≠ 0 := by intro hv0; rw [hu0, hv0] at hrl0; simp [rad] at hrl0
      have hrl_v : rad (u, v) = |v| := by
        dsimp only [rad]; rw [hu0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
      have hrad1 : rad (u, v + h) = |v + h| := by
        dsimp only [rad]; rw [hu0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
      rw [hrad1, hrl_v]
      have hh_v : |h| ≤ |v| / 2 := by rwa [← hrl_v]
      have hident : |v + h|⁻¹ - |v|⁻¹ - (-v / |v| ^ 3) * h = h ^ 2 / (|v| ^ 2 * |v + h|) := by
        rcases lt_or_gt_of_ne hv_ne with hvn | hvp
        · rw [abs_of_neg hvn] at hh_v
          have h1n : v + h < 0 := by linarith [(abs_le.1 hh_v).2]
          rw [abs_of_neg hvn, abs_of_neg h1n]; field_simp [hvn.ne, h1n.ne]; ring
        · rw [abs_of_pos hvp] at hh_v
          have h1p : 0 < v + h := by linarith [(abs_le.1 hh_v).1]
          rw [abs_of_pos hvp, abs_of_pos h1p]; field_simp [hvp.ne', h1p.ne']; ring
      rw [hident, abs_of_nonneg (by positivity)]
      have hge : |v| / 2 ≤ |v + h| := by rw [← hrad1, ← hrl_v]; exact rad_add_ge_half hh
      have hv_pos : 0 < |v| := abs_pos.2 hv_ne
      calc h ^ 2 / (|v| ^ 2 * |v + h|)
          ≤ h ^ 2 / (|v| ^ 2 * (|v| / 2)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
        _ = 2 * h ^ 2 / |v| ^ 3 := by field_simp [hv_pos.ne']
        _ ≤ 8 * h ^ 2 / |v| ^ 3 := by gcongr; norm_num
    · exact invSqrt_taylor_bound hu0 (by simpa [rad, div_eq_mul_inv, mul_comm] using hh)

/-- Shifted `μE` integral representation and integrability of `Tcut ϱ d lam P Zf q a`
for `lam ∈ [1/2, 2]`, `0 < d`, `CmLe P 1 Zf δf` with `max 2 (2 / P.lo) * δf ≤ 1/4`,
and bounded continuous `q` on `univ ×ˢ P.E`. -/
private lemma projT_cut_T_int_sh (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d lam : ℝ} (hd_pos : 0 < d) (hlam_lo : 1 / 2 ≤ lam) (hlam_hi : lam ≤ 2)
    {Zf q : ℝ × ℝ → ℝ} {δf Mq : ℝ} (hδf0 : 0 ≤ δf)
    (hδf_c : max 2 (2 / P.lo) * δf ≤ 1 / 4) (hZf_cm : CmLe P 1 Zf δf)
    (hq_cont : ContinuousOn q (univ ×ˢ P.E)) (hMq_nn : 0 ≤ Mq)
    (hMq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq)
    {a : ℝ × ℝ} (haE : a.2 ∈ P.E) :
    let μE : Measure (ℝ × ℝ) := volume.prod (volume.restrict P.E)
    Integrable (fun z : ℝ × ℝ => Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2))) *
      q (a.1 - z.1, z.2) / lam) μE ∧
    Tcut ϱ d lam P Zf q a =
      ∫ z, Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2))) * q (a.1 - z.1, z.2) / lam ∂μE := by
  intro μE
  have hlam_pos : 0 < lam := by linarith
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  have hdom_d : Integrable (fun z : ℝ × ℝ => if |z.1| ≤ lam * d then (rad (z.1, a.2 - z.2))⁻¹ else 0) μE := by
    have hR1 : 1 ≤ max 1 (max (lam * d) (2 * P.hi)) := le_max_left _ _
    have h2hiR : 2 * P.hi ≤ max 1 (max (lam * d) (2 * P.hi)) := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨henv_i, _⟩ := integrable_strip_env hR1
    let env : ℝ × ℝ → ℝ := fun z => if rad z ≤ 1 then (rad z)⁻¹ else if |z.1| ≤ 1 then 1 else (|z.1| ^ 2)⁻¹
    have hsh : Integrable (fun z : ℝ × ℝ => env (z.1, a.2 - z.2)) μE := by
      have h1 : Integrable (fun z : ℝ × ℝ => ((univ : Set ℝ) ×ˢ Icc (-max 1 (max (lam * d) (2 * P.hi)))
          (max 1 (max (lam * d) (2 * P.hi)))).indicator env z) volume :=
        (integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)).2 henv_i
      have h3 : IntegrableOn (fun z : ℝ × ℝ => env (-z.1, a.2 - z.2)) ((univ : Set ℝ) ×ˢ P.E) volume :=
        ((h1.comp_sub_left (0, a.2)).integrableOn (s := (univ : Set ℝ) ×ˢ P.E)).congr_fun (fun z hz => by
          have hmem : (0, a.2) - z ∈ (univ : Set ℝ) ×ˢ Icc (-max 1 (max (lam * d) (2 * P.hi)))
              (max 1 (max (lam * d) (2 * P.hi))) := ⟨trivial, abs_le.1 ((abs_sub a.2 z.2).trans
            (by linarith [haE.2, hz.2.2]) |>.trans h2hiR)⟩
          simpa [Prod.sub_def] using Set.indicator_of_mem hmem env) (MeasurableSet.univ.prod hE_meas)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h3
      exact h3.congr (Eventually.of_forall fun z => by dsimp only [env, rad]; simp only [neg_sq, abs_neg]; rfl)
    have hmeas : Measurable (fun z : ℝ × ℝ => if |z.1| ≤ lam * d then (rad (z.1, a.2 - z.2))⁻¹ else 0) :=
      Measurable.ite (measurableSet_le measurable_fst.abs measurable_const)
        ((continuous_fst.pow 2).add ((continuous_const.sub continuous_snd).pow 2)).sqrt.measurable.inv measurable_const
    refine (hsh.const_mul (max 1 ((lam * d) ^ 2))).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hnn : 0 ≤ (if |z.1| ≤ lam * d then (rad (z.1, a.2 - z.2))⁻¹ else 0) := by
      split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp only [env]
    by_cases hx : |z.1| ≤ lam * d
    · simp only [hx, ↓reduceIte]
      by_cases hr : rad (z.1, a.2 - z.2) ≤ 1
      · simp only [hr, ↓reduceIte]; exact le_mul_of_one_le_left (inv_nonneg.2 (Real.sqrt_nonneg _)) (le_max_left _ _)
      · simp only [hr, ↓reduceIte]
        have hinv1 : (rad (z.1, a.2 - z.2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hr)
        by_cases hx1 : |z.1| ≤ 1
        · simp only [hx1, ↓reduceIte]; linarith [le_max_left (1 : ℝ) ((lam * d) ^ 2)]
        · simp only [hx1, ↓reduceIte]
          have hxp : 0 < |z.1| := lt_of_lt_of_le zero_lt_one (le_of_not_ge hx1)
          calc (rad (z.1, a.2 - z.2))⁻¹ ≤ 1 := hinv1
            _ = |z.1| ^ 2 * (|z.1| ^ 2)⁻¹ := by field_simp [hxp.ne']
            _ ≤ (lam * d) ^ 2 * (|z.1| ^ 2)⁻¹ := by gcongr
            _ ≤ max 1 ((lam * d) ^ 2) * (|z.1| ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
    · simp only [hx, ↓reduceIte]; refine mul_nonneg (by positivity) ?_; split_ifs
      · exact inv_nonneg.2 (Real.sqrt_nonneg _)
      · exact zero_le_one
      · positivity
  have hmeas_int : AEStronglyMeasurable (fun z : ℝ × ℝ =>
      Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2))) * q (a.1 - z.1, z.2) / lam) μE := by
    have h1 : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
      dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [h1]
    have hG_m : Measurable (Gcut ϱ d) := by
      unfold Gcut
      exact ((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul
        (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).div
        (measurable_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable)
    have harg_c : ContinuousOn (fun z : ℝ × ℝ => (z.1 / lam, a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2)))) (univ ×ˢ P.E) :=
      (continuousOn_fst.div_const lam).prodMk ((continuousOn_const.sub continuousOn_snd).add
        (continuousOn_const.sub (hZf_cm.1.continuousOn.comp
          ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) fun z hz => ⟨trivial, hz.2⟩)))
    have hq_c : ContinuousOn (fun z : ℝ × ℝ => q (a.1 - z.1, z.2)) (univ ×ˢ P.E) :=
      hq_cont.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) fun z hz => ⟨trivial, hz.2⟩
    simp_rw [div_eq_mul_inv]
    exact (((hG_m.comp_aemeasurable (harg_c.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)).aemeasurable).aestronglyMeasurable).mul
      (hq_c.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))).mul aestronglyMeasurable_const
  have hint : Integrable (fun z : ℝ × ℝ =>
      Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2))) * q (a.1 - z.1, z.2) / lam) μE := by
    refine (hdom_d.const_mul (4 * (2 * π)⁻¹ * 2 * Mq)).mono' hmeas_int ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hzE
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hlam_pos]
    have hinv_lam : lam⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith
    have hG_le : |Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2)))| ≤
        4 * (2 * π)⁻¹ * (if |z.1| ≤ lam * d then (rad (z.1, a.2 - z.2))⁻¹ else 0) := by
      dsimp only [Gcut]
      by_cases hx : |z.1| ≤ lam * d
      · simp only [hx, ↓reduceIte]
        have hϱ1 : |ϱ.toFun (z.1 / lam / d)| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
        have hϱ2 : |ϱ.toFun ((a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2))) / d)| ≤ 1 := by
          rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
        have hZf_half : |Zf a - Zf (a.1 - z.1, z.2)| ≤ rad (z.1 / lam, a.2 - z.2) / 2 := by
          have h1 := cmLe1_strip_lip hP hδf0 hZf_cm (p₁ := a) (p₂ := (a.1 - z.1, z.2)) haE hzE
          have h2 : rad (z.1, a.2 - z.2) ≤ 2 * rad (z.1 / lam, a.2 - z.2) := by
            linarith [(rad_div_lam_bounds (u := z.1) (v := a.2 - z.2) hlam_lo hlam_hi).1]
          have h3 : |Zf a - Zf (a.1 - z.1, z.2)| ≤ max 2 (2 / P.lo) * δf * rad (z.1, a.2 - z.2) := by
            simpa [sub_sub_cancel] using h1
          calc |Zf a - Zf (a.1 - z.1, z.2)| ≤ (1 / 4) * (2 * rad (z.1 / lam, a.2 - z.2)) :=
                h3.trans (mul_le_mul hδf_c h2 (Real.sqrt_nonneg _) (by norm_num))
            _ = rad (z.1 / lam, a.2 - z.2) / 2 := by ring
        have hinv_le : (rad (z.1 / lam, a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2))))⁻¹ ≤ 4 * (rad (z.1, a.2 - z.2))⁻¹ := by
          by_cases hr0 : rad (z.1, a.2 - z.2) = 0
          · have hz1 : z.1 = 0 := by
              have := (Real.sqrt_eq_zero (by positivity)).1 (show √(z.1 ^ 2 + (a.2 - z.2) ^ 2) = 0 from hr0)
              nlinarith [sq_nonneg (a.2 - z.2)]
            have hz2 : z.2 = a.2 := by
              have := (Real.sqrt_eq_zero (by positivity)).1 (show √(z.1 ^ 2 + (a.2 - z.2) ^ 2) = 0 from hr0)
              nlinarith [sq_nonneg z.1]
            simp [hz1, hz2, rad]
          · have hrp : 0 < rad (z.1, a.2 - z.2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
            have hge1 : rad (z.1, a.2 - z.2) / 4 ≤ rad (z.1 / lam, a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2))) := by
              have h1 := (rad_div_lam_bounds (u := z.1) (v := a.2 - z.2) hlam_lo hlam_hi).1
              have h2 := rad_add_ge_half hZf_half
              linarith
            simpa [div_eq_mul_inv, mul_comm] using inv_anti₀ (div_pos hrp (by norm_num)) hge1
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
          abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_inv]
        set b1 := |ϱ.toFun (z.1 / lam / d)|
        set b2 := |ϱ.toFun ((a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2))) / d)|
        set ri := (√((z.1 / lam) ^ 2 + (a.2 - z.2 + (Zf a - Zf (a.1 - z.1, z.2))) ^ 2))⁻¹
        have hri_nn : 0 ≤ ri := inv_nonneg.2 (Real.sqrt_nonneg _)
        have hri_le : ri ≤ 4 * (rad (z.1, a.2 - z.2))⁻¹ := hinv_le
        calc b1 * b2 * ((2 * π)⁻¹ * ri)
            ≤ 1 * 1 * ((2 * π)⁻¹ * (4 * (rad (z.1, a.2 - z.2))⁻¹)) :=
              mul_le_mul (mul_le_mul hϱ1 hϱ2 (abs_nonneg _) zero_le_one)
                (mul_le_mul_of_nonneg_left hri_le (by positivity)) (mul_nonneg (by positivity) hri_nn) (by norm_num)
          _ = 4 * (2 * π)⁻¹ * (rad (z.1, a.2 - z.2))⁻¹ := by ring
      · simp only [hx, ↓reduceIte, mul_zero]
        obtain ⟨r0, hr0, hsupp⟩ := ϱ.support
        have h0 : ϱ.toFun (z.1 / lam / d) = 0 := hsupp _ (le_of_lt (by
          rw [div_div, abs_div, abs_of_pos (mul_pos hlam_pos hd_pos)]
          exact lt_of_lt_of_le hr0 ((one_le_div (mul_pos hlam_pos hd_pos)).2 (le_of_not_ge hx))))
        simp [h0]
    have hfac_nn : 0 ≤ 4 * (2 * π)⁻¹ * (if |z.1| ≤ lam * d then (rad (z.1, a.2 - z.2))⁻¹ else 0) :=
      mul_nonneg (by positivity) (by split_ifs; exact inv_nonneg.2 (Real.sqrt_nonneg _); exact le_rfl)
    rw [div_eq_mul_inv]
    calc |Gcut ϱ d _| * |q (a.1 - z.1, z.2)| * lam⁻¹
        ≤ (4 * (2 * π)⁻¹ * (if |z.1| ≤ lam * d then (rad (z.1, a.2 - z.2))⁻¹ else 0)) * Mq * 2 :=
          mul_le_mul (mul_le_mul hG_le (hMq _ hzE) (abs_nonneg _) hfac_nn) hinv_lam (by positivity)
            (mul_nonneg hfac_nn hMq_nn)
      _ = 4 * (2 * π)⁻¹ * 2 * Mq * (if |z.1| ≤ lam * d then (rad (z.1, a.2 - z.2))⁻¹ else 0) := by ring
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]; dsimp only [Tcut]
  have hsub := integral_sub_left_eq_self
    (fun x' => ∫ y' in P.E, Gcut ϱ d (x' / lam, a.2 - y' + (Zf a - Zf (a.1 - x', y'))) * q (a.1 - x', y') / lam)
    volume a.1
  rw [← hsub]; congr 1; funext x'; congr 1; funext y'
  rw [sub_sub_cancel, add_sub_assoc]

/-- Pointwise quadratic Taylor remainder bound for the `Gcut` kernel shift minus its `±1`
first-order linear part, dominated by `C_rem * (δ₁² + δ₂) * Kenv (z.1, a.2 - z.2)`. -/
private lemma projT_cut_Krem_bd (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {d lam δ₁ δ₂ : ℝ} (hd_hi : 4 * (P.hi + 1) ≤ d)
    (hlam_lo : 1 / 2 ≤ lam) (hlam_hi : lam ≤ 2)
    (hδ₁0 : 0 ≤ δ₁) (hδ₂0 : 0 ≤ δ₂) (hδ₂_le1 : δ₂ ≤ 1)
    (hδ_sum_4CL : max 2 (2 / P.lo) * (δ₁ + δ₂) ≤ 1 / 4) (hδ_sum_4 : δ₁ + δ₂ ≤ 1 / 4)
    {g₁ h₁ : ℝ → ℝ} {Z₂ : ℝ × ℝ → ℝ}
    (hZ₁_cm : CmLe P 2 (fun p => g₁ p.2 * cos p.1 + h₁ p.2 * sin p.1) δ₁)
    (hZ₂_cm : CmLe P 2 Z₂ δ₂)
    {a z : ℝ × ℝ} (haE : a.2 ∈ P.E) (hzE : z.2 ∈ P.E) :
    let C_L : ℝ := max 2 (2 / P.lo)
    let C_rem : ℝ := 16 * (2 * π)⁻¹ * 2 * max (64 * C_L ^ 2 + 2 * C_L) (64 + 4 * P.hi)
    let Z₁ : ℝ × ℝ → ℝ := fun p => g₁ p.2 * cos p.1 + h₁ p.2 * sin p.1
    let u := z.1 / lam
    let v := a.2 - z.2
    let h1 := Z₁ a - Z₁ (a.1 - z.1, z.2)
    let h2 := Z₂ a - Z₂ (a.1 - z.1, z.2)
    let Ac := g₁ a.2 - g₁ z.2 * cos z.1 + h₁ z.2 * sin z.1
    let As := h₁ a.2 - h₁ z.2 * cos z.1 - g₁ z.2 * sin z.1
    let K1c := (2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) * (-v / rad (u, v) ^ 3) * Ac
    let K1s := (2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) * (-v / rad (u, v) ^ 3) * As
    let Kenv : ℝ × ℝ → ℝ := fun w => if |w.2| ≤ 2 * P.hi then if rad w ≤ 1 then (rad w)⁻¹ else (rad w)⁻¹ ^ 3 else 0
    |(Gcut ϱ d (u, v + (h1 + h2)) - Gcut ϱ d (u, v)) / lam - (cos a.1 * K1c + sin a.1 * K1s)| ≤
      C_rem * (δ₁ ^ 2 + δ₂) * Kenv (z.1, a.2 - z.2) := by
  intro C_L C_rem Z₁ u v h1 h2 Ac As K1c K1s Kenv
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hd_pos : 0 < d := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hCL_pos : 0 < C_L := lt_of_lt_of_le (by norm_num) (le_max_left 2 _)
  have hZ₁_cm1 : CmLe P 1 Z₁ δ₁ := cmLe_of_le (by norm_num) hZ₁_cm
  have hZ₂_cm1 : CmLe P 1 Z₂ δ₂ := cmLe_of_le (by norm_num) hZ₂_cm
  have hvy : |v| ≤ 2 * P.hi := (abs_sub a.2 z.2).trans (by linarith [haE.2, hzE.2])
  have hZ₁_a : |Z₁ a| ≤ δ₁ := by simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hZ₁_cm.2 0 (Nat.zero_le 2) a ⟨trivial, haE⟩
  have hZ₁_b : |Z₁ (a.1 - z.1, z.2)| ≤ δ₁ := by simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hZ₁_cm.2 0 (Nat.zero_le 2) (a.1 - z.1, z.2) ⟨trivial, hzE⟩
  have hZ₂_a : |Z₂ a| ≤ δ₂ := by simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hZ₂_cm.2 0 (Nat.zero_le 2) a ⟨trivial, haE⟩
  have hZ₂_b : |Z₂ (a.1 - z.1, z.2)| ≤ δ₂ := by simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hZ₂_cm.2 0 (Nat.zero_le 2) (a.1 - z.1, z.2) ⟨trivial, hzE⟩
  have hh1_2 : |h1| ≤ 2 * δ₁ := (abs_sub _ _).trans (by linarith)
  have hh2_2 : |h2| ≤ 2 * δ₂ := (abs_sub _ _).trans (by linarith)
  have hϱ_v : ϱ.toFun (v / d) = 1 := ϱ.one _ (by rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]; linarith)
  have hϱ_vh : ϱ.toFun ((v + (h1 + h2)) / d) = 1 := ϱ.one _ (by
    rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
    have := abs_add_le v (h1 + h2); have := abs_add_le h1 h2; linarith)
  have hZ₁_eq : cos a.1 * Ac + sin a.1 * As = h1 := by
    dsimp only [h1, Z₁, Ac, As]
    rw [Real.cos_sub, Real.sin_sub]; ring
  have halg : (Gcut ϱ d (u, v + (h1 + h2)) - Gcut ϱ d (u, v)) / lam - (cos a.1 * K1c + sin a.1 * K1s) =
      (2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) *
        (((rad (u, v + (h1 + h2)))⁻¹ - (rad (u, v))⁻¹ - (-v / rad (u, v) ^ 3) * (h1 + h2)) +
          (-v / rad (u, v) ^ 3) * h2) := by
    dsimp only [Gcut, K1c, K1s, rad, u]
    rw [hϱ_v, hϱ_vh, mul_one, show z.1 / lam / d = z.1 / (lam * d) by ring]
    calc (ϱ.toFun (z.1 / (lam * d)) / (2 * π * √((z.1 / lam) ^ 2 + (v + (h1 + h2)) ^ 2)) -
            ϱ.toFun (z.1 / (lam * d)) / (2 * π * √((z.1 / lam) ^ 2 + v ^ 2))) / lam -
          (cos a.1 * ((2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) * (-v / √((z.1 / lam) ^ 2 + v ^ 2) ^ 3) * Ac) +
            sin a.1 * ((2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) * (-v / √((z.1 / lam) ^ 2 + v ^ 2) ^ 3) * As))
        = (2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) *
            ((√((z.1 / lam) ^ 2 + (v + (h1 + h2)) ^ 2))⁻¹ - (√((z.1 / lam) ^ 2 + v ^ 2))⁻¹ -
              (-v / √((z.1 / lam) ^ 2 + v ^ 2) ^ 3) * (cos a.1 * Ac + sin a.1 * As)) := by ring
      _ = _ := by rw [hZ₁_eq]; ring
  rw [halg, abs_mul]
  have hinv_lam : lam⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith
  have hfac1 : |(2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d))| ≤ (2 * π)⁻¹ * 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * π * lam)⁻¹), mul_inv]
    have hϱ : |ϱ.toFun (z.1 / (lam * d))| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    calc (2 * π)⁻¹ * lam⁻¹ * |ϱ.toFun _| ≤ (2 * π)⁻¹ * 2 * 1 := by gcongr
      _ = (2 * π)⁻¹ * 2 := mul_one _
  set rl := rad (u, v)
  have hrl_nn : 0 ≤ rl := Real.sqrt_nonneg _
  have hrad_le : rad (z.1, v) ≤ 2 * rl := by linarith [(rad_div_lam_bounds (u := z.1) (v := v) hlam_lo hlam_hi).1]
  have hh1_r : |h1| ≤ C_L * δ₁ * rad (z.1, v) := by
    have := cmLe1_strip_lip hP hδ₁0 hZ₁_cm1 (p₁ := a) (p₂ := (a.1 - z.1, z.2)) haE hzE
    simpa [h1, v, C_L, sub_sub_cancel] using this
  have hh2_r : |h2| ≤ C_L * δ₂ * rad (z.1, v) := by
    have := cmLe1_strip_lip hP hδ₂0 hZ₂_cm1 (p₁ := a) (p₂ := (a.1 - z.1, z.2)) haE hzE
    simpa [h2, v, C_L, sub_sub_cancel] using this
  have hh_half : |h1 + h2| ≤ rl / 2 := by
    calc |h1 + h2| ≤ |h1| + |h2| := abs_add_le _ _
      _ ≤ C_L * δ₁ * rad (z.1, v) + C_L * δ₂ * rad (z.1, v) := add_le_add hh1_r hh2_r
      _ = C_L * (δ₁ + δ₂) * rad (z.1, v) := by ring
      _ ≤ (1 / 4) * (2 * rl) := mul_le_mul hδ_sum_4CL hrad_le (Real.sqrt_nonneg _) (by norm_num)
      _ = rl / 2 := by ring
  have htaylor : |(rad (u, v + (h1 + h2)))⁻¹ - rl⁻¹ - (-v / rl ^ 3) * (h1 + h2)| ≤ 8 * (h1 + h2) ^ 2 / rl ^ 3 :=
    invRad_taylor_bound hh_half
  have hfac2 : |((rad (u, v + (h1 + h2)))⁻¹ - rl⁻¹ - (-v / rl ^ 3) * (h1 + h2)) + (-v / rl ^ 3) * h2| ≤
      max (64 * C_L ^ 2 + 2 * C_L) (64 + 4 * P.hi) * (δ₁ ^ 2 + δ₂) *
        (if rl ≤ 1 then rl⁻¹ else rl⁻¹ ^ 3) := by
    have htri := (abs_add_le ((rad (u, v + (h1 + h2)))⁻¹ - rl⁻¹ - (-v / rl ^ 3) * (h1 + h2))
      ((-v / rl ^ 3) * h2)).trans (add_le_add htaylor le_rfl)
    refine htri.trans ?_
    rw [abs_mul, abs_div, abs_neg, abs_pow, abs_of_nonneg hrl_nn]
    have hsq_sum : (δ₁ + δ₂) ^ 2 ≤ 2 * (δ₁ ^ 2 + δ₂) := by
      have : δ₂ ^ 2 ≤ δ₂ := by nlinarith
      nlinarith [sq_nonneg (δ₁ - δ₂)]
    by_cases hrl : rl ≤ 1
    · simp only [hrl, ↓reduceIte]
      by_cases hrl0 : rl = 0
      · have hh0 : h1 + h2 = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
        simp [hrl0, hh0]
      · have hrlp : 0 < rl := lt_of_le_of_ne hrl_nn (Ne.symm hrl0)
        have hv_rl : |v| ≤ rl := by
          dsimp only [rl, rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
        have hh_le : |h1 + h2| ≤ 2 * C_L * (δ₁ + δ₂) * rl := by
          calc |h1 + h2| ≤ C_L * (δ₁ + δ₂) * rad (z.1, v) := by linarith [abs_add_le h1 h2, hh1_r, hh2_r]
            _ ≤ C_L * (δ₁ + δ₂) * (2 * rl) := by gcongr
            _ = 2 * C_L * (δ₁ + δ₂) * rl := by ring
        have h1_bd : 8 * (h1 + h2) ^ 2 / rl ^ 3 ≤ 64 * C_L ^ 2 * (δ₁ ^ 2 + δ₂) * rl⁻¹ := by
          have hsq : (h1 + h2) ^ 2 ≤ (2 * C_L * (δ₁ + δ₂) * rl) ^ 2 := by
            rw [← sq_abs (h1 + h2)]; exact pow_le_pow_left₀ (abs_nonneg _) hh_le 2
          calc 8 * (h1 + h2) ^ 2 / rl ^ 3
              ≤ 8 * (2 * C_L * (δ₁ + δ₂) * rl) ^ 2 / rl ^ 3 := by gcongr
            _ = 32 * C_L ^ 2 * (δ₁ + δ₂) ^ 2 * rl⁻¹ := by field_simp [hrlp.ne']; ring
            _ ≤ 32 * C_L ^ 2 * (2 * (δ₁ ^ 2 + δ₂)) * rl⁻¹ := by gcongr
            _ = 64 * C_L ^ 2 * (δ₁ ^ 2 + δ₂) * rl⁻¹ := by ring
        have h2_bd : |v| / rl ^ 3 * |h2| ≤ 2 * C_L * (δ₁ ^ 2 + δ₂) * rl⁻¹ := by
          have h2r : |h2| ≤ 2 * C_L * δ₂ * rl := by
            calc |h2| ≤ C_L * δ₂ * rad (z.1, v) := hh2_r
              _ ≤ C_L * δ₂ * (2 * rl) := by gcongr
              _ = 2 * C_L * δ₂ * rl := by ring
          calc |v| / rl ^ 3 * |h2|
              ≤ rl / rl ^ 3 * (2 * C_L * δ₂ * rl) :=
                mul_le_mul (div_le_div_of_nonneg_right hv_rl (by positivity)) h2r (abs_nonneg _) (by positivity)
            _ = 2 * C_L * δ₂ * rl⁻¹ := by field_simp [hrlp.ne']
            _ ≤ 2 * C_L * (δ₁ ^ 2 + δ₂) * rl⁻¹ := by
                have : δ₂ ≤ δ₁ ^ 2 + δ₂ := by linarith [sq_nonneg δ₁]
                gcongr
        calc 8 * (h1 + h2) ^ 2 / rl ^ 3 + |v| / rl ^ 3 * |h2|
            ≤ (64 * C_L ^ 2 + 2 * C_L) * (δ₁ ^ 2 + δ₂) * rl⁻¹ := by linarith
          _ ≤ max (64 * C_L ^ 2 + 2 * C_L) (64 + 4 * P.hi) * (δ₁ ^ 2 + δ₂) * rl⁻¹ := by
              have : 64 * C_L ^ 2 + 2 * C_L ≤ max (64 * C_L ^ 2 + 2 * C_L) (64 + 4 * P.hi) := le_max_left _ _
              gcongr
    · simp only [hrl, ↓reduceIte]
      have hh_2 : |h1 + h2| ≤ 2 * (δ₁ + δ₂) := (abs_add_le _ _).trans (by linarith)
      have h1_bd : 8 * (h1 + h2) ^ 2 / rl ^ 3 ≤ 64 * (δ₁ ^ 2 + δ₂) * rl⁻¹ ^ 3 := by
        have hsq : (h1 + h2) ^ 2 ≤ (2 * (δ₁ + δ₂)) ^ 2 := by
          rw [← sq_abs (h1 + h2)]; exact pow_le_pow_left₀ (abs_nonneg _) hh_2 2
        calc 8 * (h1 + h2) ^ 2 / rl ^ 3
            ≤ 8 * (2 * (δ₁ + δ₂)) ^ 2 / rl ^ 3 := by gcongr
          _ = 32 * (δ₁ + δ₂) ^ 2 * rl⁻¹ ^ 3 := by rw [div_eq_mul_inv, inv_pow]; ring
          _ ≤ 32 * (2 * (δ₁ ^ 2 + δ₂)) * rl⁻¹ ^ 3 := by gcongr
          _ = 64 * (δ₁ ^ 2 + δ₂) * rl⁻¹ ^ 3 := by ring
      have h2_bd : |v| / rl ^ 3 * |h2| ≤ 4 * P.hi * (δ₁ ^ 2 + δ₂) * rl⁻¹ ^ 3 := by
        calc |v| / rl ^ 3 * |h2|
            ≤ (2 * P.hi) / rl ^ 3 * (2 * δ₂) :=
              mul_le_mul (div_le_div_of_nonneg_right hvy (by positivity)) hh2_2 (abs_nonneg _) (by positivity)
          _ = 4 * P.hi * δ₂ * rl⁻¹ ^ 3 := by rw [div_eq_mul_inv, inv_pow]; ring
          _ ≤ 4 * P.hi * (δ₁ ^ 2 + δ₂) * rl⁻¹ ^ 3 := by
              have : δ₂ ≤ δ₁ ^ 2 + δ₂ := by linarith [sq_nonneg δ₁]
              gcongr
      calc 8 * (h1 + h2) ^ 2 / rl ^ 3 + |v| / rl ^ 3 * |h2|
          ≤ (64 + 4 * P.hi) * (δ₁ ^ 2 + δ₂) * rl⁻¹ ^ 3 := by linarith
        _ ≤ max (64 * C_L ^ 2 + 2 * C_L) (64 + 4 * P.hi) * (δ₁ ^ 2 + δ₂) * rl⁻¹ ^ 3 := by
            have : 64 + 4 * P.hi ≤ max (64 * C_L ^ 2 + 2 * C_L) (64 + 4 * P.hi) := le_max_right _ _
            gcongr
  have henv := env_r1_r3_lam_le (u := z.1) (v := v) hlam_lo hlam_hi hvy
  calc _ ≤ ((2 * π)⁻¹ * 2) * (max (64 * C_L ^ 2 + 2 * C_L) (64 + 4 * P.hi) * (δ₁ ^ 2 + δ₂) *
          (if rl ≤ 1 then rl⁻¹ else rl⁻¹ ^ 3)) :=
        mul_le_mul hfac1 hfac2 (abs_nonneg _) (by positivity)
    _ ≤ ((2 * π)⁻¹ * 2) * (max (64 * C_L ^ 2 + 2 * C_L) (64 + 4 * P.hi) * (δ₁ ^ 2 + δ₂) * (16 * Kenv (z.1, v))) := by
        gcongr
    _ = C_rem * (δ₁ ^ 2 + δ₂) * Kenv (z.1, a.2 - z.2) := by dsimp only [C_rem, v]; ring

/-- Horizontal periodicity of `Tcut ϱ d lam P Zf q` whenever `Zf` and `q` are `2πN`-periodic in `x`. -/
private lemma Tcut_perX (ϱ : GevreyBump) (d lam : ℝ) (P : Profile) (N : ℝ)
    {Zf q : ℝ × ℝ → ℝ} (hZf : PerX N Zf) (hq : PerX N q) :
    PerX N (Tcut ϱ d lam P Zf q) := by
  intro a
  dsimp only [Tcut]
  rw [hZf a]
  have hfn : (fun x' => ∫ y' in P.E, Gcut ϱ d ((a.1 + 2 * π * N - x') / lam,
        a.2 - y' + Zf a - Zf (x', y')) * q (x', y') / lam) =
      fun x' => (fun u => ∫ y' in P.E, Gcut ϱ d ((a.1 - u) / lam, a.2 - y' + Zf a - Zf (u, y')) * q (u, y') / lam)
        (x' - 2 * π * N) := by
    funext x'
    dsimp only
    congr 1
    funext y'
    have h1 : a.1 + 2 * π * N - x' = a.1 - (x' - 2 * π * N) := by ring
    have h2 : Zf (x', y') = Zf (x' - 2 * π * N, y') := by
      have := hZf (x' - 2 * π * N, y'); dsimp only at this; rwa [sub_add_cancel] at this
    have h3 : q (x', y') = q (x' - 2 * π * N, y') := by
      have := hq (x' - 2 * π * N, y'); dsimp only at this; rwa [sub_add_cancel] at this
    rw [h1, h2, h3]
  rw [hfn]
  exact MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun u => ∫ y' in P.E, Gcut ϱ d ((a.1 - u) / lam, a.2 - y' + Zf a - Zf (u, y')) * q (u, y') / lam)
    (2 * π * N)

/-- Joint `AEStronglyMeasurable` property of `cylProj N T (lam * dxT (some d) Zs q - lam * dxT (some d) 0 q)`. -/
private lemma projT_cut_proj_meas (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N : ℕ} {d lam : ℝ} {T : Finset ℕ} (hN : 1 ≤ N) (h0T : 0 ∉ T)
    {Zs q : ℝ × ℝ → ℝ} {δs : ℝ}
    (hZs_cm : CmLe P 1 Zs δs) (hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E))
    (hD_per : PerX (N : ℝ) (fun a => Tcut ϱ d lam P Zs q a - Tcut ϱ d lam P (fun _ => 0) q a))
    (hDiffLip : ∀ y ∈ P.E,
      (Differentiable ℝ fun x => Tcut ϱ d lam P Zs q (x, y)) ∧
      (Differentiable ℝ fun x => Tcut ϱ d lam P (fun _ => 0) q (x, y)) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x₁ x₂ : ℝ,
        |(Tcut ϱ d lam P Zs q (x₁, y) - Tcut ϱ d lam P (fun _ => 0) q (x₁, y)) -
          (Tcut ϱ d lam P Zs q (x₂, y) - Tcut ϱ d lam P (fun _ => 0) q (x₂, y))| ≤ M * |x₁ - x₂|) :
    let fOut : ℝ × ℝ → ℝ := fun a => lam * dxT ϱ (some d) lam P Zs q a - lam * dxT ϱ (some d) lam P (fun _ => 0) q a
    AEStronglyMeasurable (fun p : ℝ × ℝ => cylProj N (T : Set ℕ) fOut p) (cylMeasure (N : ℝ) P) := by
  intro fOut
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  let D : ℝ × ℝ → ℝ := fun a => Tcut ϱ d lam P Zs q a - Tcut ϱ d lam P (fun _ => 0) q a
  have hpt : (fun p : ℝ × ℝ => cylProj N (T : Set ℕ) fOut p) =
      fun p => ∑ n ∈ T, (cylModeC N fOut n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) +
        cylModeS N fOut n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ))) := funext fun p => cylProj_finset_eq T h0T fOut p
  rw [hpt]
  have hT_meas : ∀ (Zf : ℝ × ℝ → ℝ) (δf : ℝ), CmLe P 1 Zf δf →
      AEStronglyMeasurable (Tcut ϱ d lam P Zf q) (cylMeasure (N : ℝ) P) := by
    intro Zf _ hZf_cm
    have hG_m : Measurable (Gcut ϱ d) := by
      unfold Gcut
      exact ((ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const d)).mul
        (ϱ.smooth.continuous.measurable.comp (measurable_snd.div_const d))).div
        (measurable_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt.measurable)
    have hZf_m : AEStronglyMeasurable Zf (cylMeasure (N : ℝ) P) := by
      dsimp only [cylMeasure]; rw [Measure.prod_restrict]
      exact (hZf_cm.1.continuousOn.mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod hE_meas)
    have hZf_m2 : AEStronglyMeasurable Zf ((volume : Measure ℝ).prod (volume.restrict P.E)) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
      exact hZf_cm.1.continuousOn.aestronglyMeasurable ((MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod hE_meas)
    have hq_m2 : AEStronglyMeasurable q ((volume : Measure ℝ).prod (volume.restrict P.E)) := by
      rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
      exact hq_cd1.continuousOn.aestronglyMeasurable ((MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod hE_meas)
    let ν : Measure (((ℝ × ℝ) × ℝ) × ℝ) := ((cylMeasure (N : ℝ) P).prod (volume : Measure ℝ)).prod (volume.restrict P.E)
    have hqmp_1 : QuasiMeasurePreserving (fun p : ((ℝ × ℝ) × ℝ) × ℝ => p.1.1) ν (cylMeasure (N : ℝ) P) :=
      Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
    have hqmp_2 : QuasiMeasurePreserving (fun p : ((ℝ × ℝ) × ℝ) × ℝ => (p.1.2, p.2)) ν ((volume : Measure ℝ).prod (volume.restrict P.E)) :=
      Measure.quasiMeasurePreserving_snd.prodMap (QuasiMeasurePreserving.id (volume.restrict P.E))
    have hjoint : AEStronglyMeasurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
        Gcut ϱ d ((p.1.1.1 - p.1.2) / lam, p.1.1.2 - p.2 + Zf p.1.1 - Zf (p.1.2, p.2)) * q (p.1.2, p.2) / lam) ν := by
      have h1 : AEStronglyMeasurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Zf p.1.1) ν :=
        hZf_m.comp_quasiMeasurePreserving hqmp_1
      have h2 : AEStronglyMeasurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => Zf (p.1.2, p.2)) ν :=
        hZf_m2.comp_quasiMeasurePreserving hqmp_2
      have h3 : AEStronglyMeasurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ => q (p.1.2, p.2)) ν :=
        hq_m2.comp_quasiMeasurePreserving hqmp_2
      have harg : AEStronglyMeasurable (fun p : ((ℝ × ℝ) × ℝ) × ℝ =>
          ((p.1.1.1 - p.1.2) / lam, p.1.1.2 - p.2 + Zf p.1.1 - Zf (p.1.2, p.2))) ν :=
        (((((continuous_fst.comp (continuous_fst.comp continuous_fst)).sub (continuous_snd.comp continuous_fst)).div_const lam)).aestronglyMeasurable).prodMk
          (((((continuous_snd.comp (continuous_fst.comp continuous_fst)).sub continuous_snd).aestronglyMeasurable).add h1).sub h2)
      simp_rw [div_eq_mul_inv]
      exact (((hG_m.comp_aemeasurable harg.aemeasurable).aestronglyMeasurable).mul h3).mul aestronglyMeasurable_const
    exact hjoint.integral_prod_right'.integral_prod_right'
  have hD_meas : AEStronglyMeasurable D (cylMeasure (N : ℝ) P) :=
    (hT_meas Zs δs hZs_cm).sub (hT_meas (fun _ => 0) 0 ⟨contDiffOn_const, fun i _ p _ => by
      cases i with | zero => simp | succ k => simp⟩)
  have hmode_D_meas : ∀ n : ℕ,
      AEStronglyMeasurable (fun y => cylModeC N D n y) (volume.restrict P.E) ∧
      AEStronglyMeasurable (fun y => cylModeS N D n y) (volume.restrict P.E) := fun n => by
    have hpos : (0 : ℝ) ≤ 2 * π * (N : ℝ) := by positivity
    constructor
    · have heq : (fun y => cylModeC N D n y) = fun y => (π * (N : ℝ))⁻¹ *
          ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), D (x, y) * cos ((n : ℝ) * x / (N : ℝ)) := funext fun y => by
        dsimp only [cylModeC]; rw [intervalIntegral.integral_of_le hpos]
      rw [heq]
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => D (p.2, p.1) * cos ((n : ℝ) * p.2 / (N : ℝ)))
          ((volume.restrict P.E).prod (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ))))) :=
        (hD_meas.mul (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const (N : ℝ))).aestronglyMeasurable).comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving
      exact hm.integral_prod_right'.const_mul _
    · have heq : (fun y => cylModeS N D n y) = fun y => (π * (N : ℝ))⁻¹ *
          ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), D (x, y) * sin ((n : ℝ) * x / (N : ℝ)) := funext fun y => by
        dsimp only [cylModeS]; rw [intervalIntegral.integral_of_le hpos]
      rw [heq]
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => D (p.2, p.1) * sin ((n : ℝ) * p.2 / (N : ℝ)))
          ((volume.restrict P.E).prod (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ))))) :=
        (hD_meas.mul (Real.continuous_sin.comp ((continuous_const.mul continuous_fst).div_const (N : ℝ))).aestronglyMeasurable).comp_quasiMeasurePreserving
          Measure.measurePreserving_swap.quasiMeasurePreserving
      exact hm.integral_prod_right'.const_mul _
  have hmode_fOut_D : ∀ n : ℕ, ∀ y ∈ P.E,
      cylModeC N fOut n y = lam * ((n : ℝ) / (N : ℝ)) * cylModeS N D n y ∧
      cylModeS N fOut n y = -(lam * ((n : ℝ) / (N : ℝ))) * cylModeC N D n y := fun n y hy => by
    obtain ⟨hZs_diff, h0_diff, M, hM_nn, hD_lip⟩ := hDiffLip y hy
    have hD_diff : Differentiable ℝ (fun x => D (x, y)) := hZs_diff.sub h0_diff
    have hfOut_eq : ∀ x : ℝ, fOut (x, y) = lam * dxFn D (x, y) := fun x => by
      dsimp only [fOut, dxT, dxFn, D]
      have hd : deriv (fun t => Tcut ϱ d lam P Zs q (t, y) - Tcut ϱ d lam P (fun _ => 0) q (t, y)) x =
          deriv (fun t => Tcut ϱ d lam P Zs q (t, y)) x - deriv (fun t => Tcut ϱ d lam P (fun _ => 0) q (t, y)) x :=
        ((hZs_diff x).hasDerivAt.sub (h0_diff x).hasDerivAt).deriv
      rw [hd]; ring
    have hibp := cylMode_dxFn_of_lipschitz hN n D y M hM_nn (fun x => hD_per (x, y)) hD_diff hD_lip
    constructor
    · dsimp only [cylModeC]
      simp_rw [hfOut_eq]
      rw [show (fun x => lam * dxFn D (x, y) * cos ((n : ℝ) * x / (N : ℝ))) =
          fun x => lam * (dxFn D (x, y) * cos ((n : ℝ) * x / (N : ℝ))) from funext fun _ => mul_assoc _ _ _,
        intervalIntegral.integral_const_mul]
      have hc : cylModeC N (dxFn D) n y = (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
          dxFn D (x, y) * cos ((n : ℝ) * x / (N : ℝ)) := rfl
      rw [mul_left_comm, ← hc, hibp.1]; ring
    · dsimp only [cylModeS]
      simp_rw [hfOut_eq]
      rw [show (fun x => lam * dxFn D (x, y) * sin ((n : ℝ) * x / (N : ℝ))) =
          fun x => lam * (dxFn D (x, y) * sin ((n : ℝ) * x / (N : ℝ))) from funext fun _ => mul_assoc _ _ _,
        intervalIntegral.integral_const_mul]
      have hs : cylModeS N (dxFn D) n y = (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
          dxFn D (x, y) * sin ((n : ℝ) * x / (N : ℝ)) := rfl
      rw [mul_left_comm, ← hs, hibp.2]; ring
  refine Finset.aestronglyMeasurable_fun_sum T fun n _ => ?_
  have hmC : AEStronglyMeasurable (fun y => cylModeC N fOut n y) (volume.restrict P.E) :=
    ((hmode_D_meas n).2.const_mul (lam * ((n : ℝ) / (N : ℝ)))).congr (by
      filter_upwards [ae_restrict_mem hE_meas] with y hy using (hmode_fOut_D n y hy).1.symm)
  have hmS : AEStronglyMeasurable (fun y => cylModeS N fOut n y) (volume.restrict P.E) :=
    ((hmode_D_meas n).1.const_mul (-(lam * ((n : ℝ) / (N : ℝ))))).congr (by
      filter_upwards [ae_restrict_mem hE_meas] with y hy using (hmode_fOut_D n y hy).2.symm)
  exact ((hmC.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const (N : ℝ))).aestronglyMeasurable).add
    ((hmS.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      (Real.continuous_sin.comp ((continuous_const.mul continuous_fst).div_const (N : ℝ))).aestronglyMeasurable)

/-- Tonelli integration of a slicewise `L²` bound `∫_0^{2πN} (cylProj T fOut)² ≤ K² ∫_0^{2πN} g²`
over `y ∈ P.E` on `cylMeasure N P`. -/
private lemma projT_cut_tonelli {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {T : Finset ℕ} (h0T : 0 ∉ T) {fOut g : ℝ × ℝ → ℝ} {K : ℝ}
    (hproj_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => cylProj N (T : Set ℕ) fOut p) (cylMeasure (N : ℝ) P))
    (hg_cont : ∀ y : ℝ, Continuous (fun x => g (x, y)))
    (hg_int : Integrable (fun p : ℝ × ℝ => g p ^ 2) (cylMeasure (N : ℝ) P))
    (hslice_L2 : ∀ y ∈ P.E,
      (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (cylProj N (T : Set ℕ) fOut (x, y)) ^ 2) ≤
        K ^ 2 * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), g (x, y) ^ 2) :
    Integrable (fun p : ℝ × ℝ => (cylProj N (T : Set ℕ) fOut p) ^ 2) (cylMeasure (N : ℝ) P) ∧
    (∫ p, (cylProj N (T : Set ℕ) fOut p) ^ 2 ∂(cylMeasure (N : ℝ) P)) ≤
      K ^ 2 * ∫ p, g p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlint_le : ∫⁻ p, ENNReal.ofReal ((cylProj N (T : Set ℕ) fOut p) ^ 2) ∂(cylMeasure (N : ℝ) P) ≤
      ENNReal.ofReal (K ^ 2 * ∫ p, g p ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
    have h1 := lintegral_prod_symm (μ := volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))) (ν := volume.restrict P.E)
      (fun p : ℝ × ℝ => ENNReal.ofReal ((cylProj N (T : Set ℕ) fOut p) ^ 2))
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hproj_meas.pow 2).aemeasurable)
    dsimp only [cylMeasure] at h1 hg_int ⊢
    rw [h1]
    have hslice_lint : ∀ y ∈ P.E,
        ∫⁻ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), ENNReal.ofReal ((cylProj N (T : Set ℕ) fOut (x, y)) ^ 2) ≤
          ENNReal.ofReal (K ^ 2) *
            ∫⁻ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), ENNReal.ofReal (g (x, y) ^ 2) := by
      intro y hy
      have hpc : Continuous (fun x => (cylProj N (T : Set ℕ) fOut (x, y)) ^ 2) := by
        have : (fun x => (cylProj N (T : Set ℕ) fOut (x, y)) ^ 2) = fun x =>
            (∑ n ∈ T, (cylModeC N fOut n y * cos ((n : ℝ) * x / (N : ℝ)) +
              cylModeS N fOut n y * sin ((n : ℝ) * x / (N : ℝ)))) ^ 2 := funext fun x => by rw [cylProj_finset_eq T h0T]
        rw [this]; fun_prop
      have hpos : (0 : ℝ) ≤ 2 * π * (N : ℝ) := by positivity
      have hLHS : ∫⁻ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), ENNReal.ofReal ((cylProj N (T : Set ℕ) fOut (x, y)) ^ 2) =
          ENNReal.ofReal (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (cylProj N (T : Set ℕ) fOut (x, y)) ^ 2) := by
        rw [intervalIntegral.integral_of_le hpos, ofReal_integral_eq_lintegral_ofReal
          (hpc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun _ => sq_nonneg _)]
      have hg_int_x : IntegrableOn (fun x => g (x, y) ^ 2) (Ioc (0 : ℝ) (2 * π * (N : ℝ))) volume :=
        ((hg_cont y).pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hRHS : ∫⁻ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), ENNReal.ofReal (g (x, y) ^ 2) =
          ENNReal.ofReal (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), g (x, y) ^ 2) := by
        rw [intervalIntegral.integral_of_le hpos, ofReal_integral_eq_lintegral_ofReal hg_int_x (Eventually.of_forall fun _ => sq_nonneg _)]
      rw [hLHS, hRHS, ← ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hslice_L2 y hy)
    have hg_aem : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (g p ^ 2))
        ((volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))).prod (volume.restrict P.E)) :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable hg_int.aestronglyMeasurable.aemeasurable
    calc ∫⁻ y in P.E, ∫⁻ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), ENNReal.ofReal ((cylProj N (T : Set ℕ) fOut (x, y)) ^ 2)
        ≤ ∫⁻ y in P.E, ENNReal.ofReal (K ^ 2) *
            ∫⁻ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), ENNReal.ofReal (g (x, y) ^ 2) :=
          lintegral_mono_ae ((ae_restrict_mem hE_meas).mono hslice_lint)
      _ = ENNReal.ofReal (K ^ 2) *
            ∫⁻ y in P.E, ∫⁻ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)), ENNReal.ofReal (g (x, y) ^ 2) :=
          lintegral_const_mul'' _ hg_aem.lintegral_prod_left'
      _ = ENNReal.ofReal (K ^ 2) *
            ∫⁻ p, ENNReal.ofReal (g p ^ 2) ∂((volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))).prod (volume.restrict P.E)) := by
          congr 1; exact (lintegral_prod_symm _ hg_aem).symm
      _ = ENNReal.ofReal (K ^ 2 *
            ∫ p, g p ^ 2 ∂((volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))).prod (volume.restrict P.E))) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ => sq_nonneg _),
            ENNReal.ofReal_mul (sq_nonneg _)]
  have hint_out : Integrable (fun p => (cylProj N (T : Set ℕ) fOut p) ^ 2) (cylMeasure (N : ℝ) P) := by
    refine ⟨hproj_meas.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have hrew : (fun p => ‖(cylProj N (T : Set ℕ) fOut p) ^ 2‖ₑ) =
        fun p => ENNReal.ofReal ((cylProj N (T : Set ℕ) fOut p) ^ 2) := funext fun p => by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [hrew]; exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_out, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal hint_out (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hlint_le

/-- **Cut-off `k = some d` case of `projT_dxT_diff_projT_L2`** (100% unconditional):
`‖cylProj T (lam * (dxT (some d) Zs q - dxT (some d) 0 q))‖_{L²} ≤ C * (δ₁² + δ₂) * ‖q‖_{L²}`
with `C` COMPLETELY INDEPENDENT of `N, d, lam, μ, T, Z₁, Z₂, q`! -/
theorem projT_dxT_diff_projT_L2_cut (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {d lam μ : ℝ} {T : Finset ℕ},
        1 ≤ N → d₀ ≤ d → (1 / 2 ≤ lam ∧ lam ≤ 2) → 0 < μ → μ < 1 / 4 →
        (∀ n ∈ T, Terminal.inBandT μ ((n : ℝ) / (N : ℝ))) →
        ∀ {g₁ h₁ : ℝ → ℝ} {Z₂ : ℝ × ℝ → ℝ} {δ₁ δ₂ : ℝ} {c s : ℕ → ℝ → ℝ},
          let Z₁ : ℝ × ℝ → ℝ := fun p => g₁ p.2 * cos p.1 + h₁ p.2 * sin p.1
          let Zs : ℝ × ℝ → ℝ := fun p => Z₁ p + Z₂ p
          let q : ℝ × ℝ → ℝ := fun p =>
            ∑ n ∈ T, (c n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + s n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
          0 ≤ δ₁ → 0 ≤ δ₂ → δ₁ + δ₂ ≤ ε →
          CmLe P 2 Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P 2 Z₂ δ₂ →
          (∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (c n) P.E ∧ ContDiffOn ℝ (1 : ℕ) (s n) P.E) →
          Integrable (fun p => (cylProj N (T : Set ℕ) (fun a =>
              lam * dxT ϱ (some d) lam P Zs q a - lam * dxT ϱ (some d) lam P (fun _ => 0) q a) p) ^ 2)
            (cylMeasure (N : ℝ) P) ∧
          ∫ p, (cylProj N (T : Set ℕ) (fun a =>
              lam * dxT ϱ (some d) lam P Zs q a - lam * dxT ϱ (some d) lam P (fun _ => 0) q a) p) ^ 2
              ∂(cylMeasure (N : ℝ) P) ≤
            (C * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ p, q p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
  obtain ⟨ε_lip, hε_lip_pos, hLip⟩ := Tcut_diff_and_lip_x ϱ hP
  let C_L : ℝ := max 2 (2 / P.lo)
  have hCL_ge2 : 2 ≤ C_L := le_max_left _ _
  have hCL_pos : 0 < C_L := by linarith
  let ε : ℝ := min (min ε_lip (1 / (4 * C_L))) (min (1 / 4) 1)
  have hε_pos : 0 < ε := lt_min (lt_min hε_lip_pos (by positivity)) (by norm_num)
  let d₀ : ℝ := max (4 * (P.hi + 1)) 12
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let M_env : ℝ := 8 * max 1 (2 * P.hi) + 16
  have hM_env_pos : 0 < M_env := by dsimp only [M_env]; positivity
  let C_rem : ℝ := 16 * (2 * π)⁻¹ * 2 * (max (64 * C_L ^ 2 + 2 * C_L) (64 + 4 * P.hi))
  let C : ℝ := (5 / 2) * C_rem * M_env
  refine ⟨C, ε, d₀, by dsimp only [C, C_rem]; positivity, hε_pos, le_rfl, ?_⟩
  intro N d lam μ T hN hd ⟨hlam_lo, hlam_hi⟩ hμ0 hμ_lt hT g₁ h₁ Z₂ δ₁ δ₂ c s Z₁ Zs q
    hδ₁0 hδ₂0 hδε hZ₁_cm hZ₂_per hZ₂_cm hcs_cd
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hlam_pos : 0 < lam := by linarith
  have hd_pos : 0 < d := lt_of_lt_of_le hd₀_pos hd
  have hδ₁_le1 : δ₁ ≤ 1 := by linarith [hδε.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hδ₂_le1 : δ₂ ≤ 1 := by linarith [hδε.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hδ_sum_lip : δ₁ + δ₂ ≤ ε_lip := hδε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_sum_4CL : C_L * (δ₁ + δ₂) ≤ 1 / 4 := by
    have h1 : δ₁ + δ₂ ≤ 1 / (4 * C_L) := hδε.trans ((min_le_left _ _).trans (min_le_right _ _))
    have := (le_div_iff₀ (show 0 < 4 * C_L by positivity)).1 h1; linarith
  have hδ_sum_4 : δ₁ + δ₂ ≤ 1 / 4 := hδε.trans ((min_le_right _ _).trans (min_le_left _ _))
  -- Basic periodicity, smoothness, and boundedness of `Z₁, Zs, q`
  have hZ₁_per : PerX (N : ℝ) Z₁ := fun p => by
    dsimp only [Z₁]
    rw [show p.1 + 2 * π * (N : ℝ) = p.1 + (N : ℝ) * (2 * π) by ring,
      Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hZs_per : PerX (N : ℝ) Zs := fun p => by dsimp only [Zs]; rw [hZ₁_per p, hZ₂_per p]
  have hZs_cm : CmLe P 2 Zs (δ₁ + δ₂) := cmLe_add hP hZ₁_cm hZ₂_cm
  have hq_per : PerX (N : ℝ) q := fun p => by
    dsimp only [q]
    refine Finset.sum_congr rfl fun n _ => ?_
    have harg : (n : ℝ) * (p.1 + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * p.1 / (N : ℝ) + (n : ℝ) * (2 * π) := by
      field_simp [hNpos.ne']
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) := by
    refine ContDiffOn.sum fun n hn => ?_
    have hcn : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => c n p.2) (univ ×ˢ P.E) :=
      (hcs_cd n hn).1.comp contDiff_snd.contDiffOn fun p hp => hp.2
    have hsn : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => s n p.2) (univ ×ˢ P.E) :=
      (hcs_cd n hn).2.comp contDiff_snd.contDiffOn fun p hp => hp.2
    have hcos : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => cos ((n : ℝ) * p.1 / (N : ℝ))) (univ ×ˢ P.E) :=
      (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_fst).div_const (N : ℝ))).of_le
        (WithTop.coe_le_coe.2 le_top) |>.contDiffOn
    have hsin : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => sin ((n : ℝ) * p.1 / (N : ℝ))) (univ ×ˢ P.E) :=
      (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const (N : ℝ))).of_le
        (WithTop.coe_le_coe.2 le_top) |>.contDiffOn
    exact (hcn.mul hcos).add (hsn.mul hsin)
  -- Uniform bound `Mq` on `q` over `univ ×ˢ P.E`
  have hq_bdd : ∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ p : ℝ × ℝ, p.2 ∈ P.E → |q p| ≤ Mq := by
    have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E) :=
      isCompact_Icc.prod (by rw [hE]; exact isCompact_Icc.union isCompact_Icc)
    obtain ⟨M0, hM0⟩ := hcomp.exists_bound_of_continuousOn (hq_cd1.continuousOn.mono fun p hp => ⟨trivial, hp.2⟩)
    refine ⟨max 0 M0, le_max_left _ _, fun p hp => ?_⟩
    have hPpos : 0 < 2 * π * (N : ℝ) := by positivity
    let k : ℤ := ⌊p.1 / (2 * π * (N : ℝ))⌋
    let r : ℝ := p.1 - (k : ℝ) * (2 * π * (N : ℝ))
    have hr_mem : (r, p.2) ∈ Icc (0 : ℝ) (2 * π * (N : ℝ)) ×ˢ P.E :=
      ⟨⟨by have := (le_div_iff₀ hPpos).1 (Int.floor_le (p.1 / (2 * π * (N : ℝ)))); dsimp only [r]; linarith,
        by have := (div_lt_iff₀ hPpos).1 (Int.lt_floor_add_one (p.1 / (2 * π * (N : ℝ)))); dsimp only [r]; linarith⟩, hp⟩
    have hqp : q p = q (r, p.2) := by
      have hp_per : Function.Periodic (fun x => q (x, p.2)) (2 * π * (N : ℝ)) := fun x => hq_per (x, p.2)
      have h1 := hp_per.int_mul k r
      have hadd : r + (k : ℝ) * (2 * π * (N : ℝ)) = p.1 := by dsimp only [r]; ring
      simpa [zsmul_eq_mul, hadd] using h1
    rw [hqp]
    have h1 := hM0 (r, p.2) hr_mem; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_right _ _)
  obtain ⟨Mq, hMq_nn, hMq⟩ := hq_bdd
  -- Recover bounds on `g₁, h₁` from `Z₁ (0, y) = g₁ y`, `Z₁ (π/2, y) = h₁ y`!
  have hg₁_eq : ∀ y : ℝ, g₁ y = Z₁ (0, y) := fun y => by dsimp only [Z₁]; simp
  have hh₁_eq : ∀ y : ℝ, h₁ y = Z₁ (π / 2, y) := fun y => by dsimp only [Z₁]; simp
  have hg₁_bd : ∀ y ∈ P.E, |g₁ y| ≤ δ₁ := fun y hy => by
    rw [hg₁_eq]; simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hZ₁_cm.2 0 (Nat.zero_le 2) (0, y) ⟨trivial, hy⟩
  have hh₁_bd : ∀ y ∈ P.E, |h₁ y| ≤ δ₁ := fun y hy => by
    rw [hh₁_eq]; simpa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using hZ₁_cm.2 0 (Nat.zero_le 2) (π / 2, y) ⟨trivial, hy⟩
  have hZ₁_cm1 : CmLe P 1 Z₁ δ₁ := ⟨hZ₁_cm.1.of_le (by norm_num), fun i hi p hp => hZ₁_cm.2 i (by omega) p hp⟩
  have hZ₂_cm1 : CmLe P 1 Z₂ δ₂ := ⟨hZ₂_cm.1.of_le (by norm_num), fun i hi p hp => hZ₂_cm.2 i (by omega) p hp⟩
  have hg₁_lip : ∀ y₁ ∈ P.E, ∀ y₂ ∈ P.E, |g₁ y₁ - g₁ y₂| ≤ C_L * δ₁ * |y₁ - y₂| := fun y₁ hy₁ y₂ hy₂ => by
    rw [hg₁_eq, hg₁_eq]
    have h := cmLe1_strip_lip hP hδ₁0 hZ₁_cm1 (p₁ := (0, y₁)) (p₂ := (0, y₂)) hy₁ hy₂
    simpa [rad, Real.sqrt_sq_eq_abs] using h
  have hh₁_lip : ∀ y₁ ∈ P.E, ∀ y₂ ∈ P.E, |h₁ y₁ - h₁ y₂| ≤ C_L * δ₁ * |y₁ - y₂| := fun y₁ hy₁ y₂ hy₂ => by
    rw [hh₁_eq, hh₁_eq]
    have h := cmLe1_strip_lip hP hδ₁0 hZ₁_cm1 (p₁ := (π / 2, y₁)) (p₂ := (π / 2, y₂)) hy₁ hy₂
    simpa [rad, Real.sqrt_sq_eq_abs] using h
  -- Exact `cos x` / `sin x` shift decomposition of `Z₁ (x, y) - Z₁ (x - w, y')`!
  let Ac : ℝ → ℝ → ℝ → ℝ := fun w y y' => g₁ y - g₁ y' * cos w + h₁ y' * sin w
  let As : ℝ → ℝ → ℝ → ℝ := fun w y y' => h₁ y - h₁ y' * cos w - g₁ y' * sin w
  have hZ₁_shift : ∀ (x w y y' : ℝ), Z₁ (x, y) - Z₁ (x - w, y') = Ac w y y' * cos x + As w y y' * sin x := fun x w y y' => by
    dsimp only [Z₁, Ac, As]; rw [Real.cos_sub, Real.sin_sub]; ring
  have hAc_bd : ∀ (w : ℝ) {y y' : ℝ}, y ∈ P.E → y' ∈ P.E →
      |Ac w y y'| ≤ (C_L + 2) * δ₁ * rad (w, y - y') ∧ |Ac w y y'| ≤ 3 * δ₁ := fun w y y' hy hy' => by
    constructor
    · have h1 : Ac w y y' = (g₁ y - g₁ y') + g₁ y' * (1 - cos w) + h₁ y' * sin w := by dsimp only [Ac]; ring
      rw [h1]
      have hcos : |1 - cos w| ≤ |w| := by simpa [Real.cos_zero, abs_sub_comm] using Real.abs_cos_sub_cos_le 0 w
      have hsin : |sin w| ≤ |w| := Real.abs_sin_le_abs
      have hw_r : |w| ≤ rad (w, y - y') := by
        dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y')])
      have hv_r : |y - y'| ≤ rad (w, y - y') := by
        dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w])
      have htri1 : |(g₁ y - g₁ y') + g₁ y' * (1 - cos w) + h₁ y' * sin w| ≤
          |(g₁ y - g₁ y') + g₁ y' * (1 - cos w)| + |h₁ y' * sin w| :=
        abs_add_le ((g₁ y - g₁ y') + g₁ y' * (1 - cos w)) (h₁ y' * sin w)
      have htri2 : |(g₁ y - g₁ y') + g₁ y' * (1 - cos w)| ≤ |g₁ y - g₁ y'| + |g₁ y' * (1 - cos w)| :=
        abs_add_le (g₁ y - g₁ y') (g₁ y' * (1 - cos w))
      calc |(g₁ y - g₁ y') + g₁ y' * (1 - cos w) + h₁ y' * sin w|
          ≤ |g₁ y - g₁ y'| + |g₁ y' * (1 - cos w)| + |h₁ y' * sin w| := by linarith
        _ = |g₁ y - g₁ y'| + |g₁ y'| * |1 - cos w| + |h₁ y'| * |sin w| := by rw [abs_mul, abs_mul]
        _ ≤ C_L * δ₁ * |y - y'| + δ₁ * |w| + δ₁ * |w| :=
            add_le_add (add_le_add (hg₁_lip y hy y' hy') (mul_le_mul (hg₁_bd y' hy') hcos (abs_nonneg _) hδ₁0))
              (mul_le_mul (hh₁_bd y' hy') hsin (abs_nonneg _) hδ₁0)
        _ ≤ C_L * δ₁ * rad (w, y - y') + δ₁ * rad (w, y - y') + δ₁ * rad (w, y - y') := by gcongr
        _ = (C_L + 2) * δ₁ * rad (w, y - y') := by ring
    · have h1 : |g₁ y' * cos w| ≤ δ₁ := by
        rw [abs_mul]; exact (mul_le_mul (hg₁_bd y' hy') (abs_cos_le_one w) (abs_nonneg _) hδ₁0).trans (by rw [mul_one])
      have h2 : |h₁ y' * sin w| ≤ δ₁ := by
        rw [abs_mul]; exact (mul_le_mul (hh₁_bd y' hy') (abs_sin_le_one w) (abs_nonneg _) hδ₁0).trans (by rw [mul_one])
      dsimp only [Ac]
      have htri1 := abs_add_le (g₁ y - g₁ y' * cos w) (h₁ y' * sin w)
      have htri2 := abs_sub (g₁ y) (g₁ y' * cos w)
      linarith [hg₁_bd y hy]
  have hAs_bd : ∀ (w : ℝ) {y y' : ℝ}, y ∈ P.E → y' ∈ P.E →
      |As w y y'| ≤ (C_L + 2) * δ₁ * rad (w, y - y') ∧ |As w y y'| ≤ 3 * δ₁ := fun w y y' hy hy' => by
    constructor
    · have h1 : As w y y' = (h₁ y - h₁ y') + h₁ y' * (1 - cos w) - g₁ y' * sin w := by dsimp only [As]; ring
      rw [h1]
      have hcos : |1 - cos w| ≤ |w| := by simpa [Real.cos_zero, abs_sub_comm] using Real.abs_cos_sub_cos_le 0 w
      have hsin : |sin w| ≤ |w| := Real.abs_sin_le_abs
      have hw_r : |w| ≤ rad (w, y - y') := by
        dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (y - y')])
      have hv_r : |y - y'| ≤ rad (w, y - y') := by
        dsimp only [rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w])
      have htri1 := abs_sub ((h₁ y - h₁ y') + h₁ y' * (1 - cos w)) (g₁ y' * sin w)
      have htri2 := abs_add_le (h₁ y - h₁ y') (h₁ y' * (1 - cos w))
      calc |(h₁ y - h₁ y') + h₁ y' * (1 - cos w) - g₁ y' * sin w|
          ≤ |h₁ y - h₁ y'| + |h₁ y' * (1 - cos w)| + |g₁ y' * sin w| := by linarith
        _ = |h₁ y - h₁ y'| + |h₁ y'| * |1 - cos w| + |g₁ y'| * |sin w| := by rw [abs_mul, abs_mul]
        _ ≤ C_L * δ₁ * |y - y'| + δ₁ * |w| + δ₁ * |w| :=
            add_le_add (add_le_add (hh₁_lip y hy y' hy') (mul_le_mul (hh₁_bd y' hy') hcos (abs_nonneg _) hδ₁0))
              (mul_le_mul (hg₁_bd y' hy') hsin (abs_nonneg _) hδ₁0)
        _ ≤ C_L * δ₁ * rad (w, y - y') + δ₁ * rad (w, y - y') + δ₁ * rad (w, y - y') := by gcongr
        _ = (C_L + 2) * δ₁ * rad (w, y - y') := by ring
    · have h1 : |h₁ y' * cos w| ≤ δ₁ := by
        rw [abs_mul]; exact (mul_le_mul (hh₁_bd y' hy') (abs_cos_le_one w) (abs_nonneg _) hδ₁0).trans (by rw [mul_one])
      have h2 : |g₁ y' * sin w| ≤ δ₁ := by
        rw [abs_mul]; exact (mul_le_mul (hg₁_bd y' hy') (abs_sin_le_one w) (abs_nonneg _) hδ₁0).trans (by rw [mul_one])
      dsimp only [As]
      have htri1 := abs_sub (h₁ y - h₁ y' * cos w) (g₁ y' * sin w)
      have htri2 := abs_sub (h₁ y) (h₁ y' * cos w)
      linarith [hh₁_bd y hy]
  -- Define `Kenv := env_r1_r3` and verify its `L¹` bound `≤ M_env`
  let Kenv : ℝ × ℝ → ℝ := fun z =>
    if |z.2| ≤ 2 * P.hi then (if rad z ≤ 1 then (rad z)⁻¹ else (rad z)⁻¹ ^ 3) else 0
  obtain ⟨hKenv_meas, hKenv_nn, hKenv_int, hKenv_le⟩ := env_r1_r3_L1_bound hhi_pos
  -- First-order shift kernel `K1c, K1s`, convolution pieces `Fc, Fs`, `G1 = cos x * Fc + sin x * Fs`, and remainder `Grem`!
  let μE : Measure (ℝ × ℝ) := volume.prod (volume.restrict P.E)
  let K1c : ℝ → ℝ → ℝ → ℝ := fun w y y' =>
    (2 * π * lam)⁻¹ * ϱ.toFun (w / (lam * d)) * (-(y - y') / rad (w / lam, y - y') ^ 3) * Ac w y y'
  let K1s : ℝ → ℝ → ℝ → ℝ := fun w y y' =>
    (2 * π * lam)⁻¹ * ϱ.toFun (w / (lam * d)) * (-(y - y') / rad (w / lam, y - y') ^ 3) * As w y y'
  let Fc : ℝ × ℝ → ℝ := fun a => ∫ w, ∫ y' in P.E, K1c w a.2 y' * q (a.1 - w, y')
  let Fs : ℝ × ℝ → ℝ := fun a => ∫ w, ∫ y' in P.E, K1s w a.2 y' * q (a.1 - w, y')
  let G1 : ℝ × ℝ → ℝ := fun a => cos a.1 * Fc a + sin a.1 * Fs a
  let D : ℝ × ℝ → ℝ := fun a => Tcut ϱ d lam P Zs q a - Tcut ϱ d lam P (fun _ => 0) q a
  let Grem : ℝ × ℝ → ℝ := fun a => D a - G1 a
  -- Step 1: Bound `|K1c w y y'|, |K1s w y y'| ≤ C1 * Kenv (w, y - y')` and prove `K1c, K1s` integrability on `μE`!
  let C1 : ℝ := 16 * (2 * π)⁻¹ * 2 * max (2 * (C_L + 2)) (6 * P.hi) * δ₁
  have hK1_dom : ∀ (w y y' : ℝ), y ∈ P.E → y' ∈ P.E →
      |K1c w y y'| ≤ C1 * Kenv (w, y - y') ∧ |K1s w y y'| ≤ C1 * Kenv (w, y - y') := by
    intro w y y' hy hy'
    have hvy : |y - y'| ≤ 2 * P.hi := (abs_sub y y').trans (by linarith [hy.2, hy'.2])
    have hinv_lam : lam⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith
    have hϱ : |ϱ.toFun (w / (lam * d))| ≤ 1 := by rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
    have hcore : ∀ (A : ℝ), |A| ≤ (C_L + 2) * δ₁ * rad (w, y - y') → |A| ≤ 3 * δ₁ →
        |(2 * π * lam)⁻¹ * ϱ.toFun (w / (lam * d)) * (-(y - y') / rad (w / lam, y - y') ^ 3) * A| ≤
          C1 * Kenv (w, y - y') := by
      intro A hA1 hA2
      have hfac1 : |(2 * π * lam)⁻¹ * ϱ.toFun (w / (lam * d))| ≤ (2 * π)⁻¹ * 2 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * π * lam)⁻¹), mul_inv]
        calc (2 * π)⁻¹ * lam⁻¹ * |ϱ.toFun _| ≤ (2 * π)⁻¹ * 2 * 1 := by gcongr
          _ = (2 * π)⁻¹ * 2 := mul_one _
      have hfac2 : |-(y - y') / rad (w / lam, y - y') ^ 3 * A| ≤
          max (2 * (C_L + 2)) (6 * P.hi) * δ₁ *
            (if rad (w / lam, y - y') ≤ 1 then (rad (w / lam, y - y'))⁻¹ else (rad (w / lam, y - y'))⁻¹ ^ 3) := by
        set rl := rad (w / lam, y - y')
        have hrl_nn : 0 ≤ rl := Real.sqrt_nonneg _
        have hrad_le : rad (w, y - y') ≤ 2 * rl := by linarith [(rad_div_lam_bounds (u := w) (v := y - y') hlam_lo hlam_hi).1]
        rw [abs_mul, abs_div, abs_neg, abs_pow, abs_of_nonneg hrl_nn]
        by_cases hrl : rl ≤ 1
        · simp only [hrl, ↓reduceIte]
          by_cases hrl0 : rl = 0
          · simp [hrl0]
          · have hrlp : 0 < rl := lt_of_le_of_ne hrl_nn (Ne.symm hrl0)
            have hv_rl : |y - y'| ≤ rl := by
              dsimp only [rl, rad]; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (w / lam)])
            calc |y - y'| / rl ^ 3 * |A|
                ≤ rl / rl ^ 3 * ((C_L + 2) * δ₁ * (2 * rl)) :=
                  mul_le_mul (div_le_div_of_nonneg_right hv_rl (by positivity))
                    (hA1.trans (mul_le_mul_of_nonneg_left hrad_le (by positivity))) (abs_nonneg _) (by positivity)
              _ = 2 * (C_L + 2) * δ₁ * rl⁻¹ := by field_simp [hrlp.ne']
              _ ≤ max (2 * (C_L + 2)) (6 * P.hi) * δ₁ * rl⁻¹ := by
                  have : 2 * (C_L + 2) ≤ max (2 * (C_L + 2)) (6 * P.hi) := le_max_left _ _
                  gcongr
        · simp only [hrl, ↓reduceIte]
          calc |y - y'| / rl ^ 3 * |A|
              ≤ (2 * P.hi) / rl ^ 3 * (3 * δ₁) :=
                mul_le_mul (div_le_div_of_nonneg_right hvy (by positivity)) hA2 (abs_nonneg _) (by positivity)
            _ = 6 * P.hi * δ₁ * rl⁻¹ ^ 3 := by rw [div_eq_mul_inv, inv_pow]; ring
            _ ≤ max (2 * (C_L + 2)) (6 * P.hi) * δ₁ * rl⁻¹ ^ 3 := by
                have : 6 * P.hi ≤ max (2 * (C_L + 2)) (6 * P.hi) := le_max_right _ _
                gcongr
      have henv := env_r1_r3_lam_le (u := w) (v := y - y') hlam_lo hlam_hi hvy
      rw [show (2 * π * lam)⁻¹ * ϱ.toFun (w / (lam * d)) * (-(y - y') / rad (w / lam, y - y') ^ 3) * A =
            ((2 * π * lam)⁻¹ * ϱ.toFun (w / (lam * d))) * (-(y - y') / rad (w / lam, y - y') ^ 3 * A) by ring, abs_mul]
      calc _ ≤ ((2 * π)⁻¹ * 2) * (max (2 * (C_L + 2)) (6 * P.hi) * δ₁ *
              (if rad (w / lam, y - y') ≤ 1 then (rad (w / lam, y - y'))⁻¹ else (rad (w / lam, y - y'))⁻¹ ^ 3)) :=
            mul_le_mul hfac1 hfac2 (abs_nonneg _) (by positivity)
        _ ≤ ((2 * π)⁻¹ * 2) * (max (2 * (C_L + 2)) (6 * P.hi) * δ₁ * (16 * Kenv (w, y - y'))) := by gcongr
        _ = C1 * Kenv (w, y - y') := by dsimp only [C1]; ring
    exact ⟨hcore (Ac w y y') (hAc_bd w hy hy').1 (hAc_bd w hy hy').2,
      hcore (As w y y') (hAs_bd w hy hy').1 (hAs_bd w hy hy').2⟩
  -- Step 2: `cylModeC N G1 m y = 0` and `cylModeS N G1 m y = 0` for all `m ∈ T` and `y ∈ P.E`!
  have hKenv_y_int : ∀ y ∈ P.E, Integrable (fun z : ℝ × ℝ => Kenv (z.1, y - z.2)) μE := fun y hy => by
    have h1 : Integrable (fun z : ℝ × ℝ => Kenv ((0, y) - z)) volume := hKenv_int.comp_sub_left (0, y)
    have h2 : IntegrableOn (fun z : ℝ × ℝ => Kenv (-z.1, y - z.2)) ((univ : Set ℝ) ×ˢ P.E) volume :=
      (h1.integrableOn (s := (univ : Set ℝ) ×ˢ P.E)).congr_fun (fun z _ => by simp [Prod.sub_def])
        (MeasurableSet.univ.prod hE_meas)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at h2
    refine h2.congr (Eventually.of_forall fun z => ?_)
    dsimp only [Kenv, rad]; simp only [neg_sq]; rfl
  have hG1_props : ∀ y ∈ P.E, Continuous (fun x => G1 (x, y)) ∧
      ∀ m ∈ T, cylModeC N G1 m y = 0 ∧ cylModeS N G1 m y = 0 := by
    intro y hy
    have hK1_int : ∀ (fn : ℝ → ℝ → ℝ),
        (∀ w y', y' ∈ P.E → |fn w y'| ≤ C1 * Kenv (w, y - y')) →
        AEStronglyMeasurable (fun z : ℝ × ℝ => fn z.1 z.2) μE →
        ∀ (wfn : ℝ × ℝ → ℝ), ContinuousOn wfn (univ ×ˢ P.E) → (∃ Mw, ∀ z : ℝ × ℝ, z.2 ∈ P.E → |wfn z| ≤ Mw) →
        Integrable (fun z : ℝ × ℝ => fn z.1 z.2 * wfn z) μE := by
      intro fn hfn_bd hfn_meas wfn hwfn_c ⟨Mw, hMw⟩
      have hMw_nn : 0 ≤ max 0 Mw := le_max_left _ _
      have hwfn_m : AEStronglyMeasurable wfn μE := by
        have h1 : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
          dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [h1]; exact hwfn_c.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
      refine ((hKenv_y_int y hy).const_mul (C1 * max 0 Mw)).mono' (hfn_meas.mul hwfn_m) ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      calc |fn z.1 z.2| * |wfn z|
          ≤ (C1 * Kenv (z.1, y - z.2)) * max 0 Mw :=
            mul_le_mul (hfn_bd z.1 z.2 hz) ((hMw z hz).trans (le_max_right _ _)) (abs_nonneg _)
              (mul_nonneg (by dsimp only [C1]; positivity) (hKenv_nn _))
        _ = C1 * max 0 Mw * Kenv (z.1, y - z.2) := by ring
    have hg₁_c : ContinuousOn g₁ P.E := by
      have h : g₁ = fun y' => Z₁ (0, y') := funext hg₁_eq
      rw [h]; exact hZ₁_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨trivial, hy'⟩
    have hh₁_c : ContinuousOn h₁ P.E := by
      have h : h₁ = fun y' => Z₁ (π / 2, y') := funext hh₁_eq
      rw [h]; exact hZ₁_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨trivial, hy'⟩
    have hK1c_meas : AEStronglyMeasurable (fun z : ℝ × ℝ => K1c z.1 y z.2) μE := by
      have h1 : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
        dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [h1]
      have hAc_m : AEStronglyMeasurable (fun z : ℝ × ℝ => Ac z.1 y z.2) (volume.restrict (univ ×ˢ P.E)) := by
        have hc : ContinuousOn (fun z : ℝ × ℝ => Ac z.1 y z.2) (univ ×ˢ P.E) :=
          (continuousOn_const.sub ((hg₁_c.comp continuousOn_snd fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => hz.2).mul
            (Real.continuous_cos.comp continuous_fst).continuousOn)).add
            ((hh₁_c.comp continuousOn_snd fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => hz.2).mul
              (Real.continuous_sin.comp continuous_fst).continuousOn)
        exact hc.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
      have hpre_m : Measurable (fun z : ℝ × ℝ => (2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) *
          (-(y - z.2) / rad (z.1 / lam, y - z.2) ^ 3)) := by
        have hrad : Measurable (fun z : ℝ × ℝ => rad (z.1 / lam, y - z.2)) :=
          (((continuous_fst.div_const lam).pow 2).add ((continuous_const.sub continuous_snd).pow 2)).sqrt.measurable
        exact (measurable_const.mul (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const (lam * d)))).mul
          ((measurable_const.sub measurable_snd).neg.div (hrad.pow_const 3))
      exact hpre_m.aestronglyMeasurable.mul hAc_m
    have hK1s_meas : AEStronglyMeasurable (fun z : ℝ × ℝ => K1s z.1 y z.2) μE := by
      have h1 : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
        dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      rw [h1]
      have hAs_m : AEStronglyMeasurable (fun z : ℝ × ℝ => As z.1 y z.2) (volume.restrict (univ ×ˢ P.E)) := by
        have hc : ContinuousOn (fun z : ℝ × ℝ => As z.1 y z.2) (univ ×ˢ P.E) :=
          (continuousOn_const.sub ((hh₁_c.comp continuousOn_snd fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => hz.2).mul
            (Real.continuous_cos.comp continuous_fst).continuousOn)).sub
            ((hg₁_c.comp continuousOn_snd fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => hz.2).mul
              (Real.continuous_sin.comp continuous_fst).continuousOn)
        exact hc.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
      have hpre_m : Measurable (fun z : ℝ × ℝ => (2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) *
          (-(y - z.2) / rad (z.1 / lam, y - z.2) ^ 3)) := by
        have hrad : Measurable (fun z : ℝ × ℝ => rad (z.1 / lam, y - z.2)) :=
          (((continuous_fst.div_const lam).pow 2).add ((continuous_const.sub continuous_snd).pow 2)).sqrt.measurable
        exact (measurable_const.mul (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const (lam * d)))).mul
          ((measurable_const.sub measurable_snd).neg.div (hrad.pow_const 3))
      exact hpre_m.aestronglyMeasurable.mul hAs_m
    have hexpand : ∀ (fn : ℝ → ℝ → ℝ),
        (∀ w y', y' ∈ P.E → |fn w y'| ≤ C1 * Kenv (w, y - y')) →
        AEStronglyMeasurable (fun z : ℝ × ℝ => fn z.1 z.2) μE →
        ∃ (α β : ℕ → ℝ), ∀ x : ℝ,
          (∫ w, ∫ y' in P.E, fn w y' * q (x - w, y')) =
            ∑ n ∈ T, (α n * cos ((n : ℝ) * x / (N : ℝ)) + β n * sin ((n : ℝ) * x / (N : ℝ))) := by
      intro fn hfn_bd hfn_meas
      let α : ℕ → ℝ := fun n => ∫ z, fn z.1 z.2 * (c n z.2 * cos ((n : ℝ) * z.1 / (N : ℝ)) -
        s n z.2 * sin ((n : ℝ) * z.1 / (N : ℝ))) ∂μE
      let β : ℕ → ℝ := fun n => ∫ z, fn z.1 z.2 * (c n z.2 * sin ((n : ℝ) * z.1 / (N : ℝ)) +
        s n z.2 * cos ((n : ℝ) * z.1 / (N : ℝ))) ∂μE
      refine ⟨α, β, fun x => ?_⟩
      have hq_sh_int : Integrable (fun z : ℝ × ℝ => fn z.1 z.2 * q (x - z.1, z.2)) μE :=
        hK1_int fn hfn_bd hfn_meas (fun z => q (x - z.1, z.2))
          (hq_cd1.continuousOn.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) fun z hz => ⟨trivial, hz.2⟩)
          ⟨Mq, fun z hz => hMq (x - z.1, z.2) hz⟩
      rw [← integral_prod _ hq_sh_int]
      have hpt_q : ∀ z : ℝ × ℝ, fn z.1 z.2 * q (x - z.1, z.2) =
          ∑ n ∈ T, ((fn z.1 z.2 * (c n z.2 * cos ((n : ℝ) * z.1 / (N : ℝ)) - s n z.2 * sin ((n : ℝ) * z.1 / (N : ℝ)))) *
              cos ((n : ℝ) * x / (N : ℝ)) +
            (fn z.1 z.2 * (c n z.2 * sin ((n : ℝ) * z.1 / (N : ℝ)) + s n z.2 * cos ((n : ℝ) * z.1 / (N : ℝ)))) *
              sin ((n : ℝ) * x / (N : ℝ))) := fun z => by
        dsimp only [q]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        have harg : (n : ℝ) * (x - z.1) / (N : ℝ) = (n : ℝ) * x / (N : ℝ) - (n : ℝ) * z.1 / (N : ℝ) := by ring
        rw [harg, Real.cos_sub, Real.sin_sub]; ring
      simp_rw [hpt_q]
      have hterm_int : ∀ n ∈ T,
          Integrable (fun z : ℝ × ℝ => fn z.1 z.2 * (c n z.2 * cos ((n : ℝ) * z.1 / (N : ℝ)) -
            s n z.2 * sin ((n : ℝ) * z.1 / (N : ℝ)))) μE ∧
          Integrable (fun z : ℝ × ℝ => fn z.1 z.2 * (c n z.2 * sin ((n : ℝ) * z.1 / (N : ℝ)) +
            s n z.2 * cos ((n : ℝ) * z.1 / (N : ℝ)))) μE := fun n hn => by
        have hcompE : IsCompact P.E := by rw [hE]; exact isCompact_Icc.union isCompact_Icc
        obtain ⟨Mc, hMc⟩ := hcompE.exists_bound_of_continuousOn (hcs_cd n hn).1.continuousOn
        obtain ⟨Ms, hMs⟩ := hcompE.exists_bound_of_continuousOn (hcs_cd n hn).2.continuousOn
        constructor
        · refine hK1_int fn hfn_bd hfn_meas _ ?_ ⟨max 0 Mc + max 0 Ms, fun z hz => ?_⟩
          · exact (((hcs_cd n hn).1.continuousOn.comp continuousOn_snd fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => hz.2).mul
              (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const _)).continuousOn).sub
              (((hcs_cd n hn).2.continuousOn.comp continuousOn_snd fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => hz.2).mul
                (Real.continuous_sin.comp ((continuous_const.mul continuous_fst).div_const _)).continuousOn)
          · have h1 := hMc z.2 hz; rw [Real.norm_eq_abs] at h1
            have h2 := hMs z.2 hz; rw [Real.norm_eq_abs] at h2
            calc |c n z.2 * cos _ - s n z.2 * sin _| ≤ |c n z.2 * cos _| + |s n z.2 * sin _| := abs_sub _ _
              _ = |c n z.2| * |cos _| + |s n z.2| * |sin _| := by rw [abs_mul, abs_mul]
              _ ≤ max 0 Mc * 1 + max 0 Ms * 1 := add_le_add
                  (mul_le_mul (h1.trans (le_max_right _ _)) (abs_cos_le_one _) (abs_nonneg _) (le_max_left _ _))
                  (mul_le_mul (h2.trans (le_max_right _ _)) (abs_sin_le_one _) (abs_nonneg _) (le_max_left _ _))
              _ = max 0 Mc + max 0 Ms := by ring
        · refine hK1_int fn hfn_bd hfn_meas _ ?_ ⟨max 0 Mc + max 0 Ms, fun z hz => ?_⟩
          · exact (((hcs_cd n hn).1.continuousOn.comp continuousOn_snd fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => hz.2).mul
              (Real.continuous_sin.comp ((continuous_const.mul continuous_fst).div_const _)).continuousOn).add
              (((hcs_cd n hn).2.continuousOn.comp continuousOn_snd fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => hz.2).mul
                (Real.continuous_cos.comp ((continuous_const.mul continuous_fst).div_const _)).continuousOn)
          · have h1 := hMc z.2 hz; rw [Real.norm_eq_abs] at h1
            have h2 := hMs z.2 hz; rw [Real.norm_eq_abs] at h2
            calc |c n z.2 * sin _ + s n z.2 * cos _| ≤ |c n z.2 * sin _| + |s n z.2 * cos _| := abs_add_le _ _
              _ = |c n z.2| * |sin _| + |s n z.2| * |cos _| := by rw [abs_mul, abs_mul]
              _ ≤ max 0 Mc * 1 + max 0 Ms * 1 := add_le_add
                  (mul_le_mul (h1.trans (le_max_right _ _)) (abs_sin_le_one _) (abs_nonneg _) (le_max_left _ _))
                  (mul_le_mul (h2.trans (le_max_right _ _)) (abs_cos_le_one _) (abs_nonneg _) (le_max_left _ _))
              _ = max 0 Mc + max 0 Ms := by ring
      rw [integral_finset_sum_mu T
        (fun n (z : ℝ × ℝ) =>
          fn z.1 z.2 * (c n z.2 * cos ((n : ℝ) * z.1 / (N : ℝ)) - s n z.2 * sin ((n : ℝ) * z.1 / (N : ℝ))) *
              cos ((n : ℝ) * x / (N : ℝ)) +
            fn z.1 z.2 * (c n z.2 * sin ((n : ℝ) * z.1 / (N : ℝ)) + s n z.2 * cos ((n : ℝ) * z.1 / (N : ℝ))) *
              sin ((n : ℝ) * x / (N : ℝ)))
        fun n hn => ((hterm_int n hn).1.mul_const _).add ((hterm_int n hn).2.mul_const _)]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [integral_add ((hterm_int n hn).1.mul_const _) ((hterm_int n hn).2.mul_const _),
        integral_mul_const, integral_mul_const]
    obtain ⟨αc, βc, hFc_eq⟩ := hexpand (fun w y' => K1c w y y') (fun w y' hy' => (hK1_dom w y y' hy hy').1) hK1c_meas
    obtain ⟨αs, βs, hFs_eq⟩ := hexpand (fun w y' => K1s w y y') (fun w y' hy' => (hK1_dom w y y' hy hy').2) hK1s_meas
    have hG1_slice : ∀ x : ℝ, G1 (x, y) =
        ((1 : ℝ) * cos x + (0 : ℝ) * sin x) * (∑ n ∈ T, (αc n * cos ((n : ℝ) * x / (N : ℝ)) + βc n * sin ((n : ℝ) * x / (N : ℝ)))) +
        ((0 : ℝ) * cos x + (1 : ℝ) * sin x) * (∑ n ∈ T, (αs n * cos ((n : ℝ) * x / (N : ℝ)) + βs n * sin ((n : ℝ) * x / (N : ℝ)))) :=
      fun x => by dsimp only [G1, Fc, Fs]; rw [hFc_eq x, hFs_eq x]; ring
    refine ⟨by rw [show (fun x => G1 (x, y)) = _ from funext hG1_slice]; fun_prop, fun m hm => ?_⟩
    have h0T : 0 ∉ T := fun h0 => by
      have := hT 0 h0; unfold Terminal.inBandT at this; simp at this; linarith
    have hproj0 : ∀ x : ℝ, cylProj N (T : Set ℕ) G1 (x, y) = 0 := fun x => by
      let Pc : ℝ × ℝ → ℝ := fun p => ((1 : ℝ) * cos p.1 + (0 : ℝ) * sin p.1) *
        ∑ n ∈ T, (αc n * cos ((n : ℝ) * p.1 / (N : ℝ)) + βc n * sin ((n : ℝ) * p.1 / (N : ℝ)))
      let Ps : ℝ × ℝ → ℝ := fun p => ((0 : ℝ) * cos p.1 + (1 : ℝ) * sin p.1) *
        ∑ n ∈ T, (αs n * cos ((n : ℝ) * p.1 / (N : ℝ)) + βs n * sin ((n : ℝ) * p.1 / (N : ℝ)))
      have hproj_c : cylProj N (T : Set ℕ) Pc (x, y) = 0 :=
        cylProj_bandT_mul_pure_harm_eq_zero hN hμ_lt T hT (fun _ => 1) (fun _ => 0) (fun n _ => αc n) (fun n _ => βc n) (x, y)
      have hproj_s : cylProj N (T : Set ℕ) Ps (x, y) = 0 :=
        cylProj_bandT_mul_pure_harm_eq_zero hN hμ_lt T hT (fun _ => 0) (fun _ => 1) (fun n _ => αs n) (fun n _ => βs n) (x, y)
      have hmode_add : ∀ n ∈ T, cylModeC N G1 n y = cylModeC N Pc n y + cylModeC N Ps n y ∧
          cylModeS N G1 n y = cylModeS N Pc n y + cylModeS N Ps n y := fun n _ => by
        have hPc_c : Continuous (fun t => Pc (t, y)) := by dsimp only [Pc]; fun_prop
        have hPs_c : Continuous (fun t => Ps (t, y)) := by dsimp only [Ps]; fun_prop
        have hG1_eq : ∀ x : ℝ, G1 (x, y) = Pc (x, y) + Ps (x, y) := hG1_slice
        constructor
        · dsimp only [cylModeC]
          simp_rw [hG1_eq, add_mul]
          have h1 : IntervalIntegrable (fun t => Pc (t, y) * cos ((n : ℝ) * t / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun t => Pc (t, y) * cos ((n : ℝ) * t / (N : ℝ))) from hPc_c.mul (by fun_prop)).intervalIntegrable _ _
          have h2 : IntervalIntegrable (fun t => Ps (t, y) * cos ((n : ℝ) * t / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun t => Ps (t, y) * cos ((n : ℝ) * t / (N : ℝ))) from hPs_c.mul (by fun_prop)).intervalIntegrable _ _
          rw [intervalIntegral.integral_add h1 h2]; ring
        · dsimp only [cylModeS]
          simp_rw [hG1_eq, add_mul]
          have h1 : IntervalIntegrable (fun t => Pc (t, y) * sin ((n : ℝ) * t / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun t => Pc (t, y) * sin ((n : ℝ) * t / (N : ℝ))) from hPc_c.mul (by fun_prop)).intervalIntegrable _ _
          have h2 : IntervalIntegrable (fun t => Ps (t, y) * sin ((n : ℝ) * t / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun t => Ps (t, y) * sin ((n : ℝ) * t / (N : ℝ))) from hPs_c.mul (by fun_prop)).intervalIntegrable _ _
          rw [intervalIntegral.integral_add h1 h2]; ring
      rw [cylProj_finset_eq T h0T] at hproj_c hproj_s ⊢
      dsimp only at hproj_c hproj_s ⊢
      calc ∑ n ∈ T, (cylModeC N G1 n y * cos ((n : ℝ) * x / (N : ℝ)) + cylModeS N G1 n y * sin ((n : ℝ) * x / (N : ℝ)))
          = (∑ n ∈ T, (cylModeC N Pc n y * cos ((n : ℝ) * x / (N : ℝ)) + cylModeS N Pc n y * sin ((n : ℝ) * x / (N : ℝ)))) +
            (∑ n ∈ T, (cylModeC N Ps n y * cos ((n : ℝ) * x / (N : ℝ)) + cylModeS N Ps n y * sin ((n : ℝ) * x / (N : ℝ)))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [(hmode_add n hn).1, (hmode_add n hn).2]; ring
        _ = 0 + 0 := by rw [hproj_c, hproj_s]
        _ = 0 := add_zero 0
    have hpars := cyl_parseval_finset_1D hN T h0T (fun n => cylModeC N G1 n y) (fun n => cylModeS N G1 n y)
    have hLHS0 : ∫ x in Ioc (0 : ℝ) (2 * π * (N : ℝ)),
        (∑ n ∈ T, (cylModeC N G1 n y * cos ((n : ℝ) * x / (N : ℝ)) +
          cylModeS N G1 n y * sin ((n : ℝ) * x / (N : ℝ)))) ^ 2 = 0 := by
      have hfun : (fun x => (∑ n ∈ T, (cylModeC N G1 n y * cos ((n : ℝ) * x / (N : ℝ)) +
            cylModeS N G1 n y * sin ((n : ℝ) * x / (N : ℝ)))) ^ 2) = fun _ => (0 : ℝ) := funext fun x => by
        have := hproj0 x; rw [cylProj_finset_eq T h0T] at this; dsimp only at this; rw [this, zero_pow two_ne_zero]
      rw [hfun, integral_zero]
    rw [hLHS0] at hpars
    have hsum0 : ∑ n ∈ T, (cylModeC N G1 n y ^ 2 + cylModeS N G1 n y ^ 2) = 0 := by
      have hπN : (0 : ℝ) < π * (N : ℝ) := by positivity
      nlinarith
    have hm0 : cylModeC N G1 m y ^ 2 + cylModeS N G1 m y ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun n _ => add_nonneg (sq_nonneg _) (sq_nonneg _)).1 hsum0 m hm
    exact ⟨sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (cylModeC N G1 m y), sq_nonneg (cylModeS N G1 m y)]),
      sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (cylModeC N G1 m y), sq_nonneg (cylModeS N G1 m y)])⟩
  -- Step 3: Pointwise Schur bound on `Grem a` for all `a` with `a.2 ∈ P.E`!
  let gSchur : ℝ × ℝ → ℝ := fun a =>
    ∫ z : ℝ × ℝ, Kenv z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |q b|) (a - z)
  have hGrem_le_schur : ∀ a : ℝ × ℝ, a.2 ∈ P.E → |Grem a| ≤ C_rem * (δ₁ ^ 2 + δ₂) * gSchur a := by
    intro a haE
    have hKrem_bd : ∀ z : ℝ × ℝ, z.2 ∈ P.E →
        let u := z.1 / lam
        let v := a.2 - z.2
        let h1 := Z₁ a - Z₁ (a.1 - z.1, z.2)
        let h2 := Z₂ a - Z₂ (a.1 - z.1, z.2)
        |(Gcut ϱ d (u, v + (h1 + h2)) - Gcut ϱ d (u, v)) / lam -
          (cos a.1 * K1c z.1 a.2 z.2 + sin a.1 * K1s z.1 a.2 z.2)| ≤
          C_rem * (δ₁ ^ 2 + δ₂) * Kenv (z.1, a.2 - z.2) := fun z hzE =>
      projT_cut_Krem_bd ϱ hP ((le_max_left _ _).trans hd) hlam_lo hlam_hi hδ₁0 hδ₂0 hδ₂_le1
        hδ_sum_4CL hδ_sum_4 hZ₁_cm hZ₂_cm haE hzE
    have hTZs := projT_cut_T_int_sh ϱ hP hd_pos hlam_lo hlam_hi (add_nonneg hδ₁0 hδ₂0) hδ_sum_4CL
      ⟨hZs_cm.1.of_le (by norm_num), fun i hi p hp => hZs_cm.2 i (by omega) p hp⟩ hq_cd1.continuousOn hMq_nn hMq haE
    have hT0 := projT_cut_T_int_sh ϱ hP hd_pos hlam_lo hlam_hi (Zf := fun _ => (0 : ℝ)) le_rfl (by simp)
      ⟨contDiffOn_const, fun i _ p _ => by cases i with | zero => simp | succ k => simp⟩
      hq_cd1.continuousOn hMq_nn hMq haE
    -- Integrability of `K1c * q` and `K1s * q` on `μE`
    have hFc_int : Integrable (fun z : ℝ × ℝ => K1c z.1 a.2 z.2 * q (a.1 - z.1, z.2)) μE := by
      have h1 : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
        dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hg₁_c : ContinuousOn g₁ P.E := by
        rw [show g₁ = fun y' => Z₁ (0, y') from funext hg₁_eq]
        exact hZ₁_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨trivial, hy'⟩
      have hh₁_c : ContinuousOn h₁ P.E := by
        rw [show h₁ = fun y' => Z₁ (π / 2, y') from funext hh₁_eq]
        exact hZ₁_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨trivial, hy'⟩
      have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => K1c z.1 a.2 z.2 * q (a.1 - z.1, z.2)) μE := by
        rw [h1]
        have hAc_m : ContinuousOn (fun z : ℝ × ℝ => Ac z.1 a.2 z.2) ((univ : Set ℝ) ×ˢ P.E) :=
          (continuousOn_const.sub ((hg₁_c.comp continuousOn_snd (fun (z : ℝ × ℝ) (h : z ∈ (univ : Set ℝ) ×ˢ P.E) => h.2)).mul
            (Real.continuous_cos.comp continuous_fst).continuousOn)).add
            ((hh₁_c.comp continuousOn_snd (fun (z : ℝ × ℝ) (h : z ∈ (univ : Set ℝ) ×ˢ P.E) => h.2)).mul
              (Real.continuous_sin.comp continuous_fst).continuousOn)
        have hpre_m : Measurable (fun z : ℝ × ℝ => (2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) *
            (-(a.2 - z.2) / rad (z.1 / lam, a.2 - z.2) ^ 3)) :=
          (measurable_const.mul (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const (lam * d)))).mul
            ((measurable_const.sub measurable_snd).neg.div
              ((((continuous_fst.div_const lam).pow 2).add ((continuous_const.sub continuous_snd).pow 2)).sqrt.measurable.pow_const 3))
        have hq_c : ContinuousOn (fun z : ℝ × ℝ => q (a.1 - z.1, z.2)) (univ ×ˢ P.E) :=
          hq_cd1.continuousOn.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) fun z hz => ⟨trivial, hz.2⟩
        exact ((hpre_m.aestronglyMeasurable.mul (hAc_m.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))).mul
          (hq_c.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)))
      refine ((hKenv_y_int a.2 haE).const_mul (C1 * Mq)).mono' hmeas ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      calc |K1c z.1 a.2 z.2| * |q (a.1 - z.1, z.2)|
          ≤ (C1 * Kenv (z.1, a.2 - z.2)) * Mq :=
            mul_le_mul (hK1_dom z.1 a.2 z.2 haE hz).1 (hMq _ hz) (abs_nonneg _)
              (mul_nonneg (by dsimp only [C1]; positivity) (hKenv_nn _))
        _ = C1 * Mq * Kenv (z.1, a.2 - z.2) := by ring
    have hFs_int : Integrable (fun z : ℝ × ℝ => K1s z.1 a.2 z.2 * q (a.1 - z.1, z.2)) μE := by
      have h1 : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
        dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hg₁_c : ContinuousOn g₁ P.E := by
        rw [show g₁ = fun y' => Z₁ (0, y') from funext hg₁_eq]
        exact hZ₁_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨trivial, hy'⟩
      have hh₁_c : ContinuousOn h₁ P.E := by
        rw [show h₁ = fun y' => Z₁ (π / 2, y') from funext hh₁_eq]
        exact hZ₁_cm.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun y' hy' => ⟨trivial, hy'⟩
      have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => K1s z.1 a.2 z.2 * q (a.1 - z.1, z.2)) μE := by
        rw [h1]
        have hAs_m : ContinuousOn (fun z : ℝ × ℝ => As z.1 a.2 z.2) ((univ : Set ℝ) ×ˢ P.E) :=
          (continuousOn_const.sub ((hh₁_c.comp continuousOn_snd (fun (z : ℝ × ℝ) (h : z ∈ (univ : Set ℝ) ×ˢ P.E) => h.2)).mul
            (Real.continuous_cos.comp continuous_fst).continuousOn)).sub
            ((hg₁_c.comp continuousOn_snd (fun (z : ℝ × ℝ) (h : z ∈ (univ : Set ℝ) ×ˢ P.E) => h.2)).mul
              (Real.continuous_sin.comp continuous_fst).continuousOn)
        have hpre_m : Measurable (fun z : ℝ × ℝ => (2 * π * lam)⁻¹ * ϱ.toFun (z.1 / (lam * d)) *
            (-(a.2 - z.2) / rad (z.1 / lam, a.2 - z.2) ^ 3)) :=
          (measurable_const.mul (ϱ.smooth.continuous.measurable.comp (measurable_fst.div_const (lam * d)))).mul
            ((measurable_const.sub measurable_snd).neg.div
              ((((continuous_fst.div_const lam).pow 2).add ((continuous_const.sub continuous_snd).pow 2)).sqrt.measurable.pow_const 3))
        have hq_c : ContinuousOn (fun z : ℝ × ℝ => q (a.1 - z.1, z.2)) (univ ×ˢ P.E) :=
          hq_cd1.continuousOn.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd) fun z hz => ⟨trivial, hz.2⟩
        exact ((hpre_m.aestronglyMeasurable.mul (hAs_m.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))).mul
          (hq_c.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)))
      refine ((hKenv_y_int a.2 haE).const_mul (C1 * Mq)).mono' hmeas ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      calc |K1s z.1 a.2 z.2| * |q (a.1 - z.1, z.2)|
          ≤ (C1 * Kenv (z.1, a.2 - z.2)) * Mq :=
            mul_le_mul (hK1_dom z.1 a.2 z.2 haE hz).2 (hMq _ hz) (abs_nonneg _)
              (mul_nonneg (by dsimp only [C1]; positivity) (hKenv_nn _))
        _ = C1 * Mq * Kenv (z.1, a.2 - z.2) := by ring
    have hGrem_int_eq : Grem a = ∫ z,
        ((Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zs a - Zs (a.1 - z.1, z.2))) - Gcut ϱ d (z.1 / lam, a.2 - z.2)) / lam -
          (cos a.1 * K1c z.1 a.2 z.2 + sin a.1 * K1s z.1 a.2 z.2)) * q (a.1 - z.1, z.2) ∂μE := by
      dsimp only [Grem, D, G1, Fc, Fs]
      have hTZs_i : Integrable (fun z : ℝ × ℝ =>
          Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zs a - Zs (a.1 - z.1, z.2))) * q (a.1 - z.1, z.2) / lam) μE := hTZs.1
      have hT0_i : Integrable (fun z : ℝ × ℝ =>
          Gcut ϱ d (z.1 / lam, a.2 - z.2 + ((0 : ℝ) - 0)) * q (a.1 - z.1, z.2) / lam) μE := hT0.1
      have h12 : (∫ z, (Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zs a - Zs (a.1 - z.1, z.2))) * q (a.1 - z.1, z.2) / lam -
            Gcut ϱ d (z.1 / lam, a.2 - z.2 + ((0 : ℝ) - 0)) * q (a.1 - z.1, z.2) / lam) ∂μE) =
          (∫ z, Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zs a - Zs (a.1 - z.1, z.2))) * q (a.1 - z.1, z.2) / lam ∂μE) -
          (∫ z, Gcut ϱ d (z.1 / lam, a.2 - z.2 + ((0 : ℝ) - 0)) * q (a.1 - z.1, z.2) / lam ∂μE) :=
        integral_sub hTZs_i hT0_i
      have h34 : (∫ z, (cos a.1 * (K1c z.1 a.2 z.2 * q (a.1 - z.1, z.2)) +
            sin a.1 * (K1s z.1 a.2 z.2 * q (a.1 - z.1, z.2))) ∂μE) =
          (∫ z, cos a.1 * (K1c z.1 a.2 z.2 * q (a.1 - z.1, z.2)) ∂μE) +
          (∫ z, sin a.1 * (K1s z.1 a.2 z.2 * q (a.1 - z.1, z.2)) ∂μE) :=
        integral_add (hFc_int.const_mul _) (hFs_int.const_mul _)
      have h1234 := integral_sub
        (show Integrable (fun z : ℝ × ℝ =>
            Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zs a - Zs (a.1 - z.1, z.2))) * q (a.1 - z.1, z.2) / lam -
            Gcut ϱ d (z.1 / lam, a.2 - z.2 + ((0 : ℝ) - 0)) * q (a.1 - z.1, z.2) / lam) μE from hTZs_i.sub hT0_i)
        (show Integrable (fun z : ℝ × ℝ =>
            cos a.1 * (K1c z.1 a.2 z.2 * q (a.1 - z.1, z.2)) +
            sin a.1 * (K1s z.1 a.2 z.2 * q (a.1 - z.1, z.2))) μE from (hFc_int.const_mul (cos a.1)).add (hFs_int.const_mul (sin a.1)))
      rw [hTZs.2, hT0.2, ← integral_prod _ hFc_int, ← integral_prod _ hFs_int,
        ← integral_const_mul, ← integral_const_mul]
      change (∫ z, _ ∂μE) - (∫ z, _ ∂μE) - ((∫ z, _ ∂μE) + (∫ z, _ ∂μE)) = _
      rw [← h12, ← h34, ← h1234]
      congr 1; funext z; simp only [sub_zero, add_zero]; ring
    have hgSchur_eq : gSchur a = ∫ z, Kenv (z.1, a.2 - z.2) * |q (a.1 - z.1, z.2)| ∂μE := by
      dsimp only [gSchur]
      have hvol_int : Integrable (fun z : ℝ × ℝ =>
          Kenv z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |q b|) (a - z)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        have hq_ind_m : AEStronglyMeasurable (Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |q b|)) volume :=
          (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2
            (hq_cd1.continuousOn.abs.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))
        have hcomp_m : AEStronglyMeasurable (fun z : ℝ × ℝ =>
            Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |q b|) (a - z)) volume :=
          hq_ind_m.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume a).quasiMeasurePreserving
        refine (hKenv_int.const_mul Mq).mono' (hKenv_meas.aestronglyMeasurable.mul hcomp_m) (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKenv_nn z)]
        by_cases hm : a - z ∈ (univ : Set ℝ) ×ˢ P.E
        · rw [Set.indicator_of_mem hm, abs_abs]
          calc Kenv z * |q (a - z)| ≤ Kenv z * Mq := mul_le_mul_of_nonneg_left (hMq _ hm.2) (hKenv_nn z)
            _ = Mq * Kenv z := mul_comm _ _
        · rw [Set.indicator_of_notMem hm, abs_zero, mul_zero]; exact mul_nonneg hMq_nn (hKenv_nn z)
      have hμE_int : Integrable (fun z : ℝ × ℝ => Kenv (z.1, a.2 - z.2) * |q (a.1 - z.1, z.2)|) μE := by
        have h1 : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
          dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => Kenv (z.1, a.2 - z.2) * |q (a.1 - z.1, z.2)|) μE := by
          rw [h1]
          have hKm : Measurable (fun z : ℝ × ℝ => Kenv (z.1, a.2 - z.2)) :=
            hKenv_meas.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
          have hqm : AEStronglyMeasurable (fun z : ℝ × ℝ => |q (a.1 - z.1, z.2)|) (volume.restrict ((univ : Set ℝ) ×ˢ P.E)) :=
            (hq_cd1.continuousOn.abs.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd)
              (fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => ⟨trivial, hz.2⟩)).aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
          exact hKm.aestronglyMeasurable.mul hqm
        refine ((hKenv_y_int a.2 haE).const_mul Mq).mono' hmeas ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hz
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKenv_nn _), abs_abs]
        calc Kenv (z.1, a.2 - z.2) * |q (a.1 - z.1, z.2)|
            ≤ Kenv (z.1, a.2 - z.2) * Mq := mul_le_mul_of_nonneg_left (hMq _ hz) (hKenv_nn _)
          _ = Mq * Kenv (z.1, a.2 - z.2) := mul_comm _ _
      rw [Measure.volume_eq_prod, integral_prod _ hvol_int, integral_prod _ hμE_int]
      congr 1; funext w
      rw [← integral_sub_left_eq_self (fun v => Kenv (w, v) *
        Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |q b|) (a - (w, v))) volume a.2]
      rw [← integral_indicator hE_meas]
      congr 1; funext y'
      have hsub_pt : a - (w, a.2 - y') = (a.1 - w, y') := by ext <;> simp
      rw [hsub_pt]
      by_cases hy' : y' ∈ P.E
      · rw [Set.indicator_of_mem hy', Set.indicator_of_mem (show (a.1 - w, y') ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hy'⟩)]
      · rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem (fun (h : (a.1 - w, y') ∈ (univ : Set ℝ) ×ˢ P.E) => hy' h.2), mul_zero]
    rw [hGrem_int_eq, hgSchur_eq, ← integral_const_mul]
    have hGrem_int : Integrable (fun z : ℝ × ℝ =>
        ((Gcut ϱ d (z.1 / lam, a.2 - z.2 + (Zs a - Zs (a.1 - z.1, z.2))) - Gcut ϱ d (z.1 / lam, a.2 - z.2)) / lam -
          (cos a.1 * K1c z.1 a.2 z.2 + sin a.1 * K1s z.1 a.2 z.2)) * q (a.1 - z.1, z.2)) μE := by
      refine ((hTZs.1.sub hT0.1).sub ((hFc_int.const_mul (cos a.1)).add (hFs_int.const_mul (sin a.1)))).congr
        (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply, Pi.add_apply, sub_zero, add_zero]; ring
    have hRHS_int : Integrable (fun z : ℝ × ℝ =>
        C_rem * (δ₁ ^ 2 + δ₂) * (Kenv (z.1, a.2 - z.2) * |q (a.1 - z.1, z.2)|)) μE := by
      have h1 : μE = volume.restrict ((univ : Set ℝ) ×ˢ P.E) := by
        dsimp only [μE]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hmeas : AEStronglyMeasurable (fun z : ℝ × ℝ => Kenv (z.1, a.2 - z.2) * |q (a.1 - z.1, z.2)|) μE := by
        rw [h1]
        have hKm : Measurable (fun z : ℝ × ℝ => Kenv (z.1, a.2 - z.2)) :=
          hKenv_meas.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
        have hqm : AEStronglyMeasurable (fun z : ℝ × ℝ => |q (a.1 - z.1, z.2)|) (volume.restrict ((univ : Set ℝ) ×ˢ P.E)) :=
          (hq_cd1.continuousOn.abs.comp ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd)
            (fun (z : ℝ × ℝ) (hz : z ∈ (univ : Set ℝ) ×ˢ P.E) => ⟨trivial, hz.2⟩)).aestronglyMeasurable (MeasurableSet.univ.prod hE_meas)
        exact hKm.aestronglyMeasurable.mul hqm
      refine (((hKenv_y_int a.2 haE).const_mul Mq).mono' hmeas ?_).const_mul _
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKenv_nn _), abs_abs]
      calc Kenv (z.1, a.2 - z.2) * |q (a.1 - z.1, z.2)|
          ≤ Kenv (z.1, a.2 - z.2) * Mq := mul_le_mul_of_nonneg_left (hMq _ hz) (hKenv_nn _)
        _ = Mq * Kenv (z.1, a.2 - z.2) := mul_comm _ _
    calc |∫ z, _ ∂μE| ≤ ∫ z, ‖_‖ ∂μE := (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)
      _ ≤ ∫ z, C_rem * (δ₁ ^ 2 + δ₂) * (Kenv (z.1, a.2 - z.2) * |q (a.1 - z.1, z.2)|) ∂μE := by
          refine integral_mono_ae hGrem_int.norm hRHS_int ?_
          filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with z hzE
          rw [Real.norm_eq_abs, abs_mul]
          have hZs_split : Zs a - Zs (a.1 - z.1, z.2) = (Z₁ a - Z₁ (a.1 - z.1, z.2)) + (Z₂ a - Z₂ (a.1 - z.1, z.2)) := by
            dsimp only [Zs]; ring
          rw [hZs_split]
          calc _ ≤ (C_rem * (δ₁ ^ 2 + δ₂) * Kenv (z.1, a.2 - z.2)) * |q (a.1 - z.1, z.2)| :=
                mul_le_mul_of_nonneg_right (hKrem_bd z hzE) (abs_nonneg _)
            _ = C_rem * (δ₁ ^ 2 + δ₂) * (Kenv (z.1, a.2 - z.2) * |q (a.1 - z.1, z.2)|) := by ring
  -- Step 4: Apply `OddSI.schur_L1_cyl` to `gSchur`!
  have hfin_N : IsFiniteMeasure (cylMeasure (N : ℝ) P) := by
    dsimp only [cylMeasure]
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have : IsFiniteMeasure (volume.restrict P.E) :=
      ⟨by
        rw [Measure.restrict_apply_univ, hE]
        exact (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)⟩
    infer_instance
  have hq_meas_μ : AEStronglyMeasurable q (cylMeasure (N : ℝ) P) := by
    dsimp only [cylMeasure]; rw [Measure.prod_restrict]
    exact (hq_cd1.continuousOn.mono (Set.prod_mono (subset_univ _) Subset.rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod hE_meas)
  have hq_sq_int : Integrable (fun p => q p ^ 2) (cylMeasure (N : ℝ) P) := by
    refine (integrable_const (Mq ^ 2)).mono' (hq_meas_μ.pow 2) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hMq p hp) 2
  have hSchur := OddSI.schur_L1_cyl hKenv_meas hKenv_nn hKenv_int hM_env_pos.le hKenv_le hNpos hE_meas
    hq_per hq_meas_μ hq_sq_int
  -- Step 5: Connect `cylProj T (lam * dxFn D)` to `Grem` via `Tcut_diff_and_lip_x` + `cylMode_dxFn_of_lipschitz` + `cyl_bessel_1D`!
  have h0T : 0 ∉ T := fun h0 => by
    have := hT 0 h0; unfold Terminal.inBandT at this; simp at this; linarith
  let fOut : ℝ × ℝ → ℝ := fun a => lam * dxT ϱ (some d) lam P Zs q a - lam * dxT ϱ (some d) lam P (fun _ => 0) q a
  have hD_per : PerX (N : ℝ) D := fun a => by
    dsimp only [D]
    rw [Tcut_perX ϱ d lam P (N : ℝ) hZs_per hq_per a, Tcut_perX ϱ d lam P (N : ℝ) (fun _ => rfl) hq_per a]
  have hg_cont_all : ∀ y : ℝ, Continuous (fun x => gSchur (x, y)) := fun y => by
    refine continuous_of_dominated (bound := fun z => Mq * Kenv z) (fun x => ?_) (fun x => ?_) (hKenv_int.const_mul Mq) ?_
    · have hq_ind_m : AEStronglyMeasurable (Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |q b|)) volume :=
        (aestronglyMeasurable_indicator_iff (MeasurableSet.univ.prod hE_meas)).2
          (hq_cd1.continuousOn.abs.aestronglyMeasurable (MeasurableSet.univ.prod hE_meas))
      exact hKenv_meas.aestronglyMeasurable.mul
        (hq_ind_m.comp_quasiMeasurePreserving (Measure.measurePreserving_sub_left volume (x, y)).quasiMeasurePreserving)
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKenv_nn z)]
        by_cases hm : (x, y) - z ∈ (univ : Set ℝ) ×ˢ P.E
        · rw [Set.indicator_of_mem hm, abs_abs]; calc _ ≤ Kenv z * Mq := mul_le_mul_of_nonneg_left (hMq _ hm.2) (hKenv_nn z)
            _ = Mq * Kenv z := mul_comm _ _
        · rw [Set.indicator_of_notMem hm, abs_zero, mul_zero]; exact mul_nonneg hMq_nn (hKenv_nn z)
    · exact Eventually.of_forall fun z => by
        by_cases hyz : y - z.2 ∈ P.E
        · have hrew : (fun x : ℝ => Kenv z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |q b|) ((x, y) - z)) =
              fun x => Kenv z * |q (x - z.1, y - z.2)| := funext fun x => by
            rw [Set.indicator_of_mem (show (x, y) - z ∈ (univ : Set ℝ) ×ˢ P.E from ⟨trivial, hyz⟩)]; rfl
          rw [hrew]
          exact continuous_const.mul (continuousOn_univ.1
            (hq_cd1.continuousOn.abs.comp ((continuousOn_id.sub continuousOn_const).prodMk continuousOn_const)
              fun _ _ => ⟨trivial, hyz⟩))
        · have hrew : (fun x : ℝ => Kenv z * Set.indicator ((univ : Set ℝ) ×ˢ P.E) (fun b => |q b|) ((x, y) - z)) =
              fun _ => (0 : ℝ) := funext fun x => by
            rw [Set.indicator_of_notMem (fun (h : (x, y) - z ∈ (univ : Set ℝ) ×ˢ P.E) => hyz h.2), mul_zero]
          rw [hrew]; exact continuous_const
  -- Pointwise-in-`y` `L²([0, 2πN])` bound: `∫_0^{2πN} (cylProj T fOut (x, y))² dx ≤ ((5/2) * C_rem * (δ₁²+δ₂))² * ∫_0^{2πN} gSchur(x, y)² dx`!
  have hslice_L2 : ∀ y ∈ P.E,
      (∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), (cylProj N (T : Set ℕ) fOut (x, y)) ^ 2) ≤
        ((5 / 2) * C_rem * (δ₁ ^ 2 + δ₂)) ^ 2 *
          ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), gSchur (x, y) ^ 2 := by
    intro y hy
    obtain ⟨hZs_diff, M1, hM1_nn, hZs_lip⟩ := hLip hNpos hd ⟨hlam_lo, hlam_hi⟩ hZs_per
      (add_nonneg hδ₁0 hδ₂0) hδ_sum_lip hZs_cm hq_per hq_cd1 y hy
    have h0_cm2 : CmLe P 2 (fun _ => (0 : ℝ)) 0 := ⟨contDiffOn_const, fun i _ p _ => by
      cases i with
      | zero => simp
      | succ k => simp⟩
    obtain ⟨h0_diff, M2, hM2_nn, h0_lip⟩ := hLip hNpos hd ⟨hlam_lo, hlam_hi⟩ (fun _ => rfl)
      le_rfl hε_lip_pos.le h0_cm2 hq_per hq_cd1 y hy
    have hD_diff : Differentiable ℝ (fun x => D (x, y)) := hZs_diff.sub h0_diff
    have hD_lip : ∀ x₁ x₂ : ℝ, |D (x₁, y) - D (x₂, y)| ≤ (M1 + M2) * |x₁ - x₂| := fun x₁ x₂ => by
      dsimp only [D]
      have hrew : Tcut ϱ d lam P Zs q (x₁, y) - Tcut ϱ d lam P (fun _ => 0) q (x₁, y) -
          (Tcut ϱ d lam P Zs q (x₂, y) - Tcut ϱ d lam P (fun _ => 0) q (x₂, y)) =
          (Tcut ϱ d lam P Zs q (x₁, y) - Tcut ϱ d lam P Zs q (x₂, y)) -
          (Tcut ϱ d lam P (fun _ => 0) q (x₁, y) - Tcut ϱ d lam P (fun _ => 0) q (x₂, y)) := by ring
      rw [hrew]
      calc _ ≤ |Tcut ϱ d lam P Zs q (x₁, y) - Tcut ϱ d lam P Zs q (x₂, y)| +
              |Tcut ϱ d lam P (fun _ => 0) q (x₁, y) - Tcut ϱ d lam P (fun _ => 0) q (x₂, y)| := abs_sub _ _
        _ ≤ M1 * |x₁ - x₂| + M2 * |x₁ - x₂| := add_le_add (hZs_lip x₁ x₂) (h0_lip x₁ x₂)
        _ = (M1 + M2) * |x₁ - x₂| := by ring
    have hfOut_eq : ∀ x : ℝ, fOut (x, y) = lam * dxFn D (x, y) := fun x => by
      dsimp only [fOut, dxT, dxFn, D]
      have hd : deriv (fun t => Tcut ϱ d lam P Zs q (t, y) - Tcut ϱ d lam P (fun _ => 0) q (t, y)) x =
          deriv (fun t => Tcut ϱ d lam P Zs q (t, y)) x - deriv (fun t => Tcut ϱ d lam P (fun _ => 0) q (t, y)) x :=
        ((hZs_diff x).hasDerivAt.sub (h0_diff x).hasDerivAt).deriv
      rw [hd]; ring
    have hmode_fOut : ∀ m ∈ T,
        cylModeC N fOut m y = lam * ((m : ℝ) / (N : ℝ)) * cylModeS N Grem m y ∧
        cylModeS N fOut m y = -(lam * ((m : ℝ) / (N : ℝ))) * cylModeC N Grem m y := fun m hm => by
      have hibp := cylMode_dxFn_of_lipschitz hN m D y (M1 + M2) (add_nonneg hM1_nn hM2_nn)
        (fun x => hD_per (x, y)) hD_diff hD_lip
      have hG1_cont : Continuous (fun x => G1 (x, y)) := (hG1_props y hy).1
      have hGrem_cont : Continuous (fun x => Grem (x, y)) := hD_diff.continuous.sub hG1_cont
      have hDc : cylModeC N D m y = cylModeC N Grem m y := by
        have h1 : cylModeC N D m y = cylModeC N G1 m y + cylModeC N Grem m y := by
          dsimp only [cylModeC]
          have hpt : ∀ x, D (x, y) * cos ((m : ℝ) * x / (N : ℝ)) =
              G1 (x, y) * cos ((m : ℝ) * x / (N : ℝ)) + Grem (x, y) * cos ((m : ℝ) * x / (N : ℝ)) :=
            fun x => by dsimp only [Grem]; ring
          simp_rw [hpt]
          have hi1 : IntervalIntegrable (fun t => G1 (t, y) * cos ((m : ℝ) * t / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun t => G1 (t, y) * cos ((m : ℝ) * t / (N : ℝ))) from hG1_cont.mul (by fun_prop)).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun t => Grem (t, y) * cos ((m : ℝ) * t / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun t => Grem (t, y) * cos ((m : ℝ) * t / (N : ℝ))) from hGrem_cont.mul (by fun_prop)).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2]; ring
        rw [h1, ((hG1_props y hy).2 m hm).1, zero_add]
      have hDs : cylModeS N D m y = cylModeS N Grem m y := by
        have h1 : cylModeS N D m y = cylModeS N G1 m y + cylModeS N Grem m y := by
          dsimp only [cylModeS]
          have hpt : ∀ x, D (x, y) * sin ((m : ℝ) * x / (N : ℝ)) =
              G1 (x, y) * sin ((m : ℝ) * x / (N : ℝ)) + Grem (x, y) * sin ((m : ℝ) * x / (N : ℝ)) :=
            fun x => by dsimp only [Grem]; ring
          simp_rw [hpt]
          have hi1 : IntervalIntegrable (fun t => G1 (t, y) * sin ((m : ℝ) * t / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun t => G1 (t, y) * sin ((m : ℝ) * t / (N : ℝ))) from hG1_cont.mul (by fun_prop)).intervalIntegrable _ _
          have hi2 : IntervalIntegrable (fun t => Grem (t, y) * sin ((m : ℝ) * t / (N : ℝ))) volume 0 (2 * π * (N : ℝ)) :=
            (show Continuous (fun t => Grem (t, y) * sin ((m : ℝ) * t / (N : ℝ))) from hGrem_cont.mul (by fun_prop)).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hi1 hi2]; ring
        rw [h1, ((hG1_props y hy).2 m hm).2, zero_add]
      constructor
      · dsimp only [cylModeC]
        simp_rw [hfOut_eq]
        rw [show (fun x => lam * dxFn D (x, y) * cos ((m : ℝ) * x / (N : ℝ))) =
            fun x => lam * (dxFn D (x, y) * cos ((m : ℝ) * x / (N : ℝ))) from funext fun _ => mul_assoc _ _ _,
          intervalIntegral.integral_const_mul]
        have hc : cylModeC N (dxFn D) m y = (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
            dxFn D (x, y) * cos ((m : ℝ) * x / (N : ℝ)) := rfl
        rw [mul_left_comm, ← hc, hibp.1, hDs]; ring
      · dsimp only [cylModeS]
        simp_rw [hfOut_eq]
        rw [show (fun x => lam * dxFn D (x, y) * sin ((m : ℝ) * x / (N : ℝ))) =
            fun x => lam * (dxFn D (x, y) * sin ((m : ℝ) * x / (N : ℝ))) from funext fun _ => mul_assoc _ _ _,
          intervalIntegral.integral_const_mul]
        have hs : cylModeS N (dxFn D) m y = (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)),
            dxFn D (x, y) * sin ((m : ℝ) * x / (N : ℝ)) := rfl
        rw [mul_left_comm, ← hs, hibp.2, hDc]; ring
    have hproj_eq : (fun x => (cylProj N (T : Set ℕ) fOut (x, y)) ^ 2) =
        fun x => (∑ n ∈ T, (cylModeC N fOut n y * cos ((n : ℝ) * x / (N : ℝ)) +
          cylModeS N fOut n y * sin ((n : ℝ) * x / (N : ℝ)))) ^ 2 :=
      funext fun x => by rw [cylProj_finset_eq T h0T]
    rw [hproj_eq, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * (N : ℝ)),
      cyl_parseval_finset_1D hN T h0T]
    have hsum_le : (π * (N : ℝ)) * ∑ n ∈ T, (cylModeC N fOut n y ^ 2 + cylModeS N fOut n y ^ 2) ≤
        (5 / 2 : ℝ) ^ 2 * ((π * (N : ℝ)) * ∑ n ∈ T, (cylModeC N Grem n y ^ 2 + cylModeS N Grem n y ^ 2)) := by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ π * (N : ℝ))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      rw [(hmode_fOut n hn).1, (hmode_fOut n hn).2]
      have hn_le : (n : ℝ) / (N : ℝ) ≤ 5 / 4 := by
        have h1 := (abs_le.1 (hT n hn)).2
        rw [abs_of_nonneg (by positivity)] at h1; linarith
      have hlam_n : (lam * ((n : ℝ) / (N : ℝ))) ^ 2 ≤ (5 / 2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      calc (lam * ((n : ℝ) / (N : ℝ)) * cylModeS N Grem n y) ^ 2 + (-(lam * ((n : ℝ) / (N : ℝ))) * cylModeC N Grem n y) ^ 2
          = (lam * ((n : ℝ) / (N : ℝ))) ^ 2 * (cylModeC N Grem n y ^ 2 + cylModeS N Grem n y ^ 2) := by ring
        _ ≤ (5 / 2 : ℝ) ^ 2 * (cylModeC N Grem n y ^ 2 + cylModeS N Grem n y ^ 2) :=
            mul_le_mul_of_nonneg_right hlam_n (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hGrem_cont : Continuous (fun x => Grem (x, y)) := hD_diff.continuous.sub (hG1_props y hy).1
    have hbess := cyl_bessel_1D hN T h0T Grem y
      (hGrem_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hGrem_cont.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * (N : ℝ))] at hbess
    have hGrem_le_g : ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), Grem (x, y) ^ 2 ≤
        (C_rem * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), gSchur (x, y) ^ 2 := by
      have hg_cont : Continuous (fun x => gSchur (x, y)) := hg_cont_all y
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by positivity) ((hGrem_cont.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul (hg_cont.pow 2)).intervalIntegrable _ _) fun x _ => ?_
      rw [← sq_abs (Grem (x, y)), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGrem_le_schur (x, y) hy) 2
    calc (π * (N : ℝ)) * ∑ n ∈ T, (cylModeC N fOut n y ^ 2 + cylModeS N fOut n y ^ 2)
        ≤ (5 / 2 : ℝ) ^ 2 * ((π * (N : ℝ)) * ∑ n ∈ T, (cylModeC N Grem n y ^ 2 + cylModeS N Grem n y ^ 2)) := hsum_le
      _ ≤ (5 / 2 : ℝ) ^ 2 * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), Grem (x, y) ^ 2 :=
          mul_le_mul_of_nonneg_left hbess (by positivity)
      _ ≤ (5 / 2 : ℝ) ^ 2 * ((C_rem * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), gSchur (x, y) ^ 2) :=
          mul_le_mul_of_nonneg_left hGrem_le_g (by positivity)
      _ = ((5 / 2) * C_rem * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ x in (0 : ℝ)..(2 * π * (N : ℝ)), gSchur (x, y) ^ 2 := by ring
  -- Step 6: Integrate over `y ∈ P.E` (using `hSchur`) to conclude `Integrable` and the `L²` bound!
  -- First show `cylProj N T fOut` is `AEStronglyMeasurable` and its square is dominated in `L¹` via `hslice_L2` + Tonelli!
  have hproj_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => cylProj N (T : Set ℕ) fOut p) (cylMeasure (N : ℝ) P) :=
    projT_cut_proj_meas ϱ hP hN h0T (cmLe_of_le (by norm_num) hZs_cm) hq_cd1 hD_per fun y hy => by
      obtain ⟨hZs_diff, M1, hM1_nn, hZs_lip⟩ := hLip hNpos hd ⟨hlam_lo, hlam_hi⟩ hZs_per
        (add_nonneg hδ₁0 hδ₂0) hδ_sum_lip hZs_cm hq_per hq_cd1 y hy
      have h0_cm2 : CmLe P 2 (fun _ => (0 : ℝ)) 0 := ⟨contDiffOn_const, fun i _ p _ => by
        cases i with | zero => simp | succ k => simp⟩
      obtain ⟨h0_diff, M2, hM2_nn, h0_lip⟩ := hLip hNpos hd ⟨hlam_lo, hlam_hi⟩ (fun _ => rfl)
        le_rfl hε_lip_pos.le h0_cm2 hq_per hq_cd1 y hy
      refine ⟨hZs_diff, h0_diff, M1 + M2, add_nonneg hM1_nn hM2_nn, fun x₁ x₂ => ?_⟩
      have hrew : (Tcut ϱ d lam P Zs q (x₁, y) - Tcut ϱ d lam P (fun _ => 0) q (x₁, y)) -
          (Tcut ϱ d lam P Zs q (x₂, y) - Tcut ϱ d lam P (fun _ => 0) q (x₂, y)) =
          (Tcut ϱ d lam P Zs q (x₁, y) - Tcut ϱ d lam P Zs q (x₂, y)) -
          (Tcut ϱ d lam P (fun _ => 0) q (x₁, y) - Tcut ϱ d lam P (fun _ => 0) q (x₂, y)) := by ring
      rw [hrew]
      calc _ ≤ |Tcut ϱ d lam P Zs q (x₁, y) - Tcut ϱ d lam P Zs q (x₂, y)| +
              |Tcut ϱ d lam P (fun _ => 0) q (x₁, y) - Tcut ϱ d lam P (fun _ => 0) q (x₂, y)| := abs_sub _ _
        _ ≤ M1 * |x₁ - x₂| + M2 * |x₁ - x₂| := add_le_add (hZs_lip x₁ x₂) (h0_lip x₁ x₂)
        _ = (M1 + M2) * |x₁ - x₂| := by ring
  obtain ⟨hint_out, hboch⟩ := projT_cut_tonelli hP hN h0T hproj_meas hg_cont_all hSchur.2.1 hslice_L2
  refine ⟨hint_out, ?_⟩
  calc ∫ p, (cylProj N (T : Set ℕ) fOut p) ^ 2 ∂(cylMeasure (N : ℝ) P)
      ≤ ((5 / 2) * C_rem * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ p, gSchur p ^ 2 ∂(cylMeasure (N : ℝ) P) := hboch
    _ ≤ ((5 / 2) * C_rem * (δ₁ ^ 2 + δ₂)) ^ 2 * (M_env ^ 2 * ∫ p, q p ^ 2 ∂(cylMeasure (N : ℝ) P)) :=
        mul_le_mul_of_nonneg_left hSchur.2.2 (sq_nonneg _)
    _ = (C * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ p, q p ^ 2 ∂(cylMeasure (N : ℝ) P) := by dsimp only [C]; ring

/-- **Full (`k = some d` AND `k = none`) 100% unconditional `L²` band-`𝒯` shift bound**!
Obtains `k = none` from `projT_dxT_diff_projT_L2_cut` via 1D DCT on `[0, 2πN]` + Fatou's lemma
on `cylMeasure N P`, with ZERO `sorry`s and ZERO `maxHeartbeats` overrides! -/
theorem projT_dxT_diff_projT_L2 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) :
    ∃ C ε d₀ : ℝ, 0 < C ∧ 0 < ε ∧ max (4 * (P.hi + 1)) 12 ≤ d₀ ∧
      ∀ {N : ℕ} {lam μ : ℝ} {k : Option ℝ} {T : Finset ℕ},
        1 ≤ N → (1 / 2 ≤ lam ∧ lam ≤ 2) → 0 < μ → μ < 1 / 4 → KindOK d₀ k →
        (∀ n ∈ T, Terminal.inBandT μ ((n : ℝ) / (N : ℝ))) →
        ∀ {g₁ h₁ : ℝ → ℝ} {Z₂ : ℝ × ℝ → ℝ} {δ₁ δ₂ : ℝ} {c s : ℕ → ℝ → ℝ},
          let Z₁ : ℝ × ℝ → ℝ := fun p => g₁ p.2 * cos p.1 + h₁ p.2 * sin p.1
          let Zs : ℝ × ℝ → ℝ := fun p => Z₁ p + Z₂ p
          let q : ℝ × ℝ → ℝ := fun p =>
            ∑ n ∈ T, (c n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) + s n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))
          0 ≤ δ₁ → 0 ≤ δ₂ → δ₁ + δ₂ ≤ ε →
          CmLe P 2 Z₁ δ₁ → PerX (N : ℝ) Z₂ → CmLe P 2 Z₂ δ₂ →
          (∀ n ∈ T, ContDiffOn ℝ (1 : ℕ) (c n) P.E ∧ ContDiffOn ℝ (1 : ℕ) (s n) P.E) →
          Integrable (fun p => (cylProj N (T : Set ℕ) (fun a =>
              lam * dxT ϱ k lam P Zs q a - lam * dxT ϱ k lam P (fun _ => 0) q a) p) ^ 2)
            (cylMeasure (N : ℝ) P) ∧
          ∫ p, (cylProj N (T : Set ℕ) (fun a =>
              lam * dxT ϱ k lam P Zs q a - lam * dxT ϱ k lam P (fun _ => 0) q a) p) ^ 2
              ∂(cylMeasure (N : ℝ) P) ≤
            (C * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ p, q p ^ 2 ∂(cylMeasure (N : ℝ) P) := by
  obtain ⟨C, ε_cut, d₀, hC_pos, hε_cut_pos, hd₀_ge, hCut⟩ := projT_dxT_diff_projT_L2_cut ϱ hP
  obtain ⟨ε_td, hε_td_pos, hTend1⟩ := dxT_tendsto_scale1 ϱ hP
  obtain ⟨ε_lip, hε_lip_pos, hLip⟩ := Tcut_diff_and_lip_x ϱ hP
  obtain ⟨C_sc, hC_sc_pos, hSc⟩ := cmLe_scaleX hP 2
  let K_sc : ℝ := C_sc * (2 : ℝ) ^ 2
  have hK_sc_pos : 0 < K_sc := by dsimp only [K_sc]; positivity
  let ε : ℝ := min (min ε_cut ε_lip) (ε_td / K_sc)
  have hε_pos : 0 < ε := lt_min (lt_min hε_cut_pos hε_lip_pos) (div_pos hε_td_pos hK_sc_pos)
  refine ⟨C, ε, d₀, hC_pos, hε_pos, hd₀_ge, ?_⟩
  intro N lam μ k T hN ⟨hlam_lo, hlam_hi⟩ hμ0 hμ_lt hk hT g₁ h₁ Z₂ δ₁ δ₂ c s Z₁ Zs q
    hδ₁0 hδ₂0 hδε hZ₁_cm hZ₂_per hZ₂_cm hcs_cd
  have hε_cut : δ₁ + δ₂ ≤ ε_cut := hδε.trans ((min_le_left _ _).trans (min_le_left _ _))
  cases k with
  | some d => exact hCut hN hk ⟨hlam_lo, hlam_hi⟩ hμ0 hμ_lt hT hδ₁0 hδ₂0 hε_cut hZ₁_cm hZ₂_per hZ₂_cm hcs_cd
  | none =>
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    have hlam_pos : 0 < lam := by linarith
    have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
    have hE_meas : MeasurableSet P.E := by rw [hE]; exact measurableSet_Icc.union measurableSet_Icc
    have h0T : 0 ∉ T := fun h0 => by
      have := hT 0 h0; unfold Terminal.inBandT at this; simp at this; linarith
    have hZs_per : PerX (N : ℝ) Zs := fun p => by
      dsimp only [Zs, Z₁]
      rw [hZ₂_per p, show p.1 + 2 * π * (N : ℝ) = p.1 + (N : ℝ) * (2 * π) by ring,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    have hZs_cm : CmLe P 2 Zs (δ₁ + δ₂) := cmLe_add hP hZ₁_cm hZ₂_cm
    have hq_per : PerX (N : ℝ) q := fun p => by
      dsimp only [q]
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg : (n : ℝ) * (p.1 + 2 * π * (N : ℝ)) / (N : ℝ) = (n : ℝ) * p.1 / (N : ℝ) + (n : ℝ) * (2 * π) := by
        field_simp [hNpos.ne']
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    have hq_cd1 : ContDiffOn ℝ (1 : ℕ) q (univ ×ˢ P.E) := by
      refine ContDiffOn.sum fun n hn => ?_
      have hcn : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => c n p.2) (univ ×ˢ P.E) :=
        (hcs_cd n hn).1.comp contDiff_snd.contDiffOn fun p hp => hp.2
      have hsn : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => s n p.2) (univ ×ˢ P.E) :=
        (hcs_cd n hn).2.comp contDiff_snd.contDiffOn fun p hp => hp.2
      have hcos : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => cos ((n : ℝ) * p.1 / (N : ℝ))) (univ ×ˢ P.E) :=
        (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_fst).div_const (N : ℝ))).of_le (WithTop.coe_le_coe.2 le_top) |>.contDiffOn
      have hsin : ContDiffOn ℝ (1 : ℕ) (fun p : ℝ × ℝ => sin ((n : ℝ) * p.1 / (N : ℝ))) (univ ×ˢ P.E) :=
        (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_fst).div_const (N : ℝ))).of_le (WithTop.coe_le_coe.2 le_top) |>.contDiffOn
      exact (hcn.mul hcos).add (hsn.mul hsin)
    let fn : ℕ → ℝ × ℝ → ℝ := fun j a =>
      lam * dxT ϱ (some (d₀ + (j : ℝ))) lam P Zs q a - lam * dxT ϱ (some (d₀ + (j : ℝ))) lam P (fun _ => 0) q a
    let fInf : ℝ × ℝ → ℝ := fun a =>
      lam * dxT ϱ none lam P Zs q a - lam * dxT ϱ none lam P (fun _ => 0) q a
    have hCut_j : ∀ j : ℕ, Integrable (fun p => (cylProj N (T : Set ℕ) (fn j) p) ^ 2) (cylMeasure (N : ℝ) P) ∧
        ∫ p, (cylProj N (T : Set ℕ) (fn j) p) ^ 2 ∂(cylMeasure (N : ℝ) P) ≤
          (C * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ p, q p ^ 2 ∂(cylMeasure (N : ℝ) P) := fun j =>
      hCut hN (by linarith [Nat.cast_nonneg (α := ℝ) j]) ⟨hlam_lo, hlam_hi⟩ hμ0 hμ_lt hT
        hδ₁0 hδ₂0 hε_cut hZ₁_cm hZ₂_per hZ₂_cm hcs_cd
    -- Pointwise convergence `cylProj N T (fn j) p → cylProj N T fInf p` for every `p` with `p.2 ∈ P.E`!
    have hres_tend : ∀ (Zf : ℝ × ℝ → ℝ) (δf : ℝ), 0 ≤ δf → δf ≤ ε → PerX (N : ℝ) Zf → CmLe P 2 Zf δf →
        (∀ a : ℝ × ℝ, a.2 ∈ P.E →
          Tendsto (fun j : ℕ => lam * dxT ϱ (some (d₀ + (j : ℝ))) lam P Zf q a) atTop
            (𝓝 (lam * dxT ϱ none lam P Zf q a))) ∧
        (∀ y ∈ P.E, ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : ℕ) (x : ℝ), |lam * dxT ϱ (some (d₀ + (j : ℝ))) lam P Zf q (x, y)| ≤ M) := by
      intro Zf δf hδf0 hδf_le hZf_per hZf_cm
      let Zfs : ℝ × ℝ → ℝ := fun w => Zf (lam * w.1, w.2)
      let qs : ℝ × ℝ → ℝ := fun w => q (lam * w.1, w.2)
      have hZfs_per : PerX ((N : ℝ) / lam) Zfs := fun w => by
        dsimp only [Zfs]; rw [show lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) by field_simp]
        exact hZf_per (lam * w.1, w.2)
      have hqs_per : PerX ((N : ℝ) / lam) qs := fun w => by
        dsimp only [qs]; rw [show lam * (w.1 + 2 * π * ((N : ℝ) / lam)) = lam * w.1 + 2 * π * (N : ℝ) by field_simp]
        exact hq_per (lam * w.1, w.2)
      have hZfs_cm : CmLe P 2 Zfs (K_sc * δf) :=
        cmLe_mono (hSc hlam_pos hδf0 hZf_cm) (by
          have hpow : (max 1 lam) ^ 2 ≤ (2 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) (max_le (by norm_num) hlam_hi) 2
          dsimp only [K_sc]; gcongr)
      have hqs_cd1 : ContDiffOn ℝ (1 : ℕ) qs (univ ×ˢ P.E) :=
        hq_cd1.comp ((lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.contDiffOn
          fun w hw => ⟨trivial, hw.2⟩
      have hKδ_le : K_sc * δf ≤ ε_td := by
        have h1 : δf ≤ ε_td / K_sc := hδf_le.trans (min_le_right _ _)
        linarith [(le_div_iff₀' hK_sc_pos).1 h1]
      obtain ⟨htend1, Cc, hCc_nn, hcauchy1⟩ := hTend1 (div_pos hNpos hlam_pos) hZfs_per
        (mul_nonneg hK_sc_pos.le hδf0) hKδ_le hZfs_cm hqs_per hqs_cd1
      have hdj : Tendsto (fun j : ℕ => d₀ + (j : ℝ)) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
      have htend_lam : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
          Tendsto (fun d' : ℝ => deriv (fun x => Tcut ϱ d' lam P Zf q (x, a.2)) a.1) atTop
            (𝓝 (lam⁻¹ * dxT ϱ none 1 P Zfs qs (a.1 / lam, a.2))) := fun a ha => by
        refine ((htend1 (a.1 / lam, a.2) ha).const_mul lam⁻¹).congr fun d' => ?_
        have hsc := dxT_scaleX_cut ϱ d' hlam_pos P Zf q a
        change lam⁻¹ * dxT ϱ (some d') 1 P Zfs qs (a.1 / lam, a.2) = dxT ϱ (some d') lam P Zf q a
        rw [← hsc, inv_mul_cancel_left₀ hlam_pos.ne']
      constructor
      · intro a ha
        have hnone : dxT ϱ none lam P Zf q a = lam⁻¹ * dxT ϱ none 1 P Zfs qs (a.1 / lam, a.2) :=
          Filter.Tendsto.limUnder_eq (htend_lam a ha)
        rw [hnone, mul_inv_cancel_left₀ hlam_pos.ne']
        refine ((htend1 (a.1 / lam, a.2) ha).comp hdj).congr fun j => ?_
        exact (dxT_scaleX_cut ϱ (d₀ + (j : ℝ)) hlam_pos P Zf q a).symm
      · intro y hy
        obtain ⟨hdiff0, M0, hM0_nn, hlip0⟩ := hLip hNpos hd₀_ge ⟨hlam_lo, hlam_hi⟩ hZf_per hδf0
          (hδf_le.trans ((min_le_left _ _).trans (min_le_right _ _))) hZf_cm hq_per hq_cd1 y hy
        have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hd₀_ge)
        refine ⟨lam * M0 + Cc / d₀, by positivity, fun j x => ?_⟩
        have hder0 : |dxT ϱ (some d₀) lam P Zf q (x, y)| ≤ M0 := by
          have ht : Tendsto (fun t => |Tcut ϱ d₀ lam P Zf q (t, y) - Tcut ϱ d₀ lam P Zf q (x, y)| / |t - x|)
              (𝓝[≠] x) (𝓝 |dxT ϱ (some d₀) lam P Zf q (x, y)|) := by
            refine ((hasDerivAt_iff_tendsto_slope.1 (hdiff0 x).hasDerivAt).norm).congr fun t => ?_
            rw [slope_def_field, Real.norm_eq_abs, abs_div]
          refine le_of_tendsto ht ?_
          filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ x)
          rw [div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 ht))]; exact hlip0 t x
        have hcau : |lam * dxT ϱ (some (d₀ + (j : ℝ))) lam P Zf q (x, y) - lam * dxT ϱ (some d₀) lam P Zf q (x, y)| ≤ Cc / d₀ := by
          rw [dxT_scaleX_cut ϱ (d₀ + (j : ℝ)) hlam_pos P Zf q (x, y), dxT_scaleX_cut ϱ d₀ hlam_pos P Zf q (x, y), abs_sub_comm]
          exact hcauchy1 d₀ (d₀ + (j : ℝ)) hd₀_ge (by linarith [Nat.cast_nonneg (α := ℝ) j]) (x / lam, y) hy
        calc |lam * dxT ϱ (some (d₀ + (j : ℝ))) lam P Zf q (x, y)|
            ≤ |lam * dxT ϱ (some d₀) lam P Zf q (x, y)| +
              |lam * dxT ϱ (some (d₀ + (j : ℝ))) lam P Zf q (x, y) - lam * dxT ϱ (some d₀) lam P Zf q (x, y)| := by
              simpa [add_sub_cancel] using abs_add_le (lam * dxT ϱ (some d₀) lam P Zf q (x, y))
                (lam * dxT ϱ (some (d₀ + (j : ℝ))) lam P Zf q (x, y) - lam * dxT ϱ (some d₀) lam P Zf q (x, y))
          _ ≤ lam * M0 + Cc / d₀ := add_le_add (by rw [abs_mul, abs_of_pos hlam_pos]; exact mul_le_mul_of_nonneg_left hder0 hlam_pos.le) hcau
    have h0_cm2 : CmLe P 2 (fun _ => (0 : ℝ)) 0 := ⟨contDiffOn_const, fun i _ p _ => by
      cases i with
      | zero => simp
      | succ k => simp⟩
    obtain ⟨hZs_tend, hZs_unif⟩ := hres_tend Zs (δ₁ + δ₂) (add_nonneg hδ₁0 hδ₂0) hδε hZs_per hZs_cm
    obtain ⟨h0_tend, h0_unif⟩ := hres_tend (fun _ => 0) 0 le_rfl hε_pos.le (fun _ => rfl) h0_cm2
    have hproj_tend : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        Tendsto (fun j : ℕ => cylProj N (T : Set ℕ) (fn j) p) atTop (𝓝 (cylProj N (T : Set ℕ) fInf p)) := by
      intro p hp
      obtain ⟨M1, hM1_nn, hM1⟩ := hZs_unif p.2 hp
      obtain ⟨M2, hM2_nn, hM2⟩ := h0_unif p.2 hp
      have hfn_meas : ∀ j : ℕ, Measurable (fun x => fn j (x, p.2)) := fun j =>
        (measurable_const.mul (measurable_deriv fun x => Tcut ϱ (d₀ + (j : ℝ)) lam P Zs q (x, p.2))).sub
          (measurable_const.mul (measurable_deriv fun x => Tcut ϱ (d₀ + (j : ℝ)) lam P (fun _ => 0) q (x, p.2)))
      have hmode_tend : ∀ n ∈ T,
          Tendsto (fun j : ℕ => cylModeC N (fn j) n p.2) atTop (𝓝 (cylModeC N fInf n p.2)) ∧
          Tendsto (fun j : ℕ => cylModeS N (fn j) n p.2) atTop (𝓝 (cylModeS N fInf n p.2)) := fun n _ => by
        have hpos : (0 : ℝ) ≤ 2 * π * (N : ℝ) := by positivity
        have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * (N : ℝ)))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        constructor
        · dsimp only [cylModeC]
          simp_rw [intervalIntegral.integral_of_le hpos]
          refine (tendsto_integral_of_dominated_convergence (fun _ => M1 + M2)
            (fun j => ((hfn_meas j).mul (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _)).measurable).aestronglyMeasurable)
            (integrable_const _) (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)).const_mul _
          · rw [Real.norm_eq_abs]; dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]; rw [abs_mul]
            calc |fn j (x, p.2)| * |cos _| ≤ (M1 + M2) * 1 :=
                  mul_le_mul ((abs_sub _ _).trans (add_le_add (hM1 j x) (hM2 j x))) (abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ = M1 + M2 := mul_one _
          · exact ((hZs_tend (x, p.2) hp).sub (h0_tend (x, p.2) hp)).mul tendsto_const_nhds
        · dsimp only [cylModeS]
          simp_rw [intervalIntegral.integral_of_le hpos]
          refine (tendsto_integral_of_dominated_convergence (fun _ => M1 + M2)
            (fun j => ((hfn_meas j).mul (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)).measurable).aestronglyMeasurable)
            (integrable_const _) (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)).const_mul _
          · rw [Real.norm_eq_abs]; dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]; rw [abs_mul]
            calc |fn j (x, p.2)| * |sin _| ≤ (M1 + M2) * 1 :=
                  mul_le_mul ((abs_sub _ _).trans (add_le_add (hM1 j x) (hM2 j x))) (abs_sin_le_one _) (abs_nonneg _) (by positivity)
              _ = M1 + M2 := mul_one _
          · exact ((hZs_tend (x, p.2) hp).sub (h0_tend (x, p.2) hp)).mul tendsto_const_nhds
      simp_rw [cylProj_finset_eq T h0T]
      have hsum_t : ∀ S : Finset ℕ, (∀ n ∈ S,
          Tendsto (fun j : ℕ => cylModeC N (fn j) n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) +
            cylModeS N (fn j) n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ))) atTop
            (𝓝 (cylModeC N fInf n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) +
              cylModeS N fInf n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ))))) →
          Tendsto (fun j : ℕ => ∑ n ∈ S, (cylModeC N (fn j) n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) +
            cylModeS N (fn j) n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ)))) atTop
            (𝓝 (∑ n ∈ S, (cylModeC N fInf n p.2 * cos ((n : ℝ) * p.1 / (N : ℝ)) +
              cylModeS N fInf n p.2 * sin ((n : ℝ) * p.1 / (N : ℝ))))) := fun S => by
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hS; simp_rw [Finset.sum_insert ha]
          exact (hS a (Finset.mem_insert_self a s)).add (ih fun n hn => hS n (Finset.mem_insert_of_mem hn))
      exact hsum_t T fun n hn =>
        ((hmode_tend n hn).1.mul tendsto_const_nhds).add ((hmode_tend n hn).2.mul tendsto_const_nhds)
    -- Apply Fatou's lemma on `cylMeasure N P`!
    have hproj_ae_tend : ∀ᵐ p ∂(cylMeasure (N : ℝ) P),
        Tendsto (fun j : ℕ => cylProj N (T : Set ℕ) (fn j) p) atTop (𝓝 (cylProj N (T : Set ℕ) fInf p)) :=
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)).mono hproj_tend
    have hsq_meas : AEStronglyMeasurable (fun p => (cylProj N (T : Set ℕ) fInf p) ^ 2) (cylMeasure (N : ℝ) P) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hCut_j j).1.aestronglyMeasurable)
        (hproj_ae_tend.mono fun p hp => hp.pow 2)
    have hfatou : ∫⁻ p, ENNReal.ofReal ((cylProj N (T : Set ℕ) fInf p) ^ 2) ∂(cylMeasure (N : ℝ) P) ≤
        ENNReal.ofReal ((C * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ p, q p ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
      have hae_lim : ∀ᵐ p ∂(cylMeasure (N : ℝ) P),
          ENNReal.ofReal ((cylProj N (T : Set ℕ) fInf p) ^ 2) =
            liminf (fun j : ℕ => ENNReal.ofReal ((cylProj N (T : Set ℕ) (fn j) p) ^ 2)) atTop :=
        hproj_ae_tend.mono fun p hp => ((ENNReal.continuous_ofReal.tendsto _).comp (hp.pow 2)).liminf_eq.symm
      rw [lintegral_congr_ae hae_lim]
      calc ∫⁻ p, liminf (fun j => ENNReal.ofReal ((cylProj N (T : Set ℕ) (fn j) p) ^ 2)) atTop ∂(cylMeasure (N : ℝ) P)
          ≤ liminf (fun j => ∫⁻ p, ENNReal.ofReal ((cylProj N (T : Set ℕ) (fn j) p) ^ 2) ∂(cylMeasure (N : ℝ) P)) atTop :=
            lintegral_liminf_le' fun j => ENNReal.continuous_ofReal.measurable.comp_aemeasurable
              (hCut_j j).1.aestronglyMeasurable.aemeasurable
        _ ≤ ENNReal.ofReal ((C * (δ₁ ^ 2 + δ₂)) ^ 2 * ∫ p, q p ^ 2 ∂(cylMeasure (N : ℝ) P)) := by
            refine liminf_le_of_frequently_le' (Eventually.of_forall fun j => ?_).frequently
            rw [← ofReal_integral_eq_lintegral_ofReal (hCut_j j).1 (Eventually.of_forall fun _ => sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hCut_j j).2
    have hint_inf : Integrable (fun p => (cylProj N (T : Set ℕ) fInf p) ^ 2) (cylMeasure (N : ℝ) P) := by
      refine ⟨hsq_meas, ?_⟩
      rw [HasFiniteIntegral]
      have hrew : (fun p => ‖(cylProj N (T : Set ℕ) fInf p) ^ 2‖ₑ) =
          fun p => ENNReal.ofReal ((cylProj N (T : Set ℕ) fInf p) ^ 2) := funext fun p => by
        rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
      rw [hrew]; exact hfatou.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hint_inf, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hint_inf (Eventually.of_forall fun _ => sq_nonneg _)]
    exact hfatou

end SQG.TermClose

