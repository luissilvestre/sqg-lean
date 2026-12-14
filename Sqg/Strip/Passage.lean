/-
`sqg.tex`, Section 2.4 (`s:times`, lines 369–408) and Section 9 (`s:passage`, lines 1582–1885):
the change of time, the coefficients on `[s₀, 0]`, and the passage through the endpoint of
instability on `𝓘 = [s₀, s_e]`.

* `Coeffs`, `Coeffs.OK`: the functions `λ(s), η(s), B(s), B̂(s)` with the bounds (e:rates);
  `rates_of_old` produces them from the assumptions (e:old)–(e:nominal) (Section 2.4).
* the weights `ω` (e:earlyweight) and `Ω` (Section 10.2);
* the growing projection `𝒫` at the frozen parameters and the lift `𝒵` (e:lift), in real form;
* Proposition `p:earlylow`.

Real form of the projection. A real function on the cylinder of period `2πN` has the modes
`a_n(y) cos(nx/N) + b_n(y) sin(nx/N) = Re((a_n - i b_n) e^{ikx})`, `k = n/N`. For the weighted
variable `v = sg φ Z`, the coefficient of the growing vector `(q + i sg P) e^{ikx}` is
`c = α + iβ = (x₁ - i x₂)/2` with `x₁ = z⟨P, e⟩`, `x₂ = z⟨q, f⟩` and `sg φ (a - i b) = e + sg f`,
(e:xy). This gives the formulas `growRe`, `growIm` below.

STATEMENT CHANGES:
- `SQG.earlylow` (approved in swarm #297; mirrors `AGENTS.md` §5.1): added `0 ≤ A₁ → 0 ≤ A₂ →`
  immediately after `2 ≤ i → i ≤ m →` to close the `HmLeJ` squaring loophole (`HmLe ... A` uses
  `ENNReal.ofReal (A ^ 2)`, so negative `A₁ = -A₂ < 0` would make `A₁ + A₂ = 0` while allowing
  nonzero `(F, a)`). Every caller passes nonnegative norm bounds `A₁, A₂ ≥ 0`.
-/
import Sqg.Strip.Wave
import Sqg.Strip.Passage.LiftBootstrap
import Sqg.Strip.Passage.EarlyLowAssembly

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SQG

/-! ### Levels and weights -/

/-- The relations between the numbers of one level which are used in Sections 9–11:
`l = L^{4/5}` and `Q = exp((log L)²)`. -/
structure LevelOK (lv : Level) : Prop where
  l_eq : lv.l = lv.L ^ (4 / 5 : ℝ)
  Q_eq : lv.Q = exp (log lv.L ^ 2)

/-- REAL PROOF: the level of strip `j ≥ 2` satisfies these relations. -/
theorem levelOK_level (L1 : ℝ) (j : ℕ) (hL : 1 ≤ L1) (hj : 2 ≤ j) : LevelOK (level L1 j) := by
  refine ⟨?_, rfl⟩
  show Params.L L1 (j - 1) = Params.L L1 j ^ (4 / 5 : ℝ)
  rw [Params.L_pred L1 j hL hj, ← rpow_mul (Params.L_pos L1 (j - 1) hL).le]
  norm_num

namespace Level

variable (lv : Level)

/-- `s_e = -S`, (e:intervals). -/
def se (lamf : ℝ) : ℝ := -lv.S lamf

/-- The weight `ω(s) = exp(-min(αL, h(s_e - s)))` of (e:earlyweight). -/
def omega (lamf α s : ℝ) : ℝ := exp (-(min (α * lv.L) (lv.h lamf * (lv.se lamf - s))))

/-- The weight `Ω(s) = e^{h(s - s_e)}` of Section 10.2, for a general left endpoint `se`. -/
def Omega (lamf se s : ℝ) : ℝ := exp (lv.h lamf * (s - se))

/-- The weight `W_*` of Section 11.1: `ω` on `𝓘` and `Ω` on `𝓙`. -/
def Wstar (lamf α s : ℝ) : ℝ :=
  if s ≤ lv.se lamf then lv.omega lamf α s else lv.Omega lamf (lv.se lamf) s

/-- REAL PROOF: both weights take the value one at `s_e` (line 2123). -/
theorem omega_se (lamf α : ℝ) (hα : 0 ≤ α) (hL : 0 ≤ lv.L) : lv.omega lamf α (lv.se lamf) = 1 := by
  unfold omega
  rw [sub_self, mul_zero, min_eq_right (mul_nonneg hα hL), neg_zero, exp_zero]

theorem Omega_se (lamf se : ℝ) : lv.Omega lamf se se = 1 := by
  unfold Omega
  rw [sub_self, mul_zero, exp_zero]

/-- REAL PROOF: `ω` is nondecreasing when `h ≥ 0` (used at line 1851). -/
theorem omega_mono (lamf α : ℝ) (hh : 0 ≤ lv.h lamf) : Monotone (lv.omega lamf α) := by
  intro s₁ s₂ hs
  unfold omega
  apply exp_le_exp.mpr
  apply neg_le_neg
  apply min_le_min le_rfl
  exact mul_le_mul_of_nonneg_left (by linarith) hh

/-- REAL PROOF: `e^{-αL} ≤ ω ≤ 1` on `𝓘` (the weight is bounded above and below at fixed `L`). -/
theorem omega_bounds (lamf α s : ℝ) (hα : 0 ≤ α) (hL : 0 ≤ lv.L) (hh : 0 ≤ lv.h lamf)
    (hs : s ≤ lv.se lamf) :
    exp (-(α * lv.L)) ≤ lv.omega lamf α s ∧ lv.omega lamf α s ≤ 1 := by
  unfold omega
  constructor
  · apply exp_le_exp.mpr
    apply neg_le_neg
    exact min_le_left _ _
  · rw [← exp_zero]
    apply exp_le_exp.mpr
    rw [neg_nonpos]
    exact le_min (mul_nonneg hα hL) (mul_nonneg hh (by linarith))

end Level

/-! ### The coefficients on `[s₀, 0]`, Section 2.4 -/

/-- The coefficients of the graph equation in the time variable `s` on `[s₀, 0]`:
`λ` (e:phase), `η = -λ_s/λ`, `B = b₀/ν` and `B̂ = b_*/ν`. -/
structure Coeffs where
  s0 : ℝ
  lam : ℝ → ℝ
  eta : ℝ → ℝ
  B : ℝ → ℝ
  Bhat : ℝ → ℝ

/-- The bounds (e:rates) with constants `c, C`, and the values of `λ` at the two ends. The
estimate `-B_s ≍ ηB` is stated in integrated form because `b₀` is only Lipschitz. -/
structure Coeffs.OK (cf : Coeffs) (c C : ℝ) (lv : Level) (lamf : ℝ) : Prop where
  s0_lower : c * lv.Q * lv.l ^ 11 ≤ -cf.s0
  s0_upper : -cf.s0 ≤ C * lv.Q * lv.l ^ 11
  lam_s0 : cf.lam cf.s0 = lv.Q ^ 3000
  lam_0 : cf.lam 0 = lamf
  lam_deriv : ∀ s ∈ Icc cf.s0 0,
    HasDerivWithinAt cf.lam (-(cf.eta s * cf.lam s)) (Icc cf.s0 0) s
  eta_cont : ContinuousOn cf.eta (Icc cf.s0 0)
  eta_bd : ∀ s ∈ Icc cf.s0 0,
    c * √(cf.lam s) / (lv.Q * lv.l ^ 11) ≤ cf.eta s ∧
      cf.eta s ≤ C * √(cf.lam s) / (lv.Q * lv.l ^ 11)
  B_cont : ContinuousOn cf.B (Icc cf.s0 0)
  B_bd : ∀ s ∈ Icc cf.s0 0,
    c * √(cf.lam s) / lv.Q ≤ cf.B s ∧ cf.B s ≤ C * √(cf.lam s) / lv.Q
  B_decr : ∀ s₁ s₂, cf.s0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 0 →
    c * (∫ s in s₁..s₂, cf.eta s * cf.B s) ≤ cf.B s₁ - cf.B s₂ ∧
      cf.B s₁ - cf.B s₂ ≤ C * ∫ s in s₁..s₂, cf.eta s * cf.B s
  Bhat_cont : ContinuousOn cf.Bhat (Icc cf.s0 0)
  Bhat_close : ∀ s ∈ Icc cf.s0 0, |cf.Bhat s - cf.B s| ≤ exp (-(lv.l ^ (1 / 10 : ℝ)) / 2)

/-! ### Calculus and asymptotic helpers for Section 2.4 -/

private theorem log_rpow_le_mul {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    log x ≤ x ^ α / α := by
  have h1 : log (x ^ α) ≤ x ^ α := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)]
  rw [Real.log_rpow hx] at h1
  rwa [le_div_iff₀ hα, mul_comm]

/-- For `L ≥ exp(|C| + |log ε| + 1)`, `L^C ≤ ε * exp((log L)^2)`. -/
private theorem rpow_le_mul_exp_log_sq {L C ε : ℝ} (hε : 0 < ε)
    (hL : exp (|C| + |log ε| + 1) ≤ L) :
    L ^ C ≤ ε * exp (log L ^ 2) := by
  have h1 : 1 ≤ L := le_trans (one_le_exp (by positivity)) hL
  have hLpos : 0 < L := by linarith
  have ht : |C| + |log ε| + 1 ≤ log L := by
    calc |C| + |log ε| + 1 = log (exp (|C| + |log ε| + 1)) := (log_exp _).symm
      _ ≤ log L := log_le_log (exp_pos _) hL
  set t := log L
  have ht0 : 0 ≤ t := by linarith [abs_nonneg C, abs_nonneg (log ε)]
  have hkey : t * C ≤ log ε + t ^ 2 := by
    have hCle := le_abs_self C
    have hεle := neg_abs_le (log ε)
    nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht), mul_nonneg ht0 (sub_nonneg.2 hCle),
      mul_nonneg (by linarith [abs_nonneg C, abs_nonneg (log ε)] : (0 : ℝ) ≤ t - 1)
        (abs_nonneg (log ε))]
  calc L ^ C = exp (t * C) := rpow_def_of_pos hLpos C
    _ ≤ exp (log ε + t ^ 2) := exp_le_exp.mpr hkey
    _ = ε * exp (t ^ 2) := by rw [exp_add, exp_log hε]

/-- For `L` sufficiently large, `A * (log L)^2 + B ≤ δ * L^α`. -/
private theorem log_sq_add_le_rpow (A B δ α : ℝ) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, A * log L ^ 2 + B ≤ δ * L ^ α := by
  set β := α / 4 with hβ_def
  have hβ : 0 < β := by positivity
  set M := max 1 (max ((2 * (|A| + 1) / (δ * β ^ 2)) ^ (2 / α)) ((2 * (|B| + 1) / δ) ^ (1 / α)))
  refine ⟨M, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hlog0 : 0 ≤ log L := log_nonneg hL1
  have hlog : log L ≤ L ^ β / β := log_rpow_le_mul hLpos hβ
  have hlog_sq : log L ^ 2 ≤ L ^ (α / 2) / β ^ 2 := by
    calc log L ^ 2 ≤ (L ^ β / β) ^ 2 := pow_le_pow_left₀ hlog0 hlog 2
      _ = (L ^ β) ^ 2 / β ^ 2 := div_pow _ _ _
      _ = L ^ (α / 2) / β ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, hβ_def]
          congr 2; norm_num; ring
  have hM1 : (2 * (|A| + 1) / (δ * β ^ 2)) ^ (2 / α) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hM2 : (2 * (|B| + 1) / δ) ^ (1 / α) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hA1 : 2 * (|A| + 1) / (δ * β ^ 2) ≤ L ^ (α / 2) := by
    have hpos : 0 ≤ 2 * (|A| + 1) / (δ * β ^ 2) := by positivity
    have := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) hM1 (by positivity : (0 : ℝ) ≤ α / 2)
    rwa [← Real.rpow_mul hpos, show (2 / α) * (α / 2) = 1 by field_simp, Real.rpow_one] at this
  have hB1 : 2 * (|B| + 1) / δ ≤ L ^ α := by
    have hpos : 0 ≤ 2 * (|B| + 1) / δ := by positivity
    have := Real.rpow_le_rpow (Real.rpow_nonneg hpos _) hM2 hα.le
    rwa [← Real.rpow_mul hpos, show (1 / α) * α = 1 by field_simp, Real.rpow_one] at this
  have hA_term : A * log L ^ 2 ≤ (δ / 2) * L ^ α := by
    have hLhalf : L ^ (α / 2) * L ^ (α / 2) = L ^ α := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have h1 : |A| / β ^ 2 ≤ (δ / 2) * L ^ (α / 2) := by
      rw [div_le_iff₀ (by positivity)] at hA1
      have h2 : |A| ≤ (δ / 2) * β ^ 2 * L ^ (α / 2) := by nlinarith [abs_nonneg A, sq_nonneg β]
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc A * log L ^ 2 ≤ |A| * log L ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (sq_nonneg _)
      _ ≤ |A| * (L ^ (α / 2) / β ^ 2) := mul_le_mul_of_nonneg_left hlog_sq (abs_nonneg A)
      _ = (|A| / β ^ 2) * L ^ (α / 2) := by ring
      _ ≤ ((δ / 2) * L ^ (α / 2)) * L ^ (α / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos hLpos _).le
      _ = (δ / 2) * L ^ α := by rw [mul_assoc, hLhalf]
  have hB_term : B ≤ (δ / 2) * L ^ α := by
    rw [div_le_iff₀ hδ] at hB1
    linarith [le_abs_self B]
  linarith

private theorem hasDerivWithinAt_Icc_to_Ioi {f : ℝ → ℝ} {f' a b x : ℝ}
    (h : HasDerivWithinAt f f' (Icc a b) x) (hx : x ∈ Ioo a b) :
    HasDerivWithinAt f f' (Ioi x) x := by
  have hnhds : Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  exact (h.hasDerivAt hnhds).hasDerivWithinAt

private theorem hasDerivWithinAt_Icc_to_derivAt {f : ℝ → ℝ} {f' a b x : ℝ}
    (h : HasDerivWithinAt f f' (Icc a b) x) (hx : x ∈ Ioo a b) :
    HasDerivAt f f' x :=
  h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private theorem integral_eq_sub_on_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ContinuousOn f' (Icc a b)) :
    (∫ x in a..b, f' x) = f b - f a := by
  have hcont : ContinuousOn f (Icc a b) := fun y hy => (hf y hy).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun y hy => hasDerivWithinAt_Icc_to_derivAt (hf y (Ioo_subset_Icc_self hy)) hy)
    (hf'.intervalIntegrable_of_Icc hab)

private theorem eq_const_on_Icc {f : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) x) :
    ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have h := integral_eq_sub_on_Icc hx.1 (fun y hy => (hf y (hsub hy)).mono hsub) continuousOn_const
  rw [intervalIntegral.integral_zero] at h
  linarith

private theorem strictMonoOn_Icc_of_deriv_pos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hpos : ∀ x ∈ Ioo a b, 0 < f' x) :
    StrictMonoOn f (Icc a b) := by
  have hcont : ContinuousOn f (Icc a b) := fun y hy => (hf y hy).continuousWithinAt
  exact strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun y hy => by
    rw [interior_Icc] at hy
    rw [(hasDerivWithinAt_Icc_to_derivAt (hf y (Ioo_subset_Icc_self hy)) hy).deriv]
    exact hpos y hy

private theorem hasDerivWithinAt_inv_on_Icc {f g : ℝ → ℝ} {f' : ℝ → ℝ} {a b s : ℝ}
    (_hab : a < b) (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hf'_pos : ∀ t ∈ Icc a b, 0 < f' t)
    (hmaps : MapsTo g (Icc (f a) (f b)) (Icc a b))
    (hfg : ∀ u ∈ Icc (f a) (f b), f (g u) = u)
    (hg_cont : ContinuousOn g (Icc (f a) (f b)))
    (hs : s ∈ Icc (f a) (f b)) :
    HasDerivWithinAt g (f' (g s))⁻¹ (Icc (f a) (f b)) s := by
  have hgs : g s ∈ Icc a b := hmaps hs
  have hpos : 0 < f' (g s) := hf'_pos (g s) hgs
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h1 : Tendsto (fun t => (f t - f (g s)) / (t - g s)) (𝓝[Icc a b \ {g s}] g s) (𝓝 (f' (g s))) := by
    have := hasDerivWithinAt_iff_tendsto_slope.mp (hf (g s) hgs)
    refine this.congr fun t => ?_
    simp [slope_def_field]
  have h2 : Tendsto (fun t => ((f t - f (g s)) / (t - g s))⁻¹)
      (𝓝[Icc a b \ {g s}] g s) (𝓝 (f' (g s))⁻¹) := h1.inv₀ hpos.ne'
  have hg_tend : Tendsto g (𝓝[Icc (f a) (f b) \ {s}] s) (𝓝[Icc a b \ {g s}] g s) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(hg_cont s hs).mono sdiff_subset, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u ⟨hu, hne⟩
    refine ⟨hmaps hu, ?_⟩
    intro heq
    simp only [mem_singleton_iff] at hne heq
    apply hne
    rw [← hfg u hu, heq, hfg s hs]
  have hcomp := h2.comp hg_tend
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u ⟨hu, _⟩
  simp only [Function.comp_apply, slope_def_field, hfg u hu, hfg s hs, inv_div]

private theorem integral_hasDerivWithinAt_Icc {f : ℝ → ℝ} {a b t : ℝ} (_hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun u => ∫ x in a..u, f x) (f t) (Icc a b) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp hf t ht (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun u hu hdist => ?_⟩
  have huIcc : u ∈ Icc a b := hu.1
  have hne : u ≠ t := by simpa [mem_singleton_iff] using hu.2
  have hsub_u : u - t ≠ 0 := sub_ne_zero.mpr hne
  have h1 : IntervalIntegrable f volume a t :=
    (hf.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have h2 : IntervalIntegrable f volume t u := by
    have hsub : uIcc t u ⊆ Icc a b := uIcc_subset_Icc ht huIcc
    exact (hf.mono hsub).intervalIntegrable
  have hdiff : (∫ x in a..u, f x) - (∫ x in a..t, f x) = ∫ x in t..u, f x := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hconst : ∫ _ in t..u, f t = (u - t) * f t := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hslope : slope (fun v => ∫ x in a..v, f x) t u - f t =
      (u - t)⁻¹ * ∫ x in t..u, (f x - f t) := by
    rw [slope_def_field, hdiff, intervalIntegral.integral_sub h2 intervalIntegrable_const, hconst]
    field_simp
  rw [Real.dist_eq, hslope, abs_mul, abs_inv]
  have hbound : |∫ x in t..u, (f x - f t)| ≤ (ε / 2) * |u - t| := by
    have hnorm : ∀ x ∈ uIcc t u, ‖f x - f t‖ ≤ ε / 2 := by
      intro x hx
      have hxIcc : x ∈ Icc a b := uIcc_subset_Icc ht huIcc hx
      have hxdist : dist x t < δ := by
        rw [Real.dist_eq] at hdist ⊢
        rcases le_or_gt t u with htu | hut
        · rw [uIcc_of_le htu] at hx
          rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr htu)] at hdist
          linarith [hx.2]
        · rw [uIcc_of_ge hut.le] at hx
          rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hut.le)] at hdist
          linarith [hx.1]
      exact (hcont x hxIcc hxdist).le
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (f := fun x => f x - f t) (a := t) (b := u) (fun x hx => hnorm x (uIoc_subset_uIcc hx))
    simpa [Real.norm_eq_abs] using this
  calc |u - t|⁻¹ * |∫ x in t..u, (f x - f t)|
      ≤ |u - t|⁻¹ * ((ε / 2) * |u - t|) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr (abs_nonneg _))
    _ = ε / 2 := by
        have hpos : |u - t| ≠ 0 := abs_ne_zero.mpr hsub_u
        field_simp
    _ < ε := half_lt_self hε

private theorem exists_continuous_inverse_on_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, MapsTo g (Icc (f a) (f b)) (Icc a b) ∧
      (∀ t ∈ Icc a b, g (f t) = t) ∧
      (∀ s ∈ Icc (f a) (f b), f (g s) = s) ∧
      ContinuousOn g (Icc (f a) (f b)) := by
  have himg : f '' Icc a b = Icc (f a) (f b) := by
    apply Subset.antisymm
    · rintro y ⟨t, ht, rfl⟩
      exact ⟨hmono.monotoneOn (left_mem_Icc.mpr hab) ht ht.1,
        hmono.monotoneOn ht (right_mem_Icc.mpr hab) ht.2⟩
    · exact intermediate_value_Icc hab hcont
  let g : ℝ → ℝ := fun s =>
    open Classical in
    if h : s ∈ Icc (f a) (f b) then (himg.symm.subset h).choose else a
  have hmaps : MapsTo g (Icc (f a) (f b)) (Icc a b) := fun s hs => by
    simp only [g, hs, ↓reduceDIte]
    exact (himg.symm.subset hs).choose_spec.1
  have hfg : ∀ s ∈ Icc (f a) (f b), f (g s) = s := fun s hs => by
    simp only [g, hs, ↓reduceDIte]
    exact (himg.symm.subset hs).choose_spec.2
  have hgf : ∀ t ∈ Icc a b, g (f t) = t := fun t ht => by
    have hft : f t ∈ Icc (f a) (f b) := himg ▸ mem_image_of_mem f ht
    exact hmono.injOn (hmaps hft) ht (hfg (f t) hft)
  have hg_cont : ContinuousOn g (Icc (f a) (f b)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let e : (Icc a b) ≃ (Icc (f a) (f b)) :=
      { toFun := fun t => ⟨f t.1, himg ▸ mem_image_of_mem f t.2⟩
        invFun := fun s => ⟨g s.1, hmaps s.2⟩
        left_inv := fun t => Subtype.ext (hgf t.1 t.2)
        right_inv := fun s => Subtype.ext (hfg s.1 s.2) }
    have he_cont : Continuous e :=
      Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hcont) _
    have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    let he_homeo := he_cont.homeoOfEquivCompactToT2 (f := e)
    have hinv_cont : Continuous (fun s : Icc (f a) (f b) => (he_homeo.symm s).1) :=
      continuous_subtypeVal.comp he_homeo.symm.continuous
    exact hinv_cont.congr fun s => rfl
  exact ⟨g, hmaps, hgf, hfg, hg_cont⟩

/-- **Section 2.4** (lines 371–398): under (e:old)–(e:nominal), for `L₁` large there is exactly
one time `t₀` with `λ(t₀) = Q^{3000}`, it lies in the last interval, (e:tinyself) holds on
`[0, t₀]`, the time variable `s` is strictly increasing, and on `[s₀, 0]` the coefficients
satisfy (e:rates). The constants depend only on the constants of the assumptions and on the
bounds for `λ_f`. -/
theorem rates_of_old (W : WaveConsts) (K : OldConsts) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ cr Cr L₀ : ℝ, 0 < cr ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ),
      L₀ ≤ L1 → 2 ≤ j → W.c ≤ lamf → lamf ≤ W.C → OldHyp K τ (level L1 j) M F b0 →
      ∃ t0 ∈ (level L1 j).lastInterval τ, 0 < t0 ∧ t0 < (level L1 j).T ∧
        lamf * (level L1 j).R F ^ 2 / Frame.g F t0 ^ 2 = (level L1 j).Q ^ 3000 ∧
        (∀ t ∈ Icc 0 (level L1 j).T,
          lamf * (level L1 j).R F ^ 2 / Frame.g F t ^ 2 = (level L1 j).Q ^ 3000 → t = t0) ∧
        -- (e:tinyself)
        (∀ t ∈ Icc 0 t0, (level L1 j).nu F t ≤ Cr * (level L1 j).Q ^ 3 / (level L1 j).Q ^ 1500) ∧
        StrictMonoOn ((level L1 j).s F) (Icc 0 (level L1 j).T) ∧
        (level L1 j).s F t0 < (level L1 j).se lamf ∧
        -- the time `t_e` where `s = s_e = -S`
        (∃ te, t0 < te ∧ te < (level L1 j).T ∧ (level L1 j).s F te = -(level L1 j).S lamf) ∧
        -- (e:rates)
        ∃ cf : Coeffs, cf.OK cr Cr (level L1 j) lamf ∧ cf.s0 = (level L1 j).s F t0 ∧
          ∀ t ∈ Icc t0 (level L1 j).T,
            cf.lam ((level L1 j).s F t) = lamf * (level L1 j).R F ^ 2 / Frame.g F t ^ 2 ∧
            cf.eta ((level L1 j).s F t) = 2 * Frame.chi M F t / (level L1 j).nu F t ∧
            cf.B ((level L1 j).s F t) = b0 t / (level L1 j).nu F t ∧
            cf.Bhat ((level L1 j).s F t) = Frame.bStar M F t / (level L1 j).nu F t := by
  have hWc : 0 < W.c := W.c_pos
  have hWC : 0 < W.C := lt_of_lt_of_le W.c_pos W.c_le_C
  have hKc : 0 < K.c := K.c_pos
  have hKC : 0 < K.C := lt_of_lt_of_le K.c_pos K.c_le_C
  set c_eta := 2 * K.c / √W.C
  set C_eta := 2 * K.C / √W.c
  set c_B := K.c / (2 * √W.C)
  set C_B := 2 * K.C / √W.c
  set c_s0 := 1 / (C_eta * √W.C)
  set C_s0 := 2 / (c_eta * √W.c)
  set cr := min (1 / 8) (min c_eta (min c_B c_s0))
  set Cr := max (max 2 (√W.C)) (max C_eta (max C_B C_s0))
  have hcr : 0 < cr := by positivity
  -- Thresholds on `L` (and since `L_j ≥ L₁` and `l_j = L_j^{4/5} ≥ L₁`, thresholds on `L₁` suffice)
  obtain ⟨L_a, hLa1, hLa⟩ := log_sq_add_le_rpow 1500 (log (2 / √W.c) + 1) (τ * K.c / 2) (4 / 5)
    (by positivity) (by norm_num)
  obtain ⟨L_b, hLb1, hLb⟩ := log_sq_add_le_rpow 1499 (log (2 / √W.c) + 1) (1 / 2) (2 / 25)
    (by positivity) (by norm_num)
  set L_c := max (exp 12) (max (max L_a L_b)
    (max (exp (16 + |log (cr * W.c / 2)| + 1))
      (max ((2 * √W.C) ^ 2 + W.C + 1)
        (max (log (4 / K.c) ^ 10 + 1)
          (max (8 * K.C / K.c ^ 2 + 4 * K.C * τ / K.c + 1)
            (exp (1 + |log (1 / 2)| + 1)))))))
  -- Also need `log L ≤ (τ K.c / 2) * L^{4/5}` and `2 * exp(-l^{1/10}) ≤ (K.c / 2)`
  obtain ⟨L_d, hLd1, hLd⟩ := log_sq_add_le_rpow 1 1 (τ * K.c / 2) (4 / 5)
    (by positivity) (by norm_num)
  set L₀ := max L_c (max L_d ((max 1 (log (4 / K.c))) ^ 10 + 1))
  refine ⟨cr, Cr, L₀, hcr, fun L1 j lamf M F b0 hL1 hj hlam1 hlam2 hO => ?_⟩
  have hL0_parts : exp 12 ≤ L1 ∧ L_a ≤ L1 ∧ L_b ≤ L1 ∧
      exp (16 + |log (cr * W.c / 2)| + 1) ≤ L1 ∧
      (2 * √W.C) ^ 2 + W.C + 1 ≤ L1 ∧
      8 * K.C / K.c ^ 2 + 4 * K.C * τ / K.c + 1 ≤ L1 ∧
      L_d ≤ L1 ∧ (max 1 (log (4 / K.c))) ^ 10 + 1 ≤ L1 := by
    simp only [L₀, L_c, max_le_iff] at hL1
    exact ⟨hL1.1.1, hL1.1.2.1.1, hL1.1.2.1.2, hL1.1.2.2.1, hL1.1.2.2.2.1,
      hL1.1.2.2.2.2.2.1, hL1.2.1, hL1.2.2⟩
  obtain ⟨lv, hlv⟩ : ∃ lv : Level, lv = level L1 j := ⟨level L1 j, rfl⟩
  rw [← hlv] at hO ⊢
  have h12 : exp 12 ≤ L1 := hL0_parts.1
  have h1 : 1 ≤ L1 := le_trans (one_le_exp (by norm_num)) h12
  have hL_ge : L1 ≤ lv.L := by rw [hlv]; exact Params.L1_le_L L1 j h1 (by omega)
  have hl_ge : L1 ≤ lv.l := by rw [hlv]; exact Params.L1_le_L L1 (j - 1) h1 (by omega)
  have hLpos : 0 < lv.L := by rw [hlv]; exact ParamsAux.L_pos L1 j h1
  have hlpos : 0 < lv.l := by rw [hlv]; exact ParamsAux.L_pos L1 (j - 1) h1
  have hL1_le : 1 ≤ lv.L := by rw [hlv]; exact Params.one_le_L L1 j h1
  have hl1_le : 1 ≤ lv.l := by rw [hlv]; exact Params.one_le_L L1 (j - 1) h1
  have hQpos : 0 < lv.Q := by rw [hlv]; exact Params.Q_pos L1 j
  have hQ1 : 1 ≤ lv.Q := by rw [hlv]; exact Params.one_le_Q L1 j
  have hHp1 : 1 ≤ lv.Hp := by rw [hlv]; exact ParamsAux.one_le_H L1 (j - 1)
  have hHppos : 0 < lv.Hp := by linarith
  have hH_eq : lv.H = lv.Q * lv.Hp := by
    rw [hlv]
    have := Params.H_succ L1 (j - 1) (by omega)
    simpa [level, Nat.sub_add_cancel (show 1 ≤ j by omega)] using this
  have hHpos : 0 < lv.H := by rw [hH_eq]; positivity
  have hHcube : lv.H ≤ lv.Q ^ 3 := by rw [hlv]; exact ParamsAux.H_le_Q_cube' L1 j h1 (by omega)
  have hl_eq : lv.l = lv.L ^ (4 / 5 : ℝ) := by rw [hlv]; exact ParamsAux.L_pred L1 j h1 (by omega)
  have hQ_eq : lv.Q = exp (log lv.L ^ 2) := by rw [hlv]; rfl
  have hTpos : 0 < lv.T := by rw [hlv]; exact lt_of_lt_of_le one_pos (ParamsAux.one_le_T L1 h1)
  have hlampos : 0 < lamf := lt_of_lt_of_le hWc hlam1
  -- Last interval lies in `[0, T]`
  set tStar := lv.T - τ * lv.l ^ 12 / lv.Hp
  have htStar_ge : 0 ≤ tStar := by
    have := ParamsAux.last_le L1 j h12 hj hτ.le hτ1
    have hT_eq : lv.T = Params.T L1 := by rw [hlv]; rfl
    have hl_p : lv.l = Params.L L1 (j - 1) := by rw [hlv]; rfl
    have hHp_p : lv.Hp = Params.H L1 (j - 1) := by rw [hlv]; rfl
    dsimp [tStar]; rw [hT_eq, hl_p, hHp_p]
    linarith
  have htStar_lt : tStar < lv.T := by
    have : 0 < τ * lv.l ^ 12 / lv.Hp := by positivity
    linarith
  have hlast_sub : lv.lastInterval τ ⊆ Icc 0 lv.T := fun t ht => ⟨htStar_ge.trans ht.1, ht.2⟩
  -- Basic facts about `g`, `R`, `chi`, `nu`, `s`
  have hg_pos : ∀ t ∈ Icc 0 lv.T, 0 < Frame.g F t := fun t ht => hO.flow.g_pos hO.trace ht
  have hg_deriv : ∀ t ∈ Icc 0 lv.T,
      HasDerivWithinAt (Frame.g F) (Frame.chi M F t * Frame.g F t) (Icc 0 lv.T) t :=
    fun t ht => hO.flow.g_hasDeriv hO.trace ht
  have hg_cont : ContinuousOn (Frame.g F) (Icc 0 lv.T) :=
    fun t ht => (hg_deriv t ht).continuousWithinAt
  have hR_pos : 0 < lv.R F := hg_pos lv.T (right_mem_Icc.mpr hTpos.le)
  have hF_entry_cont : ∀ i j : Fin 2, ContinuousOn (fun t => F t i j) (Icc 0 lv.T) :=
    fun i j t ht => (hO.flow.entry ht i j).continuousWithinAt
  have he_cont : ∀ i : Fin 2, ContinuousOn (fun t => Frame.e F t i) (Icc 0 lv.T) := by
    intro i
    fin_cases i
    · exact (hF_entry_cont 0 0).div hg_cont (fun t ht => (hg_pos t ht).ne')
    · exact (hF_entry_cont 1 0).div hg_cont (fun t ht => (hg_pos t ht).ne')
  have hchi_cont : ContinuousOn (Frame.chi M F) (Icc 0 lv.T) := by
    have : Frame.chi M F = fun t =>
        Frame.e F t 0 * (M t 0 0 * Frame.e F t 0 + M t 0 1 * Frame.e F t 1) +
        Frame.e F t 1 * (M t 1 0 * Frame.e F t 0 + M t 1 1 * Frame.e F t 1) := by
      ext t; simp [Frame.chi, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [this]
    have h0 := he_cont 0; have h1' := he_cont 1
    have m00 := continuousOn_entry hO.cont 0 0; have m01 := continuousOn_entry hO.cont 0 1
    have m10 := continuousOn_entry hO.cont 1 0; have m11 := continuousOn_entry hO.cont 1 1
    fun_prop
  have hbStar_cont : ContinuousOn (Frame.bStar M F) (Icc 0 lv.T) := by
    have : Frame.bStar M F = fun t =>
        Frame.e F t 0 * (M t 0 0 * (-Frame.e F t 1) + M t 0 1 * Frame.e F t 0) +
        Frame.e F t 1 * (M t 1 0 * (-Frame.e F t 1) + M t 1 1 * Frame.e F t 0) +
        ((-Frame.e F t 1) * (M t 0 0 * Frame.e F t 0 + M t 0 1 * Frame.e F t 1) +
        Frame.e F t 0 * (M t 1 0 * Frame.e F t 0 + M t 1 1 * Frame.e F t 1)) := by
      ext t; simp [Frame.bStar, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [this]
    have h0 := he_cont 0; have h1' := he_cont 1
    have m00 := continuousOn_entry hO.cont 0 0; have m01 := continuousOn_entry hO.cont 0 1
    have m10 := continuousOn_entry hO.cont 1 0; have m11 := continuousOn_entry hO.cont 1 1
    fun_prop
  have hnu_pos : ∀ t ∈ Icc 0 lv.T, 0 < lv.nu F t := fun t ht => by
    unfold Level.nu; have := hg_pos t ht; positivity
  have hnu_cont : ContinuousOn (lv.nu F) (Icc 0 lv.T) := by
    unfold Level.nu
    exact (continuousOn_const.mul hg_cont).div_const _
  -- `s(t)` has derivative `nu(t) > 0` on `[0, T]`
  have hs_deriv : ∀ t ∈ Icc 0 lv.T, HasDerivWithinAt (lv.s F) (lv.nu F t) (Icc 0 lv.T) t := by
    intro t ht
    have hEq : ∀ u ∈ Icc 0 lv.T, lv.s F u = (∫ x in (0 : ℝ)..u, lv.nu F x) -
        ∫ x in (0 : ℝ)..lv.T, lv.nu F x := by
      intro u hu
      unfold Level.s
      have h1' : IntervalIntegrable (lv.nu F) volume 0 u :=
        (hnu_cont.mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
      have h2' : IntervalIntegrable (lv.nu F) volume u lv.T :=
        (hnu_cont.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc hu.2
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1' h2'
      linarith
    have hder : HasDerivWithinAt (fun u => (∫ x in (0 : ℝ)..u, lv.nu F x) -
        ∫ x in (0 : ℝ)..lv.T, lv.nu F x) (lv.nu F t) (Icc 0 lv.T) t := by
      simpa using (integral_hasDerivWithinAt_Icc hTpos hnu_cont ht).sub_const
        (∫ x in (0 : ℝ)..lv.T, lv.nu F x)
    exact hder.congr hEq (hEq t ht)
  have hs_mono : StrictMonoOn (lv.s F) (Icc 0 lv.T) :=
    strictMonoOn_Icc_of_deriv_pos hs_deriv (fun t ht => hnu_pos t (Ioo_subset_Icc_self ht))
  -- Strict monotonicity of `g` on `lastInterval τ`
  have hg_last_deriv : ∀ t ∈ lv.lastInterval τ,
      HasDerivWithinAt (Frame.g F) (Frame.chi M F t * Frame.g F t) (lv.lastInterval τ) t :=
    fun t ht => (hg_deriv t (hlast_sub ht)).mono hlast_sub
  have hg_last_mono : StrictMonoOn (Frame.g F) (lv.lastInterval τ) :=
    strictMonoOn_Icc_of_deriv_pos hg_last_deriv fun t ht => by
      have ht' := Ioo_subset_Icc_self ht
      have hchi := (hO.chi_bd t ht').1
      have hgp := hg_pos t (hlast_sub ht')
      have : 0 < K.c * lv.Hp / lv.l ^ 11 := by positivity
      exact mul_pos (lt_of_lt_of_le this hchi) hgp
  -- Lower bound on `R / g(tStar)` by integrating `log g`
  have hlog_g_deriv : ∀ t ∈ lv.lastInterval τ,
      HasDerivWithinAt (fun u => log (Frame.g F u)) (Frame.chi M F t) (lv.lastInterval τ) t := by
    intro t ht
    have hgp := hg_pos t (hlast_sub ht)
    have h := (hg_last_deriv t ht).log hgp.ne'
    simpa [mul_div_cancel_right₀ _ hgp.ne'] using h
  have hlog_R_gtStar : τ * K.c * lv.l ≤ log (lv.R F) - log (Frame.g F tStar) := by
    have hint := integral_eq_sub_on_Icc htStar_lt.le hlog_g_deriv (hchi_cont.mono hlast_sub)
    have hle : (∫ t in tStar..lv.T, K.c * lv.Hp / lv.l ^ 11) ≤ ∫ t in tStar..lv.T, Frame.chi M F t := by
      apply intervalIntegral.integral_mono_on htStar_lt.le intervalIntegrable_const
        ((hchi_cont.mono hlast_sub).intervalIntegrable_of_Icc htStar_lt.le)
      intro t ht; exact (hO.chi_bd t ht).1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have heq : (lv.T - tStar) * (K.c * lv.Hp / lv.l ^ 11) = τ * K.c * lv.l := by
      simp only [tStar]; field_simp; ring
    unfold Level.R
    linarith
  have hR_div_gtStar : exp (τ * K.c * lv.l) ≤ lv.R F / Frame.g F tStar := by
    have h1' := exp_le_exp.mpr hlog_R_gtStar
    rw [exp_sub, exp_log hR_pos, exp_log (hg_pos tStar (hlast_sub (left_mem_Icc.mpr htStar_lt.le)))] at h1'
    exact h1'
  -- Opaque abbreviations for large powers of `Q` (avoids Lean `LT.lt` `npowRec` unfolding)
  obtain ⟨Q1499, hQ1499⟩ : ∃ M : ℝ, M = lv.Q ^ 1499 := ⟨_, rfl⟩
  obtain ⟨Q1500, hQ1500⟩ : ∃ M : ℝ, M = lv.Q ^ 1500 := ⟨_, rfl⟩
  obtain ⟨Q3000, hQ3000⟩ : ∃ M : ℝ, M = lv.Q ^ 3000 := ⟨_, rfl⟩
  have hQ1499_exp : Q1499 = exp ((1499 : ℝ) * log lv.L ^ 2) := by
    rw [hQ1499, hQ_eq, ← exp_natCast_mul]; push_cast; rfl
  have hQ1500_exp : Q1500 = exp ((1500 : ℝ) * log lv.L ^ 2) := by
    rw [hQ1500, hQ_eq, ← exp_natCast_mul]; push_cast; rfl
  have hQ1499_pos : 0 < Q1499 := by rw [hQ1499_exp]; exact exp_pos _
  have hQ1500_pos : 0 < Q1500 := by rw [hQ1500_exp]; exact exp_pos _
  have hQ1500_eq : Q1500 = lv.Q * Q1499 := by
    rw [hQ1500_exp, hQ_eq, hQ1499_exp, ← exp_add]; congr 1; ring
  have hQ3000_sq : Q3000 = Q1500 ^ 2 := by rw [hQ3000, hQ1500, ← pow_mul]
  have hQ3000_pos : 0 < Q3000 := by rw [hQ3000_sq]; positivity
  -- Key separation: `lv.L * Q1500 * (2 / √W.c) < exp (τ * K.c * lv.l)`
  have hsep_exp : lv.L * Q1500 * (2 / √W.c) < exp (τ * K.c * lv.l) := by
    have hLa_ge : L_a ≤ lv.L := hL0_parts.2.1.trans hL_ge
    have hLd_ge : L_d ≤ lv.L := hL0_parts.2.2.2.2.2.2.1.trans hL_ge
    have hA := hLa lv.L hLa_ge
    have hD := hLd lv.L hLd_ge
    have hlogL_le : log lv.L ≤ log lv.L ^ 2 + 1 := by nlinarith only [sq_nonneg (log lv.L - 1)]
    have hsum : log lv.L + 1500 * log lv.L ^ 2 + log (2 / √W.c) < τ * K.c * lv.l := by
      rw [hl_eq]
      linarith only [hA, hD, hlogL_le]
    have := exp_lt_exp.mpr hsum
    rw [exp_add, exp_add, exp_log hLpos, exp_log (by positivity : 0 < 2 / √W.c), ← hQ1500_exp] at this
    exact this
  -- On `[0, tStar]`, `g(t) / R ≤ 1 / (2 / √W.c * Q1500)` and `λ(t) > Q3000`
  have hg_early : ∀ t ∈ Icc 0 tStar,
      Frame.g F t / lv.R F ≤ √W.c / (2 * Q1500) := by
    intro t ht
    have hrat : Frame.g F t / Frame.g F tStar ≤ lv.L := hO.ratio t tStar ht.1 ht.2 htStar_lt.le
    have hgtS : 0 < Frame.g F tStar := hg_pos tStar ⟨htStar_ge, htStar_lt.le⟩
    have h1' : Frame.g F t / lv.R F = (Frame.g F t / Frame.g F tStar) / (lv.R F / Frame.g F tStar) := by
      field_simp
    rw [h1']
    calc (Frame.g F t / Frame.g F tStar) / (lv.R F / Frame.g F tStar)
        ≤ lv.L / exp (τ * K.c * lv.l) := by
          exact div_le_div₀ hLpos.le hrat (exp_pos _) hR_div_gtStar
      _ ≤ √W.c / (2 * Q1500) := by
          rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
          have h2 : lv.L * Q1500 * (2 / √W.c) ≤ exp (τ * K.c * lv.l) := hsep_exp.le
          have h3 : lv.L * (2 * Q1500) ≤ √W.c * exp (τ * K.c * lv.l) := by
            have := mul_le_mul_of_nonneg_left h2 (sqrt_pos.mpr hWc).le
            have he : √W.c * (lv.L * Q1500 * (2 / √W.c)) = lv.L * (2 * Q1500) := by
              field_simp
            linarith only [this, he]
          exact h3
  set lam_t : ℝ → ℝ := fun t => lamf * lv.R F ^ 2 / Frame.g F t ^ 2
  have hlam_early : ∀ t ∈ Icc 0 tStar, Q3000 < lam_t t := by
    intro t ht
    have hgp := hg_pos t ⟨ht.1, ht.2.trans htStar_lt.le⟩
    have h1' := hg_early t ht
    have hsq : (Frame.g F t / lv.R F) ^ 2 ≤ W.c / (4 * Q3000) := by
      calc (Frame.g F t / lv.R F) ^ 2 ≤ (√W.c / (2 * Q1500)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1' 2
        _ = W.c / (4 * Q3000) := by
            rw [div_pow, sq_sqrt hWc.le, mul_pow, ← hQ3000_sq]; norm_num
    have h2' : 4 * Q3000 ≤ W.c * lv.R F ^ 2 / Frame.g F t ^ 2 := by
      rw [div_pow] at hsq
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at hsq
      linarith only [hsq]
    have h3' : W.c * lv.R F ^ 2 / Frame.g F t ^ 2 ≤ lam_t t := by
      dsimp [lam_t]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam1 (sq_nonneg _)) (sq_nonneg _)
    linarith only [h2', h3', hQ3000_pos]
  have hlam_T : lam_t lv.T < Q3000 := by
    have h1' : lam_t lv.T = lamf := by
      change lamf * Frame.g F lv.T ^ 2 / Frame.g F lv.T ^ 2 = lamf
      rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 (hg_pos lv.T (right_mem_Icc.mpr hTpos.le)).ne')]
    rw [h1']
    have hL_big : (2 * √W.C) ^ 2 + W.C + 1 ≤ lv.L := hL0_parts.2.2.2.2.1.trans hL_ge
    have hL_le_Q : lv.L ≤ lv.Q := by
      have hlog : 1 ≤ log lv.L := by
        calc (1 : ℝ) ≤ 12 := by norm_num
          _ = log (exp 12) := (log_exp 12).symm
          _ ≤ log L1 := log_le_log (exp_pos 12) h12
          _ ≤ log lv.L := log_le_log (by linarith only [h1]) hL_ge
      calc lv.L = exp (log lv.L) := (exp_log hLpos).symm
        _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr (by nlinarith only [hlog])
        _ = lv.Q := hQ_eq.symm
    have hQ_le_Q3000 : lv.Q ≤ Q3000 := by
      rw [hQ3000]
      calc lv.Q = lv.Q ^ 1 := (pow_one _).symm
        _ ≤ lv.Q ^ 3000 := pow_le_pow_right₀ hQ1 (by decide)
    have hsq0 : 0 ≤ (2 * √W.C) ^ 2 := sq_nonneg _
    linarith only [hlam2, hL_big, hL_le_Q, hQ_le_Q3000, hsq0]
  -- Existence and uniqueness of `t0 ∈ lastInterval τ`
  have hlam_cont : ContinuousOn lam_t (lv.lastInterval τ) :=
    continuousOn_const.div ((hg_cont.mono hlast_sub).pow 2)
      (fun t ht => pow_ne_zero 2 (hg_pos t (hlast_sub ht)).ne')
  have hlam_anti : StrictAntiOn lam_t (lv.lastInterval τ) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    dsimp [lam_t]
    have hg1 := hg_pos t₁ (hlast_sub ht₁)
    have hg2 := hg_pos t₂ (hlast_sub ht₂)
    have hglt : Frame.g F t₁ < Frame.g F t₂ := hg_last_mono ht₁ ht₂ hlt
    have hsq : Frame.g F t₁ ^ 2 < Frame.g F t₂ ^ 2 := by nlinarith only [hg1, hg2, hglt]
    exact div_lt_div_of_pos_left (mul_pos hlampos (pow_pos hR_pos 2)) (pow_pos hg1 2) hsq
  have htStar_in : tStar ∈ Icc 0 tStar := ⟨htStar_ge, le_rfl⟩
  have hlam_tStar : Q3000 < lam_t tStar := hlam_early tStar htStar_in
  obtain ⟨t0, ht0_mem, ht0_eq'⟩ := intermediate_value_Icc' htStar_lt.le hlam_cont
    ⟨hlam_T.le, hlam_tStar.le⟩
  have ht0_eq : lam_t t0 = lv.Q ^ 3000 := ht0_eq'.trans hQ3000
  have ht0_gt : tStar < t0 := by
    rcases eq_or_lt_of_le ht0_mem.1 with rfl | hlt
    · linarith only [hlam_tStar, ht0_eq']
    · exact hlt
  have ht0_lt : t0 < lv.T := by
    rcases eq_or_lt_of_le ht0_mem.2 with rfl | hlt
    · linarith only [hlam_T, ht0_eq']
    · exact hlt
  have ht0_pos : 0 < t0 := lt_of_le_of_lt htStar_ge ht0_gt
  have ht0_uniq : ∀ t ∈ Icc 0 lv.T, lam_t t = lv.Q ^ 3000 → t = t0 := by
    intro t ht heq
    rcases le_or_gt t tStar with hle | hgt
    · have := hlam_early t ⟨ht.1, hle⟩
      rw [← hQ3000] at heq
      linarith only [this, heq]
    · exact hlam_anti.injOn ⟨hgt.le, ht.2⟩ ht0_mem (heq.trans ht0_eq.symm)
  -- (e:tinyself) on `[0, t0]`
  have hgt0_ratio : Frame.g F t0 / lv.R F = √lamf / Q1500 := by
    have hgp := hg_pos t0 (hlast_sub ht0_mem)
    have hsq : (Frame.g F t0 / lv.R F) ^ 2 = lamf / Q3000 := by
      dsimp [lam_t] at ht0_eq'
      rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hR_pos.ne') hQ3000_pos.ne']
      have h1' : lamf * lv.R F ^ 2 = Q3000 * Frame.g F t0 ^ 2 := by
        rwa [div_eq_iff (pow_ne_zero 2 hgp.ne')] at ht0_eq'
      linarith only [h1']
    have hsq2 : (√lamf / Q1500) ^ 2 = lamf / Q3000 := by
      rw [div_pow, sq_sqrt hlampos.le, ← hQ3000_sq]
    have := sq_eq_sq₀ (div_nonneg (hg_pos t0 (hlast_sub ht0_mem)).le hR_pos.le)
      (by positivity : 0 ≤ √lamf / Q1500)
    exact this.mp (hsq.trans hsq2.symm)
  have htinyself : ∀ t ∈ Icc 0 t0, lv.nu F t ≤ Cr * lv.Q ^ 3 / lv.Q ^ 1500 := by
    intro t ht
    rw [← hQ1500]
    have hrat : Frame.g F t / lv.R F ≤ Cr / Q1500 := by
      have hsqrt_le : √lamf ≤ Cr := by
        calc √lamf ≤ √W.C := sqrt_le_sqrt hlam2
          _ ≤ max 2 (√W.C) := le_max_right _ _
          _ ≤ Cr := le_max_left _ _
      rcases le_or_gt t tStar with hle | hgt
      · calc Frame.g F t / lv.R F ≤ √W.c / (2 * Q1500) := hg_early t ⟨ht.1, hle⟩
          _ ≤ √lamf / Q1500 := by
              rw [div_le_div_iff₀ (by positivity) hQ1500_pos]
              have hsle : √W.c ≤ √lamf := sqrt_le_sqrt hlam1
              have h2le : Q1500 ≤ 2 * Q1500 := by linarith only [hQ1500_pos]
              exact mul_le_mul hsle h2le hQ1500_pos.le (sqrt_nonneg lamf)
          _ ≤ Cr / Q1500 := div_le_div_of_nonneg_right hsqrt_le hQ1500_pos.le
      · have hgle : Frame.g F t ≤ Frame.g F t0 :=
          hg_last_mono.monotoneOn ⟨hgt.le, ht.2.trans ht0_mem.2⟩ ht0_mem ht.2
        calc Frame.g F t / lv.R F ≤ Frame.g F t0 / lv.R F :=
              div_le_div_of_nonneg_right hgle hR_pos.le
          _ = √lamf / Q1500 := hgt0_ratio
          _ ≤ Cr / Q1500 := div_le_div_of_nonneg_right hsqrt_le hQ1500_pos.le
    calc lv.nu F t = lv.H * (Frame.g F t / lv.R F) := by unfold Level.nu; ring
      _ ≤ lv.Q ^ 3 * (Cr / Q1500) :=
          mul_le_mul hHcube hrat
            (div_nonneg (hg_pos t ⟨ht.1, ht.2.trans ht0_lt.le⟩).le hR_pos.le) (by positivity)
      _ = Cr * lv.Q ^ 3 / Q1500 := by ring
  -- Inverse `tOf : [s0, 0] → [t0, T]` of `lv.s F`
  have hs_sub : Icc t0 lv.T ⊆ Icc 0 lv.T := Icc_subset_Icc ht0_pos.le le_rfl
  have hs_sub_last : Icc t0 lv.T ⊆ lv.lastInterval τ := Icc_subset_Icc ht0_mem.1 le_rfl
  have hs_cont_sub : ContinuousOn (lv.s F) (Icc t0 lv.T) :=
    fun t ht => (hs_deriv t (hs_sub ht)).continuousWithinAt.mono hs_sub
  have hs_T : lv.s F lv.T = 0 := by simp [Level.s]
  obtain ⟨tOf, htOf_maps, htOf_left, htOf_right, htOf_cont⟩ :=
    exists_continuous_inverse_on_Icc ht0_lt.le hs_cont_sub (hs_mono.mono hs_sub)
  rw [hs_T] at htOf_maps htOf_right htOf_cont
  set s0 := lv.s F t0
  have htOf_deriv : ∀ s ∈ Icc s0 0, HasDerivWithinAt tOf (lv.nu F (tOf s))⁻¹ (Icc s0 0) s := by
    intro s hs
    have h1' := hasDerivWithinAt_inv_on_Icc (f := lv.s F) (g := tOf) (f' := lv.nu F) ht0_lt
      (fun t ht => (hs_deriv t (hs_sub ht)).mono hs_sub)
      (fun t ht => hnu_pos t (hs_sub ht))
      (by simpa [hs_T] using htOf_maps)
      (by simpa [hs_T] using htOf_right)
      (by simpa [hs_T] using htOf_cont)
      (by simpa [hs_T] using hs)
    simpa [hs_T] using h1'
  -- Construct `cf : Coeffs`
  let cf : Coeffs :=
    { s0 := s0
      lam := fun s => lamf * lv.R F ^ 2 / Frame.g F (tOf s) ^ 2
      eta := fun s => 2 * Frame.chi M F (tOf s) / lv.nu F (tOf s)
      B := fun s => b0 (tOf s) / lv.nu F (tOf s)
      Bhat := fun s => Frame.bStar M F (tOf s) / lv.nu F (tOf s) }
  -- Key identity: `nu(t) = Q * Hp * √lamf / √(lam_t t)` on `[t0, T]`
  have hnu_formula : ∀ s ∈ Icc s0 0,
      lv.nu F (tOf s) = lv.Q * lv.Hp * √lamf / √(cf.lam s) := by
    intro s hs
    have ht := htOf_maps hs
    have hgp := hg_pos (tOf s) (hs_sub ht)
    have hsqrt : √(cf.lam s) = √lamf * lv.R F / Frame.g F (tOf s) := by
      dsimp [cf]
      rw [sqrt_div (by positivity), sqrt_mul hlampos.le, sqrt_sq hR_pos.le, sqrt_sq hgp.le]
    rw [hsqrt]
    unfold Level.nu
    rw [hH_eq]
    have : 0 < √lamf := sqrt_pos.mpr hlampos
    field_simp
  have hcf_lam_pos : ∀ s ∈ Icc s0 0, 0 < cf.lam s := fun s hs => by
    have hgp := hg_pos (tOf s) (hs_sub (htOf_maps hs))
    dsimp [cf]; positivity
  -- `b0` bounds on `lastInterval τ`
  have hb0_bd : ∀ t ∈ lv.lastInterval τ,
      (K.c / 2) * lv.Hp ≤ b0 t ∧ b0 t ≤ 2 * K.C * lv.Hp := by
    intro t ht
    have hbb := hO.b_bd t ht
    have hcl := hO.b0_close t ht
    have hexp : 2 * exp (-lv.l ^ (1 / 10 : ℝ)) ≤ (K.c / 2) * lv.Hp := by
      have hl10 : max 1 (log (4 / K.c)) ≤ lv.l ^ (1 / 10 : ℝ) := by
        have h1' : (max 1 (log (4 / K.c))) ^ 10 ≤ lv.l := by
          have := hL0_parts.2.2.2.2.2.2.2.trans hl_ge
          linarith
        have hpos : 0 ≤ max 1 (log (4 / K.c)) := by positivity
        have h2' := Real.rpow_le_rpow (pow_nonneg hpos 10) h1' (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos] at h2'
        norm_num at h2'
        exact max_le h2'.1 h2'.2
      have hlog4 : log (4 / K.c) ≤ lv.l ^ (1 / 10 : ℝ) := le_trans (le_max_right _ _) hl10
      have h3' : exp (-lv.l ^ (1 / 10 : ℝ)) ≤ K.c / 4 := by
        have h4' := exp_le_exp.mpr (neg_le_neg hlog4)
        have h5' : exp (-log (4 / K.c)) = K.c / 4 := by
          rw [exp_neg, exp_log (by positivity : 0 < 4 / K.c), inv_div]
        linarith only [h4', h5']
      nlinarith only [h3', hKc, hHp1]
    have hcl1 := (abs_sub_le_iff.mp hcl).1
    have hcl2 := (abs_sub_le_iff.mp hcl).2
    constructor <;> nlinarith only [hbb.1, hbb.2, hexp, hcl1, hcl2, hKc, hKC, K.c_le_C, hHppos]
  have hb0_cont : ContinuousOn b0 (lv.lastInterval τ) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    set L_lip := K.C * lv.Hp ^ 2 / lv.l ^ 22 + 1
    refine ⟨ε / L_lip, by positivity, fun t' ht' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    calc |b0 t' - b0 t| ≤ K.C * lv.Hp ^ 2 / lv.l ^ 22 * |t' - t| := hO.b0_lip t' ht' t ht
      _ ≤ L_lip * |t' - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < L_lip * (ε / L_lip) := mul_lt_mul_of_pos_left hd (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  -- `lam_deriv`, `eta_bd`, `B_bd`, `Bhat_close`
  have hcf_lam_deriv : ∀ s ∈ Icc s0 0,
      HasDerivWithinAt cf.lam (-(cf.eta s * cf.lam s)) (Icc s0 0) s := by
    intro s hs
    have ht := htOf_maps hs
    have hgp := hg_pos (tOf s) (hs_sub ht)
    have hnu := hnu_pos (tOf s) (hs_sub ht)
    have hg_comp : HasDerivWithinAt (fun u => Frame.g F (tOf u))
        (Frame.chi M F (tOf s) * Frame.g F (tOf s) * (lv.nu F (tOf s))⁻¹) (Icc s0 0) s :=
      ((hg_deriv (tOf s) (hs_sub ht)).mono hs_sub).comp s (htOf_deriv s hs) htOf_maps
    have hsq_comp : HasDerivWithinAt (fun u => Frame.g F (tOf u) ^ 2)
        (2 * Frame.g F (tOf s) * (Frame.chi M F (tOf s) * Frame.g F (tOf s) *
          (lv.nu F (tOf s))⁻¹)) (Icc s0 0) s := by
      have h := hg_comp.mul hg_comp
      have hfun : (fun u => Frame.g F (tOf u) ^ 2) = fun u => Frame.g F (tOf u) * Frame.g F (tOf u) := by
        ext u; ring
      rw [hfun]
      convert h using 1
      ring
    have hdiv := (hasDerivWithinAt_const s (Icc s0 0) (lamf * lv.R F ^ 2)).div hsq_comp
      (pow_ne_zero 2 hgp.ne')
    convert hdiv using 1
    dsimp [cf]
    field_simp
    ring
  have hcf_eta_bd : ∀ s ∈ Icc s0 0,
      c_eta * √(cf.lam s) / (lv.Q * lv.l ^ 11) ≤ cf.eta s ∧
      cf.eta s ≤ C_eta * √(cf.lam s) / (lv.Q * lv.l ^ 11) := by
    intro s hs
    have ht := htOf_maps hs
    have hchi := hO.chi_bd (tOf s) (hs_sub_last ht)
    have hlam_s := hcf_lam_pos s hs
    have hsq_lam : 0 < √(cf.lam s) := sqrt_pos.mpr hlam_s
    have hcf_eta_eq : cf.eta s = 2 * Frame.chi M F (tOf s) * √(cf.lam s) /
        (lv.Q * lv.Hp * √lamf) := by
      change 2 * Frame.chi M F (tOf s) / lv.nu F (tOf s) = _
      rw [hnu_formula s hs]; field_simp
    rw [hcf_eta_eq]
    have hchi_nn : 0 ≤ Frame.chi M F (tOf s) := le_trans (by positivity) hchi.1
    constructor
    · calc c_eta * √(cf.lam s) / (lv.Q * lv.l ^ 11)
          = 2 * (K.c * lv.Hp / lv.l ^ 11) * √(cf.lam s) / (lv.Q * lv.Hp * √W.C) := by
            dsimp [c_eta]; field_simp
        _ ≤ 2 * Frame.chi M F (tOf s) * √(cf.lam s) / (lv.Q * lv.Hp * √lamf) := by
            apply div_le_div₀ (by positivity)
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchi.1 (by norm_num)) hsq_lam.le
            · positivity
            · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hlam2) (by positivity)
    · calc 2 * Frame.chi M F (tOf s) * √(cf.lam s) / (lv.Q * lv.Hp * √lamf)
          ≤ 2 * (K.C * lv.Hp / lv.l ^ 11) * √(cf.lam s) / (lv.Q * lv.Hp * √W.c) := by
            apply div_le_div₀ (by positivity)
            · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hchi.2 (by norm_num)) hsq_lam.le
            · positivity
            · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hlam1) (by positivity)
        _ = C_eta * √(cf.lam s) / (lv.Q * lv.l ^ 11) := by
            dsimp [C_eta]; field_simp
  have hcf_B_bd : ∀ s ∈ Icc s0 0,
      c_B * √(cf.lam s) / lv.Q ≤ cf.B s ∧ cf.B s ≤ C_B * √(cf.lam s) / lv.Q := by
    intro s hs
    have ht := htOf_maps hs
    have hb := hb0_bd (tOf s) (hs_sub_last ht)
    have hsq_lam : 0 < √(cf.lam s) := sqrt_pos.mpr (hcf_lam_pos s hs)
    have hcf_B_eq : cf.B s = b0 (tOf s) * √(cf.lam s) / (lv.Q * lv.Hp * √lamf) := by
      change b0 (tOf s) / lv.nu F (tOf s) = _
      rw [hnu_formula s hs]; field_simp
    rw [hcf_B_eq]
    have hb0_nn : 0 ≤ b0 (tOf s) := le_trans (by positivity) hb.1
    constructor
    · calc c_B * √(cf.lam s) / lv.Q
          = ((K.c / 2) * lv.Hp) * √(cf.lam s) / (lv.Q * lv.Hp * √W.C) := by
            dsimp [c_B]; field_simp
        _ ≤ b0 (tOf s) * √(cf.lam s) / (lv.Q * lv.Hp * √lamf) := by
            apply div_le_div₀ (by positivity)
            · exact mul_le_mul_of_nonneg_right hb.1 hsq_lam.le
            · positivity
            · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hlam2) (by positivity)
    · calc b0 (tOf s) * √(cf.lam s) / (lv.Q * lv.Hp * √lamf)
          ≤ (2 * K.C * lv.Hp) * √(cf.lam s) / (lv.Q * lv.Hp * √W.c) := by
            apply div_le_div₀ (by positivity)
            · exact mul_le_mul_of_nonneg_right hb.2 hsq_lam.le
            · positivity
            · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hlam1) (by positivity)
        _ = C_B * √(cf.lam s) / lv.Q := by dsimp [C_B]; field_simp
  have hcf_Bhat_close : ∀ s ∈ Icc s0 0, |cf.Bhat s - cf.B s| ≤ exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) := by
    intro s hs
    have ht := htOf_maps hs
    have hnu := hnu_pos (tOf s) (hs_sub ht)
    have h1' : |cf.Bhat s - cf.B s| = |Frame.bStar M F (tOf s) - b0 (tOf s)| / lv.nu F (tOf s) := by
      dsimp [cf]; rw [← sub_div, abs_div, abs_of_pos hnu]
    rw [h1']
    have hcl := hO.b0_close (tOf s) (hs_sub_last ht)
    have hlam_le : cf.lam s ≤ Q3000 := by
      have := hlam_anti.antitoneOn (hs_sub_last (left_mem_Icc.mpr ht0_lt.le)) (hs_sub_last ht) ht.1
      simpa [lam_t, cf, ht0_eq'] using this
    have hnu_low : √W.c / Q1499 ≤ lv.nu F (tOf s) := by
      rw [hnu_formula s hs]
      have hsq : √(cf.lam s) ≤ Q1500 := by
        calc √(cf.lam s) ≤ √Q3000 := sqrt_le_sqrt hlam_le
          _ = Q1500 := by rw [hQ3000_sq, sqrt_sq hQ1500_pos.le]
      calc √W.c / Q1499 = lv.Q * 1 * √W.c / Q1500 := by rw [hQ1500_eq]; field_simp
        _ ≤ lv.Q * lv.Hp * √lamf / √(cf.lam s) := by
            apply div_le_div₀ (by positivity)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left hHp1 hQpos.le)
                (sqrt_le_sqrt hlam1) (sqrt_nonneg _) (by positivity)
            · exact sqrt_pos.mpr (hcf_lam_pos s hs)
            · exact hsq
    have hLb_ge : L_b ≤ lv.L := hL0_parts.2.2.1.trans hL_ge
    have hB_exp := hLb lv.L hLb_ge
    have hl_pow : lv.l ^ (1 / 10 : ℝ) = lv.L ^ (2 / 25 : ℝ) := by
      rw [hl_eq, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
    have h2' : 2 * Q1499 / √W.c ≤ exp (lv.l ^ (1 / 10 : ℝ) / 2) := by
      rw [hl_pow, hQ1499_exp]
      have h3' : log (2 / √W.c) + 1499 * log lv.L ^ 2 ≤ (1 / 2) * lv.L ^ (2 / 25 : ℝ) := by
        linarith only [hB_exp]
      have h4' := exp_le_exp.mpr h3'
      rw [exp_add, exp_log (by positivity : 0 < 2 / √W.c)] at h4'
      calc 2 * exp ((1499 : ℝ) * log lv.L ^ 2) / √W.c
          = 2 / √W.c * exp (1499 * log lv.L ^ 2) := by ring
        _ ≤ exp (1 / 2 * lv.L ^ (2 / 25 : ℝ)) := h4'
        _ = exp (lv.L ^ (2 / 25 : ℝ) / 2) := by congr 1; ring
    calc |Frame.bStar M F (tOf s) - b0 (tOf s)| / lv.nu F (tOf s)
        ≤ (2 * exp (-lv.l ^ (1 / 10 : ℝ))) / (√W.c / Q1499) :=
          div_le_div₀ (by positivity) hcl (by positivity) hnu_low
      _ = (2 * Q1499 / √W.c) * exp (-lv.l ^ (1 / 10 : ℝ)) := by field_simp
      _ ≤ exp (lv.l ^ (1 / 10 : ℝ) / 2) * exp (-lv.l ^ (1 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2' (exp_pos _).le
      _ = exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) := by rw [← exp_add]; congr 1; ring
  -- Continuity of `eta`, `B`, `Bhat` on `[s0, 0]`
  have hcf_eta_cont : ContinuousOn cf.eta (Icc s0 0) :=
    (continuousOn_const.mul (hchi_cont.comp htOf_cont (fun s hs => hs_sub (htOf_maps hs)))).div
      (hnu_cont.comp htOf_cont (fun s hs => hs_sub (htOf_maps hs)))
      (fun s hs => (hnu_pos (tOf s) (hs_sub (htOf_maps hs))).ne')
  have hcf_B_cont : ContinuousOn cf.B (Icc s0 0) :=
    (hb0_cont.comp htOf_cont (fun s hs => hs_sub_last (htOf_maps hs))).div
      (hnu_cont.comp htOf_cont (fun s hs => hs_sub (htOf_maps hs)))
      (fun s hs => (hnu_pos (tOf s) (hs_sub (htOf_maps hs))).ne')
  have hcf_Bhat_cont : ContinuousOn cf.Bhat (Icc s0 0) :=
    (hbStar_cont.comp htOf_cont (fun s hs => hs_sub (htOf_maps hs))).div
      (hnu_cont.comp htOf_cont (fun s hs => hs_sub (htOf_maps hs)))
      (fun s hs => (hnu_pos (tOf s) (hs_sub (htOf_maps hs))).ne')
  -- `s0_lower` and `s0_upper` via `d/ds (1 / √(cf.lam s)) = cf.eta s / (2 √(cf.lam s))`
  have hs0_lt : s0 < 0 := by
    rw [← hs_T]
    exact hs_mono (hs_sub (left_mem_Icc.mpr ht0_lt.le)) (right_mem_Icc.mpr hTpos.le) ht0_lt
  have hlam_s0 : cf.lam s0 = lv.Q ^ 3000 := by
    dsimp [cf]; rw [htOf_left t0 (left_mem_Icc.mpr ht0_lt.le)]; exact ht0_eq
  have hlam_0 : cf.lam 0 = lamf := by
    dsimp [cf]; rw [← hs_T, htOf_left lv.T (right_mem_Icc.mpr ht0_lt.le)]
    change lamf * Frame.g F lv.T ^ 2 / Frame.g F lv.T ^ 2 = lamf
    rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 (hg_pos lv.T (right_mem_Icc.mpr hTpos.le)).ne')]
  have hinv_sqrt_deriv : ∀ s ∈ Icc s0 0,
      HasDerivWithinAt (fun u => (√(cf.lam u))⁻¹) (cf.eta s / (2 * √(cf.lam s))) (Icc s0 0) s := by
    intro s hs
    have hlp := hcf_lam_pos s hs
    have hsq := sqrt_pos.mpr hlp
    have h1' := (hcf_lam_deriv s hs).sqrt hlp.ne'
    have h2' := h1'.inv hsq.ne'
    convert h2' using 1
    have hsq2 : √(cf.lam s) ^ 2 = cf.lam s := sq_sqrt hlp.le
    rw [hsq2]
    field_simp
  have hcf_lam_cont : ContinuousOn cf.lam (Icc s0 0) :=
    fun s hs => (hcf_lam_deriv s hs).continuousWithinAt
  have hinv_sqrt_cont : ContinuousOn (fun s => cf.eta s / (2 * √(cf.lam s))) (Icc s0 0) :=
    hcf_eta_cont.div (continuousOn_const.mul hcf_lam_cont.sqrt)
      (fun s hs => by positivity [sqrt_pos.mpr (hcf_lam_pos s hs)])
  have hinv_sqrt_int := integral_eq_sub_on_Icc hs0_lt.le hinv_sqrt_deriv hinv_sqrt_cont
  rw [hlam_0, hlam_s0, ← hQ3000] at hinv_sqrt_int
  have hsqrt_Q3000 : √Q3000 = Q1500 := by rw [hQ3000_sq, sqrt_sq hQ1500_pos.le]
  rw [hsqrt_Q3000] at hinv_sqrt_int
  have hQ1500_ge : 2 * √W.C ≤ Q1500 := by
    have hL_big : (2 * √W.C) ^ 2 + W.C + 1 ≤ lv.L := hL0_parts.2.2.2.2.1.trans hL_ge
    have hL_le_Q : lv.L ≤ lv.Q := by
      have hlog : 1 ≤ log lv.L := by
        calc (1 : ℝ) ≤ 12 := by norm_num
          _ = log (exp 12) := (log_exp 12).symm
          _ ≤ log L1 := log_le_log (exp_pos 12) h12
          _ ≤ log lv.L := log_le_log (by linarith only [h1]) hL_ge
      calc lv.L = exp (log lv.L) := (exp_log hLpos).symm
        _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr (by nlinarith only [hlog])
        _ = lv.Q := hQ_eq.symm
    have hQ_le : lv.Q ≤ Q1500 := by
      rw [hQ_eq, hQ1500_exp]
      exact exp_le_exp.mpr (by nlinarith only [sq_nonneg (log lv.L)])
    have hsq0 : 0 ≤ (2 * √W.C - 1) ^ 2 := sq_nonneg _
    have h2W : 2 * √W.C ≤ lv.L := by nlinarith only [hL_big, hWC, hsq0]
    exact h2W.trans (hL_le_Q.trans hQ_le)
  have hdiff_bounds : (2 * √W.C)⁻¹ ≤ (√lamf)⁻¹ - Q1500⁻¹ ∧
      (√lamf)⁻¹ - Q1500⁻¹ ≤ (√W.c)⁻¹ := by
    constructor
    · have h1' : (√W.C)⁻¹ ≤ (√lamf)⁻¹ :=
        inv_anti₀ (sqrt_pos.mpr hlampos) (sqrt_le_sqrt hlam2)
      have h2' : Q1500⁻¹ ≤ (2 * √W.C)⁻¹ :=
        inv_anti₀ (by positivity) hQ1500_ge
      have h3' : (√W.C)⁻¹ = 2 * (2 * √W.C)⁻¹ := by field_simp
      linarith only [h1', h2', h3']
    · have h1' : (√lamf)⁻¹ ≤ (√W.c)⁻¹ :=
        inv_anti₀ (sqrt_pos.mpr hWc) (sqrt_le_sqrt hlam1)
      have h2' : (0 : ℝ) ≤ Q1500⁻¹ := inv_nonneg.mpr hQ1500_pos.le
      linarith only [h1', h2']
  have hs0_bounds : c_s0 * lv.Q * lv.l ^ 11 ≤ -s0 ∧ -s0 ≤ C_s0 * lv.Q * lv.l ^ 11 := by
    have hlow : (∫ _ in s0..0, c_eta / (2 * lv.Q * lv.l ^ 11)) ≤
        ∫ s in s0..0, cf.eta s / (2 * √(cf.lam s)) := by
      apply intervalIntegral.integral_mono_on hs0_lt.le intervalIntegrable_const
        (hinv_sqrt_cont.intervalIntegrable_of_Icc hs0_lt.le)
      intro s hs
      have hsq := sqrt_pos.mpr (hcf_lam_pos s hs)
      have h1' := (hcf_eta_bd s hs).1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [div_le_iff₀ (by positivity)] at h1'
      nlinarith only [h1']
    have hupp : (∫ s in s0..0, cf.eta s / (2 * √(cf.lam s))) ≤
        ∫ _ in s0..0, C_eta / (2 * lv.Q * lv.l ^ 11) := by
      apply intervalIntegral.integral_mono_on hs0_lt.le
        (hinv_sqrt_cont.intervalIntegrable_of_Icc hs0_lt.le) intervalIntegrable_const
      intro s hs
      have hsq := sqrt_pos.mpr (hcf_lam_pos s hs)
      have h1' := (hcf_eta_bd s hs).2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      rw [le_div_iff₀ (by positivity)] at h1'
      nlinarith only [h1']
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hlow hupp
    rw [hinv_sqrt_int] at hlow hupp
    constructor
    · have h1' : (2 * √W.C)⁻¹ ≤ (-s0) * (C_eta / (2 * lv.Q * lv.l ^ 11)) :=
        hdiff_bounds.1.trans hupp
      have h2' : c_s0 * lv.Q * lv.l ^ 11 = (2 * √W.C)⁻¹ / (C_eta / (2 * lv.Q * lv.l ^ 11)) := by
        dsimp [c_s0]; field_simp
      rw [h2', div_le_iff₀ (by positivity)]
      linarith
    · have h1' : (-s0) * (c_eta / (2 * lv.Q * lv.l ^ 11)) ≤ (√W.c)⁻¹ :=
        hlow.trans hdiff_bounds.2
      have h2' : C_s0 * lv.Q * lv.l ^ 11 = (√W.c)⁻¹ / (c_eta / (2 * lv.Q * lv.l ^ 11)) := by
        dsimp [C_s0]; field_simp
      rw [h2', le_div_iff₀ (by positivity)]
      linarith
  -- `B_decr`: `1/8 * ∫ eta * B ≤ B s₁ - B s₂ ≤ 3/2 * ∫ eta * B`
  have hcf_B_decr : ∀ s₁ s₂, s0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 0 →
      cr * (∫ s in s₁..s₂, cf.eta s * cf.B s) ≤ cf.B s₁ - cf.B s₂ ∧
      cf.B s₁ - cf.B s₂ ≤ Cr * ∫ s in s₁..s₂, cf.eta s * cf.B s := by
    intro s₁ s₂ hs₁ h12' hs₂
    have hs1_mem : s₁ ∈ Icc s0 0 := ⟨hs₁, h12'.trans hs₂⟩
    have hs2_mem : s₂ ∈ Icc s0 0 := ⟨hs₁.trans h12', hs₂⟩
    set t₁ := tOf s₁
    set t₂ := tOf s₂
    have ht1_mem : t₁ ∈ Icc t0 lv.T := htOf_maps hs1_mem
    have ht2_mem : t₂ ∈ Icc t0 lv.T := htOf_maps hs2_mem
    have ht12 : t₁ ≤ t₂ := by
      by_contra hlt
      push Not at hlt
      have := hs_mono (hs_sub ht2_mem) (hs_sub ht1_mem) hlt
      rw [htOf_right s₁ hs1_mem, htOf_right s₂ hs2_mem] at this
      linarith
    -- Change of variables: `∫_{s₁}^{s₂} eta * B = 2 * ∫_{t₁}^{t₂} chi * b0 / nu`
    have hcov : (∫ s in s₁..s₂, cf.eta s * cf.B s) =
        2 * ∫ u in t₁..t₂, Frame.chi M F u * b0 u / lv.nu F u := by
      have hsub12 : uIcc t₁ t₂ ⊆ Icc t0 lv.T := by
        rw [uIcc_of_le ht12]; exact Icc_subset_Icc ht1_mem.1 ht2_mem.2
      have hsub12' : uIcc t₁ t₂ ⊆ Icc 0 lv.T := hsub12.trans hs_sub
      have hs_eq_img : lv.s F '' uIcc t₁ t₂ ⊆ Icc s0 0 := by
        rintro _ ⟨u, hu, rfl⟩
        have hu' := hsub12 hu
        exact ⟨hs_mono.monotoneOn (hs_sub (left_mem_Icc.mpr ht0_lt.le)) (hs_sub hu') hu'.1,
          by rw [← hs_T]; exact hs_mono.monotoneOn (hs_sub hu') (right_mem_Icc.mpr hTpos.le) hu'.2⟩
      have hch := intervalIntegral.integral_comp_mul_deriv'' (a := t₁) (b := t₂)
        (f := lv.s F) (f' := lv.nu F) (g := fun s => cf.eta s * cf.B s)
        (hs_cont_sub.mono hsub12)
        (fun u hu => by
          rw [min_eq_left ht12, max_eq_right ht12] at hu
          exact hasDerivWithinAt_Icc_to_Ioi ((hs_deriv u (hs_sub (hsub12 (by
            rw [uIcc_of_le ht12]; exact Ioo_subset_Icc_self hu)))).mono
            (Icc_subset_Icc (ht0_pos.le.trans ht1_mem.1) ht2_mem.2)) hu)
        (hnu_cont.mono hsub12')
        ((hcf_eta_cont.mul hcf_B_cont).mono hs_eq_img)
      rw [htOf_right s₁ hs1_mem, htOf_right s₂ hs2_mem] at hch
      rw [← hch, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' := hsub12 hu
      have hnu := hnu_pos u (hs_sub hu')
      simp only [Function.comp_apply, cf, htOf_left u hu']
      field_simp
    -- FTC for `1 / nu`: `1 / nu t₁ - 1 / nu t₂ = ∫_{t₁}^{t₂} chi / nu`
    have hinv_nu : (lv.nu F t₁)⁻¹ - (lv.nu F t₂)⁻¹ = ∫ u in t₁..t₂, Frame.chi M F u / lv.nu F u := by
      have hsub12 : Icc t₁ t₂ ⊆ Icc 0 lv.T := Icc_subset_Icc (ht0_pos.le.trans ht1_mem.1) ht2_mem.2
      have hder : ∀ u ∈ Icc t₁ t₂,
          HasDerivWithinAt (fun x => -(lv.nu F x)⁻¹) (Frame.chi M F u / lv.nu F u) (Icc t₁ t₂) u := by
        intro u hu
        have hgp := hg_pos u (hsub12 hu)
        have hnu := hnu_pos u (hsub12 hu)
        have hnu_d : HasDerivWithinAt (lv.nu F) (Frame.chi M F u * lv.nu F u) (Icc t₁ t₂) u := by
          unfold Level.nu
          have := ((hg_deriv u (hsub12 hu)).mono hsub12).const_mul lv.H |>.div_const (lv.R F)
          convert this using 1; ring
        have h := hnu_d.inv hnu.ne' |>.neg
        convert h using 1; field_simp
      have hcont_chi_nu : ContinuousOn (fun u => Frame.chi M F u / lv.nu F u) (Icc t₁ t₂) :=
        (hchi_cont.mono hsub12).div (hnu_cont.mono hsub12) (fun u hu => (hnu_pos u (hsub12 hu)).ne')
      have := integral_eq_sub_on_Icc ht12 hder hcont_chi_nu
      linarith
    -- Compare `b0(t₁) * (1/nu(t₁) - 1/nu(t₂))` and `(b0(t₁) - b0(t₂))/nu(t₂)` with `∫ chi * b0 / nu`
    have hsplit : cf.B s₁ - cf.B s₂ =
        b0 t₁ * ((lv.nu F t₁)⁻¹ - (lv.nu F t₂)⁻¹) + (b0 t₁ - b0 t₂) / lv.nu F t₂ := by
      dsimp [cf]; ring
    have hsub12_last : Icc t₁ t₂ ⊆ lv.lastInterval τ :=
      (Icc_subset_Icc ht1_mem.1 ht2_mem.2).trans hs_sub_last
    have hcont_base : ContinuousOn (fun u => Frame.chi M F u * b0 u / lv.nu F u) (Icc t₁ t₂) :=
      ((hchi_cont.mono (hsub12_last.trans hlast_sub)).mul (hb0_cont.mono hsub12_last)).div
        (hnu_cont.mono (hsub12_last.trans hlast_sub))
        (fun u hu => (hnu_pos u (hlast_sub (hsub12_last hu))).ne')
    have hcont_t1 : ContinuousOn (fun u => b0 t₁ * (Frame.chi M F u / lv.nu F u)) (Icc t₁ t₂) :=
      continuousOn_const.mul ((hchi_cont.mono (hsub12_last.trans hlast_sub)).div
        (hnu_cont.mono (hsub12_last.trans hlast_sub))
        (fun u hu => (hnu_pos u (hlast_sub (hsub12_last hu))).ne'))
    have hl_big_b : 8 * K.C / K.c ^ 2 + 4 * K.C * τ / K.c + 1 ≤ lv.l :=
      hL0_parts.2.2.2.2.2.1.trans hl_ge
    have hb0_ratio : ∀ u ∈ Icc t₁ t₂, (1 / 2) * b0 u ≤ b0 t₁ ∧ b0 t₁ ≤ (3 / 2) * b0 u := by
      intro u hu
      have h1' : |b0 t₁ - b0 u| ≤ K.C * lv.Hp ^ 2 / lv.l ^ 22 * |t₁ - u| :=
        hO.b0_lip t₁ (hs_sub_last ht1_mem) u (hsub12_last hu)
      have h2' : |t₁ - u| ≤ τ * lv.l ^ 12 / lv.Hp := by
        have ht1' := hs_sub_last ht1_mem
        have hu' := hsub12_last hu
        rw [abs_le]; constructor <;> linarith [ht1'.1, ht1'.2, hu'.1, hu'.2]
      have h3' : |b0 t₁ - b0 u| ≤ (K.C * τ / lv.l ^ 10) * lv.Hp := by
        calc |b0 t₁ - b0 u| ≤ K.C * lv.Hp ^ 2 / lv.l ^ 22 * (τ * lv.l ^ 12 / lv.Hp) :=
              h1'.trans (mul_le_mul_of_nonneg_left h2' (by positivity))
          _ = (K.C * τ / lv.l ^ 10) * lv.Hp := by field_simp
      have h4' : K.C * τ / lv.l ^ 10 ≤ K.c / 4 := by
        have hl10 : lv.l ≤ lv.l ^ 10 := by
          calc lv.l = lv.l ^ 1 := (pow_one _).symm
            _ ≤ lv.l ^ 10 := pow_le_pow_right₀ hl1_le (by norm_num)
        have hpos8 : 0 < 8 * K.C / K.c ^ 2 := by positivity
        have hlt : 4 * K.C * τ / K.c ≤ lv.l := by linarith only [hl_big_b, hpos8]
        rw [div_le_iff₀ hKc] at hlt
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hlt, hl10, hKc]
      have hbu := (hb0_bd u (hsub12_last hu)).1
      have h5' : |b0 t₁ - b0 u| ≤ (1 / 2) * b0 u := by nlinarith only [h3', h4', hbu, hHppos]
      have h6' := abs_sub_le_iff.mp h5'
      constructor <;> linarith only [h6'.1, h6'.2]
    have herr : |(b0 t₁ - b0 t₂) / lv.nu F t₂| ≤
        (1 / 4) * ∫ u in t₁..t₂, Frame.chi M F u * b0 u / lv.nu F u := by
      have hnu2 := hnu_pos t₂ (hs_sub ht2_mem)
      rw [abs_div, abs_of_pos hnu2]
      have hlip := hO.b0_lip t₁ (hs_sub_last ht1_mem) t₂ (hs_sub_last ht2_mem)
      rw [abs_of_nonpos (sub_nonpos.mpr ht12), neg_sub] at hlip
      have hconst : (K.C * lv.Hp ^ 2 / lv.l ^ 22 * (t₂ - t₁)) / lv.nu F t₂ =
          ∫ _ in t₁..t₂, (K.C * lv.Hp ^ 2 / lv.l ^ 22) / lv.nu F t₂ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      calc |b0 t₁ - b0 t₂| / lv.nu F t₂
          ≤ (K.C * lv.Hp ^ 2 / lv.l ^ 22 * (t₂ - t₁)) / lv.nu F t₂ :=
            div_le_div_of_nonneg_right hlip hnu2.le
        _ = ∫ _ in t₁..t₂, (K.C * lv.Hp ^ 2 / lv.l ^ 22) / lv.nu F t₂ := hconst
        _ ≤ ∫ u in t₁..t₂, (1 / 4) * (Frame.chi M F u * b0 u / lv.nu F u) := by
            apply intervalIntegral.integral_mono_on ht12 intervalIntegrable_const
              ((continuousOn_const.mul hcont_base).intervalIntegrable_of_Icc ht12)
            intro u hu
            have hnu_u := hnu_pos u (hlast_sub (hsub12_last hu))
            have hnu_le : lv.nu F u ≤ lv.nu F t₂ := by
              unfold Level.nu
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (hg_last_mono.monotoneOn (hsub12_last hu) (hs_sub_last ht2_mem) hu.2) hHpos.le) hR_pos.le
            have hchi_u := (hO.chi_bd u (hsub12_last hu)).1
            have hb_u := (hb0_bd u (hsub12_last hu)).1
            have hl11 : lv.l ≤ lv.l ^ 11 := by
              calc lv.l = lv.l ^ 1 := (pow_one _).symm
                _ ≤ lv.l ^ 11 := pow_le_pow_right₀ hl1_le (by norm_num)
            have hK : 8 * K.C / K.c ^ 2 ≤ lv.l ^ 11 := by
              have : 8 * K.C / K.c ^ 2 ≤ lv.l := by linarith [show 0 < 4 * K.C * τ / K.c by positivity]
              linarith
            have hnum : K.C * lv.Hp ^ 2 / lv.l ^ 22 ≤ (1 / 4) * (Frame.chi M F u * b0 u) := by
              have h1' : K.C / lv.l ^ 11 ≤ K.c ^ 2 / 8 := by
                rw [div_le_iff₀ (by positivity)] at hK
                rw [div_le_div_iff₀ (by positivity) (by norm_num)]
                linarith
              have h2' : (1 / 4) * ((K.c * lv.Hp / lv.l ^ 11) * ((K.c / 2) * lv.Hp)) =
                  (K.c ^ 2 / 8) * (lv.Hp ^ 2 / lv.l ^ 11) := by ring
              have h3' : K.C * lv.Hp ^ 2 / lv.l ^ 22 = (K.C / lv.l ^ 11) * (lv.Hp ^ 2 / lv.l ^ 11) := by
                ring
              rw [h3']
              calc (K.C / lv.l ^ 11) * (lv.Hp ^ 2 / lv.l ^ 11)
                  ≤ (K.c ^ 2 / 8) * (lv.Hp ^ 2 / lv.l ^ 11) :=
                    mul_le_mul_of_nonneg_right h1' (by positivity)
                _ = (1 / 4) * ((K.c * lv.Hp / lv.l ^ 11) * ((K.c / 2) * lv.Hp)) := h2'.symm
                _ ≤ (1 / 4) * (Frame.chi M F u * b0 u) := by
                    apply mul_le_mul_of_nonneg_left _ (by norm_num)
                    exact mul_le_mul hchi_u hb_u (by positivity) (le_trans (by positivity) hchi_u)
            calc (K.C * lv.Hp ^ 2 / lv.l ^ 22) / lv.nu F t₂
                ≤ (K.C * lv.Hp ^ 2 / lv.l ^ 22) / lv.nu F u :=
                  div_le_div_of_nonneg_left (by positivity) hnu_u hnu_le
              _ ≤ ((1 / 4) * (Frame.chi M F u * b0 u)) / lv.nu F u :=
                  div_le_div_of_nonneg_right hnum hnu_u.le
              _ = (1 / 4) * (Frame.chi M F u * b0 u / lv.nu F u) := by ring
        _ = (1 / 4) * ∫ u in t₁..t₂, Frame.chi M F u * b0 u / lv.nu F u :=
            intervalIntegral.integral_const_mul _ _
    have hmain_low : (1 / 2) * (∫ u in t₁..t₂, Frame.chi M F u * b0 u / lv.nu F u) ≤
        b0 t₁ * ((lv.nu F t₁)⁻¹ - (lv.nu F t₂)⁻¹) := by
      rw [hinv_nu, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on ht12
        ((continuousOn_const.mul hcont_base).intervalIntegrable_of_Icc ht12)
        (hcont_t1.intervalIntegrable_of_Icc ht12)
      intro u hu
      have hchi_u : 0 ≤ Frame.chi M F u := le_trans (by positivity) (hO.chi_bd u (hsub12_last hu)).1
      have hnu_u := hnu_pos u (hlast_sub (hsub12_last hu))
      have hbr := (hb0_ratio u hu).1
      calc (1 / 2) * (Frame.chi M F u * b0 u / lv.nu F u)
          = ((1 / 2) * b0 u) * (Frame.chi M F u / lv.nu F u) := by ring
        _ ≤ b0 t₁ * (Frame.chi M F u / lv.nu F u) :=
            mul_le_mul_of_nonneg_right hbr (div_nonneg hchi_u hnu_u.le)
    have hmain_upp : b0 t₁ * ((lv.nu F t₁)⁻¹ - (lv.nu F t₂)⁻¹) ≤
        (3 / 2) * (∫ u in t₁..t₂, Frame.chi M F u * b0 u / lv.nu F u) := by
      rw [hinv_nu, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on ht12
        (hcont_t1.intervalIntegrable_of_Icc ht12)
        ((continuousOn_const.mul hcont_base).intervalIntegrable_of_Icc ht12)
      intro u hu
      have hchi_u : 0 ≤ Frame.chi M F u := le_trans (by positivity) (hO.chi_bd u (hsub12_last hu)).1
      have hnu_u := hnu_pos u (hlast_sub (hsub12_last hu))
      have hbr := (hb0_ratio u hu).2
      calc b0 t₁ * (Frame.chi M F u / lv.nu F u)
          ≤ ((3 / 2) * b0 u) * (Frame.chi M F u / lv.nu F u) :=
            mul_le_mul_of_nonneg_right hbr (div_nonneg hchi_u hnu_u.le)
        _ = (3 / 2) * (Frame.chi M F u * b0 u / lv.nu F u) := by ring
    have hint_nn : 0 ≤ ∫ u in t₁..t₂, Frame.chi M F u * b0 u / lv.nu F u := by
      apply intervalIntegral.integral_nonneg ht12
      intro u hu
      have hchi_u : 0 ≤ Frame.chi M F u := le_trans (by positivity) (hO.chi_bd u (hsub12_last hu)).1
      have hb_u : 0 ≤ b0 u := le_trans (by positivity) (hb0_bd u (hsub12_last hu)).1
      have hnu_u := hnu_pos u (hlast_sub (hsub12_last hu))
      positivity
    have hcr_le : cr ≤ 1 / 8 := le_min_iff.mp le_rfl |>.1
    have hCr_ge : 2 ≤ Cr := le_trans (le_max_left _ _) (le_max_left _ _)
    have herr_abs := abs_le.mp herr
    rw [hcov, hsplit]
    constructor <;> nlinarith only [hmain_low, hmain_upp, herr_abs.1, herr_abs.2, hint_nn, hcr_le, hCr_ge]
  -- Compare `s0 < -lv.S lamf` and produce `te`
  have hs0_lt_se : s0 < lv.se lamf := by
    unfold Level.se Level.S Level.h
    have hlogQ : log lv.Q = log lv.L ^ 2 := by rw [hQ_eq, log_exp]
    rw [hlogQ]
    have hlog_le : log lv.L ≤ lv.L := by linarith only [Real.log_le_sub_one_of_pos hLpos]
    have hS_le : (log lv.L ^ 2) ^ 2 / (lamf / lv.L ^ 12) ≤ lv.L ^ 16 / W.c := by
      have h1' : (log lv.L ^ 2) ^ 2 ≤ lv.L ^ 4 := by
        calc (log lv.L ^ 2) ^ 2 = log lv.L ^ 4 := by ring
          _ ≤ lv.L ^ 4 := pow_le_pow_left₀ (log_nonneg hL1_le) hlog_le 4
      have h2' : (log lv.L ^ 2) ^ 2 / (lamf / lv.L ^ 12) = (log lv.L ^ 2) ^ 2 * lv.L ^ 12 / lamf := by
        field_simp
      rw [h2']
      calc (log lv.L ^ 2) ^ 2 * lv.L ^ 12 / lamf
          ≤ lv.L ^ 4 * lv.L ^ 12 / W.c :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1' (by positivity)) hWc hlam1
        _ = lv.L ^ 16 / W.c := by ring
    have hL16 : lv.L ^ 16 ≤ (cr * W.c / 2) * lv.Q := by
      have hge : exp (|(16 : ℝ)| + |log (cr * W.c / 2)| + 1) ≤ lv.L := by
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
        exact hL0_parts.2.2.2.1.trans hL_ge
      have h1' := rpow_le_mul_exp_log_sq (by positivity) hge
      rw [← hQ_eq] at h1'
      have hpow : lv.L ^ (16 : ℝ) = lv.L ^ (16 : ℕ) := by simp
      rwa [hpow] at h1'
    have hl11_ge : 1 ≤ lv.l ^ 11 := one_le_pow₀ hl1_le
    have hcr_s0 : cr * lv.Q * lv.l ^ 11 ≤ -s0 := by
      have hcr_le : cr ≤ c_s0 :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have h1' := hs0_bounds.1
      have hposQ : 0 < lv.Q * lv.l ^ 11 := mul_pos hQpos (pow_pos hlpos 11)
      nlinarith only [hcr_le, h1', hposQ]
    have hstrict : lv.L ^ 16 / W.c < cr * lv.Q * lv.l ^ 11 := by
      have h1' : lv.L ^ 16 / W.c ≤ (cr / 2) * lv.Q := by
        rw [div_le_iff₀ hWc]; linarith only [hL16]
      have hposcQ : 0 < cr * lv.Q := mul_pos hcr hQpos
      nlinarith only [h1', hl11_ge, hposcQ]
    linarith only [hS_le, hcr_s0, hstrict]
  have hS_pos : 0 < lv.S lamf := by
    unfold Level.S Level.h
    have hlogL : 0 < log lv.L := log_pos (by linarith only [h12, hL_ge, one_le_exp (by norm_num : (0 : ℝ) ≤ 12), exp_pos (12 : ℝ), Real.add_one_lt_exp (by norm_num : (12 : ℝ) ≠ 0)])
    have hlogQ : log lv.Q = log lv.L ^ 2 := by rw [hQ_eq, log_exp]
    rw [hlogQ]; positivity
  set te := tOf (-lv.S lamf)
  have hse_mem : -lv.S lamf ∈ Icc s0 0 := ⟨hs0_lt_se.le, by linarith⟩
  have hte_mem : te ∈ Icc t0 lv.T := htOf_maps hse_mem
  have hte_eq : lv.s F te = -lv.S lamf := htOf_right (-lv.S lamf) hse_mem
  have hte_gt : t0 < te := by
    rcases eq_or_lt_of_le hte_mem.1 with h | h
    · rw [← h] at hte_eq; unfold Level.se at hs0_lt_se; linarith
    · exact h
  have hte_lt : te < lv.T := by
    rcases eq_or_lt_of_le hte_mem.2 with h | h
    · rw [h, hs_T] at hte_eq; linarith
    · exact h
  -- Assemble `cf.OK cr Cr lv lamf`
  have hcf_OK : cf.OK cr Cr lv lamf :=
    { s0_lower := by
        have hcr_le : cr ≤ c_s0 :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
        nlinarith only [hcr_le, hs0_bounds.1, mul_pos hQpos (pow_pos hlpos 11)]
      s0_upper := by
        have hCr_ge : C_s0 ≤ Cr :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        nlinarith only [hCr_ge, hs0_bounds.2, mul_pos hQpos (pow_pos hlpos 11)]
      lam_s0 := hlam_s0
      lam_0 := hlam_0
      lam_deriv := hcf_lam_deriv
      eta_cont := hcf_eta_cont
      eta_bd := fun s hs => by
        have h := hcf_eta_bd s hs
        have hcr_le : cr ≤ c_eta := le_trans (min_le_right _ _) (min_le_left _ _)
        have hCr_ge : C_eta ≤ Cr := le_trans (le_max_left _ _) (le_max_right _ _)
        have hsq : 0 ≤ √(cf.lam s) / (lv.Q * lv.l ^ 11) := by positivity
        constructor
        · calc cr * √(cf.lam s) / (lv.Q * lv.l ^ 11) = cr * (√(cf.lam s) / (lv.Q * lv.l ^ 11)) := by ring
            _ ≤ c_eta * (√(cf.lam s) / (lv.Q * lv.l ^ 11)) := mul_le_mul_of_nonneg_right hcr_le hsq
            _ = c_eta * √(cf.lam s) / (lv.Q * lv.l ^ 11) := by ring
            _ ≤ cf.eta s := h.1
        · calc cf.eta s ≤ C_eta * √(cf.lam s) / (lv.Q * lv.l ^ 11) := h.2
            _ = C_eta * (√(cf.lam s) / (lv.Q * lv.l ^ 11)) := by ring
            _ ≤ Cr * (√(cf.lam s) / (lv.Q * lv.l ^ 11)) := mul_le_mul_of_nonneg_right hCr_ge hsq
            _ = Cr * √(cf.lam s) / (lv.Q * lv.l ^ 11) := by ring
      B_cont := hcf_B_cont
      B_bd := fun s hs => by
        have h := hcf_B_bd s hs
        have hcr_le : cr ≤ c_B :=
          le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
        have hCr_ge : C_B ≤ Cr :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have hsq : 0 ≤ √(cf.lam s) / lv.Q := by positivity
        constructor
        · calc cr * √(cf.lam s) / lv.Q = cr * (√(cf.lam s) / lv.Q) := by ring
            _ ≤ c_B * (√(cf.lam s) / lv.Q) := mul_le_mul_of_nonneg_right hcr_le hsq
            _ = c_B * √(cf.lam s) / lv.Q := by ring
            _ ≤ cf.B s := h.1
        · calc cf.B s ≤ C_B * √(cf.lam s) / lv.Q := h.2
            _ = C_B * (√(cf.lam s) / lv.Q) := by ring
            _ ≤ Cr * (√(cf.lam s) / lv.Q) := mul_le_mul_of_nonneg_right hCr_ge hsq
            _ = Cr * √(cf.lam s) / lv.Q := by ring
      B_decr := hcf_B_decr
      Bhat_cont := hcf_Bhat_cont
      Bhat_close := hcf_Bhat_close }
  exact ⟨t0, ht0_mem, ht0_pos, ht0_lt, ht0_eq, ht0_uniq, htinyself, hs_mono, hs0_lt_se,
    ⟨te, hte_gt, hte_lt, hte_eq⟩, cf, hcf_OK, rfl, fun t ht => by
      have hleft := htOf_left t ht
      simp only [cf, hleft, true_and]⟩

/-- **(e:freeze)** (lines 393–398): on a terminal interval of length at most `L^{C₁}`,
`|λ - λ_f| + η λ + |B̂| + |B| ≤ L^{C₂}/Q`, and `∫_𝓘 η ≤ C₂ log Q`, `|𝓘| ≤ Q²` (lines 1626–1629). -/
theorem Coeffs.freeze (c C lamlo lamhi : ℝ) (hc : 0 < c) (hlo : 0 < lamlo) (C₁ : ℝ) :
    ∃ C₂ L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (cf : Coeffs), L₀ ≤ lv.L → LevelOK lv →
      lamlo ≤ lamf → lamf ≤ lamhi → cf.OK c C lv lamf →
      (∀ s ∈ Icc cf.s0 0, -(lv.L ^ C₁) ≤ s →
        |cf.lam s - lamf| + cf.eta s * cf.lam s + |cf.Bhat s| + |cf.B s| ≤ lv.L ^ C₂ / lv.Q) ∧
      (∫ s in cf.s0..0, cf.eta s) ≤ C₂ * log lv.Q ∧ -cf.s0 ≤ lv.Q ^ 2 ∧
      cf.s0 < lv.se lamf - lv.L ^ C₁ := by
  set M₁ := max C₁ 0
  set C₂ := max (M₁ + 1) 3001
  set lhi := max lamlo lamhi
  have hlhi : 0 < lhi := lt_of_lt_of_le hlo (le_max_left _ _)
  set Cpos := max C 1
  have hCpos : 0 < Cpos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K_sum := 16 * Cpos * lhi * √lhi + 4 * Cpos * √lhi + 1
  obtain ⟨L_exp, hLexp1, hLexp⟩ := log_sq_add_le_rpow 1 0 (1 / 2) (2 / 25)
    (by norm_num) (by norm_num)
  set L₀ := max (max L_exp (exp 2))
    (max (exp (|M₁| + |log (1 / (Cpos * √lhi))| + 1))
      (max (exp (|(44 / 5 : ℝ)| + |log (1 / Cpos)| + 1))
        (max (exp (|(max 16 M₁ : ℝ)| + |log (c / (2 * (1 / lamlo + 1)))| + 1))
          (max K_sum (exp (√(max 1 (-log lamlo)) + 1))))))
  refine ⟨C₂, L₀, fun lv lamf cf hL hOK hlam1 hlam2 hcf => ?_⟩
  have hL0_parts : L_exp ≤ lv.L ∧ exp 2 ≤ lv.L ∧
      exp (|M₁| + |log (1 / (Cpos * √lhi))| + 1) ≤ lv.L ∧
      exp (|(44 / 5 : ℝ)| + |log (1 / Cpos)| + 1) ≤ lv.L ∧
      exp (|(max 16 M₁ : ℝ)| + |log (c / (2 * (1 / lamlo + 1)))| + 1) ≤ lv.L ∧
      K_sum ≤ lv.L ∧ exp (√(max 1 (-log lamlo)) + 1) ≤ lv.L := by
    simp only [L₀, max_le_iff] at hL
    exact ⟨hL.1.1, hL.1.2, hL.2.1, hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2⟩
  have hL_exp : L_exp ≤ lv.L := hL0_parts.1
  have hL_e2 : exp 2 ≤ lv.L := hL0_parts.2.1
  have hL1 : 1 ≤ lv.L := le_trans (one_le_exp (by norm_num)) hL_e2
  have hLpos : 0 < lv.L := by linarith
  have hQ_eq : lv.Q = exp (log lv.L ^ 2) := hOK.Q_eq
  have hl_eq : lv.l = lv.L ^ (4 / 5 : ℝ) := hOK.l_eq
  have hQpos : 0 < lv.Q := by rw [hQ_eq]; exact exp_pos _
  have hl1 : 1 ≤ lv.l := by rw [hl_eq]; exact Real.one_le_rpow hL1 (by norm_num)
  have hlpos : 0 < lv.l := by linarith
  have hlampos : 0 < lamf := lt_of_lt_of_le hlo hlam1
  have hlam_lhi : lamf ≤ lhi := le_trans hlam2 (le_max_right _ _)
  have hC_le : C ≤ Cpos := le_max_left _ _
  have hs0_neg : cf.s0 < 0 := by
    have : 0 < c * lv.Q * lv.l ^ 11 := by positivity
    linarith [hcf.s0_lower]
  -- Exact integrating factor: `cf.lam s * exp (∫ u in cf.s0..s, cf.eta u)` is constant on `[s0, 0]`
  have hφ_deriv : ∀ s ∈ Icc cf.s0 0,
      HasDerivWithinAt (fun u => cf.lam u * exp (∫ x in cf.s0..u, cf.eta x)) 0 (Icc cf.s0 0) s := by
    intro s hs
    have hI := integral_hasDerivWithinAt_Icc hs0_neg hcf.eta_cont hs
    have hE := hI.exp
    have hP := (hcf.lam_deriv s hs).mul hE
    convert hP using 1
    ring
  have hφ_const := eq_const_on_Icc hs0_neg.le hφ_deriv
  have hlam_formula : ∀ s ∈ Icc cf.s0 0,
      cf.lam s = lamf * exp (∫ x in s..0, cf.eta x) := by
    intro s hs
    have h0 := hφ_const 0 (right_mem_Icc.mpr hs0_neg.le)
    have hs' := hφ_const s hs
    rw [hcf.lam_0] at h0
    have h1' : IntervalIntegrable cf.eta volume cf.s0 s :=
      (hcf.eta_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have h2' : IntervalIntegrable cf.eta volume s 0 :=
      (hcf.eta_cont.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1' h2'
    have h3' : cf.lam s * exp (∫ x in cf.s0..s, cf.eta x) =
        lamf * exp (∫ x in cf.s0..s, cf.eta x) * exp (∫ x in s..0, cf.eta x) := by
      rw [hs', ← h0, ← hadd, exp_add, mul_assoc]
    have hexp_ne : exp (∫ x in cf.s0..s, cf.eta x) ≠ 0 := (exp_pos _).ne'
    have h4' : cf.lam s * exp (∫ x in cf.s0..s, cf.eta x) =
        (lamf * exp (∫ x in s..0, cf.eta x)) * exp (∫ x in cf.s0..s, cf.eta x) := by linarith
    exact mul_right_cancel₀ hexp_ne h4'
  have hlam_pos : ∀ s ∈ Icc cf.s0 0, 0 < cf.lam s := fun s hs => by
    rw [hlam_formula s hs]; positivity
  have hlam_ge : ∀ s ∈ Icc cf.s0 0, lamf ≤ cf.lam s := fun s hs => by
    rw [hlam_formula s hs]
    have hint_nn : 0 ≤ ∫ x in s..0, cf.eta x := by
      apply intervalIntegral.integral_nonneg hs.2
      intro u hu
      exact le_trans (by positivity) (hcf.eta_bd u ⟨hs.1.trans hu.1, hu.2⟩).1
    calc lamf = lamf * 1 := (mul_one _).symm
      _ ≤ lamf * exp (∫ x in s..0, cf.eta x) :=
          mul_le_mul_of_nonneg_left (one_le_exp hint_nn) hlampos.le
  -- (2) `∫_{s0}^0 eta ≤ C₂ * log Q`
  have hint_eta : (∫ x in cf.s0..0, cf.eta x) ≤ C₂ * log lv.Q := by
    have h0 := hlam_formula cf.s0 (left_mem_Icc.mpr hs0_neg.le)
    rw [hcf.lam_s0] at h0
    have hexp_eq : exp (∫ x in cf.s0..0, cf.eta x) = lv.Q ^ 3000 / lamf := by
      rw [eq_div_iff hlampos.ne']; linarith
    have hlog_eq : (∫ x in cf.s0..0, cf.eta x) = 3000 * log lv.Q - log lamf := by
      have := congrArg log hexp_eq
      rw [log_exp, log_div (by positivity) hlampos.ne', log_pow] at this
      simpa using this
    rw [hlog_eq]
    have hlogQ_ge : -log lamlo ≤ log lv.Q := by
      have hge : exp (√(max 1 (-log lamlo)) + 1) ≤ lv.L := hL0_parts.2.2.2.2.2.2
      have hlogL : √(max 1 (-log lamlo)) ≤ log lv.L := by
        have := log_le_log (exp_pos _) hge
        rw [log_exp] at this; linarith
      rw [hQ_eq, log_exp]
      calc -log lamlo ≤ max 1 (-log lamlo) := le_max_right _ _
        _ = √(max 1 (-log lamlo)) ^ 2 := (sq_sqrt (by positivity)).symm
        _ ≤ log lv.L ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) hlogL 2
    have hlog_lam : log lamlo ≤ log lamf := log_le_log hlo hlam1
    have hlogQ_nn : 0 ≤ log lv.Q := by rw [hQ_eq, log_exp]; positivity
    have hC2_ge : (3001 : ℝ) ≤ C₂ := le_max_right _ _
    nlinarith
  -- (3) `-cf.s0 ≤ lv.Q ^ 2`
  have hs0_Q2 : -cf.s0 ≤ lv.Q ^ 2 := by
    have hL_pow : lv.L ^ (44 / 5 : ℝ) ≤ (1 / Cpos) * lv.Q := by
      rw [hQ_eq]
      exact rpow_le_mul_exp_log_sq (by positivity) hL0_parts.2.2.2.1
    have hl11 : lv.l ^ 11 = lv.L ^ (44 / 5 : ℝ) := by
      rw [hl_eq, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
    have hC_l11 : C * lv.l ^ 11 ≤ lv.Q := by
      calc C * lv.l ^ 11 ≤ Cpos * lv.L ^ (44 / 5 : ℝ) := by
            rw [hl11]; exact mul_le_mul_of_nonneg_right hC_le (Real.rpow_pos_of_pos hLpos _).le
        _ ≤ Cpos * ((1 / Cpos) * lv.Q) := mul_le_mul_of_nonneg_left hL_pow hCpos.le
        _ = lv.Q := by field_simp
    calc -cf.s0 ≤ C * lv.Q * lv.l ^ 11 := hcf.s0_upper
      _ = lv.Q * (C * lv.l ^ 11) := by ring
      _ ≤ lv.Q * lv.Q := mul_le_mul_of_nonneg_left hC_l11 hQpos.le
      _ = lv.Q ^ 2 := by ring
  -- (4) `cf.s0 < lv.se lamf - lv.L ^ C₁`
  have hs0_se : cf.s0 < lv.se lamf - lv.L ^ C₁ := by
    unfold Level.se Level.S Level.h
    have hlogQ : log lv.Q = log lv.L ^ 2 := by rw [hQ_eq, log_exp]
    rw [hlogQ]
    have hlog_le : log lv.L ≤ lv.L := by linarith [Real.log_le_sub_one_of_pos hLpos]
    have hS_le : (log lv.L ^ 2) ^ 2 / (lamf / lv.L ^ 12) ≤ lv.L ^ (16 : ℝ) / lamlo := by
      have h1' : (log lv.L ^ 2) ^ 2 ≤ lv.L ^ 4 := by
        calc (log lv.L ^ 2) ^ 2 = log lv.L ^ 4 := by ring
          _ ≤ lv.L ^ 4 := pow_le_pow_left₀ (log_nonneg hL1) hlog_le 4
      have h2' : (log lv.L ^ 2) ^ 2 / (lamf / lv.L ^ 12) = (log lv.L ^ 2) ^ 2 * lv.L ^ 12 / lamf := by
        field_simp
      rw [h2', show lv.L ^ (16 : ℝ) = lv.L ^ (16 : ℕ) from by simp]
      calc (log lv.L ^ 2) ^ 2 * lv.L ^ 12 / lamf
          ≤ lv.L ^ 4 * lv.L ^ 12 / lamlo :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1' (by positivity)) hlo hlam1
        _ = lv.L ^ 16 / lamlo := by ring
    have hL16 : lv.L ^ (16 : ℝ) ≤ lv.L ^ (max 16 M₁ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have hLC1 : lv.L ^ C₁ ≤ lv.L ^ (max 16 M₁ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_trans (le_max_left _ _) (le_max_right _ _))
    have hLbig : lv.L ^ (max 16 M₁ : ℝ) ≤ (c / (2 * (1 / lamlo + 1))) * lv.Q := by
      rw [hQ_eq]
      exact rpow_le_mul_exp_log_sq (by positivity) hL0_parts.2.2.2.2.1
    have htot : (log lv.L ^ 2) ^ 2 / (lamf / lv.L ^ 12) + lv.L ^ C₁ < c * lv.Q * lv.l ^ 11 := by
      have h1' : (log lv.L ^ 2) ^ 2 / (lamf / lv.L ^ 12) + lv.L ^ C₁ ≤
          (1 / lamlo + 1) * lv.L ^ (max 16 M₁ : ℝ) := by
        have : lv.L ^ (16 : ℝ) / lamlo ≤ (1 / lamlo) * lv.L ^ (max 16 M₁ : ℝ) := by
          rw [one_div, ← div_eq_inv_mul]
          exact div_le_div_of_nonneg_right hL16 hlo.le
        linarith
      have h2' : (1 / lamlo + 1) * lv.L ^ (max 16 M₁ : ℝ) ≤ (c / 2) * lv.Q := by
        calc (1 / lamlo + 1) * lv.L ^ (max 16 M₁ : ℝ)
            ≤ (1 / lamlo + 1) * ((c / (2 * (1 / lamlo + 1))) * lv.Q) :=
              mul_le_mul_of_nonneg_left hLbig (by positivity)
          _ = (c / 2) * lv.Q := by field_simp
      have hl11 : 1 ≤ lv.l ^ 11 := one_le_pow₀ hl1
      nlinarith [mul_pos hc hQpos]
    linarith [hcf.s0_lower]
  -- (1) Terminal interval freezing bound
  have hfreeze : ∀ s ∈ Icc cf.s0 0, -(lv.L ^ C₁) ≤ s →
      |cf.lam s - lamf| + cf.eta s * cf.lam s + |cf.Bhat s| + |cf.B s| ≤ lv.L ^ C₂ / lv.Q := by
    intro s hs hs_ge
    -- First show `cf.lam u ≤ 4 * lhi` for all `u ∈ Icc s 0` using `d/du (1 / √(cf.lam u))`
    have hlam_cont : ContinuousOn cf.lam (Icc cf.s0 0) :=
      fun u hu => (hcf.lam_deriv u hu).continuousWithinAt
    have hinv_d : ∀ u ∈ Icc cf.s0 0,
        HasDerivWithinAt (fun x => (√(cf.lam x))⁻¹) (cf.eta u / (2 * √(cf.lam u)))
          (Icc cf.s0 0) u := by
      intro u hu
      have hlp := hlam_pos u hu
      have hsq := sqrt_pos.mpr hlp
      have h := ((hcf.lam_deriv u hu).sqrt hlp.ne').inv hsq.ne'
      convert h using 1
      have hsq2 : √(cf.lam u) ^ 2 = cf.lam u := sq_sqrt hlp.le
      rw [hsq2]
      field_simp
    have hinv_c : ContinuousOn (fun u => cf.eta u / (2 * √(cf.lam u))) (Icc cf.s0 0) :=
      hcf.eta_cont.div (continuousOn_const.mul hlam_cont.sqrt)
        (fun u hu => by positivity [sqrt_pos.mpr (hlam_pos u hu)])
    have hLM1 : lv.L ^ M₁ ≤ (1 / (Cpos * √lhi)) * lv.Q := by
      rw [hQ_eq]
      exact rpow_le_mul_exp_log_sq (by positivity) hL0_parts.2.2.1
    have hlam_upp : ∀ u ∈ Icc s 0, cf.lam u ≤ 4 * lhi := by
      intro u hu
      have hu_mem : u ∈ Icc cf.s0 0 := ⟨hs.1.trans hu.1, hu.2⟩
      have hsub : Icc u 0 ⊆ Icc cf.s0 0 := Icc_subset_Icc hu_mem.1 le_rfl
      have hint := integral_eq_sub_on_Icc hu.2 (fun x hx => (hinv_d x (hsub hx)).mono hsub)
        (hinv_c.mono hsub)
      rw [hcf.lam_0] at hint
      have hupp : (∫ x in u..0, cf.eta x / (2 * √(cf.lam x))) ≤
          ∫ _ in u..0, Cpos / (2 * lv.Q * lv.l ^ 11) := by
        apply intervalIntegral.integral_mono_on hu.2
          ((hinv_c.mono hsub).intervalIntegrable_of_Icc hu.2) intervalIntegrable_const
        intro x hx
        have hsq := sqrt_pos.mpr (hlam_pos x (hsub hx))
        have h1' := (hcf.eta_bd x (hsub hx)).2
        have h2' : cf.eta x ≤ Cpos * √(cf.lam x) / (lv.Q * lv.l ^ 11) :=
          h1'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le hsq.le) (by positivity))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [le_div_iff₀ (by positivity)] at h2'
        nlinarith
      rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hupp
      have hnegu : -u ≤ lv.L ^ M₁ := by
        calc -u ≤ -s := by linarith [hu.1]
          _ ≤ lv.L ^ C₁ := by linarith
          _ ≤ lv.L ^ M₁ := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
      have hdrop : (√lamf)⁻¹ - (√(cf.lam u))⁻¹ ≤ (2 * √lhi)⁻¹ := by
        have h1' : (-u) * (Cpos / (2 * lv.Q * lv.l ^ 11)) ≤ (2 * √lhi)⁻¹ := by
          have hl11 : 1 ≤ lv.l ^ 11 := one_le_pow₀ hl1
          calc (-u) * (Cpos / (2 * lv.Q * lv.l ^ 11))
              ≤ lv.L ^ M₁ * (Cpos / (2 * lv.Q * 1)) := by
                apply mul_le_mul hnegu _ (by positivity) (Real.rpow_pos_of_pos hLpos _).le
                exact div_le_div_of_nonneg_left hCpos.le (by positivity)
                  (mul_le_mul_of_nonneg_left hl11 (by positivity))
            _ ≤ ((1 / (Cpos * √lhi)) * lv.Q) * (Cpos / (2 * lv.Q * 1)) :=
                mul_le_mul_of_nonneg_right hLM1 (by positivity)
            _ = (2 * √lhi)⁻¹ := by field_simp
        linarith
      have hge_inv : (2 * √lhi)⁻¹ ≤ (√(cf.lam u))⁻¹ := by
        have h1' : (√lhi)⁻¹ ≤ (√lamf)⁻¹ := inv_anti₀ (sqrt_pos.mpr hlampos) (sqrt_le_sqrt hlam_lhi)
        have h2' : (√lhi)⁻¹ = 2 * (2 * √lhi)⁻¹ := by field_simp
        linarith
      have hsq_le : √(cf.lam u) ≤ 2 * √lhi := by
        rwa [inv_le_inv₀ (by positivity) (sqrt_pos.mpr (hlam_pos u hu_mem))] at hge_inv
      calc cf.lam u = √(cf.lam u) ^ 2 := (sq_sqrt (hlam_pos u hu_mem).le).symm
        _ ≤ (2 * √lhi) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) hsq_le 2
        _ = 4 * lhi := by rw [mul_pow, sq_sqrt hlhi.le]; ring
    -- Bound each of the 4 terms
    have hterm_eta : ∀ u ∈ Icc s 0, cf.eta u * cf.lam u ≤ 8 * Cpos * lhi * √lhi / lv.Q := by
      intro u hu
      have hu_mem : u ∈ Icc cf.s0 0 := ⟨hs.1.trans hu.1, hu.2⟩
      have hlu := hlam_upp u hu
      have hsq_u : √(cf.lam u) ≤ 2 * √lhi := by
        calc √(cf.lam u) ≤ √(4 * lhi) := sqrt_le_sqrt hlu
          _ = 2 * √lhi := by rw [sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by norm_num]
      have heta_u : cf.eta u ≤ Cpos * (2 * √lhi) / lv.Q := by
        have h1' := (hcf.eta_bd u hu_mem).2
        have hl11 : 1 ≤ lv.l ^ 11 := one_le_pow₀ hl1
        calc cf.eta u ≤ Cpos * √(cf.lam u) / (lv.Q * lv.l ^ 11) :=
              h1'.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (sqrt_nonneg _)) (by positivity))
          _ ≤ Cpos * (2 * √lhi) / (lv.Q * 1) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq_u hCpos.le) (by positivity)
                (mul_le_mul_of_nonneg_left hl11 hQpos.le)
          _ = Cpos * (2 * √lhi) / lv.Q := by rw [mul_one]
      calc cf.eta u * cf.lam u ≤ (Cpos * (2 * √lhi) / lv.Q) * (4 * lhi) :=
            mul_le_mul heta_u hlu (hlam_pos u hu_mem).le (by positivity)
        _ = 8 * Cpos * lhi * √lhi / lv.Q := by ring
    have hterm1 : |cf.lam s - lamf| ≤ lv.L ^ M₁ * (8 * Cpos * lhi * √lhi / lv.Q) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hlam_ge s hs))]
      have hsub : Icc s 0 ⊆ Icc cf.s0 0 := Icc_subset_Icc hs.1 le_rfl
      have hder : ∀ u ∈ Icc s 0, HasDerivWithinAt (fun x => -cf.lam x) (cf.eta u * cf.lam u) (Icc s 0) u := by
        intro u hu
        have h := ((hcf.lam_deriv u (hsub hu)).mono hsub).fun_neg
        rwa [neg_neg] at h
      have hint := integral_eq_sub_on_Icc hs.2 hder ((hcf.eta_cont.mul hlam_cont).mono hsub)
      rw [hcf.lam_0] at hint
      have hupp : (∫ u in s..0, cf.eta u * cf.lam u) ≤ ∫ _ in s..0, 8 * Cpos * lhi * √lhi / lv.Q := by
        apply intervalIntegral.integral_mono_on hs.2
          (((hcf.eta_cont.mul hlam_cont).mono hsub).intervalIntegrable_of_Icc hs.2) intervalIntegrable_const
        exact hterm_eta
      rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hupp
      have hnegs : -s ≤ lv.L ^ M₁ := by
        calc -s ≤ lv.L ^ C₁ := by linarith
          _ ≤ lv.L ^ M₁ := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
      calc cf.lam s - lamf = -lamf - -cf.lam s := by ring
        _ = ∫ u in s..0, cf.eta u * cf.lam u := hint.symm
        _ ≤ (-s) * (8 * Cpos * lhi * √lhi / lv.Q) := hupp
        _ ≤ lv.L ^ M₁ * (8 * Cpos * lhi * √lhi / lv.Q) :=
            mul_le_mul_of_nonneg_right hnegs (by positivity)
    have hterm2 : cf.eta s * cf.lam s ≤ 8 * Cpos * lhi * √lhi / lv.Q :=
      hterm_eta s ⟨le_rfl, hs.2⟩
    have hterm4 : |cf.B s| ≤ 2 * Cpos * √lhi / lv.Q := by
      have hB := hcf.B_bd s hs
      have hBnn : 0 ≤ cf.B s := le_trans (by positivity) hB.1
      rw [abs_of_nonneg hBnn]
      have hsq_s : √(cf.lam s) ≤ 2 * √lhi := by
        calc √(cf.lam s) ≤ √(4 * lhi) := sqrt_le_sqrt (hlam_upp s ⟨le_rfl, hs.2⟩)
          _ = 2 * √lhi := by rw [sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by norm_num]
      calc cf.B s ≤ C * √(cf.lam s) / lv.Q := hB.2
        _ ≤ Cpos * (2 * √lhi) / lv.Q :=
            div_le_div_of_nonneg_right (mul_le_mul hC_le hsq_s (sqrt_nonneg _) hCpos.le) hQpos.le
        _ = 2 * Cpos * √lhi / lv.Q := by ring
    have hexp_Q : exp (-(lv.l ^ (1 / 10 : ℝ)) / 2) ≤ 1 / lv.Q := by
      have hl_pow : lv.l ^ (1 / 10 : ℝ) = lv.L ^ (2 / 25 : ℝ) := by
        rw [hl_eq, ← Real.rpow_mul hLpos.le]; congr 1; norm_num
      have h1' := hLexp lv.L hL_exp
      rw [hl_pow, hQ_eq, one_div, ← exp_neg]
      apply exp_le_exp.mpr; linarith
    have hterm3 : |cf.Bhat s| ≤ 2 * Cpos * √lhi / lv.Q + 1 / lv.Q := by
      have h1' := hcf.Bhat_close s hs
      calc |cf.Bhat s| = |(cf.Bhat s - cf.B s) + cf.B s| := by ring_nf
        _ ≤ |cf.Bhat s - cf.B s| + |cf.B s| := abs_add_le _ _
        _ ≤ 1 / lv.Q + 2 * Cpos * √lhi / lv.Q := add_le_add (h1'.trans hexp_Q) hterm4
        _ = 2 * Cpos * √lhi / lv.Q + 1 / lv.Q := by ring
    have hLM1_ge1 : 1 ≤ lv.L ^ M₁ := Real.one_le_rpow hL1 (le_max_right _ _)
    have hK_le_L : K_sum ≤ lv.L := hL0_parts.2.2.2.2.2.1
    have hC2_pow : lv.L ^ M₁ * lv.L ≤ lv.L ^ C₂ := by
      calc lv.L ^ M₁ * lv.L = lv.L ^ M₁ * lv.L ^ (1 : ℝ) := by rw [rpow_one]
        _ = lv.L ^ (M₁ + 1) := (Real.rpow_add hLpos _ _).symm
        _ ≤ lv.L ^ C₂ := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have htot : |cf.lam s - lamf| + cf.eta s * cf.lam s + |cf.Bhat s| + |cf.B s| ≤
        lv.L ^ M₁ * K_sum / lv.Q := by
      have h1' : 8 * Cpos * lhi * √lhi / lv.Q ≤ lv.L ^ M₁ * (8 * Cpos * lhi * √lhi / lv.Q) := by
        calc 8 * Cpos * lhi * √lhi / lv.Q = 1 * (8 * Cpos * lhi * √lhi / lv.Q) := (one_mul _).symm
          _ ≤ lv.L ^ M₁ * (8 * Cpos * lhi * √lhi / lv.Q) :=
              mul_le_mul_of_nonneg_right hLM1_ge1 (by positivity)
      have h2' : (4 * Cpos * √lhi + 1) / lv.Q ≤ lv.L ^ M₁ * ((4 * Cpos * √lhi + 1) / lv.Q) := by
        calc (4 * Cpos * √lhi + 1) / lv.Q = 1 * ((4 * Cpos * √lhi + 1) / lv.Q) := (one_mul _).symm
          _ ≤ lv.L ^ M₁ * ((4 * Cpos * √lhi + 1) / lv.Q) :=
              mul_le_mul_of_nonneg_right hLM1_ge1 (by positivity)
      have h3' : lv.L ^ M₁ * (8 * Cpos * lhi * √lhi / lv.Q) +
          lv.L ^ M₁ * (8 * Cpos * lhi * √lhi / lv.Q) +
          lv.L ^ M₁ * ((4 * Cpos * √lhi + 1) / lv.Q) = lv.L ^ M₁ * K_sum / lv.Q := by
        dsimp [K_sum]; ring
      have h34 : 2 * Cpos * √lhi / lv.Q + 1 / lv.Q + 2 * Cpos * √lhi / lv.Q =
          (4 * Cpos * √lhi + 1) / lv.Q := by ring
      linarith
    calc |cf.lam s - lamf| + cf.eta s * cf.lam s + |cf.Bhat s| + |cf.B s|
        ≤ lv.L ^ M₁ * K_sum / lv.Q := htot
      _ ≤ lv.L ^ M₁ * lv.L / lv.Q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le_L (by positivity)) hQpos.le
      _ ≤ lv.L ^ C₂ / lv.Q := div_le_div_of_nonneg_right hC2_pow hQpos.le
  exact ⟨hfreeze, hint_eta, hs0_Q2, hs0_se⟩

/-! ### The frozen growing direction, the projection `𝒫` and the lift `𝒵` -/

namespace Shear

variable (S : Shear)

open Classical in
/-- The vector `q(κ, B)` of (e:critical), zero when there is no growing solution. -/
def qOf (κ B : ℝ) : ℝ → ℝ :=
  if h : ∃ z q Pv, S.IsCritical κ B z q Pv then h.choose_spec.choose else 0

open Classical in
/-- The vector `P(κ, B)` of (e:critical), zero when there is no growing solution. -/
def pOf (κ B : ℝ) : ℝ → ℝ :=
  if h : ∃ z q Pv, S.IsCritical κ B z q Pv then h.choose_spec.choose_spec.choose else 0

/-- REAL PROOF: the chosen triple is critical whenever there is one. -/
theorem isCritical_choice (κ B : ℝ) (h : ∃ z q Pv, S.IsCritical κ B z q Pv) :
    S.IsCritical κ B (S.zOf κ B) (S.qOf κ B) (S.pOf κ B) := by
  unfold zOf qOf pOf
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
    dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec.choose_spec.choose_spec

/-- `⟨P, e⟩` for the even part `e` of `sg φ w`, where `w` is a function on `E`. -/
def pairP (Pv : ℝ → ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ y in S.P.E, Pv |y| * Real.sign y * S.P.φ y * w y

/-- `⟨q, f⟩` where `sg f` is the odd part of `sg φ w`. -/
def pairQ (q : ℝ → ℝ) (w : ℝ → ℝ) : ℝ := ∫ y in S.P.E, q |y| * S.P.φ y * w y

/-- The real part `α` of the coefficient of the growing vector, at the frozen parameters
`(κ, 0)`, for the mode `a(y) cos(kx) + b(y) sin(kx)` of a graph. -/
def growRe (κ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  S.zOf κ 0 / 2 * (S.pairP (S.pOf κ 0) a - S.pairQ (S.qOf κ 0) b)

/-- The imaginary part `β` of the coefficient of the growing vector. -/
def growIm (κ : ℝ) (a b : ℝ → ℝ) : ℝ :=
  -(S.zOf κ 0 / 2) * (S.pairP (S.pOf κ 0) b + S.pairQ (S.qOf κ 0) a)

end Shear

/-- The cosine coefficient of `f` at the frequency `k = n/N`, `n ≥ 1`. -/
def fcos (N n : ℕ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos (n * x / N)

/-- The sine coefficient of `f` at the frequency `k = n/N`, `n ≥ 1`. -/
def fsin (N n : ℕ) (f : ℝ × ℝ → ℝ) (y : ℝ) : ℝ :=
  (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin (n * x / N)

/-- `f` has horizontal frequencies `|k| ≤ 3/2` only (`P_l f = f`). -/
def LowFreq (N : ℕ) (P : Profile) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 3 * N < 2 * n → ∀ y ∈ P.E, fcos N n f y = 0 ∧ fsin N n f y = 0

/-- `f` has horizontal frequencies `|k| > 3/2` only (`P_H f = f`). -/
def HighFreq (N : ℕ) (P : Profile) (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ y ∈ P.E, (∫ x in (0 : ℝ)..(2 * π * N), f (x, y)) = 0 ∧
    ∀ n : ℕ, 1 ≤ n → 2 * n ≤ 3 * N → fcos N n f y = 0 ∧ fsin N n f y = 0

/-- The condition `𝒫(sg φ f) = a` where `a ∈ Ran 𝒫` has the coefficients `α_n + iβ_n` on the
frequencies `n/N`, `n ∈ 𝒜₊`. -/
def ProjEq (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) (f : ℝ × ℝ → ℝ) (α β : ℕ → ℝ) : Prop :=
  ∀ n ∈ Ap, S.growRe (lamf * n / N) (fcos N n f) (fsin N n f) = α n ∧
    S.growIm (lamf * n / N) (fcos N n f) (fsin N n f) = β n

/-- The element `a = Σ_n Re((α_n + iβ_n)(q_n + i sg P_n) e^{inx/N})` of the range of `𝒫`,
as a function on the cylinder (in the weighted variable `v`). -/
def ranP (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) (α β : ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Ap,
    ((α n * S.qOf (lamf * n / N) 0 |p.2| -
        β n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) * cos (n * p.1 / N) -
      (β n * S.qOf (lamf * n / N) 0 |p.2| +
        α n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) * sin (n * p.1 / N))

/-- The lift `𝒵 a` of (e:lift): on the mode `k > 0`,
`(𝒵 a)_k = G_{λ_f k}(φ a_k)/(U - iσ_f(k)/(λ_f k))`, so that `sg φ 𝒵 a = a`. With
`a_k = c (q + i sg P)` this is `c F/z`, where `F` is the function of (e:firstharmonic) with
`μ` replaced by `z = z(λ_f k, 0)`. -/
def liftZ (S : Shear) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) (α β : ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ n ∈ Ap, (S.zOf (lamf * n / N) 0)⁻¹ *
    ((α n * waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
          (S.pOf (lamf * n / N) 0) p.2 -
        β n * waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
          (S.pOf (lamf * n / N) 0) p.2) * cos (n * p.1 / N) -
      (β n * waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
          (S.pOf (lamf * n / N) 0) p.2 +
        α n * waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0)
          (S.pOf (lamf * n / N) 0) p.2) * sin (n * p.1 / N))

/-- An admissible set `𝒜₊` of prescribed frequencies `n/N`, `n ≥ 1` (with their negatives):
frequencies with frozen growth rate `σ_f(k) ≥ h` (line 1593). -/
def ApOK (S : Shear) (lv : Level) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) : Prop :=
  ∀ n ∈ Ap, 1 ≤ n ∧ lv.h lamf ≤ S.sigma (lamf * n / N) 0

/-- The set `𝒜₊ = {k : σ_f(k) > h}` of Section 10.2, with the strict inequality. -/
def ApStrict (S : Shear) (lv : Level) (lamf : ℝ) (N : ℕ) (Ap : Finset ℕ) : Prop :=
  ∀ n : ℕ, n ∈ Ap ↔ 1 ≤ n ∧ lv.h lamf < S.sigma (lamf * n / N) 0

/-! ### Sources and mild solutions -/

/-- An admissible source (or solution) on the time interval `I`: periodic and continuous in
space, measurable in time at every point, with finite weighted norm
`‖F‖_{ω, H^m; I}`. -/
structure Src (N : ℕ) (P : Profile) (m : ℕ) (I : Set ℝ) (wt : ℝ → ℝ)
    (F : ℝ → ℝ × ℝ → ℝ) : Prop where
  per : ∀ s ∈ I, PerX N (F s)
  cont : ∀ s ∈ I, ContinuousOn (F s) (univ ×ˢ P.E)
  meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E → AEStronglyMeasurable (fun s => F s p) (volume.restrict I)
  bdd : ∃ A, WHmLe N P m I wt F A

/-- `f` solves `f_s = G(s, f(s))` on the interval `I` in integrated form, at every label.
This is the sense in which the linear equations of Sections 9–11 hold when the coefficients
and the source are only measurable in time (lines 1908, 1972). -/
def MildSol (P : Profile) (I : Set ℝ) (G : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ)
    (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ s₁ ∈ I, ∀ s₂ ∈ I, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
    IntervalIntegrable (fun σ => G σ (f σ) p) volume s₁ s₂ ∧
      f s₂ p - f s₁ p = ∫ σ in s₁..s₂, G σ (f σ) p

/-- The affine identification of `[0, 1]` with `[s₀, s_e]`. -/
def timeI (s0 se τ : ℝ) : ℝ := s0 + τ * (se - s0)

/-- Convergence of the coefficients on `𝓘` after identification of the intervals with `[0, 1]`
(line 1883), and uniformly on `[s_e, 0]`. -/
def Coeffs.Tendsto (se : ℝ) (cn : ℕ → Coeffs) (cf : Coeffs) : Prop :=
  Filter.Tendsto (fun n => (cn n).s0) atTop (𝓝 cf.s0) ∧
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
    (∀ τ ∈ Icc (0 : ℝ) 1,
      |(cn n).lam (timeI (cn n).s0 se τ) - cf.lam (timeI cf.s0 se τ)| ≤ ε ∧
      |(cn n).B (timeI (cn n).s0 se τ) - cf.B (timeI cf.s0 se τ)| ≤ ε ∧
      |(cn n).Bhat (timeI (cn n).s0 se τ) - cf.Bhat (timeI cf.s0 se τ)| ≤ ε) ∧
    ∀ s ∈ Icc se 0, |(cn n).lam s - cf.lam s| ≤ ε ∧ |(cn n).B s - cf.B s| ≤ ε ∧
      |(cn n).Bhat s - cf.Bhat s| ≤ ε

/-- A set of coefficients which is sequentially compact for `Coeffs.Tendsto`. -/
def Coeffs.Compact (se : ℝ) (𝒦 : Set Coeffs) : Prop :=
  ∀ cn : ℕ → Coeffs, (∀ n, cn n ∈ 𝒦) →
    ∃ cf ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Coeffs.Tendsto se (cn ∘ φ) cf

/-- Uniform convergence in time (on `[0, 1]`) in `H^i`. -/
def UnifHmTendsto (N : ℕ) (P : Profile) (i : ℕ) (fn : ℕ → ℝ → ℝ × ℝ → ℝ)
    (f : ℝ → ℝ × ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1, HmLe N P i (fun p => fn n τ p - f τ p) ε

section Strip

variable {S : Shear} {c C : ℝ}

/-- Both forms decrease when the parameters decrease (the signs in (e:decreasing),
lines 1631–1636): `𝒟` and `𝒦` are nondecreasing in `κ` and in `B` as quadratic forms. -/
theorem forms_monotone (hS : GoodShear S c C) (κ κ' B B' : ℝ) (hκ : 0 < κ') (hκκ : κ' ≤ κ)
    (hB : 0 ≤ B') (hBB : B' ≤ B) (e : ℝ → ℝ) (he : S.L2 e) :
    S.ip e (S.opD κ' B' e) ≤ S.ip e (S.opD κ B e) ∧
      S.ip e (S.opK κ' B' e) ≤ S.ip e (S.opK κ B e) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le hκ hκκ
  have hB_nn : 0 ≤ B := le_trans hB hBB
  have hlo_pos : 0 < S.P.lo := hS.strip.lo_pos
  have hlo_le : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  -- `F := φ * e` lies in `L²([lo, hi])`
  have hF : MemLp (fun y => S.P.φ y * e y) 2 (volume.restrict (Icc S.P.lo S.P.hi)) := by
    obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
      hS.strip.φ_smooth.continuous.continuousOn
    refine (he.norm.const_mul (max Mφ 0)).mono'
      (hS.strip.φ_smooth.continuous.aestronglyMeasurable.mul he.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hle : |S.P.φ y| ≤ max Mφ 0 :=
      (show |S.P.φ y| ≤ Mφ by simpa [Real.norm_eq_abs] using hMφ y hy).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  -- On `E₊`, `UB r y > 0` for `r ≥ 0`
  have hUB_pos : ∀ r : ℝ, 0 ≤ r → ∀ y ∈ Icc S.P.lo S.P.hi, 0 < S.UB r y := by
    intro r hr y hy
    have hU : c ≤ S.U y := hS.U_lower y hy
    have hy0 : 0 ≤ y := hlo_pos.le.trans hy.1
    unfold Shear.UB
    nlinarith [hS.c_pos]
  -- `(B - B') * y * e y ^ 2` is integrable and nonnegative on `[lo, hi]`
  have hBdiff_int : IntervalIntegrable (fun y => (B - B') * y * e y ^ 2) volume S.P.lo S.P.hi := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le]
    have hsq : IntegrableOn (fun y => e y ^ 2) (Icc S.P.lo S.P.hi) := he.integrable_sq
    refine (hsq.const_mul ((B - B') * S.P.hi)).mono'
      ((continuous_const.mul continuous_id).aestronglyMeasurable.mul hsq.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hy0 : 0 ≤ y := hlo_pos.le.trans hy.1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hBB),
      abs_of_nonneg hy0, abs_of_nonneg (sq_nonneg _)]
    have h1 : (B - B') * y ≤ (B - B') * S.P.hi :=
      mul_le_mul_of_nonneg_left hy.2 (sub_nonneg.mpr hBB)
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hBdiff_nn : 0 ≤ ∫ y in S.P.lo..S.P.hi, (B - B') * y * e y ^ 2 := by
    apply intervalIntegral.integral_nonneg hlo_le
    intro y hy
    have hy0 : 0 ≤ y := hlo_pos.le.trans hy.1
    have hBB0 : 0 ≤ B - B' := sub_nonneg.mpr hBB
    positivity
  have hgker_eq : gker = PassageAux.gkerRaw := rfl
  have hblocks := hS.blocks κ B hκ_pos hB_nn
  have hblocks' := hS.blocks κ' B' hκ hB
  constructor
  · -- Part 1: `𝒟` (`s = 1`)
    have hi1 : IntervalIntegrable (fun y => e y * S.opD κ B e y) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).mpr (he.integrable_mul (hblocks.D_L2 e he))
    have hi2 : IntervalIntegrable (fun y => e y * S.opD κ' B' e y) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).mpr (he.integrable_mul (hblocks'.D_L2 e he))
    have hquad_nn := PassageAux.gkerRaw_diff_quad_nonneg hlo_pos hlo_le hκ hκκ 1 (Or.inl rfl) hF
    have hdiff_eq : S.ip e (S.opD κ B e) - S.ip e (S.opD κ' B' e) =
        2 * ((∫ y in S.P.lo..S.P.hi, (B - B') * y * e y ^ 2) +
          ∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) *
            ((∫ y' in S.P.lo..S.P.hi, (PassageAux.gkerRaw κ' (y - y') + 1 * PassageAux.gkerRaw κ' (y + y')) * (S.P.φ y' * e y')) -
             (∫ y' in S.P.lo..S.P.hi, (PassageAux.gkerRaw κ (y - y') + 1 * PassageAux.gkerRaw κ (y + y')) * (S.P.φ y' * e y')))) := by
      unfold Shear.ip
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
      have hquad_int : IntervalIntegrable (fun y => (S.P.φ y * e y) *
          ((∫ y' in S.P.lo..S.P.hi, (PassageAux.gkerRaw κ' (y - y') + 1 * PassageAux.gkerRaw κ' (y + y')) * (S.P.φ y' * e y')) -
           (∫ y' in S.P.lo..S.P.hi, (PassageAux.gkerRaw κ (y - y') + 1 * PassageAux.gkerRaw κ (y + y')) * (S.P.φ y' * e y'))))
          volume S.P.lo S.P.hi := by
        refine (hi1.sub hi2 |>.sub hBdiff_int).congr fun y hy => ?_
        have hy' : y ∈ Icc S.P.lo S.P.hi := Ioc_subset_Icc_self (by rwa [uIoc_of_le hlo_le] at hy)
        have h1 : |S.UB B y| = S.U y + B * y := abs_of_pos (hUB_pos B hB_nn y hy')
        have h2 : |S.UB B' y| = S.U y + B' * y := abs_of_pos (hUB_pos B' hB y hy')
        simp only [Shear.opD, Shear.Gev, hS.hg, hgker_eq, h1, h2, one_mul]
        ring
      rw [← intervalIntegral.integral_add hBdiff_int hquad_int]
      congr 1
      refine intervalIntegral.integral_congr fun y hy => ?_
      have hy' : y ∈ Icc S.P.lo S.P.hi := by rwa [uIcc_of_le hlo_le] at hy
      have h1 : |S.UB B y| = S.U y + B * y := abs_of_pos (hUB_pos B hB_nn y hy')
      have h2 : |S.UB B' y| = S.U y + B' * y := abs_of_pos (hUB_pos B' hB y hy')
      simp only [Shear.opD, Shear.Gev, hS.hg, hgker_eq, h1, h2, one_mul]
      ring
    linarith
  · -- Part 2: `𝒦` (`s = -1`)
    have hi1 : IntervalIntegrable (fun y => e y * S.opK κ B e y) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).mpr (he.integrable_mul (hblocks.K_L2 e he))
    have hi2 : IntervalIntegrable (fun y => e y * S.opK κ' B' e y) volume S.P.lo S.P.hi :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).mpr (he.integrable_mul (hblocks'.K_L2 e he))
    have hquad_nn := PassageAux.gkerRaw_diff_quad_nonneg hlo_pos hlo_le hκ hκκ (-1) (Or.inr rfl) hF
    have hdiff_eq : S.ip e (S.opK κ B e) - S.ip e (S.opK κ' B' e) =
        2 * ((∫ y in S.P.lo..S.P.hi, (B - B') * y * e y ^ 2) +
          ∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) *
            ((∫ y' in S.P.lo..S.P.hi, (PassageAux.gkerRaw κ' (y - y') + (-1) * PassageAux.gkerRaw κ' (y + y')) * (S.P.φ y' * e y')) -
             (∫ y' in S.P.lo..S.P.hi, (PassageAux.gkerRaw κ (y - y') + (-1) * PassageAux.gkerRaw κ (y + y')) * (S.P.φ y' * e y')))) := by
      unfold Shear.ip
      rw [← mul_sub, ← intervalIntegral.integral_sub hi1 hi2]
      have hquad_int : IntervalIntegrable (fun y => (S.P.φ y * e y) *
          ((∫ y' in S.P.lo..S.P.hi, (PassageAux.gkerRaw κ' (y - y') + (-1) * PassageAux.gkerRaw κ' (y + y')) * (S.P.φ y' * e y')) -
           (∫ y' in S.P.lo..S.P.hi, (PassageAux.gkerRaw κ (y - y') + (-1) * PassageAux.gkerRaw κ (y + y')) * (S.P.φ y' * e y'))))
          volume S.P.lo S.P.hi := by
        refine (hi1.sub hi2 |>.sub hBdiff_int).congr fun y hy => ?_
        have hy' : y ∈ Icc S.P.lo S.P.hi := Ioc_subset_Icc_self (by rwa [uIoc_of_le hlo_le] at hy)
        have h1 : |S.UB B y| = S.U y + B * y := abs_of_pos (hUB_pos B hB_nn y hy')
        have h2 : |S.UB B' y| = S.U y + B' * y := abs_of_pos (hUB_pos B' hB y hy')
        simp only [Shear.opK, Shear.God, hS.hg, hgker_eq, h1, h2, neg_one_mul, ← sub_eq_add_neg]
        ring
      rw [← intervalIntegral.integral_add hBdiff_int hquad_int]
      congr 1
      refine intervalIntegral.integral_congr fun y hy => ?_
      have hy' : y ∈ Icc S.P.lo S.P.hi := by rwa [uIcc_of_le hlo_le] at hy
      have h1 : |S.UB B y| = S.U y + B * y := abs_of_pos (hUB_pos B hB_nn y hy')
      have h2 : |S.UB B' y| = S.U y + B' * y := abs_of_pos (hUB_pos B' hB y hy')
      simp only [Shear.opK, Shear.God, hS.hg, hgker_eq, h1, h2, neg_one_mul, ← sub_eq_add_neg]
      ring
    linarith

/-- Helper: `L²` norm identity for `ranP` on the cylinder `ℝ/(2πN) × E`. -/
private theorem ranP_L2_eq {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {lamf : ℝ} {N : ℕ} (hN : 1 ≤ N) {Ap : Finset ℕ}
    (hAp_pos : ∀ n ∈ Ap, 1 ≤ n)
    (hAp_L2 : ∀ n ∈ Ap, S.L2 (S.qOf (lamf * n / N) 0) ∧ S.L2 (S.pOf (lamf * n / N) 0))
    (α β : ℕ → ℝ) :
    MemLp (ranP S lamf N Ap α β) 2 (cylMeasure N S.P) ∧
    (∫ q, ranP S lamf N Ap α β q ^ 2 ∂(cylMeasure N S.P)) =
      π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) *
        (S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
         S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0)) := by
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hlt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := PassageAux.symE_eq_union hlo
  have hdisj : Disjoint (Icc (-S.P.hi) (-S.P.lo)) (Icc S.P.lo S.P.hi) :=
    Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
  have hE_meas : MeasurableSet S.P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
  have hfin_x : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hfin_E : IsFiniteMeasure (volume.restrict S.P.E) :=
    ⟨by
      rw [Measure.restrict_apply_univ, hE_eq]
      exact lt_of_le_of_lt (measure_union_le _ _)
        (ENNReal.add_lt_top.mpr ⟨by simp [Real.volume_Icc], by simp [Real.volume_Icc]⟩)⟩
  -- Helper: lift `f ∈ L²(E₊)` to `y ↦ f |y|` and `y ↦ sign y * f |y|` in `L²(E)`
  have hlift_L2 : ∀ {f : ℝ → ℝ}, S.L2 f →
      MemLp (fun y => f |y|) 2 (volume.restrict S.P.E) ∧
      MemLp (fun y => Real.sign y * f |y|) 2 (volume.restrict S.P.E) ∧
      (∫ y in S.P.E, f |y| ^ 2) = S.ip f f := by
    intro f hf
    have hpos : MemLp (fun y => f |y|) 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
      hf.ae_eq ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
        dsimp only; rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)])
    have hneg_f : MemLp (fun y => f (-y)) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := by
      have h1 : MemLp ((Icc S.P.lo S.P.hi).indicator f) 2 volume :=
        (memLp_indicator_iff_restrict (s := Icc S.P.lo S.P.hi) measurableSet_Icc.nullMeasurableSet).mpr hf
      have h2 : MemLp (fun y => (Icc S.P.lo S.P.hi).indicator f (-y)) 2 volume :=
        h1.comp_measurePreserving (Measure.measurePreserving_neg volume)
      have h3 : MemLp ((Icc (-S.P.hi) (-S.P.lo)).indicator (fun y => f (-y))) 2 volume := by
        refine h2.ae_eq (Filter.Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Icc (-S.P.hi) (-S.P.lo)
        · have hny : -y ∈ Icc S.P.lo S.P.hi := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          simp [hy, hny]
        · have hny : -y ∉ Icc S.P.lo S.P.hi := fun h => hy ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [hy, hny]
      exact (memLp_indicator_iff_restrict (s := Icc (-S.P.hi) (-S.P.lo)) measurableSet_Icc.nullMeasurableSet).mp h3
    have hneg : MemLp (fun y => f |y|) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) :=
      hneg_f.ae_eq ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by
        dsimp only; rw [abs_of_neg (by linarith [hy.2])])
    have hev : MemLp (fun y => f |y|) 2 (volume.restrict S.P.E) := by
      have h1 : MemLp ((Icc (-S.P.hi) (-S.P.lo)).indicator (fun y => f |y|)) 2 volume :=
        (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hneg
      have h2 : MemLp ((Icc S.P.lo S.P.hi).indicator (fun y => f |y|)) 2 volume :=
        (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hpos
      have h3 : MemLp (S.P.E.indicator (fun y => f |y|)) 2 volume := by
        refine (h1.add h2).ae_eq (Filter.Eventually.of_forall fun y => ?_)
        rw [hE_eq, Set.indicator_union_of_disjoint hdisj]; rfl
      exact (memLp_indicator_iff_restrict hE_meas.nullMeasurableSet).mp h3
    have hsign_m : Measurable Real.sign := by
      have : Real.sign = fun t => if 0 < t then (1 : ℝ) else if t < 0 then -1 else 0 := by
        ext t; rcases lt_trichotomy t 0 with ht | rfl | ht
        · rw [Real.sign_of_neg ht]; simp [not_lt.mpr ht.le, ht]
        · simp [Real.sign_zero]
        · rw [Real.sign_of_pos ht]; simp [ht]
      rw [this]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
    have hod : MemLp (fun y => Real.sign y * f |y|) 2 (volume.restrict S.P.E) := by
      refine hev.norm.mono' (hsign_m.aestronglyMeasurable.mul hev.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      have hs1 : |Real.sign y| ≤ 1 := by
        rcases lt_trichotomy y 0 with ht | rfl | ht
        · rw [Real.sign_of_neg ht]; norm_num
        · simp
        · rw [Real.sign_of_pos ht]; norm_num
      calc |Real.sign y| * |f (|y|)| ≤ 1 * |f (|y|)| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)
        _ = |f (|y|)| := one_mul _
    have hint : (∫ y in S.P.E, f |y| ^ 2) = S.ip f f := by
      rw [hE_eq, setIntegral_union hdisj measurableSet_Icc hneg.integrable_sq hpos.integrable_sq]
      have h1 : (∫ y in Icc S.P.lo S.P.hi, f |y| ^ 2) = ∫ y in S.P.lo..S.P.hi, f y ^ 2 := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt.le]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hlt.le] at hy
        rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)]
      have h2 : (∫ y in Icc (-S.P.hi) (-S.P.lo), f |y| ^ 2) = ∫ y in S.P.lo..S.P.hi, f y ^ 2 := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le (by linarith : -S.P.hi ≤ -S.P.lo)]
        have hcomp := intervalIntegral.integral_comp_neg (f := fun y => f |y| ^ 2) (a := S.P.lo) (b := S.P.hi)
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hlt.le] at hy
        rw [abs_neg, abs_of_pos (lt_of_lt_of_le hlo hy.1)]
      rw [h1, h2]; unfold Shear.ip
      have : (fun y => f y * f y) = fun y => f y ^ 2 := by ext y; ring
      rw [this]; ring
    exact ⟨hev, hod, hint⟩
  -- `ranP` is in `L²(cylMeasure N S.P)` as a finite sum of separated products `g(y) * trig(x)`
  have hmem_term : ∀ n ∈ Ap,
      MemLp (fun p : ℝ × ℝ =>
        (α n * S.qOf (lamf * n / N) 0 |p.2| - β n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) * cos (n * p.1 / N) -
        (β n * S.qOf (lamf * n / N) 0 |p.2| + α n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) * sin (n * p.1 / N))
        2 (cylMeasure N S.P) := by
    intro n hn
    obtain ⟨hq_m, _, _⟩ := hlift_L2 (hAp_L2 n hn).1
    obtain ⟨_, hP_m, _⟩ := hlift_L2 (hAp_L2 n hn).2
    have hsep : ∀ (g : ℝ → ℝ) (h : ℝ → ℝ), MemLp g 2 (volume.restrict S.P.E) → Continuous h →
        (∀ x, |h x| ≤ 1) → MemLp (fun p : ℝ × ℝ => g p.2 * h p.1) 2 (cylMeasure N S.P) := by
      intro g h hg hh hh1
      have hg_prod : MemLp (fun p : ℝ × ℝ => g p.2) 2 (cylMeasure N S.P) := by
        have h1 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * g p.2 ^ 2) (cylMeasure N S.P) :=
          (integrable_const (1 : ℝ)).mul_prod hg.integrable_sq
        have h2 : Integrable (fun p : ℝ × ℝ => g p.2 ^ 2) (cylMeasure N S.P) := by
          simpa using h1
        exact (memLp_two_iff_integrable_sq
          (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mpr h2
      refine hg_prod.norm.mono' (hg_prod.aestronglyMeasurable.mul (hh.comp continuous_fst).aestronglyMeasurable) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      calc |g p.2| * |h p.1| ≤ |g p.2| * 1 := mul_le_mul_of_nonneg_left (hh1 p.1) (abs_nonneg _)
        _ = |g p.2| := mul_one _
    have hA : MemLp (fun y => α n * S.qOf (lamf * n / N) 0 |y| - β n * (Real.sign y * S.pOf (lamf * n / N) 0 |y|))
        2 (volume.restrict S.P.E) := (hq_m.const_mul _).sub (hP_m.const_mul _)
    have hB : MemLp (fun y => β n * S.qOf (lamf * n / N) 0 |y| + α n * (Real.sign y * S.pOf (lamf * n / N) 0 |y|))
        2 (volume.restrict S.P.E) := (hq_m.const_mul _).add (hP_m.const_mul _)
    exact (hsep _ (fun x => cos (n * x / N)) hA (by fun_prop) (fun x => abs_cos_le_one _)).sub
      (hsep _ (fun x => sin (n * x / N)) hB (by fun_prop) (fun x => abs_sin_le_one _))
  have hranP_mem : MemLp (ranP S lamf N Ap α β) 2 (cylMeasure N S.P) := by
    have hsum : ∀ s : Finset ℕ, (∀ n ∈ s, MemLp (fun p : ℝ × ℝ =>
          (α n * S.qOf (lamf * n / N) 0 |p.2| - β n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) *
            cos (n * p.1 / N) -
          (β n * S.qOf (lamf * n / N) 0 |p.2| + α n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) *
            sin (n * p.1 / N)) 2 (cylMeasure N S.P)) →
        MemLp (fun p : ℝ × ℝ => ∑ n ∈ s,
          ((α n * S.qOf (lamf * n / N) 0 |p.2| - β n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) *
            cos (n * p.1 / N) -
          (β n * S.qOf (lamf * n / N) 0 |p.2| + α n * (Real.sign p.2 * S.pOf (lamf * n / N) 0 |p.2|)) *
            sin (n * p.1 / N))) 2 (cylMeasure N S.P) := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        have h1 := hs a (Finset.mem_insert_self a s)
        have h2 := ih fun n hn => hs n (Finset.mem_insert_of_mem hn)
        exact (h1.add h2).ae_eq (Filter.Eventually.of_forall fun p => by simp [Finset.sum_insert ha])
    exact hsum Ap hmem_term
  refine ⟨hranP_mem, ?_⟩
  -- Compute `∫ q, ranP q ^ 2` by Fubini + `PassageAux.integral_sq_trigSum`
  have hsq_int : Integrable (fun q => ranP S lamf N Ap α β q ^ 2) (cylMeasure N S.P) := hranP_mem.integrable_sq
  unfold cylMeasure at hsq_int ⊢
  rw [MeasureTheory.integral_prod_symm _ hsq_int]
  have hinner : ∀ y ∈ S.P.E,
      (∫ x in Ioc (0 : ℝ) (2 * π * N), ranP S lamf N Ap α β (x, y) ^ 2) =
      π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) *
        (S.qOf (lamf * n / N) 0 |y| ^ 2 + S.pOf (lamf * n / N) 0 |y| ^ 2) := by
    intro y hy
    have hsign_sq : Real.sign y ^ 2 = 1 := by
      have hne : y ≠ 0 := by intro h0; subst h0; have := hy.1; simp at this; linarith
      rcases lt_or_gt_of_ne hne with h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
    let a_y : ℕ → ℝ := fun n => α n * S.qOf (lamf * n / N) 0 |y| - β n * (Real.sign y * S.pOf (lamf * n / N) 0 |y|)
    let b_y : ℕ → ℝ := fun n => -(β n * S.qOf (lamf * n / N) 0 |y| + α n * (Real.sign y * S.pOf (lamf * n / N) 0 |y|))
    have hEq : (fun x => ranP S lamf N Ap α β (x, y) ^ 2) =
        fun x => (∑ n ∈ Ap, (a_y n * cos (n * x / N) + b_y n * sin (n * x / N))) ^ 2 := by
      ext x; unfold ranP; congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [a_y, b_y]; ring
    rw [hEq, PassageAux.integral_sq_trigSum N hN Ap hAp_pos a_y b_y]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [a_y, b_y]
    calc (α n * S.qOf (lamf * n / N) 0 |y| - β n * (Real.sign y * S.pOf (lamf * n / N) 0 |y|)) ^ 2 +
          (-(β n * S.qOf (lamf * n / N) 0 |y| + α n * (Real.sign y * S.pOf (lamf * n / N) 0 |y|))) ^ 2
        = (α n ^ 2 + β n ^ 2) * (S.qOf (lamf * n / N) 0 |y| ^ 2 + Real.sign y ^ 2 * S.pOf (lamf * n / N) 0 |y| ^ 2) := by ring
      _ = (α n ^ 2 + β n ^ 2) * (S.qOf (lamf * n / N) 0 |y| ^ 2 + S.pOf (lamf * n / N) 0 |y| ^ 2) := by rw [hsign_sq, one_mul]
  rw [setIntegral_congr_fun hE_meas hinner, integral_const_mul]
  congr 1
  have hterm_int : ∀ n ∈ Ap, IntegrableOn (fun y => (α n ^ 2 + β n ^ 2) *
      (S.qOf (lamf * n / N) 0 |y| ^ 2 + S.pOf (lamf * n / N) 0 |y| ^ 2)) S.P.E := fun n hn =>
    ((hlift_L2 (hAp_L2 n hn).1).1.integrable_sq.add (hlift_L2 (hAp_L2 n hn).2).1.integrable_sq).const_mul _
  have hsum_int : ∀ s : Finset ℕ, (∀ n ∈ s, IntegrableOn (fun y => (α n ^ 2 + β n ^ 2) *
      (S.qOf (lamf * n / N) 0 |y| ^ 2 + S.pOf (lamf * n / N) 0 |y| ^ 2)) S.P.E) →
      IntegrableOn (fun y => ∑ n ∈ s, (α n ^ 2 + β n ^ 2) *
        (S.qOf (lamf * n / N) 0 |y| ^ 2 + S.pOf (lamf * n / N) 0 |y| ^ 2)) S.P.E ∧
      (∫ y in S.P.E, ∑ n ∈ s, (α n ^ 2 + β n ^ 2) *
        (S.qOf (lamf * n / N) 0 |y| ^ 2 + S.pOf (lamf * n / N) 0 |y| ^ 2)) =
      ∑ n ∈ s, ∫ y in S.P.E, (α n ^ 2 + β n ^ 2) *
        (S.qOf (lamf * n / N) 0 |y| ^ 2 + S.pOf (lamf * n / N) 0 |y| ^ 2) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      have h1 := hs a (Finset.mem_insert_self a s)
      obtain ⟨hrest, hrest_eq⟩ := ih fun n hn => hs n (Finset.mem_insert_of_mem hn)
      refine ⟨by simp_rw [Finset.sum_insert ha]; exact h1.add hrest, ?_⟩
      simp_rw [Finset.sum_insert ha]
      rw [integral_add h1 hrest, hrest_eq]
  rw [(hsum_int Ap hterm_int).2]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hq_m, _, hq_ip⟩ := hlift_L2 (hAp_L2 n hn).1
  obtain ⟨hP_m, _, hP_ip⟩ := hlift_L2 (hAp_L2 n hn).2
  rw [integral_const_mul, integral_add hq_m.integrable_sq hP_m.integrable_sq, hq_ip, hP_ip]

/-- Helper: uniform spectral bounds on `ApOK` modes (`κ < λ_c`, `n / N < 2`, `z ≤ C_z`,
`κ ≥ c_κ / L^12`, `projNorm ≤ C_proj * L^12`). -/
private theorem ap_spectral_bounds {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_z c_κ C_proj : ℝ, 0 < C_z ∧ 0 < c_κ ∧ 0 < C_proj ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ),
        1 ≤ lv.L → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
        ∀ n ∈ Ap,
          let κ := lamf * n / N
          let z := S.zOf κ 0
          let qn := S.qOf κ 0
          let Pn := S.pOf κ 0
          S.IsCritical κ 0 z qn Pn ∧ 0 < κ ∧ κ < S.lamC ∧ (n : ℝ) / (N : ℝ) ≤ 2 ∧
          z ≤ C_z ∧ c_κ / lv.L ^ 12 ≤ κ ∧ S.projNorm z qn Pn ≤ C_proj * lv.L ^ 12 := by
  have hcross := blocks_crossing hS 0 le_rfl
  have hlamC_pos : 0 < S.lamC := hcross.1
  obtain ⟨κ₀, c_sm, C_sm, hκ₀, _, hsm⟩ := frozen_small hS
  obtain ⟨δ_up, c_up, C_up, hδ_up, hδ_lt, _, hup⟩ := frozen_upper hS
  set δ_mid := min (min κ₀ δ_up) (S.lamC / 4)
  have hδ_mid : 0 < δ_mid := lt_min (lt_min hκ₀ hδ_up) (by positivity)
  have hδ_le_κ₀ : δ_mid ≤ κ₀ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le_up : δ_mid ≤ δ_up := le_trans (min_le_left _ _) (min_le_right _ _)
  obtain ⟨C_aw, haw, _⟩ := frozen_away hS δ_mid hδ_mid
  set M_mstar := S.P.normSqφ / π * max (log (1 / δ_mid)) 0
  have hM_mstar_nn : 0 ≤ M_mstar := by
    have hnsq : 0 ≤ S.P.normSqφ := by
      unfold Profile.normSqφ
      have := intervalIntegral.integral_nonneg (μ := volume) hS.strip.lo_lt_hi.le fun y _ => sq_nonneg (S.P.φ y)
      linarith
    positivity
  set C_z := max (max (|C_sm| * (κ₀ + 1)) (|C_up| * √S.lamC / (S.lamC - δ_up)))
    (2 * (|C_aw| + 1) * (|C| + M_mstar + 1)) + 1
  have hCz_pos : 0 < C_z := by positivity
  set c_κ := S.lamC / (2 * C_z)
  have hcκ_pos : 0 < c_κ := by positivity
  set C_proj := max (max (|C_sm| / c_κ) (2 * (|C_up| + 1) ^ 2 / S.lamC)) (|C_aw| + 1) + 1
  have hCproj_pos : 0 < C_proj := by positivity
  refine ⟨C_z, c_κ, C_proj, hCz_pos, hcκ_pos, hCproj_pos, fun lv lamf q Pv N Ap hL1 htuned hN hAp n hn => ?_⟩
  have hLpos : 0 < lv.L := lt_of_lt_of_le zero_lt_one hL1
  have hlamf_lo : S.lamC / 2 ≤ lamf := htuned.near
  have hlamf_pos : 0 < lamf := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨hn1, hsig_le⟩ := hAp n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set κ := lamf * n / N
  set z := S.zOf κ 0
  set qn := S.qOf κ 0
  set Pn := S.pOf κ 0
  have hκ_pos : 0 < κ := by positivity
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  have hsig_pos : 0 < S.sigma κ 0 := lt_of_lt_of_le hh_pos hsig_le
  have hex : ∃ z' q' P', S.IsCritical κ 0 z' q' P' := by
    by_contra hno
    have hz0 : S.zOf κ 0 = 0 := by unfold Shear.zOf; simp [hno]
    have hs0 : S.sigma κ 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
    linarith
  have hcrit : S.IsCritical κ 0 z qn Pn := S.isCritical_choice κ 0 hex
  have hDelta_neg : S.Delta κ 0 < 0 := (critical_iff hS κ 0 hκ_pos le_rfl).mp hex
  have hκ_lt : κ < S.lamC := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hD0 : S.Delta S.lamC 0 = 0 := hcross.2.1
      rw [heq] at hD0; linarith
    · linarith [hcross.2.2.2.2.2 κ hgt]
  have hnN_le2 : (n : ℝ) / (N : ℝ) ≤ 2 := by
    have h1 : lamf * ((n : ℝ) / (N : ℝ)) < S.lamC := by rwa [← mul_div_assoc]
    have h2 : (S.lamC / 2) * ((n : ℝ) / (N : ℝ)) ≤ lamf * ((n : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hlamf_lo (by positivity)
    nlinarith
  -- Helper: `projNorm` depends only on the unique critical triple
  have hproj_eq : ∀ {z' : ℝ} {q' P' : ℝ → ℝ}, S.IsCritical κ 0 z' q' P' →
      z = z' ∧ S.projNorm z qn Pn = S.projNorm z' q' P' := by
    intro z' q' P' h'
    obtain ⟨hz', hq_ae, hP_ae⟩ := critical_unique hS κ 0 hκ_pos le_rfl hcrit h'
    refine ⟨hz', ?_⟩
    unfold Shear.projNorm Shear.ip
    have hiq : (∫ y in S.P.lo..S.P.hi, qn y * qn y) = ∫ y in S.P.lo..S.P.hi, q' y * q' y := by
      simp_rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact integral_congr_ae (hq_ae.mono fun y hy => by dsimp only; rw [show qn y = q' y from hy])
    have hiP : (∫ y in S.P.lo..S.P.hi, Pn y * Pn y) = ∫ y in S.P.lo..S.P.hi, P' y * P' y := by
      simp_rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact integral_congr_ae (hP_ae.mono fun y hy => by dsimp only; rw [show Pn y = P' y from hy])
    rw [hz', hiq, hiP]
  -- Case split on `κ ≤ κ₀`, `S.lamC - δ_up ≤ κ`, or middle `δ_mid ≤ κ ≤ S.lamC - δ_mid`
  have hz_le : z ≤ C_z := by
    by_cases h1 : κ ≤ κ₀
    · obtain ⟨z', q', P', h', _, hkz, _, _⟩ := hsm κ hκ_pos h1
      have hzz := (hproj_eq h').1
      rw [← hzz] at hkz
      have hkell : κ * ell κ ≤ κ₀ + 1 := by
        unfold ell
        have hlog : κ * max (log (1 / κ)) 0 ≤ 1 := by
          rcases le_total (log (1 / κ)) 0 with hl | hl
          · rw [max_eq_right hl, mul_zero]; norm_num
          · rw [max_eq_left hl]
            have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / κ)
            have h2 : log (1 / κ) ≤ 1 / κ := by linarith
            calc κ * log (1 / κ) ≤ κ * (1 / κ) := mul_le_mul_of_nonneg_left h2 hκ_pos.le
              _ = 1 := by field_simp
        nlinarith
      have hz1 : z ≤ C_sm * (κ * ell κ) := by
        have : κ * z ≤ κ * (C_sm * (κ * ell κ)) := by linarith
        exact le_of_mul_le_mul_left this hκ_pos
      have hCsm : C_sm * (κ * ell κ) ≤ |C_sm| * (κ₀ + 1) := by
        have hell_nn : 0 ≤ κ * ell κ := by unfold ell; positivity
        exact (mul_le_mul_of_nonneg_right (le_abs_self C_sm) hell_nn).trans
          (mul_le_mul_of_nonneg_left hkell (abs_nonneg _))
      have hm1 : |C_sm| * (κ₀ + 1) ≤ C_z := by
        dsimp [C_z]
        have h1' := le_max_left (|C_sm| * (κ₀ + 1)) (|C_up| * √S.lamC / (S.lamC - δ_up))
        have h2' := le_max_left (max (|C_sm| * (κ₀ + 1)) (|C_up| * √S.lamC / (S.lamC - δ_up)))
          (2 * (|C_aw| + 1) * (|C| + M_mstar + 1))
        linarith
      exact (hz1.trans hCsm).trans hm1
    · by_cases h2 : S.lamC - δ_up ≤ κ
      · obtain ⟨z', q', P', h', _, hkz, _⟩ := hup κ h2 hκ_lt
        have hzz := (hproj_eq h').1
        rw [← hzz] at hkz
        have hκ_lo : 0 < S.lamC - δ_up := by linarith
        have hsq : √(S.lamC - κ) ≤ √S.lamC := sqrt_le_sqrt (by linarith)
        have hkz' : (S.lamC - δ_up) * z ≤ |C_up| * √S.lamC := by
          calc (S.lamC - δ_up) * z ≤ κ * z := mul_le_mul_of_nonneg_right h2 hcrit.z_pos.le
            _ ≤ C_up * √(S.lamC - κ) := hkz
            _ ≤ |C_up| * √(S.lamC - κ) := mul_le_mul_of_nonneg_right (le_abs_self C_up) (sqrt_nonneg _)
            _ ≤ |C_up| * √S.lamC := mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
        have hz2 : z ≤ |C_up| * √S.lamC / (S.lamC - δ_up) := (le_div_iff₀' hκ_lo).mpr hkz'
        have hm2 : |C_up| * √S.lamC / (S.lamC - δ_up) ≤ C_z := by
          dsimp [C_z]
          have h1' := le_max_right (|C_sm| * (κ₀ + 1)) (|C_up| * √S.lamC / (S.lamC - δ_up))
          have h2' := le_max_left (max (|C_sm| * (κ₀ + 1)) (|C_up| * √S.lamC / (S.lamC - δ_up)))
            (2 * (|C_aw| + 1) * (|C| + M_mstar + 1))
          linarith
        exact hz2.trans hm2
      · push Not at h1 h2
        have hκ_mid1 : δ_mid ≤ κ := le_trans hδ_le_κ₀ h1.le
        have hκ_mid2 : κ ≤ S.lamC - δ_mid := by linarith [hδ_le_up]
        have hpn_aw : S.projNorm z qn Pn ≤ C_aw := haw κ z qn Pn hκ_mid1 hκ_mid2 hcrit
        have hblk := hS.blocks κ 0 hκ_pos le_rfl
        have hA := hblk.A_bound qn qn hcrit.q_L2 hcrit.q_L2
        rw [add_zero, div_one, hcrit.norm] at hA
        have hqq_nn : 0 ≤ S.ip qn qn := by
          unfold Shear.ip; have := intervalIntegral.integral_nonneg (μ := volume) hS.strip.lo_lt_hi.le fun y _ => mul_self_nonneg (qn y); linarith
        have hPP_nn : 0 ≤ S.ip Pn Pn := by
          unfold Shear.ip; have := intervalIntegral.integral_nonneg (μ := volume) hS.strip.lo_lt_hi.le fun y _ => mul_self_nonneg (Pn y); linarith
        -- `|S.ip qn S.u| ≤ √(S.ip qn qn)` by Cauchy-Schwarz on `[lo, hi]`
        have hu_cs : S.ip qn S.u * S.ip S.u qn ≤ S.ip qn qn := by
          have hsym : S.ip qn S.u = S.ip S.u qn := by
            unfold Shear.ip; congr 1; exact intervalIntegral.integral_congr fun y _ => mul_comm _ _
          rw [hsym, ← sq]
          have hnsq_pos : 0 < S.P.normSqφ := by
            unfold Profile.normSqφ
            have hcont : ContinuousOn (fun y => S.P.φ y ^ 2) (Icc S.P.lo S.P.hi) :=
              (hS.strip.φ_smooth.continuous.pow 2).continuousOn
            set mid := (S.P.lo + S.P.hi) / 2
            have hmid : mid ∈ Ioo S.P.lo S.P.hi := ⟨by dsimp [mid]; linarith [hS.strip.lo_lt_hi], by dsimp [mid]; linarith [hS.strip.lo_lt_hi]⟩
            have := intervalIntegral.integral_pos hS.strip.lo_lt_hi hcont (fun _ _ => sq_nonneg _)
              ⟨mid, Ioo_subset_Icc_self hmid, sq_pos_of_pos (hS.strip.φ_pos mid hmid)⟩
            linarith
          have hu_L2 : S.L2 S.u := by
            have hcont : Continuous S.u := hS.strip.φ_smooth.continuous.div_const _
            obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := S.P.Eplus) hcont.continuousOn
            have : IsFiniteMeasure (volume.restrict S.P.Eplus) := ⟨by simp [Profile.Eplus, Real.volume_Icc]⟩
            exact MemLp.of_bound hcont.aestronglyMeasurable M ((ae_restrict_mem measurableSet_Icc).mono fun y hy => hM y hy)
          have hu_ip : S.ip S.u S.u = 1 := by
            unfold Shear.ip Shear.u
            have hsq' : ∀ y, S.P.φ y / √S.P.normSqφ * (S.P.φ y / √S.P.normSqφ) = S.P.φ y ^ 2 / S.P.normSqφ :=
              fun y => by rw [← sq, div_pow, sq_sqrt hnsq_pos.le]
            simp_rw [hsq', intervalIntegral.integral_div]
            unfold Profile.normSqφ at hnsq_pos ⊢
            have hne : ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 ≠ 0 := by linarith
            field_simp [hne]
          -- `S.ip (qn - c * u) (qn - c * u) ≥ 0` with `c = S.ip S.u qn`
          set α0 := S.ip S.u qn
          have hnn : 0 ≤ S.ip (fun y => qn y - α0 * S.u y) (fun y => qn y - α0 * S.u y) := by
            unfold Shear.ip; have := intervalIntegral.integral_nonneg (μ := volume) hS.strip.lo_lt_hi.le fun y _ => mul_self_nonneg (qn y - α0 * S.u y); linarith
          have hi_qq : IntervalIntegrable (fun y => qn y * qn y) volume S.P.lo S.P.hi :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hS.strip.lo_lt_hi.le).mpr (hcrit.q_L2.integrable_mul hcrit.q_L2)
          have hi_qu : IntervalIntegrable (fun y => S.u y * qn y) volume S.P.lo S.P.hi :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hS.strip.lo_lt_hi.le).mpr (hu_L2.integrable_mul hcrit.q_L2)
          have hi_uu : IntervalIntegrable (fun y => S.u y * S.u y) volume S.P.lo S.P.hi :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hS.strip.lo_lt_hi.le).mpr (hu_L2.integrable_mul hu_L2)
          have hexp : S.ip (fun y => qn y - α0 * S.u y) (fun y => qn y - α0 * S.u y) =
              S.ip qn qn - 2 * α0 * S.ip S.u qn + α0 ^ 2 * S.ip S.u S.u := by
            unfold Shear.ip
            have h1 : (fun y => (qn y - α0 * S.u y) * (qn y - α0 * S.u y)) =
                fun y => (qn y * qn y - (2 * α0) * (S.u y * qn y)) + α0 ^ 2 * (S.u y * S.u y) := by ext y; ring
            rw [h1, intervalIntegral.integral_add (hi_qq.sub (hi_qu.const_mul _)) (hi_uu.const_mul _),
              intervalIntegral.integral_sub hi_qq (hi_qu.const_mul _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
            ring
          rw [hexp, hu_ip] at hnn; dsimp [α0] at hnn; nlinarith
        have hm_le : S.mstar κ 0 ≤ M_mstar := by
          unfold Shear.mstar; rw [add_zero, mul_one]
          have hnsq_nn : 0 ≤ S.P.normSqφ := by
            unfold Profile.normSqφ
            have := intervalIntegral.integral_nonneg (μ := volume) hS.strip.lo_lt_hi.le fun y _ => sq_nonneg (S.P.φ y); linarith
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact max_le_max (log_le_log (by positivity) (one_div_le_one_div_of_le hδ_mid hκ_mid1)) le_rfl
        have h1_le : 1 ≤ (|C| + M_mstar + 1) * S.ip qn qn := by
          have htri : 1 - S.mstar κ 0 * (S.ip qn S.u * S.ip S.u qn) ≤ |-1 + S.mstar κ 0 * S.ip qn S.u * S.ip S.u qn| := by
            have := neg_le_abs (-1 + S.mstar κ 0 * S.ip qn S.u * S.ip S.u qn)
            linarith
          have hA' : |-1 + S.mstar κ 0 * S.ip qn S.u * S.ip S.u qn| ≤ |C| * S.ip qn qn := by
            calc |-1 + S.mstar κ 0 * S.ip qn S.u * S.ip S.u qn| ≤ C * √(S.ip qn qn) * √(S.ip qn qn) := hA
              _ = C * S.ip qn qn := by rw [mul_assoc, mul_self_sqrt hqq_nn]
              _ ≤ |C| * S.ip qn qn := mul_le_mul_of_nonneg_right (le_abs_self C) hqq_nn
          have hm_nn : 0 ≤ S.mstar κ 0 := by
            unfold Shear.mstar
            have hnsq_nn : 0 ≤ S.P.normSqφ := by
              unfold Profile.normSqφ
              have := intervalIntegral.integral_nonneg (μ := volume) hS.strip.lo_lt_hi.le fun y _ => sq_nonneg (S.P.φ y); linarith
            positivity
          have hprod_le : S.mstar κ 0 * (S.ip qn S.u * S.ip S.u qn) ≤ M_mstar * S.ip qn qn :=
            (mul_le_mul_of_nonneg_left hu_cs hm_nn).trans (mul_le_mul_of_nonneg_right hm_le hqq_nn)
          nlinarith
        have hzqq : z * S.ip qn qn ≤ 2 * (|C_aw| + 1) := by
          have hPP_nn : 0 ≤ S.ip Pn Pn := by
            unfold Shear.ip
            have := intervalIntegral.integral_nonneg (μ := volume) hS.strip.lo_lt_hi.le fun y _ => mul_self_nonneg (Pn y)
            linarith
          have : S.projNorm z qn Pn ≤ |C_aw| + 1 := (hpn_aw.trans (le_abs_self C_aw)).trans (by linarith)
          unfold Shear.projNorm at this
          nlinarith [hcrit.z_pos]
        have hz3 : z ≤ 2 * (|C_aw| + 1) * (|C| + M_mstar + 1) := by
          have h1 := mul_le_mul_of_nonneg_left h1_le hcrit.z_pos.le
          have h2 := mul_le_mul_of_nonneg_right hzqq (by positivity : 0 ≤ |C| + M_mstar + 1)
          linarith
        exact hz3.trans (by dsimp [C_z]; linarith [le_max_right (max (|C_sm| * (κ₀ + 1)) (|C_up| * √S.lamC / (S.lamC - δ_up))) (2 * (|C_aw| + 1) * (|C| + M_mstar + 1))])
  -- Lower bound `c_κ / lv.L ^ 12 ≤ κ`
  have hκ_lo : c_κ / lv.L ^ 12 ≤ κ := by
    have hsig_eq : S.sigma κ 0 = κ * z := rfl
    have h1 : lamf / lv.L ^ 12 ≤ κ * C_z := by
      calc lamf / lv.L ^ 12 = lv.h lamf := rfl
        _ ≤ κ * z := hsig_le
        _ ≤ κ * C_z := mul_le_mul_of_nonneg_left hz_le hκ_pos.le
    have h2 : S.lamC / 2 / lv.L ^ 12 ≤ lamf / lv.L ^ 12 :=
      div_le_div_of_nonneg_right hlamf_lo (by positivity)
    dsimp [c_κ]
    rw [div_div, div_le_iff₀ (by positivity)]
    have h3 : S.lamC / 2 / lv.L ^ 12 ≤ κ * C_z := h2.trans h1
    rw [div_div, div_le_iff₀ (by positivity)] at h3
    linarith
  -- Upper bound `S.projNorm z qn Pn ≤ C_proj * lv.L ^ 12`
  have hL12_ge1 : 1 ≤ lv.L ^ 12 := one_le_pow₀ hL1
  have hproj_le : S.projNorm z qn Pn ≤ C_proj * lv.L ^ 12 := by
    by_cases h1 : κ ≤ κ₀
    · obtain ⟨z', q', P', h', _, _, hpn, _⟩ := hsm κ hκ_pos h1
      rw [(hproj_eq h').2]
      calc S.projNorm z' q' P' ≤ C_sm / κ := hpn
        _ ≤ |C_sm| / κ := div_le_div_of_nonneg_right (le_abs_self C_sm) hκ_pos.le
        _ ≤ |C_sm| / (c_κ / lv.L ^ 12) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hκ_lo
        _ = (|C_sm| / c_κ) * lv.L ^ 12 := by field_simp
        _ ≤ C_proj * lv.L ^ 12 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [C_proj]
            linarith [le_max_left (|C_sm| / c_κ) (2 * (|C_up| + 1) ^ 2 / S.lamC),
              le_max_left (max (|C_sm| / c_κ) (2 * (|C_up| + 1) ^ 2 / S.lamC)) (|C_aw| + 1)]
    · by_cases h2 : S.lamC - δ_up ≤ κ
      · obtain ⟨z', q', P', h', _, hkz, hpn⟩ := hup κ h2 hκ_lt
        obtain ⟨hzz, hpe⟩ := hproj_eq h'
        rw [hpe]; rw [← hzz] at hkz
        have hCup1 : 0 < |C_up| + 1 := by positivity
        have hsq_pos : 0 < √(S.lamC - κ) := sqrt_pos.mpr (by linarith)
        have hsq_lo : S.lamC / (2 * (|C_up| + 1)) / lv.L ^ 12 ≤ √(S.lamC - κ) := by
          have h1' : S.lamC / 2 / lv.L ^ 12 ≤ (|C_up| + 1) * √(S.lamC - κ) := by
            calc S.lamC / 2 / lv.L ^ 12 ≤ lamf / lv.L ^ 12 := div_le_div_of_nonneg_right hlamf_lo (by positivity)
              _ ≤ κ * z := hsig_le
              _ ≤ C_up * √(S.lamC - κ) := hkz
              _ ≤ (|C_up| + 1) * √(S.lamC - κ) := mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_up]) hsq_pos.le
          rw [div_div, div_le_iff₀ (by positivity)]
          rw [div_div, div_le_iff₀ (by positivity)] at h1'
          linarith
        calc S.projNorm z' q' P' ≤ C_up / √(S.lamC - κ) := hpn
          _ ≤ (|C_up| + 1) / √(S.lamC - κ) := div_le_div_of_nonneg_right (by linarith [le_abs_self C_up]) hsq_pos.le
          _ ≤ (|C_up| + 1) / (S.lamC / (2 * (|C_up| + 1)) / lv.L ^ 12) :=
              div_le_div_of_nonneg_left hCup1.le (by positivity) hsq_lo
          _ = (2 * (|C_up| + 1) ^ 2 / S.lamC) * lv.L ^ 12 := by field_simp
          _ ≤ C_proj * lv.L ^ 12 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              dsimp [C_proj]
              linarith [le_max_right (|C_sm| / c_κ) (2 * (|C_up| + 1) ^ 2 / S.lamC),
                le_max_left (max (|C_sm| / c_κ) (2 * (|C_up| + 1) ^ 2 / S.lamC)) (|C_aw| + 1)]
      · push Not at h1 h2
        have hpn_aw := haw κ z qn Pn (le_trans hδ_le_κ₀ h1.le) (by linarith [hδ_le_up]) hcrit
        calc S.projNorm z qn Pn ≤ |C_aw| + 1 := (hpn_aw.trans (le_abs_self C_aw)).trans (by linarith)
          _ ≤ (|C_aw| + 1) * lv.L ^ 12 := by nlinarith [abs_nonneg C_aw]
          _ ≤ C_proj * lv.L ^ 12 := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              dsimp [C_proj]
              linarith [le_max_right (max (|C_sm| / c_κ) (2 * (|C_up| + 1) ^ 2 / S.lamC)) (|C_aw| + 1)]
  exact ⟨hcrit, hκ_pos, hκ_lt, hnN_le2, hz_le, hκ_lo, hproj_le⟩

set_option maxHeartbeats 600000 in
/-- **(e:liftbound)** (lines 1600–1604): on the prescribed modes
`‖𝒫‖_{2→2} + ‖𝒵‖_{L²→H^m} ≤ L^{C_m}`, uniformly in `N` and `𝒜₊`. The bound for `𝒫` is stated
for the map from a graph `f` with `‖sg φ f‖₂ ≤ A` (we use `‖f‖₂ ≤ A`) to the function
`𝒫(sg φ f)`. -/
theorem lift_bound (hS : GoodShear S c C) (m : ℕ) :
    ∃ Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
      (∀ (α β : ℕ → ℝ) (A : ℝ), HmLe N S.P 0 (ranP S lamf N Ap α β) A →
        HmLe N S.P m (liftZ S lamf N Ap α β) (lv.L ^ Cm * A)) ∧
      ∀ (f : ℝ × ℝ → ℝ) (α β : ℕ → ℝ) (A : ℝ), PerX N f → HmLe N S.P 0 f A →
        ProjEq S lamf N Ap f α β → HmLe N S.P 0 (ranP S lamf N Ap α β) (lv.L ^ Cm * A) := by
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hlt : S.P.lo < S.P.hi := hS.strip.lo_lt_hi
  obtain ⟨C_z, c_κ, C_proj, hCz_pos, hcκ_pos, hCproj_pos, hspec⟩ := ap_spectral_bounds hS
  -- Smoothness and parity of `S.U = stripU S.P`
  have hφ_supp : ∀ y, y ∉ PassageAux.symE S.P.lo S.P.hi → S.P.φ y = 0 := fun y hy => by
    rcases le_total 0 y with h0 | h0
    · apply hS.strip.φ_zero y h0
      intro hmem; exact hy ⟨by rw [abs_of_nonneg h0]; exact hmem.1.le, by rw [abs_of_nonneg h0]; exact hmem.2.le⟩
    · rw [← hS.strip.φ_even y]
      apply hS.strip.φ_zero (-y) (by linarith)
      intro hmem; exact hy ⟨by rw [abs_of_nonpos h0]; exact hmem.1.le, by rw [abs_of_nonpos h0]; exact hmem.2.le⟩
  have hU_cd : ContDiff ℝ ∞ S.U := by
    rw [hS.hU]; unfold stripU Profile.p
    exact PassageAux.stripU_contDiff_raw hlo hlt hS.strip.φ_smooth hφ_supp
  have hU_odd : ∀ y, S.U (-y) = -S.U y := fun y => by
    rw [hS.hU]; exact (flat_velocity_deriv S.P hS.strip).2.2 y
  obtain ⟨C_boot, hCboot_pos, hboot⟩ := PassageAux.waveF_smooth_bootstrap hlo hlt hS.c_pos hCz_pos
    hS.strip.φ_smooth hS.strip.φ_even hφ_supp hU_cd hU_odd hS.U_lower m
  -- Uniform bound on `|φ|` on `S.P.E`
  obtain ⟨Mφ', hMφ'⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc S.P.lo S.P.hi)
    hS.strip.φ_smooth.continuous.continuousOn
  set Mφ := max Mφ' 1
  have hMφ_pos : 0 < Mφ := by positivity
  have hφ_bd_E : ∀ y ∈ S.P.E, |S.P.φ y| ≤ Mφ := fun y hy => by
    rcases le_total 0 y with h0 | h0
    · have hy' : y ∈ Icc S.P.lo S.P.hi := by rwa [Profile.E, mem_ofPred_eq, abs_of_nonneg h0] at hy
      exact (show |S.P.φ y| ≤ Mφ' by simpa [Real.norm_eq_abs] using hMφ' y hy').trans (le_max_left _ _)
    · have hy' : -y ∈ Icc S.P.lo S.P.hi := by rwa [Profile.E, mem_ofPred_eq, abs_of_nonpos h0] at hy
      rw [← hS.strip.φ_even y]
      exact (show |S.P.φ (-y)| ≤ Mφ' by simpa [Real.norm_eq_abs] using hMφ' (-y) hy').trans (le_max_left _ _)
  -- Constants for `L₀` and `Cm`
  set C_κ := 1 + c_κ ^ (-(1 / 8 : ℝ))
  have hCκ_pos : 0 < C_κ := by positivity
  set K_part1 := ((m + 1 : ℝ) * 2 ^ m) * √(8 * (S.P.hi - S.P.lo)) * C_boot * C_κ ^ (2 * m + 2)
  set K_part2 := √2 * Mφ * C_proj
  set K_tot := max K_part1 K_part2 + 1
  have hKtot_pos : 0 < K_tot := by positivity
  set Cm : ℝ := max (4 * (m : ℝ) + 5) 13
  set L₀ : ℝ := max 2 K_tot
  refine ⟨Cm, L₀, fun lv lamf q Pv N Ap hL _ htuned hN hAp => ?_⟩
  have hL1 : 1 ≤ lv.L := le_trans (by dsimp [L₀]; linarith [le_max_left (2 : ℝ) K_tot]) hL
  have hLpos : 0 < lv.L := lt_of_lt_of_le zero_lt_one hL1
  have hKtot_le_L : K_tot ≤ lv.L := le_trans (le_max_right _ _) hL
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hAp_pos : ∀ n ∈ Ap, 1 ≤ n := fun n hn => (hAp n hn).1
  have hAp_spec : ∀ n ∈ Ap,
      let κ := lamf * n / N
      let z := S.zOf κ 0
      let qn := S.qOf κ 0
      let Pn := S.pOf κ 0
      S.IsCritical κ 0 z qn Pn ∧ 0 < κ ∧ κ < S.lamC ∧ (n : ℝ) / (N : ℝ) ≤ 2 ∧
      z ≤ C_z ∧ c_κ / lv.L ^ 12 ≤ κ ∧ S.projNorm z qn Pn ≤ C_proj * lv.L ^ 12 :=
    fun n hn => hspec lv lamf q Pv N Ap hL1 htuned hN hAp n hn
  have hAp_L2 : ∀ n ∈ Ap, S.L2 (S.qOf (lamf * n / N) 0) ∧ S.L2 (S.pOf (lamf * n / N) 0) := fun n hn =>
    ⟨(hAp_spec n hn).1.q_L2, (hAp_spec n hn).1.P_L2⟩
  -- Helper: `HmLe N S.P 0 g A` implies `MemLp g 2 (cylMeasure N S.P)` and `∫ g² ≤ A²`
  have hHm0_L2 : ∀ (g : ℝ × ℝ → ℝ) (A : ℝ), HmLe N S.P 0 g A →
      MemLp g 2 (cylMeasure N S.P) ∧ (∫ p, g p ^ 2 ∂(cylMeasure N S.P)) ≤ A ^ 2 := by
    intro g A ⟨hg_int, hsq⟩
    have hweak : ∀ ψ : ℝ × ℝ → ℝ, PassageAux.IsCylTest N S.P.lo S.P.hi ψ →
        (∫ p, ψ p ^ 2 ∂(PassageAux.cylMeas N S.P.lo S.P.hi)) ≤ 1 →
        |∫ p, g p * ψ p ∂(PassageAux.cylMeas N S.P.lo S.P.hi)| ≤ |A| := by
      intro ψ hψ hψ1
      have hψ_t : IsTest N S.P ψ := hψ
      have hle_i : weakL2 N S.P 0 0 g ^ 2 ≤ ENNReal.ofReal (A ^ 2) := by
        simpa [HmLe, HmLeJ, hmSq] using hsq
      have h1 : ENNReal.ofReal |∫ p, g p * dxy 0 0 ψ p ∂(cylMeasure N S.P)| ≤ weakL2 N S.P 0 0 g :=
        le_iSup (fun φ : {φ : ℝ × ℝ → ℝ // IsTest N S.P φ ∧ ∫ q, φ q ^ 2 ∂(cylMeasure N S.P) ≤ 1} =>
          ENNReal.ofReal |∫ q, g q * dxy 0 0 φ.1 q ∂(cylMeasure N S.P)|) ⟨ψ, hψ_t, hψ1⟩
      have h2 : ENNReal.ofReal |∫ p, g p * ψ p ∂(cylMeasure N S.P)| ^ 2 ≤ ENNReal.ofReal (|A| ^ 2) := by
        have hd0 : ∀ p, dxy 0 0 ψ p = ψ p := PassageAux.dxyRaw_zero_zero ψ
        simp_rw [hd0] at h1
        rw [sq_abs]
        exact (pow_le_pow_left h1 2).trans hle_i
      rw [← ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h2
      exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mp h2
    obtain ⟨hmem, hle⟩ := PassageAux.L2_le_of_weakL2_raw hNpos hlo hlt (abs_nonneg A) hg_int hweak
    rw [sq_abs] at hle
    exact ⟨hmem, hle⟩
  constructor
  · -- Part 1: `HmLe 0 (ranP ...) A → HmLe m (liftZ ...) (lv.L ^ Cm * A)`
    intro α β A hranP_hm
    obtain ⟨_, hL2_ranP⟩ := hHm0_L2 (ranP S lamf N Ap α β) A hranP_hm
    obtain ⟨_, hranP_eq⟩ := ranP_L2_eq hS hN hAp_pos hAp_L2 α β
    rw [hranP_eq] at hL2_ranP
    -- Build smooth `C^m` vertical profiles `F_re_n, F_im_n` for each `n ∈ Ap`
    have hex_F : ∀ n ∈ Ap, ∃ F_re F_im : ℝ → ℝ,
        ContDiff ℝ (m : ℕ) F_re ∧ ContDiff ℝ (m : ℕ) F_im ∧
        (∀ y ∈ S.P.E,
          F_re y = (S.zOf (lamf * n / N) 0)⁻¹ *
            waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y ∧
          F_im y = (S.zOf (lamf * n / N) 0)⁻¹ *
            waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y) ∧
        ∀ j ≤ m, ∀ y ∈ S.P.E,
          |iteratedDeriv j F_re y| ≤ C_boot * (C_κ * lv.L ^ 2) ^ (2 * m + 2) *
            √(S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
              S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0)) ∧
          |iteratedDeriv j F_im y| ≤ C_boot * (C_κ * lv.L ^ 2) ^ (2 * m + 2) *
            √(S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
              S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0)) := by
      intro n hn
      obtain ⟨hcr, hκ_pos, _, _, hz_le, hκ_lo, _⟩ := hAp_spec n hn
      set κ := lamf * n / N
      set z := S.zOf κ 0
      set qn := S.qOf κ 0
      set Pn := S.pOf κ 0
      have heqD' : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
          S.U y * qn y - S.P.φ y * PassageAux.GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * qn t) y = -z * Pn y := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hcr.eqD] with y hy hD
        have hUpos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
        have hUB : |S.UB 0 y| = S.U y := by unfold Shear.UB; rw [zero_mul, add_zero, abs_of_pos hUpos]
        have hG : S.Gev κ (fun t => S.P.φ t * qn t) y = PassageAux.GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * qn t) y := by
          unfold Shear.Gev PassageAux.GevRaw; rw [hS.hg]; rfl
        unfold Shear.opD at hD; rw [hUB, hG] at hD; exact hD
      have heqK' : ∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)),
          S.U y * Pn y - S.P.φ y * PassageAux.GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * Pn t) y = z * qn y := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hcr.eqK] with y hy hK
        have hUpos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
        have hUB : |S.UB 0 y| = S.U y := by unfold Shear.UB; rw [zero_mul, add_zero, abs_of_pos hUpos]
        have hG : S.God κ (fun t => S.P.φ t * Pn t) y = PassageAux.GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * Pn t) y := by
          unfold Shear.God PassageAux.GodRaw; rw [hS.hg]; rfl
        unfold Shear.opK at hK; rw [hUB, hG] at hK; exact hK
      obtain ⟨F_re, F_im, hre_cd, him_cd, hval, hbd⟩ := hboot κ z qn Pn hκ_pos hcr.z_pos hz_le
        hcr.q_L2 hcr.P_L2 heqD' heqK'
      have hK_le : 1 + κ ^ (-(1 / 8 : ℝ)) ≤ C_κ * lv.L ^ 2 := by
        have h1 : κ ^ (-(1 / 8 : ℝ)) ≤ (c_κ / lv.L ^ 12) ^ (-(1 / 8 : ℝ)) := by
          rw [Real.rpow_neg hκ_pos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hκ_lo (by norm_num))
        have h2 : (c_κ / lv.L ^ 12) ^ (-(1 / 8 : ℝ)) = c_κ ^ (-(1 / 8 : ℝ)) * lv.L ^ (3 / 2 : ℝ) := by
          rw [div_eq_mul_inv, Real.mul_rpow hcκ_pos.le (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
          congr 2; norm_num
        have hL32 : lv.L ^ (3 / 2 : ℝ) ≤ lv.L ^ 2 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        have hL2_ge1 : 1 ≤ lv.L ^ 2 := one_le_pow₀ hL1
        rw [h2] at h1
        dsimp [C_κ]
        nlinarith [Real.rpow_nonneg hcκ_pos.le (-(1 / 8 : ℝ))]
      have hsq_eq : 2 * (∫ t in S.P.lo..S.P.hi, qn t ^ 2) + 2 * (∫ t in S.P.lo..S.P.hi, Pn t ^ 2) =
          S.ip qn qn + S.ip Pn Pn := by
        unfold Shear.ip
        have hq' : (fun t => qn t ^ 2) = fun t => qn t * qn t := by ext t; ring
        have hP' : (fun t => Pn t ^ 2) = fun t => Pn t * Pn t := by ext t; ring
        rw [hq', hP']
      refine ⟨F_re, F_im, hre_cd, him_cd, fun y hy => ?_, fun j hj y hy => ?_⟩
      · obtain ⟨h1, h2⟩ := hval y hy
        have hz0 : z ≠ 0 := hcr.z_pos.ne'
        have hGev_eq : S.Gev κ (fun t => S.P.φ t * qn t) |y| = PassageAux.GevRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * qn t) |y| := by
          unfold Shear.Gev PassageAux.GevRaw; rw [hS.hg]; rfl
        have hGod_eq : S.God κ (fun t => S.P.φ t * Pn t) |y| = PassageAux.GodRaw κ S.P.lo S.P.hi (fun t => S.P.φ t * Pn t) |y| := by
          unfold Shear.God PassageAux.GodRaw; rw [hS.hg]; rfl
        unfold waveFre waveFim; rw [hGev_eq, hGod_eq, h1, h2]
        exact ⟨by field_simp [hz0], by field_simp [hz0]⟩
      · obtain ⟨h1, h2⟩ := hbd j hj y hy
        rw [hsq_eq] at h1 h2
        have hpow_le : (1 + κ ^ (-(1 / 8 : ℝ))) ^ (2 * m + 2) ≤ (C_κ * lv.L ^ 2) ^ (2 * m + 2) :=
          pow_le_pow_left₀ (by positivity) hK_le _
        have hmul_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hCboot_pos.le)
          (sqrt_nonneg (S.ip qn qn + S.ip Pn Pn))
        exact ⟨h1.trans hmul_le, h2.trans hmul_le⟩
    classical
    let F_re : ℕ → ℝ → ℝ := fun n => if h : n ∈ Ap then (hex_F n h).choose else 0
    let F_im : ℕ → ℝ → ℝ := fun n => if h : n ∈ Ap then (hex_F n h).choose_spec.choose else 0
    let a_coef : ℕ → ℝ → ℝ := fun n y => α n * F_re n y - β n * F_im n y
    let b_coef : ℕ → ℝ → ℝ := fun n y => -(β n * F_re n y + α n * F_im n y)
    have hF_spec : ∀ n (hn : n ∈ Ap),
        ContDiff ℝ (m : ℕ) (F_re n) ∧ ContDiff ℝ (m : ℕ) (F_im n) ∧
        (∀ y ∈ S.P.E,
          F_re n y = (S.zOf (lamf * n / N) 0)⁻¹ *
            waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y ∧
          F_im n y = (S.zOf (lamf * n / N) 0)⁻¹ *
            waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) y) ∧
        ∀ j ≤ m, ∀ y ∈ S.P.E,
          |iteratedDeriv j (F_re n) y| ≤ C_boot * (C_κ * lv.L ^ 2) ^ (2 * m + 2) *
            √(S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
              S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0)) ∧
          |iteratedDeriv j (F_im n) y| ≤ C_boot * (C_κ * lv.L ^ 2) ^ (2 * m + 2) *
            √(S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
              S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0)) := fun n hn => by
      simp only [F_re, F_im, hn, ↓reduceDIte]; exact (hex_F n hn).choose_spec.choose_spec
    have hab_cd : ∀ n ∈ Ap, ContDiff ℝ (m : ℕ) (a_coef n) ∧ ContDiff ℝ (m : ℕ) (b_coef n) := fun n hn =>
      ⟨((contDiff_const.mul (hF_spec n hn).1).sub (contDiff_const.mul (hF_spec n hn).2.1)),
       ((contDiff_const.mul (hF_spec n hn).1).add (contDiff_const.mul (hF_spec n hn).2.1)).neg⟩
    have hlift_eq_sum : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        liftZ S lamf N Ap α β p =
        ∑ n ∈ Ap, (a_coef n p.2 * cos (n * p.1 / N) + b_coef n p.2 * sin (n * p.1 / N)) := by
      intro p hp
      unfold liftZ
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨h1, h2⟩ := (hF_spec n hn).2.2.1 p.2 hp
      dsimp [a_coef, b_coef]; rw [h1, h2]; ring
    -- Integrability of `liftZ` on `cylMeasure N S.P` (continuous on compact `Icc × S.P.E`!)
    have hlift_int : Integrable (liftZ S lamf N Ap α β) (cylMeasure N S.P) := by
      have hE_eq' : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := PassageAux.symE_eq_union hlo
      have hE_meas' : MeasurableSet S.P.E := by rw [hE_eq']; exact measurableSet_Icc.union measurableSet_Icc
      have hcont : Continuous (fun p : ℝ × ℝ => ∑ n ∈ Ap, (a_coef n p.2 * cos (n * p.1 / N) + b_coef n p.2 * sin (n * p.1 / N))) := by
        have hterm_c : ∀ n ∈ Ap, Continuous (fun p : ℝ × ℝ => a_coef n p.2 * cos (n * p.1 / N) + b_coef n p.2 * sin (n * p.1 / N)) := fun n hn =>
          (((hab_cd n hn).1.continuous.comp continuous_snd).mul (by fun_prop)).add
            (((hab_cd n hn).2.continuous.comp continuous_snd).mul (by fun_prop))
        have hsum_c : ∀ s : Finset ℕ, (∀ n ∈ s, Continuous (fun p : ℝ × ℝ => a_coef n p.2 * cos (n * p.1 / N) + b_coef n p.2 * sin (n * p.1 / N))) →
            Continuous (fun p : ℝ × ℝ => ∑ n ∈ s, (a_coef n p.2 * cos (n * p.1 / N) + b_coef n p.2 * sin (n * p.1 / N))) := by
          intro s; induction s using Finset.induction_on with
          | empty => intro _; simpa using continuous_const
          | insert a s ha ih =>
            intro hs
            have h1 := hs a (Finset.mem_insert_self a s)
            have h2 := ih fun n hn => hs n (Finset.mem_insert_of_mem hn)
            simp_rw [Finset.sum_insert ha]
            exact h1.add h2
        exact hsum_c Ap hterm_c
      have hE_comp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := by
        rw [hE_eq']
        exact isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
      obtain ⟨M_l, hM_l⟩ := hE_comp.exists_bound_of_continuousOn hcont.continuousOn
      have hfin : IsFiniteMeasure (cylMeasure N S.P) := PassageAux.isFiniteMeasure_cylMeas hlo
      have hsum_int : Integrable (fun p : ℝ × ℝ => ∑ n ∈ Ap, (a_coef n p.2 * cos (n * p.1 / N) + b_coef n p.2 * sin (n * p.1 / N)))
          (cylMeasure N S.P) := by
        refine (integrable_const (max M_l 0)).mono' hcont.aestronglyMeasurable ?_
        have hmem_ae : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N S.P), p ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ S.P.E := by
          have h1 : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N S.P), p.1 ∈ Icc (0 : ℝ) (2 * π * N) :=
            Measure.quasiMeasurePreserving_fst.ae
              ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx)
          have h2 : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N S.P), p.2 ∈ S.P.E :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas')
          filter_upwards [h1, h2] with p h1p h2p
          exact ⟨h1p, h2p⟩
        filter_upwards [hmem_ae] with p hp
        exact (hM_l p hp).trans (le_max_left _ _)
      refine hsum_int.congr ?_
      have h2 : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N S.P), p.2 ∈ S.P.E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas')
      filter_upwards [h2] with p hp
      exact (hlift_eq_sum p hp).symm
    -- Bound each `weakL2 N S.P i j (liftZ ...)` for `i + j ≤ m`
    set M_boot := C_boot * (C_κ * lv.L ^ 2) ^ (2 * m + 2)
    have hweak_ij : ∀ i j : ℕ, i + j ≤ m →
        weakL2 N S.P i j (liftZ S lamf N Ap α β) ^ 2 ≤
          ENNReal.ofReal ((2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A) ^ 2) := by
      intro i j hij
      have hle_single : weakL2 N S.P i j (liftZ S lamf N Ap α β) ≤
          ENNReal.ofReal (2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * |A|) := by
        unfold weakL2
        refine iSup_le fun ⟨ψ, hψ_t, hψ1⟩ => ENNReal.ofReal_le_ofReal ?_
        -- Replace `liftZ` by the smooth trig sum on `S.P.E`
        have hint_eq : (∫ p, liftZ S lamf N Ap α β p * dxy i j ψ p ∂(cylMeasure N S.P)) =
            ∫ p, (∑ n ∈ Ap, (a_coef n p.2 * cos (n * p.1 / N) + b_coef n p.2 * sin (n * p.1 / N))) *
              PassageAux.dxyRaw i j ψ p ∂(PassageAux.cylMeas N S.P.lo S.P.hi) := by
          refine integral_congr_ae ?_
          have hE_meas' : MeasurableSet S.P.E := by
            change MeasurableSet (PassageAux.symE S.P.lo S.P.hi)
            rw [PassageAux.symE_eq_union hlo]; exact measurableSet_Icc.union measurableSet_Icc
          have h2 : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N S.P), p.2 ∈ S.P.E :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas')
          filter_upwards [h2] with p hp
          rw [hlift_eq_sum p hp]; rfl
        rw [hint_eq]
        have hibp := PassageAux.abs_integral_trigSum_dxy_le hN hlo hlt Ap hAp_pos a_coef b_coef i j
          (fun n hn => (hab_cd n hn).1.of_le (by norm_cast; omega))
          (fun n hn => (hab_cd n hn).2.of_le (by norm_cast; omega)) hψ_t hψ1
        -- Bound the RHS of `hibp` by `2 ^ m * √(8 * (hi - lo)) * M_boot * |A|`
        have hmode_bd : ∀ n ∈ Ap,
            ((n : ℝ) / (N : ℝ)) ^ (2 * i) *
              (∫ y in PassageAux.symE S.P.lo S.P.hi, (iteratedDeriv j (a_coef n) y ^ 2 + iteratedDeriv j (b_coef n) y ^ 2)) ≤
            (4 : ℝ) ^ m * (8 * (S.P.hi - S.P.lo)) * M_boot ^ 2 *
              ((α n ^ 2 + β n ^ 2) *
                (S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
                 S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0))) := by
          intro n hn
          have hnN2 : (n : ℝ) / (N : ℝ) ≤ 2 := (hAp_spec n hn).2.2.2.1
          have hfreq_le : ((n : ℝ) / (N : ℝ)) ^ (2 * i) ≤ (4 : ℝ) ^ m := by
            calc ((n : ℝ) / (N : ℝ)) ^ (2 * i) ≤ 2 ^ (2 * i) := pow_le_pow_left₀ (by positivity) hnN2 _
              _ = (4 : ℝ) ^ i := by rw [pow_mul]; norm_num
              _ ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
          have hE_eq : PassageAux.symE S.P.lo S.P.hi = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi :=
            PassageAux.symE_eq_union hlo
          have hE_meas : MeasurableSet (PassageAux.symE S.P.lo S.P.hi) := by
            rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
          have hvol_E : (volume (PassageAux.symE S.P.lo S.P.hi)).toReal = 2 * (S.P.hi - S.P.lo) := by
            have hdj : Disjoint (Icc (-S.P.hi) (-S.P.lo)) (Icc S.P.lo S.P.hi) :=
              Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
            rw [hE_eq, measure_union hdj measurableSet_Icc, ENNReal.toReal_add (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc]),
              Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
            ring
          set Nn := S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
            S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0)
          have hNn_nn : 0 ≤ Nn := by
            dsimp [Nn]; unfold Shear.ip
            have h1 := intervalIntegral.integral_nonneg (μ := volume) hlt.le fun y _ => mul_self_nonneg (S.qOf (lamf * n / N) 0 y)
            have h2 := intervalIntegral.integral_nonneg (μ := volume) hlt.le fun y _ => mul_self_nonneg (S.pOf (lamf * n / N) 0 y)
            linarith
          have hpt : ∀ y ∈ PassageAux.symE S.P.lo S.P.hi,
              iteratedDeriv j (a_coef n) y ^ 2 + iteratedDeriv j (b_coef n) y ^ 2 ≤
                4 * M_boot ^ 2 * ((α n ^ 2 + β n ^ 2) * Nn) := by
            intro y hy
            have hre_cd : ContDiff ℝ (j : ℕ) (F_re n) := (hF_spec n hn).1.of_le (by norm_cast; omega)
            have him_cd : ContDiff ℝ (j : ℕ) (F_im n) := (hF_spec n hn).2.1.of_le (by norm_cast; omega)
            have ha_der : iteratedDeriv j (a_coef n) y =
                α n * iteratedDeriv j (F_re n) y - β n * iteratedDeriv j (F_im n) y := by
              have hfun : a_coef n = (fun t => α n * F_re n t) - (fun t => β n * F_im n t) := rfl
              rw [hfun, iteratedDeriv_sub ((contDiff_const.mul hre_cd).contDiffAt) ((contDiff_const.mul him_cd).contDiffAt),
                iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
            have hb_der : iteratedDeriv j (b_coef n) y =
                -(β n * iteratedDeriv j (F_re n) y + α n * iteratedDeriv j (F_im n) y) := by
              have hfun : b_coef n = -((fun t => β n * F_re n t) + (fun t => α n * F_im n t)) := rfl
              rw [hfun, iteratedDeriv_neg,
                iteratedDeriv_add ((contDiff_const.mul hre_cd).contDiffAt) ((contDiff_const.mul him_cd).contDiffAt),
                iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
            rw [ha_der, hb_der]
            have halg : (α n * iteratedDeriv j (F_re n) y - β n * iteratedDeriv j (F_im n) y) ^ 2 +
                (-(β n * iteratedDeriv j (F_re n) y + α n * iteratedDeriv j (F_im n) y)) ^ 2 =
                (α n ^ 2 + β n ^ 2) * (iteratedDeriv j (F_re n) y ^ 2 + iteratedDeriv j (F_im n) y ^ 2) := by ring
            rw [halg]
            obtain ⟨h1, h2⟩ := (hF_spec n hn).2.2.2 j (by omega) y hy
            have h1sq : iteratedDeriv j (F_re n) y ^ 2 ≤ M_boot ^ 2 * Nn := by
              rw [← sq_abs]
              calc |iteratedDeriv j (F_re n) y| ^ 2 ≤ (M_boot * √Nn) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
                _ = M_boot ^ 2 * Nn := by rw [mul_pow, sq_sqrt hNn_nn]
            have h2sq : iteratedDeriv j (F_im n) y ^ 2 ≤ M_boot ^ 2 * Nn := by
              rw [← sq_abs]
              calc |iteratedDeriv j (F_im n) y| ^ 2 ≤ (M_boot * √Nn) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
                _ = M_boot ^ 2 * Nn := by rw [mul_pow, sq_sqrt hNn_nn]
            have hsum_le : iteratedDeriv j (F_re n) y ^ 2 + iteratedDeriv j (F_im n) y ^ 2 ≤ 4 * M_boot ^ 2 * Nn := by
              nlinarith [sq_nonneg M_boot]
            calc (α n ^ 2 + β n ^ 2) * (iteratedDeriv j (F_re n) y ^ 2 + iteratedDeriv j (F_im n) y ^ 2)
                ≤ (α n ^ 2 + β n ^ 2) * (4 * M_boot ^ 2 * Nn) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
              _ = 4 * M_boot ^ 2 * ((α n ^ 2 + β n ^ 2) * Nn) := by ring
          have hint_bd : (∫ y in PassageAux.symE S.P.lo S.P.hi,
                (iteratedDeriv j (a_coef n) y ^ 2 + iteratedDeriv j (b_coef n) y ^ 2)) ≤
              8 * (S.P.hi - S.P.lo) * M_boot ^ 2 * ((α n ^ 2 + β n ^ 2) * Nn) := by
            have hcont_s : Continuous (fun y => iteratedDeriv j (a_coef n) y ^ 2 + iteratedDeriv j (b_coef n) y ^ 2) :=
              (((hab_cd n hn).1.continuous_iteratedDeriv j (by norm_cast; omega)).pow 2).add
                (((hab_cd n hn).2.continuous_iteratedDeriv j (by norm_cast; omega)).pow 2)
            have hcomp_E : IsCompact (PassageAux.symE S.P.lo S.P.hi) := by
              rw [hE_eq]; exact isCompact_Icc.union isCompact_Icc
            have hint_s : IntegrableOn (fun y => iteratedDeriv j (a_coef n) y ^ 2 + iteratedDeriv j (b_coef n) y ^ 2)
                (PassageAux.symE S.P.lo S.P.hi) := hcont_s.continuousOn.integrableOn_compact hcomp_E
            have hfin_E : volume (PassageAux.symE S.P.lo S.P.hi) ≠ ⊤ := hcomp_E.measure_lt_top.ne
            calc (∫ y in PassageAux.symE S.P.lo S.P.hi,
                    (iteratedDeriv j (a_coef n) y ^ 2 + iteratedDeriv j (b_coef n) y ^ 2))
                ≤ ∫ _ in PassageAux.symE S.P.lo S.P.hi, (4 * M_boot ^ 2 * ((α n ^ 2 + β n ^ 2) * Nn)) :=
                  setIntegral_mono_on hint_s (integrableOn_const (hs := hfin_E)) hE_meas hpt
              _ = 2 * (S.P.hi - S.P.lo) * (4 * M_boot ^ 2 * ((α n ^ 2 + β n ^ 2) * Nn)) := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_E]
              _ = 8 * (S.P.hi - S.P.lo) * M_boot ^ 2 * ((α n ^ 2 + β n ^ 2) * Nn) := by ring
          have hint_nn : 0 ≤ ∫ y in PassageAux.symE S.P.lo S.P.hi,
              (iteratedDeriv j (a_coef n) y ^ 2 + iteratedDeriv j (b_coef n) y ^ 2) :=
            setIntegral_nonneg hE_meas fun _ _ => by positivity
          exact mul_le_mul hfreq_le hint_bd hint_nn (by positivity) |>.trans_eq (by ring)
        have htot_sum : π * (N : ℝ) * ∑ n ∈ Ap, ((n : ℝ) / (N : ℝ)) ^ (2 * i) *
              (∫ y in PassageAux.symE S.P.lo S.P.hi, (iteratedDeriv j (a_coef n) y ^ 2 + iteratedDeriv j (b_coef n) y ^ 2)) ≤
            (2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * |A|) ^ 2 := by
          have h1 := Finset.sum_le_sum hmode_bd
          rw [← Finset.mul_sum] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ π * (N : ℝ))
          have hsq_id : ((2 : ℝ) ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * |A|) ^ 2 =
              (4 : ℝ) ^ m * (8 * (S.P.hi - S.P.lo)) * M_boot ^ 2 * A ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, sq_sqrt (by linarith), sq_abs, ← pow_mul, mul_comm m 2, pow_mul]
            norm_num
          rw [hsq_id]
          calc π * (N : ℝ) * ∑ n ∈ Ap, ((n : ℝ) / (N : ℝ)) ^ (2 * i) *
                  (∫ y in PassageAux.symE S.P.lo S.P.hi, (iteratedDeriv j (a_coef n) y ^ 2 + iteratedDeriv j (b_coef n) y ^ 2))
              ≤ (4 : ℝ) ^ m * (8 * (S.P.hi - S.P.lo)) * M_boot ^ 2 *
                  (π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) *
                    (S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
                     S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0))) := by linarith
            _ ≤ (4 : ℝ) ^ m * (8 * (S.P.hi - S.P.lo)) * M_boot ^ 2 * A ^ 2 :=
                mul_le_mul_of_nonneg_left hL2_ranP (by positivity)
        exact hibp.trans ((sqrt_le_sqrt htot_sum).trans_eq (sqrt_sq (by positivity)))
      have hsq_le := pow_le_pow_left hle_single 2
      rw [← ENNReal.ofReal_pow (by positivity)] at hsq_le
      simpa [mul_pow, sq_abs] using hsq_le
    -- Sum `hweak_ij` over `i ≤ m`, `j ≤ m - i`
    refine ⟨hlift_int, ?_⟩
    unfold hmSq
    have hsum_le : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
          weakL2 N S.P i j (liftZ S lamf N Ap α β) ^ 2) ≤
        ENNReal.ofReal (((m + 1 : ℝ) * (2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A)) ^ 2) := by
      have hterm : ∀ i ∈ Finset.range (m + 1),
          (∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 N S.P i j (liftZ S lamf N Ap α β) ^ 2) ≤
          ((m + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A) ^ 2) := by
        intro i hi_m
        have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_m)
        calc (∑ j ∈ Finset.range (min m (m - i) + 1), weakL2 N S.P i j (liftZ S lamf N Ap α β) ^ 2)
            ≤ ∑ _j ∈ Finset.range (min m (m - i) + 1),
                ENNReal.ofReal ((2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A) ^ 2) := by
              apply Finset.sum_le_sum; intro j hj_m
              have hj_le : j ≤ min m (m - i) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_m)
              exact hweak_ij i j (by omega)
          _ = ((min m (m - i) + 1 : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal ((2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A) ^ 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) *
                ENNReal.ofReal ((2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A) ^ 2) := by
              gcongr; omega
      calc (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
              weakL2 N S.P i j (liftZ S lamf N Ap α β) ^ 2)
          ≤ ∑ _i ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal ((2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = ((m + 1 : ℕ) : ℝ≥0∞) * (((m + 1 : ℕ) : ℝ≥0∞) *
              ENNReal.ofReal ((2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal (((m + 1 : ℝ) * (2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A)) ^ 2) := by
            rw [← mul_assoc, ← ENNReal.ofReal_natCast (m + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; push_cast; ring
    refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcoeff : (m + 1 : ℝ) * (2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot) ≤ lv.L ^ Cm := by
      have hM_eq : (m + 1 : ℝ) * (2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot) =
          K_part1 * (lv.L ^ 2) ^ (2 * m + 2) := by
        dsimp [K_part1, M_boot]; rw [mul_pow]; ring
      rw [hM_eq, ← pow_mul]
      have hK1 : K_part1 ≤ lv.L := le_trans (by dsimp [K_tot]; linarith [le_max_left K_part1 K_part2]) hKtot_le_L
      calc K_part1 * lv.L ^ (2 * (2 * m + 2))
          ≤ lv.L * lv.L ^ (2 * (2 * m + 2)) := mul_le_mul_of_nonneg_right hK1 (by positivity)
        _ = lv.L ^ (4 * m + 5 : ℕ) := by rw [← pow_succ']; congr 1; omega
        _ = lv.L ^ (4 * (m : ℝ) + 5) := by rw [← Real.rpow_natCast]; push_cast; rfl
        _ ≤ lv.L ^ Cm := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have hsq' : ((m + 1 : ℝ) * (2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot)) ^ 2 ≤ (lv.L ^ Cm) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcoeff 2
    calc ((m + 1 : ℝ) * (2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot * A)) ^ 2
        = ((m + 1 : ℝ) * (2 ^ m * √(8 * (S.P.hi - S.P.lo)) * M_boot)) ^ 2 * A ^ 2 := by ring
      _ ≤ (lv.L ^ Cm) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_right hsq' (sq_nonneg A)
      _ = (lv.L ^ Cm * A) ^ 2 := by ring
  · -- Part 2: `HmLe 0 f A` + `ProjEq` → `HmLe 0 (ranP ...) (lv.L ^ Cm * A)`
    intro f α β A _ hf_hm hproj
    obtain ⟨hf_L2, hf_sq⟩ := hHm0_L2 f A hf_hm
    obtain ⟨hranP_L2, hranP_eq⟩ := ranP_L2_eq hS hN hAp_pos hAp_L2 α β
    have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := PassageAux.symE_eq_union hlo
    have hE_meas : MeasurableSet S.P.E := by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc
    -- Fubini on `f ^ 2` gives `∫_{y ∈ E} ∫_0^{2πN} f(x, y)² dx ≤ A²`
    have hf_sq_int : Integrable (fun p => f p ^ 2) (cylMeasure N S.P) := hf_L2.integrable_sq
    have hf_prod_symm : (∫ y in S.P.E, ∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) ^ 2) ≤ A ^ 2 := by
      rw [← MeasureTheory.integral_prod_symm _ hf_sq_int]; exact hf_sq
    -- For a.e. `y ∈ S.P.E`, `x ↦ f (x, y)` is in `L²(0, 2πN)` so Bessel applies!
    have hfin_cyl : IsFiniteMeasure (cylMeasure N S.P) := PassageAux.isFiniteMeasure_cylMeas hlo
    have hf_int_cyl : Integrable f (cylMeasure N S.P) := hf_L2.integrable one_le_two
    have hfx_int_ae : ∀ᵐ y ∂(volume.restrict S.P.E),
        IntegrableOn (fun x => f (x, y) ^ 2) (Ioc (0 : ℝ) (2 * π * N)) :=
      hf_sq_int.prod_left_ae
    have hfx_aem_ae : ∀ᵐ y ∂(volume.restrict S.P.E),
        AEStronglyMeasurable (fun x => f (x, y)) (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
      hf_int_cyl.prod_left_ae.mono fun _ hy => hy.aestronglyMeasurable
    have hfx_L2_ae : ∀ᵐ y ∂(volume.restrict S.P.E),
        MemLp (fun x => f (x, y)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) := by
      filter_upwards [hfx_int_ae, hfx_aem_ae] with y hint hae
      exact (memLp_two_iff_integrable_sq hae).mpr hint
    -- Also `fcos N n f` and `fsin N n f` are in `L²(S.P.E)` by Bessel!
    have hbessel_ae : ∀ᵐ y ∂(volume.restrict S.P.E),
        π * (N : ℝ) * ∑ n ∈ Ap, (fcos N n f y ^ 2 + fsin N n f y ^ 2) ≤
          ∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) ^ 2 := by
      filter_upwards [hfx_L2_ae] with y hy
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      exact PassageAux.bessel_trig N hN Ap hAp_pos (fun x => f (x, y)) hy
    have hcoef_L2 : ∀ n ∈ Ap,
        MemLp (fcos N n f) 2 (volume.restrict S.P.E) ∧ MemLp (fsin N n f) 2 (volume.restrict S.P.E) := by
      intro n hn
      have hmeas_c : AEStronglyMeasurable (fcos N n f) (volume.restrict S.P.E) := by
        unfold fcos
        have heq : (fun y => (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * cos (n * x / N)) =
            fun y => (π * (N : ℝ))⁻¹ * ∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * cos (n * x / N) := by
          ext y; rw [intervalIntegral.integral_of_le (by positivity)]
        rw [heq]
        have hfcos_int : Integrable (fun p : ℝ × ℝ => f p * cos (n * p.1 / N)) (cylMeasure N S.P) := by
          refine hf_int_cyl.norm.mono'
            (hf_int_cyl.aestronglyMeasurable.mul ((by fun_prop : Continuous fun x : ℝ => cos (n * x / N)).comp continuous_fst).aestronglyMeasurable) ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          calc |f p| * |cos (n * p.1 / N)| ≤ |f p| * 1 := mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
            _ = |f p| := mul_one _
        exact aestronglyMeasurable_const.mul hfcos_int.integral_prod_right.aestronglyMeasurable
      have hmeas_s : AEStronglyMeasurable (fsin N n f) (volume.restrict S.P.E) := by
        unfold fsin
        have heq : (fun y => (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f (x, y) * sin (n * x / N)) =
            fun y => (π * (N : ℝ))⁻¹ * ∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) * sin (n * x / N) := by
          ext y; rw [intervalIntegral.integral_of_le (by positivity)]
        rw [heq]
        have hfsin_int : Integrable (fun p : ℝ × ℝ => f p * sin (n * p.1 / N)) (cylMeasure N S.P) := by
          refine hf_int_cyl.norm.mono'
            (hf_int_cyl.aestronglyMeasurable.mul ((by fun_prop : Continuous fun x : ℝ => sin (n * x / N)).comp continuous_fst).aestronglyMeasurable) ?_
          filter_upwards with p
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          calc |f p| * |sin (n * p.1 / N)| ≤ |f p| * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)
            _ = |f p| := mul_one _
        exact aestronglyMeasurable_const.mul hfsin_int.integral_prod_right.aestronglyMeasurable
      have hdom : IntegrableOn (fun y => (π * (N : ℝ))⁻¹ * ∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) ^ 2) S.P.E :=
        hf_sq_int.integral_prod_right.const_mul _
      have hcs_sq : ∀ᵐ y ∂(volume.restrict S.P.E),
          fcos N n f y ^ 2 ≤ (π * (N : ℝ))⁻¹ * (∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) ^ 2) ∧
          fsin N n f y ^ 2 ≤ (π * (N : ℝ))⁻¹ * (∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) ^ 2) := by
        filter_upwards [hbessel_ae] with y hy
        have hsingle : fcos N n f y ^ 2 + fsin N n f y ^ 2 ≤
            ∑ k ∈ Ap, (fcos N k f y ^ 2 + fsin N k f y ^ 2) :=
          Finset.single_le_sum (f := fun k => fcos N k f y ^ 2 + fsin N k f y ^ 2) (fun k _ => by positivity) hn
        have h1 : π * (N : ℝ) * (fcos N n f y ^ 2 + fsin N n f y ^ 2) ≤
            ∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) ^ 2 :=
          (mul_le_mul_of_nonneg_left hsingle (by positivity)).trans hy
        have h2 : fcos N n f y ^ 2 + fsin N n f y ^ 2 ≤
            (π * (N : ℝ))⁻¹ * ∫ x in Ioc (0 : ℝ) (2 * π * N), f (x, y) ^ 2 := by
          rw [← div_eq_inv_mul, le_div_iff₀' (by positivity)]; exact h1
        exact ⟨by linarith [sq_nonneg (fsin N n f y)], by linarith [sq_nonneg (fcos N n f y)]⟩
      refine ⟨(memLp_two_iff_integrable_sq hmeas_c).mpr (hdom.mono' (hmeas_c.pow 2) (hcs_sq.mono fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy.1)),
        (memLp_two_iff_integrable_sq hmeas_s).mpr (hdom.mono' (hmeas_s.pow 2) (hcs_sq.mono fun y hy => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hy.2))⟩
    -- Integrate Bessel over `y ∈ S.P.E`
    have hsum_bessel : π * (N : ℝ) * ∑ n ∈ Ap,
          ((∫ y in S.P.E, fcos N n f y ^ 2) + (∫ y in S.P.E, fsin N n f y ^ 2)) ≤ A ^ 2 := by
      have hsum_int_and_eq : ∀ s : Finset ℕ, (∀ n ∈ s, IntegrableOn (fun y => fcos N n f y ^ 2 + fsin N n f y ^ 2) S.P.E) →
          IntegrableOn (fun y => ∑ n ∈ s, (fcos N n f y ^ 2 + fsin N n f y ^ 2)) S.P.E ∧
          (∫ y in S.P.E, ∑ n ∈ s, (fcos N n f y ^ 2 + fsin N n f y ^ 2)) =
            ∑ n ∈ s, ∫ y in S.P.E, (fcos N n f y ^ 2 + fsin N n f y ^ 2) := by
        classical
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          have h1 := hs a (Finset.mem_insert_self a s)
          obtain ⟨h2_int, h2_eq⟩ := ih fun n hn => hs n (Finset.mem_insert_of_mem hn)
          refine ⟨by simp_rw [Finset.sum_insert ha]; exact h1.add h2_int, ?_⟩
          simp_rw [Finset.sum_insert ha]
          rw [integral_add h1 h2_int, h2_eq]
      obtain ⟨hsum_i, hsum_eq⟩ := hsum_int_and_eq Ap fun n hn =>
        (hcoef_L2 n hn).1.integrable_sq.add (hcoef_L2 n hn).2.integrable_sq
      have hint_sum : IntegrableOn (fun y => π * (N : ℝ) * ∑ n ∈ Ap, (fcos N n f y ^ 2 + fsin N n f y ^ 2)) S.P.E :=
        hsum_i.const_mul _
      have h1 := integral_mono_ae hint_sum hf_sq_int.integral_prod_right hbessel_ae
      rw [integral_const_mul, hsum_eq] at h1
      have h2 : (∑ n ∈ Ap, ∫ y in S.P.E, (fcos N n f y ^ 2 + fsin N n f y ^ 2)) =
          ∑ n ∈ Ap, ((∫ y in S.P.E, fcos N n f y ^ 2) + (∫ y in S.P.E, fsin N n f y ^ 2)) :=
        Finset.sum_congr rfl fun n hn => integral_add (hcoef_L2 n hn).1.integrable_sq (hcoef_L2 n hn).2.integrable_sq
      rw [h2] at h1
      exact h1.trans hf_prod_symm
    -- Per-mode Cauchy-Schwarz on `pairP` and `pairQ`
    have hmode_proj : ∀ n ∈ Ap,
        (α n ^ 2 + β n ^ 2) *
          (S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
           S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0)) ≤
        2 * Mφ ^ 2 * (C_proj * lv.L ^ 12) ^ 2 *
          ((∫ y in S.P.E, fcos N n f y ^ 2) + (∫ y in S.P.E, fsin N n f y ^ 2)) := by
      intro n hn
      obtain ⟨hcr, _, _, _, _, _, hpn_le⟩ := hAp_spec n hn
      set κ := lamf * n / N
      set z := S.zOf κ 0
      set qn := S.qOf κ 0
      set Pn := S.pOf κ 0
      obtain ⟨hα_eq, hβ_eq⟩ := hproj n hn
      -- Helper: `|S.pairP Pn w| ≤ Mφ * √(S.ip Pn Pn) * √(∫_E w²)` and same for `pairQ`
      have hpair_cs : ∀ (g : ℝ → ℝ) (s : ℝ → ℝ) (w : ℝ → ℝ),
          S.L2 g → Measurable s → (∀ y, |s y| ≤ 1) → MemLp w 2 (volume.restrict S.P.E) →
          |∫ y in S.P.E, g |y| * s y * S.P.φ y * w y| ≤ Mφ * √(S.ip g g) * √(∫ y in S.P.E, w y ^ 2) := by
        intro g s w hg hs_m hs1 hw
        -- Lift `y ↦ g |y| * s y * S.P.φ y` to `L²(E)` with `L²` norm `≤ Mφ * √(S.ip g g)`
        have hg_pos : MemLp (fun y => g |y|) 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
          hg.ae_eq ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by dsimp only; rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)])
        have hg_neg_f : MemLp (fun y => g (-y)) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := by
          have h1 : MemLp ((Icc S.P.lo S.P.hi).indicator g) 2 volume :=
            (memLp_indicator_iff_restrict (s := Icc S.P.lo S.P.hi) measurableSet_Icc.nullMeasurableSet).mpr hg
          have h2 := h1.comp_measurePreserving (Measure.measurePreserving_neg volume)
          have h3 : MemLp ((Icc (-S.P.hi) (-S.P.lo)).indicator (fun y => g (-y))) 2 volume :=
            h2.ae_eq (Filter.Eventually.of_forall fun y => by
              by_cases hy : y ∈ Icc (-S.P.hi) (-S.P.lo)
              · have hny : -y ∈ Icc S.P.lo S.P.hi := ⟨by linarith [hy.2], by linarith [hy.1]⟩; simp [hy, hny]
              · have hny : -y ∉ Icc S.P.lo S.P.hi := fun h => hy ⟨by linarith [h.2], by linarith [h.1]⟩; simp [hy, hny])
          exact (memLp_indicator_iff_restrict (s := Icc (-S.P.hi) (-S.P.lo)) measurableSet_Icc.nullMeasurableSet).mp h3
        have hg_neg : MemLp (fun y => g |y|) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) :=
          hg_neg_f.ae_eq ((ae_restrict_mem measurableSet_Icc).mono fun y hy => by dsimp only; rw [abs_of_neg (by linarith [hy.2])])
        have hdisj : Disjoint (Icc (-S.P.hi) (-S.P.lo)) (Icc S.P.lo S.P.hi) :=
          Set.disjoint_left.mpr fun t h1 h2 => by linarith [h1.2, h2.1]
        have hg_E : MemLp (fun y => g |y|) 2 (volume.restrict S.P.E) := by
          have h1 : MemLp ((Icc (-S.P.hi) (-S.P.lo)).indicator (fun y => g |y|)) 2 volume :=
            (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hg_neg
          have h2 : MemLp ((Icc S.P.lo S.P.hi).indicator (fun y => g |y|)) 2 volume :=
            (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hg_pos
          have h3 : MemLp (S.P.E.indicator (fun y => g |y|)) 2 volume := by
            refine (h1.add h2).ae_eq (Filter.Eventually.of_forall fun y => ?_)
            rw [hE_eq, Set.indicator_union_of_disjoint hdisj]; rfl
          exact (memLp_indicator_iff_restrict hE_meas.nullMeasurableSet).mp h3
        have hF_E : MemLp (fun y => g |y| * s y * S.P.φ y) 2 (volume.restrict S.P.E) := by
          refine (hg_E.norm.const_mul Mφ).mono'
            ((hg_E.aestronglyMeasurable.mul hs_m.aestronglyMeasurable).mul hS.strip.φ_smooth.continuous.aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem hE_meas] with y hy
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
          calc |g (|y|)| * |s y| * |S.P.φ y| ≤ |g (|y|)| * 1 * Mφ :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hs1 y) (abs_nonneg _)) (hφ_bd_E y hy) (abs_nonneg _) (by positivity)
            _ = Mφ * |g (|y|)| := by ring
        let FL := hF_E.toLp (fun y => g |y| * s y * S.P.φ y)
        let wL := hw.toLp w
        have hin : (∫ y in S.P.E, g |y| * s y * S.P.φ y * w y) = @inner ℝ _ _ FL wL := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hF_E, MemLp.coeFn_toLp hw] with y hf' hw'
          rw [hf', hw']; show _ = w y * (g |y| * s y * S.P.φ y); ring
        have hFn : ‖FL‖ ^ 2 = ∫ y in S.P.E, (g |y| * s y * S.P.φ y) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hF_E] with y hf'
          rw [hf', real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        have hwn : ‖wL‖ ^ 2 = ∫ y in S.P.E, w y ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hw] with y hw'
          rw [hw', real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        have hg_ip : (∫ y in S.P.E, g |y| ^ 2) = S.ip g g := by
          rw [hE_eq, setIntegral_union hdisj measurableSet_Icc hg_neg.integrable_sq hg_pos.integrable_sq]
          have h1 : (∫ y in Icc S.P.lo S.P.hi, g |y| ^ 2) = ∫ y in S.P.lo..S.P.hi, g y ^ 2 := by
            rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hlt.le]
            exact intervalIntegral.integral_congr fun y hy => by
              rw [uIcc_of_le hlt.le] at hy; rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)]
          have h2 : (∫ y in Icc (-S.P.hi) (-S.P.lo), g |y| ^ 2) = ∫ y in S.P.lo..S.P.hi, g y ^ 2 := by
            rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith : -S.P.hi ≤ -S.P.lo),
              ← intervalIntegral.integral_comp_neg (f := fun y => g |y| ^ 2) (a := S.P.lo) (b := S.P.hi)]
            exact intervalIntegral.integral_congr fun y hy => by
              rw [uIcc_of_le hlt.le] at hy; rw [abs_neg, abs_of_pos (lt_of_lt_of_le hlo hy.1)]
          rw [h1, h2]; unfold Shear.ip
          have : (fun y => g y * g y) = fun y => g y ^ 2 := by ext y; ring
          rw [this]; ring
        have hF_sq_le : ‖FL‖ ^ 2 ≤ (Mφ * √(S.ip g g)) ^ 2 := by
          rw [hFn, mul_pow, sq_sqrt (by rw [← hg_ip]; exact setIntegral_nonneg hE_meas fun _ _ => sq_nonneg _), ← hg_ip, ← integral_const_mul]
          apply setIntegral_mono_on hF_E.integrable_sq (hg_E.integrable_sq.const_mul _) hE_meas
          intro y hy
          rw [mul_pow, mul_pow]
          have hs_sq : s y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hs1 y, abs_nonneg (s y)]
          have hφ_sq : S.P.φ y ^ 2 ≤ Mφ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hφ_bd_E y hy) 2
          calc g |y| ^ 2 * s y ^ 2 * S.P.φ y ^ 2 ≤ g |y| ^ 2 * 1 * Mφ ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hs_sq (sq_nonneg _)) hφ_sq (sq_nonneg _) (by positivity)
            _ = Mφ ^ 2 * g |y| ^ 2 := by ring
        rw [hin]
        calc |@inner ℝ _ _ FL wL| ≤ ‖FL‖ * ‖wL‖ := abs_real_inner_le_norm FL wL
          _ = √(‖FL‖ ^ 2) * √(‖wL‖ ^ 2) := by rw [sqrt_sq (norm_nonneg FL), sqrt_sq (norm_nonneg wL)]
          _ ≤ √((Mφ * √(S.ip g g)) ^ 2) * √(∫ y in S.P.E, w y ^ 2) := by
              rw [hwn]; exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt hF_sq_le) (sqrt_nonneg _)
          _ = Mφ * √(S.ip g g) * √(∫ y in S.P.E, w y ^ 2) := by rw [sqrt_sq (by positivity)]
      have hsign_m : Measurable Real.sign := by
        have : Real.sign = fun t => if 0 < t then (1 : ℝ) else if t < 0 then -1 else 0 := by
          ext t; rcases lt_trichotomy t 0 with ht | rfl | ht
          · rw [Real.sign_of_neg ht]; simp [not_lt.mpr ht.le, ht]
          · simp [Real.sign_zero]
          · rw [Real.sign_of_pos ht]; simp [ht]
        rw [this]
        exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
          (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const)
      have hsign1 : ∀ y, |Real.sign y| ≤ 1 := fun y => by
        rcases lt_trichotomy y 0 with ht | rfl | ht
        · rw [Real.sign_of_neg ht]; norm_num
        · simp
        · rw [Real.sign_of_pos ht]; norm_num
      have hPa' : |S.pairP Pn (fcos N n f)| ≤ Mφ * √(S.ip Pn Pn) * √(∫ y in S.P.E, fcos N n f y ^ 2) := by
        simpa [Shear.pairP] using hpair_cs Pn Real.sign (fcos N n f) hcr.P_L2 hsign_m hsign1 (hcoef_L2 n hn).1
      have hPb' : |S.pairP Pn (fsin N n f)| ≤ Mφ * √(S.ip Pn Pn) * √(∫ y in S.P.E, fsin N n f y ^ 2) := by
        simpa [Shear.pairP] using hpair_cs Pn Real.sign (fsin N n f) hcr.P_L2 hsign_m hsign1 (hcoef_L2 n hn).2
      have hQa' : |S.pairQ qn (fcos N n f)| ≤ Mφ * √(S.ip qn qn) * √(∫ y in S.P.E, fcos N n f y ^ 2) := by
        simpa [Shear.pairQ] using hpair_cs qn (fun _ => 1) (fcos N n f) hcr.q_L2 measurable_const (fun _ => by simp) (hcoef_L2 n hn).1
      have hQb' : |S.pairQ qn (fsin N n f)| ≤ Mφ * √(S.ip qn qn) * √(∫ y in S.P.E, fsin N n f y ^ 2) := by
        simpa [Shear.pairQ] using hpair_cs qn (fun _ => 1) (fsin N n f) hcr.q_L2 measurable_const (fun _ => by simp) (hcoef_L2 n hn).2
      set pA := S.pairP Pn (fcos N n f)
      set pB := S.pairP Pn (fsin N n f)
      set qA := S.pairQ qn (fcos N n f)
      set qB := S.pairQ qn (fsin N n f)
      set iP := S.ip Pn Pn
      set iQ := S.ip qn qn
      set Ic := ∫ y in S.P.E, fcos N n f y ^ 2
      set Is := ∫ y in S.P.E, fsin N n f y ^ 2
      have hiP_nn : 0 ≤ iP := by
        dsimp [iP]; unfold Shear.ip
        have := intervalIntegral.integral_nonneg (μ := volume) hlt.le fun y _ => mul_self_nonneg (Pn y); linarith
      have hiQ_nn : 0 ≤ iQ := by
        dsimp [iQ]; unfold Shear.ip
        have := intervalIntegral.integral_nonneg (μ := volume) hlt.le fun y _ => mul_self_nonneg (qn y); linarith
      have hIc_nn : 0 ≤ Ic := setIntegral_nonneg hE_meas fun _ _ => sq_nonneg _
      have hIs_nn : 0 ≤ Is := setIntegral_nonneg hE_meas fun _ _ => sq_nonneg _
      have hpA2 : pA ^ 2 ≤ Mφ ^ 2 * iP * Ic := by
        rw [← sq_abs]
        calc |pA| ^ 2 ≤ (Mφ * √iP * √Ic) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hPa' 2
          _ = Mφ ^ 2 * iP * Ic := by rw [mul_pow, mul_pow, sq_sqrt hiP_nn, sq_sqrt hIc_nn]
      have hpB2 : pB ^ 2 ≤ Mφ ^ 2 * iP * Is := by
        rw [← sq_abs]
        calc |pB| ^ 2 ≤ (Mφ * √iP * √Is) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hPb' 2
          _ = Mφ ^ 2 * iP * Is := by rw [mul_pow, mul_pow, sq_sqrt hiP_nn, sq_sqrt hIs_nn]
      have hqA2 : qA ^ 2 ≤ Mφ ^ 2 * iQ * Ic := by
        rw [← sq_abs]
        calc |qA| ^ 2 ≤ (Mφ * √iQ * √Ic) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hQa' 2
          _ = Mφ ^ 2 * iQ * Ic := by rw [mul_pow, mul_pow, sq_sqrt hiQ_nn, sq_sqrt hIc_nn]
      have hqB2 : qB ^ 2 ≤ Mφ ^ 2 * iQ * Is := by
        rw [← sq_abs]
        calc |qB| ^ 2 ≤ (Mφ * √iQ * √Is) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hQb' 2
          _ = Mφ ^ 2 * iQ * Is := by rw [mul_pow, mul_pow, sq_sqrt hiQ_nn, sq_sqrt hIs_nn]
      have hα_sq : α n ^ 2 ≤ (z ^ 2 / 2) * Mφ ^ 2 * (iP * Ic + iQ * Is) := by
        have hα1 : α n = (z / 2) * (pA - qB) := by rw [← hα_eq]; rfl
        have hsq1 : (pA - qB) ^ 2 ≤ 2 * pA ^ 2 + 2 * qB ^ 2 := by
          have hid : 2 * pA ^ 2 + 2 * qB ^ 2 - (pA - qB) ^ 2 = (pA + qB) ^ 2 := by ring
          have hnn := sq_nonneg (pA + qB)
          linarith
        have hsum1 : (pA - qB) ^ 2 ≤ 2 * (Mφ ^ 2 * iP * Ic) + 2 * (Mφ ^ 2 * iQ * Is) := by linarith
        rw [hα1, mul_pow]
        calc (z / 2) ^ 2 * (pA - qB) ^ 2
            ≤ (z / 2) ^ 2 * (2 * (Mφ ^ 2 * iP * Ic) + 2 * (Mφ ^ 2 * iQ * Is)) :=
              mul_le_mul_of_nonneg_left hsum1 (sq_nonneg _)
          _ = (z ^ 2 / 2) * Mφ ^ 2 * (iP * Ic + iQ * Is) := by ring
      have hβ_sq : β n ^ 2 ≤ (z ^ 2 / 2) * Mφ ^ 2 * (iP * Is + iQ * Ic) := by
        have hβ1 : β n = -(z / 2) * (pB + qA) := by rw [← hβ_eq]; rfl
        have hsq1 : (pB + qA) ^ 2 ≤ 2 * pB ^ 2 + 2 * qA ^ 2 := by
          have hid : 2 * pB ^ 2 + 2 * qA ^ 2 - (pB + qA) ^ 2 = (pB - qA) ^ 2 := by ring
          have hnn := sq_nonneg (pB - qA)
          linarith
        have hsum1 : (pB + qA) ^ 2 ≤ 2 * (Mφ ^ 2 * iP * Is) + 2 * (Mφ ^ 2 * iQ * Ic) := by linarith
        rw [hβ1, mul_pow, neg_sq]
        calc (z / 2) ^ 2 * (pB + qA) ^ 2
            ≤ (z / 2) ^ 2 * (2 * (Mφ ^ 2 * iP * Is) + 2 * (Mφ ^ 2 * iQ * Ic)) :=
              mul_le_mul_of_nonneg_left hsum1 (sq_nonneg _)
          _ = (z ^ 2 / 2) * Mφ ^ 2 * (iP * Is + iQ * Ic) := by ring
      have hαβ_sum : α n ^ 2 + β n ^ 2 ≤ (z ^ 2 / 2) * Mφ ^ 2 * (iQ + iP) * (Ic + Is) := by
        calc α n ^ 2 + β n ^ 2
            ≤ (z ^ 2 / 2) * Mφ ^ 2 * (iP * Ic + iQ * Is) + (z ^ 2 / 2) * Mφ ^ 2 * (iP * Is + iQ * Ic) :=
              add_le_add hα_sq hβ_sq
          _ = (z ^ 2 / 2) * Mφ ^ 2 * (iQ + iP) * (Ic + Is) := by ring
      have hNn_nn : 0 ≤ iQ + iP := add_nonneg hiQ_nn hiP_nn
      have hpn_nn : 0 ≤ S.projNorm z qn Pn := by unfold Shear.projNorm; have := hcr.z_pos; positivity
      have hpn_sq : S.projNorm z qn Pn ^ 2 ≤ (C_proj * lv.L ^ 12) ^ 2 := pow_le_pow_left₀ hpn_nn hpn_le 2
      have hcoef_nn : 0 ≤ Ic + Is := add_nonneg hIc_nn hIs_nn
      calc (α n ^ 2 + β n ^ 2) * (iQ + iP)
          ≤ ((z ^ 2 / 2) * Mφ ^ 2 * (iQ + iP) * (Ic + Is)) * (iQ + iP) :=
            mul_le_mul_of_nonneg_right hαβ_sum hNn_nn
        _ = 2 * Mφ ^ 2 * S.projNorm z qn Pn ^ 2 * (Ic + Is) := by
            unfold Shear.projNorm; dsimp [iQ, iP]; ring
        _ ≤ 2 * Mφ ^ 2 * (C_proj * lv.L ^ 12) ^ 2 * (Ic + Is) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpn_sq (by positivity)) hcoef_nn
    -- Sum `hmode_proj` over `Ap` and compare with `hsum_bessel`
    have hranP_L2_bd : (∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure N S.P)) ≤ (lv.L ^ Cm * A) ^ 2 := by
      have h1 := Finset.sum_le_sum hmode_proj
      rw [← Finset.mul_sum] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ π * (N : ℝ))
      have hK2 : K_part2 * lv.L ^ 12 ≤ lv.L ^ Cm := by
        have hK2_le : K_part2 ≤ lv.L := le_trans (by dsimp [K_tot]; linarith [le_max_right K_part1 K_part2]) hKtot_le_L
        calc K_part2 * lv.L ^ 12 ≤ lv.L * lv.L ^ 12 := mul_le_mul_of_nonneg_right hK2_le (by positivity)
          _ = lv.L ^ (13 : ℕ) := by rw [← pow_succ']
          _ = lv.L ^ (13 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
          _ ≤ lv.L ^ Cm := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
      have hK2_sq : 2 * Mφ ^ 2 * (C_proj * lv.L ^ 12) ^ 2 ≤ (lv.L ^ Cm) ^ 2 := by
        have hEq : 2 * Mφ ^ 2 * (C_proj * lv.L ^ 12) ^ 2 = (K_part2 * lv.L ^ 12) ^ 2 := by
          dsimp [K_part2]; rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt (by norm_num)]; ring
        rw [hEq]
        exact pow_le_pow_left₀ (by positivity) hK2 2
      rw [hranP_eq]
      calc π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) *
              (S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
               S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0))
          ≤ 2 * Mφ ^ 2 * (C_proj * lv.L ^ 12) ^ 2 *
              (π * (N : ℝ) * ∑ n ∈ Ap, ((∫ y in S.P.E, fcos N n f y ^ 2) + (∫ y in S.P.E, fsin N n f y ^ 2))) := by linarith
        _ ≤ 2 * Mφ ^ 2 * (C_proj * lv.L ^ 12) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hsum_bessel (by positivity)
        _ ≤ (lv.L ^ Cm) ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_right hK2_sq (sq_nonneg A)
        _ = (lv.L ^ Cm * A) ^ 2 := by ring
    -- Deduce `HmLe N S.P 0 (ranP ...) (lv.L ^ Cm * A)` by Cauchy-Schwarz against test functions
    have hfin : IsFiniteMeasure (cylMeasure N S.P) := PassageAux.isFiniteMeasure_cylMeas hlo
    refine ⟨hranP_L2.integrable one_le_two, ?_⟩
    simp only [hmSq, Nat.zero_sub, Nat.min_self]
    have hweak_le : weakL2 N S.P 0 0 (ranP S lamf N Ap α β) ≤ ENNReal.ofReal (lv.L ^ Cm * |A|) := by
      unfold weakL2
      refine iSup_le fun ⟨ψ, hψ_t, hψ1⟩ => ENNReal.ofReal_le_ofReal ?_
      have hd0 : ∀ p, dxy 0 0 ψ p = ψ p := PassageAux.dxyRaw_zero_zero ψ
      simp_rw [hd0]
      -- `ψ` is continuous and bounded on compact `Icc × S.P.E`, hence in `L²(cylMeasure N S.P)`
      have hψ_L2 : MemLp ψ 2 (cylMeasure N S.P) := by
        have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := by
          rw [hE_eq]; exact isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
        obtain ⟨Mψ, hMψ⟩ := hcomp.exists_bound_of_continuousOn hψ_t.1.continuous.continuousOn
        have hmem_ae : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N S.P), p ∈ Icc (0 : ℝ) (2 * π * N) ×ˢ S.P.E := by
          have h1 : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N S.P), p.1 ∈ Icc (0 : ℝ) (2 * π * N) :=
            Measure.quasiMeasurePreserving_fst.ae
              ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx)
          have h2 : ∀ᵐ p : ℝ × ℝ ∂(cylMeasure N S.P), p.2 ∈ S.P.E :=
            Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hE_meas)
          filter_upwards [h1, h2] with p h1p h2p
          exact ⟨h1p, h2p⟩
        exact MemLp.of_bound hψ_t.1.continuous.aestronglyMeasurable Mψ (hmem_ae.mono fun p hp => hMψ p hp)
      let rL := hranP_L2.toLp (ranP S lamf N Ap α β)
      let ψL := hψ_L2.toLp ψ
      have hin : (∫ p, ranP S lamf N Ap α β p * ψ p ∂(cylMeasure N S.P)) = @inner ℝ _ _ rL ψL := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hranP_L2, MemLp.coeFn_toLp hψ_L2] with p hr' hψ'
        rw [hr', hψ']; show _ = ψ p * ranP S lamf N Ap α β p; exact mul_comm _ _
      have hrn : ‖rL‖ ^ 2 = ∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure N S.P) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hranP_L2] with p hr'
        rw [hr', real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      have hψn : ‖ψL‖ ^ 2 = ∫ p, ψ p ^ 2 ∂(cylMeasure N S.P) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hψ_L2] with p hψ'
        rw [hψ', real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [hin]
      calc |@inner ℝ _ _ rL ψL| ≤ ‖rL‖ * ‖ψL‖ := abs_real_inner_le_norm rL ψL
        _ = √(‖rL‖ ^ 2) * √(‖ψL‖ ^ 2) := by rw [sqrt_sq (norm_nonneg rL), sqrt_sq (norm_nonneg ψL)]
        _ ≤ √((lv.L ^ Cm * |A|) ^ 2) * √1 := by
            rw [hrn, hψn]
            have hr_le : (∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure N S.P)) ≤ (lv.L ^ Cm * |A|) ^ 2 := by
              rw [mul_pow, sq_abs, ← mul_pow]; exact hranP_L2_bd
            exact mul_le_mul (sqrt_le_sqrt hr_le) (sqrt_le_sqrt hψ1) (sqrt_nonneg _) (sqrt_nonneg _)
        _ = lv.L ^ Cm * |A| := by rw [sqrt_sq (by positivity), sqrt_one, mul_one]
    have hsq := pow_le_pow_left hweak_le 2
    rw [← ENNReal.ofReal_pow (by positivity)] at hsq
    simpa [mul_pow, sq_abs] using hsq

private theorem intervalIntegral_finset_sum_p {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hi_int := hf i (Finset.mem_insert_self i s)
    have hs_int : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b := by
      have : ∀ (t : Finset ι), (∀ j ∈ t, IntervalIntegrable (f j) volume a b) →
          IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | @insert j t hj iht =>
          simp_rw [Finset.sum_insert hj]
          exact (ht j (Finset.mem_insert_self j t)).add
            (iht fun k hk => ht k (Finset.mem_insert_of_mem hk))
      exact this s fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hi_int hs_int, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem stripU_odd_of_strip {P : Profile} (hP : P.IsStrip) (y : ℝ) :
    stripU P (-y) = -stripU P y := by
  unfold stripU
  have hp_odd : ∀ z : ℝ, P.p (-z) = -P.p z := by
    intro z; unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring
  have h1 := Measure.integral_comp_mul_left (fun z : ℝ => log |-y - z| * P.p z) (-1)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at h1
  have h2 : (fun z : ℝ => log |-y - -z| * P.p (-z)) = fun z => -(log |y - z| * P.p z) := by
    ext z
    rw [show -y - -z = -(y - z) by ring, abs_neg, hp_odd]; ring
  rw [h2, integral_neg] at h1
  rw [← h1]; ring

private theorem setIntegral_E_eq_sum {P : Profile} (hlo_pos : 0 < P.lo) (hlo_le : P.lo ≤ P.hi)
    {g : ℝ → ℝ} (hg_pos : IntegrableOn g (Icc P.lo P.hi))
    (hg_neg : IntegrableOn g (Icc (-P.hi) (-P.lo))) :
    (∫ y in P.E, g y) = (∫ y in P.lo..P.hi, g (-y)) + (∫ y in P.lo..P.hi, g y) := by
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y
    simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · linarith
        · exact h
    · rw [abs_of_nonpos hy]
      constructor
      · intro h; exact Or.inl ⟨by linarith, by linarith⟩
      · rintro (h | h)
        · exact ⟨by linarith, by linarith⟩
        · linarith
  have hdisj : Disjoint (Icc (-P.hi) (-P.lo)) (Icc P.lo P.hi) := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    linarith [hy1.2, hy2.1]
  rw [hE_eq, setIntegral_union hdisj measurableSet_Icc hg_neg hg_pos,
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : -P.hi ≤ -P.lo),
    ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le hlo_le]
  congr 1
  have hcomp := intervalIntegral.integral_comp_neg (f := g) (a := P.lo) (b := P.hi)
  rw [← hcomp]

/-- `sg φ 𝒵 a = a` (line 1599): the lift of an element of the range of `𝒫` has that element as
its projection. -/
theorem lift_proj (hS : GoodShear S c C) :
    ∃ L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
      ∀ α β : ℕ → ℝ, ProjEq S lamf N Ap (liftZ S lamf N Ap α β) α β := by
  refine ⟨1, fun lv lamf q Pv N Ap hL _ htuned hN hAp α β n hn => ?_⟩
  have hLpos : 0 < lv.L := lt_of_lt_of_le zero_lt_one hL
  have hlamf_pos : 0 < lamf := by linarith [htuned.near, htuned.lt]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlo_pos : 0 < S.P.lo := hS.strip.lo_pos
  have hlo_le : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hU_odd : ∀ y, S.U (-y) = -S.U y := fun y => by rw [hS.hU]; exact stripU_odd_of_strip hS.strip y
  obtain ⟨hn1, hsig_le⟩ := hAp n hn
  set κ := lamf * (n : ℝ) / (N : ℝ)
  have hκ_pos : 0 < κ := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    positivity
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  have hsig_pos : 0 < S.sigma κ 0 := lt_of_lt_of_le hh_pos hsig_le
  have hex : ∃ z qn Pn, S.IsCritical κ 0 z qn Pn := by
    by_contra hno
    have hz0 : S.zOf κ 0 = 0 := by unfold Shear.zOf; simp [hno]
    have hs0 : S.sigma κ 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
    linarith
  have hcrit : S.IsCritical κ 0 (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) :=
    S.isCritical_choice κ 0 hex
  set z := S.zOf κ 0
  set qn := S.qOf κ 0
  set Pn := S.pOf κ 0
  have hz_pos : 0 < z := hcrit.z_pos
  -- Step 1: Extract horizontal Fourier coefficients `fcos N n (liftZ ...)` and `fsin N n (liftZ ...)`
  let Acoeff : ℕ → ℝ → ℝ := fun m y =>
    (S.zOf (lamf * m / N) 0)⁻¹ *
      (α m * waveFre S (lamf * m / N) (S.zOf (lamf * m / N) 0) (S.qOf (lamf * m / N) 0)
          (S.pOf (lamf * m / N) 0) y -
        β m * waveFim S (lamf * m / N) (S.zOf (lamf * m / N) 0) (S.qOf (lamf * m / N) 0)
          (S.pOf (lamf * m / N) 0) y)
  let Bcoeff : ℕ → ℝ → ℝ := fun m y =>
    -(S.zOf (lamf * m / N) 0)⁻¹ *
      (β m * waveFre S (lamf * m / N) (S.zOf (lamf * m / N) 0) (S.qOf (lamf * m / N) 0)
          (S.pOf (lamf * m / N) 0) y +
        α m * waveFim S (lamf * m / N) (S.zOf (lamf * m / N) 0) (S.qOf (lamf * m / N) 0)
          (S.pOf (lamf * m / N) 0) y)
  have hlift_eq : ∀ x y, liftZ S lamf N Ap α β (x, y) =
      ∑ m ∈ Ap, (Acoeff m y * cos (m * x / N) + Bcoeff m y * sin (m * x / N)) := by
    intro x y
    unfold liftZ
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [Acoeff, Bcoeff]; ring
  have hfcos_eq : ∀ y, fcos N n (liftZ S lamf N Ap α β) y = Acoeff n y := by
    intro y
    unfold fcos
    have hmul : ∀ x, liftZ S lamf N Ap α β (x, y) * cos (n * x / N) =
        ∑ m ∈ Ap, (Acoeff m y * (cos (m * x / N) * cos (n * x / N)) +
          Bcoeff m y * (sin (m * x / N) * cos (n * x / N))) := by
      intro x; rw [hlift_eq x y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hmul]
    rw [intervalIntegral_finset_sum_p Ap _ (fun m _ => by
      exact (by fun_prop : Continuous fun x => Acoeff m y * (cos (m * x / N) * cos (n * x / N)) +
        Bcoeff m y * (sin (m * x / N) * cos (n * x / N))).intervalIntegrable _ _)]
    have hterm : ∀ m ∈ Ap,
        (∫ x in (0 : ℝ)..(2 * π * N), Acoeff m y * (cos (m * x / N) * cos (n * x / N)) +
          Bcoeff m y * (sin (m * x / N) * cos (n * x / N))) =
        if m = n then Acoeff m y * (π * N) else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (hAp m hm).1
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x => Acoeff m y * (cos (m * x / N) * cos (n * x / N))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => Bcoeff m y * (sin (m * x / N) * cos (n * x / N))).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        PassageAux.integral_cos_mul_cos N hN m n hm1 hn1]
      have hsc : (∫ x in (0 : ℝ)..(2 * π * N), sin (m * x / N) * cos (n * x / N)) = 0 := by
        simpa [mul_comm] using PassageAux.integral_cos_mul_sin N hN n m
      rw [hsc, mul_zero, add_zero]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Ap n, ite_eq_left_iff.mpr (fun h => (h hn).elim)]
    have hpiN : π * (N : ℝ) ≠ 0 := by positivity
    field_simp
  have hfsin_eq : ∀ y, fsin N n (liftZ S lamf N Ap α β) y = Bcoeff n y := by
    intro y
    unfold fsin
    have hmul : ∀ x, liftZ S lamf N Ap α β (x, y) * sin (n * x / N) =
        ∑ m ∈ Ap, (Acoeff m y * (cos (m * x / N) * sin (n * x / N)) +
          Bcoeff m y * (sin (m * x / N) * sin (n * x / N))) := by
      intro x; rw [hlift_eq x y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hmul]
    rw [intervalIntegral_finset_sum_p Ap _ (fun m _ => by
      exact (by fun_prop : Continuous fun x => Acoeff m y * (cos (m * x / N) * sin (n * x / N)) +
        Bcoeff m y * (sin (m * x / N) * sin (n * x / N))).intervalIntegrable _ _)]
    have hterm : ∀ m ∈ Ap,
        (∫ x in (0 : ℝ)..(2 * π * N), Acoeff m y * (cos (m * x / N) * sin (n * x / N)) +
          Bcoeff m y * (sin (m * x / N) * sin (n * x / N))) =
        if m = n then Bcoeff m y * (π * N) else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := (hAp m hm).1
      rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun x => Acoeff m y * (cos (m * x / N) * sin (n * x / N))).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x => Bcoeff m y * (sin (m * x / N) * sin (n * x / N))).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        PassageAux.integral_cos_mul_sin N hN m n, PassageAux.integral_sin_mul_sin N hN m n hm1 hn1,
        mul_zero, zero_add]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Ap n, ite_eq_left_iff.mpr (fun h => (h hn).elim)]
    have hpiN : π * (N : ℝ) ≠ 0 := by positivity
    field_simp
  -- Step 2: Algebraic cancellation `φ * waveFre = z * qn` and `φ * waveFim = z * Pn` a.e. on `E₊`
  have hcancel_pos : ∀ᵐ y ∂(volume.restrict S.P.Eplus),
      S.P.φ y * waveFre S κ z qn Pn y = z * qn y ∧
      S.P.φ y * waveFim S κ z qn Pn y = z * Pn y := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hcrit.eqD, hcrit.eqK] with y hy hD hK
    have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
    have hU_pos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
    have hUB : |S.UB 0 y| = S.U y := by
      unfold Shear.UB; rw [zero_mul, add_zero, abs_of_pos hU_pos]
    simp only [Shear.opD, Shear.opK, hUB] at hD hK
    have hGev : S.P.φ y * S.Gev κ (fun t => S.P.φ t * qn t) y = S.U y * qn y + z * Pn y := by
      linarith
    have hGod : S.P.φ y * S.God κ (fun t => S.P.φ t * Pn t) y = S.U y * Pn y - z * qn y := by
      linarith
    have hden : S.U y ^ 2 + z ^ 2 ≠ 0 := by positivity
    unfold waveFre waveFim
    rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul]
    constructor
    · have hnum : S.P.φ y * (z * (S.Gev κ (fun t => S.P.φ t * qn t) y * S.U y -
          z * S.God κ (fun t => S.P.φ t * Pn t) y)) =
          z * (S.U y ^ 2 + z ^ 2) * qn y := by
        calc S.P.φ y * (z * (S.Gev κ (fun t => S.P.φ t * qn t) y * S.U y -
              z * S.God κ (fun t => S.P.φ t * Pn t) y))
            = z * ((S.P.φ y * S.Gev κ (fun t => S.P.φ t * qn t) y) * S.U y -
              z * (S.P.φ y * S.God κ (fun t => S.P.φ t * Pn t) y)) := by ring
          _ = z * ((S.U y * qn y + z * Pn y) * S.U y - z * (S.U y * Pn y - z * qn y)) := by
              rw [hGev, hGod]
          _ = z * (S.U y ^ 2 + z ^ 2) * qn y := by ring
      rw [← mul_div_assoc, hnum]
      field_simp
    · have hnum : S.P.φ y * (z * (S.God κ (fun t => S.P.φ t * Pn t) y * S.U y +
          z * S.Gev κ (fun t => S.P.φ t * qn t) y)) =
          z * (S.U y ^ 2 + z ^ 2) * Pn y := by
        calc S.P.φ y * (z * (S.God κ (fun t => S.P.φ t * Pn t) y * S.U y +
              z * S.Gev κ (fun t => S.P.φ t * qn t) y))
            = z * ((S.P.φ y * S.God κ (fun t => S.P.φ t * Pn t) y) * S.U y +
              z * (S.P.φ y * S.Gev κ (fun t => S.P.φ t * qn t) y)) := by ring
          _ = z * ((S.U y * Pn y - z * qn y) * S.U y + z * (S.U y * qn y + z * Pn y)) := by
              rw [hGev, hGod]
          _ = z * (S.U y ^ 2 + z ^ 2) * Pn y := by ring
      rw [← mul_div_assoc, hnum]
      field_simp
  -- Step 3: Evaluate the 4 pairings on `E` via parity + `setIntegral_E_eq_sum`
  have hint_qq : IntegrableOn (fun y => qn y * qn y) (Icc S.P.lo S.P.hi) :=
    hcrit.q_L2.integrable_mul hcrit.q_L2
  have hint_PP : IntegrableOn (fun y => Pn y * Pn y) (Icc S.P.lo S.P.hi) :=
    hcrit.P_L2.integrable_mul hcrit.P_L2
  have hint_Pq : IntegrableOn (fun y => Pn y * qn y) (Icc S.P.lo S.P.hi) :=
    hcrit.P_L2.integrable_mul hcrit.q_L2
  have hint_qP : IntegrableOn (fun y => qn y * Pn y) (Icc S.P.lo S.P.hi) :=
    hcrit.q_L2.integrable_mul hcrit.P_L2
  -- Helper: given an integrand `g` that is even/odd (`g (-y) = s * g y`, `s = ±1`) and agrees
  -- a.e. on `E₊` with an integrable function `h`, compute `∫ y in E, g y`
  have hpair_eval : ∀ (g h : ℝ → ℝ) (s : ℝ),
      (∀ y, g (-y) = s * g y) →
      (∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)), g y = h y) →
      IntegrableOn h (Icc S.P.lo S.P.hi) →
      (∫ y in S.P.E, g y) = (s + 1) * ∫ y in S.P.lo..S.P.hi, h y := by
    intro g h s hpar hae hh
    have hg_pos : IntegrableOn g (Icc S.P.lo S.P.hi) := hh.congr_fun_ae (Filter.EventuallyEq.symm hae)
    have hg_neg : IntegrableOn g (Icc (-S.P.hi) (-S.P.lo)) := by
      have h1 : IntegrableOn (fun y => g (-y)) (Icc S.P.lo S.P.hi) :=
        IntegrableOn.congr_fun (hg_pos.const_mul s) (fun y _ => (hpar y).symm) measurableSet_Icc
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -S.P.hi ≤ -S.P.lo)]
      have h2 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).mpr h1).comp_sub_left 0
      simpa using h2.symm
    rw [setIntegral_E_eq_sum hlo_pos hlo_le hg_pos hg_neg]
    have hcomp : (∫ y in S.P.lo..S.P.hi, g (-y)) = s * ∫ y in S.P.lo..S.P.hi, g y := by
      simp_rw [hpar]; rw [intervalIntegral.integral_const_mul]
    have hcongr : (∫ y in S.P.lo..S.P.hi, g y) = ∫ y in S.P.lo..S.P.hi, h y := by
      rw [intervalIntegral.integral_of_le hlo_le, intervalIntegral.integral_of_le hlo_le,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact integral_congr_ae hae
    rw [hcomp, hcongr]; ring
  have h1_eval : (∫ y in S.P.E, Pn |y| * Real.sign y * S.P.φ y * waveFre S κ z qn Pn y) =
      z * S.ip Pn qn := by
    have h := hpair_eval (fun y => Pn |y| * Real.sign y * S.P.φ y * waveFre S κ z qn Pn y)
      (fun y => z * (Pn y * qn y)) 1
      (fun y => by
        rw [abs_neg, Real.sign_neg, hS.strip.φ_even, (waveF_parity S hU_odd κ z qn Pn y).1]; ring)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hcancel_pos] with y hy hc
        have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
        rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos]
        calc Pn y * 1 * S.P.φ y * waveFre S κ z qn Pn y
            = Pn y * (S.P.φ y * waveFre S κ z qn Pn y) := by ring
          _ = Pn y * (z * qn y) := by rw [hc.1]
          _ = z * (Pn y * qn y) := by ring)
      (hint_Pq.const_mul z)
    rw [h, intervalIntegral.integral_const_mul]
    unfold Shear.ip; ring
  have h2_eval : (∫ y in S.P.E, Pn |y| * Real.sign y * S.P.φ y * waveFim S κ z qn Pn y) = 0 := by
    have h := hpair_eval (fun y => Pn |y| * Real.sign y * S.P.φ y * waveFim S κ z qn Pn y)
      (fun y => z * (Pn y * Pn y)) (-1)
      (fun y => by
        rw [abs_neg, Real.sign_neg, hS.strip.φ_even, (waveF_parity S hU_odd κ z qn Pn y).2]; ring)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hcancel_pos] with y hy hc
        have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
        rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos]
        calc Pn y * 1 * S.P.φ y * waveFim S κ z qn Pn y
            = Pn y * (S.P.φ y * waveFim S κ z qn Pn y) := by ring
          _ = Pn y * (z * Pn y) := by rw [hc.2]
          _ = z * (Pn y * Pn y) := by ring)
      (hint_PP.const_mul z)
    rw [h]; ring
  have h3_eval : (∫ y in S.P.E, qn |y| * S.P.φ y * waveFre S κ z qn Pn y) = 0 := by
    have h := hpair_eval (fun y => qn |y| * S.P.φ y * waveFre S κ z qn Pn y)
      (fun y => z * (qn y * qn y)) (-1)
      (fun y => by
        rw [abs_neg, hS.strip.φ_even, (waveF_parity S hU_odd κ z qn Pn y).1]; ring)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hcancel_pos] with y hy hc
        have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
        rw [abs_of_pos hy_pos, mul_assoc, hc.1]; ring)
      (hint_qq.const_mul z)
    rw [h]; ring
  have h4_eval : (∫ y in S.P.E, qn |y| * S.P.φ y * waveFim S κ z qn Pn y) = z * S.ip qn Pn := by
    have h := hpair_eval (fun y => qn |y| * S.P.φ y * waveFim S κ z qn Pn y)
      (fun y => z * (qn y * Pn y)) 1
      (fun y => by
        rw [abs_neg, hS.strip.φ_even, (waveF_parity S hU_odd κ z qn Pn y).2]; ring)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hcancel_pos] with y hy hc
        have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
        rw [abs_of_pos hy_pos, mul_assoc, hc.2]; ring)
      (hint_qP.const_mul z)
    rw [h, intervalIntegral.integral_const_mul]
    unfold Shear.ip; ring
  -- Integrability on `E` for linearity of `pairP` and `pairQ`
  have hint_E_of_par : ∀ (g h : ℝ → ℝ) (s : ℝ),
      (∀ y, g (-y) = s * g y) →
      (∀ᵐ y ∂(volume.restrict (Icc S.P.lo S.P.hi)), g y = h y) →
      IntegrableOn h (Icc S.P.lo S.P.hi) →
      IntegrableOn g S.P.E := by
    intro g h s hpar hae hh
    have hg_pos : IntegrableOn g (Icc S.P.lo S.P.hi) := hh.congr_fun_ae (Filter.EventuallyEq.symm hae)
    have hg_neg : IntegrableOn g (Icc (-S.P.hi) (-S.P.lo)) := by
      have h1 : IntegrableOn (fun y => g (-y)) (Icc S.P.lo S.P.hi) :=
        IntegrableOn.congr_fun (hg_pos.const_mul s) (fun y _ => (hpar y).symm) measurableSet_Icc
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -S.P.hi ≤ -S.P.lo)]
      have h2 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hlo_le).mpr h1).comp_sub_left 0
      simpa using h2.symm
    have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := by
      ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
      rcases le_total 0 y with hy | hy
      · rw [abs_of_nonneg hy]; exact ⟨Or.inr, fun h => h.elim (fun h => by linarith) id⟩
      · rw [abs_of_nonpos hy]; exact ⟨fun h => Or.inl ⟨by linarith, by linarith⟩,
          fun h => h.elim (fun h => ⟨by linarith, by linarith⟩) (fun h => by linarith)⟩
    rw [hE_eq]
    exact hg_neg.union hg_pos
  have hint1 : IntegrableOn (fun y => Pn |y| * Real.sign y * S.P.φ y * waveFre S κ z qn Pn y) S.P.E :=
    hint_E_of_par _ (fun y => z * (Pn y * qn y)) 1
      (fun y => by rw [abs_neg, Real.sign_neg, hS.strip.φ_even, (waveF_parity S hU_odd κ z qn Pn y).1]; ring)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc, hcancel_pos] with y hy hc
          have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
          rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos]
          calc Pn y * 1 * S.P.φ y * waveFre S κ z qn Pn y
              = Pn y * (S.P.φ y * waveFre S κ z qn Pn y) := by ring
            _ = Pn y * (z * qn y) := by rw [hc.1]
            _ = z * (Pn y * qn y) := by ring)
      (hint_Pq.const_mul z)
  have hint2 : IntegrableOn (fun y => Pn |y| * Real.sign y * S.P.φ y * waveFim S κ z qn Pn y) S.P.E :=
    hint_E_of_par _ (fun y => z * (Pn y * Pn y)) (-1)
      (fun y => by rw [abs_neg, Real.sign_neg, hS.strip.φ_even, (waveF_parity S hU_odd κ z qn Pn y).2]; ring)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc, hcancel_pos] with y hy hc
          have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
          rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos]
          calc Pn y * 1 * S.P.φ y * waveFim S κ z qn Pn y
              = Pn y * (S.P.φ y * waveFim S κ z qn Pn y) := by ring
            _ = Pn y * (z * Pn y) := by rw [hc.2]
            _ = z * (Pn y * Pn y) := by ring)
      (hint_PP.const_mul z)
  have hint3 : IntegrableOn (fun y => qn |y| * S.P.φ y * waveFre S κ z qn Pn y) S.P.E :=
    hint_E_of_par _ (fun y => z * (qn y * qn y)) (-1)
      (fun y => by rw [abs_neg, hS.strip.φ_even, (waveF_parity S hU_odd κ z qn Pn y).1]; ring)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc, hcancel_pos] with y hy hc
          have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
          rw [abs_of_pos hy_pos, mul_assoc, hc.1]; ring)
      (hint_qq.const_mul z)
  have hint4 : IntegrableOn (fun y => qn |y| * S.P.φ y * waveFim S κ z qn Pn y) S.P.E :=
    hint_E_of_par _ (fun y => z * (qn y * Pn y)) 1
      (fun y => by rw [abs_neg, hS.strip.φ_even, (waveF_parity S hU_odd κ z qn Pn y).2]; ring)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc, hcancel_pos] with y hy hc
          have hy_pos : 0 < y := lt_of_lt_of_le hlo_pos hy.1
          rw [abs_of_pos hy_pos, mul_assoc, hc.2]; ring)
      (hint_qP.const_mul z)
  -- Step 4: `z * ip qn Pn = 1` and `ip Pn qn = ip qn Pn`
  have hip_symm : S.ip Pn qn = S.ip qn Pn := by
    unfold Shear.ip; congr 1
    exact intervalIntegral.integral_congr fun y _ => mul_comm _ _
  have hzip : z * S.ip qn Pn = 1 := by
    have hnorm := hcrit.norm
    have heq : S.ip qn (S.opD κ 0 qn) = -z * S.ip qn Pn := by
      unfold Shear.ip
      have h1 : (∫ y in S.P.lo..S.P.hi, qn y * S.opD κ 0 qn y) =
          ∫ y in S.P.lo..S.P.hi, (-z) * (qn y * Pn y) := by
        rw [intervalIntegral.integral_of_le hlo_le, intervalIntegral.integral_of_le hlo_le,
          Measure.restrict_congr_set Ioc_ae_eq_Icc]
        refine integral_congr_ae ?_
        filter_upwards [hcrit.eqD] with y hy
        rw [hy]; ring
      rw [h1, intervalIntegral.integral_const_mul]; ring
    linarith
  -- Step 5: Compute `pairP` and `pairQ` on `fcos` and `fsin` and finish `growRe`, `growIm`
  have hpA : S.pairP Pn (fcos N n (liftZ S lamf N Ap α β)) = α n * S.ip qn Pn := by
    unfold Shear.pairP
    simp_rw [hfcos_eq]
    have hrewrite : ∀ y, Pn |y| * Real.sign y * S.P.φ y * Acoeff n y =
        (z⁻¹ * α n) * (Pn |y| * Real.sign y * S.P.φ y * waveFre S κ z qn Pn y) -
        (z⁻¹ * β n) * (Pn |y| * Real.sign y * S.P.φ y * waveFim S κ z qn Pn y) := by
      intro y; dsimp [Acoeff, κ, z, qn, Pn]; ring
    simp_rw [hrewrite]
    rw [integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, h1_eval, h2_eval, hip_symm]
    have hz0 : z ≠ 0 := hz_pos.ne'
    field_simp; ring
  have hpB : S.pairP Pn (fsin N n (liftZ S lamf N Ap α β)) = -(β n * S.ip qn Pn) := by
    unfold Shear.pairP
    simp_rw [hfsin_eq]
    have hrewrite : ∀ y, Pn |y| * Real.sign y * S.P.φ y * Bcoeff n y =
        (-(z⁻¹ * β n)) * (Pn |y| * Real.sign y * S.P.φ y * waveFre S κ z qn Pn y) -
        (z⁻¹ * α n) * (Pn |y| * Real.sign y * S.P.φ y * waveFim S κ z qn Pn y) := by
      intro y; dsimp [Bcoeff, κ, z, qn, Pn]; ring
    simp_rw [hrewrite]
    rw [integral_sub (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul, h1_eval, h2_eval, hip_symm]
    have hz0 : z ≠ 0 := hz_pos.ne'
    field_simp; ring
  have hqB : S.pairQ qn (fsin N n (liftZ S lamf N Ap α β)) = -(α n * S.ip qn Pn) := by
    unfold Shear.pairQ
    simp_rw [hfsin_eq]
    have hrewrite : ∀ y, qn |y| * S.P.φ y * Bcoeff n y =
        (-(z⁻¹ * β n)) * (qn |y| * S.P.φ y * waveFre S κ z qn Pn y) -
        (z⁻¹ * α n) * (qn |y| * S.P.φ y * waveFim S κ z qn Pn y) := by
      intro y; dsimp [Bcoeff, κ, z, qn, Pn]; ring
    simp_rw [hrewrite]
    rw [integral_sub (hint3.const_mul _) (hint4.const_mul _),
      integral_const_mul, integral_const_mul, h3_eval, h4_eval]
    have hz0 : z ≠ 0 := hz_pos.ne'
    field_simp; ring
  have hqA : S.pairQ qn (fcos N n (liftZ S lamf N Ap α β)) = -(β n * S.ip qn Pn) := by
    unfold Shear.pairQ
    simp_rw [hfcos_eq]
    have hrewrite : ∀ y, qn |y| * S.P.φ y * Acoeff n y =
        (z⁻¹ * α n) * (qn |y| * S.P.φ y * waveFre S κ z qn Pn y) -
        (z⁻¹ * β n) * (qn |y| * S.P.φ y * waveFim S κ z qn Pn y) := by
      intro y; dsimp [Acoeff, κ, z, qn, Pn]; ring
    simp_rw [hrewrite]
    rw [integral_sub (hint3.const_mul _) (hint4.const_mul _),
      integral_const_mul, integral_const_mul, h3_eval, h4_eval]
    have hz0 : z ≠ 0 := hz_pos.ne'
    field_simp; ring
  unfold Shear.growRe Shear.growIm
  change z / 2 * (S.pairP Pn (fcos N n (liftZ S lamf N Ap α β)) -
      S.pairQ qn (fsin N n (liftZ S lamf N Ap α β))) = α n ∧
    -(z / 2) * (S.pairP Pn (fsin N n (liftZ S lamf N Ap α β)) +
      S.pairQ qn (fcos N n (liftZ S lamf N Ap α β))) = β n
  rw [hpA, hpB, hqB, hqA]
  constructor
  · linear_combination α n * hzip
  · linear_combination β n * hzip

/-! ### Assembly helpers for Proposition `p:earlylow` -/

private lemma hmLe_mono_bound {N : ℝ} {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hf : HmLe N P m f A) : HmLe N P m f B := by
  refine ⟨hf.1, hf.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact pow_le_pow_left₀ hA hAB 2

private lemma hmLe_abs_bound {N : ℝ} {P : Profile} {m : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hf : HmLe N P m f A) : HmLe N P m f |A| := by
  refine ⟨hf.1, ?_⟩
  rw [sq_abs]; exact hf.2

private lemma hmLe_mono_order {N : ℝ} {P : Profile} {j m : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hjm : j ≤ m) (hf : HmLe N P m f A) : HmLe N P j f A := by
  refine ⟨hf.1, le_trans ?_ hf.2⟩
  unfold hmSq
  refine (Finset.sum_le_sum fun p _ =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : min j (j - p) + 1 ≤ min m (m - p) + 1))).trans ?_
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : j + 1 ≤ m + 1))

private lemma hmLe_congr_on_E {N : ℝ} {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ}
    {A : ℝ} (heq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → f p = g p) (hf : HmLe N P m f A) :
    HmLe N P m g A := by
  have hae : f =ᵐ[cylMeasure N P] g := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (PassageAux.measurableSet_symE hP.lo_pos))] with p hp
    exact heq p hp
  refine ⟨hf.1.congr hae, ?_⟩
  have hweak : ∀ p q, weakL2 N P p q g = weakL2 N P p q f := fun p q => by
    unfold weakL2
    refine iSup_congr fun ψ => congrArg ENNReal.ofReal (congrArg abs (integral_congr_ae ?_))
    filter_upwards [hae] with r hr; rw [hr]
  have hsq : hmSq N P m m g = hmSq N P m m f := by
    unfold hmSq
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hweak p q]
  rw [hsq]; exact hf.2

private lemma hmLe_sub_right {N : ℝ} {P : Profile} (hP : P.IsStrip) {m : ℕ} {f g : ℝ × ℝ → ℝ}
    {B₁ B₂ : ℝ} (hB1 : 0 ≤ B₁) (hB2 : 0 ≤ B₂) (hf : HmLe N P m f B₁)
    (hfg : HmLe N P m (fun p => f p - g p) B₂) : HmLe N P m g (2 * (B₁ + B₂)) := by
  have hg_eq : g = fun p => f p - (f p - g p) := by funext p; ring
  have hg_int : Integrable g (cylMeasure N P) := by
    rw [hg_eq]; exact hf.1.sub hfg.1
  refine ⟨hg_int, ?_⟩
  have hweak_le : ∀ p q, weakL2 N P p q g ≤ weakL2 N P p q f + weakL2 N P p q (fun r => f r - g r) := fun p q => by
    refine iSup_le fun ψ => ?_
    have hdxy_t : IsTest N P (dxy p q ψ.1) := by
      have hgen : ∀ (a b : ℕ) (φ : ℝ × ℝ → ℝ), IsTest N P φ → IsTest N P (dxy a b φ) := by
        intro a b
        induction b generalizing a with
        | zero =>
          induction a with
          | zero => intro φ hφ; have : dxy 0 0 φ = φ := by funext r; exact PassageAux.dxyRaw_zero_zero φ r
                    rwa [this]
          | succ a iha =>
            intro φ hφ
            have : dxy (a + 1) 0 φ = dxy a 0 (fun r => deriv (fun x => φ (x, r.2)) r.1) := by
              funext r; exact PassageAux.dxyRaw_succ_x a hφ.1 r
            rw [this]; exact iha _ (PassageAux.isCylTest_deriv_x hφ)
        | succ b ihb =>
          intro φ hφ
          have : dxy a (b + 1) φ = dxy a b (fun r => deriv (fun y => φ (r.1, y)) r.2) := by
            funext r; exact PassageAux.dxyRaw_succ_y a b hφ.1 r
          rw [this]; exact ihb a _ (PassageAux.isCylTest_deriv_y hφ)
      exact hgen p q ψ.1 ψ.2.1
    have hmul_int : ∀ (h : ℝ × ℝ → ℝ), Integrable h (cylMeasure N P) →
        Integrable (fun r => h r * dxy p q ψ.1 r) (cylMeasure N P) := fun h hh => by
      have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ P.E) :=
        isCompact_Icc.prod (PassageAux.isCompact_symE hP.lo_pos)
      obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn hdxy_t.1.continuous.continuousOn
      refine (hh.norm.const_mul (max K 0)).mono' (hh.aestronglyMeasurable.mul hdxy_t.1.continuous.aestronglyMeasurable) ?_
      have h1 : ∀ᵐ r ∂(cylMeasure N P), r.1 ∈ Icc (0 : ℝ) (2 * π * N) :=
        Measure.quasiMeasurePreserving_fst.ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact Ioc_subset_Icc_self hx)
      have h2 : ∀ᵐ r ∂(cylMeasure N P), r.2 ∈ P.E :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (PassageAux.measurableSet_symE hP.lo_pos))
      filter_upwards [h1, h2] with r hr1 hr2
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hKr : |dxy p q ψ.1 r| ≤ max K 0 :=
        (show |dxy p q ψ.1 r| ≤ K by simpa [Real.norm_eq_abs] using hK r ⟨hr1, hr2⟩).trans (le_max_left _ _)
      calc |h r| * |dxy p q ψ.1 r| ≤ |h r| * max K 0 := mul_le_mul_of_nonneg_left hKr (abs_nonneg _)
        _ = max K 0 * |h r| := mul_comm _ _
    have hint_sub : (∫ r, g r * dxy p q ψ.1 r ∂(cylMeasure N P)) =
        (∫ r, f r * dxy p q ψ.1 r ∂(cylMeasure N P)) -
        (∫ r, (f r - g r) * dxy p q ψ.1 r ∂(cylMeasure N P)) := by
      rw [← integral_sub (hmul_int f hf.1) (hmul_int _ hfg.1)]
      refine integral_congr_ae (Eventually.of_forall fun r => by ring)
    have habs : |∫ r, g r * dxy p q ψ.1 r ∂(cylMeasure N P)| ≤
        |∫ r, f r * dxy p q ψ.1 r ∂(cylMeasure N P)| +
        |∫ r, (f r - g r) * dxy p q ψ.1 r ∂(cylMeasure N P)| := by
      rw [hint_sub]; exact abs_sub _ _
    calc ENNReal.ofReal |∫ r, g r * dxy p q ψ.1 r ∂(cylMeasure N P)|
        ≤ ENNReal.ofReal (|∫ r, f r * dxy p q ψ.1 r ∂(cylMeasure N P)| +
            |∫ r, (f r - g r) * dxy p q ψ.1 r ∂(cylMeasure N P)|) := ENNReal.ofReal_le_ofReal habs
      _ = ENNReal.ofReal |∫ r, f r * dxy p q ψ.1 r ∂(cylMeasure N P)| +
            ENNReal.ofReal |∫ r, (f r - g r) * dxy p q ψ.1 r ∂(cylMeasure N P)| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ weakL2 N P p q f + weakL2 N P p q (fun r => f r - g r) :=
          add_le_add (le_iSup_of_le ψ le_rfl) (le_iSup_of_le ψ le_rfl)
  -- Clean ENNReal `sq` inequality: `(a + b)^2 ≤ 4 * (a^2 + b^2)`
  have hsq4 : ∀ a b : ℝ≥0∞, (a + b) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 := fun a b => by
    rcases le_total a b with hab | hba
    · calc (a + b) ^ 2 ≤ (b + b) ^ 2 := by gcongr
        _ = 4 * b ^ 2 := by ring
        _ ≤ 4 * a ^ 2 + 4 * b ^ 2 := le_add_self
    · calc (a + b) ^ 2 ≤ (a + a) ^ 2 := by gcongr
        _ = 4 * a ^ 2 := by ring
        _ ≤ 4 * a ^ 2 + 4 * b ^ 2 := le_self_add
  calc hmSq N P m m g
      ≤ ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (min m (m - p) + 1),
          (4 * weakL2 N P p q f ^ 2 + 4 * weakL2 N P p q (fun r => f r - g r) ^ 2) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
          (show weakL2 N P p q g ^ 2 ≤ (weakL2 N P p q f + weakL2 N P p q (fun r => f r - g r)) ^ 2 by
            have := hweak_le p q; gcongr).trans (hsq4 _ _)
    _ = 4 * hmSq N P m m f + 4 * hmSq N P m m (fun r => f r - g r) := by
        unfold hmSq
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 4 * ENNReal.ofReal (B₁ ^ 2) + 4 * ENNReal.ofReal (B₂ ^ 2) := by
        have h1 := hf.2; have h2 := hfg.2; gcongr
    _ = ENNReal.ofReal (4 * B₁ ^ 2 + 4 * B₂ ^ 2) := by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ((2 * (B₁ + B₂)) ^ 2) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- From `HmLe N S.P 0 (ranP ...) A₂` (`0 ≤ A₂`), deduce the `N`-independent lower bound
`π * N * ∑_{n ∈ Ap} (α_n² + β_n²) ≤ (C_z / 2) * A₂²`. -/
private lemma ranP_sum_sq_le {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {C_z : ℝ} (hCz_pos : 0 < C_z)
    {_lv : Level} {lamf : ℝ} {N : ℕ} {Ap : Finset ℕ} (hN : 1 ≤ N)
    (hAp_pos : ∀ n ∈ Ap, 1 ≤ n)
    (hAp_spec : ∀ n ∈ Ap, S.IsCritical (lamf * n / N) 0 (S.zOf (lamf * n / N) 0)
      (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) ∧ S.zOf (lamf * n / N) 0 ≤ C_z)
    {α β : ℕ → ℝ} {A₂ : ℝ} (hA₂ : 0 ≤ A₂)
    (hranP : HmLe (N : ℝ) S.P 0 (ranP S lamf N Ap α β) A₂) :
    π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) ≤ (C_z / 2) * A₂ ^ 2 := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hAp_L2 : ∀ n ∈ Ap, S.L2 (S.qOf (lamf * n / N) 0) ∧ S.L2 (S.pOf (lamf * n / N) 0) :=
    fun n hn => ⟨(hAp_spec n hn).1.q_L2, (hAp_spec n hn).1.P_L2⟩
  obtain ⟨_, hranP_eq⟩ := ranP_L2_eq hS hN hAp_pos hAp_L2 α β
  have hweak : ∀ ψ : ℝ × ℝ → ℝ, PassageAux.IsCylTest (N : ℝ) S.P.lo S.P.hi ψ →
      (∫ p, ψ p ^ 2 ∂(PassageAux.cylMeas (N : ℝ) S.P.lo S.P.hi)) ≤ 1 →
      |∫ p, ranP S lamf N Ap α β p * ψ p ∂(PassageAux.cylMeas (N : ℝ) S.P.lo S.P.hi)| ≤ A₂ := by
    intro ψ hψ hψ1
    have hle_i : weakL2 (N : ℝ) S.P 0 0 (ranP S lamf N Ap α β) ^ 2 ≤ ENNReal.ofReal (A₂ ^ 2) := by
      simpa [HmLe, HmLeJ, hmSq] using hranP.2
    have h1 : ENNReal.ofReal |∫ p, ranP S lamf N Ap α β p * dxy 0 0 ψ p ∂(cylMeasure (N : ℝ) S.P)| ≤
        weakL2 (N : ℝ) S.P 0 0 (ranP S lamf N Ap α β) :=
      le_iSup (fun φ : {φ : ℝ × ℝ → ℝ // IsTest (N : ℝ) S.P φ ∧ ∫ q, φ q ^ 2 ∂(cylMeasure (N : ℝ) S.P) ≤ 1} =>
        ENNReal.ofReal |∫ q, ranP S lamf N Ap α β q * dxy 0 0 φ.1 q ∂(cylMeasure (N : ℝ) S.P)|) ⟨ψ, hψ, hψ1⟩
    have h2 : ENNReal.ofReal |∫ p, ranP S lamf N Ap α β p * ψ p ∂(cylMeasure (N : ℝ) S.P)| ^ 2 ≤
        ENNReal.ofReal (A₂ ^ 2) := by
      have hd0 : ∀ p, dxy 0 0 ψ p = ψ p := PassageAux.dxyRaw_zero_zero ψ
      simp_rw [hd0] at h1
      exact (show ENNReal.ofReal |∫ p, ranP S lamf N Ap α β p * ψ p ∂(cylMeasure (N : ℝ) S.P)| ^ 2 ≤
        weakL2 (N : ℝ) S.P 0 0 (ranP S lamf N Ap α β) ^ 2 by gcongr).trans hle_i
    rw [← ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h2
    exact (sq_le_sq₀ (abs_nonneg _) hA₂).1 h2
  obtain ⟨_, hL2_le⟩ := PassageAux.L2_le_of_weakL2_raw hNpos hlo hlt hA₂ hranP.1 hweak
  change (∫ p, ranP S lamf N Ap α β p ^ 2 ∂(cylMeasure (N : ℝ) S.P)) ≤ A₂ ^ 2 at hL2_le
  rw [hranP_eq] at hL2_le
  -- Lower bound `S.ip qn qn + S.ip Pn Pn ≥ 2 / C_z` by AM–GM and `z * S.ip qn Pn = 1`
  have hmode_lb : ∀ n ∈ Ap, (2 / C_z) ≤
      S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
      S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) := by
    intro n hn
    obtain ⟨hcr, hz_le⟩ := hAp_spec n hn
    set qn := S.qOf (lamf * n / N) 0
    set Pn := S.pOf (lamf * n / N) 0
    set z := S.zOf (lamf * n / N) 0
    have h2ip : 2 * S.ip qn Pn ≤ S.ip qn qn + S.ip Pn Pn := by
      have hiq : IntervalIntegrable (fun y => qn y * qn y) volume S.P.lo S.P.hi :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).2 (hcr.q_L2.integrable_mul hcr.q_L2)
      have hiP : IntervalIntegrable (fun y => Pn y * Pn y) volume S.P.lo S.P.hi :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).2 (hcr.P_L2.integrable_mul hcr.P_L2)
      have hiqP : IntervalIntegrable (fun y => qn y * Pn y) volume S.P.lo S.P.hi :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).2 (hcr.q_L2.integrable_mul hcr.P_L2)
      have hnn : 0 ≤ ∫ y in S.P.lo..S.P.hi, (qn y - Pn y) ^ 2 :=
        intervalIntegral.integral_nonneg hlt.le fun _ _ => sq_nonneg _
      have hexp : (fun y => (qn y - Pn y) ^ 2) = fun y => qn y * qn y + Pn y * Pn y - 2 * (qn y * Pn y) := by
        funext y; ring
      rw [hexp, intervalIntegral.integral_sub (hiq.add hiP) (hiqP.const_mul 2),
          intervalIntegral.integral_add hiq hiP, intervalIntegral.integral_const_mul] at hnn
      unfold Shear.ip; linarith
    have hip_eq : S.ip qn Pn = z⁻¹ := by
      have h1 : S.ip qn (S.opD (lamf * n / N) 0 qn) = -z * S.ip qn Pn := by
        unfold Shear.ip
        rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
            Measure.restrict_congr_set Ioc_ae_eq_Icc]
        have hae : (fun y => qn y * S.opD (lamf * n / N) 0 qn y) =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)]
            fun y => (-z) * (qn y * Pn y) := by
          filter_upwards [hcr.eqD] with y hy; rw [hy]; ring
        rw [integral_congr_ae hae, integral_const_mul]; ring
      have h2 := hcr.norm
      rw [h1] at h2
      field_simp [hcr.z_pos.ne']; linarith
    have hinv : C_z⁻¹ ≤ z⁻¹ := inv_anti₀ hcr.z_pos hz_le
    calc 2 / C_z = 2 * C_z⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ 2 * z⁻¹ := mul_le_mul_of_nonneg_left hinv two_pos.le
      _ = 2 * S.ip qn Pn := by rw [hip_eq]
      _ ≤ S.ip qn qn + S.ip Pn Pn := h2ip
  have hsum_lb : (2 / C_z) * (π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) ≤ A₂ ^ 2 := by
    calc (2 / C_z) * (π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2))
        = π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) * (2 / C_z) := by
            rw [← Finset.sum_mul]; ring
      _ ≤ π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) *
            (S.ip (S.qOf (lamf * n / N) 0) (S.qOf (lamf * n / N) 0) +
             S.ip (S.pOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_left (hmode_lb n hn) (by positivity)) (by positivity)
      _ ≤ A₂ ^ 2 := hL2_le
  have h2Cz : 0 < 2 / C_z := div_pos two_pos hCz_pos
  have := (le_div_iff₀' h2Cz).2 hsum_lb
  convert this using 1; field_simp [hCz_pos.ne']

/-- Elementary properties of `cf.OK cr Cr lv lamf`: `cr ≤ Cr`, positivity and `lamf ≤ cf.lam` on
`[cf.s0, 0]`, and `HistData.Bdd (lv.se lamf)` whenever `cf.s0 < lv.se lamf ≤ 0`. -/
private lemma coeffs_ok_lam_ge_and_bdd {cr Cr : ℝ} (hcr : 0 < cr)
    {lv : Level} {lamf : ℝ} (hL1 : 1 ≤ lv.L) (hOK : LevelOK lv) (hlamf : 0 < lamf)
    {cf : Coeffs} (hcf : cf.OK cr Cr lv lamf) (hs0_lt_se : cf.s0 < lv.se lamf)
    (hse_le0 : lv.se lamf ≤ 0) :
    cr ≤ Cr ∧
    (∀ s ∈ Icc cf.s0 0, lamf ≤ cf.lam s ∧ 0 < cf.lam s ∧ 0 < cf.eta s ∧ 0 < cf.B s) ∧
    (⟨cf.s0, cf.lam, cf.B, cf.Bhat⟩ : PassageAux.HistData).Bdd (lv.se lamf) := by
  have hLpos : 0 < lv.L := by linarith
  have hQpos : 0 < lv.Q := by rw [hOK.Q_eq]; exact exp_pos _
  have hlpos : 0 < lv.l := by rw [hOK.l_eq]; exact rpow_pos_of_pos hLpos _
  have hs0_neg : cf.s0 < 0 := lt_of_lt_of_le hs0_lt_se hse_le0
  -- Integrating factor `cf.lam s * exp (∫ u in cf.s0..s, cf.eta u)` is constant on `[cf.s0, 0]`
  have hφ_deriv : ∀ s ∈ Icc cf.s0 0,
      HasDerivWithinAt (fun u => cf.lam u * exp (∫ x in cf.s0..u, cf.eta x)) 0 (Icc cf.s0 0) s := by
    intro s hs
    have hI := integral_hasDerivWithinAt_Icc hs0_neg hcf.eta_cont hs
    have hP := (hcf.lam_deriv s hs).mul hI.exp
    convert hP using 1; ring
  have hconst := eq_const_on_Icc hs0_neg.le hφ_deriv
  have hconst_0 := hconst 0 ⟨hs0_neg.le, le_rfl⟩
  have heta_nn : ∀ s ∈ Icc cf.s0 0, 0 ≤ cf.eta s := fun s hs =>
    le_trans (by positivity) (hcf.eta_bd s hs).1
  have hlam_ge : ∀ s ∈ Icc cf.s0 0, lamf ≤ cf.lam s := fun s hs => by
    have hs_eq := hconst s hs
    have heq : cf.lam s * exp (∫ x in cf.s0..s, cf.eta x) = lamf * exp (∫ x in cf.s0..0, cf.eta x) := by
      rw [hs_eq, ← hconst_0, hcf.lam_0]
    have hdiff_int : (∫ x in cf.s0..0, cf.eta x) - (∫ x in cf.s0..s, cf.eta x) = ∫ x in s..0, cf.eta x := by
      have h1 : IntervalIntegrable cf.eta volume cf.s0 s := (hcf.eta_cont.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
      have h2 : IntervalIntegrable cf.eta volume s 0 := (hcf.eta_cont.mono (Icc_subset_Icc hs.1 le_rfl)).intervalIntegrable_of_Icc hs.2
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hint_nn : 0 ≤ ∫ x in s..0, cf.eta x :=
      intervalIntegral.integral_nonneg hs.2 fun x hx => heta_nn x ⟨hs.1.trans hx.1, hx.2⟩
    have hexp_ge1 : 1 ≤ exp (∫ x in s..0, cf.eta x) := one_le_exp hint_nn
    have hlam_eq : cf.lam s = lamf * exp (∫ x in s..0, cf.eta x) := by
      have hpos := exp_pos (∫ x in cf.s0..s, cf.eta x)
      rw [← hdiff_int, exp_sub]
      field_simp [hpos.ne']; linarith
    rw [hlam_eq]; exact le_mul_of_one_le_right hlamf.le hexp_ge1
  have hpos_all : ∀ s ∈ Icc cf.s0 0, lamf ≤ cf.lam s ∧ 0 < cf.lam s ∧ 0 < cf.eta s ∧ 0 < cf.B s := by
    intro s hs
    have hlg := hlam_ge s hs
    have hlp : 0 < cf.lam s := lt_of_lt_of_le hlamf hlg
    have hsq : 0 < √(cf.lam s) := sqrt_pos.2 hlp
    have he : 0 < cf.eta s := lt_of_lt_of_le (by positivity) (hcf.eta_bd s hs).1
    have hB : 0 < cf.B s := lt_of_lt_of_le (by positivity) (hcf.B_bd s hs).1
    exact ⟨hlg, hlp, he, hB⟩
  have hcrCr : cr ≤ Cr := by
    have hB0 := hcf.B_bd 0 ⟨hs0_neg.le, le_rfl⟩
    rw [hcf.lam_0] at hB0
    have hfac : 0 < √lamf / lv.Q := div_pos (sqrt_pos.2 hlamf) hQpos
    have hle : cr * (√lamf / lv.Q) ≤ Cr * (√lamf / lv.Q) := by
      calc cr * (√lamf / lv.Q) = cr * √lamf / lv.Q := by ring
        _ ≤ cf.B 0 := hB0.1
        _ ≤ Cr * √lamf / lv.Q := hB0.2
        _ = Cr * (√lamf / lv.Q) := by ring
    exact le_of_mul_le_mul_right hle hfac
  have hbdd : (⟨cf.s0, cf.lam, cf.B, cf.Bhat⟩ : PassageAux.HistData).Bdd (lv.se lamf) := by
    have hlam_c : ContinuousOn cf.lam (Icc cf.s0 0) := fun s hs => (hcf.lam_deriv s hs).continuousWithinAt
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hlam_c
    obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcf.B_cont
    obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn hcf.Bhat_cont
    set M := max (max M1 M2) (max M3 0)
    refine ⟨M, (le_max_right M3 0).trans (le_max_right _ _), fun τ hτ => ?_, fun s hs => ?_⟩
    · have hs_mem : PassageAux.histTimeI cf.s0 (lv.se lamf) τ ∈ Icc cf.s0 0 := by
        have h := PassageAux.histTimeI_mapsTo_Icc hs0_lt_se.le hτ
        exact ⟨h.1, h.2.trans hse_le0⟩
      exact ⟨(show |cf.lam _| ≤ M1 by simpa [Real.norm_eq_abs] using hM1 _ hs_mem).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (show |cf.B _| ≤ M2 by simpa [Real.norm_eq_abs] using hM2 _ hs_mem).trans ((le_max_right _ _).trans (le_max_left _ _)),
        (show |cf.Bhat _| ≤ M3 by simpa [Real.norm_eq_abs] using hM3 _ hs_mem).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · have hs_mem : s ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
      exact ⟨(show |cf.lam s| ≤ M1 by simpa [Real.norm_eq_abs] using hM1 s hs_mem).trans ((le_max_left _ _).trans (le_max_left _ _)),
        (show |cf.B s| ≤ M2 by simpa [Real.norm_eq_abs] using hM2 s hs_mem).trans ((le_max_right _ _).trans (le_max_left _ _)),
        (show |cf.Bhat s| ≤ M3 by simpa [Real.norm_eq_abs] using hM3 s hs_mem).trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  exact ⟨hcrCr, hpos_all, hbdd⟩

/-- Convert any `cf.OK cr Cr lv lamf` (at large `L`) and `δ > 0` into a `SmoothCoeffsData` center
whose smoothed `B` is within `δ` of `cf.B` on `[cf.s0, 0]`. -/
private lemma coeffs_to_smoothData {S : Shear} {c C cr Cr α₀ : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hα₀ : 0 < α₀) :
    ∃ C_fr' L_sm : ℝ, 0 ≤ C_fr' ∧ 1 ≤ L_sm ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (cf : Coeffs),
        L_sm ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
        (cf.s0 < lv.se lamf ∧ lv.se lamf ≤ 0 ∧ -cf.s0 ≤ lv.Q ^ 2) ∧
        ∀ (δ : ℝ), 0 < δ →
          ∃ D : PassageAux.SmoothCoeffsData S (cr / 2) (2 * max Cr cr) α₀ C_fr',
            D.L = lv.L ∧ D.l = lv.l ∧ D.Q = lv.Q ∧ D.lamf = lamf ∧
            D.h = lv.h lamf ∧ D.s₀ = cf.s0 ∧ D.s_e = lv.se lamf ∧
            D.lam = cf.lam ∧ D.eta = cf.eta ∧
            (∀ s, D.wt s = lv.omega lamf α₀ s) ∧
            ∀ s ∈ Icc cf.s0 0, |D.B s - cf.B s| ≤ δ := by
  have hlamC : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨C_fr, L_fr, hfreeze_all⟩ := Coeffs.freeze cr Cr (S.lamC / 2) S.lamC hcr (half_pos hlamC) 14
  set C_fr' : ℝ := max C_fr 0 + 1
  set L_sm : ℝ := max (max L_fr 2) (2 * (256 + α₀) / S.lamC + 1)
  refine ⟨C_fr', L_sm, by dsimp [C_fr']; positivity, by dsimp [L_sm]; linarith [le_max_right L_fr 2, le_max_left (max L_fr 2) (2 * (256 + α₀) / S.lamC + 1)], ?_⟩
  intro lv lamf q Pv cf hL hOK htuned hcf
  have hL_fr : L_fr ≤ lv.L := (le_max_left L_fr 2).trans ((le_max_left _ _).trans hL)
  have hL2 : 2 ≤ lv.L := (le_max_right L_fr 2).trans ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ lv.L := by linarith
  have hLpos : 0 < lv.L := by linarith
  have hL_sb : 2 * (256 + α₀) / S.lamC ≤ lv.L := by
    have := (le_max_right (max L_fr 2) (2 * (256 + α₀) / S.lamC + 1)).trans hL; linarith
  have hlamf_lo : S.lamC / 2 ≤ lamf := htuned.near
  have hlamf_lt : lamf < S.lamC := htuned.lt
  have hlamf_pos : 0 < lamf := by linarith
  have hQpos : 0 < lv.Q := by rw [hOK.Q_eq]; exact exp_pos _
  have hQ1 : 1 ≤ lv.Q := by rw [hOK.Q_eq]; exact one_le_exp (sq_nonneg _)
  have hlpos : 0 < lv.l := by rw [hOK.l_eq]; exact rpow_pos_of_pos hLpos _
  have hh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  have hse_le0 : lv.se lamf ≤ 0 := by
    unfold Level.se Level.S; exact neg_nonpos.2 (div_nonneg (sq_nonneg _) hh_pos.le)
  obtain ⟨hfr_bd, hint_eta0, hs0_Q2, hs0_lt_se14⟩ :=
    hfreeze_all lv lamf cf hL_fr hOK hlamf_lo hlamf_lt.le hcf
  have hL14_pos : 0 < lv.L ^ (14 : ℝ) := rpow_pos_of_pos hLpos 14
  have hs0_lt_se : cf.s0 < lv.se lamf := by linarith
  have hlogQ_sq : log lv.Q ^ 2 ≤ 256 * lv.L := by
    rw [hOK.Q_eq, log_exp]
    have hlog1 : log lv.L ≤ 4 * lv.L ^ (1 / 4 : ℝ) := by
      have := log_rpow_le_mul hLpos (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hlog_nn : 0 ≤ log lv.L := log_nonneg hL1
    calc (log lv.L ^ 2) ^ 2 = log lv.L ^ 4 := by ring
      _ ≤ (4 * lv.L ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ hlog_nn hlog1 4
      _ = 256 * (lv.L ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by ring
      _ = 256 * lv.L := by
          rw [← rpow_natCast, ← rpow_mul hLpos.le]; norm_num
  have hse_sub_sb_le : α₀ * lv.L / lv.h lamf ≤ lv.L ^ (14 : ℝ) := by
    have hL14_eq : lv.L ^ (14 : ℝ) = lv.L * lv.L ^ (13 : ℕ) := by
      rw [show (14 : ℝ) = (14 : ℕ) by norm_num, rpow_natCast]; ring
    rw [hL14_eq]; unfold Level.h
    have hdiv : α₀ * lv.L / (lamf / lv.L ^ 12) = (α₀ / lamf) * lv.L ^ (13 : ℕ) := by
      field_simp [hlamf_pos.ne', hLpos.ne']
    rw [hdiv]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hLpos.le 13)
    have h1 : α₀ / lamf ≤ 2 * α₀ / S.lamC := by
      rw [div_le_div_iff₀ hlamf_pos hlamC]; nlinarith
    have h2 : 2 * α₀ / S.lamC ≤ 2 * (256 + α₀) / S.lamC :=
      div_le_div_of_nonneg_right (by linarith) hlamC.le
    exact (h1.trans h2).trans hL_sb
  set s_b : ℝ := lv.se lamf - α₀ * lv.L / lv.h lamf
  have hs0_lt_sb : cf.s0 < s_b := by dsimp [s_b]; linarith
  have hsb_ge_L14 : -(lv.L ^ (14 : ℝ)) ≤ s_b := by
    have hneg_sb : -s_b = (log lv.Q ^ 2 + α₀ * lv.L) / lv.h lamf := by
      dsimp [s_b]; unfold Level.se Level.S; ring
    have hL14_eq : lv.L ^ (14 : ℝ) = lv.L * lv.L ^ (13 : ℕ) := by
      rw [show (14 : ℝ) = (14 : ℕ) by norm_num, rpow_natCast]; ring
    have hle : -s_b ≤ lv.L ^ (14 : ℝ) := by
      rw [hneg_sb, hL14_eq]; unfold Level.h
      have h1 : (log lv.Q ^ 2 + α₀ * lv.L) / (lamf / lv.L ^ 12) =
          ((log lv.Q ^ 2 + α₀ * lv.L) / lamf) * lv.L ^ (12 : ℕ) := by
        field_simp [hlamf_pos.ne', hLpos.ne']
      rw [h1]
      have h2 : (log lv.Q ^ 2 + α₀ * lv.L) / lamf ≤ (2 * (256 + α₀) / S.lamC) * lv.L := by
        rw [div_le_iff₀ hlamf_pos]
        have h3 : (256 + α₀) * lv.L ≤ (2 * (256 + α₀) / S.lamC) * lv.L * lamf := by
          have : 1 ≤ 2 / S.lamC * lamf := by
            rw [div_mul_eq_mul_div, one_le_div hlamC]; linarith
          calc (256 + α₀) * lv.L = (256 + α₀) * lv.L * 1 := (mul_one _).symm
            _ ≤ (256 + α₀) * lv.L * (2 / S.lamC * lamf) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = (2 * (256 + α₀) / S.lamC) * lv.L * lamf := by ring
        linarith
      calc ((log lv.Q ^ 2 + α₀ * lv.L) / lamf) * lv.L ^ (12 : ℕ)
          ≤ ((2 * (256 + α₀) / S.lamC) * lv.L) * lv.L ^ (12 : ℕ) :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg hLpos.le 12)
        _ ≤ (lv.L * lv.L) * lv.L ^ (12 : ℕ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL_sb hLpos.le) (pow_nonneg hLpos.le 12)
        _ = lv.L * lv.L ^ (13 : ℕ) := by ring
    linarith
  refine ⟨⟨hs0_lt_se, hse_le0, hs0_Q2⟩, fun δ hδ => ?_⟩
  obtain ⟨hcrCr, hpos_all, _⟩ := coeffs_ok_lam_ge_and_bdd hcr hL1 hOK hlamf_pos hcf hs0_lt_se hse_le0
  have hs0_neg : cf.s0 < 0 := lt_of_lt_of_le hs0_lt_se hse_le0
  obtain ⟨B_s, B_s', hBs'_cont, hBs_deriv, hBs_close, hBs_equiv, hBs'_bd⟩ :=
    PassageAux.exists_smooth_B_approx hs0_neg hcr hcrCr hcf.B_cont hcf.eta_cont
      (fun s hs => (hpos_all s hs).2.2.2) (fun s hs => (hpos_all s hs).2.2.1) hcf.B_decr hδ
  have hsub_se : Icc cf.s0 (lv.se lamf) ⊆ Icc cf.s0 0 := Icc_subset_Icc le_rfl hse_le0
  have hCr_le_max : Cr ≤ max Cr cr := le_max_left _ _
  have hcr_le_2max : cr / 2 ≤ 2 * max Cr cr := by linarith [le_max_right Cr cr]
  refine ⟨{
    L := lv.L
    l := lv.l
    Q := lv.Q
    lamf := lamf
    h := lv.h lamf
    s₀ := cf.s0
    s_b := s_b
    s_e := lv.se lamf
    lam := cf.lam
    eta := cf.eta
    B := B_s
    dB := B_s'
    hL_ge := hL1
    hl_eq := hOK.l_eq
    hQ_eq := hOK.Q_eq
    hlamf_lo := hlamf_lo
    hlamf_lt := hlamf_lt
    hz_tuned := zOf_eq hS lamf 0 hlamf_pos le_rfl htuned.crit
    hh_eq := rfl
    hs_e_eq := rfl
    hs_b_eq := rfl
    hs0_lt_sb := hs0_lt_sb
    hs0_lower := by
      have : (cr / 2) * lv.Q * lv.l ^ 11 ≤ cr * lv.Q * lv.l ^ 11 := by
        have hnn : 0 ≤ lv.Q * lv.l ^ 11 := by positivity
        nlinarith
      exact this.trans hcf.s0_lower
    hs0_upper := hcf.s0_upper.trans (by
      have hnn : 0 ≤ lv.Q * lv.l ^ 11 := by positivity
      have h2Cr : Cr ≤ 2 * max Cr cr := by linarith [le_max_left Cr cr, le_max_right Cr cr]
      nlinarith)
    hcr_pos := half_pos hcr
    hcr_le_Cr := hcr_le_2max
    hα₀_pos := hα₀
    hCfr_nn := by dsimp [C_fr']; positivity
    hlam_s0 := hcf.lam_s0
    hlam_pos := fun s hs => (hpos_all s (hsub_se hs)).2.1
    hlam_ge := fun s hs => (hpos_all s (hsub_se hs)).1
    hlam_deriv := fun s hs => (hcf.lam_deriv s (hsub_se hs)).mono hsub_se
    heta_cont := hcf.eta_cont.mono hsub_se
    heta_bd := fun s hs => by
      have hbd := hcf.eta_bd s (hsub_se hs)
      have hfac : 0 ≤ √(cf.lam s) / (lv.Q * lv.l ^ 11) := by positivity
      refine ⟨?_, ?_⟩
      · calc (cr / 2) * √(cf.lam s) / (lv.Q * lv.l ^ 11) = (cr / 2) * (√(cf.lam s) / (lv.Q * lv.l ^ 11)) := by ring
          _ ≤ cr * (√(cf.lam s) / (lv.Q * lv.l ^ 11)) := mul_le_mul_of_nonneg_right (by linarith) hfac
          _ = cr * √(cf.lam s) / (lv.Q * lv.l ^ 11) := by ring
          _ ≤ cf.eta s := hbd.1
      · calc cf.eta s ≤ Cr * √(cf.lam s) / (lv.Q * lv.l ^ 11) := hbd.2
          _ = Cr * (√(cf.lam s) / (lv.Q * lv.l ^ 11)) := by ring
          _ ≤ (2 * max Cr cr) * (√(cf.lam s) / (lv.Q * lv.l ^ 11)) :=
              mul_le_mul_of_nonneg_right (by linarith [le_max_left Cr cr, le_max_right Cr cr]) hfac
          _ = (2 * max Cr cr) * √(cf.lam s) / (lv.Q * lv.l ^ 11) := by ring
    hB_pos := fun s hs => lt_of_lt_of_le (mul_pos (by norm_num) (hpos_all s (hsub_se hs)).2.2.2) (hBs_equiv s (hsub_se hs)).1
    hB_bd := fun s hs => by
      have hbd := hcf.B_bd s (hsub_se hs)
      have heq := hBs_equiv s (hsub_se hs)
      have hfac : 0 ≤ √(cf.lam s) / lv.Q := by positivity
      refine ⟨?_, ?_⟩
      · calc (cr / 2) * √(cf.lam s) / lv.Q = (1 / 2 : ℝ) * (cr * √(cf.lam s) / lv.Q) := by ring
          _ ≤ (1 / 2 : ℝ) * cf.B s := mul_le_mul_of_nonneg_left hbd.1 (by norm_num)
          _ ≤ B_s s := heq.1
      · calc B_s s ≤ 2 * cf.B s := heq.2
          _ ≤ 2 * (Cr * √(cf.lam s) / lv.Q) := mul_le_mul_of_nonneg_left hbd.2 (by norm_num)
          _ = (2 * Cr) * (√(cf.lam s) / lv.Q) := by ring
          _ ≤ (2 * max Cr cr) * (√(cf.lam s) / lv.Q) := mul_le_mul_of_nonneg_right (by linarith) hfac
          _ = (2 * max Cr cr) * √(cf.lam s) / lv.Q := by ring
    hB_deriv := fun s hs => (hBs_deriv s (hsub_se hs)).hasDerivWithinAt
    hdB_cont := hBs'_cont.mono hsub_se
    hdB_bd := fun s hs => by
      have hbd := hBs'_bd s (hsub_se hs)
      have hnn : 0 ≤ cf.eta s * B_s s := mul_nonneg (hpos_all s (hsub_se hs)).2.2.1.le
        (lt_of_lt_of_le (mul_pos (by norm_num) (hpos_all s (hsub_se hs)).2.2.2) (hBs_equiv s (hsub_se hs)).1).le
      exact ⟨hbd.1, hbd.2.trans (by nlinarith)⟩
    hfreeze := fun s hs => by
      have hs0 : s ∈ Icc cf.s0 0 := ⟨(hs0_lt_sb.le).trans hs.1, hs.2.trans hse_le0⟩
      have hfr := hfr_bd s hs0 (hsb_ge_L14.trans hs.1)
      have hBs2 := (hBs_equiv s hs0).2
      have hBpos := (hpos_all s hs0).2.2.2
      have hL_pow : 2 * lv.L ^ C_fr ≤ lv.L ^ C_fr' := by
        have hle1 : lv.L ^ C_fr ≤ lv.L ^ (max C_fr 0) :=
          rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
        calc 2 * lv.L ^ C_fr ≤ lv.L * lv.L ^ (max C_fr 0) :=
              mul_le_mul hL2 hle1 (rpow_pos_of_pos hLpos _).le hLpos.le
          _ = lv.L ^ (1 : ℝ) * lv.L ^ (max C_fr 0) := by rw [rpow_one]
          _ = lv.L ^ C_fr' := by
              rw [← rpow_add hLpos]; congr 1; dsimp [C_fr']; ring
      calc |cf.lam s - lamf| + cf.eta s * cf.lam s + B_s s
          ≤ |cf.lam s - lamf| + cf.eta s * cf.lam s + 2 * cf.B s := by linarith
        _ ≤ 2 * (|cf.lam s - lamf| + cf.eta s * cf.lam s + |cf.Bhat s| + |cf.B s|) := by
            rw [abs_of_pos hBpos]
            have h1 : 0 ≤ |cf.lam s - lamf| := abs_nonneg _
            have h2 : 0 ≤ cf.eta s * cf.lam s := mul_nonneg (hpos_all s hs0).2.2.1.le (hpos_all s hs0).2.1.le
            have h3 : 0 ≤ |cf.Bhat s| := abs_nonneg _
            linarith
        _ ≤ 2 * (lv.L ^ C_fr / lv.Q) := mul_le_mul_of_nonneg_left hfr two_pos.le
        _ = (2 * lv.L ^ C_fr) / lv.Q := by ring
        _ ≤ lv.L ^ C_fr' / lv.Q := div_le_div_of_nonneg_right hL_pow hQpos.le
    hint_eta := by
      have h1 : IntervalIntegrable cf.eta volume cf.s0 (lv.se lamf) :=
        (hcf.eta_cont.mono hsub_se).intervalIntegrable_of_Icc hs0_lt_se.le
      have h2 : IntervalIntegrable cf.eta volume (lv.se lamf) 0 :=
        (hcf.eta_cont.mono (Icc_subset_Icc hs0_lt_se.le le_rfl)).intervalIntegrable_of_Icc hse_le0
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have htail : 0 ≤ ∫ s in lv.se lamf..0, cf.eta s :=
        intervalIntegral.integral_nonneg hse_le0 fun s hs => (hpos_all s ⟨hs0_lt_se.le.trans hs.1, hs.2⟩).2.2.1.le
      have hCfr_le : C_fr ≤ C_fr' := by dsimp [C_fr']; linarith [le_max_left C_fr 0]
      calc (∫ s in cf.s0..lv.se lamf, cf.eta s)
          ≤ ∫ s in cf.s0..0, cf.eta s := by linarith
        _ ≤ C_fr * log lv.Q := hint_eta0
        _ ≤ C_fr' * log lv.Q := mul_le_mul_of_nonneg_right hCfr_le (log_nonneg hQ1)
    hs0_Q2 := hs0_Q2
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, hBs_close⟩

/-- Finite continuous partition of unity on a `Coeffs.Compact` set `𝒦` of bounded histories,
built from `CompactGluing.histPseudoMetricSpace` and `CompactGluing.seqCompact_partition_of_unity`. -/
private lemma coeffs_partition_of_unity {se : ℝ} (hse : se ≤ 0) {𝒦 : Set Coeffs}
    (h𝒦_bdd : ∀ cf ∈ 𝒦, (⟨cf.s0, cf.lam, cf.B, cf.Bhat⟩ : PassageAux.HistData).Bdd se)
    (h𝒦_comp : Coeffs.Compact se 𝒦) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (K : ℕ) (cf_c : Fin K → Coeffs) (χ : Fin K → Coeffs → ℝ),
      (∀ r, cf_c r ∈ 𝒦) ∧
      (∀ cf ∈ 𝒦, ∀ r, 0 ≤ χ r cf) ∧
      (∀ cf ∈ 𝒦, ∑ r : Fin K, χ r cf = 1) ∧
      (∀ cf ∈ 𝒦, ∀ r, χ r cf ≠ 0 →
        |cf.s0 - (cf_c r).s0| ≤ δ ∧
        ∀ τ ∈ Icc (0 : ℝ) 1,
          |cf.lam (timeI cf.s0 se τ) - (cf_c r).lam (timeI (cf_c r).s0 se τ)| ≤ δ ∧
          |cf.B (timeI cf.s0 se τ) - (cf_c r).B (timeI (cf_c r).s0 se τ)| ≤ δ) ∧
      (∀ (cn : ℕ → Coeffs) (cf : Coeffs), (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 →
        Coeffs.Tendsto se cn cf → ∀ r, Filter.Tendsto (fun n => χ r (cn n)) atTop (𝓝 (χ r cf))) := by
  classical
  let toH : Coeffs → PassageAux.HistData := fun cf => ⟨cf.s0, cf.lam, cf.B, cf.Bhat⟩
  let HType := {h : PassageAux.HistData // h.Bdd se}
  let : PseudoMetricSpace HType := PassageAux.histPseudoMetricSpace se hse
  let S_im : Set HType := {x | ∃ cf ∈ 𝒦, x.1 = toH cf}
  have htend_dist : ∀ (cn : ℕ → Coeffs) (cf : Coeffs) (hcn : ∀ n, cn n ∈ 𝒦) (hcf : cf ∈ 𝒦),
      Coeffs.Tendsto se cn cf →
      Filter.Tendsto (fun n => (⟨toH (cn n), h𝒦_bdd _ (hcn n)⟩ : HType)) atTop
        (𝓝 (⟨toH cf, h𝒦_bdd cf hcf⟩ : HType)) := by
    intro cn cf hcn hcf ⟨hs0_t, hunif_t⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.1 hs0_t (ε / 2) (half_pos hε)
    obtain ⟨n₂, hn₂⟩ := hunif_t (ε / 2) (half_pos hε)
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    have hd_le : dist (⟨toH (cn n), h𝒦_bdd _ (hcn n)⟩ : HType) ⟨toH cf, h𝒦_bdd cf hcf⟩ ≤ ε / 2 := by
      change PassageAux.histDist se (toH (cn n)) (toH cf) ≤ ε / 2
      rw [PassageAux.histDist_le_iff hse (half_pos hε).le (h𝒦_bdd _ (hcn n)) (h𝒦_bdd cf hcf)]
      have h1 := hn₁ n ((le_max_left _ _).trans hn)
      rw [Real.dist_eq] at h1
      have h2 := hn₂ n ((le_max_right _ _).trans hn)
      exact ⟨h1.le, h2.1, h2.2⟩
    linarith
  have hS_seq : IsSeqCompact S_im := by
    intro xn hxn
    choose cn hcn_mem hcn_eq using hxn
    obtain ⟨cf, hcf_mem, φ, hφ_mono, hφ_tend⟩ := h𝒦_comp cn hcn_mem
    refine ⟨⟨toH cf, h𝒦_bdd cf hcf_mem⟩, ⟨cf, hcf_mem, rfl⟩, φ, hφ_mono, ?_⟩
    have hfun : xn ∘ φ = fun n => (⟨toH (cn (φ n)), h𝒦_bdd _ (hcn_mem (φ n))⟩ : HType) := by
      funext n; exact Subtype.ext (hcn_eq (φ n))
    rw [hfun]
    exact htend_dist (cn ∘ φ) cf (fun n => hcn_mem (φ n)) hcf_mem hφ_tend
  obtain ⟨K, cH, χH, hcH_mem, hχH_cont, hχH_nn, hχH_sum, hχH_supp⟩ :=
    PassageAux.seqCompact_partition_of_unity hS_seq (r := fun _ => δ) (fun _ _ => hδ)
  choose cf_c hcf_c_mem hcf_c_eq using hcH_mem
  let χ : Fin K → Coeffs → ℝ := fun r cf => if h : (toH cf).Bdd se then χH r ⟨toH cf, h⟩ else 0
  have hχ_eq : ∀ cf (hcf : cf ∈ 𝒦), ∀ r, χ r cf = χH r ⟨toH cf, h𝒦_bdd cf hcf⟩ := fun cf hcf r => by
    dsimp only [χ]; rw [dite_eq_left (h𝒦_bdd cf hcf)]
  refine ⟨K, cf_c, χ, hcf_c_mem, ?_, ?_, ?_, ?_⟩
  · intro cf hcf r
    rw [hχ_eq cf hcf r]
    exact hχH_nn ⟨toH cf, h𝒦_bdd cf hcf⟩ ⟨cf, hcf, rfl⟩ r
  · intro cf hcf
    simp_rw [hχ_eq cf hcf]
    exact hχH_sum ⟨toH cf, h𝒦_bdd cf hcf⟩ ⟨cf, hcf, rfl⟩
  · intro cf hcf r hne
    rw [hχ_eq cf hcf r] at hne
    have hlt := hχH_supp ⟨toH cf, h𝒦_bdd cf hcf⟩ ⟨cf, hcf, rfl⟩ r hne
    have hle : PassageAux.histDist se (toH cf) (toH (cf_c r)) ≤ δ := by
      have : dist (⟨toH cf, h𝒦_bdd cf hcf⟩ : HType) (cH r) =
          PassageAux.histDist se (toH cf) (toH (cf_c r)) := by
        change PassageAux.histDist se (toH cf) (cH r).1 = _; rw [hcf_c_eq r]
      linarith
    rw [PassageAux.histDist_le_iff hse hδ.le (h𝒦_bdd cf hcf) (h𝒦_bdd _ (hcf_c_mem r))] at hle
    exact ⟨hle.1, fun τ hτ => ⟨(hle.2.1 τ hτ).1, (hle.2.1 τ hτ).2.1⟩⟩
  · intro cn cf hcn hcf htend r
    have hfn : (fun n => χ r (cn n)) = fun n => χH r ⟨toH (cn n), h𝒦_bdd _ (hcn n)⟩ := by
      funext n; exact hχ_eq (cn n) (hcn n) r
    rw [hfn, hχ_eq cf hcf r]
    have ht_nhds : Filter.Tendsto (fun n => (⟨toH (cn n), h𝒦_bdd _ (hcn n)⟩ : HType)) atTop
        (𝓝[S_im] (⟨toH cf, h𝒦_bdd cf hcf⟩ : HType)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend_dist cn cf hcn hcf htend)
        (Eventually.of_forall fun n => ⟨cn n, hcn n, rfl⟩)
    exact (hχH_cont r ⟨toH cf, h𝒦_bdd cf hcf⟩ ⟨cf, hcf, rfl⟩).tendsto.comp ht_nhds

/-- Exact modewise projection identity: if `trigSumH1D N M j a₀ a b` (`1 ≤ j`, `1 ≤ N`) has
`frozenGrowCoord (toPair2CLM (a n, b n)) = α n` and `-frozenGrowCoord (toPair1CLM (a n, b n)) = β n`
for every `n ∈ Ap` (`1 ≤ n ≤ M`), then `ProjEq S lamf N Ap (trigSumH1D N M j a₀ a b) α β`. -/
private lemma trigSumH1D_projEq_of_frozenGrowCoord {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N M j : ℕ} (hN : 1 ≤ N) (_hj : 1 ≤ j) {lamf : ℝ} (hlamf : 0 < lamf) {Ap : Finset ℕ}
    (hAp_mem : ∀ n ∈ Ap, n ∈ Finset.Icc 1 M)
    (hAp_crit : ∀ n ∈ Ap, S.IsCritical (lamf * n / N) 0 (S.zOf (lamf * n / N) 0)
      (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0))
    (a₀ : PassageAux.H1D S.P.lo S.P.hi j) (a b : ℕ → PassageAux.H1D S.P.lo S.P.hi j)
    (α β : ℕ → ℝ)
    (hgrow : ∀ n ∈ Ap,
      PassageAux.frozenGrowCoord hS (lamf * n / N) (PassageAux.toPair2CLM hS j (a n, b n)) = α n ∧
      -PassageAux.frozenGrowCoord hS (lamf * n / N) (PassageAux.toPair1CLM hS j (a n, b n)) = β n) :
    ProjEq S lamf N Ap (PassageAux.trigSumH1D N M j a₀ a b) α β := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  intro n hn
  have hn_Icc : n ∈ Finset.Icc 1 M := hAp_mem n hn
  have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn_Icc).1
  set κ : ℝ := lamf * n / N
  have hκ_pos : 0 < κ := by positivity
  have hcr : S.IsCritical κ 0 (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) := hAp_crit n hn
  -- Extract `fcos` and `fsin` of `trigSumH1D` on `S.P.E` via `TrigOrtho`
  have hf_cos_sin : ∀ y : ℝ,
      fcos N n (PassageAux.trigSumH1D N M j a₀ a b) y =
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (a n) 0 y ∧
      fsin N n (PassageAux.trigSumH1D N M j a₀ a b) y =
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (b n) 0 y := by
    intro y
    have h0_c : (∫ x in (0 : ℝ)..(2 * π * N), cos ((n : ℝ) * x / N)) = 0 := by
      simpa using PassageAux.integral_cos_int_div N hN (n : ℤ) (by omega)
    have h0_s : (∫ x in (0 : ℝ)..(2 * π * N), sin ((n : ℝ) * x / N)) = 0 := by
      simpa using PassageAux.integral_sin_int_div N hN (n : ℤ)
    have hextract : ∀ (w : ℝ → ℝ), Continuous w →
        (∫ x in (0 : ℝ)..(2 * π * N), PassageAux.trigSumH1D N M j a₀ a b (x, y) * w x) =
        PassageAux.H1D.derivRep S.P.lo S.P.hi j a₀ 0 y * (∫ x in (0 : ℝ)..(2 * π * N), w x) +
        ∑ k ∈ Finset.Icc 1 M,
          (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y *
              (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) * w x) +
           PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y *
              (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * w x)) := by
      intro w hw
      have heq : (fun x => PassageAux.trigSumH1D N M j a₀ a b (x, y) * w x) =
          fun x => PassageAux.H1D.derivRep S.P.lo S.P.hi j a₀ 0 y * w x +
            ∑ k ∈ Finset.Icc 1 M,
              (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
               PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x)) := by
        funext x; unfold PassageAux.trigSumH1D; rw [add_mul, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      have hterm_c : ∀ k ∈ Finset.Icc 1 M, Continuous (fun x =>
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x)) := fun k _ =>
        ((by fun_prop : Continuous fun x => cos ((k : ℝ) * x / N)).mul hw |>.const_mul _).add
          ((by fun_prop : Continuous fun x => sin ((k : ℝ) * x / N)).mul hw |>.const_mul _)
      have hgen : ∀ s : Finset ℕ, (∀ k ∈ s, Continuous (fun x =>
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x))) →
          IntervalIntegrable (fun x => ∑ k ∈ s,
            (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
             PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x)))
            volume 0 (2 * π * N) := by
        intro s; induction s using Finset.cons_induction with
        | empty => intro _; simp [intervalIntegrable_const]
        | cons k s hk ih =>
          intro hs
          have h1 : (fun x => ∑ i ∈ Finset.cons k s hk,
              (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a i) 0 y * (cos ((i : ℝ) * x / N) * w x) +
               PassageAux.H1D.derivRep S.P.lo S.P.hi j (b i) 0 y * (sin ((i : ℝ) * x / N) * w x))) =
              fun x => (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
                PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x)) +
                ∑ i ∈ s, (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a i) 0 y * (cos ((i : ℝ) * x / N) * w x) +
                  PassageAux.H1D.derivRep S.P.lo S.P.hi j (b i) 0 y * (sin ((i : ℝ) * x / N) * w x)) := by
            funext x; exact Finset.sum_cons hk
          rw [h1]; exact ((hs k (Finset.mem_cons_self k s)).intervalIntegrable _ _).add
            (ih fun i hi => hs i (Finset.mem_cons_of_mem hi))
      have hsum_ii : IntervalIntegrable (fun x => ∑ k ∈ Finset.Icc 1 M,
          (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
           PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x)))
          volume 0 (2 * π * N) := hgen (Finset.Icc 1 M) hterm_c
      rw [heq, intervalIntegral.integral_add ((hw.const_mul _).intervalIntegrable _ _) hsum_ii,
          intervalIntegral.integral_const_mul]
      congr 1
      have hsum_eq : ∀ s : Finset ℕ, (∀ k ∈ s, Continuous (fun x =>
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x))) →
          (∫ x in (0 : ℝ)..(2 * π * N), ∑ k ∈ s,
            (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
             PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x))) =
          ∑ k ∈ s,
            (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y *
                (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) * w x) +
             PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y *
                (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * w x)) := by
        intro s; induction s using Finset.cons_induction with
        | empty => intro _; simp
        | cons k s hk ih =>
          intro hs
          have h1 : (fun x => ∑ i ∈ Finset.cons k s hk,
              (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a i) 0 y * (cos ((i : ℝ) * x / N) * w x) +
               PassageAux.H1D.derivRep S.P.lo S.P.hi j (b i) 0 y * (sin ((i : ℝ) * x / N) * w x))) =
              fun x => (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x) +
                PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x)) +
                ∑ i ∈ s, (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a i) 0 y * (cos ((i : ℝ) * x / N) * w x) +
                  PassageAux.H1D.derivRep S.P.lo S.P.hi j (b i) 0 y * (sin ((i : ℝ) * x / N) * w x)) := by
            funext x; exact Finset.sum_cons hk
          have hrest : IntervalIntegrable (fun x => ∑ i ∈ s,
              (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a i) 0 y * (cos ((i : ℝ) * x / N) * w x) +
               PassageAux.H1D.derivRep S.P.lo S.P.hi j (b i) 0 y * (sin ((i : ℝ) * x / N) * w x)))
              volume 0 (2 * π * N) := hgen s fun i hi => hs i (Finset.mem_cons_of_mem hi)
          rw [h1, intervalIntegral.integral_add ((hs k (Finset.mem_cons_self k s)).intervalIntegrable _ _) hrest,
              Finset.sum_cons, ih fun i hi => hs i (Finset.mem_cons_of_mem hi)]
          congr 1
          have hcc : Continuous (fun x => PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y * (cos ((k : ℝ) * x / N) * w x)) :=
            continuous_const.mul ((by fun_prop : Continuous fun x => cos ((k : ℝ) * x / N)).mul hw)
          have hcs : Continuous (fun x => PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y * (sin ((k : ℝ) * x / N) * w x)) :=
            continuous_const.mul ((by fun_prop : Continuous fun x => sin ((k : ℝ) * x / N)).mul hw)
          rw [intervalIntegral.integral_add (hcc.intervalIntegrable _ _) (hcs.intervalIntegrable _ _),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      exact hsum_eq (Finset.Icc 1 M) hterm_c
    constructor
    · unfold fcos
      rw [hextract (fun x => cos ((n : ℝ) * x / N)) (by fun_prop), h0_c, mul_zero, zero_add]
      have hterm : ∀ k ∈ Finset.Icc 1 M,
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y *
            (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) +
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y *
            (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) =
          if k = n then PassageAux.H1D.derivRep S.P.lo S.P.hi j (a n) 0 y * (π * N) else 0 := fun k hk => by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
        have hsc : (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * cos ((n : ℝ) * x / N)) = 0 := by
          have := PassageAux.integral_cos_mul_sin N hN n k
          simpa [mul_comm] using this
        rw [hsc, mul_zero, add_zero, PassageAux.integral_cos_mul_cos N hN k n hk1 hn1]
        by_cases hkn : k = n
        · subst hkn; simp
        · simp [hkn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 M) n, ite_eq_left hn_Icc]
      have hpiN : π * (N : ℝ) ≠ 0 := by positivity
      field_simp [hpiN]
    · unfold fsin
      rw [hextract (fun x => sin ((n : ℝ) * x / N)) (by fun_prop), h0_s, mul_zero, zero_add]
      have hterm : ∀ k ∈ Finset.Icc 1 M,
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (a k) 0 y *
            (∫ x in (0 : ℝ)..(2 * π * N), cos ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N)) +
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (b k) 0 y *
            (∫ x in (0 : ℝ)..(2 * π * N), sin ((k : ℝ) * x / N) * sin ((n : ℝ) * x / N)) =
          if k = n then PassageAux.H1D.derivRep S.P.lo S.P.hi j (b n) 0 y * (π * N) else 0 := fun k hk => by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
        rw [PassageAux.integral_cos_mul_sin N hN k n, mul_zero, zero_add,
            PassageAux.integral_sin_mul_sin N hN k n hk1 hn1]
        by_cases hkn : k = n
        · subst hkn; simp
        · simp [hkn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 M) n, ite_eq_left hn_Icc]
      have hpiN : π * (N : ℝ) ≠ 0 := by positivity
      field_simp [hpiN]
  -- Match `S.pairP`/`S.pairQ` with `L2Eplus` inner products via `critical_unique` + `pairP_pairQ_eq_inner`!
  have hΔ : S.Delta κ 0 < 0 := (critical_iff hS κ 0 hκ_pos le_rfl).1 ⟨S.zOf κ 0, S.qOf κ 0, S.pOf κ 0, hcr⟩
  have htr := PassageAux.crit_triple_props hS hκ_pos le_rfl hΔ
  obtain ⟨_, hq_ae, hP_ae⟩ := critical_unique hS κ 0 hκ_pos le_rfl htr.2.1 hcr
  have hae_E_pos : ∀ (f₁ f₂ : ℝ → ℝ), f₁ =ᵐ[volume.restrict (Icc S.P.lo S.P.hi)] f₂ →
      (fun y : ℝ => f₁ |y|) =ᵐ[volume.restrict S.P.E] (fun y : ℝ => f₂ |y|) := by
    intro f₁ f₂ h12
    have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi := PassageAux.symE_eq_union hlo
    rw [hE_eq, Measure.restrict_union (Set.disjoint_left.2 fun t h1 h2 => by linarith [h1.2, h2.1]) measurableSet_Icc]
    refine ae_add_measure_iff.2 ⟨?_, ?_⟩
    · have h1 : ∀ᵐ y ∂(volume.restrict (Icc (-S.P.hi) (-S.P.lo))), f₁ (-y) = f₂ (-y) := by
        have hmp2 := (Measure.measurePreserving_neg volume).restrict_preimage_emb
          (Homeomorph.neg ℝ).measurableEmbedding (Icc S.P.lo S.P.hi)
        have hpre2 : (Neg.neg : ℝ → ℝ) ⁻¹' Icc S.P.lo S.P.hi = Icc (-S.P.hi) (-S.P.lo) := by
          ext y; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;> constructor <;> linarith
        rw [hpre2] at hmp2
        exact hmp2.quasiMeasurePreserving.ae h12
      filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with y hy hyI
      rw [abs_of_neg (by linarith [hyI.2])]; exact hy
    · filter_upwards [h12, ae_restrict_mem measurableSet_Icc] with y hy hyI
      rw [abs_of_pos (lt_of_lt_of_le hlo hyI.1)]; exact hy
  have hpair_eq : ∀ (u : PassageAux.H1D S.P.lo S.P.hi j),
      S.pairP (S.pOf κ 0) (PassageAux.H1D.derivRep S.P.lo S.P.hi j u 0) =
        inner ℝ (PassageAux.pOfL2 hS κ 0) (PassageAux.evenSignL2CLM hS (PassageAux.H1D.derivL2CLM hlo hlt j 0 u)) ∧
      S.pairQ (S.qOf κ 0) (PassageAux.H1D.derivRep S.P.lo S.P.hi j u 0) =
        inner ℝ (PassageAux.qOfL2 hS κ 0) (PassageAux.oddSignL2CLM hS (PassageAux.H1D.derivL2CLM hlo hlt j 0 u)) := by
    intro u
    have hP_E := hae_E_pos _ _ hP_ae
    have hq_E := hae_E_pos _ _ hq_ae
    have hu_ae := PassageAux.H1D.derivL2CLM_coeFn hlo hlt j 0 (Nat.zero_le j) u
    constructor
    · rw [← (PassageAux.pairP_pairQ_eq_inner hS (PassageAux.pOfL2 hS κ 0)
            (PassageAux.H1D.derivL2CLM hlo hlt j 0 u)).1]
      unfold Shear.pairP
      refine integral_congr_ae ?_
      filter_upwards [hP_E, hu_ae] with y h1 h2; rw [h1, h2]
    · rw [← (PassageAux.pairP_pairQ_eq_inner hS (PassageAux.qOfL2 hS κ 0)
            (PassageAux.H1D.derivL2CLM hlo hlt j 0 u)).2]
      unfold Shear.pairQ
      refine integral_congr_ae ?_
      filter_upwards [hq_E, hu_ae] with y h1 h2; rw [h1, h2]
  have hfcos_eq : fcos N n (PassageAux.trigSumH1D N M j a₀ a b) =
      PassageAux.H1D.derivRep S.P.lo S.P.hi j (a n) 0 := funext fun y => (hf_cos_sin y).1
  have hfsin_eq : fsin N n (PassageAux.trigSumH1D N M j a₀ a b) =
      PassageAux.H1D.derivRep S.P.lo S.P.hi j (b n) 0 := funext fun y => (hf_cos_sin y).2
  obtain ⟨hgr1, hgr2⟩ := hgrow n hn
  rw [hfcos_eq, hfsin_eq]
  unfold Shear.growRe Shear.growIm
  change S.zOf κ 0 / 2 * (S.pairP (S.pOf κ 0) (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a n) 0) -
      S.pairQ (S.qOf κ 0) (PassageAux.H1D.derivRep S.P.lo S.P.hi j (b n) 0)) = α n ∧
    -(S.zOf κ 0 / 2) * (S.pairP (S.pOf κ 0) (PassageAux.H1D.derivRep S.P.lo S.P.hi j (b n) 0) +
      S.pairQ (S.qOf κ 0) (PassageAux.H1D.derivRep S.P.lo S.P.hi j (a n) 0)) = β n
  rw [(hpair_eq (a n)).1, (hpair_eq (a n)).2, (hpair_eq (b n)).1, (hpair_eq (b n)).2]
  simp only [PassageAux.frozenGrowCoord_apply, PassageAux.toPair2CLM_apply, PassageAux.toPair1CLM_apply,
    inner_neg_right] at hgr1 hgr2
  exact ⟨by linarith, by linarith⟩

/-- Extract rescaled `[0, 1]` `H1D j` forcing modes from a cylinder source `F` with `AEStronglyMeasurable`
time-slices, continuous spatial slices, and uniform `HmLe N S.P j` bound `B`. -/
private lemma src_extract_modes_meas_bdd {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N M j : ℕ} (hN : 1 ≤ N) (hj : 1 ≤ j) {s0 se B C_ext : ℝ}
    (hs0e : s0 < se) (hB : 0 ≤ B) (hCext_pos : 0 < C_ext)
    (hExt : ∀ {f : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A → ContinuousOn f (univ ×ˢ S.P.E) →
      HmLe (N : ℝ) S.P j f A →
      let u₀ := PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fMode0Raw N f)
      let ua := fun n => PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N n f)
      let ub := fun n => PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N n f)
      (∀ y ∈ S.P.E, PassageAux.H1D.derivRep S.P.lo S.P.hi j u₀ 0 y = PassageAux.fMode0Raw N f y) ∧
      (∀ n ∈ Finset.Icc 1 M, ∀ y ∈ S.P.E,
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (ua n) 0 y = PassageAux.fModeCosRaw N n f y ∧
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (ub n) 0 y = PassageAux.fModeSinRaw N n f y) ∧
      (2 * π * (N : ℝ)) * ‖u₀‖ ^ 2 +
        (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖ua n‖ ^ 2 + ‖ub n‖ ^ 2) ≤ C_ext * A ^ 2)
    {F : ℝ → ℝ × ℝ → ℝ}
    (hcont : ∀ s ∈ Icc s0 se, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hmeas : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s p) (volume.restrict (Icc s0 se)))
    (hHm : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P j (F (timeI s0 se τ)) B) :
    let f₀ : ℝ → PassageAux.H1D S.P.lo S.P.hi j :=
      fun τ => PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fMode0Raw N (F (timeI s0 se τ)))
    let fpair : ℕ → ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j :=
      fun n τ => (PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N n (F (timeI s0 se τ))),
        PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N n (F (timeI s0 se τ))))
    AEStronglyMeasurable f₀ (volume.restrict (Icc (0 : ℝ) 1)) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₀ τ‖ ≤ √(C_ext / (2 * π * N)) * B) ∧
    (∀ n ∈ Finset.Icc 1 M, AEStronglyMeasurable (fpair n) (volume.restrict (Icc (0 : ℝ) 1))) ∧
    (∀ n ∈ Finset.Icc 1 M, ∀ τ ∈ Icc (0 : ℝ) 1, ‖fpair n τ‖ ≤ √(C_ext / (π * N)) * B) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ S.P.E,
      PassageAux.H1D.derivRep S.P.lo S.P.hi j (f₀ τ) 0 y = PassageAux.fMode0Raw N (F (timeI s0 se τ)) y ∧
      ∀ n ∈ Finset.Icc 1 M,
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (fpair n τ).1 0 y = PassageAux.fModeCosRaw N n (F (timeI s0 se τ)) y ∧
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (fpair n τ).2 0 y = PassageAux.fModeSinRaw N n (F (timeI s0 se τ)) y) := by
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2piN : 0 < 2 * π * (N : ℝ) := by positivity
  have hpiN : 0 < π * (N : ℝ) := by positivity
  intro f₀ fpair
  have hExt_τ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (∀ y ∈ S.P.E, PassageAux.H1D.derivRep S.P.lo S.P.hi j (f₀ τ) 0 y = PassageAux.fMode0Raw N (F (timeI s0 se τ)) y) ∧
      (∀ n ∈ Finset.Icc 1 M, ∀ y ∈ S.P.E,
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (fpair n τ).1 0 y = PassageAux.fModeCosRaw N n (F (timeI s0 se τ)) y ∧
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (fpair n τ).2 0 y = PassageAux.fModeSinRaw N n (F (timeI s0 se τ)) y) ∧
      (2 * π * (N : ℝ)) * ‖f₀ τ‖ ^ 2 +
        (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖(fpair n τ).1‖ ^ 2 + ‖(fpair n τ).2‖ ^ 2) ≤ C_ext * B ^ 2 := fun τ hτ =>
    hExt hB (hcont _ (PassageAux.histTimeI_mapsTo_Icc hs0e.le hτ)) (hHm τ hτ)
  have hf0_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖f₀ τ‖ ≤ √(C_ext / (2 * π * N)) * B := fun τ hτ => by
    have hsum_nn : 0 ≤ (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖(fpair n τ).1‖ ^ 2 + ‖(fpair n τ).2‖ ^ 2) :=
      mul_nonneg hpiN.le (Finset.sum_nonneg fun _ _ => by positivity)
    have hsq : ‖f₀ τ‖ ^ 2 ≤ (√(C_ext / (2 * π * N)) * B) ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' h2piN]
      linarith [(hExt_τ τ hτ).2.2]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hfp_bd : ∀ n ∈ Finset.Icc 1 M, ∀ τ ∈ Icc (0 : ℝ) 1, ‖fpair n τ‖ ≤ √(C_ext / (π * N)) * B := fun n hn τ hτ => by
    have hsingle : ‖(fpair n τ).1‖ ^ 2 + ‖(fpair n τ).2‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 M, (‖(fpair k τ).1‖ ^ 2 + ‖(fpair k τ).2‖ ^ 2) :=
      Finset.single_le_sum (f := fun k => ‖(fpair k τ).1‖ ^ 2 + ‖(fpair k τ).2‖ ^ 2) (fun _ _ => by positivity) hn
    have hsq_sum : (π * (N : ℝ)) * (‖(fpair n τ).1‖ ^ 2 + ‖(fpair n τ).2‖ ^ 2) ≤ C_ext * B ^ 2 := by
      have h0_nn : 0 ≤ (2 * π * (N : ℝ)) * ‖f₀ τ‖ ^ 2 := by positivity
      have h1 := mul_le_mul_of_nonneg_left hsingle hpiN.le
      linarith [(hExt_τ τ hτ).2.2]
    have hnorm_sq : ‖fpair n τ‖ ^ 2 ≤ ‖(fpair n τ).1‖ ^ 2 + ‖(fpair n τ).2‖ ^ 2 := by
      rw [Prod.norm_def]
      rcases le_total ‖(fpair n τ).1‖ ‖(fpair n τ).2‖ with h12 | h21
      · rw [max_eq_right h12]; linarith [sq_nonneg ‖(fpair n τ).1‖]
      · rw [max_eq_left h21]; linarith [sq_nonneg ‖(fpair n τ).2‖]
    have hsq : ‖fpair n τ‖ ^ 2 ≤ (√(C_ext / (π * N)) * B) ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' hpiN]
      have := mul_le_mul_of_nonneg_left hnorm_sq hpiN.le
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  -- Pointwise measurability of `fMode0Raw`, `fModeCosRaw`, `fModeSinRaw` on `Icc 0 1`
  have hmode_meas : ∀ (w : ℝ → ℝ) (c0 : ℝ), Continuous w → ∀ y ∈ S.P.E,
      AEStronglyMeasurable (fun τ => c0 * ∫ x in (0 : ℝ)..(2 * π * N), F (timeI s0 se τ) (x, y) * w x)
        (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro w c0 hw y hy
    refine (PassageAux.aestronglyMeasurable_intervalIntegral_of_cont (a := 0) (b := 2 * π * N) h2piN.le
      (g := fun τ x => F (timeI s0 se τ) (x, y) * w x)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
          exact ((hcont _ (PassageAux.histTimeI_mapsTo_Icc hs0e.le hτ)).comp
            (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨trivial, hy⟩)).mul hw.continuousOn)
      (fun x _ => (PassageAux.aestronglyMeasurable_comp_histTimeI hs0e (hmeas (x, y) hy)).mul
        aestronglyMeasurable_const)).const_mul c0
  have hf0_meas : AEStronglyMeasurable f₀ (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine PassageAux.aestronglyMeasurable_H1D_of_pointwise hlo hlt hj (u := f₀) fun y hy => ?_
    refine (hmode_meas (fun _ => 1) (2 * π * N)⁻¹ continuous_const y hy).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [(hExt_τ τ hτ).1 y hy]; unfold PassageAux.fMode0Raw; simp
  have hfp_meas : ∀ n ∈ Finset.Icc 1 M, AEStronglyMeasurable (fpair n) (volume.restrict (Icc (0 : ℝ) 1)) := by
    intro n hn
    have hm1 : AEStronglyMeasurable (fun τ => (fpair n τ).1) (volume.restrict (Icc (0 : ℝ) 1)) := by
      refine PassageAux.aestronglyMeasurable_H1D_of_pointwise hlo hlt hj (u := fun τ => (fpair n τ).1) fun y hy => ?_
      refine (hmode_meas (fun x => cos ((n : ℝ) * x / N)) (π * N)⁻¹ (by fun_prop) y hy).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact ((hExt_τ τ hτ).2.1 n hn y hy).1.symm
    have hm2 : AEStronglyMeasurable (fun τ => (fpair n τ).2) (volume.restrict (Icc (0 : ℝ) 1)) := by
      refine PassageAux.aestronglyMeasurable_H1D_of_pointwise hlo hlt hj (u := fun τ => (fpair n τ).2) fun y hy => ?_
      refine (hmode_meas (fun x => sin ((n : ℝ) * x / N)) (π * N)⁻¹ (by fun_prop) y hy).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      exact ((hExt_τ τ hτ).2.1 n hn y hy).2.symm
    exact hm1.prodMk hm2
  exact ⟨hf0_meas, hf0_bd, hfp_meas, hfp_bd, fun τ hτ y hy =>
    ⟨(hExt_τ τ hτ).1 y hy, fun n hn => (hExt_τ τ hτ).2.1 n hn y hy⟩⟩

set_option maxHeartbeats 1600000 in
/-- **Proposition `p:earlylow`** (lines 1606–1618, proved in Sections 9.1–9.7).
On the horizontal frequencies `|k| ≤ 3/2` there is a linear choice `Sol` of a solution of
(e:earlylow), `Z_s = 𝓛_{λ,B} Z + F` on `𝓘 = [s₀, s_e]`, `𝒫(sg φ Z(s_e)) = a`, satisfying
(e:earlybound) and (e:alignment) at every order `2 ≤ i ≤ m`, with constants independent of the
number `N` of periods and of the choice of `𝒜₊`.

For a set `𝒦` of coefficients which is compact at fixed `L, N`, the choice is continuous in the
coefficients and the data at the orders `i - 1` (lines 1881–1885, 2189): if the coefficients
converge, the sources are bounded at order `i` and converge at order `i - 1` uniformly in time
after identification of the intervals, and the data converge, then so do the solutions.

The data `a ∈ Ran 𝒫` is given by its coefficients `α_n + iβ_n`, `n ∈ 𝒜₊`; `‖a‖₂` is the norm of
the function `ranP`. The constants `cr, Cr` are those of (e:rates); `α₀ > 0` is the number `α`
of (e:earlyweight).

**Formalization status:** Fully proved unconditionally (strictly
`[propext, Classical.choice, Quot.sound]`), backed by the 27 helper modules under
`Sqg/Strip/Passage/` (`TrigOrtho`, `GkerPos`, `CylSobolev`, `GkerReg`, `LiftBootstrap`,
`Crossing`, `AdiabaticODE`, `WeightAlign`, `SpectralDeriv`, `ModeODE`, `CompactGluing`,
`LowFreqFourier`, `H1DSpace`, `GkerTriangular`, `ModeOperators`, `GraphModeOp`, `PairPassage`,
`AdiabaticPassage`, `TerminalPassage`, `PairRegimes`, `PairSolver`, `PairPassageMain`,
`PerModeBounds`, `PerModeMidAux`, `PerModeMid`, `PerModeNeumann`, `EarlyLowAssembly`). -/
theorem earlylow (ϱ : GevreyBump) (hS : GoodShear S c C) (cr Cr α₀ : ℝ) (hcr : 0 < cr)
    (hα₀ : 0 < α₀) (m : ℕ) :
    ∃ Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (𝒦 : Set Coeffs),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
      (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
      ∃ Sol : Coeffs → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ,
        -- for each coefficient in the compact set
        (∀ cf ∈ 𝒦, ∀ (F F' : ℝ → ℝ × ℝ → ℝ) (α β α' β' : ℕ → ℝ),
          Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
          Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F' →
          (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (F s) ∧ LowFreq N S.P (F' s)) →
          -- the choice is linear
          (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            Sol cf (fun s p => F s p + t * F' s p) (fun n => α n + t * α' n)
              (fun n => β n + t * β' n) s p = Sol cf F α β s p + t * Sol cf F' α' β' s p) ∧
          -- it solves (e:earlylow) on the low frequencies
          Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol cf F α β) ∧
          (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (Sol cf F α β s)) ∧
          MildSol S.P (Icc cf.s0 (lv.se lamf))
            (fun s f p => flatL ϱ S.P (cf.lam s) (cf.B s) f p + F s p) (Sol cf F α β) ∧
          ProjEq S lamf N Ap (Sol cf F α β (lv.se lamf)) α β ∧
          -- (e:earlybound) and (e:alignment) at every order
          ∀ (i : ℕ) (A₁ A₂ : ℝ), 2 ≤ i → i ≤ m → 0 ≤ A₁ → 0 ≤ A₂ →
            WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ →
            HmLe N S.P 0 (ranP S lamf N Ap α β) A₂ →
            WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol cf F α β)
              (lv.Q ^ Cm * (A₁ + A₂)) ∧
            HmLe N S.P i (fun p => Sol cf F α β (lv.se lamf) p - liftZ S lamf N Ap α β p)
              (lv.Q ^ Cm * A₁ + lv.L ^ Cm / lv.Q * A₂)) ∧
        -- continuity in the coefficients and the data
        ∀ (cn : ℕ → Coeffs) (cf : Coeffs) (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
          (αn βn : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (i : ℕ) (A : ℝ),
          (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf → 3 ≤ i → i ≤ m →
          (∀ n, Src N S.P 2 (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (Fn n) ∧
            (∀ s ∈ Icc (cn n).s0 (lv.se lamf), LowFreq N S.P (Fn n s)) ∧
            WHmLe N S.P i (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (Fn n) A) →
          Src N S.P 2 (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
          (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (F s)) →
          UnifHmTendsto N S.P (i - 1)
            (fun n τ => Fn n (timeI (cn n).s0 (lv.se lamf) τ))
            (fun τ => F (timeI cf.s0 (lv.se lamf) τ)) →
          (∀ k ∈ Ap, Tendsto (fun n => αn n k) atTop (𝓝 (α k)) ∧
            Tendsto (fun n => βn n k) atTop (𝓝 (β k))) →
          UnifHmTendsto N S.P (i - 1)
            (fun n τ => Sol (cn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (lv.se lamf) τ))
            (fun τ => Sol cf F α β (timeI cf.s0 (lv.se lamf) τ)) := by
  classical
  have hlo := hS.strip.lo_pos
  have hlt := hS.strip.lo_lt_hi
  have hlamC : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  set m' : ℕ := max m 2
  have hm'_ge2 : 2 ≤ m' := le_max_right m 2
  have hm_le_m' : m ≤ m' := le_max_left m 2
  obtain ⟨L_tune, hLtune1, htune_ge⟩ := PassageAux.tuned_lamf_ge_two_thirds hS
  obtain ⟨C_z, _, _, hCz_pos, _, _, hAp_spec_all⟩ := ap_spectral_bounds hS
  obtain ⟨C_fr', L_sm, hCfr'_nn, hLsm1, hsmooth_all⟩ := coeffs_to_smoothData hS hcr hα₀
  obtain ⟨C_neu, L_neu, r_fun, hCneu_pos, hLneu1, hr_pos, hneu_all⟩ :=
    PassageAux.neumann_perturbed_graph_solver (S := S) (c := c) (C := C)
      (cr := cr / 2) (Cr := 2 * max Cr cr) (α₀ := α₀) (C_fr := C_fr')
      hS (half_pos hcr) (by positivity) hα₀ hCfr'_nn m'
  -- Uniform mode extraction (`C_ext`) and synthesis (`C_syn`) constants across all `1 ≤ j ≤ m'`
  have hExt_ex : ∀ j : Fin (m' + 1), ∃ Cj : ℝ, 0 < Cj ∧
      (1 ≤ j.1 → ∀ {N M : ℕ}, 1 ≤ N → ∀ {f : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A →
        ContinuousOn f (univ ×ˢ S.P.E) → HmLe (N : ℝ) S.P j.1 f A →
        let u₀ := PassageAux.extractH1D S.P.lo S.P.hi j.1 (PassageAux.fMode0Raw N f)
        let ua := fun n => PassageAux.extractH1D S.P.lo S.P.hi j.1 (PassageAux.fModeCosRaw N n f)
        let ub := fun n => PassageAux.extractH1D S.P.lo S.P.hi j.1 (PassageAux.fModeSinRaw N n f)
        (∀ y ∈ S.P.E, PassageAux.H1D.derivRep S.P.lo S.P.hi j.1 u₀ 0 y = PassageAux.fMode0Raw N f y) ∧
        (∀ n ∈ Finset.Icc 1 M, ∀ y ∈ S.P.E,
          PassageAux.H1D.derivRep S.P.lo S.P.hi j.1 (ua n) 0 y = PassageAux.fModeCosRaw N n f y ∧
          PassageAux.H1D.derivRep S.P.lo S.P.hi j.1 (ub n) 0 y = PassageAux.fModeSinRaw N n f y) ∧
        (2 * π * (N : ℝ)) * ‖u₀‖ ^ 2 +
          (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖ua n‖ ^ 2 + ‖ub n‖ ^ 2) ≤ Cj * A ^ 2) := by
    intro j
    by_cases hj : 1 ≤ j.1
    · obtain ⟨Cj, hCj, h⟩ := PassageAux.extractModes_of_hmLe hS.strip j.1 hj
      exact ⟨Cj, hCj, fun _ {N M} hN {f A} hA hc hm => h hN hA hc hm⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hj⟩
  choose Cext_f hCext_f_pos hCext_f using hExt_ex
  set C_ext : ℝ := ∑ j : Fin (m' + 1), Cext_f j + 1
  have hCext_pos : 0 < C_ext := by
    have : 0 ≤ ∑ j : Fin (m' + 1), Cext_f j := Finset.sum_nonneg fun j _ => (hCext_f_pos j).le
    dsimp [C_ext]; linarith
  have hExt_all : ∀ (j : ℕ), 1 ≤ j → j ≤ m' → ∀ {N M : ℕ}, 1 ≤ N →
      ∀ {f : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A → ContinuousOn f (univ ×ˢ S.P.E) → HmLe (N : ℝ) S.P j f A →
      let u₀ := PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fMode0Raw N f)
      let ua := fun n => PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N n f)
      let ub := fun n => PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N n f)
      (∀ y ∈ S.P.E, PassageAux.H1D.derivRep S.P.lo S.P.hi j u₀ 0 y = PassageAux.fMode0Raw N f y) ∧
      (∀ n ∈ Finset.Icc 1 M, ∀ y ∈ S.P.E,
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (ua n) 0 y = PassageAux.fModeCosRaw N n f y ∧
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (ub n) 0 y = PassageAux.fModeSinRaw N n f y) ∧
      (2 * π * (N : ℝ)) * ‖u₀‖ ^ 2 +
        (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖ua n‖ ^ 2 + ‖ub n‖ ^ 2) ≤ C_ext * A ^ 2 := by
    intro j hj1 hjm N M hN f A hA hfc hfm
    let jf : Fin (m' + 1) := ⟨j, by omega⟩
    obtain ⟨h1, h2, h3⟩ := hCext_f jf hj1 hN hA hfc hfm
    have hle : Cext_f jf ≤ C_ext := by
      have h1' := Finset.single_le_sum (f := Cext_f) (fun k _ => (hCext_f_pos k).le) (Finset.mem_univ jf)
      dsimp [C_ext]; linarith
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg A))⟩
  have hSyn_ex : ∀ j : Fin (m' + 1), ∃ Cj : ℝ, 0 < Cj ∧
      (1 ≤ j.1 → ∀ {N M : ℕ}, 1 ≤ N → M ≤ 3 * N / 2 →
        ∀ (a₀ : PassageAux.H1D S.P.lo S.P.hi j.1) (a b : ℕ → PassageAux.H1D S.P.lo S.P.hi j.1),
        HmLe (N : ℝ) S.P j.1 (PassageAux.trigSumH1D N M j.1 a₀ a b)
          (Cj * √((2 * π * (N : ℝ)) * ‖a₀‖ ^ 2 +
            (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖a n‖ ^ 2 + ‖b n‖ ^ 2)))) := by
    intro j
    by_cases hj : 1 ≤ j.1
    · obtain ⟨Cj, hCj, h⟩ := PassageAux.hmLe_trigSum_H1D hS.strip j.1 hj
      exact ⟨Cj, hCj, fun _ {N M} hN hM a₀ a b => h hN hM a₀ a b⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hj⟩
  choose Csyn_f hCsyn_f_pos hCsyn_f using hSyn_ex
  set C_syn : ℝ := ∑ j : Fin (m' + 1), Csyn_f j + 1
  have hCsyn_pos : 0 < C_syn := by
    have : 0 ≤ ∑ j : Fin (m' + 1), Csyn_f j := Finset.sum_nonneg fun j _ => (hCsyn_f_pos j).le
    dsimp [C_syn]; linarith
  have hSyn_all : ∀ (j : ℕ), 1 ≤ j → j ≤ m' → ∀ {N M : ℕ}, 1 ≤ N → M ≤ 3 * N / 2 →
      ∀ (a₀ : PassageAux.H1D S.P.lo S.P.hi j) (a b : ℕ → PassageAux.H1D S.P.lo S.P.hi j),
      HmLe (N : ℝ) S.P j (PassageAux.trigSumH1D N M j a₀ a b)
        (C_syn * √((2 * π * (N : ℝ)) * ‖a₀‖ ^ 2 +
          (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖a n‖ ^ 2 + ‖b n‖ ^ 2))) := by
    intro j hj1 hjm N M hN hM a₀ a b
    let jf : Fin (m' + 1) := ⟨j, by omega⟩
    have h1 := hCsyn_f jf hj1 hN hM a₀ a b
    have hle : Csyn_f jf ≤ C_syn := by
      have h1' := Finset.single_le_sum (f := Csyn_f) (fun k _ => (hCsyn_f_pos k).le) (Finset.mem_univ jf)
      dsimp [C_syn]; linarith
    exact hmLe_mono_bound (mul_nonneg (hCsyn_f_pos jf).le (sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right hle (sqrt_nonneg _)) h1
  -- Uniform exponent `Cm` and threshold `L₀`
  set C_scale : ℝ := C_syn * (4 * √C_ext + 4 * √C_z + 1) + 1
  have hCscale_ge1 : 1 ≤ C_scale := by dsimp [C_scale]; linarith [show (0 : ℝ) ≤ C_syn * (4 * √C_ext + 4 * √C_z + 1) by positivity]
  set Cm : ℝ := C_neu + 4
  set L₀ : ℝ := max (max (max L_tune L_sm) (max L_neu (exp 2))) C_scale
  refine ⟨Cm, L₀, fun lv lamf q Pv N Ap 𝒦 hL hOK htuned hN hAp h𝒦_ok h𝒦_comp => ?_⟩
  have hL_tune : L_tune ≤ lv.L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL_sm : L_sm ≤ lv.L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL_neu : L_neu ≤ lv.L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hL_e2 : exp 2 ≤ lv.L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hL_scale : C_scale ≤ lv.L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ lv.L := hLsm1.trans hL_sm
  have hLpos : 0 < lv.L := by linarith
  have hQpos : 0 < lv.Q := by rw [hOK.Q_eq]; exact exp_pos _
  have hQ1 : 1 ≤ lv.Q := by rw [hOK.Q_eq]; exact one_le_exp (sq_nonneg _)
  have hL_le_Q : lv.L ≤ lv.Q := by
    have hlog2 : 2 ≤ log lv.L := by
      calc (2 : ℝ) = log (exp 2) := (log_exp 2).symm
        _ ≤ log lv.L := log_le_log (exp_pos 2) hL_e2
    rw [hOK.Q_eq]
    calc lv.L = exp (log lv.L) := (exp_log hLpos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.2 (by nlinarith)
  have hQ_scale : C_scale ≤ lv.Q := hL_scale.trans hL_le_Q
  have hlamf_lo : (2 / 3 : ℝ) * S.lamC ≤ lamf := htune_ge hL_tune htuned
  have hlamf_pos : 0 < lamf := by linarith
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hhh_pos : 0 < lv.h lamf := by unfold Level.h; positivity
  set se : ℝ := lv.se lamf
  have hse_le0 : se ≤ 0 := by
    dsimp [se]; unfold Level.se Level.S; exact neg_nonpos.2 (div_nonneg (sq_nonneg _) hhh_pos.le)
  have hwt_pos : ∀ s : ℝ, 0 < lv.omega lamf α₀ s := fun _ => exp_pos _
  have hwt_cont : Continuous (lv.omega lamf α₀) := by
    unfold Level.omega
    exact continuous_exp.comp (continuous_const.min (continuous_const.mul (continuous_const.sub continuous_id))).neg
  have hwt_mono : Monotone (lv.omega lamf α₀) := lv.omega_mono lamf α₀ hhh_pos.le
  have hwt_le1 : ∀ s : ℝ, s ≤ se → lv.omega lamf α₀ s ≤ 1 := fun s hs =>
    (lv.omega_bounds lamf α₀ s hα₀.le hLpos.le hhh_pos.le hs).2
  have hwt_se : lv.omega lamf α₀ se = 1 := lv.omega_se lamf α₀ hα₀.le hLpos.le
  -- Mode cutoff `M = 3 * N / 2` and `Ap ⊆ Finset.Icc 1 M`
  set M : ℕ := 3 * N / 2
  have hM_ge1 : 1 ≤ M := by omega
  have hAp_spec : ∀ n ∈ Ap,
      let κ := lamf * n / N
      S.IsCritical κ 0 (S.zOf κ 0) (S.qOf κ 0) (S.pOf κ 0) ∧ 0 < κ ∧ κ < S.lamC ∧
      (n : ℝ) / N ≤ 2 ∧ S.zOf κ 0 ≤ C_z := fun n hn => by
    have h := hAp_spec_all lv lamf q Pv N Ap hL1 htuned hN hAp n hn
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
  have hAp_mem : ∀ n ∈ Ap, n ∈ Finset.Icc 1 M := fun n hn => by
    have h2n : 2 * n ≤ 3 * N :=
      PassageAux.apOK_le_three_halves hS hN hLpos hlamf_lo (hAp n hn).1 (hAp n hn).2
    exact Finset.mem_Icc.2 ⟨(hAp n hn).1, by omega⟩
  have hk_bounds : ∀ n ∈ Finset.Icc 1 M, 0 < (n : ℝ) / N ∧ (n : ℝ) / N ≤ 3 / 2 := fun n hn => by
    have hn1 : 1 ≤ n := (Finset.mem_Icc.1 hn).1
    have hnM : n ≤ 3 * N / 2 := (Finset.mem_Icc.1 hn).2
    refine ⟨by positivity, ?_⟩
    have h2n : 2 * n ≤ 3 * N := by omega
    have h2nr : (2 * n : ℝ) ≤ 3 * N := by exact_mod_cast h2n
    rw [div_le_iff₀ hNpos]; linarith
  -- Uniform positive Neumann radius `r_min` across all modes `1 ≤ n ≤ M`
  let r_set : Finset ℝ := (Finset.Icc 1 M).image (fun n : ℕ => r_fun lv.L lv.Q lamf ((n : ℝ) / N))
  have hr_set_ne : r_set.Nonempty := ⟨r_fun lv.L lv.Q lamf ((1 : ℕ) / N),
    Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hM_ge1⟩, rfl⟩⟩
  set r_min : ℝ := r_set.min' hr_set_ne
  have hr_min_le : ∀ n ∈ Finset.Icc 1 M, r_min ≤ r_fun lv.L lv.Q lamf ((n : ℝ) / N) := fun n hn =>
    Finset.min'_le r_set _ (Finset.mem_image.2 ⟨n, hn, rfl⟩)
  have hr_min_pos : 0 < r_min := by
    obtain ⟨n, hn, hne⟩ := Finset.mem_image.1 (Finset.min'_mem r_set hr_set_ne)
    change 0 < r_set.min' hr_set_ne
    rw [← hne]
    exact hr_pos lv.L lv.Q lamf ((n : ℝ) / N) hL1 hQ1 hlamf_pos (hk_bounds n hn).1 (hk_bounds n hn).2
  -- Partition of unity on `𝒦` with radius `r_min / 2`, plus smooth centers `D_r` within `r_min / 2`
  have h𝒦_s0 : ∀ cf ∈ 𝒦, cf.s0 < se ∧ -cf.s0 ≤ lv.Q ^ 2 := fun cf hcf => by
    have h := (hsmooth_all lv lamf q Pv cf hL_sm hOK htuned (h𝒦_ok cf hcf)).1
    exact ⟨h.1, h.2.2⟩
  have h𝒦_bdd : ∀ cf ∈ 𝒦, (⟨cf.s0, cf.lam, cf.B, cf.Bhat⟩ : PassageAux.HistData).Bdd se := fun cf hcf =>
    (coeffs_ok_lam_ge_and_bdd hcr hL1 hOK hlamf_pos (h𝒦_ok cf hcf) (h𝒦_s0 cf hcf).1 hse_le0).2.2
  obtain ⟨K, cf_c, χ, hcfc_mem, hχ_nn, hχ_sum, hχ_supp, hχ_tend⟩ :=
    coeffs_partition_of_unity hse_le0 h𝒦_bdd h𝒦_comp (half_pos hr_min_pos)
  have hD_ex : ∀ r : Fin K,
      ∃ D : PassageAux.SmoothCoeffsData S (cr / 2) (2 * max Cr cr) α₀ C_fr',
        D.L = lv.L ∧ D.l = lv.l ∧ D.Q = lv.Q ∧ D.lamf = lamf ∧
        D.h = lv.h lamf ∧ D.s₀ = (cf_c r).s0 ∧ D.s_e = se ∧
        D.lam = (cf_c r).lam ∧ D.eta = (cf_c r).eta ∧
        (∀ s, D.wt s = lv.omega lamf α₀ s) ∧
        ∀ s ∈ Icc (cf_c r).s0 0, |D.B s - (cf_c r).B s| ≤ r_min / 2 := fun r =>
    (hsmooth_all lv lamf q Pv (cf_c r) hL_sm hOK htuned (h𝒦_ok _ (hcfc_mem r))).2 (r_min / 2) (half_pos hr_min_pos)
  choose D_r hDL hDl hDQ hDlamf hDh hDs0 hDse hDlam hDeta hDwt hDB_close using hD_ex
  -- Per-(center `r`, mode `n ∈ Icc 1 M`) Neumann perturbed graph solver `ZPert r n`
  have hZ_ex : ∀ (r : Fin K) (n : {n : ℕ // n ∈ Finset.Icc 1 M}),
      let D := D_r r
      let k := (n.1 : ℝ) / N
      let κ_f := k * D.lamf
      let rad := r_fun D.L D.Q D.lamf k
      let InBall := fun (s0 : ℝ) (lam B : ℝ → ℝ) =>
        ContinuousOn lam (Icc s0 D.s_e) ∧ ContinuousOn B (Icc s0 D.s_e) ∧
        |s0 - D.s₀| ≤ rad ∧
        (∀ τ ∈ Icc (0 : ℝ) 1,
          |lam (PassageAux.histTimeI s0 D.s_e τ) - D.lam (PassageAux.histTimeI D.s₀ D.s_e τ)| ≤ rad ∧
          |B (PassageAux.histTimeI s0 D.s_e τ) - D.B (PassageAux.histTimeI D.s₀ D.s_e τ)| ≤ rad)
      ∃ (ZPert : ∀ (j : ℕ), j ≤ m' →
          ℝ → (ℝ → ℝ) → (ℝ → ℝ) →
          (ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j) → ℝ → ℝ →
          C(Icc (0 : ℝ) 1, PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j)),
        (∀ s0 lam B, InBall s0 lam B → s0 < D.s_e ∧ ∀ s ∈ Icc s0 D.s_e, 0 < lam s) ∧
        (∀ s0 lam B, InBall s0 lam B →
          ∀ (j : ℕ) (hj : j ≤ m') (f₁ f₂ : ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j)
            (α₁ α₂ β₁ β₂ t M₁ M₂ : ℝ),
            AEStronglyMeasurable f₁ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ‖ ≤ M₁) →
            AEStronglyMeasurable f₂ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₂ τ‖ ≤ M₂) →
            ∀ τ : Icc (0 : ℝ) 1,
              ZPert j hj s0 lam B (fun u => f₁ u + t • f₂ u) (α₁ + t * α₂) (β₁ + t * β₂) τ =
                ZPert j hj s0 lam B f₁ α₁ β₁ τ + t • ZPert j hj s0 lam B f₂ α₂ β₂ τ) ∧
        (∀ s0 lam B, InBall s0 lam B →
          ∀ {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m')
            (f : ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j) (α β M_b : ℝ),
            AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M_b) →
            ∀ τ : Icc (0 : ℝ) 1,
              PassageAux.inclPairCLM hS hij (ZPert j hj s0 lam B f α β τ) =
                ZPert i (hij.trans hj) s0 lam B (fun u => PassageAux.inclPairCLM hS hij (f u)) α β τ) ∧
        (∀ s0 lam B, InBall s0 lam B →
          ∀ (j : ℕ) (hj : j ≤ m') (f : ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j) (α β M_b : ℝ),
            AEStronglyMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f τ‖ ≤ M_b) →
            let F_s : ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j :=
              fun σ => f ((σ - s0) / (D.s_e - s0))
            let z_s : ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j :=
              fun σ => ZPert j hj s0 lam B f α β (Set.projIcc (0 : ℝ) 1 zero_le_one ((σ - s0) / (D.s_e - s0)))
            (∀ s₁ ∈ Icc s0 D.s_e, ∀ s₂ ∈ Icc s0 D.s_e,
              IntervalIntegrable (fun σ => (if h : 0 < k * lam σ then PassageAux.graphOpPair hS j h (B σ) else 0) (z_s σ) + F_s σ) volume s₁ s₂ ∧
              z_s s₂ - z_s s₁ = ∫ σ in s₁..s₂,
                ((if h : 0 < k * lam σ then PassageAux.graphOpPair hS j h (B σ) else 0) (z_s σ) + F_s σ)) ∧
            (∀ τ : Icc (0 : ℝ) 1,
              ‖ZPert j hj s0 lam B f α β τ‖ / D.wt (PassageAux.histTimeI s0 D.s_e τ.1) ≤
                D.Q ^ C_neu * ((if D.h ≤ S.sigma κ_f 0 then |α| + |β| else 0) +
                  ∫ σ in s0..D.s_e, ‖F_s σ‖ / D.wt σ)) ∧
            (D.h ≤ S.sigma κ_f 0 →
              PassageAux.frozenGrowCoord hS κ_f (PassageAux.toPair2CLM hS j (ZPert j hj s0 lam B f α β ⟨1, right_mem_Icc.2 zero_le_one⟩)) = α ∧
              -PassageAux.frozenGrowCoord hS κ_f (PassageAux.toPair1CLM hS j (ZPert j hj s0 lam B f α β ⟨1, right_mem_Icc.2 zero_le_one⟩)) = β ∧
              ∀ (W_re_f W_im_f : PassageAux.H1D S.P.lo S.P.hi j),
                PassageAux.graphOpSingle hS j (mul_pos (hk_bounds n.1 n.2).1 (D.lamf_pos hS)) 0 W_re_f = (-S.zOf κ_f 0) • W_im_f →
                PassageAux.graphOpSingle hS j (mul_pos (hk_bounds n.1 n.2).1 (D.lamf_pos hS)) 0 W_im_f = S.zOf κ_f 0 • W_re_f →
                PassageAux.evenSignL2CLM hS (PassageAux.H1D.derivL2CLM hlo hlt j 0 W_re_f) = PassageAux.qOfL2 hS κ_f 0 →
                PassageAux.oddSignL2CLM hS (PassageAux.H1D.derivL2CLM hlo hlt j 0 W_re_f) = 0 →
                PassageAux.evenSignL2CLM hS (PassageAux.H1D.derivL2CLM hlo hlt j 0 W_im_f) = 0 →
                PassageAux.oddSignL2CLM hS (PassageAux.H1D.derivL2CLM hlo hlt j 0 W_im_f) = PassageAux.pOfL2 hS κ_f 0 →
                ‖ZPert j hj s0 lam B f α β ⟨1, right_mem_Icc.2 zero_le_one⟩ -
                    (α • W_re_f - β • W_im_f, -(β • W_re_f + α • W_im_f))‖ ≤
                  D.Q ^ C_neu * (∫ σ in s0..D.s_e, ‖F_s σ‖ / D.wt σ) +
                    (D.L ^ C_neu / D.Q) * (|α| + |β|))) ∧
        ∃ C_cont : ℝ, 0 < C_cont ∧
          ∀ (j : ℕ) (hj : j ≤ m') (s0₁ s0₂ : ℝ) (lam₁ lam₂ B₁ B₂ : ℝ → ℝ),
            InBall s0₁ lam₁ B₁ → InBall s0₂ lam₂ B₂ →
            ∀ (f₁ f₂ : ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j)
              (α₁ α₂ β₁ β₂ M₁ M₂ δ_lam δ_B δ_f : ℝ),
              AEStronglyMeasurable f₁ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ‖ ≤ M₁) →
              AEStronglyMeasurable f₂ (volume.restrict (Icc (0 : ℝ) 1)) → (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₂ τ‖ ≤ M₂) →
              0 ≤ M₂ → 0 ≤ δ_lam → 0 ≤ δ_B → 0 ≤ δ_f →
              (∀ τ ∈ Icc (0 : ℝ) 1, |lam₁ (PassageAux.histTimeI s0₁ D.s_e τ) - lam₂ (PassageAux.histTimeI s0₂ D.s_e τ)| ≤ δ_lam) →
              (∀ τ ∈ Icc (0 : ℝ) 1, |B₁ (PassageAux.histTimeI s0₁ D.s_e τ) - B₂ (PassageAux.histTimeI s0₂ D.s_e τ)| ≤ δ_B) →
              (∀ τ ∈ Icc (0 : ℝ) 1, ‖f₁ τ - f₂ τ‖ ≤ δ_f) →
              ‖ZPert j hj s0₁ lam₁ B₁ f₁ α₁ β₁ - ZPert j hj s0₂ lam₂ B₂ f₂ α₂ β₂‖ ≤
                C_cont * ((|s0₁ - s0₂| + δ_lam + δ_B) * (M₂ + |α₂| + |β₂|) +
                  |α₁ - α₂| + |β₁ - β₂| + δ_f) := fun r n =>
    hneu_all (D_r r) (by rw [hDL r]; exact hL_neu) (hk_bounds n.1 n.2).1 (hk_bounds n.1 n.2).2
  choose ZPert hZ_dom hZ_lin hZ_inc hZ_props hZ_cont_ex using hZ_ex
  -- Whenever `cf ∈ 𝒦` and `χ r cf ≠ 0`, `(cf.s0, cf.lam, cf.B)` lies in `InBall` of `D_r r` for EVERY mode `n`!
  have hInBall_of_supp : ∀ cf ∈ 𝒦, ∀ (r : Fin K), χ r cf ≠ 0 → ∀ (n : {n : ℕ // n ∈ Finset.Icc 1 M}),
      ContinuousOn cf.lam (Icc cf.s0 (D_r r).s_e) ∧ ContinuousOn cf.B (Icc cf.s0 (D_r r).s_e) ∧
      |cf.s0 - (D_r r).s₀| ≤ r_fun (D_r r).L (D_r r).Q (D_r r).lamf ((n.1 : ℝ) / N) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        |cf.lam (PassageAux.histTimeI cf.s0 (D_r r).s_e τ) - (D_r r).lam (PassageAux.histTimeI (D_r r).s₀ (D_r r).s_e τ)| ≤
          r_fun (D_r r).L (D_r r).Q (D_r r).lamf ((n.1 : ℝ) / N) ∧
        |cf.B (PassageAux.histTimeI cf.s0 (D_r r).s_e τ) - (D_r r).B (PassageAux.histTimeI (D_r r).s₀ (D_r r).s_e τ)| ≤
          r_fun (D_r r).L (D_r r).Q (D_r r).lamf ((n.1 : ℝ) / N)) := by
    intro cf hcf r hne n
    have hok := h𝒦_ok cf hcf
    have hsub : Icc cf.s0 se ⊆ Icc cf.s0 0 := Icc_subset_Icc le_rfl hse_le0
    obtain ⟨hs0_c, hτ_c⟩ := hχ_supp cf hcf r hne
    have hrad : r_min ≤ r_fun (D_r r).L (D_r r).Q (D_r r).lamf ((n.1 : ℝ) / N) := by
      rw [hDL r, hDQ r, hDlamf r]; exact hr_min_le n.1 n.2
    rw [hDse r, hDs0 r, hDlam r]
    refine ⟨(fun s hs => (hok.lam_deriv s (hsub hs)).continuousWithinAt.mono hsub), hok.B_cont.mono hsub,
      hs0_c.trans (by linarith), fun τ hτ => ⟨(hτ_c τ hτ).1.trans (by linarith), ?_⟩⟩
    have hmem_c : PassageAux.histTimeI (cf_c r).s0 se τ ∈ Icc (cf_c r).s0 0 := by
      have h := PassageAux.histTimeI_mapsTo_Icc (h𝒦_s0 _ (hcfc_mem r)).1.le hτ
      exact ⟨h.1, h.2.trans hse_le0⟩
    have hB1 : |cf.B (timeI cf.s0 se τ) - (cf_c r).B (timeI (cf_c r).s0 se τ)| ≤ r_min / 2 := (hτ_c τ hτ).2
    have hB2 : |(cf_c r).B (timeI (cf_c r).s0 se τ) - (D_r r).B (timeI (cf_c r).s0 se τ)| ≤ r_min / 2 := by
      rw [abs_sub_comm]; exact hDB_close r _ hmem_c
    calc |cf.B (PassageAux.histTimeI cf.s0 se τ) - (D_r r).B (PassageAux.histTimeI (cf_c r).s0 se τ)|
        ≤ |cf.B (timeI cf.s0 se τ) - (cf_c r).B (timeI (cf_c r).s0 se τ)| +
          |(cf_c r).B (timeI (cf_c r).s0 se τ) - (D_r r).B (timeI (cf_c r).s0 se τ)| := abs_sub_le _ _ _
      _ ≤ r_min / 2 + r_min / 2 := add_le_add hB1 hB2
      _ = r_min := by ring
      _ ≤ r_fun (D_r r).L (D_r r).Q (D_r r).lamf ((n.1 : ℝ) / N) := hrad
  -- Core mode builders at order `j` (`j ≤ m'`) and definition of `Sol` (at `j = 2`)
  let f0Mode : ∀ (j : ℕ), Coeffs → (ℝ → ℝ × ℝ → ℝ) → ℝ → PassageAux.H1D S.P.lo S.P.hi j :=
    fun j cf F τ => PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fMode0Raw N (F (timeI cf.s0 se τ)))
  let fPairMode : ∀ (j : ℕ), Coeffs → (ℝ → ℝ × ℝ → ℝ) → ℕ →
      ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j :=
    fun j cf F n τ =>
      (PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N n (F (timeI cf.s0 se τ))),
       PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N n (F (timeI cf.s0 se τ))))
  let αAp : (ℕ → ℝ) → ℕ → ℝ := fun α n => if n ∈ Ap then α n else 0
  let βAp : (ℕ → ℝ) → ℕ → ℝ := fun β n => if n ∈ Ap then β n else 0
  let z0Tot : ∀ (j : ℕ), Coeffs → (ℝ → ℝ × ℝ → ℝ) → Icc (0 : ℝ) 1 → PassageAux.H1D S.P.lo S.P.hi j :=
    fun j cf F τ => PassageAux.modeZeroRescaled j cf.s0 se (f0Mode j cf F) τ
  let zPairTot : ∀ (j : ℕ), j ≤ m' → Coeffs → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℕ →
      Icc (0 : ℝ) 1 → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j :=
    fun j hj cf F α β n τ =>
      if hn : n ∈ Finset.Icc 1 M then
        ∑ r : Fin K, χ r cf •
          ZPert r ⟨n, hn⟩ j hj cf.s0 cf.lam cf.B (fPairMode j cf F n) (αAp α n) (βAp β n) τ
      else 0
  let tauOf : Coeffs → ℝ → Icc (0 : ℝ) 1 := fun cf s =>
    Set.projIcc (0 : ℝ) 1 zero_le_one ((s - cf.s0) / (se - cf.s0))
  let Sol : Coeffs → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ :=
    fun cf F α β s p =>
      PassageAux.trigSumH1D N M 2 (z0Tot 2 cf F (tauOf cf s))
        (fun n => (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).1)
        (fun n => (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).2) p
  -- Consistency: whenever `2 ≤ j ≤ m'` and `F` has `HmLe N S.P j` on `Icc cf.s0 se`, `Sol` equals its order-`j` `trigSumH1D` on `S.P.E`!
  have hSol_eq_order : ∀ {cf : Coeffs}, cf ∈ 𝒦 → ∀ {F : ℝ → ℝ × ℝ → ℝ} {α β : ℕ → ℝ} {j : ℕ}
      (hj2 : 2 ≤ j) (hjm : j ≤ m') {B : ℝ} (hB : 0 ≤ B),
      (∀ s ∈ Icc cf.s0 se, ContinuousOn (F s) (univ ×ˢ S.P.E)) →
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s p) (volume.restrict (Icc cf.s0 se))) →
      (∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P j (F (timeI cf.s0 se τ)) B) →
      ∀ (τ : Icc (0 : ℝ) 1) (p : ℝ × ℝ), p.2 ∈ S.P.E →
        Sol cf F α β (timeI cf.s0 se τ.1) p =
          PassageAux.trigSumH1D N M j (z0Tot j cf F τ)
            (fun n => (zPairTot j hjm cf F α β n τ).1)
            (fun n => (zPairTot j hjm cf F α β n τ).2) p := by
    intro cf hcf F α β j hj2 hjm B hB hcont hmeas hHm τ p hp
    have hs0e : cf.s0 < se := (h𝒦_s0 cf hcf).1
    have htau_eq : tauOf cf (timeI cf.s0 se τ.1) = τ := by
      ext; dsimp only [tauOf]
      rw [show (timeI cf.s0 se τ.1 - cf.s0) / (se - cf.s0) = τ.1 from PassageAux.histTimeI_left_inv hs0e τ.1]
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one τ.2)
    obtain ⟨hf0_m, hf0_b, hfp_m, hfp_b, hf_pt⟩ :=
      src_extract_modes_meas_bdd (M := M) hS hN (by omega : 1 ≤ j) hs0e hB hCext_pos (hExt_all j (by omega) hjm hN)
        hcont hmeas hHm
    have hHm2 : ∀ u ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P 2 (F (timeI cf.s0 se u)) B :=
      fun u hu => hmLe_mono_order hj2 (hHm u hu)
    obtain ⟨_, _, _, _, hf2_pt⟩ :=
      src_extract_modes_meas_bdd (M := M) hS hN (by omega : 1 ≤ 2) hs0e hB hCext_pos (hExt_all 2 (by omega) hm'_ge2 hN)
        hcont hmeas hHm2
    have hinc_f0 : ∀ u ∈ Icc (0 : ℝ) 1,
        PassageAux.H1D.inclCLM hlo hlt hj2 (f0Mode j cf F u) = f0Mode 2 cf F u := fun u hu =>
      PassageAux.extractH1D_inclCLM hlo hlt (by omega : 1 ≤ 2) hj2 ⟨f0Mode j cf F u, fun y hy => (hf_pt u hu y hy).1⟩
    have hinc_fp : ∀ n ∈ Finset.Icc 1 M, ∀ u ∈ Icc (0 : ℝ) 1,
        PassageAux.inclPairCLM hS hj2 (fPairMode j cf F n u) = fPairMode 2 cf F n u := fun n hn u hu =>
      Prod.ext
        (PassageAux.extractH1D_inclCLM hlo hlt (by omega : 1 ≤ 2) hj2
          ⟨(fPairMode j cf F n u).1, fun y hy => ((hf_pt u hu y hy).2 n hn).1⟩)
        (PassageAux.extractH1D_inclCLM hlo hlt (by omega : 1 ≤ 2) hj2
          ⟨(fPairMode j cf F n u).2, fun y hy => ((hf_pt u hu y hy).2 n hn).2⟩)
    -- Note `f0Mode`/`fPairMode` outside `[0, 1]` don't affect `modeZeroRescaled`/`ZPert`, so rewrite using `Set.indicator`?
    -- Actually `extractH1D_inclCLM` holds whenever `F` has `HmLe j`; outside `Icc 0 1` `f0Mode` might differ,
    -- so check: `modeZeroRescaled_props` & `hZ_inc` apply with `fun u => inclCLM (f u)` vs `f_2` agreeing on `Icc 0 1`!
    have hz0_eq : PassageAux.H1D.inclCLM hlo hlt hj2 (z0Tot j cf F τ) = z0Tot 2 cf F τ := by
      have hm0 := PassageAux.modeZeroRescaled_props hlo hlt hs0e hwt_cont.continuousOn
        (fun s _ => hwt_pos s) (hwt_mono.monotoneOn _)
      have h1 := hm0.2.1 hj2 (f0Mode j cf F) _ hf0_m hf0_b τ
      -- `modeZeroRescaled` depends only on `u ∈ Icc 0 1` (by `modeZeroRescaled_apply`)!
      have h2m : AEStronglyMeasurable (fun u => PassageAux.H1D.inclCLM hlo hlt hj2 (f0Mode j cf F u))
          (volume.restrict (Icc (0 : ℝ) 1)) :=
        (PassageAux.H1D.inclCLM hlo hlt hj2).continuous.comp_aestronglyMeasurable hf0_m
      have h2b : ∀ u ∈ Icc (0 : ℝ) 1, ‖PassageAux.H1D.inclCLM hlo hlt hj2 (f0Mode j cf F u)‖ ≤
          ‖PassageAux.H1D.inclCLM hlo hlt hj2‖ * (√(C_ext / (2 * π * N)) * B) := fun u hu =>
        ((PassageAux.H1D.inclCLM hlo hlt hj2).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hf0_b u hu) (norm_nonneg _))
      obtain ⟨hf0_2m, hf0_2b, _, _, _⟩ :=
        src_extract_modes_meas_bdd (M := M) hS hN (by omega : 1 ≤ 2) hs0e hB hCext_pos (hExt_all 2 (by omega) hm'_ge2 hN)
          hcont hmeas hHm2
      dsimp only [z0Tot]
      rw [h1, PassageAux.modeZeroRescaled_apply 2 cf.s0 se h2m h2b τ,
          PassageAux.modeZeroRescaled_apply 2 cf.s0 se hf0_2m hf0_2b τ]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le τ.2.1] at hu
      rw [hinc_f0 u ⟨hu.1, hu.2.trans τ.2.2⟩]
    have hzp_eq : ∀ n ∈ Finset.Icc 1 M,
        PassageAux.inclPairCLM hS hj2 (zPairTot j hjm cf F α β n τ) = zPairTot 2 hm'_ge2 cf F α β n τ := by
      intro n hn
      dsimp only [zPairTot]
      rw [dite_eq_left hn, dite_eq_left hn, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul]
      by_cases hχ0 : χ r cf = 0
      · simp [hχ0]
      · congr 1
        have hball := hInBall_of_supp cf hcf r hχ0 ⟨n, hn⟩
        have h1 := hZ_inc r ⟨n, hn⟩ cf.s0 cf.lam cf.B hball hj2 hjm (fPairMode j cf F n)
          (αAp α n) (βAp β n) _ (hfp_m n hn) (hfp_b n hn) τ
        rw [h1]
        -- `ZPert 2` applied to two forcings agreeing on `Icc 0 1` gives identical results (by `hZ_cont_ex` with `δ = 0`!)
        obtain ⟨C_ct, _, hct⟩ := hZ_cont_ex r ⟨n, hn⟩
        obtain ⟨_, _, hfp_2m, hfp_2b, _⟩ :=
          src_extract_modes_meas_bdd (M := M) hS hN (by omega : 1 ≤ 2) hs0e hB hCext_pos (hExt_all 2 (by omega) hm'_ge2 hN)
            hcont hmeas hHm2
        have hinc_m : AEStronglyMeasurable (fun u => PassageAux.inclPairCLM hS hj2 (fPairMode j cf F n u))
            (volume.restrict (Icc (0 : ℝ) 1)) :=
          (PassageAux.inclPairCLM hS hj2).continuous.comp_aestronglyMeasurable (hfp_m n hn)
        have hinc_b : ∀ u ∈ Icc (0 : ℝ) 1, ‖PassageAux.inclPairCLM hS hj2 (fPairMode j cf F n u)‖ ≤
            ‖PassageAux.inclPairCLM hS hj2‖ * (√(C_ext / (π * N)) * B) := fun u hu =>
          ((PassageAux.inclPairCLM hS hj2).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hfp_b n hn u hu) (norm_nonneg _))
        have hdiff0 := hct 2 hm'_ge2 cf.s0 cf.s0 cf.lam cf.lam cf.B cf.B hball hball
          (fun u => PassageAux.inclPairCLM hS hj2 (fPairMode j cf F n u)) (fPairMode 2 cf F n)
          (αAp α n) (αAp α n) (βAp β n) (βAp β n)
          (‖PassageAux.inclPairCLM hS hj2‖ * (√(C_ext / (π * N)) * B)) (√(C_ext / (π * N)) * B) 0 0 0
          hinc_m hinc_b (hfp_2m n hn) (hfp_2b n hn) (by positivity) le_rfl le_rfl le_rfl
          (fun _ _ => by simp) (fun _ _ => by simp) (fun u hu => by rw [hinc_fp n hn u hu, sub_self, norm_zero])
        simp only [sub_self, abs_zero, add_zero, zero_mul, mul_zero] at hdiff0
        have heq_map : ZPert r ⟨n, hn⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B
              (fun u => PassageAux.inclPairCLM hS hj2 (fPairMode j cf F n u)) (αAp α n) (βAp β n) =
            ZPert r ⟨n, hn⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (αAp α n) (βAp β n) :=
          sub_eq_zero.1 (norm_le_zero_iff.1 hdiff0)
        exact congrArg (fun g => g τ) heq_map
    dsimp only [Sol]
    rw [htau_eq]
    unfold PassageAux.trigSumH1D
    have h0_pt : PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (z0Tot 2 cf F τ) 0 p.2 =
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (z0Tot j cf F τ) 0 p.2 := by
      rw [← hz0_eq]; exact (PassageAux.H1D.inclCLM_derivRep hlo hlt hj2 (z0Tot j cf F τ) 0 (Nat.zero_le 2)).2 (by omega) p.2 hp
    rw [h0_pt]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := congrArg Prod.fst (hzp_eq n hn)
    have h2 := congrArg Prod.snd (hzp_eq n hn)
    have ha_pt : PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F α β n τ).1 0 p.2 =
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (zPairTot j hjm cf F α β n τ).1 0 p.2 := by
      rw [← h1]; exact (PassageAux.H1D.inclCLM_derivRep hlo hlt hj2 (zPairTot j hjm cf F α β n τ).1 0 (Nat.zero_le 2)).2 (by omega) p.2 hp
    have hb_pt : PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F α β n τ).2 0 p.2 =
        PassageAux.H1D.derivRep S.P.lo S.P.hi j (zPairTot j hjm cf F α β n τ).2 0 p.2 := by
      rw [← h2]; exact (PassageAux.H1D.inclCLM_derivRep hlo hlt hj2 (zPairTot j hjm cf F α β n τ).2 0 (Nat.zero_le 2)).2 (by omega) p.2 hp
    rw [ha_pt, hb_pt]
  -- Eigenlift mode profiles `liftReOf` / `liftImOf` at any order `j`
  let liftW : ∀ (j : ℕ) (n : ℕ), n ∈ Ap → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j :=
    fun j n hn =>
      let hκ : 0 < lamf * n / N := (hAp_spec n hn).2.1
      let hΔ : S.Delta (lamf * n / N) 0 < 0 :=
        (critical_iff hS (lamf * n / N) 0 hκ le_rfl).1 ⟨_, _, _, (hAp_spec n hn).1⟩
      let htr := PassageAux.crit_triple_props hS hκ le_rfl hΔ
      let hex := (PassageAux.exists_eigenLiftH1D hS j).choose_spec.2 hκ le_rfl htr.1 htr.2.2.1 htr.2.2.2.1
      (hex.choose, hex.choose_spec.choose)
  let liftReOf : ∀ (j : ℕ), (ℕ → ℝ) → (ℕ → ℝ) → ℕ → PassageAux.H1D S.P.lo S.P.hi j :=
    fun j α β n => if hn : n ∈ Ap then α n • (liftW j n hn).1 - β n • (liftW j n hn).2 else 0
  let liftImOf : ∀ (j : ℕ), (ℕ → ℝ) → (ℕ → ℝ) → ℕ → PassageAux.H1D S.P.lo S.P.hi j :=
    fun j α β n => if hn : n ∈ Ap then -(β n • (liftW j n hn).1 + α n • (liftW j n hn).2) else 0
  -- Core modewise weighted bound + synthesis at ANY order `2 ≤ j ≤ m'`
  have hEarly_core : ∀ {cf : Coeffs}, cf ∈ 𝒦 → ∀ {F : ℝ → ℝ × ℝ → ℝ} {α β : ℕ → ℝ} {j : ℕ}
      (hj2 : 2 ≤ j) (hjm : j ≤ m') {A₁ : ℝ} (hA₁ : 0 ≤ A₁),
      (∀ s ∈ Icc cf.s0 se, ContinuousOn (F s) (univ ×ˢ S.P.E)) →
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s p) (volume.restrict (Icc cf.s0 se))) →
      WHmLe (N : ℝ) S.P j (Icc cf.s0 se) (lv.omega lamf α₀) F A₁ →
      let A_coef : ℝ := √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2))
      (∀ τ : Icc (0 : ℝ) 1,
        let s := timeI cf.s0 se τ.1
        √((2 * π * (N : ℝ)) * ‖z0Tot j cf F τ‖ ^ 2 +
          (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
            (‖(zPairTot j hjm cf F α β n τ).1‖ ^ 2 + ‖(zPairTot j hjm cf F α β n τ).2‖ ^ 2)) ≤
          lv.omega lamf α₀ s *
            ((1 + √2) * lv.Q ^ (C_neu + 2) * √C_ext * A₁ + √2 * lv.Q ^ C_neu * A_coef)) ∧
      ((∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
         liftZ S lamf N Ap α β p = PassageAux.trigSumH1D N M j 0 (liftReOf j α β) (liftImOf j α β) p) ∧
       √((2 * π * (N : ℝ)) * ‖z0Tot j cf F ⟨1, right_mem_Icc.2 zero_le_one⟩‖ ^ 2 +
         (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
           (‖(zPairTot j hjm cf F α β n ⟨1, right_mem_Icc.2 zero_le_one⟩).1 - liftReOf j α β n‖ ^ 2 +
            ‖(zPairTot j hjm cf F α β n ⟨1, right_mem_Icc.2 zero_le_one⟩).2 - liftImOf j α β n‖ ^ 2)) ≤
         (1 + √2) * lv.Q ^ (C_neu + 2) * √C_ext * A₁ + √2 * (lv.L ^ C_neu / lv.Q) * A_coef) := by
    intro cf hcf F α β j hj2 hjm A₁ hA₁ hcont hmeas hWHm
    have hs0e : cf.s0 < se := (h𝒦_s0 cf hcf).1
    have hse_sub_s0 : se - cf.s0 ≤ lv.Q ^ 2 := by linarith [(h𝒦_s0 cf hcf).2, hse_le0]
    have hHm_unif : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P j (F (timeI cf.s0 se τ)) A₁ := fun τ hτ => by
      have hmem := PassageAux.histTimeI_mapsTo_Icc hs0e.le hτ
      have h1 := hWHm _ hmem
      have hle : A₁ * lv.omega lamf α₀ (timeI cf.s0 se τ) ≤ A₁ :=
        mul_le_of_le_one_right hA₁ (hwt_le1 _ hmem.2)
      exact hmLe_mono_bound (mul_nonneg hA₁ (hwt_pos _).le) hle h1
    obtain ⟨hf0_m, hf0_b, hfp_m, hfp_b, _⟩ :=
      src_extract_modes_meas_bdd (M := M) hS hN (by omega : 1 ≤ j) hs0e hA₁ hCext_pos (hExt_all j (by omega) hjm hN)
        hcont hmeas hHm_unif
    -- Modewise forcing `L²` norm at each time `σ ∈ [cf.s0, se]` divided by `wt σ`
    let F0_s : ℝ → PassageAux.H1D S.P.lo S.P.hi j := fun σ => f0Mode j cf F ((σ - cf.s0) / (se - cf.s0))
    let Fp_s : ℕ → ℝ → PassageAux.H1D S.P.lo S.P.hi j × PassageAux.H1D S.P.lo S.P.hi j :=
      fun n σ => fPairMode j cf F n ((σ - cf.s0) / (se - cf.s0))
    have hExt_σ : ∀ σ ∈ Icc cf.s0 se,
        (2 * π * (N : ℝ)) * ‖F0_s σ‖ ^ 2 +
        (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖(Fp_s n σ).1‖ ^ 2 + ‖(Fp_s n σ).2‖ ^ 2) ≤
          C_ext * (A₁ * lv.omega lamf α₀ σ) ^ 2 := fun σ hσ => by
      have hinv : timeI cf.s0 se ((σ - cf.s0) / (se - cf.s0)) = σ := PassageAux.histTimeI_right_inv hs0e σ
      dsimp only [F0_s, Fp_s, f0Mode, fPairMode]
      simp_rw [hinv]
      exact (hExt_all j (by omega) hjm hN (mul_nonneg hA₁ (hwt_pos σ).le) (hcont σ hσ) (hWHm σ hσ)).2.2
    have hF0_wint : (∫ σ in cf.s0..se, ‖F0_s σ‖ / lv.omega lamf α₀ σ) ≤
        lv.Q ^ 2 * √(C_ext / (2 * π * N)) * A₁ := by
      have hbd : ∀ σ ∈ Icc cf.s0 se, ‖F0_s σ‖ / lv.omega lamf α₀ σ ≤ √(C_ext / (2 * π * N)) * A₁ := fun σ hσ => by
        have h2piN : 0 < 2 * π * (N : ℝ) := by positivity
        have hsum_nn : 0 ≤ (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖(Fp_s n σ).1‖ ^ 2 + ‖(Fp_s n σ).2‖ ^ 2) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        have hsq : (‖F0_s σ‖ / lv.omega lamf α₀ σ) ^ 2 ≤ (√(C_ext / (2 * π * N)) * A₁) ^ 2 := by
          rw [div_pow, mul_pow, sq_sqrt (by positivity), div_le_iff₀ (pow_pos (hwt_pos σ) 2),
              div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' h2piN]
          have h1 := hExt_σ σ hσ
          nlinarith [sq_nonneg (lv.omega lamf α₀ σ)]
        exact (sq_le_sq₀ (div_nonneg (norm_nonneg _) (hwt_pos σ).le) (by positivity)).1 hsq
      have hint : IntervalIntegrable (fun σ => ‖F0_s σ‖ / lv.omega lamf α₀ σ) volume cf.s0 se := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := √(C_ext / (2 * π * N)) * A₁)).mono'
          (PassageAux.aestronglyMeasurable_norm_div_Icc (PassageAux.aestronglyMeasurable_comp_histTimeI_inv hs0e hf0_m)
            hwt_cont.continuousOn fun σ _ => hwt_pos σ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hwt_pos σ).le)]
        exact hbd σ hσ
      calc (∫ σ in cf.s0..se, ‖F0_s σ‖ / lv.omega lamf α₀ σ)
          ≤ ∫ _ in cf.s0..se, √(C_ext / (2 * π * N)) * A₁ :=
            intervalIntegral.integral_mono_on hs0e.le hint intervalIntegrable_const hbd
        _ = (se - cf.s0) * (√(C_ext / (2 * π * N)) * A₁) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ lv.Q ^ 2 * (√(C_ext / (2 * π * N)) * A₁) := mul_le_mul_of_nonneg_right hse_sub_s0 (by positivity)
        _ = lv.Q ^ 2 * √(C_ext / (2 * π * N)) * A₁ := by ring
    -- Simultaneous Minkowski bound on `√(πN * ∑_{n=1}^M (∫ ‖Fp_s n σ‖ / wt σ)²)`!
    let I_mode : ℕ → ℝ := fun n => ∫ σ in cf.s0..se, ‖Fp_s n σ‖ / lv.omega lamf α₀ σ
    have hI_nn : ∀ n, 0 ≤ I_mode n := fun n =>
      intervalIntegral.integral_nonneg hs0e.le fun _ _ => div_nonneg (norm_nonneg _) (hwt_pos _).le
    have hFp_wint : √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, I_mode n ^ 2) ≤ lv.Q ^ 2 * √C_ext * A₁ := by
      have hFp_ii : ∀ n ∈ Finset.Icc 1 M, IntervalIntegrable (fun σ => ‖Fp_s n σ‖ / lv.omega lamf α₀ σ) volume cf.s0 se := by
        intro n hn
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
        have hbd_n : ∀ σ ∈ Icc cf.s0 se, ‖Fp_s n σ‖ / lv.omega lamf α₀ σ ≤ √(C_ext / (π * N)) * A₁ := fun σ hσ => by
          have hpiN : 0 < π * (N : ℝ) := by positivity
          have hsingle : ‖Fp_s n σ‖ ^ 2 ≤ ∑ k ∈ Finset.Icc 1 M, (‖(Fp_s k σ).1‖ ^ 2 + ‖(Fp_s k σ).2‖ ^ 2) := by
            have h1 : ‖Fp_s n σ‖ ^ 2 ≤ ‖(Fp_s n σ).1‖ ^ 2 + ‖(Fp_s n σ).2‖ ^ 2 := by
              rw [Prod.norm_def]
              rcases le_total ‖(Fp_s n σ).1‖ ‖(Fp_s n σ).2‖ with h12 | h21
              · rw [max_eq_right h12]; linarith [sq_nonneg ‖(Fp_s n σ).1‖]
              · rw [max_eq_left h21]; linarith [sq_nonneg ‖(Fp_s n σ).2‖]
            exact h1.trans (Finset.single_le_sum (f := fun k => ‖(Fp_s k σ).1‖ ^ 2 + ‖(Fp_s k σ).2‖ ^ 2)
              (fun _ _ => by positivity) hn)
          have hsq : (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2 ≤ (√(C_ext / (π * N)) * A₁) ^ 2 := by
            rw [div_pow, mul_pow, sq_sqrt (by positivity), div_le_iff₀ (pow_pos (hwt_pos σ) 2),
                div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hpiN]
            have h0_nn : 0 ≤ (2 * π * (N : ℝ)) * ‖F0_s σ‖ ^ 2 := by positivity
            have h1 := mul_le_mul_of_nonneg_left hsingle hpiN.le
            nlinarith [hExt_σ σ hσ, sq_nonneg (lv.omega lamf α₀ σ)]
          exact (sq_le_sq₀ (div_nonneg (norm_nonneg _) (hwt_pos σ).le) (by positivity)).1 hsq
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := √(C_ext / (π * N)) * A₁)).mono'
          (PassageAux.aestronglyMeasurable_norm_div_Icc
            (PassageAux.aestronglyMeasurable_comp_histTimeI_inv hs0e (hfp_m n hn))
            hwt_cont.continuousOn fun σ _ => hwt_pos σ) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hwt_pos σ).le)]
        exact hbd_n σ hσ
      have hmink := PassageAux.sqrt_sum_intervalIntegral_sq_le hs0e.le
        (fun n σ => ‖Fp_s n σ‖ / lv.omega lamf α₀ σ) hFp_ii
      have hpw : ∀ σ ∈ Icc cf.s0 se,
          √(π * (N : ℝ)) * √(∑ n ∈ Finset.Icc 1 M, (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2) ≤ √C_ext * A₁ := fun σ hσ => by
        rw [← sqrt_mul (by positivity)]
        have hsum_le : (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2 ≤
            C_ext * A₁ ^ 2 := by
          have hwt_sq_pos : 0 < lv.omega lamf α₀ σ ^ 2 := pow_pos (hwt_pos σ) 2
          have hrew : ∑ n ∈ Finset.Icc 1 M, (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2 =
              (∑ n ∈ Finset.Icc 1 M, ‖Fp_s n σ‖ ^ 2) / lv.omega lamf α₀ σ ^ 2 := by
            simp_rw [div_pow]; rw [Finset.sum_div]
          rw [hrew, mul_div_assoc', div_le_iff₀ hwt_sq_pos]
          have hsum_prod : ∑ n ∈ Finset.Icc 1 M, ‖Fp_s n σ‖ ^ 2 ≤
              ∑ n ∈ Finset.Icc 1 M, (‖(Fp_s n σ).1‖ ^ 2 + ‖(Fp_s n σ).2‖ ^ 2) :=
            Finset.sum_le_sum fun n _ => by
              rw [Prod.norm_def]
              rcases le_total ‖(Fp_s n σ).1‖ ‖(Fp_s n σ).2‖ with h12 | h21
              · rw [max_eq_right h12]; linarith [sq_nonneg ‖(Fp_s n σ).1‖]
              · rw [max_eq_left h21]; linarith [sq_nonneg ‖(Fp_s n σ).2‖]
          have h0_nn : 0 ≤ (2 * π * (N : ℝ)) * ‖F0_s σ‖ ^ 2 := by positivity
          have h1 := mul_le_mul_of_nonneg_left hsum_prod (by positivity : (0 : ℝ) ≤ π * N)
          nlinarith [hExt_σ σ hσ]
        calc √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2)
            ≤ √(C_ext * A₁ ^ 2) := sqrt_le_sqrt hsum_le
          _ = √C_ext * A₁ := by rw [sqrt_mul hCext_pos.le, sqrt_sq hA₁]
      have hnorm_ii : IntervalIntegrable (fun σ => √(∑ n ∈ Finset.Icc 1 M, (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2))
          volume cf.s0 se := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs0e.le]
        have hsum_m : AEStronglyMeasurable (fun σ => ∑ n ∈ Finset.Icc 1 M, (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2)
            (volume.restrict (Icc cf.s0 se)) := by
          have heq : (fun σ => ∑ n ∈ Finset.Icc 1 M, (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2) =
              ∑ n ∈ Finset.Icc 1 M, fun σ => (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2 := by
            funext σ; rw [Finset.sum_apply]
          rw [heq]
          exact Finset.aestronglyMeasurable_sum (Finset.Icc 1 M) fun n hn =>
            (PassageAux.aestronglyMeasurable_norm_div_Icc
              (PassageAux.aestronglyMeasurable_comp_histTimeI_inv hs0e (hfp_m n hn))
              hwt_cont.continuousOn fun σ _ => hwt_pos σ).pow 2
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := √C_ext * A₁ / √(π * N))).mono'
          (Real.continuous_sqrt.comp_aestronglyMeasurable hsum_m) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
        rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), le_div_iff₀' (sqrt_pos.2 (by positivity))]
        exact hpw σ hσ
      rw [sqrt_mul (by positivity)]
      calc √(π * (N : ℝ)) * √(∑ n ∈ Finset.Icc 1 M, I_mode n ^ 2)
          ≤ √(π * (N : ℝ)) * ∫ σ in cf.s0..se, √(∑ n ∈ Finset.Icc 1 M, (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2) :=
            mul_le_mul_of_nonneg_left hmink (sqrt_nonneg _)
        _ = ∫ σ in cf.s0..se, √(π * (N : ℝ)) * √(∑ n ∈ Finset.Icc 1 M, (‖Fp_s n σ‖ / lv.omega lamf α₀ σ) ^ 2) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ ≤ ∫ _ in cf.s0..se, √C_ext * A₁ :=
            intervalIntegral.integral_mono_on hs0e.le (hnorm_ii.const_mul _) intervalIntegrable_const hpw
        _ = (se - cf.s0) * (√C_ext * A₁) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ lv.Q ^ 2 * (√C_ext * A₁) := mul_le_mul_of_nonneg_right hse_sub_s0 (by positivity)
        _ = lv.Q ^ 2 * √C_ext * A₁ := by ring
    -- Bound on `√(πN * ∑_{n ∈ Icc 1 M} (|αAp α n| + |βAp β n|)²) ≤ A_coef`
    let c_mode : ℕ → ℝ := fun n => |αAp α n| + |βAp β n|
    have hc_sum_le : √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, c_mode n ^ 2) ≤
        √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) := by
      refine sqrt_le_sqrt ?_
      have h1 : ∑ n ∈ Finset.Icc 1 M, c_mode n ^ 2 ≤ ∑ n ∈ Ap, (2 * (α n ^ 2 + β n ^ 2)) := by
        have hsub : Ap ⊆ Finset.Icc 1 M := fun n hn => hAp_mem n hn
        have hrew : ∑ n ∈ Finset.Icc 1 M, c_mode n ^ 2 = ∑ n ∈ Ap, (|α n| + |β n|) ^ 2 := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun n hn => by simp [c_mode, αAp, βAp, hn]
          · intro n _ hnot; simp [c_mode, αAp, βAp, hnot]
        rw [hrew]
        refine Finset.sum_le_sum fun n _ => ?_
        have : (|α n| - |β n|) ^ 2 ≥ 0 := sq_nonneg _
        nlinarith [sq_abs (α n), sq_abs (β n)]
      calc (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, c_mode n ^ 2
          ≤ (π * (N : ℝ)) * ∑ n ∈ Ap, (2 * (α n ^ 2 + β n ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) := by rw [← Finset.mul_sum]; ring
    have hmode0_bd : ∀ τ : Icc (0 : ℝ) 1,
        √(2 * π * (N : ℝ)) * ‖z0Tot j cf F τ‖ ≤
          lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ 2 * √C_ext * A₁) := by
      intro τ
      have hm0 := PassageAux.modeZeroRescaled_props hlo hlt hs0e hwt_cont.continuousOn
        (fun s _ => hwt_pos s) (hwt_mono.monotoneOn _)
      have h1 := (hm0.2.2 j (f0Mode j cf F) _ hf0_m hf0_b).2 τ
      have h2 := (div_le_iff₀ (hwt_pos _)).1 h1
      have hmul := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right hF0_wint (hwt_pos _).le)) (sqrt_nonneg (2 * π * N))
      have hcan : √(2 * π * (N : ℝ)) * √(C_ext / (2 * π * N)) = √C_ext := by
        rw [← sqrt_mul (by positivity)]
        have hpos : (2 * π * (N : ℝ)) ≠ 0 := by positivity
        congr 1; field_simp [hpos]
      calc √(2 * π * (N : ℝ)) * ‖z0Tot j cf F τ‖
          ≤ √(2 * π * (N : ℝ)) * (lv.Q ^ 2 * √(C_ext / (2 * π * N)) * A₁ * lv.omega lamf α₀ (timeI cf.s0 se τ.1)) := hmul
        _ = lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ 2 * (√(2 * π * (N : ℝ)) * √(C_ext / (2 * π * N))) * A₁) := by ring
        _ = lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ 2 * √C_ext * A₁) := by rw [hcan]
    constructor
    · -- Part A: `(e:earlybound)` modewise `L²` norm bound at every `τ : Icc 0 1`
      intro τ
      have hpair_bd : ∀ n ∈ Finset.Icc 1 M,
          ‖zPairTot j hjm cf F α β n τ‖ ≤
            lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ C_neu * (c_mode n + I_mode n)) := by
        intro n hn
        dsimp only [zPairTot]; rw [dite_eq_left hn]
        calc ‖∑ r : Fin K, χ r cf • ZPert r ⟨n, hn⟩ j hjm cf.s0 cf.lam cf.B (fPairMode j cf F n) (αAp α n) (βAp β n) τ‖
            ≤ ∑ r : Fin K, ‖χ r cf • ZPert r ⟨n, hn⟩ j hjm cf.s0 cf.lam cf.B (fPairMode j cf F n) (αAp α n) (βAp β n) τ‖ :=
              norm_sum_le _ _
          _ ≤ ∑ r : Fin K, χ r cf * (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ C_neu * (c_mode n + I_mode n))) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nn cf hcf r)]
              by_cases hχ0 : χ r cf = 0
              · simp [hχ0]
              · refine mul_le_mul_of_nonneg_left ?_ (hχ_nn cf hcf r)
                have hball := hInBall_of_supp cf hcf r hχ0 ⟨n, hn⟩
                have hbd := (hZ_props r ⟨n, hn⟩ cf.s0 cf.lam cf.B hball j hjm (fPairMode j cf F n)
                  (αAp α n) (βAp β n) _ (hfp_m n hn) (hfp_b n hn)).2.1 τ
                rw [hDQ r, hDse r, hDwt r] at hbd
                simp_rw [hDwt r] at hbd
                have h1 := (div_le_iff₀ (hwt_pos _)).1 hbd
                have hif : (if (D_r r).h ≤ S.sigma ((n : ℝ) / N * (D_r r).lamf) 0 then |αAp α n| + |βAp β n| else 0) ≤ c_mode n := by
                  split_ifs
                  · exact le_rfl
                  · dsimp [c_mode]; positivity
                have h2 : lv.Q ^ C_neu * ((if (D_r r).h ≤ S.sigma ((n : ℝ) / N * (D_r r).lamf) 0 then |αAp α n| + |βAp β n| else 0) +
                      I_mode n) ≤ lv.Q ^ C_neu * (c_mode n + I_mode n) :=
                  mul_le_mul_of_nonneg_left (add_le_add hif le_rfl) (by positivity)
                calc _ ≤ _ := h1
                  _ ≤ lv.Q ^ C_neu * (c_mode n + I_mode n) * lv.omega lamf α₀ (timeI cf.s0 se τ.1) :=
                      mul_le_mul_of_nonneg_right h2 (hwt_pos _).le
                  _ = _ := mul_comm _ _
          _ = (∑ r : Fin K, χ r cf) * (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ C_neu * (c_mode n + I_mode n))) := by
              rw [← Finset.sum_mul]
          _ = lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ C_neu * (c_mode n + I_mode n)) := by
              rw [hχ_sum cf hcf, one_mul]
      have hpair_sq : ∑ n ∈ Finset.Icc 1 M,
            (‖(zPairTot j hjm cf F α β n τ).1‖ ^ 2 + ‖(zPairTot j hjm cf F α β n τ).2‖ ^ 2) ≤
          2 * ∑ n ∈ Finset.Icc 1 M, ‖zPairTot j hjm cf F α β n τ‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have h1 : ‖(zPairTot j hjm cf F α β n τ).1‖ ≤ ‖zPairTot j hjm cf F α β n τ‖ := le_max_left _ _
        have h2 : ‖(zPairTot j hjm cf F α β n τ).2‖ ≤ ‖zPairTot j hjm cf F α β n τ‖ := le_max_right _ _
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
      have hsum_split : √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖zPairTot j hjm cf F α β n τ‖ ^ 2) ≤
          lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu *
            (√(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) + lv.Q ^ 2 * √C_ext * A₁) := by
        have hwtQ_nn : 0 ≤ lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu :=
          mul_nonneg (hwt_pos _).le (by positivity)
        have htri := PassageAux.sqrt_sum_sq_le_add (Finset.Icc 1 M)
          (fun n => ‖zPairTot j hjm cf F α β n τ‖)
          (fun n => lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * c_mode n)
          (fun n => lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * I_mode n)
          (fun _ _ => norm_nonneg _)
          (fun n _ => mul_nonneg hwtQ_nn (by dsimp [c_mode]; positivity))
          (fun n _ => mul_nonneg hwtQ_nn (hI_nn n))
          (fun n hn => (hpair_bd n hn).trans_eq (by ring))
        have hfac : ∀ g : ℕ → ℝ,
            √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * g n) ^ 2) =
              lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, g n ^ 2) := fun g => by
          have hpull : ∑ n ∈ Finset.Icc 1 M, (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * g n) ^ 2 =
              (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu) ^ 2 * ∑ n ∈ Finset.Icc 1 M, g n ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
          rw [hpull, ← mul_assoc, mul_comm (π * (N : ℝ)), mul_assoc, sqrt_mul (sq_nonneg _), sqrt_sq hwtQ_nn]
        rw [sqrt_mul (by positivity)]
        calc √(π * (N : ℝ)) * √(∑ n ∈ Finset.Icc 1 M, ‖zPairTot j hjm cf F α β n τ‖ ^ 2)
            ≤ √(π * (N : ℝ)) * (√(∑ n ∈ Finset.Icc 1 M, (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * c_mode n) ^ 2) +
                √(∑ n ∈ Finset.Icc 1 M, (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * I_mode n) ^ 2)) :=
              mul_le_mul_of_nonneg_left htri (sqrt_nonneg _)
          _ = √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * c_mode n) ^ 2) +
              √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * I_mode n) ^ 2) := by
              rw [mul_add, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
          _ = lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu *
                (√((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, c_mode n ^ 2) +
                 √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, I_mode n ^ 2)) := by
              rw [hfac c_mode, hfac I_mode, ← mul_add]
          _ ≤ lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu *
                (√(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) + lv.Q ^ 2 * √C_ext * A₁) :=
              mul_le_mul_of_nonneg_left (add_le_add hc_sum_le hFp_wint) hwtQ_nn
      have hQ_rpow : lv.Q ^ C_neu * lv.Q ^ (2 : ℕ) = lv.Q ^ (C_neu + 2) := by
        rw [← rpow_natCast lv.Q 2, ← rpow_add hQpos]; norm_num
      have hQ_ge_pow : lv.Q ^ (2 : ℕ) ≤ lv.Q ^ (C_neu + 2) := by
        rw [← rpow_natCast lv.Q 2]; exact rpow_le_rpow_of_exponent_le hQ1 (by push_cast; linarith)
      have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := fun a b ha hb =>
        (sqrt_le_iff).2 ⟨by positivity, by nlinarith [sq_sqrt ha, sq_sqrt hb, sqrt_nonneg a, sqrt_nonneg b]⟩
      calc √((2 * π * (N : ℝ)) * ‖z0Tot j cf F τ‖ ^ 2 +
              (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
                (‖(zPairTot j hjm cf F α β n τ).1‖ ^ 2 + ‖(zPairTot j hjm cf F α β n τ).2‖ ^ 2))
          ≤ √((2 * π * (N : ℝ)) * ‖z0Tot j cf F τ‖ ^ 2) +
            √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
                (‖(zPairTot j hjm cf F α β n τ).1‖ ^ 2 + ‖(zPairTot j hjm cf F α β n τ).2‖ ^ 2)) :=
            hsqrt_add _ _ (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        _ ≤ √(2 * π * (N : ℝ)) * ‖z0Tot j cf F τ‖ +
            √2 * √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖zPairTot j hjm cf F α β n τ‖ ^ 2) := by
            refine add_le_add ?_ ?_
            · rw [sqrt_mul (by positivity), sqrt_sq (norm_nonneg _)]
            · rw [← sqrt_mul two_pos.le]
              refine sqrt_le_sqrt ?_
              have h1 := mul_le_mul_of_nonneg_left hpair_sq (by positivity : (0 : ℝ) ≤ π * N)
              linarith
        _ ≤ lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ 2 * √C_ext * A₁) +
            √2 * (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu *
              (√(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) + lv.Q ^ 2 * √C_ext * A₁)) :=
            add_le_add (hmode0_bd τ) (mul_le_mul_of_nonneg_left hsum_split (sqrt_nonneg 2))
        _ ≤ lv.omega lamf α₀ (timeI cf.s0 se τ.1) *
              ((1 + √2) * lv.Q ^ (C_neu + 2) * √C_ext * A₁ +
                √2 * lv.Q ^ C_neu * √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2))) := by
            have h1 : lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ 2 * √C_ext * A₁) ≤
                lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (lv.Q ^ (C_neu + 2) * √C_ext * A₁) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hQ_ge_pow (sqrt_nonneg _)) hA₁) (hwt_pos _).le
            have h2 : √2 * (lv.omega lamf α₀ (timeI cf.s0 se τ.1) * lv.Q ^ C_neu * (lv.Q ^ 2 * √C_ext * A₁)) =
                lv.omega lamf α₀ (timeI cf.s0 se τ.1) * (√2 * lv.Q ^ (C_neu + 2) * √C_ext * A₁) := by
              rw [← hQ_rpow]; ring
            linarith
    · -- Part B: `(e:alignment)` at `τ = 1` (`s = se`)
      let liftRe := liftReOf j α β
      let liftIm := liftImOf j α β
      have hlift_match : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          liftZ S lamf N Ap α β p = PassageAux.trigSumH1D N M j 0 liftRe liftIm p := by
        intro p hp
        unfold liftZ PassageAux.trigSumH1D
        have h0z : PassageAux.H1D.derivRep S.P.lo S.P.hi j (0 : PassageAux.H1D S.P.lo S.P.hi j) 0 p.2 = 0 := by
          have := PassageAux.H1D.derivRep_smul_pt hlo j 0 (0 : PassageAux.H1D S.P.lo S.P.hi j) (by omega : 1 ≤ j) hp
          simpa using this
        rw [h0z, zero_add, ← Finset.sum_subset (fun n hn => hAp_mem n hn)]
        · refine Finset.sum_congr rfl fun n hn => ?_
          have hκ : 0 < lamf * n / N := (hAp_spec n hn).2.1
          have hΔ : S.Delta (lamf * n / N) 0 < 0 :=
            (critical_iff hS (lamf * n / N) 0 hκ le_rfl).1 ⟨_, _, _, (hAp_spec n hn).1⟩
          have htr := PassageAux.crit_triple_props hS hκ le_rfl hΔ
          have hex := (PassageAux.exists_eigenLiftH1D hS j).choose_spec.2 hκ le_rfl htr.1 htr.2.2.1 htr.2.2.2.1
          have hpt_W := PassageAux.eigenLiftH1D_eq_waveF hS hκ (hAp_spec n hn).1
            (hex.choose_spec.choose_spec.2.2.1 (by omega)) p.2 hp
          have hsub_pt : ∀ u v : PassageAux.H1D S.P.lo S.P.hi j,
              PassageAux.H1D.derivRep S.P.lo S.P.hi j (u - v) 0 p.2 =
                PassageAux.H1D.derivRep S.P.lo S.P.hi j u 0 p.2 -
                PassageAux.H1D.derivRep S.P.lo S.P.hi j v 0 p.2 := fun u v => by
            rw [sub_eq_add_neg, PassageAux.H1D.derivRep_add_pt hlo hlt j u (-v) (by omega) hp,
                show -v = (-1 : ℝ) • v by simp, PassageAux.H1D.derivRep_smul_pt hlo j (-1) v (by omega) hp]; ring
          have hneg_pt : ∀ u : PassageAux.H1D S.P.lo S.P.hi j,
              PassageAux.H1D.derivRep S.P.lo S.P.hi j (-u) 0 p.2 =
                -PassageAux.H1D.derivRep S.P.lo S.P.hi j u 0 p.2 := fun u => by
            rw [show -u = (-1 : ℝ) • u by simp, PassageAux.H1D.derivRep_smul_pt hlo j (-1) u (by omega) hp]; ring
          have hre_pt : PassageAux.H1D.derivRep S.P.lo S.P.hi j (liftRe n) 0 p.2 =
              (S.zOf (lamf * n / N) 0)⁻¹ * (α n * waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0)
                  (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) p.2 -
                β n * waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0)
                  (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) p.2) := by
            dsimp only [liftRe, liftReOf, liftW]; rw [dite_eq_left hn, hsub_pt,
              PassageAux.H1D.derivRep_smul_pt hlo j (α n) _ (by omega) hp,
              PassageAux.H1D.derivRep_smul_pt hlo j (β n) _ (by omega) hp, hpt_W.1, hpt_W.2]; ring
          have him_pt : PassageAux.H1D.derivRep S.P.lo S.P.hi j (liftIm n) 0 p.2 =
              -((S.zOf (lamf * n / N) 0)⁻¹ * (β n * waveFre S (lamf * n / N) (S.zOf (lamf * n / N) 0)
                  (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) p.2 +
                α n * waveFim S (lamf * n / N) (S.zOf (lamf * n / N) 0)
                  (S.qOf (lamf * n / N) 0) (S.pOf (lamf * n / N) 0) p.2)) := by
            dsimp only [liftIm, liftImOf, liftW]; rw [dite_eq_left hn, hneg_pt,
              PassageAux.H1D.derivRep_add_pt hlo hlt j _ _ (by omega) hp,
              PassageAux.H1D.derivRep_smul_pt hlo j (β n) _ (by omega) hp,
              PassageAux.H1D.derivRep_smul_pt hlo j (α n) _ (by omega) hp, hpt_W.1, hpt_W.2]; ring
          rw [hre_pt, him_pt]; ring
        · intro n _ hnot
          dsimp only [liftRe, liftIm, liftReOf, liftImOf]
          rw [dite_eq_right hnot, dite_eq_right hnot, h0z]; ring
      refine ⟨hlift_match, ?_⟩
      -- Modewise alignment bound at `τ₁ := ⟨1, _⟩`
      let τ₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
      have halign_n : ∀ n ∈ Finset.Icc 1 M,
          ‖zPairTot j hjm cf F α β n τ₁ - (liftRe n, liftIm n)‖ ≤
            lv.Q ^ C_neu * I_mode n + (lv.L ^ C_neu / lv.Q) * c_mode n := by
        intro n hn
        have hrew : zPairTot j hjm cf F α β n τ₁ - (liftRe n, liftIm n) =
            ∑ r : Fin K, χ r cf •
              (ZPert r ⟨n, hn⟩ j hjm cf.s0 cf.lam cf.B (fPairMode j cf F n) (αAp α n) (βAp β n) τ₁ -
                (liftRe n, liftIm n)) := by
          dsimp only [zPairTot]; rw [dite_eq_left hn]
          have h1 : (liftRe n, liftIm n) = (∑ r : Fin K, χ r cf) • (liftRe n, liftIm n) := by
            rw [hχ_sum cf hcf, one_smul]
          conv_lhs => rw [h1, Finset.sum_smul]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => (smul_sub _ _ _).symm
        rw [hrew]
        calc ‖∑ r : Fin K, χ r cf • _‖
            ≤ ∑ r : Fin K, ‖χ r cf • (ZPert r ⟨n, hn⟩ j hjm cf.s0 cf.lam cf.B (fPairMode j cf F n) (αAp α n) (βAp β n) τ₁ -
                (liftRe n, liftIm n))‖ := norm_sum_le _ _
          _ ≤ ∑ r : Fin K, χ r cf * (lv.Q ^ C_neu * I_mode n + (lv.L ^ C_neu / lv.Q) * c_mode n) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nn cf hcf r)]
              by_cases hχ0 : χ r cf = 0
              · simp [hχ0]
              · refine mul_le_mul_of_nonneg_left ?_ (hχ_nn cf hcf r)
                have hball := hInBall_of_supp cf hcf r hχ0 ⟨n, hn⟩
                have hZp := hZ_props r ⟨n, hn⟩ cf.s0 cf.lam cf.B hball j hjm (fPairMode j cf F n)
                  (αAp α n) (βAp β n) _ (hfp_m n hn) (hfp_b n hn)
                by_cases hnAp : n ∈ Ap
                · have hκ_eq : (n : ℝ) / N * (D_r r).lamf = lamf * n / N := by rw [hDlamf r]; ring
                  have hsig : (D_r r).h ≤ S.sigma ((n : ℝ) / N * (D_r r).lamf) 0 := by
                    rw [hDh r, hκ_eq]; exact (hAp n hnAp).2
                  have hκ : 0 < lamf * n / N := (hAp_spec n hnAp).2.1
                  have hΔ : S.Delta (lamf * n / N) 0 < 0 :=
                    (critical_iff hS (lamf * n / N) 0 hκ le_rfl).1 ⟨_, _, _, (hAp_spec n hnAp).1⟩
                  have htr := PassageAux.crit_triple_props hS hκ le_rfl hΔ
                  let ex := (PassageAux.exists_eigenLiftH1D hS j).choose_spec.2 hκ le_rfl htr.1 htr.2.2.1 htr.2.2.2.1
                  have hspec := ex.choose_spec.choose_spec
                  have hgs_eq : PassageAux.graphOpSingle hS j (mul_pos (hk_bounds n hn).1 ((D_r r).lamf_pos hS)) 0 =
                      PassageAux.graphOpSingle hS j hκ 0 := by
                    have hgen : ∀ {κ₁ κ₂ : ℝ} (h1 : 0 < κ₁) (h2 : 0 < κ₂), κ₁ = κ₂ →
                        PassageAux.graphOpSingle hS j h1 0 = PassageAux.graphOpSingle hS j h2 0 := by
                      rintro κ₁ _ h1 h2 rfl; rfl
                    exact hgen _ _ hκ_eq
                  have hal := (hZp.2.2 hsig).2.2 ex.choose ex.choose_spec.choose
                    (by rw [hgs_eq, hκ_eq]; exact hspec.2.2.2.1)
                    (by rw [hgs_eq, hκ_eq]; exact hspec.2.2.2.2.1)
                    (by rw [hκ_eq]; exact hspec.2.2.2.2.2.1)
                    hspec.2.2.2.2.2.2.1
                    hspec.2.2.2.2.2.2.2.1
                    (by rw [hκ_eq]; exact hspec.2.2.2.2.2.2.2.2.1)
                  rw [hDQ r, hDL r, hDse r] at hal
                  simp_rw [hDwt r] at hal
                  have hlift_eq : (liftRe n, liftIm n) =
                      (αAp α n • ex.choose - βAp β n • ex.choose_spec.choose,
                       -(βAp β n • ex.choose + αAp α n • ex.choose_spec.choose)) := by
                    dsimp only [liftRe, liftIm, liftReOf, liftImOf, liftW, αAp, βAp]
                    rw [dite_eq_left hnAp, dite_eq_left hnAp, ite_eq_left hnAp, ite_eq_left hnAp]
                  rw [hlift_eq]; exact hal
                · -- `n ∉ Ap`: `αAp = βAp = 0`, `liftRe = liftIm = 0`, use weighted bound at `τ₁` (`wt se = 1`)!
                  have hlift0 : (liftRe n, liftIm n) = 0 := by
                    dsimp only [liftRe, liftIm, liftReOf, liftImOf]; rw [dite_eq_right hnAp, dite_eq_right hnAp]; rfl
                  have hbd := hZp.2.1 τ₁
                  have ht1 : PassageAux.histTimeI cf.s0 se (1 : ℝ) = se := by unfold PassageAux.histTimeI; ring
                  rw [hDQ r, hDse r, hDwt r, ht1, hwt_se, div_one] at hbd
                  simp_rw [hDwt r] at hbd
                  have h0a : αAp α n = 0 := by dsimp [αAp]; rw [ite_eq_right hnAp]
                  have h0b : βAp β n = 0 := by dsimp [βAp]; rw [ite_eq_right hnAp]
                  rw [hlift0, sub_zero]
                  have hif0 : (if (D_r r).h ≤ S.sigma ((n : ℝ) / N * (D_r r).lamf) 0 then |αAp α n| + |βAp β n| else 0) = 0 := by
                    rw [h0a, h0b]; simp
                  rw [hif0, zero_add] at hbd
                  have hnn : 0 ≤ (lv.L ^ C_neu / lv.Q) * c_mode n := by dsimp [c_mode]; positivity
                  linarith
          _ = lv.Q ^ C_neu * I_mode n + (lv.L ^ C_neu / lv.Q) * c_mode n := by
              rw [← Finset.sum_mul, hχ_sum cf hcf, one_mul]
      have hpair_sq : ∑ n ∈ Finset.Icc 1 M,
            (‖(zPairTot j hjm cf F α β n τ₁).1 - liftRe n‖ ^ 2 +
             ‖(zPairTot j hjm cf F α β n τ₁).2 - liftIm n‖ ^ 2) ≤
          2 * ∑ n ∈ Finset.Icc 1 M, ‖zPairTot j hjm cf F α β n τ₁ - (liftRe n, liftIm n)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have h1 : ‖(zPairTot j hjm cf F α β n τ₁).1 - liftRe n‖ ≤ ‖zPairTot j hjm cf F α β n τ₁ - (liftRe n, liftIm n)‖ := le_max_left _ _
        have h2 : ‖(zPairTot j hjm cf F α β n τ₁).2 - liftIm n‖ ≤ ‖zPairTot j hjm cf F α β n τ₁ - (liftRe n, liftIm n)‖ := le_max_right _ _
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
      have hsum_split : √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
            ‖zPairTot j hjm cf F α β n τ₁ - (liftRe n, liftIm n)‖ ^ 2) ≤
          lv.Q ^ (C_neu + 2) * √C_ext * A₁ +
            (lv.L ^ C_neu / lv.Q) * √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) := by
        have htri := PassageAux.sqrt_sum_sq_le_add (Finset.Icc 1 M)
          (fun n => ‖zPairTot j hjm cf F α β n τ₁ - (liftRe n, liftIm n)‖)
          (fun n => lv.Q ^ C_neu * I_mode n)
          (fun n => (lv.L ^ C_neu / lv.Q) * c_mode n)
          (fun _ _ => norm_nonneg _)
          (fun n _ => mul_nonneg (by positivity) (hI_nn n))
          (fun n _ => by dsimp [c_mode]; positivity)
          halign_n
        have hfac : ∀ (a : ℝ) (g : ℕ → ℝ), 0 ≤ a →
            √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (a * g n) ^ 2) =
              a * √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, g n ^ 2) := fun a g ha => by
          have hpull : ∑ n ∈ Finset.Icc 1 M, (a * g n) ^ 2 = a ^ 2 * ∑ n ∈ Finset.Icc 1 M, g n ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
          rw [hpull, ← mul_assoc, mul_comm (π * (N : ℝ)), mul_assoc, sqrt_mul (sq_nonneg a), sqrt_sq ha]
        have hQ_rpow : lv.Q ^ C_neu * lv.Q ^ (2 : ℕ) = lv.Q ^ (C_neu + 2) := by
          rw [← rpow_natCast lv.Q 2, ← rpow_add hQpos]; norm_num
        rw [sqrt_mul (by positivity)]
        calc √(π * (N : ℝ)) * √(∑ n ∈ Finset.Icc 1 M, ‖zPairTot j hjm cf F α β n τ₁ - (liftRe n, liftIm n)‖ ^ 2)
            ≤ √(π * (N : ℝ)) * (√(∑ n ∈ Finset.Icc 1 M, (lv.Q ^ C_neu * I_mode n) ^ 2) +
                √(∑ n ∈ Finset.Icc 1 M, ((lv.L ^ C_neu / lv.Q) * c_mode n) ^ 2)) :=
              mul_le_mul_of_nonneg_left htri (sqrt_nonneg _)
          _ = lv.Q ^ C_neu * √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, I_mode n ^ 2) +
              (lv.L ^ C_neu / lv.Q) * √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, c_mode n ^ 2) := by
              rw [mul_add, ← sqrt_mul (by positivity), ← sqrt_mul (by positivity),
                  hfac _ I_mode (by positivity), hfac _ c_mode (by positivity)]
          _ ≤ lv.Q ^ C_neu * (lv.Q ^ 2 * √C_ext * A₁) +
              (lv.L ^ C_neu / lv.Q) * √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) :=
              add_le_add (mul_le_mul_of_nonneg_left hFp_wint (by positivity))
                (mul_le_mul_of_nonneg_left hc_sum_le (by positivity))
          _ = lv.Q ^ (C_neu + 2) * √C_ext * A₁ +
              (lv.L ^ C_neu / lv.Q) * √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) := by
              rw [← hQ_rpow]; ring
      have hm0_1 : √(2 * π * (N : ℝ)) * ‖z0Tot j cf F τ₁‖ ≤ lv.Q ^ (C_neu + 2) * √C_ext * A₁ := by
        have h1 := hmode0_bd τ₁
        have ht1 : timeI cf.s0 se (1 : ℝ) = se := by unfold timeI; ring
        rw [ht1, hwt_se, one_mul] at h1
        have hQ_ge_pow : lv.Q ^ (2 : ℕ) ≤ lv.Q ^ (C_neu + 2) := by
          rw [← rpow_natCast lv.Q 2]; exact rpow_le_rpow_of_exponent_le hQ1 (by push_cast; linarith)
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_ge_pow (sqrt_nonneg _)) hA₁)
      have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := fun a b ha hb =>
        (sqrt_le_iff).2 ⟨by positivity, by nlinarith [sq_sqrt ha, sq_sqrt hb, sqrt_nonneg a, sqrt_nonneg b]⟩
      calc √((2 * π * (N : ℝ)) * ‖z0Tot j cf F τ₁‖ ^ 2 +
              (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
                (‖(zPairTot j hjm cf F α β n τ₁).1 - liftRe n‖ ^ 2 +
                 ‖(zPairTot j hjm cf F α β n τ₁).2 - liftIm n‖ ^ 2))
          ≤ √((2 * π * (N : ℝ)) * ‖z0Tot j cf F τ₁‖ ^ 2) +
            √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
                (‖(zPairTot j hjm cf F α β n τ₁).1 - liftRe n‖ ^ 2 +
                 ‖(zPairTot j hjm cf F α β n τ₁).2 - liftIm n‖ ^ 2)) :=
            hsqrt_add _ _ (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
        _ ≤ √(2 * π * (N : ℝ)) * ‖z0Tot j cf F τ₁‖ +
            √2 * √((π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M, ‖zPairTot j hjm cf F α β n τ₁ - (liftRe n, liftIm n)‖ ^ 2) := by
            refine add_le_add ?_ ?_
            · rw [sqrt_mul (by positivity), sqrt_sq (norm_nonneg _)]
            · rw [← sqrt_mul two_pos.le]
              refine sqrt_le_sqrt ?_
              have h1 := mul_le_mul_of_nonneg_left hpair_sq (by positivity : (0 : ℝ) ≤ π * N)
              linarith
        _ ≤ lv.Q ^ (C_neu + 2) * √C_ext * A₁ +
            √2 * (lv.Q ^ (C_neu + 2) * √C_ext * A₁ +
              (lv.L ^ C_neu / lv.Q) * √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2))) :=
            add_le_add hm0_1 (mul_le_mul_of_nonneg_left hsum_split (sqrt_nonneg 2))
        _ = (1 + √2) * lv.Q ^ (C_neu + 2) * √C_ext * A₁ +
            √2 * (lv.L ^ C_neu / lv.Q) * √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) := by ring
  -- Now verify all obligations of `SQG.earlylow` for `Sol`!
  refine ⟨Sol, ?_, ?_⟩
  · -- Part 1: Properties for each `cf ∈ 𝒦`
    intro cf hcf F F' α β α' β' hF hF' hLow
    have hs0e : cf.s0 < se := (h𝒦_s0 cf hcf).1
    obtain ⟨A_F, hAF_whm⟩ := hF.bdd
    obtain ⟨A_F', hAF'_whm⟩ := hF'.bdd
    have hAF_abs : WHmLe (N : ℝ) S.P 2 (Icc cf.s0 se) (lv.omega lamf α₀) F |A_F| := fun s hs => by
      have h1 := hmLe_abs_bound (hAF_whm s hs)
      rwa [abs_mul, abs_of_pos (hwt_pos s)] at h1
    have hAF'_abs : WHmLe (N : ℝ) S.P 2 (Icc cf.s0 se) (lv.omega lamf α₀) F' |A_F'| := fun s hs => by
      have h1 := hmLe_abs_bound (hAF'_whm s hs)
      rwa [abs_mul, abs_of_pos (hwt_pos s)] at h1
    have hHmF2 : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P 2 (F (timeI cf.s0 se τ)) |A_F| := fun τ hτ =>
      hmLe_mono_bound (mul_nonneg (abs_nonneg _) (hwt_pos _).le)
        (mul_le_of_le_one_right (abs_nonneg _) (hwt_le1 _ (PassageAux.histTimeI_mapsTo_Icc hs0e.le hτ).2))
        (hAF_abs _ (PassageAux.histTimeI_mapsTo_Icc hs0e.le hτ))
    have hHmF'2 : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P 2 (F' (timeI cf.s0 se τ)) |A_F'| := fun τ hτ =>
      hmLe_mono_bound (mul_nonneg (abs_nonneg _) (hwt_pos _).le)
        (mul_le_of_le_one_right (abs_nonneg _) (hwt_le1 _ (PassageAux.histTimeI_mapsTo_Icc hs0e.le hτ).2))
        (hAF'_abs _ (PassageAux.histTimeI_mapsTo_Icc hs0e.le hτ))
    obtain ⟨hf0_m, hf0_b, hfp_m, hfp_b, hf_pt⟩ :=
      src_extract_modes_meas_bdd (M := M) hS hN (by omega : 1 ≤ 2) hs0e (abs_nonneg A_F) hCext_pos
        (hExt_all 2 (by omega) hm'_ge2 hN) hF.cont hF.meas hHmF2
    obtain ⟨hf'0_m, hf'0_b, hfp'_m, hfp'_b, hf'_pt⟩ :=
      src_extract_modes_meas_bdd (M := M) hS hN (by omega : 1 ≤ 2) hs0e (abs_nonneg A_F') hCext_pos
        (hExt_all 2 (by omega) hm'_ge2 hN) hF'.cont hF'.meas hHmF'2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1a. Linearity on `p.2 ∈ S.P.E`
      intro t s hs p hp
      have hf0_lin : ∀ u ∈ Icc (0 : ℝ) 1,
          f0Mode 2 cf (fun σ q => F σ q + t * F' σ q) u = f0Mode 2 cf F u + t • f0Mode 2 cf F' u := fun u hu => by
        have hraw : ∀ y ∈ S.P.E,
            PassageAux.fMode0Raw N (fun q => F (timeI cf.s0 se u) q + t * F' (timeI cf.s0 se u) q) y =
              PassageAux.fMode0Raw N (F (timeI cf.s0 se u)) y +
                t * PassageAux.fMode0Raw N (F' (timeI cf.s0 se u)) y := fun y hy => by
          have hs_mem := PassageAux.histTimeI_mapsTo_Icc hs0e.le hu
          have hc1 : Continuous (fun x => F (timeI cf.s0 se u) (x, y)) :=
            (hF.cont _ hs_mem).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩
          have hc2 : Continuous (fun x => F' (timeI cf.s0 se u) (x, y)) :=
            (hF'.cont _ hs_mem).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩
          unfold PassageAux.fMode0Raw
          rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) ((hc2.const_mul t).intervalIntegrable _ _),
              intervalIntegral.integral_const_mul]; ring
        refine PassageAux.extractH1D_eq_unique hlo hlt fun y hy => ?_
        rw [hraw y hy, PassageAux.H1D.derivRep_add_pt hlo hlt 2 _ _ (by omega) hy,
            PassageAux.H1D.derivRep_smul_pt hlo 2 t _ (by omega) hy, (hf_pt u hu y hy).1, (hf'_pt u hu y hy).1]
      have hfp_lin : ∀ n ∈ Finset.Icc 1 M, ∀ u ∈ Icc (0 : ℝ) 1,
          fPairMode 2 cf (fun σ q => F σ q + t * F' σ q) n u =
            fPairMode 2 cf F n u + t • fPairMode 2 cf F' n u := fun n hn u hu => by
        have hs_mem := PassageAux.histTimeI_mapsTo_Icc hs0e.le hu
        refine Prod.ext ?_ ?_
        · refine PassageAux.extractH1D_eq_unique hlo hlt fun y hy => ?_
          have hc1 : Continuous (fun x => F (timeI cf.s0 se u) (x, y) * cos ((n : ℝ) * x / N)) :=
            ((hF.cont _ hs_mem).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩).mul (by fun_prop)
          have hc2 : Continuous (fun x => F' (timeI cf.s0 se u) (x, y) * cos ((n : ℝ) * x / N)) :=
            ((hF'.cont _ hs_mem).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩).mul (by fun_prop)
          have hraw : PassageAux.fModeCosRaw N n (fun q => F (timeI cf.s0 se u) q + t * F' (timeI cf.s0 se u) q) y =
              PassageAux.fModeCosRaw N n (F (timeI cf.s0 se u)) y +
                t * PassageAux.fModeCosRaw N n (F' (timeI cf.s0 se u)) y := by
            unfold PassageAux.fModeCosRaw
            have hrew : (fun x => (F (timeI cf.s0 se u) (x, y) + t * F' (timeI cf.s0 se u) (x, y)) * cos ((n : ℝ) * x / N)) =
                fun x => F (timeI cf.s0 se u) (x, y) * cos ((n : ℝ) * x / N) +
                  t * (F' (timeI cf.s0 se u) (x, y) * cos ((n : ℝ) * x / N)) := by funext x; ring
            rw [hrew, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) ((hc2.const_mul t).intervalIntegrable _ _),
                intervalIntegral.integral_const_mul]; ring
          change PassageAux.H1D.derivRep S.P.lo S.P.hi 2
            ((fPairMode 2 cf F n u).1 + t • (fPairMode 2 cf F' n u).1) 0 y = _
          rw [hraw, PassageAux.H1D.derivRep_add_pt hlo hlt 2 _ _ (by omega : 1 ≤ 2) hy,
              PassageAux.H1D.derivRep_smul_pt hlo 2 t _ (by omega : 1 ≤ 2) hy, ((hf_pt u hu y hy).2 n hn).1, ((hf'_pt u hu y hy).2 n hn).1]
        · refine PassageAux.extractH1D_eq_unique hlo hlt fun y hy => ?_
          have hc1 : Continuous (fun x => F (timeI cf.s0 se u) (x, y) * sin ((n : ℝ) * x / N)) :=
            ((hF.cont _ hs_mem).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩).mul (by fun_prop)
          have hc2 : Continuous (fun x => F' (timeI cf.s0 se u) (x, y) * sin ((n : ℝ) * x / N)) :=
            ((hF'.cont _ hs_mem).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩).mul (by fun_prop)
          have hraw : PassageAux.fModeSinRaw N n (fun q => F (timeI cf.s0 se u) q + t * F' (timeI cf.s0 se u) q) y =
              PassageAux.fModeSinRaw N n (F (timeI cf.s0 se u)) y +
                t * PassageAux.fModeSinRaw N n (F' (timeI cf.s0 se u)) y := by
            unfold PassageAux.fModeSinRaw
            have hrew : (fun x => (F (timeI cf.s0 se u) (x, y) + t * F' (timeI cf.s0 se u) (x, y)) * sin ((n : ℝ) * x / N)) =
                fun x => F (timeI cf.s0 se u) (x, y) * sin ((n : ℝ) * x / N) +
                  t * (F' (timeI cf.s0 se u) (x, y) * sin ((n : ℝ) * x / N)) := by funext x; ring
            rw [hrew, intervalIntegral.integral_add (hc1.intervalIntegrable _ _) ((hc2.const_mul t).intervalIntegrable _ _),
                intervalIntegral.integral_const_mul]; ring
          change PassageAux.H1D.derivRep S.P.lo S.P.hi 2
            ((fPairMode 2 cf F n u).2 + t • (fPairMode 2 cf F' n u).2) 0 y = _
          rw [hraw, PassageAux.H1D.derivRep_add_pt hlo hlt 2 _ _ (by omega : 1 ≤ 2) hy,
              PassageAux.H1D.derivRep_smul_pt hlo 2 t _ (by omega : 1 ≤ 2) hy, ((hf_pt u hu y hy).2 n hn).2, ((hf'_pt u hu y hy).2 n hn).2]
      have hz0_lin : z0Tot 2 cf (fun σ q => F σ q + t * F' σ q) (tauOf cf s) =
          z0Tot 2 cf F (tauOf cf s) + t • z0Tot 2 cf F' (tauOf cf s) := by
        have hm0 := PassageAux.modeZeroRescaled_props hlo hlt hs0e hwt_cont.continuousOn
          (fun σ _ => hwt_pos σ) (hwt_mono.monotoneOn _)
        have hlin := hm0.1 2 (f0Mode 2 cf F) (f0Mode 2 cf F') t _ _ hf0_m hf0_b hf'0_m hf'0_b (tauOf cf s)
        have hsum_m : AEStronglyMeasurable (f0Mode 2 cf (fun σ q => F σ q + t * F' σ q)) (volume.restrict (Icc (0 : ℝ) 1)) := by
          refine (hf0_m.add (hf'0_m.const_smul t)).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu; exact (hf0_lin u hu).symm
        have hsum_b : ∀ u ∈ Icc (0 : ℝ) 1, ‖f0Mode 2 cf (fun σ q => F σ q + t * F' σ q) u‖ ≤
            √(C_ext / (2 * π * N)) * |A_F| + |t| * (√(C_ext / (2 * π * N)) * |A_F'|) := fun u hu => by
          rw [hf0_lin u hu]
          refine (norm_add_le _ _).trans (add_le_add (hf0_b u hu) ?_)
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hf'0_b u hu) (abs_nonneg t)
        have hlin_m : AEStronglyMeasurable (fun u => f0Mode 2 cf F u + t • f0Mode 2 cf F' u) (volume.restrict (Icc (0 : ℝ) 1)) :=
          hf0_m.add (hf'0_m.const_smul t)
        have hlin_b : ∀ u ∈ Icc (0 : ℝ) 1, ‖f0Mode 2 cf F u + t • f0Mode 2 cf F' u‖ ≤
            √(C_ext / (2 * π * N)) * |A_F| + |t| * (√(C_ext / (2 * π * N)) * |A_F'|) := fun u hu => by
          rw [← hf0_lin u hu]; exact hsum_b u hu
        dsimp only [z0Tot] at hlin ⊢
        rw [← hlin, PassageAux.modeZeroRescaled_apply 2 cf.s0 se hsum_m hsum_b,
            PassageAux.modeZeroRescaled_apply 2 cf.s0 se hlin_m hlin_b]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le (tauOf cf s).2.1] at hu
        rw [hf0_lin u ⟨hu.1, hu.2.trans (tauOf cf s).2.2⟩]
      have hzp_lin : ∀ n ∈ Finset.Icc 1 M,
          zPairTot 2 hm'_ge2 cf (fun σ q => F σ q + t * F' σ q) (fun k => α k + t * α' k) (fun k => β k + t * β' k) n (tauOf cf s) =
            zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s) + t • zPairTot 2 hm'_ge2 cf F' α' β' n (tauOf cf s) := by
        intro n hn
        dsimp only [zPairTot]
        rw [dite_eq_left hn, dite_eq_left hn, dite_eq_left hn, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hχ0 : χ r cf = 0
        · simp [hχ0]
        · have hball := hInBall_of_supp cf hcf r hχ0 ⟨n, hn⟩
          have hα_lin : αAp (fun k => α k + t * α' k) n = αAp α n + t * αAp α' n := by
            dsimp [αAp]; split_ifs <;> ring
          have hβ_lin : βAp (fun k => β k + t * β' k) n = βAp β n + t * βAp β' n := by
            dsimp [βAp]; split_ifs <;> ring
          have hlin_r := hZ_lin r ⟨n, hn⟩ cf.s0 cf.lam cf.B hball 2 hm'_ge2
            (fPairMode 2 cf F n) (fPairMode 2 cf F' n) (αAp α n) (αAp α' n) (βAp β n) (βAp β' n) t _ _
            (hfp_m n hn) (hfp_b n hn) (hfp'_m n hn) (hfp'_b n hn) (tauOf cf s)
          obtain ⟨C_ct, _, hct⟩ := hZ_cont_ex r ⟨n, hn⟩
          have hsum_m : AEStronglyMeasurable (fPairMode 2 cf (fun σ q => F σ q + t * F' σ q) n) (volume.restrict (Icc (0 : ℝ) 1)) := by
            refine ((hfp_m n hn).add ((hfp'_m n hn).const_smul t)).congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu; exact (hfp_lin n hn u hu).symm
          have hsum_b : ∀ u ∈ Icc (0 : ℝ) 1, ‖fPairMode 2 cf (fun σ q => F σ q + t * F' σ q) n u‖ ≤
              √(C_ext / (π * N)) * |A_F| + |t| * (√(C_ext / (π * N)) * |A_F'|) := fun u hu => by
            rw [hfp_lin n hn u hu]
            refine (norm_add_le _ _).trans (add_le_add (hfp_b n hn u hu) ?_)
            rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hfp'_b n hn u hu) (abs_nonneg t)
          have hlin_m : AEStronglyMeasurable (fun u => fPairMode 2 cf F n u + t • fPairMode 2 cf F' n u)
              (volume.restrict (Icc (0 : ℝ) 1)) := (hfp_m n hn).add ((hfp'_m n hn).const_smul t)
          have hlin_b : ∀ u ∈ Icc (0 : ℝ) 1, ‖fPairMode 2 cf F n u + t • fPairMode 2 cf F' n u‖ ≤
              √(C_ext / (π * N)) * |A_F| + |t| * (√(C_ext / (π * N)) * |A_F'|) := fun u hu => by
            rw [← hfp_lin n hn u hu]; exact hsum_b u hu
          have hdiff0 := hct 2 hm'_ge2 cf.s0 cf.s0 cf.lam cf.lam cf.B cf.B hball hball
            (fPairMode 2 cf (fun σ q => F σ q + t * F' σ q) n) (fun u => fPairMode 2 cf F n u + t • fPairMode 2 cf F' n u)
            (αAp α n + t * αAp α' n) (αAp α n + t * αAp α' n) (βAp β n + t * βAp β' n) (βAp β n + t * βAp β' n)
            _ _ 0 0 0 hsum_m hsum_b hlin_m hlin_b (by positivity) le_rfl le_rfl le_rfl
            (fun _ _ => by simp) (fun _ _ => by simp) (fun u hu => by rw [hfp_lin n hn u hu, sub_self, norm_zero])
          simp only [sub_self, abs_zero, add_zero, zero_mul, mul_zero] at hdiff0
          have heq_f : ZPert r ⟨n, hn⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf (fun σ q => F σ q + t * F' σ q) n)
                (αAp α n + t * αAp α' n) (βAp β n + t * βAp β' n) (tauOf cf s) =
              ZPert r ⟨n, hn⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fun u => fPairMode 2 cf F n u + t • fPairMode 2 cf F' n u)
                (αAp α n + t * αAp α' n) (βAp β n + t * βAp β' n) (tauOf cf s) :=
            congrArg (fun g => g (tauOf cf s)) (sub_eq_zero.1 (norm_le_zero_iff.1 hdiff0))
          rw [hα_lin, hβ_lin, heq_f, hlin_r, smul_add, smul_comm]
      dsimp only [Sol]; unfold PassageAux.trigSumH1D
      rw [hz0_lin, PassageAux.H1D.derivRep_add_pt hlo hlt 2 _ _ (by omega) hp,
          PassageAux.H1D.derivRep_smul_pt hlo 2 t _ (by omega) hp]
      have hsum_lin : ∑ n ∈ Finset.Icc 1 M,
            (PassageAux.H1D.derivRep S.P.lo S.P.hi 2
                (zPairTot 2 hm'_ge2 cf (fun σ q => F σ q + t * F' σ q) (fun k => α k + t * α' k) (fun k => β k + t * β' k) n (tauOf cf s)).1 0 p.2 *
              cos ((n : ℝ) * p.1 / N) +
             PassageAux.H1D.derivRep S.P.lo S.P.hi 2
                (zPairTot 2 hm'_ge2 cf (fun σ q => F σ q + t * F' σ q) (fun k => α k + t * α' k) (fun k => β k + t * β' k) n (tauOf cf s)).2 0 p.2 *
              sin ((n : ℝ) * p.1 / N)) =
          (∑ n ∈ Finset.Icc 1 M,
            (PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).1 0 p.2 * cos ((n : ℝ) * p.1 / N) +
             PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).2 0 p.2 * sin ((n : ℝ) * p.1 / N))) +
          t * (∑ n ∈ Finset.Icc 1 M,
            (PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F' α' β' n (tauOf cf s)).1 0 p.2 * cos ((n : ℝ) * p.1 / N) +
             PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F' α' β' n (tauOf cf s)).2 0 p.2 * sin ((n : ℝ) * p.1 / N))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [hzp_lin n hn]
        change PassageAux.H1D.derivRep S.P.lo S.P.hi 2
            ((zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).1 + t • (zPairTot 2 hm'_ge2 cf F' α' β' n (tauOf cf s)).1) 0 p.2 *
              cos ((n : ℝ) * p.1 / N) +
            PassageAux.H1D.derivRep S.P.lo S.P.hi 2
            ((zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).2 + t • (zPairTot 2 hm'_ge2 cf F' α' β' n (tauOf cf s)).2) 0 p.2 *
              sin ((n : ℝ) * p.1 / N) = _
        rw [PassageAux.H1D.derivRep_add_pt hlo hlt 2 _ _ (by omega) hp,
            PassageAux.H1D.derivRep_smul_pt hlo 2 t _ (by omega) hp,
            PassageAux.H1D.derivRep_add_pt hlo hlt 2 _ _ (by omega) hp,
            PassageAux.H1D.derivRep_smul_pt hlo 2 t _ (by omega) hp]
        ring
      rw [hsum_lin]; ring
    · -- 1b. `Src N S.P 2 (Icc cf.s0 se) (lv.omega lamf α₀) (Sol cf F α β)`
      refine ⟨fun s _ => PassageAux.trigSumH1D_perX hN 2 _ _ _,
              fun s _ => PassageAux.trigSumH1D_continuousOn hS.strip (by omega) _ _ _, ?_, ?_⟩
      · -- `meas`: continuous in `s` for fixed `p` (`p.2 ∈ S.P.E`), hence `AEStronglyMeasurable`!
        intro p hp
        have htau_c : Continuous (tauOf cf) :=
          continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)
        have hev := (PassageAux.H1D.evalCLM hlo hlt 2 0 (by omega) p.2 hp).continuous
        have hc0 : Continuous (fun s => PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (z0Tot 2 cf F (tauOf cf s)) 0 p.2) :=
          hev.comp ((PassageAux.modeZeroRescaled 2 cf.s0 se (f0Mode 2 cf F)).continuous.comp htau_c)
        have hcsum_gen : ∀ {ι : Type} {E : Type} [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
            (s_fin : Finset ι) (g : ι → ℝ → E), (∀ i ∈ s_fin, Continuous (g i)) →
            Continuous (fun s => ∑ i ∈ s_fin, g i s) := by
          intro ι E _ _ _ s_fin g hg
          induction s_fin using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s' ha ih =>
            have h1 : (fun s => ∑ i ∈ insert a s', g i s) = fun s => g a s + ∑ i ∈ s', g i s := by
              funext s; exact Finset.sum_insert ha
            rw [h1]
            exact (hg a (Finset.mem_insert_self a s')).add (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
        have hcsum : Continuous (fun s => ∑ n ∈ Finset.Icc 1 M,
            (PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).1 0 p.2 *
              cos ((n : ℝ) * p.1 / N) +
             PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).2 0 p.2 *
              sin ((n : ℝ) * p.1 / N))) := by
          refine hcsum_gen (Finset.Icc 1 M) _ fun n hnI => ?_
          have hzp_c : Continuous (fun s => zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)) := by
            have hdef : (fun s => zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)) =
                fun s => ∑ r : Fin K, χ r cf •
                  ZPert r ⟨n, hnI⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (αAp α n) (βAp β n) (tauOf cf s) := by
              funext s; dsimp only [zPairTot]; rw [dite_eq_left hnI]
            rw [hdef]
            exact hcsum_gen Finset.univ _ fun r _ =>
              ((ZPert r ⟨n, hnI⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (αAp α n) (βAp β n)).continuous.comp htau_c).const_smul (χ r cf)
          exact ((hev.comp (continuous_fst.comp hzp_c)).mul_const _).add
            ((hev.comp (continuous_snd.comp hzp_c)).mul_const _)
        exact (hc0.add hcsum).aestronglyMeasurable
      · -- `bdd`: directly from `hEarly_core` at `j = 2`!
        obtain ⟨hE2, _⟩ := hEarly_core hcf le_rfl hm'_ge2 (abs_nonneg A_F) hF.cont hF.meas hAF_abs
        set B_src : ℝ := C_syn * ((1 + √2) * lv.Q ^ (C_neu + 2) * √C_ext * |A_F| +
          √2 * lv.Q ^ C_neu * √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)))
        refine ⟨B_src, fun s hs => ?_⟩
        have hτ_mem : (s - cf.s0) / (se - cf.s0) ∈ Icc (0 : ℝ) 1 := PassageAux.histTimeI_inv_mapsTo_Icc hs0e hs
        have ht_eq : timeI cf.s0 se (tauOf cf s).1 = s := by
          dsimp only [tauOf]
          rw [show (Set.projIcc (0 : ℝ) 1 zero_le_one ((s - cf.s0) / (se - cf.s0)) : ℝ) = (s - cf.s0) / (se - cf.s0)
            from congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hτ_mem)]
          exact PassageAux.histTimeI_right_inv hs0e s
        have hsyn := hSyn_all 2 (by omega) hm'_ge2 hN le_rfl
          (z0Tot 2 cf F (tauOf cf s))
          (fun n => (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).1)
          (fun n => (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).2)
        have hbd := hE2 (tauOf cf s)
        rw [ht_eq] at hbd
        exact hmLe_mono_bound (by positivity)
          ((mul_le_mul_of_nonneg_left hbd hCsyn_pos.le).trans_eq (by dsimp [B_src]; ring)) hsyn
    · -- 1c. `LowFreq N S.P (Sol cf F α β s)`
      intro s _ n hn y _
      exact PassageAux.trigSumH1D_high_modes_zero hN 2 _ _ _ hn y
    · -- 1d. `MildSol S.P (Icc cf.s0 se) (flatL + F) (Sol cf F α β)`
      have hlam_pos : ∀ s ∈ Icc cf.s0 se, 0 < cf.lam s := fun s hs =>
        (coeffs_ok_lam_ge_and_bdd hcr hL1 hOK hlamf_pos (h𝒦_ok cf hcf) hs0e hse_le0).2.1 s
          ⟨hs.1, hs.2.trans hse_le0⟩ |>.2.1
      -- Per-mode mild ODEs at `j = 2` for `z0Tot` and `zPairTot`
      have hm0_H1D := (PassageAux.modeZeroRescaled_props hlo hlt hs0e hwt_cont.continuousOn
        (fun s _ => hwt_pos s) (hwt_mono.monotoneOn _)).2.2 2 (f0Mode 2 cf F) _ hf0_m hf0_b
      have hmild0 := PassageAux.modeZero_mild_to_pointwise hlo hlt (by omega : 1 ≤ 2) hm0_H1D.1
      have hmild_pair : ∀ n ∈ Finset.Icc 1 M,
          let k := (n : ℝ) / N
          let F_s := fun σ => fPairMode 2 cf F n ((σ - cf.s0) / (se - cf.s0))
          let z_s := fun σ => zPairTot 2 hm'_ge2 cf F α β n (tauOf cf σ)
          ∀ s₁ ∈ Icc cf.s0 se, ∀ s₂ ∈ Icc cf.s0 se,
            IntervalIntegrable (fun σ => (if h : 0 < k * cf.lam σ then PassageAux.graphOpPair hS 2 h (cf.B σ) else 0) (z_s σ) + F_s σ) volume s₁ s₂ ∧
            z_s s₂ - z_s s₁ = ∫ σ in s₁..s₂,
              ((if h : 0 < k * cf.lam σ then PassageAux.graphOpPair hS 2 h (cf.B σ) else 0) (z_s σ) + F_s σ) := by
        intro n hn k F_s z_s s₁ hs₁ s₂ hs₂
        have hzs_eq : ∀ σ, z_s σ = ∑ r : Fin K, χ r cf •
            ZPert r ⟨n, hn⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (αAp α n) (βAp β n) (tauOf cf σ) := fun σ => by
          dsimp only [z_s, zPairTot]; rw [dite_eq_left hn]
        have hr_mild : ∀ r : Fin K,
            let zr := fun σ => ZPert r ⟨n, hn⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (αAp α n) (βAp β n) (tauOf cf σ)
            IntervalIntegrable (fun σ => χ r cf • ((if h : 0 < k * cf.lam σ then PassageAux.graphOpPair hS 2 h (cf.B σ) else 0) (zr σ) + F_s σ)) volume s₁ s₂ ∧
            χ r cf • zr s₂ - χ r cf • zr s₁ =
              ∫ σ in s₁..s₂, χ r cf • ((if h : 0 < k * cf.lam σ then PassageAux.graphOpPair hS 2 h (cf.B σ) else 0) (zr σ) + F_s σ) := by
          intro r zr
          by_cases hχ0 : χ r cf = 0
          · simp [hχ0, intervalIntegrable_const]
          · have hball := hInBall_of_supp cf hcf r hχ0 ⟨n, hn⟩
            have hm := (hZ_props r ⟨n, hn⟩ cf.s0 cf.lam cf.B hball 2 hm'_ge2 (fPairMode 2 cf F n)
              (αAp α n) (βAp β n) _ (hfp_m n hn) (hfp_b n hn)).1 s₁ (by rw [hDse r]; exact hs₁) s₂ (by rw [hDse r]; exact hs₂)
            rw [hDse r] at hm
            refine ⟨hm.1.smul (χ r cf), ?_⟩
            rw [← smul_sub, hm.2, intervalIntegral.integral_smul]
        have htot_eq : ∀ σ,
            (if h : 0 < k * cf.lam σ then PassageAux.graphOpPair hS 2 h (cf.B σ) else 0) (z_s σ) + F_s σ =
            ∑ r : Fin K, χ r cf • ((if h : 0 < k * cf.lam σ then PassageAux.graphOpPair hS 2 h (cf.B σ) else 0)
              (ZPert r ⟨n, hn⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (αAp α n) (βAp β n) (tauOf cf σ)) + F_s σ) := fun σ => by
          rw [hzs_eq σ, map_sum]
          have hF1 : F_s σ = ∑ r : Fin K, χ r cf • F_s σ := by
            rw [← Finset.sum_smul, hχ_sum cf hcf, one_smul]
          conv_lhs => rw [hF1]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_add]
        let g_r : Fin K → ℝ → PassageAux.H1D S.P.lo S.P.hi 2 × PassageAux.H1D S.P.lo S.P.hi 2 :=
          fun r σ => χ r cf • ((if h : 0 < k * cf.lam σ then PassageAux.graphOpPair hS 2 h (cf.B σ) else 0)
            (ZPert r ⟨n, hn⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (αAp α n) (βAp β n) (tauOf cf σ)) + F_s σ)
        have hsum_ii : ∀ s_fin : Finset (Fin K),
            IntervalIntegrable (fun σ => ∑ r ∈ s_fin, g_r r σ) volume s₁ s₂ ∧
            (∫ σ in s₁..s₂, ∑ r ∈ s_fin, g_r r σ) = ∑ r ∈ s_fin, ∫ σ in s₁..s₂, g_r r σ := by
          intro s_fin; induction s_fin using Finset.cons_induction with
          | empty => simp [intervalIntegrable_const]
          | cons r s' hr ih =>
            have h1 : (fun σ => ∑ j ∈ Finset.cons r s' hr, g_r j σ) = fun σ => g_r r σ + ∑ j ∈ s', g_r j σ := by
              funext σ; exact Finset.sum_cons hr
            rw [h1]
            refine ⟨(hr_mild r).1.add ih.1, ?_⟩
            rw [intervalIntegral.integral_add (hr_mild r).1 ih.1, Finset.sum_cons, ih.2]
        have htot_fun : (fun σ => (if h : 0 < k * cf.lam σ then PassageAux.graphOpPair hS 2 h (cf.B σ) else 0) (z_s σ) + F_s σ) =
            fun σ => ∑ r : Fin K, g_r r σ := funext htot_eq
        rw [htot_fun]
        refine ⟨(hsum_ii Finset.univ).1, ?_⟩
        rw [(hsum_ii Finset.univ).2, hzs_eq s₂, hzs_eq s₁, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => (hr_mild r).2
      -- Apply `mildSol_finset_trigSum` + `lowFreq_fourier_eq` to reconstruct `F`!
      have hmild_cyl := PassageAux.mildSol_finset_trigSum ϱ hS hN M cf.lam cf.B hlam_pos
        (fun s y => PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (z0Tot 2 cf F (tauOf cf s)) 0 y)
        (fun s y => PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (f0Mode 2 cf F ((s - cf.s0) / (se - cf.s0))) 0 y)
        (fun n s y => PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).1 0 y)
        (fun n s y => PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).2 0 y)
        (fun n s y => PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (fPairMode 2 cf F n ((s - cf.s0) / (se - cf.s0))).1 0 y)
        (fun n s y => PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (fPairMode 2 cf F n ((s - cf.s0) / (se - cf.s0))).2 0 y)
        (fun s _ => (Lp.memLp (PassageAux.H1D.derivL2CLM hlo hlt 2 0 (z0Tot 2 cf F (tauOf cf s)))).ae_eq
          (PassageAux.H1D.derivL2CLM_coeFn hlo hlt 2 0 (Nat.zero_le 2) _))
        (fun s _ n _ => (Lp.memLp (PassageAux.H1D.derivL2CLM hlo hlt 2 0 (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).1)).ae_eq
          (PassageAux.H1D.derivL2CLM_coeFn hlo hlt 2 0 (Nat.zero_le 2) _))
        (fun s _ n _ => (Lp.memLp (PassageAux.H1D.derivL2CLM hlo hlt 2 0 (zPairTot 2 hm'_ge2 cf F α β n (tauOf cf s)).2)).ae_eq
          (PassageAux.H1D.derivL2CLM_coeFn hlo hlt 2 0 (Nat.zero_le 2) _))
        hmild0
        (fun n hn s₁ hs₁ s₂ hs₂ y hy => by
          have hp := (PassageAux.modePair_mild_to_pointwise hS (by omega : 1 ≤ 2) hlam_pos (hk_bounds n hn).1
            (hmild_pair n hn)).1 s₁ hs₁ s₂ hs₂ (uIcc_subset_Icc hs₁ hs₂) y hy
          simpa only [mul_div_assoc] using hp)
        (fun n hn s₁ hs₁ s₂ hs₂ y hy => by
          have hp := (PassageAux.modePair_mild_to_pointwise hS (by omega : 1 ≤ 2) hlam_pos (hk_bounds n hn).1
            (hmild_pair n hn)).2 s₁ hs₁ s₂ hs₂ (uIcc_subset_Icc hs₁ hs₂) y hy
          simpa only [mul_div_assoc] using hp)
      have hF_recon : ∀ σ ∈ Icc cf.s0 se, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (f0Mode 2 cf F ((σ - cf.s0) / (se - cf.s0))) 0 p.2 +
          ∑ n ∈ Finset.Icc 1 M,
            (PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (fPairMode 2 cf F n ((σ - cf.s0) / (se - cf.s0))).1 0 p.2 *
              cos ((n : ℝ) * p.1 / N) +
             PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (fPairMode 2 cf F n ((σ - cf.s0) / (se - cf.s0))).2 0 p.2 *
              sin ((n : ℝ) * p.1 / N)) = F σ p := by
        intro σ hσ p hp
        have hu_mem := PassageAux.histTimeI_inv_mapsTo_Icc hs0e hσ
        have hinv : timeI cf.s0 se ((σ - cf.s0) / (se - cf.s0)) = σ := PassageAux.histTimeI_right_inv hs0e σ
        rw [(hf_pt _ hu_mem p.2 hp).1]
        have hsum_eq : ∑ n ∈ Finset.Icc 1 M,
            (PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (fPairMode 2 cf F n ((σ - cf.s0) / (se - cf.s0))).1 0 p.2 *
              cos ((n : ℝ) * p.1 / N) +
             PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (fPairMode 2 cf F n ((σ - cf.s0) / (se - cf.s0))).2 0 p.2 *
              sin ((n : ℝ) * p.1 / N)) =
          ∑ n ∈ Finset.Icc 1 M,
            (PassageAux.fModeCosRaw N n (F σ) p.2 * cos ((n : ℝ) * p.1 / N) +
             PassageAux.fModeSinRaw N n (F σ) p.2 * sin ((n : ℝ) * p.1 / N)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [((hf_pt _ hu_mem p.2 hp).2 n hn).1, ((hf_pt _ hu_mem p.2 hp).2 n hn).2, hinv]
        rw [hsum_eq, hinv]
        have hlowσ := (hLow σ hσ).1
        have hfour := PassageAux.lowFreq_fourier_eq (N := N) (M := M) hN (f := fun x => F σ (x, p.2))
          (fun x => hF.per σ hσ (x, p.2))
          ((hF.cont σ hσ).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hp⟩)
          (fun n hnM => by
            have h3N : 3 * N < 2 * n := by omega
            have hvan := hlowσ n h3N p.2 hp
            have hpiN_ne : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
            exact ⟨(mul_eq_zero.1 hvan.1).resolve_left hpiN_ne, (mul_eq_zero.1 hvan.2).resolve_left hpiN_ne⟩)
          p.1
        exact hfour.symm
      intro s₁ hs₁ s₂ hs₂ p hp
      obtain ⟨hint, heq⟩ := hmild_cyl s₁ hs₁ s₂ hs₂ p hp (uIcc_subset_Icc hs₁ hs₂)
      have hcongr : ∀ σ ∈ uIcc s₁ s₂,
          flatL ϱ S.P (cf.lam σ) (cf.B σ) (Sol cf F α β σ) p +
            (PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (f0Mode 2 cf F ((σ - cf.s0) / (se - cf.s0))) 0 p.2 +
              ∑ n ∈ Finset.Icc 1 M,
                (PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (fPairMode 2 cf F n ((σ - cf.s0) / (se - cf.s0))).1 0 p.2 *
                  cos ((n : ℝ) * p.1 / N) +
                 PassageAux.H1D.derivRep S.P.lo S.P.hi 2 (fPairMode 2 cf F n ((σ - cf.s0) / (se - cf.s0))).2 0 p.2 *
                  sin ((n : ℝ) * p.1 / N))) =
          flatL ϱ S.P (cf.lam σ) (cf.B σ) (Sol cf F α β σ) p + F σ p := fun σ hσ =>
        congrArg _ (hF_recon σ (uIcc_subset_Icc hs₁ hs₂ hσ) p hp)
      refine ⟨hint.congr (fun σ hσ => hcongr σ (uIoc_subset_uIcc hσ)), ?_⟩
      exact heq.trans (intervalIntegral.integral_congr hcongr)
    · -- 1e. `ProjEq S lamf N Ap (Sol cf F α β se) α β`
      have htau_se : tauOf cf se = ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
        ext; dsimp only [tauOf]
        rw [div_self (sub_pos.2 hs0e).ne']
        exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one))
      have hSol_se : Sol cf F α β se = PassageAux.trigSumH1D N M 2
          (z0Tot 2 cf F ⟨1, right_mem_Icc.2 zero_le_one⟩)
          (fun n => (zPairTot 2 hm'_ge2 cf F α β n ⟨1, right_mem_Icc.2 zero_le_one⟩).1)
          (fun n => (zPairTot 2 hm'_ge2 cf F α β n ⟨1, right_mem_Icc.2 zero_le_one⟩).2) := by
        funext p; dsimp only [Sol]; rw [htau_se]
      rw [hSol_se]
      refine trigSumH1D_projEq_of_frozenGrowCoord hS hN (by omega : 1 ≤ 2) hlamf_pos
        hAp_mem (fun n hn => (hAp_spec n hn).1) _ _ _ α β fun n hn => ?_
      have hnI := hAp_mem n hn
      have hα_eq : αAp α n = α n := by dsimp [αAp]; rw [ite_eq_left hn]
      have hβ_eq : βAp β n = β n := by dsimp [βAp]; rw [ite_eq_left hn]
      have hpair_eq : ((zPairTot 2 hm'_ge2 cf F α β n ⟨1, right_mem_Icc.2 zero_le_one⟩).1,
          (zPairTot 2 hm'_ge2 cf F α β n ⟨1, right_mem_Icc.2 zero_le_one⟩).2) =
          ∑ r : Fin K, χ r cf •
            ZPert r ⟨n, hnI⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (α n) (β n) ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
        rw [Prod.mk.eta]; dsimp only [zPairTot]; rw [dite_eq_left hnI, hα_eq, hβ_eq]
      rw [hpair_eq]
      have hproj_r : ∀ r : Fin K, χ r cf ≠ 0 →
          PassageAux.frozenGrowCoord hS (lamf * n / N)
            (PassageAux.toPair2CLM hS 2 (ZPert r ⟨n, hnI⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (α n) (β n) ⟨1, right_mem_Icc.2 zero_le_one⟩)) = α n ∧
          -PassageAux.frozenGrowCoord hS (lamf * n / N)
            (PassageAux.toPair1CLM hS 2 (ZPert r ⟨n, hnI⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (α n) (β n) ⟨1, right_mem_Icc.2 zero_le_one⟩)) = β n := by
        intro r hχ0
        have hball := hInBall_of_supp cf hcf r hχ0 ⟨n, hnI⟩
        have hZp := hZ_props r ⟨n, hnI⟩ cf.s0 cf.lam cf.B hball 2 hm'_ge2 (fPairMode 2 cf F n)
          (α n) (β n) _ (hfp_m n hnI) (hfp_b n hnI)
        have hκ_eq : (n : ℝ) / N * (D_r r).lamf = lamf * n / N := by rw [hDlamf r]; ring
        have hsig : (D_r r).h ≤ S.sigma ((n : ℝ) / N * (D_r r).lamf) 0 := by
          rw [hDh r, hκ_eq]; exact (hAp n hn).2
        obtain ⟨hpr1, hpr2, _⟩ := hZp.2.2 hsig
        rw [hκ_eq] at hpr1 hpr2
        exact ⟨hpr1, hpr2⟩
      constructor
      · rw [map_sum, map_sum]
        have hsum_eq : ∑ r : Fin K, PassageAux.frozenGrowCoord hS (lamf * n / N)
            (PassageAux.toPair2CLM hS 2 (χ r cf • ZPert r ⟨n, hnI⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (α n) (β n) ⟨1, right_mem_Icc.2 zero_le_one⟩)) =
            ∑ r : Fin K, χ r cf * α n := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, map_smul, smul_eq_mul]
          by_cases hχ0 : χ r cf = 0
          · simp [hχ0]
          · rw [(hproj_r r hχ0).1]
        rw [hsum_eq, ← Finset.sum_mul, hχ_sum cf hcf, one_mul]
      · rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
        have hsum_eq : ∑ r : Fin K, -PassageAux.frozenGrowCoord hS (lamf * n / N)
            (PassageAux.toPair1CLM hS 2 (χ r cf • ZPert r ⟨n, hnI⟩ 2 hm'_ge2 cf.s0 cf.lam cf.B (fPairMode 2 cf F n) (α n) (β n) ⟨1, right_mem_Icc.2 zero_le_one⟩)) =
            ∑ r : Fin K, χ r cf * β n := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [map_smul, map_smul, smul_eq_mul, ← mul_neg]
          by_cases hχ0 : χ r cf = 0
          · simp [hχ0]
          · rw [(hproj_r r hχ0).2]
        rw [hsum_eq, ← Finset.sum_mul, hχ_sum cf hcf, one_mul]
    · -- 1f. `(e:earlybound)` and `(e:alignment)` at every order `2 ≤ i ≤ m`, `0 ≤ A₁`, `0 ≤ A₂`
      intro i A₁ A₂ hi2 him hA₁ hA₂ hWHm_i hranP
      have him' : i ≤ m' := him.trans hm_le_m'
      have hHm_i_unif : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P i (F (timeI cf.s0 se τ)) A₁ := fun τ hτ =>
        hmLe_mono_bound (mul_nonneg hA₁ (hwt_pos _).le)
          (mul_le_of_le_one_right hA₁ (hwt_le1 _ (PassageAux.histTimeI_mapsTo_Icc hs0e.le hτ).2))
          (hWHm_i _ (PassageAux.histTimeI_mapsTo_Icc hs0e.le hτ))
      obtain ⟨hEarly_i, hLift_eq, hAlign_i⟩ := hEarly_core hcf hi2 him' hA₁ hF.cont hF.meas hWHm_i
      -- `A_coef ≤ √C_z * A₂` from `ranP_sum_sq_le`!
      have hAcoef_le : √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2)) ≤ √C_z * A₂ := by
        have h1 := ranP_sum_sq_le hS hCz_pos hN (fun n hn => (hAp n hn).1)
          (fun n hn => ⟨(hAp_spec n hn).1, (hAp_spec n hn).2.2.2.2⟩) hA₂ (_lv := lv) hranP
        have h2 : 2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2) ≤ C_z * A₂ ^ 2 := by linarith
        calc √(2 * π * (N : ℝ) * ∑ n ∈ Ap, (α n ^ 2 + β n ^ 2))
            ≤ √(C_z * A₂ ^ 2) := sqrt_le_sqrt h2
          _ = √C_z * A₂ := by rw [sqrt_mul hCz_pos.le, sqrt_sq hA₂]
      have hsqrt2_le2 : √2 ≤ 2 := by
        rw [sqrt_le_iff]; norm_num
      have hQ_rpow1 : C_scale * lv.Q ^ (C_neu + 2) ≤ lv.Q ^ Cm := by
        calc C_scale * lv.Q ^ (C_neu + 2) ≤ lv.Q * lv.Q ^ (C_neu + 2) :=
              mul_le_mul_of_nonneg_right hQ_scale (by positivity)
          _ = lv.Q ^ (1 : ℝ) * lv.Q ^ (C_neu + 2) := by rw [rpow_one]
          _ = lv.Q ^ (C_neu + 3) := by rw [← rpow_add hQpos]; congr 1; ring
          _ ≤ lv.Q ^ Cm := rpow_le_rpow_of_exponent_le hQ1 (by dsimp [Cm]; linarith)
      have hQ_rpow2 : C_scale * lv.Q ^ C_neu ≤ lv.Q ^ Cm :=
        (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hQ1 (by linarith : C_neu ≤ C_neu + 2))
          (by linarith)).trans hQ_rpow1
      have hL_rpow : C_scale * (lv.L ^ C_neu / lv.Q) ≤ lv.L ^ Cm / lv.Q := by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ hQpos.le
        calc C_scale * lv.L ^ C_neu ≤ lv.L * lv.L ^ C_neu := mul_le_mul_of_nonneg_right hL_scale (by positivity)
          _ = lv.L ^ (1 : ℝ) * lv.L ^ C_neu := by rw [rpow_one]
          _ = lv.L ^ (C_neu + 1) := by rw [← rpow_add hLpos]; congr 1; ring
          _ ≤ lv.L ^ Cm := rpow_le_rpow_of_exponent_le hL1 (by dsimp [Cm]; linarith)
      constructor
      · -- `(e:earlybound)` at order `i`
        intro s hs
        have hτ_mem := PassageAux.histTimeI_inv_mapsTo_Icc hs0e hs
        let τ : Icc (0 : ℝ) 1 := ⟨(s - cf.s0) / (se - cf.s0), hτ_mem⟩
        have ht_eq : timeI cf.s0 se τ.1 = s := PassageAux.histTimeI_right_inv hs0e s
        have hcongr : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            PassageAux.trigSumH1D N M i (z0Tot i cf F τ)
              (fun n => (zPairTot i him' cf F α β n τ).1)
              (fun n => (zPairTot i him' cf F α β n τ).2) p = Sol cf F α β s p := fun p hp => by
          rw [← ht_eq]; exact (hSol_eq_order hcf hi2 him' hA₁ hF.cont hF.meas hHm_i_unif τ p hp).symm
        have hsyn := hSyn_all i (by omega) him' hN le_rfl (z0Tot i cf F τ)
          (fun n => (zPairTot i him' cf F α β n τ).1) (fun n => (zPairTot i him' cf F α β n τ).2)
        have hbd := hEarly_i τ
        rw [ht_eq] at hbd
        have hbound_le : C_syn * √((2 * π * (N : ℝ)) * ‖z0Tot i cf F τ‖ ^ 2 +
              (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
                (‖(zPairTot i him' cf F α β n τ).1‖ ^ 2 + ‖(zPairTot i him' cf F α β n τ).2‖ ^ 2)) ≤
            lv.Q ^ Cm * (A₁ + A₂) * lv.omega lamf α₀ s := by
          have h1 : C_syn * ((1 + √2) * √C_ext) ≤ C_scale := by
            dsimp [C_scale]
            have : (1 + √2) * √C_ext ≤ 4 * √C_ext := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
            nlinarith [hCsyn_pos, sqrt_nonneg C_z]
          have h2 : C_syn * (√2 * √C_z) ≤ C_scale := by
            dsimp [C_scale]
            have : √2 * √C_z ≤ 4 * √C_z := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
            nlinarith [hCsyn_pos, sqrt_nonneg C_ext]
          calc _ ≤ C_syn * (lv.omega lamf α₀ s *
                ((1 + √2) * lv.Q ^ (C_neu + 2) * √C_ext * A₁ + √2 * lv.Q ^ C_neu * (√C_z * A₂))) :=
                mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left
                  (add_le_add le_rfl (mul_le_mul_of_nonneg_left hAcoef_le (by positivity))) (hwt_pos s).le)) hCsyn_pos.le
            _ = lv.omega lamf α₀ s *
                ((C_syn * ((1 + √2) * √C_ext)) * lv.Q ^ (C_neu + 2) * A₁ +
                 (C_syn * (√2 * √C_z)) * lv.Q ^ C_neu * A₂) := by ring
            _ ≤ lv.omega lamf α₀ s *
                (C_scale * lv.Q ^ (C_neu + 2) * A₁ + C_scale * lv.Q ^ C_neu * A₂) :=
                mul_le_mul_of_nonneg_left (add_le_add
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hA₁)
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hA₂)) (hwt_pos s).le
            _ ≤ lv.omega lamf α₀ s * (lv.Q ^ Cm * A₁ + lv.Q ^ Cm * A₂) :=
                mul_le_mul_of_nonneg_left (add_le_add
                  (mul_le_mul_of_nonneg_right hQ_rpow1 hA₁)
                  (mul_le_mul_of_nonneg_right hQ_rpow2 hA₂)) (hwt_pos s).le
            _ = lv.Q ^ Cm * (A₁ + A₂) * lv.omega lamf α₀ s := by ring
        exact hmLe_congr_on_E hS.strip hcongr (hmLe_mono_bound (by positivity) hbound_le hsyn)
      · -- `(e:alignment)` at order `i`
        let τ₁ : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
        have ht1 : timeI cf.s0 se (1 : ℝ) = se := by unfold timeI; ring
        let liftRe := liftReOf i α β
        let liftIm := liftImOf i α β
        have hcongr : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            PassageAux.trigSumH1D N M i (z0Tot i cf F τ₁)
              (fun n => (zPairTot i him' cf F α β n τ₁).1 - liftRe n)
              (fun n => (zPairTot i him' cf F α β n τ₁).2 - liftIm n) p =
            Sol cf F α β se p - liftZ S lamf N Ap α β p := by
          intro p hp
          have h1 := hSol_eq_order (α := α) (β := β) hcf hi2 him' hA₁ hF.cont hF.meas hHm_i_unif τ₁ p hp
          rw [ht1] at h1
          rw [h1, hLift_eq p hp]
          unfold PassageAux.trigSumH1D
          have h0z : PassageAux.H1D.derivRep S.P.lo S.P.hi i (0 : PassageAux.H1D S.P.lo S.P.hi i) 0 p.2 = 0 := by
            have := PassageAux.H1D.derivRep_smul_pt hlo i 0 (0 : PassageAux.H1D S.P.lo S.P.hi i) (r := 0) (by omega) hp
            simpa using this
          rw [h0z, zero_add, add_sub_assoc, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun n _ => ?_
          have hsub_pt : ∀ u v : PassageAux.H1D S.P.lo S.P.hi i,
              PassageAux.H1D.derivRep S.P.lo S.P.hi i (u - v) 0 p.2 =
                PassageAux.H1D.derivRep S.P.lo S.P.hi i u 0 p.2 -
                PassageAux.H1D.derivRep S.P.lo S.P.hi i v 0 p.2 := fun u v => by
            rw [sub_eq_add_neg, PassageAux.H1D.derivRep_add_pt hlo hlt i u (-v) (by omega) hp,
                show -v = (-1 : ℝ) • v by simp, PassageAux.H1D.derivRep_smul_pt hlo i (-1) v (by omega) hp]; ring
          rw [hsub_pt, hsub_pt]; ring
        have hsyn := hSyn_all i (by omega) him' hN le_rfl (z0Tot i cf F τ₁)
          (fun n => (zPairTot i him' cf F α β n τ₁).1 - liftRe n)
          (fun n => (zPairTot i him' cf F α β n τ₁).2 - liftIm n)
        have h1 : C_syn * ((1 + √2) * √C_ext) ≤ C_scale := by
          dsimp [C_scale]
          have : (1 + √2) * √C_ext ≤ 4 * √C_ext := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
          nlinarith [hCsyn_pos, sqrt_nonneg C_z]
        have h2 : C_syn * (√2 * √C_z) ≤ C_scale := by
          dsimp [C_scale]
          have : √2 * √C_z ≤ 4 * √C_z := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
          nlinarith [hCsyn_pos, sqrt_nonneg C_ext]
        have hbound_le : C_syn * √((2 * π * (N : ℝ)) * ‖z0Tot i cf F τ₁‖ ^ 2 +
              (π * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 M,
                (‖(zPairTot i him' cf F α β n τ₁).1 - liftRe n‖ ^ 2 +
                 ‖(zPairTot i him' cf F α β n τ₁).2 - liftIm n‖ ^ 2)) ≤
            lv.Q ^ Cm * A₁ + lv.L ^ Cm / lv.Q * A₂ := by
          calc _ ≤ C_syn * ((1 + √2) * lv.Q ^ (C_neu + 2) * √C_ext * A₁ +
                √2 * (lv.L ^ C_neu / lv.Q) * (√C_z * A₂)) :=
                mul_le_mul_of_nonneg_left (hAlign_i.trans (add_le_add le_rfl
                  (mul_le_mul_of_nonneg_left hAcoef_le (by positivity)))) hCsyn_pos.le
            _ = (C_syn * ((1 + √2) * √C_ext)) * lv.Q ^ (C_neu + 2) * A₁ +
                (C_syn * (√2 * √C_z)) * (lv.L ^ C_neu / lv.Q) * A₂ := by ring
            _ ≤ C_scale * lv.Q ^ (C_neu + 2) * A₁ + C_scale * (lv.L ^ C_neu / lv.Q) * A₂ :=
                add_le_add
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hA₁)
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hA₂)
            _ ≤ lv.Q ^ Cm * A₁ + lv.L ^ Cm / lv.Q * A₂ :=
                add_le_add (mul_le_mul_of_nonneg_right hQ_rpow1 hA₁) (mul_le_mul_of_nonneg_right hL_rpow hA₂)
        exact hmLe_congr_on_E hS.strip hcongr (hmLe_mono_bound (by positivity) hbound_le hsyn)
  · -- Part 2: Continuity in coefficients and data (`UnifHmTendsto N S.P (i - 1)`)
    intro cn cf Fn F αn βn α β i A hcn hcf htend hi3 him hFn_all hF_src hF_low hFn_tend hαβ_tend
    set j : ℕ := i - 1
    have hj2 : 2 ≤ j := by omega
    have hji : j ≤ i := by omega
    have hjm' : j ≤ m' := by omega
    have hs0e_cf : cf.s0 < se := (h𝒦_s0 cf hcf).1
    have hs0e_cn : ∀ n, (cn n).s0 < se := fun n => (h𝒦_s0 _ (hcn n)).1
    -- Uniform `HmLe N S.P j` bounds for `Fn n` (with `|A|`) and `F` (with `B_F := 2 * (|A| + 1)`)
    have hHm_Fn : ∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P j (Fn n (timeI (cn n).s0 se τ)) |A| := fun n τ hτ => by
      have hmem := PassageAux.histTimeI_mapsTo_Icc (hs0e_cn n).le hτ
      have h1 := hmLe_abs_bound ((hFn_all n).2.2 _ hmem)
      rw [abs_mul, abs_of_pos (hwt_pos _)] at h1
      exact hmLe_mono_order hji (hmLe_mono_bound (mul_nonneg (abs_nonneg A) (hwt_pos _).le)
        (mul_le_of_le_one_right (abs_nonneg A) (hwt_le1 _ hmem.2)) h1)
    set B_F : ℝ := 2 * (|A| + 1)
    have hBF_pos : 0 < B_F := by dsimp [B_F]; positivity
    have hHm_F : ∀ τ ∈ Icc (0 : ℝ) 1, HmLe (N : ℝ) S.P j (F (timeI cf.s0 se τ)) B_F := by
      obtain ⟨n₁, hn₁⟩ := hFn_tend 1 zero_lt_one
      intro τ hτ
      exact hmLe_sub_right hS.strip (abs_nonneg A) zero_le_one (hHm_Fn n₁ τ hτ) (hn₁ n₁ le_rfl τ hτ)
    -- Extract modes for `F` and each `Fn n` at order `j`
    obtain ⟨hf0_m, hf0_b, hfp_m, hfp_b, hf_pt⟩ :=
      src_extract_modes_meas_bdd (M := M) hS hN (by omega : 1 ≤ j) hs0e_cf hBF_pos.le hCext_pos
        (hExt_all j (by omega) hjm' hN) hF_src.cont hF_src.meas hHm_F
    have hFn_ext : ∀ n,
        AEStronglyMeasurable (f0Mode j (cn n) (Fn n)) (volume.restrict (Icc (0 : ℝ) 1)) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, ‖f0Mode j (cn n) (Fn n) τ‖ ≤ √(C_ext / (2 * π * N)) * |A|) ∧
        (∀ k ∈ Finset.Icc 1 M, AEStronglyMeasurable (fPairMode j (cn n) (Fn n) k) (volume.restrict (Icc (0 : ℝ) 1))) ∧
        (∀ k ∈ Finset.Icc 1 M, ∀ τ ∈ Icc (0 : ℝ) 1, ‖fPairMode j (cn n) (Fn n) k τ‖ ≤ √(C_ext / (π * N)) * |A|) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ S.P.E,
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (f0Mode j (cn n) (Fn n) τ) 0 y =
            PassageAux.fMode0Raw N (Fn n (timeI (cn n).s0 se τ)) y ∧
          ∀ k ∈ Finset.Icc 1 M,
            PassageAux.H1D.derivRep S.P.lo S.P.hi j (fPairMode j (cn n) (Fn n) k τ).1 0 y =
              PassageAux.fModeCosRaw N k (Fn n (timeI (cn n).s0 se τ)) y ∧
            PassageAux.H1D.derivRep S.P.lo S.P.hi j (fPairMode j (cn n) (Fn n) k τ).2 0 y =
              PassageAux.fModeSinRaw N k (Fn n (timeI (cn n).s0 se τ)) y) := fun n =>
      src_extract_modes_meas_bdd (M := M) hS hN (by omega : 1 ≤ j) (hs0e_cn n) (abs_nonneg A) hCext_pos
        (hExt_all j (by omega) hjm' hN) (hFn_all n).1.cont (hFn_all n).1.meas (hHm_Fn n)
    -- Modewise forcing difference `Fn n - F` goes to `0` uniformly in `τ ∈ Icc 0 1`!
    have hf_diff_tend : ∀ δ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
        ‖f0Mode j (cn n) (Fn n) τ - f0Mode j cf F τ‖ ≤ δ ∧
        ∀ k ∈ Finset.Icc 1 M, ‖fPairMode j (cn n) (Fn n) k τ - fPairMode j cf F k τ‖ ≤ δ := by
      intro δ hδ
      have hfac_pos : 0 < √(C_ext / (π * N)) + 1 := by positivity
      obtain ⟨n₀, hn₀⟩ := hFn_tend (δ / (√(C_ext / (π * N)) + 1)) (div_pos hδ hfac_pos)
      refine ⟨n₀, fun n hn τ hτ => ?_⟩
      have hdiff_hm := hn₀ n hn τ hτ
      have hdiff_c : ContinuousOn (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p) (univ ×ˢ S.P.E) :=
        ((hFn_all n).1.cont _ (PassageAux.histTimeI_mapsTo_Icc (hs0e_cn n).le hτ)).sub
          (hF_src.cont _ (PassageAux.histTimeI_mapsTo_Icc hs0e_cf.le hτ))
      obtain ⟨hd0_pt, hdp_pt, hd_sum⟩ := hExt_all j (by omega) hjm' (M := M) hN (div_pos hδ hfac_pos).le hdiff_c hdiff_hm
      have hsub_pt : ∀ u v : PassageAux.H1D S.P.lo S.P.hi j, ∀ y ∈ S.P.E,
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (u - v) 0 y =
            PassageAux.H1D.derivRep S.P.lo S.P.hi j u 0 y - PassageAux.H1D.derivRep S.P.lo S.P.hi j v 0 y :=
        fun u v y hy => by
          rw [sub_eq_add_neg, PassageAux.H1D.derivRep_add_pt hlo hlt j u (-v) (by omega) hy,
              show -v = (-1 : ℝ) • v by simp, PassageAux.H1D.derivRep_smul_pt hlo j (-1) v (by omega) hy]; ring
      have h0_eq : f0Mode j (cn n) (Fn n) τ - f0Mode j cf F τ =
          PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fMode0Raw N (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p)) := by
        refine (PassageAux.extractH1D_eq_unique hlo hlt fun y hy => ?_).symm
        rw [hsub_pt _ _ y hy, ((hFn_ext n).2.2.2.2 τ hτ y hy).1, (hf_pt τ hτ y hy).1]
        have hc1 : Continuous (fun x => Fn n (timeI (cn n).s0 se τ) (x, y)) :=
          ((hFn_all n).1.cont _ (PassageAux.histTimeI_mapsTo_Icc (hs0e_cn n).le hτ)).comp_continuous
            (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩
        have hc2 : Continuous (fun x => F (timeI cf.s0 se τ) (x, y)) :=
          (hF_src.cont _ (PassageAux.histTimeI_mapsTo_Icc hs0e_cf.le hτ)).comp_continuous
            (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩
        unfold PassageAux.fMode0Raw
        rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]; ring
      have hp_eq : ∀ k ∈ Finset.Icc 1 M,
          fPairMode j (cn n) (Fn n) k τ - fPairMode j cf F k τ =
            (PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p)),
             PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))) := by
        intro k hk
        refine Prod.ext ?_ ?_
        · refine (PassageAux.extractH1D_eq_unique hlo hlt fun y hy => ?_).symm
          change PassageAux.H1D.derivRep S.P.lo S.P.hi j
            ((fPairMode j (cn n) (Fn n) k τ).1 - (fPairMode j cf F k τ).1) 0 y = _
          rw [hsub_pt _ _ y hy, (((hFn_ext n).2.2.2.2 τ hτ y hy).2 k hk).1, ((hf_pt τ hτ y hy).2 k hk).1]
          have hc1 : Continuous (fun x => Fn n (timeI (cn n).s0 se τ) (x, y) * cos ((k : ℝ) * x / N)) :=
            (((hFn_all n).1.cont _ (PassageAux.histTimeI_mapsTo_Icc (hs0e_cn n).le hτ)).comp_continuous
              (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩).mul (by fun_prop)
          have hc2 : Continuous (fun x => F (timeI cf.s0 se τ) (x, y) * cos ((k : ℝ) * x / N)) :=
            ((hF_src.cont _ (PassageAux.histTimeI_mapsTo_Icc hs0e_cf.le hτ)).comp_continuous
              (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩).mul (by fun_prop)
          unfold PassageAux.fModeCosRaw
          have hrew : (fun x => (Fn n (timeI (cn n).s0 se τ) (x, y) - F (timeI cf.s0 se τ) (x, y)) * cos ((k : ℝ) * x / N)) =
              fun x => Fn n (timeI (cn n).s0 se τ) (x, y) * cos ((k : ℝ) * x / N) -
                F (timeI cf.s0 se τ) (x, y) * cos ((k : ℝ) * x / N) := by funext x; ring
          rw [hrew, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]; ring
        · refine (PassageAux.extractH1D_eq_unique hlo hlt fun y hy => ?_).symm
          change PassageAux.H1D.derivRep S.P.lo S.P.hi j
            ((fPairMode j (cn n) (Fn n) k τ).2 - (fPairMode j cf F k τ).2) 0 y = _
          rw [hsub_pt _ _ y hy, (((hFn_ext n).2.2.2.2 τ hτ y hy).2 k hk).2, ((hf_pt τ hτ y hy).2 k hk).2]
          have hc1 : Continuous (fun x => Fn n (timeI (cn n).s0 se τ) (x, y) * sin ((k : ℝ) * x / N)) :=
            (((hFn_all n).1.cont _ (PassageAux.histTimeI_mapsTo_Icc (hs0e_cn n).le hτ)).comp_continuous
              (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩).mul (by fun_prop)
          have hc2 : Continuous (fun x => F (timeI cf.s0 se τ) (x, y) * sin ((k : ℝ) * x / N)) :=
            ((hF_src.cont _ (PassageAux.histTimeI_mapsTo_Icc hs0e_cf.le hτ)).comp_continuous
              (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hy⟩).mul (by fun_prop)
          unfold PassageAux.fModeSinRaw
          have hrew : (fun x => (Fn n (timeI (cn n).s0 se τ) (x, y) - F (timeI cf.s0 se τ) (x, y)) * sin ((k : ℝ) * x / N)) =
              fun x => Fn n (timeI (cn n).s0 se τ) (x, y) * sin ((k : ℝ) * x / N) -
                F (timeI cf.s0 se τ) (x, y) * sin ((k : ℝ) * x / N) := by funext x; ring
          rw [hrew, intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]; ring
      have hbd_frac : √(C_ext / (π * N)) * (δ / (√(C_ext / (π * N)) + 1)) ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ hfac_pos]
        nlinarith [sqrt_nonneg (C_ext / (π * N)), hδ]
      constructor
      · rw [h0_eq]
        have hsum_nn : 0 ≤ (π * (N : ℝ)) * ∑ k ∈ Finset.Icc 1 M,
            (‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 +
             ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        have hsq : ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fMode0Raw N (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 ≤
            (√(C_ext / (π * N)) * (δ / (√(C_ext / (π * N)) + 1))) ^ 2 := by
          rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < π * N)]
          have hpi_nn : 0 ≤ (π * (N : ℝ)) *
              ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fMode0Raw N (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 :=
            mul_nonneg (by positivity) (sq_nonneg _)
          linarith [hd_sum]
        exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq).trans hbd_frac
      · intro k hk
        rw [hp_eq k hk]
        have h0_nn : 0 ≤ (2 * π * (N : ℝ)) *
            ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fMode0Raw N (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 := by
          positivity
        have hsingle : ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 +
            ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 ≤
            ∑ l ∈ Finset.Icc 1 M,
              (‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N l (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 +
               ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N l (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2) :=
          Finset.single_le_sum (f := fun l =>
            ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N l (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 +
            ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N l (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2)
            (fun _ _ => by positivity) hk
        have hnorm_sq : ‖(PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p)),
            PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p)))‖ ^ 2 ≤
            ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 +
            ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ ^ 2 := by
          rw [Prod.norm_def]
          rcases le_total ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖
            ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖ with h12 | h21
          · rw [max_eq_right h12]; linarith [sq_nonneg ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖]
          · rw [max_eq_left h21]; linarith [sq_nonneg ‖PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p))‖]
        have hsq : ‖(PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeCosRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p)),
            PassageAux.extractH1D S.P.lo S.P.hi j (PassageAux.fModeSinRaw N k (fun p => Fn n (timeI (cn n).s0 se τ) p - F (timeI cf.s0 se τ) p)))‖ ^ 2 ≤
            (√(C_ext / (π * N)) * (δ / (√(C_ext / (π * N)) + 1))) ^ 2 := by
          rw [mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀' (by positivity : (0 : ℝ) < π * N)]
          have h1 := mul_le_mul_of_nonneg_left (hnorm_sq.trans hsingle) (by positivity : (0 : ℝ) ≤ π * N)
          linarith [hd_sum]
        exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq).trans hbd_frac
    -- Mode 0 uniform convergence in `H1D j`
    have hz0_tend : ∀ η > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ : Icc (0 : ℝ) 1,
        ‖z0Tot j (cn n) (Fn n) τ - z0Tot j cf F τ‖ ≤ η := by
      intro η hη
      set M_f0 : ℝ := √(C_ext / (2 * π * N)) * B_F + 1
      have hMf0_pos : 0 < M_f0 := by dsimp [M_f0]; positivity
      have hlen_bd : ∀ n, se - (cn n).s0 ≤ lv.Q ^ 2 := fun n => by linarith [(h𝒦_s0 _ (hcn n)).2, hse_le0]
      obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.1 htend.1 (η / (2 * M_f0)) (div_pos hη (by positivity))
      obtain ⟨n₂, hn₂⟩ := hf_diff_tend (η / (2 * (lv.Q ^ 2 + 1))) (div_pos hη (by positivity))
      refine ⟨max n₁ n₂, fun n hn τ => ?_⟩
      have hsub := PassageAux.modeZeroRescaled_sub_norm_le j (hs0e_cn n) hs0e_cf
        (hFn_ext n).1 (hFn_ext n).2.1 hf0_m hf0_b (by positivity)
        (div_pos hη (by positivity)).le (fun u hu => (hn₂ n ((le_max_right _ _).trans hn) u hu).1)
      have hs0_d : |(cn n).s0 - cf.s0| ≤ η / (2 * M_f0) := by
        have := hn₁ n ((le_max_left _ _).trans hn); rw [Real.dist_eq] at this; exact this.le
      calc ‖z0Tot j (cn n) (Fn n) τ - z0Tot j cf F τ‖
          ≤ ‖PassageAux.modeZeroRescaled j (cn n).s0 se (f0Mode j (cn n) (Fn n)) -
              PassageAux.modeZeroRescaled j cf.s0 se (f0Mode j cf F)‖ :=
            ContinuousMap.norm_coe_le_norm (_ - _) τ
        _ ≤ |(cn n).s0 - cf.s0| * (√(C_ext / (2 * π * N)) * B_F) +
            (se - (cn n).s0) * (η / (2 * (lv.Q ^ 2 + 1))) := hsub
        _ ≤ (η / (2 * M_f0)) * M_f0 + (lv.Q ^ 2 + 1) * (η / (2 * (lv.Q ^ 2 + 1))) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul hs0_d (by dsimp [M_f0]; linarith) (by positivity) (by positivity)
            · exact mul_le_mul (by linarith [hlen_bd n]) le_rfl (by positivity) (by positivity)
        _ = η := by field_simp [hMf0_pos.ne', (show lv.Q ^ 2 + 1 ≠ 0 by positivity)]; ring
    -- Each mode `k ∈ Icc 1 M` uniform convergence in `H1D j × H1D j`!
    have hzp_tend : ∀ k ∈ Finset.Icc 1 M, ∀ η > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ : Icc (0 : ℝ) 1,
        ‖zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ - zPairTot j hjm' cf F α β k τ‖ ≤ η := by
      intro k hk η hη
      -- Handle each partition index `r : Fin K` independently!
      have hr_tend : ∀ r : Fin K, ∃ n_r : ℕ, ∀ n ≥ n_r, ∀ τ : Icc (0 : ℝ) 1,
          ‖χ r (cn n) • ZPert r ⟨k, hk⟩ j hjm' (cn n).s0 (cn n).lam (cn n).B
              (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) τ -
           χ r cf • ZPert r ⟨k, hk⟩ j hjm' cf.s0 cf.lam cf.B
              (fPairMode j cf F k) (αAp α k) (βAp β k) τ‖ ≤ η / (K + 1 : ℝ) := by
        intro r
        have hηK : 0 < η / (K + 1 : ℝ) := div_pos hη (by positivity)
        have hχr_tend := hχ_tend cn cf hcn hcf htend r
        have hα_t : Filter.Tendsto (fun n => αAp (αn n) k) atTop (𝓝 (αAp α k)) := by
          by_cases hkA : k ∈ Ap
          · simp only [αAp, ite_eq_left hkA]; exact (hαβ_tend k hkA).1
          · simp only [αAp, ite_eq_right hkA]; exact tendsto_const_nhds
        have hβ_t : Filter.Tendsto (fun n => βAp (βn n) k) atTop (𝓝 (βAp β k)) := by
          by_cases hkA : k ∈ Ap
          · simp only [βAp, ite_eq_left hkA]; exact (hαβ_tend k hkA).2
          · simp only [βAp, ite_eq_right hkA]; exact tendsto_const_nhds
        by_cases hχcf0 : χ r cf = 0
        · -- Case B: `χ r cf = 0`! Whenever `χ r (cn n) ≠ 0`, `cn n` is in `InBall`, so `‖ZPert (cn n)‖ ≤ B_u` uniformly!
          obtain ⟨n_α, hn_α⟩ := Metric.tendsto_atTop.1 hα_t 1 zero_lt_one
          obtain ⟨n_β, hn_β⟩ := Metric.tendsto_atTop.1 hβ_t 1 zero_lt_one
          set B_u : ℝ := lv.Q ^ C_neu * ((|αAp α k| + |βAp β k| + 2) +
            lv.Q ^ 2 * (√(C_ext / (π * N)) * |A|) / exp (-(α₀ * lv.L))) + 1
          have hBu_pos : 0 < B_u := by dsimp [B_u]; positivity
          obtain ⟨n_χ, hn_χ⟩ := Metric.tendsto_atTop.1 hχr_tend (η / ((K + 1 : ℝ) * B_u)) (div_pos hη (by positivity))
          refine ⟨max n_χ (max n_α n_β), fun n hn τ => ?_⟩
          rw [hχcf0, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nn _ (hcn n) r)]
          by_cases hχn0 : χ r (cn n) = 0
          · rw [hχn0, zero_mul]; exact hηK.le
          · have hball_n := hInBall_of_supp (cn n) (hcn n) r hχn0 ⟨k, hk⟩
            have hbd_n := (hZ_props r ⟨k, hk⟩ (cn n).s0 (cn n).lam (cn n).B hball_n j hjm'
              (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) _
              ((hFn_ext n).2.2.1 k hk) ((hFn_ext n).2.2.2.1 k hk)).2.1 τ
            rw [hDQ r, hDse r, hDwt r] at hbd_n
            simp_rw [hDwt r] at hbd_n
            have hwt_le1_τ := hwt_le1 _ (PassageAux.histTimeI_mapsTo_Icc (hs0e_cn n).le τ.2).2
            have h1 := ((div_le_iff₀ (hwt_pos _)).1 hbd_n).trans
              (mul_le_of_le_one_right (by
                refine mul_nonneg (by positivity) (add_nonneg ?_ (intervalIntegral.integral_nonneg (hs0e_cn n).le fun _ _ => div_nonneg (norm_nonneg _) (hwt_pos _).le))
                split_ifs <;> positivity) hwt_le1_τ)
            have hα_bd : |αAp (αn n) k| ≤ |αAp α k| + 1 := by
              have := hn_α n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
              rw [Real.dist_eq] at this; linarith [abs_sub_abs_le_abs_sub (αAp (αn n) k) (αAp α k)]
            have hβ_bd : |βAp (βn n) k| ≤ |βAp β k| + 1 := by
              have := hn_β n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
              rw [Real.dist_eq] at this; linarith [abs_sub_abs_le_abs_sub (βAp (βn n) k) (βAp β k)]
            have hif_le : (if (D_r r).h ≤ S.sigma ((k : ℝ) / N * (D_r r).lamf) 0 then |αAp (αn n) k| + |βAp (βn n) k| else 0) ≤
                |αAp α k| + |βAp β k| + 2 := by
              split_ifs
              · linarith
              · positivity
            have hint_le : (∫ σ in (cn n).s0..se, ‖fPairMode j (cn n) (Fn n) k ((σ - (cn n).s0) / (se - (cn n).s0))‖ / lv.omega lamf α₀ σ) ≤
                lv.Q ^ 2 * (√(C_ext / (π * N)) * |A|) / exp (-(α₀ * lv.L)) := by
              have hwlo : ∀ σ ∈ Icc (cn n).s0 se, exp (-(α₀ * lv.L)) ≤ lv.omega lamf α₀ σ := fun σ hσ =>
                (lv.omega_bounds lamf α₀ σ hα₀.le hLpos.le hhh_pos.le hσ.2).1
              have hpw : ∀ σ ∈ Icc (cn n).s0 se,
                  ‖fPairMode j (cn n) (Fn n) k ((σ - (cn n).s0) / (se - (cn n).s0))‖ / lv.omega lamf α₀ σ ≤
                    (√(C_ext / (π * N)) * |A|) / exp (-(α₀ * lv.L)) := fun σ hσ =>
                div_le_div₀ (by positivity) ((hFn_ext n).2.2.2.1 k hk _ (PassageAux.histTimeI_inv_mapsTo_Icc (hs0e_cn n) hσ))
                  (exp_pos _) (hwlo σ hσ)
              have hii : IntervalIntegrable (fun σ => ‖fPairMode j (cn n) (Fn n) k ((σ - (cn n).s0) / (se - (cn n).s0))‖ / lv.omega lamf α₀ σ)
                  volume (cn n).s0 se := by
                rw [intervalIntegrable_iff_integrableOn_Icc_of_le (hs0e_cn n).le]
                refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (√(C_ext / (π * N)) * |A|) / exp (-(α₀ * lv.L)))).mono'
                  (PassageAux.aestronglyMeasurable_norm_div_Icc
                    (PassageAux.aestronglyMeasurable_comp_histTimeI_inv (hs0e_cn n) ((hFn_ext n).2.2.1 k hk))
                    hwt_cont.continuousOn fun σ _ => hwt_pos σ) ?_
                filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
                rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (hwt_pos σ).le)]
                exact hpw σ hσ
              calc _ ≤ ∫ _ in (cn n).s0..se, (√(C_ext / (π * N)) * |A|) / exp (-(α₀ * lv.L)) :=
                    intervalIntegral.integral_mono_on (hs0e_cn n).le hii intervalIntegrable_const hpw
                _ = (se - (cn n).s0) * ((√(C_ext / (π * N)) * |A|) / exp (-(α₀ * lv.L))) := by
                    rw [intervalIntegral.integral_const, smul_eq_mul]
                _ ≤ lv.Q ^ 2 * ((√(C_ext / (π * N)) * |A|) / exp (-(α₀ * lv.L))) :=
                    mul_le_mul_of_nonneg_right (by linarith [(h𝒦_s0 _ (hcn n)).2, hse_le0]) (by positivity)
                _ = _ := by ring
            have hZn_le : ‖ZPert r ⟨k, hk⟩ j hjm' (cn n).s0 (cn n).lam (cn n).B
                (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) τ‖ ≤ B_u := by
              calc _ ≤ lv.Q ^ C_neu * ((|αAp α k| + |βAp β k| + 2) + lv.Q ^ 2 * (√(C_ext / (π * N)) * |A|) / exp (-(α₀ * lv.L))) :=
                    h1.trans (mul_le_mul_of_nonneg_left (add_le_add hif_le hint_le) (by positivity))
                _ ≤ B_u := by dsimp [B_u]; linarith
            have hχn_le : χ r (cn n) ≤ η / ((K + 1 : ℝ) * B_u) := by
              have := hn_χ n ((le_max_left _ _).trans hn)
              rw [Real.dist_eq, hχcf0, sub_zero, abs_of_nonneg (hχ_nn _ (hcn n) r)] at this
              exact this.le
            calc χ r (cn n) * ‖ZPert r ⟨k, hk⟩ j hjm' (cn n).s0 (cn n).lam (cn n).B
                  (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) τ‖
                ≤ (η / ((K + 1 : ℝ) * B_u)) * B_u := mul_le_mul hχn_le hZn_le (norm_nonneg _) (by positivity)
              _ = η / (K + 1 : ℝ) := by field_simp [hBu_pos.ne', (show (K + 1 : ℝ) ≠ 0 by positivity)]
        · -- Case A: `χ r cf ≠ 0`! Both `cf` and eventually `cn n` lie in `InBall`, apply `hZ_cont_ex`!
          have hχcf_pos : 0 < χ r cf := lt_of_le_of_ne (hχ_nn cf hcf r) (Ne.symm hχcf0)
          obtain ⟨n_pos, hn_pos⟩ := Metric.tendsto_atTop.1 hχr_tend (χ r cf / 2) (half_pos hχcf_pos)
          have hball_cf := hInBall_of_supp cf hcf r hχcf0 ⟨k, hk⟩
          obtain ⟨C_ct, hCct_pos, hct⟩ := hZ_cont_ex r ⟨k, hk⟩
          set Z_cf := ZPert r ⟨k, hk⟩ j hjm' cf.s0 cf.lam cf.B (fPairMode j cf F k) (αAp α k) (βAp β k)
          set B_cf : ℝ := ‖Z_cf‖ + 1
          have hBcf_pos : 0 < B_cf := by dsimp [B_cf]; positivity
          set M2_fac : ℝ := √(C_ext / (π * N)) * B_F + |αAp α k| + |βAp β k| + 1
          have hM2_pos : 0 < M2_fac := by dsimp [M2_fac]; positivity
          set δ_c : ℝ := η / (12 * (K + 1 : ℝ) * C_ct * M2_fac)
          have hδc_pos : 0 < δ_c := div_pos hη (by positivity)
          obtain ⟨n_χ, hn_χ⟩ := Metric.tendsto_atTop.1 hχr_tend (η / (2 * (K + 1 : ℝ) * B_cf)) (div_pos hη (by positivity))
          obtain ⟨n_s0, hn_s0⟩ := Metric.tendsto_atTop.1 htend.1 δ_c hδc_pos
          obtain ⟨n_u, hn_u⟩ := htend.2 δ_c hδc_pos
          obtain ⟨n_f, hn_f⟩ := hf_diff_tend (η / (12 * (K + 1 : ℝ) * C_ct)) (div_pos hη (by positivity))
          obtain ⟨n_α, hn_α⟩ := Metric.tendsto_atTop.1 hα_t (η / (12 * (K + 1 : ℝ) * C_ct)) (div_pos hη (by positivity))
          obtain ⟨n_β, hn_β⟩ := Metric.tendsto_atTop.1 hβ_t (η / (12 * (K + 1 : ℝ) * C_ct)) (div_pos hη (by positivity))
          refine ⟨max (max (max n_pos n_χ) (max n_s0 n_u)) (max n_f (max n_α n_β)), fun n hn τ => ?_⟩
          have hχn_ne : χ r (cn n) ≠ 0 := by
            have h1 := hn_pos n ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn)))
            rw [Real.dist_eq] at h1
            have := (abs_lt.1 h1).1; linarith
          have hball_n := hInBall_of_supp (cn n) (hcn n) r hχn_ne ⟨k, hk⟩
          have hχn_le1 : χ r (cn n) ≤ 1 := by
            have := Finset.single_le_sum (f := fun r' => χ r' (cn n)) (fun r' _ => hχ_nn _ (hcn n) r') (Finset.mem_univ r)
            linarith [hχ_sum _ (hcn n)]
          have hZ_diff : ‖ZPert r ⟨k, hk⟩ j hjm' (cn n).s0 (cn n).lam (cn n).B
                (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) - Z_cf‖ ≤
              η / (2 * (K + 1 : ℝ)) := by
            have hs0_d : |(cn n).s0 - cf.s0| ≤ δ_c := by
              have := hn_s0 n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn)))
              rw [Real.dist_eq] at this; exact this.le
            have hu_d := (hn_u n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hn)))).1
            have hf_d : ∀ u ∈ Icc (0 : ℝ) 1, ‖fPairMode j (cn n) (Fn n) k u - fPairMode j cf F k u‖ ≤ η / (12 * (K + 1 : ℝ) * C_ct) :=
              fun u hu => (hn_f n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) u hu).2 k hk
            have hα_d : |αAp (αn n) k - αAp α k| ≤ η / (12 * (K + 1 : ℝ) * C_ct) := by
              have := hn_α n ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
              rw [Real.dist_eq] at this; exact this.le
            have hβ_d : |βAp (βn n) k - βAp β k| ≤ η / (12 * (K + 1 : ℝ) * C_ct) := by
              have := hn_β n ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
              rw [Real.dist_eq] at this; exact this.le
            have hct_bd := hct j hjm' (cn n).s0 cf.s0 (cn n).lam cf.lam (cn n).B cf.B hball_n hball_cf
              (fPairMode j (cn n) (Fn n) k) (fPairMode j cf F k)
              (αAp (αn n) k) (αAp α k) (βAp (βn n) k) (βAp β k)
              (√(C_ext / (π * N)) * |A|) (√(C_ext / (π * N)) * B_F) δ_c δ_c (η / (12 * (K + 1 : ℝ) * C_ct))
              ((hFn_ext n).2.2.1 k hk) ((hFn_ext n).2.2.2.1 k hk) (hfp_m k hk) (hfp_b k hk)
              (by positivity) hδc_pos.le hδc_pos.le (by positivity)
              (fun u hu => by rw [hDse r]; exact (hu_d u hu).1)
              (fun u hu => by rw [hDse r]; exact (hu_d u hu).2.1)
              hf_d
            have ht1 : (|(cn n).s0 - cf.s0| + δ_c + δ_c) * (√(C_ext / (π * N)) * B_F + |αAp α k| + |βAp β k|) ≤
                3 * δ_c * M2_fac :=
              mul_le_mul (by linarith) (by dsimp [M2_fac]; linarith) (by positivity) (by positivity)
            have ht1' : C_ct * (3 * δ_c * M2_fac) = η / (4 * (K + 1 : ℝ)) := by
              dsimp only [δ_c]; field_simp [hCct_pos.ne', hM2_pos.ne', (show (K + 1 : ℝ) ≠ 0 by positivity)]; ring
            have ht2' : C_ct * (3 * (η / (12 * (K + 1 : ℝ) * C_ct))) = η / (4 * (K + 1 : ℝ)) := by
              field_simp [hCct_pos.ne', (show (K + 1 : ℝ) ≠ 0 by positivity)]; ring
            calc _ ≤ C_ct * ((|(cn n).s0 - cf.s0| + δ_c + δ_c) * (√(C_ext / (π * N)) * B_F + |αAp α k| + |βAp β k|) +
                  |αAp (αn n) k - αAp α k| + |βAp (βn n) k - βAp β k| + η / (12 * (K + 1 : ℝ) * C_ct)) := hct_bd
              _ ≤ C_ct * (3 * δ_c * M2_fac + 3 * (η / (12 * (K + 1 : ℝ) * C_ct))) :=
                  mul_le_mul_of_nonneg_left (by linarith) hCct_pos.le
              _ = C_ct * (3 * δ_c * M2_fac) + C_ct * (3 * (η / (12 * (K + 1 : ℝ) * C_ct))) := mul_add _ _ _
              _ = η / (4 * (K + 1 : ℝ)) + η / (4 * (K + 1 : ℝ)) := by rw [ht1', ht2']
              _ = η / (2 * (K + 1 : ℝ)) := by field_simp [(show (K + 1 : ℝ) ≠ 0 by positivity)]; ring
          have hsplit : χ r (cn n) • ZPert r ⟨k, hk⟩ j hjm' (cn n).s0 (cn n).lam (cn n).B
                (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) τ - χ r cf • Z_cf τ =
              (χ r (cn n) - χ r cf) • Z_cf τ +
              χ r (cn n) • (ZPert r ⟨k, hk⟩ j hjm' (cn n).s0 (cn n).lam (cn n).B
                (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) τ - Z_cf τ) := by
            rw [sub_smul, smul_sub]; abel
          rw [hsplit]
          have hχ_d : |χ r (cn n) - χ r cf| ≤ η / (2 * (K + 1 : ℝ) * B_cf) := by
            have := hn_χ n ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hn)))
            rw [Real.dist_eq] at this; exact this.le
          calc ‖(χ r (cn n) - χ r cf) • Z_cf τ +
                χ r (cn n) • (ZPert r ⟨k, hk⟩ j hjm' (cn n).s0 (cn n).lam (cn n).B
                  (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) τ - Z_cf τ)‖
              ≤ ‖(χ r (cn n) - χ r cf) • Z_cf τ‖ +
                ‖χ r (cn n) • (ZPert r ⟨k, hk⟩ j hjm' (cn n).s0 (cn n).lam (cn n).B
                  (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) τ - Z_cf τ)‖ := norm_add_le _ _
            _ ≤ (η / (2 * (K + 1 : ℝ) * B_cf)) * B_cf + 1 * (η / (2 * (K + 1 : ℝ))) := by
                refine add_le_add ?_ ?_
                · rw [norm_smul, Real.norm_eq_abs]
                  exact mul_le_mul hχ_d ((ContinuousMap.norm_coe_le_norm Z_cf τ).trans (by dsimp [B_cf]; linarith))
                    (norm_nonneg _) (by positivity)
                · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχ_nn _ (hcn n) r)]
                  exact mul_le_mul hχn_le1 ((ContinuousMap.norm_coe_le_norm (_ - _) τ).trans hZ_diff)
                    (norm_nonneg _) zero_le_one
            _ = η / (K + 1 : ℝ) := by field_simp [hBcf_pos.ne', (show (K + 1 : ℝ) ≠ 0 by positivity)]; ring
      choose n_r hn_r using hr_tend
      refine ⟨Finset.univ.sup n_r, fun n hn τ => ?_⟩
      dsimp only [zPairTot]; rw [dite_eq_left hk, dite_eq_left hk, ← Finset.sum_sub_distrib]
      calc ‖∑ r : Fin K, _‖
          ≤ ∑ r : Fin K, ‖χ r (cn n) • ZPert r ⟨k, hk⟩ j hjm' (cn n).s0 (cn n).lam (cn n).B
              (fPairMode j (cn n) (Fn n) k) (αAp (αn n) k) (βAp (βn n) k) τ -
            χ r cf • ZPert r ⟨k, hk⟩ j hjm' cf.s0 cf.lam cf.B
              (fPairMode j cf F k) (αAp α k) (βAp β k) τ‖ := norm_sum_le _ _
        _ ≤ ∑ _r : Fin K, η / (K + 1 : ℝ) :=
            Finset.sum_le_sum fun r _ => hn_r r n ((Finset.le_sup (f := n_r) (Finset.mem_univ r)).trans hn) τ
        _ = (K : ℝ) * (η / (K + 1 : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ η := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < K + 1)]; nlinarith
    -- Assemble `UnifHmTendsto N S.P j` from `hz0_tend` + `hzp_tend` + `hSyn_all`!
    intro ε hε
    set D_tot : ℝ := C_syn * √((2 * π * (N : ℝ)) + 2 * (π * (N : ℝ)) * (M : ℝ)) + 1
    have hDtot_pos : 0 < D_tot := by dsimp [D_tot]; positivity
    set η : ℝ := ε / D_tot
    have hη_pos : 0 < η := div_pos hε hDtot_pos
    obtain ⟨n₀, hn₀⟩ := hz0_tend η hη_pos
    have hkp : ∀ k : {k : ℕ // k ∈ Finset.Icc 1 M}, ∃ nk : ℕ, ∀ n ≥ nk, ∀ τ : Icc (0 : ℝ) 1,
        ‖zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k.1 τ - zPairTot j hjm' cf F α β k.1 τ‖ ≤ η :=
      fun k => hzp_tend k.1 k.2 η hη_pos
    choose nk hnk using hkp
    refine ⟨max n₀ (Finset.univ.sup nk), fun n hn τ hτ => ?_⟩
    let τ_sub : Icc (0 : ℝ) 1 := ⟨τ, hτ⟩
    have hcongr : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        PassageAux.trigSumH1D N M j (z0Tot j (cn n) (Fn n) τ_sub - z0Tot j cf F τ_sub)
          (fun k => (zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).1)
          (fun k => (zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).2) p =
        Sol (cn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 se τ) p - Sol cf F α β (timeI cf.s0 se τ) p := by
      intro p hp
      rw [hSol_eq_order (hcn n) hj2 hjm' (abs_nonneg A) (hFn_all n).1.cont (hFn_all n).1.meas (hHm_Fn n) τ_sub p hp,
          hSol_eq_order hcf hj2 hjm' hBF_pos.le hF_src.cont hF_src.meas hHm_F τ_sub p hp]
      unfold PassageAux.trigSumH1D
      have hsub_pt : ∀ u v : PassageAux.H1D S.P.lo S.P.hi j,
          PassageAux.H1D.derivRep S.P.lo S.P.hi j (u - v) 0 p.2 =
            PassageAux.H1D.derivRep S.P.lo S.P.hi j u 0 p.2 - PassageAux.H1D.derivRep S.P.lo S.P.hi j v 0 p.2 :=
        fun u v => by
          rw [sub_eq_add_neg, PassageAux.H1D.derivRep_add_pt hlo hlt j u (-v) (by omega) hp,
              show -v = (-1 : ℝ) • v by simp, PassageAux.H1D.derivRep_smul_pt hlo j (-1) v (by omega) hp]; ring
      rw [hsub_pt, add_sub_add_comm, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      change PassageAux.H1D.derivRep S.P.lo S.P.hi j
          ((zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub).1 - (zPairTot j hjm' cf F α β k τ_sub).1) 0 p.2 * cos _ +
        PassageAux.H1D.derivRep S.P.lo S.P.hi j
          ((zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub).2 - (zPairTot j hjm' cf F α β k τ_sub).2) 0 p.2 * sin _ = _
      rw [hsub_pt, hsub_pt]; ring
    have hsyn := hSyn_all j (by omega) hjm' hN le_rfl
      (z0Tot j (cn n) (Fn n) τ_sub - z0Tot j cf F τ_sub)
      (fun k => (zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).1)
      (fun k => (zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).2)
    have h0_le : ‖z0Tot j (cn n) (Fn n) τ_sub - z0Tot j cf F τ_sub‖ ^ 2 ≤ η ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hn₀ n ((le_max_left _ _).trans hn) τ_sub) 2
    have hsum_le : ∑ k ∈ Finset.Icc 1 M,
          (‖(zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).1‖ ^ 2 +
           ‖(zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).2‖ ^ 2) ≤
        2 * (M : ℝ) * η ^ 2 := by
      have hcard : ((Finset.Icc 1 M).card : ℝ) = M := by simp
      calc ∑ k ∈ Finset.Icc 1 M, _ ≤ ∑ _k ∈ Finset.Icc 1 M, (2 * η ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hd := hnk ⟨k, hk⟩ n ((Finset.le_sup (f := nk) (Finset.mem_univ ⟨k, hk⟩)).trans ((le_max_right _ _).trans hn)) τ_sub
            have h1 : ‖(zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).1‖ ≤ η :=
              (le_max_left _ _).trans hd
            have h2 : ‖(zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).2‖ ≤ η :=
              (le_max_right _ _).trans hd
            nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, pow_le_pow_left₀ (norm_nonneg _) h2 2]
        _ = (Finset.Icc 1 M).card * (2 * η ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * (M : ℝ) * η ^ 2 := by rw [hcard]; ring
    have hrad_le : C_syn * √((2 * π * (N : ℝ)) * ‖z0Tot j (cn n) (Fn n) τ_sub - z0Tot j cf F τ_sub‖ ^ 2 +
          (π * (N : ℝ)) * ∑ k ∈ Finset.Icc 1 M,
            (‖(zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).1‖ ^ 2 +
             ‖(zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).2‖ ^ 2)) ≤ ε := by
      have h1 : (2 * π * (N : ℝ)) * ‖z0Tot j (cn n) (Fn n) τ_sub - z0Tot j cf F τ_sub‖ ^ 2 +
          (π * (N : ℝ)) * ∑ k ∈ Finset.Icc 1 M,
            (‖(zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).1‖ ^ 2 +
             ‖(zPairTot j hjm' (cn n) (Fn n) (αn n) (βn n) k τ_sub - zPairTot j hjm' cf F α β k τ_sub).2‖ ^ 2) ≤
          ((2 * π * (N : ℝ)) + 2 * (π * (N : ℝ)) * (M : ℝ)) * η ^ 2 := by
        have ha := mul_le_mul_of_nonneg_left h0_le (by positivity : (0 : ℝ) ≤ 2 * π * N)
        have hb := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ π * N)
        linarith
      calc _ ≤ C_syn * √(((2 * π * (N : ℝ)) + 2 * (π * (N : ℝ)) * (M : ℝ)) * η ^ 2) :=
            mul_le_mul_of_nonneg_left (sqrt_le_sqrt h1) hCsyn_pos.le
        _ = (C_syn * √((2 * π * (N : ℝ)) + 2 * (π * (N : ℝ)) * (M : ℝ))) * η := by
            rw [sqrt_mul (by positivity), sqrt_sq hη_pos.le]; ring
        _ ≤ D_tot * (ε / D_tot) := mul_le_mul_of_nonneg_right (by dsimp [D_tot]; linarith) hη_pos.le
        _ = ε := mul_div_cancel₀ ε hDtot_pos.ne'
    exact hmLe_congr_on_E hS.strip hcongr (hmLe_mono_bound (by positivity) hrad_le hsyn)

end Strip

end SQG
