/-
Order-`n` Taylor expansion, uniform `C^m` bounds across `SquareFam`, symmetries,
and zero-mean nonlinear forcing for the square-torus graph equation (`sqg.tex` §8.3).
-/
import Sqg.Strip.Wave.TorusVel

open Real MeasureTheory Filter Set
open scoped Topology ContDiff

noncomputable section

namespace SQG.WaveTorusTaylor

open SQG.WaveTaylor
open SQG.WaveStripTaylor
open SQG.WaveStripMultiOp
open SQG.WaveStripForcing
open SQG.WaveMode
open SQG.WaveTorusVel

/-! ### Section 1: Cutoff Radius `dT`, Multilinear / Remainder Operators, and Exact Taylor Formulas -/

/-- Uniform cutoff radius for a `SquareFam a c C μ₀ fam`. -/
def dT (a : ℝ) : ℝ := min (1 / 8) (a / 4)

lemma dT_props {a c C μ₀ : ℝ} {fam : ℝ → Profile} (hF : SquareFam a c C μ₀ fam) :
    0 < dT a ∧ dT a < 1 / 4 ∧
    (∀ μ ∈ Ioc 0 μ₀, dT a ≤ (π - (fam μ).hi) / 4 ∧ 2 * dT a < 2 * (fam μ).lo) := by
  have ha : 0 < a := hF.a_pos
  have hd_pos : 0 < dT a := lt_min (by norm_num) (by positivity)
  have hd_lt : dT a < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨hd_pos, hd_lt, fun μ hμ => ?_⟩
  rw [hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  have hd_le : dT a ≤ a / 4 := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

/-- Combined near + bump Taylor kernel of order `p ≥ 1`:
`ktKer ϱ d p u v = ϱ(u/d) ϱ(v/d) kpKer p u v + kbKer ϱ d p u v`. -/
def ktKer (ϱ : GevreyBump) (d : ℝ) (p : ℕ) (u v : ℝ) : ℝ :=
  ϱ.toFun (u / d) * ϱ.toFun (v / d) * kpKer p u v + kbKer ϱ d p u v

lemma ktKer_support (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (p : ℕ) {u v : ℝ}
    (h : d ≤ |u| ∨ 2 * d ≤ |v|) : ktKer ϱ d p u v = 0 := by
  unfold ktKer
  obtain ⟨r, hr, hzero⟩ := ϱ.support
  have h1 : ϱ.toFun (u / d) * ϱ.toFun (v / d) = 0 := by
    rcases h with hu | hv
    · have hgt : r ≤ |u / d| := le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact hu)
      rw [hzero _ hgt, zero_mul]
    · have hgt : r ≤ |v / d| := le_trans hr.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; linarith)
      rw [hzero _ hgt, mul_zero]
  have h2 : kbKer ϱ d p u v = 0 := (kbKer_props ϱ hd p).2.1 u v h
  rw [h1, zero_mul, h2, add_zero]

lemma ktKer_neg (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (p : ℕ) (u v : ℝ) :
    ktKer ϱ d p (-u) (-v) = (-1 : ℝ) ^ p * ktKer ϱ d p u v := by
  unfold ktKer
  rw [neg_div, neg_div, ϱ.even, ϱ.even, kpKer_neg p u v, (kbKer_props ϱ hd p).2.2.1 u v]
  ring

lemma ktKer_refl_u (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (p : ℕ) (u v : ℝ) :
    ktKer ϱ d p (-u) v = ktKer ϱ d p u v := by
  unfold ktKer
  rw [neg_div, ϱ.even, kpKer_even_u p u v, (kbKer_props ϱ hd p).2.2.2.1 u v]

/-- Combined near + bump `p`-linear operator (`p ≥ 1`) in the torus `Tcut` Taylor expansion. -/
def multiOpCut (ϱ : GevreyBump) (d : ℝ) (P : Profile) (p : ℕ)
    (fs : Fin p → ℝ × ℝ → ℝ) (h : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ x' : ℝ, ∫ y' in P.E,
    ktKer ϱ d p (a.1 - x') (a.2 - y') *
      (∏ i : Fin p, (fs i a - fs i (x', y'))) * (P.p y' * h (x', y'))

/-- Near singular Taylor remainder of order `n + 1` in `Tcut`. -/
def remOpNear (ϱ : GevreyBump) (d : ℝ) (P : Profile) (n : ℕ)
    (Z h : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ x' : ℝ, ∫ y' in P.E,
    ϱ.toFun ((a.1 - x') / d) * ϱ.toFun ((a.2 - y') / d) *
      remKer n (a.1 - x') (a.2 - y') (Z a - Z (x', y')) * (P.p y' * h (x', y'))

/-- Smooth bump-shift Taylor remainder of order `n + 1` in `Tcut`. -/
def remOpBump (ϱ : GevreyBump) (d : ℝ) (P : Profile) (n : ℕ)
    (Z h : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  ∫ x' : ℝ, ∫ y' in P.E,
    kbRem ϱ d n (a.1 - x') (a.2 - y') (Z a - Z (x', y')) *
      (Z a - Z (x', y')) ^ (n + 1) * (P.p y' * h (x', y'))

/-- Smooth far `p`-linear operator (`p ≥ 1`) in the torus `u_far` Taylor expansion. -/
def multiOpFar (ϱ : GevreyBump) (d : ℝ) (P : Profile) (p : ℕ)
    (fs : Fin p → ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ × ℝ :=
  - ∫ x' in (-π)..π, ∫ y' in P.E,
      (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i a - fs i (x', y')))) •
        iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0

/-- Smooth far Taylor remainder of order `n + 1` in `u_far`. -/
def remOpFar (ϱ : GevreyBump) (d : ℝ) (P : Profile) (n : ℕ)
    (Z : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ × ℝ :=
  - ∫ x' in (-π)..π, ∫ y' in P.E,
      (P.p y' * ((n.factorial : ℝ)⁻¹ * (Z a - Z (x', y')) ^ (n + 1))) •
        ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
          iteratedDeriv (n + 1) (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) (t * (Z a - Z (x', y')))

/-- Boundedness of `ϱ.toFun` on `ℝ`. -/
lemma gevreyBump_bdd (ϱ : GevreyBump) : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, |ϱ.toFun x| ≤ M := by
  obtain ⟨r, hr, hzero⟩ := ϱ.support
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -1) (b := 1)).exists_bound_of_continuousOn ϱ.smooth.continuous.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  by_cases hx : |x| ≤ 1
  · exact (hM x (abs_le.mp hx)).trans (le_max_left _ _)
  · push Not at hx
    rw [hzero x (le_trans hr.le hx.le), abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)

/-- Boundedness of `P.p` on `P.E` for a torus profile. -/
lemma torus_p_bdd {P : Profile} (hP : P.IsTorus) :
    ∃ Mp : ℝ, 0 ≤ Mp ∧ ContinuousOn P.p P.E ∧ ∀ y ∈ P.E, |P.p y| ≤ Mp := by
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  have htp_cont : Continuous (WaveZ1.torusP P) := by
    have heq : WaveZ1.torusP P = fun y => -deriv P.b y := funext (WaveZ1.torusP_eq_neg_deriv_b hP)
    rw [heq]; exact (hP.b_smooth.continuous_deriv (by simp)).neg
  have hc_p : ContinuousOn P.p P.E := htp_cont.continuousOn.congr fun y hy =>
    (WaveZ1.torusP_eq_p_on_Icc hP ⟨by linarith [(abs_le.mp hy.2).1, hP.hi_lt_pi],
      by linarith [(abs_le.mp hy.2).2, hP.hi_lt_pi]⟩).symm
  obtain ⟨Mp, hMp⟩ := hE_comp.exists_bound_of_continuousOn hc_p
  exact ⟨max Mp 0, le_max_right _ _, hc_p, fun y hy => (hMp y hy).trans (le_max_left _ _)⟩

/-- Helper: finite sums of integrable Banach-valued functions are integrable. -/
lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: integral of a finite sum of integrable Banach-valued functions. -/
lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have heq : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun x => Finset.sum_insert hi
    rw [heq, Finset.sum_insert hi, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum' s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- Helper: `1_{|u| ≤ d ∧ |v| ≤ 2d} * (u² + v²)⁻¹/²` shifted to `a` is integrable on `volume.prod (volume.restrict P.E)`. -/
lemma integrable_box_inv_sqrt {d : ℝ} (hd : 0 < d) (a : ℝ × ℝ) (P : Profile) :
    Integrable (fun r : ℝ × ℝ =>
      if |a.1 - r.1| ≤ d ∧ |a.2 - r.2| ≤ 2 * d then
        ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ))
      else 0) (volume.prod (volume.restrict P.E)) := by
  have hbase := integrable_same_comp_dom (lam := d) (R := 3 * d) hd (by positivity)
  have hdom1 : Integrable (fun w : ℝ × ℝ =>
      if w.2 ∈ Ioo (-(3 * d)) (3 * d) then
        (if |w.1| ≤ d then (√((w.1 / d) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / d) ^ 2)⁻¹)
      else 0) (volume : Measure (ℝ × ℝ)) := by
    have hind : Integrable (Set.indicator (univ ×ˢ Ioo (-(3 * d)) (3 * d))
        (fun w : ℝ × ℝ => if |w.1| ≤ d then (√((w.1 / d) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / d) ^ 2)⁻¹))
        (volume : Measure (ℝ × ℝ)) := by
      rw [integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Ioo)]
      unfold IntegrableOn
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      exact hbase
    refine hind.congr (Eventually.of_forall fun w => ?_)
    by_cases hw : w.2 ∈ Ioo (-(3 * d)) (3 * d)
    · simp [hw]
    · simp [hw]
  have hcomp_base : Integrable (fun w : ℝ × ℝ =>
      if |w.1| ≤ d ∧ |w.2| ≤ 2 * d then (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ)) else 0)
      (volume : Measure (ℝ × ℝ)) := by
    let c : ℝ := max 1 d⁻¹
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine (hdom1.const_mul c).mono' ?_ (Eventually.of_forall fun w => ?_)
    · have hm : Measurable (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ))) := by fun_prop
      have hs : MeasurableSet {w : ℝ × ℝ | |w.1| ≤ d ∧ |w.2| ≤ 2 * d} :=
        (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
          (measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const)
      exact (hm.ite hs measurable_const).aestronglyMeasurable
    · by_cases hw : |w.1| ≤ d ∧ |w.2| ≤ 2 * d
      · have hw2_in : w.2 ∈ Ioo (-(3 * d)) (3 * d) := by
          have := abs_le.mp hw.2; exact ⟨by linarith, by linarith⟩
        simp only [hw, and_self, ite_true, hw2_in, Real.norm_eq_abs,
          abs_of_nonneg (rpow_nonneg (by positivity : 0 ≤ w.1 ^ 2 + w.2 ^ 2) _)]
        rcases eq_or_lt_of_le (show 0 ≤ w.1 ^ 2 + w.2 ^ 2 by positivity) with hr0 | hrpos
        · rw [← hr0, zero_rpow (by norm_num : -(1 / 2 : ℝ) ≠ 0)]; positivity
        · have hle : (w.1 / d) ^ 2 + w.2 ^ 2 ≤ c ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
            have h1 : (w.1 / d) ^ 2 = (d⁻¹) ^ 2 * w.1 ^ 2 := by ring
            have h2 : (d⁻¹) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
            have h3 : (1 : ℝ) ≤ c ^ 2 := by
              simpa using pow_le_pow_left₀ zero_le_one (le_max_left 1 d⁻¹) 2
            nlinarith [sq_nonneg w.1, sq_nonneg w.2]
          have hsqrt_le : √((w.1 / d) ^ 2 + w.2 ^ 2) ≤ c * √(w.1 ^ 2 + w.2 ^ 2) := by
            rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_mul (by positivity)]
            exact Real.sqrt_le_sqrt hle
          have hsqrt_pos : 0 < √((w.1 / d) ^ 2 + w.2 ^ 2) := by
            refine Real.sqrt_pos.mpr ?_
            rcases lt_or_eq_of_le (sq_nonneg w.1) with h1 | h1
            · have hw1_ne : w.1 ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at h1; exact lt_irrefl 0 h1
              have : 0 < (w.1 / d) ^ 2 := by positivity
              linarith [sq_nonneg w.2]
            · have hw1_0 : w.1 = 0 := by nlinarith
              have hw2_pos : 0 < w.2 ^ 2 := by nlinarith
              linarith [sq_nonneg (w.1 / d)]
          have hrpow : (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ)) = (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← rpow_neg hrpos.le]
          rw [hrpow]
          have hinv := inv_anti₀ hsqrt_pos hsqrt_le
          have hmul : (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ = c * (c * √(w.1 ^ 2 + w.2 ^ 2))⁻¹ := by
            rw [mul_inv]; field_simp [hc_pos.ne']
          rw [hmul]
          exact mul_le_mul_of_nonneg_left hinv hc_pos.le
      · simp only [hw, ite_false, norm_zero]
        split_ifs <;> positivity
  have hshift : Integrable (fun r : ℝ × ℝ =>
      if |a.1 - r.1| ≤ d ∧ |a.2 - r.2| ≤ 2 * d then
        ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ))
      else 0) (volume : Measure (ℝ × ℝ)) :=
    (hcomp_base.comp_sub_left a).congr (Eventually.of_forall fun r => by simp [Prod.fst_sub, Prod.snd_sub])
  have hmono : (volume : Measure ℝ).prod (volume.restrict P.E) ≤ (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  exact hshift.mono_measure hmono

/-- Pointwise bound on `|fs a - fs (x', y')|` for `CmLe P 1` on a torus profile (works on same or opposite components). -/
lemma abs_sub_le_of_CmLe_torus {P : Profile} (hP : P.IsTorus) {f : ℝ × ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : CmLe P 1 f M) {a r : ℝ × ℝ} (ha : a.2 ∈ P.E) (hr : r.2 ∈ P.E) :
    |f a - f r| ≤ (2 * (1 + 1 / P.lo)) * M * √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hS : (stripOfTorus P).IsStrip := stripOfTorus_isStrip hP
  have hf_s : CmLe (stripOfTorus P) 1 f M := by
    refine ⟨?_, ?_⟩
    · simpa only [stripOfTorus_E] using hf.1
    · simpa only [stripOfTorus_E] using hf.2
  have ha_s : a.2 ∈ (stripOfTorus P).E := by simpa only [stripOfTorus_E] using ha
  have hr_s : r.2 ∈ (stripOfTorus P).E := by simpa only [stripOfTorus_E] using hr
  have h1 := abs_sub_le_of_CmLe_one hS one_pos hM hf_s (x := a.1) (x' := r.1) ha_s hr_s
  have h1' : |f a - f r| ≤ ((1 + 1) * M + 2 * M / P.lo) * √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) := by
    simpa only [div_one, stripOfTorus] using h1
  calc |f a - f r| ≤ ((1 + 1) * M + 2 * M / P.lo) * √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) := h1'
    _ = (2 * (1 + 1 / P.lo)) * M * √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) := by ring

/-- Joint integrability of the `multiOpCut` integrand over `ℝ × P.E`. -/
lemma integrable_multiOpCut_prod (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d)
    {P : Profile} (hP : P.IsTorus) {p : ℕ} (hp : 1 ≤ p)
    {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ}
    (hMfs : ∀ i, 0 ≤ Mfs i) (hMh : 0 ≤ Mh)
    (hfs : ∀ i, CmLe P 1 (fs i) (Mfs i))
    (hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict P.E)))
    (hh_bdd : ∀ r : ℝ × ℝ, r.2 ∈ P.E → |h r| ≤ Mh)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    Integrable (fun r : ℝ × ℝ =>
        ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) *
          (∏ i : Fin p, (fs i a - fs i r)) * (P.p r.2 * h r))
      (volume.prod (volume.restrict P.E)) := by
  set μE : Measure ℝ := volume.restrict P.E
  have hmeasE : MeasurableSet P.E := measurableSet_E hP.lo_pos
  obtain ⟨Mϱ, hMϱ_pos, hMϱ⟩ := gevreyBump_bdd ϱ
  obtain ⟨Mp, hMp_nn, hpc, hMp⟩ := torus_p_bdd hP
  obtain ⟨Ckp, hCkp_nn, hCkp⟩ := kpKer_bound p
  obtain ⟨hkb_cd, hkb_supp, _, _, hkb_bd⟩ := kbKer_props ϱ hd p
  obtain ⟨Ckb, hCkb_nn, hCkb⟩ := hkb_bd 0
  have hkb0 : ∀ u v, |kbKer ϱ d p u v| ≤ Ckb := fun u v => by
    have := hCkb 0 le_rfl (u, v); rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  -- Measurability
  have hmeas_kt : AEStronglyMeasurable (fun r : ℝ × ℝ => ktKer ϱ d p (a.1 - r.1) (a.2 - r.2)) (volume.prod μE) := by
    unfold ktKer
    have h1 : AEStronglyMeasurable (fun r : ℝ × ℝ => ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d))
        (volume.prod μE) :=
      ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).mul
        (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_snd).div_const d))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun r : ℝ × ℝ => kpKer p (a.1 - r.1) (a.2 - r.2)) (volume.prod μE) := by
      simpa only [div_one] using aesm_kpKer_strip one_pos p a (P := P)
    have h3 : AEStronglyMeasurable (fun r : ℝ × ℝ => kbKer ϱ d p (a.1 - r.1) (a.2 - r.2)) (volume.prod μE) :=
      (hkb_cd.continuous.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable
    exact (h1.mul h2).add h3
  have hmeas_prod : AEStronglyMeasurable (fun r : ℝ × ℝ => ∏ i : Fin p, (fs i a - fs i r)) (volume.prod μE) := by
    have hterm : ∀ i : Fin p, AEStronglyMeasurable (fun r : ℝ × ℝ => fs i a - fs i r) (volume.prod μE) := fun i => by
      have hc : ContinuousOn (fun r : ℝ × ℝ => fs i a - fs i r) (univ ×ˢ P.E) :=
        continuousOn_const.sub (hfs i).1.continuousOn
      exact (hc.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
        (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simp [aestronglyMeasurable_const]
    | insert i s hi ih =>
      have heq : (fun r : ℝ × ℝ => ∏ j ∈ insert i s, (fs j a - fs j r)) =
          fun r => (fs i a - fs i r) * ∏ j ∈ s, (fs j a - fs j r) :=
        funext fun r => Finset.prod_insert hi
      rw [heq]; exact (hterm i).mul ih
  have hmeas_p : AEStronglyMeasurable (fun r : ℝ × ℝ => P.p r.2) (volume.prod μE) :=
    (hpc.aestronglyMeasurable hmeasE).comp_snd
  have hmeas : AEStronglyMeasurable (fun r : ℝ × ℝ =>
      ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) * (∏ i : Fin p, (fs i a - fs i r)) * (P.p r.2 * h r))
      (volume.prod μE) :=
    (hmeas_kt.mul hmeas_prod).mul (hmeas_p.mul hh_meas)
  -- Dominate by `Cdom * indicator_{[-d,d]×[-2d,2d]}(a - r) * (r_dist)⁻¹`!
  let Lc : ℝ := 2 * (1 + 1 / P.lo)
  have hLc_pos : 0 < Lc := by have := hP.lo_pos; positivity
  let Cdom : ℝ := (Mϱ ^ 2 * Ckp + Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2)) *
    (∏ i : Fin p, (Lc * Mfs i)) * (Mp * Mh)
  have hCdom_nn : 0 ≤ Cdom := by
    have h1 : 0 ≤ ∏ i : Fin p, (Lc * Mfs i) := Finset.prod_nonneg fun i _ => mul_nonneg hLc_pos.le (hMfs i)
    positivity
  let domF : ℝ × ℝ → ℝ := fun r =>
    if |a.1 - r.1| ≤ d ∧ |a.2 - r.2| ≤ 2 * d then
      Cdom * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ))
    else 0
  have hdom_int : Integrable domF (volume.prod μE) :=
    ((integrable_box_inv_sqrt hd a P).const_mul Cdom).congr
      (Eventually.of_forall fun r => by dsimp only [domF]; split_ifs <;> ring)
  refine hdom_int.mono' hmeas ?_
  have hE_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r.2 ∈ P.E := by
    have h1 : ∀ᵐ y : ℝ ∂μE, y ∈ P.E := ae_restrict_mem hmeasE
    have h2 : μE P.Eᶜ = 0 := by rwa [ae_iff] at h1
    rw [ae_iff]
    have hsub : {r : ℝ × ℝ | ¬r.2 ∈ P.E} = univ ×ˢ P.Eᶜ := by ext r; simp
    rw [hsub, Measure.prod_prod, h2, mul_zero]
  have hne_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r ≠ a := by
    have hmono : (volume : Measure ℝ).prod μE ≤ (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]; exact Measure.prod_mono le_rfl Measure.restrict_le_self
    rw [ae_iff]
    exact le_antisymm ((hmono _).trans (by simp)) bot_le
  filter_upwards [hE_ae, hne_ae] with r hr hne
  by_cases hbox : |a.1 - r.1| ≤ d ∧ |a.2 - r.2| ≤ 2 * d
  · simp only [domF, hbox, and_self, ite_true, Real.norm_eq_abs]
    have hdist_pos : 0 < (a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : a.1 = r.1 := by nlinarith [sq_nonneg (a.1 - r.1), sq_nonneg (a.2 - r.2)]
      have h2 : a.2 = r.2 := by nlinarith [sq_nonneg (a.1 - r.1), sq_nonneg (a.2 - r.2)]
      exact hne (Prod.ext h1.symm h2.symm)
    have hdist_le : (a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2 ≤ 5 * d ^ 2 := by
      have h1 : (a.1 - r.1) ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbox.1 2
      have h2 : (a.2 - r.2) ^ 2 ≤ (2 * d) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbox.2 2
      nlinarith
    have hkt_bd : |ktKer ϱ d p (a.1 - r.1) (a.2 - r.2)| ≤
        (Mϱ ^ 2 * Ckp + Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2)) *
          ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
      unfold ktKer
      have h1 : |ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) * kpKer p (a.1 - r.1) (a.2 - r.2)| ≤
          Mϱ ^ 2 * Ckp * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
        rw [abs_mul, abs_mul]
        have ha1 := hMϱ ((a.1 - r.1) / d)
        have ha2 := hMϱ ((a.2 - r.2) / d)
        have hkp : |kpKer p (a.1 - r.1) (a.2 - r.2)| ≤
            Ckp * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
          have h0 := hCkp (a.1 - r.1) (a.2 - r.2) (by
            intro ⟨h01, h02⟩; exact hne (Prod.ext (by linarith) (by linarith)))
          have hpow_eq : (√((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (p + 1))⁻¹ =
              ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
            rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hdist_pos.le, ← rpow_neg hdist_pos.le]
            congr 1; push_cast; ring
          rwa [div_eq_mul_inv, hpow_eq] at h0
        have hsq : |ϱ.toFun ((a.1 - r.1) / d)| * |ϱ.toFun ((a.2 - r.2) / d)| ≤ Mϱ ^ 2 := by
          rw [sq]; exact mul_le_mul ha1 ha2 (abs_nonneg _) hMϱ_pos.le
        calc |ϱ.toFun ((a.1 - r.1) / d)| * |ϱ.toFun ((a.2 - r.2) / d)| * |kpKer p (a.1 - r.1) (a.2 - r.2)|
            ≤ Mϱ ^ 2 * (Ckp * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2))) :=
              mul_le_mul hsq hkp (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : |kbKer ϱ d p (a.1 - r.1) (a.2 - r.2)| ≤
          Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2) *
            ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
        have hpow_ge : 1 ≤ (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2) *
            ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
          rw [rpow_neg hdist_pos.le, ← div_eq_mul_inv, one_le_div (rpow_pos_of_pos hdist_pos _)]
          exact rpow_le_rpow hdist_pos.le hdist_le (by positivity)
        calc |kbKer ϱ d p (a.1 - r.1) (a.2 - r.2)|
            ≤ Ckb := hkb0 _ _
          _ = Ckb * 1 := (mul_one _).symm
          _ ≤ Ckb * ((5 * d ^ 2) ^ (((p : ℝ) + 1) / 2) *
                ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2))) :=
              mul_le_mul_of_nonneg_left hpow_ge hCkb_nn
          _ = _ := by ring
      calc |ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) * kpKer p (a.1 - r.1) (a.2 - r.2) +
              kbKer ϱ d p (a.1 - r.1) (a.2 - r.2)|
          ≤ |ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) * kpKer p (a.1 - r.1) (a.2 - r.2)| +
            |kbKer ϱ d p (a.1 - r.1) (a.2 - r.2)| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hprod_bd : |∏ i : Fin p, (fs i a - fs i r)| ≤
        (∏ i : Fin p, (Lc * Mfs i)) * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ ((p : ℝ) / 2) := by
      rw [Finset.abs_prod]
      have h1 : ∏ i : Fin p, |fs i a - fs i r| ≤
          ∏ i : Fin p, (Lc * Mfs i * √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2)) := by
        gcongr with i _
        exact abs_sub_le_of_CmLe_torus hP (hMfs i) (hfs i) ha hr
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      have hsqrt_pow : √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ p =
          ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ ((p : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hdist_pos.le]; congr 1; ring
      rwa [hsqrt_pow] at h1
    have hph_bd : |P.p r.2 * h r| ≤ Mp * Mh := by
      rw [abs_mul]; exact mul_le_mul (hMp r.2 hr) (hh_bdd r hr) (abs_nonneg _) hMp_nn
    have hrpow_comb : ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2)) *
        ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ ((p : ℝ) / 2) =
        ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ)) := by
      rw [← rpow_add hdist_pos]; congr 1; ring
    rw [abs_mul, abs_mul]
    calc |ktKer ϱ d p (a.1 - r.1) (a.2 - r.2)| * |∏ i : Fin p, (fs i a - fs i r)| * |P.p r.2 * h r|
        ≤ ((Mϱ ^ 2 * Ckp + Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2)) *
            ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2))) *
          ((∏ i : Fin p, (Lc * Mfs i)) * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ ((p : ℝ) / 2)) *
          (Mp * Mh) := by
            have h1 := mul_le_mul hkt_bd hprod_bd (abs_nonneg _) (by positivity)
            exact mul_le_mul h1 hph_bd (abs_nonneg _) (by
              have : 0 ≤ ∏ i : Fin p, (Lc * Mfs i) := Finset.prod_nonneg fun i _ => mul_nonneg hLc_pos.le (hMfs i)
              positivity)
      _ = Cdom * (((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(((p : ℝ) + 1) / 2)) *
            ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ ((p : ℝ) / 2)) := by dsimp only [Cdom]; ring
      _ = Cdom * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ)) := by rw [hrpow_comb]
  · simp only [domF, hbox, ite_false]
    have hnot : d ≤ |a.1 - r.1| ∨ 2 * d ≤ |a.2 - r.2| := by
      rw [not_and_or] at hbox
      rcases hbox with h1 | h2
      · exact Or.inl (le_of_not_ge h1)
      · exact Or.inr (le_of_not_ge h2)
    rw [ktKer_support ϱ hd p hnot, zero_mul, zero_mul, norm_zero]

/-- Exact order-`n` Taylor expansion of `Tcut ϱ d 1 P Z (P.p * h) - Tcut ϱ d 1 P 0 (P.p * h)`. -/
theorem Tcut_sub_zero_eq (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {M0 M1 : ℝ} {Z h : ℝ × ℝ → ℝ} {Mh : ℝ}
    (hSmall : SmallZ P 1 M0 M1 Z) (hM0_d : M0 ≤ d / 20)
    (hMh : 0 ≤ Mh) (hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict P.E)))
    (hh_bdd : ∀ r : ℝ × ℝ, r.2 ∈ P.E → |h r| ≤ Mh)
    {n : ℕ} (hn : 1 ≤ n) {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    Tcut ϱ d 1 P Z (fun r => P.p r.2 * h r) a - Tcut ϱ d 1 P 0 (fun r => P.p r.2 * h r) a =
      (∑ p ∈ Finset.Icc 1 n, multiOpCut ϱ d P p (fun _ => Z) h a) +
        remOpNear ϱ d P n Z h a + remOpBump ϱ d P n Z h a := by
  set μE : Measure ℝ := volume.restrict P.E
  have hmeasE : MeasurableSet P.E := measurableSet_E hP.lo_pos
  obtain ⟨Mϱ, hMϱ_pos, hMϱ⟩ := gevreyBump_bdd ϱ
  obtain ⟨Mp, hMp_nn, hpc, hMp⟩ := torus_p_bdd hP
  -- Helper: integrability of `Gcut ϱ d (a.1 - r.1, a.2 - r.2 + Δ) * (P.p r.2 * h r)` on `ℝ × P.E`!
  have hint_Tcut : ∀ W : ℝ × ℝ → ℝ, SmallZ P 1 M0 M1 W →
      Integrable (fun r : ℝ × ℝ =>
        Gcut ϱ d (a.1 - r.1, a.2 - r.2 + W a - W r) * (P.p r.2 * h r)) (volume.prod μE) := fun W hW => by
    have hW_meas : AEStronglyMeasurable (fun r : ℝ × ℝ => W r) (volume.prod μE) :=
      (hW.bound1.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
        (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
    have hG_meas : AEStronglyMeasurable (fun r : ℝ × ℝ => Gcut ϱ d (a.1 - r.1, a.2 - r.2 + W a - W r))
        (volume.prod μE) := by
      unfold Gcut
      have h1 : AEStronglyMeasurable (fun r : ℝ × ℝ =>
          ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2 + W a - W r) / d)) (volume.prod μE) :=
        (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).aestronglyMeasurable.mul
          ((ϱ.smooth.continuous.comp (continuous_id.div_const d)).comp_aestronglyMeasurable
            ((((continuous_const.sub continuous_snd).add continuous_const).aestronglyMeasurable).sub hW_meas))
      have h2 : AEStronglyMeasurable (fun r : ℝ × ℝ =>
          2 * π * √((a.1 - r.1) ^ 2 + (a.2 - r.2 + W a - W r) ^ 2)) (volume.prod μE) :=
        aestronglyMeasurable_const.mul
          (Real.continuous_sqrt.comp_aestronglyMeasurable
            (((continuous_const.sub continuous_fst).pow 2).aestronglyMeasurable.add
              (((((continuous_const.sub continuous_snd).add continuous_const).aestronglyMeasurable).sub hW_meas).pow 2)))
      exact (h1.mul h2.aemeasurable.inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun r => by simp only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv])
    have hmeas : AEStronglyMeasurable (fun r : ℝ × ℝ =>
        Gcut ϱ d (a.1 - r.1, a.2 - r.2 + W a - W r) * (P.p r.2 * h r)) (volume.prod μE) :=
      hG_meas.mul ((hpc.aestronglyMeasurable hmeasE).comp_snd.mul hh_meas)
    -- Bound using `|W a - W r| ≤ √((a.1 - r.1)² + (a.2 - r.2)²) / 4`!
    have hLip_W : ∀ r : ℝ × ℝ, r.2 ∈ P.E → |W a - W r| ≤ √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) / 4 := fun r hr => by
      have hS := stripOfTorus_isStrip hP
      have hWs : SmallZ (stripOfTorus P) 1 M0 M1 W :=
        ⟨hW.M0_nonneg, hW.M1_nonneg, hW.bound0, hW.bound1, hW.small0, hW.small1⟩
      have h1 := SmallZ.abs_sub_le_quarter hS one_pos hWs (by simpa [stripOfTorus_E] using ha)
        (by simpa [stripOfTorus_E] using hr)
      simpa only [div_one] using h1
    let Cg : ℝ := Mϱ ^ 2 / π * (Mp * Mh)
    have hCg_nn : 0 ≤ Cg := by positivity
    let domG : ℝ × ℝ → ℝ := fun r =>
      if |a.1 - r.1| ≤ d ∧ |a.2 - r.2| ≤ 2 * d then
        Cg * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ))
      else 0
    have hdom_int : Integrable domG (volume.prod μE) :=
      ((integrable_box_inv_sqrt hd a P).const_mul Cg).congr
        (Eventually.of_forall fun r => by dsimp only [domG]; split_ifs <;> ring)
    refine hdom_int.mono' hmeas ?_
    have hE_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r.2 ∈ P.E := by
      have h1 : ∀ᵐ y : ℝ ∂μE, y ∈ P.E := ae_restrict_mem hmeasE
      have h2 : μE P.Eᶜ = 0 := by rwa [ae_iff] at h1
      rw [ae_iff]; have hsub : {r : ℝ × ℝ | ¬r.2 ∈ P.E} = univ ×ˢ P.Eᶜ := by ext r; simp
      rw [hsub, Measure.prod_prod, h2, mul_zero]
    have hne_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r ≠ a := by
      have hmono : (volume : Measure ℝ).prod μE ≤ (volume : Measure (ℝ × ℝ)) := by
        rw [Measure.volume_eq_prod]; exact Measure.prod_mono le_rfl Measure.restrict_le_self
      rw [ae_iff]; exact le_antisymm ((hmono _).trans (by simp)) bot_le
    filter_upwards [hE_ae, hne_ae] with r hr hne
    have hΔ_bd : |W a - W r| ≤ d / 10 := by
      have h1 := hW.bound0 a ⟨trivial, ha⟩
      have h2 := hW.bound0 r ⟨trivial, hr⟩
      have := abs_sub (W a) (W r); linarith
    obtain ⟨rb, hrb, hzero⟩ := ϱ.support
    by_cases hbox : |a.1 - r.1| ≤ d ∧ |a.2 - r.2| ≤ 2 * d
    · simp only [domG, hbox, and_self, ite_true, Real.norm_eq_abs, abs_mul]
      have hdist_pos : 0 < √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) := by
        refine Real.sqrt_pos.mpr ?_
        by_contra hle; push Not at hle
        exact hne (Prod.ext (by nlinarith [sq_nonneg (a.1 - r.1), sq_nonneg (a.2 - r.2)])
          (by nlinarith [sq_nonneg (a.1 - r.1), sq_nonneg (a.2 - r.2)]))
      have hdist_shift : √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) / 2 ≤
          √((a.1 - r.1) ^ 2 + (a.2 - r.2 + W a - W r) ^ 2) := by
        have hlip := hLip_W r hr
        have htri : √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ≤
            √((a.1 - r.1) ^ 2 + (a.2 - r.2 + W a - W r) ^ 2) + |W a - W r| := by
          have hsq : (a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2 ≤
              (√((a.1 - r.1) ^ 2 + (a.2 - r.2 + W a - W r) ^ 2) + |W a - W r|) ^ 2 := by
            have hcs : |a.2 - r.2 + W a - W r| ≤ √((a.1 - r.1) ^ 2 + (a.2 - r.2 + W a - W r) ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (a.1 - r.1)])
            have habs : -((a.2 - r.2 + W a - W r) * (W a - W r)) ≤
                |a.2 - r.2 + W a - W r| * |W a - W r| := by
              rw [← abs_mul]; exact neg_le_abs _
            have h1 : (a.2 - r.2) ^ 2 = (a.2 - r.2 + W a - W r) ^ 2 - 2 * (a.2 - r.2 + W a - W r) * (W a - W r) +
                (W a - W r) ^ 2 := by ring
            have h2 : √((a.1 - r.1) ^ 2 + (a.2 - r.2 + W a - W r) ^ 2) ^ 2 =
                (a.1 - r.1) ^ 2 + (a.2 - r.2 + W a - W r) ^ 2 := Real.sq_sqrt (by positivity)
            nlinarith [sq_abs (W a - W r), abs_nonneg (W a - W r)]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
        linarith
      have hG_bd : |Gcut ϱ d (a.1 - r.1, a.2 - r.2 + W a - W r)| ≤
          (Mϱ ^ 2 / π) * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        unfold Gcut
        have hsqrt_shift_pos : 0 < √((a.1 - r.1) ^ 2 + (a.2 - r.2 + W a - W r) ^ 2) :=
          lt_of_lt_of_le (by positivity) hdist_shift
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * π),
          abs_of_pos hsqrt_shift_pos]
        have hnum : |ϱ.toFun ((a.1 - r.1) / d)| * |ϱ.toFun ((a.2 - r.2 + W a - W r) / d)| ≤ Mϱ ^ 2 := by
          rw [sq]; exact mul_le_mul (hMϱ _) (hMϱ _) (abs_nonneg _) hMϱ_pos.le
        have hden : π * √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ≤
            2 * π * √((a.1 - r.1) ^ 2 + (a.2 - r.2 + W a - W r) ^ 2) := by
          nlinarith [pi_pos]
        have hrpow : ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ)) =
            (√((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← rpow_neg (by positivity)]
        rw [hrpow, ← div_eq_mul_inv, div_div]
        exact div_le_div₀ (by positivity) hnum (by positivity) hden
      calc |Gcut ϱ d (a.1 - r.1, a.2 - r.2 + W a - W r)| * (|P.p r.2| * |h r|)
          ≤ ((Mϱ ^ 2 / π) * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ))) * (Mp * Mh) :=
            mul_le_mul hG_bd (mul_le_mul (hMp r.2 hr) (hh_bdd r hr) (abs_nonneg _) hMp_nn) (by positivity) (by positivity)
        _ = Cg * ((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) ^ (-(1 / 2 : ℝ)) := by dsimp only [Cg]; ring
    · simp only [domG, hbox, ite_false]
      rw [not_and_or] at hbox
      have hG0 : Gcut ϱ d (a.1 - r.1, a.2 - r.2 + W a - W r) = 0 := by
        rcases hbox with h1 | h2
        · push Not at h1
          have hgt : rb ≤ |(a.1 - r.1) / d| := le_trans hrb.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact h1.le)
          simp [Gcut, hzero _ hgt]
        · push Not at h2
          have hshift_ge : d ≤ |a.2 - r.2 + W a - W r| := by
            have htri := abs_sub (a.2 - r.2 + W a - W r) (W a - W r)
            rw [show a.2 - r.2 + W a - W r - (W a - W r) = a.2 - r.2 by ring] at htri
            linarith
          have hgt : rb ≤ |(a.2 - r.2 + W a - W r) / d| := le_trans hrb.le
            (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact hshift_ge)
          simp [Gcut, hzero _ hgt]
      rw [hG0, zero_mul, norm_zero]
  have hZ0_small : SmallZ P 1 M0 M1 (0 : ℝ × ℝ → ℝ) :=
    ⟨hSmall.M0_nonneg, hSmall.M1_nonneg, fun _ _ => by simp [hSmall.M0_nonneg],
      CmLe_zero 1 hSmall.M1_nonneg, hSmall.small0, hSmall.small1⟩
  have hint_Z := hint_Tcut Z hSmall
  have hint_0 := hint_Tcut 0 hZ0_small
  have hint_near_rem : Integrable (fun r : ℝ × ℝ =>
      ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
        remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r)) (volume.prod μE) := by
    -- Dominated by `Mϱ² * |remKer n ...| * Mp * Mh`! Reuse `integrable_remOpStrip_prod` on `stripOfTorus P`!
    have hS := stripOfTorus_isStrip hP
    have hc0 : 0 < P.b 0 - P.b π := torus_b_zero_sub_pi_pos hP
    have hSmall_s : SmallZ (stripOfTorus P) 1 M0 M1 Z :=
      ⟨hSmall.M0_nonneg, hSmall.M1_nonneg, hSmall.bound0, hSmall.bound1, hSmall.small0, hSmall.small1⟩
    have hi_strip := integrable_remOpStrip_prod hS one_pos hn hSmall_s hMh
      (by simpa only [stripOfTorus_E] using hh_meas)
      (by simpa only [stripOfTorus_E] using hh_bdd) (by simpa only [stripOfTorus_E] using ha)
    simp only [stripOfTorus_E, div_one] at hi_strip
    have hmeas_g : AEStronglyMeasurable (fun r : ℝ × ℝ =>
        ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
          remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r)) (volume.prod μE) := by
      have h1 : AEStronglyMeasurable (fun r : ℝ × ℝ => ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d))
          (volume.prod μE) :=
        ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).mul
          (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_snd).div_const d))).aestronglyMeasurable
      have h2 := hi_strip.aestronglyMeasurable.const_mul (P.b 0 - P.b π)
      have h2' : AEStronglyMeasurable (fun r : ℝ × ℝ => remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r))
          (volume.prod μE) := by
        refine h2.congr ?_
        have hE_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r.2 ∈ P.E := by
          have h1' : ∀ᵐ y : ℝ ∂μE, y ∈ P.E := ae_restrict_mem hmeasE
          have h2' : μE P.Eᶜ = 0 := by rwa [ae_iff] at h1'
          rw [ae_iff]; have hsub : {r : ℝ × ℝ | ¬r.2 ∈ P.E} = univ ×ˢ P.Eᶜ := by ext r; simp
          rw [hsub, Measure.prod_prod, h2', mul_zero]
        filter_upwards [hE_ae] with r hr
        have hr_pi : |r.2| ≤ π := (lt_of_le_of_lt hr.2 hP.hi_lt_pi).le
        rw [stripOfTorus_p hP hr_pi]; field_simp [hc0.ne']
      exact (h1.mul h2').congr (Eventually.of_forall fun r => by simp only [Pi.mul_apply]; ring)
    refine (hi_strip.norm.const_mul (Mϱ ^ 2 * (P.b 0 - P.b π))).mono' hmeas_g ?_
    have hE_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r.2 ∈ P.E := by
      have h1' : ∀ᵐ y : ℝ ∂μE, y ∈ P.E := ae_restrict_mem hmeasE
      have h2' : μE P.Eᶜ = 0 := by rwa [ae_iff] at h1'
      rw [ae_iff]; have hsub : {r : ℝ × ℝ | ¬r.2 ∈ P.E} = univ ×ˢ P.Eᶜ := by ext r; simp
      rw [hsub, Measure.prod_prod, h2', mul_zero]
    filter_upwards [hE_ae] with r hr
    have hr_pi : |r.2| ≤ π := (lt_of_le_of_lt hr.2 hP.hi_lt_pi).le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, stripOfTorus_p hP hr_pi]
    have h1 : |ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d)| ≤ Mϱ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hMϱ _) (hMϱ _) (abs_nonneg _) hMϱ_pos.le
    have h2 : |remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 / (P.b 0 - P.b π) * h r)| *
        (P.b 0 - P.b π) = |remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r)| := by
      calc |remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 / (P.b 0 - P.b π) * h r)| * (P.b 0 - P.b π)
          = |remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 / (P.b 0 - P.b π) * h r)| * |P.b 0 - P.b π| := by
            rw [abs_of_pos hc0]
        _ = |remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 / (P.b 0 - P.b π) * h r) * (P.b 0 - P.b π)| :=
            (abs_mul _ _).symm
        _ = |remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r)| := by
            congr 1; field_simp [hc0.ne']
    rw [abs_mul]
    calc |ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) * remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r)| *
            |P.p r.2 * h r|
        = |ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d)| *
            |remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r)| := by
          simp only [abs_mul]; ring
      _ ≤ Mϱ ^ 2 * |remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = Mϱ ^ 2 * (P.b 0 - P.b π) *
            |remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 / (P.b 0 - P.b π) * h r)| := by
          rw [← h2]; ring
  have hint_bump_rem : Integrable (fun r : ℝ × ℝ =>
      kbRem ϱ d n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (Z a - Z r) ^ (n + 1) * (P.p r.2 * h r)) (volume.prod μE) := by
    obtain ⟨hbr_cd, hbr_supp, _, _, hbr_bd⟩ := kbRem_props ϱ hd n
    obtain ⟨Cbr, hCbr_nn, hCbr⟩ := hbr_bd 0
    have hmeas_br : AEStronglyMeasurable (fun r : ℝ × ℝ =>
        kbRem ϱ d n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (Z a - Z r) ^ (n + 1) * (P.p r.2 * h r)) (volume.prod μE) := by
      have hZ_meas : AEStronglyMeasurable (fun r : ℝ × ℝ => Z r) (volume.prod μE) :=
        (hSmall.bound1.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
          (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
      have harg : AEStronglyMeasurable (fun r : ℝ × ℝ => ((a.1 - r.1, a.2 - r.2), Z a - Z r)) (volume.prod μE) :=
        (((continuous_const.sub continuous_fst).aestronglyMeasurable).prodMk
          (continuous_const.sub continuous_snd).aestronglyMeasurable).prodMk
          (aestronglyMeasurable_const.sub hZ_meas)
      exact ((hbr_cd.continuous.comp_aestronglyMeasurable harg).mul
        ((aestronglyMeasurable_const.sub hZ_meas).pow (n + 1))).mul
        ((hpc.aestronglyMeasurable hmeasE).comp_snd.mul hh_meas)
    let Cdom : ℝ := Cbr * (d / 10) ^ (n + 1) * (Mp * Mh)
    have hdom_int : Integrable (Set.indicator (Icc (a.1 - d) (a.1 + d) ×ˢ P.E) (fun _ : ℝ × ℝ => Cdom))
        (volume.prod μE) := by
      rw [integrable_indicator_iff (measurableSet_Icc.prod hmeasE)]
      have hE_fin : μE P.E < ⊤ := by
        dsimp only [μE]
        rw [Measure.restrict_apply hmeasE, Set.inter_self]
        have hEc : IsCompact P.E := by
          rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
        exact hEc.measure_lt_top
      have hfin : (volume.prod μE) (Icc (a.1 - d) (a.1 + d) ×ˢ P.E) < ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Icc_lt_top hE_fin
      exact integrableOn_const hfin.ne
    refine hdom_int.mono' hmeas_br ?_
    have hE_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r.2 ∈ P.E := by
      have h1' : ∀ᵐ y : ℝ ∂μE, y ∈ P.E := ae_restrict_mem hmeasE
      have h2' : μE P.Eᶜ = 0 := by rwa [ae_iff] at h1'
      rw [ae_iff]; have hsub : {r : ℝ × ℝ | ¬r.2 ∈ P.E} = univ ×ˢ P.Eᶜ := by ext r; simp
      rw [hsub, Measure.prod_prod, h2', mul_zero]
    filter_upwards [hE_ae] with r hr
    by_cases hx : |a.1 - r.1| ≤ d
    · have hmem : r ∈ Icc (a.1 - d) (a.1 + d) ×ˢ P.E :=
        ⟨⟨by linarith [(abs_le.mp hx).2], by linarith [(abs_le.mp hx).1]⟩, hr⟩
      rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have hΔ : |Z a - Z r| ≤ d / 10 := by
        have h1 := hSmall.bound0 a ⟨trivial, ha⟩
        have h2 := hSmall.bound0 r ⟨trivial, hr⟩
        have := abs_sub (Z a) (Z r); linarith
      have h0 := hCbr 0 le_rfl ((a.1 - r.1, a.2 - r.2), Z a - Z r)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      have hpow_le : |Z a - Z r| ^ (n + 1) ≤ (d / 10) ^ (n + 1) := pow_le_pow_left₀ (abs_nonneg _) hΔ _
      have hbr_le : |kbRem ϱ d n (a.1 - r.1) (a.2 - r.2) (Z a - Z r)| * |Z a - Z r| ^ (n + 1) ≤
          Cbr * (d / 10) ^ (n + 1) :=
        mul_le_mul h0 hpow_le (by positivity) hCbr_nn
      have hph_le : |P.p r.2 * h r| ≤ Mp * Mh := by
        rw [abs_mul]; exact mul_le_mul (hMp r.2 hr) (hh_bdd r hr) (abs_nonneg _) hMp_nn
      exact mul_le_mul hbr_le hph_le (abs_nonneg _) (by positivity)
    · push Not at hx
      rw [hbr_supp (a.1 - r.1) (a.2 - r.2) (Z a - Z r) (Or.inl hx.le), zero_mul, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by dsimp only [Cdom]; positivity) _
  -- Combine via joint `integral_prod` on `volume.prod μE`!
  have hTcut_eq_prod : ∀ W : ℝ × ℝ → ℝ, SmallZ P 1 M0 M1 W →
      Tcut ϱ d 1 P W (fun r => P.p r.2 * h r) a =
        ∫ r : ℝ × ℝ, Gcut ϱ d (a.1 - r.1, a.2 - r.2 + W a - W r) * (P.p r.2 * h r) ∂(volume.prod μE) := fun W hW => by
    unfold Tcut
    rw [MeasureTheory.integral_prod _ (hint_Tcut W hW)]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
    refine setIntegral_congr_fun hmeasE fun y' _ => by simp only [div_one]
  rw [hTcut_eq_prod Z hSmall, hTcut_eq_prod 0 hZ0_small, ← integral_sub hint_Z hint_0]
  have hint_cut : ∀ p ∈ Finset.Icc 1 n,
      Integrable (fun r : ℝ × ℝ => ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) *
        (∏ _i : Fin p, (Z a - Z r)) * (P.p r.2 * h r)) (volume.prod μE) := fun p hp =>
    integrable_multiOpCut_prod ϱ hd hP (Finset.mem_Icc.mp hp).1 (fun _ => hSmall.M1_nonneg) hMh
      (fun _ => hSmall.bound1) hh_meas hh_bdd ha
  have hR_prod : (∑ p ∈ Finset.Icc 1 n, multiOpCut ϱ d P p (fun _ => Z) h a) +
      remOpNear ϱ d P n Z h a + remOpBump ϱ d P n Z h a =
      ∫ r : ℝ × ℝ,
        ((∑ p ∈ Finset.Icc 1 n, ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) * (∏ _i : Fin p, (Z a - Z r)) * (P.p r.2 * h r)) +
          ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) * remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r) +
          kbRem ϱ d n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (Z a - Z r) ^ (n + 1) * (P.p r.2 * h r)) ∂(volume.prod μE) := by
    have hsum_eq : ∑ p ∈ Finset.Icc 1 n, multiOpCut ϱ d P p (fun _ => Z) h a =
        ∫ r : ℝ × ℝ, (∑ p ∈ Finset.Icc 1 n, ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) *
          (∏ _i : Fin p, (Z a - Z r)) * (P.p r.2 * h r)) ∂(volume.prod μE) := by
      rw [integral_finset_sum' _ _ hint_cut]
      refine Finset.sum_congr rfl fun p hp => ?_
      unfold multiOpCut
      exact (MeasureTheory.integral_prod _ (hint_cut p hp)).symm
    have hnr_eq : remOpNear ϱ d P n Z h a =
        ∫ r : ℝ × ℝ, ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
          remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r) ∂(volume.prod μE) :=
      (MeasureTheory.integral_prod _ hint_near_rem).symm
    have hbr_eq : remOpBump ϱ d P n Z h a =
        ∫ r : ℝ × ℝ, kbRem ϱ d n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) *
          (Z a - Z r) ^ (n + 1) * (P.p r.2 * h r) ∂(volume.prod μE) :=
      (MeasureTheory.integral_prod _ hint_bump_rem).symm
    have hsum_int : Integrable (fun r : ℝ × ℝ => ∑ p ∈ Finset.Icc 1 n,
        ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) * (∏ _i : Fin p, (Z a - Z r)) * (P.p r.2 * h r)) (volume.prod μE) :=
      integrable_finset_sum' _ _ hint_cut
    have h12 : (∫ r : ℝ × ℝ, (∑ p ∈ Finset.Icc 1 n, ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) *
          (∏ _i : Fin p, (Z a - Z r)) * (P.p r.2 * h r)) ∂(volume.prod μE)) +
        (∫ r : ℝ × ℝ, ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
          remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r) ∂(volume.prod μE)) =
        ∫ r : ℝ × ℝ, ((∑ p ∈ Finset.Icc 1 n, ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) *
            (∏ _i : Fin p, (Z a - Z r)) * (P.p r.2 * h r)) +
          ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
            remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r)) ∂(volume.prod μE) :=
      (integral_add hsum_int hint_near_rem).symm
    have h123 : (∫ r : ℝ × ℝ, ((∑ p ∈ Finset.Icc 1 n, ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) *
            (∏ _i : Fin p, (Z a - Z r)) * (P.p r.2 * h r)) +
          ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
            remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r)) ∂(volume.prod μE)) +
        (∫ r : ℝ × ℝ, kbRem ϱ d n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) *
          (Z a - Z r) ^ (n + 1) * (P.p r.2 * h r) ∂(volume.prod μE)) =
        ∫ r : ℝ × ℝ, ((∑ p ∈ Finset.Icc 1 n, ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) *
            (∏ _i : Fin p, (Z a - Z r)) * (P.p r.2 * h r)) +
          ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
            remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (P.p r.2 * h r) +
          kbRem ϱ d n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) *
            (Z a - Z r) ^ (n + 1) * (P.p r.2 * h r)) ∂(volume.prod μE) :=
      (integral_add (hsum_int.add hint_near_rem) hint_bump_rem).symm
    rw [hsum_eq, hnr_eq, hbr_eq, h12, h123]
  rw [hR_prod]
  refine MeasureTheory.integral_congr_ae ?_
  have hE_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r.2 ∈ P.E := by
    have h1' : ∀ᵐ y : ℝ ∂μE, y ∈ P.E := ae_restrict_mem hmeasE
    have h2' : μE P.Eᶜ = 0 := by rwa [ae_iff] at h1'
    rw [ae_iff]; have hsub : {r : ℝ × ℝ | ¬r.2 ∈ P.E} = univ ×ˢ P.Eᶜ := by ext r; simp
    rw [hsub, Measure.prod_prod, h2', mul_zero]
  have hne_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod μE), r ≠ a := by
    have hmono : (volume : Measure ℝ).prod μE ≤ (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]; exact Measure.prod_mono le_rfl Measure.restrict_le_self
    rw [ae_iff]; exact le_antisymm ((hmono _).trans (by simp)) bot_le
  filter_upwards [hE_ae, hne_ae] with r hr hne
  have hΔ_le : |Z a - Z r| ≤ d / 10 := by
    have h1 := hSmall.bound0 a ⟨trivial, ha⟩
    have h2 := hSmall.bound0 r ⟨trivial, hr⟩
    have := abs_sub (Z a) (Z r); linarith
  have hΔ_quarter : |Z a - Z r| ≤ √((a.1 - r.1) ^ 2 + (a.2 - r.2) ^ 2) / 4 := by
    have hS := stripOfTorus_isStrip hP
    have hSmall_s : SmallZ (stripOfTorus P) 1 M0 M1 Z :=
      ⟨hSmall.M0_nonneg, hSmall.M1_nonneg, hSmall.bound0, hSmall.bound1, hSmall.small0, hSmall.small1⟩
    have h1 := SmallZ.abs_sub_le_quarter hS one_pos hSmall_s (by simpa [stripOfTorus_E] using ha)
      (by simpa [stripOfTorus_E] using hr)
    simpa only [div_one] using h1
  have hne0 : ¬(a.1 - r.1 = 0 ∧ a.2 - r.2 = 0) := fun ⟨h01, h02⟩ =>
    hne (Prod.ext (by linarith) (by linarith))
  have hG_split := Gcut_sub_eq_deltaKer_add_Kbump ϱ hd (u := a.1 - r.1) (v := a.2 - r.2) (Δ := Z a - Z r) hΔ_le
  have hdk_tay := deltaKer_eq_sum_add_rem n hne0 hΔ_quarter
  have hkb_tay := Kbump_taylor_eq ϱ hd n (a.1 - r.1) (a.2 - r.2) (Z a - Z r)
  simp only [Pi.zero_apply, add_zero, sub_zero]
  rw [show a.2 - r.2 + Z a - Z r = a.2 - r.2 + (Z a - Z r) by ring, ← sub_mul, hG_split, hdk_tay, hkb_tay]
  have hprod_pow : ∀ p : ℕ, (∏ _i : Fin p, (Z a - Z r)) = (Z a - Z r) ^ p := fun p => by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod_pow, ktKer, add_mul, Finset.sum_add_distrib, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  have hA : ∑ p ∈ Finset.Icc 1 n, ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
        (kpKer p (a.1 - r.1) (a.2 - r.2) * (Z a - Z r) ^ p) * (P.p r.2 * h r) =
      ∑ p ∈ Finset.Icc 1 n, ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
        kpKer p (a.1 - r.1) (a.2 - r.2) * (Z a - Z r) ^ p * (P.p r.2 * h r) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hA]; ring

/-- Helper: `iteratedDeriv` of a `ℝ × ℝ`-valued smooth function along the second argument. -/
lemma iteratedDeriv_prod_eq_fst_snd {g : ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (m : ℕ) (t : ℝ) :
    iteratedDeriv m g t = (iteratedDeriv m (fun s => (g s).1) t, iteratedDeriv m (fun s => (g s).2) t) := by
  induction m generalizing t with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
    have h_eq : iteratedDeriv m g = fun s => (iteratedDeriv m (fun r => (g r).1) s,
        iteratedDeriv m (fun r => (g r).2) s) := funext ih
    rw [iteratedDeriv_succ, h_eq, iteratedDeriv_succ, iteratedDeriv_succ]
    have hm_lt : ((m : ℕ) : WithTop ℕ∞) < (∞ : WithTop ℕ∞) :=
      WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m)
    have hd1 : DifferentiableAt ℝ (iteratedDeriv m (fun r => (g r).1)) t :=
      ((contDiff_fst.comp hg).differentiable_iteratedDeriv m hm_lt).differentiableAt
    have hd2 : DifferentiableAt ℝ (iteratedDeriv m (fun r => (g r).2)) t :=
      ((contDiff_snd.comp hg).differentiable_iteratedDeriv m hm_lt).differentiableAt
    exact (hd1.hasDerivAt.prodMk hd2.hasDerivAt).deriv

/-- Helper: `iteratedDeriv` in the second coordinate of `Φfar ϱ d` equals `iteratedFDeriv` evaluated on `(0, 1)`. -/
lemma iteratedDeriv_snd_Φfar (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    (m : ℕ) (u v t : ℝ) :
    iteratedDeriv m (fun s => Φfar ϱ d (u, v + s)) t =
      iteratedFDeriv ℝ m (Φfar ϱ d) (u, v + t) (fun _ : Fin m => ((0 : ℝ), (1 : ℝ))) := by
  have hΦ_cd : ContDiff ℝ ∞ (Φfar ϱ d) := (Φfar_contDiff_and_bound ϱ hd hd').1
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hcomp : (fun s : ℝ => Φfar ϱ d (u, v + s)) = (fun w : ℝ × ℝ => Φfar ϱ d (w + (u, v))) ∘ L :=
    funext fun s => by simp [L, add_comm]
  have htr : ContDiff ℝ m (fun w : ℝ × ℝ => Φfar ϱ d (w + (u, v))) :=
    (hΦ_cd.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp, L.iteratedFDeriv_comp_right htr t le_rfl]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_comp_add_right]
  have harg : L t + (u, v) = (u, v + t) := by ext <;> simp [L, add_comm]
  rw [harg]; rfl

/-- Helper: continuity of `(u, v, t) ↦ iteratedDeriv m (s ↦ Φfar ϱ d (u, v + s)) t`. -/
lemma Φfar_iteratedDeriv_continuous (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4) (m : ℕ) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => iteratedDeriv m (fun s => Φfar ϱ d (p.1.1, p.1.2 + s)) p.2) := by
  have hΦ_cd : ContDiff ℝ ∞ (Φfar ϱ d) := (Φfar_contDiff_and_bound ϱ hd hd').1
  have heq : (fun p : (ℝ × ℝ) × ℝ => iteratedDeriv m (fun s => Φfar ϱ d (p.1.1, p.1.2 + s)) p.2) =
      fun p => iteratedFDeriv ℝ m (Φfar ϱ d) (p.1.1, p.1.2 + p.2) (fun _ => (0, 1)) :=
    funext fun ⟨⟨u, v⟩, t⟩ => iteratedDeriv_snd_Φfar ϱ hd hd' m u v t
  rw [heq]
  have hcd_m : Continuous (iteratedFDeriv ℝ m (Φfar ϱ d)) := hΦ_cd.continuous_iteratedFDeriv (m := m) (by simp)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × ℝ) (ℝ × ℝ)
      (fun _ : Fin m => ((0 : ℝ), (1 : ℝ)))).continuous.comp
    (hcd_m.comp (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd))))

/-- Helper: integrability on `P.E` and interval integrability on `[-π, π]` from joint continuity. -/
lemma torus_compact_int_of_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Profile} (hP : P.IsTorus)
    {F : ℝ × ℝ → E} (hFc : ContinuousOn F (Icc (-π) π ×ˢ P.E)) :
    (∀ x' ∈ Icc (-π) π, IntegrableOn (fun y' => F (x', y')) P.E) ∧
    IntervalIntegrable (fun x' => ∫ y' in P.E, F (x', y')) volume (-π) π := by
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  obtain ⟨MF, hMF⟩ := (isCompact_Icc.prod hE_comp).exists_bound_of_continuousOn hFc
  refine ⟨fun x' hx' => (hFc.comp (continuousOn_const.prodMk continuousOn_id)
    (fun y' hy' => ⟨hx', hy'⟩)).integrableOn_compact hE_comp, ?_⟩
  have hc_x : ContinuousOn (fun x' => ∫ y' in P.E, F (x', y')) (Icc (-π) π) := by
    refine continuousOn_of_dominated (bound := fun _ => max MF 0) ?_ ?_
      (integrableOn_const hE_comp.measure_lt_top.ne) ?_
    · intro x' hx'
      exact (hFc.comp (continuousOn_const.prodMk continuousOn_id)
        (fun y' hy' => ⟨hx', hy'⟩)).aestronglyMeasurable (measurableSet_E hP.lo_pos)
    · intro x' hx'
      refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' hy' => ?_)
      exact (hMF (x', y') ⟨hx', hy'⟩).trans (le_max_left _ _)
    · refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' hy' => ?_)
      exact hFc.comp (continuousOn_id.prodMk continuousOn_const) fun x' hx' => ⟨hx', hy'⟩
  exact hc_x.intervalIntegrable_of_Icc (by linarith [pi_pos])

/-- Helper: `taylor_integral_rem` for a `ℝ × ℝ`-valued smooth function. -/
lemma taylor_integral_rem_prod {g : ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) (Δ : ℝ) :
    g Δ = g 0 +
      (∑ p ∈ Finset.Icc 1 n, ((p.factorial : ℝ)⁻¹ * Δ ^ p) • iteratedDeriv p g 0) +
      ((n.factorial : ℝ)⁻¹ * Δ ^ (n + 1)) •
        ∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedDeriv (n + 1) g (t * Δ) := by
  have h1 := taylor_integral_rem (f := fun s => (g s).1) (R := |Δ|) (abs_nonneg Δ) n
    (fun t _ => ((contDiff_fst.comp hg).contDiffAt).of_le (by simp)) le_rfl
  have h2 := taylor_integral_rem (f := fun s => (g s).2) (R := |Δ|) (abs_nonneg Δ) n
    (fun t _ => ((contDiff_snd.comp hg).contDiffAt).of_le (by simp)) le_rfl
  have hcont_rem : Continuous (fun t : ℝ => (1 - t) ^ n • iteratedDeriv (n + 1) g (t * Δ)) :=
    ((continuous_const.sub continuous_id).pow n).smul
      ((hg.continuous_iteratedDeriv (n + 1) (by simp)).comp (continuous_id.mul continuous_const))
  have hint_prod : IntervalIntegrable (fun t : ℝ => (1 - t) ^ n • iteratedDeriv (n + 1) g (t * Δ)) volume 0 1 :=
    hcont_rem.intervalIntegrable 0 1
  have hI_fst : (∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedDeriv (n + 1) g (t * Δ)).1 =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * iteratedDeriv (n + 1) (fun s => (g s).1) (t * Δ) := by
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hint_prod
    simpa only [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul,
      iteratedDeriv_prod_eq_fst_snd hg] using h.symm
  have hI_snd : (∫ t in (0 : ℝ)..1, (1 - t) ^ n • iteratedDeriv (n + 1) g (t * Δ)).2 =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n * iteratedDeriv (n + 1) (fun s => (g s).2) (t * Δ) := by
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hint_prod
    simpa only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul,
      iteratedDeriv_prod_eq_fst_snd hg] using h.symm
  have hsum_shift : ∀ (F : ℕ → ℝ),
      ∑ p ∈ Finset.range (n + 1), F p = F 0 + ∑ p ∈ Finset.Icc 1 n, F p := fun F => by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    symm
    refine Finset.sum_nbij' (fun p => p - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_Icc] at hp; rw [Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro p hp; rw [Finset.mem_Icc] at hp; omega
    · intro k _; omega
    · intro p hp; rw [Finset.mem_Icc] at hp; rw [show p - 1 + 1 = p by omega]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sum]
    rw [hI_fst]
    simp_rw [iteratedDeriv_prod_eq_fst_snd hg]
    rw [hsum_shift] at h1
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
      iteratedDeriv_zero] at h1
    have hsum_eq : ∑ p ∈ Finset.Icc 1 n, ((p.factorial : ℝ)⁻¹ * Δ ^ p) *
          iteratedDeriv p (fun s => (g s).1) 0 =
        ∑ p ∈ Finset.Icc 1 n, (p.factorial : ℝ)⁻¹ * iteratedDeriv p (fun s => (g s).1) 0 * Δ ^ p :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq]; linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sum]
    rw [hI_snd]
    simp_rw [iteratedDeriv_prod_eq_fst_snd hg]
    rw [hsum_shift] at h2
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_mul,
      iteratedDeriv_zero] at h2
    have hsum_eq : ∑ p ∈ Finset.Icc 1 n, ((p.factorial : ℝ)⁻¹ * Δ ^ p) *
          iteratedDeriv p (fun s => (g s).2) 0 =
        ∑ p ∈ Finset.Icc 1 n, (p.factorial : ℝ)⁻¹ * iteratedDeriv p (fun s => (g s).2) 0 * Δ ^ p :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq]; linarith

/-- Helper: joint continuity of the `remOpFar` integrand on `[-π, π] × P.E`. -/
lemma torus_remOpFar_integrand_cont (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {Z : ℝ × ℝ → ℝ} (hZ_cont : ContinuousOn Z (univ ×ˢ P.E))
    (n : ℕ) (a : ℝ × ℝ) :
    ContinuousOn (fun r : ℝ × ℝ =>
      (P.p r.2 * ((n.factorial : ℝ)⁻¹ * (Z a - Z r) ^ (n + 1))) •
        ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
          iteratedDeriv (n + 1) (fun s => Φfar ϱ d (a.1 - r.1, a.2 - r.2 + s)) (t * (Z a - Z r)))
      (Icc (-π) π ×ˢ P.E) := by
  obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  have h1 : ContinuousOn (fun r : ℝ × ℝ => P.p r.2 * ((n.factorial : ℝ)⁻¹ * (Z a - Z r) ^ (n + 1))) (Icc (-π) π ×ˢ P.E) :=
    (hpc.comp continuousOn_snd fun (_ : ℝ × ℝ) (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).mul (continuousOn_const.mul
      ((continuousOn_const.sub (hZ_cont.mono fun (r : ℝ × ℝ) (hr : r ∈ Icc (-π) π ×ˢ P.E) => ⟨trivial, hr.2⟩)).pow (n + 1)))
  have h2 : ContinuousOn (fun r : ℝ × ℝ => ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
      iteratedDeriv (n + 1) (fun s => Φfar ϱ d (a.1 - r.1, a.2 - r.2 + s)) (t * (Z a - Z r)))
      (Icc (-π) π ×ˢ P.E) := by
    have hZ1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => Z p.1) ((Icc (-π) π ×ˢ P.E) ×ˢ Icc 0 1) :=
      hZ_cont.comp continuousOn_fst fun p hp => ⟨trivial, hp.1.2⟩
    have harg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ((a.1 - p.1.1, a.2 - p.1.2), p.2 * (Z a - Z p.1)))
        ((Icc (-π) π ×ˢ P.E) ×ˢ Icc 0 1) :=
      (((continuous_const.sub continuous_fst.fst).continuousOn.prodMk
        (continuous_const.sub continuous_fst.snd).continuousOn).prodMk
        (continuous_snd.continuousOn.mul (continuousOn_const.sub hZ1)))
    have hcomp_m : ∀ m : ℕ, ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
        iteratedDeriv m (fun s => Φfar ϱ d (a.1 - p.1.1, a.2 - p.1.2 + s)) (p.2 * (Z a - Z p.1)))
        ((Icc (-π) π ×ˢ P.E) ×ˢ Icc 0 1) := fun m => by
      have h := (Φfar_iteratedDeriv_continuous ϱ hd hd' m).comp_continuousOn harg
      simpa only [Function.comp_def] using h
    have hpow : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (1 - p.2) ^ n) ((Icc (-π) π ×ˢ P.E) ×ˢ Icc 0 1) :=
      ((continuous_const.sub continuous_snd).pow n).continuousOn
    have hjoint : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => (1 - p.2) ^ n •
        iteratedDeriv (n + 1) (fun s => Φfar ϱ d (a.1 - p.1.1, a.2 - p.1.2 + s)) (p.2 * (Z a - Z p.1)))
        ((Icc (-π) π ×ˢ P.E) ×ˢ Icc 0 1) :=
      hpow.smul (hcomp_m (n + 1))
    obtain ⟨M, hM⟩ := ((isCompact_Icc.prod hE_comp).prod isCompact_Icc).exists_bound_of_continuousOn hjoint
    have heq_Ioc : (fun r : ℝ × ℝ => ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
        iteratedDeriv (n + 1) (fun s => Φfar ϱ d (a.1 - r.1, a.2 - r.2 + s)) (t * (Z a - Z r))) =
        fun r => ∫ t in Ioc (0 : ℝ) 1, (1 - t) ^ n •
          iteratedDeriv (n + 1) (fun s => Φfar ϱ d (a.1 - r.1, a.2 - r.2 + s)) (t * (Z a - Z r)) :=
      funext fun _ => intervalIntegral.integral_of_le zero_le_one
    rw [heq_Ioc]
    refine continuousOn_of_dominated (bound := fun _ => max M 0) ?_ ?_
      (integrableOn_const measure_Ioc_lt_top.ne) ?_
    · intro r hr
      have h := hjoint.comp (continuousOn_const (c := r) |>.prodMk continuousOn_id)
        (fun (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) => ⟨hr, Ioc_subset_Icc_self ht⟩)
      have h' : ContinuousOn (fun t : ℝ => (1 - t) ^ n •
          iteratedDeriv (n + 1) (fun s => Φfar ϱ d (a.1 - r.1, a.2 - r.2 + s)) (t * (Z a - Z r))) (Ioc 0 1) := by
        simpa only [Function.comp_def, id_eq] using h
      exact h'.aestronglyMeasurable measurableSet_Ioc
    · intro r hr
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      exact (hM (r, t) ⟨hr, Ioc_subset_Icc_self ht⟩).trans (le_max_left _ _)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      have h := hjoint.comp (continuousOn_id.prodMk (continuousOn_const (c := t)))
        (fun (r : ℝ × ℝ) (hr : r ∈ Icc (-π) π ×ˢ P.E) => ⟨hr, Ioc_subset_Icc_self ht⟩)
      simpa only [Function.comp_def, id_eq] using h
  exact h1.smul h2

/-- Exact order-`n` Taylor expansion of the far velocity integral `u_far`. -/
theorem u_far_eq_sum_add_rem (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {M0 M1 : ℝ} {Z : ℝ × ℝ → ℝ}
    (hSmall : SmallZ P 1 M0 M1 Z) (n : ℕ) {a : ℝ × ℝ} (_ha : a.2 ∈ P.E) :
    (- ∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' • Φfar ϱ d (a.1 - x', a.2 - y' + (Z a - Z (x', y')))) =
      (- ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' • Φfar ϱ d (a.1 - x', a.2 - y')) +
      (∑ p ∈ Finset.Icc 1 n, multiOpFar ϱ d P p (fun _ => Z) a) +
      remOpFar ϱ d P n Z a := by
  obtain ⟨hΦ_cd, _⟩ := Φfar_contDiff_and_bound ϱ hd hd'
  obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
  have hZ_cont : ContinuousOn Z (univ ×ˢ P.E) := hSmall.bound1.1.continuousOn
  -- Pointwise 1D Taylor expansion of `s ↦ Φfar ϱ d (a.1 - x', a.2 - y' + s)` at `0` evaluated at `Δ = Z a - Z (x', y')`!
  have hpt : ∀ x' y' : ℝ,
      Φfar ϱ d (a.1 - x', a.2 - y' + (Z a - Z (x', y'))) =
        Φfar ϱ d (a.1 - x', a.2 - y') +
        (∑ p ∈ Finset.Icc 1 n, ((p.factorial : ℝ)⁻¹ * (Z a - Z (x', y')) ^ p) •
          iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0) +
        ((n.factorial : ℝ)⁻¹ * (Z a - Z (x', y')) ^ (n + 1)) •
          ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
            iteratedDeriv (n + 1) (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) (t * (Z a - Z (x', y'))) := fun x' y' => by
    have hg_cd : ContDiff ℝ ∞ (fun s : ℝ => Φfar ϱ d (a.1 - x', a.2 - y' + s)) :=
      hΦ_cd.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
    simpa only [add_zero] using taylor_integral_rem_prod hg_cd n (Z a - Z (x', y'))
  have hc0 : ContinuousOn (fun r : ℝ × ℝ => P.p r.2 • Φfar ϱ d (a.1 - r.1, a.2 - r.2)) (Icc (-π) π ×ˢ P.E) :=
    (hpc.comp continuousOn_snd fun (_ : ℝ × ℝ) (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).smul
      (hΦ_cd.continuous.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
        (continuousOn_const.sub continuousOn_snd)))
  have hcp : ∀ p : ℕ, ContinuousOn (fun r : ℝ × ℝ =>
      (P.p r.2 * ((p.factorial : ℝ)⁻¹ * (Z a - Z r) ^ p)) •
        iteratedDeriv p (fun s => Φfar ϱ d (a.1 - r.1, a.2 - r.2 + s)) 0) (Icc (-π) π ×ˢ P.E) := fun p => by
    have h1 : ContinuousOn (fun r : ℝ × ℝ => P.p r.2 * ((p.factorial : ℝ)⁻¹ * (Z a - Z r) ^ p)) (Icc (-π) π ×ˢ P.E) :=
      (hpc.comp continuousOn_snd fun (_ : ℝ × ℝ) (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).mul (continuousOn_const.mul
        ((continuousOn_const.sub (hZ_cont.mono fun (r : ℝ × ℝ) (hr : r ∈ Icc (-π) π ×ˢ P.E) => ⟨trivial, hr.2⟩)).pow p))
    have h2 : ContinuousOn (fun r : ℝ × ℝ => iteratedDeriv p (fun s => Φfar ϱ d (a.1 - r.1, a.2 - r.2 + s)) 0)
        (Icc (-π) π ×ˢ P.E) := by
      have harg : ContinuousOn (fun r : ℝ × ℝ => ((a.1 - r.1, a.2 - r.2), (0 : ℝ))) (Icc (-π) π ×ˢ P.E) :=
        (((continuous_const.sub continuous_fst).continuousOn.prodMk
          (continuous_const.sub continuous_snd).continuousOn).prodMk continuousOn_const)
      have h := (Φfar_iteratedDeriv_continuous ϱ hd hd' p).comp_continuousOn harg
      simpa only [Function.comp_def] using h
    exact h1.smul h2
  have hcrem := torus_remOpFar_integrand_cont ϱ hd hd' hP hZ_cont n a
  obtain ⟨hi0_y, hi0_x⟩ := torus_compact_int_of_cont hP hc0
  have hip_y : ∀ p ∈ Finset.Icc 1 n, ∀ x' ∈ Icc (-π) π,
      IntegrableOn (fun y' => (P.p y' * ((p.factorial : ℝ)⁻¹ * (Z a - Z (x', y')) ^ p)) •
        iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0) P.E := fun p _ => (torus_compact_int_of_cont hP (hcp p)).1
  have hip_x : ∀ p ∈ Finset.Icc 1 n,
      IntervalIntegrable (fun x' => ∫ y' in P.E, (P.p y' * ((p.factorial : ℝ)⁻¹ * (Z a - Z (x', y')) ^ p)) •
        iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0) volume (-π) π := fun p _ => (torus_compact_int_of_cont hP (hcp p)).2
  obtain ⟨hirem_y, hirem_x⟩ := torus_compact_int_of_cont hP hcrem
  -- Rewrite LHS using `hpt` and split the sums and integrals cleanly via `let`!
  let F0 : ℝ × ℝ → ℝ × ℝ := fun r => P.p r.2 • Φfar ϱ d (a.1 - r.1, a.2 - r.2)
  let Fp : ℕ → ℝ × ℝ → ℝ × ℝ := fun p r =>
    (P.p r.2 * ((p.factorial : ℝ)⁻¹ * (Z a - Z r) ^ p)) •
      iteratedDeriv p (fun s => Φfar ϱ d (a.1 - r.1, a.2 - r.2 + s)) 0
  let Frem : ℝ × ℝ → ℝ × ℝ := fun r =>
    (P.p r.2 * ((n.factorial : ℝ)⁻¹ * (Z a - Z r) ^ (n + 1))) •
      ∫ t in (0 : ℝ)..1, (1 - t) ^ n •
        iteratedDeriv (n + 1) (fun s => Φfar ϱ d (a.1 - r.1, a.2 - r.2 + s)) (t * (Z a - Z r))
  have hinner : ∀ x' ∈ uIcc (-π) π,
      ∫ y' in P.E, P.p y' • Φfar ϱ d (a.1 - x', a.2 - y' + (Z a - Z (x', y'))) =
        (∫ y' in P.E, F0 (x', y')) +
        (∑ p ∈ Finset.Icc 1 n, ∫ y' in P.E, Fp p (x', y')) +
        (∫ y' in P.E, Frem (x', y')) := by
    intro x' hx'
    rw [uIcc_of_le (by linarith [pi_pos])] at hx'
    have hsum_y : ∑ p ∈ Finset.Icc 1 n, ∫ y' in P.E, Fp p (x', y') =
        ∫ y' in P.E, ∑ p ∈ Finset.Icc 1 n, Fp p (x', y') :=
      (integral_finset_sum' (Finset.Icc 1 n) (fun p y' => Fp p (x', y')) (fun p hp => hip_y p hp x' hx')).symm
    have hsum_int : IntegrableOn (fun y' => ∑ p ∈ Finset.Icc 1 n, Fp p (x', y')) P.E :=
      integrable_finset_sum' (Finset.Icc 1 n) (fun p y' => Fp p (x', y')) (fun p hp => hip_y p hp x' hx')
    have hadd1 : (∫ y' in P.E, F0 (x', y')) + (∫ y' in P.E, ∑ p ∈ Finset.Icc 1 n, Fp p (x', y')) =
        ∫ y' in P.E, (F0 (x', y') + ∑ p ∈ Finset.Icc 1 n, Fp p (x', y')) :=
      (integral_add (hi0_y x' hx') hsum_int).symm
    have hadd2 : (∫ y' in P.E, (F0 (x', y') + ∑ p ∈ Finset.Icc 1 n, Fp p (x', y'))) +
        (∫ y' in P.E, Frem (x', y')) =
        ∫ y' in P.E, ((F0 (x', y') + ∑ p ∈ Finset.Icc 1 n, Fp p (x', y')) + Frem (x', y')) :=
      (integral_add ((hi0_y x' hx').add hsum_int) (hirem_y x' hx')).symm
    rw [hsum_y, hadd1, hadd2]
    refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' _ => ?_
    dsimp only [F0, Fp, Frem]
    rw [hpt x' y', smul_add, smul_add, Finset.smul_sum, smul_smul]
    congr 2; refine Finset.sum_congr rfl fun p _ => smul_smul _ _ _
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have hI_eq : ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' • Φfar ϱ d (a.1 - x', a.2 - y' + (Z a - Z (x', y'))) =
      (∫ x' in (-π)..π, ∫ y' in P.E, F0 (x', y')) +
      (∑ p ∈ Finset.Icc 1 n, ∫ x' in (-π)..π, ∫ y' in P.E, Fp p (x', y')) +
      (∫ x' in (-π)..π, ∫ y' in P.E, Frem (x', y')) := by
    rw [intervalIntegral.integral_congr hinner]
    have hsum_x_int : IntegrableOn (fun x' => ∑ p ∈ Finset.Icc 1 n, ∫ y' in P.E, Fp p (x', y')) (Ioc (-π) π) :=
      integrable_finset_sum' (Finset.Icc 1 n) (fun p x' => ∫ y' in P.E, Fp p (x', y')) (fun p hp => (hip_x p hp).1)
    have h0_int : IntegrableOn (fun x' => ∫ y' in P.E, F0 (x', y')) (Ioc (-π) π) := hi0_x.1
    have hrem_int : IntegrableOn (fun x' => ∫ y' in P.E, Frem (x', y')) (Ioc (-π) π) := hirem_x.1
    have hadd1 : ∫ x' in Ioc (-π) π, ((∫ y' in P.E, F0 (x', y')) +
          ∑ p ∈ Finset.Icc 1 n, ∫ y' in P.E, Fp p (x', y')) =
        (∫ x' in Ioc (-π) π, ∫ y' in P.E, F0 (x', y')) +
        ∫ x' in Ioc (-π) π, ∑ p ∈ Finset.Icc 1 n, ∫ y' in P.E, Fp p (x', y') :=
      integral_add h0_int hsum_x_int
    have hadd2 : ∫ x' in Ioc (-π) π, (((∫ y' in P.E, F0 (x', y')) +
          ∑ p ∈ Finset.Icc 1 n, ∫ y' in P.E, Fp p (x', y')) + ∫ y' in P.E, Frem (x', y')) =
        (∫ x' in Ioc (-π) π, ((∫ y' in P.E, F0 (x', y')) +
          ∑ p ∈ Finset.Icc 1 n, ∫ y' in P.E, Fp p (x', y'))) +
        ∫ x' in Ioc (-π) π, ∫ y' in P.E, Frem (x', y') :=
      integral_add (h0_int.add hsum_x_int) hrem_int
    rw [intervalIntegral.integral_of_le hpi_le, hadd2, hadd1,
      integral_finset_sum' (Finset.Icc 1 n) (fun p x' => ∫ y' in P.E, Fp p (x', y')) (fun p hp => (hip_x p hp).1)]
    simp only [← intervalIntegral.integral_of_le hpi_le]
  rw [hI_eq, neg_add, neg_add]
  congr 1
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold multiOpFar
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fp]

/-- Multilinearity of `multiOpCut` on finite sums `∑_{j=1}^n r^j Zc j`. -/
lemma multiOpCut_sum (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile} (hP : P.IsTorus)
    {n p : ℕ} (hp : 1 ≤ p) (r : ℝ) (Zc : ℕ → ℝ × ℝ → ℝ) (MZ : ℕ → ℝ)
    (hMZ : ∀ j ∈ Finset.Icc 1 n, 0 ≤ MZ j)
    (hZc : ∀ j ∈ Finset.Icc 1 n, CmLe P 1 (Zc j) (MZ j))
    {h : ℝ × ℝ → ℝ} {Mh : ℝ} (hMh : 0 ≤ Mh)
    (hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict P.E)))
    (hh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |h q| ≤ Mh)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    multiOpCut ϱ d P p (fun _ => fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) h a =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) * multiOpCut ϱ d P p (fun i => Zc (α i)) h a := by
  set μE : Measure ℝ := volume.restrict P.E
  have hint_α : ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      Integrable (fun q : ℝ × ℝ => ktKer ϱ d p (a.1 - q.1) (a.2 - q.2) *
        (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * h q)) (volume.prod μE) := fun α hα =>
    integrable_multiOpCut_prod ϱ hd hP hp
      (fun i => hMZ (α i) (Fintype.mem_piFinset.mp hα i)) hMh
      (fun i => hZc (α i) (Fintype.mem_piFinset.mp hα i)) hh_meas hh_bdd ha
  have hZ_cm : CmLe P 1 (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q)
      (∑ j ∈ Finset.Icc 1 n, |r ^ j| * MZ j) :=
    CmLe_sum hP.lo_pos hP.lo_lt_hi (Finset.Icc 1 n) (fun j q => r ^ j * Zc j q)
      (fun j => |r ^ j| * MZ j) fun j hj => CmLe_const_mul hP.lo_pos hP.lo_lt_hi (r ^ j) (hZc j hj)
  have hint_Z := integrable_multiOpCut_prod ϱ hd hP hp
    (fun _ => Finset.sum_nonneg fun j hj => mul_nonneg (abs_nonneg _) (hMZ j hj)) hMh
    (fun _ => hZ_cm) hh_meas hh_bdd ha
  have hL : multiOpCut ϱ d P p (fun _ => fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) h a =
      ∫ q : ℝ × ℝ, ktKer ϱ d p (a.1 - q.1) (a.2 - q.2) *
        (∏ _i : Fin p, ((∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j a) - ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q)) *
        (P.p q.2 * h q) ∂(volume.prod μE) :=
    (MeasureTheory.integral_prod _ hint_Z).symm
  have hR : ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) * multiOpCut ϱ d P p (fun i => Zc (α i)) h a =
      ∫ q : ℝ × ℝ, ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) * (ktKer ϱ d p (a.1 - q.1) (a.2 - q.2) *
          (∏ i : Fin p, (Zc (α i) a - Zc (α i) q)) * (P.p q.2 * h q)) ∂(volume.prod μE) := by
    rw [integral_finset_sum' _ _ fun α hα => (hint_α α hα).const_mul _]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1; exact (MeasureTheory.integral_prod _ (hint_α α hα)).symm
  rw [hL, hR]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun q => ?_)
  dsimp only
  have hprod : ∏ _i : Fin p, ((∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j a) - ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) * ∏ i : Fin p, (Zc (α i) a - Zc (α i) q) := by
    have hsub : (∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j a) - ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q =
        ∑ j ∈ Finset.Icc 1 n, r ^ j * (Zc j a - Zc j q) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => by ring

/-- Multilinearity of `multiOpFar` on finite sums `∑_{j=1}^n r^j Zc j`. -/
lemma multiOpFar_sum (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {n p : ℕ} (r : ℝ) (Zc : ℕ → ℝ × ℝ → ℝ) (MZ : ℕ → ℝ)
    (hZc : ∀ j ∈ Finset.Icc 1 n, CmLe P 1 (Zc j) (MZ j)) (a : ℝ × ℝ) :
    multiOpFar ϱ d P p (fun _ => fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) a =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) • multiOpFar ϱ d P p (fun i => Zc (α i)) a := by
  obtain ⟨hΦ_cd, _⟩ := Φfar_contDiff_and_bound ϱ hd hd'
  obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  have hΦ_der_cont : Continuous (fun q : ℝ × ℝ =>
      iteratedDeriv p (fun s => Φfar ϱ d (a.1 - q.1, a.2 - q.2 + s)) 0) := by
    have heq : (fun q : ℝ × ℝ => iteratedDeriv p (fun s => Φfar ϱ d (a.1 - q.1, a.2 - q.2 + s)) 0) =
        fun q => iteratedFDeriv ℝ p (Φfar ϱ d) (a.1 - q.1, a.2 - q.2) (fun _ => (0, 1)) := funext fun q => by
      simpa only [add_zero] using iteratedDeriv_snd_Φfar ϱ hd hd' p (a.1 - q.1) (a.2 - q.2) 0
    rw [heq]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => ℝ × ℝ) (ℝ × ℝ)
        (fun _ : Fin p => ((0 : ℝ), (1 : ℝ)))).continuous.comp
      ((hΦ_cd.continuous_iteratedFDeriv (m := p) (by simp)).comp
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)))
  have hterm_int : ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      (∀ x' ∈ Icc (-π) π, IntegrableOn (fun y' =>
        (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (Zc (α i) a - Zc (α i) (x', y')))) •
          iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0) P.E) ∧
      IntervalIntegrable (fun x' => ∫ y' in P.E,
        (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (Zc (α i) a - Zc (α i) (x', y')))) •
          iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0) volume (-π) π := by
    intro α hα
    have hprod_cont : ContinuousOn (fun q : ℝ × ℝ => ∏ i : Fin p, (Zc (α i) a - Zc (α i) q))
        (Icc (-π) π ×ˢ P.E) := by
      have hterm : ∀ i : Fin p, ContinuousOn (fun q : ℝ × ℝ => Zc (α i) a - Zc (α i) q)
          (Icc (-π) π ×ˢ P.E) := fun i =>
        continuousOn_const.sub ((hZc (α i) (Fintype.mem_piFinset.mp hα i)).1.continuousOn.mono
          fun (q : ℝ × ℝ) (hq : q ∈ Icc (-π) π ×ˢ P.E) => ⟨trivial, hq.2⟩)
      induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert i s hi ih =>
        have heq : (fun q : ℝ × ℝ => ∏ j ∈ insert i s, (Zc (α j) a - Zc (α j) q)) =
            fun q => (Zc (α i) a - Zc (α i) q) * ∏ j ∈ s, (Zc (α j) a - Zc (α j) q) :=
          funext fun q => Finset.prod_insert hi
        rw [heq]; exact (hterm i).mul ih
    have hFc : ContinuousOn (fun q : ℝ × ℝ =>
        (P.p q.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (Zc (α i) a - Zc (α i) q))) •
          iteratedDeriv p (fun s => Φfar ϱ d (a.1 - q.1, a.2 - q.2 + s)) 0) (Icc (-π) π ×ˢ P.E) :=
      ((hpc.comp continuousOn_snd fun (_ : ℝ × ℝ) (h : _ ∈ Icc (-π) π ×ˢ P.E) => h.2).mul
        (continuousOn_const.mul hprod_cont)).smul hΦ_der_cont.continuousOn
    obtain ⟨MF, hMF⟩ := (isCompact_Icc.prod hE_comp).exists_bound_of_continuousOn hFc
    refine ⟨fun x' hx' => (hFc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y' hy' => ⟨hx', hy'⟩)).integrableOn_compact hE_comp, ?_⟩
    have hc_x : ContinuousOn (fun x' => ∫ y' in P.E,
        (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (Zc (α i) a - Zc (α i) (x', y')))) •
          iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0) (Icc (-π) π) := by
      refine continuousOn_of_dominated (bound := fun _ => max MF 0) ?_ ?_
        (integrableOn_const hE_comp.measure_lt_top.ne) ?_
      · intro x' hx'
        exact (hFc.comp (continuousOn_const.prodMk continuousOn_id)
          (fun y' hy' => ⟨hx', hy'⟩)).aestronglyMeasurable (measurableSet_E hP.lo_pos)
      · intro x' hx'
        refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' hy' => ?_)
        exact (hMF (x', y') ⟨hx', hy'⟩).trans (le_max_left _ _)
      · refine (ae_restrict_iff' (measurableSet_E hP.lo_pos)).mpr (Eventually.of_forall fun y' hy' => ?_)
        exact hFc.comp (continuousOn_id.prodMk continuousOn_const) fun x' hx' => ⟨hx', hy'⟩
    exact hc_x.intervalIntegrable_of_Icc (by linarith [pi_pos])
  unfold multiOpFar
  simp_rw [smul_neg, Finset.sum_neg_distrib, ← intervalIntegral.integral_smul]
  have hsum_int : ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∫ x' in (-π)..π, r ^ (∑ i : Fin p, α i) • ∫ y' in P.E,
          (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (Zc (α i) a - Zc (α i) (x', y')))) •
            iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0 =
      ∫ x' in (-π)..π, ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) • ∫ y' in P.E,
          (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (Zc (α i) a - Zc (α i) (x', y')))) •
            iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0 := by
    simp_rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
    exact (integral_finset_sum' _ _ fun α hα => ((hterm_int α hα).2.smul (r ^ ∑ i : Fin p, α i)).1).symm
  rw [hsum_int]
  congr 1
  refine intervalIntegral.integral_congr fun x' hx' => ?_
  rw [uIcc_of_le (by linarith [pi_pos])] at hx'
  simp_rw [← integral_smul]
  rw [← integral_finset_sum' (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n))
    (fun α y' => (r ^ ∑ i : Fin p, α i) •
      (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (Zc (α i) a - Zc (α i) (x', y')))) •
        iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0)
    (fun α hα => ((hterm_int α hα).1 x' hx').smul (r ^ ∑ i : Fin p, α i))]
  refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' _ => ?_
  have hprod : ∏ _i : Fin p, ((∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j a) - ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j (x', y')) =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) * ∏ i : Fin p, (Zc (α i) a - Zc (α i) (x', y')) := by
    have hsub : (∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j a) - ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j (x', y') =
        ∑ j ∈ Finset.Icc 1 n, r ^ j * (Zc j a - Zc j (x', y')) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsub, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, Finset.mul_sum, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [smul_smul]; congr 1; ring

/-! ### Section 2: Uniform `C^m` Bounds Across `SquareFam` -/

/-- Helper: `‖iteratedFDeriv ℝ r (w ↦ iteratedFDeriv ℝ p f w (0, 1)) z‖ ≤ ‖iteratedFDeriv ℝ (r + p) f z‖`
for smooth `f : ℝ × ℝ → ℝ × ℝ`. -/
lemma norm_iteratedFDeriv_snd_deriv_le (r p : ℕ) {f : ℝ × ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ r (fun w => iteratedFDeriv ℝ p f w (fun _ : Fin p => ((0 : ℝ), (1 : ℝ)))) z‖ ≤
      ‖iteratedFDeriv ℝ (r + p) f z‖ := by
  induction p generalizing f with
  | zero =>
    have heq : (fun w => iteratedFDeriv ℝ 0 f w (fun _ : Fin 0 => ((0 : ℝ), (1 : ℝ)))) = f :=
      funext fun w => iteratedFDeriv_zero_apply _
    rw [heq, add_zero]
  | succ p ih =>
    let e2 : ℝ × ℝ := (0, 1)
    let ev : (ℝ × ℝ →L[ℝ] ℝ × ℝ) →L[ℝ] ℝ × ℝ := ContinuousLinearMap.apply ℝ (ℝ × ℝ) e2
    have hev_n : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      have h1 := L.le_opNorm e2
      have h2 : ‖e2‖ = 1 := by simp [e2, Prod.norm_def]
      rw [h2, mul_one] at h1; exact h1.trans_eq (one_mul _).symm
    have hstep : (fun w => iteratedFDeriv ℝ (p + 1) f w (fun _ : Fin (p + 1) => e2)) =
        fun w => iteratedFDeriv ℝ p (fun u => fderiv ℝ f u e2) w (fun _ : Fin p => e2) := by
      funext w
      rw [iteratedFDeriv_succ_apply_right]
      have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
      have hcomp : (fun u => fderiv ℝ f u e2) = ev ∘ fderiv ℝ f := rfl
      rw [hcomp, ev.iteratedFDeriv_comp_left (hfd_cd.contDiffAt.of_le (by simp)) le_rfl]
      rfl
    have hf'_cd : ContDiff ℝ ∞ (fun u => fderiv ℝ f u e2) := ev.contDiff.comp (hf.fderiv_right (by simp))
    rw [hstep]
    calc ‖iteratedFDeriv ℝ r (fun w => iteratedFDeriv ℝ p (fun u => fderiv ℝ f u e2) w (fun _ : Fin p => e2)) z‖
        ≤ ‖iteratedFDeriv ℝ (r + p) (fun u => fderiv ℝ f u e2) z‖ := ih hf'_cd
      _ = ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ (r + p) (fderiv ℝ f) z)‖ := by
          have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
          have hcomp : (fun u => fderiv ℝ f u e2) = ev ∘ fderiv ℝ f := rfl
          rw [hcomp, ev.iteratedFDeriv_comp_left (hfd_cd.contDiffAt.of_le (by simp)) le_rfl]
      _ ≤ ‖ev‖ * ‖iteratedFDeriv ℝ (r + p) (fderiv ℝ f) z‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (r + p) (fderiv ℝ f) z‖ := mul_le_mul_of_nonneg_right hev_n (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ (r + (p + 1)) f z‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv, add_assoc]

/-- Helper: `2 * dT a < (fam μ).hi - (fam μ).lo` for a `SquareFam`. -/
lemma two_mul_dT_lt_width {a c C μ₀ : ℝ} {fam : ℝ → Profile} (hF : SquareFam a c C μ₀ fam)
    {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) :
    2 * dT a < (fam μ).hi - (fam μ).lo := by
  rw [hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  have hd_le : dT a ≤ a / 4 := min_le_right _ _
  have ha_pos := hF.a_pos
  have ha_lt := hF.a_lt
  linarith

/-- Helper: reduction of a compactly supported integral over `ℝ × P.E` (vanishing when `d ≤ |a.1 - r.1| ∨ 2d ≤ |a.2 - r.2|`)
to a same-component integral over `w ∈ Icc (-d) d ×ˢ Icc (-(2d)) (2d)`. -/
lemma strip_same_comp_change_var {d : ℝ} (hd : 0 < d) {P : Profile} (hP : P.IsTorus)
    (hd_lo : 2 * d < 2 * P.lo)
    {a₁ a₂ : ℝ} {ψ : ℝ → ℝ}
    (hcomp : (a₁ = P.lo ∧ a₂ = P.hi ∧ ψ = psiPlusT P) ∨
             (a₁ = -P.hi ∧ a₂ = -P.lo ∧ ψ = psiMinusT P))
    {F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hsupp : ∀ a r : ℝ × ℝ, d ≤ |a.1 - r.1| ∨ 2 * d ≤ |a.2 - r.2| → F a r = 0)
    {a : ℝ × ℝ} (ha : a.2 ∈ Icc a₁ a₂)
    (hint : Integrable (fun r : ℝ × ℝ => F a r * P.p r.2) (volume.prod (volume.restrict P.E))) :
    (∫ x' : ℝ, ∫ y' in P.E, F a (x', y') * P.p y') =
      ∫ w : ℝ × ℝ,
        (if a.2 - w.2 ∈ Icc a₁ a₂ then ψ (a.2 - w.2) * F a (a.1 - w.1, a.2 - w.2) else 0)
        ∂(volume.restrict (Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d))) := by
  have hmeasE : MeasurableSet P.E := measurableSet_E hP.lo_pos
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hbox_meas : MeasurableSet (Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d)) :=
    measurableSet_Icc.prod measurableSet_Icc
  -- Step 1: rewrite `∫ x', ∫ y' in P.E` as a joint integral over `ℝ × ℝ` with indicator `r.2 ∈ Icc a₁ a₂`.
  have hψ_eq : ∀ y' ∈ Icc a₁ a₂, ψ y' = P.p y' := fun y' hy' => by
    have hS := stripOfTorus_isStrip hP
    rcases hcomp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rw [psiPlusT_eq_mul_psiPlus hP, psiPlus_eq_p hS hy']
      have hy_pi : |y'| ≤ π := by
        rw [abs_le]; exact ⟨by linarith [hy'.1, hP.hi_lt_pi], by linarith [hy'.2, hP.hi_lt_pi]⟩
      rw [stripOfTorus_p hP hy_pi]
      have hc0 := (torus_b_zero_sub_pi_pos hP).ne'
      field_simp [hc0]
    · rw [psiMinusT_eq_mul_psiMinus hP, psiMinus_eq_p hS hy']
      have hy_pi : |y'| ≤ π := by
        rw [abs_le]; exact ⟨by linarith [hy'.1, hP.hi_lt_pi], by linarith [hy'.2, hP.hi_lt_pi]⟩
      rw [stripOfTorus_p hP hy_pi]
      have hc0 := (torus_b_zero_sub_pi_pos hP).ne'
      field_simp [hc0]
  have hsub_E : Icc a₁ a₂ ⊆ P.E := fun y' hy' => by
    rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact ⟨by rw [abs_of_nonneg (by linarith [hy'.1])]; exact hy'.1,
        by rw [abs_of_nonneg (by linarith [hy'.1])]; exact hy'.2⟩
    · exact ⟨by rw [abs_of_nonpos (by linarith [hy'.2])]; linarith [hy'.2],
        by rw [abs_of_nonpos (by linarith [hy'.2])]; linarith [hy'.1]⟩
  have hopp_zero : ∀ r : ℝ × ℝ, r.2 ∈ P.E → r.2 ∉ Icc a₁ a₂ → F a r = 0 := fun r hr hnot => by
    refine hsupp a r (Or.inr ?_)
    rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · have hr_neg : r.2 ≤ -P.lo := by
        by_contra hgt; push Not at hgt
        have hr_nn : 0 ≤ r.2 := by
          by_contra hn; push Not at hn
          have := hr.1; rw [abs_of_neg hn] at this; linarith
        have hr1 := hr.1; have hr2 := hr.2
        rw [abs_of_nonneg hr_nn] at hr1 hr2
        exact hnot ⟨hr1, hr2⟩
      rw [abs_of_nonneg (by linarith [ha.1, hr_neg])]; linarith [ha.1, hr_neg]
    · have hr_pos : P.lo ≤ r.2 := by
        by_contra hlt'; push Not at hlt'
        have hr_np : r.2 ≤ 0 := by
          by_contra hp; push Not at hp
          have := hr.1; rw [abs_of_pos hp] at this; linarith
        have hr1 := hr.1; have hr2 := hr.2
        rw [abs_of_nonpos hr_np] at hr1 hr2
        exact hnot ⟨by linarith, by linarith⟩
      rw [abs_of_nonpos (by linarith [ha.2, hr_pos])]; linarith [ha.2, hr_pos]
  have h1 : (∫ x' : ℝ, ∫ y' in P.E, F a (x', y') * P.p y') =
      ∫ r : ℝ × ℝ, (if r.2 ∈ Icc a₁ a₂ then ψ r.2 * F a r else 0) ∂(volume : Measure (ℝ × ℝ)) := by
    rw [← MeasureTheory.integral_prod _ hint]
    have hEq_ind : (∫ r : ℝ × ℝ, F a r * P.p r.2 ∂(volume.prod (volume.restrict P.E))) =
        ∫ r : ℝ × ℝ, Set.indicator (univ ×ˢ P.E) (fun r => F a r * P.p r.2) r ∂(volume : Measure (ℝ × ℝ)) := by
      rw [MeasureTheory.integral_indicator (MeasurableSet.univ.prod hmeasE),
        Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hEq_ind]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only
    by_cases hmem : r.2 ∈ Icc a₁ a₂
    · have hrE : r ∈ univ ×ˢ P.E := ⟨trivial, hsub_E hmem⟩
      rw [Set.indicator_of_mem hrE, hψ_eq r.2 hmem, mul_comm]; simp only [hmem, ↓reduceIte]
    · simp only [hmem, ↓reduceIte]
      by_cases hrE : r.2 ∈ P.E
      · rw [Set.indicator_of_mem (show r ∈ univ ×ˢ P.E from ⟨trivial, hrE⟩),
          hopp_zero r hrE hmem, zero_mul]
      · rw [Set.indicator_of_notMem (show r ∉ univ ×ˢ P.E from fun h => hrE h.2)]
  -- Step 2: change variables `r = a - w` on `(ℝ × ℝ, volume)`!
  rw [h1, ← MeasureTheory.integral_sub_left_eq_self
    (fun r : ℝ × ℝ => if r.2 ∈ Icc a₁ a₂ then ψ r.2 * F a r else 0) (volume : Measure (ℝ × ℝ)) a]
  rw [← MeasureTheory.integral_indicator hbox_meas]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d)
  · rw [Set.indicator_of_mem hw]
    have heq : a - w = (a.1 - w.1, a.2 - w.2) := Prod.ext rfl rfl
    simp only [heq]
  · rw [Set.indicator_of_notMem hw]
    have hnot : d ≤ |w.1| ∨ 2 * d ≤ |w.2| := by
      simp only [mem_prod, mem_Icc, not_and_or, not_le] at hw
      rcases hw with (h | h) | (h | h)
      · exact Or.inl (by rw [abs_of_neg (by linarith)]; linarith)
      · exact Or.inl (by rw [abs_of_pos (by linarith)]; linarith)
      · exact Or.inr (by rw [abs_of_neg (by linarith)]; linarith)
      · exact Or.inr (by rw [abs_of_pos (by linarith)]; linarith)
    have h0 : F a (a - w) = 0 := hsupp a (a - w) (by
      simpa only [Prod.fst_sub, Prod.snd_sub, sub_sub_cancel] using hnot)
    simp only [Prod.snd_sub, h0, mul_zero, ite_self]

/-- Helper: `w ↦ (w.1² + w.2²)⁻¹/²` is integrable on the compact box `Icc (-d) d ×ˢ Icc (-2d) (2d)`. -/
lemma integrable_inv_sqrt_box {d : ℝ} (hd : 0 < d) :
    Integrable (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d))) := by
  have hbase := integrable_same_comp_dom (lam := d) (R := 3 * d) hd (by positivity)
  have hbox_sub : Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d) ⊆ univ ×ˢ Ioo (-(3 * d)) (3 * d) := fun w hw =>
    ⟨trivial, ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
  have hdom : Integrable (fun w : ℝ × ℝ =>
      if |w.1| ≤ d then (√((w.1 / d) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / d) ^ 2)⁻¹)
      (volume.restrict (Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d))) := by
    have h1 : Integrable (fun w : ℝ × ℝ =>
        if |w.1| ≤ d then (√((w.1 / d) ^ 2 + w.2 ^ 2))⁻¹ else ((w.1 / d) ^ 2)⁻¹)
        (volume.restrict (univ ×ˢ Ioo (-(3 * d)) (3 * d))) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]; exact hbase
    exact h1.mono_measure (Measure.restrict_mono hbox_sub le_rfl)
  let c : ℝ := max 1 d⁻¹
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (hdom.const_mul c).mono'
    ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable.pow_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with w hw
  have hw1 : |w.1| ≤ d := abs_le.mpr hw.1
  simp only [hw1, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (by positivity : 0 ≤ w.1 ^ 2 + w.2 ^ 2) _)]
  rcases eq_or_lt_of_le (show 0 ≤ w.1 ^ 2 + w.2 ^ 2 by positivity) with hr0 | hrpos
  · rw [← hr0, zero_rpow (by norm_num : -(1 / 2 : ℝ) ≠ 0)]; positivity
  · have hle : (w.1 / d) ^ 2 + w.2 ^ 2 ≤ c ^ 2 * (w.1 ^ 2 + w.2 ^ 2) := by
      have h1 : (w.1 / d) ^ 2 = (d⁻¹) ^ 2 * w.1 ^ 2 := by ring
      have h2 : (d⁻¹) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
      have h3 : (1 : ℝ) ≤ c ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one (le_max_left 1 d⁻¹) 2
      nlinarith [sq_nonneg w.1, sq_nonneg w.2]
    have hsqrt_le : √((w.1 / d) ^ 2 + w.2 ^ 2) ≤ c * √(w.1 ^ 2 + w.2 ^ 2) := by
      rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hle
    have hsqrt_pos : 0 < √((w.1 / d) ^ 2 + w.2 ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      rcases lt_or_eq_of_le (sq_nonneg w.1) with h1 | h1
      · have hw1_ne : w.1 ≠ 0 := by intro h; rw [h, zero_pow two_ne_zero] at h1; exact lt_irrefl 0 h1
        have : 0 < (w.1 / d) ^ 2 := by positivity
        linarith [sq_nonneg w.2]
      · have hw1_0 : w.1 = 0 := by nlinarith
        have hw2_pos : 0 < w.2 ^ 2 := by nlinarith
        linarith [sq_nonneg (w.1 / d)]
    have hrpow : (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ)) = (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← rpow_neg hrpos.le]
    calc (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ))
        = (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ := hrpow
      _ = c * (c * √(w.1 ^ 2 + w.2 ^ 2))⁻¹ := by rw [mul_inv]; field_simp [hc_pos.ne']
      _ ≤ c * (√((w.1 / d) ^ 2 + w.2 ^ 2))⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hsqrt_pos hsqrt_le) hc_pos.le

/-- Uniform `C^m` bound for `multiOpCut` across a `SquareFam a c C μ₀ fam`. -/
theorem CmLe_multiOpCut_unif (ϱ : GevreyBump) {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    ∃ Ccut : ℝ, 0 < Ccut ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ (fs : Fin p → ℝ × ℝ → ℝ) (Mfs : Fin p → ℝ)
        (h : ℝ × ℝ → ℝ) (Mh : ℝ),
        (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
        (∀ i, CmLe (fam μ) (m + 1) (fs i) (Mfs i)) →
        CmLe (fam μ) m h Mh →
        CmLe (fam μ) m (multiOpCut ϱ (dT a) (fam μ) p fs h)
          (Ccut * (∏ i : Fin p, Mfs i) * Mh) := by
  set d : ℝ := dT a
  obtain ⟨hd, _, hd_fam⟩ := dT_props hF
  obtain ⟨Mϱ, hMϱ_pos, hMϱ⟩ := gevreyBump_bdd ϱ
  obtain ⟨Ckp, hCkp_nn, hCkp⟩ := kpKer_bound p
  obtain ⟨_, _, _, _, hkb_bd⟩ := kbKer_props ϱ hd p
  obtain ⟨Ckb, hCkb_nn, hCkb⟩ := hkb_bd 0
  obtain ⟨Mp0, hMp0_nn, hMp0⟩ := squareFam_psiT_bounds hF m
  let Mp : ℝ := Mp0 + 1
  have hMp_pos : 0 < Mp := by linarith
  set μBox : Measure (ℝ × ℝ) := volume.restrict (Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d))
  have hbox_int : Integrable (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ))) μBox :=
    integrable_inv_sqrt_box hd
  set Ibox : ℝ := ∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ)) ∂μBox
  have hIbox_nn : 0 ≤ Ibox := integral_nonneg fun w => rpow_nonneg (by positivity) _
  let Ckt : ℝ := Mϱ ^ 2 * Ckp + Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2)
  have hCkt_nn : 0 ≤ Ckt := by positivity
  let Cfac : ℝ := (Ckt + 1) * Mp * (2 : ℝ) ^ m * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p
  have hCfac_pos : 0 < Cfac := by positivity
  refine ⟨Cfac * (Ibox + 1), by positivity, fun μ hμ fs Mfs h Mh hMfs hMh hfs hh => ?_⟩
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hd_lo : 2 * d < 2 * (fam μ).lo := (hd_fam μ hμ).2
  have hd_w : 2 * d < (fam μ).hi - (fam μ).lo := two_mul_dT_lt_width hF hμ
  -- Helper: prove the `C^m` bound on one closed strip `univ ×ˢ Icc a₁ a₂`!
  have hcomp_bound : ∀ (a₁ a₂ : ℝ) (ψ : ℝ → ℝ),
      ((a₁ = (fam μ).lo ∧ a₂ = (fam μ).hi ∧ ψ = psiPlusT (fam μ)) ∨
       (a₁ = -(fam μ).hi ∧ a₂ = -(fam μ).lo ∧ ψ = psiMinusT (fam μ))) →
      ContDiffOn ℝ m (multiOpCut ϱ d (fam μ) p fs h) (univ ×ˢ Icc a₁ a₂) ∧
      ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a₁ a₂,
        ‖iteratedFDerivWithin ℝ k (multiOpCut ϱ d (fam μ) p fs h) (univ ×ˢ Icc a₁ a₂) q‖ ≤
          Cfac * (Ibox + 1) * (∏ i : Fin p, Mfs i) * Mh := by
    intro a₁ a₂ ψ hcomp
    have hab : a₁ < a₂ := by
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> linarith [hP.lo_lt_hi]
    have h2d_lt : 2 * d < a₂ - a₁ := by
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> linarith
    have hψ_cd : ContDiff ℝ ∞ ψ := by
      rcases hcomp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact contDiff_psiPlusT hP
      · exact contDiff_psiMinusT hP
    have hψ_zero : ∀ t, t ∉ Ioo a₁ a₂ → ψ t = 0 := fun t ht => by
      have hS := stripOfTorus_isStrip hP
      rcases hcomp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [psiPlusT_eq_mul_psiPlus hP, psiPlus_eq_zero_of_not_mem hS ht, mul_zero]
      · rw [psiMinusT_eq_mul_psiMinus hP, psiMinus_eq_zero_of_not_mem hS ht, mul_zero]
    have hψ_bd : ∀ k ≤ m, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ Mp := fun k hk t => by
      rcases hcomp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ((hMp0 μ hμ k hk t).1).trans (by linarith)
      · exact ((hMp0 μ hμ k hk t).2).trans (by linarith)
    set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
    have hfs_s : ∀ i : Fin p, ContDiffOn ℝ (m + 1) (fs i) Sa ∧
        ∀ k ≤ m + 1, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (fs i) Sa q‖ ≤ Mfs i := fun i => by
      have h2 := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp (hfs i)
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact h2.1
      · exact h2.2
    have hh_s : ContDiffOn ℝ m h Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k h Sa q‖ ≤ Mh := by
      have h2 := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp hh
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact h2.1
      · exact h2.2
    let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun w q =>
      ktKer ϱ d p w.1 w.2 *
        (if q.2 - w.2 ∈ Icc a₁ a₂ then
          ψ (q.2 - w.2) * ((∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2))
        else 0)
    let B : ℝ × ℝ → ℝ := fun w =>
      Cfac * (∏ i : Fin p, Mfs i) * Mh * (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ))
    have hG_eq_op : ∀ q ∈ Sa, multiOpCut ϱ d (fam μ) p fs h q = ∫ w : ℝ × ℝ, G w q ∂μBox := fun q hq => by
      have hqE : q.2 ∈ (fam μ).E := by
        rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · exact ⟨by rw [abs_of_nonneg (by linarith [hq.2.1, hP.lo_pos])]; exact hq.2.1,
            by rw [abs_of_nonneg (by linarith [hq.2.1, hP.lo_pos])]; exact hq.2.2⟩
        · exact ⟨by rw [abs_of_nonpos (by linarith [hq.2.2, hP.lo_pos])]; linarith [hq.2.2],
            by rw [abs_of_nonpos (by linarith [hq.2.2, hP.lo_pos])]; linarith [hq.2.1]⟩
      have hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict (fam μ).E)) :=
        (hh.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod (measurableSet_E hP.lo_pos))).mono_measure
          (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
      have hh_bdd : ∀ r : ℝ × ℝ, r.2 ∈ (fam μ).E → |h r| ≤ Mh := fun r hr => by
        have := hh.2 0 (Nat.zero_le m) r ⟨trivial, hr⟩
        rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      have hint := integrable_multiOpCut_prod ϱ hd hP hp hMfs hMh
        (fun i => CmLe_of_le (Nat.succ_le_succ (Nat.zero_le m)) (hfs i)) hh_meas hh_bdd hqE
      have hint' : Integrable (fun r : ℝ × ℝ =>
          (ktKer ϱ d p (q.1 - r.1) (q.2 - r.2) * (∏ i : Fin p, (fs i q - fs i r)) * h r) * (fam μ).p r.2)
          (volume.prod (volume.restrict (fam μ).E)) :=
        hint.congr (Eventually.of_forall fun r => by ring)
      have hcv := strip_same_comp_change_var hd hP hd_lo hcomp
        (F := fun a r => ktKer ϱ d p (a.1 - r.1) (a.2 - r.2) * (∏ i : Fin p, (fs i a - fs i r)) * h r)
        (fun a r hnot => by rw [ktKer_support ϱ hd p hnot, zero_mul, zero_mul]) hq.2 hint'
      have hL : multiOpCut ϱ d (fam μ) p fs h q =
          ∫ x' : ℝ, ∫ y' in (fam μ).E,
            (ktKer ϱ d p (q.1 - x') (q.2 - y') * (∏ i : Fin p, (fs i q - fs i (x', y'))) * h (x', y')) * (fam μ).p y' := by
        unfold multiOpCut
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
        refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' _ => by ring
      rw [hL, hcv]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : q.2 - w.2 ∈ Icc a₁ a₂
      · simp only [G, hw, ↓reduceIte, sub_sub_cancel]; ring
      · simp only [G, hw, ↓reduceIte, mul_zero]
    -- Ae smoothness & derivative bound for `G w` on `Sa`!
    have hae_box : ∀ᵐ w : ℝ × ℝ ∂μBox, w ∈ Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d) :=
      ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    have hae_ne0 : ∀ᵐ w : ℝ × ℝ ∂μBox, w ≠ (0 : ℝ × ℝ) := by
      have h0 : μBox {(0 : ℝ × ℝ)} = 0 := le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
      rwa [ae_iff, show {w : ℝ × ℝ | ¬w ≠ 0} = {(0 : ℝ × ℝ)} by ext w; simp]
    have hG_cd_bd : ∀ w ∈ Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d), w ≠ (0 : ℝ × ℝ) →
        ContDiffOn ℝ m (G w) Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := by
      intro w hw hne
      have hv_lt : |w.2| < a₂ - a₁ := lt_of_le_of_lt (abs_le.mpr hw.2) h2d_lt
      set a' : ℝ := max a₁ (a₁ + w.2)
      set b' : ℝ := min a₂ (a₂ + w.2)
      have hab' : a' < b' := by
        have hv1 := (abs_lt.mp hv_lt).1; have hv2 := (abs_lt.mp hv_lt).2
        simp only [a', b', max_lt_iff, lt_min_iff]; exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      set S' : Set (ℝ × ℝ) := univ ×ˢ Icc a' b'
      have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_strip hab'
      have hmaps : ∀ q ∈ S', q - w ∈ Sa := fun q hq => by
        simp only [Sa, S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff,
          Prod.snd_sub] at hq ⊢
        exact ⟨by linarith [hq.1.2], by linarith [hq.2.2]⟩
      have hdist_pos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
        by_contra hle; push Not at hle
        have hw1 : w.1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg w.1, sq_nonneg w.2])
        have hw2 : w.2 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg w.1, sq_nonneg w.2])
        exact hne (Prod.ext hw1 hw2)
      have hr_pos : 0 < √(w.1 ^ 2 + w.2 ^ 2) := Real.sqrt_pos.mpr hdist_pos
      have hdist_le : w.1 ^ 2 + w.2 ^ 2 ≤ 5 * d ^ 2 := by
        have h1 : w.1 ^ 2 ≤ d ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hw.1) 2
        have h2 : w.2 ^ 2 ≤ (2 * d) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hw.2) 2
        nlinarith
      -- Bound `|ktKer ϱ d p w.1 w.2| ≤ Ckt * (w.1² + w.2²)^(-(p+1)/2)`!
      have hkt_bd : |ktKer ϱ d p w.1 w.2| ≤ Ckt * (w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
        unfold ktKer
        have hne_uv : ¬(w.1 = 0 ∧ w.2 = 0) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        have h1 : |ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d) * kpKer p w.1 w.2| ≤
            Mϱ ^ 2 * Ckp * (w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
          rw [abs_mul, abs_mul]
          have hsq : |ϱ.toFun (w.1 / d)| * |ϱ.toFun (w.2 / d)| ≤ Mϱ ^ 2 := by
            rw [sq]; exact mul_le_mul (hMϱ _) (hMϱ _) (abs_nonneg _) hMϱ_pos.le
          have hkp := hCkp w.1 w.2 hne_uv
          have hpow_eq : (√(w.1 ^ 2 + w.2 ^ 2) ^ (p + 1))⁻¹ =
              (w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
            rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hdist_pos.le, ← rpow_neg hdist_pos.le]
            congr 1; push_cast; ring
          rw [div_eq_mul_inv, hpow_eq] at hkp
          calc |ϱ.toFun (w.1 / d)| * |ϱ.toFun (w.2 / d)| * |kpKer p w.1 w.2|
              ≤ Mϱ ^ 2 * (Ckp * (w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2))) :=
                mul_le_mul hsq hkp (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have h2 : |kbKer ϱ d p w.1 w.2| ≤
            Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2) * (w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
          have hkb0 : |kbKer ϱ d p w.1 w.2| ≤ Ckb := by
            have := hCkb 0 le_rfl w; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
          have hpow_ge : 1 ≤ (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2) * (w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2)) := by
            rw [rpow_neg hdist_pos.le, ← div_eq_mul_inv, one_le_div (rpow_pos_of_pos hdist_pos _)]
            exact rpow_le_rpow hdist_pos.le hdist_le (by positivity)
          calc |kbKer ϱ d p w.1 w.2| ≤ Ckb * 1 := by linarith
            _ ≤ Ckb * ((5 * d ^ 2) ^ (((p : ℝ) + 1) / 2) * (w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2))) :=
                mul_le_mul_of_nonneg_left hpow_ge hCkb_nn
            _ = _ := by ring
        calc |ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d) * kpKer p w.1 w.2 + kbKer ϱ d p w.1 w.2|
            ≤ |ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d) * kpKer p w.1 w.2| + |kbKer ϱ d p w.1 w.2| := abs_add_le _ _
          _ ≤ _ := by dsimp only [Ckt]; linarith
      -- Bound each factor `fs i q - fs i (q - w)` in `C^m(S')` by `2 * Mfs i * √(w.1² + w.2²)`!
      have hfac_cd : ∀ i : Fin p, ContDiffOn ℝ m (fun q : ℝ × ℝ => fs i q - fs i (q.1 - w.1, q.2 - w.2)) S' ∧
          ∀ k ≤ m, ∀ q ∈ S',
            ‖iteratedFDerivWithin ℝ k (fun q' : ℝ × ℝ => fs i q' - fs i (q'.1 - w.1, q'.2 - w.2)) S' q‖ ≤
              2 * Mfs i * √(w.1 ^ 2 + w.2 ^ 2) := fun i => by
        obtain ⟨hcd, hbd⟩ := norm_iteratedFDerivWithin_sub_shift_le hab hv_lt (hfs_s i).1 (hfs_s i).2
        refine ⟨hcd, fun k hk q hq => ?_⟩
        have h1 := (hbd k hk q hq).1
        have huv : |w.1| + |w.2| ≤ 2 * √(w.1 ^ 2 + w.2 ^ 2) := by
          have h1' : |w.1| ≤ √(w.1 ^ 2 + w.2 ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.2])
          have h2' : |w.2| ≤ √(w.1 ^ 2 + w.2 ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.1])
          linarith
        calc ‖iteratedFDerivWithin ℝ k (fun q' : ℝ × ℝ => fs i q' - fs i (q'.1 - w.1, q'.2 - w.2)) S' q‖
            ≤ Mfs i * (|w.1| + |w.2|) := h1
          _ ≤ Mfs i * (2 * √(w.1 ^ 2 + w.2 ^ 2)) := mul_le_mul_of_nonneg_left huv (hMfs i)
          _ = 2 * Mfs i * √(w.1 ^ 2 + w.2 ^ 2) := by ring
      obtain ⟨hprod_cd, hprod_bd⟩ := contDiffOn_finset_prod_bound Finset.univ hab' m
        (M := fun i => 2 * Mfs i * √(w.1 ^ 2 + w.2 ^ 2))
        (fun i _ => by have := hMfs i; positivity)
        (fun i _ => (hfac_cd i).1)
        (fun i _ => (hfac_cd i).2)
      obtain ⟨hh_sh_cd, hh_sh_iter⟩ := contDiffOn_sub_const_strip hab hab' hmaps hh_s.1
      have hh_sh_bd : ∀ k ≤ m, ∀ q ∈ S',
          ‖iteratedFDerivWithin ℝ k (fun q' => h (q'.1 - w.1, q'.2 - w.2)) S' q‖ ≤ Mh := fun k hk q hq => by
        rw [hh_sh_iter k hk q hq]; exact hh_s.2 k hk _ (hmaps q hq)
      obtain ⟨hψ_sh_cd, hψ_sh_bd⟩ := contDiffOn_psi_snd_sub_bound hab' hψ_cd m hψ_bd (v := w.2)
      let A : ℝ × ℝ → ℝ := fun q => (∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2)
      have hA_cd : ContDiffOn ℝ m A S' := hprod_cd.mul hh_sh_cd
      obtain ⟨hZ_cd, hZ_iter⟩ := contDiffOn_zeroExt_smul hab hv_lt m A ψ hA_cd hψ_cd hψ_zero
      have hG_cd : ContDiffOn ℝ m (G w) Sa := contDiffOn_const.mul (by simpa only [smul_eq_mul] using hZ_cd)
      refine ⟨hG_cd, fun k hk q hq => ?_⟩
      have hG_smul : G w = ktKer ϱ d p w.1 w.2 •
          (fun q' : ℝ × ℝ => if q'.2 - w.2 ∈ Icc a₁ a₂ then ψ (q'.2 - w.2) • A q' else 0) :=
        funext fun q' => by simp only [G, A, Pi.smul_apply, smul_eq_mul]
      rw [hG_smul, iteratedFDerivWithin_const_smul_apply ((hZ_cd q hq).of_le (by exact_mod_cast hk))
        (uniqueDiffOn_strip hab) hq, norm_smul, Real.norm_eq_abs, hZ_iter k hk q hq]
      by_cases hmem : q.2 - w.2 ∈ Ioo a₁ a₂
      · simp only [hmem, ↓reduceIte]
        have hq' : q ∈ S' := by
          simp only [S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff]
          exact ⟨⟨hq.2.1, by linarith [hmem.1]⟩, ⟨hq.2.2, by linarith [hmem.2]⟩⟩
        have hprod_le : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j (fun q' => ∏ i : Fin p, (fs i q' - fs i (q'.1 - w.1, q'.2 - w.2))) S' q‖ ≤
            ((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * (∏ i : Fin p, Mfs i) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2) := fun j hj => by
          have h1 := hprod_bd j hj q hq'
          simp only [Finset.card_univ, Fintype.card_fin] at h1
          have h2 : ∏ i : Fin p, (2 * Mfs i * √(w.1 ^ 2 + w.2 ^ 2)) =
              (2 : ℝ) ^ p * (∏ i : Fin p, Mfs i) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
              Finset.card_univ, Fintype.card_fin]
            have hsqrt_p : √(w.1 ^ 2 + w.2 ^ 2) ^ p = (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← rpow_mul hdist_pos.le]; congr 1; ring
            rw [hsqrt_p]
          rw [h2] at h1
          calc _ ≤ _ := h1
            _ = _ := by ring
        -- Leibniz rule for `A = prod * h_sh` and then `ψ_sh * A`!
        have hA_le : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j A S' q‖ ≤
            (2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * (∏ i : Fin p, Mfs i) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2)) * Mh := fun j hj => by
          have hle := norm_iteratedFDerivWithin_mul_le hprod_cd hh_sh_cd hU' hq' (by exact_mod_cast hj)
          have hnn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
          calc ‖iteratedFDerivWithin ℝ j A S' q‖
              ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * (∏ l : Fin p, Mfs l) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2)) * Mh :=
                hle.trans (Finset.sum_le_sum fun i hi => by
                  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hprod_le i (hij.trans hj)) (Nat.cast_nonneg _))
                    (hh_sh_bd (j - i) (by omega) q hq') (norm_nonneg _) (by positivity))
            _ = (2 : ℝ) ^ j * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * (∏ i : Fin p, Mfs i) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2)) * Mh := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j by
                  exact_mod_cast Nat.sum_range_choose j]
            _ ≤ (2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * (∏ i : Fin p, Mfs i) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2)) * Mh := by
                have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
                gcongr
        have hψA_le : ‖iteratedFDerivWithin ℝ k (fun q' => ψ (q'.2 - w.2) • A q') S' q‖ ≤
            (2 : ℝ) ^ m * Mp *
              ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * (∏ i : Fin p, Mfs i) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2)) * Mh) := by
          have hle := norm_iteratedFDerivWithin_smul_le hψ_sh_cd hA_cd hU' hq' (by exact_mod_cast hk)
          have hnn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
          calc ‖iteratedFDerivWithin ℝ k (fun q' => ψ (q'.2 - w.2) • A q') S' q‖
              ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Mp *
                  ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * (∏ l : Fin p, Mfs l) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2)) * Mh) :=
                hle.trans (Finset.sum_le_sum fun i hi => by
                  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ_sh_bd i (hik.trans hk) q hq') (Nat.cast_nonneg _))
                    (hA_le (k - i) (by omega)) (norm_nonneg _) (by positivity))
            _ = (2 : ℝ) ^ k * Mp *
                  ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * (∏ i : Fin p, Mfs i) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2)) * Mh) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k by
                  exact_mod_cast Nat.sum_range_choose k]
            _ ≤ _ := by
                have h2k : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hk
                gcongr
        have hrpow_comb : (w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2)) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2) =
            (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ)) := by
          rw [← rpow_add hdist_pos]; congr 1; ring
        have hnn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
        calc |ktKer ϱ d p w.1 w.2| * ‖iteratedFDerivWithin ℝ k (fun q' => ψ (q'.2 - w.2) • A q') S' q‖
            ≤ ((Ckt + 1) * (w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2))) *
              ((2 : ℝ) ^ m * Mp *
                ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * (∏ i : Fin p, Mfs i) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2)) * Mh)) :=
              mul_le_mul (hkt_bd.trans (by
                have := rpow_nonneg hdist_pos.le (-(((p : ℝ) + 1) / 2)); nlinarith))
                hψA_le (norm_nonneg _) (by positivity)
          _ = Cfac * (∏ i : Fin p, Mfs i) * Mh *
                ((w.1 ^ 2 + w.2 ^ 2) ^ (-(((p : ℝ) + 1) / 2)) * (w.1 ^ 2 + w.2 ^ 2) ^ ((p : ℝ) / 2)) := by
              dsimp only [Cfac]; ring
          _ = B w := by rw [hrpow_comb]
      · simp only [hmem, ↓reduceIte, norm_zero, mul_zero]
        have hnn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
        dsimp only [B]; positivity
    -- Apply `contDiffOn_integral_of_dominated`!
    have hB_int : Integrable B μBox := hbox_int.const_mul _
    have hG_cd_ae : ∀ᵐ w ∂μBox, ContDiffOn ℝ m (G w) Sa := by
      filter_upwards [hae_box, hae_ne0] with w hw hne using (hG_cd_bd w hw hne).1
    have hG_meas0 : ∀ q ∈ Sa, AEStronglyMeasurable (fun w => G w q) μBox := fun q hq => by
      have hkt_m : AEStronglyMeasurable (fun w : ℝ × ℝ => ktKer ϱ d p w.1 w.2) μBox := by
        unfold ktKer
        have h1 : AEStronglyMeasurable (fun w : ℝ × ℝ => ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d)) μBox :=
          ((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).mul
            (ϱ.smooth.continuous.comp (continuous_snd.div_const d))).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun w : ℝ × ℝ => kpKer p w.1 w.2) μBox := by
          have hc : ContinuousOn (fun w : ℝ × ℝ => kpKer p w.1 w.2) {(0 : ℝ × ℝ)}ᶜ :=
            continuousOn_kpKer p
          have hma : AEStronglyMeasurable (fun w : ℝ × ℝ => kpKer p w.1 w.2)
              (μBox.restrict {(0 : ℝ × ℝ)}ᶜ) :=
            hc.aestronglyMeasurable (isOpen_compl_singleton.measurableSet)
          have hrest : μBox.restrict {(0 : ℝ × ℝ)}ᶜ = μBox := by
            refine Measure.restrict_eq_self_of_ae_mem ?_
            filter_upwards [hae_ne0] with w hw; exact hw
          rwa [hrest] at hma
        have h3 : AEStronglyMeasurable (fun w : ℝ × ℝ => kbKer ϱ d p w.1 w.2) μBox :=
          (kbKer_props ϱ hd p).1.continuous.aestronglyMeasurable
        exact (h1.mul h2).add h3
      have hrest_m : AEStronglyMeasurable (fun w : ℝ × ℝ =>
          if q.2 - w.2 ∈ Icc a₁ a₂ then
            ψ (q.2 - w.2) * ((∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2))
          else 0) μBox := by
        have hset : MeasurableSet {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} :=
          (continuous_const.sub continuous_snd).measurable measurableSet_Icc
        have hS_cont : ContinuousOn (fun w : ℝ × ℝ =>
            ψ (q.2 - w.2) * ((∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) * h (q.1 - w.1, q.2 - w.2)))
            {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} := by
          have hmaps_q : MapsTo (fun w : ℝ × ℝ => (q.1 - w.1, q.2 - w.2))
              {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} Sa := fun w hw => ⟨trivial, hw⟩
          have hsub_c : ContinuousOn (fun w : ℝ × ℝ => (q.1 - w.1, q.2 - w.2))
              {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} :=
            ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)).continuousOn
          have hprod_c : ContinuousOn (fun w : ℝ × ℝ => ∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2)))
              {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} := by
            have hterm : ∀ i : Fin p, ContinuousOn (fun w : ℝ × ℝ => fs i q - fs i (q.1 - w.1, q.2 - w.2))
                {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} := fun i =>
              continuousOn_const.sub ((hfs_s i).1.continuousOn.comp hsub_c hmaps_q)
            induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
            | empty => simpa using continuousOn_const
            | insert i s hi ih =>
              have heq : (fun w : ℝ × ℝ => ∏ j ∈ insert i s, (fs j q - fs j (q.1 - w.1, q.2 - w.2))) =
                  fun w => (fs i q - fs i (q.1 - w.1, q.2 - w.2)) * ∏ j ∈ s, (fs j q - fs j (q.1 - w.1, q.2 - w.2)) :=
                funext fun w => Finset.prod_insert hi
              rw [heq]; exact (hterm i).mul ih
          exact (hψ_cd.continuous.comp (continuous_const.sub continuous_snd)).continuousOn.mul
            (hprod_c.mul (hh_s.1.continuousOn.comp hsub_c hmaps_q))
        have hind : AEStronglyMeasurable (Set.indicator {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂}
            (fun w : ℝ × ℝ => ψ (q.2 - w.2) * ((∏ i : Fin p, (fs i q - fs i (q.1 - w.1, q.2 - w.2))) *
              h (q.1 - w.1, q.2 - w.2)))) μBox :=
          (aestronglyMeasurable_indicator_iff hset).mpr (hS_cont.aestronglyMeasurable hset)
        refine hind.congr (Eventually.of_forall fun w => ?_)
        by_cases hw : q.2 - w.2 ∈ Icc a₁ a₂
        · simp only [Set.indicator, Set.mem_ofPred_eq, hw, ↓reduceIte]
        · simp only [Set.indicator, Set.mem_ofPred_eq, hw, ↓reduceIte]
      exact hkt_m.mul hrest_m
    have hG_meas : ∀ k ≤ m, ∀ q ∈ Sa,
        AEStronglyMeasurable (fun w => iteratedFDerivWithin ℝ k (G w) Sa q) μBox := fun k hk =>
      aesm_iteratedFDerivWithin_strip hab k G
        (hG_cd_ae.mono fun _ hw => hw.of_le (by exact_mod_cast hk)) hG_meas0
    have hG_le : ∀ k ≤ m, ∀ᵐ w ∂μBox, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := fun k hk => by
      filter_upwards [hae_box, hae_ne0] with w hw hne q hq using (hG_cd_bd w hw hne).2 k hk q hq
    obtain ⟨hI_cd, hI_bd⟩ := contDiffOn_integral_of_dominated hab m G B hG_cd_ae hG_meas hG_le hB_int
    refine ⟨hI_cd.congr hG_eq_op, fun k hk q hq => ?_⟩
    rw [iteratedFDerivWithin_congr hG_eq_op hq k]
    have h1 := (hI_bd k hk q hq).2
    have hB_eval : ∫ w, B w ∂μBox = Cfac * (∏ i : Fin p, Mfs i) * Mh * Ibox := by
      dsimp only [B, Ibox]; exact MeasureTheory.integral_const_mul _ _
    rw [hB_eval] at h1
    have hnn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
    calc ‖iteratedFDerivWithin ℝ k (fun q => ∫ w, G w q ∂μBox) Sa q‖
        ≤ Cfac * (∏ i : Fin p, Mfs i) * Mh * Ibox := h1
      _ ≤ Cfac * (Ibox + 1) * (∏ i : Fin p, Mfs i) * Mh := by nlinarith [mul_nonneg hCfac_pos.le (mul_nonneg hnn hMh)]
  exact (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mpr
    ⟨hcomp_bound (fam μ).lo (fam μ).hi (psiPlusT (fam μ)) (Or.inl ⟨rfl, rfl, rfl⟩),
     hcomp_bound (-(fam μ).hi) (-(fam μ).lo) (psiMinusT (fam μ)) (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Uniform `C^m` bound for `remOpNear` across a `SquareFam a c C μ₀ fam`. -/
theorem CmLe_remOpNear_unif (ϱ : GevreyBump) {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∃ Cnr : ℝ, 0 < Cnr ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ (Z h : ℝ × ℝ → ℝ) (M0 M1 M Mh : ℝ),
        SmallZ (fam μ) 1 M0 M1 Z → M0 ≤ dT a / 20 → 0 ≤ M → 0 ≤ Mh →
        CmLe (fam μ) (m + 1) Z M → CmLe (fam μ) m h Mh →
        CmLe (fam μ) m (remOpNear ϱ (dT a) (fam μ) n Z h)
          (Cnr * M ^ (n + 1) * (1 + M) ^ m * Mh) := by
  set d : ℝ := dT a
  obtain ⟨hd, _, hd_fam⟩ := dT_props hF
  obtain ⟨Mϱ, hMϱ_pos, hMϱ⟩ := gevreyBump_bdd ϱ
  obtain ⟨Mp0, hMp0_nn, hMp0⟩ := squareFam_psiT_bounds hF m
  let Mp : ℝ := Mp0 + 1
  have hMp_pos : 0 < Mp := by linarith
  obtain ⟨Crem0, hCrem0_nn, hCrem0⟩ := phiRem_contDiff_and_bound n m
  let Crem : ℝ := Crem0 + 1
  have hCrem_pos : 0 < Crem := by linarith
  obtain ⟨Ccomp, hCcomp1, hCcomp⟩ := contDiffOn_comp_1d_bound_unif m
  set μBox : Measure (ℝ × ℝ) := volume.restrict (Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d))
  have hbox_int : Integrable (fun w : ℝ × ℝ => (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ))) μBox :=
    integrable_inv_sqrt_box hd
  set Ibox : ℝ := ∫ w : ℝ × ℝ, (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ)) ∂μBox
  have hIbox_nn : 0 ≤ Ibox := integral_nonneg fun w => rpow_nonneg (by positivity) _
  let Cfac : ℝ := Mϱ ^ 2 * (2 * π)⁻¹ * Mp * (2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 : ℝ) ^ m *
    ((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ m * Ccomp * Crem
  have hCfac_pos : 0 < Cfac := by positivity
  refine ⟨Cfac * (Ibox + 1), by positivity, fun μ hμ Z h M0 M1 M Mh hSmall hM0_d hM hMh hZ hh => ?_⟩
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hd_lo : 2 * d < 2 * (fam μ).lo := (hd_fam μ hμ).2
  have hd_w : 2 * d < (fam μ).hi - (fam μ).lo := two_mul_dT_lt_width hF hμ
  have hZ_qtr : ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E → ∀ q' : ℝ × ℝ, q'.2 ∈ (fam μ).E →
      |Z q - Z q'| ≤ √((q.1 - q'.1) ^ 2 + (q.2 - q'.2) ^ 2) / 4 := fun q hq q' hq' => by
    have hS := stripOfTorus_isStrip hP
    have hSmall_s : SmallZ (stripOfTorus (fam μ)) 1 M0 M1 Z :=
      ⟨hSmall.M0_nonneg, hSmall.M1_nonneg, hSmall.bound0, hSmall.bound1, hSmall.small0, hSmall.small1⟩
    simpa only [div_one] using SmallZ.abs_sub_le_quarter hS one_pos hSmall_s
      (by simpa [stripOfTorus_E] using hq) (by simpa [stripOfTorus_E] using hq')
  have hcomp_bound : ∀ (a₁ a₂ : ℝ) (ψ : ℝ → ℝ),
      ((a₁ = (fam μ).lo ∧ a₂ = (fam μ).hi ∧ ψ = psiPlusT (fam μ)) ∨
       (a₁ = -(fam μ).hi ∧ a₂ = -(fam μ).lo ∧ ψ = psiMinusT (fam μ))) →
      ContDiffOn ℝ m (remOpNear ϱ d (fam μ) n Z h) (univ ×ˢ Icc a₁ a₂) ∧
      ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a₁ a₂,
        ‖iteratedFDerivWithin ℝ k (remOpNear ϱ d (fam μ) n Z h) (univ ×ˢ Icc a₁ a₂) q‖ ≤
          Cfac * (Ibox + 1) * M ^ (n + 1) * (1 + M) ^ m * Mh := by
    intro a₁ a₂ ψ hcomp
    have hab : a₁ < a₂ := by
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> linarith [hP.lo_lt_hi]
    have h2d_lt : 2 * d < a₂ - a₁ := by
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> linarith
    have hψ_cd : ContDiff ℝ ∞ ψ := by
      rcases hcomp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact contDiff_psiPlusT hP
      · exact contDiff_psiMinusT hP
    have hψ_zero : ∀ t, t ∉ Ioo a₁ a₂ → ψ t = 0 := fun t ht => by
      have hS := stripOfTorus_isStrip hP
      rcases hcomp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [psiPlusT_eq_mul_psiPlus hP, psiPlus_eq_zero_of_not_mem hS ht, mul_zero]
      · rw [psiMinusT_eq_mul_psiMinus hP, psiMinus_eq_zero_of_not_mem hS ht, mul_zero]
    have hψ_bd : ∀ k ≤ m, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ Mp := fun k hk t => by
      rcases hcomp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ((hMp0 μ hμ k hk t).1).trans (by linarith)
      · exact ((hMp0 μ hμ k hk t).2).trans (by linarith)
    set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
    have hsub_E : ∀ q ∈ Sa, q.2 ∈ (fam μ).E := fun q hq => by
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact ⟨by rw [abs_of_nonneg (by linarith [hq.2.1, hP.lo_pos])]; exact hq.2.1,
          by rw [abs_of_nonneg (by linarith [hq.2.1, hP.lo_pos])]; exact hq.2.2⟩
      · exact ⟨by rw [abs_of_nonpos (by linarith [hq.2.2, hP.lo_pos])]; linarith [hq.2.2],
          by rw [abs_of_nonpos (by linarith [hq.2.2, hP.lo_pos])]; linarith [hq.2.1]⟩
    have hZ_s : ContDiffOn ℝ (m + 1) Z Sa ∧ ∀ k ≤ m + 1, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k Z Sa q‖ ≤ M := by
      have h2 := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp hZ
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact h2.1
      · exact h2.2
    have hh_s : ContDiffOn ℝ m h Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k h Sa q‖ ≤ Mh := by
      have h2 := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp hh
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact h2.1
      · exact h2.2
    let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun w q =>
      ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d) *
        (if q.2 - w.2 ∈ Icc a₁ a₂ then
          ψ (q.2 - w.2) * (remKer n w.1 w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) * h (q.1 - w.1, q.2 - w.2))
        else 0)
    let B : ℝ × ℝ → ℝ := fun w =>
      Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh * (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ))
    have hG_eq_op : ∀ q ∈ Sa, remOpNear ϱ d (fam μ) n Z h q = ∫ w : ℝ × ℝ, G w q ∂μBox := fun q hq => by
      have hqE := hsub_E q hq
      have hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict (fam μ).E)) :=
        (hh.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod (measurableSet_E hP.lo_pos))).mono_measure
          (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
      have hh_bdd : ∀ r : ℝ × ℝ, r.2 ∈ (fam μ).E → |h r| ≤ Mh := fun r hr => by
        have := hh.2 0 (Nat.zero_le m) r ⟨trivial, hr⟩
        rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      -- Reuse integrability from `integrable_remOpStrip_prod` on `stripOfTorus (fam μ)`!
      have hS := stripOfTorus_isStrip hP
      have hc0 : 0 < (fam μ).b 0 - (fam μ).b π := torus_b_zero_sub_pi_pos hP
      have hSmall_s : SmallZ (stripOfTorus (fam μ)) 1 M0 M1 Z :=
        ⟨hSmall.M0_nonneg, hSmall.M1_nonneg, hSmall.bound0, hSmall.bound1, hSmall.small0, hSmall.small1⟩
      have hi_strip := integrable_remOpStrip_prod hS one_pos hn hSmall_s hMh
        (by simpa only [stripOfTorus_E] using hh_meas)
        (by simpa only [stripOfTorus_E] using hh_bdd) (by simpa only [stripOfTorus_E] using hqE)
      simp only [stripOfTorus_E, div_one] at hi_strip
      have hint' : Integrable (fun r : ℝ × ℝ =>
          (ϱ.toFun ((q.1 - r.1) / d) * ϱ.toFun ((q.2 - r.2) / d) *
            remKer n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * h r) * (fam μ).p r.2)
          (volume.prod (volume.restrict (fam μ).E)) := by
        have hmeas_1 : AEStronglyMeasurable (fun r : ℝ × ℝ =>
            ϱ.toFun ((q.1 - r.1) / d) * ϱ.toFun ((q.2 - r.2) / d))
            (volume.prod (volume.restrict (fam μ).E)) :=
          ((ϱ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const d)).mul
            (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_snd).div_const d))).aestronglyMeasurable
        have hE_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod (volume.restrict (fam μ).E)), r.2 ∈ (fam μ).E := by
          have h1' : ∀ᵐ y : ℝ ∂(volume.restrict (fam μ).E), y ∈ (fam μ).E :=
            ae_restrict_mem (measurableSet_E hP.lo_pos)
          have h2' : (volume.restrict (fam μ).E) (fam μ).Eᶜ = 0 := by rwa [ae_iff] at h1'
          rw [ae_iff]; have hsub : {r : ℝ × ℝ | ¬r.2 ∈ (fam μ).E} = univ ×ˢ (fam μ).Eᶜ := by ext r; simp
          rw [hsub, Measure.prod_prod, h2', mul_zero]
        have hmeas_2 : AEStronglyMeasurable (fun r : ℝ × ℝ =>
            remKer n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * h r * (fam μ).p r.2)
            (volume.prod (volume.restrict (fam μ).E)) := by
          refine (hi_strip.aestronglyMeasurable.const_mul ((fam μ).b 0 - (fam μ).b π)).congr ?_
          filter_upwards [hE_ae] with r hr
          have hr_pi : |r.2| ≤ π := (lt_of_le_of_lt hr.2 hP.hi_lt_pi).le
          rw [stripOfTorus_p hP hr_pi]; field_simp [hc0.ne']
        refine (hi_strip.norm.const_mul (Mϱ ^ 2 * ((fam μ).b 0 - (fam μ).b π))).mono'
          ((hmeas_1.mul hmeas_2).congr (Eventually.of_forall fun r => by simp only [Pi.mul_apply]; ring)) ?_
        filter_upwards [hE_ae] with r hr
        have hr_pi : |r.2| ≤ π := (lt_of_le_of_lt hr.2 hP.hi_lt_pi).le
        rw [Real.norm_eq_abs, Real.norm_eq_abs, stripOfTorus_p hP hr_pi]
        have h1 : |ϱ.toFun ((q.1 - r.1) / d) * ϱ.toFun ((q.2 - r.2) / d)| ≤ Mϱ ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul (hMϱ _) (hMϱ _) (abs_nonneg _) hMϱ_pos.le
        have h2 : |remKer n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * ((fam μ).p r.2 / ((fam μ).b 0 - (fam μ).b π) * h r)| *
            ((fam μ).b 0 - (fam μ).b π) =
            |remKer n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * ((fam μ).p r.2 * h r)| := by
          calc _ = |remKer n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * ((fam μ).p r.2 / ((fam μ).b 0 - (fam μ).b π) * h r)| *
                |(fam μ).b 0 - (fam μ).b π| := by rw [abs_of_pos hc0]
            _ = _ := by rw [← abs_mul]; congr 1; field_simp [hc0.ne']
        calc |(ϱ.toFun ((q.1 - r.1) / d) * ϱ.toFun ((q.2 - r.2) / d) * remKer n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * h r) *
                (fam μ).p r.2|
            = |ϱ.toFun ((q.1 - r.1) / d) * ϱ.toFun ((q.2 - r.2) / d)| *
                |remKer n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * ((fam μ).p r.2 * h r)| := by
              simp only [abs_mul]; ring
          _ ≤ Mϱ ^ 2 * |remKer n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * ((fam μ).p r.2 * h r)| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = Mϱ ^ 2 * ((fam μ).b 0 - (fam μ).b π) *
                |remKer n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * ((fam μ).p r.2 / ((fam μ).b 0 - (fam μ).b π) * h r)| := by
              rw [← h2]; ring
      have hsupp : ∀ a r : ℝ × ℝ, d ≤ |a.1 - r.1| ∨ 2 * d ≤ |a.2 - r.2| →
          ϱ.toFun ((a.1 - r.1) / d) * ϱ.toFun ((a.2 - r.2) / d) *
            remKer n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * h r = 0 := fun a r hnot => by
        obtain ⟨rb, hrb, hzero⟩ := ϱ.support
        rcases hnot with h1 | h2
        · have hgt : rb ≤ |(a.1 - r.1) / d| := le_trans hrb.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact h1)
          rw [hzero _ hgt, zero_mul, zero_mul, zero_mul]
        · have hgt : rb ≤ |(a.2 - r.2) / d| := le_trans hrb.le (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; linarith)
          rw [hzero _ hgt, mul_zero, zero_mul, zero_mul]
      have hcv := strip_same_comp_change_var hd hP hd_lo hcomp hsupp hq.2 hint'
      have hL : remOpNear ϱ d (fam μ) n Z h q =
          ∫ x' : ℝ, ∫ y' in (fam μ).E,
            (ϱ.toFun ((q.1 - x') / d) * ϱ.toFun ((q.2 - y') / d) *
              remKer n (q.1 - x') (q.2 - y') (Z q - Z (x', y')) * h (x', y')) * (fam μ).p y' := by
        unfold remOpNear
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
        refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' _ => by ring
      rw [hL, hcv]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : q.2 - w.2 ∈ Icc a₁ a₂
      · simp only [G, hw, ↓reduceIte, sub_sub_cancel]; ring
      · simp only [G, hw, ↓reduceIte, mul_zero]
    have hae_box : ∀ᵐ w : ℝ × ℝ ∂μBox, w ∈ Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d) :=
      ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    have hae_ne0 : ∀ᵐ w : ℝ × ℝ ∂μBox, w ≠ (0 : ℝ × ℝ) := by
      have h0 : μBox {(0 : ℝ × ℝ)} = 0 := le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
      rwa [ae_iff, show {w : ℝ × ℝ | ¬w ≠ 0} = {(0 : ℝ × ℝ)} by ext w; simp]
    have hG_cd_bd : ∀ w ∈ Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d), w ≠ (0 : ℝ × ℝ) →
        ContDiffOn ℝ m (G w) Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := by
      intro w hw hne
      have hv_lt : |w.2| < a₂ - a₁ := lt_of_le_of_lt (abs_le.mpr hw.2) h2d_lt
      set a' : ℝ := max a₁ (a₁ + w.2)
      set b' : ℝ := min a₂ (a₂ + w.2)
      have hab' : a' < b' := by
        have hv1 := (abs_lt.mp hv_lt).1; have hv2 := (abs_lt.mp hv_lt).2
        simp only [a', b', max_lt_iff, lt_min_iff]; exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      set S' : Set (ℝ × ℝ) := univ ×ˢ Icc a' b'
      have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_strip hab'
      have hS'_sub : S' ⊆ Sa := prod_mono Subset.rfl fun y hy =>
        ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
      have hmaps : ∀ q ∈ S', q - w ∈ Sa := fun q hq => by
        simp only [Sa, S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff,
          Prod.snd_sub] at hq ⊢
        exact ⟨by linarith [hq.1.2], by linarith [hq.2.2]⟩
      have huv_ne : ¬(w.1 = 0 ∧ w.2 = 0) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
      set r : ℝ := √(w.1 ^ 2 + w.2 ^ 2)
      have hr_pos : 0 < r := sqrt_sq_add_sq_pos huv_ne
      set cv : ℝ := w.2 / r
      have hcv_le : |cv| ≤ 1 := abs_div_sqrt_le_one w.1 w.2
      obtain ⟨hphi_cd, hphi_bd⟩ := hCrem0 cv hcv_le
      let s : ℝ × ℝ → ℝ := fun q => (Z q - Z (q.1 - w.1, q.2 - w.2)) / r
      obtain ⟨hΔ_cd, hΔ_bd⟩ := norm_iteratedFDerivWithin_sub_shift_le hab hv_lt hZ_s.1 hZ_s.2
      have hs_cd : ContDiffOn ℝ m s S' := hΔ_cd.div_const r
      have hs_maps : ∀ q ∈ S', s q ∈ Icc (-(1 / 4 : ℝ)) (1 / 4) := fun q hq => by
        rw [mem_Icc, ← abs_le, show s q = (Z q - Z (q.1 - w.1, q.2 - w.2)) / r from rfl,
          abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
        have h1 := hZ_qtr q (hsub_E q (hS'_sub hq)) (q.1 - w.1, q.2 - w.2) (hsub_E _ (hmaps q hq))
        rw [show q.1 - (q.1 - w.1, q.2 - w.2).1 = w.1 by dsimp only; ring,
          show q.2 - (q.1 - w.1, q.2 - w.2).2 = w.2 by dsimp only; ring] at h1
        linarith
      have hs_bd : ∀ k ≤ m, ∀ q ∈ S', ‖iteratedFDerivWithin ℝ k s S' q‖ ≤ 2 * M := fun k hk q hq => by
        have hs_eq : s = r⁻¹ • fun q' => Z q' - Z (q'.1 - w.1, q'.2 - w.2) :=
          funext fun q' => by simp [s, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
        rw [hs_eq, iteratedFDerivWithin_const_smul_apply ((hΔ_cd q hq).of_le (by exact_mod_cast hk)) hU' hq,
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
        have huv : |w.1| + |w.2| ≤ 2 * r := by
          have h1' : |w.1| ≤ r := abs_fst_le_sqrt w.1 w.2
          have h2' : |w.2| ≤ r := abs_snd_le_sqrt w.1 w.2
          linarith
        calc r⁻¹ * ‖iteratedFDerivWithin ℝ k (fun q' => Z q' - Z (q'.1 - w.1, q'.2 - w.2)) S' q‖
            ≤ r⁻¹ * (M * (2 * r)) := mul_le_mul_of_nonneg_left
                ((hΔ_bd k hk q hq).1.trans (mul_le_mul_of_nonneg_left huv hM)) (inv_nonneg.mpr hr_pos.le)
          _ = 2 * M := by field_simp [hr_pos.ne']
      obtain ⟨hphis_cd, hphis_bd⟩ := hCcomp hab' (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 8)
        hCrem_pos.le (by positivity : 0 ≤ 2 * M) hphi_cd
        (fun j hj t ht => (hphi_bd j hj t ht).trans (by linarith)) hs_cd hs_maps hs_bd
      obtain ⟨hspow_cd, hspow_bd⟩ := contDiffOn_pow_bound_strip hab' (n + 1) (by positivity : 0 ≤ 2 * M) hs_cd hs_bd
      obtain ⟨hh_sh_cd, hh_sh_iter⟩ := contDiffOn_sub_const_strip hab hab' hmaps hh_s.1
      have hh_sh_bd : ∀ k ≤ m, ∀ q ∈ S',
          ‖iteratedFDerivWithin ℝ k (fun q' => h (q'.1 - w.1, q'.2 - w.2)) S' q‖ ≤ Mh := fun k hk q hq => by
        rw [hh_sh_iter k hk q hq]; exact hh_s.2 k hk _ (hmaps q hq)
      obtain ⟨hψ_sh_cd, hψ_sh_bd⟩ := contDiffOn_psi_snd_sub_bound hab' hψ_cd m hψ_bd (v := w.2)
      have hrem_eq : ∀ q ∈ S', remKer n w.1 w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) =
          ((2 * π)⁻¹ * r⁻¹) * (s q ^ (n + 1) * phiRem n cv (s q)) := fun q _ => by
        unfold remKer; simp only [huv_ne, ↓reduceIte, r, cv, s]; ring
      let A : ℝ × ℝ → ℝ := fun q => ((2 * π)⁻¹ * r⁻¹) * (s q ^ (n + 1) * phiRem n cv (s q) * h (q.1 - w.1, q.2 - w.2))
      have hA_cd : ContDiffOn ℝ m A S' := contDiffOn_const.mul ((hspow_cd.mul hphis_cd).mul hh_sh_cd)
      obtain ⟨hZ_cd, hZ_iter⟩ := contDiffOn_zeroExt_smul hab hv_lt m A ψ hA_cd hψ_cd hψ_zero
      have hG_eq : EqOn (G w) (fun q => (ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d)) •
          (if q.2 - w.2 ∈ Icc a₁ a₂ then ψ (q.2 - w.2) • A q else 0)) Sa := fun q hq => by
        by_cases hmem : q.2 - w.2 ∈ Icc a₁ a₂
        · have hq' : q ∈ S' := by
            simp only [S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff]
            exact ⟨⟨hq.2.1, by linarith [hmem.1]⟩, ⟨hq.2.2, by linarith [hmem.2]⟩⟩
          simp only [G, A, hmem, ↓reduceIte, smul_eq_mul, hrem_eq q hq']; ring
        · simp only [G, hmem, ↓reduceIte, smul_zero, mul_zero]
      have hsm_cd : ContDiffOn ℝ m (fun q : ℝ × ℝ => (ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d)) •
          (if q.2 - w.2 ∈ Icc a₁ a₂ then ψ (q.2 - w.2) • A q else 0)) Sa :=
        contDiffOn_const.mul hZ_cd
      have hG_cd : ContDiffOn ℝ m (G w) Sa := hsm_cd.congr hG_eq
      refine ⟨hG_cd, fun k hk q hq => ?_⟩
      have hG_smul : EqOn (G w) ((ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d)) •
          (fun q : ℝ × ℝ => if q.2 - w.2 ∈ Icc a₁ a₂ then ψ (q.2 - w.2) • A q else 0)) Sa := hG_eq
      rw [iteratedFDerivWithin_congr hG_smul hq k,
        iteratedFDerivWithin_const_smul_apply ((hZ_cd q hq).of_le (by exact_mod_cast hk))
          (uniqueDiffOn_strip hab) hq,
        norm_smul, Real.norm_eq_abs, hZ_iter k hk q hq]
      by_cases hmem : q.2 - w.2 ∈ Ioo a₁ a₂
      · simp only [hmem, ↓reduceIte]
        have hq' : q ∈ S' := by
          simp only [S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff]
          exact ⟨⟨hq.2.1, by linarith [hmem.1]⟩, ⟨hq.2.2, by linarith [hmem.2]⟩⟩
        have h1M : (1 + 2 * M) ^ m ≤ (2 : ℝ) ^ m * (1 + M) ^ m := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) m
        -- Bound `s^(n+1) * phiRem(s)` in `C^m(S')`!
        have hsp_le : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j (fun q' => s q' ^ (n + 1) * phiRem n cv (s q')) S' q‖ ≤
            (2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
              (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m) := fun j hj => by
          have hle := norm_iteratedFDerivWithin_mul_le hspow_cd hphis_cd hU' hq' (by exact_mod_cast hj)
          calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                  (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m) :=
                hle.trans (Finset.sum_le_sum fun i hi => by
                  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  have h1 := hspow_bd i (hij.trans hj) q hq'
                  rw [mul_pow] at h1
                  have h2 : ‖iteratedFDerivWithin ℝ (j - i) (fun p => phiRem n cv (s p)) S' q‖ ≤
                      Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m := by
                    calc _ ≤ Ccomp * Crem * (1 + 2 * M) ^ m := hphis_bd (j - i) (by omega) q hq'
                      _ ≤ Ccomp * Crem * ((2 : ℝ) ^ m * (1 + M) ^ m) :=
                          mul_le_mul_of_nonneg_left h1M (by positivity)
                      _ = _ := by ring
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) (Nat.cast_nonneg _))
                    h2 (norm_nonneg _) (by positivity))
            _ = (2 : ℝ) ^ j * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                  (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j by
                  exact_mod_cast Nat.sum_range_choose j]
            _ ≤ _ := by
                have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
                gcongr
        -- Bound `A` in `C^m(S')`!
        have hA_le : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j A S' q‖ ≤
            ((2 * π)⁻¹ * r⁻¹) * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
              (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m)) * Mh) := fun j hj => by
          have hA_eq : A = ((2 * π)⁻¹ * r⁻¹) • fun q' => (s q' ^ (n + 1) * phiRem n cv (s q')) * h (q'.1 - w.1, q'.2 - w.2) :=
            funext fun q' => by simp [A, Pi.smul_apply, smul_eq_mul]
          rw [hA_eq, iteratedFDerivWithin_const_smul_apply (((hspow_cd.mul hphis_cd).mul hh_sh_cd q hq').of_le (by exact_mod_cast hj)) hU' hq',
            norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2 * π)⁻¹ * r⁻¹)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hle := norm_iteratedFDerivWithin_mul_le (hspow_cd.mul hphis_cd) hh_sh_cd hU' hq' (by exact_mod_cast hj)
          calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                    (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m)) * Mh :=
                hle.trans (Finset.sum_le_sum fun i hi => by
                  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hsp_le i (hij.trans hj)) (Nat.cast_nonneg _))
                    (hh_sh_bd (j - i) (by omega) q hq') (norm_nonneg _) (by positivity))
            _ = (2 : ℝ) ^ j * ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                  (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m)) * Mh := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j by
                  exact_mod_cast Nat.sum_range_choose j]
            _ ≤ _ := by
                have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
                gcongr
        have hψA_le : ‖iteratedFDerivWithin ℝ k (fun q' => ψ (q'.2 - w.2) • A q') S' q‖ ≤
            (2 : ℝ) ^ m * Mp * (((2 * π)⁻¹ * r⁻¹) *
              ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m)) * Mh)) := by
          have hle := norm_iteratedFDerivWithin_smul_le hψ_sh_cd hA_cd hU' hq' (by exact_mod_cast hk)
          calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Mp *
                  (((2 * π)⁻¹ * r⁻¹) * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                    (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m)) * Mh)) :=
                hle.trans (Finset.sum_le_sum fun i hi => by
                  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ_sh_bd i (hik.trans hk) q hq') (Nat.cast_nonneg _))
                    (hA_le (k - i) (by omega)) (norm_nonneg _) (by positivity))
            _ = (2 : ℝ) ^ k * Mp * (((2 * π)⁻¹ * r⁻¹) *
                  ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                    (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m)) * Mh)) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k by
                  exact_mod_cast Nat.sum_range_choose k]
            _ ≤ _ := by
                have h2k : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hk
                gcongr
        have hϱ_le : |ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d)| ≤ Mϱ ^ 2 := by
          rw [abs_mul, sq]; exact mul_le_mul (hMϱ _) (hMϱ _) (abs_nonneg _) hMϱ_pos.le
        have hr_inv : r⁻¹ = (w.1 ^ 2 + w.2 ^ 2) ^ (-(1 / 2 : ℝ)) := by
          rw [show r = √(w.1 ^ 2 + w.2 ^ 2) from rfl, Real.sqrt_eq_rpow, ← rpow_neg (by positivity)]
        calc |ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d)| * ‖iteratedFDerivWithin ℝ k (fun q' => ψ (q'.2 - w.2) • A q') S' q‖
            ≤ Mϱ ^ 2 * ((2 : ℝ) ^ m * Mp * (((2 * π)⁻¹ * r⁻¹) *
                ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                  (Ccomp * Crem * (2 : ℝ) ^ m * (1 + M) ^ m)) * Mh))) :=
              mul_le_mul hϱ_le hψA_le (norm_nonneg _) (by positivity)
          _ = B w := by dsimp only [B, Cfac]; rw [hr_inv]; ring
      · simp only [hmem, ↓reduceIte, norm_zero, mul_zero]; dsimp only [B]; positivity
    have hB_int : Integrable B μBox := hbox_int.const_mul _
    have hG_cd_ae : ∀ᵐ w ∂μBox, ContDiffOn ℝ m (G w) Sa := by
      filter_upwards [hae_box, hae_ne0] with w hw hne using (hG_cd_bd w hw hne).1
    have hG_meas0 : ∀ q ∈ Sa, AEStronglyMeasurable (fun w => G w q) μBox := fun q hq => by
      have h1 : AEStronglyMeasurable (fun w : ℝ × ℝ => ϱ.toFun (w.1 / d) * ϱ.toFun (w.2 / d)) μBox :=
        ((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).mul
          (ϱ.smooth.continuous.comp (continuous_snd.div_const d))).aestronglyMeasurable
      have hset : MeasurableSet {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} :=
        (continuous_const.sub continuous_snd).measurable measurableSet_Icc
      have hset0 : MeasurableSet ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) :=
        hset.diff (measurableSet_singleton 0)
      have hrem_cont : ContinuousOn (fun w : ℝ × ℝ =>
          ψ (q.2 - w.2) * (remKer n w.1 w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) * h (q.1 - w.1, q.2 - w.2)))
          ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) := by
        have hmaps_q : MapsTo (fun w : ℝ × ℝ => (q.1 - w.1, q.2 - w.2))
            ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) Sa := fun w hw => ⟨trivial, hw.1⟩
        have hsub_c : ContinuousOn (fun w : ℝ × ℝ => (q.1 - w.1, q.2 - w.2))
            ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) :=
          ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)).continuousOn
        have hZ_diff : ContinuousOn (fun w : ℝ × ℝ => Z q - Z (q.1 - w.1, q.2 - w.2))
            ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) :=
          continuousOn_const.sub (hZ_s.1.continuousOn.comp hsub_c hmaps_q)
        have hrem_c : ContinuousOn (fun w : ℝ × ℝ =>
            deltaKer w.1 w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) -
              ∑ p ∈ Finset.Icc 1 n, kpKer p w.1 w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p)
            ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) := by
          have hmaps_ne : MapsTo (fun w : ℝ × ℝ => w)
              ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) {(0 : ℝ × ℝ)}ᶜ :=
            fun _ hw => hw.2
          have hdk_c : ContinuousOn (fun w : ℝ × ℝ => deltaKer w.1 w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)))
              ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) := by
            have h1 : ContinuousOn (fun w : ℝ × ℝ =>
                (2 * π * √(w.1 ^ 2 + (w.2 + (Z q - Z (q.1 - w.1, q.2 - w.2))) ^ 2))⁻¹)
                ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) := by
              refine ContinuousOn.inv₀ (continuousOn_const.mul
                (Real.continuous_sqrt.comp_continuousOn
                  ((continuousOn_fst.pow 2).add ((continuousOn_snd.add hZ_diff).pow 2)))) fun w hw => ?_
              have hne : ¬(w.1 = 0 ∧ w.2 = 0) := fun ⟨h1, h2⟩ => hw.2 (Prod.ext h1 h2)
              have hr_pos : 0 < √(w.1 ^ 2 + w.2 ^ 2) := sqrt_sq_add_sq_pos hne
              have hqtr : |Z q - Z (q.1 - w.1, q.2 - w.2)| ≤ √(w.1 ^ 2 + w.2 ^ 2) / 4 := by
                have h0 := hZ_qtr q (hsub_E q hq) (q.1 - w.1, q.2 - w.2) (hsub_E _ (hmaps_q hw))
                rw [show q.1 - (q.1 - w.1, q.2 - w.2).1 = w.1 by dsimp only; ring,
                  show q.2 - (q.1 - w.1, q.2 - w.2).2 = w.2 by dsimp only; ring] at h0
                exact h0
              have hpos : 0 < w.1 ^ 2 + (w.2 + (Z q - Z (q.1 - w.1, q.2 - w.2))) ^ 2 := by
                by_contra hle; push Not at hle
                have hw1 : w.1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg w.1, sq_nonneg (w.2 + (Z q - Z (q.1 - w.1, q.2 - w.2)))])
                have hw2 : w.2 + (Z q - Z (q.1 - w.1, q.2 - w.2)) = 0 :=
                  sq_eq_zero_iff.mp (by linarith [sq_nonneg w.1, sq_nonneg (w.2 + (Z q - Z (q.1 - w.1, q.2 - w.2)))])
                have habs : |w.2| = |Z q - Z (q.1 - w.1, q.2 - w.2)| :=
                  calc |w.2| = |-(Z q - Z (q.1 - w.1, q.2 - w.2))| := congrArg abs (by linarith)
                    _ = |Z q - Z (q.1 - w.1, q.2 - w.2)| := abs_neg _
                rw [← habs] at hqtr
                rw [hw1, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs] at hqtr hr_pos
                linarith
              exact mul_ne_zero (mul_ne_zero two_ne_zero pi_pos.ne') (Real.sqrt_pos.mpr hpos).ne'
            have h2 : ContinuousOn (fun w : ℝ × ℝ => (2 * π * √(w.1 ^ 2 + w.2 ^ 2))⁻¹)
                ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) := by
              refine ContinuousOn.inv₀ (continuousOn_const.mul
                (Real.continuous_sqrt.comp_continuousOn ((continuousOn_fst.pow 2).add (continuousOn_snd.pow 2))))
                fun w hw => mul_ne_zero (mul_ne_zero two_ne_zero pi_pos.ne')
                  (sqrt_sq_add_sq_pos (fun ⟨h1, h2⟩ => hw.2 (Prod.ext h1 h2))).ne'
            refine (h1.sub h2).congr fun w _ => ?_
            unfold deltaKer
            simp only [Pi.sub_apply, Real.sqrt_eq_rpow, one_div, mul_inv,
              Real.rpow_neg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
            ring
          have hsum_c : ContinuousOn (fun w : ℝ × ℝ =>
              ∑ p ∈ Finset.Icc 1 n, kpKer p w.1 w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p)
              ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) := by
            have hfin : ∀ t : Finset ℕ, ContinuousOn (fun w : ℝ × ℝ =>
                ∑ p ∈ t, kpKer p w.1 w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p)
                ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) := by
              classical
              intro t; induction t using Finset.induction_on with
              | empty => simpa using continuousOn_const
              | insert c u hcu ih =>
                have heq : (fun w : ℝ × ℝ => ∑ p ∈ insert c u, kpKer p w.1 w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p) =
                    fun w => kpKer c w.1 w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ c +
                      ∑ p ∈ u, kpKer p w.1 w.2 * (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ p :=
                  funext fun w => Finset.sum_insert hcu
                rw [heq]
                exact (((continuousOn_kpKer c).mono hmaps_ne).mul (hZ_diff.pow c)).add ih
            exact hfin (Finset.Icc 1 n)
          exact hdk_c.sub hsum_c
        have hrem_c' : ContinuousOn (fun w : ℝ × ℝ =>
            remKer n w.1 w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)))
            ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)}) := by
          refine hrem_c.congr fun w hw => ?_
          have hne : ¬(w.1 = 0 ∧ w.2 = 0) := fun ⟨h1, h2⟩ => hw.2 (Prod.ext h1 h2)
          have hqtr : |Z q - Z (q.1 - w.1, q.2 - w.2)| ≤ √(w.1 ^ 2 + w.2 ^ 2) / 4 := by
            have h0 := hZ_qtr q (hsub_E q hq) (q.1 - w.1, q.2 - w.2) (hsub_E _ (hmaps_q hw))
            rw [show q.1 - (q.1 - w.1, q.2 - w.2).1 = w.1 by dsimp only; ring,
              show q.2 - (q.1 - w.1, q.2 - w.2).2 = w.2 by dsimp only; ring] at h0
            exact h0
          linarith [deltaKer_eq_sum_add_rem n hne hqtr]
        exact (hψ_cd.continuous.comp (continuous_const.sub continuous_snd)).continuousOn.mul
          (hrem_c'.mul (hh_s.1.continuousOn.comp hsub_c hmaps_q))
      have hind : AEStronglyMeasurable (Set.indicator ({w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)})
          (fun w : ℝ × ℝ => ψ (q.2 - w.2) * (remKer n w.1 w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
            h (q.1 - w.1, q.2 - w.2)))) μBox :=
        (aestronglyMeasurable_indicator_iff hset0).mpr (hrem_cont.aestronglyMeasurable hset0)
      refine h1.mul (hind.congr ?_)
      filter_upwards [hae_ne0] with w hw
      by_cases hmem : q.2 - w.2 ∈ Icc a₁ a₂
      · rw [Set.indicator_of_mem (show w ∈ {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)} from ⟨hmem, hw⟩)]
        simp only [hmem, ↓reduceIte]
      · rw [Set.indicator_of_notMem (show w ∉ {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} \ {(0 : ℝ × ℝ)} from fun h => hmem h.1)]
        simp only [hmem, ↓reduceIte]
    have hG_meas : ∀ k ≤ m, ∀ q ∈ Sa,
        AEStronglyMeasurable (fun w => iteratedFDerivWithin ℝ k (G w) Sa q) μBox := fun k hk =>
      aesm_iteratedFDerivWithin_strip hab k G
        (hG_cd_ae.mono fun _ hw => hw.of_le (by exact_mod_cast hk)) hG_meas0
    have hG_le : ∀ k ≤ m, ∀ᵐ w ∂μBox, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := fun k hk => by
      filter_upwards [hae_box, hae_ne0] with w hw hne q hq using (hG_cd_bd w hw hne).2 k hk q hq
    obtain ⟨hI_cd, hI_bd⟩ := contDiffOn_integral_of_dominated hab m G B hG_cd_ae hG_meas hG_le hB_int
    refine ⟨hI_cd.congr hG_eq_op, fun k hk q hq => ?_⟩
    rw [iteratedFDerivWithin_congr hG_eq_op hq k]
    have h1 := (hI_bd k hk q hq).2
    have hB_eval : ∫ w, B w ∂μBox = Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh * Ibox := by
      dsimp only [B, Ibox]; exact MeasureTheory.integral_const_mul _ _
    rw [hB_eval] at h1
    calc ‖iteratedFDerivWithin ℝ k (fun q => ∫ w, G w q ∂μBox) Sa q‖
        ≤ Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh * Ibox := h1
      _ ≤ Cfac * (Ibox + 1) * M ^ (n + 1) * (1 + M) ^ m * Mh := by
          have hnn : 0 ≤ Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh := by positivity
          nlinarith
  exact (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mpr
    ⟨hcomp_bound (fam μ).lo (fam μ).hi (psiPlusT (fam μ)) (Or.inl ⟨rfl, rfl, rfl⟩),
     hcomp_bound (-(fam μ).hi) (-(fam μ).lo) (psiMinusT (fam μ)) (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Uniform `C^m` bound for `remOpBump` across a `SquareFam a c C μ₀ fam`. -/
theorem CmLe_remOpBump_unif (ϱ : GevreyBump) {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (n m : ℕ) :
    ∃ Cbr : ℝ, 0 < Cbr ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ (Z h : ℝ × ℝ → ℝ) (M0 M1 M Mh : ℝ),
        SmallZ (fam μ) 1 M0 M1 Z → M0 ≤ dT a / 20 → 0 ≤ M → 0 ≤ Mh →
        CmLe (fam μ) (m + 1) Z M → CmLe (fam μ) m h Mh →
        CmLe (fam μ) m (remOpBump ϱ (dT a) (fam μ) n Z h)
          (Cbr * M ^ (n + 1) * (1 + M) ^ m * Mh) := by
  set d : ℝ := dT a
  obtain ⟨hd, _, hd_fam⟩ := dT_props hF
  obtain ⟨hbr_cd, hbr_supp, _, _, hbr_bd⟩ := kbRem_props ϱ hd n
  obtain ⟨Ckb0, hCkb0_nn, hCkb0⟩ := hbr_bd m
  let Ckb : ℝ := Ckb0 + 1
  have hCkb_pos : 0 < Ckb := by linarith
  obtain ⟨Mp0, hMp0_nn, hMp0⟩ := squareFam_psiT_bounds hF m
  let Mp : ℝ := Mp0 + 1
  have hMp_pos : 0 < Mp := by linarith
  obtain ⟨Ccomp, hCcomp1, hCcomp⟩ := contDiffOn_comp_1d_bound_unif m
  set μBox : Measure (ℝ × ℝ) := volume.restrict (Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d))
  have hbox_fin : μBox univ < ⊤ := by
    dsimp only [μBox]
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  set Vbox : ℝ := (μBox univ).toReal
  have hVbox_nn : 0 ≤ Vbox := ENNReal.toReal_nonneg
  let Cfac : ℝ := Mp * (2 : ℝ) ^ m * (2 : ℝ) ^ m * (2 : ℝ) ^ m *
    ((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ m * Ccomp * Ckb
  have hCfac_pos : 0 < Cfac := by positivity
  refine ⟨Cfac * (Vbox + 1), by positivity, fun μ hμ Z h M0 M1 M Mh hSmall hM0_d hM hMh hZ hh => ?_⟩
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hd_lo : 2 * d < 2 * (fam μ).lo := (hd_fam μ hμ).2
  have hd_w : 2 * d < (fam μ).hi - (fam μ).lo := two_mul_dT_lt_width hF hμ
  have hcomp_bound : ∀ (a₁ a₂ : ℝ) (ψ : ℝ → ℝ),
      ((a₁ = (fam μ).lo ∧ a₂ = (fam μ).hi ∧ ψ = psiPlusT (fam μ)) ∨
       (a₁ = -(fam μ).hi ∧ a₂ = -(fam μ).lo ∧ ψ = psiMinusT (fam μ))) →
      ContDiffOn ℝ m (remOpBump ϱ d (fam μ) n Z h) (univ ×ˢ Icc a₁ a₂) ∧
      ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a₁ a₂,
        ‖iteratedFDerivWithin ℝ k (remOpBump ϱ d (fam μ) n Z h) (univ ×ˢ Icc a₁ a₂) q‖ ≤
          Cfac * (Vbox + 1) * M ^ (n + 1) * (1 + M) ^ m * Mh := by
    intro a₁ a₂ ψ hcomp
    have hab : a₁ < a₂ := by
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> linarith [hP.lo_lt_hi]
    have h2d_lt : 2 * d < a₂ - a₁ := by
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> linarith
    have hψ_cd : ContDiff ℝ ∞ ψ := by
      rcases hcomp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact contDiff_psiPlusT hP
      · exact contDiff_psiMinusT hP
    have hψ_zero : ∀ t, t ∉ Ioo a₁ a₂ → ψ t = 0 := fun t ht => by
      have hS := stripOfTorus_isStrip hP
      rcases hcomp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [psiPlusT_eq_mul_psiPlus hP, psiPlus_eq_zero_of_not_mem hS ht, mul_zero]
      · rw [psiMinusT_eq_mul_psiMinus hP, psiMinus_eq_zero_of_not_mem hS ht, mul_zero]
    have hψ_bd : ∀ k ≤ m, ∀ t : ℝ, |iteratedDeriv k ψ t| ≤ Mp := fun k hk t => by
      rcases hcomp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ((hMp0 μ hμ k hk t).1).trans (by linarith)
      · exact ((hMp0 μ hμ k hk t).2).trans (by linarith)
    set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
    have hsub_E : ∀ q ∈ Sa, q.2 ∈ (fam μ).E := fun q hq => by
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact ⟨by rw [abs_of_nonneg (by linarith [hq.2.1, hP.lo_pos])]; exact hq.2.1,
          by rw [abs_of_nonneg (by linarith [hq.2.1, hP.lo_pos])]; exact hq.2.2⟩
      · exact ⟨by rw [abs_of_nonpos (by linarith [hq.2.2, hP.lo_pos])]; linarith [hq.2.2],
          by rw [abs_of_nonpos (by linarith [hq.2.2, hP.lo_pos])]; linarith [hq.2.1]⟩
    have hZ_s : ContDiffOn ℝ (m + 1) Z Sa ∧ ∀ k ≤ m + 1, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k Z Sa q‖ ≤ M := by
      have h2 := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp hZ
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact h2.1
      · exact h2.2
    have hh_s : ContDiffOn ℝ m h Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k h Sa q‖ ≤ Mh := by
      have h2 := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp hh
      rcases hcomp with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact h2.1
      · exact h2.2
    let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun w q =>
      if q.2 - w.2 ∈ Icc a₁ a₂ then
        ψ (q.2 - w.2) * (kbRem ϱ d n w.1 w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
          (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ (n + 1) * h (q.1 - w.1, q.2 - w.2))
      else 0
    let B : ℝ × ℝ → ℝ := fun _ => Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh
    have hG_eq_op : ∀ q ∈ Sa, remOpBump ϱ d (fam μ) n Z h q = ∫ w : ℝ × ℝ, G w q ∂μBox := fun q hq => by
      have hqE := hsub_E q hq
      obtain ⟨Mp', hMp'_nn, hpc', hMp'⟩ := torus_p_bdd hP
      have hmeasE := measurableSet_E hP.lo_pos
      have hh_meas : AEStronglyMeasurable h (volume.prod (volume.restrict (fam μ).E)) :=
        (hh.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
          (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
      have hh_bdd : ∀ r : ℝ × ℝ, r.2 ∈ (fam μ).E → |h r| ≤ Mh := fun r hr => by
        have := hh.2 0 (Nat.zero_le m) r ⟨trivial, hr⟩
        rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      have hint' : Integrable (fun r : ℝ × ℝ =>
          (kbRem ϱ d n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * (Z q - Z r) ^ (n + 1) * h r) * (fam μ).p r.2)
          (volume.prod (volume.restrict (fam μ).E)) := by
        have hZ_meas : AEStronglyMeasurable (fun r : ℝ × ℝ => Z r) (volume.prod (volume.restrict (fam μ).E)) :=
          (hZ.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
            (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
        have harg : AEStronglyMeasurable (fun r : ℝ × ℝ => ((q.1 - r.1, q.2 - r.2), Z q - Z r))
            (volume.prod (volume.restrict (fam μ).E)) :=
          (((continuous_const.sub continuous_fst).aestronglyMeasurable).prodMk
            (continuous_const.sub continuous_snd).aestronglyMeasurable).prodMk
            (aestronglyMeasurable_const.sub hZ_meas)
        have hmeas_br : AEStronglyMeasurable (fun r : ℝ × ℝ =>
            (kbRem ϱ d n (q.1 - r.1) (q.2 - r.2) (Z q - Z r) * (Z q - Z r) ^ (n + 1) * h r) * (fam μ).p r.2)
            (volume.prod (volume.restrict (fam μ).E)) :=
          (((hbr_cd.continuous.comp_aestronglyMeasurable harg).mul
            ((aestronglyMeasurable_const.sub hZ_meas).pow (n + 1))).mul hh_meas).mul
            ((hpc'.aestronglyMeasurable hmeasE).comp_snd)
        let Cdom : ℝ := Ckb * (d / 10) ^ (n + 1) * (Mh * Mp')
        have hE_fin : (volume.restrict (fam μ).E) (fam μ).E < ⊤ := by
          rw [Measure.restrict_apply hmeasE, Set.inter_self]
          have hEc : IsCompact (fam μ).E := by
            rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
          exact hEc.measure_lt_top
        have hdom_int : Integrable (Set.indicator (Icc (q.1 - d) (q.1 + d) ×ˢ (fam μ).E) (fun _ : ℝ × ℝ => Cdom))
            (volume.prod (volume.restrict (fam μ).E)) := by
          rw [integrable_indicator_iff (measurableSet_Icc.prod hmeasE)]
          have hfin : (volume.prod (volume.restrict (fam μ).E)) (Icc (q.1 - d) (q.1 + d) ×ˢ (fam μ).E) < ⊤ := by
            rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_Icc_lt_top hE_fin
          exact integrableOn_const hfin.ne
        refine hdom_int.mono' hmeas_br ?_
        have hE_ae : ∀ᵐ r : ℝ × ℝ ∂(volume.prod (volume.restrict (fam μ).E)), r.2 ∈ (fam μ).E := by
          have h1' : ∀ᵐ y : ℝ ∂(volume.restrict (fam μ).E), y ∈ (fam μ).E := ae_restrict_mem hmeasE
          have h2' : (volume.restrict (fam μ).E) (fam μ).Eᶜ = 0 := by rwa [ae_iff] at h1'
          rw [ae_iff]; have hsub : {r : ℝ × ℝ | ¬r.2 ∈ (fam μ).E} = univ ×ˢ (fam μ).Eᶜ := by ext r; simp
          rw [hsub, Measure.prod_prod, h2', mul_zero]
        filter_upwards [hE_ae] with r hr
        by_cases hx : |q.1 - r.1| ≤ d
        · have hmem : r ∈ Icc (q.1 - d) (q.1 + d) ×ˢ (fam μ).E :=
            ⟨⟨by linarith [(abs_le.mp hx).2], by linarith [(abs_le.mp hx).1]⟩, hr⟩
          rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
          have hΔ : |Z q - Z r| ≤ d / 10 := by
            have := abs_sub (Z q) (Z r)
            linarith [hSmall.bound0 q ⟨trivial, hqE⟩, hSmall.bound0 r ⟨trivial, hr⟩]
          have h0 : |kbRem ϱ d n (q.1 - r.1) (q.2 - r.2) (Z q - Z r)| ≤ Ckb := by
            have := hCkb0 0 (Nat.zero_le m) ((q.1 - r.1, q.2 - r.2), Z q - Z r)
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this; linarith
          have h1 := mul_le_mul h0 (pow_le_pow_left₀ (abs_nonneg _) hΔ (n + 1)) (by positivity) hCkb_pos.le
          have h2 := mul_le_mul h1 (hh_bdd r hr) (abs_nonneg _) (by positivity)
          exact (mul_le_mul h2 (hMp' r.2 hr) (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [Cdom]; ring)
        · push Not at hx
          rw [hbr_supp (q.1 - r.1) (q.2 - r.2) (Z q - Z r) (Or.inl hx.le), zero_mul, zero_mul, zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => by dsimp only [Cdom]; positivity) _
      have hcv := strip_same_comp_change_var hd hP hd_lo hcomp
        (F := fun a r => kbRem ϱ d n (a.1 - r.1) (a.2 - r.2) (Z a - Z r) * (Z a - Z r) ^ (n + 1) * h r)
        (fun a r hnot => by rw [hbr_supp _ _ _ hnot, zero_mul, zero_mul]) hq.2 hint'
      have hL : remOpBump ϱ d (fam μ) n Z h q =
          ∫ x' : ℝ, ∫ y' in (fam μ).E,
            (kbRem ϱ d n (q.1 - x') (q.2 - y') (Z q - Z (x', y')) * (Z q - Z (x', y')) ^ (n + 1) * h (x', y')) *
              (fam μ).p y' := by
        unfold remOpBump
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
        refine setIntegral_congr_fun hmeasE fun y' _ => by ring
      rw [hL, hcv]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
      by_cases hw : q.2 - w.2 ∈ Icc a₁ a₂
      · simp only [G, hw, ↓reduceIte, sub_sub_cancel]
      · simp only [G, hw, ↓reduceIte]
    have hae_box : ∀ᵐ w : ℝ × ℝ ∂μBox, w ∈ Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d) :=
      ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    have hG_cd_bd : ∀ w ∈ Icc (-d) d ×ˢ Icc (-(2 * d)) (2 * d),
        ContDiffOn ℝ m (G w) Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := by
      intro w hw
      have hv_lt : |w.2| < a₂ - a₁ := lt_of_le_of_lt (abs_le.mpr hw.2) h2d_lt
      set a' : ℝ := max a₁ (a₁ + w.2)
      set b' : ℝ := min a₂ (a₂ + w.2)
      have hab' : a' < b' := by
        have hv1 := (abs_lt.mp hv_lt).1; have hv2 := (abs_lt.mp hv_lt).2
        simp only [a', b', max_lt_iff, lt_min_iff]; exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      set S' : Set (ℝ × ℝ) := univ ×ˢ Icc a' b'
      have hU' : UniqueDiffOn ℝ S' := uniqueDiffOn_strip hab'
      have hS'_sub : S' ⊆ Sa := prod_mono Subset.rfl fun y hy =>
        ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩
      have hmaps : ∀ q ∈ S', q - w ∈ Sa := fun q hq => by
        simp only [Sa, S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff,
          Prod.snd_sub] at hq ⊢
        exact ⟨by linarith [hq.1.2], by linarith [hq.2.2]⟩
      let Δ : ℝ × ℝ → ℝ := fun q => Z q - Z (q.1 - w.1, q.2 - w.2)
      obtain ⟨hΔ_cd, hΔ_bd⟩ := norm_iteratedFDerivWithin_sub_shift_le hab hv_lt hZ_s.1 hZ_s.2
      have hΔ_2M : ∀ k ≤ m, ∀ q ∈ S', ‖iteratedFDerivWithin ℝ k Δ S' q‖ ≤ 2 * M := fun k hk q hq =>
        (hΔ_bd k hk q hq).2
      have hΔ_maps : ∀ q ∈ S', Δ q ∈ Icc (-(d / 10)) (d / 10) := fun q hq => by
        rw [mem_Icc, ← abs_le]
        have := abs_sub (Z q) (Z (q.1 - w.1, q.2 - w.2))
        linarith [hSmall.bound0 q ⟨trivial, hsub_E q (hS'_sub hq)⟩,
          hSmall.bound0 (q.1 - w.1, q.2 - w.2) ⟨trivial, hsub_E _ (hmaps q hq)⟩]
      let Fbr : (ℝ × ℝ) × ℝ → ℝ := fun p => kbRem ϱ d n p.1.1 p.1.2 p.2
      have hg_cd : ContDiff ℝ ∞ (fun t : ℝ => Fbr (w, t)) :=
        hbr_cd.comp (contDiff_const.prodMk contDiff_id)
      have hg_bd : ∀ j ≤ m, ∀ t : ℝ, |iteratedDeriv j (fun s => Fbr (w, s)) t| ≤ Ckb := fun j hj t => by
        rw [iteratedDeriv_snd_eq_iteratedFDeriv (F := Fbr) hbr_cd w t j]
        have h1 := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ j Fbr (w, t))
          (fun _ : Fin j => ((0 : ℝ × ℝ), (1 : ℝ)))
        have hunit : ∏ _i : Fin j, ‖((0 : ℝ × ℝ), (1 : ℝ))‖ = 1 := by
          simp [Prod.norm_def]
        rw [hunit, mul_one, Real.norm_eq_abs] at h1
        exact h1.trans ((hCkb0 j hj (w, t)).trans (by linarith))
      obtain ⟨hkΔ_cd, hkΔ_bd⟩ := hCcomp hab' (by positivity : 0 < d / 10) (by linarith : d / 10 < d / 5)
        hCkb_pos.le (by positivity : 0 ≤ 2 * M) (hg_cd.of_le (by simp)).contDiffOn
        (fun j hj t _ => hg_bd j hj t) hΔ_cd hΔ_maps hΔ_2M
      obtain ⟨hpow_cd, hpow_bd⟩ := contDiffOn_pow_bound_strip hab' (n + 1) (by positivity : 0 ≤ 2 * M) hΔ_cd hΔ_2M
      obtain ⟨hh_sh_cd, hh_sh_iter⟩ := contDiffOn_sub_const_strip hab hab' hmaps hh_s.1
      have hh_sh_bd : ∀ k ≤ m, ∀ q ∈ S',
          ‖iteratedFDerivWithin ℝ k (fun q' => h (q'.1 - w.1, q'.2 - w.2)) S' q‖ ≤ Mh := fun k hk q hq => by
        rw [hh_sh_iter k hk q hq]; exact hh_s.2 k hk _ (hmaps q hq)
      obtain ⟨hψ_sh_cd, hψ_sh_bd⟩ := contDiffOn_psi_snd_sub_bound hab' hψ_cd m hψ_bd (v := w.2)
      let A : ℝ × ℝ → ℝ := fun q => kbRem ϱ d n w.1 w.2 (Δ q) * Δ q ^ (n + 1) * h (q.1 - w.1, q.2 - w.2)
      have hA_cd : ContDiffOn ℝ m A S' := (hkΔ_cd.mul hpow_cd).mul hh_sh_cd
      obtain ⟨hZ_cd, hZ_iter⟩ := contDiffOn_zeroExt_smul hab hv_lt m A ψ hA_cd hψ_cd hψ_zero
      refine ⟨by simpa only [G, A, Δ, smul_eq_mul] using hZ_cd, fun k hk q hq => ?_⟩
      have hG_eq : G w = fun q' : ℝ × ℝ => if q'.2 - w.2 ∈ Icc a₁ a₂ then ψ (q'.2 - w.2) • A q' else 0 :=
        funext fun q' => by simp only [G, A, Δ, smul_eq_mul]
      rw [hG_eq, hZ_iter k hk q hq]
      by_cases hmem : q.2 - w.2 ∈ Ioo a₁ a₂
      · simp only [hmem, ↓reduceIte]
        have hq' : q ∈ S' := by
          simp only [S', a', b', mem_prod, mem_univ, true_and, mem_Icc, max_le_iff, le_min_iff]
          exact ⟨⟨hq.2.1, by linarith [hmem.1]⟩, ⟨hq.2.2, by linarith [hmem.2]⟩⟩
        have h1M : (1 + 2 * M) ^ m ≤ (2 : ℝ) ^ m * (1 + M) ^ m := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) m
        have hkp_le : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j (fun q' => kbRem ϱ d n w.1 w.2 (Δ q') * Δ q' ^ (n + 1)) S' q‖ ≤
            (2 : ℝ) ^ m * (Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m) *
              (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) := fun j hj => by
          have hle := norm_iteratedFDerivWithin_mul_le hkΔ_cd hpow_cd hU' hq' (by exact_mod_cast hj)
          calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  (Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m) *
                  (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) :=
                hle.trans (Finset.sum_le_sum fun i hi => by
                  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  have h1 : ‖iteratedFDerivWithin ℝ i (fun p => kbRem ϱ d n w.1 w.2 (Δ p)) S' q‖ ≤
                      Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m := by
                    calc _ ≤ Ccomp * Ckb * (1 + 2 * M) ^ m := hkΔ_bd i (hij.trans hj) q hq'
                      _ ≤ Ccomp * Ckb * ((2 : ℝ) ^ m * (1 + M) ^ m) := mul_le_mul_of_nonneg_left h1M (by positivity)
                      _ = _ := by ring
                  have h2 := hpow_bd (j - i) (by omega) q hq'
                  rw [mul_pow] at h2
                  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
                    (h2.trans_eq (by ring)) (norm_nonneg _) (by positivity))
            _ = (2 : ℝ) ^ j * (Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m) *
                  (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j by
                  exact_mod_cast Nat.sum_range_choose j]
            _ ≤ _ := by
                have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
                gcongr
        have hA_le : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j A S' q‖ ≤
            (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m) *
              (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1))) * Mh := fun j hj => by
          have hle := norm_iteratedFDerivWithin_mul_le (hkΔ_cd.mul hpow_cd) hh_sh_cd hU' hq' (by exact_mod_cast hj)
          calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
                  ((2 : ℝ) ^ m * (Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m) *
                    (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1))) * Mh :=
                hle.trans (Finset.sum_le_sum fun i hi => by
                  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hkp_le i (hij.trans hj)) (Nat.cast_nonneg _))
                    (hh_sh_bd (j - i) (by omega) q hq') (norm_nonneg _) (by positivity))
            _ = (2 : ℝ) ^ j * ((2 : ℝ) ^ m * (Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m) *
                  (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1))) * Mh := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j by
                  exact_mod_cast Nat.sum_range_choose j]
            _ ≤ _ := by
                have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
                gcongr
        have hle := norm_iteratedFDerivWithin_smul_le hψ_sh_cd hA_cd hU' hq' (by exact_mod_cast hk)
        calc ‖iteratedFDerivWithin ℝ k (fun q' => ψ (q'.2 - w.2) • A q') S' q‖
            ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Mp *
                ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m) *
                  (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1))) * Mh) :=
              hle.trans (Finset.sum_le_sum fun i hi => by
                have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ_sh_bd i (hik.trans hk) q hq') (Nat.cast_nonneg _))
                  (hA_le (k - i) (by omega)) (norm_nonneg _) (by positivity))
          _ = (2 : ℝ) ^ k * Mp * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m) *
                (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1))) * Mh) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k by
                exact_mod_cast Nat.sum_range_choose k]
          _ ≤ (2 : ℝ) ^ m * Mp * ((2 : ℝ) ^ m * ((2 : ℝ) ^ m * (Ccomp * Ckb * (2 : ℝ) ^ m * (1 + M) ^ m) *
                (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1))) * Mh) := by
              have h2k : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hk
              gcongr
          _ = B w := by dsimp only [B, Cfac]; ring
      · simp only [hmem, ↓reduceIte, norm_zero]; dsimp only [B]; positivity
    have hB_int : Integrable B μBox := by
      have : IsFiniteMeasure μBox := ⟨hbox_fin⟩
      exact integrable_const _
    have hG_cd_ae : ∀ᵐ w ∂μBox, ContDiffOn ℝ m (G w) Sa := by
      filter_upwards [hae_box] with w hw using (hG_cd_bd w hw).1
    have hG_meas0 : ∀ q ∈ Sa, AEStronglyMeasurable (fun w => G w q) μBox := fun q _ => by
      have hset : MeasurableSet {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} :=
        (continuous_const.sub continuous_snd).measurable measurableSet_Icc
      have hmaps_q : MapsTo (fun w : ℝ × ℝ => (q.1 - w.1, q.2 - w.2))
          {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} Sa := fun w hw => ⟨trivial, hw⟩
      have hsub_c : ContinuousOn (fun w : ℝ × ℝ => (q.1 - w.1, q.2 - w.2))
          {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} :=
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)).continuousOn
      have hΔ_c : ContinuousOn (fun w : ℝ × ℝ => Z q - Z (q.1 - w.1, q.2 - w.2))
          {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} :=
        continuousOn_const.sub (hZ_s.1.continuousOn.comp hsub_c hmaps_q)
      have hS_cont : ContinuousOn (fun w : ℝ × ℝ =>
          ψ (q.2 - w.2) * (kbRem ϱ d n w.1 w.2 (Z q - Z (q.1 - w.1, q.2 - w.2)) *
            (Z q - Z (q.1 - w.1, q.2 - w.2)) ^ (n + 1) * h (q.1 - w.1, q.2 - w.2)))
          {w : ℝ × ℝ | q.2 - w.2 ∈ Icc a₁ a₂} :=
        (hψ_cd.continuous.comp (continuous_const.sub continuous_snd)).continuousOn.mul
          (((hbr_cd.continuous.comp_continuousOn (continuousOn_id.prodMk hΔ_c)).mul (hΔ_c.pow (n + 1))).mul
            (hh_s.1.continuousOn.comp hsub_c hmaps_q))
      refine ((aestronglyMeasurable_indicator_iff hset).mpr (hS_cont.aestronglyMeasurable hset)).congr
        (Eventually.of_forall fun w => ?_)
      by_cases hw : q.2 - w.2 ∈ Icc a₁ a₂
      · simp only [G, Set.indicator, Set.mem_ofPred_eq, hw, ↓reduceIte]
      · simp only [G, Set.indicator, Set.mem_ofPred_eq, hw, ↓reduceIte]
    have hG_meas : ∀ k ≤ m, ∀ q ∈ Sa,
        AEStronglyMeasurable (fun w => iteratedFDerivWithin ℝ k (G w) Sa q) μBox := fun k hk =>
      aesm_iteratedFDerivWithin_strip hab k G
        (hG_cd_ae.mono fun _ hw => hw.of_le (by exact_mod_cast hk)) hG_meas0
    have hG_le : ∀ k ≤ m, ∀ᵐ w ∂μBox, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := fun k hk => by
      filter_upwards [hae_box] with w hw q hq using (hG_cd_bd w hw).2 k hk q hq
    obtain ⟨hI_cd, hI_bd⟩ := contDiffOn_integral_of_dominated hab m G B hG_cd_ae hG_meas hG_le hB_int
    refine ⟨hI_cd.congr hG_eq_op, fun k hk q hq => ?_⟩
    rw [iteratedFDerivWithin_congr hG_eq_op hq k]
    have h1 := (hI_bd k hk q hq).2
    have hB_eval : ∫ w, B w ∂μBox = Vbox * (Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh) := by
      dsimp only [B, Vbox]; rw [integral_const, smul_eq_mul]; rfl
    rw [hB_eval] at h1
    calc ‖iteratedFDerivWithin ℝ k (fun q => ∫ w, G w q ∂μBox) Sa q‖
        ≤ Vbox * (Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh) := h1
      _ ≤ Cfac * (Vbox + 1) * M ^ (n + 1) * (1 + M) ^ m * Mh := by
          have hnn : 0 ≤ Cfac * M ^ (n + 1) * (1 + M) ^ m * Mh := by positivity
          nlinarith
  exact (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mpr
    ⟨hcomp_bound (fam μ).lo (fam μ).hi (psiPlusT (fam μ)) (Or.inl ⟨rfl, rfl, rfl⟩),
     hcomp_bound (-(fam μ).hi) (-(fam μ).lo) (psiMinusT (fam μ)) (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Helper: uniform 2D composition `C^m` bound on a strip `univ ×ˢ Icc a b` for `q ↦ H (q.1 - x', q.2 - y' + s q)`. -/
lemma contDiffOn_comp_2d_bound_unif :
    ∀ m : ℕ, ∃ C2 : ℝ, 1 ≤ C2 ∧
      ∀ {a b R MH Ms x' y' : ℝ} {H : ℝ × ℝ → ℝ} {s : ℝ × ℝ → ℝ},
        a < b → 0 ≤ R → 0 ≤ MH → 0 ≤ Ms →
        ContDiff ℝ ∞ H →
        (∀ j ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ R → ‖iteratedFDeriv ℝ j H z‖ ≤ MH) →
        ContDiffOn ℝ m s (univ ×ˢ Icc a b) →
        (∀ q ∈ univ ×ˢ Icc a b, |q.2 - y' + s q| ≤ R) →
        (∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b, ‖iteratedFDerivWithin ℝ k s (univ ×ˢ Icc a b) q‖ ≤ Ms) →
        ContDiffOn ℝ m (fun q : ℝ × ℝ => H (q.1 - x', q.2 - y' + s q)) (univ ×ˢ Icc a b) ∧
        ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ k (fun p : ℝ × ℝ => H (p.1 - x', p.2 - y' + s p)) (univ ×ˢ Icc a b) q‖ ≤
            C2 * MH * (1 + Ms) ^ m := by
  intro m
  induction m with
  | zero =>
    refine ⟨1, le_rfl, fun {a b R MH Ms x' y' H s} _ _ _ _ hH hH_bd hs hs_maps _ => ?_⟩
    set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
    have hg : ContDiffOn ℝ (0 : ℕ) (fun q : ℝ × ℝ => (q.1 - x', q.2 - y' + s q)) S :=
      (contDiffOn_fst.sub contDiffOn_const).prodMk ((contDiffOn_snd.sub contDiffOn_const).add hs)
    refine ⟨(hH.of_le (by simp)).comp_contDiffOn hg, fun k hk q hq => ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
    rw [norm_iteratedFDerivWithin_zero, pow_zero, one_mul, mul_one]
    have := hH_bd 0 le_rfl (q.1 - x', q.2 - y' + s q) (hs_maps q hq)
    rwa [norm_iteratedFDeriv_zero] at this
  | succ m ih =>
    obtain ⟨Cm, hCm1, hCm⟩ := ih
    refine ⟨2 * 2 ^ m * Cm, by
      have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); nlinarith,
      fun {a b R MH Ms x' y' H s} hab hR hMH hMs hH hH_bd hs hs_maps hs_bd => ?_⟩
    set S : Set (ℝ × ℝ) := univ ×ˢ Icc a b
    have hU : UniqueDiffOn ℝ S := uniqueDiffOn_strip hab
    let g : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - x', q.2 - y' + s q)
    have hg_cd : ContDiffOn ℝ (m + 1 : ℕ) g S :=
      (contDiffOn_fst.sub contDiffOn_const).prodMk ((contDiffOn_snd.sub contDiffOn_const).add hs)
    have hcd : ContDiffOn ℝ (m + 1 : ℕ) (fun q => H (g q)) S :=
      (hH.of_le (by simp)).comp_contDiffOn hg_cd
    -- Partial derivatives `H₁ z = fderiv ℝ H z (1, 0)` and `H₂ z = fderiv ℝ H z (0, 1)`.
    let e1 : ℝ × ℝ := (1, 0)
    let e2 : ℝ × ℝ := (0, 1)
    let H1 : ℝ × ℝ → ℝ := fun z => fderiv ℝ H z e1
    let H2 : ℝ × ℝ → ℝ := fun z => fderiv ℝ H z e2
    have hH1_cd : ContDiff ℝ ∞ H1 :=
      (ContinuousLinearMap.apply ℝ ℝ e1).contDiff.comp (hH.fderiv_right (by simp))
    have hH2_cd : ContDiff ℝ ∞ H2 :=
      (ContinuousLinearMap.apply ℝ ℝ e2).contDiff.comp (hH.fderiv_right (by simp))
    have hH_dir_bd : ∀ (e : ℝ × ℝ), ‖e‖ ≤ 1 → ∀ j ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ R →
        ‖iteratedFDeriv ℝ j (fun w => fderiv ℝ H w e) z‖ ≤ MH := fun e he j hj z hz => by
      let ev : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ e
      have hev_norm : ‖ev‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
        calc ‖L e‖ ≤ ‖L‖ * ‖e‖ := L.le_opNorm e
          _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
          _ = 1 * ‖L‖ := by ring
      have hfd_cd : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
      have heq : (fun w => fderiv ℝ H w e) = ev ∘ fderiv ℝ H := rfl
      rw [heq, ev.iteratedFDeriv_comp_left (hfd_cd.contDiffAt.of_le (by simp)) le_rfl]
      calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ H) z)‖
          ≤ ‖ev‖ * ‖iteratedFDeriv ℝ j (fderiv ℝ H) z‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ j (fderiv ℝ H) z‖ :=
            mul_le_mul_of_nonneg_right hev_norm (norm_nonneg _)
        _ = ‖iteratedFDeriv ℝ (j + 1) H z‖ := by
            rw [one_mul, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
        _ ≤ MH := hH_bd (j + 1) (by omega) z hz
    have he1_n : ‖e1‖ ≤ 1 := by simp [e1, Prod.norm_def]
    have he2_n : ‖e2‖ ≤ 1 := by simp [e2, Prod.norm_def]
    obtain ⟨hH1g_cd, hH1g_bd⟩ := hCm hab hR hMH hMs hH1_cd (hH_dir_bd e1 he1_n)
      (hs.of_le (by norm_cast; omega)) hs_maps (fun k hk q hq => hs_bd k (by omega) q hq)
    obtain ⟨hH2g_cd, hH2g_bd⟩ := hCm hab hR hMH hMs hH2_cd (hH_dir_bd e2 he2_n)
      (hs.of_le (by norm_cast; omega)) hs_maps (fun k hk q hq => hs_bd k (by omega) q hq)
    let L1 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
    let L2 : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hfd_eq : ∀ q ∈ S, fderivWithin ℝ (fun p => H (g p)) S q =
        H1 (g q) • L1 + H2 (g q) • (L2 + fderivWithin ℝ s S q) := fun q hq => by
      have hH_at : HasFDerivAt H (fderiv ℝ H (g q)) (g q) := (hH.differentiable (by simp) (g q)).hasFDerivAt
      have hs_at : HasFDerivWithinAt s (fderivWithin ℝ s S q) S q :=
        ((hs.differentiableOn (by simp)) q hq).hasFDerivWithinAt
      have hg_at : HasFDerivWithinAt g (L1.prod (L2 + fderivWithin ℝ s S q)) S q :=
        ((L1.hasFDerivAt.sub_const x').hasFDerivWithinAt).prodMk
          (((L2.hasFDerivAt.sub_const y').hasFDerivWithinAt).add hs_at)
      have hcomp_eq : (fun p => H (g p)) = H ∘ g := rfl
      rw [hcomp_eq, (hH_at.comp_hasFDerivWithinAt q hg_at).fderivWithin (hU q hq)]
      refine ContinuousLinearMap.ext fun ⟨v1, v2⟩ => ?_
      change fderiv ℝ H (g q) (v1, v2 + (fderivWithin ℝ s S q) (v1, v2)) =
        H1 (g q) * v1 + H2 (g q) * (v2 + (fderivWithin ℝ s S q) (v1, v2))
      have hv_split : (v1, v2 + (fderivWithin ℝ s S q) (v1, v2)) =
          v1 • e1 + (v2 + (fderivWithin ℝ s S q) (v1, v2)) • e2 := by
        ext <;> simp [e1, e2]
      rw [hv_split, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp only [H1, H2]; ring
    refine ⟨hcd, fun k hk q hq => ?_⟩
    cases k with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      have h0 : ‖H (g q)‖ ≤ MH := by
        have := hH_bd 0 (Nat.zero_le _) (g q) (hs_maps q hq); rwa [norm_iteratedFDeriv_zero] at this
      have h1 : (1 : ℝ) ≤ (1 + Ms) ^ (m + 1) := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ 2 * 2 ^ m * Cm := by
        have : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num); nlinarith
      calc ‖H (g q)‖ ≤ MH := h0
        _ = 1 * MH * 1 := by ring
        _ ≤ (2 * 2 ^ m * Cm) * MH * (1 + Ms) ^ (m + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 hMH) h1 zero_le_one (by positivity)
    | succ j =>
      have hj : j ≤ m := by omega
      rw [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply,
        LinearIsometryEquiv.norm_map, iteratedFDerivWithin_congr hfd_eq hq j]
      have hfs_cd : ContDiffOn ℝ m (fderivWithin ℝ s S) S := hs.fderivWithin hU (by norm_cast)
      have hL2s_cd : ContDiffOn ℝ m (fun p => L2 + fderivWithin ℝ s S p) S := contDiffOn_const.add hfs_cd
      have hL1_bd : ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i (fun _ : ℝ × ℝ => L1) S q‖ ≤ 1 := fun i _ => by
        cases i with
        | zero =>
          rw [norm_iteratedFDerivWithin_zero]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
          simp [L1, Prod.norm_def]
        | succ i' =>
          rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (contDiffAt_const (c := L1)) hq,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i')]
          simp
      have hL2s_bd : ∀ i ≤ m, ‖iteratedFDerivWithin ℝ i (fun p => L2 + fderivWithin ℝ s S p) S q‖ ≤ 1 + Ms := fun i hi => by
        have hadd_eq : (fun p => L2 + fderivWithin ℝ s S p) = (fun _ => L2) + fderivWithin ℝ s S := rfl
        rw [hadd_eq, iteratedFDerivWithin_add_apply (contDiffOn_const q hq) ((hfs_cd q hq).of_le (by exact_mod_cast hi)) hU hq]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · cases i with
          | zero =>
            rw [norm_iteratedFDerivWithin_zero]
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
            simp [L2, Prod.norm_def]
          | succ i' =>
            rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (contDiffAt_const (c := L2)) hq,
              iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i')]
            simp
        · have h1 := hs_bd (i + 1) (by omega) q hq
          rwa [iteratedFDerivWithin_succ_eq_comp_right hU hq, Function.comp_apply, LinearIsometryEquiv.norm_map] at h1
      have h1_cd : ContDiffOn ℝ m (fun p => H1 (g p) • L1) S := hH1g_cd.smul contDiffOn_const
      have h2_cd : ContDiffOn ℝ m (fun p => H2 (g p) • (L2 + fderivWithin ℝ s S p)) S := hH2g_cd.smul hL2s_cd
      have hadd_fd : (fun p => H1 (g p) • L1 + H2 (g p) • (L2 + fderivWithin ℝ s S p)) =
          (fun p => H1 (g p) • L1) + (fun p => H2 (g p) • (L2 + fderivWithin ℝ s S p)) := rfl
      have hadd_eval := iteratedFDerivWithin_add_apply
        ((h1_cd q hq).of_le (by exact_mod_cast hj)) ((h2_cd q hq).of_le (by exact_mod_cast hj)) hU hq
      rw [hadd_fd, hadd_eval]
      refine (norm_add_le (iteratedFDerivWithin ℝ j (fun p => H1 (g p) • L1) S q)
        (iteratedFDerivWithin ℝ j (fun p => H2 (g p) • (L2 + fderivWithin ℝ s S p)) S q)).trans ?_
      have hb1 : ‖iteratedFDerivWithin ℝ j (fun p => H1 (g p) • L1) S q‖ ≤
          2 ^ m * Cm * MH * (1 + Ms) ^ (m + 1) := by
        have hle := norm_iteratedFDerivWithin_smul_le hH1g_cd (contDiffOn_const (c := L1)) hU hq (by exact_mod_cast hj)
        calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Cm * MH * (1 + Ms) ^ m) * 1 :=
              hle.trans (Finset.sum_le_sum fun i hi => by
                have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                exact mul_le_mul (mul_le_mul_of_nonneg_left (hH1g_bd i (hij.trans hj) q hq) (Nat.cast_nonneg _))
                  (hL1_bd (j - i) (by omega)) (norm_nonneg _) (by positivity))
          _ = (2 : ℝ) ^ j * (Cm * MH * (1 + Ms) ^ m) * 1 := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j by
                exact_mod_cast Nat.sum_range_choose j]
          _ ≤ (2 : ℝ) ^ m * (Cm * MH * (1 + Ms) ^ m) * (1 + Ms) := by
              have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
              exact mul_le_mul (mul_le_mul_of_nonneg_right h2j (by positivity)) (by linarith) zero_le_one (by positivity)
          _ = 2 ^ m * Cm * MH * (1 + Ms) ^ (m + 1) := by rw [pow_succ]; ring
      have hb2 : ‖iteratedFDerivWithin ℝ j (fun p => H2 (g p) • (L2 + fderivWithin ℝ s S p)) S q‖ ≤
          2 ^ m * Cm * MH * (1 + Ms) ^ (m + 1) := by
        have hle := norm_iteratedFDerivWithin_smul_le hH2g_cd hL2s_cd hU hq (by exact_mod_cast hj)
        calc _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Cm * MH * (1 + Ms) ^ m) * (1 + Ms) :=
              hle.trans (Finset.sum_le_sum fun i hi => by
                have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                exact mul_le_mul (mul_le_mul_of_nonneg_left (hH2g_bd i (hij.trans hj) q hq) (Nat.cast_nonneg _))
                  (hL2s_bd (j - i) (by omega)) (norm_nonneg _) (by positivity))
          _ = (2 : ℝ) ^ j * (Cm * MH * (1 + Ms) ^ m) * (1 + Ms) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j by
                exact_mod_cast Nat.sum_range_choose j]
          _ ≤ (2 : ℝ) ^ m * (Cm * MH * (1 + Ms) ^ m) * (1 + Ms) := by
              have h2j : (2 : ℝ) ^ j ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hj
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j (by positivity)) (by linarith)
          _ = 2 ^ m * Cm * MH * (1 + Ms) ^ (m + 1) := by rw [pow_succ]; ring
      linarith

/-- Uniform `C^m` bound for both components of `multiOpFar` across a `SquareFam a c C μ₀ fam`. -/
theorem CmLe_multiOpFar_unif (ϱ : GevreyBump) {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (p m : ℕ) :
    ∃ Cfar : ℝ, 0 < Cfar ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ (fs : Fin p → ℝ × ℝ → ℝ) (Mfs : Fin p → ℝ),
        (∀ i, 0 ≤ Mfs i) →
        (∀ i, CmLe (fam μ) m (fs i) (Mfs i)) →
        CmLe (fam μ) m (fun q => (multiOpFar ϱ (dT a) (fam μ) p fs q).1) (Cfar * ∏ i : Fin p, Mfs i) ∧
        CmLe (fam μ) m (fun q => (multiOpFar ϱ (dT a) (fam μ) p fs q).2) (Cfar * ∏ i : Fin p, Mfs i) := by
  set d : ℝ := dT a
  obtain ⟨hd, hd', _⟩ := dT_props hF
  obtain ⟨hΦ_cd, hΦ_bd⟩ := Φfar_contDiff_and_bound ϱ hd hd'
  obtain ⟨MΦ0, hMΦ0_nn, hMΦ0⟩ := hΦ_bd (m + p) (3 * π) (by positivity)
  let MΦ : ℝ := MΦ0 + 1
  have hMΦ_pos : 0 < MΦ := by linarith
  obtain ⟨Mp0, hMp0_nn, hMp0⟩ := squareFam_psiT_bounds hF 0
  let Mp : ℝ := Mp0 + 1
  have hMp_pos : 0 < Mp := by linarith
  set E0 : Set ℝ := Icc (-(π - a)) (-a) ∪ Icc a (π - a)
  have hE0_comp : IsCompact E0 := isCompact_Icc.union isCompact_Icc
  have hE0_meas : MeasurableSet E0 := measurableSet_Icc.union measurableSet_Icc
  set μFar : Measure (ℝ × ℝ) := volume.restrict (Ioc (-π) π ×ˢ E0)
  have hFar_fin : μFar univ < ⊤ := by
    dsimp only [μFar]; rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (prod_mono Ioc_subset_Icc_self Subset.rfl))
      (isCompact_Icc.prod hE0_comp).measure_lt_top
  set Vfar : ℝ := (μFar univ).toReal
  have hVfar_nn : 0 ≤ Vfar := ENNReal.toReal_nonneg
  let Cfac : ℝ := Mp * (p.factorial : ℝ)⁻¹ * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * MΦ
  have hCfac_pos : 0 < Cfac := by positivity
  refine ⟨Cfac * (Vfar + 1), by positivity, fun μ hμ fs Mfs hMfs hfs => ?_⟩
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hE_eq : (fam μ).E = E0 := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  have hp_bd : ∀ y ∈ E0, |(fam μ).p y| ≤ Mp := fun y hy => by
    have hS := stripOfTorus_isStrip hP
    have h1 := hMp0 μ hμ 0 le_rfl y
    rw [iteratedDeriv_zero, iteratedDeriv_zero] at h1
    rcases hy with hy | hy
    · have hy' : y ∈ Icc (-(fam μ).hi) (-(fam μ).lo) := by
        rwa [hF.lo_eq μ hμ, hF.hi_eq μ hμ]
      have heq : psiMinusT (fam μ) y = (fam μ).p y := by
        rw [psiMinusT_eq_mul_psiMinus hP, psiMinus_eq_p hS hy']
        have hy_pi : |y| ≤ π := by rw [abs_le]; exact ⟨by linarith [hy.1, hF.a_pos], by linarith [hy.2, hF.a_pos, pi_pos]⟩
        rw [stripOfTorus_p hP hy_pi]; field_simp [(torus_b_zero_sub_pi_pos hP).ne']
      rw [← heq]; exact h1.2.trans (by linarith)
    · have hy' : y ∈ Icc (fam μ).lo (fam μ).hi := by
        rwa [hF.lo_eq μ hμ, hF.hi_eq μ hμ]
      have heq : psiPlusT (fam μ) y = (fam μ).p y := by
        rw [psiPlusT_eq_mul_psiPlus hP, psiPlus_eq_p hS hy']
        have hy_pi : |y| ≤ π := by rw [abs_le]; exact ⟨by linarith [hy.1, hF.a_pos, pi_pos], by linarith [hy.2, hF.a_pos]⟩
        rw [stripOfTorus_p hP hy_pi]; field_simp [(torus_b_zero_sub_pi_pos hP).ne']
      rw [← heq]; exact h1.1.trans (by linarith)
  -- `KfarP z := iteratedFDeriv ℝ p (Φfar ϱ d) z (0, 1)` is `C^∞` with `‖D^k KfarP z‖ ≤ MΦ` for `|z.2| ≤ 3π`!
  let KfarP : ℝ × ℝ → ℝ × ℝ := fun z => iteratedFDeriv ℝ p (Φfar ϱ d) z (fun _ : Fin p => ((0 : ℝ), (1 : ℝ)))
  have hKfarP_cd : ContDiff ℝ ∞ KfarP :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p => ℝ × ℝ) (ℝ × ℝ)
      (fun _ : Fin p => ((0 : ℝ), (1 : ℝ)))).contDiff.comp (hΦ_cd.iteratedFDeriv_right (by simp))
  have hKfarP_bd : ∀ k ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ 3 * π → ‖iteratedFDeriv ℝ k KfarP z‖ ≤ MΦ := fun k hk z hz =>
    (norm_iteratedFDeriv_snd_deriv_le k p hΦ_cd z).trans ((hMΦ0 (k + p) (by omega) z hz).trans (by linarith))
  -- Prove the bound simultaneously for `.1` and `.2` by passing a norm-1 linear projection `πL : ℝ × ℝ →L[ℝ] ℝ`!
  have hproj_bound : ∀ (πL : ℝ × ℝ →L[ℝ] ℝ), ‖πL‖ ≤ 1 →
      CmLe (fam μ) m (fun q => πL (multiOpFar ϱ d (fam μ) p fs q)) (Cfac * (Vfar + 1) * ∏ i : Fin p, Mfs i) := by
    intro πL hπL
    have hcomp_bound : ∀ (a₁ a₂ : ℝ),
        ((a₁ = (fam μ).lo ∧ a₂ = (fam μ).hi) ∨ (a₁ = -(fam μ).hi ∧ a₂ = -(fam μ).lo)) →
        ContDiffOn ℝ m (fun q => πL (multiOpFar ϱ d (fam μ) p fs q)) (univ ×ˢ Icc a₁ a₂) ∧
        ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a₁ a₂,
          ‖iteratedFDerivWithin ℝ k (fun q => πL (multiOpFar ϱ d (fam μ) p fs q)) (univ ×ˢ Icc a₁ a₂) q‖ ≤
            Cfac * (Vfar + 1) * ∏ i : Fin p, Mfs i := by
      intro a₁ a₂ hcomp
      have hab : a₁ < a₂ := by rcases hcomp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hP.lo_lt_hi]
      set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
      have hU : UniqueDiffOn ℝ Sa := uniqueDiffOn_strip hab
      have hfs_s : ∀ i : Fin p, ContDiffOn ℝ m (fs i) Sa ∧
          ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (fs i) Sa q‖ ≤ Mfs i := fun i => by
        have h2 := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp (hfs i)
        rcases hcomp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2.1
        · exact h2.2
      let G : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun r q =>
        -((fam μ).p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i q - fs i r))) *
          πL (KfarP (q.1 - r.1, q.2 - r.2))
      let B : ℝ × ℝ → ℝ := fun _ => Cfac * ∏ i : Fin p, Mfs i
      have hG_eq : ∀ q ∈ Sa, πL (multiOpFar ϱ d (fam μ) p fs q) = ∫ r : ℝ × ℝ, G r q ∂μFar := fun q _ => by
        unfold multiOpFar
        rw [map_neg]
        obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
        have hprod_c : ContinuousOn (fun r : ℝ × ℝ => ∏ i : Fin p, (fs i q - fs i r)) (Icc (-π) π ×ˢ (fam μ).E) := by
          have hterm : ∀ i : Fin p, ContinuousOn (fun r : ℝ × ℝ => fs i q - fs i r) (Icc (-π) π ×ˢ (fam μ).E) := fun i =>
            continuousOn_const.sub ((hfs i).1.continuousOn.mono fun (r : ℝ × ℝ) (hr : r ∈ Icc (-π) π ×ˢ (fam μ).E) => ⟨trivial, hr.2⟩)
          induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | insert i s hi ih =>
            have heq : (fun r : ℝ × ℝ => ∏ j ∈ insert i s, (fs j q - fs j r)) =
                fun r => (fs i q - fs i r) * ∏ j ∈ s, (fs j q - fs j r) := funext fun r => Finset.prod_insert hi
            rw [heq]; exact (hterm i).mul ih
        have hFc : ContinuousOn (fun r : ℝ × ℝ =>
            ((fam μ).p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i q - fs i r))) •
              KfarP (q.1 - r.1, q.2 - r.2)) (Icc (-π) π ×ˢ (fam μ).E) :=
          ((hpc.comp continuousOn_snd fun (_ : ℝ × ℝ) (h : _ ∈ Icc (-π) π ×ˢ (fam μ).E) => h.2).mul
            (continuousOn_const.mul hprod_c)).smul
            (hKfarP_cd.continuous.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
              (continuousOn_const.sub continuousOn_snd)))
        have hpi_le : -π ≤ π := by linarith [pi_pos]
        have hF_int_prod : Integrable (fun r : ℝ × ℝ =>
            ((fam μ).p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i q - fs i r))) •
              KfarP (q.1 - r.1, q.2 - r.2)) μFar := by
          have hE_comp : IsCompact (fam μ).E := by rwa [hE_eq]
          have hcomp_c : IntegrableOn (fun r : ℝ × ℝ =>
              ((fam μ).p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i q - fs i r))) •
                KfarP (q.1 - r.1, q.2 - r.2)) (Icc (-π) π ×ˢ (fam μ).E) volume :=
            hFc.integrableOn_compact (isCompact_Icc.prod hE_comp)
          exact Integrable.mono_measure hcomp_c
            (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self (by rw [hE_eq])) le_rfl)
        have hiter_eq : ∀ x' y', iteratedDeriv p (fun s => Φfar ϱ d (q.1 - x', q.2 - y' + s)) 0 =
            KfarP (q.1 - x', q.2 - y') := fun x' y' => by
          simpa only [add_zero] using iteratedDeriv_snd_Φfar ϱ hd hd' p (q.1 - x') (q.2 - y') 0
        simp_rw [hiter_eq]
        rw [intervalIntegral.integral_of_le hpi_le]
        have hprod_eq : (∫ x' in Ioc (-π) π, ∫ y' in (fam μ).E,
              ((fam μ).p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i q - fs i (x', y')))) •
                KfarP (q.1 - x', q.2 - y')) =
            ∫ r : ℝ × ℝ, ((fam μ).p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i q - fs i r))) •
              KfarP (q.1 - r.1, q.2 - r.2) ∂μFar := by
          have hμ_eq : μFar = (volume.restrict (Ioc (-π) π)).prod (volume.restrict (fam μ).E) := by
            dsimp only [μFar]; rw [hE_eq, Measure.prod_restrict, ← Measure.volume_eq_prod]
          rw [hμ_eq]
          exact (MeasureTheory.integral_prod _ (by rwa [← hμ_eq])).symm
        rw [hprod_eq, ← πL.integral_comp_comm hF_int_prod, ← integral_neg]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun r => ?_)
        simp only [G, map_smul, smul_eq_mul]; ring
      have hae_far : ∀ᵐ r : ℝ × ℝ ∂μFar, r ∈ Ioc (-π) π ×ˢ E0 :=
        ae_restrict_mem (measurableSet_Ioc.prod hE0_meas)
      have hG_cd_bd : ∀ r ∈ Ioc (-π) π ×ˢ E0,
          ContDiffOn ℝ m (G r) Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G r) Sa q‖ ≤ B r := by
        intro r hr
        have hrE : r.2 ∈ (fam μ).E := hE_eq.symm ▸ hr.2
        have hfac_cd : ∀ i : Fin p, ContDiffOn ℝ m (fun q : ℝ × ℝ => fs i q - fs i r) Sa ∧
            ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (fun q' => fs i q' - fs i r) Sa q‖ ≤ 2 * Mfs i := fun i => by
          refine ⟨(hfs_s i).1.sub contDiffOn_const, fun k hk q hq => ?_⟩
          have hsub_eq : (fun q' => fs i q' - fs i r) = fs i - fun _ => fs i r := rfl
          rw [hsub_eq, iteratedFDerivWithin_sub_apply (((hfs_s i).1 q hq).of_le (by exact_mod_cast hk))
            (contDiffOn_const q hq) hU hq]
          refine (norm_sub_le _ _).trans ?_
          have h1 := (hfs_s i).2 k hk q hq
          have h2 : ‖iteratedFDerivWithin ℝ k (fun _ : ℝ × ℝ => fs i r) Sa q‖ ≤ Mfs i := by
            cases k with
            | zero =>
              rw [norm_iteratedFDerivWithin_zero]
              have := (hfs i).2 0 (Nat.zero_le m) r ⟨trivial, hrE⟩
              rwa [norm_iteratedFDerivWithin_zero] at this
            | succ k' =>
              rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (contDiffAt_const (c := fs i r)) hq,
                iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]
              simpa only [Pi.zero_apply, norm_zero] using hMfs i
          linarith
        obtain ⟨hprod_cd, hprod_bd⟩ := contDiffOn_finset_prod_bound Finset.univ hab m
          (M := fun i => 2 * Mfs i) (fun i _ => by have := hMfs i; positivity)
          (fun i _ => (hfac_cd i).1) (fun i _ => (hfac_cd i).2)
        have hK_cd : ContDiffOn ℝ m (fun q : ℝ × ℝ => πL (KfarP (q.1 - r.1, q.2 - r.2))) Sa :=
          (πL.contDiff.comp (hKfarP_cd.comp (contDiff_id.sub contDiff_const))).of_le (by simp) |>.contDiffOn
        have hK_bd : ∀ k ≤ m, ∀ q ∈ Sa,
            ‖iteratedFDerivWithin ℝ k (fun q' : ℝ × ℝ => πL (KfarP (q'.1 - r.1, q'.2 - r.2))) Sa q‖ ≤ MΦ := fun k hk q hq => by
          have heq : (fun q' : ℝ × ℝ => πL (KfarP (q'.1 - r.1, q'.2 - r.2))) =
              (fun q' => (πL ∘ KfarP) (q' + (-r))) := funext fun q' => by
            dsimp only [Function.comp_apply]
            exact congrArg (fun z => πL (KfarP z)) (Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _))
          have hcd_k : ContDiff ℝ k (fun q' : ℝ × ℝ => (πL ∘ KfarP) (q' + (-r))) :=
            ((πL.contDiff.comp hKfarP_cd).comp (contDiff_id.add contDiff_const)).of_le (by simp)
          rw [heq, iteratedFDerivWithin_eq_iteratedFDeriv hU hcd_k.contDiffAt hq,
            iteratedFDeriv_comp_add_right,
            πL.iteratedFDeriv_comp_left (hKfarP_cd.contDiffAt.of_le (by simp)) le_rfl]
          have hz_bd : |(q + -r).2| ≤ 3 * π := by
            have hq2 : |q.2| ≤ π := by
              rcases hcomp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rw [abs_of_nonneg (by linarith [hq.2.1, hP.lo_pos])]; linarith [hq.2.2, hP.hi_lt_pi]
              · rw [abs_of_nonpos (by linarith [hq.2.2, hP.lo_pos])]; linarith [hq.2.1, hP.hi_lt_pi]
            have hr2 : |r.2| ≤ π := (lt_of_le_of_lt hrE.2 hP.hi_lt_pi).le
            simp only [Prod.snd_add, Prod.snd_neg]
            calc |q.2 + -r.2| ≤ |q.2| + |-r.2| := abs_add_le _ _
              _ = |q.2| + |r.2| := by rw [abs_neg]
              _ ≤ 3 * π := by linarith [pi_pos]
          calc ‖πL.compContinuousMultilinearMap (iteratedFDeriv ℝ k KfarP (q + -r))‖
              ≤ ‖πL‖ * ‖iteratedFDeriv ℝ k KfarP (q + -r)‖ :=
                ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
            _ ≤ 1 * MΦ := mul_le_mul hπL (hKfarP_bd k hk _ hz_bd) (norm_nonneg _) zero_le_one
            _ = MΦ := one_mul _
        have hG_cd : ContDiffOn ℝ m (G r) Sa :=
          ((contDiffOn_const.mul (contDiffOn_const.mul hprod_cd)).neg).mul hK_cd
        refine ⟨hG_cd, fun k hk q hq => ?_⟩
        have hG_smul : G r = (-((fam μ).p r.2 * (p.factorial : ℝ)⁻¹)) •
            fun q' => (∏ i : Fin p, (fs i q' - fs i r)) * πL (KfarP (q'.1 - r.1, q'.2 - r.2)) :=
          funext fun q' => by simp only [G, Pi.smul_apply, smul_eq_mul]; ring
        rw [hG_smul, iteratedFDerivWithin_const_smul_apply (((hprod_cd.mul hK_cd) q hq).of_le (by exact_mod_cast hk)) hU hq,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < (p.factorial : ℝ)⁻¹)]
        have hle := norm_iteratedFDerivWithin_mul_le hprod_cd hK_cd hU hq (by exact_mod_cast hk)
        have hnn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
        have hprod_le : ∀ j ≤ m, ‖iteratedFDerivWithin ℝ j (fun q' => ∏ i : Fin p, (fs i q' - fs i r)) Sa q‖ ≤
            ((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i := fun j hj => by
          have h1 := hprod_bd j hj q hq
          simp only [Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib, Finset.prod_const] at h1
          exact h1.trans_eq (by ring)
        have h2 : ‖iteratedFDerivWithin ℝ k (fun q' => (∏ i : Fin p, (fs i q' - fs i r)) *
              πL (KfarP (q'.1 - r.1, q'.2 - r.2))) Sa q‖ ≤
            (2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i) * MΦ := by
          calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                  (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ l : Fin p, Mfs l) * MΦ :=
                hle.trans (Finset.sum_le_sum fun i hi => by
                  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (hprod_le i (hik.trans hk)) (Nat.cast_nonneg _))
                    (hK_bd (k - i) (by omega) q hq) (norm_nonneg _) (by positivity))
            _ = (2 : ℝ) ^ k * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i) * MΦ := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k by
                  exact_mod_cast Nat.sum_range_choose k]
            _ ≤ _ := by
                have h2k : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hk
                have hpf : 0 ≤ ((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i :=
                  mul_nonneg (by positivity) hnn
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2k hpf) hMΦ_pos.le
        calc |(fam μ).p r.2| * (p.factorial : ℝ)⁻¹ *
              ‖iteratedFDerivWithin ℝ k (fun q' => (∏ i : Fin p, (fs i q' - fs i r)) *
                πL (KfarP (q'.1 - r.1, q'.2 - r.2))) Sa q‖
            ≤ (Mp * (p.factorial : ℝ)⁻¹) *
              ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ p * (2 : ℝ) ^ p * ∏ i : Fin p, Mfs i) * MΦ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hp_bd r.2 hr.2) (by positivity)) h2 (norm_nonneg _) (by positivity)
          _ = B r := by dsimp only [B, Cfac]; ring
      have hB_int : Integrable B μFar := by
        have : IsFiniteMeasure μFar := ⟨hFar_fin⟩
        exact integrable_const _
      have hG_cd_ae : ∀ᵐ r ∂μFar, ContDiffOn ℝ m (G r) Sa := by
        filter_upwards [hae_far] with r hr using (hG_cd_bd r hr).1
      have hG_meas0 : ∀ q ∈ Sa, AEStronglyMeasurable (fun r => G r q) μFar := fun q _ => by
        obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
        have hprod_c : ContinuousOn (fun r : ℝ × ℝ => ∏ i : Fin p, (fs i q - fs i r)) (Ioc (-π) π ×ˢ E0) := by
          have hterm : ∀ i : Fin p, ContinuousOn (fun r : ℝ × ℝ => fs i q - fs i r) (Ioc (-π) π ×ˢ E0) := fun i =>
            continuousOn_const.sub ((hfs i).1.continuousOn.mono fun (r : ℝ × ℝ) (hr : r ∈ Ioc (-π) π ×ˢ E0) =>
              ⟨trivial, hE_eq.symm ▸ hr.2⟩)
          induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | insert i s hi ih =>
            have heq : (fun r : ℝ × ℝ => ∏ j ∈ insert i s, (fs j q - fs j r)) =
                fun r => (fs i q - fs i r) * ∏ j ∈ s, (fs j q - fs j r) := funext fun r => Finset.prod_insert hi
            rw [heq]; exact (hterm i).mul ih
        have hsub_c : ContinuousOn (fun r : ℝ × ℝ => (q.1 - r.1, q.2 - r.2)) (Ioc (-π) π ×ˢ E0) :=
          ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)).continuousOn
        have hK_c : ContinuousOn (fun r : ℝ × ℝ => πL (KfarP (q.1 - r.1, q.2 - r.2))) (Ioc (-π) π ×ˢ E0) := by
          have h := (πL.continuous.comp hKfarP_cd.continuous).comp_continuousOn hsub_c
          simpa only [Function.comp_def] using h
        have hp_c : ContinuousOn (fun r : ℝ × ℝ => (fam μ).p r.2) (Ioc (-π) π ×ˢ E0) :=
          hpc.comp continuous_snd.continuousOn fun (_ : ℝ × ℝ) (hr : _ ∈ Ioc (-π) π ×ˢ E0) => hE_eq.symm ▸ hr.2
        have h1_c : ContinuousOn (fun r : ℝ × ℝ =>
            -((fam μ).p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i q - fs i r)))) (Ioc (-π) π ×ˢ E0) :=
          (hp_c.mul (continuousOn_const.mul hprod_c)).neg
        have hGc : ContinuousOn (fun r : ℝ × ℝ => G r q) (Ioc (-π) π ×ˢ E0) := h1_c.mul hK_c
        exact hGc.aestronglyMeasurable (measurableSet_Ioc.prod hE0_meas)
      have hG_meas : ∀ k ≤ m, ∀ q ∈ Sa,
          AEStronglyMeasurable (fun r => iteratedFDerivWithin ℝ k (G r) Sa q) μFar := fun k hk =>
        aesm_iteratedFDerivWithin_strip hab k G
          (hG_cd_ae.mono fun _ hr => hr.of_le (by exact_mod_cast hk)) hG_meas0
      have hG_le : ∀ k ≤ m, ∀ᵐ r ∂μFar, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G r) Sa q‖ ≤ B r := fun k hk => by
        filter_upwards [hae_far] with r hr q hq using (hG_cd_bd r hr).2 k hk q hq
      obtain ⟨hI_cd, hI_bd⟩ := contDiffOn_integral_of_dominated hab m G B hG_cd_ae hG_meas hG_le hB_int
      refine ⟨hI_cd.congr hG_eq, fun k hk q hq => ?_⟩
      rw [iteratedFDerivWithin_congr hG_eq hq k]
      have h1 := (hI_bd k hk q hq).2
      have hB_eval : ∫ r, B r ∂μFar = Vfar * (Cfac * ∏ i : Fin p, Mfs i) := by
        dsimp only [B, Vfar]; rw [integral_const, smul_eq_mul]; rfl
      rw [hB_eval] at h1
      have hnn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs i
      calc _ ≤ Vfar * (Cfac * ∏ i : Fin p, Mfs i) := h1
        _ = Cfac * Vfar * ∏ i : Fin p, Mfs i := by ring
        _ ≤ Cfac * (Vfar + 1) * ∏ i : Fin p, Mfs i :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCfac_pos.le) hnn
    exact (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mpr
      ⟨hcomp_bound (fam μ).lo (fam μ).hi (Or.inl ⟨rfl, rfl⟩),
       hcomp_bound (-(fam μ).hi) (-(fam μ).lo) (Or.inr ⟨rfl, rfl⟩)⟩
  have hfst_n : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  have hsnd_n : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  exact ⟨hproj_bound (ContinuousLinearMap.fst ℝ ℝ ℝ) hfst_n,
         hproj_bound (ContinuousLinearMap.snd ℝ ℝ ℝ) hsnd_n⟩

/-- Uniform `C^m` bound for both components of `remOpFar` across a `SquareFam a c C μ₀ fam`. -/
theorem CmLe_remOpFar_unif (ϱ : GevreyBump) {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (n m : ℕ) :
    ∃ Cfar : ℝ, 0 < Cfar ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ (Z : ℝ × ℝ → ℝ) (M0 M1 M : ℝ),
        SmallZ (fam μ) 1 M0 M1 Z → M0 ≤ 1 / 2 → 0 ≤ M →
        CmLe (fam μ) m Z M →
        CmLe (fam μ) m (fun q => (remOpFar ϱ (dT a) (fam μ) n Z q).1)
          (Cfar * M ^ (n + 1) * (1 + M) ^ m) ∧
        CmLe (fam μ) m (fun q => (remOpFar ϱ (dT a) (fam μ) n Z q).2)
          (Cfar * M ^ (n + 1) * (1 + M) ^ m) := by
  set d : ℝ := dT a
  obtain ⟨hd, hd', _⟩ := dT_props hF
  obtain ⟨hΦ_cd, hΦ_bd⟩ := Φfar_contDiff_and_bound ϱ hd hd'
  obtain ⟨MΦ0, hMΦ0_nn, hMΦ0⟩ := hΦ_bd (m + (n + 1)) (4 * π) (by positivity)
  let MΦ : ℝ := MΦ0 + 1
  have hMΦ_pos : 0 < MΦ := by linarith
  obtain ⟨Mp0, hMp0_nn, hMp0⟩ := squareFam_psiT_bounds hF 0
  let Mp : ℝ := Mp0 + 1
  have hMp_pos : 0 < Mp := by linarith
  obtain ⟨C2, hC2_1, hC2⟩ := contDiffOn_comp_2d_bound_unif m
  set E0 : Set ℝ := Icc (-(π - a)) (-a) ∪ Icc a (π - a)
  have hE0_comp : IsCompact E0 := isCompact_Icc.union isCompact_Icc
  have hE0_meas : MeasurableSet E0 := measurableSet_Icc.union measurableSet_Icc
  set μFar3 : Measure ((ℝ × ℝ) × ℝ) := volume.restrict ((Ioc (-π) π ×ˢ E0) ×ˢ Ioc (0 : ℝ) 1)
  have hFar3_fin : μFar3 univ < ⊤ := by
    dsimp only [μFar3]; rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (prod_mono (prod_mono Ioc_subset_Icc_self Subset.rfl) Ioc_subset_Icc_self))
      ((isCompact_Icc.prod hE0_comp).prod isCompact_Icc).measure_lt_top
  set Vfar3 : ℝ := (μFar3 univ).toReal
  have hVfar3_nn : 0 ≤ Vfar3 := ENNReal.toReal_nonneg
  let Cfac : ℝ := Mp * (n.factorial : ℝ)⁻¹ * (2 : ℝ) ^ m *
    ((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * (C2 * MΦ * (2 : ℝ) ^ m)
  have hCfac_pos : 0 < Cfac := by positivity
  refine ⟨Cfac * (Vfar3 + 1), by positivity, fun μ hμ Z M0 M1 M hSmall hM0 hM hZ => ?_⟩
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hE_eq : (fam μ).E = E0 := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hF.lo_eq μ hμ, hF.hi_eq μ hμ]
  have hp_bd : ∀ y ∈ E0, |(fam μ).p y| ≤ Mp := fun y hy => by
    have hS := stripOfTorus_isStrip hP
    have h1 := hMp0 μ hμ 0 le_rfl y
    rw [iteratedDeriv_zero, iteratedDeriv_zero] at h1
    rcases hy with hy | hy
    · have hy' : y ∈ Icc (-(fam μ).hi) (-(fam μ).lo) := by rwa [hF.lo_eq μ hμ, hF.hi_eq μ hμ]
      have heq : psiMinusT (fam μ) y = (fam μ).p y := by
        rw [psiMinusT_eq_mul_psiMinus hP, psiMinus_eq_p hS hy']
        have hy_pi : |y| ≤ π := by rw [abs_le]; exact ⟨by linarith [hy.1, hF.a_pos], by linarith [hy.2, hF.a_pos, pi_pos]⟩
        rw [stripOfTorus_p hP hy_pi]; field_simp [(torus_b_zero_sub_pi_pos hP).ne']
      rw [← heq]; exact h1.2.trans (by linarith)
    · have hy' : y ∈ Icc (fam μ).lo (fam μ).hi := by rwa [hF.lo_eq μ hμ, hF.hi_eq μ hμ]
      have heq : psiPlusT (fam μ) y = (fam μ).p y := by
        rw [psiPlusT_eq_mul_psiPlus hP, psiPlus_eq_p hS hy']
        have hy_pi : |y| ≤ π := by rw [abs_le]; exact ⟨by linarith [hy.1, hF.a_pos, pi_pos], by linarith [hy.2, hF.a_pos]⟩
        rw [stripOfTorus_p hP hy_pi]; field_simp [(torus_b_zero_sub_pi_pos hP).ne']
      rw [← heq]; exact h1.1.trans (by linarith)
  let KfarN : ℝ × ℝ → ℝ × ℝ := fun z =>
    iteratedFDeriv ℝ (n + 1) (Φfar ϱ d) z (fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ)))
  have hKfarN_cd : ContDiff ℝ ∞ KfarN :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => ℝ × ℝ) (ℝ × ℝ)
      (fun _ : Fin (n + 1) => ((0 : ℝ), (1 : ℝ)))).contDiff.comp (hΦ_cd.iteratedFDeriv_right (by simp))
  have hKfarN_bd : ∀ k ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ 4 * π → ‖iteratedFDeriv ℝ k KfarN z‖ ≤ MΦ := fun k hk z hz =>
    (norm_iteratedFDeriv_snd_deriv_le k (n + 1) hΦ_cd z).trans ((hMΦ0 (k + (n + 1)) (by omega) z hz).trans (by linarith))
  have hproj_bound : ∀ (πL : ℝ × ℝ →L[ℝ] ℝ), ‖πL‖ ≤ 1 →
      CmLe (fam μ) m (fun q => πL (remOpFar ϱ d (fam μ) n Z q))
        (Cfac * (Vfar3 + 1) * M ^ (n + 1) * (1 + M) ^ m) := by
    intro πL hπL
    have hH_cd : ContDiff ℝ ∞ (fun z : ℝ × ℝ => πL (KfarN z)) := πL.contDiff.comp hKfarN_cd
    have hH_bd : ∀ j ≤ m, ∀ z : ℝ × ℝ, |z.2| ≤ 4 * π →
        ‖iteratedFDeriv ℝ j (fun z => πL (KfarN z)) z‖ ≤ MΦ := fun j hj z hz => by
      have heq : (fun z => πL (KfarN z)) = πL ∘ KfarN := rfl
      rw [heq, πL.iteratedFDeriv_comp_left (hKfarN_cd.contDiffAt.of_le (by simp)) le_rfl]
      calc _ ≤ ‖πL‖ * ‖iteratedFDeriv ℝ j KfarN z‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * MΦ := mul_le_mul hπL (hKfarN_bd j hj z hz) (norm_nonneg _) zero_le_one
        _ = MΦ := one_mul _
    have hcomp_bound : ∀ (a₁ a₂ : ℝ),
        ((a₁ = (fam μ).lo ∧ a₂ = (fam μ).hi) ∨ (a₁ = -(fam μ).hi ∧ a₂ = -(fam μ).lo)) →
        ContDiffOn ℝ m (fun q => πL (remOpFar ϱ d (fam μ) n Z q)) (univ ×ˢ Icc a₁ a₂) ∧
        ∀ k ≤ m, ∀ q ∈ univ ×ˢ Icc a₁ a₂,
          ‖iteratedFDerivWithin ℝ k (fun q => πL (remOpFar ϱ d (fam μ) n Z q)) (univ ×ˢ Icc a₁ a₂) q‖ ≤
            Cfac * (Vfar3 + 1) * M ^ (n + 1) * (1 + M) ^ m := by
      intro a₁ a₂ hcomp
      have hab : a₁ < a₂ := by rcases hcomp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hP.lo_lt_hi]
      set Sa : Set (ℝ × ℝ) := univ ×ˢ Icc a₁ a₂
      have hU : UniqueDiffOn ℝ Sa := uniqueDiffOn_strip hab
      have hZ_s : ContDiffOn ℝ m Z Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k Z Sa q‖ ≤ M := by
        have h2 := (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mp hZ
        rcases hcomp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2.1
        · exact h2.2
      let G : ((ℝ × ℝ) × ℝ) → (ℝ × ℝ) → ℝ := fun w q =>
        -((fam μ).p w.1.2 * ((n.factorial : ℝ)⁻¹ * (1 - w.2) ^ n)) *
          ((Z q - Z w.1) ^ (n + 1) * πL (KfarN (q.1 - w.1.1, q.2 - w.1.2 + w.2 * (Z q - Z w.1))))
      let B : (ℝ × ℝ) × ℝ → ℝ := fun _ => Cfac * M ^ (n + 1) * (1 + M) ^ m
      have hG_eq : ∀ q ∈ Sa, πL (remOpFar ϱ d (fam μ) n Z q) = ∫ w : (ℝ × ℝ) × ℝ, G w q ∂μFar3 := fun q _ => by
        unfold remOpFar
        rw [map_neg]
        obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
        have hpi_le : -π ≤ π := by linarith [pi_pos]
        have hiter_eq : ∀ x' y' t,
            iteratedDeriv (n + 1) (fun s => Φfar ϱ d (q.1 - x', q.2 - y' + s)) (t * (Z q - Z (x', y'))) =
              KfarN (q.1 - x', q.2 - y' + t * (Z q - Z (x', y'))) := fun x' y' t =>
          iteratedDeriv_snd_Φfar ϱ hd hd' (n + 1) (q.1 - x') (q.2 - y') (t * (Z q - Z (x', y')))
        simp_rw [hiter_eq]
        -- Joint integrand on `(([-π, π] × E0) × [0, 1])` is continuous on compact set → integrable on `μFar3`!
        let Φ3 : ((ℝ × ℝ) × ℝ) → ℝ × ℝ := fun w =>
          ((fam μ).p w.1.2 * ((n.factorial : ℝ)⁻¹ * (Z q - Z w.1) ^ (n + 1) * (1 - w.2) ^ n)) •
            KfarN (q.1 - w.1.1, q.2 - w.1.2 + w.2 * (Z q - Z w.1))
        have hΦ3_cont : ContinuousOn Φ3 ((Icc (-π) π ×ˢ E0) ×ˢ Icc (0 : ℝ) 1) := by
          have hZ1 : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => Z w.1) ((Icc (-π) π ×ˢ E0) ×ˢ Icc (0 : ℝ) 1) :=
            hZ.1.continuousOn.comp continuousOn_fst fun w hw => ⟨trivial, hE_eq.symm ▸ hw.1.2⟩
          have hp1 : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => (fam μ).p w.1.2) ((Icc (-π) π ×ˢ E0) ×ˢ Icc (0 : ℝ) 1) :=
            hpc.comp (continuous_fst.snd.continuousOn) fun w hw => hE_eq.symm ▸ hw.1.2
          have harg : ContinuousOn (fun w : (ℝ × ℝ) × ℝ =>
              (q.1 - w.1.1, q.2 - w.1.2 + w.2 * (Z q - Z w.1))) ((Icc (-π) π ×ˢ E0) ×ˢ Icc (0 : ℝ) 1) :=
            (continuous_const.sub continuous_fst.fst).continuousOn.prodMk
              ((continuous_const.sub continuous_fst.snd).continuousOn.add
                (continuous_snd.continuousOn.mul (continuousOn_const.sub hZ1)))
          have hK_c : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => KfarN (q.1 - w.1.1, q.2 - w.1.2 + w.2 * (Z q - Z w.1)))
              ((Icc (-π) π ×ˢ E0) ×ˢ Icc (0 : ℝ) 1) := by
            have h := hKfarN_cd.continuous.comp_continuousOn harg
            simpa only [Function.comp_def] using h
          have h1t : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => (1 - w.2) ^ n) ((Icc (-π) π ×ˢ E0) ×ˢ Icc (0 : ℝ) 1) :=
            ((continuous_const.sub continuous_snd).pow n).continuousOn
          exact (hp1.mul ((continuousOn_const.mul ((continuousOn_const.sub hZ1).pow (n + 1))).mul h1t)).smul hK_c
        have hΦ3_int : Integrable Φ3 μFar3 :=
          Integrable.mono_measure
            (hΦ3_cont.integrableOn_compact (μ := volume) ((isCompact_Icc.prod hE0_comp).prod isCompact_Icc))
            (Measure.restrict_mono (Set.prod_mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl) Ioc_subset_Icc_self) le_rfl)
        have hμ3_eq : μFar3 = ((volume.restrict (Ioc (-π) π)).prod (volume.restrict E0)).prod
            (volume.restrict (Ioc (0 : ℝ) 1)) := by
          dsimp only [μFar3]
          rw [Measure.prod_restrict, Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod]
        have hFub : (∫ x' in (-π)..π, ∫ y' in (fam μ).E,
              ((fam μ).p y' * ((n.factorial : ℝ)⁻¹ * (Z q - Z (x', y')) ^ (n + 1))) •
                ∫ t in (0 : ℝ)..1, (1 - t) ^ n • KfarN (q.1 - x', q.2 - y' + t * (Z q - Z (x', y')))) =
            ∫ w : (ℝ × ℝ) × ℝ, Φ3 w ∂μFar3 := by
          rw [hμ3_eq, MeasureTheory.integral_prod _ (by rwa [← hμ3_eq]),
            MeasureTheory.integral_prod _ ((by rwa [← hμ3_eq] : Integrable Φ3 _).integral_prod_left),
            intervalIntegral.integral_of_le hpi_le, hE_eq]
          refine setIntegral_congr_fun measurableSet_Ioc fun x' _ => ?_
          refine setIntegral_congr_fun hE0_meas fun y' _ => ?_
          rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_smul]
          refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
          dsimp only [Φ3]; rw [smul_smul]; congr 1; ring
        rw [hFub, ← πL.integral_comp_comm hΦ3_int, ← integral_neg]
        refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [G, Φ3, map_smul, smul_eq_mul]; ring
      have hae_far3 : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂μFar3, w ∈ (Ioc (-π) π ×ˢ E0) ×ˢ Ioc (0 : ℝ) 1 :=
        ae_restrict_mem ((measurableSet_Ioc.prod hE0_meas).prod measurableSet_Ioc)
      have hG_cd_bd : ∀ w ∈ (Ioc (-π) π ×ˢ E0) ×ˢ Ioc (0 : ℝ) 1,
          ContDiffOn ℝ m (G w) Sa ∧ ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := by
        intro w hw
        have hrE : w.1.2 ∈ (fam μ).E := hE_eq.symm ▸ hw.1.2
        have ht01 : 0 ≤ w.2 ∧ w.2 ≤ 1 := ⟨hw.2.1.le, hw.2.2⟩
        let Δ : ℝ × ℝ → ℝ := fun q => Z q - Z w.1
        have hΔ_cd : ContDiffOn ℝ m Δ Sa := hZ_s.1.sub contDiffOn_const
        have hΔ_2M : ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k Δ Sa q‖ ≤ 2 * M := fun k hk q hq => by
          have hsub_eq : Δ = Z - fun _ => Z w.1 := rfl
          rw [hsub_eq, iteratedFDerivWithin_sub_apply ((hZ_s.1 q hq).of_le (by exact_mod_cast hk)) (contDiffOn_const q hq) hU hq]
          refine (norm_sub_le _ _).trans ?_
          have h1 := hZ_s.2 k hk q hq
          have h2 : ‖iteratedFDerivWithin ℝ k (fun _ : ℝ × ℝ => Z w.1) Sa q‖ ≤ M := by
            cases k with
            | zero =>
              rw [norm_iteratedFDerivWithin_zero]
              have := hZ.2 0 (Nat.zero_le m) w.1 ⟨trivial, hrE⟩
              rwa [norm_iteratedFDerivWithin_zero] at this
            | succ k' =>
              rw [iteratedFDerivWithin_eq_iteratedFDeriv hU (contDiffAt_const (c := Z w.1)) hq,
                iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]
              simpa only [Pi.zero_apply, norm_zero] using hM
          linarith
        obtain ⟨hpow_cd, hpow_bd⟩ := contDiffOn_pow_bound_strip hab (n + 1) (by positivity : 0 ≤ 2 * M) hΔ_cd hΔ_2M
        let sw : ℝ × ℝ → ℝ := fun q => w.2 * Δ q
        have hsw_cd : ContDiffOn ℝ m sw Sa := contDiffOn_const.mul hΔ_cd
        have hsw_2M : ∀ k ≤ m, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k sw Sa q‖ ≤ 2 * M := fun k hk q hq => by
          have heq : sw = w.2 • Δ := funext fun q' => by simp [sw, Pi.smul_apply, smul_eq_mul]
          rw [heq, iteratedFDerivWithin_const_smul_apply ((hΔ_cd q hq).of_le (by exact_mod_cast hk)) hU hq,
            norm_smul, Real.norm_eq_abs, abs_of_nonneg ht01.1]
          calc w.2 * ‖iteratedFDerivWithin ℝ k Δ Sa q‖ ≤ 1 * (2 * M) :=
                mul_le_mul ht01.2 (hΔ_2M k hk q hq) (norm_nonneg _) zero_le_one
            _ = 2 * M := one_mul _
        have hsw_maps : ∀ q ∈ Sa, |q.2 - w.1.2 + sw q| ≤ 4 * π := fun q hq => by
          have hqE : q.2 ∈ (fam μ).E := by
            rcases hcomp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨by rw [abs_of_nonneg (by linarith [hq.2.1, hP.lo_pos])]; exact hq.2.1,
                by rw [abs_of_nonneg (by linarith [hq.2.1, hP.lo_pos])]; exact hq.2.2⟩
            · exact ⟨by rw [abs_of_nonpos (by linarith [hq.2.2, hP.lo_pos])]; linarith [hq.2.2],
                by rw [abs_of_nonpos (by linarith [hq.2.2, hP.lo_pos])]; linarith [hq.2.1]⟩
          have hq2 : |q.2| ≤ π := (lt_of_le_of_lt hqE.2 hP.hi_lt_pi).le
          have hr2 : |w.1.2| ≤ π := (lt_of_le_of_lt hrE.2 hP.hi_lt_pi).le
          have hΔ_le : |Δ q| ≤ 1 := by
            have := abs_sub (Z q) (Z w.1)
            linarith [hSmall.bound0 q ⟨trivial, hqE⟩, hSmall.bound0 w.1 ⟨trivial, hrE⟩]
          have hsw_le : |sw q| ≤ 1 := by
            dsimp only [sw]; rw [abs_mul, abs_of_nonneg ht01.1]
            calc w.2 * |Δ q| ≤ 1 * 1 := mul_le_mul ht01.2 hΔ_le (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc |q.2 - w.1.2 + sw q| ≤ |q.2 - w.1.2| + |sw q| := abs_add_le _ _
            _ ≤ (|q.2| + |w.1.2|) + 1 := add_le_add (abs_sub _ _) hsw_le
            _ ≤ 4 * π := by linarith [Real.pi_gt_three]
        obtain ⟨hHg_cd, hHg_bd⟩ := hC2 hab (by positivity : 0 ≤ 4 * π) hMΦ_pos.le (by positivity : 0 ≤ 2 * M)
          hH_cd hH_bd hsw_cd hsw_maps hsw_2M
        have hG_cd : ContDiffOn ℝ m (G w) Sa := contDiffOn_const.mul (hpow_cd.mul hHg_cd)
        refine ⟨hG_cd, fun k hk q hq => ?_⟩
        have hG_smul : G w = (-((fam μ).p w.1.2 * ((n.factorial : ℝ)⁻¹ * (1 - w.2) ^ n))) •
            fun q' => Δ q' ^ (n + 1) * πL (KfarN (q'.1 - w.1.1, q'.2 - w.1.2 + sw q')) :=
          funext fun q' => by simp only [G, Δ, sw, Pi.smul_apply, smul_eq_mul]
        rw [hG_smul, iteratedFDerivWithin_const_smul_apply (((hpow_cd.mul hHg_cd) q hq).of_le (by exact_mod_cast hk)) hU hq,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_mul, abs_mul,
          abs_of_pos (by positivity : 0 < (n.factorial : ℝ)⁻¹),
          abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - w.2) n)]
        have h1t_le : (1 - w.2) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        have h1M : (1 + 2 * M) ^ m ≤ (2 : ℝ) ^ m * (1 + M) ^ m := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) m
        have hle := norm_iteratedFDerivWithin_mul_le hpow_cd hHg_cd hU hq (by exact_mod_cast hk)
        have h2 : ‖iteratedFDerivWithin ℝ k (fun q' => Δ q' ^ (n + 1) *
              πL (KfarN (q'.1 - w.1.1, q'.2 - w.1.2 + sw q'))) Sa q‖ ≤
            (2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
              (C2 * MΦ * (2 : ℝ) ^ m * (1 + M) ^ m) := by
          calc _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
                  (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                  (C2 * MΦ * (2 : ℝ) ^ m * (1 + M) ^ m) :=
                hle.trans (Finset.sum_le_sum fun i hi => by
                  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  have h1 := hpow_bd i (hik.trans hk) q hq
                  rw [mul_pow] at h1
                  have h2' : ‖iteratedFDerivWithin ℝ (k - i)
                        (fun q' => πL (KfarN (q'.1 - w.1.1, q'.2 - w.1.2 + sw q'))) Sa q‖ ≤
                      C2 * MΦ * (2 : ℝ) ^ m * (1 + M) ^ m := by
                    calc _ ≤ C2 * MΦ * (1 + 2 * M) ^ m := hHg_bd (k - i) (by omega) q hq
                      _ ≤ C2 * MΦ * ((2 : ℝ) ^ m * (1 + M) ^ m) := mul_le_mul_of_nonneg_left h1M (by positivity)
                      _ = _ := by ring
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) (Nat.cast_nonneg _))
                    h2' (norm_nonneg _) (by positivity))
            _ = (2 : ℝ) ^ k * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                  (C2 * MΦ * (2 : ℝ) ^ m * (1 + M) ^ m) := by
                rw [← Finset.sum_mul, ← Finset.sum_mul, show (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k by
                  exact_mod_cast Nat.sum_range_choose k]
            _ ≤ _ := by
                have h2k : (2 : ℝ) ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hk
                gcongr
        have hpref : |(fam μ).p w.1.2| * ((n.factorial : ℝ)⁻¹ * (1 - w.2) ^ n) ≤ Mp * (n.factorial : ℝ)⁻¹ := by
          have h1t_nn : 0 ≤ (1 - w.2) ^ n := pow_nonneg (by linarith) n
          calc |(fam μ).p w.1.2| * ((n.factorial : ℝ)⁻¹ * (1 - w.2) ^ n)
              ≤ Mp * ((n.factorial : ℝ)⁻¹ * 1) :=
                mul_le_mul (hp_bd w.1.2 hw.1.2) (mul_le_mul_of_nonneg_left h1t_le (by positivity))
                  (by positivity) hMp_pos.le
            _ = Mp * (n.factorial : ℝ)⁻¹ := by ring
        calc _ ≤ (Mp * (n.factorial : ℝ)⁻¹) *
              ((2 : ℝ) ^ m * (((2 : ℝ) ^ m) ^ (n + 1) * (2 : ℝ) ^ (n + 1) * M ^ (n + 1)) *
                (C2 * MΦ * (2 : ℝ) ^ m * (1 + M) ^ m)) :=
              mul_le_mul hpref h2 (norm_nonneg _) (by positivity)
          _ = B w := by dsimp only [B, Cfac]; ring
      have hB_int : Integrable B μFar3 := by
        have : IsFiniteMeasure μFar3 := ⟨hFar3_fin⟩
        exact integrable_const _
      have hG_cd_ae : ∀ᵐ w ∂μFar3, ContDiffOn ℝ m (G w) Sa := by
        filter_upwards [hae_far3] with w hw using (hG_cd_bd w hw).1
      have hG_meas0 : ∀ q ∈ Sa, AEStronglyMeasurable (fun w => G w q) μFar3 := fun q _ => by
        obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
        have hZ1 : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => Z w.1) ((Ioc (-π) π ×ˢ E0) ×ˢ Ioc (0 : ℝ) 1) :=
          hZ.1.continuousOn.comp continuousOn_fst fun w hw => ⟨trivial, hE_eq.symm ▸ hw.1.2⟩
        have hp1 : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => (fam μ).p w.1.2) ((Ioc (-π) π ×ˢ E0) ×ˢ Ioc (0 : ℝ) 1) :=
          hpc.comp continuous_fst.snd.continuousOn fun w hw => hE_eq.symm ▸ hw.1.2
        have harg : ContinuousOn (fun w : (ℝ × ℝ) × ℝ =>
            (q.1 - w.1.1, q.2 - w.1.2 + w.2 * (Z q - Z w.1))) ((Ioc (-π) π ×ˢ E0) ×ˢ Ioc (0 : ℝ) 1) :=
          (continuous_const.sub continuous_fst.fst).continuousOn.prodMk
            ((continuous_const.sub continuous_fst.snd).continuousOn.add
              (continuous_snd.continuousOn.mul (continuousOn_const.sub hZ1)))
        have hH_c : ContinuousOn (fun w : (ℝ × ℝ) × ℝ =>
            πL (KfarN (q.1 - w.1.1, q.2 - w.1.2 + w.2 * (Z q - Z w.1)))) ((Ioc (-π) π ×ˢ E0) ×ˢ Ioc (0 : ℝ) 1) := by
          have h := hH_cd.continuous.comp_continuousOn harg
          simpa only [Function.comp_def] using h
        have hGc : ContinuousOn (fun w : (ℝ × ℝ) × ℝ => G w q) ((Ioc (-π) π ×ˢ E0) ×ˢ Ioc (0 : ℝ) 1) :=
          ((hp1.mul (continuousOn_const.mul ((continuous_const.sub continuous_snd).pow n).continuousOn)).neg).mul
            (((continuousOn_const.sub hZ1).pow (n + 1)).mul hH_c)
        exact hGc.aestronglyMeasurable ((measurableSet_Ioc.prod hE0_meas).prod measurableSet_Ioc)
      have hG_meas : ∀ k ≤ m, ∀ q ∈ Sa,
          AEStronglyMeasurable (fun w => iteratedFDerivWithin ℝ k (G w) Sa q) μFar3 := fun k hk =>
        aesm_iteratedFDerivWithin_strip hab k G
          (hG_cd_ae.mono fun _ hw => hw.of_le (by exact_mod_cast hk)) hG_meas0
      have hG_le : ∀ k ≤ m, ∀ᵐ w ∂μFar3, ∀ q ∈ Sa, ‖iteratedFDerivWithin ℝ k (G w) Sa q‖ ≤ B w := fun k hk => by
        filter_upwards [hae_far3] with w hw q hq using (hG_cd_bd w hw).2 k hk q hq
      obtain ⟨hI_cd, hI_bd⟩ := contDiffOn_integral_of_dominated hab m G B hG_cd_ae hG_meas hG_le hB_int
      refine ⟨hI_cd.congr hG_eq, fun k hk q hq => ?_⟩
      rw [iteratedFDerivWithin_congr hG_eq hq k]
      have h1 := (hI_bd k hk q hq).2
      have hB_eval : ∫ w, B w ∂μFar3 = Vfar3 * (Cfac * M ^ (n + 1) * (1 + M) ^ m) := by
        dsimp only [B, Vfar3]; rw [integral_const, smul_eq_mul]; rfl
      rw [hB_eval] at h1
      calc _ ≤ Vfar3 * (Cfac * M ^ (n + 1) * (1 + M) ^ m) := h1
        _ ≤ Cfac * (Vfar3 + 1) * M ^ (n + 1) * (1 + M) ^ m := by
            have hnn : 0 ≤ Cfac * M ^ (n + 1) * (1 + M) ^ m := by positivity
            nlinarith
    exact (CmLe_iff_two_strips hP.lo_pos hP.lo_lt_hi).mpr
      ⟨hcomp_bound (fam μ).lo (fam μ).hi (Or.inl ⟨rfl, rfl⟩),
       hcomp_bound (-(fam μ).hi) (-(fam μ).lo) (Or.inr ⟨rfl, rfl⟩)⟩
  have hfst_n : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  have hsnd_n : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
  exact ⟨hproj_bound (ContinuousLinearMap.fst ℝ ℝ ℝ) hfst_n,
         hproj_bound (ContinuousLinearMap.snd ℝ ℝ ℝ) hsnd_n⟩

/-! ### Section 3: Symmetries, Fourier Projection, Torus Forcing, Taylor Expansion, and Zero Mean -/

/-- `PerX 1` preservation by `multiOpCut`. -/
lemma perX_one_multiOpCut (ϱ : GevreyBump) {d : ℝ} {P : Profile} {p : ℕ}
    {fs : Fin p → ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ}
    (hfs : ∀ i, PerX 1 (fs i)) (hh : PerX 1 h) :
    PerX 1 (multiOpCut ϱ d P p fs h) := by
  intro a
  unfold multiOpCut
  have hch := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x' : ℝ => ∫ y' in P.E,
      ktKer ϱ d p (a.1 + 2 * π * 1 - x') (a.2 - y') *
        (∏ i : Fin p, (fs i (a.1 + 2 * π * 1, a.2) - fs i (x', y'))) *
        (P.p y' * h (x', y'))) (2 * π * 1)
  rw [← hch]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
  refine setIntegral_congr_fun (by simp only [Profile.E]; exact measurableSet_Icc.preimage continuous_abs.measurable) fun y' _ => ?_
  have h1 : a.1 + 2 * π * 1 - (x' + 2 * π * 1) = a.1 - x' := by ring
  have h2 : ∀ i, fs i (a.1 + 2 * π * 1, a.2) = fs i a := fun i => hfs i a
  have h3 : ∀ i, fs i (x' + 2 * π * 1, y') = fs i (x', y') := fun i => hfs i (x', y')
  have h4 : h (x' + 2 * π * 1, y') = h (x', y') := hh (x', y')
  simp only [h1, h2, h3, h4]

/-- `OddGraph` of `multiOpCut` when each `fs i` is `OddGraph` and `h` is even (`h (-q) = h q`). -/
lemma oddGraph_multiOpCut (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile}
    (hφ_even : ∀ y, P.φ (-y) = P.φ y) {p : ℕ} {fs : Fin p → ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ}
    (hfs : ∀ i, OddGraph (fs i)) (hh_even : ∀ q : ℝ × ℝ, h (-q) = h q) :
    OddGraph (multiOpCut ϱ d P p fs h) := by
  intro a
  unfold multiOpCut
  have hE_neg : Neg.neg ⁻¹' P.E = P.E := by ext y; exact mem_profile_E_neg_iff
  have hx_ch := MeasureTheory.integral_neg_eq_self (μ := (volume : Measure ℝ))
    (fun x' : ℝ => ∫ y' in P.E,
      ktKer ϱ d p (-a.1 - x') (-a.2 - y') *
        (∏ i : Fin p, (fs i (-a) - fs i (x', y'))) * (P.p y' * h (x', y')))
  show (∫ x' : ℝ, ∫ y' in P.E, ktKer ϱ d p (-a.1 - x') (-a.2 - y') *
      (∏ i : Fin p, (fs i (-a) - fs i (x', y'))) * (P.p y' * h (x', y'))) = -_
  rw [← hx_ch, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
  dsimp only
  have hy_ch : ∫ y' in P.E, ktKer ϱ d p (-a.1 - -x') (-a.2 - y') *
        (∏ i : Fin p, (fs i (-a) - fs i (-x', y'))) * (P.p y' * h (-x', y')) =
      ∫ y' in P.E, ktKer ϱ d p (-a.1 - -x') (-a.2 - -y') *
        (∏ i : Fin p, (fs i (-a) - fs i (-x', -y'))) * (P.p (-y') * h (-x', -y')) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y' : ℝ => ktKer ϱ d p (-a.1 - -x') (-a.2 - y') *
        (∏ i : Fin p, (fs i (-a) - fs i (-x', y'))) * (P.p y' * h (-x', y'))) P.E
    simpa only [hE_neg] using h1.symm
  rw [hy_ch, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
  have hu : -a.1 - -x' = -(a.1 - x') := by ring
  have hv : -a.2 - -y' = -(a.2 - y') := by ring
  have hprod : ∏ i : Fin p, (fs i (-a) - fs i (-x', -y')) =
      (-1 : ℝ) ^ p * ∏ i : Fin p, (fs i a - fs i (x', y')) := by
    have h1 : ∀ i : Fin p, fs i (-a) - fs i (-x', -y') = (-1 : ℝ) * (fs i a - fs i (x', y')) := fun i => by
      have ha1 := hfs i a
      have hq1 := hfs i (x', y')
      simp only [Prod.neg_mk] at hq1
      rw [ha1, hq1]; ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hh_eq : h (-x', -y') = h (x', y') := by simpa only [Prod.neg_mk] using hh_even (x', y')
  have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
  dsimp only
  rw [hu, hv, ktKer_neg ϱ hd, hprod, profile_p_neg hφ_even, hh_eq]
  calc (-1 : ℝ) ^ p * ktKer ϱ d p (a.1 - x') (a.2 - y') *
        ((-1 : ℝ) ^ p * ∏ i : Fin p, (fs i a - fs i (x', y'))) * (-P.p y' * h (x', y'))
      = -(((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) * (ktKer ϱ d p (a.1 - x') (a.2 - y') *
          (∏ i : Fin p, (fs i a - fs i (x', y'))) * (P.p y' * h (x', y')))) := by ring
    _ = -(ktKer ϱ d p (a.1 - x') (a.2 - y') *
          (∏ i : Fin p, (fs i a - fs i (x', y'))) * (P.p y' * h (x', y'))) := by rw [hsign, one_mul]

/-- Half-period shift `(x, y) ↦ (x + π, y)` on `multiOpCut`. -/
lemma half_shift_multiOpCut (ϱ : GevreyBump) {d : ℝ} {P : Profile} {p : ℕ}
    {α : Fin p → ℕ} {k : ℕ} {fs : Fin p → ℝ × ℝ → ℝ} {h : ℝ × ℝ → ℝ}
    (hfs : ∀ i (q : ℝ × ℝ), fs i (q.1 + π, q.2) = (-1 : ℝ) ^ (α i) * fs i q)
    (hh : ∀ q : ℝ × ℝ, h (q.1 + π, q.2) = (-1 : ℝ) ^ k * h q) (a : ℝ × ℝ) :
    multiOpCut ϱ d P p fs h (a.1 + π, a.2) =
      (-1 : ℝ) ^ ((∑ i : Fin p, α i) + k) * multiOpCut ϱ d P p fs h a := by
  unfold multiOpCut
  have hch := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun x' : ℝ => ∫ y' in P.E,
      ktKer ϱ d p (a.1 + π - x') (a.2 - y') *
        (∏ i : Fin p, (fs i (a.1 + π, a.2) - fs i (x', y'))) * (P.p y' * h (x', y'))) π
  rw [← hch, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
  dsimp only
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
  have h1 : a.1 + π - (x' + π) = a.1 - x' := by ring
  have hprod : ∏ i : Fin p, (fs i (a.1 + π, a.2) - fs i (x' + π, y')) =
      (-1 : ℝ) ^ (∑ i : Fin p, α i) * ∏ i : Fin p, (fs i a - fs i (x', y')) := by
    have hstep : ∀ i : Fin p, fs i (a.1 + π, a.2) - fs i (x' + π, y') =
        (-1 : ℝ) ^ (α i) * (fs i a - fs i (x', y')) := fun i => by
      rw [hfs i a, hfs i (x', y')]; ring
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  dsimp only
  rw [h1, hprod, hh (x', y'), pow_add]; ring

/-- `multiOpCut` preserves trigonometric polynomial degree bounds in `x` (via `dirichletKer` + Fubini). -/
lemma multiOpCut_eq_fourierProj (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) {P : Profile} (hP : P.IsTorus)
    {p : ℕ} (hp : 1 ≤ p) {deg : Fin p → ℕ} {dh : ℕ}
    {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ} {h : ℝ × ℝ → ℝ} {Mh : ℝ}
    (hMfs : ∀ i, 0 ≤ Mfs i) (hMh : 0 ≤ Mh)
    (hfs_cm : ∀ i, CmLe P 1 (fs i) (Mfs i)) (hh_cm : CmLe P 0 h Mh)
    (hfs_tp : ∀ i, IsTrigPolyX (deg i) (fs i)) (hh_tp : IsTrigPolyX dh h)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    multiOpCut ϱ d P p fs h a = fourierProj ((∑ i : Fin p, deg i) + dh) (multiOpCut ϱ d P p fs h) a := by
  set D : ℕ := (∑ i : Fin p, deg i) + dh
  have hlo : 0 < P.lo := hP.lo_pos
  have hmeasE : MeasurableSet P.E := measurableSet_E hlo
  set μE : Measure ℝ := volume.restrict P.E
  set μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨Mϱ, hMϱ_pos, hMϱ⟩ := gevreyBump_bdd ϱ
  obtain ⟨Mp, hMp_nn, hpc, hMp⟩ := torus_p_bdd hP
  obtain ⟨Ckp, hCkp_nn, hCkp⟩ := kpKer_bound p
  obtain ⟨hkb_cd, _, _, _, hkb_bd⟩ := kbKer_props ϱ hd p
  obtain ⟨Ckb, hCkb_nn, hCkb⟩ := hkb_bd 0
  have hCkb0 : ∀ u v : ℝ, |kbKer ϱ d p u v| ≤ Ckb := fun u v => by
    have h0 := hCkb 0 le_rfl (u, v); rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
  have hkt_bd : ∀ u v : ℝ, ¬(u = 0 ∧ v = 0) → |u| ≤ d → |v| ≤ 2 * d →
      |ktKer ϱ d p u v| ≤ (Mϱ ^ 2 * Ckp + Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2)) /
        √(u ^ 2 + v ^ 2) ^ (p + 1) := fun u v hne hu hv => by
    have hr_pos : 0 < √(u ^ 2 + v ^ 2) := sqrt_sq_add_sq_pos hne
    have h1 : |ϱ.toFun (u / d) * ϱ.toFun (v / d) * kpKer p u v| ≤
        Mϱ ^ 2 * Ckp / √(u ^ 2 + v ^ 2) ^ (p + 1) := by
      rw [abs_mul, abs_mul]
      have hϱ2 : |ϱ.toFun (u / d)| * |ϱ.toFun (v / d)| ≤ Mϱ ^ 2 := by
        rw [sq]; exact mul_le_mul (hMϱ _) (hMϱ _) (abs_nonneg _) hMϱ_pos.le
      calc |ϱ.toFun (u / d)| * |ϱ.toFun (v / d)| * |kpKer p u v|
          ≤ Mϱ ^ 2 * (Ckp / √(u ^ 2 + v ^ 2) ^ (p + 1)) :=
            mul_le_mul hϱ2 (hCkp u v hne) (abs_nonneg _) (by positivity)
        _ = Mϱ ^ 2 * Ckp / √(u ^ 2 + v ^ 2) ^ (p + 1) := by ring
    have h2 : |kbKer ϱ d p u v| ≤
        Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2) / √(u ^ 2 + v ^ 2) ^ (p + 1) := by
      rw [le_div_iff₀ (pow_pos hr_pos (p + 1))]
      have hsq : u ^ 2 + v ^ 2 ≤ 5 * d ^ 2 := by
        have h1' : u ^ 2 ≤ d ^ 2 := by nlinarith [sq_abs u, abs_nonneg u]
        have h2' : v ^ 2 ≤ 4 * d ^ 2 := by nlinarith [sq_abs v, abs_nonneg v]
        linarith
      have hrp : √(u ^ 2 + v ^ 2) ^ (p + 1) ≤ (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hexp : (1 / 2 : ℝ) * ((p + 1 : ℕ) : ℝ) = ((p : ℝ) + 1) / 2 := by push_cast; ring
        rw [hexp]
        exact Real.rpow_le_rpow (by positivity) hsq (by positivity)
      exact (mul_le_mul_of_nonneg_left hrp hCkb_nn).trans'
        (mul_le_mul_of_nonneg_right (hCkb0 u v) (pow_pos hr_pos (p + 1)).le)
    calc |ktKer ϱ d p u v| ≤ |ϱ.toFun (u / d) * ϱ.toFun (v / d) * kpKer p u v| + |kbKer ϱ d p u v| :=
          abs_add_le _ _
      _ ≤ Mϱ ^ 2 * Ckp / √(u ^ 2 + v ^ 2) ^ (p + 1) +
            Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2) / √(u ^ 2 + v ^ 2) ^ (p + 1) := add_le_add h1 h2
      _ = _ := by rw [← add_div]
  set Ckt : ℝ := Mϱ ^ 2 * Ckp + Ckb * (5 * d ^ 2) ^ (((p : ℝ) + 1) / 2)
  have hCkt_nn : 0 ≤ Ckt := by positivity
  -- Constant bound for the shifted integrand `w = (u, y')` uniformly in `t`!
  set Lc : ℝ := 2 * (1 + 1 / P.lo)
  have hLc_pos : 0 < Lc := by positivity
  set Cdom : ℝ := Ckt * (∏ i : Fin p, (Lc * Mfs i)) * (Mp * Mh)
  have hCdom_nn : 0 ≤ Cdom := mul_nonneg (mul_nonneg hCkt_nn (Finset.prod_nonneg fun i _ => mul_nonneg hLc_pos.le (hMfs i)))
    (mul_nonneg hMp_nn hMh)
  have hhh_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |h q| ≤ Mh := fun q hq => by
    have := hh_cm.2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
  have hhh_meas : AEStronglyMeasurable h (volume.prod μE) :=
    (hh_cm.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
      (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
  -- Shifted formula for `multiOpCut ϱ d P p fs h (t, a.2)`
  let g_shift : ℝ → ℝ × ℝ → ℝ := fun t w =>
    ktKer ϱ d p w.1 (a.2 - w.2) * (∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))) *
      (P.p w.2 * h (t - w.1, w.2))
  have hmulti_shift : ∀ t : ℝ, multiOpCut ϱ d P p fs h (t, a.2) =
      ∫ w : ℝ × ℝ, g_shift t w ∂(volume.prod μE) := fun t => by
    have hint := integrable_multiOpCut_prod ϱ hd hP hp hMfs hMh hfs_cm hhh_meas hhh_bdd (a := (t, a.2)) ha
    unfold multiOpCut
    rw [← MeasureTheory.integral_prod _ hint]
    let e_sub : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.subLeft t).prodCongr (MeasurableEquiv.refl ℝ)
    have hmp : MeasurePreserving e_sub (volume.prod μE) (volume.prod μE) :=
      (Measure.measurePreserving_sub_left volume t).prod (MeasurePreserving.id μE)
    have hch := hmp.integral_comp' (g := fun q : ℝ × ℝ =>
      ktKer ϱ d p (t - q.1) (a.2 - q.2) * (∏ i : Fin p, (fs i (t, a.2) - fs i q)) * (P.p q.2 * h q))
    rw [← hch]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
    have he : e_sub w = (t - w.1, w.2) := rfl
    simp only [g_shift, he, sub_sub_cancel]
  -- Dominator on `volume.prod μE`: `Cdom * (if |w.1| ≤ d ∧ |a.2 - w.2| ≤ 2 * d then (w.1^2 + (a.2 - w.2)^2)^{-1/2} else 0)`
  have hbox_int : Integrable (fun w : ℝ × ℝ =>
      if |w.1| ≤ d ∧ |a.2 - w.2| ≤ 2 * d then (w.1 ^ 2 + (a.2 - w.2) ^ 2) ^ (-(1 / 2 : ℝ)) else 0)
      (volume.prod μE) := by
    have h1 := integrable_box_inv_sqrt hd (0, a.2) P
    refine h1.congr (Eventually.of_forall fun w => ?_)
    simp only [zero_sub, abs_neg, neg_sq]
  let Bw : ℝ × ℝ → ℝ := fun w =>
    Cdom * if |w.1| ≤ d ∧ |a.2 - w.2| ≤ 2 * d then (w.1 ^ 2 + (a.2 - w.2) ^ 2) ^ (-(1 / 2 : ℝ)) else 0
  have hBw_int : Integrable Bw (volume.prod μE) := hbox_int.const_mul Cdom
  have hBw_nn : ∀ w : ℝ × ℝ, 0 ≤ Bw w := fun w => by
    dsimp only [Bw]; split_ifs
    · exact mul_nonneg hCdom_nn (Real.rpow_nonneg (by positivity) _)
    · exact le_of_eq (mul_zero _).symm
  have hE_ae : ∀ᵐ w : ℝ × ℝ ∂(volume.prod μE), w.2 ∈ P.E := by
    have h1' : ∀ᵐ y : ℝ ∂μE, y ∈ P.E := ae_restrict_mem hmeasE
    have h2' : μE P.Eᶜ = 0 := by rwa [ae_iff] at h1'
    rw [ae_iff]; have hsub : {w : ℝ × ℝ | ¬w.2 ∈ P.E} = univ ×ˢ P.Eᶜ := by ext w; simp
    rw [hsub, Measure.prod_prod, h2', mul_zero]
  have hne_ae : ∀ᵐ w : ℝ × ℝ ∂(volume.prod μE), ¬(w.1 = 0 ∧ a.2 - w.2 = 0) := by
    have h0 : (volume.prod μE) ({(0, a.2)} : Set (ℝ × ℝ)) = 0 := by
      rw [show ({(0, a.2)} : Set (ℝ × ℝ)) = {(0 : ℝ)} ×ˢ {a.2} by ext ⟨x, y⟩; simp [Prod.ext_iff]]
      rw [Measure.prod_prod, volume_singleton, zero_mul]
    rw [ae_iff]
    refine measure_mono_null (fun w hw => ?_) h0
    simp only [Set.mem_ofPred_eq, not_not] at hw
    exact Prod.ext hw.1 (by linarith)
  have hdom_pt : ∀ (t : ℝ) (w : ℝ × ℝ), w.2 ∈ P.E → ¬(w.1 = 0 ∧ a.2 - w.2 = 0) → ‖g_shift t w‖ ≤ Bw w := by
    intro t w hwE hne
    by_cases hsupp : d ≤ |w.1| ∨ 2 * d ≤ |a.2 - w.2|
    · simp only [g_shift, ktKer_support ϱ hd p hsupp, zero_mul, norm_zero]
      exact hBw_nn w
    · push Not at hsupp
      have hcond : |w.1| ≤ d ∧ |a.2 - w.2| ≤ 2 * d := ⟨hsupp.1.le, hsupp.2.le⟩
      simp only [Bw, hcond, and_self, ↓reduceIte, g_shift, Real.norm_eq_abs, abs_mul]
      have hr_pos : 0 < √(w.1 ^ 2 + (a.2 - w.2) ^ 2) := sqrt_sq_add_sq_pos hne
      have hkt := hkt_bd w.1 (a.2 - w.2) hne hsupp.1.le hsupp.2.le
      have hprod_le : |∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))| ≤
          (∏ i : Fin p, (Lc * Mfs i)) * √(w.1 ^ 2 + (a.2 - w.2) ^ 2) ^ p := by
        rw [Finset.abs_prod]
        have hstep : ∀ i : Fin p, |fs i (t, a.2) - fs i (t - w.1, w.2)| ≤
            (Lc * Mfs i) * √(w.1 ^ 2 + (a.2 - w.2) ^ 2) := fun i => by
          have h1 := abs_sub_le_of_CmLe_torus hP (hMfs i) (hfs_cm i) (a := (t, a.2)) ha (r := (t - w.1, w.2)) hwE
          simpa only [sub_sub_cancel, Lc] using h1
        calc ∏ i : Fin p, |fs i (t, a.2) - fs i (t - w.1, w.2)|
            ≤ ∏ i : Fin p, ((Lc * Mfs i) * √(w.1 ^ 2 + (a.2 - w.2) ^ 2)) := by
              have hle : ∀ s : Finset (Fin p),
                  ∏ i ∈ s, |fs i (t, a.2) - fs i (t - w.1, w.2)| ≤
                  ∏ i ∈ s, ((Lc * Mfs i) * √(w.1 ^ 2 + (a.2 - w.2) ^ 2)) := fun s => by
                induction s using Finset.induction_on with
                | empty => simp
                | insert i s hi ih =>
                  rw [Finset.prod_insert hi, Finset.prod_insert hi]
                  exact mul_le_mul (hstep i) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                    (mul_nonneg (mul_nonneg hLc_pos.le (hMfs i)) (Real.sqrt_nonneg _))
              exact hle Finset.univ
          _ = (∏ i : Fin p, (Lc * Mfs i)) * √(w.1 ^ 2 + (a.2 - w.2) ^ 2) ^ p := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1 := mul_le_mul hkt hprod_le (abs_nonneg _) (by positivity)
      have hprod_nn : 0 ≤ ∏ i : Fin p, (Lc * Mfs i) := Finset.prod_nonneg fun i _ => mul_nonneg hLc_pos.le (hMfs i)
      have h1_nn : 0 ≤ Ckt / √(w.1 ^ 2 + (a.2 - w.2) ^ 2) ^ (p + 1) *
          ((∏ i : Fin p, (Lc * Mfs i)) * √(w.1 ^ 2 + (a.2 - w.2) ^ 2) ^ p) :=
        mul_nonneg (by positivity) (mul_nonneg hprod_nn (by positivity))
      have h2 := mul_le_mul h1 (mul_le_mul (hMp w.2 hwE) (hhh_bdd (t - w.1, w.2) hwE) (abs_nonneg _) hMp_nn)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) h1_nn
      refine h2.trans_eq ?_
      have hr_rpow : (w.1 ^ 2 + (a.2 - w.2) ^ 2) ^ (-(1 / 2 : ℝ)) = (√(w.1 ^ 2 + (a.2 - w.2) ^ 2))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
      rw [hr_rpow, pow_succ]
      dsimp only [Cdom]
      field_simp [hr_pos.ne']
  have hdom_t : ∀ t : ℝ, ∀ᵐ w : ℝ × ℝ ∂(volume.prod μE), ‖g_shift t w‖ ≤ Bw w := fun t => by
    filter_upwards [hE_ae, hne_ae] with w hwE hne using hdom_pt t w hwE hne
  have hmeas_t : ∀ t : ℝ, AEStronglyMeasurable (g_shift t) (volume.prod μE) := fun t => by
    have hint := integrable_multiOpCut_prod ϱ hd hP hp hMfs hMh hfs_cm hhh_meas hhh_bdd (a := (t, a.2)) ha
    let e_sub : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (MeasurableEquiv.subLeft t).prodCongr (MeasurableEquiv.refl ℝ)
    have hmp : MeasurePreserving e_sub (volume.prod μE) (volume.prod μE) :=
      (Measure.measurePreserving_sub_left volume t).prod (MeasurePreserving.id μE)
    have hint' := (hmp.integrable_comp_emb e_sub.measurableEmbedding).mpr hint
    refine hint'.aestronglyMeasurable.congr (Eventually.of_forall fun w => ?_)
    have he : e_sub w = (t - w.1, w.2) := rfl
    simp only [Function.comp_apply, g_shift, he, sub_sub_cancel]
  -- Continuity of `t ↦ multiOpCut ϱ d P p fs h (t, a.2)` by dominated convergence!
  have hF_cont : Continuous (fun t => multiOpCut ϱ d P p fs h (t, a.2)) := by
    simp_rw [hmulti_shift]
    refine continuous_of_dominated hmeas_t hdom_t hBw_int ?_
    filter_upwards [hE_ae] with w hwE
    have hprod_c : Continuous (fun t : ℝ => ∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))) := by
      have hterm : ∀ i : Fin p, Continuous (fun t : ℝ => fs i (t, a.2) - fs i (t - w.1, w.2)) := fun i =>
        ((hfs_cm i).1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun t => ⟨trivial, ha⟩).sub
          ((hfs_cm i).1.continuousOn.comp_continuous ((continuous_id.sub continuous_const).prodMk continuous_const) fun t => ⟨trivial, hwE⟩)
      induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s hi ih =>
        have heq : (fun t : ℝ => ∏ j ∈ insert i s, (fs j (t, a.2) - fs j (t - w.1, w.2))) =
            fun t => (fs i (t, a.2) - fs i (t - w.1, w.2)) * ∏ j ∈ s, (fs j (t, a.2) - fs j (t - w.1, w.2)) :=
          funext fun t => Finset.prod_insert hi
        rw [heq]; exact (hterm i).mul ih
    have hh_c : Continuous (fun t : ℝ => h (t - w.1, w.2)) :=
      hh_cm.1.continuousOn.comp_continuous ((continuous_id.sub continuous_const).prodMk continuous_const) fun t => ⟨trivial, hwE⟩
    exact (continuous_const.mul hprod_c).mul (continuous_const.mul hh_c)
  rw [fourierProj_eq_integral D (hF_cont.intervalIntegrable _ _)]
  -- Joint integrability of `F x = g_shift x.1 x.2 * dirichletKer D (a.1 - x.1)` on `μt.prod (volume.prod μE)`
  let F : ℝ × (ℝ × ℝ) → ℝ := fun x => g_shift x.1 x.2 * dirichletKer D (a.1 - x.1)
  have hF_int : Integrable F (μt.prod (volume.prod μE)) := by
    have hdir_meas : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) => dirichletKer D (a.1 - x.1))
        (μt.prod (volume.prod μE)) :=
      ((continuous_dirichletKer D).comp ((continuous_const.sub continuous_fst))).aestronglyMeasurable
    have hkt_meas : AEStronglyMeasurable (fun w : ℝ × ℝ => ktKer ϱ d p w.1 (a.2 - w.2)) (volume.prod μE) := by
      have h1 : AEStronglyMeasurable (fun w : ℝ × ℝ => ϱ.toFun (w.1 / d) * ϱ.toFun ((a.2 - w.2) / d)) (volume.prod μE) :=
        ((ϱ.smooth.continuous.comp (continuous_fst.div_const d)).mul
          (ϱ.smooth.continuous.comp ((continuous_const.sub continuous_snd).div_const d))).aestronglyMeasurable
      have hkp_m : AEStronglyMeasurable (fun w : ℝ × ℝ => kpKer p w.1 (a.2 - w.2)) (volume.prod μE) := by
        have hopen : IsOpen ({w : ℝ × ℝ | w ≠ (0, a.2)}) := isOpen_ne
        have hcont_on : ContinuousOn (fun w : ℝ × ℝ => kpKer p w.1 (a.2 - w.2)) {w : ℝ × ℝ | w ≠ (0, a.2)} := by
          have hsub : ContinuousOn (fun w : ℝ × ℝ => (w.1, a.2 - w.2)) {w : ℝ × ℝ | w ≠ (0, a.2)} :=
            (continuous_fst.prodMk (continuous_const.sub continuous_snd)).continuousOn
          have hmaps : MapsTo (fun w : ℝ × ℝ => (w.1, a.2 - w.2)) {w : ℝ × ℝ | w ≠ (0, a.2)} {(0 : ℝ × ℝ)}ᶜ := fun w hw => by
            intro heq
            have h0 : (w.1, a.2 - w.2) = (0, 0) := Set.mem_singleton_iff.mp heq
            rcases Prod.ext_iff.mp h0 with ⟨h1, h2⟩
            exact hw (Prod.ext h1 (by linarith))
          exact (continuousOn_kpKer p).comp hsub hmaps
        have hind : AEStronglyMeasurable (Set.indicator {w : ℝ × ℝ | w ≠ (0, a.2)}
            (fun w : ℝ × ℝ => kpKer p w.1 (a.2 - w.2))) (volume.prod μE) :=
          (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr (hcont_on.aestronglyMeasurable hopen.measurableSet)
        refine hind.congr ?_
        filter_upwards [hne_ae] with w hne
        have hmem : w ∈ {w : ℝ × ℝ | w ≠ (0, a.2)} := fun heq => by
          rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
          exact hne ⟨h1, by linarith⟩
        simp [Set.indicator_of_mem hmem]
      have hkb_m : AEStronglyMeasurable (fun w : ℝ × ℝ => kbKer ϱ d p w.1 (a.2 - w.2)) (volume.prod μE) :=
        (hkb_cd.continuous.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))).aestronglyMeasurable
      exact (h1.mul hkp_m).add hkb_m
    have hshift_cont : ∀ i : Fin p, ContinuousOn (fun x : ℝ × (ℝ × ℝ) => fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2))
        (univ ×ˢ (univ ×ˢ P.E)) := fun i =>
      ((hfs_cm i).1.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, ha⟩).sub
        ((hfs_cm i).1.continuousOn.comp ((continuous_fst.sub continuous_snd.fst).prodMk continuous_snd.snd).continuousOn
          fun _ hx => ⟨trivial, hx.2.2⟩)
    have hprod_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) =>
        ∏ i : Fin p, (fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2))) (univ ×ˢ (univ ×ˢ P.E)) := by
      induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert i s hi ih =>
        have heq : (fun x : ℝ × (ℝ × ℝ) => ∏ j ∈ insert i s, (fs j (x.1, a.2) - fs j (x.1 - x.2.1, x.2.2))) =
            fun x => (fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2)) *
              ∏ j ∈ s, (fs j (x.1, a.2) - fs j (x.1 - x.2.1, x.2.2)) := funext fun x => Finset.prod_insert hi
        rw [heq]; exact (hshift_cont i).mul ih
    have hrest_cont : ContinuousOn (fun x : ℝ × (ℝ × ℝ) =>
        (∏ i : Fin p, (fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2))) *
          (P.p x.2.2 * h (x.1 - x.2.1, x.2.2))) (univ ×ˢ (univ ×ˢ P.E)) :=
      hprod_cont.mul ((hpc.comp continuous_snd.snd.continuousOn (fun (_ : ℝ × (ℝ × ℝ)) (hx : _ ∈ univ ×ˢ (univ ×ˢ P.E)) => hx.2.2)).mul
        (hh_cm.1.continuousOn.comp ((continuous_fst.sub continuous_snd.fst).prodMk continuous_snd.snd).continuousOn
          fun (_ : ℝ × (ℝ × ℝ)) (hx : _ ∈ univ ×ˢ (univ ×ˢ P.E)) => ⟨trivial, hx.2.2⟩))
    have hset_all : MeasurableSet ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ P.E)) :=
      MeasurableSet.univ.prod (MeasurableSet.univ.prod hmeasE)
    have hrest_meas : AEStronglyMeasurable (fun x : ℝ × (ℝ × ℝ) =>
        (∏ i : Fin p, (fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2))) *
          (P.p x.2.2 * h (x.1 - x.2.1, x.2.2))) (μt.prod (volume.prod μE)) := by
      have hind : AEStronglyMeasurable (Set.indicator (univ ×ˢ (univ ×ˢ P.E))
          (fun x : ℝ × (ℝ × ℝ) => (∏ i : Fin p, (fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2))) *
            (P.p x.2.2 * h (x.1 - x.2.1, x.2.2)))) (μt.prod (volume.prod μE)) :=
        (aestronglyMeasurable_indicator_iff hset_all).mpr (hrest_cont.aestronglyMeasurable hset_all)
      refine hind.congr ?_
      have hae_all : ∀ᵐ x : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod μE)), x.2.2 ∈ P.E := by
        rw [ae_iff]
        have hsub : {x : ℝ × (ℝ × ℝ) | ¬x.2.2 ∈ P.E} = univ ×ˢ {w : ℝ × ℝ | ¬w.2 ∈ P.E} := by ext x; simp
        rw [hsub, Measure.prod_prod, (ae_iff.mp hE_ae), mul_zero]
      filter_upwards [hae_all] with x hx
      exact Set.indicator_of_mem (s := (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ P.E)) ⟨trivial, trivial, hx⟩ _
    have hF_meas : AEStronglyMeasurable F (μt.prod (volume.prod μE)) := by
      have heq : F = fun x => (ktKer ϱ d p x.2.1 (a.2 - x.2.2) *
          ((∏ i : Fin p, (fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2))) *
            (P.p x.2.2 * h (x.1 - x.2.1, x.2.2)))) * dirichletKer D (a.1 - x.1) := by
        funext x; simp only [F, g_shift]; ring
      rw [heq]
      exact (hkt_meas.comp_snd.mul hrest_meas).mul hdir_meas
    have hdom_prod : Integrable (fun x : ℝ × (ℝ × ℝ) => (((D : ℝ) + 1) / π) * Bw x.2)
        (μt.prod (volume.prod μE)) := by
      have h1 : Integrable (fun _ : ℝ => ((D : ℝ) + 1) / π) μt := integrableOn_const measure_Ioc_lt_top.ne
      exact h1.mul_prod hBw_int
    refine hdom_prod.mono' hF_meas ?_
    have hae_E : ∀ᵐ x : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod μE)), x.2.2 ∈ P.E := by
      rw [ae_iff]
      have hsub : {x : ℝ × (ℝ × ℝ) | ¬x.2.2 ∈ P.E} = univ ×ˢ {w : ℝ × ℝ | ¬w.2 ∈ P.E} := by ext x; simp
      rw [hsub, Measure.prod_prod, (ae_iff.mp hE_ae), mul_zero]
    have hae_ne : ∀ᵐ x : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod μE)), ¬(x.2.1 = 0 ∧ a.2 - x.2.2 = 0) := by
      rw [ae_iff]
      have hsub : {x : ℝ × (ℝ × ℝ) | ¬¬(x.2.1 = 0 ∧ a.2 - x.2.2 = 0)} =
          univ ×ˢ {w : ℝ × ℝ | ¬¬(w.1 = 0 ∧ a.2 - w.2 = 0)} := by ext x; simp
      rw [hsub, Measure.prod_prod, (ae_iff.mp hne_ae), mul_zero]
    filter_upwards [hae_E, hae_ne] with x hxE hxne
    have hpt : |g_shift x.1 x.2| ≤ Bw x.2 := by simpa only [Real.norm_eq_abs] using hdom_pt x.1 x.2 hxE hxne
    simp only [F, norm_mul, Real.norm_eq_abs]
    rw [mul_comm (((D : ℝ) + 1) / π)]
    exact mul_le_mul hpt (abs_dirichletKer_le D (a.1 - x.1)) (abs_nonneg _) (hBw_nn x.2)
  -- Apply Fubini and `IsTrigPolyX_eq_fourierProj` on the inner `t`-integral!
  have hL_eq : ∫ t in (0 : ℝ)..(2 * π), multiOpCut ϱ d P p fs h (t, a.2) * dirichletKer D (a.1 - t) =
      ∫ x : ℝ × (ℝ × ℝ), F x ∂(μt.prod (volume.prod μE)) := by
    rw [intervalIntegral.integral_of_le h02pi, MeasureTheory.integral_prod _ hF_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    dsimp only [F]
    rw [hmulti_shift t, ← MeasureTheory.integral_mul_const]
  rw [hL_eq, MeasureTheory.integral_prod_symm _ hF_int]
  change multiOpCut ϱ d P p fs h (a.1, a.2) = _
  rw [hmulti_shift a.1]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hE_ae] with w hwE
  dsimp only [F, g_shift]
  have htrig : IsTrigPolyX D (fun q : ℝ × ℝ =>
      (∏ i : Fin p, (fs i (q.1, a.2) - fs i (q.1 - w.1, w.2))) * h (q.1 - w.1, w.2)) := by
    have h1 : ∀ i : Fin p, IsTrigPolyX (deg i) (fun q : ℝ × ℝ => fs i (q.1, a.2) - fs i (q.1 - w.1, w.2)) := fun i =>
      (IsTrigPolyX.eval_y (hfs_tp i) a.2).sub (IsTrigPolyX.eval_y (IsTrigPolyX.shift_x (hfs_tp i) w.1) w.2)
    have hprod : IsTrigPolyX (∑ i : Fin p, deg i) (fun q : ℝ × ℝ =>
        ∏ i : Fin p, (fs i (q.1, a.2) - fs i (q.1 - w.1, w.2))) :=
      IsTrigPolyX.prod_fin h1
    have hh' : IsTrigPolyX dh (fun q : ℝ × ℝ => h (q.1 - w.1, w.2)) :=
      IsTrigPolyX.eval_y (IsTrigPolyX.shift_x hh_tp w.1) w.2
    exact hprod.mul hh'
  have hproj := IsTrigPolyX_eq_fourierProj htrig a
  have hcont_t : Continuous (fun t : ℝ =>
      (∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))) * h (t - w.1, w.2)) :=
    IsTrigPolyX.continuous_x htrig a.2
  rw [fourierProj_eq_integral D (hcont_t.intervalIntegrable _ _)] at hproj
  have hpull : ∫ t : ℝ, (ktKer ϱ d p w.1 (a.2 - w.2) *
        (∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))) *
        (P.p w.2 * h (t - w.1, w.2))) * dirichletKer D (a.1 - t) ∂μt =
      ktKer ϱ d p w.1 (a.2 - w.2) * P.p w.2 *
        ∫ t in (0 : ℝ)..(2 * π),
          ((∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))) * h (t - w.1, w.2)) * dirichletKer D (a.1 - t) := by
    rw [intervalIntegral.integral_of_le h02pi, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [hpull, ← hproj]; ring

/-- `PerX 1` preservation by `multiOpFar`. -/
lemma perX_one_multiOpFar (ϱ : GevreyBump) {d : ℝ} {P : Profile} {p : ℕ}
    {fs : Fin p → ℝ × ℝ → ℝ} (hfs : ∀ i, PerX 1 (fs i)) :
    PerX 1 (multiOpFar ϱ d P p fs) := by
  intro a
  unfold multiOpFar
  refine congrArg Neg.neg ?_
  refine intervalIntegral.integral_congr fun x' _ => ?_
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
  have h1 : ∀ i, fs i (a.1 + 2 * π * 1, a.2) = fs i a := fun i => hfs i a
  have h2 : (fun s => Φfar ϱ d (a.1 + 2 * π * 1 - x', a.2 - y' + s)) =
      fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s) := funext fun s => by
    rw [show a.1 + 2 * π * 1 - x' = (a.1 - x') + 2 * π by ring, Φfar_per_fst]
  simp only [h1, h2]

/-- `OddGraph`-like oddness of `multiOpFar`: `multiOpFar (-a) = -multiOpFar a` (so BOTH `.1` and `.2` are `OddGraph`). -/
lemma neg_multiOpFar (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hφ_even : ∀ y, P.φ (-y) = P.φ y) {p : ℕ}
    {fs : Fin p → ℝ × ℝ → ℝ} (hfs : ∀ i, OddGraph (fs i)) (a : ℝ × ℝ) :
    multiOpFar ϱ d P p fs (-a) = -multiOpFar ϱ d P p fs a := by
  unfold multiOpFar
  congr 1
  have hE_neg : Neg.neg ⁻¹' P.E = P.E := by ext y; exact mem_profile_E_neg_iff
  have hx_ch := intervalIntegral.integral_comp_neg (a := -π) (b := π)
    (fun x' : ℝ => ∫ y' in P.E,
      (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (-a) - fs i (x', y')))) •
        iteratedDeriv p (fun s => Φfar ϱ d (-a.1 - x', -a.2 - y' + s)) 0)
  simp only [neg_neg] at hx_ch
  show (∫ x' in (-π)..π, ∫ y' in P.E,
      (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (-a) - fs i (x', y')))) •
        iteratedDeriv p (fun s => Φfar ϱ d (-a.1 - x', -a.2 - y' + s)) 0) = -_
  rw [← hx_ch, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x' _ => ?_
  have hy_ch : ∫ y' in P.E,
        (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (-a) - fs i (-x', y')))) •
          iteratedDeriv p (fun s => Φfar ϱ d (-a.1 - -x', -a.2 - y' + s)) 0 =
      ∫ y' in P.E,
        (P.p (-y') * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (-a) - fs i (-x', -y')))) •
          iteratedDeriv p (fun s => Φfar ϱ d (-a.1 - -x', -a.2 - -y' + s)) 0 := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun y' : ℝ => (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (-a) - fs i (-x', y')))) •
        iteratedDeriv p (fun s => Φfar ϱ d (-a.1 - -x', -a.2 - y' + s)) 0) P.E
    simpa only [hE_neg] using h1.symm
  rw [hy_ch, ← MeasureTheory.integral_neg]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
  have hprod : ∏ i : Fin p, (fs i (-a) - fs i (-x', -y')) =
      (-1 : ℝ) ^ p * ∏ i : Fin p, (fs i a - fs i (x', y')) := by
    have h1 : ∀ i : Fin p, fs i (-a) - fs i (-x', -y') = (-1 : ℝ) * (fs i a - fs i (x', y')) := fun i => by
      have ha1 := hfs i a
      have hq1 := hfs i (x', y')
      simp only [Prod.neg_mk] at hq1
      rw [ha1, hq1]; ring
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hΦ_der : iteratedDeriv p (fun s => Φfar ϱ d (-a.1 - -x', -a.2 - -y' + s)) 0 =
      (-1 : ℝ) ^ p • iteratedDeriv p (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0 := by
    have hcd : ContDiff ℝ ∞ (fun t : ℝ => Φfar ϱ d (a.1 - x', a.2 - y' + t)) :=
      (Φfar_contDiff_and_bound ϱ hd hd').1.comp (contDiff_const.prodMk (contDiff_const.add contDiff_id))
    have heq : (fun s : ℝ => Φfar ϱ d (-a.1 - -x', -a.2 - -y' + s)) =
        (fun t => Φfar ϱ d (a.1 - x', a.2 - y' + t)) ∘ (fun s => -s) := funext fun s => by
      have h1 : (-a.1 - -x', -a.2 - -y' + s) = -((a.1 - x', a.2 - y' + -s) : ℝ × ℝ) := by
        ext <;> simp only [Prod.fst_neg, Prod.snd_neg] <;> ring
      rw [Function.comp_apply, h1, Φfar_even ϱ hd hd']
    rw [heq, iteratedDeriv_prod_eq_fst_snd (hcd.comp contDiff_neg),
      iteratedDeriv_prod_eq_fst_snd hcd, Prod.smul_mk]
    ext
    · exact iteratedDeriv_comp_neg p (fun t => (Φfar ϱ d (a.1 - x', a.2 - y' + t)).1) 0 |>.trans (by simp)
    · exact iteratedDeriv_comp_neg p (fun t => (Φfar ϱ d (a.1 - x', a.2 - y' + t)).2) 0 |>.trans (by simp)
  have hsign : (-1 : ℝ) ^ p * (-1 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
  dsimp only
  rw [profile_p_neg hφ_even, hprod, hΦ_der, smul_smul, ← neg_smul]
  congr 1
  calc -P.p y' * ((p.factorial : ℝ)⁻¹ * ((-1 : ℝ) ^ p * ∏ i : Fin p, (fs i a - fs i (x', y')))) * (-1 : ℝ) ^ p
      = -(((-1 : ℝ) ^ p * (-1 : ℝ) ^ p) * (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i a - fs i (x', y'))))) := by ring
    _ = -(P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i a - fs i (x', y')))) := by rw [hsign, one_mul]

/-- Half-period shift `(x, y) ↦ (x + π, y)` on `multiOpFar`. -/
lemma half_shift_multiOpFar (ϱ : GevreyBump) {d : ℝ} {P : Profile} {p : ℕ}
    {α : Fin p → ℕ} {fs : Fin p → ℝ × ℝ → ℝ}
    (hfs_per : ∀ i, PerX 1 (fs i))
    (hfs : ∀ i (q : ℝ × ℝ), fs i (q.1 + π, q.2) = (-1 : ℝ) ^ (α i) * fs i q) (a : ℝ × ℝ) :
    multiOpFar ϱ d P p fs (a.1 + π, a.2) =
      (-1 : ℝ) ^ (∑ i : Fin p, α i) • multiOpFar ϱ d P p fs a := by
  unfold multiOpFar
  rw [smul_neg]
  refine congrArg Neg.neg ?_
  let G : ℝ → ℝ × ℝ := fun x' => ∫ y' in P.E,
    (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (a.1 + π, a.2) - fs i (x', y')))) •
      iteratedDeriv p (fun s => Φfar ϱ d (a.1 + π - x', a.2 - y' + s)) 0
  have hG_per : Function.Periodic G (2 * π) := fun x' => by
    dsimp only [G]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
    have h1 : ∀ i, fs i (x' + 2 * π, y') = fs i (x', y') := fun i => by
      simpa only [mul_one] using hfs_per i (x', y')
    have h2 : (fun s => Φfar ϱ d (a.1 + π - (x' + 2 * π), a.2 - y' + s)) =
        fun s => Φfar ϱ d (a.1 + π - x', a.2 - y' + s) := funext fun s => by
      have h := Φfar_per_fst ϱ d (a.1 + π - (x' + 2 * π)) (a.2 - y' + s)
      rw [show a.1 + π - (x' + 2 * π) + 2 * π = a.1 + π - x' by ring] at h
      exact h.symm
    simp only [h1, h2]
  have hsh : ∫ x' in (-π)..π, G x' = ∫ x' in (-π)..π, G (x' + π) := by
    rw [intervalIntegral.integral_comp_add_right G π, show -π + π = 0 by ring]
    have h := hG_per.intervalIntegral_add_eq (-π) 0
    rw [show -π + 2 * π = π by ring, show (0 : ℝ) + 2 * π = π + π by ring] at h
    exact h
  change ∫ x' in (-π)..π, G x' = _
  rw [hsh, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun x' _ => ?_
  dsimp only [G]
  rw [← MeasureTheory.integral_smul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
  have h1 : a.1 + π - (x' + π) = a.1 - x' := by ring
  have hprod : ∏ i : Fin p, (fs i (a.1 + π, a.2) - fs i (x' + π, y')) =
      (-1 : ℝ) ^ (∑ i : Fin p, α i) * ∏ i : Fin p, (fs i a - fs i (x', y')) := by
    have hstep : ∀ i : Fin p, fs i (a.1 + π, a.2) - fs i (x' + π, y') =
        (-1 : ℝ) ^ (α i) * (fs i a - fs i (x', y')) := fun i => by
      rw [hfs i a, hfs i (x', y')]; ring
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  dsimp only
  rw [h1, hprod, smul_smul]
  congr 1; ring

/-- `multiOpFar` (both components via any linear functional `πL`) preserves trigonometric polynomial degree bounds in `x`. -/
lemma multiOpFar_eq_fourierProj (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {p : ℕ} {deg : Fin p → ℕ}
    {fs : Fin p → ℝ × ℝ → ℝ} {Mfs : Fin p → ℝ}
    (hfs_cm : ∀ i, CmLe P 0 (fs i) (Mfs i))
    (hfs_tp : ∀ i, IsTrigPolyX (deg i) (fs i))
    (πL : ℝ × ℝ →L[ℝ] ℝ) {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    πL (multiOpFar ϱ d P p fs a) =
      fourierProj (∑ i : Fin p, deg i) (fun q => πL (multiOpFar ϱ d P p fs q)) a := by
  set D : ℕ := ∑ i : Fin p, deg i
  have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have hmeasE : MeasurableSet P.E := measurableSet_E hP.lo_pos
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
  obtain ⟨hΦ_cd, _⟩ := Φfar_contDiff_and_bound ϱ hd hd'
  set μFar : Measure (ℝ × ℝ) := (volume.restrict (Ioc (-π) π)).prod (volume.restrict P.E)
  set μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hKfar_cont : Continuous (fun w : ℝ × ℝ =>
      πL (iteratedDeriv p (fun s => Φfar ϱ d (w.1, a.2 - w.2 + s)) 0)) := by
    have harg : Continuous (fun w : ℝ × ℝ => ((w.1, a.2 - w.2), (0 : ℝ))) :=
      (continuous_fst.prodMk (continuous_const.sub continuous_snd)).prodMk continuous_const
    have h := (πL.continuous.comp (Φfar_iteratedDeriv_continuous ϱ hd hd' p)).comp harg
    simpa only [Function.comp_def] using h
  -- Shifted representation of `πL (multiOpFar ϱ d P p fs (t, a.2))` with `w = (u, y') ∈ Ioc (-π) π × P.E`!
  let g_shift : ℝ → ℝ × ℝ → ℝ := fun t w =>
    -(P.p w.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2)))) *
      πL (iteratedDeriv p (fun s => Φfar ϱ d (w.1, a.2 - w.2 + s)) 0)
  have hprod_c_joint : ContinuousOn (fun x : ℝ × (ℝ × ℝ) =>
      ∏ i : Fin p, (fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2))) (Icc (0 : ℝ) (2 * π) ×ˢ (Icc (-π) π ×ˢ P.E)) := by
    have hterm : ∀ i : Fin p, ContinuousOn (fun x : ℝ × (ℝ × ℝ) =>
        fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2)) (Icc (0 : ℝ) (2 * π) ×ˢ (Icc (-π) π ×ˢ P.E)) := fun i =>
      ((hfs_cm i).1.continuousOn.comp (continuous_fst.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, ha⟩).sub
        ((hfs_cm i).1.continuousOn.comp ((continuous_fst.sub continuous_snd.fst).prodMk continuous_snd.snd).continuousOn
          fun _ hx => ⟨trivial, hx.2.2⟩)
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert i s hi ih =>
      have heq : (fun x : ℝ × (ℝ × ℝ) => ∏ j ∈ insert i s, (fs j (x.1, a.2) - fs j (x.1 - x.2.1, x.2.2))) =
          fun x => (fs i (x.1, a.2) - fs i (x.1 - x.2.1, x.2.2)) *
            ∏ j ∈ s, (fs j (x.1, a.2) - fs j (x.1 - x.2.1, x.2.2)) := funext fun x => Finset.prod_insert hi
      rw [heq]; exact (hterm i).mul ih
  have hg_c_joint : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => g_shift x.1 x.2)
      (Icc (0 : ℝ) (2 * π) ×ˢ (Icc (-π) π ×ˢ P.E)) :=
    ((hpc.comp continuous_snd.snd.continuousOn
      (fun (_ : ℝ × (ℝ × ℝ)) (hx : _ ∈ Icc (0 : ℝ) (2 * π) ×ˢ (Icc (-π) π ×ˢ P.E)) => hx.2.2)).mul
      (continuousOn_const.mul hprod_c_joint)).neg.mul
      (hKfar_cont.comp continuous_snd).continuousOn
  have hshift_eq : ∀ t : ℝ, πL (multiOpFar ϱ d P p fs (t, a.2)) = ∫ w : ℝ × ℝ, g_shift t w ∂μFar := fun t => by
    unfold multiOpFar
    rw [map_neg]
    -- First push `πL` inside `∫ x' in (-π)..π, ∫ y' in P.E` via product integral on `μFar`!
    have hterm_c : ∀ i : Fin p, ContinuousOn (fun r : ℝ × ℝ => fs i (t, a.2) - fs i r) (Icc (-π) π ×ˢ P.E) := fun i =>
      continuousOn_const.sub ((hfs_cm i).1.continuousOn.mono fun r hr => ⟨trivial, hr.2⟩)
    have hprod_c : ContinuousOn (fun r : ℝ × ℝ => ∏ i : Fin p, (fs i (t, a.2) - fs i r)) (Icc (-π) π ×ˢ P.E) := by
      induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | insert i s hi ih =>
        have heq : (fun r : ℝ × ℝ => ∏ j ∈ insert i s, (fs j (t, a.2) - fs j r)) =
            fun r => (fs i (t, a.2) - fs i r) * ∏ j ∈ s, (fs j (t, a.2) - fs j r) := funext fun r => Finset.prod_insert hi
        rw [heq]; exact (hterm_c i).mul ih
    have hΦ_c : ContinuousOn (fun r : ℝ × ℝ =>
        iteratedDeriv p (fun s => Φfar ϱ d (t - r.1, a.2 - r.2 + s)) 0) (Icc (-π) π ×ˢ P.E) := by
      have harg : ContinuousOn (fun r : ℝ × ℝ => ((t - r.1, a.2 - r.2), (0 : ℝ))) (Icc (-π) π ×ˢ P.E) :=
        (((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)).prodMk continuous_const).continuousOn
      have h := (Φfar_iteratedDeriv_continuous ϱ hd hd' p).comp_continuousOn harg
      simpa only [Function.comp_def] using h
    have hFc : ContinuousOn (fun r : ℝ × ℝ =>
        (P.p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (t, a.2) - fs i r))) •
          iteratedDeriv p (fun s => Φfar ϱ d (t - r.1, a.2 - r.2 + s)) 0) (Icc (-π) π ×ˢ P.E) :=
      ((hpc.comp continuous_snd.continuousOn (fun (_ : ℝ × ℝ) (hr : _ ∈ Icc (-π) π ×ˢ P.E) => hr.2)).mul
        (continuousOn_const.mul hprod_c)).smul hΦ_c
    have hF_int_μFar : Integrable (fun r : ℝ × ℝ =>
        (P.p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (t, a.2) - fs i r))) •
          iteratedDeriv p (fun s => Φfar ϱ d (t - r.1, a.2 - r.2 + s)) 0) μFar := by
      have hi := hFc.integrableOn_compact (μ := volume) (isCompact_Icc.prod hE_comp)
      exact Integrable.mono_measure hi (by
        rw [show μFar = volume.restrict (Ioc (-π) π ×ˢ P.E) by
          dsimp only [μFar]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
        exact Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl) le_rfl)
    have hI_prod : ∫ x' in (-π)..π, ∫ y' in P.E,
          (P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (t, a.2) - fs i (x', y')))) •
            iteratedDeriv p (fun s => Φfar ϱ d (t - x', a.2 - y' + s)) 0 =
        ∫ r : ℝ × ℝ, (P.p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (t, a.2) - fs i r))) •
          iteratedDeriv p (fun s => Φfar ϱ d (t - r.1, a.2 - r.2 + s)) 0 ∂μFar := by
      rw [intervalIntegral.integral_of_le hpi_le]
      exact (MeasureTheory.integral_prod _ hF_int_μFar).symm
    have hneg_int : Integrable (fun r : ℝ × ℝ =>
        -πL ((P.p r.2 * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (t, a.2) - fs i r))) •
          iteratedDeriv p (fun s => Φfar ϱ d (t - r.1, a.2 - r.2 + s)) 0)) μFar :=
      (πL.integrable_comp hF_int_μFar).neg
    rw [hI_prod, ← πL.integral_comp_comm hF_int_μFar, ← MeasureTheory.integral_neg,
      MeasureTheory.integral_prod _ hneg_int]
    simp_rw [← intervalIntegral.integral_of_le hpi_le]
    -- Change variable `u = t - x'` using `2π`-periodicity in `x'`!
    let G : ℝ → ℝ := fun x' => ∫ y' in P.E,
      -(P.p y' * ((p.factorial : ℝ)⁻¹ * ∏ i : Fin p, (fs i (t, a.2) - fs i (x', y')))) *
        πL (iteratedDeriv p (fun s => Φfar ϱ d (t - x', a.2 - y' + s)) 0)
    have hG_per : Function.Periodic G (2 * π) := fun x' => by
      dsimp only [G]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
      have h1 : ∀ i, fs i (x' + 2 * π, y') = fs i (x', y') := fun i => by
        simpa only [mul_one] using IsTrigPolyX.perX_one (hfs_tp i) (x', y')
      have h2 : (fun s => Φfar ϱ d (t - (x' + 2 * π), a.2 - y' + s)) =
          fun s => Φfar ϱ d (t - x', a.2 - y' + s) := funext fun s => by
        have h := Φfar_per_fst ϱ d (t - (x' + 2 * π)) (a.2 - y' + s)
        rw [show t - (x' + 2 * π) + 2 * π = t - x' by ring] at h
        exact h.symm
      simp only [h1, h2]
    have hrew1 : (∫ x' in (-π)..π, ∫ y' in P.E, -(πL ((P.p y' * ((p.factorial : ℝ)⁻¹ *
          ∏ i : Fin p, (fs i (t, a.2) - fs i (x', y')))) •
          iteratedDeriv p (fun s => Φfar ϱ d (t - x', a.2 - y' + s)) 0))) = ∫ x' in (-π)..π, G x' := by
      refine intervalIntegral.integral_congr fun x' _ => ?_
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
      simp only [map_smul, smul_eq_mul]; ring
    rw [hrew1]
    have hch := intervalIntegral.integral_comp_sub_left G t (a := -π) (b := π)
    have hsh := hG_per.intervalIntegral_add_eq (t - π) (-π)
    rw [show t - π + 2 * π = t - -π by ring, show -π + 2 * π = π by ring] at hsh
    rw [← hsh, ← hch, intervalIntegral.integral_of_le hpi_le]
    have hg_int_t : Integrable (fun w : ℝ × ℝ => g_shift t w) μFar := by
      have hct' : ContinuousOn (fun w : ℝ × ℝ => g_shift t w) (Icc (-π) π ×ˢ P.E) := by
        have hterm' : ∀ i : Fin p, ContinuousOn (fun w : ℝ × ℝ => fs i (t, a.2) - fs i (t - w.1, w.2)) (Icc (-π) π ×ˢ P.E) := fun i =>
          continuousOn_const.sub ((hfs_cm i).1.continuousOn.comp
            ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
            (fun (_ : ℝ × ℝ) (hw : _ ∈ Icc (-π) π ×ˢ P.E) => ⟨trivial, hw.2⟩))
        have hprod' : ContinuousOn (fun w : ℝ × ℝ => ∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))) (Icc (-π) π ×ˢ P.E) := by
          induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | insert i s hi ih =>
            have heq : (fun w : ℝ × ℝ => ∏ j ∈ insert i s, (fs j (t, a.2) - fs j (t - w.1, w.2))) =
                fun w => (fs i (t, a.2) - fs i (t - w.1, w.2)) *
                  ∏ j ∈ s, (fs j (t, a.2) - fs j (t - w.1, w.2)) := funext fun w => Finset.prod_insert hi
            rw [heq]; exact (hterm' i).mul ih
        exact ((hpc.comp continuous_snd.continuousOn (fun (_ : ℝ × ℝ) (hw : _ ∈ Icc (-π) π ×ˢ P.E) => hw.2)).mul
          (continuousOn_const.mul hprod')).neg.mul hKfar_cont.continuousOn
      have hi := hct'.integrableOn_compact (μ := volume) (isCompact_Icc.prod hE_comp)
      exact Integrable.mono_measure hi (by
        rw [show μFar = volume.restrict (Ioc (-π) π ×ˢ P.E) by
          dsimp only [μFar]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]]
        exact Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl) le_rfl)
    rw [MeasureTheory.integral_prod _ hg_int_t]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y' => ?_)
    simp only [g_shift, sub_sub_cancel]
  -- Continuity of `t ↦ πL (multiOpFar ϱ d P p fs (t, a.2))` on `[0, 2π]` (hence `IntervalIntegrable`)!
  have hF_int_joint : Integrable (fun x : ℝ × (ℝ × ℝ) => g_shift x.1 x.2 * dirichletKer D (a.1 - x.1)) (μt.prod μFar) := by
    have hc : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => g_shift x.1 x.2 * dirichletKer D (a.1 - x.1))
        (Icc (0 : ℝ) (2 * π) ×ˢ (Icc (-π) π ×ˢ P.E)) :=
      hg_c_joint.mul (((continuous_dirichletKer D).comp (continuous_const.sub continuous_fst)).continuousOn)
    have hi := hc.integrableOn_compact (μ := volume) (isCompact_Icc.prod (isCompact_Icc.prod hE_comp))
    have hμ_eq : μt.prod μFar = volume.restrict (Ioc (0 : ℝ) (2 * π) ×ˢ (Ioc (-π) π ×ˢ P.E)) := by
      dsimp only [μt, μFar]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hμ_eq]
    exact Integrable.mono_measure hi
      (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)) le_rfl)
  have hF_ii : IntervalIntegrable (fun t => πL (multiOpFar ϱ d P p fs (t, a.2))) volume 0 (2 * π) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h02pi]
    have hg_int : Integrable (fun x : ℝ × (ℝ × ℝ) => g_shift x.1 x.2) (μt.prod μFar) := by
      have hi := hg_c_joint.integrableOn_compact (μ := volume) (isCompact_Icc.prod (isCompact_Icc.prod hE_comp))
      have hμ_eq : μt.prod μFar = volume.restrict (Ioc (0 : ℝ) (2 * π) ×ˢ (Ioc (-π) π ×ˢ P.E)) := by
        dsimp only [μt, μFar]
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [hμ_eq]
      exact Integrable.mono_measure hi
        (Measure.restrict_mono (Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)) le_rfl)
    exact (hg_int.integral_prod_left).congr (Eventually.of_forall fun t => (hshift_eq t).symm)
  rw [fourierProj_eq_integral D hF_ii]
  have hL_eq : ∫ t in (0 : ℝ)..(2 * π), πL (multiOpFar ϱ d P p fs (t, a.2)) * dirichletKer D (a.1 - t) =
      ∫ x : ℝ × (ℝ × ℝ), g_shift x.1 x.2 * dirichletKer D (a.1 - x.1) ∂(μt.prod μFar) := by
    rw [intervalIntegral.integral_of_le h02pi, MeasureTheory.integral_prod _ hF_int_joint]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    rw [hshift_eq t, ← MeasureTheory.integral_mul_const]
  rw [hL_eq, MeasureTheory.integral_prod_symm _ hF_int_joint]
  change πL (multiOpFar ϱ d P p fs (a.1, a.2)) = _
  rw [hshift_eq a.1]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [g_shift]
  have htrig : IsTrigPolyX D (fun q : ℝ × ℝ => ∏ i : Fin p, (fs i (q.1, a.2) - fs i (q.1 - w.1, w.2))) :=
    IsTrigPolyX.prod_fin fun i =>
      (IsTrigPolyX.eval_y (hfs_tp i) a.2).sub (IsTrigPolyX.eval_y (IsTrigPolyX.shift_x (hfs_tp i) w.1) w.2)
  have hproj := IsTrigPolyX_eq_fourierProj htrig a
  rw [fourierProj_eq_integral D ((IsTrigPolyX.continuous_x htrig a.2).intervalIntegrable _ _)] at hproj
  have hpull : ∫ t : ℝ, (-(P.p w.2 * ((p.factorial : ℝ)⁻¹ *
        ∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2)))) *
        πL (iteratedDeriv p (fun s => Φfar ϱ d (w.1, a.2 - w.2 + s)) 0)) * dirichletKer D (a.1 - t) ∂μt =
      (-(P.p w.2 * (p.factorial : ℝ)⁻¹ * πL (iteratedDeriv p (fun s => Φfar ϱ d (w.1, a.2 - w.2 + s)) 0))) *
        ∫ t in (0 : ℝ)..(2 * π),
          (∏ i : Fin p, (fs i (t, a.2) - fs i (t - w.1, w.2))) * dirichletKer D (a.1 - t) := by
    rw [intervalIntegral.integral_of_le h02pi, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [hpull, ← hproj]; ring

/-- At `p = 1`, `(multiOpFar ϱ d P 1 (fun _ => Z) a).2` equals the linearized far integral in `torus_mode_vel`. -/
lemma multiOpFar_one_snd_eq (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {Z : ℝ × ℝ → ℝ} (hZ : ContDiffOn ℝ 0 Z (univ ×ˢ P.E)) (a : ℝ × ℝ) :
    (multiOpFar ϱ d P 1 (fun _ => Z) a).2 =
      -(∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' * (Z a - Z (x', y')) * (Kfar ϱ d (a.1 - x', a.2 - y')).2) := by
  unfold multiOpFar
  rw [Prod.snd_neg]
  congr 1
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have hE_comp : IsCompact P.E := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
  obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
  obtain ⟨hK_cd, _⟩ := Kfar_contDiff_and_bound ϱ hd hd'
  have hder1 : ∀ x' y' : ℝ, iteratedDeriv 1 (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) 0 =
      Kfar ϱ d (a.1 - x', a.2 - y') := fun x' y' => by
    rw [iteratedDeriv_one]
    have hd_comp : HasDerivAt (fun s => Φfar ϱ d (a.1 - x', a.2 - y' + s)) (Kfar ϱ d (a.1 - x', a.2 - y')) 0 := by
      have h1 := hasDerivAt_Φfar_snd ϱ hd hd' (a.1 - x') (a.2 - y' + 0)
      have h2 : HasDerivAt (fun s : ℝ => a.2 - y' + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (a.2 - y')
      simpa only [Function.comp_def, add_zero, one_smul] using h1.scomp (0 : ℝ) h2
    exact hd_comp.deriv
  simp_rw [hder1]
  have hFc : ContinuousOn (fun r : ℝ × ℝ =>
      (P.p r.2 * (((1 : ℕ).factorial : ℝ)⁻¹ * ∏ _i : Fin 1, (Z a - Z r))) •
        Kfar ϱ d (a.1 - r.1, a.2 - r.2)) (Icc (-π) π ×ˢ P.E) := by
    have hZ_c : ContinuousOn (fun r : ℝ × ℝ => Z a - Z r) (Icc (-π) π ×ˢ P.E) :=
      continuousOn_const.sub (hZ.continuousOn.mono fun r hr => ⟨trivial, hr.2⟩)
    have h1 : ContinuousOn (fun r : ℝ × ℝ =>
        P.p r.2 * (((1 : ℕ).factorial : ℝ)⁻¹ * ∏ _i : Fin 1, (Z a - Z r))) (Icc (-π) π ×ˢ P.E) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
      exact (hpc.comp continuous_snd.continuousOn (fun (_ : ℝ × ℝ) (hr : _ ∈ Icc (-π) π ×ˢ P.E) => hr.2)).mul
        (continuousOn_const.mul hZ_c)
    exact h1.smul (hK_cd.continuous.comp_continuousOn
      ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd)))
  obtain ⟨hi_y, hi_x⟩ := torus_compact_int_of_cont hP hFc
  have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hi_x
  simp only [ContinuousLinearMap.coe_snd'] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun x' hx' => ?_
  rw [uIcc_of_le hpi_le] at hx'
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hi_y x' hx')
  simp only [ContinuousLinearMap.coe_snd'] at h2
  rw [← h2]
  refine setIntegral_congr_fun (measurableSet_E hP.lo_pos) fun y' _ => ?_
  simp only [Prod.smul_snd, smul_eq_mul, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]

/-! ### Section 3B: Torus Nonlinear Forcing, Taylor Expansion, Uniform Bounds, and Zero Mean -/

/-- Degree-`J` nonlinear forcing (`J ≥ 2`) in the square-torus graph equation.
Depends only on `Zc 1, ..., Zc (J - 1)`. -/
def torusForcing (ϱ : GevreyBump) (d : ℝ) (P : Profile) (Zc : ℕ → ℝ × ℝ → ℝ) (J : ℕ) (a : ℝ × ℝ) : ℝ :=
  (∑ p ∈ Finset.Icc 1 (J - 1),
    ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      ∑ k ∈ Finset.Icc 1 (J - 1),
        if (∑ i : Fin p, α i) + k = J then
          multiOpCut ϱ d P p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
            (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun _ => 1) a +
              (multiOpFar ϱ d P p (fun i => Zc (α i)) a).1) *
              deriv (fun x => Zc k (x, a.2)) a.1
        else 0) +
  (∑ p ∈ Finset.Icc 2 J,
    ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      if (∑ i : Fin p, α i) = J then
        (multiOpFar ϱ d P p (fun i => Zc (α i)) a).2
      else 0)

/-- Polynomial tail of degrees `> n` arising from expanding `p ∈ [1, n]` (and `p ∈ [2, n]` for `u_far.2`)
on `∑_{j=1}^n r^j Zc j`. -/
def torusPolyTail (ϱ : GevreyBump) (d : ℝ) (P : Profile) (n : ℕ) (Zc : ℕ → ℝ × ℝ → ℝ) (r : ℝ) (a : ℝ × ℝ) : ℝ :=
  (∑ p ∈ Finset.Icc 1 n,
    ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      ∑ k ∈ Finset.Icc 1 n,
        if n < (∑ i : Fin p, α i) + k then
          r ^ ((∑ i : Fin p, α i) + k) *
            (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
              (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun _ => 1) a +
                (multiOpFar ϱ d P p (fun i => Zc (α i)) a).1) *
                deriv (fun x => Zc k (x, a.2)) a.1)
        else 0) +
  (∑ p ∈ Finset.Icc 2 n,
    ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      if n < (∑ i : Fin p, α i) then
        r ^ (∑ i : Fin p, α i) * (multiOpFar ϱ d P p (fun i => Zc (α i)) a).2
      else 0)

/-- `(n + 1)`-th Taylor remainder in the square-torus graph equation. -/
def torusRemTerm (ϱ : GevreyBump) (d : ℝ) (P : Profile) (n : ℕ) (Z : ℝ × ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  (remOpNear ϱ d P n Z (fun q => deriv (fun x => Z (x, q.2)) q.1) a +
    remOpBump ϱ d P n Z (fun q => deriv (fun x => Z (x, q.2)) q.1) a +
    (remOpFar ϱ d P n Z a).2) -
  (remOpNear ϱ d P n Z (fun _ => 1) a +
    remOpBump ϱ d P n Z (fun _ => 1) a +
    (remOpFar ϱ d P n Z a).1) * deriv (fun x => Z (x, a.2)) a.1

/-- `torusForcing ϱ d P Zc J` depends only on `Zc j` for `1 ≤ j < J`. -/
lemma torusForcing_congr_lt (ϱ : GevreyBump) {d : ℝ} {P : Profile} {Zc Zc' : ℕ → ℝ × ℝ → ℝ} {J : ℕ}
    (h : ∀ j, 1 ≤ j → j < J → Zc j = Zc' j) (a : ℝ × ℝ) :
    torusForcing ϱ d P Zc J a = torusForcing ϱ d P Zc' J a := by
  unfold torusForcing
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun k hk => ?_
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hpJ : p ≤ J - 1 := (Finset.mem_Icc.mp hp).2
    have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
      have hm := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨hm.1, by omega⟩
    have hk' : 1 ≤ k ∧ k < J := by have hm := Finset.mem_Icc.mp hk; exact ⟨hm.1, by omega⟩
    have hfun : (fun i : Fin p => Zc (α i)) = fun i => Zc' (α i) := funext fun i => h (α i) (hαi i).1 (hαi i).2
    rw [hfun, h k hk'.1 hk'.2]
  · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun α hα => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hpJ : p ≤ J := (Finset.mem_Icc.mp hp).2
    have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
      have hm := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨hm.1, by omega⟩
    have hfun : (fun i : Fin p => Zc (α i)) = fun i => Zc' (α i) := funext fun i => h (α i) (hαi i).1 (hαi i).2
    rw [hfun]

/-- Combinatorial regrouping for the `u_far.2` sum (`p ∈ [2, n]`, `α : Fin p → [1, n]`). -/
lemma sum_regroup_degree_far {n : ℕ} (r : ℝ)
    (F : (p : ℕ) → (Fin p → ℕ) → ℝ) :
    ∑ p ∈ Finset.Icc 2 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) * F p α =
    (∑ J ∈ Finset.Icc 2 n, r ^ J *
      ∑ p ∈ Finset.Icc 2 J,
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
          if (∑ i : Fin p, α i) = J then F p α else 0) +
    (∑ p ∈ Finset.Icc 2 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        if n < (∑ i : Fin p, α i) then r ^ (∑ i : Fin p, α i) * F p α else 0) := by
  have hsplit : ∀ p ∈ Finset.Icc 2 n, ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      r ^ (∑ i : Fin p, α i) * F p α =
        (if (∑ i : Fin p, α i) ≤ n then r ^ (∑ i : Fin p, α i) * F p α else 0) +
        (if n < (∑ i : Fin p, α i) then r ^ (∑ i : Fin p, α i) * F p α else 0) := fun p _ α _ => by
    by_cases hle : (∑ i : Fin p, α i) ≤ n
    · have hnot : ¬n < (∑ i : Fin p, α i) := by omega
      simp [hle, hnot]
    · have hgt : n < (∑ i : Fin p, α i) := by omega
      simp [hle, hgt]
  trans (∑ p ∈ Finset.Icc 2 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        if (∑ i : Fin p, α i) ≤ n then r ^ (∑ i : Fin p, α i) * F p α else 0) +
    (∑ p ∈ Finset.Icc 2 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        if n < (∑ i : Fin p, α i) then r ^ (∑ i : Fin p, α i) * F p α else 0)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α hα => hsplit p hp α hα
  congr 1
  -- Expand each `≤ n` indicator as `∑ J ∈ Icc 2 n, if ∑ α i = J then ... else 0`
  have hdeg_sum : ∀ p ∈ Finset.Icc 2 n, ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
      (if (∑ i : Fin p, α i) ≤ n then r ^ (∑ i : Fin p, α i) * F p α else 0) =
        ∑ J ∈ Finset.Icc 2 n, if (∑ i : Fin p, α i) = J then r ^ J * F p α else 0 := fun p hp α hα => by
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hge2 : 2 ≤ ∑ i : Fin p, α i := by
      calc 2 ≤ p := hp2
        _ = ∑ _i : Fin p, 1 := by simp
        _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i)).1
    by_cases hle : (∑ i : Fin p, α i) ≤ n
    · simp only [hle, ↓reduceIte]
      rw [Finset.sum_ite_eq (Finset.Icc 2 n) (∑ i : Fin p, α i)]
      simp only [Finset.mem_Icc, hge2, hle, and_self, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hJn : J ≤ n := (Finset.mem_Icc.mp hJ).2
      have hne : (∑ i : Fin p, α i) ≠ J := by omega
      simp [hne]
  trans ∑ p ∈ Finset.Icc 2 n,
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∑ J ∈ Finset.Icc 2 n, if (∑ i : Fin p, α i) = J then r ^ J * F p α else 0
  · exact Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun α hα => hdeg_sum p hp α hα
  -- Swap `J` to the outer sum!
  trans ∑ J ∈ Finset.Icc 2 n,
      ∑ p ∈ Finset.Icc 2 n,
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
          if (∑ i : Fin p, α i) = J then r ^ J * F p α else 0
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJ2 : 2 ≤ J := (Finset.mem_Icc.mp hJ).1
  have hJn : J ≤ n := (Finset.mem_Icc.mp hJ).2
  rw [Finset.mul_sum]
  -- Shrink `p ∈ Icc 2 n` to `p ∈ Icc 2 J` and `α i ∈ Icc 1 n` to `Icc 1 (J - 1)`!
  have hsub_p : Finset.Icc 2 J ⊆ Finset.Icc 2 n := Finset.Icc_subset_Icc_right hJn
  rw [← Finset.sum_subset hsub_p]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hpJ : p ≤ J := (Finset.mem_Icc.mp hp).2
    rw [Finset.mul_sum]
    have hsub_α : Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)) ⊆
        Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n) := fun α hα =>
      Fintype.mem_piFinset.mpr fun i => Finset.Icc_subset_Icc_right (by omega) (Fintype.mem_piFinset.mp hα i)
    rw [← Finset.sum_subset hsub_α]
    · refine Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
    · intro α hα hnot
      refine ite_eq_right_iff.mpr fun heq => absurd ?_ hnot
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hαi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i)
      -- Since `p ≥ 2`, there exists `j ≠ i`, and `α j ≥ 1`, so `α i ≤ J - 1`!
      have hother : 1 ≤ ∑ j ∈ Finset.univ.erase i, α j := by
        have hcard : 1 ≤ (Finset.univ.erase i : Finset (Fin p)).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
        calc 1 ≤ (Finset.univ.erase i : Finset (Fin p)).card := hcard
          _ = ∑ _j ∈ Finset.univ.erase i, 1 := by simp
          _ ≤ ∑ j ∈ Finset.univ.erase i, α j :=
            Finset.sum_le_sum fun j _ => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα j)).1
      have hsum_split : α i + ∑ j ∈ Finset.univ.erase i, α j = ∑ j : Fin p, α j :=
        Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      exact Finset.mem_Icc.mpr ⟨hαi.1, by omega⟩
  · intro p hp hnot
    refine Finset.sum_eq_zero fun α hα => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hp_gt : J < p := by
      by_contra hle; push Not at hle; exact hnot (Finset.mem_Icc.mpr ⟨hp2, hle⟩)
    have hge_p : p ≤ ∑ i : Fin p, α i := by
      calc p = ∑ _i : Fin p, 1 := by simp
        _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i)).1
    exact ite_eq_right_iff.mpr fun h => by omega

/-- Step 1–2 of torus Taylor expansion: split `graphRHS 1 0 0 u Z a` into its linear part,
nonlinear `p ∈ [1, n]` and `p ∈ [2, n]` parts, and `torusRemTerm`, for any small smooth `PerX 1` graph `Z`. -/
private lemma graphRHS_torus_split (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd_hi : d ≤ (π - P.hi) / 4)
    {n : ℕ} (hn : 1 ≤ n) {Z : ℝ × ℝ → ℝ}
    (hZ_sm : SmoothBdd P Z) (hZ_per : PerX 1 Z)
    {M0 M1 : ℝ} (hSmall : SmallZ P 1 M0 M1 Z) (hM0_d : M0 ≤ d / 20)
    {u : ℝ × ℝ → ℝ × ℝ} (hu : IsSQGVelocity (graphScalarT P Z) u)
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    graphRHS 1 0 (fun _ => 0) u Z a =
      (Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => Z (x, r.2)) r.1) a +
        (multiOpFar ϱ d P 1 (fun _ => Z) a).2 - torusU P a.2 * deriv (fun x => Z (x, a.2)) a.1) +
      (∑ p ∈ Finset.Icc 1 n,
        (multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a -
          (multiOpCut ϱ d P p (fun _ => Z) (fun _ => 1) a + (multiOpFar ϱ d P p (fun _ => Z) a).1) *
            deriv (fun x => Z (x, a.2)) a.1)) +
      (∑ p ∈ Finset.Icc 2 n, (multiOpFar ϱ d P p (fun _ => Z) a).2) +
      torusRemTerm ϱ d P n Z a := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hmeasE : MeasurableSet P.E := measurableSet_E hlo
  set μE : Measure ℝ := volume.restrict P.E
  have hM0_hi : M0 ≤ (π - P.hi) / 2 := by linarith
  have hM0_d4 : M0 ≤ d / 4 := by linarith
  obtain ⟨hf_c1, hf_per⟩ := graphScalarT_c1 hP hSmall hZ_per hM0_hi
  have hu_eq : u (a.1, a.2 + Z a) =
      (Tcut ϱ d 1 P Z (fun r => P.p r.2) a,
       Tcut ϱ d 1 P Z (fun r => P.p r.2 * deriv (fun x => Z (x, r.2)) r.1) a) +
      (- ∫ x' in (-π)..π, ∫ y' in P.E,
        P.p y' • Φfar ϱ d (a.1 - x', a.2 - y' + (Z a - Z (x', y')))) := by
    have hfr := eq_add_of_sub_eq' (far_repr_c1 ϱ hd hd' hf_c1 hf_per hu (a.1, a.2 + Z a))
    rw [hfr,
      Kd_graphScalarT_eq_Tcut ϱ hd hd' hP hd_hi hZ_sm hSmall hM0_d4 hZ_per ha,
      u_far_graphScalarT_eq ϱ hd hd' hP hSmall hM0_hi hZ_per ha]
  have hZx_cm : CmLe P 0 (fun q => deriv (fun x => Z (x, q.2)) q.1) M1 :=
    CmLe_deriv_x hlo hlt hSmall.bound1
  have hZx_meas : AEStronglyMeasurable (fun q => deriv (fun x => Z (x, q.2)) q.1) (volume.prod μE) :=
    (hZx_cm.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
      (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
  have hZx_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |deriv (fun x => Z (x, q.2)) q.1| ≤ M1 := fun q hq => by
    have := hZx_cm.2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
  have h1_meas : AEStronglyMeasurable (fun _ : ℝ × ℝ => (1 : ℝ)) (volume.prod μE) := aestronglyMeasurable_const
  have h1_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |(1 : ℝ)| ≤ 1 := fun _ _ => by simp
  have hTcut1 := Tcut_sub_zero_eq ϱ hd hd' hP hSmall hM0_d zero_le_one h1_meas h1_bdd hn ha
  have hTcut2 := Tcut_sub_zero_eq ϱ hd hd' hP hSmall hM0_d hSmall.M1_nonneg hZx_meas hZx_bdd hn ha
  have hones : (fun q : ℝ × ℝ => P.p q.2 * (1 : ℝ)) = fun q => P.p q.2 := funext fun q => mul_one _
  rw [hones] at hTcut1
  have hfar_exp := u_far_eq_sum_add_rem ϱ hd hd' hP hSmall n ha
  obtain ⟨hU1, hU2⟩ := torusU_eq_Tcut_add_u_far ϱ hd hd' hP hd_hi ha
  have hΦ0_cont : ContinuousOn (fun r : ℝ × ℝ => P.p r.2 • Φfar ϱ d (a.1 - r.1, a.2 - r.2)) (Icc (-π) π ×ˢ P.E) := by
    obtain ⟨_, _, hpc, _⟩ := torus_p_bdd hP
    obtain ⟨hΦ_cd, _⟩ := Φfar_contDiff_and_bound ϱ hd hd'
    exact (hpc.comp continuous_snd.continuousOn (fun (_ : ℝ × ℝ) (hr : _ ∈ Icc (-π) π ×ˢ P.E) => hr.2)).smul
      (hΦ_cd.continuous.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd)))
  obtain ⟨hΦ0_int, hΦ0_int_x⟩ := torus_compact_int_of_cont hP hΦ0_cont
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have hΦ0_fst : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' • Φfar ϱ d (a.1 - x', a.2 - y')).1 =
      ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (Φfar ϱ d (a.1 - x', a.2 - y')).1 := by
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hΦ0_int_x
    simp only [ContinuousLinearMap.coe_fst'] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x' hx' => ?_
    rw [uIcc_of_le hpi_le] at hx'
    have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm (hΦ0_int x' hx')
    simpa only [ContinuousLinearMap.coe_fst', Prod.smul_fst, smul_eq_mul] using h2.symm
  have hΦ0_snd : (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' • Φfar ϱ d (a.1 - x', a.2 - y')).2 =
      ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (Φfar ϱ d (a.1 - x', a.2 - y')).2 := by
    have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hΦ0_int_x
    simp only [ContinuousLinearMap.coe_snd'] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun x' hx' => ?_
    rw [uIcc_of_le hpi_le] at hx'
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm (hΦ0_int x' hx')
    simpa only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul] using h2.symm
  have hu1_eq : (u (a.1, a.2 + Z a)).1 =
      torusU P a.2 +
      (∑ p ∈ Finset.Icc 1 n, (multiOpCut ϱ d P p (fun _ => Z) (fun _ => 1) a +
        (multiOpFar ϱ d P p (fun _ => Z) a).1)) +
      (remOpNear ϱ d P n Z (fun _ => 1) a + remOpBump ϱ d P n Z (fun _ => 1) a + (remOpFar ϱ d P n Z a).1) := by
    have h1 := congrArg Prod.fst hu_eq
    have h2 := congrArg Prod.fst hfar_exp
    simp only [Prod.fst_add, Prod.fst_neg, Prod.fst_sum] at h1 h2
    rw [h1, h2, hΦ0_fst, Finset.sum_add_distrib]
    linarith [hTcut1, hU1]
  have hIcc_split : ∑ p ∈ Finset.Icc 1 n, (multiOpFar ϱ d P p (fun _ => Z) a).2 =
      (multiOpFar ϱ d P 1 (fun _ => Z) a).2 + ∑ p ∈ Finset.Icc 2 n, (multiOpFar ϱ d P p (fun _ => Z) a).2 := by
    have h12 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h12, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 n)]
  have hu2_eq : (u (a.1, a.2 + Z a)).2 =
      Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => Z (x, r.2)) r.1) a +
      (multiOpFar ϱ d P 1 (fun _ => Z) a).2 +
      (∑ p ∈ Finset.Icc 1 n, multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a) +
      (∑ p ∈ Finset.Icc 2 n, (multiOpFar ϱ d P p (fun _ => Z) a).2) +
      (remOpNear ϱ d P n Z (fun q => deriv (fun x => Z (x, q.2)) q.1) a +
        remOpBump ϱ d P n Z (fun q => deriv (fun x => Z (x, q.2)) q.1) a + (remOpFar ϱ d P n Z a).2) := by
    have h1 := congrArg Prod.snd hu_eq
    have h2 := congrArg Prod.snd hfar_exp
    simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_sum] at h1 h2
    rw [h1, h2, hΦ0_snd, hU2, neg_zero, zero_add, hIcc_split]
    linarith [hTcut2]
  unfold graphRHS graphC graphA torusRemTerm
  simp only [div_one, zero_mul, add_zero, one_mul, Prod.fst_zero, Prod.snd_zero]
  rw [hu1_eq, hu2_eq, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

/-- Steps 3–4 of torus Taylor expansion: identify the linear part of `graphRHS 1 0 0 u Z a`
with `∑ j ∈ Icc 1 n, r ^ j * ∑ k ∈ idx j, torusModeOp P k (A j k) (B j k) a`. -/
private lemma torus_lin_part_eq (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd_hi : d ≤ (π - P.hi) / 4)
    {n : ℕ} (r : ℝ) (Zc : ℕ → ℝ × ℝ → ℝ) (idx : ℕ → Finset ℕ) (A B : ℕ → ℕ → ℝ → ℝ)
    (hZc_eq : ∀ j ∈ Finset.Icc 1 n, Zc j = fun q => ∑ k ∈ idx j, modeFun k (A j k) (B j k) q)
    (hk_pos : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, 1 ≤ k)
    (hA_odd : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ∀ y ∈ P.E, A j k (-y) = -A j k y)
    (hB_even : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ∀ y ∈ P.E, B j k (-y) = B j k y)
    (hA_cd : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ContDiffOn ℝ 1 (A j k) P.E)
    (hB_cd : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ContDiffOn ℝ 1 (B j k) P.E)
    {M0 M1 : ℝ}
    (hSmall : SmallZ P 1 M0 M1 (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q))
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    let Z : ℝ × ℝ → ℝ := fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q
    Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => Z (x, r.2)) r.1) a +
      (multiOpFar ϱ d P 1 (fun _ => Z) a).2 - torusU P a.2 * deriv (fun x => Z (x, a.2)) a.1 =
      ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j, torusModeOp P k (A j k) (B j k) a := by
  intro Z
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hmeasE : MeasurableSet P.E := measurableSet_E hlo
  set μE : Measure ℝ := volume.restrict P.E
  have hpi_le : -π ≤ π := by linarith [pi_pos]
  have hZx_cm : CmLe P 0 (fun q => deriv (fun x => Z (x, q.2)) q.1) M1 :=
    CmLe_deriv_x hlo hlt hSmall.bound1
  have hZx_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |deriv (fun x => Z (x, q.2)) q.1| ≤ M1 := fun q hq => by
    have := hZx_cm.2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
  have hmode_dx : ∀ (k : ℕ) (f g : ℝ → ℝ) (q : ℝ × ℝ),
      HasDerivAt (fun x => modeFun k f g (x, q.2))
        ((k : ℝ) * Real.sin ((k : ℝ) * q.1) * f q.2 + (k : ℝ) * Real.cos ((k : ℝ) * q.1) * g q.2) q.1 := fun k f g q => by
    unfold modeFun
    have h1 : HasDerivAt (fun x => Real.cos ((k : ℝ) * x)) (-(Real.sin ((k : ℝ) * q.1) * (k : ℝ))) q.1 := by
      have := ((hasDerivAt_id' q.1).const_mul (k : ℝ)).cos; simpa only [mul_one, neg_mul] using this
    have h2 : HasDerivAt (fun x => Real.sin ((k : ℝ) * x)) (Real.cos ((k : ℝ) * q.1) * (k : ℝ)) q.1 := by
      have := ((hasDerivAt_id' q.1).const_mul (k : ℝ)).sin; simpa only [mul_one] using this
    exact (((h1.mul_const (f q.2)).neg.add (h2.mul_const (g q.2))).congr_deriv (by ring))
  have hZc_dx : ∀ j ∈ Finset.Icc 1 n, ∀ q : ℝ × ℝ,
      deriv (fun x => Zc j (x, q.2)) q.1 =
        ∑ k ∈ idx j, deriv (fun x => modeFun k (A j k) (B j k) (x, q.2)) q.1 := fun j hj q => by
    have hfn : (fun x => Zc j (x, q.2)) = fun x => ∑ k ∈ idx j, modeFun k (A j k) (B j k) (x, q.2) :=
      funext fun x => congrFun (hZc_eq j hj) (x, q.2)
    rw [hfn]
    have hsum : HasDerivAt (fun x => ∑ k ∈ idx j, modeFun k (A j k) (B j k) (x, q.2))
        (∑ k ∈ idx j, deriv (fun x => modeFun k (A j k) (B j k) (x, q.2)) q.1) q.1 :=
      HasDerivAt.fun_sum fun k _ => by
        rw [(hmode_dx k (A j k) (B j k) q).deriv]; exact hmode_dx k (A j k) (B j k) q
    exact hsum.deriv
  have hZ_dx : ∀ q : ℝ × ℝ, deriv (fun x => Z (x, q.2)) q.1 =
      ∑ j ∈ Finset.Icc 1 n, r ^ j * deriv (fun x => Zc j (x, q.2)) q.1 := fun q => by
    have hdiff : ∀ j ∈ Finset.Icc 1 n, DifferentiableAt ℝ (fun x => Zc j (x, q.2)) q.1 := fun j hj => by
      have hfn : (fun x => Zc j (x, q.2)) = fun x => ∑ k ∈ idx j, modeFun k (A j k) (B j k) (x, q.2) :=
        funext fun x => congrFun (hZc_eq j hj) (x, q.2)
      rw [hfn]
      exact (HasDerivAt.fun_sum fun k _ => hmode_dx k (A j k) (B j k) q).differentiableAt
    have hsum : HasDerivAt (fun x => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j (x, q.2))
        (∑ j ∈ Finset.Icc 1 n, r ^ j * deriv (fun x => Zc j (x, q.2)) q.1) q.1 :=
      HasDerivAt.fun_sum fun j hj => (hdiff j hj).hasDerivAt.const_mul (r ^ j)
    exact hsum.deriv
  obtain ⟨Mϱ, hMϱ_pos, hMϱ⟩ := gevreyBump_bdd ϱ
  obtain ⟨Mp, hMp_nn, hpc, hMp⟩ := torus_p_bdd hP
  have hTcut0_int : ∀ (f : ℝ × ℝ → ℝ) (Mf : ℝ), 0 ≤ Mf →
      ContinuousOn f (univ ×ˢ P.E) → (∀ q : ℝ × ℝ, q.2 ∈ P.E → |f q| ≤ Mf) →
      Integrable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2) * (P.p q.2 * f q)) (volume.prod μE) := by
    intro f Mf hMf hfc hfb
    have hG_m : AEStronglyMeasurable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2)) (volume.prod μE) := by
      have hm : Measurable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2)) := by
        unfold Gcut
        exact ((ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_fst).div_const d)).mul
          (ϱ.smooth.continuous.measurable.comp ((measurable_const.sub measurable_snd).div_const d))).div
          (measurable_const.mul (Real.continuous_sqrt.measurable.comp
            (((measurable_const.sub measurable_fst).pow_const 2).add
              ((measurable_const.sub measurable_snd).pow_const 2))))
      exact hm.aestronglyMeasurable
    have hf_m : AEStronglyMeasurable f (volume.prod μE) :=
      (hfc.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
        (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
    have hp_m : AEStronglyMeasurable (fun q : ℝ × ℝ => P.p q.2) (volume.prod μE) :=
      (hpc.aestronglyMeasurable hmeasE).comp_snd
    have hdom := (integrable_box_inv_sqrt hd a P).const_mul (Mϱ ^ 2 / (2 * π) * Mp * Mf)
    refine hdom.mono' (hG_m.mul (hp_m.mul hf_m)) ?_
    have hE_ae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.2 ∈ P.E := by
      have h1' : ∀ᵐ y : ℝ ∂μE, y ∈ P.E := ae_restrict_mem hmeasE
      have h2' : μE P.Eᶜ = 0 := by rwa [ae_iff] at h1'
      rw [ae_iff]; have hsub : {q : ℝ × ℝ | ¬q.2 ∈ P.E} = univ ×ˢ P.Eᶜ := by ext q; simp
      rw [hsub, Measure.prod_prod, h2', mul_zero]
    have hne_ae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), ¬(a.1 - q.1 = 0 ∧ a.2 - q.2 = 0) := by
      have h0 : (volume.prod μE) ({a} : Set (ℝ × ℝ)) = 0 := by
        rw [show ({a} : Set (ℝ × ℝ)) = {a.1} ×ˢ {a.2} by ext ⟨x, y⟩; simp [Prod.ext_iff]]
        rw [Measure.prod_prod, volume_singleton, zero_mul]
      rw [ae_iff]
      refine measure_mono_null (fun q hq => ?_) h0
      simp only [Set.mem_ofPred_eq, not_not] at hq
      exact Prod.ext (by linarith [hq.1]) (by linarith [hq.2])
    filter_upwards [hE_ae, hne_ae] with q hqE hne
    by_cases hbox : |a.1 - q.1| ≤ d ∧ |a.2 - q.2| ≤ 2 * d
    · simp only [hbox, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul]
      have hr_pos : 0 < √((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2) := sqrt_sq_add_sq_pos hne
      have hG_le : |Gcut ϱ d (a.1 - q.1, a.2 - q.2)| ≤
          Mϱ ^ 2 / (2 * π) * ((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2) ^ (-(1 / 2 : ℝ)) := by
        unfold Gcut
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π * √((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2))]
        have hϱ2 : |ϱ.toFun ((a.1 - q.1) / d)| * |ϱ.toFun ((a.2 - q.2) / d)| ≤ Mϱ ^ 2 := by
          rw [sq]; exact mul_le_mul (hMϱ _) (hMϱ _) (abs_nonneg _) hMϱ_pos.le
        have hr_rpow : ((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2) ^ (-(1 / 2 : ℝ)) =
            (√((a.1 - q.1) ^ 2 + (a.2 - q.2) ^ 2))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
        rw [hr_rpow, div_eq_mul_inv, mul_inv, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hϱ2 (by positivity)) (by positivity)
      have h1 := mul_le_mul hG_le (mul_le_mul (hMp q.2 hqE) (hfb q hqE) (abs_nonneg _) hMp_nn)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))
      exact h1.trans_eq (by ring)
    · obtain ⟨rϱ, hrϱ, hzero⟩ := ϱ.support
      have hG0 : Gcut ϱ d (a.1 - q.1, a.2 - q.2) = 0 := by
        unfold Gcut
        rw [not_and_or] at hbox
        rcases hbox with h1 | h2
        · push Not at h1
          have hgt : rϱ ≤ |(a.1 - q.1) / d| := le_trans hrϱ.le
            (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; exact h1.le)
          rw [hzero _ hgt, zero_mul, zero_div]
        · push Not at h2
          have hgt : rϱ ≤ |(a.2 - q.2) / d| := le_trans hrϱ.le
            (by rw [abs_div, abs_of_pos hd, le_div_iff₀ hd, one_mul]; linarith)
          rw [hzero _ hgt, mul_zero, zero_div]
      simp only [hbox, ↓reduceIte, hG0, zero_mul, norm_zero, mul_zero, le_rfl]
  have hmode_dx_cb : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j,
      ContinuousOn (fun q : ℝ × ℝ => deriv (fun x => modeFun k (A j k) (B j k) (x, q.2)) q.1) (univ ×ˢ P.E) ∧
      ∃ M ≥ 0, ∀ q : ℝ × ℝ, q.2 ∈ P.E → |deriv (fun x => modeFun k (A j k) (B j k) (x, q.2)) q.1| ≤ M := fun j hj k hk => by
    have heq : (fun q : ℝ × ℝ => deriv (fun x => modeFun k (A j k) (B j k) (x, q.2)) q.1) =
        fun q => (k : ℝ) * Real.sin ((k : ℝ) * q.1) * A j k q.2 + (k : ℝ) * Real.cos ((k : ℝ) * q.1) * B j k q.2 :=
      funext fun q => (hmode_dx k (A j k) (B j k) q).deriv
    rw [heq]
    have hE_comp : IsCompact P.E := by
      rw [WaveCosine.profile_E_eq_union hlo]; exact isCompact_Icc.union isCompact_Icc
    obtain ⟨MA, hMA⟩ := hE_comp.exists_bound_of_continuousOn (hA_cd j hj k hk).continuousOn
    obtain ⟨MB, hMB⟩ := hE_comp.exists_bound_of_continuousOn (hB_cd j hj k hk).continuousOn
    refine ⟨(((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_fst))).continuousOn).mul
        ((hA_cd j hj k hk).continuousOn.comp continuous_snd.continuousOn (fun (_ : ℝ × ℝ) (hq : _ ∈ univ ×ˢ P.E) => hq.2))).add
      (((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_fst))).continuousOn).mul
        ((hB_cd j hj k hk).continuousOn.comp continuous_snd.continuousOn (fun (_ : ℝ × ℝ) (hq : _ ∈ univ ×ˢ P.E) => hq.2))),
      (k : ℝ) * (max MA 0 + max MB 0), by positivity, fun q hq => ?_⟩
    have h1 : |(k : ℝ) * Real.sin ((k : ℝ) * q.1) * A j k q.2| ≤ (k : ℝ) * max MA 0 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      calc (k : ℝ) * |Real.sin ((k : ℝ) * q.1)| * |A j k q.2|
          ≤ (k : ℝ) * 1 * max MA 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Nat.cast_nonneg k))
              ((hMA q.2 hq).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
        _ = (k : ℝ) * max MA 0 := by ring
    have h2 : |(k : ℝ) * Real.cos ((k : ℝ) * q.1) * B j k q.2| ≤ (k : ℝ) * max MB 0 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      calc (k : ℝ) * |Real.cos ((k : ℝ) * q.1)| * |B j k q.2|
          ≤ (k : ℝ) * 1 * max MB 0 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Nat.cast_nonneg k))
              ((hMB q.2 hq).trans (le_max_left _ _)) (abs_nonneg _) (by positivity)
        _ = (k : ℝ) * max MB 0 := by ring
    rw [(hmode_dx k (A j k) (B j k) q).deriv]
    calc |(k : ℝ) * Real.sin ((k : ℝ) * q.1) * A j k q.2 + (k : ℝ) * Real.cos ((k : ℝ) * q.1) * B j k q.2|
        ≤ (k : ℝ) * max MA 0 + (k : ℝ) * max MB 0 := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ = (k : ℝ) * (max MA 0 + max MB 0) := by ring
  have hTcut0_lin : Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => Z (x, r.2)) r.1) a =
      ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
        Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => modeFun k (A j k) (B j k) (x, r.2)) r.1) a := by
    have hi_Z : Integrable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2) *
        (P.p q.2 * deriv (fun x => Z (x, q.2)) q.1)) (volume.prod μE) :=
      hTcut0_int _ M1 hSmall.M1_nonneg hZx_cm.1.continuousOn hZx_bdd
    have hi_jk : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j,
        Integrable (fun q : ℝ × ℝ => Gcut ϱ d (a.1 - q.1, a.2 - q.2) *
          (P.p q.2 * deriv (fun x => modeFun k (A j k) (B j k) (x, q.2)) q.1)) (volume.prod μE) := fun j hj k hk => by
      obtain ⟨hc, M, hM, hb⟩ := hmode_dx_cb j hj k hk
      exact hTcut0_int _ M hM hc hb
    have hL : Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => Z (x, r.2)) r.1) a =
        ∫ q : ℝ × ℝ, Gcut ϱ d (a.1 - q.1, a.2 - q.2) * (P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) ∂(volume.prod μE) := by
      unfold Tcut; simp only [Pi.zero_apply, add_zero, sub_zero, div_one]
      exact (MeasureTheory.integral_prod _ hi_Z).symm
    have hR : ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
          Tcut ϱ d 1 P 0 (fun r => P.p r.2 * deriv (fun x => modeFun k (A j k) (B j k) (x, r.2)) r.1) a =
        ∫ q : ℝ × ℝ, ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
          Gcut ϱ d (a.1 - q.1, a.2 - q.2) *
            (P.p q.2 * deriv (fun x => modeFun k (A j k) (B j k) (x, q.2)) q.1) ∂(volume.prod μE) := by
      rw [integral_finset_sum' _ _ fun j hj => (integrable_finset_sum' _ _ fun k hk => hi_jk j hj k hk).const_mul (r ^ j)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [MeasureTheory.integral_const_mul, integral_finset_sum' _ _ fun k hk => hi_jk j hj k hk]
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      unfold Tcut; simp only [Pi.zero_apply, add_zero, sub_zero, div_one]
      exact (MeasureTheory.integral_prod _ (hi_jk j hj k hk)).symm
    rw [hL, hR]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only
    rw [hZ_dx q, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hZc_dx j hj q, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hfar1_lin : (multiOpFar ϱ d P 1 (fun _ => Z) a).2 =
      ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
        -(∫ x' in (-π)..π, ∫ y' in P.E,
          P.p y' * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) (x', y')) *
            (Kfar ϱ d (a.1 - x', a.2 - y')).2) := by
    have hZ_c0 : ContDiffOn ℝ 0 Z (univ ×ˢ P.E) := hSmall.bound1.1.of_le (by simp)
    rw [multiOpFar_one_snd_eq ϱ hd hd' hP hZ_c0 a]
    obtain ⟨hK_cd, _⟩ := Kfar_contDiff_and_bound ϱ hd hd'
    have hmode_int : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j,
        (∀ x' ∈ Icc (-π) π, IntegrableOn (fun y' =>
          P.p y' * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) (x', y')) *
            (Kfar ϱ d (a.1 - x', a.2 - y')).2) P.E) ∧
        IntervalIntegrable (fun x' => ∫ y' in P.E,
          P.p y' * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) (x', y')) *
            (Kfar ϱ d (a.1 - x', a.2 - y')).2) volume (-π) π := fun j hj k hk => by
      have hm_c : ContinuousOn (fun q : ℝ × ℝ => modeFun k (A j k) (B j k) q) (Icc (-π) π ×ˢ P.E) := by
        unfold modeFun
        exact (((Real.continuous_cos.comp (continuous_const.mul continuous_fst)).continuousOn).mul
          ((hA_cd j hj k hk).continuousOn.comp continuous_snd.continuousOn
            (fun (_ : ℝ × ℝ) (hq : _ ∈ Icc (-π) π ×ˢ P.E) => hq.2))).neg.add
          (((Real.continuous_sin.comp (continuous_const.mul continuous_fst)).continuousOn).mul
            ((hB_cd j hj k hk).continuousOn.comp continuous_snd.continuousOn
              (fun (_ : ℝ × ℝ) (hq : _ ∈ Icc (-π) π ×ˢ P.E) => hq.2)))
      have hFc : ContinuousOn (fun q : ℝ × ℝ =>
          P.p q.2 * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) q) *
            (Kfar ϱ d (a.1 - q.1, a.2 - q.2)).2) (Icc (-π) π ×ˢ P.E) :=
        ((hpc.comp continuous_snd.continuousOn (fun (_ : ℝ × ℝ) (hq : _ ∈ Icc (-π) π ×ˢ P.E) => hq.2)).mul
          (continuousOn_const.sub hm_c)).mul
          ((continuous_snd.comp hK_cd.continuous).comp_continuousOn
            ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd)))
      exact torus_compact_int_of_cont hP (F := fun q : ℝ × ℝ =>
        P.p q.2 * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) q) *
          (Kfar ϱ d (a.1 - q.1, a.2 - q.2)).2) hFc
    have hneg_sum : ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
          -(∫ x' in (-π)..π, ∫ y' in P.E,
            P.p y' * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) (x', y')) *
              (Kfar ϱ d (a.1 - x', a.2 - y')).2) =
        -(∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
          ∫ x' in (-π)..π, ∫ y' in P.E,
            P.p y' * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) (x', y')) *
              (Kfar ϱ d (a.1 - x', a.2 - y')).2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_neg, ← Finset.sum_neg_distrib]
    rw [hneg_sum]
    refine congrArg Neg.neg ?_
    have hR : ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
          ∫ x' in (-π)..π, ∫ y' in P.E,
            P.p y' * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) (x', y')) *
              (Kfar ϱ d (a.1 - x', a.2 - y')).2 =
        ∫ x' in (-π)..π, ∫ y' in P.E,
          ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
            P.p y' * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) (x', y')) *
              (Kfar ϱ d (a.1 - x', a.2 - y')).2 := by
      have hstep_x : ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
            ∫ x' in (-π)..π, ∫ y' in P.E,
              P.p y' * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) (x', y')) *
                (Kfar ϱ d (a.1 - x', a.2 - y')).2 =
          ∫ x' in (-π)..π, ∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j,
            ∫ y' in P.E, P.p y' * (modeFun k (A j k) (B j k) a - modeFun k (A j k) (B j k) (x', y')) *
              (Kfar ϱ d (a.1 - x', a.2 - y')).2 := by
        rw [intervalIntegral.integral_of_le hpi_le,
          integral_finset_sum' (Finset.Icc 1 n) _ fun j hj =>
            (integrable_finset_sum' (idx j) _ fun k hk => (hmode_int j hj k hk).2.1).const_mul (r ^ j)]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [MeasureTheory.integral_const_mul,
          integral_finset_sum' (idx j) _ fun k hk => (hmode_int j hj k hk).2.1]
        congr 1; refine Finset.sum_congr rfl fun k _ => intervalIntegral.integral_of_le hpi_le
      rw [hstep_x, intervalIntegral.integral_of_le hpi_le, intervalIntegral.integral_of_le hpi_le]
      refine setIntegral_congr_fun measurableSet_Ioc fun x' hx' => ?_
      have hx'_cc : x' ∈ Icc (-π) π := Ioc_subset_Icc_self hx'
      rw [integral_finset_sum' (Finset.Icc 1 n) _ fun j hj =>
        (integrable_finset_sum' (idx j) _ fun k hk => (hmode_int j hj k hk).1 x' hx'_cc).const_mul (r ^ j)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [MeasureTheory.integral_const_mul,
        integral_finset_sum' (idx j) _ fun k hk => (hmode_int j hj k hk).1 x' hx'_cc]
    rw [hR]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    refine setIntegral_congr_fun hmeasE fun y' _ => ?_
    dsimp only [Z]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hZc_eq j hj, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hTcut0_lin, hfar1_lin, hZ_dx a, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hZc_dx j hj a, ← mul_add, mul_left_comm (torusU P a.2), ← mul_sub, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine congrArg (r ^ j * ·) (Finset.sum_congr rfl fun k hk => ?_)
  have hmv := torus_mode_vel ϱ hd hd' hP hd_hi (hk_pos j hj k hk)
    (hA_odd j hj k hk) (hB_even j hj k hk) (hA_cd j hj k hk) (hB_cd j hj k hk) ha
  linarith

/-- Exact order-`n` Taylor expansion of `graphRHS 1 0 0 u Z` on the square torus, for ANY
`u` satisfying `IsSQGVelocity (graphScalarT P Z) u`! -/
theorem graphRHS_torus_taylor_eq (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) (hd_hi : d ≤ (π - P.hi) / 4)
    {n : ℕ} (hn : 1 ≤ n) (r : ℝ)
    (Zc : ℕ → ℝ × ℝ → ℝ) (MZ : ℕ → ℝ)
    (idx : ℕ → Finset ℕ) (A B : ℕ → ℕ → ℝ → ℝ)
    (hZc_eq : ∀ j ∈ Finset.Icc 1 n, Zc j = fun q => ∑ k ∈ idx j, modeFun k (A j k) (B j k) q)
    (hk_pos : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, 1 ≤ k)
    (hA_odd : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ∀ y ∈ P.E, A j k (-y) = -A j k y)
    (hB_even : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ∀ y ∈ P.E, B j k (-y) = B j k y)
    (hA_cd : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ContDiffOn ℝ 1 (A j k) P.E)
    (hB_cd : ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ idx j, ContDiffOn ℝ 1 (B j k) P.E)
    (hZc_sm : ∀ j ∈ Finset.Icc 1 n, SmoothBdd P (Zc j))
    (hMZ : ∀ j ∈ Finset.Icc 1 n, 0 ≤ MZ j)
    (hZc_cm : ∀ j ∈ Finset.Icc 1 n, CmLe P 1 (Zc j) (MZ j))
    {M0 M1 : ℝ}
    (hSmall : SmallZ P 1 M0 M1 (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q))
    (hM0_d : M0 ≤ d / 20)
    {u : ℝ × ℝ → ℝ × ℝ}
    (hu : IsSQGVelocity (graphScalarT P (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q)) u) :
    let Z : ℝ × ℝ → ℝ := fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q
    ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      graphRHS 1 0 (fun _ => 0) u Z a =
        (∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j, torusModeOp P k (A j k) (B j k) a) +
        (∑ J ∈ Finset.Icc 2 n, r ^ J * torusForcing ϱ d P Zc J a) +
        torusPolyTail ϱ d P n Zc r a +
        torusRemTerm ϱ d P n Z a := by
  intro Z a ha
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hmeasE : MeasurableSet P.E := measurableSet_E hlo
  set μE : Measure ℝ := volume.restrict P.E
  have hZ_per : PerX 1 Z := fun q => by
    dsimp only [Z]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hZc_eq j hj]
    refine congrArg (r ^ j * ·) (Finset.sum_congr rfl fun k _ => perX_one_modeFun k (A j k) (B j k) q)
  have hZ_sm : SmoothBdd P Z := fun m => by
    have hex : ∀ j ∈ Finset.Icc 1 n, ∃ M, CmLe P m (Zc j) M := fun j hj => hZc_sm j hj m
    choose Mj hMj using fun j : {j // j ∈ Finset.Icc 1 n} => hex j.1 j.2
    refine ⟨∑ j ∈ Finset.Icc 1 n, |r ^ j| * (if hj : j ∈ Finset.Icc 1 n then Mj ⟨j, hj⟩ else 0), ?_⟩
    exact CmLe_sum hlo hlt (Finset.Icc 1 n) (fun j q => r ^ j * Zc j q) _ fun j hj => by
      simp only [hj, ↓reduceDIte]
      exact CmLe_const_mul hlo hlt (r ^ j) (hMj ⟨j, hj⟩)
  have hZx_cm : CmLe P 0 (fun q => deriv (fun x => Z (x, q.2)) q.1) M1 :=
    CmLe_deriv_x hlo hlt hSmall.bound1
  have hZx_meas : AEStronglyMeasurable (fun q => deriv (fun x => Z (x, q.2)) q.1) (volume.prod μE) :=
    (hZx_cm.1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
      (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
  have hZx_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |deriv (fun x => Z (x, q.2)) q.1| ≤ M1 := fun q hq => by
    have := hZx_cm.2 0 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
  have h1_meas : AEStronglyMeasurable (fun _ : ℝ × ℝ => (1 : ℝ)) (volume.prod μE) := aestronglyMeasurable_const
  have h1_bdd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → |(1 : ℝ)| ≤ 1 := fun _ _ => by simp
  have hrhs_split := graphRHS_torus_split ϱ hd hd' hP hd_hi hn hZ_sm hZ_per hSmall hM0_d hu ha
  have hlin_part := torus_lin_part_eq ϱ hd hd' hP hd_hi r Zc idx A B hZc_eq hk_pos hA_odd hB_even hA_cd hB_cd hSmall ha
  have hZ_dx : ∀ q : ℝ × ℝ, q.2 ∈ P.E → deriv (fun x => Z (x, q.2)) q.1 =
      ∑ j ∈ Finset.Icc 1 n, r ^ j * deriv (fun x => Zc j (x, q.2)) q.1 := fun q hq => by
    have hdiff : ∀ j ∈ Finset.Icc 1 n, DifferentiableAt ℝ (fun x => Zc j (x, q.2)) q.1 := fun j hj => by
      have hfd := ((hZc_cm j hj).1.differentiableOn (by simp)) q ⟨trivial, hq⟩
      have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) (1, 0) univ q.1 :=
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).hasDerivWithinAt
      have hcomp := hfd.hasFDerivWithinAt.comp_hasDerivWithinAt q.1 hline
        (fun x _ => (⟨trivial, hq⟩ : (x, q.2) ∈ (univ : Set ℝ) ×ˢ P.E))
      rw [hasDerivWithinAt_univ] at hcomp; exact hcomp.differentiableAt
    exact (HasDerivAt.fun_sum fun j hj => (hdiff j hj).hasDerivAt.const_mul (r ^ j)).deriv
  -- Step 5: Multilinear expansion of the `p ∈ Icc 1 n` and `p ∈ Icc 2 n` nonlinear sums!
  have hZc_dx_cm : ∀ k ∈ Finset.Icc 1 n, CmLe P 0 (fun q => deriv (fun x => Zc k (x, q.2)) q.1) (MZ k) :=
    fun k hk => CmLe_deriv_x hlo hlt (hZc_cm k hk)
  have hmulti1_eq : ∀ p ∈ Finset.Icc 1 n,
      multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a -
        (multiOpCut ϱ d P p (fun _ => Z) (fun _ => 1) a + (multiOpFar ϱ d P p (fun _ => Z) a).1) *
          deriv (fun x => Z (x, a.2)) a.1 =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n), ∑ k ∈ Finset.Icc 1 n,
        r ^ ((∑ i : Fin p, α i) + k) *
          (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
            (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun _ => 1) a +
              (multiOpFar ϱ d P p (fun i => Zc (α i)) a).1) *
              deriv (fun x => Zc k (x, a.2)) a.1) := fun p hp => by
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    -- Expand `multiOpCut p Z (∂_x Z)` by linearity in `∂_x Z = ∑ r^k ∂_x (Zc k)` then `multiOpCut_sum`!
    have hm1 : multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n), ∑ k ∈ Finset.Icc 1 n,
          r ^ ((∑ i : Fin p, α i) + k) *
            multiOpCut ϱ d P p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a := by
      have hi_Z := integrable_multiOpCut_prod ϱ hd hP hp1 (fun _ => hSmall.M1_nonneg) hSmall.M1_nonneg
        (fun _ => hSmall.bound1) hZx_meas hZx_bdd ha
      have hk_meas : ∀ k ∈ Finset.Icc 1 n,
          AEStronglyMeasurable (fun q => deriv (fun x => Zc k (x, q.2)) q.1) (volume.prod μE) := fun k hk =>
        ((hZc_dx_cm k hk).1.continuousOn.aestronglyMeasurable (MeasurableSet.univ.prod hmeasE)).mono_measure
          (by rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict])
      have hk_bdd : ∀ k ∈ Finset.Icc 1 n, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
          |deriv (fun x => Zc k (x, q.2)) q.1| ≤ MZ k := fun k hk q hq => by
        have := (hZc_dx_cm k hk).2 0 le_rfl q ⟨trivial, hq⟩
        rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      have hi_k : ∀ k ∈ Finset.Icc 1 n, Integrable (fun q : ℝ × ℝ =>
          ktKer ϱ d p (a.1 - q.1) (a.2 - q.2) * (∏ _i : Fin p, (Z a - Z q)) *
            (P.p q.2 * deriv (fun x => Zc k (x, q.2)) q.1)) (volume.prod μE) := fun k hk =>
        integrable_multiOpCut_prod ϱ hd hP hp1 (fun _ => hSmall.M1_nonneg) (hMZ k hk)
          (fun _ => hSmall.bound1) (hk_meas k hk) (hk_bdd k hk) ha
      have hlin_h : multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a =
          ∑ k ∈ Finset.Icc 1 n, r ^ k *
            multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a := by
        have hL : multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a =
            ∫ q : ℝ × ℝ, ktKer ϱ d p (a.1 - q.1) (a.2 - q.2) * (∏ _i : Fin p, (Z a - Z q)) *
              (P.p q.2 * deriv (fun x => Z (x, q.2)) q.1) ∂(volume.prod μE) :=
          (MeasureTheory.integral_prod _ hi_Z).symm
        have hR : ∑ k ∈ Finset.Icc 1 n, r ^ k *
              multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a =
            ∫ q : ℝ × ℝ, ∑ k ∈ Finset.Icc 1 n, r ^ k *
              (ktKer ϱ d p (a.1 - q.1) (a.2 - q.2) * (∏ _i : Fin p, (Z a - Z q)) *
                (P.p q.2 * deriv (fun x => Zc k (x, q.2)) q.1)) ∂(volume.prod μE) := by
          rw [integral_finset_sum' _ _ fun k hk => (hi_k k hk).const_mul (r ^ k)]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [MeasureTheory.integral_const_mul]
          congr 1; exact (MeasureTheory.integral_prod _ (hi_k k hk)).symm
        rw [hL, hR]
        refine MeasureTheory.integral_congr_ae ?_
        have hE_ae : ∀ᵐ q : ℝ × ℝ ∂(volume.prod μE), q.2 ∈ P.E := by
          have h1' : ∀ᵐ y : ℝ ∂μE, y ∈ P.E := ae_restrict_mem hmeasE
          have h2' : μE P.Eᶜ = 0 := by rwa [ae_iff] at h1'
          rw [ae_iff]; have hsub : {q : ℝ × ℝ | ¬q.2 ∈ P.E} = univ ×ˢ P.Eᶜ := by ext q; simp
          rw [hsub, Measure.prod_prod, h2', mul_zero]
        filter_upwards [hE_ae] with q hqE
        rw [hZ_dx q hqE, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hlin_h]
      have hstep : ∑ k ∈ Finset.Icc 1 n, r ^ k *
            multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a =
          ∑ k ∈ Finset.Icc 1 n, ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
            r ^ ((∑ i : Fin p, α i) + k) *
              multiOpCut ϱ d P p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [multiOpCut_sum ϱ hd hP hp1 r Zc MZ hMZ hZc_cm (hMZ k hk) (hk_meas k hk) (hk_bdd k hk) ha,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => by rw [pow_add]; ring
      rw [hstep, Finset.sum_comm]
    have hm2 : multiOpCut ϱ d P p (fun _ => Z) (fun _ => 1) a =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
          r ^ (∑ i : Fin p, α i) * multiOpCut ϱ d P p (fun i => Zc (α i)) (fun _ => 1) a :=
      multiOpCut_sum ϱ hd hP hp1 r Zc MZ hMZ hZc_cm zero_le_one h1_meas h1_bdd ha
    have hm3 : (multiOpFar ϱ d P p (fun _ => Z) a).1 =
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
          r ^ (∑ i : Fin p, α i) * (multiOpFar ϱ d P p (fun i => Zc (α i)) a).1 := by
      have h := congrArg Prod.fst (multiOpFar_sum ϱ hd hd' hP (p := p) r Zc MZ hZc_cm a)
      simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using h
    rw [hm1, hm2, hm3, hZ_dx a ha, ← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
  have hmulti2_eq : ∀ p ∈ Finset.Icc 2 n,
      (multiOpFar ϱ d P p (fun _ => Z) a).2 =
      ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) * (multiOpFar ϱ d P p (fun i => Zc (α i)) a).2 := fun p _ => by
    have h := congrArg Prod.snd (multiOpFar_sum ϱ hd hd' hP (p := p) r Zc MZ hZc_cm a)
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using h
  -- Step 6: Combine everything using `sum_regroup_degree` and `sum_regroup_degree_far`!
  rw [hrhs_split, hlin_part]
  have hsum1 : ∑ p ∈ Finset.Icc 1 n,
        (multiOpCut ϱ d P p (fun _ => Z) (fun q => deriv (fun x => Z (x, q.2)) q.1) a -
          (multiOpCut ϱ d P p (fun _ => Z) (fun _ => 1) a + (multiOpFar ϱ d P p (fun _ => Z) a).1) *
            deriv (fun x => Z (x, a.2)) a.1) =
      ∑ p ∈ Finset.Icc 1 n, ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n), ∑ k ∈ Finset.Icc 1 n,
        r ^ ((∑ i : Fin p, α i) + k) *
          (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
            (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun _ => 1) a +
              (multiOpFar ϱ d P p (fun i => Zc (α i)) a).1) *
              deriv (fun x => Zc k (x, a.2)) a.1) :=
    Finset.sum_congr rfl fun p hp => hmulti1_eq p hp
  have hsum2 : ∑ p ∈ Finset.Icc 2 n, (multiOpFar ϱ d P p (fun _ => Z) a).2 =
      ∑ p ∈ Finset.Icc 2 n, ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        r ^ (∑ i : Fin p, α i) * (multiOpFar ϱ d P p (fun i => Zc (α i)) a).2 :=
    Finset.sum_congr rfl fun p hp => hmulti2_eq p hp
  rw [hsum1, hsum2, sum_regroup_degree r, sum_regroup_degree_far r]
  let F1 : ℝ := ∑ J ∈ Finset.Icc 2 n, r ^ J *
    ∑ p ∈ Finset.Icc 1 (J - 1), ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      ∑ k ∈ Finset.Icc 1 (J - 1), if (∑ i : Fin p, α i) + k = J then
        multiOpCut ϱ d P p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
          (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun _ => 1) a +
            (multiOpFar ϱ d P p (fun i => Zc (α i)) a).1) *
            deriv (fun x => Zc k (x, a.2)) a.1 else 0
  let F2 : ℝ := ∑ J ∈ Finset.Icc 2 n, r ^ J *
    ∑ p ∈ Finset.Icc 2 J, ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      if (∑ i : Fin p, α i) = J then (multiOpFar ϱ d P p (fun i => Zc (α i)) a).2 else 0
  let P1 : ℝ := ∑ p ∈ Finset.Icc 1 n, ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
    ∑ k ∈ Finset.Icc 1 n, if n < (∑ i : Fin p, α i) + k then
      r ^ ((∑ i : Fin p, α i) + k) *
        (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun q => deriv (fun x => Zc k (x, q.2)) q.1) a -
          (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun _ => 1) a +
            (multiOpFar ϱ d P p (fun i => Zc (α i)) a).1) *
            deriv (fun x => Zc k (x, a.2)) a.1) else 0
  let P2 : ℝ := ∑ p ∈ Finset.Icc 2 n, ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
    if n < (∑ i : Fin p, α i) then r ^ (∑ i : Fin p, α i) * (multiOpFar ϱ d P p (fun i => Zc (α i)) a).2 else 0
  have hadd_J : F1 + F2 = ∑ J ∈ Finset.Icc 2 n, r ^ J * torusForcing ϱ d P Zc J a := by
    dsimp only [F1, F2, torusForcing]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => by ring
  have htail_eq : P1 + P2 = torusPolyTail ϱ d P n Zc r a := rfl
  change ((∑ j ∈ Finset.Icc 1 n, r ^ j * ∑ k ∈ idx j, torusModeOp P k (A j k) (B j k) a) + (F1 + P1) + (F2 + P2) +
      torusRemTerm ϱ d P n Z a) = _
  rw [← hadd_J, ← htail_eq]; ring

/-- Symmetries and Fourier projection property of `torusForcing` at degree `J ≥ 2`. -/
lemma torusForcing_symm (ϱ : GevreyBump) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 4)
    {P : Profile} (hP : P.IsTorus) {J : ℕ} (hJ : 2 ≤ J)
    {Zc : ℕ → ℝ × ℝ → ℝ} {MZ : ℕ → ℝ}
    (hMZ : ∀ j, 1 ≤ j → j < J → 0 ≤ MZ j)
    (hZc_cm : ∀ j, 1 ≤ j → j < J → CmLe P 1 (Zc j) (MZ j))
    (hZc_odd : ∀ j, 1 ≤ j → j < J → OddGraph (Zc j))
    (hZc_per : ∀ j, 1 ≤ j → j < J → PerX 1 (Zc j))
    (hZc_half : ∀ j, 1 ≤ j → j < J → ∀ q : ℝ × ℝ, Zc j (q.1 + π, q.2) = (-1 : ℝ) ^ j * Zc j q)
    (hZc_tp : ∀ j, 1 ≤ j → j < J → IsTrigPolyX j (Zc j)) :
    OddGraph (torusForcing ϱ d P Zc J) ∧
    PerX 1 (torusForcing ϱ d P Zc J) ∧
    (∀ q : ℝ × ℝ, torusForcing ϱ d P Zc J (q.1 + π, q.2) = (-1 : ℝ) ^ J * torusForcing ϱ d P Zc J q) ∧
    (∀ a : ℝ × ℝ, a.2 ∈ P.E →
      torusForcing ϱ d P Zc J a = fourierProj J (torusForcing ϱ d P Zc J) a) := by
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  have hderiv_even : ∀ j, 1 ≤ j → j < J → ∀ q : ℝ × ℝ,
      deriv (fun x => Zc j (x, (-q).2)) (-q).1 = deriv (fun x => Zc j (x, q.2)) q.1 := fun j hj1 hjJ q => by
    have hneg_fn : (fun x : ℝ => Zc j (x, -q.2)) = fun x => -Zc j (-x, q.2) := funext fun x => by
      have h1 := hZc_odd j hj1 hjJ (-x, q.2)
      simp only [Prod.neg_mk, neg_neg] at h1; exact h1
    have h1 : deriv (fun x : ℝ => Zc j (x, -q.2)) (-q.1) = deriv (-(fun x => Zc j (-x, q.2))) (-q.1) :=
      congrArg (fun f => deriv f (-q.1)) hneg_fn
    rw [Prod.snd_neg, Prod.fst_neg, h1, deriv.neg, deriv_comp_neg (f := fun x => Zc j (x, q.2))]
    simp
  have hderiv_per : ∀ j, 1 ≤ j → j < J → PerX 1 (fun q => deriv (fun x => Zc j (x, q.2)) q.1) := fun j hj1 hjJ q => by
    have hshift : (fun x : ℝ => Zc j (x + 2 * π * 1, q.2)) = fun x => Zc j (x, q.2) :=
      funext fun x => hZc_per j hj1 hjJ (x, q.2)
    have h1 := congrArg (fun f => deriv f q.1) hshift
    rw [deriv_comp_add_const (f := fun x => Zc j (x, q.2)) (2 * π * 1)] at h1
    exact h1
  have hderiv_half : ∀ j, 1 ≤ j → j < J → ∀ q : ℝ × ℝ,
      deriv (fun x => Zc j (x, q.2)) (q.1 + π) = (-1 : ℝ) ^ j * deriv (fun x => Zc j (x, q.2)) q.1 := fun j hj1 hjJ q => by
    have hshift : (fun x : ℝ => Zc j (x + π, q.2)) = fun x => (-1 : ℝ) ^ j * Zc j (x, q.2) :=
      funext fun x => hZc_half j hj1 hjJ (x, q.2)
    have h1 := congrArg (fun f => deriv f q.1) hshift
    rw [deriv_comp_add_const (f := fun x => Zc j (x, q.2)) π, deriv_const_mul_field] at h1
    exact h1
  have h1_cm : CmLe P 0 (fun _ : ℝ × ℝ => (1 : ℝ)) 1 :=
    ⟨contDiffOn_const, fun i hi _ _ => by rcases Nat.le_zero.mp hi with rfl; simp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- OddGraph
    intro a
    unfold torusForcing
    rw [neg_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
        have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
      have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
      split_ifs
      · have hm1 := oddGraph_multiOpCut ϱ hd hP.φ_even
          (fun i => hZc_odd (α i) (hαi i).1 (hαi i).2)
          (h := fun q => deriv (fun x => Zc k (x, q.2)) q.1) (hderiv_even k hk'.1 hk'.2) a
        have hm2 := oddGraph_multiOpCut ϱ hd hP.φ_even
          (fun i => hZc_odd (α i) (hαi i).1 (hαi i).2) (h := fun _ => (1 : ℝ)) (fun _ => rfl) a
        have hm3 := congrArg Prod.fst (neg_multiOpFar ϱ hd hd' hP.φ_even
          (fun i => hZc_odd (α i) (hαi i).1 (hαi i).2) a)
        simp only [Prod.fst_neg] at hm3
        have hd_a := hderiv_even k hk'.1 hk'.2 a
        rw [hm1, hm2, hm3, hd_a]; ring
      · simp
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
        have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
      split_ifs
      · have hm := congrArg Prod.snd (neg_multiOpFar ϱ hd hd' hP.φ_even
          (fun i => hZc_odd (α i) (hαi i).1 (hαi i).2) a)
        simpa only [Prod.snd_neg] using hm
      · simp
  · -- PerX 1
    intro a
    unfold torusForcing
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun k hk => ?_
      have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
        have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
      have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
      split_ifs
      · have hm1 := perX_one_multiOpCut ϱ (d := d) (P := P)
          (fun i => hZc_per (α i) (hαi i).1 (hαi i).2) (hderiv_per k hk'.1 hk'.2) a
        have hm2 := perX_one_multiOpCut ϱ (d := d) (P := P)
          (fun i => hZc_per (α i) (hαi i).1 (hαi i).2) (h := fun _ => (1 : ℝ)) (fun _ => rfl) a
        have hm3 := congrArg Prod.fst (perX_one_multiOpFar ϱ (d := d) (P := P)
          (fun i => hZc_per (α i) (hαi i).1 (hαi i).2) a)
        have hd_a := hderiv_per k hk'.1 hk'.2 a
        dsimp only at hd_a
        rw [hm1, hm2, hm3, hd_a]
      · rfl
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α hα => ?_
      have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
        have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
      split_ifs
      · exact congrArg Prod.snd (perX_one_multiOpFar ϱ (d := d) (P := P)
          (fun i => hZc_per (α i) (hαi i).1 (hαi i).2) a)
      · rfl
  · -- Half-period shift
    intro a
    unfold torusForcing
    rw [mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
        have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
      have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
      split_ifs with hdeg
      · have hm1 := half_shift_multiOpCut ϱ (d := d) (P := P)
          (fun i => hZc_half (α i) (hαi i).1 (hαi i).2)
          (h := fun q => deriv (fun x => Zc k (x, q.2)) q.1) (hderiv_half k hk'.1 hk'.2) a
        have hm2 := half_shift_multiOpCut ϱ (d := d) (P := P) (k := 0)
          (fun i => hZc_half (α i) (hαi i).1 (hαi i).2) (h := fun _ => (1 : ℝ)) (fun _ => by simp) a
        have hm3 := congrArg Prod.fst (half_shift_multiOpFar ϱ (d := d) (P := P)
          (fun i => hZc_per (α i) (hαi i).1 (hαi i).2) (fun i => hZc_half (α i) (hαi i).1 (hαi i).2) a)
        simp only [Prod.smul_fst, smul_eq_mul] at hm3
        have hd_a := hderiv_half k hk'.1 hk'.2 a
        rw [hm1, hm2, hm3, hd_a, hdeg, add_zero, ← hdeg, pow_add]; ring
      · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
        have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
      split_ifs with hdeg
      · have hm := congrArg Prod.snd (half_shift_multiOpFar ϱ (d := d) (P := P)
          (fun i => hZc_per (α i) (hαi i).1 (hαi i).2) (fun i => hZc_half (α i) (hαi i).1 (hαi i).2) a)
        simp only [Prod.smul_snd, smul_eq_mul, hdeg] at hm
        exact hm
      · ring
  · -- `torusForcing = fourierProj J torusForcing` on `P.E`
    intro a ha
    let G : ℝ × ℝ → ℝ := fun q =>
      (∑ p ∈ Finset.Icc 1 (J - 1),
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
          ∑ k ∈ Finset.Icc 1 (J - 1),
            if (∑ i : Fin p, α i) + k = J then
              fourierProj J (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun q' => deriv (fun x => Zc k (x, q'.2)) q'.1)) q -
                (fourierProj (∑ i : Fin p, α i) (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun _ => 1)) q +
                  fourierProj (∑ i : Fin p, α i) (fun q' => (multiOpFar ϱ d P p (fun i => Zc (α i)) q').1) q) *
                  deriv (fun x => Zc k (x, q.2)) q.1
            else 0) +
      (∑ p ∈ Finset.Icc 2 J,
        ∑ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
          if (∑ i : Fin p, α i) = J then
            fourierProj J (fun q' => (multiOpFar ϱ d P p (fun i => Zc (α i)) q').2) q
          else 0)
    have hG_tp : IsTrigPolyX J G := by
      refine IsTrigPolyX.add ?_ ?_
      · refine IsTrigPolyX.sum _ _ _ fun p _ => IsTrigPolyX.sum _ _ _ fun α _ => IsTrigPolyX.sum _ _ _ fun k hk => ?_
        have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
        split_ifs with hdeg
        · refine (fourierProj_isTrigPolyX J _).sub ?_
          have hadd := (fourierProj_isTrigPolyX (∑ i : Fin p, α i)
              (multiOpCut ϱ d P p (fun i => Zc (α i)) (fun _ => 1))).add
            (fourierProj_isTrigPolyX (∑ i : Fin p, α i)
              (fun q' => (multiOpFar ϱ d P p (fun i => Zc (α i)) q').1))
          have hmul := hadd.mul (hZc_tp k hk'.1 hk'.2).deriv_x
          rwa [hdeg] at hmul
        · exact IsTrigPolyX.zero J
      · refine IsTrigPolyX.sum _ _ _ fun p _ => IsTrigPolyX.sum _ _ _ fun α _ => ?_
        split_ifs
        · exact fourierProj_isTrigPolyX J _
        · exact IsTrigPolyX.zero J
    have hG_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → torusForcing ϱ d P Zc J q = G q := fun q hq => by
      unfold torusForcing
      dsimp only [G]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun k hk => ?_
        have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
          have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
        have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
        split_ifs with hdeg
        · have hm1 := multiOpCut_eq_fourierProj ϱ hd hP hp1
            (fun i => hMZ (α i) (hαi i).1 (hαi i).2) (hMZ k hk'.1 hk'.2)
            (fun i => hZc_cm (α i) (hαi i).1 (hαi i).2) (CmLe_deriv_x hlo hlt (hZc_cm k hk'.1 hk'.2))
            (fun i => hZc_tp (α i) (hαi i).1 (hαi i).2) (hZc_tp k hk'.1 hk'.2).deriv_x hq
          rw [hdeg] at hm1
          have hm2 := multiOpCut_eq_fourierProj ϱ hd hP hp1
            (fun i => hMZ (α i) (hαi i).1 (hαi i).2) zero_le_one
            (fun i => hZc_cm (α i) (hαi i).1 (hαi i).2) h1_cm
            (fun i => hZc_tp (α i) (hαi i).1 (hαi i).2) (IsTrigPolyX.const_y (fun _ => 1)) hq
          rw [add_zero] at hm2
          have hm3 := multiOpFar_eq_fourierProj ϱ hd hd' hP
            (fun i => CmLe_of_le (Nat.zero_le 1) (hZc_cm (α i) (hαi i).1 (hαi i).2))
            (fun i => hZc_tp (α i) (hαi i).1 (hαi i).2) (ContinuousLinearMap.fst ℝ ℝ ℝ) hq
          simp only [ContinuousLinearMap.coe_fst'] at hm3
          rw [hm1, hm2, hm3]
        · rfl
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α hα => ?_
        have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
          have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
        split_ifs with hdeg
        · have hm := multiOpFar_eq_fourierProj ϱ hd hd' hP
            (fun i => CmLe_of_le (Nat.zero_le 1) (hZc_cm (α i) (hαi i).1 (hαi i).2))
            (fun i => hZc_tp (α i) (hαi i).1 (hαi i).2) (ContinuousLinearMap.snd ℝ ℝ ℝ) hq
          simp only [ContinuousLinearMap.coe_snd'] at hm
          rwa [hdeg] at hm
        · rfl
    have hproj_eq : fourierProj J (torusForcing ϱ d P Zc J) a = fourierProj J G a := by
      unfold fourierProj fourierCosCoeff fourierSinCoeff
      refine Finset.sum_congr rfl fun k _ => ?_
      have hc : ∫ x in (0 : ℝ)..(2 * π), torusForcing ϱ d P Zc J (x, a.2) * cos ((k : ℝ) * x) =
          ∫ x in (0 : ℝ)..(2 * π), G (x, a.2) * cos ((k : ℝ) * x) :=
        intervalIntegral.integral_congr fun x _ => by rw [hG_eq (x, a.2) ha]
      have hs : ∫ x in (0 : ℝ)..(2 * π), torusForcing ϱ d P Zc J (x, a.2) * sin ((k : ℝ) * x) =
          ∫ x in (0 : ℝ)..(2 * π), G (x, a.2) * sin ((k : ℝ) * x) :=
        intervalIntegral.integral_congr fun x _ => by rw [hG_eq (x, a.2) ha]
      rw [hc, hs]
    rw [hG_eq a ha, hproj_eq, IsTrigPolyX_eq_fourierProj hG_tp a]

/-- Uniform `CmLe` bound on `torusForcing` across `SquareFam a c C μ₀ fam`, with exact
`(L^12)^(2 * ((J - 2) / 2))` exponent. -/
theorem torusForcing_CmLe (ϱ : GevreyBump) {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (J m : ℕ) (hJ : 2 ≤ J) :
    ∃ Cf : ℝ, 0 < Cf ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ {L B : ℝ}, 1 ≤ L → 0 ≤ B →
        ∀ {Zc : ℕ → ℝ × ℝ → ℝ},
          (∀ j, 1 ≤ j → j < J →
            CmLe (fam μ) (m + 1) (Zc j) (B * (L ^ 12) ^ (2 * ((j - 1) / 2)))) →
          CmLe (fam μ) m (torusForcing ϱ (dT a) (fam μ) Zc J)
            (Cf * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by
  set d : ℝ := dT a
  have hCcut_ex : ∀ p : ℕ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ (fs : Fin p → ℝ × ℝ → ℝ) (Mfs : Fin p → ℝ) (h : ℝ × ℝ → ℝ) (Mh : ℝ),
        (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
        (∀ i, CmLe (fam μ) (m + 1) (fs i) (Mfs i)) → CmLe (fam μ) m h Mh →
        CmLe (fam μ) m (multiOpCut ϱ d (fam μ) p fs h) (Cp * (∏ i, Mfs i) * Mh) := fun p hp =>
    CmLe_multiOpCut_unif ϱ hF hp m
  choose Ccut hCcut_pos hCcut using fun p : {p : ℕ // 1 ≤ p} => hCcut_ex p.1 p.2
  have hCfar_ex : ∀ p : ℕ, ∃ Cp : ℝ, 0 < Cp ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ (fs : Fin p → ℝ × ℝ → ℝ) (Mfs : Fin p → ℝ),
        (∀ i, 0 ≤ Mfs i) → (∀ i, CmLe (fam μ) m (fs i) (Mfs i)) →
        CmLe (fam μ) m (fun q => (multiOpFar ϱ d (fam μ) p fs q).1) (Cp * ∏ i, Mfs i) ∧
        CmLe (fam μ) m (fun q => (multiOpFar ϱ d (fam μ) p fs q).2) (Cp * ∏ i, Mfs i) := fun p =>
    CmLe_multiOpFar_unif ϱ hF p m
  choose Cfar hCfar_pos hCfar using hCfar_ex
  set Cmax1 : ℝ := ∑ p ∈ Finset.Icc 1 (J - 1), if hp : 1 ≤ p then Ccut ⟨p, hp⟩ + Cfar p else 0
  have hCmax1_nn : 0 ≤ Cmax1 := Finset.sum_nonneg fun p _ => by
    split_ifs with hp; linarith [hCcut_pos ⟨p, hp⟩, hCfar_pos p]; exact le_rfl
  set Cmax2 : ℝ := ∑ p ∈ Finset.Icc 2 J, Cfar p
  have hCmax2_nn : 0 ≤ Cmax2 := Finset.sum_nonneg fun p _ => (hCfar_pos p).le
  set N1 : ℝ := ∑ p ∈ Finset.Icc 1 (J - 1),
    ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)), ∑ _k ∈ Finset.Icc 1 (J - 1), (1 : ℝ)
  set N2 : ℝ := ∑ p ∈ Finset.Icc 2 J,
    ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)), (1 : ℝ)
  have hN1_nn : 0 ≤ N1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
  have hN2_nn : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
  set K1 : ℝ := Cmax1 + 2 ^ m * Cmax1 + 1
  set K2 : ℝ := Cmax2 + 1
  set Cf : ℝ := N1 * K1 + N2 * K2 + 1
  refine ⟨Cf, by positivity, fun μ hμ {L B} hL hB {Zc} hZc => ?_⟩
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hlo : 0 < (fam μ).lo := hP.lo_pos
  have hlt : (fam μ).lo < (fam μ).hi := hP.lo_lt_hi
  have hL12_ge1 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ hL
  have h1_cm : CmLe (fam μ) m (fun _ : ℝ × ℝ => (1 : ℝ)) 1 :=
    ⟨contDiffOn_const, fun i _ _ _ => by
      rcases i with _ | i
      · simp
      · rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero i)]; simp⟩
  -- Part 1 bound (`p ∈ Icc 1 (J - 1)`)
  have hterm1 : ∀ p ∈ Finset.Icc 1 (J - 1),
      ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      ∀ k ∈ Finset.Icc 1 (J - 1),
        CmLe (fam μ) m (fun q => if (∑ i : Fin p, α i) + k = J then
            multiOpCut ϱ d (fam μ) p (fun i => Zc (α i)) (fun r => deriv (fun x => Zc k (x, r.2)) r.1) q -
              (multiOpCut ϱ d (fam μ) p (fun i => Zc (α i)) (fun _ => 1) q +
                (multiOpFar ϱ d (fam μ) p (fun i => Zc (α i)) q).1) *
                deriv (fun x => Zc k (x, q.2)) q.1
          else 0) (K1 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by
    intro p hp α hα k hk
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
    have hk' : 1 ≤ k ∧ k < J := by have := Finset.mem_Icc.mp hk; exact ⟨this.1, by omega⟩
    by_cases hdeg : (∑ i : Fin p, α i) + k = J
    · simp only [hdeg, ↓reduceIte]
      let Mfs : Fin p → ℝ := fun i => B * (L ^ 12) ^ (2 * ((α i - 1) / 2))
      set Mk : ℝ := B * (L ^ 12) ^ (2 * ((k - 1) / 2))
      have hMfs_nn : ∀ i, 0 ≤ Mfs i := fun i => by dsimp only [Mfs]; positivity
      have hMk_nn : 0 ≤ Mk := by positivity
      have hprod_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs_nn i
      have hm1 := hCcut ⟨p, hp1⟩ μ hμ _ Mfs _ Mk hMfs_nn hMk_nn
        (fun i => hZc (α i) (hαi i).1 (hαi i).2) (CmLe_deriv_x hlo hlt (hZc k hk'.1 hk'.2))
      have hm2 := hCcut ⟨p, hp1⟩ μ hμ _ Mfs _ 1 hMfs_nn zero_le_one
        (fun i => hZc (α i) (hαi i).1 (hαi i).2) h1_cm
      have hm3 := (hCfar p μ hμ _ Mfs hMfs_nn (fun i => CmLe_of_le (Nat.le_succ m) (hZc (α i) (hαi i).1 (hαi i).2))).1
      have h23 := CmLe_add hlo hlt hm2 hm3
      have h23_mul := CmLe_mul hlo hlt
        (add_nonneg (mul_nonneg (mul_nonneg (hCcut_pos ⟨p, hp1⟩).le hprod_nn) zero_le_one)
          (mul_nonneg (hCfar_pos p).le hprod_nn))
        hMk_nn h23 (CmLe_deriv_x hlo hlt (hZc k hk'.1 hk'.2))
      have hsub := CmLe_sub hlo hlt hm1 h23_mul
      have hexp : (∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2) ≤ 2 * ((J - 2) / 2) := by
        have hsum_fl := WaveInvert.sum_floor_half_le (Finset.univ : Finset (Fin p)) α (fun i _ => (hαi i).1)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum_fl
        rw [← Finset.mul_sum]
        have h2a : 2 * (((∑ i : Fin p, α i) - p) / 2) ≤ (∑ i : Fin p, α i) - p := Nat.mul_div_le _ 2
        have h2k : 2 * ((k - 1) / 2) ≤ k - 1 := Nat.mul_div_le _ 2
        have hsum_ge : p ≤ ∑ i : Fin p, α i := by
          calc p = ∑ _i : Fin p, 1 := by simp
            _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ => (hαi i).1
        omega
      have hprod_eq : (∏ i : Fin p, Mfs i) * Mk =
          B ^ (p + 1) * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)) := by
        dsimp only [Mfs, Mk]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          Finset.prod_pow_eq_pow_sum, pow_succ, pow_add]; ring
      have hp1_le_J : p + 1 ≤ J := by
        have hsum_ge : p ≤ ∑ i : Fin p, α i := by
          calc p = ∑ _i : Fin p, 1 := by simp
            _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ => (hαi i).1
        omega
      have hB_pow : B ^ (p + 1) ≤ (1 + B) ^ J :=
        (pow_le_pow_left₀ hB (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hp1_le_J)
      have hL_pow : (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)) ≤
          (L ^ 12) ^ (2 * ((J - 2) / 2)) := pow_le_pow_right₀ hL12_ge1 hexp
      have hC_le_max : Ccut ⟨p, hp1⟩ + Cfar p ≤ Cmax1 := by
        have h1 := Finset.single_le_sum (f := fun q => if hq : 1 ≤ q then Ccut ⟨q, hq⟩ + Cfar q else 0)
          (fun q _ => by split_ifs with hq; linarith [hCcut_pos ⟨q, hq⟩, hCfar_pos q]; exact le_rfl) hp
        simpa only [hp1, ↓reduceDIte] using h1
      refine CmLe_mono ?_ hsub
      have hrew : Ccut ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * Mk +
          2 ^ m * (Ccut ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * 1 + Cfar p * ∏ i : Fin p, Mfs i) * Mk =
          (Ccut ⟨p, hp1⟩ + 2 ^ m * (Ccut ⟨p, hp1⟩ + Cfar p)) * ((∏ i : Fin p, Mfs i) * Mk) := by ring
      rw [hrew, hprod_eq]
      have hC_le : Ccut ⟨p, hp1⟩ + 2 ^ m * (Ccut ⟨p, hp1⟩ + Cfar p) ≤ K1 := by
        have h1 : Ccut ⟨p, hp1⟩ ≤ Cmax1 := by linarith [hCfar_pos p]
        have h2 : (2 : ℝ) ^ m * (Ccut ⟨p, hp1⟩ + Cfar p) ≤ 2 ^ m * Cmax1 :=
          mul_le_mul_of_nonneg_left hC_le_max (by positivity)
        dsimp only [K1]; linarith
      calc (Ccut ⟨p, hp1⟩ + 2 ^ m * (Ccut ⟨p, hp1⟩ + Cfar p)) *
            (B ^ (p + 1) * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)))
          ≤ K1 * ((1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) :=
            mul_le_mul hC_le (mul_le_mul hB_pow hL_pow (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = K1 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2)) := by ring
    · simp only [hdeg, ↓reduceIte]; exact CmLe_zero m (by positivity)
  -- Part 2 bound (`p ∈ Icc 2 J`)
  have hterm2 : ∀ p ∈ Finset.Icc 2 J,
      ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
        CmLe (fam μ) m (fun q => if (∑ i : Fin p, α i) = J then
            (multiOpFar ϱ d (fam μ) p (fun i => Zc (α i)) q).2 else 0)
          (K2 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by
    intro p hp α hα
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    have hpJ : p ≤ J := (Finset.mem_Icc.mp hp).2
    have hαi : ∀ i : Fin p, 1 ≤ α i ∧ α i < J := fun i => by
      have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα i); exact ⟨this.1, by omega⟩
    by_cases hdeg : (∑ i : Fin p, α i) = J
    · simp only [hdeg, ↓reduceIte]
      let Mfs : Fin p → ℝ := fun i => B * (L ^ 12) ^ (2 * ((α i - 1) / 2))
      have hMfs_nn : ∀ i, 0 ≤ Mfs i := fun i => by dsimp only [Mfs]; positivity
      have hm := (hCfar p μ hμ _ Mfs hMfs_nn (fun i => CmLe_of_le (Nat.le_succ m) (hZc (α i) (hαi i).1 (hαi i).2))).2
      have hexp : ∑ i : Fin p, 2 * ((α i - 1) / 2) ≤ 2 * ((J - 2) / 2) := by
        have hsum_fl := WaveInvert.sum_floor_half_le (Finset.univ : Finset (Fin p)) α (fun i _ => (hαi i).1)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum_fl
        rw [← Finset.mul_sum]
        have h2a : 2 * (((∑ i : Fin p, α i) - p) / 2) ≤ (∑ i : Fin p, α i) - p := Nat.mul_div_le _ 2
        omega
      have hprod_eq : ∏ i : Fin p, Mfs i = B ^ p * (L ^ 12) ^ (∑ i : Fin p, 2 * ((α i - 1) / 2)) := by
        dsimp only [Mfs]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
      have hB_pow : B ^ p ≤ (1 + B) ^ J :=
        (pow_le_pow_left₀ hB (by linarith) _).trans (pow_le_pow_right₀ (by linarith) hpJ)
      have hL_pow : (L ^ 12) ^ (∑ i : Fin p, 2 * ((α i - 1) / 2)) ≤ (L ^ 12) ^ (2 * ((J - 2) / 2)) :=
        pow_le_pow_right₀ hL12_ge1 hexp
      have hC_le : Cfar p ≤ K2 :=
        (Finset.single_le_sum (fun q _ => (hCfar_pos q).le) hp).trans (by dsimp only [K2]; linarith)
      refine CmLe_mono ?_ hm
      rw [hprod_eq]
      calc Cfar p * (B ^ p * (L ^ 12) ^ (∑ i : Fin p, 2 * ((α i - 1) / 2)))
          ≤ K2 * ((1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) :=
            mul_le_mul hC_le (mul_le_mul hB_pow hL_pow (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = K2 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2)) := by ring
    · simp only [hdeg, ↓reduceIte]; exact CmLe_zero m (by positivity)
  have hsum1 := CmLe_sum hlo hlt (Finset.Icc 1 (J - 1)) _ _ fun p hp =>
    CmLe_sum hlo hlt (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1))) _ _ fun α hα =>
      CmLe_sum hlo hlt (Finset.Icc 1 (J - 1)) _ _ fun k hk => hterm1 p hp α hα k hk
  have hsum2 := CmLe_sum hlo hlt (Finset.Icc 2 J) _ _ fun p hp =>
    CmLe_sum hlo hlt (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1))) _ _ fun α hα =>
      hterm2 p hp α hα
  have hadd := CmLe_add hlo hlt hsum1 hsum2
  refine CmLe_mono ?_ hadd
  have hs1 : (∑ p ∈ Finset.Icc 1 (J - 1), ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      ∑ _k ∈ Finset.Icc 1 (J - 1), K1 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) =
      N1 * (K1 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by simp only [N1, Finset.sum_mul, one_mul]
  have hs2 : (∑ p ∈ Finset.Icc 2 J, ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 (J - 1)),
      K2 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) =
      N2 * (K2 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by simp only [N2, Finset.sum_mul, one_mul]
  rw [hs1, hs2]
  have hfac : N1 * (K1 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) +
      N2 * (K2 * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) =
      (N1 * K1 + N2 * K2) * ((1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) := by ring
  rw [hfac]
  calc (N1 * K1 + N2 * K2) * ((1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2)))
      ≤ Cf * ((1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2))) :=
        mul_le_mul_of_nonneg_right (by dsimp only [Cf]; linarith) (by positivity)
    _ = Cf * (1 + B) ^ J * (L ^ 12) ^ (2 * ((J - 2) / 2)) := by ring

/-- Uniform `CmLe` bounds on `torusPolyTail` and `torusRemTerm` across `SquareFam a c C μ₀ fam`
for `0 < r ≤ (L ^ 22)⁻¹` and `1 ≤ L`. -/
theorem torus_tail_rem_CmLe (ϱ : GevreyBump) {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) (n m : ℕ) (hn : 1 ≤ n) :
    ∃ Ct Cr : ℝ, 0 < Ct ∧ 0 < Cr ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ {L r B : ℝ}, 1 ≤ L → 0 < r → r ≤ (L ^ 22)⁻¹ → 0 ≤ B →
        ∀ {Zc : ℕ → ℝ × ℝ → ℝ},
          (∀ j ∈ Finset.Icc 1 n, CmLe (fam μ) (m + 1) (Zc j) (B * (L ^ 12) ^ (2 * ((j - 1) / 2)))) →
          CmLe (fam μ) m (torusPolyTail ϱ (dT a) (fam μ) n Zc r)
            (Ct * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) ∧
          (∀ {M0 M1 : ℝ}, SmallZ (fam μ) 1 M0 M1 (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q) →
            M0 ≤ dT a / 20 →
            CmLe (fam μ) m (torusRemTerm ϱ (dT a) (fam μ) n (fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q))
              (Cr * (1 + B) ^ (n + m + 2) * r ^ (n + 1))) := by
  set d : ℝ := dT a
  obtain ⟨hd, hd', _⟩ := dT_props hF
  have hCcut_ex : ∀ p : ℕ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ (fs : Fin p → ℝ × ℝ → ℝ) (Mfs : Fin p → ℝ) (h : ℝ × ℝ → ℝ) (Mh : ℝ),
        (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
        (∀ i, CmLe (fam μ) (m + 1) (fs i) (Mfs i)) → CmLe (fam μ) m h Mh →
        CmLe (fam μ) m (multiOpCut ϱ d (fam μ) p fs h) (Cp * (∏ i, Mfs i) * Mh) := fun p hp =>
    CmLe_multiOpCut_unif ϱ hF hp m
  choose Ccut hCcut_pos hCcut using fun p : {p : ℕ // 1 ≤ p} => hCcut_ex p.1 p.2
  have hCfar_ex : ∀ p : ℕ, ∃ Cp : ℝ, 0 < Cp ∧
      ∀ μ ∈ Ioc 0 μ₀, ∀ (fs : Fin p → ℝ × ℝ → ℝ) (Mfs : Fin p → ℝ),
        (∀ i, 0 ≤ Mfs i) → (∀ i, CmLe (fam μ) m (fs i) (Mfs i)) →
        CmLe (fam μ) m (fun q => (multiOpFar ϱ d (fam μ) p fs q).1) (Cp * ∏ i, Mfs i) ∧
        CmLe (fam μ) m (fun q => (multiOpFar ϱ d (fam μ) p fs q).2) (Cp * ∏ i, Mfs i) := fun p =>
    CmLe_multiOpFar_unif ϱ hF p m
  choose Cfar hCfar_pos hCfar using hCfar_ex
  obtain ⟨CrNear, hCrNear_pos, hCrNear⟩ := CmLe_remOpNear_unif ϱ hF hn m
  obtain ⟨CrBump, hCrBump_pos, hCrBump⟩ := CmLe_remOpBump_unif ϱ hF n m
  obtain ⟨CrFar, hCrFar_pos, hCrFar⟩ := CmLe_remOpFar_unif ϱ hF n m
  set Cmax1 : ℝ := ∑ p ∈ Finset.Icc 1 n, if hp : 1 ≤ p then Ccut ⟨p, hp⟩ + Cfar p else 0
  have hCmax1_nn : 0 ≤ Cmax1 := Finset.sum_nonneg fun p _ => by
    split_ifs with hp; linarith [hCcut_pos ⟨p, hp⟩, hCfar_pos p]; exact le_rfl
  set Cmax2 : ℝ := ∑ p ∈ Finset.Icc 2 n, Cfar p
  have hCmax2_nn : 0 ≤ Cmax2 := Finset.sum_nonneg fun p _ => (hCfar_pos p).le
  set N1 : ℝ := ∑ p ∈ Finset.Icc 1 n,
    ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n), ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ)
  set N2 : ℝ := ∑ p ∈ Finset.Icc 2 n,
    ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n), (1 : ℝ)
  have hN1_nn : 0 ≤ N1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
  have hN2_nn : 0 ≤ N2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
  set K1 : ℝ := Cmax1 + 2 ^ m * Cmax1 + 1
  set K2 : ℝ := Cmax2 + 1
  set Ct : ℝ := N1 * K1 + N2 * K2 + 1
  set CrSum : ℝ := CrNear + CrBump + CrFar
  set Cr : ℝ := (CrSum + 2 ^ m * CrSum) * ((n : ℝ) + 1) ^ (n + m + 2)
  refine ⟨Ct, Cr, by positivity, by positivity, fun μ hμ {L r B} hL hr0 hr_le hB {Zc} hZc => ?_⟩
  have hP : (fam μ).IsTorus := hF.torus μ hμ
  have hlo : 0 < (fam μ).lo := hP.lo_pos
  have hlt : (fam μ).lo < (fam μ).hi := hP.lo_lt_hi
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hL12_ge1 : (1 : ℝ) ≤ L ^ 12 := one_le_pow₀ hL
  have hL10_ge1 : (1 : ℝ) ≤ L ^ 10 := one_le_pow₀ hL
  have hr_le1 : r ≤ 1 := hr_le.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL))
  have hrL12 : r * L ^ 12 ≤ (L ^ 10)⁻¹ := by
    calc r * L ^ 12 ≤ (L ^ 22)⁻¹ * L ^ 12 := mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = (L ^ 10)⁻¹ := by field_simp [hL0.ne']
  have hrL12_le1 : r * L ^ 12 ≤ 1 := hrL12.trans (inv_le_one_of_one_le₀ hL10_ge1)
  have h1_cm : CmLe (fam μ) m (fun _ : ℝ × ℝ => (1 : ℝ)) 1 :=
    ⟨contDiffOn_const, fun i _ _ _ => by
      rcases i with _ | i
      · simp
      · rw [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero i)]; simp⟩
  constructor
  · -- Part 1: `torusPolyTail`
    have hterm1 : ∀ p ∈ Finset.Icc 1 n,
        ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∀ k ∈ Finset.Icc 1 n,
          CmLe (fam μ) m (fun q => if n < (∑ i : Fin p, α i) + k then
              r ^ ((∑ i : Fin p, α i) + k) *
                (multiOpCut ϱ d (fam μ) p (fun i => Zc (α i)) (fun w => deriv (fun x => Zc k (x, w.2)) w.1) q -
                  (multiOpCut ϱ d (fam μ) p (fun i => Zc (α i)) (fun _ => 1) q +
                    (multiOpFar ϱ d (fam μ) p (fun i => Zc (α i)) q).1) *
                    deriv (fun x => Zc k (x, q.2)) q.1)
            else 0) (K1 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) := by
      intro p hp α hα k hk
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      have hαi : ∀ i : Fin p, α i ∈ Finset.Icc 1 n := fun i => Fintype.mem_piFinset.mp hα i
      by_cases hgt : n < (∑ i : Fin p, α i) + k
      · simp only [hgt, ↓reduceIte]
        let Mfs : Fin p → ℝ := fun i => B * (L ^ 12) ^ (2 * ((α i - 1) / 2))
        set Mk : ℝ := B * (L ^ 12) ^ (2 * ((k - 1) / 2))
        have hMfs_nn : ∀ i, 0 ≤ Mfs i := fun i => by dsimp only [Mfs]; positivity
        have hMk_nn : 0 ≤ Mk := by positivity
        have hprod_nn : 0 ≤ ∏ i : Fin p, Mfs i := Finset.prod_nonneg fun i _ => hMfs_nn i
        have hm1 := hCcut ⟨p, hp1⟩ μ hμ _ Mfs _ Mk hMfs_nn hMk_nn
          (fun i => hZc (α i) (hαi i)) (CmLe_deriv_x hlo hlt (hZc k hk))
        have hm2 := hCcut ⟨p, hp1⟩ μ hμ _ Mfs _ 1 hMfs_nn zero_le_one (fun i => hZc (α i) (hαi i)) h1_cm
        have hm3 := (hCfar p μ hμ _ Mfs hMfs_nn (fun i => CmLe_of_le (Nat.le_succ m) (hZc (α i) (hαi i)))).1
        have h23_mul := CmLe_mul hlo hlt
          (add_nonneg (mul_nonneg (mul_nonneg (hCcut_pos ⟨p, hp1⟩).le hprod_nn) zero_le_one)
            (mul_nonneg (hCfar_pos p).le hprod_nn))
          hMk_nn (CmLe_add hlo hlt hm2 hm3) (CmLe_deriv_x hlo hlt (hZc k hk))
        have hsub := CmLe_const_mul hlo hlt (r ^ ((∑ i : Fin p, α i) + k)) (CmLe_sub hlo hlt hm1 h23_mul)
        set deg := (∑ i : Fin p, α i) + k
        have hexp : (∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2) ≤ deg - 1 := by
          have hsum_fl := WaveInvert.sum_floor_half_le (Finset.univ : Finset (Fin p)) α
            (fun i _ => (Finset.mem_Icc.mp (hαi i)).1)
          simp only [Finset.card_univ, Fintype.card_fin] at hsum_fl
          rw [← Finset.mul_sum]
          have h2a : 2 * (((∑ i : Fin p, α i) - p) / 2) ≤ (∑ i : Fin p, α i) - p := Nat.mul_div_le _ 2
          have h2k : 2 * ((k - 1) / 2) ≤ k - 1 := Nat.mul_div_le _ 2
          have hsum_ge : p ≤ ∑ i : Fin p, α i := by
            calc p = ∑ _i : Fin p, 1 := by simp
              _ ≤ ∑ i : Fin p, α i := Finset.sum_le_sum fun i _ => (Finset.mem_Icc.mp (hαi i)).1
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          omega
        have hr_L : r ^ deg * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)) ≤
            r * (L ^ (10 * n))⁻¹ := by
          have hd1 : 1 ≤ deg := by omega
          have hd_sub : n ≤ deg - 1 := by omega
          calc r ^ deg * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2))
              ≤ r ^ deg * (L ^ 12) ^ (deg - 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL12_ge1 hexp) (pow_nonneg hr0.le _)
            _ = r * (r * L ^ 12) ^ (deg - 1) := by
                rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd1]
            _ ≤ r * (r * L ^ 12) ^ n :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hrL12_le1 hd_sub) hr0.le
            _ ≤ r * ((L ^ 10)⁻¹) ^ n :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrL12 n) hr0.le
            _ = r * (L ^ (10 * n))⁻¹ := by rw [inv_pow, ← pow_mul]
        have hprod_eq : (∏ i : Fin p, Mfs i) * Mk =
            B ^ (p + 1) * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)) := by
          dsimp only [Mfs, Mk]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            Finset.prod_pow_eq_pow_sum, pow_succ, pow_add]; ring
        have hB_pow : B ^ (p + 1) ≤ (1 + B) ^ (n + 1) :=
          (pow_le_pow_left₀ hB (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
        have hC_le_max : Ccut ⟨p, hp1⟩ + Cfar p ≤ Cmax1 := by
          have h1 := Finset.single_le_sum (f := fun q => if hq : 1 ≤ q then Ccut ⟨q, hq⟩ + Cfar q else 0)
            (fun q _ => by split_ifs with hq; linarith [hCcut_pos ⟨q, hq⟩, hCfar_pos q]; exact le_rfl) hp
          simpa only [hp1, ↓reduceDIte] using h1
        have hC_le : Ccut ⟨p, hp1⟩ + 2 ^ m * (Ccut ⟨p, hp1⟩ + Cfar p) ≤ K1 := by
          have h1 : Ccut ⟨p, hp1⟩ ≤ Cmax1 := by linarith [hCfar_pos p]
          have h2 : (2 : ℝ) ^ m * (Ccut ⟨p, hp1⟩ + Cfar p) ≤ 2 ^ m * Cmax1 :=
            mul_le_mul_of_nonneg_left hC_le_max (by positivity)
          dsimp only [K1]; linarith
        refine CmLe_mono ?_ hsub
        rw [abs_of_pos (pow_pos hr0 deg)]
        have hrew : r ^ deg * (Ccut ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * Mk +
            2 ^ m * (Ccut ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * 1 + Cfar p * ∏ i : Fin p, Mfs i) * Mk) =
            (Ccut ⟨p, hp1⟩ + 2 ^ m * (Ccut ⟨p, hp1⟩ + Cfar p)) * B ^ (p + 1) *
              (r ^ deg * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2))) := by
          rw [show Ccut ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * Mk +
              2 ^ m * (Ccut ⟨p, hp1⟩ * (∏ i : Fin p, Mfs i) * 1 + Cfar p * ∏ i : Fin p, Mfs i) * Mk =
              (Ccut ⟨p, hp1⟩ + 2 ^ m * (Ccut ⟨p, hp1⟩ + Cfar p)) * ((∏ i : Fin p, Mfs i) * Mk) by ring,
            hprod_eq]; ring
        rw [hrew]
        calc (Ccut ⟨p, hp1⟩ + 2 ^ m * (Ccut ⟨p, hp1⟩ + Cfar p)) * B ^ (p + 1) *
              (r ^ deg * (L ^ 12) ^ ((∑ i : Fin p, 2 * ((α i - 1) / 2)) + 2 * ((k - 1) / 2)))
            ≤ (K1 * (1 + B) ^ (n + 1)) * (r * (L ^ (10 * n))⁻¹) :=
              mul_le_mul (mul_le_mul hC_le hB_pow (by positivity) (by positivity))
                hr_L (by positivity) (by positivity)
          _ = K1 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹ := by ring
      · simp only [hgt, ↓reduceIte]; exact CmLe_zero m (by positivity)
    have hterm2 : ∀ p ∈ Finset.Icc 2 n,
        ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
          CmLe (fam μ) m (fun q => if n < (∑ i : Fin p, α i) then
              r ^ (∑ i : Fin p, α i) * (multiOpFar ϱ d (fam μ) p (fun i => Zc (α i)) q).2 else 0)
            (K2 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) := by
      intro p hp α hα
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      have hαi : ∀ i : Fin p, α i ∈ Finset.Icc 1 n := fun i => Fintype.mem_piFinset.mp hα i
      by_cases hgt : n < (∑ i : Fin p, α i)
      · simp only [hgt, ↓reduceIte]
        let Mfs : Fin p → ℝ := fun i => B * (L ^ 12) ^ (2 * ((α i - 1) / 2))
        have hMfs_nn : ∀ i, 0 ≤ Mfs i := fun i => by dsimp only [Mfs]; positivity
        have hm := CmLe_const_mul hlo hlt (r ^ (∑ i : Fin p, α i))
          (hCfar p μ hμ _ Mfs hMfs_nn (fun i => CmLe_of_le (Nat.le_succ m) (hZc (α i) (hαi i)))).2
        set deg := ∑ i : Fin p, α i
        have hexp : ∑ i : Fin p, 2 * ((α i - 1) / 2) ≤ deg - 1 := by
          have hsum_fl := WaveInvert.sum_floor_half_le (Finset.univ : Finset (Fin p)) α
            (fun i _ => (Finset.mem_Icc.mp (hαi i)).1)
          simp only [Finset.card_univ, Fintype.card_fin] at hsum_fl
          rw [← Finset.mul_sum]
          have h2a : 2 * (((∑ i : Fin p, α i) - p) / 2) ≤ (∑ i : Fin p, α i) - p := Nat.mul_div_le _ 2
          omega
        have hr_L : r ^ deg * (L ^ 12) ^ (∑ i : Fin p, 2 * ((α i - 1) / 2)) ≤ r * (L ^ (10 * n))⁻¹ := by
          have hd1 : 1 ≤ deg := by omega
          have hd_sub : n ≤ deg - 1 := by omega
          calc r ^ deg * (L ^ 12) ^ (∑ i : Fin p, 2 * ((α i - 1) / 2))
              ≤ r ^ deg * (L ^ 12) ^ (deg - 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL12_ge1 hexp) (pow_nonneg hr0.le _)
            _ = r * (r * L ^ 12) ^ (deg - 1) := by
                rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd1]
            _ ≤ r * (r * L ^ 12) ^ n :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hrL12_le1 hd_sub) hr0.le
            _ ≤ r * ((L ^ 10)⁻¹) ^ n :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrL12 n) hr0.le
            _ = r * (L ^ (10 * n))⁻¹ := by rw [inv_pow, ← pow_mul]
        have hprod_eq : ∏ i : Fin p, Mfs i = B ^ p * (L ^ 12) ^ (∑ i : Fin p, 2 * ((α i - 1) / 2)) := by
          dsimp only [Mfs]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
        have hB_pow : B ^ p ≤ (1 + B) ^ (n + 1) :=
          (pow_le_pow_left₀ hB (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
        have hC_le : Cfar p ≤ K2 :=
          (Finset.single_le_sum (fun q _ => (hCfar_pos q).le) hp).trans (by dsimp only [K2]; linarith)
        refine CmLe_mono ?_ hm
        rw [abs_of_pos (pow_pos hr0 deg), hprod_eq]
        calc r ^ deg * (Cfar p * (B ^ p * (L ^ 12) ^ (∑ i : Fin p, 2 * ((α i - 1) / 2))))
            = Cfar p * B ^ p * (r ^ deg * (L ^ 12) ^ (∑ i : Fin p, 2 * ((α i - 1) / 2))) := by ring
          _ ≤ (K2 * (1 + B) ^ (n + 1)) * (r * (L ^ (10 * n))⁻¹) :=
              mul_le_mul (mul_le_mul hC_le hB_pow (by positivity) (by positivity))
                hr_L (by positivity) (by positivity)
          _ = K2 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹ := by ring
      · simp only [hgt, ↓reduceIte]; exact CmLe_zero m (by positivity)
    have hsum1 := CmLe_sum hlo hlt (Finset.Icc 1 n) _ _ fun p hp =>
      CmLe_sum hlo hlt (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n)) _ _ fun α hα =>
        CmLe_sum hlo hlt (Finset.Icc 1 n) _ _ fun k hk => hterm1 p hp α hα k hk
    have hsum2 := CmLe_sum hlo hlt (Finset.Icc 2 n) _ _ fun p hp =>
      CmLe_sum hlo hlt (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n)) _ _ fun α hα => hterm2 p hp α hα
    refine CmLe_mono ?_ (CmLe_add hlo hlt hsum1 hsum2)
    have hs1 : (∑ p ∈ Finset.Icc 1 n, ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        ∑ _k ∈ Finset.Icc 1 n, K1 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) =
        N1 * (K1 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) := by simp only [N1, Finset.sum_mul, one_mul]
    have hs2 : (∑ p ∈ Finset.Icc 2 n, ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 n),
        K2 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) =
        N2 * (K2 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) := by simp only [N2, Finset.sum_mul, one_mul]
    rw [hs1, hs2]
    have hfac : N1 * (K1 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) +
        N2 * (K2 * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) =
        (N1 * K1 + N2 * K2) * ((1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) := by ring
    rw [hfac]
    calc (N1 * K1 + N2 * K2) * ((1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹)
        ≤ Ct * ((1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹) :=
          mul_le_mul_of_nonneg_right (by dsimp only [Ct]; linarith) (by positivity)
      _ = Ct * (1 + B) ^ (n + 1) * r * (L ^ (10 * n))⁻¹ := by ring
  · -- Part 2: `torusRemTerm`
    intro M0 M1 hSmall hM0_d
    set Z : ℝ × ℝ → ℝ := fun q => ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j q
    have hZ_term : ∀ j ∈ Finset.Icc 1 n, CmLe (fam μ) (m + 1) (fun q => r ^ j * Zc j q) (B * r) := fun j hj => by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      refine CmLe_mono ?_ (CmLe_const_mul hlo hlt (r ^ j) (hZc j hj))
      rw [abs_of_pos (pow_pos hr0 j)]
      have hexp : 2 * ((j - 1) / 2) ≤ j - 1 := Nat.mul_div_le (j - 1) 2
      have hpow : r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2)) ≤ r := by
        calc r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))
            ≤ r ^ j * (L ^ 12) ^ (j - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL12_ge1 hexp) (pow_nonneg hr0.le _)
          _ = r * (r * L ^ 12) ^ (j - 1) := by
              rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj1]
          _ ≤ r * 1 ^ (j - 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrL12_le1 _) hr0.le
          _ = r := by rw [one_pow, mul_one]
      calc r ^ j * (B * (L ^ 12) ^ (2 * ((j - 1) / 2))) = B * (r ^ j * (L ^ 12) ^ (2 * ((j - 1) / 2))) := by ring
        _ ≤ B * r := mul_le_mul_of_nonneg_left hpow hB
    set MZ : ℝ := (n : ℝ) * B * r
    have hMZ_nn : 0 ≤ MZ := by positivity
    have hZ_cm : CmLe (fam μ) (m + 1) Z MZ := by
      have hsum := CmLe_sum hlo hlt (Finset.Icc 1 n) (fun j q => r ^ j * Zc j q) (fun _ => B * r) hZ_term
      refine CmLe_mono ?_ hsum
      have hcard : ∑ _j ∈ Finset.Icc 1 n, (B * r) = (n : ℝ) * (B * r) := by simp [Finset.sum_const, Nat.card_Icc]
      rw [hcard]; dsimp only [MZ]; exact le_of_eq (by ring)
    have hMZ_le : MZ ≤ ((n : ℝ) + 1) * (1 + B) * r := by
      dsimp only [MZ]; nlinarith [mul_nonneg hB hr0.le, hr0]
    have h1_MZ : 1 + MZ ≤ ((n : ℝ) + 1) * (1 + B) := by
      dsimp only [MZ]
      have hBr : B * r ≤ B * 1 := mul_le_mul_of_nonneg_left hr_le1 hB
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hM0_half : M0 ≤ 1 / 2 := by linarith
    have hZx_cm := CmLe_deriv_x hlo hlt hZ_cm
    have hrN1 := hCrNear μ hμ Z _ M0 M1 MZ MZ hSmall hM0_d hMZ_nn hMZ_nn hZ_cm hZx_cm
    have hrB1 := hCrBump μ hμ Z _ M0 M1 MZ MZ hSmall hM0_d hMZ_nn hMZ_nn hZ_cm hZx_cm
    have hrF := hCrFar μ hμ Z M0 M1 MZ hSmall hM0_half hMZ_nn (CmLe_of_le (Nat.le_succ m) hZ_cm)
    have hrN2 := hCrNear μ hμ Z _ M0 M1 MZ 1 hSmall hM0_d hMZ_nn zero_le_one hZ_cm h1_cm
    have hrB2 := hCrBump μ hμ Z _ M0 M1 MZ 1 hSmall hM0_d hMZ_nn zero_le_one hZ_cm h1_cm
    have hpart1 := CmLe_add hlo hlt (CmLe_add hlo hlt hrN1 hrB1) hrF.2
    have hpart2_sum := CmLe_add hlo hlt (CmLe_add hlo hlt hrN2 hrB2) hrF.1
    have hpart2 := CmLe_mul hlo hlt (by positivity) hMZ_nn hpart2_sum hZx_cm
    refine CmLe_mono ?_ (CmLe_sub hlo hlt hpart1 hpart2)
    have hrew : (CrNear * MZ ^ (n + 1) * (1 + MZ) ^ m * MZ + CrBump * MZ ^ (n + 1) * (1 + MZ) ^ m * MZ +
          CrFar * MZ ^ (n + 1) * (1 + MZ) ^ m) +
        2 ^ m * (CrNear * MZ ^ (n + 1) * (1 + MZ) ^ m * 1 + CrBump * MZ ^ (n + 1) * (1 + MZ) ^ m * 1 +
          CrFar * MZ ^ (n + 1) * (1 + MZ) ^ m) * MZ =
        ((CrNear + CrBump + 2 ^ m * CrSum) * MZ + CrFar) * MZ ^ (n + 1) * (1 + MZ) ^ m := by
      dsimp only [CrSum]; ring
    rw [hrew]
    have hMZ_le_1 : MZ ≤ ((n : ℝ) + 1) * (1 + B) := hMZ_le.trans (by
      have : ((n : ℝ) + 1) * (1 + B) * r ≤ ((n : ℝ) + 1) * (1 + B) * 1 :=
        mul_le_mul_of_nonneg_left hr_le1 (by positivity)
      linarith)
    have hcoeff_le : (CrNear + CrBump + 2 ^ m * CrSum) * MZ + CrFar ≤
        (CrSum + 2 ^ m * CrSum) * (((n : ℝ) + 1) * (1 + B)) := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (1 + B) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : CrFar ≤ CrFar * (((n : ℝ) + 1) * (1 + B)) := le_mul_of_one_le_right hCrFar_pos.le h1
      have h3 : (CrNear + CrBump + 2 ^ m * CrSum) * MZ ≤
          (CrNear + CrBump + 2 ^ m * CrSum) * (((n : ℝ) + 1) * (1 + B)) :=
        mul_le_mul_of_nonneg_left hMZ_le_1 (by positivity)
      dsimp only [CrSum] at h3 ⊢; linarith
    have hpow1 : MZ ^ (n + 1) ≤ (((n : ℝ) + 1) * (1 + B)) ^ (n + 1) * r ^ (n + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hMZ_nn hMZ_le _
    have hpow2 : (1 + MZ) ^ m ≤ (((n : ℝ) + 1) * (1 + B)) ^ m := pow_le_pow_left₀ (by positivity) h1_MZ _
    calc ((CrNear + CrBump + 2 ^ m * CrSum) * MZ + CrFar) * MZ ^ (n + 1) * (1 + MZ) ^ m
        ≤ ((CrSum + 2 ^ m * CrSum) * (((n : ℝ) + 1) * (1 + B))) *
            ((((n : ℝ) + 1) * (1 + B)) ^ (n + 1) * r ^ (n + 1)) *
            (((n : ℝ) + 1) * (1 + B)) ^ m :=
          mul_le_mul (mul_le_mul hcoeff_le hpow1 (by positivity) (by positivity)) hpow2 (by positivity) (by positivity)
      _ = (CrSum + 2 ^ m * CrSum) * (((n : ℝ) + 1) * (1 + B)) ^ (n + m + 2) * r ^ (n + 1) := by
          have hex : n + m + 2 = 1 + (n + 1) + m := by omega
          rw [hex, pow_add, pow_add, pow_one]; ring
      _ = Cr * (1 + B) ^ (n + m + 2) * r ^ (n + 1) := by simp only [Cr, mul_pow]; ring

/-- Zero horizontal mean of `torusForcing` at degree `J ≥ 2` via `exists_isSQGVelocity_c1`,
`graphRHS_torus_zero_mean`, `graphRHS_torus_taylor_eq`, and `poly_coeffs_eq_zero_of_bigO`! -/
theorem torusForcing_zero_mean (ϱ : GevreyBump) {a c C μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a c C μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀) {J : ℕ} (hJ : 2 ≤ J)
    (Zc : ℕ → ℝ × ℝ → ℝ) (idx : ℕ → Finset ℕ) (A B : ℕ → ℕ → ℝ → ℝ)
    (hZc_eq : ∀ j, 1 ≤ j → j < J → Zc j = fun q => ∑ k ∈ idx j, modeFun k (A j k) (B j k) q)
    (hk_pos : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, 1 ≤ k)
    (hA_odd : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, ∀ y ∈ (fam μ).E, A j k (-y) = -A j k y)
    (hB_even : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, ∀ y ∈ (fam μ).E, B j k (-y) = B j k y)
    (hA_cd : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, ContDiffOn ℝ 1 (A j k) (fam μ).E)
    (hB_cd : ∀ j, 1 ≤ j → j < J → ∀ k ∈ idx j, ContDiffOn ℝ 1 (B j k) (fam μ).E)
    (hZc_sm : ∀ j, 1 ≤ j → j < J → SmoothBdd (fam μ) (Zc j)) :
    ∀ y ∈ (fam μ).E, ∫ x in (0 : ℝ)..(2 * π), torusForcing ϱ (dT a) (fam μ) Zc J (x, y) = 0 := by
  set P : Profile := fam μ
  set d : ℝ := dT a
  have hP : P.IsTorus := hF.torus μ hμ
  have hlo : 0 < P.lo := hP.lo_pos
  have hlt : P.lo < P.hi := hP.lo_lt_hi
  obtain ⟨hd, hd', hd_fam⟩ := dT_props hF
  have hd_hi : d ≤ (π - P.hi) / 4 := (hd_fam μ hμ).1
  -- Truncate at `J`: `Zc' j := if j < J then Zc j else 0`, `idx' j := if j < J then idx j else ∅`
  let Zc' : ℕ → ℝ × ℝ → ℝ := fun j => if j < J then Zc j else fun _ => 0
  let idx' : ℕ → Finset ℕ := fun j => if j < J then idx j else ∅
  have hZc'_eq : ∀ j ∈ Finset.Icc 1 J, Zc' j = fun q => ∑ k ∈ idx' j, modeFun k (A j k) (B j k) q := fun j hj => by
    by_cases hltJ : j < J
    · simp only [Zc', idx', hltJ, ↓reduceIte]; exact hZc_eq j (Finset.mem_Icc.mp hj).1 hltJ
    · simp [Zc', idx', hltJ]
  have hZc'_sm : ∀ j ∈ Finset.Icc 1 J, SmoothBdd P (Zc' j) := fun j hj m => by
    by_cases hltJ : j < J
    · simp only [Zc', hltJ, ↓reduceIte]; exact hZc_sm j (Finset.mem_Icc.mp hj).1 hltJ m
    · simp only [Zc', hltJ, ↓reduceIte]; exact ⟨0, CmLe_zero m le_rfl⟩
  have hZc'_cm_ex : ∀ j ∈ Finset.Icc 1 J, ∃ M ≥ 0, CmLe P 1 (Zc' j) M := fun j hj => by
    obtain ⟨M, hM⟩ := hZc'_sm j hj 1
    exact ⟨max M 0, le_max_right _ _, CmLe_mono (le_max_left _ _) hM⟩
  choose MZ hMZ_all using fun j : {j // j ∈ Finset.Icc 1 J} => hZc'_cm_ex j.1 j.2
  let MZf : ℕ → ℝ := fun j => if hj : j ∈ Finset.Icc 1 J then MZ ⟨j, hj⟩ else 0
  set B₀ : ℝ := ∑ j ∈ Finset.Icc 1 J, MZf j
  have hB_nn : 0 ≤ B₀ := Finset.sum_nonneg fun j hj => by
    simp only [MZf, hj, ↓reduceDIte]; exact (hMZ_all ⟨j, hj⟩).1
  have hZc'_B : ∀ j ∈ Finset.Icc 1 J, CmLe P 1 (Zc' j) B₀ := fun j hj => by
    have hle : MZf j ≤ B₀ := Finset.single_le_sum (fun i hi => by
      simp only [MZf, hi, ↓reduceDIte]; exact (hMZ_all ⟨i, hi⟩).1) hj
    have hcm : CmLe P 1 (Zc' j) (MZf j) := by simp only [MZf, hj, ↓reduceDIte]; exact (hMZ_all ⟨j, hj⟩).2
    exact CmLe_mono hle hcm
  -- Uniform `CmLe` bounds on `torusPolyTail` (at `0`) and `torusRemTerm` (at `0`, `L = 1`)!
  obtain ⟨Ct, Cr, hCt_pos, hCr_pos, htr⟩ := torus_tail_rem_CmLe ϱ hF J 0 (by omega)
  have hCcut_ex : ∀ p : ℕ, 1 ≤ p → ∃ Cp : ℝ, 0 < Cp ∧
      ∀ (fs : Fin p → ℝ × ℝ → ℝ) (Mfs : Fin p → ℝ) (h : ℝ × ℝ → ℝ) (Mh : ℝ),
        (∀ i, 0 ≤ Mfs i) → 0 ≤ Mh →
        (∀ i, CmLe P 1 (fs i) (Mfs i)) → CmLe P 0 h Mh →
        CmLe P 0 (multiOpCut ϱ d P p fs h) (Cp * (∏ i, Mfs i) * Mh) := fun p hp => by
    obtain ⟨Cp, hCp_pos, hCp⟩ := CmLe_multiOpCut_unif ϱ hF hp 0
    exact ⟨Cp, hCp_pos, fun fs Mfs h Mh hMfs hMh hfs hh => hCp μ hμ fs Mfs h Mh hMfs hMh hfs hh⟩
  choose Ccut hCcut_pos hCcut using fun p : {p : ℕ // 1 ≤ p} => hCcut_ex p.1 p.2
  have hCfar_ex : ∀ p : ℕ, ∃ Cp : ℝ, 0 < Cp ∧
      ∀ (fs : Fin p → ℝ × ℝ → ℝ) (Mfs : Fin p → ℝ),
        (∀ i, 0 ≤ Mfs i) → (∀ i, CmLe P 0 (fs i) (Mfs i)) →
        CmLe P 0 (fun q => (multiOpFar ϱ d P p fs q).1) (Cp * ∏ i, Mfs i) ∧
        CmLe P 0 (fun q => (multiOpFar ϱ d P p fs q).2) (Cp * ∏ i, Mfs i) := fun p => by
    obtain ⟨Cp, hCp_pos, hCp⟩ := CmLe_multiOpFar_unif ϱ hF p 0
    exact ⟨Cp, hCp_pos, fun fs Mfs hMfs hfs => hCp μ hμ fs Mfs hMfs hfs⟩
  choose Cfar hCfar_pos hCfar using hCfar_ex
  set Cmax1 : ℝ := ∑ p ∈ Finset.Icc 1 J, if hp : 1 ≤ p then Ccut ⟨p, hp⟩ + Cfar p else 0
  set Cmax2 : ℝ := ∑ p ∈ Finset.Icc 2 J, Cfar p
  have hCmax1_nn : 0 ≤ Cmax1 := Finset.sum_nonneg fun p _ => by
    split_ifs with hp; linarith [hCcut_pos ⟨p, hp⟩, hCfar_pos p]; exact le_rfl
  have hCmax2_nn : 0 ≤ Cmax2 := Finset.sum_nonneg fun p _ => (hCfar_pos p).le
  set N1 : ℝ := ∑ p ∈ Finset.Icc 1 J, ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J), ∑ _k ∈ Finset.Icc 1 J, (1 : ℝ)
  set N2 : ℝ := ∑ p ∈ Finset.Icc 2 J, ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J), (1 : ℝ)
  set Mtail : ℝ := (N1 * (2 * Cmax1 + 1) + N2 * (Cmax2 + 1)) * (1 + B₀) ^ (J + 1)
  set Mrem : ℝ := Cr * (1 + B₀) ^ (J + 2)
  set Mbig : ℝ := 2 * π * (Mtail + Mrem)
  -- Choose `r₀ > 0` small enough that `Z_r` is `SmallZ` with `M0 ≤ d / 20` and `M0 ≤ (π - P.hi) / 2`!
  set Mlin : ℝ := ((J : ℝ) + 1) * (B₀ + 1)
  have hMlin_pos : 0 < Mlin := by positivity
  set r₀ : ℝ := min 1 (min (min (P.lo / (8 * Mlin)) (1 / (16 * Mlin))) (d / (20 * Mlin)))
  have hr₀_pos : 0 < r₀ := by
    apply lt_min zero_lt_one; apply lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  intro y hy
  let c_coeff : ℕ → ℝ := fun j =>
    ∫ x in (0 : ℝ)..(2 * π),
      ((∑ k ∈ idx' j, torusModeOp P k (A j k) (B j k) (x, y)) +
        if 2 ≤ j then torusForcing ϱ d P Zc' j (x, y) else 0)
  have hcJ_eq : c_coeff J = ∫ x in (0 : ℝ)..(2 * π), torusForcing ϱ d P Zc J (x, y) := by
    dsimp only [c_coeff]
    have hnot : ¬J < J := lt_irrefl J
    simp only [idx', hnot, ↓reduceIte, Finset.sum_empty, zero_add, hJ]
    refine intervalIntegral.integral_congr fun x _ => ?_
    exact torusForcing_congr_lt ϱ (fun j hj1 hjJ => by simp [Zc', hjJ]) (x, y)
  rw [← hcJ_eq]
  have hbigO : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      |∑ j ∈ Finset.Icc 1 J, c_coeff j * r ^ j| ≤ Mbig * r ^ (J + 1) := fun r hr0 hr_le => by
    have hr1 : r ≤ 1 := hr_le.trans (min_le_left _ _)
    set Z : ℝ × ℝ → ℝ := fun q => ∑ j ∈ Finset.Icc 1 J, r ^ j * Zc' j q
    have hZ_cm1 : CmLe P 1 Z (Mlin * r) := by
      have h1 := CmLe_sum hlo hlt (Finset.Icc 1 J) (fun j q => r ^ j * Zc' j q) (fun _ => B₀ * r) fun j hj => by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        refine CmLe_mono ?_ (CmLe_const_mul hlo hlt (r ^ j) (hZc'_B j hj))
        rw [abs_of_pos (pow_pos hr0 j)]
        have hrj : r ^ j ≤ r := (pow_le_pow_of_le_one hr0.le hr1 hj1).trans_eq (pow_one r)
        calc r ^ j * B₀ ≤ r * B₀ := mul_le_mul_of_nonneg_right hrj hB_nn
          _ = B₀ * r := mul_comm _ _
      refine CmLe_mono ?_ h1
      have hcard : ∑ _j ∈ Finset.Icc 1 J, (B₀ * r) = (J : ℝ) * (B₀ * r) := by simp [Finset.sum_const, Nat.card_Icc]
      rw [hcard]; dsimp only [Mlin]; nlinarith [hB_nn, hr0]
    have hM0_d : Mlin * r ≤ d / 20 := by
      have h1 : r ≤ d / (20 * Mlin) := (hr_le.trans (min_le_right _ _)).trans (min_le_right _ _)
      calc Mlin * r ≤ Mlin * (d / (20 * Mlin)) := mul_le_mul_of_nonneg_left h1 hMlin_pos.le
        _ = d / 20 := by field_simp [hMlin_pos.ne']
    have hM0_hi : Mlin * r ≤ (π - P.hi) / 2 := by linarith
    have hSmall : SmallZ P 1 (Mlin * r) (Mlin * r) Z := {
      M0_nonneg := by positivity
      M1_nonneg := by positivity
      small0 := by
        have h1 : r ≤ P.lo / (8 * Mlin) := ((hr_le.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
        have h2 : Mlin * r ≤ P.lo / 8 := by
          calc Mlin * r ≤ Mlin * (P.lo / (8 * Mlin)) := mul_le_mul_of_nonneg_left h1 hMlin_pos.le
            _ = P.lo / 8 := by field_simp [hMlin_pos.ne']
        linarith [hlo]
      small1 := by
        have h1 : r ≤ 1 / (16 * Mlin) := ((hr_le.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
        have h2 : Mlin * r * (1 + 1) ≤ 1 / 8 := by
          calc Mlin * r * (1 + 1) ≤ Mlin * (1 / (16 * Mlin)) * (1 + 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hMlin_pos.le) (by norm_num)
            _ = 1 / 8 := by field_simp [hMlin_pos.ne']; ring
        linarith
      bound0 := fun q hq => by
        have := hZ_cm1.2 0 (Nat.zero_le 1) q hq
        rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
      bound1 := hZ_cm1
    }
    -- Build `OddGraph Z` and `PerX 1 Z` (on `ℝ × P.E` — wait: `OddGraph Z` needs all `q : ℝ × ℝ`, and `A j k`, `B j k`
    -- might only be odd/even on `P.E`! Wait: `graphRHS_torus_zero_mean` only uses `OddGraph Z` for `graphScalarT_even`,
    -- which evaluates `Z` ONLY at `y ∈ P.E`! Let's replace `Zc'` by `Zc''` multiplied by `1_{y ∈ P.E}`? NO, `Z` must be
    -- `SmallZ` (which only uses `P.E`) AND `OddGraph` globally! So define `A' j k y := if y ∈ P.E then A j k y else 0`,
    -- `B' j k y := if y ∈ P.E then B j k y else 0` — wait: `Zc'` ALREADY matches `Zc` on `P.E`, and `modeFun` with `A'`, `B'`
    -- satisfies `OddGraph` GLOBALLY on `ℝ × ℝ`, `PerX 1` GLOBALLY, AND equals `Zc` on `univ ×ˢ P.E`!)
    classical
    let A' : ℕ → ℕ → ℝ → ℝ := fun j k t => if t ∈ P.E then A j k t else 0
    let B' : ℕ → ℕ → ℝ → ℝ := fun j k t => if t ∈ P.E then B j k t else 0
    let Zc'' : ℕ → ℝ × ℝ → ℝ := fun j q => ∑ k ∈ idx' j, modeFun k (A' j k) (B' j k) q
    have hZc''_eq_on : ∀ j ∈ Finset.Icc 1 J, ∀ q : ℝ × ℝ, q.2 ∈ P.E → Zc'' j q = Zc' j q := fun j hj q hq => by
      rw [hZc'_eq j hj]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [modeFun, A', B', hq, ↓reduceIte]
    set Z' : ℝ × ℝ → ℝ := fun q => ∑ j ∈ Finset.Icc 1 J, r ^ j * Zc'' j q
    have hZ'_eq_on : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z' q = Z q := fun q hq =>
      Finset.sum_congr rfl fun j hj => by rw [hZc''_eq_on j hj q hq]
    have hA'_odd_all : ∀ j ∈ Finset.Icc 1 J, ∀ k ∈ idx' j, ∀ t : ℝ, A' j k (-t) = -A' j k t := fun j hj k hk t => by
      by_cases hltJ : j < J
      · simp only [idx', hltJ, ↓reduceIte] at hk
        by_cases ht : t ∈ P.E
        · have hnt : -t ∈ P.E := mem_profile_E_neg_iff.mpr ht
          simp only [A', ht, hnt, ↓reduceIte]; exact hA_odd j (Finset.mem_Icc.mp hj).1 hltJ k hk t ht
        · have hnt : -t ∉ P.E := fun h => ht (mem_profile_E_neg_iff.mp h)
          simp [A', ht, hnt]
      · simp [idx', hltJ] at hk
    have hB'_even_all : ∀ j ∈ Finset.Icc 1 J, ∀ k ∈ idx' j, ∀ t : ℝ, B' j k (-t) = B' j k t := fun j hj k hk t => by
      by_cases hltJ : j < J
      · simp only [idx', hltJ, ↓reduceIte] at hk
        by_cases ht : t ∈ P.E
        · have hnt : -t ∈ P.E := mem_profile_E_neg_iff.mpr ht
          simp only [B', ht, hnt, ↓reduceIte]; exact hB_even j (Finset.mem_Icc.mp hj).1 hltJ k hk t ht
        · have hnt : -t ∉ P.E := fun h => ht (mem_profile_E_neg_iff.mp h)
          simp [B', ht, hnt]
      · simp [idx', hltJ] at hk
    have hZ'_odd : OddGraph Z' := fun q => by
      dsimp only [Z', Zc'']
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun k hk => ?_
      unfold modeFun
      simp only [Prod.fst_neg, Prod.snd_neg, mul_neg, Real.cos_neg, Real.sin_neg,
        hA'_odd_all j hj k hk q.2, hB'_even_all j hj k hk q.2]
      ring
    have hZ'_per : PerX 1 Z' := fun q => by
      dsimp only [Z', Zc'']
      refine Finset.sum_congr rfl fun j _ => ?_
      refine congrArg (r ^ j * ·) (Finset.sum_congr rfl fun k _ => perX_one_modeFun k (A' j k) (B' j k) q)
    have hZc''_B : ∀ j ∈ Finset.Icc 1 J, CmLe P 1 (Zc'' j) B₀ := fun j hj => by
      have h1 := hZc'_B j hj
      refine ⟨h1.1.congr fun q hq => hZc''_eq_on j hj q hq.2, fun i hi q hq => ?_⟩
      rw [iteratedFDerivWithin_congr (fun (w : ℝ × ℝ) (hw : w ∈ (univ : Set ℝ) ×ˢ P.E) => hZc''_eq_on j hj w hw.2) hq i]
      exact h1.2 i hi q hq
    have hZc''_sm : ∀ j ∈ Finset.Icc 1 J, SmoothBdd P (Zc'' j) := fun j hj m => by
      obtain ⟨M, hM⟩ := hZc'_sm j hj m
      refine ⟨M, hM.1.congr fun q hq => hZc''_eq_on j hj q hq.2, fun i hi q hq => ?_⟩
      rw [iteratedFDerivWithin_congr (fun (w : ℝ × ℝ) (hw : w ∈ (univ : Set ℝ) ×ˢ P.E) => hZc''_eq_on j hj w hw.2) hq i]
      exact hM.2 i hi q hq
    have hSmall' : SmallZ P 1 (Mlin * r) (Mlin * r) Z' := {
      M0_nonneg := hSmall.M0_nonneg
      M1_nonneg := hSmall.M1_nonneg
      small0 := hSmall.small0
      small1 := hSmall.small1
      bound0 := fun q hq => by rw [hZ'_eq_on q hq.2]; exact hSmall.bound0 q hq
      bound1 := ⟨hZ_cm1.1.congr fun q hq => hZ'_eq_on q hq.2, fun i hi q hq => by
        rw [iteratedFDerivWithin_congr (fun (w : ℝ × ℝ) (hw : w ∈ (univ : Set ℝ) ×ˢ P.E) => hZ'_eq_on w hw.2) hq i]
        exact hZ_cm1.2 i hi q hq⟩
    }
    -- Construct the SQG velocity `u` for `graphScalarT P Z'` and apply `graphRHS_torus_zero_mean` + `graphRHS_torus_taylor_eq`!
    obtain ⟨hf_c1, hf_per⟩ := graphScalarT_c1 hP hSmall' hZ'_per hM0_hi
    let u : ℝ × ℝ → ℝ × ℝ := fun z => Kd ϱ d (graphScalarT P Z') z +
      ∫ w in cell, graphScalarT P Z' (z - w) • farKernel ϱ d w
    have hu : IsSQGVelocity (graphScalarT P Z') u := exists_isSQGVelocity_c1 ϱ hd hd' hf_c1 hf_per
    have hzero_y : ∫ x in (0 : ℝ)..(2 * π), graphRHS 1 0 (fun _ => 0) u Z' (x, y) = 0 :=
      graphRHS_torus_zero_mean hP hSmall' hZ'_odd hZ'_per hM0_hi hu hy
    have htaylor := graphRHS_torus_taylor_eq ϱ hd hd' hP hd_hi (by omega : 1 ≤ J) r Zc'' (fun _ => B₀) idx' A' B'
      (fun _ _ => rfl)
      (fun j hj k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk; exact hk_pos j (Finset.mem_Icc.mp hj).1 hltJ k hk
        · simp [idx', hltJ] at hk)
      (fun j hj k hk t _ => hA'_odd_all j hj k hk t)
      (fun j hj k hk t _ => hB'_even_all j hj k hk t)
      (fun j hj k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk
          exact (hA_cd j (Finset.mem_Icc.mp hj).1 hltJ k hk).congr fun t ht => by simp [A', ht]
        · simp [idx', hltJ] at hk)
      (fun j hj k hk => by
        by_cases hltJ : j < J
        · simp only [idx', hltJ, ↓reduceIte] at hk
          exact (hB_cd j (Finset.mem_Icc.mp hj).1 hltJ k hk).congr fun t ht => by simp [B', ht]
        · simp [idx', hltJ] at hk)
      hZc''_sm (fun _ _ => hB_nn) hZc''_B hSmall' hM0_d hu
    -- Note that on `y ∈ P.E`, `torusModeOp P k (A' j k) (B' j k) (x, y) = torusModeOp P k (A j k) (B j k) (x, y)`
    -- and `torusForcing ϱ d P Zc'' j (x, y) = torusForcing ϱ d P Zc' j (x, y)`!
    have hmode_congr : ∀ j ∈ Finset.Icc 1 J, ∀ k ∈ idx' j, ∀ x : ℝ,
        torusModeOp P k (A' j k) (B' j k) (x, y) = torusModeOp P k (A j k) (B j k) (x, y) := fun j _ k _ x => by
      unfold torusModeOp Shear.God Shear.Gev torusShear
      dsimp only
      have hA_y : A' j k y = A j k y := by simp [A', hy]
      have hB_y : B' j k y = B j k y := by simp [B', hy]
      have hI_B : ∫ t in P.lo..P.hi, (gkerT (k : ℝ) (|y| - t) - gkerT (k : ℝ) (|y| + t)) * (P.φ t ^ 2 * B' j k t) =
          ∫ t in P.lo..P.hi, (gkerT (k : ℝ) (|y| - t) - gkerT (k : ℝ) (|y| + t)) * (P.φ t ^ 2 * B j k t) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le hlt.le] at ht
          have htE : t ∈ P.E := ⟨by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.1,
            by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.2⟩
          simp [B', htE]
      have hI_A : ∫ t in P.lo..P.hi, (gkerT (k : ℝ) (|y| - t) + gkerT (k : ℝ) (|y| + t)) * (P.φ t ^ 2 * A' j k t) =
          ∫ t in P.lo..P.hi, (gkerT (k : ℝ) (|y| - t) + gkerT (k : ℝ) (|y| + t)) * (P.φ t ^ 2 * A j k t) :=
        intervalIntegral.integral_congr fun t ht => by
          rw [uIcc_of_le hlt.le] at ht
          have htE : t ∈ P.E := ⟨by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.1,
            by rw [abs_of_pos (lt_of_lt_of_le hlo ht.1)]; exact ht.2⟩
          simp [A', htE]
      rw [hA_y, hB_y, hI_B, hI_A]
    have hforc_congr : ∀ j ∈ Finset.Icc 2 J, ∀ x : ℝ,
        torusForcing ϱ d P Zc'' j (x, y) = torusForcing ϱ d P Zc' j (x, y) := fun j hj x => by
      have hdx_eq : ∀ k ∈ Finset.Icc 1 J, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
          deriv (fun t => Zc'' k (t, q.2)) q.1 = deriv (fun t => Zc' k (t, q.2)) q.1 := fun k hk q hq => by
        have hfn : (fun t => Zc'' k (t, q.2)) = fun t => Zc' k (t, q.2) :=
          funext fun t => hZc''_eq_on k hk (t, q.2) hq
        rw [hfn]
      unfold torusForcing
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun k hk => ?_
        have hαi : ∀ i : Fin p, α i ∈ Finset.Icc 1 J := fun i =>
          Finset.Icc_subset_Icc_right (by have := (Finset.mem_Icc.mp hj).2; omega) (Fintype.mem_piFinset.mp hα i)
        have hkJ : k ∈ Finset.Icc 1 J :=
          Finset.Icc_subset_Icc_right (by have := (Finset.mem_Icc.mp hj).2; omega) hk
        split_ifs
        · have hc1 : multiOpCut ϱ d P p (fun i => Zc'' (α i)) (fun q => deriv (fun t => Zc'' k (t, q.2)) q.1) (x, y) =
              multiOpCut ϱ d P p (fun i => Zc' (α i)) (fun q => deriv (fun t => Zc' k (t, q.2)) q.1) (x, y) := by
            unfold multiOpCut
            refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
            refine setIntegral_congr_fun (measurableSet_E hlo) fun y' hy' => ?_
            have hpr : ∏ i : Fin p, (Zc'' (α i) (x, y) - Zc'' (α i) (x', y')) =
                ∏ i : Fin p, (Zc' (α i) (x, y) - Zc' (α i) (x', y')) :=
              Finset.prod_congr rfl fun i _ => by
                rw [hZc''_eq_on (α i) (hαi i) (x, y) hy, hZc''_eq_on (α i) (hαi i) (x', y') hy']
            dsimp only
            rw [hpr, hdx_eq k hkJ (x', y') hy']
          have hc2 : multiOpCut ϱ d P p (fun i => Zc'' (α i)) (fun _ => 1) (x, y) =
              multiOpCut ϱ d P p (fun i => Zc' (α i)) (fun _ => 1) (x, y) := by
            unfold multiOpCut
            refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x' => ?_)
            refine setIntegral_congr_fun (measurableSet_E hlo) fun y' hy' => ?_
            have hpr : ∏ i : Fin p, (Zc'' (α i) (x, y) - Zc'' (α i) (x', y')) =
                ∏ i : Fin p, (Zc' (α i) (x, y) - Zc' (α i) (x', y')) :=
              Finset.prod_congr rfl fun i _ => by
                rw [hZc''_eq_on (α i) (hαi i) (x, y) hy, hZc''_eq_on (α i) (hαi i) (x', y') hy']
            rw [hpr]
          have hc3 : multiOpFar ϱ d P p (fun i => Zc'' (α i)) (x, y) =
              multiOpFar ϱ d P p (fun i => Zc' (α i)) (x, y) := by
            unfold multiOpFar
            refine congrArg Neg.neg (intervalIntegral.integral_congr fun x' _ => ?_)
            refine setIntegral_congr_fun (measurableSet_E hlo) fun y' hy' => ?_
            have hpr : ∏ i : Fin p, (Zc'' (α i) (x, y) - Zc'' (α i) (x', y')) =
                ∏ i : Fin p, (Zc' (α i) (x, y) - Zc' (α i) (x', y')) :=
              Finset.prod_congr rfl fun i _ => by
                rw [hZc''_eq_on (α i) (hαi i) (x, y) hy, hZc''_eq_on (α i) (hαi i) (x', y') hy']
            rw [hpr]
          rw [hc1, hc2, hc3, hdx_eq k hkJ (x, y) hy]
        · rfl
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun α hα => ?_
        have hαi : ∀ i : Fin p, α i ∈ Finset.Icc 1 J := fun i =>
          Finset.Icc_subset_Icc_right (by have := (Finset.mem_Icc.mp hj).2; omega) (Fintype.mem_piFinset.mp hα i)
        split_ifs
        · refine congrArg Prod.snd ?_
          unfold multiOpFar
          refine congrArg Neg.neg (intervalIntegral.integral_congr fun x' _ => ?_)
          refine setIntegral_congr_fun (measurableSet_E hlo) fun y' hy' => ?_
          have hpr : ∏ i : Fin p, (Zc'' (α i) (x, y) - Zc'' (α i) (x', y')) =
              ∏ i : Fin p, (Zc' (α i) (x, y) - Zc' (α i) (x', y')) :=
            Finset.prod_congr rfl fun i _ => by
              rw [hZc''_eq_on (α i) (hαi i) (x, y) hy, hZc''_eq_on (α i) (hαi i) (x', y') hy']
          rw [hpr]
        · rfl
    -- Bound `torusPolyTail ϱ d P J Zc'' r` by `Mtail * r^(J + 1)` and `torusRemTerm ϱ d P J Z'` by `Mrem * r^(J + 1)`!
    have h1_cm : CmLe P 0 (fun _ : ℝ × ℝ => (1 : ℝ)) 1 :=
      ⟨contDiffOn_const, fun i hi _ _ => by rcases Nat.le_zero.mp hi with rfl; simp⟩
    have htail_cm : CmLe P 0 (torusPolyTail ϱ d P J Zc'' r) (Mtail * r ^ (J + 1)) := by
      have ht1 : ∀ p ∈ Finset.Icc 1 J,
          ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J),
          ∀ k ∈ Finset.Icc 1 J,
            CmLe P 0 (fun q => if J < (∑ i : Fin p, α i) + k then
                r ^ ((∑ i : Fin p, α i) + k) *
                  (multiOpCut ϱ d P p (fun i => Zc'' (α i)) (fun w => deriv (fun x => Zc'' k (x, w.2)) w.1) q -
                    (multiOpCut ϱ d P p (fun i => Zc'' (α i)) (fun _ => 1) q +
                      (multiOpFar ϱ d P p (fun i => Zc'' (α i)) q).1) *
                      deriv (fun x => Zc'' k (x, q.2)) q.1)
              else 0) ((2 * Cmax1 + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1)) := fun p hp α hα k hk => by
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
        have hpJ : p ≤ J := (Finset.mem_Icc.mp hp).2
        have hαi : ∀ i : Fin p, α i ∈ Finset.Icc 1 J := fun i => Fintype.mem_piFinset.mp hα i
        by_cases hgt : J < (∑ i : Fin p, α i) + k
        · simp only [hgt, ↓reduceIte]
          have hm1 := hCcut ⟨p, hp1⟩ _ (fun _ => B₀) _ B₀ (fun _ => hB_nn) hB_nn
            (fun i => hZc''_B (α i) (hαi i)) (CmLe_deriv_x hlo hlt (hZc''_B k hk))
          have hm2 := hCcut ⟨p, hp1⟩ _ (fun _ => B₀) _ 1 (fun _ => hB_nn) zero_le_one (fun i => hZc''_B (α i) (hαi i)) h1_cm
          have hm3 := (hCfar p _ (fun _ => B₀) (fun _ => hB_nn) (fun i => CmLe_of_le (Nat.zero_le 1) (hZc''_B (α i) (hαi i)))).1
          have h23_mul := CmLe_mul hlo hlt
            (add_nonneg (mul_nonneg (mul_nonneg (hCcut_pos ⟨p, hp1⟩).le (Finset.prod_nonneg fun _ _ => hB_nn)) zero_le_one)
              (mul_nonneg (hCfar_pos p).le (Finset.prod_nonneg fun _ _ => hB_nn)))
            hB_nn (CmLe_add hlo hlt hm2 hm3) (CmLe_deriv_x hlo hlt (hZc''_B k hk))
          refine CmLe_mono ?_ (CmLe_const_mul hlo hlt (r ^ ((∑ i : Fin p, α i) + k)) (CmLe_sub hlo hlt hm1 h23_mul))
          rw [abs_of_pos (pow_pos hr0 _)]
          have hC_le : Ccut ⟨p, hp1⟩ + Cfar p ≤ Cmax1 := by
            have h1 := Finset.single_le_sum (f := fun q => if hq : 1 ≤ q then Ccut ⟨q, hq⟩ + Cfar q else 0)
              (fun q _ => by split_ifs with hq; linarith [hCcut_pos ⟨q, hq⟩, hCfar_pos q]; exact le_rfl) hp
            simpa only [hp1, ↓reduceDIte] using h1
          have hprod : (∏ _ : Fin p, B₀) * B₀ = B₀ ^ (p + 1) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ]
          have hB_pow : B₀ ^ (p + 1) ≤ (1 + B₀) ^ (J + 1) :=
            (pow_le_pow_left₀ hB_nn (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
          have hr_pow : r ^ ((∑ i : Fin p, α i) + k) ≤ r ^ (J + 1) :=
            pow_le_pow_of_le_one hr0.le hr1 (by omega)
          have hrew : r ^ ((∑ i : Fin p, α i) + k) * (Ccut ⟨p, hp1⟩ * (∏ _ : Fin p, B₀) * B₀ +
              2 ^ 0 * (Ccut ⟨p, hp1⟩ * (∏ _ : Fin p, B₀) * 1 + Cfar p * ∏ _ : Fin p, B₀) * B₀) =
              (2 * Ccut ⟨p, hp1⟩ + Cfar p) * B₀ ^ (p + 1) * r ^ ((∑ i : Fin p, α i) + k) := by
            rw [show Ccut ⟨p, hp1⟩ * (∏ _ : Fin p, B₀) * B₀ +
                2 ^ 0 * (Ccut ⟨p, hp1⟩ * (∏ _ : Fin p, B₀) * 1 + Cfar p * ∏ _ : Fin p, B₀) * B₀ =
                (2 * Ccut ⟨p, hp1⟩ + Cfar p) * ((∏ _ : Fin p, B₀) * B₀) by ring, hprod]; ring
          rw [hrew]
          exact mul_le_mul (mul_le_mul (by linarith [hCfar_pos p]) hB_pow (by positivity) (by positivity))
            hr_pow (by positivity) (by positivity)
        · simp only [hgt, ↓reduceIte]; exact CmLe_zero 0 (by positivity)
      have ht2 : ∀ p ∈ Finset.Icc 2 J,
          ∀ α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J),
            CmLe P 0 (fun q => if J < (∑ i : Fin p, α i) then
                r ^ (∑ i : Fin p, α i) * (multiOpFar ϱ d P p (fun i => Zc'' (α i)) q).2 else 0)
              ((Cmax2 + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1)) := fun p hp α hα => by
        have hpJ : p ≤ J := (Finset.mem_Icc.mp hp).2
        have hαi : ∀ i : Fin p, α i ∈ Finset.Icc 1 J := fun i => Fintype.mem_piFinset.mp hα i
        by_cases hgt : J < (∑ i : Fin p, α i)
        · simp only [hgt, ↓reduceIte]
          have hm := (hCfar p _ (fun _ => B₀) (fun _ => hB_nn) (fun i => CmLe_of_le (Nat.zero_le 1) (hZc''_B (α i) (hαi i)))).2
          refine CmLe_mono ?_ (CmLe_const_mul hlo hlt (r ^ (∑ i : Fin p, α i)) hm)
          rw [abs_of_pos (pow_pos hr0 _), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hC_le : Cfar p ≤ Cmax2 + 1 :=
            (Finset.single_le_sum (fun q _ => (hCfar_pos q).le) hp).trans (by linarith)
          have hB_pow : B₀ ^ p ≤ (1 + B₀) ^ (J + 1) :=
            (pow_le_pow_left₀ hB_nn (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))
          have hr_pow : r ^ (∑ i : Fin p, α i) ≤ r ^ (J + 1) := pow_le_pow_of_le_one hr0.le hr1 (by omega)
          calc r ^ (∑ i : Fin p, α i) * (Cfar p * B₀ ^ p) = Cfar p * B₀ ^ p * r ^ (∑ i : Fin p, α i) := by ring
            _ ≤ (Cmax2 + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1) :=
                mul_le_mul (mul_le_mul hC_le hB_pow (by positivity) (by positivity)) hr_pow (by positivity) (by positivity)
        · simp only [hgt, ↓reduceIte]; exact CmLe_zero 0 (by positivity)
      have hs1 := CmLe_sum hlo hlt (Finset.Icc 1 J) _ _ fun p hp =>
        CmLe_sum hlo hlt (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J)) _ _ fun α hα =>
          CmLe_sum hlo hlt (Finset.Icc 1 J) _ _ fun k hk => ht1 p hp α hα k hk
      have hs2 := CmLe_sum hlo hlt (Finset.Icc 2 J) _ _ fun p hp =>
        CmLe_sum hlo hlt (Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J)) _ _ fun α hα => ht2 p hp α hα
      refine CmLe_mono ?_ (CmLe_add hlo hlt hs1 hs2)
      have h1 : (∑ p ∈ Finset.Icc 1 J, ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J),
          ∑ _k ∈ Finset.Icc 1 J, (2 * Cmax1 + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1)) =
          N1 * ((2 * Cmax1 + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1)) := by simp only [N1, Finset.sum_mul, one_mul]
      have h2 : (∑ p ∈ Finset.Icc 2 J, ∑ _α ∈ Fintype.piFinset (fun _ : Fin p => Finset.Icc 1 J),
          (Cmax2 + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1)) =
          N2 * ((Cmax2 + 1) * (1 + B₀) ^ (J + 1) * r ^ (J + 1)) := by simp only [N2, Finset.sum_mul, one_mul]
      rw [h1, h2]; dsimp only [Mtail]; exact le_of_eq (by ring)
    have hrem_cm : CmLe P 0 (torusRemTerm ϱ d P J Z') (Mrem * r ^ (J + 1)) := by
      have h1 := (htr μ hμ (L := 1) (r := r) (B := B₀) le_rfl hr0 (by simpa using hr1) hB_nn (Zc := Zc'')
        (fun j hj => by simpa only [one_pow, mul_one] using hZc''_B j hj)).2 hSmall' hM0_d
      simpa only [Mrem, add_zero] using h1
    -- Integrate the Taylor identity over `x ∈ [0, 2π]`!
    have hmode_int : ∀ j ∈ Finset.Icc 1 J, IntervalIntegrable
        (fun x => ∑ k ∈ idx' j, torusModeOp P k (A j k) (B j k) (x, y)) volume 0 (2 * π) := fun j _ => by
      have hcont : Continuous (fun x => ∑ k ∈ idx' j, torusModeOp P k (A j k) (B j k) (x, y)) := by
        induction (idx' j) using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert k s hk ih =>
          have heq : (fun x => ∑ l ∈ insert k s, torusModeOp P l (A j l) (B j l) (x, y)) =
              fun x => torusModeOp P k (A j k) (B j k) (x, y) + ∑ l ∈ s, torusModeOp P l (A j l) (B j l) (x, y) :=
            funext fun x => Finset.sum_insert hk
          rw [heq]
          have hc1 : Continuous (fun x => torusModeOp P k (A j k) (B j k) (x, y)) := by
            unfold torusModeOp; dsimp only; fun_prop
          exact hc1.add ih
      exact hcont.intervalIntegrable _ _
    have hforc_int : ∀ j ∈ Finset.Icc 1 J, IntervalIntegrable
        (fun x => if 2 ≤ j then torusForcing ϱ d P Zc' j (x, y) else 0) volume 0 (2 * π) := fun j hj => by
      by_cases hj2 : 2 ≤ j
      · simp only [hj2, ↓reduceIte]
        obtain ⟨Cf, _, hCf⟩ := torusForcing_CmLe ϱ hF j 0 hj2
        have hcm := hCf μ hμ le_rfl hB_nn fun i hi1 hij => by
          have hiJ : i ∈ Finset.Icc 1 J := Finset.mem_Icc.mpr ⟨hi1, by have := (Finset.mem_Icc.mp hj).2; omega⟩
          simpa only [one_pow, mul_one] using hZc'_B i hiJ
        exact (hcm.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩).intervalIntegrable _ _
      · simp only [hj2, ↓reduceIte]; exact intervalIntegrable_const
    have htail_int : IntervalIntegrable (fun x => torusPolyTail ϱ d P J Zc'' r (x, y)) volume 0 (2 * π) :=
      (htail_cm.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩).intervalIntegrable _ _
    have hrem_int : IntervalIntegrable (fun x => torusRemTerm ϱ d P J Z' (x, y)) volume 0 (2 * π) :=
      (hrem_cm.1.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨trivial, hy⟩).intervalIntegrable _ _
    have hpt_eq : ∀ x : ℝ, graphRHS 1 0 (fun _ => 0) u Z' (x, y) =
        (∑ j ∈ Finset.Icc 1 J, r ^ j *
          ((∑ k ∈ idx' j, torusModeOp P k (A j k) (B j k) (x, y)) +
            if 2 ≤ j then torusForcing ϱ d P Zc' j (x, y) else 0)) +
        (torusPolyTail ϱ d P J Zc'' r (x, y) + torusRemTerm ϱ d P J Z' (x, y)) := fun x => by
      rw [htaylor (x, y) hy]
      have hlin_c : ∑ j ∈ Finset.Icc 1 J, r ^ j * ∑ k ∈ idx' j, torusModeOp P k (A' j k) (B' j k) (x, y) =
          ∑ j ∈ Finset.Icc 1 J, r ^ j * ∑ k ∈ idx' j, torusModeOp P k (A j k) (B j k) (x, y) :=
        Finset.sum_congr rfl fun j hj => congrArg (r ^ j * ·) (Finset.sum_congr rfl fun k hk => hmode_congr j hj k hk x)
      have hforc_c : ∑ j ∈ Finset.Icc 2 J, r ^ j * torusForcing ϱ d P Zc'' j (x, y) =
          ∑ j ∈ Finset.Icc 1 J, r ^ j * (if 2 ≤ j then torusForcing ϱ d P Zc' j (x, y) else 0) := by
        have h12 : Finset.Icc 1 J = insert 1 (Finset.Icc 2 J) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h12, Finset.sum_insert (by simp : (1 : ℕ) ∉ Finset.Icc 2 J)]
        simp only [show ¬(2 ≤ (1 : ℕ)) by omega, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
        simp only [hj2, ↓reduceIte, hforc_congr j hj x]
      rw [hlin_c, hforc_c]
      have hdist : (∑ j ∈ Finset.Icc 1 J, r ^ j * ∑ k ∈ idx' j, torusModeOp P k (A j k) (B j k) (x, y)) +
            ∑ j ∈ Finset.Icc 1 J, r ^ j * (if 2 ≤ j then torusForcing ϱ d P Zc' j (x, y) else 0) =
          ∑ j ∈ Finset.Icc 1 J, r ^ j *
            ((∑ k ∈ idx' j, torusModeOp P k (A j k) (B j k) (x, y)) +
              if 2 ≤ j then torusForcing ϱ d P Zc' j (x, y) else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hdist, add_assoc]
    have h02pi : (0 : ℝ) ≤ 2 * π := by positivity
    have hpoly_int1 : IntegrableOn (fun x => ∑ j ∈ Finset.Icc 1 J, r ^ j *
          ((∑ k ∈ idx' j, torusModeOp P k (A j k) (B j k) (x, y)) +
            if 2 ≤ j then torusForcing ϱ d P Zc' j (x, y) else 0)) (Ioc (0 : ℝ) (2 * π)) volume :=
      integrable_finset_sum' (Finset.Icc 1 J) _ fun j hj =>
        ((hmode_int j hj).add (hforc_int j hj)).1.const_mul (r ^ j)
    simp_rw [hpt_eq] at hzero_y
    rw [intervalIntegral.integral_of_le h02pi,
      integral_add hpoly_int1 (htail_int.add hrem_int).1,
      integral_finset_sum' (Finset.Icc 1 J) _ fun j hj => ((hmode_int j hj).add (hforc_int j hj)).1.const_mul (r ^ j)] at hzero_y
    have hsum_c : (∑ j ∈ Finset.Icc 1 J, ∫ x in Ioc (0 : ℝ) (2 * π), r ^ j *
          ((∑ k ∈ idx' j, torusModeOp P k (A j k) (B j k) (x, y)) +
            if 2 ≤ j then torusForcing ϱ d P Zc' j (x, y) else 0)) =
        ∑ j ∈ Finset.Icc 1 J, c_coeff j * r ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_of_le h02pi, intervalIntegral.integral_const_mul]; dsimp only [c_coeff]; ring
    rw [hsum_c, ← intervalIntegral.integral_of_le h02pi] at hzero_y
    have heq_neg : ∑ j ∈ Finset.Icc 1 J, c_coeff j * r ^ j =
        -(∫ x in (0 : ℝ)..(2 * π), (torusPolyTail ϱ d P J Zc'' r (x, y) + torusRemTerm ϱ d P J Z' (x, y))) := by
      linarith
    rw [heq_neg, abs_neg]
    calc |∫ x in (0 : ℝ)..(2 * π), (torusPolyTail ϱ d P J Zc'' r (x, y) + torusRemTerm ϱ d P J Z' (x, y))|
        ≤ ∫ x in (0 : ℝ)..(2 * π), |torusPolyTail ϱ d P J Zc'' r (x, y) + torusRemTerm ϱ d P J Z' (x, y)| :=
          intervalIntegral.abs_integral_le_integral_abs h02pi
      _ ≤ ∫ _ in (0 : ℝ)..(2 * π), (Mtail + Mrem) * r ^ (J + 1) := by
          refine intervalIntegral.integral_mono_on h02pi (htail_int.add hrem_int).abs intervalIntegrable_const fun x _ => ?_
          have h1 : |torusPolyTail ϱ d P J Zc'' r (x, y)| ≤ Mtail * r ^ (J + 1) := by
            have := htail_cm.2 0 le_rfl (x, y) ⟨trivial, hy⟩
            rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
          have h2 : |torusRemTerm ϱ d P J Z' (x, y)| ≤ Mrem * r ^ (J + 1) := by
            have := hrem_cm.2 0 le_rfl (x, y) ⟨trivial, hy⟩
            rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
          exact (abs_add_le _ _).trans (by linarith)
      _ = Mbig * r ^ (J + 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; simp only [Mbig]; ring
  exact poly_coeffs_eq_zero_of_bigO hr₀_pos hbigO J (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

end SQG.WaveTorusTaylor
