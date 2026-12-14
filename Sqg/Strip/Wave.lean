/-
`sqg.tex`, Section 8 (`s:wave`, lines 1503–1579): a slowly growing perturbation.

Here `B = 0`, `λ = λ_f`, the self-induced velocity is the full one and `N = 1`. For the square
torus `λ_f = 1` and the profile is the one of `square_tuning` (Section 7.5).

* the tuned frequency (`Tuned`, from (e:tuning));
* the first harmonic `Z₁ = -Re(e^{ix} F(y))` of (e:firstharmonic), its symmetry, its bounds;
* the sign (e:saddlepositive) and the velocity derivative (e:saddlesign);
* Lemma `l:series`: an approximate solution to any fixed order.
-/
import Sqg.Strip.Wave.Series

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-! ### The tuned frequency -/

/-- `λ_f` is the frequency of (e:tuning) for the level `L`: `z(λ_f, 0) = μ = L^{-12}`, with `λ_f`
in the upper half of the interval of instability (which excludes the solutions near zero). -/
structure Tuned (S : Shear) (L lamf : ℝ) (q Pv : ℝ → ℝ) : Prop where
  crit : S.IsCritical lamf 0 (L ^ 12)⁻¹ q Pv
  near : S.lamC / 2 ≤ lamf
  lt : lamf < S.lamC

/-- **The frequency `λ_f(L)` exists for `L` large, and `λ_c - λ_f ≍ L^{-24}`.**
REAL PROOF from `tuning_weak`. -/
theorem exists_tuned {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ c' C' L₀ : ℝ, 0 < c' ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∃ lamf q Pv, Tuned S L lamf q Pv ∧
        c' * ((L ^ 12)⁻¹) ^ 2 ≤ S.lamC - lamf ∧ S.lamC - lamf ≤ C' * ((L ^ 12)⁻¹) ^ 2 := by
  obtain ⟨c', C', μ₀, hc', hμ₀, h⟩ := tuning_weak hS
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  -- choose `L₀ ≥ 1` with `L₀^{-12} ≤ μ₀` and `C' L₀^{-24} ≤ λ_c/2`
  set L₀ := max 1 (max μ₀⁻¹ (2 * |C'| / S.lamC)) with hL₀
  refine ⟨c', C', L₀, hc', le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLμ : μ₀⁻¹ ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hLC : 2 * |C'| / S.lamC ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hL0 : 0 < L := by linarith
  have hpow : L ≤ L ^ 12 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
  have hμpos : 0 < (L ^ 12)⁻¹ := by positivity
  have hμle : (L ^ 12)⁻¹ ≤ L⁻¹ := inv_anti₀ hL0 hpow
  have hμ1 : (L ^ 12)⁻¹ ≤ 1 := hμle.trans (inv_le_one_of_one_le₀ hL1)
  have hμμ₀ : (L ^ 12)⁻¹ ≤ μ₀ := by
    refine hμle.trans ?_
    rw [inv_le_comm₀ hL0 hμ₀]
    exact hLμ
  obtain ⟨lamf, hlam0, hlamlt, hlow, hupp, q, Pv, hcr⟩ := h _ hμpos hμμ₀
  refine ⟨lamf, q, Pv, ⟨hcr, ?_, hlamlt⟩, hlow, hupp⟩
  -- `λ_c - λ_f ≤ C' μ² ≤ |C'| / L ≤ λ_c / 2`
  have h1 : ((L ^ 12)⁻¹) ^ 2 ≤ L⁻¹ := by
    calc ((L ^ 12)⁻¹) ^ 2 = (L ^ 12)⁻¹ * (L ^ 12)⁻¹ := sq _
      _ ≤ L⁻¹ * 1 := mul_le_mul hμle hμ1 hμpos.le (by positivity)
      _ = L⁻¹ := mul_one _
  have h2 : C' * ((L ^ 12)⁻¹) ^ 2 ≤ |C'| * L⁻¹ :=
    (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
  have h3 : |C'| * L⁻¹ ≤ S.lamC / 2 := by
    rw [div_le_iff₀ hlc] at hLC
    rw [← div_eq_mul_inv, div_le_iff₀ hL0]
    linarith
  linarith

/-! ### The first harmonic, (e:firstharmonic) -/

/-- The real part of `F = G_κ(φ v₊)/(U - iμ)`, `v₊ = μ(q + i sg P)`, on the labels. Here
`G_κ(φ v₊)(y) = μ (a(y) + i b(y))` with `a = G_κ(φ q)` even and `b = G_κ(φ sg P)` odd. -/
def waveFre (S : Shear) (κ μ : ℝ) (q Pv : ℝ → ℝ) (y : ℝ) : ℝ :=
  μ * (S.Gev κ (fun t => S.P.φ t * q t) |y| * S.U y -
      μ * (Real.sign y * S.God κ (fun t => S.P.φ t * Pv t) |y|)) / (S.U y ^ 2 + μ ^ 2)

/-- The imaginary part of `F`. -/
def waveFim (S : Shear) (κ μ : ℝ) (q Pv : ℝ → ℝ) (y : ℝ) : ℝ :=
  μ * (Real.sign y * S.God κ (fun t => S.P.φ t * Pv t) |y| * S.U y +
      μ * S.Gev κ (fun t => S.P.φ t * q t) |y|) / (S.U y ^ 2 + μ ^ 2)

/-- `Z₁(x, y) = -Re(e^{ix} F(y))`, (e:firstharmonic). -/
def Z1 (S : Shear) (κ μ : ℝ) (q Pv : ℝ → ℝ) (a : ℝ × ℝ) : ℝ :=
  -(cos a.1 * waveFre S κ μ q Pv a.2) + sin a.1 * waveFim S κ μ q Pv a.2

/-- The number `G_{λ_f}(pF)(0) = G_{λ_f}(φ v₊)(0)` of (e:saddlepositive); it is real because the
imaginary part is odd. -/
def saddleCoeff (S : Shear) (κ μ : ℝ) (q : ℝ → ℝ) : ℝ :=
  μ * S.Gev κ (fun t => S.P.φ t * q t) 0

/-- REAL PROOF: `F(-y) = -conj F(y)` when `U` is odd. -/
theorem waveF_parity (S : Shear) (hU : ∀ y, S.U (-y) = -S.U y) (κ μ : ℝ) (q Pv : ℝ → ℝ)
    (y : ℝ) :
    waveFre S κ μ q Pv (-y) = -waveFre S κ μ q Pv y ∧
      waveFim S κ μ q Pv (-y) = waveFim S κ μ q Pv y := by
  have hs : Real.sign (-y) = -Real.sign y := Real.sign_neg
  unfold waveFre waveFim
  rw [hU y, abs_neg, hs, neg_sq]
  constructor
  · rw [← neg_div]
    congr 1
    ring
  · congr 1
    ring

/-- REAL PROOF: `Z₁(-x, -y) = -Z₁(x, y)` (line 1515). -/
theorem Z1_odd (S : Shear) (hU : ∀ y, S.U (-y) = -S.U y) (κ μ : ℝ) (q Pv : ℝ → ℝ) :
    OddGraph (Z1 S κ μ q Pv) := by
  intro a
  obtain ⟨h1, h2⟩ := waveF_parity S hU κ μ q Pv a.2
  simp only [Z1, Prod.fst_neg, Prod.snd_neg, cos_neg, sin_neg, h1, h2]
  ring

section Strip

variable {S : Shear} {c C : ℝ}

/-- `sg φ F = v₊` (line 1515): the weighted first harmonic is the growing eigenvector. -/
theorem wave_weighted (hS : GoodShear S c C) (L lamf : ℝ) (q Pv : ℝ → ℝ)
    (h : Tuned S L lamf q Pv) :
    ∀ᵐ y ∂(volume.restrict S.P.Eplus),
      S.P.φ y * waveFre S lamf (L ^ 12)⁻¹ q Pv y = (L ^ 12)⁻¹ * q y ∧
      S.P.φ y * waveFim S lamf (L ^ 12)⁻¹ q Pv y = (L ^ 12)⁻¹ * Pv y := by
  have hmem : ∀ᵐ y ∂(volume.restrict S.P.Eplus), y ∈ S.P.Eplus :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hmem, h.crit.eqD, h.crit.eqK] with y hy hD hK
  have hy_pos : 0 < y := lt_of_lt_of_le hS.strip.lo_pos hy.1
  have hU_pos : 0 < S.U y := lt_of_lt_of_le hS.c_pos (hS.U_lower y hy)
  have hUB : |S.UB 0 y| = S.U y := by
    simp only [Shear.UB, zero_mul, add_zero, abs_of_pos hU_pos]
  have habs : |y| = y := abs_of_pos hy_pos
  have hsign : Real.sign y = 1 := Real.sign_of_pos hy_pos
  simp only [Shear.opD, Shear.opK, hUB] at hD hK
  set μ : ℝ := (L ^ 12)⁻¹
  set a : ℝ := S.Gev lamf (fun t => S.P.φ t * q t) y
  set b : ℝ := S.God lamf (fun t => S.P.φ t * Pv t) y
  have hφa : S.P.φ y * a = S.U y * q y + μ * Pv y := by linarith
  have hφb : S.P.φ y * b = S.U y * Pv y - μ * q y := by linarith
  have hden : S.U y ^ 2 + μ ^ 2 ≠ 0 := by positivity
  unfold waveFre waveFim
  rw [habs, hsign, one_mul]
  change S.P.φ y * (μ * (a * S.U y - μ * b) / (S.U y ^ 2 + μ ^ 2)) = μ * q y ∧
    S.P.φ y * (μ * (b * S.U y + μ * a) / (S.U y ^ 2 + μ ^ 2)) = μ * Pv y
  constructor
  · rw [mul_div_assoc', div_eq_iff hden]
    linear_combination μ * S.U y * hφa - μ ^ 2 * hφb
  · rw [mul_div_assoc', div_eq_iff hden]
    linear_combination μ * S.U y * hφb + μ ^ 2 * hφa

/-- `𝓛_{λ_f, 0} Z₁ = h Z₁` with `h = λ_f μ` (line 1515). -/
theorem Z1_eigen (ϱ : GevreyBump) (hS : GoodShear S c C) (L lamf : ℝ) (q Pv : ℝ → ℝ)
    (h : Tuned S L lamf q Pv) (a : ℝ × ℝ) (ha : a.2 ∈ S.P.E) :
    flatL ϱ S.P lamf 0 (Z1 S lamf (L ^ 12)⁻¹ q Pv) a =
      lamf * (L ^ 12)⁻¹ * Z1 S lamf (L ^ 12)⁻¹ q Pv a := by
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hab : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hlam_pos : 0 < lamf := by linarith [h.near, h.lt]
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ_pos : 0 < μ := h.crit.z_pos
  -- `S.U` is odd (directly from `hS.hU` and `stripU`)
  have hU_odd : ∀ y : ℝ, S.U (-y) = -S.U y := by
    intro y
    rw [hS.hU]
    unfold stripU
    have hneg := integral_neg_eq_self (fun z : ℝ => log |-y - z| * S.P.p z) volume
    have hfn : (fun z : ℝ => log |-y - -z| * S.P.p (-z)) =
        fun z => -(log |y - z| * S.P.p z) := by
      funext z
      have habs : |-y - -z| = |y - z| := by
        rw [show -y - -z = -(y - z) by ring, abs_neg]
      have hp : S.P.p (-z) = -S.P.p z := by
        simp [Profile.p, Real.sign_neg, hS.strip.φ_even]
      rw [habs, hp]; ring
    rw [hfn, integral_neg] at hneg
    rw [← hneg]; ring
  set Fre : ℝ → ℝ := waveFre S lamf μ q Pv
  set Fim : ℝ → ℝ := waveFim S lamf μ q Pv
  -- Identify `graphAZ` at `Z = 0, B = 0, Φ = 0` with `S.U a.2`
  have hAZ : ∀ x : ℝ, graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) = S.U a.2 := by
    intro x
    have hphys : physScalar S.P lamf (fun _ => 0) = fun w => S.P.b w.2 := by
      funext w
      exact graphScalar_flat S.P hS.strip (lamf * w.1, w.2)
    simp only [graphAZ, graphA, selfVel, fullVel, hphys, add_zero, zero_mul, Prod.fst_zero]
    rw [(fullVel_flat ϱ S.P hS.strip (x / lamf, a.2)).limUnder_eq, hS.hU]
  -- Compute the first term of `flatL`
  have hterm1 : deriv (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) *
      Z1 S lamf μ q Pv (x, a.2)) a.1 =
      S.U a.2 * (sin a.1 * Fre a.2 + cos a.1 * Fim a.2) := by
    have hfn : (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) *
        Z1 S lamf μ q Pv (x, a.2)) =
        fun x => S.U a.2 * (-(cos x * Fre a.2) + sin x * Fim a.2) := by
      funext x; rw [hAZ x]; rfl
    rw [hfn]
    have hd : HasDerivAt (fun x => S.U a.2 * (-(cos x * Fre a.2) + sin x * Fim a.2))
        (S.U a.2 * (-(-sin a.1 * Fre a.2) + cos a.1 * Fim a.2)) a.1 :=
      ((((Real.hasDerivAt_cos a.1).mul_const (Fre a.2)).neg).add
        ((Real.hasDerivAt_sin a.1).mul_const (Fim a.2))).const_mul (S.U a.2)
    rw [hd.deriv]; ring
  -- Prepare `g_re = p * Fre` and `g_im = p * Fim` on `S.P.E`
  set g_re : ℝ → ℝ := fun y' => S.P.p y' * Fre y'
  set g_im : ℝ → ℝ := fun y' => S.P.p y' * Fim y'
  have hww := wave_weighted hS L lamf q Pv h
  have hgre_ae_pos : ∀ᵐ y' ∂(volume.restrict S.P.Eplus), g_re y' = μ * (S.P.φ y' * q y') := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hww] with y' hy' hwy'
    have hy0 : 0 < y' := lt_of_lt_of_le hlo hy'.1
    simp only [g_re, Profile.p, Real.sign_of_pos hy0, one_mul, sq]
    calc S.P.φ y' * S.P.φ y' * Fre y' = S.P.φ y' * (S.P.φ y' * Fre y') := by ring
      _ = S.P.φ y' * (μ * q y') := by rw [hwy'.1]
      _ = μ * (S.P.φ y' * q y') := by ring
  have hgim_ae_pos : ∀ᵐ y' ∂(volume.restrict S.P.Eplus), g_im y' = μ * (S.P.φ y' * Pv y') := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hww] with y' hy' hwy'
    have hy0 : 0 < y' := lt_of_lt_of_le hlo hy'.1
    simp only [g_im, Profile.p, Real.sign_of_pos hy0, one_mul, sq]
    calc S.P.φ y' * S.P.φ y' * Fim y' = S.P.φ y' * (S.P.φ y' * Fim y') := by ring
      _ = S.P.φ y' * (μ * Pv y') := by rw [hwy'.2]
      _ = μ * (S.P.φ y' * Pv y') := by ring
  have hgre_even : ∀ y' : ℝ, g_re (-y') = g_re y' := fun y' => by
    have hpar := (waveF_parity S hU_odd lamf μ q Pv y').1
    have hp : S.P.p (-y') = -S.P.p y' := by simp [Profile.p, Real.sign_neg, hS.strip.φ_even]
    simp only [g_re, Fre, hp, hpar]; ring
  have hgim_odd : ∀ y' : ℝ, g_im (-y') = -g_im y' := fun y' => by
    have hpar := (waveF_parity S hU_odd lamf μ q Pv y').2
    have hp : S.P.p (-y') = -S.P.p y' := by simp [Profile.p, Real.sign_neg, hS.strip.φ_even]
    simp only [g_im, Fim, hp, hpar]; ring
  -- `g_re, g_im ∈ L²(S.P.E)`
  obtain ⟨Cφ0, hCφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hS.strip.φ_smooth.continuous.continuousOn (s := S.P.Eplus))
  have hφ_abs : ∀ y' ∈ S.P.Eplus, |S.P.φ y'| ≤ Cφ0 := fun y' hy' => by
    simpa [Real.norm_eq_abs] using hCφ0 y' hy'
  have hφq_L2 : S.L2 (fun y' => μ * (S.P.φ y' * q y')) :=
    WaveKernel.L2_smul μ (WaveKernel.L2_mul_bdd hS.strip.φ_smooth.continuous.measurable.aestronglyMeasurable
      hφ_abs h.crit.q_L2)
  have hφP_L2 : S.L2 (fun y' => μ * (S.P.φ y' * Pv y')) :=
    WaveKernel.L2_smul μ (WaveKernel.L2_mul_bdd hS.strip.φ_smooth.continuous.measurable.aestronglyMeasurable
      hφ_abs h.crit.P_L2)
  have hgre_L2_pos : MemLp g_re 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
    hφq_L2.ae_eq (EventuallyEq.symm hgre_ae_pos)
  have hgim_L2_pos : MemLp g_im 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
    hφP_L2.ae_eq (EventuallyEq.symm hgim_ae_pos)
  have hmp_neg : MeasurePreserving (fun t : ℝ => -t)
      (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) (volume.restrict (Icc S.P.lo S.P.hi)) := by
    have hpre : (fun t : ℝ => -t) ⁻¹' Icc S.P.lo S.P.hi = Icc (-S.P.hi) (-S.P.lo) := by
      ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre]
    exact (Measure.measurePreserving_neg volume).restrict_preimage measurableSet_Icc
  have hgre_L2_neg : MemLp g_re 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := by
    have h1 := hgre_L2_pos.comp_measurePreserving hmp_neg
    refine h1.ae_eq (Eventually.of_forall fun t => hgre_even t)
  have hgim_L2_neg : MemLp g_im 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := by
    have h1 := (hgim_L2_pos.comp_measurePreserving hmp_neg).neg
    refine h1.ae_eq (Eventually.of_forall fun t => by simp [hgim_odd t])
  have hmemLp_union : ∀ (g : ℝ → ℝ),
      MemLp g 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) →
      MemLp g 2 (volume.restrict (Icc S.P.lo S.P.hi)) →
      MemLp g 2 (volume.restrict S.P.E) := by
    intro g hneg hpos
    rw [WaveCosine.profile_E_eq_union hlo]
    have hsm : AEStronglyMeasurable g
        (volume.restrict (Icc (-S.P.hi) (-S.P.lo) ∪ Icc S.P.lo S.P.hi)) :=
      aestronglyMeasurable_union_iff.mpr ⟨hneg.aestronglyMeasurable, hpos.aestronglyMeasurable⟩
    rw [memLp_two_iff_integrable_sq hsm]
    have h1 : IntegrableOn (fun y => g y ^ 2) (Icc (-S.P.hi) (-S.P.lo)) :=
      (memLp_two_iff_integrable_sq hneg.aestronglyMeasurable).mp hneg
    have h2 : IntegrableOn (fun y => g y ^ 2) (Icc S.P.lo S.P.hi) :=
      (memLp_two_iff_integrable_sq hpos.aestronglyMeasurable).mp hpos
    exact h1.union h2
  have hgre_L2 : MemLp g_re 2 (volume.restrict S.P.E) := hmemLp_union g_re hgre_L2_neg hgre_L2_pos
  have hgim_L2 : MemLp g_im 2 (volume.restrict S.P.E) := hmemLp_union g_im hgim_L2_neg hgim_L2_pos
  -- Compute `dxT` via `WaveCosine.dxT_flat_trig` (with `k = 1`)
  have hQ_eq : (fun r : ℝ × ℝ => S.P.p r.2 * Z1 S lamf μ q Pv r) =
      fun r : ℝ × ℝ => -(cos r.1 * g_re r.2) + sin r.1 * g_im r.2 := by
    funext r; simp only [Z1, g_re, g_im, Fre, Fim]; ring
  have hdxT := WaveCosine.dxT_flat_trig ϱ hS.strip hlam_pos (k := 1) le_rfl hgre_L2 hgim_L2 a ha
  simp only [Nat.cast_one, one_mul] at hdxT
  rw [← hQ_eq] at hdxT
  -- Identify the `P.E` integrals with `μ * S.Gev lamf (φ * q) |a.2|` and `sign a.2 * μ * S.God lamf (φ * Pv) |a.2|`
  have hgker_L2_E : MemLp (fun y' : ℝ => gker lamf (a.2 - y')) 2 (volume.restrict S.P.E) := by
    have hpow := WaveCosine.memLp_abs_sub_neg_third_E hlo hab ha
    refine (hpow.const_mul (WaveKernel.Cgker * lamf ^ (-(1 / 3 : ℝ)))).mono'
      ((WaveKernel.measurable_gker lamf).comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ y' : ℝ, y' ≠ a.2)] with y' hne
    have hv_ne : a.2 - y' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    rw [Real.norm_of_nonneg (WaveKernel.gker_nonneg _ _)]
    calc gker lamf (a.2 - y')
        ≤ WaveKernel.Cgker * (lamf * |a.2 - y'|) ^ (-(1 / 3 : ℝ)) :=
          WaveKernel.gker_le_rpow_neg_third hlam_pos hv_ne
      _ = WaveKernel.Cgker * lamf ^ (-(1 / 3 : ℝ)) * |a.2 - y'| ^ (-(1 / 3 : ℝ)) := by
          rw [Real.mul_rpow hlam_pos.le (abs_nonneg _)]; ring
  have hre_eval : ∫ y' in S.P.E, gker lamf (a.2 - y') * g_re y' =
      μ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2| := by
    rw [WaveCosine.setIntegral_E_eq hlo hab (f := fun y' => gker lamf (a.2 - y') * g_re y')
      (hgker_L2_E.integrable_mul hgre_L2)]
    unfold Shear.Gev
    rw [hS.hg, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hgre_ae_pos] with y' hy'
    rw [hgre_even y', hy']
    have hg_sym : gker lamf (a.2 - y') + gker lamf (a.2 - -y') =
        gker lamf (|a.2| - y') + gker lamf (|a.2| + y') := by
      rcases le_total 0 a.2 with h0 | h0
      · rw [abs_of_nonneg h0, sub_neg_eq_add]
      · rw [abs_of_nonpos h0, sub_neg_eq_add]
        have h1 : gker lamf (a.2 - y') = gker lamf (-a.2 + y') := by
          rw [← WaveKernel.gker_even lamf (a.2 - y')]; congr 1; ring
        have h2 : gker lamf (a.2 + y') = gker lamf (-a.2 - y') := by
          rw [← WaveKernel.gker_even lamf (a.2 + y')]; congr 1; ring
        rw [h1, h2]; ring
    linear_combination (μ * (S.P.φ y' * q y')) * hg_sym
  have him_eval : ∫ y' in S.P.E, gker lamf (a.2 - y') * g_im y' =
      Real.sign a.2 * μ * S.God lamf (fun t => S.P.φ t * Pv t) |a.2| := by
    rw [WaveCosine.setIntegral_E_eq hlo hab (f := fun y' => gker lamf (a.2 - y') * g_im y')
      (hgker_L2_E.integrable_mul hgim_L2)]
    unfold Shear.God
    rw [hS.hg, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
      setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hgim_ae_pos] with y' hy'
    rw [hgim_odd y', hy']
    have ha_ne : a.2 ≠ 0 := by
      intro h0; have := ha.1; rw [h0, abs_zero] at this; linarith
    have hg_anti : gker lamf (a.2 - y') - gker lamf (a.2 - -y') =
        Real.sign a.2 * (gker lamf (|a.2| - y') - gker lamf (|a.2| + y')) := by
      rcases lt_or_gt_of_ne ha_ne with h0 | h0
      · rw [abs_of_neg h0, Real.sign_of_neg h0, sub_neg_eq_add]
        have h1 : gker lamf (a.2 - y') = gker lamf (-a.2 + y') := by
          rw [← WaveKernel.gker_even lamf (a.2 - y')]; congr 1; ring
        have h2 : gker lamf (a.2 + y') = gker lamf (-a.2 - y') := by
          rw [← WaveKernel.gker_even lamf (a.2 + y')]; congr 1; ring
        rw [h1, h2]; ring
      · rw [abs_of_pos h0, Real.sign_of_pos h0, sub_neg_eq_add]; ring
    linear_combination (μ * (S.P.φ y' * Pv y')) * hg_anti
  -- Assemble `flatL` and close by exact pointwise algebra
  unfold flatL linF
  have hdiv0 : divΦ lamf (fun _ => 0) (a.1, a.2 + (0 : ℝ)) = 0 := by
    unfold divΦ
    rw [fderiv_const_apply]
    simp
  change -(lamf * deriv (fun x => graphAZ ϱ none S.P lamf 0 (fun _ => 0) (fun _ => 0) (x, a.2) *
      Z1 S lamf μ q Pv (x, a.2)) a.1) +
    lamf * dxT ϱ none lamf S.P (fun _ => 0) (fun r => S.P.p r.2 * Z1 S lamf μ q Pv r) a +
    divΦ lamf (fun _ => 0) (a.1, a.2 + (0 : ℝ)) * Z1 S lamf μ q Pv a = _
  rw [hdiv0, zero_mul, add_zero]
  rw [hterm1, hdxT, hre_eval, him_eval]
  set A : ℝ := μ * S.Gev lamf (fun t => S.P.φ t * q t) |a.2|
  set B : ℝ := Real.sign a.2 * μ * S.God lamf (fun t => S.P.φ t * Pv t) |a.2|
  have hden : S.U a.2 ^ 2 + μ ^ 2 ≠ 0 := by positivity
  have hFre_eq : Fre a.2 = (A * S.U a.2 - μ * B) / (S.U a.2 ^ 2 + μ ^ 2) := by
    simp only [Fre, waveFre, A, B]; ring
  have hFim_eq : Fim a.2 = (B * S.U a.2 + μ * A) / (S.U a.2 ^ 2 + μ ^ 2) := by
    simp only [Fim, waveFim, A, B]; ring
  change -(lamf * (S.U a.2 * (sin a.1 * Fre a.2 + cos a.1 * Fim a.2))) +
      lamf * (sin a.1 * A + cos a.1 * B) =
      lamf * μ * (-(cos a.1 * Fre a.2) + sin a.1 * Fim a.2)
  rw [hFre_eq, hFim_eq]
  field_simp
  ring

/-- The functions `F` are uniformly bounded in every fixed `C^m(E)` (lines 1517). -/
theorem Z1_bounds (hS : GoodShear S c C) (m : ℕ) :
    ∃ Cm L₀ : ℝ, ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L → Tuned S L lamf q Pv →
      CmLe S.P m (Z1 S lamf (L ^ 12)⁻¹ q Pv) Cm := by
  obtain ⟨Cm, L₀, h⟩ := WaveZ1.Z1_bounds_strip_core hS m
  exact ⟨Cm, L₀, fun L lamf q Pv hL hT => h L lamf q Pv hL hT.crit hT.near hT.lt⟩

/-- **(e:saddlepositive)** (lines 1517–1521): `G_{λ_f}(pF)(0) = G_{λ_f}(φ v₊)(0) ≥ c > 0`,
uniformly for `L` large. -/
theorem saddle_positive (hS : GoodShear S c C) :
    ∃ c₀ C₀ L₀ : ℝ, 0 < c₀ ∧ ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L → Tuned S L lamf q Pv →
      c₀ ≤ saddleCoeff S lamf (L ^ 12)⁻¹ q ∧ saddleCoeff S lamf (L ^ 12)⁻¹ q ≤ C₀ := by
  have hlo : 0 < S.P.lo := hS.strip.lo_pos
  have hab : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hnorm_nn : 0 ≤ S.P.normSqφ := by
    unfold Profile.normSqφ
    have h : 0 ≤ ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
    linarith
  set Mm : ℝ := S.P.normSqφ / π * max (log (1 / (S.lamC / 2))) 0
  obtain ⟨c1, C1, hc1, hnear⟩ := nearcrit hS Mm
  obtain ⟨ccomp, _, hccomp, hcomp_all⟩ := complement hS
  obtain ⟨M, hM, hGev_all⟩ :=
    WaveKernel.strip_Gev_abs_le hS (κ₀ := S.lamC / 2) (by positivity)
  -- Uniform bound on `φ` on compact `E₊ = [lo, hi]`
  obtain ⟨Cφ0, hCφ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hS.strip.φ_smooth.continuous.continuousOn (s := S.P.Eplus))
  set Cφ : ℝ := max Cφ0 1
  have hCφ : 0 < Cφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set Cnorm : ℝ := max S.P.normSqφ 1
  have hCnorm : 0 < Cnorm := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C1' : ℝ := max C1 1
  have hC1' : 0 < C1' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set cw : ℝ := c1 ^ 3
  set Cw : ℝ := C1' ^ 3
  set CP : ℝ := C1'
  have hcw : 0 < cw := by positivity
  have hCw : 0 < Cw := by positivity
  have hCP : 0 < CP := hC1'
  set g0 : ℝ := gker S.lamC S.P.hi
  set g1 : ℝ := gker (S.lamC / 2) S.P.lo
  have hg0 : 0 < g0 := WaveKernel.gker_pos hlc (by linarith)
  have hg1 : 0 < g1 := WaveKernel.gker_pos (by positivity) hlo.ne'
  set μmax : ℝ := min
    ((c * cw / (M * Cφ * √Cw)) / (2 * (√Cnorm * √(Cw * CP / ccomp) + 1)))
    ((g0 * (c * cw / (M * Cφ * √Cw))) /
      (2 * (g1 * √Cnorm * (√(Cw * CP / ccomp) * (√Cw / √cw + 1)) + 1)))
  have hμmax : 0 < μmax := by
    have hc_pos : 0 < c := hS.c_pos
    apply lt_min <;> positivity
  refine ⟨g0 * (c * cw / (M * Cφ * √Cw)) / 2, g1 * √Cnorm * √Cw, max 1 μmax⁻¹,
    by have := hS.c_pos; positivity, fun L lamf q Pv hL hT => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ_pos : 0 < μ := hT.crit.z_pos
  have hμ_small : μ ≤ μmax := by
    have hpow : L ≤ L ^ 12 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
    have h1 : μ ≤ L⁻¹ := inv_anti₀ hL0 hpow
    have h2 : L⁻¹ ≤ μmax := by
      rw [inv_le_comm₀ hL0 hμmax]
      exact (le_max_right _ _).trans hL
    exact h1.trans h2
  have hlam_pos : 0 < lamf := by linarith [hT.near]
  have hmstar : S.mstar lamf 0 ≤ Mm := by
    unfold Shear.mstar
    rw [add_zero, mul_one]
    have h1 : 1 / lamf ≤ 1 / (S.lamC / 2) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) hT.near
    have h2 : log (1 / lamf) ≤ log (1 / (S.lamC / 2)) :=
      Real.log_le_log (by positivity) h1
    have h3 : max (log (1 / lamf)) 0 ≤ max (log (1 / (S.lamC / 2))) 0 :=
      max_le_max_right 0 h2
    exact mul_le_mul_of_nonneg_left h3 (div_nonneg hnorm_nn pi_pos.le)
  obtain ⟨⟨hz_low, hz_upp⟩, ⟨hq_low, hq_upp⟩, ⟨_, hP_upp⟩⟩ :=
    hnear lamf 0 μ q Pv hlam_pos le_rfl hT.crit hmstar
  simp only [add_zero, mul_one, one_mul, div_one] at hz_low hz_upp hq_low hq_upp hP_upp
  have hΔ_pos : 0 < |S.Delta lamf 0| := by
    by_contra hle
    have h0 : |S.Delta lamf 0| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    rw [h0, Real.sqrt_zero, mul_zero] at hz_upp
    linarith
  have hμ2_low : c1 ^ 2 * |S.Delta lamf 0| ≤ μ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hz_low 2
    rwa [mul_pow, Real.sq_sqrt (abs_nonneg _)] at h1
  have hμ2_upp : μ ^ 2 ≤ C1' ^ 2 * |S.Delta lamf 0| := by
    have hz' : μ ≤ C1' * √|S.Delta lamf 0| :=
      hz_upp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    have h1 := pow_le_pow_left₀ hμ_pos.le hz' 2
    rwa [mul_pow, Real.sq_sqrt (abs_nonneg _)] at h1
  have hw_eq : S.ip (fun y => μ * q y) (fun y => μ * q y) = μ ^ 2 * S.ip q q := by
    rw [WaveKernel.ip_smul_left, WaveKernel.ip_smul_right]; ring
  have hw_low : cw ≤ S.ip (fun y => μ * q y) (fun y => μ * q y) := by
    rw [hw_eq]
    calc cw = (c1 ^ 2 * |S.Delta lamf 0|) * (c1 / |S.Delta lamf 0|) := by
            simp only [cw]; field_simp
      _ ≤ μ ^ 2 * S.ip q q := mul_le_mul hμ2_low hq_low (by positivity) (sq_nonneg μ)
  have hw_upp : S.ip (fun y => μ * q y) (fun y => μ * q y) ≤ Cw := by
    rw [hw_eq]
    have hq' : S.ip q q ≤ C1' / |S.Delta lamf 0| :=
      hq_upp.trans (div_le_div_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
    calc μ ^ 2 * S.ip q q
        ≤ (C1' ^ 2 * |S.Delta lamf 0|) * (C1' / |S.Delta lamf 0|) :=
          mul_le_mul hμ2_upp hq' (WaveKernel.ip_nonneg hab q) (by positivity)
      _ = Cw := by simp only [Cw]; field_simp
  have hP_upp' : S.ip Pv Pv ≤ CP := hP_upp.trans (le_max_left _ _)
  have hφ_nn : ∀ y ∈ S.P.Eplus, 0 ≤ S.P.φ y := by
    intro y hy
    by_cases hyi : y ∈ Ioo S.P.lo S.P.hi
    · exact (hS.strip.φ_pos y hyi).le
    · rw [hS.strip.φ_zero y (by linarith [hy.1]) hyi]
  have hφ_bdd : ∀ y ∈ S.P.Eplus, S.P.φ y ≤ Cφ := fun y hy => by
    have h := hCφ0 y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn y hy)] at h
    exact h.trans (le_max_left _ _)
  have hU : ∀ y ∈ S.P.Eplus, c ≤ |S.UB 0 y| := fun y hy => by
    simp only [Shear.UB, zero_mul, add_zero]
    exact (hS.U_lower y hy).trans (le_abs_self _)
  have hcomp_inst := (hcomp_all lamf 0 μ q Pv hlam_pos le_rfl hT.crit).1
  unfold saddleCoeff
  exact WaveKernel.saddle_positive_core hab hS.c_pos hCφ hCnorm hM hccomp hcw hCw hCP hg0 hg1
    hT.crit hU hφ_nn hφ_bdd hS.strip.φ_smooth.continuous.measurable (le_max_left _ _)
    (fun v => by rw [hS.hg]; exact WaveKernel.gker_nonneg _ _)
    (fun v => by rw [hS.hg]; exact WaveKernel.gker_even _ _)
    (by rw [hS.hg]; exact WaveKernel.measurable_gker _)
    (fun y' hy' => by
      rw [hS.hg]
      apply WaveKernel.gker_anti hlam_pos (by linarith [hy'.1]) hlc (by linarith)
      have h1 : lamf ^ 2 ≤ S.lamC ^ 2 := pow_le_pow_left₀ hlam_pos.le hT.lt.le 2
      have h2 : y' ^ 2 ≤ S.P.hi ^ 2 := pow_le_pow_left₀ (by linarith [hy'.1]) hy'.2 2
      exact mul_le_mul h1 h2 (sq_nonneg y') (sq_nonneg S.lamC))
    (fun y' hy' => by
      rw [hS.hg]
      apply WaveKernel.gker_anti (by positivity) hlo.ne' hlam_pos (by linarith [hy'.1])
      have h1 : (S.lamC / 2) ^ 2 ≤ lamf ^ 2 := pow_le_pow_left₀ (by positivity) hT.near 2
      have h2 : S.P.lo ^ 2 ≤ y' ^ 2 := pow_le_pow_left₀ hlo.le hy'.1 2
      exact mul_le_mul h1 h2 (sq_nonneg S.P.lo) (sq_nonneg lamf))
    (fun y hy => by
      simp only [hS.hg, Profile.Eplus]
      exact WaveKernel.strip_gker_ev_memLp hlam_pos hlo hab hy)
    (hGev_all lamf hT.near)
    (hS.blocks lamf 0 hlam_pos le_rfl).D_L2
    (fun e he heP => by simpa [add_zero, mul_one] using (hcomp_inst e he heP).1)
    hw_low hw_upp hP_upp' hμ_small

/-- **(e:saddlesign)** (lines 1523–1527), full velocity: for the scalar with displacement
`r Z₁`, the entries of the velocity derivative at the origin in the variables `(X, Y)` are
`A₂₁ = r λ_f² G_{λ_f}(pF)(0) + O(r²)`, `A₁₂ = U'(0) + O(r)`, `A₁₁, A₂₂ = O(r)`. -/
theorem saddle_sign (ϱ : GevreyBump) (hS : GoodShear S c C) :
    ∃ C' r₁ L₀ : ℝ, 0 < r₁ ∧ ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L → Tuned S L lamf q Pv →
      ∀ r : ℝ, 0 ≤ r → r ≤ r₁ →
        |jac (fullVel ϱ (physScalar S.P lamf (fun a => r * Z1 S lamf (L ^ 12)⁻¹ q Pv a))) 0 1 0 -
            r * lamf ^ 2 * saddleCoeff S lamf (L ^ 12)⁻¹ q| ≤ C' * r ^ 2 ∧
        |jac (fullVel ϱ (physScalar S.P lamf (fun a => r * Z1 S lamf (L ^ 12)⁻¹ q Pv a))) 0 0 1 -
            deriv S.U 0| ≤ C' * r ∧
        |jac (fullVel ϱ (physScalar S.P lamf (fun a => r * Z1 S lamf (L ^ 12)⁻¹ q Pv a))) 0 0 0|
          ≤ C' * r ∧
        |jac (fullVel ϱ (physScalar S.P lamf (fun a => r * Z1 S lamf (L ^ 12)⁻¹ q Pv a))) 0 1 1|
          ≤ C' * r := by
  obtain ⟨C', r₁, L₀, hr₁, h⟩ := WaveSaddle.saddle_sign_core ϱ hS
  exact ⟨C', r₁, L₀, hr₁, fun L lamf q Pv hL hT r hr0 hrr₁ =>
    h L lamf q Pv hL hT.crit hT.near hT.lt r hr0 hrr₁⟩

/-- A trigonometric polynomial of degree at most `n` in `x` with coefficients depending on
`y`. -/
def TrigPolyX (n : ℕ) (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ a b : ℕ → ℝ → ℝ, ∀ q : ℝ × ℝ,
    f q = ∑ k ∈ Finset.range (n + 1), (a k q.2 * cos (k * q.1) + b k q.2 * sin (k * q.1))

/-- The polynomial `Z^a = Σ_{j=1}^n r^j Z_j` of Lemma `l:series` at amplitude `r`. -/
def seriesSum (n : ℕ) (Zc : ℕ → ℝ × ℝ → ℝ) (r : ℝ) (a : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, r ^ j * Zc j a

/-- The time derivative of `Z^a(s) = Σ r(s)^j Z_j` when `r' = h r`: `Σ j h r^j Z_j`. -/
def seriesDot (n : ℕ) (Zc : ℕ → ℝ × ℝ → ℝ) (h r : ℝ) (a : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, j * h * r ^ j * Zc j a

/-- **Lemma `l:series`** (lines 1533–1577), for the shear in the strip. Given `m, A` there are a
degree `n` and constants such that for `L` large there are coefficients `Z_1, …, Z_n`,
trigonometric polynomials in `x`, smooth on the closed intervals, real and odd under
simultaneous reflection, with `Z_1` as in (e:firstharmonic), satisfying (e:seriesbound),
(e:approxwave) and (e:approxres) for every amplitude `0 < r ≤ r₀ = L^{-22}`.
Here `μ = L^{-12}`, `h = λ_f μ`, and `𝓕_f` is the graph equation with `λ = λ_f`, `B = 0`, the
full velocity and no prescribed field; norms are over one period (`N = 1`). -/
theorem series (ϱ : GevreyBump) (hS : GoodShear S c C) (m A : ℕ) :
    ∃ (n : ℕ) (Cb : ℕ → ℝ) (Cm L₀ : ℝ), ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
      Tuned S L lamf q Pv →
      ∃ Zc : ℕ → ℝ × ℝ → ℝ,
        (∀ a : ℝ × ℝ, a.2 ∈ S.P.E → Zc 1 a = Z1 S lamf (L ^ 12)⁻¹ q Pv a) ∧
        (∀ j, SmoothBdd S.P (Zc j) ∧ OddGraph (Zc j) ∧ TrigPolyX j (Zc j)) ∧
        -- (e:seriesbound)
        (∀ i j : ℕ, 1 ≤ j → j ≤ n →
          CmLe S.P i (Zc j) (Cb i * (L ^ 12) ^ (2 * ((j - 1) / 2)))) ∧
        ∀ r : ℝ, 0 < r → r ≤ (L ^ 22)⁻¹ →
          -- (e:approxwave)
          CmLe S.P m (fun a => seriesSum n Zc r a - r * Zc 1 a)
            (Cm * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) ∧
          -- (e:approxres)
          HmLe 1 S.P m (fun a => seriesDot n Zc (lamf * (L ^ 12)⁻¹) r a -
            graphF ϱ none S.P lamf 0 (fun _ => 0) (seriesSum n Zc r) a) (r / L ^ A) := by
  obtain ⟨n, Cb, Cm, L₀, h⟩ := WaveSeries.series_strip_core ϱ hS m A
  refine ⟨n, Cb, Cm, L₀, fun L lamf q Pv hL hT => ?_⟩
  obtain ⟨Zc, h1, h2, h3, h4⟩ := h L lamf q Pv hL hT.crit hT.near hT.lt
  exact ⟨Zc, h1, h2, h3, h4⟩

end Strip

/-! ### The same statements on the square torus -/

section Torus

variable {a c C μ₀ : ℝ} {fam : ℝ → Profile}

/-- The growing direction at `k = 1` for the profile of the family of Section 7.5 at the level
`L`, where `μ = L^{-12}`. -/
def TunedT (fam : ℝ → Profile) (L : ℝ) (q Pv : ℝ → ℝ) : Prop :=
  (torusShear (fam (L ^ 12)⁻¹)).IsCritical 1 0 (L ^ 12)⁻¹ q Pv

/-- REAL PROOF: for `L` large the profile of level `L` is in the family and has a growing
direction with `z = μ = L^{-12}`. -/
theorem exists_tunedT (hF : SquareFam a c C μ₀ fam) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      (L ^ 12)⁻¹ ∈ Ioc 0 μ₀ ∧ ∃ q Pv, TunedT fam L q Pv := by
  refine ⟨max 1 μ₀⁻¹, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hpow : L ≤ L ^ 12 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
  have hmem : (L ^ 12)⁻¹ ∈ Ioc 0 μ₀ := by
    refine ⟨by positivity, (inv_anti₀ hL0 hpow).trans ?_⟩
    rw [inv_le_comm₀ hL0 hF.μ₀_pos]
    exact (le_max_right _ _).trans hL
  obtain ⟨q, Pv, hcr, -⟩ := hF.first _ hmem
  exact ⟨hmem, q, Pv, hcr⟩

/-- **Section 8.1 on the square torus**: `Z₁` is uniformly bounded in every `C^m`, uniformly in
`L` (lines 1517). -/
theorem Z1_bounds_torus (hF : SquareFam a c C μ₀ fam) (m : ℕ) :
    ∃ Cm L₀ : ℝ, ∀ (L : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L → TunedT fam L q Pv →
      CmLe (fam (L ^ 12)⁻¹) m (Z1 (torusShear (fam (L ^ 12)⁻¹)) 1 (L ^ 12)⁻¹ q Pv) Cm := by
  obtain ⟨Cm, L₀, h⟩ := WaveZ1.Z1_bounds_torus_core hF m
  exact ⟨Cm, L₀, fun L q Pv hL hT => h L q Pv hL hT⟩

/-- **(e:saddlepositive) on the square torus**: `G_1(pF)(0) ≥ c > 0` uniformly in `L`. -/
theorem saddle_positive_torus (hF : SquareFam a c C μ₀ fam) :
    ∃ c₀ C₀ L₀ : ℝ, 0 < c₀ ∧ ∀ (L : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L → TunedT fam L q Pv →
      c₀ ≤ saddleCoeff (torusShear (fam (L ^ 12)⁻¹)) 1 (L ^ 12)⁻¹ q ∧
      saddleCoeff (torusShear (fam (L ^ 12)⁻¹)) 1 (L ^ 12)⁻¹ q ≤ C₀ := by
  have ha : 0 < a := hF.a_pos
  have ha' : a < π / 4 := hF.a_lt
  have hab : a ≤ π - a := by linarith
  have hc : 0 < c := hF.c_pos
  obtain ⟨Cφ0, hCφ0⟩ := hF.smooth 0
  set Cφ : ℝ := max Cφ0 1
  have hCφ : 0 < Cφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set Cnorm : ℝ := 2 * (π - 2 * a) * Cφ ^ 2 + 1
  have hCnorm : 0 < Cnorm := by
    have : 0 < π - 2 * a := by linarith
    positivity
  obtain ⟨M, hM, hGev_all⟩ := WaveKernel.torus_Gev_abs_le ha ha'
  set C' : ℝ := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set cw : ℝ := c
  set Cw : ℝ := 2 * C'
  set CP : ℝ := 1 / c
  have hcw : 0 < cw := hc
  have hCw : 0 < Cw := by positivity
  have hCP : 0 < CP := by positivity
  set g0 : ℝ := gker 1 (π - a)
  set Ctail : ℝ := 4 / (π * a ^ 2) + 2 / π ^ 3 * ∑' n : ℤ, 1 / (n : ℝ) ^ 2
  set g1 : ℝ := gker 1 a + Ctail
  have hg0 : 0 < g0 := WaveKernel.gker_pos one_pos (by linarith)
  have hCtail_nn : 0 ≤ Ctail := by
    have : 0 ≤ ∑' n : ℤ, 1 / (n : ℝ) ^ 2 := tsum_nonneg fun _ => by positivity
    positivity
  have hg1 : 0 < g1 := add_pos_of_pos_of_nonneg (WaveKernel.gker_pos one_pos ha.ne') hCtail_nn
  set μmax : ℝ := min
    ((c * cw / (M * Cφ * √Cw)) / (2 * (√Cnorm * √(Cw * CP / c) + 1)))
    ((g0 * (c * cw / (M * Cφ * √Cw))) /
      (2 * (g1 * √Cnorm * (√(Cw * CP / c) * (√Cw / √cw + 1)) + 1)))
  have hμmax : 0 < μmax := by apply lt_min <;> positivity
  refine ⟨g0 * (c * cw / (M * Cφ * √Cw)) / 2, g1 * √Cnorm * √Cw,
    max 1 (max μ₀⁻¹ μmax⁻¹), by positivity, fun L q Pv hL hT => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  set μ : ℝ := (L ^ 12)⁻¹
  have hμ_pos : 0 < μ := by positivity
  have hpow : L ≤ L ^ 12 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 12 := pow_le_pow_right₀ hL1 (by norm_num)
  have hμ_le_inv : μ ≤ L⁻¹ := inv_anti₀ hL0 hpow
  have hμ_mem : μ ∈ Ioc 0 μ₀ := by
    refine ⟨hμ_pos, hμ_le_inv.trans ?_⟩
    rw [inv_le_comm₀ hL0 hF.μ₀_pos]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hμ_small : μ ≤ μmax := by
    refine hμ_le_inv.trans ?_
    rw [inv_le_comm₀ hL0 hμmax]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  set P : Profile := fam μ
  set S : Shear := torusShear P
  have hlo : P.lo = a := hF.lo_eq μ hμ_mem
  have hhi : P.hi = π - a := hF.hi_eq μ hμ_mem
  have htor : P.IsTorus := hF.torus μ hμ_mem
  have habP : S.P.lo ≤ S.P.hi := by simp only [S, torusShear, hlo, hhi]; exact hab
  -- Compare `(q, Pv)` with the witness `(q', Pv')` from `hF.first`
  obtain ⟨q', Pv', hcr', hcomp', hproj', _⟩ := hF.first μ hμ_mem
  obtain ⟨_, hq_ae, hP_ae⟩ := hF.first_unique μ hμ_mem μ μ q q' Pv Pv' hT hcr'
  have hforms := hF.forms μ hμ_mem 1 le_rfl
  -- Upper bound on `ip Pv Pv` from `c * ip Pv Pv ≤ ip Pv (opK 1 0 Pv) = 1`
  have hw_ip_P : S.ip (fun y => μ * q y) Pv = 1 := by
    have hDw : ∀ᵐ y ∂(volume.restrict S.P.Eplus), S.opD 1 0 q y = -μ * Pv y := hT.eqD
    have h1 : S.ip q (S.opD 1 0 q) = -μ * S.ip q Pv := by
      rw [WaveKernel.ip_congr_ae_right habP hDw, WaveKernel.ip_smul_right]
    have h2 : -μ * S.ip q Pv = -1 := h1.symm.trans hT.norm
    rw [WaveKernel.ip_smul_left]; linarith
  have hP_upp : S.ip Pv Pv ≤ CP := by
    have hK_low : c * S.ip Pv Pv ≤ S.ip Pv (S.opK 1 0 Pv) := by
      simpa [S, P, Nat.cast_one] using (hforms Pv hT.P_L2).2.2.2.1
    have hKP : S.ip Pv (S.opK 1 0 Pv) = 1 := by
      rw [WaveKernel.ip_congr_ae_right habP hT.eqK, WaveKernel.ip_smul_right,
        WaveKernel.ip_symm Pv q, ← WaveKernel.ip_smul_left]
      exact hw_ip_P
    rw [hKP] at hK_low
    change S.ip Pv Pv ≤ 1 / c
    rw [le_div_iff₀ hc]; linarith
  -- Lower bound on `ip (μ q) (μ q)` by Cauchy–Schwarz on `1 = ip (μ q) Pv`
  have hw_low : cw ≤ S.ip (fun y => μ * q y) (fun y => μ * q y) := by
    have hcs := WaveKernel.ip_cauchy_schwarz habP (WaveKernel.L2_smul μ hT.q_L2) hT.P_L2
    rw [hw_ip_P, abs_one] at hcs
    have hsq := pow_le_pow_left₀ zero_le_one hcs 2
    rw [one_pow, mul_pow, Real.sq_sqrt (WaveKernel.ip_nonneg habP _),
      Real.sq_sqrt (WaveKernel.ip_nonneg habP _)] at hsq
    have h1 : 1 ≤ S.ip (fun y => μ * q y) (fun y => μ * q y) * (1 / c) :=
      hsq.trans (mul_le_mul_of_nonneg_left hP_upp (WaveKernel.ip_nonneg habP _))
    rw [mul_one_div, le_div_iff₀ hc] at h1
    linarith
  -- Upper bound on `ip (μ q) (μ q)` from `projNorm μ q' Pv' ≤ C / μ`
  have hw_upp : S.ip (fun y => μ * q y) (fun y => μ * q y) ≤ Cw := by
    have hqq : S.ip q q = S.ip q' q' := by
      rw [WaveKernel.ip_congr_ae_left habP hq_ae, WaveKernel.ip_congr_ae_right habP hq_ae]
    have hPP_nn : 0 ≤ S.ip Pv' Pv' := WaveKernel.ip_nonneg habP Pv'
    have h1 : μ / 2 * (S.ip q' q' + S.ip Pv' Pv') ≤ C' / μ :=
      hproj'.trans (div_le_div_of_nonneg_right (le_max_left _ _) hμ_pos.le)
    have h2 : μ ^ 2 * S.ip q' q' ≤ 2 * C' := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * μ)
      have hL_eq : 2 * μ * (μ / 2 * (S.ip q' q' + S.ip Pv' Pv')) =
          μ ^ 2 * S.ip q' q' + μ ^ 2 * S.ip Pv' Pv' := by ring
      have hR_eq : 2 * μ * (C' / μ) = 2 * C' := by field_simp
      rw [hL_eq, hR_eq] at hmul
      nlinarith [sq_nonneg μ]
    rw [WaveKernel.ip_smul_left, WaveKernel.ip_smul_right, ← mul_assoc, ← sq, hqq]
    exact h2
  -- Profile bounds for `P = fam μ`
  have hφ_nn : ∀ y ∈ S.P.Eplus, 0 ≤ S.P.φ y := by
    intro y hy
    change y ∈ Icc P.lo P.hi at hy
    change 0 ≤ P.φ y
    by_cases hyi : y ∈ Ioo P.lo P.hi
    · exact (htor.φ_pos y hyi).le
    · rw [htor.φ_zero y ⟨by linarith [hy.1, hlo], by linarith [hy.2, hhi]⟩ hyi]
  have hφ_bdd : ∀ y ∈ S.P.Eplus, S.P.φ y ≤ Cφ := fun y hy => by
    have h0 := hCφ0 μ hμ_mem y
    change |S.P.φ y| ≤ Cφ0 at h0
    rw [abs_of_nonneg (hφ_nn y hy)] at h0
    exact h0.trans (le_max_left _ _)
  have hnorm : S.P.normSqφ ≤ Cnorm := by
    change 2 * ∫ y in P.lo..P.hi, P.φ y ^ 2 ≤ Cnorm
    rw [hlo, hhi]
    have hI1 : IntervalIntegrable (fun y => P.φ y ^ 2) volume a (π - a) :=
      (htor.φ_smooth.continuous.pow 2).intervalIntegrable a (π - a)
    have hI2 : IntervalIntegrable (fun _ : ℝ => Cφ ^ 2) volume a (π - a) :=
      intervalIntegrable_const
    have hmono : ∫ y in a..(π - a), P.φ y ^ 2 ≤ ∫ _ in a..(π - a), Cφ ^ 2 := by
      refine intervalIntegral.integral_mono_on hab hI1 hI2 fun y hy => ?_
      have hy' : y ∈ S.P.Eplus := by simp only [S, torusShear, Profile.Eplus, hlo, hhi]; exact hy
      exact pow_le_pow_left₀ (hφ_nn y hy') (hφ_bdd y hy') 2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    simp only [Cnorm]; linarith
  have hU : ∀ y ∈ S.P.Eplus, c ≤ |S.UB 0 y| := fun y hy => by
    simp only [S, torusShear, Shear.UB, zero_mul, add_zero]
    exact (hF.U_lower μ hμ_mem y hy).trans (le_abs_self _)
  unfold saddleCoeff
  exact WaveKernel.saddle_positive_core habP hc hCφ hCnorm hM hc hcw hCw hCP hg0 hg1
    hT hU hφ_nn hφ_bdd htor.φ_smooth.continuous.measurable hnorm
    (fun v => WaveKernel.gkerT_nonneg 1 v)
    (fun v => WaveKernel.gkerT_even 1 v)
    (WaveKernel.measurable_gkerT 1)
    (fun y' hy' => by
      change y' ∈ Icc P.lo P.hi at hy'
      rw [hlo, hhi] at hy'
      change g0 ≤ gkerT 1 y'
      have h1 : gker 1 (π - a) ≤ gker 1 y' := by
        apply WaveKernel.gker_anti one_pos (by linarith [hy'.1]) one_pos (by linarith)
        have : y' ^ 2 ≤ (π - a) ^ 2 := pow_le_pow_left₀ (by linarith [hy'.1]) hy'.2 2
        nlinarith
      have hne : ∀ n : ℤ, y' + 2 * π * n ≠ 0 := by
        intro n
        rcases lt_trichotomy n 0 with hn | rfl | hn
        · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          nlinarith [hy'.2, pi_pos]
        · simp; linarith [hy'.1]
        · have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
          nlinarith [hy'.1, pi_pos]
      exact h1.trans (WaveKernel.gker_le_gkerT one_pos hne))
    (fun y' hy' => by
      change y' ∈ Icc P.lo P.hi at hy'
      rw [hlo, hhi] at hy'
      change gkerT 1 y' ≤ g1
      have h1 : gkerT 1 y' ≤ gker 1 y' + Ctail := by
        apply WaveKernel.gkerT_le_gker_add ha (by linarith [hy'.1])
        rw [abs_of_pos (by linarith [hy'.1])]; linarith [hy'.2]
      have h2 : gker 1 y' ≤ gker 1 a := by
        apply WaveKernel.gker_anti one_pos ha.ne' one_pos (by linarith [hy'.1])
        have : a ^ 2 ≤ y' ^ 2 := pow_le_pow_left₀ ha.le hy'.1 2
        nlinarith
      simp only [g1]; linarith)
    (fun y hy => by
      simp only [S, torusShear, Profile.Eplus, hlo, hhi] at hy ⊢
      exact WaveKernel.torus_gkerT_ev_memLp ha ha' hy)
    (hGev_all P hlo hhi)
    (fun e he => (hforms e he).1)
    (fun e he heP => by
      have heP' : S.ip e Pv' = 0 := by
        rw [← WaveKernel.ip_congr_ae_right habP hP_ae]; exact heP
      exact hcomp' e he heP')
    hw_low hw_upp hP_upp hμ_small

/-- **Lemma `l:series` on the square torus** (`λ_f = 1`, `h = μ = L^{-12}`, the full velocity
of the torus). The residual (e:approxres) is stated for the velocity `u = 𝒰 θ_{Z^a}`. -/
theorem series_torus (hF : SquareFam a c C μ₀ fam) (m A : ℕ) :
    ∃ (n : ℕ) (Cb : ℕ → ℝ) (Cm L₀ : ℝ), ∀ (L : ℝ) (q Pv : ℝ → ℝ), L₀ ≤ L →
      TunedT fam L q Pv →
      ∃ Zc : ℕ → ℝ × ℝ → ℝ,
        (∀ p : ℝ × ℝ, p.2 ∈ (fam (L ^ 12)⁻¹).E →
          Zc 1 p = Z1 (torusShear (fam (L ^ 12)⁻¹)) 1 (L ^ 12)⁻¹ q Pv p) ∧
        (∀ j, SmoothBdd (fam (L ^ 12)⁻¹) (Zc j) ∧ OddGraph (Zc j) ∧ TrigPolyX j (Zc j)) ∧
        (∀ i j : ℕ, 1 ≤ j → j ≤ n →
          CmLe (fam (L ^ 12)⁻¹) i (Zc j) (Cb i * (L ^ 12) ^ (2 * ((j - 1) / 2)))) ∧
        ∀ r : ℝ, 0 < r → r ≤ (L ^ 22)⁻¹ →
          CmLe (fam (L ^ 12)⁻¹) m (fun p => seriesSum n Zc r p - r * Zc 1 p)
            (Cm * (r ^ 2 + r ^ 3 * (L ^ 12) ^ 2)) ∧
          ∀ u : ℝ × ℝ → ℝ × ℝ,
            IsSQGVelocity (graphScalarT (fam (L ^ 12)⁻¹) (seriesSum n Zc r)) u →
            HmLe 1 (fam (L ^ 12)⁻¹) m (fun p => seriesDot n Zc (L ^ 12)⁻¹ r p -
              graphRHS 1 0 (fun _ => 0) u (seriesSum n Zc r) p) (r / L ^ A) := by
  exact WaveSeries.series_torus_core hF m A

end Torus

end SQG
