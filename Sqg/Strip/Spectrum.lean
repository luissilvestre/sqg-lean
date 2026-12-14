/-
`sqg.tex`, Section 7 (`s:spectrum`, lines 1153–1500): the linearized equation at a shear.

Everything in this section is about operators on the even subspace of `L²(E)`. An even
function on `E = E₊ ∪ -E₊` is represented by a function on `E₊ = [lo, hi]`; the inner product
`ip` is the one of `L²(E)`, that is twice the integral over `E₊`. With this convention

* `𝒟 = 𝓑|_even     = |U_B| - φ (G⁻ + G⁺) φ`,
* `𝒦 = (sg 𝓑 sg)|_even = |U_B| - φ (G⁻ - G⁺) φ`,

where `G^∓` are the integral operators on `E₊` with kernels `g_κ(y ∓ y')` and `g_κ` is the kernel
of `G_κ = (κ² - ∂_y²)^{-1/2}`. The complex system (e:pair), `e_s = -iκ𝒦f`, `f_s = -iκ𝒟e`, is the
direct sum of two copies of the real system `e' = κ𝒦f`, `f' = -κ𝒟e` (take `(Re e, Im f)` and
`(Im e, -Re f)`), so norms of evolutions are stated for the real system.
-/
import Sqg.Strip.Graphs
import Sqg.Strip.Spectrum.BlockAlgebra
import Sqg.Strip.Spectrum.BesselBlocks
import Sqg.Strip.Spectrum.Profile
import Sqg.Strip.Spectrum.SquareTorus

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace SQG

/-! ### Kernels and shears -/

/-- The kernel of `G_κ = (κ² - ∂_y²)^{-1/2}` on the line at vertical distance `v` (line 1229):
`(2π)^{-1} ∫_0^∞ exp(-t - κ² v²/(4t)) dt/t = K₀(κ|v|)/π`. -/
def gker (κ v : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t

/-- The kernel of `G_k = (k² - ∂_y²)^{-1/2}` on the circle `ℝ/2πℤ`. -/
def gkerT (κ v : ℝ) : ℝ := ∑' n : ℤ, gker κ (v + 2 * π * n)

/-- The horizontal velocity `U = |D_y|^{-1} p` of a shear on the circle, with the periodic
logarithmic kernel `-π^{-1} log(2|sin(y/2)|)` (line 1481). -/
def torusU (P : Profile) (y : ℝ) : ℝ :=
  -(1 / π) * ∫ z in (-π)..π, log (2 * |sin ((y - z) / 2)|) * P.p z

/-- A shear: a profile, the horizontal velocity `U` of the flat shear, and the kernels `g κ`
of the operators `G_κ`. -/
structure Shear where
  P : Profile
  U : ℝ → ℝ
  g : ℝ → ℝ → ℝ

/-- The shear on the line with profile `P`. -/
def stripShear (P : Profile) : Shear := ⟨P, stripU P, gker⟩

/-- The shear on the circle with profile `P`. -/
def torusShear (P : Profile) : Shear := ⟨P, torusU P, gkerT⟩

/-- `ℓ_κ = 1 + log⁺(1/κ)`. -/
def ell (κ : ℝ) : ℝ := 1 + max (log (1 / κ)) 0

/-- `ϑ = min(1, B + κ² ℓ_κ)`. -/
def vartheta (κ B : ℝ) : ℝ := min 1 (B + κ ^ 2 * ell κ)

namespace Shear

variable (S : Shear)

/-- `U_B(y) = U(y) + B y`. -/
def UB (B y : ℝ) : ℝ := S.U y + B * y

/-- Square integrable even functions on `E`, as functions on `E₊`. -/
def L2 (e : ℝ → ℝ) : Prop := MemLp e 2 (volume.restrict S.P.Eplus)

/-- The inner product of `L²(E)` for even functions. -/
def ip (e f : ℝ → ℝ) : ℝ := 2 * ∫ y in S.P.lo..S.P.hi, e y * f y

/-- `G_κ` applied to the even extension of `F`, evaluated on `E₊`. -/
def Gev (κ : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + S.g κ (y + y')) * F y'

/-- `G_κ` applied to the odd extension of `F`, evaluated on `E₊`. -/
def God (κ : ℝ) (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') - S.g κ (y + y')) * F y'

/-- `𝒟 = 𝓑|_even`, with `𝓑 = |U_B| - φ G_κ φ` (line 1178). -/
def opD (κ B : ℝ) (e : ℝ → ℝ) (y : ℝ) : ℝ :=
  |S.UB B y| * e y - S.P.φ y * S.Gev κ (fun y' => S.P.φ y' * e y') y

/-- `𝒦 = (sg 𝓑 sg)|_even`. -/
def opK (κ B : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  |S.UB B y| * f y - S.P.φ y * S.God κ (fun y' => S.P.φ y' * f y') y

/-- The unit vector `u = φ/‖φ‖₂`. -/
def u (y : ℝ) : ℝ := S.P.φ y / √S.P.normSqφ

/-- `m_* = ‖φ‖₂² log⁺(1/κ) / (π 𝔟)`, `𝔟 = 1 + B`, (e:blocksD). -/
def mstar (κ B : ℝ) : ℝ := S.P.normSqφ / (π * (1 + B)) * max (log (1 / κ)) 0

/-- The least spectral value `Δ(κ, B) = inf spec(𝒟/𝔟)`. -/
def Delta (κ B : ℝ) : ℝ :=
  sInf {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)}

/-- The bounds (e:blocksD) and (e:blocksK) of Lemma `l:blocks` at the parameters `(κ, B)`,
with constants `c, C`. Here `A = 𝒟/𝔟 + m_* Π` and `Π = u ⊗ u`. -/
structure BlocksAt (κ B c C : ℝ) : Prop where
  D_L2 : ∀ e, S.L2 e → S.L2 (S.opD κ B e)
  K_L2 : ∀ e, S.L2 e → S.L2 (S.opK κ B e)
  /-- `‖A‖ ≤ C` -/
  A_bound : ∀ e f, S.L2 e → S.L2 f →
    |S.ip f (S.opD κ B e) / (1 + B) + S.mstar κ B * S.ip f S.u * S.ip S.u e| ≤
      C * √(S.ip e e) * √(S.ip f f)
  /-- `A|_{u^⊥} ≥ c` -/
  A_lower : ∀ e, S.L2 e → S.ip S.u e = 0 → c * S.ip e e ≤ S.ip e (S.opD κ B e) / (1 + B)
  /-- `c(ϑΠ + 1 - Π) ≤ 𝒦/𝔟` -/
  K_lower : ∀ e, S.L2 e →
    c * (vartheta κ B * S.ip S.u e ^ 2 + (S.ip e e - S.ip S.u e ^ 2)) ≤
      S.ip e (S.opK κ B e) / (1 + B)
  /-- `𝒦/𝔟 ≤ C(ϑΠ + 1 - Π)` -/
  K_upper : ∀ e, S.L2 e →
    S.ip e (S.opK κ B e) / (1 + B) ≤
      C * (vartheta κ B * S.ip S.u e ^ 2 + (S.ip e e - S.ip S.u e ^ 2))
  /-- `‖(1 - Π) 𝒦 u‖ ≤ C 𝔟 ϑ` -/
  K_off : S.ip (fun y => S.opK κ B S.u y - S.ip S.u (S.opK κ B S.u) * S.u y)
      (fun y => S.opK κ B S.u y - S.ip S.u (S.opK κ B S.u) * S.u y) ≤
    (C * (1 + B) * vartheta κ B) ^ 2

/-- The normalized growing and decreasing directions (e:critical): `𝒟 q = -z P`, `𝒦 P = z q`,
`⟨q, 𝒟 q⟩ = -1` (which gives `⟨P, 𝒦 P⟩ = 1` and `⟨q, P⟩ = 1/z`), with the sign fixed by
`⟨u, q⟩ > 0` (line 1699). The number `-z²` is the negative eigenvalue of
`𝓗 = 𝒦^{1/2} 𝒟 𝒦^{1/2}`; the growth rate is `σ = κ z`. -/
structure IsCritical (κ B z : ℝ) (q Pv : ℝ → ℝ) : Prop where
  z_pos : 0 < z
  q_L2 : S.L2 q
  P_L2 : S.L2 Pv
  eqD : ∀ᵐ y ∂(volume.restrict S.P.Eplus), S.opD κ B q y = -z * Pv y
  eqK : ∀ᵐ y ∂(volume.restrict S.P.Eplus), S.opK κ B Pv y = z * q y
  norm : S.ip q (S.opD κ B q) = -1
  sign : 0 < S.ip S.u q

open Classical in
/-- The number `z(κ, B)`, set to zero when there is no growing solution. -/
def zOf (κ B : ℝ) : ℝ :=
  if h : ∃ z q Pv, S.IsCritical κ B z q Pv then h.choose else 0

/-- The growth rate `σ(κ, B) = κ z`, zero in the stable region. -/
def sigma (κ B : ℝ) : ℝ := κ * S.zOf κ B

/-- The endpoint `κ_c(B)` of the interval of instability. -/
def kappaC (B : ℝ) : ℝ := sSup {κ | 0 < κ ∧ S.Delta κ B < 0}

/-- `λ_c = κ_c(0)`. -/
def lamC : ℝ := S.kappaC 0

/-- The norm of each of the projections `𝒫_±` onto the growing and decreasing solutions,
`‖𝒫_±‖ = (z/2)(‖q‖² + ‖P‖²)` (Remark `r:smallasymptotic`, line 1370). -/
def projNorm (z : ℝ) (q Pv : ℝ → ℝ) : ℝ := z / 2 * (S.ip q q + S.ip Pv Pv)

/-- A solution of the real form `e' = κ 𝒦 f`, `f' = -κ 𝒟 e` of (e:pair) with fixed parameters,
in the weak sense (equivalent to the strong sense because the operators are bounded). -/
def IsPairSol (κ B : ℝ) (e f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, S.L2 (e t) ∧ S.L2 (f t)) ∧
  ∀ g, S.L2 g → ∀ t,
    HasDerivAt (fun τ => S.ip g (e τ)) (κ * S.ip g (S.opK κ B (f t))) t ∧
    HasDerivAt (fun τ => S.ip g (f τ)) (-(κ * S.ip g (S.opD κ B (e t)))) t

/-- The norm on pairs. -/
def pairNorm (e f : ℝ → ℝ) : ℝ := √(S.ip e e + S.ip f f)

/-- `‖𝒮_κ(t)‖ ≤ M(t)` for every `t`, where `𝒮_κ` is the evolution of (e:pair). -/
def EvolBound (κ B : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ e f, S.IsPairSol κ B e f → ∀ t, S.pairNorm (e t) (f t) ≤ M t * S.pairNorm (e 0) (f 0)

end Shear

/-! ### The profile in the strip, (e:profile) -/

/-- The function `ϕ = ψ²` of line 1159: smooth, supported in `[0, 1]`, positive in `(0, 1)`,
of integral one, with the smooth square root `ψ`. -/
structure BaseBump where
  ψ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ ψ
  pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ψ t
  zero : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ψ t = 0
  integral : ∫ t in (0 : ℝ)..1, ψ t ^ 2 = 1

/-- The profile (e:profile): `p(y) = ε₀^{-1} ϕ((y - 1)/ε₀)` for `y > 0`, `p` odd,
`b(y) = ∫_y^∞ p`. -/
def stripProfile (β : BaseBump) (ε₀ : ℝ) : Profile where
  b := fun y => ∫ z in |y|..(1 + ε₀), β.ψ ((z - 1) / ε₀) ^ 2 / ε₀
  φ := fun y => β.ψ ((|y| - 1) / ε₀) / √ε₀
  lo := 1
  hi := 1 + ε₀

/-- There is a function `ϕ` as in line 1159. -/
theorem exists_baseBump : Nonempty BaseBump := by
  obtain ⟨ψ, hs, hpos, hzero, hint⟩ := exists_bump_sqrt
  exact ⟨⟨ψ, hs, hpos, hzero, hint⟩⟩

/-- (e:profile) defines a profile in the sense of Section 6. -/
theorem stripProfile_isStrip (β : BaseBump) (ε₀ : ℝ) (hε : 0 < ε₀) :
    (stripProfile β ε₀).IsStrip :=
  isStrip_of_bump β.ψ β.smooth β.pos β.zero β.integral ε₀ hε

/-- **Lemma `l:blocks`, (e:blocksD)–(e:blocksK)** (lines 1211–1251), together with
(e:flatvelocity): for `ε₀` small, `U` is bounded below on `E₊` and the bounds hold uniformly
in `κ > 0`, `B ≥ 0`. -/
theorem blocks (β : BaseBump) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ ε₁ → ∃ c C : ℝ, 0 < c ∧
      (∀ y ∈ (stripProfile β ε₀).Eplus, c ≤ stripU (stripProfile β ε₀) y) ∧
      ∀ κ B : ℝ, 0 < κ → 0 ≤ B → (stripShear (stripProfile β ε₀)).BlocksAt κ B c C := by
  obtain ⟨ε₁, hε₁, hcore⟩ := BesselBlocks.blocks_core β.smooth.continuous β.zero β.integral
  refine ⟨ε₁, hε₁, fun ε₀ hε₀ hε₀_le => ?_⟩
  obtain ⟨c, C, hc, hU_lo, hblk⟩ := hcore ε₀ hε₀ hε₀_le
  set P := stripProfile β ε₀
  set S := stripShear P
  have hP : P.IsStrip := stripProfile_isStrip β ε₀ hε₀
  have hnormSq : P.normSqφ = 2 := by
    unfold Profile.normSqφ
    change 2 * ∫ y in (1 : ℝ)..(1 + ε₀), BesselBlocks.φOf β.ψ ε₀ y ^ 2 = 2
    rw [BesselBlocks.integral_φOf_sq β.integral hε₀, mul_one]
  have hu_eq : S.u = BesselBlocks.uB β.ψ ε₀ := by
    ext y; unfold Shear.u BesselBlocks.uB; dsimp only [S, stripShear]; rw [hnormSq]; rfl
  have hstripU_eq : ∀ y ∈ Icc (1 : ℝ) (1 + ε₀), stripU P y = BesselBlocks.stripUFormula β.ψ ε₀ y := by
    intro y hy
    have hab : (1 : ℝ) ≤ 1 + ε₀ := by linarith
    have hdisj : Disjoint (Icc (-(1 + ε₀)) (-1 : ℝ)) (Icc (1 : ℝ) (1 + ε₀)) := by
      rw [Set.disjoint_left]; intro z h1 h2; linarith [h1.2, h2.1]
    have hzero_compl : ∀ z ∉ Icc (-(1 + ε₀)) (-1 : ℝ) ∪ Icc (1 : ℝ) (1 + ε₀), log |y - z| * P.p z = 0 := by
      intro z hz
      have hnot : |z| ∉ Ioo (1 : ℝ) (1 + ε₀) := by
        intro hmem; apply hz
        rcases le_or_gt 0 z with h0 | h0
        · right; rw [abs_of_nonneg h0] at hmem; exact ⟨hmem.1.le, hmem.2.le⟩
        · left; rw [abs_of_neg h0] at hmem; exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have hφ0 : P.φ z = 0 := by
        rcases le_or_gt 0 z with h0 | h0
        · exact hP.φ_zero z h0 (by rwa [abs_of_nonneg h0] at hnot)
        · rw [← hP.φ_even z]
          exact hP.φ_zero (-z) (by linarith) (by rwa [abs_of_neg h0] at hnot)
      simp [Profile.p, hφ0]
    have hp_cont : Continuous P.p := by
      rw [continuous_iff_continuousAt]; intro z
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · exact ((hP.φ_smooth.continuous.pow 2).neg).continuousAt.congr
          ((gt_mem_nhds hz).mono fun w hw => by simp [Profile.p, Real.sign_of_neg hw])
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with w hw
        have hw0 : P.φ w = 0 := by
          rcases le_or_gt 0 w with h0 | h0
          · exact hP.φ_zero w h0 (fun h => by dsimp only [P, stripProfile] at h; linarith [h.1, hw.2])
          · rw [← hP.φ_even w]; exact hP.φ_zero (-w) (by linarith) (fun h => by dsimp only [P, stripProfile] at h; linarith [h.1, hw.1])
        simp [Profile.p, hw0]
      · exact (hP.φ_smooth.continuous.pow 2).continuousAt.congr
          ((lt_mem_nhds hz).mono fun w hw => by simp [Profile.p, Real.sign_of_pos hw])
    have hi_neg : IntegrableOn (fun z => log |y - z| * P.p z) (Icc (-(1 + ε₀)) (-1 : ℝ)) := by
      refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul ?_ hp_cont.continuousOn)
      refine ContinuousOn.log (ContinuousOn.abs (continuousOn_const.sub continuousOn_id)) fun z hz => ?_
      exact abs_ne_zero.2 (by linarith [hy.1, hz.2])
    have hi_pos : IntegrableOn (fun z => log |y - z| * P.p z) (Icc (1 : ℝ) (1 + ε₀)) := by
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 1 + ε₀)).exists_bound_of_continuousOn hp_cont.continuousOn
      obtain ⟨hi_log, _⟩ := BesselBlocks.integral_log_div_le hε₀ (by ring) hy
      have hdom : IntegrableOn (fun z => (|log ε₀| + |log (ε₀ / |y - z|)|) * M) (Icc (1 : ℝ) (1 + ε₀)) :=
        ((integrableOn_const (C := |log ε₀|) (hs := measure_Icc_lt_top.ne)).add hi_log).mul_const M
      have hmeas : Measurable (fun z => log |y - z| * P.p z) :=
        ((measurable_const.sub measurable_id).abs.log).mul hp_cont.measurable
      have hae_ne : ∀ᵐ z ∂(volume.restrict (Icc (1 : ℝ) (1 + ε₀))), z ≠ y := by
        rw [ae_iff]; have hset : {z : ℝ | ¬z ≠ y} = {y} := by ext z; simp
        rw [hset]; exact le_antisymm ((Measure.restrict_le_self _).trans (by simp)) bot_le
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with z hz hne
      rw [Real.norm_eq_abs, abs_mul]
      have hpos : 0 < |y - z| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
      have hlog_eq : log (|y - z|) = log ε₀ - log (ε₀ / |y - z|) := by
        rw [log_div hε₀.ne' hpos.ne']; ring
      have habs_log : |log (|y - z|)| ≤ |log ε₀| + |log (ε₀ / |y - z|)| := by
        rw [hlog_eq]; exact abs_sub _ _
      exact mul_le_mul habs_log (by simpa [Real.norm_eq_abs] using hM z hz) (abs_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hsplit : (∫ z, log |y - z| * P.p z) =
        (∫ z in Icc (-(1 + ε₀)) (-1 : ℝ), log |y - z| * P.p z) +
        (∫ z in Icc (1 : ℝ) (1 + ε₀), log |y - z| * P.p z) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_compl,
        setIntegral_union hdisj measurableSet_Icc hi_neg hi_pos]
    have hneg_eq : (∫ z in Icc (-(1 + ε₀)) (-1 : ℝ), log |y - z| * P.p z) =
        -∫ z in Icc (1 : ℝ) (1 + ε₀), log (y + z) * P.φ z ^ 2 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith : -(1 + ε₀) ≤ -1),
        ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab,
        ← intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := 1 + ε₀) (f := fun z => log |y - z| * P.p z),
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [uIcc_of_le hab] at hz
      have hz0 : 0 < z := by linarith [hz.1]
      have hyz : 0 < y + z := by linarith [hy.1]
      rw [sub_neg_eq_add, abs_of_pos hyz, Profile.p, Real.sign_of_neg (neg_lt_zero.2 hz0), hP.φ_even]; ring
    have hpos_eq : (∫ z in Icc (1 : ℝ) (1 + ε₀), log |y - z| * P.p z) =
        ∫ z in Icc (1 : ℝ) (1 + ε₀), log |y - z| * P.φ z ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
      rw [Profile.p, Real.sign_of_pos (by linarith [hz.1]), one_mul]
    have hi_pos_φ : IntegrableOn (fun z => log |y - z| * P.φ z ^ 2) (Icc (1 : ℝ) (1 + ε₀)) :=
      IntegrableOn.congr_fun hi_pos (fun z hz => by rw [Profile.p, Real.sign_of_pos (by linarith [hz.1]), one_mul])
        measurableSet_Icc
    have hi_sum_φ : IntegrableOn (fun z => log (y + z) * P.φ z ^ 2) (Icc (1 : ℝ) (1 + ε₀)) := by
      refine ContinuousOn.integrableOn_Icc (ContinuousOn.mul ?_ (hP.φ_smooth.continuous.pow 2).continuousOn)
      exact ContinuousOn.log (continuousOn_const.add continuousOn_id) fun z hz => (by linarith [hy.1, hz.1] : y + z ≠ 0)
    unfold stripU BesselBlocks.stripUFormula
    rw [hsplit, hneg_eq, hpos_eq, intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hcomb : - (∫ z in Icc (1 : ℝ) (1 + ε₀), log (y + z) * P.φ z ^ 2) +
        (∫ z in Icc (1 : ℝ) (1 + ε₀), log |y - z| * P.φ z ^ 2) =
        -(∫ z in Icc (1 : ℝ) (1 + ε₀), (log (y + z) - log |y - z|) * P.φ z ^ 2) := by
      have hneg : -(∫ z in Icc (1 : ℝ) (1 + ε₀), log (y + z) * P.φ z ^ 2) +
          (∫ z in Icc (1 : ℝ) (1 + ε₀), log |y - z| * P.φ z ^ 2) =
          -((∫ z in Icc (1 : ℝ) (1 + ε₀), log (y + z) * P.φ z ^ 2) -
            (∫ z in Icc (1 : ℝ) (1 + ε₀), log |y - z| * P.φ z ^ 2)) := by ring
      rw [hneg, ← integral_sub hi_sum_φ hi_pos_φ]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hcomb]; change -(1 / π) * -∫ z in Icc (1 : ℝ) (1 + ε₀), (log (y + z) - log |y - z|) * BesselBlocks.φOf β.ψ ε₀ z ^ 2 = _
    ring
  refine ⟨c, C, hc, fun y hy => by rw [hstripU_eq y hy]; exact hU_lo y hy, fun κ B hκ hB => ?_⟩
  obtain ⟨hD_L2, hK_L2, hA_bound, hA_lower, hK_lower, hK_upper, hK_off⟩ := hblk κ B hκ hB
  have hab : (1 : ℝ) ≤ 1 + ε₀ := by linarith
  have hD_ae : ∀ e, S.opD κ B e =ᵐ[volume.restrict (Icc (1 : ℝ) (1 + ε₀))] BesselBlocks.opDB β.ψ ε₀ κ B e := fun e =>
    (ae_restrict_mem measurableSet_Icc).mono fun y hy => by
      dsimp only [S, stripShear, Shear.opD, Shear.UB, Shear.Gev, BesselBlocks.opDB, BesselBlocks.GevB, P]
      rw [hstripU_eq y hy]; rfl
  have hK_ae : ∀ e, S.opK κ B e =ᵐ[volume.restrict (Icc (1 : ℝ) (1 + ε₀))] BesselBlocks.opKB β.ψ ε₀ κ B e := fun e =>
    (ae_restrict_mem measurableSet_Icc).mono fun y hy => by
      dsimp only [S, stripShear, Shear.opK, Shear.UB, Shear.God, BesselBlocks.opKB, BesselBlocks.GodB, P]
      rw [hstripU_eq y hy]; rfl
  have hD_ip : ∀ f e, S.ip f (S.opD κ B e) = BesselBlocks.ipB ε₀ f (BesselBlocks.opDB β.ψ ε₀ κ B e) := fun f e => by
    unfold Shear.ip BesselBlocks.ipB; congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    dsimp only [S, stripShear, P, stripProfile] at hy
    rw [uIcc_of_le hab] at hy
    dsimp only [S, stripShear, Shear.opD, Shear.UB, Shear.Gev, BesselBlocks.opDB, BesselBlocks.GevB, P]
    rw [hstripU_eq y hy]; rfl
  have hK_ip : ∀ f e, S.ip f (S.opK κ B e) = BesselBlocks.ipB ε₀ f (BesselBlocks.opKB β.ψ ε₀ κ B e) := fun f e => by
    unfold Shear.ip BesselBlocks.ipB; congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    dsimp only [S, stripShear, P, stripProfile] at hy
    rw [uIcc_of_le hab] at hy
    dsimp only [S, stripShear, Shear.opK, Shear.UB, Shear.God, BesselBlocks.opKB, BesselBlocks.GodB, P]
    rw [hstripU_eq y hy]; rfl
  refine ⟨fun e he => (hD_L2 e he).ae_eq (hD_ae e).symm,
    fun e he => (hK_L2 e he).ae_eq (hK_ae e).symm,
    fun e f he hf => ?_, fun e he hperp => ?_, fun e he => ?_, fun e he => ?_, ?_⟩
  · rw [hD_ip f e, hu_eq]
    have hm : S.mstar κ B = 2 / (π * (1 + B)) * max (log (1 / κ)) 0 := by
      unfold Shear.mstar; dsimp only [S, stripShear]; rw [hnormSq]
    rw [hm]; exact hA_bound e f he hf
  · rw [hD_ip e e]; rw [hu_eq] at hperp; exact hA_lower e he hperp
  · rw [hK_ip e e, hu_eq]; exact hK_lower e he
  · rw [hK_ip e e, hu_eq]; exact hK_upper e he
  · have hoff_eq : S.ip (fun y => S.opK κ B S.u y - S.ip S.u (S.opK κ B S.u) * S.u y)
        (fun y => S.opK κ B S.u y - S.ip S.u (S.opK κ B S.u) * S.u y) =
        BesselBlocks.ipB ε₀ (fun y => BesselBlocks.opKB β.ψ ε₀ κ B (BesselBlocks.uB β.ψ ε₀) y -
          BesselBlocks.ipB ε₀ (BesselBlocks.uB β.ψ ε₀) (BesselBlocks.opKB β.ψ ε₀ κ B (BesselBlocks.uB β.ψ ε₀)) *
            BesselBlocks.uB β.ψ ε₀ y)
        (fun y => BesselBlocks.opKB β.ψ ε₀ κ B (BesselBlocks.uB β.ψ ε₀) y -
          BesselBlocks.ipB ε₀ (BesselBlocks.uB β.ψ ε₀) (BesselBlocks.opKB β.ψ ε₀ κ B (BesselBlocks.uB β.ψ ε₀)) *
            BesselBlocks.uB β.ψ ε₀ y) := by
      rw [hK_ip S.u S.u, hu_eq]
      unfold Shear.ip BesselBlocks.ipB; congr 1
      refine intervalIntegral.integral_congr fun y hy => ?_
      dsimp only [S, stripShear, P, stripProfile] at hy
      rw [uIcc_of_le hab] at hy
      have hKu : S.opK κ B (BesselBlocks.uB β.ψ ε₀) y = BesselBlocks.opKB β.ψ ε₀ κ B (BesselBlocks.uB β.ψ ε₀) y := by
        dsimp only [S, stripShear, Shear.opK, Shear.UB, Shear.God, BesselBlocks.opKB, BesselBlocks.GodB, P]
        rw [hstripU_eq y hy]; rfl
      dsimp only; rw [hKu]
    rw [hoff_eq]; exact hK_off

/-- The standing assumption of Sections 7–13 on the shear in the strip: a profile on the line
for which the conclusions of Lemma `l:blocks` and (e:flatvelocity) hold with constants `c, C`.
("From now on we fix `ε₀` and allow the constants to depend on it", line 1240.) -/
structure GoodShear (S : Shear) (c C : ℝ) : Prop where
  strip : S.P.IsStrip
  hU : S.U = stripU S.P
  hg : S.g = gker
  c_pos : 0 < c
  U_lower : ∀ y ∈ S.P.Eplus, c ≤ S.U y
  blocks : ∀ κ B : ℝ, 0 < κ → 0 ≤ B → S.BlocksAt κ B c C

/-- **The choice of the profile** (line 1155: "We choose the profile `b` once and for all").
REAL PROOF from `exists_baseBump`, `stripProfile_isStrip` and `blocks`. -/
theorem exists_goodShear : ∃ (S : Shear) (c C : ℝ), GoodShear S c C := by
  obtain ⟨β⟩ := exists_baseBump
  obtain ⟨ε₁, hε₁, h⟩ := blocks β
  obtain ⟨c, C, hc, hU, hB⟩ := h ε₁ hε₁ le_rfl
  exact ⟨stripShear (stripProfile β ε₁), c, C,
    ⟨stripProfile_isStrip β ε₁ hε₁, rfl, rfl, hc, hU, hB⟩⟩

/-- (e:flatvelocity): `U'(0) = π^{-1} ∫ p(z)/z dz > 0`, and `U` is odd. -/
theorem flat_velocity_deriv (P : Profile) (hP : P.IsStrip) :
    HasDerivAt (stripU P) ((1 / π) * ∫ z, P.p z / z) 0 ∧ 0 < (1 / π) * ∫ z, P.p z / z ∧
      ∀ y, stripU P (-y) = -stripU P y :=
  flat_velocity_deriv_aux P hP

section StripSpectrum

variable {S : Shear} {c C : ℝ}

/-! ### Hilbert-space bridge for `GoodShear` (internal) -/

private abbrev ShearL2 (S : Shear) := Lp ℝ 2 (volume.restrict S.P.Eplus)

private lemma Eplus_lo_le_hi (hS : GoodShear S c C) : S.P.lo ≤ S.P.hi := hS.strip.lo_lt_hi.le

private lemma Eplus_int_eq (hS : GoodShear S c C) (f : ℝ → ℝ) :
    (∫ y in S.P.lo..S.P.hi, f y) = ∫ y, f y ∂(volume.restrict S.P.Eplus) := by
  rw [intervalIntegral.integral_of_le (Eplus_lo_le_hi hS)]
  exact MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc

private lemma ip_eq_integral (hS : GoodShear S c C) (e f : ℝ → ℝ) :
    S.ip e f = 2 * ∫ y, e y * f y ∂(volume.restrict S.P.Eplus) := by
  unfold Shear.ip; rw [Eplus_int_eq hS]

private lemma ip_eq_two_inner (hS : GoodShear S c C) (x y : ShearL2 S) :
    S.ip x y = 2 * ⟪x, y⟫ := by
  rw [ip_eq_integral hS, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards with t
  simp [mul_comm]

private lemma ip_self_eq_two_norm_sq (hS : GoodShear S c C) (x : ShearL2 S) :
    S.ip x x = 2 * ‖x‖ ^ 2 := by
  rw [ip_eq_two_inner hS, real_inner_self_eq_norm_sq]

private lemma ip_congr_ae (hS : GoodShear S c C) {e₁ e₂ f₁ f₂ : ℝ → ℝ}
    (he : e₁ =ᵐ[volume.restrict S.P.Eplus] e₂) (hf : f₁ =ᵐ[volume.restrict S.P.Eplus] f₂) :
    S.ip e₁ f₁ = S.ip e₂ f₂ := by
  rw [ip_eq_integral hS, ip_eq_integral hS]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [he, hf] with t ht1 ht2
  rw [ht1, ht2]

private lemma normSqφ_pos (hS : GoodShear S c C) : 0 < S.P.normSqφ := by
  unfold Profile.normSqφ
  have hcont : ContinuousOn (fun y => S.P.φ y ^ 2) (Icc S.P.lo S.P.hi) :=
    (hS.strip.φ_smooth.continuous.pow 2).continuousOn
  set mid := (S.P.lo + S.P.hi) / 2
  have hmid : mid ∈ Ioo S.P.lo S.P.hi :=
    ⟨by dsimp only [mid]; linarith [hS.strip.lo_lt_hi],
     by dsimp only [mid]; linarith [hS.strip.lo_lt_hi]⟩
  have hint : 0 < ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 :=
    intervalIntegral.integral_pos hS.strip.lo_lt_hi hcont (fun _ _ => sq_nonneg _)
      ⟨mid, ⟨hmid.1.le, hmid.2.le⟩, sq_pos_of_pos (hS.strip.φ_pos mid hmid)⟩
  linarith

private lemma u_L2 (hS : GoodShear S c C) : S.L2 S.u := by
  have hcont : Continuous S.u := hS.strip.φ_smooth.continuous.div_const _
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict S.P.Eplus) := ⟨by simp [Profile.Eplus, Real.volume_Icc]⟩
  exact MemLp.of_bound hcont.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Icc).mono fun y hy => hM y hy)

private lemma ip_u_u (hS : GoodShear S c C) : S.ip S.u S.u = 1 := by
  unfold Shear.ip Shear.u
  have hpos := normSqφ_pos hS
  have hsq : ∀ y, (S.P.φ y / √S.P.normSqφ) * (S.P.φ y / √S.P.normSqφ) =
      S.P.φ y ^ 2 / S.P.normSqφ := fun y => by
    rw [← sq, div_pow, sq_sqrt hpos.le]
  simp_rw [hsq, intervalIntegral.integral_div]
  unfold Profile.normSqφ at hpos ⊢
  have hI : ∫ y in S.P.lo..S.P.hi, S.P.φ y ^ 2 ≠ 0 := by linarith
  field_simp [hI]

private lemma φ_mul_L2 (hS : GoodShear S c C) {e : ℝ → ℝ} (he : S.L2 e) :
    S.L2 (fun y => S.P.φ y * e y) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hS.strip.φ_smooth.continuous.continuousOn
  set M' := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hφm : AEStronglyMeasurable S.P.φ (volume.restrict S.P.Eplus) :=
    hS.strip.φ_smooth.continuous.aestronglyMeasurable
  refine (he.const_mul M').mono (hφm.mul he.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM'_nn]
  have h1 : |S.P.φ y| ≤ M' := (hM y hy).trans (le_max_left _ _)
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

private lemma intervalIntegrable_of_integrable_Eplus (hS : GoodShear S c C) {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict S.P.Eplus)) :
    IntervalIntegrable f volume S.P.lo S.P.hi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)]
  change Integrable f (volume.restrict (Ioc S.P.lo S.P.hi))
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma gker_measurable (κ : ℝ) : Measurable (gker κ) :=
  (gkerRaw_measurable κ).const_mul _

private lemma gker_integrable {κ : ℝ} (hκ : 0 < κ) : Integrable (gker κ) :=
  (gkerRaw_integrable hκ).const_mul _

private lemma gker_even (κ v : ℝ) : gker κ (-v) = gker κ v := by
  unfold gker
  simp

private lemma opD_congr_ae (hS : GoodShear S c C) (κ B : ℝ) {e₁ e₂ : ℝ → ℝ}
    (he : e₁ =ᵐ[volume.restrict S.P.Eplus] e₂) :
    S.opD κ B e₁ =ᵐ[volume.restrict S.P.Eplus] S.opD κ B e₂ := by
  filter_upwards [he] with y hy
  unfold Shear.opD Shear.Gev
  rw [hy]
  congr 2
  rw [Eplus_int_eq hS, Eplus_int_eq hS]
  refine integral_congr_ae ?_
  filter_upwards [he] with y' hy'
  rw [hy']

private lemma opK_congr_ae (hS : GoodShear S c C) (κ B : ℝ) {e₁ e₂ : ℝ → ℝ}
    (he : e₁ =ᵐ[volume.restrict S.P.Eplus] e₂) :
    S.opK κ B e₁ =ᵐ[volume.restrict S.P.Eplus] S.opK κ B e₂ := by
  filter_upwards [he] with y hy
  unfold Shear.opK Shear.God
  rw [hy]
  congr 2
  rw [Eplus_int_eq hS, Eplus_int_eq hS]
  refine integral_congr_ae ?_
  filter_upwards [he] with y' hy'
  rw [hy']

private lemma opD_add_ae (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) {e₁ e₂ : ℝ → ℝ}
    (he₁ : S.L2 e₁) (he₂ : S.L2 e₂) :
    (fun y => S.opD κ B (fun t => e₁ t + e₂ t) y) =ᵐ[volume.restrict S.P.Eplus]
      (fun y => S.opD κ B e₁ y + S.opD κ B e₂ y) := by
  have hk1 := (kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) 1
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS he₁) (φ_mul_L2 hS he₁)).1
  have hk2 := (kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) 1
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS he₂) (φ_mul_L2 hS he₂)).1
  filter_upwards [hk1, hk2] with y hy1 hy2
  unfold Shear.opD Shear.Gev
  rw [hS.hg]
  have hsplit : (fun y' => (gker κ (y - y') + gker κ (y + y')) * (S.P.φ y' * (e₁ y' + e₂ y'))) =
      fun y' => (gker κ (y - y') + 1 * gker κ (y + y')) * (S.P.φ y' * e₁ y') +
                (gker κ (y - y') + 1 * gker κ (y + y')) * (S.P.φ y' * e₂ y') := by
    ext y'; ring
  rw [hsplit, intervalIntegral.integral_add hy1 hy2]
  simp only [one_mul]
  ring

private lemma opK_add_ae (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) {e₁ e₂ : ℝ → ℝ}
    (he₁ : S.L2 e₁) (he₂ : S.L2 e₂) :
    (fun y => S.opK κ B (fun t => e₁ t + e₂ t) y) =ᵐ[volume.restrict S.P.Eplus]
      (fun y => S.opK κ B e₁ y + S.opK κ B e₂ y) := by
  have hk1 := (kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) (-1)
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS he₁) (φ_mul_L2 hS he₁)).1
  have hk2 := (kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) (-1)
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS he₂) (φ_mul_L2 hS he₂)).1
  filter_upwards [hk1, hk2] with y hy1 hy2
  unfold Shear.opK Shear.God
  rw [hS.hg]
  have hsplit : (fun y' => (gker κ (y - y') - gker κ (y + y')) * (S.P.φ y' * (e₁ y' + e₂ y'))) =
      fun y' => (gker κ (y - y') + (-1) * gker κ (y + y')) * (S.P.φ y' * e₁ y') +
                (gker κ (y - y') + (-1) * gker κ (y + y')) * (S.P.φ y' * e₂ y') := by
    ext y'; ring
  rw [hsplit, intervalIntegral.integral_add hy1 hy2]
  have h1 : ∀ y', (gker κ (y - y') + -1 * gker κ (y + y')) * (S.P.φ y' * e₁ y') =
      (gker κ (y - y') - gker κ (y + y')) * (S.P.φ y' * e₁ y') := fun _ => by ring
  have h2 : ∀ y', (gker κ (y - y') + -1 * gker κ (y + y')) * (S.P.φ y' * e₂ y') =
      (gker κ (y - y') - gker κ (y + y')) * (S.P.φ y' * e₂ y') := fun _ => by ring
  simp_rw [h1, h2]
  ring

private lemma opD_smul (S : Shear) (κ B r : ℝ) (e : ℝ → ℝ) (y : ℝ) :
    S.opD κ B (fun t => r * e t) y = r * S.opD κ B e y := by
  unfold Shear.opD Shear.Gev
  have h1 : (fun y' => (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * (r * e y'))) =
      fun y' => r * ((S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * e y')) := by
    ext y'; ring
  rw [h1, intervalIntegral.integral_const_mul]
  ring

private lemma opK_smul (S : Shear) (κ B r : ℝ) (e : ℝ → ℝ) (y : ℝ) :
    S.opK κ B (fun t => r * e t) y = r * S.opK κ B e y := by
  unfold Shear.opK Shear.God
  have h1 : (fun y' => (S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * (r * e y'))) =
      fun y' => r * ((S.g κ (y - y') - S.g κ (y + y')) * (S.P.φ y' * e y')) := by
    ext y'; ring
  rw [h1, intervalIntegral.integral_const_mul]
  ring

private lemma opD_symm (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    {e f : ℝ → ℝ} (he : S.L2 e) (hf : S.L2 f) :
    S.ip e (S.opD κ B f) = S.ip f (S.opD κ B e) := by
  have hb := hS.blocks κ B hκ hB
  have hkc := kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) 1
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS he) (φ_mul_L2 hS hf)
  have hkc2 := kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) 1
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS hf) (φ_mul_L2 hS he)
  have hint_ef : IntervalIntegrable (fun y => e y * S.opD κ B f y) volume S.P.lo S.P.hi :=
    intervalIntegrable_of_integrable_Eplus hS (he.integrable_mul (hb.D_L2 f hf))
  have hint_fe : IntervalIntegrable (fun y => f y * S.opD κ B e y) volume S.P.lo S.P.hi :=
    intervalIntegrable_of_integrable_Eplus hS (hf.integrable_mul (hb.D_L2 e he))
  have hker_ef : IntervalIntegrable
      (fun y => (S.P.φ y * e y) * S.Gev κ (fun y' => S.P.φ y' * f y') y) volume S.P.lo S.P.hi := by
    simpa only [Shear.Gev, hS.hg, one_mul] using hkc.2.1
  have hker_fe : IntervalIntegrable
      (fun y => (S.P.φ y * f y) * S.Gev κ (fun y' => S.P.φ y' * e y') y) volume S.P.lo S.P.hi := by
    simpa only [Shear.Gev, hS.hg, one_mul] using hkc2.2.1
  have hU_int : IntervalIntegrable (fun y => e y * (|S.UB B y| * f y)) volume S.P.lo S.P.hi := by
    refine (hint_ef.add hker_ef).congr fun y _ => ?_
    simp only [Shear.opD]; ring
  have hU_int' : IntervalIntegrable (fun y => f y * (|S.UB B y| * e y)) volume S.P.lo S.P.hi := by
    refine (hint_fe.add hker_fe).congr fun y _ => ?_
    simp only [Shear.opD]; ring
  unfold Shear.ip
  congr 1
  have hL : (∫ y in S.P.lo..S.P.hi, e y * S.opD κ B f y) =
      (∫ y in S.P.lo..S.P.hi, e y * (|S.UB B y| * f y)) -
      (∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) * S.Gev κ (fun y' => S.P.φ y' * f y') y) := by
    rw [← intervalIntegral.integral_sub hU_int hker_ef]
    refine intervalIntegral.integral_congr fun y _ => ?_
    unfold Shear.opD; ring
  have hR : (∫ y in S.P.lo..S.P.hi, f y * S.opD κ B e y) =
      (∫ y in S.P.lo..S.P.hi, f y * (|S.UB B y| * e y)) -
      (∫ y in S.P.lo..S.P.hi, (S.P.φ y * f y) * S.Gev κ (fun y' => S.P.φ y' * e y') y) := by
    rw [← intervalIntegral.integral_sub hU_int' hker_fe]
    refine intervalIntegral.integral_congr fun y _ => ?_
    unfold Shear.opD; ring
  rw [hL, hR]
  have hU_eq : (∫ y in S.P.lo..S.P.hi, e y * (|S.UB B y| * f y)) =
      ∫ y in S.P.lo..S.P.hi, f y * (|S.UB B y| * e y) :=
    intervalIntegral.integral_congr fun y _ => by ring
  have hK_eq : (∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) * S.Gev κ (fun y' => S.P.φ y' * f y') y) =
      ∫ y in S.P.lo..S.P.hi, (S.P.φ y * f y) * S.Gev κ (fun y' => S.P.φ y' * e y') y := by
    simpa only [Shear.Gev, hS.hg, one_mul] using hkc.2.2
  rw [hU_eq, hK_eq]

private lemma opK_symm (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    {e f : ℝ → ℝ} (he : S.L2 e) (hf : S.L2 f) :
    S.ip e (S.opK κ B f) = S.ip f (S.opK κ B e) := by
  have hb := hS.blocks κ B hκ hB
  have hkc := kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) (-1)
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS he) (φ_mul_L2 hS hf)
  have hkc2 := kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) (-1)
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS hf) (φ_mul_L2 hS he)
  have hrew : ∀ y y', gker κ (y - y') + -1 * gker κ (y + y') = gker κ (y - y') - gker κ (y + y') :=
    fun _ _ => by ring
  have hint_ef : IntervalIntegrable (fun y => e y * S.opK κ B f y) volume S.P.lo S.P.hi :=
    intervalIntegrable_of_integrable_Eplus hS (he.integrable_mul (hb.K_L2 f hf))
  have hint_fe : IntervalIntegrable (fun y => f y * S.opK κ B e y) volume S.P.lo S.P.hi :=
    intervalIntegrable_of_integrable_Eplus hS (hf.integrable_mul (hb.K_L2 e he))
  have hker_ef : IntervalIntegrable
      (fun y => (S.P.φ y * e y) * S.God κ (fun y' => S.P.φ y' * f y') y) volume S.P.lo S.P.hi := by
    simpa only [Shear.God, hS.hg, hrew] using hkc.2.1
  have hker_fe : IntervalIntegrable
      (fun y => (S.P.φ y * f y) * S.God κ (fun y' => S.P.φ y' * e y') y) volume S.P.lo S.P.hi := by
    simpa only [Shear.God, hS.hg, hrew] using hkc2.2.1
  have hU_int : IntervalIntegrable (fun y => e y * (|S.UB B y| * f y)) volume S.P.lo S.P.hi := by
    refine (hint_ef.add hker_ef).congr fun y _ => ?_
    simp only [Shear.opK]; ring
  have hU_int' : IntervalIntegrable (fun y => f y * (|S.UB B y| * e y)) volume S.P.lo S.P.hi := by
    refine (hint_fe.add hker_fe).congr fun y _ => ?_
    simp only [Shear.opK]; ring
  unfold Shear.ip
  congr 1
  have hL : (∫ y in S.P.lo..S.P.hi, e y * S.opK κ B f y) =
      (∫ y in S.P.lo..S.P.hi, e y * (|S.UB B y| * f y)) -
      (∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) * S.God κ (fun y' => S.P.φ y' * f y') y) := by
    rw [← intervalIntegral.integral_sub hU_int hker_ef]
    refine intervalIntegral.integral_congr fun y _ => ?_
    unfold Shear.opK; ring
  have hR : (∫ y in S.P.lo..S.P.hi, f y * S.opK κ B e y) =
      (∫ y in S.P.lo..S.P.hi, f y * (|S.UB B y| * e y)) -
      (∫ y in S.P.lo..S.P.hi, (S.P.φ y * f y) * S.God κ (fun y' => S.P.φ y' * e y') y) := by
    rw [← intervalIntegral.integral_sub hU_int' hker_fe]
    refine intervalIntegral.integral_congr fun y _ => ?_
    unfold Shear.opK; ring
  rw [hL, hR]
  have hU_eq : (∫ y in S.P.lo..S.P.hi, e y * (|S.UB B y| * f y)) =
      ∫ y in S.P.lo..S.P.hi, f y * (|S.UB B y| * e y) :=
    intervalIntegral.integral_congr fun y _ => by ring
  have hK_eq : (∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) * S.God κ (fun y' => S.P.φ y' * f y') y) =
      ∫ y in S.P.lo..S.P.hi, (S.P.φ y * f y) * S.God κ (fun y' => S.P.φ y' * e y') y := by
    simpa only [Shear.God, hS.hg, hrew] using hkc.2.2
  rw [hU_eq, hK_eq]

private lemma vartheta_pos {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) : 0 < vartheta κ B := by
  unfold vartheta ell
  have : 0 < κ ^ 2 * (1 + max (log (1 / κ)) 0) :=
    mul_pos (sq_pos_of_pos hκ) (by linarith [le_max_right (log (1 / κ)) 0])
  exact lt_min zero_lt_one (by linarith)

private lemma vartheta_le_one (κ B : ℝ) : vartheta κ B ≤ 1 := min_le_left _ _

private lemma mstar_nonneg (hS : GoodShear S c C) {κ B : ℝ} (hB : 0 ≤ B) :
    0 ≤ S.mstar κ B := by
  unfold Shear.mstar
  have hφ := (normSqφ_pos hS).le
  have h1 : 0 ≤ max (log (1 / κ)) 0 := le_max_right _ _
  positivity

private lemma C_pos_of_goodShear (hS : GoodShear S c C) : 0 < C := by
  have hb := hS.blocks 1 0 zero_lt_one le_rfl
  have h1 := hb.K_lower S.u (u_L2 hS)
  have h2 := hb.K_upper S.u (u_L2 hS)
  rw [ip_u_u hS] at h1 h2
  have hϑ : 0 < vartheta 1 0 := vartheta_pos zero_lt_one le_rfl
  have hc := hS.c_pos
  nlinarith

/-- Lift `opD` to a bounded linear operator on `ShearL2 S`. -/
private noncomputable def opD_clm (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    ShearL2 S →L[ℝ] ShearL2 S := by
  have hb := hS.blocks κ B hκ hB
  let toLin : ShearL2 S →ₗ[ℝ] ShearL2 S :=
    { toFun := fun x => (hb.D_L2 x (Lp.memLp x)).toLp (S.opD κ B x)
      map_add' := fun x y => by
        apply Lp.ext
        have hxy : (fun t => (x + y : ShearL2 S) t) =ᵐ[volume.restrict S.P.Eplus]
            fun t => x t + y t := Lp.coeFn_add x y
        calc (((hb.D_L2 _ (Lp.memLp (x + y))).toLp (S.opD κ B (x + y : ShearL2 S)) : ShearL2 S) : ℝ → ℝ)
            =ᵐ[volume.restrict S.P.Eplus] S.opD κ B (x + y : ShearL2 S) := MemLp.coeFn_toLp _
          _ =ᵐ[volume.restrict S.P.Eplus] S.opD κ B (fun t => x t + y t) := opD_congr_ae hS κ B hxy
          _ =ᵐ[volume.restrict S.P.Eplus] fun t => S.opD κ B x t + S.opD κ B y t :=
              opD_add_ae hS hκ (Lp.memLp x) (Lp.memLp y)
          _ =ᵐ[volume.restrict S.P.Eplus] fun t =>
              ((hb.D_L2 x (Lp.memLp x)).toLp (S.opD κ B x) : ShearL2 S) t +
              ((hb.D_L2 y (Lp.memLp y)).toLp (S.opD κ B y) : ShearL2 S) t :=
              (MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm
          _ =ᵐ[volume.restrict S.P.Eplus] _ := (Lp.coeFn_add _ _).symm
      map_smul' := fun r x => by
        apply Lp.ext
        have hrx : (fun t => (r • x : ShearL2 S) t) =ᵐ[volume.restrict S.P.Eplus]
            fun t => r * x t := Lp.coeFn_smul r x
        calc (((hb.D_L2 _ (Lp.memLp (r • x))).toLp (S.opD κ B (r • x : ShearL2 S)) : ShearL2 S) : ℝ → ℝ)
            =ᵐ[volume.restrict S.P.Eplus] S.opD κ B (r • x : ShearL2 S) := MemLp.coeFn_toLp _
          _ =ᵐ[volume.restrict S.P.Eplus] S.opD κ B (fun t => r * x t) := opD_congr_ae hS κ B hrx
          _ =ᵐ[volume.restrict S.P.Eplus] fun t => r * S.opD κ B x t :=
              Eventually.of_forall (opD_smul S κ B r x)
          _ =ᵐ[volume.restrict S.P.Eplus] fun t =>
              r * ((hb.D_L2 x (Lp.memLp x)).toLp (S.opD κ B x) : ShearL2 S) t :=
              (MemLp.coeFn_toLp (hb.D_L2 x (Lp.memLp x))).symm.mono fun t ht => by dsimp only; rw [ht]
          _ =ᵐ[volume.restrict S.P.Eplus] _ := (Lp.coeFn_smul r _).symm }
  refine toLin.mkContinuous ((1 + B) * (C + S.mstar κ B)) fun x => ?_
  set y := toLin x
  have hy_ae : (y : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opD κ B x :=
    MemLp.coeFn_toLp (hb.D_L2 x (Lp.memLp x))
  have h1B : 0 < 1 + B := by linarith
  have hA := hb.A_bound x y (Lp.memLp x) (Lp.memLp y)
  have hip_xy : S.ip y (S.opD κ B x) = S.ip y y :=
    ip_congr_ae hS EventuallyEq.rfl hy_ae.symm
  rw [hip_xy] at hA
  have hcs_u : |S.ip y S.u * S.ip S.u x| ≤ √(S.ip x x) * √(S.ip y y) := by
    have hu_ae : (((u_L2 hS).toLp S.u : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.u :=
      MemLp.coeFn_toLp (u_L2 hS)
    have hu_norm : 2 * ‖(u_L2 hS).toLp S.u‖ ^ 2 = 1 := by
      rw [← ip_self_eq_two_norm_sq hS, ip_congr_ae hS hu_ae hu_ae, ip_u_u hS]
    have hux : |S.ip S.u x| ≤ √(S.ip x x) := by
      have h2 := abs_real_inner_le_norm ((u_L2 hS).toLp S.u) x
      have hu1 : S.ip S.u x = 2 * ⟪(u_L2 hS).toLp S.u, x⟫ := by
        rw [← ip_eq_two_inner hS]
        exact ip_congr_ae hS hu_ae.symm EventuallyEq.rfl
      rw [hu1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ip_self_eq_two_norm_sq hS]
      have hsq : (2 * ‖(u_L2 hS).toLp S.u‖ * ‖x‖) ^ 2 = 2 * ‖x‖ ^ 2 := by nlinarith
      calc 2 * |⟪(u_L2 hS).toLp S.u, x⟫| ≤ 2 * (‖(u_L2 hS).toLp S.u‖ * ‖x‖) := by gcongr
        _ = 2 * ‖(u_L2 hS).toLp S.u‖ * ‖x‖ := by ring
        _ = √((2 * ‖(u_L2 hS).toLp S.u‖ * ‖x‖) ^ 2) := (sqrt_sq (by positivity)).symm
        _ = √(2 * ‖x‖ ^ 2) := by rw [hsq]
    have huy : |S.ip y S.u| ≤ √(S.ip y y) := by
      have h2 := abs_real_inner_le_norm y ((u_L2 hS).toLp S.u)
      have hu1 : S.ip y S.u = 2 * ⟪y, (u_L2 hS).toLp S.u⟫ := by
        rw [← ip_eq_two_inner hS]
        exact ip_congr_ae hS EventuallyEq.rfl hu_ae.symm
      rw [hu1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), ip_self_eq_two_norm_sq hS]
      have hsq : (2 * ‖y‖ * ‖(u_L2 hS).toLp S.u‖) ^ 2 = 2 * ‖y‖ ^ 2 := by nlinarith
      calc 2 * |⟪y, (u_L2 hS).toLp S.u⟫| ≤ 2 * (‖y‖ * ‖(u_L2 hS).toLp S.u‖) := by gcongr
        _ = 2 * ‖y‖ * ‖(u_L2 hS).toLp S.u‖ := by ring
        _ = √((2 * ‖y‖ * ‖(u_L2 hS).toLp S.u‖) ^ 2) := (sqrt_sq (by positivity)).symm
        _ = √(2 * ‖y‖ ^ 2) := by rw [hsq]
    rw [abs_mul, mul_comm (√(S.ip x x))]
    exact mul_le_mul huy hux (abs_nonneg _) (sqrt_nonneg _)
  have hm_nn : 0 ≤ S.mstar κ B := mstar_nonneg hS hB
  have hyy_le : S.ip y y / (1 + B) ≤ (C + S.mstar κ B) * √(S.ip x x) * √(S.ip y y) := by
    have h1 := (abs_le.1 hA).2
    have h2 : -(S.mstar κ B * √(S.ip x x) * √(S.ip y y)) ≤ S.mstar κ B * S.ip y S.u * S.ip S.u x := by
      have : |S.mstar κ B * S.ip y S.u * S.ip S.u x| ≤ S.mstar κ B * (√(S.ip x x) * √(S.ip y y)) := by
        rw [mul_assoc, abs_mul, abs_of_nonneg hm_nn]
        exact mul_le_mul_of_nonneg_left hcs_u hm_nn
      linarith [(abs_le.1 this).1]
    linarith
  have hyy_le2 : S.ip y y ≤ ((1 + B) * (C + S.mstar κ B)) * √(S.ip x x) * √(S.ip y y) := by
    have := (div_le_iff₀ h1B).1 hyy_le
    linarith
  rw [ip_self_eq_two_norm_sq hS y, ip_self_eq_two_norm_sq hS x] at hyy_le2
  have hsx : √(2 * ‖x‖ ^ 2) = √2 * ‖x‖ := by
    rw [sqrt_mul (by norm_num), sqrt_sq (norm_nonneg _)]
  have hsy : √(2 * ‖y‖ ^ 2) = √2 * ‖y‖ := by
    rw [sqrt_mul (by norm_num), sqrt_sq (norm_nonneg _)]
  rw [hsx, hsy] at hyy_le2
  have h2y : 2 * ‖y‖ ^ 2 ≤ 2 * (((1 + B) * (C + S.mstar κ B)) * ‖x‖ * ‖y‖) := by
    have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    calc 2 * ‖y‖ ^ 2 ≤ (1 + B) * (C + S.mstar κ B) * (√2 * ‖x‖) * (√2 * ‖y‖) := hyy_le2
      _ = (√2 * √2) * (((1 + B) * (C + S.mstar κ B)) * ‖x‖ * ‖y‖) := by ring
      _ = 2 * (((1 + B) * (C + S.mstar κ B)) * ‖x‖ * ‖y‖) := by rw [hsq2]
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; have := C_pos_of_goodShear hS; positivity
  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    have : ‖y‖ * ‖y‖ ≤ ((1 + B) * (C + S.mstar κ B) * ‖x‖) * ‖y‖ := by linarith
    exact le_of_mul_le_mul_right this hypos

private lemma opD_clm_coeFn (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x : ShearL2 S) :
    ((opD_clm hS hκ hB x : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opD κ B x := by
  unfold opD_clm
  exact MemLp.coeFn_toLp ((hS.blocks κ B hκ hB).D_L2 x (Lp.memLp x))

private lemma opD_clm_symm (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x y : ShearL2 S) : ⟪x, opD_clm hS hκ hB y⟫ = ⟪opD_clm hS hκ hB x, y⟫ := by
  have h1 : S.ip x (opD_clm hS hκ hB y) = S.ip x (S.opD κ B y) :=
    ip_congr_ae hS EventuallyEq.rfl (opD_clm_coeFn hS hκ hB y)
  have h2 : S.ip y (opD_clm hS hκ hB x) = S.ip y (S.opD κ B x) :=
    ip_congr_ae hS EventuallyEq.rfl (opD_clm_coeFn hS hκ hB x)
  have h3 := opD_symm hS hκ hB (Lp.memLp x) (Lp.memLp y)
  rw [ip_eq_two_inner hS] at h1 h2
  have hcomm : ⟪opD_clm hS hκ hB x, y⟫ = ⟪y, opD_clm hS hκ hB x⟫ := real_inner_comm _ _
  linarith

/-- Lift `opK` to a bounded linear operator on `ShearL2 S`. -/
private noncomputable def opK_clm (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    ShearL2 S →L[ℝ] ShearL2 S := by
  have hb := hS.blocks κ B hκ hB
  let toLin : ShearL2 S →ₗ[ℝ] ShearL2 S :=
    { toFun := fun x => (hb.K_L2 x (Lp.memLp x)).toLp (S.opK κ B x)
      map_add' := fun x y => by
        apply Lp.ext
        have hxy : (fun t => (x + y : ShearL2 S) t) =ᵐ[volume.restrict S.P.Eplus]
            fun t => x t + y t := Lp.coeFn_add x y
        calc (((hb.K_L2 _ (Lp.memLp (x + y))).toLp (S.opK κ B (x + y : ShearL2 S)) : ShearL2 S) : ℝ → ℝ)
            =ᵐ[volume.restrict S.P.Eplus] S.opK κ B (x + y : ShearL2 S) := MemLp.coeFn_toLp _
          _ =ᵐ[volume.restrict S.P.Eplus] S.opK κ B (fun t => x t + y t) := opK_congr_ae hS κ B hxy
          _ =ᵐ[volume.restrict S.P.Eplus] fun t => S.opK κ B x t + S.opK κ B y t :=
              opK_add_ae hS hκ (Lp.memLp x) (Lp.memLp y)
          _ =ᵐ[volume.restrict S.P.Eplus] fun t =>
              ((hb.K_L2 x (Lp.memLp x)).toLp (S.opK κ B x) : ShearL2 S) t +
              ((hb.K_L2 y (Lp.memLp y)).toLp (S.opK κ B y) : ShearL2 S) t :=
              (MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm
          _ =ᵐ[volume.restrict S.P.Eplus] _ := (Lp.coeFn_add _ _).symm
      map_smul' := fun r x => by
        apply Lp.ext
        have hrx : (fun t => (r • x : ShearL2 S) t) =ᵐ[volume.restrict S.P.Eplus]
            fun t => r * x t := Lp.coeFn_smul r x
        calc (((hb.K_L2 _ (Lp.memLp (r • x))).toLp (S.opK κ B (r • x : ShearL2 S)) : ShearL2 S) : ℝ → ℝ)
            =ᵐ[volume.restrict S.P.Eplus] S.opK κ B (r • x : ShearL2 S) := MemLp.coeFn_toLp _
          _ =ᵐ[volume.restrict S.P.Eplus] S.opK κ B (fun t => r * x t) := opK_congr_ae hS κ B hrx
          _ =ᵐ[volume.restrict S.P.Eplus] fun t => r * S.opK κ B x t :=
              Eventually.of_forall (opK_smul S κ B r x)
          _ =ᵐ[volume.restrict S.P.Eplus] fun t =>
              r * ((hb.K_L2 x (Lp.memLp x)).toLp (S.opK κ B x) : ShearL2 S) t :=
              (MemLp.coeFn_toLp (hb.K_L2 x (Lp.memLp x))).symm.mono fun t ht => by dsimp only; rw [ht]
          _ =ᵐ[volume.restrict S.P.Eplus] _ := (Lp.coeFn_smul r _).symm }
  have h1B : 0 < 1 + B := by linarith
  have hCpos := C_pos_of_goodShear hS
  have hK_sym : ∀ u v : ShearL2 S, ⟪u, toLin v⟫ = ⟪toLin u, v⟫ := by
    intro u v
    have h1 : S.ip u (toLin v) = S.ip u (S.opK κ B v) :=
      ip_congr_ae hS EventuallyEq.rfl (MemLp.coeFn_toLp (hb.K_L2 v (Lp.memLp v)))
    have h2 : S.ip v (toLin u) = S.ip v (S.opK κ B u) :=
      ip_congr_ae hS EventuallyEq.rfl (MemLp.coeFn_toLp (hb.K_L2 u (Lp.memLp u)))
    have h3 := opK_symm hS hκ hB (Lp.memLp u) (Lp.memLp v)
    rw [ip_eq_two_inner hS] at h1 h2
    have hcomm : ⟪toLin u, v⟫ = ⟪v, toLin u⟫ := real_inner_comm _ _
    linarith
  have hK_nn : ∀ u : ShearL2 S, 0 ≤ ⟪u, toLin u⟫ := by
    intro u
    have h1 := hb.K_lower u (Lp.memLp u)
    have h2 : S.ip u (toLin u) = S.ip u (S.opK κ B u) :=
      ip_congr_ae hS EventuallyEq.rfl (MemLp.coeFn_toLp (hb.K_L2 u (Lp.memLp u)))
    rw [ip_eq_two_inner hS] at h2
    have hcs : S.ip S.u u ^ 2 ≤ S.ip u u := by
      have h3 := abs_real_inner_le_norm ((u_L2 hS).toLp S.u) u
      have hu_ae : (((u_L2 hS).toLp S.u : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.u :=
        MemLp.coeFn_toLp (u_L2 hS)
      have hu1 : S.ip S.u u = 2 * ⟪(u_L2 hS).toLp S.u, u⟫ := by
        rw [← ip_eq_two_inner hS]
        exact ip_congr_ae hS hu_ae.symm EventuallyEq.rfl
      have hu_norm : 2 * ‖(u_L2 hS).toLp S.u‖ ^ 2 = 1 := by
        rw [← ip_self_eq_two_norm_sq hS, ip_congr_ae hS hu_ae hu_ae, ip_u_u hS]
      rw [hu1, ip_self_eq_two_norm_sq hS]
      have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs, mul_pow] at h4
      nlinarith
    have hϑ := vartheta_pos hκ hB
    have hlow : 0 ≤ c * (vartheta κ B * S.ip S.u u ^ 2 + (S.ip u u - S.ip S.u u ^ 2)) :=
      mul_nonneg hS.c_pos.le (add_nonneg (mul_nonneg hϑ.le (sq_nonneg _)) (sub_nonneg.2 hcs))
    have hpos : 0 ≤ S.ip u (S.opK κ B u) / (1 + B) := hlow.trans h1
    have hpos2 : 0 ≤ S.ip u (S.opK κ B u) := by
      have := (le_div_iff₀ h1B).1 hpos; linarith
    linarith
  have hK_le : ∀ u : ShearL2 S, ⟪u, toLin u⟫ ≤ ((1 + B) * C) * ‖u‖ ^ 2 := by
    intro u
    have h1 := hb.K_upper u (Lp.memLp u)
    have h2 : S.ip u (toLin u) = S.ip u (S.opK κ B u) :=
      ip_congr_ae hS EventuallyEq.rfl (MemLp.coeFn_toLp (hb.K_L2 u (Lp.memLp u)))
    rw [ip_eq_two_inner hS] at h2
    have hϑle := vartheta_le_one κ B
    have h3 : vartheta κ B * S.ip S.u u ^ 2 + (S.ip u u - S.ip S.u u ^ 2) ≤ S.ip u u := by
      nlinarith [sq_nonneg (S.ip S.u u)]
    have h4 : S.ip u (S.opK κ B u) / (1 + B) ≤ C * S.ip u u :=
      h1.trans (mul_le_mul_of_nonneg_left h3 hCpos.le)
    have h5 : S.ip u (S.opK κ B u) ≤ (1 + B) * C * S.ip u u := by
      have := (div_le_iff₀ h1B).1 h4
      linarith
    rw [ip_self_eq_two_norm_sq hS] at h5
    linarith
  refine toLin.mkContinuous ((1 + B) * C) fun x => ?_
  set y := toLin x
  -- Cauchy-Schwarz for PSD symmetric `⟪·, toLin ·⟫` applied to `y` and `x`
  have hdisc : ⟪y, toLin x⟫ ^ 2 ≤ ⟪y, toLin y⟫ * ⟪x, toLin x⟫ := by
    have h : ∀ t : ℝ, 0 ≤ ⟪x, toLin x⟫ * (t * t) + 2 * ⟪y, toLin x⟫ * t + ⟪y, toLin y⟫ := by
      intro t
      have := hK_nn (y + t • x)
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial] at this
      rw [hK_sym x y, ← real_inner_comm (toLin x) y] at this
      nlinarith
    have := discrim_le_zero h
    unfold discrim at this
    nlinarith
  have hnorm_sq : ‖y‖ ^ 2 = ⟪y, toLin x⟫ := (real_inner_self_eq_norm_sq y).symm
  rw [← hnorm_sq] at hdisc
  have h1 : (‖y‖ ^ 2) ^ 2 ≤ ((1 + B) * C * ‖x‖ * ‖y‖) ^ 2 := by
    calc (‖y‖ ^ 2) ^ 2 ≤ ⟪y, toLin y⟫ * ⟪x, toLin x⟫ := hdisc
      _ ≤ ((1 + B) * C * ‖y‖ ^ 2) * ((1 + B) * C * ‖x‖ ^ 2) :=
          mul_le_mul (hK_le y) (hK_le x) (hK_nn x) (by positivity)
      _ = ((1 + B) * C * ‖x‖ * ‖y‖) ^ 2 := by ring
  have h2 : ‖y‖ ^ 2 ≤ (1 + B) * C * ‖x‖ * ‖y‖ := by
    have hnn : 0 ≤ (1 + B) * C * ‖x‖ * ‖y‖ := by positivity
    calc ‖y‖ ^ 2 = √((‖y‖ ^ 2) ^ 2) := (sqrt_sq (sq_nonneg _)).symm
      _ ≤ √(((1 + B) * C * ‖x‖ * ‖y‖) ^ 2) := sqrt_le_sqrt h1
      _ = (1 + B) * C * ‖x‖ * ‖y‖ := sqrt_sq hnn
  by_cases hy0 : ‖y‖ = 0
  · rw [hy0]; positivity
  · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
    have : ‖y‖ * ‖y‖ ≤ ((1 + B) * C * ‖x‖) * ‖y‖ := by linarith
    exact le_of_mul_le_mul_right this hypos

private lemma opK_clm_coeFn (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x : ShearL2 S) :
    ((opK_clm hS hκ hB x : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opK κ B x := by
  unfold opK_clm
  exact MemLp.coeFn_toLp ((hS.blocks κ B hκ hB).K_L2 x (Lp.memLp x))

private lemma opK_clm_symm (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x y : ShearL2 S) : ⟪x, opK_clm hS hκ hB y⟫ = ⟪opK_clm hS hκ hB x, y⟫ := by
  have h1 : S.ip x (opK_clm hS hκ hB y) = S.ip x (S.opK κ B y) :=
    ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ hB y)
  have h2 : S.ip y (opK_clm hS hκ hB x) = S.ip y (S.opK κ B x) :=
    ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ hB x)
  have h3 := opK_symm hS hκ hB (Lp.memLp x) (Lp.memLp y)
  rw [ip_eq_two_inner hS] at h1 h2
  have hcomm : ⟪opK_clm hS hκ hB x, y⟫ = ⟪y, opK_clm hS hκ hB x⟫ := real_inner_comm _ _
  linarith

/-- Bilinear forms on `ShearL2 S` matching `BlockAlgebra.Blocks`. -/
private noncomputable def ipBilin (S : Shear) : LinearMap.BilinForm ℝ (ShearL2 S) :=
  LinearMap.mk₂ ℝ (fun x y => 2 * ⟪x, y⟫)
    (fun x₁ x₂ y => by rw [inner_add_left]; ring)
    (fun r x y => by rw [inner_smul_left, conj_trivial]; ring)
    (fun x y₁ y₂ => by rw [inner_add_right]; ring)
    (fun r x y => by rw [inner_smul_right]; ring)

private noncomputable def dBilin (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    LinearMap.BilinForm ℝ (ShearL2 S) :=
  LinearMap.mk₂ ℝ (fun x y => (2 * ⟪x, opD_clm hS hκ hB y⟫) / (1 + B))
    (fun x₁ x₂ y => by rw [inner_add_left]; ring)
    (fun r x y => by rw [inner_smul_left, conj_trivial]; ring)
    (fun x y₁ y₂ => by rw [map_add, inner_add_right]; ring)
    (fun r x y => by rw [map_smul, inner_smul_right]; ring)

private noncomputable def kBilin (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    LinearMap.BilinForm ℝ (ShearL2 S) :=
  LinearMap.mk₂ ℝ (fun x y => (2 * ⟪x, opK_clm hS hκ hB y⟫) / (1 + B))
    (fun x₁ x₂ y => by rw [inner_add_left]; ring)
    (fun r x y => by rw [inner_smul_left, conj_trivial]; ring)
    (fun x y₁ y₂ => by rw [map_add, inner_add_right]; ring)
    (fun r x y => by rw [map_smul, inner_smul_right]; ring)

private noncomputable def uVec (hS : GoodShear S c C) : ShearL2 S := (u_L2 hS).toLp S.u

private lemma ipBilin_eq_ip (hS : GoodShear S c C) (x y : ShearL2 S) :
    ipBilin S x y = S.ip x y := (ip_eq_two_inner hS x y).symm

private lemma dBilin_eq_ip (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x y : ShearL2 S) : dBilin hS hκ hB x y = S.ip x (S.opD κ B y) / (1 + B) := by
  change (2 * ⟪x, opD_clm hS hκ hB y⟫) / (1 + B) = S.ip x (S.opD κ B y) / (1 + B)
  rw [← ip_eq_two_inner hS, ip_congr_ae hS EventuallyEq.rfl (opD_clm_coeFn hS hκ hB y)]

private lemma kBilin_eq_ip (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x y : ShearL2 S) : kBilin hS hκ hB x y = S.ip x (S.opK κ B y) / (1 + B) := by
  change (2 * ⟪x, opK_clm hS hκ hB y⟫) / (1 + B) = S.ip x (S.opK κ B y) / (1 + B)
  rw [← ip_eq_two_inner hS, ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ hB y)]

private lemma goodShear_blocks_form (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    BlockAlgebra.Blocks (ipBilin S) (dBilin hS hκ hB) (kBilin hS hκ hB)
      (uVec hS) (S.mstar κ B) (vartheta κ B) c C := by
  have hb := hS.blocks κ B hκ hB
  have hu_ae : ((uVec hS : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.u :=
    MemLp.coeFn_toLp _
  have hip_u_left : ∀ x : ShearL2 S, ipBilin S (uVec hS) x = S.ip S.u x := fun x => by
    rw [ipBilin_eq_ip hS]; exact ip_congr_ae hS hu_ae EventuallyEq.rfl
  have hip_u_right : ∀ x : ShearL2 S, ipBilin S x (uVec hS) = S.ip x S.u := fun x => by
    rw [ipBilin_eq_ip hS]; exact ip_congr_ae hS EventuallyEq.rfl hu_ae
  refine
    { ip_symm := fun x y => by
        change 2 * ⟪x, y⟫ = 2 * ⟪y, x⟫; rw [real_inner_comm]
      ip_nonneg := fun x => by
        change 0 ≤ 2 * ⟪x, x⟫; rw [real_inner_self_eq_norm_sq]; positivity
      d_symm := fun x y => by
        change (2 * ⟪x, opD_clm hS hκ hB y⟫) / (1 + B) = (2 * ⟪y, opD_clm hS hκ hB x⟫) / (1 + B)
        rw [opD_clm_symm hS hκ hB, real_inner_comm]
      k_symm := fun x y => by
        change (2 * ⟪x, opK_clm hS hκ hB y⟫) / (1 + B) = (2 * ⟪y, opK_clm hS hκ hB x⟫) / (1 + B)
        rw [opK_clm_symm hS hκ hB, real_inner_comm]
      u_unit := by rw [hip_u_left, ip_congr_ae hS EventuallyEq.rfl hu_ae, ip_u_u hS]
      c_pos := hS.c_pos
      ϑ_pos := vartheta_pos hκ hB
      ϑ_le := vartheta_le_one κ B
      m_nonneg := mstar_nonneg hS hB
      A_bound := fun e f => by
        rw [dBilin_eq_ip hS hκ hB, hip_u_right, hip_u_left, ipBilin_eq_ip hS, ipBilin_eq_ip hS]
        exact hb.A_bound e f (Lp.memLp e) (Lp.memLp f)
      A_lower := fun e he => by
        rw [hip_u_left] at he
        rw [ipBilin_eq_ip hS, dBilin_eq_ip hS hκ hB]
        exact hb.A_lower e (Lp.memLp e) he
      K_lower := fun e => by
        rw [hip_u_left, ipBilin_eq_ip hS, kBilin_eq_ip hS hκ hB]
        exact hb.K_lower e (Lp.memLp e)
      K_upper := fun e => by
        rw [hip_u_left, ipBilin_eq_ip hS, kBilin_eq_ip hS hκ hB]
        exact hb.K_upper e (Lp.memLp e)
      K_off := fun g => by
        have h1B : 0 < 1 + B := by linarith
        have hCpos := C_pos_of_goodShear hS
        have hϑ := vartheta_pos hκ hB
        set w : ℝ → ℝ := fun y => S.opK κ B S.u y - S.ip S.u (S.opK κ B S.u) * S.u y
        have hw_L2 : S.L2 w := (hb.K_L2 S.u (u_L2 hS)).sub ((u_L2 hS).const_mul _)
        set wv : ShearL2 S := hw_L2.toLp w
        have hw_ae : (wv : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] w := MemLp.coeFn_toLp _
        have heq_g : kBilin hS hκ hB g (uVec hS) - kBilin hS hκ hB (uVec hS) (uVec hS) * ipBilin S g (uVec hS) =
            S.ip g wv / (1 + B) := by
          rw [kBilin_eq_ip hS hκ hB g (uVec hS), kBilin_eq_ip hS hκ hB (uVec hS) (uVec hS),
            hip_u_right g]
          have h1 : S.ip g (S.opK κ B (uVec hS)) = S.ip g (S.opK κ B S.u) :=
            ip_congr_ae hS EventuallyEq.rfl (opK_congr_ae hS κ B hu_ae)
          have h2 : S.ip (uVec hS) (S.opK κ B (uVec hS)) = S.ip S.u (S.opK κ B S.u) :=
            ip_congr_ae hS hu_ae (opK_congr_ae hS κ B hu_ae)
          rw [h1, h2]
          have h3 : S.ip g wv = S.ip g (S.opK κ B S.u) - S.ip S.u (S.opK κ B S.u) * S.ip g S.u := by
            set α := S.ip S.u (S.opK κ B S.u)
            rw [ip_congr_ae hS EventuallyEq.rfl hw_ae, ip_eq_integral hS g w,
              ip_eq_integral hS g (S.opK κ B S.u), ip_eq_integral hS g S.u]
            have hint1 : Integrable (fun y => g y * S.opK κ B S.u y) (volume.restrict S.P.Eplus) :=
              (Lp.memLp g).integrable_mul (hb.K_L2 S.u (u_L2 hS))
            have hint2 : Integrable (fun y => g y * (α * S.u y))
                (volume.restrict S.P.Eplus) :=
              (Lp.memLp g).integrable_mul ((u_L2 hS).const_mul _)
            have hsub : (fun y => g y * w y) = fun y =>
                g y * S.opK κ B S.u y - g y * (α * S.u y) := by
              ext y; dsimp only [w, α]; ring
            rw [hsub, integral_sub hint1 hint2]
            have hmul : (fun y => g y * (α * S.u y)) =
                fun y => α * (g y * S.u y) := by ext y; ring
            rw [hmul, integral_const_mul]
            ring
          rw [h3]; ring
        rw [heq_g, abs_div, abs_of_pos h1B, div_le_iff₀ h1B]
        have hcs : |S.ip g wv| ≤ √(S.ip g g) * √(S.ip wv wv) := by
          rw [ip_eq_two_inner hS g wv, ip_self_eq_two_norm_sq hS g, ip_self_eq_two_norm_sq hS wv,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [sqrt_mul (by norm_num), sqrt_mul (by norm_num), sqrt_sq (norm_nonneg _),
            sqrt_sq (norm_nonneg _)]
          have h2 : √2 * ‖g‖ * (√2 * ‖wv‖) = 2 * (‖g‖ * ‖wv‖) := by
            have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
            calc √2 * ‖g‖ * (√2 * ‖wv‖) = (√2 * √2) * (‖g‖ * ‖wv‖) := by ring
              _ = 2 * (‖g‖ * ‖wv‖) := by rw [hsq2]
          rw [h2]
          exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm g wv) (by norm_num)
        have hww : √(S.ip wv wv) ≤ C * (1 + B) * vartheta κ B := by
          rw [ip_congr_ae hS hw_ae hw_ae]
          calc √(S.ip w w) ≤ √((C * (1 + B) * vartheta κ B) ^ 2) := sqrt_le_sqrt hb.K_off
            _ = C * (1 + B) * vartheta κ B := sqrt_sq (by positivity)
        rw [ipBilin_eq_ip hS g g]
        calc |S.ip g wv| ≤ √(S.ip g g) * √(S.ip wv wv) := hcs
          _ ≤ √(S.ip g g) * (C * (1 + B) * vartheta κ B) :=
              mul_le_mul_of_nonneg_left hww (sqrt_nonneg _)
          _ = C * vartheta κ B * √(S.ip g g) * (1 + B) := by ring }

/-! ### Schur-complement & `C²` operator smoothness bridge for `GoodShear` (internal) -/

/-- Unit vector in `ShearL2 S` (in the Hilbert norm `‖·‖`, where `S.ip x y = 2 * ⟪x, y⟫`). -/
private noncomputable def uUnit (hS : GoodShear S c C) : ShearL2 S := √2 • uVec hS

private lemma uVec_ae (hS : GoodShear S c C) :
    ((uVec hS : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.u :=
  MemLp.coeFn_toLp _

private lemma norm_uUnit (hS : GoodShear S c C) : ‖uUnit hS‖ = 1 := by
  have hu2 : 2 * ‖uVec hS‖ ^ 2 = 1 := by
    rw [← ip_self_eq_two_norm_sq hS, ip_congr_ae hS (uVec_ae hS) (uVec_ae hS), ip_u_u hS]
  have hsq : ‖uUnit hS‖ ^ 2 = 1 := by
    dsimp only [uUnit]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg 2), mul_pow,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hu2
  nlinarith [norm_nonneg (uUnit hS)]

private lemma ip_u_eq_sqrt2_inner (hS : GoodShear S c C) (x : ShearL2 S) :
    S.ip S.u x = √2 * ⟪uUnit hS, x⟫ := by
  have h1 : S.ip S.u x = 2 * ⟪uVec hS, x⟫ := by
    rw [← ip_eq_two_inner hS]
    exact ip_congr_ae hS (uVec_ae hS).symm EventuallyEq.rfl
  rw [h1]
  dsimp only [uUnit]
  rw [inner_smul_left, conj_trivial]
  have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  calc 2 * ⟪uVec hS, x⟫ = (√2 * √2) * ⟪uVec hS, x⟫ := by rw [hsq2]
    _ = √2 * (√2 * ⟪uVec hS, x⟫) := by ring

private lemma inner_uUnit_eq_zero_iff (hS : GoodShear S c C) (x : ShearL2 S) :
    ⟪uUnit hS, x⟫ = 0 ↔ S.ip S.u x = 0 := by
  rw [ip_u_eq_sqrt2_inner hS]
  have hs2 : √2 ≠ 0 := (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  exact ⟨fun h => by rw [h, mul_zero], fun h => (mul_eq_zero.1 h).resolve_left hs2⟩

/-- Scaled operators `D₀ = (1 + B)⁻¹ 𝒟` and `K₀ = (1 + B)⁻¹ 𝒦` on `ShearL2 S`. -/
private noncomputable def opD0 (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    ShearL2 S →L[ℝ] ShearL2 S :=
  (1 + B)⁻¹ • opD_clm hS hκ hB

private noncomputable def opK0 (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    ShearL2 S →L[ℝ] ShearL2 S :=
  (1 + B)⁻¹ • opK_clm hS hκ hB

private lemma inner_opD0_eq (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x y : ShearL2 S) :
    2 * ⟪x, opD0 hS hκ hB y⟫ = S.ip x (S.opD κ B y) / (1 + B) := by
  dsimp only [opD0]
  rw [smul_apply, inner_smul_right,
    ← ip_congr_ae hS EventuallyEq.rfl (opD_clm_coeFn hS hκ hB y), ip_eq_two_inner hS]
  ring

private lemma inner_opK0_eq (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x y : ShearL2 S) :
    2 * ⟪x, opK0 hS hκ hB y⟫ = S.ip x (S.opK κ B y) / (1 + B) := by
  dsimp only [opK0]
  rw [smul_apply, inner_smul_right,
    ← ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ hB y), ip_eq_two_inner hS]
  ring

private lemma opD0_symm (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x y : ShearL2 S) : ⟪x, opD0 hS hκ hB y⟫ = ⟪opD0 hS hκ hB x, y⟫ := by
  dsimp only [opD0]
  simp only [smul_apply, inner_smul_right, inner_smul_left, conj_trivial]
  rw [opD_clm_symm hS hκ hB]

private lemma opK0_symm (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x y : ShearL2 S) : ⟪x, opK0 hS hκ hB y⟫ = ⟪opK0 hS hκ hB x, y⟫ := by
  dsimp only [opK0]
  simp only [smul_apply, inner_smul_right, inner_smul_left, conj_trivial]
  rw [opK_clm_symm hS hκ hB]

private lemma opD0_coerc (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x : ShearL2 S) (hx : ⟪uUnit hS, x⟫ = 0) :
    c * ‖x‖ ^ 2 ≤ ⟪x, opD0 hS hκ hB x⟫ := by
  have hx' : S.ip S.u x = 0 := (inner_uUnit_eq_zero_iff hS x).1 hx
  have h1 := (hS.blocks κ B hκ hB).A_lower x (Lp.memLp x) hx'
  rw [ip_self_eq_two_norm_sq hS, ← inner_opD0_eq hS hκ hB] at h1
  linarith

private lemma opK0_lo (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x : ShearL2 S) : c * vartheta κ B * ‖x‖ ^ 2 ≤ ⟪x, opK0 hS hκ hB x⟫ := by
  have h1 := (hS.blocks κ B hκ hB).K_lower x (Lp.memLp x)
  rw [← inner_opK0_eq hS hκ hB, ip_self_eq_two_norm_sq hS] at h1
  have hcs : S.ip S.u x ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    rw [ip_u_eq_sqrt2_inner hS, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 := abs_real_inner_le_norm (uUnit hS) x
    rw [norm_uUnit hS, one_mul] at h2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at h3
    linarith
  have hϑ := vartheta_le_one κ B
  have hlow : c * vartheta κ B * (2 * ‖x‖ ^ 2) ≤
      c * (vartheta κ B * S.ip S.u x ^ 2 + (2 * ‖x‖ ^ 2 - S.ip S.u x ^ 2)) := by
    have : vartheta κ B * (2 * ‖x‖ ^ 2) ≤
        vartheta κ B * S.ip S.u x ^ 2 + (2 * ‖x‖ ^ 2 - S.ip S.u x ^ 2) := by
      nlinarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this hS.c_pos.le
  linarith

private lemma opK0_hi (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x : ShearL2 S) : ⟪x, opK0 hS hκ hB x⟫ ≤ C * ‖x‖ ^ 2 := by
  have h1 := (hS.blocks κ B hκ hB).K_upper x (Lp.memLp x)
  rw [← inner_opK0_eq hS hκ hB, ip_self_eq_two_norm_sq hS] at h1
  have hϑ := vartheta_le_one κ B
  have hCpos := C_pos_of_goodShear hS
  have hhi : vartheta κ B * S.ip S.u x ^ 2 + (2 * ‖x‖ ^ 2 - S.ip S.u x ^ 2) ≤ 2 * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (S.ip S.u x)]
  have h2 := mul_le_mul_of_nonneg_left hhi hCpos.le
  linarith

private lemma delta_set_nonempty (hS : GoodShear S c C) (κ B : ℝ) :
    {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)}.Nonempty :=
  ⟨S.ip S.u (S.opD κ B S.u) / (1 + B), S.u, u_L2 hS, ip_u_u hS, rfl⟩

private lemma delta_set_bddBelow (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) :
    BddBelow {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)} := by
  refine ⟨-(C + S.mstar κ B), ?_⟩
  rintro a ⟨e, he, h1, rfl⟩
  have hA := (hS.blocks κ B hκ hB).A_bound e e he he
  rw [h1, sqrt_one, mul_one, mul_one] at hA
  have hcs : S.ip S.u e ^ 2 ≤ 1 := by
    set x : ShearL2 S := he.toLp e
    have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e := MemLp.coeFn_toLp _
    have hx_norm : 2 * ‖x‖ ^ 2 = 1 := by
      rw [← ip_self_eq_two_norm_sq hS, ip_congr_ae hS hx_ae hx_ae, h1]
    have h2 : S.ip S.u e = √2 * ⟪uUnit hS, x⟫ := by
      rw [ip_congr_ae hS EventuallyEq.rfl hx_ae.symm, ip_u_eq_sqrt2_inner hS]
    rw [h2, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 := abs_real_inner_le_norm (uUnit hS) x
    rw [norm_uUnit hS, one_mul] at h3
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    nlinarith
  have hsym : S.ip e S.u = S.ip S.u e := by
    unfold Shear.ip; congr 1; exact intervalIntegral.integral_congr fun y _ => mul_comm _ _
  rw [hsym] at hA
  have hm : 0 ≤ S.mstar κ B := mstar_nonneg hS hB
  have hprod : S.mstar κ B * S.ip S.u e * S.ip S.u e ≤ S.mstar κ B := by
    have : S.mstar κ B * S.ip S.u e * S.ip S.u e = S.mstar κ B * S.ip S.u e ^ 2 := by ring
    rw [this]; nlinarith
  linarith [(abs_le.1 hA).1]

private lemma delta_le_inner_opD0 (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x : ShearL2 S) : S.Delta κ B * ‖x‖ ^ 2 ≤ ⟪x, opD0 hS hκ hB x⟫ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    set r : ℝ := 1 / (√2 * ‖x‖)
    have hr_pos : 0 < r := by positivity
    set y : ShearL2 S := r • x
    have hy1 : S.ip y y = 1 := by
      rw [ip_self_eq_two_norm_sq hS]
      dsimp only [y, r]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (√2 * ‖x‖)),
        mul_pow, one_div, inv_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hxn.ne']
    have hmem : S.ip y (S.opD κ B y) / (1 + B) ∈
        {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)} :=
      ⟨y, Lp.memLp y, hy1, rfl⟩
    have hle : S.Delta κ B ≤ S.ip y (S.opD κ B y) / (1 + B) :=
      csInf_le (delta_set_bddBelow hS hκ hB) hmem
    rw [← inner_opD0_eq hS hκ hB] at hle
    dsimp only [y] at hle
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial] at hle
    have hr2 : 2 * (r * (r * ⟪x, opD0 hS hκ hB x⟫)) = ⟪x, opD0 hS hκ hB x⟫ / ‖x‖ ^ 2 := by
      dsimp only [r]
      have hsq2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
      field_simp [hxn.ne', (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne']
      rw [hsq2]
    rw [hr2] at hle
    exact (le_div_iff₀ (sq_pos_of_pos hxn)).1 hle

private lemma exists_unit_lt_delta_add (hS : GoodShear S c C) {κ B ε : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ x : ShearL2 S, ‖x‖ = 1 ∧ ⟪x, opD0 hS hκ hB x⟫ < S.Delta κ B + ε := by
  obtain ⟨a, ⟨e, he, he1, rfl⟩, ha⟩ :=
    Real.lt_sInf_add_pos (delta_set_nonempty hS κ B) hε
  set x : ShearL2 S := √2 • he.toLp e
  have hx_ae : ((he.toLp e : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e :=
    MemLp.coeFn_toLp _
  have hnorm_e : 2 * ‖he.toLp e‖ ^ 2 = 1 := by
    rw [← ip_self_eq_two_norm_sq hS, ip_congr_ae hS hx_ae hx_ae, he1]
  have hx_norm : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg 2), mul_pow,
        sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact hnorm_e
    nlinarith [norm_nonneg x]
  have hx_inner : ⟪x, opD0 hS hκ hB x⟫ = S.ip e (S.opD κ B e) / (1 + B) := by
    dsimp only [x]
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
    calc √2 * (√2 * ⟪he.toLp e, opD0 hS hκ hB (he.toLp e)⟫)
        = (√2 * √2) * ⟪he.toLp e, opD0 hS hκ hB (he.toLp e)⟫ := by ring
      _ = 2 * ⟪he.toLp e, opD0 hS hκ hB (he.toLp e)⟫ := by rw [hsq2]
      _ = S.ip (he.toLp e) (S.opD κ B (he.toLp e)) / (1 + B) := inner_opD0_eq hS hκ hB _ _
      _ = S.ip e (S.opD κ B e) / (1 + B) := by
          rw [ip_congr_ae hS hx_ae (opD_congr_ae hS κ B hx_ae)]
  exact ⟨x, hx_norm, hx_inner.symm ▸ ha⟩

private lemma delta_lt_zero_iff_exists_neg (hS : GoodShear S c C) {κ B : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) :
    S.Delta κ B < 0 ↔ ∃ x : ShearL2 S, ⟪x, opD0 hS hκ hB x⟫ < 0 := by
  constructor
  · intro hlt
    obtain ⟨x, _, hx⟩ := exists_unit_lt_delta_add hS hκ hB (neg_pos.2 hlt)
    exact ⟨x, by linarith⟩
  · rintro ⟨x, hx⟩
    have h1 := delta_le_inner_opD0 hS hκ hB x
    by_cases hx0 : ‖x‖ = 0
    · rw [norm_eq_zero] at hx0; subst hx0; simp at hx
    · have hxn : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith

private lemma le_delta_iff (hS : GoodShear S c C) {κ B lam : ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) :
    (∀ x : ShearL2 S, lam * ‖x‖ ^ 2 ≤ ⟪x, opD0 hS hκ hB x⟫) ↔ lam ≤ S.Delta κ B := by
  constructor
  · intro h
    refine le_csInf (delta_set_nonempty hS κ B) ?_
    rintro a ⟨e, he, he1, rfl⟩
    set x : ShearL2 S := √2 • he.toLp e
    have hx_ae : ((he.toLp e : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e :=
      MemLp.coeFn_toLp _
    have hnorm_e : 2 * ‖he.toLp e‖ ^ 2 = 1 := by
      rw [← ip_self_eq_two_norm_sq hS, ip_congr_ae hS hx_ae hx_ae, he1]
    have hx_sq : ‖x‖ ^ 2 = 1 := by
      dsimp only [x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg 2), mul_pow,
        sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact hnorm_e
    have hx_in : ⟪x, opD0 hS hκ hB x⟫ = S.ip e (S.opD κ B e) / (1 + B) := by
      dsimp only [x]
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      have hsq2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
      calc √2 * (√2 * ⟪he.toLp e, opD0 hS hκ hB (he.toLp e)⟫)
          = (√2 * √2) * ⟪he.toLp e, opD0 hS hκ hB (he.toLp e)⟫ := by ring
        _ = 2 * ⟪he.toLp e, opD0 hS hκ hB (he.toLp e)⟫ := by rw [hsq2]
        _ = S.ip (he.toLp e) (S.opD κ B (he.toLp e)) / (1 + B) := inner_opD0_eq hS hκ hB _ _
        _ = S.ip e (S.opD κ B e) / (1 + B) := by
            rw [ip_congr_ae hS hx_ae (opD_congr_ae hS κ B hx_ae)]
    have h2 := h x
    rw [hx_sq, mul_one, hx_in] at h2
    exact h2
  · intro h x
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖)).trans (delta_le_inner_opD0 hS hκ hB x)

/-- **Lemma `l:blocks`, last part** (lines 1221–1225, 1250): `Δ(κ, B)` is a simple isolated
eigenvalue of `𝒟/𝔟` whenever it is smaller than a fixed positive constant `δ₁`: there is a
unit eigenvector and `𝒟/𝔟 ≥ 2δ₁` on its orthogonal complement. -/
theorem blocks_eigen (hS : GoodShear S c C) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ κ B : ℝ, 0 < κ → 0 ≤ B → S.Delta κ B < δ₁ →
      ∃ e₀, S.L2 e₀ ∧ S.ip e₀ e₀ = 1 ∧
        (∀ᵐ y ∂(volume.restrict S.P.Eplus),
          S.opD κ B e₀ y = (1 + B) * S.Delta κ B * e₀ y) ∧
        ∀ e, S.L2 e → S.ip e₀ e = 0 →
          2 * δ₁ * (1 + B) * S.ip e e ≤ S.ip e (S.opD κ B e) := by
  refine ⟨c / 2, half_pos hS.c_pos, fun κ B hκ hB hΔ => ?_⟩
  have h1B : 0 < 1 + B := by linarith
  obtain ⟨e₀', he₀'_norm, he₀'_eig, hgap⟩ :=
    SchurSpectral.blocks_eigen_abstract (norm_uUnit hS) hS.c_pos
      (opD0_symm hS hκ hB) (opD0_coerc hS hκ hB)
      (delta_le_inner_opD0 hS hκ hB) (fun ε hε => exists_unit_lt_delta_add hS hκ hB hε)
      (by linarith [hS.c_pos])
  set e₀L : ShearL2 S := (1 / √2) • e₀'
  refine ⟨(e₀L : ℝ → ℝ), Lp.memLp e₀L, ?_, ?_, ?_⟩
  · rw [ip_self_eq_two_norm_sq hS]
    dsimp only [e₀L]
    rw [norm_smul, he₀'_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / √2), div_pow, one_pow,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · have hD_eq : opD_clm hS hκ hB e₀L = ((1 + B) * S.Delta κ B) • e₀L := by
      have h1 : opD0 hS hκ hB e₀L = S.Delta κ B • e₀L := by
        dsimp only [e₀L]
        rw [map_smul, he₀'_eig, smul_comm]
      dsimp only [opD0] at h1
      rw [smul_apply] at h1
      have h2 := congrArg (fun z : ShearL2 S => (1 + B) • z) h1
      rw [smul_smul, mul_inv_cancel₀ h1B.ne', one_smul, smul_smul] at h2
      exact h2
    have hcoe := opD_clm_coeFn hS hκ hB e₀L
    have hsmul : (((((1 + B) * S.Delta κ B) • e₀L : ShearL2 S) : ℝ → ℝ)) =ᵐ[volume.restrict S.P.Eplus]
        fun y => (1 + B) * S.Delta κ B * e₀L y := Lp.coeFn_smul _ _
    rw [hD_eq] at hcoe
    exact hcoe.symm.trans hsmul
  · intro e he horth
    set x : ShearL2 S := he.toLp e
    have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e := MemLp.coeFn_toLp _
    have h_in0 : ⟪e₀', x⟫ = 0 := by
      have h1 : S.ip e₀L x = 0 := by
        rw [ip_congr_ae hS EventuallyEq.rfl hx_ae]; exact horth
      rw [ip_eq_two_inner hS] at h1
      dsimp only [e₀L] at h1
      rw [inner_smul_left, conj_trivial] at h1
      have hc0 : (2 * (1 / √2) : ℝ) ≠ 0 := by positivity
      have h2 : (2 * (1 / √2)) * ⟪e₀', x⟫ = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hc0
    have hgx := hgap x h_in0
    have hD_ip : 2 * ⟪x, opD0 hS hκ hB x⟫ = S.ip e (S.opD κ B e) / (1 + B) := by
      rw [inner_opD0_eq hS hκ hB, ip_congr_ae hS hx_ae (opD_congr_ae hS κ B hx_ae)]
    have hx_ip : 2 * ‖x‖ ^ 2 = S.ip e e := by
      rw [← ip_self_eq_two_norm_sq hS, ip_congr_ae hS hx_ae hx_ae]
    have hdiv : c * S.ip e e ≤ S.ip e (S.opD κ B e) / (1 + B) := by
      rw [← hx_ip, ← hD_ip]; linarith [mul_le_mul_of_nonneg_left hgx (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul := (le_div_iff₀ h1B).1 hdiv
    linarith

/-- **The growing direction exists exactly in the unstable region and is unique**
(lines 1255–1272): if `Δ < 0`, `𝓗 = 𝒦^{1/2} 𝒟 𝒦^{1/2}` has one simple negative eigenvalue
`-z²`. -/
theorem critical_iff (hS : GoodShear S c C) (κ B : ℝ) (hκ : 0 < κ) (hB : 0 ≤ B) :
    (∃ z q Pv, S.IsCritical κ B z q Pv) ↔ S.Delta κ B < 0 := by
  have h1B : 0 < 1 + B := by linarith
  rw [delta_lt_zero_iff_exists_neg hS hκ hB]
  constructor
  · rintro ⟨z, q, Pv, hcr⟩
    set qL : ShearL2 S := hcr.q_L2.toLp q
    have hq_ae : (qL : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q := MemLp.coeFn_toLp _
    refine ⟨qL, ?_⟩
    have h1 := inner_opD0_eq hS hκ hB qL qL
    rw [ip_congr_ae hS hq_ae (opD_congr_ae hS κ B hq_ae), hcr.norm] at h1
    have hneg : (-1 : ℝ) / (1 + B) < 0 := div_neg_of_neg_of_pos (by norm_num) h1B
    linarith
  · intro hex
    have hϑ : 0 < vartheta κ B := vartheta_pos hκ hB
    have hCpos := C_pos_of_goodShear hS
    obtain ⟨ζ, q', P', hζ, hDq', hKP', hnorm', hsign'⟩ :=
      (SchurSpectral.critical_iff_abstract (norm_uUnit hS) hS.c_pos (mul_pos hS.c_pos hϑ) hCpos
        (opD0_symm hS hκ hB) (opK0_symm hS hκ hB) (opD0_coerc hS hκ hB)
        (opK0_lo hS hκ hB) (opK0_hi hS hκ hB)).2 hex
    set s : ℝ := 1 / √(2 * (1 + B))
    have hs_pos : 0 < s := by positivity
    set qL : ShearL2 S := s • q'
    set PL : ShearL2 S := s • P'
    set z : ℝ := (1 + B) * ζ
    have hz_pos : 0 < z := mul_pos h1B hζ
    refine ⟨z, (qL : ℝ → ℝ), (PL : ℝ → ℝ), ?_⟩
    refine
      { z_pos := hz_pos
        q_L2 := Lp.memLp qL
        P_L2 := Lp.memLp PL
        eqD := ?_
        eqK := ?_
        norm := ?_
        sign := ?_ }
    · have hD_eq : opD_clm hS hκ hB qL = (-z) • PL := by
        have h1 : opD0 hS hκ hB qL = (-ζ) • PL := by
          dsimp only [qL, PL]; rw [map_smul, hDq', smul_comm]
        dsimp only [opD0] at h1
        rw [smul_apply] at h1
        have h2 := congrArg (fun v : ShearL2 S => (1 + B) • v) h1
        rw [smul_smul, mul_inv_cancel₀ h1B.ne', one_smul, smul_smul] at h2
        convert h2 using 2; dsimp only [z]; ring
      have hcoe := opD_clm_coeFn hS hκ hB qL
      rw [hD_eq] at hcoe
      exact hcoe.symm.trans (Lp.coeFn_smul (-z) PL)
    · have hK_eq : opK_clm hS hκ hB PL = z • qL := by
        have h1 : opK0 hS hκ hB PL = ζ • qL := by
          dsimp only [qL, PL]; rw [map_smul, hKP', smul_comm]
        dsimp only [opK0] at h1
        rw [smul_apply] at h1
        have h2 := congrArg (fun v : ShearL2 S => (1 + B) • v) h1
        rw [smul_smul, mul_inv_cancel₀ h1B.ne', one_smul, smul_smul] at h2
        exact h2
      have hcoe := opK_clm_coeFn hS hκ hB PL
      rw [hK_eq] at hcoe
      exact hcoe.symm.trans (Lp.coeFn_smul z qL)
    · have h1 := inner_opD0_eq hS hκ hB qL qL
      dsimp only [qL] at h1
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, hnorm'] at h1
      have hs2 : 2 * (s * (s * (-1))) = -1 / (1 + B) := by
        dsimp only [s]
        have hpos2 : 0 < 2 * (1 + B) := by positivity
        field_simp [(sqrt_pos.2 hpos2).ne', h1B.ne']
        rw [show √(2 * (1 + B)) ^ 2 = 2 * (1 + B) from sq_sqrt hpos2.le]
      rw [hs2] at h1
      have h2 := (eq_div_iff h1B.ne').1 h1.symm
      field_simp [h1B.ne'] at h2
      linarith
    · rw [ip_u_eq_sqrt2_inner hS]
      dsimp only [qL]
      rw [inner_smul_right]
      positivity

/-! ### `C²` operator-norm smoothness of `opD0`, `opK0` on `(0, ∞)` and `blocks_crossing` -/

/-- A uniform nonnegative upper bound for `|S.P.φ|` on `S.P.Eplus`. -/
private lemma Eplus_finiteMeasure (S : Shear) : IsFiniteMeasure (volume.restrict S.P.Eplus) :=
  ⟨by simp [Profile.Eplus, Real.volume_Icc]⟩

private noncomputable def φBound (hS : GoodShear S c C) : ℝ :=
  max 0 ((isCompact_Icc (a := S.P.lo) (b := S.P.hi)).exists_bound_of_continuousOn
    hS.strip.φ_smooth.continuous.continuousOn).choose

private lemma φBound_nonneg (hS : GoodShear S c C) : 0 ≤ φBound hS := le_max_left _ _

private lemma abs_φ_le_φBound (hS : GoodShear S c C) {y : ℝ} (hy : y ∈ S.P.Eplus) :
    |S.P.φ y| ≤ φBound hS := by
  have h1 := ((isCompact_Icc (a := S.P.lo) (b := S.P.hi)).exists_bound_of_continuousOn
    hS.strip.φ_smooth.continuous.continuousOn).choose_spec y hy
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_right _ _)

/-- Cauchy–Schwarz on `L²(E₊)`: `∫_{E₊} |x| ≤ √(hi - lo) * ‖x‖`. -/
private lemma integral_abs_le_sqrt_len_mul_norm (hS : GoodShear S c C) (x : ShearL2 S) :
    ∫ y, |x y| ∂(volume.restrict S.P.Eplus) ≤ √(S.P.hi - S.P.lo) * ‖x‖ := by
  set μ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := Eplus_finiteMeasure S
  set len := S.P.hi - S.P.lo
  have hlen : 0 < len := sub_pos.2 hS.strip.lo_lt_hi
  have hI : Integrable (fun y => |x y|) μ := by
    simpa only [Real.norm_eq_abs] using ((Lp.memLp x).integrable one_le_two).norm
  have hx2 : Integrable (fun y => x y ^ 2) μ := (Lp.memLp x).integrable_sq
  have hnorm_sq : ∫ y, x y ^ 2 ∂μ = ‖x‖ ^ 2 := by
    have h1 := ip_self_eq_two_norm_sq hS x
    rw [ip_eq_integral hS] at h1
    have h2 : (fun y => x y * x y) = fun y => x y ^ 2 := by ext y; ring
    rw [h2] at h1; linarith
  have hq : ∀ t : ℝ, 0 ≤ len * (t * t) + 2 * (∫ y, |x y| ∂μ) * t + ‖x‖ ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ y, (|x y| + t) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h1m : Integrable (fun y => (2 * t) * |x y|) μ := hI.const_mul (2 * t)
    have h01 : Integrable (fun y => x y ^ 2 + (2 * t) * |x y|) μ := hx2.add h1m
    have h1i : Integrable (fun _ : ℝ => t * t) μ := integrableOn_const (by simp [Profile.Eplus])
    have hexp : (fun y => (|x y| + t) ^ 2) = fun y => (x y ^ 2 + (2 * t) * |x y|) + t * t := by
      ext y; rw [add_sq, sq_abs]; ring
    rw [hexp, integral_add h01 h1i, integral_add hx2 h1m, integral_const_mul,
      setIntegral_const, smul_eq_mul, hnorm_sq] at hnn
    have hvol : volume.real S.P.Eplus = len := Real.volume_real_Icc_of_le (Eplus_lo_le_hi hS)
    rw [hvol] at hnn
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hsq : (∫ y, |x y| ∂μ) ^ 2 ≤ (√len * ‖x‖) ^ 2 := by
    rw [mul_pow, sq_sqrt hlen.le]; nlinarith
  have hnn_int : 0 ≤ ∫ y, |x y| ∂μ := integral_nonneg fun _ => abs_nonneg _
  nlinarith [mul_nonneg (sqrt_nonneg len) (norm_nonneg x)]

private noncomputable def bddKernRaw (S : Shear) (K : ℝ → ℝ) (sgn : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  -S.P.φ y * (2 * π)⁻¹ *
    ∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y') ∂(volume.restrict S.P.Eplus)

private lemma bddKernRaw_integrable (hS : GoodShear S c C)
    (K : ℝ → ℝ) (hKm : Measurable K) (M : ℝ) (hM : 0 ≤ M) (hKb : ∀ v, |K v| ≤ M)
    (sgn : ℝ) (hsgn : |sgn| ≤ 1) (f : ShearL2 S) (y : ℝ) :
    Integrable (fun y' => (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y'))
      (volume.restrict S.P.Eplus) := by
  set μ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := Eplus_finiteMeasure S
  set Mφ := φBound hS
  have hMφ : 0 ≤ Mφ := φBound_nonneg hS
  have hf1 : Integrable (fun y' => |f y'|) μ := by
    simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
  have hK_m : Measurable (fun y' => K (y - y') + sgn * K (y + y')) :=
    (hKm.comp (measurable_const.sub measurable_id)).add
      (measurable_const.mul (hKm.comp (measurable_const.add measurable_id)))
  refine (hf1.const_mul (2 * M * Mφ)).mono'
    (hK_m.aestronglyMeasurable.mul (φ_mul_L2 hS (Lp.memLp f)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hK_le : |K (y - y') + sgn * K (y + y')| ≤ 2 * M := by
    calc |K (y - y') + sgn * K (y + y')| ≤ |K (y - y')| + |sgn * K (y + y')| := abs_add_le _ _
      _ = |K (y - y')| + |sgn| * |K (y + y')| := by rw [abs_mul]
      _ ≤ M + 1 * M := add_le_add (hKb _) (mul_le_mul hsgn (hKb _) (abs_nonneg _) zero_le_one)
      _ = 2 * M := by ring
  have hφ' := abs_φ_le_φBound hS hy'
  calc |K (y - y') + sgn * K (y + y')| * (|S.P.φ y'| * |f y'|)
      ≤ (2 * M) * (Mφ * |f y'|) := by gcongr
    _ = 2 * M * Mφ * |f y'| := by ring

private lemma bddKernRaw_memLp (hS : GoodShear S c C)
    (K : ℝ → ℝ) (hKm : Measurable K) (M : ℝ) (hM : 0 ≤ M) (hKb : ∀ v, |K v| ≤ M)
    (sgn : ℝ) (hsgn : |sgn| ≤ 1) (f : ShearL2 S) :
    MemLp (bddKernRaw S K sgn f) 2 (volume.restrict S.P.Eplus) := by
  set μ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := Eplus_finiteMeasure S
  set Mφ := φBound hS
  have hMφ : 0 ≤ Mφ := φBound_nonneg hS
  set len := S.P.hi - S.P.lo
  have hlen : 0 < len := sub_pos.2 hS.strip.lo_lt_hi
  let fm := (Lp.memLp f).aestronglyMeasurable.mk f
  have hfm_sm : StronglyMeasurable fm := (Lp.memLp f).aestronglyMeasurable.stronglyMeasurable_mk
  have hfm_ae : (f : ℝ → ℝ) =ᵐ[μ] fm := (Lp.memLp f).aestronglyMeasurable.ae_eq_mk
  have hjoint_sm : StronglyMeasurable (fun p : ℝ × ℝ =>
      (K (p.1 - p.2) + sgn * K (p.1 + p.2)) * (S.P.φ p.2 * fm p.2)) :=
    (((hKm.comp (measurable_fst.sub measurable_snd)).add
      (measurable_const.mul (hKm.comp (measurable_fst.add measurable_snd)))).stronglyMeasurable).mul
      ((hS.strip.φ_smooth.continuous.comp continuous_snd).stronglyMeasurable.mul
        (hfm_sm.comp_measurable measurable_snd))
  have hint_sm : StronglyMeasurable (fun y =>
      ∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * fm y') ∂μ) :=
    hjoint_sm.integral_prod_right'
  have hraw_eq : bddKernRaw S K sgn f = fun y =>
      -S.P.φ y * (2 * π)⁻¹ * ∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * fm y') ∂μ := by
    ext y; dsimp only [bddKernRaw]; congr 1
    refine integral_congr_ae ?_
    filter_upwards [hfm_ae] with y' hy'; rw [hy']
  have hraw_asm : AEStronglyMeasurable (bddKernRaw S K sgn f) μ := by
    rw [hraw_eq]
    exact (((hS.strip.φ_smooth.continuous.neg.mul continuous_const).stronglyMeasurable).mul hint_sm).aestronglyMeasurable
  refine MemLp.of_bound hraw_asm ((Mφ ^ 2 * √len / π) * M * ‖f‖) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  dsimp only [bddKernRaw]
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.2 (mul_pos two_pos pi_pos))]
  have hφy := abs_φ_le_φBound hS hy
  have hI_le : |∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y') ∂μ| ≤
      2 * M * Mφ * (√len * ‖f‖) := by
    have hf1 : Integrable (fun y' => |f y'|) μ := by
      simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
    calc |∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y') ∂μ|
        ≤ ∫ y', |(K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y')| ∂μ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y', (2 * M * Mφ) * |f y'| ∂μ := by
          refine integral_mono_ae (bddKernRaw_integrable hS K hKm M hM hKb sgn hsgn f y).norm
            (hf1.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
          rw [abs_mul, abs_mul]
          have hK_le : |K (y - y') + sgn * K (y + y')| ≤ 2 * M := by
            calc |K (y - y') + sgn * K (y + y')| ≤ |K (y - y')| + |sgn * K (y + y')| := abs_add_le _ _
              _ = |K (y - y')| + |sgn| * |K (y + y')| := by rw [abs_mul]
              _ ≤ M + 1 * M := add_le_add (hKb _) (mul_le_mul hsgn (hKb _) (abs_nonneg _) zero_le_one)
              _ = 2 * M := by ring
          have hφ' := abs_φ_le_φBound hS hy'
          calc |K (y - y') + sgn * K (y + y')| * (|S.P.φ y'| * |f y'|)
              ≤ (2 * M) * (Mφ * |f y'|) := by gcongr
            _ = 2 * M * Mφ * |f y'| := by ring
      _ = (2 * M * Mφ) * ∫ y', |f y'| ∂μ := integral_const_mul _ _
      _ ≤ (2 * M * Mφ) * (√len * ‖f‖) :=
          mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_len_mul_norm hS f) (by positivity)
  calc |S.P.φ y| * (2 * π)⁻¹ * |∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y') ∂μ|
      ≤ Mφ * (2 * π)⁻¹ * (2 * M * Mφ * (√len * ‖f‖)) := by gcongr
    _ = (Mφ ^ 2 * √len / π) * M * ‖f‖ := by field_simp [pi_pos.ne']

/-- Construct the bounded integral operator
`x ↦ (y ↦ -φ(y) (2π)⁻¹ ∫_{E₊} (K(y-y') + sgn * K(y+y')) φ(y') x(y') dy')`
on `ShearL2 S` for any measurable bounded kernel `K` (`|K| ≤ M`, `|sgn| ≤ 1`). -/
private noncomputable def bddKernOp (hS : GoodShear S c C)
    (K : ℝ → ℝ) (hKm : Measurable K) (M : ℝ) (hM : 0 ≤ M) (hKb : ∀ v, |K v| ≤ M)
    (sgn : ℝ) (hsgn : |sgn| ≤ 1) : ShearL2 S →L[ℝ] ShearL2 S := by
  set μ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := Eplus_finiteMeasure S
  set Mφ := φBound hS
  have hMφ : 0 ≤ Mφ := φBound_nonneg hS
  set len := S.P.hi - S.P.lo
  have hlen : 0 < len := sub_pos.2 hS.strip.lo_lt_hi
  let toLin : ShearL2 S →ₗ[ℝ] ShearL2 S :=
    { toFun := fun f => (bddKernRaw_memLp hS K hKm M hM hKb sgn hsgn f).toLp (bddKernRaw S K sgn f)
      map_add' := fun f g => by
        apply Lp.ext
        have hfg := Lp.coeFn_add f g
        have hstep : bddKernRaw S K sgn (f + g : ShearL2 S) = fun y => bddKernRaw S K sgn f y + bddKernRaw S K sgn g y := by
          ext y; dsimp only [bddKernRaw]
          have hcongr : (∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * (f + g : ShearL2 S) y') ∂μ) =
              ∫ y', ((K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y') +
                (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * g y')) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hfg] with y' hy'; rw [hy', Pi.add_apply]; ring
          rw [hcongr, integral_add (bddKernRaw_integrable hS K hKm M hM hKb sgn hsgn f y)
            (bddKernRaw_integrable hS K hKm M hM hKb sgn hsgn g y)]; ring
        calc (((bddKernRaw_memLp hS K hKm M hM hKb sgn hsgn (f + g)).toLp (bddKernRaw S K sgn (f + g : ShearL2 S)) : ShearL2 S) : ℝ → ℝ)
            =ᵐ[μ] bddKernRaw S K sgn (f + g : ShearL2 S) := MemLp.coeFn_toLp _
          _ =ᵐ[μ] fun y => bddKernRaw S K sgn f y + bddKernRaw S K sgn g y := Eventually.of_forall (congrFun hstep)
          _ =ᵐ[μ] fun y => ((bddKernRaw_memLp hS K hKm M hM hKb sgn hsgn f).toLp (bddKernRaw S K sgn f) : ShearL2 S) y +
              ((bddKernRaw_memLp hS K hKm M hM hKb sgn hsgn g).toLp (bddKernRaw S K sgn g) : ShearL2 S) y :=
              (MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm
          _ =ᵐ[μ] _ := (Lp.coeFn_add _ _).symm
      map_smul' := fun r f => by
        apply Lp.ext
        have hrf := Lp.coeFn_smul r f
        have hstep : bddKernRaw S K sgn (r • f : ShearL2 S) = fun y => r * bddKernRaw S K sgn f y := by
          ext y; dsimp only [bddKernRaw]
          have hcongr : (∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * (r • f : ShearL2 S) y') ∂μ) =
              ∫ y', r * ((K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y')) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hrf] with y' hy'; rw [hy', Pi.smul_apply, smul_eq_mul]; ring
          rw [hcongr, integral_const_mul]; ring
        calc (((bddKernRaw_memLp hS K hKm M hM hKb sgn hsgn (r • f)).toLp (bddKernRaw S K sgn (r • f : ShearL2 S)) : ShearL2 S) : ℝ → ℝ)
            =ᵐ[μ] bddKernRaw S K sgn (r • f : ShearL2 S) := MemLp.coeFn_toLp _
          _ =ᵐ[μ] fun y => r * bddKernRaw S K sgn f y := Eventually.of_forall (congrFun hstep)
          _ =ᵐ[μ] fun y => r * ((bddKernRaw_memLp hS K hKm M hM hKb sgn hsgn f).toLp (bddKernRaw S K sgn f) : ShearL2 S) y :=
              (MemLp.coeFn_toLp (bddKernRaw_memLp hS K hKm M hM hKb sgn hsgn f)).symm.mono fun y hy => by dsimp only; rw [hy]
          _ =ᵐ[μ] _ := (Lp.coeFn_smul r _).symm }
  refine toLin.mkContinuous ((Mφ ^ 2 * len / π) * M) fun f => ?_
  have hcoe : ((toLin f : ShearL2 S) : ℝ → ℝ) =ᵐ[μ] bddKernRaw S K sgn f :=
    MemLp.coeFn_toLp (bddKernRaw_memLp hS K hKm M hM hKb sgn hsgn f)
  have hpt : ∀ᵐ y ∂μ, |(toLin f : ShearL2 S) y| ≤ (Mφ ^ 2 * √len / π) * M * ‖f‖ := by
    filter_upwards [hcoe, ae_restrict_mem measurableSet_Icc] with y hy hyE
    rw [hy]
    dsimp only [bddKernRaw]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.2 (mul_pos two_pos pi_pos))]
    have hφy := abs_φ_le_φBound hS hyE
    have hI_le : |∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y') ∂μ| ≤
        2 * M * Mφ * (√len * ‖f‖) := by
      have hf1 : Integrable (fun y' => |f y'|) μ := by
        simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
      calc |∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y') ∂μ|
          ≤ ∫ y', |(K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y')| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y', (2 * M * Mφ) * |f y'| ∂μ := by
            refine integral_mono_ae (bddKernRaw_integrable hS K hKm M hM hKb sgn hsgn f y).norm
              (hf1.const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
            rw [abs_mul, abs_mul]
            have hK_le : |K (y - y') + sgn * K (y + y')| ≤ 2 * M := by
              calc |K (y - y') + sgn * K (y + y')| ≤ |K (y - y')| + |sgn * K (y + y')| := abs_add_le _ _
                _ = |K (y - y')| + |sgn| * |K (y + y')| := by rw [abs_mul]
                _ ≤ M + 1 * M := add_le_add (hKb _) (mul_le_mul hsgn (hKb _) (abs_nonneg _) zero_le_one)
                _ = 2 * M := by ring
            have hφ' := abs_φ_le_φBound hS hy'
            calc |K (y - y') + sgn * K (y + y')| * (|S.P.φ y'| * |f y'|)
                ≤ (2 * M) * (Mφ * |f y'|) := by gcongr
              _ = 2 * M * Mφ * |f y'| := by ring
        _ = (2 * M * Mφ) * ∫ y', |f y'| ∂μ := integral_const_mul _ _
        _ ≤ (2 * M * Mφ) * (√len * ‖f‖) :=
            mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_len_mul_norm hS f) (by positivity)
    calc |S.P.φ y| * (2 * π)⁻¹ * |∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y') ∂μ|
        ≤ Mφ * (2 * π)⁻¹ * (2 * M * Mφ * (√len * ‖f‖)) := by gcongr
      _ = (Mφ ^ 2 * √len / π) * M * ‖f‖ := by field_simp [pi_pos.ne']
  set Cpt := (Mφ ^ 2 * √len / π) * M * ‖f‖
  have hCpt : 0 ≤ Cpt := by positivity
  have hsq : ‖toLin f‖ ^ 2 ≤ ((Mφ ^ 2 * len / π) * M * ‖f‖) ^ 2 := by
    have hnorm_sq : ∫ y, (toLin f : ShearL2 S) y ^ 2 ∂μ = ‖toLin f‖ ^ 2 := by
      have h1 := ip_self_eq_two_norm_sq hS (toLin f)
      rw [ip_eq_integral hS] at h1
      have h2 : (fun y => (toLin f : ShearL2 S) y * (toLin f : ShearL2 S) y) =
          fun y => (toLin f : ShearL2 S) y ^ 2 := by ext y; ring
      rw [h2] at h1; linarith
    rw [← hnorm_sq]
    have hle : ∫ y, (toLin f : ShearL2 S) y ^ 2 ∂μ ≤ ∫ _ : ℝ, Cpt ^ 2 ∂μ := by
      refine integral_mono_ae (Lp.memLp (toLin f)).integrable_sq (integrableOn_const (by simp [Profile.Eplus])) ?_
      filter_upwards [hpt] with y hy
      have := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rwa [sq_abs] at this
    rw [setIntegral_const, smul_eq_mul] at hle
    have hvol : volume.real S.P.Eplus = len := Real.volume_real_Icc_of_le (Eplus_lo_le_hi hS)
    rw [hvol] at hle
    refine hle.trans_eq ?_
    dsimp only [Cpt]
    have hsq_len : √len ^ 2 = len := sq_sqrt hlen.le
    calc len * ((Mφ ^ 2 * √len / π) * M * ‖f‖) ^ 2
        = len * (Mφ ^ 4 * (√len ^ 2) / π ^ 2 * M ^ 2 * ‖f‖ ^ 2) := by ring
      _ = len * (Mφ ^ 4 * len / π ^ 2 * M ^ 2 * ‖f‖ ^ 2) := by rw [hsq_len]
      _ = ((Mφ ^ 2 * len / π) * M * ‖f‖) ^ 2 := by ring
  nlinarith [norm_nonneg (toLin f), (by positivity : (0 : ℝ) ≤ (Mφ ^ 2 * len / π) * M * ‖f‖)]

private lemma bddKernOp_coeFn (hS : GoodShear S c C)
    (K : ℝ → ℝ) (hKm : Measurable K) (M : ℝ) (hM : 0 ≤ M) (hKb : ∀ v, |K v| ≤ M)
    (sgn : ℝ) (hsgn : |sgn| ≤ 1) (f : ShearL2 S) :
    ((bddKernOp hS K hKm M hM hKb sgn hsgn f : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
      fun y => -S.P.φ y * (2 * π)⁻¹ *
        ∫ y', (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y') ∂(volume.restrict S.P.Eplus) := by
  unfold bddKernOp
  exact MemLp.coeFn_toLp (bddKernRaw_memLp hS K hKm M hM hKb sgn hsgn f)

/-- General operator-norm bound for any `A : ShearL2 S →L[ℝ] ShearL2 S` whose kernel difference
is bounded a.e. off the diagonal by `B_val`. -/
private lemma opNorm_le_of_ae_kernel (hS : GoodShear S c C) (A : ShearL2 S →L[ℝ] ShearL2 S)
    (K_diff : ℝ → ℝ) (B_val : ℝ) (hB_val : 0 ≤ B_val) (sgn : ℝ) (hsgn : |sgn| ≤ 1)
    (hKb : ∀ v : ℝ, v ≠ 0 → |K_diff v| ≤ B_val)
    (hA_eq : ∀ f : ShearL2 S, ((A f : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus]
      fun y => -S.P.φ y * (2 * π)⁻¹ *
        ∫ y', (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y') ∂(volume.restrict S.P.Eplus))
    (hInt : ∀ f : ShearL2 S, ∀ᵐ y ∂(volume.restrict S.P.Eplus),
      Integrable (fun y' => (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y'))
        (volume.restrict S.P.Eplus)) :
    ‖A‖ ≤ (φBound hS ^ 2 * (S.P.hi - S.P.lo) / π) * B_val := by
  set μ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := Eplus_finiteMeasure S
  set Mφ := φBound hS
  have hMφ : 0 ≤ Mφ := φBound_nonneg hS
  set len := S.P.hi - S.P.lo
  have hlen : 0 < len := sub_pos.2 hS.strip.lo_lt_hi
  refine ContinuousLinearMap.opNorm_le_bound A (by positivity) fun f => ?_
  have hf1 : Integrable (fun y' => |f y'|) μ := by
    simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
  set Cpt := (Mφ ^ 2 * √len / π) * B_val * ‖f‖
  have hCpt : 0 ≤ Cpt := by positivity
  have hpt : ∀ᵐ y ∂μ, |(A f : ShearL2 S) y| ≤ Cpt := by
    filter_upwards [hA_eq f, hInt f, ae_restrict_mem measurableSet_Icc] with y hy hiy hyE
    rw [hy, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.2 (mul_pos two_pos pi_pos))]
    have hφy := abs_φ_le_φBound hS hyE
    have hne_ae : ∀ᵐ y' ∂μ, y' ≠ y := by
      have h0 : μ {y} = 0 :=
        le_antisymm ((Measure.restrict_apply_le S.P.Eplus {y}).trans (by simp)) bot_le
      exact mem_ae_iff.2 (by simp [Set.compl_def, h0])
    have hI_le : |∫ y', (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ| ≤
        2 * B_val * Mφ * (√len * ‖f‖) := by
      calc |∫ y', (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ|
          ≤ ∫ y', |(K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y')| ∂μ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y', (2 * B_val * Mφ) * |f y'| ∂μ := by
            refine integral_mono_ae hiy.norm (hf1.const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc, hne_ae] with y' hy' hne
            rw [abs_mul, abs_mul]
            have hsub_ne : y - y' ≠ 0 := sub_ne_zero.2 hne.symm
            have hadd_ne : y + y' ≠ 0 := by linarith [hyE.1, hy'.1, hS.strip.lo_pos]
            have hK_le : |K_diff (y - y') + sgn * K_diff (y + y')| ≤ 2 * B_val := by
              calc |K_diff (y - y') + sgn * K_diff (y + y')|
                  ≤ |K_diff (y - y')| + |sgn * K_diff (y + y')| := abs_add_le _ _
                _ = |K_diff (y - y')| + |sgn| * |K_diff (y + y')| := by rw [abs_mul]
                _ ≤ B_val + 1 * B_val :=
                    add_le_add (hKb _ hsub_ne) (mul_le_mul hsgn (hKb _ hadd_ne) (abs_nonneg _) zero_le_one)
                _ = 2 * B_val := by ring
            have hφ' := abs_φ_le_φBound hS hy'
            calc |K_diff (y - y') + sgn * K_diff (y + y')| * (|S.P.φ y'| * |f y'|)
                ≤ (2 * B_val) * (Mφ * |f y'|) := by gcongr
              _ = 2 * B_val * Mφ * |f y'| := by ring
        _ = (2 * B_val * Mφ) * ∫ y', |f y'| ∂μ := integral_const_mul _ _
        _ ≤ (2 * B_val * Mφ) * (√len * ‖f‖) :=
            mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_len_mul_norm hS f) (by positivity)
    calc |S.P.φ y| * (2 * π)⁻¹ *
          |∫ y', (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ|
        ≤ Mφ * (2 * π)⁻¹ * (2 * B_val * Mφ * (√len * ‖f‖)) := by gcongr
      _ = Cpt := by dsimp only [Cpt]; field_simp [pi_pos.ne']
  have hsq : ‖A f‖ ^ 2 ≤ ((Mφ ^ 2 * len / π) * B_val * ‖f‖) ^ 2 := by
    have hnorm_sq : ∫ y, (A f : ShearL2 S) y ^ 2 ∂μ = ‖A f‖ ^ 2 := by
      have h1 := ip_self_eq_two_norm_sq hS (A f)
      rw [ip_eq_integral hS] at h1
      have h2 : (fun y => (A f : ShearL2 S) y * (A f : ShearL2 S) y) =
          fun y => (A f : ShearL2 S) y ^ 2 := by ext y; ring
      rw [h2] at h1; linarith
    rw [← hnorm_sq]
    have hle : ∫ y, (A f : ShearL2 S) y ^ 2 ∂μ ≤ ∫ _ : ℝ, Cpt ^ 2 ∂μ := by
      refine integral_mono_ae (Lp.memLp (A f)).integrable_sq (integrableOn_const (by simp [Profile.Eplus])) ?_
      filter_upwards [hpt] with y hy
      have := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rwa [sq_abs] at this
    rw [setIntegral_const, smul_eq_mul] at hle
    have hvol : volume.real S.P.Eplus = len := Real.volume_real_Icc_of_le (Eplus_lo_le_hi hS)
    rw [hvol] at hle
    refine hle.trans_eq ?_
    dsimp only [Cpt]
    have hsq_len : √len ^ 2 = len := sq_sqrt hlen.le
    calc len * ((Mφ ^ 2 * √len / π) * B_val * ‖f‖) ^ 2
        = len * (Mφ ^ 4 * (√len ^ 2) / π ^ 2 * B_val ^ 2 * ‖f‖ ^ 2) := by ring
      _ = len * (Mφ ^ 4 * len / π ^ 2 * B_val ^ 2 * ‖f‖ ^ 2) := by rw [hsq_len]
      _ = ((Mφ ^ 2 * len / π) * B_val * ‖f‖) ^ 2 := by ring
  nlinarith [norm_nonneg (A f), (by positivity : (0 : ℝ) ≤ (Mφ ^ 2 * len / π) * B_val * ‖f‖)]

/-- Totalized operator curves `κ ↦ opD0(κ, B)` and `κ ↦ opK0(κ, B)` (0 for `κ ≤ 0`) and their
first and second `κ`-derivatives `opD1_tot`, `opD2_tot`, `opK1_tot`, `opK2_tot`. -/
private noncomputable def opD0_tot (hS : GoodShear S c C) (B : ℝ) (hB : 0 ≤ B) (κ : ℝ) :
    ShearL2 S →L[ℝ] ShearL2 S :=
  if h : 0 < κ then opD0 hS h hB else 0

private noncomputable def opK0_tot (hS : GoodShear S c C) (B : ℝ) (hB : 0 ≤ B) (κ : ℝ) :
    ShearL2 S →L[ℝ] ShearL2 S :=
  if h : 0 < κ then opK0 hS h hB else 0

private noncomputable def opD1_tot (hS : GoodShear S c C) (B : ℝ) (κ : ℝ) :
    ShearL2 S →L[ℝ] ShearL2 S :=
  if h : 0 < κ then
    (1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
      (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le h) 1 (by norm_num)
  else 0

private noncomputable def opD2_tot (hS : GoodShear S c C) (B : ℝ) (κ : ℝ) :
    ShearL2 S →L[ℝ] ShearL2 S :=
  if h : 0 < κ then
    (1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw2 κ) (KernelAux.gkerRaw2_measurable κ)
      (6 / κ ^ 2) (by positivity) (KernelAux.gkerRaw2_abs_le h) 1 (by norm_num)
  else 0

private noncomputable def opK1_tot (hS : GoodShear S c C) (B : ℝ) (κ : ℝ) :
    ShearL2 S →L[ℝ] ShearL2 S :=
  if h : 0 < κ then
    (1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
      (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le h) (-1) (by norm_num)
  else 0

private noncomputable def opK2_tot (hS : GoodShear S c C) (B : ℝ) (κ : ℝ) :
    ShearL2 S →L[ℝ] ShearL2 S :=
  if h : 0 < κ then
    (1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw2 κ) (KernelAux.gkerRaw2_measurable κ)
      (6 / κ ^ 2) (by positivity) (KernelAux.gkerRaw2_abs_le h) (-1) (by norm_num)
  else 0

private lemma gker_eq_gkerRaw (κ v : ℝ) : gker κ v = (2 * π)⁻¹ * KernelAux.gkerRaw κ v := rfl

private lemma hasDerivAt_opD0_tot (hS : GoodShear S c C) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ) :
    HasDerivAt (opD0_tot hS B hB) (opD1_tot hS B κ) κ := by
  have h1B : 0 < 1 + B := by linarith
  set μ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := Eplus_finiteMeasure S
  set C_op := (1 + B)⁻¹ * (φBound hS ^ 2 * (S.P.hi - S.P.lo) / π) * (6 / (κ / 2) ^ 2)
  have hC_nn : 0 ≤ C_op := by
    have hMφ := φBound_nonneg hS
    have hlen := sub_pos.2 hS.strip.lo_lt_hi
    positivity
  -- Show `‖opD0_tot κ' - opD0_tot κ - (κ' - κ) • opD1_tot κ‖ ≤ C_op * (κ' - κ)²` for `|κ' - κ| < κ/2`
  have hquad : ∀ κ' : ℝ, κ / 2 ≤ κ' →
      ‖opD0_tot hS B hB κ' - opD0_tot hS B hB κ - (κ' - κ) • opD1_tot hS B κ‖ ≤
        C_op * (κ' - κ) ^ 2 := by
    intro κ' hκ'lo
    have hκ' : 0 < κ' := lt_of_lt_of_le (half_pos hκ) hκ'lo
    set K_diff : ℝ → ℝ := fun v =>
      KernelAux.gkerRaw κ' v - KernelAux.gkerRaw κ v - (κ' - κ) * KernelAux.gkerRaw1 κ v
    set A : ShearL2 S →L[ℝ] ShearL2 S :=
      (1 + B) • (opD0_tot hS B hB κ' - opD0_tot hS B hB κ - (κ' - κ) • opD1_tot hS B κ)
    have hA_eq : ∀ f : ShearL2 S, ((A f : ShearL2 S) : ℝ → ℝ) =ᵐ[μ]
        fun y => -S.P.φ y * (2 * π)⁻¹ *
          ∫ y', (K_diff (y - y') + 1 * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ := by
      intro f
      have hA_simp : A = opD_clm hS hκ' hB - opD_clm hS hκ hB -
          (κ' - κ) • bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
            (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) 1 (by norm_num) := by
        ext x
        simp only [A, opD0_tot, opD1_tot, dite_eq_left_of_eq_true (eq_true hκ'),
          dite_eq_left_of_eq_true (eq_true hκ), opD0, smul_apply, sub_apply, smul_sub,
          smul_smul, mul_inv_cancel₀ h1B.ne', one_smul]
        have hcoeff : (1 + B) * ((κ' - κ) * (1 + B)⁻¹) = κ' - κ := by field_simp [h1B.ne']
        rw [hcoeff]
      rw [hA_simp]
      have h1 := opD_clm_coeFn hS hκ' hB f
      have h2 := opD_clm_coeFn hS hκ hB f
      have h3 := bddKernOp_coeFn hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
        (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) 1 (by norm_num) f
      have hk1 := (kernel_calculus (gker_measurable κ') (gker_integrable hκ') (gker_even κ') 1
        (Eplus_lo_le_hi hS) (φ_mul_L2 hS (Lp.memLp f)) (φ_mul_L2 hS (Lp.memLp f))).1
      have hk2 := (kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) 1
        (Eplus_lo_le_hi hS) (φ_mul_L2 hS (Lp.memLp f)) (φ_mul_L2 hS (Lp.memLp f))).1
      have hsub1 := Lp.coeFn_sub (opD_clm hS hκ' hB f - opD_clm hS hκ hB f)
        ((κ' - κ) • bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
          (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) 1 (by norm_num) f)
      have hsub2 := Lp.coeFn_sub (opD_clm hS hκ' hB f) (opD_clm hS hκ hB f)
      have hsm3 := Lp.coeFn_smul (κ' - κ)
        (bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
          (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) 1 (by norm_num) f)
      have hf1 : Integrable (fun y' => |f y'|) μ := by
        simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
      filter_upwards [hsub1, hsub2, hsm3, h1, h2, h3, hk1, hk2] with y hs1 hs2 hs3 h1y h2y h3y hk1y hk2y
      change (opD_clm hS hκ' hB f - opD_clm hS hκ hB f -
        (κ' - κ) • bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
          (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) 1 (by norm_num) f) y = _
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hs3, Pi.smul_apply, smul_eq_mul, h1y, h2y, h3y]
      unfold Shear.opD Shear.Gev
      rw [hS.hg, Eplus_int_eq hS, Eplus_int_eq hS]
      have hi_κ' : Integrable (fun y' => (KernelAux.gkerRaw κ' (y - y') +
          KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y')) μ := by
        have h' : Integrable (fun y' => (gker κ' (y - y') + 1 * gker κ' (y + y')) * (S.P.φ y' * f y')) μ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)] at hk1y
          change Integrable _ (volume.restrict (Ioc S.P.lo S.P.hi)) at hk1y
          rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hk1y
        refine (h'.const_mul (2 * π)).congr (Eventually.of_forall fun y' => ?_)
        dsimp only; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; field_simp [pi_pos.ne']
      have hi_κ : Integrable (fun y' => (KernelAux.gkerRaw κ (y - y') +
          KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y')) μ := by
        have h' : Integrable (fun y' => (gker κ (y - y') + 1 * gker κ (y + y')) * (S.P.φ y' * f y')) μ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)] at hk2y
          change Integrable _ (volume.restrict (Ioc S.P.lo S.P.hi)) at hk2y
          rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hk2y
        refine (h'.const_mul (2 * π)).congr (Eventually.of_forall fun y' => ?_)
        dsimp only; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; field_simp [pi_pos.ne']
      have hi_1 : Integrable (fun y' => (KernelAux.gkerRaw1 κ (y - y') +
          1 * KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * f y')) μ := by
        have hm1 : Measurable (fun y' => KernelAux.gkerRaw1 κ (y - y') + 1 * KernelAux.gkerRaw1 κ (y + y')) :=
          ((KernelAux.gkerRaw1_measurable κ).comp (measurable_const.sub measurable_id)).add
            (measurable_const.mul ((KernelAux.gkerRaw1_measurable κ).comp (measurable_const.add measurable_id)))
        refine (hf1.const_mul (2 * (2 / κ) * φBound hS)).mono'
          (hm1.aestronglyMeasurable.mul (φ_mul_L2 hS (Lp.memLp f)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
        rw [Real.norm_eq_abs, abs_mul, abs_mul, one_mul]
        have hK1 : |KernelAux.gkerRaw1 κ (y - y') + KernelAux.gkerRaw1 κ (y + y')| ≤ 2 * (2 / κ) := by
          calc |KernelAux.gkerRaw1 κ (y - y') + KernelAux.gkerRaw1 κ (y + y')|
              ≤ |KernelAux.gkerRaw1 κ (y - y')| + |KernelAux.gkerRaw1 κ (y + y')| := abs_add_le _ _
            _ ≤ 2 / κ + 2 / κ := add_le_add (KernelAux.gkerRaw1_abs_le hκ _) (KernelAux.gkerRaw1_abs_le hκ _)
            _ = 2 * (2 / κ) := by ring
        have hφ' := abs_φ_le_φBound hS hy'
        calc |KernelAux.gkerRaw1 κ (y - y') + KernelAux.gkerRaw1 κ (y + y')| * (|S.P.φ y'| * |f y'|)
            ≤ (2 * (2 / κ)) * (φBound hS * |f y'|) := by gcongr
          _ = 2 * (2 / κ) * φBound hS * |f y'| := by ring
      have hfactor_κ' : (∫ y', (gker κ' (y - y') + gker κ' (y + y')) * (S.P.φ y' * f y') ∂μ) =
          (2 * π)⁻¹ * ∫ y', (KernelAux.gkerRaw κ' (y - y') + KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y') ∂μ := by
        rw [← integral_const_mul]; congr 1; ext y'; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; ring
      have hfactor_κ : (∫ y', (gker κ (y - y') + gker κ (y + y')) * (S.P.φ y' * f y') ∂μ) =
          (2 * π)⁻¹ * ∫ y', (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y') ∂μ := by
        rw [← integral_const_mul]; congr 1; ext y'; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; ring
      rw [hfactor_κ', hfactor_κ]
      have hi_sub : Integrable (fun y' => (KernelAux.gkerRaw κ' (y - y') + KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y') -
          (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y')) μ := hi_κ'.sub hi_κ
      have hcomb : (∫ y', (K_diff (y - y') + 1 * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ) =
          (∫ y', (KernelAux.gkerRaw κ' (y - y') + KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y') ∂μ) -
          (∫ y', (KernelAux.gkerRaw κ (y - y') + KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y') ∂μ) -
          (κ' - κ) * (∫ y', (KernelAux.gkerRaw1 κ (y - y') + 1 * KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * f y') ∂μ) := by
        rw [← integral_const_mul, ← integral_sub hi_κ' hi_κ, ← integral_sub hi_sub (hi_1.const_mul _)]
        congr 1; ext y'; dsimp only [K_diff]; ring
      rw [hcomb]; ring
    have hInt : ∀ f : ShearL2 S, ∀ᵐ y ∂μ,
        Integrable (fun y' => (K_diff (y - y') + 1 * K_diff (y + y')) * (S.P.φ y' * f y')) μ := by
      intro f
      have hk1 := (kernel_calculus (gker_measurable κ') (gker_integrable hκ') (gker_even κ') 1
        (Eplus_lo_le_hi hS) (φ_mul_L2 hS (Lp.memLp f)) (φ_mul_L2 hS (Lp.memLp f))).1
      have hk2 := (kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) 1
        (Eplus_lo_le_hi hS) (φ_mul_L2 hS (Lp.memLp f)) (φ_mul_L2 hS (Lp.memLp f))).1
      have hf1 : Integrable (fun y' => |f y'|) μ := by
        simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
      filter_upwards [hk1, hk2] with y hk1y hk2y
      have hi_κ' : Integrable (fun y' => (KernelAux.gkerRaw κ' (y - y') +
          KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y')) μ := by
        have h' : Integrable (fun y' => (gker κ' (y - y') + 1 * gker κ' (y + y')) * (S.P.φ y' * f y')) μ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)] at hk1y
          change Integrable _ (volume.restrict (Ioc S.P.lo S.P.hi)) at hk1y
          rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hk1y
        refine (h'.const_mul (2 * π)).congr (Eventually.of_forall fun y' => ?_)
        dsimp only; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; field_simp [pi_pos.ne']
      have hi_κ : Integrable (fun y' => (KernelAux.gkerRaw κ (y - y') +
          KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y')) μ := by
        have h' : Integrable (fun y' => (gker κ (y - y') + 1 * gker κ (y + y')) * (S.P.φ y' * f y')) μ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)] at hk2y
          change Integrable _ (volume.restrict (Ioc S.P.lo S.P.hi)) at hk2y
          rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hk2y
        refine (h'.const_mul (2 * π)).congr (Eventually.of_forall fun y' => ?_)
        dsimp only; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; field_simp [pi_pos.ne']
      have hi_1 : Integrable (fun y' => (KernelAux.gkerRaw1 κ (y - y') +
          1 * KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * f y')) μ := by
        have hm1 : Measurable (fun y' => KernelAux.gkerRaw1 κ (y - y') + 1 * KernelAux.gkerRaw1 κ (y + y')) :=
          ((KernelAux.gkerRaw1_measurable κ).comp (measurable_const.sub measurable_id)).add
            (measurable_const.mul ((KernelAux.gkerRaw1_measurable κ).comp (measurable_const.add measurable_id)))
        refine (hf1.const_mul (2 * (2 / κ) * φBound hS)).mono'
          (hm1.aestronglyMeasurable.mul (φ_mul_L2 hS (Lp.memLp f)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
        rw [Real.norm_eq_abs, abs_mul, abs_mul, one_mul]
        have hK1 : |KernelAux.gkerRaw1 κ (y - y') + KernelAux.gkerRaw1 κ (y + y')| ≤ 2 * (2 / κ) := by
          calc |KernelAux.gkerRaw1 κ (y - y') + KernelAux.gkerRaw1 κ (y + y')|
              ≤ |KernelAux.gkerRaw1 κ (y - y')| + |KernelAux.gkerRaw1 κ (y + y')| := abs_add_le _ _
            _ ≤ 2 / κ + 2 / κ := add_le_add (KernelAux.gkerRaw1_abs_le hκ _) (KernelAux.gkerRaw1_abs_le hκ _)
            _ = 2 * (2 / κ) := by ring
        have hφ' := abs_φ_le_φBound hS hy'
        calc |KernelAux.gkerRaw1 κ (y - y') + KernelAux.gkerRaw1 κ (y + y')| * (|S.P.φ y'| * |f y'|)
            ≤ (2 * (2 / κ)) * (φBound hS * |f y'|) := by gcongr
          _ = 2 * (2 / κ) * φBound hS * |f y'| := by ring
      refine ((hi_κ'.sub hi_κ).sub (hi_1.const_mul (κ' - κ))).congr (Eventually.of_forall fun y' => ?_)
      dsimp only [K_diff, Pi.sub_apply]; ring
    have hAnorm := opNorm_le_of_ae_kernel hS A K_diff ((6 / (κ / 2) ^ 2) * (κ' - κ) ^ 2)
      (by positivity) 1 (by norm_num)
      (fun v hv => KernelAux.gkerRaw_taylor1 (half_pos hκ) (by linarith) hκ'lo hv) hA_eq hInt
    dsimp only [A] at hAnorm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1B] at hAnorm
    have hdiv := (le_div_iff₀' h1B).2 hAnorm
    refine hdiv.trans_eq ?_
    dsimp only [C_op]; ring
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set δ := min (κ / 2) (ε / (C_op + 1))
  have hδ : 0 < δ := lt_min (half_pos hκ) (by positivity)
  filter_upwards [Metric.ball_mem_nhds κ hδ] with κ' hκ'
  have hdist : |κ' - κ| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hκ'
  have hlo : κ / 2 ≤ κ' := by
    have h1 := (abs_lt.1 (lt_of_lt_of_le hdist (min_le_left _ _))).1; linarith
  have hle := hquad κ' hlo
  have hsmall : C_op * |κ' - κ| ≤ ε := by
    have h1 : |κ' - κ| ≤ ε / (C_op + 1) := (lt_of_lt_of_le hdist (min_le_right _ _)).le
    have h2 := (le_div_iff₀ (by positivity : 0 < C_op + 1)).1 h1
    nlinarith [abs_nonneg (κ' - κ)]
  calc ‖opD0_tot hS B hB κ' - opD0_tot hS B hB κ - (κ' - κ) • opD1_tot hS B κ‖
      ≤ C_op * (κ' - κ) ^ 2 := hle
    _ = (C_op * |κ' - κ|) * |κ' - κ| := by rw [← sq_abs]; ring
    _ ≤ ε * ‖κ' - κ‖ := by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)

private lemma hasDerivAt_opK0_tot (hS : GoodShear S c C) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ) :
    HasDerivAt (opK0_tot hS B hB) (opK1_tot hS B κ) κ := by
  have h1B : 0 < 1 + B := by linarith
  set μ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := Eplus_finiteMeasure S
  set C_op := (1 + B)⁻¹ * (φBound hS ^ 2 * (S.P.hi - S.P.lo) / π) * (6 / (κ / 2) ^ 2)
  have hC_nn : 0 ≤ C_op := by
    have hMφ := φBound_nonneg hS
    have hlen := sub_pos.2 hS.strip.lo_lt_hi
    positivity
  have hquad : ∀ κ' : ℝ, κ / 2 ≤ κ' →
      ‖opK0_tot hS B hB κ' - opK0_tot hS B hB κ - (κ' - κ) • opK1_tot hS B κ‖ ≤
        C_op * (κ' - κ) ^ 2 := by
    intro κ' hκ'lo
    have hκ' : 0 < κ' := lt_of_lt_of_le (half_pos hκ) hκ'lo
    set K_diff : ℝ → ℝ := fun v =>
      KernelAux.gkerRaw κ' v - KernelAux.gkerRaw κ v - (κ' - κ) * KernelAux.gkerRaw1 κ v
    set A : ShearL2 S →L[ℝ] ShearL2 S :=
      (1 + B) • (opK0_tot hS B hB κ' - opK0_tot hS B hB κ - (κ' - κ) • opK1_tot hS B κ)
    have hA_eq : ∀ f : ShearL2 S, ((A f : ShearL2 S) : ℝ → ℝ) =ᵐ[μ]
        fun y => -S.P.φ y * (2 * π)⁻¹ *
          ∫ y', (K_diff (y - y') + (-1) * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ := by
      intro f
      have hA_simp : A = opK_clm hS hκ' hB - opK_clm hS hκ hB -
          (κ' - κ) • bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
            (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) (-1) (by norm_num) := by
        ext x
        simp only [A, opK0_tot, opK1_tot, dite_eq_left_of_eq_true (eq_true hκ'),
          dite_eq_left_of_eq_true (eq_true hκ), opK0, smul_apply, sub_apply, smul_sub,
          smul_smul, mul_inv_cancel₀ h1B.ne', one_smul]
        have hcoeff : (1 + B) * ((κ' - κ) * (1 + B)⁻¹) = κ' - κ := by field_simp [h1B.ne']
        rw [hcoeff]
      rw [hA_simp]
      have h1 := opK_clm_coeFn hS hκ' hB f
      have h2 := opK_clm_coeFn hS hκ hB f
      have h3 := bddKernOp_coeFn hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
        (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) (-1) (by norm_num) f
      have hk1 := (kernel_calculus (gker_measurable κ') (gker_integrable hκ') (gker_even κ') (-1)
        (Eplus_lo_le_hi hS) (φ_mul_L2 hS (Lp.memLp f)) (φ_mul_L2 hS (Lp.memLp f))).1
      have hk2 := (kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) (-1)
        (Eplus_lo_le_hi hS) (φ_mul_L2 hS (Lp.memLp f)) (φ_mul_L2 hS (Lp.memLp f))).1
      have hsub1 := Lp.coeFn_sub (opK_clm hS hκ' hB f - opK_clm hS hκ hB f)
        ((κ' - κ) • bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
          (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) (-1) (by norm_num) f)
      have hsub2 := Lp.coeFn_sub (opK_clm hS hκ' hB f) (opK_clm hS hκ hB f)
      have hsm3 := Lp.coeFn_smul (κ' - κ)
        (bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
          (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) (-1) (by norm_num) f)
      have hf1 : Integrable (fun y' => |f y'|) μ := by
        simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
      filter_upwards [hsub1, hsub2, hsm3, h1, h2, h3, hk1, hk2] with y hs1 hs2 hs3 h1y h2y h3y hk1y hk2y
      change (opK_clm hS hκ' hB f - opK_clm hS hκ hB f -
        (κ' - κ) • bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
          (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) (-1) (by norm_num) f) y = _
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hs3, Pi.smul_apply, smul_eq_mul, h1y, h2y, h3y]
      unfold Shear.opK Shear.God
      rw [hS.hg, Eplus_int_eq hS, Eplus_int_eq hS]
      have hi_κ' : Integrable (fun y' => (KernelAux.gkerRaw κ' (y - y') -
          KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y')) μ := by
        have h' : Integrable (fun y' => (gker κ' (y - y') + (-1) * gker κ' (y + y')) * (S.P.φ y' * f y')) μ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)] at hk1y
          change Integrable _ (volume.restrict (Ioc S.P.lo S.P.hi)) at hk1y
          rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hk1y
        refine (h'.const_mul (2 * π)).congr (Eventually.of_forall fun y' => ?_)
        dsimp only; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; field_simp [pi_pos.ne']; ring
      have hi_κ : Integrable (fun y' => (KernelAux.gkerRaw κ (y - y') -
          KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y')) μ := by
        have h' : Integrable (fun y' => (gker κ (y - y') + (-1) * gker κ (y + y')) * (S.P.φ y' * f y')) μ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)] at hk2y
          change Integrable _ (volume.restrict (Ioc S.P.lo S.P.hi)) at hk2y
          rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hk2y
        refine (h'.const_mul (2 * π)).congr (Eventually.of_forall fun y' => ?_)
        dsimp only; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; field_simp [pi_pos.ne']; ring
      have hi_1 : Integrable (fun y' => (KernelAux.gkerRaw1 κ (y - y') +
          (-1) * KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * f y')) μ := by
        have hm1 : Measurable (fun y' => KernelAux.gkerRaw1 κ (y - y') + (-1) * KernelAux.gkerRaw1 κ (y + y')) :=
          ((KernelAux.gkerRaw1_measurable κ).comp (measurable_const.sub measurable_id)).add
            (measurable_const.mul ((KernelAux.gkerRaw1_measurable κ).comp (measurable_const.add measurable_id)))
        refine (hf1.const_mul (2 * (2 / κ) * φBound hS)).mono'
          (hm1.aestronglyMeasurable.mul (φ_mul_L2 hS (Lp.memLp f)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hK1 : |KernelAux.gkerRaw1 κ (y - y') + (-1) * KernelAux.gkerRaw1 κ (y + y')| ≤ 2 * (2 / κ) := by
          calc |KernelAux.gkerRaw1 κ (y - y') + (-1) * KernelAux.gkerRaw1 κ (y + y')|
              ≤ |KernelAux.gkerRaw1 κ (y - y')| + |(-1) * KernelAux.gkerRaw1 κ (y + y')| := abs_add_le _ _
            _ = |KernelAux.gkerRaw1 κ (y - y')| + |KernelAux.gkerRaw1 κ (y + y')| := by rw [abs_mul]; norm_num
            _ ≤ 2 / κ + 2 / κ := add_le_add (KernelAux.gkerRaw1_abs_le hκ _) (KernelAux.gkerRaw1_abs_le hκ _)
            _ = 2 * (2 / κ) := by ring
        have hφ' := abs_φ_le_φBound hS hy'
        calc |KernelAux.gkerRaw1 κ (y - y') + (-1) * KernelAux.gkerRaw1 κ (y + y')| * (|S.P.φ y'| * |f y'|)
            ≤ (2 * (2 / κ)) * (φBound hS * |f y'|) := by gcongr
          _ = 2 * (2 / κ) * φBound hS * |f y'| := by ring
      have hfactor_κ' : (∫ y', (gker κ' (y - y') - gker κ' (y + y')) * (S.P.φ y' * f y') ∂μ) =
          (2 * π)⁻¹ * ∫ y', (KernelAux.gkerRaw κ' (y - y') - KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y') ∂μ := by
        rw [← integral_const_mul]; congr 1; ext y'; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; ring
      have hfactor_κ : (∫ y', (gker κ (y - y') - gker κ (y + y')) * (S.P.φ y' * f y') ∂μ) =
          (2 * π)⁻¹ * ∫ y', (KernelAux.gkerRaw κ (y - y') - KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y') ∂μ := by
        rw [← integral_const_mul]; congr 1; ext y'; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; ring
      rw [hfactor_κ', hfactor_κ]
      have hi_sub : Integrable (fun y' => (KernelAux.gkerRaw κ' (y - y') - KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y') -
          (KernelAux.gkerRaw κ (y - y') - KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y')) μ := hi_κ'.sub hi_κ
      have hcomb : (∫ y', (K_diff (y - y') + (-1) * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ) =
          (∫ y', (KernelAux.gkerRaw κ' (y - y') - KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y') ∂μ) -
          (∫ y', (KernelAux.gkerRaw κ (y - y') - KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y') ∂μ) -
          (κ' - κ) * (∫ y', (KernelAux.gkerRaw1 κ (y - y') + (-1) * KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * f y') ∂μ) := by
        rw [← integral_const_mul, ← integral_sub hi_κ' hi_κ, ← integral_sub hi_sub (hi_1.const_mul _)]
        congr 1; ext y'; dsimp only [K_diff]; ring
      rw [hcomb]; ring
    have hInt : ∀ f : ShearL2 S, ∀ᵐ y ∂μ,
        Integrable (fun y' => (K_diff (y - y') + (-1) * K_diff (y + y')) * (S.P.φ y' * f y')) μ := by
      intro f
      have hk1 := (kernel_calculus (gker_measurable κ') (gker_integrable hκ') (gker_even κ') (-1)
        (Eplus_lo_le_hi hS) (φ_mul_L2 hS (Lp.memLp f)) (φ_mul_L2 hS (Lp.memLp f))).1
      have hk2 := (kernel_calculus (gker_measurable κ) (gker_integrable hκ) (gker_even κ) (-1)
        (Eplus_lo_le_hi hS) (φ_mul_L2 hS (Lp.memLp f)) (φ_mul_L2 hS (Lp.memLp f))).1
      have hf1 : Integrable (fun y' => |f y'|) μ := by
        simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
      filter_upwards [hk1, hk2] with y hk1y hk2y
      have hi_κ' : Integrable (fun y' => (KernelAux.gkerRaw κ' (y - y') -
          KernelAux.gkerRaw κ' (y + y')) * (S.P.φ y' * f y')) μ := by
        have h' : Integrable (fun y' => (gker κ' (y - y') + (-1) * gker κ' (y + y')) * (S.P.φ y' * f y')) μ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)] at hk1y
          change Integrable _ (volume.restrict (Ioc S.P.lo S.P.hi)) at hk1y
          rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hk1y
        refine (h'.const_mul (2 * π)).congr (Eventually.of_forall fun y' => ?_)
        dsimp only; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; field_simp [pi_pos.ne']; ring
      have hi_κ : Integrable (fun y' => (KernelAux.gkerRaw κ (y - y') -
          KernelAux.gkerRaw κ (y + y')) * (S.P.φ y' * f y')) μ := by
        have h' : Integrable (fun y' => (gker κ (y - y') + (-1) * gker κ (y + y')) * (S.P.φ y' * f y')) μ := by
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)] at hk2y
          change Integrable _ (volume.restrict (Ioc S.P.lo S.P.hi)) at hk2y
          rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hk2y
        refine (h'.const_mul (2 * π)).congr (Eventually.of_forall fun y' => ?_)
        dsimp only; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; field_simp [pi_pos.ne']; ring
      have hi_1 : Integrable (fun y' => (KernelAux.gkerRaw1 κ (y - y') +
          (-1) * KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * f y')) μ := by
        have hm1 : Measurable (fun y' => KernelAux.gkerRaw1 κ (y - y') + (-1) * KernelAux.gkerRaw1 κ (y + y')) :=
          ((KernelAux.gkerRaw1_measurable κ).comp (measurable_const.sub measurable_id)).add
            (measurable_const.mul ((KernelAux.gkerRaw1_measurable κ).comp (measurable_const.add measurable_id)))
        refine (hf1.const_mul (2 * (2 / κ) * φBound hS)).mono'
          (hm1.aestronglyMeasurable.mul (φ_mul_L2 hS (Lp.memLp f)).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hK1 : |KernelAux.gkerRaw1 κ (y - y') + (-1) * KernelAux.gkerRaw1 κ (y + y')| ≤ 2 * (2 / κ) := by
          calc |KernelAux.gkerRaw1 κ (y - y') + (-1) * KernelAux.gkerRaw1 κ (y + y')|
              ≤ |KernelAux.gkerRaw1 κ (y - y')| + |(-1) * KernelAux.gkerRaw1 κ (y + y')| := abs_add_le _ _
            _ = |KernelAux.gkerRaw1 κ (y - y')| + |KernelAux.gkerRaw1 κ (y + y')| := by rw [abs_mul]; norm_num
            _ ≤ 2 / κ + 2 / κ := add_le_add (KernelAux.gkerRaw1_abs_le hκ _) (KernelAux.gkerRaw1_abs_le hκ _)
            _ = 2 * (2 / κ) := by ring
        have hφ' := abs_φ_le_φBound hS hy'
        calc |KernelAux.gkerRaw1 κ (y - y') + (-1) * KernelAux.gkerRaw1 κ (y + y')| * (|S.P.φ y'| * |f y'|)
            ≤ (2 * (2 / κ)) * (φBound hS * |f y'|) := by gcongr
          _ = 2 * (2 / κ) * φBound hS * |f y'| := by ring
      refine ((hi_κ'.sub hi_κ).sub (hi_1.const_mul (κ' - κ))).congr (Eventually.of_forall fun y' => ?_)
      dsimp only [K_diff, Pi.sub_apply]; ring
    have hAnorm := opNorm_le_of_ae_kernel hS A K_diff ((6 / (κ / 2) ^ 2) * (κ' - κ) ^ 2)
      (by positivity) (-1) (by norm_num)
      (fun v hv => KernelAux.gkerRaw_taylor1 (half_pos hκ) (by linarith) hκ'lo hv) hA_eq hInt
    dsimp only [A] at hAnorm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1B] at hAnorm
    have hdiv := (le_div_iff₀' h1B).2 hAnorm
    refine hdiv.trans_eq ?_
    dsimp only [C_op]; ring
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set δ := min (κ / 2) (ε / (C_op + 1))
  have hδ : 0 < δ := lt_min (half_pos hκ) (by positivity)
  filter_upwards [Metric.ball_mem_nhds κ hδ] with κ' hκ'
  have hdist : |κ' - κ| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hκ'
  have hlo : κ / 2 ≤ κ' := by
    have h1 := (abs_lt.1 (lt_of_lt_of_le hdist (min_le_left _ _))).1; linarith
  have hle := hquad κ' hlo
  have hsmall : C_op * |κ' - κ| ≤ ε := by
    have h1 : |κ' - κ| ≤ ε / (C_op + 1) := (lt_of_lt_of_le hdist (min_le_right _ _)).le
    have h2 := (le_div_iff₀ (by positivity : 0 < C_op + 1)).1 h1
    nlinarith [abs_nonneg (κ' - κ)]
  calc ‖opK0_tot hS B hB κ' - opK0_tot hS B hB κ - (κ' - κ) • opK1_tot hS B κ‖
      ≤ C_op * (κ' - κ) ^ 2 := hle
    _ = (C_op * |κ' - κ|) * |κ' - κ| := by rw [← sq_abs]; ring
    _ ≤ ε * ‖κ' - κ‖ := by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)

/-- General `HasDerivAt` for `bddKernOp` family `gkerRaw1 ↦ gkerRaw2` and continuity of `gkerRaw2`. -/
private lemma hasDerivAt_bddKern1 (hS : GoodShear S c C) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ)
    (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
    HasDerivAt
      (fun x => if h : 0 < x then (1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw1 x)
        (KernelAux.gkerRaw1_measurable x) (2 / x) (by positivity) (KernelAux.gkerRaw1_abs_le h) sgn hsgn else 0)
      ((1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw2 κ)
        (KernelAux.gkerRaw2_measurable κ) (6 / κ ^ 2) (by positivity) (KernelAux.gkerRaw2_abs_le hκ) sgn hsgn)
      κ := by
  have h1B : 0 < 1 + B := by linarith
  set μ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := Eplus_finiteMeasure S
  set C_op := (1 + B)⁻¹ * (φBound hS ^ 2 * (S.P.hi - S.P.lo) / π) * (32 / (κ / 2) ^ 3)
  have hC_nn : 0 ≤ C_op := by
    have hMφ := φBound_nonneg hS
    have hlen := sub_pos.2 hS.strip.lo_lt_hi
    positivity
  set F1 : ℝ → (ShearL2 S →L[ℝ] ShearL2 S) := fun x =>
    if h : 0 < x then (1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw1 x)
      (KernelAux.gkerRaw1_measurable x) (2 / x) (by positivity) (KernelAux.gkerRaw1_abs_le h) sgn hsgn else 0
  set T2 : ShearL2 S →L[ℝ] ShearL2 S :=
    (1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw2 κ)
      (KernelAux.gkerRaw2_measurable κ) (6 / κ ^ 2) (by positivity) (KernelAux.gkerRaw2_abs_le hκ) sgn hsgn
  have hquad : ∀ κ' : ℝ, κ / 2 ≤ κ' → ‖F1 κ' - F1 κ - (κ' - κ) • T2‖ ≤ C_op * (κ' - κ) ^ 2 := by
    intro κ' hκ'lo
    have hκ' : 0 < κ' := lt_of_lt_of_le (half_pos hκ) hκ'lo
    set K_diff : ℝ → ℝ := fun v =>
      KernelAux.gkerRaw1 κ' v - KernelAux.gkerRaw1 κ v - (κ' - κ) * KernelAux.gkerRaw2 κ v
    set A : ShearL2 S →L[ℝ] ShearL2 S := (1 + B) • (F1 κ' - F1 κ - (κ' - κ) • T2)
    have hA_simp : A =
        bddKernOp hS (KernelAux.gkerRaw1 κ') (KernelAux.gkerRaw1_measurable κ') (2 / κ') (by positivity)
          (KernelAux.gkerRaw1_abs_le hκ') sgn hsgn -
        bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ) (2 / κ) (by positivity)
          (KernelAux.gkerRaw1_abs_le hκ) sgn hsgn -
        (κ' - κ) • bddKernOp hS (KernelAux.gkerRaw2 κ) (KernelAux.gkerRaw2_measurable κ) (6 / κ ^ 2)
          (by positivity) (KernelAux.gkerRaw2_abs_le hκ) sgn hsgn := by
      ext x
      simp only [A, F1, T2, dite_eq_left_of_eq_true (eq_true hκ'),
        dite_eq_left_of_eq_true (eq_true hκ), smul_apply, sub_apply, smul_sub,
        smul_smul, mul_inv_cancel₀ h1B.ne', one_smul]
      have hcoeff : (1 + B) * ((κ' - κ) * (1 + B)⁻¹) = κ' - κ := by field_simp [h1B.ne']
      rw [hcoeff]
    have hInt_bdd : ∀ (K : ℝ → ℝ) (hKm : Measurable K) (M : ℝ) (hM : 0 ≤ M) (hKb : ∀ v, |K v| ≤ M)
        (f : ShearL2 S) (y : ℝ),
        Integrable (fun y' => (K (y - y') + sgn * K (y + y')) * (S.P.φ y' * f y')) μ := by
      intro K hKm M hM hKb f y
      have hf1 : Integrable (fun y' => |f y'|) μ := by
        simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
      have hm : Measurable (fun y' => K (y - y') + sgn * K (y + y')) :=
        (hKm.comp (measurable_const.sub measurable_id)).add
          (measurable_const.mul (hKm.comp (measurable_const.add measurable_id)))
      refine (hf1.const_mul (2 * M * φBound hS)).mono'
        (hm.aestronglyMeasurable.mul (φ_mul_L2 hS (Lp.memLp f)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hK_le : |K (y - y') + sgn * K (y + y')| ≤ 2 * M := by
        calc |K (y - y') + sgn * K (y + y')| ≤ |K (y - y')| + |sgn * K (y + y')| := abs_add_le _ _
          _ = |K (y - y')| + |sgn| * |K (y + y')| := by rw [abs_mul]
          _ ≤ M + 1 * M := add_le_add (hKb _) (mul_le_mul hsgn (hKb _) (abs_nonneg _) zero_le_one)
          _ = 2 * M := by ring
      have hφ' := abs_φ_le_φBound hS hy'
      calc |K (y - y') + sgn * K (y + y')| * (|S.P.φ y'| * |f y'|)
          ≤ (2 * M) * (φBound hS * |f y'|) := by gcongr
        _ = 2 * M * φBound hS * |f y'| := by ring
    have hA_eq : ∀ f : ShearL2 S, ((A f : ShearL2 S) : ℝ → ℝ) =ᵐ[μ]
        fun y => -S.P.φ y * (2 * π)⁻¹ *
          ∫ y', (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ := by
      intro f
      rw [hA_simp]
      set B1' := bddKernOp hS (KernelAux.gkerRaw1 κ') (KernelAux.gkerRaw1_measurable κ') (2 / κ')
        (by positivity) (KernelAux.gkerRaw1_abs_le hκ') sgn hsgn
      set B1 := bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ) (2 / κ)
        (by positivity) (KernelAux.gkerRaw1_abs_le hκ) sgn hsgn
      set B2 := bddKernOp hS (KernelAux.gkerRaw2 κ) (KernelAux.gkerRaw2_measurable κ) (6 / κ ^ 2)
        (by positivity) (KernelAux.gkerRaw2_abs_le hκ) sgn hsgn
      filter_upwards [Lp.coeFn_sub (B1' f - B1 f) ((κ' - κ) • B2 f), Lp.coeFn_sub (B1' f) (B1 f),
        Lp.coeFn_smul (κ' - κ) (B2 f), bddKernOp_coeFn hS _ _ _ _ _ _ _ f,
        bddKernOp_coeFn hS _ _ _ _ _ _ _ f, bddKernOp_coeFn hS _ _ _ _ _ _ _ f] with y hs1 hs2 hs3 h1y h2y h3y
      change (B1' f - B1 f - (κ' - κ) • B2 f) y = _
      rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hs3, Pi.smul_apply, smul_eq_mul, h1y, h2y, h3y]
      have hi1' := hInt_bdd _ (KernelAux.gkerRaw1_measurable κ') (2 / κ') (by positivity)
        (KernelAux.gkerRaw1_abs_le hκ') f y
      have hi1 := hInt_bdd _ (KernelAux.gkerRaw1_measurable κ) (2 / κ) (by positivity)
        (KernelAux.gkerRaw1_abs_le hκ) f y
      have hi2 := hInt_bdd _ (KernelAux.gkerRaw2_measurable κ) (6 / κ ^ 2) (by positivity)
        (KernelAux.gkerRaw2_abs_le hκ) f y
      have hi_sub : Integrable (fun y' => (KernelAux.gkerRaw1 κ' (y - y') + sgn * KernelAux.gkerRaw1 κ' (y + y')) * (S.P.φ y' * f y') -
          (KernelAux.gkerRaw1 κ (y - y') + sgn * KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * f y')) μ := hi1'.sub hi1
      have hcomb : (∫ y', (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ) =
          (∫ y', (KernelAux.gkerRaw1 κ' (y - y') + sgn * KernelAux.gkerRaw1 κ' (y + y')) * (S.P.φ y' * f y') ∂μ) -
          (∫ y', (KernelAux.gkerRaw1 κ (y - y') + sgn * KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * f y') ∂μ) -
          (κ' - κ) * (∫ y', (KernelAux.gkerRaw2 κ (y - y') + sgn * KernelAux.gkerRaw2 κ (y + y')) * (S.P.φ y' * f y') ∂μ) := by
        rw [← integral_const_mul, ← integral_sub hi1' hi1, ← integral_sub hi_sub (hi2.const_mul _)]
        congr 1; ext y'; dsimp only [K_diff]; ring
      rw [hcomb]; ring
    have hInt : ∀ f : ShearL2 S, ∀ᵐ y ∂μ,
        Integrable (fun y' => (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y')) μ := by
      intro f
      refine Eventually.of_forall fun y => ?_
      have hi1' := hInt_bdd _ (KernelAux.gkerRaw1_measurable κ') (2 / κ') (by positivity)
        (KernelAux.gkerRaw1_abs_le hκ') f y
      have hi1 := hInt_bdd _ (KernelAux.gkerRaw1_measurable κ) (2 / κ) (by positivity)
        (KernelAux.gkerRaw1_abs_le hκ) f y
      have hi2 := hInt_bdd _ (KernelAux.gkerRaw2_measurable κ) (6 / κ ^ 2) (by positivity)
        (KernelAux.gkerRaw2_abs_le hκ) f y
      refine ((hi1'.sub hi1).sub (hi2.const_mul (κ' - κ))).congr (Eventually.of_forall fun y' => ?_)
      dsimp only [K_diff, Pi.sub_apply]; ring
    have hAnorm := opNorm_le_of_ae_kernel hS A K_diff ((32 / (κ / 2) ^ 3) * (κ' - κ) ^ 2)
      (by positivity) sgn hsgn
      (fun v _ => KernelAux.gkerRaw1_taylor1 (half_pos hκ) (by linarith) hκ'lo v) hA_eq hInt
    dsimp only [A] at hAnorm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1B] at hAnorm
    have hdiv := (le_div_iff₀' h1B).2 hAnorm
    refine hdiv.trans_eq ?_
    dsimp only [C_op]; ring
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set δ := min (κ / 2) (ε / (C_op + 1))
  have hδ : 0 < δ := lt_min (half_pos hκ) (by positivity)
  filter_upwards [Metric.ball_mem_nhds κ hδ] with κ' hκ'
  have hdist : |κ' - κ| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hκ'
  have hlo : κ / 2 ≤ κ' := by
    have h1 := (abs_lt.1 (lt_of_lt_of_le hdist (min_le_left _ _))).1; linarith
  have hle := hquad κ' hlo
  have hsmall : C_op * |κ' - κ| ≤ ε := by
    have h1 : |κ' - κ| ≤ ε / (C_op + 1) := (lt_of_lt_of_le hdist (min_le_right _ _)).le
    have h2 := (le_div_iff₀ (by positivity : 0 < C_op + 1)).1 h1
    nlinarith [abs_nonneg (κ' - κ)]
  calc ‖F1 κ' - F1 κ - (κ' - κ) • T2‖
      ≤ C_op * (κ' - κ) ^ 2 := hle
    _ = (C_op * |κ' - κ|) * |κ' - κ| := by rw [← sq_abs]; ring
    _ ≤ ε * ‖κ' - κ‖ := by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)

private lemma continuousAt_bddKern2 (hS : GoodShear S c C) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ)
    (sgn : ℝ) (hsgn : |sgn| ≤ 1) :
    ContinuousAt
      (fun x => if h : 0 < x then (1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw2 x)
        (KernelAux.gkerRaw2_measurable x) (6 / x ^ 2) (by positivity) (KernelAux.gkerRaw2_abs_le h) sgn hsgn else 0)
      κ := by
  have h1B : 0 < 1 + B := by linarith
  set μ := volume.restrict S.P.Eplus
  have : IsFiniteMeasure μ := Eplus_finiteMeasure S
  set C_op := (1 + B)⁻¹ * (φBound hS ^ 2 * (S.P.hi - S.P.lo) / π) * (32 / (κ / 2) ^ 3)
  have hC_nn : 0 ≤ C_op := by
    have hMφ := φBound_nonneg hS
    have hlen := sub_pos.2 hS.strip.lo_lt_hi
    positivity
  set F2 : ℝ → (ShearL2 S →L[ℝ] ShearL2 S) := fun x =>
    if h : 0 < x then (1 + B)⁻¹ • bddKernOp hS (KernelAux.gkerRaw2 x)
      (KernelAux.gkerRaw2_measurable x) (6 / x ^ 2) (by positivity) (KernelAux.gkerRaw2_abs_le h) sgn hsgn else 0
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ := min (κ / 2) (ε / (C_op + 1))
  have hδ : 0 < δ := lt_min (half_pos hκ) (by positivity)
  refine ⟨δ, hδ, fun κ' hκ' => ?_⟩
  have hdist : |κ' - κ| < δ := by simpa [Real.dist_eq] using hκ'
  have hlo : κ / 2 ≤ κ' := by
    have h1 := (abs_lt.1 (lt_of_lt_of_le hdist (min_le_left _ _))).1; linarith
  have hκ'_pos : 0 < κ' := lt_of_lt_of_le (half_pos hκ) hlo
  set K_diff : ℝ → ℝ := fun v => KernelAux.gkerRaw2 κ' v - KernelAux.gkerRaw2 κ v
  set A : ShearL2 S →L[ℝ] ShearL2 S := (1 + B) • (F2 κ' - F2 κ)
  have hA_simp : A =
      bddKernOp hS (KernelAux.gkerRaw2 κ') (KernelAux.gkerRaw2_measurable κ') (6 / κ' ^ 2) (by positivity)
        (KernelAux.gkerRaw2_abs_le hκ'_pos) sgn hsgn -
      bddKernOp hS (KernelAux.gkerRaw2 κ) (KernelAux.gkerRaw2_measurable κ) (6 / κ ^ 2) (by positivity)
        (KernelAux.gkerRaw2_abs_le hκ) sgn hsgn := by
    ext x
    simp only [A, F2, dite_eq_left_of_eq_true (eq_true hκ'_pos),
      dite_eq_left_of_eq_true (eq_true hκ), sub_apply, smul_sub, smul_smul,
      mul_inv_cancel₀ h1B.ne', one_smul]
    rfl
  have hInt_bdd : ∀ (x : ℝ) (hx : 0 < x) (f : ShearL2 S) (y : ℝ),
      Integrable (fun y' => (KernelAux.gkerRaw2 x (y - y') + sgn * KernelAux.gkerRaw2 x (y + y')) * (S.P.φ y' * f y')) μ := by
    intro x hx f y
    have hf1 : Integrable (fun y' => |f y'|) μ := by
      simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm
    have hm : Measurable (fun y' => KernelAux.gkerRaw2 x (y - y') + sgn * KernelAux.gkerRaw2 x (y + y')) :=
      ((KernelAux.gkerRaw2_measurable x).comp (measurable_const.sub measurable_id)).add
        (measurable_const.mul ((KernelAux.gkerRaw2_measurable x).comp (measurable_const.add measurable_id)))
    refine (hf1.const_mul (2 * (6 / x ^ 2) * φBound hS)).mono'
      (hm.aestronglyMeasurable.mul (φ_mul_L2 hS (Lp.memLp f)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y' hy'
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hK_le : |KernelAux.gkerRaw2 x (y - y') + sgn * KernelAux.gkerRaw2 x (y + y')| ≤ 2 * (6 / x ^ 2) := by
      calc |KernelAux.gkerRaw2 x (y - y') + sgn * KernelAux.gkerRaw2 x (y + y')|
          ≤ |KernelAux.gkerRaw2 x (y - y')| + |sgn * KernelAux.gkerRaw2 x (y + y')| := abs_add_le _ _
        _ = |KernelAux.gkerRaw2 x (y - y')| + |sgn| * |KernelAux.gkerRaw2 x (y + y')| := by rw [abs_mul]
        _ ≤ 6 / x ^ 2 + 1 * (6 / x ^ 2) :=
            add_le_add (KernelAux.gkerRaw2_abs_le hx _)
              (mul_le_mul hsgn (KernelAux.gkerRaw2_abs_le hx _) (abs_nonneg _) zero_le_one)
        _ = 2 * (6 / x ^ 2) := by ring
    have hφ' := abs_φ_le_φBound hS hy'
    calc |KernelAux.gkerRaw2 x (y - y') + sgn * KernelAux.gkerRaw2 x (y + y')| * (|S.P.φ y'| * |f y'|)
        ≤ (2 * (6 / x ^ 2)) * (φBound hS * |f y'|) := by gcongr
      _ = 2 * (6 / x ^ 2) * φBound hS * |f y'| := by ring
  have hA_eq : ∀ f : ShearL2 S, ((A f : ShearL2 S) : ℝ → ℝ) =ᵐ[μ]
      fun y => -S.P.φ y * (2 * π)⁻¹ *
        ∫ y', (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ := by
    intro f
    rw [hA_simp]
    set B2' := bddKernOp hS (KernelAux.gkerRaw2 κ') (KernelAux.gkerRaw2_measurable κ') (6 / κ' ^ 2)
      (by positivity) (KernelAux.gkerRaw2_abs_le hκ'_pos) sgn hsgn
    set B2 := bddKernOp hS (KernelAux.gkerRaw2 κ) (KernelAux.gkerRaw2_measurable κ) (6 / κ ^ 2)
      (by positivity) (KernelAux.gkerRaw2_abs_le hκ) sgn hsgn
    filter_upwards [Lp.coeFn_sub (B2' f) (B2 f), bddKernOp_coeFn hS _ _ _ _ _ _ _ f,
      bddKernOp_coeFn hS _ _ _ _ _ _ _ f] with y hs h1y h2y
    change (B2' f - B2 f) y = _
    rw [hs, Pi.sub_apply, h1y, h2y]
    have hi1 := hInt_bdd κ' hκ'_pos f y
    have hi2 := hInt_bdd κ hκ f y
    have hcomb : (∫ y', (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y') ∂μ) =
        (∫ y', (KernelAux.gkerRaw2 κ' (y - y') + sgn * KernelAux.gkerRaw2 κ' (y + y')) * (S.P.φ y' * f y') ∂μ) -
        (∫ y', (KernelAux.gkerRaw2 κ (y - y') + sgn * KernelAux.gkerRaw2 κ (y + y')) * (S.P.φ y' * f y') ∂μ) := by
      rw [← integral_sub hi1 hi2]; congr 1; ext y'; dsimp only [K_diff]; ring
    rw [hcomb]; ring
  have hInt : ∀ f : ShearL2 S, ∀ᵐ y ∂μ,
      Integrable (fun y' => (K_diff (y - y') + sgn * K_diff (y + y')) * (S.P.φ y' * f y')) μ := fun f =>
    Eventually.of_forall fun y =>
      ((hInt_bdd κ' hκ'_pos f y).sub (hInt_bdd κ hκ f y)).congr
        (Eventually.of_forall fun y' => by dsimp only [K_diff, Pi.sub_apply]; ring)
  have hAnorm := opNorm_le_of_ae_kernel hS A K_diff ((32 / (κ / 2) ^ 3) * |κ' - κ|)
    (by positivity) sgn hsgn
    (fun v _ => KernelAux.gkerRaw2_lip (half_pos hκ) (by linarith) hlo v) hA_eq hInt
  dsimp only [A] at hAnorm
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1B] at hAnorm
  have hle : ‖F2 κ' - F2 κ‖ ≤ C_op * |κ' - κ| := by
    have hdiv := (le_div_iff₀' h1B).2 hAnorm
    refine hdiv.trans_eq ?_; dsimp only [C_op]; ring
  rw [dist_eq_norm]
  have h1 : |κ' - κ| < ε / (C_op + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
  have h2 : (C_op + 1) * |κ' - κ| < ε := (lt_div_iff₀' (by positivity : 0 < C_op + 1)).1 h1
  nlinarith [abs_nonneg (κ' - κ)]

private lemma contDiffAt_opD0_tot (hS : GoodShear S c C) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ) :
    ContDiffAt ℝ 2 (opD0_tot hS B hB) κ := by
  have hD2_cont : ContDiffOn ℝ 0 (opD2_tot hS B) (Ioi 0) :=
    contDiffOn_zero.2 fun x hx => (continuousAt_bddKern2 hS hB hx 1 (by norm_num)).continuousWithinAt
  have hD1_cd : ContDiffOn ℝ 1 (opD1_tot hS B) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => ?_, fun h => by norm_num at h, ?_⟩
    · exact (hasDerivAt_bddKern1 hS hB hx 1 (by norm_num)).differentiableAt.differentiableWithinAt
    · refine hD2_cont.congr fun x hx => ?_
      have hx' : 0 < x := hx
      have hd := hasDerivAt_bddKern1 hS hB hx' 1 (by norm_num)
      change deriv (fun y => if h : 0 < y then (1 + B)⁻¹ •
        bddKernOp hS (KernelAux.gkerRaw1 y) (KernelAux.gkerRaw1_measurable y) (2 / y)
          (by positivity) (KernelAux.gkerRaw1_abs_le h) 1 (by norm_num) else 0) x =
        (if h : 0 < x then (1 + B)⁻¹ •
          bddKernOp hS (KernelAux.gkerRaw2 x) (KernelAux.gkerRaw2_measurable x) (6 / x ^ 2)
            (by positivity) (KernelAux.gkerRaw2_abs_le h) 1 (by norm_num) else 0)
      rw [dite_eq_left_of_eq_true (eq_true hx')]
      exact hd.deriv
  have hD0_cd : ContDiffOn ℝ 2 (opD0_tot hS B hB) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hasDerivAt_opD0_tot hS hB hx).differentiableAt.differentiableWithinAt,
      fun h => by norm_num at h, ?_⟩
    exact hD1_cd.congr fun x hx => (hasDerivAt_opD0_tot hS hB hx).deriv
  exact hD0_cd.contDiffAt (Ioi_mem_nhds hκ)

private lemma contDiffAt_opK0_tot (hS : GoodShear S c C) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ) :
    ContDiffAt ℝ 2 (opK0_tot hS B hB) κ := by
  have hK2_cont : ContDiffOn ℝ 0 (opK2_tot hS B) (Ioi 0) :=
    contDiffOn_zero.2 fun x hx => (continuousAt_bddKern2 hS hB hx (-1) (by norm_num)).continuousWithinAt
  have hK1_cd : ContDiffOn ℝ 1 (opK1_tot hS B) (Ioi 0) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => ?_, fun h => by norm_num at h, ?_⟩
    · exact (hasDerivAt_bddKern1 hS hB hx (-1) (by norm_num)).differentiableAt.differentiableWithinAt
    · refine hK2_cont.congr fun x hx => ?_
      have hx' : 0 < x := hx
      have hd := hasDerivAt_bddKern1 hS hB hx' (-1) (by norm_num)
      change deriv (fun y => if h : 0 < y then (1 + B)⁻¹ •
        bddKernOp hS (KernelAux.gkerRaw1 y) (KernelAux.gkerRaw1_measurable y) (2 / y)
          (by positivity) (KernelAux.gkerRaw1_abs_le h) (-1) (by norm_num) else 0) x =
        (if h : 0 < x then (1 + B)⁻¹ •
          bddKernOp hS (KernelAux.gkerRaw2 x) (KernelAux.gkerRaw2_measurable x) (6 / x ^ 2)
            (by positivity) (KernelAux.gkerRaw2_abs_le h) (-1) (by norm_num) else 0)
      rw [dite_eq_left_of_eq_true (eq_true hx')]
      exact hd.deriv
  have hK0_cd : ContDiffOn ℝ 2 (opK0_tot hS B hB) (Ioi 0) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hasDerivAt_opK0_tot hS hB hx).differentiableAt.differentiableWithinAt,
      fun h => by norm_num at h, ?_⟩
    exact hK1_cd.congr fun x hx => (hasDerivAt_opK0_tot hS hB hx).deriv
  exact hK0_cd.contDiffAt (Ioi_mem_nhds hκ)

/-- Strict positivity of the `κ`-derivative quadratic form `⟪x, opD1_tot κ x⟫ > 0` for `x ≠ 0`. -/
private lemma inner_opD1_pos (hS : GoodShear S c C) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ)
    {x : ShearL2 S} (hx : x ≠ 0) :
    0 < ⟪x, opD1_tot hS B κ x⟫ := by
  have h1B : 0 < 1 + B := by linarith
  set μ := volume.restrict S.P.Eplus
  have hφx_L2 : MemLp (fun y => S.P.φ y * x y) 2 μ := φ_mul_L2 hS (Lp.memLp x)
  have hφx_pos : 0 < ∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) ^ 2 := by
    rw [Eplus_int_eq hS]
    have hnn : 0 ≤ ∫ y, (S.P.φ y * x y) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rcases lt_or_eq_of_le hnn with h | h
    · exact h
    · exfalso
      have hae0 : (fun y => (S.P.φ y * x y) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hφx_L2.integrable_sq).1 h.symm
      have hx0 : (x : ℝ → ℝ) =ᵐ[μ] 0 := by
        have hIoo : ∀ᵐ y ∂μ, y ∈ Ioo S.P.lo S.P.hi := by
          have hμ_eq : μ = volume.restrict (Ioo S.P.lo S.P.hi) :=
            Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
          rw [hμ_eq]
          exact ae_restrict_mem measurableSet_Ioo
        filter_upwards [hae0, hIoo] with y hy0 hyIoo
        have hmul0 : S.P.φ y * x y = 0 := sq_eq_zero_iff.1 hy0
        exact (mul_eq_zero.1 hmul0).resolve_left (hS.strip.φ_pos y hyIoo).ne'
      apply hx
      apply Lp.ext
      exact hx0.trans (Lp.coeFn_zero ℝ 2 μ).symm
  have hneg := KernelAux.gkerRaw1_ev_quad_neg hκ hS.strip.lo_pos (Eplus_lo_le_hi hS) hφx_L2 hφx_pos
  have hinner_eq : ⟪x, opD1_tot hS B κ x⟫ =
      -(1 + B)⁻¹ * (2 * π)⁻¹ * ∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) *
        ∫ y' in S.P.lo..S.P.hi, (KernelAux.gkerRaw1 κ (y - y') + KernelAux.gkerRaw1 κ (y + y')) *
          (S.P.φ y' * x y') := by
    dsimp only [opD1_tot]
    rw [dite_eq_left_of_eq_true (eq_true hκ), smul_apply, inner_smul_right]
    have hcoe := bddKernOp_coeFn hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
      (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) 1 (by norm_num) x
    rw [L2.inner_def]
    have hcongr : ∫ y, ⟪(x : ℝ → ℝ) y, ((bddKernOp hS (KernelAux.gkerRaw1 κ) (KernelAux.gkerRaw1_measurable κ)
        (2 / κ) (by positivity) (KernelAux.gkerRaw1_abs_le hκ) 1 (by norm_num) x : ShearL2 S) : ℝ → ℝ) y⟫ ∂μ =
        ∫ y, -(2 * π)⁻¹ * ((S.P.φ y * x y) * ∫ y', (KernelAux.gkerRaw1 κ (y - y') +
          KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * x y') ∂μ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with y hy
      rw [hy, real_inner_eq_re_inner]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real, one_mul]
      ring
    rw [hcongr, integral_const_mul, ← Eplus_int_eq hS]
    have hinner_rew : (∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) *
          ∫ y', (KernelAux.gkerRaw1 κ (y - y') + KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * x y') ∂μ) =
        ∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) *
          ∫ y' in S.P.lo..S.P.hi, (KernelAux.gkerRaw1 κ (y - y') + KernelAux.gkerRaw1 κ (y + y')) * (S.P.φ y' * x y') := by
      congr 1; ext y; rw [Eplus_int_eq hS]
    rw [hinner_rew]; ring
  rw [hinner_eq]
  have hpos1 : 0 < (1 + B)⁻¹ * (2 * π)⁻¹ := by positivity
  nlinarith

set_option maxHeartbeats 400000 in
/-- Differentiability with strictly positive derivative of `κ ↦ S.Delta κ B` at any root
`κstar > 0` where `S.Delta κstar B = 0` and `schurVal u (opD0 κstar) = 0`. -/
private lemma hasDerivAt_delta_at_zero (hS : GoodShear S c C) {B κstar : ℝ} (hB : 0 ≤ B)
    (hκstar_pos : 0 < κstar) (hΔstar : S.Delta κstar B = 0)
    (hΦstar : SchurSpectral.schurVal (uUnit hS) (opD0 hS hκstar_pos hB) = 0) :
    ∃ d, 0 < d ∧ HasDerivAt (fun κ => S.Delta κ B) d κstar := by
  set u := uUnit hS
  have hu : ‖u‖ = 1 := norm_uUnit hS
  set Φ : ℝ × ℝ → ℝ := fun p =>
    SchurSpectral.schurVal u (opD0_tot hS B hB p.1 - p.2 • ContinuousLinearMap.id ℝ (ShearL2 S))
  set e₀ := SchurSpectral.schurMode u (opD0 hS hκstar_pos hB)
  have he₀_ne : e₀ ≠ 0 := SchurSpectral.schurMode_ne_zero hu _
  have he₀_sq : 0 < ‖e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 he₀_ne)
  have he₀_0 : ⟪e₀, opD0 hS hκstar_pos hB e₀⟫ = 0 := by
    rw [← SchurSpectral.schurVal_eq_inner_mode hu hS.c_pos (opD0_symm hS hκstar_pos hB)
      (opD0_coerc hS hκstar_pos hB), hΦstar]
  have hΔ_small : ∀ᶠ κ in 𝓝 κstar, 0 < κ ∧ S.Delta κ B < c / 2 := by
    have hcont_q : ContinuousAt (fun κ => ⟪e₀, opD0_tot hS B hB κ e₀⟫ / ‖e₀‖ ^ 2) κstar := by
      have h1 := (hasDerivAt_opD0_tot hS hB hκstar_pos).continuousAt
      have h2 : ContinuousAt (fun κ => opD0_tot hS B hB κ e₀) κstar :=
        ((ContinuousLinearMap.apply ℝ (ShearL2 S) e₀).continuous.continuousAt).comp h1
      exact ((continuousAt_const.inner h2).div_const _)
    have hval0 : ⟪e₀, opD0_tot hS B hB κstar e₀⟫ / ‖e₀‖ ^ 2 < c / 2 := by
      simp only [opD0_tot, dite_eq_left_of_eq_true (eq_true hκstar_pos), he₀_0, zero_div]
      exact half_pos hS.c_pos
    filter_upwards [Ioi_mem_nhds hκstar_pos, hcont_q.eventually (gt_mem_nhds hval0)] with κ hκ hlt
    have hκ' : 0 < κ := hκ
    refine ⟨hκ', ?_⟩
    have h1 := delta_le_inner_opD0 hS hκ' hB e₀
    have h2 : S.Delta κ B ≤ ⟪e₀, opD0 hS hκ' hB e₀⟫ / ‖e₀‖ ^ 2 := (le_div_iff₀ he₀_sq).2 h1
    simp only [opD0_tot, dite_eq_left_of_eq_true (eq_true hκ')] at hlt
    linarith
  have hroot : ∀ᶠ κ in 𝓝 κstar, Φ (κ, S.Delta κ B) = 0 := by
    filter_upwards [hΔ_small] with κ ⟨hκ, hlt⟩
    have hcΔ : 0 < c - S.Delta κ B := by linarith [hS.c_pos]
    set T := opD0 hS hκ hB - S.Delta κ B • ContinuousLinearMap.id ℝ (ShearL2 S)
    have hT_sym : ∀ v w : ShearL2 S, ⟪v, T w⟫ = ⟪T v, w⟫ := fun v w => by
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, conj_trivial,
        opD0_symm hS hκ hB]
    have hT_co : ∀ v : ShearL2 S, ⟪u, v⟫ = 0 → (c - S.Delta κ B) * ‖v‖ ^ 2 ≤ ⟪v, T v⟫ := fun v hv => by
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [opD0_coerc hS hκ hB v hv]
    have hT_nn : ∀ v : ShearL2 S, 0 ≤ ⟪v, T v⟫ := fun v => by
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      linarith [delta_le_inner_opD0 hS hκ hB v]
    have hS_nn : 0 ≤ SchurSpectral.schurVal u T :=
      (SchurSpectral.schurVal_nonneg_iff hu hcΔ hT_sym hT_co).2 hT_nn
    have hS_zero : SchurSpectral.schurVal u T = 0 := by
      by_contra hne
      have hS_pos : 0 < SchurSpectral.schurVal u T := lt_of_le_of_ne hS_nn (Ne.symm hne)
      set v := SchurSpectral.schurVec u T
      set c₀ := min (SchurSpectral.schurVal u T / (2 * (1 + 2 * ‖v‖ ^ 2))) ((c - S.Delta κ B) / 2)
      have hc₀ : 0 < c₀ := lt_min (by positivity) (half_pos hcΔ)
      have hlow : ∀ x : ShearL2 S, c₀ * ‖x‖ ^ 2 ≤ ⟪x, T x⟫ := fun x => by
        have hq := SchurSpectral.quad_split hu hcΔ hT_sym hT_co x
        set α := ⟪u, x⟫
        set x₁ := (SchurSpectral.Uperp u).orthogonalProjectionOnto x
        have hco := SchurSpectral.block11_coercive hT_co (x₁ + α • v)
        have hnorm := SchurSpectral.norm_sq_decomp hu x
        have hx₁_le : ‖x₁‖ ^ 2 ≤ 2 * ‖x₁ + α • v‖ ^ 2 + 2 * α ^ 2 * ‖v‖ ^ 2 := by
          have htri : ‖x₁‖ ≤ ‖x₁ + α • v‖ + ‖α • v‖ := by
            have := norm_sub_le (x₁ + α • v) (α • v); rwa [add_sub_cancel_right] at this
          rw [norm_smul, Real.norm_eq_abs] at htri
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖x₁ + α • v‖ - |α| * ‖v‖), sq_abs α]
        have h1 : c₀ ≤ SchurSpectral.schurVal u T / (2 * (1 + 2 * ‖v‖ ^ 2)) := min_le_left _ _
        have h2 : c₀ ≤ (c - S.Delta κ B) / 2 := min_le_right _ _
        have h3 : c₀ * (1 + 2 * ‖v‖ ^ 2) ≤ SchurSpectral.schurVal u T / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + 2 * ‖v‖ ^ 2))).1 h1; linarith
        nlinarith [sq_nonneg α, sq_nonneg ‖x₁ + α • v‖, sq_nonneg ‖v‖]
      obtain ⟨x, hx1, hxlt⟩ := exists_unit_lt_delta_add hS hκ hB hc₀
      have h1 := hlow x
      simp only [T, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx1, one_pow, mul_one] at h1
      linarith
    simpa only [Φ, opD0_tot, dite_eq_left_of_eq_true (eq_true hκ)] using hS_zero
  set Ψ : ℝ → ℝ → ℝ := fun κ lam =>
    if h : 0 < κ then
      if lam < c / 2 then -Φ (κ, lam)
      else -Φ (κ, c / 2) + (lam - c / 2)
    else lam
  have hΨ_cont : ∀ lam : ℝ, ContinuousAt (fun κ => Ψ κ lam) κstar := by
    intro lam
    have heq_ev : (fun κ => Ψ κ lam) =ᶠ[𝓝 κstar] fun κ =>
        if lam < c / 2 then -Φ (κ, lam) else -Φ (κ, c / 2) + (lam - c / 2) := by
      filter_upwards [Ioi_mem_nhds hκstar_pos] with κ hκ
      have hκ' : 0 < κ := hκ
      simp only [Ψ, dite_eq_left_of_eq_true (eq_true hκ')]
    refine ContinuousAt.congr ?_ heq_ev.symm
    by_cases hlam : lam < c / 2
    · simp only [hlam, ↓reduceIte]
      have hco : ∀ v : ShearL2 S, ⟪u, v⟫ = 0 → (c - lam) * ‖v‖ ^ 2 ≤
          ⟪v, (opD0_tot hS B hB κstar - lam • ContinuousLinearMap.id ℝ (ShearL2 S)) v⟫ := fun v hv => by
        simp only [opD0_tot, dite_eq_left_of_eq_true (eq_true hκstar_pos),
          sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        linarith [opD0_coerc hS hκstar_pos hB v hv]
      have hcd := (SchurSpectral.contDiffAt_schurVal (n := 1) (by linarith [hS.c_pos] : 0 < c - lam) hco).continuousAt
      have hlin : ContinuousAt (fun κ => opD0_tot hS B hB κ - lam • ContinuousLinearMap.id ℝ (ShearL2 S)) κstar :=
        (hasDerivAt_opD0_tot hS hB hκstar_pos).continuousAt.sub continuousAt_const
      exact (ContinuousAt.comp (f := fun κ => opD0_tot hS B hB κ - lam • ContinuousLinearMap.id ℝ (ShearL2 S))
        (g := SchurSpectral.schurVal u) hcd hlin).neg
    · simp only [hlam, ↓reduceIte]
      have hco : ∀ v : ShearL2 S, ⟪u, v⟫ = 0 → (c / 2) * ‖v‖ ^ 2 ≤
          ⟪v, (opD0_tot hS B hB κstar - (c / 2) • ContinuousLinearMap.id ℝ (ShearL2 S)) v⟫ := fun v hv => by
        simp only [opD0_tot, dite_eq_left_of_eq_true (eq_true hκstar_pos),
          sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        linarith [opD0_coerc hS hκstar_pos hB v hv]
      have hcd := (SchurSpectral.contDiffAt_schurVal (n := 1) (half_pos hS.c_pos) hco).continuousAt
      have hlin : ContinuousAt (fun κ => opD0_tot hS B hB κ - (c / 2) • ContinuousLinearMap.id ℝ (ShearL2 S)) κstar :=
        (hasDerivAt_opD0_tot hS hB hκstar_pos).continuousAt.sub continuousAt_const
      exact (ContinuousAt.comp (f := fun κ => opD0_tot hS B hB κ - (c / 2) • ContinuousLinearMap.id ℝ (ShearL2 S))
        (g := SchurSpectral.schurVal u) hcd hlin).neg.add continuousAt_const
  have hΨ_mono : ∀ κ, ∀ lam₁ lam₂, lam₁ < lam₂ → Ψ κ lam₁ < Ψ κ lam₂ := by
    intro κ lam₁ lam₂ hlt
    by_cases hκ : 0 < κ
    · simp only [Ψ, dite_eq_left_of_eq_true (eq_true hκ)]
      have hΦ_dec : ∀ a b : ℝ, a < b → b ≤ c / 2 → Φ (κ, b) < Φ (κ, a) := by
        intro a b hab hbc
        have hderiv_lam : ∀ t ∈ Icc a b,
            HasDerivAt (fun s => Φ (κ, s))
              (-‖SchurSpectral.schurMode u (opD0 hS hκ hB - t • ContinuousLinearMap.id ℝ (ShearL2 S))‖ ^ 2) t := by
          intro t ht
          have hco : ∀ v : ShearL2 S, ⟪u, v⟫ = 0 → (c - t) * ‖v‖ ^ 2 ≤
              ⟪v, (opD0 hS hκ hB - t • ContinuousLinearMap.id ℝ (ShearL2 S)) v⟫ := fun v hv => by
            simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
              inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
            linarith [opD0_coerc hS hκ hB v hv]
          have hsym : ∀ᶠ s in 𝓝 t, ∀ v w : ShearL2 S,
              ⟪v, (opD0 hS hκ hB - s • ContinuousLinearMap.id ℝ (ShearL2 S)) w⟫ =
                ⟪(opD0 hS hκ hB - s • ContinuousLinearMap.id ℝ (ShearL2 S)) v, w⟫ :=
            Eventually.of_forall fun s v w => by
              simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
                inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
                conj_trivial, opD0_symm hS hκ hB]
          have hdT : HasDerivAt (fun s : ℝ => opD0 hS hκ hB - s • ContinuousLinearMap.id ℝ (ShearL2 S))
              (-(ContinuousLinearMap.id ℝ (ShearL2 S))) t := by
            rw [hasDerivAt_iff_isLittleO]
            have hzero : (fun s : ℝ => (opD0 hS hκ hB - s • ContinuousLinearMap.id ℝ (ShearL2 S)) -
                (opD0 hS hκ hB - t • ContinuousLinearMap.id ℝ (ShearL2 S)) -
                (s - t) • (-(ContinuousLinearMap.id ℝ (ShearL2 S)))) = 0 := by
              funext s; apply ContinuousLinearMap.ext; intro x
              simp only [sub_apply, smul_apply, neg_apply, ContinuousLinearMap.id_apply,
                Pi.zero_apply, zero_apply, smul_neg, sub_smul]
              abel
            rw [hzero]
            exact Asymptotics.isLittleO_zero _ _
          have hd := SchurSpectral.hasDerivAt_schurVal hu (by linarith [ht.2, hS.c_pos] : 0 < c - t) hsym hco hdT
          have heq : (fun s => Φ (κ, s)) = fun s =>
              SchurSpectral.schurVal u (opD0 hS hκ hB - s • ContinuousLinearMap.id ℝ (ShearL2 S)) := by
            ext s; simp only [Φ, opD0_tot, dite_eq_left_of_eq_true (eq_true hκ)]
          rw [heq]
          convert hd using 1
          simp only [neg_apply, ContinuousLinearMap.id_apply,
            inner_neg_right, real_inner_self_eq_norm_sq]
        obtain ⟨t, _, hsl⟩ := exists_hasDerivAt_eq_slope (fun s => Φ (κ, s))
          (fun t => -‖SchurSpectral.schurMode u (opD0 hS hκ hB - t • ContinuousLinearMap.id ℝ (ShearL2 S))‖ ^ 2)
          hab (fun t ht => (hderiv_lam t ht).continuousAt.continuousWithinAt)
          (fun t ht => hderiv_lam t ⟨ht.1.le, ht.2.le⟩)
        have hne := SchurSpectral.schurMode_ne_zero hu (opD0 hS hκ hB - t • ContinuousLinearMap.id ℝ (ShearL2 S))
        have hneg : (Φ (κ, b) - Φ (κ, a)) / (b - a) < 0 := by
          rw [← hsl]; exact neg_lt_zero.2 (sq_pos_of_pos (norm_pos_iff.2 hne))
        have := (div_neg_iff.1 hneg).resolve_left (fun h => by linarith [h.2])
        linarith [this.1]
      by_cases h1 : lam₁ < c / 2 <;> by_cases h2 : lam₂ < c / 2
      · simp only [h1, h2, ↓reduceIte]; linarith [hΦ_dec lam₁ lam₂ hlt h2.le]
      · simp only [h1, h2, ↓reduceIte]; push Not at h2
        linarith [hΦ_dec lam₁ (c / 2) h1 le_rfl]
      · exfalso; linarith
      · simp only [h1, h2, ↓reduceIte]; linarith
    · simp only [Ψ, dite_eq_right_of_eq_false (eq_false hκ)]; exact hlt
  have hΨ_root : ∀ᶠ κ in 𝓝 κstar, Ψ κ (S.Delta κ B) = 0 := by
    filter_upwards [hΔ_small, hroot] with κ ⟨hκ, hlt⟩ hr
    simp only [Ψ, dite_eq_left_of_eq_true (eq_true hκ), hlt, ↓reduceIte, hr, neg_zero]
  have hΔ_cont : ContinuousAt (fun κ => S.Delta κ B) κstar :=
    SchurSpectral.continuousAt_unique_root hΨ_cont hΨ_mono hΨ_root
  have h0id_tot : ∀ κ : ℝ, opD0_tot hS B hB κ - (0 : ℝ) • ContinuousLinearMap.id ℝ (ShearL2 S) =
      opD0_tot hS B hB κ := fun κ => by apply ContinuousLinearMap.ext; intro x; simp
  have h0id : opD0 hS hκstar_pos hB - (0 : ℝ) • ContinuousLinearMap.id ℝ (ShearL2 S) =
      opD0 hS hκstar_pos hB := by apply ContinuousLinearMap.ext; intro x; simp
  have hΦ_cd : ContDiffAt ℝ 1 Φ (κstar, 0) := by
    have hmap : ContDiffAt ℝ 1
        (fun p : ℝ × ℝ => opD0_tot hS B hB p.1 - p.2 • ContinuousLinearMap.id ℝ (ShearL2 S)) (κstar, 0) :=
      ((contDiffAt_opD0_tot hS hB hκstar_pos).of_le (by norm_num)).comp (κstar, 0) contDiffAt_fst
        |>.sub (contDiffAt_snd.smul contDiffAt_const)
    have hco : ∀ v : ShearL2 S, ⟪u, v⟫ = 0 → c * ‖v‖ ^ 2 ≤
        ⟪v, (opD0_tot hS B hB κstar - (0 : ℝ) • ContinuousLinearMap.id ℝ (ShearL2 S)) v⟫ := fun v hv => by
      rw [h0id_tot κstar]; dsimp only [opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hκstar_pos)]
      exact opD0_coerc hS hκstar_pos hB v hv
    exact ContDiffAt.comp (g := SchurSpectral.schurVal u) (κstar, 0)
      (SchurSpectral.contDiffAt_schurVal (n := 1) hS.c_pos hco) hmap
  have hΦ_diff : DifferentiableAt ℝ Φ (κstar, 0) := hΦ_cd.differentiableAt (by norm_num)
  set a := ⟪e₀, opD1_tot hS B κstar e₀⟫
  have ha_pos : 0 < a := inner_opD1_pos hS hB hκstar_pos he₀_ne
  set b := -‖e₀‖ ^ 2
  have hb_neg : b < 0 := neg_lt_zero.2 he₀_sq
  have hd1 : HasDerivAt (fun κ => Φ (κ, 0)) a κstar := by
    have heq : (fun x => Φ (x, 0)) = fun x => SchurSpectral.schurVal u (opD0_tot hS B hB x) := by
      ext x; dsimp only [Φ]; rw [h0id_tot x]
    rw [heq]
    have hsym : ∀ᶠ x in 𝓝 κstar, ∀ v w : ShearL2 S,
        ⟪v, opD0_tot hS B hB x w⟫ = ⟪opD0_tot hS B hB x v, w⟫ := by
      filter_upwards [Ioi_mem_nhds hκstar_pos] with x hx v w
      have hx' : 0 < x := hx
      dsimp only [opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hx')]; exact opD0_symm hS hx' hB v w
    have hco : ∀ v : ShearL2 S, ⟪u, v⟫ = 0 → c * ‖v‖ ^ 2 ≤ ⟪v, opD0_tot hS B hB κstar v⟫ := fun v hv => by
      dsimp only [opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hκstar_pos)]; exact opD0_coerc hS hκstar_pos hB v hv
    have hd := SchurSpectral.hasDerivAt_schurVal hu hS.c_pos hsym hco (hasDerivAt_opD0_tot hS hB hκstar_pos)
    simpa only [opD0_tot, dite_eq_left_of_eq_true (eq_true hκstar_pos), e₀, a] using hd
  have hd2 : HasDerivAt (fun lam => Φ (κstar, lam)) b 0 := by
    have hco : ∀ v : ShearL2 S, ⟪u, v⟫ = 0 → c * ‖v‖ ^ 2 ≤
        ⟪v, (opD0 hS hκstar_pos hB - (0 : ℝ) • ContinuousLinearMap.id ℝ (ShearL2 S)) v⟫ := fun v hv => by
      rw [h0id]; exact opD0_coerc hS hκstar_pos hB v hv
    have hsym : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ v w : ShearL2 S,
        ⟪v, (opD0 hS hκstar_pos hB - s • ContinuousLinearMap.id ℝ (ShearL2 S)) w⟫ =
          ⟪(opD0 hS hκstar_pos hB - s • ContinuousLinearMap.id ℝ (ShearL2 S)) v, w⟫ :=
      Eventually.of_forall fun s v w => by
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
          conj_trivial, opD0_symm hS hκstar_pos hB]
    have hdT : HasDerivAt (fun s : ℝ => opD0 hS hκstar_pos hB - s • ContinuousLinearMap.id ℝ (ShearL2 S))
        (-(ContinuousLinearMap.id ℝ (ShearL2 S))) 0 := by
      rw [hasDerivAt_iff_isLittleO]
      have hzero : (fun s : ℝ => (opD0 hS hκstar_pos hB - s • ContinuousLinearMap.id ℝ (ShearL2 S)) -
          (opD0 hS hκstar_pos hB - (0 : ℝ) • ContinuousLinearMap.id ℝ (ShearL2 S)) -
          (s - 0) • (-(ContinuousLinearMap.id ℝ (ShearL2 S)))) = 0 := by
        ext s x; simp
      rw [hzero]
      exact Asymptotics.isLittleO_zero _ _
    have hd := SchurSpectral.hasDerivAt_schurVal hu hS.c_pos hsym hco hdT
    have heq : (fun s => Φ (κstar, s)) = fun s =>
        SchurSpectral.schurVal u (opD0 hS hκstar_pos hB - s • ContinuousLinearMap.id ℝ (ShearL2 S)) := by
      ext s; dsimp only [Φ, opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hκstar_pos)]
    rw [heq]
    convert hd using 1
    rw [h0id]
    simp only [neg_apply, ContinuousLinearMap.id_apply,
      inner_neg_right, real_inner_self_eq_norm_sq, b, e₀]
  have hfd : HasFDerivAt Φ
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (κstar, 0) := by
    have h0 := hΦ_diff.hasFDerivAt
    have h1 : fderiv ℝ Φ (κstar, 0) (1, 0) = a := by
      have hc := h0.comp_hasDerivAt κstar ((hasDerivAt_id κstar).prodMk (hasDerivAt_const κstar (0 : ℝ)))
      exact hc.unique hd1
    have h2 : fderiv ℝ Φ (κstar, 0) (0, 1) = b := by
      have hc := h0.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) κstar).prodMk (hasDerivAt_id (0 : ℝ)))
      exact hc.unique hd2
    convert h0 using 1
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    have hdec : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
    conv_rhs => rw [hdec]
    rw [map_add, map_smul, map_smul, h1, h2]
    simp [smul_eq_mul]; ring
  rw [← hΔstar] at hfd
  have hres := SchurSpectral.hasDerivAt_root_of_hasFDerivAt hb_neg.ne hfd hΔ_cont hroot
  exact ⟨-a / b, div_pos_of_neg_of_neg (neg_lt_zero.2 ha_pos) hb_neg, hres⟩

/-- **Lemma `l:blocks`, last part**: for each `B ≥ 0`, `Δ(·, B)` vanishes at exactly one
`κ_c(B) > 0`, with `∂_κ Δ > 0` there, and it is negative for `0 < κ < κ_c(B)`. -/
theorem blocks_crossing (hS : GoodShear S c C) (B : ℝ) (hB : 0 ≤ B) :
    0 < S.kappaC B ∧ S.Delta (S.kappaC B) B = 0 ∧
      (∀ κ, 0 < κ → S.Delta κ B = 0 → κ = S.kappaC B) ∧
      (∃ d, 0 < d ∧ HasDerivAt (fun κ => S.Delta κ B) d (S.kappaC B)) ∧
      (∀ κ, 0 < κ → κ < S.kappaC B → S.Delta κ B < 0) ∧
      (∀ κ, S.kappaC B < κ → 0 < S.Delta κ B) := by
  have h1B : 0 < 1 + B := by linarith
  have hCpos := C_pos_of_goodShear hS
  set u := uUnit hS
  have hu : ‖u‖ = 1 := norm_uUnit hS
  set Φ0 : ℝ → ℝ := fun κ => SchurSpectral.schurVal u (opD0_tot hS B hB κ)
  -- Step 1: Equivalence between `S.Delta κ B` and `Φ0 κ` on `κ > 0`
  have hΦ0_eq : ∀ {κ : ℝ} (hκ : 0 < κ), Φ0 κ = SchurSpectral.schurVal u (opD0 hS hκ hB) := by
    intro κ hκ
    dsimp only [Φ0, opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hκ)]
  have hΦ_sign : ∀ {κ : ℝ}, 0 < κ →
      (0 ≤ Φ0 κ ↔ 0 ≤ S.Delta κ B) ∧ (Φ0 κ = 0 ↔ S.Delta κ B = 0) := by
    intro κ hκ
    have hnn : 0 ≤ Φ0 κ ↔ 0 ≤ S.Delta κ B := by
      rw [hΦ0_eq hκ, SchurSpectral.schurVal_nonneg_iff hu hS.c_pos (opD0_symm hS hκ hB) (opD0_coerc hS hκ hB)]
      have h1 := le_delta_iff hS hκ hB (lam := 0)
      simpa only [zero_mul] using h1
    refine ⟨hnn, ⟨fun h0 => ?_, fun h0 => ?_⟩⟩
    · have hge : 0 ≤ S.Delta κ B := hnn.1 h0.ge
      set e := SchurSpectral.schurMode u (opD0 hS hκ hB)
      have he_ne : e ≠ 0 := SchurSpectral.schurMode_ne_zero hu _
      have he_in : ⟪e, opD0 hS hκ hB e⟫ = 0 := by
        rw [← SchurSpectral.schurVal_eq_inner_mode hu hS.c_pos (opD0_symm hS hκ hB) (opD0_coerc hS hκ hB),
          ← hΦ0_eq hκ, h0]
      have hle : S.Delta κ B * ‖e‖ ^ 2 ≤ 0 := he_in ▸ delta_le_inner_opD0 hS hκ hB e
      have hne_sq : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 he_ne)
      nlinarith
    · have hge : 0 ≤ Φ0 κ := hnn.2 h0.ge
      by_contra hne
      have hpos : 0 < Φ0 κ := lt_of_le_of_ne hge (Ne.symm hne)
      rw [hΦ0_eq hκ] at hpos
      set v := SchurSpectral.schurVec u (opD0 hS hκ hB)
      set c₀ := min (SchurSpectral.schurVal u (opD0 hS hκ hB) / (2 * (1 + 2 * ‖v‖ ^ 2))) (c / 2)
      have hc₀ : 0 < c₀ := lt_min (by positivity) (half_pos hS.c_pos)
      have hlow : ∀ x : ShearL2 S, c₀ * ‖x‖ ^ 2 ≤ ⟪x, opD0 hS hκ hB x⟫ := fun x => by
        have hq := SchurSpectral.quad_split hu hS.c_pos (opD0_symm hS hκ hB) (opD0_coerc hS hκ hB) x
        set α := ⟪u, x⟫
        set x₁ := (SchurSpectral.Uperp u).orthogonalProjectionOnto x
        have hco : c * ‖x₁ + α • v‖ ^ 2 ≤
            ⟪x₁ + α • v, SchurSpectral.block11 u (opD0 hS hκ hB) (x₁ + α • v)⟫ :=
          SchurSpectral.block11_coercive (opD0_coerc hS hκ hB) _
        have hnorm : ‖x‖ ^ 2 = α ^ 2 + ‖x₁‖ ^ 2 := SchurSpectral.norm_sq_decomp hu x
        have hx₁_le : ‖x₁‖ ^ 2 ≤ 2 * ‖x₁ + α • v‖ ^ 2 + 2 * α ^ 2 * ‖v‖ ^ 2 := by
          have htri : ‖x₁‖ ≤ ‖x₁ + α • v‖ + ‖α • v‖ := by
            have := norm_sub_le (x₁ + α • v) (α • v); rwa [add_sub_cancel_right] at this
          rw [norm_smul, Real.norm_eq_abs] at htri
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖x₁ + α • v‖ - |α| * ‖v‖), sq_abs α]
        have h1 : c₀ ≤ SchurSpectral.schurVal u (opD0 hS hκ hB) / (2 * (1 + 2 * ‖v‖ ^ 2)) := min_le_left _ _
        have h2 : c₀ ≤ c / 2 := min_le_right _ _
        have h3 : c₀ * (1 + 2 * ‖v‖ ^ 2) ≤ SchurSpectral.schurVal u (opD0 hS hκ hB) / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + 2 * ‖v‖ ^ 2))).1 h1; linarith
        nlinarith [sq_nonneg α, sq_nonneg ‖x₁ + α • v‖, sq_nonneg ‖v‖]
      have hΔ_ge : c₀ ≤ S.Delta κ B := (le_delta_iff hS hκ hB).1 hlow
      linarith
  -- Step 2: `Φ0` has strictly positive derivative on `(0, ∞)`, hence is strictly increasing
  have hΦ0_deriv : ∀ {κ : ℝ} (hκ : 0 < κ),
      HasDerivAt Φ0
        ⟪SchurSpectral.schurMode u (opD0 hS hκ hB),
          opD1_tot hS B κ (SchurSpectral.schurMode u (opD0 hS hκ hB))⟫ κ := by
    intro κ hκ
    have hsym : ∀ᶠ x in 𝓝 κ, ∀ v w : ShearL2 S,
        ⟪v, opD0_tot hS B hB x w⟫ = ⟪opD0_tot hS B hB x v, w⟫ := by
      filter_upwards [Ioi_mem_nhds hκ] with x hx v w
      have hx' : 0 < x := hx
      dsimp only [opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hx')]; exact opD0_symm hS hx' hB v w
    have hco : ∀ v : ShearL2 S, ⟪u, v⟫ = 0 → c * ‖v‖ ^ 2 ≤ ⟪v, opD0_tot hS B hB κ v⟫ := by
      intro v hv
      dsimp only [opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hκ)]; exact opD0_coerc hS hκ hB v hv
    have hd := SchurSpectral.hasDerivAt_schurVal hu hS.c_pos hsym hco (hasDerivAt_opD0_tot hS hB hκ)
    simpa only [Φ0, opD0_tot, dite_eq_left_of_eq_true (eq_true hκ)] using hd
  have hΦ0_strictMono : StrictMonoOn Φ0 (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun κ hκ => (hΦ0_deriv hκ).continuousAt.continuousWithinAt
    · intro κ hκ
      have hκ0 : 0 < κ := by simpa [interior_Ioi] using hκ
      rw [(hΦ0_deriv hκ0).deriv]
      exact inner_opD1_pos hS hB hκ0 (SchurSpectral.schurMode_ne_zero hu _)
  -- Step 3: Sign change: `Φ0 κ_lo < 0` for small `κ_lo > 0` and `0 < Φ0 κ_hi` for large `κ_hi > 0`
  have hex_neg : ∃ κ_lo : ℝ, 0 < κ_lo ∧ Φ0 κ_lo < 0 := by
    set t := (C + 1) * (π * (1 + B)) / S.P.normSqφ + 1
    have ht : 0 < t := by have := normSqφ_pos hS; positivity
    set κ_lo := exp (-t)
    have hκ_lo : 0 < κ_lo := exp_pos _
    refine ⟨κ_lo, hκ_lo, ?_⟩
    have hΔ_neg : S.Delta κ_lo B < 0 := by
      have hA := (hS.blocks κ_lo B hκ_lo hB).A_bound S.u S.u (u_L2 hS) (u_L2 hS)
      rw [ip_u_u hS, sqrt_one, mul_one, mul_one] at hA
      have hlog : log (1 / κ_lo) = t := by
        rw [one_div, log_inv, log_exp, neg_neg]
      have hm_ge : C + 1 ≤ S.mstar κ_lo B := by
        unfold Shear.mstar
        rw [hlog, max_eq_left ht.le]
        have hφ := normSqφ_pos hS
        have hden : 0 < π * (1 + B) := by positivity
        dsimp only [t]
        have : S.P.normSqφ / (π * (1 + B)) * ((C + 1) * (π * (1 + B)) / S.P.normSqφ + 1) =
            (C + 1) + S.P.normSqφ / (π * (1 + B)) := by field_simp [hφ.ne', hden.ne']
        rw [this]; linarith [div_pos hφ hden]
      have hu_mem : S.ip S.u (S.opD κ_lo B S.u) / (1 + B) ∈
          {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ_lo B e) / (1 + B)} :=
        ⟨S.u, u_L2 hS, ip_u_u hS, rfl⟩
      have hle : S.Delta κ_lo B ≤ S.ip S.u (S.opD κ_lo B S.u) / (1 + B) :=
        csInf_le (delta_set_bddBelow hS hκ_lo hB) hu_mem
      linarith [(abs_le.1 hA).2]
    by_contra hge; push Not at hge
    linarith [(hΦ_sign hκ_lo).1.1 hge]
  have hex_pos : ∃ κ_hi : ℝ, 0 < κ_hi ∧ 0 < Φ0 κ_hi := by
    set I₁ := ∫ w : ℝ, KernelAux.gkerRaw 1 w
    have hI₁ : 0 < I₁ := KernelAux.gkerRaw_integral_one_pos
    set Mφ := φBound hS
    have hMφ := φBound_nonneg hS
    set κ_hi := max 1 (2 * I₁ * Mφ ^ 2 / (π * c))
    have hκ_hi : 0 < κ_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨κ_hi, hκ_hi, ?_⟩
    have hΔ_pos : 0 < S.Delta κ_hi B := by
      have hlow : ∀ x : ShearL2 S, (c / (2 * (1 + B))) * ‖x‖ ^ 2 ≤ ⟪x, opD0 hS hκ_hi hB x⟫ := by
        intro x
        have hD := inner_opD0_eq hS hκ_hi hB x x
        have hF_L2 : MemLp (fun y => S.P.φ y * x y) 2 (volume.restrict (Icc S.P.lo S.P.hi)) :=
          φ_mul_L2 hS (Lp.memLp x)
        have hquad := KernelAux.gkerRaw_quad_le_div_kappa hκ_hi (Eplus_lo_le_hi hS) 1 (by norm_num) hF_L2
        have hφ2_le : ∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) ^ 2 ≤ Mφ ^ 2 * ‖x‖ ^ 2 := by
          rw [Eplus_int_eq hS]
          have hnx : ∫ y, x y ^ 2 ∂(volume.restrict S.P.Eplus) = ‖x‖ ^ 2 := by
            have h1 := ip_self_eq_two_norm_sq hS x
            rw [ip_eq_integral hS] at h1
            have h2 : (fun y => x y * x y) = fun y => x y ^ 2 := by ext y; ring
            rw [h2] at h1; linarith
          rw [← hnx, ← integral_const_mul]
          refine integral_mono_ae hF_L2.integrable_sq ((Lp.memLp x).integrable_sq.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [mul_pow]
          have hφy : S.P.φ y ^ 2 ≤ Mφ ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (abs_φ_le_φBound hS hy) 2
            rwa [sq_abs] at this
          exact mul_le_mul_of_nonneg_right hφy (sq_nonneg _)
        have hker_le : |∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) *
              S.Gev κ_hi (fun y' => S.P.φ y' * x y') y| ≤ (c / 2) * ‖x‖ ^ 2 := by
          have hGeq : (∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) *
                S.Gev κ_hi (fun y' => S.P.φ y' * x y') y) =
              (2 * π)⁻¹ * ∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) *
                ∫ y' in S.P.lo..S.P.hi, (KernelAux.gkerRaw κ_hi (y - y') +
                  1 * KernelAux.gkerRaw κ_hi (y + y')) * (S.P.φ y' * x y') := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun y _ => ?_
            unfold Shear.Gev; rw [hS.hg]
            have hrew : (fun y' => (gker κ_hi (y - y') + gker κ_hi (y + y')) * (S.P.φ y' * x y')) =
                fun y' => (2 * π)⁻¹ * ((KernelAux.gkerRaw κ_hi (y - y') +
                  1 * KernelAux.gkerRaw κ_hi (y + y')) * (S.P.φ y' * x y')) := by
              ext y'; rw [gker_eq_gkerRaw, gker_eq_gkerRaw]; ring
            rw [hrew, intervalIntegral.integral_const_mul]; ring
          rw [hGeq, abs_mul, abs_of_pos (inv_pos.2 (mul_pos two_pos pi_pos))]
          have hκ_bd : (2 * π)⁻¹ * (2 * I₁ / κ_hi) * Mφ ^ 2 ≤ c / 2 := by
            have hcpos := hS.c_pos
            have hge : 2 * I₁ * Mφ ^ 2 / (π * c) ≤ κ_hi := le_max_right _ _
            have h1 := (div_le_iff₀ (by positivity : 0 < π * c)).1 hge
            have h2 : (2 * π)⁻¹ * (2 * I₁ / κ_hi) * Mφ ^ 2 = (I₁ * Mφ ^ 2) / (π * κ_hi) := by
              field_simp [pi_pos.ne', hκ_hi.ne']
            rw [h2, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
          calc (2 * π)⁻¹ * |∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) *
                ∫ y' in S.P.lo..S.P.hi, (KernelAux.gkerRaw κ_hi (y - y') +
                  1 * KernelAux.gkerRaw κ_hi (y + y')) * (S.P.φ y' * x y')|
              ≤ (2 * π)⁻¹ * ((2 * I₁ / κ_hi) * ∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) ^ 2) :=
                mul_le_mul_of_nonneg_left hquad (by positivity)
            _ ≤ (2 * π)⁻¹ * ((2 * I₁ / κ_hi) * (Mφ ^ 2 * ‖x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ2_le (by positivity)) (by positivity)
            _ = ((2 * π)⁻¹ * (2 * I₁ / κ_hi) * Mφ ^ 2) * ‖x‖ ^ 2 := by ring
            _ ≤ (c / 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hκ_bd (sq_nonneg _)
        have hkc := (kernel_calculus (gker_measurable κ_hi) (gker_integrable hκ_hi) (gker_even κ_hi) 1
          (Eplus_lo_le_hi hS) (φ_mul_L2 hS (Lp.memLp x)) (φ_mul_L2 hS (Lp.memLp x))).2.1
        have hker_int : IntervalIntegrable
            (fun y => (S.P.φ y * x y) * S.Gev κ_hi (fun y' => S.P.φ y' * x y') y) volume S.P.lo S.P.hi := by
          simpa only [Shear.Gev, hS.hg, one_mul] using hkc
        have hDx_int : IntervalIntegrable (fun y => x y * S.opD κ_hi B x y) volume S.P.lo S.P.hi :=
          intervalIntegrable_of_integrable_Eplus hS
            ((Lp.memLp x).integrable_mul ((hS.blocks κ_hi B hκ_hi hB).D_L2 x (Lp.memLp x)))
        have hU_int : IntervalIntegrable (fun y => x y * (|S.UB B y| * x y)) volume S.P.lo S.P.hi := by
          refine (hDx_int.add hker_int).congr fun y _ => ?_
          unfold Shear.opD; ring
        have hsplit : S.ip x (S.opD κ_hi B x) =
            2 * (∫ y in S.P.lo..S.P.hi, x y * (|S.UB B y| * x y)) -
            2 * (∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) * S.Gev κ_hi (fun y' => S.P.φ y' * x y') y) := by
          unfold Shear.ip
          have h1 : (∫ y in S.P.lo..S.P.hi, x y * S.opD κ_hi B x y) =
              (∫ y in S.P.lo..S.P.hi, x y * (|S.UB B y| * x y)) -
              (∫ y in S.P.lo..S.P.hi, (S.P.φ y * x y) * S.Gev κ_hi (fun y' => S.P.φ y' * x y') y) := by
            rw [← intervalIntegral.integral_sub hU_int hker_int]
            refine intervalIntegral.integral_congr fun y _ => ?_; unfold Shear.opD; ring
          rw [h1]; ring
        have hU_ge : c * ‖x‖ ^ 2 ≤ ∫ y in S.P.lo..S.P.hi, x y * (|S.UB B y| * x y) := by
          rw [Eplus_int_eq hS]
          have hnx : ∫ y, x y ^ 2 ∂(volume.restrict S.P.Eplus) = ‖x‖ ^ 2 := by
            have h1 := ip_self_eq_two_norm_sq hS x
            rw [ip_eq_integral hS] at h1
            have h2 : (fun y => x y * x y) = fun y => x y ^ 2 := by ext y; ring
            rw [h2] at h1; linarith
          rw [← hnx, ← integral_const_mul]
          have hU_int' : Integrable (fun y => x y * (|S.UB B y| * x y)) (volume.restrict S.P.Eplus) := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Eplus_lo_le_hi hS)] at hU_int
            change Integrable _ (volume.restrict (Ioc S.P.lo S.P.hi)) at hU_int
            rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hU_int
          refine integral_mono_ae ((Lp.memLp x).integrable_sq.const_mul c) hU_int' ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          have hUy : c ≤ |S.UB B y| := by
            have h1 := hS.U_lower y hy
            have hypos : 0 < y := lt_of_lt_of_le hS.strip.lo_pos hy.1
            have h2 : c ≤ S.UB B y := by unfold Shear.UB; nlinarith
            exact h2.trans (le_abs_self _)
          calc c * x y ^ 2 ≤ |S.UB B y| * x y ^ 2 := mul_le_mul_of_nonneg_right hUy (sq_nonneg _)
            _ = x y * (|S.UB B y| * x y) := by ring
        have hip_ge : c * ‖x‖ ^ 2 ≤ S.ip x (S.opD κ_hi B x) := by
          linarith [(abs_le.1 hker_le).2]
        have hdiv : c / (1 + B) * ‖x‖ ^ 2 ≤ S.ip x (S.opD κ_hi B x) / (1 + B) := by
          rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hip_ge h1B.le
        have h2 : c / (2 * (1 + B)) * ‖x‖ ^ 2 = (c / (1 + B) * ‖x‖ ^ 2) / 2 := by
          field_simp [h1B.ne']
        linarith
      have hge := (le_delta_iff hS hκ_hi hB).1 hlow
      have hc0 : 0 < c / (2 * (1 + B)) := by have := hS.c_pos; positivity
      linarith
    have hge : 0 ≤ Φ0 κ_hi := (hΦ_sign hκ_hi).1.2 hΔ_pos.le
    rcases lt_or_eq_of_le hge with h | h
    · exact h
    · exfalso; linarith [(hΦ_sign hκ_hi).2.1 h.symm]
  -- Step 4: Unique root `κ* > 0` of `Φ0 κ* = 0` by IVT, and `S.kappaC B = κ*`
  obtain ⟨κ_lo, hκ_lo, hΦ_lo⟩ := hex_neg
  obtain ⟨κ_hi, hκ_hi, hΦ_hi⟩ := hex_pos
  have hlo_lt_hi : κ_lo < κ_hi := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith
    · linarith [hΦ0_strictMono hκ_hi hκ_lo hlt]
  have hcont_Icc : ContinuousOn Φ0 (Icc κ_lo κ_hi) := fun x hx =>
    (hΦ0_deriv (lt_of_lt_of_le hκ_lo hx.1)).continuousAt.continuousWithinAt
  obtain ⟨κstar, hκstar_mem, hΦstar⟩ := intermediate_value_Icc hlo_lt_hi.le hcont_Icc ⟨hΦ_lo.le, hΦ_hi.le⟩
  have hκstar_pos : 0 < κstar := lt_of_lt_of_le hκ_lo hκstar_mem.1
  have hlt_neg : ∀ κ, 0 < κ → κ < κstar → S.Delta κ B < 0 := by
    intro κ hκ hlt
    have h1 : Φ0 κ < 0 := calc Φ0 κ < Φ0 κstar := hΦ0_strictMono hκ hκstar_pos hlt
      _ = 0 := hΦstar
    by_contra hge; push Not at hge; linarith [(hΦ_sign hκ).1.2 hge]
  have hgt_pos : ∀ κ, κstar < κ → 0 < S.Delta κ B := by
    intro κ hgt
    have hκ : 0 < κ := hκstar_pos.trans hgt
    have h1 : 0 < Φ0 κ := calc (0 : ℝ) = Φ0 κstar := hΦstar.symm
      _ < Φ0 κ := hΦ0_strictMono hκstar_pos hκ hgt
    have hge : 0 ≤ S.Delta κ B := (hΦ_sign hκ).1.1 h1.le
    rcases lt_or_eq_of_le hge with h | h
    · exact h
    · exfalso; linarith [(hΦ_sign hκ).2.2 h.symm]
  have hset_eq : {κ | 0 < κ ∧ S.Delta κ B < 0} = Ioo 0 κstar := by
    ext κ; constructor
    · rintro ⟨hκ, hneg⟩
      refine ⟨hκ, ?_⟩
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith [(hΦ_sign hκstar_pos).2.1 hΦstar]
      · linarith [hgt_pos κ hgt]
    · rintro ⟨hκ, hlt⟩; exact ⟨hκ, hlt_neg κ hκ hlt⟩
  have hκC_eq : S.kappaC B = κstar := by
    unfold Shear.kappaC
    rw [hset_eq, csSup_Ioo hκstar_pos]
  have hΔstar : S.Delta κstar B = 0 := (hΦ_sign hκstar_pos).2.1 hΦstar
  have hderiv_at_star := hasDerivAt_delta_at_zero hS hB hκstar_pos hΔstar
    ((hΦ0_eq hκstar_pos).symm.trans hΦstar)
  rw [hκC_eq]
  refine ⟨hκstar_pos, hΔstar, ?_, hderiv_at_star, hlt_neg, hgt_pos⟩
  intro κ hκ h0
  rcases lt_trichotomy κ κstar with hlt | rfl | hgt
  · exfalso; linarith [hlt_neg κ hκ hlt]
  · rfl
  · exfalso; linarith [hgt_pos κ hgt]

/-- Convert `S.IsCritical κ B z q Pv` into a normalized `BlockAlgebra.Crit` triple on `ShearL2 S`. -/
private lemma isCritical_to_crit (hS : GoodShear S c C) {κ B z : ℝ} {q Pv : ℝ → ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) (hcr : S.IsCritical κ B z q Pv) :
    BlockAlgebra.Crit (ipBilin S) (dBilin hS hκ hB) (kBilin hS hκ hB) (uVec hS)
      (z / (1 + B)) (√(1 + B) • hcr.q_L2.toLp q) (√(1 + B) • hcr.P_L2.toLp Pv) := by
  have h1B : 0 < 1 + B := by linarith
  have hs1B : 0 < √(1 + B) := sqrt_pos.2 h1B
  have hq_ae : ((hcr.q_L2.toLp q : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q :=
    MemLp.coeFn_toLp _
  have hP_ae : ((hcr.P_L2.toLp Pv : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pv :=
    MemLp.coeFn_toLp _
  have hu_ae : ((uVec hS : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.u :=
    MemLp.coeFn_toLp _
  refine
    { ζ_pos := div_pos hcr.z_pos h1B
      eqD := fun g => by
        simp only [map_smul, smul_eq_mul]
        rw [dBilin_eq_ip hS hκ hB, ipBilin_eq_ip hS]
        have h1 : S.ip g (S.opD κ B (hcr.q_L2.toLp q)) = S.ip g (fun y => -z * Pv y) :=
          ip_congr_ae hS EventuallyEq.rfl ((opD_congr_ae hS κ B hq_ae).trans hcr.eqD)
        have h2 : S.ip g (fun y => -z * Pv y) = -z * S.ip g (hcr.P_L2.toLp Pv) := by
          rw [ip_congr_ae hS EventuallyEq.rfl hP_ae, ip_eq_integral hS, ip_eq_integral hS]
          have : (fun y => g y * (-z * Pv y)) = fun y => (-z) * (g y * Pv y) := by ext y; ring
          rw [this, integral_const_mul]; ring
        rw [h1, h2]; ring
      eqK := fun g => by
        simp only [map_smul, smul_eq_mul]
        rw [kBilin_eq_ip hS hκ hB, ipBilin_eq_ip hS]
        have h1 : S.ip g (S.opK κ B (hcr.P_L2.toLp Pv)) = S.ip g (fun y => z * q y) :=
          ip_congr_ae hS EventuallyEq.rfl ((opK_congr_ae hS κ B hP_ae).trans hcr.eqK)
        have h2 : S.ip g (fun y => z * q y) = z * S.ip g (hcr.q_L2.toLp q) := by
          rw [ip_congr_ae hS EventuallyEq.rfl hq_ae, ip_eq_integral hS, ip_eq_integral hS]
          have : (fun y => g y * (z * q y)) = fun y => z * (g y * q y) := by ext y; ring
          rw [this, integral_const_mul]; ring
        rw [h1, h2]; ring
      norm := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [dBilin_eq_ip hS hκ hB]
        have h1 : S.ip (hcr.q_L2.toLp q) (S.opD κ B (hcr.q_L2.toLp q)) = S.ip q (S.opD κ B q) :=
          ip_congr_ae hS hq_ae (opD_congr_ae hS κ B hq_ae)
        rw [h1, hcr.norm]
        have : √(1 + B) * (√(1 + B) * (-1 / (1 + B))) = -((√(1 + B) * √(1 + B)) / (1 + B)) := by ring
        rw [this, mul_self_sqrt h1B.le, div_self h1B.ne']
      sign := by
        simp only [map_smul, smul_eq_mul]
        rw [ipBilin_eq_ip hS, ip_congr_ae hS hu_ae hq_ae]
        exact mul_pos hs1B hcr.sign }

/-- Lower bound on `vartheta κ B` whenever `mstar κ B ≤ M`. -/
private lemma vartheta_lower_of_mstar_le (hS : GoodShear S c C) (M : ℝ) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ κ B : ℝ, 0 < κ → 0 ≤ B → S.mstar κ B ≤ M → θ₀ ≤ vartheta κ B := by
  have hφ := normSqφ_pos hS
  set L := max (2 * π * M / S.P.normSqφ) 0
  refine ⟨exp (-2 * L), exp_pos _, fun κ B hκ hB hm => ?_⟩
  have hθ1 : exp (-2 * L) ≤ 1 := exp_le_one_iff.2 (by have : 0 ≤ L := le_max_right _ _; linarith)
  unfold vartheta
  refine le_min hθ1 ?_
  by_cases hB1 : 1 ≤ B
  · have : 0 ≤ κ ^ 2 * ell κ := by
      unfold ell; have : 0 ≤ max (log (1 / κ)) 0 := le_max_right _ _; positivity
    linarith
  · push Not at hB1
    have h1B : 0 < 1 + B := by linarith
    have hlog : log (1 / κ) ≤ L := by
      have hm' : S.P.normSqφ / (π * (1 + B)) * log (1 / κ) ≤ M :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hm
      have h1 : log (1 / κ) ≤ M * (π * (1 + B)) / S.P.normSqφ := by
        rw [le_div_iff₀ hφ]
        have h2 := mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ π * (1 + B))
        have h3 : S.P.normSqφ / (π * (1 + B)) * log (1 / κ) * (π * (1 + B)) =
            log (1 / κ) * S.P.normSqφ := by field_simp [pi_pos.ne', h1B.ne']
        linarith
      rcases le_or_gt M 0 with hM0 | hM0
      · have : M * (π * (1 + B)) / S.P.normSqφ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hM0 (by positivity)) hφ.le
        exact h1.trans (this.trans (le_max_right _ _))
      · have h2 : M * (π * (1 + B)) / S.P.normSqφ ≤ 2 * π * M / S.P.normSqφ := by
          apply div_le_div_of_nonneg_right _ hφ.le
          have hpi : π * (1 + B) ≤ π * 2 := by nlinarith [pi_pos]
          have : M * (π * (1 + B)) ≤ M * (π * 2) := mul_le_mul_of_nonneg_left hpi hM0.le
          linarith
        exact h1.trans (h2.trans (le_max_left _ _))
    have hκ_ge : exp (-L) ≤ κ := by
      have h1 : 1 / κ ≤ exp L := by
        rw [← exp_log (div_pos zero_lt_one hκ)]
        exact exp_le_exp.2 hlog
      rw [exp_neg]
      calc (exp L)⁻¹ ≤ (1 / κ)⁻¹ := inv_anti₀ (div_pos zero_lt_one hκ) h1
        _ = κ := by field_simp [hκ.ne']
    have hκ2 : exp (-2 * L) ≤ κ ^ 2 := by
      calc exp (-2 * L) = exp (-L) ^ 2 := by rw [← exp_natCast_mul]; congr 1; ring
        _ ≤ κ ^ 2 := pow_le_pow_left₀ (exp_pos _).le hκ_ge 2
    have hell : 1 ≤ ell κ := by unfold ell; linarith [le_max_right (log (1 / κ)) 0]
    nlinarith [sq_nonneg κ]

/-- `S.Delta κ B` is monotone increasing in `κ > 0`. -/
private lemma Delta_mono (hS : GoodShear S c C) {κ₁ κ₂ B : ℝ}
    (hκ₁ : 0 < κ₁) (hκ : κ₁ ≤ κ₂) (hB : 0 ≤ B) :
    S.Delta κ₁ B ≤ S.Delta κ₂ B := by
  have hκ₂ : 0 < κ₂ := lt_of_lt_of_le hκ₁ hκ
  have h1B : 0 < 1 + B := by linarith
  -- Nonemptiness of the Rayleigh set
  have hne : {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ₂ B e) / (1 + B)}.Nonempty :=
    ⟨S.ip S.u (S.opD κ₂ B S.u) / (1 + B), S.u, u_L2 hS, ip_u_u hS, rfl⟩
  -- Lower bound for the Rayleigh set at `κ₁`
  have hbdd : BddBelow {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ₁ B e) / (1 + B)} := by
    refine ⟨-(C + S.mstar κ₁ B), ?_⟩
    rintro a ⟨e, he, hee, rfl⟩
    have hblk := goodShear_blocks_form hS hκ₁ hB
    set ev : ShearL2 S := he.toLp e
    have he_ae : (ev : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e := MemLp.coeFn_toLp _
    have hd_ge := hblk.d_ge ev
    rw [dBilin_eq_ip hS hκ₁ hB, ipBilin_eq_ip hS,
      ip_congr_ae hS he_ae (opD_congr_ae hS κ₁ B he_ae),
      ip_congr_ae hS he_ae he_ae, hee, mul_one] at hd_ge
    exact hd_ge
  refine le_csInf hne ?_
  rintro a ⟨e, he, hee, rfl⟩
  have hmem : S.ip e (S.opD κ₁ B e) / (1 + B) ∈
      {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ₁ B e) / (1 + B)} :=
    ⟨e, he, hee, rfl⟩
  refine (csInf_le hbdd hmem).trans ?_
  apply div_le_div_of_nonneg_right _ h1B.le
  -- Show `S.ip e (S.opD κ₁ B e) ≤ S.ip e (S.opD κ₂ B e)` via `gkerRaw_ev_quad_anti`
  have hanti := gkerRaw_ev_quad_anti hκ₁ hκ (Eplus_lo_le_hi hS) (φ_mul_L2 hS he)
  have hb1 := hS.blocks κ₁ B hκ₁ hB
  have hb2 := hS.blocks κ₂ B hκ₂ hB
  have hkc1 := kernel_calculus (gker_measurable κ₁) (gker_integrable hκ₁) (gker_even κ₁) 1
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS he) (φ_mul_L2 hS he)
  have hkc2 := kernel_calculus (gker_measurable κ₂) (gker_integrable hκ₂) (gker_even κ₂) 1
    (Eplus_lo_le_hi hS) (φ_mul_L2 hS he) (φ_mul_L2 hS he)
  have hint_D : ∀ {κ : ℝ}, 0 < κ → S.L2 (S.opD κ B e) →
      IntervalIntegrable (fun y => e y * S.opD κ B e y) volume S.P.lo S.P.hi := fun _ hD =>
    intervalIntegrable_of_integrable_Eplus hS (he.integrable_mul hD)
  have hker1 : IntervalIntegrable
      (fun y => (S.P.φ y * e y) * S.Gev κ₁ (fun y' => S.P.φ y' * e y') y) volume S.P.lo S.P.hi := by
    simpa only [Shear.Gev, hS.hg, one_mul] using hkc1.2.1
  have hker2 : IntervalIntegrable
      (fun y => (S.P.φ y * e y) * S.Gev κ₂ (fun y' => S.P.φ y' * e y') y) volume S.P.lo S.P.hi := by
    simpa only [Shear.Gev, hS.hg, one_mul] using hkc2.2.1
  have hU_int : IntervalIntegrable (fun y => e y * (|S.UB B y| * e y)) volume S.P.lo S.P.hi := by
    refine ((hint_D hκ₁ (hb1.D_L2 e he)).add hker1).congr fun y _ => ?_
    simp only [Shear.opD]; ring
  have hsplit1 : (∫ y in S.P.lo..S.P.hi, e y * S.opD κ₁ B e y) =
      (∫ y in S.P.lo..S.P.hi, e y * (|S.UB B y| * e y)) -
      (∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) * S.Gev κ₁ (fun y' => S.P.φ y' * e y') y) := by
    rw [← intervalIntegral.integral_sub hU_int hker1]
    exact intervalIntegral.integral_congr fun y _ => by unfold Shear.opD; ring
  have hsplit2 : (∫ y in S.P.lo..S.P.hi, e y * S.opD κ₂ B e y) =
      (∫ y in S.P.lo..S.P.hi, e y * (|S.UB B y| * e y)) -
      (∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) * S.Gev κ₂ (fun y' => S.P.φ y' * e y') y) := by
    rw [← intervalIntegral.integral_sub hU_int hker2]
    exact intervalIntegral.integral_congr fun y _ => by unfold Shear.opD; ring
  have hGev_eq : ∀ κ : ℝ,
      (∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) * S.Gev κ (fun y' => S.P.φ y' * e y') y) =
      (2 * π)⁻¹ * ∫ y in S.P.lo..S.P.hi, (S.P.φ y * e y) * ∫ y' in S.P.lo..S.P.hi,
        ((∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * (y - y') ^ 2 / (4 * t)) / t) +
         (∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * (y + y') ^ 2 / (4 * t)) / t)) * (S.P.φ y' * e y') := by
    intro κ
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    unfold Shear.Gev
    rw [hS.hg]
    unfold gker
    have h1 : (fun y' => ((2 * π)⁻¹ * (∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * (y - y') ^ 2 / (4 * t)) / t) +
        (2 * π)⁻¹ * (∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * (y + y') ^ 2 / (4 * t)) / t)) * (S.P.φ y' * e y')) =
        fun y' => (2 * π)⁻¹ * (((∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * (y - y') ^ 2 / (4 * t)) / t) +
          (∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * (y + y') ^ 2 / (4 * t)) / t)) * (S.P.φ y' * e y')) := by
      ext y'; ring
    rw [h1, intervalIntegral.integral_const_mul]; ring
  unfold Shear.ip
  rw [hsplit1, hsplit2, hGev_eq κ₁, hGev_eq κ₂]
  have h2pi : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  nlinarith

/-- Uniqueness of the normalized growing direction. -/
theorem critical_unique (hS : GoodShear S c C) (κ B : ℝ) (hκ : 0 < κ) (hB : 0 ≤ B)
    {z z' : ℝ} {q q' Pv Pv' : ℝ → ℝ} (h : S.IsCritical κ B z q Pv)
    (h' : S.IsCritical κ B z' q' Pv') :
    z = z' ∧ (∀ᵐ y ∂(volume.restrict S.P.Eplus), q y = q' y) ∧
      ∀ᵐ y ∂(volume.restrict S.P.Eplus), Pv y = Pv' y := by
  have h1B : 0 < 1 + B := by linarith
  have hs1B : 0 < √(1 + B) := sqrt_pos.2 h1B
  have hblk := goodShear_blocks_form hS hκ hB
  have hc := isCritical_to_crit hS hκ hB h
  have hc' := isCritical_to_crit hS hκ hB h'
  obtain ⟨hζ, hq0, hP0⟩ := hblk.crit_unique hc hc'
  have hz : z = z' := by
    have := congrArg (· * (1 + B)) hζ
    rwa [div_mul_cancel₀ _ h1B.ne', div_mul_cancel₀ _ h1B.ne'] at this
  have hq_ae : ∀ᵐ y ∂(volume.restrict S.P.Eplus), q y = q' y := by
    change 2 * ⟪√(1 + B) • h'.q_L2.toLp q' - √(1 + B) • h.q_L2.toLp q,
      √(1 + B) • h'.q_L2.toLp q' - √(1 + B) • h.q_L2.toLp q⟫ = 0 at hq0
    rw [real_inner_self_eq_norm_sq] at hq0
    have hnorm0 : ‖√(1 + B) • h'.q_L2.toLp q' - √(1 + B) • h.q_L2.toLp q‖ = 0 := by nlinarith
    have heq : √(1 + B) • h'.q_L2.toLp q' = √(1 + B) • h.q_L2.toLp q :=
      sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    have heq' : h'.q_L2.toLp q' = h.q_L2.toLp q := smul_right_injective _ hs1B.ne' heq
    have h1 := (MemLp.coeFn_toLp h.q_L2).symm
    have h2 := MemLp.coeFn_toLp h'.q_L2
    rw [heq'] at h2
    exact h1.trans h2
  have hP_ae : ∀ᵐ y ∂(volume.restrict S.P.Eplus), Pv y = Pv' y := by
    change 2 * ⟪√(1 + B) • h'.P_L2.toLp Pv' - √(1 + B) • h.P_L2.toLp Pv,
      √(1 + B) • h'.P_L2.toLp Pv' - √(1 + B) • h.P_L2.toLp Pv⟫ = 0 at hP0
    rw [real_inner_self_eq_norm_sq] at hP0
    have hnorm0 : ‖√(1 + B) • h'.P_L2.toLp Pv' - √(1 + B) • h.P_L2.toLp Pv‖ = 0 := by nlinarith
    have heq : √(1 + B) • h'.P_L2.toLp Pv' = √(1 + B) • h.P_L2.toLp Pv :=
      sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    have heq' : h'.P_L2.toLp Pv' = h.P_L2.toLp Pv := smul_right_injective _ hs1B.ne' heq
    have h1 := (MemLp.coeFn_toLp h.P_L2).symm
    have h2 := MemLp.coeFn_toLp h'.P_L2
    rw [heq'] at h2
    exact h1.trans h2
  exact ⟨hz, hq_ae, hP_ae⟩

/-- REAL PROOF: `zOf` is the number `z` of any critical triple. -/
theorem zOf_eq (hS : GoodShear S c C) (κ B : ℝ) (hκ : 0 < κ) (hB : 0 ≤ B)
    {z : ℝ} {q Pv : ℝ → ℝ} (h : S.IsCritical κ B z q Pv) : S.zOf κ B = z := by
  have hex : ∃ z q Pv, S.IsCritical κ B z q Pv := ⟨z, q, Pv, h⟩
  unfold Shear.zOf
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨q', Pv', h'⟩ := hex.choose_spec
  exact (critical_unique hS κ B hκ hB h' h).1

/-- **Lemma `l:complement`, (e:complement)** (lines 1274–1307): throughout the region `Δ < 0`,
`⟨e, 𝒟 e⟩ ≍ 𝔟 ‖e‖²` for `e ⊥ P` and `⟨f, 𝒦 f⟩ ≍ 𝔟 ‖f‖²` for `f ⊥ q`. -/
theorem complement (hS : GoodShear S c C) :
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ (κ B z : ℝ) (q Pv : ℝ → ℝ), 0 < κ → 0 ≤ B →
      S.IsCritical κ B z q Pv →
      (∀ e, S.L2 e → S.ip e Pv = 0 →
        c' * (1 + B) * S.ip e e ≤ S.ip e (S.opD κ B e) ∧
        S.ip e (S.opD κ B e) ≤ C' * (1 + B) * S.ip e e) ∧
      (∀ f, S.L2 f → S.ip f q = 0 →
        c' * (1 + B) * S.ip f f ≤ S.ip f (S.opK κ B f) ∧
        S.ip f (S.opK κ B f) ≤ C' * (1 + B) * S.ip f f) := by
  have hCpos := C_pos_of_goodShear hS
  have hcpos := hS.c_pos
  obtain ⟨θ₀, hθ₀, hθ_low⟩ := vartheta_lower_of_mstar_le hS (BlockAlgebra.M0 c C)
  set c_K := c / (BlockAlgebra.Kq c C ^ 2 + 1)
  set c_D1 := c / (2 * (1 + C / (c * θ₀)))
  set c_D2 := c / 4
  set c' := min c_K (min c_D1 c_D2)
  have hc'_pos : 0 < c' := by
    refine lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨c', C, hc'_pos, fun κ B z q Pv hκ hB hcr => ?_⟩
  have h1B : 0 < 1 + B := by linarith
  have hblk := goodShear_blocks_form hS hκ hB
  have hc := isCritical_to_crit hS hκ hB hcr
  have hq_ae : ((hcr.q_L2.toLp q : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q :=
    MemLp.coeFn_toLp _
  have hP_ae : ((hcr.P_L2.toLp Pv : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pv :=
    MemLp.coeFn_toLp _
  constructor
  · intro e he heP
    set ev : ShearL2 S := he.toLp e
    have he_ae : (ev : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e := MemLp.coeFn_toLp _
    have hevP : ipBilin S ev (√(1 + B) • hcr.P_L2.toLp Pv) = 0 := by
      simp only [map_smul, smul_eq_mul]
      rw [ipBilin_eq_ip hS, ip_congr_ae hS he_ae hP_ae, heP, mul_zero]
    have hD_bounds : c' * ipBilin S ev ev ≤ dBilin hS hκ hB ev ev ∧
        dBilin hS hκ hB ev ev ≤ C * ipBilin S ev ev := by
      rcases le_or_gt (BlockAlgebra.M0 c C) (S.mstar κ B) with hm | hm
      · have ⟨hlo, hhi⟩ := hblk.complement_D_deep hc hm hevP
        refine ⟨le_trans ?_ hlo, hhi⟩
        exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (hblk.ip_nonneg ev)
      · have hϑ : θ₀ ≤ vartheta κ B := hθ_low κ B hκ hB hm.le
        have ⟨hlo, hhi⟩ := hblk.complement_D_of_theta hc hevP
        have hcD_le : c_D1 ≤ c / (2 * (1 + C / (c * vartheta κ B))) := by
          dsimp only [c_D1]
          apply div_le_div_of_nonneg_left hcpos.le (by have := vartheta_pos hκ hB; positivity)
          have h1 : C / (c * vartheta κ B) ≤ C / (c * θ₀) :=
            div_le_div_of_nonneg_left hCpos.le (by positivity) (mul_le_mul_of_nonneg_left hϑ hcpos.le)
          linarith
        refine ⟨le_trans ?_ hlo, hhi⟩
        exact mul_le_mul_of_nonneg_right (((min_le_right _ _).trans (min_le_left _ _)).trans hcD_le)
          (hblk.ip_nonneg ev)
    rw [ipBilin_eq_ip hS, dBilin_eq_ip hS hκ hB,
      ip_congr_ae hS he_ae he_ae, ip_congr_ae hS he_ae (opD_congr_ae hS κ B he_ae)] at hD_bounds
    constructor
    · have := (le_div_iff₀ h1B).1 hD_bounds.1; linarith
    · have := (div_le_iff₀ h1B).1 hD_bounds.2; linarith
  · intro f hf hfq
    set fv : ShearL2 S := hf.toLp f
    have hf_ae : (fv : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] f := MemLp.coeFn_toLp _
    have hfvq : ipBilin S fv (√(1 + B) • hcr.q_L2.toLp q) = 0 := by
      simp only [map_smul, smul_eq_mul]
      rw [ipBilin_eq_ip hS, ip_congr_ae hS hf_ae hq_ae, hfq, mul_zero]
    have ⟨hlo, hhi⟩ := hblk.complement_K hc hfvq
    have hK_lo : c' * ipBilin S fv fv ≤ kBilin hS hκ hB fv fv :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hblk.ip_nonneg fv)) hlo
    rw [ipBilin_eq_ip hS, kBilin_eq_ip hS hκ hB,
      ip_congr_ae hS hf_ae hf_ae, ip_congr_ae hS hf_ae (opK_congr_ae hS κ B hf_ae)] at hK_lo hhi
    constructor
    · have := (le_div_iff₀ h1B).1 hK_lo; linarith
    · have := (div_le_iff₀ h1B).1 hhi; linarith

/-- **Lemma `l:complement`, (e:nearcrit)**: for bounded `m_*`,
`z ≍ 𝔟 √|Δ|`, `‖q‖ ≍ (𝔟|Δ|)^{-1/2}`, `‖P‖ ≍ 𝔟^{-1/2}`, with constants depending on the bound.
The norms are stated squared. -/
theorem nearcrit (hS : GoodShear S c C) (M : ℝ) :
    ∃ c' C' : ℝ, 0 < c' ∧ ∀ (κ B z : ℝ) (q Pv : ℝ → ℝ), 0 < κ → 0 ≤ B →
      S.IsCritical κ B z q Pv → S.mstar κ B ≤ M →
      (c' * (1 + B) * √|S.Delta κ B| ≤ z ∧ z ≤ C' * (1 + B) * √|S.Delta κ B|) ∧
      (c' / ((1 + B) * |S.Delta κ B|) ≤ S.ip q q ∧
        S.ip q q ≤ C' / ((1 + B) * |S.Delta κ B|)) ∧
      (c' / (1 + B) ≤ S.ip Pv Pv ∧ S.ip Pv Pv ≤ C' / (1 + B)) := by
  have hcpos := hS.c_pos
  have hCpos := C_pos_of_goodShear hS
  obtain ⟨θ₀, hθ₀, hθ_low⟩ := vartheta_lower_of_mstar_le hS M
  set c' := min (√(c * θ₀)) (min 1 (1 / C))
  set C' := max (√C) (max (C / (c * θ₀)) (1 / (c * θ₀)))
  have hc'_pos : 0 < c' := lt_min (by positivity) (lt_min zero_lt_one (by positivity))
  refine ⟨c', C', hc'_pos, fun κ B z q Pv hκ hB hcr hm => ?_⟩
  have h1B : 0 < 1 + B := by linarith
  have hϑ : θ₀ ≤ vartheta κ B := hθ_low κ B hκ hB hm
  have hϑpos : 0 < vartheta κ B := lt_of_lt_of_le hθ₀ hϑ
  have hblk := goodShear_blocks_form hS hκ hB
  have hc := isCritical_to_crit hS hκ hB hcr
  set qv : ShearL2 S := √(1 + B) • hcr.q_L2.toLp q
  set Pv_v : ShearL2 S := √(1 + B) • hcr.P_L2.toLp Pv
  have hq_ae : ((hcr.q_L2.toLp q : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q :=
    MemLp.coeFn_toLp _
  have hP_ae : ((hcr.P_L2.toLp Pv : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pv :=
    MemLp.coeFn_toLp _
  have hip_q : ipBilin S qv qv = (1 + B) * S.ip q q := by
    simp only [qv, map_smul, LinearMap.smul_apply, smul_eq_mul, ipBilin_eq_ip hS]
    rw [ip_congr_ae hS hq_ae hq_ae]
    have : √(1 + B) * (√(1 + B) * S.ip q q) = (√(1 + B) * √(1 + B)) * S.ip q q := by ring
    rw [this, mul_self_sqrt h1B.le]
  have hip_P : ipBilin S Pv_v Pv_v = (1 + B) * S.ip Pv Pv := by
    simp only [Pv_v, map_smul, LinearMap.smul_apply, smul_eq_mul, ipBilin_eq_ip hS]
    rw [ip_congr_ae hS hP_ae hP_ae]
    have : √(1 + B) * (√(1 + B) * S.ip Pv Pv) = (√(1 + B) * √(1 + B)) * S.ip Pv Pv := by ring
    rw [this, mul_self_sqrt h1B.le]
  -- Verify `hΔ_le : S.Delta κ B ≤ -1 / ipBilin S qv qv` and `hΔ_ge : -((z/(1+B))² * ipBilin S Pv_v Pv_v) ≤ S.Delta κ B`
  have hqq_pos : 0 < ipBilin S qv qv := hblk.ip_q_q_pos hc
  have hSqq_pos : 0 < S.ip q q := by rw [hip_q] at hqq_pos; exact pos_of_mul_pos_right hqq_pos h1B.le
  have hbdd : BddBelow {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)} := by
    refine ⟨-(C + S.mstar κ B), ?_⟩
    rintro a ⟨e, he, hee, rfl⟩
    set ev : ShearL2 S := he.toLp e
    have he_ae : (ev : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e := MemLp.coeFn_toLp _
    have hd_ge := hblk.d_ge ev
    rw [dBilin_eq_ip hS hκ hB, ipBilin_eq_ip hS,
      ip_congr_ae hS he_ae (opD_congr_ae hS κ B he_ae),
      ip_congr_ae hS he_ae he_ae, hee, mul_one] at hd_ge
    exact hd_ge
  have hΔ_le : S.Delta κ B ≤ -1 / ipBilin S qv qv := by
    set e : ℝ → ℝ := fun y => (1 / √(S.ip q q)) * q y
    have he_L2 : S.L2 e := hcr.q_L2.const_mul _
    have hee : S.ip e e = 1 := by
      rw [ip_eq_integral hS]
      have h1 : (fun y => e y * e y) = fun y => (1 / S.ip q q) * (q y * q y) := by
        ext y; dsimp only [e]; rw [mul_mul_mul_comm, ← sq, one_div, inv_pow, sq_sqrt hSqq_pos.le, one_div]
      rw [h1, integral_const_mul, ← mul_assoc, mul_comm 2, mul_assoc, ← ip_eq_integral hS]
      field_simp [hSqq_pos.ne']
    have heDe : S.ip e (S.opD κ B e) / (1 + B) = -1 / ipBilin S qv qv := by
      have hsm : S.opD κ B e = fun y => (1 / √(S.ip q q)) * S.opD κ B q y :=
        funext (opD_smul S κ B _ q)
      rw [hsm, ip_eq_integral hS]
      have h1 : (fun y => e y * ((1 / √(S.ip q q)) * S.opD κ B q y)) =
          fun y => (1 / S.ip q q) * (q y * S.opD κ B q y) := by
        ext y; dsimp only [e]
        have hsq : (1 / √(S.ip q q)) * (1 / √(S.ip q q)) = 1 / S.ip q q := by
          rw [← sq, one_div, inv_pow, sq_sqrt hSqq_pos.le, one_div]
        calc 1 / √(S.ip q q) * q y * (1 / √(S.ip q q) * S.opD κ B q y)
            = ((1 / √(S.ip q q)) * (1 / √(S.ip q q))) * (q y * S.opD κ B q y) := by ring
          _ = 1 / S.ip q q * (q y * S.opD κ B q y) := by rw [hsq]
      rw [h1, integral_const_mul, ← mul_assoc, mul_comm 2, mul_assoc, ← ip_eq_integral hS,
        hcr.norm, hip_q]
      field_simp [h1B.ne', hSqq_pos.ne']
    have hmem : -1 / ipBilin S qv qv ∈
        {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)} :=
      ⟨e, he_L2, hee, heDe.symm⟩
    exact csInf_le hbdd hmem
  have hΔ_ge : -((z / (1 + B)) ^ 2 * ipBilin S Pv_v Pv_v) ≤ S.Delta κ B := by
    have hne : {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)}.Nonempty :=
      ⟨S.ip S.u (S.opD κ B S.u) / (1 + B), S.u, u_L2 hS, ip_u_u hS, rfl⟩
    refine le_csInf hne ?_
    rintro a ⟨e, he, hee, rfl⟩
    set ev : ShearL2 S := he.toLp e
    have he_ae : (ev : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e := MemLp.coeFn_toLp _
    have hlow := hblk.d_lower_of_crit hc ev
    rw [dBilin_eq_ip hS hκ hB, ipBilin_eq_ip hS ev ev,
      ip_congr_ae hS he_ae (opD_congr_ae hS κ B he_ae),
      ip_congr_ae hS he_ae he_ae, hee, mul_one] at hlow
    exact hlow
  have ⟨⟨hζ_lo, hζ_hi⟩, ⟨hq_lo, hq_hi⟩, ⟨hP_lo, hP_hi⟩⟩ := hblk.nearcrit_bounds hc hΔ_le hΔ_ge
  rw [hip_q] at hq_lo hq_hi
  rw [hip_P] at hP_lo hP_hi
  have hΔ_neg : S.Delta κ B < 0 := lt_of_le_of_lt hΔ_le (by rw [neg_div]; exact neg_lt_zero.2 (by positivity))
  have habsΔ : 0 < |S.Delta κ B| := abs_pos.2 hΔ_neg.ne
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : c' ≤ √(c * vartheta κ B) :=
      (min_le_left _ _).trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hϑ hcpos.le))
    have h2 : c' * √|S.Delta κ B| ≤ z / (1 + B) :=
      le_trans (mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)) hζ_lo
    have := (le_div_iff₀ h1B).1 h2; linarith
  · have h1 : √C ≤ C' := le_max_left _ _
    have h2 : z / (1 + B) ≤ C' * √|S.Delta κ B| :=
      hζ_hi.trans (mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _))
    have := (div_le_iff₀ h1B).1 h2; linarith
  · have hc'1 : c' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_le_iff₀ (mul_pos h1B habsΔ)]
    have h1 := (div_le_iff₀ habsΔ).1 hq_lo
    nlinarith
  · have hC'1 : C / (c * vartheta κ B) ≤ C' :=
      (div_le_div_of_nonneg_left hCpos.le (by positivity) (mul_le_mul_of_nonneg_left hϑ hcpos.le)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    rw [le_div_iff₀ (mul_pos h1B habsΔ)]
    have h1 := (le_div_iff₀ habsΔ).1 hq_hi
    nlinarith
  · have hc'2 : c' ≤ 1 / C := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_le_iff₀ h1B]
    linarith
  · have hC'2 : 1 / (c * vartheta κ B) ≤ C' :=
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (mul_le_mul_of_nonneg_left hϑ hcpos.le)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    rw [le_div_iff₀ h1B]
    linarith

/-- **Lemma `l:complement`, (e:deep)**: for `m_*` larger than a fixed constant,
`z ≍ 𝔟 √(m_* ϑ)`, `‖q‖ ≍ (𝔟 m_*)^{-1/2}`, `‖P‖ ≍ (𝔟 ϑ)^{-1/2}`. The norms are stated squared. -/
theorem deep (hS : GoodShear S c C) :
    ∃ M₀ c' C' : ℝ, 0 < c' ∧ ∀ (κ B z : ℝ) (q Pv : ℝ → ℝ), 0 < κ → 0 ≤ B →
      S.IsCritical κ B z q Pv → M₀ ≤ S.mstar κ B →
      (c' * (1 + B) * √(S.mstar κ B * vartheta κ B) ≤ z ∧
        z ≤ C' * (1 + B) * √(S.mstar κ B * vartheta κ B)) ∧
      (c' / ((1 + B) * S.mstar κ B) ≤ S.ip q q ∧
        S.ip q q ≤ C' / ((1 + B) * S.mstar κ B)) ∧
      (c' / ((1 + B) * vartheta κ B) ≤ S.ip Pv Pv ∧
        S.ip Pv Pv ≤ C' / ((1 + B) * vartheta κ B)) := by
  have hcpos := hS.c_pos
  have hCpos := C_pos_of_goodShear hS
  set c' := min (√(c / 4)) (min (2 / 3) (1 / (3 * (C + c / 2))))
  set C' := max (√(3 * (C + c / 2) / 2)) (max (2 * (1 + BlockAlgebra.Kq c C ^ 2)) (12 / c))
  have hc'_pos : 0 < c' := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  refine ⟨BlockAlgebra.M0 c C, c', C', hc'_pos, fun κ B z q Pv hκ hB hcr hm => ?_⟩
  have h1B : 0 < 1 + B := by linarith
  have hϑpos : 0 < vartheta κ B := vartheta_pos hκ hB
  have hm_pos : 0 < S.mstar κ B :=
    lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ((le_max_left _ _).trans hm))
  have hblk := goodShear_blocks_form hS hκ hB
  have hc := isCritical_to_crit hS hκ hB hcr
  have ⟨⟨hζ_lo, hζ_hi⟩, ⟨hq_lo, hq_hi⟩, ⟨hP_lo, hP_hi⟩⟩ := hblk.deep_bounds hc hm
  have hq_ae : ((hcr.q_L2.toLp q : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q :=
    MemLp.coeFn_toLp _
  have hP_ae : ((hcr.P_L2.toLp Pv : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pv :=
    MemLp.coeFn_toLp _
  have hip_q : ipBilin S (√(1 + B) • hcr.q_L2.toLp q) (√(1 + B) • hcr.q_L2.toLp q) =
      (1 + B) * S.ip q q := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ipBilin_eq_ip hS]
    rw [ip_congr_ae hS hq_ae hq_ae]
    have : √(1 + B) * (√(1 + B) * S.ip q q) = (√(1 + B) * √(1 + B)) * S.ip q q := by ring
    rw [this, mul_self_sqrt h1B.le]
  have hip_P : ipBilin S (√(1 + B) • hcr.P_L2.toLp Pv) (√(1 + B) • hcr.P_L2.toLp Pv) =
      (1 + B) * S.ip Pv Pv := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ipBilin_eq_ip hS]
    rw [ip_congr_ae hS hP_ae hP_ae]
    have : √(1 + B) * (√(1 + B) * S.ip Pv Pv) = (√(1 + B) * √(1 + B)) * S.ip Pv Pv := by ring
    rw [this, mul_self_sqrt h1B.le]
  rw [hip_q] at hq_lo hq_hi
  rw [hip_P] at hP_lo hP_hi
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 : c' * √(S.mstar κ B * vartheta κ B) ≤ z / (1 + B) :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sqrt_nonneg _)) hζ_lo
    have := (le_div_iff₀ h1B).1 h1; linarith
  · have h1 : z / (1 + B) ≤ C' * √(S.mstar κ B * vartheta κ B) :=
      hζ_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
    have := (div_le_iff₀ h1B).1 h1; linarith
  · have hc'1 : c' ≤ 2 / 3 := (min_le_right _ _).trans (min_le_left _ _)
    rw [div_le_iff₀ (mul_pos h1B hm_pos)]
    have h1 := (div_le_iff₀ (by positivity : 0 < 3 * S.mstar κ B)).1 hq_lo
    nlinarith
  · have hC'1 : 2 * (1 + BlockAlgebra.Kq c C ^ 2) ≤ C' :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [le_div_iff₀ (mul_pos h1B hm_pos)]
    have h1 := (le_div_iff₀ hm_pos).1 hq_hi
    nlinarith
  · have hc'2 : c' ≤ 1 / (3 * (C + c / 2)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [div_le_iff₀ (mul_pos h1B hϑpos)]
    have h1 := (div_le_iff₀ (by positivity : 0 < 3 * (C + c / 2) * vartheta κ B)).1 hP_lo
    have h2 : c' * (3 * (C + c / 2)) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : 0 < 3 * (C + c / 2))).1 hc'2
      linarith
    have h3 : 1 ≤ 3 * (C + c / 2) * (S.ip Pv Pv * ((1 + B) * vartheta κ B)) := by linarith
    have h4 : c' * (3 * (C + c / 2)) ≤ 3 * (C + c / 2) * (S.ip Pv Pv * ((1 + B) * vartheta κ B)) :=
      h2.trans h3
    nlinarith [show 0 < 3 * (C + c / 2) by positivity]
  · have hC'2 : 12 / c ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
    rw [le_div_iff₀ (mul_pos h1B hϑpos)]
    have h1 := (le_div_iff₀ (mul_pos hcpos hϑpos)).1 hP_hi
    have h2 : 12 ≤ C' * c := (div_le_iff₀ hcpos).1 hC'2
    nlinarith

/-! ### Bounds for the evolution with constant parameters, Corollary `c:frozen` -/

private lemma isPairSol_to_weak (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    {e f : ℝ → ℝ → ℝ} (hsol : S.IsPairSol κ B e f) :
    PairEvolution.WeakPairSol κ (opD_clm hS hκ hB) (opK_clm hS hκ hB)
      (fun t => (hsol.1 t).1.toLp (e t)) (fun t => (hsol.1 t).2.toLp (f t)) := by
  intro g t
  have he_ae : ∀ τ, (((hsol.1 τ).1.toLp (e τ) : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e τ :=
    fun τ => MemLp.coeFn_toLp _
  have hf_ae : ∀ τ, (((hsol.1 τ).2.toLp (f τ) : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] f τ :=
    fun τ => MemLp.coeFn_toLp _
  constructor
  · have h1 := (hsol.2 g (Lp.memLp g) t).1.const_mul (1 / 2 : ℝ)
    have hfun : (fun τ => ⟪g, (hsol.1 τ).1.toLp (e τ)⟫) = fun τ => (1 / 2 : ℝ) * S.ip g (e τ) := by
      ext τ
      rw [← ip_congr_ae hS EventuallyEq.rfl (he_ae τ), ip_eq_two_inner hS]
      ring
    have hval : (1 / 2 : ℝ) * (κ * S.ip g (S.opK κ B (f t))) =
        κ * ⟪g, opK_clm hS hκ hB ((hsol.1 t).2.toLp (f t))⟫ := by
      have hK1 : S.ip g (S.opK κ B (f t)) = S.ip g (opK_clm hS hκ hB ((hsol.1 t).2.toLp (f t))) := by
        refine ip_congr_ae hS EventuallyEq.rfl ?_
        exact (opK_congr_ae hS κ B (hf_ae t).symm).trans (opK_clm_coeFn hS hκ hB _).symm
      rw [hK1, ip_eq_two_inner hS]
      ring
    rw [hfun, ← hval]
    exact h1
  · have h1 := (hsol.2 g (Lp.memLp g) t).2.const_mul (1 / 2 : ℝ)
    have hfun : (fun τ => ⟪g, (hsol.1 τ).2.toLp (f τ)⟫) = fun τ => (1 / 2 : ℝ) * S.ip g (f τ) := by
      ext τ
      rw [← ip_congr_ae hS EventuallyEq.rfl (hf_ae τ), ip_eq_two_inner hS]
      ring
    have hval : (1 / 2 : ℝ) * -(κ * S.ip g (S.opD κ B (e t))) =
        -(κ * ⟪g, opD_clm hS hκ hB ((hsol.1 t).1.toLp (e t))⟫) := by
      have hD1 : S.ip g (S.opD κ B (e t)) = S.ip g (opD_clm hS hκ hB ((hsol.1 t).1.toLp (e t))) := by
        refine ip_congr_ae hS EventuallyEq.rfl ?_
        exact (opD_congr_ae hS κ B (he_ae t).symm).trans (opD_clm_coeFn hS hκ hB _).symm
      rw [hD1, ip_eq_two_inner hS]
      ring
    rw [hfun, ← hval]
    exact h1

private lemma pairNorm_eq_sqrt2_pnorm (hS : GoodShear S c C) {e f : ℝ → ℝ}
    (he : S.L2 e) (hf : S.L2 f) :
    S.pairNorm e f = √2 * PairEvolution.pnorm (he.toLp e) (hf.toLp f) := by
  unfold Shear.pairNorm PairEvolution.pnorm
  have h1 : S.ip e e = 2 * ‖he.toLp e‖ ^ 2 := by
    rw [← ip_self_eq_two_norm_sq hS]
    exact ip_congr_ae hS (MemLp.coeFn_toLp he).symm (MemLp.coeFn_toLp he).symm
  have h2 : S.ip f f = 2 * ‖hf.toLp f‖ ^ 2 := by
    rw [← ip_self_eq_two_norm_sq hS]
    exact ip_congr_ae hS (MemLp.coeFn_toLp hf).symm (MemLp.coeFn_toLp hf).symm
  rw [h1, h2, ← mul_add, sqrt_mul (by norm_num)]

private lemma opD_clm_crit_eq (hS : GoodShear S c C) {κ B z : ℝ} {q Pv : ℝ → ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) (hcr : S.IsCritical κ B z q Pv) :
    opD_clm hS hκ hB (hcr.q_L2.toLp q) = -z • hcr.P_L2.toLp Pv := by
  apply Lp.ext
  calc ((opD_clm hS hκ hB (hcr.q_L2.toLp q) : ShearL2 S) : ℝ → ℝ)
      =ᵐ[volume.restrict S.P.Eplus] S.opD κ B (hcr.q_L2.toLp q) := opD_clm_coeFn hS hκ hB _
    _ =ᵐ[volume.restrict S.P.Eplus] S.opD κ B q := opD_congr_ae hS κ B (MemLp.coeFn_toLp _)
    _ =ᵐ[volume.restrict S.P.Eplus] fun y => -z * Pv y := hcr.eqD
    _ =ᵐ[volume.restrict S.P.Eplus] fun y => -z * (hcr.P_L2.toLp Pv : ShearL2 S) y :=
        (MemLp.coeFn_toLp hcr.P_L2).symm.mono fun t ht => by dsimp only; rw [ht]
    _ =ᵐ[volume.restrict S.P.Eplus] _ := (Lp.coeFn_smul (-z) _).symm

private lemma opK_clm_crit_eq (hS : GoodShear S c C) {κ B z : ℝ} {q Pv : ℝ → ℝ}
    (hκ : 0 < κ) (hB : 0 ≤ B) (hcr : S.IsCritical κ B z q Pv) :
    opK_clm hS hκ hB (hcr.P_L2.toLp Pv) = z • hcr.q_L2.toLp q := by
  apply Lp.ext
  calc ((opK_clm hS hκ hB (hcr.P_L2.toLp Pv) : ShearL2 S) : ℝ → ℝ)
      =ᵐ[volume.restrict S.P.Eplus] S.opK κ B (hcr.P_L2.toLp Pv) := opK_clm_coeFn hS hκ hB _
    _ =ᵐ[volume.restrict S.P.Eplus] S.opK κ B Pv := opK_congr_ae hS κ B (MemLp.coeFn_toLp _)
    _ =ᵐ[volume.restrict S.P.Eplus] fun y => z * q y := hcr.eqK
    _ =ᵐ[volume.restrict S.P.Eplus] fun y => z * (hcr.q_L2.toLp q : ShearL2 S) y :=
        (MemLp.coeFn_toLp hcr.q_L2).symm.mono fun t ht => by dsimp only; rw [ht]
    _ =ᵐ[volume.restrict S.P.Eplus] _ := (Lp.coeFn_smul z _).symm

private lemma inner_opD_ge_Delta (hS : GoodShear S c C) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (x : ShearL2 S) : (1 + B) * S.Delta κ B * ‖x‖ ^ 2 ≤ ⟪x, opD_clm hS hκ hB x⟫ := by
  have h1B : 0 < 1 + B := by linarith
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.1 hx
    simp [hx0]
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hblk := goodShear_blocks_form hS hκ hB
    have hbdd : BddBelow {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ B e) / (1 + B)} := by
      refine ⟨-(C + S.mstar κ B), ?_⟩
      rintro a ⟨e, he, hee, rfl⟩
      set ev : ShearL2 S := he.toLp e
      have he_ae : (ev : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e := MemLp.coeFn_toLp _
      have hd_ge := hblk.d_ge ev
      rw [dBilin_eq_ip hS hκ hB, ipBilin_eq_ip hS,
        ip_congr_ae hS he_ae (opD_congr_ae hS κ B he_ae),
        ip_congr_ae hS he_ae he_ae, hee, mul_one] at hd_ge
      exact hd_ge
    set s : ℝ := 1 / (√2 * ‖x‖)
    have hs : 0 < s := by positivity
    set e : ℝ → ℝ := fun y => s * x y
    have he_L2 : S.L2 e := (Lp.memLp x).const_mul s
    have hee : S.ip e e = 1 := by
      rw [ip_eq_integral hS]
      have h1 : (fun y => e y * e y) = fun y => s ^ 2 * (x y * x y) := by
        ext y; dsimp only [e]; ring
      rw [h1, integral_const_mul, ← mul_assoc, mul_comm 2, mul_assoc, ← ip_eq_integral hS,
        ip_self_eq_two_norm_sq hS]
      dsimp only [s]
      rw [div_pow, one_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hxpos.ne']
    have hDe : S.ip e (S.opD κ B e) = s ^ 2 * (2 * ⟪x, opD_clm hS hκ hB x⟫) := by
      have hsm : S.opD κ B e = fun y => s * S.opD κ B x y := funext (opD_smul S κ B s x)
      rw [hsm, ip_eq_integral hS]
      have h1 : (fun y => e y * (s * S.opD κ B x y)) = fun y => s ^ 2 * (x y * S.opD κ B x y) := by
        ext y; dsimp only [e]; ring
      rw [h1, integral_const_mul, ← mul_assoc, mul_comm 2, mul_assoc, ← ip_eq_integral hS,
        ← ip_congr_ae hS EventuallyEq.rfl (opD_clm_coeFn hS hκ hB x), ip_eq_two_inner hS]
    have hle : S.Delta κ B ≤ S.ip e (S.opD κ B e) / (1 + B) :=
      csInf_le hbdd ⟨e, he_L2, hee, rfl⟩
    rw [hDe] at hle
    have hmul := (le_div_iff₀ h1B).1 hle
    have hs2 : s ^ 2 * 2 = 1 / ‖x‖ ^ 2 := by
      dsimp only [s]
      rw [div_pow, one_pow, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp [hxpos.ne']
    have h2 : S.Delta κ B * (1 + B) ≤ ⟪x, opD_clm hS hκ hB x⟫ / ‖x‖ ^ 2 := by
      have : s ^ 2 * (2 * ⟪x, opD_clm hS hκ hB x⟫) = (s ^ 2 * 2) * ⟪x, opD_clm hS hκ hB x⟫ := by ring
      rw [this, hs2, one_div_mul_eq_div] at hmul
      exact hmul
    have h3 := (le_div_iff₀ (sq_pos_of_pos hxpos)).1 h2
    linarith

private lemma min_le_two_div (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ x : ℝ, x ≤ a → (0 < b → x ≤ 1 / b) → x ≤ 2 * (a / (1 + a * b)) := by
  intro x hxa hxb
  have hden : 0 < 1 + a * b := by positivity
  by_cases hab : a * b ≤ 1
  · have h1 : a ≤ 2 * (a / (1 + a * b)) := by
      rw [mul_div_assoc', le_div_iff₀ hden]
      nlinarith
    exact hxa.trans h1
  · push Not at hab
    have hbpos : 0 < b := by
      by_contra hle; push Not at hle
      have : b = 0 := le_antisymm hle hb
      rw [this, mul_zero] at hab; linarith
    have h1 : 1 / b ≤ 2 * (a / (1 + a * b)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hbpos hden]
      nlinarith
    exact (hxb hbpos).trans h1

/-- **Corollary `c:frozen`, last paragraph**: wherever `σ > 0` the joint projection
`𝒫₊ + 𝒫₋` and the complementary evolution are uniformly bounded. -/
theorem frozen_complement (hS : GoodShear S c C) :
    ∃ C' : ℝ, ∀ (κ z : ℝ) (q Pv : ℝ → ℝ), 0 < κ → S.IsCritical κ 0 z q Pv →
      z * √(S.ip q q) * √(S.ip Pv Pv) ≤ C' ∧
      ∀ e f, S.IsPairSol κ 0 e f → S.ip (e 0) Pv = 0 → S.ip (f 0) q = 0 →
        ∀ t, S.pairNorm (e t) (f t) ≤ C' * S.pairNorm (e 0) (f 0) := by
  have hcpos := hS.c_pos
  have hCpos := C_pos_of_goodShear hS
  obtain ⟨c₁, C₁, hc₁, hcomp⟩ := complement hS
  obtain ⟨θ₀, hθ₀, hθ_low⟩ := vartheta_lower_of_mstar_le hS (BlockAlgebra.M0 c C)
  set C₁' := max C₁ 0
  have hC₁'_nn : 0 ≤ C₁' := le_max_right _ _
  set Mprod := max (√(C / (c * θ₀)))
    (√(36 * (C + c / 2) * (1 + BlockAlgebra.Kq c C ^ 2) / c))
  refine ⟨max Mprod (√(C₁' / c₁)), fun κ z q Pv hκ hcr => ?_⟩
  have hblk := goodShear_blocks_form hS hκ le_rfl
  have hc := isCritical_to_crit hS hκ le_rfl hcr
  have hq_ae : ((hcr.q_L2.toLp q : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q :=
    MemLp.coeFn_toLp _
  have hP_ae : ((hcr.P_L2.toLp Pv : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pv :=
    MemLp.coeFn_toLp _
  have hip_q : ipBilin S (√(1 + 0) • hcr.q_L2.toLp q) (√(1 + 0) • hcr.q_L2.toLp q) = S.ip q q := by
    simp only [add_zero, sqrt_one, one_smul, ipBilin_eq_ip hS]
    exact ip_congr_ae hS hq_ae hq_ae
  have hip_P : ipBilin S (√(1 + 0) • hcr.P_L2.toLp Pv) (√(1 + 0) • hcr.P_L2.toLp Pv) = S.ip Pv Pv := by
    simp only [add_zero, sqrt_one, one_smul, ipBilin_eq_ip hS]
    exact ip_congr_ae hS hP_ae hP_ae
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    have hprod_le : z * √(S.ip q q) * √(S.ip Pv Pv) ≤ Mprod := by
      rcases le_or_gt (BlockAlgebra.M0 c C) (S.mstar κ 0) with hm | hm
      · have h1 := hblk.prod_bound_deep hc hm
        rw [hip_q, hip_P, add_zero, div_one] at h1
        exact h1.trans (le_max_right _ _)
      · have hϑ : θ₀ ≤ vartheta κ 0 := hθ_low κ 0 hκ le_rfl hm.le
        have h1 := hblk.prod_bound_of_theta hc
        rw [hip_q, hip_P, add_zero, div_one] at h1
        have h2 : √(C / (c * vartheta κ 0)) ≤ √(C / (c * θ₀)) :=
          sqrt_le_sqrt (div_le_div_of_nonneg_left hCpos.le (by positivity)
            (mul_le_mul_of_nonneg_left hϑ hcpos.le))
        exact (h1.trans h2).trans (le_max_left _ _)
    exact hprod_le
  · intro e f hsol he0 hf0 t
    have hweak := isPairSol_to_weak hS hκ le_rfl hsol
    have hD_sym := opD_clm_symm hS hκ le_rfl
    have hK_sym := opK_clm_symm hS hκ le_rfl
    have hDq := opD_clm_crit_eq hS hκ le_rfl hcr
    have hKP := opK_clm_crit_eq hS hκ le_rfl hcr
    have ⟨hcompD0, hcompK0⟩ := hcomp κ 0 z q Pv hκ le_rfl hcr
    have hcompD : ∀ x : ShearL2 S, ⟪x, hcr.P_L2.toLp Pv⟫ = 0 →
        c₁ * ‖x‖ ^ 2 ≤ ⟪x, opD_clm hS hκ le_rfl x⟫ ∧
        ⟪x, opD_clm hS hκ le_rfl x⟫ ≤ C₁' * ‖x‖ ^ 2 := by
      intro x hx
      have hxP : S.ip x Pv = 0 := by
        rw [← ip_congr_ae hS EventuallyEq.rfl hP_ae, ip_eq_two_inner hS, hx, mul_zero]
      have ⟨hlo, hhi⟩ := hcompD0 x (Lp.memLp x) hxP
      simp only [add_zero, mul_one] at hlo hhi
      rw [ip_self_eq_two_norm_sq hS,
        ← ip_congr_ae hS EventuallyEq.rfl (opD_clm_coeFn hS hκ le_rfl x),
        ip_eq_two_inner hS] at hlo hhi
      have hC1le : C₁ ≤ C₁' := le_max_left _ _
      exact ⟨by linarith, by nlinarith [sq_nonneg ‖x‖]⟩
    have hcompK : ∀ y : ShearL2 S, ⟪y, hcr.q_L2.toLp q⟫ = 0 →
        c₁ * ‖y‖ ^ 2 ≤ ⟪y, opK_clm hS hκ le_rfl y⟫ ∧
        ⟪y, opK_clm hS hκ le_rfl y⟫ ≤ C₁' * ‖y‖ ^ 2 := by
      intro y hy
      have hyq : S.ip y q = 0 := by
        rw [← ip_congr_ae hS EventuallyEq.rfl hq_ae, ip_eq_two_inner hS, hy, mul_zero]
      have ⟨hlo, hhi⟩ := hcompK0 y (Lp.memLp y) hyq
      simp only [add_zero, mul_one] at hlo hhi
      rw [ip_self_eq_two_norm_sq hS,
        ← ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ le_rfl y),
        ip_eq_two_inner hS] at hlo hhi
      have hC1le : C₁ ≤ C₁' := le_max_left _ _
      exact ⟨by linarith, by nlinarith [sq_nonneg ‖y‖]⟩
    have he0' : ⟪(hsol.1 0).1.toLp (e 0), hcr.P_L2.toLp Pv⟫ = 0 := by
      have h1 : 2 * ⟪(hsol.1 0).1.toLp (e 0), hcr.P_L2.toLp Pv⟫ = S.ip (e 0) Pv := by
        rw [← ip_eq_two_inner hS]
        exact ip_congr_ae hS (MemLp.coeFn_toLp _) hP_ae
      linarith
    have hf0' : ⟪(hsol.1 0).2.toLp (f 0), hcr.q_L2.toLp q⟫ = 0 := by
      have h1 : 2 * ⟪(hsol.1 0).2.toLp (f 0), hcr.q_L2.toLp q⟫ = S.ip (f 0) q := by
        rw [← ip_eq_two_inner hS]
        exact ip_congr_ae hS (MemLp.coeFn_toLp _) hq_ae
      linarith
    have hbd := PairEvolution.complement_evol_bound hD_sym hK_sym hDq hKP hc₁ hC₁'_nn
      hcompD hcompK hweak he0' hf0' t
    rw [pairNorm_eq_sqrt2_pnorm hS (hsol.1 t).1 (hsol.1 t).2,
        pairNorm_eq_sqrt2_pnorm hS (hsol.1 0).1 (hsol.1 0).2]
    have hle : √(C₁' / c₁) ≤ max Mprod (√(C₁' / c₁)) := le_max_right _ _
    have hs2 : 0 ≤ √2 := sqrt_nonneg 2
    have hp0 := PairEvolution.pnorm_nonneg ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))
    calc √2 * PairEvolution.pnorm ((hsol.1 t).1.toLp (e t)) ((hsol.1 t).2.toLp (f t))
        ≤ √2 * (√(C₁' / c₁) * PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) :=
          mul_le_mul_of_nonneg_left hbd hs2
      _ ≤ √2 * (max Mprod (√(C₁' / c₁)) *
            PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by gcongr
      _ = max Mprod (√(C₁' / c₁)) *
            (√2 * PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by ring

/-- Internal helper: uniform evolution bound in the unstable region from `complement` and
`frozen_complement`. -/
private lemma unstable_evol_of_crit (hS : GoodShear S c C) :
    ∃ A : ℝ, 0 < A ∧ ∀ (κ z : ℝ) (q Pv : ℝ → ℝ), 0 < κ → S.IsCritical κ 0 z q Pv →
      S.EvolBound κ 0 (fun t =>
        A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z))) * exp (|t| * (κ * z))) := by
  obtain ⟨c₁, C₁, hc₁, hcomp⟩ := complement hS
  obtain ⟨Mprod, hfc⟩ := frozen_complement hS
  set C₁' := max C₁ 0
  set M' := max Mprod 0
  set A := max 2 (√(C₁' / c₁) * (1 + M') + M')
  refine ⟨A, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun κ z q Pv hκ hcr e f hsol t => ?_⟩
  have hweak := isPairSol_to_weak hS hκ le_rfl hsol
  have hD_sym := opD_clm_symm hS hκ le_rfl
  have hK_sym := opK_clm_symm hS hκ le_rfl
  set q₁ : ShearL2 S := √2 • hcr.q_L2.toLp q
  set P₁ : ShearL2 S := √2 • hcr.P_L2.toLp Pv
  have hDq₁ : opD_clm hS hκ le_rfl q₁ = -z • P₁ := by
    dsimp only [q₁, P₁]
    rw [map_smul, opD_clm_crit_eq hS hκ le_rfl hcr, smul_comm]
  have hKP₁ : opK_clm hS hκ le_rfl P₁ = z • q₁ := by
    dsimp only [q₁, P₁]
    rw [map_smul, opK_clm_crit_eq hS hκ le_rfl hcr, smul_comm]
  have hq_ae : ((hcr.q_L2.toLp q : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q :=
    MemLp.coeFn_toLp _
  have hP_ae : ((hcr.P_L2.toLp Pv : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pv :=
    MemLp.coeFn_toLp _
  have hq₁_norm : ‖q₁‖ ^ 2 = S.ip q q := by
    simp only [q₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), mul_pow,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← ip_self_eq_two_norm_sq hS, ip_congr_ae hS hq_ae hq_ae]
  have hP₁_norm : ‖P₁‖ ^ 2 = S.ip Pv Pv := by
    simp only [P₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), mul_pow,
      sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← ip_self_eq_two_norm_sq hS, ip_congr_ae hS hP_ae hP_ae]
  have hq₁P₁ : ⟪q₁, P₁⟫ = 1 / z := by
    simp only [q₁, P₁, inner_smul_left, inner_smul_right, conj_trivial]
    have h2 : √2 * (√2 * ⟪hcr.q_L2.toLp q, hcr.P_L2.toLp Pv⟫) = S.ip q Pv := by
      rw [← mul_assoc, mul_self_sqrt (by norm_num), ← ip_eq_two_inner hS]
      exact ip_congr_ae hS hq_ae hP_ae
    rw [h2]
    have hc := isCritical_to_crit hS hκ le_rfl hcr
    have h1 := hc.ip_q_P
    simp only [add_zero, sqrt_one, one_smul, div_one, ipBilin_eq_ip hS] at h1
    rwa [ip_congr_ae hS hq_ae hP_ae] at h1
  have ⟨hcompD0, hcompK0⟩ := hcomp κ 0 z q Pv hκ le_rfl hcr
  have hcompD : ∀ x : ShearL2 S, ⟪x, P₁⟫ = 0 →
      c₁ * ‖x‖ ^ 2 ≤ ⟪x, opD_clm hS hκ le_rfl x⟫ ∧
      ⟪x, opD_clm hS hκ le_rfl x⟫ ≤ C₁' * ‖x‖ ^ 2 := by
    intro x hx
    have hx' : ⟪x, hcr.P_L2.toLp Pv⟫ = 0 := by
      simp only [P₁, inner_smul_right] at hx
      exact (mul_eq_zero.1 hx).resolve_left (sqrt_pos.2 (by norm_num)).ne'
    have hxP : S.ip x Pv = 0 := by
      rw [← ip_congr_ae hS EventuallyEq.rfl hP_ae, ip_eq_two_inner hS, hx', mul_zero]
    have ⟨hlo, hhi⟩ := hcompD0 x (Lp.memLp x) hxP
    simp only [add_zero, mul_one] at hlo hhi
    rw [ip_self_eq_two_norm_sq hS,
      ← ip_congr_ae hS EventuallyEq.rfl (opD_clm_coeFn hS hκ le_rfl x),
      ip_eq_two_inner hS] at hlo hhi
    have hC1le : C₁ ≤ C₁' := le_max_left _ _
    exact ⟨by linarith, by nlinarith [sq_nonneg ‖x‖]⟩
  have hcompK : ∀ y : ShearL2 S, ⟪y, q₁⟫ = 0 →
      c₁ * ‖y‖ ^ 2 ≤ ⟪y, opK_clm hS hκ le_rfl y⟫ ∧
      ⟪y, opK_clm hS hκ le_rfl y⟫ ≤ C₁' * ‖y‖ ^ 2 := by
    intro y hy
    have hy' : ⟪y, hcr.q_L2.toLp q⟫ = 0 := by
      simp only [q₁, inner_smul_right] at hy
      exact (mul_eq_zero.1 hy).resolve_left (sqrt_pos.2 (by norm_num)).ne'
    have hyq : S.ip y q = 0 := by
      rw [← ip_congr_ae hS EventuallyEq.rfl hq_ae, ip_eq_two_inner hS, hy', mul_zero]
    have ⟨hlo, hhi⟩ := hcompK0 y (Lp.memLp y) hyq
    simp only [add_zero, mul_one] at hlo hhi
    rw [ip_self_eq_two_norm_sq hS,
      ← ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ le_rfl y),
      ip_eq_two_inner hS] at hlo hhi
    have hC1le : C₁ ≤ C₁' := le_max_left _ _
    exact ⟨by linarith, by nlinarith [sq_nonneg ‖y‖]⟩
  have hprod : z * ‖q₁‖ * ‖P₁‖ ≤ M' := by
    have h1 := (hfc κ z q Pv hκ hcr).1
    rw [← hq₁_norm, ← hP₁_norm, sqrt_sq (norm_nonneg _), sqrt_sq (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  have hbd := PairEvolution.unstable_evol_bound hκ hcr.z_pos hD_sym hK_sym hDq₁ hKP₁ hq₁P₁
    hc₁ (le_max_right _ _) hcompD hcompK hprod hweak t
  rw [hq₁_norm, hP₁_norm] at hbd
  change PairEvolution.pnorm _ _ ≤
    (√(C₁' / c₁) * (1 + M') + M' + 2 * S.projNorm z q Pv * min 1 (|t| * (κ * z))) *
      exp (|t| * (κ * z)) * PairEvolution.pnorm _ _ at hbd
  have hcoeff : √(C₁' / c₁) * (1 + M') + M' + 2 * S.projNorm z q Pv * min 1 (|t| * (κ * z)) ≤
      A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z))) := by
    have hA1 : √(C₁' / c₁) * (1 + M') + M' ≤ A := le_max_right _ _
    have hA2 : 2 ≤ A := le_max_left _ _
    have hpm : 0 ≤ S.projNorm z q Pv * min 1 (|t| * (κ * z)) := by
      unfold Shear.projNorm
      have hq_nn : 0 ≤ S.ip q q := by rw [← hq₁_norm]; exact sq_nonneg _
      have hP_nn : 0 ≤ S.ip Pv Pv := by rw [← hP₁_norm]; exact sq_nonneg _
      have hm_nn : 0 ≤ min 1 (|t| * (κ * z)) := le_min zero_le_one (by have := hcr.z_pos; positivity)
      have := hcr.z_pos
      positivity
    nlinarith
  rw [pairNorm_eq_sqrt2_pnorm hS (hsol.1 t).1 (hsol.1 t).2,
      pairNorm_eq_sqrt2_pnorm hS (hsol.1 0).1 (hsol.1 0).2]
  have hs2 : 0 ≤ √2 := sqrt_nonneg 2
  have hp0 := PairEvolution.pnorm_nonneg ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))
  calc √2 * PairEvolution.pnorm ((hsol.1 t).1.toLp (e t)) ((hsol.1 t).2.toLp (f t))
      ≤ √2 * ((√(C₁' / c₁) * (1 + M') + M' + 2 * S.projNorm z q Pv * min 1 (|t| * (κ * z))) *
          exp (|t| * (κ * z)) *
          PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) :=
        mul_le_mul_of_nonneg_left hbd hs2
    _ ≤ √2 * ((A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z)))) *
          exp (|t| * (κ * z)) *
          PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by gcongr
    _ = A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z))) * exp (|t| * (κ * z)) *
          (√2 * PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by ring

/-- **Corollary `c:frozen`, (e:smallgroup)** (lines 1314–1347): at small `κ > 0`, with `B = 0`,
`σ ≍ κ² ℓ_κ`, `‖𝒫_±‖ ≤ C/κ` and `‖𝒮_κ(t)‖ ≤ C(1 + |t| κ ℓ_κ) e^{|t| σ}`. -/
theorem frozen_small (hS : GoodShear S c C) :
    ∃ κ₀ c' C' : ℝ, 0 < κ₀ ∧ 0 < c' ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ z q Pv, S.IsCritical κ 0 z q Pv ∧
        c' * κ ^ 2 * ell κ ≤ κ * z ∧ κ * z ≤ C' * κ ^ 2 * ell κ ∧
        S.projNorm z q Pv ≤ C' / κ ∧
        S.EvolBound κ 0 (fun t => C' * (1 + |t| * κ * ell κ) * exp (|t| * (κ * z))) := by
  obtain ⟨M₀, cd, Cd, hcd, hdeep⟩ := deep hS
  obtain ⟨A, hA, hevol⟩ := unstable_evol_of_crit hS
  have hcross := blocks_crossing hS 0 le_rfl
  change 0 < S.lamC ∧ S.Delta S.lamC 0 = 0 ∧
      (∀ κ, 0 < κ → S.Delta κ 0 = 0 → κ = S.lamC) ∧
      (∃ d, 0 < d ∧ HasDerivAt (fun κ => S.Delta κ 0) d S.lamC) ∧
      (∀ κ, 0 < κ → κ < S.lamC → S.Delta κ 0 < 0) ∧
      (∀ κ, S.lamC < κ → 0 < S.Delta κ 0) at hcross
  have hlamC : 0 < S.lamC := hcross.1
  have hφ := normSqφ_pos hS
  set M₀' := max M₀ 0
  set κ₀ := min (S.lamC / 2) (min (1 / 4) (min (exp (-1)) (exp (-(π * M₀' / S.P.normSqφ)))))
  have hκ₀_pos : 0 < κ₀ :=
    lt_min (half_pos hlamC) (lt_min (by norm_num) (lt_min (exp_pos _) (exp_pos _)))
  set a := S.P.normSqφ / π
  have ha : 0 < a := div_pos hφ pi_pos
  set Cd' := max Cd 1
  have hCd' : 0 < Cd' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set c_sig := cd * √(a / 2)
  set C_sig := Cd' * √a
  set C_proj := (C_sig / 2) * (Cd' * (2 / a) + Cd')
  set C' := max C_sig (max C_proj (A * max 1 (C_proj * C_sig)))
  have hc_sig_pos : 0 < c_sig := mul_pos hcd (sqrt_pos.2 (half_pos ha))
  refine ⟨κ₀, c_sig, C', hκ₀_pos, hc_sig_pos, fun κ hκ hκle => ?_⟩
  have hκ_lam : κ < S.lamC := by
    have : κ ≤ S.lamC / 2 := hκle.trans (min_le_left _ _)
    linarith
  have hκ_quarter : κ ≤ 1 / 4 := hκle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ_exp1 : κ ≤ exp (-1) := hκle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hκ_expM : κ ≤ exp (-(π * M₀' / S.P.normSqφ)) :=
    hκle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Existence of critical triple at `(κ, 0)`
  have hΔ_neg : S.Delta κ 0 < 0 := hcross.2.2.2.2.1 κ hκ hκ_lam
  obtain ⟨z, q, Pv, hcr⟩ := (critical_iff hS κ 0 hκ le_rfl).2 hΔ_neg
  -- Log and `ell` bounds: `1 ≤ log (1/κ)`, so `log (1/κ) ≤ ell κ ≤ 2 * log (1/κ)`
  have hlog1 : 1 ≤ log (1 / κ) := by
    have h1 : exp 1 ≤ 1 / κ := by
      rw [le_div_iff₀ hκ]
      have := mul_le_mul_of_nonneg_left hκ_exp1 (exp_pos 1).le
      rw [← exp_add, add_neg_cancel, exp_zero] at this
      linarith
    calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
      _ ≤ log (1 / κ) := log_le_log (exp_pos 1) h1
  have hell_eq : ell κ = 1 + log (1 / κ) := by
    unfold ell; rw [max_eq_left (by linarith)]
  have hell_lo : log (1 / κ) ≤ ell κ := by linarith
  have hell_hi : ell κ ≤ 2 * log (1 / κ) := by linarith
  have hell_pos : 0 < ell κ := by linarith
  -- `mstar κ 0 = a * log (1/κ) ≥ M₀`, and `(a / 2) * ell κ ≤ mstar κ 0 ≤ a * ell κ`
  have hm_eq : S.mstar κ 0 = a * log (1 / κ) := by
    unfold Shear.mstar; simp only [add_zero, mul_one, max_eq_left (by linarith : (0 : ℝ) ≤ log (1 / κ)), a]
  have hm_ge : M₀ ≤ S.mstar κ 0 := by
    have hlogM : π * M₀' / S.P.normSqφ ≤ log (1 / κ) := by
      have h1 : exp (π * M₀' / S.P.normSqφ) ≤ 1 / κ := by
        rw [le_div_iff₀ hκ]
        have := mul_le_mul_of_nonneg_left hκ_expM (exp_pos (π * M₀' / S.P.normSqφ)).le
        rw [← exp_add, add_neg_cancel, exp_zero] at this
        linarith
      calc π * M₀' / S.P.normSqφ = log (exp (π * M₀' / S.P.normSqφ)) := (log_exp _).symm
        _ ≤ log (1 / κ) := log_le_log (exp_pos _) h1
    have h1 : M₀' ≤ a * log (1 / κ) := by
      have := mul_le_mul_of_nonneg_left hlogM ha.le
      have hsimp : a * (π * M₀' / S.P.normSqφ) = M₀' := by
        dsimp only [a]; field_simp [pi_pos.ne', hφ.ne']
      linarith
    exact (le_max_left _ _).trans (hm_eq ▸ h1)
  have hm_lo : (a / 2) * ell κ ≤ S.mstar κ 0 := by rw [hm_eq]; nlinarith
  have hm_hi : S.mstar κ 0 ≤ a * ell κ := by rw [hm_eq]; nlinarith
  -- `vartheta κ 0 = κ ^ 2 * ell κ` (since `κ^2 * ell κ ≤ 1` for `κ ≤ 1/4`)
  have hϑ_le1 : κ ^ 2 * ell κ ≤ 1 := by
    have hlog_sqrt : log (1 / κ) ≤ 2 / √κ := by
      have hsq : 1 / κ = (1 / √κ) ^ 2 := by rw [div_pow, one_pow, sq_sqrt hκ.le]
      rw [hsq, log_pow]
      have hle : log (1 / √κ) ≤ 1 / √κ := by
        have := log_le_sub_one_of_pos (div_pos zero_lt_one (sqrt_pos.2 hκ))
        linarith
      push_cast
      nlinarith [show 2 / √κ = 2 * (1 / √κ) by ring]
    have hκ_sqrt : κ ^ 2 * (2 / √κ) ≤ 2 * κ := by
      have h1 : κ ^ 2 * (2 / √κ) = 2 * κ * √κ := by
        have hsq : √κ * √κ = κ := mul_self_sqrt hκ.le
        field_simp [(sqrt_pos.2 hκ).ne']
        nlinarith
      have h2 : √κ ≤ 1 := by
        calc √κ ≤ √1 := sqrt_le_sqrt (by linarith)
          _ = 1 := sqrt_one
      rw [h1]
      nlinarith
    have hmul : κ ^ 2 * log (1 / κ) ≤ 2 * κ :=
      (mul_le_mul_of_nonneg_left hlog_sqrt (sq_nonneg κ)).trans hκ_sqrt
    rw [hell_eq]
    nlinarith
  have hϑ_eq : vartheta κ 0 = κ ^ 2 * ell κ := by
    unfold vartheta; rw [zero_add, min_eq_right hϑ_le1]
  -- Apply `deep`
  have ⟨⟨hz_lo, hz_hi⟩, ⟨_, hq_hi⟩, ⟨_, hP_hi⟩⟩ := hdeep κ 0 z q Pv hκ le_rfl hcr hm_ge
  simp only [add_zero, mul_one, one_mul, hϑ_eq] at hz_lo hz_hi hq_hi hP_hi
  have hCd_le : Cd ≤ Cd' := le_max_left _ _
  -- Bounds on `κ * z`
  have hkz_lo : c_sig * κ ^ 2 * ell κ ≤ κ * z := by
    have h1 : √(a / 2) * (κ * ell κ) ≤ √(S.mstar κ 0 * (κ ^ 2 * ell κ)) := by
      have h2 : (a / 2) * (κ * ell κ) ^ 2 ≤ S.mstar κ 0 * (κ ^ 2 * ell κ) := by
        calc (a / 2) * (κ * ell κ) ^ 2 = ((a / 2) * ell κ) * (κ ^ 2 * ell κ) := by ring
          _ ≤ S.mstar κ 0 * (κ ^ 2 * ell κ) := by gcongr
      calc √(a / 2) * (κ * ell κ) = √(a / 2) * √((κ * ell κ) ^ 2) := by
            rw [sqrt_sq (by positivity)]
        _ = √((a / 2) * (κ * ell κ) ^ 2) := (sqrt_mul (by positivity) _).symm
        _ ≤ √(S.mstar κ 0 * (κ ^ 2 * ell κ)) := sqrt_le_sqrt h2
    have h2 : c_sig * (κ * ell κ) ≤ z := by
      dsimp only [c_sig]
      calc cd * √(a / 2) * (κ * ell κ) = cd * (√(a / 2) * (κ * ell κ)) := by ring
        _ ≤ cd * √(S.mstar κ 0 * (κ ^ 2 * ell κ)) := mul_le_mul_of_nonneg_left h1 hcd.le
        _ ≤ z := hz_lo
    nlinarith
  have hkz_hi : κ * z ≤ C_sig * κ ^ 2 * ell κ := by
    have h1 : √(S.mstar κ 0 * (κ ^ 2 * ell κ)) ≤ √a * (κ * ell κ) := by
      have h2 : S.mstar κ 0 * (κ ^ 2 * ell κ) ≤ a * (κ * ell κ) ^ 2 := by
        calc S.mstar κ 0 * (κ ^ 2 * ell κ) ≤ (a * ell κ) * (κ ^ 2 * ell κ) := by gcongr
          _ = a * (κ * ell κ) ^ 2 := by ring
      calc √(S.mstar κ 0 * (κ ^ 2 * ell κ)) ≤ √(a * (κ * ell κ) ^ 2) := sqrt_le_sqrt h2
        _ = √a * √((κ * ell κ) ^ 2) := sqrt_mul ha.le _
        _ = √a * (κ * ell κ) := by rw [sqrt_sq (by positivity)]
    have h2 : z ≤ C_sig * (κ * ell κ) := by
      dsimp only [C_sig]
      calc z ≤ Cd * √(S.mstar κ 0 * (κ ^ 2 * ell κ)) := hz_hi
        _ ≤ Cd' * √(S.mstar κ 0 * (κ ^ 2 * ell κ)) := mul_le_mul_of_nonneg_right hCd_le (sqrt_nonneg _)
        _ ≤ Cd' * (√a * (κ * ell κ)) := mul_le_mul_of_nonneg_left h1 hCd'.le
        _ = Cd' * √a * (κ * ell κ) := by ring
    nlinarith
  -- Bound on `projNorm z q Pv ≤ C_proj / κ`
  have hproj : S.projNorm z q Pv ≤ C_proj / κ := by
    unfold Shear.projNorm
    have hz_ub : z ≤ C_sig * (κ * ell κ) := by
      have : κ * z ≤ κ * (C_sig * (κ * ell κ)) := by linarith
      exact le_of_mul_le_mul_left this hκ
    have hq_ub : S.ip q q ≤ Cd' * (2 / a) / (κ ^ 2 * ell κ) := by
      have h1 : S.ip q q ≤ Cd' / ((a / 2) * ell κ) :=
        hq_hi.trans (div_le_div₀ hCd'.le hCd_le (by positivity) hm_lo)
      have h2 : Cd' / ((a / 2) * ell κ) ≤ Cd' * (2 / a) / (κ ^ 2 * ell κ) := by
        have hκ2_le : κ ^ 2 ≤ 1 := by nlinarith
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : Cd' * (κ ^ 2 * ell κ) ≤ Cd' * (1 * ell κ) := by gcongr
        have : Cd' * (2 / a) * (a / 2 * ell κ) = Cd' * (1 * ell κ) := by
          field_simp [ha.ne']
        linarith
      exact h1.trans h2
    have hP_ub : S.ip Pv Pv ≤ Cd' / (κ ^ 2 * ell κ) :=
      hP_hi.trans (div_le_div_of_nonneg_right hCd_le (by positivity))
    have hsum : S.ip q q + S.ip Pv Pv ≤ (Cd' * (2 / a) + Cd') / (κ ^ 2 * ell κ) := by
      rw [add_div]; linarith
    have hsum_nn : 0 ≤ S.ip q q + S.ip Pv Pv := by
      have hq_ae : ((hcr.q_L2.toLp q : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q :=
        MemLp.coeFn_toLp _
      have hP_ae : ((hcr.P_L2.toLp Pv : ShearL2 S) : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pv :=
        MemLp.coeFn_toLp _
      have hqnn : 0 ≤ S.ip q q := by
        rw [← ip_congr_ae hS hq_ae hq_ae, ip_self_eq_two_norm_sq hS]; positivity
      have hPnn : 0 ≤ S.ip Pv Pv := by
        rw [← ip_congr_ae hS hP_ae hP_ae, ip_self_eq_two_norm_sq hS]; positivity
      linarith
    calc z / 2 * (S.ip q q + S.ip Pv Pv)
        ≤ (C_sig * (κ * ell κ) / 2) * ((Cd' * (2 / a) + Cd') / (κ ^ 2 * ell κ)) := by
          apply mul_le_mul (by linarith) hsum hsum_nn (by positivity)
      _ = C_proj / κ := by
          dsimp only [C_proj]
          field_simp [hκ.ne', hell_pos.ne']
  refine ⟨z, q, Pv, hcr, hkz_lo, ?_, ?_, ?_⟩
  · have h1 : C_sig ≤ C' := le_max_left _ _
    have : 0 ≤ κ ^ 2 * ell κ := by positivity
    nlinarith
  · have h1 : C_proj ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
    exact hproj.trans (div_le_div_of_nonneg_right h1 hκ.le)
  · intro e f hsol t
    have hbd := hevol κ z q Pv hκ hcr e f hsol t
    have hmin : S.projNorm z q Pv * min 1 (|t| * (κ * z)) ≤ (C_proj * C_sig) * (|t| * κ * ell κ) := by
      have hproj_nn : 0 ≤ S.projNorm z q Pv := by
        unfold Shear.projNorm
        have hqnn : 0 ≤ S.ip q q := by
          rw [← ip_congr_ae hS (MemLp.coeFn_toLp hcr.q_L2) (MemLp.coeFn_toLp hcr.q_L2),
            ip_self_eq_two_norm_sq hS]; positivity
        have hPnn : 0 ≤ S.ip Pv Pv := by
          rw [← ip_congr_ae hS (MemLp.coeFn_toLp hcr.P_L2) (MemLp.coeFn_toLp hcr.P_L2),
            ip_self_eq_two_norm_sq hS]; positivity
        have := hcr.z_pos; positivity
      calc S.projNorm z q Pv * min 1 (|t| * (κ * z))
          ≤ (C_proj / κ) * (|t| * (κ * z)) :=
            mul_le_mul hproj (min_le_right _ _) (le_min zero_le_one (by have := hcr.z_pos; positivity))
              (by positivity)
        _ ≤ (C_proj / κ) * (|t| * (C_sig * κ ^ 2 * ell κ)) := by gcongr
        _ = (C_proj * C_sig) * (|t| * κ * ell κ) := by field_simp [hκ.ne']
    have hcoeff : A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z))) ≤
        C' * (1 + |t| * κ * ell κ) := by
      have hC'A : A * max 1 (C_proj * C_sig) ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
      have h1 : A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z))) ≤
          A * (1 + (C_proj * C_sig) * (|t| * κ * ell κ)) := by gcongr
      have h2 : 1 + (C_proj * C_sig) * (|t| * κ * ell κ) ≤
          max 1 (C_proj * C_sig) * (1 + |t| * κ * ell κ) := by
        have hle1 : 1 ≤ max 1 (C_proj * C_sig) := le_max_left _ _
        have hle2 : C_proj * C_sig ≤ max 1 (C_proj * C_sig) := le_max_right _ _
        have hnn : 0 ≤ |t| * κ * ell κ := by positivity
        calc 1 + (C_proj * C_sig) * (|t| * κ * ell κ)
            ≤ max 1 (C_proj * C_sig) + max 1 (C_proj * C_sig) * (|t| * κ * ell κ) :=
              add_le_add hle1 (mul_le_mul_of_nonneg_right hle2 hnn)
          _ = max 1 (C_proj * C_sig) * (1 + |t| * κ * ell κ) := by ring
      calc A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z)))
          ≤ A * (max 1 (C_proj * C_sig) * (1 + |t| * κ * ell κ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hA.le)
        _ = (A * max 1 (C_proj * C_sig)) * (1 + |t| * κ * ell κ) := by ring
        _ ≤ C' * (1 + |t| * κ * ell κ) := mul_le_mul_of_nonneg_right hC'A (by positivity)
    calc S.pairNorm (e t) (f t)
        ≤ A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z))) * exp (|t| * (κ * z)) *
            S.pairNorm (e 0) (f 0) := hbd
      _ ≤ C' * (1 + |t| * κ * ell κ) * exp (|t| * (κ * z)) * S.pairNorm (e 0) (f 0) := by
          gcongr
          unfold Shear.pairNorm; exact sqrt_nonneg _

/-- Internal helper: linear slope window for `Delta κ 0` around `S.lamC`. -/
private lemma Delta_linear_near_lamC (hS : GoodShear S c C) :
    ∃ δ d : ℝ, 0 < δ ∧ δ < S.lamC ∧ 0 < d ∧
      ∀ κ : ℝ, |κ - S.lamC| ≤ δ →
        (d / 2) * |κ - S.lamC| ≤ |S.Delta κ 0| ∧ |S.Delta κ 0| ≤ (3 * d / 2) * |κ - S.lamC| := by
  have hcross := blocks_crossing hS 0 le_rfl
  change 0 < S.lamC ∧ S.Delta S.lamC 0 = 0 ∧
      (∀ κ, 0 < κ → S.Delta κ 0 = 0 → κ = S.lamC) ∧
      (∃ d, 0 < d ∧ HasDerivAt (fun κ => S.Delta κ 0) d S.lamC) ∧
      (∀ κ, 0 < κ → κ < S.lamC → S.Delta κ 0 < 0) ∧
      (∀ κ, S.lamC < κ → 0 < S.Delta κ 0) at hcross
  have hlamC : 0 < S.lamC := hcross.1
  have hΔ0 : S.Delta S.lamC 0 = 0 := hcross.2.1
  obtain ⟨d, hd, hderiv⟩ := hcross.2.2.2.1
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hderiv
  rw [Metric.tendsto_nhds] at hslope
  have hball := hslope (d / 2) (half_pos hd)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hball
  obtain ⟨r, hr, hsub⟩ := hball
  set δ := min (r / 2) (S.lamC / 2)
  refine ⟨δ, d, lt_min (half_pos hr) (half_pos hlamC),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), hd, fun κ hκ => ?_⟩
  by_cases heq : κ = S.lamC
  · subst heq; simp [hΔ0]
  · set t := κ - S.lamC
    have ht_ne : t ≠ 0 := sub_ne_zero.2 heq
    have ht_mem : t ∈ Metric.ball (0 : ℝ) r ∩ ({0} : Set ℝ)ᶜ := by
      refine ⟨?_, ht_ne⟩
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      have : |t| ≤ r / 2 := hκ.trans (min_le_left _ _)
      linarith
    have hdist := hsub ht_mem
    change dist (t⁻¹ • (S.Delta (S.lamC + t) 0 - S.Delta S.lamC 0)) d < d / 2 at hdist
    rw [Real.dist_eq, smul_eq_mul, show S.lamC + t = κ by ring, hΔ0, sub_zero] at hdist
    have h1 : |S.Delta κ 0 / t - d| < d / 2 := by
      simpa [div_eq_inv_mul] using hdist
    have h2 := abs_lt.1 h1
    have hlo : d / 2 ≤ |S.Delta κ 0 / t| := by
      have : d / 2 < S.Delta κ 0 / t := by linarith
      exact le_trans this.le (le_abs_self _)
    have hhi : |S.Delta κ 0 / t| ≤ 3 * d / 2 := by
      have : 0 < S.Delta κ 0 / t := by linarith
      rw [abs_of_pos this]; linarith
    rw [abs_div] at hlo hhi
    have ht_pos : 0 < |t| := abs_pos.2 ht_ne
    exact ⟨(le_div_iff₀ ht_pos).1 hlo |> fun h => by linarith,
           (div_le_iff₀ ht_pos).1 hhi |> fun h => by linarith⟩

/-- **Corollary `c:frozen`, (e:uppergroup)**: near the upper endpoint `λ_c`, on the unstable
side, `σ ≍ √(λ_c - κ)` and `‖𝒫_±‖ ≤ C/√(λ_c - κ)`. -/
theorem frozen_upper (hS : GoodShear S c C) :
    ∃ δ c' C' : ℝ, 0 < δ ∧ δ < S.lamC ∧ 0 < c' ∧ ∀ κ : ℝ, S.lamC - δ ≤ κ → κ < S.lamC →
      ∃ z q Pv, S.IsCritical κ 0 z q Pv ∧
        c' * √(S.lamC - κ) ≤ κ * z ∧ κ * z ≤ C' * √(S.lamC - κ) ∧
        S.projNorm z q Pv ≤ C' / √(S.lamC - κ) := by
  have hcross := blocks_crossing hS 0 le_rfl
  obtain ⟨δ, d, hδ, hδlam, hd, hlin⟩ := Delta_linear_near_lamC hS
  set M := S.mstar (S.lamC - δ) 0
  obtain ⟨cn, Cn, hcn, hnear⟩ := nearcrit hS M
  set Cn' := max Cn 1
  have hCn' : 0 < Cn' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set c' := (S.lamC - δ) * cn * √(d / 2)
  set C_sig := S.lamC * Cn' * √(3 * d / 2)
  set C_proj := (Cn' * √(3 * d / 2) / 2) * (Cn' / (d / 2) + Cn' * δ)
  have hc'_pos : 0 < c' := by
    have : 0 < S.lamC - δ := by linarith
    positivity
  refine ⟨δ, c', max C_sig C_proj, hδ, hδlam, hc'_pos, fun κ hκ_lo hκ_hi => ?_⟩
  have hκ_pos : 0 < κ := by linarith
  have hgap : 0 < S.lamC - κ := by linarith
  have habs : |κ - S.lamC| = S.lamC - κ := by
    rw [abs_of_neg (by linarith)]; ring
  have hκ_dist : |κ - S.lamC| ≤ δ := by rw [habs]; linarith
  have ⟨hΔ_lo, hΔ_hi⟩ := hlin κ hκ_dist
  rw [habs] at hΔ_lo hΔ_hi
  have hΔ_neg : S.Delta κ 0 < 0 := hcross.2.2.2.2.1 κ hκ_pos hκ_hi
  obtain ⟨z, q, Pv, hcr⟩ := (critical_iff hS κ 0 hκ_pos le_rfl).2 hΔ_neg
  have hm_le : S.mstar κ 0 ≤ M := by
    unfold Shear.mstar
    have hφ := (normSqφ_pos hS).le
    have hlog : log (1 / κ) ≤ log (1 / (S.lamC - δ)) :=
      log_le_log (div_pos zero_lt_one hκ_pos) (div_le_div_of_nonneg_left zero_le_one (by linarith) hκ_lo)
    exact mul_le_mul_of_nonneg_left (max_le_max_right 0 hlog) (by positivity)
  have ⟨⟨hz_lo, hz_hi⟩, ⟨_, hq_hi⟩, ⟨_, hP_hi⟩⟩ := hnear κ 0 z q Pv hκ_pos le_rfl hcr hm_le
  simp only [add_zero, mul_one, one_mul, div_one] at hz_lo hz_hi hq_hi hP_hi
  have hCn_le : Cn ≤ Cn' := le_max_left _ _
  have hz_ub : z ≤ Cn' * √(3 * d / 2) * √(S.lamC - κ) := by
    calc z ≤ Cn * √|S.Delta κ 0| := hz_hi
      _ ≤ Cn' * √|S.Delta κ 0| := mul_le_mul_of_nonneg_right hCn_le (sqrt_nonneg _)
      _ ≤ Cn' * √((3 * d / 2) * (S.lamC - κ)) :=
          mul_le_mul_of_nonneg_left (sqrt_le_sqrt hΔ_hi) hCn'.le
      _ = Cn' * √(3 * d / 2) * √(S.lamC - κ) := by rw [sqrt_mul (by positivity)]; ring
  have hkz_lo : c' * √(S.lamC - κ) ≤ κ * z := by
    have hz_lb : cn * √(d / 2) * √(S.lamC - κ) ≤ z := by
      calc cn * √(d / 2) * √(S.lamC - κ) = cn * √((d / 2) * (S.lamC - κ)) := by
            rw [sqrt_mul (by positivity)]; ring
        _ ≤ cn * √|S.Delta κ 0| := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hΔ_lo) hcn.le
        _ ≤ z := hz_lo
    dsimp only [c']
    have : 0 < S.lamC - δ := by linarith
    calc (S.lamC - δ) * cn * √(d / 2) * √(S.lamC - κ)
        = (S.lamC - δ) * (cn * √(d / 2) * √(S.lamC - κ)) := by ring
      _ ≤ κ * z := mul_le_mul hκ_lo hz_lb (by positivity) hκ_pos.le
  have hkz_hi : κ * z ≤ C_sig * √(S.lamC - κ) := by
    dsimp only [C_sig]
    calc κ * z ≤ S.lamC * (Cn' * √(3 * d / 2) * √(S.lamC - κ)) :=
          mul_le_mul hκ_hi.le hz_ub hcr.z_pos.le (by linarith)
      _ = S.lamC * Cn' * √(3 * d / 2) * √(S.lamC - κ) := by ring
  have hproj : S.projNorm z q Pv ≤ C_proj / √(S.lamC - κ) := by
    unfold Shear.projNorm
    have hq_ub : S.ip q q ≤ (Cn' / (d / 2)) / (S.lamC - κ) := by
      calc S.ip q q ≤ Cn' / |S.Delta κ 0| :=
            hq_hi.trans (div_le_div_of_nonneg_right hCn_le (abs_nonneg _))
        _ ≤ Cn' / ((d / 2) * (S.lamC - κ)) :=
            div_le_div_of_nonneg_left hCn'.le (by positivity) hΔ_lo
        _ = (Cn' / (d / 2)) / (S.lamC - κ) := by rw [div_div]
    have hP_ub : S.ip Pv Pv ≤ (Cn' * δ) / (S.lamC - κ) := by
      calc S.ip Pv Pv ≤ Cn' := hP_hi.trans hCn_le
        _ = Cn' * (S.lamC - κ) / (S.lamC - κ) := by field_simp [hgap.ne']
        _ ≤ (Cn' * δ) / (S.lamC - κ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCn'.le) hgap.le
    have hsum : S.ip q q + S.ip Pv Pv ≤ (Cn' / (d / 2) + Cn' * δ) / (S.lamC - κ) := by
      rw [add_div]; linarith
    have hsum_nn : 0 ≤ S.ip q q + S.ip Pv Pv := by
      have hqnn : 0 ≤ S.ip q q := by
        rw [← ip_congr_ae hS (MemLp.coeFn_toLp hcr.q_L2) (MemLp.coeFn_toLp hcr.q_L2),
          ip_self_eq_two_norm_sq hS]; positivity
      have hPnn : 0 ≤ S.ip Pv Pv := by
        rw [← ip_congr_ae hS (MemLp.coeFn_toLp hcr.P_L2) (MemLp.coeFn_toLp hcr.P_L2),
          ip_self_eq_two_norm_sq hS]; positivity
      linarith
    calc z / 2 * (S.ip q q + S.ip Pv Pv)
        ≤ (Cn' * √(3 * d / 2) * √(S.lamC - κ) / 2) *
            ((Cn' / (d / 2) + Cn' * δ) / (S.lamC - κ)) :=
          mul_le_mul (by linarith) hsum hsum_nn (by positivity)
      _ = C_proj / √(S.lamC - κ) := by
          have hdiv : √(S.lamC - κ) / (S.lamC - κ) = 1 / √(S.lamC - κ) := by
            rw [div_eq_div_iff hgap.ne' (sqrt_pos.2 hgap).ne', one_mul, mul_self_sqrt hgap.le]
          calc (Cn' * √(3 * d / 2) * √(S.lamC - κ) / 2) *
                ((Cn' / (d / 2) + Cn' * δ) / (S.lamC - κ))
              = C_proj * (√(S.lamC - κ) / (S.lamC - κ)) := by dsimp only [C_proj]; ring
            _ = C_proj * (1 / √(S.lamC - κ)) := by rw [hdiv]
            _ = C_proj / √(S.lamC - κ) := by ring
  refine ⟨z, q, Pv, hcr, hkz_lo, ?_, ?_⟩
  · exact hkz_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
  · exact hproj.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _))

/-- **Corollary `c:frozen`, (e:jointgroup)**: on both sides of `λ_c` and at the endpoint,
`‖𝒮_κ(t)‖ ≤ C(1 + min(|t|, |λ_c - κ|^{-1/2})) e^{|t| σ}`. We write the minimum as the comparable
quantity `|t| / (1 + |t| √|λ_c - κ|)`, which makes sense at `κ = λ_c`. -/
theorem frozen_joint (hS : GoodShear S c C) :
    ∃ δ C' : ℝ, 0 < δ ∧ ∀ κ : ℝ, |κ - S.lamC| ≤ δ →
      S.EvolBound κ 0
        (fun t => C' * (1 + |t| / (1 + |t| * √|S.lamC - κ|)) * exp (|t| * S.sigma κ 0)) := by
  have hcpos := hS.c_pos
  have hCpos := C_pos_of_goodShear hS
  have hcross := blocks_crossing hS 0 le_rfl
  obtain ⟨δ₁, d, hδ₁, hδ₁lam, hd, hlin⟩ := Delta_linear_near_lamC hS
  obtain ⟨δ₂, cu, Cu, hδ₂, hδ₂lam, hcu, hup⟩ := frozen_upper hS
  obtain ⟨A, hA, hevol⟩ := unstable_evol_of_crit hS
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδlam : δ < S.lamC := lt_of_le_of_lt (min_le_left _ _) hδ₁lam
  set Cu' := max Cu 1
  have hCu' : 0 < Cu' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Constants for unstable side (`κ < lamC`)
  set C_uns := A * max 1 (2 * max Cu' (Cu' ^ 2))
  -- Constants for endpoint & stable side (`lamC ≤ κ`)
  set κ_lo := S.lamC - δ
  have hκ_lo_pos : 0 < κ_lo := by linarith
  set κ_hi := S.lamC + δ
  have hκ_hi_pos : 0 < κ_hi := by linarith
  set θ_j := min 1 (κ_lo ^ 2)
  have hθ_j : 0 < θ_j := lt_min zero_lt_one (sq_pos_of_pos hκ_lo_pos)
  set c_k := c * θ_j
  have hc_k : 0 < c_k := mul_pos hcpos hθ_j
  set C_lin1 := 1 + √(C / c_k)
  set C_lin2 := κ_hi * C * √(C / c_k)
  set C_pos1 := √(C / c_k)
  set C_pos2 := √(C / (d / 2))
  set C_st := max (max C_lin1 C_pos1) (2 * max C_lin2 C_pos2)
  refine ⟨δ, max C_uns C_st, hδ, fun κ hκ e f hsol t => ?_⟩
  have hκ_pos : 0 < κ := by
    have := (abs_le.1 hκ).1; linarith
  have hκ_le_hi : κ ≤ κ_hi := by
    have := (abs_le.1 hκ).2; linarith
  have hκ_ge_lo : κ_lo ≤ κ := by
    have := (abs_le.1 hκ).1; linarith
  have habs_sym : |S.lamC - κ| = |κ - S.lamC| := abs_sub_comm _ _
  rcases lt_or_ge κ S.lamC with hlt | hge
  · -- Unstable side: `S.lamC - δ₂ ≤ κ < S.lamC`
    have hκ_lo2 : S.lamC - δ₂ ≤ κ := by
      have : δ ≤ δ₂ := min_le_right _ _; linarith
    obtain ⟨z, q, Pv, hcr, -, hkz_hi, hproj⟩ := hup κ hκ_lo2 hlt
    have hsig : S.sigma κ 0 = κ * z := by
      unfold Shear.sigma; rw [zOf_eq hS κ 0 hκ_pos le_rfl hcr]
    rw [hsig]
    have hbd := hevol κ z q Pv hκ_pos hcr e f hsol t
    have hgap : 0 < S.lamC - κ := by linarith
    have habs_eq : |S.lamC - κ| = S.lamC - κ := abs_of_pos hgap
    set s := √|S.lamC - κ|
    have hs_pos : 0 < s := sqrt_pos.2 (by rw [habs_eq]; exact hgap)
    have hprod_le : S.projNorm z q Pv * min 1 (|t| * (κ * z)) ≤
        (2 * max Cu' (Cu' ^ 2)) * (|t| / (1 + |t| * s)) := by
      have hproj' : S.projNorm z q Pv ≤ Cu' / s := by
        rw [show s = √(S.lamC - κ) by dsimp only [s]; rw [habs_eq]]
        exact hproj.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
      have hkz' : κ * z ≤ Cu' * s := by
        rw [show s = √(S.lamC - κ) by dsimp only [s]; rw [habs_eq]]
        exact hkz_hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
      have hproj_nn : 0 ≤ S.projNorm z q Pv := by
        unfold Shear.projNorm
        have hqnn : 0 ≤ S.ip q q := by
          rw [← ip_congr_ae hS (MemLp.coeFn_toLp hcr.q_L2) (MemLp.coeFn_toLp hcr.q_L2),
            ip_self_eq_two_norm_sq hS]; positivity
        have hPnn : 0 ≤ S.ip Pv Pv := by
          rw [← ip_congr_ae hS (MemLp.coeFn_toLp hcr.P_L2) (MemLp.coeFn_toLp hcr.P_L2),
            ip_self_eq_two_norm_sq hS]; positivity
        have := hcr.z_pos; positivity
      have h1 : S.projNorm z q Pv * min 1 (|t| * (κ * z)) ≤ max Cu' (Cu' ^ 2) * |t| := by
        calc S.projNorm z q Pv * min 1 (|t| * (κ * z))
            ≤ (Cu' / s) * (|t| * (κ * z)) :=
              mul_le_mul hproj' (min_le_right _ _) (le_min zero_le_one (by have := hcr.z_pos; positivity))
                (by positivity)
          _ ≤ (Cu' / s) * (|t| * (Cu' * s)) := by gcongr
          _ = Cu' ^ 2 * |t| := by field_simp [hs_pos.ne']
          _ ≤ max Cu' (Cu' ^ 2) * |t| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      have h2 : S.projNorm z q Pv * min 1 (|t| * (κ * z)) ≤ max Cu' (Cu' ^ 2) * (1 / s) := by
        calc S.projNorm z q Pv * min 1 (|t| * (κ * z))
            ≤ (Cu' / s) * 1 :=
              mul_le_mul hproj' (min_le_left _ _) (le_min zero_le_one (by have := hcr.z_pos; positivity))
                (by positivity)
          _ = Cu' * (1 / s) := by ring
          _ ≤ max Cu' (Cu' ^ 2) * (1 / s) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hM : 0 < max Cu' (Cu' ^ 2) := lt_of_lt_of_le hCu' (le_max_left _ _)
      have hmin := min_le_two_div |t| s (abs_nonneg t) hs_pos.le
        (S.projNorm z q Pv * min 1 (|t| * (κ * z)) / max Cu' (Cu' ^ 2))
        ((div_le_iff₀ hM).2 (by linarith))
        (fun _ => (div_le_iff₀ hM).2 (by linarith))
      have h3 := (div_le_iff₀ hM).1 hmin
      linarith
    have hcoeff : A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z))) ≤
        max C_uns C_st * (1 + |t| / (1 + |t| * s)) := by
      have hle_M : 1 + (2 * max Cu' (Cu' ^ 2)) * (|t| / (1 + |t| * s)) ≤
          max 1 (2 * max Cu' (Cu' ^ 2)) * (1 + |t| / (1 + |t| * s)) := by
        have h1 : 1 ≤ max 1 (2 * max Cu' (Cu' ^ 2)) := le_max_left _ _
        have h2 : 2 * max Cu' (Cu' ^ 2) ≤ max 1 (2 * max Cu' (Cu' ^ 2)) := le_max_right _ _
        have hnn : 0 ≤ |t| / (1 + |t| * s) := by positivity
        nlinarith
      calc A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z)))
          ≤ A * (1 + (2 * max Cu' (Cu' ^ 2)) * (|t| / (1 + |t| * s))) := by gcongr
        _ ≤ A * (max 1 (2 * max Cu' (Cu' ^ 2)) * (1 + |t| / (1 + |t| * s))) :=
            mul_le_mul_of_nonneg_left hle_M hA.le
        _ = C_uns * (1 + |t| / (1 + |t| * s)) := by dsimp only [C_uns]; ring
        _ ≤ max C_uns C_st * (1 + |t| / (1 + |t| * s)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc S.pairNorm (e t) (f t)
        ≤ A * (1 + S.projNorm z q Pv * min 1 (|t| * (κ * z))) * exp (|t| * (κ * z)) *
            S.pairNorm (e 0) (f 0) := hbd
      _ ≤ max C_uns C_st * (1 + |t| / (1 + |t| * s)) * exp (|t| * (κ * z)) *
            S.pairNorm (e 0) (f 0) := by
          gcongr; unfold Shear.pairNorm; exact sqrt_nonneg _
  · -- Endpoint and stable side: `S.lamC ≤ κ ≤ S.lamC + δ`
    have hΔ_nn : 0 ≤ S.Delta κ 0 := by
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hcross.2.1.ge
      · exact (hcross.2.2.2.2.2 κ hgt).le
    have hsig0 : S.sigma κ 0 = 0 := by
      unfold Shear.sigma Shear.zOf
      have hno : ¬ ∃ z q Pv, S.IsCritical κ 0 z q Pv := by
        rw [critical_iff hS κ 0 hκ_pos le_rfl]; linarith
      rw [dite_eq_right_of_eq_false (eq_false hno), mul_zero]
    dsimp only
    rw [hsig0, mul_zero, exp_zero, mul_one]
    have hweak := isPairSol_to_weak hS hκ_pos le_rfl hsol
    have hD_sym := opD_clm_symm hS hκ_pos le_rfl
    have hK_sym := opK_clm_symm hS hκ_pos le_rfl
    have hblk := goodShear_blocks_form hS hκ_pos le_rfl
    have hD_le : ∀ x : ShearL2 S, ⟪x, opD_clm hS hκ_pos le_rfl x⟫ ≤ C * ‖x‖ ^ 2 := by
      intro x
      have h1 := hblk.d_le x
      rw [dBilin_eq_ip hS hκ_pos le_rfl, ipBilin_eq_ip hS, add_zero, div_one,
        ← ip_congr_ae hS EventuallyEq.rfl (opD_clm_coeFn hS hκ_pos le_rfl x),
        ip_self_eq_two_norm_sq hS, ip_eq_two_inner hS] at h1
      linarith
    have hD_ge_Δ : ∀ x : ShearL2 S, S.Delta κ 0 * ‖x‖ ^ 2 ≤ ⟪x, opD_clm hS hκ_pos le_rfl x⟫ := by
      intro x
      have h1 := inner_opD_ge_Delta hS hκ_pos le_rfl x
      rwa [add_zero, one_mul] at h1
    have hϑ_ge : θ_j ≤ vartheta κ 0 := by
      unfold vartheta ell
      have h1 : 1 ≤ 1 + max (log (1 / κ)) 0 := by linarith [le_max_right (log (1 / κ)) 0]
      have h2 : κ_lo ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ hκ_lo_pos.le hκ_ge_lo 2
      have h3 : κ_lo ^ 2 ≤ 0 + κ ^ 2 * (1 + max (log (1 / κ)) 0) := by nlinarith
      exact min_le_min le_rfl h3
    have hK_ge : ∀ y : ShearL2 S, c_k * ‖y‖ ^ 2 ≤ ⟪y, opK_clm hS hκ_pos le_rfl y⟫ := by
      intro y
      have h1 := hblk.k_ge y
      rw [kBilin_eq_ip hS hκ_pos le_rfl, ipBilin_eq_ip hS, add_zero, div_one,
        ← ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ_pos le_rfl y),
        ip_self_eq_two_norm_sq hS, ip_eq_two_inner hS] at h1
      have h2 : c_k * ‖y‖ ^ 2 ≤ c * vartheta κ 0 * ‖y‖ ^ 2 := by
        dsimp only [c_k]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϑ_ge hcpos.le) (sq_nonneg _)
      linarith
    have hK_le : ∀ y : ShearL2 S, ⟪y, opK_clm hS hκ_pos le_rfl y⟫ ≤ C * ‖y‖ ^ 2 := by
      intro y
      have h1 := hblk.k_le y
      rw [kBilin_eq_ip hS hκ_pos le_rfl, ipBilin_eq_ip hS, add_zero, div_one,
        ← ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ_pos le_rfl y),
        ip_self_eq_two_norm_sq hS, ip_eq_two_inner hS] at h1
      linarith
    have hD_nn : ∀ x : ShearL2 S, 0 ≤ ⟪x, opD_clm hS hκ_pos le_rfl x⟫ := fun x =>
      le_trans (mul_nonneg hΔ_nn (sq_nonneg _)) (hD_ge_Δ x)
    -- Bound 1 (always): linear in `|t|`
    have hlin_bd : S.pairNorm (e t) (f t) ≤ (C_lin1 + C_lin2 * |t|) * S.pairNorm (e 0) (f 0) := by
      have h1 := PairEvolution.nonneg_evol_linear hκ_pos hc_k hCpos.le hD_sym hK_sym
        hD_nn hD_le hK_ge hK_le hweak t
      have h2 : 1 + √(C / c_k) + |t| * κ * C * √(C / c_k) ≤ C_lin1 + C_lin2 * |t| := by
        dsimp only [C_lin1, C_lin2]
        have : |t| * κ * C * √(C / c_k) ≤ |t| * κ_hi * C * √(C / c_k) := by gcongr
        linarith
      rw [pairNorm_eq_sqrt2_pnorm hS (hsol.1 t).1 (hsol.1 t).2,
          pairNorm_eq_sqrt2_pnorm hS (hsol.1 0).1 (hsol.1 0).2]
      have hs2 : 0 ≤ √2 := sqrt_nonneg 2
      have hp0 := PairEvolution.pnorm_nonneg ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))
      calc √2 * PairEvolution.pnorm ((hsol.1 t).1.toLp (e t)) ((hsol.1 t).2.toLp (f t))
          ≤ √2 * ((1 + √(C / c_k) + |t| * κ * C * √(C / c_k)) *
              PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) :=
            mul_le_mul_of_nonneg_left h1 hs2
        _ ≤ √2 * ((C_lin1 + C_lin2 * |t|) *
              PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by gcongr
        _ = (C_lin1 + C_lin2 * |t|) *
              (√2 * PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by ring
    -- Combine with Bound 2 (when `κ > lamC`)
    set s := √|S.lamC - κ|
    have hs_nn : 0 ≤ s := sqrt_nonneg _
    have hM1 : max C_lin1 C_pos1 ≤ C_st := le_max_left _ _
    have hM2 : 2 * max C_lin2 C_pos2 ≤ C_st := le_max_right _ _
    have hM2_pos : 0 < max C_lin2 C_pos2 := by
      have : 0 < C_pos2 := by positivity
      exact lt_of_lt_of_le this (le_max_right _ _)
    rcases eq_or_lt_of_le hge with rfl | hgt
    · -- `κ = S.lamC`: `s = 0`, so `|t| / (1 + |t| * 0) = |t|`
      simp only [s, sub_self, abs_zero, sqrt_zero, mul_zero, add_zero, div_one]
      have hcoeff : C_lin1 + C_lin2 * |t| ≤ max C_uns C_st * (1 + |t|) := by
        have h1 : C_lin1 ≤ C_st := (le_max_left _ _).trans hM1
        have h2 : C_lin2 ≤ C_st := by
          have : C_lin2 ≤ max C_lin2 C_pos2 := le_max_left _ _
          have : 0 ≤ max C_lin2 C_pos2 := hM2_pos.le
          linarith
        have h3 : C_st ≤ max C_uns C_st := le_max_right _ _
        nlinarith [abs_nonneg t]
      exact hlin_bd.trans (mul_le_mul_of_nonneg_right hcoeff (by unfold Shear.pairNorm; exact sqrt_nonneg _))
    · -- `κ > S.lamC`: also use `pos_evol_bound`
      have hΔ_pos : 0 < S.Delta κ 0 := hcross.2.2.2.2.2 κ hgt
      have hΔ_lo : (d / 2) * |S.lamC - κ| ≤ S.Delta κ 0 := by
        have h1 := (hlin κ (hκ.trans (min_le_left _ _))).1
        rw [abs_of_pos hΔ_pos, ← habs_sym] at h1
        exact h1
      have hpos_bd : S.pairNorm (e t) (f t) ≤ (C_pos1 + C_pos2 / s) * S.pairNorm (e 0) (f 0) := by
        have h1 := PairEvolution.pos_evol_bound hΔ_pos hc_k hCpos.le hD_sym hK_sym
          hD_ge_Δ hD_le hK_ge hK_le hweak t
        have hs_pos : 0 < s := sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hgt.ne))
        have hsq_le : √(C / S.Delta κ 0 + C / c_k) ≤ C_pos1 + C_pos2 / s := by
          have hsub : √(C / S.Delta κ 0 + C / c_k) ≤ √(C / S.Delta κ 0) + √(C / c_k) := by
            rw [← sqrt_sq (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
            apply sqrt_le_sqrt
            rw [add_sq, sq_sqrt (by positivity), sq_sqrt (by positivity)]
            nlinarith [mul_nonneg (sqrt_nonneg (C / S.Delta κ 0)) (sqrt_nonneg (C / c_k))]
          have hdiv : √(C / S.Delta κ 0) ≤ C_pos2 / s := by
            dsimp only [C_pos2, s]
            rw [← sqrt_div (by positivity), div_div]
            exact sqrt_le_sqrt (div_le_div_of_nonneg_left hCpos.le
              (mul_pos (half_pos hd) (abs_pos.2 (sub_ne_zero.2 hgt.ne))) hΔ_lo)
          dsimp only [C_pos1]
          linarith
        rw [pairNorm_eq_sqrt2_pnorm hS (hsol.1 t).1 (hsol.1 t).2,
            pairNorm_eq_sqrt2_pnorm hS (hsol.1 0).1 (hsol.1 0).2]
        have hs2 : 0 ≤ √2 := sqrt_nonneg 2
        have hp0 := PairEvolution.pnorm_nonneg ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))
        calc √2 * PairEvolution.pnorm ((hsol.1 t).1.toLp (e t)) ((hsol.1 t).2.toLp (f t))
            ≤ √2 * (√(C / S.Delta κ 0 + C / c_k) *
                PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) :=
              mul_le_mul_of_nonneg_left h1 hs2
          _ ≤ √2 * ((C_pos1 + C_pos2 / s) *
                PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by gcongr
          _ = (C_pos1 + C_pos2 / s) *
                (√2 * PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by ring
      -- Take minimum of `C_lin1 + C_lin2 * |t|` and `C_pos1 + C_pos2 / s`
      have hmin_coeff : min (C_lin1 + C_lin2 * |t|) (C_pos1 + C_pos2 / s) ≤
          max C_uns C_st * (1 + |t| / (1 + |t| * s)) := by
        have hs_pos : 0 < s := sqrt_pos.2 (abs_pos.2 (sub_ne_zero.2 hgt.ne))
        set M1 := max C_lin1 C_pos1
        set M2 := max C_lin2 C_pos2
        have hmin_le : min (C_lin1 + C_lin2 * |t|) (C_pos1 + C_pos2 / s) ≤
            M1 + M2 * min |t| (1 / s) := by
          rw [mul_min_of_nonneg _ _ hM2_pos.le, add_min]
          refine min_le_min ?_ ?_
          · have h1 : C_lin1 ≤ M1 := le_max_left _ _
            have h2 : C_lin2 ≤ M2 := le_max_left _ _
            nlinarith [abs_nonneg t]
          · have h1 : C_pos1 ≤ M1 := le_max_right _ _
            have h2 : C_pos2 ≤ M2 := le_max_right _ _
            have h3 : C_pos2 / s ≤ M2 * (1 / s) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right h2 hs_pos.le
            linarith
        have hmin2 : min |t| (1 / s) ≤ 2 * (|t| / (1 + |t| * s)) :=
          min_le_two_div |t| s (abs_nonneg t) hs_pos.le (min |t| (1 / s))
            (min_le_left _ _) (fun _ => min_le_right _ _)
        have hC_st_le : C_st ≤ max C_uns C_st := le_max_right _ _
        have hnn : 0 ≤ |t| / (1 + |t| * s) := by positivity
        calc min (C_lin1 + C_lin2 * |t|) (C_pos1 + C_pos2 / s)
            ≤ M1 + M2 * (2 * (|t| / (1 + |t| * s))) :=
              hmin_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmin2 hM2_pos.le))
          _ = M1 + (2 * M2) * (|t| / (1 + |t| * s)) := by ring
          _ ≤ C_st * 1 + C_st * (|t| / (1 + |t| * s)) := by
              have : M1 ≤ C_st := hM1
              have : 2 * M2 ≤ C_st := hM2
              nlinarith
          _ = C_st * (1 + |t| / (1 + |t| * s)) := by ring
          _ ≤ max C_uns C_st * (1 + |t| / (1 + |t| * s)) :=
              mul_le_mul_of_nonneg_right hC_st_le (by positivity)
      have hboth : S.pairNorm (e t) (f t) ≤
          min (C_lin1 + C_lin2 * |t|) (C_pos1 + C_pos2 / s) * S.pairNorm (e 0) (f 0) := by
        rw [min_mul_of_nonneg _ _ (by unfold Shear.pairNorm; exact sqrt_nonneg _)]
        exact le_min hlin_bd hpos_bd
      exact hboth.trans (mul_le_mul_of_nonneg_right hmin_coeff
        (by unfold Shear.pairNorm; exact sqrt_nonneg _))

/-- **Corollary `c:frozen`, last sentence**: away from the two endpoints the separate
projections are bounded on the unstable side and the evolution is uniformly bounded on the
stable side. -/
theorem frozen_away (hS : GoodShear S c C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C' : ℝ,
      (∀ (κ z : ℝ) (q Pv : ℝ → ℝ), δ ≤ κ → κ ≤ S.lamC - δ → S.IsCritical κ 0 z q Pv →
        S.projNorm z q Pv ≤ C') ∧
      ∀ κ : ℝ, S.lamC + δ ≤ κ → S.EvolBound κ 0 (fun _ => C') := by
  have hcpos := hS.c_pos
  have hCpos := C_pos_of_goodShear hS
  have hcross := blocks_crossing hS 0 le_rfl
  change 0 < S.lamC ∧ S.Delta S.lamC 0 = 0 ∧
      (∀ κ, 0 < κ → S.Delta κ 0 = 0 → κ = S.lamC) ∧
      (∃ d, 0 < d ∧ HasDerivAt (fun κ => S.Delta κ 0) d S.lamC) ∧
      (∀ κ, 0 < κ → κ < S.lamC → S.Delta κ 0 < 0) ∧
      (∀ κ, S.lamC < κ → 0 < S.Delta κ 0) at hcross
  have hlamC : 0 < S.lamC := hcross.1
  -- Stable side constant (`κ ≥ S.lamC + δ`)
  have hΔ_st_pos : 0 < S.Delta (S.lamC + δ) 0 := hcross.2.2.2.2.2 (S.lamC + δ) (by linarith)
  set θ_st := min 1 ((S.lamC + δ) ^ 2)
  have hθ_st : 0 < θ_st := lt_min zero_lt_one (sq_pos_of_pos (by linarith))
  set c_kst := c * θ_st
  have hc_kst : 0 < c_kst := mul_pos hcpos hθ_st
  set C_st := √(C / S.Delta (S.lamC + δ) 0 + C / c_kst)
  -- Unstable side constant (`δ ≤ κ ≤ S.lamC - δ`)
  set M := S.mstar δ 0
  obtain ⟨cn, Cn, hcn, hnear⟩ := nearcrit hS M
  set Cn' := max Cn 1
  have hCn' : 0 < Cn' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- If `S.lamC ≤ δ`, the unstable range `[δ, S.lamC - δ]` is empty; use a safe positive denominator
  set Δ_un := if h : 0 < S.lamC - δ then |S.Delta (S.lamC - δ) 0| else 1
  have hΔ_un_pos : 0 < Δ_un := by
    dsimp only [Δ_un]
    split_ifs with h
    · exact abs_pos.2 (hcross.2.2.2.2.1 (S.lamC - δ) h (by linarith)).ne
    · exact zero_lt_one
  set C_un := (Cn' * √(C + M) / 2) * (Cn' / Δ_un + Cn')
  refine ⟨max C_un C_st, ?_, ?_⟩
  · -- Unstable side: `δ ≤ κ ≤ S.lamC - δ`
    intro κ z q Pv hκ_lo hκ_hi hcr
    have hκ_pos : 0 < κ := lt_of_lt_of_le hδ hκ_lo
    have hsub_pos : 0 < S.lamC - δ := lt_of_lt_of_le hκ_pos hκ_hi
    have hΔ_hi_neg : S.Delta (S.lamC - δ) 0 < 0 := hcross.2.2.2.2.1 (S.lamC - δ) hsub_pos (by linarith)
    have hΔ_le_hi : S.Delta κ 0 ≤ S.Delta (S.lamC - δ) 0 := Delta_mono hS hκ_pos hκ_hi le_rfl
    have hΔ_neg : S.Delta κ 0 < 0 := lt_of_le_of_lt hΔ_le_hi hΔ_hi_neg
    have hΔ_un_eq : Δ_un = |S.Delta (S.lamC - δ) 0| := dite_eq_left_of_eq_true (eq_true hsub_pos)
    have hΔ_abs_ge : Δ_un ≤ |S.Delta κ 0| := by
      rw [hΔ_un_eq, abs_of_neg hΔ_hi_neg, abs_of_neg hΔ_neg]; linarith
    have hm_le : S.mstar κ 0 ≤ M := by
      unfold Shear.mstar
      have hφ := (normSqφ_pos hS).le
      have hlog : log (1 / κ) ≤ log (1 / δ) :=
        log_le_log (div_pos zero_lt_one hκ_pos) (div_le_div_of_nonneg_left zero_le_one hδ hκ_lo)
      exact mul_le_mul_of_nonneg_left (max_le_max_right 0 hlog) (by positivity)
    have hΔ_abs_le : |S.Delta κ 0| ≤ C + M := by
      rw [abs_of_neg hΔ_neg]
      have hblk := goodShear_blocks_form hS hκ_pos le_rfl
      have hne : {a | ∃ e, S.L2 e ∧ S.ip e e = 1 ∧ a = S.ip e (S.opD κ 0 e) / (1 + 0)}.Nonempty :=
        ⟨S.ip S.u (S.opD κ 0 S.u) / (1 + 0), S.u, u_L2 hS, ip_u_u hS, rfl⟩
      have hge_low : -(C + S.mstar κ 0) ≤ S.Delta κ 0 := by
        refine le_csInf hne ?_
        rintro a ⟨e, he, hee, rfl⟩
        set ev : ShearL2 S := he.toLp e
        have he_ae : (ev : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] e := MemLp.coeFn_toLp _
        have hd_ge := hblk.d_ge ev
        rw [dBilin_eq_ip hS hκ_pos le_rfl, ipBilin_eq_ip hS,
          ip_congr_ae hS he_ae (opD_congr_ae hS κ 0 he_ae),
          ip_congr_ae hS he_ae he_ae, hee, mul_one] at hd_ge
        exact hd_ge
      linarith
    have ⟨⟨_, hz_hi⟩, ⟨_, hq_hi⟩, ⟨_, hP_hi⟩⟩ := hnear κ 0 z q Pv hκ_pos le_rfl hcr hm_le
    simp only [add_zero, mul_one, one_mul, div_one] at hz_hi hq_hi hP_hi
    have hCn_le : Cn ≤ Cn' := le_max_left _ _
    have hz_ub : z ≤ Cn' * √(C + M) := by
      calc z ≤ Cn * √|S.Delta κ 0| := hz_hi
        _ ≤ Cn' * √|S.Delta κ 0| := mul_le_mul_of_nonneg_right hCn_le (sqrt_nonneg _)
        _ ≤ Cn' * √(C + M) := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hΔ_abs_le) hCn'.le
    have hq_ub : S.ip q q ≤ Cn' / Δ_un := by
      calc S.ip q q ≤ Cn' / |S.Delta κ 0| :=
            hq_hi.trans (div_le_div_of_nonneg_right hCn_le (abs_nonneg _))
        _ ≤ Cn' / Δ_un := div_le_div_of_nonneg_left hCn'.le hΔ_un_pos hΔ_abs_ge
    have hP_ub : S.ip Pv Pv ≤ Cn' := hP_hi.trans hCn_le
    have hsum_nn : 0 ≤ S.ip q q + S.ip Pv Pv := by
      have hqnn : 0 ≤ S.ip q q := by
        rw [← ip_congr_ae hS (MemLp.coeFn_toLp hcr.q_L2) (MemLp.coeFn_toLp hcr.q_L2),
          ip_self_eq_two_norm_sq hS]; positivity
      have hPnn : 0 ≤ S.ip Pv Pv := by
        rw [← ip_congr_ae hS (MemLp.coeFn_toLp hcr.P_L2) (MemLp.coeFn_toLp hcr.P_L2),
          ip_self_eq_two_norm_sq hS]; positivity
      linarith
    refine le_trans ?_ (le_max_left _ _)
    unfold Shear.projNorm
    calc z / 2 * (S.ip q q + S.ip Pv Pv)
        ≤ (Cn' * √(C + M) / 2) * (Cn' / Δ_un + Cn') :=
          mul_le_mul (by linarith) (by linarith) hsum_nn (by positivity)
      _ = C_un := rfl
  · -- Stable side: `S.lamC + δ ≤ κ`
    intro κ hκ e f hsol t
    have hκ_pos : 0 < κ := by linarith
    have hΔ_ge : S.Delta (S.lamC + δ) 0 ≤ S.Delta κ 0 :=
      Delta_mono hS (by linarith) hκ le_rfl
    have hweak := isPairSol_to_weak hS hκ_pos le_rfl hsol
    have hD_sym := opD_clm_symm hS hκ_pos le_rfl
    have hK_sym := opK_clm_symm hS hκ_pos le_rfl
    have hblk := goodShear_blocks_form hS hκ_pos le_rfl
    have hD_ge : ∀ x : ShearL2 S,
        S.Delta (S.lamC + δ) 0 * ‖x‖ ^ 2 ≤ ⟪x, opD_clm hS hκ_pos le_rfl x⟫ := fun x => by
      have h1 := inner_opD_ge_Delta hS hκ_pos le_rfl x
      rw [add_zero, one_mul] at h1
      exact le_trans (mul_le_mul_of_nonneg_right hΔ_ge (sq_nonneg _)) h1
    have hD_le : ∀ x : ShearL2 S, ⟪x, opD_clm hS hκ_pos le_rfl x⟫ ≤ C * ‖x‖ ^ 2 := fun x => by
      have h1 := hblk.d_le x
      rw [dBilin_eq_ip hS hκ_pos le_rfl, ipBilin_eq_ip hS, add_zero, div_one,
        ← ip_congr_ae hS EventuallyEq.rfl (opD_clm_coeFn hS hκ_pos le_rfl x),
        ip_self_eq_two_norm_sq hS, ip_eq_two_inner hS] at h1
      linarith
    have hϑ_ge : θ_st ≤ vartheta κ 0 := by
      unfold vartheta ell
      have h1 : 1 ≤ 1 + max (log (1 / κ)) 0 := by linarith [le_max_right (log (1 / κ)) 0]
      have h2 : (S.lamC + δ) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by linarith) hκ 2
      have h3 : (S.lamC + δ) ^ 2 ≤ 0 + κ ^ 2 * (1 + max (log (1 / κ)) 0) := by nlinarith
      exact min_le_min le_rfl h3
    have hK_ge : ∀ y : ShearL2 S, c_kst * ‖y‖ ^ 2 ≤ ⟪y, opK_clm hS hκ_pos le_rfl y⟫ := fun y => by
      have h1 := hblk.k_ge y
      rw [kBilin_eq_ip hS hκ_pos le_rfl, ipBilin_eq_ip hS, add_zero, div_one,
        ← ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ_pos le_rfl y),
        ip_self_eq_two_norm_sq hS, ip_eq_two_inner hS] at h1
      have h2 : c_kst * ‖y‖ ^ 2 ≤ c * vartheta κ 0 * ‖y‖ ^ 2 := by
        dsimp only [c_kst]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hϑ_ge hcpos.le) (sq_nonneg _)
      linarith
    have hK_le : ∀ y : ShearL2 S, ⟪y, opK_clm hS hκ_pos le_rfl y⟫ ≤ C * ‖y‖ ^ 2 := fun y => by
      have h1 := hblk.k_le y
      rw [kBilin_eq_ip hS hκ_pos le_rfl, ipBilin_eq_ip hS, add_zero, div_one,
        ← ip_congr_ae hS EventuallyEq.rfl (opK_clm_coeFn hS hκ_pos le_rfl y),
        ip_self_eq_two_norm_sq hS, ip_eq_two_inner hS] at h1
      linarith
    have hbd := PairEvolution.pos_evol_bound hΔ_st_pos hc_kst hCpos.le hD_sym hK_sym
      hD_ge hD_le hK_ge hK_le hweak t
    rw [pairNorm_eq_sqrt2_pnorm hS (hsol.1 t).1 (hsol.1 t).2,
        pairNorm_eq_sqrt2_pnorm hS (hsol.1 0).1 (hsol.1 0).2]
    have hs2 : 0 ≤ √2 := sqrt_nonneg 2
    have hp0 := PairEvolution.pnorm_nonneg ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))
    calc √2 * PairEvolution.pnorm ((hsol.1 t).1.toLp (e t)) ((hsol.1 t).2.toLp (f t))
        ≤ √2 * (C_st * PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) :=
          mul_le_mul_of_nonneg_left hbd hs2
      _ ≤ √2 * (max C_un C_st * PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by
          gcongr; exact le_max_right _ _
      _ = max C_un C_st * (√2 * PairEvolution.pnorm ((hsol.1 0).1.toLp (e 0)) ((hsol.1 0).2.toLp (f 0))) := by
          ring

/-- The Schur-complement pencil `M(κ, ξ) = D₀(κ, 0) + ξ K₀(κ, 0)⁻¹` and its scalar Schur
complement `pencilSchur(κ, ξ) = S(M(κ, ξ))` for `B = 0`. -/
private noncomputable def pencilB0 (hS : GoodShear S c C) (κ ξ : ℝ) :
    ShearL2 S →L[ℝ] ShearL2 S :=
  opD0_tot hS 0 le_rfl κ + ξ • (opK0_tot hS 0 le_rfl κ).inverse

private noncomputable def pencilSchur (hS : GoodShear S c C) (p : ℝ × ℝ) : ℝ :=
  SchurSpectral.schurVal (uUnit hS) (pencilB0 hS p.1 p.2)

private lemma pencilB0_symm (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ)
    (x y : ShearL2 S) : ⟪x, pencilB0 hS κ ξ y⟫ = ⟪pencilB0 hS κ ξ x, y⟫ := by
  have hϑ : 0 < vartheta κ 0 := vartheta_pos hκ le_rfl
  have hKinv_sym := SchurSpectral.coercive_inverse_symm (mul_pos hS.c_pos hϑ)
    (opK0_lo hS hκ le_rfl) (opK0_symm hS hκ le_rfl)
  simp only [pencilB0, opD0_tot, opK0_tot, dite_eq_left_of_eq_true (eq_true hκ), add_apply, smul_apply,
    inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, conj_trivial,
    opD0_symm hS hκ le_rfl, hKinv_sym]

private lemma pencilB0_coerc (hS : GoodShear S c C) {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 ≤ ξ)
    (x : ShearL2 S) (hx : ⟪uUnit hS, x⟫ = 0) :
    c * ‖x‖ ^ 2 ≤ ⟪x, pencilB0 hS κ ξ x⟫ := by
  have hϑ : 0 < vartheta κ 0 := vartheta_pos hκ le_rfl
  have hKinv_nn := SchurSpectral.coercive_inverse_nonneg (mul_pos hS.c_pos hϑ) (opK0_lo hS hκ le_rfl) x
  simp only [pencilB0, opD0_tot, opK0_tot, dite_eq_left_of_eq_true (eq_true hκ), add_apply, smul_apply,
    inner_add_right, inner_smul_right]
  nlinarith [opD0_coerc hS hκ le_rfl x hx]

private lemma contDiffAt_pencilB0 (hS : GoodShear S c C) {κ : ℝ} (hκ : 0 < κ) (ξ : ℝ) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => pencilB0 hS p.1 p.2) (κ, ξ) := by
  have hϑ : 0 < vartheta κ 0 := vartheta_pos hκ le_rfl
  have hKinv : (opK0_tot hS 0 le_rfl κ).IsInvertible := by
    dsimp only [opK0_tot]; rw [dite_eq_left_of_eq_true (eq_true hκ)]
    exact SchurSpectral.coercive_isInvertible (mul_pos hS.c_pos hϑ) (opK0_lo hS hκ le_rfl)
  have hD_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => opD0_tot hS 0 le_rfl p.1) (κ, ξ) :=
    (contDiffAt_opD0_tot hS le_rfl hκ).comp (κ, ξ) contDiffAt_fst
  have hK_inv_cd : ContDiffAt ℝ 2 (fun x : ℝ => (opK0_tot hS 0 le_rfl x).inverse) κ :=
    hKinv.contDiffAt_map_inverse.comp κ (contDiffAt_opK0_tot hS le_rfl hκ)
  have hK_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (opK0_tot hS 0 le_rfl p.1).inverse) (κ, ξ) :=
    hK_inv_cd.comp (κ, ξ) contDiffAt_fst
  exact hD_cd.add (contDiffAt_snd.smul hK_cd)

private lemma contDiffAt_pencilSchur (hS : GoodShear S c C) {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 ≤ ξ) :
    ContDiffAt ℝ 2 (pencilSchur hS) (κ, ξ) :=
  (SchurSpectral.contDiffAt_schurVal hS.c_pos (pencilB0_coerc hS hκ hξ)).comp (κ, ξ)
    (contDiffAt_pencilB0 hS hκ ξ)

private lemma pencilSchur_eq_zero_of_isCritical (hS : GoodShear S c C) {κ z : ℝ} {q Pv : ℝ → ℝ}
    (hκ : 0 < κ) (hcr : S.IsCritical κ 0 z q Pv) :
    pencilSchur hS (κ, z ^ 2) = 0 := by
  set u := uUnit hS
  have hu : ‖u‖ = 1 := norm_uUnit hS
  have hϑ : 0 < vartheta κ 0 := vartheta_pos hκ le_rfl
  set qL : ShearL2 S := hcr.q_L2.toLp q
  set PL : ShearL2 S := hcr.P_L2.toLp Pv
  have hq_ae : (qL : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] q := MemLp.coeFn_toLp _
  have hP_ae : (PL : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] Pv := MemLp.coeFn_toLp _
  have hDq : opD0 hS hκ le_rfl qL = (-z) • PL := by
    apply Lp.ext
    have hD0_eq : opD0 hS hκ le_rfl = opD_clm hS hκ le_rfl := by
      dsimp only [opD0]; simp
    rw [hD0_eq]
    calc ((opD_clm hS hκ le_rfl qL : ShearL2 S) : ℝ → ℝ)
        =ᵐ[volume.restrict S.P.Eplus] S.opD κ 0 qL := opD_clm_coeFn hS hκ le_rfl qL
      _ =ᵐ[volume.restrict S.P.Eplus] S.opD κ 0 q := opD_congr_ae hS κ 0 hq_ae
      _ =ᵐ[volume.restrict S.P.Eplus] fun y => -z * Pv y := hcr.eqD
      _ =ᵐ[volume.restrict S.P.Eplus] fun y => (-z) * PL y := hP_ae.symm.mono fun y hy => by dsimp only; rw [hy]
      _ =ᵐ[volume.restrict S.P.Eplus] _ := (Lp.coeFn_smul (-z) PL).symm
  have hKP : opK0 hS hκ le_rfl PL = z • qL := by
    apply Lp.ext
    have hK0_eq : opK0 hS hκ le_rfl = opK_clm hS hκ le_rfl := by
      dsimp only [opK0]; simp
    rw [hK0_eq]
    calc ((opK_clm hS hκ le_rfl PL : ShearL2 S) : ℝ → ℝ)
        =ᵐ[volume.restrict S.P.Eplus] S.opK κ 0 PL := opK_clm_coeFn hS hκ le_rfl PL
      _ =ᵐ[volume.restrict S.P.Eplus] S.opK κ 0 Pv := opK_congr_ae hS κ 0 hP_ae
      _ =ᵐ[volume.restrict S.P.Eplus] fun y => z * q y := hcr.eqK
      _ =ᵐ[volume.restrict S.P.Eplus] fun y => z * qL y := hq_ae.symm.mono fun y hy => by dsimp only; rw [hy]
      _ =ᵐ[volume.restrict S.P.Eplus] _ := (Lp.coeFn_smul z qL).symm
  have hPL_eq : PL = z • (opK0 hS hκ le_rfl).inverse qL := by
    have h1 := congrArg (opK0 hS hκ le_rfl).inverse hKP
    rw [SchurSpectral.coercive_inverse_apply (mul_pos hS.c_pos hϑ) (opK0_lo hS hκ le_rfl), map_smul] at h1
    exact h1
  set M := pencilB0 hS κ (z ^ 2)
  have hMq : M qL = 0 := by
    simp only [M, pencilB0, opD0_tot, opK0_tot, dite_eq_left_of_eq_true (eq_true hκ), add_apply, smul_apply,
      hDq, hPL_eq, smul_smul]
    have hneg : -z * z + z ^ 2 = 0 := by ring
    rw [← add_smul, hneg, zero_smul]
  have hM_sym := pencilB0_symm hS hκ (z ^ 2)
  have hM_co := pencilB0_coerc hS hκ (sq_nonneg z)
  set α := ⟪u, qL⟫
  have hα_pos : 0 < α := by
    have h1 := ip_u_eq_sqrt2_inner hS qL
    rw [ip_congr_ae hS EventuallyEq.rfl hq_ae] at h1
    have hs2 : 0 < √2 := sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)
    nlinarith [hcr.sign]
  set q₁ := (SchurSpectral.Uperp u).orthogonalProjectionOnto qL
  set v := SchurSpectral.schurVec u M
  have hq1_eq : q₁ + α • v = 0 := by
    have h0 : ⟪q₁ + α • v, SchurSpectral.block11 u M (q₁ + α • v)⟫ = 0 := by
      have hdecomp := SchurSpectral.decomp_u_Uperp hu qL
      have h1 : SchurSpectral.block11 u M (q₁ + α • v) = 0 := by
        have hv_eq : SchurSpectral.block11 u M v = SchurSpectral.block10 u M :=
          SchurSpectral.coercive_apply_inverse hS.c_pos (SchurSpectral.block11_coercive hM_co) _
        rw [map_add, map_smul, hv_eq]
        have hproj : (SchurSpectral.Uperp u).orthogonalProjectionOnto (M qL) = 0 := by
          rw [hMq, map_zero]
        have hproj_exp : (SchurSpectral.Uperp u).orthogonalProjectionOnto (M qL) =
            α • SchurSpectral.block10 u M + SchurSpectral.block11 u M q₁ := by
          conv_lhs => rw [hdecomp]
          rw [map_add, map_smul, map_add, map_smul]
          rfl
        rw [hproj_exp] at hproj
        rw [add_comm] at hproj
        exact hproj
      rw [h1, inner_zero_right]
    have hco := SchurSpectral.block11_coercive hM_co (q₁ + α • v)
    have hnorm0 : ‖q₁ + α • v‖ ^ 2 ≤ 0 := by nlinarith [hS.c_pos]
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg (q₁ + α • v)])
  have hsplit := SchurSpectral.quad_split hu hS.c_pos hM_sym hM_co qL
  rw [hMq, inner_zero_right, hq1_eq, map_zero, inner_zero_right, add_zero] at hsplit
  have hα2 : α ^ 2 ≠ 0 := (sq_pos_of_pos hα_pos).ne'
  exact (mul_eq_zero.1 hsplit.symm).resolve_right hα2

private lemma isCritical_of_pencilSchur_eq_zero (hS : GoodShear S c C) {κ μ : ℝ}
    (hκ : 0 < κ) (hμ : 0 < μ) (h0 : pencilSchur hS (κ, μ ^ 2) = 0) :
    ∃ q Pv, S.IsCritical κ 0 μ q Pv := by
  set u := uUnit hS
  have hu : ‖u‖ = 1 := norm_uUnit hS
  have hϑ : 0 < vartheta κ 0 := vartheta_pos hκ le_rfl
  have hCpos := C_pos_of_goodShear hS
  set M := pencilB0 hS κ (μ ^ 2)
  have hM_sym := pencilB0_symm hS hκ (μ ^ 2)
  have hM_co := pencilB0_coerc hS hκ (sq_nonneg μ)
  set e := SchurSpectral.schurMode u M
  have he_ne : e ≠ 0 := SchurSpectral.schurMode_ne_zero hu M
  have hMe : M e = 0 := by
    have h1 := SchurSpectral.apply_schurMode hu hS.c_pos hM_sym hM_co
    change M e = pencilSchur hS (κ, μ ^ 2) • u at h1
    rw [h0, zero_smul] at h1
    exact h1
  set Kinv := (opK0 hS hκ le_rfl).inverse
  set P_raw := μ • Kinv e
  have hDe : opD0 hS hκ le_rfl e = (-μ) • P_raw := by
    have h1 : opD0 hS hκ le_rfl e + μ ^ 2 • Kinv e = 0 := by
      simpa only [M, pencilB0, opD0_tot, opK0_tot, dite_eq_left_of_eq_true (eq_true hκ), add_apply,
        smul_apply] using hMe
    have h2 : opD0 hS hκ le_rfl e = -(μ ^ 2 • Kinv e) := eq_neg_of_add_eq_zero_left h1
    rw [h2]
    dsimp only [P_raw]
    rw [smul_smul, ← neg_smul]
    congr 1; ring
  have hKP : opK0 hS hκ le_rfl P_raw = μ • e := by
    dsimp only [P_raw]
    rw [map_smul, SchurSpectral.coercive_apply_inverse (mul_pos hS.c_pos hϑ) (opK0_lo hS hκ le_rfl)]
  have hKinv_pos : 0 < ⟪e, Kinv e⟫ := by
    have hlo := SchurSpectral.coercive_inverse_lower (mul_pos hS.c_pos hϑ) hCpos
      (opK0_lo hS hκ le_rfl) (opK0_symm hS hκ le_rfl) (opK0_hi hS hκ le_rfl) e
    have he2 : 0 < ‖e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 he_ne)
    have : 0 < (1 / C) * ‖e‖ ^ 2 := by positivity
    linarith
  have hD_neg : ⟪e, opD0 hS hκ le_rfl e⟫ < 0 := by
    rw [hDe]
    dsimp only [P_raw]
    rw [smul_smul, inner_smul_right]
    have : -μ * μ = -(μ ^ 2) := by ring
    rw [this]; nlinarith [sq_pos_of_pos hμ]
  set s : ℝ := 1 / √(-2 * ⟪e, opD0 hS hκ le_rfl e⟫)
  have hs_pos : 0 < s := by
    have : 0 < -2 * ⟪e, opD0 hS hκ le_rfl e⟫ := by linarith
    positivity
  set qL : ShearL2 S := s • e
  set PL : ShearL2 S := s • P_raw
  refine ⟨(qL : ℝ → ℝ), (PL : ℝ → ℝ), ?_⟩
  refine
    { z_pos := hμ
      q_L2 := Lp.memLp qL
      P_L2 := Lp.memLp PL
      eqD := ?_
      eqK := ?_
      norm := ?_
      sign := ?_ }
  · have hD_eq : opD_clm hS hκ le_rfl qL = (-μ) • PL := by
      have hD0_eq : opD0 hS hκ le_rfl = opD_clm hS hκ le_rfl := by dsimp only [opD0]; simp
      rw [← hD0_eq]; dsimp only [qL, PL]; rw [map_smul, hDe, smul_comm]
    have hcoe := opD_clm_coeFn hS hκ le_rfl qL
    rw [hD_eq] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_smul (-μ) PL)
  · have hK_eq : opK_clm hS hκ le_rfl PL = μ • qL := by
      have hK0_eq : opK0 hS hκ le_rfl = opK_clm hS hκ le_rfl := by dsimp only [opK0]; simp
      rw [← hK0_eq]; dsimp only [qL, PL]; rw [map_smul, hKP, smul_comm]
    have hcoe := opK_clm_coeFn hS hκ le_rfl PL
    rw [hK_eq] at hcoe
    exact hcoe.symm.trans (Lp.coeFn_smul μ qL)
  · have h1 := inner_opD0_eq hS hκ le_rfl qL qL
    rw [add_zero, div_one] at h1
    rw [← h1]
    dsimp only [qL]
    rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
    dsimp only [s]
    have hpos2 : 0 < -2 * ⟪e, opD0 hS hκ le_rfl e⟫ := by linarith
    have hsq : √(-(2 * ⟪e, opD0 hS hκ le_rfl e⟫)) ^ 2 = -(2 * ⟪e, opD0 hS hκ le_rfl e⟫) :=
      sq_sqrt (by linarith)
    have hrew : -2 * ⟪e, opD0 hS hκ le_rfl e⟫ = -(2 * ⟪e, opD0 hS hκ le_rfl e⟫) := by ring
    rw [hrew]
    field_simp [(sqrt_pos.2 (by linarith : 0 < -(2 * ⟪e, opD0 hS hκ le_rfl e⟫))).ne']
    rw [hsq]; ring
  · rw [ip_u_eq_sqrt2_inner hS]
    dsimp only [qL]
    rw [inner_smul_right, SchurSpectral.inner_u_schurMode hu M]
    positivity

private lemma hasDerivAt_pencilSchur_snd (hS : GoodShear S c C) {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 ≤ ξ) :
    HasDerivAt (fun s => pencilSchur hS (κ, s))
      ⟪SchurSpectral.schurMode (uUnit hS) (pencilB0 hS κ ξ),
        (opK0 hS hκ le_rfl).inverse (SchurSpectral.schurMode (uUnit hS) (pencilB0 hS κ ξ))⟫ ξ := by
  have hu : ‖uUnit hS‖ = 1 := norm_uUnit hS
  have hsym : ∀ᶠ s in 𝓝 ξ, ∀ v w : ShearL2 S,
      ⟪v, pencilB0 hS κ s w⟫ = ⟪pencilB0 hS κ s v, w⟫ :=
    Eventually.of_forall fun s => pencilB0_symm hS hκ s
  have hco := pencilB0_coerc hS hκ hξ
  have hdT : HasDerivAt (fun s : ℝ => pencilB0 hS κ s) (opK0 hS hκ le_rfl).inverse ξ := by
    rw [hasDerivAt_iff_isLittleO]
    have hzero : (fun s : ℝ => pencilB0 hS κ s - pencilB0 hS κ ξ - (s - ξ) • (opK0 hS hκ le_rfl).inverse) = 0 := by
      ext s x
      simp only [pencilB0, opK0_tot, dite_eq_left_of_eq_true (eq_true hκ), Pi.zero_apply,
        zero_apply, add_apply, sub_apply, smul_apply, sub_smul]
      abel_nf; rfl
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  exact SchurSpectral.hasDerivAt_schurVal hu hS.c_pos hsym hco hdT

/-- Simple isolated eigenvalues depend smoothly on `κ > 0` (line 1377); we only record the
continuity of `z(κ, 0)` on the interval of instability. -/
theorem zOf_continuousOn (hS : GoodShear S c C) :
    ContinuousOn (fun κ => S.zOf κ 0) (Ioo 0 S.lamC) := by
  have hCpos := C_pos_of_goodShear hS
  have hcross := blocks_crossing hS 0 le_rfl
  intro κ₀ hκ₀
  refine ContinuousAt.continuousWithinAt ?_
  set Ψ : ℝ → ℝ → ℝ := fun κ ξ =>
    if 0 < κ then
      if 0 ≤ ξ then pencilSchur hS (κ, ξ) else pencilSchur hS (κ, 0) + ξ
    else ξ
  have hΨ_cont : ∀ ξ : ℝ, ContinuousAt (fun κ => Ψ κ ξ) κ₀ := by
    intro ξ
    have hev : (fun κ => Ψ κ ξ) =ᶠ[𝓝 κ₀] fun κ =>
        if 0 ≤ ξ then pencilSchur hS (κ, ξ) else pencilSchur hS (κ, 0) + ξ := by
      filter_upwards [Ioi_mem_nhds hκ₀.1] with κ hκ
      have hκ' : 0 < κ := hκ
      simp only [Ψ, hκ', ↓reduceIte]
    refine ContinuousAt.congr ?_ hev.symm
    by_cases hξ : 0 ≤ ξ
    · simp only [hξ, ↓reduceIte]
      have hcd := (contDiffAt_pencilSchur hS hκ₀.1 hξ).continuousAt
      have hpair : ContinuousAt (fun κ : ℝ => (κ, ξ)) κ₀ := continuousAt_id.prodMk continuousAt_const
      exact ContinuousAt.comp (f := fun κ : ℝ => (κ, ξ)) (g := pencilSchur hS) hcd hpair
    · simp only [hξ, ↓reduceIte]
      have hcd := (contDiffAt_pencilSchur hS hκ₀.1 le_rfl).continuousAt
      have hpair : ContinuousAt (fun κ : ℝ => (κ, (0 : ℝ))) κ₀ := continuousAt_id.prodMk continuousAt_const
      exact (ContinuousAt.comp (f := fun κ : ℝ => (κ, (0 : ℝ))) (g := pencilSchur hS) hcd hpair).add continuousAt_const
  have hΨ_mono : ∀ κ, ∀ ξ₁ ξ₂, ξ₁ < ξ₂ → Ψ κ ξ₁ < Ψ κ ξ₂ := by
    intro κ ξ₁ ξ₂ hlt
    by_cases hκ : 0 < κ
    · simp only [Ψ, hκ, ↓reduceIte]
      have hϑ : 0 < vartheta κ 0 := vartheta_pos hκ le_rfl
      have hinc : ∀ a b : ℝ, 0 ≤ a → a < b → pencilSchur hS (κ, a) < pencilSchur hS (κ, b) := by
        intro a b ha hab
        obtain ⟨t, ht, hsl⟩ := exists_hasDerivAt_eq_slope (fun s => pencilSchur hS (κ, s))
          (fun t => ⟪SchurSpectral.schurMode (uUnit hS) (pencilB0 hS κ t),
            (opK0 hS hκ le_rfl).inverse (SchurSpectral.schurMode (uUnit hS) (pencilB0 hS κ t))⟫)
          hab
          (fun t ht => (hasDerivAt_pencilSchur_snd hS hκ (ha.trans ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => hasDerivAt_pencilSchur_snd hS hκ (ha.trans ht.1.le))
        have he_ne := SchurSpectral.schurMode_ne_zero (norm_uUnit hS) (pencilB0 hS κ t)
        have hpos_d : 0 < ⟪SchurSpectral.schurMode (uUnit hS) (pencilB0 hS κ t),
            (opK0 hS hκ le_rfl).inverse (SchurSpectral.schurMode (uUnit hS) (pencilB0 hS κ t))⟫ := by
          have hlo := SchurSpectral.coercive_inverse_lower (mul_pos hS.c_pos hϑ) hCpos
            (opK0_lo hS hκ le_rfl) (opK0_symm hS hκ le_rfl) (opK0_hi hS hκ le_rfl)
            (SchurSpectral.schurMode (uUnit hS) (pencilB0 hS κ t))
          have hne2 : 0 < ‖SchurSpectral.schurMode (uUnit hS) (pencilB0 hS κ t)‖ ^ 2 :=
            sq_pos_of_pos (norm_pos_iff.2 he_ne)
          have : 0 < (1 / C) * ‖SchurSpectral.schurMode (uUnit hS) (pencilB0 hS κ t)‖ ^ 2 := by positivity
          linarith
        have hpos_sl : 0 < (pencilSchur hS (κ, b) - pencilSchur hS (κ, a)) / (b - a) := hsl ▸ hpos_d
        have hnum := (div_pos_iff_of_pos_right (sub_pos.2 hab)).1 hpos_sl
        linarith
      by_cases h1 : 0 ≤ ξ₁ <;> by_cases h2 : 0 ≤ ξ₂
      · simp only [h1, h2, ↓reduceIte]; exact hinc ξ₁ ξ₂ h1 hlt
      · exfalso; linarith
      · simp only [h1, h2, ↓reduceIte]; push Not at h1
        rcases eq_or_lt_of_le h2 with rfl | h2pos
        · linarith
        · linarith [hinc 0 ξ₂ le_rfl h2pos]
      · simp only [h1, h2, ↓reduceIte]; linarith
    · simp only [Ψ, hκ, ↓reduceIte]; exact hlt
  have hroot : ∀ᶠ κ in 𝓝 κ₀, Ψ κ ((S.zOf κ 0) ^ 2) = 0 := by
    filter_upwards [Ioo_mem_nhds hκ₀.1 hκ₀.2] with κ hκ
    have hΔ : S.Delta κ 0 < 0 := hcross.2.2.2.2.1 κ hκ.1 hκ.2
    obtain ⟨z, q, Pv, hcr⟩ := (critical_iff hS κ 0 hκ.1 le_rfl).2 hΔ
    have hz_eq : S.zOf κ 0 = z := zOf_eq hS κ 0 hκ.1 le_rfl hcr
    simp only [Ψ, hκ.1, sq_nonneg, ↓reduceIte, hz_eq]
    exact pencilSchur_eq_zero_of_isCritical hS hκ.1 hcr
  have hsq_cont : ContinuousAt (fun κ => (S.zOf κ 0) ^ 2) κ₀ :=
    SchurSpectral.continuousAt_unique_root hΨ_cont hΨ_mono hroot
  have hsqrt_cont : ContinuousAt (fun κ => √((S.zOf κ 0) ^ 2)) κ₀ := hsq_cont.sqrt
  refine hsqrt_cont.congr ?_
  filter_upwards [Ioo_mem_nhds hκ₀.1 hκ₀.2] with κ hκ
  have hΔ : S.Delta κ 0 < 0 := hcross.2.2.2.2.1 κ hκ.1 hκ.2
  obtain ⟨z, q, Pv, hcr⟩ := (critical_iff hS κ 0 hκ.1 le_rfl).2 hΔ
  have hz_eq : S.zOf κ 0 = z := zOf_eq hS κ 0 hκ.1 le_rfl hcr
  rw [hz_eq, sqrt_sq hcr.z_pos.le]

/-- **The tuning (e:tuning)**: `λ_f = λ_c - c_* μ² + O(μ⁴)` with `z(λ_f, 0) = μ`, so that the mode
`k = 1` has growth rate exactly `h = λ_f μ`. -/
theorem tuning (hS : GoodShear S c C) :
    ∃ cstar C' μ₀ : ℝ, 0 < cstar ∧ 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      ∃ lamf : ℝ, 0 < lamf ∧ lamf < S.lamC ∧
        |lamf - (S.lamC - cstar * μ ^ 2)| ≤ C' * μ ^ 4 ∧
        ∃ q Pv, S.IsCritical lamf 0 μ q Pv := by
  have hCpos := C_pos_of_goodShear hS
  have hcross := blocks_crossing hS 0 le_rfl
  set lc := S.lamC
  have hlc : 0 < lc := hcross.1
  have hΔlc : S.Delta lc 0 = 0 := hcross.2.1
  have hu : ‖uUnit hS‖ = 1 := norm_uUnit hS
  have hϑlc : 0 < vartheta lc 0 := vartheta_pos hlc le_rfl
  have hM0_tot : ∀ κ : ℝ, pencilB0 hS κ 0 = opD0_tot hS 0 le_rfl κ := fun κ => by
    apply ContinuousLinearMap.ext; intro x
    simp [pencilB0]
  -- Step 1: `pencilSchur hS (lc, 0) = 0`
  have hF0 : pencilSchur hS (lc, 0) = 0 := by
    have hS_nn : 0 ≤ SchurSpectral.schurVal (uUnit hS) (opD0 hS hlc le_rfl) := by
      rw [SchurSpectral.schurVal_nonneg_iff hu hS.c_pos (opD0_symm hS hlc le_rfl) (opD0_coerc hS hlc le_rfl)]
      have h1 := (le_delta_iff hS hlc le_rfl (lam := 0)).2 hΔlc.ge
      simpa only [zero_mul] using h1
    have hS_zero : SchurSpectral.schurVal (uUnit hS) (opD0 hS hlc le_rfl) = 0 := by
      by_contra hne
      have hpos : 0 < SchurSpectral.schurVal (uUnit hS) (opD0 hS hlc le_rfl) :=
        lt_of_le_of_ne hS_nn (Ne.symm hne)
      set v := SchurSpectral.schurVec (uUnit hS) (opD0 hS hlc le_rfl)
      set c₀ := min (SchurSpectral.schurVal (uUnit hS) (opD0 hS hlc le_rfl) / (2 * (1 + 2 * ‖v‖ ^ 2))) (c / 2)
      have hc₀ : 0 < c₀ := lt_min (by positivity) (half_pos hS.c_pos)
      have hlow : ∀ x : ShearL2 S, c₀ * ‖x‖ ^ 2 ≤ ⟪x, opD0 hS hlc le_rfl x⟫ := fun x => by
        have hq := SchurSpectral.quad_split hu hS.c_pos (opD0_symm hS hlc le_rfl) (opD0_coerc hS hlc le_rfl) x
        set α := ⟪uUnit hS, x⟫
        set x₁ := (SchurSpectral.Uperp (uUnit hS)).orthogonalProjectionOnto x
        have hco := SchurSpectral.block11_coercive (opD0_coerc hS hlc le_rfl) (x₁ + α • v)
        have hnorm := SchurSpectral.norm_sq_decomp hu x
        have hx₁_le : ‖x₁‖ ^ 2 ≤ 2 * ‖x₁ + α • v‖ ^ 2 + 2 * α ^ 2 * ‖v‖ ^ 2 := by
          have htri : ‖x₁‖ ≤ ‖x₁ + α • v‖ + ‖α • v‖ := by
            have := norm_sub_le (x₁ + α • v) (α • v); rwa [add_sub_cancel_right] at this
          rw [norm_smul, Real.norm_eq_abs] at htri
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (‖x₁ + α • v‖ - |α| * ‖v‖), sq_abs α]
        have h1 : c₀ ≤ SchurSpectral.schurVal (uUnit hS) (opD0 hS hlc le_rfl) / (2 * (1 + 2 * ‖v‖ ^ 2)) :=
          min_le_left _ _
        have h2 : c₀ ≤ c / 2 := min_le_right _ _
        have h3 : c₀ * (1 + 2 * ‖v‖ ^ 2) ≤ SchurSpectral.schurVal (uUnit hS) (opD0 hS hlc le_rfl) / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + 2 * ‖v‖ ^ 2))).1 h1; linarith
        nlinarith [sq_nonneg α, sq_nonneg ‖x₁ + α • v‖, sq_nonneg ‖v‖]
      linarith [(le_delta_iff hS hlc le_rfl).1 hlow]
    dsimp only [pencilSchur]
    rw [hM0_tot lc]
    dsimp only [opD0_tot]
    rw [dite_eq_left_of_eq_true (eq_true hlc)]
    exact hS_zero
  -- Step 2: `ContDiffAt ℝ 2` and strictly positive partial derivatives `a, b > 0` at `(lc, 0)`
  have hC2 : ContDiffAt ℝ 2 (pencilSchur hS) (lc, 0) := contDiffAt_pencilSchur hS hlc le_rfl
  set e₀ := SchurSpectral.schurMode (uUnit hS) (opD0 hS hlc le_rfl)
  have he₀_ne : e₀ ≠ 0 := SchurSpectral.schurMode_ne_zero hu _
  set a := ⟪e₀, opD1_tot hS 0 lc e₀⟫
  have ha_pos : 0 < a := inner_opD1_pos hS le_rfl hlc he₀_ne
  set b := ⟪e₀, (opK0 hS hlc le_rfl).inverse e₀⟫
  have hb_pos : 0 < b := by
    have hlo := SchurSpectral.coercive_inverse_lower (mul_pos hS.c_pos hϑlc) hCpos
      (opK0_lo hS hlc le_rfl) (opK0_symm hS hlc le_rfl) (opK0_hi hS hlc le_rfl) e₀
    have he2 : 0 < ‖e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 he₀_ne)
    have : 0 < (1 / C) * ‖e₀‖ ^ 2 := by positivity
    linarith
  have hd1 : HasDerivAt (fun κ => pencilSchur hS (κ, 0)) a lc := by
    have heq : (fun κ => pencilSchur hS (κ, 0)) = fun κ => SchurSpectral.schurVal (uUnit hS) (opD0_tot hS 0 le_rfl κ) := by
      ext κ; dsimp only [pencilSchur]; rw [hM0_tot κ]
    rw [heq]
    have hsym : ∀ᶠ x in 𝓝 lc, ∀ v w : ShearL2 S,
        ⟪v, opD0_tot hS 0 le_rfl x w⟫ = ⟪opD0_tot hS 0 le_rfl x v, w⟫ := by
      filter_upwards [Ioi_mem_nhds hlc] with x hx v w
      have hx' : 0 < x := hx
      dsimp only [opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hx')]; exact opD0_symm hS hx' le_rfl v w
    have hco : ∀ v : ShearL2 S, ⟪uUnit hS, v⟫ = 0 → c * ‖v‖ ^ 2 ≤ ⟪v, opD0_tot hS 0 le_rfl lc v⟫ := fun v hv => by
      dsimp only [opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hlc)]; exact opD0_coerc hS hlc le_rfl v hv
    have hd := SchurSpectral.hasDerivAt_schurVal hu hS.c_pos hsym hco (hasDerivAt_opD0_tot hS le_rfl hlc)
    simpa only [opD0_tot, dite_eq_left_of_eq_true (eq_true hlc), e₀, a] using hd
  have hd2 : HasDerivAt (fun ξ => pencilSchur hS (lc, ξ)) b 0 := by
    have hd := hasDerivAt_pencilSchur_snd hS hlc le_rfl
    have hM0 : pencilB0 hS lc 0 = opD0 hS hlc le_rfl := by
      rw [hM0_tot lc]; dsimp only [opD0_tot]; rw [dite_eq_left_of_eq_true (eq_true hlc)]
    rwa [hM0] at hd
  -- Step 3: Apply `SchurSpectral.ift_quadratic`
  obtain ⟨C', ξ₀, hξ₀, hift⟩ := SchurSpectral.ift_quadratic ha_pos.ne' hF0 hC2 hd1 hd2
  set cstar := b / a
  have hcstar : 0 < cstar := div_pos hb_pos ha_pos
  set C1 := max C' 0
  have hC1_nn : 0 ≤ C1 := le_max_right _ _
  have hC'_le : C' ≤ C1 := le_max_left _ _
  set μ₀ := min (√ξ₀) (min (√(cstar / (2 * (C1 + 1)))) (√(lc / (2 * (2 * cstar + 1)))))
  have hμ₀ : 0 < μ₀ := lt_min (sqrt_pos.2 hξ₀) (lt_min (sqrt_pos.2 (by positivity)) (sqrt_pos.2 (by positivity)))
  refine ⟨cstar, C1, μ₀, hcstar, hμ₀, fun μ hμ hμle => ?_⟩
  have hμ2_le_ξ₀ : μ ^ 2 ≤ ξ₀ := by
    calc μ ^ 2 ≤ μ₀ ^ 2 := pow_le_pow_left₀ hμ.le hμle 2
      _ ≤ (√ξ₀) ^ 2 := pow_le_pow_left₀ hμ₀.le (min_le_left _ _) 2
      _ = ξ₀ := sq_sqrt hξ₀.le
  obtain ⟨lamf, hF_lamf, hdist⟩ := hift (μ ^ 2) (sq_pos_of_pos hμ) hμ2_le_ξ₀
  have hdist1 : |lamf - (lc - cstar * μ ^ 2)| ≤ C1 * μ ^ 4 := by
    have hpow : (μ ^ 2) ^ 2 = μ ^ 4 := by ring
    rw [hpow] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_right hC'_le (by positivity))
  have hC1_small : C1 * μ ^ 2 ≤ cstar / 2 := by
    have h1 : μ ^ 2 ≤ cstar / (2 * (C1 + 1)) := by
      calc μ ^ 2 ≤ μ₀ ^ 2 := pow_le_pow_left₀ hμ.le hμle 2
        _ ≤ (√(cstar / (2 * (C1 + 1)))) ^ 2 :=
            pow_le_pow_left₀ hμ₀.le ((min_le_right _ _).trans (min_le_left _ _)) 2
        _ = cstar / (2 * (C1 + 1)) := sq_sqrt (by positivity)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C1 + 1))).1 h1
    nlinarith [sq_nonneg μ]
  have hlamf_lt : lamf < lc := by
    have hub := (abs_le.1 hdist1).2
    have h1 : C1 * μ ^ 4 ≤ (cstar / 2) * μ ^ 2 := by
      have : C1 * μ ^ 4 = (C1 * μ ^ 2) * μ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hC1_small (sq_nonneg _)
    nlinarith [sq_pos_of_pos hμ]
  have hlamf_pos : 0 < lamf := by
    have hlb := (abs_le.1 hdist1).1
    have h1 : C1 * μ ^ 4 ≤ (cstar / 2) * μ ^ 2 := by
      have : C1 * μ ^ 4 = (C1 * μ ^ 2) * μ ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hC1_small (sq_nonneg _)
    have h2 : μ ^ 2 ≤ lc / (2 * (2 * cstar + 1)) := by
      calc μ ^ 2 ≤ μ₀ ^ 2 := pow_le_pow_left₀ hμ.le hμle 2
        _ ≤ (√(lc / (2 * (2 * cstar + 1)))) ^ 2 :=
            pow_le_pow_left₀ hμ₀.le ((min_le_right _ _).trans (min_le_right _ _)) 2
        _ = lc / (2 * (2 * cstar + 1)) := sq_sqrt (by positivity)
    have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 * cstar + 1))).1 h2
    nlinarith [sq_nonneg μ]
  exact ⟨lamf, hlamf_pos, hlamf_lt, hdist1, isCritical_of_pencilSchur_eq_zero hS hlamf_pos hμ hF_lamf⟩

/-- **A weak form of the tuning (e:tuning), which is all that the later sections use.**
REAL PROOF from `frozen_upper`, `zOf_continuousOn` and `critical_unique` by the intermediate
value theorem: for small `μ` there is `λ_f < λ_c` with `z(λ_f, 0) = μ` and
`λ_c - λ_f ≍ μ²`. -/
theorem tuning_weak (hS : GoodShear S c C) :
    ∃ c' C' μ₀ : ℝ, 0 < c' ∧ 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
      ∃ lamf : ℝ, 0 < lamf ∧ lamf < S.lamC ∧
        c' * μ ^ 2 ≤ S.lamC - lamf ∧ S.lamC - lamf ≤ C' * μ ^ 2 ∧
        ∃ q Pv, S.IsCritical lamf 0 μ q Pv := by
  obtain ⟨δ, c₁, C₁, hδ, hδlam, hc₁, hup⟩ := frozen_upper hS
  have hcont := zOf_continuousOn hS
  set lc := S.lamC with hlc
  have hlc0 : 0 < lc := by linarith
  -- the value of `z` at the left end of the window
  obtain ⟨z₁, q₁, P₁, hcr₁, hlow₁, -, -⟩ := hup (lc - δ) le_rfl (by linarith)
  have hz₁ : S.zOf (lc - δ) 0 = z₁ := zOf_eq hS _ 0 (by linarith) le_rfl hcr₁
  have hsub : lc - (lc - δ) = δ := by ring
  rw [hsub] at hlow₁
  have hsδ : 0 < √δ := sqrt_pos.2 hδ
  have hz₁low : c₁ * √δ / lc ≤ z₁ := by
    rw [div_le_iff₀ hlc0]
    have : (lc - δ) * z₁ ≤ lc * z₁ :=
      mul_le_mul_of_nonneg_right (by linarith) hcr₁.z_pos.le
    linarith
  have hC₁ : 0 < C₁ := by
    obtain ⟨z, q, Pv, hcr, h1, h2, -⟩ := hup (lc - δ) le_rfl (by linarith)
    rw [hsub] at h1 h2
    have : 0 < c₁ * √δ := mul_pos hc₁ hsδ
    have : 0 < C₁ * √δ := by linarith
    by_contra hneg
    have h3 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hsδ.le
    linarith
  refine ⟨((lc - δ) / C₁) ^ 2, (lc / c₁) ^ 2, c₁ * √δ / lc, by positivity, by positivity, ?_⟩
  intro μ hμ hμ₀
  -- a point close to `λ_c` where `z < μ`
  set ε := min δ (((lc - δ) * μ / (2 * C₁)) ^ 2) with hε
  have hεpos : 0 < ε := by
    apply lt_min hδ
    have : 0 < (lc - δ) * μ / (2 * C₁) := by
      apply div_pos (mul_pos (by linarith) hμ) (by linarith)
    positivity
  have hεδ : ε ≤ δ := min_le_left _ _
  obtain ⟨z₂, q₂, P₂, hcr₂, -, hup₂, -⟩ := hup (lc - ε) (by linarith) (by linarith)
  have hz₂ : S.zOf (lc - ε) 0 = z₂ := zOf_eq hS _ 0 (by linarith) le_rfl hcr₂
  have hsub₂ : lc - (lc - ε) = ε := by ring
  rw [hsub₂] at hup₂
  have hsε : √ε ≤ (lc - δ) * μ / (2 * C₁) := by
    have h1 : ε ≤ ((lc - δ) * μ / (2 * C₁)) ^ 2 := min_le_right _ _
    have h2 : 0 ≤ (lc - δ) * μ / (2 * C₁) :=
      div_nonneg (mul_nonneg (by linarith) hμ.le) (by linarith)
    calc √ε ≤ √(((lc - δ) * μ / (2 * C₁)) ^ 2) := sqrt_le_sqrt h1
      _ = (lc - δ) * μ / (2 * C₁) := sqrt_sq h2
  have hz₂lt : z₂ < μ := by
    have h1 : C₁ * √ε ≤ (lc - δ) * μ / 2 := by
      calc C₁ * √ε ≤ C₁ * ((lc - δ) * μ / (2 * C₁)) := mul_le_mul_of_nonneg_left hsε hC₁.le
        _ = (lc - δ) * μ / 2 := by field_simp
    have h2 : (lc - δ) * z₂ ≤ (lc - ε) * z₂ :=
      mul_le_mul_of_nonneg_right (by linarith) hcr₂.z_pos.le
    have h3 : (lc - δ) * z₂ ≤ (lc - δ) * μ / 2 := by linarith
    have h4 : 0 < lc - δ := by linarith
    have h5 : (lc - δ) * z₂ < (lc - δ) * μ := by
      have : 0 < (lc - δ) * μ := mul_pos h4 hμ
      linarith
    exact lt_of_mul_lt_mul_left h5 h4.le
  -- the intermediate value theorem on `[λ_c - δ, λ_c - ε]`
  have hab : lc - δ ≤ lc - ε := by linarith
  have hsubset : Icc (lc - δ) (lc - ε) ⊆ Ioo 0 lc := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hivt := intermediate_value_Icc' hab (hcont.mono hsubset)
  have hmem : μ ∈ Icc (S.zOf (lc - ε) 0) (S.zOf (lc - δ) 0) := by
    rw [hz₁, hz₂]
    exact ⟨hz₂lt.le, hμ₀.trans hz₁low⟩
  obtain ⟨lamf, hlamf, hzlamf⟩ := hivt hmem
  obtain ⟨z, q, Pv, hcr, hlow, hupp, -⟩ := hup lamf hlamf.1 (by linarith [hlamf.2])
  have hz : z = μ := by
    have := zOf_eq hS lamf 0 (by linarith [hlamf.1]) le_rfl hcr
    rw [← this]
    exact hzlamf
  rw [hz] at hcr hlow hupp
  have hlam0 : 0 < lamf := by linarith [hlamf.1]
  have hgap0 : 0 ≤ lc - lamf := by linarith [hlamf.2]
  refine ⟨lamf, hlam0, by linarith [hlamf.2], ?_, ?_, q, Pv, hcr⟩
  · -- lower bound: `λ_f μ ≤ C₁ √(λ_c - λ_f)`
    have h1 : (lc - δ) * μ ≤ C₁ * √(lc - lamf) := by
      have : (lc - δ) * μ ≤ lamf * μ := mul_le_mul_of_nonneg_right hlamf.1 hμ.le
      linarith
    have h2 : (lc - δ) / C₁ * μ ≤ √(lc - lamf) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC₁]
      linarith
    have h3 : 0 ≤ (lc - δ) / C₁ * μ := by
      apply mul_nonneg (div_nonneg (by linarith) hC₁.le) hμ.le
    calc ((lc - δ) / C₁) ^ 2 * μ ^ 2 = ((lc - δ) / C₁ * μ) ^ 2 := by ring
      _ ≤ √(lc - lamf) ^ 2 := pow_le_pow_left₀ h3 h2 2
      _ = lc - lamf := sq_sqrt hgap0
  · -- upper bound: `c₁ √(λ_c - λ_f) ≤ λ_f μ ≤ λ_c μ`
    have h1 : c₁ * √(lc - lamf) ≤ lc * μ := by
      have : lamf * μ ≤ lc * μ := mul_le_mul_of_nonneg_right (by linarith [hlamf.2]) hμ.le
      linarith
    have h2 : √(lc - lamf) ≤ lc / c₁ * μ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
      linarith
    calc lc - lamf = √(lc - lamf) ^ 2 := (sq_sqrt hgap0).symm
      _ ≤ (lc / c₁ * μ) ^ 2 := pow_le_pow_left₀ (sqrt_nonneg _) h2 2
      _ = (lc / c₁) ^ 2 * μ ^ 2 := by ring

end StripSpectrum

/-! ### The shear on the square torus, Section 7.5 -/

/-- The conclusions of Section 7.5 (`s:squareshear`, lines 1470–1500) for a family of profiles
`fam μ`, `0 < μ ≤ μ₀`, on the circle: these are the profiles
`p_α(y) = sin y χ_a(y)² (1 + α cos 2y)` with `α = α(μ)` given by the tuning (e:tuningsquare). -/
structure SquareFam (a c C μ₀ : ℝ) (fam : ℝ → Profile) : Prop where
  a_pos : 0 < a
  a_lt : a < π / 4
  c_pos : 0 < c
  μ₀_pos : 0 < μ₀
  torus : ∀ μ ∈ Ioc 0 μ₀, (fam μ).IsTorus
  lo_eq : ∀ μ ∈ Ioc 0 μ₀, (fam μ).lo = a
  hi_eq : ∀ μ ∈ Ioc 0 μ₀, (fam μ).hi = π - a
  /-- the explicit form of the family and (e:tuningsquare): `α = α_c + c_** μ² + O(μ⁴)` -/
  formula : ∃ (χ α : ℝ → ℝ) (αc cc : ℝ), 0 < cc ∧ ∀ μ ∈ Ioc 0 μ₀,
    |α μ - (αc + cc * μ ^ 2)| ≤ C * μ ^ 4 ∧
    ∀ y ∈ Icc 0 π, (fam μ).φ y ^ 2 = sin y * χ y ^ 2 * (1 + α μ * cos (2 * y))
  /-- the functions `φ` of the family are uniformly bounded in every `C^i` -/
  smooth : ∀ i : ℕ, ∃ Ci : ℝ, ∀ μ ∈ Ioc 0 μ₀, ∀ y, |iteratedDeriv i (fam μ).φ y| ≤ Ci
  /-- `U_α ≥ c` on `E₊ = [a, π - a]` -/
  U_lower : ∀ μ ∈ Ioc 0 μ₀, ∀ y ∈ (fam μ).Eplus, c ≤ torusU (fam μ) y
  U_odd : ∀ μ ∈ Ioc 0 μ₀, ∀ y, torusU (fam μ) (-y) = -torusU (fam μ) y
  /-- `c ≤ U_α'(0) ≤ C` -/
  U'_lower : ∀ μ ∈ Ioc 0 μ₀, c ≤ deriv (torusU (fam μ)) 0
  U'_upper : ∀ μ ∈ Ioc 0 μ₀, deriv (torusU (fam μ)) 0 ≤ C
  /-- the amplitude `a₁ = max b - min b = b(0) - b(π)` is comparable to one -/
  amp_lower : ∀ μ ∈ Ioc 0 μ₀, c ≤ (fam μ).b 0 - (fam μ).b π
  amp_upper : ∀ μ ∈ Ioc 0 μ₀, (fam μ).b 0 - (fam μ).b π ≤ C
  /-- at every harmonic `k ≥ 1` the operators are bounded and `𝒦` is uniformly positive -/
  forms : ∀ μ ∈ Ioc 0 μ₀, ∀ k : ℕ, 1 ≤ k → ∀ e, (torusShear (fam μ)).L2 e →
    (torusShear (fam μ)).L2 ((torusShear (fam μ)).opD k 0 e) ∧
    (torusShear (fam μ)).L2 ((torusShear (fam μ)).opK k 0 e) ∧
    |(torusShear (fam μ)).ip e ((torusShear (fam μ)).opD k 0 e)| ≤
      C * (torusShear (fam μ)).ip e e ∧
    c * (torusShear (fam μ)).ip e e ≤
      (torusShear (fam μ)).ip e ((torusShear (fam μ)).opK k 0 e) ∧
    (torusShear (fam μ)).ip e ((torusShear (fam μ)).opK k 0 e) ≤
      C * (torusShear (fam μ)).ip e e
  /-- all the harmonics `k ≥ 2` have a uniformly positive form -/
  high : ∀ μ ∈ Ioc 0 μ₀, ∀ k : ℕ, 2 ≤ k → ∀ e, (torusShear (fam μ)).L2 e →
    c * (torusShear (fam μ)).ip e e ≤
      (torusShear (fam μ)).ip e ((torusShear (fam μ)).opD k 0 e)
  /-- at `k = 1` there is a growing solution with `z = μ` exactly (growth rate `h = μ`), with a
  uniform gap on the complement, and the estimates for the joint pair of Corollary `c:frozen`
  hold with `|λ_c - κ|` replaced by `μ²` -/
  first : ∀ μ ∈ Ioc 0 μ₀, ∃ q Pv, (torusShear (fam μ)).IsCritical 1 0 μ q Pv ∧
    (∀ e, (torusShear (fam μ)).L2 e → (torusShear (fam μ)).ip e Pv = 0 →
      c * (torusShear (fam μ)).ip e e ≤
        (torusShear (fam μ)).ip e ((torusShear (fam μ)).opD 1 0 e)) ∧
    (torusShear (fam μ)).projNorm μ q Pv ≤ C / μ ∧
    (torusShear (fam μ)).EvolBound 1 0
      (fun t => C * (1 + |t| / (1 + |t| * μ)) * exp (|t| * μ))
  /-- uniqueness of the growing direction at `k = 1` -/
  first_unique : ∀ μ ∈ Ioc 0 μ₀, ∀ (z z' : ℝ) (q q' Pv Pv' : ℝ → ℝ),
    (torusShear (fam μ)).IsCritical 1 0 z q Pv → (torusShear (fam μ)).IsCritical 1 0 z' q' Pv' →
    z = z' ∧ (∀ᵐ y ∂(volume.restrict (fam μ).Eplus), q y = q' y) ∧
      ∀ᵐ y ∂(volume.restrict (fam μ).Eplus), Pv y = Pv' y

/-- **Section 7.5** (`s:squareshear`, lines 1470–1500): for a small fixed width `a` of the
cut-off there is a family of profiles on the circle, indexed by the small number `μ`, with the
properties collected in `SquareFam`. -/
theorem square_tuning : ∃ (a c C μ₀ : ℝ) (fam : ℝ → Profile), SquareFam a c C μ₀ fam := by
  obtain ⟨α, αc, cc, c_m, C_m, μ₀, hc_m, hC_m, hμ₀, hcc, hα_bd, hcrit⟩ := SquareTorus.squareTorus_master
  let a : ℝ := SquareTorus.aStar
  have ha0 : 0 < a := SquareTorus.aStar_ha0
  have ha20 : a < π / 20 := SquareTorus.aStar_props.2.1
  have ha : a < π / 8 := SquareTorus.aStar_ha
  have hha2 : a < π / 2 := SquareTorus.aStar_hha2
  have heta : SquareTorus.etaA a ≤ 1 / 64 := SquareTorus.aStar_heta
  let fam : ℝ → Profile := fun μ =>
    ⟨TorusProfile.bA a (α μ), TorusProfile.phiA a (α μ), a, π - a⟩
  set c : ℝ := min (min c_m (a / 10)) (1 / 4)
  set C : ℝ := max C_m 4
  have hc_pos : 0 < c := lt_min (lt_min hc_m (by linarith)) (by norm_num)
  have hC_ge_Cm : C_m ≤ C := le_max_left _ _
  have hC_ge_4 : 4 ≤ C := le_max_right _ _
  -- Helper: `(fam μ).p = pA a (α μ)` on `[-π, π]`, so `torusU (fam μ) = UA a (α μ)` everywhere
  have hU_eq : ∀ μ ∈ Ioc 0 μ₀, torusU (fam μ) = SquareTorus.UA a (α μ) := by
    intro μ hμ
    have hα32 := (hα_bd μ hμ).1
    ext y
    have hpeq : ∀ z ∈ uIcc (-π) π, (fam μ).p z = TorusProfile.pA a (α μ) z := by
      intro z hz
      rw [uIcc_of_le (by linarith [pi_pos])] at hz
      rw [← TorusProfile.sign_sin_mul_phiA_sq (a := a) (α := α μ) (by linarith)]
      change Real.sign z * TorusProfile.phiA a (α μ) z ^ 2 =
        Real.sign (sin z) * TorusProfile.phiA a (α μ) z ^ 2
      rcases lt_trichotomy z 0 with hzneg | rfl | hzpos
      · by_cases hpi : z = -π
        · subst hpi
          have h0 : TorusProfile.phiA a (α μ) (-π) = 0 := by
            rw [TorusProfile.phiA_even]
            exact TorusProfile.phiA_zero_of_Icc_not_Ioo ha0 ha ⟨pi_pos.le, le_rfl⟩ (fun h => by linarith [h.2])
          simp [h0]
        · have hsin : sin z < 0 := by
            have hlt : -π < z := lt_of_le_of_ne hz.1 (Ne.symm hpi)
            have hpos : 0 < sin (-z) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            rw [sin_neg] at hpos; linarith
          rw [Real.sign_of_neg hzneg, Real.sign_of_neg hsin]
      · simp
      · by_cases hpi : z = π
        · subst hpi
          have h0 : TorusProfile.phiA a (α μ) π = 0 :=
            TorusProfile.phiA_zero_of_Icc_not_Ioo ha0 ha ⟨pi_pos.le, le_rfl⟩ (fun h => by linarith [h.2])
          simp [h0]
        · have hsin : 0 < sin z := sin_pos_of_pos_of_lt_pi hzpos (lt_of_le_of_ne hz.2 hpi)
          rw [Real.sign_of_pos hzpos, Real.sign_of_pos hsin]
    have h1 : torusU (fam μ) y = TorusProfile.torusUFormula (TorusProfile.pA a (α μ)) y := by
      unfold torusU TorusProfile.torusUFormula
      congr 1
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [hpeq z hz]
    rw [h1, TorusProfile.torusUFormula_pA_eq]; rfl
  -- Helper: identification of `L2`, `ip`, `opD κ 0`, `opK κ 0` with `HA a`, `Dop`, `Kop`
  have hmemLp_iff : ∀ μ e, (torusShear (fam μ)).L2 e ↔ MemLp e 2 (SquareTorus.μA a) := fun μ e => by
    change MemLp e 2 (volume.restrict (Icc a (π - a))) ↔ MemLp e 2 (SquareTorus.μA a)
    exact SquareTorus.memLp_μA_iff.symm
  have hip_eq : ∀ μ (x y : SquareTorus.HA a), (torusShear (fam μ)).ip x y = ⟪x, y⟫ := fun μ x y => by
    change 2 * ∫ t in a..(π - a), x t * y t = ⟪x, y⟫
    exact (SquareTorus.ipA_eq hha2 x y).symm
  have hip_congr : ∀ μ {e₁ e₂ f₁ f₂ : ℝ → ℝ},
      e₁ =ᵐ[SquareTorus.μA a] e₂ → f₁ =ᵐ[SquareTorus.μA a] f₂ →
      (torusShear (fam μ)).ip e₁ f₁ = (torusShear (fam μ)).ip e₂ f₂ := fun μ e₁ e₂ f₁ f₂ he hf => by
    change 2 * ∫ t in a..(π - a), e₁ t * f₁ t = 2 * ∫ t in a..(π - a), e₂ t * f₂ t
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
      intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [SquareTorus.ae_μA_iff.1 he, SquareTorus.ae_μA_iff.1 hf] with t ht1 ht2
    rw [ht1, ht2]
  have hopD_ae : ∀ (μ : ℝ) (hμ : μ ∈ Ioc 0 μ₀) (κ : ℝ) (hκ : 0 < κ) (x : SquareTorus.HA a),
      (torusShear (fam μ)).opD κ 0 x =ᵐ[SquareTorus.μA a]
        (SquareTorus.Dop ha0 ha heta κ hκ (α μ) (hα_bd μ hμ).1 x : ℝ → ℝ) := by
    intro μ hμ κ hκ x
    have hα32 := (hα_bd μ hμ).1
    let φx := SquareTorus.multPhi ha0 ha (α := α μ) (by linarith) x
    have hφx_ae := SquareTorus.multPhi_apply_ae ha0 ha (α := α μ) (by linarith) x
    have hGev_ae := SquareTorus.GevOp_apply_formula_ae ha0 hha2 hκ φx
    have hU_ae := SquareTorus.multU_apply_ae ha0 ha heta hα32 x
    have hφG_ae := SquareTorus.multPhi_apply_ae ha0 ha (α := α μ) (by linarith)
      (SquareTorus.GevOp ha0 hha2 κ hκ φx)
    have hsub_ae := Lp.coeFn_sub (SquareTorus.multU ha0 ha heta hα32 x)
      (SquareTorus.multPhi ha0 ha (α := α μ) (by linarith) (SquareTorus.GevOp ha0 hha2 κ hκ φx))
    filter_upwards [hU_ae, hφG_ae, hGev_ae, hsub_ae,
      SquareTorus.ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hyU hyφG hyG hysub hy
    have hUpos : 0 < SquareTorus.UA a (α μ) y :=
      lt_of_lt_of_le (by linarith) (SquareTorus.pointwise_bounds ha0 ha heta hα32 hy).2.2.2.1.1
    have hGeq : (torusShear (fam μ)).Gev κ (fun y' => (fam μ).φ y' * x y') y =
        (SquareTorus.GevOp ha0 hha2 κ hκ φx) y := by
      rw [hyG]
      change ∫ y' in a..(π - a), (gkerT κ (y - y') + gkerT κ (y + y')) * (TorusProfile.phiA a (α μ) y' * x y') =
        ∫ y' in a..(π - a), (WaveFourier.gkerTRaw κ (y - y') + WaveFourier.gkerTRaw κ (y + y')) * φx y'
      rw [intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
        intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [SquareTorus.ae_μA_iff.1 hφx_ae] with y' hy'
      rw [hy']; rfl
    change |(torusShear (fam μ)).UB 0 y| * x y -
        (fam μ).φ y * (torusShear (fam μ)).Gev κ (fun y' => (fam μ).φ y' * x y') y = _
    have hUB : (torusShear (fam μ)).UB 0 y = SquareTorus.UA a (α μ) y := by
      change torusU (fam μ) y + 0 * y = _; rw [hU_eq μ hμ]; ring
    rw [hUB, abs_of_pos hUpos, hGeq]
    change SquareTorus.UA a (α μ) y * x y - TorusProfile.phiA a (α μ) y * (SquareTorus.GevOp ha0 hha2 κ hκ φx) y =
      (SquareTorus.multU ha0 ha heta hα32 x -
        SquareTorus.multPhi ha0 ha (α := α μ) (by linarith) (SquareTorus.GevOp ha0 hha2 κ hκ φx)) y
    rw [hysub, Pi.sub_apply, hyU, hyφG]
  have hopK_ae : ∀ (μ : ℝ) (hμ : μ ∈ Ioc 0 μ₀) (κ : ℝ) (hκ : 0 < κ) (x : SquareTorus.HA a),
      (torusShear (fam μ)).opK κ 0 x =ᵐ[SquareTorus.μA a]
        (SquareTorus.Kop ha0 ha heta κ hκ (α μ) (hα_bd μ hμ).1 x : ℝ → ℝ) := by
    intro μ hμ κ hκ x
    have hα32 := (hα_bd μ hμ).1
    let φx := SquareTorus.multPhi ha0 ha (α := α μ) (by linarith) x
    have hφx_ae := SquareTorus.multPhi_apply_ae ha0 ha (α := α μ) (by linarith) x
    have hGod_ae := SquareTorus.GodOp_apply_formula_ae ha0 hha2 hκ φx
    have hU_ae := SquareTorus.multU_apply_ae ha0 ha heta hα32 x
    have hφG_ae := SquareTorus.multPhi_apply_ae ha0 ha (α := α μ) (by linarith)
      (SquareTorus.GodOp ha0 hha2 κ hκ φx)
    have hsub_ae := Lp.coeFn_sub (SquareTorus.multU ha0 ha heta hα32 x)
      (SquareTorus.multPhi ha0 ha (α := α μ) (by linarith) (SquareTorus.GodOp ha0 hha2 κ hκ φx))
    filter_upwards [hU_ae, hφG_ae, hGod_ae, hsub_ae,
      SquareTorus.ae_μA_iff.2 (ae_restrict_mem measurableSet_Icc)] with y hyU hyφG hyG hysub hy
    have hUpos : 0 < SquareTorus.UA a (α μ) y :=
      lt_of_lt_of_le (by linarith) (SquareTorus.pointwise_bounds ha0 ha heta hα32 hy).2.2.2.1.1
    have hGeq : (torusShear (fam μ)).God κ (fun y' => (fam μ).φ y' * x y') y =
        (SquareTorus.GodOp ha0 hha2 κ hκ φx) y := by
      rw [hyG]
      change ∫ y' in a..(π - a), (gkerT κ (y - y') - gkerT κ (y + y')) * (TorusProfile.phiA a (α μ) y' * x y') =
        ∫ y' in a..(π - a), (WaveFourier.gkerTRaw κ (y - y') - WaveFourier.gkerTRaw κ (y + y')) * φx y'
      rw [intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
        intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [SquareTorus.ae_μA_iff.1 hφx_ae] with y' hy'
      rw [hy']; rfl
    change |(torusShear (fam μ)).UB 0 y| * x y -
        (fam μ).φ y * (torusShear (fam μ)).God κ (fun y' => (fam μ).φ y' * x y') y = _
    have hUB : (torusShear (fam μ)).UB 0 y = SquareTorus.UA a (α μ) y := by
      change torusU (fam μ) y + 0 * y = _; rw [hU_eq μ hμ]; ring
    rw [hUB, abs_of_pos hUpos, hGeq]
    change SquareTorus.UA a (α μ) y * x y - TorusProfile.phiA a (α μ) y * (SquareTorus.GodOp ha0 hha2 κ hκ φx) y =
      (SquareTorus.multU ha0 ha heta hα32 x -
        SquareTorus.multPhi ha0 ha (α := α μ) (by linarith) (SquareTorus.GodOp ha0 hha2 κ hκ φx)) y
    rw [hysub, Pi.sub_apply, hyU, hyφG]
  have hopD_congr : ∀ μ (κ : ℝ) {e₁ e₂ : ℝ → ℝ}, e₁ =ᵐ[SquareTorus.μA a] e₂ →
      (torusShear (fam μ)).opD κ 0 e₁ =ᵐ[SquareTorus.μA a] (torusShear (fam μ)).opD κ 0 e₂ := by
    intro μ κ e₁ e₂ he
    filter_upwards [he] with y hy
    change |(torusShear (fam μ)).UB 0 y| * e₁ y -
        (fam μ).φ y * ∫ y' in a..(π - a), (gkerT κ (y - y') + gkerT κ (y + y')) * ((fam μ).φ y' * e₁ y') =
      |(torusShear (fam μ)).UB 0 y| * e₂ y -
        (fam μ).φ y * ∫ y' in a..(π - a), (gkerT κ (y - y') + gkerT κ (y + y')) * ((fam μ).φ y' * e₂ y')
    rw [hy]; congr 2
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
      intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [SquareTorus.ae_μA_iff.1 he] with y' hy'; rw [hy']
  have hopK_congr : ∀ μ (κ : ℝ) {e₁ e₂ : ℝ → ℝ}, e₁ =ᵐ[SquareTorus.μA a] e₂ →
      (torusShear (fam μ)).opK κ 0 e₁ =ᵐ[SquareTorus.μA a] (torusShear (fam μ)).opK κ 0 e₂ := by
    intro μ κ e₁ e₂ he
    filter_upwards [he] with y hy
    change |(torusShear (fam μ)).UB 0 y| * e₁ y -
        (fam μ).φ y * ∫ y' in a..(π - a), (gkerT κ (y - y') - gkerT κ (y + y')) * ((fam μ).φ y' * e₁ y') =
      |(torusShear (fam μ)).UB 0 y| * e₂ y -
        (fam μ).φ y * ∫ y' in a..(π - a), (gkerT κ (y - y') - gkerT κ (y + y')) * ((fam μ).φ y' * e₂ y')
    rw [hy]; congr 2
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
      intervalIntegral.integral_of_le (by linarith : a ≤ π - a),
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [SquareTorus.ae_μA_iff.1 he] with y' hy'; rw [hy']
  -- Helper: `normSqφ > 0` and `S.ip S.u x = (√normSqφ)⁻¹ * ⟪multPhiFun (α μ) (oneA a), x⟫`
  have hnormSq_pos : ∀ μ ∈ Ioc 0 μ₀, 0 < (fam μ).normSqφ := by
    intro μ hμ
    have hα32 := (hα_bd μ hμ).1
    unfold Profile.normSqφ
    have hcont : ContinuousOn (fun y => TorusProfile.phiA a (α μ) y ^ 2) (Icc a (π - a)) :=
      ((TorusProfile.contDiff_phiA ha0 ha (by linarith)).continuous.pow 2).continuousOn
    have hmid : π / 2 ∈ Ioo a (π - a) := ⟨hha2, by linarith⟩
    have hint : 0 < ∫ y in a..(π - a), TorusProfile.phiA a (α μ) y ^ 2 :=
      intervalIntegral.integral_pos (by linarith) hcont (fun _ _ => sq_nonneg _)
        ⟨π / 2, ⟨hmid.1.le, hmid.2.le⟩, sq_pos_of_pos (TorusProfile.phiA_pos_of_Ioo ha0 ha (by linarith) hmid)⟩
    change 0 < 2 * ∫ y in a..(π - a), TorusProfile.phiA a (α μ) y ^ 2
    linarith
  have hip_u_eq : ∀ μ ∈ Ioc 0 μ₀, ∀ (x : SquareTorus.HA a),
      (torusShear (fam μ)).ip (torusShear (fam μ)).u x =
        (√(fam μ).normSqφ)⁻¹ * ⟪SquareTorus.multPhiFun (α μ) (SquareTorus.oneA a), x⟫ := by
    intro μ hμ x
    have hα32 := (hα_bd μ hμ).1
    have hφ1_ae : (SquareTorus.multPhiFun (α μ) (SquareTorus.oneA a) : ℝ → ℝ) =ᵐ[SquareTorus.μA a]
        TorusProfile.phiA a (α μ) := by
      rw [SquareTorus.multPhiFun_eq (by linarith)]
      filter_upwards [SquareTorus.multPhi_apply_ae ha0 ha (α := α μ) (by linarith) (SquareTorus.oneA a),
        SquareTorus.oneA_ae a] with y h1 h2
      rw [h1, h2, mul_one]
    rw [← hip_eq μ (SquareTorus.multPhiFun (α μ) (SquareTorus.oneA a)) x,
      hip_congr μ hφ1_ae EventuallyEq.rfl]
    change 2 * ∫ y in a..(π - a), (TorusProfile.phiA a (α μ) y / √(fam μ).normSqφ) * x y =
      (√(fam μ).normSqφ)⁻¹ * (2 * ∫ y in a..(π - a), TorusProfile.phiA a (α μ) y * x y)
    have hrew : (fun y => (TorusProfile.phiA a (α μ) y / √(fam μ).normSqφ) * x y) =
        fun y => (√(fam μ).normSqφ)⁻¹ * (TorusProfile.phiA a (α μ) y * x y) := by
      ext y; ring
    rw [hrew, intervalIntegral.integral_const_mul]; ring
  -- Assemble `SquareFam a c C μ₀ fam`
  refine ⟨a, c, C, μ₀, fam, {
    a_pos := ha0
    a_lt := by linarith [ha, pi_pos]
    c_pos := hc_pos
    μ₀_pos := hμ₀
    torus := fun μ hμ => by
      have hα32 := (hα_bd μ hμ).1
      exact {
        lo_pos := ha0
        lo_lt_hi := by linarith
        hi_lt_pi := by linarith
        b_smooth := TorusProfile.contDiff_bA a (α μ)
        φ_smooth := TorusProfile.contDiff_phiA ha0 ha (by linarith)
        φ_even := TorusProfile.phiA_even a (α μ)
        φ_periodic := TorusProfile.phiA_periodic_two_pi a (α μ)
        φ_pos := fun y hy => TorusProfile.phiA_pos_of_Ioo ha0 ha (by linarith) hy
        φ_zero := fun y hy hnot => TorusProfile.phiA_zero_of_Icc_not_Ioo ha0 ha hy hnot
        b_deriv := fun y => by
          change deriv (TorusProfile.bA a (α μ)) y = -(Real.sign (sin y) * TorusProfile.phiA a (α μ) y ^ 2)
          rw [TorusProfile.deriv_bA, TorusProfile.sign_sin_mul_phiA_sq (by linarith)]
        b_mean := TorusProfile.integral_bA_eq_zero a (α μ) }
    lo_eq := fun _ _ => rfl
    hi_eq := fun _ _ => rfl
    formula := ⟨TorusProfile.chiA a, α, αc, cc, hcc, fun μ hμ =>
      ⟨(hα_bd μ hμ).2.trans (mul_le_mul_of_nonneg_right hC_ge_Cm (by positivity)),
       fun y hy => TorusProfile.phiA_sq_on_Icc (by linarith [(hα_bd μ hμ).1]) hy.1 hy.2⟩⟩
    smooth := fun i => by
      obtain ⟨Ci, hCi⟩ := TorusProfile.iteratedDeriv_phiA_bdd ha0 ha i
      refine ⟨Ci, fun μ hμ y => hCi (α μ) ?_ y⟩
      have h := abs_le.1 (hα_bd μ hμ).1
      exact ⟨by linarith, by linarith⟩
    U_lower := fun μ hμ y hy => by
      rw [hU_eq μ hμ]
      have h1 := (SquareTorus.pointwise_bounds ha0 ha heta (hα_bd μ hμ).1 hy).2.2.2.1.1
      have hc_le : c ≤ a / 10 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
    U_odd := fun μ hμ y => by
      rw [hU_eq μ hμ]
      have h1 : ∀ z, SquareTorus.UA a (α μ) z = TorusProfile.torusUFormula (TorusProfile.pA a (α μ)) z :=
        fun z => (TorusProfile.torusUFormula_pA_eq a (α μ) z).symm
      rw [h1, h1]
      exact TorusProfile.torusUFormula_odd (TorusProfile.pA_odd a (α μ)) y
    U'_lower := fun μ hμ => by
      have h1 : torusU (fam μ) = TorusProfile.torusUFormula (TorusProfile.pA a (α μ)) := by
        rw [hU_eq μ hμ]; ext y; exact (TorusProfile.torusUFormula_pA_eq a (α μ) y).symm
      rw [h1]
      have hα4 : |α μ| ≤ 1 / 4 := (hα_bd μ hμ).1.trans (by norm_num)
      have hb := (TorusProfile.deriv_torusUFormula_pA_zero_bounds ha0 ha20 hα4).1
      have hc_le : c ≤ 1 / 4 := min_le_right _ _
      linarith
    U'_upper := fun μ hμ => by
      have h1 : torusU (fam μ) = TorusProfile.torusUFormula (TorusProfile.pA a (α μ)) := by
        rw [hU_eq μ hμ]; ext y; exact (TorusProfile.torusUFormula_pA_eq a (α μ) y).symm
      rw [h1]
      have hα4 : |α μ| ≤ 1 / 4 := (hα_bd μ hμ).1.trans (by norm_num)
      have hb := (TorusProfile.deriv_torusUFormula_pA_zero_bounds ha0 ha20 hα4).2
      linarith
    amp_lower := fun μ hμ => by
      have hα4 : |α μ| ≤ 1 / 4 := (hα_bd μ hμ).1.trans (by norm_num)
      have hb := (TorusProfile.bA_amp_bounds ha0 ha hα4).1
      have hc_le : c ≤ 1 / 4 := min_le_right _ _
      exact hc_le.trans hb
    amp_upper := fun μ hμ => by
      have hα4 : |α μ| ≤ 1 / 4 := (hα_bd μ hμ).1.trans (by norm_num)
      have hb := (TorusProfile.bA_amp_bounds ha0 ha hα4).2
      exact hb.trans hC_ge_4
    forms := fun μ hμ k hk e he => by
      have hκ1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hκ0 : (0 : ℝ) < (k : ℝ) := by linarith
      let x : SquareTorus.HA a := ((hmemLp_iff μ e).1 he).toLp e
      have hx_ae : (x : ℝ → ℝ) =ᵐ[SquareTorus.μA a] e := MemLp.coeFn_toLp _
      have hDe_ae : (torusShear (fam μ)).opD (k : ℝ) 0 e =ᵐ[SquareTorus.μA a]
          (SquareTorus.Dop ha0 ha heta (k : ℝ) hκ0 (α μ) (hα_bd μ hμ).1 x : ℝ → ℝ) :=
        (hopD_congr μ (k : ℝ) hx_ae.symm).trans (hopD_ae μ hμ (k : ℝ) hκ0 x)
      have hKe_ae : (torusShear (fam μ)).opK (k : ℝ) 0 e =ᵐ[SquareTorus.μA a]
          (SquareTorus.Kop ha0 ha heta (k : ℝ) hκ0 (α μ) (hα_bd μ hμ).1 x : ℝ → ℝ) :=
        (hopK_congr μ (k : ℝ) hx_ae.symm).trans (hopK_ae μ hμ (k : ℝ) hκ0 x)
      have hfb := SquareTorus.forms_and_high_bounds ha0 ha heta hκ1 (hα_bd μ hμ).1 x
      have hee : (torusShear (fam μ)).ip e e = ‖x‖ ^ 2 := by
        rw [← hip_congr μ hx_ae hx_ae, hip_eq μ x x, real_inner_self_eq_norm_sq]
      have heD : (torusShear (fam μ)).ip e ((torusShear (fam μ)).opD (k : ℝ) 0 e) =
          ⟪x, SquareTorus.Dop ha0 ha heta (k : ℝ) hκ0 (α μ) (hα_bd μ hμ).1 x⟫ := by
        rw [hip_congr μ hx_ae.symm hDe_ae, hip_eq]
      have heK : (torusShear (fam μ)).ip e ((torusShear (fam μ)).opK (k : ℝ) 0 e) =
          ⟪x, SquareTorus.Kop ha0 ha heta (k : ℝ) hκ0 (α μ) (hα_bd μ hμ).1 x⟫ := by
        rw [hip_congr μ hx_ae.symm hKe_ae, hip_eq]
      refine ⟨(hmemLp_iff μ _).2 ((Lp.memLp _).ae_eq hDe_ae.symm),
        (hmemLp_iff μ _).2 ((Lp.memLp _).ae_eq hKe_ae.symm), ?_, ?_, ?_⟩
      · rw [heD, hee]; exact hfb.1.trans (mul_le_mul_of_nonneg_right hC_ge_4 (sq_nonneg _))
      · rw [heK, hee]
        have hc_le : c ≤ a / 10 := (min_le_left _ _).trans (min_le_right _ _)
        exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)).trans hfb.2.1
      · rw [heK, hee]; exact hfb.2.2.1.trans (mul_le_mul_of_nonneg_right hC_ge_4 (sq_nonneg _))
    high := fun μ hμ k hk e he => by
      have hκ2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hκ1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
      have hκ0 : (0 : ℝ) < (k : ℝ) := by linarith
      let x : SquareTorus.HA a := ((hmemLp_iff μ e).1 he).toLp e
      have hx_ae : (x : ℝ → ℝ) =ᵐ[SquareTorus.μA a] e := MemLp.coeFn_toLp _
      have hDe_ae : (torusShear (fam μ)).opD (k : ℝ) 0 e =ᵐ[SquareTorus.μA a]
          (SquareTorus.Dop ha0 ha heta (k : ℝ) hκ0 (α μ) (hα_bd μ hμ).1 x : ℝ → ℝ) :=
        (hopD_congr μ (k : ℝ) hx_ae.symm).trans (hopD_ae μ hμ (k : ℝ) hκ0 x)
      have hee : (torusShear (fam μ)).ip e e = ‖x‖ ^ 2 := by
        rw [← hip_congr μ hx_ae hx_ae, hip_eq μ x x, real_inner_self_eq_norm_sq]
      have heD : (torusShear (fam μ)).ip e ((torusShear (fam μ)).opD (k : ℝ) 0 e) =
          ⟪x, SquareTorus.Dop ha0 ha heta (k : ℝ) hκ0 (α μ) (hα_bd μ hμ).1 x⟫ := by
        rw [hip_congr μ hx_ae.symm hDe_ae, hip_eq]
      rw [heD, hee]
      have hc_le : c ≤ a / 5 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by linarith)
      exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)).trans
        ((SquareTorus.forms_and_high_bounds ha0 ha heta hκ1 (hα_bd μ hμ).1 x).2.2.2 hκ2)
    first := fun μ hμ => by
      have hα32 := (hα_bd μ hμ).1
      obtain ⟨q₀, P₀, hDq₀, hKP₀, hnorm₀, hsign₀, hgap₀, hproj₀, hevol₀, _⟩ := hcrit μ hμ
      let q : SquareTorus.HA a := √2 • q₀
      let Pv : SquareTorus.HA a := √2 • P₀
      have hDq : SquareTorus.Dfun (α μ) q = -μ • Pv := by
        dsimp only [q, Pv]; rw [map_smul, hDq₀, smul_comm]
      have hKP : SquareTorus.Kfun (α μ) Pv = μ • q := by
        dsimp only [q, Pv]; rw [map_smul, hKP₀, smul_comm]
      have hD_ae_q : (torusShear (fam μ)).opD 1 0 q =ᵐ[SquareTorus.μA a] (SquareTorus.Dfun (α μ) q : ℝ → ℝ) := by
        rw [SquareTorus.Dfun_eq hα32]; exact hopD_ae μ hμ 1 zero_lt_one q
      have hK_ae_P : (torusShear (fam μ)).opK 1 0 Pv =ᵐ[SquareTorus.μA a] (SquareTorus.Kfun (α μ) Pv : ℝ → ℝ) := by
        rw [SquareTorus.Kfun_eq hα32]; exact hopK_ae μ hμ 1 zero_lt_one Pv
      refine ⟨(q : ℝ → ℝ), (Pv : ℝ → ℝ), ?_, ?_, ?_, ?_⟩
      · exact {
          z_pos := hμ.1
          q_L2 := (hmemLp_iff μ _).2 (Lp.memLp q)
          P_L2 := (hmemLp_iff μ _).2 (Lp.memLp Pv)
          eqD := SquareTorus.ae_μA_iff.1 (by
            filter_upwards [hD_ae_q, Lp.coeFn_smul (-μ) Pv] with y hy1 hy2
            rw [hy1, hDq, hy2]; rfl)
          eqK := SquareTorus.ae_μA_iff.1 (by
            filter_upwards [hK_ae_P, Lp.coeFn_smul μ q] with y hy1 hy2
            rw [hy1, hKP, hy2]; rfl)
          norm := by
            rw [hip_congr μ EventuallyEq.rfl hD_ae_q, hip_eq]
            dsimp only [q]; rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial,
              ← mul_assoc, mul_self_sqrt (by norm_num)]; exact hnorm₀
          sign := by
            rw [hip_u_eq μ hμ q]
            have hs : 0 < ⟪SquareTorus.multPhiFun (α μ) (SquareTorus.oneA a), q⟫ := by
              dsimp only [q]; rw [inner_smul_right]
              exact mul_pos (sqrt_pos.2 (by norm_num)) hsign₀
            exact mul_pos (inv_pos.2 (sqrt_pos.2 (hnormSq_pos μ hμ))) hs }
      · intro e he heP
        let x : SquareTorus.HA a := ((hmemLp_iff μ e).1 he).toLp e
        have hx_ae : (x : ℝ → ℝ) =ᵐ[SquareTorus.μA a] e := MemLp.coeFn_toLp _
        have hxP₀ : ⟪x, P₀⟫ = 0 := by
          have hxP : ⟪x, Pv⟫ = 0 := by rw [← hip_eq μ x Pv, hip_congr μ hx_ae EventuallyEq.rfl]; exact heP
          dsimp only [Pv] at hxP; rw [inner_smul_right] at hxP
          exact (mul_eq_zero.1 hxP).resolve_left (sqrt_pos.2 (by norm_num)).ne'
        have hDe_ae : (torusShear (fam μ)).opD 1 0 e =ᵐ[SquareTorus.μA a] (SquareTorus.Dfun (α μ) x : ℝ → ℝ) := by
          rw [SquareTorus.Dfun_eq hα32]
          exact (hopD_congr μ 1 hx_ae.symm).trans (hopD_ae μ hμ 1 zero_lt_one x)
        rw [← hip_congr μ hx_ae hx_ae, hip_eq μ x x, real_inner_self_eq_norm_sq,
          hip_congr μ hx_ae.symm hDe_ae, hip_eq]
        have hc_le : c ≤ c_m := (min_le_left _ _).trans (min_le_left _ _)
        exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg _)).trans (hgap₀ x hxP₀)
      · unfold Shear.projNorm
        rw [hip_eq μ q q, hip_eq μ Pv Pv, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        have hsq : ‖q‖ ^ 2 + ‖Pv‖ ^ 2 = 2 * (‖q₀‖ ^ 2 + ‖P₀‖ ^ 2) := by
          dsimp only [q, Pv]
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (sqrt_pos.2 (by norm_num)),
            mul_pow, mul_pow, sq_sqrt (by norm_num)]; ring
        rw [hsq]
        calc μ / 2 * (2 * (‖q₀‖ ^ 2 + ‖P₀‖ ^ 2)) = μ * (‖q₀‖ ^ 2 + ‖P₀‖ ^ 2) := by ring
          _ ≤ C_m / μ := hproj₀
          _ ≤ C / μ := div_le_div_of_nonneg_right hC_ge_Cm hμ.1.le
      · intro e f hsol t
        let eL : ℝ → SquareTorus.HA a := fun τ => ((hmemLp_iff μ (e τ)).1 (hsol.1 τ).1).toLp (e τ)
        let fL : ℝ → SquareTorus.HA a := fun τ => ((hmemLp_iff μ (f τ)).1 (hsol.1 τ).2).toLp (f τ)
        have he_ae : ∀ τ, (eL τ : ℝ → ℝ) =ᵐ[SquareTorus.μA a] e τ := fun τ => MemLp.coeFn_toLp _
        have hf_ae : ∀ τ, (fL τ : ℝ → ℝ) =ᵐ[SquareTorus.μA a] f τ := fun τ => MemLp.coeFn_toLp _
        have hwsol : PairEvolution.WeakPairSol 1 (SquareTorus.Dfun (α μ)) (SquareTorus.Kfun (α μ)) eL fL := by
          intro g τ
          have hgL2 : (torusShear (fam μ)).L2 g := (hmemLp_iff μ _).2 (Lp.memLp g)
          have h1 := (hsol.2 g hgL2 τ).1
          have h2 := (hsol.2 g hgL2 τ).2
          have hfun1 : (fun s => (torusShear (fam μ)).ip g (e s)) = fun s => ⟪g, eL s⟫ := by
            ext s; rw [← hip_eq μ g (eL s)]; exact hip_congr μ EventuallyEq.rfl (he_ae s).symm
          have hfun2 : (fun s => (torusShear (fam μ)).ip g (f s)) = fun s => ⟪g, fL s⟫ := by
            ext s; rw [← hip_eq μ g (fL s)]; exact hip_congr μ EventuallyEq.rfl (hf_ae s).symm
          have hKeq : (torusShear (fam μ)).ip g ((torusShear (fam μ)).opK 1 0 (f τ)) =
              ⟪g, SquareTorus.Kfun (α μ) (fL τ)⟫ := by
            have hKae : (torusShear (fam μ)).opK 1 0 (f τ) =ᵐ[SquareTorus.μA a]
                (SquareTorus.Kfun (α μ) (fL τ) : ℝ → ℝ) := by
              rw [SquareTorus.Kfun_eq hα32]
              exact (hopK_congr μ 1 (hf_ae τ).symm).trans (hopK_ae μ hμ 1 zero_lt_one (fL τ))
            rw [hip_congr μ EventuallyEq.rfl hKae, hip_eq]
          have hDeq : (torusShear (fam μ)).ip g ((torusShear (fam μ)).opD 1 0 (e τ)) =
              ⟪g, SquareTorus.Dfun (α μ) (eL τ)⟫ := by
            have hDae : (torusShear (fam μ)).opD 1 0 (e τ) =ᵐ[SquareTorus.μA a]
                (SquareTorus.Dfun (α μ) (eL τ) : ℝ → ℝ) := by
              rw [SquareTorus.Dfun_eq hα32]
              exact (hopD_congr μ 1 (he_ae τ).symm).trans (hopD_ae μ hμ 1 zero_lt_one (eL τ))
            rw [hip_congr μ EventuallyEq.rfl hDae, hip_eq]
          rw [hfun1, hKeq] at h1
          rw [hfun2, hDeq] at h2
          exact ⟨h1, h2⟩
        have hpn : ∀ τ, (torusShear (fam μ)).pairNorm (e τ) (f τ) = PairEvolution.pnorm (eL τ) (fL τ) := by
          intro τ
          unfold Shear.pairNorm PairEvolution.pnorm
          rw [← hip_congr μ (he_ae τ) (he_ae τ), ← hip_congr μ (hf_ae τ) (hf_ae τ),
            hip_eq, hip_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
        rw [hpn t, hpn 0]
        refine (hevol₀ eL fL hwsol t).trans ?_
        have h1 : 0 ≤ 1 + |t| / (1 + |t| * μ) := by have := hμ.1; positivity
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge_Cm h1) (exp_pos _).le)
          (PairEvolution.pnorm_nonneg _ _)
    first_unique := fun μ hμ z z' q q' Pv Pv' hcrit1 hcrit2 => by
      have hα32 := (hα_bd μ hμ).1
      obtain ⟨q₀, P₀, _, _, _, _, _, _, _, huniq⟩ := hcrit μ hμ
      have hto_master : ∀ (z₁ : ℝ) (q₁ Pv₁ : ℝ → ℝ),
          (torusShear (fam μ)).IsCritical 1 0 z₁ q₁ Pv₁ →
          z₁ = μ ∧ q₁ =ᵐ[volume.restrict (fam μ).Eplus] (√2 • q₀ : SquareTorus.HA a) ∧
          Pv₁ =ᵐ[volume.restrict (fam μ).Eplus] (√2 • P₀ : SquareTorus.HA a) := by
        intro z₁ q₁ Pv₁ hc
        let xq : SquareTorus.HA a := ((hmemLp_iff μ q₁).1 hc.q_L2).toLp q₁
        let xP : SquareTorus.HA a := ((hmemLp_iff μ Pv₁).1 hc.P_L2).toLp Pv₁
        have hxq_ae : (xq : ℝ → ℝ) =ᵐ[SquareTorus.μA a] q₁ := MemLp.coeFn_toLp _
        have hxP_ae : (xP : ℝ → ℝ) =ᵐ[SquareTorus.μA a] Pv₁ := MemLp.coeFn_toLp _
        have hDxq : SquareTorus.Dfun (α μ) xq = -z₁ • xP := by
          apply Lp.ext
          have hDae : (torusShear (fam μ)).opD 1 0 q₁ =ᵐ[SquareTorus.μA a] (SquareTorus.Dfun (α μ) xq : ℝ → ℝ) := by
            rw [SquareTorus.Dfun_eq hα32]
            exact (hopD_congr μ 1 hxq_ae.symm).trans (hopD_ae μ hμ 1 zero_lt_one xq)
          filter_upwards [hDae, SquareTorus.ae_μA_iff.2 hc.eqD, hxP_ae, Lp.coeFn_smul (-z₁) xP] with y h1 h2 h3 h4
          rw [← h1, h2, h4, Pi.smul_apply, smul_eq_mul, h3]
        have hKxP : SquareTorus.Kfun (α μ) xP = z₁ • xq := by
          apply Lp.ext
          have hKae : (torusShear (fam μ)).opK 1 0 Pv₁ =ᵐ[SquareTorus.μA a] (SquareTorus.Kfun (α μ) xP : ℝ → ℝ) := by
            rw [SquareTorus.Kfun_eq hα32]
            exact (hopK_congr μ 1 hxP_ae.symm).trans (hopK_ae μ hμ 1 zero_lt_one xP)
          filter_upwards [hKae, SquareTorus.ae_μA_iff.2 hc.eqK, hxq_ae, Lp.coeFn_smul z₁ xq] with y h1 h2 h3 h4
          rw [← h1, h2, h4, Pi.smul_apply, smul_eq_mul, h3]
        have hnorm_xq : ⟪xq, SquareTorus.Dfun (α μ) xq⟫ = -1 := by
          have hDae : (torusShear (fam μ)).opD 1 0 q₁ =ᵐ[SquareTorus.μA a] (SquareTorus.Dfun (α μ) xq : ℝ → ℝ) := by
            rw [SquareTorus.Dfun_eq hα32]
            exact (hopD_congr μ 1 hxq_ae.symm).trans (hopD_ae μ hμ 1 zero_lt_one xq)
          rw [← hip_eq, ← hip_congr μ hxq_ae.symm hDae]; exact hc.norm
        have hsign_xq : 0 < ⟪SquareTorus.multPhiFun (α μ) (SquareTorus.oneA a), xq⟫ := by
          have h1 : 0 < (torusShear (fam μ)).ip (torusShear (fam μ)).u xq := by
            rw [hip_congr μ EventuallyEq.rfl hxq_ae]; exact hc.sign
          rw [hip_u_eq μ hμ xq] at h1
          exact pos_of_mul_pos_right h1 (inv_pos.2 (sqrt_pos.2 (hnormSq_pos μ hμ))).le
        let q₁' : SquareTorus.HA a := (√2)⁻¹ • xq
        let P₁' : SquareTorus.HA a := (√2)⁻¹ • xP
        have hs2 : 0 < √2 := sqrt_pos.2 (by norm_num)
        have hres := huniq z₁ q₁' P₁' hc.z_pos
          (by dsimp only [q₁', P₁']; rw [map_smul, hDxq, smul_comm])
          (by dsimp only [q₁', P₁']; rw [map_smul, hKxP, smul_comm])
          (by
            dsimp only [q₁']
            rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial, hnorm_xq]
            field_simp [hs2.ne']
            rw [sq_sqrt (by norm_num)])
          (by dsimp only [q₁']; rw [inner_smul_right]; exact mul_pos (inv_pos.2 hs2) hsign_xq)
        have hxq_eq : xq = √2 • q₀ := by
          rw [← hres.2.1]; dsimp only [q₁']; rw [smul_inv_smul₀ hs2.ne']
        have hxP_eq : xP = √2 • P₀ := by
          rw [← hres.2.2]; dsimp only [P₁']; rw [smul_inv_smul₀ hs2.ne']
        exact ⟨hres.1, SquareTorus.ae_μA_iff.1 (by rw [← hxq_eq]; exact hxq_ae.symm),
          SquareTorus.ae_μA_iff.1 (by rw [← hxP_eq]; exact hxP_ae.symm)⟩
      obtain ⟨hz1, hq1, hP1⟩ := hto_master z q Pv hcrit1
      obtain ⟨hz2, hq2, hP2⟩ := hto_master z' q' Pv' hcrit2
      exact ⟨hz1.trans hz2.symm, hq1.trans hq2.symm, hP1.trans hP2.symm⟩ }⟩

end SQG
