/-
Linear torus Galerkin solver, 4-stage `K`-uniform a priori energy bounds, strong Cauchy limit
in `C([-T, 0], CylHmSub 1 (stripOfTorus P) (r - 2))`, difference stability, and pointwise mild
integral equation for `SQG.first_graph` (`sqg.tex` Section 11.5, lines 2215–2224).

Contents:
1. Elementary `sup`-absorption energy lemma + Mode-1 frozen semigroup `NormedSpace.exp` Duhamel
   bound (`mode1_duhamel_bound`) from `SquareFam.first`'s `EvolBound 1 0`.
2. `TorusLinData`, `sobolevRep` oddness/half-periodicity helpers, bounded SOT-measurable Galerkin
   operator `torusGalLinOpCLM`, and canonical Galerkin mild solution `torusGalSol` (preserving
   `IsOddTorusGal`).
3. 4-stage `K`-uniform a priori energy hierarchy (`torusGalSol_apriori_bound`):
   - Stage 1: two-band weighted `L²` (`Mode 1` Duhamel `L₁²⁴` + exact `P_{±1}` cancellation +
     high-band coercive energy `L₁¹²`; round-trip contraction `L₁² · L₁⁻¹⁰ = L₁⁻⁸ ≪ 1`).
   - Stage 2: weighted horizontal derivatives `1 ≤ l ≤ r` (`torusGalTransport_nonlocal_B_pairing`
     + `mulSmoothGalCLM P.φ` commutation with `torusGalProj`).
   - Stage 3: unweighted `j = 0` (`flatT0GalCLM` + `-torusU ∂_x` cancellation → `L₁³⁶`).
   - Stage 4: vertical recovery `j = 1..r` (`L₁^{36 + 12 r}` + `M_cr` absorption).
4. Strong Cauchy limit `torusLinearSol` in `C([-T, 0], CylHmSub 1 (stripOfTorus P) (r - 2))`,
   uniform `H^r` bound, `OddGraph`, `f(-T) = 0`, difference stability `torusLinearSol_diff_bound`,
   and pointwise mild integral equation `torusLinearSol_mild_eq`.
-/
import Sqg.Strip.NonlinClose2.TorusGalerkin

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose2

open SQG SQG.WaveTorusVel SQG.MultiVel SQG.SmoothVel SQG.Cyl SQG.CylWeak SQG.CylSobolev
  SQG.CylAlgebra SQG.Legendre SQG.PassageAux SQG.NonlinClose

/-! ### Section 1: Elementary Energy `sup`-Absorption & Mode-1 Frozen Semigroup Duhamel Bound -/

/-- **Elementary `sup`-absorption energy lemma (replaces Grönwall when `T * α ≤ 1/4`):**
if `E : ℝ → ℝ` is continuous and nonnegative on `Icc (-T) 0` (`0 < T`), and for all `s ∈ Icc (-T) 0`,
`E s ≤ (T * α) * E_max + 2 * (T * β) * √E_max + T * γ` (where `E_max = max_{Icc (-T) 0} E`),
with `T * α ≤ 1 / 4`, then `∀ s ∈ Icc (-T) 0, √(E s) ≤ 3 * T * β + 2 * √(T * γ)`. -/
lemma energy_sup_absorption {T α β γ : ℝ} (hT : 0 < T) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hTα : T * α ≤ 1 / 4)
    {E : ℝ → ℝ} (hE_cont : ContinuousOn E (Icc (-T) 0)) (hE_nn : ∀ s ∈ Icc (-T) 0, 0 ≤ E s)
    (hE_le : ∀ E_max : ℝ, (∀ τ ∈ Icc (-T) 0, E τ ≤ E_max) → 0 ≤ E_max →
      ∀ s ∈ Icc (-T) 0, E s ≤ T * α * E_max + 2 * (T * β) * √E_max + T * γ) :
    ∀ s ∈ Icc (-T) 0, √(E s) ≤ 3 * T * β + 2 * √(T * γ) := by
  have hne : (Icc (-T) 0).Nonempty := ⟨0, ⟨by linarith, le_rfl⟩⟩
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := isCompact_Icc.exists_isMaxOn hne hE_cont
  set E_max := E s₀
  have hE_max_nn : 0 ≤ E_max := hE_nn s₀ hs₀_mem
  have hbound := hE_le E_max (fun τ hτ => hs₀_max hτ) hE_max_nn s₀ hs₀_mem
  have hamgm : 2 * (T * β) * √E_max ≤ (1 / 4) * E_max + 4 * (T * β) ^ 2 := by
    have hsq : 0 ≤ (√E_max / 2 - 2 * (T * β)) ^ 2 := sq_nonneg _
    have hsqrt_sq : √E_max ^ 2 = E_max := Real.sq_sqrt hE_max_nn
    nlinarith
  have hTα_E : T * α * E_max ≤ (1 / 4) * E_max := mul_le_mul_of_nonneg_right hTα hE_max_nn
  have hhalf : E_max ≤ 8 * (T * β) ^ 2 + 2 * (T * γ) := by linarith
  have hsq_rhs : E_max ≤ (3 * T * β + 2 * √(T * γ)) ^ 2 := by
    have h1 : (3 * T * β + 2 * √(T * γ)) ^ 2 =
        9 * (T * β) ^ 2 + 12 * (T * β) * √(T * γ) + 4 * (T * γ) := by
      have hsqg : √(T * γ) ^ 2 = T * γ := Real.sq_sqrt (mul_nonneg hT.le hγ)
      nlinarith
    have hcross : 0 ≤ 12 * (T * β) * √(T * γ) := by positivity
    nlinarith [sq_nonneg (T * β), mul_nonneg hT.le hγ]
  intro s hs
  exact Real.sqrt_le_iff.2 ⟨by positivity, (hs₀_max hs).trans hsq_rhs⟩

/-- Hilbert-product space `WithLp 2 (SquareTorus.HA a × SquareTorus.HA a)` for Mode-1 `(e₁, g₁)`,
carrying exact Euclidean norm `‖v‖ = √(‖v.1‖² + ‖v.2‖²)`. -/
abbrev PairHA (a : ℝ) := WithLp 2 (SquareTorus.HA a × SquareTorus.HA a)

/-- Helper: `‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2` on `PairHA a`. -/
lemma pairHA_norm_sq {a : ℝ} (v : PairHA a) : ‖v‖ ^ 2 = ‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2 := by
  simpa using (WithLp.prod_norm_sq_eq_of_L2 v)

/-- Helper: `‖v‖ = √(‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2)` on `PairHA a`. -/
lemma pairHA_norm_eq_sqrt {a : ℝ} (v : PairHA a) : ‖v‖ = √(‖v.ofLp.1‖ ^ 2 + ‖v.ofLp.2‖ ^ 2) := by
  rw [← pairHA_norm_sq v, Real.sqrt_sq (norm_nonneg v)]

/-- Continuous linear map constructing a `PairHA a` from two `SquareTorus.HA a` components. -/
def pairHAMkCLM (a : ℝ) : SquareTorus.HA a × SquareTorus.HA a →L[ℝ] PairHA a :=
  LinearMap.mkContinuous
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    √2 fun p => by
      change ‖(WithLp.toLp 2 p : PairHA a)‖ ≤ √2 * ‖p‖
      rw [pairHA_norm_eq_sqrt]
      have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
      have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt two_pos.le]
      nlinarith [norm_nonneg p.1, norm_nonneg p.2, norm_nonneg p]

/-- Continuous linear projections from `PairHA a` to its two `SquareTorus.HA a` components. -/
def pairHAFstCLM (a : ℝ) : PairHA a →L[ℝ] SquareTorus.HA a :=
  LinearMap.mkContinuous
    { toFun := fun v => v.ofLp.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun v => by
      change ‖v.ofLp.1‖ ≤ 1 * ‖v‖
      rw [one_mul, pairHA_norm_eq_sqrt]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖v.ofLp.2‖])

def pairHASndCLM (a : ℝ) : PairHA a →L[ℝ] SquareTorus.HA a :=
  LinearMap.mkContinuous
    { toFun := fun v => v.ofLp.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun v => by
      change ‖v.ofLp.2‖ ≤ 1 * ‖v‖
      rw [one_mul, pairHA_norm_eq_sqrt]
      exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖v.ofLp.1‖])

/-- Exact Mode-1 frozen generator `L₁(e, g) = (opK 1 g, -opD 1 e)` on `PairHA a`! -/
def mode1GenCLM {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus) :
    PairHA a →L[ℝ] PairHA a :=
  (pairHAMkCLM a).comp (ContinuousLinearMap.prod
    ((opKCLMTorus ha0 ha hP 1 le_rfl).comp (pairHASndCLM a))
    ((-(opDCLMTorus ha0 ha hP 1 le_rfl)).comp (pairHAFstCLM a)))

lemma mode1GenCLM_apply_fst {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    (v : PairHA a) :
    (mode1GenCLM ha0 ha hP v).ofLp.1 = opKCLMTorus ha0 ha hP 1 le_rfl v.ofLp.2 := rfl

lemma mode1GenCLM_apply_snd {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    (v : PairHA a) :
    (mode1GenCLM ha0 ha hP v).ofLp.2 = -(opDCLMTorus ha0 ha hP 1 le_rfl v.ofLp.1) := rfl

/-- Exact bridge between `(torusShear P).ip` on `Eplus = Icc a (π - a)` and `SquareTorus.HA a` inner product. -/
lemma torusShear_ip_eq_inner_HA {a : ℝ} (_ha0 : 0 < a) (ha : a < π / 2) {P : Profile}
    (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a) (u v : SquareTorus.HA a) :
    (torusShear P).ip (u : ℝ → ℝ) (v : ℝ → ℝ) = ⟪u, v⟫ := by
  have hlt : a < π - a := by linarith
  unfold Shear.ip
  change 2 * ∫ y in P.lo..P.hi, (u : ℝ → ℝ) y * (v : ℝ → ℝ) y = ⟪u, v⟫
  rw [hlo_eq, hhi_eq, intervalIntegral.integral_of_le hlt.le, L2.inner_def]
  change 2 * ∫ y in Ioc a (π - a), (u : ℝ → ℝ) y * (v : ℝ → ℝ) y =
    ∫ y, ⟪(u : ℝ → ℝ) y, (v : ℝ → ℝ) y⟫ ∂((2 : ENNReal) • volume.restrict (Icc a (π - a)))
  rw [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul, setIntegral_congr_set Ioc_ae_eq_Icc]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [real_inner_eq_re_inner]
  simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  ring

/-- `NormedSpace.exp (t • mode1GenCLM)` solves `(torusShear P).IsPairSol 1 0`! -/
theorem mode1_exp_isPairSol {a : ℝ} (ha0 : 0 < a) (ha : a < π / 2) {P : Profile} (hP : P.IsTorus)
    (hlo_eq : P.lo = a) (hhi_eq : P.hi = π - a) (v₀ : PairHA a) :
    let L := mode1GenCLM ha0 ha hP
    let e : ℝ → ℝ → ℝ := fun t => (((NormedSpace.exp (t • L)) v₀).ofLp.1 : ℝ → ℝ)
    let f : ℝ → ℝ → ℝ := fun t => (((NormedSpace.exp (t • L)) v₀).ofLp.2 : ℝ → ℝ)
    (torusShear P).IsPairSol 1 0 e f := by
  intro L e f
  have hEplus : (torusShear P).P.Eplus = Icc a (π - a) := by
    change Icc P.lo P.hi = Icc a (π - a); rw [hlo_eq, hhi_eq]
  have hmemLp_HA : ∀ u : SquareTorus.HA a, (torusShear P).L2 (u : ℝ → ℝ) := fun u => by
    unfold Shear.L2; rw [hEplus]; exact SquareTorus.memLp_μA_iff.1 (Lp.memLp u)
  refine ⟨fun t => ⟨hmemLp_HA _, hmemLp_HA _⟩, fun g hg t => ?_⟩
  have hg_memLp : MemLp g 2 (SquareTorus.μA a) := by
    unfold Shear.L2 at hg; rw [hEplus] at hg; exact SquareTorus.memLp_μA_iff.2 hg
  let g_HA : SquareTorus.HA a := hg_memLp.toLp g
  have hg_ae : (g_HA : ℝ → ℝ) =ᵐ[SquareTorus.μA a] g := hg_memLp.coeFn_toLp
  have hg_ae_vol : (g_HA : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (π - a))] g := SquareTorus.ae_μA_iff.1 hg_ae
  have hlt : a < π - a := by linarith
  have hip_congr : ∀ u : SquareTorus.HA a, (torusShear P).ip g (u : ℝ → ℝ) = ⟪g_HA, u⟫ := fun u => by
    rw [← torusShear_ip_eq_inner_HA ha0 ha hlo_eq hhi_eq g_HA u]
    unfold Shear.ip
    change 2 * ∫ y in P.lo..P.hi, g y * (u : ℝ → ℝ) y = 2 * ∫ y in P.lo..P.hi, (g_HA : ℝ → ℝ) y * (u : ℝ → ℝ) y
    congr 1
    rw [hlo_eq, hhi_eq, intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [hg_ae_vol] with y hy
    rw [hy]
  have hcomm : NormedSpace.exp (t • L) * L = L * NormedSpace.exp (t • L) :=
    ((Commute.smul_left (Commute.refl L) t).exp_left).eq
  have hd_curve : HasDerivAt (fun τ => (NormedSpace.exp (τ • L)) v₀)
      (L ((NormedSpace.exp (t • L)) v₀)) t := by
    have h1 := (hasDerivAt_exp_smul_const L t).clm_apply (hasDerivAt_const t v₀)
    have h2 : (NormedSpace.exp (t • L) * L) v₀ + (NormedSpace.exp (t • L)) 0 = L ((NormedSpace.exp (t • L)) v₀) := by
      rw [map_zero, add_zero, hcomm]; rfl
    rwa [h2] at h1
  constructor
  · have hfun : (fun τ => (torusShear P).ip g (e τ)) =
        fun τ => ⟪g_HA, pairHAFstCLM a ((NormedSpace.exp (τ • L)) v₀)⟫ := funext fun τ => hip_congr _
    rw [hfun]
    let hclm : PairHA a →L[ℝ] ℝ := (innerSL ℝ g_HA).comp (pairHAFstCLM a)
    have hd : HasDerivAt (fun τ => ⟪g_HA, pairHAFstCLM a ((NormedSpace.exp (τ • L)) v₀)⟫)
        (hclm (L ((NormedSpace.exp (t • L)) v₀))) t := by
      simpa only [hclm, Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
        (hclm.hasFDerivAt.comp_hasDerivAt t hd_curve)
    have hval : hclm (L ((NormedSpace.exp (t • L)) v₀)) = 1 * (torusShear P).ip g ((torusShear P).opK 1 0 (f t)) := by
      have hl : hclm (L ((NormedSpace.exp (t • L)) v₀)) =
          ⟪g_HA, opKCLMTorus ha0 ha hP 1 le_rfl ((NormedSpace.exp (t • L)) v₀).ofLp.2⟫ := rfl
      rw [hl, one_mul, ← torusShear_ip_eq_inner_HA ha0 ha hlo_eq hhi_eq g_HA _]
      unfold Shear.ip
      change 2 * ∫ y in P.lo..P.hi, (g_HA : ℝ → ℝ) y * (opKCLMTorus ha0 ha hP 1 le_rfl ((NormedSpace.exp (t • L)) v₀).ofLp.2 : ℝ → ℝ) y =
        2 * ∫ y in P.lo..P.hi, g y * (torusShear P).opK 1 0 (f t) y
      congr 1
      rw [hlo_eq, hhi_eq, intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
        setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae_vol, SquareTorus.ae_μA_iff.1 (opKCLMTorus_apply_ae ha0 ha hP hlo_eq hhi_eq 1 le_rfl ((NormedSpace.exp (t • L)) v₀).ofLp.2)] with y hy1 hy2
      rw [hy1, hy2]; rfl
    rwa [hval] at hd
  · have hfun : (fun τ => (torusShear P).ip g (f τ)) =
        fun τ => ⟪g_HA, pairHASndCLM a ((NormedSpace.exp (τ • L)) v₀)⟫ := funext fun τ => hip_congr _
    rw [hfun]
    let hclm : PairHA a →L[ℝ] ℝ := (innerSL ℝ g_HA).comp (pairHASndCLM a)
    have hd : HasDerivAt (fun τ => ⟪g_HA, pairHASndCLM a ((NormedSpace.exp (τ • L)) v₀)⟫)
        (hclm (L ((NormedSpace.exp (t • L)) v₀))) t := by
      simpa only [hclm, Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
        (hclm.hasFDerivAt.comp_hasDerivAt t hd_curve)
    have hval : hclm (L ((NormedSpace.exp (t • L)) v₀)) = -(1 * (torusShear P).ip g ((torusShear P).opD 1 0 (e t))) := by
      have hl : hclm (L ((NormedSpace.exp (t • L)) v₀)) =
          ⟪g_HA, -(opDCLMTorus ha0 ha hP 1 le_rfl ((NormedSpace.exp (t • L)) v₀).ofLp.1)⟫ := rfl
      rw [hl, inner_neg_right, one_mul, ← torusShear_ip_eq_inner_HA ha0 ha hlo_eq hhi_eq g_HA _]
      congr 1
      unfold Shear.ip
      change 2 * ∫ y in P.lo..P.hi, (g_HA : ℝ → ℝ) y * (opDCLMTorus ha0 ha hP 1 le_rfl ((NormedSpace.exp (t • L)) v₀).ofLp.1 : ℝ → ℝ) y =
        2 * ∫ y in P.lo..P.hi, g y * (torusShear P).opD 1 0 (e t) y
      congr 1
      rw [hlo_eq, hhi_eq, intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
        setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
      refine integral_congr_ae ?_
      filter_upwards [hg_ae_vol, SquareTorus.ae_μA_iff.1 (opDCLMTorus_apply_ae ha0 ha hP hlo_eq hhi_eq 1 le_rfl ((NormedSpace.exp (t • L)) v₀).ofLp.1)] with y hy1 hy2
      rw [hy1, hy2]; rfl
    rwa [hval] at hd

/-- **Mode-1 frozen semigroup operator bound from `SquareFam.first`:**
for `μ ∈ Ioc 0 μ₀`, `T = μ⁻¹ ≥ 1`, and `|t| ≤ T`, `‖NormedSpace.exp (t • mode1GenCLM) v₀‖ ≤ 6 * C_f * T * ‖v₀‖`! -/
theorem mode1_exp_norm_le {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    {T : ℝ} (hT1 : 1 ≤ T) (hTμ : T * μ ≤ 1) (t : ℝ) (ht : |t| ≤ T) (v₀ : PairHA a_f) :
    have ha0 : 0 < a_f := hF.a_pos
    have ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
    ‖(NormedSpace.exp (t • mode1GenCLM ha0 ha (hF.torus μ hμ))) v₀‖ ≤ 6 * max C_f 1 * T * ‖v₀‖ := by
  intro ha0 ha
  set P := fam μ
  have hP := hF.torus μ hμ
  have hlo := hF.lo_eq μ hμ
  have hhi := hF.hi_eq μ hμ
  obtain ⟨q, Pv, _, _, _, hevol⟩ := hF.first μ hμ
  have hps := mode1_exp_isPairSol ha0 ha hP hlo hhi v₀
  have hbd := hevol _ _ hps t
  have hnorm_eq : ∀ w : PairHA a_f, (torusShear P).pairNorm (w.ofLp.1 : ℝ → ℝ) (w.ofLp.2 : ℝ → ℝ) = ‖w‖ := fun w => by
    unfold Shear.pairNorm
    rw [torusShear_ip_eq_inner_HA ha0 ha hlo hhi w.ofLp.1 w.ofLp.1,
      torusShear_ip_eq_inner_HA ha0 ha hlo hhi w.ofLp.2 w.ofLp.2,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, pairHA_norm_eq_sqrt]
  rw [hnorm_eq, show (0 : ℝ) • mode1GenCLM ha0 ha hP = 0 from zero_smul _ _,
    NormedSpace.exp_zero, show ((1 : PairHA a_f →L[ℝ] PairHA a_f) v₀) = v₀ from rfl, hnorm_eq] at hbd
  have hμ0 : 0 < μ := hμ.1
  have h1 : |t| * μ ≤ 1 := (mul_le_mul_of_nonneg_right ht hμ0.le).trans hTμ
  have hexp : exp (|t| * μ) ≤ 3 := (Real.exp_le_exp.2 h1).trans (by linarith [Real.exp_one_lt_d9])
  have hfrac : |t| / (1 + |t| * μ) ≤ T := by
    calc |t| / (1 + |t| * μ) ≤ |t| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg t) zero_lt_one (by linarith [mul_nonneg (abs_nonneg t) hμ0.le])
      _ = |t| := div_one _
      _ ≤ T := ht
  have hfac : C_f * (1 + |t| / (1 + |t| * μ)) * exp (|t| * μ) ≤ 6 * max C_f 1 * T := by
    have hC : C_f ≤ max C_f 1 := le_max_left _ _
    have hC0 : 0 ≤ max C_f 1 := le_trans zero_le_one (le_max_right _ _)
    have h1T : 1 + |t| / (1 + |t| * μ) ≤ 2 * T := by linarith
    have h1T_nn : 0 ≤ 1 + |t| / (1 + |t| * μ) := by positivity
    calc C_f * (1 + |t| / (1 + |t| * μ)) * exp (|t| * μ)
        ≤ max C_f 1 * (2 * T) * 3 := by
          refine mul_le_mul ?_ hexp (exp_pos _).le (by positivity)
          exact mul_le_mul hC h1T h1T_nn hC0
      _ = 6 * max C_f 1 * T := by ring
  exact hbd.trans (mul_le_mul_of_nonneg_right hfac (norm_nonneg v₀))

/-- Power-series `AEStronglyMeasurable` helper: `x ↦ (A * NormedSpace.exp (f x • L)) (h x)` is
`AEStronglyMeasurable` for any measurable scalar `f` and `AEStronglyMeasurable` `h`, with ZERO
second-countability hypotheses on `E →L[ℝ] E`! -/
private lemma aestronglyMeasurable_exp_smul_apply {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A L : E →L[ℝ] E) {f : α → ℝ} (hf : AEMeasurable f μ)
    {h : α → E} (hh : AEStronglyMeasurable h μ) :
    AEStronglyMeasurable (fun x => (A * NormedSpace.exp (f x • L)) (h x)) μ := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  let g : ℕ → α → E := fun N x =>
    ∑ n ∈ Finset.range N, ((Nat.factorial n : ℝ)⁻¹ * (f x) ^ n) • ((A * L ^ n) (h x))
  have hg_meas : ∀ N : ℕ, AEStronglyMeasurable (g N) μ := fun N => by
    have hfun : g N = ∑ n ∈ Finset.range N, fun x => ((Nat.factorial n : ℝ)⁻¹ * (f x) ^ n) • ((A * L ^ n) (h x)) := by
      ext x; simp [g, Finset.sum_apply]
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum _ fun n _ =>
      (aestronglyMeasurable_const.mul (hf.pow_const n).aestronglyMeasurable).smul
        ((A * L ^ n).continuous.comp_aestronglyMeasurable hh)
  refine aestronglyMeasurable_of_tendsto_ae atTop hg_meas (Eventually.of_forall fun x => ?_)
  have hsum := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (𝔸 := E →L[ℝ] E) (f x • L)
  have hsum_A := (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) A).hasSum hsum
  have hsum_eval := (ContinuousLinearMap.apply ℝ E (h x)).hasSum hsum_A
  have htend := hsum_eval.tendsto_sum_nat
  refine htend.congr fun N => ?_
  dsimp only [g]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hterm : NormedSpace.expSeries ℝ (E →L[ℝ] E) n (fun _ => f x • L) =
      ((Nat.factorial n : ℝ)⁻¹ • (f x • L) ^ n) := by
    simp only [NormedSpace.expSeries_apply_eq]
  change (A * (NormedSpace.expSeries ℝ (E →L[ℝ] E) n (fun _ => f x • L))) (h x) =
    ((Nat.factorial n : ℝ)⁻¹ * f x ^ n) • (A * L ^ n) (h x)
  rw [hterm, smul_pow, mul_smul_comm, mul_smul_comm, smul_smul]; rfl

/-- **Bochner Duhamel bound for Mode-1 on `Icc (-T) 0` (`T ≥ 1`, `T * μ ≤ 1`):**
if `v ∈ C(Icc (-T) 0, PairHA a_f)` satisfies `v s = ∫ τ in (-T)..s, (mode1GenCLM (v τ) + h τ)`
with `h` `AEStronglyMeasurable` and `‖h τ‖ ≤ M_h` on `Icc (-T) 0`, then for all `s ∈ Icc (-T) 0`:
`‖v s‖ ≤ 6 * max C_f 1 * T ^ 2 * M_h`! -/
theorem mode1_duhamel_bound {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) {μ : ℝ} (hμ : μ ∈ Ioc 0 μ₀)
    {T M_h : ℝ} (hT1 : 1 ≤ T) (hTμ : T * μ ≤ 1) (hMh : 0 ≤ M_h)
    (v : C(Icc (-T) 0, PairHA a_f)) (h : ℝ → PairHA a_f)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Icc (-T) 0)))
    (hh_bd : ∀ τ ∈ Icc (-T) 0, ‖h τ‖ ≤ M_h)
    (hv_eq : ∀ s : Icc (-T) 0,
      v s = ∫ τ in (-T)..(s : ℝ),
        (mode1GenCLM hF.a_pos (by linarith [hF.a_lt, pi_pos]) (hF.torus μ hμ)
          (v (Set.projIcc (-T) 0 (by linarith) τ)) + h τ)) :
    ∀ s : Icc (-T) 0, ‖v s‖ ≤ 6 * max C_f 1 * T ^ 2 * M_h := by
  have ha0 : 0 < a_f := hF.a_pos
  have ha : a_f < π / 2 := by linarith [hF.a_lt, pi_pos]
  have hP := hF.torus μ hμ
  have hT_pos : 0 < T := by linarith
  have hab : (-T : ℝ) ≤ 0 := by linarith
  let L : PairHA a_f →L[ℝ] PairHA a_f := mode1GenCLM ha0 ha hP
  have hE_cont : Continuous (fun t : ℝ => NormedSpace.exp (t • L)) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const L t).continuousAt
  have hEh_int : IntegrableOn (fun τ : ℝ => (NormedSpace.exp ((-τ) • L)) (h τ)) (Icc (-T) 0) volume := by
    have hE_neg_cont : Continuous (fun τ : ℝ => NormedSpace.exp ((-τ) • L)) :=
      hE_cont.comp continuous_neg
    obtain ⟨M_E, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hE_neg_cont.continuousOn (s := Icc (-T) 0))
    have hmeas : AEStronglyMeasurable (fun τ : ℝ => (NormedSpace.exp ((-τ) • L)) (h τ))
        (volume.restrict (Icc (-T) 0)) := by
      simpa only [one_mul] using aestronglyMeasurable_exp_smul_apply
        (1 : PairHA a_f →L[ℝ] PairHA a_f) L (f := fun τ => -τ) continuous_neg.measurable.aemeasurable hh_meas
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max M_E 0 * M_h)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul ((hME τ hτ).trans (le_max_left _ _)) (hh_bd τ hτ) (norm_nonneg _) (le_max_right _ _))
  let w : ℝ → PairHA a_f := fun s => ∫ τ in (-T)..s, (NormedSpace.exp ((-τ) • L)) (h τ)
  have hw_cont : ContinuousOn w (Icc (-T) 0) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval'
      (hEh_int.mono_set (by rw [uIcc_of_le hab])).intervalIntegrable
      (by rw [uIcc_of_le hab]; exact left_mem_Icc.2 hab)
    rwa [uIcc_of_le hab] at h1
  let y_fn : ℝ → PairHA a_f := fun s => (NormedSpace.exp (s • L)) (w s)
  have hy_cont : ContinuousOn y_fn (Icc (-T) 0) := hE_cont.continuousOn.clm_apply hw_cont
  let y : C(Icc (-T) 0, PairHA a_f) := ⟨fun s => y_fn s, hy_cont.comp_continuous continuous_subtypeVal fun s => s.2⟩
  have hy_duhamel : ∀ s ∈ Icc (-T) 0,
      y_fn s = ∫ τ in (-T)..s, (NormedSpace.exp ((s - τ) • L)) (h τ) := fun s hs => by
    let _ : NormedAlgebra ℚ (PairHA a_f →L[ℝ] PairHA a_f) := NormedAlgebra.restrictScalars ℚ ℝ _
    dsimp only [y_fn, w]
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm (NormedSpace.exp (s • L))
      (hEh_int.mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) hs)).intervalIntegrable]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    have hcomm : Commute (s • L) ((-τ) • L) := ((Commute.refl L).smul_left s).smul_right (-τ)
    have hadd : (s - τ) • L = s • L + (-τ) • L := by rw [sub_eq_add_neg, add_smul]
    rw [hadd, NormedSpace.exp_add_of_commute hcomm]; rfl
  have hy_ode : ∀ s : Icc (-T) 0,
      y s = (0 : PairHA a_f) + ∫ τ in (-T)..(s : ℝ), (L (y (Set.projIcc (-T) 0 hab τ)) + h τ) := fun s => by
    rw [zero_add]
    have hLy_eq : ∀ τ ∈ uIcc (-T) (s : ℝ),
        L (y (Set.projIcc (-T) 0 hab τ)) = L (y_fn τ) := fun τ hτ => by
      have hτ_Icc : τ ∈ Icc (-T) 0 := (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2) hτ
      change L (y_fn (Set.projIcc (-T) 0 hab τ)) = L (y_fn τ)
      rw [Set.projIcc_of_mem hab hτ_Icc]
    have hL_int : IntervalIntegrable (fun τ => L (y (Set.projIcc (-T) 0 hab τ))) volume (-T) (s : ℝ) := by
      have hLy_c : ContinuousOn (fun τ => L (y_fn τ)) (Icc (-T) 0) := L.continuous.comp_continuousOn hy_cont
      exact ((hLy_c.mono (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).congr
        fun τ hτ => hLy_eq τ hτ).intervalIntegrable
    have hh_int : IntervalIntegrable h volume (-T) (s : ℝ) := by
      have h1 : IntegrableOn h (Icc (-T) 0) volume := by
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_h)).mono' hh_meas ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hh_bd τ hτ
      exact (h1.mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable
    rw [intervalIntegral.integral_add hL_int hh_int, intervalIntegral.integral_congr hLy_eq]
    have hsub_I : Ioc (-T) (s : ℝ) ⊆ Icc (-T) 0 := fun x hx => ⟨hx.1.le, hx.2.trans s.2.2⟩
    let Φ : ℝ × ℝ → PairHA a_f := fun p =>
      if p.2 ≤ p.1 then (L * NormedSpace.exp ((p.1 - p.2) • L)) (h p.2) else 0
    have hΦ_int : Integrable Φ ((volume.restrict (Ioc (-T) (s : ℝ))).prod (volume.restrict (Ioc (-T) (s : ℝ)))) := by
      have hcont_K : Continuous (fun p : ℝ × ℝ => L * NormedSpace.exp ((p.1 - p.2) • L)) :=
        continuous_const.mul (hE_cont.comp (continuous_fst.sub continuous_snd))
      have hbox : IsCompact (Icc (-T) 0 ×ˢ Icc (-T) 0) := isCompact_Icc.prod isCompact_Icc
      obtain ⟨M_K, hMK⟩ := hbox.exists_bound_of_continuousOn hcont_K.continuousOn
      have hmeas_Φ : AEStronglyMeasurable Φ
          ((volume.restrict (Ioc (-T) (s : ℝ))).prod (volume.restrict (Ioc (-T) (s : ℝ)))) := by
        have hbody := aestronglyMeasurable_exp_smul_apply
          (μ := (volume.restrict (Ioc (-T) (s : ℝ))).prod (volume.restrict (Ioc (-T) (s : ℝ))))
          L L (f := fun p : ℝ × ℝ => p.1 - p.2)
          (continuous_fst.sub continuous_snd).measurable.aemeasurable
          ((hh_meas.mono_measure (Measure.restrict_mono hsub_I le_rfl)).comp_snd)
        have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
          isClosed_le continuous_snd continuous_fst |>.measurableSet
        have heq : Φ = {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => (L * NormedSpace.exp ((p.1 - p.2) • L)) (h p.2)) := by
          ext p; dsimp only [Φ, Set.indicator, Set.mem_ofPred_eq]
        rw [heq]; exact hbody.indicator hset
      have hfin : IsFiniteMeasure ((volume.restrict (Ioc (-T) (s : ℝ))).prod (volume.restrict (Ioc (-T) (s : ℝ)))) := by
        have : IsFiniteMeasure (volume.restrict (Ioc (-T) (s : ℝ))) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        infer_instance
      refine (integrable_const (max M_K 0 * M_h)).mono' hmeas_Φ ?_
      have hae : ∀ᵐ p ∂((volume.restrict (Ioc (-T) (s : ℝ))).prod (volume.restrict (Ioc (-T) (s : ℝ)))),
          p.1 ∈ Icc (-T) 0 ∧ p.2 ∈ Icc (-T) 0 := by
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        exact ⟨hsub_I hp.1, hsub_I hp.2⟩
      filter_upwards [hae] with p ⟨hp1, hp2⟩
      dsimp only [Φ]
      split_ifs
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul ((hMK p ⟨hp1, hp2⟩).trans (le_max_left _ _)) (hh_bd p.2 hp2) (norm_nonneg _) (le_max_right _ _))
      · rw [norm_zero]; exact mul_nonneg (le_max_right _ _) hMh
    have hL_fub : (∫ τ in (-T)..(s : ℝ), L (y_fn τ)) =
        ∫ p, Φ p ∂((volume.restrict (Ioc (-T) (s : ℝ))).prod (volume.restrict (Ioc (-T) (s : ℝ)))) := by
      rw [integral_prod _ hΦ_int, intervalIntegral.integral_of_le s.2.1]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      rw [hy_duhamel τ (hsub_I hτ),
        ← ContinuousLinearMap.intervalIntegral_comp_comm L
          (by
            have h1 : IntegrableOn (fun σ => (NormedSpace.exp ((τ - σ) • L)) (h σ)) (Icc (-T) 0) volume := by
              have hEc : Continuous (fun σ : ℝ => NormedSpace.exp ((τ - σ) • L)) :=
                hE_cont.comp (continuous_const.sub continuous_id)
              obtain ⟨M_E, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn (hEc.continuousOn (s := Icc (-T) 0))
              have hm : AEStronglyMeasurable (fun σ => (NormedSpace.exp ((τ - σ) • L)) (h σ)) (volume.restrict (Icc (-T) 0)) := by
                simpa only [one_mul] using aestronglyMeasurable_exp_smul_apply
                  (1 : PairHA a_f →L[ℝ] PairHA a_f) L (f := fun σ => τ - σ)
                  (continuous_const.sub continuous_id).measurable.aemeasurable hh_meas
              refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max M_E 0 * M_h)).mono' hm ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
              exact (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul ((hME σ hσ).trans (le_max_left _ _)) (hh_bd σ hσ) (norm_nonneg _) (le_max_right _ _))
            exact (h1.mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) (hsub_I hτ))).intervalIntegrable)]
      rw [intervalIntegral.integral_of_le hτ.1.le]
      have hsplit : Ioc (-T) (s : ℝ) = Ioc (-T) τ ∪ Ioc τ (s : ℝ) := (Ioc_union_Ioc_eq_Ioc hτ.1.le hτ.2).symm
      rw [hsplit, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (by
          have hEc : Continuous (fun σ : ℝ => L * NormedSpace.exp ((τ - σ) • L)) :=
            continuous_const.mul (hE_cont.comp (continuous_const.sub continuous_id))
          obtain ⟨M_K, hMK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hEc.continuousOn (s := Icc (-T) 0))
          have hsub1 : Ioc (-T) τ ⊆ Icc (-T) 0 := fun x hx => ⟨hx.1.le, (hx.2.trans hτ.2).trans s.2.2⟩
          refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := max M_K 0 * M_h)).mono' ?_ ?_
          · have h1 := aestronglyMeasurable_exp_smul_apply L L (f := fun σ => τ - σ)
              (continuous_const.sub continuous_id).measurable.aemeasurable
              (hh_meas.mono_measure (Measure.restrict_mono hsub1 le_rfl))
            refine h1.congr ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
            dsimp only [Φ]; rw [ite_eq_left hσ.2]
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ
            dsimp only [Φ]; rw [ite_eq_left hσ.2]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul ((hMK σ (hsub1 hσ)).trans (le_max_left _ _)) (hh_bd σ (hsub1 hσ)) (norm_nonneg _) (le_max_right _ _)))
        (by
          have hzero : EqOn (fun σ => Φ (τ, σ)) 0 (Ioc τ (s : ℝ)) := fun σ hσ => by
            simp [Φ, not_le.2 hσ.1]
          exact (integrableOn_zero (s := Ioc τ (s : ℝ)) (μ := volume)).congr_fun hzero.symm measurableSet_Ioc)]
      have hzero2 : ∫ σ in Ioc τ (s : ℝ), Φ (τ, σ) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun σ hσ => by simp [Φ, not_le.2 hσ.1]
      rw [hzero2, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ => ?_
      dsimp only [Φ]; rw [ite_eq_left hσ.2]; rfl
    rw [hL_fub, integral_prod_symm _ hΦ_int]
    have hinner : ∀ σ ∈ Ioc (-T) (s : ℝ),
        (∫ τ in Ioc (-T) (s : ℝ), Φ (τ, σ)) = (NormedSpace.exp (((s : ℝ) - σ) • L)) (h σ) - h σ := fun σ hσ => by
      have hsplit : Ioc (-T) (s : ℝ) = Ioc (-T) σ ∪ Ioc σ (s : ℝ) := (Ioc_union_Ioc_eq_Ioc hσ.1.le hσ.2).symm
      have hi1 : IntegrableOn (fun τ => Φ (τ, σ)) (Ioc (-T) σ) volume := by
        have hzero : EqOn (fun τ => Φ (τ, σ)) 0 (Ioo (-T) σ) := fun τ hτ => by
          simp [Φ, not_le.2 hτ.2]
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (integrableOn_zero (s := Ioo (-T) σ) (μ := volume)).congr_fun hzero.symm measurableSet_Ioo
      have hi2 : IntegrableOn (fun τ => Φ (τ, σ)) (Ioc σ (s : ℝ)) volume := by
        have hcont : ContinuousOn (fun τ => (L * NormedSpace.exp ((τ - σ) • L)) (h σ)) (Icc σ (s : ℝ)) :=
          ((continuous_const.mul (hE_cont.comp (continuous_id.sub continuous_const))).clm_apply continuous_const).continuousOn
        exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
          (fun τ hτ => by dsimp only [Φ]; rw [ite_eq_left hτ.1.le]) measurableSet_Ioc
      rw [hsplit, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi1 hi2]
      have hz1 : ∫ τ in Ioc (-T) σ, Φ (τ, σ) = 0 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
        exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ => by simp [Φ, not_le.2 hτ.2]
      rw [hz1, zero_add]
      have hcongr2 : (∫ τ in Ioc σ (s : ℝ), Φ (τ, σ)) = ∫ τ in Ioc σ (s : ℝ), (L * NormedSpace.exp ((τ - σ) • L)) (h σ) :=
        setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by dsimp only [Φ]; rw [ite_eq_left hτ.1.le]
      rw [hcongr2, ← intervalIntegral.integral_of_le hσ.2]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := σ) (b := (s : ℝ))
        (f := fun τ => (NormedSpace.exp ((τ - σ) • L)) (h σ))
        (f' := fun τ => (L * NormedSpace.exp ((τ - σ) • L)) (h σ))
        (fun τ _ => by
          have hd0 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t - σ) • L))
              (NormedSpace.exp ((τ - σ) • L) * L) τ :=
            (hasDerivAt_exp_smul_const L (τ - σ)).comp_sub_const τ σ
          have hd1 := hd0.clm_apply (hasDerivAt_const τ (h σ))
          have hcomm : NormedSpace.exp ((τ - σ) • L) * L = L * NormedSpace.exp ((τ - σ) • L) :=
            ((Commute.smul_left (Commute.refl L) (τ - σ)).exp_left).eq
          have hval : (NormedSpace.exp ((τ - σ) • L) * L) (h σ) + (NormedSpace.exp ((τ - σ) • L)) 0 =
              (L * NormedSpace.exp ((τ - σ) • L)) (h σ) := by
            rw [map_zero, add_zero, hcomm]
          rwa [hval] at hd1)
        (((continuous_const.mul (hE_cont.comp (continuous_id.sub continuous_const))).clm_apply continuous_const).intervalIntegrable _ _)
      rw [hftc, sub_self, zero_smul, NormedSpace.exp_zero]; rfl
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, ← intervalIntegral.integral_of_le s.2.1]
    have hEsh_int : IntervalIntegrable (fun σ => (NormedSpace.exp (((s : ℝ) - σ) • L)) (h σ)) volume (-T) (s : ℝ) := by
      have h1 : IntegrableOn (fun σ => (NormedSpace.exp (((s : ℝ) - σ) • L)) (h σ)) (Icc (-T) 0) volume := by
        have hEc : Continuous (fun σ : ℝ => NormedSpace.exp (((s : ℝ) - σ) • L)) :=
          hE_cont.comp (continuous_const.sub continuous_id)
        obtain ⟨M_E, hME⟩ := isCompact_Icc.exists_bound_of_continuousOn (hEc.continuousOn (s := Icc (-T) 0))
        have hm : AEStronglyMeasurable (fun σ => (NormedSpace.exp (((s : ℝ) - σ) • L)) (h σ)) (volume.restrict (Icc (-T) 0)) := by
          simpa only [one_mul] using aestronglyMeasurable_exp_smul_apply
            (1 : PairHA a_f →L[ℝ] PairHA a_f) L (f := fun σ => (s : ℝ) - σ)
            (continuous_const.sub continuous_id).measurable.aemeasurable hh_meas
        refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := max M_E 0 * M_h)).mono' hm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul ((hME σ hσ).trans (le_max_left _ _)) (hh_bd σ hσ) (norm_nonneg _) (le_max_right _ _))
      exact (h1.mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable
    rw [intervalIntegral.integral_sub hEsh_int hh_int, ← hy_duhamel s s.2]
    change y_fn s = (y_fn s - ∫ σ in (-T)..(s : ℝ), h σ) + ∫ τ in (-T)..(s : ℝ), h τ
    abel
  have huniq := Cyl.linear_banach_ode_sot_exists_unique hab (left_mem_Icc.2 hab) (norm_nonneg L) hMh
    (fun _ => L) h (fun _ => aestronglyMeasurable_const) hh_meas (fun _ _ => le_rfl) hh_bd (0 : PairHA a_f)
  have hv_ode : ∀ s : Icc (-T) 0,
      v s = (0 : PairHA a_f) + ∫ τ in (-T)..(s : ℝ), (L (v (Set.projIcc (-T) 0 hab τ)) + h τ) := fun s => by
    rw [zero_add]; exact hv_eq s
  have hvy : v = y := huniq.unique hv_ode hy_ode
  intro s
  rw [hvy]
  change ‖y_fn s‖ ≤ _
  rw [hy_duhamel s s.2]
  have hbd_int : ∀ τ ∈ uIoc (-T) (s : ℝ),
      ‖(NormedSpace.exp (((s : ℝ) - τ) • L)) (h τ)‖ ≤ 6 * max C_f 1 * T * M_h := fun τ hτ => by
    rw [uIoc_of_le s.2.1] at hτ
    have hτ_Icc : τ ∈ Icc (-T) 0 := ⟨hτ.1.le, hτ.2.trans s.2.2⟩
    have hdiff_le : |(s : ℝ) - τ| ≤ T := by
      rw [abs_of_nonneg (sub_nonneg.2 hτ.2)]; linarith [s.2.2, hτ.1]
    have h1 := mode1_exp_norm_le hF hμ hT1 hTμ ((s : ℝ) - τ) hdiff_le (h τ)
    exact h1.trans (mul_le_mul_of_nonneg_left (hh_bd τ hτ_Icc) (by positivity))
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
  have hlen : |(s : ℝ) - (-T)| ≤ T := by
    rw [abs_of_nonneg (by linarith [s.2.1])]; linarith [s.2.2]
  calc ‖∫ τ in (-T)..(s : ℝ), (NormedSpace.exp (((s : ℝ) - τ) • L)) (h τ)‖
      ≤ 6 * max C_f 1 * T * M_h * |(s : ℝ) - (-T)| := hnorm_le
    _ ≤ 6 * max C_f 1 * T * M_h * T := mul_le_mul_of_nonneg_left hlen (by positivity)
    _ = 6 * max C_f 1 * T ^ 2 * M_h := by ring

/-! ### Section 2: `sobolevRep` Parity/Periodicity Helpers, `TorusLinData`, and Galerkin ODE Solver -/

/-- `sobolevRep 1 (stripOfTorus P)` preserves `OddGraph` for `PerX 1` functions! -/
lemma sobolevRep_oddGraph {P : Profile} (hP : P.IsTorus) {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hf_per : PerX 1 f) (hf : HmLe 1 P 2 f A) (hodd : OddGraph f) :
    OddGraph (sobolevRep 1 (stripOfTorus P) f) := by
  have hPs := stripOfTorus_isStrip hP
  have hspec := sobolevRep_spec (N := 1) le_rfl hPs hA (by simpa [HmLe_stripOfTorus_iff] using hf)
  let g : ℝ × ℝ → ℝ := fun q => -(sobolevRep 1 (stripOfTorus P) f (-q))
  have hE_neg : ∀ y : ℝ, -y ∈ (stripOfTorus P).E ↔ y ∈ (stripOfTorus P).E := fun y => by
    change |-y| ∈ Icc P.lo P.hi ↔ |y| ∈ Icc P.lo P.hi; rw [abs_neg]
  have hg_per : PerX 1 g := fun q => by
    dsimp only [g]
    have hper := hspec.1 (-q.1 - 2 * π * 1, -q.2)
    simp only [Nat.cast_one] at hper
    have harg : (-q.1 - 2 * π * 1 + 2 * π * 1, -q.2) = (-q.1, -q.2) := by ext <;> [ring; rfl]
    rw [harg] at hper
    have hneg : -(q.1 + 2 * π * 1, q.2) = (-q.1 - 2 * π * 1, -q.2) := by ext <;> [simp; simp]; ring
    rw [hneg, ← hper]; rfl
  have hg_cont : ContinuousOn g ((univ : Set ℝ) ×ˢ (stripOfTorus P).E) :=
    (hspec.2.1.comp continuousOn_neg fun (q : ℝ × ℝ) (hq : q ∈ (univ : Set ℝ) ×ˢ (stripOfTorus P).E) =>
      ⟨trivial, (hE_neg q.2).2 hq.2⟩).neg
  have hneg_ae : g =ᵐ[cylMeasure 1 (stripOfTorus P)] f := by
    have hmp : MeasurePreserving (fun q : ℝ × ℝ => (-q.1 + 2 * π * 1, -q.2))
        (cylMeasure 1 (stripOfTorus P)) (cylMeasure 1 (stripOfTorus P)) := by
      rw [cylMeasure_eq_cylMeas]
      have h1 : MeasurePreserving (fun x : ℝ => -x + 2 * π * 1)
          (volume.restrict (Ioc (0 : ℝ) (2 * π * 1))) (volume.restrict (Ioc (0 : ℝ) (2 * π * 1))) := by
        have hmp_sub := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * π * 1))
        have hpre : (fun x : ℝ => 2 * π * 1 - x) ⁻¹' Ioo (0 : ℝ) (2 * π * 1) = Ioo (0 : ℝ) (2 * π * 1) := by
          ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
        have hmp_ioo : MeasurePreserving (fun x : ℝ => -x + 2 * π * 1)
            (volume.restrict (Ioo (0 : ℝ) (2 * π * 1))) (volume.restrict (Ioo (0 : ℝ) (2 * π * 1))) := by
          have hfn : (fun x : ℝ => -x + 2 * π * 1) = fun x => 2 * π * 1 - x := funext fun x => by ring
          rw [hfn]
          have h := hmp_sub.restrict_preimage (s := Ioo (0 : ℝ) (2 * π * 1)) measurableSet_Ioo
          rwa [hpre] at h
        rwa [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hmp_ioo
      have h2 : MeasurePreserving (fun y : ℝ => -y)
          (volume.restrict (symE (stripOfTorus P).lo (stripOfTorus P).hi))
          (volume.restrict (symE (stripOfTorus P).lo (stripOfTorus P).hi)) := by
        have hpre : (fun y : ℝ => -y) ⁻¹' symE P.lo P.hi = symE P.lo P.hi := by
          ext y; simp [symE, abs_neg]
        change MeasurePreserving (fun y : ℝ => -y) (volume.restrict (symE P.lo P.hi)) (volume.restrict (symE P.lo P.hi))
        have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage (s := symE P.lo P.hi) (measurableSet_symE hP.lo_pos)
        rwa [hpre] at h
      exact h1.prod h2
    have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hspec.2.2.2
    filter_upwards [hcomp] with q hq
    dsimp only [g, Function.comp_apply] at hq ⊢
    have hper_s : sobolevRep 1 (stripOfTorus P) f (-q.1 + 2 * π * 1, -q.2) =
        sobolevRep 1 (stripOfTorus P) f (-q) := hspec.1 (-q.1, -q.2)
    have hper_f : f (-q.1 + 2 * π * 1, -q.2) = f (-q) := hf_per (-q.1, -q.2)
    rw [hper_s, hper_f] at hq
    rw [hq, hodd q]; ring
  have heqE := eqOn_of_perX_continuousOn_ae_eq zero_lt_one hPs hg_per hspec.1 hg_cont hspec.2.1
    (hneg_ae.trans hspec.2.2.2.symm)
  intro q
  by_cases hqE : q.2 ∈ (stripOfTorus P).E
  · have h := heqE ⟨trivial, hqE⟩
    dsimp only [g] at h; linarith
  · have hnqE : (-q).2 ∉ (stripOfTorus P).E := fun h => hqE ((hE_neg q.2).1 h)
    rw [hspec.2.2.1 (-q) hnqE, hspec.2.2.1 q hqE, neg_zero]

/-- `sobolevRep 1 (stripOfTorus P)` preserves `π`-periodicity (`h(x + π, y) = h(x, y)`)! -/
lemma sobolevRep_halfPer {P : Profile} (hP : P.IsTorus) {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hf : HmLe 1 P 2 f A) (hhp : ∀ x y : ℝ, f (x + π, y) = f (x, y)) :
    ∀ x y : ℝ, sobolevRep 1 (stripOfTorus P) f (x + π, y) = sobolevRep 1 (stripOfTorus P) f (x, y) := by
  have hPs := stripOfTorus_isStrip hP
  have hspec := sobolevRep_spec (N := 1) le_rfl hPs hA (by simpa [HmLe_stripOfTorus_iff] using hf)
  let g : ℝ × ℝ → ℝ := fun q => sobolevRep 1 (stripOfTorus P) f (q.1 + π, q.2)
  have hg_per : PerX 1 g := fun q => by
    dsimp only [g]
    have harg : (q.1 + 2 * π * 1 + π, q.2) = (q.1 + π + 2 * π * 1, q.2) := by ext <;> [ring; rfl]
    have h1 := hspec.1 (q.1 + π, q.2)
    simp only [Nat.cast_one] at h1
    rw [harg, h1]
  have hg_cont : ContinuousOn g ((univ : Set ℝ) ×ˢ (stripOfTorus P).E) :=
    hspec.2.1.comp ((continuousOn_fst.add continuousOn_const).prodMk continuousOn_snd) fun _ hq => ⟨trivial, hq.2⟩
  have hshift_ae : g =ᵐ[cylMeasure 1 (stripOfTorus P)] f := by
    have hper_f : PerX 1 f := fun q => by
      have harg : (q.1 + 2 * π * 1, q.2) = ((q.1 + π) + π, q.2) := by ext <;> [ring; rfl]
      rw [harg, hhp (q.1 + π) q.2, hhp q.1 q.2]
    have hmp : MeasurePreserving (fun q : ℝ × ℝ => (if q.1 ≤ π then q.1 + π else q.1 - π, q.2))
        (cylMeasure 1 (stripOfTorus P)) (cylMeasure 1 (stripOfTorus P)) := by
      rw [cylMeasure_eq_cylMeas]
      have h1 : MeasurePreserving (fun x : ℝ => if x ≤ π then x + π else x - π)
          (volume.restrict (Ioc (0 : ℝ) (2 * π * 1))) (volume.restrict (Ioc (0 : ℝ) (2 * π * 1))) := by
        have hmeas_fn : Measurable (fun x : ℝ => if x ≤ π then x + π else x - π) :=
          Measurable.ite measurableSet_Iic (measurable_id.add measurable_const) (measurable_id.sub measurable_const)
        refine ⟨hmeas_fn, ?_⟩
        ext s hs
        rw [Measure.map_apply hmeas_fn hs, Measure.restrict_apply (hs.preimage hmeas_fn), Measure.restrict_apply hs]
        have hsplit : Ioc (0 : ℝ) (2 * π * 1) = Ioc 0 π ∪ Ioc π (2 * π * 1) :=
          (Ioc_union_Ioc_eq_Ioc pi_pos.le (by linarith [pi_pos])).symm
        have hdisj : Disjoint (Ioc (0 : ℝ) π) (Ioc π (2 * π * 1)) := Ioc_disjoint_Ioc_of_le le_rfl
        have hpre_split : ((fun x : ℝ => if x ≤ π then x + π else x - π) ⁻¹' s) ∩ Ioc 0 (2 * π * 1) =
            (((fun x => x + π) ⁻¹' s) ∩ Ioc 0 π) ∪ (((fun x => x - π) ⁻¹' s) ∩ Ioc π (2 * π * 1)) := by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_union, mem_Ioc]
          constructor
          · rintro ⟨hx, h0, h2⟩
            by_cases hle : x ≤ π
            · left; rw [ite_eq_left hle] at hx; exact ⟨hx, h0, hle⟩
            · right; rw [ite_eq_right hle] at hx; exact ⟨hx, not_le.1 hle, h2⟩
          · rintro (⟨hx, h0, hle⟩ | ⟨hx, hgt, h2⟩)
            · exact ⟨by rwa [ite_eq_left hle], h0, hle.trans (by linarith [pi_pos])⟩
            · exact ⟨by rwa [ite_eq_right (not_le.2 hgt)], pi_pos.trans hgt, h2⟩
        have hms2 : MeasurableSet (((fun x : ℝ => x - π) ⁻¹' s) ∩ Ioc π (2 * π * 1)) :=
          (hs.preimage (measurable_id.sub measurable_const)).inter measurableSet_Ioc
        rw [hpre_split, measure_union (hdisj.mono inter_subset_right inter_subset_right) hms2]
        have hA : volume (((fun x : ℝ => x + π) ⁻¹' s) ∩ Ioc 0 π) = volume (s ∩ Ioc π (2 * π * 1)) := by
          have heq : ((fun x : ℝ => x + π) ⁻¹' s) ∩ Ioc 0 π = (fun x => x + π) ⁻¹' (s ∩ Ioc π (2 * π * 1)) := by
            ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioc]
            constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
          rw [heq]
          exact (measurePreserving_add_right volume π).measure_preimage (hs.inter measurableSet_Ioc).nullMeasurableSet
        have hB : volume (((fun x : ℝ => x - π) ⁻¹' s) ∩ Ioc π (2 * π * 1)) = volume (s ∩ Ioc 0 π) := by
          have heq : ((fun x : ℝ => x - π) ⁻¹' s) ∩ Ioc π (2 * π * 1) = (fun x => x - π) ⁻¹' (s ∩ Ioc 0 π) := by
            ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioc]
            constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
          rw [heq]
          exact (measurePreserving_sub_right volume π).measure_preimage (hs.inter measurableSet_Ioc).nullMeasurableSet
        rw [hA, hB, add_comm, ← measure_union (hdisj.mono inter_subset_right inter_subset_right) (hs.inter measurableSet_Ioc),
          ← Set.inter_union_distrib_left, ← hsplit]
      exact h1.prod (MeasurePreserving.id _)
    have hcomp := hmp.quasiMeasurePreserving.ae_eq_comp hspec.2.2.2
    filter_upwards [hcomp] with q hq
    dsimp only [g, Function.comp_apply] at hq ⊢
    by_cases hle : q.1 ≤ π
    · rw [ite_eq_left hle] at hq; rw [hq, hhp q.1 q.2]
    · rw [ite_eq_right hle] at hq
      have hs1 : sobolevRep 1 (stripOfTorus P) f (q.1 - π, q.2) = sobolevRep 1 (stripOfTorus P) f (q.1 + π, q.2) := by
        have h := hspec.1 (q.1 - π, q.2)
        simp only [Nat.cast_one] at h
        have harg : (q.1 - π + 2 * π * 1, q.2) = (q.1 + π, q.2) := by ext <;> [ring; rfl]
        rw [harg] at h; exact h.symm
      have hf1 : f (q.1 - π, q.2) = f (q.1 + π, q.2) := by
        have h := hper_f (q.1 - π, q.2)
        have harg : (q.1 - π + 2 * π * 1, q.2) = (q.1 + π, q.2) := by ext <;> [ring; rfl]
        rw [harg] at h; exact h.symm
      rw [hs1, hf1, hhp q.1 q.2] at hq; exact hq
  have heqE := eqOn_of_perX_continuousOn_ae_eq zero_lt_one hPs hg_per hspec.1 hg_cont hspec.2.1
    (hshift_ae.trans hspec.2.2.2.symm)
  intro x y
  by_cases hy : y ∈ (stripOfTorus P).E
  · exact heqE (x := (x, y)) ⟨trivial, hy⟩
  · rw [hspec.2.2.1 (x + π, y) hy, hspec.2.2.1 (x, y) hy]

/-- **Generic `TorusGal` norm bounds:** `‖U‖` is controlled by `√(torusGalNormSq r U)` (independent of `K`!)
and `√(torusGalNormSq r U)` is controlled by `C(a, K, r) * ‖U‖`. -/
lemma torusGalProj_norm_le_of_hmLeRaw {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (r : ℕ) (hr : 1 ≤ r) :
    ∃ C > 0, ∀ (K : ℕ) (h : ℝ × ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContinuousOn h ((univ : Set ℝ) ×ˢ symE a (π - a)) →
      HmLeRaw 1 a (π - a) r h M →
      ‖torusGalProj a K r h‖ ≤ C * M := by
  obtain ⟨C1, hC1_nn, hH1D⟩ := H1D.norm_le_sum_derivL2 hlo hlt r
  let C : ℝ := C1 * ((r + 1 : ℕ) : ℝ) / √π + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun K h M hM hh_cont hh_hm => ?_⟩
  have hspec := torusGalProj_spec (K := K) hlo hlt hr (min_self r).symm hM hh_cont hh_hm
  have hsqrt2pi : √π ≤ √(2 * π) := Real.sqrt_le_sqrt (by linarith [pi_pos])
  have hpi_pos : 0 < √π := Real.sqrt_pos.2 pi_pos
  have hcomp_le : ∀ (u : H1D a (π - a) r),
      (∀ j ≤ r, ‖H1D.derivL2CLM hlo hlt r j u‖ ≤ M / √π) →
      ‖u‖ ≤ C * M := fun u hu => by
    have hsum : ∑ j : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r j.1 u‖ ≤ ((r + 1 : ℕ) : ℝ) * (M / √π) := by
      calc ∑ j : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r j.1 u‖
          ≤ ∑ _j : Fin (r + 1), (M / √π) := Finset.sum_le_sum fun j _ => hu j.1 (Nat.lt_succ_iff.1 j.2)
        _ = ((r + 1 : ℕ) : ℝ) * (M / √π) := by simp
    calc ‖u‖ ≤ C1 * ∑ j : Fin (r + 1), ‖H1D.derivL2CLM hlo hlt r j.1 u‖ := hH1D u
      _ ≤ C1 * (((r + 1 : ℕ) : ℝ) * (M / √π)) := mul_le_mul_of_nonneg_left hsum hC1_nn
      _ = (C1 * ((r + 1 : ℕ) : ℝ) / √π) * M := by ring
      _ ≤ C * M := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hM
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine hcomp_le (torusGalProj a K r h).1 fun j hj => ?_
    have hbd := hspec.2.2.1 j hj
    have hsum_nn : 0 ≤ π * ∑ k : Fin K,
        (‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1‖ ^ 2 +
         ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2‖ ^ 2) :=
      mul_nonneg pi_pos.le (Finset.sum_nonneg fun _ _ => by positivity)
    have hsq : π * ‖H1D.derivL2CLM hlo hlt r j (torusGalProj a K r h).1‖ ^ 2 ≤ M ^ 2 := by
      nlinarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r j (torusGalProj a K r h).1‖, pi_pos]
    rw [le_div_iff₀ hpi_pos]
    have hsq' : (‖H1D.derivL2CLM hlo hlt r j (torusGalProj a K r h).1‖ * √π) ^ 2 ≤ M ^ 2 := by
      rw [mul_pow, Real.sq_sqrt pi_pos.le]; linarith
    nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j (torusGalProj a K r h).1)]
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_pos.le hM)]
    intro k
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine hcomp_le ((torusGalProj a K r h).2 k).1 fun j hj => ?_
      have hbd := hspec.2.2.1 j hj
      have hsingle := Finset.single_le_sum (f := fun k' : Fin K =>
          ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k').1‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k').2‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ k)
      have hsq : π * ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1‖ ^ 2 ≤ M ^ 2 := by
        nlinarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r j (torusGalProj a K r h).1‖,
          sq_nonneg ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2‖, pi_pos]
      rw [le_div_iff₀ hpi_pos]
      have hsq' : (‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1‖ * √π) ^ 2 ≤ M ^ 2 := by
        rw [mul_pow, Real.sq_sqrt pi_pos.le]; linarith
      nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1)]
    · refine hcomp_le ((torusGalProj a K r h).2 k).2 fun j hj => ?_
      have hbd := hspec.2.2.1 j hj
      have hsingle := Finset.single_le_sum (f := fun k' : Fin K =>
          ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k').1‖ ^ 2 +
          ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k').2‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ k)
      have hsq : π * ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2‖ ^ 2 ≤ M ^ 2 := by
        nlinarith [sq_nonneg ‖H1D.derivL2CLM hlo hlt r j (torusGalProj a K r h).1‖,
          sq_nonneg ‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).1‖, pi_pos]
      rw [le_div_iff₀ hpi_pos]
      have hsq' : (‖H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2‖ * √π) ^ 2 ≤ M ^ 2 := by
        rw [mul_pow, Real.sq_sqrt pi_pos.le]; linarith
      nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j ((torusGalProj a K r h).2 k).2)]

/-- `√(torusGalNormSq hlo hlt K r r U) ≤ C(a, K, r) * ‖U‖`. -/
lemma sqrt_torusGalNormSq_le_norm {a : ℝ} (hlo : 0 < a) (hlt : a < π - a) (K r : ℕ) :
    ∃ C > 0, ∀ U : TorusGal a K r, √(torusGalNormSq hlo hlt K r r U) ≤ C * ‖U‖ := by
  let M_d : ℝ := ∑ j ∈ Finset.range (r + 1), ‖H1D.derivL2CLM hlo hlt r j‖
  have hMd_le : ∀ j ≤ r, ‖H1D.derivL2CLM hlo hlt r j‖ ≤ M_d := fun j hj =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  have hMd_nn : 0 ≤ M_d := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let C_sq : ℝ := ((r + 1 : ℕ) : ℝ) ^ 2 * (2 * π * M_d ^ 2 + 2 * π * (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (2 * r) * M_d ^ 2) + 1
  have hCsq_pos : 0 < C_sq := by positivity
  refine ⟨√C_sq, Real.sqrt_pos.2 hCsq_pos, fun U => ?_⟩
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hCsq_pos.le]
  have hU0 : ‖U.1‖ ≤ ‖U‖ := norm_fst_le U
  have hUk1 : ∀ k : Fin K, ‖(U.2 k).1‖ ≤ ‖U‖ := fun k => (norm_fst_le (U.2 k)).trans ((norm_le_pi_norm U.2 k).trans (norm_snd_le U))
  have hUk2 : ∀ k : Fin K, ‖(U.2 k).2‖ ≤ ‖U‖ := fun k => (norm_snd_le (U.2 k)).trans ((norm_le_pi_norm U.2 k).trans (norm_snd_le U))
  have hterm : ∀ i ≤ r, ∀ j ≤ r,
      torusGalDerivSq hlo hlt K r i j U ≤
        (2 * π * M_d ^ 2 + 2 * π * (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (2 * r) * M_d ^ 2) * ‖U‖ ^ 2 := fun i hi j hj => by
    rw [torusGalDerivSq_formula]
    have h0 : (if i = 0 then (2 * π) * ‖H1D.derivL2CLM hlo hlt r j U.1‖ ^ 2 else 0) ≤
        2 * π * M_d ^ 2 * ‖U‖ ^ 2 := by
      split_ifs
      · have h1 : ‖H1D.derivL2CLM hlo hlt r j U.1‖ ≤ M_d * ‖U‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMd_le j hj) hU0 (norm_nonneg _) hMd_nn)
        have hsq : ‖H1D.derivL2CLM hlo hlt r j U.1‖ ^ 2 ≤ (M_d * ‖U‖) ^ 2 := by
          nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j U.1)]
        nlinarith [pi_pos]
      · positivity
    have hsum : π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2) ≤
        2 * π * (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (2 * r) * M_d ^ 2 * ‖U‖ ^ 2 := by
      have hk_le : ∀ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2) ≤
          ((K + 1 : ℕ) : ℝ) ^ (2 * r) * (2 * M_d ^ 2 * ‖U‖ ^ 2) := fun k => by
        have h1 : ‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ≤ M_d * ‖U‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMd_le j hj) (hUk1 k) (norm_nonneg _) hMd_nn)
        have h2 : ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ≤ M_d * ‖U‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMd_le j hj) (hUk2 k) (norm_nonneg _) hMd_nn)
        have hpow : ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) ≤ ((K + 1 : ℕ) : ℝ) ^ (2 * r) := by
          have hk1 : (1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k.1
          have hkK : ((k.1 + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ k.2.le
          exact (pow_le_pow_right₀ hk1 (by omega : 2 * i ≤ 2 * r)).trans
            (pow_le_pow_left₀ (by positivity) hkK (2 * r))
        refine mul_le_mul hpow ?_ (by positivity) (by positivity)
        nlinarith [norm_nonneg (H1D.derivL2CLM hlo hlt r j (U.2 k).1),
          norm_nonneg (H1D.derivL2CLM hlo hlt r j (U.2 k).2)]
      calc π * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
              (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2)
          ≤ π * ∑ _k : Fin K, (((K + 1 : ℕ) : ℝ) ^ (2 * r) * (2 * M_d ^ 2 * ‖U‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk_le k) pi_pos.le
        _ = 2 * π * (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (2 * r) * M_d ^ 2 * ‖U‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  unfold torusGalNormSq torusGalNormSqJ
  have hsum_le : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (min r (r - i) + 1),
        torusGalDerivSq hlo hlt K r i j U ≤
      ((r + 1 : ℕ) : ℝ) ^ 2 * (2 * π * M_d ^ 2 + 2 * π * (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (2 * r) * M_d ^ 2) * ‖U‖ ^ 2 := by
    calc ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (min r (r - i) + 1), torusGalDerivSq hlo hlt K r i j U
        ≤ ∑ i ∈ Finset.range (r + 1), ∑ _j ∈ Finset.range (min r (r - i) + 1),
            ((2 * π * M_d ^ 2 + 2 * π * (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (2 * r) * M_d ^ 2) * ‖U‖ ^ 2) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
            hterm i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) j
              ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans (min_le_left _ _))
      _ ≤ ∑ _i ∈ Finset.range (r + 1), (((r + 1 : ℕ) : ℝ) *
            ((2 * π * M_d ^ 2 + 2 * π * (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (2 * r) * M_d ^ 2) * ‖U‖ ^ 2)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.succ_le_succ (min_le_left r (r - i))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h1 : 0 ≤ ‖U‖ ^ 2 := sq_nonneg _
  dsimp only [C_sq]; nlinarith

private lemma K1_K2_aestronglyMeasurable_tl (n : ℕ) (S : Set (ℝ × ℝ)) :
    AEStronglyMeasurable (K1 n) (volume.restrict S) ∧
    AEStronglyMeasurable (K2 n) (volume.restrict S) := by
  have hres_ne : (volume : Measure (ℝ × ℝ)).restrict {z : ℝ × ℝ | z ≠ 0} = volume :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]
      have hset : {a : ℝ × ℝ | a ∉ {z : ℝ × ℝ | z ≠ 0}} = {(0 : ℝ × ℝ)} := by ext z; simp
      rw [hset]; exact measure_singleton (0 : ℝ × ℝ))
  have hrad_c : Continuous rad := Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hrad_inv_c : ContinuousOn (fun w : ℝ × ℝ => (rad w)⁻¹) {z : ℝ × ℝ | z ≠ 0} := fun z hz =>
    (hrad_c.continuousAt.inv₀ (rad_pos hz).ne').continuousWithinAt
  have hu_c : ContinuousOn unitDir {z : ℝ × ℝ | z ≠ 0} := fun z hz => by
    unfold unitDir
    have hne : (rad z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (rad_pos hz).ne'
    have hnum : ContinuousOn (fun w : ℝ × ℝ => (((-w.2 : ℝ) : ℂ) + Complex.I * (w.1 : ℂ))) {z : ℝ × ℝ | z ≠ 0} :=
      ((Complex.continuous_ofReal.comp continuous_snd.neg).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousOn
    exact (hnum z hz).div ((Complex.continuous_ofReal.comp hrad_c).continuousOn z hz) hne
  have hu_conj_c : ContinuousOn (fun w : ℝ × ℝ => starRingEnd ℂ (unitDir w)) {z : ℝ × ℝ | z ≠ 0} :=
    Complex.conjCLE.continuous.comp_continuousOn hu_c
  have hco_sum : ∀ {s : Finset ℕ} {f : ℕ → ℝ × ℝ → ℝ},
      (∀ j ∈ s, ContinuousOn (f j) {z : ℝ × ℝ | z ≠ 0}) →
      ContinuousOn (fun z => ∑ j ∈ s, f j z) {z : ℝ × ℝ | z ≠ 0} := fun {s f} hf => by
    induction s using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => (0 : ℝ)) _)
    | insert a s ha ih =>
      have hrew : (fun z => ∑ j ∈ insert a s, f j z) = fun z => f a z + ∑ j ∈ s, f j z :=
        funext fun z => Finset.sum_insert ha
      rw [hrew]
      exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hLp_c : ContinuousOn (Lpoly n) {z : ℝ × ℝ | z ≠ 0} := by
    unfold Lpoly
    exact hco_sum fun j _ => continuousOn_const.mul
      (Complex.continuous_re.comp_continuousOn ((hu_c.pow j).mul (hu_conj_c.pow (n - j))))
  have hK1_c : ContinuousOn (K1 n) {z : ℝ × ℝ | z ≠ 0} := by
    unfold K1; exact (hrad_inv_c.pow (n + 1)).mul hLp_c
  have hK2_c : ContinuousOn (K2 n) {z : ℝ × ℝ | z ≠ 0} := by
    unfold K2
    refine hco_sum fun j _ => continuousOn_const.mul ?_
    have h1 : ContinuousOn (fun z : ℝ × ℝ => -(2 * (n : ℝ) + 1) * z.1 * (rad z)⁻¹ ^ (n + 3) *
        (unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) {z | z ≠ 0} :=
      (((continuousOn_const.mul continuousOn_fst).mul (hrad_inv_c.pow (n + 3))).mul
        (Complex.continuous_re.comp_continuousOn ((hu_c.pow j).mul (hu_conj_c.pow (n - j)))))
    have h2 : ContinuousOn (fun z : ℝ × ℝ => if j = 0 then (0 : ℝ) else (j : ℝ) * (rad z)⁻¹ ^ (n + 2) *
        (Complex.I * unitDir z ^ (j - 1) * (starRingEnd ℂ (unitDir z)) ^ (n - j)).re) {z | z ≠ 0} := by
      by_cases hj : j = 0
      · simp [hj]; exact continuousOn_const
      · simp only [hj, ↓reduceIte]
        exact (continuousOn_const.mul (hrad_inv_c.pow (n + 2))).mul
          (Complex.continuous_re.comp_continuousOn (((continuousOn_const.mul (hu_c.pow (j - 1))).mul (hu_conj_c.pow (n - j)))))
    have h3 : ContinuousOn (fun z : ℝ × ℝ => if n - j = 0 then (0 : ℝ) else -((n - j : ℕ) : ℝ) * (rad z)⁻¹ ^ (n + 2) *
        (Complex.I * unitDir z ^ j * (starRingEnd ℂ (unitDir z)) ^ (n - j - 1)).re) {z | z ≠ 0} := by
      by_cases hnj : n - j = 0
      · simp [hnj]; exact continuousOn_const
      · simp only [hnj, ↓reduceIte]
        exact (continuousOn_const.mul (hrad_inv_c.pow (n + 2))).mul
          (Complex.continuous_re.comp_continuousOn (((continuousOn_const.mul (hu_c.pow j)).mul (hu_conj_c.pow (n - j - 1)))))
    exact (h1.add h2).add h3
  have h1 : AEStronglyMeasurable (K1 n) volume := by
    rw [← hres_ne]; exact hK1_c.aestronglyMeasurable isOpen_ne.measurableSet
  have h2 : AEStronglyMeasurable (K2 n) volume := by
    rw [← hres_ne]; exact hK2_c.aestronglyMeasurable isOpen_ne.measurableSet
  exact ⟨h1.restrict, h2.restrict⟩

/-- Pointwise linearity of `vel1LinCut`, `vel2LinCut`, `vel2LinCut1`, `uSmoothLin`, `uSmoothLin1`,
and hence `R1Op` and `R2Op` in `f` for `C^2` periodic `f₁, f₂` and small `C^2` periodic `Z, Z1`! -/
theorem R1Op_R2Op_linear (ϱ : GevreyBump) {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    {Z Z1 : ℝ × ℝ → ℝ}
    (hZ_cd : ContDiffOn ℝ (2 : ℕ) Z ((univ : Set ℝ) ×ˢ P.E))
    (hZ1_cd : ContDiffOn ℝ (2 : ℕ) Z1 ((univ : Set ℝ) ×ˢ P.E))
    (hZ1_bd : ∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ l Z1 ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ 1 / 16)
    (Φ : ℝ × ℝ → ℝ × ℝ)
    (f₁ f₂ : ℝ × ℝ → ℝ) (c : ℝ)
    (hf₁_cd : ContDiffOn ℝ (2 : ℕ) f₁ ((univ : Set ℝ) ×ˢ P.E))
    (hf₁_bd : ∃ M₁, ∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ l f₁ ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ M₁)
    (hf₂_cd : ContDiffOn ℝ (2 : ℕ) f₂ ((univ : Set ℝ) ×ˢ P.E))
    (hf₂_bd : ∃ M₂, ∀ l ≤ 2, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, ‖iteratedFDerivWithin ℝ l f₂ ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ M₂)
    (hZ_small : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      ∀ l ≤ 2, ‖iteratedFDerivWithin ℝ l Z ((univ : Set ℝ) ×ˢ P.E) q‖ ≤
        1 / (32 * ((StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose + 1))) :
    let d₀ := torusD0 a_f
    let d₁ := torusD1
    ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      R1Op ϱ d₀ d₁ P Z1 (fun p => f₁ p + c * f₂ p) q = R1Op ϱ d₀ d₁ P Z1 f₁ q + c * R1Op ϱ d₀ d₁ P Z1 f₂ q ∧
      R2Op ϱ d₀ d₁ P Φ Z Z1 (fun p => f₁ p + c * f₂ p) q = R2Op ϱ d₀ d₁ P Φ Z Z1 f₁ q + c * R2Op ϱ d₀ d₁ P Φ Z Z1 f₂ q := by
  intro d₀ d₁ q hq
  -- Note: `vel1LinCut`, `vel2LinCut`, `vel2LinCut1` depend ONLY on values of `Z, Z1, f` on `univ ×ˢ P.E`
  -- (by `velCut_and_uSmooth_eq_of_eq_on_E`), so extend `Z, Z1, f₁, f₂` via `StripExt.stripExtOp`!
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hd₁ : 0 < d₁ := by dsimp only [d₁, torusD1]; positivity
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  have hE_eq : P.E = cylE a_f (π - a_f) := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq]; rfl
  have hE_union : P.E = Icc (-(π - a_f)) (-a_f) ∪ Icc a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq]
  have hExt_spec := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose_spec
  set Cext := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose
  have hCext_pos : 0 < Cext := hExt_spec.1
  have hExt := hExt_spec.2
  let Ze := StripExt.stripExtOp a_f (π - a_f) hlo hlt 2 Z
  let Z1e := StripExt.stripExtOp a_f (π - a_f) hlo hlt 2 Z1
  let f1e := StripExt.stripExtOp a_f (π - a_f) hlo hlt 2 f₁
  let f2e := StripExt.stripExtOp a_f (π - a_f) hlo hlt 2 f₂
  let fce := fun p => f1e p + c * f2e p
  have hZe_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Ze p = Z p := fun p hp => StripExt.stripExtOp_eq_of_mem hlo hlt 2 Z (hE_union ▸ hp)
  have hZ1e_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Z1e p = Z1 p := fun p hp => StripExt.stripExtOp_eq_of_mem hlo hlt 2 Z1 (hE_union ▸ hp)
  have hf1e_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → f1e p = f₁ p := fun p hp => StripExt.stripExtOp_eq_of_mem hlo hlt 2 f₁ (hE_union ▸ hp)
  have hf2e_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → f2e p = f₂ p := fun p hp => StripExt.stripExtOp_eq_of_mem hlo hlt 2 f₂ (hE_union ▸ hp)
  have hfce_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → fce p = f₁ p + c * f₂ p := fun p hp => by
    dsimp only [fce]; rw [hf1e_eq p hp, hf2e_eq p hp]
  have hZe_props := hExt Z (1 / (32 * (Cext + 1))) (by positivity) (by rw [← hE_union]; exact hZ_cd)
    (fun l hl p hp => by rw [← hE_union] at hp ⊢; exact hZ_small p hp.2 l hl)
  have hZ1e_props := hExt Z1 (1 / 16) (by norm_num) (by rw [← hE_union]; exact hZ1_cd)
    (fun l hl p hp => by rw [← hE_union] at hp ⊢; exact hZ1_bd l hl p hp)
  obtain ⟨M₁, hM₁⟩ := hf₁_bd
  obtain ⟨M₂, hM₂⟩ := hf₂_bd
  have hf1e_props := hExt f₁ (max M₁ 0) (le_max_right _ _) (by rw [← hE_union]; exact hf₁_cd)
    (fun l hl p hp => by rw [← hE_union] at hp ⊢; exact (hM₁ l hl p hp).trans (le_max_left _ _))
  have hf2e_props := hExt f₂ (max M₂ 0) (le_max_right _ _) (by rw [← hE_union]; exact hf₂_cd)
    (fun l hl p hp => by rw [← hE_union] at hp ⊢; exact (hM₂ l hl p hp).trans (le_max_left _ _))
  have hZe_bd32 : ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l Ze p‖ ≤ 1 / 32 := fun l hl p => by
    have h1 := hZe_props.2 l hl p
    have h2 : Cext * (1 / (32 * (Cext + 1))) ≤ 1 / 32 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 32)]; linarith
    exact h1.trans h2
  -- Compact domination for `uSmoothLin` and `uSmoothLin1` (linearity in `f` on `[-π, π] × P.E`):
  have hE_comp : IsCompact P.E := by rw [hE_union]; exact isCompact_Icc.union isCompact_Icc
  have hE_m : MeasurableSet P.E := measurableSet_Icc.preimage measurable_abs
  have hp_c : ContinuousOn P.p P.E :=
    (pStrip_contDiff hP).continuous.continuousOn.congr fun y hy => (pStrip_eq_p_of_mem_E hP hy).symm
  have hΨ_cd := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
  have hΨ1_cd : ContDiff ℝ ∞ (fun w => (Ψsmooth ϱ d₀ d₁ w).1) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΨ_cd
  have hΨ2_cd : ContDiff ℝ ∞ (fun w => (Ψsmooth ϱ d₀ d₁ w).2) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΨ_cd
  have hsmooth_lin : ∀ (K : ℝ × ℝ → ℝ), Continuous K → ∀ (W : ℝ × ℝ → ℝ), ContinuousOn W ((univ : Set ℝ) ×ˢ P.E) →
      (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y' + (W q - W (x', y'))) * ((f₁ q + c * f₂ q) - (f₁ (x', y') + c * f₂ (x', y'))))) =
      (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y' + (W q - W (x', y'))) * (f₁ q - f₁ (x', y')))) +
      c * (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y' + (W q - W (x', y'))) * (f₂ q - f₂ (x', y')))) := by
    intro K hK_c W hW_c
    have hint : ∀ (g : ℝ × ℝ → ℝ), ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) →
        (∀ x' : ℝ, IntegrableOn (fun y' => P.p y' * (K (q.1 - x', q.2 - y' + (W q - W (x', y'))) * (g q - g (x', y')))) P.E volume) ∧
        IntervalIntegrable (fun x' => ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y' + (W q - W (x', y'))) * (g q - g (x', y')))) volume (-π) π := fun g hg_c => by
      have hc : ContinuousOn (fun w : ℝ × ℝ => P.p w.2 * (K (q.1 - w.1, q.2 - w.2 + (W q - W w)) * (g q - g w))) ((univ : Set ℝ) ×ˢ P.E) :=
        (hp_c.comp continuousOn_snd fun (_ : ℝ × ℝ) (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).mul
          ((hK_c.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk
            ((continuousOn_const.sub continuousOn_snd).add (continuousOn_const.sub hW_c)))).mul
            (continuousOn_const.sub hg_c))
      refine ⟨fun x' => (hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨trivial, hy⟩).integrableOn_compact hE_comp, ?_⟩
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -π) (b := π)).prod hE_comp).exists_bound_of_continuousOn
        (hc.mono (Set.prod_mono (subset_univ _) Subset.rfl))
      have hcx : ContinuousOn (fun x' : ℝ => ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y' + (W q - W (x', y'))) * (g q - g (x', y')))) (Icc (-π) π) := fun x' _ => by
        refine continuousWithinAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrableOn_const (hs := hE_comp.measure_lt_top.ne)) ?_
        · filter_upwards [self_mem_nhdsWithin] with x'' _
          exact (hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨trivial, hy⟩).aestronglyMeasurable hE_m
        · filter_upwards [self_mem_nhdsWithin] with x'' hx''
          filter_upwards [ae_restrict_mem hE_m] with y' hy'
          exact (hM (x'', y') ⟨hx'', hy'⟩).trans (le_max_left _ _)
        · filter_upwards [ae_restrict_mem hE_m] with y' hy'
          exact (hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy'⟩) x' (mem_univ x') |>.mono (subset_univ _)
      exact hcx.intervalIntegrable_of_Icc (by linarith [pi_pos])
    have hi1 := hint f₁ hf₁_cd.continuousOn
    have hi2 := hint f₂ hf₂_cd.continuousOn
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1.2 (hi2.2.const_mul c)]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    rw [← integral_const_mul, ← integral_add (hi1.1 x') ((hi2.1 x').const_mul c)]
    refine setIntegral_congr_fun hE_m fun y' _ => by ring
  have hsmooth_lin1 : ∀ (K : ℝ × ℝ → ℝ), Continuous K → ∀ (W : ℝ × ℝ → ℝ), ContinuousOn W ((univ : Set ℝ) ×ˢ P.E) →
      (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y') * (W q - W (x', y')) * ((f₁ q + c * f₂ q) - (f₁ (x', y') + c * f₂ (x', y'))))) =
      (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y') * (W q - W (x', y')) * (f₁ q - f₁ (x', y')))) +
      c * (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y') * (W q - W (x', y')) * (f₂ q - f₂ (x', y')))) := by
    intro K hK_c W hW_c
    have hint : ∀ (g : ℝ × ℝ → ℝ), ContinuousOn g ((univ : Set ℝ) ×ˢ P.E) →
        (∀ x' : ℝ, IntegrableOn (fun y' => P.p y' * (K (q.1 - x', q.2 - y') * (W q - W (x', y')) * (g q - g (x', y')))) P.E volume) ∧
        IntervalIntegrable (fun x' => ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y') * (W q - W (x', y')) * (g q - g (x', y')))) volume (-π) π := fun g hg_c => by
      have hc : ContinuousOn (fun w : ℝ × ℝ => P.p w.2 * (K (q.1 - w.1, q.2 - w.2) * (W q - W w) * (g q - g w))) ((univ : Set ℝ) ×ˢ P.E) :=
        (hp_c.comp continuousOn_snd fun (_ : ℝ × ℝ) (h : _ ∈ (univ : Set ℝ) ×ˢ P.E) => h.2).mul
          (((hK_c.comp_continuousOn ((continuousOn_const.sub continuousOn_fst).prodMk (continuousOn_const.sub continuousOn_snd))).mul
            (continuousOn_const.sub hW_c)).mul (continuousOn_const.sub hg_c))
      refine ⟨fun x' => (hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨trivial, hy⟩).integrableOn_compact hE_comp, ?_⟩
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -π) (b := π)).prod hE_comp).exists_bound_of_continuousOn
        (hc.mono (Set.prod_mono (subset_univ _) Subset.rfl))
      have hcx : ContinuousOn (fun x' : ℝ => ∫ y' in P.E, P.p y' * (K (q.1 - x', q.2 - y') * (W q - W (x', y')) * (g q - g (x', y')))) (Icc (-π) π) := fun x' _ => by
        refine continuousWithinAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ (integrableOn_const (hs := hE_comp.measure_lt_top.ne)) ?_
        · filter_upwards [self_mem_nhdsWithin] with x'' _
          exact (hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hy => ⟨trivial, hy⟩).aestronglyMeasurable hE_m
        · filter_upwards [self_mem_nhdsWithin] with x'' hx''
          filter_upwards [ae_restrict_mem hE_m] with y' hy'
          exact (hM (x'', y') ⟨hx'', hy'⟩).trans (le_max_left _ _)
        · filter_upwards [ae_restrict_mem hE_m] with y' hy'
          exact (hc.comp (continuousOn_id.prodMk continuousOn_const) fun _ _ => ⟨trivial, hy'⟩) x' (mem_univ x') |>.mono (subset_univ _)
      exact hcx.intervalIntegrable_of_Icc (by linarith [pi_pos])
    have hi1 := hint f₁ hf₁_cd.continuousOn
    have hi2 := hint f₂ hf₂_cd.continuousOn
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1.2 (hi2.2.const_mul c)]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    rw [← integral_const_mul, ← integral_add (hi1.1 x') ((hi2.1 x').const_mul c)]
    refine setIntegral_congr_fun hE_m fun y' _ => by ring
  -- Radial domination for `vel1LinCut`, `vel2LinCut`, `vel2LinCut1` on `Ze, Z1e, f1e, f2e`:
  obtain ⟨Mp, hMp⟩ := (isCompact_Icc (a := -(2 * P.hi)) (b := 2 * P.hi)).exists_bound_of_continuousOn
    ((pStrip_contDiff hP).continuous.continuousOn)
  have hp_bd : ∀ y : ℝ, |pStrip P y| ≤ max Mp 0 := fun y => by
    by_cases hy : |y| ∈ Ioo P.lo P.hi
    · have hmem : y ∈ Icc (-(2 * P.hi)) (2 * P.hi) := by
        have h := abs_le.1 (hy.2.le.trans (show P.hi ≤ 2 * P.hi by linarith [hhi_pos]))
        exact ⟨by linarith [h.1], by linarith [h.2]⟩
      exact (hMp y hmem).trans (le_max_left _ _)
    · rw [pStrip_zero_of_not_mem hP hy, abs_zero]; exact le_max_right _ _
  have hdϱ_c : Continuous (deriv ϱ.toFun) :=
    ((contDiff_succ_iff_deriv (n := 0)).1 (ϱ.smooth.of_le (by simp))).2.2.continuous
  obtain ⟨Mϱ', hMϱ'⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hdϱ_c.continuousOn
  have hϱ_zero : ∀ u : ℝ, d₁ < |u| → ϱ.toFun (u / d₁) = 0 ∧ deriv ϱ.toFun (u / d₁) = 0 := fun u hu => by
    obtain ⟨r₀, hr₀_lt, hr₀_supp⟩ := ϱ.support
    have hgt : r₀ < |u / d₁| := hr₀_lt.trans (by rw [abs_div, abs_of_pos hd₁, one_lt_div hd₁]; exact hu)
    refine ⟨hr₀_supp _ hgt.le, ?_⟩
    have hnhds : ϱ.toFun =ᶠ[𝓝 (u / d₁)] 0 := by
      have hopen : IsOpen {t : ℝ | r₀ < |t|} := isOpen_lt continuous_const continuous_abs
      exact Filter.eventually_of_mem (hopen.mem_nhds hgt) fun t ht => hr₀_supp t (le_of_lt ht)
    simpa using hnhds.deriv_eq
  have hdϱ_bd : ∀ u : ℝ, |deriv ϱ.toFun (u / d₁)| ≤ max Mϱ' 0 := fun u => by
    by_cases hu : |u| ≤ d₁
    · have hmem : u / d₁ ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by rw [abs_div, abs_of_pos hd₁, div_le_one hd₁]; exact hu)
      exact (hMϱ' (u / d₁) hmem).trans (le_max_left _ _)
    · rw [(hϱ_zero u (not_le.1 hu)).2, abs_zero]; exact le_max_right _ _
  have hrad_int : IntegrableOn (fun z : ℝ × ℝ => if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0)
      ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) volume := by
    let B : Set (ℝ × ℝ) := Icc (-d₁) d₁ ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)
    have hinv_Icc : ∀ R : ℝ, 0 < R → IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) R) volume := fun R hR => by
      have hi_pos : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioo 0 R) volume :=
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := -(1 / 2 : ℝ)) (by norm_num)).1.mono_set Ioo_subset_Ioc_self
      have hi1 : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc 0 R) volume := by
        rw [integrableOn_Icc_iff_integrableOn_Ioo]
        exact hi_pos.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioo
      have hi2 : IntegrableOn (fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
        have hcomp : IntegrableOn (fun t : ℝ => |-t| ^ (-(1 / 2 : ℝ))) (Icc (-R) 0) volume := by
          have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (f := fun t : ℝ => |t| ^ (-(1 / 2 : ℝ))) (s := Icc 0 R) (MeasurableEquiv.neg ℝ).measurableEmbedding
          have hpre : (Neg.neg ⁻¹' Icc (0 : ℝ) R) = Icc (-R) 0 := by
            ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
          rw [hpre] at this; exact this.2 hi1
        exact hcomp.congr_fun (fun t _ => by dsimp only; rw [abs_neg]) measurableSet_Icc
      rw [← Icc_union_Icc_eq_Icc (by linarith) hR.le]; exact hi2.union hi1
    have hprod : IntegrableOn (fun z : ℝ × ℝ => |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) + 1) B volume := by
      have hp1 : Integrable (fun z : ℝ × ℝ => |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)))
          ((volume.restrict (Icc (-d₁) d₁)).prod (volume.restrict (Icc (-(2 * P.hi)) (2 * P.hi)))) :=
        (hinv_Icc d₁ hd₁).mul_prod (hinv_Icc (2 * P.hi) (by positivity))
      unfold IntegrableOn; rw [show B = Icc (-d₁) d₁ ×ˢ Icc (-(2 * P.hi)) (2 * P.hi) from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hp1.add (integrable_const 1)
    have hdom_m : Measurable (fun z : ℝ × ℝ => if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) :=
      Measurable.ite (measurableSet_Iic.preimage (measurable_abs.comp measurable_fst))
        (Measurable.ite (measurableSet_Iic.preimage (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))
          (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))).inv measurable_const) measurable_const
    have hne_axes : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      have h1 : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 := by
        rw [Measure.volume_eq_prod]
        exact (Measure.ae_prod_iff_ae_ae (isOpen_ne.measurableSet.preimage measurable_fst)).2
          (by filter_upwards [show ∀ᵐ x : ℝ, x ≠ 0 by simp [ae_iff]] with x hx; exact Eventually.of_forall fun _ => hx)
      have h2 : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ 0 := by
        rw [Measure.volume_eq_prod]
        exact (Measure.ae_prod_iff_ae_ae (isOpen_ne.measurableSet.preimage measurable_snd)).2
          (Eventually.of_forall fun _ => by simp [ae_iff])
      filter_upwards [h1, h2] with z h1 h2 using ⟨h1, h2⟩
    have hdom_B : IntegrableOn (fun z : ℝ × ℝ => if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) B volume := by
      refine hprod.mono' hdom_m.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae hne_axes] with z ⟨hz1, hz2⟩
      have hrad_ge : √(|z.1| * |z.2|) ≤ rad z := by
        unfold rad; refine Real.sqrt_le_sqrt ?_
        have : |z.1| * |z.2| ≤ z.1 ^ 2 + z.2 ^ 2 := by nlinarith [sq_nonneg (|z.1| - |z.2|), sq_abs z.1, sq_abs z.2]
        linarith
      have hprod_pos : 0 < |z.1| * |z.2| := mul_pos (abs_pos.2 hz1) (abs_pos.2 hz2)
      have hinv_le : (rad z)⁻¹ ≤ |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) := by
        calc (rad z)⁻¹ ≤ (√(|z.1| * |z.2|))⁻¹ := inv_anti₀ (Real.sqrt_pos.2 hprod_pos) hrad_ge
          _ = (|z.1| * |z.2|) ^ (-(1 / 2 : ℝ)) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hprod_pos.le]
          _ = |z.1| ^ (-(1 / 2 : ℝ)) * |z.2| ^ (-(1 / 2 : ℝ)) := Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
      have hnorm : ‖if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0‖ ≤
          if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0 := by
        have hrad_nn : 0 ≤ rad z := rad_nonneg z
        rw [Real.norm_eq_abs, abs_of_nonneg]; split_ifs <;> positivity
      refine hnorm.trans ?_; split_ifs
      · linarith
      · linarith [mul_nonneg (Real.rpow_nonneg (abs_nonneg z.1) (-(1 / 2 : ℝ)))
          (Real.rpow_nonneg (abs_nonneg z.2) (-(1 / 2 : ℝ)))]
      · positivity
    rw [← integrable_indicator_iff (MeasurableSet.univ.prod measurableSet_Icc)]
    have heq : ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)).indicator
          (fun z : ℝ × ℝ => if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) =
        B.indicator (fun z : ℝ × ℝ => if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) := by
      ext z; simp only [Set.indicator, mem_prod, mem_univ, true_and, B, mem_Icc]
      by_cases hy : -(2 * P.hi) ≤ z.2 ∧ z.2 ≤ 2 * P.hi
      · by_cases hx : |z.1| ≤ d₁
        · have hx' : -d₁ ≤ z.1 ∧ z.1 ≤ d₁ := abs_le.1 hx
          simp [hy, hx, hx']
        · have hx' : ¬(-d₁ ≤ z.1 ∧ z.1 ≤ d₁) := fun h => hx (abs_le.2 h)
          simp [hy, hx, hx']
      · simp [hy]
    rw [heq, integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]; exact hdom_B
  have hlip : ∀ (g : ℝ × ℝ → ℝ) (Mg : ℝ), 0 ≤ Mg → ContDiff ℝ (2 : ℕ) g →
      (∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l g p‖ ≤ Mg) →
      ∀ z : ℝ × ℝ, |g q - g (q - z)| ≤ 2 * Mg * min 1 (rad z) := fun g Mg hMg hg_cd hg_bd z => by
    have hg0 : ∀ p, |g p| ≤ Mg := fun p => by have := hg_bd 0 (by omega) p; rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hg1 : ∀ p, ‖fderiv ℝ g p‖ ≤ Mg := fun p => by have := hg_bd 1 (by omega) p; rwa [norm_iteratedFDeriv_one] at this
    have h1 : |g q - g (q - z)| ≤ 2 * Mg := (abs_sub _ _).trans (by linarith [hg0 q, hg0 (q - z)])
    have h2 : |g q - g (q - z)| ≤ Mg * rad z := by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hg_cd.differentiable (by norm_num) x) (fun x _ => hg1 x) convex_univ (mem_univ (q - z)) (mem_univ q)
      rw [Real.norm_eq_abs, sub_sub_cancel] at hmv
      have hn : ‖z‖ ≤ rad z := by
        rw [Prod.norm_def]; refine max_le (Real.le_sqrt_of_sq_le ?_) (Real.le_sqrt_of_sq_le ?_)
        · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.2]
        · rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg z.1]
      exact hmv.trans (mul_le_mul_of_nonneg_left hn hMg)
    rcases le_total 1 (rad z) with h | h
    · rw [min_eq_left h, mul_one]; exact h1
    · rw [min_eq_right h]; nlinarith [rad_nonneg z]
  have hne0 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))), z ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; exact (show {z : ℝ × ℝ | ¬ z ≠ 0} = {0} by ext z; simp) ▸ measure_singleton 0)
  have hdom_int : ∀ (W g : ℝ × ℝ → ℝ) (MW Mg : ℝ), 0 ≤ MW → 0 ≤ Mg →
      ContDiff ℝ (2 : ℕ) W → (∀ l ≤ 2, ∀ p, ‖iteratedFDeriv ℝ l W p‖ ≤ MW) →
      ContDiff ℝ (2 : ℕ) g → (∀ l ≤ 2, ∀ p, ‖iteratedFDeriv ℝ l g p‖ ≤ Mg) →
      ∀ n : ℕ,
        IntegrableOn (fun z : ℝ × ℝ => (ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (q.2 - z.2) *
            (∏ _ : Fin 1, (g q - g (q - z))) * (W q - W (q - z)) ^ n)
          ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) volume ∧
        IntegrableOn (fun z : ℝ × ℝ => ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
            pStrip P (q.2 - z.2) * (∏ _ : Fin 1, (g q - g (q - z))) * (W q - W (q - z)) ^ n)
          ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi)) volume ∧
        |((n + 1 : ℝ) * (2 * π)⁻¹) *
            multiKernOp P.hi (fun z => ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) (pStrip P) (fun _ : Fin 1 => g) n W q| ≤
          ((n + 1 : ℝ) * (2 * π)⁻¹) * (max Mp 0 * (2 * Mg) * (2 * MW) ^ n) *
            (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) ∧
        |(-(2 * π)⁻¹) *
            multiKernOp P.hi (fun z => (d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) (pStrip P) (fun _ : Fin 1 => g) n W q| ≤
          ((2 * π)⁻¹) * ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * Mg) * (2 * MW) ^ n) *
            (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) := by
    intro W g MW Mg hMW hMg hW_cd hW_bd hg_cd hg_bd n
    have hK_am1 := K1_K2_aestronglyMeasurable_tl (n + 1) ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))
    have hK_amn := K1_K2_aestronglyMeasurable_tl n ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))
    have ham1 : AEStronglyMeasurable (fun z : ℝ × ℝ => (ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (q.2 - z.2) *
        (∏ _ : Fin 1, (g q - g (q - z))) * (W q - W (q - z)) ^ n)
        (volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))) := by
      simp only [Fin.prod_univ_one]
      exact ((((ϱ.smooth.continuous.comp (continuous_fst.div_const d₁)).aestronglyMeasurable.mul hK_am1.1).mul
        ((pStrip_contDiff hP).continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable).mul
        (continuous_const.sub (hg_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        ((continuous_const.sub (hW_cd.continuous.comp (continuous_const.sub continuous_id))).pow n).aestronglyMeasurable
    have ham2 : AEStronglyMeasurable (fun z : ℝ × ℝ => ((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) *
        pStrip P (q.2 - z.2) * (∏ _ : Fin 1, (g q - g (q - z))) * (W q - W (q - z)) ^ n)
        (volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))) := by
      simp only [Fin.prod_univ_one]
      exact (((((continuous_const.mul (hdϱ_c.comp (continuous_fst.div_const d₁))).aestronglyMeasurable.mul hK_amn.1).add
        ((ϱ.smooth.continuous.comp (continuous_fst.div_const d₁)).aestronglyMeasurable.mul hK_amn.2)).mul
        ((pStrip_contDiff hP).continuous.comp (continuous_const.sub continuous_snd)).aestronglyMeasurable).mul
        (continuous_const.sub (hg_cd.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable).mul
        ((continuous_const.sub (hW_cd.continuous.comp (continuous_const.sub continuous_id))).pow n).aestronglyMeasurable
    have hpt1 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))),
        ‖(ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) * pStrip P (q.2 - z.2) * (∏ _ : Fin 1, (g q - g (q - z))) * (W q - W (q - z)) ^ n‖ ≤
          (max Mp 0 * (2 * Mg) * (2 * MW) ^ n) * (if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) := by
      filter_upwards [hne0] with z hz0
      simp only [Fin.prod_univ_one]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow]
      by_cases hzd : |z.1| ≤ d₁
      · rw [ite_eq_left hzd]
        have hr_pos : 0 < rad z := rad_pos hz0
        have hK1 := Legendre.abs_K1_le (n + 1) hz0
        have hgl := hlip g Mg hMg hg_cd hg_bd z
        have hWl := hlip W MW hMW hW_cd hW_bd z
        split_ifs with hr
        · rw [min_eq_right hr] at hgl hWl
          have hpow : (rad z)⁻¹ ^ (n + 1 + 1) * (rad z * (rad z) ^ n) = (rad z)⁻¹ := by
            have : (rad z)⁻¹ ^ (n + 1 + 1) * (rad z * (rad z) ^ n) = (rad z)⁻¹ * ((rad z)⁻¹ * rad z) ^ (n + 1) := by
              rw [mul_pow, pow_succ', pow_succ']; ring
            rw [this, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
          calc |ϱ.toFun (z.1 / d₁)| * |K1 (n + 1) z| * |pStrip P (q.2 - z.2)| * |g q - g (q - z)| * |W q - W (q - z)| ^ n
              ≤ 1 * ((rad z)⁻¹ ^ (n + 1 + 1)) * max Mp 0 * (2 * Mg * rad z) * (2 * MW * rad z) ^ n := by
                gcongr
                · rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
                · exact hp_bd _
            _ = (max Mp 0 * (2 * Mg) * (2 * MW) ^ n) * ((rad z)⁻¹ ^ (n + 1 + 1) * (rad z * (rad z) ^ n)) := by rw [mul_pow]; ring
            _ = _ := by rw [hpow]
        · push Not at hr; rw [min_eq_left hr.le, mul_one] at hgl hWl
          have hK1_le1 : |K1 (n + 1) z| ≤ 1 := hK1.trans (pow_le_one₀ (by positivity) ((inv_le_one₀ hr_pos).2 hr.le))
          calc |ϱ.toFun (z.1 / d₁)| * |K1 (n + 1) z| * |pStrip P (q.2 - z.2)| * |g q - g (q - z)| * |W q - W (q - z)| ^ n
              ≤ 1 * 1 * max Mp 0 * (2 * Mg) * (2 * MW) ^ n := by
                gcongr
                · rw [abs_of_nonneg (ϱ.range _).1]; exact (ϱ.range _).2
                · exact hp_bd _
            _ = (max Mp 0 * (2 * Mg) * (2 * MW) ^ n) * 1 := by ring
      · rw [ite_eq_right hzd, mul_zero, (hϱ_zero z.1 (not_le.1 hzd)).1]; simp
    have hpt2 : ∀ᵐ z : ℝ × ℝ ∂(volume.restrict ((univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi))),
        ‖((d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z) * pStrip P (q.2 - z.2) *
            (∏ _ : Fin 1, (g q - g (q - z))) * (W q - W (q - z)) ^ n‖ ≤
          ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * Mg) * (2 * MW) ^ n) *
            (if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) := by
      filter_upwards [hne0] with z hz0
      simp only [Fin.prod_univ_one]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow]
      by_cases hzd : |z.1| ≤ d₁
      · rw [ite_eq_left hzd]
        have hr_pos : 0 < rad z := rad_pos hz0
        have hK1 := Legendre.abs_K1_le n hz0
        have hK2 : |K2 n z| ≤ (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := Legendre.abs_K2_le n hz0
        have hgl := hlip g Mg hMg hg_cd hg_bd z
        have hWl := hlip W MW hMW hW_cd hW_bd z
        have hkern : |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z| ≤
            d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ (n + 1) + (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) := by
          calc |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z|
              ≤ |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z| + |ϱ.toFun (z.1 / d₁) * K2 n z| := abs_add_le _ _
            _ = d₁⁻¹ * |deriv ϱ.toFun (z.1 / d₁)| * |K1 n z| + ϱ.toFun (z.1 / d₁) * |K2 n z| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hd₁), abs_of_nonneg (ϱ.range _).1]
            _ ≤ d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ (n + 1) + 1 * ((3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2)) := by
                gcongr
                · exact hdϱ_bd _
                · exact (ϱ.range _).2
            _ = _ := by ring
        split_ifs with hr
        · rw [min_eq_right hr] at hgl hWl
          have hrad_inv_ge : 1 ≤ (rad z)⁻¹ := (one_le_inv₀ hr_pos).2 hr
          have hpow_le : (rad z)⁻¹ ^ (n + 1) ≤ (rad z)⁻¹ ^ (n + 2) :=
            pow_le_pow_right₀ hrad_inv_ge (by omega)
          have hkern' : |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z| ≤
              (d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * (rad z)⁻¹ ^ (n + 2) := by
            have h1 : d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ (n + 1) ≤ d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ (n + 2) :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (inv_pos.2 hd₁).le (le_max_right _ _))
            linarith
          have hpow : (rad z)⁻¹ ^ (n + 2) * (rad z * (rad z) ^ n) = (rad z)⁻¹ := by
            have : (rad z)⁻¹ ^ (n + 2) * (rad z * (rad z) ^ n) = (rad z)⁻¹ * ((rad z)⁻¹ * rad z) ^ (n + 1) := by
              rw [mul_pow, pow_succ', pow_succ']; ring
            rw [this, inv_mul_cancel₀ hr_pos.ne', one_pow, mul_one]
          calc |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z| *
                |pStrip P (q.2 - z.2)| * |g q - g (q - z)| * |W q - W (q - z)| ^ n
              ≤ ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * (rad z)⁻¹ ^ (n + 2)) * max Mp 0 * (2 * Mg * rad z) * (2 * MW * rad z) ^ n := by
                gcongr; exact hp_bd _
            _ = ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * Mg) * (2 * MW) ^ n) *
                  ((rad z)⁻¹ ^ (n + 2) * (rad z * (rad z) ^ n)) := by rw [mul_pow]; ring
            _ = _ := by rw [hpow]
        · push Not at hr; rw [min_eq_left hr.le, mul_one] at hgl hWl
          have hinv_le1 : (rad z)⁻¹ ≤ 1 := (inv_le_one₀ hr_pos).2 hr.le
          have hkern' : |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z| ≤
              d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1) := by
            have h1 : (rad z)⁻¹ ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
            have h2 : (rad z)⁻¹ ^ (n + 2) ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
            have hm1 : d₁⁻¹ * max Mϱ' 0 * (rad z)⁻¹ ^ (n + 1) ≤ d₁⁻¹ * max Mϱ' 0 * 1 :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_pos.2 hd₁).le (le_max_right _ _))
            have hm2 : (3 * (n : ℝ) + 1) * (rad z)⁻¹ ^ (n + 2) ≤ (3 * (n : ℝ) + 1) * 1 :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            linarith
          calc |(d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z| *
                |pStrip P (q.2 - z.2)| * |g q - g (q - z)| * |W q - W (q - z)| ^ n
              ≤ (d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * Mg) * (2 * MW) ^ n := by
                gcongr; exact hp_bd _
            _ = ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * Mg) * (2 * MW) ^ n) * 1 := by ring
      · rw [ite_eq_right hzd, mul_zero]
        obtain ⟨h1, h2⟩ := hϱ_zero z.1 (not_le.1 hzd); rw [h1, h2]; simp
    have hint1 := (hrad_int.const_mul (max Mp 0 * (2 * Mg) * (2 * MW) ^ n)).mono' ham1 hpt1
    have hint2 := (hrad_int.const_mul ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * Mg) * (2 * MW) ^ n)).mono' ham2 hpt2
    refine ⟨hint1, hint2, ?_, ?_⟩
    · unfold multiKernOp
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ) * (2 * π)⁻¹),
        mul_assoc (((n : ℝ) + 1) * (2 * π)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ ((n : ℝ) + 1) * (2 * π)⁻¹ by positivity)
      calc |∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), _|
          ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), ‖_‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi),
              (max Mp 0 * (2 * Mg) * (2 * MW) ^ n) * (if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) :=
            integral_mono_ae hint1.norm (hrad_int.const_mul _) hpt1
        _ = _ := integral_const_mul _ _
    · unfold multiKernOp
      rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * π)⁻¹),
        mul_assoc (2 * π)⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (show (0 : ℝ) ≤ (2 * π)⁻¹ by positivity)
      calc |∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), _|
          ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), ‖_‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi),
              ((d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1)) * max Mp 0 * (2 * Mg) * (2 * MW) ^ n) *
                (if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) :=
            integral_mono_ae hint2.norm (hrad_int.const_mul _) hpt2
        _ = _ := integral_const_mul _ _
  -- Linearity of `vel1LinCut`, `vel2LinCut`, `vel2LinCut1` via `tsum_add` + `tsum_mul_left`!
  have hsum_dom : ∀ (A : ℝ), 0 ≤ A → Summable (fun n : ℕ => A * ((n : ℝ) + 1) * (1 / 16 : ℝ) ^ n) := fun A hA => by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) + 1) * (1 / 16 : ℝ) ^ n) := by
      refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1))
      have h2n : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        induction n with
        | zero => norm_num
        | succ k ih => rw [pow_succ]; push_cast; linarith [show (1 : ℝ) ≤ 2 ^ k from one_le_pow₀ (by norm_num)]
      calc ((n : ℝ) + 1) * (1 / 16 : ℝ) ^ n ≤ (2 : ℝ) ^ n * (1 / 16 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right h2n (by positivity)
        _ = (1 / 8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    simpa only [mul_assoc] using hbase.mul_left A
  have hv1_lin : ∀ (W We : ℝ × ℝ → ℝ), (∀ p : ℝ × ℝ, p.2 ∈ P.E → We p = W p) →
      ContDiff ℝ (2 : ℕ) We → (∀ l ≤ 2, ∀ p, ‖iteratedFDeriv ℝ l We p‖ ≤ 1 / 32) →
      vel1LinCut ϱ d₁ P.hi (pStrip P) W (fun p => f₁ p + c * f₂ p) q =
        vel1LinCut ϱ d₁ P.hi (pStrip P) W f₁ q + c * vel1LinCut ϱ d₁ P.hi (pStrip P) W f₂ q := by
    intro W We hWe_eq hWe_cd hWe_bd
    rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hWe_eq hfce_eq).2 q hq |>.2.2.1,
      ← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hWe_eq hf1e_eq).2 q hq |>.2.2.1,
      ← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hWe_eq hf2e_eq).2 q hq |>.2.2.1]
    have hd1 := fun n => hdom_int We f1e (1 / 32) (Cext * max M₁ 0) (by norm_num) (by positivity) hWe_cd hWe_bd hf1e_props.1 hf1e_props.2 n
    have hd2 := fun n => hdom_int We f2e (1 / 32) (Cext * max M₂ 0) (by norm_num) (by positivity) hWe_cd hWe_bd hf2e_props.1 hf2e_props.2 n
    have hI_nn : 0 ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0 :=
      setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => by have := rad_nonneg z; split_ifs <;> positivity
    have hs1 : Summable (fun n : ℕ => ((n + 1 : ℝ) * (2 * π)⁻¹) *
        multiKernOp P.hi (fun z => ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) (pStrip P) (fun _ : Fin 1 => f1e) n We q) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((2 * π)⁻¹ * (max Mp 0 * (2 * (Cext * max M₁ 0))) *
          ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) * ((n : ℝ) + 1) * (1 / 16 : ℝ) ^ n)
        (hsum_dom _ (by positivity)) fun n => ?_
      rw [Real.norm_eq_abs]; refine (hd1 n).2.2.1.trans (le_of_eq (by norm_num; ring))
    have hs2 : Summable (fun n : ℕ => ((n + 1 : ℝ) * (2 * π)⁻¹) *
        multiKernOp P.hi (fun z => ϱ.toFun (z.1 / d₁) * K1 (n + 1) z) (pStrip P) (fun _ : Fin 1 => f2e) n We q) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((2 * π)⁻¹ * (max Mp 0 * (2 * (Cext * max M₂ 0))) *
          ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) * ((n : ℝ) + 1) * (1 / 16 : ℝ) ^ n)
        (hsum_dom _ (by positivity)) fun n => ?_
      rw [Real.norm_eq_abs]; refine (hd2 n).2.2.1.trans (le_of_eq (by norm_num; ring))
    unfold vel1LinCut
    rw [← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left c)]
    refine tsum_congr fun n => ?_
    unfold multiKernOp
    rw [mul_left_comm c, ← mul_add]; congr 1
    rw [← integral_const_mul, ← integral_add (hd1 n).1 ((hd2 n).1.const_mul c)]
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    simp only [Fin.prod_univ_one, fce]; ring
  have hv2_lin : ∀ (W We : ℝ × ℝ → ℝ), (∀ p : ℝ × ℝ, p.2 ∈ P.E → We p = W p) →
      ContDiff ℝ (2 : ℕ) We → (∀ l ≤ 2, ∀ p, ‖iteratedFDeriv ℝ l We p‖ ≤ 1 / 32) →
      vel2LinCut ϱ d₁ P.hi (pStrip P) W (fun p => f₁ p + c * f₂ p) q =
        vel2LinCut ϱ d₁ P.hi (pStrip P) W f₁ q + c * vel2LinCut ϱ d₁ P.hi (pStrip P) W f₂ q := by
    intro W We hWe_eq hWe_cd hWe_bd
    rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hWe_eq hfce_eq).2 q hq |>.2.2.2.1,
      ← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hWe_eq hf1e_eq).2 q hq |>.2.2.2.1,
      ← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hWe_eq hf2e_eq).2 q hq |>.2.2.2.1]
    have hd1 := fun n => hdom_int We f1e (1 / 32) (Cext * max M₁ 0) (by norm_num) (by positivity) hWe_cd hWe_bd hf1e_props.1 hf1e_props.2 n
    have hd2 := fun n => hdom_int We f2e (1 / 32) (Cext * max M₂ 0) (by norm_num) (by positivity) hWe_cd hWe_bd hf2e_props.1 hf2e_props.2 n
    have hI_nn : 0 ≤ ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0 :=
      setIntegral_nonneg (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => by have := rad_nonneg z; split_ifs <;> positivity
    have hcoeff_le : ∀ n : ℕ, d₁⁻¹ * max Mϱ' 0 + (3 * (n : ℝ) + 1) ≤ (d₁⁻¹ * max Mϱ' 0 + 3) * ((n : ℝ) + 1) := fun n => by
      have : (0 : ℝ) ≤ d₁⁻¹ * max Mϱ' 0 := mul_nonneg (inv_pos.2 hd₁).le (le_max_right _ _)
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hs1 : Summable (fun n : ℕ => (-(2 * π)⁻¹) *
        multiKernOp P.hi (fun z => (d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z)
          (pStrip P) (fun _ : Fin 1 => f1e) n We q) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((2 * π)⁻¹ * ((d₁⁻¹ * max Mϱ' 0 + 3) * max Mp 0 * (2 * (Cext * max M₁ 0))) *
          ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) * ((n : ℝ) + 1) * (1 / 16 : ℝ) ^ n)
        (hsum_dom _ (by positivity)) fun n => ?_
      rw [Real.norm_eq_abs]; refine (hd1 n).2.2.2.trans ?_
      have h1 : 2 * (1 / 32 : ℝ) = 1 / 16 := by norm_num
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right (hcoeff_le n) (show 0 ≤ (2 * π)⁻¹ * max Mp 0 * (2 * (Cext * max M₁ 0)) * (1 / 16 : ℝ) ^ n *
        (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) by positivity)
      linarith
    have hs2 : Summable (fun n : ℕ => (-(2 * π)⁻¹) *
        multiKernOp P.hi (fun z => (d₁⁻¹ * deriv ϱ.toFun (z.1 / d₁)) * K1 n z + ϱ.toFun (z.1 / d₁) * K2 n z)
          (pStrip P) (fun _ : Fin 1 => f2e) n We q) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => ((2 * π)⁻¹ * ((d₁⁻¹ * max Mϱ' 0 + 3) * max Mp 0 * (2 * (Cext * max M₂ 0))) *
          ∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) * ((n : ℝ) + 1) * (1 / 16 : ℝ) ^ n)
        (hsum_dom _ (by positivity)) fun n => ?_
      rw [Real.norm_eq_abs]; refine (hd2 n).2.2.2.trans ?_
      have h1 : 2 * (1 / 32 : ℝ) = 1 / 16 := by norm_num
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right (hcoeff_le n) (show 0 ≤ (2 * π)⁻¹ * max Mp 0 * (2 * (Cext * max M₂ 0)) * (1 / 16 : ℝ) ^ n *
        (∫ z in (univ : Set ℝ) ×ˢ Icc (-(2 * P.hi)) (2 * P.hi), if |z.1| ≤ d₁ then (if rad z ≤ 1 then (rad z)⁻¹ else 1) else 0) by positivity)
      linarith
    unfold vel2LinCut
    rw [← tsum_mul_left, ← hs1.tsum_add (hs2.mul_left c)]
    refine tsum_congr fun n => ?_
    unfold multiKernOp
    rw [mul_left_comm c, ← mul_add]; congr 1
    rw [← integral_const_mul, ← integral_add (hd1 n).2.1 ((hd2 n).2.1.const_mul c)]
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    simp only [Fin.prod_univ_one, fce]; ring
  have hv21_lin : vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z1 (fun p => f₁ p + c * f₂ p) q =
      vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z1 f₁ q + c * vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z1 f₂ q := by
    rw [← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ1e_eq hfce_eq).2 q hq |>.2.2.2.2.1,
      ← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ1e_eq hf1e_eq).2 q hq |>.2.2.2.2.1,
      ← (velCut_and_uSmooth_eq_of_eq_on_E ϱ d₀ d₁ hP hZ1e_eq hf2e_eq).2 q hq |>.2.2.2.2.1]
    have hd1 := (hdom_int Z1e f1e (Cext * (1 / 16)) (Cext * max M₁ 0) (by positivity) (by positivity) hZ1e_props.1 hZ1e_props.2 hf1e_props.1 hf1e_props.2 1).2.1
    have hd2 := (hdom_int Z1e f2e (Cext * (1 / 16)) (Cext * max M₂ 0) (by positivity) (by positivity) hZ1e_props.1 hZ1e_props.2 hf2e_props.1 hf2e_props.2 1).2.1
    unfold vel2LinCut1 multiKernOp
    rw [mul_left_comm c, ← mul_add]; congr 1
    rw [← integral_const_mul, ← integral_add hd1 (hd2.const_mul c)]
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    simp only [Fin.prod_univ_one, pow_one, fce]; ring
  have hdy1_c : Continuous (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hΨ1_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).continuous
  have hdy2_c : Continuous (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hΨ2_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).continuous
  have hdyy2_c : Continuous (dyyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2)) := by
    have hdy_cd : ContDiff ℝ ∞ (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        (hΨ2_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))
    exact ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (hdy_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).continuous
  have h0_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → (0 : ℝ × ℝ → ℝ) p = (0 : ℝ × ℝ → ℝ) p := fun _ _ => rfl
  have h0_bd : ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (0 : ℝ × ℝ → ℝ) p‖ ≤ 1 / 32 := fun l _ p => by
    rcases Nat.eq_zero_or_pos l with rfl | hp
    · simp
    · have : iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) p = 0 := congrFun (iteratedFDeriv_const_of_ne hp.ne' (0 : ℝ)) p
      change ‖iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) p‖ ≤ 1 / 32; rw [this, norm_zero]; norm_num
  have hu1_Z := hv1_lin Z Ze hZe_eq hZe_props.1 hZe_bd32
  have hu1_0 := hv1_lin 0 0 h0_eq contDiff_const h0_bd
  have hu2_Z := hv2_lin Z Ze hZe_eq hZe_props.1 hZe_bd32
  have hu2_0 := hv2_lin 0 0 h0_eq contDiff_const h0_bd
  have hs1_Z := hsmooth_lin _ hdy1_c Z hZ_cd.continuousOn
  have hs1_0 := hsmooth_lin _ hdy1_c 0 continuousOn_const
  have hs2_Z := hsmooth_lin _ hdy2_c Z hZ_cd.continuousOn
  have hs2_0 := hsmooth_lin _ hdy2_c 0 continuousOn_const
  have hs21 := hsmooth_lin1 _ hdyy2_c Z1 hZ1_cd.continuousOn
  constructor
  · unfold R1Op uT2Lin1 uT1Lin uSmoothLin1 uSmoothLin smoothIntLin1 smoothIntLin
    dsimp only at hs21 hs1_0 ⊢
    rw [hv21_lin, hs21, hu1_0, hs1_0]; ring
  · unfold R2Op uT2Lin uT2Lin1 uT1Lin uSmoothLin uSmoothLin1 smoothIntLin smoothIntLin1
    dsimp only at hs2_Z hs2_0 hs21 hs1_Z hs1_0 ⊢
    rw [hu2_Z, hs2_Z, hu2_0, hs2_0, hv21_lin, hs21, hu1_Z, hs1_Z, hu1_0, hs1_0]; ring

/-- **Time-dependent linear torus ODE data on `Icc (-T) 0` at regularity order `r` (`6 ≤ r`):**
encapsulates `(Z, Z1, Φ, cr)` and the uniform `C^{r+4}`/`C^{r+3}`/`H^r` bounds + parity +
SOT measurability needed by the Galerkin ODE solver and 4-stage a priori hierarchy. -/
structure TorusLinData (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ} {fam : ℝ → Profile}
    (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (μ : ℝ) (hμ : μ ∈ Ioc 0 μ₀) (T : ℝ) where
  Z : ℝ → ℝ × ℝ → ℝ
  Z1 : ℝ → ℝ × ℝ → ℝ
  Φ : ℝ → ℝ × ℝ → ℝ × ℝ
  cr : ℝ → ℝ × ℝ → ℝ
  δ : ℝ
  δ_rem : ℝ
  Λ : ℝ
  M_cr : ℝ
  hδ0 : 0 ≤ δ
  hδr0 : 0 ≤ δ_rem
  hδr1 : δ_rem ≤ 1
  hΛ0 : 0 ≤ Λ
  hMcr0 : 0 ≤ M_cr
  hZ : ∀ s ∈ Icc (-T) 0,
    ContDiffOn ℝ (r + 4 : ℕ) (Z s) ((univ : Set ℝ) ×ˢ (fam μ).E) ∧
    (∀ l ≤ r + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
      ‖iteratedFDerivWithin ℝ l (Z s) ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ) ∧
    PerX 1 (Z s) ∧ OddGraph (Z s)
  hZ1 : ∀ s ∈ Icc (-T) 0,
    ContDiffOn ℝ (r + 4 : ℕ) (Z1 s) ((univ : Set ℝ) ×ˢ (fam μ).E) ∧
    (∀ l ≤ r + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
      ‖iteratedFDerivWithin ℝ l (Z1 s) ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ) ∧
    PerX 1 (Z1 s) ∧ OddGraph (Z1 s) ∧ (∀ x y : ℝ, Z1 s (x + π, y) = -Z1 s (x, y))
  hZZ1 : ∀ s ∈ Icc (-T) 0, ∀ l ≤ r + 4, ∀ q ∈ (univ : Set ℝ) ×ˢ (fam μ).E,
    ‖iteratedFDerivWithin ℝ l (fun p => Z s p - Z1 s p) ((univ : Set ℝ) ×ˢ (fam μ).E) q‖ ≤ δ_rem
  hΦ : ∀ s ∈ Icc (-T) 0,
    ContDiff ℝ (r + 3 : ℕ) (Φ s) ∧
    (∀ l ≤ r + 3, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (Φ s) p‖ ≤ Λ) ∧
    (∀ x y : ℝ, Φ s (x + 2 * π, y) = Φ s (x, y)) ∧
    (∀ p : ℝ × ℝ, Φ s (-p) = -Φ s p)
  hcr : ∀ s ∈ Icc (-T) 0,
    PerX 1 (cr s) ∧ OddGraph (cr s) ∧ CmLe (fam μ) (r - 2) (cr s) M_cr ∧ HmLe 1 (fam μ) r (cr s) M_cr
  hc1_meas : ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
    AEStronglyMeasurable (fun s => c1T ϱ (torusD0 a_f) torusD1 (fam μ) (Z1 s) q) (volume.restrict (Icc (-T) 0))
  hc2_meas : ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
    AEStronglyMeasurable (fun s => c2T ϱ (torusD0 a_f) torusD1 (fam μ) (Φ s) (Z s) (Z1 s) 0 q) (volume.restrict (Icc (-T) 0))
  hcr_meas : ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
    AEStronglyMeasurable (fun s => cr s q) (volume.restrict (Icc (-T) 0))
  hR1_meas : ∀ f : ℝ × ℝ → ℝ, PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) →
    (∃ B, HmLe 1 (fam μ) r f B) →
    ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
      AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus (fam μ)) (R1Op ϱ (torusD0 a_f) torusD1 (fam μ) (Z1 s) f) q)
        (volume.restrict (Icc (-T) 0))
  hR2_meas : ∀ f : ℝ × ℝ → ℝ, PerX 1 f → ContinuousOn f ((univ : Set ℝ) ×ˢ (fam μ).E) →
    (∃ B, HmLe 1 (fam μ) r f B) →
    ∀ q : ℝ × ℝ, q.2 ∈ (fam μ).E →
      AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus (fam μ)) (R2Op ϱ (torusD0 a_f) torusD1 (fam μ) (Φ s) (Z s) (Z1 s) f) q)
        (volume.restrict (Icc (-T) 0))

/-- **Generic constructor of a bounded linear operator `TorusGal a K r →L[ℝ] TorusGal a K r`**
from a linear spatial operator `Op` mapping `torusGalSynth U` into `HmLe 1 P r` with norm `≤ B * √(torusGalNormSq r U)`! -/
def torusGalOpCLM {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    (K r : ℕ) (hr : 2 ≤ r) (Op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hadd : ∀ U V : TorusGal a_f K r, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      Op (torusGalSynth a_f K r (U + V)) q = Op (torusGalSynth a_f K r U) q + Op (torusGalSynth a_f K r V) q)
    (hsmul : ∀ (c : ℝ) (U : TorusGal a_f K r), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      Op (torusGalSynth a_f K r (c • U)) q = c * Op (torusGalSynth a_f K r U) q)
    (hbd : ∀ U : TorusGal a_f K r,
      HmLe 1 P r (Op (torusGalSynth a_f K r U)) (B * √(torusGalNormSq hlo hlt K r r U))) :
    TorusGal a_f K r →L[ℝ] TorusGal a_f K r := by
  have hr1 : 1 ≤ r := by omega
  have hPs := stripOfTorus_isStrip hP
  have hE_eq : (stripOfTorus P).E = symE a_f (π - a_f) := by
    change P.E = symE a_f (π - a_f); rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union hlo]
  have hrep_hm : ∀ U : TorusGal a_f K r,
      HmLeRaw 1 a_f (π - a_f) r (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)))
        (B * √(torusGalNormSq hlo hlt K r r U)) := fun U => by
    have h1 := sobolevRep_hmLe (N := 1) le_rfl hPs hr (A := B * √(torusGalNormSq hlo hlt K r r U)) (by positivity)
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hbd U)
    rw [HmLe_stripOfTorus_iff] at h1
    refine ⟨?_, ?_⟩
    · have hi := h1.1
      rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi
    · have hs := h1.2
      change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs
      rwa [hlo_eq, hhi_eq] at hs
  have hrep_cont : ∀ U : TorusGal a_f K r,
      ContinuousOn (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U))) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := fun U => by
    have h2 := Nonlinear.HmLe_mono_m hr (by simpa [HmLe_stripOfTorus_iff] using hbd U)
    rw [← hE_eq]
    exact (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) h2).2.1
  have hCproj := (torusGalProj_norm_le_of_hmLeRaw hlo hlt r hr1).choose_spec
  have hCnorm := (sqrt_torusGalNormSq_le_norm hlo hlt K r).choose_spec
  refine LinearMap.mkContinuous
    { toFun := fun U => torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)))
      map_add' := fun U V => by
        have hU2 := Nonlinear.HmLe_mono_m hr (by simpa [HmLe_stripOfTorus_iff] using hbd U)
        have hV2 := Nonlinear.HmLe_mono_m hr (by simpa [HmLe_stripOfTorus_iff] using hbd V)
        have hUV2 := Nonlinear.HmLe_mono_m hr (by simpa [HmLe_stripOfTorus_iff] using hbd (U + V))
        have hsum_ae : Op (torusGalSynth a_f K r (U + V)) =ᵐ[cylMeasure 1 (stripOfTorus P)]
            fun q => Op (torusGalSynth a_f K r U) q + Op (torusGalSynth a_f K r V) q := by
          rw [cylMeasure_eq_cylMeas, cylMeas, Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hP.lo_pos))] with q hq
          have hqE : q.2 ∈ P.E := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, ← symE_eq_union hP.lo_pos]; exact hq.2
          exact hadd U V q hqE
        have hs_eq : ∀ q : ℝ × ℝ, q.2 ∈ symE a_f (π - a_f) →
            sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (U + V))) q =
            sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q +
            sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r V)) q := fun q hq => by
          have h1 := sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hUV2
          have h2 := sobolevRep_spec (N := 1) le_rfl hPs (by positivity)
            (Nonlinear.HmLe_add (by positivity) (by positivity) hU2 hV2)
          have h3 := eqOn_of_perX_continuousOn_ae_eq zero_lt_one hPs h1.1 h2.1 h1.2.1 h2.2.1
            (h1.2.2.2.trans (hsum_ae.trans h2.2.2.2.symm)) ⟨trivial, hE_eq ▸ hq⟩
          rw [h3, sobolevRep_add (N := 1) le_rfl hPs (by positivity) (by positivity) hU2 hV2]
        have hproj_eq : torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (U + V)))) =
            torusGalProj a_f K r (fun q => sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q +
              sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r V)) q) := by
          unfold torusGalProj
          have h0 : cylMode0 1 (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (U + V)))) =
              cylMode0 1 (fun q => sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q +
                sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r V)) q) := by
            funext y; by_cases hy : y ∈ symE a_f (π - a_f)
            · unfold cylMode0; congr 1; exact intervalIntegral.integral_congr fun x _ => hs_eq (x, y) hy
            · unfold cylMode0; congr 1; exact intervalIntegral.integral_congr fun x _ => by
                dsimp only
                have hy' : y ∉ (stripOfTorus P).E := fun h => hy (hE_eq ▸ h)
                rw [(sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hUV2).2.2.1 (x, y) hy',
                  (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hU2).2.2.1 (x, y) hy',
                  (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hV2).2.2.1 (x, y) hy', add_zero]
          have hC : ∀ n, cylModeC 1 (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (U + V)))) n =
              cylModeC 1 (fun q => sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q +
                sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r V)) q) n := fun n => by
            funext y; by_cases hy : y ∈ symE a_f (π - a_f)
            · unfold cylModeC; congr 1; exact intervalIntegral.integral_congr fun x _ => by dsimp only; rw [hs_eq (x, y) hy]
            · unfold cylModeC; congr 1; exact intervalIntegral.integral_congr fun x _ => by
                dsimp only
                have hy' : y ∉ (stripOfTorus P).E := fun h => hy (hE_eq ▸ h)
                rw [(sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hUV2).2.2.1 (x, y) hy',
                  (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hU2).2.2.1 (x, y) hy',
                  (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hV2).2.2.1 (x, y) hy', add_zero]
          have hS : ∀ n, cylModeS 1 (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (U + V)))) n =
              cylModeS 1 (fun q => sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q +
                sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r V)) q) n := fun n => by
            funext y; by_cases hy : y ∈ symE a_f (π - a_f)
            · unfold cylModeS; congr 1; exact intervalIntegral.integral_congr fun x _ => by dsimp only; rw [hs_eq (x, y) hy]
            · unfold cylModeS; congr 1; exact intervalIntegral.integral_congr fun x _ => by
                dsimp only
                have hy' : y ∉ (stripOfTorus P).E := fun h => hy (hE_eq ▸ h)
                rw [(sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hUV2).2.2.1 (x, y) hy',
                  (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hU2).2.2.1 (x, y) hy',
                  (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hV2).2.2.1 (x, y) hy', add_zero]
          refine Prod.ext (congrArg (liftH1D a_f r) h0) (funext fun k => Prod.ext ?_ ?_)
          · dsimp only; rw [hC (k.1 + 1)]
          · dsimp only; rw [hS (k.1 + 1)]
        rw [hproj_eq]
        exact torusGalProj_add hlo hlt hr1 (by positivity) (by positivity) (hrep_cont U) (hrep_cont V) (hrep_hm U) (hrep_hm V)
      map_smul' := fun c U => by
        simp only [RingHom.id_apply]
        have hU2 := Nonlinear.HmLe_mono_m hr (by simpa [HmLe_stripOfTorus_iff] using hbd U)
        have hcU2 := Nonlinear.HmLe_mono_m hr (by simpa [HmLe_stripOfTorus_iff] using hbd (c • U))
        have hsm_ae : Op (torusGalSynth a_f K r (c • U)) =ᵐ[cylMeasure 1 (stripOfTorus P)]
            fun q => c * Op (torusGalSynth a_f K r U) q := by
          rw [cylMeasure_eq_cylMeas, cylMeas, Measure.prod_restrict]
          filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hP.lo_pos))] with q hq
          have hqE : q.2 ∈ P.E := by rw [WaveCosine.profile_E_eq_union hP.lo_pos, ← symE_eq_union hP.lo_pos]; exact hq.2
          exact hsmul c U q hqE
        have hs_eq : ∀ q : ℝ × ℝ, q.2 ∈ symE a_f (π - a_f) →
            sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (c • U))) q =
            c * sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q := fun q hq => by
          have h1 := sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hcU2
          have h2 := sobolevRep_spec (N := 1) le_rfl hPs (by positivity) (Nonlinear.HmLe_smul c hU2)
          have h3 := eqOn_of_perX_continuousOn_ae_eq zero_lt_one hPs h1.1 h2.1 h1.2.1 h2.2.1
            (h1.2.2.2.trans (hsm_ae.trans h2.2.2.2.symm)) ⟨trivial, hE_eq ▸ hq⟩
          rw [h3, sobolevRep_smul (N := 1) le_rfl hPs c (by positivity) hU2]
        have hproj_eq : torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (c • U)))) =
            torusGalProj a_f K r (fun q => c * sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q) := by
          unfold torusGalProj
          have h0 : cylMode0 1 (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (c • U)))) =
              cylMode0 1 (fun q => c * sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q) := by
            funext y; by_cases hy : y ∈ symE a_f (π - a_f)
            · unfold cylMode0; congr 1; exact intervalIntegral.integral_congr fun x _ => hs_eq (x, y) hy
            · unfold cylMode0; congr 1; exact intervalIntegral.integral_congr fun x _ => by
                dsimp only
                have hy' : y ∉ (stripOfTorus P).E := fun h => hy (hE_eq ▸ h)
                rw [(sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hcU2).2.2.1 (x, y) hy',
                  (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hU2).2.2.1 (x, y) hy', mul_zero]
          have hC : ∀ n, cylModeC 1 (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (c • U)))) n =
              cylModeC 1 (fun q => c * sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q) n := fun n => by
            funext y; by_cases hy : y ∈ symE a_f (π - a_f)
            · unfold cylModeC; congr 1; exact intervalIntegral.integral_congr fun x _ => by dsimp only; rw [hs_eq (x, y) hy]
            · unfold cylModeC; congr 1; exact intervalIntegral.integral_congr fun x _ => by
                dsimp only
                have hy' : y ∉ (stripOfTorus P).E := fun h => hy (hE_eq ▸ h)
                rw [(sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hcU2).2.2.1 (x, y) hy',
                  (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hU2).2.2.1 (x, y) hy', mul_zero]
          have hS : ∀ n, cylModeS 1 (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r (c • U)))) n =
              cylModeS 1 (fun q => c * sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)) q) n := fun n => by
            funext y; by_cases hy : y ∈ symE a_f (π - a_f)
            · unfold cylModeS; congr 1; exact intervalIntegral.integral_congr fun x _ => by dsimp only; rw [hs_eq (x, y) hy]
            · unfold cylModeS; congr 1; exact intervalIntegral.integral_congr fun x _ => by
                dsimp only
                have hy' : y ∉ (stripOfTorus P).E := fun h => hy (hE_eq ▸ h)
                rw [(sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hcU2).2.2.1 (x, y) hy',
                  (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hU2).2.2.1 (x, y) hy', mul_zero]
          refine Prod.ext (congrArg (liftH1D a_f r) h0) (funext fun k => Prod.ext ?_ ?_)
          · dsimp only; rw [hC (k.1 + 1)]
          · dsimp only; rw [hS (k.1 + 1)]
        rw [hproj_eq]
        exact torusGalProj_smul hlo hlt hr1 c (by positivity) (hrep_cont U) (hrep_hm U) }
    ((torusGalProj_norm_le_of_hmLeRaw hlo hlt r hr1).choose * (B * (sqrt_torusGalNormSq_le_norm hlo hlt K r).choose))
    fun U => by
      have h1 := hCproj.2 K _ _ (by positivity) (hrep_cont U) (hrep_hm U)
      have h2 := hCnorm.2 U
      calc ‖torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U)))‖
          ≤ (torusGalProj_norm_le_of_hmLeRaw hlo hlt r hr1).choose * (B * √(torusGalNormSq hlo hlt K r r U)) := h1
        _ ≤ (torusGalProj_norm_le_of_hmLeRaw hlo hlt r hr1).choose * (B * ((sqrt_torusGalNormSq_le_norm hlo hlt K r).choose * ‖U‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hB) hCproj.1.le
        _ = _ := by ring

/-- Helper: `torusGalOpCLM` evaluated on `U` is `torusGalProj (sobolevRep (Op (torusGalSynth U)))`. -/
lemma torusGalOpCLM_apply {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    (K r : ℕ) (hr : 2 ≤ r) (Op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hadd : ∀ U V : TorusGal a_f K r, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      Op (torusGalSynth a_f K r (U + V)) q = Op (torusGalSynth a_f K r U) q + Op (torusGalSynth a_f K r V) q)
    (hsmul : ∀ (c : ℝ) (U : TorusGal a_f K r), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      Op (torusGalSynth a_f K r (c • U)) q = c * Op (torusGalSynth a_f K r U) q)
    (hbd : ∀ U : TorusGal a_f K r,
      HmLe 1 P r (Op (torusGalSynth a_f K r U)) (B * √(torusGalNormSq hlo hlt K r r U)))
    (U : TorusGal a_f K r) :
    torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr Op B hB hadd hsmul hbd U =
      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (Op (torusGalSynth a_f K r U))) := rfl

/-- Helper: operator norm bound for `torusGalOpCLM`. -/
lemma torusGalOpCLM_opNorm_le {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    (K r : ℕ) (hr : 2 ≤ r) (Op : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hadd : ∀ U V : TorusGal a_f K r, ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      Op (torusGalSynth a_f K r (U + V)) q = Op (torusGalSynth a_f K r U) q + Op (torusGalSynth a_f K r V) q)
    (hsmul : ∀ (c : ℝ) (U : TorusGal a_f K r), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
      Op (torusGalSynth a_f K r (c • U)) q = c * Op (torusGalSynth a_f K r U) q)
    (hbd : ∀ U : TorusGal a_f K r,
      HmLe 1 P r (Op (torusGalSynth a_f K r U)) (B * √(torusGalNormSq hlo hlt K r r U))) :
    ‖torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr Op B hB hadd hsmul hbd‖ ≤
      (torusGalProj_norm_le_of_hmLeRaw hlo hlt r (by omega)).choose *
        (B * (sqrt_torusGalNormSq_le_norm hlo hlt K r).choose) := by
  have hCproj := (torusGalProj_norm_le_of_hmLeRaw hlo hlt r (by omega)).choose_spec.1
  have hCnorm := (sqrt_torusGalNormSq_le_norm hlo hlt K r).choose_spec.1
  unfold torusGalOpCLM
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Helper: `torusGalProj (sobolevRep h) = torusGalProj h` whenever `h` is `PerX 1`, `ContinuousOn`, and `HmLe 1 P 2`! -/
lemma torusGalProj_sobolevRep_eq_of_continuousOn {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (hP : P.IsTorus) (hlo_eq : P.lo = a_f) (hhi_eq : P.hi = π - a_f)
    (K r : ℕ) (hr : 1 ≤ r) {h : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hper : PerX 1 h) (hcont : ContinuousOn h ((univ : Set ℝ) ×ˢ P.E))
    (hhm : HmLe 1 P r h M) (hr2 : 2 ≤ r) :
    torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) h) = torusGalProj a_f K r h := by
  have hPs := stripOfTorus_isStrip hP
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union hlo]
  have hh2 : HmLe (↑(1 : ℕ)) (stripOfTorus P) 2 h M :=
    Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hhm)
  have hhm_r : HmLeRaw 1 a_f (π - a_f) r h M := by
    refine ⟨?_, ?_⟩
    · have hi := hhm.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi
    · have hs := hhm.2; change hmSqRaw 1 P.lo P.hi r r h ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs
  have hrep_r : HmLeRaw 1 a_f (π - a_f) r (sobolevRep 1 (stripOfTorus P) h) M := by
    have h1 := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 hM
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hhm)
    rw [HmLe_stripOfTorus_iff, Nat.cast_one] at h1
    refine ⟨?_, ?_⟩
    · have hi := h1.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi
    · have hs := h1.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs
  have hrep_c : ContinuousOn (sobolevRep 1 (stripOfTorus P) h) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) := by
    rw [← hE_eq]; exact (sobolevRep_spec (N := 1) le_rfl hPs hM hh2).2.1
  have heq_E : EqOn (sobolevRep 1 (stripOfTorus P) h) h ((univ : Set ℝ) ×ˢ P.E) :=
    sobolevRep_eq_of_continuousOn (N := 1) le_rfl hPs hM (by simpa [Nat.cast_one] using hper) hcont hh2
  have hsp1 := torusGalProj_spec (K := K) hlo hlt hr (min_self r).symm hM hrep_c hrep_r
  have hsp2 := torusGalProj_spec (K := K) hlo hlt hr (min_self r).symm hM (hE_eq ▸ hcont) hhm_r
  have hext_H1D : ∀ {u v : H1D a_f (π - a_f) r},
      (∀ y ∈ symE a_f (π - a_f), H1D.derivRep a_f (π - a_f) r u 0 y = H1D.derivRep a_f (π - a_f) r v 0 y) →
      u = v := fun {u v} h => by
    apply H1D.ext_of_derivL2_zero hlo hlt r
    refine Lp.ext ?_
    filter_upwards [H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) u,
      H1D.derivL2CLM_coeFn hlo hlt r 0 (Nat.zero_le _) v,
      ae_restrict_mem (measurableSet_symE hlo)] with y hu hv hy
    rw [hu, hv]; exact h y hy
  refine Prod.ext (hext_H1D fun y hy => ?_) (funext fun k => Prod.ext
    (hext_H1D fun y hy => ?_) (hext_H1D fun y hy => ?_))
  · rw [hsp1.1 y hy, hsp2.1 y hy]; unfold cylMode0; congr 1
    exact intervalIntegral.integral_congr fun x _ => heq_E ⟨trivial, hE_eq.symm ▸ hy⟩
  · rw [(hsp1.2.1 k y hy).1, (hsp2.2.1 k y hy).1]; congr 1; unfold cylModeC; congr 1
    exact intervalIntegral.integral_congr fun x _ => by rw [heq_E ⟨trivial, hE_eq.symm ▸ hy⟩]
  · rw [(hsp1.2.1 k y hy).2, (hsp2.2.1 k y hy).2]; unfold cylModeS; congr 1
    exact intervalIntegral.integral_congr fun x _ => by rw [heq_E ⟨trivial, hE_eq.symm ▸ hy⟩]

/-- Helper: `torusGalNormSq r (torusGalDxCLM U) ≤ (K + 1)² * torusGalNormSq r U`! -/
lemma sqrt_torusGalNormSq_dx_le {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f) (K r : ℕ)
    (U : TorusGal a_f K r) :
    √(torusGalNormSq hlo hlt K r r (torusGalDxCLM a_f K r U)) ≤
      ((K + 1 : ℕ) : ℝ) * √(torusGalNormSq hlo hlt K r r U) := by
  have hterm : ∀ i j, torusGalDerivSq hlo hlt K r i j (torusGalDxCLM a_f K r U) ≤
      ((K + 1 : ℕ) : ℝ) ^ 2 * torusGalDerivSq hlo hlt K r i j U := fun i j => by
    rw [torusGalDerivSq_formula, torusGalDerivSq_formula, torusGalDxCLM_apply_zero, map_zero, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, ite_self, zero_add]
    have h0_nn : 0 ≤ (if i = 0 then (2 * π) * ‖H1D.derivL2CLM hlo hlt r j U.1‖ ^ 2 else 0) := by
      split_ifs <;> positivity
    have hsum : ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j ((torusGalDxCLM a_f K r U).2 k).1‖ ^ 2 +
           ‖H1D.derivL2CLM hlo hlt r j ((torusGalDxCLM a_f K r U).2 k).2‖ ^ 2) ≤
        ((K + 1 : ℕ) : ℝ) ^ 2 * ∑ k : Fin K, ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hm := torusGalDxCLM_apply_mode a_f K r U k
      rw [hm, map_smul, map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_neg,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ))]
      have hkK : ((k.1 + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ k.2.le
      have hk_sq : ((k.1 + 1 : ℕ) : ℝ) ^ 2 ≤ ((K + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
      rw [mul_pow, mul_pow, ← mul_add]
      have hfac : ((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) * (((k.1 + 1 : ℕ) : ℝ) ^ 2 *
            (‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2)) ≤
          ((K + 1 : ℕ) : ℝ) ^ 2 * (((k.1 + 1 : ℕ) : ℝ) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt r j (U.2 k).1‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2)) := by
        rw [add_comm (‖H1D.derivL2CLM hlo hlt r j (U.2 k).2‖ ^ 2), ← mul_assoc, mul_comm (((k.1 + 1 : ℕ) : ℝ) ^ (2 * i)),
          mul_assoc]
        exact mul_le_mul_of_nonneg_right hk_sq (by positivity)
      exact hfac
    nlinarith [pi_pos]
  have hsq : torusGalNormSq hlo hlt K r r (torusGalDxCLM a_f K r U) ≤
      ((K + 1 : ℕ) : ℝ) ^ 2 * torusGalNormSq hlo hlt K r r U := by
    unfold torusGalNormSq torusGalNormSqJ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm i j
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ)),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hsq

/-- Periodicity `PerX 1` of `R1Op` and `R2Op` when `Φ`, `Z`, `Z1`, `f` are `2π`-periodic in `x`. -/
lemma R1Op_R2Op_perX (ϱ : GevreyBump) {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    {P : Profile} (_hP : P.IsTorus) (_hlo_eq : P.lo = a_f) (_hhi_eq : P.hi = π - a_f)
    {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ_cd : ContDiff ℝ (1 : ℕ) Φ) (hΦ_per : ∀ x y, Φ (x + 2 * π, y) = Φ (x, y))
    {Z Z1 f : ℝ × ℝ → ℝ} (hZp : PerX 1 Z) (hZ1p : PerX 1 Z1) (hfp : PerX 1 f) :
    PerX 1 (R1Op ϱ (torusD0 a_f) torusD1 P Z1 f) ∧
    PerX 1 (R2Op ϱ (torusD0 a_f) torusD1 P Φ Z Z1 f) := by
  let d₀ := torusD0 a_f
  let d₁ := torusD1
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  have hΨ_cd := (Ψsmooth_contDiff_and_bounds ϱ hd₀ hd₀' h01).1
  have hdy_per : ∀ (F : ℝ × ℝ → ℝ), ContDiff ℝ (1 : ℕ) F → (∀ u v, F (u + 2 * π, v) = F (u, v)) →
      ∀ u v, dyFn F (u + 2 * π, v) = dyFn F (u, v) := fun F hF_cd hF_p u v => by
    have hsh : (fun w : ℝ × ℝ => F (w + (2 * π, 0))) = F := funext fun w => by simpa [Prod.add_def] using hF_p w.1 w.2
    have hd1 : HasFDerivAt (fun w : ℝ × ℝ => F (w + (2 * π, 0))) (fderiv ℝ F (u + 2 * π, v)) (u, v) := by
      have hc := (hF_cd.differentiable one_ne_zero ((u, v) + (2 * π, 0))).hasFDerivAt.comp (u, v) ((hasFDerivAt_id (u, v)).add_const (2 * π, 0))
      simpa [Function.comp_def, Prod.add_def] using hc
    rw [hsh] at hd1; exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hd1.fderiv.symm
  have hΨ1_cd : ContDiff ℝ (1 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).1) := ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hΨ2_cd : ContDiff ℝ (2 : ℕ) (fun w => (Ψsmooth ϱ d₀ d₁ w).2) := ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΨ_cd).of_le (by simp)
  have hdy1_p := hdy_per _ hΨ1_cd (fun u v => congrArg Prod.fst (Ψsmooth_per_fst ϱ d₀ d₁ u v))
  have hdy2_p := hdy_per _ (hΨ2_cd.of_le (by norm_num)) (fun u v => congrArg Prod.snd (Ψsmooth_per_fst ϱ d₀ d₁ u v))
  have hdy2_cd : ContDiff ℝ (1 : ℕ) (dyFn (fun w => (Ψsmooth ϱ d₀ d₁ w).2)) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hΨ_cd).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞)))).of_le (by simp))
  have hdyy2_p := hdy_per _ hdy2_cd hdy2_p
  have hdx_p : ∀ (W : ℝ × ℝ → ℝ), PerX 1 W → ∀ q : ℝ × ℝ,
      deriv (fun x => W (x, q.2)) (q.1 + 2 * π * 1) = deriv (fun x => W (x, q.2)) q.1 := fun W hWp q => by
    have h1 := deriv_comp_add_const (fun x => W (x, q.2)) (2 * π * 1) q.1
    rw [← h1]; congr 1; funext x; exact hWp (x, q.2)
  have hv1 : ∀ W, PerX 1 W → ∀ q, vel1LinCut ϱ d₁ P.hi (pStrip P) W f (q.1 + 2 * π * 1, q.2) =
      vel1LinCut ϱ d₁ P.hi (pStrip P) W f q := fun W hWp q => by
    unfold vel1LinCut multiKernOp; refine tsum_congr fun n => ?_; congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    have ha : (q.1 + 2 * π * 1, q.2) - z = ((q - z).1 + 2 * π * 1, (q - z).2) := by ext <;> [simp; rfl]; ring
    simp only [Fin.prod_univ_one]; rw [ha, hfp q, hfp (q - z), hWp q, hWp (q - z)]
  have hv2 : ∀ W, PerX 1 W → ∀ q, vel2LinCut ϱ d₁ P.hi (pStrip P) W f (q.1 + 2 * π * 1, q.2) =
      vel2LinCut ϱ d₁ P.hi (pStrip P) W f q := fun W hWp q => by
    unfold vel2LinCut multiKernOp; refine tsum_congr fun n => ?_; congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    have ha : (q.1 + 2 * π * 1, q.2) - z = ((q - z).1 + 2 * π * 1, (q - z).2) := by ext <;> [simp; rfl]; ring
    simp only [Fin.prod_univ_one]; rw [ha, hfp q, hfp (q - z), hWp q, hWp (q - z)]
  have hv21 : ∀ q, vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z1 f (q.1 + 2 * π * 1, q.2) =
      vel2LinCut1 ϱ d₁ P.hi (pStrip P) Z1 f q := fun q => by
    unfold vel2LinCut1 multiKernOp; congr 1
    refine setIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Icc) fun z _ => ?_
    have ha : (q.1 + 2 * π * 1, q.2) - z = ((q - z).1 + 2 * π * 1, (q - z).2) := by ext <;> [simp; rfl]; ring
    simp only [Fin.prod_univ_one]; rw [ha, hfp q, hfp (q - z), hZ1p q, hZ1p (q - z)]
  have hsm_p : ∀ (Kfn : ℝ × ℝ → ℝ), (∀ u v, Kfn (u + 2 * π, v) = Kfn (u, v)) → ∀ (W : ℝ × ℝ → ℝ), PerX 1 W → ∀ q,
      (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (Kfn (q.1 + 2 * π * 1 - x', q.2 - y' + (W (q.1 + 2 * π * 1, q.2) - W (x', y'))) *
        (f (q.1 + 2 * π * 1, q.2) - f (x', y')))) =
      ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (Kfn (q.1 - x', q.2 - y' + (W q - W (x', y'))) *
        (f q - f (x', y'))) := fun Kfn hKp W hWp q =>
    intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => by
      rw [show q.1 + 2 * π * 1 - x' = (q.1 - x') + 2 * π by ring, hKp, hWp q, hfp q]
  have hs21 : ∀ q, (∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (dyyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).2) (q.1 + 2 * π * 1 - x', q.2 - y') *
        (Z1 (q.1 + 2 * π * 1, q.2) - Z1 (x', y')) * (f (q.1 + 2 * π * 1, q.2) - f (x', y')))) =
      ∫ x' in (-π)..π, ∫ y' in P.E, P.p y' * (dyyFn (fun z => (Ψsmooth ϱ d₀ d₁ z).2) (q.1 - x', q.2 - y') *
        (Z1 q - Z1 (x', y')) * (f q - f (x', y'))) := fun q =>
    intervalIntegral.integral_congr fun x' _ => setIntegral_congr_fun (measurableSet_Icc.preimage measurable_abs) fun y' _ => by
      unfold dyyFn
      rw [show q.1 + 2 * π * 1 - x' = (q.1 - x') + 2 * π by ring, hdyy2_p, hZ1p q, hfp q]
  constructor
  · intro q; unfold R1Op uT2Lin1 uT1Lin uSmoothLin1 uSmoothLin smoothIntLin1 smoothIntLin
    dsimp only; rw [hv21 q, hs21 q, hv1 0 (fun _ => rfl) q, hsm_p _ hdy1_p 0 (fun _ => rfl) q, hdx_p Z1 hZ1p q]
  · intro q; unfold R2Op uT2Lin uT2Lin1 uT1Lin uSmoothLin uSmoothLin1 smoothIntLin smoothIntLin1
    have hdyΦ_p : dyΦ Φ (q.1 + 2 * π * 1, q.2 + Z (q.1 + 2 * π * 1, q.2)) = dyΦ Φ (q.1, q.2 + Z q) := by
      rw [hZp q, mul_one]; unfold dyΦ
      have hΦ1 : ContDiff ℝ (1 : ℕ) (fun w => (Φ w).1) := (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.of_le le_top |>.comp hΦ_cd
      have hΦ2 : ContDiff ℝ (1 : ℕ) (fun w => (Φ w).2) := (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.of_le le_top |>.comp hΦ_cd
      exact Prod.ext (hdy_per _ hΦ1 (fun u v => congrArg Prod.fst (hΦ_per u v)) q.1 (q.2 + Z q))
        (hdy_per _ hΦ2 (fun u v => congrArg Prod.snd (hΦ_per u v)) q.1 (q.2 + Z q))
    have hZZ1p : PerX 1 (fun p => Z p - Z1 p) := fun p => by dsimp only; rw [hZp p, hZ1p p]
    dsimp only
    rw [hv2 _ hZp q, hsm_p _ hdy2_p _ hZp q, hv2 0 (fun _ => rfl) q, hsm_p _ hdy2_p 0 (fun _ => rfl) q,
      hv21 q, hs21 q, hdyΦ_p, hv1 _ hZp q, hsm_p _ hdy1_p _ hZp q, hv1 0 (fun _ => rfl) q,
      hsm_p _ hdy1_p 0 (fun _ => rfl) q, hfp q, hdx_p Z hZp q, hdx_p _ hZZ1p q]

/-- Bochner interval integral preserves `IsOddTorusGal` (via `H1D.evalCLM` commutation). -/
lemma isOddTorusGal_intervalIntegral {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    (K r : ℕ) (hr1 : 1 ≤ r) {a b : ℝ} {g : ℝ → TorusGal a_f K r}
    (hint : IntervalIntegrable g volume a b)
    (hodd : ∀ τ ∈ uIcc a b, IsOddTorusGal a_f K r (g τ)) :
    IsOddTorusGal a_f K r (∫ τ in a..b, g τ) := by
  have hneg : ∀ y ∈ symE a_f (π - a_f), -y ∈ symE a_f (π - a_f) := fun y hy => by simpa [symE, abs_neg] using hy
  let hfst : (TorusGal a_f K r) →L[ℝ] (H1D a_f (π - a_f) r) :=
    ContinuousLinearMap.fst ℝ (H1D a_f (π - a_f) r) _
  let hmod : ∀ k : Fin K, (TorusGal a_f K r) →L[ℝ] (H1D a_f (π - a_f) r × H1D a_f (π - a_f) r) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) k).comp (ContinuousLinearMap.snd ℝ (H1D a_f (π - a_f) r) _)
  have heval_zero : ∀ (L : TorusGal a_f K r →L[ℝ] ℝ), (∀ τ ∈ uIcc a b, L (g τ) = 0) →
      L (∫ τ in a..b, g τ) = 0 := fun L hL => by
    rw [← L.intervalIntegral_comp_comm hint]
    have hc := intervalIntegral.integral_congr (μ := volume) (a := a) (b := b) (f := fun τ => L (g τ)) (g := fun _ => (0 : ℝ)) hL
    rw [hc, intervalIntegral.integral_zero]
  refine ⟨fun y hy => ?_, fun k => ⟨fun y hy => ?_, fun y hy => ?_⟩⟩
  · let L : TorusGal a_f K r →L[ℝ] ℝ :=
      (H1D.evalCLM hlo hlt r 0 hr1 (-y) (hneg y hy)).comp hfst +
      (H1D.evalCLM hlo hlt r 0 hr1 y hy).comp hfst
    have h0 := heval_zero L fun τ hτ => by
      change H1D.derivRep a_f (π - a_f) r (g τ).1 0 (-y) + H1D.derivRep a_f (π - a_f) r (g τ).1 0 y = 0
      linarith [(hodd τ hτ).1 y hy]
    change H1D.derivRep a_f (π - a_f) r (∫ τ in a..b, g τ).1 0 (-y) +
        H1D.derivRep a_f (π - a_f) r (∫ τ in a..b, g τ).1 0 y = 0 at h0
    linarith
  · let L : TorusGal a_f K r →L[ℝ] ℝ :=
      (H1D.evalCLM hlo hlt r 0 hr1 (-y) (hneg y hy)).comp ((ContinuousLinearMap.fst ℝ _ _).comp (hmod k)) +
      (H1D.evalCLM hlo hlt r 0 hr1 y hy).comp ((ContinuousLinearMap.fst ℝ _ _).comp (hmod k))
    have h0 := heval_zero L fun τ hτ => by
      change H1D.derivRep a_f (π - a_f) r ((g τ).2 k).1 0 (-y) + H1D.derivRep a_f (π - a_f) r ((g τ).2 k).1 0 y = 0
      linarith [((hodd τ hτ).2 k).1 y hy]
    change H1D.derivRep a_f (π - a_f) r ((∫ τ in a..b, g τ).2 k).1 0 (-y) +
        H1D.derivRep a_f (π - a_f) r ((∫ τ in a..b, g τ).2 k).1 0 y = 0 at h0
    linarith
  · let L : TorusGal a_f K r →L[ℝ] ℝ :=
      (H1D.evalCLM hlo hlt r 0 hr1 (-y) (hneg y hy)).comp ((ContinuousLinearMap.snd ℝ _ _).comp (hmod k)) -
      (H1D.evalCLM hlo hlt r 0 hr1 y hy).comp ((ContinuousLinearMap.snd ℝ _ _).comp (hmod k))
    have h0 := heval_zero L fun τ hτ => by
      change H1D.derivRep a_f (π - a_f) r ((g τ).2 k).2 0 (-y) - H1D.derivRep a_f (π - a_f) r ((g τ).2 k).2 0 y = 0
      linarith [((hodd τ hτ).2 k).2 y hy]
    change H1D.derivRep a_f (π - a_f) r ((∫ τ in a..b, g τ).2 k).2 0 (-y) -
        H1D.derivRep a_f (π - a_f) r ((∫ τ in a..b, g τ).2 k).2 0 y = 0 at h0
    linarith

/-- Standalone odd-invariant mild ODE solver on `TorusGal a_f K r`: given an SOT-measurable
bounded linear family `A_K` and forcing `F_K` preserving `IsOddTorusGal`, produces the unique
mild solution `U ∈ C(Icc (-T) 0, TorusGal a_f K r)` with `IsOddTorusGal (U s)` via Picard iteration! -/
lemma torusGal_odd_ode_exists_unique {a_f : ℝ} (hlo : 0 < a_f) (hlt : a_f < π - a_f)
    (K r : ℕ) (hr1 : 1 ≤ r) {T M_A M_F : ℝ} (hT : 0 < T) (hMA : 0 ≤ M_A) (hMF : 0 ≤ M_F)
    (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r))
    (F_K : ℝ → TorusGal a_f K r)
    (hAK_sot : ∀ U, AEStronglyMeasurable (fun s => A_K s U) (volume.restrict (Icc (-T) 0)))
    (hFK_meas : AEStronglyMeasurable F_K (volume.restrict (Icc (-T) 0)))
    (hAK_bd : ∀ s ∈ Icc (-T) 0, ‖A_K s‖ ≤ M_A)
    (hFK_bd : ∀ s ∈ Icc (-T) 0, ‖F_K s‖ ≤ M_F)
    (hAK_odd : ∀ s ∈ Icc (-T) 0, ∀ U, IsOddTorusGal a_f K r U → IsOddTorusGal a_f K r (A_K s U))
    (hFK_odd : ∀ s ∈ Icc (-T) 0, IsOddTorusGal a_f K r (F_K s)) :
    ∃! U : C(Icc (-T) 0, TorusGal a_f K r),
      (∀ s : Icc (-T) 0,
        U s = ∫ τ in (-T)..(s : ℝ), (A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) + F_K τ)) ∧
      (∀ s : Icc (-T) 0, IsOddTorusGal a_f K r (U s)) := by
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have huniq := Cyl.linear_banach_ode_sot_exists_unique hab (left_mem_Icc.2 hab) hMA hMF
    A_K F_K hAK_sot hFK_meas hAK_bd hFK_bd (0 : TorusGal a_f K r)
  obtain ⟨U, hU_eq, hU_uniq⟩ := huniq
  have hstep_int : ∀ V : C(Icc (-T) 0, TorusGal a_f K r),
      IntegrableOn (fun τ => A_K τ (V (Set.projIcc (-T) 0 hab τ)) + F_K τ) (Icc (-T) 0) volume := fun V => by
    have hm := (Cyl.aestronglyMeasurable_sot_apply hab hMA A_K hAK_sot hAK_bd V).add hFK_meas
    refine (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := M_A * ‖V‖ + M_F)).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    exact (norm_add_le _ _).trans (add_le_add
      ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hAK_bd τ hτ) (ContinuousMap.norm_coe_le_norm V _) (norm_nonneg _) hMA))
      (hFK_bd τ hτ))
  let step : C(Icc (-T) 0, TorusGal a_f K r) → C(Icc (-T) 0, TorusGal a_f K r) := fun V =>
    ⟨fun s => ∫ τ in (-T)..(s : ℝ), (A_K τ (V (Set.projIcc (-T) 0 hab τ)) + F_K τ), by
      have hint_all : IntegrableOn (fun τ => A_K τ (V (Set.projIcc (-T) 0 hab τ)) + F_K τ) (uIcc (-T) 0) volume := by
        rw [uIcc_of_le hab]; exact hstep_int V
      have hcont : ContinuousOn (fun t : ℝ => ∫ τ in (-T)..t, (A_K τ (V (Set.projIcc (-T) 0 hab τ)) + F_K τ)) (Icc (-T) 0) :=
        (intervalIntegral.continuousOn_primitive_interval hint_all).mono (by rw [uIcc_of_le hab])
      exact hcont.comp_continuous continuous_subtypeVal (fun s => s.2)⟩
  let V : ℕ → C(Icc (-T) 0, TorusGal a_f K r) := fun n => Nat.rec (0 : C(Icc (-T) 0, TorusGal a_f K r)) (fun _ W => step W) n
  have hV_odd : ∀ n (s : Icc (-T) 0), IsOddTorusGal a_f K r (V n s) := fun n => by
    induction n with
    | zero => intro _; exact isOddTorusGal_zero hlo K hr1
    | succ n ih =>
        intro s
        refine isOddTorusGal_intervalIntegral hlo hlt K r hr1
          (((hstep_int (V n)).mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable) fun τ hτ => ?_
        have hτ_Icc : τ ∈ Icc (-T) 0 := (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2) hτ
        exact isOddTorusGal_add hlo hlt K hr1 (hAK_odd τ hτ_Icc _ (ih _)) (hFK_odd τ hτ_Icc)
  have hV_diff : ∀ n (s : Icc (-T) 0), ‖V n s - U s‖ ≤ ‖U‖ * (M_A * ((s : ℝ) + T)) ^ n / (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero =>
        intro s
        change ‖(0 : TorusGal a_f K r) - U s‖ ≤ ‖U‖ * (M_A * ((s : ℝ) + T)) ^ 0 / (Nat.factorial 0 : ℝ)
        simp only [zero_sub, norm_neg, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
        exact ContinuousMap.norm_coe_le_norm U s
    | succ n ih =>
        intro s
        have hsub : V (n + 1) s - U s = ∫ τ in (-T)..(s : ℝ),
            A_K τ (V n (Set.projIcc (-T) 0 hab τ) - U (Set.projIcc (-T) 0 hab τ)) := by
          have hs1 : V (n + 1) s = ∫ τ in (-T)..(s : ℝ), (A_K τ (V n (Set.projIcc (-T) 0 hab τ)) + F_K τ) := rfl
          have hs2 : U s = ∫ τ in (-T)..(s : ℝ), (A_K τ (U (Set.projIcc (-T) 0 hab τ)) + F_K τ) := by
            simpa only [zero_add] using hU_eq s
          rw [hs1, hs2, ← intervalIntegral.integral_sub
            (((hstep_int (V n)).mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable)
            (((hstep_int U).mono_set (uIcc_subset_Icc (left_mem_Icc.2 hab) s.2)).intervalIntegrable)]
          refine intervalIntegral.integral_congr fun τ _ => ?_
          rw [(A_K τ).map_sub]; abel
        rw [hsub]
        have hs_le : (-T : ℝ) ≤ (s : ℝ) := s.2.1
        have hdom_int : IntervalIntegrable (fun τ : ℝ => M_A * (‖U‖ * (M_A * (τ + T)) ^ n / (Nat.factorial n : ℝ))) volume (-T) (s : ℝ) :=
          (Continuous.intervalIntegrable (by fun_prop) (-T) (s : ℝ))
        have hnorm_le : ‖∫ τ in (-T)..(s : ℝ), A_K τ (V n (Set.projIcc (-T) 0 hab τ) - U (Set.projIcc (-T) 0 hab τ))‖ ≤
            ∫ τ in (-T)..(s : ℝ), M_A * (‖U‖ * (M_A * (τ + T)) ^ n / (Nat.factorial n : ℝ)) := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs_le ?_ hdom_int
          refine Filter.Eventually.of_forall fun τ hτ => ?_
          have hτ_Icc : τ ∈ Icc (-T) 0 := ⟨hτ.1.le, hτ.2.trans s.2.2⟩
          have hp_eq : (Set.projIcc (-T) 0 hab τ : ℝ) = τ := congrArg Subtype.val (Set.projIcc_of_mem hab hτ_Icc)
          calc ‖A_K τ (V n (Set.projIcc (-T) 0 hab τ) - U (Set.projIcc (-T) 0 hab τ))‖
              ≤ ‖A_K τ‖ * ‖V n (Set.projIcc (-T) 0 hab τ) - U (Set.projIcc (-T) 0 hab τ)‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_A * (‖U‖ * (M_A * (τ + T)) ^ n / (Nat.factorial n : ℝ)) := by
                refine mul_le_mul (hAK_bd τ hτ_Icc) ?_ (norm_nonneg _) hMA
                have h := ih (Set.projIcc (-T) 0 hab τ); rwa [hp_eq] at h
        have hint_val : (∫ τ in (-T)..(s : ℝ), M_A * (‖U‖ * (M_A * (τ + T)) ^ n / (Nat.factorial n : ℝ))) =
            ‖U‖ * (M_A * ((s : ℝ) + T)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
          have hftc : ∀ τ ∈ uIcc (-T) (s : ℝ),
              HasDerivAt (fun t : ℝ => ‖U‖ * (M_A * (t + T)) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
                (M_A * (‖U‖ * (M_A * (τ + T)) ^ n / (Nat.factorial n : ℝ))) τ := fun τ _ => by
            have hd1 : HasDerivAt (fun t : ℝ => M_A * (t + T)) M_A τ := by
              simpa using ((hasDerivAt_id τ).add_const T).const_mul M_A
            have hd2 := ((hd1.pow (n + 1)).const_mul ‖U‖).div_const (Nat.factorial (n + 1) : ℝ)
            convert hd2 using 1
            rw [Nat.factorial_succ]; push_cast
            have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
            have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hfac_ne, hn1_ne]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hdom_int]
          simp [zero_pow (Nat.succ_ne_zero n)]
        exact hnorm_le.trans_eq hint_val
  have hU_odd : ∀ s : Icc (-T) 0, IsOddTorusGal a_f K r (U s) := fun s => by
    have htend : Filter.Tendsto (fun n => V n s) Filter.atTop (nhds (U s)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => hV_diff n s) ?_
      have hsum : Summable (fun n : ℕ => ‖U‖ * ((M_A * ((s : ℝ) + T)) ^ n / (Nat.factorial n : ℝ))) :=
        (Real.summable_pow_div_factorial (M_A * ((s : ℝ) + T))).mul_left ‖U‖
      simpa [mul_div_assoc] using hsum.tendsto_atTop_zero
    exact (isClosed_isOddTorusGal hlo hlt K hr1).mem_of_tendsto htend (Filter.Eventually.of_forall fun n => hV_odd n s)
  refine ⟨U, ⟨fun s => by simpa only [zero_add] using hU_eq s, hU_odd⟩, fun W hW => ?_⟩
  exact hU_uniq W fun s => by rw [zero_add]; exact hW.1 s

/-- **Packaged `SquareFam` linear Galerkin operator family `torusGalLinOpCLM` and its canonical
SOT-measurable mild ODE solution `torusGalSol` on `Icc (-T) 0`!**
For `6 ≤ r` and `D : TorusLinData ϱ hF r μ hμ T` with `D.δ ≤ ε_lin`, builds `A_K(s)` matching
`flatLT - c1 ∂_x - c2 ∂_x - cr ∂_x + R1 + R2`, proves SOT measurability, uniform `opNorm` bound,
and `IsOddTorusGal` preservation! -/
theorem exists_torusGalLinOp_and_sol (ϱ : GevreyBump) {a_f c_f C_f μ₀ : ℝ}
    {fam : ℝ → Profile} (hF : SquareFam a_f c_f C_f μ₀ fam) (r : ℕ) (hr : 6 ≤ r) :
    ∃ C_lin ε_lin : ℝ, 0 < C_lin ∧ 0 < ε_lin ∧ ε_lin ≤ 1 / 32 ∧
      (∀ (μ : ℝ) (hμ : μ ∈ Ioc 0 μ₀) (T : ℝ) (hT : 0 < T),
        ∀ D : TorusLinData ϱ hF r μ hμ T, D.δ ≤ ε_lin →
        ∀ K : ℕ,
          let hlo := hF.a_pos
          let hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
          let P := fam μ
          let hP := hF.torus μ hμ
          let hlo_eq := hF.lo_eq μ hμ
          let hhi_eq := hF.hi_eq μ hμ
          let d₀ := torusD0 a_f
          let d₁ := torusD1
          ∃ (A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r)) (M_A : ℝ),
            0 ≤ M_A ∧
            (∀ s ∈ Icc (-T) 0, ‖A_K s‖ ≤ M_A) ∧
            (∀ U : TorusGal a_f K r, AEStronglyMeasurable (fun s => A_K s U) (volume.restrict (Icc (-T) 0))) ∧
            (∀ s ∈ Icc (-T) 0, ∀ U : TorusGal a_f K r,
              let f := torusGalSynth a_f K r U
              A_K s U =
                flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r (by omega) U +
                torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
                torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
                torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
                torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
                torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f))) ∧
            (∀ s ∈ Icc (-T) 0, ∀ U : TorusGal a_f K r, IsOddTorusGal a_f K r U → IsOddTorusGal a_f K r (A_K s U)) ∧
            -- Linear operator bounds from `squareFam_torus_linear_op_bounds` at `C_lin`:
            (∀ s ∈ Icc (-T) 0,
              (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) ∧
              (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
                CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
              ∀ (f : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 f →
                ContinuousOn f ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r f B_r →
                (∀ (J : ℕ) (B : ℝ), J ≤ r → 0 ≤ B → HmLeJ 1 P r J f B →
                  HmLeJ 1 P r J (R1Op ϱ d₀ d₁ P (D.Z1 s) f) (C_lin * D.δ * B) ∧
                  HmLeJ 1 P r J (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B)) ∧
                (∀ (l : ℕ) (W : ℝ), l ≤ r → 0 ≤ W →
                  HmLeJ 1 P l 0 (fun q => P.φ q.2 * f q) W →
                  HmLeJ 1 P l 0 (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P (D.Z1 s) f q) (C_lin * D.δ * W) ∧
                  HmLeJ 1 P l 0 (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f q)
                    (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * W))) ∧
            -- Existence & uniqueness of mild ODE solution preserving `IsOddTorusGal`:
            (∀ (F : ℝ → ℝ × ℝ → ℝ) (M_F : ℝ), 0 ≤ M_F →
              (∀ s ∈ Icc (-T) 0, PerX 1 (F s) ∧ OddGraph (F s) ∧ HmLe 1 P r (F s) M_F) →
              (∀ q : ℝ × ℝ, q.2 ∈ P.E →
                AEStronglyMeasurable (fun s => sobolevRep 1 (stripOfTorus P) (F s) q) (volume.restrict (Icc (-T) 0))) →
              ∃! U : C(Icc (-T) 0, TorusGal a_f K r),
                (∀ s : Icc (-T) 0,
                  U s = ∫ τ in (-T)..(s : ℝ),
                    (A_K τ (U (Set.projIcc (-T) 0 (by linarith) τ)) +
                      torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F τ)))) ∧
                (∀ s : Icc (-T) 0, IsOddTorusGal a_f K r (U s)))) := by
  have hlo : 0 < a_f := hF.a_pos
  have hlt : a_f < π - a_f := by linarith [hF.a_lt, pi_pos]
  have hr1 : 1 ≤ r := by omega
  have hr2 : 2 ≤ r := by omega
  obtain ⟨C_lin, ε₀, hClin_pos, hε₀_pos, hε₀_32, hLinOp⟩ := squareFam_torus_linear_op_bounds ϱ hF r hr
  obtain ⟨C_alg, hCalg_pos, hAlg⟩ := hmLeRaw_mul_hm hlo hlt (m := r) (by omega)
  obtain ⟨C_mul, hCmul_pos, hMul⟩ := squareFam_HmLeJ_mul_of_Cm hF r r
  obtain ⟨C_sob2, hCsob2_pos, hSob2⟩ := squareFam_CmLe_of_HmLe hF 2
  set Cext2 := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose
  have hCext2_pos : 0 < Cext2 := (StripExt.stripExtOp_contDiff_and_bound hlo hlt 2).choose_spec.1
  let ε_lin : ℝ := min ε₀ (1 / (32 * (Cext2 + 1)))
  have hεlin_pos : 0 < ε_lin := lt_min hε₀_pos (by positivity)
  have hεlin_32 : ε_lin ≤ 1 / 32 := (min_le_left _ _).trans hε₀_32
  refine ⟨C_lin, ε_lin, hClin_pos, hεlin_pos, hεlin_32, fun μ hμ T hT D hDδ K => ?_⟩
  set P := fam μ
  have hP := hF.torus μ hμ
  have hPs := stripOfTorus_isStrip hP
  have hlo_eq := hF.lo_eq μ hμ
  have hhi_eq := hF.hi_eq μ hμ
  have hE_eq : P.E = symE a_f (π - a_f) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, hlo_eq, hhi_eq, symE_eq_union hlo]
  let d₀ := torusD0 a_f
  let d₁ := torusD1
  have hd₀ : 0 < d₀ := lt_min (by norm_num) (by positivity)
  have hd₀' : d₀ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h01 : d₀ ≤ d₁ := by dsimp only [d₀, d₁, torusD0, torusD1]; linarith [min_le_left (1 / 8 : ℝ) (a_f / 4), pi_pos]
  have hδ0 : 0 ≤ D.δ := D.hδ0
  have hδr0 : 0 ≤ D.δ_rem := D.hδr0
  have hΛ0 : 0 ≤ D.Λ := D.hΛ0
  have hMcr0 : 0 ≤ D.M_cr := D.hMcr0
  have hab : (-T : ℝ) ≤ 0 := by linarith
  have hDδ_ε₀ : D.δ ≤ ε₀ := hDδ.trans (min_le_left _ _)
  have hDδ_ext : D.δ ≤ 1 / (32 * (Cext2 + 1)) := hDδ.trans (min_le_right _ _)
  have h0_cm : CmLe P r (0 : ℝ × ℝ → ℝ) 0 := ⟨contDiffOn_const, fun l _ q hq => by
    rcases Nat.eq_zero_or_pos l with rfl | hp
    · simp
    · have hU_D : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
        rw [WaveCosine.profile_E_eq_union hP.lo_pos]
        exact uniqueDiffOn_univ.prod fun y hy => hy.elim
          (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith [hP.lo_lt_hi]) y h).mono subset_union_left)
          (fun h => (uniqueDiffOn_Icc hP.lo_lt_hi y h).mono subset_union_right)
      change ‖iteratedFDerivWithin ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) ((univ : Set ℝ) ×ˢ P.E) q‖ ≤ 0
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hU_D (contDiffAt_const (c := (0 : ℝ))) hq]
      have hz : iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) q = 0 :=
        congrFun (iteratedFDeriv_const_of_ne hp.ne' (0 : ℝ)) q
      rw [hz, norm_zero]⟩
  have hlin_s : ∀ s ∈ Icc (-T) 0,
      (PerX 1 (c1T ϱ d₀ d₁ P (D.Z1 s)) ∧ CmLe P r (c1T ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ)) ∧
      (PerX 1 (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) ∧
        CmLe P r (c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ))) ∧
      ∀ (f : ℝ × ℝ → ℝ) (B_r : ℝ), 0 ≤ B_r → PerX 1 f →
        ContinuousOn f ((univ : Set ℝ) ×ˢ P.E) → HmLe 1 P r f B_r →
        (∀ (J : ℕ) (B : ℝ), J ≤ r → 0 ≤ B → HmLeJ 1 P r J f B →
          HmLeJ 1 P r J (R1Op ϱ d₀ d₁ P (D.Z1 s) f) (C_lin * D.δ * B) ∧
          HmLeJ 1 P r J (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * B)) ∧
        (∀ (l : ℕ) (W : ℝ), l ≤ r → 0 ≤ W →
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * f q) W →
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * R1Op ϱ d₀ d₁ P (D.Z1 s) f q) (C_lin * D.δ * W) ∧
          HmLeJ 1 P l 0 (fun q => P.φ q.2 * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f q)
            (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * W)) := fun s hs => by
    have h := hLinOp μ hμ (D.Z s) (D.Z1 s) D.δ D.δ_rem D.hδ0 hDδ_ε₀ D.hδr0 D.hδr1
      (D.hZ s hs).1 (D.hZ s hs).2.1 (D.hZ s hs).2.2.1
      (D.hZ1 s hs).1 (D.hZ1 s hs).2.1 (D.hZ1 s hs).2.2.1
      (D.hZZ1 s hs) (D.Φ s) D.Λ D.hΛ0 (D.hΦ s hs).1 (D.hΦ s hs).2.1 (D.hΦ s hs).2.2.1
      0 0 le_rfl h0_cm (fun _ => rfl)
    simpa only [add_zero] using h
  -- Helper: for any `U : TorusGal a_f K r`, `torusGalSynth U` is `HmLe 1 P r`, `PerX 1`, `ContinuousOn`, `CmLe P 2`:
  have hhm_mono : ∀ {g : ℝ × ℝ → ℝ} {A B : ℝ}, 0 ≤ A → A ≤ B → HmLe 1 P r g A → HmLe 1 P r g B :=
    fun hA hAB hg => ⟨hg.1, hg.2.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩
  have hhm_to_raw : ∀ {g : ℝ × ℝ → ℝ} {M : ℝ}, HmLe 1 P r g M → HmLeRaw 1 a_f (π - a_f) r g M := fun hg => by
    refine ⟨?_, ?_⟩
    · have hi := hg.1; rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq] at hi; exact hi
    · have hs := hg.2; change hmSqRaw 1 P.lo P.hi r r _ ≤ _ at hs; rwa [hlo_eq, hhi_eq] at hs
  have hU_hm : ∀ U : TorusGal a_f K r,
      HmLe 1 P r (torusGalSynth a_f K r U) (√(torusGalNormSq hlo hlt K r r U)) := fun U => by
    have hraw := torusGalSynth_hmLeJRaw hlo hlt hr1 (m := r) (J := r) (by omega) U
    refine ⟨?_, ?_⟩
    · rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; exact hraw.1
    · change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; exact hraw.2
  have hU_dx_hm : ∀ U : TorusGal a_f K r,
      HmLe 1 P r (fun q => deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)
        (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq hlo hlt K r r U)) := fun U => by
    have h1 := hU_hm (torusGalDxCLM a_f K r U)
    have h2 : (fun q => deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) =
        torusGalSynth a_f K r (torusGalDxCLM a_f K r U) := funext (dx_torusGalSynth hlo K hr1 U)
    rw [h2]
    exact hhm_mono (Real.sqrt_nonneg _) (sqrt_torusGalNormSq_dx_le hlo hlt K r U) h1
  -- Construct the 5 perturbation CLMs for each `s ∈ Icc (-T) 0` via `torusGalOpCLM`:
  have htrans_add : ∀ (c : ℝ × ℝ → ℝ) (U V : TorusGal a_f K r) (q : ℝ × ℝ), q.2 ∈ P.E →
      -(c q * deriv (fun x => torusGalSynth a_f K r (U + V) (x, q.2)) q.1) =
      -(c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) +
      -(c q * deriv (fun x => torusGalSynth a_f K r V (x, q.2)) q.1) := fun c U V q _ => by
    rw [dx_torusGalSynth hlo K hr1, dx_torusGalSynth hlo K hr1, dx_torusGalSynth hlo K hr1,
      map_add, torusGalSynth_add hlo hlt K hr1]; ring
  have htrans_smul : ∀ (c : ℝ × ℝ → ℝ) (t : ℝ) (U : TorusGal a_f K r) (q : ℝ × ℝ), q.2 ∈ P.E →
      -(c q * deriv (fun x => torusGalSynth a_f K r (t • U) (x, q.2)) q.1) =
      t * -(c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) := fun c t U q _ => by
    rw [dx_torusGalSynth hlo K hr1, dx_torusGalSynth hlo K hr1, map_smul, torusGalSynth_smul hlo K hr1]; ring
  have htrans_cm_bd : ∀ (c : ℝ × ℝ → ℝ) (Mc : ℝ), 0 ≤ Mc → PerX 1 c → CmLe P r c Mc →
      ∀ U : TorusGal a_f K r,
        HmLe 1 P r (fun q => -(c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1))
          ((C_mul * Mc * ((K + 1 : ℕ) : ℝ)) * √(torusGalNormSq hlo hlt K r r U)) := fun c Mc hMc hc_per hc_cm U => by
    have hmul := hMul μ hμ c _ Mc (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq hlo hlt K r r U)) hMc (by positivity)
      hc_cm.1 hc_cm.2 (fun x y => by simpa [PerX] using hc_per (x, y)) (hU_dx_hm U)
    have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hmul
    have hfn : (fun q => (-1 : ℝ) * (c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) =
        fun q => -(c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) := funext fun _ => by ring
    rw [hfn, abs_neg, abs_one, one_mul] at hneg
    exact hhm_mono (by positivity) (le_of_eq (by ring)) hneg
  have htrans_hm_bd : ∀ (c : ℝ × ℝ → ℝ) (Mc : ℝ), 0 ≤ Mc → PerX 1 c → ContinuousOn c ((univ : Set ℝ) ×ˢ P.E) →
      HmLe 1 P r c Mc → ∀ U : TorusGal a_f K r,
        HmLe 1 P r (fun q => -(c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1))
          ((C_alg * Mc * ((K + 1 : ℕ) : ℝ)) * √(torusGalNormSq hlo hlt K r r U)) := fun c Mc hMc hc_per hc_cont hc_hm U => by
    have hdx_per : PerXRaw (1 : ℕ) (fun q => deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) := fun q => by
      change deriv (fun x => torusGalSynth a_f K r U (x, q.2)) (q.1 + 2 * π * (1 : ℕ)) =
        deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1
      rw [Nat.cast_one, dx_torusGalSynth hlo K hr1 U (q.1 + 2 * π * 1, q.2), dx_torusGalSynth hlo K hr1 U q]
      exact torusGalSynth_perX a_f K r (torusGalDxCLM a_f K r U) q
    have hdx_cont : ContinuousOn (fun q => deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) :=
      (torusGalSynth_continuousOn hlo hlt K hr1 (torusGalDxCLM a_f K r U)).congr fun q _ => dx_torusGalSynth hlo K hr1 U q
    have hmul_raw := hAlg 1 le_rfl c _ Mc (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq hlo hlt K r r U))
      hMc (by positivity) (fun q => by simpa [PerX, Nat.cast_one] using hc_per q)
      (hE_eq ▸ hc_cont) (by simpa [Nat.cast_one] using hhm_to_raw hc_hm)
      hdx_per hdx_cont (by simpa [Nat.cast_one] using hhm_to_raw (hU_dx_hm U))
    have hmul : HmLe 1 P r (fun q => c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)
        (C_alg * Mc * (((K + 1 : ℕ) : ℝ) * √(torusGalNormSq hlo hlt K r r U))) := by
      refine ⟨?_, ?_⟩
      · rw [cylMeasure_eq_cylMeas, hlo_eq, hhi_eq]; simpa [Nat.cast_one] using hmul_raw.1
      · change hmSqRaw 1 P.lo P.hi r r _ ≤ _; rw [hlo_eq, hhi_eq]; simpa [Nat.cast_one] using hmul_raw.2
    have hneg := Nonlinear.HmLe_smul (-1 : ℝ) hmul
    have hfn : (fun q => (-1 : ℝ) * (c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) =
        fun q => -(c q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) := funext fun _ => by ring
    rw [hfn, abs_neg, abs_one, one_mul] at hneg
    exact hhm_mono (by positivity) (le_of_eq (by ring)) hneg
  have hU_cm2 : ∀ U : TorusGal a_f K r,
      CmLe P 2 (torusGalSynth a_f K r U) (C_sob2 * √(torusGalNormSq hlo hlt K r r U)) := fun U =>
    hSob2 μ hμ _ _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U)
      (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U)
      (Nonlinear.HmLe_mono_m (by omega : 2 + 2 ≤ r) (hU_hm U))
  have hR_lin : ∀ s ∈ Icc (-T) 0, ∀ (U V : TorusGal a_f K r) (t : ℝ) (q : ℝ × ℝ), q.2 ∈ P.E →
      R1Op ϱ d₀ d₁ P (D.Z1 s) (fun p => torusGalSynth a_f K r U p + t * torusGalSynth a_f K r V p) q =
        R1Op ϱ d₀ d₁ P (D.Z1 s) (torusGalSynth a_f K r U) q + t * R1Op ϱ d₀ d₁ P (D.Z1 s) (torusGalSynth a_f K r V) q ∧
      R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (fun p => torusGalSynth a_f K r U p + t * torusGalSynth a_f K r V p) q =
        R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (torusGalSynth a_f K r U) q +
          t * R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (torusGalSynth a_f K r V) q := fun s hs U V t q hq =>
    R1Op_R2Op_linear ϱ hlo hlt hP hlo_eq hhi_eq
      ((D.hZ s hs).1.of_le (by norm_cast; omega))
      ((D.hZ1 s hs).1.of_le (by norm_cast; omega))
      (fun l hl p hp => ((D.hZ1 s hs).2.1 l (by omega) p hp).trans (by linarith [hDδ.trans hεlin_32]))
      (D.Φ s) (torusGalSynth a_f K r U) (torusGalSynth a_f K r V) t
      (hU_cm2 U).1 ⟨_, (hU_cm2 U).2⟩ (hU_cm2 V).1 ⟨_, (hU_cm2 V).2⟩
      (fun p hp l hl => ((D.hZ s hs).2.1 l (by omega) p ⟨trivial, hp⟩).trans hDδ_ext) q hq
  -- Assemble `A_K(s)` as the sum of `flatLTGalCLM` + 5 `torusGalOpCLM`s for `s ∈ Icc (-T) 0`:
  let A_K : ℝ → (TorusGal a_f K r →L[ℝ] TorusGal a_f K r) := fun s =>
    if hs : s ∈ Icc (-T) 0 then
      flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 +
      torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2
        (fun f q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1))
        (C_mul * (C_lin * D.δ) * ((K + 1 : ℕ) : ℝ)) (by positivity)
        (htrans_add _) (htrans_smul _)
        (htrans_cm_bd _ _ (by positivity) (hlin_s s hs).1.1 (hlin_s s hs).1.2) +
      torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2
        (fun f q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1))
        (C_mul * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * ((K + 1 : ℕ) : ℝ)) (by positivity)
        (htrans_add _) (htrans_smul _)
        (htrans_cm_bd _ _ (by positivity) (hlin_s s hs).2.1.1 (hlin_s s hs).2.1.2) +
      torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2
        (fun f q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1))
        (C_alg * D.M_cr * ((K + 1 : ℕ) : ℝ)) (by positivity)
        (htrans_add _) (htrans_smul _)
        (htrans_hm_bd _ _ hMcr0 (D.hcr s hs).1 (D.hcr s hs).2.2.1.1.continuousOn (D.hcr s hs).2.2.2) +
      torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2
        (R1Op ϱ d₀ d₁ P (D.Z1 s)) (C_lin * D.δ) (by positivity)
        (fun U V q hq => by
          have hfn : torusGalSynth a_f K r (U + V) = fun p => torusGalSynth a_f K r U p + 1 * torusGalSynth a_f K r V p :=
            funext fun p => by rw [torusGalSynth_add hlo hlt K hr1, one_mul]
          have h := (hR_lin s hs U V 1 q hq).1; rw [one_mul] at h; rw [hfn]; exact h)
        (fun t U q hq => by
          have hfn : torusGalSynth a_f K r (t • U) = fun p => torusGalSynth a_f K r 0 p + t * torusGalSynth a_f K r U p :=
            funext fun p => by rw [torusGalSynth_zero hlo K hr1, torusGalSynth_smul hlo K hr1, zero_add]
          have h0 : R1Op ϱ d₀ d₁ P (D.Z1 s) (torusGalSynth a_f K r 0) q = 0 := by
            have h2 := (hR_lin s hs 0 0 1 q hq).1
            have h2fn : (fun p => torusGalSynth a_f K r 0 p + 1 * torusGalSynth a_f K r 0 p) = torusGalSynth a_f K r 0 :=
              funext fun p => by rw [torusGalSynth_zero hlo K hr1]; ring
            rw [h2fn, one_mul] at h2; linarith
          have h := (hR_lin s hs 0 U t q hq).1; rw [h0, zero_add] at h; rw [hfn]; exact h)
        (fun U => ((hlin_s s hs).2.2 _ _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U)
          (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U) (hU_hm U)).1 r _ le_rfl (Real.sqrt_nonneg _) (hU_hm U) |>.1) +
      torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2
        (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s)) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) (by positivity)
        (fun U V q hq => by
          have hfn : torusGalSynth a_f K r (U + V) = fun p => torusGalSynth a_f K r U p + 1 * torusGalSynth a_f K r V p :=
            funext fun p => by rw [torusGalSynth_add hlo hlt K hr1, one_mul]
          have h := (hR_lin s hs U V 1 q hq).2; rw [one_mul] at h; rw [hfn]; exact h)
        (fun t U q hq => by
          have hfn : torusGalSynth a_f K r (t • U) = fun p => torusGalSynth a_f K r 0 p + t * torusGalSynth a_f K r U p :=
            funext fun p => by rw [torusGalSynth_zero hlo K hr1, torusGalSynth_smul hlo K hr1, zero_add]
          have h0 : R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (torusGalSynth a_f K r 0) q = 0 := by
            have h2 := (hR_lin s hs 0 0 1 q hq).2
            have h2fn : (fun p => torusGalSynth a_f K r 0 p + 1 * torusGalSynth a_f K r 0 p) = torusGalSynth a_f K r 0 :=
              funext fun p => by rw [torusGalSynth_zero hlo K hr1]; ring
            rw [h2fn, one_mul] at h2; linarith
          have h := (hR_lin s hs 0 U t q hq).2; rw [h0, zero_add] at h; rw [hfn]; exact h)
        (fun U => ((hlin_s s hs).2.2 _ _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U)
          (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U) (hU_hm U)).1 r _ le_rfl (Real.sqrt_nonneg _) (hU_hm U) |>.2)
    else 0
  -- Exact evaluation formula for `A_K s U`:
  have hAK_eq : ∀ s ∈ Icc (-T) 0, ∀ U : TorusGal a_f K r,
      let f := torusGalSynth a_f K r U
      A_K s U =
        flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => f (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) f)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) f)) := fun s hs U => by
    dsimp only [A_K]; simp only [hs, ↓reduceDIte]
    change flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U +
        torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2 _ _ _ _ _ _ U +
        torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2 _ _ _ _ _ _ U +
        torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2 _ _ _ _ _ _ U +
        torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2 _ _ _ _ _ _ U +
        torusGalOpCLM hlo hlt hP hlo_eq hhi_eq K r hr2 _ _ _ _ _ _ U = _
    simp only [torusGalOpCLM_apply]
    have hdx_per : PerX 1 (fun q => deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) := fun q => by
      change deriv (fun x => torusGalSynth a_f K r U (x, q.2)) (q.1 + 2 * π * 1) =
        deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1
      rw [dx_torusGalSynth hlo K hr1 U (q.1 + 2 * π * 1, q.2), dx_torusGalSynth hlo K hr1 U q]
      exact torusGalSynth_perX a_f K r (torusGalDxCLM a_f K r U) q
    have hdx_cont : ContinuousOn (fun q => deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ P.E) := by
      rw [hE_eq]
      exact (torusGalSynth_continuousOn hlo hlt K hr1 (torusGalDxCLM a_f K r U)).congr fun q _ => dx_torusGalSynth hlo K hr1 U q
    have h1 := torusGalProj_sobolevRep_eq_of_continuousOn hlo hlt hP hlo_eq hhi_eq K r hr1
      (h := fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) (by positivity)
      (fun q => by change -(c1T ϱ d₀ d₁ P (D.Z1 s) (q.1 + 2 * π * 1, q.2) * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) (q.1 + 2 * π * 1)) = _; have hp := hdx_per q; dsimp only at hp; rw [(hlin_s s hs).1.1 q, hp])
      ((hlin_s s hs).1.2.1.continuousOn.mul hdx_cont).neg
      (htrans_cm_bd _ _ (by positivity) (hlin_s s hs).1.1 (hlin_s s hs).1.2 U) hr2
    have h2 := torusGalProj_sobolevRep_eq_of_continuousOn hlo hlt hP hlo_eq hhi_eq K r hr1
      (h := fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) (by positivity)
      (fun q => by change -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 (q.1 + 2 * π * 1, q.2) * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) (q.1 + 2 * π * 1)) = _; have hp := hdx_per q; dsimp only at hp; rw [(hlin_s s hs).2.1.1 q, hp])
      ((hlin_s s hs).2.1.2.1.continuousOn.mul hdx_cont).neg
      (htrans_cm_bd _ _ (by positivity) (hlin_s s hs).2.1.1 (hlin_s s hs).2.1.2 U) hr2
    have h3 := torusGalProj_sobolevRep_eq_of_continuousOn hlo hlt hP hlo_eq hhi_eq K r hr1
      (h := fun q => -(D.cr s q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) (by positivity)
      (fun q => by change -(D.cr s (q.1 + 2 * π * 1, q.2) * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) (q.1 + 2 * π * 1)) = _; have hp := hdx_per q; dsimp only at hp; rw [(D.hcr s hs).1 q, hp])
      ((D.hcr s hs).2.2.1.1.continuousOn.mul hdx_cont).neg
      (htrans_hm_bd _ _ hMcr0 (D.hcr s hs).1 (D.hcr s hs).2.2.1.1.continuousOn (D.hcr s hs).2.2.2 U) hr2
    rw [h1, h2, h3]; rfl
  -- Uniform `opNorm` bound `M_A`:
  set C_proj := (torusGalProj_norm_le_of_hmLeRaw hlo hlt r hr1).choose
  set C_norm := (sqrt_torusGalNormSq_le_norm hlo hlt K r).choose
  have hCproj_pos : 0 < C_proj := (torusGalProj_norm_le_of_hmLeRaw hlo hlt r hr1).choose_spec.1
  have hCnorm_pos : 0 < C_norm := (sqrt_torusGalNormSq_le_norm hlo hlt K r).choose_spec.1
  let M_A : ℝ := ‖flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1‖ +
    C_proj * ((C_mul * (C_lin * D.δ) * ((K + 1 : ℕ) : ℝ)) * C_norm) +
    C_proj * ((C_mul * (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * ((K + 1 : ℕ) : ℝ)) * C_norm) +
    C_proj * ((C_alg * D.M_cr * ((K + 1 : ℕ) : ℝ)) * C_norm) +
    C_proj * ((C_lin * D.δ) * C_norm) +
    C_proj * ((C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ)) * C_norm)
  have hMA_nn : 0 ≤ M_A := by dsimp only [M_A]; have := D.hδ0; have := D.hδr0; have := D.hΛ0; have := D.hMcr0; positivity
  have hAK_bd : ∀ s ∈ Icc (-T) 0, ‖A_K s‖ ≤ M_A := fun s hs => by
    dsimp only [A_K]; simp only [hs, ↓reduceDIte]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add le_rfl (torusGalOpCLM_opNorm_le ..)))
        (torusGalOpCLM_opNorm_le ..))) (torusGalOpCLM_opNorm_le ..)))
      (torusGalOpCLM_opNorm_le ..))) (torusGalOpCLM_opNorm_le ..))
  -- SOT measurability of `A_K`:
  have hAK_sot : ∀ U : TorusGal a_f K r, AEStronglyMeasurable (fun s => A_K s U) (volume.restrict (Icc (-T) 0)) := fun U => by
    have hcongr : (fun s => A_K s U) =ᵐ[volume.restrict (Icc (-T) 0)] fun s =>
        flatLTGalCLM hlo hlt hP hlo_eq hhi_eq K r hr1 U +
        torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) +
        torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) (torusGalSynth a_f K r U))) +
        torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (torusGalSynth a_f K r U))) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hAK_eq s hs U
    refine AEStronglyMeasurable.congr ?_ hcongr.symm
    have hdx_cont : ContinuousOn (fun q => deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) :=
      (torusGalSynth_continuousOn hlo hlt K hr1 (torusGalDxCLM a_f K r U)).congr fun q _ => dx_torusGalSynth hlo K hr1 U q
    have hm1 : AEStronglyMeasurable (fun s => torusGalProj a_f K r (fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1))) (volume.restrict (Icc (-T) 0)) :=
      aestronglyMeasurable_torusGalProj hlo hlt hr1 hab (by positivity) _
        (fun s hs => ((hE_eq ▸ (hlin_s s hs).1.2.1.continuousOn).mul hdx_cont).neg)
        (fun s hs => hhm_to_raw (htrans_cm_bd _ _ (by positivity) (hlin_s s hs).1.1 (hlin_s s hs).1.2 U))
        (fun q hq => ((D.hc1_meas q (hE_eq.symm ▸ hq)).mul aestronglyMeasurable_const).neg)
    have hm2 : AEStronglyMeasurable (fun s => torusGalProj a_f K r (fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1))) (volume.restrict (Icc (-T) 0)) :=
      aestronglyMeasurable_torusGalProj hlo hlt hr1 hab (by positivity) _
        (fun s hs => ((hE_eq ▸ (hlin_s s hs).2.1.2.1.continuousOn).mul hdx_cont).neg)
        (fun s hs => hhm_to_raw (htrans_cm_bd _ _ (by positivity) (hlin_s s hs).2.1.1 (hlin_s s hs).2.1.2 U))
        (fun q hq => ((D.hc2_meas q (hE_eq.symm ▸ hq)).mul aestronglyMeasurable_const).neg)
    have hm3 : AEStronglyMeasurable (fun s => torusGalProj a_f K r (fun q => -(D.cr s q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1))) (volume.restrict (Icc (-T) 0)) :=
      aestronglyMeasurable_torusGalProj hlo hlt hr1 hab (by positivity) _
        (fun s hs => ((hE_eq ▸ (D.hcr s hs).2.2.1.1.continuousOn).mul hdx_cont).neg)
        (fun s hs => hhm_to_raw (htrans_hm_bd _ _ hMcr0 (D.hcr s hs).1 (D.hcr s hs).2.2.1.1.continuousOn (D.hcr s hs).2.2.2 U))
        (fun q hq => ((D.hcr_meas q (hE_eq.symm ▸ hq)).mul aestronglyMeasurable_const).neg)
    have hm4 : AEStronglyMeasurable (fun s => torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) (torusGalSynth a_f K r U)))) (volume.restrict (Icc (-T) 0)) :=
      aestronglyMeasurable_torusGalProj hlo hlt hr1 hab (M := C_lin * D.δ * √(torusGalNormSq hlo hlt K r r U)) (by positivity) _
        (fun s hs => by
          have hb : HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) (torusGalSynth a_f K r U)) (C_lin * D.δ * √(torusGalNormSq hlo hlt K r r U)) :=
            ((hlin_s s hs).2.2 _ _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U)
              (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U) (hU_hm U)).1 r _ le_rfl (Real.sqrt_nonneg _) (hU_hm U) |>.1
          have hb2 := Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hb)
          rw [← hE_eq]; exact (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hb2).2.1)
        (fun s hs => by
          have hb : HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) (torusGalSynth a_f K r U)) (C_lin * D.δ * √(torusGalNormSq hlo hlt K r r U)) :=
            ((hlin_s s hs).2.2 _ _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U)
              (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U) (hU_hm U)).1 r _ le_rfl (Real.sqrt_nonneg _) (hU_hm U) |>.1
          have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * D.δ * √(torusGalNormSq hlo hlt K r r U)) (by positivity)
            (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hb)
          exact hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep))
        (fun q hq => D.hR1_meas _ (torusGalSynth_perX a_f K r U) (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U)
          ⟨_, hU_hm U⟩ q (hE_eq.symm ▸ hq))
    have hm5 : AEStronglyMeasurable (fun s => torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (torusGalSynth a_f K r U)))) (volume.restrict (Icc (-T) 0)) :=
      aestronglyMeasurable_torusGalProj hlo hlt hr1 hab (M := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq hlo hlt K r r U)) (by positivity) _
        (fun s hs => by
          have hb : HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (torusGalSynth a_f K r U)) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq hlo hlt K r r U)) :=
            ((hlin_s s hs).2.2 _ _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U)
              (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U) (hU_hm U)).1 r _ le_rfl (Real.sqrt_nonneg _) (hU_hm U) |>.2
          have hb2 := Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hb)
          rw [← hE_eq]; exact (sobolevRep_spec (N := 1) le_rfl hPs (by positivity) hb2).2.1)
        (fun s hs => by
          have hb : HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (torusGalSynth a_f K r U)) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq hlo hlt K r r U)) :=
            ((hlin_s s hs).2.2 _ _ (Real.sqrt_nonneg _) (torusGalSynth_perX a_f K r U)
              (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U) (hU_hm U)).1 r _ le_rfl (Real.sqrt_nonneg _) (hU_hm U) |>.2
          have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq hlo hlt K r r U)) (by positivity)
            (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hb)
          exact hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep))
        (fun q hq => D.hR2_meas _ (torusGalSynth_perX a_f K r U) (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U)
          ⟨_, hU_hm U⟩ q (hE_eq.symm ▸ hq))
    exact ((((aestronglyMeasurable_const.add hm1).add hm2).add hm3).add hm4).add hm5
  -- `IsOddTorusGal` preservation of `A_K`:
  have hAK_odd : ∀ s ∈ Icc (-T) 0, ∀ U : TorusGal a_f K r, IsOddTorusGal a_f K r U → IsOddTorusGal a_f K r (A_K s U) := fun s hs U hU => by
    rw [hAK_eq s hs U]
    have hf_odd : OddGraph (torusGalSynth a_f K r U) := isOddTorusGal_oddGraph a_f K r hU
    have hf_per : PerX 1 (torusGalSynth a_f K r U) := torusGalSynth_perX a_f K r U
    have hdx_ev : ∀ q : ℝ × ℝ, deriv (fun x => torusGalSynth a_f K r U (x, (-q).2)) (-q).1 =
        deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1 := fun q => by
      have hfn : (fun x => torusGalSynth a_f K r U (x, (-q).2)) = fun x => -torusGalSynth a_f K r U (-x, q.2) :=
        funext fun x => by have := hf_odd (-x, q.2); simpa [Prod.neg_mk] using this
      rw [hfn]
      have h1 := deriv_comp_neg (fun x => torusGalSynth a_f K r U (x, q.2)) (-q).1
      rw [Prod.fst_neg, neg_neg] at h1; rw [deriv.fun_neg, Prod.fst_neg, h1, neg_neg]
    have hdx_cont : ContinuousOn (fun q => deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) ((univ : Set ℝ) ×ˢ symE a_f (π - a_f)) :=
      (torusGalSynth_continuousOn hlo hlt K hr1 (torusGalDxCLM a_f K r U)).congr fun q _ => dx_torusGalSynth hlo K hr1 U q
    have hdx_per : PerX 1 (fun q => deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1) := fun q => by
      change deriv (fun x => torusGalSynth a_f K r U (x, q.2)) (q.1 + 2 * π * 1) =
        deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1
      rw [dx_torusGalSynth hlo K hr1 U (q.1 + 2 * π * 1, q.2), dx_torusGalSynth hlo K hr1 U q]
      exact torusGalSynth_perX a_f K r (torusGalDxCLM a_f K r U) q
    have hops := torusOps_odd ϱ hd₀ hd₀' h01 hP ((D.hΦ s hs).1.of_le (by norm_cast; omega)) (D.hΦ s hs).2.2.2
      (D.hZ s hs).2.2.2 (D.hZ1 s hs).2.2.2.1 (cr := (0 : ℝ × ℝ → ℝ)) (fun _ => neg_zero.symm) hf_odd
    have h0 := flatLTGalCLM_odd hlo hlt hP hlo_eq hhi_eq (hF.U_odd μ hμ) hr1 hU
    have h1 := torusGalProj_odd hlo hlt (K := K) hr1
      (f := fun q => -(c1T ϱ d₀ d₁ P (D.Z1 s) q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) (by positivity)
      (fun q => by change -(c1T ϱ d₀ d₁ P (D.Z1 s) (q.1 + 2 * π * 1, q.2) * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) (q.1 + 2 * π * 1)) = _; have hp := hdx_per q; dsimp only at hp; rw [(hlin_s s hs).1.1 q, hp])
      (fun q => by change -(c1T ϱ d₀ d₁ P (D.Z1 s) (-q) * deriv (fun x => torusGalSynth a_f K r U (x, (-q).2)) (-q).1) = _; rw [hops.2.2.2.2.2.2.1 q, hdx_ev q]; ring)
      ((hE_eq ▸ (hlin_s s hs).1.2.1.continuousOn).mul hdx_cont).neg
      (hhm_to_raw (htrans_cm_bd _ _ (by positivity) (hlin_s s hs).1.1 (hlin_s s hs).1.2 U))
    have h2 := torusGalProj_odd hlo hlt (K := K) hr1
      (f := fun q => -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) (by positivity)
      (fun q => by change -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 (q.1 + 2 * π * 1, q.2) * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) (q.1 + 2 * π * 1)) = _; have hp := hdx_per q; dsimp only at hp; rw [(hlin_s s hs).2.1.1 q, hp])
      (fun q => by change -(c2T ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) 0 (-q) * deriv (fun x => torusGalSynth a_f K r U (x, (-q).2)) (-q).1) = _; rw [hops.2.2.2.2.2.2.2.1 q, hdx_ev q]; ring)
      ((hE_eq ▸ (hlin_s s hs).2.1.2.1.continuousOn).mul hdx_cont).neg
      (hhm_to_raw (htrans_cm_bd _ _ (by positivity) (hlin_s s hs).2.1.1 (hlin_s s hs).2.1.2 U))
    have h3 := torusGalProj_odd hlo hlt (K := K) hr1
      (f := fun q => -(D.cr s q * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) q.1)) (by positivity)
      (fun q => by change -(D.cr s (q.1 + 2 * π * 1, q.2) * deriv (fun x => torusGalSynth a_f K r U (x, q.2)) (q.1 + 2 * π * 1)) = _; have hp := hdx_per q; dsimp only at hp; rw [(D.hcr s hs).1 q, hp])
      (fun q => by change -(D.cr s (-q) * deriv (fun x => torusGalSynth a_f K r U (x, (-q).2)) (-q).1) = _; rw [(D.hcr s hs).2.1 q, hdx_ev q]; ring)
      ((hE_eq ▸ (D.hcr s hs).2.2.1.1.continuousOn).mul hdx_cont).neg
      (hhm_to_raw (htrans_hm_bd _ _ hMcr0 (D.hcr s hs).1 (D.hcr s hs).2.2.1.1.continuousOn (D.hcr s hs).2.2.2 U))
    have hRper := R1Op_R2Op_perX ϱ hlo hlt hP hlo_eq hhi_eq
      ((D.hΦ s hs).1.of_le (by norm_cast; omega)) (D.hΦ s hs).2.2.1
      (D.hZ s hs).2.2.1 (D.hZ1 s hs).2.2.1 hf_per
    have h4 : IsOddTorusGal a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R1Op ϱ d₀ d₁ P (D.Z1 s) (torusGalSynth a_f K r U)))) := by
      have hb : HmLe 1 P r (R1Op ϱ d₀ d₁ P (D.Z1 s) (torusGalSynth a_f K r U)) (C_lin * D.δ * √(torusGalNormSq hlo hlt K r r U)) :=
        ((hlin_s s hs).2.2 _ _ (Real.sqrt_nonneg _) hf_per (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U) (hU_hm U)).1 r _ le_rfl (Real.sqrt_nonneg _) (hU_hm U) |>.1
      have hb2 := Nonlinear.HmLe_mono_m hr2 hb
      have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * D.δ * √(torusGalNormSq hlo hlt K r r U)) (by positivity)
        (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hb)
      have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * D.δ * √(torusGalNormSq hlo hlt K r r U)) (by positivity)
        (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hb2)
      exact torusGalProj_odd hlo hlt hr1 (Af := C_lin * D.δ * √(torusGalNormSq hlo hlt K r r U)) (by positivity)
        (by simpa [Nat.cast_one] using hsp.1)
        (sobolevRep_oddGraph hP (by positivity) hRper.1 hb2 hops.2.2.2.2.2.2.2.2.1)
        (by rw [← hE_eq]; exact hsp.2.1)
        (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep))
    have h5 : IsOddTorusGal a_f K r (torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (torusGalSynth a_f K r U)))) := by
      have hb : HmLe 1 P r (R2Op ϱ d₀ d₁ P (D.Φ s) (D.Z s) (D.Z1 s) (torusGalSynth a_f K r U)) (C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq hlo hlt K r r U)) :=
        ((hlin_s s hs).2.2 _ _ (Real.sqrt_nonneg _) hf_per (hE_eq.symm ▸ torusGalSynth_continuousOn hlo hlt K hr1 U) (hU_hm U)).1 r _ le_rfl (Real.sqrt_nonneg _) (hU_hm U) |>.2
      have hb2 := Nonlinear.HmLe_mono_m hr2 hb
      have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq hlo hlt K r r U)) (by positivity)
        (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hb)
      have hsp := sobolevRep_spec (N := 1) le_rfl hPs (A := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq hlo hlt K r r U)) (by positivity)
        (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hb2)
      exact torusGalProj_odd hlo hlt hr1 (Af := C_lin * (D.δ ^ 2 + D.δ_rem + D.Λ) * √(torusGalNormSq hlo hlt K r r U)) (by positivity)
        (by simpa [Nat.cast_one] using hsp.1)
        (sobolevRep_oddGraph hP (by positivity) hRper.2 hb2 hops.2.2.2.2.2.2.2.2.2.1)
        (by rw [← hE_eq]; exact hsp.2.1)
        (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep))
    exact isOddTorusGal_add hlo hlt K hr1 (isOddTorusGal_add hlo hlt K hr1 (isOddTorusGal_add hlo hlt K hr1
      (isOddTorusGal_add hlo hlt K hr1 (isOddTorusGal_add hlo hlt K hr1 h0 h1) h2) h3) h4) h5
  refine ⟨A_K, M_A, hMA_nn, hAK_bd, hAK_sot, hAK_eq, hAK_odd, hlin_s, fun F M_F hMF hF_s hF_meas => ?_⟩
  -- Solve the mild ODE on `Icc (-T) 0` AND show `IsOddTorusGal` via closed invariant submodule!
  let F_K : ℝ → TorusGal a_f K r := fun s => torusGalProj a_f K r (sobolevRep 1 (stripOfTorus P) (F s))
  have hFK_meas : AEStronglyMeasurable F_K (volume.restrict (Icc (-T) 0)) :=
    aestronglyMeasurable_torusGalProj hlo hlt hr1 hab hMF _
      (fun s hs => by
        have hb2 := Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using (hF_s s hs).2.2)
        exact hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs hMF hb2).2.1)
      (fun s hs => by
        have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := M_F) hMF
          (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using (hF_s s hs).2.2)
        exact hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep))
      (fun q hq => hF_meas q (hE_eq.symm ▸ hq))
  have hFK_bd : ∀ s ∈ Icc (-T) 0, ‖F_K s‖ ≤ C_proj * M_F := fun s hs => by
    have hb2 := Nonlinear.HmLe_mono_m hr2 (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using (hF_s s hs).2.2)
    have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := M_F) hMF
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using (hF_s s hs).2.2)
    exact (torusGalProj_norm_le_of_hmLeRaw hlo hlt r hr1).choose_spec.2 K _ M_F hMF
      (hE_eq ▸ (sobolevRep_spec (N := 1) le_rfl hPs hMF hb2).2.1)
      (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep))
  have hFK_odd : ∀ s ∈ Icc (-T) 0, IsOddTorusGal a_f K r (F_K s) := fun s hs => by
    have hb2 := Nonlinear.HmLe_mono_m hr2 (hF_s s hs).2.2
    have hrep := sobolevRep_hmLe (N := 1) le_rfl hPs hr2 (A := M_F) hMF
      (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using (hF_s s hs).2.2)
    have hsp := sobolevRep_spec (N := 1) le_rfl hPs hMF (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hb2)
    exact torusGalProj_odd hlo hlt hr1 hMF
      (by simpa [Nat.cast_one] using hsp.1)
      (sobolevRep_oddGraph hP hMF (hF_s s hs).1 hb2 (hF_s s hs).2.1)
      (by rw [← hE_eq]; exact hsp.2.1)
      (hhm_to_raw (by simpa [HmLe_stripOfTorus_iff, Nat.cast_one] using hrep))
  exact torusGal_odd_ode_exists_unique hlo hlt K r hr1 hT hMA_nn (mul_nonneg hCproj_pos.le hMF)
    A_K F_K hAK_sot hFK_meas hAK_bd hFK_bd hAK_odd hFK_odd

end SQG.NonlinClose2
