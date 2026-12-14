/-
Quantitative `HmLe N P (m - 1)` continuity of the nonlinear SQG operators (`graphF`,
`transportCoeff`, `linF`, `flatL`, `quadQ`) in the reference data `(lam, Bhat, Φ, Z)` at fixed
`HmGraph N P m u`, plus the compact finite-cover uniformity lemma and the `EarlyPertTendsto` /
`LateRefTendsto` / `ReflSymm` bridges used by `IterJoined.lean` and `PureWave.lean`.

All proofs here have ZERO local `sorry`s and stay strictly upstream of `Sqg/Strip/Nonlinear.lean`.
-/
import Sqg.Strip.NonlinClose.GraphVelContHm
import Sqg.Strip.NonlinClose.LinFEarly
import Sqg.Strip.NonlinClose.JoinFamily
import Sqg.Strip.NonlinClose.QuadLargeLam

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical

noncomputable section

namespace SQG.NonlinClose

open SQG SQG.Cyl SQG.CylWeak SQG.CylAlgebra SQG.MultiVel

/-! ### Section 1: `HmLe` Algebra, `Φ` Composition Continuity, `graphAZ` Continuity, and `dxT` `H^{m-1}` Bound -/

/-- Exact `limUnder` scaling when `g` converges. -/
lemma limUnder_const_mul_of_tendsto {α : Type*} {F : Filter α} [F.NeBot] {t : ℝ}
    {g : α → ℝ} (hg : ∃ L : ℝ, Tendsto g F (𝓝 L)) :
    limUnder F (fun x => t * g x) = t * limUnder F g := by
  obtain ⟨L, hL⟩ := hg
  rw [hL.limUnder_eq, (hL.const_mul t).limUnder_eq]

/-- Pointwise scaling of `Tcut` in its source argument. -/
lemma Tcut_smul (ϱ : GevreyBump) (d lam : ℝ) (P : Profile) (Z q : ℝ × ℝ → ℝ) (t : ℝ) (a : ℝ × ℝ) :
    Tcut ϱ d lam P Z (fun p => t * q p) a = t * Tcut ϱ d lam P Z q a := by
  unfold Tcut
  simp_rw [show ∀ x' y', Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * (t * q (x', y')) / lam =
    t * (Gcut ϱ d ((a.1 - x') / lam, a.2 - y' + Z a - Z (x', y')) * q (x', y') / lam) from fun _ _ => by ring]
  simp_rw [integral_const_mul]

/-- Pointwise scaling of `dxT` in its source argument (when the `k = none` limit exists). -/
lemma dxT_smul (ϱ : GevreyBump) (k : Option ℝ) (lam : ℝ) (P : Profile) (Z q : ℝ × ℝ → ℝ)
    (t : ℝ) (a : ℝ × ℝ)
    (hconv : k = none → ∃ L : ℝ, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z q (x, a.2)) a.1) atTop (𝓝 L)) :
    dxT ϱ k lam P Z (fun p => t * q p) a = t * dxT ϱ k lam P Z q a := by
  cases k with
  | some d =>
    simp only [dxT, Tcut_smul, deriv_const_mul_field]
  | none =>
    simp only [dxT, Tcut_smul, deriv_const_mul_field]
    exact limUnder_const_mul_of_tendsto (hconv rfl)

/-- Pointwise scaling of `linF` in its tangent argument (when the `k = none` `dxT` limit exists). -/
lemma linF_smul (ϱ : GevreyBump) (k : Option ℝ) (P : Profile) (lam Bhat : ℝ)
    (Φ : ℝ × ℝ → ℝ × ℝ) (Z f : ℝ × ℝ → ℝ) (t : ℝ) (a : ℝ × ℝ)
    (hconv : k = none → ∃ L : ℝ, Tendsto (fun d : ℝ =>
      deriv (fun x => Tcut ϱ d lam P Z (fun p => P.p p.2 * f p) (x, a.2)) a.1) atTop (𝓝 L)) :
    linF ϱ k P lam Bhat Φ Z (fun p => t * f p) a = t * linF ϱ k P lam Bhat Φ Z f a := by
  unfold linF
  have h1 : (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2) * (t * f (x, a.2))) =
      fun x => t * (graphAZ ϱ k P lam Bhat Φ Z (x, a.2) * f (x, a.2)) := funext fun _ => by ring
  have h2 : (fun q => P.p q.2 * (t * f q)) = fun q => t * (P.p q.2 * f q) := funext fun _ => by ring
  rw [h1, deriv_const_mul_field, h2, dxT_smul ϱ k lam P Z _ t a hconv]
  ring

/-- Convergence of the `d → ∞` limit defining `dxT ϱ none lam P Z (p * f) a` for small `C²` `Z` and `C¹` periodic `f`. -/
lemma dxT_tendsto_of_c1 (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {N lam : ℝ} (hN : 0 < N) (hlam : 0 < lam)
    {Z f : ℝ × ℝ → ℝ} (hZ_cm : CmLe P 2 (fun p => Z (lam * p.1, p.2)) (stripExtSmallEps hP))
    (hf_per : PerX N f) (hf_c1 : ContDiffOn ℝ 1 f (univ ×ˢ P.E))
    {a : ℝ × ℝ} (ha : a.2 ∈ P.E) :
    ∃ L : ℝ, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z (fun p => P.p p.2 * f p) (x, a.2)) a.1)
      atTop (𝓝 L) := by
  have hq_per : PerX N (fun p => P.p p.2 * f p) := fun p => by dsimp only; rw [hf_per p]
  have hq_c1 : ContDiffOn ℝ 1 (fun p => P.p p.2 * f p) (univ ×ˢ P.E) :=
    (((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul hf_c1
  exact ((dxT_props_of_c1 ϱ hP hN hlam hZ_cm).1 hq_per hq_c1 ha).2.1

/-- `HmLe` Banach algebra multiplication (`3 ≤ m`, `N : ℕ`, `1 ≤ N`) with ZERO continuity or
periodicity hypotheses on `g` or `f` (via `sobolevRep` + `SQG.Cyl.hmLeRaw_mul_hm`). -/
lemma hmLe_mul_hmLe {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 3 ≤ m) :
    ∃ C > 0, ∀ {N : ℕ} {g f : ℝ × ℝ → ℝ} {A B : ℝ},
      1 ≤ N → 0 ≤ A → 0 ≤ B → HmLe N P m g A → HmLe N P m f B →
      HmLe N P m (fun q => g q * f q) (C * A * B) := by
  obtain ⟨C, hC_pos, hMul⟩ := SQG.Cyl.hmLeRaw_mul_hm hP.lo_pos hP.lo_lt_hi hm
  refine ⟨C, hC_pos, fun {N g f A B} hN hA hB hg hf => ?_⟩
  have hg_sp := sobolevRep_spec hN hP hA (hmLe_mono_order (by omega : 2 ≤ m) hg)
  have hf_sp := sobolevRep_spec hN hP hB (hmLe_mono_order (by omega : 2 ≤ m) hf)
  have hg_hm := sobolevRep_hmLe hN hP (by omega : 2 ≤ m) hA hg
  have hf_hm := sobolevRep_hmLe hN hP (by omega : 2 ≤ m) hB hf
  have hprod_raw := hMul N hN (sobolevRep N P g) (sobolevRep N P f) A B hA hB
    hg_sp.1 hg_sp.2.1 ((hmLe_eq_raw N P m _ A).mp hg_hm)
    hf_sp.1 hf_sp.2.1 ((hmLe_eq_raw N P m _ B).mp hf_hm)
  have hprod_hm : HmLe N P m (fun q => sobolevRep N P g q * sobolevRep N P f q) (C * A * B) :=
    (hmLe_eq_raw N P m _ _).mpr hprod_raw
  have hae : (fun q => sobolevRep N P g q * sobolevRep N P f q) =ᵐ[cylMeasure N P]
      (fun q => g q * f q) := by
    filter_upwards [hg_sp.2.2.2, hf_sp.2.2.2] with q h1 h2
    rw [h1, h2]
  exact hmLeJ_congr_ae hae hprod_hm

/-- Horizontal derivative drops `HmLe` order by `1` (`HmLe N P m f A → HmLe N P (m - 1) (dx f) A`). -/
lemma hmLe_dx {P : Profile} (hP : P.IsStrip) {N : ℝ} (hN : 0 < N) {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hper : PerX N f) (hc1 : ContDiffOn ℝ 1 f (univ ×ˢ P.E))
    (hfm : HmLe N P m f A) : HmLe N P (m - 1) (dx f) A := by
  have hm1 : (m - 1) + 1 = m := by omega
  rw [hmLe_eq_raw]
  have hraw : HmLeRaw N P.lo P.hi ((m - 1) + 1) f A := by
    rw [hm1]; exact (hmLe_eq_raw N P m f A).mp hfm
  exact SQG.Cyl.hmLeRaw_dxRaw hN hP.lo_pos hP.lo_lt_hi hper hc1 hraw

/-- `HmLe N P (m - 1)` continuity of `Φ(x, y + Z + u)` in `(Φ, Z)` at fixed `HmLe N P m u η`
(`8 ≤ m`, `1 ≤ N`, `η ≤ 1`, `CmLe P (m + 2) Z_i 1`). -/
lemma hmLe_comp_Φ_diff {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m) :
    ∃ C > 0, ∀ {N Λ η δ : ℝ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {Z₁ Z₂ u : ℝ × ℝ → ℝ},
      1 ≤ N → 0 ≤ Λ → 0 ≤ η → η ≤ 1 → 0 ≤ δ →
      PerX N Φ₁ → PerX N Φ₂ → FieldCmLe (m + 2) Φ₁ Λ → FieldCmLe (m + 2) Φ₂ Λ →
      FieldCmLe (m + 2) (fun p => Φ₁ p - Φ₂ p) δ →
      PerX N Z₁ → PerX N Z₂ → CmLe P (m + 2) Z₁ 1 → CmLe P (m + 2) Z₂ 1 →
      CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) δ →
      HmLe N P m u η →
      HmLe2 N P (m - 1) (fun q =>
        Φ₁ (q.1, q.2 + Z₁ q + u q) - Φ₂ (q.1, q.2 + Z₂ q + u q))
        (C * (1 + Λ) * (1 + √N) * δ) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨C_d, hCd_pos, hDiff⟩ := CylAlgebra.HmCyl_comp_diff hP.lo_pos hP.lo_lt_hi h2π m (by omega) 3 (by norm_num)
  obtain ⟨C_c, hCc_pos, hComp⟩ := cmLe_comp_graph hP (m - 1)
  obtain ⟨C_hm1, hChm1_pos, hHmCm1⟩ := hmLe_of_cmLe hP (m - 1)
  obtain ⟨C_hmm, hChmm_pos, hHmCmm⟩ := hmLe_of_cmLe hP m
  have hE_eq : P.E = cylE P.lo P.hi := profile_E_eq_union hP
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = C_d * (1 + C_hm1) + C_hm1 * C_c + 1 := ⟨_, rfl⟩
  refine ⟨C, by rw [hC_def]; positivity, fun {N Λ η δ Φ₁ Φ₂ Z₁ Z₂ u} hN hΛ hη hη1 hδ
      hΦ₁_per hΦ₂_per hΦ₁_cm hΦ₂_cm hΦdiff_cm hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hZdiff_cm hu_hm => ?_⟩
  have hN_pos : 0 < N := by linarith
  have hPN_ge : 2 * π ≤ 2 * π * N := by nlinarith [Real.pi_pos]
  -- Component-wise helper `hcomp_sc` for a scalar projection `pr : ℝ × ℝ →L[ℝ] ℝ` with `‖pr‖ ≤ 1`:
  have hcomp_sc : ∀ (pr : ℝ × ℝ →L[ℝ] ℝ), ‖pr‖ ≤ 1 →
      HmLe N P (m - 1) (fun q =>
        pr (Φ₁ (q.1, q.2 + Z₁ q + u q)) - pr (Φ₂ (q.1, q.2 + Z₂ q + u q)))
        (C * (1 + Λ) * (1 + √N) * δ) := by
    intro pr hpr
    let φ₁ : ℝ × ℝ → ℝ := fun z => pr (Φ₁ z)
    let φ₂ : ℝ × ℝ → ℝ := fun z => pr (Φ₂ z)
    let dφ : ℝ × ℝ → ℝ := fun z => pr (Φ₁ z - Φ₂ z)
    have hproj_bd : ∀ {F : ℝ × ℝ → ℝ × ℝ} {M : ℝ}, 0 ≤ M → FieldCmLe (m + 2) F M →
        ContDiff ℝ (m + 2 : ℕ) (fun z => pr (F z)) ∧
        ∀ r ≤ m + 2, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun w => pr (F w)) z‖ ≤ M := fun {F M} _ hF => by
      refine ⟨pr.contDiff.comp hF.1, fun r hr z => ?_⟩
      have hcomp_d : iteratedFDeriv ℝ r (fun w => pr (F w)) z =
          pr.compContinuousMultilinearMap (iteratedFDeriv ℝ r F z) :=
        pr.iteratedFDeriv_comp_left ((hF.1.of_le (Nat.cast_le.2 hr)).contDiffAt) le_rfl
      rw [hcomp_d]
      calc ‖pr.compContinuousMultilinearMap (iteratedFDeriv ℝ r F z)‖
          ≤ ‖pr‖ * ‖iteratedFDeriv ℝ r F z‖ := pr.norm_compContinuousMultilinearMap_le _
        _ ≤ 1 * M := mul_le_mul hpr (hF.2 r hr z) (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hφ₂_props := hproj_bd hΛ hΦ₂_cm
    have hdφ_props := hproj_bd hδ hΦdiff_cm
    have hφ₂_per : ∀ x y : ℝ, φ₂ (x + 2 * π * N, y) = φ₂ (x, y) := fun x y => by
      dsimp only [φ₂]; rw [hΦ₂_per (x, y)]
    have hdφ_per : ∀ x y : ℝ, dφ (x + 2 * π * N, y) = dφ (x, y) := fun x y => by
      dsimp only [dφ]; rw [hΦ₁_per (x, y), hΦ₂_per (x, y)]
    have hZ₁_cd : ContDiffOn ℝ (m - 1 : ℕ) Z₁ (univ ×ˢ cylE P.lo P.hi) := by
      rw [← hE_eq]; exact hZ₁_cm.1.of_le (Nat.cast_le.2 (by omega))
    have hZ₁_bd : ∀ r ≤ m - 1, ∀ q ∈ univ ×ˢ cylE P.lo P.hi,
        ‖iteratedFDerivWithin ℝ r Z₁ (univ ×ˢ cylE P.lo P.hi) q‖ ≤ 3 := fun r hr q hq => by
      rw [← hE_eq] at hq ⊢; exact (hZ₁_cm.2 r (by omega) q hq).trans (by norm_num)
    have hZ₂_cd : ContDiffOn ℝ (m - 1 : ℕ) Z₂ (univ ×ˢ cylE P.lo P.hi) := by
      rw [← hE_eq]; exact hZ₂_cm.1.of_le (Nat.cast_le.2 (by omega))
    have hZ₂_bd : ∀ r ≤ m - 1, ∀ q ∈ univ ×ˢ cylE P.lo P.hi,
        ‖iteratedFDerivWithin ℝ r Z₂ (univ ×ˢ cylE P.lo P.hi) q‖ ≤ 3 := fun r hr q hq => by
      rw [← hE_eq] at hq ⊢; exact (hZ₂_cm.2 r (by omega) q hq).trans (by norm_num)
    have hu_cyl : HmCylJ (2 * π * N) P.lo P.hi m m u η := (hmLe_iff_hmCylJ N hP m u η).1 hu_hm
    have h0_cyl : HmCylJ (2 * π * N) P.lo P.hi m m (fun _ => 0) η :=
      (hmLe_iff_hmCylJ N hP m _ η).1 (SQG.Nonlinear.HmLe_zero_fun N P m η)
    -- Term 1: `dφ(x, y + Z₁ + u) - dφ(x, y + Z₁)` via `HmCyl_comp_diff` (`f = u, g = 0`):
    have ht1_cyl := hDiff (2 * π * N) hPN_ge dφ Z₁ u (fun _ => 0) δ η η
      hδ hη (by linarith) hη
      (hdφ_props.1.of_le (Nat.cast_le.2 (by omega))) (fun r hr z => hdφ_props.2 r (by omega) z) hdφ_per
      hZ₁_cd hZ₁_bd (fun x y => hZ₁_per (x, y)) hu_cyl h0_cyl
      (by
        have h := (hmLe_iff_hmCylJ N hP (m - 1) u η).1 (hmLe_mono_order (by omega : m - 1 ≤ m) hu_hm)
        simpa only [sub_zero] using h)
    have ht1 : HmLe N P (m - 1) (fun q => dφ (q.1, q.2 + Z₁ q + u q) - dφ (q.1, q.2 + Z₁ q)) (C_d * δ) := by
      have h := (hmLe_iff_hmCylJ N hP (m - 1) _ _).2 ht1_cyl
      refine hmLe_mono_C' hP (by positivity)
        ((mul_le_mul_of_nonneg_left hη1 (by positivity : 0 ≤ C_d * δ)).trans_eq (mul_one _))
        (hmLe_congr_E' hN_pos hP (fun q _ => by simp only [add_zero]) h)
    -- Term 2: `dφ(x, y + Z₁)` via `cmLe_comp_graph` + `hmLe_of_cmLe`:
    have ht2_cm : CmLe P (m - 1) (fun q => dφ (q.1, q.2 + Z₁ q)) (C_c * δ) :=
      hComp dφ Z₁ δ hδ (hdφ_props.1.of_le (Nat.cast_le.2 (by omega)))
        (fun r hr z => hdφ_props.2 r (by omega) z) (cmLe_mono_order (by omega) hZ₁_cm)
    have ht2 : HmLe N P (m - 1) (fun q => dφ (q.1, q.2 + Z₁ q)) (C_hm1 * √N * (C_c * δ)) :=
      hHmCm1 hN_pos (by positivity) (fun q => by dsimp only; rw [hZ₁_per q, hdφ_per]) ht2_cm
    -- Term 3: `φ₂(x, y + Z₁ + u) - φ₂(x, y + Z₂ + u)`!
    -- Split into `δ ≤ 1 / (C_hmm * √N + 1)` vs large `δ`? Even simpler: scale `Z₁ - Z₂` or apply `HmCyl_comp_diff`
    -- directly to `f = (Z₁ - Z₂) + u`, `g = u` ONLY when `C_hmm * √N * δ ≤ 2`; wait: `Z₁ - Z₂` is ONLY `≤ 2` in `C^{m+2}`!
    -- Even better: write `Z₁ q - Z₂ q` in `H^m`? NO! `CmLe P (m + 2) (Z₁ - Z₂) δ` has `H^m` norm `≤ C_hmm * √N * δ` which could exceed `3`!
    -- So instead set `Z_a := Z₂`, `f := u`, `g := 0`? No: use `t * (Z₁ - Z₂)`? NO, `φ₂` is `C^{m+2}`!
    -- BETTER: subdivide `[0, 1]` into `K` steps `Z_k = Z₂ + (k/K)*(Z₁ - Z₂)` where `(1/K) * C_hmm * √N * δ ≤ 1`!!
    have ht3 : HmLe N P (m - 1) (fun q => φ₂ (q.1, q.2 + Z₁ q + u q) - φ₂ (q.1, q.2 + Z₂ q + u q))
        (C_d * Λ * (C_hm1 * √N * δ)) := by
      let K : ℕ := ⌈C_hmm * √N * δ⌉₊ + 1
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      have hstep_hm_m : HmLe N P m (fun q => (K : ℝ)⁻¹ * (Z₁ q - Z₂ q)) 1 := by
        have h1 : HmLe N P m (fun q => Z₁ q - Z₂ q) (C_hmm * √N * δ) :=
          hHmCmm hN_pos hδ (fun q => by rw [hZ₁_per q, hZ₂_per q]) (cmLe_mono_order (by omega) hZdiff_cm)
        have h2 := SQG.Nonlinear.HmLe_smul (K : ℝ)⁻¹ h1
        refine hmLe_mono_C' hP (by positivity) ?_ h2
        rw [abs_of_pos (inv_pos.2 hK_pos), inv_mul_le_iff₀ hK_pos, mul_one]
        have hceil := Nat.le_ceil (C_hmm * √N * δ)
        dsimp only [K]; push_cast; linarith
      have hstep_hm_m1 : HmLe N P (m - 1) (fun q => (K : ℝ)⁻¹ * (Z₁ q - Z₂ q)) ((K : ℝ)⁻¹ * (C_hm1 * √N * δ)) := by
        have h1 : HmLe N P (m - 1) (fun q => Z₁ q - Z₂ q) (C_hm1 * √N * δ) :=
          hHmCm1 hN_pos hδ (fun q => by rw [hZ₁_per q, hZ₂_per q]) (cmLe_mono_order (by omega) hZdiff_cm)
        have h2 := SQG.Nonlinear.HmLe_smul (K : ℝ)⁻¹ h1
        rwa [abs_of_pos (inv_pos.2 hK_pos)] at h2
      have hstep_j : ∀ j : ℕ, j ≤ K →
          HmLe N P (m - 1) (fun q =>
            φ₂ (q.1, q.2 + (Z₂ q + ((j : ℝ) / (K : ℝ)) * (Z₁ q - Z₂ q)) + u q) -
            φ₂ (q.1, q.2 + Z₂ q + u q))
            (((j : ℝ) / (K : ℝ)) * (C_d * Λ * (C_hm1 * √N * δ))) := by
        intro j
        induction j with
        | zero =>
          intro _; simp only [Nat.cast_zero, zero_div, zero_mul, add_zero, sub_self]
          exact SQG.Nonlinear.HmLe_zero_fun N P (m - 1) 0
        | succ j ih =>
          intro hj
          have hj_le : j ≤ K := by omega
          have hprev := ih hj_le
          let t : ℝ := (j : ℝ) / (K : ℝ)
          have ht0 : 0 ≤ t := by dsimp only [t]; positivity
          have ht1' : t ≤ 1 := by dsimp only [t]; rw [div_le_one hK_pos]; exact_mod_cast hj_le
          let Zt : ℝ × ℝ → ℝ := fun q => Z₂ q + t * (Z₁ q - Z₂ q)
          have hZt_eq : Zt = fun q => (1 - t) * Z₂ q + t * Z₁ q := funext fun q => by dsimp only [Zt]; ring
          have hZt_cm : CmLe P (m - 1) Zt 3 := by
            rw [hZt_eq]
            have h1 := cmLe_const_mul hP (t := 1 - t) (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZ₂_cm)
            have h2 := cmLe_const_mul hP (t := t) (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZ₁_cm)
            have h3 := cmLe_add hP h1 h2
            refine cmLe_mono_C ?_ h3
            rw [abs_of_nonneg (by linarith), abs_of_nonneg ht0]; linarith
          have hZt_cd : ContDiffOn ℝ (m - 1 : ℕ) Zt (univ ×ˢ cylE P.lo P.hi) := by
            rw [← hE_eq]; exact hZt_cm.1
          have hZt_bd : ∀ r ≤ m - 1, ∀ q ∈ univ ×ˢ cylE P.lo P.hi,
              ‖iteratedFDerivWithin ℝ r Zt (univ ×ˢ cylE P.lo P.hi) q‖ ≤ 3 := fun r hr q hq => by
            rw [← hE_eq] at hq ⊢; exact hZt_cm.2 r hr q hq
          have hZt_per : ∀ x y : ℝ, Zt (x + 2 * π * N, y) = Zt (x, y) := fun x y => by
            dsimp only [Zt]; rw [hZ₁_per (x, y), hZ₂_per (x, y)]
          have hf_hm : HmCylJ (2 * π * N) P.lo P.hi m m (fun q => u q + (K : ℝ)⁻¹ * (Z₁ q - Z₂ q)) 2 :=
            (hmLe_iff_hmCylJ N hP m _ 2).1
              (hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_add' hN_pos hP hη zero_le_one hu_hm hstep_hm_m))
          have hg_hm : HmCylJ (2 * π * N) P.lo P.hi m m u 2 :=
            (hmLe_iff_hmCylJ N hP m u 2).1 (hmLe_mono_C' hP hη (by linarith) hu_hm)
          have hfg_cyl : HmCylJ (2 * π * N) P.lo P.hi (m - 1) (m - 1)
              (fun q => (u q + (K : ℝ)⁻¹ * (Z₁ q - Z₂ q)) - u q) ((K : ℝ)⁻¹ * (C_hm1 * √N * δ)) :=
            (hmLe_iff_hmCylJ N hP (m - 1) _ _).1
              (hmLe_congr_E' hN_pos hP (fun q _ => by ring) hstep_hm_m1)
          have hincr_cyl := hDiff (2 * π * N) hPN_ge φ₂ Zt (fun q => u q + (K : ℝ)⁻¹ * (Z₁ q - Z₂ q)) u
            Λ 2 ((K : ℝ)⁻¹ * (C_hm1 * √N * δ)) hΛ (by norm_num) (by norm_num) (by positivity)
            (hφ₂_props.1.of_le (Nat.cast_le.2 (by omega))) (fun r hr z => hφ₂_props.2 r (by omega) z) hφ₂_per
            hZt_cd hZt_bd hZt_per hf_hm hg_hm hfg_cyl
          have hincr := (hmLe_iff_hmCylJ N hP (m - 1) _ _).2 hincr_cyl
          have hadd := hmLe_add' hN_pos hP (by positivity) (by positivity) hincr hprev
          refine hmLe_mono_C' hP (by positivity) (by push_cast; rw [add_div]; ring_nf; exact le_rfl)
            (hmLe_congr_E' hN_pos hP (fun q _ => ?_) hadd)
          have harg : q.2 + Zt q + (u q + (K : ℝ)⁻¹ * (Z₁ q - Z₂ q)) =
              q.2 + (Z₂ q + (((j + 1 : ℕ) : ℝ) / (K : ℝ)) * (Z₁ q - Z₂ q)) + u q := by
            dsimp only [Zt, t]; push_cast; rw [add_div, div_eq_mul_inv]; ring
          rw [harg]; dsimp only [Zt, t]; ring
      have hK := hstep_j K le_rfl
      rw [div_self hK_pos.ne', one_mul] at hK
      exact hmLe_congr_E' hN_pos hP (fun q _ => by congr 2; ext <;> [rfl; ring]) hK
    -- Combine Terms 1, 2, 3:
    have h12 := hmLe_add' hN_pos hP (by positivity) (by positivity) ht1 ht2
    have h123 := hmLe_add' hN_pos hP (by positivity) (by positivity) h12 ht3
    refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun q _ => ?_) h123)
    · rw [hC_def]
      have h1 : C_d * δ + C_hm1 * √N * (C_c * δ) + C_d * Λ * (C_hm1 * √N * δ) =
          (C_d + C_hm1 * C_c * √N + C_d * C_hm1 * Λ * √N) * δ := by ring
      have h2 : (C_d * (1 + C_hm1) + C_hm1 * C_c + 1) * (1 + Λ) * (1 + √N) * δ -
          (C_d + C_hm1 * C_c * √N + C_d * C_hm1 * Λ * √N) * δ =
          (C_d * (√N + Λ + Λ * √N + C_hm1 * (1 + √N + Λ)) + C_hm1 * C_c * (1 + Λ + Λ * √N) + (1 + Λ) * (1 + √N)) * δ := by ring
      have hnn : 0 ≤ (C_d * (√N + Λ + Λ * √N + C_hm1 * (1 + √N + Λ)) + C_hm1 * C_c * (1 + Λ + Λ * √N) + (1 + Λ) * (1 + √N)) * δ := by
        positivity
      linarith
    · dsimp only [φ₂, dφ]
      rw [map_sub]; ring
  exact ⟨hcomp_sc (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ),
         hcomp_sc (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)⟩

/-- Product bound for `CmLe`: `CmLe P k f A → CmLe P k g B → CmLe P k (f * g) (2 ^ k * A * B)`. -/
lemma cmLe_mul {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    ∃ C > 0, ∀ (f g : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      CmLe P k f A → CmLe P k g B → CmLe P k (fun q => f q * g q) (C * A * B) := by
  refine ⟨(2 : ℝ) ^ k, by positivity, fun f g A B hA hB hf hg => ⟨hf.1.mul hg.1, fun i hi q hq => ?_⟩⟩
  have hle := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (n := i) (f := f) (g := g)
    (hf.1.of_le (Nat.cast_le.2 hi)) (hg.1.of_le (Nat.cast_le.2 hi))
    (uniqueDiffOn_univ_prod_E hP) hq le_rfl
  calc ‖iteratedFDerivWithin ℝ i (fun p => f p * g p) (univ ×ˢ P.E) q‖
      ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
          ‖iteratedFDerivWithin ℝ j f (univ ×ˢ P.E) q‖ *
          ‖iteratedFDerivWithin ℝ (i - j) g (univ ×ˢ P.E) q‖ := hle
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj_le : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hf.2 j (by omega) q hq) (hg.2 (i - j) (by omega) q hq) (norm_nonneg _) hA)
          (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ i * (A * B) := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ (2 : ℝ) ^ k * A * B := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (mul_nonneg hA hB)

private lemma continuous_iteratedFDeriv_fst_of_contDiff_prod'' {E F : Type*}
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

private lemma norm_iteratedFDeriv_clm_le_one (L : (ℝ × ℝ) →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {j : ℕ} (hj : 1 ≤ j) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ j (fun x => L x) q‖ ≤ 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ (fun x => L x) = fun _ => L := funext fun _ => L.fderiv
  rw [hfd]
  rcases eq_or_ne r 0 with rfl | hr
  · rw [norm_iteratedFDeriv_zero]; exact hL
  · rw [iteratedFDeriv_const_of_ne hr, Pi.zero_apply, norm_zero]; exact zero_le_one

private lemma cmLe_comp_Φ_diff_H_bound {P : Profile} (hP : P.IsStrip) (k : ℕ)
    {C_e Λ : ℝ} (hCe_pos : 0 < C_e) (hΛ : 0 ≤ Λ)
    {Z1e Z2e d2φ : ℝ × ℝ → ℝ}
    (hZ1e_cd : ContDiff ℝ (k : ℕ) Z1e) (hZ1e_bd : ∀ i ≤ k, ∀ q, ‖iteratedFDeriv ℝ i Z1e q‖ ≤ C_e * 1)
    (hZ2e_cd : ContDiff ℝ (k : ℕ) Z2e) (hZ2e_bd : ∀ i ≤ k, ∀ q, ‖iteratedFDeriv ℝ i Z2e q‖ ≤ C_e * 1)
    (hd2φ_cd : ContDiff ℝ (k + 1 : ℕ) d2φ) (hd2φ_bd : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i d2φ z‖ ≤ Λ) :
    CmLe P k (fun q => ∫ w in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        d2φ (q.1, q.2 + (1 - w.1) * Z2e q + w.1 * Z1e q))
      (((k.factorial : ℝ) * (max (2 * C_e + 1) 1) ^ k) * Λ) := by
  let Bu : ℝ := max (2 * C_e + 1) 1
  have hBu1 : (1 : ℝ) ≤ Bu := le_max_right _ _
  let C_g : ℝ := (k.factorial : ℝ) * Bu ^ k
  have hCg_pos : 0 < C_g := by positivity
  let S2 : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let Fint : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun q w =>
    d2φ (q.1, q.2 + (1 - w.1) * Z2e q + w.1 * Z1e q)
  have hF_joint : ContDiff ℝ (k : ℕ) (fun p : (ℝ × ℝ) × (ℝ × ℝ) => Fint p.1 p.2) := by
    refine (hd2φ_cd.of_le (Nat.cast_le.2 (by omega))).comp ?_
    refine (contDiff_fst.comp contDiff_fst).prodMk ?_
    refine ((contDiff_snd.comp contDiff_fst).add
      ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).mul (hZ2e_cd.comp contDiff_fst))).add
      ((contDiff_fst.comp contDiff_snd).mul (hZ1e_cd.comp contDiff_fst))
  have hF_bd : ∀ w ∈ S2, ∀ i ≤ k, ∀ q : ℝ × ℝ,
      ‖iteratedFDeriv ℝ i (fun x => Fint x w) q‖ ≤ C_g * Λ := fun w hw i hi q => by
    let g_w : ℝ × ℝ → ℝ × ℝ := fun x => (x.1, x.2 + (1 - w.1) * Z2e x + w.1 * Z1e x)
    have hgw_cd : ContDiff ℝ (k : ℕ) g_w :=
      contDiff_fst.prodMk ((contDiff_snd.add (contDiff_const.mul hZ2e_cd)).add (contDiff_const.mul hZ1e_cd))
    have hgw_bd : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j g_w q‖ ≤ Bu := fun j hj1 hji => by
      have hjk : j ≤ k := hji.trans hi
      let g2 : ℝ × ℝ → ℝ := fun x => x.2 + (1 - w.1) * Z2e x + w.1 * Z1e x
      have hg2_cd : ContDiff ℝ (k : ℕ) g2 :=
        (contDiff_snd.add (contDiff_const.mul hZ2e_cd)).add (contDiff_const.mul hZ1e_cd)
      have h1_bd : ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.1) q‖ ≤ 1 :=
        norm_iteratedFDeriv_clm_le_one (ContinuousLinearMap.fst ℝ ℝ ℝ)
          (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) hj1 q
      have h2_bd : ‖iteratedFDeriv ℝ j g2 q‖ ≤ 2 * C_e + 1 := by
        have h2a_bd : ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.2) q‖ ≤ 1 :=
          norm_iteratedFDeriv_clm_le_one (ContinuousLinearMap.snd ℝ ℝ ℝ)
            (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) hj1 q
        have hz1_cd : ContDiff ℝ (j : ℕ) (fun x => w.1 * Z1e x) :=
          contDiff_const.mul (hZ1e_cd.of_le (Nat.cast_le.2 hjk))
        have hz2_cd : ContDiff ℝ (j : ℕ) (fun x => (1 - w.1) * Z2e x) :=
          contDiff_const.mul (hZ2e_cd.of_le (Nat.cast_le.2 hjk))
        have hadd1 : iteratedFDeriv ℝ j g2 q =
            iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.2 + (1 - w.1) * Z2e x) q +
            iteratedFDeriv ℝ j (fun x => w.1 * Z1e x) q :=
          iteratedFDeriv_add_apply (contDiff_snd.add hz2_cd).contDiffAt hz1_cd.contDiffAt
        have hadd2 : iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.2 + (1 - w.1) * Z2e x) q =
            iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.2) q +
            iteratedFDeriv ℝ j (fun x => (1 - w.1) * Z2e x) q :=
          iteratedFDeriv_add_apply contDiff_snd.contDiffAt hz2_cd.contDiffAt
        have hsm1 : ‖iteratedFDeriv ℝ j (fun x => w.1 * Z1e x) q‖ ≤ C_e := by
          rw [show (fun x => w.1 * Z1e x) = w.1 • Z1e from rfl,
            iteratedFDeriv_const_smul_apply ((hZ1e_cd.of_le (Nat.cast_le.2 hjk)).contDiffAt),
            norm_smul, Real.norm_eq_abs, abs_of_nonneg hw.1.1]
          have := mul_le_mul hw.1.2 (hZ1e_bd j hjk q) (norm_nonneg _) zero_le_one
          linarith
        have hsm2 : ‖iteratedFDeriv ℝ j (fun x => (1 - w.1) * Z2e x) q‖ ≤ C_e := by
          rw [show (fun x => (1 - w.1) * Z2e x) = (1 - w.1) • Z2e from rfl,
            iteratedFDeriv_const_smul_apply ((hZ2e_cd.of_le (Nat.cast_le.2 hjk)).contDiffAt),
            norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hw.1.2])]
          have := mul_le_mul (show 1 - w.1 ≤ 1 by linarith [hw.1.1]) (hZ2e_bd j hjk q) (norm_nonneg _) zero_le_one
          linarith
        rw [hadd1, hadd2]
        exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h2a_bd hsm2)) hsm1).trans (by linarith))
      have hprod_le : ‖iteratedFDeriv ℝ j g_w q‖ ≤ max ‖iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.1) q‖
          ‖iteratedFDeriv ℝ j g2 q‖ := by
        refine ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) fun v => ?_
        have hgw_at : ContDiffAt ℝ (j : ℕ) g_w q := (hgw_cd.of_le (Nat.cast_le.2 hjk)).contDiffAt
        have h1eq : ((iteratedFDeriv ℝ j g_w q) v).1 = iteratedFDeriv ℝ j (fun x : ℝ × ℝ => x.1) q v := by
          have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left hgw_at le_rfl
          exact (congrFun (congrArg DFunLike.coe h) v).symm
        have h2eq : ((iteratedFDeriv ℝ j g_w q) v).2 = iteratedFDeriv ℝ j g2 q v := by
          have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left hgw_at le_rfl
          exact (congrFun (congrArg DFunLike.coe h) v).symm
        rw [Prod.norm_def, h1eq, h2eq]
        exact max_le
          ((ContinuousMultilinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
          ((ContinuousMultilinearMap.le_opNorm _ v).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)))
      exact hprod_le.trans (max_le (h1_bd.trans (le_max_right _ _)) (h2_bd.trans (le_max_left _ _)))
    have hle := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (k : ℕ))
      (hd2φ_cd.of_le (Nat.cast_le.2 (by omega))) hgw_cd (by exact_mod_cast hi) q
      (fun l hl => hd2φ_bd l (hl.trans hi) (g_w q))
      (fun l hl1 hli => (hgw_bd l hl1 hli).trans (le_self_pow₀ hBu1 (by omega)))
    have hfac : (i.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
    have hpow : Bu ^ i ≤ Bu ^ k := pow_le_pow_right₀ hBu1 hi
    calc ‖iteratedFDeriv ℝ i (fun x => Fint x w) q‖
        ≤ (i.factorial : ℝ) * Λ * Bu ^ i := hle
      _ ≤ (k.factorial : ℝ) * Λ * Bu ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac hΛ) hpow (by positivity) (by positivity)
      _ = C_g * Λ := by dsimp only [C_g]; ring
  have hS2_meas : MeasurableSet S2 := measurableSet_Icc.prod measurableSet_Icc
  have hS2_vol : volume S2 = 1 := by
    dsimp only [S2]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  have : IsFiniteMeasure (volume.restrict S2) := ⟨by simp [hS2_vol]⟩
  have hdom := SmoothVel.contDiff_integral_of_dominated
    (integrable_const (μ := volume.restrict S2) (C_g * Λ))
    (fun _ => mul_nonneg hCg_pos.le hΛ) k Fint
    (fun w => hF_joint.comp (f := fun x : ℝ × ℝ => (x, w)) (contDiff_id.prodMk contDiff_const))
    (fun l hl p => (continuous_iteratedFDeriv_fst_of_contDiff_prod'' hF_joint l hl p).aestronglyMeasurable)
    (fun l hl => by
      filter_upwards [ae_restrict_mem hS2_meas] with w hw p
      exact hF_bd w hw l hl p)
  exact cmLe_of_contDiff hP hdom.1 fun i hi q _ =>
    (hdom.2 i hi q).trans (by
      rw [setIntegral_const, smul_eq_mul, Measure.real, hS2_vol, ENNReal.toReal_one, one_mul])

/-- `CmLe P k` continuity of `Φ(x, y + Z)` in `(Φ, Z)` (`1 ≤ k + 1`). -/
lemma cmLe_comp_Φ_diff {P : Profile} (hP : P.IsStrip) (k : ℕ) :
    ∃ C > 0, ∀ {Λ δ : ℝ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
      0 ≤ Λ → 0 ≤ δ →
      FieldCmLe (k + 2) Φ₁ Λ → FieldCmLe (k + 2) Φ₂ Λ → FieldCmLe (k + 2) (fun p => Φ₁ p - Φ₂ p) δ →
      CmLe P k Z₁ 1 → CmLe P k Z₂ 1 → CmLe P k (fun q => Z₁ q - Z₂ q) δ →
      CmLe2 P k (fun q => Φ₁ (q.1, q.2 + Z₁ q) - Φ₂ (q.1, q.2 + Z₂ q)) (C * (1 + Λ) * δ) := by
  obtain ⟨C_c, hCc_pos, hComp⟩ := cmLe_comp_graph hP k
  obtain ⟨C_m, hCm_pos, hMul⟩ := cmLe_mul hP k
  obtain ⟨C_e, hCe_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi k
  obtain ⟨C_g, hCg_def⟩ : ∃ x : ℝ, x = (k.factorial : ℝ) * (max (2 * C_e + 1) 1) ^ k := ⟨_, rfl⟩
  have hCg_pos : 0 < C_g := by rw [hCg_def]; positivity
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = C_c + C_m * C_g + 1 := ⟨_, rfl⟩
  refine ⟨C, by rw [hC_def]; positivity, fun {Λ δ Φ₁ Φ₂ Z₁ Z₂} hΛ hδ hΦ₁ hΦ₂ hΦd hZ₁ hZ₂ hZd => ?_⟩
  have hcomp_sc : ∀ (pr : ℝ × ℝ →L[ℝ] ℝ), ‖pr‖ ≤ 1 →
      CmLe P k (fun q => pr (Φ₁ (q.1, q.2 + Z₁ q)) - pr (Φ₂ (q.1, q.2 + Z₂ q))) (C * (1 + Λ) * δ) := by
    intro pr hpr
    have hproj : ∀ {F : ℝ × ℝ → ℝ × ℝ} {M : ℝ}, 0 ≤ M → FieldCmLe (k + 2) F M →
        ContDiff ℝ (k + 2 : ℕ) (fun z => pr (F z)) ∧
        ∀ r ≤ k + 2, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ r (fun w => pr (F w)) z‖ ≤ M := fun {F M} _ hF => by
      refine ⟨pr.contDiff.comp hF.1, fun r hr z => ?_⟩
      change ‖iteratedFDeriv ℝ r (pr ∘ F) z‖ ≤ M
      rw [pr.iteratedFDeriv_comp_left ((hF.1.of_le (Nat.cast_le.2 hr)).contDiffAt) le_rfl]
      exact (pr.norm_compContinuousMultilinearMap_le _).trans
        ((mul_le_mul hpr (hF.2 r hr z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hφ₂ := hproj hΛ hΦ₂
    have hdφ := hproj hδ hΦd
    have ht1 : CmLe P k (fun q => pr (Φ₁ (q.1, q.2 + Z₁ q) - Φ₂ (q.1, q.2 + Z₁ q))) (C_c * δ) :=
      hComp (fun z => pr (Φ₁ z - Φ₂ z)) Z₁ δ hδ (hdφ.1.of_le (Nat.cast_le.2 (by omega)))
        (fun r hr z => hdφ.2 r (by omega) z) hZ₁
    have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
    obtain ⟨Z1e, hZ1e_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi k Z₁ := ⟨_, rfl⟩
    obtain ⟨Z2e, hZ2e_def⟩ : ∃ f : ℝ × ℝ → ℝ, f = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi k Z₂ := ⟨_, rfl⟩
    have hZ1e_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z1e q = Z₁ q := fun q hq => by
      rw [hZ1e_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi k Z₁ (by rwa [← hE_eq])
    have hZ2e_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Z2e q = Z₂ q := fun q hq => by
      rw [hZ2e_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi k Z₂ (by rwa [← hE_eq])
    have hZ1e_p : ContDiff ℝ (k : ℕ) Z1e ∧ ∀ i ≤ k, ∀ q, ‖iteratedFDeriv ℝ i Z1e q‖ ≤ C_e * 1 := by
      rw [hZ1e_def]; exact hExt Z₁ 1 zero_le_one (by rw [← hE_eq]; exact hZ₁.1) (by rw [← hE_eq]; exact hZ₁.2)
    have hZ2e_p : ContDiff ℝ (k : ℕ) Z2e ∧ ∀ i ≤ k, ∀ q, ‖iteratedFDeriv ℝ i Z2e q‖ ≤ C_e * 1 := by
      rw [hZ2e_def]; exact hExt Z₂ 1 zero_le_one (by rw [← hE_eq]; exact hZ₂.1) (by rw [← hE_eq]; exact hZ₂.2)
    let d2φ : ℝ × ℝ → ℝ := fun z => fderiv ℝ (fun w => pr (Φ₂ w)) z (0, 1)
    have hd2φ_cd : ContDiff ℝ (k + 1 : ℕ) d2φ :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp
        ((contDiff_succ_iff_fderiv.1 hφ₂.1).2.2)).of_le (by norm_cast)
    have hd2φ_bd : ∀ i ≤ k, ∀ z : ℝ × ℝ, ‖iteratedFDeriv ℝ i d2φ z‖ ≤ Λ := fun i hi z => by
      have hcd : ContDiff ℝ (i + 1 : ℕ) (fun w => pr (Φ₂ w)) := hφ₂.1.of_le (Nat.cast_le.2 (by omega))
      have heq : iteratedFDeriv ℝ i d2φ z =
          (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).compContinuousMultilinearMap
            (iteratedFDeriv ℝ i (fderiv ℝ (fun w => pr (Φ₂ w))) z) :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).iteratedFDeriv_comp_left
          (((contDiff_succ_iff_fderiv.1 hcd).2.2).contDiffAt) le_rfl
      rw [heq]
      have hL : ‖ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
          change ‖L (0, 1)‖ ≤ 1 * ‖L‖
          have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
          simpa only [h01, one_mul, mul_one] using L.le_opNorm (0, 1)
      calc ‖(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).compContinuousMultilinearMap
              (iteratedFDeriv ℝ i (fderiv ℝ (fun w => pr (Φ₂ w))) z)‖
          ≤ ‖ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))‖ *
              ‖iteratedFDeriv ℝ i (fderiv ℝ (fun w => pr (Φ₂ w))) z‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) (fun w => pr (Φ₂ w)) z‖ := by
            rw [norm_iteratedFDeriv_fderiv]
            exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
        _ ≤ Λ := by rw [one_mul]; exact hφ₂.2 (i + 1) (by omega) z
    let H : ℝ × ℝ → ℝ := fun q => ∫ w in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      d2φ (q.1, q.2 + (1 - w.1) * Z2e q + w.1 * Z1e q)
    have hH_cm : CmLe P k H (C_g * Λ) := by
      rw [hCg_def]
      exact cmLe_comp_Φ_diff_H_bound hP k hCe_pos hΛ hZ1e_p.1 hZ1e_p.2 hZ2e_p.1 hZ2e_p.2 hd2φ_cd hd2φ_bd
    -- Pointwise FTC identity on `univ ×ˢ P.E`: `φ₂(x, y + Z₁) - φ₂(x, y + Z₂) = (Z₁ - Z₂) * H`:
    have hftc : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        pr (Φ₂ (q.1, q.2 + Z₁ q)) - pr (Φ₂ (q.1, q.2 + Z₂ q)) = (Z₁ q - Z₂ q) * H q := fun q hq => by
      have hH_1d : H q = ∫ t in (0 : ℝ)..1, d2φ (q.1, q.2 + (1 - t) * Z₂ q + t * Z₁ q) := by
        dsimp only [H]
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        have hpm := MeasureTheory.integral_prod_mul (μ := volume.restrict (Icc (0 : ℝ) 1))
          (ν := volume.restrict (Icc (0 : ℝ) 1))
          (f := fun t : ℝ => d2φ (q.1, q.2 + (1 - t) * Z2e q + t * Z1e q)) (g := fun _ : ℝ => (1 : ℝ))
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one] at hpm
        have h1 : (∫ w in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, d2φ (q.1, q.2 + (1 - w.1) * Z2e q + w.1 * Z1e q)) =
            ∫ t in (0 : ℝ)..1, d2φ (q.1, q.2 + (1 - t) * Z2e q + t * Z1e q) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          simpa [Real.volume_Icc] using hpm
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod, h1]
        exact intervalIntegral.integral_congr fun t _ => by rw [hZ1e_eq q hq, hZ2e_eq q hq]
      rw [hH_1d, ← intervalIntegral.integral_const_mul]
      let γ : ℝ → ℝ := fun t => pr (Φ₂ (q.1, q.2 + (1 - t) * Z₂ q + t * Z₁ q))
      have hγ_d : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt γ ((Z₁ q - Z₂ q) * d2φ (q.1, q.2 + (1 - t) * Z₂ q + t * Z₁ q)) t := fun t _ => by
        have hpath : HasDerivAt (fun s : ℝ => (q.1, q.2 + (1 - s) * Z₂ q + s * Z₁ q)) (0, Z₁ q - Z₂ q) t := by
          have h1 : HasDerivAt (fun s : ℝ => q.2 + (1 - s) * Z₂ q + s * Z₁ q) (Z₁ q - Z₂ q) t := by
            have hd1 : HasDerivAt (fun s : ℝ => (1 - s) * Z₂ q) (-Z₂ q) t := by
              simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (Z₂ q)
            have hd2 : HasDerivAt (fun s : ℝ => s * Z₁ q) (Z₁ q) t := by
              simpa using (hasDerivAt_id t).mul_const (Z₁ q)
            convert ((hasDerivAt_const t q.2).add hd1).add hd2 using 1; ring
          exact (hasDerivAt_const t q.1).prodMk h1
        have hf := ((hφ₂.1.differentiable (by norm_cast) _).hasFDerivAt).comp_hasDerivAt t hpath
        refine hf.congr_deriv ?_
        have hv : ((0 : ℝ), Z₁ q - Z₂ q) = (Z₁ q - Z₂ q) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hv, map_smul, smul_eq_mul]
      have hcont_i : Continuous (fun t => (Z₁ q - Z₂ q) * d2φ (q.1, q.2 + (1 - t) * Z₂ q + t * Z₁ q)) :=
        continuous_const.mul (hd2φ_cd.continuous.comp (continuous_const.prodMk
          ((continuous_const.add ((continuous_const.sub continuous_id).mul continuous_const)).add
            (continuous_id.mul continuous_const))))
      have hftc' := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_d (hcont_i.intervalIntegrable 0 1)
      rw [hftc']
      dsimp only [γ]; simp
    have ht2 : CmLe P k (fun q => pr (Φ₂ (q.1, q.2 + Z₁ q)) - pr (Φ₂ (q.1, q.2 + Z₂ q))) (C_m * δ * (C_g * Λ)) :=
      cmLe_congr hP (fun q hq => (hftc q hq.2).symm) (hMul (Z₁ - Z₂) H δ (C_g * Λ) hδ (by positivity) hZd hH_cm)
    have hadd := cmLe_add hP ht1 ht2
    refine cmLe_mono_C ?_ (cmLe_congr hP (fun q _ => by rw [map_sub]; ring) hadd)
    rw [hC_def]
    have hdiff : (C_c + C_m * C_g + 1) * (1 + Λ) * δ - (C_c * δ + C_m * δ * (C_g * Λ)) =
        (C_c * Λ + C_m * C_g + (1 + Λ)) * δ := by ring
    have hnn : 0 ≤ (C_c * Λ + C_m * C_g + (1 + Λ)) * δ := by positivity
    linarith
  exact ⟨hcomp_sc (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ),
         hcomp_sc (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)⟩

/-- `CmLe P (m - 1)` continuity of `divΦ lam Φ (q.1, q.2 + Z q)` in `(lam, Φ, Z)` (`m ≥ 2`). -/
lemma cmLe_divΦ_diff {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 2 ≤ m) :
    ∃ C > 0, ∀ {Λ δ : ℝ} {lam₁ lam₂ : ℝ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
      1 ≤ Λ → 0 ≤ δ → |lam₁| ≤ Λ → |lam₂| ≤ Λ → |lam₁ - lam₂| ≤ δ →
      FieldCmLe (m + 2) Φ₁ Λ → FieldCmLe (m + 2) Φ₂ Λ → FieldCmLe (m + 2) (fun p => Φ₁ p - Φ₂ p) δ →
      CmLe P (m - 1) Z₁ 1 → CmLe P (m - 1) Z₂ 1 → CmLe P (m - 1) (fun q => Z₁ q - Z₂ q) δ →
      CmLe P (m - 1) (fun q =>
        divΦ lam₁ Φ₁ (q.1, q.2 + Z₁ q) - divΦ lam₂ Φ₂ (q.1, q.2 + Z₂ q))
        (C * Λ ^ 2 * δ) := by
  obtain ⟨C_c, hCc_pos, hComp⟩ := cmLe_comp_Φ_diff hP (m - 1)
  obtain ⟨C_g, hCg_pos, hCg⟩ := cmLe_comp_graph hP (m - 1)
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = 4 * C_c + C_g + 1 := ⟨_, rfl⟩
  refine ⟨C, by rw [hC_def]; positivity, fun {Λ δ lam₁ lam₂ Φ₁ Φ₂ Z₁ Z₂}
      hΛ hδ hlam₁ hlam₂ hlam_d hΦ₁ hΦ₂ hΦd hZ₁ hZ₂ hZd => ?_⟩
  have hΛ_pos : 0 < Λ := by linarith
  -- Package `DΦ z := (fderiv ℝ Φ z (1, 0), fderiv ℝ Φ z (0, 1))` as a `FieldCmLe (m + 1)` field!
  let DField : (ℝ × ℝ → ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ := fun Φ z =>
    ((fderiv ℝ Φ z (1, 0)).1, (fderiv ℝ Φ z (0, 1)).2)
  have hDF_cm : ∀ {Φ : ℝ × ℝ → ℝ × ℝ} {M : ℝ}, 0 ≤ M → FieldCmLe (m + 2) Φ M →
      FieldCmLe ((m - 1) + 2) (DField Φ) M := fun {Φ M} _ hΦ => by
    have hL1 : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ)))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
        change ‖(L (1, 0)).1‖ ≤ 1 * ‖L‖
        have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        calc ‖(L (1, 0)).1‖ ≤ ‖L (1, 0)‖ := norm_fst_le _
          _ ≤ ‖L‖ * ‖((1 : ℝ), (0 : ℝ))‖ := L.le_opNorm _
          _ = 1 * ‖L‖ := by rw [h10, mul_one, one_mul]
    have hL2 : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ)))‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
        change ‖(L (0, 1)).2‖ ≤ 1 * ‖L‖
        have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        calc ‖(L (0, 1)).2‖ ≤ ‖L (0, 1)‖ := norm_snd_le _
          _ ≤ ‖L‖ * ‖((0 : ℝ), (1 : ℝ))‖ := L.le_opNorm _
          _ = 1 * ‖L‖ := by rw [h01, mul_one, one_mul]
    let L : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ)))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))))
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
      change ‖((T (1, 0)).1, (T (0, 1)).2)‖ ≤ 1 * ‖T‖
      rw [Prod.norm_def, one_mul]
      have h1 : ‖(T (1, 0)).1‖ ≤ ‖T‖ := by
        have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ)))).le_opNorm T
        exact h.trans ((mul_le_mul_of_nonneg_right hL1 (norm_nonneg T)).trans_eq (one_mul _))
      have h2 : ‖(T (0, 1)).2‖ ≤ ‖T‖ := by
        have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ)))).le_opNorm T
        exact h.trans ((mul_le_mul_of_nonneg_right hL2 (norm_nonneg T)).trans_eq (one_mul _))
      exact max_le h1 h2
    have hfd_cd : ContDiff ℝ ((m - 1) + 2 : ℕ) (fderiv ℝ Φ) := by
      have h1 : ContDiff ℝ ((((m - 1) + 2) + 1 : ℕ) : WithTop ℕ∞) Φ :=
        hΦ.1.of_le (Nat.cast_le.2 (by omega))
      exact (contDiff_succ_iff_fderiv.1 h1).2.2
    refine ⟨L.contDiff.comp hfd_cd, fun i hi z => ?_⟩
    change ‖iteratedFDeriv ℝ i (L ∘ fderiv ℝ Φ) z‖ ≤ M
    rw [L.iteratedFDeriv_comp_left ((hfd_cd.of_le (Nat.cast_le.2 hi)).contDiffAt) le_rfl]
    calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ Φ) z)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ Φ) z‖ := L.norm_compContinuousMultilinearMap_le _
      _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) Φ z‖ := by
          rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ ≤ M := by rw [one_mul]; exact hΦ.2 (i + 1) (by omega) z
  have hDF_sub : (fun z => DField Φ₁ z - DField Φ₂ z) = DField (fun z => Φ₁ z - Φ₂ z) := by
    ext z <;> dsimp only [DField, Prod.fst_sub, Prod.snd_sub]
    · rw [show (fun w => Φ₁ w - Φ₂ w) = Φ₁ - Φ₂ from rfl,
          fderiv_sub (hΦ₁.1.differentiable (by norm_cast) z) (hΦ₂.1.differentiable (by norm_cast) z)]
      simp
    · rw [show (fun w => Φ₁ w - Φ₂ w) = Φ₁ - Φ₂ from rfl,
          fderiv_sub (hΦ₁.1.differentiable (by norm_cast) z) (hΦ₂.1.differentiable (by norm_cast) z)]
      simp
  have hD_diff := hComp hΛ_pos.le hδ (hDF_cm hΛ_pos.le hΦ₁) (hDF_cm hΛ_pos.le hΦ₂)
    (by rw [hDF_sub]; exact hDF_cm hδ hΦd) hZ₁ hZ₂ hZd
  have hD1_cm : CmLe P (m - 1) (fun q => (DField Φ₂ (q.1, q.2 + Z₂ q)).1) (C_g * Λ) := by
    have hDF2 := hDF_cm hΛ_pos.le hΦ₂
    refine hCg (fun z => (DField Φ₂ z).1) Z₂ Λ hΛ_pos.le
      ((hDF2.1.fst).of_le (Nat.cast_le.2 (by omega))) (fun r hr z => ?_) hZ₂
    have hcomp_d : iteratedFDeriv ℝ r (fun w => (DField Φ₂ w).1) z =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).compContinuousMultilinearMap (iteratedFDeriv ℝ r (DField Φ₂) z) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left
        ((hDF2.1.of_le (Nat.cast_le.2 (show r ≤ (m - 1) + 2 by omega))).contDiffAt) le_rfl
    rw [hcomp_d]
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (hDF2.2 r (by omega) z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  -- `divΦ lam₁ Φ₁ (q.1, q.2 + Z₁ q) - divΦ lam₂ Φ₂ (q.1, q.2 + Z₂ q)
  --   = lam₁ * (D1₁ - D1₂) + (lam₁ - lam₂) * D1₂ + (D2₁ - D2₂)`!
  have ht1 := cmLe_const_mul hP (t := lam₁) hD_diff.1
  have ht2 := cmLe_const_mul hP (t := lam₁ - lam₂) hD1_cm
  have ht3 := hD_diff.2
  have hcomb := cmLe_add hP (cmLe_add hP ht1 ht2) ht3
  refine cmLe_mono_C ?_ (cmLe_congr hP (fun q _ => ?_) hcomb)
  · rw [hC_def]
    have h1 : |lam₁| * (C_c * (1 + Λ) * δ) ≤ Λ * (C_c * (2 * Λ) * δ) :=
      mul_le_mul hlam₁ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCc_pos.le) hδ)
        (by positivity) hΛ_pos.le
    have h2 : |lam₁ - lam₂| * (C_g * Λ) ≤ δ * (C_g * Λ ^ 2) :=
      mul_le_mul hlam_d (mul_le_mul_of_nonneg_left (by nlinarith) hCg_pos.le) (by positivity) hδ
    have h3 : C_c * (1 + Λ) * δ ≤ C_c * (2 * Λ ^ 2) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) hCc_pos.le) hδ
    have h4 : Λ * (C_c * (2 * Λ) * δ) + δ * (C_g * Λ ^ 2) + C_c * (2 * Λ ^ 2) * δ =
        (4 * C_c + C_g) * Λ ^ 2 * δ := by ring
    have h5 : (0 : ℝ) ≤ Λ ^ 2 * δ := by positivity
    linarith
  · dsimp only [divΦ, DField, Prod.fst_sub, Prod.snd_sub]; ring

/-- Uniform `CmLe P (m - 1)` continuity of `lam * graphAZ ϱ k P lam Bhat Φ Z` in `(lam, Bhat, Φ, Z)`
(`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`, `KindOK d_min k`). -/
lemma cmLe_lam_graphAZ_diff (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in d_min : ℝ, 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℝ} {k : Option ℝ} {ε_out : ℝ}, 1 ≤ N → KindOK d_min k → 0 < ε_out →
        ∃ δ > 0, ∀ {lam₁ lam₂ Bhat₁ Bhat₂ : ℝ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
          Λ⁻¹ ≤ lam₁ → lam₁ ≤ Λ → Λ⁻¹ ≤ lam₂ → lam₂ ≤ Λ →
          |Bhat₁| ≤ Λ → |Bhat₂| ≤ Λ →
          PerX N Z₁ → PerX N Z₂ → CmLe P (m + 2) Z₁ ε_in → CmLe P (m + 2) Z₂ ε_in →
          FieldCmLe (m + 2) Φ₁ Λ → FieldCmLe (m + 2) Φ₂ Λ →
          |lam₁ - lam₂| ≤ δ → |Bhat₁ - Bhat₂| ≤ δ →
          CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) δ →
          FieldCmLe (m + 2) (fun p => Φ₁ p - Φ₂ p) δ →
          CmLe P (m - 1) (fun q =>
            lam₁ * graphAZ ϱ k P lam₁ Bhat₁ Φ₁ Z₁ q -
            lam₂ * graphAZ ϱ k P lam₂ Bhat₂ Φ₂ Z₂ q) ε_out := by
  have hΛ_pos : 0 < Λ := by linarith
  have hΛ_inv_le : Λ⁻¹ ≤ Λ := (inv_le_one_of_one_le₀ hΛ).trans hΛ
  obtain ⟨ε_v, d_v, hεv_pos, hdv_pos, hVelC⟩ :=
    graphVel_cont_Cm ϱ hP m (by omega) zero_lt_one (inv_pos.2 hΛ_pos) hΛ_inv_le
  obtain ⟨C_sv, ε_sv, d_sv, hεsv_pos, hSV⟩ :=
    SQG.kernel_smoothV ϱ P hP (m - 1) (by omega) (1 / Λ) (div_pos one_pos hΛ_pos)
  obtain ⟨C_fl, d_fl, hCfl_pos, hdfl_pos, hFlat⟩ :=
    SQG.RefClose.flatVel_diff_CmLe2 ϱ hP (m - 1) (by omega)
  obtain ⟨C_Φ, hCΦ_pos, hΦdiff⟩ := cmLe_comp_Φ_diff hP (m - 1)
  obtain ⟨C_c, hCc_pos, hComp⟩ := cmLe_comp_graph hP (m - 1)
  -- `CmLe P (m - 1)` bound on `stripU P y`:
  obtain ⟨M_U, hMU_pos, hMU⟩ : ∃ M > 0, CmLe P (m - 1) (fun q => stripU P q.2) M := by
    have hφ_supp : ∀ y, y ∉ PassageAux.symE P.lo P.hi → P.φ y = 0 := fun y hy => by
      rcases le_total 0 y with h0 | h0
      · apply hP.φ_zero y h0
        intro hmem; exact hy ⟨by rw [abs_of_nonneg h0]; exact hmem.1.le, by rw [abs_of_nonneg h0]; exact hmem.2.le⟩
      · rw [← hP.φ_even y]
        apply hP.φ_zero (-y) (by linarith)
        intro hmem; exact hy ⟨by rw [abs_of_nonpos h0]; exact hmem.1.le, by rw [abs_of_nonpos h0]; exact hmem.2.le⟩
    have hU_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => stripU P q.2) := by
      have h1 : ContDiff ℝ ∞ (stripU P) := by
        unfold stripU Profile.p
        exact PassageAux.stripU_contDiff_raw hP.lo_pos hP.lo_lt_hi hP.φ_smooth hφ_supp
      exact h1.comp contDiff_snd
    have hbd : ∀ i : ℕ, ∃ Mi ≥ (0 : ℝ), ∀ q : ℝ × ℝ, q.2 ∈ P.E → ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) q‖ ≤ Mi := fun i => by
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-P.hi) P.hi) (((hU_cd.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id)).norm.continuousOn)
      refine ⟨max M0 0, le_max_right _ _, fun q hq => ?_⟩
      have hsh : iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) q =
          iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) (0, q.2) := by
        have hfn : (fun p : ℝ × ℝ => stripU P p.2) = fun p => (fun r : ℝ × ℝ => stripU P r.2) (p + (q.1, (0 : ℝ))) :=
          funext fun _ => by simp
        have h1 : iteratedFDeriv ℝ i (fun p : ℝ × ℝ => (fun r : ℝ × ℝ => stripU P r.2) (p + (q.1, (0 : ℝ)))) (0, q.2) =
            iteratedFDeriv ℝ i (fun r : ℝ × ℝ => stripU P r.2) ((0, q.2) + (q.1, (0 : ℝ))) :=
          iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := i) (f := fun r : ℝ × ℝ => stripU P r.2) (q.1, (0 : ℝ)) (0, q.2)
        rw [← hfn] at h1; simpa only [Prod.mk_add_mk, zero_add, add_zero] using h1.symm
      rw [hsh]
      have hq' : q.2 ∈ Icc (-P.hi) P.hi := by
        rw [profile_E_eq_union hP] at hq
        rcases hq with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
      have := hM0 q.2 hq'; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    choose Mi hMi_nn hMi using hbd
    refine ⟨∑ i ∈ Finset.range m, Mi i + 1,
      by linarith [Finset.sum_nonneg (s := Finset.range m) fun i _ => hMi_nn i],
      cmLe_of_contDiff hP (hU_cd.of_le (by simp)) fun i hi q hq =>
        (hMi i q hq.2).trans ((Finset.single_le_sum (f := Mi) (s := Finset.range m)
          (fun j _ => hMi_nn j) (Finset.mem_range.2 (by omega))).trans (by linarith))⟩
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max (max d_v d_sv) (max d_fl (max (4 * (P.hi + 1)) 1)) := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by
    rw [hdmin_def]; exact lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ (m + 1) := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min ε_v 1) (ε_sv / S_cm) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by rw [hεin_def]; exact lt_min (lt_min hεv_pos zero_lt_one) (div_pos hεsv_pos hScm_pos)
  -- Uniform `CmLe P (m - 1)` bound `M_A` on `graphAZ ϱ k P lam₂ Bhat₂ Φ₂ Z₂`:
  obtain ⟨M_A, hMA_def⟩ : ∃ x : ℝ, x =
      (max 1 Λ) ^ (m - 1) * (max C_sv 0 * ε_sv) + (C_fl + M_U) +
      Λ * (max P.hi 1 + 1) + C_c * Λ + 1 := ⟨_, rfl⟩
  have hMA_pos : 0 < M_A := by
    rw [hMA_def]
    have h1 : 0 ≤ (max 1 Λ) ^ (m - 1) * (max C_sv 0 * ε_sv) := by positivity
    have h2 : 0 ≤ C_fl + M_U := by positivity
    have h3 : 0 ≤ Λ * (max P.hi 1 + 1) := by positivity
    have h4 : 0 ≤ C_c * Λ := by positivity
    linarith
  refine ⟨ε_in, d_min, hεin_pos, hdmin_pos, ?_⟩
  intro N k ε_out hN hk hε_out
  have hk_v : KindOK d_v k := by
    cases k with
    | none => trivial
    | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_sv : KindOK d_sv k := by
    cases k with
    | none => trivial
    | some d => exact ((le_max_right _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_fl : KindOK d_fl k := by
    cases k with
    | none => trivial
    | some d => exact ((le_max_left _ _).trans (le_max_right _ _)).trans (by rw [← hdmin_def]; exact hk)
  obtain ⟨δ_v, hδv_pos, hVel_d⟩ := hVelC hN hk_v (ε_out / (4 * Λ)) (by positivity)
  obtain ⟨K_B, hKB_def⟩ : ∃ x : ℝ, x =
      Λ * (max P.hi 1 + 1 + Λ) + Λ * (C_Φ * (1 + Λ)) + M_A + 1 := ⟨_, rfl⟩
  have hKB_pos : 0 < K_B := by rw [hKB_def]; positivity
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = min δ_v (ε_out / (4 * K_B)) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact lt_min hδv_pos (by positivity)
  refine ⟨δ, hδ_pos, ?_⟩
  intro lam₁ lam₂ Bhat₁ Bhat₂ Φ₁ Φ₂ Z₁ Z₂ hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi
    hB₁ hB₂ hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hΦ₁ hΦ₂ hlam_d hB_d hZd hΦd
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam₂_lo
  have hεin_v : ε_in ≤ ε_v := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεin_1 : ε_in ≤ 1 := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hεin_sv : S_cm * ε_in ≤ ε_sv := by
    have h1 : ε_in ≤ ε_sv / S_cm := by rw [hεin_def]; exact min_le_right _ _
    have h2 := (le_div_iff₀ hScm_pos).1 h1; linarith
  have hδ_v : δ ≤ δ_v := by rw [hδ_def]; exact min_le_left _ _
  have hδ_err : K_B * δ ≤ ε_out / 4 := by
    have h1 : δ ≤ ε_out / (4 * K_B) := by rw [hδ_def]; exact min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity)).1 h1; linarith
  -- Bound `graphAZ 2` in `CmLe P (m - 1)` by `M_A`:
  have hAZ2_cm : CmLe P (m - 1) (graphAZ ϱ k P lam₂ Bhat₂ Φ₂ Z₂) M_A := by
    -- `V(Z₂)_1 = (V(Z₂)_1 - V(0)_1) + (V(0)_1 - U) + U`:
    let Z2t : ℝ × ℝ → ℝ := fun p => Z₂ (lam₂ * p.1, p.2)
    have hZ2t_per : PerX (N / lam₂) Z2t := fun p => by
      dsimp only [Z2t]; rw [show lam₂ * (p.1 + 2 * π * (N / lam₂)) = lam₂ * p.1 + 2 * π * N by field_simp [hlam₂.ne']]
      exact hZ₂_per (lam₂ * p.1, p.2)
    have hZ2t_cm : CmLe P ((m - 1) + 2) Z2t ε_sv := by
      have h1 := cmLe_scaleX hP (c := lam₂) (cmLe_mono_order (by omega : (m - 1) + 2 ≤ m + 2) hZ₂_cm)
      refine cmLe_mono_C ?_ h1
      have hml : (max 1 |lam₂|) ^ ((m - 1) + 2) ≤ S_cm := by
        rw [hScm_def, abs_of_pos hlam₂, show m - 1 + 2 = m + 1 by omega]
        exact pow_le_pow_left₀ (by positivity) (max_le hΛ hlam₂_hi) (m + 1)
      exact (mul_le_mul_of_nonneg_right hml hεin_pos.le).trans hεin_sv
    have hN'_ge : 1 / Λ ≤ N / lam₂ := div_le_div₀ (by linarith) hN hlam₂ hlam₂_hi
    have hSV_bd := hSV (N / lam₂) k hN'_ge hk_sv Z2t ε_sv hZ2t_per le_rfl hZ2t_cm
    have hVsub_cm : CmLe P (m - 1) (fun q => (graphVel ϱ k P lam₂ Z₂ q).1 - (graphVel ϱ k P lam₂ (fun _ => 0) q).1)
        ((max 1 Λ) ^ (m - 1) * (max C_sv 0 * ε_sv)) := by
      have hsc := cmLe_scaleX hP (c := lam₂⁻¹) (cmLe_mono_order (by omega : m - 1 ≤ m - 1 + 1) hSV_bd.1)
      refine cmLe_mono_C ?_ (cmLe_congr hP (fun q _ => ?_) hsc)
      · have hinv : |lam₂⁻¹| ≤ Λ := by rw [abs_of_pos (inv_pos.2 hlam₂), inv_le_comm₀ hlam₂ hΛ_pos]; exact hlam₂_lo
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hinv) (m - 1))
          (mul_le_mul_of_nonneg_right (le_max_left C_sv 0) hεsv_pos.le)
          (by have := cmLe_nonneg hP hSV_bd.1; exact this) (by positivity)
      · dsimp only
        rw [graphVel_scaleX ϱ k P hlam₂.ne' Z₂ q, graphVel_scaleX ϱ k P hlam₂.ne' (fun _ => 0) q, div_eq_inv_mul]
        rfl
    have hV0_cm : CmLe P (m - 1) (fun q => (graphVel ϱ k P lam₂ (fun _ => 0) q).1) (C_fl + M_U) := by
      have hnone_eq : ∀ p : ℝ × ℝ, (graphVel ϱ none P lam₂ (fun _ => 0) p).1 = stripU P p.2 := fun p => by
        have hth : physScalar P lam₂ (fun _ => 0) = fun v => P.b v.2 := by
          ext v; exact graphScalar_flat P hP (lam₂ * v.1, v.2)
        dsimp only [graphVel, selfVel, fullVel]
        rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq]
      have hV0_sub : CmLe P (m - 1) (fun q => (graphVel ϱ k P lam₂ (fun _ => 0) q).1 - stripU P q.2) C_fl := by
        cases k with
        | none =>
          refine cmLe_congr hP (fun q _ => ?_) (cmLe_zero hCfl_pos.le)
          rw [hnone_eq q, sub_self]
        | some d =>
          have hd_ge1 : 1 ≤ d := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
            (by rw [← hdmin_def]; exact hk)
          have hfl := (hFlat d lam₂ hk_fl hlam₂).1
          refine cmLe_mono_C (div_le_self hCfl_pos.le hd_ge1) (cmLe_congr hP (fun q _ => ?_) hfl)
          simp only [Prod.fst_sub, hnone_eq q]
      have hadd := cmLe_add hP hV0_sub hMU
      exact cmLe_congr hP (fun q _ => by ring) hadd
    have hV2_cm := cmLe_congr hP (fun q _ => by ring) (cmLe_add hP hVsub_cm hV0_cm)
    have hB2_cm : CmLe P (m - 1) (fun q => Bhat₂ * (q.2 + Z₂ q)) (Λ * (max P.hi 1 + 1)) := by
      have hy : CmLe P (m - 1) (fun q : ℝ × ℝ => q.2) (max P.hi 1) := by
        simpa only [one_mul, abs_one] using cmLe_snd_mul hP (m := m - 1) 1
      have hadd := cmLe_add hP hy (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZ₂_cm))
      refine cmLe_mono_C (mul_le_mul_of_nonneg_right hB₂ (by positivity))
        (cmLe_const_mul hP (t := Bhat₂) hadd)
    have hΦ2_cm : CmLe P (m - 1) (fun q => (Φ₂ (q.1, q.2 + Z₂ q)).1) (C_c * Λ) := by
      refine hComp (fun z => (Φ₂ z).1) Z₂ Λ hΛ_pos.le (hΦ₂.1.fst.of_le (Nat.cast_le.2 (by omega))) (fun r hr z => ?_)
        (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZ₂_cm))
      change ‖iteratedFDeriv ℝ r ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ Φ₂) z‖ ≤ Λ
      rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left ((hΦ₂.1.of_le (Nat.cast_le.2 (by omega : r ≤ m + 2))).contDiffAt) le_rfl]
      exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).norm_compContinuousMultilinearMap_le _).trans
        ((mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (hΦ₂.2 r (by omega) z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have htot := cmLe_add hP (cmLe_add hP hV2_cm hB2_cm) hΦ2_cm
    refine cmLe_mono_C (by rw [hMA_def]; linarith) (cmLe_congr hP (fun q _ => by dsimp only [graphAZ, graphA, graphVel]) htot)
  -- Bound `graphAZ 1 - graphAZ 2`:
  have hVel_diff := hVel_d hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hZ₁_per hZ₂_per
    (cmLe_mono_C hεin_v hZ₁_cm) (cmLe_mono_C hεin_v hZ₂_cm) (cmLe_mono_C hδ_v hZd) (hlam_d.trans hδ_v)
  have hB_diff : CmLe P (m - 1) (fun q => Bhat₁ * (q.2 + Z₁ q) - Bhat₂ * (q.2 + Z₂ q))
      ((max P.hi 1 + 1 + Λ) * δ) := by
    have hy : CmLe P (m - 1) (fun q : ℝ × ℝ => q.2) (max P.hi 1) := by
      simpa only [one_mul, abs_one] using cmLe_snd_mul hP (m := m - 1) 1
    have h1 := cmLe_const_mul hP (t := Bhat₁ - Bhat₂)
      (cmLe_add hP hy (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZ₁_cm)))
    have h2 := cmLe_const_mul hP (t := Bhat₂) (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZd)
    have hadd := cmLe_add hP h1 h2
    refine cmLe_mono_C ?_ (cmLe_congr hP (fun q _ => by ring) hadd)
    have hm1 := mul_le_mul_of_nonneg_right hB_d (by positivity : 0 ≤ max P.hi 1 + 1)
    have hm2 := mul_le_mul_of_nonneg_right hB₂ hδ_pos.le
    linarith
  have hΦ_diff := (hΦdiff hΛ_pos.le hδ_pos.le
    ⟨hΦ₁.1.of_le (Nat.cast_le.2 (by omega)), fun r hr => hΦ₁.2 r (by omega)⟩
    ⟨hΦ₂.1.of_le (Nat.cast_le.2 (by omega)), fun r hr => hΦ₂.2 r (by omega)⟩
    ⟨hΦd.1.of_le (Nat.cast_le.2 (by omega)), fun r hr => hΦd.2 r (by omega)⟩
    (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega) hZ₁_cm))
    (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega) hZ₂_cm))
    (cmLe_mono_order (by omega) hZd)).1
  -- Combine `lam₁ * (AZ₁ - AZ₂) + (lam₁ - lam₂) * AZ₂`:
  have ht1 := cmLe_const_mul hP (t := lam₁) hVel_diff.1
  have ht2 := cmLe_const_mul hP (t := lam₁) hB_diff
  have ht3 := cmLe_const_mul hP (t := lam₁) hΦ_diff
  have ht4 := cmLe_const_mul hP (t := lam₁ - lam₂) hAZ2_cm
  have hsum := cmLe_add hP (cmLe_add hP (cmLe_add hP ht1 ht2) ht3) ht4
  refine cmLe_mono_C ?_ (cmLe_congr hP (fun q _ => by dsimp only [graphAZ, graphA, graphVel, Prod.fst_sub]; ring) hsum)
  have h1 : |lam₁| * (ε_out / (4 * Λ)) ≤ ε_out / 4 := by
    rw [abs_of_pos hlam₁]
    exact (mul_le_mul_of_nonneg_right hlam₁_hi (by positivity)).trans_eq (by field_simp [hΛ_pos.ne'])
  have h2 : |lam₁| * ((max P.hi 1 + 1 + Λ) * δ) + |lam₁| * (C_Φ * (1 + Λ) * δ) + |lam₁ - lam₂| * M_A ≤ K_B * δ := by
    rw [abs_of_pos hlam₁]
    have ha := mul_le_mul_of_nonneg_right hlam₁_hi (by positivity : 0 ≤ (max P.hi 1 + 1 + Λ) * δ)
    have hb := mul_le_mul_of_nonneg_right hlam₁_hi (by positivity : 0 ≤ C_Φ * (1 + Λ) * δ)
    have hc := mul_le_mul_of_nonneg_right hlam_d hMA_pos.le
    rw [hKB_def]; linarith
  linarith

/-- Order-zero `HmLe N P (m - 1)` bound for the flat operator `lam * dxT ϱ none lam P 0 (p * f)`
(`8 ≤ m`, `Λ ≥ 1`, `1 ≤ N`) for any `HmGraph N P m f B` with `HmLe N P (m - 1) f ζ`,
proved in 35 lines from the exact `quadQ(0, t f)` identity + `velFull_diff_and_quad_diff_Hm` + `SQG.quadratic_bounds`! -/
lemma dxT_flat_hmLe (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C > 0, ∀ {N lam B ζ : ℝ} {f : ℝ × ℝ → ℝ},
      1 ≤ N → Λ⁻¹ ≤ lam → lam ≤ Λ → 0 ≤ B → 0 ≤ ζ →
      HmGraph N P m f B → HmLe N P (m - 1) f ζ →
      HmLe N P (m - 1) (fun a => lam * dxT ϱ none lam P (fun _ => 0) (fun q => P.p q.2 * f q) a) (C * ζ) := by
  have hΛ_pos : 0 < Λ := by linarith
  have hN₀' : 0 < 1 / Λ := div_pos one_pos hΛ_pos
  have hp_zero : ∀ y : ℝ, |y| ∉ Ioo P.lo P.hi → P.p y = 0 := fun y hy => by
    have h1 := hP.φ_zero |y| (abs_nonneg y) hy
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h] at h1; simp [Profile.p, h1]
    · rw [abs_of_nonpos h, hP.φ_even] at h1; simp [Profile.p, h1]
  obtain ⟨C_full, ε_full, hCfull_pos, hεfull_pos, _, hFull⟩ :=
    MultiVel.velFull_diff_and_quad_diff_Hm ϱ hP.lo_pos hP.lo_lt_hi hN₀' (profile_p_smooth hP) hp_zero (m - 1) (by omega)
  obtain ⟨C_ext2, hCext2_pos, hExt2⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi 2
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := hmGraph_cmLe hP m (by omega) hN₀'
  obtain ⟨C_t0, ε_t0, hCt0_pos, hεt0_pos, _, hTail0⟩ :=
    SmoothVel.velCut_tail_bound ϱ hP.lo_pos hP.lo_lt_hi (profile_p_smooth hP) hp_zero 0
  obtain ⟨C_q, ε_q, _, hεq_pos, hQuad⟩ := SQG.quadratic_bounds ϱ P hP m (by omega) Λ hΛ
  obtain ⟨S_up, hSup_def⟩ : ∃ x : ℝ, x = max (Λ ^ m / √(Λ⁻¹)) (1 / √(Λ⁻¹)) := ⟨_, rfl⟩
  have hSup_pos : 0 < S_up := by rw [hSup_def]; exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨S_dn, hSdn_def⟩ : ∃ x : ℝ, x = max (√Λ) (√Λ / (Λ⁻¹) ^ (m - 1)) := ⟨_, rfl⟩
  have hSdn_pos : 0 < S_dn := by rw [hSdn_def]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨ε₀, hε₀_def⟩ : ∃ x : ℝ, x = min (min ε_full ε_t0) (min ε_q (min (P.lo / 2) (1 / 4))) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by
    rw [hε₀_def]; exact lt_min (lt_min hεfull_pos hεt0_pos) (lt_min hεq_pos (lt_min (by linarith [hP.lo_pos]) (by norm_num)))
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = S_dn * C_full * S_up + 1 := ⟨_, rfl⟩
  refine ⟨C, by rw [hC_def]; positivity, fun {N lam B ζ f} hN hlam_lo hlam_hi hB hζ hf_gr hf_m1 => ?_⟩
  have hN_pos : 0 < N := by linarith
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam_lo
  have hN'_ge : 1 / Λ ≤ N / lam := div_le_div₀ (by linarith) hN hlam hlam_hi
  have hN'_pos : 0 < N / lam := div_pos hN_pos hlam
  have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := profile_E_eq_union hP
  -- Handle `ζ = 0` via limiting `ε > 0` or simply pick `t` for ANY `ε' > 0`?
  -- Even simpler: if `ζ = 0`, `f = 0` on `univ ×ˢ P.E` (from `sobolevRep_cmLe`!), so `dxT = 0`!
  rcases eq_or_lt_of_le hζ with rfl | hζ_pos
  · have hf0 : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = 0 := fun q hq => by
      obtain ⟨Cs, _, hs⟩ := sobolevRep_cmLe hP 0
      -- Use `Nat`? Actually `hmGraph_cmLe` gives `CmLe P (m - 2) f 0`? Wait: `hmGraph_cmLe` needs `HmGraph N P m`,
      -- we have `HmLe N P (m - 1) f 0`, and `m - 1 ≥ 7 ≥ 4`!
      obtain ⟨C4, _, h4⟩ := hmGraph_cmLe hP (m - 1) (by omega) zero_lt_one
      have hcm := h4 hN le_rfl ⟨hf_gr.per, hf_gr.c1, hf_m1⟩
      have h0 := hcm.2 0 (Nat.zero_le _) q ⟨trivial, hq⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, mul_zero] at h0
      exact abs_nonpos_iff.1 h0
    have hdx0 : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
        lam * dxT ϱ none lam P (fun _ => 0) (fun q => P.p q.2 * f q) a = 0 := fun a _ => by
      have hT0 : ∀ d x, Tcut ϱ d lam P (fun _ => 0) (fun q => P.p q.2 * f q) (x, a.2) = 0 := fun d x => by
        unfold Tcut
        have hinner : ∀ x', (∫ y' in P.E, Gcut ϱ d ((x - x') / lam, a.2 - y' + 0 - 0) * (P.p y' * f (x', y')) / lam) = 0 := fun x' => by
          have : EqOn (fun y' => Gcut ϱ d ((x - x') / lam, a.2 - y' + 0 - 0) * (P.p y' * f (x', y')) / lam)
              (fun _ => 0) P.E := fun y' hy' => by dsimp only; rw [hf0 (x', y') hy']; ring
          rw [setIntegral_congr_fun (by rw [hE_eq]; exact measurableSet_Icc.union measurableSet_Icc) this, integral_zero]
        simp_rw [hinner]; exact integral_zero _ _
      have hd0 : ∀ d : ℝ, deriv (fun x => Tcut ϱ d lam P (fun _ => 0) (fun q => P.p q.2 * f q) (x, a.2)) a.1 = 0 := fun d => by
        simp [hT0]
      dsimp only [dxT]
      simp_rw [hd0]
      rw [tendsto_const_nhds.limUnder_eq, mul_zero]
    exact hmLe_congr_E' hN_pos hP (fun a ha => (hdx0 a ha).symm) (SQG.Nonlinear.HmLe_zero_fun N P (m - 1) (C * 0))
  -- Now `0 < ζ`! Pick `t > 0` small enough that BOTH `t * f` is in all small balls AND `t * |C_q| * B^2 ≤ ζ`!
  obtain ⟨K_t, hKt_def⟩ : ∃ x : ℝ, x =
      (C_ext2 + 1) * (C_sob + 1) * (S_up + 1) * (B + ζ + 1) + (|C_q| + 1) * (B + 1) ^ 2 + 1 := ⟨_, rfl⟩
  have hKt_pos : 0 < K_t := by rw [hKt_def]; positivity
  obtain ⟨t, ht_def⟩ : ∃ x : ℝ, x = min (ε₀ / (4 * K_t)) (ζ / K_t) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by rw [ht_def]; exact lt_min (by positivity) (by positivity)
  have ht_eps : t * K_t ≤ ε₀ / 4 := by
    have h1 : t ≤ ε₀ / (4 * K_t) := by rw [ht_def]; exact min_le_left _ _
    have h2 := (le_div_iff₀ (by positivity)).1 h1; linarith
  have ht_zeta : t * K_t ≤ ζ := by
    have h1 : t ≤ ζ / K_t := by rw [ht_def]; exact min_le_right _ _
    exact (le_div_iff₀ hKt_pos).1 h1
  let tf : ℝ × ℝ → ℝ := fun q => t * f q
  have htf_per : PerX N tf := fun q => by dsimp only [tf]; rw [hf_gr.per q]
  have htf_c1 : ContDiffOn ℝ 1 tf (univ ×ˢ P.E) := contDiffOn_const.mul hf_gr.c1
  have htf_hm : HmLe N P m tf (t * B) := by
    have h := SQG.Nonlinear.HmLe_smul t hf_gr.bound; rwa [abs_of_pos ht_pos] at h
  have htf_m1 : HmLe N P (m - 1) tf (t * ζ) := by
    have h := SQG.Nonlinear.HmLe_smul t hf_m1; rwa [abs_of_pos ht_pos] at h
  have htB_le : t * B ≤ ε₀ / 4 := by
    have h1 : B ≤ K_t := by
      rw [hKt_def]
      have hge1 : (1 : ℝ) ≤ (C_ext2 + 1) * (C_sob + 1) * (S_up + 1) := by
        have := mul_le_mul (show (1 : ℝ) ≤ C_ext2 + 1 by linarith) (show (1 : ℝ) ≤ C_sob + 1 by linarith) zero_le_one (by positivity)
        have := mul_le_mul this (show (1 : ℝ) ≤ S_up + 1 by linarith) zero_le_one (by positivity)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hge1 (show (0 : ℝ) ≤ B + ζ + 1 by positivity)
      have hnn : (0 : ℝ) ≤ (|C_q| + 1) * (B + 1) ^ 2 := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left h1 ht_pos.le).trans ht_eps
  -- (A) `quadQ ϱ none P lam 0 0 0 tf` bound via `SQG.quadratic_bounds`:
  have href0 : RefOK P m Λ ε_q N lam 0 (fun _ => 0) (fun _ => 0) :=
    { lam_lower := hlam_lo, lam_upper := hlam_hi, Bhat := by simp; linarith,
      field := ⟨contDiff_const, fun i _ _ => by cases i with | zero => simp; linarith | succ i => simp; linarith⟩,
      field_per := fun _ => rfl, per := fun _ => rfl, small := cmLe_zero hεq_pos.le }
  have hQ_bd : HmLe N P (m - 1) (quadQ ϱ none P lam 0 (fun _ => 0) (fun _ => 0) tf) (t * ζ) := by
    have hε₀_q : ε₀ ≤ ε_q := by rw [hε₀_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hq := (hQuad N lam 0 none (fun _ => 0) (fun _ => 0) tf (t * B) hN trivial href0 (by positivity)
      (by linarith) ⟨htf_per, htf_c1, htf_hm⟩).2
    have hqm1 := hmLe_mono_order (by omega : m - 1 ≤ m) hq
    have hCq_le : |C_q| * (t * B) ^ 2 ≤ t * ζ := by
      have h1 : |C_q| * B ^ 2 ≤ K_t := by
        rw [hKt_def]
        have hm1 : |C_q| * B ^ 2 ≤ (|C_q| + 1) * (B + 1) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ hB (by linarith) 2) (sq_nonneg B) (by positivity)
        have hnn : 0 ≤ (C_ext2 + 1) * (C_sob + 1) * (S_up + 1) * (B + ζ + 1) := by positivity
        linarith
      calc |C_q| * (t * B) ^ 2 = t * (t * (|C_q| * B ^ 2)) := by ring
        _ ≤ t * (t * K_t) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 ht_pos.le) ht_pos.le
        _ ≤ t * ζ := mul_le_mul_of_nonneg_left ht_zeta ht_pos.le
    have hqm1_abs : HmLe N P (m - 1) (quadQ ϱ none P lam 0 (fun _ => 0) (fun _ => 0) tf) (|C_q| * (t * B) ^ 2) := by
      have h := hmLe_abs hqm1
      rwa [abs_mul, abs_of_nonneg (sq_nonneg (t * B))] at h
    exact hmLe_mono_C' hP (by positivity) hCq_le hqm1_abs
  -- (B) `(graphVel ϱ none P lam tf).2 - (graphVel ϱ none P lam 0).2` bound via `velFull_diff_and_quad_diff_Hm`:
  have hV2_bd : HmLe N P (m - 1) (fun a => (graphVel ϱ none P lam tf a).2 - (graphVel ϱ none P lam (fun _ => 0) a).2)
      (S_dn * C_full * S_up * (t * ζ)) := by
    let tft : ℝ × ℝ → ℝ := fun p => tf (lam * p.1, p.2)
    have htft_per : PerX (N / lam) tft := fun p => by
      dsimp only [tft]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam.ne']]
      exact htf_per (lam * p.1, p.2)
    have htft_c1 : ContDiffOn ℝ 1 tft (univ ×ˢ P.E) :=
      htf_c1.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn (fun p hp => ⟨trivial, hp.2⟩)
    have hsc_up : ∀ r : ℕ, r ≤ m → max (lam ^ r / √lam) (1 / √lam) ≤ S_up := fun r hr => by
      rw [hSup_def]
      refine max_le_max ?_ (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 (inv_pos.2 hΛ_pos)) (Real.sqrt_le_sqrt hlam_lo))
      have h1 : lam ^ r ≤ Λ ^ m := (pow_le_pow_left₀ hlam.le hlam_hi r).trans (pow_le_pow_right₀ hΛ hr)
      exact div_le_div₀ (by positivity) h1 (Real.sqrt_pos.2 (inv_pos.2 hΛ_pos)) (Real.sqrt_le_sqrt hlam_lo)
    have htft_hm_m : HmLe (N / lam) P m tft (S_up * (t * B)) :=
      hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right (hsc_up m le_rfl) (by positivity))
        (hmLe_rescale_up_1 hP hN_pos hlam htf_per htf_hm)
    have htft_hm_m1 : HmLe (N / lam) P (m - 1) tft (S_up * (t * ζ)) :=
      hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right (hsc_up (m - 1) (by omega)) (by positivity))
        (hmLe_rescale_up_1 hP hN_pos hlam htf_per htf_m1)
    have htft_cm2 : CmLe P 2 tft (C_sob * (S_up * (t * B))) :=
      cmLe_mono_order (by omega) (hSob hN'_ge (by positivity) ⟨htft_per, htft_c1, htft_hm_m⟩)
    obtain ⟨tfe, htfe_def⟩ : ∃ g : ℝ × ℝ → ℝ, g = StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi 2 tft := ⟨_, rfl⟩
    have htfe_props : ContDiff ℝ (2 : ℕ) tfe ∧ ∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l tfe q‖ ≤ C_ext2 * (C_sob * (S_up * (t * B))) := by
      rw [htfe_def]; exact hExt2 tft _ (by positivity) (by rw [← hE_eq]; exact htft_cm2.1) (by rw [← hE_eq]; exact htft_cm2.2)
    have htfe_per : ∀ x y : ℝ, tfe (x + 2 * π * (N / lam), y) = tfe (x, y) := fun x y => by
      rw [htfe_def]; exact StripExt.stripExtOp_perX hP.lo_pos hP.lo_lt_hi 2 (2 * π * (N / lam)) htft_per (x, y)
    have htfe_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, tfe q = tft q := fun q hq => by
      rw [htfe_def]; exact StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi 2 tft (by rw [← hE_eq]; exact hq.2)
    have hsm_all : C_ext2 * (C_sob * (S_up * (t * B))) ≤ ε₀ / 4 ∧ S_up * (t * ζ) ≤ ε₀ / 4 ∧ C_sob * (S_up * (t * B)) ≤ ε₀ / 4 := by
      have h1 : (C_ext2 + 1) * (C_sob + 1) * (S_up + 1) * (B + ζ + 1) ≤ K_t := by
        rw [hKt_def]
        have hnn : 0 ≤ (|C_q| + 1) * (B + 1) ^ 2 + 1 := by positivity
        linarith
      have h2 : C_ext2 * C_sob * S_up * B ≤ K_t := by
        have hm1 := mul_le_mul (show C_ext2 ≤ C_ext2 + 1 by linarith) (show C_sob ≤ C_sob + 1 by linarith) hCsob_pos.le (by positivity)
        have hm2 := mul_le_mul hm1 (show S_up ≤ S_up + 1 by linarith) hSup_pos.le (by positivity)
        have hm3 := mul_le_mul hm2 (show B ≤ B + ζ + 1 by linarith) hB (by positivity)
        linarith
      have h3 : S_up * ζ ≤ K_t := by
        have hge1 : (1 : ℝ) ≤ (C_ext2 + 1) * (C_sob + 1) := by
          have := mul_le_mul (show (1 : ℝ) ≤ C_ext2 + 1 by linarith) (show (1 : ℝ) ≤ C_sob + 1 by linarith) zero_le_one (by positivity)
          linarith
        have hm2 := mul_le_mul hge1 (show S_up ≤ S_up + 1 by linarith) hSup_pos.le (by positivity)
        have hm3 := mul_le_mul hm2 (show ζ ≤ B + ζ + 1 by linarith) hζ (by positivity)
        linarith
      have h4 : C_sob * S_up * B ≤ K_t := by
        have hm1 := mul_le_mul (show (1 : ℝ) ≤ C_ext2 + 1 by linarith) (show C_sob ≤ C_sob + 1 by linarith) hCsob_pos.le (by positivity)
        have hm2 := mul_le_mul hm1 (show S_up ≤ S_up + 1 by linarith) hSup_pos.le (by positivity)
        have hm3 := mul_le_mul hm2 (show B ≤ B + ζ + 1 by linarith) hB (by positivity)
        linarith
      exact ⟨by have := mul_le_mul_of_nonneg_left h2 ht_pos.le; linarith,
             by have := mul_le_mul_of_nonneg_left h3 ht_pos.le; linarith,
             by have := mul_le_mul_of_nonneg_left h4 ht_pos.le; linarith⟩
    have hε₀_full : ε₀ ≤ ε_full := by rw [hε₀_def]; exact (min_le_left _ _).trans (min_le_left _ _)
    have hε₀_t0 : ε₀ ≤ ε_t0 := by rw [hε₀_def]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hε₀_lo : ε₀ ≤ P.lo / 2 := by rw [hε₀_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hε₀_4 : ε₀ ≤ 1 / 4 := by rw [hε₀_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have htfe_cyl : HmCylJ (2 * π * (N / lam)) P.lo P.hi (m - 1) (m - 1) tfe (S_up * (t * ζ)) :=
      (hmLe_iff_hmCylJ (N / lam) hP (m - 1) tfe _).1 (hmLe_congr_E' hN'_pos hP (fun q hq => (htfe_eq q ⟨trivial, hq⟩).symm) htft_hm_m1)
    have h0_cyl : HmCylJ (2 * π * (N / lam)) P.lo P.hi (m - 1) (m - 1) (fun _ => 0) (S_up * (t * ζ)) :=
      (hmLe_iff_hmCylJ (N / lam) hP (m - 1) _ _).1 (SQG.Nonlinear.HmLe_zero_fun (N / lam) P (m - 1) _)
    have hFull_res := hFull (N / lam) hN'_ge (fun _ => 0) tfe (fun _ => 0)
      0 (C_ext2 * (C_sob * (S_up * (t * B)))) (S_up * (t * ζ)) (S_up * (t * ζ))
      le_rfl hεfull_pos.le (by positivity) (by linarith) (by positivity) (by linarith) (by positivity)
      contDiff_const (fun _ _ => rfl) (fun l _ _ => by cases l with | zero => simp | succ l => simp)
      htfe_props.1 htfe_per htfe_props.2 htfe_cyl
      contDiff_const (fun _ _ => rfl) (fun l _ _ => by cases l with | zero => simp; positivity | succ l => simp; positivity)
      h0_cyl (by simpa only [sub_zero] using htfe_cyl)
    -- Identify `limUnder (vel2Cut tfe) - limUnder (vel2Cut 0)` with `(graphVel none 1 tft).2 - (graphVel none 1 0).2` on `P.E`:
    have htft_ok := graphOK_of_cmLe_small' hP (by omega) (by positivity) (by linarith) (by linarith) htft_cm2
    have htend : ∀ (Y : ℝ × ℝ → ℝ), ContDiff ℝ (2 : ℕ) Y → (∀ l ≤ 2, ∀ q, ‖iteratedFDeriv ℝ l Y q‖ ≤ ε₀) →
        ∀ q : ℝ × ℝ, (∃ v1, Tendsto (fun d => vel1Cut ϱ d P.hi P.p Y q) atTop (𝓝 v1)) ∧
          (∃ v2, Tendsto (fun d => vel2Cut ϱ d P.hi P.p Y q) atTop (𝓝 v2)) := by
      intro Y hY_cd hY_bd q
      have hd0_pos : 0 < 4 * (P.hi + 1) := by linarith [hP.lo_pos, hP.lo_lt_hi]
      have hc : ∀ d₁ d₂, 4 * (P.hi + 1) ≤ d₁ → d₁ ≤ d₂ →
          |vel1Cut ϱ d₁ P.hi P.p Y q - vel1Cut ϱ d₂ P.hi P.p Y q| ≤ C_t0 * ε₀ / d₁ ∧
          |vel2Cut ϱ d₁ P.hi P.p Y q - vel2Cut ϱ d₂ P.hi P.p Y q| ≤ C_t0 * ε₀ / d₁ := fun d₁ d₂ hd1 h12 => by
        have ht := hTail0 d₁ d₂ hd1 h12 Y ε₀ hε₀_pos.le hε₀_t0 hY_cd hY_bd
        have h1 := ht.1.2 0 (Nat.zero_le _) q; have h2 := ht.2.2 0 (Nat.zero_le _) q
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1 h2; exact ⟨h1, h2⟩
      constructor
      · refine ⟨limUnder atTop (fun d => vel1Cut ϱ d P.hi P.p Y q),
          (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
            (F := fun d _ => vel1Cut ϱ d P.hi P.p Y q) (C := C_t0 * ε₀) (d₀ := 4 * (P.hi + 1))
            (by positivity) hd0_pos (fun da hda db hdb _ _ => by
              wlog hab : da ≤ db generalizing da db
              · rw [abs_sub_comm, add_comm]; exact this db hdb da hda (le_of_not_ge hab)
              have h2 : 0 ≤ 1 / db := div_nonneg zero_le_one (by linarith)
              calc |vel1Cut ϱ da P.hi P.p Y q - vel1Cut ϱ db P.hi P.p Y q|
                  ≤ C_t0 * ε₀ / da := (hc da db hda hab).1
                _ = C_t0 * ε₀ * (1 / da) := by ring
                _ ≤ C_t0 * ε₀ * (1 / da + 1 / db) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial⟩
      · refine ⟨limUnder atTop (fun d => vel2Cut ϱ d P.hi P.p Y q),
          (FullTail.tendstoUniformlyOn_limUnder_of_cauchy_inv (α := Unit) (S := univ)
            (F := fun d _ => vel2Cut ϱ d P.hi P.p Y q) (C := C_t0 * ε₀) (d₀ := 4 * (P.hi + 1))
            (by positivity) hd0_pos (fun da hda db hdb _ _ => by
              wlog hab : da ≤ db generalizing da db
              · rw [abs_sub_comm, add_comm]; exact this db hdb da hda (le_of_not_ge hab)
              have h2 : 0 ≤ 1 / db := div_nonneg zero_le_one (by linarith)
              calc |vel2Cut ϱ da P.hi P.p Y q - vel2Cut ϱ db P.hi P.p Y q|
                  ≤ C_t0 * ε₀ / da := (hc da db hda hab).2
                _ = C_t0 * ε₀ * (1 / da) := by ring
                _ ≤ C_t0 * ε₀ * (1 / da + 1 / db) := mul_le_mul_of_nonneg_left (by linarith) (by positivity))).1 () trivial⟩
    have hfull_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        (graphVel ϱ none P 1 tft q).2 - (graphVel ϱ none P 1 (fun _ => 0) q).2 =
        (limUnder atTop fun d => vel2Cut ϱ d P.hi P.p (fun p => 0 + tfe p) q) -
        (limUnder atTop fun d => vel2Cut ϱ d P.hi P.p (fun p => 0 + (0 : ℝ)) q) := fun q hq => by
      have htfe_bd : ∀ l ≤ 2, ∀ p, ‖iteratedFDeriv ℝ l tfe p‖ ≤ ε₀ := fun l hl p =>
        (htfe_props.2 l hl p).trans (by linarith)
      have h0_bd : ∀ l ≤ 2, ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ l (fun _ : ℝ × ℝ => (0 : ℝ)) p‖ ≤ ε₀ := fun l _ _ => by
        cases l with
        | zero => simp [hε₀_pos.le]
        | succ l => simp [hε₀_pos.le]
      obtain ⟨⟨u1, hu1⟩, ⟨u2, hu2⟩⟩ := htend tfe htfe_props.1 htfe_bd q
      obtain ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩⟩ := htend (fun _ => 0) contDiff_const h0_bd q
      have h0_ok : GraphOK P (fun _ => 0) :=
        graphOK_of_cmLe_small' hP (m := 2) (by omega) le_rfl (by linarith [hP.lo_pos]) (by norm_num) (cmLe_zero le_rfl)
      have h1 := graphVel_none_sub_zero_eq_limUnder_velCut ϱ hP hN'_pos htft_per
        (cmLe_mono_order (by omega) htft_cm2) htft_ok hε₀_pos.le hε₀_4 htfe_props.1 htfe_bd htfe_eq hq hu1 hu2
      have h2 := graphVel_none_sub_zero_eq_limUnder_velCut ϱ hP hN'_pos (fun _ => rfl)
        (cmLe_zero le_rfl) h0_ok hε₀_pos.le hε₀_4 contDiff_const h0_bd (fun _ _ => rfl) hq hv1 hv2
      simp only [zero_add]
      have h1s := congrArg Prod.snd h1; have h2s := congrArg Prod.snd h2
      rw [Prod.snd_sub] at h1s h2s
      linarith
    -- Rescale back down to period `N`:
    have hper1 : PerX (N / lam) (fun q => (graphVel ϱ none P 1 tft q).2 - (graphVel ϱ none P 1 (fun _ => 0) q).2) := fun q => by
      dsimp only
      rw [graphVel_perX ϱ none P (N / lam) (lam := 1) htft_per q,
          graphVel_perX ϱ none P (N / lam) (lam := 1) (fun _ => rfl) q]
    have hhm_1 : HmLe (N / lam) P (m - 1) (fun q => (graphVel ϱ none P 1 tft q).2 - (graphVel ϱ none P 1 (fun _ => 0) q).2)
        (C_full * (S_up * (t * ζ))) :=
      hmLe_congr_E' hN'_pos hP (fun q hq => (hfull_eq q hq).symm) ((hmLe_iff_hmCylJ (N / lam) hP _ _ _).2 hFull_res.2.1)
    have hdown := hmLe_rescale_down_1 hP hN_pos hlam hper1 hhm_1
    have hsc_dn : max (√lam) (√lam / lam ^ (m - 1)) ≤ S_dn := by
      rw [hSdn_def]
      exact max_le_max (Real.sqrt_le_sqrt hlam_hi)
        (div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hlam_hi) (by positivity)
          (pow_le_pow_left₀ (inv_pos.2 hΛ_pos).le hlam_lo (m - 1)))
    have hresc_eq : ∀ q : ℝ × ℝ,
        (graphVel ϱ none P lam tf q).2 - (graphVel ϱ none P lam (fun _ => 0) q).2 =
        (graphVel ϱ none P 1 tft (q.1 / lam, q.2)).2 - (graphVel ϱ none P 1 (fun _ => 0) (q.1 / lam, q.2)).2 := fun q => by
      rw [graphVel_scaleX ϱ none P hlam.ne' tf q, graphVel_scaleX ϱ none P hlam.ne' (fun _ => 0) q]
    exact hmLe_mono_C' hP (by positivity)
      ((mul_le_mul_of_nonneg_right hsc_dn (by positivity)).trans_eq (by ring))
      (hmLe_congr_E' hN_pos hP (fun q _ => (hresc_eq q).symm) hdown)
  -- (C) Exact pointwise identity: `t * (lam * dxT ϱ none lam P 0 (p * f) a) = (V_2(tf) - V_2(0)) - quadQ(0, tf)`:
  have hid : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      lam * dxT ϱ none lam P (fun _ => 0) (fun q => P.p q.2 * f q) a =
      t⁻¹ * (((graphVel ϱ none P lam tf a).2 - (graphVel ϱ none P lam (fun _ => 0) a).2) -
        quadQ ϱ none P lam 0 (fun _ => 0) (fun _ => 0) tf a) := fun a ha => by
    have hconst_AZ : (fun x => graphAZ ϱ none P lam 0 (fun _ => 0) (fun _ => 0) (x, a.2) * tf (x, a.2)) =
        fun x => (graphVel ϱ none P lam (fun _ => 0) a).1 * tf (x, a.2) := funext fun x => by
      have h1 := graphVel_zero_indep ϱ none hP hlam x a.2
      have h2 := graphVel_zero_indep ϱ none hP hlam a.1 a.2
      change ((graphVel ϱ none P lam (fun _ => 0) (x, a.2)).1 + 0 * (a.2 + 0) + 0) * tf (x, a.2) = _
      rw [h1, ← h2]; ring
    have hq_eq : quadQ ϱ none P lam 0 (fun _ => 0) (fun _ => 0) tf a =
        ((graphVel ϱ none P lam tf a).2 - (graphVel ϱ none P lam (fun _ => 0) a).2) -
          t * (lam * dxT ϱ none lam P (fun _ => 0) (fun q => P.p q.2 * f q) a) := by
      unfold quadQ graphF graphRHS graphC graphA linF transportCoeff
      rw [hconst_AZ, deriv_const_mul_field]
      have hdiv0 : divΦ lam (fun _ => (0 : ℝ × ℝ)) (a.1, a.2 + 0) = 0 := by simp [divΦ]
      rw [hdiv0]
      have hdx_sm : dxT ϱ none lam P (fun _ => 0) (fun q => P.p q.2 * tf q) a =
          t * dxT ϱ none lam P (fun _ => 0) (fun q => P.p q.2 * f q) a := by
        have heq : (fun q => P.p q.2 * tf q) = fun q => t * (P.p q.2 * f q) := funext fun q => by dsimp only [tf]; ring
        rw [heq]
        exact dxT_smul ϱ none lam P (fun _ => 0) _ t a (fun _ =>
          dxT_tendsto_of_c1 ϱ hP hN_pos hlam (cmLe_zero (stripExtSmallEps_pos hP).le) hf_gr.per hf_gr.c1 ha)
      rw [hdx_sm]
      simp only [graphAZ, graphA, graphVel, zero_add, add_zero, zero_mul, Prod.fst_zero, Prod.snd_zero,
        deriv_const, mul_zero, sub_zero]
      ring
    rw [hq_eq]; field_simp [ht_pos.ne']; ring
  -- Combine (A) and (B) and divide by `t`:
  have hsub := hmLe_sub' hN_pos hP (by positivity) (by positivity) hV2_bd hQ_bd
  have hsc := SQG.Nonlinear.HmLe_smul t⁻¹ hsub
  rw [abs_of_pos (inv_pos.2 ht_pos)] at hsc
  refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun a ha => (hid a ha).symm) hsc)
  rw [hC_def]; field_simp [ht_pos.ne']; linarith

/-- Uniform `CmLe P m` bound on `lam * graphAZ ϱ k P lam Bhat Φ Z` (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`). -/
lemma cmLe_lam_graphAZ_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ M ε_in d_min : ℝ, 0 < M ∧ 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N lam Bhat : ℝ} {k : Option ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ},
        1 ≤ N → KindOK d_min k → Λ⁻¹ ≤ lam → lam ≤ Λ → |Bhat| ≤ Λ →
        PerX N Z → CmLe P (m + 2) Z ε_in → FieldCmLe (m + 2) Φ Λ →
        CmLe P m (fun q => lam * graphAZ ϱ k P lam Bhat Φ Z q) M := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨C_sv, ε_sv, d_sv, hεsv_pos, hSV⟩ :=
    SQG.kernel_smoothV ϱ P hP m (by omega) (1 / Λ) (div_pos one_pos hΛ_pos)
  obtain ⟨C_fl, d_fl, hCfl_pos, hdfl_pos, hFlat⟩ :=
    SQG.RefClose.flatVel_diff_CmLe2 ϱ hP m (by omega)
  obtain ⟨C_c, hCc_pos, hComp⟩ := cmLe_comp_graph hP m
  -- `stripU P` is smooth on `P.E`:
  obtain ⟨M_U, hMU_pos, hMU⟩ : ∃ M > (0 : ℝ), CmLe P m (fun q : ℝ × ℝ => stripU P q.2) M := by
    have hφ_supp : ∀ y : ℝ, |y| ∉ Icc P.lo P.hi → P.φ y = 0 := fun y hy => by
      rcases le_or_gt 0 y with h0 | h0
      · apply hP.φ_zero y h0
        intro hmem; exact hy ⟨by rw [abs_of_nonneg h0]; exact hmem.1.le, by rw [abs_of_nonneg h0]; exact hmem.2.le⟩
      · rw [← hP.φ_even y]
        apply hP.φ_zero (-y) (by linarith)
        intro hmem; exact hy ⟨by rw [abs_of_nonpos h0.le]; exact hmem.1.le, by rw [abs_of_nonpos h0.le]; exact hmem.2.le⟩
    have hU_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => stripU P q.2) := by
      have h1 : ContDiff ℝ ∞ (stripU P) := by
        unfold stripU Profile.p
        exact PassageAux.stripU_contDiff_raw hP.lo_pos hP.lo_lt_hi hP.φ_smooth hφ_supp
      exact h1.comp contDiff_snd
    have hbd : ∀ i : ℕ, ∃ Mi ≥ (0 : ℝ), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) q‖ ≤ Mi := fun i => by
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-P.hi) P.hi) (((hU_cd.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id)).norm.continuousOn)
      refine ⟨max M0 0, le_max_right _ _, fun q hq => ?_⟩
      have hsh : iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) q =
          iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) (0, q.2) := by
        have hfn : (fun p : ℝ × ℝ => stripU P p.2) = fun p => (fun r : ℝ × ℝ => stripU P r.2) (p + (q.1, (0 : ℝ))) :=
          funext fun _ => by simp
        have h1 : iteratedFDeriv ℝ i (fun p : ℝ × ℝ => (fun r : ℝ × ℝ => stripU P r.2) (p + (q.1, (0 : ℝ)))) (0, q.2) =
            iteratedFDeriv ℝ i (fun r : ℝ × ℝ => stripU P r.2) ((0, q.2) + (q.1, (0 : ℝ))) :=
          iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := i) (f := fun r : ℝ × ℝ => stripU P r.2) (q.1, (0 : ℝ)) (0, q.2)
        rw [← hfn] at h1; simpa only [Prod.mk_add_mk, zero_add, add_zero] using h1.symm
      rw [hsh]
      have hq' : q.2 ∈ Icc (-P.hi) P.hi := by
        rw [profile_E_eq_union hP] at hq
        rcases hq with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
      have := hM0 q.2 hq'; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    choose Mi hMi_nn hMi using hbd
    refine ⟨∑ i ∈ Finset.range (m + 1), Mi i + 1,
      by linarith [Finset.sum_nonneg (s := Finset.range (m + 1)) fun i _ => hMi_nn i],
      cmLe_of_contDiff hP (hU_cd.of_le (by simp)) fun i hi q hq =>
        (hMi i q hq.2).trans ((Finset.single_le_sum (f := Mi) (s := Finset.range (m + 1))
          (fun j _ => hMi_nn j) (Finset.mem_range.2 (by omega))).trans (by linarith))⟩
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ (m + 2) := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max (max d_sv d_fl) (max (4 * (P.hi + 1)) 1) := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by
    rw [hdmin_def]; exact lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min 1 (ε_sv / S_cm) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by rw [hεin_def]; exact lt_min zero_lt_one (div_pos hεsv_pos hScm_pos)
  obtain ⟨M_A, hMA_def⟩ : ∃ x : ℝ, x =
      (max 1 Λ) ^ m * (max C_sv 0 * ε_sv) + (C_fl + M_U) +
      Λ * (max P.hi 1 + 1) + C_c * Λ + 1 := ⟨_, rfl⟩
  have hMA_pos : 0 < M_A := by
    rw [hMA_def]
    have h1 : 0 ≤ (max 1 Λ) ^ m * (max C_sv 0 * ε_sv) := by positivity
    have h2 : 0 ≤ C_fl + M_U := by positivity
    have h3 : 0 ≤ Λ * (max P.hi 1 + 1) := by positivity
    have h4 : 0 ≤ C_c * Λ := by positivity
    linarith
  refine ⟨Λ * M_A, ε_in, d_min, by positivity, hεin_pos, hdmin_pos, ?_⟩
  intro N lam Bhat k Φ Z hN hk hlam_lo hlam_hi hB hZ_per hZ_cm hΦ
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam_lo
  have hεin_1 : ε_in ≤ 1 := by rw [hεin_def]; exact min_le_left _ _
  have hεin_sv : S_cm * ε_in ≤ ε_sv := by
    have h1 : ε_in ≤ ε_sv / S_cm := by rw [hεin_def]; exact min_le_right _ _
    have h2 := (le_div_iff₀ hScm_pos).1 h1; linarith
  have hk_sv : KindOK d_sv k := by
    cases k with
    | none => trivial
    | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_fl : KindOK d_fl k := by
    cases k with
    | none => trivial
    | some d => exact ((le_max_right _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  have hZt_per : PerX (N / lam) Zt := fun p => by
    dsimp only [Zt]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam.ne']]
    exact hZ_per (lam * p.1, p.2)
  have hZt_cm : CmLe P (m + 2) Zt ε_sv := by
    have h1 := cmLe_scaleX hP (c := lam) hZ_cm
    refine cmLe_mono_C ?_ h1
    have hpow : (max 1 |lam|) ^ (m + 2) ≤ S_cm := by
      rw [abs_of_pos hlam, hScm_def]
      exact pow_le_pow_left₀ (by positivity) (max_le hΛ hlam_hi) (m + 2)
    exact (mul_le_mul_of_nonneg_right hpow hεin_pos.le).trans hεin_sv
  have hN'_ge : 1 / Λ ≤ N / lam := by
    rw [one_div]; exact (inv_anti₀ hlam hlam_hi).trans (by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right hN hlam.le)
  have hSV_bd := hSV (N / lam) k hN'_ge hk_sv Zt ε_sv hZt_per le_rfl hZt_cm
  have hVsub_cm : CmLe P m (fun q => (graphVel ϱ k P lam Z q).1 - (graphVel ϱ k P lam (fun _ => 0) q).1)
      ((max 1 Λ) ^ m * (max C_sv 0 * ε_sv)) := by
    have hsc := cmLe_scaleX hP (c := lam⁻¹) (cmLe_mono_order (by omega : m ≤ m + 1) hSV_bd.1)
    have hcongr : CmLe P m (fun q => (graphVel ϱ k P lam Z q).1 - (graphVel ϱ k P lam (fun _ => 0) q).1)
        ((max 1 |lam⁻¹|) ^ m * (C_sv * ε_sv)) :=
      cmLe_congr hP (fun q _ => by
        rw [graphVel_scaleX ϱ k P hlam.ne' Z q, graphVel_scaleX ϱ k P hlam.ne' (fun _ => 0) q]
        simp only [Zt, inv_mul_eq_div, Prod.fst_sub]) hsc
    refine cmLe_mono_C ?_ hcongr
    have hinv_le : |lam⁻¹| ≤ Λ := by
      rw [abs_of_pos (inv_pos.2 hlam)]; exact (inv_le_iff_one_le_mul₀ hlam).2
        (by have := (inv_le_iff_one_le_mul₀ hΛ_pos).1 hlam_lo; linarith)
    have hpow : (max 1 |lam⁻¹|) ^ m ≤ (max 1 Λ) ^ m :=
      pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hinv_le) _
    have hC_le : C_sv * ε_sv ≤ max C_sv 0 * ε_sv := mul_le_mul_of_nonneg_right (le_max_left _ _) hεsv_pos.le
    exact (mul_le_mul_of_nonneg_left hC_le (by positivity)).trans (mul_le_mul_of_nonneg_right hpow (by positivity))
  have hV0_cm : CmLe P m (fun q => (graphVel ϱ k P lam (fun _ => 0) q).1) (C_fl + M_U) := by
    have hnone_eq : ∀ q, (graphVel ϱ none P lam (fun _ => 0) q).1 = stripU P q.2 := fun q => by
      have hth : physScalar P lam (fun _ => 0) = fun v => P.b v.2 := by
        ext v; exact graphScalar_flat P hP (lam * v.1, v.2)
      dsimp only [graphVel, selfVel, fullVel]
      rw [hth, add_zero, (fullVel_flat ϱ P hP _).limUnder_eq]
    have hV0_sub : CmLe P m (fun q => (graphVel ϱ k P lam (fun _ => 0) q).1 - stripU P q.2) C_fl := by
      cases k with
      | none => exact cmLe_congr hP (fun q _ => by rw [hnone_eq q, sub_self]) (cmLe_zero hCfl_pos.le)
      | some d =>
        have hd_ge1 : 1 ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans (by rw [← hdmin_def]; exact hk)
        have hfl := (hFlat d lam hk_fl hlam).1
        refine cmLe_mono_C (div_le_self hCfl_pos.le hd_ge1) (cmLe_congr hP (fun q _ => ?_) hfl)
        simp only [Prod.fst_sub, hnone_eq q]
    exact cmLe_congr hP (fun q _ => by ring) (cmLe_add hP hV0_sub hMU)
  have hV_cm := cmLe_congr hP (fun q _ => by ring) (cmLe_add hP hVsub_cm hV0_cm)
  have hB_cm : CmLe P m (fun q => Bhat * (q.2 + Z q)) (Λ * (max P.hi 1 + 1)) := by
    have hy : CmLe P m (fun q : ℝ × ℝ => q.2) (max P.hi 1) := by
      simpa only [one_mul, abs_one] using cmLe_snd_mul hP (m := m) 1
    have hadd := cmLe_add hP hy (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega : m ≤ m + 2) hZ_cm))
    exact cmLe_mono_C (mul_le_mul_of_nonneg_right hB (by positivity)) (cmLe_const_mul hP (t := Bhat) hadd)
  have hΦ_cm : CmLe P m (fun q => (Φ (q.1, q.2 + Z q)).1) (C_c * Λ) := by
    refine hComp (fun z => (Φ z).1) Z Λ hΛ_pos.le (hΦ.1.fst.of_le (Nat.cast_le.2 (by omega))) (fun r hr z => ?_)
      (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega : m ≤ m + 2) hZ_cm))
    change ‖iteratedFDeriv ℝ r ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ Φ) z‖ ≤ Λ
    rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left ((hΦ.1.of_le (Nat.cast_le.2 (by omega : r ≤ m + 2))).contDiffAt) le_rfl]
    exact ((ContinuousLinearMap.fst ℝ ℝ ℝ).norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_mul (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (hΦ.2 r (by omega) z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hAZ_cm : CmLe P m (graphAZ ϱ k P lam Bhat Φ Z) M_A :=
    cmLe_mono_C (by rw [hMA_def]; linarith)
      (cmLe_congr hP (fun q _ => by dsimp only [graphAZ, graphA, graphVel]) (cmLe_add hP (cmLe_add hP hV_cm hB_cm) hΦ_cm))
  have hsc := cmLe_const_mul hP (t := lam) hAZ_cm
  rw [abs_of_pos hlam] at hsc
  exact cmLe_mono_C (mul_le_mul_of_nonneg_right hlam_hi hMA_pos.le) hsc

/-- **Order-zero `H^{m-1}` operator bound on `lam * dxT ϱ k lam P Z (P.p * f)`** (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`):
combines `dxT_flat_hmLe` (at `k = none, Z = 0`) with `dxT_diff_hmLe` (`LinFEarly.lean`). -/
theorem dxT_hmLe_bound (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C ε_in d_min : ℝ, 0 < C ∧ 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {lam : ℝ} {k : Option ℝ} {Z f : ℝ × ℝ → ℝ} {B ζ : ℝ},
        1 ≤ N → KindOK d_min k → Λ⁻¹ ≤ lam → lam ≤ Λ →
        PerX N Z → CmLe P (m + 2) Z ε_in →
        0 ≤ B → 0 ≤ ζ → HmGraph N P m f B → HmLe N P (m - 1) f ζ →
        HmLe N P (m - 1) (fun a => lam * dxT ϱ k lam P Z (fun q => P.p q.2 * f q) a) (C * ζ) := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨C_fl, hCfl_pos, hFlat⟩ := dxT_flat_hmLe ϱ hP hm hΛ
  obtain ⟨C_d, ε_d, d_d, hCd_pos, hεd_pos, hdd_4, hDiff⟩ := dxT_diff_hmLe ϱ hP m hm
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ (m + 2) := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min 1 (ε_d / S_cm) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by rw [hεin_def]; exact lt_min zero_lt_one (div_pos hεd_pos hScm_pos)
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max d_d 1 := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by rw [hdmin_def]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C, hC_def⟩ : ∃ x : ℝ, x = C_fl + C_d * Λ ^ m * (ε_d + 1) := ⟨_, rfl⟩
  refine ⟨C, ε_in, d_min, by rw [hC_def]; positivity, hεin_pos, hdmin_pos, ?_⟩
  intro N lam k Z f B ζ hN hk hlam_lo hlam_hi hZ_per hZ_cm hB hζ hf_gr hf_m1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam_lo
  have hk_d : KindOK d_d k := by
    cases k with
    | none => trivial
    | some d => exact (le_max_left _ _).trans (by rw [← hdmin_def]; exact hk)
  have hdinv : ∀ d : ℝ, k = some d → 1 / d ≤ 1 := fun d hd => by
    rw [hd] at hk; have hd1 : 1 ≤ d := (le_max_right _ _).trans (by rw [← hdmin_def]; exact hk)
    exact div_le_one_of_le₀ hd1 (by linarith)
  have hZt_cm : CmLe P (m + 2) (fun p => Z (lam * p.1, p.2)) ε_d := by
    have h1 := cmLe_scaleX hP (c := lam) hZ_cm
    refine cmLe_mono_C ?_ h1
    have hpow : (max 1 |lam|) ^ (m + 2) ≤ S_cm := by
      rw [abs_of_pos hlam, hScm_def]; exact pow_le_pow_left₀ (by positivity) (max_le hΛ hlam_hi) _
    have hε : S_cm * ε_in ≤ ε_d := by
      have h2 : ε_in ≤ ε_d / S_cm := by rw [hεin_def]; exact min_le_right _ _
      have h3 := (le_div_iff₀ hScm_pos).1 h2; linarith
    exact (mul_le_mul_of_nonneg_right hpow hεin_pos.le).trans hε
  have hfl := hFlat hN1 hlam_lo hlam_hi hB hζ hf_gr hf_m1
  have hdf := hDiff (m - 1) (Or.inl rfl) N lam k Z f ε_d 1 ζ hN hlam hk_d hdinv zero_le_one
    hZ_per hεd_pos.le le_rfl hZt_cm hf_gr.per hζ hf_m1
  -- Identify `sobolevRep N P f = f` on `univ ×ˢ P.E` (since `f` is `ContinuousOn`!):
  have hrep_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E → sobolevRep N P f p = f p := fun p hp =>
    sobolevRep_eq_of_continuousOn hN hP hζ hf_gr.per hf_gr.c1.continuousOn
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ m - 1) hf_m1) ⟨trivial, hp⟩
  have hdxT_rep : ∀ a : ℝ × ℝ, a.2 ∈ P.E →
      lam * (dxT ϱ k lam P Z (fun p => P.p p.2 * sobolevRep N P f p) a -
        dxT ϱ none lam P (fun _ => 0) (fun p => P.p p.2 * sobolevRep N P f p) a) =
      lam * dxT ϱ k lam P Z (fun p => P.p p.2 * f p) a -
        lam * dxT ϱ none lam P (fun _ => 0) (fun p => P.p p.2 * f p) a := fun a _ => by
    rw [dxT_congr_E ϱ k lam hP Z (fun q hq => by rw [hrep_eq q hq]),
        dxT_congr_E ϱ none lam hP (fun _ => 0) (fun q hq => by rw [hrep_eq q hq])]; ring
  have hmax_lam : (max lam lam⁻¹) ^ m ≤ Λ ^ m := by
    have hinv : lam⁻¹ ≤ Λ := (inv_le_iff_one_le_mul₀ hlam).2
      (by have := (inv_le_iff_one_le_mul₀ hΛ_pos).1 hlam_lo; linarith)
    exact pow_le_pow_left₀ (by positivity) (max_le hlam_hi hinv) m
  have hdf' : HmLe N P (m - 1) (fun a => lam * dxT ϱ k lam P Z (fun q => P.p q.2 * f q) a -
      lam * dxT ϱ none lam P (fun _ => 0) (fun q => P.p q.2 * f q) a)
      (C_d * Λ ^ m * (ε_d + 1) * ζ) :=
    hmLe_mono_C' hP (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmax_lam hCd_pos.le) (by positivity)) hζ)
      (hmLe_congr_E' hN_pos hP hdxT_rep hdf)
  have hsum := hmLe_add' hN_pos hP (by positivity) (by positivity) hfl hdf'
  refine hmLe_mono_C' hP (by positivity) (by rw [hC_def]; ring_nf; exact le_rfl)
    (hmLe_congr_E' hN_pos hP (fun a _ => by ring) hsum)

/-! ### Section 2: `H^{m-1}` Continuity of `transportCoeff`, `graphF`, `linF`, `flatL`, `quadQ` -/

/-- Uniform `HmLe N P (m - 1)` continuity of `transportCoeff ϱ k P lam Bhat Φ Z u` in
`(lam, Bhat, Φ, Z)` at fixed `HmGraph N P m u η_in` (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`). -/
theorem transportCoeff_cont_Hm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in η_in d_min : ℝ, 0 < ε_in ∧ 0 < η_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {k : Option ℝ} {u : ℝ × ℝ → ℝ} {ε_out : ℝ},
        1 ≤ N → KindOK d_min k → HmGraph N P m u η_in → 0 < ε_out →
        ∃ δ > 0, ∀ {lam₁ lam₂ Bhat₁ Bhat₂ : ℝ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
          Λ⁻¹ ≤ lam₁ → lam₁ ≤ Λ → Λ⁻¹ ≤ lam₂ → lam₂ ≤ Λ →
          |Bhat₁| ≤ Λ → |Bhat₂| ≤ Λ →
          PerX N Φ₁ → PerX N Φ₂ → FieldCmLe (m + 2) Φ₁ Λ → FieldCmLe (m + 2) Φ₂ Λ →
          PerX N Z₁ → PerX N Z₂ → CmLe P (m + 2) Z₁ ε_in → CmLe P (m + 2) Z₂ ε_in →
          |lam₁ - lam₂| ≤ δ → |Bhat₁ - Bhat₂| ≤ δ →
          FieldCmLe (m + 2) (fun p => Φ₁ p - Φ₂ p) δ →
          CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) δ →
          HmLe N P (m - 1) (fun q =>
            transportCoeff ϱ k P lam₁ Bhat₁ Φ₁ Z₁ u q -
            transportCoeff ϱ k P lam₂ Bhat₂ Φ₂ Z₂ u q) ε_out := by
  have hΛ_pos : 0 < Λ := by linarith
  have hΛ_inv_le : Λ⁻¹ ≤ Λ := (inv_le_one_of_one_le₀ hΛ).trans hΛ
  obtain ⟨ε_v, η_v, d_v, hεv_pos, hηv_pos, hdv_pos, hVelC⟩ :=
    graphVel_cont_Hm ϱ hP m hm zero_lt_one (inv_pos.2 hΛ_pos) hΛ_inv_le
  obtain ⟨C_Φ, hCΦ_pos, hΦC⟩ := hmLe_comp_Φ_diff hP hm
  obtain ⟨C_q, ε_q, d_q, hεq_pos, hQB⟩ := SQG.quadratic_bounds ϱ P hP m (by omega) Λ hΛ
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min ε_v ε_q) 1 := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by rw [hεin_def]; exact lt_min (lt_min hεv_pos hεq_pos) zero_lt_one
  obtain ⟨η_in, hηin_def⟩ : ∃ x : ℝ, x = min (min η_v ε_q) 1 := ⟨_, rfl⟩
  have hηin_pos : 0 < η_in := by rw [hηin_def]; exact lt_min (lt_min hηv_pos hεq_pos) zero_lt_one
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max (max d_v d_q) 1 := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by rw [hdmin_def]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨ε_in, η_in, d_min, hεin_pos, hηin_pos, hdmin_pos, ?_⟩
  intro N k u ε_out hN hk hu_gr hε_out
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hηin_v : η_in ≤ η_v := by rw [hηin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hηin_q : η_in ≤ ε_q := by rw [hηin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hηin_1 : η_in ≤ 1 := by rw [hηin_def]; exact min_le_right _ _
  have hεin_v : ε_in ≤ ε_v := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεin_q : ε_in ≤ ε_q := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hεin_1 : ε_in ≤ 1 := by rw [hεin_def]; exact min_le_right _ _
  have hk_v : KindOK d_v k := by
    cases k with
    | none => trivial
    | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_q : KindOK d_q k := by
    cases k with
    | none => trivial
    | some d => exact ((le_max_right _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hu_v : HmGraph N P m u η_v := ⟨hu_gr.per, hu_gr.c1, hmLe_mono_C' hP hηin_pos.le hηin_v hu_gr.bound⟩
  have h0_v : HmGraph N P m (fun _ => 0) η_v :=
    ⟨fun _ => rfl, contDiffOn_const, SQG.Nonlinear.HmLe_zero_fun N P m η_v⟩
  obtain ⟨δ_u, hδu_pos, hVel_u⟩ := hVelC hN1 hk_v hu_v (show 0 < ε_out / (6 * Λ) by positivity)
  obtain ⟨δ_0, hδ0_pos, hVel_0⟩ := hVelC hN1 hk_v h0_v (show 0 < ε_out / (6 * Λ) by positivity)
  obtain ⟨K_d, hKd_def⟩ : ∃ x : ℝ, x =
      Λ * η_in + 2 * Λ * (C_Φ * (1 + Λ) * (1 + √(N : ℝ))) + Λ * |C_q| * η_in + 1 := ⟨_, rfl⟩
  have hKd_pos : 0 < K_d := by rw [hKd_def]; positivity
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = min (min δ_u δ_0) (ε_out / (6 * K_d)) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact lt_min (lt_min hδu_pos hδ0_pos) (by positivity)
  refine ⟨δ, hδ_pos, ?_⟩
  intro lam₁ lam₂ Bhat₁ Bhat₂ Φ₁ Φ₂ Z₁ Z₂ hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi
    hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hlam_d hB_d hΦd hZd
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam₂_lo
  have hδ_u : δ ≤ δ_u := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ_0 : δ ≤ δ_0 := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ_err : K_d * δ ≤ ε_out / 6 := by
    have h1 : δ ≤ ε_out / (6 * K_d) := by rw [hδ_def]; exact min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 6 * K_d)).1 h1; linarith
  -- Term 1: `lam₁ * (V₁(Z₁ + u).1 - V₂(Z₂ + u).1)`:
  have ht1 : HmLe N P (m - 1) (fun q => lam₁ * ((graphVel ϱ k P lam₁ (fun p => Z₁ p + u p) q).1 -
      (graphVel ϱ k P lam₂ (fun p => Z₂ p + u p) q).1)) (ε_out / 6) := by
    have hv := (hVel_u hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hZ₁_per hZ₂_per
      (cmLe_mono_C hεin_v hZ₁_cm) (cmLe_mono_C hεin_v hZ₂_cm) (cmLe_mono_C hδ_u hZd) (hlam_d.trans hδ_u)).1
    have hsc := SQG.Nonlinear.HmLe_smul lam₁ hv
    rw [abs_of_pos hlam₁] at hsc
    refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun q _ => by simp only [Prod.fst_sub]) hsc)
    calc lam₁ * (ε_out / (6 * Λ)) ≤ Λ * (ε_out / (6 * Λ)) :=
          mul_le_mul_of_nonneg_right hlam₁_hi (by positivity)
      _ = ε_out / 6 := by field_simp [hΛ_pos.ne']
  -- Term 2: `-lam₁ * (V₁(Z₁).1 - V₂(Z₂).1)`:
  have ht2 : HmLe N P (m - 1) (fun q => -(lam₁ * ((graphVel ϱ k P lam₁ Z₁ q).1 - (graphVel ϱ k P lam₂ Z₂ q).1)))
      (ε_out / 6) := by
    have hv := (hVel_0 hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hZ₁_per hZ₂_per
      (cmLe_mono_C hεin_v hZ₁_cm) (cmLe_mono_C hεin_v hZ₂_cm) (cmLe_mono_C hδ_0 hZd) (hlam_d.trans hδ_0)).1
    have hsc := SQG.Nonlinear.HmLe_smul (-lam₁) hv
    rw [abs_neg, abs_of_pos hlam₁] at hsc
    refine hmLe_mono_C' hP (by positivity) ?_
      (hmLe_congr_E' hN_pos hP (fun q _ => by simp only [add_zero, Prod.fst_sub]; ring) hsc)
    calc lam₁ * (ε_out / (6 * Λ)) ≤ Λ * (ε_out / (6 * Λ)) :=
          mul_le_mul_of_nonneg_right hlam₁_hi (by positivity)
      _ = ε_out / 6 := by field_simp [hΛ_pos.ne']
  -- Term 3: `lam₁ * (Bhat₁ - Bhat₂) * u`:
  have ht3 : HmLe N P (m - 1) (fun q => lam₁ * ((Bhat₁ - Bhat₂) * u q)) (Λ * η_in * δ) := by
    have hsc := SQG.Nonlinear.HmLe_smul (lam₁ * (Bhat₁ - Bhat₂)) (Nonlinear.HmLe_mono_m (by omega : m - 1 ≤ m) hu_gr.bound)
    refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun q _ => by ring) hsc)
    rw [abs_mul, abs_of_pos hlam₁]
    calc lam₁ * |Bhat₁ - Bhat₂| * η_in ≤ Λ * δ * η_in :=
          mul_le_mul_of_nonneg_right (mul_le_mul hlam₁_hi hB_d (abs_nonneg _) hΛ_pos.le) hηin_pos.le
      _ = Λ * η_in * δ := by ring
  -- Term 4: `lam₁ * (Φ₁(Z₁ + u).1 - Φ₂(Z₂ + u).1)`:
  have ht4 : HmLe N P (m - 1) (fun q => lam₁ * ((Φ₁ (q.1, q.2 + Z₁ q + u q)).1 - (Φ₂ (q.1, q.2 + Z₂ q + u q)).1))
      (Λ * (C_Φ * (1 + Λ) * (1 + √(N : ℝ)) * δ)) := by
    have hφ := (hΦC hN1 hΛ_pos.le hηin_pos.le hηin_1 hδ_pos.le hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hΦd hZ₁_per hZ₂_per
      (cmLe_mono_C hεin_1 hZ₁_cm) (cmLe_mono_C hεin_1 hZ₂_cm) hZd hu_gr.bound).1
    have hsc := SQG.Nonlinear.HmLe_smul lam₁ hφ
    rw [abs_of_pos hlam₁] at hsc
    exact hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right hlam₁_hi (by positivity))
      (hmLe_congr_E' hN_pos hP (fun q _ => by simp only [Prod.fst_sub]) hsc)
  -- Term 5: `-lam₁ * (Φ₁(Z₁).1 - Φ₂(Z₂).1)`:
  have ht5 : HmLe N P (m - 1) (fun q => -(lam₁ * ((Φ₁ (q.1, q.2 + Z₁ q)).1 - (Φ₂ (q.1, q.2 + Z₂ q)).1)))
      (Λ * (C_Φ * (1 + Λ) * (1 + √(N : ℝ)) * δ)) := by
    have hφ := (hΦC hN1 hΛ_pos.le hηin_pos.le hηin_1 hδ_pos.le hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hΦd hZ₁_per hZ₂_per
      (cmLe_mono_C hεin_1 hZ₁_cm) (cmLe_mono_C hεin_1 hZ₂_cm) hZd (SQG.Nonlinear.HmLe_zero_fun N P m η_in)).1
    have hsc := SQG.Nonlinear.HmLe_smul (-lam₁) hφ
    rw [abs_neg, abs_of_pos hlam₁] at hsc
    exact hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right hlam₁_hi (by positivity))
      (hmLe_congr_E' hN_pos hP (fun q _ => by simp only [add_zero, Prod.fst_sub]; ring) hsc)
  -- Term 6: `((lam₁ - lam₂) / lam₂) * transportCoeff₂(Z₂, u)`:
  have ht6 : HmLe N P (m - 1) (fun q => ((lam₁ - lam₂) / lam₂) * transportCoeff ϱ k P lam₂ Bhat₂ Φ₂ Z₂ u q)
      (Λ * |C_q| * η_in * δ) := by
    have href2 : RefOK P m Λ ε_q N lam₂ Bhat₂ Φ₂ Z₂ :=
      ⟨hlam₂_lo, hlam₂_hi, hB₂, hΦ₂, hΦ₂_per, hZ₂_per, cmLe_mono_C hεin_q hZ₂_cm⟩
    have htc2 := (hQB N lam₂ Bhat₂ k Φ₂ Z₂ u η_in hN1 hk_q href2 hηin_pos.le hηin_q hu_gr).1
    have htc2_m1 : HmLe N P (m - 1) (transportCoeff ϱ k P lam₂ Bhat₂ Φ₂ Z₂ u) (|C_q| * η_in) := by
      have h := hmLe_abs (Nonlinear.HmLe_mono_m (by omega : m - 1 ≤ m) htc2)
      rwa [abs_mul, abs_of_nonneg hηin_pos.le] at h
    have hsc := SQG.Nonlinear.HmLe_smul ((lam₁ - lam₂) / lam₂) htc2_m1
    refine hmLe_mono_C' hP (by positivity) ?_ hsc
    rw [abs_div, abs_of_pos hlam₂]
    have hinv2 : lam₂⁻¹ ≤ Λ := (inv_le_iff_one_le_mul₀ hlam₂).2
      (by have := (inv_le_iff_one_le_mul₀ hΛ_pos).1 hlam₂_lo; linarith)
    calc |lam₁ - lam₂| / lam₂ * (|C_q| * η_in) = lam₂⁻¹ * |lam₁ - lam₂| * (|C_q| * η_in) := by ring
      _ ≤ Λ * δ * (|C_q| * η_in) := mul_le_mul_of_nonneg_right (mul_le_mul hinv2 hlam_d (abs_nonneg _) hΛ_pos.le) (by positivity)
      _ = Λ * |C_q| * η_in * δ := by ring
  -- Combine all 6 terms:
  have h12 := hmLe_add' hN_pos hP (by positivity) (by positivity) ht1 ht2
  have h34 := hmLe_add' hN_pos hP (by positivity) (by positivity) ht3 ht4
  have h56 := hmLe_add' hN_pos hP (by positivity) (by positivity) ht5 ht6
  have h3456 := hmLe_add' hN_pos hP (by positivity) (by positivity) h34 h56
  have hall := hmLe_add' hN_pos hP (by positivity) (by positivity) h12 h3456
  refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun q _ => ?_) hall)
  · have hsum_kd : Λ * η_in * δ + Λ * (C_Φ * (1 + Λ) * (1 + √(N : ℝ)) * δ) +
        (Λ * (C_Φ * (1 + Λ) * (1 + √(N : ℝ)) * δ) + Λ * |C_q| * η_in * δ) ≤ K_d * δ := by
      rw [hKd_def]; nlinarith [hδ_pos]
    linarith
  · dsimp only [transportCoeff, graphAZ, graphA, graphVel]
    have h1 : (q.2 + (Z₁ q + u q)) = (q.2 + Z₁ q + u q) := by ring
    have h2 : (q.2 + (Z₂ q + u q)) = (q.2 + Z₂ q + u q) := by ring
    rw [h1, h2]
    field_simp [hlam₂.ne']
    ring

/-- Uniform `HmLe N P (m - 1)` continuity of `graphF ϱ k P lam Bhat Φ (Z + u)` in
`(lam, Bhat, Φ, Z)` at fixed `HmGraph N P m u η_in` (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`). -/
theorem graphF_cont_Hm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in η_in d_min : ℝ, 0 < ε_in ∧ 0 < η_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {k : Option ℝ} {u : ℝ × ℝ → ℝ} {ε_out : ℝ},
        1 ≤ N → KindOK d_min k → HmGraph N P m u η_in → 0 < ε_out →
        ∃ δ > 0, ∀ {lam₁ lam₂ Bhat₁ Bhat₂ : ℝ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
          Λ⁻¹ ≤ lam₁ → lam₁ ≤ Λ → Λ⁻¹ ≤ lam₂ → lam₂ ≤ Λ →
          |Bhat₁| ≤ Λ → |Bhat₂| ≤ Λ →
          PerX N Φ₁ → PerX N Φ₂ → FieldCmLe (m + 2) Φ₁ Λ → FieldCmLe (m + 2) Φ₂ Λ →
          PerX N Z₁ → PerX N Z₂ → CmLe P (m + 2) Z₁ ε_in → CmLe P (m + 2) Z₂ ε_in →
          |lam₁ - lam₂| ≤ δ → |Bhat₁ - Bhat₂| ≤ δ →
          FieldCmLe (m + 2) (fun p => Φ₁ p - Φ₂ p) δ →
          CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) δ →
          HmLe N P (m - 1) (fun q =>
            graphF ϱ k P lam₁ Bhat₁ Φ₁ (fun p => Z₁ p + u p) q -
            graphF ϱ k P lam₂ Bhat₂ Φ₂ (fun p => Z₂ p + u p) q) ε_out := by
  have hΛ_pos : 0 < Λ := by linarith
  have hΛ_inv_le : Λ⁻¹ ≤ Λ := (inv_le_one_of_one_le₀ hΛ).trans hΛ
  obtain ⟨ε_v, η_v, d_v, hεv_pos, hηv_pos, hdv_pos, hVelC⟩ :=
    graphVel_cont_Hm ϱ hP m hm zero_lt_one (inv_pos.2 hΛ_pos) hΛ_inv_le
  obtain ⟨ε_tc, η_tc, d_tc, hεtc_pos, hηtc_pos, hdtc_pos, hTCC⟩ :=
    transportCoeff_cont_Hm ϱ hP hm hΛ
  obtain ⟨ε_az, d_az, hεaz_pos, hdaz_pos, hAZC⟩ := cmLe_lam_graphAZ_diff ϱ hP hm hΛ
  obtain ⟨M_AZ, ε_azb, d_azb, hMAZ_pos, hεazb_pos, hdazb_pos, hAZB⟩ := cmLe_lam_graphAZ_bound ϱ hP hm hΛ
  obtain ⟨C_Φ, hCΦ_pos, hΦC⟩ := hmLe_comp_Φ_diff hP hm
  obtain ⟨C_q, ε_q, d_q, hεq_pos, hQB⟩ := SQG.quadratic_bounds ϱ P hP m (by omega) Λ hΛ
  obtain ⟨C_m, hCm_pos, hMul⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  obtain ⟨C_cm, hCcm_pos, hCmHm⟩ := cmLe_mul_hmLe hP (m - 1)
  obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP (m - 1)
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min (min ε_v ε_tc) (min ε_az ε_azb)) (min ε_q 1) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by
    rw [hεin_def]; exact lt_min (lt_min (lt_min hεv_pos hεtc_pos) (lt_min hεaz_pos hεazb_pos)) (lt_min hεq_pos zero_lt_one)
  obtain ⟨η_in, hηin_def⟩ : ∃ x : ℝ, x = min (min η_v η_tc) (min ε_q 1) := ⟨_, rfl⟩
  have hηin_pos : 0 < η_in := by
    rw [hηin_def]; exact lt_min (lt_min hηv_pos hηtc_pos) (lt_min hεq_pos zero_lt_one)
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max (max (max d_v d_tc) (max d_az d_azb)) (max d_q 1) := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by
    rw [hdmin_def]; exact lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ε_in, η_in, d_min, hεin_pos, hηin_pos, hdmin_pos, ?_⟩
  intro N k u ε_out hN hk hu_gr hε_out
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hεin_v : ε_in ≤ ε_v := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεin_tc : ε_in ≤ ε_tc := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεin_az : ε_in ≤ ε_az := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεin_azb : ε_in ≤ ε_azb := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεin_q : ε_in ≤ ε_q := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεin_1 : ε_in ≤ 1 := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hηin_v : η_in ≤ η_v := by rw [hηin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hηin_tc : η_in ≤ η_tc := by rw [hηin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hηin_q : η_in ≤ ε_q := by rw [hηin_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hηin_1 : η_in ≤ 1 := by rw [hηin_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hk_v : KindOK d_v k := by
    cases k with
    | none => trivial
    | some d => exact (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_tc : KindOK d_tc k := by
    cases k with
    | none => trivial
    | some d => exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_az : KindOK d_az k := by
    cases k with
    | none => trivial
    | some d => exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_azb : KindOK d_azb k := by
    cases k with
    | none => trivial
    | some d => exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_q : KindOK d_q k := by
    cases k with
    | none => trivial
    | some d => exact ((le_max_left _ _).trans (le_max_right _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hu_v : HmGraph N P m u η_v := ⟨hu_gr.per, hu_gr.c1, hmLe_mono_C' hP hηin_pos.le hηin_v hu_gr.bound⟩
  have hu_tc : HmGraph N P m u η_tc := ⟨hu_gr.per, hu_gr.c1, hmLe_mono_C' hP hηin_pos.le hηin_tc hu_gr.bound⟩
  -- Uniform `H^{m-1}` bound on `D₁ = dx Z₁ + dx u`:
  obtain ⟨M_D, hMD_def⟩ : ∃ x : ℝ, x = C_hm * √(N : ℝ) * ε_in + η_in + 1 := ⟨_, rfl⟩
  have hMD_pos : 0 < M_D := by rw [hMD_def]; positivity
  -- Uniform `H^{m-1}` bound on `A₂ = lam₂ * graphAZ₂(Z₂) + transportCoeff₂(Z₂, u)`:
  obtain ⟨M_A, hMA_def⟩ : ∃ x : ℝ, x = C_hm * √(N : ℝ) * M_AZ + |C_q| * η_in + 1 := ⟨_, rfl⟩
  have hMA_pos : 0 < M_A := by rw [hMA_def]; positivity
  obtain ⟨δ_v, hδv_pos, hVel_d⟩ := hVelC hN1 hk_v hu_v (show 0 < ε_out / 5 by positivity)
  obtain ⟨δ_tc, hδtc_pos, hTC_d⟩ := hTCC hN hk_tc hu_tc (show 0 < ε_out / (5 * C_m * M_D) by positivity)
  obtain ⟨δ_az, hδaz_pos, hAZ_d⟩ := hAZC hN1 hk_az (show 0 < ε_out / (5 * C_cm * M_D) by positivity)
  obtain ⟨K_d, hKd_def⟩ : ∃ x : ℝ, x =
      C_Φ * (1 + Λ) * (1 + √(N : ℝ)) + C_m * M_A * (C_hm * √(N : ℝ)) + 1 := ⟨_, rfl⟩
  have hKd_pos : 0 < K_d := by rw [hKd_def]; positivity
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = min (min δ_v (min δ_tc δ_az)) (ε_out / (5 * K_d)) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact lt_min (lt_min hδv_pos (lt_min hδtc_pos hδaz_pos)) (by positivity)
  refine ⟨δ, hδ_pos, ?_⟩
  intro lam₁ lam₂ Bhat₁ Bhat₂ Φ₁ Φ₂ Z₁ Z₂ hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi
    hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hlam_d hB_d hΦd hZd
  have hδ_v : δ ≤ δ_v := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ_tc : δ ≤ δ_tc := by rw [hδ_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_az : δ ≤ δ_az := by rw [hδ_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_err : K_d * δ ≤ ε_out / 5 := by
    have h1 : δ ≤ ε_out / (5 * K_d) := by rw [hδ_def]; exact min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 5 * K_d)).1 h1; linarith
  -- Term 1: `V₁(Z₁ + u).2 - V₂(Z₂ + u).2`:
  have ht1 : HmLe N P (m - 1) (fun q => (graphVel ϱ k P lam₁ (fun p => Z₁ p + u p) q).2 -
      (graphVel ϱ k P lam₂ (fun p => Z₂ p + u p) q).2) (ε_out / 5) :=
    hmLe_congr_E' hN_pos hP (fun q _ => by simp only [Prod.snd_sub])
      (hVel_d hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hZ₁_per hZ₂_per
        (cmLe_mono_C hεin_v hZ₁_cm) (cmLe_mono_C hεin_v hZ₂_cm) (cmLe_mono_C hδ_v hZd) (hlam_d.trans hδ_v)).2
  -- Term 2: `Φ₁(Z₁ + u).2 - Φ₂(Z₂ + u).2`:
  have ht2 : HmLe N P (m - 1) (fun q => (Φ₁ (q.1, q.2 + Z₁ q + u q)).2 - (Φ₂ (q.1, q.2 + Z₂ q + u q)).2)
      (C_Φ * (1 + Λ) * (1 + √(N : ℝ)) * δ) :=
    hmLe_congr_E' hN_pos hP (fun q _ => by simp only [Prod.snd_sub])
      (hΦC hN1 hΛ_pos.le hηin_pos.le hηin_1 hδ_pos.le hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hΦd hZ₁_per hZ₂_per
        (cmLe_mono_C hεin_1 hZ₁_cm) (cmLe_mono_C hεin_1 hZ₂_cm) hZd hu_gr.bound).2
  -- Bounds on `D₁ = dx Z₁ + dx u`, `D₁ - D₂ = dx (Z₁ - Z₂)`, `A₂`:
  have hdxZ1_cm : CmLe P (m - 1) (dx Z₁) ε_in :=
    cmLe_dx hP (cmLe_mono_order (by omega : m - 1 + 1 ≤ m + 2) hZ₁_cm)
  have hdxZ1_per : PerX N (dx Z₁) := fun q => by
    dsimp only [dx]
    have hfn : (fun x => Z₁ (x, q.2)) = fun x => Z₁ (x + 2 * π * N, q.2) := funext fun x => (hZ₁_per (x, q.2)).symm
    have hsh := deriv_comp_add_const (fun x => Z₁ (x, q.2)) (2 * π * N) q.1
    rw [← hfn] at hsh; exact hsh.symm
  have hD1_hm : HmLe N P (m - 1) (fun q => dx Z₁ q + dx u q) M_D := by
    have h1 := hHmCm hN_pos hεin_pos.le hdxZ1_per hdxZ1_cm
    have h2 := hmLe_dx hP hN_pos (by omega : 1 ≤ m) hu_gr.per hu_gr.c1 hu_gr.bound
    exact hmLe_mono_C' hP (by positivity) (by rw [hMD_def]; linarith)
      (hmLe_add' hN_pos hP (by positivity) hηin_pos.le h1 h2)
  -- Term 3: `-((lam₁ A_{Z₁} - lam₂ A_{Z₂}) * D₁)`:
  have ht3 : HmLe N P (m - 1) (fun q => -((lam₁ * graphAZ ϱ k P lam₁ Bhat₁ Φ₁ Z₁ q -
      lam₂ * graphAZ ϱ k P lam₂ Bhat₂ Φ₂ Z₂ q) * (dx Z₁ q + dx u q))) (ε_out / 5) := by
    have haz_d := hAZ_d hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hB₁ hB₂ hZ₁_per hZ₂_per
      (cmLe_mono_C hεin_az hZ₁_cm) (cmLe_mono_C hεin_az hZ₂_cm) hΦ₁ hΦ₂
      (hlam_d.trans hδ_az) (hB_d.trans hδ_az) (cmLe_mono_C hδ_az hZd)
      ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hδ_az⟩
    have haz_per : PerX N (fun q => lam₁ * graphAZ ϱ k P lam₁ Bhat₁ Φ₁ Z₁ q -
        lam₂ * graphAZ ϱ k P lam₂ Bhat₂ Φ₂ Z₂ q) := fun q => by
      dsimp only
      have h1 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam₁) hZ₁_per q)
      have h2 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam₂) hZ₂_per q)
      dsimp only [graphVel] at h1 h2
      unfold graphAZ graphA
      rw [h1, h2, hZ₁_per q, hZ₂_per q, hΦ₁_per (q.1, q.2 + Z₁ q), hΦ₂_per (q.1, q.2 + Z₂ q)]
    have hm_prod := hCmHm (N : ℝ) _ _ _ _ hN_pos (by positivity) hMD_pos.le haz_per haz_d hD1_hm
    have hneg := SQG.Nonlinear.HmLe_smul (-1) hm_prod
    rw [abs_neg, abs_one, one_mul] at hneg
    refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun q _ => by ring) hneg)
    have heq : C_cm * (ε_out / (5 * C_cm * M_D)) * M_D = ε_out / 5 := by
      field_simp [hCcm_pos.ne', hMD_pos.ne']
    linarith
  -- Term 4: `-((tc₁ - tc₂) * D₁)`:
  have ht4 : HmLe N P (m - 1) (fun q => -((transportCoeff ϱ k P lam₁ Bhat₁ Φ₁ Z₁ u q -
      transportCoeff ϱ k P lam₂ Bhat₂ Φ₂ Z₂ u q) * (dx Z₁ q + dx u q))) (ε_out / 5) := by
    have htc_d := hTC_d hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per
      (cmLe_mono_C hεin_tc hZ₁_cm) (cmLe_mono_C hεin_tc hZ₂_cm)
      (hlam_d.trans hδ_tc) (hB_d.trans hδ_tc)
      ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hδ_tc⟩ (cmLe_mono_C hδ_tc hZd)
    have hm_prod := hMul hN (by positivity) hMD_pos.le htc_d hD1_hm
    have hneg := SQG.Nonlinear.HmLe_smul (-1) hm_prod
    rw [abs_neg, abs_one, one_mul] at hneg
    refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun q _ => by ring) hneg)
    have heq : C_m * (ε_out / (5 * C_m * M_D)) * M_D = ε_out / 5 := by
      field_simp [hCm_pos.ne', hMD_pos.ne']
    linarith
  -- Term 5: `-((lam₂ A_{Z₂} + tc₂) * dx (Z₁ - Z₂))`:
  have ht5 : HmLe N P (m - 1) (fun q => -((lam₂ * graphAZ ϱ k P lam₂ Bhat₂ Φ₂ Z₂ q +
      transportCoeff ϱ k P lam₂ Bhat₂ Φ₂ Z₂ u q) * dx (fun p => Z₁ p - Z₂ p) q))
      (C_m * M_A * (C_hm * √(N : ℝ)) * δ) := by
    have haz2_cm := cmLe_mono_order (by omega : m - 1 ≤ m)
      (hAZB hN1 hk_azb hlam₂_lo hlam₂_hi hB₂ hZ₂_per (cmLe_mono_C hεin_azb hZ₂_cm) hΦ₂)
    have haz2_per : PerX N (fun q => lam₂ * graphAZ ϱ k P lam₂ Bhat₂ Φ₂ Z₂ q) := fun q => by
      dsimp only; congr 1
      have hlam₂ : 0 < lam₂ := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam₂_lo
      unfold graphAZ graphA
      have hv := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam₂) hZ₂_per q)
      dsimp only [graphVel] at hv
      rw [hv, hZ₂_per q, hΦ₂_per (q.1, q.2 + Z₂ q)]
    have haz2_hm := hHmCm hN_pos hMAZ_pos.le haz2_per haz2_cm
    have href2 : RefOK P m Λ ε_q N lam₂ Bhat₂ Φ₂ Z₂ :=
      ⟨hlam₂_lo, hlam₂_hi, hB₂, hΦ₂, hΦ₂_per, hZ₂_per, cmLe_mono_C hεin_q hZ₂_cm⟩
    have htc2_m := (hQB N lam₂ Bhat₂ k Φ₂ Z₂ u η_in hN1 hk_q href2 hηin_pos.le hηin_q hu_gr).1
    have htc2_hm : HmLe N P (m - 1) (transportCoeff ϱ k P lam₂ Bhat₂ Φ₂ Z₂ u) (|C_q| * η_in) := by
      have h := hmLe_abs (Nonlinear.HmLe_mono_m (by omega : m - 1 ≤ m) htc2_m)
      rwa [abs_mul, abs_of_nonneg hηin_pos.le] at h
    have hA2_hm : HmLe N P (m - 1) (fun q => lam₂ * graphAZ ϱ k P lam₂ Bhat₂ Φ₂ Z₂ q +
        transportCoeff ϱ k P lam₂ Bhat₂ Φ₂ Z₂ u q) M_A :=
      hmLe_mono_C' hP (by positivity) (by rw [hMA_def]; linarith)
        (hmLe_add' hN_pos hP (by positivity) (by positivity) haz2_hm htc2_hm)
    have hdxZd_cm : CmLe P (m - 1) (dx (fun p => Z₁ p - Z₂ p)) δ :=
      cmLe_dx hP (cmLe_mono_order (by omega : m - 1 + 1 ≤ m + 2) hZd)
    have hdxZd_per : PerX N (dx (fun p => Z₁ p - Z₂ p)) := fun q => by
      dsimp only [dx]
      have hfn : (fun x => Z₁ (x, q.2) - Z₂ (x, q.2)) = fun x => Z₁ (x + 2 * π * N, q.2) - Z₂ (x + 2 * π * N, q.2) :=
        funext fun x => by rw [hZ₁_per (x, q.2), hZ₂_per (x, q.2)]
      have hsh := deriv_comp_add_const (fun x => Z₁ (x, q.2) - Z₂ (x, q.2)) (2 * π * N) q.1
      rw [← hfn] at hsh; exact hsh.symm
    have hdxZd_hm := hHmCm hN_pos hδ_pos.le hdxZd_per hdxZd_cm
    have hm_prod := hMul hN hMA_pos.le (by positivity) hA2_hm hdxZd_hm
    have hneg := SQG.Nonlinear.HmLe_smul (-1) hm_prod
    rw [abs_neg, abs_one, one_mul] at hneg
    refine hmLe_mono_C' hP (by positivity) (by ring_nf; exact le_rfl)
      (hmLe_congr_E' hN_pos hP (fun q _ => by ring) hneg)
  -- Combine Terms 1..5 and verify pointwise algebraic identity on `univ ×ˢ P.E`:
  have h12 := hmLe_add' hN_pos hP (by positivity) (by positivity) ht1 ht2
  have h34 := hmLe_add' hN_pos hP (by positivity) (by positivity) ht3 ht4
  have h1234 := hmLe_add' hN_pos hP (by positivity) (by positivity) h12 h34
  have hall := hmLe_add' hN_pos hP (by positivity) (by positivity) h1234 ht5
  refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun q hq => ?_) hall)
  · have hkd : C_Φ * (1 + Λ) * (1 + √(N : ℝ)) * δ + C_m * M_A * (C_hm * √(N : ℝ)) * δ ≤ K_d * δ := by
      rw [hKd_def]; nlinarith [hδ_pos]
    linarith
  · have hdiff_x : ∀ (W : ℝ × ℝ → ℝ), ContDiffOn ℝ 1 W (univ ×ˢ P.E) →
        DifferentiableAt ℝ (fun x => W (x, q.2)) q.1 := fun W hW => by
      have h1 : DifferentiableOn ℝ (fun x => W (x, q.2)) univ :=
        (hW.differentiableOn one_ne_zero).comp (differentiable_id.prodMk (differentiable_const q.2)).differentiableOn
          (fun _ _ => ⟨trivial, hq⟩)
      exact (h1 q.1 trivial).differentiableAt Filter.univ_mem
    have hZ1_d := hdiff_x Z₁ (hZ₁_cm.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2)))
    have hZ2_d := hdiff_x Z₂ (hZ₂_cm.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2)))
    have hu_d := hdiff_x u hu_gr.c1
    have hd1 : deriv (fun x => Z₁ (x, q.2) + u (x, q.2)) q.1 = dx Z₁ q + dx u q :=
      deriv_add hZ1_d hu_d
    have hd2 : deriv (fun x => Z₂ (x, q.2) + u (x, q.2)) q.1 = dx Z₂ q + dx u q :=
      deriv_add hZ2_d hu_d
    have hdd : dx (fun p => Z₁ p - Z₂ p) q = dx Z₁ q - dx Z₂ q :=
      deriv_sub hZ1_d hZ2_d
    dsimp only [graphF, graphRHS, graphC, graphAZ, graphA, graphVel, transportCoeff]
    rw [hd1, hd2, hdd]
    have h1 : (q.2 + (Z₁ q + u q)) = (q.2 + Z₁ q + u q) := by ring
    have h2 : (q.2 + (Z₂ q + u q)) = (q.2 + Z₂ q + u q) := by ring
    rw [h1, h2]
    ring

/-- Uniform `HmLe N P (m - 1)` continuity of `linF ϱ k P lam Bhat Φ Z f` in `(lam, Bhat, Φ, Z)`
for ANY fixed `HmGraph N P m f B` (NO smallness required on `B`!).
Proved via the exact `1/t` identity `t * linF(Z) f = graphF(Z + t f) - graphF(Z) + transportCoeff(Z, t f) * dx(t f) - quadQ(Z, t f)`. -/
theorem linF_cont_Hm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in d_min : ℝ, 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {k : Option ℝ} {f : ℝ × ℝ → ℝ} {B ε_out : ℝ},
        1 ≤ N → KindOK d_min k → 0 ≤ B → HmGraph N P m f B → 0 < ε_out →
        ∃ δ > 0, ∀ {lam₁ lam₂ Bhat₁ Bhat₂ : ℝ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
          Λ⁻¹ ≤ lam₁ → lam₁ ≤ Λ → Λ⁻¹ ≤ lam₂ → lam₂ ≤ Λ →
          |Bhat₁| ≤ Λ → |Bhat₂| ≤ Λ →
          PerX N Φ₁ → PerX N Φ₂ → FieldCmLe (m + 2) Φ₁ Λ → FieldCmLe (m + 2) Φ₂ Λ →
          PerX N Z₁ → PerX N Z₂ → CmLe P (m + 2) Z₁ ε_in → CmLe P (m + 2) Z₂ ε_in →
          |lam₁ - lam₂| ≤ δ → |Bhat₁ - Bhat₂| ≤ δ →
          FieldCmLe (m + 2) (fun p => Φ₁ p - Φ₂ p) δ →
          CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) δ →
          HmLe N P (m - 1) (fun q =>
            linF ϱ k P lam₁ Bhat₁ Φ₁ Z₁ f q -
            linF ϱ k P lam₂ Bhat₂ Φ₂ Z₂ f q) ε_out := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨ε_f, η_f, d_f, hεf_pos, hηf_pos, hdf_pos, hFC⟩ := graphF_cont_Hm ϱ hP hm hΛ
  obtain ⟨C_q, ε_q, d_q, hεq_pos, hQB⟩ := SQG.quadratic_bounds ϱ P hP m (by omega) Λ hΛ
  obtain ⟨C_m, hCm_pos, hMul⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ 2 := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min ε_f ε_q) (stripExtSmallEps hP / S_cm) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by
    rw [hεin_def]; exact lt_min (lt_min hεf_pos hεq_pos) (div_pos (stripExtSmallEps_pos hP) hScm_pos)
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max d_f d_q := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by rw [hdmin_def]; exact lt_of_lt_of_le hdf_pos (le_max_left _ _)
  refine ⟨ε_in, d_min, hεin_pos, hdmin_pos, ?_⟩
  intro N k f B ε_out hN hk hB hf_gr hε_out
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hεin_f : ε_in ≤ ε_f := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεin_q : ε_in ≤ ε_q := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hεin_ext : S_cm * ε_in ≤ stripExtSmallEps hP := by
    have h1 : ε_in ≤ stripExtSmallEps hP / S_cm := by rw [hεin_def]; exact min_le_right _ _
    have h2 := (le_div_iff₀ hScm_pos).1 h1; linarith
  have hk_f : KindOK d_f k := by
    cases k with
    | none => trivial
    | some d => exact (le_max_left _ _).trans (by rw [← hdmin_def]; exact hk)
  have hk_q : KindOK d_q k := by
    cases k with
    | none => trivial
    | some d => exact (le_max_right _ _).trans (by rw [← hdmin_def]; exact hk)
  -- Choose `t > 0` small enough so `t * B ≤ min η_f ε_q` and quadratic/transport errors are `≤ ε_out / 6`:
  obtain ⟨K_t, hKt_def⟩ : ∃ x : ℝ, x = (C_m + 1) * (|C_q| + 1) * (B + 1) ^ 2 + 1 := ⟨_, rfl⟩
  have hKt_pos : 0 < K_t := by rw [hKt_def]; positivity
  obtain ⟨t, ht_def⟩ : ∃ x : ℝ, x = min (min η_f ε_q / (B + 1)) (ε_out / (6 * K_t)) := ⟨_, rfl⟩
  have ht_pos : 0 < t := by rw [ht_def]; exact lt_min (div_pos (lt_min hηf_pos hεq_pos) (by positivity)) (by positivity)
  have htB_le : t * B ≤ min η_f ε_q := by
    have h1 : t ≤ min η_f ε_q / (B + 1) := by rw [ht_def]; exact min_le_left _ _
    have h2 : t * (B + 1) ≤ min η_f ε_q := (le_div_iff₀ (by positivity : 0 < B + 1)).1 h1
    nlinarith [ht_pos]
  have htKt_le : t * K_t ≤ ε_out / 6 := by
    have h1 : t ≤ ε_out / (6 * K_t) := by rw [ht_def]; exact min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 6 * K_t)).1 h1; linarith
  let tf : ℝ × ℝ → ℝ := fun q => t * f q
  have htf_gr_q : HmGraph N P m tf (t * B) :=
    ⟨fun q => by dsimp only [tf]; rw [hf_gr.per q], contDiffOn_const.mul hf_gr.c1,
     by have h := SQG.Nonlinear.HmLe_smul t hf_gr.bound; rwa [abs_of_pos ht_pos] at h⟩
  have htf_gr_f : HmGraph N P m tf η_f :=
    ⟨htf_gr_q.per, htf_gr_q.c1, hmLe_mono_C' hP (by positivity) (htB_le.trans (min_le_left _ _)) htf_gr_q.bound⟩
  have h0_gr_f : HmGraph N P m (fun _ => 0) η_f :=
    ⟨fun _ => rfl, contDiffOn_const, SQG.Nonlinear.HmLe_zero_fun N P m η_f⟩
  obtain ⟨δ₁, hδ1_pos, hF_tf⟩ := hFC hN hk_f htf_gr_f (show 0 < t * (ε_out / 6) by positivity)
  obtain ⟨δ₂, hδ2_pos, hF_0⟩ := hFC hN hk_f h0_gr_f (show 0 < t * (ε_out / 6) by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ1_pos hδ2_pos, ?_⟩
  intro lam₁ lam₂ Bhat₁ Bhat₂ Φ₁ Φ₂ Z₁ Z₂ hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi
    hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hlam_d hB_d hΦd hZd
  have hlam₁ : 0 < lam₁ := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam₁_lo
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam₂_lo
  have hd1 : min δ₁ δ₂ ≤ δ₁ := min_le_left _ _
  have hd2 : min δ₁ δ₂ ≤ δ₂ := min_le_right _ _
  -- Helper: bound `t⁻¹ * (transportCoeff(Z, tf) * dx(tf) - quadQ(Z, tf))` by `ε_out / 3`:
  have hquad_err : ∀ (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      Λ⁻¹ ≤ lam → lam ≤ Λ → |Bhat| ≤ Λ → PerX N Φ → FieldCmLe (m + 2) Φ Λ →
      PerX N Z → CmLe P (m + 2) Z ε_in →
      HmLe N P (m - 1) (fun q => t⁻¹ * (transportCoeff ϱ k P lam Bhat Φ Z tf q * dx tf q -
        quadQ ϱ k P lam Bhat Φ Z tf q)) (ε_out / 3) := fun lam Bhat Φ Z hlo hhi hBb hΦp hΦc hZp hZc => by
    have href : RefOK P m Λ ε_q N lam Bhat Φ Z := ⟨hlo, hhi, hBb, hΦc, hΦp, hZp, cmLe_mono_C hεin_q hZc⟩
    have hqb := hQB N lam Bhat k Φ Z tf (t * B) hN1 hk_q href (by positivity) (htB_le.trans (min_le_right _ _)) htf_gr_q
    have htc_m1 : HmLe N P (m - 1) (transportCoeff ϱ k P lam Bhat Φ Z tf) (|C_q| * (t * B)) := by
      have h := hmLe_abs (Nonlinear.HmLe_mono_m (by omega : m - 1 ≤ m) hqb.1)
      rwa [abs_mul, abs_of_nonneg (by positivity : 0 ≤ t * B)] at h
    have hq_m1 : HmLe N P (m - 1) (quadQ ϱ k P lam Bhat Φ Z tf) (|C_q| * (t * B) ^ 2) := by
      have h := hmLe_abs (Nonlinear.HmLe_mono_m (by omega : m - 1 ≤ m) hqb.2)
      rwa [abs_mul, abs_of_nonneg (sq_nonneg (t * B))] at h
    have hdxtf : HmLe N P (m - 1) (dx tf) (t * B) :=
      hmLe_dx hP hN_pos (by omega : 1 ≤ m) htf_gr_q.per htf_gr_q.c1 htf_gr_q.bound
    have hprod := hMul hN (by positivity) (by positivity) htc_m1 hdxtf
    have hsub := hmLe_sub' hN_pos hP (by positivity) (by positivity) hprod hq_m1
    have hsc := SQG.Nonlinear.HmLe_smul t⁻¹ hsub
    rw [abs_of_pos (inv_pos.2 ht_pos)] at hsc
    refine hmLe_mono_C' hP (by positivity) ?_ hsc
    have hB_le : B ^ 2 ≤ (B + 1) ^ 2 := pow_le_pow_left₀ hB (by linarith) 2
    have hcm_le : C_m * |C_q| * B ^ 2 + |C_q| * B ^ 2 ≤ K_t := by
      rw [hKt_def]
      have h1 : (C_m + 1) * |C_q| * B ^ 2 ≤ (C_m + 1) * (|C_q| + 1) * (B + 1) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hB_le (sq_nonneg B) (by positivity)
      linarith
    calc t⁻¹ * (C_m * (|C_q| * (t * B)) * (t * B) + |C_q| * (t * B) ^ 2)
        = t * (C_m * |C_q| * B ^ 2 + |C_q| * B ^ 2) := by field_simp [ht_pos.ne']
      _ ≤ t * K_t := mul_le_mul_of_nonneg_left hcm_le ht_pos.le
      _ ≤ ε_out / 6 := htKt_le
      _ ≤ ε_out / 3 := by linarith
  -- Terms from `graphF_cont_Hm` at `tf` and `0`:
  have h1 : HmLe N P (m - 1) (fun q => t⁻¹ * (graphF ϱ k P lam₁ Bhat₁ Φ₁ (fun p => Z₁ p + tf p) q -
      graphF ϱ k P lam₂ Bhat₂ Φ₂ (fun p => Z₂ p + tf p) q)) (ε_out / 6) := by
    have hf1 := hF_tf hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per
      (cmLe_mono_C hεin_f hZ₁_cm) (cmLe_mono_C hεin_f hZ₂_cm)
      (hlam_d.trans hd1) (hB_d.trans hd1) ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hd1⟩ (cmLe_mono_C hd1 hZd)
    have hsc := SQG.Nonlinear.HmLe_smul t⁻¹ hf1
    rw [abs_of_pos (inv_pos.2 ht_pos)] at hsc
    refine hmLe_mono_C' hP (by positivity) ?_ hsc
    rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
  have h2 : HmLe N P (m - 1) (fun q => -(t⁻¹ * (graphF ϱ k P lam₁ Bhat₁ Φ₁ Z₁ q -
      graphF ϱ k P lam₂ Bhat₂ Φ₂ Z₂ q))) (ε_out / 6) := by
    have hf2 := hF_0 hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per
      (cmLe_mono_C hεin_f hZ₁_cm) (cmLe_mono_C hεin_f hZ₂_cm)
      (hlam_d.trans hd2) (hB_d.trans hd2) ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hd2⟩ (cmLe_mono_C hd2 hZd)
    have hsc := SQG.Nonlinear.HmLe_smul (-t⁻¹) hf2
    rw [abs_neg, abs_of_pos (inv_pos.2 ht_pos)] at hsc
    refine hmLe_mono_C' hP (by positivity) (by rw [← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul])
      (hmLe_congr_E' hN_pos hP (fun q _ => by simp only [add_zero]; ring) hsc)
  have h3 := hquad_err lam₁ Bhat₁ Φ₁ Z₁ hlam₁_lo hlam₁_hi hB₁ hΦ₁_per hΦ₁ hZ₁_per hZ₁_cm
  have h4 := hquad_err lam₂ Bhat₂ Φ₂ Z₂ hlam₂_lo hlam₂_hi hB₂ hΦ₂_per hΦ₂ hZ₂_per hZ₂_cm
  have h12 := hmLe_add' hN_pos hP (by positivity) (by positivity) h1 h2
  have h34 := hmLe_sub' hN_pos hP (by positivity) (by positivity) h3 h4
  have hall := hmLe_add' hN_pos hP (by positivity) (by positivity) h12 h34
  -- Pointwise exact identity on `univ ×ˢ P.E` via `linF_smul` + `dxT_tendsto_of_c1`:
  have hlin_id : ∀ (lam Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z : ℝ × ℝ → ℝ),
      Λ⁻¹ ≤ lam → lam ≤ Λ → PerX N Z → CmLe P (m + 2) Z ε_in →
      ∀ a : ℝ × ℝ, a.2 ∈ P.E →
        linF ϱ k P lam Bhat Φ Z tf a = t * linF ϱ k P lam Bhat Φ Z f a := fun lam Bhat Φ Z hlo hhi hZp hZc a ha => by
    have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo
    have hZt2 : CmLe P 2 (fun p => Z (lam * p.1, p.2)) (stripExtSmallEps hP) := by
      have hsc := cmLe_scaleX hP (c := lam) (cmLe_mono_order (by omega : 2 ≤ m + 2) hZc)
      refine cmLe_mono_C ?_ hsc
      have hpow : (max 1 |lam|) ^ 2 ≤ S_cm := by
        rw [abs_of_pos hlam, hScm_def]; exact pow_le_pow_left₀ (by positivity) (max_le hΛ hhi) 2
      exact (mul_le_mul_of_nonneg_right hpow hεin_pos.le).trans hεin_ext
    exact linF_smul ϱ k P lam Bhat Φ Z f t a (fun _ =>
      dxT_tendsto_of_c1 ϱ hP hN_pos hlam hZt2 hf_gr.per hf_gr.c1 ha)
  refine hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_congr_E' hN_pos hP (fun a ha => ?_) hall)
  have hl1 := hlin_id lam₁ Bhat₁ Φ₁ Z₁ hlam₁_lo hlam₁_hi hZ₁_per hZ₁_cm a ha
  have hl2 := hlin_id lam₂ Bhat₂ Φ₂ Z₂ hlam₂_lo hlam₂_hi hZ₂_per hZ₂_cm a ha
  dsimp only [quadQ, dx]
  rw [hl1, hl2]
  field_simp [ht_pos.ne']
  ring

/-- Uniform `HmLe N P (m - 1)` continuity of `flatL ϱ P lam B f` in `(lam, B)` at fixed `HmGraph N P m f B_f`. -/
theorem flatL_cont_Hm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∀ {N : ℕ} {f : ℝ × ℝ → ℝ} {Bf ε_out : ℝ},
      1 ≤ N → 0 ≤ Bf → HmGraph N P m f Bf → 0 < ε_out →
      ∃ δ > 0, ∀ {lam₁ lam₂ B₁ B₂ : ℝ},
        Λ⁻¹ ≤ lam₁ → lam₁ ≤ Λ → Λ⁻¹ ≤ lam₂ → lam₂ ≤ Λ →
        |B₁| ≤ Λ → |B₂| ≤ Λ → |lam₁ - lam₂| ≤ δ → |B₁ - B₂| ≤ δ →
        HmLe N P (m - 1) (fun q => flatL ϱ P lam₁ B₁ f q - flatL ϱ P lam₂ B₂ f q) ε_out := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨ε_in, d_min, hεin_pos, hdmin_pos, hLinC⟩ := linF_cont_Hm ϱ hP hm hΛ
  intro N f Bf ε_out hN hBf hf_gr hε_out
  obtain ⟨δ, hδ_pos, hL⟩ := hLinC (k := none) hN trivial hBf hf_gr hε_out
  refine ⟨δ, hδ_pos, fun {lam₁ lam₂ B₁ B₂} h1l h1h h2l h2h hB1 hB2 hld hBd => ?_⟩
  have hΦ0 : FieldCmLe (m + 2) (fun _ : ℝ × ℝ => ((0 : ℝ), (0 : ℝ))) Λ :=
    ⟨contDiff_const, fun r _ _ => by
      cases r with
      | zero => simp [hΛ_pos.le]
      | succ r => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), Pi.zero_apply, norm_zero]; exact hΛ_pos.le⟩
  have hΦd0 : FieldCmLe (m + 2) (fun _ : ℝ × ℝ => ((0 : ℝ), (0 : ℝ)) - ((0 : ℝ), (0 : ℝ))) δ :=
    ⟨contDiff_const, fun r _ _ => by
      cases r with
      | zero => simp [hδ_pos.le]
      | succ r => rw [sub_self, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), Pi.zero_apply, norm_zero]; exact hδ_pos.le⟩
  exact hL h1l h1h h2l h2h hB1 hB2 (fun _ => rfl) (fun _ => rfl) hΦ0 hΦ0
    (fun _ => rfl) (fun _ => rfl) (cmLe_zero hεin_pos.le) (cmLe_zero hεin_pos.le)
    hld hBd hΦd0 (cmLe_congr hP (fun _ _ => (sub_self _).symm) (cmLe_zero hδ_pos.le))

/-- Uniform `HmLe N P (m - 1)` continuity of `quadQ ϱ k P lam Bhat Φ Z u` in `(lam, Bhat, Φ, Z)`
at fixed `HmGraph N P m u η_in` (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`). -/
theorem quadQ_cont_Hm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in η_in d_min : ℝ, 0 < ε_in ∧ 0 < η_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {k : Option ℝ} {u : ℝ × ℝ → ℝ} {ε_out : ℝ},
        1 ≤ N → KindOK d_min k → HmGraph N P m u η_in → 0 < ε_out →
        ∃ δ > 0, ∀ {lam₁ lam₂ Bhat₁ Bhat₂ : ℝ} {Φ₁ Φ₂ : ℝ × ℝ → ℝ × ℝ} {Z₁ Z₂ : ℝ × ℝ → ℝ},
          Λ⁻¹ ≤ lam₁ → lam₁ ≤ Λ → Λ⁻¹ ≤ lam₂ → lam₂ ≤ Λ →
          |Bhat₁| ≤ Λ → |Bhat₂| ≤ Λ →
          PerX N Φ₁ → PerX N Φ₂ → FieldCmLe (m + 2) Φ₁ Λ → FieldCmLe (m + 2) Φ₂ Λ →
          PerX N Z₁ → PerX N Z₂ → CmLe P (m + 2) Z₁ ε_in → CmLe P (m + 2) Z₂ ε_in →
          |lam₁ - lam₂| ≤ δ → |Bhat₁ - Bhat₂| ≤ δ →
          FieldCmLe (m + 2) (fun p => Φ₁ p - Φ₂ p) δ →
          CmLe P (m + 2) (fun q => Z₁ q - Z₂ q) δ →
          HmLe N P (m - 1) (fun q =>
            quadQ ϱ k P lam₁ Bhat₁ Φ₁ Z₁ u q -
            quadQ ϱ k P lam₂ Bhat₂ Φ₂ Z₂ u q) ε_out := by
  obtain ⟨ε_f, η_f, d_f, hεf_pos, hηf_pos, hdf_pos, hFC⟩ := graphF_cont_Hm ϱ hP hm hΛ
  obtain ⟨ε_l, d_l, hεl_pos, hdl_pos, hLC⟩ := linF_cont_Hm ϱ hP hm hΛ
  obtain ⟨ε_tc, η_tc, d_tc, hεtc_pos, hηtc_pos, hdtc_pos, hTCC⟩ := transportCoeff_cont_Hm ϱ hP hm hΛ
  obtain ⟨C_m, hCm_pos, hMul⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min ε_f ε_l) ε_tc := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by rw [hεin_def]; exact lt_min (lt_min hεf_pos hεl_pos) hεtc_pos
  obtain ⟨η_in, hηin_def⟩ : ∃ x : ℝ, x = min η_f η_tc := ⟨_, rfl⟩
  have hηin_pos : 0 < η_in := by rw [hηin_def]; exact lt_min hηf_pos hηtc_pos
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max (max d_f d_l) d_tc := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by rw [hdmin_def]; exact lt_of_lt_of_le hdtc_pos (le_max_right _ _)
  refine ⟨ε_in, η_in, d_min, hεin_pos, hηin_pos, hdmin_pos, ?_⟩
  intro N k u ε_out hN hk hu_gr hε_out
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hεin_f : ε_in ≤ ε_f := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεin_l : ε_in ≤ ε_l := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hεin_tc : ε_in ≤ ε_tc := by rw [hεin_def]; exact min_le_right _ _
  have hηin_f : η_in ≤ η_f := by rw [hηin_def]; exact min_le_left _ _
  have hηin_tc : η_in ≤ η_tc := by rw [hηin_def]; exact min_le_right _ _
  have hk_f : KindOK d_f k := by
    cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_l : KindOK d_l k := by
    cases k with | none => trivial | some d => exact ((le_max_right _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_tc : KindOK d_tc k := by
    cases k with | none => trivial | some d => exact (le_max_right _ _).trans (by rw [← hdmin_def]; exact hk)
  have hu_f : HmGraph N P m u η_f := ⟨hu_gr.per, hu_gr.c1, hmLe_mono_C' hP hηin_pos.le hηin_f hu_gr.bound⟩
  have h0_f : HmGraph N P m (fun _ => 0) η_f := ⟨fun _ => rfl, contDiffOn_const, SQG.Nonlinear.HmLe_zero_fun N P m η_f⟩
  have hu_tc : HmGraph N P m u η_tc := ⟨hu_gr.per, hu_gr.c1, hmLe_mono_C' hP hηin_pos.le hηin_tc hu_gr.bound⟩
  obtain ⟨δ₁, hδ1_pos, hF_u⟩ := hFC hN hk_f hu_f (show 0 < ε_out / 4 by positivity)
  obtain ⟨δ₂, hδ2_pos, hF_0⟩ := hFC hN hk_f h0_f (show 0 < ε_out / 4 by positivity)
  obtain ⟨δ₃, hδ3_pos, hL_u⟩ := hLC hN hk_l hηin_pos.le hu_gr (show 0 < ε_out / 4 by positivity)
  obtain ⟨δ₄, hδ4_pos, hTC_u⟩ := hTCC hN hk_tc hu_tc (show 0 < ε_out / (4 * C_m * η_in) by positivity)
  obtain ⟨δ, hδ_def⟩ : ∃ x : ℝ, x = min (min δ₁ δ₂) (min δ₃ δ₄) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; exact lt_min (lt_min hδ1_pos hδ2_pos) (lt_min hδ3_pos hδ4_pos)
  refine ⟨δ, hδ_pos, ?_⟩
  intro lam₁ lam₂ Bhat₁ Bhat₂ Φ₁ Φ₂ Z₁ Z₂ hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi
    hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per hZ₁_cm hZ₂_cm hlam_d hB_d hΦd hZd
  have hd1 : δ ≤ δ₁ := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hd2 : δ ≤ δ₂ := by rw [hδ_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hd3 : δ ≤ δ₃ := by rw [hδ_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hd4 : δ ≤ δ₄ := by rw [hδ_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have ht1 := hF_u hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per
    (cmLe_mono_C hεin_f hZ₁_cm) (cmLe_mono_C hεin_f hZ₂_cm)
    (hlam_d.trans hd1) (hB_d.trans hd1) ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hd1⟩ (cmLe_mono_C hd1 hZd)
  have ht2 := hF_0 hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per
    (cmLe_mono_C hεin_f hZ₁_cm) (cmLe_mono_C hεin_f hZ₂_cm)
    (hlam_d.trans hd2) (hB_d.trans hd2) ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hd2⟩ (cmLe_mono_C hd2 hZd)
  have ht3 := hL_u hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per
    (cmLe_mono_C hεin_l hZ₁_cm) (cmLe_mono_C hεin_l hZ₂_cm)
    (hlam_d.trans hd3) (hB_d.trans hd3) ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hd3⟩ (cmLe_mono_C hd3 hZd)
  have ht4_tc := hTC_u hlam₁_lo hlam₁_hi hlam₂_lo hlam₂_hi hB₁ hB₂ hΦ₁_per hΦ₂_per hΦ₁ hΦ₂ hZ₁_per hZ₂_per
    (cmLe_mono_C hεin_tc hZ₁_cm) (cmLe_mono_C hεin_tc hZ₂_cm)
    (hlam_d.trans hd4) (hB_d.trans hd4) ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hd4⟩ (cmLe_mono_C hd4 hZd)
  have hdxu : HmLe N P (m - 1) (dx u) η_in := hmLe_dx hP hN_pos (by omega : 1 ≤ m) hu_gr.per hu_gr.c1 hu_gr.bound
  have ht4 : HmLe N P (m - 1) (fun q => (transportCoeff ϱ k P lam₁ Bhat₁ Φ₁ Z₁ u q -
      transportCoeff ϱ k P lam₂ Bhat₂ Φ₂ Z₂ u q) * dx u q) (ε_out / 4) := by
    have hp := hMul hN (by positivity) hηin_pos.le ht4_tc hdxu
    refine hmLe_mono_C' hP (by positivity) ?_ hp
    have heq : C_m * (ε_out / (4 * C_m * η_in)) * η_in = ε_out / 4 := by
      field_simp [hCm_pos.ne', hηin_pos.ne']
    linarith
  have h12 := hmLe_sub' hN_pos hP (by positivity) (by positivity) ht1 ht2
  have h123 := hmLe_sub' hN_pos hP (by positivity) (by positivity) h12 ht3
  have hall := hmLe_add' hN_pos hP (by positivity) (by positivity) h123 ht4
  refine hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_congr_E' hN_pos hP (fun q _ => ?_) hall)
  dsimp only [quadQ, dx]; simp only [add_zero]; ring

/-! ### Section 3: Compact Finite-Cover Uniformity, `ReflSymm`, `EarlyPertTendsto`, `LateRefTendsto`, and Nonlinear Curve Uniform Convergence -/

/-- **Compact finite-cover uniformity lemma** on `Icc a b`:
if `g : ℝ → ℝ × ℝ → ℝ` is continuous in `H^i` on `Icc a b`, `E n t (g t₀) → 0` in `H^i`
uniformly in `t ∈ Icc a b` for each fixed `t₀ ∈ Icc a b`, and `E n t (g t) - E n t (g t₀)` is
`M`-Lipschitz in `‖g t - g t₀‖_{H^i}`, then `E n t (g t) → 0` uniformly on `Icc a b`! -/
theorem compact_Icc_unif_tendsto_Hm {N : ℝ} (hN : 0 < N) {P : Profile} (hP : P.IsStrip)
    {i : ℕ} {a b : ℝ} (_hab : a ≤ b) {g : ℝ → ℝ × ℝ → ℝ}
    (hg_cont : HmContOn N P i (Icc a b) g)
    {E : ℕ → ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hfixed : ∀ t₀ ∈ Icc a b, ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc a b, HmLe N P i (E n t (g t₀)) ε)
    (hlip : ∀ n, ∀ t ∈ Icc a b, ∀ t₀ ∈ Icc a b, ∀ ζ : ℝ, 0 ≤ ζ →
      HmLe N P i (fun p => g t p - g t₀ p) ζ →
      HmLe N P i (fun p => E n t (g t) p - E n t (g t₀) p) (M * ζ)) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc a b, HmLe N P i (E n t (g t)) ε := by
  intro ε hε
  let ζ : ℝ := ε / (2 * (M + 1))
  have hζ_pos : 0 < ζ := by positivity
  have hMζ : M * ζ ≤ ε / 2 := by
    dsimp only [ζ]
    have h1 : M / (M + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc M * (ε / (2 * (M + 1))) = (M / (M + 1)) * (ε / 2) := by field_simp
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ε / 2 := one_mul _
  have hball : ∀ t₀ : ℝ, ∃ δ > 0, t₀ ∈ Icc a b →
      ∀ t ∈ Icc a b, |t - t₀| < δ → HmLe N P i (fun p => g t p - g t₀ p) ζ := fun t₀ => by
    by_cases ht₀ : t₀ ∈ Icc a b
    · obtain ⟨δ, hδ, h⟩ := hg_cont t₀ ht₀ ζ hζ_pos
      exact ⟨δ, hδ, fun _ t ht hdist => h t ht hdist⟩
    · exact ⟨1, zero_lt_one, fun h => (ht₀ h).elim⟩
  choose δ hδ_pos hδ_spec using hball
  obtain ⟨S, hS_sub, hS_cov⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover
    (fun t₀ => Metric.ball t₀ (δ t₀)) (fun t₀ _ => Metric.ball_mem_nhds t₀ (hδ_pos t₀))
  -- Wait: `elim_nhds_subcover` doesn't guarantee `S ⊆ Icc a b` unless we restrict or filter `S` to `Icc a b`!
  -- Better: use `IsCompact.elim_nhds_subcover_iff` or pass `fun t₀ : Icc a b => ...` via `isCompact_iff_finite_subcover`!
  have hopen_cov : Icc a b ⊆ ⋃ t₀ : Icc a b, Metric.ball (t₀ : ℝ) (δ t₀) := fun t ht =>
    mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos t)⟩
  obtain ⟨F, hF_cov⟩ := (isCompact_Icc (a := a) (b := b)).elim_finite_subcover
    (fun t₀ : Icc a b => Metric.ball (t₀ : ℝ) (δ t₀))
    (fun _ => Metric.isOpen_ball) hopen_cov
  have hn_ex : ∀ t₀ : Icc a b, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc a b, HmLe N P i (E n t (g t₀)) (ε / 2) :=
    fun t₀ => hfixed t₀.1 t₀.2 (ε / 2) (by positivity)
  choose n_of hn_spec using hn_ex
  refine ⟨F.sup n_of, fun n hn t ht => ?_⟩
  have ht_mem := hF_cov ht
  simp only [mem_iUnion] at ht_mem
  obtain ⟨t₀, ht₀F, hball_t⟩ := ht_mem
  have hdist : |t - t₀.1| < δ t₀.1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hball_t
  have hg_diff : HmLe N P i (fun p => g t p - g t₀.1 p) ζ := hδ_spec t₀.1 t₀.2 t ht hdist
  have hE_lip : HmLe N P i (fun p => E n t (g t) p - E n t (g t₀.1) p) (ε / 2) :=
    hmLe_mono_C' hP (by positivity) hMζ (hlip n t ht t₀.1 t₀.2 ζ hζ_pos.le hg_diff)
  have hE_fix : HmLe N P i (E n t (g t₀.1)) (ε / 2) :=
    hn_spec t₀ n ((Finset.le_sup ht₀F).trans hn) t ht
  have hsum := hmLe_add' hN hP (by positivity) (by positivity) hE_lip hE_fix
  exact hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_congr_E' hN hP (fun p _ => by ring) hsum)

/-- Pointwise convergence of `d ↦ Kd ϱ d (physScalar P lam Z) (a.1 / lam, a.2 + Z a)` as `d → ∞`
for `CmLe P (m + 2) Z ε_in` (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`, `a.2 ∈ P.E`). -/
lemma graphVel_tendsto_of_cmLe (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in : ℝ, 0 < ε_in ∧ ∀ {N lam : ℝ} {Z : ℝ × ℝ → ℝ},
      1 ≤ N → Λ⁻¹ ≤ lam → lam ≤ Λ → PerX N Z → CmLe P (m + 2) Z ε_in →
      ∀ a : ℝ × ℝ, a.2 ∈ P.E →
        ∃ v : ℝ × ℝ, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam Z) (a.1 / lam, a.2 + Z a)) atTop (𝓝 v) := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨C_cf, ε_cf, d_cf, hεcf_pos, hCF⟩ := SQG.kernel_cut_vs_full ϱ P hP (m - 1) (by omega) (1 / Λ) (by positivity)
  obtain ⟨C_fl, d_fl, hCfl_pos, hdfl_pos, hFlat⟩ := SQG.RefClose.flatVel_diff_CmLe2 ϱ hP (m - 1) (by omega)
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ (m + 1) := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  refine ⟨ε_cf / S_cm, div_pos hεcf_pos hScm_pos, fun {N lam Z} hN hlam_lo hlam_hi hZ_per hZ_cm a ha => ?_⟩
  have hlam : 0 < lam := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlam_lo
  refine ⟨graphVel ϱ none P lam Z a, ?_⟩
  let Zt : ℝ × ℝ → ℝ := fun p => Z (lam * p.1, p.2)
  have hZt_per : PerX (N / lam) Zt := fun p => by
    dsimp only [Zt]; rw [show lam * (p.1 + 2 * π * (N / lam)) = lam * p.1 + 2 * π * N by field_simp [hlam.ne']]
    exact hZ_per (lam * p.1, p.2)
  have hZt_cm : CmLe P (m - 1 + 2) Zt ε_cf := by
    have h1 := cmLe_scaleX hP (c := lam) (cmLe_mono_order (by omega : m - 1 + 2 ≤ m + 2) hZ_cm)
    refine cmLe_mono_C ?_ h1
    have hpow : (max 1 |lam|) ^ (m - 1 + 2) ≤ S_cm := by
      rw [abs_of_pos hlam, hScm_def, show m - 1 + 2 = m + 1 by omega]
      exact pow_le_pow_left₀ (by positivity) (max_le hΛ hlam_hi) (m + 1)
    have hle := mul_le_mul_of_nonneg_right hpow (div_pos hεcf_pos hScm_pos).le
    rwa [mul_div_cancel₀ _ hScm_pos.ne'] at hle
  have hN'_ge : 1 / Λ ≤ N / lam := div_le_div₀ (by linarith) hN hlam hlam_hi
  let K : ℝ := |C_cf| * ε_cf + C_fl
  have hK_nn : 0 ≤ K := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max (max d_cf d_fl) (max (K / ε + 1) 1), fun d hd => ?_⟩
  have hd_cf : d_cf ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd
  have hd_fl : d_fl ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hd
  have hd_K : K / ε + 1 ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one (((le_max_right _ _).trans (le_max_right _ _)).trans hd)
  have hcf := ((hCF (N / lam) d hN'_ge hd_cf).2 Zt ε_cf hZt_per le_rfl hZt_cm).1
  have hfl := hFlat d lam hd_fl hlam
  have ha' : (a.1 / lam, a.2) ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, ha⟩
  have haE : a ∈ (univ : Set ℝ) ×ˢ P.E := ⟨trivial, ha⟩
  have hcf1 := hcf.1.2 0 (Nat.zero_le _) (a.1 / lam, a.2) ha'
  have hcf2 := hcf.2.2 0 (Nat.zero_le _) (a.1 / lam, a.2) ha'
  have hfl1 := hfl.1.2 0 (Nat.zero_le _) a haE
  have hfl2 := hfl.2.2 0 (Nat.zero_le _) a haE
  rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at hcf1 hcf2 hfl1 hfl2
  have hsc_d := graphVel_scaleX ϱ (some d) P hlam.ne' Z a
  have hsc_n := graphVel_scaleX ϱ none P hlam.ne' Z a
  have hsc_d0 := graphVel_scaleX ϱ (some d) P hlam.ne' (fun _ => 0) a
  have hsc_n0 := graphVel_scaleX ϱ none P hlam.ne' (fun _ => 0) a
  have hsub1 : |(graphVel ϱ (some d) P lam Z a).1 - (graphVel ϱ none P lam Z a).1| ≤ K / d := by
    have heq : (graphVel ϱ (some d) P lam Z a).1 - (graphVel ϱ none P lam Z a).1 =
        (((graphVel ϱ (some d) P 1 Zt (a.1 / lam, a.2)).1 - (graphVel ϱ (some d) P 1 (fun _ => 0) (a.1 / lam, a.2)).1) -
          ((graphVel ϱ none P 1 Zt (a.1 / lam, a.2)).1 - (graphVel ϱ none P 1 (fun _ => 0) (a.1 / lam, a.2)).1)) +
        ((graphVel ϱ (some d) P lam (fun _ => 0) a).1 - (graphVel ϱ none P lam (fun _ => 0) a).1) := by
      rw [hsc_d, hsc_n, hsc_d0, hsc_n0]; ring
    rw [heq]
    have hc1 : C_cf * ε_cf / d ≤ |C_cf| * ε_cf / d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C_cf) hεcf_pos.le) hd_pos.le
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ |C_cf| * ε_cf / d + C_fl / d := add_le_add (hcf1.trans hc1) hfl1
      _ = K / d := by dsimp only [K]; ring
  have hsub2 : |(graphVel ϱ (some d) P lam Z a).2 - (graphVel ϱ none P lam Z a).2| ≤ K / d := by
    have heq : (graphVel ϱ (some d) P lam Z a).2 - (graphVel ϱ none P lam Z a).2 =
        (((graphVel ϱ (some d) P 1 Zt (a.1 / lam, a.2)).2 - (graphVel ϱ (some d) P 1 (fun _ => 0) (a.1 / lam, a.2)).2) -
          ((graphVel ϱ none P 1 Zt (a.1 / lam, a.2)).2 - (graphVel ϱ none P 1 (fun _ => 0) (a.1 / lam, a.2)).2)) +
        ((graphVel ϱ (some d) P lam (fun _ => 0) a).2 - (graphVel ϱ none P lam (fun _ => 0) a).2) := by
      rw [hsc_d, hsc_n, hsc_d0, hsc_n0]; ring
    rw [heq]
    have hc2 : C_cf * ε_cf / d ≤ |C_cf| * ε_cf / d :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C_cf) hεcf_pos.le) hd_pos.le
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ |C_cf| * ε_cf / d + C_fl / d := add_le_add (hcf2.trans hc2) hfl2
      _ = K / d := by dsimp only [K]; ring
  have hKd_lt : K / d < ε := by
    rw [div_lt_iff₀ hd_pos]
    have h1 : K < ε * (K / ε + 1) := by field_simp [hε.ne']; linarith
    have h2 : ε * (K / ε + 1) ≤ ε * d := mul_le_mul_of_nonneg_left hd_K hε.le
    linarith
  change dist (graphVel ϱ (some d) P lam Z a) (graphVel ϱ none P lam Z a) < ε
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (hsub1.trans_lt hKd_lt) (hsub2.trans_lt hKd_lt)

/-- Reflection covariance of `Tcut` for ANY `h` when `Z` is odd: `Tcut Z (h ∘ neg) a = Tcut Z h (-a)`. -/
lemma Tcut_comp_neg (ϱ : GevreyBump) (d lam : ℝ) (P : Profile)
    {Z h : ℝ × ℝ → ℝ} (hZ : OddGraph Z) (a : ℝ × ℝ) :
    Tcut ϱ d lam P Z (fun r => h (-r)) a = Tcut ϱ d lam P Z h (-a) := by
  unfold Tcut
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun x' => ?_)
  dsimp only
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume.restrict P.E) (volume.restrict P.E) := by
    have hpre : Neg.neg ⁻¹' P.E = P.E := by ext y; simp [Profile.E]
    have hres := (Measure.measurePreserving_neg volume).restrict_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding P.E
    rwa [hpre] at hres
  rw [← hmp.integral_comp' (fun y' =>
    Gcut ϱ d ((a.1 - -x') / lam, a.2 - y' + Z a - Z (-x', y')) * h (-(-x', y')) / lam)]
  refine setIntegral_congr_fun (Nonlinear.measurableSet_E P) fun y' _ => ?_
  change Gcut ϱ d ((a.1 - -x') / lam, a.2 - -y' + Z a - Z (-x', -y')) * h (-(-x', -y')) / lam = _
  have harg : ((a.1 - -x') / lam, a.2 - -y' + Z a - Z (-x', -y')) =
      -(((-a).1 - x') / lam, (-a).2 - y' + Z (-a) - Z (x', y')) := by
    have h1 := hZ a
    have h2 := hZ (x', y')
    simp only [Prod.neg_mk] at h2
    ext <;> simp [h1, h2] <;> ring
  rw [harg, Gcut_even]
  simp only [Prod.neg_mk, neg_neg]

/-- Reflection covariance of `dxT` for ANY `h` when `Z` is odd:
`dxT k lam P Z (h ∘ neg) a = -dxT k lam P Z h (-a)`. -/
lemma dxT_comp_neg (ϱ : GevreyBump) (k : Option ℝ) (lam : ℝ) (P : Profile)
    {Z h : ℝ × ℝ → ℝ} (hZ : OddGraph Z) (a : ℝ × ℝ)
    (hconv : k = none → ∃ v, Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z h (x, (-a).2)) (-a).1) atTop (𝓝 v)) :
    dxT ϱ k lam P Z (fun r => h (-r)) a = -dxT ϱ k lam P Z h (-a) := by
  have hstep : ∀ d : ℝ, ∀ b : ℝ × ℝ,
      deriv (fun x => Tcut ϱ d lam P Z (fun r => h (-r)) (x, b.2)) b.1 =
        -deriv (fun x => Tcut ϱ d lam P Z h (x, (-b).2)) (-b).1 := fun d b => by
    have hfn : (fun x => Tcut ϱ d lam P Z (fun r => h (-r)) (x, b.2)) =
        fun x => Tcut ϱ d lam P Z h (-x, -b.2) := funext fun x => Tcut_comp_neg ϱ d lam P hZ (x, b.2)
    rw [hfn, deriv_comp_neg (fun x => Tcut ϱ d lam P Z h (x, -b.2)) b.1]; rfl
  cases k with
  | some d => exact hstep d a
  | none =>
    unfold dxT; dsimp only
    have hfun : (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z (fun r => h (-r)) (x, a.2)) a.1) =
        fun d : ℝ => -deriv (fun x => Tcut ϱ d lam P Z h (x, (-a).2)) (-a).1 :=
      funext fun d => hstep d a
    rw [hfun, limUnder_atTop_neg (hconv rfl)]

/-- Reflection covariance of `linF` for ANY `f : ℝ × ℝ → ℝ` when `Z` and `Φ` are odd:
`linF(Z)(reflFn f) a = reflFn (linF(Z) f) a`. -/
lemma linF_reflFn (ϱ : GevreyBump) (k : Option ℝ) {P : Profile} (hP : P.IsStrip)
    {lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z f : ℝ × ℝ → ℝ}
    (hΦ : ∀ p, Φ (-p) = -Φ p) (hZ : GraphOK P Z) (hZodd : OddGraph Z) (a : ℝ × ℝ)
    (hconvA : ∀ x : ℝ, k = none → ∃ v,
      Tendsto (fun d : ℝ => Kd ϱ d (physScalar P lam Z) (x / lam, (-a).2 + Z (x, (-a).2))) atTop (𝓝 v))
    (hconvT : k = none → ∃ v,
      Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d lam P Z (fun q => P.p q.2 * f q) (x, (-a).2)) (-a).1) atTop (𝓝 v)) :
    linF ϱ k P lam Bhat Φ Z (reflFn f) a = reflFn (linF ϱ k P lam Bhat Φ Z f) a := by
  have hAf : deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2) * reflFn f (x, a.2)) a.1 =
      -deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, (-a).2) * f (x, (-a).2)) (-a).1 := by
    have hfn : (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2) * reflFn f (x, a.2)) =
        fun x => graphAZ ϱ k P lam Bhat Φ Z (-x, -a.2) * f (-x, -a.2) := funext fun x => by
      have h1 := graphAZ_odd ϱ k hP (Bhat := Bhat) hΦ hZ hZodd (-x, -a.2) (hconvA (-x))
      simp only [Prod.neg_mk, neg_neg] at h1
      dsimp only [reflFn]
      simp only [Prod.neg_mk, h1]; ring
    rw [hfn, deriv_comp_neg (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, -a.2) * f (x, -a.2)) a.1]; rfl
  have hpf_eq : (fun q : ℝ × ℝ => P.p q.2 * reflFn f q) = fun q => (fun r : ℝ × ℝ => P.p r.2 * f r) (-q) :=
    funext fun q => by
      have hp : P.p (-q.2) = -P.p q.2 := by unfold Profile.p; rw [Real.sign_neg, hP.φ_even]; ring
      dsimp only [reflFn]; simp only [Prod.snd_neg, hp]; ring
  have hdxT : dxT ϱ k lam P Z (fun q => P.p q.2 * reflFn f q) a =
      -dxT ϱ k lam P Z (fun q => P.p q.2 * f q) (-a) := by
    have h1 : dxT ϱ k lam P Z (fun q => P.p q.2 * reflFn f q) a =
        dxT ϱ k lam P Z (fun q => (fun r : ℝ × ℝ => P.p r.2 * f r) (-q)) a :=
      congrArg (fun g => dxT ϱ k lam P Z g a) hpf_eq
    exact h1.trans (dxT_comp_neg ϱ k lam P (h := fun r => P.p r.2 * f r) hZodd a hconvT)
  have hdiv : divΦ lam Φ (a.1, a.2 + Z a) = divΦ lam Φ ((-a).1, (-a).2 + Z (-a)) := by
    have harg : ((-a).1, (-a).2 + Z (-a)) = -(a.1, a.2 + Z a) := by
      rw [hZodd a]; ext <;> simp; ring
    rw [harg, divΦ_even_of_odd hΦ]
  have hrf_a : reflFn f a = -f (-a) := rfl
  change linF ϱ k P lam Bhat Φ Z (reflFn f) a = -linF ϱ k P lam Bhat Φ Z f (-a)
  unfold linF
  rw [hAf, hdxT, hdiv, hrf_a]; ring

/-- Mask `csm` and `cr` of an `EarlyPert` to `0` outside `P.E`.
This leaves `EarlyPert.OK`, `EarlyPertTendsto`, `earlyRHS` (on `p.2 ∈ P.E`), and the `linF`
decomposition on `p.2 ∈ P.E` unchanged, while making global oddness (`∀ p : ℝ × ℝ`) follow
directly from oddness on `p.2 ∈ P.E`! -/
def restrictEarlyPertE (P : Profile) (pt : EarlyPert) : EarlyPert where
  csm := fun s p => if p.2 ∈ P.E then pt.csm s p else 0
  cr := fun s p => if p.2 ∈ P.E then pt.cr s p else 0
  R := pt.R

lemma restrictEarlyPertE_ok {N : ℕ} (hN : 1 ≤ N) {P : Profile} (hP : P.IsStrip) {m : ℕ} {I : Set ℝ} {ε : ℝ}
    {pt : EarlyPert} (hpt : pt.OK N P m I ε) :
    (restrictEarlyPertE P pt).OK N P m I ε where
  csm_bd := fun s hs =>
    ⟨fun p => by dsimp only [restrictEarlyPertE]; split_ifs with h <;> [exact (hpt.csm_bd s hs).1 p; rfl],
     cmLe_congr hP (fun p hp => by dsimp only [restrictEarlyPertE]; simp [hp.2]) (hpt.csm_bd s hs).2⟩
  cr_bd := fun s hs =>
    have hcr := hpt.cr_bd s hs
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    ⟨fun p => by dsimp only [restrictEarlyPertE]; split_ifs with h <;> [exact hcr.per p; rfl],
     hcr.c1.congr (fun p hp => by dsimp only [restrictEarlyPertE]; simp [hp.2]),
     hmLe_congr_E' hN_pos hP (fun p hp => by dsimp only [restrictEarlyPertE]; simp [hp]) hcr.bound⟩
  R_lin := hpt.R_lin
  R_bd := hpt.R_bd
  meas := fun p hp =>
    ⟨by simpa only [restrictEarlyPertE, hp, ↓reduceIte] using (hpt.meas p hp).1,
     by simpa only [restrictEarlyPertE, hp, ↓reduceIte] using (hpt.meas p hp).2.1,
     (hpt.meas p hp).2.2⟩

/-- `EarlyPertReflSymm` for `restrictEarlyPertE P pt` from the explicit `linF_early_explicit`
representation when `Z, Φ` and `pt.cr` (on `P.E`) are odd. -/
theorem earlyPert_reflSymm_of_odd (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in : ℝ, 0 < ε_in ∧ ∀ {N : ℕ} {I : Set ℝ} {k : Option ℝ}
      {lam B Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z : ℝ → ℝ × ℝ → ℝ} {pt : EarlyPert},
      1 ≤ N →
      (∀ s ∈ I, Λ⁻¹ ≤ lam s ∧ lam s ≤ Λ ∧ PerX N (Z s) ∧ CmLe P (m + 2) (Z s) ε_in ∧
        OddGraph (Z s) ∧ (∀ p, Φ s (-p) = -Φ s p) ∧ ∀ p : ℝ × ℝ, p.2 ∈ P.E → pt.cr s (-p) = -pt.cr s p) →
      (∀ s ∈ I, ∀ p : ℝ × ℝ, p.2 ∈ P.E → pt.csm s p = lam s * (graphAZ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) p -
        (stripU P p.2 + B s * p.2))) →
      (∀ s ∈ I, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A →
        ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          linF ϱ k P (lam s) (Bhat s) (Φ s) (Z s) f p =
            flatL ϱ P (lam s) (B s) f p - pt.csm s p * dx f p + pt.R s f p) →
      EarlyPertReflSymm N P m I (restrictEarlyPertE P pt) := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨ε_gv, hεgv_pos, hGV⟩ := graphVel_tendsto_of_cmLe ϱ hP hm hΛ
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ 2 := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min ε_gv (stripExtSmallEps hP / S_cm)) (min (P.lo / 2) (1 / 4)) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by
    rw [hεin_def]; exact lt_min (lt_min hεgv_pos (div_pos (stripExtSmallEps_pos hP) hScm_pos))
      (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  refine ⟨ε_in, hεin_pos, fun {N I k lam B Bhat Φ Z pt} hN hdata hcsm hlin => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hεin_gv : ε_in ≤ ε_gv := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεin_ext : S_cm * ε_in ≤ stripExtSmallEps hP := by
    have h1 : ε_in ≤ stripExtSmallEps hP / S_cm := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ hScm_pos).1 h1; linarith
  have hεin_lo : ε_in ≤ P.lo / 2 := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεin_4 : ε_in ≤ 1 / 4 := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hZ_ok : ∀ s ∈ I, GraphOK P (Z s) := fun s hs => by
    obtain ⟨_, _, _, hZc, _, _, _⟩ := hdata s hs
    exact graphOK_of_cmLe_small' hP (m := m + 2) (by omega) hεin_pos.le hεin_lo (by linarith) hZc
  have h0_ok : GraphOK P (fun _ => 0) :=
    graphOK_of_cmLe_small' hP (m := 2) (by omega) le_rfl (by linarith [hP.lo_pos]) (by norm_num) (cmLe_zero le_rfl)
  have hnegE : ∀ y : ℝ, -y ∈ P.E ↔ y ∈ P.E := fun y => by simp [Profile.E]
  have hcsm_oddE : ∀ s ∈ I, ∀ p : ℝ × ℝ, p.2 ∈ P.E → pt.csm s (-p) = -pt.csm s p := fun s hs p hp => by
    obtain ⟨hlo, hhi, hZp, hZc, hZodd, hΦodd, _⟩ := hdata s hs
    have hnp : (-p).2 ∈ P.E := by simpa only [Prod.snd_neg] using (hnegE p.2).2 hp
    rw [hcsm s hs (-p) hnp, hcsm s hs p hp]
    have hconv : k = none → ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar P (lam s) (Z s)) (p.1 / lam s, p.2 + Z s p)) atTop (𝓝 v) :=
      fun _ => hGV hN1 hlo hhi hZp (cmLe_mono_C hεin_gv hZc) p hp
    rw [graphAZ_odd ϱ k hP (Bhat := Bhat s) hΦodd (hZ_ok s hs) hZodd p hconv]
    simp only [Prod.snd_neg, stripU_odd hP]; ring
  constructor
  · intro s hs p
    obtain ⟨_, _, _, _, _, _, hcrodd⟩ := hdata s hs
    dsimp only [restrictEarlyPertE]
    by_cases hp : p.2 ∈ P.E
    · have hnp : (-p).2 ∈ P.E := by simpa only [Prod.snd_neg] using (hnegE p.2).2 hp
      simp only [hp, hnp, ↓reduceIte]
      exact ⟨hcsm_oddE s hs p hp, hcrodd p hp⟩
    · have hnp : (-p).2 ∉ P.E := fun h => hp ((hnegE p.2).1 (by simpa only [Prod.snd_neg] using h))
      simp only [hp, hnp, ↓reduceIte, neg_zero, and_self]
  · intro s hs f A hf_gr p hp
    obtain ⟨hlo, hhi, hZp, hZc, hZodd, hΦodd, _⟩ := hdata s hs
    have hlam : 0 < lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo
    have hnp : (-p).2 ∈ P.E := by simpa only [Prod.snd_neg] using (hnegE p.2).2 hp
    have hrf_gr : HmGraph N P (m - 1) (reflFn f) A := by
      refine ⟨perX_reflFn hf_gr.per, ?_, hmLe_reflFn hN_pos hf_gr.per hf_gr.bound⟩
      have hcomp : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => -f (-q)) (univ ×ˢ P.E) :=
        (hf_gr.c1.comp contDiff_neg.contDiffOn (fun q hq => ⟨trivial, by simpa using (hnegE q.2).2 hq.2⟩)).neg
      exact hcomp
    have hZt2 : CmLe P 2 (fun q => Z s (lam s * q.1, q.2)) (stripExtSmallEps hP) := by
      have hsc := cmLe_scaleX hP (c := lam s) (cmLe_mono_order (by omega : 2 ≤ m + 2) hZc)
      refine cmLe_mono_C ?_ hsc
      have hpow : (max 1 |lam s|) ^ 2 ≤ S_cm := by
        rw [abs_of_pos hlam, hScm_def]; exact pow_le_pow_left₀ (by positivity) (max_le hΛ hhi) 2
      exact (mul_le_mul_of_nonneg_right hpow hεin_pos.le).trans hεin_ext
    have hlin_rf := hlin s hs (reflFn f) A hrf_gr p hp
    have hlin_f := hlin s hs f A hf_gr (-p) hnp
    have hconvA_Z : ∀ x : ℝ, k = none → ∃ v,
        Tendsto (fun d : ℝ => Kd ϱ d (physScalar P (lam s) (Z s)) (x / lam s, (-p).2 + Z s (x, (-p).2))) atTop (𝓝 v) :=
      fun x _ => hGV hN1 hlo hhi hZp (cmLe_mono_C hεin_gv hZc) (x, (-p).2) hnp
    have hconvT_Z : k = none → ∃ v,
        Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d (lam s) P (Z s) (fun q => P.p q.2 * f q) (x, (-p).2)) (-p).1) atTop (𝓝 v) :=
      fun _ => dxT_tendsto_of_c1 ϱ hP hN_pos hlam hZt2 hf_gr.per hf_gr.c1 hnp
    have hconvA_0 : ∀ x : ℝ, (none : Option ℝ) = none → ∃ v,
        Tendsto (fun d : ℝ => Kd ϱ d (physScalar P (lam s) (fun _ => 0)) (x / lam s, (-p).2 + (0 : ℝ))) atTop (𝓝 v) :=
      fun x _ => hGV hN1 hlo hhi (fun _ => rfl) (cmLe_zero hεgv_pos.le) (x, (-p).2) hnp
    have hconvT_0 : (none : Option ℝ) = none → ∃ v,
        Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d (lam s) P (fun _ => 0) (fun q => P.p q.2 * f q) (x, (-p).2)) (-p).1) atTop (𝓝 v) :=
      fun _ => dxT_tendsto_of_c1 ϱ hP hN_pos hlam (cmLe_zero (stripExtSmallEps_pos hP).le) hf_gr.per hf_gr.c1 hnp
    have hL_Z := linF_reflFn ϱ k hP (Bhat := Bhat s) hΦodd (hZ_ok s hs) hZodd p hconvA_Z hconvT_Z
    have hL_0 : flatL ϱ P (lam s) (B s) (reflFn f) p = reflFn (flatL ϱ P (lam s) (B s) f) p :=
      linF_reflFn ϱ none hP (Bhat := B s) (fun _ => by simp) h0_ok (fun _ => by simp) p hconvA_0 hconvT_0
    have hdx_rf : dx (reflFn f) p = dx f (-p) := by
      dsimp only [dx, reflFn]
      have hfn : (fun x => -f (-(x, p.2))) = fun x => (-1 : ℝ) * f (-x, -p.2) := funext fun x => by simp
      rw [hfn, deriv_const_mul_field, deriv_comp_neg (fun x => f (x, -p.2)) p.1]; simp
    have hcsm_np : pt.csm s p = -pt.csm s (-p) := by linarith [hcsm_oddE s hs p hp]
    dsimp only [restrictEarlyPertE, reflFn] at hL_Z hL_0 ⊢
    rw [hdx_rf, hcsm_np] at hlin_rf
    linarith

/-- `LateRefReflSymm` when `Z, Φ, cr` are odd on `J` (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`). -/
theorem lateRef_reflSymm_of_odd (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in : ℝ, 0 < ε_in ∧ ∀ {N : ℕ} {J : Set ℝ} {rf : LateRef},
      1 ≤ N →
      (∀ s ∈ J, Λ⁻¹ ≤ rf.lam s ∧ rf.lam s ≤ Λ ∧ PerX N (rf.Z s) ∧ CmLe P (m + 2) (rf.Z s) ε_in ∧
        OddGraph (rf.Z s) ∧ (∀ p, rf.Φ s (-p) = -rf.Φ s p) ∧ ∀ p : ℝ × ℝ, p.2 ∈ P.E → rf.cr s (-p) = -rf.cr s p) →
      LateRefReflSymm ϱ N P m J rf := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨ε_gv, hεgv_pos, hGV⟩ := graphVel_tendsto_of_cmLe ϱ hP hm hΛ
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ 2 := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min ε_gv (stripExtSmallEps hP / S_cm)) (min (P.lo / 2) (1 / 4)) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by
    rw [hεin_def]; exact lt_min (lt_min hεgv_pos (div_pos (stripExtSmallEps_pos hP) hScm_pos))
      (lt_min (by linarith [hP.lo_pos]) (by norm_num))
  refine ⟨ε_in, hεin_pos, fun {N J rf} hN hdata s hs f A hf_gr p hp => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hεin_gv : ε_in ≤ ε_gv := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεin_ext : S_cm * ε_in ≤ stripExtSmallEps hP := by
    have h1 : ε_in ≤ stripExtSmallEps hP / S_cm := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ hScm_pos).1 h1; linarith
  have hεin_lo : ε_in ≤ P.lo / 2 := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεin_4 : ε_in ≤ 1 / 4 := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨hlo, hhi, hZp, hZc, hZodd, hΦodd, hcrodd⟩ := hdata s hs
  have hlam : 0 < rf.lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo
  have hnegE : ∀ y : ℝ, -y ∈ P.E ↔ y ∈ P.E := fun y => by simp [Profile.E]
  have hnp : (-p).2 ∈ P.E := by simpa only [Prod.snd_neg] using (hnegE p.2).2 hp
  have hZ_ok : GraphOK P (rf.Z s) :=
    graphOK_of_cmLe_small' hP (m := m + 2) (by omega) hεin_pos.le hεin_lo (by linarith) hZc
  have hZt2 : CmLe P 2 (fun q => rf.Z s (rf.lam s * q.1, q.2)) (stripExtSmallEps hP) := by
    have hsc := cmLe_scaleX hP (c := rf.lam s) (cmLe_mono_order (by omega : 2 ≤ m + 2) hZc)
    refine cmLe_mono_C ?_ hsc
    have hpow : (max 1 |rf.lam s|) ^ 2 ≤ S_cm := by
      rw [abs_of_pos hlam, hScm_def]; exact pow_le_pow_left₀ (by positivity) (max_le hΛ hhi) 2
    exact (mul_le_mul_of_nonneg_right hpow hεin_pos.le).trans hεin_ext
  have hconvA : ∀ x : ℝ, rf.k = none → ∃ v,
      Tendsto (fun d : ℝ => Kd ϱ d (physScalar P (rf.lam s) (rf.Z s)) (x / rf.lam s, (-p).2 + rf.Z s (x, (-p).2))) atTop (𝓝 v) :=
    fun x _ => hGV hN1 hlo hhi hZp (cmLe_mono_C hεin_gv hZc) (x, (-p).2) hnp
  have hconvT : rf.k = none → ∃ v,
      Tendsto (fun d : ℝ => deriv (fun x => Tcut ϱ d (rf.lam s) P (rf.Z s) (fun q => P.p q.2 * f q) (x, (-p).2)) (-p).1) atTop (𝓝 v) :=
    fun _ => dxT_tendsto_of_c1 ϱ hP hN_pos hlam hZt2 hf_gr.per hf_gr.c1 hnp
  have hL := linF_reflFn ϱ rf.k hP (Bhat := rf.Bhat s) hΦodd hZ_ok hZodd p hconvA hconvT
  have hdx_rf : dx (reflFn f) p = dx f (-p) := by
    dsimp only [dx, reflFn]
    have hfn : (fun x => -f (-(x, p.2))) = fun x => (-1 : ℝ) * f (-x, -p.2) := funext fun x => by simp
    rw [hfn, deriv_const_mul_field, deriv_comp_neg (fun x => f (x, -p.2)) p.1]; simp
  have hcr_p : rf.cr s p = -rf.cr s (-p) := by linarith [hcrodd p hp]
  change lateRHS ϱ P rf (fun _ _ => 0) s (reflFn f) p = -lateRHS ϱ P rf (fun _ _ => 0) s f (-p)
  dsimp only [lateRHS]
  dsimp only [reflFn] at hL
  rw [hL, hdx_rf, hcr_p]; ring

/-- **`EarlyPertTendsto` from converging data** (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`):
works directly for `ptn` / `pt` produced by `linF_early_explicit` (plus any converging `cr` such as `0`
or `transportCoeff`), and transparently for `restrictEarlyPertE P`. -/
theorem earlyPert_tendsto_of_data (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in d_min : ℝ, 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {k : Option ℝ} {se s0 : ℝ} {s0n : ℕ → ℝ}
        {lam B Bhat : ℝ → ℝ} {lamn Bn Bhatn : ℕ → ℝ → ℝ}
        {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Φn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ}
        {Z : ℝ → ℝ × ℝ → ℝ} {Zn : ℕ → ℝ → ℝ × ℝ → ℝ}
        {pt : EarlyPert} {ptn : ℕ → EarlyPert} {M_R : ℝ},
        1 ≤ N → KindOK d_min k → 0 ≤ M_R →
        -- Uniform bounds on limit `t = timeI s0 se τ` and sequence `t_n = timeI (s0n n) se τ`:
        (∀ τ ∈ Icc (0 : ℝ) 1,
          let t := timeI s0 se τ
          Λ⁻¹ ≤ lam t ∧ lam t ≤ Λ ∧ |B t| ≤ Λ ∧ |Bhat t| ≤ Λ ∧
          PerX N (Φ t) ∧ FieldCmLe (m + 2) (Φ t) Λ ∧
          PerX N (Z t) ∧ CmLe P (m + 2) (Z t) ε_in) →
        (∀ n, ∀ τ ∈ Icc (0 : ℝ) 1,
          let t := timeI (s0n n) se τ
          Λ⁻¹ ≤ lamn n t ∧ lamn n t ≤ Λ ∧ |Bn n t| ≤ Λ ∧ |Bhatn n t| ≤ Λ ∧
          PerX N (Φn n t) ∧ FieldCmLe (m + 2) (Φn n t) Λ ∧
          PerX N (Zn n t) ∧ CmLe P (m + 2) (Zn n t) ε_in) →
        -- Explicit `csm` formula and `linF` decomposition on `p.2 ∈ P.E`:
        (∀ τ ∈ Icc (0 : ℝ) 1, let t := timeI s0 se τ
          ∀ p : ℝ × ℝ, p.2 ∈ P.E →
            pt.csm t p = lam t * (graphAZ ϱ k P (lam t) (Bhat t) (Φ t) (Z t) p - (stripU P p.2 + B t * p.2))) →
        (∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, let t := timeI (s0n n) se τ
          ∀ p : ℝ × ℝ, p.2 ∈ P.E →
            (ptn n).csm t p = lamn n t * (graphAZ ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) p -
              (stripU P p.2 + Bn n t * p.2))) →
        (∀ τ ∈ Icc (0 : ℝ) 1, let t := timeI s0 se τ
          ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
            linF ϱ k P (lam t) (Bhat t) (Φ t) (Z t) f p =
              flatL ϱ P (lam t) (B t) f p - pt.csm t p * dx f p + pt.R t f p) →
        (∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, let t := timeI (s0n n) se τ
          ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A → ∀ p : ℝ × ℝ, p.2 ∈ P.E →
            linF ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) f p =
              flatL ϱ P (lamn n t) (Bn n t) f p - (ptn n).csm t p * dx f p + (ptn n).R t f p) →
        -- `R` linearity + `H^{m-1}` operator bound:
        (∀ τ ∈ Icc (0 : ℝ) 1, ∀ (f g : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ), p.2 ∈ P.E →
          pt.R (timeI s0 se τ) (fun a => f a + c * g a) p =
            pt.R (timeI s0 se τ) f p + c * pt.R (timeI s0 se τ) g p) →
        (∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (f g : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ), p.2 ∈ P.E →
          (ptn n).R (timeI (s0n n) se τ) (fun a => f a + c * g a) p =
            (ptn n).R (timeI (s0n n) se τ) f p + c * (ptn n).R (timeI (s0n n) se τ) g p) →
        (∀ τ ∈ Icc (0 : ℝ) 1, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), PerX N f → ContinuousOn f (univ ×ˢ P.E) →
          HmLe N P (m - 1) f A → HmLe N P (m - 1) (pt.R (timeI s0 se τ) f) (M_R * A)) →
        (∀ n, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), PerX N f → ContinuousOn f (univ ×ˢ P.E) →
          HmLe N P (m - 1) f A → HmLe N P (m - 1) ((ptn n).R (timeI (s0n n) se τ) f) (M_R * A)) →
        -- Uniform convergence of `(lam, B, Bhat, Φ, Z, cr)` on `τ ∈ Icc 0 1`:
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
          let t := timeI s0 se τ; let tn := timeI (s0n n) se τ
          |lamn n tn - lam t| ≤ ε ∧ |Bn n tn - B t| ≤ ε ∧ |Bhatn n tn - Bhat t| ≤ ε ∧
          FieldCmLe (m + 2) (fun p => Φn n tn p - Φ t p) ε ∧
          CmLe P (m + 2) (fun p => Zn n tn p - Z t p) ε ∧
          HmLe N P (m - 1) (fun p => (ptn n).cr tn p - pt.cr t p) ε) →
        EarlyPertTendsto N P m se s0n s0 ptn pt := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨ε_az, d_az, hεaz_pos, hdaz_pos, hAZC⟩ := cmLe_lam_graphAZ_diff ϱ hP hm hΛ
  obtain ⟨ε_l, d_l, hεl_pos, hdl_pos, hLinC⟩ := linF_cont_Hm ϱ hP hm hΛ
  obtain ⟨C_cm, hCcm_pos, hCmHm⟩ := cmLe_mul_hmLe hP (m - 1)
  -- `stripU P` is smooth on `P.E` (reuse `cmLe_lam_graphAZ_bound` or directly `cmLe_snd_mul` + `stripU` bound):
  obtain ⟨M_U, hMU_pos, hMU⟩ : ∃ M > (0 : ℝ), CmLe P (m - 1) (fun q : ℝ × ℝ => stripU P q.2) M := by
    have hφ_supp : ∀ y : ℝ, |y| ∉ Icc P.lo P.hi → P.φ y = 0 := fun y hy => by
      rcases le_or_gt 0 y with h0 | h0
      · apply hP.φ_zero y h0
        intro hmem; exact hy ⟨by rw [abs_of_nonneg h0]; exact hmem.1.le, by rw [abs_of_nonneg h0]; exact hmem.2.le⟩
      · rw [← hP.φ_even y]
        apply hP.φ_zero (-y) (by linarith)
        intro hmem; exact hy ⟨by rw [abs_of_nonpos h0.le]; exact hmem.1.le, by rw [abs_of_nonpos h0.le]; exact hmem.2.le⟩
    have hU_cd : ContDiff ℝ ∞ (fun q : ℝ × ℝ => stripU P q.2) :=
      (by unfold stripU Profile.p; exact PassageAux.stripU_contDiff_raw hP.lo_pos hP.lo_lt_hi hP.φ_smooth hφ_supp :
        ContDiff ℝ ∞ (stripU P)).comp contDiff_snd
    have hbd : ∀ i : ℕ, ∃ Mi ≥ (0 : ℝ), ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) q‖ ≤ Mi := fun i => by
      obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (-P.hi) P.hi) (((hU_cd.continuous_iteratedFDeriv (by simp)).comp (continuous_const.prodMk continuous_id)).norm.continuousOn)
      refine ⟨max M0 0, le_max_right _ _, fun q hq => ?_⟩
      have hsh : iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) q =
          iteratedFDeriv ℝ i (fun p : ℝ × ℝ => stripU P p.2) (0, q.2) := by
        have hfn : (fun p : ℝ × ℝ => stripU P p.2) = fun p => (fun r : ℝ × ℝ => stripU P r.2) (p + (q.1, (0 : ℝ))) :=
          funext fun _ => by simp
        have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := i) (f := fun r : ℝ × ℝ => stripU P r.2) (q.1, (0 : ℝ)) (0, q.2)
        rw [← hfn] at h1; simpa only [Prod.mk_add_mk, zero_add, add_zero] using h1.symm
      rw [hsh]
      have hq' : q.2 ∈ Icc (-P.hi) P.hi := by
        rw [profile_E_eq_union hP] at hq
        rcases hq with h | h <;> exact ⟨by linarith [h.1, hP.lo_pos, hP.lo_lt_hi], by linarith [h.2, hP.lo_pos, hP.lo_lt_hi]⟩
      have := hM0 q.2 hq'; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)
    choose Mi hMi_nn hMi using hbd
    refine ⟨∑ i ∈ Finset.range m, Mi i + 1,
      by linarith [Finset.sum_nonneg (s := Finset.range m) fun i _ => hMi_nn i],
      cmLe_of_contDiff hP (hU_cd.of_le (by simp)) fun i hi q hq =>
        (hMi i q hq.2).trans ((Finset.single_le_sum (f := Mi) (s := Finset.range m)
          (fun j _ => hMi_nn j) (Finset.mem_range.2 (by omega))).trans (by linarith))⟩
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min ε_az ε_l := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by rw [hεin_def]; exact lt_min hεaz_pos hεl_pos
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max d_az d_l := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by rw [hdmin_def]; exact lt_of_lt_of_le hdaz_pos (le_max_left _ _)
  refine ⟨ε_in, d_min, hεin_pos, hdmin_pos, ?_⟩
  intro N k se s0 s0n lam B Bhat lamn Bn Bhatn Φ Φn Z Zn pt ptn M_R hN hk hMR
    hlim hseq hcsm hcsmn hlin hlinn hRlin hRlinn hRbd hRbdn hconv
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hεin_az : ε_in ≤ ε_az := by rw [hεin_def]; exact min_le_left _ _
  have hεin_l : ε_in ≤ ε_l := by rw [hεin_def]; exact min_le_right _ _
  have hk_az : KindOK d_az k := by cases k with | none => trivial | some d => exact (le_max_left _ _).trans (by rw [← hdmin_def]; exact hk)
  have hk_l : KindOK d_l k := by cases k with | none => trivial | some d => exact (le_max_right _ _).trans (by rw [← hdmin_def]; exact hk)
  -- Helper: uniform `CmLe P (m - 1)` convergence of `ptn.csm - pt.csm` on `Icc 0 1`:
  have hcsm_tend : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      CmLe P (m - 1) (fun p => (ptn n).csm (timeI (s0n n) se τ) p - pt.csm (timeI s0 se τ) p) ε := by
    intro ε hε
    obtain ⟨δ_az, hδaz_pos, hAZ_d⟩ := hAZC hN1 hk_az (show 0 < ε / 2 by positivity)
    let K_u : ℝ := M_U + 2 * Λ * max P.hi 1 + 1
    have hKu_pos : 0 < K_u := by positivity
    let δ : ℝ := min δ_az (ε / (2 * K_u))
    have hδ_pos : 0 < δ := lt_min hδaz_pos (by positivity)
    obtain ⟨n₀, hn₀⟩ := hconv δ hδ_pos
    refine ⟨n₀, fun n hn τ hτ => ?_⟩
    obtain ⟨h1l, h1h, hB, hBh, hΦp, hΦc, hZp, hZc⟩ := hlim τ hτ
    obtain ⟨h1ln, h1hn, hBn, hBhn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n τ hτ
    obtain ⟨hld, hBd, hBhd, hΦd, hZd, _⟩ := hn₀ n hn τ hτ
    have hδ_az : δ ≤ δ_az := min_le_left _ _
    have hδ_u : K_u * δ ≤ ε / 2 := by
      have h1 : δ ≤ ε / (2 * K_u) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * K_u)).1 h1; linarith
    have haz := hAZ_d h1ln h1hn h1l h1h hBhn hBh hZpn hZp
      (cmLe_mono_C hεin_az hZcn) (cmLe_mono_C hεin_az hZc) hΦcn hΦc
      (hld.trans hδ_az) (hBhd.trans hδ_az) (cmLe_mono_C hδ_az hZd)
      ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hδ_az⟩
    have hU_d : CmLe P (m - 1) (fun p => -((lamn n (timeI (s0n n) se τ) - lam (timeI s0 se τ)) * stripU P p.2))
        (M_U * δ) := by
      have h1 := cmLe_const_mul hP (t := -(lamn n (timeI (s0n n) se τ) - lam (timeI s0 se τ))) hMU
      rw [abs_neg] at h1
      exact cmLe_mono_C (mul_le_mul_of_nonneg_right hld hMU_pos.le |>.trans_eq (mul_comm _ _))
        (cmLe_congr hP (fun p _ => by ring) h1)
    have hBy_d : CmLe P (m - 1) (fun p => -((lamn n (timeI (s0n n) se τ) * Bn n (timeI (s0n n) se τ) -
        lam (timeI s0 se τ) * B (timeI s0 se τ)) * p.2)) (2 * Λ * max P.hi 1 * δ) := by
      have hy : CmLe P (m - 1) (fun q : ℝ × ℝ => q.2) (max P.hi 1) := by
        simpa only [one_mul, abs_one] using cmLe_snd_mul hP (m := m - 1) 1
      have hcoeff : |lamn n (timeI (s0n n) se τ) * Bn n (timeI (s0n n) se τ) -
          lam (timeI s0 se τ) * B (timeI s0 se τ)| ≤ 2 * Λ * δ := by
        have h1 : lamn n (timeI (s0n n) se τ) * Bn n (timeI (s0n n) se τ) -
            lam (timeI s0 se τ) * B (timeI s0 se τ) =
            (lamn n (timeI (s0n n) se τ) - lam (timeI s0 se τ)) * Bn n (timeI (s0n n) se τ) +
            lam (timeI s0 se τ) * (Bn n (timeI (s0n n) se τ) - B (timeI s0 se τ)) := by ring
        rw [h1]
        have hlam_pos : 0 < lam (timeI s0 se τ) := lt_of_lt_of_le (inv_pos.2 hΛ_pos) h1l
        calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
          _ = |lamn n (timeI (s0n n) se τ) - lam (timeI s0 se τ)| * |Bn n (timeI (s0n n) se τ)| +
              |lam (timeI s0 se τ)| * |Bn n (timeI (s0n n) se τ) - B (timeI s0 se τ)| := by rw [abs_mul, abs_mul]
          _ ≤ δ * Λ + Λ * δ := add_le_add (mul_le_mul hld hBn (abs_nonneg _) hδ_pos.le)
                (mul_le_mul (by rwa [abs_of_pos hlam_pos]) hBd (abs_nonneg _) hΛ_pos.le)
          _ = 2 * Λ * δ := by ring
      have hsc := cmLe_const_mul hP (t := -(lamn n (timeI (s0n n) se τ) * Bn n (timeI (s0n n) se τ) -
        lam (timeI s0 se τ) * B (timeI s0 se τ))) hy
      rw [abs_neg] at hsc
      exact cmLe_mono_C ((mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (by ring))
        (cmLe_congr hP (fun p _ => by ring) hsc)
    have hsum := cmLe_add hP (cmLe_add hP haz hU_d) hBy_d
    refine cmLe_mono_C (by dsimp only [K_u] at hδ_u; linarith)
      (cmLe_congr hP (fun p hp => ?_) hsum)
    rw [hcsmn n τ hτ p hp.2, hcsm τ hτ p hp.2]; ring
  constructor
  · intro ε hε
    obtain ⟨n₁, hn₁⟩ := hcsm_tend ε hε
    obtain ⟨n₂, hn₂⟩ := hconv ε hε
    exact ⟨max n₁ n₂, fun n hn τ hτ =>
      ⟨hn₁ n ((le_max_left _ _).trans hn) τ hτ, (hn₂ n ((le_max_right _ _).trans hn) τ hτ).2.2.2.2.2⟩⟩
  · intro g B_g hg_gr hg_cont
    refine compact_Icc_unif_tendsto_Hm hN_pos hP zero_le_one hg_cont
      (E := fun n τ f p => (ptn n).R (timeI (s0n n) se τ) f p - pt.R (timeI s0 se τ) f p)
      (M := 2 * M_R) (by positivity) ?_ ?_
    · intro τ₀ hτ₀ ε hε
      let f := g τ₀
      have hf_gr : HmGraph N P m f |B_g| :=
        ⟨(hg_gr τ₀ hτ₀).per, (hg_gr τ₀ hτ₀).c1, hmLe_abs (hg_gr τ₀ hτ₀).bound⟩
      have hf_gr1 : HmGraph N P (m - 1) f |B_g| :=
        ⟨hf_gr.per, hf_gr.c1, Nonlinear.HmLe_mono_m (by omega) hf_gr.bound⟩
      obtain ⟨δ_l, hδl_pos, hL_d⟩ := hLinC hN hk_l (abs_nonneg B_g) hf_gr (show 0 < ε / 3 by positivity)
      obtain ⟨δ_fl, hδfl_pos, hFL_d⟩ := flatL_cont_Hm ϱ hP hm hΛ hN (abs_nonneg B_g) hf_gr (show 0 < ε / 3 by positivity)
      obtain ⟨n₁, hn₁⟩ := hconv (min δ_l δ_fl) (lt_min hδl_pos hδfl_pos)
      obtain ⟨n₂, hn₂⟩ := hcsm_tend (ε / (3 * C_cm * (|B_g| + 1))) (by positivity)
      refine ⟨max n₁ n₂, fun n hn τ hτ => ?_⟩
      obtain ⟨h1l, h1h, hB, hBh, hΦp, hΦc, hZp, hZc⟩ := hlim τ hτ
      obtain ⟨h1ln, h1hn, hBn, hBhn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n τ hτ
      obtain ⟨hld, hBd, hBhd, hΦd, hZd, _⟩ := hn₁ n ((le_max_left _ _).trans hn) τ hτ
      have hd1 : min δ_l δ_fl ≤ δ_l := min_le_left _ _
      have hd2 : min δ_l δ_fl ≤ δ_fl := min_le_right _ _
      have ht1 := hL_d h1ln h1hn h1l h1h hBhn hBh hΦpn hΦp hΦcn hΦc hZpn hZp
        (cmLe_mono_C hεin_l hZcn) (cmLe_mono_C hεin_l hZc)
        (hld.trans hd1) (hBhd.trans hd1) ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hd1⟩ (cmLe_mono_C hd1 hZd)
      have ht2 := hFL_d h1ln h1hn h1l h1h hBn hB (hld.trans hd2) (hBd.trans hd2)
      have hcsm_d := hn₂ n ((le_max_right _ _).trans hn) τ hτ
      -- Use the explicit `PerX N` formula `csmForm` (agrees with `csm` on `P.E`):
      let csmF : ℝ × ℝ → ℝ := fun p =>
        lamn n (timeI (s0n n) se τ) * (graphAZ ϱ k P (lamn n (timeI (s0n n) se τ)) (Bhatn n (timeI (s0n n) se τ))
          (Φn n (timeI (s0n n) se τ)) (Zn n (timeI (s0n n) se τ)) p - (stripU P p.2 + Bn n (timeI (s0n n) se τ) * p.2)) -
        lam (timeI s0 se τ) * (graphAZ ϱ k P (lam (timeI s0 se τ)) (Bhat (timeI s0 se τ))
          (Φ (timeI s0 se τ)) (Z (timeI s0 se τ)) p - (stripU P p.2 + B (timeI s0 se τ) * p.2))
      have hcsmF_eq : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          csmF p = (ptn n).csm (timeI (s0n n) se τ) p - pt.csm (timeI s0 se τ) p := fun p hp => by
        dsimp only [csmF]; rw [hcsmn n τ hτ p hp, hcsm τ hτ p hp]
      have hcsmF_per : PerX N csmF := fun p => by
        dsimp only [csmF]
        have h1 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lamn n (timeI (s0n n) se τ)) hZpn p)
        have h2 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam (timeI s0 se τ)) hZp p)
        dsimp only [graphVel] at h1 h2
        unfold graphAZ graphA
        rw [h1, h2, hZpn p, hZp p, hΦpn (p.1, p.2 + Zn n (timeI (s0n n) se τ) p), hΦp (p.1, p.2 + Z (timeI s0 se τ) p)]
      have hcsmF_cm : CmLe P (m - 1) csmF (ε / (3 * C_cm * (|B_g| + 1))) :=
        cmLe_congr hP (fun p hp => (hcsmF_eq p hp.2).symm) hcsm_d
      have hdxf : HmLe N P (m - 1) (dx f) (|B_g| + 1) :=
        hmLe_mono_C' hP (abs_nonneg B_g) (by linarith) (hmLe_dx hP hN_pos (by omega : 1 ≤ m) hf_gr.per hf_gr.c1 hf_gr.bound)
      have ht3 : HmLe N P (m - 1) (fun p => ((ptn n).csm (timeI (s0n n) se τ) p - pt.csm (timeI s0 se τ) p) * dx f p) (ε / 3) := by
        have hp := hCmHm (N : ℝ) _ _ _ _ hN_pos (by positivity) (by positivity) hcsmF_per hcsmF_cm hdxf
        refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun p hp => by rw [hcsmF_eq p hp]) hp)
        have heq : C_cm * (ε / (3 * C_cm * (|B_g| + 1))) * (|B_g| + 1) = ε / 3 := by
          field_simp [hCcm_pos.ne', (show (0 : ℝ) < |B_g| + 1 by positivity).ne']
        linarith
      have h12 := hmLe_sub' hN_pos hP (by positivity) (by positivity) ht1 ht2
      have h123 := hmLe_add' hN_pos hP (by positivity) (by positivity) h12 ht3
      refine hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_congr_E' hN_pos hP (fun p hp => ?_) h123)
      have heq1 := hlinn n τ hτ f |B_g| hf_gr1 p hp
      have heq2 := hlin τ hτ f |B_g| hf_gr1 p hp
      linarith
    · intro n τ hτ τ₀ hτ₀ ζ hζ hdiff
      have hper : PerX N (fun p => g τ p - g τ₀ p) := fun p => by dsimp only; rw [(hg_gr τ hτ).per p, (hg_gr τ₀ hτ₀).per p]
      have hcont : ContinuousOn (fun p => g τ p - g τ₀ p) (univ ×ˢ P.E) :=
        (hg_gr τ hτ).c1.continuousOn.sub (hg_gr τ₀ hτ₀).c1.continuousOn
      have hr1 := hRbdn n τ hτ (fun p => g τ p - g τ₀ p) ζ hper hcont hdiff
      have hr2 := hRbd τ hτ (fun p => g τ p - g τ₀ p) ζ hper hcont hdiff
      have hsub := hmLe_sub' hN_pos hP (by positivity) (by positivity) hr1 hr2
      refine hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_congr_E' hN_pos hP (fun p hp => ?_) hsub)
      have hl1 := hRlinn n τ hτ (g τ) (g τ₀) (-1) p hp
      have hl2 := hRlin τ hτ (g τ) (g τ₀) (-1) p hp
      have heq : (fun a => g τ a - g τ₀ a) = fun a => g τ a + (-1) * g τ₀ a := funext fun a => by ring
      rw [heq, hl1, hl2]; ring

/-- Measurability of `s ↦ dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * v s q) a` on `Icc se 0`
when `v` has `Src N P m` and `HmContOn N P (m - 1)` on `Icc se 0`!
Proved via piecewise-constant step approximation on `Icc se 0` + `aestronglyMeasurable_dxT` +
`dxT_hmLe_bound` + Sobolev `L^∞` embedding (`sobolevRep_cmLe (k := 0)`). -/
lemma aestronglyMeasurable_dxT_curve (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in d_min : ℝ, 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {k : Option ℝ} {se : ℝ} {lam : ℝ → ℝ} {Z : ℝ → ℝ × ℝ → ℝ}
        {v : ℝ → ℝ × ℝ → ℝ} {wt : ℝ → ℝ},
        1 ≤ N → KindOK d_min k → se ≤ 0 →
        AEStronglyMeasurable lam (volume.restrict (Icc se 0)) →
        (∀ p ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => Z s p) (volume.restrict (Icc se 0))) →
        (∀ s ∈ Icc se 0, Λ⁻¹ ≤ lam s ∧ lam s ≤ Λ ∧ PerX N (Z s) ∧ CmLe P (m + 2) (Z s) ε_in) →
        (∀ s ∈ Icc se 0, 0 ≤ wt s) → (∃ M_wt, ∀ s ∈ Icc se 0, wt s ≤ M_wt) →
        Src N P m (Icc se 0) wt v → HmContOn N P (m - 1) (Icc se 0) v →
        ∀ a : ℝ × ℝ, a.2 ∈ P.E →
          AEStronglyMeasurable (fun s => dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * v s q) a)
            (volume.restrict (Icc se 0)) := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨C_T, ε_T, d_T, hCT_pos, hεT_pos, hdT_pos, hDxT⟩ := dxT_hmLe_bound ϱ hP hm hΛ
  obtain ⟨C_sob0, hCsob0_pos, hSob0⟩ := sobolevRep_cmLe hP 0
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ 2 := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min ε_T (stripExtSmallEps hP / S_cm) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by rw [hεin_def]; exact lt_min hεT_pos (div_pos (stripExtSmallEps_pos hP) hScm_pos)
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max d_T (4 * (P.hi + 1)) := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by rw [hdmin_def]; exact lt_of_lt_of_le hdT_pos (le_max_left _ _)
  refine ⟨ε_in, d_min, hεin_pos, hdmin_pos, ?_⟩
  intro N k se lam Z v wt hN hk hse hlam_m hZ_m hdata hwt_nn ⟨M_wt, hwt_le⟩ hv_src hv_cont a ha
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hεin_T : ε_in ≤ ε_T := by rw [hεin_def]; exact min_le_left _ _
  have hεin_ext : S_cm * ε_in ≤ stripExtSmallEps hP := by
    have h1 : ε_in ≤ stripExtSmallEps hP / S_cm := by rw [hεin_def]; exact min_le_right _ _
    have h2 := (le_div_iff₀ hScm_pos).1 h1; linarith
  have hk_T : KindOK d_T k := by cases k with | none => trivial | some d => exact (le_max_left _ _).trans (by rw [← hdmin_def]; exact hk)
  have hk_4 : KindOK (4 * (P.hi + 1)) k := by cases k with | none => trivial | some d => exact (le_max_right _ _).trans (by rw [← hdmin_def]; exact hk)
  obtain ⟨A_v, hAv_bd⟩ := hv_src.bdd
  let B_v : ℝ := |A_v| * max M_wt 0
  have hBv_nn : 0 ≤ B_v := mul_nonneg (abs_nonneg _) (le_max_right _ _)
  -- Every `v s` (`s ∈ Icc se 0`) is `HmGraph N P m (v s) B_v`:
  have hv_gr : ∀ s ∈ Icc se 0, HmGraph N P m (v s) B_v := fun s hs => by
    have hhm0 : HmLe N P m (v s) (|A_v| * wt s) := by
      have h := hmLe_abs (hAv_bd s hs)
      rwa [abs_mul, abs_of_nonneg (hwt_nn s hs)] at h
    have hhm : HmLe N P m (v s) B_v :=
      hmLe_mono_C' hP (mul_nonneg (abs_nonneg _) (hwt_nn s hs))
        (mul_le_mul_of_nonneg_left ((hwt_le s hs).trans (le_max_left _ _)) (abs_nonneg _)) hhm0
    have hrep_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, sobolevRep N P (v s) p = v s p := fun p hp =>
      sobolevRep_eq_of_continuousOn hN hP hBv_nn (hv_src.per s hs) (hv_src.cont s hs)
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) hhm) hp
    exact ⟨hv_src.per s hs, (sobolevRep_contDiffOn_one hN (by omega : 3 ≤ m) hP hBv_nn hhm).congr (fun p hp => (hrep_eq p hp).symm), hhm⟩
  -- For any fixed `t ∈ Icc se 0`, `s ↦ dxT ϱ k (lam s) P (Z s) (P.p * v t) a` is `AEStronglyMeasurable`:
  have hmeas_fixed : ∀ t ∈ Icc se 0,
      AEStronglyMeasurable (fun s => dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * v t q) a)
        (volume.restrict (Icc se 0)) := fun t ht => by
    have hvt := hv_gr t ht
    have hq_per : PerX N (fun q => P.p q.2 * v t q) := fun q => by dsimp only; rw [hvt.per q]
    have hq_cd : ContDiffOn ℝ (1 : ℕ) (fun q => P.p q.2 * v t q) (univ ×ˢ P.E) :=
      (((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul hvt.c1
    refine aestronglyMeasurable_dxT ϱ hP hN_pos hΛ_pos hk_4 hlam_m ?_ ?_ hZ_m hq_per hq_cd ha
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      obtain ⟨hlo, hhi, _, _⟩ := hdata s hs
      exact ⟨lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo, hhi⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      obtain ⟨hlo, hhi, _, hZc⟩ := hdata s hs
      have hlam : 0 < lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo
      have hsc := cmLe_scaleX hP (c := lam s) (cmLe_mono_order (by omega : 2 ≤ m + 2) hZc)
      refine cmLe_mono_C ?_ hsc
      have hpow : (max 1 |lam s|) ^ 2 ≤ S_cm := by
        rw [abs_of_pos hlam, hScm_def]; exact pow_le_pow_left₀ (by positivity) (max_le hΛ hhi) 2
      exact (mul_le_mul_of_nonneg_right hpow hεin_pos.le).trans hεin_ext
  -- Degenerate case `se = 0`: `volume.restrict (Icc 0 0) = 0`:
  rcases eq_or_lt_of_le hse with rfl | hse_lt
  · have hvol : volume (Icc (0 : ℝ) 0) = 0 := by rw [Real.volume_Icc]; simp
    have hμ0 : volume.restrict (Icc (0 : ℝ) 0) = 0 := Measure.restrict_eq_zero.2 hvol
    rw [hμ0]; exact aestronglyMeasurable_zero_measure _
  -- Non-degenerate `se < 0`: partition `Icc se 0` into `K + 1` equal steps and take `K → ∞`:
  let stepIdx : ℕ → ℝ → ℕ := fun K s => min K ⌊((K + 1 : ℝ) * (s - se) / (-se))⌋₊
  let tGrid : ℕ → ℕ → ℝ := fun K j => se + (j : ℝ) / (K + 1 : ℝ) * (-se)
  have htGrid_mem : ∀ K j, j ≤ K → tGrid K j ∈ Icc se 0 := fun K j hj => by
    dsimp only [tGrid]
    have hdiv_nn : 0 ≤ (j : ℝ) / (K + 1 : ℝ) := by positivity
    have hdiv_le : (j : ℝ) / (K + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (by omega : j ≤ K + 1)) (by positivity)
    constructor <;> nlinarith
  have hstep_dist : ∀ K : ℕ, ∀ s ∈ Icc se 0, |s - tGrid K (stepIdx K s)| ≤ (-se) / (K + 1 : ℝ) := fun K s hs => by
    dsimp only [tGrid, stepIdx]
    have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
    have hneg_se : 0 < -se := by linarith
    let u : ℝ := (K + 1 : ℝ) * (s - se) / (-se)
    have hu_nn : 0 ≤ u := div_nonneg (mul_nonneg hK1_pos.le (by linarith [hs.1])) hneg_se.le
    have hu_le : u ≤ (K + 1 : ℝ) := by
      dsimp only [u]; rw [div_le_iff₀ hneg_se]; nlinarith [hs.2]
    by_cases hfl : ⌊u⌋₊ ≤ K
    · rw [min_eq_right hfl]
      have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nn
      have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
      have hdiff : s - (se + (⌊u⌋₊ : ℝ) / (K + 1 : ℝ) * (-se)) = (u - (⌊u⌋₊ : ℝ)) * ((-se) / (K + 1 : ℝ)) := by
        dsimp only [u]; field_simp [hK1_pos.ne', hneg_se.ne', hse_lt.ne]; ring
      rw [hdiff, abs_mul, abs_of_nonneg (by linarith), abs_of_pos (div_pos hneg_se hK1_pos)]
      exact (mul_le_mul_of_nonneg_right (by linarith) (div_pos hneg_se hK1_pos).le).trans_eq (one_mul _)
    · push Not at hfl
      have hge : (K + 1 : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast hfl
      have hu_eq : u = (K + 1 : ℝ) := le_antisymm hu_le (hge.trans (Nat.floor_le hu_nn))
      rw [min_eq_left hfl.le]
      have hs0 : s = 0 := by
        have h1 : (K + 1 : ℝ) * (s - se) = (K + 1 : ℝ) * (-se) := (div_eq_iff hneg_se.ne').1 hu_eq
        nlinarith
      rw [hs0]
      have heq : (0 : ℝ) - (se + (K : ℝ) / (K + 1 : ℝ) * (-se)) = (-se) / (K + 1 : ℝ) := by
        field_simp [hK1_pos.ne']; ring
      rw [heq, abs_of_pos (div_pos hneg_se hK1_pos)]
  let Fseq : ℕ → ℝ → ℝ := fun K s =>
    ∑ j ∈ Finset.range (K + 1),
      (if stepIdx K s = j then dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * v (tGrid K j) q) a else 0)
  have hFseq_meas : ∀ K : ℕ, AEStronglyMeasurable (Fseq K) (volume.restrict (Icc se 0)) := fun K => by
    refine Finset.aestronglyMeasurable_fun_sum _ fun j hj => ?_
    have hjK : j ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hset_meas : MeasurableSet {s : ℝ | stepIdx K s = j} := by
      have hm_step : Measurable (stepIdx K) := by
        dsimp only [stepIdx]
        exact measurable_const.min (Nat.measurable_floor.comp
          ((measurable_const.mul (measurable_id.sub measurable_const)).div_const (-se)))
      exact hm_step (measurableSet_singleton j)
    have hind := (hmeas_fixed (tGrid K j) (htGrid_mem K j hjK)).indicator hset_meas
    exact hind.congr (Eventually.of_forall fun s => by simp [Set.indicator])
  have hFseq_tend : ∀ᵐ s ∂(volume.restrict (Icc se 0)),
      Tendsto (fun K => Fseq K s) atTop (𝓝 (dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * v s q) a)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    obtain ⟨hlo, hhi, hZp, hZc⟩ := hdata s hs
    have hlam : 0 < lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo
    have hZt2 : CmLe P 2 (fun q => Z s (lam s * q.1, q.2)) (stripExtSmallEps hP) := by
      have hsc := cmLe_scaleX hP (c := lam s) (cmLe_mono_order (by omega : 2 ≤ m + 2) hZc)
      refine cmLe_mono_C ?_ hsc
      have hpow : (max 1 |lam s|) ^ 2 ≤ S_cm := by
        rw [abs_of_pos hlam, hScm_def]; exact pow_le_pow_left₀ (by positivity) (max_le hΛ hhi) 2
      exact (mul_le_mul_of_nonneg_right hpow hεin_pos.le).trans hεin_ext
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ζ : ℝ := ε / (Λ * C_sob0 * C_T + 1)
    have hζ_pos : 0 < ζ := by positivity
    obtain ⟨δ, hδ_pos, hδ_v⟩ := hv_cont s hs ζ hζ_pos
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((-se) / δ)
    refine ⟨K₀, fun K hK => ?_⟩
    have hj_mem : stepIdx K s ∈ Finset.range (K + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_left _ _))
    have hF_eq : Fseq K s = dxT ϱ k (lam s) P (Z s) (fun q => P.p q.2 * v (tGrid K (stepIdx K s)) q) a := by
      dsimp only [Fseq]
      rw [Finset.sum_eq_single (stepIdx K s)]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hnot; exact (hnot hj_mem).elim
    rw [hF_eq, Real.dist_eq]
    let t := tGrid K (stepIdx K s)
    have ht_mem : t ∈ Icc se 0 := htGrid_mem K (stepIdx K s) (min_le_left _ _)
    have hdist : |t - s| < δ := by
      rw [abs_sub_comm]
      have h1 := hstep_dist K s hs
      have hK1 : (-se) / δ < (K + 1 : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast (by omega : K₀ ≤ K + 1))
      have h2 : (-se) / (K + 1 : ℝ) < δ := (div_lt_iff₀ (by positivity)).2
        (by have := (div_lt_iff₀ hδ_pos).1 hK1; linarith)
      exact h1.trans_lt h2
    have hv_diff_m1 : HmLe N P (m - 1) (fun p => v t p - v s p) ζ := hδ_v t ht_mem hdist
    have hv_diff_gr : HmGraph N P m (fun p => v t p - v s p) (2 * B_v) :=
      ⟨fun p => by rw [(hv_gr t ht_mem).per p, (hv_gr s hs).per p],
       (hv_gr t ht_mem).c1.sub (hv_gr s hs).c1,
       hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_sub' hN_pos hP hBv_nn hBv_nn (hv_gr t ht_mem).bound (hv_gr s hs).bound)⟩
    have hT_bd := hDxT hN hk_T hlo hhi hZp (cmLe_mono_C hεin_T hZc) (by positivity) hζ_pos.le hv_diff_gr hv_diff_m1
    -- Express `dxT(p * v t) - dxT(p * v s) = dxT(p * (v t - v s))` by `dxT_props_of_c1`:
    have hlin_T : ∀ q : ℝ × ℝ, q.2 ∈ P.E →
        dxT ϱ k (lam s) P (Z s) (fun r => P.p r.2 * v t r) q -
        dxT ϱ k (lam s) P (Z s) (fun r => P.p r.2 * v s r) q =
        dxT ϱ k (lam s) P (Z s) (fun r => P.p r.2 * (v t r - v s r)) q := fun q hq => by
      have hpr := dxT_props_of_c1 ϱ hP hN_pos hlam hZt2
      have hpt_per : PerX N (fun r => P.p r.2 * v t r) := fun r => by dsimp only; rw [(hv_gr t ht_mem).per r]
      have hps_per : PerX N (fun r => P.p r.2 * v s r) := fun r => by dsimp only; rw [(hv_gr s hs).per r]
      have hpt_c1 : ContDiffOn ℝ 1 (fun r => P.p r.2 * v t r) (univ ×ˢ P.E) :=
        (((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul (hv_gr t ht_mem).c1
      have hps_c1 : ContDiffOn ℝ 1 (fun r => P.p r.2 * v s r) (univ ×ˢ P.E) :=
        (((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul (hv_gr s hs).c1
      have hsub_eq : (fun r => P.p r.2 * (v t r - v s r)) = fun r => (P.p r.2 * v t r) + (-1) * (P.p r.2 * v s r) :=
        funext fun r => by ring
      rw [hsub_eq, hpr.2 hpt_per hpt_c1 hps_per hps_c1 k hk_4 (-1) hq]; ring
    -- Apply `sobolevRep_cmLe (k := 0)` to `fun q => lam s * dxT ... (P.p * (v t - v s)) q`:
    let D : ℝ × ℝ → ℝ := fun q => lam s * dxT ϱ k (lam s) P (Z s) (fun r => P.p r.2 * (v t r - v s r)) q
    have hD_per : PerX N D := fun q => by
      dsimp only [D]; congr 1
      have hq_per : PerX N (fun r => P.p r.2 * (v t r - v s r)) := fun r => by
        dsimp only; congr 1; exact hv_diff_gr.per r
      exact dxT_perX ϱ k (lam s) N P hZp hq_per q
    have hD_cont : ContinuousOn D (univ ×ˢ P.E) := by
      have hq_per : PerX N (fun r => P.p r.2 * (v t r - v s r)) := fun r => by
        dsimp only; congr 1; exact hv_diff_gr.per r
      have hq_c1 : ContDiffOn ℝ 1 (fun r => P.p r.2 * (v t r - v s r)) (univ ×ˢ P.E) :=
        (((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul hv_diff_gr.c1
      exact continuousOn_const.mul (dxT_continuousOn_of_c1 ϱ hP hN_pos hlam hZt2 hq_per hq_c1 hk_4)
    have hD_cm0 := hSob0 N D (C_T * ζ) hN (by positivity) (Nonlinear.HmLe_mono_m (by omega : 0 + 2 ≤ m - 1) hT_bd)
    have hD_rep := sobolevRep_eq_of_continuousOn hN hP (by positivity) hD_per hD_cont
      (Nonlinear.HmLe_mono_m (by omega : 2 ≤ m - 1) hT_bd) ⟨trivial, ha⟩
    have hD_abs : |D a| ≤ C_sob0 * (C_T * ζ) := by
      have h1 := hD_cm0.2 0 le_rfl a ⟨trivial, ha⟩
      rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, hD_rep] at h1; exact h1
    rw [hlin_T a ha]
    have hlam_inv : (lam s)⁻¹ ≤ Λ := (inv_le_iff_one_le_mul₀ hlam).2
      (by have := (inv_le_iff_one_le_mul₀ hΛ_pos).1 hlo; linarith)
    calc |dxT ϱ k (lam s) P (Z s) (fun r => P.p r.2 * (v t r - v s r)) a|
        = (lam s)⁻¹ * |D a| := by
          dsimp only [D]; rw [abs_mul, abs_of_pos hlam]; field_simp [hlam.ne']
      _ ≤ Λ * (C_sob0 * (C_T * ζ)) := mul_le_mul hlam_inv hD_abs (abs_nonneg _) hΛ_pos.le
      _ < ε := by
          dsimp only [ζ]
          have hden : 0 < Λ * C_sob0 * C_T + 1 := by positivity
          have h1 : Λ * C_sob0 * C_T / (Λ * C_sob0 * C_T + 1) < 1 := (div_lt_one hden).2 (by linarith)
          calc Λ * (C_sob0 * (C_T * (ε / (Λ * C_sob0 * C_T + 1))))
              = (Λ * C_sob0 * C_T / (Λ * C_sob0 * C_T + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right h1 hε
            _ = ε := one_mul _
  exact aestronglyMeasurable_of_tendsto_ae atTop hFseq_meas hFseq_tend

private lemma perX_dx_of_perX {N : ℝ} {g : ℝ × ℝ → ℝ} (hg : PerX N g) : PerX N (dx g) := fun q => by
  dsimp only [dx]
  have hfn : (fun x => g (x, q.2)) = fun x => g (x + 2 * π * N, q.2) := funext fun x => (hg (x, q.2)).symm
  have hsh := deriv_comp_add_const (fun x => g (x, q.2)) (2 * π * N) q.1
  rw [← hfn] at hsh; exact hsh.symm

private lemma perX_divΦ_graph {N lam : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    (hΦp : PerX N Φ) (hZp : PerX N Z) :
    PerX N (fun q => divΦ lam Φ (q.1, q.2 + Z q)) := fun q => by
  dsimp only [divΦ]
  have hfn : (fun z : ℝ × ℝ => Φ z) = fun z => Φ (z + (2 * π * N, (0 : ℝ))) :=
    funext fun z => by
      have hz : z + (2 * π * N, (0 : ℝ)) = (z.1 + 2 * π * N, z.2) := by ext <;> simp
      rw [hz]; exact (hΦp z).symm
  have hfd : fderiv ℝ Φ (q.1 + 2 * π * N, q.2 + Z (q.1 + 2 * π * N, q.2)) =
      fderiv ℝ Φ (q.1, q.2 + Z q) := by
    rw [hZp q]
    have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ) (a := (2 * π * N, (0 : ℝ))) (x := (q.1, q.2 + Z q))
    rw [← hfn] at h1; simpa only [Prod.mk_add_mk, add_zero] using h1.symm
  rw [hfd]

private lemma perX_graphAZ_of_perX (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    {N lam Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ}
    (hΦp : PerX N Φ) (hZp : PerX N Z) :
    PerX N (graphAZ ϱ k P lam Bhat Φ Z) := fun q => by
  unfold graphAZ graphA
  have hv1 := congrArg Prod.fst (graphVel_perX ϱ k P N (lam := lam) hZp q)
  dsimp only [graphVel] at hv1
  rw [hv1, hZp q, hΦp (q.1, q.2 + Z q)]

private lemma differentiableAt_x_of_contDiffOn1 {P : Profile} {W : ℝ × ℝ → ℝ}
    (hW : ContDiffOn ℝ 1 W (univ ×ˢ P.E)) {p : ℝ × ℝ} (hp : p.2 ∈ P.E) :
    DifferentiableAt ℝ (fun x => W (x, p.2)) p.1 := by
  have h1 : DifferentiableOn ℝ (fun x => W (x, p.2)) univ :=
    (hW.differentiableOn one_ne_zero).comp (differentiable_id.prodMk (differentiable_const p.2)).differentiableOn
      (fun _ _ => ⟨trivial, hp⟩)
  exact (h1 p.1 trivial).differentiableAt Filter.univ_mem

/-- `Src N P (m - 1) (Icc se 0) wt` regularity for `s ↦ lateRHS ϱ P r 0 s (v s)` (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`). -/
private lemma lateRHS_src_of_data (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in d_min : ℝ, 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {se : ℝ} {wt : ℝ → ℝ} {r : LateRef} {M_cr : ℝ} {v : ℝ → ℝ × ℝ → ℝ},
        1 ≤ N → se ≤ 0 → KindOK d_min r.k → 0 ≤ M_cr →
        (∀ s ∈ Icc se 0, 0 ≤ wt s) → (∃ M_wt, ∀ s ∈ Icc se 0, wt s ≤ M_wt) →
        AEStronglyMeasurable r.lam (volume.restrict (Icc se 0)) →
        AEStronglyMeasurable r.Bhat (volume.restrict (Icc se 0)) →
        (∀ p ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => r.Z s p) (volume.restrict (Icc se 0)) ∧
          AEStronglyMeasurable (fun s => r.cr s p) (volume.restrict (Icc se 0))) →
        (∀ z : ℝ × ℝ, AEStronglyMeasurable (fun s => r.Φ s z) (volume.restrict (Icc se 0))) →
        (∀ s ∈ Icc se 0,
          Λ⁻¹ ≤ r.lam s ∧ r.lam s ≤ Λ ∧ |r.Bhat s| ≤ Λ ∧
          PerX N (r.Φ s) ∧ FieldCmLe (m + 2) (r.Φ s) Λ ∧
          PerX N (r.Z s) ∧ CmLe P (m + 2) (r.Z s) ε_in ∧
          PerX N (r.cr s) ∧ ContinuousOn (r.cr s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (r.cr s) M_cr) →
        Src N P m (Icc se 0) wt v → HmContOn N P (m - 1) (Icc se 0) v →
        Src N P (m - 1) (Icc se 0) wt (fun s p => lateRHS ϱ P r (fun _ _ => 0) s (v s) p) := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨M_AZ, ε_azb, d_azb, hMAZ_pos, hεazb_pos, hdazb_pos, hAZB⟩ := cmLe_lam_graphAZ_bound ϱ hP hm hΛ
  obtain ⟨C_T, ε_T, d_T, hCT_pos, hεT_pos, hdT_pos, hDxT⟩ := dxT_hmLe_bound ϱ hP hm hΛ
  obtain ⟨ε_mT, d_mT, hεmT_pos, hdmT_pos, hMeasT⟩ := aestronglyMeasurable_dxT_curve ϱ hP hm hΛ
  obtain ⟨ε_gv, hεgv_pos, hGV⟩ := graphVel_tendsto_of_cmLe ϱ hP hm hΛ
  obtain ⟨C_divb, hCdivb_pos, hDivB⟩ := cmLe_divΦ hP (m - 1)
  obtain ⟨C_cm, hCcm_pos, hCmHm⟩ := cmLe_mul_hmLe hP (m - 1)
  obtain ⟨C_m, hCm_pos, hMul⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  obtain ⟨C_sob2, hCsob2_pos, hSob2⟩ := sobolevRep_cmLe hP 2
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ 2 := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x =
      min (min (min ε_azb ε_T) (min ε_mT ε_gv)) (min (stripExtSmallEps hP / S_cm) (min (P.lo / 2) (1 / 4))) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by
    rw [hεin_def]
    exact lt_min (lt_min (lt_min hεazb_pos hεT_pos) (lt_min hεmT_pos hεgv_pos))
      (lt_min (div_pos (stripExtSmallEps_pos hP) hScm_pos) (lt_min (by linarith [hP.lo_pos]) (by norm_num)))
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max (max d_azb d_T) (max d_mT (max (4 * (P.hi + 1)) 1)) := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by
    rw [hdmin_def]; exact lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨ε_in, d_min, hεin_pos, hdmin_pos, ?_⟩
  intro N se wt r M_cr v hN hse hk hMcr hwt_nn ⟨M_wt, hwt_le⟩ hlam_m hBhat_m hZcr_m hΦ_m hbd hv_src hv_cont
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hεin_azb : ε_in ≤ ε_azb := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεin_T : ε_in ≤ ε_T := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεin_mT : ε_in ≤ ε_mT := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεin_gv : ε_in ≤ ε_gv := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεin_ext : S_cm * ε_in ≤ stripExtSmallEps hP := by
    have h1 : ε_in ≤ stripExtSmallEps hP / S_cm := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ hScm_pos).1 h1; linarith
  have hεin_lo : ε_in ≤ P.lo / 2 := by rw [hεin_def]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεin_4 : ε_in ≤ 1 / 4 := by rw [hεin_def]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεin_1 : ε_in ≤ 1 := hεin_4.trans (by norm_num)
  have hk_azb : KindOK d_azb r.k := by
    cases h : r.k with
    | none => trivial
    | some d => rw [h] at hk; exact ((le_max_left _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_T : KindOK d_T r.k := by
    cases h : r.k with
    | none => trivial
    | some d => rw [h] at hk; exact ((le_max_right _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_mT : KindOK d_mT r.k := by
    cases h : r.k with
    | none => trivial
    | some d => rw [h] at hk; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_4 : KindOK (4 * (P.hi + 1)) r.k := by
    cases h : r.k with
    | none => trivial
    | some d => rw [h] at hk; exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (by rw [← hdmin_def]; exact hk)
  have hk_pos : ∀ d : ℝ, r.k = some d → 0 < d := fun d hd => by
    rw [hd] at hk
    have h1 : 1 ≤ d := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans (by rw [← hdmin_def]; exact hk)
    linarith
  obtain ⟨A_v, hAv_bd⟩ := hv_src.bdd
  let B_v : ℝ := |A_v| * max M_wt 0
  have hBv_nn : 0 ≤ B_v := mul_nonneg (abs_nonneg _) (le_max_right _ _)
  have hv_gr_wt : ∀ s ∈ Icc se 0, HmGraph N P m (v s) (|A_v| * wt s) := fun s hs => by
    have hAw_nn : 0 ≤ |A_v| * wt s := mul_nonneg (abs_nonneg _) (hwt_nn s hs)
    have hhm : HmLe N P m (v s) (|A_v| * wt s) := by
      have h := hmLe_abs (hAv_bd s hs); rwa [abs_mul, abs_of_nonneg (hwt_nn s hs)] at h
    have hrep_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, sobolevRep N P (v s) p = v s p := fun p hp =>
      sobolevRep_eq_of_continuousOn hN hP hAw_nn (hv_src.per s hs) (hv_src.cont s hs)
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) hhm) hp
    exact ⟨hv_src.per s hs, (sobolevRep_contDiffOn_one hN (by omega : 3 ≤ m) hP hAw_nn hhm).congr (fun p hp => (hrep_eq p hp).symm), hhm⟩
  have hv_gr : ∀ s ∈ Icc se 0, HmGraph N P m (v s) B_v := fun s hs =>
    ⟨(hv_gr_wt s hs).per, (hv_gr_wt s hs).c1,
     hmLe_mono_C' hP (mul_nonneg (abs_nonneg _) (hwt_nn s hs))
       (mul_le_mul_of_nonneg_left ((hwt_le s hs).trans (le_max_left _ _)) (abs_nonneg _)) (hv_gr_wt s hs).bound⟩
  have hv_cm2 : ∀ s ∈ Icc se 0, CmLe P 2 (v s) (C_sob2 * B_v) := fun s hs => by
    have h1 := hSob2 N (v s) B_v hN hBv_nn (Nonlinear.HmLe_mono_m (by omega : 2 + 2 ≤ m) (hv_gr s hs).bound)
    have hrep_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, sobolevRep N P (v s) p = v s p := fun p hp =>
      sobolevRep_eq_of_continuousOn hN hP hBv_nn (hv_src.per s hs) (hv_src.cont s hs)
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) (hv_gr s hs).bound) hp
    exact cmLe_congr hP hrep_eq h1
  have hAZ_cm : ∀ s ∈ Icc se 0, CmLe P m (fun p => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) p) M_AZ :=
    fun s hs => by
      obtain ⟨hlo, hhi, hBh, _, hΦc, hZp, hZc, _, _, _⟩ := hbd s hs
      exact hAZB hN1 hk_azb hlo hhi hBh hZp (cmLe_mono_C hεin_azb hZc) hΦc
  have hAZ_diff : ∀ s ∈ Icc se 0, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      DifferentiableAt ℝ (fun x => graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) (x, p.2)) p.1 :=
    fun s hs p hp => by
      have hlam : 0 < r.lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) (hbd s hs).1
      have hd1 := differentiableAt_x_of_contDiffOn1 ((hAZ_cm s hs).1.of_le (by exact_mod_cast (by omega : 1 ≤ m))) hp
      simpa only [inv_mul_cancel_left₀ hlam.ne'] using hd1.const_mul (r.lam s)⁻¹
  have hv_diff : ∀ s ∈ Icc se 0, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      DifferentiableAt ℝ (fun x => v s (x, p.2)) p.1 :=
    fun s hs p hp => differentiableAt_x_of_contDiffOn1 (hv_gr s hs).c1 hp
  have hprod_deriv : ∀ s ∈ Icc se 0, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      r.lam s * deriv (fun x => graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) (x, p.2) * v s (x, p.2)) p.1 =
      dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) p * v s p +
      (r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) p) * dx (v s) p := fun s hs p hp => by
    rw [deriv_fun_mul (hAZ_diff s hs p hp) (hv_diff s hs p hp)]
    have hsc : dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) p =
        r.lam s * deriv (fun x => graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) (x, p.2)) p.1 :=
      deriv_const_mul (r.lam s) (hAZ_diff s hs p hp)
    rw [hsc]; dsimp only [dx]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `per`:
    intro s hs p
    obtain ⟨_, _, _, hΦp, _, hZp, _, hcrp, _, _⟩ := hbd s hs
    have hAZ_per := perX_graphAZ_of_perX ϱ r.k P (lam := r.lam s) (Bhat := r.Bhat s) hΦp hZp
    have hAf_per : PerX N (fun q => graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q * v s q) :=
      fun q => by dsimp only; rw [hAZ_per q, hv_src.per s hs q]
    have hdxT_p : PerX N (dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * v s q)) :=
      dxT_perX ϱ r.k (r.lam s) N P hZp (fun q => by dsimp only; rw [hv_src.per s hs q])
    have hdiv_p := perX_divΦ_graph (lam := r.lam s) hΦp hZp p
    have hdx_Af := perX_dx_of_perX hAf_per p
    have hdx_v := perX_dx_of_perX (hv_src.per s hs) p
    dsimp only [lateRHS, linF]
    dsimp only [dx] at hdx_Af
    dsimp only at hdiv_p
    rw [hdx_Af, hdxT_p p, hdiv_p, hv_src.per s hs p, hcrp p, hdx_v]
  · -- `cont`:
    intro s hs
    obtain ⟨hlo, hhi, _, _, hΦc, hZp, hZc, _, hcr_c, _⟩ := hbd s hs
    have hlam : 0 < r.lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo
    have hZt2 : CmLe P 2 (fun q => r.Z s (r.lam s * q.1, q.2)) (stripExtSmallEps hP) := by
      have hsc := cmLe_scaleX hP (c := r.lam s) (cmLe_mono_order (by omega : 2 ≤ m + 2) hZc)
      refine cmLe_mono_C ?_ hsc
      have hpow : (max 1 |r.lam s|) ^ 2 ≤ S_cm := by
        rw [abs_of_pos hlam, hScm_def]; exact pow_le_pow_left₀ (by positivity) (max_le hΛ hhi) 2
      exact (mul_le_mul_of_nonneg_right hpow hεin_pos.le).trans hεin_ext
    have hdxv_c : ContinuousOn (dx (v s)) (univ ×ˢ P.E) := (cmLe_dx hP (hv_cm2 s hs)).1.continuousOn
    have hdxAZ_c : ContinuousOn (dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q)) (univ ×ˢ P.E) :=
      (cmLe_dx hP (cmLe_mono_order (by omega : 1 + 1 ≤ m) (hAZ_cm s hs))).1.continuousOn
    have hdxT_c : ContinuousOn (dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * v s q)) (univ ×ˢ P.E) := by
      have hq_per : PerX N (fun q => P.p q.2 * v s q) := fun q => by dsimp only; rw [(hv_gr s hs).per q]
      have hq_c1 : ContDiffOn ℝ 1 (fun q => P.p q.2 * v s q) (univ ×ˢ P.E) :=
        (((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul (hv_gr s hs).c1
      exact dxT_continuousOn_of_c1 ϱ hP hN_pos hlam hZt2 hq_per hq_c1 hk_4
    have hdiv_c : ContinuousOn (fun q => divΦ (r.lam s) (r.Φ s) (q.1, q.2 + r.Z s q)) (univ ×ˢ P.E) := by
      have h1 := hDivB (r.lam s) (r.Φ s) (r.Z s) Λ hΛ_pos.le
        ⟨hΦc.1.of_le (Nat.cast_le.2 (by omega)), fun l hl => hΦc.2 l (by omega)⟩
        (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZc))
      exact h1.1.continuousOn
    have hcomb : ContinuousOn (fun p : ℝ × ℝ =>
        -(dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) p * v s p +
          (r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) p) * dx (v s) p) +
        r.lam s * dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * v s q) p +
        divΦ (r.lam s) (r.Φ s) (p.1, p.2 + r.Z s p) * v s p - r.cr s p * dx (v s) p + 0) (univ ×ˢ P.E) :=
      ((((hdxAZ_c.mul (hv_src.cont s hs)).add ((hAZ_cm s hs).1.continuousOn.mul hdxv_c)).neg.add
        (continuousOn_const.mul hdxT_c)).add (hdiv_c.mul (hv_src.cont s hs))).sub (hcr_c.mul hdxv_c) |>.add continuousOn_const
    exact hcomb.congr fun p hp => by dsimp only [lateRHS, linF]; rw [hprod_deriv s hs p hp.2]
  · -- `meas`:
    intro p hp
    let μ := volume.restrict (Icc se 0)
    have hAZ_m := aestronglyMeasurable_graphAZ_dx_divΦ ϱ (k := r.k) hP hN_pos (μ := μ)
      hlam_m hBhat_m
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact lt_of_lt_of_le (inv_pos.2 hΛ_pos) (hbd s hs).1)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact (hbd s hs).2.2.2.2.2.1)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact (hbd s hs).2.2.2.2.2.2.1.1.of_le (by exact_mod_cast (by omega : 1 ≤ m + 2)))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact graphOK_of_cmLe_small' hP (m := m + 2) (by omega) hεin_pos.le hεin_lo (by linarith) (hbd s hs).2.2.2.2.2.2.1)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          exact (hbd s hs).2.2.2.2.1.1.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2)))
      (fun q hq => (hZcr_m q hq).1) hΦ_m hk_pos
      (fun _ q hq => by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        obtain ⟨hlo, hhi, _, _, _, hZp, hZc, _, _, _⟩ := hbd s hs
        exact hGV hN1 hlo hhi hZp (cmLe_mono_C hεin_gv hZc) q hq)
      (fun q hq => by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact hAZ_diff s hs q hq) hp
    have hdxv_m : AEStronglyMeasurable (fun s => dx (v s) p) μ :=
      aestronglyMeasurable_deriv_of_diff
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hv_diff s hs p hp)
        (fun x => hv_src.meas (x, p.2) hp)
    have hdxT_m : AEStronglyMeasurable (fun s => dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * v s q) p) μ :=
      hMeasT hN hk_mT hse hlam_m (fun q hq => (hZcr_m q hq).1)
        (fun s hs => ⟨(hbd s hs).1, (hbd s hs).2.1, (hbd s hs).2.2.2.2.2.1,
          cmLe_mono_C hεin_mT (hbd s hs).2.2.2.2.2.2.1⟩)
        hwt_nn ⟨M_wt, hwt_le⟩ hv_src hv_cont p hp
    have hcomb_m : AEStronglyMeasurable (fun s =>
        -(r.lam s * (deriv (fun x => graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) (x, p.2)) p.1 * v s p +
          graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) p * dx (v s) p)) +
        r.lam s * dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * v s q) p +
        divΦ (r.lam s) (r.Φ s) (p.1, p.2 + r.Z s p) * v s p - r.cr s p * dx (v s) p + 0) μ :=
      ((((hlam_m.mul ((hAZ_m.2.1.mul (hv_src.meas p hp)).add (hAZ_m.1.mul hdxv_m))).neg.add
        (hlam_m.mul hdxT_m)).add (hAZ_m.2.2.mul (hv_src.meas p hp))).sub ((hZcr_m p ⟨trivial, hp⟩).2.mul hdxv_m)).add
        aestronglyMeasurable_const
    refine hcomb_m.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    dsimp only [lateRHS, linF, dx]
    rw [deriv_fun_mul (hAZ_diff s hs p hp) (hv_diff s hs p hp)]
  · -- `bdd`:
    let K_r : ℝ := (2 * C_cm * M_AZ + C_T + C_cm * (C_divb * (Λ + 1) * Λ) + C_m * M_cr + 1) * |A_v|
    refine ⟨K_r, fun s hs => ?_⟩
    obtain ⟨hlo, hhi, _, hΦp, hΦc, hZp, hZc, _, _, hcr_hm⟩ := hbd s hs
    have hlam : 0 < r.lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo
    have hwt_s : 0 ≤ wt s := hwt_nn s hs
    have hAw_nn : 0 ≤ |A_v| * wt s := mul_nonneg (abs_nonneg _) hwt_s
    have hvs_gr := hv_gr_wt s hs
    have hvs_m1 : HmLe N P (m - 1) (v s) (|A_v| * wt s) := Nonlinear.HmLe_mono_m (by omega) hvs_gr.bound
    have hdxv_m1 : HmLe N P (m - 1) (dx (v s)) (|A_v| * wt s) :=
      hmLe_dx hP hN_pos (by omega : 1 ≤ m) hvs_gr.per hvs_gr.c1 hvs_gr.bound
    have hAZ_per : PerX N (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) :=
      fun q => by dsimp only; congr 1; exact perX_graphAZ_of_perX ϱ r.k P hΦp hZp q
    have hdxAZ_cm : CmLe P (m - 1) (dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q)) M_AZ :=
      cmLe_dx hP (cmLe_mono_order (by omega : m - 1 + 1 ≤ m) (hAZ_cm s hs))
    have ht1 : HmLe N P (m - 1) (fun p => -(dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) p * v s p))
        (C_cm * M_AZ * (|A_v| * wt s)) := by
      have hp := hCmHm (N : ℝ) _ _ _ _ hN_pos hMAZ_pos.le hAw_nn (perX_dx_of_perX hAZ_per) hdxAZ_cm hvs_m1
      have hneg := SQG.Nonlinear.HmLe_smul (-1) hp
      rw [abs_neg, abs_one, one_mul] at hneg
      exact hmLe_congr_E' hN_pos hP (fun p _ => by ring) hneg
    have ht2 : HmLe N P (m - 1) (fun p => -((r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) p) * dx (v s) p))
        (C_cm * M_AZ * (|A_v| * wt s)) := by
      have hp := hCmHm (N : ℝ) _ _ _ _ hN_pos hMAZ_pos.le hAw_nn hAZ_per
        (cmLe_mono_order (by omega : m - 1 ≤ m) (hAZ_cm s hs)) hdxv_m1
      have hneg := SQG.Nonlinear.HmLe_smul (-1) hp
      rw [abs_neg, abs_one, one_mul] at hneg
      exact hmLe_congr_E' hN_pos hP (fun p _ => by ring) hneg
    have ht3 : HmLe N P (m - 1) (fun p => r.lam s * dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * v s q) p)
        (C_T * (|A_v| * wt s)) :=
      hDxT hN hk_T hlo hhi hZp (cmLe_mono_C hεin_T hZc) hAw_nn hAw_nn hvs_gr hvs_m1
    have ht4 : HmLe N P (m - 1) (fun p => divΦ (r.lam s) (r.Φ s) (p.1, p.2 + r.Z s p) * v s p)
        (C_cm * (C_divb * (Λ + 1) * Λ) * (|A_v| * wt s)) := by
      have hdiv0 := hDivB (r.lam s) (r.Φ s) (r.Z s) Λ hΛ_pos.le
        ⟨hΦc.1.of_le (Nat.cast_le.2 (by omega)), fun l hl => hΦc.2 l (by omega)⟩
        (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZc))
      have hdiv_cm : CmLe P (m - 1) (fun p => divΦ (r.lam s) (r.Φ s) (p.1, p.2 + r.Z s p)) (C_divb * (Λ + 1) * Λ) :=
        cmLe_mono_C (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [abs_of_pos hlam]; linarith) hCdivb_pos.le) hΛ_pos.le) hdiv0
      exact hCmHm (N : ℝ) _ _ _ _ hN_pos (by positivity) hAw_nn (perX_divΦ_graph hΦp hZp) hdiv_cm hvs_m1
    have ht5 : HmLe N P (m - 1) (fun p => -(r.cr s p * dx (v s) p)) (C_m * M_cr * (|A_v| * wt s)) := by
      have hp := hMul hN hMcr hAw_nn hcr_hm hdxv_m1
      have hneg := SQG.Nonlinear.HmLe_smul (-1) hp
      rw [abs_neg, abs_one, one_mul] at hneg
      exact hmLe_congr_E' hN_pos hP (fun p _ => by ring) hneg
    have h12 := hmLe_add' hN_pos hP (by positivity) (by positivity) ht1 ht2
    have h34 := hmLe_add' hN_pos hP (by positivity) (by positivity) ht3 ht4
    have h1234 := hmLe_add' hN_pos hP (by positivity) (by positivity) h12 h34
    have hall_s := hmLe_add' hN_pos hP (by positivity) (by positivity) h1234 ht5
    refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun p hp => ?_) hall_s)
    · dsimp only [K_r]; nlinarith [hAw_nn]
    · dsimp only [lateRHS, linF]; rw [hprod_deriv s hs p hp]; ring

/-- **`LateRefTendsto` from converging `LateRef` data on `Icc se 0`** (`8 ≤ m`, `1 ≤ Λ`, `1 ≤ N`). -/
theorem lateRef_tendsto_of_data (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in d_min : ℝ, 0 < ε_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {se : ℝ} {wt : ℝ → ℝ} {rfn : ℕ → LateRef} {rf : LateRef} {M_cr : ℝ},
        1 ≤ N → se ≤ 0 → KindOK d_min rf.k → (∀ n, (rfn n).k = rf.k) → 0 ≤ M_cr →
        (∀ s ∈ Icc se 0, 0 ≤ wt s) → (∃ M_wt, ∀ s ∈ Icc se 0, wt s ≤ M_wt) →
        -- Uniform bounds + measurability on `rf` and `rfn n`:
        (∀ r : LateRef, (r = rf ∨ ∃ n, r = rfn n) →
          AEStronglyMeasurable r.lam (volume.restrict (Icc se 0)) ∧
          AEStronglyMeasurable r.Bhat (volume.restrict (Icc se 0)) ∧
          (∀ p ∈ (univ : Set ℝ) ×ˢ P.E, AEStronglyMeasurable (fun s => r.Z s p) (volume.restrict (Icc se 0)) ∧
            AEStronglyMeasurable (fun s => r.cr s p) (volume.restrict (Icc se 0))) ∧
          (∀ z : ℝ × ℝ, AEStronglyMeasurable (fun s => r.Φ s z) (volume.restrict (Icc se 0))) ∧
          ∀ s ∈ Icc se 0,
            Λ⁻¹ ≤ r.lam s ∧ r.lam s ≤ Λ ∧ |r.Bhat s| ≤ Λ ∧
            PerX N (r.Φ s) ∧ FieldCmLe (m + 2) (r.Φ s) Λ ∧
            PerX N (r.Z s) ∧ CmLe P (m + 2) (r.Z s) ε_in ∧
            PerX N (r.cr s) ∧ ContinuousOn (r.cr s) (univ ×ˢ P.E) ∧ HmLe N P (m - 1) (r.cr s) M_cr) →
        -- Uniform convergence on `Icc se 0`:
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc se 0,
          |(rfn n).lam s - rf.lam s| ≤ ε ∧ |(rfn n).Bhat s - rf.Bhat s| ≤ ε ∧
          FieldCmLe (m + 2) (fun p => (rfn n).Φ s p - rf.Φ s p) ε ∧
          CmLe P (m + 2) (fun p => (rfn n).Z s p - rf.Z s p) ε ∧
          HmLe N P (m - 1) (fun p => (rfn n).cr s p - rf.cr s p) ε) →
        LateRefTendsto ϱ N P m se wt rfn rf := by
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨ε_src, d_src, hεsrc_pos, hdsrc_pos, hSrcOne⟩ := lateRHS_src_of_data ϱ hP hm hΛ
  obtain ⟨M_AZ, ε_azb, d_azb, hMAZ_pos, hεazb_pos, hdazb_pos, hAZB⟩ := cmLe_lam_graphAZ_bound ϱ hP hm hΛ
  obtain ⟨ε_az, d_az, hεaz_pos, hdaz_pos, hAZC⟩ := cmLe_lam_graphAZ_diff ϱ hP hm hΛ
  obtain ⟨C_T, ε_T, d_T, hCT_pos, hεT_pos, hdT_pos, hDxT⟩ := dxT_hmLe_bound ϱ hP hm hΛ
  obtain ⟨ε_l, d_l, hεl_pos, hdl_pos, hLinC⟩ := linF_cont_Hm ϱ hP hm hΛ
  obtain ⟨C_divb, hCdivb_pos, hDivB⟩ := cmLe_divΦ hP (m - 1)
  obtain ⟨C_cm, hCcm_pos, hCmHm⟩ := cmLe_mul_hmLe hP (m - 1)
  obtain ⟨C_m, hCm_pos, hMul⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  obtain ⟨S_cm, hScm_def⟩ : ∃ x : ℝ, x = Λ ^ 2 := ⟨_, rfl⟩
  have hScm_pos : 0 < S_cm := by rw [hScm_def]; positivity
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x =
      min (min (min ε_src ε_azb) (min ε_az ε_T)) (min ε_l (min (stripExtSmallEps hP / S_cm) 1)) := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by
    rw [hεin_def]
    exact lt_min (lt_min (lt_min hεsrc_pos hεazb_pos) (lt_min hεaz_pos hεT_pos))
      (lt_min hεl_pos (lt_min (div_pos (stripExtSmallEps_pos hP) hScm_pos) zero_lt_one))
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max (max (max d_src d_azb) (max d_az d_T)) (max d_l (4 * (P.hi + 1))) := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by
    rw [hdmin_def]; exact lt_of_lt_of_le hdsrc_pos (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  refine ⟨ε_in, d_min, hεin_pos, hdmin_pos, ?_⟩
  intro N se wt rfn rf M_cr hN hse hk hrfn_k hMcr hwt_nn ⟨M_wt, hwt_le⟩ hall hconv v hv_src hv_cont
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hεin_src : ε_in ≤ ε_src := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεin_azb : ε_in ≤ ε_azb := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεin_az : ε_in ≤ ε_az := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεin_T : ε_in ≤ ε_T := by rw [hεin_def]; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hεin_l : ε_in ≤ ε_l := by rw [hεin_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hεin_ext : S_cm * ε_in ≤ stripExtSmallEps hP := by
    have h1 : ε_in ≤ stripExtSmallEps hP / S_cm := by rw [hεin_def]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ hScm_pos).1 h1; linarith
  have hεin_1 : ε_in ≤ 1 := by rw [hεin_def]; exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hk_src : KindOK d_src rf.k := by
    cases h : rf.k with | none => trivial | some d => rw [h] at hk; exact (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_azb : KindOK d_azb rf.k := by
    cases h : rf.k with | none => trivial | some d => rw [h] at hk; exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_az : KindOK d_az rf.k := by
    cases h : rf.k with | none => trivial | some d => rw [h] at hk; exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_T : KindOK d_T rf.k := by
    cases h : rf.k with | none => trivial | some d => rw [h] at hk; exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_l : KindOK d_l rf.k := by
    cases h : rf.k with | none => trivial | some d => rw [h] at hk; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_4 : KindOK (4 * (P.hi + 1)) rf.k := by
    cases h : rf.k with | none => trivial | some d => rw [h] at hk; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (by rw [← hdmin_def]; exact hk)
  obtain ⟨A_v, hAv_bd⟩ := hv_src.bdd
  let B_v : ℝ := |A_v| * max M_wt 0
  have hBv_nn : 0 ≤ B_v := mul_nonneg (abs_nonneg _) (le_max_right _ _)
  have hv_gr : ∀ s ∈ Icc se 0, HmGraph N P m (v s) B_v := fun s hs => by
    have hhm0 : HmLe N P m (v s) (|A_v| * wt s) := by
      have h := hmLe_abs (hAv_bd s hs); rwa [abs_mul, abs_of_nonneg (hwt_nn s hs)] at h
    have hhm : HmLe N P m (v s) B_v :=
      hmLe_mono_C' hP (mul_nonneg (abs_nonneg _) (hwt_nn s hs))
        (mul_le_mul_of_nonneg_left ((hwt_le s hs).trans (le_max_left _ _)) (abs_nonneg _)) hhm0
    have hrep_eq : ∀ p ∈ (univ : Set ℝ) ×ˢ P.E, sobolevRep N P (v s) p = v s p := fun p hp =>
      sobolevRep_eq_of_continuousOn hN hP hBv_nn (hv_src.per s hs) (hv_src.cont s hs)
        (Nonlinear.HmLe_mono_m (by omega : 2 ≤ m) hhm) hp
    exact ⟨hv_src.per s hs, (sobolevRep_contDiffOn_one hN (by omega : 3 ≤ m) hP hBv_nn hhm).congr (fun p hp => (hrep_eq p hp).symm), hhm⟩
  constructor
  · intro n
    have hsrc_r : ∀ r : LateRef, (r = rf ∨ ∃ k, r = rfn k) →
        Src N P (m - 1) (Icc se 0) wt (fun s p => lateRHS ϱ P r (fun _ _ => 0) s (v s) p) := fun r hr => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := hall r hr
      have hrk : KindOK d_src r.k := by rcases hr with rfl | ⟨k, rfl⟩; exact hk_src; rw [hrfn_k k]; exact hk_src
      exact hSrcOne hN hse hrk hMcr hwt_nn ⟨M_wt, hwt_le⟩ h1 h2 h3 h4
        (fun s hs => ⟨(h5 s hs).1, (h5 s hs).2.1, (h5 s hs).2.2.1, (h5 s hs).2.2.2.1, (h5 s hs).2.2.2.2.1,
          (h5 s hs).2.2.2.2.2.1, cmLe_mono_C hεin_src (h5 s hs).2.2.2.2.2.2.1, (h5 s hs).2.2.2.2.2.2.2.1,
          (h5 s hs).2.2.2.2.2.2.2.2.1, (h5 s hs).2.2.2.2.2.2.2.2.2⟩) hv_src hv_cont
    have h1 := hsrc_r (rfn n) (Or.inr ⟨n, rfl⟩)
    have h2 := hsrc_r rf (Or.inl rfl)
    refine ⟨fun s hs p => congrArg₂ Sub.sub (h1.per s hs p) (h2.per s hs p),
      fun s hs => (h1.cont s hs).sub (h2.cont s hs),
      fun p hp => (h1.meas p hp).sub (h2.meas p hp), ?_⟩
    obtain ⟨A1, hA1⟩ := h1.bdd
    obtain ⟨A2, hA2⟩ := h2.bdd
    refine ⟨|A1| + |A2|, fun s hs => ?_⟩
    have h1s : HmLe N P (m - 1) (fun p => lateRHS ϱ P (rfn n) (fun _ _ => 0) s (v s) p) (|A1| * wt s) := by
      have h := hmLe_abs (hA1 s hs); rwa [abs_mul, abs_of_nonneg (hwt_nn s hs)] at h
    have h2s : HmLe N P (m - 1) (fun p => lateRHS ϱ P rf (fun _ _ => 0) s (v s) p) (|A2| * wt s) := by
      have h := hmLe_abs (hA2 s hs); rwa [abs_mul, abs_of_nonneg (hwt_nn s hs)] at h
    have h1nn := mul_nonneg (abs_nonneg A1) (hwt_nn s hs)
    have h2nn := mul_nonneg (abs_nonneg A2) (hwt_nn s hs)
    exact hmLe_mono_C' hP (add_nonneg h1nn h2nn) (by ring_nf; exact le_rfl)
      (hmLe_sub' hN_pos hP h1nn h2nn h1s h2s)
  · -- Uniform `HmLe N P (m - 1)` convergence on `Icc se 0` via compact finite cover!
    intro ε hε
    let M_lip : ℝ := 2 * C_cm * M_AZ + 2 * C_T + 2 * C_cm * (C_divb * (Λ + 1) * Λ) + 1
    have hMlip_pos : 0 < M_lip := by positivity
    let ζ : ℝ := ε / (4 * M_lip)
    have hζ_pos : 0 < ζ := by positivity
    have hMζ : (2 * C_cm * M_AZ + 2 * C_T + 2 * C_cm * (C_divb * (Λ + 1) * Λ)) * ζ ≤ ε / 4 := by
      dsimp only [ζ, M_lip]
      have h1 : (2 * C_cm * M_AZ + 2 * C_T + 2 * C_cm * (C_divb * (Λ + 1) * Λ)) /
          (2 * C_cm * M_AZ + 2 * C_T + 2 * C_cm * (C_divb * (Λ + 1) * Λ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      calc (2 * C_cm * M_AZ + 2 * C_T + 2 * C_cm * (C_divb * (Λ + 1) * Λ)) * (ε / (4 * _))
          = ((2 * C_cm * M_AZ + 2 * C_T + 2 * C_cm * (C_divb * (Λ + 1) * Λ)) / _) * (ε / 4) := by field_simp
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ε / 4 := one_mul _
    have hball : ∀ s₀ : Icc se 0, ∃ δ > 0, ∀ s ∈ Icc se 0, |s - s₀.1| < δ →
        HmLe N P (m - 1) (fun p => v s p - v s₀.1 p) ζ := fun s₀ => hv_cont s₀.1 s₀.2 ζ hζ_pos
    choose δ_c hδc_pos hδc_spec using hball
    obtain ⟨F, hF_cov⟩ := (isCompact_Icc (a := se) (b := 0)).elim_finite_subcover
      (fun s₀ : Icc se 0 => Metric.ball s₀.1 (δ_c s₀))
      (fun _ => Metric.isOpen_ball) (fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, Metric.mem_ball_self (hδc_pos ⟨s, hs⟩)⟩)
    have hn_fix : ∀ s₀ : Icc se 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s ∈ Icc se 0,
        HmLe N P (m - 1) (fun p =>
          linF ϱ (rfn n).k P ((rfn n).lam s) ((rfn n).Bhat s) ((rfn n).Φ s) ((rfn n).Z s) (v s₀.1) p -
          linF ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) (v s₀.1) p) (ε / 4) := fun s₀ => by
      obtain ⟨δ_l, hδl_pos, hL_d⟩ := hLinC hN hk_l hBv_nn (hv_gr s₀.1 s₀.2) (show 0 < ε / 4 by positivity)
      obtain ⟨n₀, hn₀⟩ := hconv δ_l hδl_pos
      refine ⟨n₀, fun n hn s hs => ?_⟩
      obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc, _, _, _⟩ := (hall rf (Or.inl rfl)).2.2.2.2 s hs
      obtain ⟨hlon, hhin, hBhn, hΦpn, hΦcn, hZpn, hZcn, _, _, _⟩ := (hall (rfn n) (Or.inr ⟨n, rfl⟩)).2.2.2.2 s hs
      obtain ⟨hld, hBhd, hΦd, hZd, _⟩ := hn₀ n hn s hs
      rw [hrfn_k n]
      exact hL_d hlon hhin hlo hhi hBhn hBh hΦpn hΦp hΦcn hΦc hZpn hZp
        (cmLe_mono_C hεin_l hZcn) (cmLe_mono_C hεin_l hZc) hld hBhd hΦd hZd
    choose n_of hn_spec using hn_fix
    obtain ⟨δ_az, hδaz_pos, hAZ_d⟩ := hAZC hN1 hk_az (show 0 < ε / (4 * C_cm * (2 * B_v + 1)) by positivity)
    obtain ⟨n_az, hn_az⟩ := hconv (min δ_az (ε / (4 * C_m * (B_v + 1)))) (lt_min hδaz_pos (by positivity))
    refine ⟨max (F.sup n_of) n_az, fun n hn s hs => ?_⟩
    have hs_mem := hF_cov hs
    simp only [mem_iUnion] at hs_mem
    obtain ⟨s₀, hs₀F, hball_s⟩ := hs_mem
    have hdist : |s - s₀.1| < δ_c s₀ := by simpa only [Metric.mem_ball, Real.dist_eq] using hball_s
    have hv_diff_m1 : HmLe N P (m - 1) (fun p => v s p - v s₀.1 p) ζ := hδc_spec s₀ s hs hdist
    have hv_diff_gr : HmGraph N P m (fun p => v s p - v s₀.1 p) (2 * B_v) :=
      ⟨fun p => by rw [(hv_gr s hs).per p, (hv_gr s₀.1 s₀.2).per p],
       (hv_gr s hs).c1.sub (hv_gr s₀.1 s₀.2).c1,
       hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_sub' hN_pos hP hBv_nn hBv_nn (hv_gr s hs).bound (hv_gr s₀.1 s₀.2).bound)⟩
    obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc, _, _, _⟩ := (hall rf (Or.inl rfl)).2.2.2.2 s hs
    obtain ⟨hlon, hhin, hBhn, hΦpn, hΦcn, hZpn, hZcn, _, _, _⟩ := (hall (rfn n) (Or.inr ⟨n, rfl⟩)).2.2.2.2 s hs
    obtain ⟨hld, hBhd, hΦd, hZd, hcrd⟩ := hn_az n ((le_max_right _ _).trans hn) s hs
    have hA := hn_spec s₀ n (((Finset.le_sup hs₀F).trans (le_max_left _ _)).trans hn) s hs
    have hB : HmLe N P (m - 1) (fun p =>
        -(((rfn n).lam s * graphAZ ϱ (rfn n).k P ((rfn n).lam s) ((rfn n).Bhat s) ((rfn n).Φ s) ((rfn n).Z s) p -
          rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p) *
          dx (fun q => v s q - v s₀.1 q) p)) (ε / 4) := by
      have hd1 : min δ_az (ε / (4 * C_m * (B_v + 1))) ≤ δ_az := min_le_left _ _
      have haz := hAZ_d hlon hhin hlo hhi hBhn hBh hZpn hZp
        (cmLe_mono_C hεin_az hZcn) (cmLe_mono_C hεin_az hZc) hΦcn hΦc
        (hld.trans hd1) (hBhd.trans hd1) (cmLe_mono_C hd1 hZd)
        ⟨hΦd.1, fun r hr z => (hΦd.2 r hr z).trans hd1⟩
      have haz_per : PerX N (fun p =>
          (rfn n).lam s * graphAZ ϱ rf.k P ((rfn n).lam s) ((rfn n).Bhat s) ((rfn n).Φ s) ((rfn n).Z s) p -
          rf.lam s * graphAZ ϱ rf.k P (rf.lam s) (rf.Bhat s) (rf.Φ s) (rf.Z s) p) := fun p => by
        dsimp only
        rw [perX_graphAZ_of_perX ϱ rf.k P hΦpn hZpn p, perX_graphAZ_of_perX ϱ rf.k P hΦp hZp p]
      rw [hrfn_k n]
      have hdx_d : HmLe N P (m - 1) (dx (fun q => v s q - v s₀.1 q)) (2 * B_v + 1) :=
        hmLe_mono_C' hP (by positivity) (by linarith)
          (hmLe_dx hP hN_pos (by omega : 1 ≤ m) hv_diff_gr.per hv_diff_gr.c1 hv_diff_gr.bound)
      have hp := hCmHm (N : ℝ) _ _ _ _ hN_pos (by positivity) (by positivity) haz_per haz hdx_d
      have hneg := SQG.Nonlinear.HmLe_smul (-1) hp
      rw [abs_neg, abs_one, one_mul] at hneg
      refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun p _ => by ring) hneg)
      have heq : C_cm * (ε / (4 * C_cm * (2 * B_v + 1))) * (2 * B_v + 1) = ε / 4 := by
        field_simp [hCcm_pos.ne', (show (0 : ℝ) < 2 * B_v + 1 by positivity).ne']
      linarith
    have hC : HmLe N P (m - 1) (fun p => -(((rfn n).cr s p - rf.cr s p) * dx (v s) p)) (ε / 4) := by
      have hdx_v : HmLe N P (m - 1) (dx (v s)) (B_v + 1) :=
        hmLe_mono_C' hP hBv_nn (by linarith) (hmLe_dx hP hN_pos (by omega : 1 ≤ m) (hv_gr s hs).per (hv_gr s hs).c1 (hv_gr s hs).bound)
      have hcrd' := hmLe_mono_C' hP (by positivity) (min_le_right _ _) hcrd
      have hp := hMul hN (by positivity) (by positivity) hcrd' hdx_v
      have hneg := SQG.Nonlinear.HmLe_smul (-1) hp
      rw [abs_neg, abs_one, one_mul] at hneg
      refine hmLe_mono_C' hP (by positivity) ?_ (hmLe_congr_E' hN_pos hP (fun p _ => by ring) hneg)
      have heq : C_m * (ε / (4 * C_m * (B_v + 1))) * (B_v + 1) = ε / 4 := by
        field_simp [hCm_pos.ne', (show (0 : ℝ) < B_v + 1 by positivity).ne']
      linarith
    have hD_one : ∀ (r : LateRef) (hr : r = rf ∨ r = rfn n),
        HmLe N P (m - 1) (fun p =>
          -(dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) p * (v s p - v s₀.1 p)) +
          r.lam s * dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * (v s q - v s₀.1 q)) p +
          divΦ (r.lam s) (r.Φ s) (p.1, p.2 + r.Z s p) * (v s p - v s₀.1 p))
          ((C_cm * M_AZ + C_T + C_cm * (C_divb * (Λ + 1) * Λ)) * ζ) := fun r hr => by
      have hrk : r.k = rf.k := by rcases hr with rfl | rfl; exact rfl; exact hrfn_k n
      have hrm : r = rf ∨ ∃ k, r = rfn k := by rcases hr with rfl | rfl; exact Or.inl rfl; exact Or.inr ⟨n, rfl⟩
      obtain ⟨hlor, hhir, hBhr, hΦpr, hΦcr, hZpr, hZcr, _, _, _⟩ := (hall r hrm).2.2.2.2 s hs
      have hlamr : 0 < r.lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlor
      have hAZr : CmLe P m (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) M_AZ := by
        rw [hrk]; exact hAZB hN1 hk_azb hlor hhir hBhr hZpr (cmLe_mono_C hεin_azb hZcr) hΦcr
      have hAZr_per : PerX N (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) :=
        fun q => by dsimp only; congr 1; exact perX_graphAZ_of_perX ϱ r.k P hΦpr hZpr q
      have h1 : HmLe N P (m - 1) (fun p => -(dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) p *
          (v s p - v s₀.1 p))) (C_cm * M_AZ * ζ) := by
        have hp := hCmHm (N : ℝ) _ _ _ _ hN_pos hMAZ_pos.le hζ_pos.le (perX_dx_of_perX hAZr_per)
          (cmLe_dx hP (cmLe_mono_order (by omega : m - 1 + 1 ≤ m) hAZr)) hv_diff_m1
        have hneg := SQG.Nonlinear.HmLe_smul (-1) hp
        rw [abs_neg, abs_one, one_mul] at hneg
        exact hmLe_congr_E' hN_pos hP (fun p _ => by ring) hneg
      have h2 : HmLe N P (m - 1) (fun p => r.lam s * dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * (v s q - v s₀.1 q)) p)
          (C_T * ζ) := by
        rw [hrk]; exact hDxT hN hk_T hlor hhir hZpr (cmLe_mono_C hεin_T hZcr) (by positivity) hζ_pos.le hv_diff_gr hv_diff_m1
      have h3 : HmLe N P (m - 1) (fun p => divΦ (r.lam s) (r.Φ s) (p.1, p.2 + r.Z s p) * (v s p - v s₀.1 p))
          (C_cm * (C_divb * (Λ + 1) * Λ) * ζ) := by
        have hdiv0 := hDivB (r.lam s) (r.Φ s) (r.Z s) Λ hΛ_pos.le
          ⟨hΦcr.1.of_le (Nat.cast_le.2 (by omega)), fun l hl => hΦcr.2 l (by omega)⟩
          (cmLe_mono_C hεin_1 (cmLe_mono_order (by omega : m - 1 ≤ m + 2) hZcr))
        have hdiv_cm : CmLe P (m - 1) (fun p => divΦ (r.lam s) (r.Φ s) (p.1, p.2 + r.Z s p)) (C_divb * (Λ + 1) * Λ) :=
          cmLe_mono_C (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [abs_of_pos hlamr]; linarith) hCdivb_pos.le) hΛ_pos.le) hdiv0
        exact hCmHm (N : ℝ) _ _ _ _ hN_pos (by positivity) hζ_pos.le (perX_divΦ_graph hΦpr hZpr) hdiv_cm hv_diff_m1
      exact hmLe_mono_C' hP (by positivity) (by ring_nf; exact le_rfl)
        (hmLe_add' hN_pos hP (by positivity) (by positivity) (hmLe_add' hN_pos hP (by positivity) (by positivity) h1 h2) h3)
    have hD : HmLe N P (m - 1) _ (ε / 4) :=
      hmLe_mono_C' hP (by positivity) (by linarith [hMζ])
        (hmLe_sub' hN_pos hP (by positivity) (by positivity) (hD_one (rfn n) (Or.inr rfl)) (hD_one rf (Or.inl rfl)))
    have hAB := hmLe_add' hN_pos hP (by positivity) (by positivity) hA hB
    have hCD := hmLe_add' hN_pos hP (by positivity) (by positivity) hC hD
    have hall_sum := hmLe_add' hN_pos hP (by positivity) (by positivity) hAB hCD
    refine hmLe_mono_C' hP (by positivity) (by linarith) (hmLe_congr_E' hN_pos hP (fun p hp => ?_) hall_sum)
    have hlin_dec : ∀ (r : LateRef) (hr : r = rf ∨ r = rfn n),
        linF ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) (v s) p -
        linF ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) (v s₀.1) p =
        -(dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) p * (v s p - v s₀.1 p)) -
        (r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) p) * dx (fun q => v s q - v s₀.1 q) p +
        r.lam s * dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * (v s q - v s₀.1 q)) p +
        divΦ (r.lam s) (r.Φ s) (p.1, p.2 + r.Z s p) * (v s p - v s₀.1 p) := fun r hr => by
      have hrk : r.k = rf.k := by rcases hr with rfl | rfl; exact rfl; exact hrfn_k n
      have hrm : r = rf ∨ ∃ k, r = rfn k := by rcases hr with rfl | rfl; exact Or.inl rfl; exact Or.inr ⟨n, rfl⟩
      obtain ⟨hlor, hhir, hBhr, _, hΦcr, hZpr, hZcr, _, _, _⟩ := (hall r hrm).2.2.2.2 s hs
      have hlamr : 0 < r.lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlor
      have hAZr : CmLe P m (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) M_AZ := by
        rw [hrk]; exact hAZB hN1 hk_azb hlor hhir hBhr hZpr (cmLe_mono_C hεin_azb hZcr) hΦcr
      have hAZ_d : DifferentiableAt ℝ (fun x => graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) (x, p.2)) p.1 := by
        have hd1 := differentiableAt_x_of_contDiffOn1 (hAZr.1.of_le (by exact_mod_cast (by omega : 1 ≤ m))) hp
        simpa only [inv_mul_cancel_left₀ hlamr.ne'] using hd1.const_mul (r.lam s)⁻¹
      have hvs_d := differentiableAt_x_of_contDiffOn1 (hv_gr s hs).c1 hp
      have hvs0_d := differentiableAt_x_of_contDiffOn1 (hv_gr s₀.1 s₀.2).c1 hp
      have hZt2 : CmLe P 2 (fun q => r.Z s (r.lam s * q.1, q.2)) (stripExtSmallEps hP) := by
        have hsc := cmLe_scaleX hP (c := r.lam s) (cmLe_mono_order (by omega : 2 ≤ m + 2) hZcr)
        refine cmLe_mono_C ?_ hsc
        have hpow : (max 1 |r.lam s|) ^ 2 ≤ S_cm := by
          rw [abs_of_pos hlamr, hScm_def]; exact pow_le_pow_left₀ (by positivity) (max_le hΛ hhir) 2
        exact (mul_le_mul_of_nonneg_right hpow hεin_pos.le).trans hεin_ext
      have hpr := dxT_props_of_c1 ϱ hP hN_pos hlamr hZt2
      have hps_per : PerX N (fun q => P.p q.2 * v s q) := fun q => by dsimp only; rw [(hv_gr s hs).per q]
      have hps0_per : PerX N (fun q => P.p q.2 * v s₀.1 q) := fun q => by dsimp only; rw [(hv_gr s₀.1 s₀.2).per q]
      have hps_c1 : ContDiffOn ℝ 1 (fun q => P.p q.2 * v s q) (univ ×ˢ P.E) :=
        (((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul (hv_gr s hs).c1
      have hps0_c1 : ContDiffOn ℝ 1 (fun q => P.p q.2 * v s₀.1 q) (univ ×ˢ P.E) :=
        (((profile_p_smooth hP).comp contDiff_snd).of_le (by simp)).contDiffOn.mul (hv_gr s₀.1 s₀.2).c1
      have hdxT_sub : dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * (v s q - v s₀.1 q)) p =
          dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * v s q) p -
          dxT ϱ r.k (r.lam s) P (r.Z s) (fun q => P.p q.2 * v s₀.1 q) p := by
        have heq : (fun q => P.p q.2 * (v s q - v s₀.1 q)) = fun q => (P.p q.2 * v s q) + (-1) * (P.p q.2 * v s₀.1 q) :=
          funext fun q => by ring
        rw [heq, hpr.2 hps_per hps_c1 hps0_per hps0_c1 r.k (hrk ▸ hk_4) (-1) hp]; ring
      have hdx_lam : dx (fun q => r.lam s * graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) q) p =
          r.lam s * deriv (fun x => graphAZ ϱ r.k P (r.lam s) (r.Bhat s) (r.Φ s) (r.Z s) (x, p.2)) p.1 :=
        deriv_const_mul (r.lam s) hAZ_d
      have hdx_sub : dx (fun q => v s q - v s₀.1 q) p = dx (v s) p - dx (v s₀.1) p :=
        deriv_sub hvs_d hvs0_d
      dsimp only [linF]
      rw [deriv_fun_mul hAZ_d hvs_d, deriv_fun_mul hAZ_d hvs0_d, hdx_lam, hdx_sub, hdxT_sub]
      dsimp only [dx]; ring
    have hd1 := hlin_dec (rfn n) (Or.inr rfl)
    have hd2 := hlin_dec rf (Or.inl rfl)
    dsimp only [lateRHS]
    linarith

/-- Uniform `HmLe N P (m - 1)` convergence on compact `Icc a b` of `transportCoeff` and `quadQ`
along a fixed `H^m`-bounded, `H^{m-1}`-continuous curve `u` under uniformly converging data! -/
theorem transportCoeff_and_quadQ_unif_tendsto_Hm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} (hm : 8 ≤ m) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ε_in η_in d_min : ℝ, 0 < ε_in ∧ 0 < η_in ∧ 0 < d_min ∧
      ∀ {N : ℕ} {k : Option ℝ} {a b : ℝ}
        {lam Bhat : ℝ → ℝ} {lamn Bhatn : ℕ → ℝ → ℝ}
        {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Φn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ}
        {Z : ℝ → ℝ × ℝ → ℝ} {Zn : ℕ → ℝ → ℝ × ℝ → ℝ}
        {u : ℝ → ℝ × ℝ → ℝ},
        1 ≤ N → KindOK d_min k → a ≤ b →
        (∀ t ∈ Icc a b, HmGraph N P m (u t) η_in) → HmContOn N P (m - 1) (Icc a b) u →
        (∀ t ∈ Icc a b,
          Λ⁻¹ ≤ lam t ∧ lam t ≤ Λ ∧ |Bhat t| ≤ Λ ∧
          PerX N (Φ t) ∧ FieldCmLe (m + 2) (Φ t) Λ ∧
          PerX N (Z t) ∧ CmLe P (m + 2) (Z t) ε_in) →
        (∀ n, ∀ t ∈ Icc a b,
          Λ⁻¹ ≤ lamn n t ∧ lamn n t ≤ Λ ∧ |Bhatn n t| ≤ Λ ∧
          PerX N (Φn n t) ∧ FieldCmLe (m + 2) (Φn n t) Λ ∧
          PerX N (Zn n t) ∧ CmLe P (m + 2) (Zn n t) ε_in) →
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc a b,
          |lamn n t - lam t| ≤ ε ∧ |Bhatn n t - Bhat t| ≤ ε ∧
          FieldCmLe (m + 2) (fun p => Φn n t p - Φ t p) ε ∧
          CmLe P (m + 2) (fun p => Zn n t p - Z t p) ε) →
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc a b,
          HmLe N P (m - 1) (fun p =>
            transportCoeff ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
            transportCoeff ϱ k P (lam t) (Bhat t) (Φ t) (Z t) (u t) p) ε) ∧
        (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ t ∈ Icc a b,
          HmLe N P (m - 1) (fun p =>
            quadQ ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
            quadQ ϱ k P (lam t) (Bhat t) (Φ t) (Z t) (u t) p) ε) := by
  obtain ⟨ε_tc, η_tc, d_tc, hεtc_pos, hηtc_pos, hdtc_pos, hTCC⟩ := transportCoeff_cont_Hm ϱ hP hm hΛ
  obtain ⟨ε_q, η_q, d_q, hεq_pos, hηq_pos, hdq_pos, hQC⟩ := quadQ_cont_Hm ϱ hP hm hΛ
  obtain ⟨C_d, ε_d, d_d, hεd_pos, hQD⟩ := SQG.quadratic_differences ϱ P hP m hm Λ hΛ
  obtain ⟨ε_in, hεin_def⟩ : ∃ x : ℝ, x = min (min ε_tc ε_q) ε_d := ⟨_, rfl⟩
  have hεin_pos : 0 < ε_in := by rw [hεin_def]; exact lt_min (lt_min hεtc_pos hεq_pos) hεd_pos
  obtain ⟨η_in, hηin_def⟩ : ∃ x : ℝ, x = min (min η_tc η_q) ε_d := ⟨_, rfl⟩
  have hηin_pos : 0 < η_in := by rw [hηin_def]; exact lt_min (lt_min hηtc_pos hηq_pos) hεd_pos
  obtain ⟨d_min, hdmin_def⟩ : ∃ x : ℝ, x = max (max d_tc d_q) d_d := ⟨_, rfl⟩
  have hdmin_pos : 0 < d_min := by rw [hdmin_def]; exact lt_of_lt_of_le hdtc_pos ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨ε_in, η_in, d_min, hεin_pos, hηin_pos, hdmin_pos, ?_⟩
  intro N k a b lam Bhat lamn Bhatn Φ Φn Z Zn u hN hk hab hu_gr hu_cont hlim hseq hconv
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hεin_tc : ε_in ≤ ε_tc := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hεin_q : ε_in ≤ ε_q := by rw [hεin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hεin_d : ε_in ≤ ε_d := by rw [hεin_def]; exact min_le_right _ _
  have hηin_tc : η_in ≤ η_tc := by rw [hηin_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hηin_q : η_in ≤ η_q := by rw [hηin_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hηin_d : η_in ≤ ε_d := by rw [hηin_def]; exact min_le_right _ _
  have hk_tc : KindOK d_tc k := by cases k with | none => trivial | some d => exact ((le_max_left _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_q : KindOK d_q k := by cases k with | none => trivial | some d => exact ((le_max_right _ _).trans (le_max_left _ _)).trans (by rw [← hdmin_def]; exact hk)
  have hk_d : KindOK d_d k := by cases k with | none => trivial | some d => exact (le_max_right _ _).trans (by rw [← hdmin_def]; exact hk)
  constructor
  · refine compact_Icc_unif_tendsto_Hm hN_pos hP hab hu_cont
      (E := fun n t f p =>
        transportCoeff ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) f p -
        transportCoeff ϱ k P (lam t) (Bhat t) (Φ t) (Z t) f p)
      (M := 2 * |C_d|) (by positivity) ?_ ?_
    · intro t₀ ht₀ ε hε
      have hu0 : HmGraph N P m (u t₀) η_tc :=
        ⟨(hu_gr t₀ ht₀).per, (hu_gr t₀ ht₀).c1, hmLe_mono_C' hP hηin_pos.le hηin_tc (hu_gr t₀ ht₀).bound⟩
      obtain ⟨δ, hδ_pos, hTC⟩ := hTCC hN hk_tc hu0 hε
      obtain ⟨n₀, hn₀⟩ := hconv δ hδ_pos
      refine ⟨n₀, fun n hn t ht => ?_⟩
      obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc⟩ := hlim t ht
      obtain ⟨hlon, hhin, hBhn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n t ht
      obtain ⟨hld, hBhd, hΦd, hZd⟩ := hn₀ n hn t ht
      exact hTC hlon hhin hlo hhi hBhn hBh hΦpn hΦp hΦcn hΦc hZpn hZp
        (cmLe_mono_C hεin_tc hZcn) (cmLe_mono_C hεin_tc hZc) hld hBhd hΦd hZd
    · intro n t ht t₀ ht₀ ζ hζ hdiff
      obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc⟩ := hlim t ht
      obtain ⟨hlon, hhin, hBhn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n t ht
      have href1 : RefOK P m Λ ε_d N (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) :=
        ⟨hlon, hhin, hBhn, hΦcn, hΦpn, hZpn, cmLe_mono_C hεin_d hZcn⟩
      have href2 : RefOK P m Λ ε_d N (lam t) (Bhat t) (Φ t) (Z t) :=
        ⟨hlo, hhi, hBh, hΦc, hΦp, hZp, cmLe_mono_C hεin_d hZc⟩
      have h1 : HmLe N P (m - 1) (fun p =>
          transportCoeff ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
          transportCoeff ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t₀) p) (|C_d| * ζ) := by
        have h := hmLe_abs (hQD N (lamn n t) (Bhatn n t) k (Φn n t) (Zn n t) (u t) (u t₀) η_in ζ
          hN1 hk_d href1 hηin_pos.le hηin_d (hu_gr t ht) (hu_gr t₀ ht₀) hdiff).1
        rwa [abs_mul, abs_of_nonneg hζ] at h
      have h2 : HmLe N P (m - 1) (fun p =>
          transportCoeff ϱ k P (lam t) (Bhat t) (Φ t) (Z t) (u t) p -
          transportCoeff ϱ k P (lam t) (Bhat t) (Φ t) (Z t) (u t₀) p) (|C_d| * ζ) := by
        have h := hmLe_abs (hQD N (lam t) (Bhat t) k (Φ t) (Z t) (u t) (u t₀) η_in ζ
          hN1 hk_d href2 hηin_pos.le hηin_d (hu_gr t ht) (hu_gr t₀ ht₀) hdiff).1
        rwa [abs_mul, abs_of_nonneg hζ] at h
      exact hmLe_mono_C' hP (by positivity) (by linarith)
        (hmLe_congr_E' hN_pos hP (fun p _ => by ring) (hmLe_sub' hN_pos hP (by positivity) (by positivity) h1 h2))
  · refine compact_Icc_unif_tendsto_Hm hN_pos hP hab hu_cont
      (E := fun n t f p =>
        quadQ ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) f p -
        quadQ ϱ k P (lam t) (Bhat t) (Φ t) (Z t) f p)
      (M := 2 * |C_d| * η_in) (by positivity) ?_ ?_
    · intro t₀ ht₀ ε hε
      have hu0 : HmGraph N P m (u t₀) η_q :=
        ⟨(hu_gr t₀ ht₀).per, (hu_gr t₀ ht₀).c1, hmLe_mono_C' hP hηin_pos.le hηin_q (hu_gr t₀ ht₀).bound⟩
      obtain ⟨δ, hδ_pos, hQ⟩ := hQC hN hk_q hu0 hε
      obtain ⟨n₀, hn₀⟩ := hconv δ hδ_pos
      refine ⟨n₀, fun n hn t ht => ?_⟩
      obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc⟩ := hlim t ht
      obtain ⟨hlon, hhin, hBhn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n t ht
      obtain ⟨hld, hBhd, hΦd, hZd⟩ := hn₀ n hn t ht
      exact hQ hlon hhin hlo hhi hBhn hBh hΦpn hΦp hΦcn hΦc hZpn hZp
        (cmLe_mono_C hεin_q hZcn) (cmLe_mono_C hεin_q hZc) hld hBhd hΦd hZd
    · intro n t ht t₀ ht₀ ζ hζ hdiff
      obtain ⟨hlo, hhi, hBh, hΦp, hΦc, hZp, hZc⟩ := hlim t ht
      obtain ⟨hlon, hhin, hBhn, hΦpn, hΦcn, hZpn, hZcn⟩ := hseq n t ht
      have href1 : RefOK P m Λ ε_d N (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) :=
        ⟨hlon, hhin, hBhn, hΦcn, hΦpn, hZpn, cmLe_mono_C hεin_d hZcn⟩
      have href2 : RefOK P m Λ ε_d N (lam t) (Bhat t) (Φ t) (Z t) :=
        ⟨hlo, hhi, hBh, hΦc, hΦp, hZp, cmLe_mono_C hεin_d hZc⟩
      have h1 : HmLe N P (m - 1) (fun p =>
          quadQ ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t) p -
          quadQ ϱ k P (lamn n t) (Bhatn n t) (Φn n t) (Zn n t) (u t₀) p) (|C_d| * η_in * ζ) := by
        have h := hmLe_abs (hQD N (lamn n t) (Bhatn n t) k (Φn n t) (Zn n t) (u t) (u t₀) η_in ζ
          hN1 hk_d href1 hηin_pos.le hηin_d (hu_gr t ht) (hu_gr t₀ ht₀) hdiff).2
        rwa [abs_mul, abs_mul, abs_of_nonneg hηin_pos.le, abs_of_nonneg hζ] at h
      have h2 : HmLe N P (m - 1) (fun p =>
          quadQ ϱ k P (lam t) (Bhat t) (Φ t) (Z t) (u t) p -
          quadQ ϱ k P (lam t) (Bhat t) (Φ t) (Z t) (u t₀) p) (|C_d| * η_in * ζ) := by
        have h := hmLe_abs (hQD N (lam t) (Bhat t) k (Φ t) (Z t) (u t) (u t₀) η_in ζ
          hN1 hk_d href2 hηin_pos.le hηin_d (hu_gr t ht) (hu_gr t₀ ht₀) hdiff).2
        rwa [abs_mul, abs_mul, abs_of_nonneg hηin_pos.le, abs_of_nonneg hζ] at h
      exact hmLe_mono_C' hP (by positivity) (by ring_nf; exact le_rfl)
        (hmLe_congr_E' hN_pos hP (fun p _ => by ring) (hmLe_sub' hN_pos hP (by positivity) (by positivity) h1 h2))

end SQG.NonlinClose
