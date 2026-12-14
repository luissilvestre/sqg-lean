/-
Full all-frequency linear solver on `𝓘 = [s₀, s_e]` (`sqg.tex` Lemma 10.1 `l:earlyall`, lines
1896–1941, together with the family, fixed-`cf` two-perturbation difference identity l.2192,
reflection covariance, and sequential `UnifHmTendsto (m - 1)` continuity l.2204).

Imports ONLY `Sqg.Strip.Cyl.EarlyAllAux` so this module stays strictly upstream of
`Sqg/Strip/Terminal.lean` (allowing `Terminal.lean` to close `SQG.earlyall` directly and
`Cyl/EarlyAllFamily.lean` to export `SQG.Cyl.earlyall_family : EarlyAllFamilyType` by `rfl`).

All proofs here have ZERO local `sorry`s (transitively depending on `sorryAx` solely via
`SQG.earlylow` inside `EarlyAllAux.earlylow_sym`).
-/
import Sqg.Strip.Cyl.EarlyAllAux

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology ENNReal BigOperators Classical InnerProductSpace

noncomputable section

namespace SQG.Cyl

open SQG SQG.PassageAux

/-! ### Section 1: Raw Early Perturbations & Elementary Geometric-Series / Projection Bridges -/

/-- Exact upstream mirror of `SQG.EarlyPert` (`Terminal.lean`). -/
structure RawEarlyPert where
  csm : ℝ → ℝ × ℝ → ℝ
  cr : ℝ → ℝ × ℝ → ℝ
  R : ℝ → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ

/-- Exact upstream mirror of `SQG.EarlyPert.OK` (`Terminal.lean`). -/
structure RawEarlyPert.OK (pt : RawEarlyPert) (N : ℕ) (P : Profile) (m : ℕ) (I : Set ℝ) (ε : ℝ) :
    Prop where
  csm_bd : ∀ s ∈ I, PerX N (pt.csm s) ∧ CmLe P (m + 1) (pt.csm s) ε
  cr_bd : ∀ s ∈ I, HmGraph N P m (pt.cr s) ε
  R_lin : ∀ s ∈ I, ∀ (f g : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ), p.2 ∈ P.E →
    pt.R s (fun a => f a + t * g a) p = pt.R s f p + t * pt.R s g p
  R_bd : ∀ s ∈ I, ∀ i : ℕ, (i = m - 1 ∨ i = m) → ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), PerX N f →
    ContinuousOn f (univ ×ˢ P.E) → HmLe N P i f A →
    PerX N (pt.R s f) ∧ ContinuousOn (pt.R s f) (univ ×ˢ P.E) ∧ HmLe N P i (pt.R s f) (ε * A)
  meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
    AEStronglyMeasurable (fun s => pt.csm s p) (volume.restrict I) ∧
    AEStronglyMeasurable (fun s => pt.cr s p) (volume.restrict I) ∧
    ∀ f : ℝ × ℝ → ℝ, AEStronglyMeasurable (fun s => pt.R s f p) (volume.restrict I)

/-- Exact upstream mirror of `EarlyPertReflSymm` (`JoinFamily.lean`). -/
def RawEarlyPert.ReflSymm (N : ℕ) (P : Profile) (m : ℕ) (I : Set ℝ) (pt : RawEarlyPert) : Prop :=
  (∀ s ∈ I, ∀ p : ℝ × ℝ, pt.csm s (-p) = -pt.csm s p ∧ pt.cr s (-p) = -pt.cr s p) ∧
  (∀ s ∈ I, ∀ (f : ℝ × ℝ → ℝ) (A : ℝ), HmGraph N P (m - 1) f A →
    ∀ p : ℝ × ℝ, p.2 ∈ P.E → pt.R s (reflFnRaw f) p = reflFnRaw (pt.R s f) p)

/-- Exact upstream mirror of `EarlyPertTendsto` (`JoinFamily.lean`). -/
def RawEarlyPert.Tendsto (N : ℕ) (P : Profile) (m : ℕ) (se : ℝ) (s0n : ℕ → ℝ) (s0 : ℝ)
    (ptn : ℕ → RawEarlyPert) (pt : RawEarlyPert) : Prop :=
  (∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
    CmLe P (m - 1) (fun p => (ptn n).csm (timeI (s0n n) se τ) p - pt.csm (timeI s0 se τ) p) ε ∧
    HmLe N P (m - 1) (fun p => (ptn n).cr (timeI (s0n n) se τ) p - pt.cr (timeI s0 se τ) p) ε) ∧
  (∀ (g : ℝ → ℝ × ℝ → ℝ) (B : ℝ),
    (∀ τ ∈ Icc (0 : ℝ) 1, HmGraph N P m (g τ) B) →
    (∀ τ₁ ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - τ₁| < δ →
      HmLe N P (m - 1) (fun p => g τ p - g τ₁ p) ε) →
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ τ ∈ Icc (0 : ℝ) 1,
      HmLe N P (m - 1)
        (fun p => (ptn n).R (timeI (s0n n) se τ) (g τ) p - pt.R (timeI s0 se τ) (g τ) p) ε)

/-- Convert `RawEarlyPert.OK` (with `0 ≤ ε`) into `RawPertOK` with `R = 0` for `earlyHighSol`. -/
lemma RawEarlyPert.toRawPertOK {pt : RawEarlyPert} {N m : ℕ} {P : Profile}
    {I : Set ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hpt : pt.OK N P m I ε) :
    RawPertOK P.lo P.hi N m I ε pt.csm pt.cr (fun _ _ _ => 0) where
  ε_nn := hε
  csm_per := fun s hs => (hpt.csm_bd s hs).1
  csm_cd := fun s hs => (hpt.csm_bd s hs).2.1.of_le (by exact_mod_cast Nat.le_succ m)
  csm_bd := fun s hs k hk q hq => (hpt.csm_bd s hs).2.2 k (Nat.le_succ_of_le hk) q hq
  cr_per := fun s hs => (hpt.cr_bd s hs).per
  cr_cont := fun s hs => (hpt.cr_bd s hs).c1.continuousOn
  cr_hm := fun s hs => (hpt.cr_bd s hs).bound
  R_lin := fun _ _ _ _ _ _ _ => by ring
  R_bd := fun _ _ _ _ _ _ _ _ => ⟨fun _ => rfl, continuousOn_const, by
    refine ⟨integrable_zero _ _ _, ?_⟩
    unfold hmSqRaw
    have hz : ∀ i j, weakL2Raw (N : ℝ) P.lo P.hi i j (fun _ => (0 : ℝ)) = 0 := fun i j => by
      unfold weakL2Raw; simp
    simp [hz]⟩
  meas := fun q hq => ⟨(hpt.meas q hq).1, (hpt.meas q hq).2.1, fun _ => aestronglyMeasurable_const⟩

/-- `earlyHighSol` depends only on the high-frequency projection `projH N` of its forcing `F`. -/
lemma earlyHighSol_projH_forcing_eq (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N r : ℕ} (hN : 1 ≤ N) (hr : 3 ≤ r) {s₀ s_e : ℝ} (hs : s₀ ≤ s_e)
    {lam B : ℝ → ℝ} (hlam_cont : ContinuousOn lam (Icc s₀ s_e))
    (hB_cont : ContinuousOn B (Icc s₀ s_e)) (hlam_pos : ∀ s ∈ Icc s₀ s_e, 0 < lam s)
    {ε : ℝ} {csm cr : ℝ → ℝ × ℝ → ℝ}
    (hpt : RawPertOK S.P.lo S.P.hi N r (Icc s₀ s_e) ε csm cr (fun _ _ _ => 0))
    {F : ℝ → ℝ × ℝ → ℝ} {AF AH : ℝ} (hAF : 0 ≤ AF) (hAH : 0 ≤ AH)
    (hF_per : ∀ s ∈ Icc s₀ s_e, PerXRaw (N : ℝ) (F s))
    (hF_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (F s) AF)
    (hF_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc s₀ s_e)))
    (hFH_cont : ∀ s ∈ Icc s₀ s_e, ContinuousOn (projH N (F s)) (univ ×ˢ S.P.E))
    (hFH_hm : ∀ s ∈ Icc s₀ s_e, HmLeRaw (N : ℝ) S.P.lo S.P.hi r (projH N (F s)) AH)
    (hFH_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => projH N (F s) q) (volume.restrict (Icc s₀ s_e))) :
    earlyHighSol ϱ hS hN hr hs hlam_cont hB_cont hlam_pos hpt hAH hFH_cont hFH_hm hFH_meas =
    earlyHighSol ϱ hS hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hproj_eq : ∀ K τ, τ ∈ Icc s₀ s_e →
      galProj (lo := S.P.lo) (hi := S.P.hi) N K r (projH N (F τ)) =
      galProj (lo := S.P.lo) (hi := S.P.hi) N K r (F τ) := fun K τ hτ => by
    have hbas := projLH_basic hlo hlt hN (by omega : 2 ≤ r) hAF (hF_per τ hτ) (hF_cont τ hτ) (hF_hm τ hτ)
    have hlow := (projLH_freq_and_idem hS.strip hN (by omega : 2 ≤ r) hAF (hF_per τ hτ) (hF_cont τ hτ) (hF_hm τ hτ)).1
    have hmode_eq : ∀ n : {n : ℕ // n ∈ highFinset N K}, ∀ y ∈ S.P.E,
        cylModeC N (projH N (F τ)) n.1 y = cylModeC N (F τ) n.1 y ∧
        cylModeS N (projH N (F τ)) n.1 y = cylModeS N (F τ) n.1 y := fun n y hy => by
      have hn_hi : 3 * N < 2 * n.1 := (Finset.mem_filter.1 n.2).2
      have hln := hlow n.1 hn_hi y hy
      have hsplit : ∀ x : ℝ, projH N (F τ) (x, y) = F τ (x, y) - projL N (F τ) (x, y) := fun x => by
        linarith [hbas.2.2.2.2.2.2 (x, y) ⟨mem_univ _, hy⟩]
      have hcF : Continuous fun x => F τ (x, y) :=
        continuousOn_univ.1 ((hF_cont τ hτ).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      have hcL : Continuous fun x => projL N (F τ) (x, y) :=
        continuousOn_univ.1 (hbas.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      constructor
      · unfold cylModeC
        rw [intervalIntegral.integral_congr fun x _ => by rw [hsplit x],
          show (fun x => (F τ (x, y) - projL N (F τ) (x, y)) * cos ((n.1 : ℝ) * x / N)) =
            fun x => F τ (x, y) * cos ((n.1 : ℝ) * x / N) - projL N (F τ) (x, y) * cos ((n.1 : ℝ) * x / N) from funext fun _ => by ring,
          intervalIntegral.integral_sub
            ((show Continuous fun x => F τ (x, y) * cos ((n.1 : ℝ) * x / N) from hcF.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x => projL N (F τ) (x, y) * cos ((n.1 : ℝ) * x / N) from hcL.mul (by fun_prop)).intervalIntegrable _ _)]
        have hL0 : (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), projL N (F τ) (x, y) * cos ((n.1 : ℝ) * x / N) = 0 := hln.1
        rw [mul_sub, hL0, sub_zero]
      · unfold cylModeS
        rw [intervalIntegral.integral_congr fun x _ => by rw [hsplit x],
          show (fun x => (F τ (x, y) - projL N (F τ) (x, y)) * sin ((n.1 : ℝ) * x / N)) =
            fun x => F τ (x, y) * sin ((n.1 : ℝ) * x / N) - projL N (F τ) (x, y) * sin ((n.1 : ℝ) * x / N) from funext fun _ => by ring,
          intervalIntegral.integral_sub
            ((show Continuous fun x => F τ (x, y) * sin ((n.1 : ℝ) * x / N) from hcF.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x => projL N (F τ) (x, y) * sin ((n.1 : ℝ) * x / N) from hcL.mul (by fun_prop)).intervalIntegrable _ _)]
        have hL0 : (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), projL N (F τ) (x, y) * sin ((n.1 : ℝ) * x / N) = 0 := hln.2
        rw [mul_sub, hL0, sub_zero]
    ext n : 1
    apply Prod.ext
    · refine H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_
      rw [(galProj_derivRep_zero hlo hlt hN (by omega) hAH (hFH_cont τ hτ) (hFH_hm τ hτ) n hy).1,
          (galProj_derivRep_zero hlo hlt hN (by omega) hAF (hF_cont τ hτ) (hF_hm τ hτ) n hy).1,
          (hmode_eq n y hy).1]
    · refine H1D.eq_of_derivRep_zero_eq hlo hlt r fun y hy => ?_
      rw [(galProj_derivRep_zero hlo hlt hN (by omega) hAH (hFH_cont τ hτ) (hFH_hm τ hτ) n hy).2,
          (galProj_derivRep_zero hlo hlt hN (by omega) hAF (hF_cont τ hτ) (hF_hm τ hτ) n hy).2,
          (hmode_eq n y hy).2]
  funext s q; unfold earlyHighSol
  by_cases hs_m : s ∈ Icc s₀ s_e
  · simp only [hs_m, ↓reduceDIte]
    refine congrArg (limUnder atTop) (funext fun K => ?_)
    have hU : galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAH hFH_cont hFH_hm hFH_meas =
        galHighSolOf ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas := by
      refine galHighSolOf_unique ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAF hF_cont hF_hm hF_meas _
        (galHighSolOf_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _) (fun t => ?_)
      rw [galHighSolOf_eq ϱ hS K hN hr hs hlam_cont hB_cont hlam_pos hpt hAH hFH_cont hFH_hm hFH_meas t]
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      have hτI : τ ∈ Icc s₀ s_e := uIcc_subset_Icc (left_mem_Icc.2 hs) t.2 hτ
      rw [hproj_eq K τ hτI]
    rw [hU]
  · simp only [hs_m, ↓reduceDIte]

/-- **Geometric series in `H^r` (`r ≥ 2`)**: if `u k` are `PerX ∩ ContinuousOn` with
`HmLe N P r (u k) (B * ρ ^ k)` (`0 ≤ B`, `0 ≤ ρ < 1`), then `∑' k, u k` converges uniformly on
`univ ×ˢ P.E` to a `PerX ∩ ContinuousOn` function with `HmLe N P r ≤ (r + 1) * B / (1 - ρ)`! -/
theorem hmLeRaw_tsum_geom {P : Profile} (hP : P.IsStrip) {N r : ℕ} (hN : 1 ≤ N) (hr : 2 ≤ r)
    {u : ℕ → ℝ × ℝ → ℝ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hper : ∀ k, PerX N (u k)) (hcont : ∀ k, ContinuousOn (u k) (univ ×ˢ P.E))
    (hhm : ∀ k, HmLe N P r (u k) (B * ρ ^ k)) :
    (∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Summable (fun k => u k q)) ∧
    PerX N (fun q => ∑' k, u k q) ∧
    ContinuousOn (fun q => ∑' k, u k q) (univ ×ˢ P.E) ∧
    HmLe N P r (fun q => ∑' k, u k q) (((r + 1 : ℕ) : ℝ) * (B / (1 - ρ))) ∧
    (∀ K : ℕ, HmLe N P r (fun q => (∑' k, u k q) - ∑ k ∈ Finset.range K, u k q)
      (((r + 1 : ℕ) : ℝ) * (B * ρ ^ K / (1 - ρ)))) := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h1mρ : 0 < 1 - ρ := sub_pos.2 hρ1
  obtain ⟨C_0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  have hpt_bd : ∀ k, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |u k q| ≤ C_0 * B * ρ ^ k := fun k q hq => by
    have h1 := hC0 hN (mul_nonneg hB (pow_nonneg hρ0 k)) (hper k) (hcont k) (hmLeRaw_mono_order hr (hhm k)) q hq
    linarith
  have hgeom_sum : Summable (fun k : ℕ => C_0 * B * ρ ^ k) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left (C_0 * B)
  have hsumm : ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, Summable (fun k => u k q) := fun q hq =>
    Summable.of_norm_bounded hgeom_sum fun k => by rw [Real.norm_eq_abs]; exact hpt_bd k q hq
  -- Uniform convergence of partial sums `S K` to `∑' k, u k` on `univ ×ˢ P.E`:
  let S : ℕ → ℝ × ℝ → ℝ := fun K q => ∑ k ∈ Finset.range K, u k q
  have htail_pt : ∀ K, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E,
      |(∑' k, u k q) - S K q| ≤ C_0 * B * ρ ^ K / (1 - ρ) := fun K q hq => by
    have hts := (hsumm q hq).sum_add_tsum_nat_add K
    have hdiff : (∑' k, u k q) - S K q = ∑' k, u (k + K) q := by dsimp [S]; linarith
    rw [hdiff]
    have hsh : Summable (fun k : ℕ => C_0 * B * ρ ^ (k + K)) := hgeom_sum.comp_injective (add_left_injective K)
    have hnorm_sum : Summable (fun k : ℕ => ‖u (k + K) q‖) :=
      ((hsumm q hq).comp_injective (add_left_injective K)).norm
    have hle : ‖∑' k, u (k + K) q‖ ≤ ∑' k, C_0 * B * ρ ^ (k + K) :=
      (norm_tsum_le_tsum_norm hnorm_sum).trans
        (hnorm_sum.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hpt_bd (k + K) q hq) hsh)
    rw [Real.norm_eq_abs] at hle
    have heval : (∑' k : ℕ, C_0 * B * ρ ^ (k + K)) = C_0 * B * ρ ^ K / (1 - ρ) := by
      have hrew : (fun k : ℕ => C_0 * B * ρ ^ (k + K)) = fun k => (C_0 * B * ρ ^ K) * ρ ^ k :=
        funext fun k => by rw [pow_add]; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
    exact hle.trans_eq heval
  have hunif : ∀ ε > 0, ∃ K₀, ∀ K ≥ K₀, ∀ q ∈ (univ : Set ℝ) ×ˢ P.E, |S K q - ∑' k, u k q| < ε := fun ε hε => by
    have htend : Tendsto (fun K : ℕ => C_0 * B * ρ ^ K / (1 - ρ)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (C_0 * B)).div_const (1 - ρ)
      simpa only [mul_zero, zero_div] using this
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.1 htend) ε hε
    refine ⟨K₀, fun K hK q hq => ?_⟩
    rw [abs_sub_comm]
    refine (htail_pt K q hq).trans_lt ?_
    have h1 := hK₀ K hK; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1; exact h1
  have hS_cont : ∀ K, ContinuousOn (S K) (univ ×ˢ P.E) := fun K => by
    induction K with
    | zero => simpa [S] using continuousOn_const
    | succ K ih =>
      have : S (K + 1) = fun q => S K q + u K q := funext fun q => Finset.sum_range_succ _ K
      rw [this]; exact ih.add (hcont K)
  have htsum_cont : ContinuousOn (fun q => ∑' k, u k q) (univ ×ˢ P.E) := by
    intro q₀ hq₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨K, hK⟩ := hunif (ε / 3) (by positivity)
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 (hS_cont K q₀ hq₀) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun q hq hdist => ?_⟩
    rw [Real.dist_eq]
    have h1 := hK K le_rfl q hq
    have h2 := hK K le_rfl q₀ hq₀
    have h3 := hδc hq hdist; rw [Real.dist_eq] at h3
    calc |(∑' k, u k q) - ∑' k, u k q₀|
        = |((∑' k, u k q) - S K q) + (S K q - S K q₀) + (S K q₀ - ∑' k, u k q₀)| := by ring_nf
      _ ≤ |(∑' k, u k q) - S K q| + |S K q - S K q₀| + |S K q₀ - ∑' k, u k q₀| :=
          (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ < ε / 3 + ε / 3 + ε / 3 := by rw [abs_sub_comm (∑' k, u k q)]; linarith
      _ = ε := by ring
  have htsum_per : PerX N (fun q => ∑' k, u k q) := fun q => by
    change (∑' k, u k (q.1 + 2 * π * N, q.2)) = ∑' k, u k q
    exact tsum_congr fun k => hper k q
  -- Uniform `HmLe r` bound on partial sums `S K` via `weakL2Raw` triangle inequality!
  have hpartial_hm : ∀ (K₀ K : ℕ),
      HmLe N P r (fun q => ∑ k ∈ Finset.range K, u (K₀ + k) q) (((r + 1 : ℕ) : ℝ) * (B * ρ ^ K₀ / (1 - ρ))) := by
    intro K₀ K
    have hint_f : Integrable (fun q => ∑ k ∈ Finset.range K, u (K₀ + k) q) (cylMeas (N : ℝ) P.lo P.hi) := by
      induction K with
      | zero => simp
      | succ K ih =>
        simp_rw [Finset.sum_range_succ]; exact ih.add (hhm (K₀ + K)).1
    refine hmLeRaw_of_forall_weakL2Raw (by positivity) hint_f fun i j hij => ?_
    refine iSup_le fun ψ => ?_
    have hdxy_cont : Continuous (dxyRaw i j ψ.1) := (isCylTest_dxyRaw i j ψ.2.1).1.continuous
    have hmeq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (hdxy_cont.continuousOn (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi))
    have hdxy_m := hdxy_cont.aestronglyMeasurable (μ := cylMeas (N : ℝ) P.lo P.hi)
    have hmul_i : ∀ k, Integrable (fun q => u (K₀ + k) q * dxyRaw i j ψ.1 q) (cylMeas (N : ℝ) P.lo P.hi) := fun k => by
      refine ((hhm (K₀ + k)).1.norm.const_mul (max Mψ 0)).mono' ((hhm (K₀ + k)).1.aestronglyMeasurable.mul hdxy_m) ?_
      have hae_m : ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi)),
          ‖u (K₀ + k) q * dxyRaw i j ψ.1 q‖ ≤ max Mψ 0 * ‖u (K₀ + k) q‖ := by
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        rw [norm_mul, mul_comm (max Mψ 0)]
        exact mul_le_mul_of_nonneg_left ((hMψ q ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩).trans (le_max_left _ _)) (norm_nonneg _)
      have htr : ∀ (μ₁ μ₂ : Measure (ℝ × ℝ)), μ₁ = μ₂ →
          (∀ᵐ q ∂μ₂, ‖u (K₀ + k) q * dxyRaw i j ψ.1 q‖ ≤ max Mψ 0 * ‖u (K₀ + k) q‖) →
          (∀ᵐ q ∂μ₁, ‖u (K₀ + k) q * dxyRaw i j ψ.1 q‖ ≤ max Mψ 0 * ‖u (K₀ + k) q‖) := fun _ _ h he => h ▸ he
      exact htr _ _ hmeq hae_m
    have hsum_int : ∀ M : ℕ, (∫ q, (∑ k ∈ Finset.range M, u (K₀ + k) q) * dxyRaw i j ψ.1 q ∂(cylMeas (N : ℝ) P.lo P.hi)) =
        ∑ k ∈ Finset.range M, ∫ q, u (K₀ + k) q * dxyRaw i j ψ.1 q ∂(cylMeas (N : ℝ) P.lo P.hi) := fun M => by
      induction M with
      | zero => simp
      | succ M ih =>
        have hrew : (fun q => (∑ k ∈ Finset.range (M + 1), u (K₀ + k) q) * dxyRaw i j ψ.1 q) =
            fun q => (∑ k ∈ Finset.range M, u (K₀ + k) q) * dxyRaw i j ψ.1 q + u (K₀ + M) q * dxyRaw i j ψ.1 q :=
          funext fun q => by rw [Finset.sum_range_succ, add_mul]
        have hintM : Integrable (fun q => (∑ k ∈ Finset.range M, u (K₀ + k) q) * dxyRaw i j ψ.1 q) (cylMeas (N : ℝ) P.lo P.hi) := by
          have : (fun q => (∑ k ∈ Finset.range M, u (K₀ + k) q) * dxyRaw i j ψ.1 q) =
              fun q => ∑ k ∈ Finset.range M, u (K₀ + k) q * dxyRaw i j ψ.1 q := funext fun q => Finset.sum_mul _ _ _
          rw [this]
          have haux : ∀ L : ℕ, Integrable (fun q => ∑ k ∈ Finset.range L, u (K₀ + k) q * dxyRaw i j ψ.1 q) (cylMeas (N : ℝ) P.lo P.hi) := fun L => by
            induction L with
            | zero => simp
            | succ L' ih' => simp_rw [Finset.sum_range_succ]; exact ih'.add (hmul_i L')
          exact haux M
        rw [hrew, integral_add hintM (hmul_i M), ih, Finset.sum_range_succ]
    rw [hsum_int K]
    refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    have hterm_le : ∀ k : ℕ, |∫ q, u (K₀ + k) q * dxyRaw i j ψ.1 q ∂(cylMeas (N : ℝ) P.lo P.hi)| ≤ B * ρ ^ (K₀ + k) := fun k => by
      have hw_le : weakL2Raw (N : ℝ) P.lo P.hi i j (u (K₀ + k)) ≤ ENNReal.ofReal (B * ρ ^ (K₀ + k)) := by
        have hsq1 : weakL2Raw (N : ℝ) P.lo P.hi i j (u (K₀ + k)) ^ 2 ≤ hmSqRaw (N : ℝ) P.lo P.hi r r (u (K₀ + k)) := by
          unfold hmSqRaw
          have hj_mem : j ∈ Finset.range (min r (r - i) + 1) := Finset.mem_range.2 (by omega)
          have hi_mem : i ∈ Finset.range (r + 1) := Finset.mem_range.2 (by omega)
          exact (Finset.single_le_sum (f := fun j' => weakL2Raw (N : ℝ) P.lo P.hi i j' (u (K₀ + k)) ^ 2) (fun _ _ => bot_le) hj_mem).trans
            (Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.range (min r (r - i') + 1), weakL2Raw (N : ℝ) P.lo P.hi i' j' (u (K₀ + k)) ^ 2)
              (fun _ _ => bot_le) hi_mem)
        have hsq2 : weakL2Raw (N : ℝ) P.lo P.hi i j (u (K₀ + k)) ^ (2 : ℝ) ≤ ENNReal.ofReal (B * ρ ^ (K₀ + k)) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
            ← ENNReal.ofReal_pow (by positivity)]
          exact hsq1.trans (hhm (K₀ + k)).2
        exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 hsq2
      have hψ_le : ENNReal.ofReal |∫ q, u (K₀ + k) q * dxyRaw i j ψ.1 q ∂(cylMeas (N : ℝ) P.lo P.hi)| ≤
          ENNReal.ofReal (B * ρ ^ (K₀ + k)) :=
        (le_iSup (fun φ : {φ // IsCylTest (N : ℝ) P.lo P.hi φ ∧ ∫ q, φ q ^ 2 ∂(cylMeas (N : ℝ) P.lo P.hi) ≤ 1} =>
          ENNReal.ofReal |∫ q, u (K₀ + k) q * dxyRaw i j φ.1 q ∂(cylMeas (N : ℝ) P.lo P.hi)|) ψ).trans hw_le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hψ_le
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ k ∈ Finset.range K, |∫ q, u (K₀ + k) q * dxyRaw i j ψ.1 q ∂(cylMeas (N : ℝ) P.lo P.hi)|
        ≤ ∑ k ∈ Finset.range K, B * ρ ^ (K₀ + k) := Finset.sum_le_sum fun k _ => hterm_le k
      _ = B * ρ ^ K₀ * ∑ k ∈ Finset.range K, ρ ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
      _ ≤ B * ρ ^ K₀ * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left
          (((summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (Finset.range K) (fun _ _ => pow_nonneg hρ0 _)).trans_eq
            (tsum_geometric_of_lt_one hρ0 hρ1)) (by positivity)
      _ = B * ρ ^ K₀ / (1 - ρ) := by rw [div_eq_mul_inv]
  have htsum_hm : HmLe N P r (fun q => ∑' k, u k q) (((r + 1 : ℕ) : ℝ) * (B / (1 - ρ))) := by
    have h0 := fun K => hpartial_hm 0 K
    simp only [zero_add, pow_zero, mul_one] at h0
    exact hmLeRaw_of_tendsto_uniform hNpos hlo hlt (by positivity) (Cn := fun _ => _) tendsto_const_nhds
      htsum_cont h0 fun ε hε => let ⟨K₀, hK₀⟩ := hunif ε hε; ⟨K₀, fun K hK q hq => (hK₀ K hK q hq).le⟩
  have htail_hm : ∀ K : ℕ, HmLe N P r (fun q => (∑' k, u k q) - S K q) (((r + 1 : ℕ) : ℝ) * (B * ρ ^ K / (1 - ρ))) := fun K => by
    have hcont_t : ContinuousOn (fun q => (∑' k, u k q) - S K q) (univ ×ˢ P.E) := htsum_cont.sub (hS_cont K)
    refine hmLeRaw_of_tendsto_uniform hNpos hlo hlt (by positivity) (Cn := fun _ => _) tendsto_const_nhds
      hcont_t (fun M => hpartial_hm K M) fun ε hε => ?_
    obtain ⟨M₀, hM₀⟩ := hunif ε hε
    refine ⟨M₀, fun M hM q hq => ?_⟩
    have hsum_eq : (∑ k ∈ Finset.range M, u (K + k) q) - ((∑' k, u k q) - S K q) = S (K + M) q - ∑' k, u k q := by
      have hsplit : S (K + M) q = S K q + ∑ k ∈ Finset.range M, u (K + k) q := Finset.sum_range_add (fun k => u k q) K M
      linarith
    rw [hsum_eq]; exact (hM₀ (K + M) (hM.trans (Nat.le_add_left M K)) q hq).le
  exact ⟨hsumm, htsum_per, htsum_cont, htsum_hm, htail_hm⟩

/-- Uniform `HmLe 0` bound on `ranP (αn n) (βn n)` when `(αn, βn) → (α, β)` on `Ap`. -/
lemma ranP_hmLe0_unif {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lv : Level} {lamf : ℝ}
    {N : ℕ} {Ap : Finset ℕ} (hN : 1 ≤ N) (hLpos : 0 < lv.L) (hlamf_pos : 0 < lamf)
    (hAp : ApOK S lv lamf N Ap)
    {αn βn : ℕ → ℕ → ℝ} {α β : ℕ → ℝ}
    (htend : ∀ k ∈ Ap, Tendsto (fun n => αn n k) atTop (𝓝 (α k)) ∧ Tendsto (fun n => βn n k) atTop (𝓝 (β k))) :
    ∃ A₂ ≥ 0, (∀ n, HmLe N S.P 0 (ranP S lamf N Ap (αn n) (βn n)) A₂) ∧
      HmLe N S.P 0 (ranP S lamf N Ap α β) A₂ := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (by positivity)
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π * N))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (symE S.P.lo S.P.hi)) := isFiniteMeasure_symE hlo
  have : IsFiniteMeasure (cylMeas (N : ℝ) S.P.lo S.P.hi) := by unfold cylMeas; infer_instance
  -- Step 1: Uniform bound `M ≥ 0` on `|αn n k|, |βn n k|, |α k|, |β k|` for all `k ∈ Ap` and `n : ℕ`!
  have hcoeff_bdd : ∀ k ∈ Ap, ∃ M ≥ 0, (∀ n, |αn n k| ≤ M ∧ |βn n k| ≤ M) ∧ |α k| ≤ M ∧ |β k| ≤ M := fun k hk => by
    obtain ⟨n₁, hn₁⟩ := (Metric.tendsto_atTop.1 (htend k hk).1) 1 one_pos
    obtain ⟨n₂, hn₂⟩ := (Metric.tendsto_atTop.1 (htend k hk).2) 1 one_pos
    let n₀ := max n₁ n₂
    let M : ℝ := max (|α k| + 1) (max (|β k| + 1)
      ((Finset.range (n₀ + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ fun n => max |αn n k| |βn n k|))
    refine ⟨M, le_trans (by positivity) (le_max_left _ _), fun n => ?_, ?_, ?_⟩
    · by_cases hlt' : n ≤ n₀
      · have hm : max |αn n k| |βn n k| ≤ M :=
          (Finset.le_sup' (f := fun n => max |αn n k| |βn n k|) (Finset.mem_range.2 (Nat.lt_succ_of_le hlt'))).trans
            ((le_max_right _ _).trans (le_max_right _ _))
        exact ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
      · have hge : n₀ ≤ n := by omega
        have h1 := hn₁ n ((le_max_left _ _).trans hge); rw [Real.dist_eq] at h1
        have h2 := hn₂ n ((le_max_right _ _).trans hge); rw [Real.dist_eq] at h2
        have hMa : |α k| + 1 ≤ M := le_max_left _ _
        have hMb : |β k| + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
        exact ⟨by have := abs_sub_abs_le_abs_sub (αn n k) (α k); linarith,
          by have := abs_sub_abs_le_abs_sub (βn n k) (β k); linarith⟩
    · have hMa : |α k| + 1 ≤ M := le_max_left _ _; linarith
    · have hMb : |β k| + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _); linarith
  -- Step 2: Uniform `L²(cylMeas)` bound on `ranP a b` in terms of `max_{k∈Ap} (|a k|, |b k|)`!
  have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ S.P.Eplus := by
    change symE S.P.lo S.P.hi = _; rw [symE_eq_union hlo]; rfl
  have hcomp_abs : ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict S.P.Eplus) →
      MemLp (fun y : ℝ => g |y|) 2 (volume.restrict S.P.E) := fun g hg => by
    rw [hE_eq]
    have hneg_ml : MemLp (fun y : ℝ => g |y|) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' S.P.Eplus = Icc (-S.P.hi) (-S.P.lo) := by ext y; simp [Profile.Eplus]
      have hme : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
      have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) = volume.restrict S.P.Eplus := by
        rw [← hpre]; exact (hmp.restrict_preimage_emb hme S.P.Eplus).map_eq
      have hg' : MemLp g 2 (Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Icc (-S.P.hi) (-S.P.lo)))) := hmap.symm ▸ hg
      have h1 : MemLp (fun y : ℝ => g (-y)) 2 (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) :=
        (memLp_map_measure_iff hg'.aestronglyMeasurable continuous_neg.aemeasurable).1 hg'
      refine h1.ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [abs_of_neg (lt_of_le_of_lt hy.2 (neg_lt_zero.2 hlo))]
    have hpos_ml : MemLp (fun y : ℝ => g |y|) 2 (volume.restrict S.P.Eplus) := by
      refine hg.ae_eq ?_; filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)]
    have hsq : IntegrableOn (fun y : ℝ => (g |y|) ^ 2) (Icc (-S.P.hi) (-S.P.lo) ∪ S.P.Eplus) volume :=
      (show IntegrableOn _ _ _ from hneg_ml.integrable_sq).union hpos_ml.integrable_sq
    have hmeas : AEStronglyMeasurable (fun y : ℝ => g |y|) (volume.restrict (Icc (-S.P.hi) (-S.P.lo) ∪ S.P.Eplus)) :=
      AEStronglyMeasurable.mono_measure (AEStronglyMeasurable.add_measure hneg_ml.aestronglyMeasurable hpos_ml.aestronglyMeasurable)
        (Measure.restrict_union_le _ _)
    exact (memLp_two_iff_integrable_sq hmeas).2 hsq
  have hmode_L2 : ∀ k ∈ Ap, ∃ Ck ≥ 0, ∀ (a b : ℝ),
      MemLp (fun p : ℝ × ℝ =>
        (a * S.qOf (lamf * k / N) 0 |p.2| - b * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
        (b * S.qOf (lamf * k / N) 0 |p.2| + a * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N))
        2 (cylMeas (N : ℝ) S.P.lo S.P.hi) ∧
      (∫ p, ((a * S.qOf (lamf * k / N) 0 |p.2| - b * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
        (b * S.qOf (lamf * k / N) 0 |p.2| + a * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N)) ^ 2
        ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) ≤ Ck * (a ^ 2 + b ^ 2) := fun k hk => by
    have hsig_pos : 0 < S.sigma (lamf * k / N) 0 := lt_of_lt_of_le hh_pos (hAp k hk).2
    have hcrit : ∃ z q Pv, S.IsCritical (lamf * k / N) 0 z q Pv := by
      by_contra hno
      have hz0 : S.zOf (lamf * k / N) 0 = 0 := by unfold Shear.zOf; simp [hno]
      have hs0 : S.sigma (lamf * k / N) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
      linarith
    have hcr := S.isCritical_choice (lamf * k / N) 0 hcrit
    have hq_E := hcomp_abs _ hcr.q_L2
    have hp_E := hcomp_abs _ hcr.P_L2
    have hsign_m : Measurable (fun y : ℝ => Real.sign y) := by
      unfold Real.sign
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
    have hsp_E : MemLp (fun y : ℝ => Real.sign y * S.pOf (lamf * k / N) 0 |y|) 2 (volume.restrict S.P.E) :=
      hp_E.mono (hsign_m.aestronglyMeasurable.mul hp_E.aestronglyMeasurable) (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hs1 : |Real.sign y| ≤ 1 := by unfold Real.sign; split_ifs <;> norm_num
        exact (mul_le_mul_of_nonneg_right hs1 (abs_nonneg _)).trans_eq (one_mul _))
    have hlift : ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict S.P.E) →
        MemLp (fun p : ℝ × ℝ => g p.2) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := fun g hg => by
      have hsq : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (g p.2 ^ 2)) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
        (integrable_const (1 : ℝ)).mul_prod hg.integrable_sq
      have hm_snd : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.2) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
        hg.aestronglyMeasurable.comp_snd
      exact (memLp_two_iff_integrable_sq hm_snd).2 (by simpa only [one_mul] using hsq)
    have hq_cyl := hlift _ hq_E; have hsp_cyl := hlift _ hsp_E
    set Ck : ℝ := 4 * ((∫ p, S.qOf (lamf * k / N) 0 |p.2| ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) +
      ∫ p, (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|) ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi))
    refine ⟨Ck, mul_nonneg (by norm_num) (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)), fun a b => ?_⟩
    have hmul_trig : ∀ (g w : ℝ × ℝ → ℝ), MemLp g 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) →
        Continuous w → (∀ p, |w p| ≤ 1) → MemLp (fun p => g p * w p) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
      fun g w hg hw hwb => hg.mono (hg.aestronglyMeasurable.mul hw.aestronglyMeasurable) (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hwb p) (abs_nonneg _)).trans_eq (mul_one _))
    have hml : MemLp (fun p : ℝ × ℝ =>
        (a * S.qOf (lamf * k / N) 0 |p.2| - b * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
        (b * S.qOf (lamf * k / N) 0 |p.2| + a * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N))
        2 (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
      (hmul_trig _ (fun p => cos (k * p.1 / N)) ((hq_cyl.const_mul a).sub (hsp_cyl.const_mul b)) (by fun_prop) fun _ => abs_cos_le_one _).sub
      (hmul_trig _ (fun p => sin (k * p.1 / N)) ((hq_cyl.const_mul b).add (hsp_cyl.const_mul a)) (by fun_prop) fun _ => abs_sin_le_one _)
    refine ⟨hml, ?_⟩
    have hpt : ∀ p : ℝ × ℝ,
        ((a * S.qOf (lamf * k / N) 0 |p.2| - b * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
         (b * S.qOf (lamf * k / N) 0 |p.2| + a * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N)) ^ 2 ≤
        4 * (a ^ 2 + b ^ 2) * (S.qOf (lamf * k / N) 0 |p.2| ^ 2 + (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|) ^ 2) := fun p => by
      set qv := S.qOf (lamf * k / N) 0 |p.2|; set pv := Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|
      have hc2 : cos (k * p.1 / N) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (k * p.1 / N), sq_nonneg (sin (k * p.1 / N))]
      have hs2 : sin (k * p.1 / N) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (k * p.1 / N), sq_nonneg (cos (k * p.1 / N))]
      nlinarith [sq_nonneg ((a * qv - b * pv) * cos (k * p.1 / N) + (b * qv + a * pv) * sin (k * p.1 / N)),
        sq_nonneg (a * qv + b * pv), sq_nonneg (b * qv - a * pv),
        mul_nonneg (sq_nonneg (a * qv - b * pv)) (sub_nonneg.2 hc2),
        mul_nonneg (sq_nonneg (b * qv + a * pv)) (sub_nonneg.2 hs2)]
    have hdom : Integrable (fun p : ℝ × ℝ => 4 * (a ^ 2 + b ^ 2) *
        (S.qOf (lamf * k / N) 0 |p.2| ^ 2 + (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|) ^ 2)) (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
      (hq_cyl.integrable_sq.add hsp_cyl.integrable_sq).const_mul _
    calc (∫ p, _ ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi))
        ≤ ∫ p, 4 * (a ^ 2 + b ^ 2) * (S.qOf (lamf * k / N) 0 |p.2| ^ 2 + (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|) ^ 2) ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) :=
          integral_mono hml.integrable_sq hdom hpt
      _ = Ck * (a ^ 2 + b ^ 2) := by
          rw [integral_const_mul, integral_add hq_cyl.integrable_sq hsp_cyl.integrable_sq]; dsimp [Ck]; ring
  -- Combine over `k ∈ Ap`!
  let Mk : ℕ → ℝ := fun k => if hk : k ∈ Ap then (hcoeff_bdd k hk).choose else 0
  let Ck : ℕ → ℝ := fun k => if hk : k ∈ Ap then (hmode_L2 k hk).choose else 0
  set A₂ : ℝ := √((Ap.card : ℝ) * ∑ k ∈ Ap, Ck k * (Mk k ^ 2 + Mk k ^ 2))
  have hran_bd : ∀ a b : ℕ → ℝ, (∀ k ∈ Ap, |a k| ≤ Mk k ∧ |b k| ≤ Mk k) →
      HmLe N S.P 0 (ranP S lamf N Ap a b) A₂ := fun a b hab => by
    have hterm_ml : ∀ k ∈ Ap, MemLp (fun p : ℝ × ℝ =>
        (a k * S.qOf (lamf * k / N) 0 |p.2| - b k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
        (b k * S.qOf (lamf * k / N) 0 |p.2| + a k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N))
        2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := fun k hk => ((hmode_L2 k hk).choose_spec.2 (a k) (b k)).1
    have hml : MemLp (ranP S lamf N Ap a b) 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
      have haux : ∀ (U : Finset ℕ), (∀ k ∈ U, k ∈ Ap) →
          MemLp (fun p : ℝ × ℝ => ∑ k ∈ U,
            ((a k * S.qOf (lamf * k / N) 0 |p.2| - b k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
             (b k * S.qOf (lamf * k / N) 0 |p.2| + a k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N)))
            2 (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        intro U; induction U using Finset.induction_on with
        | empty => intro _; simp
        | insert x s hx ih =>
          intro hU; simp_rw [Finset.sum_insert hx]
          exact (hterm_ml x (hU x (Finset.mem_insert_self x s))).add (ih fun k hk => hU k (Finset.mem_insert_of_mem hk))
      exact haux Ap fun _ h => h
    have hint_sq : (∫ p, ranP S lamf N Ap a b p ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) ≤ A₂ ^ 2 := by
      have hpt : ∀ p : ℝ × ℝ, ranP S lamf N Ap a b p ^ 2 ≤ (Ap.card : ℝ) * ∑ k ∈ Ap,
          ((a k * S.qOf (lamf * k / N) 0 |p.2| - b k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
           (b k * S.qOf (lamf * k / N) 0 |p.2| + a k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N)) ^ 2 := fun p =>
        sq_sum_le_card_mul_sum_sq (s := Ap)
      have hdom : Integrable (fun p : ℝ × ℝ => (Ap.card : ℝ) * ∑ k ∈ Ap,
          ((a k * S.qOf (lamf * k / N) 0 |p.2| - b k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
           (b k * S.qOf (lamf * k / N) 0 |p.2| + a k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N)) ^ 2)
          (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        refine Integrable.const_mul ?_ _
        have haux : ∀ (U : Finset ℕ), (∀ k ∈ U, k ∈ Ap) →
            Integrable (fun p : ℝ × ℝ => ∑ k ∈ U,
              ((a k * S.qOf (lamf * k / N) 0 |p.2| - b k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
               (b k * S.qOf (lamf * k / N) 0 |p.2| + a k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N)) ^ 2)
              (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          intro U; induction U using Finset.induction_on with
          | empty => intro _; simp
          | insert x s hx ih =>
            intro hU; simp_rw [Finset.sum_insert hx]
            exact (hterm_ml x (hU x (Finset.mem_insert_self x s))).integrable_sq.add
              (ih fun k hk => hU k (Finset.mem_insert_of_mem hk))
        exact haux Ap fun _ h => h
      have hsum_int : ∀ (U : Finset ℕ), (∀ k ∈ U, k ∈ Ap) →
          (∫ p, ∑ k ∈ U,
            ((a k * S.qOf (lamf * k / N) 0 |p.2| - b k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
             (b k * S.qOf (lamf * k / N) 0 |p.2| + a k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N)) ^ 2
            ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
          ∑ k ∈ U, ∫ p,
            ((a k * S.qOf (lamf * k / N) 0 |p.2| - b k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
             (b k * S.qOf (lamf * k / N) 0 |p.2| + a k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N)) ^ 2
            ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        intro U; induction U using Finset.induction_on with
        | empty => intro _; simp
        | insert x s hx ih =>
          intro hU; simp_rw [Finset.sum_insert hx]
          have hs_i : Integrable (fun p : ℝ × ℝ => ∑ k ∈ s,
              ((a k * S.qOf (lamf * k / N) 0 |p.2| - b k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * cos (k * p.1 / N) -
               (b k * S.qOf (lamf * k / N) 0 |p.2| + a k * (Real.sign p.2 * S.pOf (lamf * k / N) 0 |p.2|)) * sin (k * p.1 / N)) ^ 2)
              (cylMeas (N : ℝ) S.P.lo S.P.hi) := by
            clear ih
            induction s using Finset.induction_on with
            | empty => simp
            | insert y t hy iht =>
              simp_rw [Finset.sum_insert hy]
              exact (hterm_ml y (hU y (Finset.mem_insert_of_mem (Finset.mem_insert_self y t)))).integrable_sq.add
                (iht (fun h => hx (Finset.mem_insert_of_mem h)) (fun k hk => hU k (by
                  rcases Finset.mem_insert.1 hk with rfl | h'
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h'))))
          rw [integral_add (hterm_ml x (hU x (Finset.mem_insert_self x s))).integrable_sq hs_i,
            ih fun k hk => hU k (Finset.mem_insert_of_mem hk)]
      have hnn_sum : 0 ≤ (Ap.card : ℝ) * ∑ k ∈ Ap, Ck k * (Mk k ^ 2 + Mk k ^ 2) :=
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k hk =>
          mul_nonneg (by dsimp [Ck]; simp only [hk, ↓reduceDIte]; exact (hmode_L2 k hk).choose_spec.1) (by positivity))
      rw [Real.sq_sqrt hnn_sum]
      calc (∫ p, ranP S lamf N Ap a b p ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi))
          ≤ ∫ p, (Ap.card : ℝ) * ∑ k ∈ Ap, _ ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := integral_mono hml.integrable_sq hdom hpt
        _ = (Ap.card : ℝ) * ∑ k ∈ Ap, ∫ p, _ ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
            rw [integral_const_mul, hsum_int Ap fun _ h => h]
        _ ≤ (Ap.card : ℝ) * ∑ k ∈ Ap, Ck k * (Mk k ^ 2 + Mk k ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (Nat.cast_nonneg _)
            have hCnn : 0 ≤ Ck k := by dsimp [Ck]; simp only [hk, ↓reduceDIte]; exact (hmode_L2 k hk).choose_spec.1
            have h1 := ((hmode_L2 k hk).choose_spec.2 (a k) (b k)).2
            have hCeq : (hmode_L2 k hk).choose = Ck k := by dsimp [Ck]; simp only [hk, ↓reduceDIte]
            rw [hCeq] at h1
            have ha2 : a k ^ 2 ≤ Mk k ^ 2 := by rw [← sq_abs (a k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hab k hk).1 2
            have hb2 : b k ^ 2 ≤ Mk k ^ 2 := by rw [← sq_abs (b k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hab k hk).2 2
            exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add ha2 hb2) hCnn)
    have hnorm_le : ‖hml.toLp (ranP S lamf N Ap a b)‖ ≤ A₂ := by
      have hsq : ‖hml.toLp (ranP S lamf N Ap a b)‖ ^ 2 ≤ A₂ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (∫ p, ⟪(hml.toLp (ranP S lamf N Ap a b)) p, (hml.toLp (ranP S lamf N Ap a b)) p⟫_ℝ ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
            ∫ p, ranP S lamf N Ap a b p ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          refine integral_congr_ae ?_
          filter_upwards [hml.coeFn_toLp] with p hp; simp [hp, sq]
        rw [heq]; exact hint_sq
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    refine ⟨hml.integrable one_le_two, ?_⟩
    change hmSqRaw (N : ℝ) S.P.lo S.P.hi 0 0 (ranP S lamf N Ap a b) ≤ ENNReal.ofReal (A₂ ^ 2)
    unfold hmSqRaw; simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, min_self]
    have hwl : weakL2Raw (N : ℝ) S.P.lo S.P.hi 0 0 (ranP S lamf N Ap a b) ≤ ENNReal.ofReal A₂ := by
      refine iSup_le fun ψ => ENNReal.ofReal_le_ofReal ?_
      have hψ_ml : MemLp ψ.1 2 (cylMeas (N : ℝ) S.P.lo S.P.hi) :=
        (memLp_two_iff_integrable_sq ψ.2.1.1.continuous.aestronglyMeasurable).2
          (by
            have hcomp : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) :=
              isCompact_Icc.prod (isCompact_symE hlo)
            have hsub : Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi ⊆ Icc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi :=
              prod_mono Ioc_subset_Icc_self subset_rfl
            have hmeq : cylMeas (N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE S.P.lo S.P.hi) := by
              rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
            have htr : ∀ (μ₁ μ₂ : Measure (ℝ × ℝ)), μ₁ = μ₂ → Integrable (fun x => ψ.1 x ^ 2) μ₂ →
                Integrable (fun x => ψ.1 x ^ 2) μ₁ := fun _ _ h hi => h ▸ hi
            exact htr _ _ hmeq (((ψ.2.1.1.continuous.pow 2).continuousOn.integrableOn_compact hcomp).mono_set hsub))
      have hinner := abs_real_inner_le_norm (hml.toLp (ranP S lamf N Ap a b)) (hψ_ml.toLp ψ.1)
      have hL : ⟪hml.toLp (ranP S lamf N Ap a b), hψ_ml.toLp ψ.1⟫_ℝ =
          ∫ p, ranP S lamf N Ap a b p * dxyRaw 0 0 ψ.1 p ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hml.coeFn_toLp, hψ_ml.coeFn_toLp] with p h1' h2'
        simp only [RCLike.inner_apply, conj_trivial, h1', h2', dxyRaw_zero_zero]; ring
      have hψ_le1 : ‖hψ_ml.toLp ψ.1‖ ≤ 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (∫ p, ⟪(hψ_ml.toLp ψ.1) p, (hψ_ml.toLp ψ.1) p⟫_ℝ ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
            ∫ p, ψ.1 p ^ 2 ∂(cylMeas (N : ℝ) S.P.lo S.P.hi) := by
          refine integral_congr_ae ?_
          filter_upwards [hψ_ml.coeFn_toLp] with p hp; simp [hp, sq]
        rw [heq]; exact (Real.sqrt_le_sqrt ψ.2.2).trans_eq Real.sqrt_one
      have hrew : (∫ p, ranP S lamf N Ap a b p * dxyRaw 0 0 ψ.1 p ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)) =
          ⟪hml.toLp (ranP S lamf N Ap a b), hψ_ml.toLp ψ.1⟫_ℝ := hL.symm
      change |∫ p, ranP S lamf N Ap a b p * dxyRaw 0 0 ψ.1 p ∂(cylMeas (N : ℝ) S.P.lo S.P.hi)| ≤ A₂
      rw [hrew]
      exact hinner.trans ((mul_le_mul hnorm_le hψ_le1 (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _))
    rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    gcongr
  exact ⟨A₂, Real.sqrt_nonneg _, fun n => hran_bd (αn n) (βn n) fun k hk => by
    dsimp [Mk]; simp only [hk, ↓reduceDIte]; exact (hcoeff_bdd k hk).choose_spec.2.1 n,
    hran_bd α β fun k hk => by dsimp [Mk]; simp only [hk, ↓reduceDIte]; exact (hcoeff_bdd k hk).choose_spec.2.2⟩

/-- Any `HighFreq` function has zero `ProjEq` onto `Ap` (since `apOK_low_freq` gives `2 * n ≤ 3 * N`). -/
lemma projEq_of_highFreq {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lv : Level} {lamf : ℝ}
    {N : ℕ} {Ap : Finset ℕ} (hN : 1 ≤ N) (hLpos : 0 < lv.L)
    (hlamf_lo : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf)
    (hAp : ApOK S lv lamf N Ap) {f : ℝ × ℝ → ℝ} (hf : HighFreq N S.P f) :
    ProjEq S lamf N Ap f (fun _ => 0) (fun _ => 0) := by
  intro n hn
  have hn1 : 1 ≤ n := (hAp n hn).1
  have hn2 : 2 * n ≤ 3 * N := apOK_low_freq hS hN hLpos hlamf_lo hAp n hn
  have hfc : ∀ y ∈ S.P.E, fcos N n f y = 0 := fun y hy => ((hf y hy).2 n hn1 hn2).1
  have hfs : ∀ y ∈ S.P.E, fsin N n f y = 0 := fun y hy => ((hf y hy).2 n hn1 hn2).2
  have hE_meas : MeasurableSet S.P.E := measurableSet_symE hS.strip.lo_pos
  have hP0 : ∀ w : ℝ → ℝ, (∀ y ∈ S.P.E, w y = 0) → S.pairP (S.pOf (lamf * n / N) 0) w = 0 := fun w hw => by
    unfold Shear.pairP
    rw [setIntegral_congr_fun hE_meas fun y hy => by rw [hw y hy, mul_zero], integral_zero]
  have hQ0 : ∀ w : ℝ → ℝ, (∀ y ∈ S.P.E, w y = 0) → S.pairQ (S.qOf (lamf * n / N) 0) w = 0 := fun w hw => by
    unfold Shear.pairQ
    rw [setIntegral_congr_fun hE_meas fun y hy => by rw [hw y hy, mul_zero], integral_zero]
  constructor
  · unfold Shear.growRe; rw [hP0 _ hfc, hQ0 _ hfs]; ring
  · unfold Shear.growIm; rw [hP0 _ hfs, hQ0 _ hfc]; ring

/-- Passing `LowFreq` through a uniformly convergent geometric series on `univ ×ˢ P.E`. -/
lemma lowFreq_tsum_geom {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {u : ℕ → ℝ × ℝ → ℝ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hper : ∀ k, PerX N (u k)) (hcont : ∀ k, ContinuousOn (u k) (univ ×ˢ P.E))
    (hhm : ∀ k, HmLe N P 2 (u k) (B * ρ ^ k)) (hlow : ∀ k, LowFreq N P (u k)) :
    LowFreq N P (fun q => ∑' k, u k q) := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨C_0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  have htsum := hmLeRaw_tsum_geom hP hN le_rfl hB hρ0 hρ1 hper hcont hhm
  intro n hn y hy
  have hpt_bd : ∀ k x, |u k (x, y)| ≤ C_0 * B * ρ ^ k := fun k x => by
    have := hC0 hN (mul_nonneg hB (pow_nonneg hρ0 k)) (hper k) (hcont k) (hhm k) (x, y) ⟨mem_univ _, hy⟩
    linarith
  have hgeom : Summable (fun k : ℕ => C_0 * B * ρ ^ k) := (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hcont_w : ∀ (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
      (∀ k, ∫ x in (0 : ℝ)..(2 * π * N), u k (x, y) * w x = 0) →
      (∫ x in (0 : ℝ)..(2 * π * N), (∑' k, u k (x, y)) * w x) = 0 := fun w hw hwb hzero => by
    have hsum_int : ∀ K : ℕ, (∫ x in (0 : ℝ)..(2 * π * N), (∑ k ∈ Finset.range K, u k (x, y)) * w x) = 0 := fun K => by
      induction K with
      | zero => simp
      | succ K ih =>
        have hrew : (fun x => (∑ k ∈ Finset.range (K + 1), u k (x, y)) * w x) =
            fun x => (∑ k ∈ Finset.range K, u k (x, y)) * w x + u K (x, y) * w x :=
          funext fun x => by rw [Finset.sum_range_succ, add_mul]
        have hS_c : Continuous fun x => (∑ k ∈ Finset.range K, u k (x, y)) * w x := by
          have hcK : ContinuousOn (fun q => ∑ k ∈ Finset.range K, u k q) (univ ×ˢ P.E) := by
            clear ih hrew
            induction K with
            | zero => simpa using continuousOn_const
            | succ K' ih' =>
              have : (fun q => ∑ k ∈ Finset.range (K' + 1), u k q) = fun q => (∑ k ∈ Finset.range K', u k q) + u K' q :=
                funext fun q => Finset.sum_range_succ _ K'
              rw [this]; exact ih'.add (hcont K')
          exact (continuousOn_univ.1 (hcK.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)).mul hw
        have hu_c : Continuous fun x => u K (x, y) * w x :=
          (continuousOn_univ.1 ((hcont K).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)).mul hw
        rw [hrew, intervalIntegral.integral_add (hS_c.intervalIntegrable _ _) (hu_c.intervalIntegrable _ _), ih, hzero K, add_zero]
    have hlim : Tendsto (fun K : ℕ => ∫ x in (0 : ℝ)..(2 * π * N), (∑ k ∈ Finset.range K, u k (x, y)) * w x)
        atTop (𝓝 (∫ x in (0 : ℝ)..(2 * π * N), (∑' k, u k (x, y)) * w x)) := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      refine tendsto_integral_of_dominated_convergence (fun _ => C_0 * B / (1 - ρ))
        (fun K => (((continuousOn_univ.1 ((by
            induction K with
            | zero => simpa using continuousOn_const
            | succ K' ih =>
              have : (fun q => ∑ k ∈ Finset.range (K' + 1), u k q) = fun q => (∑ k ∈ Finset.range K', u k q) + u K' q :=
                funext fun q => Finset.sum_range_succ _ K'
              rw [this]; exact ih.add (hcont K')
            : ContinuousOn (fun q => ∑ k ∈ Finset.range K, u k q) (univ ×ˢ P.E)).comp
          (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)).mul hw).aestronglyMeasurable))
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        (fun K => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul_of_nonneg_left (hwb x) (abs_nonneg _)).trans ((mul_one _).le.trans ?_)
          calc |∑ k ∈ Finset.range K, u k (x, y)| ≤ ∑ k ∈ Finset.range K, |u k (x, y)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range K, C_0 * B * ρ ^ k := Finset.sum_le_sum fun k _ => hpt_bd k x
            _ ≤ ∑' k, C_0 * B * ρ ^ k := hgeom.sum_le_tsum _ (fun _ _ => by positivity)
            _ = C_0 * B / (1 - ρ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv])
        (Eventually.of_forall fun x => ((htsum.1 (x, y) ⟨mem_univ _, hy⟩).hasSum.tendsto_sum_nat).mul_const (w x))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun K => (hsum_int K).symm)
  have hπN : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  constructor
  · unfold fcos; rw [hcont_w (fun x => cos ((n : ℝ) * x / N)) (by fun_prop) (fun _ => abs_cos_le_one _)
      fun k => (mul_eq_zero.1 (hlow k n hn y hy).1).resolve_left hπN, mul_zero]
  · unfold fsin; rw [hcont_w (fun x => sin ((n : ℝ) * x / N)) (by fun_prop) (fun _ => abs_sin_le_one _)
      fun k => (mul_eq_zero.1 (hlow k n hn y hy).2).resolve_left hπN, mul_zero]

/-- Passing `ProjEq` through a uniformly convergent geometric series on `univ ×ˢ S.P.E`:
if `u 0` has `ProjEq ... α β` and `u (k + 1)` has `ProjEq ... 0 0`, then `∑' k, u k` has `ProjEq ... α β`! -/
lemma projEq_tsum_geom {S : Shear} {c C : ℝ} (hS : GoodShear S c C) {lv : Level} {lamf : ℝ}
    {N : ℕ} {Ap : Finset ℕ} (hN : 1 ≤ N) (hLpos : 0 < lv.L) (hlamf_pos : 0 < lamf)
    (hAp : ApOK S lv lamf N Ap)
    {u : ℕ → ℝ × ℝ → ℝ} {α β : ℕ → ℝ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hper : ∀ k, PerX N (u k)) (hcont : ∀ k, ContinuousOn (u k) (univ ×ˢ S.P.E))
    (hhm : ∀ k, HmLe N S.P 2 (u k) (B * ρ ^ k))
    (hp0 : ProjEq S lamf N Ap (u 0) α β)
    (hpk : ∀ k, ProjEq S lamf N Ap (u (k + 1)) (fun _ => 0) (fun _ => 0)) :
    ProjEq S lamf N Ap (fun q => ∑' k, u k q) α β := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (by positivity)
  obtain ⟨C_0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  have htsum := hmLeRaw_tsum_geom hS.strip hN le_rfl hB hρ0 hρ1 hper hcont hhm
  have hgeom : Summable (fun k : ℕ => C_0 * B * ρ ^ k) := (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  intro n hn
  have hsig_pos : 0 < S.sigma (lamf * n / N) 0 := lt_of_lt_of_le hh_pos (hAp n hn).2
  have hcrit : ∃ z q Pv, S.IsCritical (lamf * n / N) 0 z q Pv := by
    by_contra hno
    have hz0 : S.zOf (lamf * n / N) 0 = 0 := by unfold Shear.zOf; simp [hno]
    have hs0 : S.sigma (lamf * n / N) 0 = 0 := by unfold Shear.sigma; rw [hz0, mul_zero]
    linarith
  have hcr := S.isCritical_choice (lamf * n / N) 0 hcrit
  -- Helper: `g |y|` is integrable on `S.P.E` for `g ∈ L²(Eplus)`!
  have hint_abs : ∀ g : ℝ → ℝ, MemLp g 2 (volume.restrict S.P.Eplus) →
      Integrable (fun y => g |y|) (volume.restrict S.P.E) := fun g hg => by
    have : IsFiniteMeasure (volume.restrict S.P.Eplus) :=
      ⟨by rw [Measure.restrict_apply_univ]; unfold Profile.Eplus; rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hg_i : Integrable g (volume.restrict S.P.Eplus) := hg.integrable one_le_two
    have hE_eq : S.P.E = Icc (-S.P.hi) (-S.P.lo) ∪ S.P.Eplus := by change symE S.P.lo S.P.hi = _; rw [symE_eq_union hlo]; rfl
    have hpos_i : IntegrableOn (fun y : ℝ => g |y|) S.P.Eplus volume := by
      refine hg_i.congr ?_; filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [abs_of_pos (lt_of_lt_of_le hlo hy.1)]
    rw [hE_eq]; refine IntegrableOn.union ?_ hpos_i
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' S.P.Eplus = Icc (-S.P.hi) (-S.P.lo) := by ext y; simp [Profile.Eplus]
    have hme : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
    have hmap : Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) = volume.restrict S.P.Eplus := by
      rw [← hpre]; exact (hmp.restrict_preimage_emb hme S.P.Eplus).map_eq
    have hg_i' : Integrable g (Measure.map (Neg.neg : ℝ → ℝ) (volume.restrict (Icc (-S.P.hi) (-S.P.lo)))) := hmap.symm ▸ hg_i
    have hneg_i : Integrable (fun y : ℝ => g (-y)) (volume.restrict (Icc (-S.P.hi) (-S.P.lo))) :=
      (integrable_map_measure hg_i'.aestronglyMeasurable continuous_neg.aemeasurable).1 hg_i'
    refine hneg_i.congr ?_; filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [abs_of_neg (lt_of_le_of_lt hy.2 (neg_lt_zero.2 hlo))]
  let S_fn : ℕ → ℝ × ℝ → ℝ := fun K q => ∑ k ∈ Finset.range K, u k q
  have hS_cont : ∀ K, ContinuousOn (S_fn K) (univ ×ˢ S.P.E) := fun K => by
    induction K with
    | zero => simpa [S_fn] using continuousOn_const
    | succ K' ih =>
      have : S_fn (K' + 1) = fun q => S_fn K' q + u K' q := funext fun q => Finset.sum_range_succ _ K'
      rw [this]; exact ih.add (hcont K')
  have hS_bd : ∀ K, ∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E, |S_fn K q| ≤ C_0 * B / (1 - ρ) := fun K q hq => by
    calc |S_fn K q| ≤ ∑ k ∈ Finset.range K, |u k q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K, C_0 * B * ρ ^ k := Finset.sum_le_sum fun k _ => by
          have := hC0 hN (mul_nonneg hB (pow_nonneg hρ0 k)) (hper k) (hcont k) (hhm k) q hq; linarith
      _ ≤ ∑' k, C_0 * B * ρ ^ k := hgeom.sum_le_tsum _ (fun _ _ => by positivity)
      _ = C_0 * B / (1 - ρ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv]
  have hmode_lim : ∀ y ∈ S.P.E,
      Tendsto (fun K => fcos N n (S_fn K) y) atTop (𝓝 (fcos N n (fun q => ∑' k, u k q) y)) ∧
      Tendsto (fun K => fsin N n (S_fn K) y) atTop (𝓝 (fsin N n (fun q => ∑' k, u k q) y)) := fun y hy => by
    have haux : ∀ (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
        Tendsto (fun K => (π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), S_fn K (x, y) * w x) atTop
          (𝓝 ((π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), (∑' k, u k (x, y)) * w x)) := fun w hw hwb => by
      refine Tendsto.const_mul _ ?_
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      refine tendsto_integral_of_dominated_convergence (fun _ => C_0 * B / (1 - ρ))
        (fun K => ((continuousOn_univ.1 ((hS_cont K).comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ => ⟨mem_univ _, hy⟩)).mul hw).aestronglyMeasurable)
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        (fun K => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (hwb x) (abs_nonneg _)).trans ((mul_one _).le.trans (hS_bd K (x, y) ⟨mem_univ _, hy⟩)))
        (Eventually.of_forall fun x => ((htsum.1 (x, y) ⟨mem_univ _, hy⟩).hasSum.tendsto_sum_nat).mul_const (w x))
    exact ⟨haux (fun x => cos ((n : ℝ) * x / N)) (by fun_prop) (fun _ => abs_cos_le_one _),
           haux (fun x => sin ((n : ℝ) * x / N)) (by fun_prop) (fun _ => abs_sin_le_one _)⟩
  have hmode_bd : ∀ K, ∀ y ∈ S.P.E, |fcos N n (S_fn K) y| ≤ 2 * (C_0 * B / (1 - ρ)) ∧
      |fsin N n (S_fn K) y| ≤ 2 * (C_0 * B / (1 - ρ)) := fun K y hy => by
    have haux : ∀ (w : ℝ → ℝ), (∀ x, |w x| ≤ 1) →
        |(π * (N : ℝ))⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), S_fn K (x, y) * w x| ≤ 2 * (C_0 * B / (1 - ρ)) := fun w hwb => by
      rw [abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < π * N)]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N)
        (C := C_0 * B / (1 - ρ)) (f := fun x => S_fn K (x, y) * w x) fun x _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (hwb x) (abs_nonneg _)).trans ((mul_one _).le.trans (hS_bd K (x, y) ⟨mem_univ _, hy⟩))
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * N)] at h1
      calc (π * N)⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), S_fn K (x, y) * w x|
          ≤ (π * N)⁻¹ * (C_0 * B / (1 - ρ) * (2 * π * N)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * (C_0 * B / (1 - ρ)) := by field_simp [Real.pi_ne_zero, hNpos.ne']
    exact ⟨haux _ fun _ => abs_cos_le_one _, haux _ fun _ => abs_sin_le_one _⟩
  have hmode_cont : ∀ (v : ℝ × ℝ → ℝ), ContinuousOn v (univ ×ˢ S.P.E) →
      ContinuousOn (fcos N n v) S.P.E ∧ ContinuousOn (fsin N n v) S.P.E := fun v hv => by
    have hcomp_box : IsCompact (Icc (0 : ℝ) (2 * π * N) ×ˢ S.P.E) := isCompact_Icc.prod (isCompact_symE hlo)
    have huc := hcomp_box.uniformContinuousOn_of_continuous (hv.mono fun q hq => ⟨mem_univ _, hq.2⟩)
    have haux : ∀ (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
        ContinuousOn (fun y => (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), v (x, y) * w x) S.P.E := fun w hw hwb => by
      intro y₀ hy₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 3) (by positivity)
      refine ⟨δ, hδ, fun y hy hdy => ?_⟩
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < π * N)]
      have hi1 : IntervalIntegrable (fun x => v (x, y) * w x) volume 0 (2 * π * N) :=
        ((continuousOn_univ.1 (hv.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)).mul hw).intervalIntegrable 0 (2 * π * N)
      have hi0 : IntervalIntegrable (fun x => v (x, y₀) * w x) volume 0 (2 * π * N) :=
        ((continuousOn_univ.1 (hv.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy₀⟩)).mul hw).intervalIntegrable 0 (2 * π * N)
      rw [← intervalIntegral.integral_sub hi1 hi0]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N) (C := ε / 3)
        (f := fun x => v (x, y) * w x - v (x, y₀) * w x) fun x hx => by
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hx
          rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
          have hd : dist (x, y) (x, y₀) < δ := by rw [Prod.dist_eq, dist_self]; exact max_lt hδ hdy
          have hdu := hδu (x, y) ⟨⟨hx.1.le, hx.2⟩, hy⟩ (x, y₀) ⟨⟨hx.1.le, hx.2⟩, hy₀⟩ hd
          rw [Real.dist_eq] at hdu
          exact (mul_le_mul_of_nonneg_left (hwb x) (abs_nonneg _)).trans ((mul_one _).le.trans hdu.le)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * N)] at h1
      calc (π * N)⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), (v (x, y) * w x - v (x, y₀) * w x)|
          ≤ (π * N)⁻¹ * ((ε / 3) * (2 * π * N)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * ε / 3 := by field_simp [Real.pi_ne_zero, hNpos.ne']
        _ < ε := by linarith
    exact ⟨haux _ (by fun_prop) fun _ => abs_cos_le_one _, haux _ (by fun_prop) fun _ => abs_sin_le_one _⟩
  have hφ_c : ContinuousOn S.P.φ S.P.E := hS.strip.φ_smooth.continuous.continuousOn
  obtain ⟨Mφ, hMφ⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hφ_c
  have hsign_m : Measurable (fun y : ℝ => Real.sign y) := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  have hpairP_lim : ∀ (fK : ℕ → ℝ → ℝ) (f0 : ℝ → ℝ),
      (∀ K, ContinuousOn (fK K) S.P.E) → (∀ K, ∀ y ∈ S.P.E, |fK K y| ≤ 2 * (C_0 * B / (1 - ρ))) →
      (∀ y ∈ S.P.E, Tendsto (fun K => fK K y) atTop (𝓝 (f0 y))) →
      Tendsto (fun K => S.pairP (S.pOf (lamf * n / N) 0) (fK K)) atTop
        (𝓝 (S.pairP (S.pOf (lamf * n / N) 0) f0)) := fun fK f0 hfc hfb hfl => by
    unfold Shear.pairP
    have hp_i := hint_abs _ hcr.P_L2
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖S.pOf (lamf * n / N) 0 (|y|)‖ * (max Mφ 0 * (2 * (C_0 * B / (1 - ρ)))))
      (fun K => (((hp_i.aestronglyMeasurable.mul hsign_m.aestronglyMeasurable).mul
        (hφ_c.aestronglyMeasurable (measurableSet_symE hlo))).mul
        ((hfc K).aestronglyMeasurable (measurableSet_symE hlo))))
      (hp_i.norm.mul_const _)
      (fun K => by
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Real.norm_eq_abs]
        have hs1 : |Real.sign y| ≤ 1 := by unfold Real.sign; split_ifs <;> norm_num
        have hφ1 : |S.P.φ y| ≤ max Mφ 0 := (hMφ y hy).trans (le_max_left _ _)
        calc |S.pOf (lamf * n / N) 0 (|y|)| * |Real.sign y| * |S.P.φ y| * |fK K y|
            ≤ |S.pOf (lamf * n / N) 0 (|y|)| * 1 * max Mφ 0 * (2 * (C_0 * B / (1 - ρ))) :=
              mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)) hφ1 (abs_nonneg _) (by positivity))
                (hfb K y hy) (abs_nonneg _) (by positivity)
          _ = |S.pOf (lamf * n / N) 0 (|y|)| * (max Mφ 0 * (2 * (C_0 * B / (1 - ρ)))) := by ring)
      (by filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy; exact (hfl y hy).const_mul _)
  have hpairQ_lim : ∀ (fK : ℕ → ℝ → ℝ) (f0 : ℝ → ℝ),
      (∀ K, ContinuousOn (fK K) S.P.E) → (∀ K, ∀ y ∈ S.P.E, |fK K y| ≤ 2 * (C_0 * B / (1 - ρ))) →
      (∀ y ∈ S.P.E, Tendsto (fun K => fK K y) atTop (𝓝 (f0 y))) →
      Tendsto (fun K => S.pairQ (S.qOf (lamf * n / N) 0) (fK K)) atTop
        (𝓝 (S.pairQ (S.qOf (lamf * n / N) 0) f0)) := fun fK f0 hfc hfb hfl => by
    unfold Shear.pairQ
    have hq_i := hint_abs _ hcr.q_L2
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖S.qOf (lamf * n / N) 0 (|y|)‖ * (max Mφ 0 * (2 * (C_0 * B / (1 - ρ)))))
      (fun K => ((hq_i.aestronglyMeasurable.mul (hφ_c.aestronglyMeasurable (measurableSet_symE hlo))).mul
        ((hfc K).aestronglyMeasurable (measurableSet_symE hlo))))
      (hq_i.norm.mul_const _)
      (fun K => by
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        have hφ1 : |S.P.φ y| ≤ max Mφ 0 := (hMφ y hy).trans (le_max_left _ _)
        calc |S.qOf (lamf * n / N) 0 (|y|)| * |S.P.φ y| * |fK K y|
            ≤ |S.qOf (lamf * n / N) 0 (|y|)| * max Mφ 0 * (2 * (C_0 * B / (1 - ρ))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hφ1 (abs_nonneg _)) (hfb K y hy) (abs_nonneg _) (by positivity)
          _ = |S.qOf (lamf * n / N) 0 (|y|)| * (max Mφ 0 * (2 * (C_0 * B / (1 - ρ)))) := by ring)
      (by filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy; exact (hfl y hy).const_mul _)
  -- For every `K ≥ 1`, `S_fn K` has `ProjEq ... α β` by finite linearity!
  have hS_proj : ∀ K ≥ 1,
      S.growRe (lamf * n / N) (fcos N n (S_fn K)) (fsin N n (S_fn K)) = α n ∧
      S.growIm (lamf * n / N) (fcos N n (S_fn K)) (fsin N n (S_fn K)) = β n := by
    intro K hK
    have hp_add : ∀ (v₁ v₂ : ℝ × ℝ → ℝ), ContinuousOn v₁ (univ ×ˢ S.P.E) → ContinuousOn v₂ (univ ×ˢ S.P.E) →
        S.pairP (S.pOf (lamf * n / N) 0) (fcos N n (fun q => v₁ q + v₂ q)) =
          S.pairP (S.pOf (lamf * n / N) 0) (fcos N n v₁) + S.pairP (S.pOf (lamf * n / N) 0) (fcos N n v₂) ∧
        S.pairP (S.pOf (lamf * n / N) 0) (fsin N n (fun q => v₁ q + v₂ q)) =
          S.pairP (S.pOf (lamf * n / N) 0) (fsin N n v₁) + S.pairP (S.pOf (lamf * n / N) 0) (fsin N n v₂) ∧
        S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n (fun q => v₁ q + v₂ q)) =
          S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n v₁) + S.pairQ (S.qOf (lamf * n / N) 0) (fcos N n v₂) ∧
        S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n (fun q => v₁ q + v₂ q)) =
          S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n v₁) + S.pairQ (S.qOf (lamf * n / N) 0) (fsin N n v₂) := by
      intro v₁ v₂ hv₁ hv₂
      have hintP : ∀ w : ℝ → ℝ, ContinuousOn w S.P.E →
          Integrable (fun y => S.pOf (lamf * n / N) 0 |y| * Real.sign y * S.P.φ y * w y) (volume.restrict S.P.E) := fun w hw => by
        obtain ⟨Mw, hMw⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn (hφ_c.mul hw)
        have hp_i := hint_abs _ hcr.P_L2
        refine (hp_i.norm.const_mul (max Mw 0)).mono'
          (((hp_i.aestronglyMeasurable.mul hsign_m.aestronglyMeasurable).mul
            (hφ_c.aestronglyMeasurable (measurableSet_symE hlo))).mul (hw.aestronglyMeasurable (measurableSet_symE hlo))) ?_
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        have hs1 : |Real.sign y| ≤ 1 := by unfold Real.sign; split_ifs <;> norm_num
        have hφw : |S.P.φ y| * |w y| ≤ max Mw 0 := by rw [← abs_mul]; exact (hMw y hy).trans (le_max_left _ _)
        calc |S.pOf (lamf * n / N) 0 (|y|)| * |Real.sign y| * |S.P.φ y| * |w y|
            = |S.pOf (lamf * n / N) 0 (|y|)| * |Real.sign y| * (|S.P.φ y| * |w y|) := by ring
          _ ≤ |S.pOf (lamf * n / N) 0 (|y|)| * 1 * max Mw 0 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hs1 (abs_nonneg _)) hφw (by positivity) (by positivity)
          _ = max Mw 0 * ‖S.pOf (lamf * n / N) 0 (|y|)‖ := by rw [Real.norm_eq_abs]; ring
      have hintQ : ∀ w : ℝ → ℝ, ContinuousOn w S.P.E →
          Integrable (fun y => S.qOf (lamf * n / N) 0 |y| * S.P.φ y * w y) (volume.restrict S.P.E) := fun w hw => by
        obtain ⟨Mw, hMw⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn (hφ_c.mul hw)
        have hq_i := hint_abs _ hcr.q_L2
        refine (hq_i.norm.const_mul (max Mw 0)).mono'
          ((hq_i.aestronglyMeasurable.mul (hφ_c.aestronglyMeasurable (measurableSet_symE hlo))).mul
            (hw.aestronglyMeasurable (measurableSet_symE hlo))) ?_
        filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hφw : |S.P.φ y| * |w y| ≤ max Mw 0 := by rw [← abs_mul]; exact (hMw y hy).trans (le_max_left _ _)
        calc |S.qOf (lamf * n / N) 0 (|y|)| * |S.P.φ y| * |w y|
            = |S.qOf (lamf * n / N) 0 (|y|)| * (|S.P.φ y| * |w y|) := by ring
          _ ≤ |S.qOf (lamf * n / N) 0 (|y|)| * max Mw 0 := mul_le_mul_of_nonneg_left hφw (abs_nonneg _)
          _ = max Mw 0 * ‖S.qOf (lamf * n / N) 0 (|y|)‖ := by rw [Real.norm_eq_abs]; ring
      have hfc_add : ∀ y ∈ S.P.E, fcos N n (fun q => v₁ q + v₂ q) y = fcos N n v₁ y + fcos N n v₂ y := fun y hy => by
        unfold fcos
        have hc1 := continuousOn_univ.1 (hv₁.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
        have hc2 := continuousOn_univ.1 (hv₂.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
        rw [show (fun x => (v₁ (x, y) + v₂ (x, y)) * cos ((n : ℝ) * x / N)) =
            fun x => v₁ (x, y) * cos ((n : ℝ) * x / N) + v₂ (x, y) * cos ((n : ℝ) * x / N) from funext fun _ => by ring,
          intervalIntegral.integral_add ((show Continuous fun x => v₁ (x, y) * cos ((n : ℝ) * x / N) from hc1.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x => v₂ (x, y) * cos ((n : ℝ) * x / N) from hc2.mul (by fun_prop)).intervalIntegrable _ _)]; ring
      have hfs_add : ∀ y ∈ S.P.E, fsin N n (fun q => v₁ q + v₂ q) y = fsin N n v₁ y + fsin N n v₂ y := fun y hy => by
        unfold fsin
        have hc1 := continuousOn_univ.1 (hv₁.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
        have hc2 := continuousOn_univ.1 (hv₂.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
        rw [show (fun x => (v₁ (x, y) + v₂ (x, y)) * sin ((n : ℝ) * x / N)) =
            fun x => v₁ (x, y) * sin ((n : ℝ) * x / N) + v₂ (x, y) * sin ((n : ℝ) * x / N) from funext fun _ => by ring,
          intervalIntegral.integral_add ((show Continuous fun x => v₁ (x, y) * sin ((n : ℝ) * x / N) from hc1.mul (by fun_prop)).intervalIntegrable _ _)
            ((show Continuous fun x => v₂ (x, y) * sin ((n : ℝ) * x / N) from hc2.mul (by fun_prop)).intervalIntegrable _ _)]; ring
      have hE_meas : MeasurableSet S.P.E := measurableSet_symE hlo
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold Shear.pairP
        rw [setIntegral_congr_fun hE_meas fun y hy => by rw [hfc_add y hy, mul_add],
          integral_add (hintP _ (hmode_cont v₁ hv₁).1) (hintP _ (hmode_cont v₂ hv₂).1)]
      · unfold Shear.pairP
        rw [setIntegral_congr_fun hE_meas fun y hy => by rw [hfs_add y hy, mul_add],
          integral_add (hintP _ (hmode_cont v₁ hv₁).2) (hintP _ (hmode_cont v₂ hv₂).2)]
      · unfold Shear.pairQ
        rw [setIntegral_congr_fun hE_meas fun y hy => by rw [hfc_add y hy, mul_add],
          integral_add (hintQ _ (hmode_cont v₁ hv₁).1) (hintQ _ (hmode_cont v₂ hv₂).1)]
      · unfold Shear.pairQ
        rw [setIntegral_congr_fun hE_meas fun y hy => by rw [hfs_add y hy, mul_add],
          integral_add (hintQ _ (hmode_cont v₁ hv₁).2) (hintQ _ (hmode_cont v₂ hv₂).2)]
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le' hK
    clear hK
    induction K' with
    | zero => simpa [S_fn] using hp0 n hn
    | succ K' ih =>
      have heq : S_fn (K' + 1 + 1) = fun q => S_fn (K' + 1) q + u (K' + 1) q :=
        funext fun q => Finset.sum_range_succ _ (K' + 1)
      rw [heq]
      have hlin := hp_add (S_fn (K' + 1)) (u (K' + 1)) (hS_cont (K' + 1)) (hcont (K' + 1))
      have h0 := hpk K' n hn
      have ih1 := ih.1; have ih2 := ih.2; have h01 := h0.1; have h02 := h0.2
      unfold Shear.growRe at ih1 h01 ⊢
      unfold Shear.growIm at ih2 h02 ⊢
      rw [hlin.1, hlin.2.1, hlin.2.2.1, hlin.2.2.2]
      exact ⟨by linarith, by linarith⟩
  have hlim1 : Tendsto (fun K => S.growRe (lamf * n / N) (fcos N n (S_fn K)) (fsin N n (S_fn K))) atTop
      (𝓝 (S.growRe (lamf * n / N) (fcos N n (fun q => ∑' k, u k q)) (fsin N n (fun q => ∑' k, u k q)))) :=
    Tendsto.const_mul _ ((hpairP_lim (fun K => fcos N n (S_fn K)) (fcos N n (fun q => ∑' k, u k q))
      (fun K => (hmode_cont _ (hS_cont K)).1) (fun K y hy => (hmode_bd K y hy).1)
      (fun y hy => (hmode_lim y hy).1)).sub
    (hpairQ_lim (fun K => fsin N n (S_fn K)) (fsin N n (fun q => ∑' k, u k q))
      (fun K => (hmode_cont _ (hS_cont K)).2) (fun K y hy => (hmode_bd K y hy).2)
      (fun y hy => (hmode_lim y hy).2)))
  have hlim2 : Tendsto (fun K => S.growIm (lamf * n / N) (fcos N n (S_fn K)) (fsin N n (S_fn K))) atTop
      (𝓝 (S.growIm (lamf * n / N) (fcos N n (fun q => ∑' k, u k q)) (fsin N n (fun q => ∑' k, u k q)))) :=
    Tendsto.const_mul _ ((hpairP_lim (fun K => fsin N n (S_fn K)) (fsin N n (fun q => ∑' k, u k q))
      (fun K => (hmode_cont _ (hS_cont K)).2) (fun K y hy => (hmode_bd K y hy).2)
      (fun y hy => (hmode_lim y hy).2)).add
    (hpairQ_lim (fun K => fcos N n (S_fn K)) (fcos N n (fun q => ∑' k, u k q))
      (fun K => (hmode_cont _ (hS_cont K)).1) (fun K y hy => (hmode_bd K y hy).1)
      (fun y hy => (hmode_lim y hy).1)))
  exact ⟨tendsto_nhds_unique hlim1 (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun K hK => (hS_proj K hK).1.symm⟩)),
    tendsto_nhds_unique hlim2 (tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun K hK => (hS_proj K hK).2.symm⟩))⟩

/-! ### Section 2: Canonical High-Frequency Solver Wrapper `canonHighSol` -/

/-- Admissibility predicate for `canonHighSol` at order `m - 1` (`8 ≤ m`, fixed `ε ≥ 0`). -/
def HighAdm (S : Shear) (N m : ℕ) (se ε : ℝ) (cf : Coeffs) (pt : RawEarlyPert)
    (F : ℝ → ℝ × ℝ → ℝ) : Prop :=
  cf.s0 ≤ se ∧ ContinuousOn cf.lam (Icc cf.s0 se) ∧ ContinuousOn cf.B (Icc cf.s0 se) ∧
  (∀ s ∈ Icc cf.s0 se, 0 < cf.lam s) ∧ 0 ≤ ε ∧ pt.OK N S.P m (Icc cf.s0 se) ε ∧
  ∃ A ≥ 0, (∀ s ∈ Icc cf.s0 se, ContinuousOn (F s) (univ ×ˢ S.P.E)) ∧
    (∀ s ∈ Icc cf.s0 se, HmLe N S.P (m - 1) (F s) A) ∧
    (∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc cf.s0 se)))

/-- Proof-free wrapper around `earlyHighSol` at order `m - 1` (`8 ≤ m`). -/
def canonHighSol (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m) (se ε : ℝ) (cf : Coeffs) (pt : RawEarlyPert)
    (F : ℝ → ℝ × ℝ → ℝ) : ℝ → ℝ × ℝ → ℝ :=
  if h : HighAdm S N m se ε cf pt F then
    let hpt0 : RawPertOK S.P.lo S.P.hi N (m - 1) (Icc cf.s0 se) ε pt.csm pt.cr (fun _ _ _ => 0) :=
      rawPertOK_zero_mono (Nat.sub_le m 1) (pt.toRawPertOK h.2.2.2.2.1 h.2.2.2.2.2.1)
    let hF := h.2.2.2.2.2.2
    earlyHighSol ϱ hS hN (by omega : 3 ≤ m - 1) h.1 h.2.1 h.2.2.1 h.2.2.2.1 hpt0
      hF.choose_spec.1 hF.choose_spec.2.1 hF.choose_spec.2.2.1 hF.choose_spec.2.2.2
  else fun _ _ => 0

/-- `canonHighSol` equals `earlyHighSol` at order `m - 1` for ANY explicit witnesses. -/
lemma canonHighSol_eq_earlyHighSol_m1 (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m) {se ε : ℝ} {cf : Coeffs} {pt : RawEarlyPert}
    (hs : cf.s0 ≤ se) (hlam_c : ContinuousOn cf.lam (Icc cf.s0 se))
    (hB_c : ContinuousOn cf.B (Icc cf.s0 se)) (hlam_p : ∀ s ∈ Icc cf.s0 se, 0 < cf.lam s)
    (hε : 0 ≤ ε) (hpt : pt.OK N S.P m (Icc cf.s0 se) ε)
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_c : ∀ s ∈ Icc cf.s0 se, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc cf.s0 se, HmLe N S.P (m - 1) (F s) AF)
    (hF_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc cf.s0 se))) :
    canonHighSol ϱ hS hN hm se ε cf pt F =
    earlyHighSol ϱ hS hN (by omega : 3 ≤ m - 1) hs hlam_c hB_c hlam_p
      (rawPertOK_zero_mono (Nat.sub_le m 1) (pt.toRawPertOK hε hpt)) hAF hF_c hF_hm hF_m := by
  have hadm : HighAdm S N m se ε cf pt F := ⟨hs, hlam_c, hB_c, hlam_p, hε, hpt, AF, hAF, hF_c, hF_hm, hF_m⟩
  unfold canonHighSol; simp only [hadm, ↓reduceDIte]
  exact earlyHighSol_bound_indep ϱ hS hN (by omega) hs hlam_c hB_c hlam_p _ _ hAF hF_c _ hF_hm hF_m

/-- `canonHighSol` ALSO equals `earlyHighSol` at order `m` whenever `F` is bounded in `H^m`! -/
lemma canonHighSol_eq_earlyHighSol_m (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m) {se ε : ℝ} {cf : Coeffs} {pt : RawEarlyPert}
    (hs : cf.s0 ≤ se) (hlam_c : ContinuousOn cf.lam (Icc cf.s0 se))
    (hB_c : ContinuousOn cf.B (Icc cf.s0 se)) (hlam_p : ∀ s ∈ Icc cf.s0 se, 0 < cf.lam s)
    (hε : 0 ≤ ε) (hpt : pt.OK N S.P m (Icc cf.s0 se) ε)
    {F : ℝ → ℝ × ℝ → ℝ} {AF : ℝ} (hAF : 0 ≤ AF)
    (hF_c : ∀ s ∈ Icc cf.s0 se, ContinuousOn (F s) (univ ×ˢ S.P.E))
    (hF_hm : ∀ s ∈ Icc cf.s0 se, HmLe N S.P m (F s) AF)
    (hF_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E → AEStronglyMeasurable (fun s => F s q) (volume.restrict (Icc cf.s0 se))) :
    canonHighSol ϱ hS hN hm se ε cf pt F =
    earlyHighSol ϱ hS hN (by omega : 3 ≤ m) hs hlam_c hB_c hlam_p
      (pt.toRawPertOK hε hpt) hAF hF_c hF_hm hF_m := by
  rw [canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt hAF hF_c
      (fun s h => hmLeRaw_mono_order (Nat.sub_le m 1) (hF_hm s h)) hF_m]
  exact (earlyHighSol_order_eq ϱ hS hN (by omega : 3 ≤ m - 1) (Nat.sub_le m 1) hs hlam_c hB_c hlam_p
    (pt.toRawPertOK hε hpt) hAF hF_c hF_hm hF_m).symm

/-- `HighFreq` helper: convert `earlyHighSol_mildSol_and_algebra.2.1` (`cylMode0/C/S = 0`) into `SQG.HighFreq`! -/
lemma highFreq_of_cylModes_zero {P : Profile} {N : ℕ} (hN : 1 ≤ N) {f : ℝ × ℝ → ℝ}
    (h : ∀ y ∈ P.E, cylMode0 N f y = 0 ∧
      ∀ n : ℕ, 1 ≤ n → 2 * n ≤ 3 * N → cylModeC N f n y = 0 ∧ cylModeS N f n y = 0) :
    HighFreq N P f := fun y hy => by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (2 * π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have h0 := (h y hy).1; unfold cylMode0 at h0
  exact ⟨(mul_eq_zero.1 h0).resolve_left h2πN, (h y hy).2⟩

/-- Master parameter bundle for `earlyall_family_core`: collects all threshold constants (`Pm, Cm, L₀`)
from `earlylow_sym`, `earlyHighSol_*`, `coeffs_ok_high_hyp`, and `coupLH_bounds`. -/
structure EarlyParams (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr α₀ : ℝ) (m : ℕ) (hm : 8 ≤ m) where
  Cm_L : ℝ
  C_E : ℝ
  C_0 : ℝ
  C_coup : ℝ
  Pm : ℝ
  Cm : ℝ
  L₀ : ℝ
  hCmL_nn : 0 ≤ Cm_L
  hCE_nn : 0 ≤ C_E
  hC0_eq : C_0 = max Cm_L C_E
  hCcoup_pos : 0 < C_coup
  hPm_pos : 0 < Pm
  hCm_ge : C_0 + 4 ≤ Cm
  hL0_ge2 : 2 ≤ L₀
  hlow_L0 : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ) (𝒦 : Set Coeffs),
    L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
    (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
    ∃ SolL : Coeffs → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ,
      (∀ cf F α β s p, reflFnRaw (SolL cf F α β s) p = SolL cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s p) ∧
      (∀ cf ∈ 𝒦, ∀ (F F' : ℝ → ℝ × ℝ → ℝ) (α β α' β' : ℕ → ℝ),
        Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
        Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F' →
        (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (F s) ∧ LowFreq N S.P (F' s)) →
        (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
          SolL cf (fun s p => F s p + t * F' s p) (fun n => α n + t * α' n)
            (fun n => β n + t * β' n) s p = SolL cf F α β s p + t * SolL cf F' α' β' s p) ∧
        Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (SolL cf F α β) ∧
        (∀ s₁ ∈ Icc cf.s0 (lv.se lamf), ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc cf.s0 (lv.se lamf), |s - s₁| < δ →
          HmLe N S.P (m - 1) (fun p => SolL cf F α β s p - SolL cf F α β s₁ p) ε) ∧
        (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (SolL cf F α β s)) ∧
        MildSol S.P (Icc cf.s0 (lv.se lamf))
          (fun s f p => flatL ϱ S.P (cf.lam s) (cf.B s) f p + F s p) (SolL cf F α β) ∧
        ProjEq S lamf N Ap (SolL cf F α β (lv.se lamf)) α β ∧
        ∀ (i : ℕ) (A₁ A₂ : ℝ), 2 ≤ i → i ≤ m → 0 ≤ A₁ → 0 ≤ A₂ →
          WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ →
          HmLe N S.P 0 (ranP S lamf N Ap α β) A₂ →
          WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (SolL cf F α β)
            (lv.Q ^ Cm_L * (A₁ + A₂)) ∧
          HmLe N S.P i (fun p => SolL cf F α β (lv.se lamf) p - liftZ S lamf N Ap α β p)
            (lv.Q ^ Cm_L * A₁ + lv.L ^ Cm_L / lv.Q * A₂)) ∧
      ∀ (cn : ℕ → Coeffs) (cf : Coeffs) (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
        (αn βn : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (i : ℕ) (A : ℝ),
        (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf → 3 ≤ i → i ≤ m → 0 ≤ A →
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
          (fun n τ => SolL (cn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (lv.se lamf) τ))
          (fun τ => SolL cf F α β (timeI cf.s0 (lv.se lamf) τ))
  hcoeffs_L0 : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (cf : Coeffs),
    L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
    2 ≤ lv.Q ∧ lv.L ≤ lv.Q ∧ 0 < lv.h lamf ∧
    cf.s0 < lv.se lamf ∧ lv.se lamf < 0 ∧ lv.se lamf - cf.s0 ≤ lv.Q ^ 2 ∧
    ContinuousOn cf.lam (Icc cf.s0 (lv.se lamf)) ∧ ContinuousOn cf.B (Icc cf.s0 (lv.se lamf)) ∧
    AntitoneOn cf.lam (Icc cf.s0 (lv.se lamf)) ∧ AntitoneOn cf.B (Icc cf.s0 (lv.se lamf)) ∧
    (∀ s ∈ Icc cf.s0 (lv.se lamf), 0 < cf.lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ)) ∧
    (∀ s ∈ Icc cf.s0 (lv.se lamf), 0 ≤ cf.B s ∧ cf.B s ≤ lv.Q ^ (1500 : ℝ)) ∧
    (∀ s ∈ Icc cf.s0 (lv.se lamf), 0 ≤ lv.omega lamf α₀ s ∧ lv.omega lamf α₀ s ≤ 1) ∧
    MonotoneOn (lv.omega lamf α₀) (Icc cf.s0 (lv.se lamf)) ∧
    lv.omega lamf α₀ (lv.se lamf) = 1 ∧
    (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf ∧
    -- Quantitative contraction & constant absorption:
    2 * C_coup * lv.Q ^ (C_0 - Pm) ≤ 1 / 2 ∧
    4 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_coup * lv.Q ^ (2 * C_0 - Pm)) ≤ 1 / lv.Q ∧
    8 * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ lv.Q ∧
    2 ≤ lv.L ^ (Cm - Cm_L)
  hcoup_pt : ∀ {N : ℕ}, 1 ≤ N → ∀ {I : Set ℝ} {ε : ℝ}, 0 ≤ ε →
    ∀ {pt : RawEarlyPert}, pt.OK N S.P m I ε →
    ∀ {uL uH : ℝ → ℝ × ℝ → ℝ} {i : ℕ}, (i = m - 1 ∨ i = m) →
    ∀ {s : ℝ}, s ∈ I → ∀ {AL AH : ℝ}, 0 ≤ AL → 0 ≤ AH →
    PerX N (uL s) → ContinuousOn (uL s) (univ ×ˢ S.P.E) →
    HmLe N S.P i (uL s) AL → LowFreq N S.P (uL s) →
    PerX N (uH s) → ContinuousOn (uH s) (univ ×ˢ S.P.E) →
    HmLe N S.P i (uH s) AH → HighFreq N S.P (uH s) →
      PerX N (coupL N pt.csm pt.cr pt.R uL uH s) ∧
      ContinuousOn (coupL N pt.csm pt.cr pt.R uL uH s) (univ ×ˢ S.P.E) ∧
      LowFreq N S.P (coupL N pt.csm pt.cr pt.R uL uH s) ∧
      HmLe N S.P i (coupL N pt.csm pt.cr pt.R uL uH s) (C_coup * ε * (AL + AH)) ∧
      PerX N (coupH N pt.csm pt.cr pt.R uL uH s) ∧
      ContinuousOn (coupH N pt.csm pt.cr pt.R uL uH s) (univ ×ˢ S.P.E) ∧
      HighFreq N S.P (coupH N pt.csm pt.cr pt.R uL uH s) ∧
      HmLe N S.P i (coupH N pt.csm pt.cr pt.R uL uH s) (C_coup * ε * (AL + AH))
  hhigh_main : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (cf : Coeffs) (pt : RawEarlyPert),
    L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
    pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
    ∀ (F : ℝ → ℝ × ℝ → ℝ), Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
      let f := canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F
      Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) f ∧
      (∀ s₁ ∈ Icc cf.s0 (lv.se lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (lv.se lamf), |s - s₁| < η →
        HmLe N S.P (m - 1) (fun p => f s p - f s₁ p) δ) ∧
      (∀ s ∈ Icc cf.s0 (lv.se lamf), HighFreq N S.P (f s)) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f cf.s0 p = 0) ∧
      (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        f s p = ∫ τ in cf.s0..s,
          (flatL ϱ S.P (cf.lam τ) (cf.B τ) (f τ) p +
           projH N (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (f τ) a) + F τ a) p)) ∧
      (∀ (i : ℕ) (AF : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ AF →
        WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F AF →
        WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) f (lv.Q ^ C_E * AF))
  hhigh_lin : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (cf : Coeffs) (pt : RawEarlyPert),
    L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
    pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
    ∀ (F₁ F₂ : ℝ → ℝ × ℝ → ℝ) (t : ℝ),
      Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F₁ →
      Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F₂ →
      ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ,
        canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt (fun σ a => F₁ σ a + t * F₂ σ a) s p =
        canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F₁ s p +
          t * canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F₂ s p
  hhigh_projH : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (cf : Coeffs) (pt : RawEarlyPert),
    L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
    pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
    ∀ (F : ℝ → ℝ × ℝ → ℝ), Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
      canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt (fun σ => projH N (F σ)) =
      canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F
  hhigh_refl : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (cf : Coeffs) (pt : RawEarlyPert),
    L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
    pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
    (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, pt.csm s (-p) = -pt.csm s p ∧ pt.cr s (-p) = -pt.cr s p) →
    ∀ (F : ℝ → ℝ × ℝ → ℝ), Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
      ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ,
        canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt (fun σ => reflFnRaw (F σ)) s p =
        reflFnRaw (canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F s) p
  hhigh_sub : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (cf : Coeffs) (pt₁ pt₂ : RawEarlyPert),
    L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
    pt₁.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
    pt₂.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
    ∀ (F₁ F₂ ΔF : ℝ → ℝ × ℝ → ℝ),
      Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F₁ →
      Src N S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F₂ →
      Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) ΔF →
      let f₁ := canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt₁ F₁
      let f₂ := canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt₂ F₂
      let fΔ := canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt₁ ΔF
      (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        ΔF s p = (F₁ s p - F₂ s p) - ((pt₁.csm s p + pt₁.cr s p) - (pt₂.csm s p + pt₂.cr s p)) * dxRaw (f₂ s) p) →
      ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → f₁ s p - f₂ s p = fΔ s p
  hhigh_tend : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N),
    L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
    ∀ (cn : ℕ → Coeffs) (cf : Coeffs) (ptn : ℕ → RawEarlyPert) (pt : RawEarlyPert)
      (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ) (AF : ℝ),
      (∀ n, (cn n).OK cr Cr lv lamf) → cf.OK cr Cr lv lamf → Coeffs.Tendsto (lv.se lamf) cn cf →
      (∀ n, (ptn n).OK N S.P m (Icc (cn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm))) →
      pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
      RawEarlyPert.Tendsto N S.P m (lv.se lamf) (fun n => (cn n).s0) cf.s0 ptn pt →
      0 ≤ AF →
      (∀ n, Src N S.P (m - 1) (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (Fn n) ∧
        ∀ s ∈ Icc (cn n).s0 (lv.se lamf), HmLe N S.P (m - 1) (Fn n s) AF) →
      Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
      (∀ s ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P m (F s) AF) →
      UnifHmTendsto N S.P (m - 1)
        (fun n τ => Fn n (timeI (cn n).s0 (lv.se lamf) τ))
        (fun τ => F (timeI cf.s0 (lv.se lamf) τ)) →
      UnifHmTendsto N S.P (m - 1)
        (fun n τ => canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) (cn n) (ptn n) (Fn n)
          (timeI (cn n).s0 (lv.se lamf) τ))
        (fun τ => canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F
          (timeI cf.s0 (lv.se lamf) τ))

/-- Exact triangle inequality for `weakL2Raw` (no `(m + 1)` loss). -/
lemma weakL2Raw_add_exact {N lo hi : ℝ} (hlo : 0 < lo) {i j : ℕ} {f g : ℝ × ℝ → ℝ}
    (hf : Integrable f (cylMeas N lo hi)) (hg : Integrable g (cylMeas N lo hi)) :
    weakL2Raw N lo hi i j (fun q => f q + g q) ≤ weakL2Raw N lo hi i j f + weakL2Raw N lo hi i j g := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  unfold weakL2Raw
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ?_
  have hc : Continuous (dxyRaw i j ψ) := (isCylTest_dxyRaw i j hψ_test).1.continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
  have hmul_int : ∀ u : ℝ × ℝ → ℝ, Integrable u (cylMeas N lo hi) →
      Integrable (fun q => u q * dxyRaw i j ψ q) (cylMeas N lo hi) := fun u hu => by
    rw [hmeas_eq] at hu ⊢
    refine (hu.norm.const_mul (max M 0)).mono' (hu.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_mul, mul_comm (max M 0)]
    have hbd : |dxyRaw i j ψ q| ≤ max M 0 := by
      have := (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left M 0)
      rwa [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  have hrew : (fun q => (f q + g q) * dxyRaw i j ψ q) =
      fun q => f q * dxyRaw i j ψ q + g q * dxyRaw i j ψ q := funext fun _ => add_mul _ _ _
  rw [hrew, integral_add (hmul_int f hf) (hmul_int g hg)]
  exact (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans
    ((ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)).le.trans
      (add_le_add (le_iSup (fun x : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂cylMeas N lo hi ≤ 1} =>
          ENNReal.ofReal |∫ q, f q * dxyRaw i j x.1 q ∂cylMeas N lo hi|) ⟨ψ, hψ_test, hψ_L2⟩)
        (le_iSup (fun x : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂cylMeas N lo hi ≤ 1} =>
          ENNReal.ofReal |∫ q, g q * dxyRaw i j x.1 q ∂cylMeas N lo hi|) ⟨ψ, hψ_test, hψ_L2⟩)))

/-- Exact Minkowski inequality for `HmLeRaw`: `HmLeRaw f A → HmLeRaw g B → HmLeRaw (f + g) (A + B)`. -/
lemma hmLeRaw_add_exact {N lo hi : ℝ} (hlo : 0 < lo) {r : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : HmLeRaw N lo hi r f A) (hg : HmLeRaw N lo hi r g B) :
    HmLeRaw N lo hi r (fun q => f q + g q) (A + B) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  let idx := (Finset.range (r + 1)).sigma fun i => Finset.range (min r (r - i) + 1)
  have hflat : ∀ h : ℝ × ℝ → ℝ, hmSqRaw N lo hi r r h = ∑ p ∈ idx, weakL2Raw N lo hi p.1 p.2 h ^ 2 := fun h => by
    unfold hmSqRaw
    exact (Finset.sum_sigma (Finset.range (r + 1)) (fun i => Finset.range (min r (r - i) + 1))
      (fun p => weakL2Raw N lo hi p.1 p.2 h ^ 2)).symm
  have hf2 : ∑ p ∈ idx, weakL2Raw N lo hi p.1 p.2 f ^ 2 ≤ ENNReal.ofReal (A ^ 2) := by rw [← hflat]; exact hf.2
  have hg2 : ∑ p ∈ idx, weakL2Raw N lo hi p.1 p.2 g ^ 2 ≤ ENNReal.ofReal (B ^ 2) := by rw [← hflat]; exact hg.2
  have hfin_f : ∀ p ∈ idx, weakL2Raw N lo hi p.1 p.2 f ≠ ⊤ := fun p hp htop => by
    have hle := (Finset.single_le_sum (fun _ _ => bot_le) hp).trans hf2
    rw [htop, ENNReal.top_pow (by norm_num)] at hle; exact (ENNReal.ofReal_lt_top.trans_le hle).false
  have hfin_g : ∀ p ∈ idx, weakL2Raw N lo hi p.1 p.2 g ≠ ⊤ := fun p hp htop => by
    have hle := (Finset.single_le_sum (fun _ _ => bot_le) hp).trans hg2
    rw [htop, ENNReal.top_pow (by norm_num)] at hle; exact (ENNReal.ofReal_lt_top.trans_le hle).false
  have ha : ∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 f).toReal ^ 2 ≤ A ^ 2 := by
    have hsum : ENNReal.ofReal (∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 f).toReal ^ 2) =
        ∑ p ∈ idx, weakL2Raw N lo hi p.1 p.2 f ^ 2 := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun p hp => by rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin_f p hp)]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)).1 (hsum.le.trans hf2)
  have hb : ∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 g).toReal ^ 2 ≤ B ^ 2 := by
    have hsum : ENNReal.ofReal (∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 g).toReal ^ 2) =
        ∑ p ∈ idx, weakL2Raw N lo hi p.1 p.2 g ^ 2 := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun p hp => by rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin_g p hp)]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).1 (hsum.le.trans hg2)
  have hcs : ∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 f).toReal * (weakL2Raw N lo hi p.1 p.2 g).toReal ≤ A * B := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq idx
      (fun p => (weakL2Raw N lo hi p.1 p.2 f).toReal) (fun p => (weakL2Raw N lo hi p.1 p.2 g).toReal)
    have h2 : (∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 f).toReal * (weakL2Raw N lo hi p.1 p.2 g).toReal) ^ 2 ≤ (A * B) ^ 2 :=
      h1.trans (by rw [mul_pow]; exact mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg A))
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      Real.sqrt_sq (mul_nonneg hA hB)] at h3
    exact h3
  have hmink : ∑ p ∈ idx, ((weakL2Raw N lo hi p.1 p.2 f).toReal + (weakL2Raw N lo hi p.1 p.2 g).toReal) ^ 2 ≤ (A + B) ^ 2 := by
    have hexp : ∑ p ∈ idx, ((weakL2Raw N lo hi p.1 p.2 f).toReal + (weakL2Raw N lo hi p.1 p.2 g).toReal) ^ 2 =
        (∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 f).toReal ^ 2) +
        2 * (∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 f).toReal * (weakL2Raw N lo hi p.1 p.2 g).toReal) +
        (∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 g).toReal ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    rw [hexp]; nlinarith
  rw [hflat]
  calc ∑ p ∈ idx, weakL2Raw N lo hi p.1 p.2 (fun q => f q + g q) ^ 2
      ≤ ∑ p ∈ idx, (weakL2Raw N lo hi p.1 p.2 f + weakL2Raw N lo hi p.1 p.2 g) ^ 2 :=
        Finset.sum_le_sum fun p _ => pow_le_pow_left (weakL2Raw_add_exact hlo hf.1 hg.1) 2
    _ = ENNReal.ofReal (∑ p ∈ idx, ((weakL2Raw N lo hi p.1 p.2 f).toReal + (weakL2Raw N lo hi p.1 p.2 g).toReal) ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        exact Finset.sum_congr rfl fun p hp => by
          rw [ENNReal.ofReal_pow (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
            ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (hfin_f p hp), ENNReal.ofReal_toReal (hfin_g p hp)]
    _ ≤ ENNReal.ofReal ((A + B) ^ 2) := ENNReal.ofReal_le_ofReal hmink

/-- Exact subtraction bound for `HmLeRaw`: `HmLeRaw f A → HmLeRaw g B → HmLeRaw (f - g) (A + B)`. -/
lemma hmLeRaw_sub_exact {N lo hi : ℝ} (hlo : 0 < lo) {r : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : HmLeRaw N lo hi r f A) (hg : HmLeRaw N lo hi r g B) :
    HmLeRaw N lo hi r (fun q => f q - g q) (A + B) := by
  have hg' : HmLeRaw N lo hi r (fun q => (-1 : ℝ) * g q) B := by
    simpa only [abs_neg, abs_one, one_mul] using hmLeRaw_smul (-1 : ℝ) hB hg
  have h1 := hmLeRaw_add_exact hlo hA hB hf hg'
  have hrew : (fun q => f q + (-1 : ℝ) * g q) = fun q => f q - g q := funext fun _ => by ring
  rwa [hrew] at h1

/-- `HmLeRaw` depends only on `A ^ 2`, so `HmLeRaw ... A` implies `HmLeRaw ... |A|` and `HmLeRaw ... B` for `|A| ≤ B`. -/
lemma hmLeRaw_of_abs_le {N lo hi : ℝ} {r : ℕ} {f : ℝ × ℝ → ℝ} {A B : ℝ}
    (hAB : |A| ≤ B) (hf : HmLeRaw N lo hi r f A) : HmLeRaw N lo hi r f B := by
  refine ⟨hf.1, hf.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hB : 0 ≤ B := (abs_nonneg A).trans hAB
  calc A ^ 2 = |A| ^ 2 := (sq_abs A).symm
    _ ≤ B ^ 2 := pow_le_pow_left₀ (abs_nonneg A) hAB 2

/-- Construct an `EarlyParams` bundle from `earlylow_sym`, `earlyHighSol_*`, `coeffs_ok_high_hyp`,
and `coupLH_bounds`. -/
lemma exists_earlyParams (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr α₀ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) :
    Nonempty (EarlyParams ϱ hS cr Cr α₀ m hm) := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  obtain ⟨Cm_L, L0_low, hL0low_2, hCmL_nn, hlow⟩ := earlylow_sym ϱ hS cr Cr α₀ hcr hα₀ m hm
  obtain ⟨C_coup, hCcoup_pos, hcoup⟩ := coupLH_bounds hS.strip hm
  -- Gather all high-frequency thresholds at `C_lam_pow = 3000`, `C_B_pow = 1500`
  have hCLp : (0 : ℝ) ≤ 3000 := by norm_num
  have hCBp : (0 : ℝ) ≤ 1500 := by norm_num
  obtain ⟨Pw1, CE1, Qw1, hQw1_2, hCE1_nn, hwb1⟩ := earlyHighSol_weighted_bound ϱ hS (r := m - 1) (by omega) hCLp hCBp
  obtain ⟨Pw2, CE2, Qw2, hQw2_2, hCE2_nn, hwb2⟩ := earlyHighSol_weighted_bound ϱ hS (r := m) (by omega) hCLp hCBp
  obtain ⟨Papp, _, _, Qapp, hQapp_2, _, _, happ⟩ := earlyHighSol_approx_rates ϱ hS (r := m - 1) (by omega) hCLp hCBp
  obtain ⟨Pm1, Qm1, hQm1_2, hms1⟩ := earlyHighSol_mildSol_and_algebra ϱ hS (r := m - 1) (by omega) hCLp hCBp
  obtain ⟨Plin, Qlin, hQlin_2, hlin⟩ := earlyHighSol_linear ϱ hS (r := m - 1) (by omega) hCLp hCBp
  obtain ⟨Pref, Qref, hQref_2, href⟩ := earlyHighSol_refl ϱ hS (r := m - 1) (by omega) hCLp hCBp
  obtain ⟨Pcnt, Qcnt, hQcnt_2, hcnt⟩ := earlyHighSol_hmContOn ϱ hS (r := m - 1) (by omega) hCLp hCBp
  obtain ⟨Psub, Qsub, hQsub_2, hsub⟩ := earlyHighSol_sub_eq ϱ hS hm hCLp hCBp
  obtain ⟨Ptnd, Qtnd, hQtnd_2, htnd⟩ := earlyHighSol_unifHmTendsto ϱ hS (r := m - 1) (by omega) hCLp hCBp
  -- Combine constants cleanly
  set C_E : ℝ := max CE1 CE2
  have hCE_nn : 0 ≤ C_E := hCE1_nn.trans (le_max_left _ _)
  set C_0 : ℝ := max Cm_L C_E
  have hC0_nn : 0 ≤ C_0 := hCmL_nn.trans (le_max_left _ _)
  set P_hi : ℝ := max (max (max (max Pw1 Pw2) Papp) (max Pm1 Plin)) (max (max Pref Pcnt) (max Psub Ptnd))
  set Pm : ℝ := max P_hi (2 * C_0 + 4) + 2
  have hPm_pos : 0 < Pm := by linarith [le_max_right P_hi (2 * C_0 + 4)]
  have hPm_Phi : P_hi ≤ Pm := by linarith [le_max_left P_hi (2 * C_0 + 4)]
  have hPm_2C0 : 2 * C_0 + 6 ≤ Pm := by linarith [le_max_right P_hi (2 * C_0 + 4)]
  set Cm : ℝ := C_0 + 4
  set Q_hi : ℝ := max (max (max (max Qw1 Qw2) Qapp) (max Qm1 Qlin)) (max (max Qref Qcnt) (max Qsub Qtnd))
  set Q_min : ℝ := max Q_hi (8 * ((m + 1 : ℕ) : ℝ) ^ 3 * (C_coup + 1) + 2)
  have hQmin_2 : 2 ≤ Q_min := (by positivity : (0 : ℝ) ≤ 8 * ((m + 1 : ℕ) : ℝ) ^ 3 * (C_coup + 1)) |> fun h =>
    (by linarith : (2 : ℝ) ≤ 8 * ((m + 1 : ℕ) : ℝ) ^ 3 * (C_coup + 1) + 2).trans (le_max_right _ _)
  obtain ⟨L0_c, hL0c_2, hcoeffs⟩ := coeffs_ok_high_hyp hS cr Cr α₀ Q_min hcr hα₀ hQmin_2
  obtain ⟨L0_t, _, hlamf_56⟩ := tuned_lamf_ge_five_sixths hS
  set L₀ : ℝ := max (max L0_low L0_c) L0_t
  have hL0_2 : 2 ≤ L₀ := (hL0low_2.trans (le_max_left _ _)).trans (le_max_left _ _)
  -- Extract individual `P_min` and `Q_min` bounds once
  have hPw1 : Pw1 ≤ Pm := ((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hPm_Phi
  have hPw2 : Pw2 ≤ Pm := ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hPm_Phi
  have hPapp : Papp ≤ Pm := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hPm_Phi
  have hPm1 : Pm1 ≤ Pm := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hPm_Phi
  have hPlin : Plin ≤ Pm := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hPm_Phi
  have hPref : Pref ≤ Pm := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hPm_Phi
  have hPcnt : Pcnt ≤ Pm := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hPm_Phi
  have hPsub : Psub ≤ Pm := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hPm_Phi
  have hPtnd : Ptnd ≤ Pm := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hPm_Phi
  have hQ_all : ∀ {Qval : ℝ}, Q_min ≤ Qval →
      Qw1 ≤ Qval ∧ Qw2 ≤ Qval ∧ Qapp ≤ Qval ∧ Qm1 ≤ Qval ∧ Qlin ≤ Qval ∧ Qref ≤ Qval ∧ Qcnt ≤ Qval ∧ Qsub ≤ Qval ∧ Qtnd ≤ Qval := fun {Qval} hQ => by
    have hQh : Q_hi ≤ Qval := (le_max_left _ _).trans hQ
    exact ⟨((le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hQh,
      ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))).trans hQh,
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hQh,
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hQh,
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hQh,
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hQh,
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hQh,
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQh,
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hQh⟩
  -- Shared `hcoeffs_L0` proof helper
  have hcoeffs_ok : ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (cf : Coeffs),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → cf.OK cr Cr lv lamf →
      Q_min ≤ lv.Q ∧ 2 ≤ lv.Q ∧ lv.L ≤ lv.Q ∧ 0 < lv.h lamf ∧
      cf.s0 < lv.se lamf ∧ lv.se lamf < 0 ∧ lv.se lamf - cf.s0 ≤ lv.Q ^ 2 ∧
      ContinuousOn cf.lam (Icc cf.s0 (lv.se lamf)) ∧ ContinuousOn cf.B (Icc cf.s0 (lv.se lamf)) ∧
      AntitoneOn cf.lam (Icc cf.s0 (lv.se lamf)) ∧ AntitoneOn cf.B (Icc cf.s0 (lv.se lamf)) ∧
      (∀ s ∈ Icc cf.s0 (lv.se lamf), 0 < cf.lam s ∧ (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ)) ∧
      (∀ s ∈ Icc cf.s0 (lv.se lamf), 0 ≤ cf.B s ∧ cf.B s ≤ lv.Q ^ (1500 : ℝ)) ∧
      (∀ s ∈ Icc cf.s0 (lv.se lamf), 0 ≤ lv.omega lamf α₀ s ∧ lv.omega lamf α₀ s ≤ 1) ∧
      MonotoneOn (lv.omega lamf α₀) (Icc cf.s0 (lv.se lamf)) ∧
      lv.omega lamf α₀ (lv.se lamf) = 1 ∧
      (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf ∧
      2 * C_coup * lv.Q ^ (C_0 - Pm) ≤ 1 / 2 ∧
      4 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_coup * lv.Q ^ (2 * C_0 - Pm)) ≤ 1 / lv.Q ∧
      8 * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ lv.Q ∧
      2 ≤ lv.L ^ (Cm - Cm_L) := fun lv lamf q Pv cf hL hlv hT hcf => by
    have hL2 : 2 ≤ lv.L := hL0_2.trans hL
    have hc := hcoeffs lv lamf q Pv cf (((le_max_right _ _).trans (le_max_left _ _)).trans hL) hlv hT hcf
    have hlamf_lo : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * lamf := by
      have h56 := hlamf_56 lv.L lamf q Pv ((le_max_right _ _).trans hL) hT
      linarith
    have hQmin_le : Q_min ≤ lv.Q := hc.1
    have hQ2 : 2 ≤ lv.Q := hc.2.1
    have hQpos : 0 < lv.Q := by linarith
    have hQ1 : 1 ≤ lv.Q := by linarith
    have hQ_big : 8 * ((m + 1 : ℕ) : ℝ) ^ 3 * (C_coup + 1) + 2 ≤ lv.Q := (le_max_right _ _).trans hQmin_le
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 3 := by positivity
    have h8m : 8 * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ lv.Q := by nlinarith
    have hQ_pow_neg1 : lv.Q ^ (2 * C_0 - Pm) ≤ lv.Q ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have hQ_pow_neg1' : lv.Q ^ (C_0 - Pm) ≤ lv.Q ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have hQ_m2 : lv.Q ^ (-2 : ℝ) = (lv.Q * lv.Q)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQpos.le, Real.rpow_natCast, sq]
    have h2Ccoup_le : 4 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_coup) ≤ lv.Q := by nlinarith
    have hbd1 : 2 * C_coup * lv.Q ^ (C_0 - Pm) ≤ 1 / 2 := by
      calc 2 * C_coup * lv.Q ^ (C_0 - Pm)
          ≤ 2 * C_coup * (lv.Q * lv.Q)⁻¹ := by
            rw [← hQ_m2]; exact mul_le_mul_of_nonneg_left hQ_pow_neg1' (by positivity)
        _ = (2 * C_coup) / (lv.Q * lv.Q) := by rw [div_eq_mul_inv]
        _ ≤ lv.Q / (lv.Q * lv.Q) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by norm_cast; omega)
            nlinarith
        _ = 1 / lv.Q := by field_simp
        _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ2
    have hbd2 : 4 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_coup * lv.Q ^ (2 * C_0 - Pm)) ≤ 1 / lv.Q := by
      calc 4 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_coup * lv.Q ^ (2 * C_0 - Pm))
          ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_coup * (lv.Q * lv.Q)⁻¹) := by
            rw [← hQ_m2]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_pow_neg1 (by positivity)) (by positivity)
        _ = (4 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * C_coup)) / (lv.Q * lv.Q) := by ring
        _ ≤ lv.Q / (lv.Q * lv.Q) := div_le_div_of_nonneg_right h2Ccoup_le (by positivity)
        _ = 1 / lv.Q := by field_simp
    have hL_pow : 2 ≤ lv.L ^ (Cm - Cm_L) := by
      have hexp : (1 : ℝ) ≤ Cm - Cm_L := by
        have : Cm_L ≤ C_0 := le_max_left _ _
        dsimp [Cm]; linarith
      calc (2 : ℝ) ≤ lv.L := hL2
        _ = lv.L ^ (1 : ℝ) := (Real.rpow_one lv.L).symm
        _ ≤ lv.L ^ (Cm - Cm_L) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have hom_se : lv.omega lamf α₀ (lv.se lamf) = 1 := by
      unfold Level.omega
      have hmin : min (α₀ * lv.L) (lv.h lamf * (lv.se lamf - lv.se lamf)) = 0 := by
        rw [sub_self, mul_zero, min_eq_right (by positivity)]
      rw [hmin, neg_zero, Real.exp_zero]
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hom_se, hlamf_lo, hbd1, hbd2, h8m, hL_pow⟩
  refine ⟨⟨Cm_L, C_E, C_0, C_coup, Pm, Cm, L₀, hCmL_nn, hCE_nn, rfl, hCcoup_pos, hPm_pos, le_rfl, hL0_2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- `hlow_L0`
    intro lv lamf q Pv N Ap 𝒦 hL
    exact hlow lv lamf q Pv N Ap 𝒦 (((le_max_left _ _).trans (le_max_left _ _)).trans hL)
  · -- `hcoeffs_L0`
    intro lv lamf q Pv cf hL hlv hT hcf
    exact (hcoeffs_ok lv lamf q Pv cf hL hlv hT hcf).2
  · -- `hcoup_pt` via singleton `I' = {s}`
    intro N hN I ε hε pt hpt uL uH i hi s hs AL AH hAL hAH
      huL_per huL_cont huL_hm huL_low huH_per huH_cont huH_hm huH_high
    have hvol0 : (volume.restrict ({s} : Set ℝ)) = 0 := by simp
    exact hcoup hN (measurableSet_singleton s) hε
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact hpt.csm_bd s hs)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact hpt.cr_bd s hs)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact hpt.R_lin s hs)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact hpt.R_bd s hs)
      (fun p _ => by
        rw [hvol0]
        exact ⟨aestronglyMeasurable_zero_measure _, aestronglyMeasurable_zero_measure _,
          fun _ => aestronglyMeasurable_zero_measure _⟩)
      hi hAL hAH
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact huL_per)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact huL_cont)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact huL_hm)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact huL_low)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact huH_per)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact huH_cont)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact huH_hm)
      (fun τ hτ => by rw [mem_singleton_iff.1 hτ]; exact huH_high)
      s (mem_singleton s)
  · -- `hhigh_main`
    intro lv lamf q Pv N hN cf pt hL hlv hT hcf hpt F hF
    obtain ⟨hQmin, hQ2, _, _, hs_lt, _, hlen, hlam_c, hB_c, hlam_a, hB_a, hlam_all, hB_all,
      hom_01, hom_mono, hom_se, _, _, _, _, _⟩ := hcoeffs_ok lv lamf q Pv cf hL hlv hT hcf
    have hQa := hQ_all hQmin
    have hQpos : 0 < lv.Q := by linarith
    have hQ1 : 1 ≤ lv.Q := by linarith
    have hε : 0 ≤ lv.Q ^ (-Pm) := Real.rpow_nonneg hQpos.le _
    have hs : cf.s0 ≤ lv.se lamf := hs_lt.le
    have hlam_p : ∀ s ∈ Icc cf.s0 (lv.se lamf), 0 < cf.lam s := fun s h => (hlam_all s h).1
    have hom_nn : ∀ s ∈ Icc cf.s0 (lv.se lamf), 0 ≤ lv.omega lamf α₀ s := fun s h => (hom_01 s h).1
    -- Extract a uniform nonnegative bound `AF0` from `hF : Src (m - 1)`
    obtain ⟨AF0_raw, hF_whm0⟩ := hF.bdd
    set AF0 : ℝ := |AF0_raw|
    have hAF0 : 0 ≤ AF0 := abs_nonneg _
    have hF_whm0' : ∀ s ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (F s) (AF0 * lv.omega lamf α₀ s) := fun s hs_m =>
      hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_nn s hs_m)]) (hF_whm0 s hs_m)
    have hF_unif0 : ∀ s ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (F s) (AF0 * lv.omega lamf α₀ (lv.se lamf)) :=
      fun s hs_m => hmLeRaw_mono_bound (mul_nonneg hAF0 (hom_nn s hs_m))
        (by rw [hom_se, mul_one]; exact mul_le_of_le_one_right hAF0 (hom_01 s hs_m).2) (hF_whm0' s hs_m)
    have hAF0_unif : 0 ≤ AF0 * lv.omega lamf α₀ (lv.se lamf) := by rw [hom_se, mul_one]; exact hAF0
    have hpt_m := pt.toRawPertOK hε hpt
    have hpt_m1 := rawPertOK_zero_mono (Nat.sub_le m 1) hpt_m
    have hcanon1 := canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt
      hAF0_unif hF.cont hF_unif0 hF.meas
    -- Weighted bound at order `m - 1` (and order `m` below)
    have hwhm_m1 : ∀ (AF : ℝ), 0 ≤ AF →
        WHmLe N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F AF →
        WHmLe N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀)
          (canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F) (lv.Q ^ C_E * AF) := fun AF hAF hFA => by
      have hFu : ∀ s ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (F s) (AF * lv.omega lamf α₀ (lv.se lamf)) :=
        fun s hs_m => hmLeRaw_mono_bound (mul_nonneg hAF (hom_nn s hs_m))
          (by rw [hom_se, mul_one]; exact mul_le_of_le_one_right hAF (hom_01 s hs_m).2) (hFA s hs_m)
      have hAFu : 0 ≤ AF * lv.omega lamf α₀ (lv.se lamf) := by rw [hom_se, mul_one]; exact hAF
      have hc1 := canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt hAFu hF.cont hFu hF.meas
      intro s hs_m
      rw [hc1]
      have h1 := hwb1 hN hQa.1 hPw1 hs hlen hlam_a hB_a hlam_all hB_all hom_nn hom_mono
        hpt_m1 hAF hF.cont hFA hF.meas hlam_c hB_c hlam_p hFu hAFu s hs_m
      have hQle : lv.Q ^ CE1 ≤ lv.Q ^ C_E := Real.rpow_le_rpow_of_exponent_le hQ1 (le_max_left _ _)
      exact hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) hAF) (hom_nn s hs_m))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQle hAF) (hom_nn s hs_m)) h1
    have hwhm_m : ∀ (AF : ℝ), 0 ≤ AF →
        WHmLe N S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F AF →
        WHmLe N S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀)
          (canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F) (lv.Q ^ C_E * AF) := fun AF hAF hFA => by
      have hFu : ∀ s ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P m (F s) (AF * lv.omega lamf α₀ (lv.se lamf)) :=
        fun s hs_m => hmLeRaw_mono_bound (mul_nonneg hAF (hom_nn s hs_m))
          (by rw [hom_se, mul_one]; exact mul_le_of_le_one_right hAF (hom_01 s hs_m).2) (hFA s hs_m)
      have hAFu : 0 ≤ AF * lv.omega lamf α₀ (lv.se lamf) := by rw [hom_se, mul_one]; exact hAF
      have hc2 := canonHighSol_eq_earlyHighSol_m ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt hAFu hF.cont hFu hF.meas
      intro s hs_m
      rw [hc2]
      have h1 := hwb2 hN hQa.2.1 hPw2 hs hlen hlam_a hB_a hlam_all hB_all hom_nn hom_mono
        hpt_m hAF hF.cont hFA hF.meas hlam_c hB_c hlam_p hFu hAFu s hs_m
      have hQle : lv.Q ^ CE2 ≤ lv.Q ^ C_E := Real.rpow_le_rpow_of_exponent_le hQ1 (le_max_right _ _)
      exact hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) hAF) (hom_nn s hs_m))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQle hAF) (hom_nn s hs_m)) h1
    -- `earlyHighSol_approx_rates` gives `ContinuousOn`, `PerX`, `f s₀ = 0`
    obtain ⟨_, _, hcp_app, hzero_app, _, _, _⟩ := happ hN hQa.2.2.1 hPapp hs hlen hlam_a hB_a hlam_all hB_all
      hom_nn hom_mono hpt_m1 hAF0 hF.cont hF_whm0' hF.meas hlam_c hB_c hlam_p hF_unif0 hAF0_unif
    -- `earlyHighSol_mildSol_and_algebra`
    obtain ⟨hm_meas, hm_modes, hm_eq⟩ := hms1 hN hQa.2.2.2.1 hPm1 hs hlen hlam_a hB_a hlam_all hB_all
      hom_nn hom_mono hpt_m1 hAF0 hF.per hF.cont hF_whm0' hF.meas hlam_c hB_c hlam_p hF_unif0 hAF0_unif
    -- `earlyHighSol_hmContOn`
    have hmsub : (m - 1) + 1 = m := by omega
    have hpt_succ : RawPertOK S.P.lo S.P.hi N ((m - 1) + 1) (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm))
        pt.csm pt.cr (fun _ _ _ => 0) := by
      rw [hmsub]; exact hpt_m
    have hcont_unif := hcnt hN hQa.2.2.2.2.2.2.1 hPcnt hs hlen hlam_a hB_a hlam_all hB_all
      hom_nn hom_mono hpt_succ hAF0 hF.cont hF_whm0' hF.meas hlam_c hB_c hlam_p hF_unif0 hAF0_unif
    have hcanon_succ : canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F =
        earlyHighSol ϱ hS hN (by omega : 3 ≤ m - 1) hs hlam_c hB_c hlam_p
          (rawPertOK_zero_mono (Nat.le_succ (m - 1)) hpt_succ) hAF0_unif hF.cont hF_unif0 hF.meas :=
      hcanon1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- `Src (m - 1)`
      refine ⟨fun s hs_m => ?_, fun s hs_m => ?_, fun q hq => ?_, lv.Q ^ C_E * AF0, hwhm_m1 AF0 hAF0 hF_whm0'⟩
      · rw [hcanon1]; exact (hcp_app s hs_m).2
      · rw [hcanon1]; exact (hcp_app s hs_m).1
      · rw [hcanon1]; exact hm_meas q hq
    · -- `HmContOn (m - 1)`
      intro s₁ hs₁ δ hδ
      obtain ⟨η, hη, hη_bd⟩ := hcont_unif δ hδ
      refine ⟨η, hη, fun s hs_m hdist => ?_⟩
      rw [hcanon_succ]; exact hη_bd s hs_m s₁ hs₁ hdist
    · -- `HighFreq`
      intro s hs_m
      rw [hcanon1]
      exact highFreq_of_cylModes_zero hN (hm_modes s hs_m)
    · -- `f cf.s0 = 0`
      intro p _; rw [hcanon1]; exact hzero_app p
    · -- Exact projected high-frequency mild equation
      intro s hs_m p hp
      rw [hcanon1]
      exact hm_eq s hs_m p hp
    · -- Weighted `H^i` bound for `i ∈ {m - 1, m}`
      intro i AF hi hAF hFA
      rcases hi with rfl | rfl
      · exact hwhm_m1 AF hAF hFA
      · exact hwhm_m AF hAF hFA
  · -- `hhigh_lin`
    intro lv lamf q Pv N hN cf pt hL hlv hT hcf hpt F₁ F₂ t hF₁ hF₂ s hs_m p
    obtain ⟨hQmin, hQ2, _, _, hs_lt, _, hlen, hlam_c, hB_c, hlam_a, hB_a, hlam_all, hB_all,
      hom_01, _, _, _, _, _, _, _⟩ := hcoeffs_ok lv lamf q Pv cf hL hlv hT hcf
    have hQa := hQ_all hQmin
    have hQpos : 0 < lv.Q := by linarith
    have hε : 0 ≤ lv.Q ^ (-Pm) := Real.rpow_nonneg hQpos.le _
    have hs : cf.s0 ≤ lv.se lamf := hs_lt.le
    have hlam_p : ∀ τ ∈ Icc cf.s0 (lv.se lamf), 0 < cf.lam τ := fun τ h => (hlam_all τ h).1
    obtain ⟨A1_raw, hF1_w⟩ := hF₁.bdd; obtain ⟨A2_raw, hF2_w⟩ := hF₂.bdd
    set A1 : ℝ := |A1_raw|; set A2 : ℝ := |A2_raw|
    have hA1 : 0 ≤ A1 := abs_nonneg _; have hA2 : 0 ≤ A2 := abs_nonneg _
    have hF1_hm : ∀ τ ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (F₁ τ) A1 := fun τ hτ =>
      hmLeRaw_of_abs_le (by
        rw [abs_mul, abs_of_nonneg (hom_01 τ hτ).1]
        exact mul_le_of_le_one_right hA1 (hom_01 τ hτ).2) (hF1_w τ hτ)
    have hF2_hm : ∀ τ ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (F₂ τ) A2 := fun τ hτ =>
      hmLeRaw_of_abs_le (by
        rw [abs_mul, abs_of_nonneg (hom_01 τ hτ).1]
        exact mul_le_of_le_one_right hA2 (hom_01 τ hτ).2) (hF2_w τ hτ)
    have hF12_c : ∀ τ ∈ Icc cf.s0 (lv.se lamf), ContinuousOn (fun a => F₁ τ a + t * F₂ τ a) (univ ×ˢ S.P.E) :=
      fun τ hτ => (hF₁.cont τ hτ).add (continuousOn_const.mul (hF₂.cont τ hτ))
    have hF12_hm : ∀ τ ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (fun a => F₁ τ a + t * F₂ τ a) (A1 + |t| * A2) :=
      fun τ hτ => hmLeRaw_add_exact hlo hA1 (mul_nonneg (abs_nonneg t) hA2) (hF1_hm τ hτ)
        (hmLeRaw_smul t hA2 (hF2_hm τ hτ))
    have hF12_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
        AEStronglyMeasurable (fun τ => F₁ τ q + t * F₂ τ q) (volume.restrict (Icc cf.s0 (lv.se lamf))) :=
      fun q hq => (hF₁.meas q hq).add ((hF₂.meas q hq).const_mul t)
    have hpt_m1 := rawPertOK_zero_mono (Nat.sub_le m 1) (pt.toRawPertOK hε hpt)
    rw [canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt (by positivity) hF12_c hF12_hm hF12_m,
      canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt hA1 hF₁.cont hF1_hm hF₁.meas,
      canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt hA2 hF₂.cont hF2_hm hF₂.meas]
    exact hlin hN hQa.2.2.2.2.1 hPlin hs hlen hlam_a hB_a hlam_all hB_all hlam_c hB_c hlam_p
      hpt_m1 hA1 hA2 hF₁.cont hF1_hm hF₁.meas hF₂.cont hF2_hm hF₂.meas t (by positivity) hF12_c hF12_hm hF12_m s hs_m p
  · -- `hhigh_projH`
    intro lv lamf q Pv N hN cf pt hL hlv hT hcf hpt F hF
    obtain ⟨_, hQ2, _, _, hs_lt, _, _, hlam_c, hB_c, _, _, hlam_all, _, hom_01, _, _, _, _, _, _, _⟩ :=
      hcoeffs_ok lv lamf q Pv cf hL hlv hT hcf
    have hQpos : 0 < lv.Q := by linarith
    have hε : 0 ≤ lv.Q ^ (-Pm) := Real.rpow_nonneg hQpos.le _
    have hs : cf.s0 ≤ lv.se lamf := hs_lt.le
    have hlam_p : ∀ τ ∈ Icc cf.s0 (lv.se lamf), 0 < cf.lam τ := fun τ h => (hlam_all τ h).1
    obtain ⟨A_raw, hF_w⟩ := hF.bdd
    set AF : ℝ := |A_raw|
    have hAF : 0 ≤ AF := abs_nonneg _
    have hF_hm : ∀ τ ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (F τ) AF := fun τ hτ =>
      hmLeRaw_of_abs_le (by
        rw [abs_mul, abs_of_nonneg (hom_01 τ hτ).1]
        exact mul_le_of_le_one_right hAF (hom_01 τ hτ).2) (hF_w τ hτ)
    have hbas : ∀ τ ∈ Icc cf.s0 (lv.se lamf),
        ContinuousOn (projH N (F τ)) (univ ×ˢ S.P.E) ∧
        HmLe N S.P (m - 1) (projH N (F τ)) (((m - 1 + 1 : ℕ) : ℝ) * AF) := fun τ hτ => by
      have hb := projLH_basic hlo hlt hN (by omega : 2 ≤ m - 1) hAF (hF.per τ hτ) (hF.cont τ hτ) (hF_hm τ hτ)
      exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩
    have hFH_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
        AEStronglyMeasurable (fun τ => projH N (F τ) q) (volume.restrict (Icc cf.s0 (lv.se lamf))) := fun q hq =>
      (aestronglyMeasurable_projLH hS.strip hN (by omega : 2 ≤ m - 1) measurableSet_Icc
        (fun τ hτ => ⟨AF, hAF, hF.per τ hτ, hF.cont τ hτ, hF_hm τ hτ⟩) hF.meas hq).2
    rw [canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt (by positivity)
        (fun τ hτ => (hbas τ hτ).1) (fun τ hτ => (hbas τ hτ).2) hFH_m,
      canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt hAF hF.cont hF_hm hF.meas]
    exact earlyHighSol_projH_forcing_eq ϱ hS hN (by omega) hs hlam_c hB_c hlam_p _ hAF (by positivity)
      hF.per hF.cont hF_hm hF.meas (fun τ hτ => (hbas τ hτ).1) (fun τ hτ => (hbas τ hτ).2) hFH_m
  · -- `hhigh_refl`
    intro lv lamf q Pv N hN cf pt hL hlv hT hcf hpt hodd F hF s hs_m p
    obtain ⟨hQmin, hQ2, _, _, hs_lt, _, hlen, hlam_c, hB_c, hlam_a, hB_a, hlam_all, hB_all,
      hom_01, _, _, _, _, _, _, _⟩ := hcoeffs_ok lv lamf q Pv cf hL hlv hT hcf
    have hQa := hQ_all hQmin
    have hQpos : 0 < lv.Q := by linarith
    have hε : 0 ≤ lv.Q ^ (-Pm) := Real.rpow_nonneg hQpos.le _
    have hs : cf.s0 ≤ lv.se lamf := hs_lt.le
    have hlam_p : ∀ τ ∈ Icc cf.s0 (lv.se lamf), 0 < cf.lam τ := fun τ h => (hlam_all τ h).1
    obtain ⟨A_raw, hF_w⟩ := hF.bdd
    set AF : ℝ := |A_raw|
    have hAF : 0 ≤ AF := abs_nonneg _
    have hF_hm : ∀ τ ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (F τ) AF := fun τ hτ =>
      hmLeRaw_of_abs_le (by
        rw [abs_mul, abs_of_nonneg (hom_01 τ hτ).1]
        exact mul_le_of_le_one_right hAF (hom_01 τ hτ).2) (hF_w τ hτ)
    have hpt_m1 := rawPertOK_zero_mono (Nat.sub_le m 1) (pt.toRawPertOK hε hpt)
    rw [canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt hAF
        (fun τ hτ => continuousOn_reflFnRaw (hF.cont τ hτ))
        (fun τ hτ => hmLeRaw_reflFnRaw (hF.per τ hτ) (hF_hm τ hτ))
        (fun q hq => (hF.meas (-q) (symE_neg_mem hq)).neg),
      canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt hAF hF.cont hF_hm hF.meas]
    exact href hN hQa.2.2.2.2.2.1 hPref hs hlen hlam_a hB_a hlam_all hB_all hlam_c hB_c hlam_p
      hpt_m1 hodd hAF hF.per hF.cont hF_hm hF.meas s hs_m p
  · -- `hhigh_sub`
    intro lv lamf q Pv N hN cf pt₁ pt₂ hL hlv hT hcf hpt₁ hpt₂ F₁ F₂ ΔF hF₁ hF₂ hΔF
    dsimp only
    intro hΔeq s hs_m p hp
    obtain ⟨hQmin, hQ2, _, _, hs_lt, _, hlen, hlam_c, hB_c, hlam_a, hB_a, hlam_all, hB_all,
      hom_01, _, _, _, _, _, _, _⟩ := hcoeffs_ok lv lamf q Pv cf hL hlv hT hcf
    have hQa := hQ_all hQmin
    have hQpos : 0 < lv.Q := by linarith
    have hε : 0 ≤ lv.Q ^ (-Pm) := Real.rpow_nonneg hQpos.le _
    have hs : cf.s0 ≤ lv.se lamf := hs_lt.le
    have hlam_p : ∀ τ ∈ Icc cf.s0 (lv.se lamf), 0 < cf.lam τ := fun τ h => (hlam_all τ h).1
    obtain ⟨A1_raw, hF1_w⟩ := hF₁.bdd; obtain ⟨A2_raw, hF2_w⟩ := hF₂.bdd; obtain ⟨AΔ_raw, hFΔ_w⟩ := hΔF.bdd
    set A1 : ℝ := |A1_raw|; set A2 : ℝ := |A2_raw|; set AΔ : ℝ := |AΔ_raw|
    have hA1 : 0 ≤ A1 := abs_nonneg _; have hA2 : 0 ≤ A2 := abs_nonneg _; have hAΔ : 0 ≤ AΔ := abs_nonneg _
    have hF1_hm : ∀ τ ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (F₁ τ) A1 := fun τ hτ =>
      hmLeRaw_of_abs_le (by
        rw [abs_mul, abs_of_nonneg (hom_01 τ hτ).1]
        exact mul_le_of_le_one_right hA1 (hom_01 τ hτ).2) (hF1_w τ hτ)
    have hF2_hm : ∀ τ ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P m (F₂ τ) A2 := fun τ hτ =>
      hmLeRaw_of_abs_le (by
        rw [abs_mul, abs_of_nonneg (hom_01 τ hτ).1]
        exact mul_le_of_le_one_right hA2 (hom_01 τ hτ).2) (hF2_w τ hτ)
    have hFΔ_hm : ∀ τ ∈ Icc cf.s0 (lv.se lamf), HmLe N S.P (m - 1) (ΔF τ) AΔ := fun τ hτ =>
      hmLeRaw_of_abs_le (by
        rw [abs_mul, abs_of_nonneg (hom_01 τ hτ).1]
        exact mul_le_of_le_one_right hAΔ (hom_01 τ hτ).2) (hFΔ_w τ hτ)
    have hpt1_m1 := rawPertOK_zero_mono (Nat.sub_le m 1) (pt₁.toRawPertOK hε hpt₁)
    have hpt2_m := pt₂.toRawPertOK hε hpt₂
    have heq1 := canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt₁ hA1 hF₁.cont hF1_hm hF₁.meas
    have heq2 := canonHighSol_eq_earlyHighSol_m ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt₂ hA2 hF₂.cont hF2_hm hF₂.meas
    have heqΔ := canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs hlam_c hB_c hlam_p hε hpt₁ hAΔ hΔF.cont hFΔ_hm hΔF.meas
    rw [heq1, heq2, heqΔ]
    rw [heq2] at hΔeq
    exact hsub hN hQa.2.2.2.2.2.2.2.1 hPsub hs hlen hlam_a hB_a hlam_all hB_all hlam_c hB_c hlam_p
      hpt1_m1 hpt2_m hA1 hA2 hAΔ hF₁.cont hF1_hm hF₁.meas hF₂.cont hF2_hm hF₂.meas
      hΔF.cont hFΔ_hm hΔF.meas hΔeq s hs_m p hp
  · -- `hhigh_tend`
    intro lv lamf q Pv N hN hL hlv hT cn cf ptn pt Fn F AF hcn_ok hcf_ok hctend hptn_ok hpt_ok hptend
      hAF hFn_all hF_src hF_hm hF_tend
    obtain ⟨hQmin, hQ2, _, _, hs_lt, _, hlen, hlam_c, hB_c, hlam_a, hB_a, hlam_all, hB_all,
      _, _, _, _, _, _, _, _⟩ := hcoeffs_ok lv lamf q Pv cf hL hlv hT hcf_ok
    have hcn_c := fun n => hcoeffs_ok lv lamf q Pv (cn n) hL hlv hT (hcn_ok n)
    have hQa := hQ_all hQmin
    have hQpos : 0 < lv.Q := by linarith
    have hε : 0 ≤ lv.Q ^ (-Pm) := Real.rpow_nonneg hQpos.le _
    have hlam_p : ∀ τ ∈ Icc cf.s0 (lv.se lamf), 0 < cf.lam τ := fun τ h => (hlam_all τ h).1
    have hlamn_p : ∀ n, ∀ τ ∈ Icc (cn n).s0 (lv.se lamf), 0 < (cn n).lam τ := fun n τ h =>
      ((hcn_c n).2.2.2.2.2.2.2.2.2.2.2.1 τ h).1
    have hmsub : (m - 1) + 1 = m := by omega
    have hpt_succ : RawPertOK S.P.lo S.P.hi N ((m - 1) + 1) (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm))
        pt.csm pt.cr (fun _ _ _ => 0) := by
      rw [hmsub]; exact pt.toRawPertOK hε hpt_ok
    have hF_hm_succ : ∀ s ∈ Icc cf.s0 (lv.se lamf), HmLeRaw (N : ℝ) S.P.lo S.P.hi ((m - 1) + 1) (F s) AF := by
      rw [hmsub]; exact hF_hm
    have hptn_m1 : ∀ n, RawPertOK S.P.lo S.P.hi N (m - 1) (Icc (cn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm))
        (ptn n).csm (ptn n).cr (fun _ _ _ => 0) := fun n =>
      rawPertOK_zero_mono (Nat.sub_le m 1) ((ptn n).toRawPertOK hε (hptn_ok n))
    have hmain := htnd hN hQa.2.2.2.2.2.2.2.2 hPtnd hs_lt
      (fun n => (hcn_c n).2.2.2.2.1) hlen (fun n => (hcn_c n).2.2.2.2.2.2.1) hctend.1
      hlam_a hB_a hlam_all hB_all hlam_c hB_c hlam_p
      (fun n => (hcn_c n).2.2.2.2.2.2.2.2.2.1) (fun n => (hcn_c n).2.2.2.2.2.2.2.2.2.2.1)
      (fun n => (hcn_c n).2.2.2.2.2.2.2.2.2.2.2.1) (fun n => (hcn_c n).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun n => (hcn_c n).2.2.2.2.2.2.2.1) (fun n => (hcn_c n).2.2.2.2.2.2.2.2.1) hlamn_p
      (fun δ hδ => by
        obtain ⟨n₀, hn₀⟩ := hctend.2 δ hδ
        exact ⟨n₀, fun n hn τ hτ => ⟨((hn₀ n hn).1 τ hτ).1, ((hn₀ n hn).1 τ hτ).2.1⟩⟩)
      hpt_succ hptn_m1
      (fun δ hδ => by
        obtain ⟨n₀, hn₀⟩ := hptend.1 δ hδ
        refine ⟨n₀, fun n hn τ hτ => ⟨(hn₀ n hn τ hτ).1.2, (hn₀ n hn τ hτ).2⟩⟩)
      hAF hF_src.cont hF_hm_succ hF_src.meas
      (fun n => (hFn_all n).1.cont) (fun n => (hFn_all n).2) (fun n => (hFn_all n).1.meas)
      hF_tend
    have heq_f : canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) cf pt F =
        earlyHighSol ϱ hS hN (by omega : 3 ≤ m - 1) hs_lt.le hlam_c hB_c hlam_p
          (rawPertOK_zero_mono (Nat.le_succ (m - 1)) hpt_succ) hAF hF_src.cont
          (fun s hsm => hmLeRaw_mono_order (Nat.le_succ (m - 1)) (hF_hm_succ s hsm)) hF_src.meas :=
      canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm hs_lt.le hlam_c hB_c hlam_p hε hpt_ok hAF hF_src.cont
        (fun s hsm => hmLeRaw_mono_order (Nat.sub_le m 1) (hF_hm s hsm)) hF_src.meas
    have heq_fn : ∀ n, canonHighSol ϱ hS hN hm (lv.se lamf) (lv.Q ^ (-Pm)) (cn n) (ptn n) (Fn n) =
        earlyHighSol ϱ hS hN (by omega : 3 ≤ m - 1) (hcn_c n).2.2.2.2.1.le
          (hcn_c n).2.2.2.2.2.2.2.1 (hcn_c n).2.2.2.2.2.2.2.2.1 (hlamn_p n) (hptn_m1 n) hAF
          (hFn_all n).1.cont (hFn_all n).2 (hFn_all n).1.meas := fun n =>
      canonHighSol_eq_earlyHighSol_m1 ϱ hS hN hm (hcn_c n).2.2.2.2.1.le
        (hcn_c n).2.2.2.2.2.2.2.1 (hcn_c n).2.2.2.2.2.2.2.2.1 (hlamn_p n) hε (hptn_ok n) hAF
        (hFn_all n).1.cont (hFn_all n).2 (hFn_all n).1.meas
    intro ε hε_pos
    obtain ⟨n₀, hn₀⟩ := hmain ε hε_pos
    refine ⟨n₀, fun n hn τ hτ => ?_⟩
    dsimp only; rw [heq_fn n, heq_f]
    exact hn₀ n hn τ hτ

/-! ### Section 3: Neumann Iteration `earlyIter`, `earlySolCore`, & Clause (1) -/

/-- Bundled level/family context for a fixed `(lv, lamf, N, Ap, 𝒦, SolL)`. -/
structure EarlyCtx (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr α₀ : ℝ) (m : ℕ) (hm : 8 ≤ m) (ep : EarlyParams ϱ hS cr Cr α₀ m hm) where
  lv : Level
  lamf : ℝ
  q : ℝ → ℝ
  Pv : ℝ → ℝ
  N : ℕ
  Ap : Finset ℕ
  𝒦 : Set Coeffs
  hL : ep.L₀ ≤ lv.L
  hlv : LevelOK lv
  hT : Tuned S lv.L lamf q Pv
  hN : 1 ≤ N
  hAp : ApOK S lv lamf N Ap
  h𝒦 : ∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf
  hcomp : Coeffs.Compact (lv.se lamf) 𝒦
  SolL : Coeffs → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ
  hSolL_refl : ∀ cf F α β s p,
    reflFnRaw (SolL cf F α β s) p = SolL cf (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s p
  hSolL_main : ∀ cf ∈ 𝒦, ∀ (F F' : ℝ → ℝ × ℝ → ℝ) (α β α' β' : ℕ → ℝ),
    Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
    Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F' →
    (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (F s) ∧ LowFreq N S.P (F' s)) →
    (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      SolL cf (fun s p => F s p + t * F' s p) (fun n => α n + t * α' n)
        (fun n => β n + t * β' n) s p = SolL cf F α β s p + t * SolL cf F' α' β' s p) ∧
    Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (SolL cf F α β) ∧
    (∀ s₁ ∈ Icc cf.s0 (lv.se lamf), ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc cf.s0 (lv.se lamf), |s - s₁| < δ →
      HmLe N S.P (m - 1) (fun p => SolL cf F α β s p - SolL cf F α β s₁ p) ε) ∧
    (∀ s ∈ Icc cf.s0 (lv.se lamf), LowFreq N S.P (SolL cf F α β s)) ∧
    MildSol S.P (Icc cf.s0 (lv.se lamf))
      (fun s f p => flatL ϱ S.P (cf.lam s) (cf.B s) f p + F s p) (SolL cf F α β) ∧
    ProjEq S lamf N Ap (SolL cf F α β (lv.se lamf)) α β ∧
    ∀ (i : ℕ) (A₁ A₂ : ℝ), 2 ≤ i → i ≤ m → 0 ≤ A₁ → 0 ≤ A₂ →
      WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ →
      HmLe N S.P 0 (ranP S lamf N Ap α β) A₂ →
      WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (SolL cf F α β)
        (lv.Q ^ ep.Cm_L * (A₁ + A₂)) ∧
      HmLe N S.P i (fun p => SolL cf F α β (lv.se lamf) p - liftZ S lamf N Ap α β p)
        (lv.Q ^ ep.Cm_L * A₁ + lv.L ^ ep.Cm_L / lv.Q * A₂)
  hSolL_tend : ∀ (cn : ℕ → Coeffs) (cf : Coeffs) (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
    (αn βn : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (i : ℕ) (A : ℝ),
    (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf → 3 ≤ i → i ≤ m → 0 ≤ A →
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
      (fun n τ => SolL (cn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (lv.se lamf) τ))
      (fun τ => SolL cf F α β (timeI cf.s0 (lv.se lamf) τ))

section Neumann

variable {ϱ : GevreyBump} {S : Shear} {c C : ℝ} {hS : GoodShear S c C}
  {cr Cr α₀ : ℝ} {m : ℕ} {hm : 8 ≤ m} {ep : EarlyParams ϱ hS cr Cr α₀ m hm}

/-- Contraction ratio `ρ := 2 * C_coup * Q^{C_0 - Pm} ≤ 1/2`. -/
def earlyRho (ep : EarlyParams ϱ hS cr Cr α₀ m hm) (lv : Level) : ℝ :=
  2 * ep.C_coup * lv.Q ^ (ep.C_0 - ep.Pm)

/-- Neumann-series iterate `(uL k, uH k)` (`sqg.tex` lines 1933–1941). -/
def earlyIter (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep) (cf : Coeffs) (pt : RawEarlyPert)
    (F : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ) : ℕ → (ℝ → ℝ × ℝ → ℝ) × (ℝ → ℝ × ℝ → ℝ)
  | 0 =>
    (ctx.SolL cf (fun s => projL ctx.N (F s)) α β,
     canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
       (fun s => projH ctx.N (F s)))
  | k + 1 =>
    let prev := earlyIter ctx cf pt F α β k
    (ctx.SolL cf (coupL ctx.N pt.csm pt.cr pt.R prev.1 prev.2) (fun _ => 0) (fun _ => 0),
     canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
       (coupH ctx.N pt.csm pt.cr pt.R prev.1 prev.2))

/-- Low-frequency Neumann series `∑' k, uL k`. -/
def earlySolL (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep) (cf : Coeffs) (pt : RawEarlyPert)
    (F : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ, (earlyIter ctx cf pt F α β k).1 s p

/-- High-frequency Neumann series `∑' k, uH k`. -/
def earlySolH (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep) (cf : Coeffs) (pt : RawEarlyPert)
    (F : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ, (earlyIter ctx cf pt F α β k).2 s p

/-- Full all-frequency Neumann-series solution `earlySolL + earlySolH`. -/
def earlySolCore (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep) (cf : Coeffs) (pt : RawEarlyPert)
    (F : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  earlySolL ctx cf pt F α β s p + earlySolH ctx cf pt F α β s p

/-- Helper: `Src (m - 1)` + `LowFreq`/`HighFreq` + `WHmLe i` for `projL F` and `projH F`. -/
lemma projLH_src_and_whm (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {F : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F) :
    let FL := fun s => projL ctx.N (F s)
    let FH := fun s => projH ctx.N (F s)
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) FL ∧
    (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (FL s)) ∧
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) FH ∧
    (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (FH s)) ∧
    (∀ (i : ℕ) (A : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ A →
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A →
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) FL (((m + 1 : ℕ) : ℝ) * A) ∧
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) FH (((m + 1 : ℕ) : ℝ) * A)) := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨A0_raw, hF_w0⟩ := hF.bdd
  set A0 : ℝ := |A0_raw|
  have hA0 : 0 ≤ A0 := abs_nonneg _
  have hF_hm0 : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HmLe ctx.N S.P (m - 1) (F s) (A0 * ctx.lv.omega ctx.lamf α₀ s) :=
    fun s hs => hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hF_w0 s hs)
  have hmeas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      AEStronglyMeasurable (fun s => projL ctx.N (F s) q) (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) ∧
      AEStronglyMeasurable (fun s => projH ctx.N (F s) q) (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) :=
    fun q hq => aestronglyMeasurable_projLH hS.strip ctx.hN (by omega : 2 ≤ m - 1) measurableSet_Icc
      (fun s hs => ⟨A0 * ctx.lv.omega ctx.lamf α₀ s, mul_nonneg hA0 (hom_01 s hs).1, hF.per s hs, hF.cont s hs, hF_hm0 s hs⟩)
      hF.meas hq
  have hbas0 : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      PerX ctx.N (projL ctx.N (F s)) ∧ ContinuousOn (projL ctx.N (F s)) (univ ×ˢ S.P.E) ∧
      HmLe ctx.N S.P (m - 1) (projL ctx.N (F s)) (((m + 1 : ℕ) : ℝ) * A0 * ctx.lv.omega ctx.lamf α₀ s) ∧
      LowFreq ctx.N S.P (projL ctx.N (F s)) ∧
      PerX ctx.N (projH ctx.N (F s)) ∧ ContinuousOn (projH ctx.N (F s)) (univ ×ˢ S.P.E) ∧
      HmLe ctx.N S.P (m - 1) (projH ctx.N (F s)) (((m + 1 : ℕ) : ℝ) * A0 * ctx.lv.omega ctx.lamf α₀ s) ∧
      HighFreq ctx.N S.P (projH ctx.N (F s)) := fun s hs => by
    have hnn := mul_nonneg hA0 (hom_01 s hs).1
    have hb := projLH_basic hlo hlt ctx.hN (by omega : 2 ≤ m - 1) hnn (hF.per s hs) (hF.cont s hs) (hF_hm0 s hs)
    have hfi := projLH_freq_and_idem hS.strip ctx.hN (by omega : 2 ≤ m - 1) hnn (hF.per s hs) (hF.cont s hs) (hF_hm0 s hs)
    have hle : ((m - 1 + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m - 1 + 1 ≤ m + 1)
    have hle1 : ((m - 1 + 1 : ℕ) : ℝ) * (A0 * ctx.lv.omega ctx.lamf α₀ s) ≤
        ((m + 1 : ℕ) : ℝ) * A0 * ctx.lv.omega ctx.lamf α₀ s := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle hnn
    exact ⟨hb.1, hb.2.1, hmLeRaw_mono_bound (by positivity) hle1 hb.2.2.1, hfi.1,
      hb.2.2.2.1, hb.2.2.2.2.1, hmLeRaw_mono_bound (by positivity) hle1 hb.2.2.2.2.2.1, hfi.2.1⟩
  refine ⟨⟨fun s hs => (hbas0 s hs).1, fun s hs => (hbas0 s hs).2.1, fun q hq => (hmeas q hq).1,
      ⟨((m + 1 : ℕ) : ℝ) * A0, fun s hs => (hbas0 s hs).2.2.1⟩⟩,
    fun s hs => (hbas0 s hs).2.2.2.1,
    ⟨fun s hs => (hbas0 s hs).2.2.2.2.1, fun s hs => (hbas0 s hs).2.2.2.2.2.1, fun q hq => (hmeas q hq).2,
      ⟨((m + 1 : ℕ) : ℝ) * A0, fun s hs => (hbas0 s hs).2.2.2.2.2.2.1⟩⟩,
    fun s hs => (hbas0 s hs).2.2.2.2.2.2.2, ?_⟩
  intro i A hi hA hFA
  have hle : ((i + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ m + 1)
  constructor <;> (
    intro s hs
    have hnn := mul_nonneg hA (hom_01 s hs).1
    have hb := projLH_basic hlo hlt ctx.hN (by omega : 2 ≤ i) hnn (hF.per s hs) (hF.cont s hs) (hFA s hs)
    have hle1 : ((i + 1 : ℕ) : ℝ) * (A * ctx.lv.omega ctx.lamf α₀ s) ≤
        ((m + 1 : ℕ) : ℝ) * A * ctx.lv.omega ctx.lamf α₀ s := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hle hnn
    exact hmLeRaw_mono_bound (by positivity) hle1 (by first | exact hb.2.2.1 | exact hb.2.2.2.2.2.1))

/-- Helper: `Src (m - 1)` + `LowFreq`/`HighFreq` + `WHmLe i` for `coupL` and `coupH`. -/
lemma coupLH_src_and_whm (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {uL uH : ℝ → ℝ × ℝ → ℝ}
    (huL : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL)
    (huL_hmc : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      |s - s₁| < η → HmLe ctx.N S.P (m - 1) (fun p => uL s p - uL s₁ p) δ)
    (huL_low : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (uL s))
    (huH : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH)
    (huH_hmc : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      |s - s₁| < η → HmLe ctx.N S.P (m - 1) (fun p => uH s p - uH s₁ p) δ)
    (huH_hi : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (uH s)) :
    let cL := coupL ctx.N pt.csm pt.cr pt.R uL uH
    let cH := coupH ctx.N pt.csm pt.cr pt.R uL uH
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) cL ∧
    (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (cL s)) ∧
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) cH ∧
    (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (cH s)) ∧
    (∀ (i : ℕ) (AL AH : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ AL → 0 ≤ AH →
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL AL →
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH AH →
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) cL
        (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL + AH)) ∧
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) cH
        (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL + AH))) := by
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨AL0_raw, huL_w0⟩ := huL.bdd; obtain ⟨AH0_raw, huH_w0⟩ := huH.bdd
  set AL0 : ℝ := |AL0_raw|; set AH0 : ℝ := |AH0_raw|
  have hAL0 : 0 ≤ AL0 := abs_nonneg _; have hAH0 : 0 ≤ AH0 := abs_nonneg _
  have huL_hm0 : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HmLe ctx.N S.P (m - 1) (uL s) (AL0 * ctx.lv.omega ctx.lamf α₀ s) :=
    fun s hs => hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (huL_w0 s hs)
  have huH_hm0 : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HmLe ctx.N S.P (m - 1) (uH s) (AH0 * ctx.lv.omega ctx.lamf α₀ s) :=
    fun s hs => hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (huH_w0 s hs)
  have hpt0 : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      PerX ctx.N (coupL ctx.N pt.csm pt.cr pt.R uL uH s) ∧
      ContinuousOn (coupL ctx.N pt.csm pt.cr pt.R uL uH s) (univ ×ˢ S.P.E) ∧
      LowFreq ctx.N S.P (coupL ctx.N pt.csm pt.cr pt.R uL uH s) ∧
      HmLe ctx.N S.P (m - 1) (coupL ctx.N pt.csm pt.cr pt.R uL uH s)
        (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL0 + AH0) * ctx.lv.omega ctx.lamf α₀ s) ∧
      PerX ctx.N (coupH ctx.N pt.csm pt.cr pt.R uL uH s) ∧
      ContinuousOn (coupH ctx.N pt.csm pt.cr pt.R uL uH s) (univ ×ˢ S.P.E) ∧
      HighFreq ctx.N S.P (coupH ctx.N pt.csm pt.cr pt.R uL uH s) ∧
      HmLe ctx.N S.P (m - 1) (coupH ctx.N pt.csm pt.cr pt.R uL uH s)
        (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL0 + AH0) * ctx.lv.omega ctx.lamf α₀ s) := fun s hs => by
    have hb := ep.hcoup_pt ctx.hN hε hpt (Or.inl rfl) hs (mul_nonneg hAL0 (hom_01 s hs).1)
      (mul_nonneg hAH0 (hom_01 s hs).1) (huL.per s hs) (huL.cont s hs) (huL_hm0 s hs) (huL_low s hs)
      (huH.per s hs) (huH.cont s hs) (huH_hm0 s hs) (huH_hi s hs)
    have hrw : ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL0 * ctx.lv.omega ctx.lamf α₀ s + AH0 * ctx.lv.omega ctx.lamf α₀ s) =
        ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL0 + AH0) * ctx.lv.omega ctx.lamf α₀ s := by ring
    rw [hrw] at hb; exact hb
  have hmeas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      AEStronglyMeasurable (fun s => coupL ctx.N pt.csm pt.cr pt.R uL uH s q) (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) ∧
      AEStronglyMeasurable (fun s => coupH ctx.N pt.csm pt.cr pt.R uL uH s q) (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) :=
    fun q hq => aestronglyMeasurable_coupLH hS.strip ctx.hN hm measurableSet_Icc hε
      hpt.csm_bd hpt.cr_bd hpt.R_lin hpt.R_bd hpt.meas hAL0 hAH0
      huL.per huL.cont
      (fun s hs => hmLeRaw_mono_bound (mul_nonneg hAL0 (hom_01 s hs).1) (mul_le_of_le_one_right hAL0 (hom_01 s hs).2) (huL_hm0 s hs))
      huL.meas huL_hmc
      huH.per huH.cont
      (fun s hs => hmLeRaw_mono_bound (mul_nonneg hAH0 (hom_01 s hs).1) (mul_le_of_le_one_right hAH0 (hom_01 s hs).2) (huH_hm0 s hs))
      huH.meas huH_hmc hq
  refine ⟨⟨fun s hs => (hpt0 s hs).1, fun s hs => (hpt0 s hs).2.1, fun q hq => (hmeas q hq).1,
      ⟨ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL0 + AH0), fun s hs => (hpt0 s hs).2.2.2.1⟩⟩,
    fun s hs => (hpt0 s hs).2.2.1,
    ⟨fun s hs => (hpt0 s hs).2.2.2.2.1, fun s hs => (hpt0 s hs).2.2.2.2.2.1, fun q hq => (hmeas q hq).2,
      ⟨ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL0 + AH0), fun s hs => (hpt0 s hs).2.2.2.2.2.2.2⟩⟩,
    fun s hs => (hpt0 s hs).2.2.2.2.2.2.1, ?_⟩
  intro i AL AH hi hAL hAH huL_i huH_i
  constructor <;> (
    intro s hs
    have hb := ep.hcoup_pt ctx.hN hε hpt hi hs (mul_nonneg hAL (hom_01 s hs).1)
      (mul_nonneg hAH (hom_01 s hs).1) (huL.per s hs) (huL.cont s hs) (huL_i s hs) (huL_low s hs)
      (huH.per s hs) (huH.cont s hs) (huH_i s hs) (huH_hi s hs)
    have hrw : ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL * ctx.lv.omega ctx.lamf α₀ s + AH * ctx.lv.omega ctx.lamf α₀ s) =
        ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (AL + AH) * ctx.lv.omega ctx.lamf α₀ s := by ring
    rw [hrw] at hb
    first | exact hb.2.2.2.1 | exact hb.2.2.2.2.2.2.2)

/-- Inductive properties of every Neumann iterate `(uL k, uH k)` (`k : ℕ`). -/
lemma earlyIter_props (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F : ℝ → ℝ × ℝ → ℝ} (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (α β : ℕ → ℝ) :
    ∀ k : ℕ,
      let uL := (earlyIter ctx cf pt F α β k).1
      let uH := (earlyIter ctx cf pt F α β k).2
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL ∧
      (∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
        HmLe ctx.N S.P (m - 1) (fun p => uL s p - uL s₁ p) δ) ∧
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (uL s)) ∧
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH ∧
      (∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
        HmLe ctx.N S.P (m - 1) (fun p => uH s p - uH s₁ p) δ) ∧
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (uH s)) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → uH cf.s0 p = 0) ∧
      ProjEq S ctx.lamf ctx.N ctx.Ap (uL (ctx.lv.se ctx.lamf)) (if k = 0 then α else fun _ => 0)
        (if k = 0 then β else fun _ => 0) ∧
      (∀ (i : ℕ) (A₁ A₂ : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ A₁ → 0 ≤ A₂ →
        WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A₁ →
        HmLe ctx.N S.P 0 (ranP S ctx.lamf ctx.N ctx.Ap α β) A₂ →
        let B₀ := ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂)
        WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL
          (B₀ * earlyRho ep ctx.lv ^ k) ∧
        WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH
          (B₀ * earlyRho ep ctx.lv ^ k)) := by
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQ2 : 2 ≤ ctx.lv.Q := hc.1
  have hQpos : 0 < ctx.lv.Q := by linarith
  have hQ1 : 1 ≤ ctx.lv.Q := by linarith
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ_CmL : ctx.lv.Q ^ ep.Cm_L ≤ ctx.lv.Q ^ ep.C_0 :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [ep.hC0_eq]; exact le_max_left _ _)
  have hQ_CE : ctx.lv.Q ^ ep.C_E ≤ ctx.lv.Q ^ ep.C_0 :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [ep.hC0_eq]; exact le_max_right _ _)
  intro k
  induction k with
  | zero =>
    obtain ⟨hFL_src, hFL_low, hFH_src, hFH_hi, hFLH_whm⟩ := projLH_src_and_whm ctx hcf hF
    have hL0 := ctx.hSolL_main cf hcf (fun s => projL ctx.N (F s)) (fun s => projL ctx.N (F s)) α β α β
      hFL_src hFL_src (fun s hs => ⟨hFL_low s hs, hFL_low s hs⟩)
    have hH0 := ep.hhigh_main ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
      hpt (fun s => projH ctx.N (F s)) hFH_src
    refine ⟨hL0.2.1, hL0.2.2.1, hL0.2.2.2.1, hH0.1, hH0.2.1, hH0.2.2.1, hH0.2.2.2.1, by
      simp only [↓reduceIte]; exact hL0.2.2.2.2.2.1, ?_⟩
    intro i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran
    obtain ⟨hFL_i, hFH_i⟩ := hFLH_whm i A₁ hi hA₁ hFA₁
    have hL_bd := (hL0.2.2.2.2.2.2 i (((m + 1 : ℕ) : ℝ) * A₁) A₂ (by omega) (by omega)
      (by positivity) hA₂ hFL_i hA₂_ran).1
    have hH_bd := hH0.2.2.2.2.2 i (((m + 1 : ℕ) : ℝ) * A₁) hi (by positivity) hFH_i
    simp only [pow_zero, mul_one]
    constructor
    · intro s hs
      exact hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)) (hom_01 s hs).1)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ_CmL (by positivity)) (hom_01 s hs).1) (hL_bd s hs)
    · intro s hs
      have h1 : ctx.lv.Q ^ ep.C_E * (((m + 1 : ℕ) : ℝ) * A₁) ≤
          ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂) :=
        calc ctx.lv.Q ^ ep.C_E * (((m + 1 : ℕ) : ℝ) * A₁)
            ≤ ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁) := mul_le_mul_of_nonneg_right hQ_CE (by positivity)
          _ ≤ ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hA₂) (Real.rpow_nonneg hQpos.le _)
      exact hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)) (hom_01 s hs).1)
        (mul_le_mul_of_nonneg_right h1 (hom_01 s hs).1) (hH_bd s hs)
  | succ k ih =>
    obtain ⟨huL_src, huL_hmc, huL_low, huH_src, huH_hmc, huH_hi, _, _, hwhm_k⟩ := ih
    obtain ⟨hcL_src, hcL_low, hcH_src, hcH_hi, hcLH_whm⟩ :=
      coupLH_src_and_whm ctx hcf hpt huL_src huL_hmc huL_low huH_src huH_hmc huH_hi
    have hLk := ctx.hSolL_main cf hcf _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      hcL_src hcL_src (fun s hs => ⟨hcL_low s hs, hcL_low s hs⟩)
    have hHk := ep.hhigh_main ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
      hpt _ hcH_src
    have hran0 : HmLe ctx.N S.P 0 (ranP S ctx.lamf ctx.N ctx.Ap (fun _ => 0) (fun _ => 0)) 0 := by
      have h0 : ranP S ctx.lamf ctx.N ctx.Ap (fun _ => 0) (fun _ => 0) = fun _ => 0 := by
        ext p; simp [ranP]
      rw [h0]
      show HmLeRaw (ctx.N : ℝ) S.P.lo S.P.hi 0 (fun _ => 0) 0
      exact ⟨integrable_zero _ _ _, by unfold hmSqRaw; simp [weakL2Raw]⟩
    refine ⟨hLk.2.1, hLk.2.2.1, hLk.2.2.2.1, hHk.1, hHk.2.1, hHk.2.2.1, hHk.2.2.2.1, by
      simp only [Nat.succ_ne_zero, ↓reduceIte]; exact hLk.2.2.2.2.2.1, ?_⟩
    intro i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran
    obtain ⟨huL_i, huH_i⟩ := hwhm_k i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran
    set B₀ : ℝ := ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂)
    have hrho_nn : 0 ≤ earlyRho ep ctx.lv := mul_nonneg (mul_nonneg (by norm_num) ep.hCcoup_pos.le) (Real.rpow_nonneg hQpos.le _)
    have hBk_nn : 0 ≤ B₀ * earlyRho ep ctx.lv ^ k :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)) (pow_nonneg hrho_nn k)
    obtain ⟨hcL_i, hcH_i⟩ := hcLH_whm i (B₀ * earlyRho ep ctx.lv ^ k) (B₀ * earlyRho ep ctx.lv ^ k) hi hBk_nn hBk_nn huL_i huH_i
    have hCk_nn : 0 ≤ ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (B₀ * earlyRho ep ctx.lv ^ k + B₀ * earlyRho ep ctx.lv ^ k) :=
      mul_nonneg (mul_nonneg ep.hCcoup_pos.le (Real.rpow_nonneg hQpos.le _)) (add_nonneg hBk_nn hBk_nn)
    have hL_bd := (hLk.2.2.2.2.2.2 i _ 0 (by omega) (by omega) hCk_nn le_rfl hcL_i hran0).1
    have hH_bd := hHk.2.2.2.2.2 i _ hi hCk_nn hcH_i
    have hpow_eq : ctx.lv.Q ^ ep.C_0 *
        (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (B₀ * earlyRho ep ctx.lv ^ k + B₀ * earlyRho ep ctx.lv ^ k)) =
        B₀ * earlyRho ep ctx.lv ^ (k + 1) := by
      have hrp : ctx.lv.Q ^ ep.C_0 * ctx.lv.Q ^ (-ep.Pm) = ctx.lv.Q ^ (ep.C_0 - ep.Pm) := by
        rw [← Real.rpow_add hQpos, sub_eq_add_neg]
      unfold earlyRho; rw [pow_succ]
      calc ctx.lv.Q ^ ep.C_0 * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (B₀ * (2 * ep.C_coup * ctx.lv.Q ^ (ep.C_0 - ep.Pm)) ^ k +
              B₀ * (2 * ep.C_coup * ctx.lv.Q ^ (ep.C_0 - ep.Pm)) ^ k))
          = 2 * ep.C_coup * (ctx.lv.Q ^ ep.C_0 * ctx.lv.Q ^ (-ep.Pm)) *
              (B₀ * (2 * ep.C_coup * ctx.lv.Q ^ (ep.C_0 - ep.Pm)) ^ k) := by ring
        _ = 2 * ep.C_coup * ctx.lv.Q ^ (ep.C_0 - ep.Pm) *
              (B₀ * (2 * ep.C_coup * ctx.lv.Q ^ (ep.C_0 - ep.Pm)) ^ k) := by rw [hrp]
        _ = B₀ * ((2 * ep.C_coup * ctx.lv.Q ^ (ep.C_0 - ep.Pm)) ^ k *
              (2 * ep.C_coup * ctx.lv.Q ^ (ep.C_0 - ep.Pm))) := by ring
    constructor
    · intro s hs
      have h1 := hL_bd s hs; rw [add_zero] at h1
      have hle : ctx.lv.Q ^ ep.Cm_L * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) *
            (B₀ * earlyRho ep ctx.lv ^ k + B₀ * earlyRho ep ctx.lv ^ k)) ≤
          B₀ * earlyRho ep ctx.lv ^ (k + 1) := by
        rw [← hpow_eq]; exact mul_le_mul_of_nonneg_right hQ_CmL hCk_nn
      exact hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) hCk_nn) (hom_01 s hs).1)
        (mul_le_mul_of_nonneg_right hle (hom_01 s hs).1) h1
    · intro s hs
      have h1 := hH_bd s hs
      have hle : ctx.lv.Q ^ ep.C_E * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) *
            (B₀ * earlyRho ep ctx.lv ^ k + B₀ * earlyRho ep ctx.lv ^ k)) ≤
          B₀ * earlyRho ep ctx.lv ^ (k + 1) := by
        rw [← hpow_eq]; exact mul_le_mul_of_nonneg_right hQ_CE hCk_nn
      exact hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) hCk_nn) (hom_01 s hs).1)
        (mul_le_mul_of_nonneg_right hle (hom_01 s hs).1) h1

/-- `HmLeRaw` vanishes if `f = 0` on `univ ×ˢ symE lo hi`. -/
lemma hmLeRaw_zero_of_eq_zero_E {N lo hi : ℝ} (hlo : 0 < lo) {r : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, p.2 ∈ symE lo hi → f p = 0) :
    HmLeRaw N lo hi r f 0 := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hmeasE : MeasurableSet (symE lo hi) := by
    rw [symE_eq_union hlo]; exact measurableSet_Icc.union measurableSet_Icc
  have hae : f =ᵐ[cylMeas N lo hi] fun _ => (0 : ℝ) := by
    rw [hmeas_eq, Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioc.prod hmeasE)]
    exact Filter.Eventually.of_forall fun p hp => hf p hp.2
  refine ⟨(integrable_zero _ _ _).congr hae.symm, ?_⟩
  have hzero : ∀ i j, weakL2Raw N lo hi i j f = 0 := fun i j => by
    unfold weakL2Raw
    have h1 : ∀ ψ : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂cylMeas N lo hi ≤ 1},
        ENNReal.ofReal |∫ q, f q * dxyRaw i j ψ.1 q ∂cylMeas N lo hi| = 0 := fun ψ => by
      have hae' : (fun q => f q * dxyRaw i j ψ.1 q) =ᵐ[cylMeas N lo hi] fun _ => (0 : ℝ) :=
        hae.mono fun q hq => by simp [hq]
      rw [integral_congr_ae hae']; simp
    simp [h1]
  unfold hmSqRaw; simp [hzero]

/-- `SolL` depends only on the values of its forcing `F` on `Icc cf.s0 se × (univ ×ˢ S.P.E)`. -/
lemma solL_congr_E (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {F₁ F₂ : ℝ → ℝ × ℝ → ℝ}
    (hF₁ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₁)
    (hF₂ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₂)
    (hF₁_low : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (F₁ s))
    (hF₂_low : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (F₂ s))
    (hEq : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → F₁ s p = F₂ s p)
    (α β : ℕ → ℝ) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      ctx.SolL cf F₁ α β s p = ctx.SolL cf F₂ α β s p := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  obtain ⟨C0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  let ΔF : ℝ → ℝ × ℝ → ℝ := fun s p => F₁ s p + (-1 : ℝ) * F₂ s p
  have hΔF_zero : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → ΔF s p = 0 :=
    fun s hs p hp => by dsimp [ΔF]; linarith [hEq s hs p hp]
  have hΔF_src : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) ΔF :=
    ⟨fun s hs p => by dsimp [ΔF]; rw [hF₁.per s hs p, hF₂.per s hs p],
     fun s hs => (hF₁.cont s hs).add (continuousOn_const.mul (hF₂.cont s hs)),
     fun q hq => (hF₁.meas q hq).add ((hF₂.meas q hq).const_mul _),
     ⟨0, fun s hs => by rw [zero_mul]; exact hmLeRaw_zero_of_eq_zero_E hlo (hΔF_zero s hs)⟩⟩
  have hΔF_low : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (ΔF s) := fun s hs n hn y hy => by
    have h0 : ∀ x, ΔF s (x, y) = 0 := fun x => hΔF_zero s hs (x, y) hy
    unfold fcos fsin; simp [h0]
  have hlin := (ctx.hSolL_main cf hcf F₁ F₂ α β α β hF₁ hF₂ (fun s hs => ⟨hF₁_low s hs, hF₂_low s hs⟩)).1 (-1)
  have hΔ_main := ctx.hSolL_main cf hcf ΔF ΔF (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    hΔF_src hΔF_src (fun s hs => ⟨hΔF_low s hs, hΔF_low s hs⟩)
  have hran0 : HmLe ctx.N S.P 0 (ranP S ctx.lamf ctx.N ctx.Ap (fun _ => 0) (fun _ => 0)) 0 := by
    have h0 : ranP S ctx.lamf ctx.N ctx.Ap (fun _ => 0) (fun _ => 0) = fun _ => 0 := by ext p; simp [ranP]
    rw [h0]; exact hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => rfl)
  have hΔ_whm : WHmLe ctx.N S.P 2 (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀)
      (ctx.SolL cf ΔF (fun _ => 0) (fun _ => 0)) 0 := by
    have h1 := (hΔ_main.2.2.2.2.2.2 2 0 0 le_rfl (by omega) le_rfl le_rfl
      (fun s hs => by rw [zero_mul]; exact hmLeRaw_zero_of_eq_zero_E hlo (hΔF_zero s hs)) hran0).1
    simpa only [add_zero, mul_zero] using h1
  intro s hs p hp
  have h0_ab : (fun n => α n + (-1 : ℝ) * α n) = fun _ => 0 := by ext n; ring
  have h0_bb : (fun n => β n + (-1 : ℝ) * β n) = fun _ => 0 := by ext n; ring
  have hsub := hlin s hs p hp
  rw [h0_ab, h0_bb] at hsub
  have h2 : HmLeRaw (ctx.N : ℝ) S.P.lo S.P.hi 2 (ctx.SolL cf ΔF (fun _ => 0) (fun _ => 0) s) 0 := by
    have h := hΔ_whm s hs; rw [zero_mul] at h; exact h
  have habs := hC0 ctx.hN le_rfl (hΔ_main.2.1.per s hs) (hΔ_main.2.1.cont s hs) h2 p ⟨mem_univ _, hp⟩
  rw [mul_zero] at habs
  have hzero : ctx.SolL cf ΔF (fun _ => 0) (fun _ => 0) s p = 0 := abs_nonpos_iff.1 habs
  dsimp [ΔF] at hzero
  linarith [hsub, hzero]

/-- `canonHighSol` depends only on the values of its forcing `F` on `Icc cf.s0 se × (univ ×ˢ S.P.E)`. -/
lemma canonHighSol_congr_E (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F₁ F₂ : ℝ → ℝ × ℝ → ℝ}
    (hF₁ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₁)
    (hF₂ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₂)
    (hEq : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → F₁ s p = F₂ s p) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt F₁ s p =
      canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt F₂ s p := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  obtain ⟨C0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  let ΔF : ℝ → ℝ × ℝ → ℝ := fun s p => F₁ s p + (-1 : ℝ) * F₂ s p
  have hΔF_zero : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → ΔF s p = 0 :=
    fun s hs p hp => by dsimp [ΔF]; linarith [hEq s hs p hp]
  have hΔF_src : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) ΔF :=
    ⟨fun s hs p => by dsimp [ΔF]; rw [hF₁.per s hs p, hF₂.per s hs p],
     fun s hs => (hF₁.cont s hs).add (continuousOn_const.mul (hF₂.cont s hs)),
     fun q hq => (hF₁.meas q hq).add ((hF₂.meas q hq).const_mul _),
     ⟨0, fun s hs => by rw [zero_mul]; exact hmLeRaw_zero_of_eq_zero_E hlo (hΔF_zero s hs)⟩⟩
  have hlin := ep.hhigh_lin ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
    hpt F₁ F₂ (-1) hF₁ hF₂
  have hΔ_main := ep.hhigh_main ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
    hpt ΔF hΔF_src
  have hΔ_whm := hΔ_main.2.2.2.2.2 (m - 1) 0 (Or.inl rfl) le_rfl
    (fun s hs => by rw [zero_mul]; exact hmLeRaw_zero_of_eq_zero_E hlo (hΔF_zero s hs))
  intro s hs p hp
  have hsub := hlin s hs p
  have h2 : HmLeRaw (ctx.N : ℝ) S.P.lo S.P.hi 2
      (canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt ΔF s) 0 := by
    have h := hΔ_whm s hs; rw [mul_zero, zero_mul] at h
    exact hmLeRaw_mono_order (by omega : 2 ≤ m - 1) h
  have habs := hC0 ctx.hN le_rfl (hΔ_main.1.per s hs) (hΔ_main.1.cont s hs) h2 p ⟨mem_univ _, hp⟩
  rw [mul_zero] at habs
  have hzero : canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt ΔF s p = 0 :=
    abs_nonpos_iff.1 habs
  dsimp [ΔF] at hzero
  linarith [hsub, hzero]

/-- `coupL` and `coupH` depend only on the values of `(uL, uH)` on `univ ×ˢ S.P.E` at time `s`. -/
lemma coupLH_congr_E (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {uL₁ uH₁ uL₂ uH₂ : ℝ → ℝ × ℝ → ℝ}
    (huL₁ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL₁)
    (huH₁ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH₁)
    (huL₂ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL₂)
    (huH₂ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH₂)
    {s : ℝ} (hs : s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf))
    (hEqL : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → uL₁ s p = uL₂ s p)
    (hEqH : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → uH₁ s p = uH₂ s p) :
    ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      coupL ctx.N pt.csm pt.cr pt.R uL₁ uH₁ s p = coupL ctx.N pt.csm pt.cr pt.R uL₂ uH₂ s p ∧
      coupH ctx.N pt.csm pt.cr pt.R uL₁ uH₁ s p = coupH ctx.N pt.csm pt.cr pt.R uL₂ uH₂ s p := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  obtain ⟨C0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨AL1r, hL1b⟩ := huL₁.bdd; obtain ⟨AH1r, hH1b⟩ := huH₁.bdd
  obtain ⟨AL2r, hL2b⟩ := huL₂.bdd; obtain ⟨AH2r, hH2b⟩ := huH₂.bdd
  have hL1 : HmLe ctx.N S.P (m - 1) (uL₁ s) |AL1r| :=
    hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 s hs).2) (hL1b s hs)
  have hH1 : HmLe ctx.N S.P (m - 1) (uH₁ s) |AH1r| :=
    hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 s hs).2) (hH1b s hs)
  have hL2 : HmLe ctx.N S.P (m - 1) (uL₂ s) |AL2r| :=
    hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 s hs).2) (hL2b s hs)
  have hH2 : HmLe ctx.N S.P (m - 1) (uH₂ s) |AH2r| :=
    hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 s hs).2) (hH2b s hs)
  let ΔL : ℝ → ℝ × ℝ → ℝ := fun σ p => uL₁ σ p + (-1 : ℝ) * uL₂ σ p
  let ΔH : ℝ → ℝ × ℝ → ℝ := fun σ p => uH₁ σ p + (-1 : ℝ) * uH₂ σ p
  have hΔL0 : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → ΔL s p = 0 := fun p hp => by dsimp [ΔL]; linarith [hEqL p hp]
  have hΔH0 : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → ΔH s p = 0 := fun p hp => by dsimp [ΔH]; linarith [hEqH p hp]
  have hΔLH0 : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → ΔL s p + ΔH s p = 0 := fun p hp => by rw [hΔL0 p hp, hΔH0 p hp, add_zero]
  have hRΔ_bd := hpt.R_bd s hs (m - 1) (Or.inl rfl) (fun p => ΔL s p + ΔH s p) 0
    (fun p => by dsimp [ΔL, ΔH]; rw [huL₁.per s hs p, huL₂.per s hs p, huH₁.per s hs p, huH₂.per s hs p])
    (((huL₁.cont s hs).add (continuousOn_const.mul (huL₂.cont s hs))).add
     ((huH₁.cont s hs).add (continuousOn_const.mul (huH₂.cont s hs))))
    (hmLeRaw_zero_of_eq_zero_E hlo hΔLH0)
  have hRΔ0 : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → pt.R s (fun a => ΔL s a + ΔH s a) p = 0 := fun p hp => by
    have h2 : HmLeRaw (ctx.N : ℝ) S.P.lo S.P.hi 2 (pt.R s (fun a => ΔL s a + ΔH s a)) 0 := by
      have h := hRΔ_bd.2.2; rw [mul_zero] at h; exact hmLeRaw_mono_order (by omega : 2 ≤ m - 1) h
    have habs := hC0 ctx.hN le_rfl hRΔ_bd.1 hRΔ_bd.2.1 h2 p ⟨mem_univ _, hp⟩
    rw [mul_zero] at habs; exact abs_nonpos_iff.1 habs
  have hdxL0 : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → dxRaw (ΔL s) p = 0 := fun p hp => by
    unfold dxRaw
    have hfn : (fun x => ΔL s (x, p.2)) = fun _ => (0 : ℝ) := funext fun x => hΔL0 (x, p.2) hp
    rw [hfn]; simp
  have hdxH0 : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → dxRaw (ΔH s) p = 0 := fun p hp => by
    unfold dxRaw
    have hfn : (fun x => ΔH s (x, p.2)) = fun _ => (0 : ℝ) := funext fun x => hΔH0 (x, p.2) hp
    rw [hfn]; simp
  have hcL0 : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → coupL ctx.N pt.csm pt.cr pt.R ΔL ΔH s p = 0 := fun p hp => by
    unfold coupL projL cylProj
    have harg : ∀ x, -((pt.csm s (x, p.2) + pt.cr s (x, p.2)) * dxRaw (ΔL s) (x, p.2)) -
        (pt.csm s (x, p.2) + pt.cr s (x, p.2)) * dxRaw (ΔH s) (x, p.2) +
        pt.R s (fun a => ΔL s a + ΔH s a) (x, p.2) = 0 := fun x => by
      rw [hdxL0 (x, p.2) hp, hdxH0 (x, p.2) hp, hRΔ0 (x, p.2) hp]; ring
    have hm0 : cylMode0 ctx.N (fun q => -((pt.csm s q + pt.cr s q) * dxRaw (ΔL s) q) -
        (pt.csm s q + pt.cr s q) * dxRaw (ΔH s) q +
        pt.R s (fun a => ΔL s a + ΔH s a) q) p.2 = 0 := by unfold cylMode0; simp [harg]
    have hmC : ∀ n, cylModeC ctx.N (fun q => -((pt.csm s q + pt.cr s q) * dxRaw (ΔL s) q) -
        (pt.csm s q + pt.cr s q) * dxRaw (ΔH s) q +
        pt.R s (fun a => ΔL s a + ΔH s a) q) n p.2 = 0 := fun n => by unfold cylModeC; simp [harg]
    have hmS : ∀ n, cylModeS ctx.N (fun q => -((pt.csm s q + pt.cr s q) * dxRaw (ΔL s) q) -
        (pt.csm s q + pt.cr s q) * dxRaw (ΔH s) q +
        pt.R s (fun a => ΔL s a + ΔH s a) q) n p.2 = 0 := fun n => by unfold cylModeS; simp [harg]
    rw [tsum_congr (g := fun _ => (0 : ℝ)) (fun n => by split_ifs; all_goals first | rfl | simp [hm0, hmC, hmS]), tsum_zero]
  have hcH0 : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → coupH ctx.N pt.csm pt.cr pt.R ΔL ΔH s p = 0 := fun p hp => by
    unfold coupH projH cylProj
    have harg : ∀ x, -((pt.csm s (x, p.2) + pt.cr s (x, p.2)) * dxRaw (ΔL s) (x, p.2)) +
        pt.R s (fun a => ΔL s a + ΔH s a) (x, p.2) = 0 := fun x => by
      rw [hdxL0 (x, p.2) hp, hRΔ0 (x, p.2) hp]; ring
    have hm0 : cylMode0 ctx.N (fun q => -((pt.csm s q + pt.cr s q) * dxRaw (ΔL s) q) +
        pt.R s (fun a => ΔL s a + ΔH s a) q) p.2 = 0 := by unfold cylMode0; simp [harg]
    have hmC : ∀ n, cylModeC ctx.N (fun q => -((pt.csm s q + pt.cr s q) * dxRaw (ΔL s) q) +
        pt.R s (fun a => ΔL s a + ΔH s a) q) n p.2 = 0 := fun n => by unfold cylModeC; simp [harg]
    have hmS : ∀ n, cylModeS ctx.N (fun q => -((pt.csm s q + pt.cr s q) * dxRaw (ΔL s) q) +
        pt.R s (fun a => ΔL s a + ΔH s a) q) n p.2 = 0 := fun n => by unfold cylModeS; simp [harg]
    rw [tsum_congr (g := fun _ => (0 : ℝ)) (fun n => by split_ifs; all_goals first | rfl | simp [hm0, hmC, hmS]), tsum_zero]
  intro p hp
  have hlin := coupLH_linear hS.strip ctx.hN hm hε (hpt.csm_bd s hs) (hpt.cr_bd s hs) (hpt.R_lin s hs)
    (fun f A hf_p hf_c hf_h => hpt.R_bd s hs (m - 1) (Or.inl rfl) f A hf_p hf_c hf_h)
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    ⟨huL₁.per s hs, huL₁.cont s hs, hL1⟩ ⟨huH₁.per s hs, huH₁.cont s hs, hH1⟩
    ⟨huL₂.per s hs, huL₂.cont s hs, hL2⟩ ⟨huH₂.per s hs, huH₂.cont s hs, hH2⟩ (-1) hp
  exact ⟨by linarith [hlin.1, hcL0 p hp], by linarith [hlin.2, hcH0 p hp]⟩

/-- Linearity of every Neumann iterate `(uL k, uH k)` in `(F, α, β)`. -/
lemma earlyIter_linear (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F F' : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (hF' : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F')
    (α β α' β' : ℕ → ℝ) (t : ℝ) :
    ∀ k : ℕ, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      (earlyIter ctx cf pt (fun σ a => F σ a + t * F' σ a) (fun n => α n + t * α' n) (fun n => β n + t * β' n) k).1 s p =
        (earlyIter ctx cf pt F α β k).1 s p + t * (earlyIter ctx cf pt F' α' β' k).1 s p ∧
      (earlyIter ctx cf pt (fun σ a => F σ a + t * F' σ a) (fun n => α n + t * α' n) (fun n => β n + t * β' n) k).2 s p =
        (earlyIter ctx cf pt F α β k).2 s p + t * (earlyIter ctx cf pt F' α' β' k).2 s p := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨A1_r, hF1_w⟩ := hF.bdd; obtain ⟨A2_r, hF2_w⟩ := hF'.bdd
  set A1 := |A1_r|; set A2 := |A2_r|
  have hA1 : 0 ≤ A1 := abs_nonneg _; have hA2 : 0 ≤ A2 := abs_nonneg _
  have hF12 : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀)
      (fun σ a => F σ a + t * F' σ a) := by
    refine ⟨fun s hs p => by simp only [hF.per s hs p, hF'.per s hs p],
      fun s hs => (hF.cont s hs).add (continuousOn_const.mul (hF'.cont s hs)),
      fun q hq => (hF.meas q hq).add ((hF'.meas q hq).const_mul t),
      ⟨A1 + |t| * A2, fun s hs => ?_⟩⟩
    have h1 := hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hF1_w s hs)
    have h2 := hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hF2_w s hs)
    have hsum := hmLeRaw_add_exact hlo (mul_nonneg hA1 (hom_01 s hs).1)
      (mul_nonneg (abs_nonneg t) (mul_nonneg hA2 (hom_01 s hs).1)) h1 (hmLeRaw_smul t (mul_nonneg hA2 (hom_01 s hs).1) h2)
    have hrw : A1 * ctx.lv.omega ctx.lamf α₀ s + |t| * (A2 * ctx.lv.omega ctx.lamf α₀ s) =
        (A1 + |t| * A2) * ctx.lv.omega ctx.lamf α₀ s := by ring
    rwa [hrw] at hsum
  have hpr1 := earlyIter_props ctx hcf hpt hF α β
  have hpr2 := earlyIter_props ctx hcf hpt hF' α' β'
  have hpr12 := earlyIter_props ctx hcf hpt hF12 (fun n => α n + t * α' n) (fun n => β n + t * β' n)
  have hsrc_lin : ∀ {G₁ G₂ : ℝ → ℝ × ℝ → ℝ},
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) G₁ →
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) G₂ →
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun σ a => G₁ σ a + t * G₂ σ a) := by
    intro G₁ G₂ h1 h2
    obtain ⟨B1, hB1⟩ := h1.bdd; obtain ⟨B2, hB2⟩ := h2.bdd
    refine ⟨fun s hs p => by simp only [h1.per s hs p, h2.per s hs p],
      fun s hs => (h1.cont s hs).add (continuousOn_const.mul (h2.cont s hs)),
      fun q hq => (h1.meas q hq).add ((h2.meas q hq).const_mul t),
      ⟨|B1| + |t| * |B2|, fun s hs => ?_⟩⟩
    have hb1 := hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hB1 s hs)
    have hb2 := hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hB2 s hs)
    have hsum := hmLeRaw_add_exact hlo (mul_nonneg (abs_nonneg _) (hom_01 s hs).1)
      (mul_nonneg (abs_nonneg t) (mul_nonneg (abs_nonneg _) (hom_01 s hs).1)) hb1
      (hmLeRaw_smul t (mul_nonneg (abs_nonneg _) (hom_01 s hs).1) hb2)
    have hrw : |B1| * ctx.lv.omega ctx.lamf α₀ s + |t| * (|B2| * ctx.lv.omega ctx.lamf α₀ s) =
        (|B1| + |t| * |B2|) * ctx.lv.omega ctx.lamf α₀ s := by ring
    rwa [hrw] at hsum
  have hlow_lin : ∀ {G₁ G₂ : ℝ → ℝ × ℝ → ℝ},
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (G₁ s)) →
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (G₂ s)) →
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ContinuousOn (G₁ s) (univ ×ˢ S.P.E)) →
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ContinuousOn (G₂ s) (univ ×ˢ S.P.E)) →
      ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (fun a => G₁ s a + t * G₂ s a) := by
    intro G₁ G₂ h1 h2 hc1 hc2 s hs n hn y hy
    have hi1 : Continuous fun x => G₁ s (x, y) :=
      continuousOn_univ.1 ((hc1 s hs).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
    have hi2 : Continuous fun x => G₂ s (x, y) :=
      continuousOn_univ.1 ((hc2 s hs).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
    have hcos_c : Continuous fun x : ℝ => cos (↑n * x / ↑ctx.N) := Real.continuous_cos.comp (by fun_prop)
    have hsin_c : Continuous fun x : ℝ => sin (↑n * x / ↑ctx.N) := Real.continuous_sin.comp (by fun_prop)
    have hl1 := h1 s hs n hn y hy; have hl2 := h2 s hs n hn y hy
    unfold fcos fsin at hl1 hl2 ⊢
    have hNpos : (0 : ℝ) < ctx.N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ctx.hN)
    have hπN : (π * (ctx.N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    constructor
    · have hfn : (fun x => (G₁ s (x, y) + t * G₂ s (x, y)) * cos (↑n * x / ↑ctx.N)) =
          fun x => G₁ s (x, y) * cos (↑n * x / ↑ctx.N) + t * (G₂ s (x, y) * cos (↑n * x / ↑ctx.N)) := by ext x; ring
      have hc1' : Continuous fun x => G₁ s (x, y) * cos (↑n * x / ↑ctx.N) := hi1.mul hcos_c
      have hc2' : Continuous fun x => t * (G₂ s (x, y) * cos (↑n * x / ↑ctx.N)) := continuous_const.mul (hi2.mul hcos_c)
      rw [hfn, intervalIntegral.integral_add (hc1'.intervalIntegrable _ _) (hc2'.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      rw [(mul_eq_zero.1 hl1.1).resolve_left hπN, (mul_eq_zero.1 hl2.1).resolve_left hπN]; ring
    · have hfn : (fun x => (G₁ s (x, y) + t * G₂ s (x, y)) * sin (↑n * x / ↑ctx.N)) =
          fun x => G₁ s (x, y) * sin (↑n * x / ↑ctx.N) + t * (G₂ s (x, y) * sin (↑n * x / ↑ctx.N)) := by ext x; ring
      have hc1' : Continuous fun x => G₁ s (x, y) * sin (↑n * x / ↑ctx.N) := hi1.mul hsin_c
      have hc2' : Continuous fun x => t * (G₂ s (x, y) * sin (↑n * x / ↑ctx.N)) := continuous_const.mul (hi2.mul hsin_c)
      rw [hfn, intervalIntegral.integral_add (hc1'.intervalIntegrable _ _) (hc2'.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul]
      rw [(mul_eq_zero.1 hl1.2).resolve_left hπN, (mul_eq_zero.1 hl2.2).resolve_left hπN]; ring
  intro k
  induction k with
  | zero =>
    obtain ⟨hFL1, hFL1_l, hFH1, _, _⟩ := projLH_src_and_whm ctx hcf hF
    obtain ⟨hFL2, hFL2_l, hFH2, _, _⟩ := projLH_src_and_whm ctx hcf hF'
    obtain ⟨hFL12, hFL12_l, hFH12, _, _⟩ := projLH_src_and_whm ctx hcf hF12
    have hproj_eq : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        projL ctx.N (fun a => F s a + t * F' s a) p = projL ctx.N (F s) p + t * projL ctx.N (F' s) p ∧
        projH ctx.N (fun a => F s a + t * F' s a) p = projH ctx.N (F s) p + t * projH ctx.N (F' s) p := fun s hs p hp => by
      have h1 : HmLe ctx.N S.P (m - 1) (F s) A1 := hmLeRaw_of_abs_le
        (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right hA1 (hom_01 s hs).2) (hF1_w s hs)
      have h2 : HmLe ctx.N S.P (m - 1) (F' s) A2 := hmLeRaw_of_abs_le
        (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right hA2 (hom_01 s hs).2) (hF2_w s hs)
      exact projLH_linear hS.strip ctx.hN (by omega : 2 ≤ m - 1) hA1 hA2 (hF.per s hs) (hF.cont s hs) h1
        (hF'.per s hs) (hF'.cont s hs) h2 t p ⟨mem_univ _, hp⟩
    intro s hs p hp
    dsimp only [earlyIter]
    constructor
    · rw [solL_congr_E ctx hcf hFL12 (hsrc_lin hFL1 hFL2) hFL12_l (hlow_lin hFL1_l hFL2_l hFL1.cont hFL2.cont)
        (fun σ hσ q hq => (hproj_eq σ hσ q hq).1) _ _ s hs p hp]
      exact (ctx.hSolL_main cf hcf _ _ α β α' β' hFL1 hFL2 (fun σ hσ => ⟨hFL1_l σ hσ, hFL2_l σ hσ⟩)).1 t s hs p hp
    · rw [canonHighSol_congr_E ctx hcf hpt hFH12 (hsrc_lin hFH1 hFH2) (fun σ hσ q hq => (hproj_eq σ hσ q hq).2) s hs p hp]
      exact ep.hhigh_lin ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt _ _ t hFH1 hFH2 s hs p
  | succ k ih =>
    obtain ⟨huL1, huL1_c, huL1_l, huH1, huH1_c, huH1_h, _, _, _⟩ := hpr1 k
    obtain ⟨huL2, huL2_c, huL2_l, huH2, huH2_c, huH2_h, _, _, _⟩ := hpr2 k
    obtain ⟨huL12, huL12_c, huL12_l, huH12, huH12_c, huH12_h, _, _, _⟩ := hpr12 k
    obtain ⟨hcL1, hcL1_l, hcH1, _, _⟩ := coupLH_src_and_whm ctx hcf hpt huL1 huL1_c huL1_l huH1 huH1_c huH1_h
    obtain ⟨hcL2, hcL2_l, hcH2, _, _⟩ := coupLH_src_and_whm ctx hcf hpt huL2 huL2_c huL2_l huH2 huH2_c huH2_h
    obtain ⟨hcL12, hcL12_l, hcH12, _, _⟩ := coupLH_src_and_whm ctx hcf hpt huL12 huL12_c huL12_l huH12 huH12_c huH12_h
    have hcoup_eq : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        coupL ctx.N pt.csm pt.cr pt.R (earlyIter ctx cf pt (fun σ a => F σ a + t * F' σ a) (fun n => α n + t * α' n) (fun n => β n + t * β' n) k).1
          (earlyIter ctx cf pt (fun σ a => F σ a + t * F' σ a) (fun n => α n + t * α' n) (fun n => β n + t * β' n) k).2 s p =
        coupL ctx.N pt.csm pt.cr pt.R (earlyIter ctx cf pt F α β k).1 (earlyIter ctx cf pt F α β k).2 s p +
          t * coupL ctx.N pt.csm pt.cr pt.R (earlyIter ctx cf pt F' α' β' k).1 (earlyIter ctx cf pt F' α' β' k).2 s p ∧
        coupH ctx.N pt.csm pt.cr pt.R (earlyIter ctx cf pt (fun σ a => F σ a + t * F' σ a) (fun n => α n + t * α' n) (fun n => β n + t * β' n) k).1
          (earlyIter ctx cf pt (fun σ a => F σ a + t * F' σ a) (fun n => α n + t * α' n) (fun n => β n + t * β' n) k).2 s p =
        coupH ctx.N pt.csm pt.cr pt.R (earlyIter ctx cf pt F α β k).1 (earlyIter ctx cf pt F α β k).2 s p +
          t * coupH ctx.N pt.csm pt.cr pt.R (earlyIter ctx cf pt F' α' β' k).1 (earlyIter ctx cf pt F' α' β' k).2 s p := fun s hs p hp => by
      have hcg := coupLH_congr_E ctx hcf hpt huL12 huH12 (hsrc_lin huL1 huL2) (hsrc_lin huH1 huH2) hs
        (fun q hq => (ih s hs q hq).1) (fun q hq => (ih s hs q hq).2) p hp
      obtain ⟨AL1r, hL1b⟩ := huL1.bdd; obtain ⟨AH1r, hH1b⟩ := huH1.bdd
      obtain ⟨AL2r, hL2b⟩ := huL2.bdd; obtain ⟨AH2r, hH2b⟩ := huH2.bdd
      have hL1 : HmLe ctx.N S.P (m - 1) _ |AL1r| :=
        hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 s hs).2) (hL1b s hs)
      have hH1 : HmLe ctx.N S.P (m - 1) _ |AH1r| :=
        hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 s hs).2) (hH1b s hs)
      have hL2 : HmLe ctx.N S.P (m - 1) _ |AL2r| :=
        hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 s hs).2) (hL2b s hs)
      have hH2 : HmLe ctx.N S.P (m - 1) _ |AH2r| :=
        hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 s hs).2) (hH2b s hs)
      have hlin := coupLH_linear hS.strip ctx.hN hm hε (hpt.csm_bd s hs) (hpt.cr_bd s hs) (hpt.R_lin s hs)
        (fun f A hf_p hf_c hf_h => hpt.R_bd s hs (m - 1) (Or.inl rfl) f A hf_p hf_c hf_h)
        (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
        ⟨huL1.per s hs, huL1.cont s hs, hL1⟩ ⟨huH1.per s hs, huH1.cont s hs, hH1⟩
        ⟨huL2.per s hs, huL2.cont s hs, hL2⟩ ⟨huH2.per s hs, huH2.cont s hs, hH2⟩ t hp
      exact ⟨hcg.1.trans hlin.1, hcg.2.trans hlin.2⟩
    intro s hs p hp
    have h0_eq : (fun _ : ℕ => (0 : ℝ)) = fun _ => (0 : ℝ) + t * 0 := by ext _; ring
    constructor
    · dsimp only [earlyIter]
      rw [solL_congr_E ctx hcf hcL12 (hsrc_lin hcL1 hcL2) hcL12_l (hlow_lin hcL1_l hcL2_l hcL1.cont hcL2.cont)
        (fun σ hσ q hq => (hcoup_eq σ hσ q hq).1) _ _ s hs p hp]
      have hl := (ctx.hSolL_main cf hcf _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
        hcL1 hcL2 (fun σ hσ => ⟨hcL1_l σ hσ, hcL2_l σ hσ⟩)).1 t s hs p hp
      simpa only [mul_zero, add_zero] using hl
    · dsimp only [earlyIter]
      rw [canonHighSol_congr_E ctx hcf hpt hcH12 (hsrc_lin hcH1 hcH2) (fun σ hσ q hq => (hcoup_eq σ hσ q hq).2) s hs p hp]
      exact ep.hhigh_lin ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt _ _ t hcH1 hcH2 s hs p

/-- For `κ₀ > 0` and `v ≠ 0`, `κ ↦ gker κ v` is `ContinuousOn` on `Ici κ₀` and bounded by `0 ≤ gker κ v ≤ gker κ₀ v`. -/
lemma gker_continuousOn_and_anti {κ₀ v : ℝ} (hκ₀ : 0 < κ₀) (hv : v ≠ 0) :
    ContinuousOn (fun κ => gker κ v) (Ici κ₀) ∧
    ∀ κ ∈ Ici κ₀, 0 ≤ gker κ v ∧ gker κ v ≤ gker κ₀ v := by
  have ha : 0 < κ₀ ^ 2 * v ^ 2 / 4 := by positivity
  have hdom_int : IntegrableOn (fun t : ℝ => (κ₀ ^ 2 * v ^ 2 / 4)⁻¹ * exp (-t)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ => exp ((-1 : ℝ) * t)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    have h2 : (fun t : ℝ => (κ₀ ^ 2 * v ^ 2 / 4)⁻¹ * exp (-t)) =
        fun t => (κ₀ ^ 2 * v ^ 2 / 4)⁻¹ * exp ((-1 : ℝ) * t) := funext fun t => by ring_nf
    rw [h2]; exact h1.const_mul _
  have hpt_bd : ∀ κ ∈ Ici κ₀, ∀ t : ℝ, t ∈ Ioi (0 : ℝ) →
      0 ≤ exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t ∧
      exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t ≤ exp (-t - κ₀ ^ 2 * v ^ 2 / (4 * t)) / t ∧
      exp (-t - κ₀ ^ 2 * v ^ 2 / (4 * t)) / t ≤ (κ₀ ^ 2 * v ^ 2 / 4)⁻¹ * exp (-t) := fun κ hκ t ht => by
    have ht0 : 0 < t := ht
    have hκ_le : κ₀ ^ 2 ≤ κ ^ 2 := sq_le_sq' (by linarith [hκ.out]) hκ
    have h1 : 0 ≤ exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t := div_nonneg (exp_pos _).le ht0.le
    have h2 : exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t ≤ exp (-t - κ₀ ^ 2 * v ^ 2 / (4 * t)) / t := by
      apply div_le_div_of_nonneg_right (exp_le_exp.2 _) ht0.le
      have hdiv : κ₀ ^ 2 * v ^ 2 / (4 * t) ≤ κ ^ 2 * v ^ 2 / (4 * t) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ_le (sq_nonneg v)) (by positivity)
      linarith
    have h3 : exp (-t - κ₀ ^ 2 * v ^ 2 / (4 * t)) / t ≤ (κ₀ ^ 2 * v ^ 2 / 4)⁻¹ * exp (-t) := by
      set a := κ₀ ^ 2 * v ^ 2 / 4
      have hdiv_eq : κ₀ ^ 2 * v ^ 2 / (4 * t) = a / t := by dsimp [a]; ring
      rw [hdiv_eq, sub_eq_add_neg, Real.exp_add, mul_div_assoc]
      have hexp_ge : a / t ≤ exp (a / t) := (lt_add_one (a / t)).le.trans (add_one_le_exp (a / t))
      have hkey : exp (-(a / t)) / t ≤ a⁻¹ := by
        rw [Real.exp_neg, div_eq_mul_inv, ← mul_inv]
        calc (exp (a / t) * t)⁻¹ ≤ (a / t * t)⁻¹ :=
              inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right hexp_ge ht0.le)
          _ = a⁻¹ := by rw [div_mul_cancel₀ _ ht0.ne']
      nlinarith [exp_pos (-t)]
    exact ⟨h1, h2, h3⟩
  have hmeas_t : ∀ κ : ℝ, AEStronglyMeasurable (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t)
      (volume.restrict (Ioi 0)) := fun κ => by
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 < t := ht
    have h4t : (4 : ℝ) * t ≠ 0 := by linarith
    have hc1 : ContinuousAt (fun x : ℝ => -x - κ ^ 2 * v ^ 2 / (4 * x)) t :=
      continuousAt_id.neg.sub (continuousAt_const.div (continuousAt_const.mul continuousAt_id) h4t)
    exact ((Real.continuous_exp.continuousAt.comp hc1).div continuousAt_id ht0.ne').continuousWithinAt
  have hcont_fn : ContinuousOn (fun κ => ∫ t in Ioi (0 : ℝ), exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ici κ₀) := by
    refine continuousOn_of_dominated (bound := fun t => (κ₀ ^ 2 * v ^ 2 / 4)⁻¹ * exp (-t))
      (fun κ _ => hmeas_t κ)
      (fun κ hκ => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg (hpt_bd κ hκ t ht).1]
        exact (hpt_bd κ hκ t ht).2.1.trans (hpt_bd κ hκ t ht).2.2)
      hdom_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hc_in : Continuous (fun κ : ℝ => -t - κ ^ 2 * v ^ 2 / (4 * t)) :=
      continuous_const.sub (((continuous_pow 2).mul continuous_const).div_const (4 * t))
    exact ((Real.continuous_exp.comp hc_in).div_const t).continuousOn
  constructor
  · exact continuousOn_const.mul hcont_fn
  · intro κ hκ
    have hint_κ : IntegrableOn (fun t : ℝ => exp (-t - κ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioi 0) volume := by
      refine hdom_int.mono' (hmeas_t κ) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hpt_bd κ hκ t ht).1]
      exact (hpt_bd κ hκ t ht).2.1.trans (hpt_bd κ hκ t ht).2.2
    have hint_κ0 : IntegrableOn (fun t : ℝ => exp (-t - κ₀ ^ 2 * v ^ 2 / (4 * t)) / t) (Ioi 0) volume := by
      refine hdom_int.mono' (hmeas_t κ₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hpt_bd κ₀ (mem_Ici.2 le_rfl) t ht).1]
      exact (hpt_bd κ₀ (mem_Ici.2 le_rfl) t ht).2.2
    constructor
    · exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht => (hpt_bd κ hκ t ht).1)
    · exact mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hint_κ hint_κ0 measurableSet_Ioi fun t ht => (hpt_bd κ hκ t ht).2.1) (by positivity)

/-- `τ ↦ flatL ϱ S.P (lam τ) (B τ) (f τ) q` is `AEStronglyMeasurable` on `Icc s₀ s_e`
whenever `lam, B` are continuous (`0 < lam_min ≤ lam`), `f` is `Src (m - 1)` and `HmContOn (m - 1)`. -/
lemma aestronglyMeasurable_flatL_of_hmContOn (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N r : ℕ} (hN : 1 ≤ N) (hr : 4 ≤ r) {s₀ s_e : ℝ} {lam B : ℝ → ℝ} {lam_min : ℝ} (hlm : 0 < lam_min)
    (hlam_c : ContinuousOn lam (Icc s₀ s_e)) (hB_c : ContinuousOn B (Icc s₀ s_e))
    (hlam_ge : ∀ τ ∈ Icc s₀ s_e, lam_min ≤ lam τ)
    {f : ℝ → ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf_per : ∀ τ ∈ Icc s₀ s_e, PerX N (f τ))
    (hf_cont : ∀ τ ∈ Icc s₀ s_e, ContinuousOn (f τ) (univ ×ˢ S.P.E))
    (hf_hm : ∀ τ ∈ Icc s₀ s_e, HmLe N S.P r (f τ) A)
    (hf_hmc : ∀ τ₁ ∈ Icc s₀ s_e, ∀ δ > 0, ∃ η > 0, ∀ τ ∈ Icc s₀ s_e, |τ - τ₁| < η →
      HmLe N S.P 2 (fun p => f τ p - f τ₁ p) δ)
    {q : ℝ × ℝ} (hq : q.2 ∈ S.P.E) :
    AEStronglyMeasurable (fun τ => flatL ϱ S.P (lam τ) (B τ) (f τ) q) (volume.restrict (Icc s₀ s_e)) := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hmeasE : MeasurableSet S.P.E := WaveCosine.measurableSet_profile_E hlo
  obtain ⟨C0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  have hp_cont : Continuous S.P.p := by
    have hpeq : S.P.p = fun y => -(deriv S.P.b y) := funext fun y => by linarith [hS.strip.b_deriv y]
    rw [hpeq]
    exact (hS.strip.b_smooth.continuous_deriv (by simp)).neg
  obtain ⟨Mp, hMp_pos, hMp⟩ : ∃ Mp : ℝ, 0 < Mp ∧ ∀ y ∈ S.P.E, |S.P.p y| ≤ Mp := by
    obtain ⟨M0, hM0⟩ := (isCompact_symE (hi := S.P.hi) hlo).exists_bound_of_continuousOn hp_cont.continuousOn
    exact ⟨max M0 0 + 1, by positivity, fun y hy => by
      have := hM0 y hy; rw [Real.norm_eq_abs] at this; linarith [le_max_left M0 0]⟩
  have hmode_bd : ∀ τ ∈ Icc s₀ s_e, ∀ n y, y ∈ S.P.E →
      |cylModeC N (f τ) n y| ≤ 2 * C0 * A ∧ |cylModeS N (f τ) n y| ≤ 2 * C0 * A := fun τ hτ n y hy => by
    have hpt : ∀ x, |f τ (x, y)| ≤ C0 * A := fun x =>
      hC0 hN hA (hf_per τ hτ) (hf_cont τ hτ) (hmLeRaw_mono_order (by omega) (hf_hm τ hτ)) (x, y) ⟨mem_univ _, hy⟩
    constructor
    · unfold cylModeC
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (π * N)⁻¹)]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N) (C := C0 * A)
        (f := fun x => f τ (x, y) * cos (↑n * x / ↑N)) fun x _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans ((mul_one _).le.trans (hpt x))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hint
      calc (π * N)⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), f τ (x, y) * cos (↑n * x / ↑N)|
          ≤ (π * N)⁻¹ * (C0 * A * (2 * π * N)) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 2 * C0 * A := by field_simp
    · unfold cylModeS
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (π * N)⁻¹)]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N) (C := C0 * A)
        (f := fun x => f τ (x, y) * sin (↑n * x / ↑N)) fun x _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans ((mul_one _).le.trans (hpt x))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hint
      calc (π * N)⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), f τ (x, y) * sin (↑n * x / ↑N)|
          ≤ (π * N)⁻¹ * (C0 * A * (2 * π * N)) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = 2 * C0 * A := by field_simp
  have hmode_cont : ∀ n y, y ∈ S.P.E →
      ContinuousOn (fun τ => cylModeC N (f τ) n y) (Icc s₀ s_e) ∧
      ContinuousOn (fun τ => cylModeS N (f τ) n y) (Icc s₀ s_e) := fun n y hy => by
    constructor
    · intro τ₁ hτ₁; rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨η, hη, hη_bd⟩ := hf_hmc τ₁ hτ₁ (ε / (4 * C0)) (by positivity)
      refine ⟨η, hη, fun τ hτ hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hdiff := hη_bd τ hτ hdist
      have hpt : ∀ x, |f τ (x, y) - f τ₁ (x, y)| ≤ C0 * (ε / (4 * C0)) := fun x =>
        hC0 hN (by positivity) (fun p => by
          change f τ (p.1 + 2 * π * N, p.2) - f τ₁ (p.1 + 2 * π * N, p.2) = f τ p - f τ₁ p
          rw [hf_per τ hτ p, hf_per τ₁ hτ₁ p])
          ((hf_cont τ hτ).sub (hf_cont τ₁ hτ₁)) hdiff (x, y) ⟨mem_univ _, hy⟩
      have hc_τ : Continuous fun x => f τ (x, y) :=
        continuousOn_univ.1 ((hf_cont τ hτ).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      have hc_1 : Continuous fun x => f τ₁ (x, y) :=
        continuousOn_univ.1 ((hf_cont τ₁ hτ₁).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      unfold cylModeC
      have hcos_c : Continuous fun x : ℝ => cos (↑n * x / ↑N) := Real.continuous_cos.comp (by fun_prop)
      have h1c : Continuous fun x => f τ (x, y) * cos (↑n * x / ↑N) := hc_τ.mul hcos_c
      have h2c : Continuous fun x => f τ₁ (x, y) * cos (↑n * x / ↑N) := hc_1.mul hcos_c
      have hsub : ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f τ (x, y) * cos (↑n * x / ↑N)) -
          ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f τ₁ (x, y) * cos (↑n * x / ↑N)) =
          (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), (f τ (x, y) - f τ₁ (x, y)) * cos (↑n * x / ↑N) := by
        rw [← mul_sub, ← intervalIntegral.integral_sub (h1c.intervalIntegrable _ _) (h2c.intervalIntegrable _ _)]
        congr 1; exact intervalIntegral.integral_congr fun x _ => by ring
      rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (π * N)⁻¹)]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N) (C := C0 * (ε / (4 * C0)))
        (f := fun x => (f τ (x, y) - f τ₁ (x, y)) * cos (↑n * x / ↑N)) fun x _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans ((mul_one _).le.trans (hpt x))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hint
      calc (π * N)⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), (f τ (x, y) - f τ₁ (x, y)) * cos (↑n * x / ↑N)|
          ≤ (π * N)⁻¹ * (C0 * (ε / (4 * C0)) * (2 * π * N)) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ε / 2 := by field_simp; ring
        _ < ε := half_lt_self hε
    · intro τ₁ hτ₁; rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨η, hη, hη_bd⟩ := hf_hmc τ₁ hτ₁ (ε / (4 * C0)) (by positivity)
      refine ⟨η, hη, fun τ hτ hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hdiff := hη_bd τ hτ hdist
      have hpt : ∀ x, |f τ (x, y) - f τ₁ (x, y)| ≤ C0 * (ε / (4 * C0)) := fun x =>
        hC0 hN (by positivity) (fun p => by
          change f τ (p.1 + 2 * π * N, p.2) - f τ₁ (p.1 + 2 * π * N, p.2) = f τ p - f τ₁ p
          rw [hf_per τ hτ p, hf_per τ₁ hτ₁ p])
          ((hf_cont τ hτ).sub (hf_cont τ₁ hτ₁)) hdiff (x, y) ⟨mem_univ _, hy⟩
      have hc_τ : Continuous fun x => f τ (x, y) :=
        continuousOn_univ.1 ((hf_cont τ hτ).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      have hc_1 : Continuous fun x => f τ₁ (x, y) :=
        continuousOn_univ.1 ((hf_cont τ₁ hτ₁).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      unfold cylModeS
      have hsin_c : Continuous fun x : ℝ => sin (↑n * x / ↑N) := Real.continuous_sin.comp (by fun_prop)
      have h1c : Continuous fun x => f τ (x, y) * sin (↑n * x / ↑N) := hc_τ.mul hsin_c
      have h2c : Continuous fun x => f τ₁ (x, y) * sin (↑n * x / ↑N) := hc_1.mul hsin_c
      have hsub : ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f τ (x, y) * sin (↑n * x / ↑N)) -
          ((π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), f τ₁ (x, y) * sin (↑n * x / ↑N)) =
          (π * N)⁻¹ * ∫ x in (0 : ℝ)..(2 * π * N), (f τ (x, y) - f τ₁ (x, y)) * sin (↑n * x / ↑N) := by
        rw [← mul_sub, ← intervalIntegral.integral_sub (h1c.intervalIntegrable _ _) (h2c.intervalIntegrable _ _)]
        congr 1; exact intervalIntegral.integral_congr fun x _ => by ring
      rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (π * N)⁻¹)]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * π * N) (C := C0 * (ε / (4 * C0)))
        (f := fun x => (f τ (x, y) - f τ₁ (x, y)) * sin (↑n * x / ↑N)) fun x _ => by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans ((mul_one _).le.trans (hpt x))
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * N)] at hint
      calc (π * N)⁻¹ * |∫ x in (0 : ℝ)..(2 * π * N), (f τ (x, y) - f τ₁ (x, y)) * sin (↑n * x / ↑N)|
          ≤ (π * N)⁻¹ * (C0 * (ε / (4 * C0)) * (2 * π * N)) := mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ε / 2 := by field_simp; ring
        _ < ε := half_lt_self hε
  let term : ℕ → ℝ → ℝ := fun n τ =>
    if n = 0 then 0 else
      (((lam τ * (n : ℝ) / N) * (-S.UB (B τ) q.2 * cylModeS N (f τ) n q.2 +
          ∫ y' in S.P.E, gker (lam τ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeS N (f τ) n y'))) *
          cos ((n : ℝ) * q.1 / N) +
       ((lam τ * (n : ℝ) / N) * (S.UB (B τ) q.2 * cylModeC N (f τ) n q.2 -
          ∫ y' in S.P.E, gker (lam τ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * cylModeC N (f τ) n y'))) *
          sin ((n : ℝ) * q.1 / N))
  have hterm_cont : ∀ n : ℕ, ContinuousOn (term n) (Icc s₀ s_e) := fun n => by
    by_cases hn : n = 0
    · simp only [term, hn, ↓reduceIte]; exact continuousOn_const
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      set κ₀ : ℝ := lam_min * (n : ℝ) / N
      have hκ₀_pos : 0 < κ₀ := by positivity
      have hκ_c : ContinuousOn (fun τ => lam τ * (n : ℝ) / N) (Icc s₀ s_e) :=
        (hlam_c.mul continuousOn_const).div_const _
      have hκ_ge : ∀ τ ∈ Icc s₀ s_e, κ₀ ≤ lam τ * (n : ℝ) / N := fun τ hτ =>
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hlam_ge τ hτ) hn_pos.le) hNpos.le
      have hgker_int : IntegrableOn (fun y' => gker κ₀ (q.2 - y') * (Mp * (2 * C0 * A))) S.P.E volume := by
        have h1 : IntegrableOn (fun y' => gkerRaw κ₀ (q.2 - y')) S.P.E volume :=
          ((gkerRaw_L1_integral hκ₀_pos).1.comp_sub_left q.2).integrableOn
        have hgk_eq : ∀ y', gker κ₀ (q.2 - y') = gkerRaw κ₀ (q.2 - y') := fun _ => by
          unfold gker gkerRaw; rfl
        have heq : (fun y' => gker κ₀ (q.2 - y') * (Mp * (2 * C0 * A))) =
            fun y' => (Mp * (2 * C0 * A)) * gkerRaw κ₀ (q.2 - y') :=
          funext fun y' => by rw [hgk_eq y']; ring
        rw [heq]; exact h1.const_mul _
      have hne_ae : ∀ᵐ y' ∂(volume.restrict S.P.E), q.2 - y' ≠ 0 := by
        have h1 : ∀ᵐ y' ∂(volume : Measure ℝ), y' ≠ q.2 := by rw [ae_iff]; simp
        filter_upwards [ae_restrict_of_ae h1] with y' hy'
        exact sub_ne_zero.2 hy'.symm
      have hint_cont : ∀ (M_fn : ℝ → ℝ → ℝ),
          (∀ τ ∈ Icc s₀ s_e, ∀ y' ∈ S.P.E, |M_fn τ y'| ≤ 2 * C0 * A) →
          (∀ y' ∈ S.P.E, ContinuousOn (fun τ => M_fn τ y') (Icc s₀ s_e)) →
          (∀ τ ∈ Icc s₀ s_e, ContinuousOn (M_fn τ) S.P.E) →
          ContinuousOn (fun τ => ∫ y' in S.P.E, gker (lam τ * (n : ℝ) / N) (q.2 - y') * (S.P.p y' * M_fn τ y'))
            (Icc s₀ s_e) := fun M_fn hMbd hMcτ hMcy => by
        refine continuousOn_of_dominated (bound := fun y' => gker κ₀ (q.2 - y') * (Mp * (2 * C0 * A)))
          (fun τ _ => by
            have h1 : Measurable (fun y' : ℝ => gker (lam τ * (n : ℝ) / N) (q.2 - y')) :=
              measurable_const.mul ((gkerRaw_measurable (lam τ * (n : ℝ) / N)).comp ((measurable_const (a := q.2)).sub measurable_id))
            have hg_m : AEStronglyMeasurable (fun y' => gker (lam τ * (n : ℝ) / N) (q.2 - y')) (volume.restrict S.P.E) :=
              h1.aestronglyMeasurable
            exact hg_m.mul ((hp_cont.continuousOn.mul (hMcy τ ‹_›)).aestronglyMeasurable hmeasE))
          (fun τ hτ => by
            filter_upwards [ae_restrict_mem hmeasE, hne_ae] with y' hy' hne
            have hga := (gker_continuousOn_and_anti hκ₀_pos hne).2 (lam τ * (n : ℝ) / N) (hκ_ge τ hτ)
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hga.1, abs_mul]
            exact mul_le_mul hga.2 (mul_le_mul (hMp y' hy') (hMbd τ hτ y' hy') (abs_nonneg _) hMp_pos.le)
              (by positivity) (hga.1.trans hga.2))
          hgker_int ?_
        filter_upwards [ae_restrict_mem hmeasE, hne_ae] with y' hy' hne
        exact ((gker_continuousOn_and_anti hκ₀_pos hne).1.comp hκ_c fun τ hτ => hκ_ge τ hτ).mul
          (continuousOn_const.mul (hMcτ y' hy'))
      have hcy_cont : ∀ τ ∈ Icc s₀ s_e,
          ContinuousOn (fun y' => cylModeC N (f τ) n y') S.P.E ∧
          ContinuousOn (fun y' => cylModeS N (f τ) n y') S.P.E := fun τ hτ => by
        have hC_unif : ∀ y' ∈ S.P.E, ∀ x, |f τ (x, y')| ≤ C0 * A := fun y' hy' x =>
          hC0 hN hA (hf_per τ hτ) (hf_cont τ hτ) (hmLeRaw_mono_order (by omega) (hf_hm τ hτ)) (x, y') ⟨mem_univ _, hy'⟩
        constructor
        · have hcont_int : ContinuousOn (fun y' => ∫ x in (0 : ℝ)..(2 * π * N), f τ (x, y') * cos (↑n * x / ↑N)) S.P.E := by
            have hrew_int : (fun y' => ∫ x in (0 : ℝ)..(2 * π * N), f τ (x, y') * cos (↑n * x / ↑N)) =
                fun y' => ∫ x in Ioc (0 : ℝ) (2 * π * N), f τ (x, y') * cos (↑n * x / ↑N) :=
              funext fun _ => intervalIntegral.integral_of_le (by positivity)
            rw [hrew_int]
            refine continuousOn_of_dominated (bound := fun _ => C0 * A)
              (fun y' hy' => ((continuousOn_univ.1 ((hf_cont τ hτ).comp (continuous_id.prodMk continuous_const).continuousOn
                fun _ _ => ⟨mem_univ _, hy'⟩)).mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable)
              (fun y' hy' => Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_mul]
                exact (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)).trans ((mul_one _).le.trans (hC_unif y' hy' x)))
              (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
              (Eventually.of_forall fun x => ((hf_cont τ hτ).comp (continuousOn_const.prodMk continuousOn_id)
                fun y' hy' => ⟨mem_univ _, hy'⟩).mul continuousOn_const)
          exact continuousOn_const.mul hcont_int
        · have hcont_int : ContinuousOn (fun y' => ∫ x in (0 : ℝ)..(2 * π * N), f τ (x, y') * sin (↑n * x / ↑N)) S.P.E := by
            have hrew_int : (fun y' => ∫ x in (0 : ℝ)..(2 * π * N), f τ (x, y') * sin (↑n * x / ↑N)) =
                fun y' => ∫ x in Ioc (0 : ℝ) (2 * π * N), f τ (x, y') * sin (↑n * x / ↑N) :=
              funext fun _ => intervalIntegral.integral_of_le (by positivity)
            rw [hrew_int]
            refine continuousOn_of_dominated (bound := fun _ => C0 * A)
              (fun y' hy' => ((continuousOn_univ.1 ((hf_cont τ hτ).comp (continuous_id.prodMk continuous_const).continuousOn
                fun _ _ => ⟨mem_univ _, hy'⟩)).mul (Real.continuous_sin.comp (by fun_prop))).aestronglyMeasurable)
              (fun y' hy' => Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, abs_mul]
                exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (abs_nonneg _)).trans ((mul_one _).le.trans (hC_unif y' hy' x)))
              (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
              (Eventually.of_forall fun x => ((hf_cont τ hτ).comp (continuousOn_const.prodMk continuousOn_id)
                fun y' hy' => ⟨mem_univ _, hy'⟩).mul continuousOn_const)
          exact continuousOn_const.mul hcont_int
      have hUB_c : ContinuousOn (fun τ => S.UB (B τ) q.2) (Icc s₀ s_e) := by
        unfold Shear.UB; exact continuousOn_const.add (hB_c.mul continuousOn_const)
      have hIntS := hint_cont (fun τ y' => cylModeS N (f τ) n y')
        (fun τ hτ y' hy' => (hmode_bd τ hτ n y' hy').2) (fun y' hy' => (hmode_cont n y' hy').2)
        (fun τ hτ => (hcy_cont τ hτ).2)
      have hIntC := hint_cont (fun τ y' => cylModeC N (f τ) n y')
        (fun τ hτ y' hy' => (hmode_bd τ hτ n y' hy').1) (fun y' hy' => (hmode_cont n y' hy').1)
        (fun τ hτ => (hcy_cont τ hτ).1)
      simp only [term, hn, ↓reduceIte]
      exact ((hκ_c.mul ((hUB_c.neg.mul (hmode_cont n q.2 hq).2).add hIntS)).mul continuousOn_const).add
        ((hκ_c.mul ((hUB_c.mul (hmode_cont n q.2 hq).1).sub hIntC)).mul continuousOn_const)
  have hsum_cont : ∀ K : ℕ, ContinuousOn (fun τ => ∑ n ∈ Finset.range K, term n τ) (Icc s₀ s_e) := fun K => by
    induction K with
    | zero => simpa using continuousOn_const
    | succ K ih =>
      have : (fun τ => ∑ n ∈ Finset.range (K + 1), term n τ) = fun τ => (∑ n ∈ Finset.range K, term n τ) + term K τ :=
        funext fun τ => Finset.sum_range_succ _ K
      rw [this]; exact ih.add (hterm_cont K)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun K τ => ∑ n ∈ Finset.range K, term n τ)
    (fun K => (hsum_cont K).aestronglyMeasurable measurableSet_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  have hlamτ : 0 < lam τ := lt_of_lt_of_le hlm (hlam_ge τ hτ)
  have hf4 := hmLeRaw_mono_order hr (hf_hm τ hτ)
  rw [flatL_eq_tsum_of_hm4 ϱ hS hN hlamτ (B τ) hA (hf_per τ hτ) (hf_cont τ hτ) hf4 hq]
  exact ((flatL_abs_le_of_hm4 ϱ hS).choose_spec.2 hN hlamτ (B τ) hA (hf_per τ hτ) (hf_cont τ hτ) hf4 hq).1.hasSum.tendsto_sum_nat

/-- Passing `HighFreq` through a uniformly convergent geometric series on `univ ×ˢ P.E`. -/
lemma highFreq_tsum_geom {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {u : ℕ → ℝ × ℝ → ℝ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hper : ∀ k, PerX N (u k)) (hcont : ∀ k, ContinuousOn (u k) (univ ×ˢ P.E))
    (hhm : ∀ k, HmLe N P 2 (u k) (B * ρ ^ k)) (hhi : ∀ k, HighFreq N P (u k)) :
    HighFreq N P (fun q => ∑' k, u k q) := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨C_0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  have htsum := hmLeRaw_tsum_geom hP hN le_rfl hB hρ0 hρ1 hper hcont hhm
  have hgeom : Summable (fun k : ℕ => C_0 * B * ρ ^ k) := (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  intro y hy
  have hpt_bd : ∀ k x, |u k (x, y)| ≤ C_0 * B * ρ ^ k := fun k x => by
    have := hC0 hN (mul_nonneg hB (pow_nonneg hρ0 k)) (hper k) (hcont k) (hhm k) (x, y) ⟨mem_univ _, hy⟩
    linarith
  have hcont_w : ∀ (w : ℝ → ℝ), Continuous w → (∀ x, |w x| ≤ 1) →
      (∀ k, ∫ x in (0 : ℝ)..(2 * π * N), u k (x, y) * w x = 0) →
      (∫ x in (0 : ℝ)..(2 * π * N), (∑' k, u k (x, y)) * w x) = 0 := fun w hw hwb hzero => by
    have hcS : ∀ K : ℕ, ContinuousOn (fun q => ∑ k ∈ Finset.range K, u k q) (univ ×ˢ P.E) := fun K => by
      induction K with
      | zero => simpa using continuousOn_const
      | succ K' ih' =>
        have : (fun q => ∑ k ∈ Finset.range (K' + 1), u k q) = fun q => (∑ k ∈ Finset.range K', u k q) + u K' q :=
          funext fun q => Finset.sum_range_succ _ K'
        rw [this]; exact ih'.add (hcont K')
    have hsum_int : ∀ K : ℕ, (∫ x in (0 : ℝ)..(2 * π * N), (∑ k ∈ Finset.range K, u k (x, y)) * w x) = 0 := fun K => by
      induction K with
      | zero => simp
      | succ K ih =>
        have hrew : (fun x => (∑ k ∈ Finset.range (K + 1), u k (x, y)) * w x) =
            fun x => (∑ k ∈ Finset.range K, u k (x, y)) * w x + u K (x, y) * w x :=
          funext fun x => by rw [Finset.sum_range_succ, add_mul]
        have hS_c : Continuous fun x => (∑ k ∈ Finset.range K, u k (x, y)) * w x :=
          (continuousOn_univ.1 ((hcS K).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)).mul hw
        have hu_c : Continuous fun x => u K (x, y) * w x :=
          (continuousOn_univ.1 ((hcont K).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)).mul hw
        rw [hrew, intervalIntegral.integral_add (hS_c.intervalIntegrable _ _) (hu_c.intervalIntegrable _ _), ih, hzero K, add_zero]
    have hlim : Tendsto (fun K : ℕ => ∫ x in (0 : ℝ)..(2 * π * N), (∑ k ∈ Finset.range K, u k (x, y)) * w x)
        atTop (𝓝 (∫ x in (0 : ℝ)..(2 * π * N), (∑' k, u k (x, y)) * w x)) := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π * N)]
      refine tendsto_integral_of_dominated_convergence (fun _ => C_0 * B / (1 - ρ))
        (fun K => ((continuousOn_univ.1 ((hcS K).comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ => ⟨mem_univ _, hy⟩)).mul hw).aestronglyMeasurable)
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        (fun K => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul_of_nonneg_left (hwb x) (abs_nonneg _)).trans ((mul_one _).le.trans ?_)
          calc |∑ k ∈ Finset.range K, u k (x, y)| ≤ ∑ k ∈ Finset.range K, |u k (x, y)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ k ∈ Finset.range K, C_0 * B * ρ ^ k := Finset.sum_le_sum fun k _ => hpt_bd k x
            _ ≤ ∑' k, C_0 * B * ρ ^ k := hgeom.sum_le_tsum _ (fun _ _ => by positivity)
            _ = C_0 * B / (1 - ρ) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, div_eq_mul_inv])
        (Eventually.of_forall fun x => ((htsum.1 (x, y) ⟨mem_univ _, hy⟩).hasSum.tendsto_sum_nat).mul_const (w x))
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun K => (hsum_int K).symm)
  have hπN : (π * (N : ℝ))⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  refine ⟨?_, fun n hn1 hn2 => ⟨?_, ?_⟩⟩
  · have h1 := hcont_w (fun _ => (1 : ℝ)) continuous_const (fun _ => by norm_num)
      fun k => by simpa only [mul_one] using (hhi k y hy).1
    simpa only [mul_one] using h1
  · unfold fcos; rw [hcont_w (fun x => cos ((n : ℝ) * x / N)) (Real.continuous_cos.comp (by fun_prop))
      (fun _ => abs_cos_le_one _) fun k => (mul_eq_zero.1 ((hhi k y hy).2 n hn1 hn2).1).resolve_left hπN, mul_zero]
  · unfold fsin; rw [hcont_w (fun x => sin ((n : ℝ) * x / N)) (Real.continuous_sin.comp (by fun_prop))
      (fun _ => abs_sin_le_one _) fun k => (mul_eq_zero.1 ((hhi k y hy).2 n hn1 hn2).2).resolve_left hπN, mul_zero]

private lemma uniqueDiffOn_univ_prod_E_early {P : Profile} (hP : P.IsStrip) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi
  change UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ symE P.lo P.hi)
  rw [symE_eq_union hlo]
  exact uniqueDiffOn_univ.prod fun y hy => hy.elim
    (fun h => (uniqueDiffOn_Icc (show -P.hi < -P.lo by linarith) y h).mono subset_union_left)
    (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right)

private lemma dxRaw_abs_and_add_of_hm3 {P : Profile} (hP : P.IsStrip) {N : ℕ} (hN : 1 ≤ N)
    {C1 : ℝ} (hC1_pos : 0 < C1)
    (hC1 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A → PerXRaw (↑N) f →
      ContinuousOn f (univ ×ˢ symE P.lo P.hi) → HmLeRaw (↑N) P.lo P.hi (1 + 2) f A →
      ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE P.lo P.hi) ∧
      ∀ r ≤ 1, ∀ q ∈ univ ×ˢ symE P.lo P.hi, ‖iteratedFDerivWithin ℝ r f (univ ×ˢ symE P.lo P.hi) q‖ ≤ C1 * A) :
    (∀ {f : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A → PerX N f → ContinuousOn f (univ ×ˢ P.E) →
      HmLe N P 3 f A → ∀ {p : ℝ × ℝ}, p.2 ∈ P.E →
        DifferentiableAt ℝ (fun x => f (x, p.2)) p.1 ∧ |dxRaw f p| ≤ C1 * A) ∧
    (∀ {f g : ℝ × ℝ → ℝ} {Af Ag : ℝ}, 0 ≤ Af → 0 ≤ Ag →
      PerX N f → ContinuousOn f (univ ×ˢ P.E) → HmLe N P 3 f Af →
      PerX N g → ContinuousOn g (univ ×ˢ P.E) → HmLe N P 3 g Ag →
      ∀ {p : ℝ × ℝ}, p.2 ∈ P.E → dxRaw (fun a => f a + g a) p = dxRaw f p + dxRaw g p) := by
  have huE := uniqueDiffOn_univ_prod_E_early hP
  have h1 : ∀ {f : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A → PerX N f → ContinuousOn f (univ ×ˢ P.E) →
      HmLe N P 3 f A → ∀ {p : ℝ × ℝ}, p.2 ∈ P.E →
        DifferentiableAt ℝ (fun x => f (x, p.2)) p.1 ∧ |dxRaw f p| ≤ C1 * A := by
    intro f A hA hp hc hh p hpE
    have hcd := hC1 N f A hN hA hp hc hh
    have hfd := (hcd.1.differentiableOn (by simp) p ⟨mem_univ _, hpE⟩).hasFDerivWithinAt
    have hline : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hda := (hfd.comp_hasDerivWithinAt p.1 hline.hasDerivWithinAt
      (fun x _ => Set.mk_mem_prod (mem_univ x) hpE)).hasDerivAt univ_mem
    refine ⟨hda.differentiableAt, ?_⟩
    have hdx_eq : dxRaw f p = fderivWithin ℝ f (univ ×ˢ P.E) p ((1 : ℝ), (0 : ℝ)) := hda.deriv
    rw [hdx_eq]
    have hbd1 : ‖iteratedFDerivWithin ℝ 1 f (univ ×ˢ P.E) p‖ ≤ C1 * A := hcd.2 1 le_rfl p ⟨mem_univ _, hpE⟩
    rw [norm_iteratedFDerivWithin_one f (huE p ⟨mem_univ _, hpE⟩)] at hbd1
    have hop := ContinuousLinearMap.le_opNorm (fderivWithin ℝ f (univ ×ˢ P.E) p) ((1 : ℝ), (0 : ℝ))
    have hnorm1 : ‖((1 : ℝ), (0 : ℝ))‖ ≤ 1 := by simp [Prod.norm_def]
    calc |fderivWithin ℝ f (univ ×ˢ P.E) p ((1 : ℝ), (0 : ℝ))|
        = ‖fderivWithin ℝ f (univ ×ˢ P.E) p ((1 : ℝ), (0 : ℝ))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderivWithin ℝ f (univ ×ˢ P.E) p‖ * ‖((1 : ℝ), (0 : ℝ))‖ := hop
      _ ≤ (C1 * A) * 1 := mul_le_mul hbd1 hnorm1 (norm_nonneg _) (mul_nonneg hC1_pos.le hA)
      _ = C1 * A := mul_one _
  exact ⟨h1, fun {f g Af Ag} hAf hAg hpf hcf hhf hpg hcg hhg {p} hpE =>
    deriv_fun_add (h1 hAf hpf hcf hhf hpE).1 (h1 hAg hpg hcg hhg hpE).1⟩

private lemma earlySolCore_htr_hm4 {P : Profile} (hP : P.IsStrip) {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m)
    {I : Set ℝ} {ε : ℝ} (hε : 0 ≤ ε) {pt : RawEarlyPert} (hpt : pt.OK N P m I ε)
    {C0 C1 C_mul : ℝ} (_hC0_pos : 0 < C0) (_hC1_pos : 0 < C1) (hCmul_pos : 0 < C_mul)
    (hC0 : ∀ {N : ℕ}, 1 ≤ N → ∀ {f : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A → PerXRaw (↑N) f →
      ContinuousOn f (univ ×ˢ symE P.lo P.hi) → HmLeRaw (↑N) P.lo P.hi 2 f A →
      ∀ q ∈ univ ×ˢ symE P.lo P.hi, |f q| ≤ C0 * A)
    (hC1 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A → PerXRaw (↑N) f →
      ContinuousOn f (univ ×ˢ symE P.lo P.hi) → HmLeRaw (↑N) P.lo P.hi (1 + 2) f A →
      ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE P.lo P.hi) ∧
      ∀ r ≤ 1, ∀ q ∈ univ ×ˢ symE P.lo P.hi, ‖iteratedFDerivWithin ℝ r f (univ ×ˢ symE P.lo P.hi) q‖ ≤ C1 * A)
    (hmul : ∀ (N : ℕ), 1 ≤ N → ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      PerXRaw (↑N) g → ContinuousOn g (univ ×ˢ symE P.lo P.hi) → HmLeRaw (↑N) P.lo P.hi 4 g A →
      PerXRaw (↑N) f → ContinuousOn f (univ ×ˢ symE P.lo P.hi) → HmLeRaw (↑N) P.lo P.hi 4 f B →
      HmLeRaw (↑N) P.lo P.hi 4 (fun q => g q * f q) (C_mul * A * B)) :
    (∀ τ ∈ I, PerXRaw (↑N) (fun a => pt.csm τ a + pt.cr τ a) ∧
      ContinuousOn (fun a => pt.csm τ a + pt.cr τ a) (univ ×ˢ P.E) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ P.E → |pt.csm τ p + pt.cr τ p| ≤ (1 + C0) * ε)) ∧
    (∀ τ ∈ I, ∀ (u : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → PerX N u → ContinuousOn u (univ ×ˢ P.E) →
      HmLe N P (m - 1) u A →
      PerXRaw (↑N) (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw u a)) ∧
      ContinuousOn (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw u a)) (univ ×ˢ P.E) ∧
      HmLe N P 4 (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw u a))
        ((((4 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 : ℕ) + C_mul) * ε * A)) := by
  have hlo := hP.lo_pos; have hlt := hP.lo_lt_hi; have huE := uniqueDiffOn_univ_prod_E_early hP
  have hcr : ∀ τ ∈ I, PerX N (fun a => pt.csm τ a + pt.cr τ a) ∧
      ContinuousOn (fun a => pt.csm τ a + pt.cr τ a) (univ ×ˢ P.E) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ P.E → |pt.csm τ p + pt.cr τ p| ≤ (1 + C0) * ε) := fun τ hτ => by
    refine ⟨fun p => by simp only [(hpt.csm_bd τ hτ).1 p, (hpt.cr_bd τ hτ).per p],
      ((hpt.csm_bd τ hτ).2.1.continuousOn).add (hpt.cr_bd τ hτ).c1.continuousOn, fun p hpE => ?_⟩
    have h1 : |pt.csm τ p| ≤ ε := by
      have h0 := (hpt.csm_bd τ hτ).2.2 0 (Nat.zero_le _) p ⟨mem_univ _, hpE⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    have h2 : |pt.cr τ p| ≤ C0 * ε :=
      hC0 hN hε (hpt.cr_bd τ hτ).per (hpt.cr_bd τ hτ).c1.continuousOn
        (hmLeRaw_mono_order (by omega) (hpt.cr_bd τ hτ).bound) p ⟨mem_univ _, hpE⟩
    calc |pt.csm τ p + pt.cr τ p| ≤ |pt.csm τ p| + |pt.cr τ p| := abs_add_le _ _
      _ ≤ ε + C0 * ε := add_le_add h1 h2
      _ = (1 + C0) * ε := by ring
  refine ⟨hcr, fun τ hτ u A hA hup huc huh => ?_⟩
  have hdx_per : PerX N (dxRaw u) := fun p => by
    unfold dxRaw; dsimp only
    have h1 := deriv_comp_add_const (fun x => u (x, p.2)) (2 * π * ↑N) p.1
    have hfn : (fun x => u (x + 2 * π * ↑N, p.2)) = fun x => u (x, p.2) := funext fun x => hup (x, p.2)
    rw [hfn] at h1
    exact h1.symm
  have hcd1 : ContDiffOn ℝ (1 : ℕ) u (univ ×ˢ symE P.lo P.hi) :=
    (hC1 N u A hN hA hup huc (hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) huh)).1
  have hdx_cont : ContinuousOn (dxRaw u) (univ ×ˢ P.E) := by
    have hfd_c : ContinuousOn (fun p => fderivWithin ℝ u (univ ×ˢ P.E) p ((1 : ℝ), (0 : ℝ))) (univ ×ˢ P.E) :=
      (hcd1.continuousOn_fderivWithin huE (by simp)).clm_apply continuousOn_const
    refine hfd_c.congr fun p hp => ?_
    have hfd := (hcd1.differentiableOn (by simp) p hp).hasFDerivWithinAt
    have hline : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hfd.comp_hasDerivWithinAt p.1 hline.hasDerivWithinAt
      (fun x _ => Set.mk_mem_prod (mem_univ x) hp.2)).hasDerivAt univ_mem).deriv
  have hdx_hm4 : HmLe N P 4 (dxRaw u) A := hmLeRaw_dxRaw (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
    hlo hlt hup hcd1 (hmLeRaw_mono_order (m₁ := 4 + 1) (m₂ := m - 1) (by omega) huh)
  have hmeas_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hdx_int : IntegrableOn (dxRaw u) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) volume := by
    show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hdx_hm4.1
  have h1 := hmLeRaw_mul_cm (Nat.one_le_cast.2 hN) hlo hlt hε hA (hpt.csm_bd τ hτ).1
    ((hpt.csm_bd τ hτ).2.1.of_le (by exact_mod_cast (by omega : 4 ≤ m + 1)))
    (fun k hk q hq => (hpt.csm_bd τ hτ).2.2 k (by omega) q hq) hdx_int hdx_hm4
  have h2 := hmul N hN (pt.cr τ) (dxRaw u) ε A hε hA (hpt.cr_bd τ hτ).per (hpt.cr_bd τ hτ).c1.continuousOn
    (hmLeRaw_mono_order (by omega) (hpt.cr_bd τ hτ).bound) hdx_per hdx_cont hdx_hm4
  have hCcm_nn : (0 : ℝ) ≤ ((4 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 : ℕ) := by positivity
  have h3 := hmLeRaw_add_exact hlo (mul_nonneg (mul_nonneg hCcm_nn hε) hA) (mul_nonneg (mul_nonneg hCmul_pos.le hε) hA) h1 h2
  have h4 := hmLeRaw_smul (-1 : ℝ) (add_nonneg (mul_nonneg (mul_nonneg hCcm_nn hε) hA) (mul_nonneg (mul_nonneg hCmul_pos.le hε) hA)) h3
  have hrew_fn : (fun a => (-1 : ℝ) * (pt.csm τ a * dxRaw u a + pt.cr τ a * dxRaw u a)) =
      fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw u a) := funext fun _ => by ring
  have hrew_bd : |(-1 : ℝ)| * (((4 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 : ℕ) * ε * A + C_mul * ε * A) =
      (((4 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 : ℕ) + C_mul) * ε * A := by rw [abs_neg, abs_one, one_mul]; ring
  rw [hrew_fn, hrew_bd] at h4
  exact ⟨fun p => by have h1 := (hcr τ hτ).1 p; dsimp only at h1 ⊢; rw [h1, hdx_per p], ((hcr τ hτ).2.1.mul hdx_cont).neg, h4⟩

private lemma earlySolCore_tele_succ_pt (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 8 ≤ m) {lam B ε : ℝ} (hlam : 0 < lam) (hε : 0 ≤ ε)
    {csm cr : ℝ × ℝ → ℝ} {R : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ}
    (hR_lin : ∀ f g t p, p.2 ∈ S.P.E → R (fun a => f a + t * g a) p = R f p + t * R g p)
    (hR_bd : ∀ f A, PerX N f → ContinuousOn f (univ ×ˢ S.P.E) → HmLe N S.P (m - 1) f A →
      PerX N (R f) ∧ ContinuousOn (R f) (univ ×ˢ S.P.E) ∧ HmLe N S.P (m - 1) (R f) (ε * A))
    {C_tr : ℝ} (hCtr_nn : 0 ≤ C_tr)
    (htr : ∀ (u : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A → PerX N u → ContinuousOn u (univ ×ˢ S.P.E) → HmLe N S.P (m - 1) u A →
      PerXRaw (↑N) (fun a => -((csm a + cr a) * dxRaw u a)) ∧
      ContinuousOn (fun a => -((csm a + cr a) * dxRaw u a)) (univ ×ˢ S.P.E) ∧
      HmLe N S.P 4 (fun a => -((csm a + cr a) * dxRaw u a)) (C_tr * ε * A))
    (hdx_add : ∀ {f g : ℝ × ℝ → ℝ} {Af Ag : ℝ}, 0 ≤ Af → 0 ≤ Ag →
      PerX N f → ContinuousOn f (univ ×ˢ S.P.E) → HmLe N S.P 3 f Af →
      PerX N g → ContinuousOn g (univ ×ˢ S.P.E) → HmLe N S.P 3 g Ag →
      ∀ {p : ℝ × ℝ}, p.2 ∈ S.P.E → dxRaw (fun a => f a + g a) p = dxRaw f p + dxRaw g p)
    {S0 S1 S2 uL0 uH0 uL1 uH1 : ℝ × ℝ → ℝ} {BS B0 B1 : ℝ} (hBS : 0 ≤ BS) (hB0 : 0 ≤ B0) (hB1 : 0 ≤ B1)
    (hS0 : PerX N S0 ∧ ContinuousOn S0 (univ ×ˢ S.P.E) ∧ HmLe N S.P (m - 1) S0 BS)
    (hS1 : PerX N S1 ∧ ContinuousOn S1 (univ ×ˢ S.P.E) ∧ HmLe N S.P (m - 1) S1 BS)
    (huL0 : PerX N uL0 ∧ ContinuousOn uL0 (univ ×ˢ S.P.E) ∧ HmLe N S.P (m - 1) uL0 B0)
    (huH0 : PerX N uH0 ∧ ContinuousOn uH0 (univ ×ˢ S.P.E) ∧ HmLe N S.P (m - 1) uH0 B0)
    (huL1 : PerX N uL1 ∧ ContinuousOn uL1 (univ ×ˢ S.P.E) ∧ HmLe N S.P (m - 1) uL1 B1)
    (huH1 : PerX N uH1 ∧ ContinuousOn uH1 (univ ×ˢ S.P.E) ∧ HmLe N S.P (m - 1) uH1 B1)
    (hS1_eq : S1 = fun a => S0 a + (uL0 a + uH0 a))
    (hS2_eq : S2 = fun a => S1 a + 1 * (uL1 a + uH1 a))
    (Fval : ℝ) {p : ℝ × ℝ} (hpE : p.2 ∈ S.P.E) :
    (flatL ϱ S.P lam B S1 p - (csm p + cr p) * dxRaw S0 p + R S0 p + Fval +
      projH N (fun a => -((csm a + cr a) * dxRaw uH0 a)) p) +
    (flatL ϱ S.P lam B uL1 p + projL N (fun a => -((csm a + cr a) * dxRaw uL0 a) -
      (csm a + cr a) * dxRaw uH0 a + R (fun b => uL0 b + uH0 b) a) p) +
    (flatL ϱ S.P lam B uH1 p + projH N (fun a => -((csm a + cr a) * dxRaw uH1 a) +
      projH N (fun b => -((csm b + cr b) * dxRaw uL0 b) + R (fun c => uL0 c + uH0 c) b) a) p) =
    flatL ϱ S.P lam B S2 p - (csm p + cr p) * dxRaw S1 p + R S1 p + Fval +
      projH N (fun a => -((csm a + cr a) * dxRaw uH1 a)) p := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have htrL := htr uL0 B0 hB0 huL0.1 huL0.2.1 huL0.2.2
  have htrH := htr uH0 B0 hB0 huH0.1 huH0.2.1 huH0.2.2
  have htrH1 := htr uH1 B1 hB1 huH1.1 huH1.2.1 huH1.2.2
  have hsum0_per : PerXRaw (↑N) (fun a => uL0 a + uH0 a) := fun a => by
    change uL0 _ + uH0 _ = _; rw [huL0.1 a, huH0.1 a]
  have hsum0_cont : ContinuousOn (fun a => uL0 a + uH0 a) (univ ×ˢ S.P.E) := huL0.2.1.add huH0.2.1
  have hsum1_per : PerXRaw (↑N) (fun a => uL1 a + uH1 a) := fun a => by
    change uL1 _ + uH1 _ = _; rw [huL1.1 a, huH1.1 a]
  have hsum1_cont : ContinuousOn (fun a => uL1 a + uH1 a) (univ ×ˢ S.P.E) := huL1.2.1.add huH1.2.1
  have hR_0 := hR_bd (fun a => uL0 a + uH0 a) (B0 + B0) hsum0_per hsum0_cont
    (hmLeRaw_add_exact hlo hB0 hB0 huL0.2.2 huH0.2.2)
  have hR_04 : HmLe N S.P 4 (R (fun a => uL0 a + uH0 a)) (ε * (B0 + B0)) :=
    hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) hR_0.2.2
  let argH : ℝ × ℝ → ℝ := fun a => -((csm a + cr a) * dxRaw uL0 a) + R (fun b => uL0 b + uH0 b) a
  let argAll : ℝ × ℝ → ℝ := fun a => -((csm a + cr a) * dxRaw uL0 a) - (csm a + cr a) * dxRaw uH0 a + R (fun b => uL0 b + uH0 b) a
  have hargH_ok : PerXRaw (↑N) argH ∧ ContinuousOn argH (univ ×ˢ S.P.E) ∧
      HmLe N S.P 4 argH (C_tr * ε * B0 + ε * (B0 + B0)) :=
    ⟨fun a => by have h1 := htrL.1 a; dsimp only [argH] at h1 ⊢; rw [h1, hR_0.1 a],
     htrL.2.1.add hR_0.2.1, hmLeRaw_add_exact hlo (by positivity) (by positivity) htrL.2.2 hR_04⟩
  have hpb_argH := projLH_basic hlo hlt hN (by omega : 2 ≤ 4) (by positivity) hargH_ok.1 hargH_ok.2.1 hargH_ok.2.2
  have hfi_argH := projLH_freq_and_idem hS.strip hN (by omega : 2 ≤ 4) (by positivity) hargH_ok.1 hargH_ok.2.1 hargH_ok.2.2
  have hprojH_idem : projH N (projH N argH) p = projH N argH p :=
    ((projLH_freq_and_idem hS.strip hN (by omega : 2 ≤ 4) (by positivity)
      hpb_argH.2.2.2.1 hpb_argH.2.2.2.2.1 hpb_argH.2.2.2.2.2.1).2.2.2 hfi_argH.2.1 p ⟨mem_univ _, hpE⟩).2
  have hpl1 := projLH_linear hS.strip hN (by omega : 2 ≤ 4) (by positivity) (by positivity)
    htrH1.1 htrH1.2.1 htrH1.2.2 hpb_argH.2.2.2.1 hpb_argH.2.2.2.2.1 hpb_argH.2.2.2.2.2.1 1 p ⟨mem_univ _, hpE⟩
  have hpl2 := projLH_linear hS.strip hN (by omega : 2 ≤ 4) (by positivity) (by positivity)
    htrH.1 htrH.2.1 htrH.2.2 hargH_ok.1 hargH_ok.2.1 hargH_ok.2.2 1 p ⟨mem_univ _, hpE⟩
  have hargAll_eq : (fun a => -((csm a + cr a) * dxRaw uH0 a) + 1 * argH a) = argAll :=
    funext fun a => by dsimp [argH, argAll]; ring
  have hargAll_ok : PerXRaw (↑N) argAll ∧ ContinuousOn argAll (univ ×ˢ S.P.E) ∧
      HmLe N S.P 4 argAll (C_tr * ε * B0 + (C_tr * ε * B0 + ε * (B0 + B0))) := by
    rw [← hargAll_eq]
    refine ⟨fun a => by have h1 := htrH.1 a; dsimp only at h1 ⊢; rw [h1, hargH_ok.1 a],
      htrH.2.1.add (continuousOn_const.mul hargH_ok.2.1), ?_⟩
    rw [show (fun a => -((csm a + cr a) * dxRaw uH0 a) + 1 * argH a) =
        fun q => -((csm q + cr q) * dxRaw uH0 q) + argH q from funext fun _ => by ring]
    exact hmLeRaw_add_exact hlo (by positivity) (by positivity) htrH.2.2 hargH_ok.2.2
  have hpb_all := projLH_basic hlo hlt hN (by omega : 2 ≤ 4) (by positivity) hargAll_ok.1 hargAll_ok.2.1 hargAll_ok.2.2
  have hfl_add1 := flatL_linear_of_hm4 ϱ hS hN hlam B hBS (add_nonneg hB1 hB1)
    hS1.1 hS1.2.1 (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) hS1.2.2)
    hsum1_per hsum1_cont (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) (hmLeRaw_add_exact hlo hB1 hB1 huL1.2.2 huH1.2.2)) 1 hpE
  have hfl_add2 := flatL_linear_of_hm4 ϱ hS hN hlam B hB1 hB1
    huL1.1 huL1.2.1 (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) huL1.2.2)
    huH1.1 huH1.2.1 (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) huH1.2.2) 1 hpE
  have hdx_add1 := hdx_add hBS (add_nonneg hB0 hB0)
    hS0.1 hS0.2.1 (hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) hS0.2.2)
    (show PerX N (fun a => uL0 a + uH0 a) from hsum0_per) hsum0_cont
    (hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) (hmLeRaw_add_exact hlo hB0 hB0 huL0.2.2 huH0.2.2)) hpE
  have hdx_add2 := hdx_add hB0 hB0
    huL0.1 huL0.2.1 (hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) huL0.2.2)
    huH0.1 huH0.2.1 (hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) huH0.2.2) hpE
  have hR_add := hR_lin S0 (fun a => uL0 a + uH0 a) 1 p hpE
  rw [show (fun a => uL1 a + 1 * uH1 a) = fun a => uL1 a + uH1 a from funext fun _ => by ring, one_mul] at hfl_add2
  have hadd_arg : (fun a => -((csm a + cr a) * dxRaw uH1 a) + projH N argH a) =
      fun a => -((csm a + cr a) * dxRaw uH1 a) + 1 * projH N argH a := funext fun _ => by ring
  have hcomb : projH N (fun a => -((csm a + cr a) * dxRaw uH0 a)) p + projH N argH p = projH N argAll p := by
    have h2 := hpl2.2; rw [hargAll_eq, one_mul] at h2; exact h2.symm
  have hsplit := hpb_all.2.2.2.2.2.2 p ⟨mem_univ _, hpE⟩
  rw [hS2_eq, hfl_add1, one_mul, hfl_add2, hS1_eq, hdx_add1, hdx_add2,
    show (fun a => S0 a + (uL0 a + uH0 a)) = fun a => S0 a + 1 * (uL0 a + uH0 a) from funext fun _ => by ring,
    hR_add, one_mul]
  change _ + (_ + projL N argAll p) + (_ + projH N (fun a => -((csm a + cr a) * dxRaw uH1 a) + projH N argH a) p) = _
  rw [hadd_arg, hpl1.2, one_mul, hprojH_idem]
  dsimp [argAll] at hsplit
  linarith [hcomb, hsplit]

private lemma earlySolCore_mild_pt_bounds (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (α β : ℕ → ℝ)
    {A₁ B₀ B_tot C0 C1 C_fl C_mul : ℝ}
    (hA₁ : 0 ≤ A₁) (hB₀ : 0 ≤ B₀) (hBtot_nn : 0 ≤ B_tot)
    (_hC0_pos : 0 < C0) (_hC1_pos : 0 < C1) (hCfl_pos : 0 < C_fl) (hCmul_pos : 0 < C_mul)
    (hFA₁ : WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A₁)
    (hC0 : ∀ {N : ℕ}, 1 ≤ N → ∀ {f : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A → PerXRaw (↑N) f →
      ContinuousOn f (univ ×ˢ symE S.P.lo S.P.hi) → HmLeRaw (↑N) S.P.lo S.P.hi 2 f A →
      ∀ q ∈ univ ×ˢ symE S.P.lo S.P.hi, |f q| ≤ C0 * A)
    (hfl_bd : ∀ {N : ℕ}, 1 ≤ N → ∀ {lam : ℝ}, 0 < lam → ∀ (B : ℝ) {f : ℝ × ℝ → ℝ} {A : ℝ},
      0 ≤ A → PerXRaw (↑N) f → ContinuousOn f (univ ×ˢ S.P.E) → HmLeRaw (↑N) S.P.lo S.P.hi 4 f A →
      ∀ {q : ℝ × ℝ}, q.2 ∈ S.P.E →
        (Summable fun n => if n = 0 then 0 else
          lam * ↑n / ↑N * (-S.UB B q.2 * cylModeS N f n q.2 +
            ∫ y' in S.P.E, gker (lam * ↑n / ↑N) (q.2 - y') * (S.P.p y' * cylModeS N f n y')) * cos (↑n * q.1 / ↑N) +
          lam * ↑n / ↑N * (S.UB B q.2 * cylModeC N f n q.2 -
            ∫ y' in S.P.E, gker (lam * ↑n / ↑N) (q.2 - y') * (S.P.p y' * cylModeC N f n y')) * sin (↑n * q.1 / ↑N)) ∧
        |flatL ϱ S.P lam B f q| ≤ C_fl * (lam * (1 + |B|) + 1) * A)
    (hdx_diff_abs : ∀ {f : ℝ × ℝ → ℝ} {A : ℝ}, 0 ≤ A → PerX ctx.N f → ContinuousOn f (univ ×ˢ S.P.E) →
      HmLe ctx.N S.P 3 f A → ∀ {p : ℝ × ℝ}, p.2 ∈ S.P.E →
        DifferentiableAt ℝ (fun x => f (x, p.2)) p.1 ∧ |dxRaw f p| ≤ C1 * A)
    (hdx_add : ∀ {f g : ℝ × ℝ → ℝ} {Af Ag : ℝ}, 0 ≤ Af → 0 ≤ Ag →
      PerX ctx.N f → ContinuousOn f (univ ×ˢ S.P.E) → HmLe ctx.N S.P 3 f Af →
      PerX ctx.N g → ContinuousOn g (univ ×ˢ S.P.E) → HmLe ctx.N S.P 3 g Ag →
      ∀ {p : ℝ × ℝ}, p.2 ∈ S.P.E → dxRaw (fun a => f a + g a) p = dxRaw f p + dxRaw g p)
    (hcr_bd4 : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      PerXRaw (↑ctx.N) (fun a => pt.csm τ a + pt.cr τ a) ∧
      ContinuousOn (fun a => pt.csm τ a + pt.cr τ a) (univ ×ˢ S.P.E) ∧
      (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → |pt.csm τ p + pt.cr τ p| ≤ (1 + C0) * ctx.lv.Q ^ (-ep.Pm)))
    (htr_hm4 : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ (u : ℝ × ℝ → ℝ) (A : ℝ), 0 ≤ A →
      PerX ctx.N u → ContinuousOn u (univ ×ˢ S.P.E) → HmLe ctx.N S.P (m - 1) u A →
      PerXRaw (↑ctx.N) (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw u a)) ∧
      ContinuousOn (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw u a)) (univ ×ˢ S.P.E) ∧
      HmLe ctx.N S.P 4 (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw u a))
        ((((4 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 : ℕ) + C_mul) * ctx.lv.Q ^ (-ep.Pm) * A))
    {Sfn : ℕ → ℝ → ℝ × ℝ → ℝ}
    (huH_ok : ∀ k τ, τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) →
      PerX ctx.N ((earlyIter ctx cf pt F α β k).2 τ) ∧
      ContinuousOn ((earlyIter ctx cf pt F α β k).2 τ) (univ ×ˢ S.P.E) ∧
      HmLe ctx.N S.P (m - 1) ((earlyIter ctx cf pt F α β k).2 τ) (B₀ * earlyRho ep ctx.lv ^ k))
    (hSfn_ok : ∀ K τ, τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) →
      PerX ctx.N (Sfn K τ) ∧ ContinuousOn (Sfn K τ) (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P (m - 1) (Sfn K τ) (2 * B_tot))
    (huinf_ok : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      PerX ctx.N (earlySolCore ctx cf pt F α β τ) ∧ ContinuousOn (earlySolCore ctx cf pt F α β τ) (univ ×ˢ S.P.E) ∧
      HmLe ctx.N S.P (m - 1) (earlySolCore ctx cf pt F α β τ) (2 * B_tot))
    (htail_Sfn : ∀ K τ, τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) →
      HmLe ctx.N S.P (m - 1) (fun q => earlySolCore ctx cf pt F α β τ q - Sfn K τ q) (2 * B_tot * earlyRho ep ctx.lv ^ K))
    {p : ℝ × ℝ} (hpE : p.2 ∈ S.P.E) :
    let C_cm : ℝ := ((4 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 : ℕ)
    let M_err : ℝ :=
      (C_fl * (ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1) +
        (1 + C0) * ctx.lv.Q ^ (-ep.Pm) * C1 + C0 * ctx.lv.Q ^ (-ep.Pm)) * (2 * B_tot) +
      C0 * (5 * ((C_cm + C_mul) * ctx.lv.Q ^ (-ep.Pm) * B₀))
    let M_inf : ℝ :=
      (C_fl * (ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1) +
        (1 + C0) * ctx.lv.Q ^ (-ep.Pm) * C1 + C0 * ctx.lv.Q ^ (-ep.Pm)) * (2 * B_tot) + C0 * A₁
    (∀ K τ, τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) →
      |(flatL ϱ S.P (cf.lam τ) (cf.B τ) (Sfn (K + 1) τ) p -
          (pt.csm τ p + pt.cr τ p) * dxRaw (Sfn K τ) p + pt.R τ (Sfn K τ) p + F τ p +
          projH ctx.N (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw ((earlyIter ctx cf pt F α β K).2 τ) a)) p) -
        (flatL ϱ S.P (cf.lam τ) (cf.B τ) (earlySolCore ctx cf pt F α β τ) p -
          (pt.csm τ p + pt.cr τ p) * dxRaw (earlySolCore ctx cf pt F α β τ) p +
          pt.R τ (earlySolCore ctx cf pt F α β τ) p + F τ p)| ≤ M_err * earlyRho ep ctx.lv ^ K) ∧
    (∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      |flatL ϱ S.P (cf.lam τ) (cf.B τ) (earlySolCore ctx cf pt F α β τ) p -
        (pt.csm τ p + pt.cr τ p) * dxRaw (earlySolCore ctx cf pt F α β τ) p +
        pt.R τ (earlySolCore ctx cf pt F α β τ) p + F τ p| ≤ M_inf) := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hlam_all := hc.2.2.2.2.2.2.2.2.2.2.1
  have hB_all := hc.2.2.2.2.2.2.2.2.2.2.2.1
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hρ_nn : 0 ≤ earlyRho ep ctx.lv := mul_nonneg (mul_nonneg (by norm_num) ep.hCcoup_pos.le) (Real.rpow_nonneg hQpos.le _)
  have hρ_lt1 : earlyRho ep ctx.lv < 1 := by
    have hhalf : earlyRho ep ctx.lv ≤ 1 / 2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith
  let u_inf := earlySolCore ctx cf pt F α β
  set C_cm : ℝ := ((4 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 : ℕ)
  have hCcm_pos : 0 < C_cm := by dsimp [C_cm]; positivity
  constructor
  · intro K τ hτ
    have hlamB : cf.lam τ * (1 + |cf.B τ|) + 1 ≤ ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1 := by
      rw [abs_of_nonneg (hB_all τ hτ).1]
      exact add_le_add (mul_le_mul (hlam_all τ hτ).2.2 (add_le_add le_rfl (hB_all τ hτ).2)
        (add_nonneg zero_le_one (hB_all τ hτ).1) (Real.rpow_nonneg hQpos.le _)) le_rfl
    have htK1 := htail_Sfn (K + 1) τ hτ
    have htK := htail_Sfn K τ hτ
    have hρ_le1 : earlyRho ep ctx.lv ^ (K + 1) ≤ earlyRho ep ctx.lv ^ K := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hρ_nn K) hρ_lt1.le
    have h1_fl : |flatL ϱ S.P (cf.lam τ) (cf.B τ) (Sfn (K + 1) τ) p - flatL ϱ S.P (cf.lam τ) (cf.B τ) (u_inf τ) p| ≤
        C_fl * (ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1) * (2 * B_tot * earlyRho ep ctx.lv ^ K) := by
      have hlin := flatL_linear_of_hm4 ϱ hS ctx.hN (hlam_all τ hτ).1 (cf.B τ) (by positivity) (by positivity)
        (huinf_ok τ hτ).1 (huinf_ok τ hτ).2.1 (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) (huinf_ok τ hτ).2.2)
        (hSfn_ok (K + 1) τ hτ).1 (hSfn_ok (K + 1) τ hτ).2.1 (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) (hSfn_ok (K + 1) τ hτ).2.2) (-1) hpE
      have hsub_eq : (fun a => u_inf τ a + (-1 : ℝ) * Sfn (K + 1) τ a) = fun a => u_inf τ a - Sfn (K + 1) τ a :=
        funext fun _ => by ring
      rw [hsub_eq] at hlin
      have hbd := (hfl_bd ctx.hN (hlam_all τ hτ).1 (cf.B τ) (mul_nonneg (by positivity) (pow_nonneg hρ_nn (K + 1)))
        (fun a => by dsimp only [u_inf]; rw [(huinf_ok τ hτ).1 a, (hSfn_ok (K + 1) τ hτ).1 a])
        (show ContinuousOn (fun a => u_inf τ a - Sfn (K + 1) τ a) (univ ×ˢ S.P.E) from (huinf_ok τ hτ).2.1.sub (hSfn_ok (K + 1) τ hτ).2.1)
        (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) htK1) hpE).2
      rw [show flatL ϱ S.P (cf.lam τ) (cf.B τ) (Sfn (K + 1) τ) p - flatL ϱ S.P (cf.lam τ) (cf.B τ) (u_inf τ) p =
          -(flatL ϱ S.P (cf.lam τ) (cf.B τ) (fun a => u_inf τ a - Sfn (K + 1) τ a) p) by linarith only [hlin], abs_neg]
      exact hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hlamB hCfl_pos.le)
        (mul_le_mul_of_nonneg_left hρ_le1 (by positivity)) (by positivity) (by positivity))
    have h2_dx : |(pt.csm τ p + pt.cr τ p) * (dxRaw (u_inf τ) p - dxRaw (Sfn K τ) p)| ≤
        (1 + C0) * ctx.lv.Q ^ (-ep.Pm) * C1 * (2 * B_tot * earlyRho ep ctx.lv ^ K) := by
      have hsub_per : PerX ctx.N (fun a => u_inf τ a - Sfn K τ a) := fun a => by
        dsimp only [u_inf]; rw [(huinf_ok τ hτ).1 a, (hSfn_ok K τ hτ).1 a]
      have hsub_cont : ContinuousOn (fun a => u_inf τ a - Sfn K τ a) (univ ×ˢ S.P.E) :=
        (huinf_ok τ hτ).2.1.sub (hSfn_ok K τ hτ).2.1
      have hadd := hdx_add (mul_nonneg (by positivity) (pow_nonneg hρ_nn K)) (by positivity)
        hsub_per hsub_cont (hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) htK)
        (hSfn_ok K τ hτ).1 (hSfn_ok K τ hτ).2.1 (hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) (hSfn_ok K τ hτ).2.2) hpE
      have hfun : (fun a => (u_inf τ a - Sfn K τ a) + Sfn K τ a) = u_inf τ := funext fun _ => by ring
      rw [hfun] at hadd
      have hdx_sub : dxRaw (u_inf τ) p - dxRaw (Sfn K τ) p = dxRaw (fun a => u_inf τ a - Sfn K τ a) p := by linarith only [hadd]
      rw [hdx_sub, abs_mul]
      have h1 := (hcr_bd4 τ hτ).2.2 p hpE
      have h2 := (hdx_diff_abs (mul_nonneg (by positivity) (pow_nonneg hρ_nn K))
        hsub_per hsub_cont (hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) htK) hpE).2
      calc |pt.csm τ p + pt.cr τ p| * |dxRaw (fun a => u_inf τ a - Sfn K τ a) p|
          ≤ ((1 + C0) * ctx.lv.Q ^ (-ep.Pm)) * (C1 * (2 * B_tot * earlyRho ep ctx.lv ^ K)) :=
            mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (1 + C0) * ctx.lv.Q ^ (-ep.Pm) * C1 * (2 * B_tot * earlyRho ep ctx.lv ^ K) := by ring
    have h3_R : |pt.R τ (Sfn K τ) p - pt.R τ (u_inf τ) p| ≤
        C0 * ctx.lv.Q ^ (-ep.Pm) * (2 * B_tot * earlyRho ep ctx.lv ^ K) := by
      have hlin := hpt.R_lin τ hτ (u_inf τ) (Sfn K τ) (-1) p hpE
      have hfun : (fun a => u_inf τ a + (-1 : ℝ) * Sfn K τ a) = fun a => u_inf τ a - Sfn K τ a := funext fun _ => by ring
      rw [hfun] at hlin
      have hRbd := hpt.R_bd τ hτ (m - 1) (Or.inl rfl) (fun a => u_inf τ a - Sfn K τ a) (2 * B_tot * earlyRho ep ctx.lv ^ K)
        (fun a => by dsimp only [u_inf]; rw [(huinf_ok τ hτ).1 a, (hSfn_ok K τ hτ).1 a])
        (show ContinuousOn (fun a => u_inf τ a - Sfn K τ a) (univ ×ˢ S.P.E) from (huinf_ok τ hτ).2.1.sub (hSfn_ok K τ hτ).2.1) htK
      have habs := hC0 ctx.hN (by positivity) hRbd.1 hRbd.2.1 (hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega) hRbd.2.2) p ⟨mem_univ _, hpE⟩
      rw [show pt.R τ (Sfn K τ) p - pt.R τ (u_inf τ) p = -(pt.R τ (fun a => u_inf τ a - Sfn K τ a) p) by linarith only [hlin], abs_neg]
      exact habs.trans_eq (by ring)
    have h4_left : |projH ctx.N (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw ((earlyIter ctx cf pt F α β K).2 τ) a)) p| ≤
        C0 * (5 * ((C_cm + C_mul) * ctx.lv.Q ^ (-ep.Pm) * B₀)) * earlyRho ep ctx.lv ^ K := by
      have htr := htr_hm4 τ hτ ((earlyIter ctx cf pt F α β K).2 τ) (B₀ * earlyRho ep ctx.lv ^ K)
        (mul_nonneg hB₀ (pow_nonneg hρ_nn K)) (huH_ok K τ hτ).1 (huH_ok K τ hτ).2.1 (huH_ok K τ hτ).2.2
      have hpb := projLH_basic hlo hlt ctx.hN (by omega : 2 ≤ 4) (by positivity) htr.1 htr.2.1 htr.2.2
      have habs := hC0 ctx.hN (by positivity) hpb.2.2.2.1 hpb.2.2.2.2.1
        (hmLeRaw_mono_order (m₁ := 2) (m₂ := 4) (by omega) hpb.2.2.2.2.2.1) p ⟨mem_univ _, hpE⟩
      exact habs.trans_eq (by dsimp [C_cm]; norm_num; ring)
    have hsplit : (flatL ϱ S.P (cf.lam τ) (cf.B τ) (Sfn (K + 1) τ) p -
        (pt.csm τ p + pt.cr τ p) * dxRaw (Sfn K τ) p + pt.R τ (Sfn K τ) p + F τ p +
        projH ctx.N (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw ((earlyIter ctx cf pt F α β K).2 τ) a)) p) -
      (flatL ϱ S.P (cf.lam τ) (cf.B τ) (u_inf τ) p -
        (pt.csm τ p + pt.cr τ p) * dxRaw (u_inf τ) p + pt.R τ (u_inf τ) p + F τ p) =
      (flatL ϱ S.P (cf.lam τ) (cf.B τ) (Sfn (K + 1) τ) p - flatL ϱ S.P (cf.lam τ) (cf.B τ) (u_inf τ) p) +
      (pt.csm τ p + pt.cr τ p) * (dxRaw (u_inf τ) p - dxRaw (Sfn K τ) p) +
      (pt.R τ (Sfn K τ) p - pt.R τ (u_inf τ) p) +
      projH ctx.N (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw ((earlyIter ctx cf pt F α β K).2 τ) a)) p := by ring
    change |_ - _| ≤ _
    rw [hsplit]
    have htri : ∀ a b c d : ℝ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      linarith only [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
    exact (htri _ _ _ _).trans ((add_le_add (add_le_add (add_le_add h1_fl h2_dx) h3_R) h4_left).trans_eq (by dsimp only [C_cm]; ring))
  · intro τ hτ
    have hlamB : cf.lam τ * (1 + |cf.B τ|) + 1 ≤ ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1 := by
      rw [abs_of_nonneg (hB_all τ hτ).1]
      exact add_le_add (mul_le_mul (hlam_all τ hτ).2.2 (add_le_add le_rfl (hB_all τ hτ).2)
        (add_nonneg zero_le_one (hB_all τ hτ).1) (Real.rpow_nonneg hQpos.le _)) le_rfl
    have h1 := ((hfl_bd ctx.hN (hlam_all τ hτ).1 (cf.B τ) (by positivity) (huinf_ok τ hτ).1 (huinf_ok τ hτ).2.1
      (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) (huinf_ok τ hτ).2.2) hpE).2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamB hCfl_pos.le) (by positivity))
    have h2 : |(pt.csm τ p + pt.cr τ p) * dxRaw (u_inf τ) p| ≤
        (1 + C0) * ctx.lv.Q ^ (-ep.Pm) * C1 * (2 * B_tot) := by
      rw [abs_mul]
      calc |pt.csm τ p + pt.cr τ p| * |dxRaw (u_inf τ) p|
          ≤ ((1 + C0) * ctx.lv.Q ^ (-ep.Pm)) * (C1 * (2 * B_tot)) :=
            mul_le_mul ((hcr_bd4 τ hτ).2.2 p hpE)
              (hdx_diff_abs (by positivity) (huinf_ok τ hτ).1 (huinf_ok τ hτ).2.1
                (hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) (huinf_ok τ hτ).2.2) hpE).2
              (abs_nonneg _) (by positivity)
        _ = (1 + C0) * ctx.lv.Q ^ (-ep.Pm) * C1 * (2 * B_tot) := by ring
    have hRbd := hpt.R_bd τ hτ (m - 1) (Or.inl rfl) (u_inf τ) (2 * B_tot) (huinf_ok τ hτ).1 (huinf_ok τ hτ).2.1 (huinf_ok τ hτ).2.2
    have h3 : |pt.R τ (u_inf τ) p| ≤ C0 * ctx.lv.Q ^ (-ep.Pm) * (2 * B_tot) :=
      (hC0 ctx.hN (by positivity) hRbd.1 hRbd.2.1 (hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega) hRbd.2.2)
        p ⟨mem_univ _, hpE⟩).trans_eq (by ring)
    have h4 : |F τ p| ≤ C0 * A₁ :=
      hC0 ctx.hN hA₁ (hF.per τ hτ) (hF.cont τ hτ) (hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega)
        (hmLeRaw_mono_bound (mul_nonneg hA₁ (hom_01 τ hτ).1) (mul_le_of_le_one_right hA₁ (hom_01 τ hτ).2) (hFA₁ τ hτ)))
        p ⟨mem_univ _, hpE⟩
    have htri : ∀ a b c d : ℝ, |a - b + c + d| ≤ |a| + |b| + |c| + |d| := fun a b c d => by
      linarith only [abs_add_le (a - b + c) d, abs_add_le (a - b) c, abs_sub a b]
    exact (htri _ _ _ _).trans ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans_eq (by ring))

/-- Exact `MildSol` equation for `earlySolCore` via `K → K + 1` telescoping + Dominated Convergence. -/
lemma earlySolCore_mildSol (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (α β : ℕ → ℝ) :
    MildSol S.P (Icc cf.s0 (ctx.lv.se ctx.lamf))
      (fun s f p => flatL ϱ S.P (cf.lam s) (cf.B s) f p -
        (pt.csm s p + pt.cr s p) * dxRaw f p + pt.R s f p + F s p)
      (earlySolCore ctx cf pt F α β) := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hNpos : (0 : ℝ) < ctx.N := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ctx.hN)
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQ2 : 2 ≤ ctx.lv.Q := hc.1
  have hQpos : 0 < ctx.lv.Q := by linarith
  have hLpos : 0 < ctx.lv.L := by linarith [ep.hL0_ge2.trans ctx.hL]
  have hlamf_pos : 0 < ctx.lamf := by
    have hh := hc.2.2.1; unfold Level.h at hh
    have hL12 : 0 < ctx.lv.L ^ (12 : ℕ) := by positivity
    exact (div_pos_iff_of_pos_right hL12).1 hh
  have hs_lt : cf.s0 < ctx.lv.se ctx.lamf := hc.2.2.2.1
  have hlam_c : ContinuousOn cf.lam (Icc cf.s0 (ctx.lv.se ctx.lamf)) := hc.2.2.2.2.2.2.1
  have hB_c : ContinuousOn cf.B (Icc cf.s0 (ctx.lv.se ctx.lamf)) := hc.2.2.2.2.2.2.2.1
  have hlam_all := hc.2.2.2.2.2.2.2.2.2.2.1
  have hB_all := hc.2.2.2.2.2.2.2.2.2.2.2.1
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hρ_nn : 0 ≤ earlyRho ep ctx.lv := mul_nonneg (mul_nonneg (by norm_num) ep.hCcoup_pos.le) (Real.rpow_nonneg hQpos.le _)
  have hρ_half : earlyRho ep ctx.lv ≤ 1 / 2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_lt1 : earlyRho ep ctx.lv < 1 := by linarith
  have h1mρ : 1 / 2 ≤ 1 - earlyRho ep ctx.lv := by linarith
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlam_ge : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), (5 / 6 : ℝ) * S.lamC ≤ cf.lam τ := fun τ hτ => by
    linarith [(hlam_all τ hτ).2.1]
  -- Extract bounds `A₁, A₂` and geometric rate `B₀ * ρ ^ k`
  obtain ⟨A1_raw, hF_w0⟩ := hF.bdd
  set A₁ : ℝ := |A1_raw|
  have hA₁ : 0 ≤ A₁ := abs_nonneg _
  have hFA₁ : WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A₁ :=
    fun s hs => hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hF_w0 s hs)
  obtain ⟨A₂, hA₂, _, hA₂_ran⟩ := ranP_hmLe0_unif hS ctx.hN hLpos hlamf_pos ctx.hAp
    (αn := fun _ => α) (βn := fun _ => β) (fun _ _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩)
  set B₀ : ℝ := ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)
  set M_p : ℝ := ((m + 1 : ℕ) : ℝ)
  have hpr := earlyIter_props ctx hcf hpt hF α β
  -- Shorthands
  let uL : ℕ → ℝ → ℝ × ℝ → ℝ := fun k => (earlyIter ctx cf pt F α β k).1
  let uH : ℕ → ℝ → ℝ × ℝ → ℝ := fun k => (earlyIter ctx cf pt F α β k).2
  let SL : ℕ → ℝ → ℝ × ℝ → ℝ := fun K τ q => ∑ k ∈ Finset.range K, uL k τ q
  let SH : ℕ → ℝ → ℝ × ℝ → ℝ := fun K τ q => ∑ k ∈ Finset.range K, uH k τ q
  let Sfn : ℕ → ℝ → ℝ × ℝ → ℝ := fun K τ q => SL K τ q + SH K τ q
  let uL_inf := earlySolL ctx cf pt F α β
  let uH_inf := earlySolH ctx cf pt F α β
  let u_inf := earlySolCore ctx cf pt F α β
  have huL_hm : ∀ k, ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HmLe ctx.N S.P (m - 1) (uL k τ) (B₀ * earlyRho ep ctx.lv ^ k) :=
    fun k τ hτ => hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hB₀ (pow_nonneg hρ_nn k)) (hom_01 τ hτ).1)
      (mul_le_of_le_one_right (mul_nonneg hB₀ (pow_nonneg hρ_nn k)) (hom_01 τ hτ).2)
      (((hpr k).2.2.2.2.2.2.2.2 (m - 1) A₁ A₂ (Or.inl rfl) hA₁ hA₂ hFA₁ hA₂_ran).1 τ hτ)
  have huH_hm : ∀ k, ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HmLe ctx.N S.P (m - 1) (uH k τ) (B₀ * earlyRho ep ctx.lv ^ k) :=
    fun k τ hτ => hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hB₀ (pow_nonneg hρ_nn k)) (hom_01 τ hτ).1)
      (mul_le_of_le_one_right (mul_nonneg hB₀ (pow_nonneg hρ_nn k)) (hom_01 τ hτ).2)
      (((hpr k).2.2.2.2.2.2.2.2 (m - 1) A₁ A₂ (Or.inl rfl) hA₁ hA₂ hFA₁ hA₂_ran).2 τ hτ)
  have htsumL : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      (∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E, Summable (fun k => uL k τ q)) ∧
      PerX ctx.N (uL_inf τ) ∧ ContinuousOn (uL_inf τ) (univ ×ˢ S.P.E) ∧
      HmLe ctx.N S.P (m - 1) (uL_inf τ) (((m - 1 + 1 : ℕ) : ℝ) * (B₀ / (1 - earlyRho ep ctx.lv))) ∧
      ∀ K : ℕ, HmLe ctx.N S.P (m - 1) (fun q => uL_inf τ q - SL K τ q)
        (((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv))) :=
    fun τ hτ => hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) hB₀ hρ_nn hρ_lt1
      (fun k => (hpr k).1.per τ hτ) (fun k => (hpr k).1.cont τ hτ) (fun k => huL_hm k τ hτ)
  have htsumH : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      (∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E, Summable (fun k => uH k τ q)) ∧
      PerX ctx.N (uH_inf τ) ∧ ContinuousOn (uH_inf τ) (univ ×ˢ S.P.E) ∧
      HmLe ctx.N S.P (m - 1) (uH_inf τ) (((m - 1 + 1 : ℕ) : ℝ) * (B₀ / (1 - earlyRho ep ctx.lv))) ∧
      ∀ K : ℕ, HmLe ctx.N S.P (m - 1) (fun q => uH_inf τ q - SH K τ q)
        (((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv))) :=
    fun τ hτ => hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) hB₀ hρ_nn hρ_lt1
      (fun k => (hpr k).2.2.2.1.per τ hτ) (fun k => (hpr k).2.2.2.1.cont τ hτ) (fun k => huH_hm k τ hτ)
  -- Uniform `PerX`, `ContinuousOn`, `HmLe (m - 1)` for `SL K, SH K, Sfn K, u_inf`
  set B_tot : ℝ := 2 * M_p * B₀
  have hBtot_nn : 0 ≤ B_tot := by positivity
  have hB_div_le : ((m - 1 + 1 : ℕ) : ℝ) * (B₀ / (1 - earlyRho ep ctx.lv)) ≤ B_tot := by
    have hm_le : ((m - 1 + 1 : ℕ) : ℝ) ≤ M_p := by dsimp [M_p]; exact_mod_cast (by omega : m - 1 + 1 ≤ m + 1)
    have hdiv : B₀ / (1 - earlyRho ep ctx.lv) ≤ 2 * B₀ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [hB₀, hρ_half]
    calc ((m - 1 + 1 : ℕ) : ℝ) * (B₀ / (1 - earlyRho ep ctx.lv))
        ≤ M_p * (2 * B₀) := mul_le_mul hm_le hdiv (by positivity) (by positivity)
      _ = B_tot := by dsimp [B_tot]; ring
  have hSL_ok : ∀ K τ, τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) →
      PerX ctx.N (SL K τ) ∧ ContinuousOn (SL K τ) (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P (m - 1) (SL K τ) B_tot := fun K τ hτ => by
    induction K with
    | zero =>
      exact ⟨fun _ => rfl, continuousOn_const, hmLeRaw_mono_bound le_rfl hBtot_nn (hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => rfl))⟩
    | succ K ih =>
      have hsum_eq : SL (K + 1) τ = fun q => SL K τ q + uL K τ q := funext fun q => Finset.sum_range_succ _ K
      have hgeom_sum : ∀ n : ℕ, HmLe ctx.N S.P (m - 1) (SL n τ) (∑ k ∈ Finset.range n, B₀ * earlyRho ep ctx.lv ^ k) := fun n => by
        induction n with
        | zero => exact hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => rfl)
        | succ n ihn =>
          have heq : SL (n + 1) τ = fun q => SL n τ q + uL n τ q := funext fun q => Finset.sum_range_succ _ n
          rw [heq, Finset.sum_range_succ]
          exact hmLeRaw_add_exact hlo (Finset.sum_nonneg fun _ _ => mul_nonneg hB₀ (pow_nonneg hρ_nn _))
            (mul_nonneg hB₀ (pow_nonneg hρ_nn n)) ihn (huL_hm n τ hτ)
      have hsum_le : ∑ k ∈ Finset.range (K + 1), B₀ * earlyRho ep ctx.lv ^ k ≤ B_tot := by
        have h1 : ∑ k ∈ Finset.range (K + 1), B₀ * earlyRho ep ctx.lv ^ k ≤ ∑' k, B₀ * earlyRho ep ctx.lv ^ k :=
          ((summable_geometric_of_lt_one hρ_nn hρ_lt1).mul_left B₀).sum_le_tsum _ (fun _ _ => mul_nonneg hB₀ (pow_nonneg hρ_nn _))
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_nn hρ_lt1, ← div_eq_mul_inv] at h1
        have h2 : B₀ / (1 - earlyRho ep ctx.lv) ≤ 2 * B₀ := by rw [div_le_iff₀ (by linarith)]; nlinarith [hB₀, hρ_half]
        have hMp1 : (1 : ℝ) ≤ M_p := by dsimp [M_p]; exact_mod_cast (by omega : 1 ≤ m + 1)
        exact h1.trans (h2.trans (by dsimp [B_tot]; nlinarith))
      rw [hsum_eq]
      exact ⟨fun q => by dsimp only [uL]; rw [ih.1 q, (hpr K).1.per τ hτ q],
        ih.2.1.add ((hpr K).1.cont τ hτ),
        hmLeRaw_mono_bound (Finset.sum_nonneg fun _ _ => mul_nonneg hB₀ (pow_nonneg hρ_nn _)) hsum_le (by rw [← hsum_eq]; exact hgeom_sum (K + 1))⟩
  have hSH_ok : ∀ K τ, τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) →
      PerX ctx.N (SH K τ) ∧ ContinuousOn (SH K τ) (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P (m - 1) (SH K τ) B_tot := fun K τ hτ => by
    induction K with
    | zero =>
      exact ⟨fun _ => rfl, continuousOn_const, hmLeRaw_mono_bound le_rfl hBtot_nn (hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => rfl))⟩
    | succ K ih =>
      have hsum_eq : SH (K + 1) τ = fun q => SH K τ q + uH K τ q := funext fun q => Finset.sum_range_succ _ K
      have hgeom_sum : ∀ n : ℕ, HmLe ctx.N S.P (m - 1) (SH n τ) (∑ k ∈ Finset.range n, B₀ * earlyRho ep ctx.lv ^ k) := fun n => by
        induction n with
        | zero => exact hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => rfl)
        | succ n ihn =>
          have heq : SH (n + 1) τ = fun q => SH n τ q + uH n τ q := funext fun q => Finset.sum_range_succ _ n
          rw [heq, Finset.sum_range_succ]
          exact hmLeRaw_add_exact hlo (Finset.sum_nonneg fun _ _ => mul_nonneg hB₀ (pow_nonneg hρ_nn _))
            (mul_nonneg hB₀ (pow_nonneg hρ_nn n)) ihn (huH_hm n τ hτ)
      have hsum_le : ∑ k ∈ Finset.range (K + 1), B₀ * earlyRho ep ctx.lv ^ k ≤ B_tot := by
        have h1 : ∑ k ∈ Finset.range (K + 1), B₀ * earlyRho ep ctx.lv ^ k ≤ ∑' k, B₀ * earlyRho ep ctx.lv ^ k :=
          ((summable_geometric_of_lt_one hρ_nn hρ_lt1).mul_left B₀).sum_le_tsum _ (fun _ _ => mul_nonneg hB₀ (pow_nonneg hρ_nn _))
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ_nn hρ_lt1, ← div_eq_mul_inv] at h1
        have h2 : B₀ / (1 - earlyRho ep ctx.lv) ≤ 2 * B₀ := by rw [div_le_iff₀ (by linarith)]; nlinarith [hB₀, hρ_half]
        have hMp1 : (1 : ℝ) ≤ M_p := by dsimp [M_p]; exact_mod_cast (by omega : 1 ≤ m + 1)
        exact h1.trans (h2.trans (by dsimp [B_tot]; nlinarith))
      rw [hsum_eq]
      exact ⟨fun q => by dsimp only [uH]; rw [ih.1 q, (hpr K).2.2.2.1.per τ hτ q],
        ih.2.1.add ((hpr K).2.2.2.1.cont τ hτ),
        hmLeRaw_mono_bound (Finset.sum_nonneg fun _ _ => mul_nonneg hB₀ (pow_nonneg hρ_nn _)) hsum_le (by rw [← hsum_eq]; exact hgeom_sum (K + 1))⟩
  have hSfn_ok : ∀ K τ, τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) →
      PerX ctx.N (Sfn K τ) ∧ ContinuousOn (Sfn K τ) (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P (m - 1) (Sfn K τ) (2 * B_tot) := fun K τ hτ =>
    ⟨fun q => by dsimp [Sfn]; rw [(hSL_ok K τ hτ).1 q, (hSH_ok K τ hτ).1 q],
     (hSL_ok K τ hτ).2.1.add (hSH_ok K τ hτ).2.1,
     (by rw [two_mul]; exact hmLeRaw_add_exact hlo hBtot_nn hBtot_nn (hSL_ok K τ hτ).2.2 (hSH_ok K τ hτ).2.2)⟩
  have huinf_ok : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      PerX ctx.N (u_inf τ) ∧ ContinuousOn (u_inf τ) (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P (m - 1) (u_inf τ) (2 * B_tot) := fun τ hτ =>
    ⟨fun q => by
       change uL_inf τ (q.1 + 2 * π * ↑ctx.N, q.2) + uH_inf τ (q.1 + 2 * π * ↑ctx.N, q.2) = uL_inf τ q + uH_inf τ q
       rw [(htsumL τ hτ).2.1 q, (htsumH τ hτ).2.1 q],
     (htsumL τ hτ).2.2.1.add (htsumH τ hτ).2.2.1,
     (by
       rw [two_mul]
       exact hmLeRaw_add_exact hlo hBtot_nn hBtot_nn
         (hmLeRaw_mono_bound (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hB₀ (sub_pos.2 hρ_lt1).le)) hB_div_le (htsumL τ hτ).2.2.2.1)
         (hmLeRaw_mono_bound (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hB₀ (sub_pos.2 hρ_lt1).le)) hB_div_le (htsumH τ hτ).2.2.2.1))⟩
  have htail_Sfn : ∀ K τ, τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) →
      HmLe ctx.N S.P (m - 1) (fun q => u_inf τ q - Sfn K τ q) (2 * B_tot * earlyRho ep ctx.lv ^ K) := fun K τ hτ => by
    have hrew : (fun q => u_inf τ q - Sfn K τ q) = fun q => (uL_inf τ q - SL K τ q) + (uH_inf τ q - SH K τ q) :=
      funext fun q => by dsimp [u_inf, earlySolCore, Sfn]; ring
    have hbd_le : ((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)) ≤
        B_tot * earlyRho ep ctx.lv ^ K := by
      have h1 : ((m - 1 + 1 : ℕ) : ℝ) * (B₀ / (1 - earlyRho ep ctx.lv)) * earlyRho ep ctx.lv ^ K ≤
          B_tot * earlyRho ep ctx.lv ^ K := mul_le_mul_of_nonneg_right hB_div_le (pow_nonneg hρ_nn K)
      calc ((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv))
          = ((m - 1 + 1 : ℕ) : ℝ) * (B₀ / (1 - earlyRho ep ctx.lv)) * earlyRho ep ctx.lv ^ K := by ring
        _ ≤ B_tot * earlyRho ep ctx.lv ^ K := h1
    have hnn_k : 0 ≤ ((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ (pow_nonneg hρ_nn K)) (sub_pos.2 hρ_lt1).le)
    rw [hrew, show 2 * B_tot * earlyRho ep ctx.lv ^ K = B_tot * earlyRho ep ctx.lv ^ K + B_tot * earlyRho ep ctx.lv ^ K by ring]
    exact hmLeRaw_add_exact hlo (mul_nonneg hBtot_nn (pow_nonneg hρ_nn K)) (mul_nonneg hBtot_nn (pow_nonneg hρ_nn K))
      (hmLeRaw_mono_bound hnn_k hbd_le ((htsumL τ hτ).2.2.2.2 K))
      (hmLeRaw_mono_bound hnn_k hbd_le ((htsumH τ hτ).2.2.2.2 K))
  -- Sobolev/product/flatL constants
  obtain ⟨C0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  obtain ⟨C1, hC1_pos, hC1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  obtain ⟨C_fl, hCfl_pos, hfl_bd⟩ := flatL_abs_le_of_hm4 ϱ hS
  obtain ⟨C_mul, hCmul_pos, hmul⟩ := hmLeRaw_mul_hm hlo hlt (m := 4) (by omega)
  obtain ⟨hdx_diff_abs, hdx_add⟩ := dxRaw_abs_and_add_of_hm3 hS.strip ctx.hN hC1_pos hC1
  set C_cm : ℝ := ((4 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (4 : ℕ)
  have hCcm_pos : 0 < C_cm := by dsimp [C_cm]; positivity
  obtain ⟨hcr_bd4, htr_hm4⟩ := earlySolCore_htr_hm4 hS.strip ctx.hN hm hε hpt hC0_pos hC1_pos hCmul_pos hC0 hC1 hmul
  -- Fix `p` with `p.2 ∈ S.P.E`; prove `u_inf s p - u_inf cf.s0 p = ∫ τ in cf.s0..s, earlyRHS τ (u_inf τ) p` and `IntervalIntegrable`!
  have hbase : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      IntervalIntegrable (fun τ => flatL ϱ S.P (cf.lam τ) (cf.B τ) (u_inf τ) p -
          (pt.csm τ p + pt.cr τ p) * dxRaw (u_inf τ) p + pt.R τ (u_inf τ) p + F τ p)
        volume cf.s0 (ctx.lv.se ctx.lamf) ∧
      ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
        u_inf s p - u_inf cf.s0 p =
          ∫ τ in cf.s0..s, (flatL ϱ S.P (cf.lam τ) (cf.B τ) (u_inf τ) p -
            (pt.csm τ p + pt.cr τ p) * dxRaw (u_inf τ) p + pt.R τ (u_inf τ) p + F τ p) := by
    intro p hpE
    -- Integrand `gL k`, `gH k`, and `intK K`
    let gL : ℕ → ℝ → ℝ := fun k τ =>
      flatL ϱ S.P (cf.lam τ) (cf.B τ) (uL k τ) p +
        (if k = 0 then projL ctx.N (F τ) p else coupL ctx.N pt.csm pt.cr pt.R (uL (k - 1)) (uH (k - 1)) τ p)
    let gH : ℕ → ℝ → ℝ := fun k τ =>
      flatL ϱ S.P (cf.lam τ) (cf.B τ) (uH k τ) p +
        projH ctx.N (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (uH k τ) a) +
          (if k = 0 then projH ctx.N (F τ) a else coupH ctx.N pt.csm pt.cr pt.R (uL (k - 1)) (uH (k - 1)) τ a)) p
    let intK : ℕ → ℝ → ℝ := fun K τ =>
      flatL ϱ S.P (cf.lam τ) (cf.B τ) (Sfn (K + 1) τ) p -
        (pt.csm τ p + pt.cr τ p) * dxRaw (Sfn K τ) p + pt.R τ (Sfn K τ) p + F τ p +
        projH ctx.N (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (uH K τ) a)) p
    let intInf : ℝ → ℝ := fun τ =>
      flatL ϱ S.P (cf.lam τ) (cf.B τ) (u_inf τ) p -
        (pt.csm τ p + pt.cr τ p) * dxRaw (u_inf τ) p + pt.R τ (u_inf τ) p + F τ p
    -- Step A: `gL k` and `gH k` are `IntervalIntegrable` on `cf.s0..se` and satisfy the `k`-th mild equations!
    have hgL_mild : ∀ k, IntervalIntegrable (gL k) volume cf.s0 (ctx.lv.se ctx.lamf) ∧
        ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), uL k s p - uL k cf.s0 p = ∫ τ in cf.s0..s, gL k τ := fun k => by
      cases k with
      | zero =>
        obtain ⟨hFL, hFL_l, _, _, _⟩ := projLH_src_and_whm ctx hcf hF
        have hM := (ctx.hSolL_main cf hcf _ _ α β α β hFL hFL (fun τ hτ => ⟨hFL_l τ hτ, hFL_l τ hτ⟩)).2.2.2.2.1
        refine ⟨(hM cf.s0 ⟨le_rfl, hs_lt.le⟩ (ctx.lv.se ctx.lamf) ⟨hs_lt.le, le_rfl⟩ p hpE).1, fun s hs => ?_⟩
        exact (hM cf.s0 ⟨le_rfl, hs_lt.le⟩ s hs p hpE).2
      | succ k =>
        obtain ⟨huL_s, huL_c, huL_l, huH_s, huH_c, huH_h, _, _, _⟩ := hpr k
        obtain ⟨hcL, hcL_l, _, _, _⟩ := coupLH_src_and_whm ctx hcf hpt huL_s huL_c huL_l huH_s huH_c huH_h
        have hM := (ctx.hSolL_main cf hcf _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
          hcL hcL (fun τ hτ => ⟨hcL_l τ hτ, hcL_l τ hτ⟩)).2.2.2.2.1
        refine ⟨(hM cf.s0 ⟨le_rfl, hs_lt.le⟩ (ctx.lv.se ctx.lamf) ⟨hs_lt.le, le_rfl⟩ p hpE).1, fun s hs => ?_⟩
        exact (hM cf.s0 ⟨le_rfl, hs_lt.le⟩ s hs p hpE).2
    have hgH_mild : ∀ k, IntervalIntegrable (gH k) volume cf.s0 (ctx.lv.se ctx.lamf) ∧
        ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), uH k s p - uH k cf.s0 p = ∫ τ in cf.s0..s, gH k τ := fun k => by
      -- Forcing `Fk` for `uH k`
      let Fk : ℝ → ℝ × ℝ → ℝ := fun τ a =>
        if k = 0 then projH ctx.N (F τ) a else coupH ctx.N pt.csm pt.cr pt.R (uL (k - 1)) (uH (k - 1)) τ a
      have hFk_src : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) Fk := by
        cases k with
        | zero => exact (projLH_src_and_whm ctx hcf hF).2.2.1
        | succ k =>
          obtain ⟨huL_s, huL_c, huL_l, huH_s, huH_c, huH_h, _, _, _⟩ := hpr k
          exact (coupLH_src_and_whm ctx hcf hpt huL_s huL_c huL_l huH_s huH_c huH_h).2.2.1
      have hH_m := ep.hhigh_main ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt Fk hFk_src
      have huHk_eq : uH k = canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt Fk := by
        cases k <;> rfl
      -- `IntervalIntegrable` of `gH k` via `aestronglyMeasurable_flatL_of_hmContOn` + `aestronglyMeasurable_projLH` + uniform bound!
      have hflat_m : AEStronglyMeasurable (fun τ => flatL ϱ S.P (cf.lam τ) (cf.B τ) (uH k τ) p)
          (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) :=
        aestronglyMeasurable_flatL_of_hmContOn ϱ hS ctx.hN (by omega : 4 ≤ m - 1) (by positivity : (0 : ℝ) < (5 / 6) * S.lamC)
          hlam_c hB_c hlam_ge (mul_nonneg hB₀ (pow_nonneg hρ_nn k))
          (fun τ hτ => (hpr k).2.2.2.1.per τ hτ) (fun τ hτ => (hpr k).2.2.2.1.cont τ hτ)
          (fun τ hτ => huH_hm k τ hτ)
          (fun τ₁ hτ₁ δ hδ => by
            obtain ⟨η, hη, hη_bd⟩ := (hpr k).2.2.2.2.1 τ₁ hτ₁ δ hδ
            exact ⟨η, hη, fun τ hτ hd => hmLeRaw_mono_order (by omega) (hη_bd τ hτ hd)⟩) hpE
      have hdx_m : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
          AEStronglyMeasurable (fun τ => dxRaw (uH k τ) q) (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) := fun q hq => by
        refine aestronglyMeasurable_of_tendsto_ae atTop
          (f := fun j : ℕ => fun τ => (uH k τ (q.1 + ((j : ℝ) + 1)⁻¹, q.2) - uH k τ q) * ((j : ℝ) + 1))
          (fun j => (((hpr k).2.2.2.1.meas (q.1 + ((j : ℝ) + 1)⁻¹, q.2) hq).sub ((hpr k).2.2.2.1.meas q hq)).mul aestronglyMeasurable_const) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        have hda := (hdx_diff_abs (mul_nonneg hB₀ (pow_nonneg hρ_nn k))
          ((hpr k).2.2.2.1.per τ hτ) ((hpr k).2.2.2.1.cont τ hτ) (hmLeRaw_mono_order (by omega) (huH_hm k τ hτ)) hq).1
        have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hda.hasDerivAt).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
            (Eventually.of_forall fun j => Set.mem_compl_singleton_iff.2 (inv_ne_zero (by positivity))))
        refine hsl.congr fun j => ?_
        dsimp only [Function.comp_def, slope_def_field]; rw [inv_inv, smul_eq_mul, mul_comm]
      obtain ⟨AFk_raw, hFk_w⟩ := hFk_src.bdd
      set AFk : ℝ := |AFk_raw|
      have hFk_hm4 : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HmLe ctx.N S.P 4 (Fk τ) AFk := fun τ hτ =>
        hmLeRaw_mono_order (by omega) (hmLeRaw_of_abs_le
          (by rw [abs_mul, abs_of_nonneg (hom_01 τ hτ).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 τ hτ).2) (hFk_w τ hτ))
      set A_arg : ℝ := (C_cm + C_mul) * ctx.lv.Q ^ (-ep.Pm) * (B₀ * earlyRho ep ctx.lv ^ k) + AFk
      have hA_arg : 0 ≤ A_arg := add_nonneg (mul_nonneg (mul_nonneg (add_nonneg hCcm_pos.le hCmul_pos.le) hε)
        (mul_nonneg hB₀ (pow_nonneg hρ_nn k))) (abs_nonneg _)
      have harg_ok : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
          PerXRaw (↑ctx.N) (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (uH k τ) a) + Fk τ a) ∧
          ContinuousOn (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (uH k τ) a) + Fk τ a) (univ ×ˢ S.P.E) ∧
          HmLe ctx.N S.P 4 (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (uH k τ) a) + Fk τ a) A_arg := fun τ hτ => by
        have htr := htr_hm4 τ hτ (uH k τ) (B₀ * earlyRho ep ctx.lv ^ k) (mul_nonneg hB₀ (pow_nonneg hρ_nn k))
          ((hpr k).2.2.2.1.per τ hτ) ((hpr k).2.2.2.1.cont τ hτ) (huH_hm k τ hτ)
        exact ⟨fun a => by have h1 := htr.1 a; dsimp only at h1 ⊢; rw [h1, hFk_src.per τ hτ a], htr.2.1.add (hFk_src.cont τ hτ),
          hmLeRaw_add_exact hlo (by positivity) (abs_nonneg _) htr.2.2 (hFk_hm4 τ hτ)⟩
      have hprojH_m : AEStronglyMeasurable (fun τ => projH ctx.N (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (uH k τ) a) + Fk τ a) p)
          (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) :=
        (aestronglyMeasurable_projLH hS.strip ctx.hN (by omega : 2 ≤ 4) measurableSet_Icc
          (fun τ hτ => ⟨A_arg, hA_arg, (harg_ok τ hτ).1, (harg_ok τ hτ).2.1, (harg_ok τ hτ).2.2⟩)
          (fun q hq => ((((hpt.meas q hq).1.add (hpt.meas q hq).2.1).mul (hdx_m q hq)).neg).add (hFk_src.meas q hq)) hpE).2
      have hbd_gH : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
          |gH k τ| ≤ C_fl * (ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1) * (B₀ * earlyRho ep ctx.lv ^ k) +
            C0 * (5 * A_arg) := fun τ hτ => by
        have h1 := (hfl_bd ctx.hN (hlam_all τ hτ).1 (cf.B τ) (mul_nonneg hB₀ (pow_nonneg hρ_nn k))
          ((hpr k).2.2.2.1.per τ hτ) ((hpr k).2.2.2.1.cont τ hτ) (hmLeRaw_mono_order (m₁ := 4) (by omega) (huH_hm k τ hτ)) hpE).2
        have hlamB : cf.lam τ * (1 + |cf.B τ|) + 1 ≤ ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1 := by
          rw [abs_of_nonneg (hB_all τ hτ).1]
          exact add_le_add (mul_le_mul (hlam_all τ hτ).2.2 (add_le_add le_rfl (hB_all τ hτ).2)
            (by linarith [(hB_all τ hτ).1]) (Real.rpow_nonneg hQpos.le _)) le_rfl
        have h1' : |flatL ϱ S.P (cf.lam τ) (cf.B τ) (uH k τ) p| ≤
            C_fl * (ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1) * (B₀ * earlyRho ep ctx.lv ^ k) :=
          h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlamB hCfl_pos.le) (mul_nonneg hB₀ (pow_nonneg hρ_nn k)))
        have hpb := projLH_basic hlo hlt ctx.hN (by omega : 2 ≤ 4) hA_arg (harg_ok τ hτ).1 (harg_ok τ hτ).2.1 (harg_ok τ hτ).2.2
        have h2 : |projH ctx.N (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (uH k τ) a) + Fk τ a) p| ≤ C0 * (5 * A_arg) :=
          hC0 ctx.hN (by positivity) hpb.2.2.2.1 hpb.2.2.2.2.1
            (hmLeRaw_mono_order (m₁ := 2) (m₂ := 4) (by omega) (by simpa using hpb.2.2.2.2.2.1)) p ⟨mem_univ _, hpE⟩
        exact (abs_add_le _ _).trans (add_le_add h1' h2)
      constructor
      · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le]
        refine (integrableOn_const (C := C_fl * (ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1) *
            (B₀ * earlyRho ep ctx.lv ^ k) + C0 * (5 * A_arg))
            (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).mono'
          (hflat_m.add hprojH_m) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        rw [Real.norm_eq_abs]; exact hbd_gH τ hτ
      · intro s hs
        have hzero : uH k cf.s0 p = 0 := by rw [huHk_eq]; exact hH_m.2.2.2.1 p hpE
        have heq_m := hH_m.2.2.2.2.1 s hs p hpE
        rw [hzero, sub_zero, huHk_eq]
        exact heq_m.trans (intervalIntegral.integral_congr fun τ _ => by dsimp only [gH, Fk]; rw [huHk_eq])
    -- Step B: Exact `K → K + 1` telescoping identity!
    have htele : ∀ K : ℕ, IntervalIntegrable (intK K) volume cf.s0 (ctx.lv.se ctx.lamf) ∧
        ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), Sfn (K + 1) s p - Sfn (K + 1) cf.s0 p = ∫ τ in cf.s0..s, intK K τ := fun K => by
      induction K with
      | zero =>
        have hpt_eq : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), gL 0 τ + gH 0 τ = intK 0 τ := fun τ hτ => by
          have hF_hm4 : HmLe ctx.N S.P 4 (F τ) A₁ := hmLeRaw_mono_order (by omega)
            (hmLeRaw_mono_bound (mul_nonneg hA₁ (hom_01 τ hτ).1) (mul_le_of_le_one_right hA₁ (hom_01 τ hτ).2) (hFA₁ τ hτ))
          have hpbF := projLH_basic hlo hlt ctx.hN (by omega : 2 ≤ 4) hA₁ (hF.per τ hτ) (hF.cont τ hτ) hF_hm4
          have hfiF := projLH_freq_and_idem hS.strip ctx.hN (by omega : 2 ≤ 4) hA₁ (hF.per τ hτ) (hF.cont τ hτ) hF_hm4
          have htr0 := htr_hm4 τ hτ (uH 0 τ) B₀ hB₀ ((hpr 0).2.2.2.1.per τ hτ) ((hpr 0).2.2.2.1.cont τ hτ)
            (by simpa using huH_hm 0 τ hτ)
          have hplH := projLH_linear hS.strip ctx.hN (by omega : 2 ≤ 4) (by positivity) (by positivity)
            htr0.1 htr0.2.1 htr0.2.2 hpbF.2.2.2.1 hpbF.2.2.2.2.1 hpbF.2.2.2.2.2.1 1 p ⟨mem_univ _, hpE⟩
          have hfl_add := flatL_linear_of_hm4 ϱ hS ctx.hN (hlam_all τ hτ).1 (cf.B τ) hB₀ hB₀
            ((hpr 0).1.per τ hτ) ((hpr 0).1.cont τ hτ)
            (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) (by have h := huL_hm 0 τ hτ; rw [pow_zero, mul_one] at h; exact h))
            ((hpr 0).2.2.2.1.per τ hτ) ((hpr 0).2.2.2.1.cont τ hτ)
            (hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) (by have h := huH_hm 0 τ hτ; rw [pow_zero, mul_one] at h; exact h))
            1 hpE
          have hR0 : pt.R τ (Sfn 0 τ) p = 0 := by
            have h0eq : Sfn 0 τ = fun _ => (0 : ℝ) := funext fun _ => by simp [Sfn, SL, SH]
            rw [h0eq]
            have hbd0 := hpt.R_bd τ hτ (m - 1) (Or.inl rfl) (fun _ => 0) 0 (fun _ => rfl) continuousOn_const
              (hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => rfl))
            have habs := hC0 ctx.hN le_rfl hbd0.1 hbd0.2.1
              (hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega) (by have h := hbd0.2.2; rw [mul_zero] at h; exact h)) p ⟨mem_univ _, hpE⟩
            rw [mul_zero] at habs; exact abs_nonpos_iff.1 habs
          have hdx0 : dxRaw (Sfn 0 τ) p = 0 := by
            have h0eq : Sfn 0 τ = fun _ => (0 : ℝ) := funext fun _ => by simp [Sfn, SL, SH]
            rw [h0eq]; unfold dxRaw; simp
          have hS1_eq : Sfn 1 τ = fun a => uL 0 τ a + 1 * uH 0 τ a := funext fun a => by simp [Sfn, SL, SH]
          have hprojH_idemF : projH ctx.N (projH ctx.N (F τ)) p = projH ctx.N (F τ) p :=
            ((projLH_freq_and_idem hS.strip ctx.hN (by omega : 2 ≤ 4) (by positivity)
              hpbF.2.2.2.1 hpbF.2.2.2.2.1 hpbF.2.2.2.2.2.1).2.2.2 hfiF.2.1 p ⟨mem_univ _, hpE⟩).2
          dsimp only [gL, gH, intK]
          simp only [↓reduceIte, hR0, hdx0, mul_zero, sub_zero, add_zero]
          rw [hS1_eq, hfl_add, one_mul]
          have hadd1 : (fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (uH 0 τ) a) + projH ctx.N (F τ) a) =
              fun a => -((pt.csm τ a + pt.cr τ a) * dxRaw (uH 0 τ) a) + 1 * projH ctx.N (F τ) a := funext fun _ => by ring
          rw [hadd1, hplH.2, one_mul, hprojH_idemF]
          linarith [hpbF.2.2.2.2.2.2 p ⟨mem_univ _, hpE⟩]
        have hint : IntervalIntegrable (intK 0) volume cf.s0 (ctx.lv.se ctx.lamf) := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le]
          have hsum := ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le).1 (hgL_mild 0).1).add
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le).1 (hgH_mild 0).1)
          exact hsum.congr_fun (fun τ hτ => hpt_eq τ hτ) measurableSet_Icc
        refine ⟨hint, fun s hs => ?_⟩
        have hsub : Sfn 1 s p - Sfn 1 cf.s0 p = (uL 0 s p - uL 0 cf.s0 p) + (uH 0 s p - uH 0 cf.s0 p) := by
          simp [Sfn, SL, SH]; ring
        rw [hsub, (hgL_mild 0).2 s hs, (hgH_mild 0).2 s hs,
          ← intervalIntegral.integral_add ((hgL_mild 0).1.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)))
            ((hgH_mild 0).1.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)))]
        refine intervalIntegral.integral_congr fun τ hτ => hpt_eq τ ?_
        rw [uIcc_of_le hs.1] at hτ; exact ⟨hτ.1, hτ.2.trans hs.2⟩
      | succ K ih =>
        have hpt_eq : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), intK K τ + gL (K + 1) τ + gH (K + 1) τ = intK (K + 1) τ := fun τ hτ => by
          dsimp only [gL, gH, intK]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          exact earlySolCore_tele_succ_pt ϱ hS ctx.hN hm (hlam_all τ hτ).1 hε
            (hpt.R_lin τ hτ) (fun f A hp hc hh => hpt.R_bd τ hτ (m - 1) (Or.inl rfl) f A hp hc hh)
            (by positivity) (htr_hm4 τ hτ) hdx_add (by positivity)
            (mul_nonneg hB₀ (pow_nonneg hρ_nn K)) (mul_nonneg hB₀ (pow_nonneg hρ_nn (K + 1)))
            (hSfn_ok K τ hτ) (hSfn_ok (K + 1) τ hτ)
            ⟨(hpr K).1.per τ hτ, (hpr K).1.cont τ hτ, huL_hm K τ hτ⟩
            ⟨(hpr K).2.2.2.1.per τ hτ, (hpr K).2.2.2.1.cont τ hτ, huH_hm K τ hτ⟩
            ⟨(hpr (K + 1)).1.per τ hτ, (hpr (K + 1)).1.cont τ hτ, huL_hm (K + 1) τ hτ⟩
            ⟨(hpr (K + 1)).2.2.2.1.per τ hτ, (hpr (K + 1)).2.2.2.1.cont τ hτ, huH_hm (K + 1) τ hτ⟩
            (funext fun a => by simp only [Sfn, SL, SH, uL, uH, Finset.sum_range_succ]; ring)
            (funext fun a => by simp only [Sfn, SL, SH, uL, uH, Finset.sum_range_succ]; ring)
            (F τ p) hpE
        have hint : IntervalIntegrable (intK (K + 1)) volume cf.s0 (ctx.lv.se ctx.lamf) := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le]
          have hsum := (((intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le).1 ih.1).add
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le).1 (hgL_mild (K + 1)).1)).add
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le).1 (hgH_mild (K + 1)).1)
          exact hsum.congr_fun (fun τ hτ => hpt_eq τ hτ) measurableSet_Icc
        refine ⟨hint, fun s hs => ?_⟩
        have hsub : Sfn (K + 2) s p - Sfn (K + 2) cf.s0 p =
            (Sfn (K + 1) s p - Sfn (K + 1) cf.s0 p) + (uL (K + 1) s p - uL (K + 1) cf.s0 p) +
              (uH (K + 1) s p - uH (K + 1) cf.s0 p) := by
          simp only [Sfn, SL, SH, Finset.sum_range_succ]; ring
        have hsub_I : uIcc cf.s0 s ⊆ uIcc cf.s0 (ctx.lv.se ctx.lamf) :=
          uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2)
        rw [hsub, ih.2 s hs, (hgL_mild (K + 1)).2 s hs, (hgH_mild (K + 1)).2 s hs,
          ← intervalIntegral.integral_add (ih.1.mono_set hsub_I) ((hgL_mild (K + 1)).1.mono_set hsub_I),
          ← intervalIntegral.integral_add ((ih.1.add (hgL_mild (K + 1)).1).mono_set hsub_I) ((hgH_mild (K + 1)).1.mono_set hsub_I)]
        refine intervalIntegral.integral_congr fun τ hτ => hpt_eq τ ?_
        rw [uIcc_of_le hs.1] at hτ; exact ⟨hτ.1, hτ.2.trans hs.2⟩
    -- Step C: Uniform bound on `|intK K τ - intInf τ| ≤ M_err * ρ ^ K` and `|intInf τ| ≤ M_inf`!
    set M_err : ℝ :=
      (C_fl * (ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1) +
        (1 + C0) * ctx.lv.Q ^ (-ep.Pm) * C1 + C0 * ctx.lv.Q ^ (-ep.Pm)) * (2 * B_tot) +
      C0 * (5 * ((C_cm + C_mul) * ctx.lv.Q ^ (-ep.Pm) * B₀))
    have hMerr_nn : 0 ≤ M_err := by positivity
    set M_inf : ℝ :=
      (C_fl * (ctx.lv.Q ^ (3000 : ℝ) * (1 + ctx.lv.Q ^ (1500 : ℝ)) + 1) +
        (1 + C0) * ctx.lv.Q ^ (-ep.Pm) * C1 + C0 * ctx.lv.Q ^ (-ep.Pm)) * (2 * B_tot) + C0 * A₁
    obtain ⟨hdiff_bd, hinf_bd⟩ := earlySolCore_mild_pt_bounds ctx hcf hpt hF α β
      hA₁ hB₀ hBtot_nn hC0_pos hC1_pos hCfl_pos hCmul_pos hFA₁ hC0 hfl_bd hdx_diff_abs hdx_add
      hcr_bd4 htr_hm4 (fun k τ hτ => ⟨(hpr k).2.2.2.1.per τ hτ, (hpr k).2.2.2.1.cont τ hτ, huH_hm k τ hτ⟩)
      hSfn_ok huinf_ok htail_Sfn hpE
    have hpt_lim : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), Tendsto (fun K : ℕ => intK K τ) atTop (𝓝 (intInf τ)) := fun τ hτ => by
      have h0 : Tendsto (fun K : ℕ => M_err * earlyRho ep ctx.lv ^ K) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul M_err
      exact squeeze_zero_norm' (Eventually.of_forall fun K => by rw [Real.norm_eq_abs]; exact hdiff_bd K τ hτ) h0 |>
        tendsto_sub_nhds_zero_iff.1
    have hint_inf : IntervalIntegrable intInf volume cf.s0 (ctx.lv.se ctx.lamf) := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le]
      have hm_inf : AEStronglyMeasurable intInf (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) :=
        aestronglyMeasurable_of_tendsto_ae atTop (f := intK)
          (fun K => ((intervalIntegrable_iff_integrableOn_Icc_of_le hs_lt.le).1 (htele K).1).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hpt_lim τ hτ)
      refine (integrableOn_const (C := M_inf) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)).mono' hm_inf ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      rw [Real.norm_eq_abs]; exact hinf_bd τ hτ
    refine ⟨hint_inf, fun s hs => ?_⟩
    have hlim_rhs : Tendsto (fun K : ℕ => ∫ τ in cf.s0..s, intK K τ) atTop (𝓝 (∫ τ in cf.s0..s, intInf τ)) := by
      simp_rw [intervalIntegral.integral_of_le hs.1]
      refine tendsto_integral_of_dominated_convergence (fun _ => M_err + M_inf)
        (fun K => (((htele K).1.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs.1 hs.2))).1.aestronglyMeasurable))
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
        (fun K => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          have hτm : τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) := ⟨hτ.1.le, hτ.2.trans hs.2⟩
          rw [Real.norm_eq_abs]
          have h1 := hdiff_bd K τ hτm
          have h2 : M_err * earlyRho ep ctx.lv ^ K ≤ M_err :=
            mul_le_of_le_one_right hMerr_nn (pow_le_one₀ hρ_nn hρ_lt1.le)
          have h3 := hinf_bd τ hτm
          linarith only [h1, h2, h3, abs_sub_abs_le_abs_sub (intK K τ) (intInf τ)])
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          exact hpt_lim τ ⟨hτ.1.le, hτ.2.trans hs.2⟩)
    have hlim_lhs : Tendsto (fun K : ℕ => Sfn (K + 1) s p - Sfn (K + 1) cf.s0 p) atTop (𝓝 (u_inf s p - u_inf cf.s0 p)) := by
      have hlim_at : ∀ τ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), Tendsto (fun K : ℕ => Sfn (K + 1) τ p) atTop (𝓝 (u_inf τ p)) := fun τ hτ => by
        have hL := ((htsumL τ hτ).1 p ⟨mem_univ _, hpE⟩).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        have hH := ((htsumH τ hτ).1 p ⟨mem_univ _, hpE⟩).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        exact hL.add hH
      exact (hlim_at s hs).sub (hlim_at cf.s0 ⟨le_rfl, hs_lt.le⟩)
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun K => ((htele K).2 s hs).symm)
  -- Upgrade from `[cf.s0, s]` to arbitrary `s₁, s₂ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf)`!
  intro s₁ hs₁ s₂ hs₂ p hpE
  obtain ⟨hint_all, hbase_p⟩ := hbase p hpE
  have hint_12 : IntervalIntegrable (fun τ => flatL ϱ S.P (cf.lam τ) (cf.B τ) (u_inf τ) p -
      (pt.csm τ p + pt.cr τ p) * dxRaw (u_inf τ) p + pt.R τ (u_inf τ) p + F τ p) volume s₁ s₂ :=
    hint_all.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le hs₁.1 hs₁.2) (mem_uIcc_of_le hs₂.1 hs₂.2))
  have hint_01 := hint_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hs₁.1 hs₁.2))
  refine ⟨hint_12, ?_⟩
  have h1 := hbase_p s₁ hs₁; have h2 := hbase_p s₂ hs₂
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12
  linarith only [h1, h2, hadj]

/-- `WHmLe` bounds on `earlySolL`, `earlySolH`, `earlySolCore` and alignment `(e:alignment)` at `i ∈ {m - 1, m}`. -/
lemma earlySolCore_whm_and_align (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (α β : ℕ → ℝ) :
    ∀ (i : ℕ) (A₁ A₂ : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ A₁ → 0 ≤ A₂ →
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A₁ →
      HmLe ctx.N S.P 0 (ranP S ctx.lamf ctx.N ctx.Ap α β) A₂ →
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (earlySolL ctx cf pt F α β)
        (2 * ((m + 1 : ℕ) : ℝ) * (ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂))) ∧
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (earlySolH ctx cf pt F α β)
        (2 * ((m + 1 : ℕ) : ℝ) * (ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂))) ∧
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (earlySolCore ctx cf pt F α β)
        (ctx.lv.Q ^ ep.Cm * (A₁ + A₂)) ∧
      HmLe ctx.N S.P i (fun p => earlySolCore ctx cf pt F α β (ctx.lv.se ctx.lamf) p - liftZ S ctx.lamf ctx.N ctx.Ap α β p)
        (ctx.lv.Q ^ ep.Cm * A₁ + ctx.lv.L ^ ep.Cm / ctx.lv.Q * A₂) := by
  have hlo := hS.strip.lo_pos
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQ2 : 2 ≤ ctx.lv.Q := hc.1
  have hQpos : 0 < ctx.lv.Q := by linarith
  have hQ1 : 1 ≤ ctx.lv.Q := by linarith
  have hL2 : 2 ≤ ctx.lv.L := ep.hL0_ge2.trans ctx.hL
  have hLpos : 0 < ctx.lv.L := by linarith
  have hL1 : 1 ≤ ctx.lv.L := by linarith
  have hs_lt : cf.s0 < ctx.lv.se ctx.lamf := hc.2.2.2.1
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hom_se : ctx.lv.omega ctx.lamf α₀ (ctx.lv.se ctx.lamf) = 1 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_nn : 0 ≤ earlyRho ep ctx.lv := mul_nonneg (mul_nonneg (by norm_num) ep.hCcoup_pos.le) (Real.rpow_nonneg hQpos.le _)
  have hρ_half : earlyRho ep ctx.lv ≤ 1 / 2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_lt1 : earlyRho ep ctx.lv < 1 := by linarith
  have halign_tail : 4 * ((m + 1 : ℕ) : ℝ) ^ 3 * (2 * ep.C_coup * ctx.lv.Q ^ (2 * ep.C_0 - ep.Pm)) ≤ 1 / ctx.lv.Q :=
    hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h8m : 8 * ((m + 1 : ℕ) : ℝ) ^ 3 ≤ ctx.lv.Q := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL_pow : 2 ≤ ctx.lv.L ^ (ep.Cm - ep.Cm_L) := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  set M_p : ℝ := ((m + 1 : ℕ) : ℝ)
  have hMp1 : (1 : ℝ) ≤ M_p := by dsimp [M_p]; exact_mod_cast (by omega : 1 ≤ m + 1)
  have hMp_sq_le_cube : M_p ^ 2 ≤ M_p ^ 3 := by
    calc M_p ^ 2 = M_p ^ 2 * 1 := (mul_one _).symm
      _ ≤ M_p ^ 2 * M_p := mul_le_mul_of_nonneg_left hMp1 (sq_nonneg _)
      _ = M_p ^ 3 := by ring
  have hpr := earlyIter_props ctx hcf hpt hF α β
  intro i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran
  set B₀ : ℝ := ctx.lv.Q ^ ep.C_0 * (M_p * A₁ + A₂)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)
  have hi_le_m : ((i + 1 : ℕ) : ℝ) ≤ M_p := by dsimp [M_p]; exact_mod_cast (by omega : i + 1 ≤ m + 1)
  have hA_le : M_p * A₁ + A₂ ≤ M_p * (A₁ + A₂) := by
    have h1 : A₂ ≤ M_p * A₂ := by
      calc A₂ = 1 * A₂ := (one_mul _).symm
        _ ≤ M_p * A₂ := mul_le_mul_of_nonneg_right hMp1 hA₂
    linarith
  have hL_w : WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (earlySolL ctx cf pt F α β) (2 * M_p * B₀) := by
    intro s hs
    have hts := hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ i) (mul_nonneg hB₀ (hom_01 s hs).1) hρ_nn hρ_lt1
      (fun k => (hpr k).1.per s hs) (fun k => (hpr k).1.cont s hs)
      (fun k => by
        have h1 := ((hpr k).2.2.2.2.2.2.2.2 i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran).1 s hs
        rwa [show B₀ * earlyRho ep ctx.lv ^ k * ctx.lv.omega ctx.lamf α₀ s =
          B₀ * ctx.lv.omega ctx.lamf α₀ s * earlyRho ep ctx.lv ^ k by ring] at h1)
    have hle : ((i + 1 : ℕ) : ℝ) * (B₀ * ctx.lv.omega ctx.lamf α₀ s / (1 - earlyRho ep ctx.lv)) ≤
        2 * M_p * B₀ * ctx.lv.omega ctx.lamf α₀ s := by
      have hBw_nn : 0 ≤ B₀ * ctx.lv.omega ctx.lamf α₀ s := mul_nonneg hB₀ (hom_01 s hs).1
      have hdiv : B₀ * ctx.lv.omega ctx.lamf α₀ s / (1 - earlyRho ep ctx.lv) ≤ 2 * (B₀ * ctx.lv.omega ctx.lamf α₀ s) := by
        rw [div_le_iff₀ (sub_pos.2 hρ_lt1)]
        have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - earlyRho ep ctx.lv by linarith) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hBw_nn)
        linarith
      calc ((i + 1 : ℕ) : ℝ) * (B₀ * ctx.lv.omega ctx.lamf α₀ s / (1 - earlyRho ep ctx.lv))
          ≤ M_p * (2 * (B₀ * ctx.lv.omega ctx.lamf α₀ s)) :=
            mul_le_mul hi_le_m hdiv (div_nonneg hBw_nn (sub_pos.2 hρ_lt1).le) (by positivity)
        _ = 2 * M_p * B₀ * ctx.lv.omega ctx.lamf α₀ s := by ring
    exact hmLeRaw_mono_bound (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ (hom_01 s hs).1) (sub_pos.2 hρ_lt1).le)) hle hts.2.2.2.1
  have hH_w : WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (earlySolH ctx cf pt F α β) (2 * M_p * B₀) := by
    intro s hs
    have hts := hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ i) (mul_nonneg hB₀ (hom_01 s hs).1) hρ_nn hρ_lt1
      (fun k => (hpr k).2.2.2.1.per s hs) (fun k => (hpr k).2.2.2.1.cont s hs)
      (fun k => by
        have h1 := ((hpr k).2.2.2.2.2.2.2.2 i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran).2 s hs
        rwa [show B₀ * earlyRho ep ctx.lv ^ k * ctx.lv.omega ctx.lamf α₀ s =
          B₀ * ctx.lv.omega ctx.lamf α₀ s * earlyRho ep ctx.lv ^ k by ring] at h1)
    have hle : ((i + 1 : ℕ) : ℝ) * (B₀ * ctx.lv.omega ctx.lamf α₀ s / (1 - earlyRho ep ctx.lv)) ≤
        2 * M_p * B₀ * ctx.lv.omega ctx.lamf α₀ s := by
      have hBw_nn : 0 ≤ B₀ * ctx.lv.omega ctx.lamf α₀ s := mul_nonneg hB₀ (hom_01 s hs).1
      have hdiv : B₀ * ctx.lv.omega ctx.lamf α₀ s / (1 - earlyRho ep ctx.lv) ≤ 2 * (B₀ * ctx.lv.omega ctx.lamf α₀ s) := by
        rw [div_le_iff₀ (sub_pos.2 hρ_lt1)]
        have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - earlyRho ep ctx.lv by linarith) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hBw_nn)
        linarith
      calc ((i + 1 : ℕ) : ℝ) * (B₀ * ctx.lv.omega ctx.lamf α₀ s / (1 - earlyRho ep ctx.lv))
          ≤ M_p * (2 * (B₀ * ctx.lv.omega ctx.lamf α₀ s)) :=
            mul_le_mul hi_le_m hdiv (div_nonneg hBw_nn (sub_pos.2 hρ_lt1).le) (by positivity)
        _ = 2 * M_p * B₀ * ctx.lv.omega ctx.lamf α₀ s := by ring
    exact hmLeRaw_mono_bound (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ (hom_01 s hs).1) (sub_pos.2 hρ_lt1).le)) hle hts.2.2.2.1
  have h4Mp_le_Q : 4 * M_p ^ 2 ≤ ctx.lv.Q := by linarith [hMp_sq_le_cube, h8m, sq_nonneg M_p]
  have hQCm_ge : 4 * M_p ^ 2 * ctx.lv.Q ^ ep.C_0 ≤ ctx.lv.Q ^ ep.Cm := by
    calc 4 * M_p ^ 2 * ctx.lv.Q ^ ep.C_0
        ≤ ctx.lv.Q * ctx.lv.Q ^ ep.C_0 := mul_le_mul_of_nonneg_right h4Mp_le_Q (Real.rpow_nonneg hQpos.le _)
      _ = ctx.lv.Q ^ (1 + ep.C_0) := by rw [Real.rpow_add hQpos, Real.rpow_one]
      _ ≤ ctx.lv.Q ^ ep.Cm := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith [ep.hCm_ge])
  have hCore_w : WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (earlySolCore ctx cf pt F α β)
      (ctx.lv.Q ^ ep.Cm * (A₁ + A₂)) := by
    intro s hs
    have hsum := hmLeRaw_add_exact hlo (mul_nonneg (by positivity) (hom_01 s hs).1)
      (mul_nonneg (by positivity) (hom_01 s hs).1) (hL_w s hs) (hH_w s hs)
    have hle : 2 * M_p * B₀ * ctx.lv.omega ctx.lamf α₀ s + 2 * M_p * B₀ * ctx.lv.omega ctx.lamf α₀ s ≤
        ctx.lv.Q ^ ep.Cm * (A₁ + A₂) * ctx.lv.omega ctx.lamf α₀ s := by
      have h1 : 4 * M_p * B₀ ≤ ctx.lv.Q ^ ep.Cm * (A₁ + A₂) := by
        calc 4 * M_p * B₀ = 4 * M_p * (ctx.lv.Q ^ ep.C_0 * (M_p * A₁ + A₂)) := rfl
          _ ≤ 4 * M_p * (ctx.lv.Q ^ ep.C_0 * (M_p * (A₁ + A₂))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_le (Real.rpow_nonneg hQpos.le _)) (by positivity)
          _ = (4 * M_p ^ 2 * ctx.lv.Q ^ ep.C_0) * (A₁ + A₂) := by ring
          _ ≤ ctx.lv.Q ^ ep.Cm * (A₁ + A₂) := mul_le_mul_of_nonneg_right hQCm_ge (add_nonneg hA₁ hA₂)
      calc 2 * M_p * B₀ * ctx.lv.omega ctx.lamf α₀ s + 2 * M_p * B₀ * ctx.lv.omega ctx.lamf α₀ s
          = (4 * M_p * B₀) * ctx.lv.omega ctx.lamf α₀ s := by ring
        _ ≤ ctx.lv.Q ^ ep.Cm * (A₁ + A₂) * ctx.lv.omega ctx.lamf α₀ s := mul_le_mul_of_nonneg_right h1 (hom_01 s hs).1
    exact hmLeRaw_mono_bound (add_nonneg (mul_nonneg (by positivity) (hom_01 s hs).1) (mul_nonneg (by positivity) (hom_01 s hs).1)) hle hsum
  -- Alignment `(e:alignment)` at `s = lv.se lamf`!
  have hAlign : HmLe ctx.N S.P i (fun p => earlySolCore ctx cf pt F α β (ctx.lv.se ctx.lamf) p -
      liftZ S ctx.lamf ctx.N ctx.Ap α β p) (ctx.lv.Q ^ ep.Cm * A₁ + ctx.lv.L ^ ep.Cm / ctx.lv.Q * A₂) := by
    have hse_m : ctx.lv.se ctx.lamf ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) := ⟨hs_lt.le, le_rfl⟩
    obtain ⟨hFL_src, hFL_low, hFH_src, _, hFLH_whm⟩ := projLH_src_and_whm ctx hcf hF
    obtain ⟨hFL_i, hFH_i⟩ := hFLH_whm i A₁ hi hA₁ hFA₁
    have hL0 := ctx.hSolL_main cf hcf _ _ α β α β hFL_src hFL_src (fun s hs => ⟨hFL_low s hs, hFL_low s hs⟩)
    have hL0_al := (hL0.2.2.2.2.2.2 i (M_p * A₁) A₂ (by omega) (by omega) (by positivity) hA₂ hFL_i hA₂_ran).2
    have hH0 := ep.hhigh_main ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt _ hFH_src
    have hH0_se : HmLe ctx.N S.P i ((earlyIter ctx cf pt F α β 0).2 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ ep.C_E * (M_p * A₁)) := by
      have h1 := hH0.2.2.2.2.2 i (M_p * A₁) hi (by positivity) hFH_i (ctx.lv.se ctx.lamf) hse_m
      rwa [hom_se, mul_one] at h1
    have htailL := hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ i) hB₀ hρ_nn hρ_lt1
      (fun k => (hpr k).1.per _ hse_m) (fun k => (hpr k).1.cont _ hse_m)
      (fun k => by
        have h1 := ((hpr k).2.2.2.2.2.2.2.2 i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran).1 _ hse_m
        rwa [hom_se, mul_one] at h1)
    have htailH := hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ i) hB₀ hρ_nn hρ_lt1
      (fun k => (hpr k).2.2.2.1.per _ hse_m) (fun k => (hpr k).2.2.2.1.cont _ hse_m)
      (fun k => by
        have h1 := ((hpr k).2.2.2.2.2.2.2.2 i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran).2 _ hse_m
        rwa [hom_se, mul_one] at h1)
    have htL1 := htailL.2.2.2.2 1
    have htH1 := htailH.2.2.2.2 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_one] at htL1 htH1
    have hdecomp : (fun p => earlySolCore ctx cf pt F α β (ctx.lv.se ctx.lamf) p - liftZ S ctx.lamf ctx.N ctx.Ap α β p) =
        fun p => ((earlyIter ctx cf pt F α β 0).1 (ctx.lv.se ctx.lamf) p - liftZ S ctx.lamf ctx.N ctx.Ap α β p) +
          ((earlyIter ctx cf pt F α β 0).2 (ctx.lv.se ctx.lamf) p +
          ((earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf) p - (earlyIter ctx cf pt F α β 0).1 (ctx.lv.se ctx.lamf) p) +
           (earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf) p - (earlyIter ctx cf pt F α β 0).2 (ctx.lv.se ctx.lamf) p))) :=
      funext fun p => by dsimp [earlySolCore]; ring
    have hcomb := hmLeRaw_add_exact hlo (add_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity))
        (mul_nonneg (div_nonneg (Real.rpow_nonneg hLpos.le _) hQpos.le) hA₂))
      (add_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ hρ_nn) (sub_pos.2 hρ_lt1).le))
          (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ hρ_nn) (sub_pos.2 hρ_lt1).le))))
      (show HmLe ctx.N S.P i (fun p => (earlyIter ctx cf pt F α β 0).1 (ctx.lv.se ctx.lamf) p - liftZ S ctx.lamf ctx.N ctx.Ap α β p) _ from hL0_al)
      (hmLeRaw_add_exact hlo (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity))
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ hρ_nn) (sub_pos.2 hρ_lt1).le))
          (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ hρ_nn) (sub_pos.2 hρ_lt1).le)))
        hH0_se
        (hmLeRaw_add_exact hlo (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ hρ_nn) (sub_pos.2 hρ_lt1).le))
          (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ hρ_nn) (sub_pos.2 hρ_lt1).le)) htL1 htH1))
    dsimp only [earlySolL, earlySolH] at hdecomp
    rw [← hdecomp] at hcomb
    have htail_bd : ((i + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv / (1 - earlyRho ep ctx.lv)) +
        ((i + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv / (1 - earlyRho ep ctx.lv)) ≤ (1 / ctx.lv.Q) * (A₁ + A₂) := by
      have hdiv : B₀ * earlyRho ep ctx.lv / (1 - earlyRho ep ctx.lv) ≤ 2 * (B₀ * earlyRho ep ctx.lv) := by
        rw [div_le_iff₀ (sub_pos.2 hρ_lt1)]
        have := mul_le_mul_of_nonneg_left (show (1 / 2 : ℝ) ≤ 1 - earlyRho ep ctx.lv by linarith)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hB₀ hρ_nn))
        linarith
      have hstep1 : 2 * (((i + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv / (1 - earlyRho ep ctx.lv))) ≤
          4 * M_p * (B₀ * earlyRho ep ctx.lv) := by
        have := mul_le_mul hi_le_m hdiv (div_nonneg (mul_nonneg hB₀ hρ_nn) (sub_pos.2 hρ_lt1).le) (by positivity); linarith
      have hQ_rpow : ctx.lv.Q ^ ep.C_0 * ctx.lv.Q ^ (ep.C_0 - ep.Pm) = ctx.lv.Q ^ (2 * ep.C_0 - ep.Pm) := by
        rw [← Real.rpow_add hQpos]; congr 1; ring
      have hstep2 : 4 * M_p * (B₀ * earlyRho ep ctx.lv) ≤
          (4 * M_p ^ 3 * (2 * ep.C_coup * ctx.lv.Q ^ (2 * ep.C_0 - ep.Pm))) * (A₁ + A₂) := by
        have hCc_nn : 0 ≤ ep.C_coup := ep.hCcoup_pos.le
        have hQ2_nn : 0 ≤ ctx.lv.Q ^ (2 * ep.C_0 - ep.Pm) := Real.rpow_nonneg hQpos.le _
        calc 4 * M_p * (B₀ * earlyRho ep ctx.lv)
            = 4 * M_p * ((ctx.lv.Q ^ ep.C_0 * (M_p * A₁ + A₂)) * (2 * ep.C_coup * ctx.lv.Q ^ (ep.C_0 - ep.Pm))) := rfl
          _ = 4 * M_p * (2 * ep.C_coup * (ctx.lv.Q ^ ep.C_0 * ctx.lv.Q ^ (ep.C_0 - ep.Pm))) * (M_p * A₁ + A₂) := by ring
          _ = 4 * M_p * (2 * ep.C_coup * ctx.lv.Q ^ (2 * ep.C_0 - ep.Pm)) * (M_p * A₁ + A₂) := by rw [hQ_rpow]
          _ ≤ 4 * M_p * (2 * ep.C_coup * ctx.lv.Q ^ (2 * ep.C_0 - ep.Pm)) * (M_p * (A₁ + A₂)) :=
              mul_le_mul_of_nonneg_left hA_le (by positivity)
          _ = (4 * M_p ^ 2 * (2 * ep.C_coup * ctx.lv.Q ^ (2 * ep.C_0 - ep.Pm))) * (A₁ + A₂) := by ring
          _ ≤ (4 * M_p ^ 3 * (2 * ep.C_coup * ctx.lv.Q ^ (2 * ep.C_0 - ep.Pm))) * (A₁ + A₂) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hMp_sq_le_cube]) (by positivity)) (add_nonneg hA₁ hA₂)
      have hstep3 := mul_le_mul_of_nonneg_right halign_tail (add_nonneg hA₁ hA₂)
      linarith
    have hQ_CmL : ctx.lv.Q ^ ep.Cm_L ≤ ctx.lv.Q ^ ep.C_0 :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [ep.hC0_eq]; exact le_max_left _ _)
    have hQ_CE : ctx.lv.Q ^ ep.C_E ≤ ctx.lv.Q ^ ep.C_0 :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [ep.hC0_eq]; exact le_max_right _ _)
    have hA1_coeff : ctx.lv.Q ^ ep.Cm_L * M_p + ctx.lv.Q ^ ep.C_E * M_p + 1 / ctx.lv.Q ≤ ctx.lv.Q ^ ep.Cm := by
      have h1 : 1 / ctx.lv.Q ≤ 1 := by rw [div_le_one hQpos]; exact hQ1
      have h2 : 1 ≤ ctx.lv.Q ^ ep.C_0 := Real.one_le_rpow hQ1 (by rw [ep.hC0_eq]; exact ep.hCmL_nn.trans (le_max_left _ _))
      have hMp_le_sq : M_p ≤ M_p ^ 2 := by
        calc M_p = M_p * 1 := (mul_one _).symm
          _ ≤ M_p * M_p := mul_le_mul_of_nonneg_left hMp1 (by positivity)
          _ = M_p ^ 2 := by ring
      have h2M : 2 * M_p + 1 ≤ 4 * M_p ^ 2 := by linarith [hMp1, hMp_le_sq]
      have h3 : (2 * M_p + 1) * ctx.lv.Q ^ ep.C_0 ≤ 4 * M_p ^ 2 * ctx.lv.Q ^ ep.C_0 :=
        mul_le_mul_of_nonneg_right h2M (Real.rpow_nonneg hQpos.le _)
      have h4 := mul_le_mul_of_nonneg_right hQ_CmL (by positivity : 0 ≤ M_p)
      have h5 := mul_le_mul_of_nonneg_right hQ_CE (by positivity : 0 ≤ M_p)
      linarith
    have hA2_coeff : ctx.lv.L ^ ep.Cm_L / ctx.lv.Q + 1 / ctx.lv.Q ≤ ctx.lv.L ^ ep.Cm / ctx.lv.Q := by
      have h1 : 1 ≤ ctx.lv.L ^ ep.Cm_L := Real.one_le_rpow hL1 ep.hCmL_nn
      have h2 : 2 * ctx.lv.L ^ ep.Cm_L ≤ ctx.lv.L ^ ep.Cm := by
        calc 2 * ctx.lv.L ^ ep.Cm_L ≤ ctx.lv.L ^ (ep.Cm - ep.Cm_L) * ctx.lv.L ^ ep.Cm_L :=
              mul_le_mul_of_nonneg_right hL_pow (Real.rpow_nonneg hLpos.le _)
          _ = ctx.lv.L ^ ep.Cm := by rw [← Real.rpow_add hLpos, sub_add_cancel]
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hQpos.le
    refine hmLeRaw_mono_bound (by positivity) ?_ hcomb
    have hfin1 := mul_le_mul_of_nonneg_right hA1_coeff hA₁
    have hfin2 := mul_le_mul_of_nonneg_right hA2_coeff hA₂
    linarith
  exact ⟨hL_w, hH_w, hCore_w, hAlign⟩

/-- Full Clause (1) properties of `earlySolL`, `earlySolH`, and `earlySolCore` (`sqg.tex` Lemma 10.1),
including exact `MildSol`, `HmContOn (m - 1)`, `ProjEq`, `LowFreq cf.s0`, `WHmLe i`, and alignment `(e:alignment)`. -/
lemma earlySolCore_clause1 (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F F' : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (hF' : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F')
    (α β α' β' : ℕ → ℝ) :
    let uL := earlySolL ctx cf pt F α β
    let uH := earlySolH ctx cf pt F α β
    let u := earlySolCore ctx cf pt F α β
    (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      earlySolCore ctx cf pt (fun σ a => F σ a + t * F' σ a) (fun n => α n + t * α' n) (fun n => β n + t * β' n) s p =
        u s p + t * earlySolCore ctx cf pt F' α' β' s p) ∧
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL ∧
    (∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => uL s p - uL s₁ p) δ) ∧
    (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (uL s)) ∧
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH ∧
    (∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => uH s p - uH s₁ p) δ) ∧
    (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (uH s)) ∧
    (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → uH cf.s0 p = 0) ∧
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) u ∧
    (∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => u s p - u s₁ p) δ) ∧
    MildSol S.P (Icc cf.s0 (ctx.lv.se ctx.lamf))
      (fun s f p => flatL ϱ S.P (cf.lam s) (cf.B s) f p - (pt.csm s p + pt.cr s p) * dxRaw f p + pt.R s f p + F s p) u ∧
    ProjEq S ctx.lamf ctx.N ctx.Ap (u (ctx.lv.se ctx.lamf)) α β ∧
    LowFreq ctx.N S.P (u cf.s0) ∧
    (∀ (i : ℕ) (A₁ A₂ : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ A₁ → 0 ≤ A₂ →
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A₁ →
      HmLe ctx.N S.P 0 (ranP S ctx.lamf ctx.N ctx.Ap α β) A₂ →
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL
        (2 * ((m + 1 : ℕ) : ℝ) * (ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂))) ∧
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH
        (2 * ((m + 1 : ℕ) : ℝ) * (ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂))) ∧
      WHmLe ctx.N S.P i (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) u
        (ctx.lv.Q ^ ep.Cm * (A₁ + A₂)) ∧
      HmLe ctx.N S.P i (fun p => u (ctx.lv.se ctx.lamf) p - liftZ S ctx.lamf ctx.N ctx.Ap α β p)
        (ctx.lv.Q ^ ep.Cm * A₁ + ctx.lv.L ^ ep.Cm / ctx.lv.Q * A₂)) := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQ2 : 2 ≤ ctx.lv.Q := hc.1
  have hQpos : 0 < ctx.lv.Q := by linarith
  have hLpos : 0 < ctx.lv.L := by linarith [ep.hL0_ge2.trans ctx.hL]
  have hlamf_pos : 0 < ctx.lamf := by
    have hh := hc.2.2.1; unfold Level.h at hh
    exact (div_pos_iff_of_pos_right (by positivity : 0 < ctx.lv.L ^ (12 : ℕ))).1 hh
  have hs_lt : cf.s0 < ctx.lv.se ctx.lamf := hc.2.2.2.1
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hom_se : ctx.lv.omega ctx.lamf α₀ (ctx.lv.se ctx.lamf) = 1 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_nn : 0 ≤ earlyRho ep ctx.lv := mul_nonneg (mul_nonneg (by norm_num) ep.hCcoup_pos.le) (Real.rpow_nonneg hQpos.le _)
  have hlamf_lo : (5 / 4 : ℝ) * S.lamC ≤ (3 / 2 : ℝ) * ctx.lamf := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_half : earlyRho ep ctx.lv ≤ 1 / 2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_lt1 : earlyRho ep ctx.lv < 1 := by linarith
  set M_p : ℝ := ((m + 1 : ℕ) : ℝ)
  obtain ⟨A1_r, hF_w0⟩ := hF.bdd
  set A1_0 : ℝ := |A1_r|
  have hA1_0 : 0 ≤ A1_0 := abs_nonneg _
  have hFA1_0 : WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A1_0 :=
    fun s hs => hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hF_w0 s hs)
  obtain ⟨A2_0, hA2_0, _, hA2_ran0⟩ := ranP_hmLe0_unif hS ctx.hN hLpos hlamf_pos ctx.hAp
    (αn := fun _ => α) (βn := fun _ => β) (fun _ _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩)
  have hpr := earlyIter_props ctx hcf hpt hF α β
  have hwhm_all := earlySolCore_whm_and_align ctx hcf hpt hF α β
  -- Geometric series properties at `i = m - 1` for `A1_0, A2_0`
  set B₀_0 : ℝ := ctx.lv.Q ^ ep.C_0 * (M_p * A1_0 + A2_0)
  have hB₀_0 : 0 ≤ B₀_0 := mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)
  have htsumL : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      (∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E, Summable (fun k => (earlyIter ctx cf pt F α β k).1 s q)) ∧
      PerX ctx.N (earlySolL ctx cf pt F α β s) ∧ ContinuousOn (earlySolL ctx cf pt F α β s) (univ ×ˢ S.P.E) ∧
      HmLe ctx.N S.P (m - 1) (earlySolL ctx cf pt F α β s) (((m - 1 + 1 : ℕ) : ℝ) * (B₀_0 / (1 - earlyRho ep ctx.lv))) ∧
      ∀ K : ℕ, HmLe ctx.N S.P (m - 1) (fun q => earlySolL ctx cf pt F α β s q - ∑ k ∈ Finset.range K, (earlyIter ctx cf pt F α β k).1 s q)
        (((m - 1 + 1 : ℕ) : ℝ) * (B₀_0 * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv))) := fun s hs =>
    hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) hB₀_0 hρ_nn hρ_lt1
      (fun k => (hpr k).1.per s hs) (fun k => (hpr k).1.cont s hs)
      (fun k => hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hB₀_0 (pow_nonneg hρ_nn k)) (hom_01 s hs).1)
        (mul_le_of_le_one_right (mul_nonneg hB₀_0 (pow_nonneg hρ_nn k)) (hom_01 s hs).2)
        (((hpr k).2.2.2.2.2.2.2.2 (m - 1) A1_0 A2_0 (Or.inl rfl) hA1_0 hA2_0 hFA1_0 hA2_ran0).1 s hs))
  have htsumH : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      (∀ q ∈ (univ : Set ℝ) ×ˢ S.P.E, Summable (fun k => (earlyIter ctx cf pt F α β k).2 s q)) ∧
      PerX ctx.N (earlySolH ctx cf pt F α β s) ∧ ContinuousOn (earlySolH ctx cf pt F α β s) (univ ×ˢ S.P.E) ∧
      HmLe ctx.N S.P (m - 1) (earlySolH ctx cf pt F α β s) (((m - 1 + 1 : ℕ) : ℝ) * (B₀_0 / (1 - earlyRho ep ctx.lv))) ∧
      ∀ K : ℕ, HmLe ctx.N S.P (m - 1) (fun q => earlySolH ctx cf pt F α β s q - ∑ k ∈ Finset.range K, (earlyIter ctx cf pt F α β k).2 s q)
        (((m - 1 + 1 : ℕ) : ℝ) * (B₀_0 * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv))) := fun s hs =>
    hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) hB₀_0 hρ_nn hρ_lt1
      (fun k => (hpr k).2.2.2.1.per s hs) (fun k => (hpr k).2.2.2.1.cont s hs)
      (fun k => hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hB₀_0 (pow_nonneg hρ_nn k)) (hom_01 s hs).1)
        (mul_le_of_le_one_right (mul_nonneg hB₀_0 (pow_nonneg hρ_nn k)) (hom_01 s hs).2)
        (((hpr k).2.2.2.2.2.2.2.2 (m - 1) A1_0 A2_0 (Or.inl rfl) hA1_0 hA2_0 hFA1_0 hA2_ran0).2 s hs))
  -- `HmContOn (m - 1)` for `uL` and `uH` via finite sum + geometric tail
  have hhmc_geom : ∀ (u : ℕ → ℝ → ℝ × ℝ → ℝ),
      (∀ k, ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
        HmLe ctx.N S.P (m - 1) (fun p => u k s p - u k s₁ p) δ) →
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ K : ℕ,
        HmLe ctx.N S.P (m - 1) (fun p => (∑' k, u k s p) - ∑ k ∈ Finset.range K, u k s p)
          (((m - 1 + 1 : ℕ) : ℝ) * (B₀_0 * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)))) →
      ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
        HmLe ctx.N S.P (m - 1) (fun p => (∑' k, u k s p) - ∑' k, u k s₁ p) δ := fun u huc htail s₁ hs₁ δ hδ => by
    have hlim0 : Tendsto (fun K : ℕ => ((m - 1 + 1 : ℕ) : ℝ) * (B₀_0 * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv))) atTop (𝓝 0) := by
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul B₀_0
      have h2 := (h1.div_const (1 - earlyRho ep ctx.lv)).const_mul ((m - 1 + 1 : ℕ) : ℝ)
      simpa only [mul_zero, zero_div] using h2
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim0 (δ / 3) (by positivity)
    have hK_le : ((m - 1 + 1 : ℕ) : ℝ) * (B₀_0 * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)) ≤ δ / 3 := by
      have h1 := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (div_nonneg (mul_nonneg hB₀_0 (pow_nonneg hρ_nn K)) (sub_pos.2 hρ_lt1).le))] at h1; exact h1.le
    have hfin_hmc : ∀ n : ℕ, ∀ ε > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
        HmLe ctx.N S.P (m - 1) (fun p => (∑ k ∈ Finset.range n, u k s p) - ∑ k ∈ Finset.range n, u k s₁ p) ε := fun n => by
      induction n with
      | zero => intro ε hε; exact ⟨1, one_pos, fun s _ _ => by
          have h0 : (fun p => (∑ k ∈ Finset.range 0, u k s p) - ∑ k ∈ Finset.range 0, u k s₁ p) = fun _ => (0 : ℝ) :=
            funext fun _ => by simp
          rw [h0]
          exact hmLeRaw_mono_bound le_rfl hε.le (hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => rfl))⟩
      | succ n ihn =>
        intro ε hε
        obtain ⟨η₁, hη₁, hbd₁⟩ := ihn (ε / 2) (half_pos hε)
        obtain ⟨η₂, hη₂, hbd₂⟩ := huc n s₁ hs₁ (ε / 2) (half_pos hε)
        refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hdist => ?_⟩
        have hrew : (fun p => (∑ k ∈ Finset.range (n + 1), u k s p) - ∑ k ∈ Finset.range (n + 1), u k s₁ p) =
            fun p => ((∑ k ∈ Finset.range n, u k s p) - ∑ k ∈ Finset.range n, u k s₁ p) + (u n s p - u n s₁ p) :=
          funext fun p => by rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring
        rw [hrew, ← add_halves ε]
        exact hmLeRaw_add_exact hlo (half_pos hε).le (half_pos hε).le
          (hbd₁ s hs (lt_of_lt_of_le hdist (min_le_left _ _))) (hbd₂ s hs (lt_of_lt_of_le hdist (min_le_right _ _)))
    obtain ⟨η, hη, hη_bd⟩ := hfin_hmc K (δ / 3) (by positivity)
    refine ⟨η, hη, fun s hs hdist => ?_⟩
    have hrew : (fun p => (∑' k, u k s p) - ∑' k, u k s₁ p) =
        fun p => ((∑' k, u k s p) - ∑ k ∈ Finset.range K, u k s p) +
          (((∑ k ∈ Finset.range K, u k s p) - ∑ k ∈ Finset.range K, u k s₁ p) -
           ((∑' k, u k s₁ p) - ∑ k ∈ Finset.range K, u k s₁ p)) := funext fun _ => by ring
    rw [hrew]
    have h1 := hmLeRaw_add_exact hlo (by positivity) (by positivity)
      (hmLeRaw_mono_bound (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀_0 (pow_nonneg hρ_nn K)) (sub_pos.2 hρ_lt1).le)) hK_le (htail s hs K))
      (hmLeRaw_sub_exact hlo (by positivity) (by positivity) (hη_bd s hs hdist)
        (hmLeRaw_mono_bound (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀_0 (pow_nonneg hρ_nn K)) (sub_pos.2 hρ_lt1).le)) hK_le (htail s₁ hs₁ K)))
    exact hmLeRaw_mono_bound (by positivity) (by linarith) h1
  have huL_hmc := hhmc_geom (fun k => (earlyIter ctx cf pt F α β k).1) (fun k => (hpr k).2.1) (fun s hs => (htsumL s hs).2.2.2.2)
  have huH_hmc := hhmc_geom (fun k => (earlyIter ctx cf pt F α β k).2) (fun k => (hpr k).2.2.2.2.1) (fun s hs => (htsumH s hs).2.2.2.2)
  have huL_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      AEStronglyMeasurable (fun s => earlySolL ctx cf pt F α β s q) (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) := fun q hq =>
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun K s => ∑ k ∈ Finset.range K, (earlyIter ctx cf pt F α β k).1 s q)
      (fun K => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hpr k).1.meas q hq)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact ((htsumL s hs).1 q ⟨mem_univ _, hq⟩).hasSum.tendsto_sum_nat)
  have huH_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      AEStronglyMeasurable (fun s => earlySolH ctx cf pt F α β s q) (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) := fun q hq =>
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun K s => ∑ k ∈ Finset.range K, (earlyIter ctx cf pt F α β k).2 s q)
      (fun K => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hpr k).2.2.2.1.meas q hq)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact ((htsumH s hs).1 q ⟨mem_univ _, hq⟩).hasSum.tendsto_sum_nat)
  have hwhm0 := hwhm_all (m - 1) A1_0 A2_0 (Or.inl rfl) hA1_0 hA2_0 hFA1_0 hA2_ran0
  have huL_low : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (earlySolL ctx cf pt F α β s) := fun s hs =>
    lowFreq_tsum_geom hS.strip ctx.hN hB₀_0 hρ_nn hρ_lt1 (fun k => (hpr k).1.per s hs) (fun k => (hpr k).1.cont s hs)
      (fun k => hmLeRaw_mono_order (by omega) (hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hB₀_0 (pow_nonneg hρ_nn k)) (hom_01 s hs).1)
        (mul_le_of_le_one_right (mul_nonneg hB₀_0 (pow_nonneg hρ_nn k)) (hom_01 s hs).2)
        (((hpr k).2.2.2.2.2.2.2.2 (m - 1) A1_0 A2_0 (Or.inl rfl) hA1_0 hA2_0 hFA1_0 hA2_ran0).1 s hs)))
      (fun k => (hpr k).2.2.1 s hs)
  have huH_hi : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (earlySolH ctx cf pt F α β s) := fun s hs =>
    highFreq_tsum_geom hS.strip ctx.hN hB₀_0 hρ_nn hρ_lt1 (fun k => (hpr k).2.2.2.1.per s hs) (fun k => (hpr k).2.2.2.1.cont s hs)
      (fun k => hmLeRaw_mono_order (by omega) (hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hB₀_0 (pow_nonneg hρ_nn k)) (hom_01 s hs).1)
        (mul_le_of_le_one_right (mul_nonneg hB₀_0 (pow_nonneg hρ_nn k)) (hom_01 s hs).2)
        (((hpr k).2.2.2.2.2.2.2.2 (m - 1) A1_0 A2_0 (Or.inl rfl) hA1_0 hA2_0 hFA1_0 hA2_ran0).2 s hs)))
      (fun k => (hpr k).2.2.2.2.2.1 s hs)
  have huH_s0 : ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → earlySolH ctx cf pt F α β cf.s0 p = 0 := fun p hp => by
    unfold earlySolH; rw [tsum_congr (fun k => (hpr k).2.2.2.2.2.2.1 p hp), tsum_zero]
  dsimp only
  refine ⟨?_, ⟨fun s hs => (htsumL s hs).2.1, fun s hs => (htsumL s hs).2.2.1, huL_meas, _, hwhm0.1⟩,
    huL_hmc, huL_low,
    ⟨fun s hs => (htsumH s hs).2.1, fun s hs => (htsumH s hs).2.2.1, huH_meas, _, hwhm0.2.1⟩,
    huH_hmc, huH_hi, huH_s0,
    ⟨fun s hs p => by dsimp [earlySolCore]; rw [(htsumL s hs).2.1 p, (htsumH s hs).2.1 p],
     fun s hs => (htsumL s hs).2.2.1.add (htsumH s hs).2.2.1,
     fun q hq => (huL_meas q hq).add (huH_meas q hq), _, hwhm0.2.2.1⟩,
    ?_, earlySolCore_mildSol ctx hcf hpt hF α β, ?_, ?_, hwhm_all⟩
  · -- Linearity of `earlySolCore`
    intro t s hs p hp
    have hlin := earlyIter_linear ctx hcf hpt hF hF' α β α' β' t
    obtain ⟨A1'_r, hF'_w0⟩ := hF'.bdd
    obtain ⟨A2'_0, hA2'_0, _, hA2'_ran0⟩ := ranP_hmLe0_unif hS ctx.hN hLpos hlamf_pos ctx.hAp
      (αn := fun _ => α') (βn := fun _ => β') (fun _ _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩)
    have hpr' := earlyIter_props ctx hcf hpt hF' α' β'
    have hFA1' : WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F' |A1'_r| :=
      fun τ hτ => hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 τ hτ).1]) (hF'_w0 τ hτ)
    set B₀' := ctx.lv.Q ^ ep.C_0 * (M_p * |A1'_r| + A2'_0)
    have hsumL' : Summable (fun k => (earlyIter ctx cf pt F' α' β' k).1 s p) :=
      (hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)) hρ_nn hρ_lt1
        (fun k => (hpr' k).1.per s hs) (fun k => (hpr' k).1.cont s hs)
        (fun k => hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)) (pow_nonneg hρ_nn k)) (hom_01 s hs).1)
          (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)) (pow_nonneg hρ_nn k)) (hom_01 s hs).2)
          (((hpr' k).2.2.2.2.2.2.2.2 (m - 1) |A1'_r| A2'_0 (Or.inl rfl) (abs_nonneg _) hA2'_0 hFA1' hA2'_ran0).1 s hs))).1 p ⟨mem_univ _, hp⟩
    have hsumH' : Summable (fun k => (earlyIter ctx cf pt F' α' β' k).2 s p) :=
      (hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)) hρ_nn hρ_lt1
        (fun k => (hpr' k).2.2.2.1.per s hs) (fun k => (hpr' k).2.2.2.1.cont s hs)
        (fun k => hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)) (pow_nonneg hρ_nn k)) (hom_01 s hs).1)
          (mul_le_of_le_one_right (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)) (pow_nonneg hρ_nn k)) (hom_01 s hs).2)
          (((hpr' k).2.2.2.2.2.2.2.2 (m - 1) |A1'_r| A2'_0 (Or.inl rfl) (abs_nonneg _) hA2'_0 hFA1' hA2'_ran0).2 s hs))).1 p ⟨mem_univ _, hp⟩
    unfold earlySolCore earlySolL earlySolH
    have hL_eq : (∑' k, (earlyIter ctx cf pt (fun σ a => F σ a + t * F' σ a) (fun n => α n + t * α' n) (fun n => β n + t * β' n) k).1 s p) =
        (∑' k, (earlyIter ctx cf pt F α β k).1 s p) + t * (∑' k, (earlyIter ctx cf pt F' α' β' k).1 s p) := by
      rw [tsum_congr (fun k => (hlin k s hs p hp).1),
        ((htsumL s hs).1 p ⟨mem_univ _, hp⟩).tsum_add (hsumL'.mul_left t), tsum_mul_left]
    have hH_eq : (∑' k, (earlyIter ctx cf pt (fun σ a => F σ a + t * F' σ a) (fun n => α n + t * α' n) (fun n => β n + t * β' n) k).2 s p) =
        (∑' k, (earlyIter ctx cf pt F α β k).2 s p) + t * (∑' k, (earlyIter ctx cf pt F' α' β' k).2 s p) := by
      rw [tsum_congr (fun k => (hlin k s hs p hp).2),
        ((htsumH s hs).1 p ⟨mem_univ _, hp⟩).tsum_add (hsumH'.mul_left t), tsum_mul_left]
    rw [hL_eq, hH_eq]; ring
  · -- `HmContOn (m - 1)` of `earlySolCore`
    intro s₁ hs₁ δ hδ
    obtain ⟨η₁, hη₁, hbd₁⟩ := huL_hmc s₁ hs₁ (δ / 2) (half_pos hδ)
    obtain ⟨η₂, hη₂, hbd₂⟩ := huH_hmc s₁ hs₁ (δ / 2) (half_pos hδ)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hdist => ?_⟩
    have hrew : (fun p => earlySolCore ctx cf pt F α β s p - earlySolCore ctx cf pt F α β s₁ p) =
        fun p => (earlySolL ctx cf pt F α β s p - earlySolL ctx cf pt F α β s₁ p) +
          (earlySolH ctx cf pt F α β s p - earlySolH ctx cf pt F α β s₁ p) := funext fun _ => by dsimp [earlySolCore]; ring
    rw [hrew, ← add_halves δ]
    exact hmLeRaw_add_exact hlo (half_pos hδ).le (half_pos hδ).le
      (hbd₁ s hs (lt_of_lt_of_le hdist (min_le_left _ _))) (hbd₂ s hs (lt_of_lt_of_le hdist (min_le_right _ _)))
  · -- `ProjEq` of `earlySolCore (lv.se lamf)`
    have hse_m : ctx.lv.se ctx.lamf ∈ Icc cf.s0 (ctx.lv.se ctx.lamf) := ⟨hs_lt.le, le_rfl⟩
    have hPL : ProjEq S ctx.lamf ctx.N ctx.Ap (earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf)) α β :=
      projEq_tsum_geom hS ctx.hN hLpos hlamf_pos ctx.hAp hB₀_0 hρ_nn hρ_lt1
        (fun k => (hpr k).1.per _ hse_m) (fun k => (hpr k).1.cont _ hse_m)
        (fun k => hmLeRaw_mono_order (by omega : 2 ≤ m - 1) (by
          have h1 := ((hpr k).2.2.2.2.2.2.2.2 (m - 1) A1_0 A2_0 (Or.inl rfl) hA1_0 hA2_0 hFA1_0 hA2_ran0).1 _ hse_m
          rwa [hom_se, mul_one] at h1))
        (by simpa only [↓reduceIte] using (hpr 0).2.2.2.2.2.2.2.1)
        (fun k => by simpa only [Nat.succ_ne_zero, ↓reduceIte] using (hpr (k + 1)).2.2.2.2.2.2.2.1)
    have hPH : ProjEq S ctx.lamf ctx.N ctx.Ap (earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf)) (fun _ => 0) (fun _ => 0) :=
      projEq_of_highFreq hS ctx.hN hLpos hlamf_lo ctx.hAp (huH_hi _ hse_m)
    -- `ProjEq (uL + uH) = ProjEq uL + ProjEq uH = (α, β)`!
    intro n hn
    have hfc_add : ∀ y ∈ S.P.E,
        fcos ctx.N n (earlySolCore ctx cf pt F α β (ctx.lv.se ctx.lamf)) y =
        fcos ctx.N n (earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf)) y := fun y hy => by
      have hH_zero : fcos ctx.N n (earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf)) y = 0 :=
        ((huH_hi _ hse_m y hy).2 n (ctx.hAp n hn).1 (apOK_low_freq hS ctx.hN hLpos hlamf_lo ctx.hAp n hn)).1
      have hcL : Continuous fun x => earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) :=
        continuousOn_univ.1 ((htsumL _ hse_m).2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      have hcH : Continuous fun x => earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) :=
        continuousOn_univ.1 ((htsumH _ hse_m).2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      unfold fcos at hH_zero ⊢
      have hcos_c : Continuous fun x : ℝ => cos (↑n * x / ↑ctx.N) := Real.continuous_cos.comp (by fun_prop)
      have h1c : Continuous fun x => earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * cos (↑n * x / ↑ctx.N) := hcL.mul hcos_c
      have h2c : Continuous fun x => earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * cos (↑n * x / ↑ctx.N) := hcH.mul hcos_c
      have hfn : (fun x => earlySolCore ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * cos (↑n * x / ↑ctx.N)) =
          fun x => earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * cos (↑n * x / ↑ctx.N) +
            earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * cos (↑n * x / ↑ctx.N) :=
        funext fun x => by dsimp [earlySolCore]; ring
      rw [hfn, intervalIntegral.integral_add (h1c.intervalIntegrable _ _) (h2c.intervalIntegrable _ _), mul_add, hH_zero, add_zero]
    have hfs_add : ∀ y ∈ S.P.E,
        fsin ctx.N n (earlySolCore ctx cf pt F α β (ctx.lv.se ctx.lamf)) y =
        fsin ctx.N n (earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf)) y := fun y hy => by
      have hH_zero : fsin ctx.N n (earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf)) y = 0 :=
        ((huH_hi _ hse_m y hy).2 n (ctx.hAp n hn).1 (apOK_low_freq hS ctx.hN hLpos hlamf_lo ctx.hAp n hn)).2
      have hcL : Continuous fun x => earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) :=
        continuousOn_univ.1 ((htsumL _ hse_m).2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      have hcH : Continuous fun x => earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) :=
        continuousOn_univ.1 ((htsumH _ hse_m).2.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
      unfold fsin at hH_zero ⊢
      have hsin_c : Continuous fun x : ℝ => sin (↑n * x / ↑ctx.N) := Real.continuous_sin.comp (by fun_prop)
      have h1c : Continuous fun x => earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * sin (↑n * x / ↑ctx.N) := hcL.mul hsin_c
      have h2c : Continuous fun x => earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * sin (↑n * x / ↑ctx.N) := hcH.mul hsin_c
      have hfn : (fun x => earlySolCore ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * sin (↑n * x / ↑ctx.N)) =
          fun x => earlySolL ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * sin (↑n * x / ↑ctx.N) +
            earlySolH ctx cf pt F α β (ctx.lv.se ctx.lamf) (x, y) * sin (↑n * x / ↑ctx.N) :=
        funext fun x => by dsimp [earlySolCore]; ring
      rw [hfn, intervalIntegral.integral_add (h1c.intervalIntegrable _ _) (h2c.intervalIntegrable _ _), mul_add, hH_zero, add_zero]
    have hE_meas : MeasurableSet S.P.E := measurableSet_symE hlo
    have hP_eq : ∀ {w₁ w₂ : ℝ → ℝ}, (∀ y ∈ S.P.E, w₁ y = w₂ y) →
        S.pairP (S.pOf (ctx.lamf * n / ctx.N) 0) w₁ = S.pairP (S.pOf (ctx.lamf * n / ctx.N) 0) w₂ := fun hw =>
      setIntegral_congr_fun hE_meas fun y hy => by rw [hw y hy]
    have hQ_eq : ∀ {w₁ w₂ : ℝ → ℝ}, (∀ y ∈ S.P.E, w₁ y = w₂ y) →
        S.pairQ (S.qOf (ctx.lamf * n / ctx.N) 0) w₁ = S.pairQ (S.qOf (ctx.lamf * n / ctx.N) 0) w₂ := fun hw =>
      setIntegral_congr_fun hE_meas fun y hy => by rw [hw y hy]
    constructor
    · unfold Shear.growRe; rw [hP_eq hfc_add, hQ_eq hfs_add]; exact (hPL n hn).1
    · unfold Shear.growIm; rw [hP_eq hfs_add, hQ_eq hfc_add]; exact (hPL n hn).2
  · -- `LowFreq` of `earlySolCore cf.s0` (since `earlySolH cf.s0 = 0` on `E`!)
    intro n hn y hy
    have hL := huL_low cf.s0 ⟨le_rfl, hs_lt.le⟩ n hn y hy
    have h_eq : ∀ x, earlySolCore ctx cf pt F α β cf.s0 (x, y) = earlySolL ctx cf pt F α β cf.s0 (x, y) := fun x => by
      dsimp [earlySolCore]; rw [huH_s0 (x, y) hy, add_zero]
    unfold fcos fsin at hL ⊢
    exact ⟨by simp_rw [h_eq]; exact hL.1, by simp_rw [h_eq]; exact hL.2⟩

/-! ### Section 4: Fixed-Point Characterization & Clause (2) Difference Identity -/

private lemma timeI_mem_Icc_early {a b τ : ℝ} (hab : a ≤ b) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    timeI a b τ ∈ Icc a b := by
  unfold timeI; constructor <;> nlinarith [hτ.1, hτ.2]

private lemma earlySrc_lin (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {f g : ℝ → ℝ × ℝ → ℝ} (t : ℝ)
    (hf : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f)
    (hg : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) g) :
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun σ a => f σ a + t * g σ a) := by
  have hlo := hS.strip.lo_pos
  have hom_01 := (ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Af, hAf⟩ := hf.bdd; obtain ⟨Ag, hAg⟩ := hg.bdd
  refine ⟨fun s hs p => by rw [hf.per s hs p, hg.per s hs p],
    fun s hs => (hf.cont s hs).add (continuousOn_const.mul (hg.cont s hs)),
    fun p hp => (hf.meas p hp).add (aestronglyMeasurable_const.mul (hg.meas p hp)),
    ⟨|Af| + |t| * |Ag|, fun s hs => by
      have h1 : HmLe ctx.N S.P (m - 1) (f s) (|Af| * ctx.lv.omega ctx.lamf α₀ s) :=
        hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hAf s hs)
      have h2 : HmLe ctx.N S.P (m - 1) (fun a => t * g s a) (|t| * (|Ag| * ctx.lv.omega ctx.lamf α₀ s)) :=
        hmLeRaw_smul t (mul_nonneg (abs_nonneg Ag) (hom_01 s hs).1)
          (hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hAg s hs))
      have h3 := hmLeRaw_add_exact hlo (mul_nonneg (abs_nonneg Af) (hom_01 s hs).1)
        (mul_nonneg (abs_nonneg t) (mul_nonneg (abs_nonneg Ag) (hom_01 s hs).1)) h1 h2
      rwa [show |Af| * ctx.lv.omega ctx.lamf α₀ s + |t| * (|Ag| * ctx.lv.omega ctx.lamf α₀ s) =
        (|Af| + |t| * |Ag|) * ctx.lv.omega ctx.lamf α₀ s by ring] at h3⟩⟩

private lemma earlySrc_add (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f)
    (hg : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) g) :
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun σ a => f σ a + g σ a) := by
  have h := earlySrc_lin ctx hcf 1 hf hg
  rwa [show (fun σ a => f σ a + 1 * g σ a) = fun σ a => f σ a + g σ a from funext fun _ => funext fun _ => by ring] at h

private lemma earlySrc_sub (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f)
    (hg : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) g) :
    Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun σ a => f σ a - g σ a) := by
  have h := earlySrc_lin ctx hcf (-1) hf hg
  rwa [show (fun σ a => f σ a + -1 * g σ a) = fun σ a => f σ a - g σ a from funext fun _ => funext fun _ => by ring] at h

private lemma earlyHmc_add (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => f s p - f s₁ p) δ)
    (hg : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => g s p - g s₁ p) δ) :
    ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => (f s p + g s p) - (f s₁ p + g s₁ p)) δ := fun s₁ hs₁ δ hδ => by
  obtain ⟨η₁, hη₁, h1⟩ := hf s₁ hs₁ (δ / 2) (half_pos hδ)
  obtain ⟨η₂, hη₂, h2⟩ := hg s₁ hs₁ (δ / 2) (half_pos hδ)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hd => ?_⟩
  rw [show (fun p => (f s p + g s p) - (f s₁ p + g s₁ p)) = fun p => (f s p - f s₁ p) + (g s p - g s₁ p) from
    funext fun _ => by ring, ← add_halves δ]
  exact hmLeRaw_add_exact hS.strip.lo_pos (half_pos hδ).le (half_pos hδ).le
    (h1 s hs (lt_of_lt_of_le hd (min_le_left _ _))) (h2 s hs (lt_of_lt_of_le hd (min_le_right _ _)))

private lemma earlyHmc_sub (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => f s p - f s₁ p) δ)
    (hg : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => g s p - g s₁ p) δ) :
    ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => (f s p - g s p) - (f s₁ p - g s₁ p)) δ := fun s₁ hs₁ δ hδ => by
  obtain ⟨η₁, hη₁, h1⟩ := hf s₁ hs₁ (δ / 2) (half_pos hδ)
  obtain ⟨η₂, hη₂, h2⟩ := hg s₁ hs₁ (δ / 2) (half_pos hδ)
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs hd => ?_⟩
  rw [show (fun p => (f s p - g s p) - (f s₁ p - g s₁ p)) = fun p => (f s p - f s₁ p) - (g s p - g s₁ p) from
    funext fun _ => by ring, ← add_halves δ]
  exact hmLeRaw_sub_exact hS.strip.lo_pos (half_pos hδ).le (half_pos hδ).le
    (h1 s hs (lt_of_lt_of_le hd (min_le_left _ _))) (h2 s hs (lt_of_lt_of_le hd (min_le_right _ _)))

private lemma earlyLow_lin (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} {f g : ℝ → ℝ × ℝ → ℝ} (t : ℝ)
    (hf : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f)
    (hg : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) g)
    (hfl : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (f s))
    (hgl : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (g s)) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (fun p => f s p + t * g s p) := fun s hs n hn y hy => by
  have h1 := hfl s hs n hn y hy; have h2 := hgl s hs n hn y hy
  have hc1 : Continuous fun x => f s (x, y) := continuousOn_univ.1 ((hf.cont s hs).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
  have hc2 : Continuous fun x => g s (x, y) := continuousOn_univ.1 ((hg.cont s hs).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
  unfold fcos fsin at h1 h2 ⊢
  have hcos : Continuous fun x : ℝ => cos (↑n * x / ↑ctx.N) := Real.continuous_cos.comp (by fun_prop)
  have hsin : Continuous fun x : ℝ => sin (↑n * x / ↑ctx.N) := Real.continuous_sin.comp (by fun_prop)
  constructor
  · have hfn : (fun x => (f s (x, y) + t * g s (x, y)) * cos (↑n * x / ↑ctx.N)) =
        fun x => f s (x, y) * cos (↑n * x / ↑ctx.N) + t * (g s (x, y) * cos (↑n * x / ↑ctx.N)) := funext fun _ => by ring
    have hi1 : IntervalIntegrable (fun x => f s (x, y) * cos (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc1.mul hcos).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => t * (g s (x, y) * cos (↑n * x / ↑ctx.N))) volume 0 (2 * π * ↑ctx.N) :=
      (continuous_const.mul (hc2.mul hcos)).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, mul_add, h1.1, mul_left_comm (π * ↑ctx.N)⁻¹ t, h2.1, mul_zero, add_zero]
  · have hfn : (fun x => (f s (x, y) + t * g s (x, y)) * sin (↑n * x / ↑ctx.N)) =
        fun x => f s (x, y) * sin (↑n * x / ↑ctx.N) + t * (g s (x, y) * sin (↑n * x / ↑ctx.N)) := funext fun _ => by ring
    have hi1 : IntervalIntegrable (fun x => f s (x, y) * sin (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc1.mul hsin).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => t * (g s (x, y) * sin (↑n * x / ↑ctx.N))) volume 0 (2 * π * ↑ctx.N) :=
      (continuous_const.mul (hc2.mul hsin)).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, mul_add, h1.2, mul_left_comm (π * ↑ctx.N)⁻¹ t, h2.2, mul_zero, add_zero]

private lemma earlyLow_add (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f)
    (hg : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) g)
    (hfl : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (f s))
    (hgl : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (g s)) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (fun p => f s p + g s p) := fun s hs => by
  have h := earlyLow_lin ctx 1 hf hg hfl hgl s hs
  rwa [show (fun p => f s p + 1 * g s p) = fun p => f s p + g s p from funext fun _ => by ring] at h

private lemma earlyLow_sub (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f)
    (hg : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) g)
    (hfl : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (f s))
    (hgl : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (g s)) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (fun p => f s p - g s p) := fun s hs => by
  have h := earlyLow_lin ctx (-1) hf hg hfl hgl s hs
  rwa [show (fun p => f s p + -1 * g s p) = fun p => f s p - g s p from funext fun _ => by ring] at h

private lemma earlyHigh_add (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f)
    (hg : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) g)
    (hfh : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (f s))
    (hgh : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (g s)) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (fun p => f s p + g s p) := fun s hs y hy => by
  have h1 := hfh s hs y hy; have h2 := hgh s hs y hy
  have hc1 : Continuous fun x => f s (x, y) := continuousOn_univ.1 ((hf.cont s hs).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
  have hc2 : Continuous fun x => g s (x, y) := continuousOn_univ.1 ((hg.cont s hs).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
  refine ⟨by rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), h1.1, h2.1, add_zero],
    fun n hn1 hn2 => ?_⟩
  have hn1' := h1.2 n hn1 hn2; have hn2' := h2.2 n hn1 hn2
  unfold fcos fsin at hn1' hn2' ⊢
  have hcos : Continuous fun x : ℝ => cos (↑n * x / ↑ctx.N) := Real.continuous_cos.comp (by fun_prop)
  have hsin : Continuous fun x : ℝ => sin (↑n * x / ↑ctx.N) := Real.continuous_sin.comp (by fun_prop)
  constructor
  · have hfn : (fun x => (f s (x, y) + g s (x, y)) * cos (↑n * x / ↑ctx.N)) =
        fun x => f s (x, y) * cos (↑n * x / ↑ctx.N) + g s (x, y) * cos (↑n * x / ↑ctx.N) := funext fun _ => by ring
    have hi1 : IntervalIntegrable (fun x => f s (x, y) * cos (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc1.mul hcos).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => g s (x, y) * cos (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc2.mul hcos).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_add hi1 hi2, mul_add, hn1'.1, hn2'.1, add_zero]
  · have hfn : (fun x => (f s (x, y) + g s (x, y)) * sin (↑n * x / ↑ctx.N)) =
        fun x => f s (x, y) * sin (↑n * x / ↑ctx.N) + g s (x, y) * sin (↑n * x / ↑ctx.N) := funext fun _ => by ring
    have hi1 : IntervalIntegrable (fun x => f s (x, y) * sin (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc1.mul hsin).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => g s (x, y) * sin (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc2.mul hsin).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_add hi1 hi2, mul_add, hn1'.2, hn2'.2, add_zero]

private lemma earlyHigh_sub (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} {f g : ℝ → ℝ × ℝ → ℝ}
    (hf : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f)
    (hg : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) g)
    (hfh : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (f s))
    (hgh : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (g s)) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (fun p => f s p - g s p) := fun s hs y hy => by
  have h1 := hfh s hs y hy; have h2 := hgh s hs y hy
  have hc1 : Continuous fun x => f s (x, y) := continuousOn_univ.1 ((hf.cont s hs).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
  have hc2 : Continuous fun x => g s (x, y) := continuousOn_univ.1 ((hg.cont s hs).comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨mem_univ _, hy⟩)
  refine ⟨by rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _), h1.1, h2.1, sub_zero],
    fun n hn1 hn2 => ?_⟩
  have hn1' := h1.2 n hn1 hn2; have hn2' := h2.2 n hn1 hn2
  unfold fcos fsin at hn1' hn2' ⊢
  have hcos : Continuous fun x : ℝ => cos (↑n * x / ↑ctx.N) := Real.continuous_cos.comp (by fun_prop)
  have hsin : Continuous fun x : ℝ => sin (↑n * x / ↑ctx.N) := Real.continuous_sin.comp (by fun_prop)
  constructor
  · have hfn : (fun x => (f s (x, y) - g s (x, y)) * cos (↑n * x / ↑ctx.N)) =
        fun x => f s (x, y) * cos (↑n * x / ↑ctx.N) - g s (x, y) * cos (↑n * x / ↑ctx.N) := funext fun _ => by ring
    have hi1 : IntervalIntegrable (fun x => f s (x, y) * cos (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc1.mul hcos).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => g s (x, y) * cos (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc2.mul hcos).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_sub hi1 hi2, mul_sub, hn1'.1, hn2'.1, sub_zero]
  · have hfn : (fun x => (f s (x, y) - g s (x, y)) * sin (↑n * x / ↑ctx.N)) =
        fun x => f s (x, y) * sin (↑n * x / ↑ctx.N) - g s (x, y) * sin (↑n * x / ↑ctx.N) := funext fun _ => by ring
    have hi1 : IntervalIntegrable (fun x => f s (x, y) * sin (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc1.mul hsin).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x => g s (x, y) * sin (↑n * x / ↑ctx.N)) volume 0 (2 * π * ↑ctx.N) :=
      (hc2.mul hsin).intervalIntegrable _ _
    rw [hfn, intervalIntegral.integral_sub hi1 hi2, mul_sub, hn1'.2, hn2'.2, sub_zero]

private lemma earlyHmLe_congr_E {P : Profile} (hP : P.IsStrip) {N : ℕ} {r : ℕ} {f g : ℝ × ℝ → ℝ} {A : ℝ}
    (hfg : ∀ q : ℝ × ℝ, q.2 ∈ P.E → f q = g q) (hg : HmLe N P r g A) : HmLe N P r f A := by
  have hae : f =ᵐ[cylMeas (N : ℝ) P.lo P.hi] g := by
    have hE_eq : cylMeas (N : ℝ) P.lo P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE P.lo P.hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hE_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hP.lo_pos))] with q hq
    exact hfg q hq.2
  refine ⟨hg.1.congr hae.symm, le_of_eq_of_le ?_ hg.2⟩
  change hmSqRaw (N : ℝ) P.lo P.hi r r f = hmSqRaw (N : ℝ) P.lo P.hi r r g
  unfold hmSqRaw; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hw : weakL2Raw (N : ℝ) P.lo P.hi i j f = weakL2Raw (N : ℝ) P.lo P.hi i j g := by
    unfold weakL2Raw; refine iSup_congr fun ψ => ?_
    rw [integral_congr_ae (hae.mono fun q hq => by rw [hq])]
  rw [hw]

private lemma earlySrc_hmLe_at (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {f : ℝ → ℝ × ℝ → ℝ}
    (hf : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f) :
    ∃ A ≥ 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HmLe ctx.N S.P (m - 1) (f s) A := by
  have hom_01 := (ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Ar, hAr⟩ := hf.bdd
  exact ⟨|Ar|, abs_nonneg Ar, fun s hs =>
    hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]; exact mul_le_of_le_one_right (abs_nonneg Ar) (hom_01 s hs).2) (hAr s hs)⟩

/-- Partial-sum fixed-point identity: `(SL (K + 1), SH (K + 1))` equals the coupled solver applied to `(SL K, SH K)`. -/
private lemma earlyIter_partialSum_step (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (α β : ℕ → ℝ) :
    let uL : ℕ → ℝ → ℝ × ℝ → ℝ := fun k => (earlyIter ctx cf pt F α β k).1
    let uH : ℕ → ℝ → ℝ × ℝ → ℝ := fun k => (earlyIter ctx cf pt F α β k).2
    let SL : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s p => ∑ k ∈ Finset.range K, uL k s p
    let SH : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s p => ∑ k ∈ Finset.range K, uH k s p
    ∀ K : ℕ,
      (Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (SL K) ∧
       (∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
         HmLe ctx.N S.P (m - 1) (fun p => SL K s p - SL K s₁ p) δ) ∧
       (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (SL K s)) ∧
       Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (SH K) ∧
       (∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
         HmLe ctx.N S.P (m - 1) (fun p => SH K s p - SH K s₁ p) δ) ∧
       (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (SH K s))) ∧
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        SL (K + 1) s p = ctx.SolL cf (fun σ a => projL ctx.N (F σ) a +
          coupL ctx.N pt.csm pt.cr pt.R (SL K) (SH K) σ a) α β s p ∧
        SH (K + 1) s p = canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
          (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R (SL K) (SH K) σ a) s p) := by
  have hlo := hS.strip.lo_pos
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hpr := earlyIter_props ctx hcf hpt hF α β
  obtain ⟨hFL_src, hFL_low, hFH_src, _, _⟩ := projLH_src_and_whm ctx hcf hF
  let uL : ℕ → ℝ → ℝ × ℝ → ℝ := fun k => (earlyIter ctx cf pt F α β k).1
  let uH : ℕ → ℝ → ℝ × ℝ → ℝ := fun k => (earlyIter ctx cf pt F α β k).2
  let SL : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s p => ∑ k ∈ Finset.range K, uL k s p
  let SH : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s p => ∑ k ∈ Finset.range K, uH k s p
  have hSLH_reg : ∀ K : ℕ,
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (SL K) ∧
      (∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
        HmLe ctx.N S.P (m - 1) (fun p => SL K s p - SL K s₁ p) δ) ∧
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (SL K s)) ∧
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (SH K) ∧
      (∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
        HmLe ctx.N S.P (m - 1) (fun p => SH K s p - SH K s₁ p) δ) ∧
      (∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (SH K s)) := fun K => by
    induction K with
    | zero =>
      have h0_src : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun _ _ => 0) :=
        ⟨fun _ _ _ => rfl, fun _ _ => continuousOn_const, fun _ _ => aestronglyMeasurable_const,
         ⟨0, fun _ _ => by rw [zero_mul]; exact hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => rfl)⟩⟩
      have h0_hmc : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
          HmLe ctx.N S.P (m - 1) (fun _ => (0 : ℝ) - 0) δ := fun _ _ δ hδ =>
        ⟨1, one_pos, fun _ _ _ => hmLeRaw_mono_bound le_rfl hδ.le (hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => by ring))⟩
      have h0_low : LowFreq ctx.N S.P (fun _ => 0) := fun _ _ _ _ => by unfold fcos fsin; simp
      have h0_hi : HighFreq ctx.N S.P (fun _ => 0) := fun _ _ => ⟨by simp, fun _ _ _ => by unfold fcos fsin; simp⟩
      have hSL0 : SL 0 = fun _ _ => 0 := funext fun _ => funext fun _ => by simp [SL]
      have hSH0 : SH 0 = fun _ _ => 0 := funext fun _ => funext fun _ => by simp [SH]
      rw [hSL0, hSH0]; exact ⟨h0_src, h0_hmc, fun _ _ => h0_low, h0_src, h0_hmc, fun _ _ => h0_hi⟩
    | succ K ih =>
      have hSL_eq : SL (K + 1) = fun σ a => SL K σ a + uL K σ a := funext fun _ => funext fun _ => Finset.sum_range_succ _ K
      have hSH_eq : SH (K + 1) = fun σ a => SH K σ a + uH K σ a := funext fun _ => funext fun _ => Finset.sum_range_succ _ K
      rw [hSL_eq, hSH_eq]
      exact ⟨earlySrc_add ctx hcf ih.1 (hpr K).1, earlyHmc_add ctx ih.2.1 (hpr K).2.1,
        earlyLow_add ctx ih.1 (hpr K).1 ih.2.2.1 (hpr K).2.2.1,
        earlySrc_add ctx hcf ih.2.2.2.1 (hpr K).2.2.2.1, earlyHmc_add ctx ih.2.2.2.2.1 (hpr K).2.2.2.2.1,
        earlyHigh_add ctx ih.2.2.2.1 (hpr K).2.2.2.1 ih.2.2.2.2.2 (hpr K).2.2.2.2.2.1⟩
  dsimp only; intro K
  refine ⟨hSLH_reg K, ?_⟩
  induction K with
  | zero =>
    have hreg0 := hSLH_reg 0
    obtain ⟨hcL0, hcL0_l, hcH0, _, _⟩ := coupLH_src_and_whm ctx hcf hpt hreg0.1 hreg0.2.1 hreg0.2.2.1
      hreg0.2.2.2.1 hreg0.2.2.2.2.1 hreg0.2.2.2.2.2
    have hc0_eq : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        coupL ctx.N pt.csm pt.cr pt.R (SL 0) (SH 0) s p = 0 ∧
        coupH ctx.N pt.csm pt.cr pt.R (SL 0) (SH 0) s p = 0 := fun s hs p hp => by
      have h0 := ep.hcoup_pt ctx.hN hε hpt (Or.inl rfl) hs le_rfl le_rfl (hreg0.1.per s hs) (hreg0.1.cont s hs)
        (hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => by simp [SL])) (hreg0.2.2.1 s hs)
        (hreg0.2.2.2.1.per s hs) (hreg0.2.2.2.1.cont s hs)
        (hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => by simp [SH])) (hreg0.2.2.2.2.2 s hs)
      obtain ⟨C0, _, hC0⟩ := abs_le_of_hmLeRaw_two hlo hS.strip.lo_lt_hi
      have hL := hC0 ctx.hN (mul_nonneg (mul_nonneg ep.hCcoup_pos.le hε) (by norm_num)) h0.1 h0.2.1 (hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega) h0.2.2.2.1) p ⟨mem_univ _, hp⟩
      have hH := hC0 ctx.hN (mul_nonneg (mul_nonneg ep.hCcoup_pos.le hε) (by norm_num)) h0.2.2.2.2.1 h0.2.2.2.2.2.1 (hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega) h0.2.2.2.2.2.2.2) p ⟨mem_univ _, hp⟩
      rw [add_zero, mul_zero, mul_zero] at hL hH
      exact ⟨abs_nonpos_iff.1 hL, abs_nonpos_iff.1 hH⟩
    intro s hs p hp
    have hL_congr := solL_congr_E ctx hcf hFL_src (earlySrc_add ctx hcf hFL_src hcL0) hFL_low
      (earlyLow_add ctx hFL_src hcL0 hFL_low hcL0_l)
      (fun σ hσ q hq => by rw [(hc0_eq σ hσ q hq).1, add_zero]) α β s hs p hp
    have hH_congr := canonHighSol_congr_E ctx hcf hpt hFH_src (earlySrc_add ctx hcf hFH_src hcH0)
      (fun σ hσ q hq => by rw [(hc0_eq σ hσ q hq).2, add_zero]) s hs p hp
    exact ⟨by rw [Finset.range_one, Finset.sum_singleton]; exact hL_congr,
      by rw [Finset.range_one, Finset.sum_singleton]; exact hH_congr⟩
  | succ K ih =>
    have hregK := hSLH_reg K; have hregK1 := hSLH_reg (K + 1)
    obtain ⟨hcLK, hcLK_l, hcHK, _, _⟩ := coupLH_src_and_whm ctx hcf hpt hregK.1 hregK.2.1 hregK.2.2.1
      hregK.2.2.2.1 hregK.2.2.2.2.1 hregK.2.2.2.2.2
    obtain ⟨hcLK1, hcLK1_l, hcHK1, _, _⟩ := coupLH_src_and_whm ctx hcf hpt hregK1.1 hregK1.2.1 hregK1.2.2.1
      hregK1.2.2.2.1 hregK1.2.2.2.2.1 hregK1.2.2.2.2.2
    obtain ⟨hcLu, hcLu_l, hcHu, _, _⟩ := coupLH_src_and_whm ctx hcf hpt (hpr K).1 (hpr K).2.1 (hpr K).2.2.1
      (hpr K).2.2.2.1 (hpr K).2.2.2.2.1 (hpr K).2.2.2.2.2.1
    -- Pointwise `coup(SL (K + 1), SH (K + 1)) = coup(SL K, SH K) + coup(uL K, uH K)` on `E`!
    have hcoup_add : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        coupL ctx.N pt.csm pt.cr pt.R (SL (K + 1)) (SH (K + 1)) s p =
          coupL ctx.N pt.csm pt.cr pt.R (SL K) (SH K) s p + coupL ctx.N pt.csm pt.cr pt.R (uL K) (uH K) s p ∧
        coupH ctx.N pt.csm pt.cr pt.R (SL (K + 1)) (SH (K + 1)) s p =
          coupH ctx.N pt.csm pt.cr pt.R (SL K) (SH K) s p + coupH ctx.N pt.csm pt.cr pt.R (uL K) (uH K) s p := fun s hs p hp => by
      obtain ⟨AL1, hAL1_nn, hAL1⟩ := earlySrc_hmLe_at ctx hcf hregK.1
      obtain ⟨AH1, hAH1_nn, hAH1⟩ := earlySrc_hmLe_at ctx hcf hregK.2.2.2.1
      obtain ⟨AL2, hAL2_nn, hAL2⟩ := earlySrc_hmLe_at ctx hcf (hpr K).1
      obtain ⟨AH2, hAH2_nn, hAH2⟩ := earlySrc_hmLe_at ctx hcf (hpr K).2.2.2.1
      have hlin := coupLH_linear hS.strip ctx.hN hm hε (hpt.csm_bd s hs) (hpt.cr_bd s hs) (hpt.R_lin s hs)
        (fun f A hf_p hf_c hf_h => hpt.R_bd s hs (m - 1) (Or.inl rfl) f A hf_p hf_c hf_h)
        hAL1_nn hAH1_nn hAL2_nn hAH2_nn
        ⟨hregK.1.per s hs, hregK.1.cont s hs, hAL1 s hs⟩ ⟨hregK.2.2.2.1.per s hs, hregK.2.2.2.1.cont s hs, hAH1 s hs⟩
        ⟨(hpr K).1.per s hs, (hpr K).1.cont s hs, hAL2 s hs⟩ ⟨(hpr K).2.2.2.1.per s hs, (hpr K).2.2.2.1.cont s hs, hAH2 s hs⟩
        1 hp
      have hSL_eq : (fun σ a => SL K σ a + 1 * uL K σ a) = SL (K + 1) :=
        funext fun _ => funext fun _ => by dsimp [SL]; rw [Finset.sum_range_succ]; ring
      have hSH_eq : (fun σ a => SH K σ a + 1 * uH K σ a) = SH (K + 1) :=
        funext fun _ => funext fun _ => by dsimp [SH]; rw [Finset.sum_range_succ]; ring
      rw [hSL_eq, hSH_eq, one_mul, one_mul] at hlin; exact hlin
    intro s hs p hp
    have hFL_sum_src := earlySrc_add ctx hcf hFL_src hcLK
    have hFL_sum_low := earlyLow_add ctx hFL_src hcLK hFL_low hcLK_l
    have hFL1_sum_src := earlySrc_add ctx hcf hFL_src hcLK1
    have hFL1_sum_low := earlyLow_add ctx hFL_src hcLK1 hFL_low hcLK1_l
    have hL_lin := (ctx.hSolL_main cf hcf _ _ α β (fun _ => 0) (fun _ => 0) hFL_sum_src hcLu
      (fun σ hσ => ⟨hFL_sum_low σ hσ, hcLu_l σ hσ⟩)).1 1 s hs p hp
    have hL_congr := solL_congr_E ctx hcf (earlySrc_add ctx hcf hFL_sum_src hcLu) hFL1_sum_src
      (earlyLow_add ctx hFL_sum_src hcLu hFL_sum_low hcLu_l) hFL1_sum_low
      (fun σ hσ q hq => by rw [(hcoup_add σ hσ q hq).1]; ring) α β s hs p hp
    have hH_lin := ep.hhigh_lin ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt
      _ _ 1 (earlySrc_add ctx hcf hFH_src hcHK) hcHu s hs p
    have hH_congr := canonHighSol_congr_E ctx hcf hpt (earlySrc_add ctx hcf (earlySrc_add ctx hcf hFH_src hcHK) hcHu)
      (earlySrc_add ctx hcf hFH_src hcHK1) (fun σ hσ q hq => by rw [(hcoup_add σ hσ q hq).2]; ring) s hs p hp
    have hα_add : (fun n => α n + 1 * 0) = α := funext fun _ => by ring
    have hβ_add : (fun n => β n + 1 * 0) = β := funext fun _ => by ring
    have h1L : (fun σ a => (projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R (SL K) (SH K) σ a) +
        1 * coupL ctx.N pt.csm pt.cr pt.R (uL K) (uH K) σ a) =
        fun σ a => (projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R (SL K) (SH K) σ a) +
          coupL ctx.N pt.csm pt.cr pt.R (uL K) (uH K) σ a := funext fun _ => funext fun _ => by ring
    have h1H : (fun σ a => (projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R (SL K) (SH K) σ a) +
        1 * coupH ctx.N pt.csm pt.cr pt.R (uL K) (uH K) σ a) =
        fun σ a => (projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R (SL K) (SH K) σ a) +
          coupH ctx.N pt.csm pt.cr pt.R (uL K) (uH K) σ a := funext fun _ => funext fun _ => by ring
    rw [hα_add, hβ_add, h1L, one_mul] at hL_lin
    rw [h1H, one_mul] at hH_lin
    constructor
    · rw [Finset.sum_range_succ, (ih s hs p hp).1]
      change _ + ctx.SolL cf _ (fun _ => 0) (fun _ => 0) s p = _
      rw [← hL_lin, hL_congr]
    · rw [Finset.sum_range_succ, (ih s hs p hp).2]
      change _ + canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt _ s p = _
      rw [← hH_lin, hH_congr]

/-- Pointwise stability bound for the coupled `(SolL, canonHighSol)` operator on two admissible pairs
`(uL₁, uH₁)` and `(uL₂, uH₂)` whose difference has `WHmLe (m - 1)` bound `D`. -/
private lemma earlySolLH_coupled_diff_pt (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F uL₁ uH₁ uL₂ uH₂ : ℝ → ℝ × ℝ → ℝ} (α β : ℕ → ℝ) {C0 D : ℝ}
    (hC0 : ∀ {A : ℝ} {f : ℝ × ℝ → ℝ}, 0 ≤ A → PerXRaw (↑ctx.N) f → ContinuousOn f (univ ×ˢ S.P.E) →
      HmLeRaw (↑ctx.N) S.P.lo S.P.hi 2 f A → ∀ p ∈ univ ×ˢ S.P.E, |f p| ≤ C0 * A)
    (hD : 0 ≤ D)
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (huL₁_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL₁)
    (huL₁_c : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => uL₁ s p - uL₁ s₁ p) δ)
    (huL₁_l : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (uL₁ s))
    (huH₁_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH₁)
    (huH₁_c : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => uH₁ s p - uH₁ s₁ p) δ)
    (huH₁_h : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (uH₁ s))
    (huL₂_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL₂)
    (huL₂_c : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => uL₂ s p - uL₂ s₁ p) δ)
    (huL₂_l : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (uL₂ s))
    (huH₂_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH₂)
    (huH₂_c : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => uH₂ s p - uH₂ s₁ p) δ)
    (huH₂_h : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (uH₂ s))
    (hdL_w : WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun σ a => uL₁ σ a - uL₂ σ a) D)
    (hdH_w : WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun σ a => uH₁ σ a - uH₂ σ a) D) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      |ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R uL₁ uH₁ σ a) α β s p -
        ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R uL₂ uH₂ σ a) α β s p| ≤
        C0 * (ctx.lv.Q ^ ep.Cm_L * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D))) ∧
      |canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
          (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R uL₁ uH₁ σ a) s p -
        canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
          (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R uL₂ uH₂ σ a) s p| ≤
        C0 * (ctx.lv.Q ^ ep.C_E * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D))) := by
  have hlo := hS.strip.lo_pos
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  obtain ⟨hFL_src, hFL_low, hFH_src, _, _⟩ := projLH_src_and_whm ctx hcf hF
  obtain ⟨hcL1, hcL1_l, hcH1, _, _⟩ := coupLH_src_and_whm ctx hcf hpt huL₁_s huL₁_c huL₁_l huH₁_s huH₁_c huH₁_h
  obtain ⟨hcL2, hcL2_l, hcH2, _, _⟩ := coupLH_src_and_whm ctx hcf hpt huL₂_s huL₂_c huL₂_l huH₂_s huH₂_c huH₂_h
  let dL : ℝ → ℝ × ℝ → ℝ := fun σ a => uL₁ σ a - uL₂ σ a
  let dH : ℝ → ℝ × ℝ → ℝ := fun σ a => uH₁ σ a - uH₂ σ a
  have hdL_s := earlySrc_sub ctx hcf huL₁_s huL₂_s; have hdH_s := earlySrc_sub ctx hcf huH₁_s huH₂_s
  have hdL_c := earlyHmc_sub ctx huL₁_c huL₂_c; have hdH_c := earlyHmc_sub ctx huH₁_c huH₂_c
  have hdL_l := earlyLow_sub ctx huL₁_s huL₂_s huL₁_l huL₂_l
  have hdH_h := earlyHigh_sub ctx huH₁_s huH₂_s huH₁_h huH₂_h
  obtain ⟨hcdL, hcdL_l, hcdH, _, hcd_whm⟩ := coupLH_src_and_whm ctx hcf hpt hdL_s hdL_c hdL_l hdH_s hdH_c hdH_h
  obtain ⟨hcdL_w, hcdH_w⟩ := hcd_whm (m - 1) D D (Or.inl rfl) hD hD hdL_w hdH_w
  obtain ⟨AL1, hAL1_nn, hAL1⟩ := earlySrc_hmLe_at ctx hcf huL₁_s
  obtain ⟨AH1, hAH1_nn, hAH1⟩ := earlySrc_hmLe_at ctx hcf huH₁_s
  obtain ⟨AL2, hAL2_nn, hAL2⟩ := earlySrc_hmLe_at ctx hcf huL₂_s
  obtain ⟨AH2, hAH2_nn, hAH2⟩ := earlySrc_hmLe_at ctx hcf huH₂_s
  have hcoup_sub : ∀ σ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      coupL ctx.N pt.csm pt.cr pt.R uL₁ uH₁ σ q + (-1 : ℝ) * coupL ctx.N pt.csm pt.cr pt.R uL₂ uH₂ σ q =
        coupL ctx.N pt.csm pt.cr pt.R dL dH σ q ∧
      coupH ctx.N pt.csm pt.cr pt.R uL₁ uH₁ σ q + (-1 : ℝ) * coupH ctx.N pt.csm pt.cr pt.R uL₂ uH₂ σ q =
        coupH ctx.N pt.csm pt.cr pt.R dL dH σ q := fun σ hσ q hq => by
    have hlin := coupLH_linear hS.strip ctx.hN hm hε (hpt.csm_bd σ hσ) (hpt.cr_bd σ hσ) (hpt.R_lin σ hσ)
      (fun f A hf_p hf_c hf_h => hpt.R_bd σ hσ (m - 1) (Or.inl rfl) f A hf_p hf_c hf_h)
      hAL1_nn hAH1_nn hAL2_nn hAH2_nn
      ⟨huL₁_s.per σ hσ, huL₁_s.cont σ hσ, hAL1 σ hσ⟩ ⟨huH₁_s.per σ hσ, huH₁_s.cont σ hσ, hAH1 σ hσ⟩
      ⟨huL₂_s.per σ hσ, huL₂_s.cont σ hσ, hAL2 σ hσ⟩ ⟨huH₂_s.per σ hσ, huH₂_s.cont σ hσ, hAH2 σ hσ⟩
      (-1) hq
    have hL_eq : (fun τ a => uL₁ τ a + -1 * uL₂ τ a) = dL := funext fun _ => funext fun _ => by dsimp [dL]; ring
    have hH_eq : (fun τ a => uH₁ τ a + -1 * uH₂ τ a) = dH := funext fun _ => funext fun _ => by dsimp [dH]; ring
    rw [hL_eq, hH_eq] at hlin; exact ⟨hlin.1.symm, hlin.2.symm⟩
  have hFL1_s := earlySrc_add ctx hcf hFL_src hcL1; have hFL2_s := earlySrc_add ctx hcf hFL_src hcL2
  have hFL1_l := earlyLow_add ctx hFL_src hcL1 hFL_low hcL1_l; have hFL2_l := earlyLow_add ctx hFL_src hcL2 hFL_low hcL2_l
  have hFH1_s := earlySrc_add ctx hcf hFH_src hcH1; have hFH2_s := earlySrc_add ctx hcf hFH_src hcH2
  have hA_d_nn : 0 ≤ ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D) := mul_nonneg (mul_nonneg ep.hCcoup_pos.le hε) (add_nonneg hD hD)
  have hLm := ctx.hSolL_main cf hcf _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) hcdL hcdL (fun σ hσ => ⟨hcdL_l σ hσ, hcdL_l σ hσ⟩)
  have h0ran : HmLe ctx.N S.P 0 (ranP S ctx.lamf ctx.N ctx.Ap (fun _ => 0) (fun _ => 0)) 0 :=
    hmLeRaw_zero_of_eq_zero_E hlo (fun q _ => by unfold ranP; simp)
  have hHm := ep.hhigh_main ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt _ hcdH
  intro s hs p hp
  constructor
  · have hL_diff_eq : ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R uL₁ uH₁ σ a) α β s p -
        ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R uL₂ uH₂ σ a) α β s p =
        ctx.SolL cf (coupL ctx.N pt.csm pt.cr pt.R dL dH) (fun _ => 0) (fun _ => 0) s p := by
      have hlin := (ctx.hSolL_main cf hcf _ _ α β α β hFL1_s hFL2_s (fun σ hσ => ⟨hFL1_l σ hσ, hFL2_l σ hσ⟩)).1 (-1) s hs p hp
      have hα0 : (fun n => α n + -1 * α n) = fun _ => 0 := funext fun _ => by ring
      have hβ0 : (fun n => β n + -1 * β n) = fun _ => 0 := funext fun _ => by ring
      rw [hα0, hβ0] at hlin
      have hcongr := solL_congr_E ctx hcf (earlySrc_lin ctx hcf (-1) hFL1_s hFL2_s) hcdL
        (earlyLow_lin ctx (-1) hFL1_s hFL2_s hFL1_l hFL2_l) hcdL_l
        (fun σ hσ q hq => by linarith only [(hcoup_sub σ hσ q hq).1]) (fun _ => 0) (fun _ => 0) s hs p hp
      rw [hcongr] at hlin; linarith only [hlin]
    rw [hL_diff_eq]
    have hLbd := (hLm.2.2.2.2.2.2 (m - 1) _ 0 (by omega) (by omega) hA_d_nn le_rfl hcdL_w h0ran).1 s hs
    rw [add_zero] at hLbd
    have hLbd1 := hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) hA_d_nn) (hom_01 s hs).1)
      (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hQpos.le _) hA_d_nn) (hom_01 s hs).2) hLbd
    exact hC0 (mul_nonneg (Real.rpow_nonneg hQpos.le _) hA_d_nn) (hLm.2.1.per s hs) (hLm.2.1.cont s hs)
      (hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega) hLbd1) p ⟨mem_univ _, hp⟩
  · have hH_diff_eq : canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
          (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R uL₁ uH₁ σ a) s p -
        canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
          (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R uL₂ uH₂ σ a) s p =
        canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
          (coupH ctx.N pt.csm pt.cr pt.R dL dH) s p := by
      have hlin := ep.hhigh_lin ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt _ _ (-1) hFH1_s hFH2_s s hs p
      have hcongr := canonHighSol_congr_E ctx hcf hpt (earlySrc_lin ctx hcf (-1) hFH1_s hFH2_s) hcdH
        (fun σ hσ q hq => by linarith only [(hcoup_sub σ hσ q hq).2]) s hs p hp
      rw [hcongr] at hlin; linarith only [hlin]
    rw [hH_diff_eq]
    have hHbd := hHm.2.2.2.2.2 (m - 1) _ (Or.inl rfl) hA_d_nn hcdH_w s hs
    have hHbd1 := hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) hA_d_nn) (hom_01 s hs).1)
      (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hQpos.le _) hA_d_nn) (hom_01 s hs).2) hHbd
    exact hC0 (mul_nonneg (Real.rpow_nonneg hQpos.le _) hA_d_nn) (hHm.1.per s hs) (hHm.1.cont s hs)
      (hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega) hHbd1) p ⟨mem_univ _, hp⟩

/-- `(earlySolL, earlySolH)` is a fixed point of the coupled `(SolL, canonHighSol)` system on `Icc cf.s0 se × E`. -/
lemma earlySolLH_fixed_point (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (α β : ℕ → ℝ) :
    let uL := earlySolL ctx cf pt F α β
    let uH := earlySolH ctx cf pt F α β
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      uL s p = ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R uL uH σ a) α β s p ∧
      uH s p = canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
        (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R uL uH σ a) s p := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hLpos : 0 < ctx.lv.L := by linarith [ep.hL0_ge2.trans ctx.hL]
  have hlamf_pos : 0 < ctx.lamf := by
    have hh := hc.2.2.1; unfold Level.h at hh
    exact (div_pos_iff_of_pos_right (by positivity : 0 < ctx.lv.L ^ (12 : ℕ))).1 hh
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_nn : 0 ≤ earlyRho ep ctx.lv := mul_nonneg (mul_nonneg (by norm_num) ep.hCcoup_pos.le) (Real.rpow_nonneg hQpos.le _)
  have hρ_lt1 : earlyRho ep ctx.lv < 1 := by
    have hhalf : earlyRho ep ctx.lv ≤ 1 / 2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith
  obtain ⟨C0, _, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  have hcl1 := earlySolCore_clause1 ctx hcf hpt hF hF α β α β
  have huL_s := hcl1.2.1; have huL_c := hcl1.2.2.1; have huL_l := hcl1.2.2.2.1
  have huH_s := hcl1.2.2.2.2.1; have huH_c := hcl1.2.2.2.2.2.1; have huH_h := hcl1.2.2.2.2.2.2.1
  have hpr := earlyIter_props ctx hcf hpt hF α β
  have hstep := earlyIter_partialSum_step ctx hcf hpt hF α β
  let uL := earlySolL ctx cf pt F α β; let uH := earlySolH ctx cf pt F α β
  let SL : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s p => ∑ k ∈ Finset.range K, (earlyIter ctx cf pt F α β k).1 s p
  let SH : ℕ → ℝ → ℝ × ℝ → ℝ := fun K s p => ∑ k ∈ Finset.range K, (earlyIter ctx cf pt F α β k).2 s p
  obtain ⟨A1_r, hF_w0⟩ := hF.bdd
  have hFA1 : WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F |A1_r| :=
    fun s hs => hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hF_w0 s hs)
  obtain ⟨A2, hA2, _, hA2_ran⟩ := ranP_hmLe0_unif hS ctx.hN hLpos hlamf_pos ctx.hAp
    (αn := fun _ => α) (βn := fun _ => β) (fun _ _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩)
  set B₀ : ℝ := ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * |A1_r| + A2)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)
  have htsumL : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      (∀ q ∈ univ ×ˢ S.P.E, Summable fun k => (earlyIter ctx cf pt F α β k).1 s q) ∧
      ∀ K : ℕ, HmLe ctx.N S.P (m - 1) (fun q => uL s q - SL K s q)
        (((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)) * ctx.lv.omega ctx.lamf α₀ s) := fun s hs => by
    have hts := hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) (mul_nonneg hB₀ (hom_01 s hs).1) hρ_nn hρ_lt1
      (fun k => (hpr k).1.per s hs) (fun k => (hpr k).1.cont s hs)
      (fun k => by
        have h1 := ((hpr k).2.2.2.2.2.2.2.2 (m - 1) |A1_r| A2 (Or.inl rfl) (abs_nonneg _) hA2 hFA1 hA2_ran).1 s hs
        rwa [show B₀ * earlyRho ep ctx.lv ^ k * ctx.lv.omega ctx.lamf α₀ s =
          B₀ * ctx.lv.omega ctx.lamf α₀ s * earlyRho ep ctx.lv ^ k by ring] at h1)
    exact ⟨hts.1, fun K => by
      have h1 := hts.2.2.2.2 K
      rwa [show ((m - 1 + 1 : ℕ) : ℝ) * (B₀ * ctx.lv.omega ctx.lamf α₀ s * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)) =
        ((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)) * ctx.lv.omega ctx.lamf α₀ s by ring] at h1⟩
  have htsumH : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
      (∀ q ∈ univ ×ˢ S.P.E, Summable fun k => (earlyIter ctx cf pt F α β k).2 s q) ∧
      ∀ K : ℕ, HmLe ctx.N S.P (m - 1) (fun q => uH s q - SH K s q)
        (((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)) * ctx.lv.omega ctx.lamf α₀ s) := fun s hs => by
    have hts := hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) (mul_nonneg hB₀ (hom_01 s hs).1) hρ_nn hρ_lt1
      (fun k => (hpr k).2.2.2.1.per s hs) (fun k => (hpr k).2.2.2.1.cont s hs)
      (fun k => by
        have h1 := ((hpr k).2.2.2.2.2.2.2.2 (m - 1) |A1_r| A2 (Or.inl rfl) (abs_nonneg _) hA2 hFA1 hA2_ran).2 s hs
        rwa [show B₀ * earlyRho ep ctx.lv ^ k * ctx.lv.omega ctx.lamf α₀ s =
          B₀ * ctx.lv.omega ctx.lamf α₀ s * earlyRho ep ctx.lv ^ k by ring] at h1)
    exact ⟨hts.1, fun K => by
      have h1 := hts.2.2.2.2 K
      rwa [show ((m - 1 + 1 : ℕ) : ℝ) * (B₀ * ctx.lv.omega ctx.lamf α₀ s * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)) =
        ((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)) * ctx.lv.omega ctx.lamf α₀ s by ring] at h1⟩
  set D_K : ℕ → ℝ := fun K => ((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv))
  have hDK_nn : ∀ K, 0 ≤ D_K K := fun K => mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (mul_nonneg hB₀ (pow_nonneg hρ_nn K)) (sub_pos.2 hρ_lt1).le)
  have hdiff_K : ∀ K : ℕ, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      |ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R uL uH σ a) α β s p - SL (K + 1) s p| ≤
        C0 * (ctx.lv.Q ^ ep.Cm_L * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D_K K + D_K K))) ∧
      |canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
          (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R uL uH σ a) s p - SH (K + 1) s p| ≤
        C0 * (ctx.lv.Q ^ ep.C_E * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D_K K + D_K K))) := fun K s hs p hp => by
    have hregK := (hstep K).1
    have hd := earlySolLH_coupled_diff_pt ctx hcf hpt α β (fun hA hp' hc' hh' => hC0 ctx.hN hA hp' hc' hh') (hDK_nn K)
      hF huL_s huL_c huL_l huH_s huH_c huH_h hregK.1 hregK.2.1 hregK.2.2.1 hregK.2.2.2.1 hregK.2.2.2.2.1 hregK.2.2.2.2.2
      (fun σ hσ => (htsumL σ hσ).2 K) (fun σ hσ => (htsumH σ hσ).2 K) s hs p hp
    have hst := (hstep K).2 s hs p hp
    dsimp only at hst
    dsimp only [SL, SH]
    rw [hst.1, hst.2]
    exact hd
  dsimp only; intro s hs p hp
  have hDK_lim : Tendsto D_K atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul B₀
    have h2 := (h1.div_const (1 - earlyRho ep ctx.lv)).const_mul ((m - 1 + 1 : ℕ) : ℝ)
    simpa only [D_K, mul_zero, zero_div] using h2
  have hSL_lim : Tendsto (fun K : ℕ => SL (K + 1) s p) atTop (𝓝 (uL s p)) :=
    ((htsumL s hs).1 p ⟨mem_univ _, hp⟩).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hSH_lim : Tendsto (fun K : ℕ => SH (K + 1) s p) atTop (𝓝 (uH s p)) :=
    ((htsumH s hs).1 p ⟨mem_univ _, hp⟩).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  constructor
  · have hlim0 : Tendsto (fun K : ℕ => C0 * (ctx.lv.Q ^ ep.Cm_L * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D_K K + D_K K)))) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (((hDK_lim.add hDK_lim).const_mul (ep.C_coup * ctx.lv.Q ^ (-ep.Pm))).const_mul (ctx.lv.Q ^ ep.Cm_L)).const_mul C0
    have hsub0 : Tendsto (fun K : ℕ => ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R uL uH σ a) α β s p - SL (K + 1) s p) atTop (𝓝 0) :=
      squeeze_zero_norm' (Eventually.of_forall fun K => by rw [Real.norm_eq_abs]; exact (hdiff_K K s hs p hp).1) hlim0
    have hlim2 : Tendsto (fun K : ℕ => SL (K + 1) s p) atTop
        (𝓝 (ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R uL uH σ a) α β s p)) := by
      have h := (tendsto_const_nhds (x := ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R uL uH σ a) α β s p)).sub hsub0
      simpa only [sub_sub_cancel, sub_zero] using h
    exact tendsto_nhds_unique hSL_lim hlim2
  · have hlim0 : Tendsto (fun K : ℕ => C0 * (ctx.lv.Q ^ ep.C_E * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D_K K + D_K K)))) atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero] using (((hDK_lim.add hDK_lim).const_mul (ep.C_coup * ctx.lv.Q ^ (-ep.Pm))).const_mul (ctx.lv.Q ^ ep.C_E)).const_mul C0
    have hsub0 : Tendsto (fun K : ℕ => canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
        (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R uL uH σ a) s p - SH (K + 1) s p) atTop (𝓝 0) :=
      squeeze_zero_norm' (Eventually.of_forall fun K => by rw [Real.norm_eq_abs]; exact (hdiff_K K s hs p hp).2) hlim0
    have hlim2 : Tendsto (fun K : ℕ => SH (K + 1) s p) atTop
        (𝓝 (canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
          (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R uL uH σ a) s p)) := by
      have h := (tendsto_const_nhds (x := canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
          (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R uL uH σ a) s p)).sub hsub0
      simpa only [sub_sub_cancel, sub_zero] using h
    exact tendsto_nhds_unique hSH_lim hlim2

/-- Uniqueness of fixed points of the coupled `(SolL, canonHighSol)` system on `Icc cf.s0 se × E`
by `(1/2)`-contraction iteration. -/
lemma earlySolLH_unique_fixed_point (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (α β : ℕ → ℝ) {vL vH : ℝ → ℝ × ℝ → ℝ}
    (hvL_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) vL)
    (hvL_c : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => vL s p - vL s₁ p) δ)
    (hvL_l : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (vL s))
    (hvH_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) vH)
    (hvH_c : ∀ s₁ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), |s - s₁| < η →
      HmLe ctx.N S.P (m - 1) (fun p => vH s p - vH s₁ p) δ)
    (hvH_h : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), HighFreq ctx.N S.P (vH s))
    (hfpL : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      vL s p = ctx.SolL cf (fun σ a => projL ctx.N (F σ) a + coupL ctx.N pt.csm pt.cr pt.R vL vH σ a) α β s p)
    (hfpH : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      vH s p = canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
        (fun σ a => projH ctx.N (F σ) a + coupH ctx.N pt.csm pt.cr pt.R vL vH σ a) s p) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      vL s p = earlySolL ctx cf pt F α β s p ∧ vH s p = earlySolH ctx cf pt F α β s p := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hQ1 : 1 ≤ ctx.lv.Q := by linarith [hc.1]
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hρ_nn : 0 ≤ earlyRho ep ctx.lv := mul_nonneg (mul_nonneg (by norm_num) ep.hCcoup_pos.le) (Real.rpow_nonneg hQpos.le _)
  have hρ_lt1 : earlyRho ep ctx.lv < 1 := by
    have hhalf : earlyRho ep ctx.lv ≤ 1 / 2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith
  obtain ⟨C0, _, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  have hcl1 := earlySolCore_clause1 ctx hcf hpt hF hF α β α β
  have huL_s := hcl1.2.1; have huL_c := hcl1.2.2.1; have huL_l := hcl1.2.2.2.1
  have huH_s := hcl1.2.2.2.2.1; have huH_c := hcl1.2.2.2.2.2.1; have huH_h := hcl1.2.2.2.2.2.2.1
  have hfp_u := earlySolLH_fixed_point ctx hcf hpt hF α β
  let uL := earlySolL ctx cf pt F α β; let uH := earlySolH ctx cf pt F α β
  let dL : ℝ → ℝ × ℝ → ℝ := fun σ a => vL σ a - uL σ a
  let dH : ℝ → ℝ × ℝ → ℝ := fun σ a => vH σ a - uH σ a
  obtain ⟨hFL_src, hFL_low, hFH_src, _, _⟩ := projLH_src_and_whm ctx hcf hF
  obtain ⟨hcLv, hcLv_l, hcHv, _, _⟩ := coupLH_src_and_whm ctx hcf hpt hvL_s hvL_c hvL_l hvH_s hvH_c hvH_h
  obtain ⟨hcLu, hcLu_l, hcHu, _, _⟩ := coupLH_src_and_whm ctx hcf hpt huL_s huL_c huL_l huH_s huH_c huH_h
  have hdL_s := earlySrc_sub ctx hcf hvL_s huL_s
  have hdH_s := earlySrc_sub ctx hcf hvH_s huH_s
  have hdL_c := earlyHmc_sub ctx hvL_c huL_c
  have hdH_c := earlyHmc_sub ctx hvH_c huH_c
  have hdL_l := earlyLow_sub ctx hvL_s huL_s hvL_l huL_l
  have hdH_h := earlyHigh_sub ctx hvH_s huH_s hvH_h huH_h
  obtain ⟨hcdL, hcdL_l, hcdH, _, hcd_whm⟩ := coupLH_src_and_whm ctx hcf hpt hdL_s hdL_c hdL_l hdH_s hdH_c hdH_h
  -- Homogeneous fixed point for `(dL, dH)` on `Icc × E`!
  have hd_fp : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      dL s p = ctx.SolL cf (coupL ctx.N pt.csm pt.cr pt.R dL dH) (fun _ => 0) (fun _ => 0) s p ∧
      dH s p = canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt
        (coupH ctx.N pt.csm pt.cr pt.R dL dH) s p := by
    have hcoup_sub : ∀ σ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
        coupL ctx.N pt.csm pt.cr pt.R vL vH σ q + (-1 : ℝ) * coupL ctx.N pt.csm pt.cr pt.R uL uH σ q =
          coupL ctx.N pt.csm pt.cr pt.R dL dH σ q ∧
        coupH ctx.N pt.csm pt.cr pt.R vL vH σ q + (-1 : ℝ) * coupH ctx.N pt.csm pt.cr pt.R uL uH σ q =
          coupH ctx.N pt.csm pt.cr pt.R dL dH σ q := fun σ hσ q hq => by
      obtain ⟨AL1, hAL1_nn, hAL1⟩ := earlySrc_hmLe_at ctx hcf hvL_s
      obtain ⟨AH1, hAH1_nn, hAH1⟩ := earlySrc_hmLe_at ctx hcf hvH_s
      obtain ⟨AL2, hAL2_nn, hAL2⟩ := earlySrc_hmLe_at ctx hcf huL_s
      obtain ⟨AH2, hAH2_nn, hAH2⟩ := earlySrc_hmLe_at ctx hcf huH_s
      have hlin := coupLH_linear hS.strip ctx.hN hm hε (hpt.csm_bd σ hσ) (hpt.cr_bd σ hσ) (hpt.R_lin σ hσ)
        (fun f A hf_p hf_c hf_h => hpt.R_bd σ hσ (m - 1) (Or.inl rfl) f A hf_p hf_c hf_h)
        hAL1_nn hAH1_nn hAL2_nn hAH2_nn
        ⟨hvL_s.per σ hσ, hvL_s.cont σ hσ, hAL1 σ hσ⟩ ⟨hvH_s.per σ hσ, hvH_s.cont σ hσ, hAH1 σ hσ⟩
        ⟨huL_s.per σ hσ, huL_s.cont σ hσ, hAL2 σ hσ⟩ ⟨huH_s.per σ hσ, huH_s.cont σ hσ, hAH2 σ hσ⟩
        (-1) hq
      have hL_eq : (fun τ a => vL τ a + -1 * uL τ a) = dL := funext fun _ => funext fun _ => by dsimp [dL]; ring
      have hH_eq : (fun τ a => vH τ a + -1 * uH τ a) = dH := funext fun _ => funext fun _ => by dsimp [dH]; ring
      rw [hL_eq, hH_eq] at hlin; exact ⟨hlin.1.symm, hlin.2.symm⟩
    have hFLv_s := earlySrc_add ctx hcf hFL_src hcLv
    have hFLu_s := earlySrc_add ctx hcf hFL_src hcLu
    have hFLv_l := earlyLow_add ctx hFL_src hcLv hFL_low hcLv_l
    have hFLu_l := earlyLow_add ctx hFL_src hcLu hFL_low hcLu_l
    have hFHv_s := earlySrc_add ctx hcf hFH_src hcHv
    have hFHu_s := earlySrc_add ctx hcf hFH_src hcHu
    intro s hs p hp
    constructor
    · dsimp only [dL, uL]; rw [hfpL s hs p hp, (hfp_u s hs p hp).1]
      have hlin := (ctx.hSolL_main cf hcf _ _ α β α β hFLv_s hFLu_s (fun σ hσ => ⟨hFLv_l σ hσ, hFLu_l σ hσ⟩)).1 (-1) s hs p hp
      have hα0 : (fun n => α n + -1 * α n) = fun _ => 0 := funext fun _ => by ring
      have hβ0 : (fun n => β n + -1 * β n) = fun _ => 0 := funext fun _ => by ring
      rw [hα0, hβ0] at hlin
      have hcongr := solL_congr_E ctx hcf (earlySrc_lin ctx hcf (-1) hFLv_s hFLu_s) hcdL
        (earlyLow_lin ctx (-1) hFLv_s hFLu_s hFLv_l hFLu_l) hcdL_l
        (fun σ hσ q hq => by linarith only [(hcoup_sub σ hσ q hq).1]) (fun _ => 0) (fun _ => 0) s hs p hp
      rw [hcongr] at hlin; linarith only [hlin]
    · dsimp only [dH, uH]; rw [hfpH s hs p hp, (hfp_u s hs p hp).2]
      have hlin := ep.hhigh_lin ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt _ _ (-1) hFHv_s hFHu_s s hs p
      have hcongr := canonHighSol_congr_E ctx hcf hpt (earlySrc_lin ctx hcf (-1) hFHv_s hFHu_s) hcdH
        (fun σ hσ q hq => by linarith only [(hcoup_sub σ hσ q hq).2]) s hs p hp
      rw [hcongr] at hlin; linarith only [hlin]
  -- Contraction iteration: `WHmLe (m - 1) dL (D₀ * ρ ^ n)` and `WHmLe (m - 1) dH (D₀ * ρ ^ n)`!
  obtain ⟨DLr, hDLr⟩ := hdL_s.bdd; obtain ⟨DHr, hDHr⟩ := hdH_s.bdd
  set D₀ : ℝ := max |DLr| |DHr|
  have hD₀ : 0 ≤ D₀ := (abs_nonneg DLr).trans (le_max_left _ _)
  have hQ_CmL : ctx.lv.Q ^ ep.Cm_L ≤ ctx.lv.Q ^ ep.C_0 :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [ep.hC0_eq]; exact le_max_left _ _)
  have hQ_CE : ctx.lv.Q ^ ep.C_E ≤ ctx.lv.Q ^ ep.C_0 :=
    Real.rpow_le_rpow_of_exponent_le hQ1 (by rw [ep.hC0_eq]; exact le_max_right _ _)
  have h0ran : HmLe ctx.N S.P 0 (ranP S ctx.lamf ctx.N ctx.Ap (fun _ => 0) (fun _ => 0)) 0 :=
    hmLeRaw_zero_of_eq_zero_E hlo (fun q _ => by unfold ranP; simp)
  have hLm := ctx.hSolL_main cf hcf _ _ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) hcdL hcdL (fun σ hσ => ⟨hcdL_l σ hσ, hcdL_l σ hσ⟩)
  have hHm := ep.hhigh_main ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt _ hcdH
  have hiter_bd : ∀ n : ℕ,
      WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) dL (D₀ * earlyRho ep ctx.lv ^ n) ∧
      WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) dH (D₀ * earlyRho ep ctx.lv ^ n) := fun n => by
    induction n with
    | zero =>
      rw [pow_zero, mul_one]
      exact ⟨fun s hs => hmLeRaw_mono_bound (mul_nonneg (abs_nonneg _) (hom_01 s hs).1)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hom_01 s hs).1)
          (hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hDLr s hs)),
        fun s hs => hmLeRaw_mono_bound (mul_nonneg (abs_nonneg _) (hom_01 s hs).1)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (hom_01 s hs).1)
          (hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hDHr s hs))⟩
    | succ n ih =>
      set D : ℝ := D₀ * earlyRho ep ctx.lv ^ n
      have hD : 0 ≤ D := mul_nonneg hD₀ (pow_nonneg hρ_nn n)
      obtain ⟨hL_c, hH_c⟩ := hcd_whm (m - 1) D D (Or.inl rfl) hD hD ih.1 ih.2
      have hA_c_nn : 0 ≤ ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D) := mul_nonneg (mul_nonneg ep.hCcoup_pos.le hε) (add_nonneg hD hD)
      have hL_next := (hLm.2.2.2.2.2.2 (m - 1) _ 0 (by omega) (by omega) hA_c_nn le_rfl hL_c h0ran).1
      have hH_next := hHm.2.2.2.2.2 (m - 1) _ (Or.inl rfl) hA_c_nn hH_c
      have hQ_rpow : ctx.lv.Q ^ ep.C_0 * ctx.lv.Q ^ (-ep.Pm) = ctx.lv.Q ^ (ep.C_0 - ep.Pm) := by
        rw [← Real.rpow_add hQpos, sub_eq_add_neg]
      have hle_L : ctx.lv.Q ^ ep.Cm_L * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D)) ≤ D₀ * earlyRho ep ctx.lv ^ (n + 1) := by
        calc ctx.lv.Q ^ ep.Cm_L * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D))
            ≤ ctx.lv.Q ^ ep.C_0 * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D)) := mul_le_mul_of_nonneg_right hQ_CmL hA_c_nn
          _ = 2 * ep.C_coup * (ctx.lv.Q ^ ep.C_0 * ctx.lv.Q ^ (-ep.Pm)) * D := by ring
          _ = D₀ * earlyRho ep ctx.lv ^ (n + 1) := by rw [hQ_rpow]; dsimp [D, earlyRho]; rw [pow_succ]; ring
      have hle_H : ctx.lv.Q ^ ep.C_E * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D)) ≤ D₀ * earlyRho ep ctx.lv ^ (n + 1) := by
        calc ctx.lv.Q ^ ep.C_E * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D))
            ≤ ctx.lv.Q ^ ep.C_0 * (ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (D + D)) := mul_le_mul_of_nonneg_right hQ_CE hA_c_nn
          _ = 2 * ep.C_coup * (ctx.lv.Q ^ ep.C_0 * ctx.lv.Q ^ (-ep.Pm)) * D := by ring
          _ = D₀ * earlyRho ep ctx.lv ^ (n + 1) := by rw [hQ_rpow]; dsimp [D, earlyRho]; rw [pow_succ]; ring
      constructor
      · intro s hs
        have h1 := hL_next s hs; rw [add_zero] at h1
        exact earlyHmLe_congr_E hS.strip (fun q hq => (hd_fp s hs q hq).1)
          (hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) hA_c_nn) (hom_01 s hs).1)
            (mul_le_mul_of_nonneg_right hle_L (hom_01 s hs).1) h1)
      · intro s hs
        exact earlyHmLe_congr_E hS.strip (fun q hq => (hd_fp s hs q hq).2)
          (hmLeRaw_mono_bound (mul_nonneg (mul_nonneg (Real.rpow_nonneg hQpos.le _) hA_c_nn) (hom_01 s hs).1)
            (mul_le_mul_of_nonneg_right hle_H (hom_01 s hs).1) (hH_next s hs))
  intro s hs p hp
  have hlim0 : Tendsto (fun n : ℕ => C0 * (D₀ * earlyRho ep ctx.lv ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul D₀).const_mul C0
  have hd_zero : ∀ {f : ℝ × ℝ → ℝ}, PerX ctx.N f → ContinuousOn f (univ ×ˢ S.P.E) →
      (∀ n : ℕ, HmLe ctx.N S.P (m - 1) f (D₀ * earlyRho ep ctx.lv ^ n * ctx.lv.omega ctx.lamf α₀ s)) → f p = 0 := fun {f} hfp hfc hfn => by
    have hbd : ∀ n : ℕ, |f p| ≤ C0 * (D₀ * earlyRho ep ctx.lv ^ n) := fun n =>
      hC0 ctx.hN (mul_nonneg hD₀ (pow_nonneg hρ_nn n)) hfp hfc
        (hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega)
          (hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hD₀ (pow_nonneg hρ_nn n)) (hom_01 s hs).1)
            (mul_le_of_le_one_right (mul_nonneg hD₀ (pow_nonneg hρ_nn n)) (hom_01 s hs).2) (hfn n))) p ⟨mem_univ _, hp⟩
    exact abs_nonpos_iff.1 (ge_of_tendsto hlim0 (Eventually.of_forall hbd))
  have hL0 := hd_zero (hdL_s.per s hs) (hdL_s.cont s hs) (fun n => (hiter_bd n).1 s hs)
  have hH0 := hd_zero (hdH_s.per s hs) (hdH_s.cont s hs) (fun n => (hiter_bd n).2 s hs)
  exact ⟨sub_eq_zero.1 hL0, sub_eq_zero.1 hH0⟩

/-- Pointwise low/high projection identity for the difference equation (`sqg.tex` l.2192). -/
private lemma earlySolCore_clause2_proj_eq (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt₁ pt₂ : RawEarlyPert}
    (hpt₁ : pt₁.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    (hpt₂ : pt₂.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F₁ F₂ ΔF uL₁ uH₁ uL₂ uH₂ : ℝ → ℝ × ℝ → ℝ}
    (hF₁ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₁)
    (hF₂ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₂)
    (hΔF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) ΔF)
    (huL₁ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL₁)
    (huH₁ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH₁)
    (huL₂ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL₂)
    (huH₂ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH₂)
    (hF1H_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun σ => projH ctx.N (F₁ σ)))
    (hF2H_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun σ => projH ctx.N (F₂ σ)))
    (hcH1 : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (coupH ctx.N pt₁.csm pt₁.cr pt₁.R uL₁ uH₁))
    (hcH2 : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (coupH ctx.N pt₂.csm pt₂.cr pt₂.R uL₂ uH₂))
    (htr_diff_src : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀)
      (fun σ a => ((pt₁.csm σ a + pt₁.cr σ a) - (pt₂.csm σ a + pt₂.cr σ a)) * dxRaw (uH₂ σ) a))
    (hΔeq : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      ΔF s p = (F₁ s p - F₂ s p) -
        ((pt₁.csm s p + pt₁.cr s p) - (pt₂.csm s p + pt₂.cr s p)) * dxRaw (fun a => uL₂ s a + uH₂ s a) p +
        (pt₁.R s (fun a => uL₂ s a + uH₂ s a) p - pt₂.R s (fun a => uL₂ s a + uH₂ s a) p)) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      ((projL ctx.N (F₁ s) p + coupL ctx.N pt₁.csm pt₁.cr pt₁.R uL₁ uH₁ s p) -
        (projL ctx.N (F₂ s) p + coupL ctx.N pt₂.csm pt₂.cr pt₂.R uL₂ uH₂ s p) =
        projL ctx.N (ΔF s) p + coupL ctx.N pt₁.csm pt₁.cr pt₁.R (fun σ a => uL₁ σ a - uL₂ σ a) (fun σ a => uH₁ σ a - uH₂ σ a) s p) ∧
      (projH ctx.N (fun a => ((projH ctx.N (F₁ s) a + coupH ctx.N pt₁.csm pt₁.cr pt₁.R uL₁ uH₁ s a) -
          (projH ctx.N (F₂ s) a + coupH ctx.N pt₂.csm pt₂.cr pt₂.R uL₂ uH₂ s a)) -
          ((pt₁.csm s a + pt₁.cr s a) - (pt₂.csm s a + pt₂.cr s a)) * dxRaw (uH₂ s) a) p =
        projH ctx.N (ΔF s) p + coupH ctx.N pt₁.csm pt₁.cr pt₁.R (fun σ a => uL₁ σ a - uL₂ σ a) (fun σ a => uH₁ σ a - uH₂ σ a) s p) := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  let wL : ℝ → ℝ × ℝ → ℝ := fun σ a => uL₁ σ a - uL₂ σ a
  let wH : ℝ → ℝ × ℝ → ℝ := fun σ a => uH₁ σ a - uH₂ σ a
  have hwL_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) wL :=
    earlySrc_sub ctx hcf huL₁ huL₂
  have hwH_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) wH :=
    earlySrc_sub ctx hcf huH₁ huH₂
  let F1H_tot : ℝ → ℝ × ℝ → ℝ := fun σ a => projH ctx.N (F₁ σ) a + coupH ctx.N pt₁.csm pt₁.cr pt₁.R uL₁ uH₁ σ a
  let F2H_tot : ℝ → ℝ × ℝ → ℝ := fun σ a => projH ctx.N (F₂ σ) a + coupH ctx.N pt₂.csm pt₂.cr pt₂.R uL₂ uH₂ σ a
  have hF1H_s' : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F1H_tot :=
    earlySrc_add ctx hcf hF1H_s hcH1
  have hF2H_s' : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F2H_tot :=
    earlySrc_add ctx hcf hF2H_s hcH2
  obtain ⟨C0, hC0_pos, hC0⟩ := abs_le_of_hmLeRaw_two hlo hlt
  obtain ⟨C1, hC1_pos, hC1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  obtain ⟨C_mul, hCmul_pos, hmul4⟩ := hmLeRaw_mul_hm hlo hlt (m := 4) (by omega)
  obtain ⟨_, hdx_add⟩ := dxRaw_abs_and_add_of_hm3 hS.strip ctx.hN hC1_pos hC1
  obtain ⟨_, htr4_1⟩ := earlySolCore_htr_hm4 hS.strip ctx.hN hm hε hpt₁ hC0_pos hC1_pos hCmul_pos hC0 hC1 hmul4
  obtain ⟨_, htr4_2⟩ := earlySolCore_htr_hm4 hS.strip ctx.hN hm hε hpt₂ hC0_pos hC1_pos hCmul_pos hC0 hC1 hmul4
  have hcongr_proj : ∀ (S_set : Set ℕ) (f g : ℝ × ℝ → ℝ) (q : ℝ × ℝ), (∀ x, f (x, q.2) = g (x, q.2)) →
      cylProj ctx.N S_set f q = cylProj ctx.N S_set g q := fun S_set f g q hfg => by
    have h0 : cylMode0 ctx.N f q.2 = cylMode0 ctx.N g q.2 := by unfold cylMode0; congr 1; exact intervalIntegral.integral_congr fun x _ => hfg x
    have hC : ∀ n, cylModeC ctx.N f n q.2 = cylModeC ctx.N g n q.2 := fun n => by unfold cylModeC; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [hfg x]
    have hS' : ∀ n, cylModeS ctx.N f n q.2 = cylModeS ctx.N g n q.2 := fun n => by unfold cylModeS; congr 1; exact intervalIntegral.integral_congr fun x _ => by rw [hfg x]
    unfold cylProj; refine tsum_congr fun n => ?_
    split_ifs with h1 h2
    · exact h0
    · rw [hC n, hS' n]
    · rfl
  intro s hs p hp
  have hdx_pt : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      dxRaw (fun a => uL₂ s a + uH₂ s a) q = dxRaw (uL₂ s) q + dxRaw (uH₂ s) q ∧
      dxRaw (wL s) q = dxRaw (uL₁ s) q - dxRaw (uL₂ s) q ∧
      dxRaw (wH s) q = dxRaw (uH₁ s) q - dxRaw (uH₂ s) q := fun q hq => by
    obtain ⟨AL1, hAL1, hL1⟩ := earlySrc_hmLe_at ctx hcf huL₁
    obtain ⟨AH1, hAH1, hH1⟩ := earlySrc_hmLe_at ctx hcf huH₁
    obtain ⟨AL2, hAL2, hL2⟩ := earlySrc_hmLe_at ctx hcf huL₂
    obtain ⟨AH2, hAH2, hH2⟩ := earlySrc_hmLe_at ctx hcf huH₂
    have hL1' := hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) (hL1 s hs)
    have hH1' := hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) (hH1 s hs)
    have hL2' := hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) (hL2 s hs)
    have hH2' := hmLeRaw_mono_order (m₁ := 3) (m₂ := m - 1) (by omega) (hH2 s hs)
    have hwL3 : HmLe ctx.N S.P 3 (wL s) (AL1 + AL2) := hmLeRaw_sub_exact hlo hAL1 hAL2 hL1' hL2'
    have hwH3 : HmLe ctx.N S.P 3 (wH s) (AH1 + AH2) := hmLeRaw_sub_exact hlo hAH1 hAH2 hH1' hH2'
    have ha1 := hdx_add hAL2 hAH2 (huL₂.per s hs) (huL₂.cont s hs) hL2' (huH₂.per s hs) (huH₂.cont s hs) hH2' hq
    have ha2 := hdx_add (add_nonneg hAL1 hAL2) hAL2 (hwL_s.per s hs) (hwL_s.cont s hs) hwL3 (huL₂.per s hs) (huL₂.cont s hs) hL2' hq
    have ha3 := hdx_add (add_nonneg hAH1 hAH2) hAH2 (hwH_s.per s hs) (hwH_s.cont s hs) hwH3 (huH₂.per s hs) (huH₂.cont s hs) hH2' hq
    rw [show (fun a => wL s a + uL₂ s a) = uL₁ s from funext fun _ => by dsimp [wL]; ring] at ha2
    rw [show (fun a => wH s a + uH₂ s a) = uH₁ s from funext fun _ => by dsimp [wH]; ring] at ha3
    exact ⟨ha1, by linarith only [ha2], by linarith only [ha3]⟩
  have hR1_sub : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
      pt₁.R s (fun a => wL s a + wH s a) q =
        pt₁.R s (fun a => uL₁ s a + uH₁ s a) q - pt₁.R s (fun a => uL₂ s a + uH₂ s a) q := fun q hq => by
    have hlin := hpt₁.R_lin s hs (fun a => uL₁ s a + uH₁ s a) (fun a => uL₂ s a + uH₂ s a) (-1) q hq
    rw [show (fun a => (uL₁ s a + uH₁ s a) + -1 * (uL₂ s a + uH₂ s a)) = fun a => wL s a + wH s a from
      funext fun _ => by dsimp [wL, wH]; ring] at hlin
    linarith only [hlin]
  let g1L : ℝ × ℝ → ℝ := fun a => -((pt₁.csm s a + pt₁.cr s a) * dxRaw (uL₁ s) a) -
    (pt₁.csm s a + pt₁.cr s a) * dxRaw (uH₁ s) a + pt₁.R s (fun b => uL₁ s b + uH₁ s b) a
  let g2L : ℝ × ℝ → ℝ := fun a => -((pt₂.csm s a + pt₂.cr s a) * dxRaw (uL₂ s) a) -
    (pt₂.csm s a + pt₂.cr s a) * dxRaw (uH₂ s) a + pt₂.R s (fun b => uL₂ s b + uH₂ s b) a
  let gwL : ℝ × ℝ → ℝ := fun a => -((pt₁.csm s a + pt₁.cr s a) * dxRaw (wL s) a) -
    (pt₁.csm s a + pt₁.cr s a) * dxRaw (wH s) a + pt₁.R s (fun b => wL s b + wH s b) a
  let g1H : ℝ × ℝ → ℝ := fun a => -((pt₁.csm s a + pt₁.cr s a) * dxRaw (uL₁ s) a) + pt₁.R s (fun b => uL₁ s b + uH₁ s b) a
  let g2H : ℝ × ℝ → ℝ := fun a => -((pt₂.csm s a + pt₂.cr s a) * dxRaw (uL₂ s) a) + pt₂.R s (fun b => uL₂ s b + uH₂ s b) a
  let gwH : ℝ × ℝ → ℝ := fun a => -((pt₁.csm s a + pt₁.cr s a) * dxRaw (wL s) a) + pt₁.R s (fun b => wL s b + wH s b) a
  have htr1 : ∀ {u : ℝ → ℝ × ℝ → ℝ}, Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) u →
      ∃ M ≥ 0, PerXRaw (↑ctx.N) (fun a => -((pt₁.csm s a + pt₁.cr s a) * dxRaw (u s) a)) ∧
        ContinuousOn (fun a => -((pt₁.csm s a + pt₁.cr s a) * dxRaw (u s) a)) (univ ×ˢ S.P.E) ∧
        HmLe ctx.N S.P 4 (fun a => -((pt₁.csm s a + pt₁.cr s a) * dxRaw (u s) a)) M := fun {u} hu => by
    obtain ⟨Au, hAu, hu_hm⟩ := earlySrc_hmLe_at ctx hcf hu
    have hres := htr4_1 s hs (u s) Au hAu (hu.per s hs) (hu.cont s hs) (hu_hm s hs)
    exact ⟨_, mul_nonneg (mul_nonneg (by positivity) hε) hAu, hres.1, hres.2.1, hres.2.2⟩
  have htr2 : ∀ {u : ℝ → ℝ × ℝ → ℝ}, Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) u →
      ∃ M ≥ 0, PerXRaw (↑ctx.N) (fun a => -((pt₂.csm s a + pt₂.cr s a) * dxRaw (u s) a)) ∧
        ContinuousOn (fun a => -((pt₂.csm s a + pt₂.cr s a) * dxRaw (u s) a)) (univ ×ˢ S.P.E) ∧
        HmLe ctx.N S.P 4 (fun a => -((pt₂.csm s a + pt₂.cr s a) * dxRaw (u s) a)) M := fun {u} hu => by
    obtain ⟨Au, hAu, hu_hm⟩ := earlySrc_hmLe_at ctx hcf hu
    have hres := htr4_2 s hs (u s) Au hAu (hu.per s hs) (hu.cont s hs) (hu_hm s hs)
    exact ⟨_, mul_nonneg (mul_nonneg (by positivity) hε) hAu, hres.1, hres.2.1, hres.2.2⟩
  have hsrc4 : ∀ {f : ℝ → ℝ × ℝ → ℝ}, Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f →
      ∃ A ≥ 0, PerXRaw (↑ctx.N) (f s) ∧ ContinuousOn (f s) (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 (f s) A := fun {f} hf => by
    obtain ⟨Af, hAf, hf_hm⟩ := earlySrc_hmLe_at ctx hcf hf
    exact ⟨Af, hAf, hf.per s hs, hf.cont s hs, hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) (hf_hm s hs)⟩
  have hadd4 : ∀ {f g : ℝ × ℝ → ℝ} (t : ℝ),
      (∃ A ≥ 0, PerXRaw (↑ctx.N) f ∧ ContinuousOn f (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 f A) →
      (∃ B ≥ 0, PerXRaw (↑ctx.N) g ∧ ContinuousOn g (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 g B) →
      ∃ M ≥ 0, PerXRaw (↑ctx.N) (fun a => f a + t * g a) ∧ ContinuousOn (fun a => f a + t * g a) (univ ×ˢ S.P.E) ∧
        HmLe ctx.N S.P 4 (fun a => f a + t * g a) M := fun t ⟨A, hA, hfp, hfc, hfh⟩ ⟨B, hB, hgp, hgc, hgh⟩ =>
    ⟨A + |t| * B, by positivity, fun a => by dsimp only; rw [hfp a, hgp a], hfc.add (continuousOn_const.mul hgc),
     hmLeRaw_add_exact hlo hA (mul_nonneg (abs_nonneg _) hB) hfh (hmLeRaw_smul t hB hgh)⟩
  have hR4 : ∀ (pt : RawEarlyPert) (uL uH : ℝ → ℝ × ℝ → ℝ),
      pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)) →
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL →
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH →
      ∃ M ≥ 0, PerXRaw (↑ctx.N) (pt.R s (fun a => uL s a + uH s a)) ∧
        ContinuousOn (pt.R s (fun a => uL s a + uH s a)) (univ ×ˢ S.P.E) ∧
        HmLe ctx.N S.P 4 (pt.R s (fun a => uL s a + uH s a)) M := fun pt uL uH hpt huL huH => by
    obtain ⟨AL, hAL, h1⟩ := earlySrc_hmLe_at ctx hcf huL
    obtain ⟨AH, hAH, h2⟩ := earlySrc_hmLe_at ctx hcf huH
    have hR := hpt.R_bd s hs (m - 1) (Or.inl rfl) (fun a => uL s a + uH s a) (AL + AH)
      (fun a => by change uL s _ + uH s _ = _; rw [huL.per s hs a, huH.per s hs a])
      ((huL.cont s hs).add (huH.cont s hs)) (hmLeRaw_add_exact hlo hAL hAH (h1 s hs) (h2 s hs))
    exact ⟨ctx.lv.Q ^ (-ep.Pm) * (AL + AH), by positivity, hR.1, hR.2.1, hmLeRaw_mono_order (m₁ := 4) (m₂ := m - 1) (by omega) hR.2.2⟩
  have hg1L_ok : ∃ M ≥ 0, PerXRaw (↑ctx.N) g1L ∧ ContinuousOn g1L (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 g1L M := by
    rcases hadd4 1 (hadd4 1 (htr1 huL₁) (htr1 huH₁)) (hR4 pt₁ uL₁ uH₁ hpt₁ huL₁ huH₁) with ⟨M, hM, hp1, hc1, hh1⟩
    have heq : (fun a => (-((pt₁.csm s a + pt₁.cr s a) * dxRaw (uL₁ s) a) + 1 * -((pt₁.csm s a + pt₁.cr s a) * dxRaw (uH₁ s) a)) +
        1 * pt₁.R s (fun b => uL₁ s b + uH₁ s b) a) = g1L := funext fun _ => by dsimp [g1L]; ring
    rw [heq] at hp1 hc1 hh1; exact ⟨M, hM, hp1, hc1, hh1⟩
  have hg2L_ok : ∃ M ≥ 0, PerXRaw (↑ctx.N) g2L ∧ ContinuousOn g2L (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 g2L M := by
    rcases hadd4 1 (hadd4 1 (htr2 huL₂) (htr2 huH₂)) (hR4 pt₂ uL₂ uH₂ hpt₂ huL₂ huH₂) with ⟨M, hM, hp1, hc1, hh1⟩
    have heq : (fun a => (-((pt₂.csm s a + pt₂.cr s a) * dxRaw (uL₂ s) a) + 1 * -((pt₂.csm s a + pt₂.cr s a) * dxRaw (uH₂ s) a)) +
        1 * pt₂.R s (fun b => uL₂ s b + uH₂ s b) a) = g2L := funext fun _ => by dsimp [g2L]; ring
    rw [heq] at hp1 hc1 hh1; exact ⟨M, hM, hp1, hc1, hh1⟩
  have hgwL_ok : ∃ M ≥ 0, PerXRaw (↑ctx.N) gwL ∧ ContinuousOn gwL (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 gwL M := by
    rcases hadd4 1 (hadd4 1 (htr1 hwL_s) (htr1 hwH_s)) (hR4 pt₁ wL wH hpt₁ hwL_s hwH_s) with ⟨M, hM, hp1, hc1, hh1⟩
    have heq : (fun a => (-((pt₁.csm s a + pt₁.cr s a) * dxRaw (wL s) a) + 1 * -((pt₁.csm s a + pt₁.cr s a) * dxRaw (wH s) a)) +
        1 * pt₁.R s (fun b => wL s b + wH s b) a) = gwL := funext fun _ => by dsimp [gwL]; ring
    rw [heq] at hp1 hc1 hh1; exact ⟨M, hM, hp1, hc1, hh1⟩
  have hg1H_ok : ∃ M ≥ 0, PerXRaw (↑ctx.N) g1H ∧ ContinuousOn g1H (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 g1H M := by
    rcases hadd4 1 (htr1 huL₁) (hR4 pt₁ uL₁ uH₁ hpt₁ huL₁ huH₁) with ⟨M, hM, hp1, hc1, hh1⟩
    have heq : (fun a => -((pt₁.csm s a + pt₁.cr s a) * dxRaw (uL₁ s) a) + 1 * pt₁.R s (fun b => uL₁ s b + uH₁ s b) a) = g1H :=
      funext fun _ => by dsimp [g1H]; ring
    rw [heq] at hp1 hc1 hh1; exact ⟨M, hM, hp1, hc1, hh1⟩
  have hg2H_ok : ∃ M ≥ 0, PerXRaw (↑ctx.N) g2H ∧ ContinuousOn g2H (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 g2H M := by
    rcases hadd4 1 (htr2 huL₂) (hR4 pt₂ uL₂ uH₂ hpt₂ huL₂ huH₂) with ⟨M, hM, hp1, hc1, hh1⟩
    have heq : (fun a => -((pt₂.csm s a + pt₂.cr s a) * dxRaw (uL₂ s) a) + 1 * pt₂.R s (fun b => uL₂ s b + uH₂ s b) a) = g2H :=
      funext fun _ => by dsimp [g2H]; ring
    rw [heq] at hp1 hc1 hh1; exact ⟨M, hM, hp1, hc1, hh1⟩
  have hgwH_ok : ∃ M ≥ 0, PerXRaw (↑ctx.N) gwH ∧ ContinuousOn gwH (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 gwH M := by
    rcases hadd4 1 (htr1 hwL_s) (hR4 pt₁ wL wH hpt₁ hwL_s hwH_s) with ⟨M, hM, hp1, hc1, hh1⟩
    have heq : (fun a => -((pt₁.csm s a + pt₁.cr s a) * dxRaw (wL s) a) + 1 * pt₁.R s (fun b => wL s b + wH s b) a) = gwH :=
      funext fun _ => by dsimp [gwH]; ring
    rw [heq] at hp1 hc1 hh1; exact ⟨M, hM, hp1, hc1, hh1⟩
  have hpl_lin : ∀ {f g : ℝ × ℝ → ℝ} (t : ℝ),
      (∃ A ≥ 0, PerXRaw (↑ctx.N) f ∧ ContinuousOn f (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 f A) →
      (∃ B ≥ 0, PerXRaw (↑ctx.N) g ∧ ContinuousOn g (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 g B) →
      projL ctx.N (fun a => f a + t * g a) p = projL ctx.N f p + t * projL ctx.N g p ∧
      projH ctx.N (fun a => f a + t * g a) p = projH ctx.N f p + t * projH ctx.N g p :=
    fun t ⟨A, hA, hfp, hfc, hfh⟩ ⟨B, hB, hgp, hgc, hgh⟩ =>
      projLH_linear hS.strip ctx.hN (by omega : 2 ≤ 4) hA hB hfp hfc hfh hgp hgc hgh t p ⟨mem_univ _, hp⟩
  have hprojH_idem : ∀ {f : ℝ × ℝ → ℝ},
      (∃ A ≥ 0, PerXRaw (↑ctx.N) f ∧ ContinuousOn f (univ ×ˢ S.P.E) ∧ HmLe ctx.N S.P 4 f A) →
      projH ctx.N (projH ctx.N f) p = projH ctx.N f p := fun ⟨A, hA, hfp, hfc, hfh⟩ => by
    have hpb := projLH_basic hlo hlt ctx.hN (by omega : 2 ≤ 4) hA hfp hfc hfh
    have hfi := projLH_freq_and_idem hS.strip ctx.hN (by omega : 2 ≤ 4) hA hfp hfc hfh
    exact ((projLH_freq_and_idem hS.strip ctx.hN (by omega : 2 ≤ 4) (by positivity)
      hpb.2.2.2.1 hpb.2.2.2.2.1 hpb.2.2.2.2.2.1).2.2.2 hfi.2.1 p ⟨mem_univ _, hp⟩).2
  constructor
  · have h1 := (hpl_lin 1 (hsrc4 hF₁) hg1L_ok).1
    have h2 := (hpl_lin 1 (hsrc4 hF₂) hg2L_ok).1
    have h3 := (hpl_lin (-1) (hadd4 1 (hsrc4 hF₁) hg1L_ok) (hadd4 1 (hsrc4 hF₂) hg2L_ok)).1
    have h4 := (hpl_lin 1 (hsrc4 hΔF) hgwL_ok).1
    have hcongr := hcongr_proj (lowSet ctx.N)
      (fun a => (F₁ s a + 1 * g1L a) + -1 * (F₂ s a + 1 * g2L a))
      (fun a => ΔF s a + 1 * gwL a) p fun x => by
        have hd := hdx_pt (x, p.2) hp; have hR := hR1_sub (x, p.2) hp; have hΔ := hΔeq s hs (x, p.2) hp
        dsimp only [g1L, g2L, gwL]
        rw [hΔ, hd.1, hd.2.1, hd.2.2, hR]; ring
    change (projL ctx.N (F₁ s) p + projL ctx.N g1L p) - (projL ctx.N (F₂ s) p + projL ctx.N g2L p) =
      projL ctx.N (ΔF s) p + projL ctx.N gwL p
    change projL ctx.N _ p = projL ctx.N _ p at hcongr
    linarith only [h1, h2, h3, h4, hcongr]
  · have hF1H_ok := hsrc4 hF1H_s'; have hF2H_ok := hsrc4 hF2H_s'; have htr_ok := hsrc4 htr_diff_src
    have hsplit1 := (hpl_lin (-1) (hadd4 (-1) hF1H_ok hF2H_ok) htr_ok).2
    have hsplit2 := (hpl_lin (-1) hF1H_ok hF2H_ok).2
    have hsplit3 := (hpl_lin 1 (hsrc4 hF1H_s) (hsrc4 hcH1)).2
    have hsplit4 := (hpl_lin 1 (hsrc4 hF2H_s) (hsrc4 hcH2)).2
    have hrew_Δ : (fun a => (F1H_tot s a - F2H_tot s a) -
          ((pt₁.csm s a + pt₁.cr s a) - (pt₂.csm s a + pt₂.cr s a)) * dxRaw (uH₂ s) a) =
        fun a => (F1H_tot s a + -1 * F2H_tot s a) +
          -1 * (((pt₁.csm s a + pt₁.cr s a) - (pt₂.csm s a + pt₂.cr s a)) * dxRaw (uH₂ s) a) :=
      funext fun _ => by ring
    have hrew_1 : (fun a => projH ctx.N (F₁ s) a + 1 * coupH ctx.N pt₁.csm pt₁.cr pt₁.R uL₁ uH₁ s a) = F1H_tot s :=
      funext fun _ => by dsimp [F1H_tot]; ring
    have hrew_2 : (fun a => projH ctx.N (F₂ s) a + 1 * coupH ctx.N pt₂.csm pt₂.cr pt₂.R uL₂ uH₂ s a) = F2H_tot s :=
      funext fun _ => by dsimp [F2H_tot]; ring
    rw [hrew_Δ, hsplit1, hsplit2]
    rw [hrew_1] at hsplit3; rw [hrew_2] at hsplit4
    have hi1 := hprojH_idem (hsrc4 hF₁); have hi2 := hprojH_idem hg1H_ok
    have hi3 := hprojH_idem (hsrc4 hF₂); have hi4 := hprojH_idem hg2H_ok
    have hc1 := (hpl_lin 1 (hsrc4 hF₁) hg1H_ok).2
    have hc2 := (hpl_lin 1 (hsrc4 hF₂) hg2H_ok).2
    have hc3 := (hpl_lin (-1) (hadd4 1 (hsrc4 hF₁) hg1H_ok) (hadd4 1 (hsrc4 hF₂) hg2H_ok)).2
    have hc4 := (hpl_lin (-1) (hadd4 (-1) (hadd4 1 (hsrc4 hF₁) hg1H_ok) (hadd4 1 (hsrc4 hF₂) hg2H_ok)) htr_ok).2
    have hc5 := (hpl_lin 1 (hsrc4 hΔF) hgwH_ok).2
    have hcongr := hcongr_proj (highSet ctx.N)
      (fun a => ((F₁ s a + 1 * g1H a) + -1 * (F₂ s a + 1 * g2H a)) +
        -1 * (((pt₁.csm s a + pt₁.cr s a) - (pt₂.csm s a + pt₂.cr s a)) * dxRaw (uH₂ s) a))
      (fun a => ΔF s a + 1 * gwH a) p fun x => by
        have hd := hdx_pt (x, p.2) hp; have hR := hR1_sub (x, p.2) hp; have hΔ := hΔeq s hs (x, p.2) hp
        dsimp only [g1H, g2H, gwH]
        rw [hΔ, hd.1, hd.2.1, hR]; ring
    change projH ctx.N _ p = projH ctx.N _ p at hcongr
    change _ = projH ctx.N (ΔF s) p + projH ctx.N gwH p
    change projH ctx.N (F1H_tot s) p = projH ctx.N (projH ctx.N (F₁ s)) p + 1 * projH ctx.N (projH ctx.N g1H) p at hsplit3
    change projH ctx.N (F2H_tot s) p = projH ctx.N (projH ctx.N (F₂ s)) p + 1 * projH ctx.N (projH ctx.N g2H) p at hsplit4
    linarith only [hsplit3, hsplit4, hi1, hi2, hi3, hi4, hc1, hc2, hc3, hc4, hc5, hcongr]

/-- **Clause (2) Difference Identity** (`sqg.tex` l.2192) at fixed `cf ∈ ctx.𝒦` for two admissible perturbations `pt₁, pt₂`. -/
lemma earlySolCore_clause2 (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt₁ pt₂ : RawEarlyPert}
    (hpt₁ : pt₁.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    (hpt₂ : pt₂.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    {F₁ F₂ ΔF : ℝ → ℝ × ℝ → ℝ} (α₁ β₁ α₂ β₂ : ℕ → ℝ)
    (hF₁ : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₁)
    (hF₂ : Src ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₂)
    (hΔF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) ΔF)
    (hΔeq : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      ΔF s p = (F₁ s p - F₂ s p) -
        ((pt₁.csm s p + pt₁.cr s p) - (pt₂.csm s p + pt₂.cr s p)) * dxRaw (earlySolCore ctx cf pt₂ F₂ α₂ β₂ s) p +
        (pt₁.R s (earlySolCore ctx cf pt₂ F₂ α₂ β₂ s) p - pt₂.R s (earlySolCore ctx cf pt₂ F₂ α₂ β₂ s) p)) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      earlySolCore ctx cf pt₁ F₁ α₁ β₁ s p - earlySolCore ctx cf pt₂ F₂ α₂ β₂ s p =
        earlySolCore ctx cf pt₁ ΔF (fun n => α₁ n - α₂ n) (fun n => β₁ n - β₂ n) s p := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hLpos : 0 < ctx.lv.L := by linarith [ep.hL0_ge2.trans ctx.hL]
  have hlamf_pos : 0 < ctx.lamf := by
    have hh := hc.2.2.1; unfold Level.h at hh
    exact (div_pos_iff_of_pos_right (by positivity : 0 < ctx.lv.L ^ (12 : ℕ))).1 hh
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hF₂_m1 : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₂ :=
    ⟨hF₂.per, hF₂.cont, hF₂.meas, let ⟨A, hA⟩ := hF₂.bdd; ⟨A, fun s hs => hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega) (hA s hs)⟩⟩
  have hcl1 := earlySolCore_clause1 ctx hcf hpt₁ hF₁ hF₁ α₁ β₁ α₁ β₁
  have hcl2 := earlySolCore_clause1 ctx hcf hpt₂ hF₂_m1 hF₂_m1 α₂ β₂ α₂ β₂
  have hfp1 := earlySolLH_fixed_point ctx hcf hpt₁ hF₁ α₁ β₁
  have hfp2 := earlySolLH_fixed_point ctx hcf hpt₂ hF₂_m1 α₂ β₂
  let uL₁ := earlySolL ctx cf pt₁ F₁ α₁ β₁; let uH₁ := earlySolH ctx cf pt₁ F₁ α₁ β₁
  let uL₂ := earlySolL ctx cf pt₂ F₂ α₂ β₂; let uH₂ := earlySolH ctx cf pt₂ F₂ α₂ β₂
  let wL : ℝ → ℝ × ℝ → ℝ := fun σ a => uL₁ σ a - uL₂ σ a
  let wH : ℝ → ℝ × ℝ → ℝ := fun σ a => uH₁ σ a - uH₂ σ a
  -- Upgrade `uL₂, uH₂` to `WHmLe m` using `F₂ ∈ Src m`!
  obtain ⟨A2f_r, hF2_wm⟩ := hF₂.bdd
  have hF2_wm' : WHmLe ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F₂ |A2f_r| :=
    fun s hs => hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hF2_wm s hs)
  obtain ⟨A2r, hA2r, _, hA2r_ran⟩ := ranP_hmLe0_unif hS ctx.hN hLpos hlamf_pos ctx.hAp
    (αn := fun _ => α₂) (βn := fun _ => β₂) (fun _ _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩)
  have hwhm2_m := earlySolCore_whm_and_align ctx hcf hpt₂ hF₂_m1 α₂ β₂ m |A2f_r| A2r (Or.inr rfl) (abs_nonneg _) hA2r hF2_wm' hA2r_ran
  set B2m : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * (ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * |A2f_r| + A2r))
  have hB2m : 0 ≤ B2m := mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity))
  have huL2_wm : WHmLe ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uL₂ B2m := hwhm2_m.1
  have huH2_wm : WHmLe ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) uH₂ B2m := hwhm2_m.2.1
  -- `Src (m - 1)`, `HmContOn`, `LowFreq`/`HighFreq` for `wL, wH`
  have hwL_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) wL :=
    earlySrc_sub ctx hcf hcl1.2.1 hcl2.2.1
  have hwH_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) wH :=
    earlySrc_sub ctx hcf hcl1.2.2.2.2.1 hcl2.2.2.2.2.1
  have hwL_c := earlyHmc_sub ctx hcl1.2.2.1 hcl2.2.2.1
  have hwH_c := earlyHmc_sub ctx hcl1.2.2.2.2.2.1 hcl2.2.2.2.2.2.1
  have hwL_l := earlyLow_sub ctx hcl1.2.1 hcl2.2.1 hcl1.2.2.2.1 hcl2.2.2.2.1
  have hwH_h := earlyHigh_sub ctx hcl1.2.2.2.2.1 hcl2.2.2.2.2.1 hcl1.2.2.2.2.2.2.1 hcl2.2.2.2.2.2.2.1
  -- Forcing `Src` bundles
  obtain ⟨hF1L_s, hF1L_l, hF1H_s, _, _⟩ := projLH_src_and_whm ctx hcf hF₁
  obtain ⟨hF2L_s, hF2L_l, hF2H_s, _, hF2_whm⟩ := projLH_src_and_whm ctx hcf hF₂_m1
  obtain ⟨hΔFL_s, hΔFL_l, hΔFH_s, _, _⟩ := projLH_src_and_whm ctx hcf hΔF
  obtain ⟨hcL1, hcL1_l, hcH1, _, _⟩ := coupLH_src_and_whm ctx hcf hpt₁ hcl1.2.1 hcl1.2.2.1 hcl1.2.2.2.1
    hcl1.2.2.2.2.1 hcl1.2.2.2.2.2.1 hcl1.2.2.2.2.2.2.1
  obtain ⟨hcL2, hcL2_l, hcH2, _, hc2_whm⟩ := coupLH_src_and_whm ctx hcf hpt₂ hcl2.2.1 hcl2.2.2.1 hcl2.2.2.2.1
    hcl2.2.2.2.2.1 hcl2.2.2.2.2.2.1 hcl2.2.2.2.2.2.2.1
  obtain ⟨hcLw, hcLw_l, hcHw, _, _⟩ := coupLH_src_and_whm ctx hcf hpt₁ hwL_s hwL_c hwL_l hwH_s hwH_c hwH_h
  -- Upgrade `projH F₂ + coupH₂ uL₂ uH₂` to `Src m`!
  have hF2H_sum_m : Src ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀)
      (fun σ a => projH ctx.N (F₂ σ) a + coupH ctx.N pt₂.csm pt₂.cr pt₂.R uL₂ uH₂ σ a) := by
    have h1 := (hF2_whm m |A2f_r| (Or.inr rfl) (abs_nonneg _) hF2_wm').2
    have h2 := (hc2_whm m B2m B2m (Or.inr rfl) hB2m hB2m huL2_wm huH2_wm).2
    refine ⟨fun s hs p => by rw [hF2H_s.per s hs p, hcH2.per s hs p],
      fun s hs => (hF2H_s.cont s hs).add (hcH2.cont s hs),
      fun p hp => (hF2H_s.meas p hp).add (hcH2.meas p hp),
      ⟨((m + 1 : ℕ) : ℝ) * |A2f_r| + ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (B2m + B2m), fun s hs => by
        have hadd := hmLeRaw_add_exact hlo (mul_nonneg (by positivity) (hom_01 s hs).1)
          (mul_nonneg (mul_nonneg (mul_nonneg ep.hCcoup_pos.le hε) (add_nonneg hB2m hB2m)) (hom_01 s hs).1) (h1 s hs) (h2 s hs)
        rwa [show ((m + 1 : ℕ) : ℝ) * |A2f_r| * ctx.lv.omega ctx.lamf α₀ s +
            ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (B2m + B2m) * ctx.lv.omega ctx.lamf α₀ s =
          (((m + 1 : ℕ) : ℝ) * |A2f_r| + ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (B2m + B2m)) * ctx.lv.omega ctx.lamf α₀ s by ring] at hadd⟩⟩
  -- Build `ΔF_H := (projH F₁ + coupH₁ uL₁ uH₁) - (projH F₂ + coupH₂ uL₂ uH₂) - ((c₁ - c₂) * dx uH₂)` in `Src (m - 1)`!
  obtain ⟨C1, hC1_pos, hC1⟩ := cyl_sobolev_Ck_embedding hlo hlt 1
  obtain ⟨hdx_diff_abs, _⟩ := dxRaw_abs_and_add_of_hm3 hS.strip ctx.hN hC1_pos hC1
  obtain ⟨C_hm, hChm_pos, hmul_m1⟩ := hmLeRaw_mul_hm hlo hlt (m := m - 1) (by omega)
  have htr_diff_src : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀)
      (fun σ a => ((pt₁.csm σ a + pt₁.cr σ a) - (pt₂.csm σ a + pt₂.cr σ a)) * dxRaw (uH₂ σ) a) := by
    have huE := uniqueDiffOn_univ_prod_E_early hS.strip
    have hdx_per : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), PerX ctx.N (dxRaw (uH₂ s)) := fun s hs p => by
      unfold dxRaw; dsimp only
      have h1 := deriv_comp_add_const (fun x => uH₂ s (x, p.2)) (2 * π * ↑ctx.N) p.1
      have hfn : (fun x => uH₂ s (x + 2 * π * ↑ctx.N, p.2)) = fun x => uH₂ s (x, p.2) := funext fun x => hcl2.2.2.2.2.1.per s hs (x, p.2)
      rw [hfn] at h1; exact h1.symm
    have hdx_cont : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ContinuousOn (dxRaw (uH₂ s)) (univ ×ˢ S.P.E) := fun s hs => by
      have hcd1 := (hC1 ctx.N (uH₂ s) (B2m * ctx.lv.omega ctx.lamf α₀ s) ctx.hN (mul_nonneg hB2m (hom_01 s hs).1)
        (hcl2.2.2.2.2.1.per s hs) (hcl2.2.2.2.2.1.cont s hs) (hmLeRaw_mono_order (m₁ := 3) (m₂ := m) (by omega) (huH2_wm s hs))).1
      have hfd_c : ContinuousOn (fun p => fderivWithin ℝ (uH₂ s) (univ ×ˢ S.P.E) p ((1 : ℝ), (0 : ℝ))) (univ ×ˢ S.P.E) :=
        (hcd1.continuousOn_fderivWithin huE (by simp)).clm_apply continuousOn_const
      refine hfd_c.congr fun p hp => ?_
      have hfd := (hcd1.differentiableOn (by simp) p hp).hasFDerivWithinAt
      have hline : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact ((hfd.comp_hasDerivWithinAt p.1 hline.hasDerivWithinAt
        (fun x _ => Set.mk_mem_prod (mem_univ x) hp.2)).hasDerivAt univ_mem).deriv
    have hdx_meas : ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
        AEStronglyMeasurable (fun σ => dxRaw (uH₂ σ) q) (volume.restrict (Icc cf.s0 (ctx.lv.se ctx.lamf))) := fun q hq => by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun j : ℕ => fun τ => (uH₂ τ (q.1 + ((j : ℝ) + 1)⁻¹, q.2) - uH₂ τ q) * ((j : ℝ) + 1))
        (fun j => ((hcl2.2.2.2.2.1.meas (q.1 + ((j : ℝ) + 1)⁻¹, q.2) hq).sub (hcl2.2.2.2.2.1.meas q hq)).mul aestronglyMeasurable_const) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
      have hda := (hdx_diff_abs (mul_nonneg hB2m (hom_01 τ hτ).1) (hcl2.2.2.2.2.1.per τ hτ) (hcl2.2.2.2.2.1.cont τ hτ)
        (hmLeRaw_mono_order (m₁ := 3) (m₂ := m) (by omega) (huH2_wm τ hτ)) hq).1
      have hsl := (hasDerivAt_iff_tendsto_slope_zero.1 hda.hasDerivAt).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
          (Eventually.of_forall fun j => Set.mem_compl_singleton_iff.2 (inv_ne_zero (by positivity))))
      exact hsl.congr fun j => by dsimp only [Function.comp_def, slope_def_field]; rw [inv_inv, smul_eq_mul, mul_comm]
    have hmul_one : ∀ (pt : RawEarlyPert), pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)) →
        ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf),
          HmLe ctx.N S.P (m - 1) (fun a => (pt.csm s a + pt.cr s a) * dxRaw (uH₂ s) a)
            ((((m - 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm) * ctx.lv.Q ^ (-ep.Pm) * B2m * ctx.lv.omega ctx.lamf α₀ s) := fun pt hpt s hs => by
      have hcd1 := (hC1 ctx.N (uH₂ s) (B2m * ctx.lv.omega ctx.lamf α₀ s) ctx.hN (mul_nonneg hB2m (hom_01 s hs).1)
        (hcl2.2.2.2.2.1.per s hs) (hcl2.2.2.2.2.1.cont s hs) (hmLeRaw_mono_order (m₁ := 3) (m₂ := m) (by omega) (huH2_wm s hs))).1
      have hdx_hm : HmLe ctx.N S.P (m - 1) (dxRaw (uH₂ s)) (B2m * ctx.lv.omega ctx.lamf α₀ s) :=
        hmLeRaw_dxRaw (Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one ctx.hN)) hlo hlt
          (hcl2.2.2.2.2.1.per s hs) hcd1 (by have h := huH2_wm s hs; rwa [show m - 1 + 1 = m by omega])
      have hmeas_eq : cylMeas (ctx.N : ℝ) S.P.lo S.P.hi = volume.restrict (Ioc (0 : ℝ) (2 * π * ctx.N) ×ˢ symE S.P.lo S.P.hi) := by
        rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
      have hdx_int : IntegrableOn (dxRaw (uH₂ s)) (Ioc (0 : ℝ) (2 * π * ctx.N) ×ˢ symE S.P.lo S.P.hi) volume := by
        show Integrable _ (volume.restrict _); rw [← hmeas_eq]; exact hdx_hm.1
      have h1 := hmLeRaw_mul_cm (Nat.one_le_cast.2 ctx.hN) hlo hlt hε (mul_nonneg hB2m (hom_01 s hs).1)
        (hpt.csm_bd s hs).1 ((hpt.csm_bd s hs).2.1.of_le (by exact_mod_cast (by omega : m - 1 ≤ m + 1)))
        (fun k hk q hq => (hpt.csm_bd s hs).2.2 k (by omega) q hq) hdx_int hdx_hm
      have h2 := hmul_m1 ctx.N ctx.hN (pt.cr s) (dxRaw (uH₂ s)) (ctx.lv.Q ^ (-ep.Pm)) (B2m * ctx.lv.omega ctx.lamf α₀ s)
        hε (mul_nonneg hB2m (hom_01 s hs).1) (hpt.cr_bd s hs).per (hpt.cr_bd s hs).c1.continuousOn
        (hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega) (hpt.cr_bd s hs).bound) (hdx_per s hs) (hdx_cont s hs) hdx_hm
      have h3 := hmLeRaw_add_exact hlo (mul_nonneg (mul_nonneg (by positivity) hε) (mul_nonneg hB2m (hom_01 s hs).1))
        (mul_nonneg (mul_nonneg hChm_pos.le hε) (mul_nonneg hB2m (hom_01 s hs).1)) h1 h2
      rw [show (fun q => pt.csm s q * dxRaw (uH₂ s) q + pt.cr s q * dxRaw (uH₂ s) q) =
            fun a => (pt.csm s a + pt.cr s a) * dxRaw (uH₂ s) a from funext fun _ => by ring,
          show ((m - 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) * ctx.lv.Q ^ (-ep.Pm) * (B2m * ctx.lv.omega ctx.lamf α₀ s) +
              C_hm * ctx.lv.Q ^ (-ep.Pm) * (B2m * ctx.lv.omega ctx.lamf α₀ s) =
            (((m - 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm) * ctx.lv.Q ^ (-ep.Pm) * B2m * ctx.lv.omega ctx.lamf α₀ s by ring] at h3
      exact h3
    refine ⟨fun s hs p => by
        rw [(hpt₁.csm_bd s hs).1 p, (hpt₁.cr_bd s hs).per p, (hpt₂.csm_bd s hs).1 p, (hpt₂.cr_bd s hs).per p, hdx_per s hs p],
      fun s hs => ((((hpt₁.csm_bd s hs).2.1.continuousOn).add (hpt₁.cr_bd s hs).c1.continuousOn).sub
        (((hpt₂.csm_bd s hs).2.1.continuousOn).add (hpt₂.cr_bd s hs).c1.continuousOn)).mul (hdx_cont s hs),
      fun q hq => ((((hpt₁.meas q hq).1.add (hpt₁.meas q hq).2.1).sub ((hpt₂.meas q hq).1.add (hpt₂.meas q hq).2.1)).mul (hdx_meas q hq)),
      ⟨2 * ((((m - 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm) * ctx.lv.Q ^ (-ep.Pm) * B2m), fun s hs => by
        have h1 := hmul_one pt₁ hpt₁ s hs; have h2 := hmul_one pt₂ hpt₂ s hs
        have h3 := hmLeRaw_sub_exact hlo (mul_nonneg (by positivity) (hom_01 s hs).1)
          (mul_nonneg (by positivity) (hom_01 s hs).1) h1 h2
        rw [show (fun q => (pt₁.csm s q + pt₁.cr s q) * dxRaw (uH₂ s) q - (pt₂.csm s q + pt₂.cr s q) * dxRaw (uH₂ s) q) =
              fun a => ((pt₁.csm s a + pt₁.cr s a) - (pt₂.csm s a + pt₂.cr s a)) * dxRaw (uH₂ s) a from funext fun _ => by ring,
            show (((m - 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm) * ctx.lv.Q ^ (-ep.Pm) * B2m * ctx.lv.omega ctx.lamf α₀ s +
                (((m - 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm) * ctx.lv.Q ^ (-ep.Pm) * B2m * ctx.lv.omega ctx.lamf α₀ s =
              2 * ((((m - 1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 1) + C_hm) * ctx.lv.Q ^ (-ep.Pm) * B2m) * ctx.lv.omega ctx.lamf α₀ s by ring] at h3
        exact h3⟩⟩
  let F1L_tot : ℝ → ℝ × ℝ → ℝ := fun σ a => projL ctx.N (F₁ σ) a + coupL ctx.N pt₁.csm pt₁.cr pt₁.R uL₁ uH₁ σ a
  let F2L_tot : ℝ → ℝ × ℝ → ℝ := fun σ a => projL ctx.N (F₂ σ) a + coupL ctx.N pt₂.csm pt₂.cr pt₂.R uL₂ uH₂ σ a
  let F1H_tot : ℝ → ℝ × ℝ → ℝ := fun σ a => projH ctx.N (F₁ σ) a + coupH ctx.N pt₁.csm pt₁.cr pt₁.R uL₁ uH₁ σ a
  let F2H_tot : ℝ → ℝ × ℝ → ℝ := fun σ a => projH ctx.N (F₂ σ) a + coupH ctx.N pt₂.csm pt₂.cr pt₂.R uL₂ uH₂ σ a
  let ΔF_H : ℝ → ℝ × ℝ → ℝ := fun σ a => (F1H_tot σ a - F2H_tot σ a) -
    ((pt₁.csm σ a + pt₁.cr σ a) - (pt₂.csm σ a + pt₂.cr σ a)) * dxRaw (uH₂ σ) a
  have hF1L_s' : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F1L_tot :=
    earlySrc_add ctx hcf hF1L_s hcL1
  have hF2L_s' : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F2L_tot :=
    earlySrc_add ctx hcf hF2L_s hcL2
  have hF1L_l' : ∀ σ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (F1L_tot σ) :=
    earlyLow_add ctx hF1L_s hcL1 hF1L_l hcL1_l
  have hF2L_l' : ∀ σ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), LowFreq ctx.N S.P (F2L_tot σ) :=
    earlyLow_add ctx hF2L_s hcL2 hF2L_l hcL2_l
  have hF1H_s' : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F1H_tot :=
    earlySrc_add ctx hcf hF1H_s hcH1
  have hF2H_s' : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F2H_tot :=
    earlySrc_add ctx hcf hF2H_s hcH2
  have hΔFH_tot_s : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) ΔF_H :=
    earlySrc_sub ctx hcf (earlySrc_sub ctx hcf hF1H_s' hF2H_s') htr_diff_src
  have hproj_add_eq := earlySolCore_clause2_proj_eq ctx hcf hpt₁ hpt₂ hF₁ hF₂_m1 hΔF
    hcl1.2.1 hcl1.2.2.2.2.1 hcl2.2.1 hcl2.2.2.2.2.1 hF1H_s hF2H_s hcH1 hcH2 htr_diff_src hΔeq
  -- Verify `(wL, wH)` satisfies the fixed-point equations for `(pt₁, ΔF, α₁ - α₂, β₁ - β₂)` on `Icc × E`!
  have hw_fpL : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      wL s p = ctx.SolL cf (fun σ a => projL ctx.N (ΔF σ) a + coupL ctx.N pt₁.csm pt₁.cr pt₁.R wL wH σ a)
        (fun n => α₁ n - α₂ n) (fun n => β₁ n - β₂ n) s p := fun s hs p hp => by
    dsimp only [wL, uL₁, uL₂]; rw [(hfp1 s hs p hp).1, (hfp2 s hs p hp).1]
    have hlin := (ctx.hSolL_main cf hcf _ _ α₁ β₁ α₂ β₂ hF1L_s' hF2L_s' (fun σ hσ => ⟨hF1L_l' σ hσ, hF2L_l' σ hσ⟩)).1 (-1) s hs p hp
    have hα_eq : (fun n => α₁ n + -1 * α₂ n) = fun n => α₁ n - α₂ n := funext fun _ => by ring
    have hβ_eq : (fun n => β₁ n + -1 * β₂ n) = fun n => β₁ n - β₂ n := funext fun _ => by ring
    rw [hα_eq, hβ_eq] at hlin
    have hΔL_s := earlySrc_add ctx hcf hΔFL_s hcLw
    have hΔL_l := earlyLow_add ctx hΔFL_s hcLw hΔFL_l hcLw_l
    have hcongr := solL_congr_E ctx hcf (earlySrc_lin ctx hcf (-1) hF1L_s' hF2L_s') hΔL_s
      (earlyLow_lin ctx (-1) hF1L_s' hF2L_s' hF1L_l' hF2L_l') hΔL_l
      (fun σ hσ q hq => by linarith only [(hproj_add_eq σ hσ q hq).1])
      (fun n => α₁ n - α₂ n) (fun n => β₁ n - β₂ n) s hs p hp
    rw [hcongr] at hlin; linarith only [hlin]
  have hw_fpH : ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      wH s p = canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt₁
        (fun σ a => projH ctx.N (ΔF σ) a + coupH ctx.N pt₁.csm pt₁.cr pt₁.R wL wH σ a) s p := fun s hs p hp => by
    have hsub := ep.hhigh_sub ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt₁ pt₂ ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt₁ hpt₂
      F1H_tot F2H_tot ΔF_H hF1H_s' hF2H_sum_m hΔFH_tot_s (fun σ hσ q hq => by
        have hdx_eq : dxRaw (canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt₂ F2H_tot σ) q = dxRaw (uH₂ σ) q := by
          unfold dxRaw; congr 1; exact funext fun x => ((hfp2 σ hσ (x, q.2) hq).2).symm
        dsimp only [ΔF_H]; rw [hdx_eq]) s hs p hp
    have hprojH_eq := congr_fun (congr_fun (ep.hhigh_projH ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt₁ ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt₁ ΔF_H hΔFH_tot_s) s) p
    have hΔH_proj_s := (projLH_src_and_whm ctx hcf hΔFH_tot_s).2.2.1
    have hΔH_rhs_s := earlySrc_add ctx hcf hΔFH_s hcHw
    have hcongr := canonHighSol_congr_E ctx hcf hpt₁ hΔH_proj_s hΔH_rhs_s (fun σ hσ q hq => (hproj_add_eq σ hσ q hq).2) s hs p hp
    dsimp only [wH, uH₁, uH₂]; rw [(hfp1 s hs p hp).2, (hfp2 s hs p hp).2]
    exact hsub.trans (hprojH_eq.symm.trans hcongr)
  -- Uniqueness immediately gives `wL = earlySolL pt₁ ΔF (α₁ - α₂) (β₁ - β₂)` and `wH = earlySolH pt₁ ΔF (α₁ - α₂) (β₁ - β₂)`!
  have huniq := earlySolLH_unique_fixed_point ctx hcf hpt₁ hΔF (fun n => α₁ n - α₂ n) (fun n => β₁ n - β₂ n)
    hwL_s hwL_c hwL_l hwH_s hwH_c hwH_h hw_fpL hw_fpH
  intro s hs p hp
  have h1 := (huniq s hs p hp).1; have h2 := (huniq s hs p hp).2
  dsimp only [earlySolCore, wL, wH] at h1 h2 ⊢
  linarith only [h1, h2]

/-! ### Section 5: Clause (3) Reflection Covariance -/

/-- Termwise reflection covariance of every Neumann iterate `(uL k, uH k)`. -/
private lemma earlyIter_refl (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    (hsymm : RawEarlyPert.ReflSymm ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) pt)
    {F : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (α β : ℕ → ℝ) :
    ∀ k : ℕ, ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      reflFnRaw ((earlyIter ctx cf pt F α β k).1 s) p =
        (earlyIter ctx cf pt (fun σ => reflFnRaw (F σ)) α (fun n => -β n) k).1 s p ∧
      reflFnRaw ((earlyIter ctx cf pt F α β k).2 s) p =
        (earlyIter ctx cf pt (fun σ => reflFnRaw (F σ)) α (fun n => -β n) k).2 s p := by
  have hlo := hS.strip.lo_pos; have hlt := hS.strip.lo_lt_hi
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hSrc_refl : ∀ {f : ℝ → ℝ × ℝ → ℝ},
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) f →
      Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (fun σ => reflFnRaw (f σ)) := by
    intro f hf; obtain ⟨A, hA⟩ := hf.bdd
    refine ⟨fun s hs => (reflFnRaw_basic hlo hlt ctx.hN (mul_nonneg (abs_nonneg A) (hom_01 s hs).1)
        (hf.per s hs) (hf.cont s hs) (hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hA s hs))).1,
      fun s hs => (reflFnRaw_basic hlo hlt ctx.hN (mul_nonneg (abs_nonneg A) (hom_01 s hs).1)
        (hf.per s hs) (hf.cont s hs) (hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hA s hs))).2.1,
      fun p hp => (hf.meas (-p) (by unfold Profile.E at hp ⊢; simpa [abs_neg] using hp)).neg,
      ⟨|A|, fun s hs => (reflFnRaw_basic hlo hlt ctx.hN (mul_nonneg (abs_nonneg A) (hom_01 s hs).1)
        (hf.per s hs) (hf.cont s hs) (hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hA s hs))).2.2⟩⟩
  have hFr := hSrc_refl hF
  have hpr := earlyIter_props ctx hcf hpt hF α β
  have hpr_r := earlyIter_props ctx hcf hpt hFr α (fun n => -β n)
  intro k
  induction k with
  | zero =>
    obtain ⟨hFL, hFL_l, hFH, _, _⟩ := projLH_src_and_whm ctx hcf hF
    obtain ⟨hFrL, hFrL_l, hFrH, _, _⟩ := projLH_src_and_whm ctx hcf hFr
    intro s hs p hp
    constructor
    · change reflFnRaw (ctx.SolL cf (fun σ => projL ctx.N (F σ)) α β s) p =
        ctx.SolL cf (fun σ => projL ctx.N (reflFnRaw (F σ))) α (fun n => -β n) s p
      rw [ctx.hSolL_refl]
      exact solL_congr_E ctx hcf (hSrc_refl hFL) hFrL (fun σ hσ => lowFreq_reflFnRaw ctx.hN (hFL.per σ hσ) (hFL_l σ hσ))
        hFrL_l (fun σ hσ q _ => (projLH_reflFnRaw ctx.hN (hF.per σ hσ) q).1.symm) α (fun n => -β n) s hs p hp
    · change reflFnRaw (canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt (fun σ => projH ctx.N (F σ)) s) p =
        canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt (fun σ => projH ctx.N (reflFnRaw (F σ))) s p
      rw [← ep.hhigh_refl ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt hsymm.1 _ hFH s hs p]
      exact canonHighSol_congr_E ctx hcf hpt (hSrc_refl hFH) hFrH
        (fun σ hσ q _ => (projLH_reflFnRaw ctx.hN (hF.per σ hσ) q).2.symm) s hs p hp
  | succ k ih =>
    let uL := (earlyIter ctx cf pt F α β k).1; let uH := (earlyIter ctx cf pt F α β k).2
    let uLr := (earlyIter ctx cf pt (fun σ => reflFnRaw (F σ)) α (fun n => -β n) k).1
    let uHr := (earlyIter ctx cf pt (fun σ => reflFnRaw (F σ)) α (fun n => -β n) k).2
    obtain ⟨hcL, hcL_l, hcH, _, _⟩ := coupLH_src_and_whm ctx hcf hpt (hpr k).1 (hpr k).2.1 (hpr k).2.2.1
      (hpr k).2.2.2.1 (hpr k).2.2.2.2.1 (hpr k).2.2.2.2.2.1
    obtain ⟨hcLr, hcLr_l, hcHr, _, _⟩ := coupLH_src_and_whm ctx hcf hpt (hpr_r k).1 (hpr_r k).2.1 (hpr_r k).2.2.1
      (hpr_r k).2.2.2.1 (hpr_r k).2.2.2.2.1 (hpr_r k).2.2.2.2.2.1
    have hcoup_eq : ∀ σ ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ q : ℝ × ℝ, q.2 ∈ S.P.E →
        reflFnRaw (coupL ctx.N pt.csm pt.cr pt.R uL uH σ) q = coupL ctx.N pt.csm pt.cr pt.R uLr uHr σ q ∧
        reflFnRaw (coupH ctx.N pt.csm pt.cr pt.R uL uH σ) q = coupH ctx.N pt.csm pt.cr pt.R uLr uHr σ q := fun σ hσ q hq => by
      obtain ⟨AL, hAL⟩ := (hpr k).1.bdd; obtain ⟨AH, hAH⟩ := (hpr k).2.2.2.1.bdd
      have hL_hm : HmLe ctx.N S.P (m - 1) (uL σ) |AL| :=
        hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 σ hσ).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 σ hσ).2) (hAL σ hσ)
      have hH_hm : HmLe ctx.N S.P (m - 1) (uH σ) |AH| :=
        hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 σ hσ).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hom_01 σ hσ).2) (hAH σ hσ)
      have hdx_per : ∀ (u : ℝ × ℝ → ℝ), PerX ctx.N u → PerX ctx.N (dxRaw u) := fun u hu a => by
        unfold dxRaw; dsimp only
        have h1 := deriv_comp_add_const (fun x => u (x, a.2)) (2 * π * ↑ctx.N) a.1
        have hfn : (fun x => u (x + 2 * π * ↑ctx.N, a.2)) = fun x => u (x, a.2) := funext fun x => hu (x, a.2)
        rw [hfn] at h1; exact h1.symm
      have hR_per := (hpt.R_bd σ hσ (m - 1) (Or.inl rfl) (fun a => uL σ a + uH σ a) (|AL| + |AH|)
        (fun a => by dsimp only [uL, uH]; rw [(hpr k).1.per σ hσ a, (hpr k).2.2.2.1.per σ hσ a])
        (((hpr k).1.cont σ hσ).add ((hpr k).2.2.2.1.cont σ hσ)) (hmLeRaw_add_exact hlo (abs_nonneg _) (abs_nonneg _) hL_hm hH_hm)).1
      have hrawL_per : PerX ctx.N (fun a => -((pt.csm σ a + pt.cr σ a) * dxRaw (uL σ) a) -
          (pt.csm σ a + pt.cr σ a) * dxRaw (uH σ) a + pt.R σ (fun b => uL σ b + uH σ b) a) := fun a => by
        dsimp only; rw [(hpt.csm_bd σ hσ).1 a, (hpt.cr_bd σ hσ).per a, hdx_per _ ((hpr k).1.per σ hσ) a,
          hdx_per _ ((hpr k).2.2.2.1.per σ hσ) a, hR_per a]
      have hrawH_per : PerX ctx.N (fun a => -((pt.csm σ a + pt.cr σ a) * dxRaw (uL σ) a) +
          pt.R σ (fun b => uL σ b + uH σ b) a) := fun a => by
        dsimp only; rw [(hpt.csm_bd σ hσ).1 a, (hpt.cr_bd σ hσ).per a, hdx_per _ ((hpr k).1.per σ hσ) a, hR_per a]
      have hrf := coupLH_reflFnRaw hS.strip ctx.hN hm (hsymm.1 σ hσ) (hsymm.2 σ hσ) (abs_nonneg AL) (abs_nonneg AH)
        ⟨(hpr k).1.per σ hσ, (hpr k).1.cont σ hσ, hL_hm⟩ ⟨(hpr k).2.2.2.1.per σ hσ, (hpr k).2.2.2.1.cont σ hσ, hH_hm⟩
        hrawL_per hrawH_per hq
      have hcongr := coupLH_congr_E ctx hcf hpt (hSrc_refl (hpr k).1) (hSrc_refl (hpr k).2.2.2.1) (hpr_r k).1 (hpr_r k).2.2.2.1
        hσ (fun a ha => (ih σ hσ a ha).1) (fun a ha => (ih σ hσ a ha).2) q hq
      exact ⟨hrf.1.symm.trans hcongr.1, hrf.2.symm.trans hcongr.2⟩
    intro s hs p hp
    constructor
    · change reflFnRaw (ctx.SolL cf (coupL ctx.N pt.csm pt.cr pt.R uL uH) (fun _ => 0) (fun _ => 0) s) p =
        ctx.SolL cf (coupL ctx.N pt.csm pt.cr pt.R uLr uHr) (fun _ => 0) (fun _ => 0) s p
      rw [ctx.hSolL_refl]
      have hneg0 : (fun _ : ℕ => -(0 : ℝ)) = fun _ => 0 := funext fun _ => neg_zero
      rw [hneg0]
      exact solL_congr_E ctx hcf (hSrc_refl hcL) hcLr (fun σ hσ => lowFreq_reflFnRaw ctx.hN (hcL.per σ hσ) (hcL_l σ hσ))
        hcLr_l (fun σ hσ q hq => (hcoup_eq σ hσ q hq).1) (fun _ => 0) (fun _ => 0) s hs p hp
    · change reflFnRaw (canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt (coupH ctx.N pt.csm pt.cr pt.R uL uH) s) p =
        canonHighSol ϱ hS ctx.hN hm (ctx.lv.se ctx.lamf) (ctx.lv.Q ^ (-ep.Pm)) cf pt (coupH ctx.N pt.csm pt.cr pt.R uLr uHr) s p
      rw [← ep.hhigh_refl ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN cf pt ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf) hpt hsymm.1 _ hcH s hs p]
      exact canonHighSol_congr_E ctx hcf hpt (hSrc_refl hcH) hcHr (fun σ hσ q hq => (hcoup_eq σ hσ q hq).2) s hs p hp

/-- **Clause (3) Reflection Covariance** for `earlySolCore`. -/
lemma earlySolCore_clause3 (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cf : Coeffs} (hcf : cf ∈ ctx.𝒦) {pt : RawEarlyPert}
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    (hsymm : RawEarlyPert.ReflSymm ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) pt)
    {F : ℝ → ℝ × ℝ → ℝ}
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (α β : ℕ → ℝ) :
    ∀ s ∈ Icc cf.s0 (ctx.lv.se ctx.lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      reflFnRaw (earlySolCore ctx cf pt F α β s) p =
        earlySolCore ctx cf pt (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s p := by
  have hir := earlyIter_refl ctx hcf hpt hsymm hF α β
  intro s hs p hp
  have h1 : reflFnRaw (earlySolL ctx cf pt F α β s) p = earlySolL ctx cf pt (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s p := by
    unfold reflFnRaw earlySolL; rw [← tsum_neg]
    exact tsum_congr fun k => (hir k s hs p hp).1
  have h2 : reflFnRaw (earlySolH ctx cf pt F α β s) p = earlySolH ctx cf pt (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s p := by
    unfold reflFnRaw earlySolH; rw [← tsum_neg]
    exact tsum_congr fun k => (hir k s hs p hp).2
  unfold earlySolCore reflFnRaw at h1 h2 ⊢
  linarith only [h1, h2]

/-! ### Section 6: Clause (4) Sequential Continuity & Main Export `earlyall_family_core` -/

/-- Termwise sequential continuity of every Neumann iterate `(uL k, uH k)` in `UnifHmTendsto (m - 1)`. -/
private lemma earlyIter_tendsto (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cn : ℕ → Coeffs} {cf : Coeffs} {ptn : ℕ → RawEarlyPert} {pt : RawEarlyPert}
    {Fn : ℕ → ℝ → ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ}
    {αn βn : ℕ → ℕ → ℝ} {α β : ℕ → ℝ} {A : ℝ}
    (hcn : ∀ n, cn n ∈ ctx.𝒦) (hcf : cf ∈ ctx.𝒦) (hct : Coeffs.Tendsto (ctx.lv.se ctx.lamf) cn cf)
    (hptn : ∀ n, (ptn n).OK ctx.N S.P m (Icc (cn n).s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    (hptt : RawEarlyPert.Tendsto ctx.N S.P m (ctx.lv.se ctx.lamf) (fun n => (cn n).s0) cf.s0 ptn pt)
    (hFn : ∀ n, Src ctx.N S.P (m - 1) (Icc (cn n).s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (Fn n) ∧
      WHmLe ctx.N S.P m (Icc (cn n).s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (Fn n) A)
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (hFA : WHmLe ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A)
    (hFt : UnifHmTendsto ctx.N S.P (m - 1) (fun n τ => Fn n (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ))
      (fun τ => F (timeI cf.s0 (ctx.lv.se ctx.lamf) τ)))
    (hαβ : ∀ k ∈ ctx.Ap, Tendsto (fun n => αn n k) atTop (𝓝 (α k)) ∧ Tendsto (fun n => βn n k) atTop (𝓝 (β k))) :
    ∀ k : ℕ,
      UnifHmTendsto ctx.N S.P (m - 1)
        (fun n τ => (earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).1 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ))
        (fun τ => (earlyIter ctx cf pt F α β k).1 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ)) ∧
      UnifHmTendsto ctx.N S.P (m - 1)
        (fun n τ => (earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).2 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ))
        (fun τ => (earlyIter ctx cf pt F α β k).2 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ)) := by
  have hlo := hS.strip.lo_pos
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hcn_c : ∀ n, _ := fun n => ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv (cn n) ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 (cn n) (hcn n))
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hLpos : 0 < ctx.lv.L := by linarith [ep.hL0_ge2.trans ctx.hL]
  have hlamf_pos : 0 < ctx.lamf := by
    have hh := hc.2.2.1; unfold Level.h at hh
    exact (div_pos_iff_of_pos_right (by positivity : 0 < ctx.lv.L ^ (12 : ℕ))).1 hh
  have hs0_le : cf.s0 ≤ ctx.lv.se ctx.lamf := hc.2.2.2.1.le
  have hs0n_le : ∀ n, (cn n).s0 ≤ ctx.lv.se ctx.lamf := fun n => (hcn_c n).2.2.2.1.le
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hom_01n : ∀ n, ∀ s ∈ Icc (cn n).s0 (ctx.lv.se ctx.lamf), 0 ≤ ctx.lv.omega ctx.lamf α₀ s ∧ ctx.lv.omega ctx.lamf α₀ s ≤ 1 :=
    fun n => (hcn_c n).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hε : 0 ≤ ctx.lv.Q ^ (-ep.Pm) := Real.rpow_nonneg hQpos.le _
  have hρ_nn : 0 ≤ earlyRho ep ctx.lv := mul_nonneg (mul_nonneg (by norm_num) ep.hCcoup_pos.le) (Real.rpow_nonneg hQpos.le _)
  -- Replace `A` with `A₁ := |A| ≥ 0`!
  set A₁ : ℝ := |A|
  have hA₁ : 0 ≤ A₁ := abs_nonneg A
  have hFn_A1 : ∀ n, WHmLe ctx.N S.P m (Icc (cn n).s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (Fn n) A₁ := fun n s hs =>
    hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01n n s hs).1]) ((hFn n).2 s hs)
  have hF_A1 : WHmLe ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A₁ := fun s hs =>
    hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hFA s hs)
  obtain ⟨A₂, hA₂, hA2n, hA2⟩ := ranP_hmLe0_unif hS ctx.hN hLpos hlamf_pos ctx.hAp hαβ
  set B₀ : ℝ := ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)
  have hprn := fun n => earlyIter_props ctx (hcn n) (hptn n) (hFn n).1 (αn n) (βn n)
  have hpr := earlyIter_props ctx hcf hpt hF α β
  have hSrc_mono : ∀ {I : Set ℝ} {f : ℝ → ℝ × ℝ → ℝ}, Src ctx.N S.P (m - 1) I (ctx.lv.omega ctx.lamf α₀) f →
      Src ctx.N S.P 2 I (ctx.lv.omega ctx.lamf α₀) f := fun hf =>
    ⟨hf.per, hf.cont, hf.meas, let ⟨B, hB⟩ := hf.bdd; ⟨B, fun s hs => hmLeRaw_mono_order (m₁ := 2) (m₂ := m - 1) (by omega) (hB s hs)⟩⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨hFL, hFL_l, hFH, _, hFLH_w⟩ := projLH_src_and_whm ctx hcf hF
    have hFnLH := fun n => projLH_src_and_whm ctx (hcn n) (hFn n).1
    have hpt_proj := projLH_unifHmTendsto hS.strip ctx.hN (by omega : 2 ≤ m - 1) hA₁
      (fun n τ hτ => by
        have hs := timeI_mem_Icc_early (hs0n_le n) hτ
        exact ⟨(hFn n).1.per _ hs, (hFn n).1.cont _ hs, hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega)
          (hmLeRaw_mono_bound (mul_nonneg hA₁ (hom_01n n _ hs).1) (mul_le_of_le_one_right hA₁ (hom_01n n _ hs).2) (hFn_A1 n _ hs))⟩)
      (fun τ hτ => by
        have hs := timeI_mem_Icc_early hs0_le hτ
        exact ⟨hF.per _ hs, hF.cont _ hs, hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega)
          (hmLeRaw_mono_bound (mul_nonneg hA₁ (hom_01 _ hs).1) (mul_le_of_le_one_right hA₁ (hom_01 _ hs).2) (hF_A1 _ hs))⟩) hFt
    constructor
    · exact ctx.hSolL_tend cn cf (fun n σ => projL ctx.N (Fn n σ)) (fun σ => projL ctx.N (F σ)) αn βn α β m
        (((m + 1 : ℕ) : ℝ) * A₁) hcn hcf hct (by omega) le_rfl (by positivity)
        (fun n => ⟨hSrc_mono (hFnLH n).1, (hFnLH n).2.1, ((hFnLH n).2.2.2.2 m A₁ (Or.inr rfl) hA₁ (hFn_A1 n)).1⟩)
        (hSrc_mono hFL) hFL_l hpt_proj.1 hαβ
    · exact ep.hhigh_tend ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN ctx.hL ctx.hlv ctx.hT
        cn cf ptn pt (fun n σ => projH ctx.N (Fn n σ)) (fun σ => projH ctx.N (F σ)) (((m + 1 : ℕ) : ℝ) * A₁)
        (fun n => ctx.h𝒦 (cn n) (hcn n)) (ctx.h𝒦 cf hcf) hct hptn hpt hptt (by positivity)
        (fun n => ⟨(hFnLH n).2.2.1, fun s hs => hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega)
          (hmLeRaw_mono_bound (mul_nonneg (by positivity) (hom_01n n s hs).1) (mul_le_of_le_one_right (by positivity) (hom_01n n s hs).2)
            (((hFnLH n).2.2.2.2 m A₁ (Or.inr rfl) hA₁ (hFn_A1 n)).2 s hs))⟩)
        hFH (fun s hs => hmLeRaw_mono_bound (mul_nonneg (by positivity) (hom_01 s hs).1) (mul_le_of_le_one_right (by positivity) (hom_01 s hs).2)
          ((hFLH_w m A₁ (Or.inr rfl) hA₁ hF_A1).2 s hs)) hpt_proj.2
  | succ k ih =>
    set Bk : ℝ := B₀ * earlyRho ep ctx.lv ^ k
    have hBk : 0 ≤ Bk := mul_nonneg hB₀ (pow_nonneg hρ_nn k)
    have hcoup_t := coupLH_unifHmTendsto hS.strip ctx.hN hm hs0n_le hs0_le hε
      (fun n s hs => (hptn n).csm_bd s hs) (fun n s hs => (hptn n).cr_bd s hs) (fun n s hs => (hptn n).R_lin s hs)
      (fun n s hs => (hptn n).R_bd s hs) (fun s hs => hpt.csm_bd s hs) (fun s hs => hpt.cr_bd s hs)
      (fun s hs => hpt.R_bd s hs) hptt.1 hptt.2 hBk
      (fun n s hs => ⟨(hprn n k).1.per s hs, (hprn n k).1.cont s hs,
        hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega) (hmLeRaw_mono_bound (mul_nonneg hBk (hom_01n n s hs).1)
          (mul_le_of_le_one_right hBk (hom_01n n s hs).2) (((hprn n k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ (hFn_A1 n) (hA2n n)).1 s hs)),
        (hprn n k).2.2.1 s hs⟩)
      (fun n s hs => ⟨(hprn n k).2.2.2.1.per s hs, (hprn n k).2.2.2.1.cont s hs,
        hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega) (hmLeRaw_mono_bound (mul_nonneg hBk (hom_01n n s hs).1)
          (mul_le_of_le_one_right hBk (hom_01n n s hs).2) (((hprn n k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ (hFn_A1 n) (hA2n n)).2 s hs)),
        (hprn n k).2.2.2.2.2.1 s hs⟩)
      (fun s hs => ⟨(hpr k).1.per s hs, (hpr k).1.cont s hs,
        hmLeRaw_mono_bound (mul_nonneg hBk (hom_01 s hs).1) (mul_le_of_le_one_right hBk (hom_01 s hs).2)
          (((hpr k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ hF_A1 hA2).1 s hs),
        (hpr k).2.2.1 s hs⟩)
      (fun s hs => ⟨(hpr k).2.2.2.1.per s hs, (hpr k).2.2.2.1.cont s hs,
        hmLeRaw_mono_bound (mul_nonneg hBk (hom_01 s hs).1) (mul_le_of_le_one_right hBk (hom_01 s hs).2)
          (((hpr k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ hF_A1 hA2).2 s hs),
        (hpr k).2.2.2.2.2.1 s hs⟩)
      (hpr k).2.1 (hpr k).2.2.2.2.1 ih.1 ih.2
    have hcn_coup := fun n => coupLH_src_and_whm ctx (hcn n) (hptn n) (hprn n k).1 (hprn n k).2.1 (hprn n k).2.2.1
      (hprn n k).2.2.2.1 (hprn n k).2.2.2.2.1 (hprn n k).2.2.2.2.2.1
    obtain ⟨hcL, hcL_l, hcH, _, hc_whm⟩ := coupLH_src_and_whm ctx hcf hpt (hpr k).1 (hpr k).2.1 (hpr k).2.2.1
      (hpr k).2.2.2.1 (hpr k).2.2.2.2.1 (hpr k).2.2.2.2.2.1
    set Ac : ℝ := ep.C_coup * ctx.lv.Q ^ (-ep.Pm) * (Bk + Bk)
    have hAc : 0 ≤ Ac := mul_nonneg (mul_nonneg ep.hCcoup_pos.le hε) (add_nonneg hBk hBk)
    constructor
    · exact ctx.hSolL_tend cn cf _ _ (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) m Ac
        hcn hcf hct (by omega) le_rfl hAc
        (fun n => ⟨hSrc_mono (hcn_coup n).1, (hcn_coup n).2.1,
          ((hcn_coup n).2.2.2.2 m Bk Bk (Or.inr rfl) hBk hBk
            (((hprn n k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ (hFn_A1 n) (hA2n n)).1)
            (((hprn n k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ (hFn_A1 n) (hA2n n)).2)).1⟩)
        (hSrc_mono hcL) hcL_l hcoup_t.1 (fun _ _ => ⟨tendsto_const_nhds, tendsto_const_nhds⟩)
    · exact ep.hhigh_tend ctx.lv ctx.lamf ctx.q ctx.Pv ctx.hN ctx.hL ctx.hlv ctx.hT
        cn cf ptn pt _ _ Ac (fun n => ctx.h𝒦 (cn n) (hcn n)) (ctx.h𝒦 cf hcf) hct hptn hpt hptt hAc
        (fun n => ⟨(hcn_coup n).2.2.1, fun s hs => hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega)
          (hmLeRaw_mono_bound (mul_nonneg hAc (hom_01n n s hs).1) (mul_le_of_le_one_right hAc (hom_01n n s hs).2)
            (((hcn_coup n).2.2.2.2 m Bk Bk (Or.inr rfl) hBk hBk
              (((hprn n k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ (hFn_A1 n) (hA2n n)).1)
              (((hprn n k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ (hFn_A1 n) (hA2n n)).2)).2 s hs))⟩)
        hcH (fun s hs => hmLeRaw_mono_bound (mul_nonneg hAc (hom_01 s hs).1) (mul_le_of_le_one_right hAc (hom_01 s hs).2)
          ((hc_whm m Bk Bk (Or.inr rfl) hBk hBk
            (((hpr k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ hF_A1 hA2).1)
            (((hpr k).2.2.2.2.2.2.2.2 m A₁ A₂ (Or.inr rfl) hA₁ hA₂ hF_A1 hA2).2)).2 s hs)) hcoup_t.2

/-- **Clause (4) Sequential Continuity** (`sqg.tex` l.2204) in `UnifHmTendsto (m - 1)` for `earlySolCore`. -/
lemma earlySolCore_clause4 (ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep)
    {cn : ℕ → Coeffs} {cf : Coeffs} {ptn : ℕ → RawEarlyPert} {pt : RawEarlyPert}
    {Fn : ℕ → ℝ → ℝ × ℝ → ℝ} {F : ℝ → ℝ × ℝ → ℝ}
    {αn βn : ℕ → ℕ → ℝ} {α β : ℕ → ℝ} {A : ℝ}
    (hcn : ∀ n, cn n ∈ ctx.𝒦) (hcf : cf ∈ ctx.𝒦) (hct : Coeffs.Tendsto (ctx.lv.se ctx.lamf) cn cf)
    (hptn : ∀ n, (ptn n).OK ctx.N S.P m (Icc (cn n).s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    (hpt : pt.OK ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
    (hptt : RawEarlyPert.Tendsto ctx.N S.P m (ctx.lv.se ctx.lamf) (fun n => (cn n).s0) cf.s0 ptn pt)
    (hFn : ∀ n, Src ctx.N S.P (m - 1) (Icc (cn n).s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (Fn n) ∧
      WHmLe ctx.N S.P m (Icc (cn n).s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (Fn n) A)
    (hF : Src ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F)
    (hFA : WHmLe ctx.N S.P m (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A)
    (hFt : UnifHmTendsto ctx.N S.P (m - 1) (fun n τ => Fn n (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ))
      (fun τ => F (timeI cf.s0 (ctx.lv.se ctx.lamf) τ)))
    (hαβ : ∀ k ∈ ctx.Ap, Tendsto (fun n => αn n k) atTop (𝓝 (α k)) ∧ Tendsto (fun n => βn n k) atTop (𝓝 (β k))) :
    UnifHmTendsto ctx.N S.P (m - 1)
      (fun n τ => earlySolCore ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ))
      (fun τ => earlySolCore ctx cf pt F α β (timeI cf.s0 (ctx.lv.se ctx.lamf) τ)) := by
  have hlo := hS.strip.lo_pos
  have hc := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf hcf)
  have hcn_c : ∀ n, _ := fun n => ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv (cn n) ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 (cn n) (hcn n))
  have hQpos : 0 < ctx.lv.Q := by linarith [hc.1]
  have hLpos : 0 < ctx.lv.L := by linarith [ep.hL0_ge2.trans ctx.hL]
  have hlamf_pos : 0 < ctx.lamf := by
    have hh := hc.2.2.1; unfold Level.h at hh
    exact (div_pos_iff_of_pos_right (by positivity : 0 < ctx.lv.L ^ (12 : ℕ))).1 hh
  have hs0_le : cf.s0 ≤ ctx.lv.se ctx.lamf := hc.2.2.2.1.le
  have hs0n_le : ∀ n, (cn n).s0 ≤ ctx.lv.se ctx.lamf := fun n => (hcn_c n).2.2.2.1.le
  have hom_01 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hom_01n : ∀ n, ∀ s ∈ Icc (cn n).s0 (ctx.lv.se ctx.lamf), 0 ≤ ctx.lv.omega ctx.lamf α₀ s ∧ ctx.lv.omega ctx.lamf α₀ s ≤ 1 :=
    fun n => (hcn_c n).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hρ_nn : 0 ≤ earlyRho ep ctx.lv := mul_nonneg (mul_nonneg (by norm_num) ep.hCcoup_pos.le) (Real.rpow_nonneg hQpos.le _)
  have hρ_lt1 : earlyRho ep ctx.lv < 1 := by
    have hhalf : earlyRho ep ctx.lv ≤ 1 / 2 := hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    linarith
  set A₁ : ℝ := |A|
  have hA₁ : 0 ≤ A₁ := abs_nonneg A
  have hFn_A1 : ∀ n, WHmLe ctx.N S.P (m - 1) (Icc (cn n).s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) (Fn n) A₁ := fun n s hs =>
    hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega) (hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01n n s hs).1]) ((hFn n).2 s hs))
  have hF_A1 : WHmLe ctx.N S.P (m - 1) (Icc cf.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F A₁ := fun s hs =>
    hmLeRaw_mono_order (m₁ := m - 1) (m₂ := m) (by omega) (hmLeRaw_of_abs_le (by rw [abs_mul, abs_of_nonneg (hom_01 s hs).1]) (hFA s hs))
  obtain ⟨A₂, hA₂, hA2n, hA2⟩ := ranP_hmLe0_unif hS ctx.hN hLpos hlamf_pos ctx.hAp hαβ
  set B₀ : ℝ := ctx.lv.Q ^ ep.C_0 * (((m + 1 : ℕ) : ℝ) * A₁ + A₂)
  have hB₀ : 0 ≤ B₀ := mul_nonneg (Real.rpow_nonneg hQpos.le _) (by positivity)
  have hprn := fun n => earlyIter_props ctx (hcn n) (hptn n) (hFn n).1 (αn n) (βn n)
  have hpr := earlyIter_props ctx hcf hpt hF α β
  have hit := earlyIter_tendsto ctx hcn hcf hct hptn hpt hptt hFn hF hFA hFt hαβ
  -- Uniform geometric tail bound in `HmLe (m - 1)` for BOTH sequence `n` and limit!
  set tailB : ℕ → ℝ := fun K => 2 * (((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv)))
  have htailB_nn : ∀ K, 0 ≤ tailB K := fun K => mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
    (div_nonneg (mul_nonneg hB₀ (pow_nonneg hρ_nn K)) (sub_pos.2 hρ_lt1).le))
  have htail_one : ∀ (cf' : Coeffs) (hcf' : cf' ∈ ctx.𝒦) (pt' : RawEarlyPert)
      (hpt' : pt'.OK ctx.N S.P m (Icc cf'.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.Q ^ (-ep.Pm)))
      (F' : ℝ → ℝ × ℝ → ℝ) (hF' : Src ctx.N S.P (m - 1) (Icc cf'.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F')
      (α' β' : ℕ → ℝ),
      WHmLe ctx.N S.P (m - 1) (Icc cf'.s0 (ctx.lv.se ctx.lamf)) (ctx.lv.omega ctx.lamf α₀) F' A₁ →
      HmLe ctx.N S.P 0 (ranP S ctx.lamf ctx.N ctx.Ap α' β') A₂ →
      ∀ K : ℕ, ∀ τ ∈ Icc (0 : ℝ) 1,
        HmLe ctx.N S.P (m - 1) (fun p => earlySolCore ctx cf' pt' F' α' β' (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p -
          ∑ k ∈ Finset.range K, ((earlyIter ctx cf' pt' F' α' β' k).1 (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p +
            (earlyIter ctx cf' pt' F' α' β' k).2 (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p)) (tailB K) := by
    intro cf' hcf' pt' hpt' F' hF' α' β' hF'A hα' K τ hτ
    have hc' := ep.hcoeffs_L0 ctx.lv ctx.lamf ctx.q ctx.Pv cf' ctx.hL ctx.hlv ctx.hT (ctx.h𝒦 cf' hcf')
    have hs := timeI_mem_Icc_early hc'.2.2.2.1.le hτ
    have hom' := hc'.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hs
    have hpr' := earlyIter_props ctx hcf' hpt' hF' α' β'
    have htsL := hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) hB₀ hρ_nn hρ_lt1
      (fun k => (hpr' k).1.per _ hs) (fun k => (hpr' k).1.cont _ hs)
      (fun k => hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hB₀ (pow_nonneg hρ_nn k)) hom'.1)
        (mul_le_of_le_one_right (mul_nonneg hB₀ (pow_nonneg hρ_nn k)) hom'.2)
        (((hpr' k).2.2.2.2.2.2.2.2 (m - 1) A₁ A₂ (Or.inl rfl) hA₁ hA₂ hF'A hα').1 _ hs))
    have htsH := hmLeRaw_tsum_geom hS.strip ctx.hN (by omega : 2 ≤ m - 1) hB₀ hρ_nn hρ_lt1
      (fun k => (hpr' k).2.2.2.1.per _ hs) (fun k => (hpr' k).2.2.2.1.cont _ hs)
      (fun k => hmLeRaw_mono_bound (mul_nonneg (mul_nonneg hB₀ (pow_nonneg hρ_nn k)) hom'.1)
        (mul_le_of_le_one_right (mul_nonneg hB₀ (pow_nonneg hρ_nn k)) hom'.2)
        (((hpr' k).2.2.2.2.2.2.2.2 (m - 1) A₁ A₂ (Or.inl rfl) hA₁ hA₂ hF'A hα').2 _ hs))
    have hrew : (fun p => earlySolCore ctx cf' pt' F' α' β' (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p -
        ∑ k ∈ Finset.range K, ((earlyIter ctx cf' pt' F' α' β' k).1 (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p +
          (earlyIter ctx cf' pt' F' α' β' k).2 (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p)) =
        fun p => (earlySolL ctx cf' pt' F' α' β' (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p -
            ∑ k ∈ Finset.range K, (earlyIter ctx cf' pt' F' α' β' k).1 (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p) +
          (earlySolH ctx cf' pt' F' α' β' (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p -
            ∑ k ∈ Finset.range K, (earlyIter ctx cf' pt' F' α' β' k).2 (timeI cf'.s0 (ctx.lv.se ctx.lamf) τ) p) :=
      funext fun p => by dsimp [earlySolCore, earlySolL, earlySolH]; rw [Finset.sum_add_distrib]; ring
    rw [hrew, show tailB K = (((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv))) +
        (((m - 1 + 1 : ℕ) : ℝ) * (B₀ * earlyRho ep ctx.lv ^ K / (1 - earlyRho ep ctx.lv))) by dsimp [tailB]; ring]
    exact hmLeRaw_add_exact hlo (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ (pow_nonneg hρ_nn K)) (sub_pos.2 hρ_lt1).le))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (mul_nonneg hB₀ (pow_nonneg hρ_nn K)) (sub_pos.2 hρ_lt1).le))
      (htsL.2.2.2.2 K) (htsH.2.2.2.2 K)
  -- `UnifHmTendsto (m - 1)` of finite partial sums `∑ k ∈ range K, (uL k + uH k)`!
  have hfin_t : ∀ K : ℕ, UnifHmTendsto ctx.N S.P (m - 1)
      (fun n τ p => ∑ k ∈ Finset.range K, ((earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).1 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p +
        (earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).2 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p))
      (fun τ p => ∑ k ∈ Finset.range K, ((earlyIter ctx cf pt F α β k).1 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p +
        (earlyIter ctx cf pt F α β k).2 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p)) := fun K => by
    induction K with
    | zero =>
      intro ε hε; refine ⟨0, fun n _ τ _ => ?_⟩
      have h0 : (fun p => (∑ k ∈ Finset.range 0, ((earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).1 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p +
          (earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).2 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p)) -
          ∑ k ∈ Finset.range 0, ((earlyIter ctx cf pt F α β k).1 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p +
          (earlyIter ctx cf pt F α β k).2 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p)) = fun _ => (0 : ℝ) := funext fun _ => by simp
      rw [h0]; exact hmLeRaw_mono_bound le_rfl hε.le (hmLeRaw_zero_of_eq_zero_E hlo (fun _ _ => rfl))
    | succ K ih =>
      intro ε hε
      obtain ⟨n₁, hn₁⟩ := ih (ε / 2) (half_pos hε)
      obtain ⟨n₂, hn₂⟩ := (hit K).1 (ε / 4) (by positivity)
      obtain ⟨n₃, hn₃⟩ := (hit K).2 (ε / 4) (by positivity)
      refine ⟨max n₁ (max n₂ n₃), fun n hn τ hτ => ?_⟩
      have h1 := hn₁ n ((le_max_left _ _).trans hn) τ hτ
      have h2 := hn₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) τ hτ
      have h3 := hn₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) τ hτ
      have hrew : (fun p => (∑ k ∈ Finset.range (K + 1), ((earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).1 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p +
              (earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).2 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p)) -
            ∑ k ∈ Finset.range (K + 1), ((earlyIter ctx cf pt F α β k).1 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p +
              (earlyIter ctx cf pt F α β k).2 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p)) =
          fun p => ((∑ k ∈ Finset.range K, ((earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).1 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p +
              (earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).2 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p)) -
            ∑ k ∈ Finset.range K, ((earlyIter ctx cf pt F α β k).1 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p +
              (earlyIter ctx cf pt F α β k).2 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p)) +
            (((earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) K).1 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p -
              (earlyIter ctx cf pt F α β K).1 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p) +
             ((earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) K).2 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p -
              (earlyIter ctx cf pt F α β K).2 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p)) :=
        funext fun p => by rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring
      rw [hrew, show ε = ε / 2 + (ε / 4 + ε / 4) by ring]
      exact hmLeRaw_add_exact hlo (half_pos hε).le (by positivity) h1 (hmLeRaw_add_exact hlo (by positivity) (by positivity) h2 h3)
  -- `ε/3` argument combining geometric tails + finite partial sum!
  intro ε hε
  have hlim_t : Tendsto tailB atTop (𝓝 0) := by
    have h1 := (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt1).const_mul B₀).div_const (1 - earlyRho ep ctx.lv)).const_mul ((m - 1 + 1 : ℕ) : ℝ)
    simpa only [tailB, mul_zero, zero_div] using h1.const_mul (2 : ℝ)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hlim_t (ε / 3) (by positivity)
  have hK_le : tailB K ≤ ε / 3 := by
    have h1 := hK K le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (htailB_nn K)] at h1; exact h1.le
  obtain ⟨n₀, hn₀⟩ := hfin_t K (ε / 3) (by positivity)
  refine ⟨n₀, fun n hn τ hτ => ?_⟩
  have ht_n := hmLeRaw_mono_bound (htailB_nn K) hK_le (htail_one (cn n) (hcn n) (ptn n) (hptn n) (Fn n) (hFn n).1 (αn n) (βn n) (hFn_A1 n) (hA2n n) K τ hτ)
  have ht_0 := hmLeRaw_mono_bound (htailB_nn K) hK_le (htail_one cf hcf pt hpt F hF α β hF_A1 hA2 K τ hτ)
  have hmid := hn₀ n hn τ hτ
  have hrew : (fun p => earlySolCore ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p -
      earlySolCore ctx cf pt F α β (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p) =
      fun p => ((earlySolCore ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p -
          ∑ k ∈ Finset.range K, ((earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).1 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p +
            (earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).2 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p)) -
        (earlySolCore ctx cf pt F α β (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p -
          ∑ k ∈ Finset.range K, ((earlyIter ctx cf pt F α β k).1 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p +
            (earlyIter ctx cf pt F α β k).2 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p))) +
        ((∑ k ∈ Finset.range K, ((earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).1 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p +
            (earlyIter ctx (cn n) (ptn n) (Fn n) (αn n) (βn n) k).2 (timeI (cn n).s0 (ctx.lv.se ctx.lamf) τ) p)) -
          ∑ k ∈ Finset.range K, ((earlyIter ctx cf pt F α β k).1 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p +
            (earlyIter ctx cf pt F α β k).2 (timeI cf.s0 (ctx.lv.se ctx.lamf) τ) p)) := funext fun _ => by ring
  rw [hrew, show ε = (ε / 3 + ε / 3) + ε / 3 by ring]
  exact hmLeRaw_add_exact hlo (by positivity) (by positivity) (hmLeRaw_sub_exact hlo (by positivity) (by positivity) ht_n ht_0) hmid

end Neumann

/-- **Main upstream Lemma 10.1 (`SQG.earlyall`) + family export (`SQG.Cyl.earlyall_family_core`)**:
strictly upstream of `Sqg/Strip/Terminal.lean`, providing all 4 clauses of `EarlyAllFamilyType`
(`JoinFamily.lean`) for `RawEarlyPert` via Neumann iteration of `earlylow_sym` + `canonHighSol`. -/
theorem earlyall_family_core (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr α₀ : ℝ) (hcr : 0 < cr) (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) :
    ∃ Pm Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (N : ℕ) (Ap : Finset ℕ)
      (𝒦 : Set Coeffs),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv → 1 ≤ N → ApOK S lv lamf N Ap →
      (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
      ∃ Sol : Coeffs → RawEarlyPert → (ℝ → ℝ × ℝ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ → ℝ × ℝ → ℝ,
        -- (1) Standard `SQG.earlyall` properties at every `cf ∈ 𝒦`, `pt.OK`
        (∀ cf ∈ 𝒦, ∀ pt : RawEarlyPert,
          pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          ∀ (F F' : ℝ → ℝ × ℝ → ℝ) (α β α' β' : ℕ → ℝ),
            Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
            Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F' →
            (∀ (t : ℝ), ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
              Sol cf pt (fun s p => F s p + t * F' s p) (fun n => α n + t * α' n)
                (fun n => β n + t * β' n) s p = Sol cf pt F α β s p + t * Sol cf pt F' α' β' s p) ∧
            Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol cf pt F α β) ∧
            (∀ s₁ ∈ Icc cf.s0 (lv.se lamf), ∀ δ > 0, ∃ η > 0, ∀ s ∈ Icc cf.s0 (lv.se lamf), |s - s₁| < η →
              HmLe N S.P (m - 1) (fun p => Sol cf pt F α β s p - Sol cf pt F α β s₁ p) δ) ∧
            MildSol S.P (Icc cf.s0 (lv.se lamf))
              (fun s f p => flatL ϱ S.P (cf.lam s) (cf.B s) f p - (pt.csm s p + pt.cr s p) * dxRaw f p + pt.R s f p + F s p)
              (Sol cf pt F α β) ∧
            ProjEq S lamf N Ap (Sol cf pt F α β (lv.se lamf)) α β ∧
            LowFreq N S.P (Sol cf pt F α β cf.s0) ∧
            ∀ (i : ℕ) (A₁ A₂ : ℝ), (i = m - 1 ∨ i = m) → 0 ≤ A₁ → 0 ≤ A₂ →
              WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A₁ →
              HmLe N S.P 0 (ranP S lamf N Ap α β) A₂ →
              WHmLe N S.P i (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Sol cf pt F α β)
                (lv.Q ^ Cm * (A₁ + A₂)) ∧
              HmLe N S.P i (fun p => Sol cf pt F α β (lv.se lamf) p - liftZ S lamf N Ap α β p)
                (lv.Q ^ Cm * A₁ + lv.L ^ Cm / lv.Q * A₂)) ∧
        -- (2) Difference identity (`sqg.tex` line 2192) at fixed `cf ∈ 𝒦`
        (∀ cf ∈ 𝒦, ∀ (pt₁ pt₂ : RawEarlyPert) (F₁ F₂ ΔF : ℝ → ℝ × ℝ → ℝ) (α₁ β₁ α₂ β₂ : ℕ → ℝ),
          pt₁.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          pt₂.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F₁ →
          Src N S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F₂ →
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) ΔF →
          (∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            ΔF s p = (F₁ s p - F₂ s p) -
              ((pt₁.csm s p + pt₁.cr s p) - (pt₂.csm s p + pt₂.cr s p)) *
                dxRaw (Sol cf pt₂ F₂ α₂ β₂ s) p +
              (pt₁.R s (Sol cf pt₂ F₂ α₂ β₂ s) p - pt₂.R s (Sol cf pt₂ F₂ α₂ β₂ s) p)) →
          ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            Sol cf pt₁ F₁ α₁ β₁ s p - Sol cf pt₂ F₂ α₂ β₂ s p =
              Sol cf pt₁ ΔF (fun n => α₁ n - α₂ n) (fun n => β₁ n - β₂ n) s p) ∧
        -- (3) Reflection covariance for symmetric perturbations
        (∀ cf ∈ 𝒦, ∀ (pt : RawEarlyPert) (F : ℝ → ℝ × ℝ → ℝ) (α β : ℕ → ℝ),
          pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          RawEarlyPert.ReflSymm N S.P m (Icc cf.s0 (lv.se lamf)) pt →
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
          ∀ s ∈ Icc cf.s0 (lv.se lamf), ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
            reflFnRaw (Sol cf pt F α β s) p = Sol cf pt (fun σ => reflFnRaw (F σ)) α (fun n => -β n) s p) ∧
        -- (4) Sequential continuity in `(cf, pt, F, α, β)` (`sqg.tex` line 2204)
        (∀ (cn : ℕ → Coeffs) (cf : Coeffs) (ptn : ℕ → RawEarlyPert) (pt : RawEarlyPert)
          (Fn : ℕ → ℝ → ℝ × ℝ → ℝ) (F : ℝ → ℝ × ℝ → ℝ)
          (αn βn : ℕ → ℕ → ℝ) (α β : ℕ → ℝ) (A : ℝ),
          (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf →
          (∀ n, (ptn n).OK N S.P m (Icc (cn n).s0 (lv.se lamf)) (lv.Q ^ (-Pm))) →
          pt.OK N S.P m (Icc cf.s0 (lv.se lamf)) (lv.Q ^ (-Pm)) →
          RawEarlyPert.Tendsto N S.P m (lv.se lamf) (fun n => (cn n).s0) cf.s0 ptn pt →
          (∀ n, Src N S.P (m - 1) (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (Fn n) ∧
            WHmLe N S.P m (Icc (cn n).s0 (lv.se lamf)) (lv.omega lamf α₀) (Fn n) A) →
          Src N S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F →
          WHmLe N S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) F A →
          UnifHmTendsto N S.P (m - 1)
            (fun n τ => Fn n (timeI (cn n).s0 (lv.se lamf) τ))
            (fun τ => F (timeI cf.s0 (lv.se lamf) τ)) →
          (∀ k ∈ Ap, Tendsto (fun n => αn n k) atTop (𝓝 (α k)) ∧
            Tendsto (fun n => βn n k) atTop (𝓝 (β k))) →
          UnifHmTendsto N S.P (m - 1)
            (fun n τ => Sol (cn n) (ptn n) (Fn n) (αn n) (βn n) (timeI (cn n).s0 (lv.se lamf) τ))
            (fun τ => Sol cf pt F α β (timeI cf.s0 (lv.se lamf) τ))) := by
  obtain ⟨ep⟩ := exists_earlyParams ϱ hS cr Cr α₀ hcr hα₀ m hm
  refine ⟨ep.Pm, ep.Cm, ep.L₀, fun lv lamf q Pv N Ap 𝒦 hL hlv hT hN hAp h𝒦 hcomp => ?_⟩
  obtain ⟨SolL, hSolL_refl, hSolL_main, hSolL_cont⟩ := ep.hlow_L0 lv lamf q Pv N Ap 𝒦 hL hlv hT hN hAp h𝒦 hcomp
  let ctx : EarlyCtx ϱ hS cr Cr α₀ m hm ep :=
    ⟨lv, lamf, q, Pv, N, Ap, 𝒦, hL, hlv, hT, hN, hAp, h𝒦, hcomp, SolL, hSolL_refl, hSolL_main, hSolL_cont⟩
  refine ⟨earlySolCore ctx, ?_, ?_, ?_, ?_⟩
  · intro cf hcf pt hpt F F' α β α' β' hF hF'
    have h1 := earlySolCore_clause1 ctx hcf hpt hF hF' α β α' β'
    exact ⟨h1.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.1,
      h1.2.2.2.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran =>
        let hw := h1.2.2.2.2.2.2.2.2.2.2.2.2.2 i A₁ A₂ hi hA₁ hA₂ hFA₁ hA₂_ran
        ⟨hw.2.2.1, hw.2.2.2⟩⟩
  · intro cf hcf pt₁ pt₂ F₁ F₂ ΔF α₁ β₁ α₂ β₂ hpt₁ hpt₂ hF₁ hF₂ hΔF hΔeq
    exact earlySolCore_clause2 ctx hcf hpt₁ hpt₂ α₁ β₁ α₂ β₂ hF₁ hF₂ hΔF hΔeq
  · intro cf hcf pt F α β hpt hsymm hF
    exact earlySolCore_clause3 ctx hcf hpt hsymm hF α β
  · intro cn cf ptn pt Fn F αn βn α β A hcn hcf hct hptn hpt hptt hFn hF hFA hFt hαβ
    exact earlySolCore_clause4 ctx hcn hcf hct hptn hpt hptt hFn hF hFA hFt hαβ

end SQG.Cyl
