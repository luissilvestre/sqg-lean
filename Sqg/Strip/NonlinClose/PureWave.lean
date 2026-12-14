import Sqg.Strip.NonlinClose.PureWaveEarly
import Sqg.Strip.NonlinClose.PureWaveAux

/-!
# Section 11.4 (`SQG.pure_wave`): Approximate Series, Step 2 (`𝒥`), and Gluing

Completes the proof of `SQG.pure_wave` (`sqg.tex` §11.4, lines 2193–2213) by combining:
1. `pure_wave_early_part` (`PureWaveEarly.lean`): Step 1 on `𝓘 = [s₀, s_e]` with `N = 1, 𝒜₊ = {1}`.
2. `pure_wave_approx_series`: approximate series `Z^a(s) = ∑_{j=1}^n r(s)^j Z_j` from `SQG.series`,
   exact FTC `Z^a(s₂) - Z^a(s₁) = ∫ seriesDot`, `LateRef.OK`, residual `F_a` weighted `H^m` bound
   via `PureWaveAux.graphF_lam_Bhat_diff_hmLe`, oddness, and uniform continuity in `cf`.
3. `pure_wave_late_part`: Step 2 on `𝒥 = [s_e, 0]` via `terminal_empty_Ap_family`, fixed-`Λ`
   `quadratic_bounds`/`quadratic_differences`, `pure_wave_late_params`, `pure_wave_trace_match`,
   and `two_norm_quasilinear_iteration`.
4. `SQG.NonlinClose.pure_wave_of_earlyall`: gluing `Z_p(s) = Z_p^I(s)` on `𝓘` and `Z^a(s) + g(s)`
   on `𝒥`, regularity upgrade via `IterJoined.fixed_point_regularity`, `(e:pureearlier)`,
   `(e:purelater)`, and `JoinedTendsto`.
-/

noncomputable section

open scoped Topology ContDiff
open Set Filter MeasureTheory Real SQG SQG.Nonlinear

namespace SQG.NonlinClose

/-! ## Section 1: Elementary Helpers and Approximate Series `Z^a`, Residual `F_a` on `𝒥` -/

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {t : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma fieldCmLe_zero' {m : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    FieldCmLe m (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) B := by
  refine ⟨contDiff_const, fun i _ _ => ?_⟩
  cases i with
  | zero => simp [hB]
  | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]; exact hB

private lemma perX_of_trigPolyX {n : ℕ} {f : ℝ × ℝ → ℝ} (h : TrigPolyX n f) : PerX 1 f := by
  obtain ⟨a, b, hab⟩ := h
  intro q
  rw [hab (q.1 + 2 * π * 1, q.2), hab q]
  refine Finset.sum_congr rfl fun k _ => ?_
  have harg : (k : ℝ) * (q.1 + 2 * π * 1) = (k : ℝ) * q.1 + (k : ℕ) * (2 * π) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma seriesSum_perX {n : ℕ} {Zc : ℕ → ℝ × ℝ → ℝ} (h : ∀ j, PerX 1 (Zc j)) (r : ℝ) :
    PerX 1 (seriesSum n Zc r) := fun q => by
  unfold seriesSum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j q]

private lemma seriesSum_odd {n : ℕ} {Zc : ℕ → ℝ × ℝ → ℝ} (h : ∀ j, OddGraph (Zc j)) (r : ℝ) :
    OddGraph (seriesSum n Zc r) := fun q => by
  unfold seriesSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j q]; ring

private lemma seriesDot_perX {n : ℕ} {Zc : ℕ → ℝ × ℝ → ℝ} (h : ∀ j, PerX 1 (Zc j)) (h0 r : ℝ) :
    PerX 1 (seriesDot n Zc h0 r) := fun q => by
  unfold seriesDot
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j q]

private lemma seriesDot_odd {n : ℕ} {Zc : ℕ → ℝ × ℝ → ℝ} (h : ∀ j, OddGraph (Zc j)) (h0 r : ℝ) :
    OddGraph (seriesDot n Zc h0 r) := fun q => by
  unfold seriesDot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j q]; ring

private lemma level_r_continuous (lv : Level) (lamf : ℝ) :
    Continuous (fun s : ℝ => lv.r lamf s) := by
  unfold Level.r
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const _

private lemma level_Omega_continuous (lv : Level) (lamf : ℝ) :
    Continuous (fun s : ℝ => lv.Omega lamf (lv.se lamf) s) := by
  unfold Level.Omega
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))

private lemma level_r_hasDerivAt (lv : Level) (lamf s : ℝ) :
    HasDerivAt (fun σ => lv.r lamf σ) (lv.h lamf * lv.r lamf s) s := by
  unfold Level.r
  have h1 : HasDerivAt (fun σ => lv.h lamf * σ) (lv.h lamf) s := by
    simpa using (hasDerivAt_id s).const_mul (lv.h lamf)
  have h2 : HasDerivAt (fun σ => exp (lv.h lamf * σ)) (exp (lv.h lamf * s) * lv.h lamf) s :=
    h1.exp
  have h3 := h2.div_const (lv.L ^ 22)
  convert h3 using 1
  ring

private lemma seriesSum_hasDerivAt (lv : Level) (lamf : ℝ) (n : ℕ) (Zc : ℕ → ℝ × ℝ → ℝ)
    (s : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun σ => seriesSum n Zc (lv.r lamf σ) p)
      (seriesDot n Zc (lv.h lamf) (lv.r lamf s) p) s := by
  unfold seriesSum seriesDot
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      HasDerivAt (fun σ => lv.r lamf σ ^ j * Zc j p)
        ((j : ℝ) * lv.h lamf * lv.r lamf s ^ j * Zc j p) s := fun j hj => by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have hp := (level_r_hasDerivAt lv lamf s).pow j
    have hm := hp.mul_const (Zc j p)
    convert hm using 1
    have hrpow : lv.r lamf s ^ j = lv.r lamf s ^ (j - 1) * lv.r lamf s := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [pow_succ]
    rw [hrpow]; ring
  simpa using HasDerivAt.fun_sum hterm

private lemma seriesSum_ftc (lv : Level) (lamf : ℝ) (n : ℕ) (Zc : ℕ → ℝ × ℝ → ℝ)
    (s₁ s₂ : ℝ) (p : ℝ × ℝ) :
    IntervalIntegrable (fun σ => seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) volume s₁ s₂ ∧
    seriesSum n Zc (lv.r lamf s₂) p - seriesSum n Zc (lv.r lamf s₁) p =
      ∫ σ in s₁..s₂, seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p := by
  have hr_c := level_r_continuous lv lamf
  have hcont : Continuous (fun σ => seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) := by
    unfold seriesDot
    exact continuous_finset_sum' _ fun j _ =>
      (continuous_const.mul (hr_c.pow j)).mul continuous_const
  have hi : IntervalIntegrable (fun σ => seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) volume s₁ s₂ :=
    hcont.intervalIntegrable s₁ s₂
  refine ⟨hi, (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ => seriesSum_hasDerivAt lv lamf n Zc σ p) hi).symm⟩

private lemma seriesSum_joint_props {P : Profile} (hP : P.IsStrip)
    (lv : Level) (lamf : ℝ) (n : ℕ) {Zc : ℕ → ℝ × ℝ → ℝ}
    (hZc_sm : ∀ j, SmoothBdd P (Zc j)) (hZc_per : ∀ j, PerX 1 (Zc j))
    (m : ℕ) (se : ℝ) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => seriesSum n Zc (lv.r lamf a.1) a.2) (Icc se 0 ×ˢ (univ ×ˢ P.E)) ∧
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => dx (seriesSum n Zc (lv.r lamf a.1)) a.2) (Icc se 0 ×ˢ (univ ×ˢ P.E)) ∧
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => seriesDot n Zc (lv.h lamf) (lv.r lamf a.1) a.2) (Icc se 0 ×ˢ (univ ×ˢ P.E)) ∧
    HmContOn 1 P m (Icc se 0) (fun s p => seriesSum n Zc (lv.r lamf s) p) := by
  have hr_cont := level_r_continuous lv lamf
  have hZc_c1 : ∀ j, ContDiffOn ℝ (1 : ℕ) (Zc j) (univ ×ˢ P.E) := fun j =>
    let ⟨_, h⟩ := hZc_sm j 1; h.1
  have hZc_dx_cont : ∀ j, ContinuousOn (dx (Zc j)) (univ ×ˢ P.E) := fun j => by
    have hcd := hZc_c1 j
    exact (((contDiffOn_succ_iff_fderivWithin (n := 0) (uniqueDiffOn_univ_prod_E hP)).1 hcd).2.2.continuousOn.clm_apply
      (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun q hq => by
      dsimp only [dx]
      have hfd := (hcd.differentiableOn (by simp) q hq).hasFDerivWithinAt
      have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).hasDerivWithinAt
      have hc := hfd.comp_hasDerivWithinAt q.1 hline (fun x _ => Set.mem_prod.mpr ⟨trivial, hq.2⟩)
      rw [hasDerivWithinAt_univ] at hc; exact hc.deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold seriesSum
    exact continuousOn_finset_sum' _ fun j _ =>
      ((hr_cont.pow j).comp continuous_fst).continuousOn.mul
        ((hZc_c1 j).continuousOn.comp continuousOn_snd fun x hx => hx.2)
  · have hdx_eq : EqOn (fun a : ℝ × (ℝ × ℝ) => dx (seriesSum n Zc (lv.r lamf a.1)) a.2)
        (fun a : ℝ × (ℝ × ℝ) => ∑ j ∈ Finset.Icc 1 n, lv.r lamf a.1 ^ j * dx (Zc j) a.2)
        (Icc se 0 ×ˢ (univ ×ˢ P.E)) := fun a ha => by
      dsimp only [dx, seriesSum]
      have hdiff : ∀ j ∈ Finset.Icc 1 n, DifferentiableAt ℝ (fun x => lv.r lamf a.1 ^ j * Zc j (x, a.2.2)) a.2.1 := by
        intro j _
        have hfd := ((hZc_c1 j).differentiableOn (by simp) a.2 ha.2).hasFDerivWithinAt
        have hline : HasDerivWithinAt (fun x : ℝ => (x, a.2.2)) ((1 : ℝ), (0 : ℝ)) univ a.2.1 :=
          ((hasDerivAt_id a.2.1).prodMk (hasDerivAt_const a.2.1 a.2.2)).hasDerivWithinAt
        have hc := hfd.comp_hasDerivWithinAt a.2.1 hline (fun x _ => Set.mem_prod.mpr ⟨trivial, ha.2.2⟩)
        rw [hasDerivWithinAt_univ] at hc
        exact (hc.const_mul (lv.r lamf a.1 ^ j)).differentiableAt
      rw [deriv_fun_sum hdiff]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hfd := ((hZc_c1 j).differentiableOn (by simp) a.2 ha.2).hasFDerivWithinAt
      have hline : HasDerivWithinAt (fun x : ℝ => (x, a.2.2)) ((1 : ℝ), (0 : ℝ)) univ a.2.1 :=
        ((hasDerivAt_id a.2.1).prodMk (hasDerivAt_const a.2.1 a.2.2)).hasDerivWithinAt
      have hc := hfd.comp_hasDerivWithinAt a.2.1 hline (fun x _ => Set.mem_prod.mpr ⟨trivial, ha.2.2⟩)
      rw [hasDerivWithinAt_univ] at hc
      have hd1 : deriv (fun x => Zc j (x, a.2.2)) a.2.1 = fderivWithin ℝ (Zc j) (univ ×ˢ P.E) a.2 (1, 0) :=
        hc.deriv
      exact (hc.const_mul (lv.r lamf a.1 ^ j)).deriv.trans (by rw [hd1])
    refine (continuousOn_finset_sum' _ fun j _ =>
      ((hr_cont.pow j).comp continuous_fst).continuousOn.mul
        ((hZc_dx_cont j).comp continuousOn_snd fun x hx => (Set.mem_prod.1 hx).2)).congr hdx_eq
  · unfold seriesDot
    exact continuousOn_finset_sum' _ fun j _ =>
      ((continuous_const.mul (hr_cont.pow j)).comp continuous_fst).continuousOn.mul
        ((hZc_c1 j).continuousOn.comp continuousOn_snd fun x hx => (Set.mem_prod.1 hx).2)
  · obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP m
    have hZc_hm : ∀ j, ∃ B ≥ (0 : ℝ), HmLe 1 P m (Zc j) B := fun j => by
      obtain ⟨C0, hC0⟩ := hZc_sm j m
      have hC0' : CmLe P m (Zc j) (max C0 0) := cmLe_mono_C (le_max_left _ _) hC0
      have h1 := hHmCm zero_lt_one (le_max_right C0 0) (hZc_per j) hC0'
      rw [Real.sqrt_one, mul_one] at h1
      exact ⟨C_hm * max C0 0, by positivity, h1⟩
    choose B hB_nn hB using hZc_hm
    intro s₁ _ ε hε
    let M : ℝ := ∑ j ∈ Finset.Icc 1 n, B j + 1
    have hM_pos : 0 < M := by
      have h0 : 0 ≤ ∑ j ∈ Finset.Icc 1 n, B j := Finset.sum_nonneg fun j _ => hB_nn j
      dsimp only [M]; linarith
    have hδ_ex' : ∀ k : ℕ, ∃ δ > (0 : ℝ), ∀ j ∈ Finset.Icc 1 k, ∀ s : ℝ, |s - s₁| < δ →
        |lv.r lamf s ^ j - lv.r lamf s₁ ^ j| ≤ ε / M := by
      intro k
      induction k with
      | zero => exact ⟨1, zero_lt_one, fun j hj => by simp at hj⟩
      | succ k ih =>
        obtain ⟨δ₁, hδ₁, h1⟩ := ih
        have hc := (hr_cont.pow (k + 1)).continuousAt (x := s₁)
        rw [Metric.continuousAt_iff] at hc
        obtain ⟨δ₂, hδ₂, h2⟩ := hc (ε / M) (by positivity)
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun j hj s hs => ?_⟩
        rw [Finset.mem_Icc] at hj
        rcases eq_or_lt_of_le hj.2 with rfl | hlt
        · exact (h2 (lt_of_lt_of_le hs (min_le_right _ _))).le
        · exact h1 j (Finset.mem_Icc.2 ⟨hj.1, by omega⟩) s (lt_of_lt_of_le hs (min_le_left _ _))
    obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex' n
    refine ⟨δ, hδ_pos, fun s _ hlt => ?_⟩
    have hsum : ∀ F : Finset ℕ, (∀ j ∈ F, |lv.r lamf s ^ j - lv.r lamf s₁ ^ j| ≤ ε / M) →
        HmLe 1 P m (fun p => ∑ j ∈ F, (lv.r lamf s ^ j - lv.r lamf s₁ ^ j) * Zc j p)
          ((ε / M) * ∑ j ∈ F, B j) := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        intro _; simp only [Finset.sum_empty, mul_zero]; exact HmLe_zero_fun _ _ _ _
      | @insert a F ha ih =>
        intro hF
        have ha_bd := hF a (Finset.mem_insert_self _ _)
        have hF_bd := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
        have ha_hm : HmLe 1 P m (fun p => (lv.r lamf s ^ a - lv.r lamf s₁ ^ a) * Zc a p) ((ε / M) * B a) :=
          hmLe_mono_C' hP (mul_nonneg (abs_nonneg _) (hB_nn a))
            (mul_le_mul_of_nonneg_right ha_bd (hB_nn a))
            (HmLe_smul (lv.r lamf s ^ a - lv.r lamf s₁ ^ a) (hB a))
        have hsum_nn : 0 ≤ (ε / M) * ∑ j ∈ F, B j :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hB_nn j)
        have hadd := HmLe_add (mul_nonneg (by positivity) (hB_nn a)) hsum_nn ha_hm hF_bd
        have hadd' : HmLe 1 P m (fun q => (lv.r lamf s ^ a - lv.r lamf s₁ ^ a) * Zc a q +
            ∑ j ∈ F, (lv.r lamf s ^ j - lv.r lamf s₁ ^ j) * Zc j q)
            ((ε / M) * ∑ j ∈ insert a F, B j) := by
          rwa [Finset.sum_insert ha, mul_add]
        exact HmLe_congr_E (fun p _ => (Finset.sum_insert ha).symm) hadd'
    have htot := hsum (Finset.Icc 1 n) fun j hj => hδ j hj s hlt
    have hle : (ε / M) * ∑ j ∈ Finset.Icc 1 n, B j ≤ ε := by
      have h1 : ∑ j ∈ Finset.Icc 1 n, B j ≤ M := by dsimp only [M]; linarith
      calc (ε / M) * ∑ j ∈ Finset.Icc 1 n, B j ≤ (ε / M) * M := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ε := by field_simp [hM_pos.ne']
    refine hmLe_mono_C' hP (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hB_nn j)) hle ?_
    exact HmLe_congr_E (fun p _ => by
      dsimp only [seriesSum]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring) htot

/-- Helper: `c * L^p ≤ Q` for large `L` (`LevelOK lv`). -/
private lemma L_rpow_le_Q_div (p c : ℝ) (hc : 0 < c) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ lv : Level, L₀ ≤ lv.L → LevelOK lv → c * lv.L ^ p ≤ lv.Q := by
  let M : ℝ := max 3 (|p| + |log c| + 4)
  refine ⟨max 3 (exp M), le_max_left _ _, fun lv hL hOK => ?_⟩
  have hL3 : 3 ≤ lv.L := (le_max_left _ _).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hlog : M ≤ log lv.L := by
    calc M = log (exp M) := (log_exp M).symm
      _ ≤ log lv.L := log_le_log (exp_pos _) ((le_max_right _ _).trans hL)
  have hlog3 : 3 ≤ log lv.L := (le_max_left _ _).trans hlog
  have hlogp : |p| + |log c| + 4 ≤ log lv.L := (le_max_right _ _).trans hlog
  rw [hOK.Q_eq, Real.rpow_def_of_pos hLpos, ← Real.exp_log hc, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : log lv.L * p ≤ log lv.L * |p| := mul_le_mul_of_nonneg_left (le_abs_self p) (by linarith)
  have h2 : log c ≤ |log c| := le_abs_self _
  nlinarith [abs_nonneg p, abs_nonneg (log c)]

/-- Modular helper: uniform `H^m` continuity in `cf` of the residual `Fa cf s = graphF(lam, Bhat, 0, Za) - seriesDot`. -/
private lemma approx_series_fa_cont (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m : ℕ} {lamC : ℝ} (hlc : 0 < lamC)
    {C_pw ε_pw ε_Za : ℝ} (hCpw_pos : 0 < C_pw) (hεZa_pos : 0 < ε_Za)
    (hεZa_pw : ε_Za ≤ ε_pw) (hεZa_quarter : ε_Za ≤ 1 / 4)
    (hPW : ∀ {lam₁ lam₂ Bhat δ : ℝ} {Z : ℝ × ℝ → ℝ},
      lamC / 4 ≤ lam₁ → lam₁ ≤ 2 * lamC → lamC / 4 ≤ lam₂ → lam₂ ≤ 2 * lamC →
      |lam₁ - lam₂| ≤ (lamC / 4) / 4 → 0 ≤ δ → δ ≤ ε_pw →
      PerX 1 Z → CmLe P (m + 3) Z δ →
      HmLe 1 P m (fun q => graphF ϱ none P lam₁ Bhat (fun _ => 0) Z q -
        graphF ϱ none P lam₂ 0 (fun _ => 0) Z q)
        (C_pw * (|lam₁ - lam₂| ^ ((1 : ℝ) / 3) + |Bhat|) * δ))
    {se : ℝ} {Za Zdot : ℝ → ℝ × ℝ → ℝ}
    (hZa_per : ∀ s ∈ Icc se 0, PerX 1 (Za s))
    (hZa_cm : ∀ s ∈ Icc se 0, CmLe P (m + 3) (Za s) ε_Za)
    {cn : ℕ → Coeffs} {cf : Coeffs}
    (hcf_J : ∀ s ∈ Icc se 0, lamC / 4 ≤ cf.lam s ∧ cf.lam s ≤ 2 * lamC ∧ |cf.Bhat s| ≤ 1)
    (hcn_J : ∀ k, ∀ s ∈ Icc se 0, lamC / 4 ≤ (cn k).lam s ∧ (cn k).lam s ≤ 2 * lamC ∧ |(cn k).Bhat s| ≤ 1)
    (hcn_tend : Coeffs.Tendsto se cn cf) :
    ∀ ε > 0, ∃ n₀, ∀ k ≥ n₀, ∀ s ∈ Icc se 0,
      HmLe 1 P m (fun p =>
        (graphF ϱ none P ((cn k).lam s) ((cn k).Bhat s) (fun _ => 0) (Za s) p - Zdot s p) -
        (graphF ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) p - Zdot s p)) ε := by
  obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP m
  obtain ⟨C_mul, hCmul_pos, hCmMul⟩ := cmLe_mul hP m
  obtain ⟨C_ext, hCext_pos, hExt⟩ := StripExt.stripExtOp_contDiff_and_bound hP.lo_pos hP.lo_lt_hi (m + 1)
  have hhi_pos : 0 < P.hi := hP.lo_pos.trans hP.lo_lt_hi
  let M_b : ℝ := C_hm * (C_mul * (P.hi + 2) * (C_ext * ε_Za)) + 1
  have hMb_pos : 0 < M_b := by dsimp only [M_b]; positivity
  have hprod_hm : ∀ s ∈ Icc se 0, HmLe 1 P m (fun q => (q.2 + Za s q) * dx (Za s) q) M_b := fun s hs => by
    have hZa_e := hZa_cm s hs
    have hZa_p := hZa_per s hs
    have hy_cm : CmLe P m (fun q : ℝ × ℝ => q.2) (P.hi + 1) := by
      refine ⟨contDiffOn_snd, fun i _ q hq => ?_⟩
      rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_univ_prod_E hP) contDiff_snd.contDiffAt hq]
      cases i with
      | zero => rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; linarith [hq.2.2]
      | succ i' =>
        cases i' with
        | zero =>
          rw [norm_iteratedFDeriv_one]
          have hfd : fderiv ℝ (fun p : ℝ × ℝ => p.2) q = ContinuousLinearMap.snd ℝ ℝ ℝ :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
          rw [hfd]
          have hle : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [Prod.norm_def]
          linarith
        | succ i'' =>
          have h0 : iteratedFDeriv ℝ (i'' + 2) (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) q = 0 := by
            rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
            have h1 : iteratedFDeriv ℝ (i'' + 1) (fderiv ℝ (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ))) q = 0 := by
              have hc : fderiv ℝ (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) = fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ :=
                funext fun _ => (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.fderiv
              rw [hc, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i''), Pi.zero_apply]
            rw [h1]; simp
          change ‖iteratedFDeriv ℝ (i'' + 2) (⇑(ContinuousLinearMap.snd ℝ ℝ ℝ)) q‖ ≤ P.hi + 1
          rw [h0, norm_zero]; linarith
    have hyZ_cm : CmLe P m (fun q => q.2 + Za s q) (P.hi + 2) :=
      cmLe_mono_C (by linarith) (cmLe_add hP hy_cm (cmLe_mono_order (by omega) hZa_e))
    have hZx_cm : CmLe P m (fun q => dx (Za s) q) (C_ext * ε_Za) := by
      have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
        ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc, abs_le, le_abs]
        constructor
        · rintro ⟨h1, h2, h3⟩
          rcases h1 with h1 | h1
          · exact Or.inr ⟨h1, h3⟩
          · exact Or.inl ⟨h2, by linarith⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨Or.inr (by linarith), h1, by linarith [hP.lo_pos, hP.lo_lt_hi]⟩
          · exact ⟨Or.inl h1, by linarith [hP.lo_pos, hP.lo_lt_hi], h2⟩
      let Ze := StripExt.stripExtOp P.lo P.hi hP.lo_pos hP.lo_lt_hi (m + 1) (Za s)
      have hZ1 := cmLe_mono_order (by omega : m + 1 ≤ m + 3) hZa_e
      have hZe := hExt (Za s) ε_Za hεZa_pos.le (by rw [← hE_eq]; exact hZ1.1) (by rw [← hE_eq]; exact hZ1.2)
      have hZe_eq : ∀ q : ℝ × ℝ, q.2 ∈ P.E → Ze q = Za s q := fun q hq =>
        StripExt.stripExtOp_eq_of_mem hP.lo_pos hP.lo_lt_hi (m + 1) (Za s) (by rw [← hE_eq]; exact hq)
      let evL : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
      have hev : ‖evL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
        rw [one_mul]; exact (L.le_opNorm ((1 : ℝ), (0 : ℝ))).trans (by simp [Prod.norm_def])
      have hcd : ContDiff ℝ (m : ℕ) (fun q : ℝ × ℝ => fderiv ℝ Ze q (1, 0)) :=
        evL.contDiff.comp (contDiff_succ_iff_fderiv.1 (hZe.1.of_le (by exact_mod_cast le_rfl))).2.2
      refine cmLe_congr hP (fun q hq => ?_) (cmLe_of_contDiff hP hcd fun i hi q _ => ?_)
      · have h1 := (hZe.1.differentiable (by simp) q).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
        have h3 := (h1.comp_hasDerivAt q.1 h2).deriv
        have hfn : (fun t : ℝ => Ze (t, q.2)) = fun t => Za s (t, q.2) := funext fun t => hZe_eq (t, q.2) hq.2
        dsimp only [dx]; rw [← hfn]; exact h3.symm
      · have hfd_cd : ContDiff ℝ (i : ℕ) (fderiv ℝ Ze) :=
          ((contDiff_succ_iff_fderiv.1 (hZe.1.of_le (by exact_mod_cast le_rfl))).2.2).of_le (Nat.cast_le.2 hi)
        have hcomp := evL.iteratedFDeriv_comp_left (hfd_cd.contDiffAt (x := q)) le_rfl (i := i)
        calc ‖iteratedFDeriv ℝ i (fun p => fderiv ℝ Ze p (1, 0)) q‖
            = ‖evL.compContinuousMultilinearMap (iteratedFDeriv ℝ i (fderiv ℝ Ze) q)‖ := by rw [← hcomp]; rfl
          _ ≤ ‖evL‖ * ‖iteratedFDeriv ℝ i (fderiv ℝ Ze) q‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ 1 * ‖iteratedFDeriv ℝ (i + 1) Ze q‖ := by
              rw [norm_iteratedFDeriv_fderiv]; exact mul_le_mul_of_nonneg_right hev (norm_nonneg _)
          _ ≤ 1 * (C_ext * ε_Za) := mul_le_mul_of_nonneg_left (hZe.2 (i + 1) (by omega) q) zero_le_one
          _ = C_ext * ε_Za := one_mul _
    have hprod_cm := hCmMul _ _ _ _ (by positivity) (by positivity) hyZ_cm hZx_cm
    have hprod_per : PerX 1 (fun q => (q.2 + Za s q) * dx (Za s) q) := fun q => by
      have hZx : dx (Za s) (q.1 + 2 * π * 1, q.2) = dx (Za s) q := by
        dsimp only [dx]
        have hc : (fun x : ℝ => Za s (x + 2 * π * 1, q.2)) = fun x => Za s (x, q.2) := funext fun x => hZa_p (x, q.2)
        have hd := deriv_comp_add_const (f := fun x => Za s (x, q.2)) (2 * π * 1) q.1
        rw [hc] at hd; exact hd.symm
      dsimp only; rw [hZa_p q, hZx]
    have hhm := hHmCm zero_lt_one (by positivity) hprod_per hprod_cm
    rw [Real.sqrt_one, mul_one] at hhm
    exact hmLe_mono_C' hP (by positivity) (by dsimp only [M_b]; linarith) hhm
  intro ε hε
  let η : ℝ := min (min ((lamC / 4) / 4) ((ε / (2 * C_pw * ε_Za + 1)) ^ 3))
    (ε / (2 * (2 * lamC + 1) * M_b))
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨n₀, hn₀⟩ := hcn_tend.2 η hη_pos
  refine ⟨n₀, fun k hk s hs => ?_⟩
  obtain ⟨hdl, _, hdb⟩ := (hn₀ k hk).2 s hs
  have hdl_4 : |(cn k).lam s - cf.lam s| ≤ (lamC / 4) / 4 :=
    hdl.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h1 := hPW (hcn_J k s hs).1 (hcn_J k s hs).2.1 (hcf_J s hs).1 (hcf_J s hs).2.1
    hdl_4 hεZa_pos.le hεZa_pw (hZa_per s hs) (hZa_cm s hs) (Bhat := 0)
  rw [abs_zero, add_zero] at h1
  have h1_le : C_pw * |(cn k).lam s - cf.lam s| ^ ((1 : ℝ) / 3) * ε_Za ≤ ε / 2 := by
    have hdl_cube : |(cn k).lam s - cf.lam s| ≤ (ε / (2 * C_pw * ε_Za + 1)) ^ (3 : ℕ) :=
      hdl.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h13 := Real.rpow_le_rpow (abs_nonneg _) hdl_cube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h13
    calc C_pw * |(cn k).lam s - cf.lam s| ^ ((1 : ℝ) / 3) * ε_Za
        ≤ C_pw * (ε / (2 * C_pw * ε_Za + 1)) * ε_Za :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h13 hCpw_pos.le) hεZa_pos.le
      _ = (2 * C_pw * ε_Za) / (2 * C_pw * ε_Za + 1) * (ε / 2) := by ring
      _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
      _ = ε / 2 := one_mul _
  have h1' := hmLe_mono_C' hP (by positivity) h1_le h1
  have hlamB_diff : |(cn k).lam s * (cn k).Bhat s - cf.lam s * cf.Bhat s| ≤ ε / (2 * M_b) := by
    have hdecomp : (cn k).lam s * (cn k).Bhat s - cf.lam s * cf.Bhat s =
        ((cn k).lam s - cf.lam s) * (cn k).Bhat s + cf.lam s * ((cn k).Bhat s - cf.Bhat s) := by ring
    rw [hdecomp]
    calc |((cn k).lam s - cf.lam s) * (cn k).Bhat s + cf.lam s * ((cn k).Bhat s - cf.Bhat s)|
        ≤ |((cn k).lam s - cf.lam s) * (cn k).Bhat s| + |cf.lam s * ((cn k).Bhat s - cf.Bhat s)| := abs_add_le _ _
      _ = |(cn k).lam s - cf.lam s| * |(cn k).Bhat s| + |cf.lam s| * |(cn k).Bhat s - cf.Bhat s| := by
          rw [abs_mul, abs_mul]
      _ ≤ η * 1 + (2 * lamC) * η := by
          have hcf_abs : |cf.lam s| ≤ 2 * lamC := by
            rw [abs_of_pos (lt_of_lt_of_le (by positivity) (hcf_J s hs).1)]; exact (hcf_J s hs).2.1
          exact add_le_add (mul_le_mul hdl (hcn_J k s hs).2.2 (abs_nonneg _) hη_pos.le)
            (mul_le_mul hcf_abs hdb (abs_nonneg _) (by positivity))
      _ = (2 * lamC + 1) * η := by ring
      _ ≤ (2 * lamC + 1) * (ε / (2 * (2 * lamC + 1) * M_b)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ε / (2 * M_b) := by
          have hne : (2 * lamC + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hne, hMb_pos.ne']
  have h2_raw := HmLe_smul (-((cn k).lam s * (cn k).Bhat s - cf.lam s * cf.Bhat s)) (hprod_hm s hs)
  rw [abs_neg] at h2_raw
  have h2_le : |(cn k).lam s * (cn k).Bhat s - cf.lam s * cf.Bhat s| * M_b ≤ ε / 2 := by
    calc |(cn k).lam s * (cn k).Bhat s - cf.lam s * cf.Bhat s| * M_b
        ≤ (ε / (2 * M_b)) * M_b := mul_le_mul_of_nonneg_right hlamB_diff hMb_pos.le
      _ = ε / 2 := by field_simp [hMb_pos.ne']
  have h2' := hmLe_mono_C' hP (by positivity) h2_le h2_raw
  have hadd := HmLe_add (by positivity) (by positivity) h1' h2'
  rw [add_halves] at hadd
  exact HmLe_congr_E (fun q _ => by
    dsimp only [graphF, graphRHS, graphC, graphA, dx]
    simp only [Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]
    ring) hadd

/-- Modular helper: weighted `H^m` residual bound on `Fa cf` over `𝒥 = [s_e, 0]`. -/
private lemma approx_series_fa_whm (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip)
    {m n A_nat : ℕ} {lv : Level} {lamf lamC A C_Z1 C_fr c_fr C_pw ε_pw : ℝ}
    (hL3 : 3 ≤ lv.L) (hQpos : 0 < lv.Q) (hlc : 0 < lamC) (hCZ1_pos : 0 < C_Z1)
    (hcfr_pos : 0 < c_fr) (hcfr_ge1 : 1 ≤ c_fr) (hCpw_pos : 0 < C_pw)
    (hA_le : A + 1 ≤ (A_nat : ℝ))
    (hlamf_lo : lamC / 2 ≤ lamf) (hlamf_hi : lamf ≤ lamC)
    (hcube_cfr : (4 * C_pw * (C_Z1 + 1)) ^ 3 ≤ c_fr)
    (hq2_le : c_fr * lv.L ^ (C_fr + 3 * max A 0 + 3) ≤ lv.Q)
    (hPW : ∀ {lam₁ lam₂ Bhat δ : ℝ} {Z : ℝ × ℝ → ℝ},
      lamC / 4 ≤ lam₁ → lam₁ ≤ 2 * lamC → lamC / 4 ≤ lam₂ → lam₂ ≤ 2 * lamC →
      |lam₁ - lam₂| ≤ (lamC / 4) / 4 → 0 ≤ δ → δ ≤ ε_pw →
      PerX 1 Z → CmLe P (m + 3) Z δ →
      HmLe 1 P m (fun q => graphF ϱ none P lam₁ Bhat (fun _ => 0) Z q -
        graphF ϱ none P lam₂ 0 (fun _ => 0) Z q)
        (C_pw * (|lam₁ - lam₂| ^ ((1 : ℝ) / 3) + |Bhat|) * δ))
    {Zc : ℕ → ℝ × ℝ → ℝ} {cf : Coeffs}
    (hr_bounds : ∀ s ≤ (0 : ℝ), 0 < lv.r lamf s ∧ lv.r lamf s ≤ (lv.L ^ 22)⁻¹)
    (hZa_per : ∀ s ∈ Icc (lv.se lamf) 0, PerX 1 (seriesSum n Zc (lv.r lamf s)))
    (hZa_cm : ∀ s ∈ Icc (lv.se lamf) 0, CmLe P (m + 3) (seriesSum n Zc (lv.r lamf s)) ((C_Z1 + 1) * lv.r lamf s))
    (hZa_pw : ∀ s ∈ Icc (lv.se lamf) 0, (C_Z1 + 1) * lv.r lamf s ≤ ε_pw)
    (hZc_res : ∀ r : ℝ, 0 < r → r ≤ (lv.L ^ 22)⁻¹ →
      HmLe 1 P (m + 3) (fun a => seriesDot n Zc (lamf * (lv.L ^ 12)⁻¹) r a -
        graphF ϱ none P lamf 0 (fun _ => 0) (seriesSum n Zc r) a) (r / lv.L ^ A_nat))
    (hfr_J : ∀ s ∈ Icc (lv.se lamf) 0,
      |cf.lam s - lamf| + |cf.Bhat s| ≤ lv.L ^ C_fr / lv.Q ∧
      |cf.lam s - lamf| ≤ (lamC / 4) / 4 ∧
      lamC / 4 ≤ cf.lam s ∧ cf.lam s ≤ 2 * lamC) :
    WHmLe 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf))
      (fun s p => graphF ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (seriesSum n Zc (lv.r lamf s)) p -
        seriesDot n Zc (lv.h lamf) (lv.r lamf s) p)
      (lv.L ^ (-A) * lv.r lamf (lv.se lamf)) := by
  have hLpos : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  intro s hs
  obtain ⟨hr_pos, hr_le⟩ := hr_bounds s hs.2
  obtain ⟨hsum_fr, hdl_4, hlo, hhi⟩ := hfr_J s hs
  have hpart1 := hPW (Bhat := cf.Bhat s) hlo hhi (by linarith) (by linarith) hdl_4 (by positivity) (hZa_pw s hs)
    (hZa_per s hs) (hZa_cm s hs)
  have hcoeff1 : C_pw * (|cf.lam s - lamf| ^ ((1 : ℝ) / 3) + |cf.Bhat s|) * ((C_Z1 + 1) * lv.r lamf s) ≤
      (lv.L ^ (-A) / 2) * lv.r lamf s := by
    have hsmall : lv.L ^ C_fr / lv.Q ≤ 1 / (c_fr * lv.L ^ (3 * max A 0 + 3)) := by
      rw [div_le_div_iff₀ hQpos (by positivity), one_mul]
      have heq : lv.L ^ C_fr * (c_fr * lv.L ^ (3 * max A 0 + 3)) = c_fr * lv.L ^ (C_fr + 3 * max A 0 + 3) := by
        rw [mul_left_comm, ← Real.rpow_add hLpos]; ring_nf
      linarith
    have hsmall1 : lv.L ^ C_fr / lv.Q ≤ 1 := hsmall.trans
      (div_le_one_of_le₀ (one_le_mul_of_one_le_of_one_le hcfr_ge1 (Real.one_le_rpow hL1 (by positivity))) (by positivity))
    have hdl_le : |cf.lam s - lamf| ≤ lv.L ^ C_fr / lv.Q := (le_add_of_nonneg_right (abs_nonneg _)).trans hsum_fr
    have hdb_le : |cf.Bhat s| ≤ lv.L ^ C_fr / lv.Q := (le_add_of_nonneg_left (abs_nonneg _)).trans hsum_fr
    have h13_le : (lv.L ^ C_fr / lv.Q) ^ ((1 : ℝ) / 3) ≤ lv.L ^ (-A) / (4 * C_pw * (C_Z1 + 1)) := by
      have hcube : lv.L ^ C_fr / lv.Q ≤ (lv.L ^ (-A) / (4 * C_pw * (C_Z1 + 1))) ^ (3 : ℕ) := by
        have h2 : lv.L ^ (3 * A) ≤ lv.L ^ (3 * max A 0 + 3) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_left A 0])
        have h3 : (4 * C_pw * (C_Z1 + 1)) ^ 3 * lv.L ^ (3 * A) ≤ c_fr * lv.L ^ (3 * max A 0 + 3) :=
          mul_le_mul hcube_cfr h2 (by positivity) hcfr_pos.le
        have h4 : 1 / (c_fr * lv.L ^ (3 * max A 0 + 3)) ≤ (lv.L ^ (-A) / (4 * C_pw * (C_Z1 + 1))) ^ (3 : ℕ) := by
          rw [div_pow, ← Real.rpow_natCast (lv.L ^ (-A)) 3, ← Real.rpow_mul hLpos.le,
            show (-A) * (3 : ℕ) = -(3 * A) by push_cast; ring, Real.rpow_neg hLpos.le,
            div_eq_mul_inv, div_eq_mul_inv, one_mul, ← mul_inv]
          exact inv_anti₀ (by positivity) (by linarith [show (4 * C_pw * (C_Z1 + 1)) ^ 3 * lv.L ^ (3 * A) =
            lv.L ^ (3 * A) * (4 * C_pw * (C_Z1 + 1)) ^ 3 by ring])
        exact hsmall.trans h4
      have hpow13 := Real.rpow_le_rpow (by positivity) hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hpow13
    have hdl13 : |cf.lam s - lamf| ^ ((1 : ℝ) / 3) ≤ (lv.L ^ C_fr / lv.Q) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (abs_nonneg _) hdl_le (by norm_num)
    have hdb13 : |cf.Bhat s| ≤ (lv.L ^ C_fr / lv.Q) ^ ((1 : ℝ) / 3) := by
      have h1 : lv.L ^ C_fr / lv.Q ≤ (lv.L ^ C_fr / lv.Q) ^ ((1 : ℝ) / 3) := by
        conv_lhs => rw [← Real.rpow_one (lv.L ^ C_fr / lv.Q)]
        exact Real.rpow_le_rpow_of_exponent_ge' (by positivity) hsmall1 (by norm_num) (by norm_num)
      exact hdb_le.trans h1
    have hsum13 : |cf.lam s - lamf| ^ ((1 : ℝ) / 3) + |cf.Bhat s| ≤
        2 * (lv.L ^ (-A) / (4 * C_pw * (C_Z1 + 1))) := by linarith
    calc C_pw * (|cf.lam s - lamf| ^ ((1 : ℝ) / 3) + |cf.Bhat s|) * ((C_Z1 + 1) * lv.r lamf s)
        ≤ C_pw * (2 * (lv.L ^ (-A) / (4 * C_pw * (C_Z1 + 1)))) * ((C_Z1 + 1) * lv.r lamf s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum13 hCpw_pos.le) (by positivity)
      _ = (lv.L ^ (-A) / 2) * lv.r lamf s := by field_simp [hCpw_pos.ne']; ring
  have hpart1' := hmLe_mono_C' hP (by positivity) hcoeff1 hpart1
  have hpart2_raw := HmLe_mono_m (by omega : m ≤ m + 3) (hZc_res (lv.r lamf s) hr_pos hr_le)
  have hpart2_neg : HmLe 1 P m (fun p => graphF ϱ none P lamf 0 (fun _ => 0) (seriesSum n Zc (lv.r lamf s)) p -
      seriesDot n Zc (lv.h lamf) (lv.r lamf s) p) (lv.r lamf s / lv.L ^ A_nat) := by
    have h1 := HmLe_smul (-1 : ℝ) hpart2_raw
    rw [abs_neg, abs_one, one_mul] at h1
    exact HmLe_congr_E (fun p _ => by
      have hh_eq : lv.h lamf = lamf * (lv.L ^ 12)⁻¹ := by unfold Level.h; rw [div_eq_mul_inv]
      rw [hh_eq]; ring) h1
  have hcoeff2 : lv.r lamf s / lv.L ^ A_nat ≤ (lv.L ^ (-A) / 2) * lv.r lamf s := by
    have h1 : lv.L ^ (A + 1) ≤ lv.L ^ (A_nat : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hA_le
    rw [Real.rpow_natCast] at h1
    have h2 : 2 * lv.L ^ A ≤ lv.L ^ A_nat := by
      have : 2 * lv.L ^ A ≤ lv.L * lv.L ^ A := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have heq : lv.L * lv.L ^ A = lv.L ^ (A + 1) := by
        calc lv.L * lv.L ^ A = lv.L ^ (1 : ℝ) * lv.L ^ A := by rw [Real.rpow_one]
          _ = lv.L ^ (A + 1) := by rw [← Real.rpow_add hLpos, add_comm]
      linarith
    rw [Real.rpow_neg hLpos.le, div_eq_mul_inv, div_eq_mul_inv]
    have h3 : (lv.L ^ A_nat)⁻¹ ≤ (lv.L ^ A)⁻¹ * (2 : ℝ)⁻¹ := by
      rw [← mul_inv, mul_comm]; exact inv_anti₀ (by positivity) h2
    calc lv.r lamf s * (lv.L ^ A_nat)⁻¹ ≤ lv.r lamf s * ((lv.L ^ A)⁻¹ * (2 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 hr_pos.le
      _ = (lv.L ^ A)⁻¹ * (2 : ℝ)⁻¹ * lv.r lamf s := by ring
  have hpart2' := hmLe_mono_C' hP (by positivity) hcoeff2 hpart2_neg
  have hadd := HmLe_add (by positivity) (by positivity) hpart1' hpart2'
  have hring : lv.L ^ (-A) / 2 * lv.r lamf s + lv.L ^ (-A) / 2 * lv.r lamf s =
      lv.L ^ (-A) * lv.r lamf (lv.se lamf) * lv.Omega lamf (lv.se lamf) s := by
    rw [mul_assoc, ← Nonlinear.r_eq_re_mul_Omega lv lamf s]; ring
  rw [hring] at hadd
  exact HmLe_congr_E (fun p _ => by ring) hadd

private lemma continuousOn_slice_and_meas {a b : ℝ} {E : Set ℝ} {F : ℝ → ℝ × ℝ → ℝ}
    (hF : ContinuousOn (fun x : ℝ × (ℝ × ℝ) => F x.1 x.2) (Icc a b ×ˢ (univ ×ˢ E))) :
    (∀ s ∈ Icc a b, ContinuousOn (F s) (univ ×ˢ E)) ∧
    (∀ p : ℝ × ℝ, p.2 ∈ E → AEStronglyMeasurable (fun s => F s p) (volume.restrict (Icc a b))) :=
  ⟨fun _ hs => hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hq => Set.mem_prod.mpr ⟨hs, hq⟩,
   fun _ hp => (hF.comp (continuous_id.prodMk continuous_const).continuousOn
     fun _ hs => Set.mem_prod.mpr ⟨hs, Set.mem_prod.mpr ⟨trivial, hp⟩⟩).aestronglyMeasurable measurableSet_Icc⟩

/-- **Approximate series & residual package on `𝒥 = [s_e, 0]` (`sqg.tex` §11.4, lines 2206–2212):**
Builds `Z^a(s) = seriesSum n Zc (r(s))` and `F_a cf s = graphF(lam s, Bhat s, 0, Z^a s) - seriesDot(r(s))`,
verifying `LateRef.OK` for `Z^a`, the weighted `H^m` residual bound `≤ L^{-A} r_e`, oddness, FTC,
and uniform `H^m` continuity in `cf`. -/
private theorem pure_wave_approx_series (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr : ℝ) (hcr : 0 < cr) (m : ℕ) (hm : 8 ≤ m)
    {C_Z1 L₀_Z1 : ℝ} (hCZ1_pos : 0 < C_Z1)
    (hZ1_bd : ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀_Z1 ≤ L → Tuned S L lamf q Pv →
      CmLe S.P (m + 3) (Z1 S lamf (L ^ 12)⁻¹ q Pv) C_Z1)
    (A : ℝ) :
    ∃ C_ma L₀_ser : ℝ, 0 < C_ma ∧ 3 ≤ L₀_ser ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ),
        L₀_ser ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        ∃ (n : ℕ) (Zc : ℕ → ℝ × ℝ → ℝ),
          let Za : ℝ → ℝ × ℝ → ℝ := fun s p => seriesSum n Zc (lv.r lamf s) p
          let Fa : Coeffs → ℝ → ℝ × ℝ → ℝ := fun cf s p =>
            graphF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) p -
              seriesDot n Zc (lv.h lamf) (lv.r lamf s) p
          (∀ s ∈ Icc (lv.se lamf) 0,
            PerX 1 (Za s) ∧ OddGraph (Za s) ∧
            CmLe S.P (m + 3) (Za s) ((C_Z1 + 1) * lv.r lamf s) ∧
            CmLe S.P (m + 2) (fun p => Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
              (C_ma * (lv.r lamf s ^ 2 + lv.r lamf s ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2)) ∧
            CmLe S.P (m + 2) (fun p => Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
              (lv.r lamf s / lv.L ^ 18)) ∧
          ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Za a.1 a.2) (Icc (lv.se lamf) 0 ×ˢ (univ ×ˢ S.P.E)) ∧
          ContinuousOn (fun a : ℝ × (ℝ × ℝ) => dx (Za a.1) a.2) (Icc (lv.se lamf) 0 ×ˢ (univ ×ˢ S.P.E)) ∧
          HmContOn 1 S.P (m - 1) (Icc (lv.se lamf) 0) Za ∧
          (∀ s₁ s₂ p,
            IntervalIntegrable (fun σ => seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) volume s₁ s₂ ∧
            Za s₂ p - Za s₁ p = ∫ σ in s₁..s₂, seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) ∧
          (∀ cf : Coeffs, cf.OK cr Cr lv lamf →
            cf.s0 < lv.se lamf ∧ ContinuousOn cf.lam (Icc cf.s0 0) ∧
            (∀ s ∈ Icc (lv.se lamf) 0,
              |cf.lam s - lamf| + |cf.Bhat s| ≤ 1 / lv.L ^ 28 ∧
              S.lamC / 4 ≤ cf.lam s ∧ cf.lam s ≤ 2 * S.lamC ∧ |cf.Bhat s| ≤ 1) ∧
            (⟨none, cf.lam, cf.Bhat, fun _ _ => 0, Za, fun _ _ => 0⟩ : LateRef).OK
              1 S.P m (Icc (lv.se lamf) 0) lv lamf (max C_Z1 1) 0 ∧
            Src 1 S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Fa cf) ∧
            WHmLe 1 S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Fa cf)
              (lv.L ^ (-A) * lv.r lamf (lv.se lamf)) ∧
            (∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → Fa cf s (-p) = -Fa cf s p)) ∧
          (∀ (cn : ℕ → Coeffs) (cf : Coeffs),
            (∀ k, (cn k).OK cr Cr lv lamf) → cf.OK cr Cr lv lamf →
            Coeffs.Tendsto (lv.se lamf) cn cf →
            ∀ ε > 0, ∃ n₀, ∀ k ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
              HmLe 1 S.P m (fun p => Fa (cn k) s p - Fa cf s p) ε) := by
  have hP := hS.strip
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  let A_nat : ℕ := max 1 (Nat.ceil A) + 2
  have hA_le : A + 1 ≤ (A_nat : ℝ) := by
    have h1 : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    have h2 : (Nat.ceil A : ℝ) ≤ (max 1 (Nat.ceil A) : ℝ) := by exact_mod_cast le_max_right 1 (Nat.ceil A)
    dsimp only [A_nat]; push_cast; linarith
  obtain ⟨n, Cb, C_ma_raw, L₀_s, hSer⟩ := SQG.series ϱ hS (m + 3) A_nat
  let C_ma : ℝ := max C_ma_raw 1
  have hCma_pos : 0 < C_ma := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨L₀_ref, _, hRef⟩ := Nonlinear.pure_wave_approx_ref C_ma
  obtain ⟨C_fr, L₀_fr, hFreeze⟩ := Coeffs.freeze cr Cr (S.lamC / 2) S.lamC hcr (half_pos hlc) 14
  obtain ⟨L₀_S, _, hSbd⟩ := Terminal.level_S_bound hS 1 zero_lt_one
  obtain ⟨C_pw, ε_pw, hCpw_pos, hεpw_pos, hPW⟩ :=
    graphF_lam_Bhat_diff_hmLe ϱ hP m (by omega) (lam_lo := S.lamC / 4) (lam_hi := 2 * S.lamC)
      (by positivity) (by linarith)
  obtain ⟨ε_gf, _, hεgf_pos, _, hGF_jc⟩ := graphF_joint_continuousOn ϱ hP
  obtain ⟨ε_gv, hεgv_pos, hGV_odd⟩ :=
    graphVel_tendsto_of_cmLe ϱ hP hm (Λ := max (2 * S.lamC) (max (4 / S.lamC) 2))
      (le_trans (by norm_num) (le_max_right _ _ |>.trans (le_max_right _ _)))
  let lam_hi : ℝ := max 1 (2 * S.lamC)
  have hlamhi_ge1 : 1 ≤ lam_hi := le_max_left _ _
  let ε_Za : ℝ := min (min ε_pw (ε_gf / (2 * lam_hi ^ 3))) (min ε_gv (min (S.P.lo / 2) (1 / 4)))
  have hεZa_pos : 0 < ε_Za := lt_min (lt_min hεpw_pos (div_pos hεgf_pos (by positivity)))
    (lt_min hεgv_pos (lt_min (div_pos hP.lo_pos (by norm_num)) (by norm_num)))
  let c_fr : ℝ := max (1 / min (S.lamC / 16) 1) ((4 * C_pw * (C_Z1 + 1)) ^ 3 + 1)
  have hcfr_pos : 0 < c_fr := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨L₀_q1, _, hQ1⟩ := L_rpow_le_Q_div (C_fr + 28) c_fr hcfr_pos
  obtain ⟨L₀_q2, _, hQ2⟩ := L_rpow_le_Q_div (C_fr + 3 * max A 0 + 3) c_fr hcfr_pos
  let L_Za : ℝ := (C_Z1 + 1) / ε_Za + 1
  let L₀_ser : ℝ := max (max (max 3 L₀_Z1) (max L₀_s L₀_ref))
    (max (max L₀_fr L₀_S) (max (max L₀_q1 L₀_q2) L_Za))
  refine ⟨C_ma, L₀_ser, hCma_pos, (le_max_left 3 L₀_Z1).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun lv lamf q Pv hL hlv hT => ?_⟩
  have hL3 : 3 ≤ lv.L := ((le_max_left 3 L₀_Z1).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_Z1 : L₀_Z1 ≤ lv.L := ((le_max_right 3 L₀_Z1).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_s : L₀_s ≤ lv.L := ((le_max_left L₀_s L₀_ref).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_ref : L₀_ref ≤ lv.L := ((le_max_right L₀_s L₀_ref).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_fr : L₀_fr ≤ lv.L := ((le_max_left L₀_fr L₀_S).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_S : L₀_S ≤ lv.L := ((le_max_right L₀_fr L₀_S).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_q1 : L₀_q1 ≤ lv.L := ((le_max_left L₀_q1 L₀_q2).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
  have hL_q2 : L₀_q2 ≤ lv.L := ((le_max_right L₀_q1 L₀_q2).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
  have hL_Za : L_Za ≤ lv.L := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hQpos : 0 < lv.Q := by rw [hlv.Q_eq]; exact exp_pos _
  have hlamf_lo : S.lamC / 2 ≤ lamf := hT.near
  have hlamf_hi : lamf ≤ S.lamC := hT.lt.le
  have hlamf_pos : 0 < lamf := by linarith
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have hS_le : lv.S lamf ≤ lv.L ^ (14 : ℝ) := by
    have h1 := (hSbd lv lamf q Pv hL_S hlv.Q_eq hT).2.2.2.2
    have h2 : lv.L ^ (12 + 1 : ℝ) ≤ lv.L ^ (14 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    exact h1.trans h2
  have hZ1_cm : CmLe S.P (m + 3) (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) C_Z1 := hZ1_bd lv.L lamf q Pv hL_Z1 hT
  obtain ⟨Zc, hZc1, hZc_all, _, hZc_est⟩ := hSer lv.L lamf q Pv hL_s hT
  have hZc_per : ∀ j, PerX 1 (Zc j) := fun j => perX_of_trigPolyX (hZc_all j).2.2
  have hZc_odd : ∀ j, OddGraph (Zc j) := fun j => (hZc_all j).2.1
  have hZc_sm : ∀ j, SmoothBdd S.P (Zc j) := fun j => (hZc_all j).1
  let Za : ℝ → ℝ × ℝ → ℝ := fun s p => seriesSum n Zc (lv.r lamf s) p
  let Fa : Coeffs → ℝ → ℝ × ℝ → ℝ := fun cf s p =>
    graphF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) p -
      seriesDot n Zc (lv.h lamf) (lv.r lamf s) p
  have hr_bounds : ∀ s ≤ (0 : ℝ), 0 < lv.r lamf s ∧ lv.r lamf s ≤ (lv.L ^ 22)⁻¹ := fun s hs => by
    unfold Level.r
    refine ⟨by positivity, ?_⟩
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hh_pos.le hs))
  have hZa_bounds : ∀ s ∈ Icc (lv.se lamf) 0,
      PerX 1 (Za s) ∧ OddGraph (Za s) ∧
      CmLe S.P (m + 3) (Za s) ((C_Z1 + 1) * lv.r lamf s) ∧
      CmLe S.P (m + 2) (fun p => Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (C_ma * (lv.r lamf s ^ 2 + lv.r lamf s ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2)) ∧
      CmLe S.P (m + 2) (fun p => Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (lv.r lamf s / lv.L ^ 18) ∧
      CmLe S.P (m + 3) (Za s) ε_Za := fun s hs => by
    obtain ⟨hr_pos, hr_le⟩ := hr_bounds s hs.2
    obtain ⟨hdiff_m3, _⟩ := hZc_est (lv.r lamf s) hr_pos hr_le
    have hdiff_Z1 : CmLe S.P (m + 3) (fun p => Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (C_ma * (lv.r lamf s ^ 2 + lv.r lamf s ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2)) := by
      have hrew : lv.r lamf s ^ 2 + lv.r lamf s ^ 3 * (lv.L ^ 12) ^ 2 =
          lv.r lamf s ^ 2 + lv.r lamf s ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2 := by field_simp
      refine cmLe_mono_C (mul_le_mul_of_nonneg_right (le_max_left C_ma_raw 1) (by positivity)) ?_
      rw [← hrew]
      exact cmLe_congr hP (fun p hp => by dsimp only [Za]; rw [hZc1 p hp.2]) hdiff_m3
    have href_s := hRef lv lamf s hL_ref hlamf_pos hs.2
    have hdiff_18 : CmLe S.P (m + 3) (fun p => Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (lv.r lamf s / lv.L ^ 18) := cmLe_mono_C href_s.1 hdiff_Z1
    have hrZ1_cm : CmLe S.P (m + 3) (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
        (C_Z1 * lv.r lamf s) := by
      have h1 := cmLe_const_mul hP (t := lv.r lamf s) hZ1_cm
      rw [abs_of_pos hr_pos, mul_comm] at h1; exact h1
    have hZa_cm : CmLe S.P (m + 3) (Za s) ((C_Z1 + 1) * lv.r lamf s) := by
      have hadd := cmLe_add hP hrZ1_cm hdiff_18
      have h1 : C_Z1 * lv.r lamf s + lv.r lamf s / lv.L ^ 18 ≤ (C_Z1 + 1) * lv.r lamf s := by
        have hdiv : lv.r lamf s / lv.L ^ 18 ≤ lv.r lamf s := div_le_self hr_pos.le (one_le_pow₀ hL1)
        linarith
      exact cmLe_mono_C h1 (cmLe_congr hP (fun p _ => by ring) hadd)
    have hZa_eps : CmLe S.P (m + 3) (Za s) ε_Za := by
      refine cmLe_mono_C ?_ hZa_cm
      have hL22 : lv.L ≤ lv.L ^ 22 := by
        calc lv.L = lv.L ^ 1 := (pow_one _).symm
          _ ≤ lv.L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
      have h1 : (C_Z1 + 1) * lv.r lamf s ≤ (C_Z1 + 1) / lv.L := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hr_le.trans (inv_anti₀ hLpos hL22)) (by positivity)
      have h2 : (C_Z1 + 1) / lv.L ≤ ε_Za := by
        rw [div_le_iff₀ hLpos]
        have : (C_Z1 + 1) / ε_Za ≤ lv.L := by dsimp only [L_Za] at hL_Za; linarith
        rwa [div_le_iff₀ hεZa_pos, mul_comm] at this
      exact h1.trans h2
    exact ⟨seriesSum_perX hZc_per _, seriesSum_odd hZc_odd _, hZa_cm,
      cmLe_mono_order (by omega) hdiff_Z1, cmLe_mono_order (by omega) hdiff_18, hZa_eps⟩
  obtain ⟨hZa_jc, hZa_dx_jc, hZdot_jc, hZa_hc⟩ :=
    seriesSum_joint_props hP lv lamf n hZc_sm hZc_per (m - 1) (lv.se lamf)
  -- Helper for any `cf.OK`: frozen bounds on `𝒥` + `cf.s0 < se` + `ContinuousOn cf.lam (Icc cf.s0 0)`
  have hcf_freeze_J : ∀ cf : Coeffs, cf.OK cr Cr lv lamf →
      cf.s0 < lv.se lamf ∧ ContinuousOn cf.lam (Icc cf.s0 0) ∧
      ∀ s ∈ Icc (lv.se lamf) 0,
        |cf.lam s - lamf| + |cf.Bhat s| ≤ lv.L ^ C_fr / lv.Q ∧
        |cf.lam s - lamf| + |cf.Bhat s| ≤ 1 / lv.L ^ 28 ∧
        |cf.lam s - lamf| + |cf.Bhat s| ≤ min (S.lamC / 16) 1 ∧
        S.lamC / 4 ≤ cf.lam s ∧ cf.lam s ≤ 2 * S.lamC ∧ |cf.Bhat s| ≤ 1 := by
    intro cf hcf
    obtain ⟨_, hlam_c, hlam_bd⟩ := coeffs_lam_bounds hcr hlamf_pos hLpos hlv hcf
    obtain ⟨hfr_s, _, _, hcf_s0_lt⟩ := hFreeze lv lamf cf hL_fr hlv hlamf_lo hlamf_hi hcf
    have hs0_lt_se : cf.s0 < lv.se lamf := by linarith [Real.rpow_pos_of_pos hLpos (14 : ℝ)]
    have hq1_le : c_fr * lv.L ^ (C_fr + 28) ≤ lv.Q := hQ1 lv hL_q1 hlv
    refine ⟨hs0_lt_se, hlam_c, fun s hs => ?_⟩
    have hsI : s ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
    have hwin : -(lv.L ^ (14 : ℝ)) ≤ s := by have : lv.se lamf = -lv.S lamf := rfl; linarith [hS_le, hs.1]
    have h0 := hfr_s s hsI hwin
    have hlam_s_pos : 0 < cf.lam s := lt_of_lt_of_le hlamf_pos (hlam_bd s hsI).1
    have hl_pos : 0 < lv.l := by rw [hlv.l_eq]; positivity
    have heta_nn : 0 ≤ cf.eta s * cf.lam s :=
      mul_nonneg ((by positivity : (0 : ℝ) ≤ cr * √(cf.lam s) / (lv.Q * lv.l ^ 11)).trans (hcf.eta_bd s hsI).1) hlam_s_pos.le
    have hsum_fr : |cf.lam s - lamf| + |cf.Bhat s| ≤ lv.L ^ C_fr / lv.Q := by linarith [abs_nonneg (cf.B s)]
    have hL28_div : lv.L ^ C_fr / lv.Q ≤ 1 / (c_fr * lv.L ^ 28) := by
      rw [div_le_div_iff₀ hQpos (by positivity), one_mul]
      have heq : lv.L ^ C_fr * (c_fr * lv.L ^ 28) = c_fr * lv.L ^ (C_fr + 28) := by
        rw [← Real.rpow_natCast lv.L 28, mul_left_comm, ← Real.rpow_add hLpos]; push_cast; ring_nf
      linarith
    have hcfr_ge1 : 1 ≤ c_fr :=
      le_trans (by linarith [show (0 : ℝ) ≤ (4 * C_pw * (C_Z1 + 1)) ^ 3 by positivity]) (le_max_right _ _)
    have h28 : |cf.lam s - lamf| + |cf.Bhat s| ≤ 1 / lv.L ^ 28 :=
      hsum_fr.trans (hL28_div.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (le_mul_of_one_le_left (by positivity) hcfr_ge1)))
    have hmin : |cf.lam s - lamf| + |cf.Bhat s| ≤ min (S.lamC / 16) 1 := by
      have h1 : 1 / min (S.lamC / 16) 1 ≤ c_fr := le_max_left _ _
      have h2 : 1 / (c_fr * lv.L ^ 28) ≤ 1 / c_fr :=
        div_le_div_of_nonneg_left zero_le_one hcfr_pos (le_mul_of_one_le_right hcfr_pos.le (one_le_pow₀ hL1))
      have hmpos : 0 < min (S.lamC / 16) 1 := lt_min (by positivity) zero_lt_one
      have h3 : 1 / c_fr ≤ min (S.lamC / 16) 1 := by
        rw [div_le_iff₀ hcfr_pos]; rwa [div_le_iff₀ hmpos, mul_comm] at h1
      exact hsum_fr.trans (hL28_div.trans (h2.trans h3))
    have hdl := abs_sub_le_iff.1 ((le_add_of_nonneg_right (abs_nonneg _)).trans (hmin.trans (min_le_left _ _)))
    have hdb := (le_add_of_nonneg_left (abs_nonneg _)).trans (hmin.trans (min_le_right _ _))
    exact ⟨hsum_fr, h28, hmin, by linarith, by linarith, hdb⟩
  refine ⟨n, Zc,
    fun s hs => ⟨(hZa_bounds s hs).1, (hZa_bounds s hs).2.1, (hZa_bounds s hs).2.2.1,
      (hZa_bounds s hs).2.2.2.1, (hZa_bounds s hs).2.2.2.2.1⟩,
    hZa_jc, hZa_dx_jc, hZa_hc,
    fun s₁ s₂ p => seriesSum_ftc lv lamf n Zc s₁ s₂ p, ?_, ?_⟩
  · intro cf hcf
    obtain ⟨hs0_lt_se, hlam_c, hfr_J⟩ := hcf_freeze_J cf hcf
    have hq2_le : c_fr * lv.L ^ (C_fr + 3 * max A 0 + 3) ≤ lv.Q := hQ2 lv hL_q2 hlv
    have hlam_cJ : ContinuousOn cf.lam (Icc (lv.se lamf) 0) :=
      hlam_c.mono (Icc_subset_Icc_left hs0_lt_se.le)
    have hBhat_cJ : ContinuousOn cf.Bhat (Icc (lv.se lamf) 0) :=
      hcf.Bhat_cont.mono (Icc_subset_Icc_left hs0_lt_se.le)
    have hrf_ok : (⟨none, cf.lam, cf.Bhat, fun _ _ => 0, Za, fun _ _ => 0⟩ : LateRef).OK
        1 S.P m (Icc (lv.se lamf) 0) lv lamf (max C_Z1 1) 0 := by
      refine ⟨trivial, ?_, ?_, ?_, ?_⟩
      · refine ⟨fun s p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p,
          fun s p => Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p, fun s hs => ?_⟩
        obtain ⟨hr_pos, hr_le⟩ := hr_bounds s hs.2
        have href_s := hRef lv lamf s hL_ref hlamf_pos hs.2
        have h40_28 : 1 / lv.L ^ 40 ≤ 1 / lv.L ^ 28 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_right₀ hL1 (by norm_num))
        refine ⟨fun p _ => by ring, ?_, ?_, ?_, ?_⟩
        · refine ⟨fun y => -(lv.r lamf s * (waveFre S lamf (lv.L ^ 12)⁻¹ q Pv y)),
            fun y => lv.r lamf s * (waveFim S lamf (lv.L ^ 12)⁻¹ q Pv y), fun p => ?_⟩
          unfold Z1; ring
        · have h1 := cmLe_const_mul hP (t := lv.r lamf s) (cmLe_mono_order (by omega : m + 2 ≤ m + 3) hZ1_cm)
          rw [abs_of_pos hr_pos] at h1
          refine cmLe_mono_C ?_ h1
          calc lv.r lamf s * C_Z1 ≤ (lv.L ^ 22)⁻¹ * max C_Z1 1 :=
                mul_le_mul hr_le (le_max_left _ _) hCZ1_pos.le (by positivity)
            _ = max C_Z1 1 / lv.L ^ 22 := by ring
        · intro p
          have hZa_p := (hZa_bounds s hs).1 p
          have hZ1_p : Z1 S lamf (lv.L ^ 12)⁻¹ q Pv (p.1 + 2 * π * 1, p.2) =
              Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p := by
            unfold Z1; rw [mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
          simp only [Nat.cast_one]
          change Za s (p.1 + 2 * π * 1, p.2) - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv (p.1 + 2 * π * 1, p.2) =
            Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p
          rw [hZa_p, hZ1_p]
        · exact cmLe_mono_C (href_s.2.trans h40_28) (hZa_bounds s hs).2.2.2.2.1
      · intro s hs
        exact ⟨fun _ => rfl, 0, fieldCmLe_zero' le_rfl, by rw [add_zero]; exact (hfr_J s hs).2.1⟩
      · intro s _
        exact ⟨fun _ => rfl, contDiffOn_const, HmLe_zero_fun _ _ _ _⟩
      · refine ⟨hlam_cJ.aestronglyMeasurable measurableSet_Icc, hBhat_cJ.aestronglyMeasurable measurableSet_Icc,
          fun p => ⟨?_, aestronglyMeasurable_const, aestronglyMeasurable_const⟩⟩
        have hc : Continuous (fun s => Za s p) := by
          unfold Za seriesSum
          exact continuous_finset_sum' _ fun j _ =>
            ((level_r_continuous lv lamf).pow j).mul continuous_const
        exact hc.aestronglyMeasurable
    have hFa_whm : WHmLe 1 S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Fa cf)
        (lv.L ^ (-A) * lv.r lamf (lv.se lamf)) := by
      have hcfr_ge1 : 1 ≤ c_fr :=
        le_trans (by linarith [show (0 : ℝ) ≤ (4 * C_pw * (C_Z1 + 1)) ^ 3 by positivity]) (le_max_right _ _)
      have hcube_cfr : (4 * C_pw * (C_Z1 + 1)) ^ 3 ≤ c_fr := le_trans (by linarith) (le_max_right _ _)
      have hZa_pw : ∀ s ∈ Icc (lv.se lamf) 0, (C_Z1 + 1) * lv.r lamf s ≤ ε_pw := fun s hs => by
        obtain ⟨_, hr_le⟩ := hr_bounds s hs.2
        have hL22 : lv.L ≤ lv.L ^ 22 := by
          calc lv.L = lv.L ^ 1 := (pow_one _).symm
            _ ≤ lv.L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
        have h1 : (C_Z1 + 1) * lv.r lamf s ≤ (C_Z1 + 1) / lv.L := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (hr_le.trans (inv_anti₀ hLpos hL22)) (by positivity)
        have h2 : (C_Z1 + 1) / lv.L ≤ ε_Za := by
          rw [div_le_iff₀ hLpos]
          have : (C_Z1 + 1) / ε_Za ≤ lv.L := by dsimp only [L_Za] at hL_Za; linarith
          rwa [div_le_iff₀ hεZa_pos, mul_comm] at this
        exact h1.trans (h2.trans ((min_le_left _ _).trans (min_le_left _ _)))
      exact approx_series_fa_whm ϱ hP hL3 hQpos hlc hCZ1_pos hcfr_pos hcfr_ge1 hCpw_pos hA_le
        hlamf_lo hlamf_hi hcube_cfr hq2_le hPW hr_bounds
        (fun s hs => (hZa_bounds s hs).1) (fun s hs => (hZa_bounds s hs).2.2.1) hZa_pw
        (fun r hr1 hr2 => (hZc_est r hr1 hr2).2)
        (fun s hs => ⟨(hfr_J s hs).1,
          ((le_add_of_nonneg_right (abs_nonneg _)).trans ((hfr_J s hs).2.2.1.trans (min_le_left _ _))).trans (by linarith),
          (hfr_J s hs).2.2.2.1, (hfr_J s hs).2.2.2.2.1⟩)
    have hGF_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
        graphF ϱ none S.P (cf.lam a.1) (cf.Bhat a.1) (fun _ => 0) (Za a.1) a.2)
        (Icc (lv.se lamf) 0 ×ˢ (univ ×ˢ S.P.E)) := by
      have hδ_le : lam_hi ^ 3 * ε_Za ≤ ε_gf := by
        have h1 : ε_Za ≤ ε_gf / (2 * lam_hi ^ 3) := (min_le_left _ _).trans (min_le_right _ _)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ lam_hi ^ 3)
        have hne : lam_hi ^ 3 ≠ 0 := by positivity
        have h3 : lam_hi ^ 3 * (ε_gf / (2 * lam_hi ^ 3)) = ε_gf / 2 := by field_simp [hne]
        linarith
      exact hGF_jc (I := Icc (lv.se lamf) 0) (k := none) (lam_lo := S.lamC / 4) (lam_hi := lam_hi)
        (δ := ε_Za) (lam := cf.lam) (Bhat := cf.Bhat) (Φ := fun _ _ => 0) (W := Za)
        trivial (by positivity) hlamhi_ge1 hεZa_pos.le hδ_le hlam_cJ hBhat_cJ
        (fun s hs => ⟨(hfr_J s hs).2.2.2.1, (hfr_J s hs).2.2.2.2.1.trans (le_max_right _ _)⟩)
        continuousOn_const hZa_jc hZa_dx_jc (fun s hs => cmLe_mono_order (by omega) (hZa_bounds s hs).2.2.2.2.2)
    have hFa_jc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Fa cf a.1 a.2) (Icc (lv.se lamf) 0 ×ˢ (univ ×ˢ S.P.E)) :=
      hGF_c.sub hZdot_jc
    obtain ⟨hFa_cont, hFa_meas⟩ := continuousOn_slice_and_meas (F := Fa cf) hFa_jc
    have hFa_src : Src 1 S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (Fa cf) := by
      refine ⟨fun s hs p => ?_, hFa_cont, hFa_meas, ⟨_, hFa_whm⟩⟩
      have hlp : 0 < cf.lam s := lt_of_lt_of_le (by positivity) (hfr_J s hs).2.2.2.1
      have hZa_p := (hZa_bounds s hs).1
      have hZtr : (fun q : ℝ × ℝ => Za s (q.1 + 2 * π * 1, q.2)) = Za s := funext fun q => hZa_p q
      have hv := graphVel_translateX ϱ none S.P hlp.ne' (Za s) (2 * π * 1) p
      rw [hZtr] at hv
      have hZx : deriv (fun x => Za s (x, p.2)) (p.1 + 2 * π * 1) = deriv (fun x => Za s (x, p.2)) p.1 := by
        have hc : (fun x : ℝ => Za s (x + 2 * π * 1, p.2)) = fun x => Za s (x, p.2) := funext fun x => hZa_p (x, p.2)
        have hd := deriv_comp_add_const (f := fun x => Za s (x, p.2)) (2 * π * 1) p.1
        rw [hc] at hd; exact hd.symm
      have hdot_p := seriesDot_perX (n := n) hZc_per (lv.h lamf) (lv.r lamf s) p
      simp only [Nat.cast_one]
      change graphF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) (p.1 + 2 * π * 1, p.2) -
          seriesDot n Zc (lv.h lamf) (lv.r lamf s) (p.1 + 2 * π * 1, p.2) =
        graphF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) p -
          seriesDot n Zc (lv.h lamf) (lv.r lamf s) p
      rw [hdot_p]
      dsimp only [graphF, graphRHS, graphC, graphA, graphVel] at hv ⊢
      rw [← hv, hZa_p p, hZx]
    have hFa_odd : ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E → Fa cf s (-p) = -Fa cf s p := by
      intro s hs p hp
      have hZa_ok : GraphOK S.P (Za s) :=
        graphOK_of_cmLe_small' hP (m := m + 3) (by omega) hεZa_pos.le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          (by linarith [show ε_Za ≤ 1 / 4 from (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))])
          (hZa_bounds s hs).2.2.2.2.2
      have hconv : (none : Option ℝ) = none → ∃ v, Tendsto (fun d : ℝ => Kd ϱ d (physScalar S.P (cf.lam s) (Za s))
          (p.1 / cf.lam s, p.2 + Za s p)) atTop (𝓝 v) := fun _ => by
        let Λ0 : ℝ := max (2 * S.lamC) (max (4 / S.lamC) 2)
        have hΛ0_inv : Λ0⁻¹ ≤ cf.lam s := by
          have h1 : 4 / S.lamC ≤ Λ0 := (le_max_left _ _).trans (le_max_right _ _)
          have h2 : Λ0⁻¹ ≤ (4 / S.lamC)⁻¹ := inv_anti₀ (by positivity) h1
          have h3 : (4 / S.lamC)⁻¹ = S.lamC / 4 := by field_simp
          exact h2.trans (h3.le.trans (hfr_J s hs).2.2.2.1)
        have hΛ0_hi : cf.lam s ≤ Λ0 := (hfr_J s hs).2.2.2.2.1.trans (le_max_left _ _)
        exact hGV_odd le_rfl hΛ0_inv hΛ0_hi (hZa_bounds s hs).1
          (cmLe_mono_C ((min_le_right _ _).trans (min_le_left _ _))
            (cmLe_mono_order (by omega) (hZa_bounds s hs).2.2.2.2.2)) p hp
      have hgf_odd := graphF_odd ϱ none hP (lam := cf.lam s) (Bhat := cf.Bhat s) (Φ := fun _ => 0)
        (fun _ => neg_zero.symm) hZa_ok (hZa_bounds s hs).2.1 p hconv
      have hdot_odd := seriesDot_odd (n := n) hZc_odd (lv.h lamf) (lv.r lamf s) p
      dsimp only [Fa]; rw [hgf_odd, hdot_odd]; ring
    exact ⟨hs0_lt_se, hlam_c,
      fun s hs => ⟨(hfr_J s hs).2.1, (hfr_J s hs).2.2.2.1, (hfr_J s hs).2.2.2.2.1, (hfr_J s hs).2.2.2.2.2⟩,
      hrf_ok, hFa_src, hFa_whm, hFa_odd⟩
  · intro cn cf hcn hcf hcn_tend
    exact approx_series_fa_cont ϱ hP hlc hCpw_pos hεZa_pos
      ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      hPW (fun s hs => (hZa_bounds s hs).1) (fun s hs => (hZa_bounds s hs).2.2.2.2.2)
      (fun s hs => let h := (hcf_freeze_J cf hcf).2.2 s hs; ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
      (fun k s hs => let h := (hcf_freeze_J (cn k) (hcn k)).2.2 s hs; ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
      hcn_tend

/-! ## Section 2: Step 2 (`𝒥`-iteration via `terminal_empty_Ap_family`) -/

/-- Decode a weighted curve `w ∈ C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))` back to `g(s) = Ω(s) w(s)`. -/
private def decodeLate (lv : Level) (lamf : ℝ) {P : Profile} {m : ℕ} (hse : lv.se lamf ≤ 0)
    (w : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  lv.Omega lamf (lv.se lamf) s * cylHmRep (w (Set.projIcc (lv.se lamf) 0 hse s)) p

private lemma decodeLate_hmContOn {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 3 ≤ m)
    (lv : Level) (lamf : ℝ) (hse : lv.se lamf ≤ 0)
    (w : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))) :
    HmContOn 1 P (m - 1) (Icc (lv.se lamf) 0) (decodeLate lv lamf hse w) := by
  have hrep_hc : HmContOn 1 P (m - 1) (Icc (lv.se lamf) 0)
      (fun s => cylHmRep (w (Set.projIcc (lv.se lamf) 0 hse s))) := by
    intro s₁ _ ε hε
    have hc := (w.continuous.comp (continuous_projIcc (h := hse))).continuousAt (x := s₁)
    rw [Metric.continuousAt_iff] at hc
    obtain ⟨δ, hδ, h⟩ := hc ε hε
    refine ⟨δ, hδ, fun s _ hlt => ?_⟩
    have hlt' : ‖w (Set.projIcc (lv.se lamf) 0 hse s) - w (Set.projIcc (lv.se lamf) 0 hse s₁)‖ ≤ ε := by
      simpa [dist_eq_norm] using (h hlt).le
    exact hmLe_mono_C' hP (norm_nonneg _) hlt' (cylHmRep_hmLe_sub le_rfl hP (by omega) _ _)
  exact hmContOn_smul_continuousOn zero_lt_one hP (norm_nonneg w)
    (level_Omega_continuous lv lamf).continuousOn
    (fun s _ => hmLe_mono_C' hP (norm_nonneg _) (ContinuousMap.norm_coe_le_norm w _)
      (cylHmRep_spec le_rfl hP (by omega) _).2.2.2.2) hrep_hc

private lemma decodeLate_slice_bounds {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m)
    {C_sob3 C_sob1 : ℝ}
    (hSob3 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A →
      HmLe (N : ℝ) P (3 + 2) f A → CmLe P 3 (sobolevRep N P f) (C_sob3 * A))
    (hSob1 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A →
      HmLe (N : ℝ) P (1 + 2) f A → CmLe P 1 (sobolevRep N P f) (C_sob1 * A))
    {lv : Level} {lamf b_J : ℝ} (hse : lv.se lamf ≤ 0) (hh_pos : 0 < lv.h lamf) (hbJ_pos : 0 < b_J)
    {w : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))}
    (hw : ∀ τ : Icc (lv.se lamf) 0, HmLe 1 P m (cylHmRep (w τ)) b_J)
    {s : ℝ} (hs : s ∈ Icc (lv.se lamf) 0) :
    let MΩ := lv.Omega lamf (lv.se lamf) 0
    HmGraph 1 P m (decodeLate lv lamf hse w s) (b_J * lv.Omega lamf (lv.se lamf) s) ∧
    HmGraph 1 P m (decodeLate lv lamf hse w s) (MΩ * b_J) ∧
    CmLe P 3 (decodeLate lv lamf hse w s) (C_sob3 * (MΩ * b_J)) := by
  have hOm_pos : 0 < lv.Omega lamf (lv.se lamf) s := exp_pos _
  have hOm_le : lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
  have hMΩ_pos : 0 < lv.Omega lamf (lv.se lamf) 0 := exp_pos _
  let τ : Icc (lv.se lamf) 0 := Set.projIcc (lv.se lamf) 0 hse s
  have hspec := cylHmRep_spec le_rfl hP (by omega : 2 ≤ m - 1) (w τ)
  have hper : PerX 1 (decodeLate lv lamf hse w s) := fun q => by
    have hp := hspec.1 q; simp only [Nat.cast_one] at hp
    dsimp only [decodeLate]; rw [hp]
  have hcont : ContinuousOn (decodeLate lv lamf hse w s) (univ ×ˢ P.E) :=
    continuousOn_const.mul hspec.2.1
  have hhm_Om : HmLe 1 P m (decodeLate lv lamf hse w s) (b_J * lv.Omega lamf (lv.se lamf) s) := by
    have h1 := HmLe_smul (lv.Omega lamf (lv.se lamf) s) (hw τ)
    rw [abs_of_pos hOm_pos, mul_comm] at h1; exact h1
  have hhm_M : HmLe 1 P m (decodeLate lv lamf hse w s) (lv.Omega lamf (lv.se lamf) 0 * b_J) :=
    hmLe_mono_C' hP (mul_nonneg hbJ_pos.le hOm_pos.le)
      (by rw [mul_comm b_J]; exact mul_le_mul_of_nonneg_right hOm_le hbJ_pos.le) hhm_Om
  have hrep_eq := sobolevRep_eq_of_continuousOn le_rfl hP (mul_nonneg hMΩ_pos.le hbJ_pos.le) hper hcont
    (HmLe_mono_m (by omega : 2 ≤ m) hhm_M)
  have hcm1 := hSob1 1 (decodeLate lv lamf hse w s) (lv.Omega lamf (lv.se lamf) 0 * b_J) le_rfl
    (mul_nonneg hMΩ_pos.le hbJ_pos.le) (HmLe_mono_m (by omega : 3 ≤ m) hhm_M)
  have hcm3 := hSob3 1 (decodeLate lv lamf hse w s) (lv.Omega lamf (lv.se lamf) 0 * b_J) le_rfl
    (mul_nonneg hMΩ_pos.le hbJ_pos.le) (HmLe_mono_m (by omega : 5 ≤ m) hhm_M)
  have hc1 : ContDiffOn ℝ 1 (decodeLate lv lamf hse w s) (univ ×ˢ P.E) := hcm1.1.congr hrep_eq.symm
  have hcm3' : CmLe P 3 (decodeLate lv lamf hse w s) (C_sob3 * (lv.Omega lamf (lv.se lamf) 0 * b_J)) :=
    cmLe_congr hP (fun q hq => hrep_eq hq) hcm3
  exact ⟨⟨hper, hc1, hhm_Om⟩, ⟨hper, hc1, hhm_M⟩, hcm3'⟩

private lemma decodeLate_unif_tendsto {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m)
    {lv : Level} {lamf : ℝ} (hse : lv.se lamf ≤ 0) (hh_pos : 0 < lv.h lamf)
    {wn : ℕ → C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))}
    {w : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))}
    (hwn_tend : Tendsto wn atTop (𝓝 w)) :
    ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
      HmLe 1 P (m - 1) (fun p => decodeLate lv lamf hse (wn n) s p - decodeLate lv lamf hse w s p) ε := by
  have hMΩ_pos : 0 < lv.Omega lamf (lv.se lamf) 0 := exp_pos _
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := (contCyl_tendsto_iff.1 hwn_tend) (ε / lv.Omega lamf (lv.se lamf) 0) (by positivity)
  refine ⟨n₀, fun n hn s hs => ?_⟩
  have hOm_pos : 0 < lv.Omega lamf (lv.se lamf) s := exp_pos _
  have hOm_le : lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
  have hτ : Set.projIcc (lv.se lamf) 0 hse s = ⟨s, hs⟩ := Set.projIcc_of_mem hse hs
  have h1 : HmLe 1 P (m - 1) (fun p => cylHmRep (wn n ⟨s, hs⟩) p - cylHmRep (w ⟨s, hs⟩) p)
      (ε / lv.Omega lamf (lv.se lamf) 0) :=
    hmLe_mono_C' hP (norm_nonneg _) (hn₀ n hn ⟨s, hs⟩)
      (cylHmRep_hmLe_sub le_rfl hP (by omega) _ _)
  have h2 := HmLe_smul (lv.Omega lamf (lv.se lamf) s) h1
  rw [abs_of_pos hOm_pos] at h2
  have hle : lv.Omega lamf (lv.se lamf) s * (ε / lv.Omega lamf (lv.se lamf) 0) ≤ ε := by
    calc lv.Omega lamf (lv.se lamf) s * (ε / lv.Omega lamf (lv.se lamf) 0)
        ≤ lv.Omega lamf (lv.se lamf) 0 * (ε / lv.Omega lamf (lv.se lamf) 0) :=
          mul_le_mul_of_nonneg_right hOm_le (by positivity)
      _ = ε := by field_simp [hMΩ_pos.ne']
  refine hmLe_mono_C' hP (mul_nonneg hOm_pos.le (by positivity)) hle (HmLe_congr_E (fun p _ => ?_) h2)
  dsimp only [decodeLate]; rw [hτ]; ring

/-- Perturbed transport coefficient on `𝒥` masked to `P.E`. -/
private def lateCr (ϱ : GevreyBump) (lv : Level) (lamf : ℝ) {P : Profile} {m : ℕ}
    (hse : lv.se lamf ≤ 0) (cf : Coeffs) (Za : ℝ → ℝ × ℝ → ℝ)
    (w : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))) (s : ℝ) : ℝ × ℝ → ℝ :=
  maskE P (transportCoeff ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s)
    (decodeLate lv lamf hse w s))

/-- Perturbed `LateRef` on `𝒥`. -/
private def lateRf (ϱ : GevreyBump) (lv : Level) (lamf : ℝ) {P : Profile} {m : ℕ}
    (hse : lv.se lamf ≤ 0) (cf : Coeffs) (Za : ℝ → ℝ × ℝ → ℝ)
    (w : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))) : LateRef :=
  ⟨none, cf.lam, cf.Bhat, fun _ _ => 0, Za, lateCr ϱ lv lamf hse cf Za w⟩

/-- Perturbed nonlinear source on `𝒥`: `F_a + maskE (quadQ(Z^a, g))` inside `𝒥`, `0` outside. -/
private def lateF (ϱ : GevreyBump) (lv : Level) (lamf : ℝ) {P : Profile} {m : ℕ}
    (hse : lv.se lamf ≤ 0) (cf : Coeffs) (Za Fa : ℝ → ℝ × ℝ → ℝ)
    (w : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))) (s : ℝ) (p : ℝ × ℝ) : ℝ :=
  if s ∈ Icc (lv.se lamf) 0 then
    Fa s p + maskE P (quadQ ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s)
      (decodeLate lv lamf hse w s)) p
  else 0

/-- Helper 1 for Step 2: `lateRf w` is `LateRef.OK` at `L^{-Pm_t}` and `lateF w` is `Src`
with weighted `H^m` bound `d₀_J + C_qb * MΩ * b_J ^ 2`. -/
private lemma late_rfF_ok (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m)
    {lv : Level} {lamf Λ C₀_pw Pm_t C_qb ε_qb b_J d₀_J C_sob3 C_sob1 : ℝ}
    (hse : lv.se lamf ≤ 0) (hLpos : 0 < lv.L) (hh_pos : 0 < lv.h lamf) (hΛ : 1 ≤ Λ)
    (hbJ_pos : 0 < b_J) (hd0_nn : 0 ≤ d₀_J) (hCqb_nn : 0 ≤ C_qb)
    (hMb_qb : lv.Omega lamf (lv.se lamf) 0 * b_J ≤ ε_qb)
    (hCr_Pm : C_qb * (lv.Omega lamf (lv.se lamf) 0 * b_J) ≤ lv.L ^ (-Pm_t))
    (hSob3 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A →
      HmLe (N : ℝ) P (3 + 2) f A → CmLe P 3 (sobolevRep N P f) (C_sob3 * A))
    (hSob1 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A →
      HmLe (N : ℝ) P (1 + 2) f A → CmLe P 1 (sobolevRep N P f) (C_sob1 * A))
    {d_qb ε_sp d_sp ε_tc d_tc ε_mq d_mq M_az ε_az d_az : ℝ}
    (hQB : ∀ (N lam Bhat : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z f : ℝ × ℝ → ℝ) (η : ℝ),
      1 ≤ N → KindOK d_qb k → RefOK P m Λ ε_qb N lam Bhat Φ Z →
      0 ≤ η → η ≤ ε_qb → HmGraph N P m f η →
      HmLe N P m (transportCoeff ϱ k P lam Bhat Φ Z f) (C_qb * η) ∧
      HmLe N P m (quadQ ϱ k P lam Bhat Φ Z f) (C_qb * η ^ 2))
    (hSp : ∀ {N : ℕ} {k : Option ℝ} {lam lam_hi Bhat : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z u : ℝ × ℝ → ℝ},
      1 ≤ N → KindOK d_sp k → 0 < lam → 1 ≤ lam_hi → lam ≤ lam_hi →
      ContDiff ℝ 2 Φ → PerX N Z → PerX N u →
      CmLe P 3 Z (ε_sp / (2 * lam_hi ^ 3)) → ContDiffOn ℝ 1 u (univ ×ˢ P.E) →
      CmLe P 3 u (ε_sp / (2 * lam_hi ^ 3)) →
      ContDiffOn ℝ 1 (graphAZ ϱ k P lam Bhat Φ Z) (univ ×ˢ P.E) →
      ContinuousOn (transportCoeff ϱ k P lam Bhat Φ Z u) (univ ×ˢ P.E) ∧
      ContinuousOn (quadQ ϱ k P lam Bhat Φ Z u) (univ ×ˢ P.E))
    (hMeasTc : ∀ {N : ℕ} {k : Option ℝ} {a b lam_lo lam_hi M_u : ℝ}
      {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ},
      1 ≤ N → KindOK d_tc k → 0 < lam_lo → 1 ≤ lam_hi → 0 ≤ M_u →
      ContinuousOn lam (Icc a b) → ContinuousOn Bhat (Icc a b) →
      (∀ s ∈ Icc a b, lam_lo ≤ lam s ∧ lam s ≤ lam_hi) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc a b ×ˢ univ) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc a b ×ˢ (univ ×ˢ P.E)) →
      (∀ s ∈ Icc a b, CmLe P 3 (Z s) (ε_tc / (2 * lam_hi ^ 3))) →
      (∀ s ∈ Icc a b, HmGraph N P m (u s) M_u ∧ CmLe P 3 (u s) (ε_tc / (2 * lam_hi ^ 3))) →
      HmContOn N P (m - 1) (Icc a b) u →
      ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        AEStronglyMeasurable (fun s => transportCoeff ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p)
          (volume.restrict (Icc a b)))
    (hMeasQ : ∀ {N : ℕ} {k : Option ℝ} {se : ℝ}
      {lam Bhat : ℝ → ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {Z u : ℝ → ℝ × ℝ → ℝ} {M_u : ℝ},
      1 ≤ N → KindOK d_mq k → se ≤ 0 → 0 ≤ M_u →
      ContinuousOn lam (Icc se 0) → ContinuousOn Bhat (Icc se 0) →
      (∀ s ∈ Icc se 0, Λ⁻¹ ≤ lam s ∧ lam s ≤ Λ ∧ |Bhat s| ≤ Λ ∧
        PerX N (Φ s) ∧ FieldCmLe (m + 2) (Φ s) Λ ∧ PerX N (Z s) ∧ CmLe P (m + 2) (Z s) ε_mq) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Φ x.1 x.2) (Icc se 0 ×ˢ univ) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => Z x.1 x.2) (Icc se 0 ×ˢ (univ ×ˢ P.E)) →
      ContinuousOn (fun x : ℝ × (ℝ × ℝ) => dx (Z x.1) x.2) (Icc se 0 ×ˢ (univ ×ˢ P.E)) →
      (∀ s ∈ Icc se 0, HmGraph N P m (u s) M_u ∧ CmLe P 3 (u s) ε_mq) →
      HmContOn N P (m - 1) (Icc se 0) u →
      ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        AEStronglyMeasurable (fun s => quadQ ϱ k P (lam s) (Bhat s) (Φ s) (Z s) (u s) p)
          (volume.restrict (Icc se 0)))
    (hAz : ∀ {N lam Bhat : ℝ} {k : Option ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {Z : ℝ × ℝ → ℝ},
      1 ≤ N → KindOK d_az k → Λ⁻¹ ≤ lam → lam ≤ Λ → |Bhat| ≤ Λ →
      PerX N Z → CmLe P (m + 2) Z ε_az → FieldCmLe (m + 2) Φ Λ →
      CmLe P m (fun q => lam * graphAZ ϱ k P lam Bhat Φ Z q) M_az)
    {cf : Coeffs} {Za Fa : ℝ → ℝ × ℝ → ℝ} {w : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))}
    (hlam_c : ContinuousOn cf.lam (Icc (lv.se lamf) 0))
    (hBhat_c : ContinuousOn cf.Bhat (Icc (lv.se lamf) 0))
    (hcf_bd : ∀ s ∈ Icc (lv.se lamf) 0, Λ⁻¹ ≤ cf.lam s ∧ cf.lam s ≤ Λ ∧ |cf.Bhat s| ≤ Λ)
    (hZa_per : ∀ s ∈ Icc (lv.se lamf) 0, PerX 1 (Za s))
    (hZa_cm : ∀ s ∈ Icc (lv.se lamf) 0,
      CmLe P (m + 2) (Za s) (min (min ε_qb ε_mq) (min ε_az (min (ε_sp / (2 * Λ ^ 3)) (ε_tc / (2 * Λ ^ 3))))))
    (hZa_jc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Za a.1 a.2) (Icc (lv.se lamf) 0 ×ˢ (univ ×ˢ P.E)))
    (hZa_dx_jc : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => dx (Za a.1) a.2) (Icc (lv.se lamf) 0 ×ˢ (univ ×ˢ P.E)))
    (hrf0_ok : (⟨none, cf.lam, cf.Bhat, fun _ _ => 0, Za, fun _ _ => 0⟩ : LateRef).OK
      1 P m (Icc (lv.se lamf) 0) lv lamf C₀_pw 0)
    (hFa_src : Src 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) Fa)
    (hFa_whm : WHmLe 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) Fa d₀_J)
    (hg_cm3_le : C_sob3 * (lv.Omega lamf (lv.se lamf) 0 * b_J) ≤
      min ε_mq (min (ε_sp / (2 * Λ ^ 3)) (ε_tc / (2 * Λ ^ 3))))
    (hw : ∀ τ : Icc (lv.se lamf) 0, HmLe 1 P m (cylHmRep (w τ)) b_J) :
    (lateRf ϱ lv lamf hse cf Za w).OK 1 P m (Icc (lv.se lamf) 0) lv lamf C₀_pw (lv.L ^ (-Pm_t)) ∧
    Src 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (lateF ϱ lv lamf hse cf Za Fa w) ∧
    WHmLe 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (lateF ϱ lv lamf hse cf Za Fa w)
      (d₀_J + C_qb * lv.Omega lamf (lv.se lamf) 0 * b_J ^ 2) := by
  have hΛ_pos : 0 < Λ := by linarith
  have hMΩ_pos : 0 < lv.Omega lamf (lv.se lamf) 0 := exp_pos _
  have hOm_pos : ∀ s, 0 < lv.Omega lamf (lv.se lamf) s := fun _ => exp_pos _
  have hOm_le : ∀ s ∈ Icc (lv.se lamf) 0, lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 :=
    fun s hs => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
  have hgw_hc := decodeLate_hmContOn hP (by omega) lv lamf hse w
  have hΦ0_cm : FieldCmLe (m + 2) (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) Λ := fieldCmLe_zero' hΛ_pos.le
  have hslice : ∀ s ∈ Icc (lv.se lamf) 0,
      HmGraph 1 P m (lateCr ϱ lv lamf hse cf Za w s) (lv.L ^ (-Pm_t)) ∧
      HmLe 1 P m (lateF ϱ lv lamf hse cf Za Fa w s)
        ((d₀_J + C_qb * lv.Omega lamf (lv.se lamf) 0 * b_J ^ 2) * lv.Omega lamf (lv.se lamf) s) ∧
      PerX 1 (lateF ϱ lv lamf hse cf Za Fa w s) ∧
      ContinuousOn (lateF ϱ lv lamf hse cf Za Fa w s) (univ ×ˢ P.E) := by
    intro s hs
    obtain ⟨hlo, hhi, hBh⟩ := hcf_bd s hs
    have hlam_pos : 0 < cf.lam s := lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo
    obtain ⟨hg_om, hg_M, hg_cm3⟩ := decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hw hs
    have href : RefOK P m Λ ε_qb 1 (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) :=
      ⟨hlo, hhi, hBh, hΦ0_cm, fun _ => rfl, hZa_per s hs,
        cmLe_mono_C ((min_le_left _ _).trans (min_le_left _ _)) (hZa_cm s hs)⟩
    have hη_nn : 0 ≤ b_J * lv.Omega lamf (lv.se lamf) s := mul_nonneg hbJ_pos.le (hOm_pos s).le
    have hη_le : b_J * lv.Omega lamf (lv.se lamf) s ≤ ε_qb :=
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hOm_le s hs) hbJ_pos.le :
        b_J * lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 * b_J).trans hMb_qb
    have hqb := hQB 1 (cf.lam s) (cf.Bhat s) none (fun _ => 0) (Za s) (decodeLate lv lamf hse w s)
      (b_J * lv.Omega lamf (lv.se lamf) s) le_rfl trivial href hη_nn hη_le hg_om
    have htc_hm : HmLe 1 P m (transportCoeff ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s)
        (decodeLate lv lamf hse w s)) (lv.L ^ (-Pm_t)) := by
      refine hmLe_mono_C' hP (mul_nonneg hCqb_nn hη_nn) ?_ hqb.1
      have h1 : b_J * lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 * b_J := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hOm_le s hs) hbJ_pos.le
      exact (mul_le_mul_of_nonneg_left h1 hCqb_nn).trans hCr_Pm
    have hqq_hm : HmLe 1 P m (quadQ ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s)
        (decodeLate lv lamf hse w s))
        (C_qb * lv.Omega lamf (lv.se lamf) 0 * b_J ^ 2 * lv.Omega lamf (lv.se lamf) s) := by
      refine hmLe_mono_C' hP (mul_nonneg hCqb_nn (sq_nonneg _)) ?_ hqb.2
      calc C_qb * (b_J * lv.Omega lamf (lv.se lamf) s) ^ 2
          = (C_qb * lv.Omega lamf (lv.se lamf) s * b_J ^ 2) * lv.Omega lamf (lv.se lamf) s := by ring
        _ ≤ (C_qb * lv.Omega lamf (lv.se lamf) 0 * b_J ^ 2) * lv.Omega lamf (lv.se lamf) s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hOm_le s hs) hCqb_nn) (sq_nonneg b_J)) (hOm_pos s).le
    have htc_per := transportCoeff_perX_spatial ϱ none P (lam := cf.lam s) (Bhat := cf.Bhat s)
      (Φ := fun _ => 0) (Z := Za s) (fun _ => rfl) (hZa_per s hs) hg_M.per
    have hqq_per := quadQ_perX_spatial ϱ none P (lam := cf.lam s) (Bhat := cf.Bhat s)
      (Φ := fun _ => 0) (Z := Za s) (fun _ => rfl) (hZa_per s hs) hg_M.per
    have hAZ_c1 : ContDiffOn ℝ 1 (graphAZ ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s)) (univ ×ˢ P.E) := by
      have hlamAZ := hAz (k := none) le_rfl trivial hlo hhi hBh (hZa_per s hs)
        (cmLe_mono_C ((min_le_right _ _).trans (min_le_left _ _)) (hZa_cm s hs)) hΦ0_cm
      have h1 : ContDiffOn ℝ 1 (fun q => (cf.lam s)⁻¹ * (cf.lam s *
          graphAZ ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) q)) (univ ×ˢ P.E) :=
        contDiffOn_const.mul (hlamAZ.1.of_le (by exact_mod_cast (by omega : 1 ≤ m)))
      exact h1.congr fun q _ => by field_simp [hlam_pos.ne']
    have hsp_pair := hSp (N := 1) (k := none) (lam := cf.lam s) (lam_hi := Λ) (Bhat := cf.Bhat s)
      (Φ := fun _ => 0) (Z := Za s) (u := decodeLate lv lamf hse w s)
      le_rfl trivial hlam_pos hΛ hhi contDiff_const (hZa_per s hs) hg_M.per
      (cmLe_mono_order (by omega) (cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (hZa_cm s hs)))
      hg_M.c1 (cmLe_mono_C (hg_cm3_le.trans ((min_le_right _ _).trans (min_le_left _ _))) hg_cm3) hAZ_c1
    have hF_hm : HmLe 1 P m (lateF ϱ lv lamf hse cf Za Fa w s)
        ((d₀_J + C_qb * lv.Omega lamf (lv.se lamf) 0 * b_J ^ 2) * lv.Omega lamf (lv.se lamf) s) := by
      have hnn2 : 0 ≤ C_qb * lv.Omega lamf (lv.se lamf) 0 * b_J ^ 2 * lv.Omega lamf (lv.se lamf) s :=
        mul_nonneg (mul_nonneg (mul_nonneg hCqb_nn hMΩ_pos.le) (sq_nonneg b_J)) (hOm_pos s).le
      have hadd := HmLe_add (mul_nonneg hd0_nn (hOm_pos s).le) hnn2
        (hFa_whm s hs) (maskE_hmLe hqq_hm)
      rw [← add_mul] at hadd
      exact HmLe_congr_E (fun q _ => by dsimp only [lateF]; simp only [hs, ↓reduceIte]) hadd
    refine ⟨maskE_hmGraph_of_continuousOn le_rfl hP (by omega) (Real.rpow_pos_of_pos hLpos _).le htc_per hsp_pair.1 htc_hm,
      hF_hm, fun q => by
        have h1 := hFa_src.per s hs q; simp only [Nat.cast_one] at h1
        have h2 := maskE_perX (P := P) hqq_per q
        dsimp only [lateF]; simp only [hs, ↓reduceIte]
        change Fa s (q.1 + 2 * π * 1, q.2) + maskE P _ (q.1 + 2 * π * 1, q.2) = Fa s q + maskE P _ q
        rw [h1, h2],
      by
        have heq : EqOn (lateF ϱ lv lamf hse cf Za Fa w s)
            (fun q => Fa s q + quadQ ϱ none P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s)
              (decodeLate lv lamf hse w s) q) (univ ×ˢ P.E) := fun q hq => by
          dsimp only [lateF]; simp only [hs, ↓reduceIte, maskE_eq_of_mem hq.2]
        exact ((hFa_src.cont s hs).add hsp_pair.2).congr heq⟩
  have hcr_meas : ∀ p : ℝ × ℝ,
      AEStronglyMeasurable (fun s => lateCr ϱ lv lamf hse cf Za w s p) (volume.restrict (Icc (lv.se lamf) 0)) := by
    intro p
    by_cases hp : p.2 ∈ P.E
    · have hm_tc := hMeasTc (N := 1) (k := none) (a := lv.se lamf) (b := 0)
        (lam_lo := Λ⁻¹) (lam_hi := Λ) (M_u := lv.Omega lamf (lv.se lamf) 0 * b_J)
        (lam := cf.lam) (Bhat := cf.Bhat) (Φ := fun _ _ => 0) (Z := Za) (u := decodeLate lv lamf hse w)
        le_rfl trivial (inv_pos.2 hΛ_pos) hΛ (mul_nonneg hMΩ_pos.le hbJ_pos.le) hlam_c hBhat_c
        (fun s hs => ⟨(hcf_bd s hs).1, (hcf_bd s hs).2.1⟩) continuousOn_const hZa_jc
        (fun s hs => cmLe_mono_order (by omega)
          (cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (hZa_cm s hs)))
        (fun s hs => ⟨(decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hw hs).2.1,
          cmLe_mono_C (hg_cm3_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
            (decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hw hs).2.2⟩)
        hgw_hc p hp
      exact hm_tc.congr (Eventually.of_forall fun s => (maskE_eq_of_mem hp).symm)
    · exact aestronglyMeasurable_const.congr (Eventually.of_forall fun s =>
        (maskE_eq_zero_of_not_mem hp).symm)
  have hF_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => lateF ϱ lv lamf hse cf Za Fa w s p) (volume.restrict (Icc (lv.se lamf) 0)) := fun p hp => by
    have hm_qq := hMeasQ (N := 1) (k := none) (se := lv.se lamf)
      (lam := cf.lam) (Bhat := cf.Bhat) (Φ := fun _ _ => 0) (Z := Za) (u := decodeLate lv lamf hse w)
      (M_u := lv.Omega lamf (lv.se lamf) 0 * b_J)
      le_rfl trivial hse (mul_nonneg hMΩ_pos.le hbJ_pos.le) hlam_c hBhat_c
      (fun s hs => ⟨(hcf_bd s hs).1, (hcf_bd s hs).2.1, (hcf_bd s hs).2.2,
        fun _ => rfl, hΦ0_cm, hZa_per s hs,
        cmLe_mono_C ((min_le_left _ _).trans (min_le_right _ _)) (hZa_cm s hs)⟩)
      continuousOn_const hZa_jc hZa_dx_jc
      (fun s hs => ⟨(decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hw hs).2.1,
        cmLe_mono_C (hg_cm3_le.trans (min_le_left _ _))
          (decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hw hs).2.2⟩)
      hgw_hc p hp
    exact ((hFa_src.meas p hp).add hm_qq).congr (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => by
      dsimp only [lateF]; simp only [hs, ↓reduceIte, maskE_eq_of_mem hp]; rfl)
  refine ⟨⟨hrf0_ok.kind, hrf0_ok.split, hrf0_ok.coef, fun s hs => (hslice s hs).1,
      ⟨hrf0_ok.meas.1, hrf0_ok.meas.2.1, fun p => ⟨(hrf0_ok.meas.2.2 p).1, hcr_meas p, (hrf0_ok.meas.2.2 p).2.2⟩⟩⟩,
    ⟨fun s hs => by simpa using (hslice s hs).2.2.1, fun s hs => (hslice s hs).2.2.2, hF_meas,
      ⟨_, fun s hs => (hslice s hs).2.1⟩⟩,
    fun s hs => (hslice s hs).2.1⟩

/-- Helper 2 for Step 2: `ΔF` admissibility and weighted `H^{m-1}` bound for the `1/2`-contraction on `𝒥`. -/
private lemma late_contr_ΔF (ϱ : GevreyBump) {P : Profile} (hP : P.IsStrip) {m : ℕ} (hm : 8 ≤ m)
    {lv : Level} {lamf Λ C₀_pw Pm_t C_qd ε_qd b_J C_mul C_sob1 : ℝ}
    (hse : lv.se lamf ≤ 0) (hh_pos : 0 < lv.h lamf) (hΛ : 1 ≤ Λ)
    (hbJ_pos : 0 < b_J) (hCmul_pos : 0 < C_mul) (hCqd_nn : 0 ≤ C_qd)
    (hMb_qd : lv.Omega lamf (lv.se lamf) 0 * b_J ≤ ε_qd)
    (hMulHm : ∀ {f g : ℝ × ℝ → ℝ} {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      HmLe 1 P (m - 1) f A → HmLe 1 P (m - 1) g B → HmLe 1 P (m - 1) (fun q => f q * g q) (C_mul * A * B))
    (hSob1 : ∀ (N : ℕ) (f : ℝ × ℝ → ℝ) (A : ℝ), 1 ≤ N → 0 ≤ A →
      HmLe (N : ℝ) P (1 + 2) f A → CmLe P 1 (sobolevRep N P f) (C_sob1 * A))
    {d_qd : ℝ}
    (hQD : ∀ (N lam Bhat : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z f g : ℝ × ℝ → ℝ) (η ζ : ℝ),
      1 ≤ N → KindOK d_qd k → RefOK P m Λ ε_qd N lam Bhat Φ Z →
      0 ≤ η → η ≤ ε_qd → 0 ≤ ζ → HmGraph N P m f η → HmGraph N P m g η →
      HmLe N P (m - 1) (fun q => f q - g q) ζ →
      HmLe N P (m - 1) (fun q => transportCoeff ϱ k P lam Bhat Φ Z f q -
        transportCoeff ϱ k P lam Bhat Φ Z g q) (C_qd * ζ) ∧
      HmLe N P (m - 1) (fun q => quadQ ϱ k P lam Bhat Φ Z f q -
        quadQ ϱ k P lam Bhat Φ Z g q) (C_qd * η * ζ))
    {cf : Coeffs} {Za Fa : ℝ → ℝ × ℝ → ℝ} {u v : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))}
    {vv : ℝ → ℝ × ℝ → ℝ}
    (hcf_bd : ∀ s ∈ Icc (lv.se lamf) 0, Λ⁻¹ ≤ cf.lam s ∧ cf.lam s ≤ Λ ∧ |cf.Bhat s| ≤ Λ)
    (hZa_per : ∀ s ∈ Icc (lv.se lamf) 0, PerX 1 (Za s))
    (hZa_qd : ∀ s ∈ Icc (lv.se lamf) 0, CmLe P (m + 2) (Za s) ε_qd)
    (hgu_b : ∀ s ∈ Icc (lv.se lamf) 0, HmGraph 1 P m (decodeLate lv lamf hse u s) (b_J * lv.Omega lamf (lv.se lamf) s))
    (hgv_b : ∀ s ∈ Icc (lv.se lamf) 0, HmGraph 1 P m (decodeLate lv lamf hse v s) (b_J * lv.Omega lamf (lv.se lamf) s))
    (hrf_u : (lateRf ϱ lv lamf hse cf Za u).OK 1 P m (Icc (lv.se lamf) 0) lv lamf C₀_pw (lv.L ^ (-Pm_t)))
    (hrf_v : (lateRf ϱ lv lamf hse cf Za v).OK 1 P m (Icc (lv.se lamf) 0) lv lamf C₀_pw (lv.L ^ (-Pm_t)))
    (hFu_src : Src 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (lateF ϱ lv lamf hse cf Za Fa u))
    (hFv_src : Src 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (lateF ϱ lv lamf hse cf Za Fa v))
    (hv_src : Src 1 P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) vv)
    (hv_hc : HmContOn 1 P (m - 1) (Icc (lv.se lamf) 0) vv)
    (hv_whm : WHmLe 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) vv b_J) :
    let ΔF : ℝ → ℝ × ℝ → ℝ := fun s p =>
      (lateF ϱ lv lamf hse cf Za Fa u s p - lateF ϱ lv lamf hse cf Za Fa v s p) -
        ((lateRf ϱ lv lamf hse cf Za u).cr s p - (lateRf ϱ lv lamf hse cf Za v).cr s p) * dx (vv s) p
    Src 1 P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) ΔF ∧
    WHmLe 1 P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) ΔF
      ((1 + C_mul) * C_qd * lv.Omega lamf (lv.se lamf) 0 * b_J * ‖u - v‖) := by
  have hΛ_pos : 0 < Λ := by linarith
  have hMΩ_pos : 0 < lv.Omega lamf (lv.se lamf) 0 := exp_pos _
  have hOm_pos : ∀ s, 0 < lv.Omega lamf (lv.se lamf) s := fun _ => exp_pos _
  have hOm_le : ∀ s ∈ Icc (lv.se lamf) 0, lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 :=
    fun s hs => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
  have hΦ0_cm : FieldCmLe (m + 2) (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) Λ := fieldCmLe_zero' hΛ_pos.le
  set ζ : ℝ := ‖u - v‖
  have hζ_nn : 0 ≤ ζ := norm_nonneg _
  dsimp only
  let ΔF : ℝ → ℝ × ℝ → ℝ := fun s p =>
    (lateF ϱ lv lamf hse cf Za Fa u s p - lateF ϱ lv lamf hse cf Za Fa v s p) -
      ((lateRf ϱ lv lamf hse cf Za u).cr s p - (lateRf ϱ lv lamf hse cf Za v).cr s p) * dx (vv s) p
  have hv_c1 : ∀ s ∈ Icc (lv.se lamf) 0,
      ContDiffOn ℝ 1 (vv s) (univ ×ˢ P.E) ∧ HmLe 1 P m (vv s) (lv.Omega lamf (lv.se lamf) 0 * b_J) := fun s hs => by
    have hv_b : HmLe 1 P m (vv s) (lv.Omega lamf (lv.se lamf) 0 * b_J) :=
      hmLe_mono_C' hP (mul_nonneg hbJ_pos.le (hOm_pos s).le)
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hOm_le s hs) hbJ_pos.le) (hv_whm s hs)
    have hs1 := hSob1 1 (vv s) (lv.Omega lamf (lv.se lamf) 0 * b_J) le_rfl (by positivity)
      (HmLe_mono_m (by omega : 3 ≤ m) hv_b)
    have heq := sobolevRep_eq_of_continuousOn le_rfl hP (by positivity) (hv_src.per s hs) (hv_src.cont s hs)
      (HmLe_mono_m (by omega : 2 ≤ m) hv_b)
    exact ⟨hs1.1.congr heq.symm, hv_b⟩
  have hΔF_whm : WHmLe 1 P (m - 1) (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) ΔF
      ((1 + C_mul) * C_qd * lv.Omega lamf (lv.se lamf) 0 * b_J * ζ) := by
    intro s hs
    obtain ⟨hlo, hhi, hBh⟩ := hcf_bd s hs
    have hτ : Set.projIcc (lv.se lamf) 0 hse s = ⟨s, hs⟩ := Set.projIcc_of_mem hse hs
    have hguv_hm : HmLe 1 P (m - 1) (fun p => decodeLate lv lamf hse u s p - decodeLate lv lamf hse v s p)
        (lv.Omega lamf (lv.se lamf) s * ζ) := by
      have h1 : HmLe 1 P (m - 1) (fun p => cylHmRep (u ⟨s, hs⟩) p - cylHmRep (v ⟨s, hs⟩) p) ζ :=
        hmLe_mono_C' hP (norm_nonneg _) (ContinuousMap.norm_coe_le_norm (u - v) ⟨s, hs⟩)
          (cylHmRep_hmLe_sub le_rfl hP (by omega) _ _)
      have h2 := HmLe_smul (lv.Omega lamf (lv.se lamf) s) h1
      rw [abs_of_pos (hOm_pos s)] at h2
      exact HmLe_congr_E (fun p _ => by dsimp only [decodeLate]; rw [hτ]; ring) h2
    have href : RefOK P m Λ ε_qd 1 (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) :=
      ⟨hlo, hhi, hBh, hΦ0_cm, fun _ => rfl, hZa_per s hs, hZa_qd s hs⟩
    have hη_nn : 0 ≤ b_J * lv.Omega lamf (lv.se lamf) s := mul_nonneg hbJ_pos.le (hOm_pos s).le
    have hωζ_nn : 0 ≤ lv.Omega lamf (lv.se lamf) s * ζ := mul_nonneg (hOm_pos s).le hζ_nn
    have hη_le : b_J * lv.Omega lamf (lv.se lamf) s ≤ ε_qd :=
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hOm_le s hs) hbJ_pos.le :
        b_J * lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 * b_J).trans hMb_qd
    have hqd := hQD 1 (cf.lam s) (cf.Bhat s) none (fun _ => 0) (Za s)
      (decodeLate lv lamf hse u s) (decodeLate lv lamf hse v s)
      (b_J * lv.Omega lamf (lv.se lamf) s) (lv.Omega lamf (lv.se lamf) s * ζ)
      le_rfl trivial href hη_nn hη_le hωζ_nn (hgu_b s hs) (hgv_b s hs) hguv_hm
    have hdxv_hm : HmLe 1 P (m - 1) (dx (vv s)) (lv.Omega lamf (lv.se lamf) 0 * b_J) :=
      hmLe_dx hP zero_lt_one (by omega) (hv_src.per s hs) (hv_c1 s hs).1 (hv_c1 s hs).2
    have hcr_sub : HmLe 1 P (m - 1) (fun p => (lateRf ϱ lv lamf hse cf Za u).cr s p -
        (lateRf ϱ lv lamf hse cf Za v).cr s p) (C_qd * (lv.Omega lamf (lv.se lamf) s * ζ)) :=
      HmLe_congr_E (fun p hp => by dsimp only [lateRf, lateCr]; rw [maskE_eq_of_mem hp, maskE_eq_of_mem hp]) hqd.1
    have hterm2 := hMulHm (mul_nonneg hCqd_nn hωζ_nn) (mul_nonneg hMΩ_pos.le hbJ_pos.le) hcr_sub hdxv_hm
    have hterm1 : HmLe 1 P (m - 1) (fun p => lateF ϱ lv lamf hse cf Za Fa u s p - lateF ϱ lv lamf hse cf Za Fa v s p)
        (C_qd * (lv.Omega lamf (lv.se lamf) 0 * b_J) * (lv.Omega lamf (lv.se lamf) s * ζ)) := by
      refine hmLe_mono_C' hP (mul_nonneg (mul_nonneg hCqd_nn hη_nn) hωζ_nn) ?_ (HmLe_congr_E (fun p hp => by
        dsimp only [lateF]; simp only [hs, ↓reduceIte, maskE_eq_of_mem hp]; ring) hqd.2)
      have h1 : b_J * lv.Omega lamf (lv.se lamf) s ≤ lv.Omega lamf (lv.se lamf) 0 * b_J := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hOm_le s hs) hbJ_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCqd_nn) hωζ_nn
    have hsub := HmLe_sub (mul_nonneg (mul_nonneg hCqd_nn (mul_nonneg hMΩ_pos.le hbJ_pos.le)) hωζ_nn)
      (mul_nonneg (mul_nonneg hCmul_pos.le (mul_nonneg hCqd_nn hωζ_nn)) (mul_nonneg hMΩ_pos.le hbJ_pos.le)) hterm1 hterm2
    have hring : C_qd * (lv.Omega lamf (lv.se lamf) 0 * b_J) * (lv.Omega lamf (lv.se lamf) s * ζ) +
        C_mul * (C_qd * (lv.Omega lamf (lv.se lamf) s * ζ)) * (lv.Omega lamf (lv.se lamf) 0 * b_J) =
        (1 + C_mul) * C_qd * lv.Omega lamf (lv.se lamf) 0 * b_J * ζ * lv.Omega lamf (lv.se lamf) s := by ring
    rwa [hring] at hsub
  have hv_dx_props : ∀ s ∈ Icc (lv.se lamf) 0, PerX 1 (dx (vv s)) ∧
      ContinuousOn (dx (vv s)) (univ ×ˢ P.E) := fun s hs =>
    ⟨fun q => by
        dsimp only [dx]
        have hcomp : (fun x : ℝ => vv s (x + 2 * π * 1, q.2)) = fun x => vv s (x, q.2) :=
          funext fun x => hv_src.per s hs (x, q.2)
        have hder := deriv_comp_add_const (f := fun x => vv s (x, q.2)) (2 * π * 1) q.1
        rw [hcomp] at hder; exact hder.symm,
      (((contDiffOn_succ_iff_fderivWithin (n := 0) (uniqueDiffOn_univ_prod_E hP)).1 (hv_c1 s hs).1).2.2.continuousOn.clm_apply
        (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun q hq => by
        dsimp only [dx]
        have hfd := ((hv_c1 s hs).1.differentiableOn (by simp) q hq).hasFDerivWithinAt
        have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
          ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)).hasDerivWithinAt
        have hc := hfd.comp_hasDerivWithinAt q.1 hline (fun x _ => Set.mem_prod.mpr ⟨trivial, hq.2⟩)
        rw [hasDerivWithinAt_univ] at hc; exact hc.deriv⟩
  have hv_dx_meas : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
      AEStronglyMeasurable (fun s => dx (vv s) p) (volume.restrict (Icc (lv.se lamf) 0)) := fun p hp => by
    have hjc := hmContOn_to_joint_cont_and_dx le_rfl hP (fun s hs => hv_src.per s hs)
      (fun s hs => hv_src.cont s hs)
      (fun s hs => ⟨lv.Omega lamf (lv.se lamf) 0 * b_J, by positivity, HmLe_mono_m (by omega : 3 ≤ m) (hv_c1 s hs).2⟩)
      (HmContOn_mono_m (by omega : 3 ≤ m - 1) hv_hc)
    exact (hjc.2.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨hs, ⟨trivial, hp⟩⟩).aestronglyMeasurable measurableSet_Icc
  refine ⟨⟨fun s hs p => by
      have hdxp := (hv_dx_props s hs).1 p; simp only [Nat.cast_one] at hdxp ⊢
      have h1 := hFu_src.per s hs p; have h2 := hFv_src.per s hs p
      have h3 := (hrf_u.cr_bd s hs).per p; have h4 := (hrf_v.cr_bd s hs).per p
      simp only [Nat.cast_one] at h1 h2 h3 h4
      change lateF ϱ lv lamf hse cf Za Fa u s (p.1 + 2 * π * 1, p.2) -
          lateF ϱ lv lamf hse cf Za Fa v s (p.1 + 2 * π * 1, p.2) -
          ((lateRf ϱ lv lamf hse cf Za u).cr s (p.1 + 2 * π * 1, p.2) -
            (lateRf ϱ lv lamf hse cf Za v).cr s (p.1 + 2 * π * 1, p.2)) * dx (vv s) (p.1 + 2 * π * 1, p.2) =
        lateF ϱ lv lamf hse cf Za Fa u s p - lateF ϱ lv lamf hse cf Za Fa v s p -
          ((lateRf ϱ lv lamf hse cf Za u).cr s p - (lateRf ϱ lv lamf hse cf Za v).cr s p) * dx (vv s) p
      rw [h1, h2, h3, h4, hdxp],
    fun s hs => ((hFu_src.cont s hs).sub (hFv_src.cont s hs)).sub
      (((hrf_u.cr_bd s hs).c1.continuousOn.sub (hrf_v.cr_bd s hs).c1.continuousOn).mul (hv_dx_props s hs).2),
    fun p hp => ((hFu_src.meas p hp).sub (hFv_src.meas p hp)).sub
      ((((hrf_u.meas.2.2 p).2.1).sub ((hrf_v.meas.2.2 p).2.1)).mul (hv_dx_meas p hp)),
    ⟨_, hΔF_whm⟩⟩, hΔF_whm⟩

/-- Helper 3 for Step 2: dividing a converging sequence on `Icc (lv.se lamf) 0` by `lv.Omega`
yields convergence in `C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))`. -/
private lemma late_contCyl_div_Omega_tendsto {P : Profile} (hP : P.IsStrip) {m : ℕ}
    {lv : Level} {lamf b_J : ℝ} (hh_pos : 0 < lv.h lamf) (hbJ_pos : 0 < b_J)
    {vn : ℕ → ℝ → ℝ × ℝ → ℝ} {v : ℝ → ℝ × ℝ → ℝ}
    (hvn_whm : ∀ n, WHmLe 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (vn n) b_J)
    (hv_whm : WHmLe 1 P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) v b_J)
    (hv_tend : ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
      HmLe 1 P (m - 1) (fun p => vn n s p - v s p) ε)
    {Tn : ℕ → C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))}
    {T : C(Icc (lv.se lamf) 0, CylHmSub 1 P (m - 1))}
    (hTn_eq : ∀ n (τ : Icc (lv.se lamf) 0), Tn n τ = cylHmOfFn 1 P (m - 1)
      (fun p => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vn n τ.1 p))
    (hT_eq : ∀ (τ : Icc (lv.se lamf) 0), T τ = cylHmOfFn 1 P (m - 1)
      (fun p => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * v τ.1 p)) :
    Tendsto Tn atTop (𝓝 T) := by
  have hOm_pos : ∀ s, 0 < lv.Omega lamf (lv.se lamf) s := fun _ => exp_pos _
  have hOm_ge1 : ∀ s ∈ Icc (lv.se lamf) 0, 1 ≤ lv.Omega lamf (lv.se lamf) s := fun s hs => by
    unfold Level.Omega; exact Real.one_le_exp (mul_nonneg hh_pos.le (sub_nonneg.2 hs.1))
  rw [contCyl_tendsto_iff]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hv_tend ε hε
  refine ⟨n₀, fun n hn τ => ?_⟩
  rw [hTn_eq n τ, hT_eq τ]
  have hinv_le1 : (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hOm_ge1 τ.1 τ.2)
  have hsub := HmLe_smul (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ (hn₀ n hn τ.1 τ.2)
  rw [abs_of_pos (inv_pos.2 (hOm_pos _))] at hsub
  have hsub' : HmLe 1 P (m - 1) (fun p => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vn n τ.1 p -
      (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * v τ.1 p) ε :=
    hmLe_mono_C' hP (mul_nonneg (inv_nonneg.2 (hOm_pos _).le) hε.le)
      (mul_le_of_le_one_left hε.le hinv_le1) (HmLe_congr_E (fun p _ => by ring) hsub)
  have hbn : HmLe 1 P (m - 1) (fun p => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vn n τ.1 p) b_J := by
    have h1 := HmLe_smul (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hvn_whm n τ.1 τ.2))
    rwa [abs_of_pos (inv_pos.2 (hOm_pos _)), mul_left_comm, inv_mul_cancel₀ (hOm_pos _).ne', mul_one] at h1
  have hb0 : HmLe 1 P (m - 1) (fun p => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * v τ.1 p) b_J := by
    have h1 := HmLe_smul (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv_whm τ.1 τ.2))
    rwa [abs_of_pos (inv_pos.2 (hOm_pos _)), mul_left_comm, inv_mul_cancel₀ (hOm_pos _).ne', mul_one] at h1
  exact cylHmOfFn_norm_sub_le le_rfl hP hbJ_pos.le hbJ_pos.le hε.le hbn hb0 hsub'

/-- **Step 2 of `SQG.pure_wave` (`sqg.tex` §11.4, lines 2206–2213):**
Given the early trace `ZpI cf s_e` with matching bound `≤ (L^{Cm_tr}/Q) r_e + Q^{Cm_tr} r_e²`,
solves the terminal nonlinear iteration on `𝒥 = [s_e, 0]` for `g = Z_p - Z^a`, yielding an odd,
`2π`-periodic mild solution with `g(s_e) = ZpI(s_e) - Z^a(s_e)` on `E`, `WHmLe ≤ L^{-A'} r_e`
(`11 ≤ A'`), and uniform `H^{m-1}` continuous dependence on `cf ∈ 𝒦`. -/
private theorem pure_wave_late_part (ϱ : GevreyBump) {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    (cr Cr : ℝ) (hcr : 0 < cr) (m : ℕ) (hm : 8 ≤ m)
    {Cm_tr : ℝ} :
    ∃ (A' L₀_J : ℝ), 11 ≤ A' ∧ 3 ≤ L₀_J ∧
      ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (𝒦 : Set Coeffs)
        (ZpI : Coeffs → ℝ → ℝ × ℝ → ℝ),
        L₀_J ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
        (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
        (∀ cf ∈ 𝒦,
          PerX 1 (ZpI cf (lv.se lamf)) ∧ OddGraph (ZpI cf (lv.se lamf)) ∧
          ContinuousOn (ZpI cf (lv.se lamf)) (univ ×ˢ S.P.E) ∧
          HmLe 1 S.P m (fun p => ZpI cf (lv.se lamf) p -
              lv.r lamf (lv.se lamf) * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
            ((lv.L ^ Cm_tr / lv.Q) * lv.r lamf (lv.se lamf) +
              lv.Q ^ Cm_tr * lv.r lamf (lv.se lamf) ^ 2)) →
        (∀ (cn : ℕ → Coeffs) (cf : Coeffs), (∀ k, cn k ∈ 𝒦) → cf ∈ 𝒦 →
          Coeffs.Tendsto (lv.se lamf) cn cf →
          ∀ ε > 0, ∃ n₀, ∀ k ≥ n₀,
            HmLe 1 S.P (m - 1) (fun p => ZpI (cn k) (lv.se lamf) p - ZpI cf (lv.se lamf) p) ε) →
        ∃ (n : ℕ) (Zc : ℕ → ℝ × ℝ → ℝ) (g : Coeffs → ℝ → ℝ × ℝ → ℝ),
          let Za : ℝ → ℝ × ℝ → ℝ := fun s p => seriesSum n Zc (lv.r lamf s) p
          (∀ s ∈ Icc (lv.se lamf) 0,
            PerX 1 (Za s) ∧ OddGraph (Za s) ∧
            CmLe S.P (m + 2) (fun p => Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
              (lv.r lamf s / lv.L ^ 18)) ∧
          HmContOn 1 S.P (m - 1) (Icc (lv.se lamf) 0) Za ∧
          (∀ s₁ s₂ p,
            IntervalIntegrable (fun σ => seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) volume s₁ s₂ ∧
            Za s₂ p - Za s₁ p = ∫ σ in s₁..s₂, seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) ∧
          (∀ cf ∈ 𝒦,
            (∀ s ∈ Icc (lv.se lamf) 0,
              PerX 1 (g cf s) ∧ OddGraph (g cf s) ∧ ContinuousOn (g cf s) (univ ×ˢ S.P.E)) ∧
            (∀ p : ℝ × ℝ, p.2 ∈ S.P.E → g cf (lv.se lamf) p = ZpI cf (lv.se lamf) p - Za (lv.se lamf) p) ∧
            WHmLe 1 S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (g cf)
              (lv.L ^ (-A') * lv.r lamf (lv.se lamf)) ∧
            HmContOn 1 S.P (m - 1) (Icc (lv.se lamf) 0) (g cf) ∧
            MildSol S.P (Icc (lv.se lamf) 0)
              (fun s _ p => graphF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0)
                (fun q => Za s q + g cf s q) p - seriesDot n Zc (lv.h lamf) (lv.r lamf s) p)
              (g cf)) ∧
          (∀ (cn : ℕ → Coeffs) (cf : Coeffs), (∀ k, cn k ∈ 𝒦) → cf ∈ 𝒦 →
            Coeffs.Tendsto (lv.se lamf) cn cf →
            ∀ ε > 0, ∃ n₀, ∀ k ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
              HmLe 1 S.P (m - 1) (fun p => g (cn k) s p - g cf s p) ε) := by
  have hP := hS.strip
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  let Λ : ℝ := max (2 * S.lamC) (max (4 / S.lamC) 2)
  have hΛ : 1 ≤ Λ := le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have hΛ_pos : 0 < Λ := by linarith
  obtain ⟨C_Z1_raw, L₀_Z1, hZ1_raw⟩ := SQG.Z1_bounds hS (m + 3)
  let C_Z1 : ℝ := max C_Z1_raw 1
  have hCZ1_pos : 0 < C_Z1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hZ1_bd : ∀ (L lamf : ℝ) (q Pv : ℝ → ℝ), L₀_Z1 ≤ L → Tuned S L lamf q Pv →
      CmLe S.P (m + 3) (Z1 S lamf (L ^ 12)⁻¹ q Pv) C_Z1 := fun L lamf q Pv hL hT =>
    cmLe_mono_C (le_max_left _ _) (hZ1_raw L lamf q Pv hL hT)
  let C₀_pw : ℝ := max C_Z1 1
  obtain ⟨Pm_t, Cm_t, L₀_t, _, hTerm⟩ := terminal_empty_Ap_family ϱ hS m hm C₀_pw
  obtain ⟨C_qb_raw, ε_qb, d_qb, hεqb_pos, hQB_raw⟩ := SQG.quadratic_bounds ϱ S.P hP m (by omega) Λ hΛ
  obtain ⟨C_qd_raw, ε_qd, d_qd, hεqd_pos, hQD_raw⟩ := SQG.quadratic_differences ϱ S.P hP m hm Λ hΛ
  let C_qb : ℝ := |C_qb_raw| + 1
  let C_qd : ℝ := |C_qd_raw| + 1
  have hCqb_pos : 0 < C_qb := by dsimp only [C_qb]; positivity
  have hCqd_pos : 0 < C_qd := by dsimp only [C_qd]; positivity
  have hQB : ∀ (N lam Bhat : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z f : ℝ × ℝ → ℝ) (η : ℝ),
      1 ≤ N → KindOK d_qb k → RefOK S.P m Λ ε_qb N lam Bhat Φ Z →
      0 ≤ η → η ≤ ε_qb → HmGraph N S.P m f η →
      HmLe N S.P m (transportCoeff ϱ k S.P lam Bhat Φ Z f) (C_qb * η) ∧
      HmLe N S.P m (quadQ ϱ k S.P lam Bhat Φ Z f) (C_qb * η ^ 2) := fun N lam Bhat k Φ Z f η hN hk href hη0 hηe hf => by
    obtain ⟨h1, h2⟩ := hQB_raw N lam Bhat k Φ Z f η hN hk href hη0 hηe hf
    have h1a := hmLe_abs h1; rw [abs_mul, abs_of_nonneg hη0] at h1a
    have h2a := hmLe_abs h2; rw [abs_mul, abs_of_nonneg (sq_nonneg η)] at h2a
    exact ⟨hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right (by dsimp only [C_qb]; linarith) hη0) h1a,
      hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right (by dsimp only [C_qb]; linarith) (sq_nonneg η)) h2a⟩
  have hQD : ∀ (N lam Bhat : ℝ) (k : Option ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z f g : ℝ × ℝ → ℝ) (η ζ : ℝ),
      1 ≤ N → KindOK d_qd k → RefOK S.P m Λ ε_qd N lam Bhat Φ Z →
      0 ≤ η → η ≤ ε_qd → 0 ≤ ζ → HmGraph N S.P m f η → HmGraph N S.P m g η →
      HmLe N S.P (m - 1) (fun q => f q - g q) ζ →
      HmLe N S.P (m - 1) (fun q => transportCoeff ϱ k S.P lam Bhat Φ Z f q -
        transportCoeff ϱ k S.P lam Bhat Φ Z g q) (C_qd * ζ) ∧
      HmLe N S.P (m - 1) (fun q => quadQ ϱ k S.P lam Bhat Φ Z f q -
        quadQ ϱ k S.P lam Bhat Φ Z g q) (C_qd * η * ζ) := fun N lam Bhat k Φ Z f g η ζ hN hk href hη0 hηe hζ0 hf hg hfg => by
    obtain ⟨h1, h2⟩ := hQD_raw N lam Bhat k Φ Z f g η ζ hN hk href hη0 hηe hf hg hfg
    have h1a := hmLe_abs h1; rw [abs_mul, abs_of_nonneg hζ0] at h1a
    have h2a := hmLe_abs h2; rw [abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg hζ0] at h2a
    exact ⟨hmLe_mono_C' hP (by positivity) (mul_le_mul_of_nonneg_right (by dsimp only [C_qd]; linarith) hζ0) h1a,
      hmLe_mono_C' hP (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_qd]; linarith) hη0) hζ0) h2a⟩
  obtain ⟨C_mul, hCmul_pos, hMulHm⟩ := hmLe_mul_hmLe hP (m := m - 1) (by omega)
  obtain ⟨C_sob3, hCsob3_pos, hSob3⟩ := sobolevRep_cmLe hP 3
  obtain ⟨C_sob1, hCsob1_pos, hSob1⟩ := sobolevRep_cmLe hP 1
  obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP m
  obtain ⟨ε_sp, d_sp, hεsp_pos, _, hSp⟩ := transportCoeff_and_quadQ_continuousOn_spatial ϱ hP
  obtain ⟨ε_tc, d_tc, hεtc_pos, _, hMeasTc⟩ := aestronglyMeasurable_transportCoeff_Icc ϱ hP hm
  obtain ⟨ε_mq, d_mq, hεmq_pos, _, hMeasQ⟩ := aestronglyMeasurable_quadQ_late ϱ hP hm hΛ
  obtain ⟨M_az, ε_az, d_az, _, hεaz_pos, _, hAz⟩ := cmLe_lam_graphAZ_bound ϱ hP hm hΛ
  obtain ⟨ε_odd, hεodd_pos, hOddOps⟩ := odd_ops_of_cmLe2 ϱ hP
  obtain ⟨ε_refO, hεrefO_pos, hRefOdd⟩ := lateRef_reflSymm_of_odd ϱ hP hm hΛ
  obtain ⟨ε_refT, d_refT, hεrefT_pos, _, hRefTend⟩ := lateRef_tendsto_of_data ϱ hP hm hΛ
  obtain ⟨ε_tq, η_tq, d_tq, hεtq_pos, hηtq_pos, _, hTqTend⟩ :=
    transportCoeff_and_quadQ_unif_tendsto_Hm ϱ hP hm hΛ
  let C_lin : ℝ := max Cm_t 0 + 1
  let C_nl : ℝ := 1
  let P_t : ℝ := max Pm_t 0 + 1
  obtain ⟨A', A, L₀_lp, hA'_11, _, hLP⟩ := Nonlinear.pure_wave_late_params C_lin C_nl P_t
  obtain ⟨C_ma, L₀_ser, hCma_pos, _, hApprox⟩ :=
    pure_wave_approx_series ϱ hS cr Cr hcr m hm hCZ1_pos hZ1_bd A
  obtain ⟨L₀_tm, _, hTM⟩ := Nonlinear.pure_wave_trace_match Cm_tr (C_hm * C_ma) A
  let ε_Z_req : ℝ := min (min (min ε_qb ε_mq) (min ε_az (min (ε_sp / (2 * Λ ^ 3)) (ε_tc / (2 * Λ ^ 3)))))
    (min (min ε_qd ε_refO) (min (min ε_refT ε_tq) (min ε_odd (min (S.P.lo / 4) (1 / 4)) / (2 * Λ ^ 3))))
  have hεZ_pos : 0 < ε_Z_req := by
    dsimp only [ε_Z_req]
    refine lt_min (lt_min (lt_min hεqb_pos hεmq_pos) (lt_min hεaz_pos (lt_min (div_pos hεsp_pos (by positivity)) (div_pos hεtc_pos (by positivity)))))
      (lt_min (lt_min hεqd_pos hεrefO_pos) (lt_min (lt_min hεrefT_pos hεtq_pos)
        (div_pos (lt_min hεodd_pos (lt_min (div_pos hP.lo_pos (by norm_num)) (by norm_num))) (by positivity))))
  let ε_g_req : ℝ := min (min ε_qb (min ε_qd η_tq))
    ((min (min ε_mq (min (ε_sp / (2 * Λ ^ 3)) (ε_tc / (2 * Λ ^ 3))))
      (min ε_odd (min (S.P.lo / 4) (1 / 4)) / (2 * Λ ^ 3))) / C_sob3)
  have hεg_pos : 0 < ε_g_req := by
    dsimp only [ε_g_req]
    refine lt_min (lt_min hεqb_pos (lt_min hεqd_pos hηtq_pos))
      (div_pos (lt_min (lt_min hεmq_pos (lt_min (div_pos hεsp_pos (by positivity)) (div_pos hεtc_pos (by positivity))))
        (div_pos (lt_min hεodd_pos (lt_min (div_pos hP.lo_pos (by norm_num)) (by norm_num))) (by positivity))) hCsob3_pos)
  let L_num : ℝ := max (max (2 * C_qb) (2 * (1 + C_mul) * C_qd)) (max ((C_Z1 + 1) / ε_Z_req + 1) (1 / ε_g_req + 1))
  let L₀_J : ℝ := max (max (max L₀_t L₀_lp) (max L₀_ser L₀_tm)) (max L_num 3)
  refine ⟨A', L₀_J, hA'_11, (le_max_right L_num 3).trans (le_max_right _ _),
    fun lv lamf q Pv 𝒦 ZpI hL hlv hT h𝒦 _ hZpI_ok hZpI_cont => ?_⟩
  have hL_t : L₀_t ≤ lv.L := ((le_max_left L₀_t L₀_lp).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_lp : L₀_lp ≤ lv.L := ((le_max_right L₀_t L₀_lp).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_ser : L₀_ser ≤ lv.L := ((le_max_left L₀_ser L₀_tm).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_tm : L₀_tm ≤ lv.L := ((le_max_right L₀_ser L₀_tm).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_num : L_num ≤ lv.L := ((le_max_left L_num 3).trans (le_max_right _ _)).trans hL
  have hL3 : 3 ≤ lv.L := ((le_max_right L_num 3).trans (le_max_right _ _)).trans hL
  have hLpos : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hlamf_pos : 0 < lamf := by linarith [hT.near]
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have hse_lt_0 : lv.se lamf < 0 := by
    have hSpos : 0 < lv.S lamf := by
      unfold Level.S Level.h; rw [hlv.Q_eq]
      have hlog : 0 < log lv.L := Real.log_pos (by linarith)
      have hlogQ : 0 < log lv.Q := by rw [hlv.Q_eq, log_exp]; positivity
      rw [← hlv.Q_eq]; positivity
    show -lv.S lamf < 0; linarith
  have hse : lv.se lamf ≤ 0 := hse_lt_0.le
  obtain ⟨Sol, hSol_std, hSol_diff, hSol_refl, hSol_cont⟩ := hTerm lv lamf q Pv hL_t hlv hT
  obtain ⟨n, Zc, hZa_props, hZa_jc, hZa_dx_jc, hZa_hc, hZa_ftc, hcf_ok_all, hFa_cont⟩ :=
    hApprox lv lamf q Pv hL_ser hlv hT
  let Za : ℝ → ℝ × ℝ → ℝ := fun s p => seriesSum n Zc (lv.r lamf s) p
  let Fa : Coeffs → ℝ → ℝ × ℝ → ℝ := fun cf s p =>
    graphF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) p -
      seriesDot n Zc (lv.h lamf) (lv.r lamf s) p
  let re : ℝ := lv.r lamf (lv.se lamf)
  let MΩ : ℝ := lv.Omega lamf (lv.se lamf) 0
  let b_J : ℝ := lv.L ^ (-A') * re
  let d₀_J : ℝ := lv.L ^ (-A) * re
  have hre_pos : 0 < re := by dsimp only [re]; unfold Level.r; positivity
  have hMΩ_pos : 0 < MΩ := exp_pos _
  have hbJ_pos : 0 < b_J := by dsimp only [b_J]; positivity
  have hd0_pos : 0 < d₀_J := by dsimp only [d₀_J]; positivity
  have hOm_pos : ∀ s, 0 < lv.Omega lamf (lv.se lamf) s := fun _ => exp_pos _
  have hOm_le : ∀ s ∈ Icc (lv.se lamf) 0, lv.Omega lamf (lv.se lamf) s ≤ MΩ :=
    fun s hs => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hh_pos.le)
  obtain ⟨hLP1, hLP2, hLP3, hLP4, _⟩ := hLP lv lamf hL_lp hlamf_pos
  have h2Cmt : 2 * lv.L ^ Cm_t ≤ lv.L ^ C_lin := by
    have h1 : lv.L ^ Cm_t ≤ lv.L ^ max Cm_t 0 := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    calc 2 * lv.L ^ Cm_t ≤ lv.L * lv.L ^ max Cm_t 0 := mul_le_mul (by linarith) h1 (by positivity) hLpos.le
      _ = lv.L ^ (1 : ℝ) * lv.L ^ max Cm_t 0 := by rw [Real.rpow_one]
      _ = lv.L ^ C_lin := by rw [← Real.rpow_add hLpos]; dsimp only [C_lin]; ring_nf
  have hCqb_le_L : C_qb ≤ lv.L ^ C_nl := by
    rw [show lv.L ^ C_nl = lv.L by dsimp only [C_nl]; exact Real.rpow_one _]
    have h1 : 2 * C_qb ≤ lv.L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_num
    linarith
  have hCqd_le_L : (1 + C_mul) * C_qd ≤ lv.L ^ C_nl := by
    rw [show lv.L ^ C_nl = lv.L by dsimp only [C_nl]; exact Real.rpow_one _]
    have h1 : 2 * (1 + C_mul) * C_qd ≤ lv.L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_num
    have hnn : 0 ≤ (1 + C_mul) * C_qd := by positivity
    linarith
  have hPt_le_Pm : lv.L ^ (-P_t) ≤ lv.L ^ (-Pm_t) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp only [P_t]; linarith [le_max_left Pm_t 0])
  have hMΩ_bJ_eq : MΩ * b_J = lv.L ^ (-(A' + 22)) := by
    have hMΩ_re : MΩ * re = lv.L ^ (-22 : ℝ) := by
      dsimp only [MΩ, re]; rw [mul_comm, ← Nonlinear.r_eq_re_mul_Omega]
      unfold Level.r; rw [mul_zero, exp_zero, one_div, ← Real.rpow_natCast lv.L 22, ← Real.rpow_neg hLpos.le]; norm_num
    calc MΩ * b_J = lv.L ^ (-A') * (MΩ * re) := by dsimp only [b_J]; ring
      _ = lv.L ^ (-A') * lv.L ^ (-22 : ℝ) := by rw [hMΩ_re]
      _ = lv.L ^ (-(A' + 22)) := by rw [← Real.rpow_add hLpos]; congr 1; ring
  have hMΩ_bJ_le_g : MΩ * b_J ≤ ε_g_req := by
    rw [hMΩ_bJ_eq]
    have h1 : lv.L ^ (-(A' + 22)) ≤ lv.L ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : lv.L⁻¹ ≤ ε_g_req := by
      have hL_ge : 1 / ε_g_req ≤ lv.L := by
        have := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_num; linarith
      rw [one_div] at hL_ge
      have h3 := inv_anti₀ (inv_pos.2 hεg_pos) hL_ge; rwa [inv_inv] at h3
    exact h1.trans h2
  have hZa_cm_req : ∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P (m + 2) (Za s) ε_Z_req := fun s hs => by
    have hcm3 := (hZa_props s hs).2.2.1
    have hr_le : lv.r lamf s ≤ lv.L⁻¹ := by
      unfold Level.r
      have hexp : exp (lv.h lamf * s) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hh_pos.le hs.2)
      have hpow : lv.L ≤ lv.L ^ 22 := by
        calc lv.L = lv.L ^ 1 := (pow_one _).symm
          _ ≤ lv.L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
      calc exp (lv.h lamf * s) / lv.L ^ 22 ≤ 1 / lv.L ^ 22 := div_le_div_of_nonneg_right hexp (by positivity)
        _ ≤ 1 / lv.L := div_le_div_of_nonneg_left zero_le_one hLpos hpow
        _ = lv.L⁻¹ := one_div _
    have hbd : (C_Z1 + 1) * lv.r lamf s ≤ ε_Z_req := by
      have hL_ge : (C_Z1 + 1) / ε_Z_req ≤ lv.L := by
        have := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_num; linarith
      calc (C_Z1 + 1) * lv.r lamf s ≤ (C_Z1 + 1) * lv.L⁻¹ := mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = (C_Z1 + 1) / lv.L := by rw [div_eq_mul_inv]
        _ ≤ ε_Z_req := by rw [div_le_iff₀ hLpos]; rwa [div_le_iff₀ hεZ_pos, mul_comm] at hL_ge
    exact cmLe_mono_order (by omega) (cmLe_mono_C hbd hcm3)
  have hcf_Λ : ∀ cf ∈ 𝒦, ∀ s ∈ Icc (lv.se lamf) 0, Λ⁻¹ ≤ cf.lam s ∧ cf.lam s ≤ Λ ∧ |cf.Bhat s| ≤ Λ := fun cf hcf s hs => by
    obtain ⟨_, hlo, hhi, hBh⟩ := (hcf_ok_all cf (h𝒦 cf hcf)).2.2.1 s hs
    have hΛ_inv : Λ⁻¹ ≤ S.lamC / 4 := by
      have h1 : 4 / S.lamC ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
      have h2 := inv_anti₀ (by positivity : (0 : ℝ) < 4 / S.lamC) h1
      rwa [inv_div] at h2
    exact ⟨hΛ_inv.trans hlo, hhi.trans (le_max_left _ _), hBh.trans hΛ⟩
  -- Initial datum `f_I cf p := ZpI cf (lv.se lamf) p - Za (lv.se lamf) p`
  let fI : Coeffs → ℝ × ℝ → ℝ := fun cf p => ZpI cf (lv.se lamf) p - Za (lv.se lamf) p
  have hfI_ok : ∀ cf ∈ 𝒦, HmGraph 1 S.P m (fI cf) d₀_J ∧ OddGraph (fI cf) := fun cf hcf => by
    obtain ⟨hpI, hoI, hcI, htrI⟩ := hZpI_ok cf hcf
    have hse_mem : lv.se lamf ∈ Icc (lv.se lamf) 0 := ⟨le_rfl, hse⟩
    have hZa_se := hZa_props (lv.se lamf) hse_mem
    have hZa_per_diff : PerX 1 (fun p => Za (lv.se lamf) p - re * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) := fun p => by
      have h1 : Za (lv.se lamf) (p.1 + 2 * π * 1, p.2) = Za (lv.se lamf) p := hZa_se.1 p
      have h2 : Z1 S lamf (lv.L ^ 12)⁻¹ q Pv (p.1 + 2 * π * 1, p.2) = Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p := by
        unfold Z1; rw [mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
      dsimp only; rw [h1, h2]
    have hZa_hm := hHmCm zero_lt_one (by positivity) hZa_per_diff (cmLe_mono_order (by omega) hZa_se.2.2.2.1)
    rw [Real.sqrt_one, mul_one] at hZa_hm
    have htr_nn : 0 ≤ (lv.L ^ Cm_tr / lv.Q) * re + lv.Q ^ Cm_tr * re ^ 2 := by
      have hQpos : 0 < lv.Q := by rw [hlv.Q_eq]; exact exp_pos _
      positivity
    have hsub := HmLe_sub htr_nn (by positivity) htrI hZa_hm
    have htm := hTM lv lamf hL_tm hlv hlamf_pos
    have hhm : HmLe 1 S.P m (fI cf) d₀_J := by
      refine hmLe_mono_C' hP (add_nonneg htr_nn (by positivity)) ?_
        (HmLe_congr_E (fun p _ => by dsimp only [fI, re]; ring) hsub)
      calc (lv.L ^ Cm_tr / lv.Q) * re + lv.Q ^ Cm_tr * re ^ 2 +
            C_hm * (C_ma * (re ^ 2 + re ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2))
          = (lv.L ^ Cm_tr / lv.Q) * re + lv.Q ^ Cm_tr * re ^ 2 +
            (C_hm * C_ma) * (re ^ 2 + re ^ 3 / ((lv.L ^ 12)⁻¹) ^ 2) := by ring
        _ ≤ d₀_J := htm
    have hper : PerX 1 (fI cf) := fun p => by
      have h1 : Za (lv.se lamf) (p.1 + 2 * π * 1, p.2) = Za (lv.se lamf) p := hZa_se.1 p
      dsimp only [fI]; rw [hpI p, h1]
    have hcont : ContinuousOn (fI cf) (univ ×ˢ S.P.E) :=
      hcI.sub (hZa_se.2.2.1.1.continuousOn)
    have hrep := sobolevRep_eq_of_continuousOn le_rfl hP hd0_pos.le hper hcont (HmLe_mono_m (by omega : 2 ≤ m) hhm)
    have hc1 := (hSob1 1 (fI cf) d₀_J le_rfl hd0_pos.le (HmLe_mono_m (by omega : 3 ≤ m) hhm)).1.congr hrep.symm
    exact ⟨⟨hper, hc1, hhm⟩, fun p => by
      have h1 : Za (lv.se lamf) (-p) = -Za (lv.se lamf) p := hZa_se.2.1 p
      dsimp only [fI]; rw [hoI p, h1]; ring⟩
  classical
  let X_J := C(Icc (lv.se lamf) 0, CylHmSub 1 S.P (m - 1))
  let B_J : Set X_J := {w | ∀ τ : Icc (lv.se lamf) 0, HmLe 1 S.P m (cylHmRep (w τ)) b_J}
  let S_J : Set X_J := {w | ∀ τ : Icc (lv.se lamf) 0, OddGraph (cylHmRep (w τ))}
  have hBJ_closed : IsClosed B_J := isClosed_contCyl_hmLe le_rfl hP (by omega)
  have hSJ_closed : IsClosed S_J := isClosed_contCyl_oddGraph le_rfl hP (by omega)
  have h0BJ : (0 : X_J) ∈ B_J := fun τ => by
    have h0 : cylHmRep ((0 : X_J) τ) = fun _ => 0 := cylHmRep_zero le_rfl hP (by omega)
    rw [h0]; exact HmLe_zero_fun _ _ _ _
  have h0SJ : (0 : X_J) ∈ S_J := fun τ p => by
    have h0 : cylHmRep ((0 : X_J) τ) = fun _ => 0 := cylHmRep_zero le_rfl hP (by omega)
    rw [h0]; simp
  have hrfF_ok : ∀ cf ∈ 𝒦, ∀ w ∈ B_J,
      (lateRf ϱ lv lamf hse cf Za w).OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀_pw (lv.L ^ (-Pm_t)) ∧
      Src 1 S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (lateF ϱ lv lamf hse cf Za (Fa cf) w) ∧
      WHmLe 1 S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (lateF ϱ lv lamf hse cf Za (Fa cf) w)
        (d₀_J + C_qb * MΩ * b_J ^ 2) := fun cf hcf w hw => by
    obtain ⟨hs0_lt_se, hlam_c0, _, hrf0, hFa_src, hFa_whm, _⟩ := hcf_ok_all cf (h𝒦 cf hcf)
    have hlam_c := hlam_c0.mono (Icc_subset_Icc_left hs0_lt_se.le)
    have hBhat_c := (h𝒦 cf hcf).Bhat_cont.mono (Icc_subset_Icc_left hs0_lt_se.le)
    exact late_rfF_ok ϱ hP hm hse hLpos hh_pos hΛ hbJ_pos hd0_pos.le hCqb_pos.le
      (hMΩ_bJ_le_g.trans ((min_le_left _ _).trans (min_le_left _ _)))
      ((mul_le_mul_of_nonneg_right hCqb_le_L (by positivity)).trans (hLP2.trans hPt_le_Pm))
      hSob3 hSob1 hQB hSp hMeasTc hMeasQ hAz hlam_c hBhat_c (hcf_Λ cf hcf)
      (fun s hs => (hZa_props s hs).1)
      (fun s hs => cmLe_mono_C (min_le_left _ _) (hZa_cm_req s hs))
      hZa_jc hZa_dx_jc hrf0 hFa_src hFa_whm
      (by
        have h1 := mul_le_mul_of_nonneg_left (hMΩ_bJ_le_g.trans (min_le_right _ _)) hCsob3_pos.le
        rw [mul_div_cancel₀ _ hCsob3_pos.ne'] at h1
        exact h1.trans (min_le_left _ _))
      hw
  let vOf (cf : Coeffs) (w : X_J) : ℝ → ℝ × ℝ → ℝ :=
    Sol (lateRf ϱ lv lamf hse cf Za w) (fI cf) (lateF ϱ lv lamf hse cf Za (Fa cf) w)
  have hv_props : ∀ cf ∈ 𝒦, ∀ w ∈ B_J,
      IsTerminalSol ϱ S lv lamf 1 ∅ (lateRf ϱ lv lamf hse cf Za w) m (fI cf)
        (lateF ϱ lv lamf hse cf Za (Fa cf) w) (vOf cf w) (fun _ => 0) (fun _ => 0) ∧
      WHmLe 1 S.P m (Icc (lv.se lamf) 0) (lv.Omega lamf (lv.se lamf)) (vOf cf w) b_J := fun cf hcf w hw => by
    obtain ⟨hrf_ok, hF_src, hF_whm⟩ := hrfF_ok cf hcf w hw
    obtain ⟨hfI_gr, _⟩ := hfI_ok cf hcf
    obtain ⟨hts_m, hbd_m⟩ := hSol_std _ hrf_ok m (fI cf) _ d₀_J (Or.inr rfl) hfI_gr hF_src
    have hwhm_raw := hbd_m d₀_J (d₀_J + C_qb * MΩ * b_J ^ 2) hd0_pos.le (by positivity) hfI_gr.bound hF_whm
    have hbd_le : lv.L ^ Cm_t * (d₀_J + (d₀_J + C_qb * MΩ * b_J ^ 2)) ≤ b_J := by
      have hCmt_le : lv.L ^ Cm_t ≤ lv.L ^ C_lin :=
        (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans h2Cmt
      calc lv.L ^ Cm_t * (d₀_J + (d₀_J + C_qb * MΩ * b_J ^ 2))
          = (2 * lv.L ^ Cm_t) * d₀_J + lv.L ^ Cm_t * C_qb * MΩ * b_J ^ 2 := by ring
        _ ≤ lv.L ^ C_lin * d₀_J + lv.L ^ C_lin * lv.L ^ C_nl * MΩ * b_J ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right h2Cmt hd0_pos.le)
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul hCmt_le hCqb_le_L hCqb_pos.le (by positivity)) hMΩ_pos.le) (sq_nonneg b_J))
        _ ≤ b_J / 2 + b_J / 2 := add_le_add hLP1 hLP3
        _ = b_J := add_halves b_J
    exact ⟨hts_m, fun s hs => hmLe_mono_C' hP (mul_nonneg (by positivity) (hOm_pos s).le)
      (mul_le_mul_of_nonneg_right hbd_le (hOm_pos s).le) (hwhm_raw s hs)⟩
  have hT_build : ∀ cf ∈ 𝒦, ∀ w ∈ B_J,
      (∀ s ∈ Icc (lv.se lamf) 0, ∃ B ≥ (0 : ℝ),
        HmLe 1 S.P (m - 1) (fun p => (lv.Omega lamf (lv.se lamf) s)⁻¹ * vOf cf w s p) B) ∧
      HmContOn 1 S.P (m - 1) (Icc (lv.se lamf) 0)
        (fun s p => (lv.Omega lamf (lv.se lamf) s)⁻¹ * vOf cf w s p) := fun cf hcf w hw => by
    obtain ⟨hts, hwhm⟩ := hv_props cf hcf w hw
    have hinv_cont : ContinuousOn (fun s => (lv.Omega lamf (lv.se lamf) s)⁻¹) (Icc (lv.se lamf) 0) :=
      (level_Omega_continuous lv lamf).continuousOn.inv₀ fun s _ => (hOm_pos s).ne'
    refine ⟨fun s hs => ⟨b_J, hbJ_pos.le, ?_⟩, hmContOn_smul_continuousOn zero_lt_one hP (mul_nonneg hMΩ_pos.le hbJ_pos.le)
      hinv_cont (fun s hs => hmLe_mono_C' hP (mul_nonneg hbJ_pos.le (hOm_pos s).le)
        (by rw [mul_comm b_J]; exact mul_le_mul_of_nonneg_right (hOm_le s hs) hbJ_pos.le)
        (HmLe_mono_m (Nat.sub_le m 1) (hwhm s hs))) (by simpa only [Nat.cast_one] using hts.cont)⟩
    have h1 := HmLe_smul (lv.Omega lamf (lv.se lamf) s)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hwhm s hs))
    rwa [abs_of_pos (inv_pos.2 (hOm_pos s)), mul_left_comm, inv_mul_cancel₀ (hOm_pos s).ne', mul_one] at h1
  let T_J : Coeffs → X_J → X_J := fun cf w =>
    if h : cf ∈ 𝒦 ∧ w ∈ B_J then
      contCylMk le_rfl hP
        (fun s p => (lv.Omega lamf (lv.se lamf) s)⁻¹ * vOf cf w s p)
        (hT_build cf h.1 w h.2).1 (hT_build cf h.1 w h.2).2
    else 0
  have hTJ_apply : ∀ cf ∈ 𝒦, ∀ w ∈ B_J, ∀ τ : Icc (lv.se lamf) 0,
      T_J cf w τ = cylHmOfFn 1 S.P (m - 1)
        (fun p => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vOf cf w τ.1 p) := fun cf hcf w hw τ => by
    dsimp only [T_J]; simp only [hcf, hw, and_self, ↓reduceDIte]; rfl
  have hself : ∀ cf ∈ 𝒦, ∀ w ∈ B_J, T_J cf w ∈ B_J := fun cf hcf w hw τ => by
    rw [hTJ_apply cf hcf w hw τ]
    obtain ⟨hts, hwhm⟩ := hv_props cf hcf w hw
    have hhm := HmLe_smul (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ (hwhm τ.1 τ.2)
    rw [abs_of_pos (inv_pos.2 (hOm_pos _)), mul_left_comm, inv_mul_cancel₀ (hOm_pos _).ne', mul_one] at hhm
    have hper : PerX 1 (fun p => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vOf cf w τ.1 p) := fun q => by
      have hp1 := hts.src.per τ.1 τ.2 q; simp only [Nat.cast_one] at hp1; dsimp only; rw [hp1]
    exact HmLe_congr_E (fun p hp =>
      (cylHmRep_ofFn_eq_of_continuousOn le_rfl hP (by omega) hbJ_pos.le hper
        (continuousOn_const.mul (hts.src.cont τ.1 τ.2))
        (HmLe_mono_m (Nat.sub_le m 1) hhm) ⟨trivial, hp⟩).symm) hhm
  have hcontr : ∀ cf ∈ 𝒦, ∀ u ∈ B_J, ∀ v ∈ B_J, ‖T_J cf u - T_J cf v‖ ≤ (1 / 2 : ℝ) * ‖u - v‖ := by
    intro cf hcf u hu v hv
    obtain ⟨hrf_u, hFu_src, _⟩ := hrfF_ok cf hcf u hu
    obtain ⟨hrf_v, hFv_src, _⟩ := hrfF_ok cf hcf v hv
    obtain ⟨hts_v, hv_whm⟩ := hv_props cf hcf v hv
    obtain ⟨hΔF_src, hΔF_whm⟩ := late_contr_ΔF ϱ hP hm hse hh_pos hΛ hbJ_pos hCmul_pos hCqd_pos.le
      (hMΩ_bJ_le_g.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (fun hA hB hf hg => by
        have h := hMulHm (N := 1) le_rfl hA hB (by simpa using hf) (by simpa using hg)
        simpa using h)
      hSob1 hQD (hcf_Λ cf hcf) (fun s hs => (hZa_props s hs).1)
      (fun s hs => cmLe_mono_C ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) (hZa_cm_req s hs))
      (fun s hs => (decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hu hs).1)
      (fun s hs => (decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hv hs).1)
      hrf_u hrf_v hFu_src hFv_src (Src_mono_m (Nat.sub_le m 1) hts_v.src)
      (by simpa only [Nat.cast_one] using hts_v.cont) hv_whm
    let ΔF : ℝ → ℝ × ℝ → ℝ := fun s p =>
      (lateF ϱ lv lamf hse cf Za (Fa cf) u s p - lateF ϱ lv lamf hse cf Za (Fa cf) v s p) -
        ((lateRf ϱ lv lamf hse cf Za u).cr s p - (lateRf ϱ lv lamf hse cf Za v).cr s p) * dx (vOf cf v s) p
    obtain ⟨hfI_gr, _⟩ := hfI_ok cf hcf
    have hfI_m1 : HmGraph 1 S.P (m - 1) (fI cf) d₀_J :=
      ⟨hfI_gr.per, hfI_gr.c1, HmLe_mono_m (Nat.sub_le m 1) hfI_gr.bound⟩
    have hdiff := hSol_diff _ _ (fI cf) (fI cf) _ _ ΔF d₀_J d₀_J hrf_u hrf_v hfI_m1 hfI_m1
      (Src_mono_m (Nat.sub_le m 1) hFu_src) (Src_mono_m (Nat.sub_le m 1) hFv_src) hΔF_src
      (fun s _ p _ => by dsimp only [ΔF, vOf, lateRHS, lateRf]; ring)
    have hsub0 : (fun p => fI cf p - fI cf p) = fun _ => 0 := by ext p; ring
    rw [hsub0] at hdiff
    have h0_gr : HmGraph 1 S.P (m - 1) (fun _ => 0) 0 :=
      ⟨fun _ => rfl, contDiffOn_const, HmLe_zero_fun _ _ _ _⟩
    have hstd_d := (hSol_std _ hrf_u (m - 1) (fun _ => 0) ΔF 0 (Or.inl rfl) h0_gr hΔF_src).2
      0 ((1 + C_mul) * C_qd * MΩ * b_J * ‖u - v‖) le_rfl (by positivity) (HmLe_zero_fun _ _ _ _) hΔF_whm
    rw [contCyl_norm_le_iff (by positivity)]
    intro τ
    have hbd_s := hstd_d τ.1 τ.2
    rw [zero_add] at hbd_s
    have hbd_sc := HmLe_smul (lv.Omega lamf (lv.se lamf) τ.1)⁻¹
      (HmLe_congr_E (fun p hp => (hdiff τ.1 τ.2 p hp).symm) hbd_s)
    rw [abs_of_pos (inv_pos.2 (hOm_pos _)), mul_left_comm, inv_mul_cancel₀ (hOm_pos _).ne', mul_one] at hbd_sc
    have hbd_half : HmLe 1 S.P (m - 1) (fun p =>
        (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vOf cf u τ.1 p -
        (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vOf cf v τ.1 p) ((1 / 2 : ℝ) * ‖u - v‖) := by
      refine hmLe_mono_C' hP (by positivity) ?_ (HmLe_congr_E (fun p _ => by ring) hbd_sc)
      have hCmt_le : lv.L ^ Cm_t ≤ lv.L ^ C_lin :=
        (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 2)).trans h2Cmt
      calc lv.L ^ Cm_t * ((1 + C_mul) * C_qd * MΩ * b_J * ‖u - v‖)
          = (lv.L ^ Cm_t * ((1 + C_mul) * C_qd) * MΩ * b_J) * ‖u - v‖ := by ring
        _ ≤ (2 * lv.L ^ C_lin * lv.L ^ C_nl * MΩ * b_J) * ‖u - v‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have h1 : lv.L ^ Cm_t * ((1 + C_mul) * C_qd) ≤ lv.L ^ C_lin * lv.L ^ C_nl :=
              mul_le_mul hCmt_le hCqd_le_L (by positivity) (by positivity)
            have h2 : lv.L ^ C_lin * lv.L ^ C_nl ≤ 2 * lv.L ^ C_lin * lv.L ^ C_nl := by
              have : 0 ≤ lv.L ^ C_lin * lv.L ^ C_nl := by positivity
              linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1.trans h2) hMΩ_pos.le) hbJ_pos.le
        _ ≤ (1 / 2 : ℝ) * ‖u - v‖ := mul_le_mul_of_nonneg_right hLP4 (norm_nonneg _)
    change ‖T_J cf u τ - T_J cf v τ‖ ≤ (1 / 2 : ℝ) * ‖u - v‖
    rw [hTJ_apply cf hcf u hu τ, hTJ_apply cf hcf v hv τ]
    have hu_t : HmLe 1 S.P (m - 1) (fun p => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vOf cf u τ.1 p) b_J := by
      have h1 := HmLe_smul (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) ((hv_props cf hcf u hu).2 τ.1 τ.2))
      rwa [abs_of_pos (inv_pos.2 (hOm_pos _)), mul_left_comm, inv_mul_cancel₀ (hOm_pos _).ne', mul_one] at h1
    have hv_t : HmLe 1 S.P (m - 1) (fun p => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vOf cf v τ.1 p) b_J := by
      have h1 := HmLe_smul (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv_whm τ.1 τ.2))
      rwa [abs_of_pos (inv_pos.2 (hOm_pos _)), mul_left_comm, inv_mul_cancel₀ (hOm_pos _).ne', mul_one] at h1
    exact cylHmOfFn_norm_sub_le le_rfl hP hbJ_pos.le hbJ_pos.le (by positivity) hu_t hv_t hbd_half
  have hfirst : ∀ cf ∈ 𝒦, ‖T_J cf 0‖ ≤ b_J := fun cf hcf => by
    rw [contCyl_norm_le_iff hbJ_pos.le]
    intro τ
    rw [hTJ_apply cf hcf 0 h0BJ τ]
    have h1 := HmLe_smul (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) ((hv_props cf hcf 0 h0BJ).2 τ.1 τ.2))
    rw [abs_of_pos (inv_pos.2 (hOm_pos _)), mul_left_comm, inv_mul_cancel₀ (hOm_pos _).ne', mul_one] at h1
    exact (cylHmOfFn_spec le_rfl hP hbJ_pos.le h1).2
  have hodd_inv : ∀ cf ∈ 𝒦, ∀ w ∈ B_J ∩ S_J, T_J cf w ∈ S_J := by
    intro cf hcf w ⟨hwB, hwS⟩
    obtain ⟨hrf_ok, hF_src, _⟩ := hrfF_ok cf hcf w hwB
    obtain ⟨hts, hwhm⟩ := hv_props cf hcf w hwB
    obtain ⟨hfI_gr, hfI_odd⟩ := hfI_ok cf hcf
    have hg_odd : ∀ s ∈ Icc (lv.se lamf) 0, OddGraph (decodeLate lv lamf hse w s) := fun s _ p => by
      dsimp only [decodeLate]; rw [hwS (Set.projIcc (lv.se lamf) 0 hse s) p]; ring
    have hodd_ops : ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        transportCoeff ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) (decodeLate lv lamf hse w s) (-p) =
          -transportCoeff ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) (decodeLate lv lamf hse w s) p ∧
        quadQ ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) (decodeLate lv lamf hse w s) (-p) =
          -quadQ ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (Za s) (decodeLate lv lamf hse w s) p := fun s hs p hp => by
      obtain ⟨hlo, hhi, _⟩ := hcf_Λ cf hcf s hs
      obtain ⟨_, hg_M, hg_cm3⟩ := decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hwB hs
      have hZa_odd_cm : CmLe S.P 3 (Za s) (min ε_odd (min (S.P.lo / 4) (1 / 4)) / (2 * Λ ^ 3)) :=
        cmLe_mono_order (by omega)
          (cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (hZa_cm_req s hs))
      have hg_odd_cm : CmLe S.P 3 (decodeLate lv lamf hse w s) (min ε_odd (min (S.P.lo / 4) (1 / 4)) / (2 * Λ ^ 3)) := by
        have h1 := mul_le_mul_of_nonneg_left (hMΩ_bJ_le_g.trans (min_le_right _ _)) hCsob3_pos.le
        rw [mul_div_cancel₀ _ hCsob3_pos.ne'] at h1
        exact cmLe_mono_C (h1.trans (min_le_right _ _)) hg_cm3
      have hres := odd_ops_from_cm3 ϱ hP hεodd_pos hOddOps none (Bhat := cf.Bhat s) (Φ := fun _ => 0) (Z := Za s)
        zero_lt_one (lt_of_lt_of_le (inv_pos.2 hΛ_pos) hlo) hΛ hhi (hZa_props s hs).1 hg_M.per hg_M.c1
        hZa_odd_cm hg_odd_cm (fun _ => neg_zero.symm) (hZa_props s hs).2.1 (hg_odd s hs) p hp
      exact ⟨hres.2.1, hres.2.2⟩
    have hrf_refl : LateRefReflSymm ϱ 1 S.P m (Icc (lv.se lamf) 0) (lateRf ϱ lv lamf hse cf Za w) :=
      hRefOdd le_rfl fun s hs => ⟨(hcf_Λ cf hcf s hs).1, (hcf_Λ cf hcf s hs).2.1, (hZa_props s hs).1,
        cmLe_mono_C ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) (hZa_cm_req s hs),
        (hZa_props s hs).2.1, fun _ => neg_zero.symm, fun p hp => by
          dsimp only [lateRf, lateCr]
          rw [maskE_eq_of_mem (mem_E_neg_iff.2 hp), maskE_eq_of_mem hp]; exact (hodd_ops s hs p hp).1⟩
    have hv_odd_E := hSol_refl _ (fI cf) _ d₀_J hrf_ok hrf_refl
      ⟨hfI_gr.per, hfI_gr.c1, HmLe_mono_m (Nat.sub_le m 1) hfI_gr.bound⟩
      (Src_mono_m (Nat.sub_le m 1) hF_src)
      (fun p _ => hfI_odd p)
      (fun s hs p hp => by
        have hFa_o : Fa cf s (-p) = -Fa cf s p := (hcf_ok_all cf (h𝒦 cf hcf)).2.2.2.2.2.2 s hs p hp
        dsimp only [lateF]; simp only [hs, ↓reduceIte]
        rw [maskE_eq_of_mem (mem_E_neg_iff.2 hp), maskE_eq_of_mem hp, hFa_o, (hodd_ops s hs p hp).2]; ring)
    intro τ p
    rw [hTJ_apply cf hcf w hwB τ]
    by_cases hp : p.2 ∈ S.P.E
    · have hp_neg : (-p).2 ∈ S.P.E := mem_E_neg_iff.2 hp
      have hhm := HmLe_smul (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hwhm τ.1 τ.2))
      rw [abs_of_pos (inv_pos.2 (hOm_pos _)), mul_left_comm, inv_mul_cancel₀ (hOm_pos _).ne', mul_one] at hhm
      have hper : PerX 1 (fun q => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vOf cf w τ.1 q) := fun q => by
        have hp1 := hts.src.per τ.1 τ.2 q; simp only [Nat.cast_one] at hp1; dsimp only; rw [hp1]
      have hco : ContinuousOn (fun q => (lv.Omega lamf (lv.se lamf) τ.1)⁻¹ * vOf cf w τ.1 q) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hts.src.cont τ.1 τ.2)
      have heq1 := cylHmRep_ofFn_eq_of_continuousOn le_rfl hP (by omega) hbJ_pos.le hper hco hhm ⟨trivial, hp⟩
      have heq2 := cylHmRep_ofFn_eq_of_continuousOn le_rfl hP (by omega) hbJ_pos.le hper hco hhm ⟨trivial, hp_neg⟩
      rw [heq2, heq1]; dsimp only [vOf] at hv_odd_E ⊢; rw [hv_odd_E τ.1 τ.2 p hp]; ring
    · have hp_neg : (-p).2 ∉ S.P.E := mt mem_E_neg_iff.1 hp
      rw [(cylHmRep_spec le_rfl hP (by omega) _).2.2.1 (-p) hp_neg,
        (cylHmRep_spec le_rfl hP (by omega) _).2.2.1 p hp, neg_zero]
  have hcont : ∀ (cn : ℕ → Coeffs) (cf : Coeffs) (un : ℕ → X_J) (u : X_J),
      (∀ k, cn k ∈ 𝒦) → cf ∈ 𝒦 → Coeffs.Tendsto (lv.se lamf) cn cf →
      (∀ k, un k ∈ B_J) → u ∈ B_J → Tendsto un atTop (𝓝 u) →
      Tendsto (fun k => T_J (cn k) (un k)) atTop (𝓝 (T_J cf u)) := by
    intro cn cf un u hcn hcf hcn_tend hun hu hun_tend
    obtain ⟨hrf_0, hF_0_src, _⟩ := hrfF_ok cf hcf u hu
    obtain ⟨_, hv_0_whm⟩ := hv_props cf hcf u hu
    have hg_unif := decodeLate_unif_tendsto hP hm hse hh_pos hun_tend
    have hΦ0_cm : FieldCmLe (m + 2) (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) Λ := fieldCmLe_zero' hΛ_pos.le
    have htq_fixed := hTqTend (N := 1) (k := none) (a := lv.se lamf) (b := 0)
      (lam := cf.lam) (Bhat := cf.Bhat) (lamn := fun k => (cn k).lam) (Bhatn := fun k => (cn k).Bhat)
      (Φ := fun _ _ => 0) (Φn := fun _ _ _ => 0) (Z := Za) (Zn := fun _ => Za)
      (u := decodeLate lv lamf hse u)
      le_rfl trivial hse
      (fun s hs => by
        have hb := (decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hu hs).2.1
        exact ⟨hb.per, hb.c1, hmLe_mono_C' hP (by positivity)
          (hMΩ_bJ_le_g.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hb.bound⟩)
      (decodeLate_hmContOn hP (by omega) lv lamf hse u)
      (fun s hs => ⟨(hcf_Λ cf hcf s hs).1, (hcf_Λ cf hcf s hs).2.1, (hcf_Λ cf hcf s hs).2.2,
        fun _ => rfl, hΦ0_cm, (hZa_props s hs).1,
        cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
          (hZa_cm_req s hs)⟩)
      (fun k s hs => ⟨(hcf_Λ (cn k) (hcn k) s hs).1, (hcf_Λ (cn k) (hcn k) s hs).2.1, (hcf_Λ (cn k) (hcn k) s hs).2.2,
        fun _ => rfl, hΦ0_cm, (hZa_props s hs).1,
        cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
          (hZa_cm_req s hs)⟩)
      (fun ε hε => by
        obtain ⟨n₀, hn₀⟩ := hcn_tend.2 ε hε
        exact ⟨n₀, fun k hk s hs => ⟨((hn₀ k hk).2 s hs).1, ((hn₀ k hk).2 s hs).2.2,
          by simpa [sub_self] using fieldCmLe_zero' (m := m + 2) hε.le,
          cmLe_congr hP (fun _ _ => by ring) (cmLe_zero hε.le)⟩⟩)
    have hcrF_unif : (∀ ε > 0, ∃ n₀, ∀ k ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
        HmLe 1 S.P (m - 1) (fun p => (lateRf ϱ lv lamf hse (cn k) Za (un k)).cr s p -
          (lateRf ϱ lv lamf hse cf Za u).cr s p) ε) ∧
      (∀ ε > 0, ∃ n₀, ∀ k ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
        HmLe 1 S.P (m - 1) (fun p => lateF ϱ lv lamf hse (cn k) Za (Fa (cn k)) (un k) s p -
          lateF ϱ lv lamf hse cf Za (Fa cf) u s p) ε) := by
      have hboth : ∀ ε > 0, ∃ n₀, ∀ k ≥ n₀, ∀ s ∈ Icc (lv.se lamf) 0,
          HmLe 1 S.P (m - 1) (fun p => (lateRf ϱ lv lamf hse (cn k) Za (un k)).cr s p -
            (lateRf ϱ lv lamf hse cf Za u).cr s p) ε ∧
          HmLe 1 S.P (m - 1) (fun p => lateF ϱ lv lamf hse (cn k) Za (Fa (cn k)) (un k) s p -
            lateF ϱ lv lamf hse cf Za (Fa cf) u s p) ε := by
        intro ε hε
        let Mq : ℝ := max C_qd (C_qd * (MΩ * b_J)) + 1
        have hMq_pos : 0 < Mq := by dsimp only [Mq]; positivity
        obtain ⟨n₁, hn₁⟩ := hg_unif (ε / (3 * Mq)) (by positivity)
        obtain ⟨n₂, hn₂⟩ := htq_fixed.1 (ε / 2) (by positivity)
        obtain ⟨n₃, hn₃⟩ := htq_fixed.2 (ε / 3) (by positivity)
        obtain ⟨n₄, hn₄⟩ := hFa_cont cn cf (fun k => h𝒦 (cn k) (hcn k)) (h𝒦 cf hcf) hcn_tend (ε / 3) (by positivity)
        refine ⟨max (max n₁ n₂) (max n₃ n₄), fun k hk s hs => ?_⟩
        have hk1 : n₁ ≤ k := ((le_max_left _ _).trans (le_max_left _ _)).trans hk
        have hk2 : n₂ ≤ k := ((le_max_right _ _).trans (le_max_left _ _)).trans hk
        have hk3 : n₃ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
        have hk4 : n₄ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
        have hrefk : RefOK S.P m Λ ε_qd 1 ((cn k).lam s) ((cn k).Bhat s) (fun _ => 0) (Za s) :=
          ⟨(hcf_Λ (cn k) (hcn k) s hs).1, (hcf_Λ (cn k) (hcn k) s hs).2.1, (hcf_Λ (cn k) (hcn k) s hs).2.2,
            hΦ0_cm, fun _ => rfl, (hZa_props s hs).1,
            cmLe_mono_C ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) (hZa_cm_req s hs)⟩
        have hqd := hQD 1 ((cn k).lam s) ((cn k).Bhat s) none (fun _ => 0) (Za s)
          (decodeLate lv lamf hse (un k) s) (decodeLate lv lamf hse u s)
          (MΩ * b_J) (ε / (3 * Mq)) le_rfl trivial hrefk (by positivity)
          (hMΩ_bJ_le_g.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) (by positivity)
          (decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos (hun k) hs).2.1
          (decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hu hs).2.1
          (hn₁ k hk1 s hs)
        have h1 : C_qd * (ε / (3 * Mq)) ≤ ε / 2 := by
          have hle : C_qd ≤ Mq := by dsimp only [Mq]; linarith [le_max_left C_qd (C_qd * (MΩ * b_J))]
          calc C_qd * (ε / (3 * Mq)) ≤ Mq * (ε / (3 * Mq)) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = ε / 3 := by field_simp [hMq_pos.ne']
            _ ≤ ε / 2 := by linarith
        have h2 : C_qd * (MΩ * b_J) * (ε / (3 * Mq)) ≤ ε / 3 := by
          have hle : C_qd * (MΩ * b_J) ≤ Mq := by dsimp only [Mq]; linarith [le_max_right C_qd (C_qd * (MΩ * b_J))]
          calc C_qd * (MΩ * b_J) * (ε / (3 * Mq)) ≤ Mq * (ε / (3 * Mq)) := mul_le_mul_of_nonneg_right hle (by positivity)
            _ = ε / 3 := by field_simp [hMq_pos.ne']
        constructor
        · have ht2 := hn₂ k hk2 s hs; simp only [Nat.cast_one] at ht2
          have ha := HmLe_add (by positivity) (by positivity)
            (hmLe_mono_C' hP (by positivity) h1 hqd.1) ht2
          rw [add_halves] at ha
          exact HmLe_congr_E (fun p hp => by
            dsimp only [lateRf, lateCr]; rw [maskE_eq_of_mem hp, maskE_eq_of_mem hp]; ring) ha
        · have ht3 := hn₃ k hk3 s hs; simp only [Nat.cast_one] at ht3
          have ha1 := HmLe_add (by positivity) (by positivity)
            (HmLe_mono_m (Nat.sub_le m 1) (hn₄ k hk4 s hs))
            (hmLe_mono_C' hP (by positivity) h2 hqd.2)
          have ha2 := HmLe_add (by positivity) (by positivity) ha1 ht3
          have hsum3 : ε / 3 + ε / 3 + ε / 3 = ε := by ring
          rw [hsum3] at ha2
          exact HmLe_congr_E (fun p hp => by
            dsimp only [lateF]; simp only [hs, ↓reduceIte, maskE_eq_of_mem hp]; ring) ha2
      exact ⟨fun ε hε => let ⟨n₀, hn₀⟩ := hboth ε hε; ⟨n₀, fun k hk s hs => (hn₀ k hk s hs).1⟩,
        fun ε hε => let ⟨n₀, hn₀⟩ := hboth ε hε; ⟨n₀, fun k hk s hs => (hn₀ k hk s hs).2⟩⟩
    have hrf_tend : LateRefTendsto ϱ 1 S.P m (lv.se lamf) (lv.Omega lamf (lv.se lamf))
        (fun k => lateRf ϱ lv lamf hse (cn k) Za (un k)) (lateRf ϱ lv lamf hse cf Za u) := by
      refine hRefTend (N := 1) (se := lv.se lamf) (wt := lv.Omega lamf (lv.se lamf))
        (M_cr := lv.L ^ (-Pm_t)) le_rfl hse trivial (fun _ => rfl) (by positivity)
        (fun s _ => (hOm_pos s).le) ⟨MΩ, hOm_le⟩ ?_ ?_
      · intro r hr
        have hok_r : r.OK 1 S.P m (Icc (lv.se lamf) 0) lv lamf C₀_pw (lv.L ^ (-Pm_t)) ∧
            ∀ s ∈ Icc (lv.se lamf) 0, Λ⁻¹ ≤ r.lam s ∧ r.lam s ≤ Λ ∧ |r.Bhat s| ≤ Λ ∧
              r.Φ s = (fun _ => 0) ∧ r.Z s = Za s := by
          rcases hr with rfl | ⟨k, rfl⟩
          · exact ⟨hrf_0, fun s hs => ⟨(hcf_Λ cf hcf s hs).1, (hcf_Λ cf hcf s hs).2.1, (hcf_Λ cf hcf s hs).2.2, rfl, rfl⟩⟩
          · exact ⟨(hrfF_ok (cn k) (hcn k) (un k) (hun k)).1,
              fun s hs => ⟨(hcf_Λ (cn k) (hcn k) s hs).1, (hcf_Λ (cn k) (hcn k) s hs).2.1, (hcf_Λ (cn k) (hcn k) s hs).2.2, rfl, rfl⟩⟩
        refine ⟨hok_r.1.meas.1, hok_r.1.meas.2.1,
          fun p _ => ⟨(hok_r.1.meas.2.2 p).1, (hok_r.1.meas.2.2 p).2.1⟩,
          fun z => (hok_r.1.meas.2.2 z).2.2, fun s hs => ?_⟩
        obtain ⟨hlo, hhi, hBh, hΦ, hZ⟩ := hok_r.2 s hs
        have hcr_s := hok_r.1.cr_bd s hs
        exact ⟨hlo, hhi, hBh, by rw [hΦ]; exact fun _ => rfl, by rw [hΦ]; exact hΦ0_cm,
          by rw [hZ]; exact (hZa_props s hs).1,
          by rw [hZ]; exact cmLe_mono_C ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) (hZa_cm_req s hs),
          hcr_s.per, hcr_s.c1.continuousOn, HmLe_mono_m (Nat.sub_le m 1) hcr_s.bound⟩
      · intro ε hε
        obtain ⟨n₁, hn₁⟩ := hcn_tend.2 ε hε
        obtain ⟨n₂, hn₂⟩ := hcrF_unif.1 ε hε
        refine ⟨max n₁ n₂, fun k hk s hs => ?_⟩
        have h1 := (hn₁ k ((le_max_left _ _).trans hk)).2 s hs
        have h2 := hn₂ k ((le_max_right _ _).trans hk) s hs
        refine ⟨h1.1, h1.2.2,
          by dsimp only [lateRf]; simpa [sub_self] using fieldCmLe_zero' (m := m + 2) hε.le,
          by dsimp only [lateRf]; exact cmLe_congr hP (fun _ _ => by ring) (cmLe_zero hε.le), ?_⟩
        simpa only [Nat.cast_one] using h2
    have hfI_unif : ∀ ε > 0, ∃ n₀, ∀ k ≥ n₀, HmLe 1 S.P (m - 1) (fun p => fI (cn k) p - fI cf p) ε := by
      intro ε hε
      obtain ⟨n₀, hn₀⟩ := hZpI_cont cn cf hcn hcf hcn_tend ε hε
      exact ⟨n₀, fun k hk => HmLe_congr_E (fun p _ => by dsimp only [fI]; ring) (hn₀ k hk)⟩
    have hv_tend := hSol_cont _ _ (fun k => fI (cn k)) (fI cf) _ _ d₀_J
      (fun k => (hrfF_ok (cn k) (hcn k) (un k) (hun k)).1) hrf_0 hrf_tend
      (fun k => let h := (hfI_ok (cn k) (hcn k)).1; ⟨h.per, h.c1, HmLe_mono_m (Nat.sub_le m 1) h.bound⟩)
      (hfI_ok cf hcf).1
      (fun k => Src_mono_m (Nat.sub_le m 1) (hrfF_ok (cn k) (hcn k) (un k) (hun k)).2.1)
      hF_0_src hfI_unif hcrF_unif.2
    exact late_contCyl_div_Omega_tendsto hP hh_pos hbJ_pos
      (fun k => (hv_props (cn k) (hcn k) (un k) (hun k)).2) hv_0_whm hv_tend
      (fun k => hTJ_apply (cn k) (hcn k) (un k) (hun k)) (hTJ_apply cf hcf u hu)
  obtain ⟨wStar, hwStar, hwStar_cont⟩ := two_norm_quasilinear_iteration (Conv := Coeffs.Tendsto (lv.se lamf))
    hBJ_closed h0BJ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hbJ_pos.le
    hself hcontr hfirst hcont
  let g : Coeffs → ℝ → ℝ × ℝ → ℝ := fun cf => decodeLate lv lamf hse (wStar cf)
  refine ⟨n, Zc, g,
    fun s hs => ⟨(hZa_props s hs).1, (hZa_props s hs).2.1, (hZa_props s hs).2.2.2.2⟩,
    hZa_hc, hZa_ftc, ?_, ?_⟩
  · intro cf hcf
    obtain ⟨hwB, hwFix, _, _, hwSym⟩ := hwStar cf hcf
    have hwS : wStar cf ∈ S_J := hwSym S_J hSJ_closed h0SJ (hodd_inv cf hcf)
    obtain ⟨hts, hv_whm⟩ := hv_props cf hcf (wStar cf) hwB
    have hg_eq_v : ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
        g cf s p = vOf cf (wStar cf) s p := fun s hs p hp => by
      have hτ : Set.projIcc (lv.se lamf) 0 hse s = ⟨s, hs⟩ := Set.projIcc_of_mem hse hs
      have hfix_τ : wStar cf ⟨s, hs⟩ = T_J cf (wStar cf) ⟨s, hs⟩ := by rw [hwFix]
      have hhm := HmLe_smul (lv.Omega lamf (lv.se lamf) s)⁻¹ (HmLe_mono_m (Nat.sub_le m 1) (hv_whm s hs))
      rw [abs_of_pos (inv_pos.2 (hOm_pos s)), mul_left_comm, inv_mul_cancel₀ (hOm_pos s).ne', mul_one] at hhm
      have hper : PerX 1 (fun q => (lv.Omega lamf (lv.se lamf) s)⁻¹ * vOf cf (wStar cf) s q) := fun q => by
        have hp1 := hts.src.per s hs q; simp only [Nat.cast_one] at hp1; dsimp only; rw [hp1]
      have hco : ContinuousOn (fun q => (lv.Omega lamf (lv.se lamf) s)⁻¹ * vOf cf (wStar cf) s q) (univ ×ˢ S.P.E) :=
        continuousOn_const.mul (hts.src.cont s hs)
      dsimp only [g, decodeLate]; rw [hτ, hfix_τ, hTJ_apply cf hcf (wStar cf) hwB ⟨s, hs⟩,
        cylHmRep_ofFn_eq_of_continuousOn le_rfl hP (by omega) hbJ_pos.le hper hco hhm ⟨trivial, hp⟩]
      field_simp [(hOm_pos s).ne']
    refine ⟨fun s hs => ?_, fun p hp => ?_, fun s hs => ?_, ?_, ?_⟩
    · have hgs := (decodeLate_slice_bounds hP hm hSob3 hSob1 hse hh_pos hbJ_pos hwB hs).2.1
      exact ⟨hgs.per, fun p => by dsimp only [g, decodeLate]; rw [hwS (Set.projIcc (lv.se lamf) 0 hse s) p]; ring,
        hgs.c1.continuousOn⟩
    · have hse_mem : lv.se lamf ∈ Icc (lv.se lamf) 0 := ⟨le_rfl, hse⟩
      rw [hg_eq_v _ hse_mem p hp, hts.init p hp]
      have hlift0 : liftZ S lamf 1 ∅ (fun _ => 0) (fun _ => 0) p = 0 := by simp [liftZ]
      rw [hlift0, add_zero]
    · exact HmLe_congr_E (fun p hp => (hg_eq_v s hs p hp).symm) (hv_whm s hs)
    · exact decodeLate_hmContOn hP (by omega) lv lamf hse (wStar cf)
    · intro s₁ hs₁ s₂ hs₂ p hp
      obtain ⟨hi, heq⟩ := hts.eqn s₁ hs₁ s₂ hs₂ p hp
      have hsub : uIcc s₁ s₂ ⊆ Icc (lv.se lamf) 0 := uIcc_subset_Icc hs₁ hs₂
      have hae : EqOn (fun σ => graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0)
            (fun q => Za σ q + g cf σ q) p - seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p)
          (fun σ => lateRHS ϱ S.P (lateRf ϱ lv lamf hse cf Za (wStar cf))
            (lateF ϱ lv lamf hse cf Za (Fa cf) (wStar cf)) σ (vOf cf (wStar cf) σ) p) (uIcc s₁ s₂) := fun σ hσ => by
        have hσJ := hsub hσ
        have hv_eq_dx : dx (vOf cf (wStar cf) σ) p = dx (g cf σ) p := by
          dsimp only [dx]; congr 1; ext x; exact (hg_eq_v σ hσJ (x, p.2) hp).symm
        have hlin_eq : linF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (Za σ) (vOf cf (wStar cf) σ) p =
            linF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (Za σ) (g cf σ) p := by
          dsimp only [linF]
          have h1 : (fun x => graphAZ ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (Za σ) (x, p.2) *
              vOf cf (wStar cf) σ (x, p.2)) =
            fun x => graphAZ ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (Za σ) (x, p.2) *
              g cf σ (x, p.2) := funext fun x => by rw [hg_eq_v σ hσJ (x, p.2) hp]
          have h2 := dxT_congr_E ϱ none (cf.lam σ) hP (Za σ)
            (q₁ := fun q => S.P.p q.2 * vOf cf (wStar cf) σ q)
            (q₂ := fun q => S.P.p q.2 * g cf σ q)
            (fun q hq => by rw [hg_eq_v σ hσJ q hq])
          rw [h1, h2, hg_eq_v σ hσJ p hp]
        dsimp only [lateRHS, lateRf, lateCr, lateF, Fa, g]
        simp only [hσJ, ↓reduceIte, maskE_eq_of_mem hp]
        rw [hlin_eq, hv_eq_dx]
        have hquad_def : quadQ ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (Za σ) (decodeLate lv lamf hse (wStar cf) σ) p =
            graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0)
              (fun q => Za σ q + decodeLate lv lamf hse (wStar cf) σ q) p -
            graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (Za σ) p -
            linF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (Za σ) (decodeLate lv lamf hse (wStar cf) σ) p +
            transportCoeff ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (Za σ) (decodeLate lv lamf hse (wStar cf) σ) p *
              dx (decodeLate lv lamf hse (wStar cf) σ) p := rfl
        rw [hquad_def]; ring
      constructor
      · rw [intervalIntegrable_iff] at hi ⊢
        exact hi.congr_fun_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ =>
          (hae (uIoc_subset_uIcc hσ)).symm)
      · rw [intervalIntegral.integral_congr hae, ← heq, hg_eq_v s₂ hs₂ p hp, hg_eq_v s₁ hs₁ p hp]
  · intro cn cf hcn hcf hcn_tend
    exact decodeLate_unif_tendsto hP hm hse hh_pos (hwStar_cont cn cf hcn hcf hcn_tend)

/-! ## Section 3: Gluing and Main Theorem `SQG.NonlinClose.pure_wave_of_earlyall` -/

/-- **Main Theorem (`SQG.pure_wave`, `sqg.tex` §11.4, lines 2193–2213):**
Literal type match with `SQG.pure_wave` (`Sqg/Strip/Nonlinear.lean:251–273`), parameterized by
`hEA : EarlyAllFamilyType` (instantiated in `Nonlinear.lean` via `SQG.Cyl.earlyall_family`). -/
theorem pure_wave_of_earlyall (hEA : EarlyAllFamilyType) (ϱ : GevreyBump)
    {S : Shear} {c C : ℝ} (hS : GoodShear S c C) (cr Cr α₀ : ℝ) (hcr : 0 < cr)
    (hα₀ : 0 < α₀) (m : ℕ) (hm : 8 ≤ m) :
    ∃ Cm L₀ : ℝ, ∀ (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ) (𝒦 : Set Coeffs),
      L₀ ≤ lv.L → LevelOK lv → Tuned S lv.L lamf q Pv →
      (∀ cf ∈ 𝒦, cf.OK cr Cr lv lamf) → Coeffs.Compact (lv.se lamf) 𝒦 →
      ∃ Zp : Coeffs → ℝ → ℝ × ℝ → ℝ,
        (∀ cf ∈ 𝒦,
          (∀ s ∈ Icc cf.s0 0, PerX 1 (Zp cf s) ∧ OddGraph (Zp cf s) ∧ GraphOK S.P (Zp cf s)) ∧
          ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zp cf a.1 a.2)
            (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) ∧
          IsGraphSol ϱ none S.P (Icc cf.s0 0) cf.lam cf.Bhat (fun _ _ => 0) (Zp cf) ∧
          -- (e:pureearlier)
          WHmLe 1 S.P m (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) (Zp cf)
            (lv.Q ^ Cm * lv.r lamf (lv.se lamf)) ∧
          -- (e:purelater)
          ∀ s ∈ Icc (lv.se lamf) 0,
            HmLe 1 S.P m (fun p => Zp cf s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
              (lv.r lamf s / lv.L ^ 10)) ∧
        ∀ (cn : ℕ → Coeffs) (cf : Coeffs), (∀ n, cn n ∈ 𝒦) → cf ∈ 𝒦 →
          Coeffs.Tendsto (lv.se lamf) cn cf →
          JoinedTendsto' 1 S.P (m - 1) (lv.se lamf) (fun n => (cn n).s0) cf.s0
            (fun n => Zp (cn n)) (Zp cf) := by
  have hP := hS.strip
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  obtain ⟨Cm_I, Cm_tr, L₀_I, _, _, _, hEarly⟩ :=
    pure_wave_early_part hEA ϱ hS cr Cr α₀ hcr hα₀ m hm
  obtain ⟨A', L₀_J, hA'_11, _, hLate⟩ :=
    pure_wave_late_part ϱ hS cr Cr hcr m hm (Cm_tr := Cm_tr)
  obtain ⟨C_Z1_raw, L₀_Z1, hZ1_raw⟩ := SQG.Z1_bounds hS (m + 3)
  let C_Z1 : ℝ := max C_Z1_raw 1
  have hCZ1_pos : 0 < C_Z1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C_hm, hChm_pos, hHmCm⟩ := hmLe_of_cmLe hP m
  obtain ⟨C_sob3, hCsob3_pos, hSob3⟩ := sobolevRep_cmLe hP 3
  obtain ⟨ε_gf, d_gf, hεgf_pos, _, hGF_jc⟩ := graphF_joint_continuousOn ϱ hP
  obtain ⟨C_fr, L₀_fr, hFreeze⟩ := Coeffs.freeze cr Cr (S.lamC / 2) S.lamC hcr (half_pos hlc) 14
  obtain ⟨L₀_S, _, hSbd⟩ := Terminal.level_S_bound hS 1 zero_lt_one
  let ε_ok : ℝ := min (min (S.P.lo / 2) (1 / 2)) (ε_gf / (2 * (max 1 (2 * S.lamC)) ^ 3))
  have hεok_pos : 0 < ε_ok := lt_min (lt_min (by linarith [hP.lo_pos]) (by norm_num)) (div_pos hεgf_pos (by positivity))
  let P_dec : ℝ := Cm_I + 9002 + |log (max (C_sob3 / ε_ok) 1)|
  obtain ⟨L₀_dec, _, hDec⟩ := Nonlinear.re_superpoly_decay P_dec
  obtain ⟨L₀_qfr, _, hQfr⟩ := L_rpow_le_Q_div (C_fr + 1) (1 / min (S.lamC / 4) 1) (by positivity)
  let L_num : ℝ := max (max (2 * C_hm + 1) (2 * C_sob3 * (C_Z1 + 2) / ε_ok + 1)) (max (2 * C_sob3 / ε_ok + 1) 3)
  let L₀ : ℝ := max (max (max L₀_I L₀_J) (max L₀_Z1 L₀_fr)) (max (max L₀_S L₀_dec) (max L₀_qfr L_num))
  refine ⟨Cm_I, L₀, fun lv lamf q Pv 𝒦 hL hlv hT h𝒦 hComp => ?_⟩
  have hL_I : L₀_I ≤ lv.L := ((le_max_left L₀_I L₀_J).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_J : L₀_J ≤ lv.L := ((le_max_right L₀_I L₀_J).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hL
  have hL_Z1 : L₀_Z1 ≤ lv.L := ((le_max_left L₀_Z1 L₀_fr).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_fr : L₀_fr ≤ lv.L := ((le_max_right L₀_Z1 L₀_fr).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hL
  have hL_S : L₀_S ≤ lv.L := ((le_max_left L₀_S L₀_dec).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_dec : L₀_dec ≤ lv.L := ((le_max_right L₀_S L₀_dec).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL
  have hL_qfr : L₀_qfr ≤ lv.L := ((le_max_left L₀_qfr L_num).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hL_num : L_num ≤ lv.L := ((le_max_right L₀_qfr L_num).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL
  have hL3 : 3 ≤ lv.L := ((le_max_right _ 3).trans (le_max_right _ _)).trans hL_num
  have hLpos : 0 < lv.L := by linarith
  have hL1 : 1 ≤ lv.L := by linarith
  have hQpos : 0 < lv.Q := by rw [hlv.Q_eq]; exact exp_pos _
  have hQ_ge3 : 3 ≤ lv.Q := by
    have hL_le_Q : lv.L ≤ lv.Q := by
      rw [hlv.Q_eq]; calc lv.L = exp (log lv.L) := (exp_log hLpos).symm
        _ ≤ exp (log lv.L ^ 2) := Real.exp_le_exp.mpr (by
            have hlog : 1 ≤ log lv.L := by
              calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
                _ ≤ log lv.L := log_le_log (exp_pos _) (by linarith [Real.exp_one_lt_d9])
            nlinarith)
    exact hL3.trans hL_le_Q
  have hlamf_lo : S.lamC / 2 ≤ lamf := hT.near
  have hlamf_hi : lamf ≤ S.lamC := hT.lt.le
  have hlamf_pos : 0 < lamf := by linarith
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have hS_le : lv.S lamf ≤ lv.L ^ (14 : ℝ) := by
    have h1 := (hSbd lv lamf q Pv hL_S hlv.Q_eq hT).2.2.2.2
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hse_lt_0 : lv.se lamf < 0 := by
    have hSpos : 0 < lv.S lamf := (hSbd lv lamf q Pv hL_S hlv.Q_eq hT).2.1
    show -lv.S lamf < 0; linarith
  have hcf_basic : ∀ cf ∈ 𝒦, cf.s0 < lv.se lamf ∧ ContinuousOn cf.lam (Icc cf.s0 0) ∧
      ∀ s ∈ Icc cf.s0 0, lamf ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) := fun cf hcf => by
    obtain ⟨_, hlam_c, hlam_bd⟩ := coeffs_lam_bounds hcr hlamf_pos hLpos hlv (h𝒦 cf hcf)
    have hfr := hFreeze lv lamf cf hL_fr hlv hlamf_lo hlamf_hi (h𝒦 cf hcf)
    refine ⟨by linarith [hfr.2.2.2, Real.rpow_pos_of_pos hLpos (14 : ℝ)], hlam_c, fun s hs => ?_⟩
    obtain ⟨h1, h2⟩ := hlam_bd s hs
    exact ⟨h1, by rw [show (3000 : ℝ) = ((3000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h2⟩
  obtain ⟨ZpI, hZpI_all, hZpI_cont⟩ := hEarly lv lamf q Pv 𝒦 hL_I hlv hT h𝒦 hComp
  have hZpI_se_cont : ∀ (cn : ℕ → Coeffs) (cf : Coeffs), (∀ k, cn k ∈ 𝒦) → cf ∈ 𝒦 →
      Coeffs.Tendsto (lv.se lamf) cn cf →
      ∀ ε > 0, ∃ n₀, ∀ k ≥ n₀,
        HmLe 1 S.P (m - 1) (fun p => ZpI (cn k) (lv.se lamf) p - ZpI cf (lv.se lamf) p) ε := by
    intro cn cf hcn hcf hcn_tend ε hε
    obtain ⟨n₀, hn₀⟩ := hZpI_cont cn cf hcn hcf hcn_tend ε hε
    refine ⟨n₀, fun k hk => ?_⟩
    have h1 := hn₀ k hk 1 ⟨zero_le_one, le_rfl⟩
    have ht1 : ∀ s0 : ℝ, timeI s0 (lv.se lamf) 1 = lv.se lamf := fun s0 => by unfold timeI; ring
    simpa only [ht1, Nat.cast_one] using h1
  obtain ⟨n, Zc, g, hZa_props, hZa_hc, hZa_ftc, hg_all, hg_cont⟩ :=
    hLate lv lamf q Pv 𝒦 ZpI hL_J hlv hT h𝒦 hComp
      (fun cf hcf => ⟨((hZpI_all cf hcf).1 _ ⟨(hcf_basic cf hcf).1.le, le_rfl⟩).1,
        ((hZpI_all cf hcf).1 _ ⟨(hcf_basic cf hcf).1.le, le_rfl⟩).2.1,
        ((hZpI_all cf hcf).1 _ ⟨(hcf_basic cf hcf).1.le, le_rfl⟩).2.2,
        (hZpI_all cf hcf).2.2.2.2⟩)
      hZpI_se_cont
  let Za : ℝ → ℝ × ℝ → ℝ := fun s p => seriesSum n Zc (lv.r lamf s) p
  let Zp : Coeffs → ℝ → ℝ × ℝ → ℝ := fun cf s p =>
    if s ≤ lv.se lamf then ZpI cf s p else Za s p + g cf s p
  let re : ℝ := lv.r lamf (lv.se lamf)
  have hre_pos : 0 < re := by dsimp only [re]; unfold Level.r; positivity
  have hZ1_cm : CmLe S.P (m + 3) (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) C_Z1 :=
    cmLe_mono_C (le_max_left _ _) (hZ1_raw lv.L lamf q Pv hL_Z1 hT)
  have hZ1_per : PerX 1 (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) := fun p => by
    unfold Z1; rw [mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hZ1_hm : HmLe 1 S.P m (Z1 S lamf (lv.L ^ 12)⁻¹ q Pv) (C_hm * C_Z1) := by
    have h1 := hHmCm zero_lt_one hCZ1_pos.le hZ1_per (cmLe_mono_order (by omega) hZ1_cm)
    rwa [Real.sqrt_one, mul_one] at h1
  have hQ_re_small : (lv.Q ^ (3000 : ℝ)) ^ 3 * (C_sob3 * (lv.Q ^ Cm_I * re)) ≤ ε_ok := by
    obtain ⟨hdec1, _⟩ := hDec lv lamf hL_dec hlv hlamf_pos
    have hQpow : (lv.Q ^ (3000 : ℝ)) ^ 3 * (C_sob3 / ε_ok) * lv.Q ^ Cm_I ≤ lv.Q ^ P_dec := by
      let M0 : ℝ := max (C_sob3 / ε_ok) 1
      have h1 : C_sob3 / ε_ok ≤ M0 := le_max_left _ _
      have h2 : M0 ≤ lv.Q ^ (|log M0| + 1) := by
        have hpos : 0 < M0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hlogQ : 1 ≤ log lv.Q := by
          calc (1 : ℝ) = log (exp 1) := (log_exp 1).symm
            _ ≤ log lv.Q := log_le_log (exp_pos _) (by linarith [Real.exp_one_lt_d9])
        calc M0 = exp (log M0) := (exp_log hpos).symm
          _ ≤ exp (log lv.Q * (|log M0| + 1)) := Real.exp_le_exp.mpr (by
              have h3 : log M0 ≤ |log M0| := le_abs_self _
              nlinarith [abs_nonneg (log M0)])
          _ = lv.Q ^ (|log M0| + 1) := (Real.rpow_def_of_pos hQpos _).symm
      have h3 : (lv.Q ^ (3000 : ℝ)) ^ 3 = lv.Q ^ (9000 : ℝ) := by
        rw [← Real.rpow_natCast (lv.Q ^ (3000 : ℝ)) 3, ← Real.rpow_mul hQpos.le]; norm_num
      rw [h3]
      calc lv.Q ^ (9000 : ℝ) * (C_sob3 / ε_ok) * lv.Q ^ Cm_I
          ≤ lv.Q ^ (9000 : ℝ) * lv.Q ^ (|log M0| + 1) * lv.Q ^ Cm_I :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)) (by positivity)
        _ = lv.Q ^ (9000 + (|log M0| + 1) + Cm_I) := by
            rw [← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
        _ ≤ lv.Q ^ P_dec := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp only [P_dec, M0]; linarith)
    have hmul : (lv.Q ^ (3000 : ℝ)) ^ 3 * (C_sob3 / ε_ok) * (lv.Q ^ Cm_I * re) ≤ 1 := by
      calc (lv.Q ^ (3000 : ℝ)) ^ 3 * (C_sob3 / ε_ok) * (lv.Q ^ Cm_I * re)
          = ((lv.Q ^ (3000 : ℝ)) ^ 3 * (C_sob3 / ε_ok) * lv.Q ^ Cm_I) * re := by ring
        _ ≤ lv.Q ^ P_dec * re := mul_le_mul_of_nonneg_right hQpow hre_pos.le
        _ ≤ 1 := hdec1
    have hres := mul_le_mul_of_nonneg_right hmul hεok_pos.le
    rw [one_mul] at hres
    have heq : (lv.Q ^ (3000 : ℝ)) ^ 3 * (C_sob3 / ε_ok) * (lv.Q ^ Cm_I * re) * ε_ok =
        (lv.Q ^ (3000 : ℝ)) ^ 3 * (C_sob3 * (lv.Q ^ Cm_I * re)) := by field_simp [hεok_pos.ne']
    linarith
  have hre_sob_small : C_sob3 * (lv.Q ^ Cm_I * re) ≤ ε_ok := by
    have hQ9 : 1 ≤ (lv.Q ^ (3000 : ℝ)) ^ 3 := one_le_pow₀ (Real.one_le_rpow (by linarith) (by norm_num))
    exact (le_mul_of_one_le_left (by positivity) hQ9).trans hQ_re_small
  have hZp_eq_J : ∀ cf ∈ 𝒦, ∀ s ∈ Icc (lv.se lamf) 0, ∀ p : ℝ × ℝ, p.2 ∈ S.P.E →
      Zp cf s p = Za s p + g cf s p := fun cf hcf s hs p hp => by
    dsimp only [Zp]
    split_ifs with hle
    · have hseq : s = lv.se lamf := le_antisymm hle hs.1
      subst hseq
      rw [(hg_all cf hcf).2.1 p hp]; ring
    · rfl
  refine ⟨Zp, ?_, ?_⟩
  · intro cf hcf
    obtain ⟨hZpI_sp, hZpI_whm, hZpI_hc, hZpI_mild, _⟩ := hZpI_all cf hcf
    obtain ⟨hg_sp, hg_init, hg_whm, hg_hc, hg_mild⟩ := hg_all cf hcf
    obtain ⟨hs0_lt_se, hlam_c0, hlam_bd0⟩ := hcf_basic cf hcf
    have hlam_I : ∀ s ∈ Icc cf.s0 (lv.se lamf), S.lamC / 2 ≤ cf.lam s ∧ cf.lam s ≤ lv.Q ^ (3000 : ℝ) := fun s hs => by
      have hsI : s ∈ Icc cf.s0 0 := ⟨hs.1, hs.2.trans hse_lt_0.le⟩
      exact ⟨hlamf_lo.trans (hlam_bd0 s hsI).1, (hlam_bd0 s hsI).2⟩
    have hlam_J : ∀ s ∈ Icc (lv.se lamf) 0, S.lamC / 4 ≤ cf.lam s ∧ cf.lam s ≤ max 1 (2 * S.lamC) := fun s hs => by
      obtain ⟨hfr_s, _, _, _⟩ := hFreeze lv lamf cf hL_fr hlv hlamf_lo hlamf_hi (h𝒦 cf hcf)
      have hsI : s ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
      have hwin : -(lv.L ^ (14 : ℝ)) ≤ s := by have : lv.se lamf = -lv.S lamf := rfl; linarith [hS_le, hs.1]
      have h0 := hfr_s s hsI hwin
      have hlam_s_pos : 0 < cf.lam s := lt_of_lt_of_le hlamf_pos (hlam_bd0 s hsI).1
      have hl_pos : 0 < lv.l := by rw [hlv.l_eq]; positivity
      have heta_nn : 0 ≤ cf.eta s * cf.lam s :=
        mul_nonneg ((by positivity : (0 : ℝ) ≤ cr * √(cf.lam s) / (lv.Q * lv.l ^ 11)).trans ((h𝒦 cf hcf).eta_bd s hsI).1) hlam_s_pos.le
      have hdl : |cf.lam s - lamf| ≤ lv.L ^ C_fr / lv.Q := by linarith [abs_nonneg (cf.Bhat s), abs_nonneg (cf.B s)]
      have hqfr := hQfr lv hL_qfr hlv
      have hdl_sm : lv.L ^ C_fr / lv.Q ≤ min (S.lamC / 4) 1 := by
        rw [div_le_iff₀ hQpos]
        have hmpos : 0 < min (S.lamC / 4) 1 := lt_min (by positivity) zero_lt_one
        have h1 : lv.L ^ C_fr ≤ lv.L ^ (C_fr + 1) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have h2 := mul_le_mul_of_nonneg_left hqfr hmpos.le
        rw [← mul_assoc, mul_one_div_cancel hmpos.ne', one_mul] at h2
        exact h1.trans h2
      have habs := abs_sub_le_iff.1 (hdl.trans (hdl_sm.trans (min_le_left _ _)))
      exact ⟨by linarith, (by linarith : cf.lam s ≤ 2 * S.lamC).trans (le_max_right _ _)⟩
    have hpurelater : ∀ s ∈ Icc (lv.se lamf) 0,
        HmLe 1 S.P m (fun p => Zp cf s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
          (lv.r lamf s / lv.L ^ 10) := fun s hs => by
      have hr_pos : 0 < lv.r lamf s := by unfold Level.r; positivity
      have hZa_per_diff : PerX 1 (fun p => Za s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) := fun p => by
        have h1 : Za s (p.1 + 2 * π * 1, p.2) = Za s p := (hZa_props s hs).1 p
        dsimp only; rw [h1, hZ1_per p]
      have hZa_hm := hHmCm zero_lt_one (by positivity) hZa_per_diff
        (cmLe_mono_order (by omega) (hZa_props s hs).2.2)
      rw [Real.sqrt_one, mul_one] at hZa_hm
      have h1 : C_hm * (lv.r lamf s / lv.L ^ 18) ≤ (lv.r lamf s / lv.L ^ 10) / 2 := by
        have hChm_le : 2 * C_hm ≤ lv.L := by
          have := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_num; linarith
        have hL8 : 2 * C_hm ≤ lv.L ^ 8 := hChm_le.trans (by
          calc lv.L = lv.L ^ 1 := (pow_one _).symm
            _ ≤ lv.L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num))
        have heq : lv.r lamf s / lv.L ^ 18 = (lv.r lamf s / lv.L ^ 10) / lv.L ^ 8 := by field_simp
        rw [heq]
        calc C_hm * ((lv.r lamf s / lv.L ^ 10) / lv.L ^ 8)
            = (C_hm / lv.L ^ 8) * (lv.r lamf s / lv.L ^ 10) := by ring
          _ ≤ (1 / 2) * (lv.r lamf s / lv.L ^ 10) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_div_iff₀ (pow_pos hLpos 8) (by norm_num)]; linarith
          _ = (lv.r lamf s / lv.L ^ 10) / 2 := by ring
      have hZa_hm' := hmLe_mono_C' hP (by positivity) h1 hZa_hm
      have hg_s := hg_whm s hs
      have h2 : lv.L ^ (-A') * re * lv.Omega lamf (lv.se lamf) s ≤ (lv.r lamf s / lv.L ^ 10) / 2 := by
        rw [mul_assoc, ← Nonlinear.r_eq_re_mul_Omega lv lamf s]
        have hpow : lv.L ^ (-A') ≤ lv.L ^ (-11 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        have h11 : lv.L ^ (-11 : ℝ) = (lv.L ^ 10)⁻¹ * lv.L⁻¹ := by
          rw [show (-11 : ℝ) = -((10 : ℕ) : ℝ) + (-1 : ℝ) by norm_num, Real.rpow_add hLpos,
            Real.rpow_neg hLpos.le, Real.rpow_natCast, Real.rpow_neg_one]
        have hinv : lv.L⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
        calc lv.L ^ (-A') * lv.r lamf s ≤ (lv.L ^ 10)⁻¹ * lv.L⁻¹ * lv.r lamf s :=
              mul_le_mul_of_nonneg_right (h11 ▸ hpow) hr_pos.le
          _ ≤ (lv.L ^ 10)⁻¹ * (1 / 2) * lv.r lamf s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by positivity)) hr_pos.le
          _ = (lv.r lamf s / lv.L ^ 10) / 2 := by field_simp
      have hg_s' := hmLe_mono_C' hP (mul_nonneg (by positivity) (exp_pos _).le) h2 hg_s
      have hadd := HmLe_add (by positivity) (by positivity) hZa_hm' hg_s'
      rw [add_halves] at hadd
      exact HmLe_congr_E (fun p hp => by rw [hZp_eq_J cf hcf s hs p hp]; ring) hadd
    have hZp_hm_I : ∀ s ∈ Icc cf.s0 (lv.se lamf), HmLe 1 S.P m (Zp cf s) (lv.Q ^ Cm_I * re) := fun s hs => by
      have hω_le1 : lv.omega lamf α₀ s ≤ 1 := (lv.omega_bounds lamf α₀ s hα₀.le hLpos.le hh_pos.le hs.2).2
      have h1 := hmLe_mono_C' hP (mul_nonneg (by positivity) (exp_pos _).le)
        (mul_le_of_le_one_right (by positivity) hω_le1) (hZpI_whm s hs)
      exact HmLe_congr_E (fun p _ => by dsimp only [Zp]; simp only [hs.2, ↓reduceIte]) h1
    have hZp_hm_J : ∀ s ∈ Icc (lv.se lamf) 0, HmLe 1 S.P m (Zp cf s) ((C_hm * C_Z1 + 1) / lv.L ^ 10) := fun s hs => by
      have hr_pos : 0 < lv.r lamf s := by unfold Level.r; positivity
      have hr_le : lv.r lamf s ≤ 1 / lv.L ^ 22 := by
        unfold Level.r; exact div_le_div_of_nonneg_right
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hh_pos.le hs.2)) (by positivity)
      have h1 : HmLe 1 S.P m (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (lv.r lamf s * (C_hm * C_Z1)) := by
        have hs' := HmLe_smul (lv.r lamf s) hZ1_hm; rwa [abs_of_pos hr_pos] at hs'
      have hadd := HmLe_add (by positivity) (by positivity) (hpurelater s hs) h1
      refine hmLe_mono_C' hP (by positivity) ?_ (HmLe_congr_E (fun p _ => by ring) hadd)
      have hL10 : lv.L ^ 10 ≤ lv.L ^ 22 := pow_le_pow_right₀ hL1 (by norm_num)
      have hr_le10 : lv.r lamf s ≤ 1 / lv.L ^ 10 := hr_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) hL10)
      have hr_le1 : lv.r lamf s ≤ 1 := hr_le.trans (div_le_one_of_le₀ (one_le_pow₀ hL1) (by positivity))
      have hterm1 : lv.r lamf s / lv.L ^ 10 ≤ 1 / lv.L ^ 10 :=
        div_le_div_of_nonneg_right hr_le1 (by positivity)
      have hterm2 : lv.r lamf s * (C_hm * C_Z1) ≤ (C_hm * C_Z1) / lv.L ^ 10 := by
        rw [div_eq_mul_inv, mul_comm (C_hm * C_Z1)]
        exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hr_le10) (by positivity)
      linarith [show 1 / lv.L ^ 10 + (C_hm * C_Z1) / lv.L ^ 10 = (C_hm * C_Z1 + 1) / lv.L ^ 10 by ring]
    have hZp_sp_all : ∀ s ∈ Icc cf.s0 0,
        PerX 1 (Zp cf s) ∧ OddGraph (Zp cf s) ∧ ContinuousOn (Zp cf s) (univ ×ˢ S.P.E) := fun s hs => by
      dsimp only [Zp]
      split_ifs with hle
      · exact hZpI_sp s ⟨hs.1, hle⟩
      · have hsJ : s ∈ Icc (lv.se lamf) 0 := ⟨le_of_not_ge hle, hs.2⟩
        have hZa_c : ContinuousOn (Za s) (univ ×ˢ S.P.E) := by
          have h1 := (hZa_props s hsJ).2.2.1.continuousOn
          have hZ1_c : ContinuousOn (fun p => lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p) (univ ×ˢ S.P.E) :=
            continuousOn_const.mul hZ1_cm.1.continuousOn
          exact (h1.add hZ1_c).congr fun p _ => by dsimp only [Za, Pi.add_apply]; ring
        have hZa_p : PerX 1 (Za s) := (hZa_props s hsJ).1
        have hZa_o : OddGraph (Za s) := (hZa_props s hsJ).2.1
        exact ⟨fun p => by dsimp only; rw [hZa_p p, (hg_sp s hsJ).1 p],
          fun p => by dsimp only; rw [hZa_o p, (hg_sp s hsJ).2.1 p]; ring,
          hZa_c.add (hg_sp s hsJ).2.2⟩
    have hZp_cm3_I : ∀ s ∈ Icc cf.s0 (lv.se lamf), CmLe S.P 3 (Zp cf s) (C_sob3 * (lv.Q ^ Cm_I * re)) := fun s hs => by
      have hsI : s ∈ Icc cf.s0 0 := ⟨hs.1, hs.2.trans hse_lt_0.le⟩
      have hrep := sobolevRep_eq_of_continuousOn le_rfl hP (by positivity) (hZp_sp_all s hsI).1 (hZp_sp_all s hsI).2.2
        (HmLe_mono_m (by omega : 2 ≤ m) (hZp_hm_I s hs))
      have hcm := hSob3 1 (Zp cf s) (lv.Q ^ Cm_I * re) le_rfl (by positivity)
        (HmLe_mono_m (by omega : 5 ≤ m) (hZp_hm_I s hs))
      exact cmLe_congr hP (fun q hq => hrep hq) hcm
    have hZp_cm3_J : ∀ s ∈ Icc (lv.se lamf) 0, CmLe S.P 3 (Zp cf s) ε_ok := fun s hs => by
      have hsI : s ∈ Icc cf.s0 0 := ⟨hs0_lt_se.le.trans hs.1, hs.2⟩
      have hrep := sobolevRep_eq_of_continuousOn le_rfl hP (by positivity) (hZp_sp_all s hsI).1 (hZp_sp_all s hsI).2.2
        (HmLe_mono_m (by omega : 2 ≤ m) (hZp_hm_J s hs))
      have hcm := hSob3 1 (Zp cf s) ((C_hm * C_Z1 + 1) / lv.L ^ 10) le_rfl (by positivity)
        (HmLe_mono_m (by omega : 5 ≤ m) (hZp_hm_J s hs))
      have hbd : C_sob3 * ((C_hm * C_Z1 + 1) / lv.L ^ 10) ≤ ε_ok := by
        have h1 : 2 * C_hm ≤ lv.L := by
          have := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_num; linarith
        have h2 : 2 * C_sob3 * (C_Z1 + 2) / ε_ok ≤ lv.L := by
          have := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_num; linarith
        have h3 : C_hm * C_Z1 + 1 ≤ lv.L * (C_Z1 + 2) := by
          have hChm_le : C_hm ≤ lv.L := by linarith
          nlinarith [hCZ1_pos, hL1]
        have hL9 : lv.L ≤ lv.L ^ 9 := by
          calc lv.L = lv.L ^ 1 := (pow_one _).symm
            _ ≤ lv.L ^ 9 := pow_le_pow_right₀ hL1 (by norm_num)
        have h4 : C_sob3 * (C_Z1 + 2) / lv.L ≤ ε_ok := by
          rw [div_le_iff₀ hLpos]
          rw [div_le_iff₀ hεok_pos] at h2
          linarith [show 0 ≤ C_sob3 * (C_Z1 + 2) by positivity]
        calc C_sob3 * ((C_hm * C_Z1 + 1) / lv.L ^ 10)
            ≤ C_sob3 * ((lv.L * (C_Z1 + 2)) / lv.L ^ 10) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by positivity)) hCsob3_pos.le
          _ = C_sob3 * (C_Z1 + 2) / lv.L ^ 9 := by field_simp
          _ ≤ C_sob3 * (C_Z1 + 2) / lv.L :=
              div_le_div_of_nonneg_left (by positivity) hLpos hL9
          _ ≤ ε_ok := h4
      exact cmLe_mono_C hbd (cmLe_congr hP (fun q hq => hrep hq) hcm)
    have hZp_graphOK : ∀ s ∈ Icc cf.s0 0, GraphOK S.P (Zp cf s) := fun s hs => by
      have hcm_ok : CmLe S.P 3 (Zp cf s) ε_ok := by
        by_cases hle : s ≤ lv.se lamf
        · exact cmLe_mono_C hre_sob_small (hZp_cm3_I s ⟨hs.1, hle⟩)
        · exact hZp_cm3_J s ⟨le_of_not_ge hle, hs.2⟩
      exact graphOK_of_cmLe_small' hP (m := 3) (by omega) hεok_pos.le
        ((min_le_left _ _).trans (min_le_left _ _))
        ((min_le_left _ _).trans (min_le_right _ _)) hcm_ok
    have hZp_hcI : HmContOn 1 S.P (m - 1) (Icc cf.s0 (lv.se lamf)) (Zp cf) := fun s₁ hs₁ ε hε => by
      obtain ⟨δ, hδ, h⟩ := hZpI_hc s₁ hs₁ ε hε
      refine ⟨δ, hδ, fun s hs hlt => HmLe_congr_E (fun p _ => by
        dsimp only [Zp]; simp only [hs.2, hs₁.2, ↓reduceIte]) (h s hs hlt)⟩
    have hZp_hcJ : HmContOn 1 S.P (m - 1) (Icc (lv.se lamf) 0) (Zp cf) := fun s₁ hs₁ ε hε => by
      obtain ⟨δ₁, hδ₁, h1⟩ := hZa_hc s₁ hs₁ (ε / 2) (by positivity)
      obtain ⟨δ₂, hδ₂, h2⟩ := hg_hc s₁ hs₁ (ε / 2) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hlt => ?_⟩
      have hadd := HmLe_add (by positivity) (by positivity)
        (h1 s hs (lt_of_lt_of_le hlt (min_le_left _ _)))
        (h2 s hs (lt_of_lt_of_le hlt (min_le_right _ _)))
      rw [add_halves] at hadd
      exact HmLe_congr_E (fun p hp => by rw [hZp_eq_J cf hcf s hs p hp, hZp_eq_J cf hcf s₁ hs₁ p hp]; ring) hadd
    have hdw0 : ∀ σ ∈ Icc cf.s0 0, derivWithin (fun _ => (0 : ℝ)) (Icc cf.s0 0) σ = 0 := fun σ hσ =>
      (hasDerivWithinAt_const σ (Icc cf.s0 0) (0 : ℝ)).derivWithin
        (uniqueDiffOn_Icc (hs0_lt_se.trans hse_lt_0) σ hσ)
    have hZp_mildI : MildSol S.P (Icc cf.s0 (lv.se lamf))
        (fun s _ p => graphF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun q => (0 : ℝ) + Zp cf s q) p -
          derivWithin (fun _ => (0 : ℝ)) (Icc cf.s0 0) s) (Zp cf) := fun s₁ hs₁ s₂ hs₂ p hp => by
      obtain ⟨hi, heq⟩ := hZpI_mild s₁ hs₁ s₂ hs₂ p hp
      have hsub : uIcc s₁ s₂ ⊆ Icc cf.s0 (lv.se lamf) := uIcc_subset_Icc hs₁ hs₂
      have hae : EqOn (fun σ => graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0)
            (fun q => (0 : ℝ) + Zp cf σ q) p - derivWithin (fun _ => (0 : ℝ)) (Icc cf.s0 0) σ)
          (fun σ => graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (ZpI cf σ) p) (uIcc s₁ s₂) := fun σ hσ => by
        have hσI := hsub hσ
        have hfn : (fun q => (0 : ℝ) + Zp cf σ q) = ZpI cf σ := by
          ext q; dsimp only [Zp]; simp only [hσI.2, ↓reduceIte, zero_add]
        dsimp only
        rw [hfn, hdw0 σ ⟨hσI.1, hσI.2.trans hse_lt_0.le⟩, sub_zero]
      constructor
      · rw [intervalIntegrable_iff] at hi ⊢
        exact hi.congr_fun_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun σ hσ =>
          (hae (uIoc_subset_uIcc hσ)).symm)
      · rw [intervalIntegral.integral_congr hae, ← heq]
        dsimp only [Zp]; simp only [hs₁.2, hs₂.2, ↓reduceIte]
    have hZp_mildJ : MildSol S.P (Icc (lv.se lamf) 0)
        (fun s _ p => graphF ϱ none S.P (cf.lam s) (cf.Bhat s) (fun _ => 0) (fun q => (0 : ℝ) + Zp cf s q) p -
          derivWithin (fun _ => (0 : ℝ)) (Icc cf.s0 0) s) (Zp cf) := fun s₁ hs₁ s₂ hs₂ p hp => by
      obtain ⟨hi_g, heq_g⟩ := hg_mild s₁ hs₁ s₂ hs₂ p hp
      obtain ⟨hi_a, heq_a⟩ := hZa_ftc s₁ s₂ p
      have hi_sum := hi_g.add hi_a
      have hsub : uIcc s₁ s₂ ⊆ Icc (lv.se lamf) 0 := uIcc_subset_Icc hs₁ hs₂
      have hae_ne : ∀ᵐ σ ∂(volume.restrict (uIoc s₁ s₂)), σ ≠ lv.se lamf := by
        rw [ae_restrict_iff' measurableSet_uIoc]
        have h0 : volume ({lv.se lamf} : Set ℝ) = 0 := Real.volume_singleton
        have hmem : ∀ᵐ σ ∂volume, σ ∉ ({lv.se lamf} : Set ℝ) := by
          rw [ae_iff]; simp [h0]
        exact hmem.mono fun σ hσ _ => hσ
      have hae : ∀ᵐ σ ∂(volume.restrict (uIoc s₁ s₂)),
          (graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (fun q => Za σ q + g cf σ q) p -
            seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) + seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p =
          graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (fun q => (0 : ℝ) + Zp cf σ q) p -
            derivWithin (fun _ => (0 : ℝ)) (Icc cf.s0 0) σ := by
        refine (ae_restrict_mem measurableSet_uIoc).and hae_ne |>.mono fun σ ⟨hσ_ioc, hne⟩ => ?_
        have hσJ := hsub (uIoc_subset_uIcc hσ_ioc)
        have hgt : ¬ σ ≤ lv.se lamf := not_le.2 (lt_of_le_of_ne hσJ.1 hne.symm)
        have hfn : (fun q => (0 : ℝ) + Zp cf σ q) = fun q => Za σ q + g cf σ q := by
          ext q; dsimp only [Zp]; simp only [hgt, ↓reduceIte, zero_add]
        rw [hfn, hdw0 σ ⟨hs0_lt_se.le.trans hσJ.1, hσJ.2⟩, sub_zero, sub_add_cancel]
      constructor
      · rw [intervalIntegrable_iff] at hi_sum ⊢
        exact hi_sum.congr_fun_ae hae
      · have hint_eq : ∫ σ in s₁..s₂,
            ((graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (fun q => Za σ q + g cf σ q) p -
              seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) + seriesDot n Zc (lv.h lamf) (lv.r lamf σ) p) =
            ∫ σ in s₁..s₂,
            (graphF ϱ none S.P (cf.lam σ) (cf.Bhat σ) (fun _ => 0) (fun q => (0 : ℝ) + Zp cf σ q) p -
              derivWithin (fun _ => (0 : ℝ)) (Icc cf.s0 0) σ) := by
          apply intervalIntegral.integral_congr_ae
          exact (ae_restrict_iff' measurableSet_uIoc).1 hae
        rw [← hint_eq, intervalIntegral.integral_add hi_g hi_a, ← heq_g, ← heq_a,
          hZp_eq_J cf hcf s₂ hs₂ p hp, hZp_eq_J cf hcf s₁ hs₁ p hp]; ring
    let M_f : ℝ := max (lv.Q ^ Cm_I * re) ((C_hm * C_Z1 + 1) / lv.L ^ 10)
    have hreg := fixed_point_regularity (ϱ := ϱ) (S := S) hP (N := 1) (m := m) le_rfl hm
      (k := none) (s0 := cf.s0) (se := lv.se lamf)
      (lam_lo_I := S.lamC / 2) (lam_hi_I := lv.Q ^ (3000 : ℝ))
      (lam_lo_J := S.lamC / 4) (lam_hi_J := max 1 (2 * S.lamC))
      (δ_I := C_sob3 * (lv.Q ^ Cm_I * re)) (δ_J := ε_ok)
      (ε_f := ε_gf) (d_f := d_gf) (M_f := M_f)
      hs0_lt_se hse_lt_0
      (by positivity) (Real.one_le_rpow (by linarith) (by norm_num)) (by positivity)
      (hQ_re_small.trans (by
        have h1 : ε_ok ≤ ε_gf / (2 * (max 1 (2 * S.lamC)) ^ 3) := min_le_right _ _
        have h2 : 1 ≤ (max 1 (2 * S.lamC)) ^ 3 := one_le_pow₀ (le_max_left _ _)
        have h3 : ε_gf / (2 * (max 1 (2 * S.lamC)) ^ 3) ≤ ε_gf := div_le_self hεgf_pos.le (by linarith)
        exact h1.trans h3))
      (by positivity) (le_max_left _ _) hεok_pos.le
      (by
        have h1 : ε_ok ≤ ε_gf / (2 * (max 1 (2 * S.lamC)) ^ 3) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (max 1 (2 * S.lamC)) ^ 3)
        have hne : (max 1 (2 * S.lamC)) ^ 3 ≠ 0 := by positivity
        have h3 : (max 1 (2 * S.lamC)) ^ 3 * (ε_gf / (2 * (max 1 (2 * S.lamC)) ^ 3)) = ε_gf / 2 := by
          field_simp [hne]
        linarith)
      (le_trans (by positivity) (le_max_left _ _)) trivial (fun hk => hGF_jc hk)
      (cf := cf) (Φ := fun _ _ => 0) (Z := fun _ _ => 0) (f := Zp cf)
      rfl hlam_c0 (h𝒦 cf hcf).Bhat_cont hlam_I hlam_J
      continuous_const contDiffOn_const
      (fun s hs => cmLe_congr hP (fun _ _ => by ring) (hZp_cm3_I s hs))
      (fun s hs => cmLe_congr hP (fun _ _ => by ring) (hZp_cm3_J s hs))
      (fun s hs => by simpa using (hZp_sp_all s hs).1)
      (fun s hs => (hZp_sp_all s hs).2.2)
      (fun s hs => by
        simp only [Nat.cast_one]
        by_cases hle : s ≤ lv.se lamf
        · exact hmLe_mono_C' hP (by positivity) (le_max_left _ _) (hZp_hm_I s ⟨hs.1, hle⟩)
        · exact hmLe_mono_C' hP (by positivity) (le_max_right _ _) (hZp_hm_J s ⟨le_of_not_ge hle, hs.2⟩))
      (by simpa using hZp_hcI) (by simpa using hZp_hcJ) hZp_mildI hZp_mildJ
    have h0_plus_Zp : (fun s p => (0 : ℝ) + Zp cf s p) = Zp cf := by ext s p; ring
    rw [h0_plus_Zp] at hreg
    refine ⟨fun s hs => ⟨(hZp_sp_all s hs).1, (hZp_sp_all s hs).2.1, hZp_graphOK s hs⟩,
      hreg.1, hreg.2, fun s hs => ?_, hpurelater⟩
    exact HmLe_congr_E (fun p _ => by dsimp only [Zp]; simp only [hs.2, ↓reduceIte]) (hZpI_whm s hs)
  · intro cn cf hcn hcf hcn_tend ε hε
    obtain ⟨n₁, hn₁⟩ := hZpI_cont cn cf hcn hcf hcn_tend ε hε
    obtain ⟨n₂, hn₂⟩ := hg_cont cn cf hcn hcf hcn_tend ε hε
    refine ⟨max n₁ n₂, fun k hk => ⟨fun τ hτ => ?_, fun s hs => ?_⟩⟩
    · have htn : timeI (cn k).s0 (lv.se lamf) τ ≤ lv.se lamf := by
        unfold timeI; nlinarith [hτ.1, hτ.2, (hcf_basic (cn k) (hcn k)).1]
      have ht0 : timeI cf.s0 (lv.se lamf) τ ≤ lv.se lamf := by
        unfold timeI; nlinarith [hτ.1, hτ.2, (hcf_basic cf hcf).1]
      have h1 := hn₁ k ((le_max_left _ _).trans hk) τ hτ
      simp only [Nat.cast_one] at h1
      exact HmLe_congr_E (fun p _ => by dsimp only [Zp]; simp only [htn, ht0, ↓reduceIte]) h1
    · exact HmLe_congr_E (fun p hp => by
        dsimp only; rw [hZp_eq_J (cn k) (hcn k) s hs p hp, hZp_eq_J cf hcf s hs p hp]; ring)
        (hn₂ k ((le_max_right _ _).trans hk) s hs)

end SQG.NonlinClose
