/-
Category B1b support (`sqg.tex` §5.1, CMT/BKM continuation criterion): the a priori `H^5` bound.

If a smooth solution of SQG on `[0, T_*)` has `∫₀^{T_*} ‖∇θ(t)‖_{L^∞} dt < ∞`, then its `H^5` norm
(`Hs 5`, `Sqg/WellPosed/Sobolev.lean`) stays bounded on `[0, T_*)`:
1. `gradSup` continuity on `[0, T]` (`T < T_*`) and `∫₀^T gradSup (θ t) dt ≤ I_max`;
2. Variable-coefficient log-Grönwall (`log_gronwall`) + `abs_sum_pdw_adv_Hs3_le` + `grad_vel_log_bound`
   ⇒ uniform `Hs 3` bound `M₃`;
3. Level-4 commutator via `brezis_gallouet` + `log_gronwall` ⇒ uniform `Hs 4` bound `M₄`;
4. Level-5 commutator via `sobolev_Hs` + `gronwall_linear_exp` ⇒ uniform `Hs 5` bound `M₅`.

Zero `sorry`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.CMT.LogVel
import Sqg.CMT.Picard

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace SQG.CMT

/-! ### Part 1: Spatial Gradient Sup-Norm & Continuity in Time -/

/-- The spatial supremum `‖∇f‖_{L^∞(ℝ²)}`, defined via `ENNReal` so it agrees with the BKM
integral hypothesis without any `sSup` junk values. -/
def gradSup (f : ℝ × ℝ → ℝ) : ℝ :=
  (⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ f x‖).toReal

lemma gradSup_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ gradSup f :=
  ENNReal.toReal_nonneg

private lemma norm_fderiv_periodic {f : ℝ × ℝ → ℝ} (hf : SP f) :
    Periodic2 (fun x => ‖fderiv ℝ f x‖) := by
  intro x y
  have hp := periodic2_fderiv hf.per x y
  exact ⟨congrArg norm hp.1, congrArg norm hp.2⟩

/-- For a smooth periodic scalar `f`, `‖∇f(x)‖` attains its global maximum on `Q`, so
`ENNReal.ofReal (gradSup f) = ⨆ x, ENNReal.ofReal ‖fderiv ℝ f x‖`. -/
lemma gradSup_spec {f : ℝ × ℝ → ℝ} (hf : SP f) :
    (∃ x₀ ∈ Q, gradSup f = ‖fderiv ℝ f x₀‖) ∧
    (∀ x : ℝ × ℝ, ‖fderiv ℝ f x‖ ≤ gradSup f) ∧
    ENNReal.ofReal (gradSup f) = ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ f x‖ := by
  have hcont : Continuous (fun x => ‖fderiv ℝ f x‖) :=
    (hf.smooth.continuous_fderiv (by simp)).norm
  have hQne : Q.Nonempty := ⟨(0, 0), ⟨le_rfl, Real.two_pi_pos.le⟩, ⟨le_rfl, Real.two_pi_pos.le⟩⟩
  obtain ⟨x₀, hx₀Q, hx₀max⟩ := isCompact_Q.exists_isMaxOn hQne hcont.continuousOn
  have hle_all : ∀ x : ℝ × ℝ, ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ f x₀‖ := by
    intro x
    obtain ⟨m, n, hyQ⟩ := exists_int_sub_mem_cell x
    set y := x - ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π))
    have hxy : y + ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π)) = x := sub_add_cancel _ _
    have hper := (norm_fderiv_periodic hf).add_int m n y
    rw [hxy] at hper
    rw [hper]
    exact hx₀max hyQ
  have hiSup : (⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ f x‖) = ENNReal.ofReal ‖fderiv ℝ f x₀‖ := by
    refine le_antisymm (iSup_le fun x => ENNReal.ofReal_le_ofReal (hle_all x)) ?_
    exact le_iSup (fun x => ENNReal.ofReal ‖fderiv ℝ f x‖) x₀
  have hval : gradSup f = ‖fderiv ℝ f x₀‖ := by
    unfold gradSup; rw [hiSup, ENNReal.toReal_ofReal (norm_nonneg _)]
  exact ⟨⟨x₀, hx₀Q, hval⟩, fun x => hval.symm ▸ hle_all x, by rw [hval, hiSup]⟩

lemma abs_pd_le_gradSup {f : ℝ × ℝ → ℝ} (hf : SP f) (b : Bool) (x : ℝ × ℝ) :
    |pd b f x| ≤ gradSup f := by
  calc |pd b f x| = ‖fderiv ℝ f x (dir b)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ f x‖ * ‖dir b‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ f x‖ := by rw [norm_dir, mul_one]
    _ ≤ gradSup f := (gradSup_spec hf).2.1 x

/-- `t ↦ gradSup (θ t)` is continuous on `[0, T]` for any smooth solution on `[0, T]`. -/
lemma continuousOn_gradSup {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} (hsol : SmoothSolutionOn θ₀ T θ u) :
    ContinuousOn (fun t => gradSup (θ t)) (Icc 0 T) := by
  have hSu : UniqueDiffOn ℝ (Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have hc1 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => pd true (θ p.1) p.2) (Icc 0 T ×ˢ Q) :=
    (hsol.fam.sliceD_fam hSu [true]).1.continuousOn.mono (prod_mono subset_rfl (subset_univ _))
  have hc2 : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => pd false (θ p.1) p.2) (Icc 0 T ×ˢ Q) :=
    (hsol.fam.sliceD_fam hSu [false]).1.continuousOn.mono (prod_mono subset_rfl (subset_univ _))
  have hfd_eq : ∀ p ∈ Icc 0 T ×ˢ Q,
      fderiv ℝ (θ p.1) p.2 = pd true (θ p.1) p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        pd false (θ p.1) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    intro p hp
    refine ContinuousLinearMap.ext fun v => ?_
    rw [clm_apply_eq]
    simp [pd, dir]; ring
  have hfd_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => ‖fderiv ℝ (θ p.1) p.2‖) (Icc 0 T ×ˢ Q) := by
    have hcL : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
        ‖pd true (θ p.1) p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          pd false (θ p.1) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ‖) (Icc 0 T ×ˢ Q) :=
      ((hc1.smul continuousOn_const).add (hc2.smul continuousOn_const)).norm
    exact hcL.congr fun p hp => by rw [hfd_eq p hp]
  have hunif : UniformContinuousOn (fun p : ℝ × (ℝ × ℝ) => ‖fderiv ℝ (θ p.1) p.2‖)
      (Icc 0 T ×ˢ Q) :=
    (isCompact_Icc.prod isCompact_Q).uniformContinuousOn_of_continuous hfd_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  intro t ht
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := hunif (ε / 2) (by positivity)
  refine Filter.eventually_of_mem (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩) ?_
  intro s hs
  have hsI : s ∈ Icc 0 T := hs.2
  have hdist : dist s t < δ := hs.1
  have hpt : ∀ x ∈ Q, |‖fderiv ℝ (θ s) x‖ - ‖fderiv ℝ (θ t) x‖| < ε / 2 := by
    intro x hx
    have h1 := hδ_unif (s, x) ⟨hsI, hx⟩ (t, x) ⟨ht, hx⟩ (by
      rw [Prod.dist_eq, dist_self]; exact max_lt hdist hδ)
    simpa [Real.dist_eq] using h1
  obtain ⟨xs, hxsQ, hxs⟩ := (gradSup_spec (hsol.sp hsI)).1
  obtain ⟨xt, hxtQ, hxt⟩ := (gradSup_spec (hsol.sp ht)).1
  have h1 : gradSup (θ s) - gradSup (θ t) < ε / 2 := by
    have ha : ‖fderiv ℝ (θ t) xs‖ ≤ gradSup (θ t) := (gradSup_spec (hsol.sp ht)).2.1 xs
    have hb := (abs_lt.mp (hpt xs hxsQ)).2
    linarith
  have h2 : gradSup (θ t) - gradSup (θ s) < ε / 2 := by
    have ha : ‖fderiv ℝ (θ s) xt‖ ≤ gradSup (θ s) := (gradSup_spec (hsol.sp hsI)).2.1 xt
    have hb := (abs_lt.mp (hpt xt hxtQ)).1
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- For `T < Tstar`, `∫ t in 0..T, gradSup (θ t)` is bounded by the BKM integral `I_max`. -/
lemma integral_gradSup_le_bkm {θ₀ : ℝ × ℝ → ℝ} {Tstar T : ℝ} (hT0 : 0 < T) (hTT : T < Tstar)
    {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hsol : SmoothSolutionOn θ₀ T θ u)
    (hfin : (∫⁻ t in Ico 0 Tstar, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖) ≠ ⊤) :
    ∫ t in (0 : ℝ)..T, gradSup (θ t) ≤
      (∫⁻ t in Ico 0 Tstar, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖).toReal := by
  have hc := continuousOn_gradSup hT0 hsol
  rw [intervalIntegral.integral_of_le hT0.le]
  have hIoc_sub : Ioc 0 T ⊆ Icc 0 T := Ioc_subset_Icc_self
  have hIoc_Ico : Ioc 0 T ⊆ Ico 0 Tstar := fun t ht => ⟨ht.1.le, lt_of_le_of_lt ht.2 hTT⟩
  have hmeas : AEStronglyMeasurable (fun t => gradSup (θ t)) (volume.restrict (Ioc 0 T)) :=
    (hc.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun t => gradSup_nonneg (θ t))
    hmeas]
  have hlint : ∫⁻ t in Ioc 0 T, ENNReal.ofReal (gradSup (θ t)) ≤
      ∫⁻ t in Ico 0 Tstar, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖ := by
    have hae : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        ENNReal.ofReal (gradSup (θ t)) = ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (gradSup_spec (hsol.sp (hIoc_sub ht))).2.2
    rw [lintegral_congr_ae hae]
    exact lintegral_mono_set hIoc_Ico
  exact ENNReal.toReal_mono hfin hlint

/-! ### Part 2: Variable-Coefficient Log-Grönwall Inequality -/

/-- **Log-Grönwall inequality**: if `E ≥ 0` is continuous on `[0, T]` with
`E'(t) ≤ α(t) (e + E(t)) log(e + E(t))` on `(0, T)` for continuous `α ≥ 0`, then
`log (e + E(t)) ≤ log (e + E(0)) * exp (∫₀^t α)` for all `t ∈ [0, T]`. -/
theorem log_gronwall {T : ℝ} (hT : 0 < T) {E E' α : ℝ → ℝ}
    (hEc : ContinuousOn E (Icc 0 T)) (hEnn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hEd : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hαc : ContinuousOn α (Icc 0 T)) (_hαnn : ∀ t ∈ Icc 0 T, 0 ≤ α t)
    (hbd : ∀ t ∈ Ioo 0 T, E' t ≤ α t * (exp 1 + E t) * log (exp 1 + E t)) :
    ∀ t ∈ Icc 0 T, log (exp 1 + E t) ≤ log (exp 1 + E 0) * exp (∫ s in (0 : ℝ)..t, α s) := by
  let A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, α s
  let Y : ℝ → ℝ := fun t => log (exp 1 + E t)
  let g : ℝ → ℝ := fun t => exp (-A t) * Y t
  have hAc : ContinuousOn A (Icc 0 T) := by
    intro t ht
    have hsub : ∀ s ∈ Icc 0 T, IntervalIntegrable α volume 0 s := fun s hs =>
      (hαc.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hs)).intervalIntegrable
    have h1 : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, α r) (Icc 0 T) := by
      intro x hx
      rw [ContinuousWithinAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hαc
      set M' := max M 0
      have hM' : ∀ r ∈ Icc 0 T, ‖α r‖ ≤ M' := fun r hr => (hM r hr).trans (le_max_left _ _)
      refine Filter.eventually_of_mem
        (Metric.mem_nhdsWithin_iff.mpr ⟨ε / (M' + 1), by positivity, Subset.rfl⟩) ?_
      intro y hy
      rw [Real.dist_eq]
      have hdiff : (∫ r in (0 : ℝ)..y, α r) - (∫ r in (0 : ℝ)..x, α r) =
          ∫ r in x..y, α r := by
        have := intervalIntegral.integral_add_adjacent_intervals (hsub x hx)
          ((hαc.mono (uIcc_subset_Icc hx hy.2)).intervalIntegrable)
        linarith
      rw [hdiff]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y)
        (f := α) (C := M') (fun r hr => hM' r (uIcc_subset_Icc hx hy.2 (uIoc_subset_uIcc hr)))
      rw [Real.norm_eq_abs] at hle
      have hxy : |y - x| < ε / (M' + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using hy.1
      have hM'0 : 0 ≤ M' := le_max_right _ _
      calc |∫ r in x..y, α r| ≤ M' * |y - x| := hle
        _ ≤ M' * (ε / (M' + 1)) := mul_le_mul_of_nonneg_left hxy.le hM'0
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith [hM'0, hε]
    exact h1 t ht
  have hYc : ContinuousOn Y (Icc 0 T) :=
    ContinuousOn.log (continuousOn_const.add hEc) (fun t ht => by linarith [exp_pos 1, hEnn t ht])
  have hgc : ContinuousOn g (Icc 0 T) := (Real.continuous_exp.comp_continuousOn hAc.neg).mul hYc
  have hgd : ∀ t ∈ Ioo 0 T, HasDerivAt g (exp (-A t) * (E' t / (exp 1 + E t) - α t * Y t)) t := by
    intro t ht
    have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hAd : HasDerivAt A (α t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hαc.mono (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ htI)).intervalIntegrable)
        ((hαc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hαc.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hpos : 0 < exp 1 + E t := by linarith [exp_pos 1, hEnn t htI]
    have hYd : HasDerivAt Y (E' t / (exp 1 + E t)) t :=
      ((hEd t ht).const_add (exp 1)).log hpos.ne'
    have hExp : HasDerivAt (fun s => exp (-A s)) (-α t * exp (-A t)) t := by
      simpa [mul_comm] using hAd.neg.exp
    convert hExp.mul hYd using 1
    ring
  have hanti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hgc ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hgd t ht).deriv]
      have hpos : 0 < exp 1 + E t := by linarith [exp_pos 1, hEnn t (Ioo_subset_Icc_self ht)]
      have hle : E' t / (exp 1 + E t) ≤ α t * Y t := by
        rw [div_le_iff₀ hpos]
        have := hbd t ht
        dsimp only [Y]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hle)
  intro t ht
  have hgt : g t ≤ g 0 := hanti ⟨le_rfl, hT.le⟩ ht ht.1
  have hg0 : g 0 = Y 0 := by simp [g, A]
  rw [hg0] at hgt
  have hmul := mul_le_mul_of_nonneg_left hgt (exp_pos (A t)).le
  have hcancel : exp (A t) * (exp (-A t) * Y t) = Y t := by
    rw [← mul_assoc, ← exp_add]; simp
  dsimp only [g] at hmul
  rw [hcancel] at hmul
  dsimp only [Y, A] at hmul
  linarith

/-! ### Part 3: Level-4 & Level-5 Commutator Inequalities -/

/-- **Level-4 energy commutator bound** using `brezis_gallouet`:
when `Hs 3 θ ≤ M₃`, `2 * ∑_{|w| ≤ 4} |⟨∂^w θ, ∂^w(u·∇θ)⟩|` is bounded by
`C * (Gu + Gθ + √M₃ + 1) * (e + Hs 4 θ) * log (e + Hs 4 θ)`. -/
private lemma abs_sum_pdw_adv_Hs4_le {C_BG : ℝ} (hCBG0 : 0 ≤ C_BG)
    (hBG : ∀ {f : ℝ × ℝ → ℝ}, SP f → ∀ z : ℝ × ℝ,
      |f z| ≤ C_BG * (1 + √(Hs 1 f) * √(1 + log (1 + Hs 2 f))))
    {θ u₁ u₂ : ℝ × ℝ → ℝ} (hθ : SP θ) (hv : VelOf θ u₁ u₂)
    {Gθ Gu M₃ : ℝ} (hGθ0 : 0 ≤ Gθ) (hGu0 : 0 ≤ Gu) (hM₃0 : 0 ≤ M₃)
    (hM₃ : Hs 3 θ ≤ M₃)
    (hGθ : ∀ b z, |pd b θ z| ≤ Gθ)
    (hGu1 : ∀ b z, |pd b u₁ z| ≤ Gu) (hGu2 : ∀ b z, |pd b u₂ z| ≤ Gu) :
    2 * ∑ w ∈ words 4,
      |∫ z in Q, pdw w θ z * pdw w (fun z => u₁ z * pd true θ z + u₂ z * pd false θ z) z| ≤
    (4 * ((words 4).card : ℝ) * √(2 ^ 16 * 16) * (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1)) *
      (exp 1 + Hs 4 θ) * log (exp 1 + Hs 4 θ) := by
  have hHs4 : 0 ≤ Hs 4 θ := Hs_nonneg 4 θ
  have hlog_ge1 : 1 ≤ log (exp 1 + Hs 4 θ) := by
    calc (1 : ℝ) = log (exp 1) := (Real.log_exp 1).symm
      _ ≤ log (exp 1 + Hs 4 θ) := Real.log_le_log (exp_pos 1) (by linarith)
  have hlog_1_le : 1 + log (1 + Hs 4 θ) ≤ 2 * log (exp 1 + Hs 4 θ) := by
    have h1 : log (1 + Hs 4 θ) ≤ log (exp 1 + Hs 4 θ) :=
      Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have hsqrt_log : √(1 + log (1 + Hs 4 θ)) ≤ 2 * log (exp 1 + Hs 4 θ) := by
    calc √(1 + log (1 + Hs 4 θ)) ≤ √(2 * log (exp 1 + Hs 4 θ)) := Real.sqrt_le_sqrt hlog_1_le
      _ ≤ 2 * log (exp 1 + Hs 4 θ) := by
          have h1 : (1 : ℝ) ≤ 2 * log (exp 1 + Hs 4 θ) := by linarith
          have h2 : √(2 * log (exp 1 + Hs 4 θ)) ^ 2 ≤ (2 * log (exp 1 + Hs 4 θ)) ^ 2 := by
            rw [Real.sq_sqrt (by linarith)]; nlinarith
          nlinarith [Real.sqrt_nonneg (2 * log (exp 1 + Hs 4 θ))]
  set B_tot : ℝ := (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1) * log (exp 1 + Hs 4 θ) with hBdef
  have hBtot_nn : 0 ≤ B_tot := by positivity
  -- Helper: `Hs s (pdw v f) ≤ Hs (s + |v|) f`
  have hHs_pdw : ∀ (v : List Bool) (f : ℝ × ℝ → ℝ) (hf : SP f) (s : ℕ),
      Hs s (pdw v f) ≤ Hs (s + v.length) f := by
    intro v f hf s
    induction v generalizing s with
    | nil => simp
    | cons c v ih =>
      simp only [pdw_cons, List.length_cons]
      have h1 : Hs s (pd c (pdw v f)) ≤ Hs (s + 1) (pdw v f) := Hs_pd_le (hf.pdw v) c s
      have h2 := ih (s + 1)
      have heq : s + 1 + v.length = s + (v.length + 1) := by omega
      rw [heq] at h2
      exact h1.trans h2
  -- Single term of `nsplits w` (`|w| ≤ 4`): `N2 term ≤ B_tot ^ 2 * (exp 1 + Hs 4 θ)`
  have hsingle : ∀ (a : ℝ × ℝ → ℝ) (ha : SP a) (hHa3 : Hs 3 a ≤ M₃) (hHa4 : Hs 4 a ≤ Hs 4 θ)
      (hGa : ∀ c z, |pd c a z| ≤ Gu) (b : Bool) (w : List Bool) (hw : w.length ≤ 4)
      (p : List Bool × List Bool) (hp : p ∈ nsplits w),
      N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z) ≤ B_tot ^ 2 * (exp 1 + Hs 4 θ) := by
    intro a ha hHa3 hHa4 hGa b w hw p hp
    have hlen := length_of_mem_nsplits hp
    have hq_eq : pdw p.2 (pd b θ) = pdw (p.2 ++ [b]) θ := by rw [pdw_append]; rfl
    rw [hq_eq]
    have heHs4 : 0 ≤ exp 1 + Hs 4 θ := by linarith [exp_pos 1]
    rcases p with ⟨p1, p2⟩
    dsimp only at hlen ⊢
    by_cases hp1 : p1.length = 1
    · rcases p1 with _ | ⟨c, _ | _⟩ <;> simp at hp1
      have h1 := N2_mul_le (f := pd c a) (g := pdw (p2 ++ [b]) θ) (ha.pd c).continuous
        (hθ.pdw (p2 ++ [b])).continuous (B := Gu ^ 2)
        fun z => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGa c z) 2
      have h2 : N2 (pdw (p2 ++ [b]) θ) ≤ exp 1 + Hs 4 θ :=
        (N2_pdw_le_Hs (s := 4) (by simp; omega) θ).trans (by linarith [exp_pos 1])
      have h3 : Gu ≤ B_tot := by
        have h1' : Gu ≤ Gu + Gθ + 3 * C_BG * (1 + M₃) + 1 := by
          have : 0 ≤ Gθ + 3 * C_BG * (1 + M₃) + 1 := by positivity
          linarith
        calc Gu = Gu * 1 := (mul_one _).symm
          _ ≤ (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1) * log (exp 1 + Hs 4 θ) :=
              mul_le_mul h1' hlog_ge1 zero_le_one (by positivity)
      simp only [pdw_cons, pdw_nil]
      calc N2 (fun z => pd c a z * pdw (p2 ++ [b]) θ z)
          ≤ Gu ^ 2 * N2 (pdw (p2 ++ [b]) θ) := h1
        _ ≤ B_tot ^ 2 * (exp 1 + Hs 4 θ) :=
            mul_le_mul (pow_le_pow_left₀ hGu0 h3 2) h2 (N2_nonneg _) (sq_nonneg _)
    · by_cases hp2 : p2.length = 0
      · have hnil : p2 = [] := List.eq_nil_of_length_eq_zero hp2
        subst hnil
        have h1 := N2_mul_le' (f := pdw p1 a) (g := pd b θ) (ha.pdw p1).continuous
          (hθ.pd b).continuous (B := Gθ ^ 2)
          fun z => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGθ b z) 2
        have h2 : N2 (pdw p1 a) ≤ exp 1 + Hs 4 θ :=
          ((N2_pdw_le_Hs (by omega) a).trans hHa4).trans (by linarith [exp_pos 1])
        have h3 : Gθ ≤ B_tot := by
          have h1' : Gθ ≤ Gu + Gθ + 3 * C_BG * (1 + M₃) + 1 := by
            have : 0 ≤ Gu + 3 * C_BG * (1 + M₃) + 1 := by positivity
            linarith
          calc Gθ = Gθ * 1 := (mul_one _).symm
            _ ≤ (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1) * log (exp 1 + Hs 4 θ) :=
                mul_le_mul h1' hlog_ge1 zero_le_one (by positivity)
        simp only [List.nil_append, pdw_cons, pdw_nil]
        calc N2 (fun z => pdw p1 a z * pd b θ z)
            ≤ N2 (pdw p1 a) * Gθ ^ 2 := h1
          _ = Gθ ^ 2 * N2 (pdw p1 a) := mul_comm _ _
          _ ≤ B_tot ^ 2 * (exp 1 + Hs 4 θ) :=
              mul_le_mul (pow_le_pow_left₀ hGθ0 h3 2) h2 (N2_nonneg _) (sq_nonneg _)
      · by_cases hp1_2 : p1.length = 2
        · -- `|p1| = 2`, `1 ≤ |p2| ≤ 2`: Brezis–Gallouet on `∂^{p1} a`, `N2` on `∂^{p2 ++ [b]} θ` (`≤ M₃`)!
          have hbg_a : ∀ z, |pdw p1 a z| ≤
              C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ))) := by
            intro z
            have h1 := hBG (ha.pdw p1) z
            have hH1 : Hs 1 (pdw p1 a) ≤ M₃ :=
              (hHs_pdw p1 a ha 1).trans (by rw [hp1_2]; exact hHa3)
            have hH2 : Hs 2 (pdw p1 a) ≤ Hs 4 θ :=
              (hHs_pdw p1 a ha 2).trans (by rw [hp1_2]; exact hHa4)
            have hsq1 : √(Hs 1 (pdw p1 a)) ≤ √M₃ := Real.sqrt_le_sqrt hH1
            have hsq2 : √(1 + log (1 + Hs 2 (pdw p1 a))) ≤ 2 * log (exp 1 + Hs 4 θ) := by
              have hl : log (1 + Hs 2 (pdw p1 a)) ≤ log (1 + Hs 4 θ) :=
                Real.log_le_log (by linarith [Hs_nonneg 2 (pdw p1 a)]) (by linarith)
              exact (Real.sqrt_le_sqrt (by linarith)).trans hsqrt_log
            exact h1.trans (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
              hCBG0)
          have hB_le : (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) * √M₃ ≤ B_tot := by
            have hsqM : √M₃ * √M₃ = M₃ := Real.mul_self_sqrt hM₃0
            have hsqrt_le : √M₃ ≤ 1 + M₃ := by
              have := sq_nonneg (√M₃ - 1); rw [sub_sq, Real.sq_sqrt hM₃0] at this; linarith
            calc (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) * √M₃
                = C_BG * √M₃ + 2 * C_BG * (√M₃ * √M₃) * log (exp 1 + Hs 4 θ) := by ring
              _ = C_BG * √M₃ + 2 * C_BG * M₃ * log (exp 1 + Hs 4 θ) := by rw [hsqM]
              _ ≤ C_BG * (1 + M₃) * log (exp 1 + Hs 4 θ) +
                    2 * C_BG * M₃ * log (exp 1 + Hs 4 θ) := by
                  have h1' : C_BG * √M₃ ≤ C_BG * (1 + M₃) := mul_le_mul_of_nonneg_left hsqrt_le hCBG0
                  have h2' : C_BG * (1 + M₃) ≤ C_BG * (1 + M₃) * log (exp 1 + Hs 4 θ) :=
                    le_mul_of_one_le_right (by positivity) hlog_ge1
                  linarith
              _ ≤ (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1) * log (exp 1 + Hs 4 θ) := by
                  have hle1 : C_BG * (1 + M₃) + 2 * C_BG * M₃ ≤ Gu + Gθ + 3 * C_BG * (1 + M₃) + 1 := by
                    nlinarith only [hCBG0, hM₃0, hGu0, hGθ0]
                  have hfac : C_BG * (1 + M₃) * log (exp 1 + Hs 4 θ) +
                      2 * C_BG * M₃ * log (exp 1 + Hs 4 θ) =
                      (C_BG * (1 + M₃) + 2 * C_BG * M₃) * log (exp 1 + Hs 4 θ) := by ring
                  rw [hfac]
                  exact mul_le_mul_of_nonneg_right hle1 (by linarith)
          have hN2_q : N2 (pdw (p2 ++ [b]) θ) ≤ M₃ :=
            (N2_pdw_le_Hs (s := 3) (by simp; omega) θ).trans hM₃
          have h1 := N2_mul_le (f := pdw p1 a) (g := pdw (p2 ++ [b]) θ)
            (ha.pdw p1).continuous (hθ.pdw (p2 ++ [b])).continuous
            (B := (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) ^ 2)
            fun z => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbg_a z) 2
          have h1_le_e : (1 : ℝ) ≤ exp 1 + Hs 4 θ := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc N2 (fun z => pdw p1 a z * pdw (p2 ++ [b]) θ z)
              ≤ (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) ^ 2 * N2 (pdw (p2 ++ [b]) θ) := h1
            _ ≤ (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) ^ 2 * M₃ :=
                mul_le_mul_of_nonneg_left hN2_q (sq_nonneg _)
            _ = ((C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) * √M₃) ^ 2 := by
                symm; rw [mul_pow, Real.sq_sqrt hM₃0]
            _ ≤ B_tot ^ 2 := pow_le_pow_left₀ (by positivity) hB_le 2
            _ ≤ B_tot ^ 2 * (exp 1 + Hs 4 θ) := le_mul_of_one_le_right (sq_nonneg _) h1_le_e
        · -- `|p1| = 3`, `|p2| = 1`: Brezis–Gallouet on `∂^{p2 ++ [b]} θ` (`|·| = 2`), `N2` on `∂^{p1} a` (`≤ M₃`)!
          have hp1_3 : p1.length = 3 := by omega
          have hp2_1 : p2.length = 1 := by omega
          have hbg_θ : ∀ z, |pdw (p2 ++ [b]) θ z| ≤
              C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ))) := by
            intro z
            have h1 := hBG (hθ.pdw (p2 ++ [b])) z
            have hlen2 : (p2 ++ [b]).length = 2 := by simp [hp2_1]
            have hH1 : Hs 1 (pdw (p2 ++ [b]) θ) ≤ M₃ :=
              (hHs_pdw (p2 ++ [b]) θ hθ 1).trans (by rw [hlen2]; exact hM₃)
            have hH2 : Hs 2 (pdw (p2 ++ [b]) θ) ≤ Hs 4 θ :=
              (hHs_pdw (p2 ++ [b]) θ hθ 2).trans (by rw [hlen2])
            have hsq1 : √(Hs 1 (pdw (p2 ++ [b]) θ)) ≤ √M₃ := Real.sqrt_le_sqrt hH1
            have hsq2 : √(1 + log (1 + Hs 2 (pdw (p2 ++ [b]) θ))) ≤ 2 * log (exp 1 + Hs 4 θ) := by
              have hl : log (1 + Hs 2 (pdw (p2 ++ [b]) θ)) ≤ log (1 + Hs 4 θ) :=
                Real.log_le_log (by linarith [Hs_nonneg 2 (pdw (p2 ++ [b]) θ)]) (by linarith)
              exact (Real.sqrt_le_sqrt (by linarith)).trans hsqrt_log
            exact h1.trans (mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
              hCBG0)
          have hN2_p : N2 (pdw p1 a) ≤ M₃ := (N2_pdw_le_Hs (s := 3) (by omega) a).trans hHa3
          have h1 := N2_mul_le' (f := pdw p1 a) (g := pdw (p2 ++ [b]) θ)
            (ha.pdw p1).continuous (hθ.pdw (p2 ++ [b])).continuous
            (B := (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) ^ 2)
            fun z => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbg_θ z) 2
          have hB_le : (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) * √M₃ ≤ B_tot := by
            have hsqM : √M₃ * √M₃ = M₃ := Real.mul_self_sqrt hM₃0
            have hsqrt_le : √M₃ ≤ 1 + M₃ := by
              have := sq_nonneg (√M₃ - 1); rw [sub_sq, Real.sq_sqrt hM₃0] at this; linarith
            calc (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) * √M₃
                = C_BG * √M₃ + 2 * C_BG * (√M₃ * √M₃) * log (exp 1 + Hs 4 θ) := by ring
              _ = C_BG * √M₃ + 2 * C_BG * M₃ * log (exp 1 + Hs 4 θ) := by rw [hsqM]
              _ ≤ C_BG * (1 + M₃) * log (exp 1 + Hs 4 θ) +
                    2 * C_BG * M₃ * log (exp 1 + Hs 4 θ) := by
                  have h1' : C_BG * √M₃ ≤ C_BG * (1 + M₃) := mul_le_mul_of_nonneg_left hsqrt_le hCBG0
                  have h2' : C_BG * (1 + M₃) ≤ C_BG * (1 + M₃) * log (exp 1 + Hs 4 θ) :=
                    le_mul_of_one_le_right (by positivity) hlog_ge1
                  linarith
              _ ≤ (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1) * log (exp 1 + Hs 4 θ) := by
                  have hle1 : C_BG * (1 + M₃) + 2 * C_BG * M₃ ≤ Gu + Gθ + 3 * C_BG * (1 + M₃) + 1 := by
                    nlinarith only [hCBG0, hM₃0, hGu0, hGθ0]
                  have hfac : C_BG * (1 + M₃) * log (exp 1 + Hs 4 θ) +
                      2 * C_BG * M₃ * log (exp 1 + Hs 4 θ) =
                      (C_BG * (1 + M₃) + 2 * C_BG * M₃) * log (exp 1 + Hs 4 θ) := by ring
                  rw [hfac]
                  exact mul_le_mul_of_nonneg_right hle1 (by linarith)
          have h1_le_e : (1 : ℝ) ≤ exp 1 + Hs 4 θ := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc N2 (fun z => pdw p1 a z * pdw (p2 ++ [b]) θ z)
              ≤ N2 (pdw p1 a) * (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) ^ 2 := h1
            _ ≤ M₃ * (C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) ^ 2 :=
                mul_le_mul_of_nonneg_right hN2_p (sq_nonneg _)
            _ = ((C_BG * (1 + √M₃ * (2 * log (exp 1 + Hs 4 θ)))) * √M₃) ^ 2 := by
                symm; rw [mul_pow, Real.sq_sqrt hM₃0]; ring
            _ ≤ B_tot ^ 2 := pow_le_pow_left₀ (by positivity) hB_le 2
            _ ≤ B_tot ^ 2 * (exp 1 + Hs 4 θ) := le_mul_of_one_le_right (sq_nonneg _) h1_le_e
  -- Combine over `nsplits w` and `w ∈ words 4`
  have hw_bound : ∀ w ∈ words 4,
      |∫ z in Q, pdw w θ z * pdw w (fun z => u₁ z * pd true θ z + u₂ z * pd false θ z) z| ≤
      2 * √(2 ^ 16 * 16) * B_tot * (exp 1 + Hs 4 θ) := by
    intro w hw
    have hwl : w.length ≤ 4 := mem_words.mp hw
    set G := pdw w θ
    have hG : SP G := hθ.pdw w
    set R : Bool → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun b a z =>
      ((nsplits w).map fun p => pdw p.1 a z * pdw p.2 (pd b θ) z).sum
    have hRsp : ∀ b a, SP a → SP (R b a) := fun b a ha =>
      SP.listSum _ fun p _ => (ha.pdw p.1).mul ((hθ.pd b).pdw p.2)
    have hRle : ∀ (b : Bool) (a : ℝ × ℝ → ℝ) (ha : SP a), Hs 3 a ≤ M₃ → Hs 4 a ≤ Hs 4 θ →
        (∀ c z, |pd c a z| ≤ Gu) →
        N2 (R b a) ≤ (2 ^ 16 * 16) * (B_tot ^ 2 * (exp 1 + Hs 4 θ)) := by
      intro b a ha hHa3 hHa4 hGa
      have h1 := N2_listSum_le (nsplits w) (F := fun p z => pdw p.1 a z * pdw p.2 (pd b θ) z)
        (fun p _ => ((ha.pdw p.1).mul ((hθ.pd b).pdw p.2)).continuous)
      have hX0 : 0 ≤ B_tot ^ 2 * (exp 1 + Hs 4 θ) :=
        mul_nonneg (sq_nonneg _) (by linarith [exp_pos 1])
      have h2 : ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z)).sum ≤
          (nsplits w).length * (B_tot ^ 2 * (exp 1 + Hs 4 θ)) := by
        have := List.sum_le_length_nsmul
          ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z))
          (B_tot ^ 2 * (exp 1 + Hs 4 θ))
          (by intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
              exact hsingle a ha hHa3 hHa4 hGa b w hwl p hp)
        simpa [nsmul_eq_mul] using this
      have hlen : (nsplits w).length ≤ 16 :=
        (length_nsplits_le w).trans ((Nat.pow_le_pow_right (by norm_num) hwl).trans (by norm_num))
      have h3 : (2 : ℝ) ^ (nsplits w).length ≤ 2 ^ 16 := pow_le_pow_right₀ (by norm_num) hlen
      have h4 : ((nsplits w).length : ℝ) ≤ 16 := by exact_mod_cast hlen
      calc N2 (R b a)
          ≤ 2 ^ (nsplits w).length *
              ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z)).sum := h1
        _ ≤ 2 ^ (nsplits w).length * ((nsplits w).length * (B_tot ^ 2 * (exp 1 + Hs 4 θ))) := by gcongr
        _ ≤ 2 ^ 16 * (16 * (B_tot ^ 2 * (exp 1 + Hs 4 θ))) := by gcongr
        _ = (2 ^ 16 * 16) * (B_tot ^ 2 * (exp 1 + Hs 4 θ)) := by ring
    have hcross : ∀ (b : Bool) (a : ℝ × ℝ → ℝ) (ha : SP a), Hs 3 a ≤ M₃ → Hs 4 a ≤ Hs 4 θ →
        (∀ c z, |pd c a z| ≤ Gu) →
        |∫ z in Q, G z * R b a z| ≤ √(2 ^ 16 * 16) * B_tot * (exp 1 + Hs 4 θ) := by
      intro b a ha hHa3 hHa4 hGa
      have h1 := abs_integral_mul_le hG.continuous (hRsp b a ha).continuous
      have h2 : √(N2 G) ≤ √(exp 1 + Hs 4 θ) :=
        Real.sqrt_le_sqrt ((N2_pdw_le_Hs hwl θ).trans (by linarith [exp_pos 1]))
      have h3 : √(N2 (R b a)) ≤ √(2 ^ 16 * 16) * B_tot * √(exp 1 + Hs 4 θ) := by
        calc √(N2 (R b a))
            ≤ √((2 ^ 16 * 16) * (B_tot ^ 2 * (exp 1 + Hs 4 θ))) :=
              Real.sqrt_le_sqrt (hRle b a ha hHa3 hHa4 hGa)
          _ = √(2 ^ 16 * 16) * (√(B_tot ^ 2) * √(exp 1 + Hs 4 θ)) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg _)]
          _ = √(2 ^ 16 * 16) * B_tot * √(exp 1 + Hs 4 θ) := by
              rw [Real.sqrt_sq hBtot_nn]; ring
      have hsq := Real.mul_self_sqrt (by linarith [exp_pos 1] : 0 ≤ exp 1 + Hs 4 θ)
      calc |∫ z in Q, G z * R b a z|
          ≤ √(N2 G) * √(N2 (R b a)) := h1
        _ ≤ √(exp 1 + Hs 4 θ) * (√(2 ^ 16 * 16) * B_tot * √(exp 1 + Hs 4 θ)) :=
            mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = √(2 ^ 16 * 16) * B_tot * (√(exp 1 + Hs 4 θ) * √(exp 1 + Hs 4 θ)) := by ring
        _ = √(2 ^ 16 * 16) * B_tot * (exp 1 + Hs 4 θ) := by rw [hsq]
    have e1 : pdw w (fun z => u₁ z * pd true θ z) = fun z => u₁ z * pd true G z + R true u₁ z := by
      rw [pdw_mul' hv.sp1 (hθ.pd true), pdw_pd hθ]
    have e2 : pdw w (fun z => u₂ z * pd false θ z) = fun z => u₂ z * pd false G z + R false u₂ z := by
      rw [pdw_mul' hv.sp2 (hθ.pd false), pdw_pd hθ]
    rw [pdw_add (hv.sp1.mul (hθ.pd true)) (hv.sp2.mul (hθ.pd false)), e1, e2]
    have e3 : ∀ z, G z * (u₁ z * pd true G z + R true u₁ z + (u₂ z * pd false G z + R false u₂ z)) =
        G z * (u₁ z * pd true G z + u₂ z * pd false G z) + G z * R true u₁ z +
          G z * R false u₂ z := fun z => by ring
    simp_rw [e3]
    have c1 := hv.sp1.continuous; have c2 := hv.sp2.continuous; have c3 := hG.continuous
    have c4 := (hG.pd true).continuous; have c5 := (hG.pd false).continuous
    have c6 := (hRsp true u₁ hv.sp1).continuous; have c7 := (hRsp false u₂ hv.sp2).continuous
    rw [integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
      integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
      integral_mul_adv_eq_zero hv.sp1 hv.sp2 hv.div hG, zero_add]
    calc |(∫ z in Q, G z * R true u₁ z) + ∫ z in Q, G z * R false u₂ z|
        ≤ |∫ z in Q, G z * R true u₁ z| + |∫ z in Q, G z * R false u₂ z| := abs_add_le _ _
      _ ≤ √(2 ^ 16 * 16) * B_tot * (exp 1 + Hs 4 θ) +
            √(2 ^ 16 * 16) * B_tot * (exp 1 + Hs 4 θ) :=
          add_le_add (hcross true u₁ hv.sp1 ((hv.Hs_le1 3).trans hM₃) (hv.Hs_le1 4) hGu1)
            (hcross false u₂ hv.sp2 ((hv.Hs_le2 3).trans hM₃) (hv.Hs_le2 4) hGu2)
      _ = 2 * √(2 ^ 16 * 16) * B_tot * (exp 1 + Hs 4 θ) := by ring
  calc 2 * ∑ w ∈ words 4,
        |∫ z in Q, pdw w θ z * pdw w (fun z => u₁ z * pd true θ z + u₂ z * pd false θ z) z|
      ≤ 2 * ∑ _w ∈ words 4, (2 * √(2 ^ 16 * 16) * B_tot * (exp 1 + Hs 4 θ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw_bound) (by norm_num)
    _ = (4 * ((words 4).card : ℝ) * √(2 ^ 16 * 16) * (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1)) *
          (exp 1 + Hs 4 θ) * log (exp 1 + Hs 4 θ) := by
        rw [Finset.sum_const, nsmul_eq_mul, hBdef]; ring

/-- **Level-5 energy commutator bound** using only `sobolev_Hs` once `Hs 4 θ ≤ M₄`:
`2 * ∑_{|w| ≤ 5} |⟨∂^w θ, ∂^w(u·∇θ)⟩| ≤ C₅ * √M₄ * (Hs 5 θ + M₄)`. -/
private lemma abs_sum_pdw_adv_Hs5_le {θ u₁ u₂ : ℝ × ℝ → ℝ} (hθ : SP θ) (hv : VelOf θ u₁ u₂)
    {M₄ : ℝ} (hM₄0 : 0 ≤ M₄) (hM₄ : Hs 4 θ ≤ M₄) :
    2 * ∑ w ∈ words 5,
      |∫ z in Q, pdw w θ z * pdw w (fun z => u₁ z * pd true θ z + u₂ z * pd false θ z) z| ≤
    (4 * ((words 5).card : ℝ) * √(K0 5) * √M₄) * (Hs 5 θ + M₄) := by
  have hsingle : ∀ (a : ℝ × ℝ → ℝ) (ha : SP a) (hHa4 : Hs 4 a ≤ M₄) (hHa5 : Hs 5 a ≤ Hs 5 θ)
      (b : Bool) (w : List Bool) (hw : w.length ≤ 5) (p : List Bool × List Bool)
      (hp : p ∈ nsplits w),
      N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z) ≤ sobC * M₄ * (Hs 5 θ + M₄) := by
    intro a ha hHa4 hHa5 b w hw p hp
    have hlen := length_of_mem_nsplits hp
    have hq_eq : pdw p.2 (pd b θ) = pdw (p.2 ++ [b]) θ := by rw [pdw_append]; rfl
    rw [hq_eq]
    have hHs5 : 0 ≤ Hs 5 θ := Hs_nonneg 5 θ
    have hC := sobC_nonneg
    by_cases hp2 : p.1.length ≤ 2
    · -- `|p.1| + 2 ≤ 4`: `L^∞` on `∂^{p.1} a` via `Hs 4 a ≤ M₄`, `L²` on `∂^{p.2 ++ [b]} θ` via `Hs 5 θ`
      have h1 := N2_mul_le (ha.pdw p.1).continuous (hθ.pdw (p.2 ++ [b])).continuous
        (fun z => (sobolev_Hs ha (s := 4) (by omega) z).trans
          (mul_le_mul_of_nonneg_left hHa4 hC))
      have h2 : N2 (pdw (p.2 ++ [b]) θ) ≤ Hs 5 θ + M₄ :=
        (N2_pdw_le_Hs (s := 5) (by simp; omega) θ).trans (by linarith)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC hM₄0))
    · by_cases hp3 : p.1.length = 3
      · -- `|p.1| = 3`, `|p.2| + 1 ≤ 3`: `L²` on `∂^{p.1} a` via `Hs 4 a ≤ M₄`, `L^∞` on `∂^{p.2 ++ [b]} θ` via `Hs 5 θ`
        have h1 := N2_mul_le' (ha.pdw p.1).continuous (hθ.pdw (p.2 ++ [b])).continuous
          (fun z => sobolev_Hs hθ (s := 5) (w := p.2 ++ [b]) (by simp; omega) z)
        have h2 : N2 (pdw p.1 a) ≤ M₄ := (N2_pdw_le_Hs (s := 4) (by omega) a).trans hHa4
        calc N2 (fun z => pdw p.1 a z * pdw (p.2 ++ [b]) θ z)
            ≤ N2 (pdw p.1 a) * (sobC * Hs 5 θ) := h1
          _ ≤ M₄ * (sobC * Hs 5 θ) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hC hHs5)
          _ = sobC * M₄ * Hs 5 θ := by ring
          _ ≤ sobC * M₄ * (Hs 5 θ + M₄) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC hM₄0)
      · -- `|p.1| ∈ {4, 5}`, `|p.2| + 1 ≤ 2`: `L²` on `∂^{p.1} a` via `Hs 5 θ`, `L^∞` on `∂^{p.2 ++ [b]} θ` via `Hs 4 θ ≤ M₄`
        have h1 := N2_mul_le' (ha.pdw p.1).continuous (hθ.pdw (p.2 ++ [b])).continuous
          (fun z => (sobolev_Hs hθ (s := 4) (w := p.2 ++ [b]) (by simp; omega) z).trans
            (mul_le_mul_of_nonneg_left hM₄ hC))
        have h2 : N2 (pdw p.1 a) ≤ Hs 5 θ + M₄ :=
          ((N2_pdw_le_Hs (s := 5) (by omega) a).trans hHa5).trans (by linarith)
        calc N2 (fun z => pdw p.1 a z * pdw (p.2 ++ [b]) θ z)
            ≤ N2 (pdw p.1 a) * (sobC * M₄) := h1
          _ ≤ (Hs 5 θ + M₄) * (sobC * M₄) := mul_le_mul_of_nonneg_right h2 (mul_nonneg hC hM₄0)
          _ = sobC * M₄ * (Hs 5 θ + M₄) := by ring
  have hw_bound : ∀ w ∈ words 5,
      |∫ z in Q, pdw w θ z * pdw w (fun z => u₁ z * pd true θ z + u₂ z * pd false θ z) z| ≤
      2 * √(K0 5) * √M₄ * (Hs 5 θ + M₄) := by
    intro w hw
    have hwl : w.length ≤ 5 := mem_words.mp hw
    set G := pdw w θ
    have hG : SP G := hθ.pdw w
    set R : Bool → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun b a z =>
      ((nsplits w).map fun p => pdw p.1 a z * pdw p.2 (pd b θ) z).sum
    have hRsp : ∀ b a, SP a → SP (R b a) := fun b a ha =>
      SP.listSum _ fun p _ => (ha.pdw p.1).mul ((hθ.pd b).pdw p.2)
    have hRle : ∀ (b : Bool) (a : ℝ × ℝ → ℝ) (ha : SP a), Hs 4 a ≤ M₄ → Hs 5 a ≤ Hs 5 θ →
        N2 (R b a) ≤ K0 5 * M₄ * (Hs 5 θ + M₄) := by
      intro b a ha hHa4 hHa5
      have h1 := N2_listSum_le (nsplits w) (F := fun p z => pdw p.1 a z * pdw p.2 (pd b θ) z)
        (fun p _ => ((ha.pdw p.1).mul ((hθ.pd b).pdw p.2)).continuous)
      have hX0 : 0 ≤ sobC * M₄ * (Hs 5 θ + M₄) :=
        mul_nonneg (mul_nonneg sobC_nonneg hM₄0) (add_nonneg (Hs_nonneg _ _) hM₄0)
      have h2 : ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z)).sum ≤
          (nsplits w).length * (sobC * M₄ * (Hs 5 θ + M₄)) := by
        have := List.sum_le_length_nsmul
          ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z))
          (sobC * M₄ * (Hs 5 θ + M₄))
          (by intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
              exact hsingle a ha hHa4 hHa5 b w hwl p hp)
        simpa [nsmul_eq_mul] using this
      have hlen : (nsplits w).length ≤ 2 ^ 5 :=
        (length_nsplits_le w).trans (Nat.pow_le_pow_right (by norm_num) hwl)
      have h3 : (2 : ℝ) ^ (nsplits w).length ≤ 2 ^ (2 ^ 5) := pow_le_pow_right₀ (by norm_num) hlen
      have h4 : ((nsplits w).length : ℝ) ≤ 2 ^ 5 := by exact_mod_cast hlen
      calc N2 (R b a)
          ≤ 2 ^ (nsplits w).length *
              ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z)).sum := h1
        _ ≤ 2 ^ (nsplits w).length * ((nsplits w).length * (sobC * M₄ * (Hs 5 θ + M₄))) := by gcongr
        _ ≤ 2 ^ (2 ^ 5) * (2 ^ 5 * (sobC * M₄ * (Hs 5 θ + M₄))) := by gcongr
        _ = K0 5 * M₄ * (Hs 5 θ + M₄) := by unfold K0; ring
    have hcross : ∀ (b : Bool) (a : ℝ × ℝ → ℝ) (ha : SP a), Hs 4 a ≤ M₄ → Hs 5 a ≤ Hs 5 θ →
        |∫ z in Q, G z * R b a z| ≤ √(K0 5) * √M₄ * (Hs 5 θ + M₄) := by
      intro b a ha hHa4 hHa5
      have h1 := abs_integral_mul_le hG.continuous (hRsp b a ha).continuous
      have h2 : √(N2 G) ≤ √(Hs 5 θ + M₄) :=
        Real.sqrt_le_sqrt ((N2_pdw_le_Hs hwl θ).trans (by linarith))
      have h3 : √(N2 (R b a)) ≤ √(K0 5) * √M₄ * √(Hs 5 θ + M₄) := by
        calc √(N2 (R b a))
            ≤ √(K0 5 * M₄ * (Hs 5 θ + M₄)) := Real.sqrt_le_sqrt (hRle b a ha hHa4 hHa5)
          _ = √(K0 5) * √M₄ * √(Hs 5 θ + M₄) := by
              rw [Real.sqrt_mul (mul_nonneg (K0_nonneg 5) hM₄0), Real.sqrt_mul (K0_nonneg 5)]
      have hsq := Real.mul_self_sqrt (add_nonneg (Hs_nonneg 5 θ) hM₄0)
      calc |∫ z in Q, G z * R b a z|
          ≤ √(N2 G) * √(N2 (R b a)) := h1
        _ ≤ √(Hs 5 θ + M₄) * (√(K0 5) * √M₄ * √(Hs 5 θ + M₄)) :=
            mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = √(K0 5) * √M₄ * (√(Hs 5 θ + M₄) * √(Hs 5 θ + M₄)) := by ring
        _ = √(K0 5) * √M₄ * (Hs 5 θ + M₄) := by rw [hsq]
    have e1 : pdw w (fun z => u₁ z * pd true θ z) = fun z => u₁ z * pd true G z + R true u₁ z := by
      rw [pdw_mul' hv.sp1 (hθ.pd true), pdw_pd hθ]
    have e2 : pdw w (fun z => u₂ z * pd false θ z) = fun z => u₂ z * pd false G z + R false u₂ z := by
      rw [pdw_mul' hv.sp2 (hθ.pd false), pdw_pd hθ]
    rw [pdw_add (hv.sp1.mul (hθ.pd true)) (hv.sp2.mul (hθ.pd false)), e1, e2]
    have e3 : ∀ z, G z * (u₁ z * pd true G z + R true u₁ z + (u₂ z * pd false G z + R false u₂ z)) =
        G z * (u₁ z * pd true G z + u₂ z * pd false G z) + G z * R true u₁ z +
          G z * R false u₂ z := fun z => by ring
    simp_rw [e3]
    have c1 := hv.sp1.continuous; have c2 := hv.sp2.continuous; have c3 := hG.continuous
    have c4 := (hG.pd true).continuous; have c5 := (hG.pd false).continuous
    have c6 := (hRsp true u₁ hv.sp1).continuous; have c7 := (hRsp false u₂ hv.sp2).continuous
    rw [integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
      integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
      integral_mul_adv_eq_zero hv.sp1 hv.sp2 hv.div hG, zero_add]
    calc |(∫ z in Q, G z * R true u₁ z) + ∫ z in Q, G z * R false u₂ z|
        ≤ |∫ z in Q, G z * R true u₁ z| + |∫ z in Q, G z * R false u₂ z| := abs_add_le _ _
      _ ≤ √(K0 5) * √M₄ * (Hs 5 θ + M₄) + √(K0 5) * √M₄ * (Hs 5 θ + M₄) :=
          add_le_add (hcross true u₁ hv.sp1 ((hv.Hs_le1 4).trans hM₄) (hv.Hs_le1 5))
            (hcross false u₂ hv.sp2 ((hv.Hs_le2 4).trans hM₄) (hv.Hs_le2 5))
      _ = 2 * √(K0 5) * √M₄ * (Hs 5 θ + M₄) := by ring
  calc 2 * ∑ w ∈ words 5,
        |∫ z in Q, pdw w θ z * pdw w (fun z => u₁ z * pd true θ z + u₂ z * pd false θ z) z|
      ≤ 2 * ∑ _w ∈ words 5, (2 * √(K0 5) * √M₄ * (Hs 5 θ + M₄)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw_bound) (by norm_num)
    _ = (4 * ((words 5).card : ℝ) * √(K0 5) * √M₄) * (Hs 5 θ + M₄) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Part 4: Time Derivative of `Hs s` Along a Smooth Solution & Main Theorem `Hs5_bounded_of_bkm` -/

private lemma hasDerivAt_Hs_sol {θ₀ : ℝ × ℝ → ℝ} {T : ℝ}
    {θ : ℝ → ℝ × ℝ → ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} (hsol : SmoothSolutionOn θ₀ T θ u)
    (s : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ => Hs s (θ τ))
      (2 * ∑ w ∈ words s, ∫ z in Q, pdw w (θ t) z *
        pdw w (fun z => -((u t z).1 * pd true (θ t) z + (u t z).2 * pd false (θ t) z)) z) t := by
  have htr : IsTransported T u θ₀ θ := ⟨hsol.smooth, hsol.periodic, hsol.init, hsol.eqn⟩
  exact hasDerivAt_Hs_transported htr s ht

/-- **BKM a priori bound.** A smooth solution of SQG on `[0, T_*)` with
`∫₀^{T_*} ‖∇θ(t)‖_{L^∞} dt < ∞` has bounded `H^5` norm on `[0, T_*)`. -/
theorem Hs5_bounded_of_bkm {θ₀ : ℝ × ℝ → ℝ} {Tstar : ℝ} (hT : 0 < Tstar)
    {θ : ℝ → ℝ × ℝ → ℝ} (hsol : IsSmoothSolution θ₀ Tstar θ)
    (hfin : (∫⁻ t in Ico 0 Tstar, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖) ≠ ⊤) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 Tstar, Hs 5 (θ t) ≤ M := by
  obtain ⟨C_log, hClog0, hLog⟩ := grad_vel_log_bound
  obtain ⟨C_BG, hCBG0, hBG⟩ := brezis_gallouet
  obtain ⟨Imax, hImax_def⟩ : ∃ Imax : ℝ,
      Imax = (∫⁻ t in Ico 0 Tstar, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖).toReal := ⟨_, rfl⟩
  have hImax0 : 0 ≤ Imax := hImax_def ▸ ENNReal.toReal_nonneg
  obtain ⟨E30, hE30⟩ : ∃ E30 : ℝ, E30 = Hs 3 θ₀ := ⟨_, rfl⟩
  obtain ⟨E40, hE40⟩ : ∃ E40 : ℝ, E40 = Hs 4 θ₀ := ⟨_, rfl⟩
  obtain ⟨E50, hE50⟩ : ∃ E50 : ℝ, E50 = Hs 5 θ₀ := ⟨_, rfl⟩
  have hE30_nn : 0 ≤ E30 := hE30 ▸ Hs_nonneg 3 θ₀
  have hE40_nn : 0 ≤ E40 := hE40 ▸ Hs_nonneg 4 θ₀
  have hE50_nn : 0 ≤ E50 := hE50 ▸ Hs_nonneg 5 θ₀
  -- Universal uniform constants `M₃`, `M₄`, `M₅` independent of `T < Tstar`!
  obtain ⟨c3, hc3_def⟩ : ∃ c3 : ℝ, c3 = C_E3 * (2 * C_log + 1) := ⟨_, rfl⟩
  have hc3_nn : 0 ≤ c3 := by rw [hc3_def]; have := C_E3_nonneg; positivity
  obtain ⟨M₃, hM₃_def⟩ : ∃ M₃ : ℝ,
      M₃ = exp (log (exp 1 + E30) * exp (c3 * (Tstar + Imax))) := ⟨_, rfl⟩
  have hM₃0 : 0 ≤ M₃ := by rw [hM₃_def]; exact (exp_pos _).le
  obtain ⟨c4, hc4_def⟩ : ∃ c4 : ℝ,
      c4 = 4 * ((words 4).card : ℝ) * √(2 ^ 16 * 16) *
        (C_log * (1 + log (1 + M₃)) + 1 + 3 * C_BG * (1 + M₃) + 1) := ⟨_, rfl⟩
  have hc4_nn : 0 ≤ c4 := by
    rw [hc4_def]
    have h1 : 0 ≤ log (1 + M₃) := Real.log_nonneg (by linarith)
    positivity
  obtain ⟨M₄, hM₄_def⟩ : ∃ M₄ : ℝ,
      M₄ = exp (log (exp 1 + E40) * exp (c4 * (Tstar + Imax))) := ⟨_, rfl⟩
  have hM₄0 : 0 ≤ M₄ := by rw [hM₄_def]; exact (exp_pos _).le
  obtain ⟨c5, hc5_def⟩ : ∃ c5 : ℝ,
      c5 = 4 * ((words 5).card : ℝ) * √(K0 5) * √M₄ + 1 := ⟨_, rfl⟩
  have hc5_pos : 0 < c5 := by
    rw [hc5_def]; have := K0_nonneg 5; positivity
  obtain ⟨M₅, hM₅_def⟩ : ∃ M₅ : ℝ, M₅ = (E50 + M₄) * exp (c5 * Tstar) := ⟨_, rfl⟩
  refine ⟨M₅, fun t0 ht0 => ?_⟩
  -- Restrict `hsol` to a closed interval `[0, T]` containing `t0` with `0 < T < Tstar`
  let T : ℝ := (t0 + Tstar) / 2
  have hT0 : 0 < T := by dsimp [T]; linarith [ht0.1, ht0.2]
  have hTT : T < Tstar := by dsimp [T]; linarith [ht0.2]
  have ht0_mem : t0 ∈ Icc 0 T := ⟨ht0.1, by dsimp [T]; linarith [ht0.2]⟩
  obtain ⟨u, hsolT⟩ := hsol.restrict hTT
  have hGcont : ContinuousOn (fun t => gradSup (θ t)) (Icc 0 T) := continuousOn_gradSup hT0 hsolT
  have hGint : ∫ t in (0 : ℝ)..T, gradSup (θ t) ≤ Imax := by
    rw [hImax_def]; exact integral_gradSup_le_bkm hT0 hTT hsolT hfin
  -- Step 1: Uniform `Hs 3` bound `Hs 3 (θ t) ≤ M₃` on `[0, T]`
  have hHs3_le : ∀ t ∈ Icc 0 T, Hs 3 (θ t) ≤ M₃ := by
    have hlog3 : ∀ t ∈ Icc 0 T,
        log (exp 1 + Hs 3 (θ t)) ≤ log (exp 1 + E30) *
          exp (∫ s in (0 : ℝ)..t, c3 * (1 + gradSup (θ s))) := by
      have hres := log_gronwall (E := fun t => Hs 3 (θ t))
        (α := fun s => c3 * (1 + gradSup (θ s))) hT0
        (hsolT.fam.continuousOn_Hs (uniqueDiffOn_Icc hT0) 3)
        (fun t _ => Hs_nonneg 3 (θ t)) (fun t ht => hasDerivAt_Hs_sol hsolT 3 ht)
        (continuousOn_const.mul (continuousOn_const.add hGcont))
        (fun t _ => mul_nonneg hc3_nn (by linarith [gradSup_nonneg (θ t)]))
        (fun t ht => by
          have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
          have hsp := hsolT.sp htI
          have hv := hsolT.velOf htI
          set Gθ := gradSup (θ t)
          have hGθ0 : 0 ≤ Gθ := gradSup_nonneg (θ t)
          have hGθ : ∀ b z, |pd b (θ t) z| ≤ Gθ := fun b z => abs_pd_le_gradSup hsp b z
          set Gu := C_log * (1 + Gθ * (1 + log (1 + Hs 3 (θ t))))
          have hlog1_nn : 0 ≤ log (1 + Hs 3 (θ t)) := Real.log_nonneg (by linarith [Hs_nonneg 3 (θ t)])
          have hGu0 : 0 ≤ Gu := by positivity
          have hGu := hLog hsp (hsolT.vel t htI) hGθ0 hGθ
          have hcomm := abs_sum_pdw_adv_Hs3_le hsp hv hGθ0 hGu0 hGθ
            (fun b z => (hGu b z).1) (fun b z => (hGu b z).2)
          have hsum_le : 2 * ∑ w ∈ words 3, ∫ z in Q, pdw w (θ t) z *
                pdw w (fun z => -((u t z).1 * pd true (θ t) z + (u t z).2 * pd false (θ t) z)) z ≤
              C_E3 * (Gu + Gθ) * Hs 3 (θ t) := by
            refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by norm_num)).trans hcomm
            rw [pdw_neg ((hv.sp1.mul (hsp.pd true)).add (hv.sp2.mul (hsp.pd false)))]
            simp_rw [mul_neg]; rw [integral_neg]; exact neg_le_abs _
          have hlog_ge1 : 1 ≤ log (exp 1 + Hs 3 (θ t)) := by
            calc (1 : ℝ) = log (exp 1) := (Real.log_exp 1).symm
              _ ≤ log (exp 1 + Hs 3 (θ t)) :=
                  Real.log_le_log (exp_pos 1) (by linarith [Hs_nonneg 3 (θ t)])
          have hlog_le : 1 + log (1 + Hs 3 (θ t)) ≤ 2 * log (exp 1 + Hs 3 (θ t)) := by
            have h1 : log (1 + Hs 3 (θ t)) ≤ log (exp 1 + Hs 3 (θ t)) :=
              Real.log_le_log (by linarith [Hs_nonneg 3 (θ t)])
                (by linarith [Real.add_one_le_exp (1 : ℝ)])
            linarith
          have hGu_Gθ : Gu + Gθ ≤ (2 * C_log + 1) * (1 + Gθ) * log (exp 1 + Hs 3 (θ t)) := by
            have h1 : Gθ * (1 + log (1 + Hs 3 (θ t))) ≤ Gθ * (2 * log (exp 1 + Hs 3 (θ t))) :=
              mul_le_mul_of_nonneg_left hlog_le hGθ0
            have h2 : C_log * (1 + Gθ * (1 + log (1 + Hs 3 (θ t)))) ≤
                2 * C_log * (1 + Gθ) * log (exp 1 + Hs 3 (θ t)) := by
              nlinarith only [h1, hClog0, hGθ0, hlog_ge1]
            have h3 : Gθ ≤ (1 + Gθ) * log (exp 1 + Hs 3 (θ t)) := by
              nlinarith only [hGθ0, hlog_ge1]
            linarith only [h2, h3]
          have hHs3_le_e : Hs 3 (θ t) ≤ exp 1 + Hs 3 (θ t) := by linarith [exp_pos 1]
          calc 2 * ∑ w ∈ words 3, ∫ z in Q, pdw w (θ t) z *
                  pdw w (fun z => -((u t z).1 * pd true (θ t) z + (u t z).2 * pd false (θ t) z)) z
              ≤ C_E3 * (Gu + Gθ) * Hs 3 (θ t) := hsum_le
            _ ≤ C_E3 * ((2 * C_log + 1) * (1 + Gθ) * log (exp 1 + Hs 3 (θ t))) *
                  (exp 1 + Hs 3 (θ t)) := by
                have h1 := mul_le_mul_of_nonneg_left hGu_Gθ C_E3_nonneg
                exact mul_le_mul h1 hHs3_le_e (Hs_nonneg 3 (θ t)) (by have := C_E3_nonneg; positivity)
            _ = c3 * (1 + Gθ) * (exp 1 + Hs 3 (θ t)) * log (exp 1 + Hs 3 (θ t)) := by
                rw [hc3_def]; ring)
      intro t ht
      have h1 := hres t ht
      rwa [hsolT.init, ← hE30] at h1
    intro t ht
    have hint_le : ∫ s in (0 : ℝ)..t, c3 * (1 + gradSup (θ s)) ≤ c3 * (Tstar + Imax) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const ((hGcont.mono (uIcc_subset_Icc ⟨le_rfl, hT0.le⟩ ht)).intervalIntegrable),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      have hGt : ∫ s in (0 : ℝ)..t, gradSup (θ s) ≤ ∫ s in (0 : ℝ)..T, gradSup (θ s) := by
        have hsub : (∫ s in (0 : ℝ)..t, gradSup (θ s)) + (∫ s in t..T, gradSup (θ s)) =
            ∫ s in (0 : ℝ)..T, gradSup (θ s) :=
          intervalIntegral.integral_add_adjacent_intervals
            ((hGcont.mono (uIcc_subset_Icc ⟨le_rfl, hT0.le⟩ ht)).intervalIntegrable)
            ((hGcont.mono (uIcc_subset_Icc ht ⟨hT0.le, le_rfl⟩)).intervalIntegrable)
        have hnn : 0 ≤ ∫ s in t..T, gradSup (θ s) :=
          intervalIntegral.integral_nonneg ht.2 fun s _ => gradSup_nonneg (θ s)
        linarith
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2, hTT, hGt, hGint]) hc3_nn
    have hlog_nn : 0 ≤ log (exp 1 + E30) :=
      Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlog_le : log (exp 1 + Hs 3 (θ t)) ≤ log (exp 1 + E30) * exp (c3 * (Tstar + Imax)) :=
      (hlog3 t ht).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hint_le) hlog_nn)
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by linarith [exp_pos 1, Hs_nonneg 3 (θ t)]), ← hM₃_def] at hexp
    linarith [exp_pos 1]
  -- Step 2: Uniform `Hs 4` bound `Hs 4 (θ t) ≤ M₄` on `[0, T]`
  have hHs4_le : ∀ t ∈ Icc 0 T, Hs 4 (θ t) ≤ M₄ := by
    have hlog4 : ∀ t ∈ Icc 0 T,
        log (exp 1 + Hs 4 (θ t)) ≤ log (exp 1 + E40) *
          exp (∫ s in (0 : ℝ)..t, c4 * (1 + gradSup (θ s))) := by
      have hres := log_gronwall (E := fun t => Hs 4 (θ t))
        (α := fun s => c4 * (1 + gradSup (θ s))) hT0
        (hsolT.fam.continuousOn_Hs (uniqueDiffOn_Icc hT0) 4)
        (fun t _ => Hs_nonneg 4 (θ t)) (fun t ht => hasDerivAt_Hs_sol hsolT 4 ht)
        (continuousOn_const.mul (continuousOn_const.add hGcont))
        (fun t _ => mul_nonneg hc4_nn (by linarith [gradSup_nonneg (θ t)]))
        (fun t ht => by
          have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
          have hsp := hsolT.sp htI
          have hv := hsolT.velOf htI
          set Gθ := gradSup (θ t)
          have hGθ0 : 0 ≤ Gθ := gradSup_nonneg (θ t)
          have hGθ : ∀ b z, |pd b (θ t) z| ≤ Gθ := fun b z => abs_pd_le_gradSup hsp b z
          set Gu := C_log * (1 + Gθ * (1 + log (1 + M₃)))
          have hlogM₃ : 0 ≤ log (1 + M₃) := Real.log_nonneg (by linarith)
          have hGu0 : 0 ≤ Gu := by positivity
          have hGu_raw := hLog hsp (hsolT.vel t htI) hGθ0 hGθ
          have hlog3_le : log (1 + Hs 3 (θ t)) ≤ log (1 + M₃) :=
            Real.log_le_log (by linarith [Hs_nonneg 3 (θ t)]) (by linarith [hHs3_le t htI])
          have hGu_bd : ∀ b z, |pd b (fun y => (u t y).1) z| ≤ Gu ∧
              |pd b (fun y => (u t y).2) z| ≤ Gu := by
            intro b z
            have hstep : C_log * (1 + Gθ * (1 + log (1 + Hs 3 (θ t)))) ≤ Gu := by
              dsimp only [Gu]; gcongr
            exact ⟨(hGu_raw b z).1.trans hstep, (hGu_raw b z).2.trans hstep⟩
          have hcomm := abs_sum_pdw_adv_Hs4_le hCBG0 hBG hsp hv hGθ0 hGu0 hM₃0 (hHs3_le t htI)
            hGθ (fun b z => (hGu_bd b z).1) (fun b z => (hGu_bd b z).2)
          have hsum_le : 2 * ∑ w ∈ words 4, ∫ z in Q, pdw w (θ t) z *
                pdw w (fun z => -((u t z).1 * pd true (θ t) z + (u t z).2 * pd false (θ t) z)) z ≤
              (4 * ((words 4).card : ℝ) * √(2 ^ 16 * 16) * (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1)) *
                (exp 1 + Hs 4 (θ t)) * log (exp 1 + Hs 4 (θ t)) := by
            refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by norm_num)).trans hcomm
            rw [pdw_neg ((hv.sp1.mul (hsp.pd true)).add (hv.sp2.mul (hsp.pd false)))]
            simp_rw [mul_neg]; rw [integral_neg]; exact neg_le_abs _
          have hcoeff_le : 4 * ((words 4).card : ℝ) * √(2 ^ 16 * 16) *
                (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1) ≤ c4 * (1 + Gθ) := by
            rw [hc4_def]
            have hlin : Gu + Gθ + 3 * C_BG * (1 + M₃) + 1 ≤
                (C_log * (1 + log (1 + M₃)) + 1 + 3 * C_BG * (1 + M₃) + 1) * (1 + Gθ) := by
              dsimp only [Gu]
              have h1 : 0 ≤ C_log * log (1 + M₃) := mul_nonneg hClog0 hlogM₃
              have h2 : 0 ≤ 3 * C_BG * (1 + M₃) * Gθ := by positivity
              linarith only [h1, h2, hGθ0]
            have hfac : 0 ≤ 4 * ((words 4).card : ℝ) * √(2 ^ 16 * 16) := by positivity
            calc 4 * ((words 4).card : ℝ) * √(2 ^ 16 * 16) * (Gu + Gθ + 3 * C_BG * (1 + M₃) + 1)
                ≤ 4 * ((words 4).card : ℝ) * √(2 ^ 16 * 16) *
                    ((C_log * (1 + log (1 + M₃)) + 1 + 3 * C_BG * (1 + M₃) + 1) * (1 + Gθ)) :=
                  mul_le_mul_of_nonneg_left hlin hfac
              _ = _ := by ring
          have hlog_nn : 0 ≤ log (exp 1 + Hs 4 (θ t)) :=
            Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ), Hs_nonneg 4 (θ t)])
          have he_nn : 0 ≤ exp 1 + Hs 4 (θ t) := by linarith [exp_pos 1, Hs_nonneg 4 (θ t)]
          exact hsum_le.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff_le he_nn) hlog_nn))
      intro t ht
      have h1 := hres t ht
      rwa [hsolT.init, ← hE40] at h1
    intro t ht
    have hint_le : ∫ s in (0 : ℝ)..t, c4 * (1 + gradSup (θ s)) ≤ c4 * (Tstar + Imax) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const ((hGcont.mono (uIcc_subset_Icc ⟨le_rfl, hT0.le⟩ ht)).intervalIntegrable),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      have hGt : ∫ s in (0 : ℝ)..t, gradSup (θ s) ≤ ∫ s in (0 : ℝ)..T, gradSup (θ s) := by
        have hsub : (∫ s in (0 : ℝ)..t, gradSup (θ s)) + (∫ s in t..T, gradSup (θ s)) =
            ∫ s in (0 : ℝ)..T, gradSup (θ s) :=
          intervalIntegral.integral_add_adjacent_intervals
            ((hGcont.mono (uIcc_subset_Icc ⟨le_rfl, hT0.le⟩ ht)).intervalIntegrable)
            ((hGcont.mono (uIcc_subset_Icc ht ⟨hT0.le, le_rfl⟩)).intervalIntegrable)
        have hnn : 0 ≤ ∫ s in t..T, gradSup (θ s) :=
          intervalIntegral.integral_nonneg ht.2 fun s _ => gradSup_nonneg (θ s)
        linarith
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2, hTT, hGt, hGint]) hc4_nn
    have hlog_nn : 0 ≤ log (exp 1 + E40) :=
      Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hlog_le : log (exp 1 + Hs 4 (θ t)) ≤ log (exp 1 + E40) * exp (c4 * (Tstar + Imax)) :=
      (hlog4 t ht).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hint_le) hlog_nn)
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (by linarith [exp_pos 1, Hs_nonneg 4 (θ t)]), ← hM₄_def] at hexp
    linarith [exp_pos 1]
  -- Step 3: Uniform `Hs 5` bound `Hs 5 (θ t0) ≤ M₅` via ordinary linear Grönwall!
  have hgron5 := gronwall_linear_exp (E := fun t => Hs 5 (θ t)) hT0 hc5_pos (mul_nonneg hc5_pos.le hM₄0) le_rfl
    (lt_add_one c5) (hsolT.fam.continuousOn_Hs (uniqueDiffOn_Icc hT0) 5)
    (fun t ht => hasDerivAt_Hs_sol hsolT 5 ht)
    (fun t ht => by
      have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hsp := hsolT.sp htI
      have hv := hsolT.velOf htI
      have hcomm := abs_sum_pdw_adv_Hs5_le hsp hv hM₄0 (hHs4_le t htI)
      have hsum_le : 2 * ∑ w ∈ words 5, ∫ z in Q, pdw w (θ t) z *
            pdw w (fun z => -((u t z).1 * pd true (θ t) z + (u t z).2 * pd false (θ t) z)) z ≤
          (4 * ((words 5).card : ℝ) * √(K0 5) * √M₄) * (Hs 5 (θ t) + M₄) := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => ?_) (by norm_num)).trans hcomm
        rw [pdw_neg ((hv.sp1.mul (hsp.pd true)).add (hv.sp2.mul (hsp.pd false)))]
        simp_rw [mul_neg]; rw [integral_neg]; exact neg_le_abs _
      have hc5_ge : 4 * ((words 5).card : ℝ) * √(K0 5) * √M₄ ≤ c5 := by
        rw [hc5_def]; linarith
      have hle2 : (4 * ((words 5).card : ℝ) * √(K0 5) * √M₄) * (Hs 5 (θ t) + M₄) ≤
          c5 * (Hs 5 (θ t) + M₄) :=
        mul_le_mul_of_nonneg_right hc5_ge (add_nonneg (Hs_nonneg 5 (θ t)) hM₄0)
      linarith only [hsum_le, hle2])
  have hfin_t0 := hgron5 t0 ht0_mem
  rw [hsolT.init, ← hE50, mul_div_cancel_left₀ M₄ hc5_pos.ne', zero_div, zero_mul, add_zero] at hfin_t0
  calc Hs 5 (θ t0) ≤ (E50 + M₄) * exp (c5 * t0) := hfin_t0
    _ ≤ (E50 + M₄) * exp (c5 * Tstar) :=
        mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht0.2.le hc5_pos.le))
          (add_nonneg hE50_nn hM₄0)
    _ = M₅ := hM₅_def.symm

end SQG.CMT
