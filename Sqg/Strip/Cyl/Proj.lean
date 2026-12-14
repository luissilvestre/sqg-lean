/-
Orthogonal Fourier projections `cylProj N S f` onto arbitrary horizontal frequency masks
`S : Set ℕ` on the cylinder `ℝ / (2πNℤ) × symE lo hi`:
- `perXRaw_cylProj`: `2πN`-periodicity,
- `cylProj_properties`: `ContinuousOn`, orthogonal splitting `cylProj S + cylProj Sᶜ = id`,
  Parseval contraction `weakL2Raw i j (cylProj S f) ≤ ofReal A`, and Bernstein inequalities
  `weakL2Raw (i + d) j (cylProj S f) ≤ ofReal (R ^ d * A)` on bounded masks `∀ n ∈ S, n / N ≤ R`.

All theorems are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
with flat imports (`Sqg.Strip.Cyl.Sobolev` only).
-/
import Sqg.Strip.Cyl.Sobolev

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### 1. Definition and periodicity of `cylProj` -/

/-- Orthogonal Fourier projection of `f` onto a horizontal frequency mask `S : Set ℕ`
(defined via the pointwise Fourier series of `f`). -/
def cylProj (N : ℕ) (S : Set ℕ) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, if n ∈ S then
    (if n = 0 then cylMode0 N f q.2
     else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) +
          cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N))
  else 0

lemma perXRaw_cylProj (N : ℕ) (hN : 1 ≤ N) (S : Set ℕ) (f : ℝ × ℝ → ℝ) :
    PerXRaw (N : ℝ) (cylProj N S f) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  intro q
  dsimp only [cylProj]
  refine tsum_congr fun n => ?_
  by_cases hS : n ∈ S
  · simp only [hS, ↓reduceIte]
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
    · simp only [hn, ↓reduceIte]
      have harg : (n : ℝ) * (q.1 + 2 * π * (N : ℝ)) / (N : ℝ) =
          (n : ℝ) * q.1 / (N : ℝ) + (n : ℕ) * (2 * π) := by field_simp
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  · simp only [hS, ↓reduceIte]

/-! ### 2. Modular IBP & measurability helpers for `trigDerivPair` -/

private lemma ibp_trig_dxy_x {N : ℕ} (hN : 1 ≤ N) {lo hi : ℝ} :
    ∀ (i' : ℕ) (y : ℝ) (φ : ℝ × ℝ → ℝ), IsCylTest (N : ℝ) lo hi φ →
      ∀ (a b : ℝ) (n : ℕ),
      (∫ x in (0 : ℝ)..(2 * π * N),
        (a * cos (((n : ℝ) / N) * x) + b * sin (((n : ℝ) / N) * x)) * dxyRaw i' 0 φ (x, y)) =
        (-1 : ℝ) ^ i' * ∫ x in (0 : ℝ)..(2 * π * N),
          ((trigDerivPair ((n : ℝ) / N) i' (a, b)).1 * cos (((n : ℝ) / N) * x) +
           (trigDerivPair ((n : ℝ) / N) i' (a, b)).2 * sin (((n : ℝ) / N) * x)) * φ (x, y)
  | 0, y, φ, _, a, b, n => by simp [dxyRaw_zero_zero, trigDerivPair]
  | i' + 1, y, φ, hφ, a, b, n => by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
      have hstep : ∀ x, dxyRaw (i' + 1) 0 φ (x, y) =
          dxyRaw i' 0 (fun p => deriv (fun t => φ (t, p.2)) p.1) (x, y) := fun x =>
        dxyRaw_succ_x i' hφ.1 (x, y)
      simp_rw [hstep]
      rw [ibp_trig_dxy_x hN i' y (fun p => deriv (fun t => φ (t, p.2)) p.1)
        (isCylTest_deriv_x hφ) a b n]
      set p := trigDerivPair ((n : ℝ) / N) i' (a, b)
      have hibp := ibp_per_one (N := (N : ℝ))
        (u := fun x => p.1 * cos (((n : ℝ) / N) * x) + p.2 * sin (((n : ℝ) / N) * x))
        (u' := fun x => (((n : ℝ) / N) * p.2) * cos (((n : ℝ) / N) * x) +
          (-(((n : ℝ) / N) * p.1)) * sin (((n : ℝ) / N) * x))
        (φ := fun x => φ (x, y))
        (fun x => hasDerivAt_trigPair ((n : ℝ) / N) p.1 p.2 x)
        (by fun_prop)
        (by
          have harg : ((n : ℝ) / N) * (2 * π * N) = 0 + (n : ℕ) * (2 * π) := by field_simp; ring
          rw [harg, mul_zero, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi])
        (hφ.1.comp (contDiff_id.prodMk contDiff_const))
        (by simpa using hφ.2.1 (0, y))
      have hcomm : ∀ (k : ℝ) (r : ℕ) (a b : ℝ),
          (((k * (trigDerivPair k r (a, b)).2), -(k * (trigDerivPair k r (a, b)).1)) : ℝ × ℝ) =
            trigDerivPair k (r + 1) (a, b) := by
        intro k r; induction r with
        | zero => intro a b; rfl
        | succ r ihr => intro a b; exact ihr (k * b) (-(k * a))
      rw [hibp, ← hcomm ((n : ℝ) / N) i' a b]
      simp only [p, pow_succ]; ring

private lemma dxy_split_y {N lo hi : ℝ} (i : ℕ) :
    ∀ (j' : ℕ) (φ : ℝ × ℝ → ℝ), IsCylTest N lo hi φ →
      (∀ q, dxyRaw i j' φ q = dxyRaw i 0 (fun p => iteratedDeriv j' (fun t => φ (p.1, t)) p.2) q) ∧
      IsCylTest N lo hi (fun p => iteratedDeriv j' (fun t => φ (p.1, t)) p.2)
  | 0, φ, hφ => ⟨fun q => by simp [iteratedDeriv_zero], by simpa [iteratedDeriv_zero] using hφ⟩
  | j' + 1, φ, hφ => by
      have h1 := dxy_split_y i j' (fun p => deriv (fun t => φ (p.1, t)) p.2) (isCylTest_deriv_y hφ)
      have hiter_eq : (fun p : ℝ × ℝ => iteratedDeriv j' (fun t => deriv (fun s => φ (p.1, s)) t) p.2) =
          fun p : ℝ × ℝ => iteratedDeriv (j' + 1) (fun t => φ (p.1, t)) p.2 := by
        ext p; rw [iteratedDeriv_succ']
      refine ⟨fun q => ?_, hiter_eq ▸ h1.2⟩
      rw [dxyRaw_succ_y i j' hφ.1 q, h1.1 q, hiter_eq]

private lemma trigDerivPair_zero_succ (r : ℕ) (a b : ℝ) :
    trigDerivPair 0 (r + 1) (a, b) = (0, 0) := by
  induction r generalizing a b with
  | zero => simp [trigDerivPair]
  | succ r ih => exact ih (0 * b) (-(0 * a))

private lemma continuousOn_trigDerivPair {s : Set ℝ} (k : ℝ) :
    ∀ (r : ℕ) (a b : ℝ → ℝ), ContinuousOn a s → ContinuousOn b s →
      ContinuousOn (fun y => (trigDerivPair k r (a y, b y)).1) s ∧
      ContinuousOn (fun y => (trigDerivPair k r (a y, b y)).2) s
  | 0, _a, _b, ha, hb => ⟨ha, hb⟩
  | r + 1, _a, _b, ha, hb =>
      continuousOn_trigDerivPair k r _ _ (continuousOn_const.mul hb) (continuousOn_const.mul ha).neg

private lemma aestronglyMeasurable_trigDerivPair {μ : Measure ℝ} (k : ℝ) :
    ∀ (r : ℕ) (a b : ℝ → ℝ), AEStronglyMeasurable a μ → AEStronglyMeasurable b μ →
      AEStronglyMeasurable (fun y => (trigDerivPair k r (a y, b y)).1) μ ∧
      AEStronglyMeasurable (fun y => (trigDerivPair k r (a y, b y)).2) μ
  | 0, _a, _b, ha, hb => ⟨ha, hb⟩
  | r + 1, _a, _b, ha, hb =>
      aestronglyMeasurable_trigDerivPair k r _ _
        (aestronglyMeasurable_const.mul hb) (aestronglyMeasurable_const.mul ha).neg

private lemma trigDerivPair_ibp_H1D {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {m j : ℕ} (hm : 1 ≤ m) (hj : j ≤ m) (k : ℝ) :
    ∀ (r : ℕ) (a b : H1D lo hi m) (c1 c2 : ℝ) (φ : ℝ → ℝ), IsTest1D lo hi φ →
      (∫ y in symE lo hi,
        ((trigDerivPair k r (H1D.derivRep lo hi m a 0 y, H1D.derivRep lo hi m b 0 y)).1 * c1 +
         (trigDerivPair k r (H1D.derivRep lo hi m a 0 y, H1D.derivRep lo hi m b 0 y)).2 * c2) *
        iteratedDeriv j φ y) =
      (-1 : ℝ) ^ j * ∫ y in symE lo hi,
        ((trigDerivPair k r
            (((H1D.derivL2CLM hlo hlt m j a : L2E lo hi) : ℝ → ℝ) y,
             ((H1D.derivL2CLM hlo hlt m j b : L2E lo hi) : ℝ → ℝ) y)).1 * c1 +
         (trigDerivPair k r
            (((H1D.derivL2CLM hlo hlt m j a : L2E lo hi) : ℝ → ℝ) y,
             ((H1D.derivL2CLM hlo hlt m j b : L2E lo hi) : ℝ → ℝ) y)).2 * c2) * φ y
  | 0, a, b, c1, c2, φ, hφ => by
      simp only [trigDerivPair]
      have hia : IntegrableOn (fun y => H1D.derivRep lo hi m a 0 y * c1 * iteratedDeriv j φ y)
          (symE lo hi) volume :=
        (((H1D.derivRep_continuousOn hlo hlt m a 0 (by omega)).mul continuousOn_const).mul
          (contDiff_infty_iteratedDeriv_1d hφ.1 j).continuous.continuousOn).integrableOn_compact
          (isCompact_symE hlo)
      have hib : IntegrableOn (fun y => H1D.derivRep lo hi m b 0 y * c2 * iteratedDeriv j φ y)
          (symE lo hi) volume :=
        (((H1D.derivRep_continuousOn hlo hlt m b 0 (by omega)).mul continuousOn_const).mul
          (contDiff_infty_iteratedDeriv_1d hφ.1 j).continuous.continuousOn).integrableOn_compact
          (isCompact_symE hlo)
      have hint2 : ∀ (u : H1D lo hi m) (c0 : ℝ),
          IntegrableOn (fun y => ((H1D.derivL2CLM hlo hlt m j u : L2E lo hi) : ℝ → ℝ) y * c0 * φ y)
            (symE lo hi) volume := fun u c0 => by
        have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
        obtain ⟨M1, hM1⟩ := (isCompact_symE hlo).exists_bound_of_continuousOn hφ.1.continuous.continuousOn
        refine ((((Lp.memLp (H1D.derivL2CLM hlo hlt m j u)).integrable one_le_two).norm.const_mul
          (|c0| * max M1 0))).mono' ?_ ?_
        · exact ((Lp.aestronglyMeasurable _).mul aestronglyMeasurable_const).mul
            hφ.1.continuous.aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (measurableSet_symE hlo)] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |φ y| ≤ max M1 0 := by
            have := (hM1 y hy).trans (le_max_left M1 0); rwa [Real.norm_eq_abs] at this
          have h2 : |((H1D.derivL2CLM hlo hlt m j u : L2E lo hi) : ℝ → ℝ) y| * |c0| * |φ y| ≤
              |((H1D.derivL2CLM hlo hlt m j u : L2E lo hi) : ℝ → ℝ) y| * |c0| * max M1 0 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          simpa [Real.norm_eq_abs, mul_assoc, mul_comm, mul_left_comm] using h2
      have hsplit_l : (fun y => (H1D.derivRep lo hi m a 0 y * c1 + H1D.derivRep lo hi m b 0 y * c2) *
          iteratedDeriv j φ y) = fun y => H1D.derivRep lo hi m a 0 y * c1 * iteratedDeriv j φ y +
            H1D.derivRep lo hi m b 0 y * c2 * iteratedDeriv j φ y := funext fun _ => by ring
      have hsplit_r : (fun y => (((H1D.derivL2CLM hlo hlt m j a : L2E lo hi) : ℝ → ℝ) y * c1 +
          ((H1D.derivL2CLM hlo hlt m j b : L2E lo hi) : ℝ → ℝ) y * c2) * φ y) =
          fun y => ((H1D.derivL2CLM hlo hlt m j a : L2E lo hi) : ℝ → ℝ) y * c1 * φ y +
            ((H1D.derivL2CLM hlo hlt m j b : L2E lo hi) : ℝ → ℝ) y * c2 * φ y := funext fun _ => by ring
      rw [hsplit_l, hsplit_r, integral_add hia hib, integral_add (hint2 a c1) (hint2 b c2)]
      have hibp1 : ∀ (u : H1D lo hi m) (c0 : ℝ),
          (∫ y in symE lo hi, H1D.derivRep lo hi m u 0 y * c0 * iteratedDeriv j φ y) =
          (-1 : ℝ) ^ j * ∫ y in symE lo hi,
            ((H1D.derivL2CLM hlo hlt m j u : L2E lo hi) : ℝ → ℝ) y * c0 * φ y := fun u c0 => by
        have h1 : (fun y => H1D.derivRep lo hi m u 0 y * c0 * iteratedDeriv j φ y) =
            fun y => c0 * (H1D.derivRep lo hi m u 0 y * iteratedDeriv j φ y) := funext fun _ => by ring
        have h2 : (fun y => ((H1D.derivL2CLM hlo hlt m j u : L2E lo hi) : ℝ → ℝ) y * c0 * φ y) =
            fun y => c0 * (((H1D.derivL2CLM hlo hlt m j u : L2E lo hi) : ℝ → ℝ) y * φ y) := funext fun _ => by ring
        rw [h1, h2, integral_const_mul, integral_const_mul, H1D.ibp hlo hlt m u j hj hφ]
        have hcongr : (∫ y in symE lo hi, H1D.derivRep lo hi m u j y * φ y) =
            ∫ y in symE lo hi, ((H1D.derivL2CLM hlo hlt m j u : L2E lo hi) : ℝ → ℝ) y * φ y := by
          refine integral_congr_ae ?_
          filter_upwards [H1D.derivL2CLM_coeFn hlo hlt m j hj u] with y hy
          rw [hy]
        rw [hcongr]; ring
      rw [hibp1 a c1, hibp1 b c2]; ring
  | r + 1, a, b, c1, c2, φ, hφ => by
      -- Pull one linear step `(a, b) ↦ (k • b, (-k) • a)` inside `H1D`!
      have ha1 : ∀ y ∈ symE lo hi, H1D.derivRep lo hi m (k • b) 0 y = k * H1D.derivRep lo hi m b 0 y := by
        intro y hy
        exact H1D.derivRep_smul_pt hlo m k b (r := 0) (by omega) hy
      have hb1 : ∀ y ∈ symE lo hi, H1D.derivRep lo hi m ((-k) • a) 0 y = -(k * H1D.derivRep lo hi m a 0 y) := by
        intro y hy
        have h1 := H1D.derivRep_smul_pt hlo m (-k) a (r := 0) (by omega) hy
        simpa [neg_mul] using h1
      have hstep := trigDerivPair_ibp_H1D hlo hlt hm hj k r (k • b) ((-k) • a) c1 c2 φ hφ
      have hl : (∫ y in symE lo hi,
          ((trigDerivPair k (r + 1) (H1D.derivRep lo hi m a 0 y, H1D.derivRep lo hi m b 0 y)).1 * c1 +
           (trigDerivPair k (r + 1) (H1D.derivRep lo hi m a 0 y, H1D.derivRep lo hi m b 0 y)).2 * c2) *
          iteratedDeriv j φ y) =
        ∫ y in symE lo hi,
          ((trigDerivPair k r (H1D.derivRep lo hi m (k • b) 0 y, H1D.derivRep lo hi m ((-k) • a) 0 y)).1 * c1 +
           (trigDerivPair k r (H1D.derivRep lo hi m (k • b) 0 y, H1D.derivRep lo hi m ((-k) • a) 0 y)).2 * c2) *
          iteratedDeriv j φ y :=
        setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => by
          dsimp only [trigDerivPair]; rw [ha1 y hy, hb1 y hy]
      have hr : (∫ y in symE lo hi,
          ((trigDerivPair k r
              (((H1D.derivL2CLM hlo hlt m j (k • b) : L2E lo hi) : ℝ → ℝ) y,
               ((H1D.derivL2CLM hlo hlt m j ((-k) • a) : L2E lo hi) : ℝ → ℝ) y)).1 * c1 +
           (trigDerivPair k r
              (((H1D.derivL2CLM hlo hlt m j (k • b) : L2E lo hi) : ℝ → ℝ) y,
               ((H1D.derivL2CLM hlo hlt m j ((-k) • a) : L2E lo hi) : ℝ → ℝ) y)).2 * c2) * φ y) =
        ∫ y in symE lo hi,
          ((trigDerivPair k (r + 1)
              (((H1D.derivL2CLM hlo hlt m j a : L2E lo hi) : ℝ → ℝ) y,
               ((H1D.derivL2CLM hlo hlt m j b : L2E lo hi) : ℝ → ℝ) y)).1 * c1 +
           (trigDerivPair k (r + 1)
              (((H1D.derivL2CLM hlo hlt m j a : L2E lo hi) : ℝ → ℝ) y,
               ((H1D.derivL2CLM hlo hlt m j b : L2E lo hi) : ℝ → ℝ) y)).2 * c2) * φ y := by
        refine integral_congr_ae ?_
        have hsm1 : ((H1D.derivL2CLM hlo hlt m j (k • b) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
            fun y => k * ((H1D.derivL2CLM hlo hlt m j b : L2E lo hi) : ℝ → ℝ) y := by
          rw [map_smul]; exact Lp.coeFn_smul k _
        have hsm2 : ((H1D.derivL2CLM hlo hlt m j ((-k) • a) : L2E lo hi) : ℝ → ℝ) =ᵐ[volume.restrict (symE lo hi)]
            fun y => -(k * ((H1D.derivL2CLM hlo hlt m j a : L2E lo hi) : ℝ → ℝ) y) := by
          rw [map_smul]
          filter_upwards [Lp.coeFn_smul (-k) (H1D.derivL2CLM hlo hlt m j a)] with y hy
          simpa [smul_eq_mul, neg_mul] using hy
        filter_upwards [hsm1, hsm2] with y hy1 hy2
        dsimp only [trigDerivPair]; rw [hy1, hy2]
      rw [hl, hstep, hr]

private lemma integrable_L2E_snd_mul_cont {lo hi : ℝ} (hlo : 0 < lo) {N : ℕ} (hN : 1 ≤ N)
    (g : L2E lo hi) {ψ : ℝ × ℝ → ℝ} (hψ : Continuous ψ) :
    Integrable (fun q : ℝ × ℝ => (g : ℝ → ℝ) q.2 * ψ q) (cylMeas (N : ℝ) lo hi) := by
  have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
  have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
  obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hψ.continuousOn
  have hg_int : Integrable (fun y => ‖(g : ℝ → ℝ) y‖) (volume.restrict (symE lo hi)) :=
    ((Lp.memLp g).integrable one_le_two).norm
  have hdom : Integrable (fun q : ℝ × ℝ => max Mψ 0 * ‖(g : ℝ → ℝ) q.2‖) (cylMeas (N : ℝ) lo hi) :=
    (integrable_const (1 : ℝ)).mul_prod (hg_int.const_mul (max Mψ 0)) |>.congr
      (Eventually.of_forall fun _ => by ring)
  refine hdom.mono' ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_snd |>.mul hψ.aestronglyMeasurable) ?_
  have hmeas_eq : cylMeas (N : ℝ) lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hmeas_eq]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
  rw [Real.norm_eq_abs, abs_mul, mul_comm (max Mψ 0)]
  have hψ_bd : |ψ q| ≤ max Mψ 0 := by
    have := (hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mψ 0)
    rwa [Real.norm_eq_abs] at this
  exact mul_le_mul_of_nonneg_left hψ_bd (abs_nonneg _)

private lemma cauchy_schwarz_L2_cyl {μ : Measure (ℝ × ℝ)} {D ψ : ℝ × ℝ → ℝ}
    (hD_sq : Integrable (fun q => D q ^ 2) μ) (hψ_sq : Integrable (fun q => ψ q ^ 2) μ)
    (hD_meas : AEStronglyMeasurable D μ) (hψ_meas : AEStronglyMeasurable ψ μ) :
    |∫ q, D q * ψ q ∂μ| ≤ √(∫ q, D q ^ 2 ∂μ) * √(∫ q, ψ q ^ 2 ∂μ) := by
  have hDψ : Integrable (fun q => D q * ψ q) μ :=
    (hD_sq.add hψ_sq).mono' (hD_meas.mul hψ_meas) (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (|D q| - |ψ q|), abs_mul (D q) (ψ q), sq_abs (D q), sq_abs (ψ q)])
  have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ q, ψ q ^ 2 ∂μ) + 2 * t * (∫ q, D q * ψ q ∂μ) + (∫ q, D q ^ 2 ∂μ) := by
    intro t
    have h1 : 0 ≤ ∫ q, (t * ψ q + D q) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have h12 : Integrable (fun q => t ^ 2 * ψ q ^ 2 + 2 * t * (D q * ψ q)) μ :=
      (hψ_sq.const_mul (t ^ 2)).add (hDψ.const_mul (2 * t))
    have hexp : (fun q => (t * ψ q + D q) ^ 2) = fun q => (t ^ 2 * ψ q ^ 2 + 2 * t * (D q * ψ q)) + D q ^ 2 :=
      funext fun _ => by ring
    rw [hexp, integral_add h12 hD_sq, integral_add (hψ_sq.const_mul (t ^ 2)) (hDψ.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hsq : (∫ q, D q * ψ q ∂μ) ^ 2 ≤ (∫ q, D q ^ 2 ∂μ) * (∫ q, ψ q ^ 2 ∂μ) := by
    by_cases hψ0 : ∫ q, ψ q ^ 2 ∂μ = 0
    · have h0 : ∫ q, D q * ψ q ∂μ = 0 := by
        by_contra hne
        have hlin := hdisc (-(∫ q, D q ^ 2 ∂μ + 1) / (2 * ∫ q, D q * ψ q ∂μ))
        rw [hψ0, mul_zero, zero_add] at hlin
        have hne2 : 2 * ∫ q, D q * ψ q ∂μ ≠ 0 := mul_ne_zero two_ne_zero hne
        field_simp at hlin; linarith
      rw [h0, zero_pow two_ne_zero, hψ0, mul_zero]
    · have hψ_pos : 0 < ∫ q, ψ q ^ 2 ∂μ := lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm hψ0)
      have hmul := mul_nonneg (hdisc (-(∫ q, D q * ψ q ∂μ) / (∫ q, ψ q ^ 2 ∂μ))) hψ_pos.le
      have hsimp : ((-(∫ q, D q * ψ q ∂μ) / ∫ q, ψ q ^ 2 ∂μ) ^ 2 * ∫ q, ψ q ^ 2 ∂μ +
          2 * (-(∫ q, D q * ψ q ∂μ) / ∫ q, ψ q ^ 2 ∂μ) * ∫ q, D q * ψ q ∂μ + ∫ q, D q ^ 2 ∂μ) *
          ∫ q, ψ q ^ 2 ∂μ =
          (∫ q, D q ^ 2 ∂μ) * (∫ q, ψ q ^ 2 ∂μ) - (∫ q, D q * ψ q ∂μ) ^ 2 := by field_simp; ring
      linarith
  rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-! ### 3. General `weakL2Raw` bound for `cylProj N S f` from mode bounds -/

private lemma weakL2Raw_cylProj_of_modes {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) (S : Set ℕ)
    {f : ℝ × ℝ → ℝ} (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi))
    {u₀ : H1D lo hi m} {u v : ℕ → H1D lo hi m}
    (hu0_pt : ∀ y ∈ symE lo hi, H1D.derivRep lo hi m u₀ 0 y = cylMode0 N f y)
    (huv_pt : ∀ n, 1 ≤ n → ∀ y ∈ symE lo hi,
      H1D.derivRep lo hi m (u n) 0 y = cylModeC N f n y ∧
      H1D.derivRep lo hi m (v n) 0 y = cylModeS N f n y)
    {B0 : ℕ → ℝ} (hB0_sum : Summable B0)
    (hraw_bd : ∀ n, ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi,
      ‖if n = 0 then cylMode0 N f q.2
       else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) +
            cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N)‖ ≤ B0 n)
    {i j : ℕ} {B : ℝ} (hj : j ≤ m) (hB : 0 ≤ B)
    (hmode_bd :
      (if 0 ∈ S ∧ i = 0 then (2 * π * N) * ‖H1D.derivL2CLM hlo hlt m j u₀‖ ^ 2 else 0) +
      (π * N) * (∑' n : ℕ, if n ∈ S ∧ n ≠ 0 then ((n : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) else 0) ≤ B ^ 2)
    (hmode_sum : Summable (fun n : ℕ => if n ∈ S ∧ n ≠ 0 then ((n : ℝ) / N) ^ (2 * i) *
      (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) else 0)) :
    weakL2Raw (N : ℝ) lo hi i j (cylProj N S f) ≤ ENNReal.ofReal B := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have h2πN : (0 : ℝ) ≤ 2 * π * N := by positivity
  have hπN : (0 : ℝ) < π * N := by positivity
  set μ := cylMeas (N : ℝ) lo hi
  have : IsFiniteMeasure μ := isFiniteMeasure_cylMeas hlo
  have hmeas_eq : μ = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    dsimp only [μ]; rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  let rawTerm : ℕ → ℝ × ℝ → ℝ := fun n q =>
    if n = 0 then cylMode0 N f q.2
    else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) + cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N)
  have hraw_cont : ∀ n, ContinuousOn (rawTerm n) (univ ×ˢ symE lo hi) := fun n => by
    dsimp only [rawTerm]; by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact (continuousOn_cylMode0 hf_cont).comp continuous_snd.continuousOn fun p hp => hp.2
    · simp only [hn, ↓reduceIte]
      have harg : Continuous (fun p : ℝ × ℝ => (n : ℝ) * p.1 / (N : ℝ)) := by fun_prop
      have hC_c : ContinuousOn (fun p : ℝ × ℝ => cylModeC N f n p.2) (univ ×ˢ symE lo hi) :=
        (continuousOn_cylModeC hf_cont n).comp continuous_snd.continuousOn fun p hp => hp.2
      have hS_c : ContinuousOn (fun p : ℝ × ℝ => cylModeS N f n p.2) (univ ×ˢ symE lo hi) :=
        (continuousOn_cylModeS hf_cont n).comp continuous_snd.continuousOn fun p hp => hp.2
      exact (hC_c.mul (Real.continuous_cos.comp harg).continuousOn).add
        (hS_c.mul (Real.continuous_sin.comp harg).continuousOn)
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
  have hψ_dxy_cont : Continuous (dxyRaw i j ψ) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (i + j) => ℝ × ℝ) ℝ
      (fun k => if k.1 < i then (1, 0) else (0, 1))).continuous.comp
      (hψ_test.1.continuous_iteratedFDeriv (by simp))
  let P : ℕ → ℝ × ℝ → ℝ := fun K q => ∑ n ∈ Finset.range (K + 1), if n ∈ S then rawTerm n q else 0
  have hP_tendsto : Tendsto (fun K => ∫ q, P K q * dxyRaw i j ψ q ∂μ) atTop
      (𝓝 (∫ q, cylProj N S f q * dxyRaw i j ψ q ∂μ)) := by
    obtain ⟨Md, hMd⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hψ_dxy_cont.continuousOn
    have hB_nn : ∀ n, 0 ≤ B0 n := fun n => (norm_nonneg _).trans
      (hraw_bd n (0, lo) ⟨mem_univ _, by simp [symE, abs_of_pos hlo, hlt.le]⟩)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (∑' n, B0 n) * max Md 0) ?_
      (integrable_const _) ?_ ?_
    · intro K
      have hP_cont : ContinuousOn (P K) (univ ×ˢ symE lo hi) := by
        have hcs : ∀ {s : Finset ℕ} {G : ℕ → ℝ × ℝ → ℝ}, (∀ n ∈ s, ContinuousOn (G n) (univ ×ˢ symE lo hi)) →
            ContinuousOn (fun q => ∑ n ∈ s, G n q) (univ ×ˢ symE lo hi) := by
          intro s G; induction s using Finset.cons_induction with
          | empty => intro _; simpa using continuousOn_const
          | cons a s ha ih =>
            intro hG
            have heq : (fun q => ∑ n ∈ Finset.cons a s ha, G n q) = fun q => G a q + ∑ n ∈ s, G n q :=
              funext fun q => Finset.sum_cons ha
            rw [heq]; exact (hG a (Finset.mem_cons_self a s)).add (ih fun n hn => hG n (Finset.mem_cons_of_mem hn))
        exact hcs fun n _ => by by_cases hn : n ∈ S <;> simp [hn, hraw_cont n, continuousOn_const]
      rw [hmeas_eq]
      exact ((hP_cont.mono (prod_mono (subset_univ _) subset_rfl)).mul hψ_dxy_cont.continuousOn).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    · intro K
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |P K q| ≤ ∑' n, B0 n :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun n _ => by
          by_cases hn : n ∈ S
          · simp only [hn, ↓reduceIte]; exact hraw_bd n q ⟨mem_univ _, hq.2⟩
          · simp only [hn, ↓reduceIte, abs_zero]; exact hB_nn n).trans
          (hB0_sum.sum_le_tsum _ fun n _ => hB_nn n)
      have h2 : |dxyRaw i j ψ q| ≤ max Md 0 := by
        have := (hMd q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Md 0)
        rwa [Real.norm_eq_abs] at this
      exact mul_le_mul h1 h2 (abs_nonneg _) (tsum_nonneg hB_nn)
    · rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      have hsum_q : Summable fun n : ℕ => if n ∈ S then rawTerm n q else 0 :=
        Summable.of_norm_bounded hB0_sum fun n => by
          by_cases hn : n ∈ S
          · simp only [hn, ↓reduceIte]; exact hraw_bd n q ⟨mem_univ _, hq.2⟩
          · simp only [hn, ↓reduceIte, norm_zero]; exact hB_nn n
      exact (hsum_q.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).mul_const (dxyRaw i j ψ q)
  -- Per-mode IBP identity
  obtain ⟨hdxy_eq_ψj, hψj_test⟩ := dxy_split_y i j ψ hψ_test
  have hterm_ibp : ∀ n : ℕ,
      (∫ q, rawTerm n q * dxyRaw i j ψ q ∂μ) =
      if n = 0 then
        if i = 0 then (-1 : ℝ) ^ j * ∫ q, ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) q.2 * ψ q ∂μ
        else 0
      else
        (-1 : ℝ) ^ (i + j) * ∫ q,
          ((trigDerivPair ((n : ℝ) / N) i
              (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
               ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).1 * cos ((n : ℝ) * q.1 / N) +
           (trigDerivPair ((n : ℝ) / N) i
              (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
               ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).2 * sin ((n : ℝ) * q.1 / N)) *
          ψ q ∂μ := by
    intro n
    have hraw_int : Integrable (fun q => rawTerm n q * dxyRaw i j ψ q) μ := by
      rw [hmeas_eq]
      exact (((hraw_cont n).mono (prod_mono (subset_univ _) subset_rfl)).mul hψ_dxy_cont.continuousOn).integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo)) |>.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    dsimp only [μ]; rw [cylMeas, integral_prod_symm _ hraw_int]
    by_cases hn0 : n = 0
    · subst hn0; simp only [↓reduceIte, rawTerm]
      have hx0 : ∀ y, (∫ x in Ioc (0 : ℝ) (2 * π * N), cylMode0 N f y * dxyRaw i j ψ (x, y)) =
          if i = 0 then ∫ x in Ioc (0 : ℝ) (2 * π * N), cylMode0 N f y * iteratedDeriv j (fun t => ψ (x, t)) y
          else 0 := fun y => by
        rw [← intervalIntegral.integral_of_le h2πN]
        have hrew : (fun x => cylMode0 N f y * dxyRaw i j ψ (x, y)) =
            fun x => (cylMode0 N f y * cos (((0 : ℕ) : ℝ) / N * x) + 0 * sin (((0 : ℕ) : ℝ) / N * x)) *
              dxyRaw i 0 (fun p => iteratedDeriv j (fun t => ψ (p.1, t)) p.2) (x, y) := by
          ext x; simp [hdxy_eq_ψj (x, y)]
        rw [hrew, ibp_trig_dxy_x hN i y _ hψj_test (cylMode0 N f y) 0 0]
        cases i with
        | zero => simp [trigDerivPair, ← intervalIntegral.integral_of_le h2πN]
        | succ i' => simp [trigDerivPair_zero_succ i']
      simp_rw [hx0]
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte]
        have hswap : Integrable (fun q : ℝ × ℝ => cylMode0 N f q.2 * iteratedDeriv j (fun t => ψ (q.1, t)) q.2)
            ((volume.restrict (Ioc (0 : ℝ) (2 * π * N))).prod (volume.restrict (symE lo hi))) := by
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
          have h0_c : ContinuousOn (fun p : ℝ × ℝ => cylMode0 N f p.2) (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
            (continuousOn_cylMode0 hf_cont).comp continuous_snd.continuousOn fun p hp => hp.2
          exact (h0_c.mul hψj_test.1.continuous.continuousOn).integrableOn_compact
            (isCompact_Icc.prod (isCompact_symE hlo)) |>.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
        rw [← integral_prod_symm _ hswap, integral_prod _ hswap]
        have hy0 : ∀ x, (∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j (fun t => ψ (x, t)) y) =
            (-1 : ℝ) ^ j * ∫ y in symE lo hi,
              ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) y * ψ (x, y) := fun x => by
          have hψx : IsTest1D lo hi (fun t => ψ (x, t)) := by
            obtain ⟨hcd, _, δ, hδ, hsupp⟩ := hψ_test
            exact ⟨hcd.comp (contDiff_const.prodMk contDiff_id), δ, hδ, fun y hy => hsupp (x, y) hy⟩
          have heq1 : (∫ y in symE lo hi, cylMode0 N f y * iteratedDeriv j (fun t => ψ (x, t)) y) =
              ∫ y in symE lo hi, H1D.derivRep lo hi m u₀ 0 y * iteratedDeriv j (fun t => ψ (x, t)) y :=
            setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => by rw [hu0_pt y hy]
          rw [heq1, H1D.ibp hlo hlt m u₀ j hj hψx]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [H1D.derivL2CLM_coeFn hlo hlt m j hj u₀] with y hy; rw [hy]
        simp_rw [hy0, integral_const_mul]
        congr 1
        exact (integral_prod _ (integrable_L2E_snd_mul_cont hlo hN (H1D.derivL2CLM hlo hlt m j u₀) hψ_test.1.continuous)).symm
      · simp [hi0]
    · simp only [hn0, ↓reduceIte, rawTerm]
      have hx_n : ∀ y, (∫ x in Ioc (0 : ℝ) (2 * π * N),
          (cylModeC N f n y * cos ((n : ℝ) * x / N) + cylModeS N f n y * sin ((n : ℝ) * x / N)) * dxyRaw i j ψ (x, y)) =
          (-1 : ℝ) ^ i * ∫ x in Ioc (0 : ℝ) (2 * π * N),
            ((trigDerivPair ((n : ℝ) / N) i (cylModeC N f n y, cylModeS N f n y)).1 * cos ((n : ℝ) * x / N) +
             (trigDerivPair ((n : ℝ) / N) i (cylModeC N f n y, cylModeS N f n y)).2 * sin ((n : ℝ) * x / N)) *
            iteratedDeriv j (fun t => ψ (x, t)) y := fun y => by
        rw [← intervalIntegral.integral_of_le h2πN, ← intervalIntegral.integral_of_le h2πN]
        have hrew : (fun x => (cylModeC N f n y * cos ((n : ℝ) * x / N) + cylModeS N f n y * sin ((n : ℝ) * x / N)) *
            dxyRaw i j ψ (x, y)) =
            fun x => (cylModeC N f n y * cos (((n : ℝ) / N) * x) + cylModeS N f n y * sin (((n : ℝ) / N) * x)) *
              dxyRaw i 0 (fun p => iteratedDeriv j (fun t => ψ (p.1, t)) p.2) (x, y) := by
          ext x; simp only [hdxy_eq_ψj (x, y), div_mul_eq_mul_div]
        rw [hrew, ibp_trig_dxy_x hN i y _ hψj_test (cylModeC N f n y) (cylModeS N f n y) n]
        exact congrArg (fun z => (-1 : ℝ) ^ i * z)
          (intervalIntegral.integral_congr fun x _ => by simp only [div_mul_eq_mul_div])
      simp_rw [hx_n, integral_const_mul]
      have hswap : Integrable (fun q : ℝ × ℝ =>
          ((trigDerivPair ((n : ℝ) / N) i (cylModeC N f n q.2, cylModeS N f n q.2)).1 * cos ((n : ℝ) * q.1 / N) +
           (trigDerivPair ((n : ℝ) / N) i (cylModeC N f n q.2, cylModeS N f n q.2)).2 * sin ((n : ℝ) * q.1 / N)) *
          iteratedDeriv j (fun t => ψ (q.1, t)) q.2)
          ((volume.restrict (Ioc (0 : ℝ) (2 * π * N))).prod (volume.restrict (symE lo hi))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        have htp := continuousOn_trigDerivPair ((n : ℝ) / N) i _ _
          (continuousOn_cylModeC (N := N) hf_cont n) (continuousOn_cylModeS (N := N) hf_cont n)
        have harg : Continuous (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) := by fun_prop
        have htp1 : ContinuousOn (fun q : ℝ × ℝ =>
            (trigDerivPair ((n : ℝ) / N) i (cylModeC N f n q.2, cylModeS N f n q.2)).1)
            (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
          htp.1.comp continuous_snd.continuousOn fun p hp => hp.2
        have htp2 : ContinuousOn (fun q : ℝ × ℝ =>
            (trigDerivPair ((n : ℝ) / N) i (cylModeC N f n q.2, cylModeS N f n q.2)).2)
            (Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) :=
          htp.2.comp continuous_snd.continuousOn fun p hp => hp.2
        exact (((htp1.mul (Real.continuous_cos.comp harg).continuousOn).add
          (htp2.mul (Real.continuous_sin.comp harg).continuousOn)).mul
          hψj_test.1.continuous.continuousOn).integrableOn_compact (isCompact_Icc.prod (isCompact_symE hlo)) |>.mono_set
          (prod_mono Ioc_subset_Icc_self subset_rfl)
      rw [← integral_prod_symm _ hswap, integral_prod _ hswap]
      have hy_n : ∀ x, (∫ y in symE lo hi,
          ((trigDerivPair ((n : ℝ) / N) i (cylModeC N f n y, cylModeS N f n y)).1 * cos ((n : ℝ) * x / N) +
           (trigDerivPair ((n : ℝ) / N) i (cylModeC N f n y, cylModeS N f n y)).2 * sin ((n : ℝ) * x / N)) *
          iteratedDeriv j (fun t => ψ (x, t)) y) =
          (-1 : ℝ) ^ j * ∫ y in symE lo hi,
            ((trigDerivPair ((n : ℝ) / N) i
                (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y,
                 ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y)).1 * cos ((n : ℝ) * x / N) +
             (trigDerivPair ((n : ℝ) / N) i
                (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y,
                 ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y)).2 * sin ((n : ℝ) * x / N)) *
            ψ (x, y) := fun x => by
        have hψx : IsTest1D lo hi (fun t => ψ (x, t)) := by
          obtain ⟨hcd, _, δ, hδ, hsupp⟩ := hψ_test
          exact ⟨hcd.comp (contDiff_const.prodMk contDiff_id), δ, hδ, fun y hy => hsupp (x, y) hy⟩
        have heq1 : (∫ y in symE lo hi,
            ((trigDerivPair ((n : ℝ) / N) i (cylModeC N f n y, cylModeS N f n y)).1 * cos ((n : ℝ) * x / N) +
             (trigDerivPair ((n : ℝ) / N) i (cylModeC N f n y, cylModeS N f n y)).2 * sin ((n : ℝ) * x / N)) *
            iteratedDeriv j (fun t => ψ (x, t)) y) =
            ∫ y in symE lo hi,
              ((trigDerivPair ((n : ℝ) / N) i
                  (H1D.derivRep lo hi m (u n) 0 y, H1D.derivRep lo hi m (v n) 0 y)).1 * cos ((n : ℝ) * x / N) +
               (trigDerivPair ((n : ℝ) / N) i
                  (H1D.derivRep lo hi m (u n) 0 y, H1D.derivRep lo hi m (v n) 0 y)).2 * sin ((n : ℝ) * x / N)) *
              iteratedDeriv j (fun t => ψ (x, t)) y :=
          setIntegral_congr_fun (measurableSet_symE hlo) fun y hy => by
            rw [(huv_pt n (by omega) y hy).1, (huv_pt n (by omega) y hy).2]
        rw [heq1, trigDerivPair_ibp_H1D hlo hlt hm hj ((n : ℝ) / N) i (u n) (v n) _ _ _ hψx]
      simp_rw [hy_n, integral_const_mul]
      rw [← mul_assoc, ← pow_add]
      congr 1
      have hrhs_int : Integrable (fun q : ℝ × ℝ =>
          ((trigDerivPair ((n : ℝ) / N) i
              (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
               ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).1 * cos ((n : ℝ) * q.1 / N) +
           (trigDerivPair ((n : ℝ) / N) i
              (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
               ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).2 * sin ((n : ℝ) * q.1 / N)) *
          ψ q) μ := by
        have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
        obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
          (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hψ_test.1.continuous.continuousOn
        have hu_int : Integrable (fun y => ‖((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y‖)
            (volume.restrict (symE lo hi)) := ((Lp.memLp _).integrable one_le_two).norm
        have hv_int : Integrable (fun y => ‖((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y‖)
            (volume.restrict (symE lo hi)) := ((Lp.memLp _).integrable one_le_two).norm
        set Cdom := ((n : ℝ) / N) ^ i * 2 * max Mψ 0
        have hdom : Integrable (fun q : ℝ × ℝ => Cdom *
            (‖((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2‖ +
             ‖((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2‖)) μ :=
          (integrable_const (1 : ℝ)).mul_prod ((hu_int.add hv_int).const_mul Cdom) |>.congr
            (Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring)
        have htp_m := aestronglyMeasurable_trigDerivPair ((n : ℝ) / N) i _ _
          (Lp.aestronglyMeasurable (H1D.derivL2CLM hlo hlt m j (u n)))
          (Lp.aestronglyMeasurable (H1D.derivL2CLM hlo hlt m j (v n)))
        have harg : Continuous (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) := by fun_prop
        refine hdom.mono' ((((htp_m.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
            (Real.continuous_cos.comp harg).aestronglyMeasurable).add
          ((htp_m.2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
            (Real.continuous_sin.comp harg).aestronglyMeasurable)).mul hψ_test.1.continuous.aestronglyMeasurable) ?_
        rw [hmeas_eq]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        rw [Real.norm_eq_abs, abs_mul]
        set a_q := ((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2
        set b_q := ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2
        set tp := trigDerivPair ((n : ℝ) / N) i (a_q, b_q)
        have htp_sq := trigDerivPair_norm_sq ((n : ℝ) / N) i a_q b_q
        have htp_bd : |tp.1| + |tp.2| ≤ ((n : ℝ) / N) ^ i * 2 * (|a_q| + |b_q|) := by
          set M := ((n : ℝ) / N) ^ i * (|a_q| + |b_q|)
          have hM0 : 0 ≤ M := by positivity
          have hMsq : tp.1 ^ 2 + tp.2 ^ 2 ≤ M ^ 2 := by
            have hpow : M ^ 2 = ((n : ℝ) / N) ^ (2 * i) * (|a_q| + |b_q|) ^ 2 := by
              dsimp only [M]; rw [mul_pow, ← pow_mul, mul_comm i 2]
            have hsum : a_q ^ 2 + b_q ^ 2 ≤ (|a_q| + |b_q|) ^ 2 := by
              nlinarith [sq_abs a_q, sq_abs b_q, abs_nonneg a_q, abs_nonneg b_q]
            rw [htp_sq, hpow]
            exact mul_le_mul_of_nonneg_left hsum (by positivity)
          have ha1 : |tp.1| ≤ M := by nlinarith [sq_abs tp.1, abs_nonneg tp.1, sq_nonneg tp.2]
          have ha2 : |tp.2| ≤ M := by nlinarith [sq_abs tp.2, abs_nonneg tp.2, sq_nonneg tp.1]
          dsimp only [M] at ha1 ha2; linarith
        have htrig_bd : |tp.1 * cos ((n : ℝ) * q.1 / N) + tp.2 * sin ((n : ℝ) * q.1 / N)| ≤ |tp.1| + |tp.2| := by
          calc _ ≤ |tp.1 * cos ((n : ℝ) * q.1 / N)| + |tp.2 * sin ((n : ℝ) * q.1 / N)| := abs_add_le _ _
            _ = |tp.1| * |cos ((n : ℝ) * q.1 / N)| + |tp.2| * |sin ((n : ℝ) * q.1 / N)| := by rw [abs_mul, abs_mul]
            _ ≤ |tp.1| * 1 + |tp.2| * 1 := by gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
            _ = |tp.1| + |tp.2| := by ring
        have hψ_bd : |ψ q| ≤ max Mψ 0 := by
          have := (hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mψ 0)
          rwa [Real.norm_eq_abs] at this
        calc |tp.1 * cos ((n : ℝ) * q.1 / N) + tp.2 * sin ((n : ℝ) * q.1 / N)| * |ψ q|
            ≤ (|tp.1| + |tp.2|) * max Mψ 0 := mul_le_mul htrig_bd hψ_bd (abs_nonneg _) (by positivity)
          _ ≤ (((n : ℝ) / N) ^ i * 2 * (|a_q| + |b_q|)) * max Mψ 0 :=
              mul_le_mul_of_nonneg_right htp_bd (le_max_right _ _)
          _ = Cdom * (‖a_q‖ + ‖b_q‖) := by simp [Cdom, Real.norm_eq_abs]; ring
      exact (integral_prod _ hrhs_int).symm
  -- Bound each partial sum `|∫ P K * dxyRaw i j ψ dμ| ≤ B`
  have hP_bd : ∀ K : ℕ, |∫ q, P K q * dxyRaw i j ψ q ∂μ| ≤ B := fun K => by
    let Ap := (Finset.Icc 1 K).filter (· ∈ S)
    let D : ℝ × ℝ → ℝ := fun q =>
      (if 0 ∈ S ∧ i = 0 then ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) q.2 else 0) +
      ∑ n ∈ Ap,
        ((trigDerivPair ((n : ℝ) / N) i
            (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
             ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).1 * cos ((n : ℝ) * q.1 / N) +
         (trigDerivPair ((n : ℝ) / N) i
            (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
             ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).2 * sin ((n : ℝ) * q.1 / N))
    have hfin_int : ∀ {s : Finset ℕ} {G : ℕ → ℝ × ℝ → ℝ}, (∀ n ∈ s, Integrable (G n) μ) →
        Integrable (fun q => ∑ n ∈ s, G n q) μ ∧ (∫ q, ∑ n ∈ s, G n q ∂μ) = ∑ n ∈ s, ∫ q, G n q ∂μ := by
      intro s G; induction s using Finset.cons_induction with
      | empty => intro _; exact ⟨by simp, by simp⟩
      | cons a s ha ih =>
        intro hG
        have hi_a := hG a (Finset.mem_cons_self a s)
        obtain ⟨hi_s, heq_s⟩ := ih fun n hn => hG n (Finset.mem_cons_of_mem hn)
        refine ⟨(hi_a.add hi_s).congr (Eventually.of_forall fun q => by simp only [Finset.sum_cons, Pi.add_apply]), ?_⟩
        simp only [Finset.sum_cons]; rw [integral_add hi_a hi_s, heq_s]
    have hP_int_eq : (∫ q, P K q * dxyRaw i j ψ q ∂μ) = (-1 : ℝ) ^ (i + j) * ∫ q, D q * ψ q ∂μ := by
      have hPl : (fun q => P K q * dxyRaw i j ψ q) =
          fun q => ∑ n ∈ Finset.range (K + 1), (if n ∈ S then rawTerm n q * dxyRaw i j ψ q else 0) :=
        funext fun q => by dsimp only [P]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
      have hPi : ∀ n ∈ Finset.range (K + 1), Integrable (fun q => if n ∈ S then rawTerm n q * dxyRaw i j ψ q else 0) μ :=
        fun n _ => by
          by_cases hn : n ∈ S
          · simp only [hn, ↓reduceIte]; rw [hmeas_eq]
            exact (((hraw_cont n).mono (prod_mono (subset_univ _) subset_rfl)).mul hψ_dxy_cont.continuousOn).integrableOn_compact
              (isCompact_Icc.prod (isCompact_symE hlo)) |>.mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
          · simp [hn]
      rw [hPl, (hfin_int hPi).2]
      have hrange : (∑ n ∈ Finset.range (K + 1), ∫ q, (if n ∈ S then rawTerm n q * dxyRaw i j ψ q else 0) ∂μ) =
          (∫ q, (if 0 ∈ S then rawTerm 0 q * dxyRaw i j ψ q else 0) ∂μ) +
          ∑ n ∈ Finset.Icc 1 K, ∫ q, (if n ∈ S then rawTerm n q * dxyRaw i j ψ q else 0) ∂μ := by
        rw [Finset.sum_range_succ']
        have hIcc : Finset.Icc 1 K = (Finset.range K).image (· + 1) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨n - 1, by omega, by omega⟩
          · rintro ⟨m', hm', rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h), add_comm]
      rw [hrange]
      -- Integrability of `D * ψ` pieces
      have hD0_int : Integrable (fun q => (if 0 ∈ S ∧ i = 0 then
          ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) q.2 else 0) * ψ q) μ := by
        by_cases h0 : 0 ∈ S ∧ i = 0
        · simp only [h0, and_self, ↓reduceIte]
          exact integrable_L2E_snd_mul_cont hlo hN (H1D.derivL2CLM hlo hlt m j u₀) hψ_test.1.continuous
        · simp [h0]
      have hDn_int : ∀ n ∈ Ap, Integrable (fun q =>
          ((trigDerivPair ((n : ℝ) / N) i
              (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
               ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).1 * cos ((n : ℝ) * q.1 / N) +
           (trigDerivPair ((n : ℝ) / N) i
              (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
               ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).2 * sin ((n : ℝ) * q.1 / N)) *
          ψ q) μ := fun n _ => by
        have : IsFiniteMeasure (volume.restrict (symE lo hi)) := isFiniteMeasure_symE hlo
        obtain ⟨Mψ, hMψ⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
          (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hψ_test.1.continuous.continuousOn
        have hu_int : Integrable (fun y => ‖((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y‖)
            (volume.restrict (symE lo hi)) := ((Lp.memLp _).integrable one_le_two).norm
        have hv_int : Integrable (fun y => ‖((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y‖)
            (volume.restrict (symE lo hi)) := ((Lp.memLp _).integrable one_le_two).norm
        set Cdom := ((n : ℝ) / N) ^ i * 2 * max Mψ 0
        have hdom : Integrable (fun q : ℝ × ℝ => Cdom *
            (‖((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2‖ +
             ‖((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2‖)) μ :=
          (integrable_const (1 : ℝ)).mul_prod ((hu_int.add hv_int).const_mul Cdom) |>.congr
            (Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring)
        have htp_m := aestronglyMeasurable_trigDerivPair ((n : ℝ) / N) i _ _
          (Lp.aestronglyMeasurable (H1D.derivL2CLM hlo hlt m j (u n)))
          (Lp.aestronglyMeasurable (H1D.derivL2CLM hlo hlt m j (v n)))
        have harg : Continuous (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) := by fun_prop
        refine hdom.mono' ((((htp_m.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
            (Real.continuous_cos.comp harg).aestronglyMeasurable).add
          ((htp_m.2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
            (Real.continuous_sin.comp harg).aestronglyMeasurable)).mul hψ_test.1.continuous.aestronglyMeasurable) ?_
        rw [hmeas_eq]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        rw [Real.norm_eq_abs, abs_mul]
        set a_q := ((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2
        set b_q := ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2
        set tp := trigDerivPair ((n : ℝ) / N) i (a_q, b_q)
        have htp_sq := trigDerivPair_norm_sq ((n : ℝ) / N) i a_q b_q
        set M := ((n : ℝ) / N) ^ i * (|a_q| + |b_q|)
        have hM0 : 0 ≤ M := by positivity
        have hMsq : tp.1 ^ 2 + tp.2 ^ 2 ≤ M ^ 2 := by
          have hpow : M ^ 2 = ((n : ℝ) / N) ^ (2 * i) * (|a_q| + |b_q|) ^ 2 := by
            dsimp only [M]; rw [mul_pow, ← pow_mul, mul_comm i 2]
          have hsum : a_q ^ 2 + b_q ^ 2 ≤ (|a_q| + |b_q|) ^ 2 := by
            nlinarith [sq_abs a_q, sq_abs b_q, abs_nonneg a_q, abs_nonneg b_q]
          rw [htp_sq, hpow]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
        have ha1 : |tp.1| ≤ M := by nlinarith [sq_abs tp.1, abs_nonneg tp.1, sq_nonneg tp.2]
        have ha2 : |tp.2| ≤ M := by nlinarith [sq_abs tp.2, abs_nonneg tp.2, sq_nonneg tp.1]
        have htp_bd : |tp.1| + |tp.2| ≤ ((n : ℝ) / N) ^ i * 2 * (|a_q| + |b_q|) := by
          dsimp only [M] at ha1 ha2; linarith
        have htrig_bd : |tp.1 * cos ((n : ℝ) * q.1 / N) + tp.2 * sin ((n : ℝ) * q.1 / N)| ≤ |tp.1| + |tp.2| := by
          calc _ ≤ |tp.1 * cos ((n : ℝ) * q.1 / N)| + |tp.2 * sin ((n : ℝ) * q.1 / N)| := abs_add_le _ _
            _ = |tp.1| * |cos ((n : ℝ) * q.1 / N)| + |tp.2| * |sin ((n : ℝ) * q.1 / N)| := by rw [abs_mul, abs_mul]
            _ ≤ |tp.1| * 1 + |tp.2| * 1 := by gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
            _ = |tp.1| + |tp.2| := by ring
        have hψ_bd : |ψ q| ≤ max Mψ 0 := by
          have := (hMψ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mψ 0)
          rwa [Real.norm_eq_abs] at this
        calc |tp.1 * cos ((n : ℝ) * q.1 / N) + tp.2 * sin ((n : ℝ) * q.1 / N)| * |ψ q|
            ≤ (|tp.1| + |tp.2|) * max Mψ 0 := mul_le_mul htrig_bd hψ_bd (abs_nonneg _) (by positivity)
          _ ≤ (((n : ℝ) / N) ^ i * 2 * (|a_q| + |b_q|)) * max Mψ 0 :=
              mul_le_mul_of_nonneg_right htp_bd (le_max_right _ _)
          _ = Cdom * (‖a_q‖ + ‖b_q‖) := by simp [Cdom, Real.norm_eq_abs]; ring
      obtain ⟨hDsum_int, hDsum_eq⟩ := hfin_int hDn_int
      have hD_exp : (fun q => D q * ψ q) = fun q =>
          (if 0 ∈ S ∧ i = 0 then ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) q.2 else 0) * ψ q +
          ∑ n ∈ Ap,
            ((trigDerivPair ((n : ℝ) / N) i
                (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
                 ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).1 * cos ((n : ℝ) * q.1 / N) +
             (trigDerivPair ((n : ℝ) / N) i
                (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
                 ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).2 * sin ((n : ℝ) * q.1 / N)) *
            ψ q := funext fun q => by dsimp only [D]; rw [add_mul, Finset.sum_mul]
      rw [hD_exp, integral_add hD0_int hDsum_int, hDsum_eq, mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases h0S : 0 ∈ S
        · simp only [h0S, ↓reduceIte, true_and]; rw [hterm_ibp 0]
          by_cases hi0 : i = 0
          · subst hi0; simp
          · simp [hi0]
        · simp [h0S]
      · dsimp only [Ap]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
        by_cases hnS : n ∈ S
        · simp only [hnS, ↓reduceIte]; rw [hterm_ibp n]; simp [hn0]
        · simp [hnS]
    -- `MemLp D 2 μ` and `∫ D² dμ ≤ B²` by Fubini + `integral_sq_trigSum`
    have hD_memLp : MemLp D 2 μ := by
      have h0_lp : MemLp (fun q : ℝ × ℝ => if 0 ∈ S ∧ i = 0 then
          ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) q.2 else 0) 2 μ := by
        by_cases h0 : 0 ∈ S ∧ i = 0
        · simp only [h0, and_self, ↓reduceIte]
          refine (memLp_two_iff_integrable_sq ((Lp.aestronglyMeasurable _).comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)).2 ?_
          exact ((integrable_const (1 : ℝ)).mul_prod
            (Lp.memLp (H1D.derivL2CLM hlo hlt m j u₀)).integrable_sq).congr
            (Eventually.of_forall fun _ => by simp only [one_mul, Function.comp_apply])
        · simp only [h0, ↓reduceIte]; exact MemLp.zero
      have hsum_lp : ∀ {s : Finset ℕ} {G : ℕ → ℝ × ℝ → ℝ}, (∀ n ∈ s, MemLp (G n) 2 μ) →
          MemLp (fun q => ∑ n ∈ s, G n q) 2 μ := by
        intro s G; induction s using Finset.cons_induction with
        | empty => intro _; exact MemLp.zero.ae_eq (Eventually.of_forall fun _ => by simp)
        | cons a s ha ih =>
          intro hG
          exact ((hG a (Finset.mem_cons_self a s)).add (ih fun n hn => hG n (Finset.mem_cons_of_mem hn))).ae_eq
            (Eventually.of_forall fun _ => by simp only [Finset.sum_cons, Pi.add_apply])
      refine h0_lp.add (hsum_lp fun n _ => ?_)
      have htp_m := aestronglyMeasurable_trigDerivPair ((n : ℝ) / N) i _ _
        (Lp.aestronglyMeasurable (H1D.derivL2CLM hlo hlt m j (u n)))
        (Lp.aestronglyMeasurable (H1D.derivL2CLM hlo hlt m j (v n)))
      have harg : Continuous (fun q : ℝ × ℝ => (n : ℝ) * q.1 / (N : ℝ)) := by fun_prop
      have hmeas_t : AEStronglyMeasurable (fun q : ℝ × ℝ =>
          (trigDerivPair ((n : ℝ) / N) i
              (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
               ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).1 * cos ((n : ℝ) * q.1 / N) +
          (trigDerivPair ((n : ℝ) / N) i
              (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2,
               ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2)).2 * sin ((n : ℝ) * q.1 / N)) μ :=
        ((htp_m.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
            (Real.continuous_cos.comp harg).aestronglyMeasurable).add
          ((htp_m.2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
            (Real.continuous_sin.comp harg).aestronglyMeasurable)
      have hdom_sq : Integrable (fun q : ℝ × ℝ => ((n : ℝ) / N) ^ (2 * i) * 2 *
          (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2 ^ 2 +
           ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2 ^ 2)) μ :=
        ((integrable_const (1 : ℝ)).mul_prod
          (((Lp.memLp (H1D.derivL2CLM hlo hlt m j (u n))).integrable_sq.add
            (Lp.memLp (H1D.derivL2CLM hlo hlt m j (v n))).integrable_sq).const_mul (((n : ℝ) / N) ^ (2 * i) * 2))).congr
          (Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring)
      refine (memLp_two_iff_integrable_sq hmeas_t).2 (hdom_sq.mono' (hmeas_t.pow 2) (Eventually.of_forall fun q => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      set a_q := ((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) q.2
      set b_q := ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) q.2
      set t1 := (trigDerivPair ((n : ℝ) / N) i (a_q, b_q)).1
      set t2 := (trigDerivPair ((n : ℝ) / N) i (a_q, b_q)).2
      set cc := cos ((n : ℝ) * q.1 / N)
      set ss := sin ((n : ℝ) * q.1 / N)
      have hc2 : cc ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have hs2 : ss ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hsq1 : (t1 * cc + t2 * ss) ^ 2 ≤ 2 * (t1 ^ 2 + t2 ^ 2) := by
        nlinarith [sq_nonneg (t1 * cc - t2 * ss), sq_nonneg t1, sq_nonneg t2]
      have hnorm := trigDerivPair_norm_sq ((n : ℝ) / N) i a_q b_q
      change t1 ^ 2 + t2 ^ 2 = ((n : ℝ) / N) ^ (2 * i) * (a_q ^ 2 + b_q ^ 2) at hnorm
      linarith
    have hD_sq_le : (∫ q, D q ^ 2 ∂μ) ≤ B ^ 2 := by
      dsimp only [μ]; rw [cylMeas, integral_prod_symm _ hD_memLp.integrable_sq]
      have hx_D : ∀ y : ℝ, (∫ x in Ioc (0 : ℝ) (2 * π * N), D (x, y) ^ 2) =
          (if 0 ∈ S ∧ i = 0 then (2 * π * N) * ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) y ^ 2 else 0) +
          (π * N) * ∑ n ∈ Ap, ((n : ℝ) / N) ^ (2 * i) *
            (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y ^ 2 +
             ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y ^ 2) := fun y => by
        rw [← intervalIntegral.integral_of_le h2πN]
        set c₀ := if 0 ∈ S ∧ i = 0 then ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) y else 0
        set Afn : ℕ → ℝ := fun n => (trigDerivPair ((n : ℝ) / N) i
          (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y,
           ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y)).1
        set Bfn : ℕ → ℝ := fun n => (trigDerivPair ((n : ℝ) / N) i
          (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y,
           ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y)).2
        set Sx : ℝ → ℝ := fun x => ∑ n ∈ Ap, (Afn n * cos ((n : ℝ) * x / N) + Bfn n * sin ((n : ℝ) * x / N))
        have hSx_cont : Continuous Sx := by dsimp [Sx]; fun_prop
        have hexp : ∀ x, D (x, y) ^ 2 = c₀ ^ 2 + 2 * c₀ * Sx x + Sx x ^ 2 := fun x => by
          dsimp only [D, c₀, Sx, Afn, Bfn]; ring
        simp_rw [hexp]
        rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
              ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
        have hSx_zero : ∫ x in (0 : ℝ)..(2 * π * N), Sx x = 0 := by
          dsimp only [Sx]
          have hsum_ii : ∀ {s : Finset ℕ} {G : ℕ → ℝ → ℝ},
              (∀ n ∈ s, IntervalIntegrable (G n) volume 0 (2 * π * N)) →
              IntervalIntegrable (fun x => ∑ n ∈ s, G n x) volume 0 (2 * π * N) ∧
              (∫ x in (0 : ℝ)..(2 * π * N), ∑ n ∈ s, G n x) = ∑ n ∈ s, ∫ x in (0 : ℝ)..(2 * π * N), G n x := by
            intro s G; induction s using Finset.cons_induction with
            | empty => intro _; exact ⟨by simp, by simp⟩
            | cons a s ha ih =>
              intro hG
              have hi_a := hG a (Finset.mem_cons_self a s)
              obtain ⟨hi_s, heq_s⟩ := ih fun n hn => hG n (Finset.mem_cons_of_mem hn)
              refine ⟨by simpa only [Finset.sum_cons] using hi_a.add hi_s, ?_⟩
              simp only [Finset.sum_cons]; rw [intervalIntegral.integral_add hi_a hi_s, heq_s]
          rw [(hsum_ii fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _).2]
          refine Finset.sum_eq_zero fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
          rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
                ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          have hc := PassageAux.integral_cos_int_div N hN (n : ℤ) (by omega)
          have hs := PassageAux.integral_sin_int_div N hN (n : ℤ)
          simp only [Int.cast_natCast] at hc hs
          rw [hc, hs]; ring
        have hSx_sq := PassageAux.integral_sq_trigSum N hN Ap
          (fun n hn => (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1) Afn Bfn
        rw [hSx_zero, mul_zero, add_zero, hSx_sq]
        refine congrArg₂ (· + ·) (by dsimp [c₀]; split_ifs <;> ring) ?_
        congr 1; exact Finset.sum_congr rfl fun n _ => trigDerivPair_norm_sq ((n : ℝ) / N) i _ _
      simp_rw [hx_D]
      have hfin_E : ∀ {s : Finset ℕ} {G : ℕ → ℝ → ℝ}, (∀ n ∈ s, IntegrableOn (G n) (symE lo hi) volume) →
          IntegrableOn (fun y => ∑ n ∈ s, G n y) (symE lo hi) volume ∧
          (∫ y in symE lo hi, ∑ n ∈ s, G n y) = ∑ n ∈ s, ∫ y in symE lo hi, G n y := by
        intro s G; induction s using Finset.cons_induction with
        | empty => intro _; exact ⟨by simp, by simp⟩
        | cons a s ha ih =>
          intro hG
          have hi_a := hG a (Finset.mem_cons_self a s)
          obtain ⟨hi_s, heq_s⟩ := ih fun n hn => hG n (Finset.mem_cons_of_mem hn)
          refine ⟨(hi_a.add hi_s).congr (Eventually.of_forall fun _ => by simp only [Finset.sum_cons, Pi.add_apply]), ?_⟩
          simp only [Finset.sum_cons]; rw [integral_add hi_a hi_s, heq_s]
      have hint_E0 : IntegrableOn (fun y => if 0 ∈ S ∧ i = 0 then (2 * π * N) *
          ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) y ^ 2 else 0) (symE lo hi) volume := by
        by_cases h0 : 0 ∈ S ∧ i = 0
        · simp only [h0, and_self, ↓reduceIte]; exact (Lp.memLp _).integrable_sq.const_mul _
        · simp [h0]
      obtain ⟨hEsum_int, hEsum_eq⟩ := hfin_E (s := Ap) (G := fun n y => ((n : ℝ) / N) ^ (2 * i) *
          (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y ^ 2 +
           ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y ^ 2))
        (fun n _ => (((Lp.memLp (H1D.derivL2CLM hlo hlt m j (u n))).integrable_sq.add
          (Lp.memLp (H1D.derivL2CLM hlo hlt m j (v n))).integrable_sq).const_mul _).congr
          (Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]))
      rw [integral_add hint_E0 (hEsum_int.const_mul _), integral_const_mul, hEsum_eq]
      have hL2_sq : ∀ (g : L2E lo hi), (∫ y in symE lo hi, (g : ℝ → ℝ) y ^ 2) = ‖g‖ ^ 2 := fun g => by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun y => by
          change (g : ℝ → ℝ) y ^ 2 = ⟪(g : ℝ → ℝ) y, (g : ℝ → ℝ) y⟫
          rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
      have ht0 : (∫ y in symE lo hi, if 0 ∈ S ∧ i = 0 then (2 * π * N) *
          ((H1D.derivL2CLM hlo hlt m j u₀ : L2E lo hi) : ℝ → ℝ) y ^ 2 else 0) =
          if 0 ∈ S ∧ i = 0 then (2 * π * N) * ‖H1D.derivL2CLM hlo hlt m j u₀‖ ^ 2 else 0 := by
        by_cases h0 : 0 ∈ S ∧ i = 0
        · simp only [h0, and_self, ↓reduceIte, integral_const_mul, hL2_sq]
        · simp [h0]
      have htn : (∑ n ∈ Ap, ∫ y in symE lo hi, ((n : ℝ) / N) ^ (2 * i) *
          (((H1D.derivL2CLM hlo hlt m j (u n) : L2E lo hi) : ℝ → ℝ) y ^ 2 +
           ((H1D.derivL2CLM hlo hlt m j (v n) : L2E lo hi) : ℝ → ℝ) y ^ 2)) =
          ∑ n ∈ Ap, if n ∈ S ∧ n ≠ 0 then ((n : ℝ) / N) ^ (2 * i) *
            (‖H1D.derivL2CLM hlo hlt m j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt m j (v n)‖ ^ 2) else 0 :=
        Finset.sum_congr rfl fun n hn => by
          have hn1 : 1 ≤ n := (Finset.mem_Icc.1 (Finset.mem_filter.1 hn).1).1
          have hnS : n ∈ S := (Finset.mem_filter.1 hn).2
          have hn0 : n ≠ 0 := by omega
          have hboth : n ∈ S ∧ n ≠ 0 := ⟨hnS, hn0⟩
          rw [ite_eq_left hboth, integral_const_mul,
            integral_add (Lp.memLp _).integrable_sq (Lp.memLp _).integrable_sq, hL2_sq, hL2_sq]
      rw [ht0, htn]
      have hle_ts := hmode_sum.sum_le_tsum Ap fun n _ => by split_ifs <;> positivity
      linarith [mul_le_mul_of_nonneg_left hle_ts hπN.le, hmode_bd]
    have hψ_sq : Integrable (fun q => ψ q ^ 2) μ := by
      rw [hmeas_eq]
      exact ((hψ_test.1.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
    rw [hP_int_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |∫ q, D q * ψ q ∂μ|
        ≤ √(∫ q, D q ^ 2 ∂μ) * √(∫ q, ψ q ^ 2 ∂μ) :=
          cauchy_schwarz_L2_cyl hD_memLp.integrable_sq hψ_sq hD_memLp.aestronglyMeasurable
            hψ_test.1.continuous.aestronglyMeasurable
      _ ≤ √(B ^ 2) * √1 := mul_le_mul (Real.sqrt_le_sqrt hD_sq_le) (Real.sqrt_le_sqrt hψ_L2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = B := by rw [Real.sqrt_sq hB, Real.sqrt_one, mul_one]
  exact le_of_tendsto hP_tendsto.abs (Eventually.of_forall hP_bd)

/-! ### 4. Main projection theorem: regularity, splitting, contraction, Bernstein -/

/-- Full regularity, splitting, Parseval contraction, and Bernstein bounds for the orthogonal
Fourier projection `cylProj N S f` on `HmLeRaw N lo hi m f A` (`m ≥ 2`, `0 ≤ A`). -/
theorem cylProj_properties {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi)
    {N m : ℕ} (hN : 1 ≤ N) (hm : 2 ≤ m) (S : Set ℕ)
    {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hper : PerXRaw (N : ℝ) f) (hf_cont : ContinuousOn f (univ ×ˢ symE lo hi))
    (hf_hm : HmLeRaw (N : ℝ) lo hi m f A) :
    PerXRaw (N : ℝ) (cylProj N S f) ∧
    ContinuousOn (cylProj N S f) (univ ×ˢ symE lo hi) ∧
    (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, cylProj N S f q + cylProj N Sᶜ f q = f q) ∧
    (∀ i j : ℕ, i + j ≤ m → weakL2Raw (N : ℝ) lo hi i j (cylProj N S f) ≤ ENNReal.ofReal A) ∧
    (∀ R : ℝ, 0 ≤ R → (∀ n ∈ S, (n : ℝ) / N ≤ R) →
      ∀ i j d : ℕ, i + j ≤ m → 1 ≤ i ∨ d = 0 →
        weakL2Raw (N : ℝ) lo hi (i + d) j (cylProj N S f) ≤ ENNReal.ofReal (R ^ d * A)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hπN : (0 : ℝ) < π * N := by positivity
  set c1 : ℝ := (hi - lo)⁻¹ * √(hi - lo) + √(hi - lo)
  have hc1_pos : 0 < c1 := by have : 0 < hi - lo := sub_pos.2 hlt; positivity
  obtain ⟨u₀, u, v, _, hu0_pt, huv_info, hi0_bd, hi1_bd⟩ :=
    exists_H1D_modes_of_hmLeJ hN hlo hlt hA hf_cont hf_hm
  let rawTerm : ℕ → ℝ × ℝ → ℝ := fun n q =>
    if n = 0 then cylMode0 N f q.2
    else cylModeC N f n q.2 * cos ((n : ℝ) * q.1 / N) + cylModeS N f n q.2 * sin ((n : ℝ) * q.1 / N)
  let B0 : ℕ → ℝ := fun n =>
    if n = 0 then c1 * (‖H1D.derivL2CLM hlo hlt (min m m) 0 u₀‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 1 u₀‖)
    else c1 * ((‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖) +
               (‖H1D.derivL2CLM hlo hlt (min m m) 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 1 (v n)‖))
  have hB0_sum : Summable B0 := by
    have hpart : ∀ j : ℕ, j ≤ 1 →
        Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else
          ‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖) := by
      intro j hj
      obtain ⟨hs0, hle0⟩ := hi0_bd j (by omega)
      obtain ⟨hs1, hle1⟩ := hi1_bd 1 j le_rfl (by omega) (by omega)
      have hnn : 0 ≤ (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min m m) j u₀‖ ^ 2 := by positivity
      have h0s : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * 0) *
          (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2)) := by
        simpa using hs0
      have h0b : (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * 0) *
          (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2)) ≤ A ^ 2 := by
        simpa using (show (π * N) * _ ≤ A ^ 2 by linarith)
      have h1s : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * (0 + 1)) *
          (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2)) := by
        simpa using hs1
      have h1b : (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * (0 + 1)) *
          (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2)) ≤ A ^ 2 := by
        simpa using hle1
      have hw := (weighted_l1_of_weighted_l2 hN 0 hA (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
        h0s h1s h0b h1b).1
      simpa using hw
    have htail : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else B0 n := by
      have heq : (fun n : ℕ => if n = 0 then (0 : ℝ) else B0 n) =
          fun n => c1 * ((if n = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt (min m m) 0 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 0 (v n)‖) +
            (if n = 0 then (0 : ℝ) else
            ‖H1D.derivL2CLM hlo hlt (min m m) 1 (u n)‖ + ‖H1D.derivL2CLM hlo hlt (min m m) 1 (v n)‖)) := by
        ext n; dsimp only [B0]; split_ifs <;> ring
      rw [heq]; exact ((hpart 0 (by omega)).add (hpart 1 (by omega))).mul_left c1
    have h0 : Summable fun n : ℕ => if n = 0 then B0 0 else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by
        have hn0 : n ≠ 0 := by simpa using hn
        simp [hn0]
    exact (h0.add htail).congr fun n => by by_cases hn : n = 0 <;> simp [hn]
  have hraw_bd : ∀ n, ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, ‖rawTerm n q‖ ≤ B0 n := fun n q hq => by
    rw [Real.norm_eq_abs]; dsimp only [rawTerm, B0]
    have hcL : 0 ≤ (hi - lo)⁻¹ * √(hi - lo) := by have : 0 < hi - lo := sub_pos.2 hlt; positivity
    have hsL : 0 ≤ √(hi - lo) := Real.sqrt_nonneg _
    by_cases hn : n = 0
    · subst hn; simp only [↓reduceIte]
      rw [← hu0_pt (by omega) q.2 hq.2]
      have h1 := H1D_abs_derivRep_le_L2 hlo hlt (min m m) u₀ (r := 0) (by omega) hq.2
      have ha := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 0 u₀)
      have hb := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 1 u₀)
      dsimp only [c1]; nlinarith
    · simp only [hn, ↓reduceIte]
      rw [← ((huv_info n (by omega)).2.2 (by omega) q.2 hq.2).1,
          ← ((huv_info n (by omega)).2.2 (by omega) q.2 hq.2).2]
      have h1 := H1D_abs_derivRep_le_L2 hlo hlt (min m m) (u n) (r := 0) (by omega) hq.2
      have h2 := H1D_abs_derivRep_le_L2 hlo hlt (min m m) (v n) (r := 0) (by omega) hq.2
      have htri : |H1D.derivRep lo hi (min m m) (u n) 0 q.2 * cos ((n : ℝ) * q.1 / N) +
          H1D.derivRep lo hi (min m m) (v n) 0 q.2 * sin ((n : ℝ) * q.1 / N)| ≤
          |H1D.derivRep lo hi (min m m) (u n) 0 q.2| + |H1D.derivRep lo hi (min m m) (v n) 0 q.2| := by
        calc _ ≤ |H1D.derivRep lo hi (min m m) (u n) 0 q.2 * cos ((n : ℝ) * q.1 / N)| +
              |H1D.derivRep lo hi (min m m) (v n) 0 q.2 * sin ((n : ℝ) * q.1 / N)| := abs_add_le _ _
          _ = |H1D.derivRep lo hi (min m m) (u n) 0 q.2| * |cos ((n : ℝ) * q.1 / N)| +
              |H1D.derivRep lo hi (min m m) (v n) 0 q.2| * |sin ((n : ℝ) * q.1 / N)| := by rw [abs_mul, abs_mul]
          _ ≤ |H1D.derivRep lo hi (min m m) (u n) 0 q.2| * 1 + |H1D.derivRep lo hi (min m m) (v n) 0 q.2| * 1 := by
                gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
          _ = _ := by ring
      have ha1 := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 0 (u n))
      have hb1 := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 1 (u n))
      have ha2 := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 0 (v n))
      have hb2 := norm_nonneg (H1D.derivL2CLM hlo hlt (min m m) 1 (v n))
      dsimp only [c1]; nlinarith
  have hraw_cont : ∀ n, ContinuousOn (rawTerm n) (univ ×ˢ symE lo hi) := fun n => by
    dsimp only [rawTerm]; by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]
      exact (continuousOn_cylMode0 hf_cont).comp continuous_snd.continuousOn fun p hp => hp.2
    · simp only [hn, ↓reduceIte]
      have harg : Continuous (fun p : ℝ × ℝ => (n : ℝ) * p.1 / (N : ℝ)) := by fun_prop
      have hC_c : ContinuousOn (fun p : ℝ × ℝ => cylModeC N f n p.2) (univ ×ˢ symE lo hi) :=
        (continuousOn_cylModeC hf_cont n).comp continuous_snd.continuousOn fun p hp => hp.2
      have hS_c : ContinuousOn (fun p : ℝ × ℝ => cylModeS N f n p.2) (univ ×ˢ symE lo hi) :=
        (continuousOn_cylModeS hf_cont n).comp continuous_snd.continuousOn fun p hp => hp.2
      exact (hC_c.mul (Real.continuous_cos.comp harg).continuousOn).add
        (hS_c.mul (Real.continuous_sin.comp harg).continuousOn)
  have hproj_cont : ContinuousOn (cylProj N S f) (univ ×ˢ symE lo hi) :=
    continuousOn_tsum (fun n => by
        by_cases hn : n ∈ S
        · simp only [hn, ↓reduceIte]; exact hraw_cont n
        · simp only [hn, ↓reduceIte]; exact continuousOn_const)
      hB0_sum (fun n q hq => by
        by_cases hn : n ∈ S
        · simp only [hn, ↓reduceIte]; exact hraw_bd n q hq
        · simp only [hn, ↓reduceIte, norm_zero]; exact (norm_nonneg _).trans (hraw_bd n q hq))
  refine ⟨perXRaw_cylProj N hN S f, hproj_cont, ?_, ?_, ?_⟩
  · -- Splitting `cylProj S + cylProj Sᶜ = f`
    intro q hq
    have hsum_S : Summable fun n => if n ∈ S then rawTerm n q else 0 :=
      Summable.of_norm_bounded hB0_sum fun n => by
        by_cases hn : n ∈ S
        · simp only [hn, ↓reduceIte]; exact hraw_bd n q hq
        · simp only [hn, ↓reduceIte, norm_zero]; exact (norm_nonneg _).trans (hraw_bd n q hq)
    have hsum_Sc : Summable fun n => if n ∈ Sᶜ then rawTerm n q else 0 :=
      Summable.of_norm_bounded hB0_sum fun n => by
        by_cases hn : n ∈ Sᶜ
        · simp only [hn, ↓reduceIte]; exact hraw_bd n q hq
        · simp only [hn, ↓reduceIte, norm_zero]; exact (norm_nonneg _).trans (hraw_bd n q hq)
    have hadd_eq : cylProj N S f q + cylProj N Sᶜ f q = ∑' n, rawTerm n q := by
      have hS_eq : cylProj N S f q = ∑' n, if n ∈ S then rawTerm n q else 0 :=
        tsum_congr fun n => by by_cases hn : n ∈ S <;> simp [hn, rawTerm]
      have hSc_eq : cylProj N Sᶜ f q = ∑' n, if n ∈ Sᶜ then rawTerm n q else 0 :=
        tsum_congr fun n => by by_cases hn : n ∈ Sᶜ <;> simp [hn, rawTerm]
      rw [hS_eq, hSc_eq, ← hsum_S.tsum_add hsum_Sc]
      exact tsum_congr fun n => by by_cases hn : n ∈ S <;> simp [hn]
    rw [hadd_eq]
    have hg_cont : Continuous (fun x => f (x, q.2)) :=
      hf_cont.comp_continuous (continuous_id.prodMk continuous_const) fun x => ⟨mem_univ _, hq.2⟩
    have hg_per : Function.Periodic (fun x => f (x, q.2)) (2 * π * N) := fun x => hper (x, q.2)
    have ha_sum : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else |cylModeC N f n q.2| :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]; exact (norm_nonneg _).trans (hraw_bd 0 q hq)
        · simp only [hn, ↓reduceIte]
          simpa [rawTerm, hn, Real.norm_eq_abs] using hraw_bd n (0, q.2) ⟨mem_univ _, hq.2⟩) hB0_sum
    have hb_sum : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else |cylModeS N f n q.2| :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte]; exact (norm_nonneg _).trans (hraw_bd 0 q hq)
        · simp only [hn, ↓reduceIte]
          have harg : (n : ℝ) * (π * (N : ℝ) / (2 * (n : ℝ))) / (N : ℝ) = π / 2 := by
            have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
            field_simp
          simpa [rawTerm, hn, harg, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.norm_eq_abs] using
            hraw_bd n (π * (N : ℝ) / (2 * (n : ℝ)), q.2) ⟨mem_univ _, hq.2⟩) hB0_sum
    exact (hasSum_cyl_fourier_of_summable hN hg_cont hg_per ha_sum hb_sum q.1).tsum_eq
  · -- Contraction
    intro i j hij
    cases i with
    | zero =>
      obtain ⟨hs, hle⟩ := hi0_bd j (by omega)
      have hsub : Summable (fun n : ℕ => if n ∈ S ∧ n ≠ 0 then ((n : ℝ) / N) ^ (2 * 0) *
          (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2) else 0) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
          by_cases hn0 : n = 0
          · simp [hn0]
          · exact if hnS : n ∈ S then by simp [hn0, hnS] else by simp [hn0, hnS]; positivity) hs
      refine weakL2Raw_cylProj_of_modes hlo hlt hN (by omega) S hf_cont (hu0_pt (by omega))
        (fun n hn => (huv_info n hn).2.2 (by omega)) hB0_sum hraw_bd (by omega) hA ?_ hsub
      have hts := hsub.tsum_le_tsum (fun n => by
        by_cases hn0 : n = 0
        · simp [hn0]
        · exact if hnS : n ∈ S then by simp [hn0, hnS] else by simp [hn0, hnS]; positivity) hs
      have h0_le : (if 0 ∈ S ∧ (0 : ℕ) = 0 then (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min m m) j u₀‖ ^ 2 else 0) ≤
          (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min m m) j u₀‖ ^ 2 := by
        by_cases h0S : 0 ∈ S
        · simp only [h0S, and_self, ↓reduceIte, le_rfl]
        · simp only [h0S, false_and, ↓reduceIte]; positivity
      exact (add_le_add h0_le (mul_le_mul_of_nonneg_left (by convert hts using 1) hπN.le)).trans hle
    | succ i' =>
      obtain ⟨hs, hle⟩ := hi1_bd (i' + 1) j (by omega) hij (by omega)
      have hsub : Summable (fun n : ℕ => if n ∈ S ∧ n ≠ 0 then ((n : ℝ) / N) ^ (2 * (i' + 1)) *
          (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2) else 0) :=
        Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by
          by_cases hn0 : n = 0
          · simp [hn0]
          · exact if hnS : n ∈ S then by simp [hn0, hnS] else by simp [hn0, hnS]; positivity) hs
      refine weakL2Raw_cylProj_of_modes hlo hlt hN (by omega) S hf_cont (hu0_pt (by omega))
        (fun n hn => (huv_info n hn).2.2 (by omega)) hB0_sum hraw_bd (by omega) hA ?_ hsub
      simp only [Nat.succ_ne_zero, and_false, ↓reduceIte, zero_add]
      have hts := hsub.tsum_le_tsum (fun n => by
        by_cases hn0 : n = 0
        · simp [hn0]
        · exact if hnS : n ∈ S then by simp [hn0, hnS] else by simp [hn0, hnS]; positivity) hs
      linarith [mul_le_mul_of_nonneg_left hts hπN.le]
  · -- Bernstein
    intro R hR hS_bd i j d hij hguard
    have hdom_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * i) *
        (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2)) ∧
        (π * N) * (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2)) ≤ A ^ 2 := by
      cases i with
      | zero =>
        obtain ⟨hs, hle⟩ := hi0_bd j (by omega)
        have hnn : 0 ≤ (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min m m) j u₀‖ ^ 2 := by positivity
        exact ⟨by simpa using hs, by simpa using (show (π * N) * _ ≤ A ^ 2 by linarith)⟩
      | succ i' => exact hi1_bd (i' + 1) j (by omega) hij (by omega)
    have hbern_pt : ∀ n : ℕ,
        (if n ∈ S ∧ n ≠ 0 then ((n : ℝ) / N) ^ (2 * (i + d)) *
          (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2) else 0) ≤
        R ^ (2 * d) * (if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * i) *
          (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2)) := by
      intro n; by_cases hn0 : n = 0
      · simp [hn0]
      · by_cases hnS : n ∈ S
        · have hboth : n ∈ S ∧ n ≠ 0 := ⟨hnS, hn0⟩
          rw [ite_eq_left hboth, ite_eq_right hn0]
          have hpow : ((n : ℝ) / N) ^ (2 * (i + d)) = ((n : ℝ) / N) ^ (2 * d) * ((n : ℝ) / N) ^ (2 * i) := by
            rw [mul_add, pow_add, mul_comm]
          rw [hpow, mul_assoc]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hS_bd n hnS) (2 * d)) (by positivity)
        · simp only [hnS, false_and, ↓reduceIte, hn0]; positivity
    have hbern_sum : Summable (fun n : ℕ => if n ∈ S ∧ n ≠ 0 then ((n : ℝ) / N) ^ (2 * (i + d)) *
        (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2) else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hbern_pt (hdom_sum.1.mul_left _)
    refine weakL2Raw_cylProj_of_modes hlo hlt hN (by omega) S hf_cont (hu0_pt (by omega))
      (fun n hn => (huv_info n hn).2.2 (by omega)) hB0_sum hraw_bd (by omega) (by positivity) ?_ hbern_sum
    have hts := hbern_sum.tsum_le_tsum hbern_pt (hdom_sum.1.mul_left _)
    rw [tsum_mul_left] at hts
    rcases hguard with hi1 | rfl
    · have hne0 : i + d ≠ 0 := by omega
      simp only [hne0, and_false, ↓reduceIte, zero_add]
      calc (π * N) * (∑' n : ℕ, if n ∈ S ∧ n ≠ 0 then ((n : ℝ) / N) ^ (2 * (i + d)) *
              (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2) else 0)
          ≤ (π * N) * (R ^ (2 * d) * ∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * i) *
              (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hts hπN.le
        _ = R ^ (2 * d) * ((π * N) * ∑' n : ℕ, if n = 0 then (0 : ℝ) else ((n : ℝ) / N) ^ (2 * i) *
              (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2)) := by ring
        _ ≤ R ^ (2 * d) * A ^ 2 := mul_le_mul_of_nonneg_left hdom_sum.2 (by positivity)
        _ = (R ^ d * A) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm d 2]
    · simp only [add_zero, pow_zero, one_mul]
      cases i with
      | zero =>
        obtain ⟨hs, hle⟩ := hi0_bd j (by omega)
        have hts0 := hbern_sum.tsum_le_tsum (fun n => by
          by_cases hn0 : n = 0
          · simp [hn0]
          · exact if hnS : n ∈ S then by simp [hn0, hnS] else by simp [hn0, hnS]; positivity) hs
        have h0_le : (if 0 ∈ S ∧ (0 : ℕ) = 0 then (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min m m) j u₀‖ ^ 2 else 0) ≤
            (2 * π * N) * ‖H1D.derivL2CLM hlo hlt (min m m) j u₀‖ ^ 2 := by
          by_cases h0S : 0 ∈ S
          · simp only [h0S, and_self, ↓reduceIte, le_rfl]
          · simp only [h0S, false_and, ↓reduceIte]; positivity
        have hts0' : (∑' n : ℕ, if n ∈ S ∧ n ≠ 0 then ((n : ℝ) / N) ^ (2 * 0) *
            (‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2) else 0) ≤
            ∑' n : ℕ, if n = 0 then 0 else
              ‖H1D.derivL2CLM hlo hlt (min m m) j (u n)‖ ^ 2 + ‖H1D.derivL2CLM hlo hlt (min m m) j (v n)‖ ^ 2 := by
          simpa using hts0
        exact (add_le_add h0_le (mul_le_mul_of_nonneg_left (by convert hts0' using 1) hπN.le)).trans hle
      | succ i' =>
        simp only [Nat.succ_ne_zero, and_false, ↓reduceIte, zero_add]
        have hts1 := mul_le_mul_of_nonneg_left hts hπN.le
        simp only [mul_zero, pow_zero, one_mul] at hts1
        linarith [hdom_sum.2]

end SQG.Cyl
