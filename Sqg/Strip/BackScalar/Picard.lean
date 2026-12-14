/-
Picard local existence and regularity tools for the mollified backward scalar PDE (§13.2):
1. `linear_gronwall_Icc`: linear backward Gronwall inequality on `Icc t₁ t₂`.
2. `cauchy_L2_Hk_limit`: reusable `L²`-Cauchy + uniform `H^N` (`3 ≤ N`) limit theorem yielding
   uniform `C^{N-3}` convergence, joint continuity of derivatives `0..N-3`, and `HkPlaneLe (N - 3)`
   via Fatou's lemma.
3. `mollifyVec`, `mollifyAux_HkPlaneLe`, and `mollify_coeff_package`: mollification of
   `(V_bg, W_e, F_src, uT)` at scale `ε > 0` preserving all `C^{m+1}`/`H^m`/`scalarEnergy` bounds
   with zero constant inflation, giving `C^∞` + `H^N` bounds to arbitrary order `N`, and `O(ε)` errors.
4. `picard_step_solve`: fixed-`ε` local backward nonlinear Picard solver on `[t₁, t₂]` with step
   size `δ_glob(ε)` completely independent of the high derivative order `r` and marching step `k`.

Zero `sorry`, strictly standard Lean axioms. Does NOT import `Slow` or `GraphCm`.
-/
import Sqg.Strip.BackScalar.WeightedEnergy

open Real Set Filter Topology MeasureTheory
open scoped ContDiff NNReal

noncomputable section

namespace SQG.BackScalar

/-! ### Part 1: Linear Backward Gronwall & `L²`-Cauchy + Uniform-`H^N` Limit Theorem -/

/-- Linear backward Gronwall on `Icc t₁ t₂`: if `N` is continuous nonneg on `Icc t₁ t₂`,
`N t₂ ≤ C₀`, and `∀ t ∈ Icc t₁ t₂, N t ≤ C₀ + ∫ s in t..t₂, (a * N s + b)` with `a, b ≥ 0`,
then `∀ t ∈ Icc t₁ t₂, N t ≤ (C₀ + (t₂ - t₁) * b) * exp (a * (t₂ - t₁))`. -/
theorem linear_gronwall_Icc {t₁ t₂ C₀ a b : ℝ} (ht12 : t₁ ≤ t₂)
    (hC0 : 0 ≤ C₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {N : ℝ → ℝ} (hN_cont : ContinuousOn N (Icc t₁ t₂)) (hN_nn : ∀ t ∈ Icc t₁ t₂, 0 ≤ N t)
    (hN_end : N t₂ ≤ C₀)
    (hineq : ∀ t ∈ Icc t₁ t₂, N t ≤ N t₂ + ∫ s in t..t₂, (a * N s + b)) :
    ∀ t ∈ Icc t₁ t₂, N t ≤ (C₀ + (t₂ - t₁) * b) * exp (a * (t₂ - t₁)) := by
  intro t ht
  by_contra hlt
  push Not at hlt
  set R₀ : ℝ := (C₀ + (t₂ - t₁) * b) * exp (a * (t₂ - t₁))
  set η : ℝ := (N t - R₀) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  set R : ℝ := R₀ + η
  have hR_pos : 0 < R := by
    have hR0_nn : 0 ≤ R₀ := by dsimp [R₀]; positivity
    dsimp [R]; linarith
  -- Shift to `[0, T]` where `T = t₂ - t₁` and apply `backward_riccati_bootstrap_on` with `β = 0`!
  set T : ℝ := t₂ - t₁
  have hT_nn : 0 ≤ T := sub_nonneg.mpr ht12
  let M : ℝ → ℝ := fun τ => N (τ + t₁)
  have hM_cont : ContinuousOn M (Icc 0 T) :=
    hN_cont.comp (continuousOn_id.add continuousOn_const) fun τ hτ =>
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hM_nn : ∀ τ ∈ Icc 0 T, 0 ≤ M τ := fun τ hτ =>
    hN_nn (τ + t₁) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hM_end : M T ≤ C₀ := by
    dsimp [M, T]; rwa [sub_add_cancel]
  have hM_ric : ∀ τ ∈ Icc 0 T, M τ ≤ M T + ∫ u in τ..T, (a * M u + 0 * M u ^ 2 + b) := by
    intro τ hτ
    have h1 := hineq (τ + t₁) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hshift : ∫ u in τ..T, (a * M u + 0 * M u ^ 2 + b) = ∫ s in (τ + t₁)..t₂, (a * N s + b) := by
      have hsimp : (fun u => a * M u + 0 * M u ^ 2 + b) = fun u => a * N (u + t₁) + b :=
        funext fun u => by dsimp [M]; ring
      rw [hsimp, intervalIntegral.integral_comp_add_right (fun s => a * N s + b) t₁]
      congr 1; dsimp [T]; ring
    rw [hshift]
    dsimp [M, T]; rwa [sub_add_cancel]
  have hboot : (C₀ + T * (0 * R ^ 2 + b)) * exp (∫ _u in (0 : ℝ)..T, a) < R := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm T a]
    have heq : (C₀ + T * (0 * R ^ 2 + b)) * exp (a * T) = R₀ := by dsimp [R₀, T]; ring
    rw [heq]; dsimp [R]; linarith
  have hle := backward_riccati_bootstrap_on (t0 := T) (t₁ := 0) (δT := C₀) (β := 0) (ε := b) (R := R)
    le_rfl hT_nn le_rfl hb hR_pos hM_cont hM_nn continuousOn_const (fun _ _ => ha) hM_end hM_ric hboot
  have hMt := hle (t - t₁) ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₁⟩
  dsimp [M] at hMt
  rw [sub_add_cancel] at hMt
  dsimp [R, η] at hMt
  linarith

/-- Pointwise limit of `C^k` functions with uniform `H^k` bound preserves `HkPlaneLe k`
with the EXACT same constant via Fatou's lemma! -/
lemma HkPlaneLe_of_pointwise_tendsto {k : ℕ} {M : ℝ} (_hM : 0 ≤ M)
    {f : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
    (hg_sm : ContDiff ℝ k g)
    (hf_H : ∀ n, HkPlaneLe k (f n) M)
    (htend : ∀ j ≤ k, ∀ z : ℝ × ℝ,
      Tendsto (fun n => iteratedFDeriv ℝ j (f n) z) atTop (𝓝 (iteratedFDeriv ℝ j g z))) :
    HkPlaneLe k g M := by
  refine ⟨hg_sm, fun j hj => ?_⟩
  have hcont_g : Continuous (fun z => ‖iteratedFDeriv ℝ j g z‖ ^ 2) :=
    ((hg_sm.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm).pow 2
  -- Use `lintegral_liminf_le'` on `ENNReal.ofReal (‖iteratedFDeriv ℝ j (f n) z‖ ^ 2)`!
  have hmeas_n : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (‖iteratedFDeriv ℝ j (f n) z‖ ^ 2)) volume := fun n =>
    (ENNReal.continuous_ofReal.comp ((((hf_H n).1.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm).pow 2)).aemeasurable
  have hlim_pt : ∀ z : ℝ × ℝ,
      ENNReal.ofReal (‖iteratedFDeriv ℝ j g z‖ ^ 2) =
        Filter.liminf (fun n => ENNReal.ofReal (‖iteratedFDeriv ℝ j (f n) z‖ ^ 2)) atTop := fun z =>
    (((ENNReal.continuous_ofReal.tendsto _).comp ((htend j hj z).norm.pow 2)).liminf_eq).symm
  have hfatou : ∫⁻ z, ENNReal.ofReal (‖iteratedFDeriv ℝ j g z‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
    calc ∫⁻ z, ENNReal.ofReal (‖iteratedFDeriv ℝ j g z‖ ^ 2)
        = ∫⁻ z, Filter.liminf (fun n => ENNReal.ofReal (‖iteratedFDeriv ℝ j (f n) z‖ ^ 2)) atTop := by
          simp_rw [hlim_pt]
      _ ≤ Filter.liminf (fun n => ∫⁻ z, ENNReal.ofReal (‖iteratedFDeriv ℝ j (f n) z‖ ^ 2)) atTop :=
          MeasureTheory.lintegral_liminf_le' hmeas_n
      _ ≤ ENNReal.ofReal (M ^ 2) := by
          refine Filter.liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
          have hfn := (hf_H n).2 j hj
          rw [← ofReal_integral_eq_lintegral_ofReal hfn.1 (Eventually.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hfn.2
  have hlt_top : ∫⁻ z, ‖‖iteratedFDeriv ℝ j g z‖ ^ 2‖ₑ < ⊤ := by
    have heq : (fun z => ‖‖iteratedFDeriv ℝ j g z‖ ^ 2‖ₑ) =
        fun z => ENNReal.ofReal (‖iteratedFDeriv ℝ j g z‖ ^ 2) := funext fun z => by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [heq]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hint_g : Integrable (fun z => ‖iteratedFDeriv ℝ j g z‖ ^ 2) volume :=
    ⟨hcont_g.aestronglyMeasurable, hlt_top⟩
  refine ⟨hint_g, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_g (Eventually.of_forall fun _ => sq_nonneg _)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)).mp hfatou

/-- Elementary uniform Cauchy-to-uniform-limit helper in any `CompleteSpace E`. -/
private lemma exists_tendstoUniformlyOn_of_cauchy {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {s : Set α} {f : ℕ → α → E}
    (hcauchy : ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀, ∀ x ∈ s, ‖f n x - f l x‖ ≤ ε) :
    ∃ g : α → E, TendstoUniformlyOn f g atTop s := by
  have hpt : ∀ x ∈ s, ∃ y : E, Tendsto (fun n => f n x) atTop (𝓝 y) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N₀, hN₀⟩ := hcauchy (ε / 2) (half_pos hε)
    refine ⟨N₀, fun n hn l hl => ?_⟩
    rw [dist_eq_norm]
    exact (hN₀ n hn l hl x hx).trans_lt (half_lt_self hε)
  classical
  let g : α → E := fun x => if hx : x ∈ s then (hpt x hx).choose else 0
  have hg_lim : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := fun x hx => by
    simp only [g, hx, ↓reduceDIte]; exact (hpt x hx).choose_spec
  refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hcauchy (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn x hx => ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hle : ‖f n x - g x‖ ≤ ε / 2 :=
    le_of_tendsto ((tendsto_const_nhds.sub (hg_lim x hx)).norm)
      (Filter.eventually_atTop.mpr ⟨N₀, fun l hl => hN₀ n hn l hl x hx⟩)
  exact hle.trans_lt (half_lt_self hε)

/-- Helper taking the uniform limits `G` as a free variable (avoiding `choose` unfolding in `isDefEq`):
identifies `iteratedFDeriv ℝ j (u_lim t) z = G j (t, z)` and deduces `ContDiff ℝ K (u_lim t)`! -/
private lemma contDiff_of_uniform_deriv_limits {t₁ t₂ : ℝ} {K N : ℕ} (hKN : K ≤ N)
    {u : ℕ → ℝ → ℝ × ℝ → ℝ}
    (hu_sm : ∀ n, ∀ t ∈ Icc t₁ t₂, ContDiff ℝ N (u n t))
    (G : ∀ j : Fin (K + 1), ℝ × (ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin j.1 => ℝ × ℝ) ℝ)
    (hG_unif : ∀ j : Fin (K + 1), TendstoUniformlyOn
      (fun n (a : ℝ × (ℝ × ℝ)) => iteratedFDeriv ℝ j.1 (u n a.1) a.2) (G j) atTop (Icc t₁ t₂ ×ˢ univ))
    (hG_cont : ∀ j : Fin (K + 1), ContinuousOn (G j) (Icc t₁ t₂ ×ˢ univ)) :
    let u_lim : ℝ → ℝ × ℝ → ℝ := fun t z => G ⟨0, Nat.zero_lt_succ _⟩ (t, z) Fin.elim0
    (∀ t ∈ Icc t₁ t₂, ∀ (j : ℕ) (hj : j ≤ K) (z : ℝ × ℝ),
      iteratedFDeriv ℝ j (u_lim t) z = G ⟨j, Nat.lt_succ_of_le hj⟩ (t, z)) ∧
    (∀ t ∈ Icc t₁ t₂, ContDiff ℝ K (u_lim t)) := by
  intro u_lim
  have hunif_eL : ∀ (k : ℕ) (hk : k + 1 ≤ K) (t : ℝ), t ∈ Icc t₁ t₂ →
      TendstoUniformly
        (fun n z => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ
          (iteratedFDeriv ℝ (k + 1) (u n t) z))
        (fun z => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ
          (G ⟨k + 1, Nat.lt_succ_of_le hk⟩ (t, z))) atTop := by
    intro k hk t ht
    have h1 : TendstoUniformly
        (fun n z => iteratedFDeriv ℝ (k + 1) (u n t) z)
        (fun z => G ⟨k + 1, Nat.lt_succ_of_le hk⟩ (t, z)) atTop := by
      rw [← tendstoUniformlyOn_univ]
      exact ((hG_unif ⟨k + 1, Nat.lt_succ_of_le hk⟩).comp (fun z => (t, z))).mono fun _ _ => ⟨ht, mem_univ _⟩
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ).isometry.uniformContinuous.comp_tendstoUniformly h1
  have hpt_G : ∀ (k : ℕ) (hk : k ≤ K) (t : ℝ), t ∈ Icc t₁ t₂ → ∀ z : ℝ × ℝ,
      Tendsto (fun n => iteratedFDeriv ℝ k (u n t) z) atTop (𝓝 (G ⟨k, Nat.lt_succ_of_le hk⟩ (t, z))) := by
    intro k hk t ht z
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := Metric.tendstoUniformlyOn_iff.mp (hG_unif ⟨k, Nat.lt_succ_of_le hk⟩) ε hε
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp h1
    exact ⟨N₀, fun n hn => by rw [dist_comm]; exact hN₀ n hn (t, z) ⟨ht, mem_univ z⟩⟩
  -- Key step lemma: if `iteratedFDeriv ℝ k (u_lim t) = G k (t, ·)` and `k + 1 ≤ K`, then
  -- `HasFDerivAt (iteratedFDeriv ℝ k (u_lim t)) (eL (G (k+1) (t, z))) z`!
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ K) (t : ℝ), t ∈ Icc t₁ t₂ →
      (∀ z, iteratedFDeriv ℝ k (u_lim t) z = G ⟨k, Nat.lt_succ_of_le (by omega)⟩ (t, z)) →
      ∀ z : ℝ × ℝ, HasFDerivAt (iteratedFDeriv ℝ k (u_lim t))
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ
          (G ⟨k + 1, Nat.lt_succ_of_le hk⟩ (t, z))) z := by
    intro k hk t ht hprev z
    let eL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => ℝ × ℝ) ℝ
    have hunif := hunif_eL k hk t ht
    have hfd_n : ∀ n w, HasFDerivAt (iteratedFDeriv ℝ k (u n t)) (eL (iteratedFDeriv ℝ (k + 1) (u n t) w)) w := by
      intro n w
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (u n t)) w :=
        ((hu_sm n t ht).differentiable_iteratedFDeriv (by exact_mod_cast (show k < N by omega))).differentiableAt
      have hEq : fderiv ℝ (iteratedFDeriv ℝ k (u n t)) w = eL (iteratedFDeriv ℝ (k + 1) (u n t) w) := by
        have h := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := u n t) (n := k)) w
        exact ((eL.symm_apply_eq).mp h.symm).symm
      rw [← hEq]; exact hdiff.hasFDerivAt
    have hpt : ∀ w, Tendsto (fun n => iteratedFDeriv ℝ k (u n t) w) atTop (𝓝 (iteratedFDeriv ℝ k (u_lim t) w)) := fun w => by
      rw [hprev w]; exact hpt_G k (by omega) t ht w
    exact hasFDerivAt_of_tendstoUniformly hunif hfd_n hpt z
  have hident : ∀ (j : ℕ) (hj : j ≤ K) (t : ℝ), t ∈ Icc t₁ t₂ →
      ∀ z, iteratedFDeriv ℝ j (u_lim t) z = G ⟨j, Nat.lt_succ_of_le hj⟩ (t, z) := by
    intro j
    induction j with
    | zero =>
      intro _ t _ z
      ext v; simp [u_lim, Subsingleton.elim v Fin.elim0]
    | succ j ih =>
      intro hj t ht z
      have hfd := hstep j hj t ht (ih (by omega) t ht) z
      have h := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := u_lim t) (n := j)) z
      dsimp only [Function.comp_apply] at h
      rw [h, hfd.fderiv, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ × ℝ) ℝ).symm_apply_apply]
  refine ⟨fun t ht j hj => hident j hj t ht, fun t ht => ?_⟩
  have hcont_j : ∀ j : ℕ, (j : ℕ∞) ≤ (K : ℕ∞) → Continuous (fun z => iteratedFDeriv ℝ j (u_lim t) z) := by
    intro j hj
    have hj' : j ≤ K := Nat.cast_le.mp hj
    have heq : (fun z => iteratedFDeriv ℝ j (u_lim t) z) = fun z => G ⟨j, Nat.lt_succ_of_le hj'⟩ (t, z) :=
      funext (hident j hj' t ht)
    rw [heq]
    have hmap : Continuous (fun z : ℝ × ℝ => (t, z)) := continuous_const.prodMk continuous_id
    have hc := (hG_cont ⟨j, Nat.lt_succ_of_le hj'⟩).comp_continuous hmap fun _ => ⟨ht, mem_univ _⟩
    exact hc
  have hdiff_j : ∀ j : ℕ, (j : ℕ∞) < (K : ℕ∞) → Differentiable ℝ (fun z => iteratedFDeriv ℝ j (u_lim t) z) := by
    intro j hj z
    have hj' : j + 1 ≤ K := Nat.cast_lt.mp hj
    exact (hstep j hj' t ht (hident j (by omega) t ht) z).differentiableAt
  exact (contDiff_iff_continuous_differentiable (n := (K : ℕ∞))).mpr ⟨hcont_j, hdiff_j⟩

/-- Step 2+3 helper for `cauchy_L2_Hk_limit`: from `L²`-Cauchy + uniform `H^N` (`3 ≤ N`) bound,
deduce uniform `H^{N-1}` Cauchy and uniform `C^{N-3}` Cauchy on `Icc t₁ t₂ ×ˢ univ`. -/
private lemma cauchy_L2_to_HN1_and_Cm (ϱ : GevreyBump) {t₁ t₂ M_N : ℝ} (hMN : 0 ≤ M_N)
    {N : ℕ} (hN : 3 ≤ N)
    {u : ℕ → ℝ → ℝ × ℝ → ℝ}
    (hu_H : ∀ n, ∀ t ∈ Icc t₁ t₂, HkPlaneLe N (u n t) M_N)
    (hu_cauchy : ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀, ∀ t ∈ Icc t₁ t₂,
      ∫ z, (u n t z - u l t z) ^ 2 ≤ η ^ 2) :
    (∀ n l, ∀ t ∈ Icc t₁ t₂, HkPlaneLe N (fun z => u n t z - u l t z) (2 * M_N)) ∧
    (∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀, ∀ t ∈ Icc t₁ t₂,
      ∀ j ≤ N - 1, ∫ z, ‖iteratedFDeriv ℝ j (fun w => u n t w - u l t w) z‖ ^ 2 ≤ η ^ 2) ∧
    (∀ j ≤ N - 3, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀,
      ∀ a ∈ Icc t₁ t₂ ×ˢ (univ : Set (ℝ × ℝ)),
      ‖iteratedFDeriv ℝ j (u n a.1) a.2 - iteratedFDeriv ℝ j (u l a.1) a.2‖ ≤ ε) := by
  obtain ⟨C_sob, hCsob_pos, hSob_Cm⟩ := SQG.FinishAux.sobolev2D_Cm_le ϱ
  have hdiff_H : ∀ n l, ∀ t ∈ Icc t₁ t₂, HkPlaneLe N (fun z => u n t z - u l t z) (2 * M_N) := by
    intro n l t ht
    have hsm : ContDiff ℝ N (fun z => u n t z - u l t z) := (hu_H n t ht).1.sub (hu_H l t ht).1
    refine ⟨hsm, fun j hj => ?_⟩
    have hfn := (hu_H n t ht).2 j hj
    have hfl := (hu_H l t ht).2 j hj
    have hpt : ∀ z, ‖iteratedFDeriv ℝ j (fun w => u n t w - u l t w) z‖ ^ 2 ≤
        2 * ‖iteratedFDeriv ℝ j (u n t) z‖ ^ 2 + 2 * ‖iteratedFDeriv ℝ j (u l t) z‖ ^ 2 := fun z => by
      have hsub : iteratedFDeriv ℝ j (fun w => u n t w - u l t w) z =
          iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u l t) z :=
        iteratedFDeriv_sub_apply ((hu_H n t ht).1.contDiffAt.of_le (by exact_mod_cast hj))
          ((hu_H l t ht).1.contDiffAt.of_le (by exact_mod_cast hj))
      rw [hsub]
      have htri : ‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u l t) z‖ ≤
          ‖iteratedFDeriv ℝ j (u n t) z‖ + ‖iteratedFDeriv ℝ j (u l t) z‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖iteratedFDeriv ℝ j (u n t) z‖ - ‖iteratedFDeriv ℝ j (u l t) z‖),
        norm_nonneg (iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u l t) z)]
    have hdom : Integrable (fun z => 2 * ‖iteratedFDeriv ℝ j (u n t) z‖ ^ 2 +
        2 * ‖iteratedFDeriv ℝ j (u l t) z‖ ^ 2) volume :=
      (hfn.1.const_mul 2).add (hfl.1.const_mul 2)
    have hint : Integrable (fun z => ‖iteratedFDeriv ℝ j (fun w => u n t w - u l t w) z‖ ^ 2) volume :=
      hdom.mono' (((hsm.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
    rw [integral_add (hfn.1.const_mul 2) (hfl.1.const_mul 2), integral_const_mul, integral_const_mul]
    nlinarith [hfn.2, hfl.2]
  have hHN1_cauchy : ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀, ∀ t ∈ Icc t₁ t₂,
      ∀ j ≤ N - 1, ∫ z, ‖iteratedFDeriv ℝ j (fun w => u n t w - u l t w) z‖ ^ 2 ≤ η ^ 2 := by
    intro η hη
    let C_int : ℝ := (4 : ℝ) ^ (N - 1) * ((N : ℝ) + 1)
    have hCint_pos : 0 < C_int := by dsimp [C_int]; positivity
    let B : ℝ := 2 * M_N + 1
    have hB_ge1 : 1 ≤ B := by dsimp [B]; linarith
    let δ₀ : ℝ := min 1 ((η / (√C_int * B)) ^ N)
    have hδ₀_pos : 0 < δ₀ := lt_min one_pos (pow_pos (div_pos hη (mul_pos (Real.sqrt_pos.mpr hCint_pos) (by linarith))) N)
    obtain ⟨N₀, hN₀⟩ := hu_cauchy δ₀ hδ₀_pos
    refine ⟨N₀, fun n hn l hl t ht j hj => ?_⟩
    have hH_B : HkPlaneLe N (fun w => u n t w - u l t w) B := by
      refine ⟨(hdiff_H n l t ht).1, fun r hr => ⟨((hdiff_H n l t ht).2 r hr).1,
        ((hdiff_H n l t ht).2 r hr).2.trans (pow_le_pow_left₀ (by linarith) (by dsimp [B]; linarith) 2)⟩⟩
    have hinterp := L2_sobolev_interp (N := N) (r := j) (by omega) (by omega) hδ₀_pos.le (by linarith)
      hH_B (hN₀ n hn l hl t ht)
    have hC_le : (4 : ℝ) ^ j * ((j : ℝ) + 1) ≤ C_int := by
      dsimp [C_int]
      have h1 : (4 : ℝ) ^ j ≤ (4 : ℝ) ^ (N - 1) := pow_le_pow_right₀ (by norm_num) hj
      have h2 : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (show j + 1 ≤ N + 1 by omega)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hθ_ge : (1 : ℝ) / (N : ℝ) ≤ 1 - (j : ℝ) / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show j + 1 ≤ N by omega)
      rw [le_sub_iff_add_le, ← add_div, div_le_one hNpos]; linarith
    have hδ_le1 : δ₀ ≤ 1 := min_le_left _ _
    have hδ_pow : δ₀ ^ (1 - (j : ℝ) / (N : ℝ)) ≤ δ₀ ^ ((1 : ℝ) / (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hδ₀_pos hδ_le1 hθ_ge
    have hδ_root : δ₀ ^ ((1 : ℝ) / (N : ℝ)) ≤ η / (√C_int * B) := by
      have h1 : δ₀ ≤ (η / (√C_int * B)) ^ N := min_le_right _ _
      have h2 := Real.rpow_le_rpow hδ₀_pos.le h1 (show (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) by positivity)
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsimp : ((η / (√C_int * B)) ^ N) ^ ((1 : ℝ) / (N : ℝ)) = η / (√C_int * B) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, mul_inv_cancel₀ hNne, Real.rpow_one]
      exact h2.trans_eq hsimp
    have hB_pow : B ^ ((j : ℝ) / (N : ℝ)) ≤ B := by
      have hexp : (j : ℝ) / (N : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < N))]; exact_mod_cast (show j ≤ N by omega)
      exact (Real.rpow_le_rpow_of_exponent_le hB_ge1 hexp).trans_eq (Real.rpow_one B)
    have hprod : δ₀ ^ (1 - (j : ℝ) / (N : ℝ)) * B ^ ((j : ℝ) / (N : ℝ)) ≤ η / √C_int := by
      calc δ₀ ^ (1 - (j : ℝ) / (N : ℝ)) * B ^ ((j : ℝ) / (N : ℝ))
          ≤ (η / (√C_int * B)) * B :=
            mul_le_mul (hδ_pow.trans hδ_root) hB_pow (by positivity) (by positivity)
        _ = η / √C_int := by field_simp [(by linarith : B ≠ 0), (Real.sqrt_pos.mpr hCint_pos).ne']
    calc ∫ z, ‖iteratedFDeriv ℝ j (fun w => u n t w - u l t w) z‖ ^ 2
        ≤ ((4 : ℝ) ^ j * ((j : ℝ) + 1)) * (δ₀ ^ (1 - (j : ℝ) / (N : ℝ)) * B ^ ((j : ℝ) / (N : ℝ))) ^ 2 := hinterp
      _ ≤ C_int * (η / √C_int) ^ 2 :=
          mul_le_mul hC_le (pow_le_pow_left₀ (by positivity) hprod 2) (sq_nonneg _) hCint_pos.le
      _ = η ^ 2 := by
          rw [div_pow, Real.sq_sqrt hCint_pos.le]; field_simp [hCint_pos.ne']
  have hCm_cauchy : ∀ j ≤ N - 3, ∀ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀,
      ∀ a ∈ Icc t₁ t₂ ×ˢ (univ : Set (ℝ × ℝ)),
      ‖iteratedFDeriv ℝ j (u n a.1) a.2 - iteratedFDeriv ℝ j (u l a.1) a.2‖ ≤ ε := by
    intro j hj ε hε
    obtain ⟨N₀, hN₀⟩ := hHN1_cauchy (ε / C_sob) (div_pos hε hCsob_pos)
    refine ⟨N₀, fun n hn l hl a ha => ?_⟩
    have hsm : ContDiff ℝ ((N - 3) + 2 : ℕ) (fun w => u n a.1 w - u l a.1 w) :=
      (hdiff_H n l a.1 ha.1).1.of_le (by exact_mod_cast (show (N - 3) + 2 ≤ N by omega))
    have hL2 : ∀ i ≤ (N - 3) + 2,
        Integrable (fun z => ‖iteratedFDeriv ℝ i (fun w => u n a.1 w - u l a.1 w) z‖ ^ 2) volume ∧
        ∫ z, ‖iteratedFDeriv ℝ i (fun w => u n a.1 w - u l a.1 w) z‖ ^ 2 ≤ (ε / C_sob) ^ 2 := fun i hi =>
      ⟨((hdiff_H n l a.1 ha.1).2 i (by omega)).1, hN₀ n hn l hl a.1 ha.1 i (by omega)⟩
    have hsob := hSob_Cm (N - 3) (ε / C_sob) (fun w => u n a.1 w - u l a.1 w)
      (div_pos hε hCsob_pos).le hsm hL2 j hj a.2
    have hsub : iteratedFDeriv ℝ j (fun w => u n a.1 w - u l a.1 w) a.2 =
        iteratedFDeriv ℝ j (u n a.1) a.2 - iteratedFDeriv ℝ j (u l a.1) a.2 :=
      iteratedFDeriv_sub_apply ((hu_H n a.1 ha.1).1.contDiffAt.of_le (by exact_mod_cast (show j ≤ N by omega)))
        ((hu_H l a.1 ha.1).1.contDiffAt.of_le (by exact_mod_cast (show j ≤ N by omega)))
    rw [hsub] at hsob
    exact hsob.trans_eq (mul_div_cancel₀ ε hCsob_pos.ne')
  exact ⟨hdiff_H, hHN1_cauchy, hCm_cauchy⟩

/-- Step 6 helper for `cauchy_L2_Hk_limit`: Fatou `H^{N-3}` convergence of `u n t - u_lim t`. -/
private lemma Hk_diff_conv_of_cauchy {t₁ t₂ M_N : ℝ} {N : ℕ}
    {u : ℕ → ℝ → ℝ × ℝ → ℝ} {u_lim : ℝ → ℝ × ℝ → ℝ}
    (hu_H : ∀ n, ∀ t ∈ Icc t₁ t₂, HkPlaneLe N (u n t) M_N)
    (hcd_lim : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ (N - 3 : ℕ) (u_lim t))
    (hunif_lim : ∀ j ≤ N - 3, TendstoUniformlyOn
      (fun n (a : ℝ × (ℝ × ℝ)) => iteratedFDeriv ℝ j (u n a.1) a.2)
      (fun a => iteratedFDeriv ℝ j (u_lim a.1) a.2) atTop (Icc t₁ t₂ ×ˢ univ))
    (hdiff_H : ∀ n l, ∀ t ∈ Icc t₁ t₂, HkPlaneLe N (fun z => u n t z - u l t z) (2 * M_N))
    (hHN1_cauchy : ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀, ∀ t ∈ Icc t₁ t₂,
      ∀ j ≤ N - 1, ∫ z, ‖iteratedFDeriv ℝ j (fun w => u n t w - u l t w) z‖ ^ 2 ≤ η ^ 2) :
    ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t ∈ Icc t₁ t₂, ∀ j ≤ N - 3,
      Integrable (fun z => ‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2) volume ∧
      ∫ z, ‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2 ≤ η ^ 2 := by
  intro η hη
  obtain ⟨N₀, hN₀⟩ := hHN1_cauchy η hη
  refine ⟨N₀, fun n hn t ht j hj => ?_⟩
  have hcont_d : Continuous (fun z => ‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2) :=
    (((((hu_H n t ht).1.continuous_iteratedFDeriv (by exact_mod_cast (show j ≤ N by omega))).sub
      ((hcd_lim t ht).continuous_iteratedFDeriv (by exact_mod_cast hj))).norm).pow 2)
  have hmeas_l : ∀ l, AEMeasurable (fun z => ENNReal.ofReal
      (‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u l t) z‖ ^ 2)) volume := fun l =>
    (ENNReal.continuous_ofReal.comp (((((hu_H n t ht).1.continuous_iteratedFDeriv (by exact_mod_cast (show j ≤ N by omega))).sub
      ((hu_H l t ht).1.continuous_iteratedFDeriv (by exact_mod_cast (show j ≤ N by omega)))).norm).pow 2)).aemeasurable
  have hpt_lim : ∀ z, Tendsto (fun l => iteratedFDeriv ℝ j (u l t) z) atTop (𝓝 (iteratedFDeriv ℝ j (u_lim t) z)) := fun z => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hunif_lim j hj) ε hε)
    exact ⟨K₀, fun l hl => by rw [dist_comm]; exact hK₀ l hl (t, z) ⟨ht, mem_univ z⟩⟩
  have hlim_pt : ∀ z, ENNReal.ofReal (‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2) =
      Filter.liminf (fun l => ENNReal.ofReal (‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u l t) z‖ ^ 2)) atTop := fun z =>
    (((ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_const_nhds.sub (hpt_lim z)).norm).pow 2)).liminf_eq).symm
  have hfatou : ∫⁻ z, ENNReal.ofReal (‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2) ≤
      ENNReal.ofReal (η ^ 2) := by
    calc ∫⁻ z, ENNReal.ofReal (‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2)
        = ∫⁻ z, Filter.liminf (fun l => ENNReal.ofReal (‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u l t) z‖ ^ 2)) atTop := by
          simp_rw [hlim_pt]
      _ ≤ Filter.liminf (fun l => ∫⁻ z, ENNReal.ofReal (‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u l t) z‖ ^ 2)) atTop :=
          MeasureTheory.lintegral_liminf_le' hmeas_l
      _ ≤ ENNReal.ofReal (η ^ 2) := by
          refine Filter.liminf_le_of_frequently_le' (Filter.eventually_atTop.mpr ⟨N₀, fun l hl => ?_⟩).frequently
          have heq_sub : ∀ z, ‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u l t) z‖ ^ 2 =
              ‖iteratedFDeriv ℝ j (fun w => u n t w - u l t w) z‖ ^ 2 := fun z => by
            have hs : iteratedFDeriv ℝ j (fun w => u n t w - u l t w) z =
                iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u l t) z :=
              iteratedFDeriv_sub_apply
                ((hu_H n t ht).1.contDiffAt.of_le (by exact_mod_cast (show j ≤ N by omega)))
                ((hu_H l t ht).1.contDiffAt.of_le (by exact_mod_cast (show j ≤ N by omega)))
            rw [hs]
          simp_rw [heq_sub]
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((hdiff_H n l t ht).2 j (by omega)).1 (Eventually.of_forall fun _ => sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hN₀ n hn l hl t ht j (by omega))
  have hlt_top : ∫⁻ z, ‖‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2‖ₑ < ⊤ := by
    have heq : (fun z => ‖‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2‖ₑ) =
        fun z => ENNReal.ofReal (‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2) :=
      funext fun z => Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [heq]; exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hint_d : Integrable (fun z => ‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2) volume :=
    ⟨hcont_d.aestronglyMeasurable, hlt_top⟩
  refine ⟨hint_d, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_d (Eventually.of_forall fun _ => sq_nonneg _)] at hfatou
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg η)).mp hfatou

/-- **Reusable `L²`-Cauchy + uniform `H^N` (`3 ≤ N`) limit theorem**:
given a sequence `u n` uniformly bounded in `H^N` on `Icc t₁ t₂`, jointly continuous up to order
`N - 3`, and Cauchy in `L^∞_t L²_z`, there exists `u_lim` on `Icc t₁ t₂` such that:
1. `∀ t ∈ Icc t₁ t₂, ContDiff ℝ (N - 3 : ℕ) (u_lim t)`,
2. `∀ j ≤ N - 3`, `iteratedFDeriv ℝ j (u n ·) → iteratedFDeriv ℝ j (u_lim ·)` uniformly on `Icc t₁ t₂ ×ˢ univ`,
3. `∀ j ≤ N - 3`, `iteratedFDeriv ℝ j (u_lim ·)` is jointly continuous on `Icc t₁ t₂ ×ˢ univ`,
4. `∀ t ∈ Icc t₁ t₂, HkPlaneLe (N - 3) (u_lim t) M_N`,
5. `∀ t ∈ Icc t₁ t₂, ∀ j ≤ N - 3, ∫ z, ‖D^j(u n t) z - D^j(u_lim t) z‖² → 0` uniformly in `t`! -/
theorem cauchy_L2_Hk_limit (ϱ : GevreyBump) {t₁ t₂ M_N : ℝ} (_ht12 : t₁ ≤ t₂) (hMN : 0 ≤ M_N)
    {N : ℕ} (hN : 3 ≤ N)
    {u : ℕ → ℝ → ℝ × ℝ → ℝ}
    (hu_H : ∀ n, ∀ t ∈ Icc t₁ t₂, HkPlaneLe N (u n t) M_N)
    (hu_c : ∀ n, ∀ j ≤ N - 3,
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (u n a.1) a.2) (Icc t₁ t₂ ×ˢ univ))
    (hu_cauchy : ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀, ∀ t ∈ Icc t₁ t₂,
      ∫ z, (u n t z - u l t z) ^ 2 ≤ η ^ 2) :
    ∃ u_lim : ℝ → ℝ × ℝ → ℝ,
      (∀ t ∈ Icc t₁ t₂, ContDiff ℝ (N - 3 : ℕ) (u_lim t)) ∧
      (∀ j ≤ N - 3, TendstoUniformlyOn
        (fun n (a : ℝ × (ℝ × ℝ)) => iteratedFDeriv ℝ j (u n a.1) a.2)
        (fun a => iteratedFDeriv ℝ j (u_lim a.1) a.2) atTop (Icc t₁ t₂ ×ˢ univ)) ∧
      (∀ j ≤ N - 3, ContinuousOn
        (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (u_lim a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) ∧
      (∀ t ∈ Icc t₁ t₂, HkPlaneLe (N - 3) (u_lim t) M_N) ∧
      (∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t ∈ Icc t₁ t₂, ∀ j ≤ N - 3,
        Integrable (fun z => ‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2) volume ∧
        ∫ z, ‖iteratedFDeriv ℝ j (u n t) z - iteratedFDeriv ℝ j (u_lim t) z‖ ^ 2 ≤ η ^ 2) := by
  obtain ⟨hdiff_H, hHN1_cauchy, hCm_cauchy⟩ := cauchy_L2_to_HN1_and_Cm ϱ hMN hN hu_H hu_cauchy
  have hex_G : ∀ j : Fin (N - 3 + 1),
      ∃ G : ℝ × (ℝ × ℝ) → ContinuousMultilinearMap ℝ (fun _ : Fin j.1 => ℝ × ℝ) ℝ,
        TendstoUniformlyOn
          (fun n (a : ℝ × (ℝ × ℝ)) => iteratedFDeriv ℝ j.1 (u n a.1) a.2) G atTop (Icc t₁ t₂ ×ˢ univ) :=
    fun j => exists_tendstoUniformlyOn_of_cauchy (hCm_cauchy j.1 (Nat.lt_succ_iff.mp j.2))
  obtain ⟨G, hG_unif⟩ := Classical.axiomOfChoice hex_G
  have hG_cont : ∀ j : Fin (N - 3 + 1), ContinuousOn (G j) (Icc t₁ t₂ ×ˢ univ) := fun j =>
    (hG_unif j).continuousOn (Eventually.of_forall fun n => hu_c n j.1 (Nat.lt_succ_iff.mp j.2)).frequently
  let u_lim : ℝ → ℝ × ℝ → ℝ := fun t z => G ⟨0, Nat.zero_lt_succ _⟩ (t, z) Fin.elim0
  obtain ⟨hident_eq, hcd_lim⟩ := contDiff_of_uniform_deriv_limits (by omega : N - 3 ≤ N)
    (fun n t ht => (hu_H n t ht).1) G hG_unif hG_cont
  have hunif_lim : ∀ j ≤ N - 3, TendstoUniformlyOn
      (fun n (a : ℝ × (ℝ × ℝ)) => iteratedFDeriv ℝ j (u n a.1) a.2)
      (fun a => iteratedFDeriv ℝ j (u_lim a.1) a.2) atTop (Icc t₁ t₂ ×ˢ univ) := fun j hj =>
    (hG_unif ⟨j, Nat.lt_succ_of_le hj⟩).congr_right fun a ha => (hident_eq a.1 ha.1 j hj a.2).symm
  have hcont_lim : ∀ j ≤ N - 3, ContinuousOn
      (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (u_lim a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := fun j hj =>
    (hunif_lim j hj).continuousOn (Eventually.of_forall fun n => hu_c n j hj).frequently
  have hH_lim : ∀ t ∈ Icc t₁ t₂, HkPlaneLe (N - 3) (u_lim t) M_N := fun t ht =>
    HkPlaneLe_of_pointwise_tendsto hMN (hcd_lim t ht)
      (fun n => ⟨(hu_H n t ht).1.of_le (by exact_mod_cast (show N - 3 ≤ N by omega)),
        fun j hj => (hu_H n t ht).2 j (by omega)⟩)
      (fun j hj z => by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hunif_lim j hj) ε hε)
        exact ⟨K₀, fun n hn => by rw [dist_comm]; exact hK₀ n hn (t, z) ⟨ht, mem_univ z⟩⟩)
  exact ⟨u_lim, hcd_lim, hunif_lim, hcont_lim, hH_lim,
    Hk_diff_conv_of_cauchy hu_H hcd_lim hunif_lim hdiff_H hHN1_cauchy⟩

/-! ### Part 2: Componentwise Vector Mollification & Exact-Preservation Mollification Package -/

/-- Componentwise mollification of a planar vector field `V : ℝ² → ℝ²`. -/
def mollifyVec (ϱ : GevreyBump) (ε : ℝ) (V : ℝ × ℝ → ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (SQG.FinishAux.mollifyAux ϱ ε (fun w => (V w).1) z,
   SQG.FinishAux.mollifyAux ϱ ε (fun w => (V w).2) z)

/-- Norm of `iteratedFDeriv ℝ r` of a pair `(f₁, f₂) : ℝ² → ℝ²` equals at most
`max ‖iteratedFDeriv ℝ r f₁ z‖ ‖iteratedFDeriv ℝ r f₂ z‖` (ZERO factor-of-2 inflation!). -/
lemma norm_iteratedFDeriv_prodMk_le {r : ℕ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (hf₁ : ContDiff ℝ r f₁) (hf₂ : ContDiff ℝ r f₂) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ r (fun w => (f₁ w, f₂ w)) z‖ ≤
      max ‖iteratedFDeriv ℝ r f₁ z‖ ‖iteratedFDeriv ℝ r f₂ z‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (le_max_of_le_left (norm_nonneg _)) fun v => ?_
  have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_left
    ((hf₁.prodMk hf₂).contDiffAt (x := z)) le_rfl
  have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_left
    ((hf₁.prodMk hf₂).contDiffAt (x := z)) le_rfl
  have hv1 : (iteratedFDeriv ℝ r (fun w => (f₁ w, f₂ w)) z v).1 = iteratedFDeriv ℝ r f₁ z v := by
    have := congrFun (congrArg DFunLike.coe h1) v; exact this.symm
  have hv2 : (iteratedFDeriv ℝ r (fun w => (f₁ w, f₂ w)) z v).2 = iteratedFDeriv ℝ r f₂ z v := by
    have := congrFun (congrArg DFunLike.coe h2) v; exact this.symm
  rw [Prod.norm_def, hv1, hv2, max_le_iff]
  refine ⟨(ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)),
    (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))⟩

/-- Componentwise bound for a planar vector field `V : ℝ² → ℝ²`: each coordinate has
`‖iteratedFDeriv ℝ r (V ·).i z‖ ≤ ‖iteratedFDeriv ℝ r V z‖`. -/
lemma norm_iteratedFDeriv_fst_snd_le {r : ℕ} {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ r V) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ r (fun w => (V w).1) z‖ ≤ ‖iteratedFDeriv ℝ r V z‖ ∧
    ‖iteratedFDeriv ℝ r (fun w => (V w).2) z‖ ≤ ‖iteratedFDeriv ℝ r V z‖ := by
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_fst_le v
  have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by rw [one_mul]; exact norm_snd_le v
  exact ⟨((ContinuousLinearMap.fst ℝ ℝ ℝ).norm_iteratedFDeriv_comp_left hV.contDiffAt le_rfl).trans
      ((mul_le_mul_of_nonneg_right hfst (norm_nonneg _)).trans (by rw [one_mul])),
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).norm_iteratedFDeriv_comp_left hV.contDiffAt le_rfl).trans
      ((mul_le_mul_of_nonneg_right hsnd (norm_nonneg _)).trans (by rw [one_mul]))⟩

/-- **Exact `HkPlaneLe` preservation under mollification (ZERO constant inflation!)**:
if `f` is `C^m` with uniform `C^m` bound `B` and `HkPlaneLe m f M`, then
`HkPlaneLe m (mollifyAux ϱ ε f) M`! -/
lemma mollifyAux_HkPlaneLe_of_HkPlaneLe (ϱ : GevreyBump) {ε B M : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (_hM : 0 ≤ M)
    {m : ℕ} {f : ℝ × ℝ → ℝ}
    (hf_bd : ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B)
    (hf_H : HkPlaneLe m f M) :
    HkPlaneLe m (SQG.FinishAux.mollifyAux ϱ ε f) M := by
  have hK_int := normMollKer_integrable ϱ hε
  have hK_nn := normMollKer_nonneg ϱ hε
  have hK_one := normMollKer_integral_eq_one ϱ hε
  have hf_c0 : Continuous f := hf_H.1.continuous
  have hf_bd0 : ∀ z, |f z| ≤ B := fun z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hf_bd 0 (Nat.zero_le m) z
  obtain ⟨_, _, hsm_all⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
  have hsm_inf : ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε f) := (hsm_all hε hB hf_c0 hf_bd0).1
  refine ⟨hsm_inf.of_le (by simp), fun r hr => ?_⟩
  -- For EVERY `z` and `v : Fin r → ℝ × ℝ`, `D^r (J_ε f) z v = J_ε (fun w => D^r f w v) z`!
  -- Actually even simpler: by `SQG.FinishAux.contDiff_conv_smul`, we have the exact integral formula
  -- for `iteratedFDeriv ℝ r (J_ε f) z`, OR prove pointwise norm bound directly via `v`!
  -- Let's prove `‖iteratedFDeriv ℝ r (J_ε f) z‖ ≤ ∫ y, normMollKer ϱ ε y * ‖iteratedFDeriv ℝ r f (z - y)‖`!
  have hpt_norm : ∀ z : ℝ × ℝ,
      ‖iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε f) z‖ ≤
        ∫ y : ℝ × ℝ, normMollKer ϱ ε y * ‖iteratedFDeriv ℝ r f (z - y)‖ := by
    -- Express `J_ε f = fun z => ∫ y, K(y) • f (z - y)` and use `norm_iteratedFDeriv_le` via evaluation at unit vectors `v`!
    -- Even better: for fixed `v : Fin r → ℝ × ℝ`, `w ↦ iteratedFDeriv ℝ r f w v` is a linear combination
    -- of `Dxy`? Wait: YES! Or just prove `iteratedFDeriv ℝ r (J_ε f) z v = ∫ y, K(y) * iteratedFDeriv ℝ r f (z - y) v`
    -- by induction on `r` using `Dxy`? Even easier: prove by induction on `r` that
    -- `∀ z v, iteratedFDeriv ℝ r (J_ε f) z v = ∫ y, normMollKer ϱ ε y * iteratedFDeriv ℝ r f (z - y) v`!
    have hcomm_v : ∀ (k : ℕ) (hk : k ≤ m) (z : ℝ × ℝ) (v : Fin k → ℝ × ℝ),
        iteratedFDeriv ℝ k (SQG.FinishAux.mollifyAux ϱ ε f) z v =
          ∫ y : ℝ × ℝ, normMollKer ϱ ε y * iteratedFDeriv ℝ k f (z - y) v := by
      intro k
      induction k with
      | zero =>
        intro _ z v
        simp only [iteratedFDeriv_zero_apply]
        exact mollifyAux_eq_conv_normMollKer ϱ ε f z
      | succ k ih =>
        intro hk z v
        have h1 : iteratedFDeriv ℝ (k + 1) (SQG.FinishAux.mollifyAux ϱ ε f) z v =
            fderiv ℝ (fun w => iteratedFDeriv ℝ k (SQG.FinishAux.mollifyAux ϱ ε f) w (Fin.tail v)) z (v 0) := by
          have hL := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := SQG.FinishAux.mollifyAux ϱ ε f) (n := k)) z
          dsimp only [Function.comp_apply] at hL
          have hev := congrFun (congrArg DFunLike.coe hL) v
          simp only [continuousMultilinearCurryLeftEquiv_symm_apply] at hev
          rw [hev]
          -- `fderiv (iteratedFDeriv k g) z (v 0) (Fin.tail v) = fderiv (fun w => iteratedFDeriv k g w (Fin.tail v)) z (v 0)`!
          let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ (Fin.tail v)
          have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (SQG.FinishAux.mollifyAux ϱ ε f)) z :=
            ((hsm_inf.of_le (show ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ by simp)).differentiable_iteratedFDeriv
              (by exact_mod_cast Nat.lt_succ_self k)).differentiableAt
          have hc := (ev.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
          exact (congrFun (congrArg DFunLike.coe hc) (v 0)).symm
        have h2 : ∀ w, iteratedFDeriv ℝ k (SQG.FinishAux.mollifyAux ϱ ε f) w (Fin.tail v) =
            SQG.FinishAux.mollifyAux ϱ ε (fun q => iteratedFDeriv ℝ k f q (Fin.tail v)) w := fun w => by
          rw [ih (by omega) w (Fin.tail v), mollifyAux_eq_conv_normMollKer]
        rw [h1]
        have hfun : (fun w => iteratedFDeriv ℝ k (SQG.FinishAux.mollifyAux ϱ ε f) w (Fin.tail v)) =
            SQG.FinishAux.mollifyAux ϱ ε (fun q => iteratedFDeriv ℝ k f q (Fin.tail v)) := funext h2
        rw [hfun]
        -- Differentiate `J_ε g` at `z` in direction `v 0`!
        let g : ℝ × ℝ → ℝ := fun q => iteratedFDeriv ℝ k f q (Fin.tail v)
        have hg_sm : ContDiff ℝ 1 g :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ (Fin.tail v)).contDiff.comp
            (hf_H.1.iteratedFDeriv_right (show ((1 : ℕ) : WithTop ℕ∞) + (k : ℕ) ≤ (m : ℕ) by
              rw [← Nat.cast_add]; exact_mod_cast (show 1 + k ≤ m by omega)))
        have hprod_nn : 0 ≤ ∏ i : Fin k, ‖Fin.tail v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
        have hg_bd : ∀ q, |g q| ≤ B * ∏ i : Fin k, ‖Fin.tail v i‖ := fun q => by
          rw [← Real.norm_eq_abs]
          exact (ContinuousMultilinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hf_bd k (by omega) q) hprod_nn)
        have hg'_eq : ∀ q w, fderiv ℝ g q w = iteratedFDeriv ℝ (k + 1) f q (Fin.cons w (Fin.tail v)) := fun q w => by
          let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × ℝ) ℝ (Fin.tail v)
          have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) q :=
            (hf_H.1.differentiable_iteratedFDeriv (by exact_mod_cast (show k < m by omega))).differentiableAt
          have hc := (ev.hasFDerivAt.comp q hdiff.hasFDerivAt).fderiv
          have hL := congrFun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := f) (n := k)) q
          dsimp only [Function.comp_apply] at hL
          have hev := congrFun (congrArg DFunLike.coe hL) (Fin.cons w (Fin.tail v))
          simp only [continuousMultilinearCurryLeftEquiv_symm_apply, Fin.cons_zero, Fin.tail_cons] at hev
          rw [hev]
          exact congrFun (congrArg DFunLike.coe hc) w
        have hg'_bd : ∀ q, ‖fderiv ℝ g q‖ ≤ B * ∏ i : Fin k, ‖Fin.tail v i‖ := fun q =>
          ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB hprod_nn) fun w => by
            rw [hg'_eq q w]
            have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ (k + 1) f q) (Fin.cons w (Fin.tail v))
            rw [Fin.prod_univ_succ] at hle
            simp only [Fin.cons_zero, Fin.cons_succ] at hle
            calc ‖iteratedFDeriv ℝ (k + 1) f q (Fin.cons w (Fin.tail v))‖
                ≤ ‖iteratedFDeriv ℝ (k + 1) f q‖ * (‖w‖ * ∏ i : Fin k, ‖Fin.tail v i‖) := hle
              _ ≤ B * (‖w‖ * ∏ i : Fin k, ‖Fin.tail v i‖) :=
                  mul_le_mul_of_nonneg_right (hf_bd (k + 1) hk q) (mul_nonneg (norm_nonneg w) hprod_nn)
              _ = B * (∏ i : Fin k, ‖Fin.tail v i‖) * ‖w‖ := by ring
        -- Use `Dxy_mollifyAux_commute` for `(1, 0)` and `(0, 1)` to get `fderiv (J_ε g) z (v 0) = J_ε (fun q => fderiv g q (v 0)) z`!
        have hg_bd01 : ∀ i ≤ 1, ∀ q, ‖iteratedFDeriv ℝ i g q‖ ≤ B * ∏ i : Fin k, ‖Fin.tail v i‖ := fun i hi q => by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
          · simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hg_bd q
          · simpa [norm_iteratedFDeriv_one] using hg'_bd q
        have hpx := congrFun (Dxy_mollifyAux_commute ϱ hε (mul_nonneg hB hprod_nn) 1 0 hg_sm hg_bd01) z
        have hpy := congrFun (Dxy_mollifyAux_commute ϱ hε (mul_nonneg hB hprod_nn) 0 1 hg_sm hg_bd01) z
        have hv0 : v 0 = (v 0).1 • ((1 : ℝ), (0 : ℝ)) + (v 0).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        conv_lhs => rw [hv0]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hpx_eq : fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε g) z (1, 0) =
            SQG.FinishAux.mollifyAux ϱ ε (fun q => fderiv ℝ g q (1, 0)) z := by
          simp only [Dxy, Function.iterate_zero, Function.iterate_one, id_eq] at hpx
          exact hpx
        have hpy_eq : fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε g) z (0, 1) =
            SQG.FinishAux.mollifyAux ϱ ε (fun q => fderiv ℝ g q (0, 1)) z := by
          simp only [Dxy, Function.iterate_zero, Function.iterate_one, id_eq] at hpy
          exact hpy
        rw [hpx_eq, hpy_eq, mollifyAux_eq_conv_normMollKer, mollifyAux_eq_conv_normMollKer]
        have hi1 : Integrable (fun y => normMollKer ϱ ε y * fderiv ℝ g (z - y) (1, 0)) volume :=
          (hK_int.mul_const (B * ∏ i : Fin k, ‖Fin.tail v i‖)).mono'
            (((contDiff_const.mul (SQG.FinishAux.mollKer_contDiff ϱ ε)).continuous).mul
              (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
                (hg_sm.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).comp
                (continuous_const.sub continuous_id))).aestronglyMeasurable
            (Eventually.of_forall fun y => by
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn y)]
              exact mul_le_mul_of_nonneg_left (((fderiv ℝ g (z - y)).le_opNorm (1, 0)).trans
                ((mul_le_mul_of_nonneg_right (hg'_bd _) (norm_nonneg _)).trans
                  (by simp [Prod.norm_def]))) (hK_nn y))
        have hi2 : Integrable (fun y => normMollKer ϱ ε y * fderiv ℝ g (z - y) (0, 1)) volume :=
          (hK_int.mul_const (B * ∏ i : Fin k, ‖Fin.tail v i‖)).mono'
            (((contDiff_const.mul (SQG.FinishAux.mollKer_contDiff ϱ ε)).continuous).mul
              (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
                (hg_sm.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous).comp
                (continuous_const.sub continuous_id))).aestronglyMeasurable
            (Eventually.of_forall fun y => by
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn y)]
              exact mul_le_mul_of_nonneg_left (((fderiv ℝ g (z - y)).le_opNorm (0, 1)).trans
                ((mul_le_mul_of_nonneg_right (hg'_bd _) (norm_nonneg _)).trans
                  (by simp [Prod.norm_def]))) (hK_nn y))
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have hlin : fderiv ℝ g (z - y) (v 0) = (v 0).1 * fderiv ℝ g (z - y) (1, 0) + (v 0).2 * fderiv ℝ g (z - y) (0, 1) := by
          conv_lhs => rw [hv0]
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hcons : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
        dsimp only
        rw [← hcons, ← hg'_eq (z - y) (v 0), hlin]
        simp only [Fin.cons_zero]; ring
    intro z
    have hnn : 0 ≤ ∫ y : ℝ × ℝ, normMollKer ϱ ε y * ‖iteratedFDeriv ℝ r f (z - y)‖ :=
      integral_nonneg fun y => mul_nonneg (hK_nn y) (norm_nonneg _)
    refine ContinuousMultilinearMap.opNorm_le_bound hnn fun v => ?_
    rw [hcomm_v r hr z v]
    have hprod_nn : 0 ≤ ∏ i : Fin r, ‖v i‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hdom : Integrable (fun y => normMollKer ϱ ε y * (‖iteratedFDeriv ℝ r f (z - y)‖ * ∏ i : Fin r, ‖v i‖)) volume :=
      (hK_int.mul_const (B * ∏ i : Fin r, ‖v i‖)).mono'
        (((contDiff_const.mul (SQG.FinishAux.mollKer_contDiff ϱ ε)).continuous).mul
          ((((hf_H.1.continuous_iteratedFDeriv (by exact_mod_cast hr)).norm).comp
            (continuous_const.sub continuous_id)).mul continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hK_nn y) (mul_nonneg (norm_nonneg _) hprod_nn))]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf_bd r hr _) hprod_nn) (hK_nn y))
    have hnorm_le : ‖∫ y : ℝ × ℝ, normMollKer ϱ ε y * iteratedFDeriv ℝ r f (z - y) v‖ ≤
        ∫ y : ℝ × ℝ, normMollKer ϱ ε y * (‖iteratedFDeriv ℝ r f (z - y)‖ * ∏ i : Fin r, ‖v i‖) := by
      refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ => norm_nonneg _) hdom (Eventually.of_forall fun y => ?_))
      dsimp only
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hK_nn y)]
      exact mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ v) (hK_nn y)
    refine hnorm_le.trans (le_of_eq ?_)
    have heq : (fun y => normMollKer ϱ ε y * (‖iteratedFDeriv ℝ r f (z - y)‖ * ∏ i : Fin r, ‖v i‖)) =
        fun y => (normMollKer ϱ ε y * ‖iteratedFDeriv ℝ r f (z - y)‖) * ∏ i : Fin r, ‖v i‖ :=
      funext fun y => by ring
    rw [heq, integral_mul_const]
  -- Apply `mollifyAux_L2_le` to the continuous bounded `L²` scalar function `g z := ‖iteratedFDeriv ℝ r f z‖`!
  let g : ℝ × ℝ → ℝ := fun z => ‖iteratedFDeriv ℝ r f z‖
  have hg_c : Continuous g := (hf_H.1.continuous_iteratedFDeriv (by exact_mod_cast hr)).norm
  have hg_bd : ∀ z, |g z| ≤ B := fun z => by
    dsimp [g]; rw [abs_of_nonneg (norm_nonneg _)]; exact hf_bd r hr z
  have hg_L2 : Integrable (fun z => (g z) ^ 2) volume := (hf_H.2 r hr).1
  obtain ⟨hJg_int, hJg_le⟩ := mollifyAux_L2_le ϱ hε hg_c hg_bd hg_L2
  have hpt_sq : ∀ z, ‖iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε f) z‖ ^ 2 ≤
      (SQG.FinishAux.mollifyAux ϱ ε g z) ^ 2 := fun z => by
    rw [mollifyAux_eq_conv_normMollKer]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt_norm z) 2
  have hint : Integrable (fun z => ‖iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε f) z‖ ^ 2) volume :=
    hJg_int.mono' (((hsm_inf.continuous_iteratedFDeriv (by simp)).norm).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_sq z)
  exact ⟨hint, (integral_mono hint hJg_int hpt_sq).trans (hJg_le.trans (hf_H.2 r hr).2)⟩

/-- Exact `scalarEnergy` preservation under mollification (ZERO constant inflation!):
`scalarEnergy lv F t0 m s (mollifyAux ϱ ε f) ≤ scalarEnergy lv F t0 m s f`. -/
lemma scalarEnergy_mollifyAux_le (ϱ : GevreyBump) {lv : Level} {F : ℝ → Mat2} {t0 s ε B : ℝ}
    (hε : 0 < ε) (hB : 0 ≤ B) {m : ℕ} {f : ℝ × ℝ → ℝ}
    (hf_sm : ContDiff ℝ m f) (hf_bd : ∀ i ≤ m, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B)
    (hf_L2 : ∀ i j, i + j ≤ m → Integrable (fun z => (Dxy i j f z) ^ 2) volume) :
    scalarEnergy lv F t0 m s (SQG.FinishAux.mollifyAux ϱ ε f) ≤ scalarEnergy lv F t0 m s f := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_)
  have hij : i + j ≤ m := by have := Finset.mem_range.mp hi; have := Finset.mem_range.mp hj; omega
  have hcomm := Dxy_mollifyAux_commute ϱ hε hB i j (hf_sm.of_le (by exact_mod_cast hij))
    (fun k hk z => hf_bd k (by omega) z)
  have hD_c : Continuous (Dxy i j f) :=
    (contDiff_Dxy i j 0 (hf_sm.of_le (by exact_mod_cast (show 0 + i + j ≤ m by omega)))).continuous
  have hD_bd : ∀ z, |Dxy i j f z| ≤ B := fun z =>
    (abs_Dxy_le_norm_iteratedFDeriv i j (hf_sm.of_le (by exact_mod_cast hij)) z).trans (hf_bd (i + j) hij z)
  have hL2 := (mollifyAux_L2_le ϱ hε hD_c hD_bd (hf_L2 i j hij)).2
  rw [hcomm]
  exact mul_le_mul_of_nonneg_left hL2 (by positivity)

/-- Joint continuity + uniform `C^N` bounds for `t, z ↦ mollifyAux ϱ ε (f t) z` from uniform `L^∞`
bound (WITHOUT requiring `L²` integrability — works for `V_bg` and `W_e`!). -/
lemma mollifyAux_joint_cont_and_Cm_of_Linf (ϱ : GevreyBump) {t₁ t₂ ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    (N : ℕ) {f : ℝ → ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => f a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hf_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |f s z| ≤ B) :
    ∃ B_N : ℝ, 0 ≤ B_N ∧
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε (f s))) ∧
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ N, ∀ z, ‖iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε (f s)) z‖ ≤ B_N) ∧
      (∀ r ≤ N, ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
        iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε (f a.1)) a.2) (Icc t₁ t₂ ×ˢ univ)) := by
  obtain ⟨CK, hCK_nn, hsm_bd⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
  let B_N : ℝ := ∑ r ∈ Finset.range (N + 2), CK r * (ε⁻¹ ^ r) * B
  have hBN_nn : 0 ≤ B_N := Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (hCK_nn r) (by positivity)) hB
  have hsm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε (f s)) ∧
      ∀ r ≤ N + 1, ∀ z, ‖iteratedFDeriv ℝ r (SQG.FinishAux.mollifyAux ϱ ε (f s)) z‖ ≤ B_N := by
    intro s hs
    have hmap : Continuous (fun z : ℝ × ℝ => (s, z)) := continuous_const.prodMk continuous_id
    have hc := hf_cont.comp_continuous hmap fun _ => ⟨hs, mem_univ _⟩
    obtain ⟨hcd, hbd⟩ := hsm_bd hε hB hc (hf_bd s hs)
    refine ⟨hcd, fun r hr z => (hbd r z).trans ?_⟩
    exact Finset.single_le_sum (f := fun k => CK k * (ε⁻¹ ^ k) * B)
      (fun k _ => mul_nonneg (mul_nonneg (hCK_nn k) (by positivity)) hB)
      (Finset.mem_range.mpr (by omega))
  -- Joint continuity at `r = 0` by DCT!
  have hK_int := normMollKer_integrable ϱ hε
  have hK_nn := normMollKer_nonneg ϱ hε
  have hcont0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => SQG.FinishAux.mollifyAux ϱ ε (f a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have heq : ∀ a : ℝ × (ℝ × ℝ), SQG.FinishAux.mollifyAux ϱ ε (f a.1) a.2 =
        ∫ y : ℝ × ℝ, normMollKer ϱ ε y * f a.1 (a.2 - y) := fun a =>
      mollifyAux_eq_conv_normMollKer ϱ ε (f a.1) a.2
    simp_rw [heq]
    intro a₀ ha₀
    refine tendsto_integral_filter_of_dominated_convergence (fun y => normMollKer ϱ ε y * B)
      ?_ ?_ (hK_int.mul_const B) ?_
    · refine eventually_nhdsWithin_of_forall fun a ha => ?_
      have hmap : Continuous (fun z : ℝ × ℝ => (a.1, z)) := continuous_const.prodMk continuous_id
      have hc := hf_cont.comp_continuous hmap fun _ => ⟨ha.1, mem_univ _⟩
      exact (((contDiff_const.mul (SQG.FinishAux.mollKer_contDiff ϱ ε)).continuous).mul
        (hc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun a ha => Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn y)]
      exact mul_le_mul_of_nonneg_left (hf_bd a.1 ha.1 _) (hK_nn y)
    · refine Eventually.of_forall fun y => ?_
      have hshift : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (a.1, a.2 - y)) (Icc t₁ t₂ ×ˢ univ) :=
        continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const)
      exact continuousWithinAt_const.mul ((hf_cont.comp hshift (fun a ha => ⟨ha.1, mem_univ _⟩)) a₀ ha₀)
  refine ⟨B_N, hBN_nn, fun s hs => (hsm s hs).1, fun s hs r hr z => (hsm s hs).2 r (by omega) z, fun r hr => ?_⟩
  exact continuousOn_iteratedFDeriv_Icc r hBN_nn hcont0
    (fun s hs => ((hsm s hs).1).of_le (by simp))
    (fun s hs k hk z => (hsm s hs).2 k (by omega) z)

/-- Joint continuity + uniform `C^N` bounds + exact `C^{m+1}` preservation + `O(ε)` error
for `mollifyVec ϱ ε (V s)`! -/
lemma mollifyVec_package (ϱ : GevreyBump) {t₁ t₂ ε M_V : ℝ} (hε : 0 < ε) (hMV : 0 ≤ M_V)
    {m : ℕ} {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hV_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (V s))
    (hV_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (V s) z‖ ≤ M_V) :
    let Vε : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => mollifyVec ϱ ε (V s)
    (∀ s ∈ Icc t₁ t₂, ContDiff ℝ ∞ (Vε s)) ∧
    (∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (Vε s) z‖ ≤ M_V) ∧
    (∀ N : ℕ, ∃ B_N : ℝ, 0 ≤ B_N ∧
      (∀ s ∈ Icc t₁ t₂, ∀ r ≤ N, ∀ z, ‖iteratedFDeriv ℝ r (Vε s) z‖ ≤ B_N) ∧
      (∀ r ≤ N, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (Vε a.1) a.2) (Icc t₁ t₂ ×ˢ univ))) ∧
    (∀ s ∈ Icc t₁ t₂, ∀ z, ‖Vε s z - V s z‖ ≤ ε * M_V) := by
  intro Vε
  have hV1_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (V a.1 a.2).1) (Icc t₁ t₂ ×ˢ univ) :=
    continuousOn_fst.comp hV_cont fun _ _ => mem_univ _
  have hV2_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => (V a.1 a.2).2) (Icc t₁ t₂ ×ˢ univ) :=
    continuousOn_snd.comp hV_cont fun _ _ => mem_univ _
  have hV1_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (fun w => (V s w).1) := fun s hs =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (hV_sm s hs)
  have hV2_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (m + 1 : ℕ) (fun w => (V s w).2) := fun s hs =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (hV_sm s hs)
  have hV1_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (fun w => (V s w).1) z‖ ≤ M_V :=
    fun s hs r hr z => (norm_iteratedFDeriv_fst_snd_le ((hV_sm s hs).of_le (by exact_mod_cast hr)) z).1.trans (hV_bd s hs r hr z)
  have hV2_bd : ∀ s ∈ Icc t₁ t₂, ∀ r ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ r (fun w => (V s w).2) z‖ ≤ M_V :=
    fun s hs r hr z => (norm_iteratedFDeriv_fst_snd_le ((hV_sm s hs).of_le (by exact_mod_cast hr)) z).2.trans (hV_bd s hs r hr z)
  have hV1_bd0 : ∀ s ∈ Icc t₁ t₂, ∀ z, |(V s z).1| ≤ M_V := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hV1_bd s hs 0 (Nat.zero_le _) z
  have hV2_bd0 : ∀ s ∈ Icc t₁ t₂, ∀ z, |(V s z).2| ≤ M_V := fun s hs z => by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hV2_bd s hs 0 (Nat.zero_le _) z
  obtain ⟨B1_0, _, hsm1, _, _⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε hMV 0 hV1_cont hV1_bd0
  obtain ⟨B2_0, _, hsm2, _, _⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε hMV 0 hV2_cont hV2_bd0
  refine ⟨fun s hs => (hsm1 s hs).prodMk (hsm2 s hs), ?_, ?_, ?_⟩
  · -- Exact `C^{m+1}` preservation!
    intro s hs r hr z
    have h1 := (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε (m + 1) hMV (hV1_sm s hs) (hV1_bd s hs)).2 r hr z
    have h2 := (SQG.FinishAux.mollifyAux_deriv_le_of_f ϱ hε (m + 1) hMV (hV2_sm s hs) (hV2_bd s hs)).2 r hr z
    exact (norm_iteratedFDeriv_prodMk_le ((hsm1 s hs).of_le (by simp)) ((hsm2 s hs).of_le (by simp)) z).trans
      (max_le h1 h2)
  · -- Arbitrary order `N` bounds & joint continuity!
    intro N
    obtain ⟨B1, hB1, _, hbd1, hc1⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε hMV (N + 1) hV1_cont hV1_bd0
    obtain ⟨B2, hB2, _, hbd2, hc2⟩ := mollifyAux_joint_cont_and_Cm_of_Linf ϱ hε hMV (N + 1) hV2_cont hV2_bd0
    refine ⟨max B1 B2, le_max_of_le_left hB1, fun s hs r hr z => ?_, fun r hr => ?_⟩
    · exact (norm_iteratedFDeriv_prodMk_le ((hsm1 s hs).of_le (by simp)) ((hsm2 s hs).of_le (by simp)) z).trans
        (max_le ((hbd1 s hs r (by omega) z).trans (le_max_left _ _))
          ((hbd2 s hs r (by omega) z).trans (le_max_right _ _)))
    · have hc0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Vε a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
        have hc10 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => SQG.FinishAux.mollifyAux ϱ ε (fun w => (V a.1 w).1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
          have h := hc1 0 (Nat.zero_le _)
          exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn h).congr
            fun a _ => by simp [iteratedFDeriv_zero_apply]
        have hc20 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => SQG.FinishAux.mollifyAux ϱ ε (fun w => (V a.1 w).2) a.2) (Icc t₁ t₂ ×ˢ univ) := by
          have h := hc2 0 (Nat.zero_le _)
          exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn h).congr
            fun a _ => by simp [iteratedFDeriv_zero_apply]
        exact hc10.prodMk hc20
      exact continuousOn_iteratedFDeriv_vec_Icc r (le_max_of_le_left hB1) hc0
        (fun s hs => ((hsm1 s hs).prodMk (hsm2 s hs)).of_le (by simp))
        (fun s hs k hk z => (norm_iteratedFDeriv_prodMk_le ((hsm1 s hs).of_le (by simp))
          ((hsm2 s hs).of_le (by simp)) z).trans
          (max_le ((hbd1 s hs k (by omega) z).trans (le_max_left _ _))
            ((hbd2 s hs k (by omega) z).trans (le_max_right _ _))))
  · -- `O(ε)` pointwise error `‖Vε s z - V s z‖ ≤ ε * M_V`!
    intro s hs z
    have hclose : ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ 1 f → (∀ q, ‖fderiv ℝ f q‖ ≤ M_V) →
        ∀ y : ℝ × ℝ, |y.1| ≤ ε → |y.2| ≤ ε → |f (z - y) - f z| ≤ ε * M_V := by
      intro f hf hfd y hy1 hy2
      have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hfd x) convex_univ
        (mem_univ z) (mem_univ (z - y))
      rw [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] at hlip
      have hy_le : ‖y‖ ≤ ε := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hy1 hy2
      exact hlip.trans ((mul_le_mul_of_nonneg_left hy_le hMV).trans (by rw [mul_comm]))
    have h1 := SQG.FinishAux.mollifyAux_sub_self_le ϱ hε ((hV1_sm s hs).continuous) hMV (hV1_bd0 s hs)
      (mul_nonneg hε.le hMV) (hclose _ ((hV1_sm s hs).of_le (by exact_mod_cast (by omega : 1 ≤ m + 1)))
        (fun q => by simpa [norm_iteratedFDeriv_one] using hV1_bd s hs 1 (by omega) q))
    have h2 := SQG.FinishAux.mollifyAux_sub_self_le ϱ hε ((hV2_sm s hs).continuous) hMV (hV2_bd0 s hs)
      (mul_nonneg hε.le hMV) (hclose _ ((hV2_sm s hs).of_le (by exact_mod_cast (by omega : 1 ≤ m + 1)))
        (fun q => by simpa [norm_iteratedFDeriv_one] using hV2_bd s hs 1 (by omega) q))
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le h1 h2

/-- `O(ε)` gradient error `‖fderiv ℝ (mollifyAux ϱ ε f) z - fderiv ℝ f z‖ ≤ 2 * ε * B`
for any `C²` function `f` with `‖D^i f‖ ≤ B` (`i ≤ 2`)! -/
lemma fderiv_mollifyAux_sub_self_le (ϱ : GevreyBump) {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf_bd : ∀ i ≤ 2, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B) (z : ℝ × ℝ) :
    ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε f) z - fderiv ℝ f z‖ ≤ 2 * ε * B := by
  have hpx_comm := congrFun (Dxy_mollifyAux_commute ϱ hε hB 1 0 (hf.of_le (by norm_num))
    (fun i hi q => hf_bd i (by omega) q)) z
  have hpy_comm := congrFun (Dxy_mollifyAux_commute ϱ hε hB 0 1 (hf.of_le (by norm_num))
    (fun i hi q => hf_bd i (by omega) q)) z
  have hpx_sm : ContDiff ℝ 1 (partialX f) := contDiff_partialX (n := 1) hf
  have hpy_sm : ContDiff ℝ 1 (partialY f) := contDiff_partialY (n := 1) hf
  have hpx_bd0 : ∀ q, |partialX f q| ≤ B := fun q =>
    (abs_Dxy_le_norm_iteratedFDeriv 1 0 (hf.of_le (by norm_num)) q).trans (hf_bd 1 (by omega) q)
  have hpy_bd0 : ∀ q, |partialY f q| ≤ B := fun q =>
    (abs_Dxy_le_norm_iteratedFDeriv 0 1 (hf.of_le (by norm_num)) q).trans (hf_bd 1 (by omega) q)
  have hpx_bd1 : ∀ q, ‖fderiv ℝ (partialX f) q‖ ≤ B := fun q => by
    rw [← norm_iteratedFDeriv_one]
    exact (norm_iteratedFDeriv_Dxy_le 1 0 1 hf q).trans (hf_bd 2 le_rfl q)
  have hpy_bd1 : ∀ q, ‖fderiv ℝ (partialY f) q‖ ≤ B := fun q => by
    rw [← norm_iteratedFDeriv_one]
    exact (norm_iteratedFDeriv_Dxy_le 0 1 1 hf q).trans (hf_bd 2 le_rfl q)
  have hclose : ∀ (g : ℝ × ℝ → ℝ), ContDiff ℝ 1 g → (∀ q, ‖fderiv ℝ g q‖ ≤ B) →
      ∀ y : ℝ × ℝ, |y.1| ≤ ε → |y.2| ≤ ε → |g (z - y) - g z| ≤ ε * B := by
    intro g hg hgd y hy1 hy2
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => hg.differentiable one_ne_zero x) (fun x _ => hgd x) convex_univ
      (mem_univ z) (mem_univ (z - y))
    rw [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] at hlip
    have hy_le : ‖y‖ ≤ ε := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hy1 hy2
    exact hlip.trans ((mul_le_mul_of_nonneg_left hy_le hB).trans (by rw [mul_comm]))
  have hx : |partialX (SQG.FinishAux.mollifyAux ϱ ε f) z - partialX f z| ≤ ε * B := by
    have h := SQG.FinishAux.mollifyAux_sub_self_le ϱ hε hpx_sm.continuous hB hpx_bd0
      (mul_nonneg hε.le hB) (hclose _ hpx_sm hpx_bd1)
    simp only [Dxy, Function.iterate_zero, Function.iterate_one, id_eq] at hpx_comm
    rw [hpx_comm]; exact h
  have hy : |partialY (SQG.FinishAux.mollifyAux ϱ ε f) z - partialY f z| ≤ ε * B := by
    have h := SQG.FinishAux.mollifyAux_sub_self_le ϱ hε hpy_sm.continuous hB hpy_bd0
      (mul_nonneg hε.le hB) (hclose _ hpy_sm hpy_bd1)
    simp only [Dxy, Function.iterate_zero, Function.iterate_one, id_eq] at hpy_comm
    rw [hpy_comm]; exact h
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul, Real.norm_eq_abs]
  change |w.1 * (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε f) z (1, 0) - fderiv ℝ f z (1, 0)) +
      w.2 * (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε f) z (0, 1) - fderiv ℝ f z (0, 1))| ≤ _
  have hw1 : |w.1| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le w
  have hw2 : |w.2| ≤ ‖w‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le w
  calc |w.1 * (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε f) z (1, 0) - fderiv ℝ f z (1, 0)) +
        w.2 * (fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε f) z (0, 1) - fderiv ℝ f z (0, 1))|
      ≤ |w.1| * |partialX (SQG.FinishAux.mollifyAux ϱ ε f) z - partialX f z| +
        |w.2| * |partialY (SQG.FinishAux.mollifyAux ϱ ε f) z - partialY f z| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; rfl)
    _ ≤ ‖w‖ * (ε * B) + ‖w‖ * (ε * B) := add_le_add
        (mul_le_mul hw1 hx (abs_nonneg _) (norm_nonneg w))
        (mul_le_mul hw2 hy (abs_nonneg _) (norm_nonneg w))
    _ = 2 * ε * B * ‖w‖ := by ring

/-! ### Part 3: Local Backward Picard Solver (`picard_step_solve`) -/

/-- Time clamping onto `[t₁, t₂]` (continuous on `ℝ`, identity on `Icc t₁ t₂`). -/
def clampIcc (t₁ t₂ t : ℝ) : ℝ := max t₁ (min t₂ t)

lemma clampIcc_mem {t₁ t₂ : ℝ} (ht12 : t₁ ≤ t₂) (t : ℝ) : clampIcc t₁ t₂ t ∈ Icc t₁ t₂ :=
  ⟨le_max_left _ _, max_le ht12 (min_le_left _ _)⟩

lemma clampIcc_eq_self {t₁ t₂ t : ℝ} (ht : t ∈ Icc t₁ t₂) : clampIcc t₁ t₂ t = t := by
  dsimp [clampIcc]; rw [min_eq_right ht.2, max_eq_right ht.1]

lemma continuous_clampIcc (t₁ t₂ : ℝ) : Continuous (clampIcc t₁ t₂) :=
  continuous_const.max (continuous_const.min continuous_id)

/-- Linearity of `Kd ϱ d` under subtraction for bounded `C¹` functions. -/
lemma Kd_sub (ϱ : GevreyBump) {d Bf Bg : ℝ} (hd : 0 < d) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf_bd : ∀ z, |f z| ≤ Bf ∧ ‖fderiv ℝ f z‖ ≤ Bf)
    (hg_bd : ∀ z, |g z| ≤ Bg ∧ ‖fderiv ℝ g z‖ ≤ Bg) (z : ℝ × ℝ) :
    Kd ϱ d (fun w => f w - g w) z = Kd ϱ d f z - Kd ϱ d g z := by
  have hG_int : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  have hf_fdc : Continuous (fderiv ℝ f) := (hf.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hg_fdc : Continuous (fderiv ℝ g) := (hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hfg : ContDiff ℝ 1 (fun w => f w - g w) := hf.sub hg
  have hfg_fdc : Continuous (fderiv ℝ (fun w => f w - g w)) :=
    (hfg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hfg_fd : ∀ q, fderiv ℝ (fun w => f w - g w) q = fderiv ℝ f q - fderiv ℝ g q := fun q =>
    ((hf.differentiable one_ne_zero q).hasFDerivAt.sub (hg.differentiable one_ne_zero q).hasFDerivAt).fderiv
  have hfg_bd0 : ∀ q, |f q - g q| ≤ Bf + Bg := fun q =>
    (abs_sub _ _).trans (add_le_add (hf_bd q).1 (hg_bd q).1)
  have hfg_bd1 : ∀ q, ‖fderiv ℝ (fun w => f w - g w) q‖ ≤ Bf + Bg := fun q => by
    rw [hfg_fd q]; exact (norm_sub_le _ _).trans (add_le_add (hf_bd q).2 (hg_bd q).2)
  rw [NearPot.Kd_eq_integral_fderiv ϱ hd (Bf + Bg) hfg.continuous hfg_fdc hfg_bd0 hfg_bd1
        (fun q => (hfg.differentiable one_ne_zero q).hasFDerivAt) z,
      NearPot.Kd_eq_integral_fderiv ϱ hd Bf hf.continuous hf_fdc (fun q => (hf_bd q).1) (fun q => (hf_bd q).2)
        (fun q => (hf.differentiable one_ne_zero q).hasFDerivAt) z,
      NearPot.Kd_eq_integral_fderiv ϱ hd Bg hg.continuous hg_fdc (fun q => (hg_bd q).1) (fun q => (hg_bd q).2)
        (fun q => (hg.differentiable one_ne_zero q).hasFDerivAt) z]
  have hint : ∀ (h : ℝ × ℝ → ℝ) (B : ℝ) (v : ℝ × ℝ), 0 ≤ B → ‖v‖ = 1 →
      Continuous (fderiv ℝ h) → (∀ q, ‖fderiv ℝ h q‖ ≤ B) →
      Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z') * fderiv ℝ h z' v) volume := by
    intro h B v hB hv hfdc hbd
    have hGs : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z')) volume := hG_int.comp_sub_left z
    refine (hGs.norm.mul_const B).mono'
      (hGs.aestronglyMeasurable.mul (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hfdc).aestronglyMeasurable))
      (Eventually.of_forall fun z' => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    have hle : ‖fderiv ℝ h z' v‖ ≤ B := by
      calc ‖fderiv ℝ h z' v‖ ≤ ‖fderiv ℝ h z'‖ * ‖v‖ := (fderiv ℝ h z').le_opNorm v
        _ = ‖fderiv ℝ h z'‖ := by rw [hv, mul_one]
        _ ≤ B := hbd z'
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hsub_int : ∀ v : ℝ × ℝ, ‖v‖ = 1 →
      ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ (fun w => f w - g w) z' v =
        (∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ f z' v) -
        (∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ g z' v) := by
    intro v hv
    have heq : (fun z' : ℝ × ℝ => Gcut ϱ d (z - z') * fderiv ℝ (fun w => f w - g w) z' v) =
        fun z' => Gcut ϱ d (z - z') * fderiv ℝ f z' v - Gcut ϱ d (z - z') * fderiv ℝ g z' v :=
      funext fun z' => by rw [hfg_fd z']; simp [mul_sub]
    rw [heq, integral_sub (hint f Bf v hBf hv hf_fdc fun q => (hf_bd q).2)
      (hint g Bg v hBg hv hg_fdc fun q => (hg_bd q).2)]
  ext
  · dsimp only [Prod.fst_sub]
    rw [hsub_int (0, 1) (by simp [Prod.norm_def])]; ring
  · dsimp only [Prod.snd_sub]
    rw [hsub_int (1, 0) (by simp [Prod.norm_def])]

/-- Linearity of `Kd ϱ d` under addition for bounded `C¹` functions. -/
lemma Kd_add (ϱ : GevreyBump) {d Bf Bg : ℝ} (hd : 0 < d) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf_bd : ∀ z, |f z| ≤ Bf ∧ ‖fderiv ℝ f z‖ ≤ Bf)
    (hg_bd : ∀ z, |g z| ≤ Bg ∧ ‖fderiv ℝ g z‖ ≤ Bg) (z : ℝ × ℝ) :
    Kd ϱ d (fun w => f w + g w) z = Kd ϱ d f z + Kd ϱ d g z := by
  have hG_int : Integrable (Gcut ϱ d) volume := NearPot.Gcut_integrable ϱ hd
  have hf_fdc : Continuous (fderiv ℝ f) := (hf.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hg_fdc : Continuous (fderiv ℝ g) := (hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hfg : ContDiff ℝ 1 (fun w => f w + g w) := hf.add hg
  have hfg_fdc : Continuous (fderiv ℝ (fun w => f w + g w)) :=
    (hfg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hfg_fd : ∀ q, fderiv ℝ (fun w => f w + g w) q = fderiv ℝ f q + fderiv ℝ g q := fun q =>
    ((hf.differentiable one_ne_zero q).hasFDerivAt.add (hg.differentiable one_ne_zero q).hasFDerivAt).fderiv
  have hfg_bd0 : ∀ q, |f q + g q| ≤ Bf + Bg := fun q =>
    (abs_add_le _ _).trans (add_le_add (hf_bd q).1 (hg_bd q).1)
  have hfg_bd1 : ∀ q, ‖fderiv ℝ (fun w => f w + g w) q‖ ≤ Bf + Bg := fun q => by
    rw [hfg_fd q]; exact (norm_add_le _ _).trans (add_le_add (hf_bd q).2 (hg_bd q).2)
  rw [NearPot.Kd_eq_integral_fderiv ϱ hd (Bf + Bg) hfg.continuous hfg_fdc hfg_bd0 hfg_bd1
        (fun q => (hfg.differentiable one_ne_zero q).hasFDerivAt) z,
      NearPot.Kd_eq_integral_fderiv ϱ hd Bf hf.continuous hf_fdc (fun q => (hf_bd q).1) (fun q => (hf_bd q).2)
        (fun q => (hf.differentiable one_ne_zero q).hasFDerivAt) z,
      NearPot.Kd_eq_integral_fderiv ϱ hd Bg hg.continuous hg_fdc (fun q => (hg_bd q).1) (fun q => (hg_bd q).2)
        (fun q => (hg.differentiable one_ne_zero q).hasFDerivAt) z]
  have hint : ∀ (h : ℝ × ℝ → ℝ) (B : ℝ) (v : ℝ × ℝ), 0 ≤ B → ‖v‖ = 1 →
      Continuous (fderiv ℝ h) → (∀ q, ‖fderiv ℝ h q‖ ≤ B) →
      Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z') * fderiv ℝ h z' v) volume := by
    intro h B v hB hv hfdc hbd
    have hGs : Integrable (fun z' : ℝ × ℝ => Gcut ϱ d (z - z')) volume := hG_int.comp_sub_left z
    refine (hGs.norm.mul_const B).mono'
      (hGs.aestronglyMeasurable.mul (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hfdc).aestronglyMeasurable))
      (Eventually.of_forall fun z' => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    have hle : ‖fderiv ℝ h z' v‖ ≤ B := by
      calc ‖fderiv ℝ h z' v‖ ≤ ‖fderiv ℝ h z'‖ * ‖v‖ := (fderiv ℝ h z').le_opNorm v
        _ = ‖fderiv ℝ h z'‖ := by rw [hv, mul_one]
        _ ≤ B := hbd z'
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have hadd_int : ∀ v : ℝ × ℝ, ‖v‖ = 1 →
      ∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ (fun w => f w + g w) z' v =
        (∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ f z' v) +
        (∫ z' : ℝ × ℝ, Gcut ϱ d (z - z') * fderiv ℝ g z' v) := by
    intro v hv
    have heq : (fun z' : ℝ × ℝ => Gcut ϱ d (z - z') * fderiv ℝ (fun w => f w + g w) z' v) =
        fun z' => Gcut ϱ d (z - z') * fderiv ℝ f z' v + Gcut ϱ d (z - z') * fderiv ℝ g z' v :=
      funext fun z' => by rw [hfg_fd z']; simp [mul_add]
    rw [heq, integral_add (hint f Bf v hBf hv hf_fdc fun q => (hf_bd q).2)
      (hint g Bg v hBg hv hg_fdc fun q => (hg_bd q).2)]
  ext
  · dsimp only [Prod.fst_add]
    rw [hadd_int (0, 1) (by simp [Prod.norm_def])]; ring
  · dsimp only [Prod.snd_add]
    rw [hadd_int (1, 0) (by simp [Prod.norm_def])]

/-- Time-clamped mollified nonlinear velocity for a Picard iterate `v`. -/
def picardVnl (ϱ : GevreyBump) (d ε : ℝ) (ν : ℝ → ℝ) (t₁ t₂ : ℝ)
    (v : ℝ → ℝ × ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v (clampIcc t₁ t₂ s))) z

/-- Total bounded velocity `V_bg + picardVnl[v]` on `[0, t0]`. -/
def picardVtot (ϱ : GevreyBump) (d ε : ℝ) (ν : ℝ → ℝ) (V_bg : ℝ → ℝ × ℝ → ℝ × ℝ)
    (t₁ t₂ : ℝ) (v : ℝ → ℝ × ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  V_bg s z + picardVnl ϱ d ε ν t₁ t₂ v s z

/-- Inhomogeneous RHS `-(∇W_e · V_nl[v]) + F_src` for a Picard iterate `v`. -/
def picardRhs (ϱ : GevreyBump) (d ε : ℝ) (ν : ℝ → ℝ) (W_e F_src : ℝ → ℝ × ℝ → ℝ)
    (t₁ t₂ : ℝ) (v : ℝ → ℝ × ℝ → ℝ) (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)) + F_src s z

/-- Finite-sum integrability helper (avoids `Finset.sum` vs `Pi` mismatches). -/
private lemma integrable_fin_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun z => ∑ i ∈ s, f i z) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum integral linearity helper. -/
private lemma integral_fin_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ z, (∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self _ _))
      (integrable_fin_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Product `H^k` bound for `f * g` where `f` is `C^k`-bounded by `B_f` and `g` satisfies `HkPlaneLe k g M_g`. -/
private lemma mul_HkPlaneLe_of_Ck_Hk {k : ℕ} {B_f M_g : ℝ} (_hBf : 0 ≤ B_f) (_hMg : 0 ≤ M_g)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ k f) (hf_bd : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B_f)
    (hg : HkPlaneLe k g M_g) :
    HkPlaneLe k (fun z => f z * g z) ((4 : ℝ) ^ k * ((k : ℝ) + 1) * B_f * M_g) := by
  have hsm : ContDiff ℝ k (fun z => f z * g z) := hf.mul hg.1
  have hD_g : ∀ a b, a + b ≤ k → Integrable (fun z => (Dxy a b g z) ^ 2) volume ∧
      ∫ z, (Dxy a b g z) ^ 2 ≤ M_g ^ 2 := by
    intro a b hab
    have hsm_ab : ContDiff ℝ (a + b : ℕ) g := hg.1.of_le (by exact_mod_cast hab)
    have hpt : ∀ z, (Dxy a b g z) ^ 2 ≤ ‖iteratedFDeriv ℝ (a + b) g z‖ ^ 2 := fun z => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_Dxy_le_norm_iteratedFDeriv a b hsm_ab z) 2
    have hc : Continuous (Dxy a b g) :=
      (contDiff_Dxy a b 0 (hg.1.of_le (by exact_mod_cast (show 0 + a + b ≤ k by omega)))).continuous
    have hint : Integrable (fun z => (Dxy a b g z) ^ 2) volume :=
      (hg.2 (a + b) hab).1.mono' (hc.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    exact ⟨hint, (integral_mono hint (hg.2 (a + b) hab).1 hpt).trans (hg.2 (a + b) hab).2⟩
  have hD_mul : ∀ a b, a + b ≤ k → Integrable (fun z => (Dxy a b (fun w => f w * g w) z) ^ 2) volume ∧
      ∫ z, (Dxy a b (fun w => f w * g w) z) ^ 2 ≤ ((2 : ℝ) ^ k * B_f * M_g) ^ 2 := by
    intro a b hab
    have hleib := Dxy_mul a b (hf.of_le (by exact_mod_cast hab)) (hg.1.of_le (by exact_mod_cast hab))
    have hcs : ∀ z, (Dxy a b (fun w => f w * g w) z) ^ 2 ≤
        (2 : ℝ) ^ (a + b) * ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          ((Nat.choose a p * Nat.choose b q : ℝ) * (B_f ^ 2 * (Dxy (a - p) (b - q) g z) ^ 2)) := by
      intro z
      rw [hleib z]
      have habs : |∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          (Nat.choose a p : ℝ) * (Nat.choose b q : ℝ) * Dxy p q f z * Dxy (a - p) (b - q) g z| ≤
          ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
            ((Nat.choose a p * Nat.choose b q : ℝ) * (B_f * |Dxy (a - p) (b - q) g z|)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        have hp' : p ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hq' : q ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have hf_pq : |Dxy p q f z| ≤ B_f :=
          (abs_Dxy_le_norm_iteratedFDeriv p q (hf.of_le (by exact_mod_cast (by omega : p + q ≤ k))) z).trans
            (hf_bd (p + q) (by omega) z)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
        calc (a.choose p : ℝ) * (b.choose q : ℝ) * |Dxy p q f z| * |Dxy (a - p) (b - q) g z|
            ≤ (a.choose p : ℝ) * (b.choose q : ℝ) * B_f * |Dxy (a - p) (b - q) g z| := by
              gcongr
          _ = (a.choose p * b.choose q : ℝ) * (B_f * |Dxy (a - p) (b - q) g z|) := by ring
      -- Cauchy-Schwarz with weights `w_{p,q} = C(a,p) C(b,q)` whose sum is `2^{a+b}`!
      have hW_sum : ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          (a.choose p * b.choose q : ℝ) = (2 : ℝ) ^ (a + b) := by
        have h1 : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = (2 : ℝ) ^ n := fun n => by
          exact_mod_cast Nat.sum_range_choose n
        simp_rw [← Finset.mul_sum, h1 b, ← Finset.sum_mul, h1 a, pow_add]
      have hsq_le : (∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          (a.choose p * b.choose q : ℝ) * (B_f * |Dxy (a - p) (b - q) g z|)) ^ 2 ≤
          (∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), (a.choose p * b.choose q : ℝ)) *
          (∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
            (a.choose p * b.choose q : ℝ) * (B_f * |Dxy (a - p) (b - q) g z|) ^ 2) := by
        have hflat := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (a + 1) ×ˢ Finset.range (b + 1))
          (fun pq => √((a.choose pq.1 * b.choose pq.2 : ℝ)))
          (fun pq => √((a.choose pq.1 * b.choose pq.2 : ℝ)) * (B_f * |Dxy (a - pq.1) (b - pq.2) g z|))
        simp_rw [Finset.sum_product] at hflat
        have hL : ∀ p q, √((a.choose p * b.choose q : ℝ)) *
            (√((a.choose p * b.choose q : ℝ)) * (B_f * |Dxy (a - p) (b - q) g z|)) =
            (a.choose p * b.choose q : ℝ) * (B_f * |Dxy (a - p) (b - q) g z|) := fun p q => by
          rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
        have hR1 : ∀ p q, (√((a.choose p * b.choose q : ℝ))) ^ 2 = (a.choose p * b.choose q : ℝ) := fun p q =>
          Real.sq_sqrt (by positivity)
        have hR2 : ∀ p q, (√((a.choose p * b.choose q : ℝ)) * (B_f * |Dxy (a - p) (b - q) g z|)) ^ 2 =
            (a.choose p * b.choose q : ℝ) * (B_f * |Dxy (a - p) (b - q) g z|) ^ 2 := fun p q => by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        simp_rw [hL, hR1, hR2] at hflat
        exact hflat
      rw [hW_sum] at hsq_le
      have hsq_eq : ∀ p q, (B_f * |Dxy (a - p) (b - q) g z|) ^ 2 = B_f ^ 2 * (Dxy (a - p) (b - q) g z) ^ 2 :=
        fun p q => by rw [mul_pow, sq_abs]
      simp_rw [hsq_eq] at hsq_le
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans hsq_le
    have hdom_int : Integrable (fun z => (2 : ℝ) ^ (a + b) *
        ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          ((a.choose p * b.choose q : ℝ) * (B_f ^ 2 * (Dxy (a - p) (b - q) g z) ^ 2))) volume := by
      refine Integrable.const_mul ?_ _
      refine integrable_fin_sum _ fun p hp => integrable_fin_sum _ fun q hq => ?_
      have hp' : p ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hq' : q ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      exact ((hD_g (a - p) (b - q) (by omega)).1.const_mul _).const_mul _
    have hc_mul : Continuous (Dxy a b (fun w => f w * g w)) :=
      (contDiff_Dxy a b 0 (hsm.of_le (by exact_mod_cast (show 0 + a + b ≤ k by omega)))).continuous
    have hint : Integrable (fun z => (Dxy a b (fun w => f w * g w) z) ^ 2) volume :=
      hdom_int.mono' (hc_mul.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hcs z)
    refine ⟨hint, (integral_mono hint hdom_int hcs).trans ?_⟩
    rw [integral_const_mul, integral_fin_sum _ fun p hp => integrable_fin_sum _ fun q hq =>
      ((hD_g (a - p) (b - q) (by have := Finset.mem_range.mp hp; have := Finset.mem_range.mp hq; omega)).1.const_mul _).const_mul _]
    have hinner : ∀ p ∈ Finset.range (a + 1),
        ∫ z, ∑ q ∈ Finset.range (b + 1), ((a.choose p * b.choose q : ℝ) * (B_f ^ 2 * (Dxy (a - p) (b - q) g z) ^ 2)) =
          ∑ q ∈ Finset.range (b + 1), (a.choose p * b.choose q : ℝ) * (B_f ^ 2 * ∫ z, (Dxy (a - p) (b - q) g z) ^ 2) := by
      intro p hp
      rw [integral_fin_sum _ fun q hq =>
        ((hD_g (a - p) (b - q) (by have := Finset.mem_range.mp hp; have := Finset.mem_range.mp hq; omega)).1.const_mul _).const_mul _]
      refine Finset.sum_congr rfl fun q _ => by rw [integral_const_mul, integral_const_mul]
    have hsum_le : ∑ p ∈ Finset.range (a + 1), ∫ z, ∑ q ∈ Finset.range (b + 1),
        ((a.choose p * b.choose q : ℝ) * (B_f ^ 2 * (Dxy (a - p) (b - q) g z) ^ 2)) ≤
        (2 : ℝ) ^ (a + b) * (B_f ^ 2 * M_g ^ 2) := by
      have hW_sum : ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
          (a.choose p * b.choose q : ℝ) = (2 : ℝ) ^ (a + b) := by
        have h1 : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = (2 : ℝ) ^ n := fun n => by
          exact_mod_cast Nat.sum_range_choose n
        simp_rw [← Finset.mul_sum, h1 b, ← Finset.sum_mul, h1 a, pow_add]
      calc ∑ p ∈ Finset.range (a + 1), ∫ z, ∑ q ∈ Finset.range (b + 1),
              ((a.choose p * b.choose q : ℝ) * (B_f ^ 2 * (Dxy (a - p) (b - q) g z) ^ 2))
          = ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
              (a.choose p * b.choose q : ℝ) * (B_f ^ 2 * ∫ z, (Dxy (a - p) (b - q) g z) ^ 2) :=
            Finset.sum_congr rfl hinner
        _ ≤ ∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1),
              (a.choose p * b.choose q : ℝ) * (B_f ^ 2 * M_g ^ 2) := by
            refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
            have hp' : p ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            have hq' : q ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hD_g (a - p) (b - q) (by omega)).2 (sq_nonneg _)) (by positivity)
        _ = (∑ p ∈ Finset.range (a + 1), ∑ q ∈ Finset.range (b + 1), (a.choose p * b.choose q : ℝ)) *
              (B_f ^ 2 * M_g ^ 2) := by simp_rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ (a + b) * (B_f ^ 2 * M_g ^ 2) := by rw [hW_sum]
    have h2ab : (2 : ℝ) ^ (a + b) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hab
    calc (2 : ℝ) ^ (a + b) * ∑ p ∈ Finset.range (a + 1), ∫ z, ∑ q ∈ Finset.range (b + 1),
            ((a.choose p * b.choose q : ℝ) * (B_f ^ 2 * (Dxy (a - p) (b - q) g z) ^ 2))
        ≤ (2 : ℝ) ^ (a + b) * ((2 : ℝ) ^ (a + b) * (B_f ^ 2 * M_g ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (B_f ^ 2 * M_g ^ 2)) :=
          mul_le_mul h2ab (mul_le_mul_of_nonneg_right h2ab (by positivity)) (by positivity) (by positivity)
      _ = ((2 : ℝ) ^ k * B_f * M_g) ^ 2 := by ring
  refine ⟨hsm, fun r hr => ?_⟩
  have hsum_int : Integrable (fun z => ∑ a ∈ Finset.range (r + 1), (Dxy a (r - a) (fun w => f w * g w) z) ^ 2) volume :=
    integrable_fin_sum _ fun a ha => (hD_mul a (r - a) (by have := Finset.mem_range.mp ha; omega)).1
  have hsm_r : ContDiff ℝ r (fun w => f w * g w) := hsm.of_le (by exact_mod_cast hr)
  have hint_r : Integrable (fun z => ‖iteratedFDeriv ℝ r (fun w => f w * g w) z‖ ^ 2) volume :=
    (hsum_int.const_mul ((4 : ℝ) ^ r)).mono'
      (((hsm_r.continuous_iteratedFDeriv le_rfl).norm).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_r z)
  refine ⟨hint_r, ?_⟩
  have h4r : (4 : ℝ) ^ r ≤ ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact pow_le_pow_right₀ (by norm_num) hr
  have hr1 : (r : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (r : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hr 1
    nlinarith
  calc ∫ z, ‖iteratedFDeriv ℝ r (fun w => f w * g w) z‖ ^ 2
      ≤ ∫ z, (4 : ℝ) ^ r * ∑ a ∈ Finset.range (r + 1), (Dxy a (r - a) (fun w => f w * g w) z) ^ 2 :=
        integral_mono hint_r (hsum_int.const_mul _) (norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_r)
    _ = (4 : ℝ) ^ r * ∑ a ∈ Finset.range (r + 1), ∫ z, (Dxy a (r - a) (fun w => f w * g w) z) ^ 2 := by
        rw [integral_const_mul, integral_fin_sum _ fun a ha =>
          (hD_mul a (r - a) (by have := Finset.mem_range.mp ha; omega)).1]
    _ ≤ (4 : ℝ) ^ r * ∑ _a ∈ Finset.range (r + 1), ((2 : ℝ) ^ k * B_f * M_g) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
          (hD_mul a (r - a) (by have := Finset.mem_range.mp ha; omega)).2) (by positivity)
    _ = ((4 : ℝ) ^ r * ((r : ℝ) + 1)) * ((2 : ℝ) ^ k * B_f * M_g) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (((2 : ℝ) ^ k) ^ 2 * ((k : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ k * B_f * M_g) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul h4r hr1 (by positivity) (by positivity)) (sq_nonneg _)
    _ = ((4 : ℝ) ^ k * ((k : ℝ) + 1) * B_f * M_g) ^ 2 := by
        have h42 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
        rw [h42]; ring

/-- `HkPlaneLe` bound for each component of `Kd ϱ d w` from `C^{k+1}` + `H^k` bounds on `w`! -/
private lemma Kd_comp_HkPlaneLe (ϱ : GevreyBump) :
    ∃ C_cz : ℝ, 0 < C_cz ∧
    ∀ {k : ℕ} {d B M : ℝ}, 2 ≤ d → 0 ≤ B → 0 ≤ M →
      ∀ {w : ℝ × ℝ → ℝ}, ContDiff ℝ (k + 1 : ℕ) w →
        (∀ i ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ i w z‖ ≤ B) →
        HkPlaneLe k w M →
        HkPlaneLe k (fun z => (Kd ϱ d w z).1) ((2 : ℝ) ^ k * ((k : ℝ) + 1) * √C_cz * M) ∧
        HkPlaneLe k (fun z => (Kd ϱ d w z).2) ((2 : ℝ) ^ k * ((k : ℝ) + 1) * √C_cz * M) := by
  obtain ⟨C_cz, hCcz_pos, hCZ⟩ := Kd_L2_bound_global ϱ
  refine ⟨C_cz, hCcz_pos, fun {k d B M} hd hB hM {w} hw_sm hw_bd hw_H => ?_⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨_, hKd_core⟩ := SQG.FinishAux.Kd_Cm_bound_core ϱ k
  have hKd_sm : ContDiff ℝ k (Kd ϱ d w) := (hKd_core d B w hd hw_sm hw_bd).1
  have hD_Kd : ∀ a b, a + b ≤ k →
      (Integrable (fun z => (Dxy a b (fun q => (Kd ϱ d w q).1) z) ^ 2) volume ∧
       ∫ z, (Dxy a b (fun q => (Kd ϱ d w q).1) z) ^ 2 ≤ (√C_cz * M) ^ 2) ∧
      (Integrable (fun z => (Dxy a b (fun q => (Kd ϱ d w q).2) z) ^ 2) volume ∧
       ∫ z, (Dxy a b (fun q => (Kd ϱ d w q).2) z) ^ 2 ≤ (√C_cz * M) ^ 2) := by
    intro a b hab
    have hcomm := Dxy_Kd_commute ϱ hd0 hB a b (hw_sm.of_le (by exact_mod_cast (by omega : a + b + 1 ≤ k + 1)))
      (fun i hi z => hw_bd i (by omega) z)
    have hDw_sm : ContDiff ℝ 1 (Dxy a b w) :=
      contDiff_Dxy a b 1 (hw_sm.of_le (by exact_mod_cast (by omega : 1 + a + b ≤ k + 1)))
    have hDw_bd : ∃ B', ∀ z, |Dxy a b w z| ≤ B' ∧ ‖fderiv ℝ (Dxy a b w) z‖ ≤ B' :=
      ⟨B, fun z => ⟨(abs_Dxy_le_norm_iteratedFDeriv a b (hw_sm.of_le (by exact_mod_cast (by omega : a + b ≤ k + 1))) z).trans
          (hw_bd (a + b) (by omega) z),
        by rw [← norm_iteratedFDeriv_one]
           exact (norm_iteratedFDeriv_Dxy_le a b 1 (hw_sm.of_le (by exact_mod_cast (by omega : 1 + a + b ≤ k + 1))) z).trans
             (hw_bd (1 + a + b) (by omega) z)⟩⟩
    have hDw_L2 : Integrable (fun z => (Dxy a b w z) ^ 2) volume ∧ ∫ z, (Dxy a b w z) ^ 2 ≤ M ^ 2 := by
      have hpt : ∀ z, (Dxy a b w z) ^ 2 ≤ ‖iteratedFDeriv ℝ (a + b) w z‖ ^ 2 := fun z => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_Dxy_le_norm_iteratedFDeriv a b (hw_sm.of_le (by exact_mod_cast (by omega : a + b ≤ k + 1))) z) 2
      have hint : Integrable (fun z => (Dxy a b w z) ^ 2) volume :=
        (hw_H.2 (a + b) hab).1.mono' (hDw_sm.continuous.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
      exact ⟨hint, (integral_mono hint (hw_H.2 (a + b) hab).1 hpt).trans (hw_H.2 (a + b) hab).2⟩
    obtain ⟨hCZ_int, hCZ_le⟩ := hCZ d (Dxy a b w) hd0 hDw_sm hDw_bd hDw_L2.1
    have hbd_sq : C_cz * ∫ z, (Dxy a b w z) ^ 2 ≤ (√C_cz * M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hCcz_pos.le]; exact mul_le_mul_of_nonneg_left hDw_L2.2 hCcz_pos.le
    have h1 : ∀ z, (Dxy a b (fun q => (Kd ϱ d w q).1) z) ^ 2 ≤ ‖Kd ϱ d (Dxy a b w) z‖ ^ 2 := fun z => by
      rw [congrFun hcomm.1 z, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_fst_le (Kd ϱ d (Dxy a b w) z)) 2
    have h2 : ∀ z, (Dxy a b (fun q => (Kd ϱ d w q).2) z) ^ 2 ≤ ‖Kd ϱ d (Dxy a b w) z‖ ^ 2 := fun z => by
      rw [congrFun hcomm.2 z, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_snd_le (Kd ϱ d (Dxy a b w) z)) 2
    have hc1 : Continuous (Dxy a b (fun q => (Kd ϱ d w q).1)) :=
      (contDiff_Dxy a b 0 ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (hKd_sm.of_le (by exact_mod_cast (show 0 + a + b ≤ k by omega))))).continuous
    have hc2 : Continuous (Dxy a b (fun q => (Kd ϱ d w q).2)) :=
      (contDiff_Dxy a b 0 ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (hKd_sm.of_le (by exact_mod_cast (show 0 + a + b ≤ k by omega))))).continuous
    have hi1 : Integrable (fun z => (Dxy a b (fun q => (Kd ϱ d w q).1) z) ^ 2) volume :=
      hCZ_int.mono' (hc1.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h1 z)
    have hi2 : Integrable (fun z => (Dxy a b (fun q => (Kd ϱ d w q).2) z) ^ 2) volume :=
      hCZ_int.mono' (hc2.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact h2 z)
    exact ⟨⟨hi1, (integral_mono hi1 hCZ_int h1).trans (hCZ_le.trans hbd_sq)⟩,
      ⟨hi2, (integral_mono hi2 hCZ_int h2).trans (hCZ_le.trans hbd_sq)⟩⟩
  have hcomp : ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ k f →
      (∀ a b, a + b ≤ k → Integrable (fun z => (Dxy a b f z) ^ 2) volume ∧
        ∫ z, (Dxy a b f z) ^ 2 ≤ (√C_cz * M) ^ 2) →
      HkPlaneLe k f ((2 : ℝ) ^ k * ((k : ℝ) + 1) * √C_cz * M) := by
    intro f hf hDf
    refine ⟨hf, fun r hr => ?_⟩
    have hsum_int : Integrable (fun z => ∑ a ∈ Finset.range (r + 1), (Dxy a (r - a) f z) ^ 2) volume :=
      integrable_fin_sum _ fun a ha => (hDf a (r - a) (by have := Finset.mem_range.mp ha; omega)).1
    have hsm_r : ContDiff ℝ r f := hf.of_le (by exact_mod_cast hr)
    have hint_r : Integrable (fun z => ‖iteratedFDeriv ℝ r f z‖ ^ 2) volume :=
      (hsum_int.const_mul ((4 : ℝ) ^ r)).mono'
        (((hsm_r.continuous_iteratedFDeriv le_rfl).norm).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_r z)
    refine ⟨hint_r, ?_⟩
    have h4r : (4 : ℝ) ^ r ≤ ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) hr
    have hr1 : (r : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
      have : (r : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hr 1
      nlinarith
    calc ∫ z, ‖iteratedFDeriv ℝ r f z‖ ^ 2
        ≤ ∫ z, (4 : ℝ) ^ r * ∑ a ∈ Finset.range (r + 1), (Dxy a (r - a) f z) ^ 2 :=
          integral_mono hint_r (hsum_int.const_mul _) (norm_iteratedFDeriv_sq_le_sum_Dxy_sq hsm_r)
      _ = (4 : ℝ) ^ r * ∑ a ∈ Finset.range (r + 1), ∫ z, (Dxy a (r - a) f z) ^ 2 := by
          rw [integral_const_mul, integral_fin_sum _ fun a ha =>
            (hDf a (r - a) (by have := Finset.mem_range.mp ha; omega)).1]
      _ ≤ (4 : ℝ) ^ r * ∑ _a ∈ Finset.range (r + 1), (√C_cz * M) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
            (hDf a (r - a) (by have := Finset.mem_range.mp ha; omega)).2) (by positivity)
      _ = ((4 : ℝ) ^ r * ((r : ℝ) + 1)) * (√C_cz * M) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (((2 : ℝ) ^ k) ^ 2 * ((k : ℝ) + 1) ^ 2) * (√C_cz * M) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul h4r hr1 (by positivity) (by positivity)) (sq_nonneg _)
      _ = ((2 : ℝ) ^ k * ((k : ℝ) + 1) * √C_cz * M) ^ 2 := by ring
  exact ⟨hcomp _ ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hKd_sm) (fun a b hab => (hD_Kd a b hab).1),
    hcomp _ ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hKd_sm) (fun a b hab => (hD_Kd a b hab).2)⟩

/-- Uniform-in-`v` velocity & RHS regularity bounds for a Picard iterate `v` with `‖v‖_{L²} ≤ M_0`,
valid at ANY derivative order `k : ℕ`! Notice `B_Vk, B_fk, M_fk` depend ONLY on
`(ϱ, d, ε, k, M_nu, B_Vbg, B_We, B_F, M_F, M_0)` — completely independent of `t₁, t₂, B_v, v`! -/
lemma picard_vel_rhs_bounds (ϱ : GevreyBump) {d ε M_nu B_Vbg B_We B_F M_F M_0 : ℝ}
    (hd : 2 ≤ d) (hε : 0 < ε) (hMnu : 0 ≤ M_nu) (hBVbg : 0 ≤ B_Vbg)
    (hBWe : 0 ≤ B_We) (hBF : 0 ≤ B_F) (hMF : 0 ≤ M_F) (hM0 : 0 ≤ M_0) (k : ℕ) :
    ∃ (B_Vk B_fk M_fk : ℝ), 0 ≤ B_Vk ∧ 0 ≤ B_fk ∧ 0 ≤ M_fk ∧
      ∀ {t0 t₁ t₂ B_v : ℝ}, 0 < t0 → 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ t0 → 0 ≤ B_v →
      ∀ {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src v : ℝ → ℝ × ℝ → ℝ},
      ContinuousOn ν (Icc 0 t0) → (∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu) →
      BoundedVel t0 (k + 1) B_Vbg V_bg →
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (k + 2 : ℕ) (W_e s)) →
      (∀ j ≤ k + 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (W_e a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) →
      (∀ s ∈ Icc t₁ t₂, ∀ j ≤ k + 2, ∀ z, ‖iteratedFDeriv ℝ j (W_e s) z‖ ≤ B_We) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F_src a.1 a.2) (Icc t₁ t₂ ×ˢ univ) →
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (k + 1 : ℕ) (F_src s)) →
      (∀ s ∈ Icc t₁ t₂, ∀ j ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ j (F_src s) z‖ ≤ B_F) →
      (∀ s ∈ Icc t₁ t₂, HkPlaneLe k (F_src s) M_F) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ) →
      (∀ s ∈ Icc t₁ t₂, ∀ z, |v s z| ≤ B_v) →
      (∀ s ∈ Icc t₁ t₂, Integrable (fun z => (v s z) ^ 2) volume ∧ ∫ z, (v s z) ^ 2 ≤ M_0 ^ 2) →
      BoundedVel t0 (k + 1) B_Vk (picardVtot ϱ d ε ν V_bg t₁ t₂ v) ∧
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => picardRhs ϱ d ε ν W_e F_src t₁ t₂ v a.1 a.2) (Icc t₁ t₂ ×ˢ univ) ∧
      (∀ s ∈ Icc t₁ t₂, ContDiff ℝ (k + 1 : ℕ) (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s)) ∧
      (∀ s ∈ Icc t₁ t₂, ∀ j ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ j (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s) z‖ ≤ B_fk) ∧
      (∀ s ∈ Icc t₁ t₂, HkPlaneLe k (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s) M_fk) := by
  obtain ⟨C_m, hCm_nn, hCm⟩ := mollifyAux_L2_to_Cm ϱ hε (k + 3)
  obtain ⟨C_Hm, hCHm_nn, hCHm⟩ := mollifyAux_L2_to_Hm ϱ hε k
  obtain ⟨C_Kd, hKd_core⟩ := SQG.FinishAux.Kd_Cm_bound_core ϱ (k + 1)
  obtain ⟨C_cz, hCcz_pos, hKd_H⟩ := Kd_comp_HkPlaneLe ϱ
  have hlog_nn : 0 ≤ 1 + log d := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ d)]
  let B_moll : ℝ := C_m * M_0
  let B_Kd : ℝ := max 0 C_Kd * (1 + log d) * B_moll
  let B_Vk : ℝ := B_Vbg + M_nu * B_Kd
  let B_fk : ℝ := 2 * (2 : ℝ) ^ (k + 1) * B_We * (M_nu * B_Kd) + B_F
  let M_K : ℝ := (2 : ℝ) ^ k * ((k : ℝ) + 1) * √C_cz * (C_Hm * M_0)
  let M_fk : ℝ := 4 * ((4 : ℝ) ^ k * ((k : ℝ) + 1) * B_We * (M_nu * M_K)) + 2 * M_F
  refine ⟨B_Vk, B_fk, M_fk, by dsimp [B_Vk, B_Kd, B_moll]; positivity,
    by dsimp [B_fk, B_Kd, B_moll]; positivity, by dsimp [M_fk, M_K]; positivity, ?_⟩
  intro t0 t₁ t₂ B_v ht0_pos ht1_nn ht12 ht2_le hBv ν V_bg W_e F_src v
    hν_c hν_bd hVbg hWe_sm hWe_jc hWe_bd hF_c hF_sm hF_bd hF_H hv_c hv_bd hv_L2
  have hBmoll_nn : 0 ≤ B_moll := mul_nonneg hCm_nn hM0
  have hBKd_nn : 0 ≤ B_Kd := mul_nonneg (mul_nonneg (le_max_left _ _) hlog_nn) hBmoll_nn
  -- Step 1: Clamped `v_ext` on `Icc 0 t0 ×ˢ univ`, mollification `w_ext`, and `Kd ϱ d w_ext`!
  let v_ext : ℝ → ℝ × ℝ → ℝ := fun s => v (clampIcc t₁ t₂ s)
  have hv_ext_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v_ext a.1 a.2) (Icc 0 t0 ×ˢ univ) :=
    hv_c.comp (((continuous_clampIcc t₁ t₂).comp continuous_fst).prodMk continuous_snd).continuousOn
      fun a _ => ⟨clampIcc_mem ht12 a.1, mem_univ _⟩
  let w_ext : ℝ → ℝ × ℝ → ℝ := fun s => SQG.FinishAux.mollifyAux ϱ ε (v_ext s)
  have hw_sm_bd : ∀ s ∈ Icc 0 t0, ContDiff ℝ ∞ (w_ext s) ∧
      ∀ j ≤ k + 3, ∀ z, ‖iteratedFDeriv ℝ j (w_ext s) z‖ ≤ B_moll := by
    intro s _
    have hcs : clampIcc t₁ t₂ s ∈ Icc t₁ t₂ := clampIcc_mem ht12 s
    have hmap : Continuous (fun z : ℝ × ℝ => (clampIcc t₁ t₂ s, z)) := continuous_const.prodMk continuous_id
    have hc := hv_c.comp_continuous hmap fun _ => ⟨hcs, mem_univ _⟩
    obtain ⟨hcd, hbd⟩ := hCm hc (hv_bd _ hcs) (hv_L2 _ hcs).1
    refine ⟨hcd, fun j hj z => (hbd j hj z).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hM0, (hv_L2 _ hcs).2⟩) hCm_nn
  have hw_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => w_ext a.1 a.2) (Icc 0 t0 ×ˢ univ) := by
    obtain ⟨_, _, _, _, hc⟩ := mollifyAux_joint_cont_and_Cm ϱ hε hBv hM0 0 hv_ext_c
      (fun s _ => hv_bd _ (clampIcc_mem ht12 s)) (fun s _ => hv_L2 _ (clampIcc_mem ht12 s))
    exact hc
  -- `Kd` bounds and joint continuity on `Icc 0 t0 ×ˢ univ`!
  have hKd_sm_bd : ∀ s ∈ Icc 0 t0, ContDiff ℝ (k + 1 : ℕ) (Kd ϱ d (w_ext s)) ∧
      ∀ j ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ j (Kd ϱ d (w_ext s)) z‖ ≤ B_Kd := by
    intro s hs
    obtain ⟨hsm, hbd⟩ := hKd_core d B_moll (w_ext s) hd ((hw_sm_bd s hs).1.of_le (by simp))
      (fun j hj z => (hw_sm_bd s hs).2 j (by omega) z)
    refine ⟨hsm, fun j hj z => (hbd j hj z).trans ?_⟩
    dsimp only [B_Kd]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog_nn) hBmoll_nn
  obtain ⟨_, _, _, _, hKd_jc⟩ := Kd_joint_cont_and_Cm ϱ hd hBmoll_nn (k + 1) hw_c
    (fun s hs => ((hw_sm_bd s hs).1).of_le (by simp))
    (fun s hs j hj z => (hw_sm_bd s hs).2 j (by omega) z)
  -- `picardVnl` satisfies `BoundedVel t0 (k + 1) (M_nu * B_Kd)`!
  have hVnl_bv : BoundedVel t0 (k + 1) (M_nu * B_Kd) (picardVnl ϱ d ε ν t₁ t₂ v) := by
    refine ⟨mul_nonneg hMnu hBKd_nn, fun s hs => ((hKd_sm_bd s hs).1).const_smul (ν s), fun j hj => ?_, fun s hs j hj z => ?_⟩
    · have hcongr : EqOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (picardVnl ϱ d ε ν t₁ t₂ v a.1) a.2)
          (fun a => ν a.1 • iteratedFDeriv ℝ j (Kd ϱ d (w_ext a.1)) a.2) (Icc 0 t0 ×ˢ univ) := by
        rintro ⟨s, z⟩ ⟨hs, -⟩
        exact iteratedFDeriv_const_smul_apply (a := ν s) (f := Kd ϱ d (w_ext s))
          (((hKd_sm_bd s hs).1.contDiffAt (x := z)).of_le (by exact_mod_cast hj))
      exact ((hν_c.comp continuousOn_fst (fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc 0 t0 ×ˢ univ) => ha.1)).smul (hKd_jc j hj)).congr hcongr
    · have hsmul : iteratedFDeriv ℝ j (picardVnl ϱ d ε ν t₁ t₂ v s) z =
          ν s • iteratedFDeriv ℝ j (Kd ϱ d (w_ext s)) z :=
        iteratedFDeriv_const_smul_apply (a := ν s) (f := Kd ϱ d (w_ext s))
          (((hKd_sm_bd s hs).1.contDiffAt (x := z)).of_le (by exact_mod_cast hj))
      rw [hsmul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hν_bd s hs) ((hKd_sm_bd s hs).2 j hj z) (norm_nonneg _) hMnu
  -- `picardVtot = V_bg + picardVnl` satisfies `BoundedVel t0 (k + 1) B_Vk`!
  have hVtot_bv : BoundedVel t0 (k + 1) B_Vk (picardVtot ϱ d ε ν V_bg t₁ t₂ v) := by
    refine ⟨add_nonneg hBVbg (mul_nonneg hMnu hBKd_nn), fun s hs => (hVbg.smooth s hs).add (hVnl_bv.smooth s hs),
      fun j hj => ?_, fun s hs j hj z => ?_⟩
    · have hcongr : EqOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (picardVtot ϱ d ε ν V_bg t₁ t₂ v a.1) a.2)
          (fun a => iteratedFDeriv ℝ j (V_bg a.1) a.2 + iteratedFDeriv ℝ j (picardVnl ϱ d ε ν t₁ t₂ v a.1) a.2)
          (Icc 0 t0 ×ˢ univ) := by
        rintro ⟨s, z⟩ ⟨hs, -⟩
        exact iteratedFDeriv_add_apply ((hVbg.smooth s hs).contDiffAt.of_le (by exact_mod_cast hj))
          ((hVnl_bv.smooth s hs).contDiffAt.of_le (by exact_mod_cast hj))
      exact ((hVbg.cont j hj).add (hVnl_bv.cont j hj)).congr hcongr
    · have hadd : iteratedFDeriv ℝ j (picardVtot ϱ d ε ν V_bg t₁ t₂ v s) z =
          iteratedFDeriv ℝ j (V_bg s) z + iteratedFDeriv ℝ j (picardVnl ϱ d ε ν t₁ t₂ v s) z :=
        iteratedFDeriv_add_apply ((hVbg.smooth s hs).contDiffAt.of_le (by exact_mod_cast hj))
          ((hVnl_bv.smooth s hs).contDiffAt.of_le (by exact_mod_cast hj))
      rw [hadd]
      exact (norm_add_le _ _).trans (add_le_add (hVbg.bound s hs j hj z) (hVnl_bv.bound s hs j hj z))
  -- Step 2: `picardRhs` continuity, `C^{k+1}` smoothness & bound, and `HkPlaneLe k`!
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  have hrhs_eq : ∀ s ∈ Icc t₁ t₂, ∀ z,
      picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s z =
        -(partialX (W_e s) z * (picardVnl ϱ d ε ν t₁ t₂ v s z).1 +
          partialY (W_e s) z * (picardVnl ϱ d ε ν t₁ t₂ v s z).2) + F_src s z := by
    intro s _ z
    dsimp only [picardRhs]
    have hsp : picardVnl ϱ d ε ν t₁ t₂ v s z =
        (picardVnl ϱ d ε ν t₁ t₂ v s z).1 • ((1 : ℝ), (0 : ℝ)) +
        (picardVnl ϱ d ε ν t₁ t₂ v s z).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hsp]
    simp only [map_add, map_smul, smul_eq_mul, partialX, partialY]; ring
  have hrhs_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => picardRhs ϱ d ε ν W_e F_src t₁ t₂ v a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have hWe_fd_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W_e a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
      have h1 := hWe_jc 1 (by omega)
      have heq : (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W_e a.1) a.2) =
          (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) ∘
            (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (W_e a.1) a.2) := by
        funext a; apply ContinuousLinearMap.ext; intro q; simp
      rw [heq]; exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn h1
    have hVnl_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => picardVnl ϱ d ε ν t₁ t₂ v a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
      hVnl_bv.continuousOn.mono (Set.prod_mono hsub12 Subset.rfl)
    exact ((hWe_fd_c.clm_apply hVnl_c).neg).add hF_c
  have hrhs_sm_bd : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (k + 1 : ℕ) (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s) ∧
      ∀ j ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ j (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s) z‖ ≤ B_fk := by
    intro s hs
    have hpx_sm : ContDiff ℝ (k + 1 : ℕ) (partialX (W_e s)) := contDiff_partialX (n := k + 1) (hWe_sm s hs)
    have hpy_sm : ContDiff ℝ (k + 1 : ℕ) (partialY (W_e s)) := contDiff_partialY (n := k + 1) (hWe_sm s hs)
    have hV1_sm : ContDiff ℝ (k + 1 : ℕ) (fun q => (picardVnl ϱ d ε ν t₁ t₂ v s q).1) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (hVnl_bv.smooth s (hsub12 hs))
    have hV2_sm : ContDiff ℝ (k + 1 : ℕ) (fun q => (picardVnl ϱ d ε ν t₁ t₂ v s q).2) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (hVnl_bv.smooth s (hsub12 hs))
    have hpx_bd : ∀ j ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ j (partialX (W_e s)) z‖ ≤ B_We := fun j hj z =>
      (norm_iteratedFDeriv_Dxy_le 1 0 j ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : j + 1 + 0 ≤ k + 2))) z).trans
        (hWe_bd s hs (j + 1 + 0) (by omega) z)
    have hpy_bd : ∀ j ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ j (partialY (W_e s)) z‖ ≤ B_We := fun j hj z =>
      (norm_iteratedFDeriv_Dxy_le 0 1 j ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : j + 0 + 1 ≤ k + 2))) z).trans
        (hWe_bd s hs (j + 0 + 1) (by omega) z)
    have hV1_bd : ∀ j ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ j (fun q => (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z‖ ≤ M_nu * B_Kd :=
      fun j hj z => (norm_iteratedFDeriv_fst_snd_le ((hVnl_bv.smooth s (hsub12 hs)).of_le (by exact_mod_cast hj)) z).1.trans
        (hVnl_bv.bound s (hsub12 hs) j hj z)
    have hV2_bd : ∀ j ≤ k + 1, ∀ z, ‖iteratedFDeriv ℝ j (fun q => (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z‖ ≤ M_nu * B_Kd :=
      fun j hj z => (norm_iteratedFDeriv_fst_snd_le ((hVnl_bv.smooth s (hsub12 hs)).of_le (by exact_mod_cast hj)) z).2.trans
        (hVnl_bv.bound s (hsub12 hs) j hj z)
    have hfun : picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s =
        fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
          partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) + F_src s q := funext (hrhs_eq s hs)
    rw [hfun]
    have hsm1 : ContDiff ℝ (k + 1 : ℕ) (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) :=
      hpx_sm.mul hV1_sm
    have hsm2 : ContDiff ℝ (k + 1 : ℕ) (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) :=
      hpy_sm.mul hV2_sm
    refine ⟨(hsm1.add hsm2).neg.add (hF_sm s hs), fun j hj z => ?_⟩
    have hD_rhs : iteratedFDeriv ℝ j (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
          partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) + F_src s q) z =
        -(iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z +
          iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z) +
        iteratedFDeriv ℝ j (F_src s) z := by
      have ha1 : iteratedFDeriv ℝ j (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) + F_src s q) z =
          iteratedFDeriv ℝ j (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2)) z +
          iteratedFDeriv ℝ j (F_src s) z :=
        iteratedFDeriv_add_apply ((hsm1.add hsm2).neg.contDiffAt.of_le (by exact_mod_cast hj))
          ((hF_sm s hs).contDiffAt.of_le (by exact_mod_cast hj))
      have ha2 : iteratedFDeriv ℝ j (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2)) z =
          -(iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z) :=
        iteratedFDeriv_neg_apply
      have ha3 : iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z =
          iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z +
          iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z :=
        iteratedFDeriv_add_apply (hsm1.contDiffAt.of_le (by exact_mod_cast hj))
          (hsm2.contDiffAt.of_le (by exact_mod_cast hj))
      rw [ha1, ha2, ha3]
    rw [hD_rhs]
    have hsum_ch : ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) * B_We * (M_nu * B_Kd) =
        (2 : ℝ) ^ j * B_We * (M_nu * B_Kd) := by
      simp_rw [← Finset.sum_mul]
      have h1 : ∑ l ∈ Finset.range (j + 1), (j.choose l : ℝ) = (2 : ℝ) ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [h1]
    have hm1 : ‖iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z‖ ≤
        (2 : ℝ) ^ j * B_We * (M_nu * B_Kd) :=
      (SQG.FinishAux.mul_iteratedFDeriv_le (hpx_sm.of_le (by exact_mod_cast hj))
        (hV1_sm.of_le (by exact_mod_cast hj)) (fun _ _ => hBWe) (fun _ _ => mul_nonneg hMnu hBKd_nn)
        (fun l hl p => hpx_bd l (by omega) p) (fun l hl p => hV1_bd l (by omega) p) z).trans_eq hsum_ch
    have hm2 : ‖iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z‖ ≤
        (2 : ℝ) ^ j * B_We * (M_nu * B_Kd) :=
      (SQG.FinishAux.mul_iteratedFDeriv_le (hpy_sm.of_le (by exact_mod_cast hj))
        (hV2_sm.of_le (by exact_mod_cast hj)) (fun _ _ => hBWe) (fun _ _ => mul_nonneg hMnu hBKd_nn)
        (fun l hl p => hpy_bd l (by omega) p) (fun l hl p => hV2_bd l (by omega) p) z).trans_eq hsum_ch
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 1) := pow_le_pow_right₀ one_le_two hj
    have h12 : ‖-(iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z +
        iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z)‖ ≤
        2 * (2 : ℝ) ^ (k + 1) * B_We * (M_nu * B_Kd) := by
      rw [norm_neg]
      calc ‖iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z +
            iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z‖
          ≤ (2 : ℝ) ^ j * B_We * (M_nu * B_Kd) + (2 : ℝ) ^ j * B_We * (M_nu * B_Kd) :=
            (norm_add_le _ _).trans (add_le_add hm1 hm2)
        _ = 2 * ((2 : ℝ) ^ j * B_We * (M_nu * B_Kd)) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ (k + 1) * B_We * (M_nu * B_Kd)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j hBWe) (by positivity)) two_pos.le
        _ = 2 * (2 : ℝ) ^ (k + 1) * B_We * (M_nu * B_Kd) := by ring
    exact (norm_add_le _ _).trans (add_le_add h12 (hF_bd s hs j hj z))
  -- Step 3: `HkPlaneLe k (picardRhs s) M_fk`!
  have hrhs_H : ∀ s ∈ Icc t₁ t₂, HkPlaneLe k (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s) M_fk := by
    intro s hs
    have hcs : clampIcc t₁ t₂ s ∈ Icc t₁ t₂ := clampIcc_mem ht12 s
    have hmap : Continuous (fun z : ℝ × ℝ => (clampIcc t₁ t₂ s, z)) := continuous_const.prodMk continuous_id
    have hc_v := hv_c.comp_continuous hmap fun _ => ⟨hcs, mem_univ _⟩
    have hw_H_raw := hCHm hc_v (hv_bd _ hcs) (hv_L2 _ hcs).1
    have hw_H : HkPlaneLe k (w_ext s) (C_Hm * M_0) := by
      refine ⟨hw_H_raw.1, fun j hj => ⟨(hw_H_raw.2 j hj).1, (hw_H_raw.2 j hj).2.trans ?_⟩⟩
      have hsq : C_Hm * √(∫ w, (v_ext s w) ^ 2) ≤ C_Hm * M_0 :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hM0, (hv_L2 _ hcs).2⟩) hCHm_nn
      exact pow_le_pow_left₀ (by positivity) hsq 2
    obtain ⟨hKd1_H, hKd2_H⟩ := hKd_H hd hBmoll_nn (mul_nonneg hCHm_nn hM0)
      ((hw_sm_bd s (hsub12 hs)).1.of_le (by simp))
      (fun i hi z => (hw_sm_bd s (hsub12 hs)).2 i (by omega) z) hw_H
    have hVnl_H : HkPlaneLe k (fun q => (picardVnl ϱ d ε ν t₁ t₂ v s q).1) (M_nu * M_K) ∧
        HkPlaneLe k (fun q => (picardVnl ϱ d ε ν t₁ t₂ v s q).2) (M_nu * M_K) := by
      have hscale : ∀ (f : ℝ × ℝ → ℝ), HkPlaneLe k f M_K →
          HkPlaneLe k (fun q => ν s * f q) (M_nu * M_K) := fun f hf => by
        refine ⟨contDiff_const.mul hf.1, fun j hj => ?_⟩
        have heq : ∀ z, ‖iteratedFDeriv ℝ j (fun q => ν s * f q) z‖ ^ 2 =
            (ν s) ^ 2 * ‖iteratedFDeriv ℝ j f z‖ ^ 2 := fun z => by
          have hsmul : iteratedFDeriv ℝ j (fun q => ν s * f q) z = ν s • iteratedFDeriv ℝ j f z :=
            iteratedFDeriv_const_smul_apply (a := ν s) (f := f) (hf.1.contDiffAt.of_le (by exact_mod_cast hj))
          rw [hsmul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        simp_rw [heq]
        refine ⟨(hf.2 j hj).1.const_mul _, ?_⟩
        rw [integral_const_mul, mul_pow]
        have hnu2 : (ν s) ^ 2 ≤ M_nu ^ 2 := by
          rw [← sq_abs (ν s)]; exact pow_le_pow_left₀ (abs_nonneg _) (hν_bd s (hsub12 hs)) 2
        exact mul_le_mul hnu2 (hf.2 j hj).2 (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      exact ⟨hscale _ hKd1_H, hscale _ hKd2_H⟩
    have hpx_sm : ContDiff ℝ k (partialX (W_e s)) := contDiff_partialX (n := k) ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2)))
    have hpy_sm : ContDiff ℝ k (partialY (W_e s)) := contDiff_partialY (n := k) ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : k + 1 ≤ k + 2)))
    have hpx_bd : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (partialX (W_e s)) z‖ ≤ B_We := fun i hi z =>
      (norm_iteratedFDeriv_Dxy_le 1 0 i ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i + 1 + 0 ≤ k + 2))) z).trans
        (hWe_bd s hs (i + 1 + 0) (by omega) z)
    have hpy_bd : ∀ i ≤ k, ∀ z, ‖iteratedFDeriv ℝ i (partialY (W_e s)) z‖ ≤ B_We := fun i hi z =>
      (norm_iteratedFDeriv_Dxy_le 0 1 i ((hWe_sm s hs).of_le (by exact_mod_cast (by omega : i + 0 + 1 ≤ k + 2))) z).trans
        (hWe_bd s hs (i + 0 + 1) (by omega) z)
    have hT1 := mul_HkPlaneLe_of_Ck_Hk hBWe (mul_nonneg hMnu (by dsimp [M_K]; positivity)) hpx_sm hpx_bd hVnl_H.1
    have hT2 := mul_HkPlaneLe_of_Ck_Hk hBWe (mul_nonneg hMnu (by dsimp [M_K]; positivity)) hpy_sm hpy_bd hVnl_H.2
    -- Combine `-(T1 + T2) + F_src` into `HkPlaneLe k _ M_fk`!
    set M_12 : ℝ := (4 : ℝ) ^ k * ((k : ℝ) + 1) * B_We * (M_nu * M_K)
    have hM12_nn : 0 ≤ M_12 := by dsimp [M_12, M_K]; positivity
    have hfun : picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s =
        fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
          partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) + F_src s q := funext (hrhs_eq s hs)
    rw [hfun]
    have hsm_all : ContDiff ℝ k (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
        partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) + F_src s q) :=
      ((hT1.1.add hT2.1).neg).add (hF_H s hs).1
    refine ⟨hsm_all, fun j hj => ?_⟩
    have hpt : ∀ z, ‖iteratedFDeriv ℝ j (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
          partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) + F_src s q) z‖ ^ 2 ≤
        4 * ‖iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z‖ ^ 2 +
        4 * ‖iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z‖ ^ 2 +
        2 * ‖iteratedFDeriv ℝ j (F_src s) z‖ ^ 2 := fun z => by
      have ha1 : iteratedFDeriv ℝ j (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) + F_src s q) z =
          iteratedFDeriv ℝ j (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2)) z +
          iteratedFDeriv ℝ j (F_src s) z :=
        iteratedFDeriv_add_apply ((hT1.1.add hT2.1).neg.contDiffAt.of_le (by exact_mod_cast hj))
          ((hF_H s hs).1.contDiffAt.of_le (by exact_mod_cast hj))
      have ha2 : iteratedFDeriv ℝ j (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2)) z =
          -(iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z) :=
        iteratedFDeriv_neg_apply
      have ha3 : iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
            partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z =
          iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z +
          iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z :=
        iteratedFDeriv_add_apply (hT1.1.contDiffAt.of_le (by exact_mod_cast hj))
          (hT2.1.contDiffAt.of_le (by exact_mod_cast hj))
      rw [ha1, ha2, ha3]
      set a := ‖iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z‖
      set b := ‖iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z‖
      set c := ‖iteratedFDeriv ℝ j (F_src s) z‖
      have htri : ‖-(iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z +
            iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z) +
          iteratedFDeriv ℝ j (F_src s) z‖ ≤ a + b + c :=
        (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact norm_add_le _ _) le_rfl)
      have hsq : (a + b + c) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 + 2 * c ^ 2 := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - c)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    have hdom1 : Integrable (fun z => 4 * ‖iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z‖ ^ 2) volume :=
      (hT1.2 j hj).1.const_mul 4
    have hdom2 : Integrable (fun z => 4 * ‖iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z‖ ^ 2) volume :=
      (hT2.2 j hj).1.const_mul 4
    have hdom3 : Integrable (fun z => 2 * ‖iteratedFDeriv ℝ j (F_src s) z‖ ^ 2) volume :=
      ((hF_H s hs).2 j hj).1.const_mul 2
    have hdom : Integrable (fun z =>
        (4 * ‖iteratedFDeriv ℝ j (fun q => partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1) z‖ ^ 2 +
        4 * ‖iteratedFDeriv ℝ j (fun q => partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) z‖ ^ 2) +
        2 * ‖iteratedFDeriv ℝ j (F_src s) z‖ ^ 2) volume :=
      (hdom1.add hdom2).add hdom3
    have hint : Integrable (fun z => ‖iteratedFDeriv ℝ j (fun q => -(partialX (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).1 +
        partialY (W_e s) q * (picardVnl ϱ d ε ν t₁ t₂ v s q).2) + F_src s q) z‖ ^ 2) volume :=
      hdom.mono' (((hsm_all.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
    have hadd1 := integral_add (hdom1.add hdom2) hdom3
    have hadd2 := integral_add hdom1 hdom2
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul]
    have h1 := (hT1.2 j hj).2
    have h2 := (hT2.2 j hj).2
    have h3 := ((hF_H s hs).2 j hj).2
    dsimp only [M_fk]
    nlinarith [mul_nonneg hM12_nn hMF]
  exact ⟨hVtot_bv, hrhs_c, fun s hs => (hrhs_sm_bd s hs).1, fun s hs => (hrhs_sm_bd s hs).2, hrhs_H⟩

/-- Generic `L²` a priori bound on `Icc t₁ t₂` from `weighted_transport_L2_energy` (`w ≡ 1`) +
`sqrt_integral_gronwall_le` + `linear_gronwall_Icc`! Used for BOTH Picard self-mapping AND
Picard `1/2`-contraction (AND later for the `ε_n → 0` Cauchy estimate in `GlobalSolve.lean`!). -/
theorem transport_L2_gronwall_Icc (ϱ : GevreyBump)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) {t0 t₁ t₂ M_chi B_V B_v M_v B_g M_g C_end : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2_le : t₂ ≤ t0)
    (hMchi : 0 ≤ M_chi) (hBV : 0 ≤ B_V) (hBv : 0 ≤ B_v) (hMv : 0 ≤ M_v)
    (hBg : 0 ≤ B_g) (hMg : 0 ≤ M_g) (hCend : 0 ≤ C_end)
    (hchi_bd : ∀ s ∈ Icc t₁ t₂, |Frame.chi M F s| ≤ M_chi)
    {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ 1 (V_bd s))
    (hV_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_bd a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hV_bd0 : ∀ s ∈ Icc t₁ t₂, ∀ z, ‖V_bd s z‖ ≤ B_V)
    (hV_bd1 : ∀ s ∈ Icc t₁ t₂, ∀ z, ‖fderiv ℝ (V_bd s) z‖ ≤ B_V)
    {v g : ℝ → ℝ × ℝ → ℝ}
    (hv_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hv_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (v a.1) a.2) (Icc t₁ t₂ ×ˢ univ))
    (hv_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |v s z| ≤ B_v ∧ ‖fderiv ℝ (v s) z‖ ≤ B_v)
    (hv_H1 : ∀ s ∈ Icc t₁ t₂, HkPlaneLe 1 (v s) M_v)
    (hv_end : ∫ z, (v t₂ z) ^ 2 ≤ C_end ^ 2)
    (hg_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => g a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hg_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |g s z| ≤ B_g)
    (hg_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => (g s z) ^ 2) volume ∧ ∫ z, (g s z) ^ 2 ≤ M_g ^ 2)
    (hpde : ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => v σ z)
        (-(fderiv ℝ (v s) z (affFieldCLM M F s z + V_bd s z)) + g s z) (Icc t₁ t₂) s) :
    ∀ t ∈ Icc t₁ t₂,
      √(∫ z, (v t z) ^ 2) ≤ (C_end + (t₂ - t₁) * M_g) * exp ((M_chi + B_V) * (t₂ - t₁)) := by
  obtain ⟨hE_c, hE_id⟩ := weighted_transport_L2_energy ϱ hold ht0_pos ht0_le ht1_nn ht12 ht2_le
    hBV hBv hMv hBg hMg (w := fun _ => (1 : ℝ)) (w' := fun _ => (0 : ℝ))
    (fun s _ => hasDerivWithinAt_const s (Icc t₁ t₂) (1 : ℝ)) continuousOn_const
    hV_sm hV_c0 hV_bd0 hV_bd1 hv_c0 hv_c1 hv_bd hv_H1 hg_c0 hg_bd hg_L2 hpde
  let N : ℝ → ℝ := fun s => √(∫ z, (v s z) ^ 2)
  have hN_c : ContinuousOn N (Icc t₁ t₂) := by
    refine ContinuousOn.sqrt ?_
    simpa only [one_mul] using hE_c
  have hN_nn : ∀ s ∈ Icc t₁ t₂, 0 ≤ N s := fun _ _ => Real.sqrt_nonneg _
  have hN_end : N t₂ ≤ C_end := Real.sqrt_le_iff.mpr ⟨hCend, hv_end⟩
  have hsq_ineq : ∀ t ∈ Icc t₁ t₂,
      (N t) ^ 2 ≤ (N t₂) ^ 2 + 2 * ∫ s in t..t₂, N s * ((M_chi + B_V) * N s + M_g) := by
    intro t ht
    obtain ⟨hR_ii, hE_eq⟩ := hE_id t ht
    have hNt_sq : (N t) ^ 2 = ∫ z, (v t z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hNt2_sq : (N t₂) ^ 2 = ∫ z, (v t₂ z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hpt : ∀ s ∈ Icc t t₂,
        -((0 + 2 * Frame.chi M F s * 1) * (∫ z, (v s z) ^ 2) +
          1 * (∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2) +
          2 * 1 * (∫ z, v s z * g s z)) ≤
        2 * N s * ((M_chi + B_V) * N s + M_g) := by
      intro s hs
      have hs12 : s ∈ Icc t₁ t₂ := ⟨ht.1.trans hs.1, hs.2⟩
      have hv_L2 : Integrable (fun z => (v s z) ^ 2) volume := by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using ((hv_H1 s hs12).2 0 (Nat.zero_le _)).1
      have hdiv_le : ∀ z, |partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z| ≤ 2 * B_V := fun z => by
        have h1 : |partialX (fun q => (V_bd s q).1) z| ≤ B_V := by
          have h := (norm_iteratedFDeriv_fst_snd_le (hV_sm s hs12) z).1
          rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h
          have hp : |fderiv ℝ (fun q => (V_bd s q).1) z (1, 0)| ≤ ‖fderiv ℝ (fun q => (V_bd s q).1) z‖ := by
            rw [← Real.norm_eq_abs]
            exact ((fderiv ℝ (fun q => (V_bd s q).1) z).le_opNorm (1, 0)).trans (by simp [Prod.norm_def])
          exact hp.trans (h.trans (hV_bd1 s hs12 z))
        have h2 : |partialY (fun q => (V_bd s q).2) z| ≤ B_V := by
          have h := (norm_iteratedFDeriv_fst_snd_le (hV_sm s hs12) z).2
          rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h
          have hp : |fderiv ℝ (fun q => (V_bd s q).2) z (0, 1)| ≤ ‖fderiv ℝ (fun q => (V_bd s q).2) z‖ := by
            rw [← Real.norm_eq_abs]
            exact ((fderiv ℝ (fun q => (V_bd s q).2) z).le_opNorm (0, 1)).trans (by simp [Prod.norm_def])
          exact hp.trans (h.trans (hV_bd1 s hs12 z))
        exact (abs_add_le _ _).trans (by linarith)
      have hdiv_int : |∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2| ≤
          2 * B_V * ∫ z, (v s z) ^ 2 := by
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom := hv_L2.const_mul (2 * B_V)
        have hc_div : Continuous (fun z => partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) :=
          (contDiff_partialX (n := 0) ((ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp (hV_sm s hs12))).continuous.add
            (contDiff_partialY (n := 0) ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp (hV_sm s hs12))).continuous
        have hint_n : Integrable (fun z => ‖(partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2‖) volume :=
          hdom.mono' ((hc_div.mul ((hv_H1 s hs12).1.continuous.pow 2)).norm).aestronglyMeasurable
            (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v s z))]
              exact mul_le_mul_of_nonneg_right (hdiv_le z) (sq_nonneg _))
        calc ∫ z, ‖(partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2‖
            ≤ ∫ z, (2 * B_V) * (v s z) ^ 2 := integral_mono hint_n hdom fun z => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v s z))]
              exact mul_le_mul_of_nonneg_right (hdiv_le z) (sq_nonneg _)
          _ = 2 * B_V * ∫ z, (v s z) ^ 2 := integral_const_mul _ _
      have hg_s_c : Continuous (g s) := by
        have hmap : Continuous (fun z : ℝ × ℝ => (s, z)) := continuous_const.prodMk continuous_id
        exact hg_c0.comp_continuous hmap fun _ => ⟨hs12, mem_univ _⟩
      have hcs_vg : |∫ z, v s z * g s z| ≤ N s * M_g := by
        have h1 := abs_integral_mul_le_L2 (hv_H1 s hs12).1.continuous.aestronglyMeasurable
          hg_s_c.aestronglyMeasurable hv_L2 (hg_L2 s hs12).1
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hMg, (hg_L2 s hs12).2⟩) (Real.sqrt_nonneg _))
      have hNs_sq : (N s) ^ 2 = ∫ z, (v s z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      have hchi_term : -(2 * Frame.chi M F s * ∫ z, (v s z) ^ 2) ≤ 2 * M_chi * ∫ z, (v s z) ^ 2 := by
        have h1 := (neg_le_abs (Frame.chi M F s)).trans (hchi_bd s hs12)
        have h2 : 0 ≤ ∫ z, (v s z) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        nlinarith
      have hdiv_term : -(∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2) ≤
          2 * B_V * ∫ z, (v s z) ^ 2 := (neg_le_abs _).trans hdiv_int
      have hvg_term : -(2 * ∫ z, v s z * g s z) ≤ 2 * (N s * M_g) := by linarith [neg_le_abs (∫ z, v s z * g s z)]
      rw [← hNs_sq] at hchi_term hdiv_term ⊢
      linarith
    have hU_ii : IntervalIntegrable (fun s => 2 * N s * ((M_chi + B_V) * N s + M_g)) volume t t₂ :=
      (((continuousOn_const.mul hN_c).mul ((continuousOn_const.mul hN_c).add continuousOn_const)).mono
        (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
    have hsub : (N t) ^ 2 - (N t₂) ^ 2 = ∫ s in t..t₂, -(
        (0 + 2 * Frame.chi M F s * 1) * (∫ z, (v s z) ^ 2) +
        1 * (∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2) +
        2 * 1 * (∫ z, v s z * g s z)) := by
      rw [intervalIntegral.integral_neg, hNt_sq, hNt2_sq]
      dsimp only at hE_eq
      rw [one_mul, one_mul] at hE_eq
      linarith
    have hint_le := intervalIntegral.integral_mono_on ht.2 hR_ii.neg hU_ii hpt
    dsimp only [Pi.neg_apply] at hint_le
    rw [← hsub] at hint_le
    rw [← intervalIntegral.integral_const_mul]
    have heq_rhs : (fun s => 2 * (N s * ((M_chi + B_V) * N s + M_g))) =
        fun s => 2 * N s * ((M_chi + B_V) * N s + M_g) := funext fun s => by ring
    rw [heq_rhs]; linarith
  have hlin := sqrt_integral_gronwall_le ht12 (Real.sqrt_nonneg _) hN_c hN_nn
    ((continuousOn_const.mul hN_c).add continuousOn_const)
    (fun s hs => add_nonneg (mul_nonneg (add_nonneg hMchi hBV) (hN_nn s hs)) hMg) hsq_ineq
  exact linear_gronwall_Icc ht12 hCend (add_nonneg hMchi hBV) hMg hN_c hN_nn hN_end hlin

/-- Elementary bound `exp x ≤ 3 / 2` for `x ≤ 1 / 4`. -/
private lemma exp_le_three_halves_of_le_quarter {x : ℝ} (hx : x ≤ 1 / 4) : exp x ≤ 3 / 2 := by
  have h1 : 1 - x ≤ exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have hexp_pos : 0 < exp x := exp_pos x
  rw [Real.exp_neg] at h1
  have h2 : exp x ≤ 1 / (1 - x) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hexp_pos.le
    rw [mul_inv_cancel₀ hexp_pos.ne'] at hmul
    exact (le_div_iff₀ hpos).mpr hmul
  have h3 : 1 / (1 - x) ≤ 1 / (3 / 4 : ℝ) := one_div_le_one_div_of_le (by norm_num) (by linarith)
  exact h2.trans (h3.trans (by norm_num))

/-- `L²` bound for `ν_s • Kd ϱ d (mollifyAux ϱ ε v_s)`. -/
private lemma picard_Vnl_L2_le (ϱ : GevreyBump) {C_cz d ε M_nu B_v M_v : ℝ}
    (hCcz_pos : 0 < C_cz)
    (hCZ : ∀ (d : ℝ) (u : ℝ × ℝ → ℝ), 0 < d → ContDiff ℝ 1 u →
      (∃ B, ∀ z, |u z| ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) → Integrable (fun z => (u z) ^ 2) volume →
      Integrable (fun z => ‖Kd ϱ d u z‖ ^ 2) volume ∧ ∫ z, ‖Kd ϱ d u z‖ ^ 2 ≤ C_cz * ∫ z, (u z) ^ 2)
    (hd : 0 < d) (hε : 0 < ε) (_hMnu : 0 ≤ M_nu) (hBv : 0 ≤ B_v) (_hMv : 0 ≤ M_v)
    {ν_s : ℝ} (hν : |ν_s| ≤ M_nu)
    {v_s : ℝ × ℝ → ℝ} (hv_c : Continuous v_s) (hv_bd : ∀ z, |v_s z| ≤ B_v)
    (hv_L2 : Integrable (fun z => (v_s z) ^ 2) volume ∧ ∫ z, (v_s z) ^ 2 ≤ M_v ^ 2) :
    Integrable (fun z => ‖ν_s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε v_s) z‖ ^ 2) volume ∧
    ∫ z, ‖ν_s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε v_s) z‖ ^ 2 ≤ (M_nu * √C_cz * M_v) ^ 2 := by
  obtain ⟨CK, _, hsm_bd⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
  obtain ⟨hJ_sm, hJ_bd⟩ := hsm_bd hε hBv hv_c hv_bd
  obtain ⟨hJ_L2_int, hJ_L2_le⟩ := mollifyAux_L2_le ϱ hε hv_c hv_bd hv_L2.1
  have hJ_c1_bd : ∃ B', ∀ z, |SQG.FinishAux.mollifyAux ϱ ε v_s z| ≤ B' ∧
      ‖fderiv ℝ (SQG.FinishAux.mollifyAux ϱ ε v_s) z‖ ≤ B' :=
    ⟨max (CK 0 * (ε⁻¹ ^ 0) * B_v) (CK 1 * (ε⁻¹ ^ 1) * B_v), fun z =>
      ⟨le_trans (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJ_bd 0 z) (le_max_left _ _),
       le_trans (by simpa [norm_iteratedFDeriv_one] using hJ_bd 1 z) (le_max_right _ _)⟩⟩
  obtain ⟨hCZ_int, hCZ_le⟩ := hCZ d (SQG.FinishAux.mollifyAux ϱ ε v_s) hd (hJ_sm.of_le (by simp)) hJ_c1_bd hJ_L2_int
  have heq : (fun z => ‖ν_s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε v_s) z‖ ^ 2) =
      fun z => (ν_s) ^ 2 * ‖Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε v_s) z‖ ^ 2 := funext fun z => by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq]
  refine ⟨hCZ_int.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hnu2 : (ν_s) ^ 2 ≤ M_nu ^ 2 := by
    rw [← sq_abs ν_s]; exact pow_le_pow_left₀ (abs_nonneg _) hν 2
  calc (ν_s) ^ 2 * ∫ z, ‖Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε v_s) z‖ ^ 2
      ≤ M_nu ^ 2 * (C_cz * ∫ z, (SQG.FinishAux.mollifyAux ϱ ε v_s z) ^ 2) :=
        mul_le_mul hnu2 hCZ_le (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
    _ ≤ M_nu ^ 2 * (C_cz * M_v ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJ_L2_le.trans hv_L2.2) hCcz_pos.le) (sq_nonneg _)
    _ = (M_nu * √C_cz * M_v) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hCcz_pos.le]; ring

/-- Single-step Picard map regularity, `C^r`/`H^r` bounds, exact PDE, and `M_0`-ball invariance! -/
private lemma picard_step_map (ϱ : GevreyBump)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0)
    {t0 t₁ t₂ d ε M_nu M_chi C_cz B_Vbg3 B_We4 M_F0 M_end0 B_V3 M_0 B_Vr B_fr M_fr B_Φr B_end_r M_end_r : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht12 : t₁ < t₂) (ht2_le : t₂ ≤ t0)
    (hd : 2 ≤ d) (hε : 0 < ε) (hMnu : 0 ≤ M_nu) (hMchi : 0 ≤ M_chi) (hCcz_pos : 0 < C_cz)
    (hBWe4 : 0 ≤ B_We4) (hMF0 : 0 ≤ M_F0) (hMend0 : 0 ≤ M_end0) (hBV3 : 0 ≤ B_V3)
    (hBfr : 0 ≤ B_fr) (hMfr : 0 ≤ M_fr) (hBΦr : 1 ≤ B_Φr) (hBend_r : 0 ≤ B_end_r) (hMend_r : 0 ≤ M_end_r)
    (hM0_eq : M_0 = 2 * (M_end0 + 1))
    (hCZ : ∀ (d : ℝ) (u : ℝ × ℝ → ℝ), 0 < d → ContDiff ℝ 1 u →
      (∃ B, ∀ z, |u z| ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) → Integrable (fun z => (u z) ^ 2) volume →
      Integrable (fun z => ‖Kd ϱ d u z‖ ^ 2) volume ∧ ∫ z, ‖Kd ϱ d u z‖ ^ 2 ≤ C_cz * ∫ z, (u z) ^ 2)
    (hchi_bd : ∀ s ∈ Icc 0 t0, |Frame.chi M F s| ≤ M_chi)
    (hdt_exp : (M_chi + B_V3) * (t₂ - t₁) ≤ 1 / 4)
    (hdt_self : (t₂ - t₁) * (B_We4 * M_nu * √C_cz * M_0 + M_F0) ≤ 1 / 4)
    {r : ℕ} (hr : 4 ≤ r)
    {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src v : ℝ → ℝ × ℝ → ℝ} {u_end : ℝ × ℝ → ℝ}
    (hν_bd : ∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu)
    (hVbg3 : BoundedVel t0 3 B_Vbg3 V_bg)
    (hWe_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ (r + 2 : ℕ) (W_e s))
    (hWe_bd4 : ∀ s ∈ Icc 0 t0, ∀ j ≤ 4, ∀ z, ‖iteratedFDeriv ℝ j (W_e s) z‖ ≤ B_We4)
    (hF_sm : ∀ s ∈ Icc 0 t0, ContDiff ℝ (r + 1 : ℕ) (F_src s))
    (hF_H2 : ∀ s ∈ Icc 0 t0, HkPlaneLe 2 (F_src s) M_F0)
    (hu_sm : ContDiff ℝ (r + 1 : ℕ) u_end)
    (hu_bdr : ∀ j ≤ r + 1, ∀ z, ‖iteratedFDeriv ℝ j u_end z‖ ≤ B_end_r)
    (hu_H2 : HkPlaneLe 2 u_end M_end0) (hu_Hr : HkPlaneLe r u_end M_end_r)
    {B_v : ℝ} (hBv : 0 ≤ B_v)
    (hv_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hv_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |v s z| ≤ B_v)
    (hv_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => (v s z) ^ 2) volume ∧ ∫ z, (v s z) ^ 2 ≤ M_0 ^ 2)
    (hVtot3 : BoundedVel t0 3 B_V3 (picardVtot ϱ d ε ν V_bg t₁ t₂ v))
    (hVtot_r : BoundedVel t0 (r + 1) B_Vr (picardVtot ϱ d ε ν V_bg t₁ t₂ v))
    (hΦ_bd : ∀ s ∈ Icc 0 t0, ∀ t ∈ Icc 0 t0, ∀ j, 1 ≤ j → j ≤ r + 1 → ∀ p,
      ‖iteratedFDeriv ℝ j (fun q => affFlow M F (picardVtot ϱ d ε ν V_bg t₁ t₂ v) t0 s t q) p‖ ≤ B_Φr)
    (hrhs_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => picardRhs ϱ d ε ν W_e F_src t₁ t₂ v a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hrhs_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (r + 1 : ℕ) (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s))
    (hrhs_bd : ∀ s ∈ Icc t₁ t₂, ∀ j ≤ r + 1, ∀ z, ‖iteratedFDeriv ℝ j (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s) z‖ ≤ B_fr)
    (hrhs_H : ∀ s ∈ Icc t₁ t₂, HkPlaneLe r (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s) M_fr) :
    let w := solveInhomTransport M F (picardVtot ϱ d ε ν V_bg t₁ t₂ v) (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v) t0 t₂ u_end
    let B_Hr : ℝ := max B_end_r ((((r + 1).factorial : ℝ) * B_Φr ^ (r + 1) * ((r : ℝ) + 2)) * (B_end_r + (t₂ - t₁) * B_fr))
    let M_Hr : ℝ := max M_end_r ((2 * √(2 * B_Φr ^ 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) * B_Φr ^ r) * (M_end_r + (t₂ - t₁) * M_fr))
    w t₂ = u_end ∧
    (∀ t ∈ Icc t₁ t₂, ContDiff ℝ r (w t) ∧ ∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j (w t) z‖ ≤ B_Hr) ∧
    (∀ j ≤ r - 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (w a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) ∧
    (∀ t ∈ Icc t₁ t₂, HkPlaneLe r (w t) M_Hr) ∧
    (∀ s ∈ Icc t₁ t₂, ∀ z, HasDerivWithinAt (fun σ => w σ z)
      (-(fderiv ℝ (w s) z (affFieldCLM M F s z + V_bg s z +
          ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z)) -
        fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z) + F_src s z) (Icc t₁ t₂) s) ∧
    (∀ t ∈ Icc t₁ t₂, Integrable (fun z => (w t z) ^ 2) volume ∧ ∫ z, (w t z) ^ 2 ≤ M_0 ^ 2) := by
  intro w B_Hr M_Hr
  have hM0_nn : 0 ≤ M_0 := by rw [hM0_eq]; linarith
  have hBHr_nn : 0 ≤ B_Hr := le_max_of_le_left hBend_r
  have hMHr_nn : 0 ≤ M_Hr := le_max_of_le_left hMend_r
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  obtain ⟨hw_end, hw_C, hw_jc, hw_H, hw_pde, _⟩ := solveInhomTransport_spec hold ht0_pos ht0_le
    ht1_nn ht12 ht2_le hBΦr hBend_r hBfr hMend_r hMfr (by omega : 2 ≤ r)
    hVtot_r hΦ_bd hrhs_c hrhs_sm hrhs_bd hrhs_H hu_sm hu_bdr hu_Hr
  have hw_pde' : ∀ s ∈ Icc t₁ t₂, ∀ z, HasDerivWithinAt (fun σ => w σ z)
      (-(fderiv ℝ (w s) z (affFieldCLM M F s z + V_bg s z +
          ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z)) -
        fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z) + F_src s z) (Icc t₁ t₂) s := by
    intro s hs z
    have h := hw_pde s hs z
    have heq : -(fderiv ℝ (w s) z (affFieldCLM M F s z + picardVtot ϱ d ε ν V_bg t₁ t₂ v s z)) +
        picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s z =
        -(fderiv ℝ (w s) z (affFieldCLM M F s z + V_bg s z +
            ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z)) -
          fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z) + F_src s z := by
      dsimp only [picardVtot, picardRhs, picardVnl]
      rw [clampIcc_eq_self hs, add_assoc]; ring
    rwa [heq] at h
  have hw_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => w a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
      (hw_jc 0 (Nat.zero_le _))).congr fun a _ => by dsimp only [w]; simp [iteratedFDeriv_zero_apply]
  have hw_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (w a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have h1 := hw_jc 1 (by omega)
    have heq : (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (w a.1) a.2) =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) ∘
          (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (w a.1) a.2) := by
      funext a; apply ContinuousLinearMap.ext; intro q; simp
    rw [heq]; exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn h1
  have hw_L2_end : ∫ z, (w t₂ z) ^ 2 ≤ M_end0 ^ 2 := by
    change ∫ z, (solveInhomTransport M F (picardVtot ϱ d ε ν V_bg t₁ t₂ v)
      (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v) t0 t₂ u_end t₂ z) ^ 2 ≤ M_end0 ^ 2
    rw [hw_end]
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using (hu_H2.2 0 (Nat.zero_le _)).2
  have hrhs_L2_tight : ∀ s ∈ Icc t₁ t₂,
      Integrable (fun z => (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s z) ^ 2) volume ∧
      ∫ z, (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s z) ^ 2 ≤ (B_We4 * M_nu * √C_cz * M_0 + M_F0) ^ 2 := by
    intro s hs
    have hmap : Continuous (fun z : ℝ × ℝ => (s, z)) := continuous_const.prodMk continuous_id
    have hv_sc := hv_c.comp_continuous hmap fun _ => ⟨hs, mem_univ _⟩
    obtain ⟨hV_L2_int, hV_L2_le⟩ := picard_Vnl_L2_le ϱ hCcz_pos hCZ (show (0 : ℝ) < d by linarith) hε hMnu hBv hM0_nn
      (hν_bd s (hsub12 hs)) hv_sc (hv_bd s hs) (hv_L2 s hs)
    have hF0_L2 : Integrable (fun z => (F_src s z) ^ 2) volume ∧ ∫ z, (F_src s z) ^ 2 ≤ M_F0 ^ 2 := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using (hF_H2 s (hsub12 hs)).2 0 (Nat.zero_le _)
    have hT1_pt : ∀ z, |fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)| ≤
        B_We4 * ‖ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z‖ := fun z => by
      dsimp only [picardVnl]; rw [clampIcc_eq_self hs, ← Real.norm_eq_abs]
      have hfd : ‖fderiv ℝ (W_e s) z‖ ≤ B_We4 := by
        simpa [norm_iteratedFDeriv_one] using hWe_bd4 s (hsub12 hs) 1 (by omega) z
      exact ((fderiv ℝ (W_e s) z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hfd (norm_nonneg _))
    have hT1_c : Continuous (fun z => fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)) :=
      (((hWe_sm s (hsub12 hs)).of_le (by exact_mod_cast (by omega : 1 ≤ r + 2))).fderiv_right
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous.clm_apply
        (((hVtot3.smooth s (hsub12 hs)).continuous.sub (hVbg3.smooth s (hsub12 hs)).continuous).congr fun z => by
          dsimp [picardVtot]; abel)
    have hT1_L2 : Integrable (fun z => (fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)) ^ 2) volume ∧
        ∫ z, (fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)) ^ 2 ≤ (B_We4 * M_nu * √C_cz * M_0) ^ 2 := by
      have hpt2 : ∀ z, (fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)) ^ 2 ≤
          B_We4 ^ 2 * ‖ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z‖ ^ 2 := fun z => by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hT1_pt z) 2
      have hint : Integrable (fun z => (fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)) ^ 2) volume :=
        (hV_L2_int.const_mul (B_We4 ^ 2)).mono' (hT1_c.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt2 z)
      refine ⟨hint, (integral_mono hint (hV_L2_int.const_mul _) hpt2).trans ?_⟩
      rw [integral_const_mul]
      calc B_We4 ^ 2 * ∫ z, ‖ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z‖ ^ 2
          ≤ B_We4 ^ 2 * (M_nu * √C_cz * M_0) ^ 2 := mul_le_mul_of_nonneg_left hV_L2_le (sq_nonneg _)
        _ = (B_We4 * M_nu * √C_cz * M_0) ^ 2 := by ring
    have hint_rhs : Integrable (fun z => (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s z) ^ 2) volume := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using ((hrhs_H s hs).2 0 (Nat.zero_le _)).1
    refine ⟨hint_rhs, ?_⟩
    have hcs := abs_integral_mul_le_L2 hT1_c.aestronglyMeasurable (hF_sm s (hsub12 hs)).continuous.aestronglyMeasurable
      hT1_L2.1 hF0_L2.1
    have hcross_int : Integrable (fun z => fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z) * F_src s z) volume :=
      ((hT1_L2.1.add hF0_L2.1).const_mul (1 / 2)).mono'
        (hT1_c.mul (hF_sm s (hsub12 hs)).continuous).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)| - |F_src s z|),
            sq_abs (fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)), sq_abs (F_src s z)])
    have hexp : (fun z => (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v s z) ^ 2) =
        fun z => ((fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)) ^ 2 + (F_src s z) ^ 2) +
          (-2) * (fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z) * F_src s z) :=
      funext fun z => by dsimp only [picardRhs]; ring
    rw [hexp]
    have hadd1 := integral_add (hT1_L2.1.add hF0_L2.1) (hcross_int.const_mul (-2))
    have hadd2 := integral_add hT1_L2.1 hF0_L2.1
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul]
    have hA : √(∫ z, (fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z)) ^ 2) ≤ B_We4 * M_nu * √C_cz * M_0 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hT1_L2.2⟩
    have hB : √(∫ z, (F_src s z) ^ 2) ≤ M_F0 := Real.sqrt_le_iff.mpr ⟨hMF0, hF0_L2.2⟩
    have hprod : |∫ z, fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z) * F_src s z| ≤
        (B_We4 * M_nu * √C_cz * M_0) * M_F0 :=
      hcs.trans (mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity))
    have hneg := neg_le_abs (∫ z, fderiv ℝ (W_e s) z (picardVnl ϱ d ε ν t₁ t₂ v s z) * F_src s z)
    nlinarith [hT1_L2.2, hF0_L2.2]
  have hL2_gron := transport_L2_gronwall_Icc ϱ hold ht0_pos ht0_le ht1_nn ht12.le ht2_le
    hMchi hBV3 hBHr_nn hMHr_nn hBfr (by positivity : 0 ≤ B_We4 * M_nu * √C_cz * M_0 + M_F0) hMend0
    (fun s hs => hchi_bd s (hsub12 hs))
    (fun s hs => (hVtot3.smooth s (hsub12 hs)).of_le (by norm_num))
    (hVtot3.continuousOn.mono (Set.prod_mono hsub12 Subset.rfl))
    (fun s hs z => hVtot3.norm_le (hsub12 hs) z)
    (fun s hs z => hVtot3.fderiv_norm_le (by omega) (hsub12 hs) z)
    hw_c0 hw_c1
    (fun s hs z => ⟨le_trans (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hw_C s hs).2 0 (Nat.zero_le _) z) (le_max_right _ _),
      le_trans (by simpa [norm_iteratedFDeriv_one] using (hw_C s hs).2 1 (by omega) z) (le_max_right _ _)⟩)
    (fun s hs => ⟨(hw_H s hs).1.of_le (by exact_mod_cast (by omega : 1 ≤ r)),
      fun j hj => ⟨((hw_H s hs).2 j (by omega)).1,
        ((hw_H s hs).2 j (by omega)).2.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2)⟩⟩)
    hw_L2_end hrhs_c
    (fun s hs z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hrhs_bd s hs 0 (Nat.zero_le _) z)
    hrhs_L2_tight hw_pde
  refine ⟨hw_end,
    fun t ht => ⟨(hw_C t ht).1, fun j hj z => ((hw_C t ht).2 j hj z).trans (le_max_right _ _)⟩,
    hw_jc,
    fun t ht => ⟨(hw_H t ht).1, fun j hj => ⟨((hw_H t ht).2 j hj).1,
      ((hw_H t ht).2 j hj).2.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2)⟩⟩,
    hw_pde', fun t ht => ?_⟩
  have hint_t : Integrable (fun z => (w t z) ^ 2) volume := by
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using ((hw_H t ht).2 0 (Nat.zero_le _)).1
  refine ⟨hint_t, ?_⟩
  have hsqrt_le : √(∫ z, (w t z) ^ 2) ≤ M_0 := by
    have h1 := hL2_gron t ht
    have hexp : exp ((M_chi + B_V3) * (t₂ - t₁)) ≤ 3 / 2 := exp_le_three_halves_of_le_quarter hdt_exp
    have h2 : (M_end0 + (t₂ - t₁) * (B_We4 * M_nu * √C_cz * M_0 + M_F0)) * exp ((M_chi + B_V3) * (t₂ - t₁)) ≤
        (M_end0 + 1 / 4) * (3 / 2) :=
      mul_le_mul (by linarith) hexp (exp_pos _).le (by linarith)
    exact h1.trans (h2.trans (by rw [hM0_eq]; linarith))
  calc ∫ z, (w t z) ^ 2 = (√(∫ z, (w t z) ^ 2)) ^ 2 := (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
    _ ≤ M_0 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2

/-- Single contraction step for two Picard solutions `w₁, w₂` driven by `v₁, v₂`! -/
private lemma picard_contr_step (ϱ : GevreyBump)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0)
    {t0 t₁ t₂ d ε M_nu M_chi C_cz B_We4 B_V3 B_grad B_Hr M_Hr D : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2_le : t₂ ≤ t0)
    (hd : 2 ≤ d) (hε : 0 < ε) (hMnu : 0 ≤ M_nu) (hMchi : 0 ≤ M_chi) (hCcz_pos : 0 < C_cz)
    (hBWe4 : 0 ≤ B_We4) (hBV3 : 0 ≤ B_V3) (hBgrad : 0 ≤ B_grad) (hBHr : 0 ≤ B_Hr) (hMHr : 0 ≤ M_Hr) (hD : 0 ≤ D)
    (hCZ : ∀ (d : ℝ) (u : ℝ × ℝ → ℝ), 0 < d → ContDiff ℝ 1 u →
      (∃ B, ∀ z, |u z| ≤ B ∧ ‖fderiv ℝ u z‖ ≤ B) → Integrable (fun z => (u z) ^ 2) volume →
      Integrable (fun z => ‖Kd ϱ d u z‖ ^ 2) volume ∧ ∫ z, ‖Kd ϱ d u z‖ ^ 2 ≤ C_cz * ∫ z, (u z) ^ 2)
    (hchi_bd : ∀ s ∈ Icc 0 t0, |Frame.chi M F s| ≤ M_chi)
    (hdt_exp : (M_chi + B_V3) * (t₂ - t₁) ≤ 1 / 4)
    (hdt_contr : (t₂ - t₁) * ((B_grad + B_We4) * M_nu * √C_cz) * (3 / 2) ≤ 1 / 2)
    {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src v₁ v₂ w₁ w₂ : ℝ → ℝ × ℝ → ℝ}
    (hν_c : ContinuousOn ν (Icc 0 t0)) (hν_bd : ∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu)
    (hWe_jc1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (W_e a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (hWe_bd1 : ∀ s ∈ Icc 0 t0, ∀ z, ‖iteratedFDeriv ℝ 1 (W_e s) z‖ ≤ B_We4)
    (hv1_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v₁ a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hv2_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v₂ a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hv1_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |v₁ s z| ≤ B_Hr)
    (hv2_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |v₂ s z| ≤ B_Hr)
    (hΔv_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => (v₁ s z - v₂ s z) ^ 2) volume ∧ ∫ z, (v₁ s z - v₂ s z) ^ 2 ≤ D ^ 2)
    (hVtot3 : BoundedVel t0 3 B_V3 (picardVtot ϱ d ε ν V_bg t₁ t₂ v₁))
    (hw_end : w₁ t₂ = w₂ t₂)
    (hw1_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ 1 (w₁ s)) (hw2_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ 1 (w₂ s))
    (hw1_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => w₁ a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hw2_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => w₂ a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hw1_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (w₁ a.1) a.2) (Icc t₁ t₂ ×ˢ univ))
    (hw2_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (w₂ a.1) a.2) (Icc t₁ t₂ ×ˢ univ))
    (hw1_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |w₁ s z| ≤ B_Hr ∧ ‖fderiv ℝ (w₁ s) z‖ ≤ B_Hr)
    (hw2_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |w₂ s z| ≤ B_Hr ∧ ‖fderiv ℝ (w₂ s) z‖ ≤ B_Hr)
    (hw2_grad : ∀ s ∈ Icc t₁ t₂, ∀ z, ‖fderiv ℝ (w₂ s) z‖ ≤ B_grad)
    (hw1_H1 : ∀ s ∈ Icc t₁ t₂, HkPlaneLe 1 (w₁ s) M_Hr)
    (hw2_H1 : ∀ s ∈ Icc t₁ t₂, HkPlaneLe 1 (w₂ s) M_Hr)
    (hw1_pde : ∀ s ∈ Icc t₁ t₂, ∀ z, HasDerivWithinAt (fun σ => w₁ σ z)
      (-(fderiv ℝ (w₁ s) z (affFieldCLM M F s z + V_bg s z +
          ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₁ s)) z)) -
        fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₁ s)) z) + F_src s z) (Icc t₁ t₂) s)
    (hw2_pde : ∀ s ∈ Icc t₁ t₂, ∀ z, HasDerivWithinAt (fun σ => w₂ σ z)
      (-(fderiv ℝ (w₂ s) z (affFieldCLM M F s z + V_bg s z +
          ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₂ s)) z)) -
        fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₂ s)) z) + F_src s z) (Icc t₁ t₂) s) :
    ∀ t ∈ Icc t₁ t₂, ∫ z, (w₁ t z - w₂ t z) ^ 2 ≤ ((1 / 2 : ℝ) * D) ^ 2 := by
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  let Δv : ℝ → ℝ × ℝ → ℝ := fun s z => v₁ s z - v₂ s z
  let Δw : ℝ → ℝ × ℝ → ℝ := fun s z => w₁ s z - w₂ s z
  let V_diff : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (Δv s)) z
  let g_diff : ℝ → ℝ × ℝ → ℝ := fun s z => -(fderiv ℝ (w₂ s) z (V_diff s z) + fderiv ℝ (W_e s) z (V_diff s z))
  have hVnl_lin : ∀ s ∈ Icc t₁ t₂, ∀ z,
      ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₁ s)) z -
      ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₂ s)) z = V_diff s z := by
    intro s hs z
    have hmap : Continuous (fun q : ℝ × ℝ => (s, q)) := continuous_const.prodMk continuous_id
    have hv1_sc : Continuous (v₁ s) := hv1_c.comp_continuous hmap fun _ => ⟨hs, mem_univ _⟩
    have hv2_sc : Continuous (v₂ s) := hv2_c.comp_continuous hmap fun _ => ⟨hs, mem_univ _⟩
    obtain ⟨CK, _, hsm_bd⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
    obtain ⟨hJ1_sm, hJ1_bd⟩ := hsm_bd hε hBHr hv1_sc (hv1_bd s hs)
    obtain ⟨hJ2_sm, hJ2_bd⟩ := hsm_bd hε hBHr hv2_sc (hv2_bd s hs)
    let B1 : ℝ := max (CK 0 * (ε⁻¹ ^ 0) * B_Hr) (CK 1 * (ε⁻¹ ^ 1) * B_Hr)
    have hB1_nn : 0 ≤ B1 := le_max_of_le_left ((norm_nonneg _).trans (hJ1_bd 0 (0, 0)))
    have hmoll_sub : SQG.FinishAux.mollifyAux ϱ ε (Δv s) =
        fun q => SQG.FinishAux.mollifyAux ϱ ε (v₁ s) q - SQG.FinishAux.mollifyAux ϱ ε (v₂ s) q := funext fun q =>
      SQG.FinishAux.mollifyAux_sub ϱ hε hv1_sc hv2_sc ⟨B_Hr, hv1_bd s hs⟩ ⟨B_Hr, hv2_bd s hs⟩ q
    dsimp only [V_diff]
    rw [hmoll_sub, Kd_sub ϱ (show (0 : ℝ) < d by linarith) hB1_nn hB1_nn (hJ1_sm.of_le (by simp)) (hJ2_sm.of_le (by simp))
      (fun q => ⟨le_trans (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJ1_bd 0 q) (le_max_left _ _),
        le_trans (by simpa [norm_iteratedFDeriv_one] using hJ1_bd 1 q) (le_max_right _ _)⟩)
      (fun q => ⟨le_trans (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJ2_bd 0 q) (le_max_left _ _),
        le_trans (by simpa [norm_iteratedFDeriv_one] using hJ2_bd 1 q) (le_max_right _ _)⟩) z, smul_sub]
  have hΔw_pde : ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => Δw σ z)
        (-(fderiv ℝ (Δw s) z (affFieldCLM M F s z + picardVtot ϱ d ε ν V_bg t₁ t₂ v₁ s z)) + g_diff s z)
        (Icc t₁ t₂) s := by
    intro s hs z
    have hsub := (hw1_pde s hs z).sub (hw2_pde s hs z)
    have hfd_sub : fderiv ℝ (Δw s) z = fderiv ℝ (w₁ s) z - fderiv ℝ (w₂ s) z :=
      ((hw1_sm s hs).differentiable one_ne_zero z |>.hasFDerivAt.sub
        ((hw2_sm s hs).differentiable one_ne_zero z |>.hasFDerivAt)).fderiv
    have heq_rhs :
        (-(fderiv ℝ (w₁ s) z (affFieldCLM M F s z + V_bg s z + ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₁ s)) z)) -
          fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₁ s)) z) + F_src s z) -
        (-(fderiv ℝ (w₂ s) z (affFieldCLM M F s z + V_bg s z + ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₂ s)) z)) -
          fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₂ s)) z) + F_src s z) =
        -(fderiv ℝ (Δw s) z (affFieldCLM M F s z + picardVtot ϱ d ε ν V_bg t₁ t₂ v₁ s z)) + g_diff s z := by
      dsimp only [picardVtot, picardVnl, g_diff]
      rw [clampIcc_eq_self hs, hfd_sub, ← hVnl_lin s hs z]
      have hL : (fderiv ℝ (w₁ s) z - fderiv ℝ (w₂ s) z)
          (affFieldCLM M F s z + (V_bg s z + ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₁ s)) z)) =
          fderiv ℝ (w₁ s) z (affFieldCLM M F s z + (V_bg s z + ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₁ s)) z)) -
          fderiv ℝ (w₂ s) z (affFieldCLM M F s z + (V_bg s z + ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v₁ s)) z)) := rfl
      rw [hL, add_assoc (affFieldCLM M F s z), add_assoc (affFieldCLM M F s z)]
      simp only [map_sub, map_add]; ring
    rwa [heq_rhs] at hsub
  obtain ⟨B_m, hBm_nn, hJm_sm, hJm_bd, hJm_c⟩ := mollifyAux_joint_cont_and_Cm ϱ hε (add_nonneg hBHr hBHr) hD 2
    (hv1_c.sub hv2_c) (fun s hs z => (abs_sub _ _).trans (add_le_add (hv1_bd s hs z) (hv2_bd s hs z))) hΔv_L2
  obtain ⟨B_Kd_d, hBKdd_nn, _, hBKdd_bd, hK_jc⟩ := Kd_joint_cont_and_Cm ϱ hd hBm_nn 0 hJm_c
    (fun s hs => (hJm_sm s hs).of_le (by simp)) hJm_bd
  have hVdiff_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_diff a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have hK_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (Δv a.1)) a.2) (Icc t₁ t₂ ×ˢ univ) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn
        (hK_jc 0 le_rfl)).congr fun a _ => by dsimp only [Δv]; simp [iteratedFDeriv_zero_apply]
    exact ((hν_c.mono hsub12).comp continuousOn_fst fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc t₁ t₂ ×ˢ univ) => ha.1).smul hK_c0
  have hWe_fd_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W_e a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have heq : (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W_e a.1) a.2) =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) ∘
          (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (W_e a.1) a.2) := by
      funext a; apply ContinuousLinearMap.ext; intro q; simp
    rw [heq]; exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn
      (hWe_jc1.mono (Set.prod_mono hsub12 Subset.rfl))
  have hg_diff_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => g_diff a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
    ((hw2_c1.clm_apply hVdiff_c).add (hWe_fd_c.clm_apply hVdiff_c)).neg
  have hVdiff_bd0 : ∀ s ∈ Icc t₁ t₂, ∀ z, ‖V_diff s z‖ ≤ M_nu * B_Kd_d := fun s hs z => by
    dsimp only [V_diff]; rw [norm_smul, Real.norm_eq_abs]
    have h0 := hBKdd_bd s hs 0 (Nat.zero_le _) z
    rw [norm_iteratedFDeriv_zero] at h0
    exact mul_le_mul (hν_bd s (hsub12 hs)) h0 (norm_nonneg _) hMnu
  have hg_diff_pt : ∀ s ∈ Icc t₁ t₂, ∀ z, |g_diff s z| ≤ (B_grad + B_We4) * ‖V_diff s z‖ := fun s hs z => by
    dsimp only [g_diff]; rw [abs_neg]
    have h1 : |fderiv ℝ (w₂ s) z (V_diff s z)| ≤ B_grad * ‖V_diff s z‖ := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (w₂ s) z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hw2_grad s hs z) (norm_nonneg _))
    have h2 : |fderiv ℝ (W_e s) z (V_diff s z)| ≤ B_We4 * ‖V_diff s z‖ := by
      rw [← Real.norm_eq_abs]
      have hW1 : ‖fderiv ℝ (W_e s) z‖ ≤ B_We4 := by simpa [norm_iteratedFDeriv_one] using hWe_bd1 s (hsub12 hs) z
      exact ((fderiv ℝ (W_e s) z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hW1 (norm_nonneg _))
    exact (abs_add_le _ _).trans (by linarith)
  have hg_diff_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => (g_diff s z) ^ 2) volume ∧
      ∫ z, (g_diff s z) ^ 2 ≤ ((B_grad + B_We4) * M_nu * √C_cz * D) ^ 2 := by
    intro s hs
    have hmap : Continuous (fun q : ℝ × ℝ => (s, q)) := continuous_const.prodMk continuous_id
    have hΔv_sc := (hv1_c.sub hv2_c).comp_continuous hmap fun _ => ⟨hs, mem_univ _⟩
    obtain ⟨hVd_int, hVd_le⟩ := picard_Vnl_L2_le ϱ hCcz_pos hCZ (show (0 : ℝ) < d by linarith) hε hMnu
      (add_nonneg hBHr hBHr) hD (hν_bd s (hsub12 hs)) hΔv_sc
      (fun z => (abs_sub _ _).trans (add_le_add (hv1_bd s hs z) (hv2_bd s hs z))) (hΔv_L2 s hs)
    have hgc_s := hg_diff_c.comp_continuous hmap fun _ => ⟨hs, mem_univ _⟩
    have hpt2 : ∀ z, (g_diff s z) ^ 2 ≤ (B_grad + B_We4) ^ 2 * ‖V_diff s z‖ ^ 2 := fun z => by
      rw [← sq_abs (g_diff s z), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_diff_pt s hs z) 2
    have hint : Integrable (fun z => (g_diff s z) ^ 2) volume :=
      (hVd_int.const_mul ((B_grad + B_We4) ^ 2)).mono' (hgc_s.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt2 z)
    refine ⟨hint, (integral_mono hint (hVd_int.const_mul _) hpt2).trans ?_⟩
    rw [integral_const_mul]
    calc (B_grad + B_We4) ^ 2 * ∫ z, ‖V_diff s z‖ ^ 2
        ≤ (B_grad + B_We4) ^ 2 * (M_nu * √C_cz * D) ^ 2 := mul_le_mul_of_nonneg_left hVd_le (sq_nonneg _)
      _ = ((B_grad + B_We4) * M_nu * √C_cz * D) ^ 2 := by ring
  have hΔw_end : ∫ z, (Δw t₂ z) ^ 2 ≤ (0 : ℝ) ^ 2 := by
    have h0 : ∀ z, Δw t₂ z = 0 := fun z => by dsimp [Δw]; rw [hw_end, sub_self]
    simp [h0]
  have hΔw_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (Δw a.1) a.2) (Icc t₁ t₂ ×ˢ univ) :=
    (hw1_c1.sub hw2_c1).congr fun a ha =>
      ((hw1_sm a.1 ha.1).differentiable one_ne_zero a.2 |>.hasFDerivAt.sub
        ((hw2_sm a.1 ha.1).differentiable one_ne_zero a.2 |>.hasFDerivAt)).fderiv
  have hΔw_H1 : ∀ s ∈ Icc t₁ t₂, HkPlaneLe 1 (Δw s) (2 * M_Hr) := fun s hs => by
    have hsm : ContDiff ℝ 1 (Δw s) := (hw1_sm s hs).sub (hw2_sm s hs)
    refine ⟨hsm, fun j hj => ?_⟩
    have h1 := (hw1_H1 s hs).2 j hj
    have h2 := (hw2_H1 s hs).2 j hj
    have hpt : ∀ z, ‖iteratedFDeriv ℝ j (Δw s) z‖ ^ 2 ≤
        2 * ‖iteratedFDeriv ℝ j (w₁ s) z‖ ^ 2 + 2 * ‖iteratedFDeriv ℝ j (w₂ s) z‖ ^ 2 := fun z => by
      have hs' : iteratedFDeriv ℝ j (Δw s) z = iteratedFDeriv ℝ j (w₁ s) z - iteratedFDeriv ℝ j (w₂ s) z :=
        iteratedFDeriv_sub_apply ((hw1_sm s hs).contDiffAt.of_le (by exact_mod_cast hj))
          ((hw2_sm s hs).contDiffAt.of_le (by exact_mod_cast hj))
      rw [hs']
      have htri := norm_sub_le (iteratedFDeriv ℝ j (w₁ s) z) (iteratedFDeriv ℝ j (w₂ s) z)
      nlinarith [sq_nonneg (‖iteratedFDeriv ℝ j (w₁ s) z‖ - ‖iteratedFDeriv ℝ j (w₂ s) z‖),
        norm_nonneg (iteratedFDeriv ℝ j (w₁ s) z - iteratedFDeriv ℝ j (w₂ s) z)]
    have hdom := (h1.1.const_mul 2).add (h2.1.const_mul 2)
    have hint : Integrable (fun z => ‖iteratedFDeriv ℝ j (Δw s) z‖ ^ 2) volume :=
      hdom.mono' (((hsm.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
    have hadd := integral_add (h1.1.const_mul 2) (h2.1.const_mul 2)
    dsimp only [Pi.add_apply]
    rw [hadd, integral_const_mul, integral_const_mul]; nlinarith [h1.2, h2.2]
  have hL2_gron := transport_L2_gronwall_Icc ϱ hold ht0_pos ht0_le ht1_nn ht12 ht2_le
    hMchi hBV3 (by positivity : 0 ≤ 2 * B_Hr) (by positivity : 0 ≤ 2 * M_Hr)
    (by positivity : 0 ≤ (B_grad + B_We4) * (M_nu * B_Kd_d))
    (by positivity : 0 ≤ (B_grad + B_We4) * M_nu * √C_cz * D) le_rfl
    (fun s hs => hchi_bd s (hsub12 hs))
    (fun s hs => (hVtot3.smooth s (hsub12 hs)).of_le (by norm_num))
    (hVtot3.continuousOn.mono (Set.prod_mono hsub12 Subset.rfl))
    (fun s hs z => hVtot3.norm_le (hsub12 hs) z)
    (fun s hs z => hVtot3.fderiv_norm_le (by omega) (hsub12 hs) z)
    (hw1_c0.sub hw2_c0) hΔw_c1
    (fun s hs z => ⟨(abs_sub _ _).trans (by linarith [(hw1_bd s hs z).1, (hw2_bd s hs z).1]),
      by
        have hfd_sub : fderiv ℝ (Δw s) z = fderiv ℝ (w₁ s) z - fderiv ℝ (w₂ s) z :=
          ((hw1_sm s hs).differentiable one_ne_zero z |>.hasFDerivAt.sub
            ((hw2_sm s hs).differentiable one_ne_zero z |>.hasFDerivAt)).fderiv
        rw [hfd_sub]; exact (norm_sub_le _ _).trans (by linarith [(hw1_bd s hs z).2, (hw2_bd s hs z).2])⟩)
    hΔw_H1 hΔw_end hg_diff_c
    (fun s hs z => (hg_diff_pt s hs z).trans (mul_le_mul_of_nonneg_left (hVdiff_bd0 s hs z) (add_nonneg hBgrad hBWe4)))
    hg_diff_L2 hΔw_pde
  intro t ht
  have hsqrt_le : √(∫ z, (Δw t z) ^ 2) ≤ (1 / 2 : ℝ) * D := by
    have h1 := hL2_gron t ht
    have hexp : exp ((M_chi + B_V3) * (t₂ - t₁)) ≤ 3 / 2 := exp_le_three_halves_of_le_quarter hdt_exp
    rw [zero_add] at h1
    calc √(∫ z, (Δw t z) ^ 2)
        ≤ (t₂ - t₁) * ((B_grad + B_We4) * M_nu * √C_cz * D) * exp ((M_chi + B_V3) * (t₂ - t₁)) := h1
      _ ≤ (t₂ - t₁) * ((B_grad + B_We4) * M_nu * √C_cz * D) * (3 / 2) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((t₂ - t₁) * ((B_grad + B_We4) * M_nu * √C_cz) * (3 / 2)) * D := by ring
      _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_right hdt_contr hD
  calc ∫ z, (w₁ t z - w₂ t z) ^ 2 = (√(∫ z, (Δw t z) ^ 2)) ^ 2 := (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
    _ ≤ ((1 / 2 : ℝ) * D) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2

/-- Fast pointwise `Tendsto` from `TendstoUniformlyOn` in normed spaces (avoids `UniformSpace.toTopologicalSpace` unification). -/
lemma tendsto_of_tendstoUniformlyOn_norm {α E : Type*} [NormedAddCommGroup E]
    {s : Set α} {f : ℕ → α → E} {g : α → E} (h : TendstoUniformlyOn f g atTop s)
    {x : α} (hx : x ∈ s) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  exact ⟨N₀, fun n hn => by rw [dist_comm]; exact hN₀ n hn x hx⟩

/-- Passage of the Picard PDE to the limit `u_lim` via integral form + DCT + clamped FTC! -/
private lemma picard_limit_pde (ϱ : GevreyBump)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0)
    {t0 t₁ t₂ d ε M_nu B_Vbg3 B_We4 B_F3 B_V3 B_Hr : ℝ}
    (_ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht12 : t₁ < t₂) (ht2_le : t₂ ≤ t0)
    (hd : 2 ≤ d) (hε : 0 < ε) (hMnu : 0 ≤ M_nu) (_hBVbg3 : 0 ≤ B_Vbg3) (hBWe4 : 0 ≤ B_We4)
    (_hBF3 : 0 ≤ B_F3) (_hBV3 : 0 ≤ B_V3) (hBHr : 0 ≤ B_Hr)
    {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src : ℝ → ℝ × ℝ → ℝ}
    {u_seq : ℕ → ℝ → ℝ × ℝ → ℝ} {u_lim : ℝ → ℝ × ℝ → ℝ}
    (hν_bd : ∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu)
    (hVbg3 : BoundedVel t0 3 B_Vbg3 V_bg)
    (hWe_jc1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (W_e a.1) a.2) (Icc 0 t0 ×ˢ univ))
    (hWe_bd1 : ∀ s ∈ Icc 0 t0, ∀ z, ‖iteratedFDeriv ℝ 1 (W_e s) z‖ ≤ B_We4)
    (hF_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F_src a.1 a.2) (Icc 0 t0 ×ˢ univ))
    (hF_bd0 : ∀ s ∈ Icc 0 t0, ∀ z, |F_src s z| ≤ B_F3)
    (hu_sm : ∀ n, ∀ t ∈ Icc t₁ t₂, ContDiff ℝ 1 (u_seq n t))
    (hu_bd : ∀ n, ∀ t ∈ Icc t₁ t₂, ∀ z, |u_seq n t z| ≤ B_Hr ∧ ‖fderiv ℝ (u_seq n t) z‖ ≤ B_Hr)
    (hu_jc1 : ∀ n, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (u_seq n a.1) a.2) (Icc t₁ t₂ ×ˢ univ))
    (hu_Vtot3 : ∀ n, BoundedVel t0 3 B_V3 (picardVtot ϱ d ε ν V_bg t₁ t₂ (u_seq n)))
    (hu_pde : ∀ n, ∀ s ∈ Icc t₁ t₂, ∀ z, HasDerivWithinAt (fun σ => u_seq (n + 1) σ z)
      (-(fderiv ℝ (u_seq (n + 1) s) z (affFieldCLM M F s z + V_bg s z +
          ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n s)) z)) -
        fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n s)) z) + F_src s z) (Icc t₁ t₂) s)
    (hlim_sm : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ 1 (u_lim t))
    (hlim_bd0 : ∀ t ∈ Icc t₁ t₂, ∀ z, |u_lim t z| ≤ B_Hr)
    (hlim_unif0 : TendstoUniformlyOn (fun n (a : ℝ × (ℝ × ℝ)) => iteratedFDeriv ℝ 0 (u_seq n a.1) a.2)
      (fun a => iteratedFDeriv ℝ 0 (u_lim a.1) a.2) atTop (Icc t₁ t₂ ×ˢ univ))
    (hlim_unif1 : TendstoUniformlyOn (fun n (a : ℝ × (ℝ × ℝ)) => iteratedFDeriv ℝ 1 (u_seq n a.1) a.2)
      (fun a => iteratedFDeriv ℝ 1 (u_lim a.1) a.2) atTop (Icc t₁ t₂ ×ˢ univ))
    (hlim_jc1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (u_lim a.1) a.2) (Icc t₁ t₂ ×ˢ univ))
    (hlim_L2 : ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t ∈ Icc t₁ t₂,
      Integrable (fun z => (u_seq n t z - u_lim t z) ^ 2) volume ∧
      ∫ z, (u_seq n t z - u_lim t z) ^ 2 ≤ η ^ 2) :
    ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_lim s)) q
      HasDerivWithinAt (fun σ => u_lim σ z)
        (-(fderiv ℝ (u_lim s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
          fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc t₁ t₂) s := by
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  have hsubT : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
  let Vnl_lim : ℝ → ℝ × ℝ → ℝ × ℝ := fun s q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_lim s)) q
  let RHS_lim : ℝ → ℝ × ℝ → ℝ := fun s z =>
    -(fderiv ℝ (u_lim s) z (affFieldCLM M F s z + V_bg s z + Vnl_lim s z)) -
      fderiv ℝ (W_e s) z (Vnl_lim s z) + F_src s z
  obtain ⟨C_m2, hCm2_nn, hCm2⟩ := mollifyAux_L2_to_Cm ϱ hε 2
  obtain ⟨C_Kd0, hKd0_core⟩ := SQG.FinishAux.Kd_Cm_bound_core ϱ 0
  have hlog_nn : 0 ≤ 1 + log d := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ d)]
  have hVnl_unif : TendstoUniformlyOn
      (fun n (a : ℝ × (ℝ × ℝ)) => ν a.1 • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n a.1)) a.2)
      (fun a => Vnl_lim a.1 a.2) atTop (Icc t₁ t₂ ×ˢ univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    let K_v : ℝ := M_nu * max 0 C_Kd0 * (1 + log d) * C_m2 + 1
    have hKv_pos : 0 < K_v := by dsimp [K_v]; positivity
    obtain ⟨N₀, hN₀⟩ := hlim_L2 (η / (2 * K_v)) (by positivity)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn a ha => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hu_n_c : Continuous (u_seq n a.1) := (hu_sm n a.1 ha.1).continuous
    have hu_l_c : Continuous (u_lim a.1) := (hlim_sm a.1 ha.1).continuous
    obtain ⟨CK, _, hsm_bd⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
    obtain ⟨hJn_sm, hJn_bd⟩ := hsm_bd hε hBHr hu_n_c (fun z => (hu_bd n a.1 ha.1 z).1)
    obtain ⟨hJl_sm, hJl_bd⟩ := hsm_bd hε hBHr hu_l_c (hlim_bd0 a.1 ha.1)
    let B1 : ℝ := max (CK 0 * (ε⁻¹ ^ 0) * B_Hr) (CK 1 * (ε⁻¹ ^ 1) * B_Hr)
    have hB1_nn : 0 ≤ B1 := le_max_of_le_left ((norm_nonneg _).trans (hJn_bd 0 (0, 0)))
    have hdiff_eq : ν a.1 • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n a.1)) a.2 - Vnl_lim a.1 a.2 =
        ν a.1 • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (fun w => u_seq n a.1 w - u_lim a.1 w)) a.2 := by
      dsimp only [Vnl_lim]
      have hmoll_sub : SQG.FinishAux.mollifyAux ϱ ε (fun w => u_seq n a.1 w - u_lim a.1 w) =
          fun q => SQG.FinishAux.mollifyAux ϱ ε (u_seq n a.1) q - SQG.FinishAux.mollifyAux ϱ ε (u_lim a.1) q :=
        funext fun q => SQG.FinishAux.mollifyAux_sub ϱ hε hu_n_c hu_l_c
          ⟨B_Hr, fun z => (hu_bd n a.1 ha.1 z).1⟩ ⟨B_Hr, hlim_bd0 a.1 ha.1⟩ q
      rw [hmoll_sub, Kd_sub ϱ (show (0 : ℝ) < d by linarith) hB1_nn hB1_nn (hJn_sm.of_le (by simp)) (hJl_sm.of_le (by simp))
        (fun q => ⟨le_trans (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJn_bd 0 q) (le_max_left _ _),
          le_trans (by simpa [norm_iteratedFDeriv_one] using hJn_bd 1 q) (le_max_right _ _)⟩)
        (fun q => ⟨le_trans (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hJl_bd 0 q) (le_max_left _ _),
          le_trans (by simpa [norm_iteratedFDeriv_one] using hJl_bd 1 q) (le_max_right _ _)⟩) a.2, smul_sub]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs]
    have hL2_d := hN₀ n hn a.1 ha.1
    obtain ⟨hJd_sm, hJd_bd⟩ := hCm2 (hu_n_c.sub hu_l_c)
      (fun z => (abs_sub _ _).trans (add_le_add (hu_bd n a.1 ha.1 z).1 (hlim_bd0 a.1 ha.1 z))) hL2_d.1
    have hsqrt_le : √(∫ w, (u_seq n a.1 w - u_lim a.1 w) ^ 2) ≤ η / (2 * K_v) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hL2_d.2⟩
    have hKd_b := (hKd0_core d (C_m2 * (η / (2 * K_v))) _ hd (hJd_sm.of_le (by simp))
      (fun k hk q => (hJd_bd k (by omega) q).trans (mul_le_mul_of_nonneg_left hsqrt_le hCm2_nn))).2 0 le_rfl a.2
    rw [norm_iteratedFDeriv_zero] at hKd_b
    have hKd_b' : ‖Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (fun w => u_seq n a.1 w - u_lim a.1 w)) a.2‖ ≤
        max 0 C_Kd0 * (1 + log d) * C_m2 * (η / (2 * K_v)) :=
      hKd_b.trans (by
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right (0 : ℝ) C_Kd0) hlog_nn)
          (show 0 ≤ C_m2 * (η / (2 * K_v)) by positivity)
        linarith)
    calc |ν a.1| * ‖Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (fun w => u_seq n a.1 w - u_lim a.1 w)) a.2‖
        ≤ M_nu * (max 0 C_Kd0 * (1 + log d) * C_m2 * (η / (2 * K_v))) :=
          mul_le_mul (hν_bd a.1 (hsub12 ha.1)) hKd_b' (norm_nonneg _) hMnu
      _ = (M_nu * max 0 C_Kd0 * (1 + log d) * C_m2) * (η / (2 * K_v)) := by ring
      _ ≤ K_v * (η / (2 * K_v)) := mul_le_mul_of_nonneg_right (by dsimp [K_v]; linarith) (by positivity)
      _ = η / 2 := by field_simp [hKv_pos.ne']
      _ < η := half_lt_self hη
  have hVnl_n_c : ∀ n, ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
      ν a.1 • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n a.1)) a.2) (Icc t₁ t₂ ×ˢ univ) := fun n =>
    (((hu_Vtot3 n).continuousOn.sub hVbg3.continuousOn).mono (Set.prod_mono hsub12 Subset.rfl)).congr fun a ha => by
      dsimp [picardVtot, picardVnl]; rw [clampIcc_eq_self ha.1]; abel
  have hVnl_lim_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => Vnl_lim a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
    hVnl_unif.continuousOn (Eventually.of_forall hVnl_n_c).frequently
  have hfd_lim_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (u_lim a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have heq : (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (u_lim a.1) a.2) =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) ∘
          (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (u_lim a.1) a.2) := by
      funext a; apply ContinuousLinearMap.ext; intro q; simp
    rw [heq]; exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn hlim_jc1
  have hWe_fd_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W_e a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have heq : (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (W_e a.1) a.2) =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) ∘
          (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (W_e a.1) a.2) := by
      funext a; apply ContinuousLinearMap.ext; intro q; simp
    rw [heq]; exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn
      (hWe_jc1.mono (Set.prod_mono hsub12 Subset.rfl))
  have haff_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => affFieldCLM M F a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
    ((continuousOn_affFieldCLM hold).mono (hsub12.trans hsubT) |>.comp continuousOn_fst
      fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc t₁ t₂ ×ˢ univ) => ha.1).clm_apply continuousOn_snd
  have hRHS_lim_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => RHS_lim a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
    (((hfd_lim_c.clm_apply ((haff_c.add (hVbg3.continuousOn.mono (Set.prod_mono hsub12 Subset.rfl))).add hVnl_lim_c)).neg).sub
      (hWe_fd_c.clm_apply hVnl_lim_c)).add (hF_c.mono (Set.prod_mono hsub12 Subset.rfl))
  have hint_id : ∀ t ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ, u_lim t₂ z - u_lim t z = ∫ σ in t..t₂, RHS_lim σ z := by
    intro t ht z
    let RHS_n : ℕ → ℝ → ℝ := fun n σ =>
      -(fderiv ℝ (u_seq (n + 1) σ) z (affFieldCLM M F σ z + V_bg σ z +
          ν σ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n σ)) z)) -
        fderiv ℝ (W_e σ) z (ν σ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n σ)) z) + F_src σ z
    have hRn_c : ∀ n, ContinuousOn (RHS_n n) (Icc t₁ t₂) := fun n => by
      have hmap : ContinuousOn (fun σ : ℝ => (σ, z)) (Icc t₁ t₂) := continuousOn_id.prodMk continuousOn_const
      have hfd_n1_c : ContinuousOn (fun σ => fderiv ℝ (u_seq (n + 1) σ) z) (Icc t₁ t₂) :=
        ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn
          ((hu_jc1 (n + 1)).comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩)).congr fun σ _ => by
            apply ContinuousLinearMap.ext; intro q; simp
      have hVnl_nc := (hVnl_n_c n).comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩
      exact (((hfd_n1_c.clm_apply (((haff_c.comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩).add
        (hVbg3.continuousOn.comp hmap fun σ hσ => ⟨hsub12 hσ, mem_univ z⟩)).add hVnl_nc)).neg).sub
        ((hWe_fd_c.comp hmap fun σ hσ => ⟨hσ, mem_univ z⟩).clm_apply hVnl_nc)).add
        (hF_c.comp hmap fun σ hσ => ⟨hsub12 hσ, mem_univ z⟩)
    have hftc_n : ∀ n, u_seq (n + 1) t₂ z - u_seq (n + 1) t z = ∫ σ in t..t₂, RHS_n n σ := fun n => by
      have hu_n1_c : ContinuousOn (fun σ => u_seq (n + 1) σ z) (Icc t t₂) :=
        fun σ hσ => ((hu_pde n σ ⟨ht.1.trans hσ.1, hσ.2⟩ z).mono (Icc_subset_Icc_left ht.1)).continuousWithinAt
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hu_n1_c
        (fun σ hσ => (hu_pde n σ ⟨ht.1.trans hσ.1.le, hσ.2.le⟩ z).hasDerivAt
          (Icc_mem_nhds (ht.1.trans_lt hσ.1) hσ.2))
        (((hRn_c n).mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)).symm
    have hpt_u : ∀ σ ∈ Icc t₁ t₂, Tendsto (fun n => u_seq (n + 1) σ z) atTop (𝓝 (u_lim σ z)) := fun σ hσ => by
      have h0 := tendsto_of_tendstoUniformlyOn_norm hlim_unif0 (x := (σ, z)) ⟨hσ, mem_univ z⟩
      have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.tendsto _).comp h0
      simpa [Function.comp_def, iteratedFDeriv_zero_apply] using h.comp (tendsto_add_atTop_nat 1)
    have hpt_fd : ∀ σ ∈ Icc t₁ t₂, Tendsto (fun n => fderiv ℝ (u_seq (n + 1) σ) z) atTop (𝓝 (fderiv ℝ (u_lim σ) z)) := fun σ hσ => by
      have h1 := tendsto_of_tendstoUniformlyOn_norm hlim_unif1 (x := (σ, z)) ⟨hσ, mem_univ z⟩
      have h := ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.tendsto _).comp h1
      have heq : ∀ f : ℝ × ℝ → ℝ, (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z := fun f => by
        apply ContinuousLinearMap.ext; intro q; simp
      simpa [Function.comp_def, heq] using h.comp (tendsto_add_atTop_nat 1)
    have hpt_RHS : ∀ σ ∈ Icc t₁ t₂, Tendsto (fun n => RHS_n n σ) atTop (𝓝 (RHS_lim σ z)) := fun σ hσ => by
      have hV := tendsto_of_tendstoUniformlyOn_norm hVnl_unif (x := (σ, z)) ⟨hσ, mem_univ z⟩
      dsimp only at hV
      have happ : Continuous (fun p : (ℝ × ℝ →L[ℝ] ℝ) × (ℝ × ℝ) => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      have h1 : Tendsto (fun n => fderiv ℝ (u_seq (n + 1) σ) z
          (affFieldCLM M F σ z + V_bg σ z + ν σ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n σ)) z))
          atTop (𝓝 (fderiv ℝ (u_lim σ) z (affFieldCLM M F σ z + V_bg σ z + Vnl_lim σ z))) :=
        (happ.tendsto _).comp ((hpt_fd σ hσ).prodMk_nhds
          ((tendsto_const_nhds (x := affFieldCLM M F σ z + V_bg σ z)).add hV))
      have h2 : Tendsto (fun n => fderiv ℝ (W_e σ) z (ν σ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n σ)) z))
          atTop (𝓝 (fderiv ℝ (W_e σ) z (Vnl_lim σ z))) :=
        ((fderiv ℝ (W_e σ) z).continuous.tendsto _).comp hV
      exact ((h1.neg).sub h2).add tendsto_const_nhds
    obtain ⟨M_aff_z, hMaffz⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (haff_c.comp (continuousOn_id.prodMk continuousOn_const) fun σ hσ => ⟨hσ, mem_univ z⟩)
    let M_R : ℝ := B_Hr * (max M_aff_z 0 + B_V3) + B_We4 * (B_V3 + B_Vbg3) + B_F3
    have hMR : ∀ n, ∀ σ ∈ Icc t₁ t₂, ‖RHS_n n σ‖ ≤ M_R := fun n σ hσ => by
      have hVtot_le : ‖V_bg σ z + ν σ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n σ)) z‖ ≤ B_V3 := by
        have h1 := (hu_Vtot3 n).norm_le (hsub12 hσ) z
        dsimp [picardVtot, picardVnl] at h1; rwa [clampIcc_eq_self hσ] at h1
      have hVnl_le : ‖ν σ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n σ)) z‖ ≤ B_V3 + B_Vbg3 := by
        have h1 := (hu_Vtot3 n).norm_le (hsub12 hσ) z
        have h2 := hVbg3.norm_le (hsub12 hσ) z
        have heq : ν σ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n σ)) z =
            picardVtot ϱ d ε ν V_bg t₁ t₂ (u_seq n) σ z - V_bg σ z := by
          dsimp [picardVtot, picardVnl]; rw [clampIcc_eq_self hσ]; abel
        rw [heq]; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      have hfd_W : ‖fderiv ℝ (W_e σ) z‖ ≤ B_We4 := by simpa [norm_iteratedFDeriv_one] using hWe_bd1 σ (hsub12 hσ) z
      have hF_le : ‖F_src σ z‖ ≤ B_F3 := by rw [Real.norm_eq_abs]; exact hF_bd0 σ (hsub12 hσ) z
      have haff_le : ‖affFieldCLM M F σ z‖ ≤ max M_aff_z 0 := (hMaffz σ hσ).trans (le_max_left _ _)
      dsimp only [RHS_n, M_R]
      have ht1 : ‖-(fderiv ℝ (u_seq (n + 1) σ) z (affFieldCLM M F σ z + V_bg σ z +
            ν σ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n σ)) z))‖ ≤
          B_Hr * (max M_aff_z 0 + B_V3) := by
        rw [norm_neg, add_assoc]
        exact ((fderiv ℝ (u_seq (n + 1) σ) z).le_opNorm _).trans
          (mul_le_mul (hu_bd (n + 1) σ hσ z).2 ((norm_add_le _ _).trans (add_le_add haff_le hVtot_le)) (norm_nonneg _) hBHr)
      have ht2 : ‖fderiv ℝ (W_e σ) z (ν σ • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n σ)) z)‖ ≤
          B_We4 * (B_V3 + B_Vbg3) :=
        ((fderiv ℝ (W_e σ) z).le_opNorm _).trans (mul_le_mul hfd_W hVnl_le (norm_nonneg _) hBWe4)
      exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ht1 ht2)) hF_le)
    let μs : Measure ℝ := volume.restrict (Ioc t t₂)
    have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
    have hIoc_sub : Ioc t t₂ ⊆ Icc t₁ t₂ := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)
    have hDCT : Tendsto (fun n => ∫ σ in t..t₂, RHS_n n σ) atTop (𝓝 (∫ σ in t..t₂, RHS_lim σ z)) := by
      simp_rw [intervalIntegral.integral_of_le ht.2]
      exact tendsto_integral_of_dominated_convergence (fun _ => M_R)
        (fun n => ((hRn_c n).mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc) (integrable_const M_R)
        (fun n => by filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ; exact hMR n σ (hIoc_sub hσ))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with σ hσ; exact hpt_RHS σ (hIoc_sub hσ))
    have hLHS : Tendsto (fun n => ∫ σ in t..t₂, RHS_n n σ) atTop (𝓝 (u_lim t₂ z - u_lim t z)) :=
      ((hpt_u t₂ ⟨ht12.le, le_rfl⟩).sub (hpt_u t ht)).congr fun n => hftc_n n
    exact tendsto_nhds_unique hLHS hDCT
  intro s hs z
  let g : ℝ → ℝ := fun σ => RHS_lim (clampIcc t₁ t₂ σ) z
  have hg_c : Continuous g := by
    have hmap : Continuous (fun σ : ℝ => (clampIcc t₁ t₂ σ, z)) := (continuous_clampIcc t₁ t₂).prodMk continuous_const
    exact hRHS_lim_c.comp_continuous hmap fun σ => ⟨clampIcc_mem ht12.le σ, mem_univ z⟩
  have hderiv_prim : HasDerivAt (fun τ => u_lim t₂ z + ∫ σ in t₂..τ, g σ) (g s) s := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hg_c.intervalIntegrable t₂ s)
      (hg_c.stronglyMeasurableAtFilter volume (𝓝 s)) hg_c.continuousAt
    have h2 : HasDerivAt (fun τ => u_lim t₂ z + ∫ σ in t₂..τ, g σ) (0 + g s) s :=
      (hasDerivAt_const s (u_lim t₂ z)).add h1
    rwa [zero_add] at h2
  have hcongr : EqOn (fun τ => u_lim t₂ z + ∫ σ in t₂..τ, g σ) (fun τ => u_lim τ z) (Icc t₁ t₂) := by
    intro τ hτ
    have h1 := hint_id τ hτ z
    have h2 : ∫ σ in t₂..τ, g σ = -(∫ σ in τ..t₂, RHS_lim σ z) := by
      rw [intervalIntegral.integral_symm τ t₂]
      have h3 : ∫ σ in τ..t₂, g σ = ∫ σ in τ..t₂, RHS_lim σ z := by
        refine intervalIntegral.integral_congr fun σ hσ => ?_
        rw [Set.uIcc_of_le hτ.2] at hσ
        dsimp [g]; rw [clampIcc_eq_self ⟨hτ.1.trans hσ.1, hσ.2⟩]
      rw [h3]
    dsimp only; rw [h2]; linarith
  have hd_within := hderiv_prim.hasDerivWithinAt (s := Icc t₁ t₂)
  have hgs : g s = RHS_lim s z := by dsimp [g]; rw [clampIcc_eq_self hs]
  rw [hgs] at hd_within
  exact hd_within.congr (fun τ hτ => (hcongr hτ).symm) (hcongr hs).symm

/-- Elementary `L²` Cauchy from geometric decay `∫ (u (n+1) t - u n t)² ≤ ((1/2)^n * C)²`. -/
private lemma L2_cauchy_of_geom_decay {t₁ t₂ C : ℝ} (hC : 0 ≤ C) {u : ℕ → ℝ → ℝ × ℝ → ℝ}
    (hu_c : ∀ n, ∀ t ∈ Icc t₁ t₂, Continuous (u n t))
    (hu_L2 : ∀ n, ∀ t ∈ Icc t₁ t₂, Integrable (fun z => (u n t z) ^ 2) volume)
    (hu_step : ∀ n, ∀ t ∈ Icc t₁ t₂, ∫ z, (u (n + 1) t z - u n t z) ^ 2 ≤ ((1 / 2 : ℝ) ^ n * C) ^ 2) :
    ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ l ≥ N₀, ∀ t ∈ Icc t₁ t₂,
      ∫ z, (u n t z - u l t z) ^ 2 ≤ η ^ 2 := by
  have htri : ∀ (f g : ℝ × ℝ → ℝ), Continuous f → Continuous g →
      Integrable (fun z => (f z) ^ 2) volume → Integrable (fun z => (g z) ^ 2) volume →
      √(∫ z, (f z + g z) ^ 2) ≤ √(∫ z, (f z) ^ 2) + √(∫ z, (g z) ^ 2) := by
    intro f g hfc hgc hf2 hg2
    have hcs := abs_integral_mul_le_L2 hfc.aestronglyMeasurable hgc.aestronglyMeasurable hf2 hg2
    have hfg : Integrable (fun z => f z * g z) volume :=
      ((hf2.add hg2).const_mul (1 / 2)).mono' (hfc.mul hgc).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (|f z| - |g z|), sq_abs (f z), sq_abs (g z)])
    have hexp : (fun z => (f z + g z) ^ 2) = fun z => ((f z) ^ 2 + (g z) ^ 2) + 2 * (f z * g z) :=
      funext fun z => by ring
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    rw [hexp]
    have hadd1 := integral_add (hf2.add hg2) (hfg.const_mul 2)
    have hadd2 := integral_add hf2 hg2
    dsimp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul]
    have hsq1 : (√(∫ z, (f z) ^ 2)) ^ 2 = ∫ z, (f z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hsq2 : (√(∫ z, (g z) ^ 2)) ^ 2 = ∫ z, (g z) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    nlinarith [le_abs_self (∫ z, f z * g z)]
  have hstep_d : ∀ (n d : ℕ), ∀ t ∈ Icc t₁ t₂,
      √(∫ z, (u (n + d) t z - u n t z) ^ 2) ≤ ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ (n + k) * C := by
    intro n d
    induction d with
    | zero => intro t _; simp
    | succ d ih =>
      intro t ht
      have hdiff_int : ∀ a b : ℕ, Integrable (fun z => (u a t z - u b t z) ^ 2) volume := fun a b => by
        have hdom := ((hu_L2 a t ht).const_mul 2).add ((hu_L2 b t ht).const_mul 2)
        exact hdom.mono' (((hu_c a t ht).sub (hu_c b t ht)).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (u a t z + u b t z)])
      have heq_z : ∀ z, (u (n + (d + 1)) t z - u n t z) ^ 2 =
          ((u (n + d + 1) t z - u (n + d) t z) + (u (n + d) t z - u n t z)) ^ 2 := fun z => by
        rw [Nat.add_assoc]; ring
      have h1 := htri (fun z => u (n + d + 1) t z - u (n + d) t z) (fun z => u (n + d) t z - u n t z)
        ((hu_c (n + d + 1) t ht).sub (hu_c (n + d) t ht)) ((hu_c (n + d) t ht).sub (hu_c n t ht))
        (hdiff_int _ _) (hdiff_int _ _)
      simp_rw [heq_z]
      have hcur : √(∫ z, (u (n + d + 1) t z - u (n + d) t z) ^ 2) ≤ (1 / 2 : ℝ) ^ (n + d) * C :=
        Real.sqrt_le_iff.mpr ⟨by positivity, hu_step (n + d) t ht⟩
      rw [Finset.sum_range_succ]; linarith [ih t ht]
  have hgeom : ∀ (n d : ℕ), ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ (n + k) * C ≤ (1 / 2 : ℝ) ^ n * (2 * C) := by
    intro n d
    have hfactor : ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ (n + k) * C =
        (1 / 2 : ℝ) ^ n * C * ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
    rw [hfactor]
    have hsum_le2 : ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ k ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
      have heq_d : ((1 / 2 : ℝ) ^ d - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ d) := by ring
      rw [heq_d]; linarith
    calc (1 / 2 : ℝ) ^ n * C * ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ k
        ≤ (1 / 2 : ℝ) ^ n * C * 2 := mul_le_mul_of_nonneg_left hsum_le2 (by positivity)
      _ = (1 / 2 : ℝ) ^ n * (2 * C) := by ring
  intro η hη
  have htend0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (2 * C)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 * C)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend0) η hη
  refine ⟨N₀, fun n hn l hl t ht => ?_⟩
  have hle : ∀ a b : ℕ, N₀ ≤ a → a ≤ b → ∫ z, (u b t z - u a t z) ^ 2 ≤ η ^ 2 := by
    intro a b ha hab
    have hd_eq : a + (b - a) = b := Nat.add_sub_cancel' hab
    have hsq := (hstep_d a (b - a) t ht).trans (hgeom a (b - a))
    rw [hd_eq] at hsq
    have hlt : (1 / 2 : ℝ) ^ a * (2 * C) ≤ η := by
      have h := hN₀ a ha; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h.le
    calc ∫ z, (u b t z - u a t z) ^ 2
        = (√(∫ z, (u b t z - u a t z) ^ 2)) ^ 2 := (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).symm
      _ ≤ η ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hsq.trans hlt) 2
  rcases le_total n l with hnl | hln
  · have hsymm : (fun z => (u n t z - u l t z) ^ 2) = fun z => (u l t z - u n t z) ^ 2 := funext fun z => by ring
    rw [hsymm]; exact hle n l hn hnl
  · exact hle l n hl hln

/-- **Main local backward nonlinear Picard solver (`picard_step_solve`)**:
produces a step size `δ_glob > 0` depending ONLY on `(ϱ, hold, t0, d, ε, M_nu, B_Vbg3, B_We4, B_F3,
M_F0, M_end0, B_end3)` — **100% independent of `[t₁, t₂]`, high derivative order `r ≥ 4`, and
higher-order bounds** — such that on ANY subinterval `[t₁, t₂] ⊆ [0, t0]` of length `≤ δ_glob`,
the mollified backward nonlinear transport PDE admits a `C^{r-3} ∩ H^{r-3}` solution `u` with
`u t₂ = u_end` and exact `HasDerivWithinAt` on `Icc t₁ t₂`! -/
theorem picard_step_solve (ϱ : GevreyBump)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0)
    {t0 d ε M_nu B_Vbg3 B_We4 B_F3 M_F0 M_end0 B_end3 : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (hd : 2 ≤ d) (hε : 0 < ε)
    (hMnu : 0 ≤ M_nu) (hBVbg3 : 0 ≤ B_Vbg3) (hBWe4 : 0 ≤ B_We4) (hBF3 : 0 ≤ B_F3)
    (hMF0 : 0 ≤ M_F0) (hMend0 : 0 ≤ M_end0) (hBend3 : 0 ≤ B_end3) :
    ∃ δ_glob : ℝ, 0 < δ_glob ∧
      ∀ {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ t0 → t₂ - t₁ ≤ δ_glob →
      ∀ {r : ℕ}, 4 ≤ r →
      ∀ {B_Vbg_r B_We_r B_F_r M_F_r B_end_r M_end_r : ℝ},
      0 ≤ B_Vbg_r → 0 ≤ B_We_r → 0 ≤ B_F_r → 0 ≤ M_F_r → 0 ≤ B_end_r → 0 ≤ M_end_r →
      ∀ {ν : ℝ → ℝ} {V_bg : ℝ → ℝ × ℝ → ℝ × ℝ} {W_e F_src : ℝ → ℝ × ℝ → ℝ} {u_end : ℝ × ℝ → ℝ},
      ContinuousOn ν (Icc 0 t0) → (∀ s ∈ Icc 0 t0, |ν s| ≤ M_nu) →
      BoundedVel t0 3 B_Vbg3 V_bg → BoundedVel t0 (r + 1) B_Vbg_r V_bg →
      (∀ s ∈ Icc 0 t0, ContDiff ℝ (r + 2 : ℕ) (W_e s)) →
      (∀ j ≤ r + 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (W_e a.1) a.2) (Icc 0 t0 ×ˢ univ)) →
      (∀ s ∈ Icc 0 t0, ∀ j ≤ 4, ∀ z, ‖iteratedFDeriv ℝ j (W_e s) z‖ ≤ B_We4) →
      (∀ s ∈ Icc 0 t0, ∀ j ≤ r + 2, ∀ z, ‖iteratedFDeriv ℝ j (W_e s) z‖ ≤ B_We_r) →
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F_src a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ s ∈ Icc 0 t0, ContDiff ℝ (r + 1 : ℕ) (F_src s)) →
      (∀ s ∈ Icc 0 t0, ∀ j ≤ 3, ∀ z, ‖iteratedFDeriv ℝ j (F_src s) z‖ ≤ B_F3) →
      (∀ s ∈ Icc 0 t0, ∀ j ≤ r + 1, ∀ z, ‖iteratedFDeriv ℝ j (F_src s) z‖ ≤ B_F_r) →
      (∀ s ∈ Icc 0 t0, HkPlaneLe 2 (F_src s) M_F0) →
      (∀ s ∈ Icc 0 t0, HkPlaneLe r (F_src s) M_F_r) →
      ContDiff ℝ (r + 1 : ℕ) u_end →
      (∀ j ≤ 3, ∀ z, ‖iteratedFDeriv ℝ j u_end z‖ ≤ B_end3) →
      (∀ j ≤ r + 1, ∀ z, ‖iteratedFDeriv ℝ j u_end z‖ ≤ B_end_r) →
      HkPlaneLe 2 u_end M_end0 →
      HkPlaneLe r u_end M_end_r →
      ∃ (u : ℝ → ℝ × ℝ → ℝ) (B_out M_out : ℝ), 0 ≤ B_out ∧ 0 ≤ M_out ∧
        u t₂ = u_end ∧
        (∀ t ∈ Icc t₁ t₂, ContDiff ℝ (r - 3 : ℕ) (u t)) ∧
        (∀ t ∈ Icc t₁ t₂, ∀ j ≤ r - 3, ∀ z, ‖iteratedFDeriv ℝ j (u t) z‖ ≤ B_out) ∧
        (∀ j ≤ r - 3, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (u a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) ∧
        (∀ t ∈ Icc t₁ t₂, HkPlaneLe (r - 3) (u t) M_out) ∧
        (∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
          let V_nl := fun q => ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u s)) q
          HasDerivWithinAt (fun σ => u σ z)
            (-(fderiv ℝ (u s) z (affFieldCLM M F s z + V_bg s z + V_nl z)) -
              fderiv ℝ (W_e s) z (V_nl z) + F_src s z) (Icc t₁ t₂) s) := by
  have hsubT : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
  obtain ⟨C_cz, hCcz_pos, hCZ⟩ := Kd_L2_bound_global ϱ
  obtain ⟨M_chi_raw, hMchi_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_frame_chi hold).mono hsubT)
  let M_chi : ℝ := max M_chi_raw 0
  have hMchi_nn : 0 ≤ M_chi := le_max_right _ _
  have hchi_bd : ∀ s ∈ Icc 0 t0, |Frame.chi M F s| ≤ M_chi := fun s hs =>
    le_trans (by simpa [Real.norm_eq_abs] using hMchi_raw s hs) (le_max_left _ _)
  let M_0 : ℝ := 2 * (M_end0 + 1)
  have hM0_nn : 0 ≤ M_0 := by dsimp [M_0]; linarith
  obtain ⟨B_V3, B_f2, M_f2, hBV3_nn, hBf2_nn, hMf2_nn, hV2_spec⟩ :=
    picard_vel_rhs_bounds ϱ hd hε hMnu hBVbg3 hBWe4 hBF3 hMF0 hM0_nn 2
  obtain ⟨M_aff, hMaff_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_affFieldCLM hold).mono hsubT)
  let Λ_3 : ℝ := max M_aff 0 + B_V3 + 1
  have hΛ3_ge1 : 1 ≤ Λ_3 := by dsimp [Λ_3]; linarith [le_max_right M_aff 0]
  obtain ⟨C_Φ3, c_Φ3, hCΦ3_ge1, hΦ3_core⟩ := exists_affFlow_deriv_bound 3 hBV3_nn
  let B_Φ3 : ℝ := C_Φ3 * exp ((c_Φ3 : ℝ) * Λ_3 * t0)
  have hBΦ3_ge1 : 1 ≤ B_Φ3 :=
    le_trans hCΦ3_ge1 (le_mul_of_one_le_right (by linarith) (one_le_exp (by positivity)))
  let C_C2 : ℝ := ((2 + 1).factorial : ℝ) * B_Φ3 ^ (2 + 1) * ((2 : ℝ) + 2)
  let B_grad : ℝ := C_C2 * (B_end3 + t0 * B_f2)
  have hBgrad_nn : 0 ≤ B_grad := by dsimp [B_grad, C_C2]; positivity
  let D1 : ℝ := (M_chi + B_V3) + 1
  let D2 : ℝ := (B_We4 * M_nu * √C_cz * M_0 + M_F0) + 1
  let D3 : ℝ := ((B_grad + B_We4) * M_nu * √C_cz) * (3 / 2) + 1
  let δ_glob : ℝ := min (1 / (4 * D1)) (min (1 / (4 * D2)) (1 / (2 * D3)))
  have hD1_pos : 0 < D1 := by dsimp [D1]; linarith
  have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
  have hD3_pos : 0 < D3 := by dsimp [D3]; positivity
  have hδ_pos : 0 < δ_glob := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δ_glob, hδ_pos, ?_⟩
  intro t₁ t₂ ht1_nn ht12 ht2_le hdt_le r hr
    B_Vbg_r B_We_r B_F_r M_F_r B_end_r M_end_r hBVbg_r hBWe_r hBF_r hMF_r hBend_r hMend_r
    ν V_bg W_e F_src u_end hν_c hν_bd hVbg3 hVbg_r hWe_sm hWe_jc hWe_bd4 hWe_bdr
    hF_c hF_sm hF_bd3 hF_bdr hF_H2 hF_Hr hu_sm hu_bd3 hu_bdr hu_H2 hu_Hr
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  have hdt_exp : (M_chi + B_V3) * (t₂ - t₁) ≤ 1 / 4 := by
    have h1 : t₂ - t₁ ≤ 1 / (4 * D1) := hdt_le.trans (min_le_left _ _)
    exact (mul_le_mul (by dsimp [D1]; linarith) h1 (sub_nonneg.mpr ht12.le) hD1_pos.le).trans
      (le_of_eq (by field_simp [hD1_pos.ne']))
  have hdt_self : (t₂ - t₁) * (B_We4 * M_nu * √C_cz * M_0 + M_F0) ≤ 1 / 4 := by
    have h1 : t₂ - t₁ ≤ 1 / (4 * D2) := hdt_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : B_We4 * M_nu * √C_cz * M_0 + M_F0 ≤ D2 := by dsimp [D2]; linarith
    calc (t₂ - t₁) * (B_We4 * M_nu * √C_cz * M_0 + M_F0)
        ≤ (1 / (4 * D2)) * D2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 / 4 := by field_simp [hD2_pos.ne']
  have hdt_contr : (t₂ - t₁) * ((B_grad + B_We4) * M_nu * √C_cz) * (3 / 2) ≤ 1 / 2 := by
    have h1 : t₂ - t₁ ≤ 1 / (2 * D3) := hdt_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : (t₂ - t₁) * (((B_grad + B_We4) * M_nu * √C_cz) * (3 / 2)) ≤ (1 / (2 * D3)) * D3 :=
      mul_le_mul h1 (by dsimp [D3]; linarith) (by positivity) (by positivity)
    calc (t₂ - t₁) * ((B_grad + B_We4) * M_nu * √C_cz) * (3 / 2)
        = (t₂ - t₁) * (((B_grad + B_We4) * M_nu * √C_cz) * (3 / 2)) := by ring
      _ ≤ (1 / (2 * D3)) * D3 := h2
      _ = 1 / 2 := by field_simp [hD3_pos.ne']
  have hB3_step : ∀ {B_v : ℝ}, 0 ≤ B_v → ∀ {v : ℝ → ℝ × ℝ → ℝ},
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ) →
      (∀ s ∈ Icc t₁ t₂, ∀ z, |v s z| ≤ B_v) →
      (∀ s ∈ Icc t₁ t₂, Integrable (fun z => (v s z) ^ 2) volume ∧ ∫ z, (v s z) ^ 2 ≤ M_0 ^ 2) →
      BoundedVel t0 3 B_V3 (picardVtot ϱ d ε ν V_bg t₁ t₂ v) ∧
      ∀ t ∈ Icc t₁ t₂, ∀ z,
        ‖fderiv ℝ (solveInhomTransport M F (picardVtot ϱ d ε ν V_bg t₁ t₂ v)
          (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v) t0 t₂ u_end t) z‖ ≤ B_grad := by
    intro B_v hBv v hv_c hv_bd hv_L2
    obtain ⟨hVtot3, hrhs_c, hrhs_sm, hrhs_bd, hrhs_H⟩ := hV2_spec ht0_pos ht1_nn ht12.le ht2_le hBv
      hν_c hν_bd hVbg3
      (fun s hs => (hWe_sm s (hsub12 hs)).of_le (by exact_mod_cast (show 2 + 2 ≤ r + 2 by omega)))
      (fun j hj => (hWe_jc j (by omega)).mono (Set.prod_mono hsub12 Subset.rfl))
      (fun s hs j hj z => hWe_bd4 s (hsub12 hs) j (by omega) z)
      (hF_c.mono (Set.prod_mono hsub12 Subset.rfl))
      (fun s hs => (hF_sm s (hsub12 hs)).of_le (by exact_mod_cast (show 2 + 1 ≤ r + 1 by omega)))
      (fun s hs j hj z => hF_bd3 s (hsub12 hs) j (by omega) z)
      (fun s hs => hF_H2 s (hsub12 hs))
      hv_c hv_bd hv_L2
    have hΦ_bd : ∀ s ∈ Icc 0 t0, ∀ t ∈ Icc 0 t0, ∀ j, 1 ≤ j → j ≤ 3 → ∀ p,
        ‖iteratedFDeriv ℝ j (fun q => affFlow M F (picardVtot ϱ d ε ν V_bg t₁ t₂ v) t0 s t q) p‖ ≤ B_Φ3 :=
      fun s hs t ht j hj1 hj3 p => hΦ3_core hold ht0_pos ht0_le hΛ3_ge1
        (fun σ hσ => by have h1 := hMaff_bd σ hσ; dsimp [Λ_3]; linarith [le_max_left M_aff 0])
        hVtot3 hs ht j hj1 hj3 p
    have hspec2 := solveInhomTransport_spec hold ht0_pos ht0_le ht1_nn ht12 ht2_le
      hBΦ3_ge1 hBend3 hBf2_nn hMend0 hMf2_nn le_rfl hVtot3 hΦ_bd hrhs_c hrhs_sm hrhs_bd hrhs_H
      (hu_sm.of_le (by exact_mod_cast (show 2 + 1 ≤ r + 1 by omega))) hu_bd3 hu_H2
    refine ⟨hVtot3, fun t ht z => ?_⟩
    have h1 := (hspec2.2.1 t ht).2 1 (by omega) z
    rw [norm_iteratedFDeriv_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hBf2_nn))
      (by dsimp [C_C2]; positivity))
  -- Order-`r` bounds for Picard iterates!
  obtain ⟨B_Vr, B_fr, M_fr, hBVr_nn, hBfr_nn, hMfr_nn, hVr_spec⟩ :=
    picard_vel_rhs_bounds ϱ hd hε hMnu hBVbg_r hBWe_r hBF_r hMF_r hM0_nn r
  let Λ_r : ℝ := max M_aff 0 + B_Vr + 1
  have hΛr_ge1 : 1 ≤ Λ_r := by dsimp [Λ_r]; linarith [le_max_right M_aff 0]
  obtain ⟨C_Φr, c_Φr, hCΦr_ge1, hΦr_core⟩ := exists_affFlow_deriv_bound (r + 1) hBVr_nn
  let B_Φr : ℝ := C_Φr * exp ((c_Φr : ℝ) * Λ_r * t0)
  have hBΦr_ge1 : 1 ≤ B_Φr :=
    le_trans hCΦr_ge1 (le_mul_of_one_le_right (by linarith) (one_le_exp (by positivity)))
  let B_Hr : ℝ := max B_end_r ((((r + 1).factorial : ℝ) * B_Φr ^ (r + 1) * ((r : ℝ) + 2)) * (B_end_r + (t₂ - t₁) * B_fr))
  let M_Hr : ℝ := max M_end_r ((2 * √(2 * B_Φr ^ 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) * B_Φr ^ r) * (M_end_r + (t₂ - t₁) * M_fr))
  have hBHr_nn : 0 ≤ B_Hr := le_max_of_le_left hBend_r
  have hMHr_nn : 0 ≤ M_Hr := le_max_of_le_left hMend_r
  let Φ : (ℝ → ℝ × ℝ → ℝ) → (ℝ → ℝ × ℝ → ℝ) := fun v =>
    solveInhomTransport M F (picardVtot ϱ d ε ν V_bg t₁ t₂ v) (picardRhs ϱ d ε ν W_e F_src t₁ t₂ v) t0 t₂ u_end
  let u_seq : ℕ → ℝ → ℝ × ℝ → ℝ := fun n => Nat.rec (fun _ => u_end) (fun _ v => Φ v) n
  have hstep : ∀ {B_v : ℝ}, 0 ≤ B_v → ∀ {v : ℝ → ℝ × ℝ → ℝ},
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ) →
      (∀ s ∈ Icc t₁ t₂, ∀ z, |v s z| ≤ B_v) →
      (∀ s ∈ Icc t₁ t₂, Integrable (fun z => (v s z) ^ 2) volume ∧ ∫ z, (v s z) ^ 2 ≤ M_0 ^ 2) →
      (Φ v) t₂ = u_end ∧
      (∀ t ∈ Icc t₁ t₂, ContDiff ℝ r (Φ v t) ∧ ∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j (Φ v t) z‖ ≤ B_Hr) ∧
      (∀ j ≤ r - 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (Φ v a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) ∧
      (∀ t ∈ Icc t₁ t₂, HkPlaneLe r (Φ v t) M_Hr) ∧
      (∀ s ∈ Icc t₁ t₂, ∀ z, HasDerivWithinAt (fun σ => Φ v σ z)
        (-(fderiv ℝ (Φ v s) z (affFieldCLM M F s z + V_bg s z +
            ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z)) -
          fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (v s)) z) + F_src s z) (Icc t₁ t₂) s) ∧
      (∀ t ∈ Icc t₁ t₂, Integrable (fun z => (Φ v t z) ^ 2) volume ∧ ∫ z, (Φ v t z) ^ 2 ≤ M_0 ^ 2) := by
    intro B_v hBv v hv_c hv_bd hv_L2
    obtain ⟨hVtot3, _⟩ := hB3_step hBv hv_c hv_bd hv_L2
    obtain ⟨hVtot_r, hrhs_c, hrhs_sm, hrhs_bd, hrhs_H⟩ := hVr_spec ht0_pos ht1_nn ht12.le ht2_le hBv
      hν_c hν_bd hVbg_r
      (fun s hs => hWe_sm s (hsub12 hs))
      (fun j hj => (hWe_jc j hj).mono (Set.prod_mono hsub12 Subset.rfl))
      (fun s hs => hWe_bdr s (hsub12 hs))
      (hF_c.mono (Set.prod_mono hsub12 Subset.rfl))
      (fun s hs => hF_sm s (hsub12 hs))
      (fun s hs => hF_bdr s (hsub12 hs))
      (fun s hs => hF_Hr s (hsub12 hs))
      hv_c hv_bd hv_L2
    have hΦ_bd : ∀ s ∈ Icc 0 t0, ∀ t ∈ Icc 0 t0, ∀ j, 1 ≤ j → j ≤ r + 1 → ∀ p,
        ‖iteratedFDeriv ℝ j (fun q => affFlow M F (picardVtot ϱ d ε ν V_bg t₁ t₂ v) t0 s t q) p‖ ≤ B_Φr :=
      fun s hs t ht j hj1 hjr p => hΦr_core hold ht0_pos ht0_le hΛr_ge1
        (fun σ hσ => by have h1 := hMaff_bd σ hσ; dsimp [Λ_r]; linarith [le_max_left M_aff 0])
        hVtot_r hs ht j hj1 hjr p
    exact picard_step_map ϱ hold ht0_pos ht0_le ht1_nn ht12 ht2_le hd hε hMnu hMchi_nn hCcz_pos
      hBWe4 hMF0 hMend0 hBV3_nn hBfr_nn hMfr_nn hBΦr_ge1 hBend_r hMend_r rfl hCZ hchi_bd hdt_exp hdt_self hr
      hν_bd hVbg3 hWe_sm hWe_bd4 hF_sm hF_H2 hu_sm hu_bdr hu_H2 hu_Hr hBv hv_c hv_bd hv_L2
      hVtot3 hVtot_r hΦ_bd hrhs_c hrhs_sm hrhs_bd hrhs_H
  -- Induction on `n` for uniform bounds!
  have hiter : ∀ n : ℕ,
      u_seq n t₂ = u_end ∧
      (∀ t ∈ Icc t₁ t₂, ContDiff ℝ r (u_seq n t) ∧ ∀ j ≤ r, ∀ z, ‖iteratedFDeriv ℝ j (u_seq n t) z‖ ≤ B_Hr) ∧
      (∀ j ≤ r - 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (u_seq n a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) ∧
      (∀ t ∈ Icc t₁ t₂, HkPlaneLe r (u_seq n t) M_Hr) ∧
      (∀ t ∈ Icc t₁ t₂, Integrable (fun z => (u_seq n t z) ^ 2) volume ∧ ∫ z, (u_seq n t z) ^ 2 ≤ M_0 ^ 2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨rfl,
        fun t _ => ⟨hu_sm.of_le (by exact_mod_cast (by omega : r ≤ r + 1)),
          fun j hj z => (hu_bdr j (by omega) z).trans (le_max_left _ _)⟩,
        fun j hj => (hu_sm.continuous_iteratedFDeriv (by exact_mod_cast (show j ≤ r + 1 by omega))).comp_continuousOn continuousOn_snd,
        fun t _ => ⟨hu_Hr.1, fun j hj => ⟨(hu_Hr.2 j hj).1,
          (hu_Hr.2 j hj).2.trans (pow_le_pow_left₀ hMend_r (le_max_left _ _) 2)⟩⟩,
        fun t _ => ?_⟩
      have h0 := hu_H2.2 0 (Nat.zero_le _)
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] at h0
      exact ⟨h0.1, h0.2.trans (pow_le_pow_left₀ hMend0 (by dsimp [M_0]; linarith) 2)⟩
    | succ n ih =>
      have hc0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => u_seq n a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
          (ih.2.2.1 0 (Nat.zero_le _))).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
      have hbd0 : ∀ s ∈ Icc t₁ t₂, ∀ z, |u_seq n s z| ≤ B_Hr := fun s hs z => by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (ih.2.1 s hs).2 0 (Nat.zero_le _) z
      have hst := hstep hBHr_nn hc0 hbd0 ih.2.2.2.2
      exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.2⟩
  have hu_c0 : ∀ n, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => u_seq n a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := fun n =>
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.comp_continuousOn
      ((hiter n).2.2.1 0 (Nat.zero_le _))).congr fun a _ => by simp [iteratedFDeriv_zero_apply]
  have hu_c1 : ∀ n, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (u_seq n a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := fun n => by
    have heq : (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (u_seq n a.1) a.2) =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) ∘
          (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (u_seq n a.1) a.2) := by
      funext a; apply ContinuousLinearMap.ext; intro q; simp
    rw [heq]; exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).continuous.comp_continuousOn ((hiter n).2.2.1 1 (by omega))
  have hu_bd01 : ∀ n, ∀ s ∈ Icc t₁ t₂, ∀ z, |u_seq n s z| ≤ B_Hr ∧ ‖fderiv ℝ (u_seq n s) z‖ ≤ B_Hr := fun n s hs z =>
    ⟨by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using ((hiter n).2.1 s hs).2 0 (Nat.zero_le _) z,
     by simpa [norm_iteratedFDeriv_one] using ((hiter n).2.1 s hs).2 1 (by omega) z⟩
  have hu_pde : ∀ n, ∀ s ∈ Icc t₁ t₂, ∀ z, HasDerivWithinAt (fun σ => u_seq (n + 1) σ z)
      (-(fderiv ℝ (u_seq (n + 1) s) z (affFieldCLM M F s z + V_bg s z +
          ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n s)) z)) -
        fderiv ℝ (W_e s) z (ν s • Kd ϱ d (SQG.FinishAux.mollifyAux ϱ ε (u_seq n s)) z) + F_src s z) (Icc t₁ t₂) s := fun n =>
    (hstep hBHr_nn (hu_c0 n) (fun s hs z => (hu_bd01 n s hs z).1) (hiter n).2.2.2.2).2.2.2.2.1
  -- Contraction by induction on `n` via `picard_contr_step`!
  have hu_contr : ∀ n : ℕ, ∀ t ∈ Icc t₁ t₂,
      ∫ z, (u_seq (n + 1) t z - u_seq n t z) ^ 2 ≤ ((1 / 2 : ℝ) ^ n * (2 * M_0)) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have h1 := (hiter 1).2.2.2.2 t ht
      have h0 := (hiter 0).2.2.2.2 t ht
      have hpt : ∀ z, (u_seq 1 t z - u_seq 0 t z) ^ 2 ≤ 2 * (u_seq 1 t z) ^ 2 + 2 * (u_seq 0 t z) ^ 2 := fun z => by
        nlinarith [sq_nonneg (u_seq 1 t z + u_seq 0 t z)]
      have hdom := (h1.1.const_mul 2).add (h0.1.const_mul 2)
      have hint : Integrable (fun z => (u_seq 1 t z - u_seq 0 t z) ^ 2) volume :=
        hdom.mono' ((((hiter 1).2.1 t ht).1.continuous.sub ((hiter 0).2.1 t ht).1.continuous).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
      refine (integral_mono hint hdom hpt).trans ?_
      have hadd := integral_add (h1.1.const_mul 2) (h0.1.const_mul 2)
      dsimp only [Pi.add_apply]
      rw [hadd, integral_const_mul, integral_const_mul]
      simp only [pow_zero, one_mul]; nlinarith [h1.2, h0.2]
    | succ n ih =>
      obtain ⟨hVtot3_n1, _⟩ := hB3_step hBHr_nn (hu_c0 (n + 1)) (fun s hs z => (hu_bd01 (n + 1) s hs z).1) (hiter (n + 1)).2.2.2.2
      obtain ⟨_, hgrad_n1⟩ := hB3_step hBHr_nn (hu_c0 n) (fun s hs z => (hu_bd01 n s hs z).1) (hiter n).2.2.2.2
      have hΔv_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => (u_seq (n + 1) s z - u_seq n s z) ^ 2) volume ∧
          ∫ z, (u_seq (n + 1) s z - u_seq n s z) ^ 2 ≤ ((1 / 2 : ℝ) ^ n * (2 * M_0)) ^ 2 := fun s hs => by
        have hdom := (((hiter (n + 1)).2.2.2.2 s hs).1.const_mul 2).add (((hiter n).2.2.2.2 s hs).1.const_mul 2)
        have hint : Integrable (fun z => (u_seq (n + 1) s z - u_seq n s z) ^ 2) volume :=
          hdom.mono' ((((hiter (n + 1)).2.1 s hs).1.continuous.sub ((hiter n).2.1 s hs).1.continuous).pow 2).aestronglyMeasurable
            (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (u_seq (n + 1) s z + u_seq n s z)])
        exact ⟨hint, ih s hs⟩
      have hstep_c := picard_contr_step ϱ hold ht0_pos ht0_le ht1_nn ht12.le ht2_le hd hε hMnu hMchi_nn hCcz_pos
        hBWe4 hBV3_nn hBgrad_nn hBHr_nn hMHr_nn (by positivity) hCZ hchi_bd hdt_exp hdt_contr
        hν_c hν_bd (hWe_jc 1 (by omega)) (fun s hs z => hWe_bd4 s hs 1 (by omega) z)
        (hu_c0 (n + 1)) (hu_c0 n) (fun s hs z => (hu_bd01 (n + 1) s hs z).1) (fun s hs z => (hu_bd01 n s hs z).1)
        hΔv_L2 hVtot3_n1 (by rw [(hiter (n + 2)).1, (hiter (n + 1)).1])
        (fun s hs => ((hiter (n + 2)).2.1 s hs).1.of_le (by exact_mod_cast (by omega : 1 ≤ r)))
        (fun s hs => ((hiter (n + 1)).2.1 s hs).1.of_le (by exact_mod_cast (by omega : 1 ≤ r)))
        (hu_c0 (n + 2)) (hu_c0 (n + 1)) (hu_c1 (n + 2)) (hu_c1 (n + 1))
        (hu_bd01 (n + 2)) (hu_bd01 (n + 1)) hgrad_n1
        (fun s hs => ⟨((hiter (n + 2)).2.2.2.1 s hs).1.of_le (by exact_mod_cast (by omega : 1 ≤ r)),
          fun j hj => ((hiter (n + 2)).2.2.2.1 s hs).2 j (by omega)⟩)
        (fun s hs => ⟨((hiter (n + 1)).2.2.2.1 s hs).1.of_le (by exact_mod_cast (by omega : 1 ≤ r)),
          fun j hj => ((hiter (n + 1)).2.2.2.1 s hs).2 j (by omega)⟩)
        (hu_pde (n + 1)) (hu_pde n)
      intro t ht
      refine (hstep_c t ht).trans (le_of_eq ?_)
      rw [pow_succ]; ring
  -- Deduce `L²` Cauchy from geometric decay via `L2_cauchy_of_geom_decay`!
  have hu_cauchy := L2_cauchy_of_geom_decay (by positivity : 0 ≤ 2 * M_0)
    (fun n t ht => ((hiter n).2.1 t ht).1.continuous)
    (fun n t ht => ((hiter n).2.2.2.2 t ht).1) hu_contr
  -- Apply `cauchy_L2_Hk_limit` + `picard_limit_pde`!
  obtain ⟨u_lim, hu_lim_cd, hu_lim_unif, hu_lim_jc, hu_lim_H, hu_lim_L2⟩ :=
    cauchy_L2_Hk_limit ϱ ht12.le hMHr_nn (by omega : 3 ≤ r) (fun n => (hiter n).2.2.2.1)
      (fun n j hj => (hiter n).2.2.1 j (by omega)) hu_cauchy
  have hu_lim_end : u_lim t₂ = u_end := funext fun z => by
    have h0 := tendsto_of_tendstoUniformlyOn_norm (hu_lim_unif 0 (Nat.zero_le _)) (x := (t₂, z)) ⟨⟨ht12.le, le_rfl⟩, mem_univ z⟩
    have hpt : Tendsto (fun n => u_seq n t₂ z) atTop (𝓝 (u_lim t₂ z)) := by
      simpa [Function.comp_def, iteratedFDeriv_zero_apply] using
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous.tendsto _).comp h0
    have hconst : Tendsto (fun n => u_seq n t₂ z) atTop (𝓝 (u_end z)) := by
      simp_rw [fun n => (hiter n).1]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hpt hconst
  have hu_lim_bd : ∀ t ∈ Icc t₁ t₂, ∀ j ≤ r - 3, ∀ z, ‖iteratedFDeriv ℝ j (u_lim t) z‖ ≤ B_Hr := fun t ht j hj z =>
    le_of_tendsto (tendsto_of_tendstoUniformlyOn_norm (hu_lim_unif j hj) (x := (t, z)) ⟨ht, mem_univ z⟩).norm
      (Eventually.of_forall fun n => ((hiter n).2.1 t ht).2 j (by omega) z)
  have hu_lim_L2_0 : ∀ η > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ t ∈ Icc t₁ t₂,
      Integrable (fun z => (u_seq n t z - u_lim t z) ^ 2) volume ∧
      ∫ z, (u_seq n t z - u_lim t z) ^ 2 ≤ η ^ 2 := by
    intro η hη
    obtain ⟨N₀, hN₀⟩ := hu_lim_L2 η hη
    refine ⟨N₀, fun n hn t ht => ?_⟩
    have h0 := hN₀ n hn t ht 0 (Nat.zero_le _)
    have heq : (fun z => (u_seq n t z - u_lim t z) ^ 2) =
        fun z => ‖iteratedFDeriv ℝ 0 (u_seq n t) z - iteratedFDeriv ℝ 0 (u_lim t) z‖ ^ 2 := funext fun z => by
      have hs : iteratedFDeriv ℝ 0 (u_seq n t) z - iteratedFDeriv ℝ 0 (u_lim t) z =
          iteratedFDeriv ℝ 0 (fun w => u_seq n t w - u_lim t w) z :=
        (iteratedFDeriv_sub_apply (((hiter n).2.1 t ht).1.contDiffAt.of_le (by simp))
          ((hu_lim_cd t ht).contDiffAt.of_le (by simp))).symm
      rw [hs, norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs]
    rw [heq]; exact h0
  have hu_lim_pde := picard_limit_pde ϱ hold ht0_pos ht0_le ht1_nn ht12 ht2_le hd hε hMnu hBVbg3 hBWe4 hBF3 hBV3_nn hBHr_nn
    hν_bd hVbg3 (hWe_jc 1 (by omega)) (fun s hs z => hWe_bd4 s hs 1 (by omega) z) hF_c
    (fun s hs z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hF_bd3 s hs 0 (Nat.zero_le _) z)
    (fun n t ht => ((hiter n).2.1 t ht).1.of_le (by exact_mod_cast (by omega : 1 ≤ r)))
    hu_bd01 (fun n => (hiter n).2.2.1 1 (by omega))
    (fun n => (hB3_step hBHr_nn (hu_c0 n) (fun s hs z => (hu_bd01 n s hs z).1) (hiter n).2.2.2.2).1)
    hu_pde (fun t ht => (hu_lim_cd t ht).of_le (by exact_mod_cast (by omega : 1 ≤ r - 3)))
    (fun t ht z => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hu_lim_bd t ht 0 (Nat.zero_le _) z)
    (hu_lim_unif 0 (Nat.zero_le _)) (hu_lim_unif 1 (by omega)) (hu_lim_jc 1 (by omega)) hu_lim_L2_0
  exact ⟨u_lim, B_Hr, M_Hr, hBHr_nn, hMHr_nn, hu_lim_end, hu_lim_cd, hu_lim_bd, hu_lim_jc, hu_lim_H, hu_lim_pde⟩

end SQG.BackScalar
