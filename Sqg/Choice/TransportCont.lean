/-
Continuity of transported scalars (`SQG.transported_tendsto` in `Sqg/Choice/Fields.lean`).

Proved via the linear `H^s` energy estimate on `g_n = f_n - f` (which solves
`∂_t g_n + u_n · ∇g_n = -(u_n - u) · ∇f`), using `Sqg/WellPosed/{Product,Time,Ck,Stability}.lean`.
-/
import Sqg.Choice.Basic
import Sqg.WellPosed.Stability

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace ChoiceAux

open SQG

private lemma isTransported_fam {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {f₀ : ℝ × ℝ → ℝ}
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsTransported T u f₀ f) :
    Fam (Icc 0 T) (fun p => f p.1 p.2) :=
  ⟨hf.smooth, fun t ht => hf.periodic t ht⟩

private lemma isTransported_sp {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {f₀ : ℝ × ℝ → ℝ}
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsTransported T u f₀ f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    SP (f t) :=
  ⟨hf.contDiff_slice ht, hf.periodic t ht⟩

private lemma isTransported_Dt_eq {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {f₀ : ℝ × ℝ → ℝ}
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsTransported T u f₀ f) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : ℝ × ℝ) :
    Dt (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (t, x) =
      -((u t x).1 * pd true (f t) x + (u t x).2 * pd false (f t) x) := by
  have hopen : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    hf.smooth.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have h1 := (hasDerivAt_time isOpen_Ioo hopen ht x).deriv
  have h2 := hf.eqn t ht x
  rw [h1, clm_apply_eq] at h2
  unfold pd
  simp only [dir_true, dir_false]
  linarith

private lemma Hs_sub_tendsto_of_famTendsto {T : ℝ} {θn : ℕ → ℝ → ℝ × ℝ → ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    (hspn : ∀ n, ∀ t ∈ Icc 0 T, SP (θn n t)) (hsp : ∀ t ∈ Icc 0 T, SP (θ t))
    (hθ : FamTendsto T θn θ) (s : ℕ) :
    ∀ η > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, Hs s (fun z => θn n t z - θ t z) ≤ η := by
  intro η hη
  set W : ℝ := ((words s).card : ℝ) * volume.real Q + 1
  have hW_pos : 0 < W := by
    have : 0 ≤ ((words s).card : ℝ) * volume.real Q :=
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    linarith
  set B : ℝ := √(η / W)
  have hB_pos : 0 < B := Real.sqrt_pos.2 (div_pos hη hW_pos)
  have hforall : ∀ i ≤ s, ∃ Ni, ∀ n ≥ Ni, ∀ t ∈ Icc 0 T, ∀ z,
      ‖iteratedFDeriv ℝ i (fun z => θn n t z - θ t z) z‖ ≤ B := by
    intro i _
    obtain ⟨Ni, hNi⟩ := hθ i B hB_pos
    refine ⟨Ni, fun n hn t ht z => ?_⟩
    have hdiff_eq : iteratedFDeriv ℝ i (fun w => θn n t w - θ t w) z =
        iteratedFDeriv ℝ i (θn n t) z - iteratedFDeriv ℝ i (θ t) z :=
      iteratedFDeriv_sub_apply ((hspn n t ht).1.contDiffAt.of_le (by exact_mod_cast le_top))
        ((hsp t ht).1.contDiffAt.of_le (by exact_mod_cast le_top))
    rw [hdiff_eq]
    exact hNi n hn t ht z
  choose Ni hNi using hforall
  refine ⟨(Finset.range (s + 1)).sup (fun i => if hi : i ≤ s then Ni i hi else 0), fun n hn t ht => ?_⟩
  have hB_all : ∀ i ≤ s, ∀ z, ‖iteratedFDeriv ℝ i (fun w => θn n t w - θ t w) z‖ ≤ B := by
    intro i hi z
    have hle : Ni i hi ≤ n := by
      have hmem : i ∈ Finset.range (s + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
      have hsup := Finset.le_sup (f := fun i => if hi : i ≤ s then Ni i hi else 0) hmem
      simp only [hi, ↓reduceDIte] at hsup
      exact hsup.trans hn
    exact hNi i hi n hle t ht z
  have hHs := Hs_le_of_iteratedFDeriv_le ((hspn n t ht).sub (hsp t ht)) hB_all
  calc Hs s (fun z => θn n t z - θ t z)
      ≤ ((words s).card : ℝ) * (B ^ 2 * volume.real Q) := hHs
    _ = (((words s).card : ℝ) * volume.real Q) * B ^ 2 := by ring
    _ ≤ W * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
    _ = W * (η / W) := by rw [Real.sq_sqrt (div_pos hη hW_pos).le]
    _ = η := mul_div_cancel₀ η hW_pos.ne'

private lemma Hs_sub_tendsto_of_smoothTendsto {f₀n : ℕ → ℝ × ℝ → ℝ} {f₀ : ℝ × ℝ → ℝ}
    (hspn : ∀ n, SP (f₀n n)) (hsp : SP f₀) (hf₀ : SmoothTendsto f₀n f₀) (s : ℕ) :
    ∀ η > 0, ∃ N, ∀ n ≥ N, Hs s (fun z => f₀n n z - f₀ z) ≤ η := by
  have hfam : FamTendsto 0 (fun n _ => f₀n n) (fun _ => f₀) := fun k ε hε => by
    obtain ⟨N, hN⟩ := hf₀ k ε hε
    exact ⟨N, fun n hn _ _ z => hN n hn z⟩
  intro η hη
  obtain ⟨N, hN⟩ := Hs_sub_tendsto_of_famTendsto (T := 0) (fun n _ _ => hspn n) (fun _ _ => hsp) hfam s η hη
  exact ⟨N, fun n hn => hN n hn 0 ⟨le_rfl, le_rfl⟩⟩

private lemma gronwall_linear {E : ℝ → ℝ} {T K B : ℝ} (hT : 0 < T) (hK : 0 < K) (hB : 0 ≤ B)
    (hc : ContinuousOn E (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ E t ∧ deriv E t ≤ K * E t + B) :
    ∀ t ∈ Icc 0 T, E t ≤ exp (K * t) * (E 0 + B / K) := by
  let φ : ℝ → ℝ := fun t => exp (-K * t) * (E t + B / K)
  have hφ_c : ContinuousOn φ (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hc.add continuousOn_const)
  have hφ_anti : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_c ?_ ?_
    · rw [interior_Icc]
      intro t ht
      exact (((hasDerivAt_id t).const_mul (-K)).exp.mul
        ((hd t ht).1.hasDerivAt.add_const (B / K))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hder : HasDerivAt φ
          ((-K * exp (-K * t)) * (E t + B / K) + exp (-K * t) * deriv E t) t := by
        have h1 : HasDerivAt (fun s => exp (-K * s)) (exp (-K * t) * (-K * 1)) t :=
          ((hasDerivAt_id t).const_mul (-K)).exp
        have h2 : HasDerivAt (fun s => E s + B / K) (deriv E t) t :=
          (hd t ht).1.hasDerivAt.add_const (B / K)
        convert h1.mul h2 using 1; ring
      rw [hder.deriv]
      have hfact : (-K * exp (-K * t)) * (E t + B / K) + exp (-K * t) * deriv E t =
          exp (-K * t) * (deriv E t - (K * E t + B)) := by
        have hKB : K * (B / K) = B := mul_div_cancel₀ B hK.ne'
        linear_combination -exp (-K * t) * hKB
      rw [hfact]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.2 (hd t ht).2)
  intro t ht
  have hle : φ t ≤ φ 0 := hφ_anti ⟨le_rfl, hT.le⟩ ht ht.1
  simp only [φ, mul_zero, exp_zero, one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (exp_pos (K * t)).le
  rw [← mul_assoc, ← exp_add, show K * t + -K * t = 0 by ring, exp_zero, one_mul] at hmul
  have : 0 ≤ B / K := div_nonneg hB hK.le
  linarith

/-- Proof of `SQG.transported_tendsto`: transported scalars depend continuously on the solution
and on their initial values in `C^∞` uniformly on `[0, T]`. -/
theorem transported_tendsto_proof {T : ℝ} (hT : 0 ≤ T) {θ₀n : ℕ → ℝ × ℝ → ℝ} {θ₀ : ℝ × ℝ → ℝ}
    {θn : ℕ → ℝ → ℝ × ℝ → ℝ} {un : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ} {θ : ℝ → ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ × ℝ} (hn : ∀ n, SmoothSolutionOn (θ₀n n) T (θn n) (un n))
    (h : SmoothSolutionOn θ₀ T θ u) (hθ : FamTendsto T θn θ)
    {f₀n : ℕ → ℝ × ℝ → ℝ} {f₀ : ℝ × ℝ → ℝ} {fn : ℕ → ℝ → ℝ × ℝ → ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf₀ : SmoothTendsto f₀n f₀) (hfn : ∀ n, IsTransported T (un n) (f₀n n) (fn n))
    (hf : IsTransported T u f₀ f) : FamTendsto T fn f := by
  rcases hT.eq_or_lt with rfl | hTpos
  · intro k ε hε
    obtain ⟨N, hN⟩ := hf₀ k ε hε
    refine ⟨N, fun n hn' t ht z => ?_⟩
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, (hfn n).init, hf.init]
    exact hN n hn' z
  intro k ε hε
  set s : ℕ := max (k + 2) 4
  have hks : k + 2 ≤ s := le_max_left _ _
  have hs4 : 4 ≤ s := le_max_right _ _
  have hs3 : 3 ≤ s := by omega
  have hSu : UniqueDiffOn ℝ (Icc (0 : ℝ) T) := uniqueDiffOn_Icc hTpos
  -- Uniform `H^{s+1}` bound on `f` and `H^s` bound on `θ` over `[0, T]`
  obtain ⟨Mf_raw, hMf_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((isTransported_fam hf).continuousOn_Hs hSu (s + 1))
  set Mf : ℝ := max Mf_raw 0
  have hMf_nn : 0 ≤ Mf := le_max_right _ _
  have hMf : ∀ t ∈ Icc 0 T, Hs (s + 1) (f t) ≤ Mf := fun t ht =>
    ((le_abs_self _).trans (hMf_raw t ht)).trans (le_max_left _ _)
  obtain ⟨Mθ_raw, hMθ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h.fam.continuousOn_Hs hSu s)
  set Mθ : ℝ := max Mθ_raw 0
  have hMθ_nn : 0 ≤ Mθ := le_max_right _ _
  have hMθ : ∀ t ∈ Icc 0 T, Hs s (θ t) ≤ Mθ := fun t ht =>
    ((le_abs_self _).trans (hMθ_raw t ht)).trans (le_max_left _ _)
  -- For `n ≥ N_bd`, `Hs s (θn n t) ≤ 2 * Mθ + 2` uniformly on `[0, T]`
  have hθ_Hs := Hs_sub_tendsto_of_famTendsto (fun n t ht => (hn n).sp ht) (fun t ht => h.sp ht) hθ s
  obtain ⟨N_bd, hN_bd⟩ := hθ_Hs 1 zero_lt_one
  have hθn_bd : ∀ n ≥ N_bd, ∀ t ∈ Icc 0 T, Hs s (θn n t) ≤ 2 * Mθ + 2 := by
    intro n hn' t ht
    have heq : θn n t = fun z => (θn n t z - θ t z) + θ t z := by funext z; ring
    rw [heq]
    have hadd := Hs_add_le (((hn n).sp ht).sub (h.sp ht)) (h.sp ht) s
    have h1 := hN_bd n hn' t ht
    have h2 := hMθ t ht
    linarith
  -- Grönwall constants
  set Wc : ℝ := ((words s).card : ℝ)
  have hWc_nn : 0 ≤ Wc := Nat.cast_nonneg _
  have hK0_nn : 0 ≤ K0 s := K0_nonneg s
  set K : ℝ := 4 * Wc * √(K0 s) * √(2 * Mθ + 2) + Wc + 1
  have hK_pos : 0 < K := by positivity
  set Cf : ℝ := 4 * Wc * K0 s * Mf + 1
  have hCf_pos : 0 < Cf := by positivity
  -- Choose `η > 0` small enough so Sobolev embedding gives `≤ ε`
  have hsob_nn : 0 ≤ sobC := sobC_nonneg
  set denom : ℝ := (2 ^ k) ^ 2 * (sobC + 1) * exp (K * T) * (1 + Cf / K)
  have hdenom_pos : 0 < denom := by positivity
  set η : ℝ := ε ^ 2 / denom
  have hη_pos : 0 < η := div_pos (sq_pos_of_pos hε) hdenom_pos
  obtain ⟨N_θ, hN_θ⟩ := hθ_Hs η hη_pos
  have hf0_spn : ∀ n, SP (f₀n n) := fun n => by
    rw [← (hfn n).init]; exact isTransported_sp (hfn n) ⟨le_rfl, hTpos.le⟩
  have hf0_sp : SP f₀ := by
    rw [← hf.init]; exact isTransported_sp hf ⟨le_rfl, hTpos.le⟩
  obtain ⟨N_f, hN_f⟩ := Hs_sub_tendsto_of_smoothTendsto hf0_spn hf0_sp hf₀ s η hη_pos
  refine ⟨max N_bd (max N_θ N_f), fun n hn' t ht z => ?_⟩
  have hn_bd : N_bd ≤ n := le_trans (le_max_left _ _) hn'
  have hn_θ : N_θ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn'
  have hn_f : N_f ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn'
  -- Set up `g(t, z) = fn n t z - f t z` and apply `gronwall_linear` to `E(t) = Hs s (g t)`
  let g : ℝ → ℝ × ℝ → ℝ := fun r w => fn n r w - f r w
  have hg_fam : Fam (Icc 0 T) (fun p => g p.1 p.2) :=
    (isTransported_fam (hfn n)).sub (isTransported_fam hf)
  have hg_o : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    hg_fam.1.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hE_c : ContinuousOn (fun r => Hs s (g r)) (Icc 0 T) := hg_fam.continuousOn_Hs hSu s
  have hE_d : ∀ r ∈ Ioo 0 T, DifferentiableAt ℝ (fun r => Hs s (g r)) r ∧
      deriv (fun r => Hs s (g r)) r ≤ K * Hs s (g r) + Cf * η := by
    intro r hr
    have hrI : r ∈ Icc 0 T := Ioo_subset_Icc_self hr
    have hfn_o : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => fn n p.1 p.2) (Ioo 0 T ×ˢ univ) :=
      (hfn n).smooth.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
    have hf_o : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Ioo 0 T ×ˢ univ) :=
      hf.smooth.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
    -- `Dt g = -(un · ∇g) - ((un - u) · ∇f)`
    let T1 : ℝ × ℝ → ℝ := fun w =>
      (un n r w).1 * pd true (g r) w + (un n r w).2 * pd false (g r) w
    let T2 : ℝ × ℝ → ℝ := fun w =>
      ((un n r w).1 - (u r w).1) * pd true (f r) w + ((un n r w).2 - (u r w).2) * pd false (f r) w
    have hDt_g : (fun w => Dt (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (r, w)) =
        fun w => -(T1 w + T2 w) := by
      funext w
      have d1 := hasDerivAt_time isOpen_Ioo hg_o hr w
      have d2 := (hasDerivAt_time isOpen_Ioo hfn_o hr w).sub (hasDerivAt_time isOpen_Ioo hf_o hr w)
      have d3 := d1.unique d2
      rw [d3, isTransported_Dt_eq (hfn n) hr w, isTransported_Dt_eq hf hr w]
      have hpd1 : pd true (g r) w = pd true (fn n r) w - pd true (f r) w :=
        congrFun (pd_sub (isTransported_sp (hfn n) hrI) (isTransported_sp hf hrI) true) w
      have hpd2 : pd false (g r) w = pd false (fn n r) w - pd false (f r) w :=
        congrFun (pd_sub (isTransported_sp (hfn n) hrI) (isTransported_sp hf hrI) false) w
      simp only [T1, T2, hpd1, hpd2]
      ring
    have hder := hasDerivAt_Hs_slice isOpen_Ioo (convex_Ioo 0 T) hg_o s hr
    rw [hDt_g] at hder
    refine ⟨hder.differentiableAt, ?_⟩
    rw [hder.deriv]
    -- Velocity bounds for `un n r` and `un n r - u r`
    have hvn : VelOf (θn n r) (fun w => (un n r w).1) (fun w => (un n r w).2) :=
      (hn n).velOf hrI
    have hvdiff : VelOf (fun w => θn n r w - θ r w)
        (fun w => (un n r w).1 - (u r w).1) (fun w => (un n r w).2 - (u r w).2) :=
      ((h.vel r hrI).sub ((hn n).vel r hrI) (h.sp hrI).continuous ((hn n).sp hrI).continuous).velOf
        (((hn n).sp hrI).sub (h.sp hrI))
    have hg_sp : SP (g r) := (isTransported_sp (hfn n) hrI).sub (isTransported_sp hf hrI)
    have hf_sp : SP (f r) := isTransported_sp hf hrI
    have hT1_sp : SP T1 := (hvn.sp1.mul (hg_sp.pd true)).add (hvn.sp2.mul (hg_sp.pd false))
    have hT2_sp : SP T2 := (hvdiff.sp1.mul (hf_sp.pd true)).add (hvdiff.sp2.mul (hf_sp.pd false))
    -- Bound each term `w ∈ words s`
    have hterm : ∀ w ∈ words s,
        2 * (∫ w' in Q, pdw w (g r) w' * pdw w (fun y => -(T1 y + T2 y)) w') ≤
          (4 * √(K0 s) * √(2 * Mθ + 2) + 1) * Hs s (g r) + 4 * K0 s * Mf * η := by
      intro w hw
      have hwl : w.length ≤ s := mem_words.mp hw
      have hneg : pdw w (fun y => -(T1 y + T2 y)) = fun y => -(pdw w T1 y + pdw w T2 y) := by
        have h1 := pdw_neg (hT1_sp.add hT2_sp) w
        have h2 := pdw_add hT1_sp hT2_sp w
        funext y; rw [congrFun h1 y, congrFun h2 y]
      rw [hneg]
      have hsplit : ∫ y in Q, pdw w (g r) y * -(pdw w T1 y + pdw w T2 y) =
          -(∫ y in Q, pdw w (g r) y * pdw w T1 y) - (∫ y in Q, pdw w (g r) y * pdw w T2 y) := by
        have hsub : (fun y => pdw w (g r) y * -(pdw w T1 y + pdw w T2 y)) =
            fun y => -(pdw w (g r) y * pdw w T1 y) - pdw w (g r) y * pdw w T2 y := by
          funext y; ring
        have hc1 : Continuous (fun y => -(pdw w (g r) y * pdw w T1 y)) :=
          ((hg_sp.pdw w).continuous.mul (hT1_sp.pdw w).continuous).neg
        have hc2 : Continuous (fun y => pdw w (g r) y * pdw w T2 y) :=
          (hg_sp.pdw w).continuous.mul (hT2_sp.pdw w).continuous
        rw [hsub, integral_sub (integrableOn_Q_real hc1) (integrableOn_Q_real hc2), integral_neg]
      rw [hsplit]
      -- Bound term 1 by commutator estimate `abs_integral_pdw_adv_le`
      have hb1 : |∫ y in Q, pdw w (g r) y * pdw w T1 y| ≤
          2 * √(K0 s) * √(2 * Mθ + 2) * Hs s (g r) := by
        have hc := abs_integral_pdw_adv_le hvn.sp1 hvn.sp2 hvn.div hg_sp hs4 hwl
        have hs1 : √(Hs s (fun y => (un n r y).1)) ≤ √(2 * Mθ + 2) :=
          Real.sqrt_le_sqrt ((hvn.Hs_le1 s).trans (hθn_bd n hn_bd r hrI))
        have hs2 : √(Hs s (fun y => (un n r y).2)) ≤ √(2 * Mθ + 2) :=
          Real.sqrt_le_sqrt ((hvn.Hs_le2 s).trans (hθn_bd n hn_bd r hrI))
        refine hc.trans ?_
        have : √(K0 s) * (√(Hs s fun y => (un n r y).1) + √(Hs s fun y => (un n r y).2)) ≤
            √(K0 s) * (2 * √(2 * Mθ + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        calc √(K0 s) * (√(Hs s fun y => (un n r y).1) + √(Hs s fun y => (un n r y).2)) * Hs s (g r)
            ≤ √(K0 s) * (2 * √(2 * Mθ + 2)) * Hs s (g r) :=
              mul_le_mul_of_nonneg_right this (Hs_nonneg _ _)
          _ = 2 * √(K0 s) * √(2 * Mθ + 2) * Hs s (g r) := by ring
      -- Bound term 2 by Cauchy–Schwarz + `N2_pdw_adv_le` + AM–GM
      have hb2 : 2 * |∫ y in Q, pdw w (g r) y * pdw w T2 y| ≤
          Hs s (g r) + 4 * K0 s * Mf * η := by
        have hcs := abs_integral_mul_le (hg_sp.pdw w).continuous (hT2_sp.pdw w).continuous
        have hN1 : N2 (pdw w (g r)) ≤ Hs s (g r) := N2_pdw_le_Hs hwl (g r)
        have hN2 : N2 (pdw w T2) ≤ 4 * K0 s * Mf * η := by
          have h1 := N2_pdw_adv_le hvdiff.sp1 hvdiff.sp2 hf_sp hs3 hwl
          have hv1 : Hs s (fun y => (un n r y).1 - (u r y).1) ≤ η :=
            (hvdiff.Hs_le1 s).trans (hN_θ n hn_θ r hrI)
          have hv2 : Hs s (fun y => (un n r y).2 - (u r y).2) ≤ η :=
            (hvdiff.Hs_le2 s).trans (hN_θ n hn_θ r hrI)
          have hmf : Hs (s + 1) (f r) ≤ Mf := hMf r hrI
          refine h1.trans ?_
          have hprod : (Hs s (fun y => (un n r y).1 - (u r y).1) +
              Hs s (fun y => (un n r y).2 - (u r y).2)) * Hs (s + 1) (f r) ≤ (2 * η) * Mf :=
            mul_le_mul (by linarith) hmf (Hs_nonneg _ _) (by linarith)
          calc 2 * K0 s * ((Hs s (fun y => (un n r y).1 - (u r y).1) +
                Hs s (fun y => (un n r y).2 - (u r y).2)) * Hs (s + 1) (f r))
              ≤ 2 * K0 s * ((2 * η) * Mf) := mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = 4 * K0 s * Mf * η := by ring
        have hmul : √(N2 (pdw w (g r))) * √(N2 (pdw w T2)) ≤
            √(Hs s (g r)) * √(4 * K0 s * Mf * η) :=
          mul_le_mul (Real.sqrt_le_sqrt hN1) (Real.sqrt_le_sqrt hN2)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hamgm : 2 * (√(Hs s (g r)) * √(4 * K0 s * Mf * η)) ≤
            Hs s (g r) + 4 * K0 s * Mf * η := by
          have hsq : 0 ≤ (√(Hs s (g r)) - √(4 * K0 s * Mf * η)) ^ 2 := sq_nonneg _
          have hs1 : √(Hs s (g r)) ^ 2 = Hs s (g r) := Real.sq_sqrt (Hs_nonneg _ _)
          have hs2 : √(4 * K0 s * Mf * η) ^ 2 = 4 * K0 s * Mf * η :=
            Real.sq_sqrt (by positivity)
          nlinarith
        linarith
      have ha1 := neg_le_abs (∫ y in Q, pdw w (g r) y * pdw w T1 y)
      have ha2 := neg_le_abs (∫ y in Q, pdw w (g r) y * pdw w T2 y)
      linarith
    rw [Finset.mul_sum]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hnn_g : 0 ≤ Hs s (g r) := Hs_nonneg _ _
    refine hsum.trans ?_
    have hexp : Wc * ((4 * √(K0 s) * √(2 * Mθ + 2) + 1) * Hs s (g r) + 4 * K0 s * Mf * η) =
        (4 * Wc * √(K0 s) * √(2 * Mθ + 2) + Wc) * Hs s (g r) + (4 * Wc * K0 s * Mf) * η := by ring
    rw [hexp]
    simp only [K, Cf]
    nlinarith
  have hE_gron := gronwall_linear hTpos hK_pos (by positivity) hE_c hE_d t ht
  have hE0_le : Hs s (g 0) ≤ η := by
    have heq : g 0 = fun w => f₀n n w - f₀ w := by
      funext w; simp only [g, (hfn n).init, hf.init]
    rw [heq]; exact hN_f n hn_f
  have hE_bd : Hs s (g t) ≤ exp (K * T) * (1 + Cf / K) * η := by
    have hexp_le : exp (K * t) ≤ exp (K * T) := exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 hK_pos.le)
    calc Hs s (g t) ≤ exp (K * t) * (Hs s (g 0) + Cf * η / K) := hE_gron
      _ ≤ exp (K * T) * (η + Cf * η / K) :=
          mul_le_mul hexp_le (by linarith) (add_nonneg (Hs_nonneg _ _) (by positivity)) (exp_pos _).le
      _ = exp (K * T) * (1 + Cf / K) * η := by ring
  -- Sobolev embedding `C^k` from `H^s`
  have hg_sp_t : SP (g t) := (isTransported_sp (hfn n) ht).sub (isTransported_sp hf ht)
  have hfd_sub : iteratedFDeriv ℝ k (fn n t) z - iteratedFDeriv ℝ k (f t) z =
      iteratedFDeriv ℝ k (g t) z :=
    (iteratedFDeriv_sub_apply ((isTransported_sp (hfn n) ht).1.contDiffAt.of_le (by exact_mod_cast le_top))
      ((isTransported_sp hf ht).1.contDiffAt.of_le (by exact_mod_cast le_top))).symm
  rw [hfd_sub]
  refine (norm_iteratedFDeriv_le_Hs hg_sp_t hks z).trans ?_
  have hsq_le : (2 ^ k * √(sobC * Hs s (g t))) ^ 2 ≤ ε ^ 2 := by
    have hmul : (2 ^ k * √(sobC * Hs s (g t))) ^ 2 = (2 ^ k) ^ 2 * (sobC * Hs s (g t)) := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hsob_nn (Hs_nonneg _ _))]
    rw [hmul]
    have hHs_nn : 0 ≤ Hs s (g t) := Hs_nonneg _ _
    calc (2 ^ k) ^ 2 * (sobC * Hs s (g t))
        ≤ (2 ^ k) ^ 2 * ((sobC + 1) * (exp (K * T) * (1 + Cf / K) * η)) := by
          gcongr; linarith
      _ = denom * (ε ^ 2 / denom) := by simp only [denom, η]; ring
      _ = ε ^ 2 := mul_div_cancel₀ _ hdenom_pos.ne'
  nlinarith [Real.sqrt_nonneg (sobC * Hs s (g t)), sq_nonneg (2 ^ k * √(sobC * Hs s (g t)) - ε)]

end ChoiceAux
