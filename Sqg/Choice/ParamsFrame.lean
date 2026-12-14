/-
Elementary parameter inequalities, frame continuity, and numerical bounds for `Fields.lean`
and `Main.lean`:
- `exists_orders` (Section 5.2)
- `FrameContOK` helpers (continuity of `g, e, O, ν, δ, R, a, b_*, newMatrix`)
- `FrameNumOK` & `params_valid` scale inequalities from `Skeleton/Params.lean`
-/
import Sqg.Choice.Basic

open Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

/-! ### Growth of `L_j` and `exists_orders` -/

lemma L_ge_two_pow (L1 : ℝ) (h2 : 2 ≤ L1) (j : ℕ) (hj : 1 ≤ j) :
    L1 + (j - 1 : ℕ) * (1 / 4 : ℝ) ≤ Params.L L1 j := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp [Params.L_one]
  | succ j hj ih =>
    have h1 : 1 ≤ L1 := by linarith
    have hL : 2 ≤ Params.L L1 j := h2.trans (Params.L1_le_L L1 j h1 hj)
    have hLpos : 0 < Params.L L1 j := by linarith
    have hstep : Params.L L1 j + 1 / 4 ≤ Params.L L1 (j + 1) := by
      rw [Params.L_succ L1 j (by linarith)]
      have h54 : (5 / 4 : ℝ) = 1 + 1 / 4 := by norm_num
      rw [h54, rpow_add hLpos, rpow_one]
      have h2r : (1.15 : ℝ) ≤ Params.L L1 j ^ (1 / 4 : ℝ) := by
        have h115 : (1.15 : ℝ) ^ 4 ≤ 2 := by norm_num
        have hpow : (1.15 : ℝ) ^ 4 ≤ Params.L L1 j := h115.trans hL
        have h4 : (Params.L L1 j ^ (1 / 4 : ℝ)) ^ 4 = Params.L L1 j := by
          rw [← rpow_natCast, ← rpow_mul hLpos.le]; norm_num
        rw [← h4] at hpow
        exact (pow_le_pow_iff_left₀ (by norm_num) (rpow_nonneg hLpos.le _) (by norm_num)).1 hpow
      nlinarith
    have hsub : ((j + 1 - 1 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
      have : j + 1 - 1 = (j - 1) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hsub]
    linarith

lemma L_tendsto_atTop {L1 : ℝ} (h2 : 2 ≤ L1) :
    Tendsto (fun j => Params.L L1 j) atTop atTop := by
  have h1 : Tendsto (fun j : ℕ => ((j : ℝ) - 1) * (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (by norm_num)
  have h2' : Tendsto (fun j : ℕ => L1 + ((j : ℝ) - 1) * (1 / 4 : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop h1
  refine tendsto_atTop_mono' atTop ?_ h2'
  filter_upwards [eventually_ge_atTop 1] with j hj
  have := L_ge_two_pow L1 h2 j hj
  rwa [Nat.cast_sub hj, Nat.cast_one] at this

lemma L_mono {L1 : ℝ} (h1 : 1 ≤ L1) {i j : ℕ} (hij : i ≤ j) :
    Params.L L1 i ≤ Params.L L1 j := by
  unfold Params.L
  refine rpow_le_rpow_of_exponent_le h1 ?_
  refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  linarith

theorem exists_orders_proof (Lm : ℕ → ℝ) (n₀ : ℕ) {L1 : ℝ} (h2 : 2 ≤ L1) (h : Lm n₀ ≤ L1) :
    ∃ mj : ℕ → ℕ, (∀ j, 1 ≤ j → Lm (mj j) ≤ Params.L L1 j) ∧ (∀ j, n₀ ≤ mj j) ∧
      ∀ k : ℕ, ∃ j₀ : ℕ, ∀ j ≥ j₀, k ≤ mj j := by
  classical
  have h1 : 1 ≤ L1 := by linarith
  let S : ℕ → Finset ℕ := fun j =>
    (Finset.Icc n₀ (j + n₀)).filter (fun m => Lm m ≤ Params.L L1 j)
  have hmem : ∀ j, 1 ≤ j → n₀ ∈ S j := by
    intro j hj
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, by omega⟩, h.trans (Params.L1_le_L L1 j h1 hj)⟩
  let mj : ℕ → ℕ := fun j => if hj : 1 ≤ j then (S j).max' ⟨n₀, hmem j hj⟩ else n₀
  refine ⟨mj, ?_, ?_, ?_⟩
  · intro j hj
    simp only [mj, dite_eq_left hj]
    have hmax := Finset.max'_mem (S j) ⟨n₀, hmem j hj⟩
    exact (Finset.mem_filter.1 hmax).2
  · intro j
    by_cases hj : 1 ≤ j
    · simp only [mj, dite_eq_left hj]
      exact Finset.le_max' (S j) n₀ (hmem j hj)
    · simp only [mj, dite_eq_right hj, le_rfl]
  · intro k
    set m : ℕ := max k n₀
    obtain ⟨j₁, hj₁⟩ := (tendsto_atTop.1 (L_tendsto_atTop h2) (Lm m)).exists_forall_of_atTop
    refine ⟨max (max j₁ 1) m, fun j hj => ?_⟩
    have hj1 : 1 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
    have hjj1 : j₁ ≤ j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
    have hjm : m ≤ j := le_trans (le_max_right _ _) hj
    have hmS : m ∈ S j := by
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_max_right _ _, by omega⟩, hj₁ j hjj1⟩
    simp only [mj, dite_eq_left hj1]
    exact (le_max_left k n₀).trans (Finset.le_max' (S j) m hmS)

/-! ### Uniform convergence algebra on `[0, T]` -/

lemma real_tendsto_unif_add {T : ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |fn n t - f t| ≤ ε)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |(fn n t + gn n t) - (f t + g t)| ≤ ε := by
  intro ε hε
  obtain ⟨N₁, h₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn t ht => ?_⟩
  have e : fn n t + gn n t - (f t + g t) = (fn n t - f t) + (gn n t - g t) := by ring
  rw [e]
  have a1 := h₁ n (le_trans (le_max_left _ _) hn) t ht
  have a2 := h₂ n (le_trans (le_max_right _ _) hn) t ht
  exact (abs_add_le _ _).trans (by linarith)

lemma real_tendsto_unif_mul {T : ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hfb : ∀ t ∈ Icc 0 T, |f t| ≤ Bf) (hgb : ∀ t ∈ Icc 0 T, |g t| ≤ Bg)
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |fn n t - f t| ≤ ε)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |fn n t * gn n t - f t * g t| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, h₀⟩ := hf 1 one_pos
  obtain ⟨N₁, h₁⟩ := hf (ε / (2 * (Bg + 1))) (by positivity)
  obtain ⟨N₂, h₂⟩ := hg (ε / (2 * (Bf + 1))) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), fun n hn t ht => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hfn : |fn n t| ≤ Bf + 1 := by
    have := abs_sub_abs_le_abs_sub (fn n t) (f t)
    linarith [h₀ n hn0 t ht, hfb t ht]
  have e : fn n t * gn n t - f t * g t = fn n t * (gn n t - g t) + (fn n t - f t) * g t := by ring
  rw [e]
  have t1 : |fn n t * (gn n t - g t)| ≤ ε / 2 := by
    rw [abs_mul]
    calc |fn n t| * |gn n t - g t| ≤ (Bf + 1) * (ε / (2 * (Bf + 1))) :=
          mul_le_mul hfn (h₂ n hn2 t ht) (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  have t2 : |(fn n t - f t) * g t| ≤ ε / 2 := by
    rw [abs_mul]
    calc |fn n t - f t| * |g t| ≤ (ε / (2 * (Bg + 1))) * (Bg + 1) :=
          mul_le_mul (h₁ n hn1 t ht) (by linarith [hgb t ht]) (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  exact (abs_add_le _ _).trans (by linarith)

lemma real_tendsto_unif_inv {T : ℝ} {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {m : ℝ} (hm : 0 < m) (hfm : ∀ t ∈ Icc 0 T, m ≤ f t)
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |fn n t - f t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |(fn n t)⁻¹ - (f t)⁻¹| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, h₀⟩ := hf (m / 2) (by positivity)
  obtain ⟨N₁, h₁⟩ := hf (ε * m ^ 2 / 2) (by positivity)
  refine ⟨max N₀ N₁, fun n hn t ht => ?_⟩
  have hfnm : m / 2 ≤ fn n t := by
    have := (abs_le.1 (h₀ n (le_trans (le_max_left _ _) hn) t ht)).1
    linarith [hfm t ht]
  have hfnpos : 0 < fn n t := by linarith
  have hfpos : 0 < f t := by linarith [hfm t ht]
  have e : (fn n t)⁻¹ - (f t)⁻¹ = (f t - fn n t) / (fn n t * f t) := by
    field_simp
  rw [e, abs_div, abs_sub_comm, abs_of_pos (mul_pos hfnpos hfpos)]
  have hden : m ^ 2 / 2 ≤ fn n t * f t := by nlinarith [hfm t ht]
  calc |fn n t - f t| / (fn n t * f t) ≤ (ε * m ^ 2 / 2) / (m ^ 2 / 2) := by
        apply div_le_div₀ (by positivity) (h₁ n (le_trans (le_max_right _ _) hn) t ht)
          (by positivity) hden
    _ = ε := by field_simp

lemma continuousOn_bound {T : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T)) :
    ∃ B ≥ 0, ∀ t ∈ Icc 0 T, |f t| ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max B 0, le_max_right _ _, fun t ht => ?_⟩
  have h1 : |f t| ≤ B := by simpa [Real.norm_eq_abs] using hB t ht
  exact h1.trans (le_max_left _ _)

lemma continuousOn_pos_lower {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 T))
    (hpos : ∀ t ∈ Icc 0 T, 0 < f t) : ∃ m > 0, ∀ t ∈ Icc 0 T, m ≤ f t := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 hT⟩ hf
  exact ⟨f t₀, hpos t₀ ht₀, fun t ht => hmin ht⟩

lemma linearFlow_continuousOn {M F : ℝ → Mat2} {T : ℝ} (hF : IsLinearFlow M T F) :
    ContinuousOn F (Icc 0 T) :=
  continuousOn_of_entries fun i j _t ht => (hF.entry ht i j).continuousWithinAt

lemma mat_mul_continuousOn {T : ℝ} {A B : ℝ → Mat2}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) :
    ContinuousOn (fun t => A t * B t) (Icc 0 T) := by
  refine continuousOn_of_entries fun i j => ?_
  have h0 : ContinuousOn (fun t => A t i 0 * B t 0 j) (Icc 0 T) :=
    (continuousOn_entry hA i 0).mul (continuousOn_entry hB 0 j)
  have h1 : ContinuousOn (fun t => A t i 1 * B t 1 j) (Icc 0 T) :=
    (continuousOn_entry hA i 1).mul (continuousOn_entry hB 1 j)
  exact (h0.add h1).congr fun _ _ => by simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma mat_transpose_continuousOn {T : ℝ} {A : ℝ → Mat2} (hA : ContinuousOn A (Icc 0 T)) :
    ContinuousOn (fun t => (A t).transpose) (Icc 0 T) :=
  continuousOn_of_entries fun i j => continuousOn_entry hA j i

lemma matTendsto_entry {T : ℝ} {An : ℕ → ℝ → Mat2} {A : ℝ → Mat2}
    (h : MatTendstoUniformly T An A) (i j : Fin 2) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |An n t i j - A t i j| ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn t ht => (abs_entry_le_frob (An n t - A t) i j).trans (hN n hn t ht)⟩

lemma matTendsto_of_entries {T : ℝ} {An : ℕ → ℝ → Mat2} {A : ℝ → Mat2}
    (h : ∀ i j : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |An n t i j - A t i j| ≤ ε) :
    MatTendstoUniformly T An A := by
  intro ε hε
  obtain ⟨N00, h00⟩ := h 0 0 (ε / 2) (by positivity)
  obtain ⟨N01, h01⟩ := h 0 1 (ε / 2) (by positivity)
  obtain ⟨N10, h10⟩ := h 1 0 (ε / 2) (by positivity)
  obtain ⟨N11, h11⟩ := h 1 1 (ε / 2) (by positivity)
  refine ⟨max (max N00 N01) (max N10 N11), fun n hn t ht => ?_⟩
  have hbd : ∀ i j : Fin 2, |(An n t - A t) i j| ≤ ε / 2 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) t ht
    · exact h01 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn) t ht
    · exact h10 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) t ht
    · exact h11 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) t ht
  exact (frob_le_of_entries hbd).trans (by linarith)

/-! ### Frame continuity helpers -/

lemma frame_g_continuousOn {M F : ℝ → Mat2} {T : ℝ} (hF : IsLinearFlow M T F) :
    ContinuousOn (Frame.g F) (Icc 0 T) := by
  have hc := linearFlow_continuousOn hF
  unfold Frame.g
  exact (((continuousOn_entry hc 0 0).pow 2).add ((continuousOn_entry hc 1 0).pow 2)).sqrt

lemma frame_g_tendsto {T : ℝ} {Fn : ℕ → ℝ → Mat2} {F : ℝ → Mat2}
    (hF : MatTendstoUniformly T Fn F) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |Frame.g (Fn n) t - Frame.g F t| ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := hF (ε / 2) (by positivity)
  refine ⟨N, fun n hn t ht => ?_⟩
  set a := Fn n t 0 0; set b := Fn n t 1 0
  set c := F t 0 0; set d := F t 1 0
  have h1 : |a - c| ≤ ε / 2 := (abs_entry_le_frob (Fn n t - F t) 0 0).trans (hN n hn t ht)
  have h2 : |b - d| ≤ ε / 2 := (abs_entry_le_frob (Fn n t - F t) 1 0).trans (hN n hn t ht)
  have htri : |√(a ^ 2 + b ^ 2) - √(c ^ 2 + d ^ 2)| ≤ |a - c| + |b - d| := by
    have hcs : a * c + b * d ≤ √(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (a * d - b * c)]))
    have hsq : (√(a ^ 2 + b ^ 2) - √(c ^ 2 + d ^ 2)) ^ 2 ≤ (a - c) ^ 2 + (b - d) ^ 2 := by
      have s1 : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      have s2 : √(c ^ 2 + d ^ 2) ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hsq2 : (a - c) ^ 2 + (b - d) ^ 2 ≤ (|a - c| + |b - d|) ^ 2 := by
      nlinarith [sq_abs (a - c), sq_abs (b - d), mul_nonneg (abs_nonneg (a - c)) (abs_nonneg (b - d))]
    have hle : (√(a ^ 2 + b ^ 2) - √(c ^ 2 + d ^ 2)) ^ 2 ≤ (|a - c| + |b - d|) ^ 2 := hsq.trans hsq2
    rw [← sq_abs (√(a ^ 2 + b ^ 2) - √(c ^ 2 + d ^ 2))] at hle
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).1 hle
  exact htri.trans (by linarith)

lemma frame_e_tendsto {M F : ℝ → Mat2} {T : ℝ} (hT : 0 ≤ T) (hF : IsLinearFlow M T F)
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) {Fn : ℕ → ℝ → Mat2}
    (hcF : MatTendstoUniformly T Fn F) (k : Fin 2) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |Frame.e (Fn n) t k - Frame.e F t k| ≤ ε := by
  have hg_cont := frame_g_continuousOn hF
  obtain ⟨m, hm, hgm⟩ := continuousOn_pos_lower hT hg_cont (fun t ht => hF.g_pos htr ht)
  have hinv := real_tendsto_unif_inv hm hgm (frame_g_tendsto hcF)
  have hfc := linearFlow_continuousOn hF
  obtain ⟨B0, hB0, hb0⟩ := continuousOn_bound (continuousOn_entry hfc 0 0)
  obtain ⟨B1, hB1, hb1⟩ := continuousOn_bound (continuousOn_entry hfc 1 0)
  have hginvb : ∀ t ∈ Icc 0 T, |(Frame.g F t)⁻¹| ≤ m⁻¹ := fun t ht => by
    rw [abs_of_pos (inv_pos.2 (hF.g_pos htr ht))]
    exact inv_anti₀ hm (hgm t ht)
  fin_cases k
  · have h := real_tendsto_unif_mul hB0 (inv_nonneg.2 hm.le) hb0 hginvb
      (matTendsto_entry hcF 0 0) hinv
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn t ht => by simpa [Frame.e, div_eq_mul_inv] using hN n hn t ht⟩
  · have h := real_tendsto_unif_mul hB1 (inv_nonneg.2 hm.le) hb1 hginvb
      (matTendsto_entry hcF 1 0) hinv
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn t ht => by simpa [Frame.e, div_eq_mul_inv] using hN n hn t ht⟩

lemma frame_O_continuousOn {M F : ℝ → Mat2} {T : ℝ} (hF : IsLinearFlow M T F)
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) :
    ContinuousOn (Frame.O F) (Icc 0 T) := by
  have hfc := linearFlow_continuousOn hF
  have hgc := frame_g_continuousOn hF
  have hgne : ∀ t ∈ Icc 0 T, Frame.g F t ≠ 0 := fun t ht => (hF.g_pos htr ht).ne'
  have he0 : ContinuousOn (fun t => Frame.e F t 0) (Icc 0 T) :=
    (continuousOn_entry hfc 0 0).div hgc hgne
  have he1 : ContinuousOn (fun t => Frame.e F t 1) (Icc 0 T) :=
    (continuousOn_entry hfc 1 0).div hgc hgne
  refine continuousOn_of_entries fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact he0.congr fun _ _ => by simp [Frame.O]
  · exact he1.neg.congr fun _ _ => by simp [Frame.O]
  · exact he1.congr fun _ _ => by simp [Frame.O]
  · exact he0.congr fun _ _ => by simp [Frame.O]

lemma frame_O_tendsto {M F : ℝ → Mat2} {T : ℝ} (hT : 0 ≤ T) (hF : IsLinearFlow M T F)
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) {Fn : ℕ → ℝ → Mat2}
    (hcF : MatTendstoUniformly T Fn F) :
    MatTendstoUniformly T (fun n => Frame.O (Fn n)) (Frame.O F) := by
  refine matTendsto_of_entries fun i j ε hε => ?_
  fin_cases i <;> fin_cases j
  · obtain ⟨N, hN⟩ := frame_e_tendsto hT hF htr hcF 0 ε hε
    exact ⟨N, fun n hn t ht => by simpa [Frame.O] using hN n hn t ht⟩
  · obtain ⟨N, hN⟩ := frame_e_tendsto hT hF htr hcF 1 ε hε
    refine ⟨N, fun n hn t ht => ?_⟩
    have h1 := hN n hn t ht
    change |-Frame.e (Fn n) t 1 - -Frame.e F t 1| ≤ ε
    rw [show -Frame.e (Fn n) t 1 - -Frame.e F t 1 = -(Frame.e (Fn n) t 1 - Frame.e F t 1) by ring,
      abs_neg]
    exact h1
  · obtain ⟨N, hN⟩ := frame_e_tendsto hT hF htr hcF 1 ε hε
    exact ⟨N, fun n hn t ht => by simpa [Frame.O] using hN n hn t ht⟩
  · obtain ⟨N, hN⟩ := frame_e_tendsto hT hF htr hcF 0 ε hε
    exact ⟨N, fun n hn t ht => by simpa [Frame.O] using hN n hn t ht⟩

lemma mat_mul_tendsto {T : ℝ} {An Bn : ℕ → ℝ → Mat2} {A B : ℝ → Mat2}
    (hAc : ContinuousOn A (Icc 0 T)) (hBc : ContinuousOn B (Icc 0 T))
    (hA : MatTendstoUniformly T An A) (hB : MatTendstoUniformly T Bn B) :
    MatTendstoUniformly T (fun n t => An n t * Bn n t) (fun t => A t * B t) := by
  refine matTendsto_of_entries fun i j => ?_
  have hterm : ∀ k : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      |An n t i k * Bn n t k j - A t i k * B t k j| ≤ ε := by
    intro k
    obtain ⟨Ba, hBa, hba⟩ := continuousOn_bound (continuousOn_entry hAc i k)
    obtain ⟨Bb, hBb, hbb⟩ := continuousOn_bound (continuousOn_entry hBc k j)
    exact real_tendsto_unif_mul hBa hBb hba hbb (matTendsto_entry hA i k) (matTendsto_entry hB k j)
  have hadd := real_tendsto_unif_add (hterm 0) (hterm 1)
  intro ε hε
  obtain ⟨N, hN⟩ := hadd ε hε
  exact ⟨N, fun n hn t ht => by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hN n hn t ht⟩

lemma mat_transpose_tendsto {T : ℝ} {An : ℕ → ℝ → Mat2} {A : ℝ → Mat2}
    (hA : MatTendstoUniformly T An A) :
    MatTendstoUniformly T (fun n t => (An n t).transpose) (fun t => (A t).transpose) :=
  matTendsto_of_entries fun i j => matTendsto_entry hA j i

lemma mat_smul_tendsto {T : ℝ} {cn : ℕ → ℝ → ℝ} {c : ℝ → ℝ} {An : ℕ → ℝ → Mat2} {A : ℝ → Mat2}
    (hcc : ContinuousOn c (Icc 0 T)) (hAc : ContinuousOn A (Icc 0 T))
    (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |cn n t - c t| ≤ ε)
    (hA : MatTendstoUniformly T An A) :
    MatTendstoUniformly T (fun n t => cn n t • An n t) (fun t => c t • A t) := by
  obtain ⟨Bc, hBc, hbc⟩ := continuousOn_bound hcc
  refine matTendsto_of_entries fun i j => ?_
  obtain ⟨Ba, hBa, hba⟩ := continuousOn_bound (continuousOn_entry hAc i j)
  exact real_tendsto_unif_mul hBc hBa hbc hba hc (matTendsto_entry hA i j)

lemma newMatrix_continuousOn_and_trace (lv : Level) {M F A : ℝ → Mat2}
    (hMc : ContinuousOn M (Icc 0 lv.T)) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    (hF : IsLinearFlow M lv.T F) (hAc : ContinuousOn A (Icc 0 lv.T))
    (hAtr : ∀ t ∈ Icc 0 lv.T, (A t).trace = 0) :
    ContinuousOn (newMatrix lv M F A) (Icc 0 lv.T) ∧
      ∀ t ∈ Icc 0 lv.T, (newMatrix lv M F A t).trace = 0 := by
  have hOc := frame_O_continuousOn hF hMtr
  have hOtc := mat_transpose_continuousOn hOc
  have hconj := mat_mul_continuousOn (mat_mul_continuousOn hOc hAc) hOtc
  have hnuc : ContinuousOn (lv.nu F) (Icc 0 lv.T) :=
    (continuousOn_const.mul (frame_g_continuousOn hF)).div_const _
  constructor
  · exact continuousOn_of_entries fun i j =>
      (continuousOn_entry hMc i j).add (hnuc.mul (continuousOn_entry hconj i j))
  · intro t ht
    unfold newMatrix
    rw [Matrix.trace_add, Matrix.trace_smul, hMtr t ht,
      Frame.trace_conj (A t) (hF.pos hMtr ht), hAtr t ht, smul_zero, add_zero]

lemma newMatrix_tendsto (lv : Level) (hT : 0 ≤ lv.T)
    {Mn Fn An : ℕ → ℝ → Mat2} {M F A : ℝ → Mat2}
    (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0) (hF : IsLinearFlow M lv.T F)
    (hAc : ContinuousOn A (Icc 0 lv.T))
    (hcM : MatTendstoUniformly lv.T Mn M) (hcF : MatTendstoUniformly lv.T Fn F)
    (hcA : MatTendstoUniformly lv.T An A) :
    MatTendstoUniformly lv.T (fun n => newMatrix lv (Mn n) (Fn n) (An n))
      (newMatrix lv M F A) := by
  have hOc := frame_O_continuousOn hF hMtr
  have hOtc := mat_transpose_continuousOn hOc
  have hOA_c := mat_mul_continuousOn hOc hAc
  have hconj_c := mat_mul_continuousOn hOA_c hOtc
  have hOt := frame_O_tendsto hT hF hMtr hcF
  have hconj_t : MatTendstoUniformly lv.T
      (fun n t => Frame.O (Fn n) t * An n t * (Frame.O (Fn n) t).transpose)
      (fun t => Frame.O F t * A t * (Frame.O F t).transpose) :=
    mat_mul_tendsto hOA_c hOtc (mat_mul_tendsto hOc hAc hOt hcA) (mat_transpose_tendsto hOt)
  have hTmem : lv.T ∈ Icc 0 lv.T := right_mem_Icc.2 hT
  have hRpos : 0 < lv.R F := hF.g_pos hMtr hTmem
  have hgt := frame_g_tendsto hcF
  have hRinv_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |(lv.R (Fn n))⁻¹ - (lv.R F)⁻¹| ≤ ε := by
    have hRt : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ _t ∈ Icc 0 lv.T, |lv.R (Fn n) - lv.R F| ≤ ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hgt ε hε
      exact ⟨N, fun n hn _ _ => hN n hn lv.T hTmem⟩
    exact real_tendsto_unif_inv (f := fun _ => lv.R F) hRpos (fun _ _ => le_rfl) hRt
  have hgc := frame_g_continuousOn hF
  obtain ⟨Bg, hBg, hbg⟩ := continuousOn_bound hgc
  have hHg_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lv.H * Frame.g (Fn n) t - lv.H * Frame.g F t| ≤ ε :=
    real_tendsto_unif_mul (abs_nonneg lv.H) hBg (fun _ _ => le_rfl) hbg
      (fun ε hε => ⟨0, fun _ _ _ _ => by simpa using hε.le⟩) hgt
  have hnu_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lv.nu (Fn n) t - lv.nu F t| ≤ ε := by
    have h := real_tendsto_unif_mul (mul_nonneg (abs_nonneg lv.H) hBg)
      (inv_nonneg.2 hRpos.le)
      (fun t ht => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbg t ht) (abs_nonneg _))
      (fun _ _ => by rw [abs_of_pos (inv_pos.2 hRpos)])
      hHg_t hRinv_t
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn t ht => by simpa [Level.nu, div_eq_mul_inv] using hN n hn t ht⟩
  have hnuc : ContinuousOn (lv.nu F) (Icc 0 lv.T) := (continuousOn_const.mul hgc).div_const _
  exact hcM.add' (mat_smul_tendsto hnuc hconj_c hnu_t hconj_t)

lemma frame_bStar_tendsto {M F H : ℝ → Mat2} {T : ℝ} (hT : 0 ≤ T)
    (hF : IsLinearFlow M T F) (hMtr : ∀ t ∈ Icc 0 T, (M t).trace = 0)
    (hHc : ContinuousOn H (Icc 0 T))
    {Fn Hn : ℕ → ℝ → Mat2} (hcH : MatTendstoUniformly T Hn H) (hcF : MatTendstoUniformly T Fn F) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |Frame.bStar (Hn n) (Fn n) t - Frame.bStar H F t| ≤ ε := by
  have he0_t := frame_e_tendsto hT hF hMtr hcF 0
  have he1_t := frame_e_tendsto hT hF hMtr hcF 1
  have hfc := linearFlow_continuousOn hF
  have hgc := frame_g_continuousOn hF
  have hgne : ∀ t ∈ Icc 0 T, Frame.g F t ≠ 0 := fun t ht => (hF.g_pos hMtr ht).ne'
  have he0_c : ContinuousOn (fun t => Frame.e F t 0) (Icc 0 T) :=
    (continuousOn_entry hfc 0 0).div hgc hgne
  have he1_c : ContinuousOn (fun t => Frame.e F t 1) (Icc 0 T) :=
    (continuousOn_entry hfc 1 0).div hgc hgne
  obtain ⟨Be0, hBe0, hbe0⟩ := continuousOn_bound he0_c
  obtain ⟨Be1, hBe1, hbe1⟩ := continuousOn_bound he1_c
  have hb_eq : ∀ (A G : ℝ → Mat2) (t : ℝ),
      Frame.bStar A G t =
        (A t 1 0 + A t 0 1) * (Frame.e G t 0 * Frame.e G t 0 - Frame.e G t 1 * Frame.e G t 1) +
        (2 * (A t 1 1 - A t 0 0)) * (Frame.e G t 0 * Frame.e G t 1) := by
    intro A G t
    simp only [Frame.bStar, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have he00_t := real_tendsto_unif_mul hBe0 hBe0 hbe0 hbe0 he0_t he0_t
  have he11_t := real_tendsto_unif_mul hBe1 hBe1 hbe1 hbe1 he1_t he1_t
  have he01_t := real_tendsto_unif_mul hBe0 hBe1 hbe0 hbe1 he0_t he1_t
  have hneg : ∀ {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ},
      (∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |fn n t - f t| ≤ ε) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, |-fn n t - -f t| ≤ ε := by
    intro fn f h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn t ht => by
      have : -fn n t - -f t = -(fn n t - f t) := by ring
      rw [this, abs_neg]; exact hN n hn t ht⟩
  have hdiff_e_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      |(Frame.e (Fn n) t 0 * Frame.e (Fn n) t 0 - Frame.e (Fn n) t 1 * Frame.e (Fn n) t 1) -
        (Frame.e F t 0 * Frame.e F t 0 - Frame.e F t 1 * Frame.e F t 1)| ≤ ε := by
    simpa [sub_eq_add_neg] using real_tendsto_unif_add he00_t (hneg he11_t)
  have hH1_t := real_tendsto_unif_add (matTendsto_entry hcH 1 0) (matTendsto_entry hcH 0 1)
  have hH2_t : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      |2 * (Hn n t 1 1 - Hn n t 0 0) - 2 * (H t 1 1 - H t 0 0)| ≤ ε := by
    have hsub : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
        |(Hn n t 1 1 - Hn n t 0 0) - (H t 1 1 - H t 0 0)| ≤ ε := by
      simpa [sub_eq_add_neg] using
        real_tendsto_unif_add (matTendsto_entry hcH 1 1) (hneg (matTendsto_entry hcH 0 0))
    intro ε hε
    obtain ⟨N, hN⟩ := hsub (ε / 2) (by positivity)
    refine ⟨N, fun n hn t ht => ?_⟩
    have : 2 * (Hn n t 1 1 - Hn n t 0 0) - 2 * (H t 1 1 - H t 0 0) =
        2 * ((Hn n t 1 1 - Hn n t 0 0) - (H t 1 1 - H t 0 0)) := by ring
    rw [this, abs_mul, abs_of_pos two_pos]
    linarith [hN n hn t ht]
  obtain ⟨BH1, hBH1, hbH1⟩ := continuousOn_bound
    ((continuousOn_entry hHc 1 0).add (continuousOn_entry hHc 0 1))
  obtain ⟨BH2, hBH2, hbH2⟩ := continuousOn_bound
    (continuousOn_const.mul ((continuousOn_entry hHc 1 1).sub (continuousOn_entry hHc 0 0)))
  obtain ⟨BD, hBD, hbD⟩ := continuousOn_bound ((he0_c.mul he0_c).sub (he1_c.mul he1_c))
  obtain ⟨BP, hBP, hbP⟩ := continuousOn_bound (he0_c.mul he1_c)
  have ht1 := real_tendsto_unif_mul hBH1 hBD hbH1 hbD hH1_t hdiff_e_t
  have ht2 := real_tendsto_unif_mul hBH2 hBP hbH2 hbP hH2_t he01_t
  have hall := real_tendsto_unif_add ht1 ht2
  intro ε hε
  obtain ⟨N, hN⟩ := hall ε hε
  exact ⟨N, fun n hn t ht => by rw [hb_eq, hb_eq]; exact hN n hn t ht⟩

lemma delta_tendsto (lv : Level) {M F : ℝ → Mat2} (hT : 0 ≤ lv.T)
    (hF : IsLinearFlow M lv.T F) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    {Fn : ℕ → ℝ → Mat2} (hcF : MatTendstoUniformly lv.T Fn F) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, |lv.delta (Fn n) t - lv.delta F t| ≤ ε := by
  obtain ⟨m, hm, hgm⟩ := continuousOn_pos_lower hT (frame_g_continuousOn hF)
    (fun t ht => hF.g_pos hMtr ht)
  have hinv := real_tendsto_unif_inv hm hgm (frame_g_tendsto hcF)
  intro ε hε
  obtain ⟨N, hN⟩ := hinv (ε / (|lv.w| + 1)) (by positivity)
  refine ⟨N, fun n hn t ht => ?_⟩
  have e : lv.delta (Fn n) t - lv.delta F t = lv.w * ((Frame.g (Fn n) t)⁻¹ - (Frame.g F t)⁻¹) := by
    simp [Level.delta, div_eq_mul_inv, mul_sub]
  rw [e, abs_mul]
  calc |lv.w| * |(Frame.g (Fn n) t)⁻¹ - (Frame.g F t)⁻¹|
      ≤ (|lv.w| + 1) * (ε / (|lv.w| + 1)) :=
        mul_le_mul (by linarith) (hN n hn t ht) (abs_nonneg _) (by positivity)
    _ = ε := by field_simp

lemma amp_tendsto (lv : Level) {M F : ℝ → Mat2} (hT : 0 ≤ lv.T)
    (hF : IsLinearFlow M lv.T F) (hMtr : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0)
    {Fn : ℕ → ℝ → Mat2} (hcF : MatTendstoUniformly lv.T Fn F) :
    Tendsto (fun n => lv.amp (Fn n)) atTop (𝓝 (lv.amp F)) := by
  have hTmem : lv.T ∈ Icc 0 lv.T := right_mem_Icc.2 hT
  have hRpos : 0 < lv.R F := hF.g_pos hMtr hTmem
  have hR : Tendsto (fun n => lv.R (Fn n)) atTop (𝓝 (lv.R F)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := frame_g_tendsto hcF (ε / 2) (by positivity)
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq]
      exact (hN n hn lv.T hTmem).trans_lt (by linarith)⟩
  unfold Level.amp
  exact tendsto_const_nhds.div hR hRpos.ne'

/-! ### Additional `Params` inequalities for `frame_num`, `out_ok`, `params_valid` -/

lemma w_mul_L_le_one : ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 2,
    Params.w L1 j * Params.L L1 j ≤ 1 := by
  obtain ⟨x₀, hx₀, hx⟩ := Params.log_pow_le_sqrt (5 / 4) 0 1 one_pos 1
  refine ⟨max x₀ 1, fun L1 hL1 j hj => ?_⟩
  have h1 : 1 ≤ L1 := le_trans (le_max_right _ _) hL1
  have hl : x₀ ≤ Params.L L1 (j - 1) :=
    (le_max_left _ _).trans (hL1.trans (Params.L1_le_L L1 (j - 1) h1 (by omega)))
  have hlpos : 0 < Params.L L1 (j - 1) := Params.L_pos L1 (j - 1) h1
  have hkey := hx _ hl
  simp only [pow_one, zero_add, one_mul] at hkey
  unfold Params.w
  rw [Params.L_pred L1 j h1 hj, rpow_def_of_pos hlpos, ← exp_add]
  exact exp_le_one_iff.2 (by linarith)

lemma Rb_mul_w_le : ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 2,
    Params.Rb L1 j * Params.w L1 j ≤ exp (-0.9 * √(Params.L L1 (j - 1))) := by
  obtain ⟨L₀, hL₀⟩ := Params.sep_Q_D 1000 1 1 one_pos one_pos
  refine ⟨max L₀ 1, fun L1 hL1 j hj => ?_⟩
  have h1 : 1 ≤ L1 := le_trans (le_max_right _ _) hL1
  have hQ := hL₀ L1 (le_trans (le_max_left _ _) hL1) j hj
  simp only [one_mul, rpow_one] at hQ
  have hDpos : 0 < Params.D L1 j := exp_pos _
  have hwpos : 0 < Params.w L1 j := exp_pos _
  have hQ' : Params.Q L1 j ^ 1000 ≤ Params.D L1 j := by
    rwa [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, rpow_natCast] at hQ
  calc Params.Rb L1 j * Params.w L1 j
      = Params.D L1 j * Params.Q L1 j ^ 1000 * Params.w L1 j := rfl
    _ ≤ Params.D L1 j * Params.D L1 j * Params.w L1 j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ' hDpos.le) hwpos.le
    _ = exp (0.001 * √(Params.L L1 (j - 1)) + 0.001 * √(Params.L L1 (j - 1)) +
          -√(Params.L L1 (j - 1))) := by
        unfold Params.D Params.w; rw [← exp_add, ← exp_add]
    _ ≤ exp (-0.9 * √(Params.L L1 (j - 1))) := by
        apply exp_le_exp.2
        have : 0 ≤ √(Params.L L1 (j - 1)) := sqrt_nonneg _
        linarith

section RbBounds
attribute [local irreducible] Params.Rb

lemma Rb_mul_w_lt_one : ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 2,
    Params.Rb L1 j * Params.w L1 j < 1 := by
  obtain ⟨L₀, hL₀⟩ := Rb_mul_w_le
  refine ⟨max L₀ 1, fun L1 hL1 j hj => ?_⟩
  have h1 : 1 ≤ L1 := le_trans (le_max_right _ _) hL1
  have hle := hL₀ L1 (le_trans (le_max_left _ _) hL1) j hj
  have hpos : 0 < √(Params.L L1 (j - 1)) := sqrt_pos.2 (Params.L_pos L1 (j - 1) h1)
  exact hle.trans_lt (exp_lt_one_iff.2 (mul_neg_of_neg_of_pos (by norm_num) hpos))

end RbBounds

lemma two_le_Rb : ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 2, 2 ≤ Params.Rb L1 j := by
  refine ⟨max 1 (exp 1), fun L1 hL1 j hj => ?_⟩
  have h1 : 1 ≤ L1 := le_trans (le_max_left _ _) hL1
  have he : exp 1 ≤ Params.L L1 j :=
    (le_max_right _ _).trans (hL1.trans (Params.L1_le_L L1 j h1 (by omega)))
  have hlog : 1 ≤ log (Params.L L1 j) := by
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) he
  have hQ : exp 1 ≤ Params.Q L1 j := by
    unfold Params.Q; exact exp_le_exp.2 (by nlinarith)
  have hD : 1 ≤ Params.D L1 j := one_le_exp (by positivity)
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hQ2 : (2 : ℝ) ≤ Params.Q L1 j := h2.trans hQ
  have hQ1 : 1 ≤ Params.Q L1 j := Params.one_le_Q L1 j
  have hQ1000 : 2 ≤ Params.Q L1 j ^ 1000 := by
    have hpow : Params.Q L1 j ^ 1 ≤ Params.Q L1 j ^ 1000 :=
      pow_le_pow_right₀ hQ1 (by norm_num)
    rw [pow_one] at hpow
    exact hQ2.trans hpow
  unfold Params.Rb
  calc (2 : ℝ) = 1 * 2 := (one_mul 2).symm
    _ ≤ Params.D L1 j * Params.Q L1 j ^ 1000 :=
        mul_le_mul hD hQ1000 (by norm_num) (le_trans zero_le_one hD)

lemma H_mul_w_le_one : ∃ L₀ : ℝ, ∀ L1 ≥ L₀, ∀ j ≥ 2,
    Params.H L1 j * Params.w L1 j ≤ 1 := by
  obtain ⟨L₀, hL₀⟩ := Params.sep_Q_D 3 1 1 one_pos one_pos
  refine ⟨max L₀ 1, fun L1 hL1 j hj => ?_⟩
  have h1 : 1 ≤ L1 := le_trans (le_max_right _ _) hL1
  have hH : Params.H L1 j ≤ Params.Q L1 j ^ 3 := ParamsAux.H_le_Q_cube' L1 j h1 (by omega)
  have hQ : Params.Q L1 j ^ 3 ≤ Params.D L1 j := by
    have := hL₀ L1 (le_trans (le_max_left _ _) hL1) j hj
    simpa [rpow_natCast, rpow_one] using this
  have hwpos : 0 < Params.w L1 j := exp_pos _
  calc Params.H L1 j * Params.w L1 j
      ≤ Params.D L1 j * Params.w L1 j := mul_le_mul_of_nonneg_right (hH.trans hQ) hwpos.le
    _ = exp (0.001 * √(Params.L L1 (j - 1)) + -√(Params.L L1 (j - 1))) := by
        unfold Params.D Params.w; rw [← exp_add]
    _ ≤ 1 := exp_le_one_iff.2 (by linarith [sqrt_nonneg (Params.L L1 (j - 1))])

lemma H_tendsto_atTop {L1 : ℝ} (h2 : 2 ≤ L1) (c : ℝ) (hc : 0 < c) :
    ∀ B : ℝ, ∃ i : ℕ, B < c * Params.H L1 (i + 1) := by
  have h1 : 1 ≤ L1 := by linarith
  have hlog2 : 0 < log L1 := log_pos (by linarith)
  set q : ℝ := Params.Q L1 1
  have hq : 1 < q := by
    unfold q Params.Q
    rw [Params.L_one]
    exact one_lt_exp_iff.2 (sq_pos_of_pos hlog2)
  have hHge : ∀ i : ℕ, q ^ i ≤ Params.H L1 (i + 1) := by
    intro i
    induction i with
    | zero => simp [Params.H_one]
    | succ i ih =>
      rw [Params.H_succ L1 (i + 1) (by omega), pow_succ']
      have hQge : q ≤ Params.Q L1 (i + 2) := by
        unfold q Params.Q
        apply exp_le_exp.2
        have hL : Params.L L1 1 ≤ Params.L L1 (i + 2) := by
          rw [Params.L_one]; exact Params.L1_le_L L1 (i + 2) h1 (by omega)
        have hlog : log (Params.L L1 1) ≤ log (Params.L L1 (i + 2)) :=
          log_le_log (Params.L_pos L1 1 h1) hL
        have hlog0 : 0 ≤ log (Params.L L1 1) := by rw [Params.L_one]; exact hlog2.le
        nlinarith
      exact mul_le_mul hQge ih (pow_nonneg (by linarith) i) (by linarith)
  intro B
  obtain ⟨i, hi⟩ := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt hq) (B / c + 1)).exists
  refine ⟨i, ?_⟩
  have hBc : B / c < q ^ i := by linarith
  have h1' : B < c * q ^ i := (div_lt_iff₀' hc).1 hBc
  exact h1'.trans_le (mul_le_mul_of_nonneg_left (hHge i) hc.le)

lemma summable_exp_neg_c_L {L1 c : ℝ} (h2 : 2 ≤ L1) (hc : 0 < c) (k : ℕ) :
    Summable (fun j : ℕ => exp (-c * Params.L L1 j) / Params.w L1 (j + 1) ^ k) := by
  have h1 : 1 ≤ L1 := by linarith
  obtain ⟨j₀, hj₀⟩ := (tendsto_atTop.1 (L_tendsto_atTop h2)
    (max ((2 * (k : ℝ) / c) ^ 2) 1)).exists_forall_of_atTop
  have hgeom : Summable (fun j : ℕ => (exp (-(c / 8))) ^ j) :=
    summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.2 (by linarith))
  refine summable_of_isBigO_nat hgeom ?_
  rw [Asymptotics.isBigO_iff]
  refine ⟨exp (c / 8), ?_⟩
  filter_upwards [eventually_ge_atTop (max j₀ 1)] with j hj
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  have hjj0 : j₀ ≤ j := le_trans (le_max_left _ _) hj
  have hL := hj₀ j hjj0
  have hLpos : 0 < Params.L L1 j := Params.L_pos L1 j h1
  have hsqrt : 2 * (k : ℝ) / c ≤ √(Params.L L1 j) :=
    le_sqrt_of_sq_le ((le_max_left _ _).trans hL)
  have hksqrt : (k : ℝ) * √(Params.L L1 j) ≤ c / 2 * Params.L L1 j := by
    have hmul : 2 * (k : ℝ) ≤ √(Params.L L1 j) * c := (div_le_iff₀ hc).1 hsqrt
    have hsq : √(Params.L L1 j) * √(Params.L L1 j) = Params.L L1 j := mul_self_sqrt hLpos.le
    nlinarith [sqrt_nonneg (Params.L L1 j)]
  have hLlin : (j - 1 : ℕ) * (1 / 4 : ℝ) ≤ Params.L L1 j := by
    have := L_ge_two_pow L1 h2 j hj1
    linarith
  have hval : exp (-c * Params.L L1 j) / Params.w L1 (j + 1) ^ k =
      exp (-c * Params.L L1 j + (k : ℝ) * √(Params.L L1 j)) := by
    unfold Params.w
    simp only [Nat.add_sub_cancel]
    rw [← exp_natCast_mul, ← exp_sub]
    congr 1
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hval, abs_of_pos (exp_pos _),
    abs_of_pos (pow_pos (exp_pos _) j), ← exp_natCast_mul, ← exp_add]
  apply exp_le_exp.2
  have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := Nat.cast_sub hj1
  rw [hsub] at hLlin
  nlinarith

end ChoiceAux

end SQG
