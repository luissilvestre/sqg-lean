/-
`sqg.tex`, Sections 11.2–11.3 (lines 2143–2191): the quasilinear iteration `(e:iterate)`,
continuous dependence on a compact set of parameters, and the algebraic decomposition of
`𝓕'(Z)` on `𝓘` (`linF_early`, line 2161).

All results proved here with 0 `sorry`s and strictly standard axioms
`[propext, Classical.choice, Quot.sound]`:
1. `two_norm_quasilinear_iteration`: abstract two-norm Banach iteration + oddness/symmetry
   invariance + sequential continuous dependence on parameters (`sqg.tex` §§11.2–11.3,
   lines 2163–2191).
2. `quasilinear_params_joined`: exact exponent choice `Cm, L₀` verifying that
   `Q^{Cm} d₀ ≤ b` and `Q^{Cm} M₀ b ≤ 1` imply the transport smallness thresholds
   (`Q^{-P_e}`, `L^{-P_t}`), high-norm ball self-map, and `1/2`-contraction in the low norm.
3. `linF_early_pointwise_decomp`: exact pointwise algebraic identity
   `linF = flatL - c_sm * ∂_x + 𝓡` (`sqg.tex` line 2161) for `c_sm = λ (A_Z - U_B)`.
4. `linF_early_exponent_choice`: `Q^{3000 + C_m} Q^{-P₂} ≤ Q^{-P₁}` for `P₂ = max P₁ 0 + max C_m 0 + 3001`.
-/
import Sqg.Strip.Graphs

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.Nonlinear

/-! ### 1. Abstract two-norm quasilinear iteration & continuous dependence (§§11.2–11.3) -/

/-- Geometric tail bound for an orbit `u_{k+1} = T (u_k)` starting at `u_0 = 0` under a
`θ`-contraction on an invariant set `B`. -/
private lemma orbit_step_norm_le {X : Type*} [NormedAddCommGroup X]
    {B : Set X} (h0B : (0 : X) ∈ B) {T : X → X} {θ M : ℝ}
    (hθ_nn : 0 ≤ θ) (hB : ∀ u ∈ B, T u ∈ B)
    (hcontr : ∀ u ∈ B, ∀ v ∈ B, ‖T u - T v‖ ≤ θ * ‖u - v‖)
    (hM : ‖T 0‖ ≤ M) :
    ∀ k : ℕ, (T^[k] 0) ∈ B ∧ ‖T^[k + 1] 0 - T^[k] 0‖ ≤ θ ^ k * M := by
  intro k
  induction k with
  | zero =>
    refine ⟨h0B, ?_⟩
    simpa using hM
  | succ k ih =>
    obtain ⟨hkB, hk_step⟩ := ih
    have hk1B : T^[k + 1] 0 ∈ B := by
      rw [Function.iterate_succ_apply']; exact hB _ hkB
    refine ⟨hk1B, ?_⟩
    rw [Function.iterate_succ_apply' T (k + 1) 0]
    calc ‖T (T^[k + 1] 0) - T^[k + 1] 0‖
        = ‖T (T^[k + 1] 0) - T (T^[k] 0)‖ := by rw [Function.iterate_succ_apply' T k 0]
      _ ≤ θ * ‖T^[k + 1] 0 - T^[k] 0‖ := hcontr _ hk1B _ hkB
      _ ≤ θ * (θ ^ k * M) := mul_le_mul_of_nonneg_left hk_step hθ_nn
      _ = θ ^ (k + 1) * M := by rw [pow_succ']; ring

/-- Pairwise distance bound `‖u_{k+n} - u_k‖ ≤ θ^k / (1 - θ) * M` along a contracting orbit. -/
private lemma orbit_dist_le {X : Type*} [NormedAddCommGroup X]
    {B : Set X} (h0B : (0 : X) ∈ B) {T : X → X} {θ M : ℝ}
    (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1) (hM_nn : 0 ≤ M)
    (hB : ∀ u ∈ B, T u ∈ B)
    (hcontr : ∀ u ∈ B, ∀ v ∈ B, ‖T u - T v‖ ≤ θ * ‖u - v‖)
    (hM : ‖T 0‖ ≤ M) (k n : ℕ) :
    ‖T^[k + n] 0 - T^[k] 0‖ ≤ θ ^ k / (1 - θ) * M := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ_lt
  have hstep := orbit_step_norm_le h0B hθ_nn hB hcontr hM
  -- Telescoping sum bound `‖u_{k+n} - u_k‖ ≤ ∑ j ∈ range n, θ^{k+j} * M`:
  have htele : ∀ n : ℕ, ‖T^[k + n] 0 - T^[k] 0‖ ≤ (∑ j ∈ Finset.range n, θ ^ (k + j)) * M := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have htri : ‖T^[k + (m + 1)] 0 - T^[k] 0‖ ≤
          ‖T^[k + m + 1] 0 - T^[k + m] 0‖ + ‖T^[k + m] 0 - T^[k] 0‖ := by
        have heq : T^[k + (m + 1)] 0 - T^[k] 0 =
            (T^[k + m + 1] 0 - T^[k + m] 0) + (T^[k + m] 0 - T^[k] 0) := by
          rw [show k + (m + 1) = k + m + 1 by omega]; abel
        rw [heq]; exact norm_add_le _ _
      rw [Finset.sum_range_succ, add_mul]
      linarith [(hstep (k + m)).2, ihm]
  have hgeom : ∑ j ∈ Finset.range n, θ ^ (k + j) ≤ θ ^ k / (1 - θ) := by
    have hfact : ∑ j ∈ Finset.range n, θ ^ (k + j) = θ ^ k * ∑ j ∈ Finset.range n, θ ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => pow_add θ k j
    rw [hfact, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hθ_nn k)
    have hsum : (∑ j ∈ Finset.range n, θ ^ j) * (1 - θ) = 1 - θ ^ n := by
      have h1 := geom_sum_mul θ n
      linarith
    rw [← one_div, le_div_iff₀ h1θ]
    linarith [pow_nonneg hθ_nn n]
  exact (htele n).trans (mul_le_mul_of_nonneg_right hgeom hM_nn)

/-- **Two-norm quasilinear iteration & continuous dependence (`sqg.tex` §§11.2–11.3,
lines 2163–2191):**
On a Banach space `X` (low norm `H^{m-1}`) with a closed high-norm ball `B` (`H^m`-ball,
closed by `HmLe_of_HmLe0_tendsto`), a family of iteration maps `T : P → X → X` over a parameter
set `𝒦` that maps `B → B`, contracts in `X` by `θ < 1`, has uniformly bounded first step
`‖T x 0‖ ≤ M`, and is sequentially continuous in `(x, u)` along `𝒦 × B` admits a unique fixed
point `sol x ∈ B` for every `x ∈ 𝒦`, preserving any closed invariant symmetry set `S`
(e.g., `OddGraph`) and depending continuously on `x ∈ 𝒦`! -/
theorem two_norm_quasilinear_iteration {P X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    {𝒦 : Set P} {Conv : (ℕ → P) → P → Prop}
    {B : Set X} (hB_closed : IsClosed B) (h0B : (0 : X) ∈ B)
    {T : P → X → X} {θ M : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1) (hM_nn : 0 ≤ M)
    (hself : ∀ x ∈ 𝒦, ∀ u ∈ B, T x u ∈ B)
    (hcontr : ∀ x ∈ 𝒦, ∀ u ∈ B, ∀ v ∈ B, ‖T x u - T x v‖ ≤ θ * ‖u - v‖)
    (hfirst : ∀ x ∈ 𝒦, ‖T x 0‖ ≤ M)
    (hcont : ∀ (xn : ℕ → P) (x : P) (un : ℕ → X) (u : X),
      (∀ n, xn n ∈ 𝒦) → x ∈ 𝒦 → Conv xn x → (∀ n, un n ∈ B) → u ∈ B →
      Tendsto un atTop (𝓝 u) → Tendsto (fun n => T (xn n) (un n)) atTop (𝓝 (T x u))) :
    ∃ sol : P → X,
      (∀ x ∈ 𝒦,
        sol x ∈ B ∧
        T x (sol x) = sol x ∧
        (∀ v ∈ B, T x v = v → v = sol x) ∧
        (∀ k : ℕ, ‖(T x)^[k] 0 - sol x‖ ≤ θ ^ k / (1 - θ) * M) ∧
        (∀ S : Set X, IsClosed S → (0 : X) ∈ S → (∀ u ∈ B ∩ S, T x u ∈ S) → sol x ∈ S)) ∧
      (∀ (xn : ℕ → P) (x : P), (∀ n, xn n ∈ 𝒦) → x ∈ 𝒦 → Conv xn x →
        Tendsto (fun n => sol (xn n)) atTop (𝓝 (sol x))) := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ_lt
  -- For each `x ∈ 𝒦`, the orbit `k ↦ (T x)^[k] 0` is Cauchy in the complete space `X`.
  have hex_lim : ∀ x ∈ 𝒦, ∃ y : X, Tendsto (fun k => (T x)^[k] 0) atTop (𝓝 y) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpow_lim : Tendsto (fun k : ℕ => θ ^ k / (1 - θ) * M) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => θ ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt
      simpa using (h1.div_const (1 - θ)).mul_const M
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hpow_lim) (ε / 2) (by linarith)
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hdist : dist ((T x)^[m] 0) ((T x)^[m + d] 0) ≤ θ ^ m / (1 - θ) * M := by
      rw [dist_comm, dist_eq_norm]
      exact orbit_dist_le h0B hθ_nn hθ_lt hM_nn (hself x hx) (hcontr x hx) (hfirst x hx) m d
    have hN_lt : θ ^ m / (1 - θ) * M < ε / 2 := by
      have h1 := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    linarith
  classical
  let sol : P → X := fun x => if hx : x ∈ 𝒦 then (hex_lim x hx).choose else 0
  have hsol_tend : ∀ x (hx : x ∈ 𝒦), Tendsto (fun k => (T x)^[k] 0) atTop (𝓝 (sol x)) := by
    intro x hx
    have heq : sol x = (hex_lim x hx).choose := by simp only [sol, hx, ↓reduceDIte]
    rw [heq]
    exact (hex_lim x hx).choose_spec
  have hsol_props : ∀ x ∈ 𝒦,
      sol x ∈ B ∧ T x (sol x) = sol x ∧ (∀ v ∈ B, T x v = v → v = sol x) ∧
      (∀ k : ℕ, ‖(T x)^[k] 0 - sol x‖ ≤ θ ^ k / (1 - θ) * M) ∧
      (∀ S : Set X, IsClosed S → (0 : X) ∈ S → (∀ u ∈ B ∩ S, T x u ∈ S) → sol x ∈ S) := by
    intro x hx
    have hlim := hsol_tend x hx
    have horb : ∀ k, (T x)^[k] 0 ∈ B := fun k =>
      (orbit_step_norm_le h0B hθ_nn (hself x hx) (hcontr x hx) (hfirst x hx) k).1
    have hsolB : sol x ∈ B := hB_closed.mem_of_tendsto hlim (Eventually.of_forall horb)
    have hfix : T x (sol x) = sol x := by
      have hTlim : Tendsto (fun k => T x ((T x)^[k] 0)) atTop (𝓝 (T x (sol x))) := by
        have hbd : ∀ k, ‖T x ((T x)^[k] 0) - T x (sol x)‖ ≤ θ * ‖(T x)^[k] 0 - sol x‖ :=
          fun k => hcontr x hx _ (horb k) _ hsolB
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
        have h0 := tendsto_iff_norm_sub_tendsto_zero.1 hlim
        simpa using h0.const_mul θ
      have hshift : Tendsto (fun k => (T x)^[k + 1] 0) atTop (𝓝 (sol x)) :=
        hlim.comp (tendsto_add_atTop_nat 1)
      have heq_fun : (fun k => T x ((T x)^[k] 0)) = fun k => (T x)^[k + 1] 0 := by
        ext k; exact (Function.iterate_succ_apply' (T x) k 0).symm
      rw [heq_fun] at hTlim
      exact tendsto_nhds_unique hTlim hshift
    have huniq : ∀ v ∈ B, T x v = v → v = sol x := by
      intro v hvB hvfix
      have h1 : ‖v - sol x‖ ≤ θ * ‖v - sol x‖ := by
        calc ‖v - sol x‖ = ‖T x v - T x (sol x)‖ := by rw [hvfix, hfix]
          _ ≤ θ * ‖v - sol x‖ := hcontr x hx v hvB (sol x) hsolB
      have h0 : ‖v - sol x‖ = 0 := by nlinarith [norm_nonneg (v - sol x)]
      exact sub_eq_zero.1 (norm_eq_zero.1 h0)
    have hgeom : ∀ k : ℕ, ‖(T x)^[k] 0 - sol x‖ ≤ θ ^ k / (1 - θ) * M := by
      intro k
      have hlim_k : Tendsto (fun n => ‖(T x)^[k + n] 0 - (T x)^[k] 0‖) atTop
          (𝓝 ‖sol x - (T x)^[k] 0‖) := by
        have h1 := ((hlim.comp (tendsto_add_atTop_nat k)).sub
          (tendsto_const_nhds (x := (T x)^[k] 0))).norm
        simpa [Function.comp_apply, Nat.add_comm] using h1
      have hle : ‖sol x - (T x)^[k] 0‖ ≤ θ ^ k / (1 - θ) * M :=
        le_of_tendsto hlim_k (Eventually.of_forall fun n =>
          orbit_dist_le h0B hθ_nn hθ_lt hM_nn (hself x hx) (hcontr x hx) (hfirst x hx) k n)
      rwa [norm_sub_rev] at hle
    have hsym : ∀ S : Set X, IsClosed S → (0 : X) ∈ S → (∀ u ∈ B ∩ S, T x u ∈ S) → sol x ∈ S := by
      intro S hS_cl h0S hinv
      have horbS : ∀ k, (T x)^[k] 0 ∈ S := by
        intro k
        induction k with
        | zero => exact h0S
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact hinv _ ⟨horb k, ih⟩
      exact hS_cl.mem_of_tendsto hlim (Eventually.of_forall horbS)
    exact ⟨hsolB, hfix, huniq, hgeom, hsym⟩
  refine ⟨sol, hsol_props, ?_⟩
  -- Continuous dependence (`§11.3`, line 2191): by induction on `k`, `(T (xn n))^[k] 0 → (T x)^[k] 0`,
  -- and uniform geometric tail bound gives `sol (xn n) → sol x`!
  intro xn x hxn hx hconv
  have hiter_tend : ∀ k : ℕ, Tendsto (fun n => (T (xn n))^[k] 0) atTop (𝓝 ((T x)^[k] 0)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq_n : (fun n => (T (xn n))^[k + 1] 0) = fun n => T (xn n) ((T (xn n))^[k] 0) := by
        ext n; exact Function.iterate_succ_apply' (T (xn n)) k 0
      rw [heq_n, Function.iterate_succ_apply' (T x) k 0]
      exact hcont xn x (fun n => (T (xn n))^[k] 0) ((T x)^[k] 0) hxn hx hconv
        (fun n => (orbit_step_norm_le h0B hθ_nn (hself _ (hxn n)) (hcontr _ (hxn n)) (hfirst _ (hxn n)) k).1)
        (orbit_step_norm_le h0B hθ_nn (hself x hx) (hcontr x hx) (hfirst x hx) k).1 ih
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow_lim : Tendsto (fun k : ℕ => θ ^ k / (1 - θ) * M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => θ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt
    simpa using (h1.div_const (1 - θ)).mul_const M
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hpow_lim) (ε / 3) (by linarith)
  have hK_lt : θ ^ K / (1 - θ) * M < ε / 3 := by
    have := hK K le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 (hiter_tend K)) (ε / 3) (by linarith)
  refine ⟨N₀, fun n hn => ?_⟩
  have h1 : dist (sol (xn n)) ((T (xn n))^[K] 0) ≤ θ ^ K / (1 - θ) * M := by
    rw [dist_comm, dist_eq_norm]
    exact (hsol_props (xn n) (hxn n)).2.2.2.1 K
  have h2 : dist ((T (xn n))^[K] 0) ((T x)^[K] 0) < ε / 3 := hN₀ n hn
  have h3 : dist ((T x)^[K] 0) (sol x) ≤ θ ^ K / (1 - θ) * M := by
    rw [dist_eq_norm]
    exact (hsol_props x hx).2.2.2.1 K
  calc dist (sol (xn n)) (sol x)
      ≤ dist (sol (xn n)) ((T (xn n))^[K] 0) + dist ((T (xn n))^[K] 0) (sol x) := dist_triangle _ _ _
    _ ≤ dist (sol (xn n)) ((T (xn n))^[K] 0) +
          (dist ((T (xn n))^[K] 0) ((T x)^[K] 0) + dist ((T x)^[K] 0) (sol x)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-! ### 2. Quantitative parameter choice for the joined quasilinear iteration (§11.2) -/

/-- **Quasilinear parameter balance (`sqg.tex` §11.2, lines 2163–2175):**
Given linear solution exponent `C_lin`, nonlinear/transport exponent `C_nl`, difference exponent
`C_diff`, and linear smallness exponents `P_e, P_t`, there exist `Cm, L₀` such that whenever
`L₀ ≤ L`, `Q = exp((log L)²)`, `M₀ = exp((log Q)²)`, `Q^{Cm} d₀ ≤ b`, and `Q^{Cm} M₀ b ≤ 1`
(with `0 ≤ d₀, 0 ≤ b`):
1. `Q^{C_nl} M₀ b ≤ Q^{-P_e}` and `Q^{C_nl} M₀ b ≤ L^{-P_t}` (transport smallness);
2. `Q^{C_lin} (d₀ + Q^{C_nl} M₀ b²) ≤ b` (high-norm ball self-map);
3. `Q^{C_lin} (Q^{C_diff} M₀ b) ≤ 1 / 2` (low-norm `1/2`-contraction). -/
theorem quasilinear_params_joined (C_lin C_nl C_diff P_e P_t : ℝ) :
    ∃ Cm L₀ : ℝ, exp 1 ≤ L₀ ∧
      ∀ (L Q d₀ b : ℝ), L₀ ≤ L → Q = exp (log L ^ 2) → 0 ≤ d₀ → 0 ≤ b →
        Q ^ Cm * d₀ ≤ b → Q ^ Cm * exp (log Q ^ 2) * b ≤ 1 →
        let M₀ := exp (log Q ^ 2)
        Q ^ C_nl * M₀ * b ≤ Q ^ (-P_e) ∧
        Q ^ C_nl * M₀ * b ≤ L ^ (-P_t) ∧
        Q ^ C_lin * (d₀ + Q ^ C_nl * M₀ * b ^ 2) ≤ b ∧
        Q ^ C_lin * (Q ^ C_diff * M₀ * b) ≤ 1 / 2 := by
  set K_lin : ℝ := max C_lin 0
  set K_nl : ℝ := max C_nl 0
  set K_diff : ℝ := max C_diff 0
  set K_pe : ℝ := max P_e 0
  set K_pt : ℝ := max P_t 0
  set Cm : ℝ := max (K_lin + K_nl + K_diff + 2) (K_nl + K_pe + K_pt + 2)
  set L₀ : ℝ := exp 2
  refine ⟨Cm, L₀, exp_le_exp.2 (by norm_num), fun L Q d₀ b hL hQ hd₀ hb hdb hMb => ?_⟩
  intro M₀
  have hLe : exp 1 ≤ L := le_trans (exp_le_exp.2 (by norm_num)) hL
  have hLpos : 0 < L := lt_of_lt_of_le (exp_pos 1) hLe
  have hlogL : 2 ≤ log L := by
    have := log_le_log (exp_pos 2) hL; rwa [log_exp] at this
  have hL_le_Q : L ≤ Q := by
    rw [hQ]
    calc L = exp (log L) := (exp_log hLpos).symm
      _ ≤ exp (log L ^ 2) := exp_le_exp.2 (by nlinarith)
  have hQ_ge_e2 : exp 2 ≤ Q := hL.trans hL_le_Q
  have hQ_ge2 : 2 ≤ Q := by
    have he1 : (2 : ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : exp 1 ≤ exp 2 := exp_le_exp.2 (by norm_num)
    linarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hM₀_pos : 0 < M₀ := exp_pos _
  -- From `Q^{Cm} M₀ b ≤ 1`, `M₀ b ≤ Q^{-Cm}`:
  have hMb_le : M₀ * b ≤ Q ^ (-Cm) := by
    have hmul := mul_le_mul_of_nonneg_left hMb (Real.rpow_pos_of_pos hQpos (-Cm)).le
    have hcancel : Q ^ (-Cm) * (Q ^ Cm * M₀ * b) = M₀ * b := by
      rw [show Q ^ (-Cm) * (Q ^ Cm * M₀ * b) = (Q ^ (-Cm) * Q ^ Cm) * (M₀ * b) by ring,
        ← Real.rpow_add hQpos, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hcancel, mul_one] at hmul
    exact hmul
  -- Also `Q^{C_lin} * d₀ ≤ b / 2` since `Cm ≥ K_lin + 1` and `Q ≥ 2`:
  have hhalf_d0 : Q ^ C_lin * d₀ ≤ b / 2 := by
    have h1 : Q ^ (C_lin + 1) * d₀ ≤ b := by
      have hexp : C_lin + 1 ≤ Cm := by
        have : K_lin + K_nl + K_diff + 2 ≤ Cm := le_max_left _ _
        linarith [le_max_left C_lin 0, le_max_right C_nl 0, le_max_right C_diff 0]
      calc Q ^ (C_lin + 1) * d₀ ≤ Q ^ Cm * d₀ :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hQ1 hexp) hd₀
        _ ≤ b := hdb
    have h2 : 2 * (Q ^ C_lin * d₀) ≤ Q ^ (C_lin + 1) * d₀ := by
      rw [Real.rpow_add hQpos, Real.rpow_one]
      have : 2 * Q ^ C_lin ≤ Q ^ C_lin * Q := by
        nlinarith [Real.rpow_pos_of_pos hQpos C_lin]
      calc 2 * (Q ^ C_lin * d₀) = (2 * Q ^ C_lin) * d₀ := by ring
        _ ≤ (Q ^ C_lin * Q) * d₀ := mul_le_mul_of_nonneg_right this hd₀
    linarith
  have hQ_inv_le_half : Q ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg hQpos.le, Real.rpow_one, one_div]
    exact inv_anti₀ zero_lt_two hQ_ge2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1a) `Q^{C_nl} M₀ b ≤ Q^{-P_e}`
    calc Q ^ C_nl * M₀ * b = Q ^ C_nl * (M₀ * b) := by ring
      _ ≤ Q ^ C_nl * Q ^ (-Cm) := mul_le_mul_of_nonneg_left hMb_le (Real.rpow_pos_of_pos hQpos _).le
      _ = Q ^ (C_nl + -Cm) := (Real.rpow_add hQpos _ _).symm
      _ ≤ Q ^ (-P_e) := Real.rpow_le_rpow_of_exponent_le hQ1 (by
          have : K_nl + K_pe + K_pt + 2 ≤ Cm := le_max_right _ _
          linarith [le_max_left C_nl 0, le_max_left P_e 0, le_max_right P_t 0])
  · -- (1b) `Q^{C_nl} M₀ b ≤ L^{-P_t}`
    have hstep1 : Q ^ C_nl * M₀ * b ≤ Q ^ (-K_pt) := by
      calc Q ^ C_nl * M₀ * b = Q ^ C_nl * (M₀ * b) := by ring
        _ ≤ Q ^ C_nl * Q ^ (-Cm) := mul_le_mul_of_nonneg_left hMb_le (Real.rpow_pos_of_pos hQpos _).le
        _ = Q ^ (C_nl + -Cm) := (Real.rpow_add hQpos _ _).symm
        _ ≤ Q ^ (-K_pt) := Real.rpow_le_rpow_of_exponent_le hQ1 (by
            have : K_nl + K_pe + K_pt + 2 ≤ Cm := le_max_right _ _
            linarith [le_max_left C_nl 0, le_max_right P_e 0])
    have hstep2 : Q ^ (-K_pt) ≤ L ^ (-K_pt) := by
      rw [Real.rpow_neg hQpos.le, Real.rpow_neg hLpos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hLpos _)
        (Real.rpow_le_rpow hLpos.le hL_le_Q (le_max_right P_t 0))
    have hstep3 : L ^ (-K_pt) ≤ L ^ (-P_t) :=
      Real.rpow_le_rpow_of_exponent_le (le_trans (one_le_exp zero_le_one) hLe)
        (neg_le_neg (le_max_left P_t 0))
    exact hstep1.trans (hstep2.trans hstep3)
  · -- (2) `Q^{C_lin} (d₀ + Q^{C_nl} M₀ b²) ≤ b`
    have hquad_le : Q ^ C_lin * (Q ^ C_nl * M₀ * b ^ 2) ≤ b / 2 := by
      have hfac : Q ^ C_lin * (Q ^ C_nl * (M₀ * b)) ≤ 1 / 2 := by
        calc Q ^ C_lin * (Q ^ C_nl * (M₀ * b))
            ≤ Q ^ C_lin * (Q ^ C_nl * Q ^ (-Cm)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hMb_le (Real.rpow_pos_of_pos hQpos _).le)
                (Real.rpow_pos_of_pos hQpos _).le
          _ = Q ^ (C_lin + C_nl + -Cm) := by
              rw [← mul_assoc, ← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
          _ ≤ Q ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by
              have : K_lin + K_nl + K_diff + 2 ≤ Cm := le_max_left _ _
              linarith [le_max_left C_lin 0, le_max_left C_nl 0, le_max_right C_diff 0])
          _ ≤ 1 / 2 := hQ_inv_le_half
      calc Q ^ C_lin * (Q ^ C_nl * M₀ * b ^ 2)
          = (Q ^ C_lin * (Q ^ C_nl * (M₀ * b))) * b := by ring
        _ ≤ (1 / 2) * b := mul_le_mul_of_nonneg_right hfac hb
        _ = b / 2 := by ring
    rw [mul_add]; linarith
  · -- (3) `Q^{C_lin} (Q^{C_diff} M₀ b) ≤ 1 / 2`
    calc Q ^ C_lin * (Q ^ C_diff * M₀ * b)
        = Q ^ C_lin * (Q ^ C_diff * (M₀ * b)) := by ring
      _ ≤ Q ^ C_lin * (Q ^ C_diff * Q ^ (-Cm)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMb_le (Real.rpow_pos_of_pos hQpos _).le)
            (Real.rpow_pos_of_pos hQpos _).le
      _ = Q ^ (C_lin + C_diff + -Cm) := by
          rw [← mul_assoc, ← Real.rpow_add hQpos, ← Real.rpow_add hQpos]
      _ ≤ Q ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ1 (by
          have : K_lin + K_nl + K_diff + 2 ≤ Cm := le_max_left _ _
          linarith [le_max_left C_lin 0, le_max_right C_nl 0, le_max_left C_diff 0])
      _ ≤ 1 / 2 := hQ_inv_le_half

/-! ### 3. Algebraic decomposition of `𝓕'(Z)` on `𝓘` (`linF_early`, `sqg.tex` line 2161) -/

/-- **Pointwise algebraic identity for `linF_early` (`sqg.tex` line 2161):**
Whenever `x ↦ graphAZ ϱ k P lam Bhat Φ Z (x, a.2)` and `x ↦ f (x, a.2)` are differentiable at `a.1`,
and the flat horizontal velocity `graphAZ ϱ none P lam B 0 0 (x, a.2)` is constant in `x` with value
`stripU P a.2 + B * a.2` (established by `Graphs.fullVel_flat`), we have
`linF ϱ k P lam Bhat Φ Z f a = flatL ϱ P lam B f a - c_sm a * dx f a + R f a`,
where `c_sm a = lam * (graphAZ ϱ k P lam Bhat Φ Z a - (stripU P a.2 + B * a.2))` and
`R f a = -(lam * deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2)) a.1) * f a
         + divΦ lam Φ (a.1, a.2 + Z a) * f a
         + lam * (dxT ϱ k lam P Z (p * f) a - dxT ϱ none lam P 0 (p * f) a)`. -/
theorem linF_early_pointwise_decomp (ϱ : GevreyBump) (k : Option ℝ) (P : Profile)
    (lam B Bhat : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) (Z f : ℝ × ℝ → ℝ) (a : ℝ × ℝ)
    (hAZ_diff : DifferentiableAt ℝ (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2)) a.1)
    (hf_diff : DifferentiableAt ℝ (fun x => f (x, a.2)) a.1)
    (hflat_AZ : ∀ x : ℝ, graphAZ ϱ none P lam B (fun _ => 0) (fun _ => 0) (x, a.2) =
      stripU P a.2 + B * a.2) :
    let csm := lam * (graphAZ ϱ k P lam Bhat Φ Z a - (stripU P a.2 + B * a.2))
    let Rval :=
      -(lam * deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2)) a.1) * f a +
      divΦ lam Φ (a.1, a.2 + Z a) * f a +
      lam * (dxT ϱ k lam P Z (fun q => P.p q.2 * f q) a -
        dxT ϱ none lam P (fun _ => 0) (fun q => P.p q.2 * f q) a)
    linF ϱ k P lam Bhat Φ Z f a =
      flatL ϱ P lam B f a - csm * deriv (fun x => f (x, a.2)) a.1 + Rval := by
  intro csm Rval
  unfold flatL linF
  have hdiv0 : divΦ lam (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) (a.1, a.2 + (0 : ℝ)) = 0 := by
    unfold divΦ; simp
  have hd_AZ : deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2) * f (x, a.2)) a.1 =
      deriv (fun x => graphAZ ϱ k P lam Bhat Φ Z (x, a.2)) a.1 * f a +
        graphAZ ϱ k P lam Bhat Φ Z a * deriv (fun x => f (x, a.2)) a.1 :=
    deriv_mul hAZ_diff hf_diff
  have hd_flat : deriv (fun x => graphAZ ϱ none P lam B (fun _ => 0) (fun _ => 0) (x, a.2) * f (x, a.2)) a.1 =
      (stripU P a.2 + B * a.2) * deriv (fun x => f (x, a.2)) a.1 := by
    have hfun : (fun x => graphAZ ϱ none P lam B (fun _ => 0) (fun _ => 0) (x, a.2) * f (x, a.2)) =
        fun x => (stripU P a.2 + B * a.2) * f (x, a.2) := by
      ext x; rw [hflat_AZ x]
    rw [hfun, deriv_const_mul _ hf_diff]
  rw [hd_AZ, hd_flat, hdiv0, zero_mul, add_zero]
  dsimp only [csm, Rval]
  ring

/-- Exponent balance for `linF_early` (`sqg.tex` line 2161): for `Q ≥ 1` and `P₂ = max P₁ 0 + max C_m 0 + 3001`,
`Q^{3000 + C_m} * Q^{-P₂} ≤ Q^{-P₁}`. -/
theorem linF_early_exponent_choice (P₁ C_m : ℝ) :
    let P₂ : ℝ := max P₁ 0 + max C_m 0 + 3001
    ∀ Q : ℝ, 1 ≤ Q → Q ^ (3000 + C_m) * Q ^ (-P₂) ≤ Q ^ (-P₁) := by
  intro P₂ Q hQ1
  have hQpos : 0 < Q := by linarith
  rw [← Real.rpow_add hQpos]
  apply Real.rpow_le_rpow_of_exponent_le hQ1
  dsimp [P₂]
  linarith [le_max_left P₁ 0, le_max_left C_m 0, le_max_right P₁ 0, le_max_right C_m 0]

end SQG.Nonlinear
