/-
Core definitions and verified Section 12 preliminaries (`Level.calM'`, `Joint`, `exists_joint`,
`joint_continuous`, `SlowOut`, `SlowOut.We`, `SlowOut.resE`, `SlowOut.Good`, `SlowOut.Tendsto`),
factored out of `Sqg/Strip/Slow.lean` so `Sqg/Strip/Slow/{Assembly,ConcreteB5}.lean` can build
cleanly without circular imports while `Sqg/Strip/Slow.lean` re-exports everything in `namespace SQG`.
-/
import Sqg.Strip.Passage

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-- `𝓜' = Q^{10001}` (line 2233). -/
def Level.calM' (lv : Level) : ℝ := lv.Q ^ 10001

/-! ### The joining time and the coefficients of one history -/

/-- The joining time `t₀`, where `λ = Q^{3000}`, and the coefficients `λ, η, B, B̂` on `[s₀, 0]`
for the history `h`: the conclusions of Section 2.4. -/
structure Joint (lv : Level) (lamf τ cr Cr : ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs) :
    Prop where
  t0_mem : t0 ∈ lv.lastInterval τ
  t0_pos : 0 < t0
  t0_lt : t0 < lv.T
  lam_t0 : lamf * lv.R h.F ^ 2 / Frame.g h.F t0 ^ 2 = lv.Q ^ 3000
  t0_unique : ∀ t ∈ Icc 0 lv.T, lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2 = lv.Q ^ 3000 → t = t0
  /-- (e:tinyself) -/
  tiny : ∀ t ∈ Icc 0 t0, lv.nu h.F t ≤ Cr * lv.Q ^ 3 / lv.Q ^ 1500
  s_mono : StrictMonoOn (lv.s h.F) (Icc 0 lv.T)
  s0_lt : lv.s h.F t0 < lv.se lamf
  /-- the time `t_e` where `s = s_e = -S` -/
  te : ∃ te, t0 < te ∧ te < lv.T ∧ lv.s h.F te = -lv.S lamf
  /-- (e:rates) -/
  rates : cf.OK cr Cr lv lamf
  s0_eq : cf.s0 = lv.s h.F t0
  coeffs : ∀ t ∈ Icc t0 lv.T,
    cf.lam (lv.s h.F t) = lamf * lv.R h.F ^ 2 / Frame.g h.F t ^ 2 ∧
    cf.eta (lv.s h.F t) = 2 * Frame.chi h.M h.F t / lv.nu h.F t ∧
    cf.B (lv.s h.F t) = h.b0 t / lv.nu h.F t ∧
    cf.Bhat (lv.s h.F t) = Frame.bStar h.M h.F t / lv.nu h.F t

/-- REAL PROOF (from `rates_of_old`): for `L₁` large every admissible history has a joining
time and coefficients, with constants in (e:rates) depending only on the constants of the
assumptions. -/
theorem exists_joint (W : WaveConsts) (K : OldConsts) (τ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ cr Cr L₀ : ℝ, 0 < cr ∧ ∀ (L1 : ℝ) (j : ℕ) (lamf : ℝ) (h : StripInput),
      L₀ ≤ L1 → 2 ≤ j → W.c ≤ lamf → lamf ≤ W.C →
      OldHyp K τ (level L1 j) h.M h.F h.b0 →
      ∃ (t0 : ℝ) (cf : Coeffs), Joint (level L1 j) lamf τ cr Cr h t0 cf := by
  obtain ⟨cr, Cr, L₀, hcr, H⟩ := rates_of_old W K τ hτ hτ1
  refine ⟨cr, Cr, L₀, hcr, fun L1 j lamf h hL hj hlo hhi hold => ?_⟩
  obtain ⟨t0, ht0, hpos, hlt, hlam, huniq, htiny, hmono, hs0, hte, cf, hcf, hs0eq, hco⟩ :=
    H L1 j lamf h.M h.F h.b0 hL hj hlo hhi hold
  exact ⟨t0, cf, ht0, hpos, hlt, hlam, huniq, htiny, hmono, hs0, hte, hcf, hs0eq, hco⟩

/-! ### Auxiliary uniform-convergence lemmas for `joint_continuous` -/

private lemma frob_mul_le (A B : Mat2) : frob (A * B) ≤ frob A * frob B := by
  have h1 : 0 ≤ frob A * frob B := mul_nonneg (frob_nonneg A) (frob_nonneg B)
  rw [← Real.sqrt_sq h1, frob]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, frob_sq, frob_sq]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith [sq_nonneg (A 0 0 * B 1 0 - A 0 1 * B 0 0),
    sq_nonneg (A 0 0 * B 1 1 - A 0 1 * B 0 1),
    sq_nonneg (A 1 0 * B 1 0 - A 1 1 * B 0 0),
    sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 0 1)]

private lemma frob_inner_le (A B : Mat2) :
    A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤ frob A * frob B := by
  have hsq : (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) ^ 2 ≤
      (frob A * frob B) ^ 2 := by
    rw [mul_pow, frob_sq, frob_sq]
    nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0),
      sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0),
      sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0),
      sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1),
      sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1),
      sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]
  have hnn : 0 ≤ frob A * frob B := mul_nonneg (frob_nonneg A) (frob_nonneg B)
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hnn)

private lemma linearFlow_continuousOn {M F : ℝ → Mat2} {T : ℝ} (hF : IsLinearFlow M T F) :
    ContinuousOn F (Icc 0 T) :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
    fun _ ht => (hF.entry ht i j).continuousWithinAt

private lemma frob_continuousOn {A : ℝ → Mat2} {s : Set ℝ} (hA : ContinuousOn A s) :
    ContinuousOn (fun t => frob (A t)) s := by
  unfold frob
  exact (((((continuousOn_entry hA 0 0).pow 2).add ((continuousOn_entry hA 0 1).pow 2)).add
    ((continuousOn_entry hA 1 0).pow 2)).add ((continuousOn_entry hA 1 1).pow 2)).sqrt

private lemma continuousOn_abs_bound {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, |f t| ≤ B := by
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hf.abs
  exact ⟨max 0 |f t₀|, le_max_left _ _, fun t ht => (ht₀ ht).trans (le_max_right _ _)⟩

private lemma continuousOn_pos_min {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < f t) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Icc a b, m ≤ f t := by
  obtain ⟨t₀, ht₀_mem, ht₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hf
  exact ⟨f t₀, hpos t₀ ht₀_mem, fun t ht => ht₀ ht⟩

private lemma linearFlow_unif_tendsto {T : ℝ} (hT : 0 ≤ T)
    {Mn : ℕ → ℝ → Mat2} {M : ℝ → Mat2} {Fn : ℕ → ℝ → Mat2} {F : ℝ → Mat2}
    (hM : ContinuousOn M (Icc 0 T))
    (hFn : ∀ n, IsLinearFlow (Mn n) T (Fn n)) (hF : IsLinearFlow M T F)
    (hconv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, frob (Mn n t - M t) ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T, frob (Fn n t - F t) ≤ ε := by
  obtain ⟨BM, hBM, hMbd⟩ := continuousOn_abs_bound hT (frob_continuousOn hM)
  obtain ⟨BF, hBF, hFbd⟩ := continuousOn_abs_bound hT
    (frob_continuousOn (linearFlow_continuousOn hF))
  have hMbd' : ∀ t ∈ Icc 0 T, frob (M t) ≤ BM := fun t ht => by
    have := hMbd t ht; rwa [abs_of_nonneg (frob_nonneg _)] at this
  have hFbd' : ∀ t ∈ Icc 0 T, frob (F t) ≤ BF := fun t ht => by
    have := hFbd t ht; rwa [abs_of_nonneg (frob_nonneg _)] at this
  set K : ℝ := 2 * (BM + 1) + 1
  have hKpos : 0 < K := by positivity
  set C : ℝ := (BF + 1) * √((T + 1) * exp (K * T))
  have hCpos : 0 < C := by positivity
  intro ε hε
  set δ : ℝ := ε / C
  have hδpos : 0 < δ := by positivity
  obtain ⟨N0, hN0⟩ := hconv 1 one_pos
  obtain ⟨N1, hN1⟩ := hconv δ hδpos
  refine ⟨max N0 N1, fun n hn t ht => ?_⟩
  have hn0 : N0 ≤ n := (le_max_left _ _).trans hn
  have hn1 : N1 ≤ n := (le_max_right _ _).trans hn
  have hMnb : ∀ s ∈ Icc 0 T, frob (Mn n s) ≤ BM + 1 := fun s hs => by
    have e : Mn n s = (Mn n s - M s) + M s := by abel
    rw [e]
    exact (frob_add_le _ _).trans (by linarith [hN0 n hn0 s hs, hMbd' s hs])
  let D : ℝ → Mat2 := fun s => Fn n s - F s
  let ψ : ℝ → ℝ := fun s => frob (D s) ^ 2
  let φ : ℝ → ℝ := fun s => exp (-K * s) * ψ s - (δ * BF) ^ 2 * s
  have hD_entry : ∀ s ∈ Icc 0 T, ∀ i j : Fin 2,
      HasDerivWithinAt (fun u => D u i j)
        ((Mn n s * D s + (Mn n s - M s) * F s) i j) (Icc 0 T) s := by
    intro s hs i j
    have h1 := ((hFn n).entry hs i j).sub (hF.entry hs i j)
    have heq : (Mn n s i 0 * Fn n s 0 j + Mn n s i 1 * Fn n s 1 j) -
        (M s i 0 * F s 0 j + M s i 1 * F s 1 j) =
        (Mn n s * D s + (Mn n s - M s) * F s) i j := by
      simp only [D, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two]
      ring
    rwa [heq] at h1
  have hψ_der : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt ψ
        (2 * (D s 0 0 * (Mn n s * D s + (Mn n s - M s) * F s) 0 0 +
              D s 0 1 * (Mn n s * D s + (Mn n s - M s) * F s) 0 1 +
              D s 1 0 * (Mn n s * D s + (Mn n s - M s) * F s) 1 0 +
              D s 1 1 * (Mn n s * D s + (Mn n s - M s) * F s) 1 1)) (Icc 0 T) s := by
    intro s hs
    have hsq : ∀ i j : Fin 2, HasDerivWithinAt (fun u => D u i j ^ 2)
        (2 * D s i j * (Mn n s * D s + (Mn n s - M s) * F s) i j) (Icc 0 T) s := by
      intro i j
      convert (hD_entry s hs i j).mul (hD_entry s hs i j) using 1
      · ext u; simp [sq]
      · ring
    have hsum := (((hsq 0 0).add (hsq 0 1)).add (hsq 1 0)).add (hsq 1 1)
    convert hsum using 1
    · ext u; exact (frob_sq (D u))
    · ring
  have hφ_der : ∀ s ∈ Icc 0 T,
      ∃ φ', HasDerivWithinAt φ φ' (Icc 0 T) s ∧ φ' ≤ 0 := by
    intro s hs
    have hexp : HasDerivWithinAt (fun u => exp (-K * u)) (-K * exp (-K * s)) (Icc 0 T) s := by
      have h1 : HasDerivAt (fun u => -K * u) (-K) s := by
        simpa using (hasDerivAt_id s).const_mul (-K)
      simpa [mul_comm] using (h1.exp).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun u => (δ * BF) ^ 2 * u) ((δ * BF) ^ 2) (Icc 0 T) s := by
      simpa using ((hasDerivAt_id s).const_mul ((δ * BF) ^ 2)).hasDerivWithinAt
    set rhs := Mn n s * D s + (Mn n s - M s) * F s
    set ip := D s 0 0 * rhs 0 0 + D s 0 1 * rhs 0 1 + D s 1 0 * rhs 1 0 + D s 1 1 * rhs 1 1
    have hprod := (hexp.mul (hψ_der s hs)).sub hlin
    refine ⟨-K * exp (-K * s) * ψ s + exp (-K * s) * (2 * ip) - (δ * BF) ^ 2, hprod, ?_⟩
    have hip1 : ip ≤ frob (D s) * frob rhs := frob_inner_le (D s) rhs
    have hrhs : frob rhs ≤ (BM + 1) * frob (D s) + δ * BF := by
      have h1 := frob_add_le (Mn n s * D s) ((Mn n s - M s) * F s)
      have h2 := (frob_mul_le (Mn n s) (D s)).trans
        (mul_le_mul_of_nonneg_right (hMnb s hs) (frob_nonneg _))
      have h3 := (frob_mul_le (Mn n s - M s) (F s)).trans
        (mul_le_mul (hN1 n hn1 s hs) (hFbd' s hs) (frob_nonneg _) hδpos.le)
      linarith
    have h2ip : 2 * ip ≤ K * ψ s + (δ * BF) ^ 2 := by
      have hmul : 2 * (frob (D s) * frob rhs) ≤
          2 * (BM + 1) * frob (D s) ^ 2 + 2 * (frob (D s) * (δ * BF)) := by
        have := mul_le_mul_of_nonneg_left hrhs (frob_nonneg (D s))
        nlinarith
      have ham : 2 * (frob (D s) * (δ * BF)) ≤ frob (D s) ^ 2 + (δ * BF) ^ 2 := by
        nlinarith [sq_nonneg (frob (D s) - δ * BF)]
      have : ψ s = frob (D s) ^ 2 := rfl
      dsimp only [K]
      linarith
    have hexp_pos : 0 < exp (-K * s) := exp_pos _
    have hexp_le1 : exp (-K * s) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1)
    have hkey : exp (-K * s) * (2 * ip - K * ψ s) ≤ (δ * BF) ^ 2 := by
      calc exp (-K * s) * (2 * ip - K * ψ s)
          ≤ exp (-K * s) * (δ * BF) ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
        _ ≤ 1 * (δ * BF) ^ 2 := mul_le_mul_of_nonneg_right hexp_le1 (sq_nonneg _)
        _ = (δ * BF) ^ 2 := one_mul _
    linarith
  have hφ_anti : AntitoneOn φ (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · intro s hs; obtain ⟨_, hd, _⟩ := hφ_der s hs; exact hd.continuousWithinAt
    · intro s hs
      have hs_int : s ∈ Ioo 0 T := by rwa [interior_Icc] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs_int.1.le, hs_int.2.le⟩
      obtain ⟨_, hd, _⟩ := hφ_der s hs'
      exact (hd.hasDerivAt (Icc_mem_nhds hs_int.1 hs_int.2)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_int : s ∈ Ioo 0 T := by rwa [interior_Icc] at hs
      have hs' : s ∈ Icc 0 T := ⟨hs_int.1.le, hs_int.2.le⟩
      obtain ⟨φ', hd, hle⟩ := hφ_der s hs'
      have hdAt : HasDerivAt φ φ' s := hd.hasDerivAt (Icc_mem_nhds hs_int.1 hs_int.2)
      rwa [hdAt.deriv]
  have hφ0 : φ 0 = 0 := by
    have hD0 : D 0 = 0 := by simp [D, (hFn n).init, hF.init]
    have hψ0 : ψ 0 = 0 := by simp [ψ, hD0, frob]
    simp [φ, hψ0]
  have hφt : φ t ≤ 0 := by
    rw [← hφ0]
    exact hφ_anti (left_mem_Icc.2 hT) ht ht.1
  have hψt : ψ t ≤ (δ * BF) ^ 2 * (T * exp (K * T)) := by
    have h1 : exp (-K * t) * ψ t ≤ (δ * BF) ^ 2 * t := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (K * t)).le
    have hcancel : exp (K * t) * (exp (-K * t) * ψ t) = ψ t := by
      rw [← mul_assoc, ← exp_add]; simp
    rw [hcancel] at h2
    have hte : t * exp (K * t) ≤ T * exp (K * T) :=
      mul_le_mul ht.2 (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hKpos.le))
        (exp_pos _).le hT
    calc ψ t ≤ exp (K * t) * ((δ * BF) ^ 2 * t) := h2
      _ = (δ * BF) ^ 2 * (t * exp (K * t)) := by ring
      _ ≤ (δ * BF) ^ 2 * (T * exp (K * T)) := mul_le_mul_of_nonneg_left hte (sq_nonneg _)
  have hC2 : (δ * BF) ^ 2 * (T * exp (K * T)) ≤ ε ^ 2 := by
    have h1 : (δ * BF) ^ 2 ≤ (δ * (BF + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hδpos.le) 2
    have h2 : T * exp (K * T) ≤ (T + 1) * exp (K * T) :=
      mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    have hsqC : C ^ 2 = (BF + 1) ^ 2 * ((T + 1) * exp (K * T)) := by
      dsimp only [C]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hεeq : (δ * (BF + 1)) ^ 2 * ((T + 1) * exp (K * T)) = ε ^ 2 := by
      dsimp only [δ]
      have hCne : C ≠ 0 := hCpos.ne'
      rw [mul_pow, div_pow, mul_assoc, ← hsqC]
      field_simp
    calc (δ * BF) ^ 2 * (T * exp (K * T))
        ≤ (δ * (BF + 1)) ^ 2 * ((T + 1) * exp (K * T)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ε ^ 2 := hεeq
  have hsq_le : frob (D t) ^ 2 ≤ ε ^ 2 := hψt.trans hC2
  exact (abs_of_nonneg (frob_nonneg _)) ▸ abs_le_of_sq_le_sq hsq_le hε.le

private lemma frame_g_lip (A B : Mat2) :
    |√(A 0 0 ^ 2 + A 1 0 ^ 2) - √(B 0 0 ^ 2 + B 1 0 ^ 2)| ≤ frob (A - B) := by
  have htri : ∀ x₁ y₁ x₂ y₂ : ℝ,
      √(x₁ ^ 2 + y₁ ^ 2) ≤ √(x₂ ^ 2 + y₂ ^ 2) + √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
    intro x₁ y₁ x₂ y₂
    have hrhs : 0 ≤ √(x₂ ^ 2 + y₂ ^ 2) + √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by positivity
    rw [← Real.sqrt_sq hrhs]
    apply Real.sqrt_le_sqrt
    have hcs : x₂ * (x₁ - x₂) + y₂ * (y₁ - y₂) ≤
        √(x₂ ^ 2 + y₂ ^ 2) * √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
      have hsq : (x₂ * (x₁ - x₂) + y₂ * (y₁ - y₂)) ^ 2 ≤
          (√(x₂ ^ 2 + y₂ ^ 2) * √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
          Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
        nlinarith [sq_nonneg (x₂ * (y₁ - y₂) - y₂ * (x₁ - x₂))]
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hsq1 : (√(x₂ ^ 2 + y₂ ^ 2) + √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) ^ 2 =
        (x₂ ^ 2 + y₂ ^ 2) + ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) +
        2 * (√(x₂ ^ 2 + y₂ ^ 2) * √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)) := by
      have s1 : √(x₂ ^ 2 + y₂ ^ 2) ^ 2 = x₂ ^ 2 + y₂ ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have s2 : √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 :=
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
      nlinarith
    linarith
  have hd : √((A 0 0 - B 0 0) ^ 2 + (A 1 0 - B 1 0) ^ 2) ≤ frob (A - B) := by
    unfold frob
    apply Real.sqrt_le_sqrt
    simp only [Matrix.sub_apply]
    nlinarith [sq_nonneg (A 0 1 - B 0 1), sq_nonneg (A 1 1 - B 1 1)]
  rw [abs_le]
  constructor
  · have h1 := htri (B 0 0) (B 1 0) (A 0 0) (A 1 0)
    have hsym : (B 0 0 - A 0 0) ^ 2 + (B 1 0 - A 1 0) ^ 2 =
        (A 0 0 - B 0 0) ^ 2 + (A 1 0 - B 1 0) ^ 2 := by ring
    rw [hsym] at h1
    linarith
  · have h1 := htri (A 0 0) (A 1 0) (B 0 0) (B 1 0)
    linarith

private lemma unif_add {s : Set ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t - f t| ≤ ε)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |(fn n t + gn n t) - (f t + g t)| ≤ ε := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn t ht => ?_⟩
  calc |(fn n t + gn n t) - (f t + g t)|
      = |(fn n t - f t) + (gn n t - g t)| := by ring_nf
    _ ≤ |fn n t - f t| + |gn n t - g t| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN₁ n ((le_max_left _ _).trans hn) t ht)
        (hN₂ n ((le_max_right _ _).trans hn) t ht)
    _ = ε := add_halves ε

private lemma unif_sub {s : Set ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ}
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t - f t| ≤ ε)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |(fn n t - gn n t) - (f t - g t)| ≤ ε := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hf (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hg (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn t ht => ?_⟩
  calc |(fn n t - gn n t) - (f t - g t)|
      = |(fn n t - f t) - (gn n t - g t)| := by ring_nf
    _ ≤ |fn n t - f t| + |gn n t - g t| := abs_sub _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN₁ n ((le_max_left _ _).trans hn) t ht)
        (hN₂ n ((le_max_right _ _).trans hn) t ht)
    _ = ε := add_halves ε

private lemma unif_mul {s : Set ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {Bf Bg : ℝ}
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hfb : ∀ t ∈ s, |f t| ≤ Bf) (hgb : ∀ t ∈ s, |g t| ≤ Bg)
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t - f t| ≤ ε)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t * gn n t - f t * g t| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hg 1 one_pos
  obtain ⟨N₁, hN₁⟩ := hf (ε / (2 * (Bg + 1))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hg (ε / (2 * (Bf + 1))) (by positivity)
  refine ⟨max N₀ (max N₁ N₂), fun n hn t ht => ?_⟩
  have hgn_bd : |gn n t| ≤ Bg + 1 := by
    have h1 := hN₀ n ((le_max_left _ _).trans hn) t ht
    have h2 := hgb t ht
    calc |gn n t| = |(gn n t - g t) + g t| := by ring_nf
      _ ≤ |gn n t - g t| + |g t| := abs_add_le _ _
      _ ≤ 1 + Bg := add_le_add h1 h2
      _ = Bg + 1 := add_comm _ _
  have h1 : |fn n t - f t| * |gn n t| ≤ ε / 2 := by
    calc |fn n t - f t| * |gn n t|
        ≤ (ε / (2 * (Bg + 1))) * (Bg + 1) :=
          mul_le_mul (hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn) t ht)
            hgn_bd (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  have h2 : |f t| * |gn n t - g t| ≤ ε / 2 := by
    calc |f t| * |gn n t - g t|
        ≤ (Bf + 1) * (ε / (2 * (Bf + 1))) :=
          mul_le_mul ((hfb t ht).trans (by linarith))
            (hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn) t ht)
            (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  calc |fn n t * gn n t - f t * g t|
      = |(fn n t - f t) * gn n t + f t * (gn n t - g t)| := by ring_nf
    _ ≤ |(fn n t - f t) * gn n t| + |f t * (gn n t - g t)| := abs_add_le _ _
    _ = |fn n t - f t| * |gn n t| + |f t| * |gn n t - g t| := by rw [abs_mul, abs_mul]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

private lemma unif_inv {s : Set ℝ} {gn : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hgm : ∀ t ∈ s, m ≤ g t)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |(gn n t)⁻¹ - (g t)⁻¹| ≤ ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hg (m / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hg (ε * (m ^ 2 / 2)) (by positivity)
  refine ⟨max N₀ N₁, fun n hn t ht => ?_⟩
  have hg_pos : 0 < g t := lt_of_lt_of_le hm (hgm t ht)
  have hgn_ge : m / 2 ≤ gn n t := by
    have := (abs_le.1 (hN₀ n ((le_max_left _ _).trans hn) t ht)).1
    linarith [hgm t ht]
  have hgn_pos : 0 < gn n t := by linarith
  have hdiff : |(gn n t)⁻¹ - (g t)⁻¹| = |gn n t - g t| / (gn n t * g t) := by
    rw [inv_sub_inv hgn_pos.ne' hg_pos.ne', abs_div, abs_sub_comm,
      abs_of_pos (mul_pos hgn_pos hg_pos)]
  rw [hdiff, div_le_iff₀ (mul_pos hgn_pos hg_pos)]
  have hprod : m ^ 2 / 2 ≤ gn n t * g t := by
    calc m ^ 2 / 2 = (m / 2) * m := by ring
      _ ≤ gn n t * g t := mul_le_mul hgn_ge (hgm t ht) hm.le hgn_pos.le
  calc |gn n t - g t| ≤ ε * (m ^ 2 / 2) := hN₁ n ((le_max_right _ _).trans hn) t ht
    _ ≤ ε * (gn n t * g t) := mul_le_mul_of_nonneg_left hprod hε.le

private lemma unif_div {s : Set ℝ} {fn gn : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {Bf m : ℝ}
    (hBf : 0 ≤ Bf) (hm : 0 < m)
    (hfb : ∀ t ∈ s, |f t| ≤ Bf) (hgm : ∀ t ∈ s, m ≤ g t)
    (hf : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t - f t| ≤ ε)
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |gn n t - g t| ≤ ε) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ s, |fn n t / gn n t - f t / g t| ≤ ε := by
  have hinv := unif_inv hm hgm hg
  have hinv_bd : ∀ t ∈ s, |(g t)⁻¹| ≤ m⁻¹ := fun t ht => by
    have hg_pos : 0 < g t := lt_of_lt_of_le hm (hgm t ht)
    rw [abs_of_pos (inv_pos.2 hg_pos)]
    exact inv_anti₀ hm (hgm t ht)
  simpa only [div_eq_mul_inv] using unif_mul hBf (inv_nonneg.2 hm.le) hfb hinv_bd hf hinv

private lemma unif_comp_Icc {a b : ℝ} {fn : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc a b))
    (hfn : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc a b, |fn n t - f t| ≤ ε)
    {ι : Type*} {I : Set ι} {tn : ℕ → ι → ℝ} {t : ι → ℝ}
    (htn_mem : ∀ n, ∀ τ ∈ I, tn n τ ∈ Icc a b) (ht_mem : ∀ τ ∈ I, t τ ∈ Icc a b)
    (ht_conv : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ τ ∈ I, |tn n τ - t τ| ≤ δ) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ τ ∈ I, |fn n (tn n τ) - f (t τ)| ≤ ε := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (by positivity)
  obtain ⟨N₁, hN₁⟩ := hfn (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := ht_conv (δ / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn τ hτ => ?_⟩
  have h1 := hN₁ n ((le_max_left _ _).trans hn) (tn n τ) (htn_mem n τ hτ)
  have hdist : dist (tn n τ) (t τ) < δ := by
    rw [Real.dist_eq]
    exact (hN₂ n ((le_max_right _ _).trans hn) τ hτ).trans_lt (by linarith)
  have h2 : |f (tn n τ) - f (t τ)| ≤ ε / 2 := by
    have := hδ (tn n τ) (htn_mem n τ hτ) (t τ) (ht_mem τ hτ) hdist
    rw [Real.dist_eq] at this
    exact this.le
  calc |fn n (tn n τ) - f (t τ)|
      = |(fn n (tn n τ) - f (tn n τ)) + (f (tn n τ) - f (t τ))| := by ring_nf
    _ ≤ |fn n (tn n τ) - f (tn n τ)| + |f (tn n τ) - f (t τ)| := abs_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- **The joining time and the coefficients are continuous in the history** (line 2549: "The
joining time varies continuously", and the convergence of `λ, B, B̂` assumed at line 2185).
If the histories converge, then `t₀` converges and the coefficients converge in the sense of
`Coeffs.Tendsto`. -/
theorem joint_continuous (lv : Level) (hH : 0 < lv.H) (lamf τ cr Cr : ℝ) (hlam : 0 < lamf)
    (hτ : 0 < τ) (K : OldConsts) (hn : ℕ → StripInput) (h : StripInput) (t0n : ℕ → ℝ) (t0 : ℝ)
    (cfn : ℕ → Coeffs) (cf : Coeffs)
    (hold : ∀ n, OldHyp K τ lv (hn n).M (hn n).F (hn n).b0) (hold' : OldHyp K τ lv h.M h.F h.b0)
    (hJ : ∀ n, Joint lv lamf τ cr Cr (hn n) (t0n n) (cfn n))
    (hJ' : Joint lv lamf τ cr Cr h t0 cf) (hconv : StripInput.Tendsto lv τ hn h) :
    Tendsto t0n atTop (𝓝 t0) ∧ Coeffs.Tendsto (lv.se lamf) cfn cf := by
  have _ := hτ
  have hT_pos : 0 < lv.T := lt_trans hJ'.t0_pos hJ'.t0_lt
  have hT_nn : 0 ≤ lv.T := hT_pos.le
  -- Step 1: Uniform convergence `Fn → F` on `[0, T]` via Grönwall
  have hF_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T, frob ((hn n).F t - h.F t) ≤ ε :=
    linearFlow_unif_tendsto hT_nn hold'.cont (fun n => (hold n).flow) hold'.flow hconv.1
  -- Step 2: Uniform convergence of `g`, `R`, `ν`, `s`, `b_*`, and physical `λ`
  have hF_cont : ContinuousOn h.F (Icc 0 lv.T) := linearFlow_continuousOn hold'.flow
  have hFn_cont : ∀ n, ContinuousOn (hn n).F (Icc 0 lv.T) :=
    fun n => linearFlow_continuousOn (hold n).flow
  have hg_cont : ContinuousOn (Frame.g h.F) (Icc 0 lv.T) := by
    unfold Frame.g
    exact (((continuousOn_entry hF_cont 0 0).pow 2).add ((continuousOn_entry hF_cont 1 0).pow 2)).sqrt
  have hgn_cont : ∀ n, ContinuousOn (Frame.g (hn n).F) (Icc 0 lv.T) := fun n => by
    unfold Frame.g
    exact (((continuousOn_entry (hFn_cont n) 0 0).pow 2).add
      ((continuousOn_entry (hFn_cont n) 1 0).pow 2)).sqrt
  have hg_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.g (hn n).F t - Frame.g h.F t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hF_unif ε hε
    exact ⟨N, fun n hn' t ht => (frame_g_lip ((hn n).F t) (h.F t)).trans (hN n hn' t ht)⟩
  obtain ⟨gm, hgm_pos, hgm⟩ := continuousOn_pos_min hT_nn hg_cont
    (fun t ht => hold'.flow.g_pos hold'.trace ht)
  obtain ⟨gM, hgM_nn, hgM⟩ := continuousOn_abs_bound hT_nn hg_cont
  have hR_pos : 0 < lv.R h.F := hold'.flow.g_pos hold'.trace (right_mem_Icc.2 hT_nn)
  have hR_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ _ ∈ Icc 0 lv.T, |lv.R (hn n).F - lv.R h.F| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hg_unif ε hε
    exact ⟨N, fun n hn' _ _ => hN n hn' lv.T (right_mem_Icc.2 hT_nn)⟩
  -- `ν_n → ν` uniformly on `[0, T]`
  have hHg_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lv.H * Frame.g (hn n).F t - lv.H * Frame.g h.F t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hg_unif (ε / lv.H) (by positivity)
    refine ⟨N, fun n hn' t ht => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hH]
    calc lv.H * |Frame.g (hn n).F t - Frame.g h.F t|
        ≤ lv.H * (ε / lv.H) := mul_le_mul_of_nonneg_left (hN n hn' t ht) hH.le
      _ = ε := mul_div_cancel₀ _ hH.ne'
  have hnu_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lv.nu (hn n).F t - lv.nu h.F t| ≤ ε :=
    unif_div (mul_nonneg hH.le hgM_nn) hR_pos
      (fun t ht => by rw [abs_mul, abs_of_pos hH]; exact mul_le_mul_of_nonneg_left (hgM t ht) hH.le)
      (fun _ _ => le_rfl) hHg_unif hR_unif
  have hnu_cont : ContinuousOn (lv.nu h.F) (Icc 0 lv.T) :=
    (continuousOn_const.mul hg_cont).div_const _
  have hnun_cont : ∀ n, ContinuousOn (lv.nu (hn n).F) (Icc 0 lv.T) :=
    fun n => (continuousOn_const.mul (hgn_cont n)).div_const _
  obtain ⟨νm, hνm_pos, hνm⟩ := continuousOn_pos_min hT_nn hnu_cont
    (fun t ht => div_pos (mul_pos hH (hold'.flow.g_pos hold'.trace ht)) hR_pos)
  -- `s_n → s` uniformly on `[0, T]` and `s` is continuous on `[0, T]`
  have hs_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lv.s (hn n).F t - lv.s h.F t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hnu_unif (ε / lv.T) (by positivity)
    refine ⟨N, fun n hn' t ht => ?_⟩
    unfold Level.s
    have hi1 : IntervalIntegrable (lv.nu (hn n).F) volume t lv.T :=
      ((hnun_cont n).mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have hi2 : IntervalIntegrable (lv.nu h.F) volume t lv.T :=
      (hnu_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    have heq : (-∫ u in t..lv.T, lv.nu (hn n).F u) - (-∫ u in t..lv.T, lv.nu h.F u) =
        -(∫ u in t..lv.T, (lv.nu (hn n).F u - lv.nu h.F u)) := by
      have hsub : (∫ u in t..lv.T, (lv.nu (hn n).F u - lv.nu h.F u)) =
          (∫ u in t..lv.T, lv.nu (hn n).F u) - (∫ u in t..lv.T, lv.nu h.F u) :=
        intervalIntegral.integral_sub hi1 hi2
      rw [hsub]; ring
    rw [heq, abs_neg]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := lv.T)
      (f := fun u => lv.nu (hn n).F u - lv.nu h.F u) (C := ε / lv.T) (fun u hu => by
        rw [Real.norm_eq_abs]
        have hu' : u ∈ Icc 0 lv.T := by
          rw [uIoc_of_le ht.2] at hu; exact ⟨ht.1.trans hu.1.le, hu.2⟩
        exact hN n hn' u hu')
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)] at hbd
    calc |∫ u in t..lv.T, (lv.nu (hn n).F u - lv.nu h.F u)|
        ≤ ε / lv.T * (lv.T - t) := hbd
      _ ≤ ε / lv.T * lv.T := mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
      _ = ε := div_mul_cancel₀ _ hT_pos.ne'
  have hs_cont : ContinuousOn (lv.s h.F) (Icc 0 lv.T) := by
    have h1 : ContinuousOn (fun t => ∫ u in (0 : ℝ)..t, lv.nu h.F u) (Icc 0 lv.T) := by
      intro t ht
      have hInt : IntervalIntegrable (lv.nu h.F) volume 0 lv.T :=
        hnu_cont.intervalIntegrable_of_Icc hT_nn
      -- Direct Lipschitz continuity of `lv.s h.F` on `[0, T]`
      obtain ⟨νM, hνM_nn, hνM⟩ := continuousOn_abs_bound hT_nn hnu_cont
      exact Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε / (νM + 1), by positivity, fun t' ht' hd => by
        rw [Real.dist_eq] at hd ⊢
        have hi1 : IntervalIntegrable (lv.nu h.F) volume 0 t' :=
          (hnu_cont.mono (Icc_subset_Icc le_rfl ht'.2)).intervalIntegrable_of_Icc ht'.1
        have hi2 : IntervalIntegrable (lv.nu h.F) volume 0 t :=
          (hnu_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
        have hsub : (∫ u in (0 : ℝ)..t', lv.nu h.F u) - (∫ u in (0 : ℝ)..t, lv.nu h.F u) =
            ∫ u in t..t', lv.nu h.F u := by
          have := intervalIntegral.integral_add_adjacent_intervals hi2
            ((hnu_cont.mono (uIcc_subset_Icc ht ht')).intervalIntegrable)
          linarith
        rw [hsub]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
          (f := lv.nu h.F) (C := νM) (fun u hu => by
            rw [Real.norm_eq_abs]
            exact hνM u (uIcc_subset_Icc ht ht' (uIoc_subset_uIcc hu)))
        rw [Real.norm_eq_abs] at hbd
        calc |∫ u in t..t', lv.nu h.F u| ≤ νM * |t' - t| := hbd
          _ ≤ (νM + 1) * |t' - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (νM + 1) * (ε / (νM + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)⟩
    have hsplit : ∀ t ∈ Icc 0 lv.T,
        lv.s h.F t = (∫ u in (0 : ℝ)..t, lv.nu h.F u) - (∫ u in (0 : ℝ)..lv.T, lv.nu h.F u) := by
      intro t ht
      unfold Level.s
      have hi1 : IntervalIntegrable (lv.nu h.F) volume 0 t :=
        (hnu_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
      have hi2 : IntervalIntegrable (lv.nu h.F) volume t lv.T :=
        (hnu_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    exact (h1.sub continuousOn_const).congr hsplit
  have hsn_cont : ∀ n, ContinuousOn (lv.s (hn n).F) (Icc 0 lv.T) := fun n => by
    obtain ⟨νM, hνM_nn, hνM⟩ := continuousOn_abs_bound hT_nn (hnun_cont n)
    intro t ht
    exact Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε / (νM + 1), by positivity, fun t' ht' hd => by
      rw [Real.dist_eq] at hd ⊢
      unfold Level.s
      have hi1 : IntervalIntegrable (lv.nu (hn n).F) volume t' lv.T :=
        ((hnun_cont n).mono (Icc_subset_Icc ht'.1 le_rfl)).intervalIntegrable_of_Icc ht'.2
      have hi2 : IntervalIntegrable (lv.nu (hn n).F) volume t lv.T :=
        ((hnun_cont n).mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
      have hi3 : IntervalIntegrable (lv.nu (hn n).F) volume t t' :=
        ((hnun_cont n).mono (uIcc_subset_Icc ht ht')).intervalIntegrable
      have hsub : (-∫ u in t'..lv.T, lv.nu (hn n).F u) - (-∫ u in t..lv.T, lv.nu (hn n).F u) =
          ∫ u in t..t', lv.nu (hn n).F u := by
        have hadj : (∫ u in t..t', lv.nu (hn n).F u) + (∫ u in t'..lv.T, lv.nu (hn n).F u) =
            ∫ u in t..lv.T, lv.nu (hn n).F u :=
          intervalIntegral.integral_add_adjacent_intervals hi3 hi1
        linarith
      rw [hsub]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t')
        (f := lv.nu (hn n).F) (C := νM) (fun u hu => by
          rw [Real.norm_eq_abs]
          exact hνM u (uIcc_subset_Icc ht ht' (uIoc_subset_uIcc hu)))
      rw [Real.norm_eq_abs] at hbd
      calc |∫ u in t..t', lv.nu (hn n).F u| ≤ νM * |t' - t| := hbd
        _ ≤ (νM + 1) * |t' - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (νM + 1) * (ε / (νM + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)⟩
  -- Physical `λ_n(t) = lamf * R_n² / g_n(t)²` converges uniformly to `λ(t)` on `[0, T]`
  let lamP : (ℝ → Mat2) → ℝ → ℝ := fun F t => lamf * lv.R F ^ 2 / Frame.g F t ^ 2
  have hlamP_cont : ContinuousOn (lamP h.F) (Icc 0 lv.T) :=
    continuousOn_const.div (hg_cont.pow 2)
      (fun t ht => pow_ne_zero 2 (hold'.flow.g_pos hold'.trace ht).ne')
  have hR2_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lamf * lv.R (hn n).F ^ 2 - lamf * lv.R h.F ^ 2| ≤ ε := by
    have hsq := unif_mul hR_pos.le hR_pos.le (fun _ _ => by rw [abs_of_pos hR_pos])
      (fun _ _ => by rw [abs_of_pos hR_pos]) hR_unif hR_unif
    intro ε hε
    obtain ⟨N, hN⟩ := hsq (ε / lamf) (by positivity)
    refine ⟨N, fun n hn' t ht => ?_⟩
    have : lamf * lv.R (hn n).F ^ 2 - lamf * lv.R h.F ^ 2 =
        lamf * (lv.R (hn n).F * lv.R (hn n).F - lv.R h.F * lv.R h.F) := by ring
    rw [this, abs_mul, abs_of_pos hlam]
    calc lamf * |lv.R (hn n).F * lv.R (hn n).F - lv.R h.F * lv.R h.F|
        ≤ lamf * (ε / lamf) := mul_le_mul_of_nonneg_left (hN n hn' t ht) hlam.le
      _ = ε := mul_div_cancel₀ _ hlam.ne'
  have hg2_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.g (hn n).F t ^ 2 - Frame.g h.F t ^ 2| ≤ ε := by
    simpa only [sq] using unif_mul hgM_nn hgM_nn hgM hgM hg_unif hg_unif
  have hlamP_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |lamP (hn n).F t - lamP h.F t| ≤ ε :=
    unif_div (by positivity) (sq_pos_of_pos hgm_pos)
      (fun _ _ => le_of_eq (abs_of_nonneg (by positivity)))
      (fun t ht => pow_le_pow_left₀ hgm_pos.le (hgm t ht) 2)
      hR2_unif hg2_unif
  -- Step 3: `t0n → t0` by compactness of `[0, T]` and `hJ'.t0_unique`
  have ht0_tendsto : Tendsto t0n atTop (𝓝 t0) := by
    rw [Metric.tendsto_atTop]
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hinf⟩ := hnot
    have hex : ∀ k : ℕ, ∃ n ≥ k, ε ≤ dist (t0n n) t0 := fun k => hinf k
    -- Build a strictly increasing subsequence with `ε ≤ dist (t0n (φ k)) t0`
    choose f hf_ge hf_dist using hex
    let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev => f (prev + 1))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k => by
      change φ k < f (φ k + 1)
      have := hf_ge (φ k + 1)
      omega
    have hφ_dist : ∀ k, ε ≤ dist (t0n (φ k)) t0 := by
      intro k
      cases k with
      | zero => exact hf_dist 0
      | succ k => exact hf_dist (φ k + 1)
    have hφ_mem : ∀ k, t0n (φ k) ∈ Icc 0 lv.T :=
      fun k => ⟨(hJ (φ k)).t0_pos.le, (hJ (φ k)).t0_lt.le⟩
    obtain ⟨tstar, htstar_mem, ψ, hψ_mono, hψ_tend⟩ :=
      isCompact_Icc.tendsto_subseq hφ_mem
    have htstar_ne : tstar ≠ t0 := by
      intro heq
      subst heq
      have hlt := (Metric.tendsto_atTop.1 hψ_tend) ε hε
      obtain ⟨k, hk⟩ := hlt
      exact not_lt.2 (hφ_dist (ψ k)) (hk k le_rfl)
    -- `lamP (hn (φ (ψ k))).F (t0n (φ (ψ k))) → lamP h.F tstar`, yet equals `lv.Q ^ 3000`
    have hlam_eq : lamP h.F tstar = lv.Q ^ 3000 := by
      generalize hQ3 : lv.Q ^ 3000 = Q3
      have hconv_lam : ∀ δ > 0, ∃ N, ∀ k ≥ N,
          |lamP (hn (φ (ψ k))).F (t0n (φ (ψ k))) - lamP h.F tstar| < δ := by
        intro δ hδ
        obtain ⟨N₁, hN₁⟩ := hlamP_unif (δ / 2) (by positivity)
        have hcont_at := Metric.continuousWithinAt_iff.1 (hlamP_cont tstar htstar_mem) (δ / 2)
          (by positivity)
        obtain ⟨η, hη, hη_bd⟩ := hcont_at
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hψ_tend η hη
        refine ⟨max N₁ N₂, fun k hk => ?_⟩
        have hk1 : N₁ ≤ φ (ψ k) :=
          ((le_max_left _ _).trans hk).trans ((hψ_mono.id_le k).trans (hφ_mono.id_le (ψ k)))
        have h1 := hN₁ (φ (ψ k)) hk1 (t0n (φ (ψ k))) (hφ_mem (ψ k))
        have h2 := hη_bd (hφ_mem (ψ k)) (hN₂ k ((le_max_right _ _).trans hk))
        rw [Real.dist_eq] at h2
        calc |lamP (hn (φ (ψ k))).F (t0n (φ (ψ k))) - lamP h.F tstar|
            = |(lamP (hn (φ (ψ k))).F (t0n (φ (ψ k))) - lamP h.F (t0n (φ (ψ k)))) +
                (lamP h.F (t0n (φ (ψ k))) - lamP h.F tstar)| := by ring_nf
          _ ≤ |lamP (hn (φ (ψ k))).F (t0n (φ (ψ k))) - lamP h.F (t0n (φ (ψ k)))| +
              |lamP h.F (t0n (φ (ψ k))) - lamP h.F tstar| := abs_add_le _ _
          _ < δ / 2 + δ / 2 := by linarith
          _ = δ := add_halves δ
      by_contra hne
      have hpos : 0 < |lamP h.F tstar - Q3| := abs_pos.2 (sub_ne_zero.2 hne)
      obtain ⟨k, hk⟩ := hconv_lam _ hpos
      have hlt := hk k le_rfl
      have hq : lamP (hn (φ (ψ k))).F (t0n (φ (ψ k))) = Q3 := hQ3 ▸ (hJ (φ (ψ k))).lam_t0
      rw [hq, abs_sub_comm] at hlt
      exact lt_irrefl _ hlt
    exact htstar_ne (hJ'.t0_unique tstar htstar_mem hlam_eq)
  -- Step 4: `s0n → s0`
  have hs0_tendsto : Tendsto (fun n => (cfn n).s0) atTop (𝓝 cf.s0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hs_unif (ε / 2) (by positivity)
    have ht0_mem0 : t0 ∈ Icc 0 lv.T := ⟨hJ'.t0_pos.le, hJ'.t0_lt.le⟩
    obtain ⟨η, hη, hη_bd⟩ := Metric.continuousWithinAt_iff.1 (hs_cont t0 ht0_mem0) (ε / 2)
      (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 ht0_tendsto η hη
    refine ⟨max N₁ N₂, fun n hn' => ?_⟩
    rw [Real.dist_eq, (hJ n).s0_eq, hJ'.s0_eq]
    have ht0n_mem : t0n n ∈ Icc 0 lv.T := ⟨(hJ n).t0_pos.le, (hJ n).t0_lt.le⟩
    have h1 := hN₁ n ((le_max_left _ _).trans hn') (t0n n) ht0n_mem
    have h2 := hη_bd ht0n_mem (hN₂ n ((le_max_right _ _).trans hn'))
    rw [Real.dist_eq] at h2
    calc |lv.s (hn n).F (t0n n) - lv.s h.F t0|
        = |(lv.s (hn n).F (t0n n) - lv.s h.F (t0n n)) + (lv.s h.F (t0n n) - lv.s h.F t0)| := by
          ring_nf
      _ ≤ |lv.s (hn n).F (t0n n) - lv.s h.F (t0n n)| + |lv.s h.F (t0n n) - lv.s h.F t0| :=
          abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  -- Step 5: Uniform convergence of `bStar / ν` on `[0, T]` and `b0 / ν` on `lv.lastInterval τ`
  have hbStar_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.bStar (hn n).M (hn n).F t - Frame.bStar h.M h.F t| ≤ ε := by
    have he_unif : ∀ i : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
        |Frame.e (hn n).F t i - Frame.e h.F t i| ≤ ε := by
      intro i
      obtain ⟨BF, hBF_nn, hBF⟩ := continuousOn_abs_bound hT_nn (frob_continuousOn hF_cont)
      have hFi_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
          |(hn n).F t i 0 - h.F t i 0| ≤ ε := by
        intro ε hε
        obtain ⟨N, hN⟩ := hF_unif ε hε
        exact ⟨N, fun n hn' t ht =>
          (abs_entry_le_frob ((hn n).F t - h.F t) i 0).trans (hN n hn' t ht)⟩
      have hFi_bd : ∀ t ∈ Icc 0 lv.T, |h.F t i 0| ≤ BF := fun t ht =>
        (abs_entry_le_frob (h.F t) i 0).trans
          (by have := hBF t ht; rwa [abs_of_nonneg (frob_nonneg _)] at this)
      have hdiv := unif_div hBF_nn hgm_pos hFi_bd hgm hFi_unif hg_unif
      fin_cases i
      · exact hdiv
      · exact hdiv
    have he_bd : ∀ (i : Fin 2), ∀ t ∈ Icc 0 lv.T, |Frame.e h.F t i| ≤ 1 := by
      intro i t ht
      have hg_pos : 0 < Frame.g h.F t := hold'.flow.g_pos hold'.trace ht
      fin_cases i
      · change |h.F t 0 0 / Frame.g h.F t| ≤ 1
        rw [abs_div, abs_of_pos hg_pos, div_le_one hg_pos]
        exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (h.F t 1 0)])
      · change |h.F t 1 0 / Frame.g h.F t| ≤ 1
        rw [abs_div, abs_of_pos hg_pos, div_le_one hg_pos]
        exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (h.F t 0 0)])
    have hb_eq : ∀ (A G : ℝ → Mat2) (t : ℝ),
        Frame.bStar A G t =
          (A t 1 0 + A t 0 1) * (Frame.e G t 0 * Frame.e G t 0 - Frame.e G t 1 * Frame.e G t 1) +
          (2 * (A t 1 1 - A t 0 0)) * (Frame.e G t 0 * Frame.e G t 1) := by
      intro A G t
      simp only [Frame.bStar, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    obtain ⟨BM, hBM_nn, hBM⟩ := continuousOn_abs_bound hT_nn (frob_continuousOn hold'.cont)
    have hM_entry_unif : ∀ i j : Fin 2, ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
        |(hn n).M t i j - h.M t i j| ≤ ε := by
      intro i j ε hε
      obtain ⟨N, hN⟩ := hconv.1 ε hε
      exact ⟨N, fun n hn' t ht =>
        (abs_entry_le_frob ((hn n).M t - h.M t) i j).trans (hN n hn' t ht)⟩
    have hM_entry_bd : ∀ i j : Fin 2, ∀ t ∈ Icc 0 lv.T, |h.M t i j| ≤ BM := fun i j t ht =>
      (abs_entry_le_frob (h.M t) i j).trans
        (by have := hBM t ht; rwa [abs_of_nonneg (frob_nonneg _)] at this)
    have he00 := unif_mul zero_le_one zero_le_one (he_bd 0) (he_bd 0) (he_unif 0) (he_unif 0)
    have he11 := unif_mul zero_le_one zero_le_one (he_bd 1) (he_bd 1) (he_unif 1) (he_unif 1)
    have he01 := unif_mul zero_le_one zero_le_one (he_bd 0) (he_bd 1) (he_unif 0) (he_unif 1)
    have hdiff_e := unif_sub he00 he11
    have hM1 := unif_add (hM_entry_unif 1 0) (hM_entry_unif 0 1)
    have hM2 : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
        |2 * ((hn n).M t 1 1 - (hn n).M t 0 0) - 2 * (h.M t 1 1 - h.M t 0 0)| ≤ ε := by
      have hs := unif_sub (hM_entry_unif 1 1) (hM_entry_unif 0 0)
      intro ε hε
      obtain ⟨N, hN⟩ := hs (ε / 2) (by positivity)
      refine ⟨N, fun n hn' t ht => ?_⟩
      rw [← mul_sub, abs_mul, abs_of_pos two_pos]
      linarith [hN n hn' t ht]
    have ht1 := unif_mul (by linarith : 0 ≤ 2 * BM) (by norm_num : (0 : ℝ) ≤ 2)
      (fun t ht => (abs_add_le _ _).trans (by linarith [hM_entry_bd 1 0 t ht, hM_entry_bd 0 1 t ht]))
      (fun t ht => (abs_sub _ _).trans (by
        rw [abs_mul, abs_mul]
        have h0 := he_bd 0 t ht; have h1 := he_bd 1 t ht
        nlinarith [abs_nonneg (Frame.e h.F t 0), abs_nonneg (Frame.e h.F t 1)]))
      hM1 hdiff_e
    have ht2 := unif_mul (by linarith : 0 ≤ 4 * BM) zero_le_one
      (fun t ht => by
        rw [abs_mul, abs_of_pos two_pos]
        have := (abs_sub _ _).trans (add_le_add (hM_entry_bd 1 1 t ht) (hM_entry_bd 0 0 t ht))
        linarith)
      (fun t ht => by
        rw [abs_mul]
        nlinarith [he_bd 0 t ht, he_bd 1 t ht, abs_nonneg (Frame.e h.F t 0),
          abs_nonneg (Frame.e h.F t 1)])
      hM2 he01
    have hall := unif_add ht1 ht2
    intro ε hε
    obtain ⟨N, hN⟩ := hall ε hε
    exact ⟨N, fun n hn' t ht => by rw [hb_eq, hb_eq]; exact hN n hn' t ht⟩
  have hbStar_cont : ContinuousOn (Frame.bStar h.M h.F) (Icc 0 lv.T) := by
    have he0_c : ContinuousOn (fun t => Frame.e h.F t 0) (Icc 0 lv.T) := by
      simp only [Frame.e, Matrix.cons_val_zero]
      exact (continuousOn_entry hF_cont 0 0).div hg_cont
        (fun t ht => (hold'.flow.g_pos hold'.trace ht).ne')
    have he1_c : ContinuousOn (fun t => Frame.e h.F t 1) (Icc 0 lv.T) := by
      simp only [Frame.e, Matrix.cons_val_one]
      exact (continuousOn_entry hF_cont 1 0).div hg_cont
        (fun t ht => (hold'.flow.g_pos hold'.trace ht).ne')
    have heq : ∀ t, Frame.bStar h.M h.F t =
        (h.M t 1 0 + h.M t 0 1) * (Frame.e h.F t 0 * Frame.e h.F t 0 -
          Frame.e h.F t 1 * Frame.e h.F t 1) +
        (2 * (h.M t 1 1 - h.M t 0 0)) * (Frame.e h.F t 0 * Frame.e h.F t 1) := by
      intro t
      simp only [Frame.bStar, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    show ContinuousOn (fun t => Frame.bStar h.M h.F t) (Icc 0 lv.T)
    simp_rw [heq]
    exact (((continuousOn_entry hold'.cont 1 0).add (continuousOn_entry hold'.cont 0 1)).mul
      ((he0_c.mul he0_c).sub (he1_c.mul he1_c))).add
      ((continuousOn_const.mul ((continuousOn_entry hold'.cont 1 1).sub
        (continuousOn_entry hold'.cont 0 0))).mul (he0_c.mul he1_c))
  obtain ⟨Bbs, hBbs_nn, hBbs⟩ := continuousOn_abs_bound hT_nn hbStar_cont
  have hBhatP_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc 0 lv.T,
      |Frame.bStar (hn n).M (hn n).F t / lv.nu (hn n).F t -
        Frame.bStar h.M h.F t / lv.nu h.F t| ≤ ε :=
    unif_div hBbs_nn hνm_pos hBbs hνm hbStar_unif hnu_unif
  have hBhatP_cont : ContinuousOn (fun t => Frame.bStar h.M h.F t / lv.nu h.F t) (Icc 0 lv.T) :=
    hbStar_cont.div hnu_cont (fun t ht => (lt_of_lt_of_le hνm_pos (hνm t ht)).ne')
  -- `b0 / ν` on `lv.lastInterval τ = Icc a_last lv.T`
  set a_last : ℝ := lv.T - τ * lv.l ^ 12 / lv.Hp
  have halast_le : a_last ≤ lv.T := hJ'.t0_mem.1.trans hJ'.t0_lt.le
  have hb0_cont : ContinuousOn h.b0 (lv.lastInterval τ) := by
    intro t ht
    set L_b0 : ℝ := K.C * lv.Hp ^ 2 / lv.l ^ 22
    exact Metric.continuousWithinAt_iff.2 fun ε hε => ⟨ε / (|L_b0| + 1), by positivity,
      fun t' ht' hd => by
        rw [Real.dist_eq] at hd ⊢
        have hlip := hold'.b0_lip t' ht' t ht
        calc |h.b0 t' - h.b0 t| ≤ L_b0 * |t' - t| := hlip
          _ ≤ |L_b0| * |t' - t| := mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
          _ ≤ (|L_b0| + 1) * |t' - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (|L_b0| + 1) * (ε / (|L_b0| + 1)) := mul_lt_mul_of_pos_left hd (by positivity)
          _ = ε := mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨Bb0, hBb0_nn, hBb0⟩ := continuousOn_abs_bound halast_le hb0_cont
  -- Restrict `lastInterval τ ∩ Icc 0 lv.T = Icc (max 0 a_last) lv.T`
  set a_dom : ℝ := max 0 a_last
  have hadom_le : a_dom ≤ lv.T := max_le hT_nn halast_le
  have hdom_sub0 : Icc a_dom lv.T ⊆ Icc 0 lv.T := Icc_subset_Icc (le_max_left _ _) le_rfl
  have hdom_subL : Icc a_dom lv.T ⊆ lv.lastInterval τ := Icc_subset_Icc (le_max_right _ _) le_rfl
  have hBP_unif : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc a_dom lv.T,
      |(hn n).b0 t / lv.nu (hn n).F t - h.b0 t / lv.nu h.F t| ≤ ε :=
    unif_div hBb0_nn hνm_pos (fun t ht => hBb0 t (hdom_subL ht))
      (fun t ht => hνm t (hdom_sub0 ht))
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hconv.2.1 ε hε
        exact ⟨N, fun n hn' t ht => hN n hn' t (hdom_subL ht)⟩)
      (fun ε hε => by
        obtain ⟨N, hN⟩ := hnu_unif ε hε
        exact ⟨N, fun n hn' t ht => hN n hn' t (hdom_sub0 ht)⟩)
  have hBP_cont : ContinuousOn (fun t => h.b0 t / lv.nu h.F t) (Icc a_dom lv.T) :=
    (hb0_cont.mono hdom_subL).div (hnu_cont.mono hdom_sub0)
      (fun t ht => (lt_of_lt_of_le hνm_pos (hνm t (hdom_sub0 ht))).ne')
  -- Step 6: Inverse-time stability via `s_n(t₂) - s_n(t₁) ≥ (νm / 2) * (t₂ - t₁)`
  obtain ⟨N_nu, hN_nu⟩ := hnu_unif (νm / 2) (by positivity)
  have hsn_lower : ∀ n ≥ N_nu, ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T,
      (νm / 2) * |t₁ - t₂| ≤ |lv.s (hn n).F t₁ - lv.s (hn n).F t₂| := by
    intro n hn' t₁ ht₁ t₂ ht₂
    have hstep : ∀ a ∈ Icc 0 lv.T, ∀ b ∈ Icc 0 lv.T, a ≤ b →
        (νm / 2) * (b - a) ≤ lv.s (hn n).F b - lv.s (hn n).F a := by
      intro a ha b hb hab
      unfold Level.s
      have hi1 : IntervalIntegrable (lv.nu (hn n).F) volume a b :=
        ((hnun_cont n).mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab
      have hi2 : IntervalIntegrable (lv.nu (hn n).F) volume b lv.T :=
        ((hnun_cont n).mono (Icc_subset_Icc hb.1 le_rfl)).intervalIntegrable_of_Icc hb.2
      have hdiff : (-∫ u in b..lv.T, lv.nu (hn n).F u) - (-∫ u in a..lv.T, lv.nu (hn n).F u) =
          ∫ u in a..b, lv.nu (hn n).F u := by
        have hadj : (∫ u in a..b, lv.nu (hn n).F u) + (∫ u in b..lv.T, lv.nu (hn n).F u) =
            ∫ u in a..lv.T, lv.nu (hn n).F u :=
          intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        linarith
      rw [hdiff]
      have hmono := intervalIntegral.integral_mono_on hab
        (intervalIntegrable_const (c := νm / 2)) hi1
        (fun u hu => by
          have hu' : u ∈ Icc 0 lv.T := ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩
          have h1 := (abs_le.1 (hN_nu n hn' u hu')).1
          linarith [hνm u hu'])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    rcases le_total t₁ t₂ with hle | hle
    · rw [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.2 hle),
        abs_sub_comm (lv.s (hn n).F t₁), abs_of_nonneg (by
          have := hstep t₁ ht₁ t₂ ht₂ hle; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ νm / 2) (sub_nonneg.2 hle)])]
      exact hstep t₁ ht₁ t₂ ht₂ hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle), abs_of_nonneg (by
          have := hstep t₂ ht₂ t₁ ht₁ hle; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ νm / 2) (sub_nonneg.2 hle)])]
      exact hstep t₂ ht₂ t₁ ht₁ hle
  -- Helper: surjectivity of `lv.s F` from `Icc t_init lv.T` onto `Icc (lv.s F t_init) 0`
  have hs_surj : ∀ (F : ℝ → Mat2) (t_init : ℝ), 0 ≤ t_init → t_init ≤ lv.T →
      ContinuousOn (lv.s F) (Icc 0 lv.T) →
      ∀ σ ∈ Icc (lv.s F t_init) 0, ∃ t ∈ Icc t_init lv.T, lv.s F t = σ := by
    intro F t_init ht0 htT hcont σ hσ
    have hsT : lv.s F lv.T = 0 := by unfold Level.s; simp
    have hmem : σ ∈ Icc (lv.s F t_init) (lv.s F lv.T) := by rwa [hsT]
    exact intermediate_value_Icc htT (hcont.mono (Icc_subset_Icc ht0 le_rfl)) hmem
  -- `lv.se lamf < 0` from `hJ'.te`
  have hse_neg : lv.se lamf < 0 := by
    obtain ⟨te, _, hte_lt, hte_eq⟩ := hJ'.te
    have hsT : lv.s h.F lv.T = 0 := by unfold Level.s; simp
    unfold Level.se
    rw [← hte_eq, ← hsT]
    exact hJ'.s_mono ⟨by linarith [hJ'.t0_pos], hte_lt.le⟩ (right_mem_Icc.2 hT_nn) hte_lt
  -- Generic convergence of `(lam, B, Bhat)` along any family `(σ_n, σ)` with `|σ_n - σ| → 0`
  have hcoeff_family : ∀ (I : Set ℝ) (σn : ℕ → ℝ → ℝ) (σ : ℝ → ℝ),
      (∀ n, ∀ i ∈ I, σn n i ∈ Icc (cfn n).s0 0) →
      (∀ i ∈ I, σ i ∈ Icc cf.s0 0) →
      (∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ i ∈ I, |σn n i - σ i| ≤ δ) →
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ i ∈ I,
        |(cfn n).lam (σn n i) - cf.lam (σ i)| ≤ ε ∧
        |(cfn n).B (σn n i) - cf.B (σ i)| ≤ ε ∧
        |(cfn n).Bhat (σn n i) - cf.Bhat (σ i)| ≤ ε := by
    intro I σn σ hσn hσ hσ_conv
    have htn_ex : ∀ n (i : ℝ), ∃ t : ℝ,
        (i ∈ I → t ∈ Icc (t0n n) lv.T ∧ lv.s (hn n).F t = σn n i) := by
      intro n i
      by_cases hi : i ∈ I
      · obtain ⟨t, ht, hst⟩ := hs_surj (hn n).F (t0n n) (hJ n).t0_pos.le (hJ n).t0_lt.le
          (hsn_cont n) (σn n i) (by rw [← (hJ n).s0_eq]; exact hσn n i hi)
        exact ⟨t, fun _ => ⟨ht, hst⟩⟩
      · exact ⟨lv.T, fun h' => absurd h' hi⟩
    choose tn htn using htn_ex
    have ht_ex : ∀ (i : ℝ), ∃ t : ℝ,
        (i ∈ I → t ∈ Icc t0 lv.T ∧ lv.s h.F t = σ i) := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨t, ht, hst⟩ := hs_surj h.F t0 hJ'.t0_pos.le hJ'.t0_lt.le
          hs_cont (σ i) (by rw [← hJ'.s0_eq]; exact hσ i hi)
        exact ⟨t, fun _ => ⟨ht, hst⟩⟩
      · exact ⟨lv.T, fun h' => absurd h' hi⟩
    choose t ht using ht_ex
    have htn_dom : ∀ n, ∀ i ∈ I, tn n i ∈ Icc a_dom lv.T := fun n i hi =>
      ⟨max_le ((hJ n).t0_pos.le.trans (htn n i hi).1.1)
        ((hJ n).t0_mem.1.trans (htn n i hi).1.1), (htn n i hi).1.2⟩
    have ht_dom : ∀ i ∈ I, t i ∈ Icc a_dom lv.T := fun i hi =>
      ⟨max_le (hJ'.t0_pos.le.trans (ht i hi).1.1)
        (hJ'.t0_mem.1.trans (ht i hi).1.1), (ht i hi).1.2⟩
    have ht_unif : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ i ∈ I, |tn n i - t i| ≤ δ := by
      intro δ hδ
      obtain ⟨N₁, hN₁⟩ := hσ_conv (δ * νm / 4) (by positivity)
      obtain ⟨N₂, hN₂⟩ := hs_unif (δ * νm / 4) (by positivity)
      refine ⟨max N_nu (max N₁ N₂), fun n hn' i hi => ?_⟩
      have h1 := hsn_lower n ((le_max_left _ _).trans hn')
        (tn n i) (hdom_sub0 (htn_dom n i hi)) (t i) (hdom_sub0 (ht_dom i hi))
      have h2 : |lv.s (hn n).F (tn n i) - lv.s (hn n).F (t i)| ≤ δ * νm / 2 := by
        rw [(htn n i hi).2]
        calc |σn n i - lv.s (hn n).F (t i)|
            = |(σn n i - σ i) + (lv.s h.F (t i) - lv.s (hn n).F (t i))| := by
              rw [(ht i hi).2]; ring_nf
          _ ≤ |σn n i - σ i| + |lv.s h.F (t i) - lv.s (hn n).F (t i)| := abs_add_le _ _
          _ = |σn n i - σ i| + |lv.s (hn n).F (t i) - lv.s h.F (t i)| := by
              rw [abs_sub_comm (lv.s h.F (t i))]
          _ ≤ δ * νm / 4 + δ * νm / 4 := add_le_add
              (hN₁ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') i hi)
              (hN₂ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn') (t i)
                (hdom_sub0 (ht_dom i hi)))
          _ = δ * νm / 2 := by ring
      have h3 : (νm / 2) * |tn n i - t i| ≤ (νm / 2) * δ := by linarith
      exact le_of_mul_le_mul_left h3 (by positivity)
    have hlam_c := unif_comp_Icc hlamP_cont hlamP_unif
      (fun n i hi => hdom_sub0 (htn_dom n i hi)) (fun i hi => hdom_sub0 (ht_dom i hi)) ht_unif
    have hB_c := unif_comp_Icc hBP_cont hBP_unif htn_dom ht_dom ht_unif
    have hBhat_c := unif_comp_Icc hBhatP_cont hBhatP_unif
      (fun n i hi => hdom_sub0 (htn_dom n i hi)) (fun i hi => hdom_sub0 (ht_dom i hi)) ht_unif
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hlam_c ε hε
    obtain ⟨N₂, hN₂⟩ := hB_c ε hε
    obtain ⟨N₃, hN₃⟩ := hBhat_c ε hε
    refine ⟨max N₁ (max N₂ N₃), fun n hn' i hi => ?_⟩
    have hcn := (hJ n).coeffs (tn n i) (htn n i hi).1
    have hc := hJ'.coeffs (t i) (ht i hi).1
    rw [← (htn n i hi).2, ← (ht i hi).2]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcn.1, hc.1]; exact hN₁ n ((le_max_left _ _).trans hn') i hi
    · rw [hcn.2.2.1, hc.2.2.1]
      exact hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hn') i hi
    · rw [hcn.2.2.2, hc.2.2.2]
      exact hN₃ n (((le_max_right _ _).trans (le_max_right _ _)).trans hn') i hi
  -- Apply `hcoeff_family` to both `𝓘` (`timeI`) and `𝒥` (`Icc se 0`)
  refine ⟨ht0_tendsto, hs0_tendsto, fun ε hε => ?_⟩
  have hI := hcoeff_family (Icc (0 : ℝ) 1)
    (fun n u => timeI (cfn n).s0 (lv.se lamf) u)
    (fun u => timeI cf.s0 (lv.se lamf) u)
    (fun n u hu => by
      unfold timeI
      have hlt : (cfn n).s0 < lv.se lamf := by rw [(hJ n).s0_eq]; exact (hJ n).s0_lt
      constructor
      · nlinarith [hu.1]
      · nlinarith [hu.2, hse_neg])
    (fun u hu => by
      unfold timeI
      have hlt : cf.s0 < lv.se lamf := by rw [hJ'.s0_eq]; exact hJ'.s0_lt
      constructor
      · nlinarith [hu.1]
      · nlinarith [hu.2, hse_neg])
    (fun δ hδ => by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hs0_tendsto δ hδ
      refine ⟨N, fun n hn' u hu => ?_⟩
      have heq : timeI (cfn n).s0 (lv.se lamf) u - timeI cf.s0 (lv.se lamf) u =
          (1 - u) * ((cfn n).s0 - cf.s0) := by unfold timeI; ring
      rw [heq, abs_mul, abs_of_nonneg (by linarith [hu.2])]
      have hd := (Real.dist_eq _ _ ▸ hN n hn').le
      calc (1 - u) * |(cfn n).s0 - cf.s0| ≤ 1 * δ :=
            mul_le_mul (by linarith [hu.1]) hd (abs_nonneg _) zero_le_one
        _ = δ := one_mul δ)
    ε hε
  have hJ_int := hcoeff_family (Icc (lv.se lamf) 0)
    (fun _ s => s) (fun s => s)
    (fun n s hs => ⟨((hJ n).s0_eq ▸ (hJ n).s0_lt).le.trans hs.1, hs.2⟩)
    (fun s hs => ⟨(hJ'.s0_eq ▸ hJ'.s0_lt).le.trans hs.1, hs.2⟩)
    (fun δ hδ => ⟨0, fun _ _ _ _ => by simpa using hδ.le⟩)
    ε hε
  obtain ⟨N₁, hN₁⟩ := hI
  obtain ⟨N₂, hN₂⟩ := hJ_int
  exact ⟨max N₁ N₂, fun n hn' =>
    ⟨fun τ hτ => hN₁ n ((le_max_left _ _).trans hn') τ hτ,
     fun s hs => hN₂ n ((le_max_right _ _).trans hn') s hs⟩⟩

/-! ### Lemma `l:slow` -/

/-- The objects constructed in Lemma `l:slow`: the number `N` of periods, the field `V^e(t, X, Y)`
on `[0, t₀]`, the field `Φ(s, x, Y)` on `[s₀, 0]`, the graph `Z_e(t, X, y)` of `W_e` and the graph
`Z_b(s, x, y)`. -/
structure SlowOut where
  N : ℕ
  Ve : ℝ → ℝ × ℝ → ℝ × ℝ
  Φ : ℝ → ℝ × ℝ → ℝ × ℝ
  Ze : ℝ → ℝ × ℝ → ℝ
  Zb : ℝ → ℝ × ℝ → ℝ

/-- The scalar `W_e(t, X, Y)` of the graph `Z_e` (in the variables `(X, Y)`). -/
def SlowOut.We (o : SlowOut) (P : Profile) (t : ℝ) : ℝ × ℝ → ℝ := graphScalar P (o.Ze t)

/-- The residual `𝓔_e = (𝒜 + (ν K_d W_e + V^e) · ∇) W_e` of (e:slowearly). -/
def SlowOut.resE (ϱ : GevreyBump) (lv : Level) (P : Profile) (h : StripInput) (o : SlowOut)
    (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  stripResidual ϱ lv ⟨h.M, h.F, h.b0, o.Ve, fun _ _ => 0⟩ ⟨o.We P, fun _ => 0⟩ t p

/-- The conclusions of Lemma `l:slow` at the order `m`, with the power `C_m`. -/
structure SlowOut.Good (ϱ : GevreyBump) (P : Profile) (lv : Level) (h : StripInput) (t0 : ℝ)
    (cf : Coeffs) (m : ℕ) (Cm : ℝ) (o : SlowOut) : Prop where
  N_eq : o.N = ⌈lv.D ^ (6 / 5 : ℝ)⌉₊
  -- the fields
  Ve_smooth : ∀ t ∈ Icc 0 t0, ContDiff ℝ ∞ (o.Ve t) ∧ ∀ p, o.Ve t (-p) = -o.Ve t p
  Ve_cont : ∀ i ≤ m, ContinuousOn
    (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (o.Ve a.1) a.2) (Icc 0 t0 ×ˢ univ)
  Φ_smooth : ∀ s ∈ Icc cf.s0 0, ContDiff ℝ ∞ (o.Φ s) ∧ PerX o.N (o.Φ s) ∧
    ∀ p, o.Φ s (-p) = -o.Φ s p
  Φ_cont : ∀ i ≤ m, ContinuousOn
    (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (o.Φ a.1) a.2) (Icc cf.s0 0 ×ˢ univ)
  /-- (e:earlyfield) -/
  earlyfield : ∀ t ∈ Icc 0 t0, ∀ i ≤ m, ∀ p ∈ sqr (lv.Rb / 2),
    ‖iteratedFDerivWithin ℝ i (fun z => o.Ve t z - h.V0 t z) (sqr (lv.Rb / 2)) p‖ ≤
      exp (-lv.calM')
  /-- (e:latefield) -/
  latefield : ∀ t ∈ Icc t0 lv.T, ∀ i ≤ m, ∀ p ∈ sqr (lv.Rb / 2),
    ‖iteratedFDerivWithin ℝ i
        (fun z : ℝ × ℝ => lv.nu h.F t • o.Φ (lv.s h.F t) (cf.lam (lv.s h.F t) * z.1, z.2) -
          h.V0 t z) (sqr (lv.Rb / 2)) p‖ ≤ exp (-lv.calM')
  /-- the global bounds `Q^{C_m} D^{-9/10}` -/
  Ve_bd : ∀ t ∈ Icc 0 t0, FieldCmLe m (o.Ve t) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))
  Φ_bd : ∀ s ∈ Icc cf.s0 0, FieldCmLe m (o.Φ s) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))
  -- the scalar before `t₀`
  Ze_init : ∀ p : ℝ × ℝ, p.2 ∈ P.E → o.Ze 0 p = 0
  Ze_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => o.Ze a.1 a.2) (Icc 0 t0 ×ˢ (univ ×ˢ P.E))
  Ze_bd : ∀ t ∈ Icc 0 t0, OddGraph (o.Ze t) ∧
    CmLe P m (o.Ze t) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))
  /-- (e:slowearly) -/
  slowearly : ∀ t ∈ Ioo 0 t0, ∀ i ≤ m, ∀ p : ℝ × ℝ,
    ‖iteratedFDeriv ℝ i (o.resE ϱ lv P h t) p‖ ≤ exp (-lv.calM')
  -- the graph after `t₀`
  Zb_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => o.Zb a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ P.E))
  Zb_bd : ∀ s ∈ Icc cf.s0 0, PerX o.N (o.Zb s) ∧ OddGraph (o.Zb s) ∧
    CmLe P m (o.Zb s) (lv.Q ^ Cm / lv.D ^ (9 / 10 : ℝ))
  /-- (e:slowlate), with the prescribed field `Φ`, the shear `B̂` and the cut-off velocity -/
  slowlate : ∀ s ∈ Icc cf.s0 0,
    CmLe P m (fun p => derivWithin (fun σ => o.Zb σ p) (Icc cf.s0 0) s -
      graphF ϱ (some lv.d) P (cf.lam s) (cf.Bhat s) (o.Φ s) (o.Zb s) p) (exp (-lv.calM'))
  /-- (e:slowmatch) -/
  slowmatch : ∀ i ≤ m, ∀ p ∈ {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 2 ∧ z.2 ∈ P.E},
    ‖iteratedFDerivWithin ℝ i
        (fun z : ℝ × ℝ => o.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2) - o.Ze t0 z)
        {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 2 ∧ z.2 ∈ P.E} p‖ ≤ exp (-lv.calM')

/-- Convergence of the objects of Lemma `l:slow`, uniformly in time after the affine
identification of `[0, t₀]` and of `[s₀, s_e]` with `[0, 1]`, in `C^m` in space. The convergence
of `∂_s Z_b` is included: it is needed for the convergence of the residual `F_Z` of the
reference `Z_b + Z_p` in `RefData.Tendsto` (Section 11.3, line 2185). -/
def SlowOut.Tendsto (P : Profile) (m : ℕ) (se : ℝ) (t0n : ℕ → ℝ) (t0 : ℝ) (s0n : ℕ → ℝ)
    (s0 : ℝ) (on : ℕ → SlowOut) (o : SlowOut) : Prop :=
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
    (∀ τ ∈ Icc (0 : ℝ) 1,
      FieldCmLe m (fun p => (on n).Ve (τ * t0n n) p - o.Ve (τ * t0) p) ε ∧
      CmLe P m (fun p => (on n).Ze (τ * t0n n) p - o.Ze (τ * t0) p) ε ∧
      FieldCmLe m (fun p => (on n).Φ (timeI (s0n n) se τ) p - o.Φ (timeI s0 se τ) p) ε ∧
      CmLe P m (fun p => (on n).Zb (timeI (s0n n) se τ) p - o.Zb (timeI s0 se τ) p) ε ∧
      CmLe P m (fun p =>
        derivWithin (fun σ => (on n).Zb σ p) (Icc (s0n n) 0) (timeI (s0n n) se τ) -
          derivWithin (fun σ => o.Zb σ p) (Icc s0 0) (timeI s0 se τ)) ε) ∧
    ∀ s ∈ Icc se 0, FieldCmLe m (fun p => (on n).Φ s p - o.Φ s p) ε ∧
      CmLe P m (fun p => (on n).Zb s p - o.Zb s p) ε ∧
      CmLe P m (fun p => derivWithin (fun σ => (on n).Zb σ p) (Icc (s0n n) 0) s -
        derivWithin (fun σ => o.Zb σ p) (Icc s0 0) s) ε


end SQG
