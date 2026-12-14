/-
Category B1a support (`sqg.tex` §5.1, CMT local existence): linear-transport Picard iteration,
uniform `H^s` a priori bounds for all `s : ℕ` on the fixed `H^5`-controlled time interval
`[0, T]` (`T = c / √(Hs 5 θ₀ + 1)`), and geometric `L²` contraction `N2 (θ_{n+1} - θ_n) ≤ C (1/3)^n`.

Built directly on:
* `Sqg/Skeleton/TransportMore.lean` (`exists_transported`),
* `Sqg/Torus/Velocity.lean` (`exists_velocity_family`),
* `Sqg/WellPosed/{Calc,Sobolev,Product,Vel,Time}.lean` (`hasDerivAt_Hs_slice`,
  `abs_integral_pdw_adv_le`, `integral_mul_adv_eq_zero`, `sobolev_Hs`).

Zero `sorry`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Skeleton.TransportMore
import Sqg.WellPosed.Time
import Sqg.WellPosed.Stability

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace SQG.CMT

/-! ### Part 1: Weighted Exponential Grönwall Lemma -/

/-- **Weighted exponential ODE comparison.** If `E : ℝ → ℝ` is continuous on `[0, T]` and
satisfies `E'(t) ≤ A E(t) + C e^{Λ t} + B` on `(0, T)` with `0 < A < Λ` and `0 ≤ B, C`, then
`E(t) ≤ (E(0) + B / A) e^{A t} + (C / (Λ - A)) e^{Λ t}` for all `t ∈ [0, T]`. -/
theorem gronwall_linear_exp {T A B C Λ : ℝ} (hT : 0 < T) (hA : 0 < A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hAΛ : A < Λ) {E E' : ℝ → ℝ}
    (hc : ContinuousOn E (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ A * E t + C * exp (Λ * t) + B) :
    ∀ t ∈ Icc 0 T, E t ≤ (E 0 + B / A) * exp (A * t) + (C / (Λ - A)) * exp (Λ * t) := by
  have hΛA : 0 < Λ - A := sub_pos.mpr hAΛ
  let g : ℝ → ℝ := fun t =>
    exp (-A * t) * E t - (C / (Λ - A)) * exp ((Λ - A) * t) + (B / A) * exp (-A * t)
  have hgc : ContinuousOn g (Icc 0 T) := by
    refine (((Continuous.continuousOn (by fun_prop)).mul hc).sub
      (Continuous.continuousOn (by fun_prop))).add (Continuous.continuousOn (by fun_prop))
  have hgd : ∀ t ∈ Ioo 0 T, HasDerivAt g
      (exp (-A * t) * (E' t - A * E t - C * exp (Λ * t) - B)) t := by
    intro t ht
    have heA : HasDerivAt (fun τ => exp (-A * τ)) (-A * exp (-A * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-A)).exp
    have heΛ : HasDerivAt (fun τ => exp ((Λ - A) * τ)) ((Λ - A) * exp ((Λ - A) * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (Λ - A)).exp
    have h1 := heA.mul (hd t ht)
    have h2 := heΛ.const_mul (C / (Λ - A))
    have h3 := heA.const_mul (B / A)
    have hsum := (h1.sub h2).add h3
    convert hsum using 1
    have hexp : exp (-A * t) * exp (Λ * t) = exp ((Λ - A) * t) := by
      rw [← exp_add]; congr 1; ring
    have hA_ne : A ≠ 0 := hA.ne'
    have hΛA_ne : Λ - A ≠ 0 := hΛA.ne'
    calc exp (-A * t) * (E' t - A * E t - C * exp (Λ * t) - B)
        = exp (-A * t) * E' t - A * exp (-A * t) * E t -
            C * (exp (-A * t) * exp (Λ * t)) - B * exp (-A * t) := by ring
      _ = exp (-A * t) * E' t - A * exp (-A * t) * E t -
            C * exp ((Λ - A) * t) - B * exp (-A * t) := by rw [hexp]
      _ = -A * exp (-A * t) * E t + exp (-A * t) * E' t -
            C / (Λ - A) * ((Λ - A) * exp ((Λ - A) * t)) +
            B / A * (-A * exp (-A * t)) := by field_simp; ring
  have hanti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hgc ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hgd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hgd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [hbound t ht])
  intro t ht
  have hgt : g t ≤ g 0 := hanti ⟨le_rfl, hT.le⟩ ht ht.1
  have hg0 : g 0 = E 0 - C / (Λ - A) + B / A := by simp [g]
  have hBA_nn : 0 ≤ (B / A) * exp (-A * t) := by positivity
  have hCA_nn : 0 ≤ C / (Λ - A) := by positivity
  have hstep : exp (-A * t) * E t ≤ (E 0 + B / A) + (C / (Λ - A)) * exp ((Λ - A) * t) := by
    dsimp only [g] at hgt
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (exp_pos (A * t)).le
  have hcancel1 : exp (A * t) * (exp (-A * t) * E t) = E t := by
    rw [← mul_assoc, ← exp_add]; simp
  have hcancel2 : exp (A * t) * exp ((Λ - A) * t) = exp (Λ * t) := by
    rw [← exp_add]; congr 1; ring
  calc E t = exp (A * t) * (exp (-A * t) * E t) := hcancel1.symm
    _ ≤ exp (A * t) * ((E 0 + B / A) + (C / (Λ - A)) * exp ((Λ - A) * t)) := hmul
    _ = (E 0 + B / A) * exp (A * t) + (C / (Λ - A)) * (exp (A * t) * exp ((Λ - A) * t)) := by ring
    _ = (E 0 + B / A) * exp (A * t) + (C / (Λ - A)) * exp (Λ * t) := by rw [hcancel2]

/-- Specialization of `gronwall_linear_exp` to homogeneous linear Grönwall (`B = C = 0`). -/
lemma gronwall_linear {T A : ℝ} (hT : 0 < T) (hA : 0 < A) {E E' : ℝ → ℝ}
    (hc : ContinuousOn E (Icc 0 T))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt E (E' t) t)
    (hbound : ∀ t ∈ Ioo 0 T, E' t ≤ A * E t) :
    ∀ t ∈ Icc 0 T, E t ≤ E 0 * exp (A * t) := by
  intro t ht
  have h := gronwall_linear_exp hT hA le_rfl le_rfl (lt_add_one A) hc hd
    (fun s hs => by simpa using hbound s hs) t ht
  simpa using h

/-! ### Part 2: Tame Commutator Estimate for `s ≥ 6` -/

/-- **Tame commutator estimate** for `s ≥ 6`: for a divergence-free velocity `(a₁, a₂)` and
scalar `f`, each `L²` inner product `|⟨∂^w f, ∂^w (a · ∇f)⟩|` (`|w| ≤ s`) is linear in the
top-order norms `Hs s f` and `Hs s aᵢ`, with coefficients depending only on `Hs 5` and lower
order `Hs (s - 1)`. -/
theorem abs_integral_pdw_adv_tame {a₁ a₂ f : ℝ × ℝ → ℝ} (ha₁ : SP a₁) (ha₂ : SP a₂)
    (hdiv : ∀ z, pd true a₁ z + pd false a₂ z = 0) (hf : SP f) {s : ℕ} (hs : 6 ≤ s)
    {w : List Bool} (hw : w.length ≤ s) :
    |∫ z in Q, pdw w f z * pdw w (fun z => a₁ z * pd true f z + a₂ z * pd false f z) z| ≤
      √(K0 s) * ((√(Hs 5 a₁) + √(Hs 5 a₂)) * Hs s f +
        √(Hs 5 f) * (√(Hs s a₁) + √(Hs s a₂)) * √(Hs s f) +
        √(Hs (s - 1) f) * (√(Hs (s - 1) a₁) + √(Hs (s - 1) a₂)) * √(Hs s f)) := by
  set G := pdw w f with hGdef
  have hG : SP G := hf.pdw w
  set R : Bool → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun b a z =>
    ((nsplits w).map fun p => pdw p.1 a z * pdw p.2 (pd b f) z).sum with hRdef
  have hRsp : ∀ b a, SP a → SP (R b a) := fun b a ha =>
    SP.listSum _ fun p _ => (ha.pdw p.1).mul ((hf.pd b).pdw p.2)
  have e : ∀ (b : Bool) (a : ℝ × ℝ → ℝ), SP a →
      pdw w (fun z => a z * pd b f z) = fun z => a z * pd b G z + R b a z := by
    intro b a ha
    rw [pdw_mul' ha (hf.pd b), pdw_pd hf]
  have hterm : ∀ (b : Bool) (a : ℝ × ℝ → ℝ) (ha : SP a) (p : List Bool × List Bool),
      p ∈ nsplits w →
      N2 (fun z => pdw p.1 a z * pdw p.2 (pd b f) z) ≤
        sobC * (Hs 5 a * Hs s f + Hs 5 f * Hs s a + Hs (s - 1) f * Hs (s - 1) a) := by
    intro b a ha p hp
    have hlen := length_of_mem_nsplits hp
    have hq_eq : pdw p.2 (pd b f) = pdw (p.2 ++ [b]) f := by
      rw [pdw_append]; rfl
    rw [hq_eq]
    have hnn1 : 0 ≤ Hs 5 a * Hs s f := mul_nonneg (Hs_nonneg _ _) (Hs_nonneg _ _)
    have hnn2 : 0 ≤ Hs 5 f * Hs s a := mul_nonneg (Hs_nonneg _ _) (Hs_nonneg _ _)
    have hnn3 : 0 ≤ Hs (s - 1) f * Hs (s - 1) a := mul_nonneg (Hs_nonneg _ _) (Hs_nonneg _ _)
    have hC := sobC_nonneg
    by_cases hp3 : p.1.length ≤ 3
    · -- Low derivative on `a` (`|p.1| + 2 ≤ 5`), top derivative on `f` (`|p.2| + 1 ≤ s`)
      have h1 := N2_mul_le (ha.pdw p.1).continuous (hf.pdw (p.2 ++ [b])).continuous
        (fun z => sobolev_Hs ha (s := 5) (by omega) z)
      have h2 := N2_pdw_le_Hs (s := s) (w := p.2 ++ [b]) (by simp; omega) f
      calc N2 (fun z => pdw p.1 a z * pdw (p.2 ++ [b]) f z)
          ≤ sobC * Hs 5 a * N2 (pdw (p.2 ++ [b]) f) := h1
        _ ≤ sobC * Hs 5 a * Hs s f := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (Hs_nonneg _ _))
        _ = sobC * (Hs 5 a * Hs s f) := by ring
        _ ≤ sobC * (Hs 5 a * Hs s f + Hs 5 f * Hs s a + Hs (s - 1) f * Hs (s - 1) a) :=
            mul_le_mul_of_nonneg_left (by linarith) hC
    · by_cases hps : p.1.length = s
      · -- Top derivative on `a` (`|p.1| = s`), low derivative on `f` (`|p.2| + 1 = 1`, `+ 2 = 3 ≤ 5`)
        have h1 := N2_mul_le' (ha.pdw p.1).continuous (hf.pdw (p.2 ++ [b])).continuous
          (fun z => sobolev_Hs hf (s := 5) (w := p.2 ++ [b]) (by simp; omega) z)
        have h2 := N2_pdw_le_Hs (s := s) (w := p.1) (by omega) a
        calc N2 (fun z => pdw p.1 a z * pdw (p.2 ++ [b]) f z)
            ≤ N2 (pdw p.1 a) * (sobC * Hs 5 f) := h1
          _ ≤ Hs s a * (sobC * Hs 5 f) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg hC (Hs_nonneg _ _))
          _ = sobC * (Hs 5 f * Hs s a) := by ring
          _ ≤ sobC * (Hs 5 a * Hs s f + Hs 5 f * Hs s a + Hs (s - 1) f * Hs (s - 1) a) :=
              mul_le_mul_of_nonneg_left (by linarith) hC
      · -- Intermediate (`4 ≤ |p.1| ≤ s - 1`): BOTH factors controlled by `Hs (s - 1)`!
        have h1 := N2_mul_le' (ha.pdw p.1).continuous (hf.pdw (p.2 ++ [b])).continuous
          (fun z => sobolev_Hs hf (s := s - 1) (w := p.2 ++ [b]) (by simp; omega) z)
        have h2 := N2_pdw_le_Hs (s := s - 1) (w := p.1) (by omega) a
        calc N2 (fun z => pdw p.1 a z * pdw (p.2 ++ [b]) f z)
            ≤ N2 (pdw p.1 a) * (sobC * Hs (s - 1) f) := h1
          _ ≤ Hs (s - 1) a * (sobC * Hs (s - 1) f) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg hC (Hs_nonneg _ _))
          _ = sobC * (Hs (s - 1) f * Hs (s - 1) a) := by ring
          _ ≤ sobC * (Hs 5 a * Hs s f + Hs 5 f * Hs s a + Hs (s - 1) f * Hs (s - 1) a) :=
              mul_le_mul_of_nonneg_left (by linarith) hC
  have hRbound : ∀ (b : Bool) (a : ℝ × ℝ → ℝ), SP a →
      N2 (R b a) ≤ K0 s * (Hs 5 a * Hs s f + Hs 5 f * Hs s a + Hs (s - 1) f * Hs (s - 1) a) := by
    intro b a ha
    set X := sobC * (Hs 5 a * Hs s f + Hs 5 f * Hs s a + Hs (s - 1) f * Hs (s - 1) a)
    have hX0 : 0 ≤ X := mul_nonneg sobC_nonneg (by
      have := Hs_nonneg 5 a; have := Hs_nonneg s f; have := Hs_nonneg 5 f
      have := Hs_nonneg s a; have := Hs_nonneg (s - 1) f; have := Hs_nonneg (s - 1) a
      positivity)
    have h1 := N2_listSum_le (nsplits w) (F := fun p z => pdw p.1 a z * pdw p.2 (pd b f) z)
      (fun p _ => ((ha.pdw p.1).mul ((hf.pd b).pdw p.2)).continuous)
    have h2 : ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b f) z)).sum ≤
        (nsplits w).length * X := by
      have := List.sum_le_length_nsmul
        ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b f) z)) X
        (by
          intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact hterm b a ha p hp)
      simpa [nsmul_eq_mul] using this
    have hlen : (nsplits w).length ≤ 2 ^ s :=
      (length_nsplits_le w).trans (Nat.pow_le_pow_right (by norm_num) hw)
    have h3 : (2 : ℝ) ^ (nsplits w).length ≤ 2 ^ (2 ^ s) := pow_le_pow_right₀ (by norm_num) hlen
    have h4 : ((nsplits w).length : ℝ) ≤ 2 ^ s := by exact_mod_cast hlen
    calc N2 (R b a)
        ≤ 2 ^ (nsplits w).length *
            ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b f) z)).sum := h1
      _ ≤ 2 ^ (nsplits w).length * ((nsplits w).length * X) := by gcongr
      _ ≤ 2 ^ (2 ^ s) * (2 ^ s * X) := by gcongr
      _ = K0 s * (Hs 5 a * Hs s f + Hs 5 f * Hs s a + Hs (s - 1) f * Hs (s - 1) a) := by
          simp only [X, K0]; ring
  have hsqrt_add3 : ∀ {x y z : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ z → √(x + y + z) ≤ √x + √y + √z := by
    intro x y z hx hy hz
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 := Real.sq_sqrt hx
    have h2 := Real.sq_sqrt hy
    have h3 := Real.sq_sqrt hz
    have hnn : 0 ≤ √x * √y + √x * √z + √y * √z := by positivity
    nlinarith
  have hcross : ∀ (b : Bool) (a : ℝ × ℝ → ℝ), SP a →
      |∫ z in Q, G z * R b a z| ≤
        √(K0 s) * (√(Hs 5 a) * Hs s f + √(Hs 5 f) * √(Hs s a) * √(Hs s f) +
          √(Hs (s - 1) f) * √(Hs (s - 1) a) * √(Hs s f)) := by
    intro b a ha
    have h1 := abs_integral_mul_le hG.continuous (hRsp b a ha).continuous
    have h2 : √(N2 G) ≤ √(Hs s f) := Real.sqrt_le_sqrt (N2_pdw_le_Hs hw f)
    have h3 : √(N2 (R b a)) ≤
        √(K0 s) * (√(Hs 5 a * Hs s f) + √(Hs 5 f * Hs s a) +
          √(Hs (s - 1) f * Hs (s - 1) a)) := by
      calc √(N2 (R b a))
          ≤ √(K0 s * (Hs 5 a * Hs s f + Hs 5 f * Hs s a + Hs (s - 1) f * Hs (s - 1) a)) :=
            Real.sqrt_le_sqrt (hRbound b a ha)
        _ = √(K0 s) * √(Hs 5 a * Hs s f + Hs 5 f * Hs s a + Hs (s - 1) f * Hs (s - 1) a) :=
            Real.sqrt_mul (K0_nonneg s) _
        _ ≤ √(K0 s) * (√(Hs 5 a * Hs s f) + √(Hs 5 f * Hs s a) +
              √(Hs (s - 1) f * Hs (s - 1) a)) :=
            mul_le_mul_of_nonneg_left
              (hsqrt_add3 (mul_nonneg (Hs_nonneg _ _) (Hs_nonneg _ _))
                (mul_nonneg (Hs_nonneg _ _) (Hs_nonneg _ _))
                (mul_nonneg (Hs_nonneg _ _) (Hs_nonneg _ _)))
              (Real.sqrt_nonneg _)
    have h4 : √(Hs s f) * (√(K0 s) * (√(Hs 5 a * Hs s f) + √(Hs 5 f * Hs s a) +
          √(Hs (s - 1) f * Hs (s - 1) a))) =
        √(K0 s) * (√(Hs 5 a) * Hs s f + √(Hs 5 f) * √(Hs s a) * √(Hs s f) +
          √(Hs (s - 1) f) * √(Hs (s - 1) a) * √(Hs s f)) := by
      rw [Real.sqrt_mul (Hs_nonneg 5 a), Real.sqrt_mul (Hs_nonneg 5 f),
        Real.sqrt_mul (Hs_nonneg (s - 1) f)]
      have hsq := Real.mul_self_sqrt (Hs_nonneg s f)
      linear_combination (√(K0 s) * √(Hs 5 a)) * hsq
    calc |∫ z in Q, G z * R b a z|
        ≤ √(N2 G) * √(N2 (R b a)) := h1
      _ ≤ √(Hs s f) * (√(K0 s) * (√(Hs 5 a * Hs s f) + √(Hs 5 f * Hs s a) +
            √(Hs (s - 1) f * Hs (s - 1) a))) := by gcongr
      _ = _ := h4
  rw [pdw_add (ha₁.mul (hf.pd true)) (ha₂.mul (hf.pd false)), e true a₁ ha₁, e false a₂ ha₂]
  have c1 := ha₁.continuous
  have c2 := ha₂.continuous
  have c3 := hG.continuous
  have c4 := (hG.pd true).continuous
  have c5 := (hG.pd false).continuous
  have c6 := (hRsp true a₁ ha₁).continuous
  have c7 := (hRsp false a₂ ha₂).continuous
  have e3 : ∀ z, G z * (a₁ z * pd true G z + R true a₁ z + (a₂ z * pd false G z + R false a₂ z)) =
      G z * (a₁ z * pd true G z + a₂ z * pd false G z) + G z * R true a₁ z +
        G z * R false a₂ z := fun z => by ring
  simp_rw [e3]
  rw [integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
    integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
    integral_mul_adv_eq_zero ha₁ ha₂ hdiv hG, zero_add]
  calc |(∫ z in Q, G z * R true a₁ z) + ∫ z in Q, G z * R false a₂ z|
      ≤ |∫ z in Q, G z * R true a₁ z| + |∫ z in Q, G z * R false a₂ z| := abs_add_le _ _
    _ ≤ √(K0 s) * (√(Hs 5 a₁) * Hs s f + √(Hs 5 f) * √(Hs s a₁) * √(Hs s f) +
          √(Hs (s - 1) f) * √(Hs (s - 1) a₁) * √(Hs s f)) +
        √(K0 s) * (√(Hs 5 a₂) * Hs s f + √(Hs 5 f) * √(Hs s a₂) * √(Hs s f) +
          √(Hs (s - 1) f) * √(Hs (s - 1) a₂) * √(Hs s f)) :=
        add_le_add (hcross true a₁ ha₁) (hcross false a₂ ha₂)
    _ = _ := by ring

/-! ### Part 3: Linear-Transport Picard Sequence & Energy Derivatives -/

/-- One smooth periodic iterate `(θ, u)` on `[0, T]` with `u(t) = 𝒰 θ(t)` and `θ(0) = θ₀`. -/
structure PicardState (θ₀ : ℝ × ℝ → ℝ) (T : ℝ) where
  θ : ℝ → ℝ × ℝ → ℝ
  u : ℝ → ℝ × ℝ → ℝ × ℝ
  θ_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ p.1 p.2) (Icc 0 T ×ˢ univ)
  θ_per : ∀ t ∈ Icc 0 T, Periodic2 (θ t)
  θ_init : θ 0 = θ₀
  u_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ)
  u_vel : ∀ t ∈ Icc 0 T, IsSQGVelocity (θ t) (u t)

namespace PicardState

lemma sp {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} (st : PicardState θ₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    SP (st.θ t) := by
  refine ⟨?_, st.θ_per t ht⟩
  exact contDiffOn_univ.mp (st.θ_sm.comp (contDiff_prodMk_right t).contDiffOn
    (fun _ _ => ⟨ht, mem_univ _⟩))

lemma fam {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} (st : PicardState θ₀ T) :
    Fam (Icc 0 T) (fun p => st.θ p.1 p.2) :=
  ⟨st.θ_sm, st.θ_per⟩

lemma velOf {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} (st : PicardState θ₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    VelOf (st.θ t) (fun z => (st.u t z).1) (fun z => (st.u t z).2) :=
  (st.u_vel t ht).velOf (st.sp ht)

lemma u_per {θ₀ : ℝ × ℝ → ℝ} {T : ℝ} (st : PicardState θ₀ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Periodic2 (st.u t) :=
  (st.u_vel t ht).2.1

end PicardState

/-- Construct the initial constant-in-time Picard state `θ⁽⁰⁾(t, x) = θ₀(x)`. -/
def picardInit {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : SP θ₀) {T : ℝ} : PicardState θ₀ T :=
  let hsm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => θ₀ p.2) (Icc 0 T ×ˢ univ) :=
    (hθ₀.smooth.comp contDiff_snd).contDiffOn
  let hper : ∀ t ∈ Icc 0 T, Periodic2 (fun x => θ₀ x) := fun _ _ => hθ₀.per
  let hu := exists_velocity_family hsm hper
  { θ := fun _ => θ₀
    u := hu.choose
    θ_sm := hsm
    θ_per := hper
    θ_init := rfl
    u_sm := hu.choose_spec.1
    u_vel := hu.choose_spec.2 }

/-- One Picard step: transport `θ₀` by `prev.u` using `exists_transported`, then compute its
velocity via `exists_velocity_family`. -/
def picardStep {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : SP θ₀) {T : ℝ} (hT : 0 ≤ T)
    (prev : PicardState θ₀ T) :
    { next : PicardState θ₀ T // IsTransported T prev.u θ₀ next.θ } :=
  let htr := exists_transported hT prev.u_sm (fun _ ht => prev.u_per ht) hθ₀.smooth hθ₀.per
  let f := htr.choose
  let hf : IsTransported T prev.u θ₀ f := htr.choose_spec
  let hu := exists_velocity_family hf.smooth hf.periodic
  ⟨{ θ := f
     u := hu.choose
     θ_sm := hf.smooth
     θ_per := hf.periodic
     θ_init := hf.init
     u_sm := hu.choose_spec.1
     u_vel := hu.choose_spec.2 }, hf⟩

/-- The full Picard iteration sequence `(θ⁽ⁿ⁾, u⁽ⁿ⁾)` on `[0, T]`. -/
def picardSeq {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : SP θ₀) {T : ℝ} (hT : 0 ≤ T) :
    ℕ → PicardState θ₀ T
  | 0 => picardInit hθ₀
  | n + 1 => (picardStep hθ₀ hT (picardSeq hθ₀ hT n)).1

lemma picardSeq_transported {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : SP θ₀) {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    IsTransported T (picardSeq hθ₀ hT n).u θ₀ (picardSeq hθ₀ hT (n + 1)).θ :=
  (picardStep hθ₀ hT (picardSeq hθ₀ hT n)).2

lemma picardSeq_zero_θ {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : SP θ₀) {T : ℝ} (hT : 0 ≤ T) (_t : ℝ) :
    (picardSeq hθ₀ hT 0).θ _t = θ₀ := rfl

/-- Time derivative of `Hs s` along a transported scalar `IsTransported T u θ₀ f`. -/
lemma hasDerivAt_Hs_transported {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {θ₀ : ℝ × ℝ → ℝ}
    {f : ℝ → ℝ × ℝ → ℝ} (hf : IsTransported T u θ₀ f) (s : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun τ => Hs s (f τ))
      (2 * ∑ w ∈ words s, ∫ z in Q, pdw w (f t) z *
        pdw w (fun z => -((u t z).1 * pd true (f t) z + (u t z).2 * pd false (f t) z)) z) t := by
  have hfo : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Ioo 0 T ×ˢ univ) :=
    hf.smooth.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hDt : (fun x => Dt (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (t, x)) =
      fun z => -((u t z).1 * pd true (f t) z + (u t z).2 * pd false (f t) z) := by
    funext x
    have h1 := (hasDerivAt_time isOpen_Ioo hfo ht x).deriv
    have h2 := hf.eqn t ht x
    change deriv (fun s => f s x) t = Dt (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (t, x) at h1
    rw [h1, clm_apply_eq] at h2
    unfold pd; simp only [dir_true, dir_false]; linarith
  have hder := hasDerivAt_Hs_slice isOpen_Ioo (convex_Ioo 0 T) hfo s ht
  rw [hDt] at hder
  exact hder

/-! ### Part 4: Quantitative `H^5` Existence Time & Uniform `H^s` Bounds -/

/-- Universal `H^5` commutator constant governing the local existence time. -/
def C5 : ℝ := 4 * ((words 5).card : ℝ) * √(K0 5) + 1

lemma C5_pos : 0 < C5 := by
  unfold C5; have := K0_nonneg 5; positivity

/-- Quantitative local existence time `T(M) = (4 C₅ √(4(M + 1)))⁻¹`, monotone decreasing in `M`. -/
def existTime (M : ℝ) : ℝ := (4 * C5 * √(4 * (max M 0 + 1)))⁻¹

lemma existTime_pos (M : ℝ) : 0 < existTime M := by
  unfold existTime
  have hC := C5_pos
  have h1 : 0 < 4 * (max M 0 + 1) := by linarith [le_max_right M 0]
  positivity

lemma existTime_anti {M₁ M₂ : ℝ} (h : M₁ ≤ M₂) : existTime M₂ ≤ existTime M₁ := by
  unfold existTime
  have hC := C5_pos
  have h1 : 0 < 4 * (max M₁ 0 + 1) := by linarith [le_max_right M₁ 0]
  have h2 : 4 * (max M₁ 0 + 1) ≤ 4 * (max M₂ 0 + 1) := by gcongr
  exact inv_anti₀ (by positivity) (by gcongr)

/-- **Uniform `H^5` bound** for all Picard iterates on `[0, T]` whenever `0 < T ≤ existTime (Hs 5 θ₀)`. -/
theorem picardSeq_Hs5_bound {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : SP θ₀) {T : ℝ}
    (hT : 0 < T) (hTle : T ≤ existTime (Hs 5 θ₀)) :
    ∀ n : ℕ, ∀ t ∈ Icc 0 T, Hs 5 ((picardSeq hθ₀ hT.le n).θ t) ≤ 4 * (Hs 5 θ₀ + 1) := by
  obtain ⟨M5, hM5⟩ : ∃ M5 : ℝ, M5 = Hs 5 θ₀ := ⟨_, rfl⟩
  have hM5_nn : 0 ≤ M5 := hM5 ▸ Hs_nonneg 5 θ₀
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 4 * (M5 + 1) := ⟨_, rfl⟩
  have hRpos : 0 < R := by linarith
  have hM_eq : max M5 0 = M5 := max_eq_left hM5_nn
  obtain ⟨c5, hc5_eq⟩ : ∃ c5 : ℝ, c5 = C5 := ⟨_, rfl⟩
  have hc5_pos : 0 < c5 := hc5_eq ▸ C5_pos
  have hAT : c5 * √R * T ≤ 1 / 4 := by
    have h1 : T ≤ (4 * c5 * √R)⁻¹ := by
      rw [← hM5] at hTle
      unfold existTime at hTle
      rwa [hM_eq, ← hRdef, ← hc5_eq] at hTle
    have hpos : 0 < 4 * c5 * √R := mul_pos (mul_pos (by norm_num) hc5_pos) (Real.sqrt_pos.mpr hRpos)
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at h2
    linarith
  have hexp_le2 : exp (c5 * √R * T) ≤ 2 := by
    have h1 : exp (c5 * √R * T) ≤ exp (1 / 2) := exp_le_exp.mpr (by linarith)
    have h2 : exp (1 / 2) ≤ 2 := by
      have hsq : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_natCast_mul]; norm_num
      have hlt : exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
        rw [hsq]; linarith [Real.exp_one_lt_d9]
      nlinarith [exp_pos (1 / 2)]
    exact h1.trans h2
  rw [← hM5, ← hRdef]
  intro n
  induction n with
  | zero =>
    intro t _
    rw [picardSeq_zero_θ, ← hM5]
    linarith
  | succ n ih =>
    set cur := picardSeq hθ₀ hT.le n
    set nxt := picardSeq hθ₀ hT.le (n + 1)
    have htr : IsTransported T cur.u θ₀ nxt.θ := picardSeq_transported hθ₀ hT.le n
    have hA : 0 < c5 * √R := mul_pos hc5_pos (Real.sqrt_pos.mpr hRpos)
    have hc : ContinuousOn (fun t => Hs 5 (nxt.θ t)) (Icc 0 T) :=
      nxt.fam.continuousOn_Hs (uniqueDiffOn_Icc hT) 5
    have hbound : ∀ t ∈ Ioo 0 T,
        2 * ∑ w ∈ words 5, ∫ z in Q, pdw w (nxt.θ t) z *
          pdw w (fun z => -((cur.u t z).1 * pd true (nxt.θ t) z +
            (cur.u t z).2 * pd false (nxt.θ t) z)) z ≤
        c5 * √R * Hs 5 (nxt.θ t) := by
      intro t ht
      have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
      have hvn := cur.velOf htI
      have hfn := nxt.sp htI
      have hterm : ∀ w ∈ words 5,
          ∫ z in Q, pdw w (nxt.θ t) z *
            pdw w (fun z => -((cur.u t z).1 * pd true (nxt.θ t) z +
              (cur.u t z).2 * pd false (nxt.θ t) z)) z ≤
          2 * √(K0 5) * √R * Hs 5 (nxt.θ t) := by
        intro w hw
        have hneg : pdw w (fun z => -((cur.u t z).1 * pd true (nxt.θ t) z +
              (cur.u t z).2 * pd false (nxt.θ t) z)) =
            fun z => -pdw w (fun z => (cur.u t z).1 * pd true (nxt.θ t) z +
              (cur.u t z).2 * pd false (nxt.θ t) z) z :=
          pdw_neg ((hvn.sp1.mul (hfn.pd true)).add (hvn.sp2.mul (hfn.pd false))) w
        rw [hneg]
        simp_rw [mul_neg]
        rw [integral_neg]
        have habs := abs_integral_pdw_adv_le hvn.sp1 hvn.sp2 hvn.div hfn (s := 5) (by omega)
          (mem_words.mp hw)
        have h1 : √(Hs 5 (fun z => (cur.u t z).1)) ≤ √R :=
          Real.sqrt_le_sqrt ((hvn.Hs_le1 5).trans (ih t htI))
        have h2 : √(Hs 5 (fun z => (cur.u t z).2)) ≤ √R :=
          Real.sqrt_le_sqrt ((hvn.Hs_le2 5).trans (ih t htI))
        have h3 : √(K0 5) * (√(Hs 5 (fun z => (cur.u t z).1)) +
              √(Hs 5 (fun z => (cur.u t z).2))) * Hs 5 (nxt.θ t) ≤
            2 * √(K0 5) * √R * Hs 5 (nxt.θ t) := by
          have hsum : √(Hs 5 (fun z => (cur.u t z).1)) + √(Hs 5 (fun z => (cur.u t z).2)) ≤
              2 * √R := by linarith
          calc √(K0 5) * (√(Hs 5 (fun z => (cur.u t z).1)) +
                  √(Hs 5 (fun z => (cur.u t z).2))) * Hs 5 (nxt.θ t)
              ≤ √(K0 5) * (2 * √R) * Hs 5 (nxt.θ t) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)) (Hs_nonneg _ _)
            _ = 2 * √(K0 5) * √R * Hs 5 (nxt.θ t) := by ring
        exact (neg_le_abs _).trans (habs.trans h3)
      have hc5_ge : 4 * ((words 5).card : ℝ) * √(K0 5) ≤ c5 := by
        rw [hc5_eq]; unfold C5; linarith
      calc 2 * ∑ w ∈ words 5, ∫ z in Q, pdw w (nxt.θ t) z *
              pdw w (fun z => -((cur.u t z).1 * pd true (nxt.θ t) z +
                (cur.u t z).2 * pd false (nxt.θ t) z)) z
          ≤ 2 * ∑ _w ∈ words 5, (2 * √(K0 5) * √R * Hs 5 (nxt.θ t)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
        _ = (4 * ((words 5).card : ℝ) * √(K0 5)) * (√R * Hs 5 (nxt.θ t)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ c5 * (√R * Hs 5 (nxt.θ t)) :=
            mul_le_mul_of_nonneg_right hc5_ge (mul_nonneg (Real.sqrt_nonneg _) (Hs_nonneg _ _))
        _ = c5 * √R * Hs 5 (nxt.θ t) := by ring
    have hgron := gronwall_linear hT hA hc (fun t ht => hasDerivAt_Hs_transported htr 5 ht) hbound
    intro t ht
    calc Hs 5 (nxt.θ t)
        ≤ Hs 5 (nxt.θ 0) * exp (c5 * √R * t) := hgron t ht
      _ = M5 * exp (c5 * √R * t) := by rw [nxt.θ_init, hM5]
      _ ≤ M5 * exp (c5 * √R * T) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hA.le))
            hM5_nn
      _ ≤ M5 * 2 := mul_le_mul_of_nonneg_left hexp_le2 hM5_nn
      _ ≤ R := by linarith

/-- **Uniform `H^s` bounds for ALL `s : ℕ`** on the same fixed `[0, T]` (`0 < T ≤ existTime (Hs 5 θ₀)`),
proved by induction on `s ≥ 6` via the tame commutator estimate and weighted exponential norm. -/
theorem picardSeq_Hs_bound {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : SP θ₀) {T : ℝ}
    (hT : 0 < T) (hTle : T ≤ existTime (Hs 5 θ₀)) :
    ∀ s : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      Hs s ((picardSeq hθ₀ hT.le n).θ t) ≤ M := by
  have hH5_raw := picardSeq_Hs5_bound hθ₀ hT hTle
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 4 * (Hs 5 θ₀ + 1) := ⟨_, rfl⟩
  have hH5 : ∀ n : ℕ, ∀ t ∈ Icc 0 T, Hs 5 ((picardSeq hθ₀ hT.le n).θ t) ≤ R := by
    rw [hRdef]; exact hH5_raw
  have hRnn : 0 ≤ R := by rw [hRdef]; linarith [Hs_nonneg 5 θ₀]
  intro s
  induction s with
  | zero =>
    exact ⟨R, hRnn, fun n t ht => (Hs_mono (by omega : 0 ≤ 5) _).trans (hH5 n t ht)⟩
  | succ s ih =>
    by_cases hs5 : s + 1 ≤ 5
    · exact ⟨R, hRnn, fun n t ht => (Hs_mono hs5 _).trans (hH5 n t ht)⟩
    · have hs6 : 6 ≤ s + 1 := by omega
      obtain ⟨M_prev, hMp_nn, hMp⟩ := ih
      -- Linear-in-top-order ODE constants `A > 0` and `B ≥ 0`
      obtain ⟨K_s, hKsdef⟩ : ∃ K_s : ℝ, K_s = 2 * ((words (s + 1)).card : ℝ) * √(K0 (s + 1)) := ⟨_, rfl⟩
      have hKs_nn : 0 ≤ K_s := by rw [hKsdef]; have := K0_nonneg (s + 1); positivity
      obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = K_s * (3 * √R + 1) + 1 := ⟨_, rfl⟩
      have hA_pos : 0 < A := by rw [hAdef]; positivity
      obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = K_s * (M_prev ^ 2) := ⟨_, rfl⟩
      have hB_nn : 0 ≤ B := by rw [hBdef]; positivity
      obtain ⟨M₀, hM0def⟩ : ∃ M₀ : ℝ, M₀ = 2 * (Hs (s + 1) θ₀ + B / A + 1) := ⟨_, rfl⟩
      have hM0_pos : 0 < M₀ := by
        have h1 := Hs_nonneg (s + 1) θ₀
        have h2 : 0 ≤ B / A := div_nonneg hB_nn hA_pos.le
        linarith only [hM0def, h1, h2]
      -- Induction on `n`: `Hs (s + 1) (θ_n t) ≤ M₀ * exp (3 * A * t)` on `[0, T]`
      have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
          Hs (s + 1) ((picardSeq hθ₀ hT.le n).θ t) ≤ M₀ * exp (3 * A * t) := by
        intro n
        induction n with
        | zero =>
          intro t ht
          rw [picardSeq_zero_θ]
          have h1 : Hs (s + 1) θ₀ ≤ M₀ := by
            have h2 : 0 ≤ B / A := div_nonneg hB_nn hA_pos.le
            have h3 := Hs_nonneg (s + 1) θ₀
            linarith only [hM0def, h2, h3]
          calc Hs (s + 1) θ₀ ≤ M₀ := h1
            _ = M₀ * 1 := (mul_one _).symm
            _ ≤ M₀ * exp (3 * A * t) :=
                mul_le_mul_of_nonneg_left (one_le_exp (by nlinarith only [ht.1, hA_pos])) hM0_pos.le
        | succ n ihn =>
          set cur := picardSeq hθ₀ hT.le n
          set nxt := picardSeq hθ₀ hT.le (n + 1)
          have htr : IsTransported T cur.u θ₀ nxt.θ := picardSeq_transported hθ₀ hT.le n
          have hc : ContinuousOn (fun t => Hs (s + 1) (nxt.θ t)) (Icc 0 T) :=
            nxt.fam.continuousOn_Hs (uniqueDiffOn_Icc hT) (s + 1)
          have hbound : ∀ t ∈ Ioo 0 T,
              2 * ∑ w ∈ words (s + 1), ∫ z in Q, pdw w (nxt.θ t) z *
                pdw w (fun z => -((cur.u t z).1 * pd true (nxt.θ t) z +
                  (cur.u t z).2 * pd false (nxt.θ t) z)) z ≤
              A * Hs (s + 1) (nxt.θ t) + (A * M₀) * exp (3 * A * t) + B := by
            intro t ht
            have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
            have hvn := cur.velOf htI
            have hfn := nxt.sp htI
            have h5_cur : √(Hs 5 (cur.θ t)) ≤ √R := Real.sqrt_le_sqrt (hH5 n t htI)
            have h5_nxt : √(Hs 5 (nxt.θ t)) ≤ √R := Real.sqrt_le_sqrt (hH5 (n + 1) t htI)
            have hp_cur : √(Hs s (cur.θ t)) ≤ √M_prev := Real.sqrt_le_sqrt (hMp n t htI)
            have hp_nxt : √(Hs s (nxt.θ t)) ≤ √M_prev := Real.sqrt_le_sqrt (hMp (n + 1) t htI)
            have hu5_1 : √(Hs 5 (fun z => (cur.u t z).1)) ≤ √R :=
              (Real.sqrt_le_sqrt (hvn.Hs_le1 5)).trans h5_cur
            have hu5_2 : √(Hs 5 (fun z => (cur.u t z).2)) ≤ √R :=
              (Real.sqrt_le_sqrt (hvn.Hs_le2 5)).trans h5_cur
            have hus_1 : √(Hs (s + 1) (fun z => (cur.u t z).1)) ≤ √(Hs (s + 1) (cur.θ t)) :=
              Real.sqrt_le_sqrt (hvn.Hs_le1 (s + 1))
            have hus_2 : √(Hs (s + 1) (fun z => (cur.u t z).2)) ≤ √(Hs (s + 1) (cur.θ t)) :=
              Real.sqrt_le_sqrt (hvn.Hs_le2 (s + 1))
            have hup_1 : √(Hs s (fun z => (cur.u t z).1)) ≤ √M_prev :=
              (Real.sqrt_le_sqrt (hvn.Hs_le1 s)).trans hp_cur
            have hup_2 : √(Hs s (fun z => (cur.u t z).2)) ≤ √M_prev :=
              (Real.sqrt_le_sqrt (hvn.Hs_le2 s)).trans hp_cur
            have hterm : ∀ w ∈ words (s + 1),
                ∫ z in Q, pdw w (nxt.θ t) z *
                  pdw w (fun z => -((cur.u t z).1 * pd true (nxt.θ t) z +
                    (cur.u t z).2 * pd false (nxt.θ t) z)) z ≤
                √(K0 (s + 1)) * ((3 * √R + 1) * Hs (s + 1) (nxt.θ t) +
                  √R * Hs (s + 1) (cur.θ t) + M_prev ^ 2) := by
              intro w hw
              have hneg : pdw w (fun z => -((cur.u t z).1 * pd true (nxt.θ t) z +
                    (cur.u t z).2 * pd false (nxt.θ t) z)) =
                  fun z => -pdw w (fun z => (cur.u t z).1 * pd true (nxt.θ t) z +
                    (cur.u t z).2 * pd false (nxt.θ t) z) z :=
                pdw_neg ((hvn.sp1.mul (hfn.pd true)).add (hvn.sp2.mul (hfn.pd false))) w
              rw [hneg]; simp_rw [mul_neg]; rw [integral_neg]
              have habs := abs_integral_pdw_adv_tame hvn.sp1 hvn.sp2 hvn.div hfn hs6
                (mem_words.mp hw)
              simp only [Nat.add_sub_cancel] at habs
              set En := Hs (s + 1) (cur.θ t)
              set Em := Hs (s + 1) (nxt.θ t)
              have hEn : 0 ≤ En := Hs_nonneg _ _
              have hEm : 0 ≤ Em := Hs_nonneg _ _
              have ham1 : 2 * √En * √Em ≤ En + Em := by
                have hsq := sq_nonneg (√En - √Em)
                rw [sub_sq, Real.sq_sqrt hEn, Real.sq_sqrt hEm] at hsq
                linarith only [hsq]
              have ham2 : 2 * M_prev * √Em ≤ M_prev ^ 2 + Em := by
                have hsq := sq_nonneg (M_prev - √Em)
                rw [sub_sq, Real.sq_sqrt hEm] at hsq
                linarith only [hsq]
              have hsqM : √M_prev * √M_prev = M_prev := Real.mul_self_sqrt hMp_nn
              have hsub1 : (√(Hs 5 (fun z => (cur.u t z).1)) +
                    √(Hs 5 (fun z => (cur.u t z).2))) * Em ≤ 2 * √R * Em :=
                mul_le_mul_of_nonneg_right (by linarith only [hu5_1, hu5_2]) hEm
              have hsub2 : √(Hs 5 (nxt.θ t)) *
                    (√(Hs (s + 1) (fun z => (cur.u t z).1)) +
                      √(Hs (s + 1) (fun z => (cur.u t z).2))) * √Em ≤
                  √R * (En + Em) := by
                have h1' : √(Hs (s + 1) (fun z => (cur.u t z).1)) +
                    √(Hs (s + 1) (fun z => (cur.u t z).2)) ≤ 2 * √En := by linarith only [hus_1, hus_2]
                have hnn1 : 0 ≤ √(Hs (s + 1) (fun z => (cur.u t z).1)) +
                    √(Hs (s + 1) (fun z => (cur.u t z).2)) :=
                  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                have h2' : √(Hs 5 (nxt.θ t)) *
                    (√(Hs (s + 1) (fun z => (cur.u t z).1)) +
                      √(Hs (s + 1) (fun z => (cur.u t z).2))) ≤ √R * (2 * √En) :=
                  mul_le_mul h5_nxt h1' hnn1 (Real.sqrt_nonneg _)
                have h3' := mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg Em)
                have h4' := mul_le_mul_of_nonneg_left ham1 (Real.sqrt_nonneg R)
                linarith only [h3', h4']
              have hsub3 : √(Hs s (nxt.θ t)) *
                    (√(Hs s (fun z => (cur.u t z).1)) +
                      √(Hs s (fun z => (cur.u t z).2))) * √Em ≤
                  M_prev ^ 2 + Em := by
                have h1' : √(Hs s (fun z => (cur.u t z).1)) +
                    √(Hs s (fun z => (cur.u t z).2)) ≤ 2 * √M_prev := by linarith only [hup_1, hup_2]
                have hnn1 : 0 ≤ √(Hs s (fun z => (cur.u t z).1)) +
                    √(Hs s (fun z => (cur.u t z).2)) :=
                  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
                have h2' : √(Hs s (nxt.θ t)) *
                    (√(Hs s (fun z => (cur.u t z).1)) +
                      √(Hs s (fun z => (cur.u t z).2))) ≤ 2 * M_prev := by
                  have := mul_le_mul hp_nxt h1' hnn1 (Real.sqrt_nonneg _)
                  linarith only [this, hsqM]
                have h3' := mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg Em)
                linarith only [h3', ham2]
              have hKnn := Real.sqrt_nonneg (K0 (s + 1))
              exact (neg_le_abs _).trans (habs.trans (mul_le_mul_of_nonneg_left
                (by linarith only [hsub1, hsub2, hsub3]) hKnn))
            have hEn_bd : Hs (s + 1) (cur.θ t) ≤ M₀ * exp (3 * A * t) := ihn t htI
            calc 2 * ∑ w ∈ words (s + 1), ∫ z in Q, pdw w (nxt.θ t) z *
                    pdw w (fun z => -((cur.u t z).1 * pd true (nxt.θ t) z +
                      (cur.u t z).2 * pd false (nxt.θ t) z)) z
                ≤ 2 * ∑ _w ∈ words (s + 1),
                    (√(K0 (s + 1)) * ((3 * √R + 1) * Hs (s + 1) (nxt.θ t) +
                      √R * Hs (s + 1) (cur.θ t) + M_prev ^ 2)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
              _ = K_s * (3 * √R + 1) * Hs (s + 1) (nxt.θ t) +
                    K_s * √R * Hs (s + 1) (cur.θ t) + B := by
                  rw [Finset.sum_const, nsmul_eq_mul, hBdef, hKsdef]; ring
              _ ≤ A * Hs (s + 1) (nxt.θ t) + (A * M₀) * exp (3 * A * t) + B := by
                  have hEm := Hs_nonneg (s + 1) (nxt.θ t)
                  have hEn := Hs_nonneg (s + 1) (cur.θ t)
                  have hKsR_le_A : K_s * √R ≤ A := by
                    have hsr := Real.sqrt_nonneg R
                    nlinarith only [hAdef, hKs_nn, hsr]
                  have hstep1 : K_s * (3 * √R + 1) * Hs (s + 1) (nxt.θ t) ≤
                      A * Hs (s + 1) (nxt.θ t) :=
                    mul_le_mul_of_nonneg_right (by linarith only [hAdef]) hEm
                  have hstep2 : K_s * √R * Hs (s + 1) (cur.θ t) ≤ A * (M₀ * exp (3 * A * t)) :=
                    calc K_s * √R * Hs (s + 1) (cur.θ t)
                        ≤ A * Hs (s + 1) (cur.θ t) := mul_le_mul_of_nonneg_right hKsR_le_A hEn
                      _ ≤ A * (M₀ * exp (3 * A * t)) := mul_le_mul_of_nonneg_left hEn_bd hA_pos.le
                  linarith only [hstep1, hstep2]
          have hgron := gronwall_linear_exp hT hA_pos hB_nn (mul_nonneg hA_pos.le hM0_pos.le)
            (by linarith only [hA_pos] : A < 3 * A) hc
            (fun t ht => hasDerivAt_Hs_transported htr (s + 1) ht) hbound
          intro t ht
          have h1 := hgron t ht
          rw [nxt.θ_init] at h1
          have hhalf : A * M₀ / (3 * A - A) = M₀ / 2 := by
            have hAne : A ≠ 0 := hA_pos.ne'
            field_simp; ring
          rw [hhalf] at h1
          have hexp_le : exp (A * t) ≤ exp (3 * A * t) :=
            exp_le_exp.mpr (by nlinarith only [ht.1, hA_pos])
          have hE0_le : Hs (s + 1) θ₀ + B / A ≤ M₀ / 2 := by linarith only [hM0def]
          calc Hs (s + 1) (nxt.θ t)
              ≤ (Hs (s + 1) θ₀ + B / A) * exp (A * t) + M₀ / 2 * exp (3 * A * t) := h1
            _ ≤ (M₀ / 2) * exp (3 * A * t) + (M₀ / 2) * exp (3 * A * t) := by
                have hnn : 0 ≤ Hs (s + 1) θ₀ + B / A :=
                  add_nonneg (Hs_nonneg _ _) (div_nonneg hB_nn hA_pos.le)
                have := mul_le_mul hE0_le hexp_le (exp_pos _).le (by linarith only [hM0_pos])
                linarith only [this]
            _ = M₀ * exp (3 * A * t) := by ring
      refine ⟨M₀ * exp (3 * A * T), mul_nonneg hM0_pos.le (exp_pos _).le, fun n t ht => ?_⟩
      exact (hiter n t ht).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [ht.2, hA_pos])) hM0_pos.le)

/-! ### Part 5: Geometric `L²` Contraction of the Picard Iterates -/

/-- **Geometric `L²` contraction** of the Picard sequence on `[0, T]` (`0 < T ≤ existTime (Hs 5 θ₀)`):
there exists `D₀ ≥ 0` such that `N2 (θ⁽ⁿ⁺¹⁾ t - θ⁽ⁿ⁾ t) ≤ D₀ * (1 / 3) ^ n` for all `n` and `t ∈ [0, T]`. -/
theorem picardSeq_L2_contraction {θ₀ : ℝ × ℝ → ℝ} (hθ₀ : SP θ₀) {T : ℝ}
    (hT : 0 < T) (hTle : T ≤ existTime (Hs 5 θ₀)) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      N2 (fun z => (picardSeq hθ₀ hT.le (n + 1)).θ t z - (picardSeq hθ₀ hT.le n).θ t z) ≤
        D₀ * (1 / 3 : ℝ) ^ n := by
  have hH5_raw := picardSeq_Hs5_bound hθ₀ hT hTle
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 4 * (Hs 5 θ₀ + 1) := ⟨_, rfl⟩
  have hH5 : ∀ n : ℕ, ∀ t ∈ Icc 0 T, Hs 5 ((picardSeq hθ₀ hT.le n).θ t) ≤ R := by
    rw [hRdef]; exact hH5_raw
  have hRnn : 0 ≤ R := by rw [hRdef]; linarith [Hs_nonneg 5 θ₀]
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 * √(sobC * R) + 1 := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hKdef]; positivity
  -- Initial step bound `D_init` on `N2 (θ⁽¹⁾ t - θ⁽⁰⁾ t)`
  have hD_init : ∀ t ∈ Icc 0 T,
      N2 (fun z => (picardSeq hθ₀ hT.le 1).θ t z - (picardSeq hθ₀ hT.le 0).θ t z) ≤
        4 * R * exp (4 * K * t) := by
    intro t ht
    have h1 := N2_add_le ((picardSeq hθ₀ hT.le 1).sp ht).continuous
      ((picardSeq hθ₀ hT.le 0).sp ht).neg.continuous
    have heq : (fun z => (picardSeq hθ₀ hT.le 1).θ t z - (picardSeq hθ₀ hT.le 0).θ t z) =
        (fun z => (picardSeq hθ₀ hT.le 1).θ t z + (-(picardSeq hθ₀ hT.le 0).θ t z)) := by
      funext z; ring
    rw [heq]
    have hneg_N2 : N2 (fun z => -(picardSeq hθ₀ hT.le 0).θ t z) =
        N2 ((picardSeq hθ₀ hT.le 0).θ t) := by
      unfold N2; simp
    have hb1 : N2 ((picardSeq hθ₀ hT.le 1).θ t) ≤ R :=
      (N2_le_Hs 5 _).trans (hH5 1 t ht)
    have hb0 : N2 ((picardSeq hθ₀ hT.le 0).θ t) ≤ R :=
      (N2_le_Hs 5 _).trans (hH5 0 t ht)
    have h4R : N2 (fun z => (picardSeq hθ₀ hT.le 1).θ t z +
        (-(picardSeq hθ₀ hT.le 0).θ t z)) ≤ 4 * R := by linarith
    calc _ ≤ 4 * R := h4R
      _ = 4 * R * 1 := (mul_one _).symm
      _ ≤ 4 * R * exp (4 * K * t) :=
          mul_le_mul_of_nonneg_left (one_le_exp (by nlinarith [ht.1, hKpos])) (by positivity)
  -- Inductive weighted exponential contraction: `N2 (θ_{n+1} - θ_n) ≤ 4R * (1/3)^n * e^{4Kt}`
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      N2 (fun z => (picardSeq hθ₀ hT.le (n + 1)).θ t z - (picardSeq hθ₀ hT.le n).θ t z) ≤
        4 * R * (1 / 3 : ℝ) ^ n * exp (4 * K * t) := by
    intro n
    induction n with
    | zero =>
      simpa using hD_init
    | succ n ih =>
      set s0 := picardSeq hθ₀ hT.le n
      set s1 := picardSeq hθ₀ hT.le (n + 1)
      set s2 := picardSeq hθ₀ hT.le (n + 2)
      have htr1 : IsTransported T s0.u θ₀ s1.θ := picardSeq_transported hθ₀ hT.le n
      have htr2 : IsTransported T s1.u θ₀ s2.θ := picardSeq_transported hθ₀ hT.le (n + 1)
      let diff : ℝ × (ℝ × ℝ) → ℝ := fun p => s2.θ p.1 p.2 - s1.θ p.1 p.2
      have hdiff_fam : Fam (Icc 0 T) diff := s2.fam.sub s1.fam
      have hdiff_open : ContDiffOn ℝ ∞ diff (Ioo 0 T ×ˢ univ) :=
        hdiff_fam.1.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
      have hc : ContinuousOn (fun t => N2 (fun z => diff (t, z))) (Icc 0 T) := by
        simpa only [pdw_nil] using hdiff_fam.continuousOn_N2 (uniqueDiffOn_Icc hT) []
      have hder : ∀ t ∈ Ioo 0 T, HasDerivAt (fun τ => N2 (fun z => diff (τ, z)))
          (2 * ∫ z in Q, diff (t, z) *
            (-((s1.u t z).1 * pd true (fun y => diff (t, y)) z +
                (s1.u t z).2 * pd false (fun y => diff (t, y)) z) -
              (((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
                ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z))) t := by
        intro t ht
        have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
        have h1o := s1.θ_sm.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
        have h2o := s2.θ_sm.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
        have hDt : (fun x => Dt diff (t, x)) = fun z =>
            -((s1.u t z).1 * pd true (fun y => diff (t, y)) z +
                (s1.u t z).2 * pd false (fun y => diff (t, y)) z) -
              (((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
                ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z) := by
          funext x
          have d0 := hasDerivAt_time isOpen_Ioo hdiff_open ht x
          have d1 := hasDerivAt_time isOpen_Ioo h1o ht x
          have d2 := hasDerivAt_time isOpen_Ioo h2o ht x
          have dsub := d0.unique (d2.sub d1)
          have heq1 := htr1.eqn t ht x
          have heq2 := htr2.eqn t ht x
          rw [d1.deriv, clm_apply_eq] at heq1
          rw [d2.deriv, clm_apply_eq] at heq2
          have hpd1 : pd true (fun y => diff (t, y)) x = pd true (s2.θ t) x - pd true (s1.θ t) x :=
            congrFun (pd_sub (s2.sp htI) (s1.sp htI) true) x
          have hpd2 : pd false (fun y => diff (t, y)) x = pd false (s2.θ t) x - pd false (s1.θ t) x :=
            congrFun (pd_sub (s2.sp htI) (s1.sp htI) false) x
          rw [hpd1, hpd2, dsub]
          unfold pd
          simp only [dir_true, dir_false]
          linarith only [heq1, heq2]
        have hbase := hasDerivAt_N2_slice isOpen_Ioo (convex_Ioo 0 T) hdiff_open [] ht
        simp only [pdw_nil] at hbase
        simp_rw [congrFun hDt] at hbase
        exact hbase
      have hbound : ∀ t ∈ Ioo 0 T,
          2 * ∫ z in Q, diff (t, z) *
            (-((s1.u t z).1 * pd true (fun y => diff (t, y)) z +
                (s1.u t z).2 * pd false (fun y => diff (t, y)) z) -
              (((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
                ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z)) ≤
          K * N2 (fun z => diff (t, z)) +
            (K * (4 * R * (1 / 3 : ℝ) ^ n)) * exp (4 * K * t) + 0 := by
        intro t ht
        have htI : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
        have hv1 := s1.velOf htI
        have hsp_diff : SP (fun y => diff (t, y)) := (s2.sp htI).sub (s1.sp htI)
        have hsp_s1 := s1.sp htI
        have hsp_prev : SP (fun y => s1.θ t y - s0.θ t y) := (s1.sp htI).sub (s0.sp htI)
        have hv_diff : VelOf (fun y => s1.θ t y - s0.θ t y)
            (fun y => (s1.u t y).1 - (s0.u t y).1) (fun y => (s1.u t y).2 - (s0.u t y).2) :=
          ((s0.u_vel t htI).sub (s1.u_vel t htI) (s0.sp htI).continuous
            (s1.sp htI).continuous).velOf hsp_prev
        have hsplit : ∀ z, diff (t, z) *
            (-((s1.u t z).1 * pd true (fun y => diff (t, y)) z +
                (s1.u t z).2 * pd false (fun y => diff (t, y)) z) -
              (((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
                ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z)) =
            -(diff (t, z) * ((s1.u t z).1 * pd true (fun y => diff (t, y)) z +
                (s1.u t z).2 * pd false (fun y => diff (t, y)) z)) -
            diff (t, z) * (((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
                ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z) := fun z => by ring
        simp_rw [hsplit]
        have ci1 : Continuous (fun z => diff (t, z) * ((s1.u t z).1 *
            pd true (fun y => diff (t, y)) z + (s1.u t z).2 * pd false (fun y => diff (t, y)) z)) :=
          hsp_diff.continuous.mul ((hv1.sp1.continuous.mul (hsp_diff.pd true).continuous).add
            (hv1.sp2.continuous.mul (hsp_diff.pd false).continuous))
        have ci2 : Continuous (fun z => diff (t, z) *
            (((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
              ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z)) :=
          hsp_diff.continuous.mul ((hv_diff.sp1.continuous.mul (hsp_s1.pd true).continuous).add
            (hv_diff.sp2.continuous.mul (hsp_s1.pd false).continuous))
        have hi1 : IntegrableOn (fun z => -(diff (t, z) * ((s1.u t z).1 *
            pd true (fun y => diff (t, y)) z + (s1.u t z).2 * pd false (fun y => diff (t, y)) z))) Q :=
          integrableOn_Q_real ci1.neg
        rw [integral_sub hi1 (integrableOn_Q_real ci2),
          integral_neg, integral_mul_adv_eq_zero hv1.sp1 hv1.sp2 hv1.div hsp_diff,
          neg_zero, zero_sub]
        -- Bound `-∫ diff * ((u1 - u0) · ∇θ1)` by Cauchy–Schwarz + `sobolev_Hs` + `VelOf`
        have hcs := abs_integral_mul_le hsp_diff.continuous
          (g := fun z => ((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
            ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z)
          ((hv_diff.sp1.continuous.mul (hsp_s1.pd true).continuous).add
            (hv_diff.sp2.continuous.mul (hsp_s1.pd false).continuous))
        have hgrad1 : ∀ z, pd true (s1.θ t) z ^ 2 ≤ sobC * R := fun z =>
          (sobolev_Hs hsp_s1 (w := [true]) (s := 5) (by simp) z).trans
            (mul_le_mul_of_nonneg_left (hH5 (n + 1) t htI) sobC_nonneg)
        have hgrad2 : ∀ z, pd false (s1.θ t) z ^ 2 ≤ sobC * R := fun z =>
          (sobolev_Hs hsp_s1 (w := [false]) (s := 5) (by simp) z).trans
            (mul_le_mul_of_nonneg_left (hH5 (n + 1) t htI) sobC_nonneg)
        have hN2_rhs : N2 (fun z => ((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
            ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z) ≤
            4 * (sobC * R) * N2 (fun y => s1.θ t y - s0.θ t y) := by
          have ha := N2_add_le
            (f := fun z => ((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z)
            (g := fun z => ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z)
            (hv_diff.sp1.continuous.mul (hsp_s1.pd true).continuous)
            (hv_diff.sp2.continuous.mul (hsp_s1.pd false).continuous)
          have hm1 := N2_mul_le' hv_diff.sp1.continuous (hsp_s1.pd true).continuous hgrad1
          have hm2 := N2_mul_le' hv_diff.sp2.continuous (hsp_s1.pd false).continuous hgrad2
          have hv1_0 : N2 (fun y => (s1.u t y).1 - (s0.u t y).1) ≤ N2 (fun y => s1.θ t y - s0.θ t y) :=
            hv_diff.bound1 []
          have hv2_0 : N2 (fun y => (s1.u t y).2 - (s0.u t y).2) ≤ N2 (fun y => s1.θ t y - s0.θ t y) :=
            hv_diff.bound2 []
          have hCR : 0 ≤ sobC * R := mul_nonneg sobC_nonneg hRnn
          nlinarith
        have hsqrt_rhs : √(N2 (fun z => ((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
              ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z)) ≤
            2 * √(sobC * R) * √(N2 (fun y => s1.θ t y - s0.θ t y)) := by
          calc _ ≤ √(4 * (sobC * R) * N2 (fun y => s1.θ t y - s0.θ t y)) :=
                Real.sqrt_le_sqrt hN2_rhs
            _ = √(4 * (sobC * R)) * √(N2 (fun y => s1.θ t y - s0.θ t y)) :=
                Real.sqrt_mul (by have := sobC_nonneg; positivity) _
            _ = 2 * √(sobC * R) * √(N2 (fun y => s1.θ t y - s0.θ t y)) := by
                rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
                  show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have ham : 2 * √(N2 (fun z => diff (t, z))) * √(N2 (fun y => s1.θ t y - s0.θ t y)) ≤
            N2 (fun z => diff (t, z)) + N2 (fun y => s1.θ t y - s0.θ t y) := by
          have := sq_nonneg (√(N2 (fun z => diff (t, z))) - √(N2 (fun y => s1.θ t y - s0.θ t y)))
          rw [sub_sq, Real.sq_sqrt (N2_nonneg _), Real.sq_sqrt (N2_nonneg _)] at this
          linarith
        have hih := ih t htI
        have h_abs_le : 2 * |∫ z in Q, diff (t, z) *
              (((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
                ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z)| ≤
            K * N2 (fun z => diff (t, z)) + K * (4 * R * (1 / 3 : ℝ) ^ n) * exp (4 * K * t) := by
          have h1' : 2 * |∫ z in Q, diff (t, z) *
                (((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
                  ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z)| ≤
              2 * √(sobC * R) * (N2 (fun z => diff (t, z)) + N2 (fun y => s1.θ t y - s0.θ t y)) := by
            have := Real.sqrt_nonneg (N2 (fun z => diff (t, z)))
            have := Real.sqrt_nonneg (sobC * R)
            have hstep : √(N2 (fun z => diff (t, z))) *
                √(N2 (fun z => ((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
                  ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z)) ≤
                2 * √(sobC * R) *
                  (√(N2 (fun z => diff (t, z))) * √(N2 (fun y => s1.θ t y - s0.θ t y))) := by
              have := mul_le_mul_of_nonneg_left hsqrt_rhs (Real.sqrt_nonneg (N2 (fun z => diff (t, z))))
              linarith
            nlinarith
          have h2' : 2 * √(sobC * R) ≤ K := by rw [hKdef]; linarith
          have h3' : 2 * √(sobC * R) * (N2 (fun z => diff (t, z)) + N2 (fun y => s1.θ t y - s0.θ t y)) ≤
              K * (N2 (fun z => diff (t, z)) + N2 (fun y => s1.θ t y - s0.θ t y)) :=
            mul_le_mul_of_nonneg_right h2' (add_nonneg (N2_nonneg _) (N2_nonneg _))
          have h4' : K * N2 (fun y => s1.θ t y - s0.θ t y) ≤
              K * (4 * R * (1 / 3 : ℝ) ^ n * exp (4 * K * t)) :=
            mul_le_mul_of_nonneg_left hih hKpos.le
          linarith
        have hneg_le := neg_le_abs (∫ z in Q, diff (t, z) *
          (((s1.u t z).1 - (s0.u t z).1) * pd true (s1.θ t) z +
            ((s1.u t z).2 - (s0.u t z).2) * pd false (s1.θ t) z))
        linarith
      have hgron := gronwall_linear_exp hT hKpos le_rfl (by positivity) (by linarith : K < 4 * K)
        hc hder hbound
      have hdiff0 : N2 (fun z => diff (0, z)) = 0 := by
        have hz : (fun z => diff (0, z)) = fun _ => 0 := by
          funext z; simp only [diff, s2.θ_init, s1.θ_init, sub_self]
        rw [hz]; simp [N2]
      intro t ht
      have h1 := hgron t ht
      rw [hdiff0] at h1
      have hthird : K * (4 * R * (1 / 3 : ℝ) ^ n) / (4 * K - K) = 4 * R * (1 / 3 : ℝ) ^ (n + 1) := by
        have hKne : K ≠ 0 := hKpos.ne'
        rw [pow_succ]; field_simp; ring
      rw [hthird] at h1
      simpa [diff] using h1
  refine ⟨4 * R * exp (4 * K * T), by positivity, fun n t ht => ?_⟩
  have h1 := hiter n t ht
  have hexp : exp (4 * K * t) ≤ exp (4 * K * T) :=
    exp_le_exp.mpr (by nlinarith [ht.2, hKpos])
  calc N2 (fun z => (picardSeq hθ₀ hT.le (n + 1)).θ t z - (picardSeq hθ₀ hT.le n).θ t z)
      ≤ 4 * R * (1 / 3 : ℝ) ^ n * exp (4 * K * t) := h1
    _ ≤ 4 * R * (1 / 3 : ℝ) ^ n * exp (4 * K * T) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 4 * R * exp (4 * K * T) * (1 / 3 : ℝ) ^ n := by ring

end SQG.CMT
