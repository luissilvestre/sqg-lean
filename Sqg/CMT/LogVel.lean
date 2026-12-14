/-
Category B1b support (`sqg.tex` §5.1, CMT/BKM continuation criterion):
1. Gagliardo–Nirenberg `L⁴` inequality on `Q` (`sqrt_integral_pow_four_pd_le`);
2. Level-3 energy commutator inequality (`abs_sum_pdw_adv_Hs3_le`);
3. Fourier Hölder-`1/2` inequality (`abs_sub_le_holder_half`);
4. Dyadic annulus integral bounds on `cell` (`lintegral_norm_rpow_ball_le`,
   `lintegral_norm_inv_sq_annulus_le`);
5. Logarithmic velocity gradient bound (`grad_vel_log_bound`):
   `‖∇u‖_∞ ≤ C (1 + ‖∇θ‖_∞ (1 + log (1 + Hs 3 θ)))`;
6. Brezis–Gallouet inequality (`brezis_gallouet`):
   `|f z| ≤ C (1 + √(Hs 1 f) √(1 + log (1 + Hs 2 f)))`.

Zero `sorry`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.CMT.Smooth
import Sqg.Torus.KernelRepr

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Metric Filter Topology SQG.KernelAux
open scoped ContDiff ENNReal

noncomputable section

namespace SQG.CMT

/-! ### Part 1: Gagliardo–Nirenberg `L⁴` Inequality & Level-3 Energy Commutator -/

/-- **Gagliardo–Nirenberg `L⁴` bound on the period square `Q`**:
`√(∫_Q (∂_b f)⁴) ≤ 3 * B * √(N2 (∂_b² f))` whenever `|f| ≤ B`. -/
theorem sqrt_integral_pow_four_pd_le {f : ℝ × ℝ → ℝ} (hf : SP f) (b : Bool) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ z, |f z| ≤ B) :
    √(∫ z in Q, pd b f z ^ 4) ≤ 3 * B * √(N2 (pd b (pd b f))) := by
  set g := pd b f with hgdef
  have hg : SP g := hf.pd b
  have hg3 : SP (fun z => g z ^ 3) := by
    have heq : (fun z => g z ^ 3) = fun z => g z * (g z * g z) := funext fun z => by ring
    rw [heq]; exact hg.mul (hg.mul hg)
  have hpd_g3 : pd b (fun z => g z ^ 3) = fun z => 3 * g z ^ 2 * pd b g z := by
    have heq : (fun z => g z ^ 3) = fun z => g z * (g z * g z) := funext fun z => by ring
    rw [heq, pd_mul hg (hg.mul hg), pd_mul hg hg]
    funext z; ring
  have hibp := integral_pd_mul hf hg3 b
  rw [hpd_g3] at hibp
  have hlhs_eq : (fun z => g z * g z ^ 3) = fun z => g z ^ 4 := funext fun z => by ring
  have hrhs_eq : (fun z => f z * (3 * g z ^ 2 * pd b g z)) =
      fun z => 3 * ((f z * g z ^ 2) * pd b g z) := funext fun z => by ring
  rw [hlhs_eq, hrhs_eq, integral_const_mul] at hibp
  have hI4_nn : 0 ≤ ∫ z in Q, g z ^ 4 := integral_nonneg fun z => by positivity
  have hcs := abs_integral_mul_le (f := fun z => f z * g z ^ 2) (g := pd b g)
    (hf.continuous.mul (hg.continuous.pow 2)) (hg.pd b).continuous
  have hN2_fg2 : N2 (fun z => f z * g z ^ 2) ≤ B ^ 2 * ∫ z in Q, g z ^ 4 := by
    have h1 := N2_mul_le (f := f) (g := fun z => g z ^ 2) hf.continuous (hg.continuous.pow 2)
      (B := B ^ 2) fun z => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB z) 2
    have h2 : N2 (fun z => g z ^ 2) = ∫ z in Q, g z ^ 4 := by
      unfold N2; congr 1; funext z; ring
    rwa [h2] at h1
  have hstep : ∫ z in Q, g z ^ 4 ≤ 3 * B * √(∫ z in Q, g z ^ 4) * √(N2 (pd b g)) := by
    have habs_eq : ∫ z in Q, g z ^ 4 = 3 * |∫ z in Q, (f z * g z ^ 2) * pd b g z| := by
      have h1 : |∫ z in Q, g z ^ 4| = ∫ z in Q, g z ^ 4 := abs_of_nonneg hI4_nn
      rw [← h1, hibp, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsq_fg2 : √(N2 (fun z => f z * g z ^ 2)) ≤ B * √(∫ z in Q, g z ^ 4) := by
      calc √(N2 (fun z => f z * g z ^ 2))
          ≤ √(B ^ 2 * ∫ z in Q, g z ^ 4) := Real.sqrt_le_sqrt hN2_fg2
        _ = √(B ^ 2) * √(∫ z in Q, g z ^ 4) := Real.sqrt_mul (sq_nonneg B) _
        _ = B * √(∫ z in Q, g z ^ 4) := by rw [Real.sqrt_sq hB0]
    calc ∫ z in Q, g z ^ 4
        = 3 * |∫ z in Q, (f z * g z ^ 2) * pd b g z| := habs_eq
      _ ≤ 3 * (√(N2 (fun z => f z * g z ^ 2)) * √(N2 (pd b g))) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ 3 * (B * √(∫ z in Q, g z ^ 4) * √(N2 (pd b g))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hsq_fg2 (Real.sqrt_nonneg _)) (by norm_num)
      _ = 3 * B * √(∫ z in Q, g z ^ 4) * √(N2 (pd b g)) := by ring
  by_cases h0 : ∫ z in Q, g z ^ 4 = 0
  · rw [h0, Real.sqrt_zero]; positivity
  · have hpos : 0 < √(∫ z in Q, g z ^ 4) := Real.sqrt_pos.mpr (lt_of_le_of_ne hI4_nn (Ne.symm h0))
    have hsq := Real.mul_self_sqrt hI4_nn
    have hstep' : √(∫ z in Q, g z ^ 4) * √(∫ z in Q, g z ^ 4) ≤
        √(∫ z in Q, g z ^ 4) * (3 * B * √(N2 (pd b g))) := by
      linarith only [hstep, hsq]
    exact le_of_mul_le_mul_left hstep' hpos

/-- Explicit constant for the level-3 energy commutator bound. -/
def C_E3 : ℝ := 2 * ((words 3).card : ℝ) * (2 * (3 * √(2 ^ 8 * 8)))

lemma C_E3_nonneg : 0 ≤ C_E3 := by
  unfold C_E3; positivity

/-- **Level-3 energy commutator inequality**:
`2 * ∑_{|w| ≤ 3} |⟨∂^w θ, ∂^w (u · ∇θ)⟩| ≤ C_E3 * (Gu + Gθ) * Hs 3 θ`
whenever `|∂_b θ| ≤ Gθ` and `|∂_b uᵢ| ≤ Gu`. -/
theorem abs_sum_pdw_adv_Hs3_le {θ u₁ u₂ : ℝ × ℝ → ℝ} (hθ : SP θ) (hv : VelOf θ u₁ u₂)
    {Gθ Gu : ℝ} (hGθ0 : 0 ≤ Gθ) (hGu0 : 0 ≤ Gu)
    (hGθ : ∀ b z, |pd b θ z| ≤ Gθ)
    (hGu1 : ∀ b z, |pd b u₁ z| ≤ Gu) (hGu2 : ∀ b z, |pd b u₂ z| ≤ Gu) :
    2 * ∑ w ∈ words 3,
      |∫ z in Q, pdw w θ z * pdw w (fun z => u₁ z * pd true θ z + u₂ z * pd false θ z) z| ≤
    C_E3 * (Gu + Gθ) * Hs 3 θ := by
  have hsingle : ∀ (a : ℝ × ℝ → ℝ) (ha : SP a) (hHa : Hs 3 a ≤ Hs 3 θ)
      (hGa : ∀ b z, |pd b a z| ≤ Gu) (b : Bool) (w : List Bool) (hw : w.length ≤ 3)
      (p : List Bool × List Bool) (hp : p ∈ nsplits w),
      N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z) ≤ 9 * (Gu + Gθ) ^ 2 * Hs 3 θ := by
    intro a ha hHa hGa b w hw p hp
    have hlen := length_of_mem_nsplits hp
    have hq_eq : pdw p.2 (pd b θ) = pdw (p.2 ++ [b]) θ := by rw [pdw_append]; rfl
    rw [hq_eq]
    have hHs3 : 0 ≤ Hs 3 θ := Hs_nonneg 3 θ
    rcases p with ⟨p1, p2⟩
    dsimp only at hlen ⊢
    by_cases hp1 : p1.length = 1
    · -- `|p1| = 1`: `|∂^{p1} a| ≤ Gu`, `N2 (∂^{p2 ++ [b]} θ) ≤ Hs 3 θ`
      cases p1 with
      | nil => simp at hp1
      | cons c rest =>
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hp1)
        subst hrest
        have h1 := N2_mul_le (ha.pd c).continuous (hθ.pdw (p2 ++ [b])).continuous (B := Gu ^ 2)
          fun z => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGa c z) 2
        have h2 : N2 (pdw (p2 ++ [b]) θ) ≤ Hs 3 θ := N2_pdw_le_Hs (by simp; omega) θ
        have h3 : Gu ^ 2 ≤ 9 * (Gu + Gθ) ^ 2 := by nlinarith only [hGu0, hGθ0]
        calc N2 (fun z => pdw [c] a z * pdw (p2 ++ [b]) θ z)
            ≤ Gu ^ 2 * N2 (pdw (p2 ++ [b]) θ) := h1
          _ ≤ Gu ^ 2 * Hs 3 θ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ ≤ 9 * (Gu + Gθ) ^ 2 * Hs 3 θ := mul_le_mul_of_nonneg_right h3 hHs3
    · by_cases hp2 : p2.length = 0
      · -- `|p2| = 0`: `|∂_b θ| ≤ Gθ`, `N2 (∂^{p1} a) ≤ Hs 3 a ≤ Hs 3 θ`
        have hnil : p2 = [] := List.eq_nil_of_length_eq_zero hp2
        subst hnil
        have h1 := N2_mul_le' (f := pdw p1 a) (g := pd b θ) (ha.pdw p1).continuous (hθ.pd b).continuous (B := Gθ ^ 2)
          fun z => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hGθ b z) 2
        have h2 : N2 (pdw p1 a) ≤ Hs 3 θ := (N2_pdw_le_Hs (by omega) a).trans hHa
        have h3 : Gθ ^ 2 ≤ 9 * (Gu + Gθ) ^ 2 := by nlinarith only [hGu0, hGθ0]
        simp only [List.nil_append, pdw_cons, pdw_nil]
        calc N2 (fun z => pdw p1 a z * pd b θ z)
            ≤ N2 (pdw p1 a) * Gθ ^ 2 := h1
          _ ≤ Hs 3 θ * Gθ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          _ = Gθ ^ 2 * Hs 3 θ := mul_comm _ _
          _ ≤ 9 * (Gu + Gθ) ^ 2 * Hs 3 θ := mul_le_mul_of_nonneg_right h3 hHs3
      · -- `|p1| = 2`, `|p2| = 1`: Gagliardo–Nirenberg `L⁴ × L⁴`!
        have hp1_2 : p1.length = 2 := by omega
        have hp2_1 : p2.length = 1 := by omega
        rcases p1 with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩ <;> simp at hp1_2
        rcases p2 with _ | ⟨d1, _ | _⟩ <;> simp at hp2_1
        have hgn_a := sqrt_integral_pow_four_pd_le (ha.pd c2) c1 hGu0 (hGa c2)
        have hgn_θ := sqrt_integral_pow_four_pd_le (hθ.pd b) d1 hGθ0 (hGθ b)
        have hN2_a : N2 (pd c1 (pd c1 (pd c2 a))) ≤ Hs 3 θ :=
          (N2_pdw_le_Hs (w := [c1, c1, c2]) (by simp) a).trans hHa
        have hN2_θ : N2 (pd d1 (pd d1 (pd b θ))) ≤ Hs 3 θ :=
          N2_pdw_le_Hs (w := [d1, d1, b]) (by simp) θ
        have hcs := abs_integral_mul_le
          (f := fun z => pdw [c1, c2] a z ^ 2) (g := fun z => pdw [d1, b] θ z ^ 2)
          ((ha.pdw [c1, c2]).continuous.pow 2) ((hθ.pdw [d1, b]).continuous.pow 2)
        have hN2_eq : N2 (fun z => pdw [c1, c2] a z * pdw [d1, b] θ z) =
            |∫ z in Q, pdw [c1, c2] a z ^ 2 * pdw [d1, b] θ z ^ 2| := by
          unfold N2
          rw [abs_of_nonneg (integral_nonneg fun z => by positivity)]
          congr 1; funext z; ring
        have hpow4_a : N2 (fun z => pdw [c1, c2] a z ^ 2) = ∫ z in Q, pd c1 (pd c2 a) z ^ 4 := by
          unfold N2; congr 1; funext z; simp only [pdw_cons, pdw_nil]; ring
        have hpow4_θ : N2 (fun z => pdw [d1, b] θ z ^ 2) = ∫ z in Q, pd d1 (pd b θ) z ^ 4 := by
          unfold N2; congr 1; funext z; simp only [pdw_cons, pdw_nil]; ring
        have ha_le : √(∫ z in Q, pd c1 (pd c2 a) z ^ 4) ≤ 3 * Gu * √(Hs 3 θ) :=
          hgn_a.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN2_a) (by positivity))
        have hθ_le : √(∫ z in Q, pd d1 (pd b θ) z ^ 4) ≤ 3 * Gθ * √(Hs 3 θ) :=
          hgn_θ.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hN2_θ) (by positivity))
        have hmul_le : (3 * Gu * √(Hs 3 θ)) * (3 * Gθ * √(Hs 3 θ)) ≤
            9 * (Gu + Gθ) ^ 2 * Hs 3 θ := by
          have hsq := Real.mul_self_sqrt hHs3
          have hgg : Gu * Gθ ≤ (Gu + Gθ) ^ 2 := by nlinarith only [hGu0, hGθ0]
          calc (3 * Gu * √(Hs 3 θ)) * (3 * Gθ * √(Hs 3 θ))
              = 9 * (Gu * Gθ) * (√(Hs 3 θ) * √(Hs 3 θ)) := by ring
            _ = 9 * (Gu * Gθ) * Hs 3 θ := by rw [hsq]
            _ ≤ 9 * (Gu + Gθ) ^ 2 * Hs 3 θ := by nlinarith only [hgg, hHs3]
        calc N2 (fun z => pdw [c1, c2] a z * pdw ([d1] ++ [b]) θ z)
            = |∫ z in Q, pdw [c1, c2] a z ^ 2 * pdw [d1, b] θ z ^ 2| := hN2_eq
          _ ≤ √(N2 (fun z => pdw [c1, c2] a z ^ 2)) *
                √(N2 (fun z => pdw [d1, b] θ z ^ 2)) := hcs
          _ = √(∫ z in Q, pd c1 (pd c2 a) z ^ 4) *
                √(∫ z in Q, pd d1 (pd b θ) z ^ 4) := by rw [hpow4_a, hpow4_θ]
          _ ≤ (3 * Gu * √(Hs 3 θ)) * (3 * Gθ * √(Hs 3 θ)) :=
              mul_le_mul ha_le hθ_le (Real.sqrt_nonneg _) (by positivity)
          _ ≤ 9 * (Gu + Gθ) ^ 2 * Hs 3 θ := hmul_le
  -- Combine over `nsplits w` for each `w ∈ words 3`
  have hw_bound : ∀ w ∈ words 3,
      |∫ z in Q, pdw w θ z * pdw w (fun z => u₁ z * pd true θ z + u₂ z * pd false θ z) z| ≤
      2 * (3 * √(2 ^ 8 * 8)) * (Gu + Gθ) * Hs 3 θ := by
    intro w hw
    have hwl : w.length ≤ 3 := mem_words.mp hw
    set G := pdw w θ
    have hG : SP G := hθ.pdw w
    set R : Bool → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun b a z =>
      ((nsplits w).map fun p => pdw p.1 a z * pdw p.2 (pd b θ) z).sum
    have hRsp : ∀ b a, SP a → SP (R b a) := fun b a ha =>
      SP.listSum _ fun p _ => (ha.pdw p.1).mul ((hθ.pd b).pdw p.2)
    have hRle : ∀ (b : Bool) (a : ℝ × ℝ → ℝ) (ha : SP a), Hs 3 a ≤ Hs 3 θ →
        (∀ c z, |pd c a z| ≤ Gu) →
        N2 (R b a) ≤ (2 ^ 8 * 8) * (9 * (Gu + Gθ) ^ 2 * Hs 3 θ) := by
      intro b a ha hHa hGa
      have h1 := N2_listSum_le (nsplits w) (F := fun p z => pdw p.1 a z * pdw p.2 (pd b θ) z)
        (fun p _ => ((ha.pdw p.1).mul ((hθ.pd b).pdw p.2)).continuous)
      have hX0 : 0 ≤ 9 * (Gu + Gθ) ^ 2 * Hs 3 θ := by
        have := Hs_nonneg 3 θ; positivity
      have h2 : ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z)).sum ≤
          (nsplits w).length * (9 * (Gu + Gθ) ^ 2 * Hs 3 θ) := by
        have := List.sum_le_length_nsmul
          ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z))
          (9 * (Gu + Gθ) ^ 2 * Hs 3 θ)
          (by intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
              exact hsingle a ha hHa hGa b w hwl p hp)
        simpa [nsmul_eq_mul] using this
      have hlen : (nsplits w).length ≤ 8 :=
        (length_nsplits_le w).trans ((Nat.pow_le_pow_right (by norm_num) hwl).trans (by norm_num))
      have h3 : (2 : ℝ) ^ (nsplits w).length ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) hlen
      have h4 : ((nsplits w).length : ℝ) ≤ 8 := by exact_mod_cast hlen
      calc N2 (R b a)
          ≤ 2 ^ (nsplits w).length *
              ((nsplits w).map fun p => N2 (fun z => pdw p.1 a z * pdw p.2 (pd b θ) z)).sum := h1
        _ ≤ 2 ^ (nsplits w).length * ((nsplits w).length * (9 * (Gu + Gθ) ^ 2 * Hs 3 θ)) := by gcongr
        _ ≤ 2 ^ 8 * (8 * (9 * (Gu + Gθ) ^ 2 * Hs 3 θ)) := by gcongr
        _ = (2 ^ 8 * 8) * (9 * (Gu + Gθ) ^ 2 * Hs 3 θ) := by ring
    have hcross : ∀ (b : Bool) (a : ℝ × ℝ → ℝ) (ha : SP a), Hs 3 a ≤ Hs 3 θ →
        (∀ c z, |pd c a z| ≤ Gu) →
        |∫ z in Q, G z * R b a z| ≤ 3 * √(2 ^ 8 * 8) * (Gu + Gθ) * Hs 3 θ := by
      intro b a ha hHa hGa
      have h1 := abs_integral_mul_le hG.continuous (hRsp b a ha).continuous
      have h2 : √(N2 G) ≤ √(Hs 3 θ) := Real.sqrt_le_sqrt (N2_pdw_le_Hs hwl θ)
      have h3 : √(N2 (R b a)) ≤ 3 * √(2 ^ 8 * 8) * (Gu + Gθ) * √(Hs 3 θ) := by
        calc √(N2 (R b a))
            ≤ √((2 ^ 8 * 8) * (9 * (Gu + Gθ) ^ 2 * Hs 3 θ)) :=
              Real.sqrt_le_sqrt (hRle b a ha hHa hGa)
          _ = √(2 ^ 8 * 8) * √((3 * (Gu + Gθ)) ^ 2 * Hs 3 θ) := by
              rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
          _ = √(2 ^ 8 * 8) * (√((3 * (Gu + Gθ)) ^ 2) * √(Hs 3 θ)) := by
              rw [Real.sqrt_mul (sq_nonneg _)]
          _ = √(2 ^ 8 * 8) * (3 * (Gu + Gθ) * √(Hs 3 θ)) := by
              rw [Real.sqrt_sq (by linarith)]
          _ = 3 * √(2 ^ 8 * 8) * (Gu + Gθ) * √(Hs 3 θ) := by ring
      have hsq := Real.mul_self_sqrt (Hs_nonneg 3 θ)
      calc |∫ z in Q, G z * R b a z|
          ≤ √(N2 G) * √(N2 (R b a)) := h1
        _ ≤ √(Hs 3 θ) * (3 * √(2 ^ 8 * 8) * (Gu + Gθ) * √(Hs 3 θ)) :=
            mul_le_mul h2 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 3 * √(2 ^ 8 * 8) * (Gu + Gθ) * (√(Hs 3 θ) * √(Hs 3 θ)) := by ring
        _ = 3 * √(2 ^ 8 * 8) * (Gu + Gθ) * Hs 3 θ := by rw [hsq]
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
      _ ≤ 3 * √(2 ^ 8 * 8) * (Gu + Gθ) * Hs 3 θ + 3 * √(2 ^ 8 * 8) * (Gu + Gθ) * Hs 3 θ :=
          add_le_add (hcross true u₁ hv.sp1 (hv.Hs_le1 3) hGu1)
            (hcross false u₂ hv.sp2 (hv.Hs_le2 3) hGu2)
      _ = 2 * (3 * √(2 ^ 8 * 8)) * (Gu + Gθ) * Hs 3 θ := by ring
  calc 2 * ∑ w ∈ words 3,
        |∫ z in Q, pdw w θ z * pdw w (fun z => u₁ z * pd true θ z + u₂ z * pd false θ z) z|
      ≤ 2 * ∑ _w ∈ words 3, (2 * (3 * √(2 ^ 8 * 8)) * (Gu + Gθ) * Hs 3 θ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw_bound) (by norm_num)
    _ = C_E3 * (Gu + Gθ) * Hs 3 θ := by
        rw [Finset.sum_const, nsmul_eq_mul]; unfold C_E3; ring

/-! ### Part 2: Fourier Hölder-`1/2` Bound -/

private lemma int_natAbs_cast_real (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rcases Int.natAbs_eq n with h | h
  · have hr : (n : ℝ) = (n.natAbs : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) h; simpa using this
    rw [hr, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hr : (n : ℝ) = -(n.natAbs : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) h; simpa using this
    rw [hr, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Summability of `(|k₁| + |k₂|) / (1 + k₁² + k₂²)²` on `ℤ × ℤ`. -/
private lemma summable_holder_weight :
    Summable fun k : ℤ × ℤ =>
      (|(k.1 : ℝ)| + |(k.2 : ℝ)|) / (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by
  have h1d : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) := by
    have hpow : Summable fun n : ℤ => (1 : ℝ) / |(n : ℝ)| ^ (3 / 2 : ℝ) := by
      have hnat : Summable fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) :=
        Real.summable_one_div_nat_rpow.mpr (by norm_num)
      rw [summable_int_iff_summable_nat_and_neg]
      constructor
      · refine hnat.congr fun n => ?_; simp
      · refine hnat.congr fun n => ?_; simp
    have h0 : Summable fun n : ℤ => if n = 0 then (1 : ℝ) else 0 := (hasSum_ite_eq 0 1).summable
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hpow.add h0)
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ite_false, add_zero]
      have hn_pos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
      have hge : |(n : ℝ)| ^ 2 ≤ 1 + (n : ℝ) ^ 2 := by rw [sq_abs]; linarith
      have hr : (1 + (n : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (|(n : ℝ)| ^ 2) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hn_pos) hge (by norm_num)
      have hsimp : (|(n : ℝ)| ^ 2) ^ (-(3 / 4 : ℝ)) = 1 / |(n : ℝ)| ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
          show ((2 : ℕ) : ℝ) * -(3 / 4 : ℝ) = -(3 / 2 : ℝ) by norm_num,
          Real.rpow_neg hn_pos.le, one_div]
      linarith only [hr, hsimp]
  have h2d : Summable fun k : ℤ × ℤ =>
      2 * ((1 + (k.1 : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + (k.2 : ℝ) ^ 2) ^ (-(3 / 4 : ℝ))) :=
    (Summable.mul_of_nonneg h1d h1d (fun _ => by positivity) (fun _ => by positivity)).mul_left 2
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2d
  set S : ℝ := 1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2
  have hSpos : 0 < S := by positivity
  have hprod : (1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2) ≤ S ^ 2 := by
    dsimp only [S]
    nlinarith [sq_nonneg ((k.1 : ℝ) ^ 2), sq_nonneg ((k.2 : ℝ) ^ 2),
      sq_nonneg ((k.1 : ℝ) * (k.2 : ℝ))]
  have hnum : |(k.1 : ℝ)| + |(k.2 : ℝ)| ≤ 2 * S ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : |(k.1 : ℝ)| ≤ √S := Real.abs_le_sqrt (by dsimp [S]; nlinarith [sq_nonneg (k.2 : ℝ)])
    have h2 : |(k.2 : ℝ)| ≤ √S := Real.abs_le_sqrt (by dsimp [S]; nlinarith [sq_nonneg (k.1 : ℝ)])
    linarith
  have hden : ((1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2)) ^ (3 / 4 : ℝ) ≤ S ^ (3 / 2 : ℝ) := by
    calc ((1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2)) ^ (3 / 4 : ℝ)
        ≤ (S ^ 2) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hprod (by norm_num)
      _ = S ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hSpos.le]; norm_num
  have hsplit_S : S ^ (1 / 2 : ℝ) / S ^ 2 = (S ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast S 2, ← Real.rpow_sub hSpos, ← Real.rpow_neg hSpos.le]; norm_num
  have hsplit_p : ((1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2)) ^ (-(3 / 4 : ℝ)) =
      (1 + (k.1 : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + (k.2 : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) :=
    Real.mul_rpow (by positivity) (by positivity)
  calc (|(k.1 : ℝ)| + |(k.2 : ℝ)|) / S ^ 2
      ≤ (2 * S ^ (1 / 2 : ℝ)) / S ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 2 * (S ^ (3 / 2 : ℝ))⁻¹ := by rw [mul_div_assoc, hsplit_S]
    _ ≤ 2 * (((1 + (k.1 : ℝ) ^ 2) * (1 + (k.2 : ℝ) ^ 2)) ^ (3 / 4 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hden) (by norm_num)
    _ = 2 * ((1 + (k.1 : ℝ) ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + (k.2 : ℝ) ^ 2) ^ (-(3 / 4 : ℝ))) := by
        rw [← Real.rpow_neg (by positivity), hsplit_p]

/-- Elementary `1/2`-Hölder bound for complex exponentials: `‖exp(I * t) - 1‖ ≤ 2 * √|t|`. -/
private lemma norm_exp_I_mul_sub_one_le_sqrt (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ 2 * √|t| := by
  have hle2 : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (t : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hlet : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
    let φ : ℝ → ℂ := fun s => Complex.exp (Complex.I * (s : ℂ))
    have hder : ∀ s : ℝ, HasDerivAt φ (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := fun s => by
      have h1 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ)) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
      simpa [mul_comm] using h1.cexp
    have key := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := fun s => Complex.I * Complex.exp (Complex.I * (s : ℂ))) (C := 1)
      (fun s _ => (hder s).hasDerivWithinAt)
      (fun s _ => by rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I])
      (mem_univ 0) (mem_univ t)
    simpa [φ] using key
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ (2 * √|t|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg t)]
    have hmul := mul_le_mul hle2 hlet (norm_nonneg _) (by norm_num)
    nlinarith [norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1), abs_nonneg t]
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (t : ℂ)) - 1), Real.sqrt_nonneg |t|]

/-- Universal constant for the Fourier `H² → C^{1/2}` embedding. -/
def C_holder : ℝ :=
  2 * √(∑' k : ℤ × ℤ, (|(k.1 : ℝ)| + |(k.2 : ℝ)|) / (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2) *
    √(3 * ((2 * π) ^ 2 : ℝ)⁻¹)

lemma C_holder_nonneg : 0 ≤ C_holder := by unfold C_holder; positivity

/-- **Fourier `H² → C^{1/2}` Hölder bound**: `|f (x + z) - f x| ≤ C_holder * √(Hs 2 f) * √‖z‖`. -/
theorem abs_sub_le_holder_half {f : ℝ × ℝ → ℝ} (hf : SP f) (x z : ℝ × ℝ) :
    |f (x + z) - f x| ≤ C_holder * √(Hs 2 f) * √‖z‖ := by
  have hsum := hf.summable_fourierCoeff
  have hx := hasSum_fourierCoeff_mul_ek hf.continuous_ofReal hf.per.ofReal hsum x
  have hxz := hasSum_fourierCoeff_mul_ek hf.continuous_ofReal hf.per.ofReal hsum (x + z)
  have hsub := hxz.sub hx
  have hterm : ∀ k : ℤ × ℤ,
      fourierCoeff (fun y => (f y : ℂ)) k * ek k (x + z) -
        fourierCoeff (fun y => (f y : ℂ)) k * ek k x =
      fourierCoeff (fun y => (f y : ℂ)) k * ek k x * (ek k z - 1) := by
    intro k
    have hek : ek k (x + z) = ek k x * ek k z := by
      unfold ek; rw [← Complex.exp_add]; congr 1; simp; ring
    rw [hek]; ring
  simp_rw [hterm] at hsub
  have hnorm_bound : ∀ k : ℤ × ℤ,
      ‖fourierCoeff (fun y => (f y : ℂ)) k * ek k x * (ek k z - 1)‖ ≤
      2 * √‖z‖ * (√(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖) := by
    intro k
    rw [norm_mul, norm_mul]
    have hekx : ‖ek k x‖ = 1 := by
      unfold ek
      have heq : Complex.I * ((k.1 : ℂ) * x.1 + (k.2 : ℂ) * x.2) =
          (((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [hekx, mul_one]
    have hkz : ‖ek k z - 1‖ ≤ 2 * √(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * √‖z‖ := by
      have h1 : ek k z = Complex.exp (Complex.I * ((k.1 * z.1 + k.2 * z.2 : ℝ) : ℂ)) := by
        unfold ek; congr 1; push_cast; ring
      rw [h1]
      have h2 := norm_exp_I_mul_sub_one_le_sqrt (k.1 * z.1 + k.2 * z.2)
      have h3 : |k.1 * z.1 + k.2 * z.2| ≤ (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖z‖ := by
        calc |k.1 * z.1 + k.2 * z.2|
            ≤ |k.1 * z.1| + |k.2 * z.2| := abs_add_le _ _
          _ = |(k.1 : ℝ)| * |z.1| + |(k.2 : ℝ)| * |z.2| := by rw [abs_mul, abs_mul]
          _ ≤ |(k.1 : ℝ)| * ‖z‖ + |(k.2 : ℝ)| * ‖z‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (norm_snd_le z) (abs_nonneg _))
          _ = (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖z‖ := by ring
      calc ‖Complex.exp (Complex.I * ((k.1 * z.1 + k.2 * z.2 : ℝ) : ℂ)) - 1‖
          ≤ 2 * √|k.1 * z.1 + k.2 * z.2| := h2
        _ ≤ 2 * √((|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖z‖) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (by norm_num)
        _ = 2 * √(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * √‖z‖ := by
            rw [Real.sqrt_mul (by positivity)]; ring
    calc ‖fourierCoeff (fun y => (f y : ℂ)) k‖ * ‖ek k z - 1‖
        ≤ ‖fourierCoeff (fun y => (f y : ℂ)) k‖ *
            (2 * √(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * √‖z‖) :=
          mul_le_mul_of_nonneg_left hkz (norm_nonneg _)
      _ = _ := by ring
  -- Cauchy–Schwarz on `∑' k, √(|k₁| + |k₂|) * ‖f̂(k)‖`
  set a : ℤ × ℤ → ℝ := fun k => √(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * wgt k
  set b : ℤ × ℤ → ℝ := fun k => ‖fourierCoeff (fun y => (SQG.lap f y : ℂ)) k‖
  have hsa : Summable fun k => a k ^ 2 := by
    refine summable_holder_weight.congr fun k => ?_
    simp only [a, wgt, mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)|)]
    ring
  have hsb : Summable fun k => b k ^ 2 := hf.lap.parseval.summable
  have hcs := tsum_mul_sq_le (fun _ => mul_nonneg (Real.sqrt_nonneg _) (wgt_pos _).le)
    (fun _ => norm_nonneg _) hsa hsb
  have hab_eq : ∀ k, a k * b k = √(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖ := by
    intro k; simp only [a, b, norm_fourierCoeff_eq_wgt_mul hf]; ring
  have hsum_ab : Summable fun k =>
      √(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖ :=
    hcs.1.congr hab_eq
  have htsum_le : ∑' k, √(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ≤
      √(∑' k : ℤ × ℤ, (|(k.1 : ℝ)| + |(k.2 : ℝ)|) / (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2) *
        √(3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f) := by
    have h1 : (∑' k, a k * b k) ≤ √(∑' k, a k ^ 2) * √(∑' k, b k ^ 2) := by
      rw [← Real.sqrt_mul (tsum_nonneg fun _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le hcs.2
    have ha_sum : ∑' k, a k ^ 2 =
        ∑' k : ℤ × ℤ, (|(k.1 : ℝ)| + |(k.2 : ℝ)|) / (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by
      congr 1; funext k
      simp only [a, wgt, mul_pow, one_div, inv_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)|)]
      ring
    have hlap_le : N2 (SQG.lap f) ≤ 3 * Hs 2 f := by
      have h4 : N2 (SQG.lap f) ≤
          3 * (N2 f + N2 (pdw [true, true] f) + N2 (pdw [false, false] f)) := by
        unfold N2
        have c1 := hf.continuous; have c2 := (hf.pdw [true, true]).continuous
        have c3 := (hf.pdw [false, false]).continuous
        rw [← integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
          ← integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
          ← integral_const_mul]
        refine setIntegral_Q_mono (by have := hf.lap.continuous; fun_prop) (by fun_prop) fun y => ?_
        unfold SQG.lap
        nlinarith [sq_nonneg (f y + pdw [true, true] f y),
          sq_nonneg (f y + pdw [false, false] f y),
          sq_nonneg (pdw [true, true] f y - pdw [false, false] f y)]
      have hsub : ({[], [true, true], [false, false]} : Finset (List Bool)) ⊆ words 2 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact mem_words.mpr (by simp)
      have hsum3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => N2 (pdw w f)) hsub
        (fun _ _ _ => N2_nonneg _)
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at hsum3
      have hHs2 : N2 f + N2 (pdw [true, true] f) + N2 (pdw [false, false] f) ≤ Hs 2 f := by
        unfold Hs; simp only [pdw_nil] at hsum3; linarith
      linarith
    have hb_sum : ∑' k, b k ^ 2 ≤ 3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f := by
      rw [hf.lap.parseval.tsum_eq]
      have hπ : (0 : ℝ) ≤ ((2 * π) ^ 2 : ℝ)⁻¹ := by positivity
      calc ((2 * π) ^ 2 : ℝ)⁻¹ * N2 (SQG.lap f)
          ≤ ((2 * π) ^ 2 : ℝ)⁻¹ * (3 * Hs 2 f) := mul_le_mul_of_nonneg_left hlap_le hπ
        _ = 3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f := by ring
    simp_rw [← hab_eq]
    calc ∑' k, a k * b k
        ≤ √(∑' k, a k ^ 2) * √(∑' k, b k ^ 2) := h1
      _ ≤ √(∑' k : ℤ × ℤ, (|(k.1 : ℝ)| + |(k.2 : ℝ)|) /
            (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2) *
          √(3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f) := by
          rw [ha_sum]
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb_sum) (Real.sqrt_nonneg _)
  -- Pass `norm_tsum_le_tsum_norm`
  have hnorm_sub : ‖((f (x + z) : ℂ) - (f x : ℂ))‖ ≤
      2 * √‖z‖ * ∑' k, √(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖ := by
    rw [← hsub.tsum_eq]
    have hs_norm : Summable fun k => ‖fourierCoeff (fun y => (f y : ℂ)) k * ek k x * (ek k z - 1)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_bound (hsum_ab.mul_left _)
    calc ‖∑' k, fourierCoeff (fun y => (f y : ℂ)) k * ek k x * (ek k z - 1)‖
        ≤ ∑' k, ‖fourierCoeff (fun y => (f y : ℂ)) k * ek k x * (ek k z - 1)‖ :=
          norm_tsum_le_tsum_norm hs_norm
      _ ≤ ∑' k, (2 * √‖z‖ * (√(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖)) :=
          hs_norm.tsum_le_tsum hnorm_bound (hsum_ab.mul_left _)
      _ = 2 * √‖z‖ * ∑' k, √(|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖ :=
          tsum_mul_left
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hnorm_sub
  calc |f (x + z) - f x|
      ≤ 2 * √‖z‖ * (√(∑' k : ℤ × ℤ, (|(k.1 : ℝ)| + |(k.2 : ℝ)|) /
            (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2) *
          √(3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f)) :=
        hnorm_sub.trans (mul_le_mul_of_nonneg_left htsum_le (by positivity))
    _ = C_holder * √(Hs 2 f) * √‖z‖ := by
        rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 * ((2 * π) ^ 2 : ℝ)⁻¹)]
        unfold C_holder; ring

/-! ### Part 3: Dyadic Annulus Integral Bounds on `cell` -/

private lemma lintegral_biUnion_range_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (B : ℕ → Set α) (f : α → ℝ≥0∞) : ∀ N : ℕ,
    ∫⁻ z in ⋃ j ∈ Finset.range N, B j, f z ∂μ ≤ ∑ j ∈ Finset.range N, ∫⁻ z in B j, f z ∂μ
  | 0 => by simp
  | N + 1 => by
    rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
    have hun : (⋃ j ∈ insert N (Finset.range N), B j) = B N ∪ ⋃ j ∈ Finset.range N, B j := by
      ext z; simp
    rw [hun]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_biUnion_range_le B f N))

private lemma finset_sum_biUnion_range_le {α : Type*} [DecidableEq α]
    (S : ℕ → Finset α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∀ N : ℕ,
    ∑ x ∈ (Finset.range N).biUnion S, f x ≤ ∑ j ∈ Finset.range N, ∑ x ∈ S j, f x
  | 0 => by simp
  | N + 1 => by
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    have hle : ∑ x ∈ S N ∪ (Finset.range N).biUnion S, f x ≤
        (∑ x ∈ S N, f x) + ∑ x ∈ (Finset.range N).biUnion S, f x := by
      have h := Finset.sum_union_inter (s₁ := S N) (s₂ := (Finset.range N).biUnion S) (f := f)
      have hnn : 0 ≤ ∑ x ∈ S N ∩ (Finset.range N).biUnion S, f x :=
        Finset.sum_nonneg fun x _ => hf x
      linarith
    exact hle.trans (add_le_add le_rfl (finset_sum_biUnion_range_le S hf N))

/-- Volume of the square `Icc (-r) r ×ˢ Icc (-r) r` is `ENNReal.ofReal (4 * r ^ 2)`. -/
private lemma volume_sq_box {r : ℝ} (hr : 0 ≤ r) :
    volume (Icc (-r) r ×ˢ Icc (-r) r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1; ring

/-- Any set `{z : ℝ × ℝ | ‖z‖ ≤ r}` is contained in `Icc (-r) r ×ˢ Icc (-r) r`. -/
private lemma subset_sq_box_of_norm_le {r : ℝ} :
    {z : ℝ × ℝ | ‖z‖ ≤ r} ⊆ Icc (-r) r ×ˢ Icc (-r) r := by
  rintro ⟨x, y⟩ hz
  have hx : |x| ≤ r := (norm_fst_le (x, y)).trans hz
  have hy : |y| ≤ r := (norm_snd_le (x, y)).trans hz
  exact ⟨abs_le.mp hx, abs_le.mp hy⟩

/-- **Inner dyadic integral**: `∫⁻ z in {z ∈ cell | ‖z‖ ≤ δ}, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) ≤ ENNReal.ofReal (64 * √δ)`. -/
lemma lintegral_inner_ball_le {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ z in {z ∈ cell | ‖z‖ ≤ δ}, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (64 * √δ) := by
  let A : ℕ → Set (ℝ × ℝ) := fun n =>
    {z : ℝ × ℝ | (1 / 2 : ℝ) ^ (n + 1) * δ < ‖z‖ ∧ ‖z‖ ≤ (1 / 2 : ℝ) ^ n * δ}
  have hcover : {z ∈ cell | ‖z‖ ≤ δ} \ {(0 : ℝ × ℝ)} ⊆ ⋃ n : ℕ, A n := by
    intro z ⟨⟨_, hzle⟩, hz0⟩
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * δ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const δ
    have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n * δ < ‖z‖ := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ‖z‖ hzn
      refine ⟨N, ?_⟩
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    classical
    let m := Nat.find hex
    have hm_lt : (1 / 2 : ℝ) ^ m * δ < ‖z‖ := Nat.find_spec hex
    have hm_ne : m ≠ 0 := by
      intro h0
      rw [h0, pow_zero, one_mul] at hm_lt
      linarith
    refine mem_iUnion.mpr ⟨m - 1, ?_, ?_⟩
    · rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm_ne)]
    · by_contra hgt
      push Not at hgt
      exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) Nat.one_pos) hgt
  have hae : {z ∈ cell | ‖z‖ ≤ δ} =ᵐ[volume] ({z ∈ cell | ‖z‖ ≤ δ} \ {(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) := by
    have h0 : volume ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) = 0 := measure_singleton 0
    refine (ae_eq_set.mpr ⟨?_, ?_⟩).symm
    · exact measure_mono_null (fun z hz => by simp at hz) (measure_empty)
    · refine measure_mono_null (fun z hz => ?_) h0
      simp only [Set.mem_sdiff, mem_singleton_iff, not_and, not_not] at hz
      exact hz.2 hz.1
  have hshell : ∀ n : ℕ, ∫⁻ z in A n, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) ≤
      ENNReal.ofReal (16 * √δ * (√(1 / 2 : ℝ)) ^ n) := by
    intro n
    set rn : ℝ := (1 / 2 : ℝ) ^ n * δ
    have hrn : 0 < rn := by positivity
    have hval : ∀ z ∈ A n, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) ≤
        ENNReal.ofReal (4 * √rn / rn ^ 2) := by
      intro z ⟨hlo, hhi⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have hlo' : rn / 2 < ‖z‖ := by
        dsimp only [rn]; rw [pow_succ] at hlo; linarith
      have h1 : √‖z‖ ≤ √rn := Real.sqrt_le_sqrt hhi
      have h2 : (rn / 2) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlo'.le 2
      calc √‖z‖ / ‖z‖ ^ 2 ≤ √rn / (rn / 2) ^ 2 :=
            div_le_div₀ (Real.sqrt_nonneg _) h1 (by positivity) h2
        _ = 4 * √rn / rn ^ 2 := by field_simp; ring
    have hvol : volume (A n) ≤ ENNReal.ofReal (4 * rn ^ 2) :=
      (measure_mono (fun z (hz : z ∈ A n) => subset_sq_box_of_norm_le hz.2)).trans
        (volume_sq_box hrn.le).le
    have hsqrt_pow : ∀ k : ℕ, √((1 / 2 : ℝ) ^ k) = (√(1 / 2 : ℝ)) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
    calc ∫⁻ z in A n, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2)
        ≤ ∫⁻ _z in A n, ENNReal.ofReal (4 * √rn / rn ^ 2) := setLIntegral_mono' (by
            exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
              (measurableSet_le continuous_norm.measurable measurable_const)) hval
      _ = ENNReal.ofReal (4 * √rn / rn ^ 2) * volume (A n) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (4 * √rn / rn ^ 2) * ENNReal.ofReal (4 * rn ^ 2) := by gcongr
      _ = ENNReal.ofReal ((4 * √rn / rn ^ 2) * (4 * rn ^ 2)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal (16 * √δ * (√(1 / 2 : ℝ)) ^ n) := by
          congr 1
          have hrn_ne : rn ^ 2 ≠ 0 := (sq_pos_of_pos hrn).ne'
          have hsr : √rn = (√(1 / 2 : ℝ)) ^ n * √δ := by
            dsimp only [rn]; rw [Real.sqrt_mul (by positivity), hsqrt_pow]
          calc (4 * √rn / rn ^ 2) * (4 * rn ^ 2) = 16 * √rn := by field_simp; ring
            _ = 16 * √δ * (√(1 / 2 : ℝ)) ^ n := by rw [hsr]; ring
  have hr_lt : √(1 / 2 : ℝ) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
  have h1mr : 1 / 4 ≤ 1 - √(1 / 2 : ℝ) := by
    have hsq : √(1 / 2 : ℝ) ≤ 3 / 4 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have hsum_geom : ∑' n : ℕ, (16 * √δ * (√(1 / 2 : ℝ)) ^ n) ≤ 64 * √δ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.sqrt_nonneg _) hr_lt]
    have hinv : (1 - √(1 / 2 : ℝ))⁻¹ ≤ 4 := by
      have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) h1mr
      have h2 : ((1 / 4 : ℝ))⁻¹ = 4 := by norm_num
      linarith
    calc 16 * √δ * (1 - √(1 / 2 : ℝ))⁻¹ ≤ 16 * √δ * 4 :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 64 * √δ := by ring
  have hsumm : Summable fun n : ℕ => 16 * √δ * (√(1 / 2 : ℝ)) ^ n :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg _) hr_lt).mul_left _
  calc ∫⁻ z in {z ∈ cell | ‖z‖ ≤ δ}, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2)
      = ∫⁻ z in {z ∈ cell | ‖z‖ ≤ δ} \ {(0 : ℝ × ℝ)}, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) :=
        setLIntegral_congr hae
    _ ≤ ∫⁻ z in ⋃ n : ℕ, A n, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) := lintegral_mono_set hcover
    _ ≤ ∑' n : ℕ, ∫⁻ z in A n, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (16 * √δ * (√(1 / 2 : ℝ)) ^ n) :=
        tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' n : ℕ, (16 * √δ * (√(1 / 2 : ℝ)) ^ n)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm).symm
    _ ≤ ENNReal.ofReal (64 * √δ) := ENNReal.ofReal_le_ofReal hsum_geom

/-- **Outer dyadic integral**: for `0 < δ ≤ 1`,
`∫⁻ z in {z ∈ cell | δ < ‖z‖}, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ≤ ENNReal.ofReal (128 * (1 + log (1 / δ)))`. -/
lemma lintegral_outer_annulus_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫⁻ z in {z ∈ cell | δ < ‖z‖}, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (128 * (1 + log (1 / δ))) := by
  let N : ℕ := Nat.ceil (log (4 / δ) / log 2) + 1
  let B : ℕ → Set (ℝ × ℝ) := fun j =>
    {z : ℝ × ℝ | (2 : ℝ) ^ j * δ < ‖z‖ ∧ ‖z‖ ≤ (2 : ℝ) ^ (j + 1) * δ}
  have hlog2 : (0 : ℝ) < log 2 := Real.log_pos one_lt_two
  have h2N : π < (2 : ℝ) ^ N * δ := by
    have h1 : log (4 / δ) / log 2 ≤ (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.le_ceil (log (4 / δ) / log 2)]
    have h2 : log (4 / δ) ≤ (N : ℝ) * log 2 := (div_le_iff₀ hlog2).mp h1
    have h3 : 4 / δ ≤ (2 : ℝ) ^ N := by
      have h4 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log (by positivity), Real.exp_natCast_mul, Real.exp_log (by norm_num)] at h4
      exact h4
    have h4 : 4 ≤ (2 : ℝ) ^ N * δ := by
      have := mul_le_mul_of_nonneg_right h3 hδ0.le
      rwa [div_mul_cancel₀ _ hδ0.ne'] at this
    linarith [pi_lt_four]
  have hcover : {z ∈ cell | δ < ‖z‖} ⊆ ⋃ j ∈ Finset.range N, B j := by
    intro z ⟨hzcell, hlo⟩
    have hhi : ‖z‖ < (2 : ℝ) ^ N * δ := (norm_le_pi_of_mem_cell hzcell).trans_lt h2N
    have hex : ∃ j : ℕ, ‖z‖ ≤ (2 : ℝ) ^ (j + 1) * δ := ⟨N, hhi.le.trans (by
      have h2p : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
      have h1 : (2 : ℝ) ^ (N + 1) = (2 : ℝ) ^ N * 2 := pow_succ (2 : ℝ) N
      nlinarith only [h2p, hδ0, h1])⟩
    classical
    let m := Nat.find hex
    have hm_le : ‖z‖ ≤ (2 : ℝ) ^ (m + 1) * δ := Nat.find_spec hex
    have hm_lt_N : m < N := by
      by_contra hge
      push Not at hge
      have hN1 : N ≠ 0 := by dsimp [N]; omega
      have hprev : ‖z‖ ≤ (2 : ℝ) ^ ((N - 1) + 1) * δ := by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hN1)]; exact hhi.le
      exact Nat.find_min hex (by omega : N - 1 < m) hprev
    refine mem_biUnion (Finset.mem_range.mpr hm_lt_N) ⟨?_, hm_le⟩
    cases hm_eq : m with
    | zero => simpa using hlo
    | succ k =>
      by_contra hle
      push Not at hle
      exact Nat.find_min hex (by omega : k < m) hle
  have hshell : ∀ j : ℕ, ∫⁻ z in B j, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ≤ ENNReal.ofReal 16 := by
    intro j
    set rj : ℝ := (2 : ℝ) ^ j * δ
    have hrj : 0 < rj := by positivity
    have hval : ∀ z ∈ B j, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ≤ ENNReal.ofReal ((rj ^ 2)⁻¹) := by
      intro z ⟨hlo, _⟩
      refine ENNReal.ofReal_le_ofReal (inv_anti₀ (sq_pos_of_pos hrj) ?_)
      exact pow_le_pow_left₀ hrj.le hlo.le 2
    have hvol : volume (B j) ≤ ENNReal.ofReal (16 * rj ^ 2) := by
      have hsub : B j ⊆ Icc (-(2 * rj)) (2 * rj) ×ˢ Icc (-(2 * rj)) (2 * rj) := fun z hz =>
        subset_sq_box_of_norm_le (show ‖z‖ ≤ 2 * rj by
          have h1 : ‖z‖ ≤ (2 : ℝ) ^ (j + 1) * δ := hz.2
          have h2 : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := pow_succ (2 : ℝ) j
          rw [h2] at h1
          dsimp only [rj]; linarith)
      have hbox := volume_sq_box (by linarith : 0 ≤ 2 * rj)
      have h16 : 4 * (2 * rj) ^ 2 = 16 * rj ^ 2 := by ring
      rw [h16] at hbox
      exact (measure_mono hsub).trans hbox.le
    calc ∫⁻ z in B j, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)
        ≤ ∫⁻ _z in B j, ENNReal.ofReal ((rj ^ 2)⁻¹) := setLIntegral_mono' (by
            exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
              (measurableSet_le continuous_norm.measurable measurable_const)) hval
      _ = ENNReal.ofReal ((rj ^ 2)⁻¹) * volume (B j) := by rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((rj ^ 2)⁻¹) * ENNReal.ofReal (16 * rj ^ 2) := by gcongr
      _ = ENNReal.ofReal ((rj ^ 2)⁻¹ * (16 * rj ^ 2)) := (ENNReal.ofReal_mul (by positivity)).symm
      _ = ENNReal.ofReal 16 := by
          congr 1; have hne : rj ^ 2 ≠ 0 := (sq_pos_of_pos hrj).ne'; field_simp
  have hN_le : (N : ℝ) ≤ 8 * (1 + log (1 / δ)) := by
    have hlog_nn : 0 ≤ log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hlog4 : log (4 / δ) = log 4 + log (1 / δ) := by
      rw [show 4 / δ = 4 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog4_le : log 4 / log 2 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; field_simp
    have hlog2_ge : (1 / 2 : ℝ) ≤ log 2 := by
      have h := Real.log_two_gt_d9; linarith
    have hdiv_le : log (1 / δ) / log 2 ≤ 2 * log (1 / δ) := by
      rw [div_le_iff₀ hlog2]; nlinarith
    have hceil : (Nat.ceil (log (4 / δ) / log 2) : ℝ) ≤ log (4 / δ) / log 2 + 1 :=
      (Nat.ceil_lt_add_one (by rw [hlog4]; positivity)).le
    have hlog_div : log (4 / δ) / log 2 = 2 + log (1 / δ) / log 2 := by
      rw [hlog4, add_div, hlog4_le]
    dsimp only [N]; push_cast
    linarith only [hceil, hlog_div, hdiv_le, hlog_nn]
  calc ∫⁻ z in {z ∈ cell | δ < ‖z‖}, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹)
      ≤ ∫⁻ z in ⋃ j ∈ Finset.range N, B j, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) := lintegral_mono_set hcover
    _ ≤ ∑ j ∈ Finset.range N, ∫⁻ z in B j, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) :=
        lintegral_biUnion_range_le B _ N
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal 16 := Finset.sum_le_sum fun j _ => hshell j
    _ = (N : ℝ≥0∞) * ENNReal.ofReal 16 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ENNReal.ofReal ((N : ℝ) * 16) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (128 * (1 + log (1 / δ))) := ENNReal.ofReal_le_ofReal (by linarith)

/-! ### Part 4: Logarithmic Velocity Gradient Bound -/

/-- **Logarithmic velocity gradient bound**: there exists a universal constant `C_log ≥ 0`
such that `|∂_b uᵢ(x)| ≤ C_log * (1 + Gθ * (1 + log (1 + Hs 3 θ)))` whenever `|∂_c θ| ≤ Gθ`. -/
theorem grad_vel_log_bound :
    ∃ C_log : ℝ, 0 ≤ C_log ∧ ∀ {θ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} {Gθ : ℝ},
      SP θ → IsSQGVelocity θ u → 0 ≤ Gθ → (∀ c z, |pd c θ z| ≤ Gθ) →
      ∀ b x, |pd b (fun y => (u y).1) x| ≤ C_log * (1 + Gθ * (1 + log (1 + Hs 3 θ))) ∧
        |pd b (fun y => (u y).2) x| ≤ C_log * (1 + Gθ * (1 + log (1 + Hs 3 θ))) := by
  obtain ⟨Ck_raw, hCk⟩ := velKernel_bound
  set Ck : ℝ := max Ck_raw 0
  have hCk0 : 0 ≤ Ck := le_max_right _ _
  have hker : ∀ z ∈ cell, z ≠ 0 → ‖velKernel (-z)‖ ≤ Ck / ‖z‖ ^ 2 := by
    intro z hz hz0
    have h1 := hCk 0 (-z) (by
      rcases hz with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩)
      (neg_ne_zero.mpr hz0)
    simp only [Nat.zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one,
      norm_iteratedFDeriv_zero, elen_neg] at h1
    have h2 : ‖z‖ ^ 2 ≤ elen z ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_le_elen z) 2
    have hzn : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
    have hCk_ge : Ck_raw ≤ Ck := le_max_left _ _
    calc ‖velKernel (-z)‖ ≤ Ck_raw / elen z ^ 2 := h1
      _ ≤ Ck / elen z ^ 2 := div_le_div_of_nonneg_right hCk_ge (sq_nonneg _)
      _ ≤ Ck / ‖z‖ ^ 2 := div_le_div_of_nonneg_left hCk0 hzn h2
  refine ⟨max (64 * Ck * C_holder) (256 * Ck), by have := C_holder_nonneg; positivity, ?_⟩
  intro θ u Gθ hθ hu hGθ0 hGθ b x
  set f := pd b θ
  set v : ℝ × ℝ → ℝ × ℝ := fun y => (pd b (fun z => (u z).1) y, pd b (fun z => (u z).2) y)
  have hf : SP f := hθ.pd b
  have hv : IsSQGVelocity f v := isSQGVelocity_pdw hθ hu [b]
  obtain ⟨hint, hrepr⟩ := Repr.velKernel_repr_centered hf.smooth hf.per hv x
  -- Bound `‖v x‖` by splitting `cell` at `δ = (1 + Hs 3 θ)⁻¹ ∈ (0, 1]`
  set δ : ℝ := (1 + Hs 3 θ)⁻¹
  have hδ0 : 0 < δ := inv_pos.mpr (by linarith [Hs_nonneg 3 θ])
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Hs_nonneg 3 θ])
  have hcell_m : MeasurableSet cell := measurableSet_Icc.prod measurableSet_Icc
  have hS1_m : MeasurableSet {z ∈ cell | ‖z‖ ≤ δ} :=
    hcell_m.inter (measurableSet_le continuous_norm.measurable measurable_const)
  have hS2_m : MeasurableSet {z ∈ cell | δ < ‖z‖} :=
    hcell_m.inter (measurableSet_lt measurable_const continuous_norm.measurable)
  have hsplit_set : cell = {z ∈ cell | ‖z‖ ≤ δ} ∪ {z ∈ cell | δ < ‖z‖} := by
    ext z; simp only [mem_union, mem_ofPred_eq]
    constructor
    · intro hz; rcases le_or_gt ‖z‖ δ with h | h <;> [exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩]
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have hdisj : Disjoint {z ∈ cell | ‖z‖ ≤ δ} {z ∈ cell | δ < ‖z‖} :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.2
  have hnorm_v : ‖v x‖ ≤
      (∫ z in {z ∈ cell | ‖z‖ ≤ δ}, ‖(f (x + z) - f x) • velKernel (-z)‖) +
      (∫ z in {z ∈ cell | δ < ‖z‖}, ‖(f (x + z) - f x) • velKernel (-z)‖) := by
    have heq : v x = (∫ z in {z ∈ cell | ‖z‖ ≤ δ}, (f (x + z) - f x) • velKernel (-z)) +
        (∫ z in {z ∈ cell | δ < ‖z‖}, (f (x + z) - f x) • velKernel (-z)) := by
      rw [hrepr]
      conv_lhs => rw [hsplit_set]
      exact setIntegral_union hdisj hS2_m
        (hint.mono_set (fun _ (h : _ ∈ {z ∈ cell | ‖z‖ ≤ δ}) => h.1))
        (hint.mono_set (fun _ (h : _ ∈ {z ∈ cell | δ < ‖z‖}) => h.1))
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (norm_integral_le_integral_norm _)
      (norm_integral_le_integral_norm _))
  -- Inner integral bound: `≤ 64 * Ck * C_holder`
  have hinner : ∫ z in {z ∈ cell | ‖z‖ ≤ δ}, ‖(f (x + z) - f x) • velKernel (-z)‖ ≤
      64 * Ck * C_holder := by
    have hHs_f : Hs 2 f ≤ Hs 3 θ := Hs_pd_le hθ b 2
    have hpt : ∀ᵐ z ∂(volume.restrict {z ∈ cell | ‖z‖ ≤ δ}),
        ENNReal.ofReal ‖(f (x + z) - f x) • velKernel (-z)‖ ≤
        ENNReal.ofReal (Ck * C_holder * √(Hs 3 θ)) * ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) := by
      have h1 : ∀ᵐ z ∂(volume.restrict {z ∈ cell | ‖z‖ ≤ δ}), z ∈ {z ∈ cell | ‖z‖ ≤ δ} :=
        ae_restrict_mem hS1_m
      have h2 : ∀ᵐ z ∂(volume.restrict {z ∈ cell | ‖z‖ ≤ δ}), z ≠ 0 :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0))
      filter_upwards [h1, h2] with z hz hz0
      rw [← ENNReal.ofReal_mul (by have := C_holder_nonneg; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hf_h : |f (x + z) - f x| ≤ C_holder * √(Hs 3 θ) * √‖z‖ :=
        (abs_sub_le_holder_half hf x z).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hHs_f) C_holder_nonneg)
            (Real.sqrt_nonneg _))
      have hk := hker z hz.1 hz0
      calc |f (x + z) - f x| * ‖velKernel (-z)‖
          ≤ (C_holder * √(Hs 3 θ) * √‖z‖) * (Ck / ‖z‖ ^ 2) :=
            mul_le_mul hf_h hk (norm_nonneg _) (by have := C_holder_nonneg; positivity)
        _ = Ck * C_holder * √(Hs 3 θ) * (√‖z‖ / ‖z‖ ^ 2) := by ring
    have hlint : ∫⁻ z in {z ∈ cell | ‖z‖ ≤ δ}, ENNReal.ofReal ‖(f (x + z) - f x) • velKernel (-z)‖ ≤
        ENNReal.ofReal (64 * Ck * C_holder) := by
      calc ∫⁻ z in {z ∈ cell | ‖z‖ ≤ δ}, ENNReal.ofReal ‖(f (x + z) - f x) • velKernel (-z)‖
          ≤ ∫⁻ z in {z ∈ cell | ‖z‖ ≤ δ},
              ENNReal.ofReal (Ck * C_holder * √(Hs 3 θ)) * ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) :=
            lintegral_mono_ae hpt
        _ = ENNReal.ofReal (Ck * C_holder * √(Hs 3 θ)) *
              ∫⁻ z in {z ∈ cell | ‖z‖ ≤ δ}, ENNReal.ofReal (√‖z‖ / ‖z‖ ^ 2) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (Ck * C_holder * √(Hs 3 θ)) * ENNReal.ofReal (64 * √δ) := by
            have := lintegral_inner_ball_le hδ0; gcongr
        _ = ENNReal.ofReal ((Ck * C_holder * √(Hs 3 θ)) * (64 * √δ)) :=
            (ENNReal.ofReal_mul (by have := C_holder_nonneg; positivity)).symm
        _ ≤ ENNReal.ofReal (64 * Ck * C_holder) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hprod : √(Hs 3 θ) * √δ ≤ 1 := by
              rw [← Real.sqrt_mul (Hs_nonneg 3 θ)]
              refine Real.sqrt_le_one.mpr ?_
              dsimp only [δ]
              rw [← div_eq_mul_inv, div_le_one (by linarith [Hs_nonneg 3 θ])]
              linarith
            calc (Ck * C_holder * √(Hs 3 θ)) * (64 * √δ)
                = (64 * Ck * C_holder) * (√(Hs 3 θ) * √δ) := by ring
              _ ≤ (64 * Ck * C_holder) * 1 :=
                  mul_le_mul_of_nonneg_left hprod (by have := C_holder_nonneg; positivity)
              _ = 64 * Ck * C_holder := mul_one _
    have hint1 := (hint.mono_set (fun _ (h : _ ∈ {z ∈ cell | ‖z‖ ≤ δ}) => h.1)).norm
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hint1.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans
      (by rw [ENNReal.toReal_ofReal (by have := C_holder_nonneg; positivity)])
  -- Outer integral bound: `≤ 256 * Ck * Gθ * (1 + log (1 + Hs 3 θ))`
  have houter : ∫ z in {z ∈ cell | δ < ‖z‖}, ‖(f (x + z) - f x) • velKernel (-z)‖ ≤
      256 * Ck * Gθ * (1 + log (1 + Hs 3 θ)) := by
    have hpt : ∀ᵐ z ∂(volume.restrict {z ∈ cell | δ < ‖z‖}),
        ENNReal.ofReal ‖(f (x + z) - f x) • velKernel (-z)‖ ≤
        ENNReal.ofReal (2 * Gθ * Ck) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) := by
      filter_upwards [ae_restrict_mem hS2_m] with z hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hδ0.trans hz.2)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_smul, Real.norm_eq_abs]
      have hdiff : |f (x + z) - f x| ≤ 2 * Gθ := by
        calc |f (x + z) - f x| ≤ |f (x + z)| + |f x| := abs_sub _ _
          _ ≤ Gθ + Gθ := add_le_add (hGθ b (x + z)) (hGθ b x)
          _ = 2 * Gθ := by ring
      have hk := hker z hz.1 hz0
      calc |f (x + z) - f x| * ‖velKernel (-z)‖
          ≤ (2 * Gθ) * (Ck / ‖z‖ ^ 2) := mul_le_mul hdiff hk (norm_nonneg _) (by positivity)
        _ = 2 * Gθ * Ck * (‖z‖ ^ 2)⁻¹ := by ring
    have hlog_eq : log (1 / δ) = log (1 + Hs 3 θ) := by
      dsimp only [δ]; rw [one_div, inv_inv]
    have hlint : ∫⁻ z in {z ∈ cell | δ < ‖z‖}, ENNReal.ofReal ‖(f (x + z) - f x) • velKernel (-z)‖ ≤
        ENNReal.ofReal (256 * Ck * Gθ * (1 + log (1 + Hs 3 θ))) := by
      calc ∫⁻ z in {z ∈ cell | δ < ‖z‖}, ENNReal.ofReal ‖(f (x + z) - f x) • velKernel (-z)‖
          ≤ ∫⁻ z in {z ∈ cell | δ < ‖z‖},
              ENNReal.ofReal (2 * Gθ * Ck) * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) :=
            lintegral_mono_ae hpt
        _ = ENNReal.ofReal (2 * Gθ * Ck) *
              ∫⁻ z in {z ∈ cell | δ < ‖z‖}, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) :=
            lintegral_const_mul _ (by fun_prop)
        _ ≤ ENNReal.ofReal (2 * Gθ * Ck) * ENNReal.ofReal (128 * (1 + log (1 / δ))) := by
            have := lintegral_outer_annulus_le hδ0 hδ1; gcongr
        _ = ENNReal.ofReal (256 * Ck * Gθ * (1 + log (1 + Hs 3 θ))) := by
            rw [← ENNReal.ofReal_mul (by positivity), hlog_eq]; congr 1; ring
    have hint2 := (hint.mono_set (fun _ (h : _ ∈ {z ∈ cell | δ < ‖z‖}) => h.1)).norm
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hint2.aestronglyMeasurable]
    have hlog_nn : 0 ≤ log (1 + Hs 3 θ) := Real.log_nonneg (by linarith [Hs_nonneg 3 θ])
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  have hlog_nn : 0 ≤ log (1 + Hs 3 θ) := Real.log_nonneg (by linarith [Hs_nonneg 3 θ])
  have hcomb : ‖v x‖ ≤
      max (64 * Ck * C_holder) (256 * Ck) * (1 + Gθ * (1 + log (1 + Hs 3 θ))) := by
    have h1 : 64 * Ck * C_holder ≤ max (64 * Ck * C_holder) (256 * Ck) := le_max_left _ _
    have h2 : 256 * Ck ≤ max (64 * Ck * C_holder) (256 * Ck) := le_max_right _ _
    have hG_nn : 0 ≤ Gθ * (1 + log (1 + Hs 3 θ)) := by positivity
    calc ‖v x‖ ≤ 64 * Ck * C_holder + 256 * Ck * Gθ * (1 + log (1 + Hs 3 θ)) := by linarith
      _ ≤ max (64 * Ck * C_holder) (256 * Ck) * 1 +
            max (64 * Ck * C_holder) (256 * Ck) * (Gθ * (1 + log (1 + Hs 3 θ))) := by
          have := mul_le_mul_of_nonneg_right h2 hG_nn; linarith
      _ = _ := by ring
  exact ⟨(norm_fst_le (v x)).trans hcomb, (norm_snd_le (v x)).trans hcomb⟩

/-! ### Part 5: Brezis–Gallouet Inequality -/

/-- Lattice box cardinality: `((Icc (-M) M) ×ˢ (Icc (-M) M)).card ≤ (2 * M + 1) ^ 2`. -/
private lemma card_int_box (M : ℕ) :
    ((Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)).card : ℝ) ≤
      (2 * (M : ℝ) + 1) ^ 2 := by
  rw [Finset.card_product, Int.card_Icc]
  have h : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [h]; push_cast; ring_nf; rfl

/-- **Brezis–Gallouet logarithmic Sobolev inequality on `𝕋²`**:
`|f z| ≤ C_BG * (1 + √(Hs 1 f) * √(1 + log (1 + Hs 2 f)))`. -/
theorem brezis_gallouet :
    ∃ C_BG : ℝ, 0 ≤ C_BG ∧ ∀ {f : ℝ × ℝ → ℝ}, SP f → ∀ z : ℝ × ℝ,
      |f z| ≤ C_BG * (1 + √(Hs 1 f) * √(1 + log (1 + Hs 2 f))) := by
  refine ⟨max (√(50 * 3 * ((2 * π) ^ 2 : ℝ)⁻¹)) (1 + √(200 * ((2 * π) ^ 2 : ℝ)⁻¹)),
    by positivity, ?_⟩
  intro f hf z
  have hsum := hf.summable_fourierCoeff
  have hpt := norm_le_tsum_norm_fourierCoeff hf.continuous_ofReal hf.per.ofReal hsum z
  rw [Complex.norm_real, Real.norm_eq_abs] at hpt
  set R : ℝ := √(1 + Hs 2 f)
  have hR1 : 1 ≤ R := Real.one_le_sqrt.mpr (by linarith [Hs_nonneg 2 f])
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
  -- Split `ℤ × ℤ` into `{0}`, `Mid = {1 ≤ max |k₁| |k₂| ≤ M₀}`, `High = {M₀ < max |k₁| |k₂|}`
  let M₀ : ℕ := Nat.floor R + 1
  have hM0_ge : R ≤ (M₀ : ℝ) := by
    dsimp only [M₀]; push_cast; exact (Nat.lt_floor_add_one R).le
  have hM0_le : (M₀ : ℝ) ≤ 2 * R := by
    dsimp only [M₀]; push_cast
    have := Nat.floor_le hRpos.le
    linarith
  let boxM : Finset (ℤ × ℤ) := Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ) ×ˢ Finset.Icc (-(M₀ : ℤ)) (M₀ : ℤ)
  have hmem_box : ∀ k : ℤ × ℤ, k ∈ boxM ↔ max k.1.natAbs k.2.natAbs ≤ M₀ := by
    intro ⟨a, b⟩
    simp only [boxM, Finset.mem_product, Finset.mem_Icc, max_le_iff]
    omega
  -- Split `∑' k, ‖f̂(k)‖ = ‖f̂(0)‖ + ∑_{k ∈ boxM \ {0}} ‖f̂(k)‖ + ∑'_{k ∉ boxM} ‖f̂(k)‖`
  have hsplit : ∑' k : ℤ × ℤ, ‖fourierCoeff (fun y => (f y : ℂ)) k‖ =
      ‖fourierCoeff (fun y => (f y : ℂ)) 0‖ +
      (∑ k ∈ boxM.erase 0, ‖fourierCoeff (fun y => (f y : ℂ)) k‖) +
      ∑' k : ℤ × ℤ, if k ∈ boxM then 0 else ‖fourierCoeff (fun y => (f y : ℂ)) k‖ := by
    have h1 := hsum.sum_add_tsum_compl (s := boxM)
    have h0mem : (0 : ℤ × ℤ) ∈ boxM := (hmem_box 0).mpr (by simp)
    have h2 : ∑ k ∈ boxM, ‖fourierCoeff (fun y => (f y : ℂ)) k‖ =
        ‖fourierCoeff (fun y => (f y : ℂ)) 0‖ +
        ∑ k ∈ boxM.erase 0, ‖fourierCoeff (fun y => (f y : ℂ)) k‖ :=
      (Finset.add_sum_erase _ _ h0mem).symm
    have h3 : ∑' k : ↑(boxM : Set (ℤ × ℤ))ᶜ, ‖fourierCoeff (fun y => (f y : ℂ)) k.1‖ =
        ∑' k : ℤ × ℤ, if k ∈ boxM then 0 else ‖fourierCoeff (fun y => (f y : ℂ)) k‖ := by
      rw [← tsum_subtype_eq_of_support_subset (s := (boxM : Set (ℤ × ℤ))ᶜ)]
      · refine tsum_congr fun k => ?_; have hk : k.1 ∉ boxM := k.2; simp [hk]
      · intro k hk; simp only [Function.mem_support, ne_eq] at hk
        intro hmem; simp only [Finset.mem_coe] at hmem; simp [hmem] at hk
    rw [← h1, h2, h3]
  have h0_bd : ‖fourierCoeff (fun y => (f y : ℂ)) 0‖ ≤ √(Hs 1 f) := by
    have h1 : ‖fourierCoeff (fun y => (f y : ℂ)) 0‖ ^ 2 ≤ ((2 * π) ^ 2 : ℝ)⁻¹ * N2 f := by
      have := hf.parseval.summable.le_tsum (0 : ℤ × ℤ) (fun _ _ => sq_nonneg _)
      rwa [hf.parseval.tsum_eq] at this
    have hπ1 : ((2 * π) ^ 2 : ℝ)⁻¹ ≤ 1 := by
      have : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [pi_gt_three]
      exact inv_le_one_of_one_le₀ this
    have hsq : ‖fourierCoeff (fun y => (f y : ℂ)) 0‖ ^ 2 ≤ Hs 1 f :=
      h1.trans ((mul_le_of_le_one_left (N2_nonneg f) hπ1).trans (N2_le_Hs 1 f))
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  -- Parseval `H¹` and `H²` weighted Fourier sums
  have hH1_sum : ∑' k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) *
      ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 ≤ ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 1 f := by
    have hp1 := (hf.pd true).parseval
    have hp2 := (hf.pd false).parseval
    have heq1 : ∀ k : ℤ × ℤ, ‖fourierCoeff (fun y => (pd true f y : ℂ)) k‖ ^ 2 =
        (k.1 : ℝ) ^ 2 * ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 := by
      intro k; rw [fourierCoeff_pd hf true, norm_mul, norm_mul, Complex.norm_I, one_mul,
        kd, Bool.cond_true, Complex.norm_intCast, mul_pow, sq_abs]
    have heq2 : ∀ k : ℤ × ℤ, ‖fourierCoeff (fun y => (pd false f y : ℂ)) k‖ ^ 2 =
        (k.2 : ℝ) ^ 2 * ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 := by
      intro k; rw [fourierCoeff_pd hf false, norm_mul, norm_mul, Complex.norm_I, one_mul,
        kd, Bool.cond_false, Complex.norm_intCast, mul_pow, sq_abs]
    have hadd := hp1.add hp2
    have hsum_eq : ∑' k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) *
        ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 =
        ((2 * π) ^ 2 : ℝ)⁻¹ * (N2 (pd true f) + N2 (pd false f)) := by
      rw [mul_add, ← hadd.tsum_eq]
      congr 1; funext k; rw [heq1, heq2]; ring
    rw [hsum_eq]
    have hsub : ({[true], [false]} : Finset (List Bool)) ⊆ words 1 := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> exact mem_words.mpr (by simp)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => N2 (pdw w f)) hsub
      (fun _ _ _ => N2_nonneg _)
    rw [Finset.sum_insert (by simp), Finset.sum_singleton] at hle
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hH1_summable : Summable fun k : ℤ × ℤ =>
      ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 := by
    have hadd := (hf.pd true).parseval.summable.add (hf.pd false).parseval.summable
    refine hadd.congr fun k => ?_
    rw [fourierCoeff_pd hf true, fourierCoeff_pd hf false]
    simp only [kd, Bool.cond_true, Bool.cond_false, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast, mul_pow, sq_abs]; ring
  have hH2_sum : ∑' k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 *
      ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 ≤ 3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f := by
    have hlap := hf.lap.parseval
    have hle : ∀ k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 *
        ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 ≤
        ‖fourierCoeff (fun y => (SQG.lap f y : ℂ)) k‖ ^ 2 := by
      intro k
      rw [fourierCoeff_lap hf, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hsm : Summable fun k : ℤ × ℤ =>
        ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 * ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hle hlap.summable
    have hlap_le : N2 (SQG.lap f) ≤ 3 * Hs 2 f := by
      have h4 : N2 (SQG.lap f) ≤
          3 * (N2 f + N2 (pdw [true, true] f) + N2 (pdw [false, false] f)) := by
        unfold N2
        have c1 := hf.continuous; have c2 := (hf.pdw [true, true]).continuous
        have c3 := (hf.pdw [false, false]).continuous
        rw [← integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
          ← integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
          ← integral_const_mul]
        refine setIntegral_Q_mono (by have := hf.lap.continuous; fun_prop) (by fun_prop) fun y => ?_
        unfold SQG.lap
        nlinarith [sq_nonneg (f y + pdw [true, true] f y),
          sq_nonneg (f y + pdw [false, false] f y),
          sq_nonneg (pdw [true, true] f y - pdw [false, false] f y)]
      have hsub : ({[], [true, true], [false, false]} : Finset (List Bool)) ⊆ words 2 := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> exact mem_words.mpr (by simp)
      have hsum3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => N2 (pdw w f)) hsub
        (fun _ _ _ => N2_nonneg _)
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at hsum3
      have hHs2 : N2 f + N2 (pdw [true, true] f) + N2 (pdw [false, false] f) ≤ Hs 2 f := by
        unfold Hs; simp only [pdw_nil] at hsum3; linarith
      linarith
    calc ∑' k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 *
          ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2
        ≤ ∑' k, ‖fourierCoeff (fun y => (SQG.lap f y : ℂ)) k‖ ^ 2 :=
          hsm.tsum_le_tsum hle hlap.summable
      _ = ((2 * π) ^ 2 : ℝ)⁻¹ * N2 (SQG.lap f) := hlap.tsum_eq
      _ ≤ 3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f := by
          have := mul_le_mul_of_nonneg_left hlap_le (by positivity : (0 : ℝ) ≤ ((2 * π) ^ 2 : ℝ)⁻¹)
          linarith
  -- Term 1 (Mid): `∑_{k ∈ boxM.erase 0} ‖f̂(k)‖ ≤ √(200 * (2π)⁻² * (1 + log(1 + Hs 2 f)) * Hs 1 f)`
  have hmid_weight : ∑ k ∈ boxM.erase 0, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ ≤
      200 * (1 + log (1 + Hs 2 f)) := by
    let J : ℕ := Nat.ceil (log (2 * R) / log 2) + 1
    have hlog2 : (0 : ℝ) < log 2 := Real.log_pos one_lt_two
    have h2J : (M₀ : ℝ) < (2 : ℝ) ^ J := by
      have h1 : log (2 * R) / log 2 ≤ (J : ℝ) := by
        dsimp only [J]; push_cast; linarith [Nat.le_ceil (log (2 * R) / log 2)]
      have h2 : log (2 * R) ≤ (J : ℝ) * log 2 := (div_le_iff₀ hlog2).mp h1
      have h3 := Real.exp_le_exp.mpr h2
      rw [Real.exp_log (by positivity), mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num)] at h3
      have hJ_lt : (M₀ : ℝ) < (2 : ℝ) ^ J := by
        have hceil : log (2 * R) / log 2 < (J : ℝ) := by
          dsimp only [J]; push_cast; linarith [Nat.le_ceil (log (2 * R) / log 2)]
        have hlt2 : log (2 * R) < (J : ℝ) * log 2 := (div_lt_iff₀ hlog2).mp hceil
        have hlt3 := Real.exp_lt_exp.mpr hlt2
        rw [Real.exp_log (by positivity), mul_comm, Real.exp_natCast_mul,
          Real.exp_log (by norm_num)] at hlt3
        linarith
      exact hJ_lt
    let S : ℕ → Finset (ℤ × ℤ) := fun j =>
      (Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ) ×ˢ
        Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)).filter
        (fun k => 2 ^ j ≤ max k.1.natAbs k.2.natAbs)
    have hcover : boxM.erase 0 ⊆ (Finset.range J).biUnion S := by
      intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hkm : max k.1.natAbs k.2.natAbs ≤ M₀ := (hmem_box k).mp (Finset.mem_erase.mp hk).2
      have hpos : 1 ≤ max k.1.natAbs k.2.natAbs := by
        by_contra h0; push Not at h0
        have h1 : k.1.natAbs = 0 := by omega
        have h2 : k.2.natAbs = 0 := by omega
        exact hk0 (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
      have hlt2J : max k.1.natAbs k.2.natAbs < 2 ^ J := by
        have h1 : ((max k.1.natAbs k.2.natAbs : ℕ) : ℝ) < ((2 ^ J : ℕ) : ℝ) := by
          simpa using (Nat.cast_le.mpr hkm).trans_lt h2J
        exact_mod_cast h1
      have hex : ∃ j : ℕ, max k.1.natAbs k.2.natAbs < 2 ^ (j + 1) :=
        ⟨J, hlt2J.trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self J))⟩
      classical
      let j := Nat.find hex
      have hj_lt : max k.1.natAbs k.2.natAbs < 2 ^ (j + 1) := Nat.find_spec hex
      have hj_J : j < J := by
        by_contra hge; push Not at hge
        have hJpos : 0 < J := by dsimp [J]; omega
        have hprev : max k.1.natAbs k.2.natAbs < 2 ^ ((J - 1) + 1) := by
          rw [Nat.sub_add_cancel hJpos]; exact hlt2J
        exact Nat.find_min hex (by omega : J - 1 < j) hprev
      have hj_ge : 2 ^ j ≤ max k.1.natAbs k.2.natAbs := by
        cases hj_eq : j with
        | zero => simpa using hpos
        | succ m =>
          by_contra hlt; push Not at hlt
          exact Nat.find_min hex (by omega : m < j) hlt
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_J, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have h1 : k.1.natAbs ≤ 2 ^ (j + 1) := (le_max_left _ _).trans hj_lt.le
      have h2 : k.2.natAbs ≤ 2 ^ (j + 1) := (le_max_right _ _).trans hj_lt.le
      have hbound_int : ∀ (a : ℤ) (B : ℕ), a.natAbs ≤ B → -(B : ℤ) ≤ a ∧ a ≤ (B : ℤ) :=
        fun a B h => ⟨by omega, by omega⟩
      have hb1 := hbound_int k.1 (2 ^ (j + 1)) h1
      have hb2 := hbound_int k.2 (2 ^ (j + 1)) h2
      push_cast at hb1 hb2
      exact ⟨⟨hb1, hb2⟩, hj_ge⟩
    have hshell : ∀ j : ℕ, ∑ k ∈ S j, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ ≤ 25 := by
      intro j
      have hterm : ∀ k ∈ S j, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ ^ 2 := by
        intro k hk
        have hge : 2 ^ j ≤ max k.1.natAbs k.2.natAbs := (Finset.mem_filter.mp hk).2
        have hgeR : (2 : ℝ) ^ j ≤ max |(k.1 : ℝ)| |(k.2 : ℝ)| := by
          have h1 : ((2 ^ j : ℕ) : ℝ) ≤ ((max k.1.natAbs k.2.natAbs : ℕ) : ℝ) := Nat.cast_le.mpr hge
          rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_max, int_natAbs_cast_real,
            int_natAbs_cast_real] at h1
          exact h1
        have hsq : ((2 : ℝ) ^ j) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
          rcases le_total |(k.1 : ℝ)| |(k.2 : ℝ)| with h | h
          · rw [max_eq_right h] at hgeR
            have h1 := pow_le_pow_left₀ (by positivity) hgeR 2
            rw [sq_abs] at h1; nlinarith [sq_nonneg (k.1 : ℝ)]
          · rw [max_eq_left h] at hgeR
            have h1 := pow_le_pow_left₀ (by positivity) hgeR 2
            rw [sq_abs] at h1; nlinarith [sq_nonneg (k.2 : ℝ)]
        rw [inv_pow]
        exact inv_anti₀ (by positivity) hsq
      have hcard : ((S j).card : ℝ) ≤ 25 * ((2 : ℝ) ^ j) ^ 2 := by
        have h1 : (S j).card ≤ (Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ) ×ˢ
            Finset.Icc (-(2 ^ (j + 1) : ℤ)) (2 ^ (j + 1) : ℤ)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 := card_int_box (2 ^ (j + 1))
        have h3 : (2 * ((2 ^ (j + 1) : ℕ) : ℝ) + 1) ≤ 5 * (2 : ℝ) ^ j := by
          push_cast; rw [pow_succ]
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          linarith
        calc ((S j).card : ℝ) ≤ (2 * ((2 ^ (j + 1) : ℕ) : ℝ) + 1) ^ 2 :=
              (Nat.cast_le.mpr h1).trans (by simpa using h2)
          _ ≤ (5 * (2 : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
          _ = 25 * ((2 : ℝ) ^ j) ^ 2 := by ring
      calc ∑ k ∈ S j, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹
          ≤ ∑ _k ∈ S j, ((2 : ℝ) ^ j)⁻¹ ^ 2 := Finset.sum_le_sum hterm
        _ = ((S j).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (25 * ((2 : ℝ) ^ j) ^ 2) * ((2 : ℝ) ^ j)⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 25 := by rw [inv_pow]; field_simp
    have hJ_le : (J : ℝ) ≤ 8 * (1 + log (1 + Hs 2 f)) := by
      have hlogR : log (2 * R) = log 2 + log (1 + Hs 2 f) / 2 := by
        rw [Real.log_mul (by norm_num) hRpos.ne', Real.log_sqrt (by linarith [Hs_nonneg 2 f])]
      have hlog2_ge : (1 / 2 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      have hlog_nn : 0 ≤ log (1 + Hs 2 f) := Real.log_nonneg (by linarith [Hs_nonneg 2 f])
      have hdiv : log (2 * R) / log 2 ≤ 1 + log (1 + Hs 2 f) := by
        rw [hlogR, add_div, div_self hlog2.ne']
        have : log (1 + Hs 2 f) / 2 / log 2 ≤ log (1 + Hs 2 f) := by
          rw [div_le_iff₀ hlog2]; nlinarith
        linarith
      have hceil : (Nat.ceil (log (2 * R) / log 2) : ℝ) ≤ log (2 * R) / log 2 + 1 :=
        (Nat.ceil_lt_add_one (by rw [hlogR]; positivity)).le
      dsimp only [J]; push_cast; linarith
    calc ∑ k ∈ boxM.erase 0, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹
        ≤ ∑ k ∈ (Finset.range J).biUnion S, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ ≤ ∑ j ∈ Finset.range J, ∑ k ∈ S j, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ :=
          finset_sum_biUnion_range_le S (fun _ => by positivity) J
      _ ≤ ∑ _j ∈ Finset.range J, (25 : ℝ) := Finset.sum_le_sum fun j _ => hshell j
      _ = (J : ℝ) * 25 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 200 * (1 + log (1 + Hs 2 f)) := by linarith
  have hmid_bd : ∑ k ∈ boxM.erase 0, ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ≤
      √(200 * ((2 * π) ^ 2 : ℝ)⁻¹) * √(Hs 1 f) * √(1 + log (1 + Hs 2 f)) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (boxM.erase 0)
      (fun k => (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2))⁻¹)
      (fun k => √((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖)
    have hlhs : ∑ k ∈ boxM.erase 0,
        (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2))⁻¹ *
          (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖) =
        ∑ k ∈ boxM.erase 0, ‖fourierCoeff (fun y => (f y : ℂ)) k‖ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hpos : 0 < (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
        by_cases h1 : k.1 = 0
        · have h2 : k.2 ≠ 0 := fun h2 => hk0 (Prod.ext h1 h2)
          have h2r : (k.2 : ℝ) ≠ 0 := by exact_mod_cast h2
          positivity
        · have h1r : (k.1 : ℝ) ≠ 0 := by exact_mod_cast h1
          positivity
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_mul]
    rw [hlhs] at hcs
    have hr1 : ∑ k ∈ boxM.erase 0, ((√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2))⁻¹) ^ 2 ≤
        200 * (1 + log (1 + Hs 2 f)) := by
      calc _ = ∑ k ∈ boxM.erase 0, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [inv_pow, Real.sq_sqrt (by positivity)]
        _ ≤ 200 * (1 + log (1 + Hs 2 f)) := hmid_weight
    have hr2 : ∑ k ∈ boxM.erase 0,
        (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖) ^ 2 ≤
        ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 1 f := by
      calc _ = ∑ k ∈ boxM.erase 0, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) *
            ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_pow, Real.sq_sqrt (by positivity)]
        _ ≤ ∑' k : ℤ × ℤ, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) *
            ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 :=
          hH1_summable.sum_le_tsum _ (fun _ _ => by positivity)
        _ ≤ ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 1 f := hH1_sum
    have hlog_nn : 0 ≤ log (1 + Hs 2 f) := Real.log_nonneg (by linarith [Hs_nonneg 2 f])
    have hsq : (∑ k ∈ boxM.erase 0, ‖fourierCoeff (fun y => (f y : ℂ)) k‖) ^ 2 ≤
        (√(200 * ((2 * π) ^ 2 : ℝ)⁻¹) * √(Hs 1 f) * √(1 + log (1 + Hs 2 f))) ^ 2 := by
      calc (∑ k ∈ boxM.erase 0, ‖fourierCoeff (fun y => (f y : ℂ)) k‖) ^ 2
          ≤ (200 * (1 + log (1 + Hs 2 f))) * (((2 * π) ^ 2 : ℝ)⁻¹ * Hs 1 f) :=
            hcs.trans (mul_le_mul hr1 hr2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
        _ = (200 * ((2 * π) ^ 2 : ℝ)⁻¹) * Hs 1 f * (1 + log (1 + Hs 2 f)) := by ring
        _ = (√(200 * ((2 * π) ^ 2 : ℝ)⁻¹) * √(Hs 1 f) * √(1 + log (1 + Hs 2 f))) ^ 2 := by
            have h1 : (√(200 * ((2 * π) ^ 2 : ℝ)⁻¹) * √(Hs 1 f) * √(1 + log (1 + Hs 2 f))) ^ 2 =
                √(200 * ((2 * π) ^ 2 : ℝ)⁻¹) ^ 2 * √(Hs 1 f) ^ 2 * √(1 + log (1 + Hs 2 f)) ^ 2 := by ring
            rw [h1, Real.sq_sqrt (by positivity), Real.sq_sqrt (Hs_nonneg 1 f),
              Real.sq_sqrt (by linarith)]
    have hnn1 : 0 ≤ ∑ k ∈ boxM.erase 0, ‖fourierCoeff (fun y => (f y : ℂ)) k‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnn2 : 0 ≤ √(200 * ((2 * π) ^ 2 : ℝ)⁻¹) * √(Hs 1 f) * √(1 + log (1 + Hs 2 f)) := by
      positivity
    nlinarith only [hsq, hnn1, hnn2]
  -- Term 2 (High): `∑'_{k ∉ boxM} ‖f̂(k)‖ ≤ √(50 * 3 * (2π)⁻²)`
  have hhigh_weight : Summable (fun k : ℤ × ℤ =>
        if k ∈ boxM then (0 : ℝ) else (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹) ∧
      (∑' k : ℤ × ℤ, if k ∈ boxM then (0 : ℝ) else (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹) ≤
        50 / (1 + Hs 2 f) := by
    have hsumm : Summable fun k : ℤ × ℤ =>
        if k ∈ boxM then (0 : ℝ) else (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹ := by
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
        (summable_wgt_sq.mul_left 4)
      split_ifs with hk
      · positivity
      · have hgt : M₀ < max k.1.natAbs k.2.natAbs := by
          have := (hmem_box k).not.mp hk; omega
        have hk_ge1 : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
          have : 1 ≤ k.1.natAbs ∨ 1 ≤ k.2.natAbs := by omega
          rcases this with h | h
          · have h1 : (1 : ℝ) ≤ |(k.1 : ℝ)| := by
              rw [← int_natAbs_cast_real]; exact_mod_cast h
            have h2 : (1 : ℝ) ≤ (k.1 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
            nlinarith [sq_nonneg (k.2 : ℝ)]
          · have h1 : (1 : ℝ) ≤ |(k.2 : ℝ)| := by
              rw [← int_natAbs_cast_real]; exact_mod_cast h
            have h2 : (1 : ℝ) ≤ (k.2 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
            nlinarith [sq_nonneg (k.1 : ℝ)]
        have h2 : 1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 ≤ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) := by
          linarith
        have h3 := pow_le_pow_left₀ (by positivity) h2 2
        unfold wgt; rw [one_div, inv_pow, ← div_eq_mul_inv]
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have h4 : (4 : ℝ) * (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹ *
            (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 =
            4 * (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 / ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by ring
        have h5 : (1 : ℝ) ≤ 4 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 /
            (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by
          rw [one_le_div (by positivity)]; linarith
        have hpos1 : (0 : ℝ) < (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by positivity
        have hpos2 : (0 : ℝ) < ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by positivity
        rw [div_eq_mul_inv, mul_comm, ← mul_assoc]
        calc 1 ≤ 4 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 /
              (1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := h5
          _ = ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 * 4 *
              ((1 + (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹ := by field_simp
    refine ⟨hsumm, hsumm.tsum_le_of_sum_le fun F => ?_⟩
    -- Bound any finite subset `F` by dyadic shells `T j = {2^j M₀ ≤ max |k₁| |k₂| < 2^{j+1} M₀}`
    let Kmax : ℕ := F.sup (fun k => max k.1.natAbs k.2.natAbs)
    let J : ℕ := Kmax + 1
    let T : ℕ → Finset (ℤ × ℤ) := fun j =>
      (Finset.Icc (-(2 ^ (j + 1) * M₀ : ℤ)) (2 ^ (j + 1) * M₀ : ℤ) ×ˢ
        Finset.Icc (-(2 ^ (j + 1) * M₀ : ℤ)) (2 ^ (j + 1) * M₀ : ℤ)).filter
        (fun k => 2 ^ j * M₀ ≤ max k.1.natAbs k.2.natAbs)
    have hcover : F.filter (fun k => k ∉ boxM) ⊆ (Finset.range J).biUnion T := by
      intro k hk
      have hkF : k ∈ F := (Finset.mem_filter.mp hk).1
      have hkm : M₀ < max k.1.natAbs k.2.natAbs := by
        have := (hmem_box k).not.mp (Finset.mem_filter.mp hk).2; omega
      have hkle : max k.1.natAbs k.2.natAbs ≤ Kmax := Finset.le_sup (f := fun k : ℤ × ℤ => max k.1.natAbs k.2.natAbs) hkF
      have hM0_pos : 0 < M₀ := by dsimp [M₀]; omega
      have hlt2J : max k.1.natAbs k.2.natAbs < 2 ^ J * M₀ := by
        have h1 : J < 2 ^ J := Nat.lt_two_pow_self
        have h2 : Kmax < 2 ^ J := lt_of_lt_of_le (Nat.lt_succ_self Kmax) h1.le
        calc max k.1.natAbs k.2.natAbs ≤ Kmax := hkle
          _ < 2 ^ J := h2
          _ ≤ 2 ^ J * M₀ := Nat.le_mul_of_pos_right _ hM0_pos
      have hex : ∃ j : ℕ, max k.1.natAbs k.2.natAbs < 2 ^ (j + 1) * M₀ :=
        ⟨J, hlt2J.trans (Nat.mul_lt_mul_of_pos_right
          (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self J)) hM0_pos)⟩
      classical
      let j := Nat.find hex
      have hj_lt : max k.1.natAbs k.2.natAbs < 2 ^ (j + 1) * M₀ := Nat.find_spec hex
      have hj_J : j < J := by
        by_contra hge; push Not at hge
        have hJpos : 0 < J := by dsimp [J]; omega
        have hprev : max k.1.natAbs k.2.natAbs < 2 ^ ((J - 1) + 1) * M₀ := by
          rw [Nat.sub_add_cancel hJpos]; exact hlt2J
        exact Nat.find_min hex (by omega : J - 1 < j) hprev
      have hj_ge : 2 ^ j * M₀ ≤ max k.1.natAbs k.2.natAbs := by
        cases hj_eq : j with
        | zero => simpa using hkm.le
        | succ m =>
          by_contra hlt; push Not at hlt
          exact Nat.find_min hex (by omega : m < j) hlt
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_J, ?_⟩
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have h1 : k.1.natAbs ≤ 2 ^ (j + 1) * M₀ := (le_max_left _ _).trans hj_lt.le
      have h2 : k.2.natAbs ≤ 2 ^ (j + 1) * M₀ := (le_max_right _ _).trans hj_lt.le
      have hbound_int : ∀ (a : ℤ) (B : ℕ), a.natAbs ≤ B → -(B : ℤ) ≤ a ∧ a ≤ (B : ℤ) :=
        fun a B h => ⟨by omega, by omega⟩
      have hb1 := hbound_int k.1 (2 ^ (j + 1) * M₀) h1
      have hb2 := hbound_int k.2 (2 ^ (j + 1) * M₀) h2
      push_cast at hb1 hb2
      exact ⟨⟨hb1, hb2⟩, hj_ge⟩
    have hshell : ∀ j : ℕ, ∑ k ∈ T j, (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹ ≤
        25 * (1 / 4 : ℝ) ^ j / (M₀ : ℝ) ^ 2 := by
      intro j
      have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := lt_of_lt_of_le hRpos hM0_ge
      have hterm : ∀ k ∈ T j,
          (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹ ≤ (((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 4)⁻¹ := by
        intro k hk
        have hge : 2 ^ j * M₀ ≤ max k.1.natAbs k.2.natAbs := (Finset.mem_filter.mp hk).2
        have hgeR : (2 : ℝ) ^ j * (M₀ : ℝ) ≤ max |(k.1 : ℝ)| |(k.2 : ℝ)| := by
          have h1 : ((2 ^ j * M₀ : ℕ) : ℝ) ≤ ((max k.1.natAbs k.2.natAbs : ℕ) : ℝ) :=
            Nat.cast_le.mpr hge
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_max, int_natAbs_cast_real,
            int_natAbs_cast_real] at h1
          exact h1
        have hsq : ((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 2 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
          rcases le_total |(k.1 : ℝ)| |(k.2 : ℝ)| with h | h
          · rw [max_eq_right h] at hgeR
            have h1 := pow_le_pow_left₀ (by positivity) hgeR 2
            rw [sq_abs] at h1; nlinarith [sq_nonneg (k.1 : ℝ)]
          · rw [max_eq_left h] at hgeR
            have h1 := pow_le_pow_left₀ (by positivity) hgeR 2
            rw [sq_abs] at h1; nlinarith [sq_nonneg (k.2 : ℝ)]
        have h4 : ((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 4 ≤ ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := by
          calc ((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 4 = (((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 2) ^ 2 := by ring
            _ ≤ ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsq 2
        exact inv_anti₀ (by positivity) h4
      have hcard : ((T j).card : ℝ) ≤ 25 * ((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 2 := by
        have h1 : (T j).card ≤ (Finset.Icc (-(2 ^ (j + 1) * M₀ : ℤ)) (2 ^ (j + 1) * M₀ : ℤ) ×ˢ
            Finset.Icc (-(2 ^ (j + 1) * M₀ : ℤ)) (2 ^ (j + 1) * M₀ : ℤ)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h2 := card_int_box (2 ^ (j + 1) * M₀)
        have h3 : 2 * ((2 ^ (j + 1) * M₀ : ℕ) : ℝ) + 1 ≤ 5 * ((2 : ℝ) ^ j * (M₀ : ℝ)) := by
          push_cast; rw [pow_succ]
          have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j * (M₀ : ℝ) :=
            one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hR1.trans hM0_ge)
          linarith
        calc ((T j).card : ℝ) ≤ (2 * ((2 ^ (j + 1) * M₀ : ℕ) : ℝ) + 1) ^ 2 :=
              (Nat.cast_le.mpr h1).trans (by simpa using h2)
          _ ≤ (5 * ((2 : ℝ) ^ j * (M₀ : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
          _ = 25 * ((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 2 := by ring
      calc ∑ k ∈ T j, (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹
          ≤ ∑ _k ∈ T j, (((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 4)⁻¹ := Finset.sum_le_sum hterm
        _ = ((T j).card : ℝ) * (((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 4)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (25 * ((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 2) * (((2 : ℝ) ^ j * (M₀ : ℝ)) ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 25 * (1 / 4 : ℝ) ^ j / (M₀ : ℝ) ^ 2 := by
            have h2ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
            have hMne : (M₀ : ℝ) ≠ 0 := hM0_pos.ne'
            have h4eq : (1 / 4 : ℝ) ^ j = (((2 : ℝ) ^ j) ^ 2)⁻¹ := by
              rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul, mul_comm 2 j,
                pow_mul]
            rw [h4eq]
            field_simp
    have hgeom : ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j ≤ 2 := by
      have h1 := geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1) J
      rw [h1]
      have h2 : ((1 / 4 : ℝ) ^ J - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ J) := by ring
      rw [h2]
      have hnn : 0 ≤ (1 / 4 : ℝ) ^ J := by positivity
      linarith
    have hM0_sq : 1 + Hs 2 f ≤ (M₀ : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ hRpos.le hM0_ge 2
      rwa [Real.sq_sqrt (by linarith [Hs_nonneg 2 f])] at h1
    calc ∑ k ∈ F, (if k ∈ boxM then (0 : ℝ) else (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹)
        = ∑ k ∈ F.filter (fun k => k ∉ boxM), (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹ := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> simp
      _ ≤ ∑ k ∈ (Finset.range J).biUnion T, (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ ≤ ∑ j ∈ Finset.range J, ∑ k ∈ T j, (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹ :=
          finset_sum_biUnion_range_le T (fun _ => by positivity) J
      _ ≤ ∑ j ∈ Finset.range J, (25 * (1 / 4 : ℝ) ^ j / (M₀ : ℝ) ^ 2) :=
          Finset.sum_le_sum fun j _ => hshell j
      _ = (25 / (M₀ : ℝ) ^ 2) * ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (25 / (M₀ : ℝ) ^ 2) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 50 / (M₀ : ℝ) ^ 2 := by ring
      _ ≤ 50 / (1 + Hs 2 f) := div_le_div_of_nonneg_left (by norm_num) (by linarith [Hs_nonneg 2 f]) hM0_sq
  have hhigh_bd : (∑' k : ℤ × ℤ, if k ∈ boxM then 0 else ‖fourierCoeff (fun y => (f y : ℂ)) k‖) ≤
      √(50 * 3 * ((2 * π) ^ 2 : ℝ)⁻¹) := by
    set a : ℤ × ℤ → ℝ := fun k =>
      if k ∈ boxM then 0 else ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹
    set b : ℤ × ℤ → ℝ := fun k =>
      ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) * ‖fourierCoeff (fun y => (f y : ℂ)) k‖
    have hsa : Summable fun k => a k ^ 2 := by
      refine hhigh_weight.1.congr fun k => ?_
      dsimp only [a]; split_ifs <;> simp [inv_pow]
    have hsb : Summable fun k => b k ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) hf.lap.parseval.summable
      dsimp only [b]; rw [fourierCoeff_lap hf, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _)
    have hcs := tsum_mul_sq_le (fun k => by dsimp only [a]; split_ifs <;> positivity)
      (fun _ => by dsimp only [b]; positivity) hsa hsb
    have hab : ∀ k : ℤ × ℤ,
        (if k ∈ boxM then (0 : ℝ) else ‖fourierCoeff (fun y => (f y : ℂ)) k‖) = a k * b k := by
      intro k
      dsimp only [a, b]
      split_ifs with hk
      · simp
      · have hk0 : k ≠ 0 := fun h0 => hk (h0 ▸ (hmem_box 0).mpr (by simp))
        have hpos : 0 < (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
          by_cases h1 : k.1 = 0
          · have h2 : k.2 ≠ 0 := fun h2 => hk0 (Prod.ext h1 h2)
            have h2r : (k.2 : ℝ) ≠ 0 := by exact_mod_cast h2
            positivity
          · have h1r : (k.1 : ℝ) ≠ 0 := by exact_mod_cast h1
            positivity
        rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    simp_rw [hab]
    have ha_le : ∑' k, a k ^ 2 ≤ 50 / (1 + Hs 2 f) := by
      calc ∑' k, a k ^ 2 = ∑' k, (if k ∈ boxM then (0 : ℝ) else (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2)⁻¹) := by
            congr 1; funext k; dsimp only [a]; split_ifs <;> simp [inv_pow]
        _ ≤ 50 / (1 + Hs 2 f) := hhigh_weight.2
    have hb_le : ∑' k, b k ^ 2 ≤ 3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f := by
      calc ∑' k, b k ^ 2 = ∑' k, ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) ^ 2 *
            ‖fourierCoeff (fun y => (f y : ℂ)) k‖ ^ 2 := by
            congr 1; funext k; dsimp only [b]; rw [mul_pow]
        _ ≤ 3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f := hH2_sum
    have hsq : (∑' k, a k * b k) ^ 2 ≤ 50 * 3 * ((2 * π) ^ 2 : ℝ)⁻¹ := by
      calc (∑' k, a k * b k) ^ 2
          ≤ (∑' k, a k ^ 2) * (∑' k, b k ^ 2) := hcs.2
        _ ≤ (50 / (1 + Hs 2 f)) * (3 * ((2 * π) ^ 2 : ℝ)⁻¹ * Hs 2 f) :=
            mul_le_mul ha_le hb_le (tsum_nonneg fun _ => sq_nonneg _)
              (div_nonneg (by norm_num) (by linarith [Hs_nonneg 2 f]))
        _ = (50 * 3 * ((2 * π) ^ 2 : ℝ)⁻¹) * (Hs 2 f / (1 + Hs 2 f)) := by ring
        _ ≤ (50 * 3 * ((2 * π) ^ 2 : ℝ)⁻¹) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_one (by linarith [Hs_nonneg 2 f])]; linarith
        _ = 50 * 3 * ((2 * π) ^ 2 : ℝ)⁻¹ := mul_one _
    exact Real.le_sqrt_of_sq_le hsq
  -- Assemble all three terms!
  have hlog_ge1 : 1 ≤ √(1 + log (1 + Hs 2 f)) :=
    Real.one_le_sqrt.mpr (by linarith [Real.log_nonneg (by linarith [Hs_nonneg 2 f] : 1 ≤ 1 + Hs 2 f)])
  have h0_le : √(Hs 1 f) ≤ √(Hs 1 f) * √(1 + log (1 + Hs 2 f)) :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) hlog_ge1
  set C1 := √(50 * 3 * ((2 * π) ^ 2 : ℝ)⁻¹)
  set C2 := 1 + √(200 * ((2 * π) ^ 2 : ℝ)⁻¹)
  calc |f z| ≤ ∑' k : ℤ × ℤ, ‖fourierCoeff (fun y => (f y : ℂ)) k‖ := hpt
    _ ≤ √(Hs 1 f) + √(200 * ((2 * π) ^ 2 : ℝ)⁻¹) * √(Hs 1 f) * √(1 + log (1 + Hs 2 f)) + C1 := by
        rw [hsplit]; linarith only [h0_bd, hmid_bd, hhigh_bd]
    _ ≤ C1 + C2 * (√(Hs 1 f) * √(1 + log (1 + Hs 2 f))) := by
        dsimp only [C2]; linarith only [h0_le]
    _ ≤ max C1 C2 * 1 + max C1 C2 * (√(Hs 1 f) * √(1 + log (1 + Hs 2 f))) := by
        have h1 : C1 ≤ max C1 C2 := le_max_left _ _
        have h2 : C2 ≤ max C1 C2 := le_max_right _ _
        have hnn : 0 ≤ √(Hs 1 f) * √(1 + log (1 + Hs 2 f)) := by positivity
        have := mul_le_mul_of_nonneg_right h2 hnn
        linarith
    _ = max C1 C2 * (1 + √(Hs 1 f) * √(1 + log (1 + Hs 2 f))) := by ring

end SQG.CMT
