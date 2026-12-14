/-
Product and commutator estimates in the Sobolev norms `Hs` of `Sqg/WellPosed/Sobolev.lean`,
and the resulting energy inequality at a fixed time for the difference of two solutions of
SQG (`energy_step`).

Everything in this file is proved (no `sorry`).
-/
import Sqg.WellPosed.Sobolev

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory
open scoped ContDiff ComplexConjugate

noncomputable section

namespace SQG

variable {f g h : ℝ × ℝ → ℝ}

/-! ### Products -/

/-- One term of the Leibniz formula: one factor in `L^∞` by the Sobolev embedding, the other
in `L²`. -/
lemma N2_term_le (hg : SP g) (hh : SP h) {s : ℕ} {p q : List Bool}
    (hpq : (p.length + 2 ≤ s ∧ q.length ≤ s) ∨ (p.length ≤ s ∧ q.length + 2 ≤ s)) :
    N2 (fun z => pdw p g z * pdw q h z) ≤ sobC * (Hs s g * Hs s h) := by
  have hC := sobC_nonneg
  have hG := Hs_nonneg s g
  have hH := Hs_nonneg s h
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := N2_mul_le (hg.pdw p).continuous (hh.pdw q).continuous
      (fun z => sobolev_Hs hg h1 z)
    have h4 := N2_pdw_le_Hs h2 h
    calc _ ≤ sobC * Hs s g * N2 (pdw q h) := h3
      _ ≤ sobC * Hs s g * Hs s h := mul_le_mul_of_nonneg_left h4 (mul_nonneg hC hG)
      _ = _ := by ring
  · have h3 := N2_mul_le' (hg.pdw p).continuous (hh.pdw q).continuous
      (fun z => sobolev_Hs hh h2 z)
    have h4 := N2_pdw_le_Hs h1 g
    calc _ ≤ N2 (pdw p g) * (sobC * Hs s h) := h3
      _ ≤ Hs s g * (sobC * Hs s h) := mul_le_mul_of_nonneg_right h4 (mul_nonneg hC hH)
      _ = _ := by ring

/-- The constant in the product estimates. -/
def K0 (s : ℕ) : ℝ := 2 ^ (2 ^ s) * 2 ^ s * sobC

lemma K0_nonneg (s : ℕ) : 0 ≤ K0 s := by
  unfold K0
  have := sobC_nonneg
  positivity

/-- A sum of at most `2^s` terms of the Leibniz formula. -/
lemma N2_terms_le (hg : SP g) (hh : SP h) {s : ℕ} (L : List (List Bool × List Bool))
    (hlen : L.length ≤ 2 ^ s)
    (hL : ∀ p ∈ L, (p.1.length + 2 ≤ s ∧ p.2.length ≤ s) ∨
      (p.1.length ≤ s ∧ p.2.length + 2 ≤ s)) :
    N2 (fun z => (L.map fun p => pdw p.1 g z * pdw p.2 h z).sum) ≤
      K0 s * (Hs s g * Hs s h) := by
  have h1 := N2_listSum_le L (F := fun p z => pdw p.1 g z * pdw p.2 h z)
    (fun p _ => ((hg.pdw _).mul (hh.pdw _)).continuous)
  set X := sobC * (Hs s g * Hs s h) with hX
  have hX0 : 0 ≤ X := mul_nonneg sobC_nonneg (mul_nonneg (Hs_nonneg _ _) (Hs_nonneg _ _))
  have h2 : (L.map fun p => N2 (fun z => pdw p.1 g z * pdw p.2 h z)).sum ≤ L.length * X := by
    have := List.sum_le_length_nsmul (L.map fun p => N2 (fun z => pdw p.1 g z * pdw p.2 h z)) X
      (by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact N2_term_le hg hh (hL p hp))
    simpa [nsmul_eq_mul] using this
  have h3 : (2 : ℝ) ^ L.length ≤ 2 ^ (2 ^ s) := pow_le_pow_right₀ (by norm_num) hlen
  have h4 : (L.length : ℝ) ≤ 2 ^ s := by exact_mod_cast hlen
  calc _ ≤ 2 ^ L.length * (L.map fun p => N2 (fun z => pdw p.1 g z * pdw p.2 h z)).sum := h1
    _ ≤ 2 ^ L.length * (L.length * X) := by gcongr
    _ ≤ 2 ^ (2 ^ s) * (2 ^ s * X) := by gcongr
    _ = K0 s * (Hs s g * Hs s h) := by rw [hX, K0]; ring

/-- **Product estimate**: `‖∂^w (g h)‖² ≤ C ‖g‖²_{H^s} ‖h‖²_{H^s}` for `|w| ≤ s`, `s ≥ 3`. -/
theorem N2_pdw_mul_le (hg : SP g) (hh : SP h) {s : ℕ} (hs : 3 ≤ s) {w : List Bool}
    (hw : w.length ≤ s) :
    N2 (pdw w (fun z => g z * h z)) ≤ K0 s * (Hs s g * Hs s h) := by
  rw [pdw_mul hg hh]
  refine N2_terms_le hg hh (splits w) ?_ ?_
  · rw [length_splits]
    exact Nat.pow_le_pow_right (by norm_num) hw
  · intro p hp
    have := length_of_mem_splits hp
    omega

lemma Hs_pd_le (hf : SP f) (b : Bool) (s : ℕ) : Hs s (pd b f) ≤ Hs (s + 1) f := by
  unfold Hs
  have h1 : ∑ w ∈ words s, N2 (pdw w (pd b f)) =
      ∑ v ∈ (words s).image (List.cons b), N2 (pdw v f) := by
    rw [Finset.sum_image (fun x _ y _ hxy => List.cons_injective hxy)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [pdw_pd hf, pdw_cons]
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => ?_) (fun _ _ _ => N2_nonneg _)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  have := mem_words.mp hw
  exact mem_words.mpr (by simp only [List.length_cons]; omega)

/-- The advection term `b · ∇θ` in `H^s`. -/
theorem N2_pdw_adv_le {b₁ b₂ θ : ℝ × ℝ → ℝ} (hb₁ : SP b₁) (hb₂ : SP b₂) (hθ : SP θ) {s : ℕ}
    (hs : 3 ≤ s) {w : List Bool} (hw : w.length ≤ s) :
    N2 (pdw w (fun z => b₁ z * pd true θ z + b₂ z * pd false θ z)) ≤
      2 * K0 s * ((Hs s b₁ + Hs s b₂) * Hs (s + 1) θ) := by
  rw [pdw_add (hb₁.mul (hθ.pd true)) (hb₂.mul (hθ.pd false))]
  have h1 := N2_add_le ((hb₁.mul (hθ.pd true)).pdw w).continuous
    ((hb₂.mul (hθ.pd false)).pdw w).continuous
  have h2 := N2_pdw_mul_le hb₁ (hθ.pd true) hs hw
  have h3 := N2_pdw_mul_le hb₂ (hθ.pd false) hs hw
  have h4 := Hs_pd_le hθ true s
  have h5 := Hs_pd_le hθ false s
  have hK := K0_nonneg s
  have h6 : K0 s * (Hs s b₁ * Hs s (pd true θ)) ≤ K0 s * (Hs s b₁ * Hs (s + 1) θ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (Hs_nonneg _ _)) hK
  have h7 : K0 s * (Hs s b₂ * Hs s (pd false θ)) ≤ K0 s * (Hs s b₂ * Hs (s + 1) θ) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 (Hs_nonneg _ _)) hK
  calc _ ≤ 2 * N2 (pdw w fun z => b₁ z * pd true θ z) +
        2 * N2 (pdw w fun z => b₂ z * pd false θ z) := h1
    _ ≤ 2 * (K0 s * (Hs s b₁ * Hs (s + 1) θ)) + 2 * (K0 s * (Hs s b₂ * Hs (s + 1) θ)) := by
        linarith
    _ = _ := by ring

/-! ### The commutator estimate -/

/-- The transport term is antisymmetric for a divergence free field. -/
lemma integral_mul_adv_eq_zero {a₁ a₂ G : ℝ × ℝ → ℝ} (ha₁ : SP a₁) (ha₂ : SP a₂)
    (hdiv : ∀ z, pd true a₁ z + pd false a₂ z = 0) (hG : SP G) :
    ∫ z in Q, G z * (a₁ z * pd true G z + a₂ z * pd false G z) = 0 := by
  have key : ∀ (a : ℝ × ℝ → ℝ) (b : Bool), SP a →
      ∫ z in Q, a z * (G z * pd b G z) = -(1 / 2) * ∫ z in Q, pd b a z * (G z * G z) := by
    intro a b ha
    have h1 := integral_pd_mul ha (hG.mul hG) b
    rw [pd_mul hG hG] at h1
    have e : ∀ z, a z * (pd b G z * G z + G z * pd b G z) = 2 * (a z * (G z * pd b G z)) :=
      fun z => by ring
    simp_rw [e] at h1
    rw [integral_const_mul] at h1
    linarith
  have c1 := ha₁.continuous
  have c2 := ha₂.continuous
  have c3 := hG.continuous
  have c4 := (hG.pd true).continuous
  have c5 := (hG.pd false).continuous
  have c6 := (ha₁.pd true).continuous
  have c7 := (ha₂.pd false).continuous
  have e : ∀ z, G z * (a₁ z * pd true G z + a₂ z * pd false G z) =
      a₁ z * (G z * pd true G z) + a₂ z * (G z * pd false G z) := fun z => by ring
  simp_rw [e]
  rw [integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
    key a₁ true ha₁, key a₂ false ha₂, ← mul_add,
    ← integral_add (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop))]
  have e2 : ∀ z, pd true a₁ z * (G z * G z) + pd false a₂ z * (G z * G z) = 0 := fun z => by
    rw [← add_mul, hdiv z, zero_mul]
  simp_rw [e2]
  simp

/-- **Commutator estimate**: for a divergence free field `a`,
`|⟨∂^w f, ∂^w (a · ∇f)⟩| ≤ C ‖a‖_{H^s} ‖f‖²_{H^s}` for `|w| ≤ s`, `s ≥ 4`. -/
theorem abs_integral_pdw_adv_le {a₁ a₂ : ℝ × ℝ → ℝ} (ha₁ : SP a₁) (ha₂ : SP a₂)
    (hdiv : ∀ z, pd true a₁ z + pd false a₂ z = 0) (hf : SP f) {s : ℕ} (hs : 4 ≤ s)
    {w : List Bool} (hw : w.length ≤ s) :
    |∫ z in Q, pdw w f z * pdw w (fun z => a₁ z * pd true f z + a₂ z * pd false f z) z| ≤
      √(K0 s) * (√(Hs s a₁) + √(Hs s a₂)) * Hs s f := by
  set G := pdw w f with hGdef
  have hG : SP G := hf.pdw w
  -- the lower order terms
  set R : Bool → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun b a z =>
    ((nsplits w).map fun p => pdw p.1 a z * pdw p.2 (pd b f) z).sum with hRdef
  have hRsp : ∀ b a, SP a → SP (R b a) := fun b a ha =>
    SP.listSum _ fun p _ => (ha.pdw p.1).mul ((hf.pd b).pdw p.2)
  have e : ∀ (b : Bool) (a : ℝ × ℝ → ℝ), SP a →
      pdw w (fun z => a z * pd b f z) = fun z => a z * pd b G z + R b a z := by
    intro b a ha
    rw [pdw_mul' ha (hf.pd b), pdw_pd hf]
  have hRbound : ∀ (b : Bool) (a : ℝ × ℝ → ℝ), SP a →
      N2 (R b a) ≤ K0 s * (Hs s a * Hs s f) := by
    intro b a ha
    have h1 := N2_terms_le ha hf (s := s) ((nsplits w).map fun p => (p.1, p.2 ++ [b]))
      (by
        rw [List.length_map]
        exact (length_nsplits_le w).trans (Nat.pow_le_pow_right (by norm_num) hw))
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        have := length_of_mem_nsplits hp
        simp only [List.length_append, List.length_singleton]
        omega)
    have h2 : (fun z => (((nsplits w).map fun p => (p.1, p.2 ++ [b])).map
        fun p => pdw p.1 a z * pdw p.2 f z).sum) = R b a := by
      funext z
      rw [hRdef, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp, pdw_append]
      rfl
    rw [h2] at h1
    exact h1
  have hcross : ∀ (b : Bool) (a : ℝ × ℝ → ℝ), SP a →
      |∫ z in Q, G z * R b a z| ≤ √(K0 s) * √(Hs s a) * Hs s f := by
    intro b a ha
    have h1 := abs_integral_mul_le hG.continuous (hRsp b a ha).continuous
    have h2 : √(N2 G) ≤ √(Hs s f) := Real.sqrt_le_sqrt (N2_pdw_le_Hs hw f)
    have h3 : √(N2 (R b a)) ≤ √(K0 s * (Hs s a * Hs s f)) := Real.sqrt_le_sqrt (hRbound b a ha)
    have h4 : √(Hs s f) * √(K0 s * (Hs s a * Hs s f)) = √(K0 s) * √(Hs s a) * Hs s f := by
      rw [Real.sqrt_mul (K0_nonneg s), Real.sqrt_mul (Hs_nonneg s a)]
      have := Real.mul_self_sqrt (Hs_nonneg s f)
      linear_combination (√(K0 s) * √(Hs s a)) * this
    calc _ ≤ √(N2 G) * √(N2 (R b a)) := h1
      _ ≤ √(Hs s f) * √(K0 s * (Hs s a * Hs s f)) := by gcongr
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
  have k1 := hcross true a₁ ha₁
  have k2 := hcross false a₂ ha₂
  calc _ ≤ |∫ z in Q, G z * R true a₁ z| + |∫ z in Q, G z * R false a₂ z| := abs_add_le _ _
    _ ≤ √(K0 s) * √(Hs s a₁) * Hs s f + √(K0 s) * √(Hs s a₂) * Hs s f := add_le_add k1 k2
    _ = _ := by ring

/-! ### The energy inequality at a fixed time -/

/-- The properties of the velocity `(a₁, a₂)` of the scalar `θ` used in the energy estimates:
smooth, periodic, divergence free, and every derivative is bounded in `L²` by the same
derivative of `θ`. -/
structure VelOf (θ a₁ a₂ : ℝ × ℝ → ℝ) : Prop where
  sp1 : SP a₁
  sp2 : SP a₂
  div : ∀ z, pd true a₁ z + pd false a₂ z = 0
  bound1 : ∀ w, N2 (pdw w a₁) ≤ N2 (pdw w θ)
  bound2 : ∀ w, N2 (pdw w a₂) ≤ N2 (pdw w θ)

lemma VelOf.Hs_le1 {θ a₁ a₂ : ℝ × ℝ → ℝ} (h : VelOf θ a₁ a₂) (s : ℕ) : Hs s a₁ ≤ Hs s θ :=
  Finset.sum_le_sum fun w _ => h.bound1 w

lemma VelOf.Hs_le2 {θ a₁ a₂ : ℝ × ℝ → ℝ} (h : VelOf θ a₁ a₂) (s : ℕ) : Hs s a₂ ≤ Hs s θ :=
  Finset.sum_le_sum fun w _ => h.bound2 w

lemma Hs_add_le (hf : SP f) (hg : SP g) (s : ℕ) :
    Hs s (fun z => f z + g z) ≤ 2 * Hs s f + 2 * Hs s g := by
  unfold Hs
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [pdw_add hf hg]
  exact N2_add_le (hf.pdw w).continuous (hg.pdw w).continuous

/-- The constant in the energy inequality. -/
def CE (s : ℕ) : ℝ := (words s).card * (6 * √(K0 s))

lemma CE_nonneg (s : ℕ) : 0 ≤ CE s := by
  unfold CE
  positivity

/-- **Energy inequality at a fixed time.** If `θ`, `θ'` are smooth periodic with velocities
`a`, `c`, and `δ = θ' - θ`, then the `H^s` pairing of `δ` with
`-c · ∇θ' + a · ∇θ` (the time derivative of `δ` for two solutions of SQG) is at most
`C (‖θ‖_{H^{s+1}} + ‖δ‖_{H^s}) ‖δ‖²_{H^s}`. -/
theorem energy_step {θ θ' a₁ a₂ c₁ c₂ : ℝ × ℝ → ℝ} (hθ : SP θ) (hθ' : SP θ')
    (hc : VelOf θ' c₁ c₂)
    (hv : VelOf (fun z => θ' z - θ z) (fun z => c₁ z - a₁ z) (fun z => c₂ z - a₂ z))
    {s : ℕ} (hs : 4 ≤ s) :
    ∑ w ∈ words s, ∫ z in Q, pdw w (fun z => θ' z - θ z) z *
        pdw w (fun z => -(c₁ z * pd true θ' z + c₂ z * pd false θ' z) +
          (a₁ z * pd true θ z + a₂ z * pd false θ z)) z ≤
      CE s * ((√(Hs (s + 1) θ) + √(Hs s (fun z => θ' z - θ z))) *
        Hs s (fun z => θ' z - θ z)) := by
  set δ : ℝ × ℝ → ℝ := fun z => θ' z - θ z with hδdef
  set v₁ : ℝ × ℝ → ℝ := fun z => c₁ z - a₁ z with hv₁
  set v₂ : ℝ × ℝ → ℝ := fun z => c₂ z - a₂ z with hv₂
  have hδ : SP δ := hθ'.sub hθ
  set X : ℝ × ℝ → ℝ := fun z => c₁ z * pd true δ z + c₂ z * pd false δ z with hXdef
  set Y : ℝ × ℝ → ℝ := fun z => v₁ z * pd true θ z + v₂ z * pd false θ z with hYdef
  have hX : SP X := (hc.sp1.mul (hδ.pd true)).add (hc.sp2.mul (hδ.pd false))
  have hY : SP Y := (hv.sp1.mul (hθ.pd true)).add (hv.sp2.mul (hθ.pd false))
  have eR : (fun z => -(c₁ z * pd true θ' z + c₂ z * pd false θ' z) +
      (a₁ z * pd true θ z + a₂ z * pd false θ z)) = fun z => -X z - Y z := by
    funext z
    simp only [hXdef, hYdef, hδdef, hv₁, hv₂, pd_sub hθ' hθ]
    ring
  rw [eR]
  have eR2 : ∀ w, pdw w (fun z => -X z - Y z) = fun z => -pdw w X z - pdw w Y z := by
    intro w
    rw [pdw_sub hX.neg hY, pdw_neg hX]
  set E := Hs s δ with hE
  set M := Hs (s + 1) θ with hM
  have hE0 : 0 ≤ E := Hs_nonneg _ _
  have hM0 : 0 ≤ M := Hs_nonneg _ _
  have hK := K0_nonneg s
  -- the bound for each word
  have hword : ∀ w ∈ words s, ∫ z in Q, pdw w δ z * pdw w (fun z => -X z - Y z) z ≤
      6 * √(K0 s) * ((√M + √E) * E) := by
    intro w hw
    have hwl := mem_words.mp hw
    rw [eR2 w]
    have c1 := (hδ.pdw w).continuous
    have c2 := (hX.pdw w).continuous
    have c3 := (hY.pdw w).continuous
    have e1 : ∀ z, pdw w δ z * (-pdw w X z - pdw w Y z) =
        -(pdw w δ z * pdw w X z) - pdw w δ z * pdw w Y z := fun z => by ring
    simp_rw [e1]
    rw [integral_sub (integrableOn_Q_real (by fun_prop)) (integrableOn_Q_real (by fun_prop)),
      integral_neg]
    -- the transport term
    have t1 := abs_integral_pdw_adv_le hc.sp1 hc.sp2 hc.div hδ hs hwl
    have hθ'le : Hs s θ' ≤ 2 * M + 2 * E := by
      have h1 := Hs_add_le hθ hδ s
      have h2 : (fun z => θ z + δ z) = θ' := by
        funext z
        simp [hδdef]
      rw [h2] at h1
      have h3 := Hs_mono (Nat.le_succ s) θ
      linarith
    have hsq : √(2 * M + 2 * E) ≤ 2 * (√M + √E) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have m1 := Real.sq_sqrt hM0
      have m2 := Real.sq_sqrt hE0
      nlinarith [Real.sqrt_nonneg M, Real.sqrt_nonneg E,
        mul_nonneg (Real.sqrt_nonneg M) (Real.sqrt_nonneg E)]
    have hc1 : √(Hs s c₁) ≤ 2 * (√M + √E) :=
      (Real.sqrt_le_sqrt ((hc.Hs_le1 s).trans hθ'le)).trans hsq
    have hc2 : √(Hs s c₂) ≤ 2 * (√M + √E) :=
      (Real.sqrt_le_sqrt ((hc.Hs_le2 s).trans hθ'le)).trans hsq
    have t1' : |∫ z in Q, pdw w δ z * pdw w X z| ≤ √(K0 s) * (4 * (√M + √E)) * E := by
      refine t1.trans ?_
      have : √(Hs s c₁) + √(Hs s c₂) ≤ 4 * (√M + √E) := by linarith
      gcongr
    -- the forcing term
    have t2 := abs_integral_mul_le c1 c3
    have t3 := N2_pdw_adv_le hv.sp1 hv.sp2 hθ (by omega : 3 ≤ s) hwl
    have t4 : N2 (pdw w Y) ≤ 4 * K0 s * (E * M) := by
      refine t3.trans ?_
      have h1 := hv.Hs_le1 s
      have h2 := hv.Hs_le2 s
      have : (Hs s v₁ + Hs s v₂) * M ≤ (2 * E) * M :=
        mul_le_mul_of_nonneg_right (by linarith) hM0
      nlinarith
    have t5 : √(N2 (pdw w δ)) * √(N2 (pdw w Y)) ≤ √(K0 s) * (2 * √M) * E := by
      have h1 : √(N2 (pdw w δ)) ≤ √E := Real.sqrt_le_sqrt (N2_pdw_le_Hs hwl δ)
      have h2 : √(N2 (pdw w Y)) ≤ √(4 * K0 s * (E * M)) := Real.sqrt_le_sqrt t4
      have h3 : √E * √(4 * K0 s * (E * M)) = √(K0 s) * (2 * √M) * E := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
          Real.sqrt_mul hE0, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        have := Real.mul_self_sqrt hE0
        linear_combination (2 * √(K0 s) * √M) * this
      calc _ ≤ √E * √(4 * K0 s * (E * M)) := by gcongr
        _ = _ := h3
    have a1 := neg_abs_le (∫ z in Q, pdw w δ z * pdw w X z)
    have a2 := neg_abs_le (∫ z in Q, pdw w δ z * pdw w Y z)
    have hsK := Real.sqrt_nonneg (K0 s)
    have hsM := Real.sqrt_nonneg M
    have hsE := Real.sqrt_nonneg E
    have p1 : 0 ≤ √(K0 s) * √E * E := by positivity
    have p2 : 0 ≤ √(K0 s) * √M * E := by positivity
    nlinarith
  calc _ ≤ ∑ w ∈ words s, 6 * √(K0 s) * ((√M + √E) * E) := Finset.sum_le_sum hword
    _ = CE s * ((√M + √E) * E) := by
        rw [Finset.sum_const, nsmul_eq_mul, CE]
        ring

end SQG
