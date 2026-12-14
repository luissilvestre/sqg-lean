import Sqg.Strip.Passage.Crossing

/-!
# Adiabatic ODE, Moving-Basis Cancellation, and Triangular Decoupling (`sqg.tex` §§9.3–9.4)

Self-contained Category C formalization of the adiabatic passage ODE machinery in `sqg.tex`
§§9.3–9.4 (lines 1690–1797) and the sharp alignment cone `(e:aligncone)` (lines 1858–1863):

1. **Moving-basis differentiation and exact cancellation** (`sqg.tex` `(e:basisderiv)`–`(e:tilde)`):
   - `basis_deriv_decomp`: `q̃ = q' + (b_e/2) q ⊥ P`, `P̃ = P' - (b_o/2) P ⊥ q`, `(log z)' = (b_e - b_o)/2`.
   - `basis_deriv_energy_cancel`: exact cancellation
     `⟨q̃, D q̃⟩ + ⟨P̃, K P̃⟩ = ⟨q̃, B_e q⟩ + ⟨P̃, B_o P⟩` and Cauchy–Schwarz absorption
     `≤ 2 C₁ η (b_e + b_o)` (no division by the least eigenvalue of `K`!).
   - `integral_bcost` (`(e:bcost)`): `∫_{s_-}^{s'} (η + b_e + b_o) ≤ (1 + 2 C₀) ∫ η + 4 A log Q`.
2. **Stopping time `s_+` and `𝒯` decay** (`sqg.tex` `(e:domination)`):
   - `ellRaw_ratio_le_one_add_log`: `ℓ_{κ₂} / ℓ_{κ₁} ≤ 1 + log(κ₁ / κ₂)`.
   - `sqrt_kappa_ell_decay`: `√(κ₂ / κ₁) * (ℓ_{κ₂} / ℓ_{κ₁}) ≤ 4 * (κ₂ / κ₁)^{1/4}`.
   - `integral_sigma_after_stop`: `∫_{s_+}^{s'} σ ≤ 4 C_σ C_1 T_stop`.
3. **Riccati cone invariant and sharp alignment cone** (`sqg.tex` l.1773–1777, `(e:aligncone)`):
   - `riccati_cone_invariant`: `g(s_-) ≤ 1/10`, `g' ≤ -σ g + ℰ (1 + g)^2`, `σ ≥ 100 ℰ ≥ 0` ⇒ `g ≤ 1/10`.
   - `riccati_sharp_align_cone`: on `[s_b, s_e]` with `σ ≥ h/2`, `ℰ ≤ ε₀`, `0 ≤ g ≤ 1/10` ⇒
     `g(s) ≤ (1/10) exp(-(h/2)(s - s_b)) + 4 ε₀ / h`.
4. **Triangular decoupling and forward/backward kernels** (`sqg.tex` `(e:mixed)`–`(e:backkernel)`):
   - `triangular_decoupling_identity`: `Y = Γ u + Ỹ` solves `(e:split)` when `(Ỹ, u)` solves `(e:mixed)`.
   - `forward_gronwall_ode`: forward Grönwall with source `y(s) ≤ exp(∫ r) * (y(s_-) + ∫ f)`.
   - `backward_exp_kernel_ode` (`(e:backkernel)`): backward ODE with exponential damping `exp(-∫_s^v σ)`
     and multiplicative error `exp(∫_s^{s_+} r)`.
-/

noncomputable section

open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace SQG.PassageAux

/-! ### Part 1: Moving-basis differentiation and exact cancellation (`sqg.tex` §9.3) -/

/-- Exact differentiation identities for the moving eigenbasis (`sqg.tex` `(e:basisderiv)`):
given symmetric operators `D, K, B_e, B_o` on a real Hilbert space `H` with
`D q = -z P`, `K P = z q`, `⟨q, D q⟩ = -1`, `⟨P, K P⟩ = 1` (`z > 0`), and differentiated
relations `D q' - B_e q = -(z' • P + z • P')` and `K P' - B_o P = z' • q + z • q'`,
setting `b_e = ⟨q, B_e q⟩`, `b_o = ⟨P, B_o P⟩`, `q̃ = q' + (b_e/2) • q`, `P̃ = P' - (b_o/2) • P`
gives:
1. `⟨q, P⟩ = 1 / z`,
2. `⟨q̃, P⟩ = 0` and `⟨P̃, q⟩ = 0`,
3. `z' / z = (b_e - b_o) / 2` (i.e. `(log z)' = (b_e - b_o) / 2`). -/
theorem basis_deriv_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D K B_e B_o : H →L[ℝ] H) (q P q' P' : H) {z z' : ℝ} (hz : 0 < z)
    (hD_symm : ∀ x y, ⟪D x, y⟫ = ⟪x, D y⟫)
    (hDq : D q = (-z) • P) (hKP : K P = z • q)
    (hq_norm : ⟪q, D q⟫ = -1)
    (hq_norm_deriv : 2 * ⟪q', D q⟫ - ⟪q, B_e q⟫ = 0)
    (hP_norm_deriv : 2 * ⟪P', K P⟫ - ⟪P, B_o P⟫ = 0)
    (hDq_deriv : D q' - B_e q = (-z') • P - z • P') :
    let b_e := ⟪q, B_e q⟫
    let b_o := ⟪P, B_o P⟫
    let qtilde := q' + (b_e / 2) • q
    let Ptilde := P' - (b_o / 2) • P
    ⟪q, P⟫ = 1 / z ∧
    ⟪qtilde, P⟫ = 0 ∧
    ⟪Ptilde, q⟫ = 0 ∧
    z' / z = (b_e - b_o) / 2 := by
  intro b_e b_o qtilde Ptilde
  have hqP : ⟪q, P⟫ = 1 / z := by
    have h1 : ⟪q, D q⟫ = -z * ⟪q, P⟫ := by rw [hDq, inner_smul_right]
    rw [hq_norm] at h1
    field_simp [hz.ne']; linarith
  have hPq : ⟪P, q⟫ = 1 / z := by rw [real_inner_comm, hqP]
  have hq'P : ⟪q', P⟫ = -(b_e / (2 * z)) := by
    have h1 : ⟪q', D q⟫ = -z * ⟪q', P⟫ := by rw [hDq, inner_smul_right]
    have h2 : 2 * ⟪q', D q⟫ = b_e := by dsimp [b_e]; linarith
    field_simp [hz.ne']; linarith
  have hP'q : ⟪P', q⟫ = b_o / (2 * z) := by
    have h1 : ⟪P', K P⟫ = z * ⟪P', q⟫ := by rw [hKP, inner_smul_right]
    have h2 : 2 * ⟪P', K P⟫ = b_o := by dsimp [b_o]; linarith
    field_simp [hz.ne']; linarith
  have hqtP : ⟪qtilde, P⟫ = 0 := by
    dsimp [qtilde]
    rw [inner_add_left, inner_smul_left, hq'P, hqP]
    simp; field_simp [hz.ne']; ring
  have hPtq : ⟪Ptilde, q⟫ = 0 := by
    dsimp [Ptilde]
    rw [inner_sub_left, inner_smul_left, hP'q, hPq]
    simp; field_simp [hz.ne']; ring
  have hzz : z' / z = (b_e - b_o) / 2 := by
    have hpair := congrArg (fun v => ⟪q, v⟫) hDq_deriv
    simp only [inner_sub_right, inner_smul_right] at hpair
    have hqDq' : ⟪q, D q'⟫ = b_e / 2 := by
      rw [← hD_symm, real_inner_comm]; dsimp [b_e]; linarith
    have hqP' : ⟪q, P'⟫ = b_o / (2 * z) := by rw [real_inner_comm, hP'q]
    rw [hqDq', hqP, hqP'] at hpair
    change b_e / 2 - b_e = -z' * (1 / z) - z * (b_o / (2 * z)) at hpair
    field_simp [hz.ne'] at hpair ⊢
    linarith
  exact ⟨hqP, hqtP, hPtq, hzz⟩

/-- Symmetric positive-semidefinite Cauchy–Schwarz: `|⟨x, B y⟩|² ≤ ⟨x, B x⟩ ⟨y, B y⟩`. -/
theorem symm_pos_cauchy_schwarz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : H →L[ℝ] H) (hB_symm : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
    (hB_pos : ∀ x, 0 ≤ ⟪x, B x⟫) (x y : H) :
    ⟪x, B y⟫ ^ 2 ≤ ⟪x, B x⟫ * ⟪y, B y⟫ := by
  have hquad : ∀ t : ℝ, 0 ≤ ⟪x, B x⟫ + 2 * t * ⟪x, B y⟫ + t ^ 2 * ⟪y, B y⟫ := by
    intro t
    have h := hB_pos (x + t • y)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right] at h
    have hsym : ⟪y, B x⟫ = ⟪x, B y⟫ := by rw [← hB_symm, real_inner_comm]
    simp only [conj_trivial] at h
    rw [hsym] at h
    linarith
  by_cases hy : ⟪y, B y⟫ = 0
  · have hlin : ∀ t : ℝ, 0 ≤ ⟪x, B x⟫ + 2 * t * ⟪x, B y⟫ := fun t => by
      have := hquad t; rw [hy, mul_zero, add_zero] at this; exact this
    have h0 : ⟪x, B y⟫ = 0 := by
      by_contra hne
      have hbad := hlin (-(⟪x, B x⟫ + 1) / (2 * ⟪x, B y⟫))
      have hsimp : 2 * (-(⟪x, B x⟫ + 1) / (2 * ⟪x, B y⟫)) * ⟪x, B y⟫ = -(⟪x, B x⟫ + 1) := by
        field_simp [hne]
      linarith
    rw [h0, hy]; norm_num
  · have hy_pos : 0 < ⟪y, B y⟫ := lt_of_le_of_ne (hB_pos y) (Ne.symm hy)
    have hdisc := hquad (-(⟪x, B y⟫ / ⟪y, B y⟫))
    have hmul := mul_nonneg hdisc hy_pos.le
    have hid : (⟪x, B x⟫ + 2 * -(⟪x, B y⟫ / ⟪y, B y⟫) * ⟪x, B y⟫ +
        (-(⟪x, B y⟫ / ⟪y, B y⟫)) ^ 2 * ⟪y, B y⟫) * ⟪y, B y⟫ =
        ⟪x, B x⟫ * ⟪y, B y⟫ - ⟪x, B y⟫ ^ 2 := by
      field_simp [hy_pos.ne']; ring
    linarith

/-- Exact energy cancellation and Cauchy–Schwarz absorption for the moving-basis derivatives
(`sqg.tex` `(e:tilde)`, lines 1712–1717):
1. Exact identity: `⟨q̃, D q̃⟩ + ⟨P̃, K P̃⟩ = ⟨q̃, B_e q⟩ + ⟨P̃, B_o P⟩`.
2. If `B_e, B_o` are symmetric positive semidefinite with
   `⟨q̃, B_e q̃⟩ ≤ C₁ η ⟨q̃, D q̃⟩` and `⟨P̃, B_o P̃⟩ ≤ C₁ η ⟨P̃, K P̃⟩`, then
   `⟨q̃, D q̃⟩ + ⟨P̃, K P̃⟩ ≤ 2 * C₁ * η * (b_e + b_o)`! -/
theorem basis_deriv_energy_cancel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D K B_e B_o : H →L[ℝ] H) (q P q' P' : H) {z z' : ℝ} (hz : 0 < z)
    (hD_symm : ∀ x y, ⟪D x, y⟫ = ⟪x, D y⟫)
    (hBe_symm : ∀ x y, ⟪B_e x, y⟫ = ⟪x, B_e y⟫)
    (hBo_symm : ∀ x y, ⟪B_o x, y⟫ = ⟪x, B_o y⟫)
    (hBe_pos : ∀ x, 0 ≤ ⟪x, B_e x⟫)
    (hBo_pos : ∀ x, 0 ≤ ⟪x, B_o x⟫)
    (hDq : D q = (-z) • P) (hKP : K P = z • q)
    (hq_norm : ⟪q, D q⟫ = -1)
    (hq_norm_deriv : 2 * ⟪q', D q⟫ - ⟪q, B_e q⟫ = 0)
    (hP_norm_deriv : 2 * ⟪P', K P⟫ - ⟪P, B_o P⟫ = 0)
    (hDq_deriv : D q' - B_e q = (-z') • P - z • P')
    (hKP_deriv : K P' - B_o P = z' • q + z • q')
    {C₁ η : ℝ} (hC₁ : 0 ≤ C₁) (hη : 0 ≤ η)
    (hqtilde_D_nn : 0 ≤ ⟪q' + (⟪q, B_e q⟫ / 2) • q, D (q' + (⟪q, B_e q⟫ / 2) • q)⟫)
    (hPtilde_K_nn : 0 ≤ ⟪P' - (⟪P, B_o P⟫ / 2) • P, K (P' - (⟪P, B_o P⟫ / 2) • P)⟫)
    (hBe_dom : ⟪q' + (⟪q, B_e q⟫ / 2) • q, B_e (q' + (⟪q, B_e q⟫ / 2) • q)⟫ ≤
      C₁ * η * ⟪q' + (⟪q, B_e q⟫ / 2) • q, D (q' + (⟪q, B_e q⟫ / 2) • q)⟫)
    (hBo_dom : ⟪P' - (⟪P, B_o P⟫ / 2) • P, B_o (P' - (⟪P, B_o P⟫ / 2) • P)⟫ ≤
      C₁ * η * ⟪P' - (⟪P, B_o P⟫ / 2) • P, K (P' - (⟪P, B_o P⟫ / 2) • P)⟫) :
    let b_e := ⟪q, B_e q⟫
    let b_o := ⟪P, B_o P⟫
    let qtilde := q' + (b_e / 2) • q
    let Ptilde := P' - (b_o / 2) • P
    ⟪qtilde, D qtilde⟫ + ⟪Ptilde, K Ptilde⟫ = ⟪qtilde, B_e q⟫ + ⟪Ptilde, B_o P⟫ ∧
    ⟪qtilde, D qtilde⟫ + ⟪Ptilde, K Ptilde⟫ ≤ 2 * C₁ * η * (b_e + b_o) := by
  intro b_e b_o qtilde Ptilde
  obtain ⟨_, hqtP, hPtq, _⟩ := basis_deriv_decomp D K B_e B_o q P q' P' hz
    hD_symm hDq hKP hq_norm hq_norm_deriv hP_norm_deriv hDq_deriv
  have hid : ⟪qtilde, D qtilde⟫ + ⟪Ptilde, K Ptilde⟫ = ⟪qtilde, B_e q⟫ + ⟪Ptilde, B_o P⟫ := by
    have hDq' : D q' = B_e q + (-z') • P - z • P' := by
      calc D q' = (D q' - B_e q) + B_e q := by abel
        _ = ((-z') • P - z • P') + B_e q := by rw [hDq_deriv]
        _ = B_e q + (-z') • P - z • P' := by abel
    have hKP' : K P' = B_o P + z' • q + z • q' := by
      calc K P' = (K P' - B_o P) + B_o P := by abel
        _ = (z' • q + z • q') + B_o P := by rw [hKP_deriv]
        _ = B_o P + z' • q + z • q' := by abel
    have hDqt : D qtilde = B_e q - z • Ptilde + (-z' - z * (b_e / 2) - z * (b_o / 2)) • P := by
      dsimp [qtilde, Ptilde]
      rw [map_add, map_smul, hDq', hDq]
      module
    have hKPt : K Ptilde = B_o P + z • qtilde + (z' - z * (b_e / 2) - z * (b_o / 2)) • q := by
      dsimp [qtilde, Ptilde]
      rw [map_sub, map_smul, hKP', hKP]
      module
    have hqtP' : ⟪qtilde, P⟫ = 0 := hqtP
    have hPtq' : ⟪Ptilde, q⟫ = 0 := hPtq
    rw [hDqt, hKPt]
    simp only [inner_add_right, inner_sub_right, inner_smul_right, hqtP', hPtq', mul_zero, add_zero]
    rw [real_inner_comm Ptilde qtilde]
    ring
  refine ⟨hid, ?_⟩
  -- Apply Cauchy–Schwarz on `B_e` and `B_o` and absorb the square root
  have hcs_e : ⟪qtilde, B_e q⟫ ^ 2 ≤ (C₁ * η * ⟪qtilde, D qtilde⟫) * b_e :=
    (symm_pos_cauchy_schwarz B_e hBe_symm hBe_pos qtilde q).trans
      (mul_le_mul_of_nonneg_right hBe_dom (hBe_pos q))
  have hcs_o : ⟪Ptilde, B_o P⟫ ^ 2 ≤ (C₁ * η * ⟪Ptilde, K Ptilde⟫) * b_o :=
    (symm_pos_cauchy_schwarz B_o hBo_symm hBo_pos Ptilde P).trans
      (mul_le_mul_of_nonneg_right hBo_dom (hBo_pos P))
  -- AM-GM: `⟨q̃, B_e q⟩ ≤ (1/2) ⟨q̃, D q̃⟩ + (1/2) C₁ η b_e` (Wait: `√(a * b) ≤ a/2 + b/2` -> `C₁ η b_e / 2`! Even sharper!)
  -- Specifically: `2 |u| ≤ (1/2) A + 2 (u^2 / A)` -> `u ≤ (1/2) A + (1/2) (C₁ η b)` since `u^2 ≤ (C₁ η b) * A`!
  -- Check: `(A/2 + C₁ η b / 2)^2 - u^2 ≥ (A/2 + C₁ η b / 2)^2 - A * (C₁ η b) = (A/2 - C₁ η b / 2)^2 ≥ 0`!
  have habs_e : ⟪qtilde, B_e q⟫ ≤ ⟪qtilde, D qtilde⟫ / 2 + C₁ * η * b_e / 2 := by
    have hnn : 0 ≤ ⟪qtilde, D qtilde⟫ / 2 + C₁ * η * b_e / 2 := by
      have : 0 ≤ b_e := hBe_pos q
      positivity
    have hsq : ⟪qtilde, B_e q⟫ ^ 2 ≤ (⟪qtilde, D qtilde⟫ / 2 + C₁ * η * b_e / 2) ^ 2 := by
      have : (⟪qtilde, D qtilde⟫ / 2 + C₁ * η * b_e / 2) ^ 2 - C₁ * η * ⟪qtilde, D qtilde⟫ * b_e =
          (⟪qtilde, D qtilde⟫ / 2 - C₁ * η * b_e / 2) ^ 2 := by ring
      nlinarith [sq_nonneg (⟪qtilde, D qtilde⟫ / 2 - C₁ * η * b_e / 2)]
    exact le_of_sq_le_sq hsq hnn
  have habs_o : ⟪Ptilde, B_o P⟫ ≤ ⟪Ptilde, K Ptilde⟫ / 2 + C₁ * η * b_o / 2 := by
    have hnn : 0 ≤ ⟪Ptilde, K Ptilde⟫ / 2 + C₁ * η * b_o / 2 := by
      have : 0 ≤ b_o := hBo_pos P
      positivity
    have hsq : ⟪Ptilde, B_o P⟫ ^ 2 ≤ (⟪Ptilde, K Ptilde⟫ / 2 + C₁ * η * b_o / 2) ^ 2 := by
      nlinarith [sq_nonneg (⟪Ptilde, K Ptilde⟫ / 2 - C₁ * η * b_o / 2)]
    exact le_of_sq_le_sq hsq hnn
  have hbo_nn : 0 ≤ b_o := hBo_pos P
  have hbe_nn : 0 ≤ b_e := hBe_pos q
  nlinarith [mul_nonneg (mul_nonneg hC₁ hη) (add_nonneg hbe_nn hbo_nn)]

/-- Integral coordinate-change cost bound (`sqg.tex` `(e:bcost)`, lines 1706–1710):
if `(log z)' = (b_e - b_o)/2`, `0 ≤ b_o ≤ C₀ η`, and `Q^{-A} ≤ z ≤ Q^A` (`Q ≥ 1`, `A ≥ 0`), then
`∫_{s₁}^{s₂} (η + b_e + b_o) ≤ (1 + 2 C₀) ∫_{s₁}^{s₂} η + 4 A log Q`. -/
theorem integral_bcost {z z' η b_e b_o : ℝ → ℝ} {s₁ s₂ C₀ Q A : ℝ}
    (hs : s₁ ≤ s₂) (hQ : 1 ≤ Q) (_hA : 0 ≤ A)
    (hz_pos : ∀ s ∈ Icc s₁ s₂, 0 < z s)
    (hz_deriv : ∀ s ∈ Icc s₁ s₂, HasDerivWithinAt z (z' s) (Icc s₁ s₂) s)
    (hz_lo : Q ^ (-A) ≤ z s₁) (hz_hi : z s₂ ≤ Q ^ A)
    (hlog_eq : ∀ s ∈ Icc s₁ s₂, z' s / z s = (b_e s - b_o s) / 2)
    (hη_cont : ContinuousOn η (Icc s₁ s₂))
    (hbe_cont : ContinuousOn b_e (Icc s₁ s₂))
    (hbo_cont : ContinuousOn b_o (Icc s₁ s₂))
    (hbo_le : ∀ s ∈ Icc s₁ s₂, b_o s ≤ C₀ * η s) :
    (∫ s in s₁..s₂, (η s + b_e s + b_o s)) ≤
      (1 + 2 * C₀) * (∫ s in s₁..s₂, η s) + 4 * A * log Q := by
  have hQpos : 0 < Q := by linarith
  have hz_cont : ContinuousOn z (Icc s₁ s₂) := fun s hs' => (hz_deriv s hs').continuousWithinAt
  have hF_deriv : ∀ s ∈ Ioo s₁ s₂, HasDerivAt (fun t => 2 * log (z t)) (b_e s - b_o s) s := by
    intro s hs'
    have hsm := Ioo_subset_Icc_self hs'
    have hd : HasDerivAt z (z' s) s := (hz_deriv s hsm).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
    have hlog := (hd.log (hz_pos s hsm).ne').const_mul 2
    convert hlog using 1
    rw [hlog_eq s hsm]; ring
  have hF_cont : ContinuousOn (fun t => 2 * log (z t)) (Icc s₁ s₂) :=
    continuousOn_const.mul fun s hs' => (hz_cont s hs').log (hz_pos s hs').ne'
  have hftc : (∫ s in s₁..s₂, (b_e s - b_o s)) = 2 * (log (z s₂) - log (z s₁)) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv
      ((hbe_cont.sub hbo_cont).intervalIntegrable_of_Icc hs)
    rw [h]; ring
  have hlog_diff : log (z s₂) - log (z s₁) ≤ 2 * A * log Q := by
    have h1 : log (z s₂) ≤ A * log Q := by
      calc log (z s₂) ≤ log (Q ^ A) := log_le_log (hz_pos s₂ (right_mem_Icc.mpr hs)) hz_hi
        _ = A * log Q := Real.log_rpow hQpos A
    have h2 : -A * log Q ≤ log (z s₁) := by
      calc -A * log Q = log (Q ^ (-A)) := (Real.log_rpow hQpos (-A)).symm
        _ ≤ log (z s₁) := log_le_log (Real.rpow_pos_of_pos hQpos _) hz_lo
    linarith
  have hbo_int : (∫ s in s₁..s₂, b_o s) ≤ C₀ * (∫ s in s₁..s₂, η s) := by
    calc (∫ s in s₁..s₂, b_o s) ≤ ∫ s in s₁..s₂, C₀ * η s :=
          intervalIntegral.integral_mono_on hs (hbo_cont.intervalIntegrable_of_Icc hs)
            ((continuousOn_const.mul hη_cont).intervalIntegrable_of_Icc hs) hbo_le
      _ = C₀ * (∫ s in s₁..s₂, η s) := intervalIntegral.integral_const_mul _ _
  have hsplit : (∫ s in s₁..s₂, (η s + b_e s + b_o s)) =
      (∫ s in s₁..s₂, η s) + 2 * (∫ s in s₁..s₂, b_o s) + (∫ s in s₁..s₂, (b_e s - b_o s)) := by
    have hηi : IntervalIntegrable η volume s₁ s₂ := hη_cont.intervalIntegrable_of_Icc hs
    have hbei : IntervalIntegrable b_e volume s₁ s₂ := hbe_cont.intervalIntegrable_of_Icc hs
    have hboi : IntervalIntegrable b_o volume s₁ s₂ := hbo_cont.intervalIntegrable_of_Icc hs
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hηi (hboi.const_mul 2),
      ← intervalIntegral.integral_add (hηi.add (hboi.const_mul 2)) (hbei.sub hboi)]
    exact intervalIntegral.integral_congr fun s _ => by ring
  linarith

/-! ### Part 2: Stopping time `s_+`, `𝒯` decay, and post-stop integral (`sqg.tex` §9.4 `(e:domination)`) -/

/-- Logarithmic ratio bound (`sqg.tex` l.1752): for `0 < κ₂ ≤ κ₁`,
`ellRaw κ₂ / ellRaw κ₁ ≤ 1 + log (κ₁ / κ₂)`. -/
theorem ellRaw_ratio_le_one_add_log {κ₁ κ₂ : ℝ} (h₂ : 0 < κ₂) (hle : κ₂ ≤ κ₁) :
    ellRaw κ₂ / ellRaw κ₁ ≤ 1 + log (κ₁ / κ₂) := by
  have h1 := ellRaw_le_add_log_ratio h₂ hle
  have hge1 : 1 ≤ ellRaw κ₁ := ellRaw_ge_one κ₁
  have hpos1 : 0 < ellRaw κ₁ := ellRaw_pos κ₁
  have hlog_nn : 0 ≤ log (κ₁ / κ₂) := log_nonneg ((one_le_div h₂).mpr hle)
  rw [div_le_iff₀ hpos1]
  nlinarith

/-- Decay of `√(κ₂/κ₁) * (ℓ_{κ₂}/ℓ_{κ₁}) ≤ 4 * (κ₂/κ₁)^{1/4}` (`sqg.tex` l.1749–1753),
giving the `1/4`-power decay of `𝒯(s₂)/𝒯(s₁)` for `s₂ ≥ s₁`. -/
theorem sqrt_kappa_ell_decay {κ₁ κ₂ : ℝ} (h₂ : 0 < κ₂) (hle : κ₂ ≤ κ₁) :
    √(κ₂ / κ₁) * (ellRaw κ₂ / ellRaw κ₁) ≤ 4 * (κ₂ / κ₁) ^ (1 / 4 : ℝ) := by
  have h₁ : 0 < κ₁ := lt_of_lt_of_le h₂ hle
  have hr_ge1 : 1 ≤ κ₁ / κ₂ := (one_le_div h₂).mpr hle
  have hr_pos : 0 < κ₁ / κ₂ := by positivity
  -- `1 + log r ≤ 4 * r^{1/4}` since `log r = 4 * log(r^{1/4}) ≤ 4 * (r^{1/4} - 1)`
  have hlog_bd : 1 + log (κ₁ / κ₂) ≤ 4 * (κ₁ / κ₂) ^ (1 / 4 : ℝ) := by
    have h1 : log (κ₁ / κ₂) = 4 * log ((κ₁ / κ₂) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow hr_pos]; ring
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hr_pos (1 / 4 : ℝ))
    linarith
  have hrat := (ellRaw_ratio_le_one_add_log h₂ hle).trans hlog_bd
  have hsq_eq : √(κ₂ / κ₁) * (κ₁ / κ₂) ^ (1 / 4 : ℝ) = (κ₂ / κ₁) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hinv : κ₁ / κ₂ = (κ₂ / κ₁)⁻¹ := by field_simp
    rw [hinv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1; norm_num
  calc √(κ₂ / κ₁) * (ellRaw κ₂ / ellRaw κ₁)
      ≤ √(κ₂ / κ₁) * (4 * (κ₁ / κ₂) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrat (sqrt_nonneg _)
    _ = 4 * (√(κ₂ / κ₁) * (κ₁ / κ₂) ^ (1 / 4 : ℝ)) := by ring
    _ = 4 * (κ₂ / κ₁) ^ (1 / 4 : ℝ) := by rw [hsq_eq]

/-- Post-stop growth integral (`sqg.tex` `(e:domination)` second half, l.1740 & l.1754):
if `κ' = -η κ` with `κ > 0`, and `σ(s) ≤ M * (κ(s) / κ(s_+))^{1/4} * η(s)` on `[s_+, s']`, then
`∫_{s_+}^{s'} σ ≤ 4 * M` (uniformly bounded independent of `Q` and `s' - s_+`!). -/
theorem integral_sigma_after_stop {κ η σ : ℝ → ℝ} {s_p s' M : ℝ}
    (hs : s_p ≤ s') (hM : 0 ≤ M)
    (hκ_pos : ∀ s ∈ Icc s_p s', 0 < κ s)
    (hκ_deriv : ∀ s ∈ Icc s_p s', HasDerivWithinAt κ (-(η s * κ s)) (Icc s_p s') s)
    (hη_cont : ContinuousOn η (Icc s_p s'))
    (hσ_cont : ContinuousOn σ (Icc s_p s'))
    (hσ_le : ∀ s ∈ Icc s_p s', σ s ≤ M * (κ s / κ s_p) ^ (1 / 4 : ℝ) * η s) :
    (∫ s in s_p..s', σ s) ≤ 4 * M := by
  have hκ_cont : ContinuousOn κ (Icc s_p s') := fun s hs' => (hκ_deriv s hs').continuousWithinAt
  have hκp_pos : 0 < κ s_p := hκ_pos s_p (left_mem_Icc.mpr hs)
  let F : ℝ → ℝ := fun s => -(4 * M * (κ s / κ s_p) ^ (1 / 4 : ℝ))
  have hF_deriv : ∀ s ∈ Ioo s_p s',
      HasDerivAt F (M * (κ s / κ s_p) ^ (1 / 4 : ℝ) * η s) s := by
    intro s hs'
    have hsm := Ioo_subset_Icc_self hs'
    have hκs : 0 < κ s := hκ_pos s hsm
    have hdκ : HasDerivAt κ (-(η s * κ s)) s := (hκ_deriv s hsm).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
    have hdiv : HasDerivAt (fun t => κ t / κ s_p) (-(η s * κ s) / κ s_p) s := hdκ.div_const (κ s_p)
    have hrp : HasDerivAt (fun t => (κ t / κ s_p) ^ (1 / 4 : ℝ))
        ((1 / 4 : ℝ) * (κ s / κ s_p) ^ ((1 / 4 : ℝ) - 1) * (-(η s * κ s) / κ s_p)) s := by
      convert hdiv.rpow_const (p := (1 / 4 : ℝ)) (Or.inl (div_pos hκs hκp_pos).ne') using 1; ring
    have hmul := (hrp.const_mul (4 * M)).neg
    have hfn : F = -fun t => 4 * M * (κ t / κ s_p) ^ (1 / 4 : ℝ) := rfl
    rw [hfn]
    convert hmul using 1
    have hr_pos : 0 < κ s / κ s_p := div_pos hκs hκp_pos
    have hpow : (κ s / κ s_p) ^ ((1 / 4 : ℝ) - 1) * (κ s / κ s_p) = (κ s / κ s_p) ^ (1 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (κ s / κ s_p)]
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have hsimp : -(4 * M * ((1 / 4 : ℝ) * (κ s / κ s_p) ^ ((1 / 4 : ℝ) - 1) * (-(η s * κ s) / κ s_p))) =
        M * ((κ s / κ s_p) ^ ((1 / 4 : ℝ) - 1) * (κ s / κ s_p)) * η s := by ring
    rw [hsimp, hpow]
  have hRHS_cont : ContinuousOn (fun s => M * (κ s / κ s_p) ^ (1 / 4 : ℝ) * η s) (Icc s_p s') :=
    (continuousOn_const.mul ((hκ_cont.div_const (κ s_p)).rpow_const fun s hs' =>
      Or.inl (div_pos (hκ_pos s hs') hκp_pos).ne')).mul hη_cont
  have hF_cont : ContinuousOn F (Icc s_p s') :=
    (continuousOn_const.mul ((hκ_cont.div_const (κ s_p)).rpow_const fun s hs' =>
      Or.inl (div_pos (hκ_pos s hs') hκp_pos).ne')).neg
  have hint := intervalIntegral.integral_mono_on hs (hσ_cont.intervalIntegrable_of_Icc (μ := volume) hs)
    (hRHS_cont.intervalIntegrable_of_Icc (μ := volume) hs) hσ_le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hF_cont hF_deriv
    (hRHS_cont.intervalIntegrable_of_Icc hs)] at hint
  dsimp [F] at hint
  rw [div_self hκp_pos.ne', Real.one_rpow, mul_one] at hint
  have hnn : 0 ≤ 4 * M * (κ s' / κ s_p) ^ (1 / 4 : ℝ) := by
    have := hκ_pos s' (right_mem_Icc.mpr hs)
    positivity
  linarith

/-! ### Part 3: Riccati cone invariant & sharp alignment cone (`sqg.tex` §9.4 & `(e:aligncone)`) -/

/-- Riccati cone invariant (`sqg.tex` l.1773–1777):
if `g : ℝ → ℝ` is continuous and differentiable on `[s_-, s_+]` with `g(s_-) ≤ 1/10`,
`0 ≤ g(s)`, and `g'(s) ≤ -σ(s) g(s) + ℰ(s) (1 + g(s))²` where `σ(s) ≥ 100 ℰ(s) ≥ 0`,
then `g(s) ≤ 1/10` for all `s ∈ [s_-, s_+]`. -/
theorem riccati_cone_invariant {g g' σ ℰ : ℝ → ℝ} {s_m s_p : ℝ} (_hs : s_m ≤ s_p)
    (hg_init : g s_m ≤ 1 / 10)
    (hg_deriv : ∀ s ∈ Icc s_m s_p, HasDerivWithinAt g (g' s) (Icc s_m s_p) s)
    (hℰ_nn : ∀ s ∈ Icc s_m s_p, 0 ≤ ℰ s)
    (hdom : ∀ s ∈ Icc s_m s_p, 100 * ℰ s ≤ σ s)
    (hric : ∀ s ∈ Icc s_m s_p, g' s ≤ -(σ s * g s) + ℰ s * (1 + g s) ^ 2) :
    ∀ s ∈ Icc s_m s_p, g s ≤ 1 / 10 := by
  have hg_cont : ContinuousOn g (Icc s_m s_p) := fun t ht => (hg_deriv t ht).continuousWithinAt
  intro s hs_m
  by_contra hgt
  push Not at hgt
  -- First pick `s₁ ∈ [s_m, s]` with `1/10 < g s₁ ≤ 1/5` by IVT
  have hex_s1 : ∃ s₁ ∈ Icc s_m s, 1 / 10 < g s₁ ∧ g s₁ ≤ 1 / 5 := by
    by_cases hle5 : g s ≤ 1 / 5
    · exact ⟨s, ⟨hs_m.1, le_rfl⟩, hgt, hle5⟩
    · push Not at hle5
      have hmem : (3 / 20 : ℝ) ∈ Icc (g s_m) (g s) := ⟨by linarith, by linarith⟩
      obtain ⟨s₁, hs₁_m, hs₁_eq⟩ := intermediate_value_Icc hs_m.1
        (hg_cont.mono (Icc_subset_Icc le_rfl hs_m.2)) hmem
      exact ⟨s₁, hs₁_m, by linarith, by linarith⟩
  obtain ⟨s₁, hs₁_m, hgt1, hle1⟩ := hex_s1
  -- Let `s₀ = sSup {t ∈ Icc s_m s₁ | g t ≤ 1/10}`
  let Sset := {t ∈ Icc s_m s₁ | g t ≤ 1 / 10}
  have hS_ne : Sset.Nonempty := ⟨s_m, ⟨le_rfl, hs₁_m.1⟩, hg_init⟩
  have hS_bdd : BddAbove Sset := ⟨s₁, fun t ht => ht.1.2⟩
  set s₀ := sSup Sset
  have hs₀_lo : s_m ≤ s₀ := le_csSup hS_bdd ⟨⟨le_rfl, hs₁_m.1⟩, hg_init⟩
  have hs₀_hi : s₀ ≤ s₁ := csSup_le hS_ne fun t ht => ht.1.2
  have hs₀_le : g s₀ ≤ 1 / 10 := by
    have hcl : IsClosed Sset := by
      have h1 : Sset = Icc s_m s₁ ∩ g ⁻¹' Iic (1 / 10) := rfl
      rw [h1]
      exact (hg_cont.mono (Icc_subset_Icc le_rfl (hs₁_m.2.trans hs_m.2))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    exact (hcl.csSup_mem hS_ne hS_bdd).2
  have hs₀_lt : s₀ < s₁ := lt_of_le_of_ne hs₀_hi fun heq => by rw [heq] at hs₀_le; linarith
  -- On `(s₀, s₁]`, we have `1/10 < g t`; pick the first time if any `g t > 1/5`? Actually we can
  -- refine `s₁` to `inf {t ∈ (s₀, s₁] | g t ≥ 1/5}` or simply take `s₂ ∈ (s₀, s₁]` with `g ≤ 1/5` on `[s₀, s₂]`!
  have hopen : ∃ s₂ ∈ Ioc s₀ s₁, ∀ t ∈ Icc s₀ s₂, g t ≤ 1 / 5 := by
    have hcont_s0 : ContinuousWithinAt g (Icc s₀ s₁) s₀ :=
      (hg_cont s₀ ⟨hs₀_lo, hs₀_hi.trans (hs₁_m.2.trans hs_m.2)⟩).mono
        (Icc_subset_Icc hs₀_lo (hs₁_m.2.trans hs_m.2))
    have hnhds : {t | g t < 1 / 5} ∈ 𝓝[Icc s₀ s₁] s₀ :=
      hcont_s0 (Iio_mem_nhds (by linarith : g s₀ < 1 / 5))
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
    let s₂ := min s₁ (s₀ + δ / 2)
    have hs₂_gt : s₀ < s₂ := lt_min hs₀_lt (by linarith)
    have hs₂_le : s₂ ≤ s₁ := min_le_left _ _
    refine ⟨s₂, ⟨hs₂_gt, hs₂_le⟩, fun t ht => ?_⟩
    have ht_dist : dist t s₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
      have : s₂ ≤ s₀ + δ / 2 := min_le_right _ _
      linarith [ht.2]
    have ht_mem : t ∈ Icc s₀ s₁ := ⟨ht.1, ht.2.trans hs₂_le⟩
    exact (hδ_sub ⟨ht_dist, ht_mem⟩).le
  obtain ⟨s₂, ⟨hs₂_gt, hs₂_le⟩, hg_le5⟩ := hopen
  -- For every `t ∈ Ioo s₀ s₂`, `1/10 < g t ≤ 1/5`, hence `g' t ≤ 0`!
  have hanti : AntitoneOn g (Icc s₀ s₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s₀ s₂)
    · exact hg_cont.mono (Icc_subset_Icc hs₀_lo (hs₂_le.trans (hs₁_m.2.trans hs_m.2)))
    · intro t ht
      rw [interior_Icc] at ht
      have htm : t ∈ Ioo s_m s_p := ⟨lt_of_le_of_lt hs₀_lo ht.1,
        lt_of_lt_of_le ht.2 (hs₂_le.trans (hs₁_m.2.trans hs_m.2))⟩
      exact ((hg_deriv t (Ioo_subset_Icc_self htm)).hasDerivAt
        (Icc_mem_nhds htm.1 htm.2)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htm : t ∈ Ioo s_m s_p := ⟨lt_of_le_of_lt hs₀_lo ht.1,
        lt_of_lt_of_le ht.2 (hs₂_le.trans (hs₁_m.2.trans hs_m.2))⟩
      have htc : t ∈ Icc s_m s_p := Ioo_subset_Icc_self htm
      rw [((hg_deriv t htc).hasDerivAt (Icc_mem_nhds htm.1 htm.2)).deriv]
      have hgt_t : 1 / 10 < g t := by
        by_contra hle_t; push Not at hle_t
        have hmem_S : t ∈ Sset := ⟨⟨hs₀_lo.trans ht.1.le, ht.2.le.trans hs₂_le⟩, hle_t⟩
        have ht_le : t ≤ s₀ := le_csSup hS_bdd hmem_S
        linarith [ht.1]
      have hle_t : g t ≤ 1 / 5 := hg_le5 t (Ioo_subset_Icc_self ht)
      have h1 := hric t htc
      have h2 := hdom t htc
      have h3 := hℰ_nn t htc
      have h4 : 100 * ℰ t * g t ≤ σ t * g t := mul_le_mul_of_nonneg_right h2 (by linarith)
      have h5 : (1 + g t) ^ 2 ≤ 36 / 25 := by nlinarith
      have h6 : ℰ t * (1 + g t) ^ 2 ≤ ℰ t * (36 / 25) := mul_le_mul_of_nonneg_left h5 h3
      nlinarith
  have hg_s2_le : g s₂ ≤ 1 / 10 := (hanti (left_mem_Icc.mpr hs₂_gt.le) (right_mem_Icc.mpr hs₂_gt.le) hs₂_gt.le).trans hs₀_le
  have hs₂_mem : s₂ ∈ Sset := ⟨⟨hs₀_lo.trans hs₂_gt.le, hs₂_le⟩, hg_s2_le⟩
  linarith [le_csSup hS_bdd hs₂_mem]

/-- Sharp alignment cone decay on `[s_b, s_e]` (`sqg.tex` `(e:aligncone)`, lines 1858–1863):
if `0 ≤ g(s) ≤ 1/10` on `[s_b, s_e]`, `σ(s) ≥ h / 2 > 0`, `ℰ(s) ≤ ε₀`, and
`g'(s) ≤ -σ(s) g(s) + ℰ(s) (1 + g(s))²`, then for all `s ∈ [s_b, s_e]`,
`g(s) ≤ (1 / 10) * exp(-(h / 2) * (s - s_b)) + 4 * ε₀ / h`. -/
theorem riccati_sharp_align_cone {g g' σ ℰ : ℝ → ℝ} {s_b s_e h ε₀ : ℝ}
    (_hs : s_b ≤ s_e) (hh : 0 < h) (hε₀ : 0 ≤ ε₀)
    (hg_deriv : ∀ s ∈ Icc s_b s_e, HasDerivWithinAt g (g' s) (Icc s_b s_e) s)
    (hg_nn : ∀ s ∈ Icc s_b s_e, 0 ≤ g s)
    (hg_le : ∀ s ∈ Icc s_b s_e, g s ≤ 1 / 10)
    (hσ_lo : ∀ s ∈ Icc s_b s_e, h / 2 ≤ σ s)
    (hℰ_le : ∀ s ∈ Icc s_b s_e, ℰ s ≤ ε₀)
    (hric : ∀ s ∈ Icc s_b s_e, g' s ≤ -(σ s * g s) + ℰ s * (1 + g s) ^ 2) :
    ∀ s ∈ Icc s_b s_e,
      g s ≤ (1 / 10) * exp (-(h / 2) * (s - s_b)) + 4 * ε₀ / h := by
  have hg_cont : ContinuousOn g (Icc s_b s_e) := fun t ht => (hg_deriv t ht).continuousWithinAt
  -- Consider `H(t) = exp((h/2)(t - s_b)) * (g t - 4 ε₀ / h)`: its derivative is `≤ 0`!
  let H : ℝ → ℝ := fun t => exp ((h / 2) * (t - s_b)) * (g t - 4 * ε₀ / h)
  have hH_anti : AntitoneOn H (Icc s_b s_e) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s_b s_e)
    · exact ((continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn).mul
        (hg_cont.sub continuousOn_const)
    · intro t ht
      rw [interior_Icc] at ht
      have hdg : HasDerivAt g (g' t) t := (hg_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hde : HasDerivAt (fun x => exp ((h / 2) * (x - s_b))) ((h / 2) * exp ((h / 2) * (t - s_b))) t := by
        have h1 : HasDerivAt (fun x => (h / 2) * (x - s_b)) (h / 2) t := by
          simpa using ((hasDerivAt_id t).sub_const s_b).const_mul (h / 2)
        simpa [mul_comm] using h1.exp
      exact (hde.mul (hdg.sub_const _)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htc := Ioo_subset_Icc_self ht
      have hdg : HasDerivAt g (g' t) t := (hg_deriv t htc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hde : HasDerivAt (fun x => exp ((h / 2) * (x - s_b))) ((h / 2) * exp ((h / 2) * (t - s_b))) t := by
        have h1 : HasDerivAt (fun x => (h / 2) * (x - s_b)) (h / 2) t := by
          simpa using ((hasDerivAt_id t).sub_const s_b).const_mul (h / 2)
        simpa [mul_comm] using h1.exp
      have hdH : HasDerivAt H ((h / 2) * exp ((h / 2) * (t - s_b)) * (g t - 4 * ε₀ / h) +
          exp ((h / 2) * (t - s_b)) * g' t) t := hde.mul (hdg.sub_const (4 * ε₀ / h))
      rw [hdH.deriv]
      have hsq : (1 + g t) ^ 2 ≤ 2 := by nlinarith [hg_nn t htc, hg_le t htc]
      have h1 : g' t + (h / 2) * g t ≤ 2 * ε₀ := by
        have hric' := hric t htc
        have hσ' : (h / 2) * g t ≤ σ t * g t := mul_le_mul_of_nonneg_right (hσ_lo t htc) (hg_nn t htc)
        have hℰ' : ℰ t * (1 + g t) ^ 2 ≤ ε₀ * 2 := by
          calc ℰ t * (1 + g t) ^ 2 ≤ ε₀ * (1 + g t) ^ 2 :=
                mul_le_mul_of_nonneg_right (hℰ_le t htc) (sq_nonneg _)
            _ ≤ ε₀ * 2 := mul_le_mul_of_nonneg_left hsq hε₀
        linarith
      have hfac : (h / 2) * exp ((h / 2) * (t - s_b)) * (g t - 4 * ε₀ / h) +
          exp ((h / 2) * (t - s_b)) * g' t =
          exp ((h / 2) * (t - s_b)) * (g' t + (h / 2) * g t - 2 * ε₀) := by
        field_simp [hh.ne']; ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  intro s hs_m
  have hle := hH_anti (left_mem_Icc.mpr (hs_m.1.trans hs_m.2)) hs_m hs_m.1
  dsimp [H] at hle
  rw [sub_self, mul_zero, exp_zero, one_mul] at hle
  have hpos : 0 < exp ((h / 2) * (s - s_b)) := exp_pos _
  have hinv : exp (-(h / 2) * (s - s_b)) * exp ((h / 2) * (s - s_b)) = 1 := by
    rw [← exp_add]; convert exp_zero using 2; ring
  have hmul := mul_le_mul_of_nonneg_left hle (exp_pos (-(h / 2) * (s - s_b))).le
  rw [← mul_assoc, hinv, one_mul] at hmul
  have hinit : g s_b - 4 * ε₀ / h ≤ 1 / 10 := by
    have := hg_le s_b (left_mem_Icc.mpr (hs_m.1.trans hs_m.2))
    have : 0 ≤ 4 * ε₀ / h := by positivity
    linarith
  have hmul2 := mul_le_mul_of_nonneg_left hinit (exp_pos (-(h / 2) * (s - s_b))).le
  linarith

/-! ### Part 4: Triangular decoupling and forward/backward ODE kernels (`sqg.tex` `(e:mixed)`–`(e:backkernel)`) -/

/-- Exact triangular decoupling algebraic identity (`sqg.tex` `(e:mixed)`, lines 1778–1786):
on any real Banach space `E`, if `Γ` satisfies the Riccati equation
`Γ' = L Γ + ζ - (σ + α₀ + β Γ) • Γ` and `(Ỹ, u)` solves the triangular system
- `Ỹ' = L Ỹ - (β Ỹ) • Γ + F_c - F_+ • Γ`
- `u' = (σ + α₀ + β Γ) * u + β Ỹ + F_+`
then `Y := u • Γ + Ỹ` and `u` solve the original coupled forced system `(e:split)`:
- `u' = (σ + α₀) * u + β Y + F_+`
- `Y' = L Y + u • ζ + F_c`! -/
theorem triangular_decoupling_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (β : E →L[ℝ] ℝ) (ζ F_c Γ Γ' Ytilde Ytilde' : E)
    (σ α₀ F_p u u' : ℝ)
    (hΓ : Γ' = L Γ + ζ - (σ + α₀ + β Γ) • Γ)
    (hYtilde : Ytilde' = L Ytilde - (β Ytilde) • Γ + F_c - F_p • Γ)
    (hu : u' = (σ + α₀ + β Γ) * u + β Ytilde + F_p) :
    let Y := u • Γ + Ytilde
    let Y' := u' • Γ + u • Γ' + Ytilde'
    u' = (σ + α₀) * u + β Y + F_p ∧
    Y' = L Y + u • ζ + F_c := by
  intro Y Y'
  constructor
  · dsimp [Y]; rw [map_add, map_smul, smul_eq_mul, hu]; ring
  · dsimp [Y, Y']
    rw [hΓ, hYtilde, hu, map_add, map_smul]
    module

/-- Forward Grönwall ODE bound (`sqg.tex` l.1787):
if `y' ≤ r * y + f` on `[s₁, s₂]` with `r, f` continuous and `r ≥ 0`, then for all `s ∈ [s₁, s₂]`,
`y(s) ≤ exp(∫_{s₁}^{s} r) * (y(s₁) + ∫_{s₁}^{s} f)` (when `f ≥ 0`). -/
theorem forward_gronwall_ode {y y' r f : ℝ → ℝ} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hy_deriv : ∀ s ∈ Icc s₁ s₂, HasDerivWithinAt y (y' s) (Icc s₁ s₂) s)
    (hr_cont : ContinuousOn r (Icc s₁ s₂))
    (hf_cont : ContinuousOn f (Icc s₁ s₂))
    (hr_nn : ∀ s ∈ Icc s₁ s₂, 0 ≤ r s)
    (hf_nn : ∀ s ∈ Icc s₁ s₂, 0 ≤ f s)
    (hode : ∀ s ∈ Icc s₁ s₂, y' s ≤ r s * y s + f s) :
    ∀ s ∈ Icc s₁ s₂,
      y s ≤ exp (∫ w in s₁..s, r w) * (y s₁ + ∫ w in s₁..s, f w) := by
  have hy_cont : ContinuousOn y (Icc s₁ s₂) := fun t ht => (hy_deriv t ht).continuousWithinAt
  have hr_int : ∀ t ∈ Icc s₁ s₂, IntervalIntegrable r volume s₁ t := fun t ht =>
    (hr_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hf_int : ∀ t ∈ Icc s₁ s₂, IntervalIntegrable f volume s₁ t := fun t ht =>
    (hf_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  let R : ℝ → ℝ := fun t => ∫ w in s₁..t, r w
  have hR_deriv : ∀ t ∈ Ioo s₁ s₂, HasDerivAt R (r t) t := by
    intro t ht
    exact intervalIntegral.integral_hasDerivAt_right (hr_int t (Ioo_subset_Icc_self ht))
      ((hr_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hr_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hR_cont : ContinuousOn R (Icc s₁ s₂) := by
    intro t ht
    have h1 := intervalIntegral.continuousOn_primitive_interval' (hr_cont.intervalIntegrable_of_Icc (μ := volume) hs)
      (by rw [uIcc_of_le hs]; exact left_mem_Icc.mpr hs)
    rw [uIcc_of_le hs] at h1
    exact h1 t ht
  have hR_nn : ∀ t ∈ Icc s₁ s₂, 0 ≤ R t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun w hw => hr_nn w ⟨hw.1, hw.2.trans ht.2⟩
  -- Let `H(t) = exp(-R t) * y t - ∫_{s₁}^t f w dw`: on `(s₁, s₂)`, `H' t ≤ 0`!
  let H : ℝ → ℝ := fun t => exp (-R t) * y t - ∫ w in s₁..t, f w
  have hF_cont : ContinuousOn (fun t => ∫ w in s₁..t, f w) (Icc s₁ s₂) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (hf_cont.intervalIntegrable_of_Icc (μ := volume) hs)
      (by rw [uIcc_of_le hs]; exact left_mem_Icc.mpr hs)
    rwa [uIcc_of_le hs] at h1
  have hF_deriv : ∀ t ∈ Ioo s₁ s₂, HasDerivAt (fun x => ∫ w in s₁..x, f w) (f t) t := by
    intro t ht
    exact intervalIntegral.integral_hasDerivAt_right (hf_int t (Ioo_subset_Icc_self ht))
      ((hf_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hf_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hH_anti : AntitoneOn H (Icc s₁ s₂) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc s₁ s₂)
    · exact ((continuous_exp.comp_continuousOn hR_cont.neg).mul hy_cont).sub hF_cont
    · intro t ht
      rw [interior_Icc] at ht
      have hde := (hR_deriv t ht).neg.exp
      have hdy := (hy_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      exact ((hde.mul hdy).sub (hF_deriv t ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htc := Ioo_subset_Icc_self ht
      have hde := (hR_deriv t ht).neg.exp
      have hdy := (hy_deriv t htc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hdH : HasDerivAt H (exp (-R t) * (-r t) * y t + exp (-R t) * y' t - f t) t :=
        (hde.mul hdy).sub (hF_deriv t ht)
      rw [hdH.deriv]
      have hexp_le1 : exp (-R t) ≤ 1 := exp_le_one_iff.mpr (by linarith [hR_nn t htc])
      have h1 : exp (-R t) * (y' t - r t * y t) ≤ exp (-R t) * f t :=
        mul_le_mul_of_nonneg_left (by linarith [hode t htc]) (exp_pos _).le
      have h2 : exp (-R t) * f t ≤ f t := by
        calc exp (-R t) * f t ≤ 1 * f t := mul_le_mul_of_nonneg_right hexp_le1 (hf_nn t htc)
          _ = f t := one_mul _
      linarith
  intro s hs_m
  have hle := hH_anti (left_mem_Icc.mpr hs) hs_m hs_m.1
  dsimp [H, R] at hle
  rw [intervalIntegral.integral_same, intervalIntegral.integral_same, neg_zero, exp_zero, one_mul, sub_zero] at hle
  have hmul := mul_le_mul_of_nonneg_left (show exp (-(∫ w in s₁..s, r w)) * y s ≤ y s₁ + ∫ w in s₁..s, f w by linarith)
    (exp_pos (∫ w in s₁..s, r w)).le
  have hinv : exp (∫ w in s₁..s, r w) * exp (-(∫ w in s₁..s, r w)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [← mul_assoc, hinv, one_mul] at hmul
  exact hmul

/-- Backward exponential-kernel ODE bound (`sqg.tex` `(e:backkernel)`, lines 1787–1790):
if `u : ℝ → ℝ` solves `u'(s) = (σ(s) + α(s)) u(s) + g(s)` on `[s_-, s_+]` with `|α(s)| ≤ r(s)`
(`r ≥ 0`) and `u(s_+) = b`, then for all `s ∈ [s_-, s_+]`,
`|u(s)| ≤ exp(∫_s^{s_+} r) * (exp(-∫_s^{s_+} σ) * |b| + ∫_s^{s_+} exp(-∫_s^v σ) * |g(v)| dv)`.
(Proof: exact variation-of-constants integrating factor `E(t) = exp(-∫_{s_-}^t (σ + α))`!) -/
theorem backward_exp_kernel_ode {u u' σ α r g : ℝ → ℝ} {s_m s_p : ℝ} (hs : s_m ≤ s_p)
    (hu_deriv : ∀ s ∈ Icc s_m s_p, HasDerivWithinAt u (u' s) (Icc s_m s_p) s)
    (hσ_cont : ContinuousOn σ (Icc s_m s_p))
    (hα_cont : ContinuousOn α (Icc s_m s_p))
    (hr_cont : ContinuousOn r (Icc s_m s_p))
    (hg_cont : ContinuousOn g (Icc s_m s_p))
    (hα_bd : ∀ s ∈ Icc s_m s_p, |α s| ≤ r s)
    (hode : ∀ s ∈ Icc s_m s_p, u' s = (σ s + α s) * u s + g s) :
    ∀ s ∈ Icc s_m s_p,
      |u s| ≤ exp (∫ w in s..s_p, r w) *
        (exp (-(∫ w in s..s_p, σ w)) * |u s_p| +
          ∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * |g v|) := by
  have hu_cont : ContinuousOn u (Icc s_m s_p) := fun t ht => (hu_deriv t ht).continuousWithinAt
  have hσα_cont : ContinuousOn (fun t => σ t + α t) (Icc s_m s_p) := hσ_cont.add hα_cont
  let Φ : ℝ → ℝ := fun t => ∫ w in s_m..t, (σ w + α w)
  have hΦ_int : ∀ t ∈ Icc s_m s_p, IntervalIntegrable (fun w => σ w + α w) volume s_m t := fun t ht =>
    (hσα_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have hΦ_deriv : ∀ t ∈ Ioo s_m s_p, HasDerivAt Φ (σ t + α t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right (hΦ_int t (Ioo_subset_Icc_self ht))
      ((hσα_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hσα_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
  have hΦ_cont : ContinuousOn Φ (Icc s_m s_p) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval' (hσα_cont.intervalIntegrable_of_Icc (μ := volume) hs)
      (by rw [uIcc_of_le hs]; exact left_mem_Icc.mpr hs)
    rwa [uIcc_of_le hs] at h1
  -- Exact identity: `d/dt (exp(-Φ t) * u t) = exp(-Φ t) * g t`
  have hprod_deriv : ∀ t ∈ Ioo s_m s_p,
      HasDerivAt (fun x => exp (-Φ x) * u x) (exp (-Φ t) * g t) t := by
    intro t ht
    have htc := Ioo_subset_Icc_self ht
    have h1 : HasDerivAt (fun x => exp (-Φ x) * u x)
        (exp (-Φ t) * (-(σ t + α t)) * u t + exp (-Φ t) * u' t) t :=
      (hΦ_deriv t ht).neg.exp.mul ((hu_deriv t htc).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have hval : exp (-Φ t) * (-(σ t + α t)) * u t + exp (-Φ t) * u' t = exp (-Φ t) * g t := by
      rw [hode t htc]; ring
    rwa [hval] at h1
  have hprod_cont : ContinuousOn (fun x => exp (-Φ x) * u x) (Icc s_m s_p) :=
    (continuous_exp.comp_continuousOn hΦ_cont.neg).mul hu_cont
  have hint_g_cont : ContinuousOn (fun x => exp (-Φ x) * g x) (Icc s_m s_p) :=
    (continuous_exp.comp_continuousOn hΦ_cont.neg).mul hg_cont
  intro s hs_m
  -- Integrate from `s` to `s_p`: `exp(-Φ s_p) u s_p - exp(-Φ s) u s = ∫_s^{s_p} exp(-Φ v) g v dv`
  have hsub : Icc s s_p ⊆ Icc s_m s_p := Icc_subset_Icc hs_m.1 le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_m.2
    (hprod_cont.mono hsub)
    (fun t ht => hprod_deriv t ⟨lt_of_le_of_lt hs_m.1 ht.1, ht.2⟩)
    ((hint_g_cont.mono hsub).intervalIntegrable_of_Icc hs_m.2)
  -- Multiply by `exp(Φ s)`: `u s = exp(Φ s - Φ s_p) u s_p - ∫_s^{s_p} exp(Φ s - Φ v) g v dv`
  have hu_eq : u s = exp (Φ s - Φ s_p) * u s_p - ∫ v in s..s_p, exp (Φ s - Φ v) * g v := by
    have h1 : exp (-Φ s) * u s = exp (-Φ s_p) * u s_p - ∫ v in s..s_p, exp (-Φ v) * g v := by linarith
    have h2 := congrArg (fun x => exp (Φ s) * x) h1
    have hinv : exp (Φ s) * (exp (-Φ s) * u s) = u s := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    have hA : exp (Φ s) * (exp (-Φ s_p) * u s_p) = exp (Φ s - Φ s_p) * u s_p := by
      rw [← mul_assoc, ← exp_add, sub_eq_add_neg]
    have hB : exp (Φ s) * (∫ v in s..s_p, exp (-Φ v) * g v) = ∫ v in s..s_p, exp (Φ s - Φ v) * g v := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ => by rw [← mul_assoc, ← exp_add, sub_eq_add_neg]
    rw [hinv, mul_sub, hA, hB] at h2
    exact h2
  -- Bound `Φ s - Φ v = -∫_s^v (σ + α) ≤ ∫_s^{s_p} r - ∫_s^v σ` for every `v ∈ [s, s_p]`
  have hΦ_diff : ∀ v ∈ Icc s s_p,
      exp (Φ s - Φ v) ≤ exp (∫ w in s..s_p, r w) * exp (-(∫ w in s..v, σ w)) := by
    intro v hv
    have hΦ_split : Φ v - Φ s = ∫ w in s..v, (σ w + α w) := by
      dsimp [Φ]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hΦ_int s hs_m)
        ((hσα_cont.mono (Icc_subset_Icc hs_m.1 (hv.2.trans le_rfl))).intervalIntegrable_of_Icc hv.1)
      linarith
    have hsplit_sum : (∫ w in s..v, (σ w + α w)) = (∫ w in s..v, σ w) + (∫ w in s..v, α w) :=
      intervalIntegral.integral_add
        ((hσ_cont.mono (Icc_subset_Icc hs_m.1 hv.2)).intervalIntegrable_of_Icc hv.1)
        ((hα_cont.mono (Icc_subset_Icc hs_m.1 hv.2)).intervalIntegrable_of_Icc hv.1)
    have hα_int_le : -(∫ w in s..v, α w) ≤ ∫ w in s..s_p, r w := by
      have h1 : -(∫ w in s..v, α w) ≤ ∫ w in s..v, r w := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_mono_on hv.1
          (((hα_cont.mono (Icc_subset_Icc hs_m.1 hv.2)).neg).intervalIntegrable_of_Icc hv.1)
          ((hr_cont.mono (Icc_subset_Icc hs_m.1 hv.2)).intervalIntegrable_of_Icc hv.1)
          fun w hw => (neg_le_abs (α w)).trans (hα_bd w ⟨hs_m.1.trans hw.1, hw.2.trans hv.2⟩)
      have h2 : (∫ w in s..v, r w) ≤ ∫ w in s..s_p, r w := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hr_cont.mono (Icc_subset_Icc hs_m.1 hv.2)).intervalIntegrable_of_Icc (μ := volume) hv.1)
          ((hr_cont.mono (Icc_subset_Icc (hs_m.1.trans hv.1) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hv.2)
        have hnn : 0 ≤ ∫ w in v..s_p, r w := intervalIntegral.integral_nonneg hv.2 fun w hw =>
          (abs_nonneg _).trans (hα_bd w ⟨(hs_m.1.trans hv.1).trans hw.1, hw.2⟩)
        linarith
      exact h1.trans h2
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have h1 : |u s| ≤ exp (Φ s - Φ s_p) * |u s_p| + ∫ v in s..s_p, exp (Φ s - Φ v) * |g v| := by
    rw [hu_eq]
    calc |exp (Φ s - Φ s_p) * u s_p - ∫ v in s..s_p, exp (Φ s - Φ v) * g v|
        ≤ |exp (Φ s - Φ s_p) * u s_p| + |∫ v in s..s_p, exp (Φ s - Φ v) * g v| := abs_sub _ _
      _ = exp (Φ s - Φ s_p) * |u s_p| + |∫ v in s..s_p, exp (Φ s - Φ v) * g v| := by
          rw [abs_mul, abs_of_pos (exp_pos _)]
      _ ≤ exp (Φ s - Φ s_p) * |u s_p| + ∫ v in s..s_p, |exp (Φ s - Φ v) * g v| := by
          gcongr; exact intervalIntegral.abs_integral_le_integral_abs hs_m.2
      _ = exp (Φ s - Φ s_p) * |u s_p| + ∫ v in s..s_p, exp (Φ s - Φ v) * |g v| := by
          congr 1; refine intervalIntegral.integral_congr fun v _ => ?_
          rw [abs_mul, abs_of_pos (exp_pos _)]
  have h2 : exp (Φ s - Φ s_p) * |u s_p| ≤
      exp (∫ w in s..s_p, r w) * (exp (-(∫ w in s..s_p, σ w)) * |u s_p|) := by
    have := mul_le_mul_of_nonneg_right (hΦ_diff s_p (right_mem_Icc.mpr hs_m.2)) (abs_nonneg (u s_p))
    linarith
  have h3 : (∫ v in s..s_p, exp (Φ s - Φ v) * |g v|) ≤
      exp (∫ w in s..s_p, r w) * (∫ v in s..s_p, exp (-(∫ w in s..v, σ w)) * |g v|) := by
    rw [← intervalIntegral.integral_const_mul]
    have hcontL : ContinuousOn (fun v => exp (Φ s - Φ v) * |g v|) (Icc s s_p) :=
      (continuous_exp.comp_continuousOn (continuousOn_const.sub (hΦ_cont.mono hsub))).mul
        (hg_cont.mono hsub).abs
    have hSig_cont : ContinuousOn (fun v => ∫ w in s..v, σ w) (Icc s s_p) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval'
        ((hσ_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hs_m.2)
        (by rw [uIcc_of_le hs_m.2]; exact left_mem_Icc.mpr hs_m.2)
      rwa [uIcc_of_le hs_m.2] at h1
    have hcontR : ContinuousOn (fun v => exp (∫ w in s..s_p, r w) * (exp (-(∫ w in s..v, σ w)) * |g v|)) (Icc s s_p) :=
      continuousOn_const.mul ((continuous_exp.comp_continuousOn hSig_cont.neg).mul (hg_cont.mono hsub).abs)
    refine intervalIntegral.integral_mono_on hs_m.2 (hcontL.intervalIntegrable_of_Icc hs_m.2)
      (hcontR.intervalIntegrable_of_Icc hs_m.2) fun v hv => ?_
    calc exp (Φ s - Φ v) * |g v|
        ≤ (exp (∫ w in s..s_p, r w) * exp (-(∫ w in s..v, σ w))) * |g v| :=
          mul_le_mul_of_nonneg_right (hΦ_diff v hv) (abs_nonneg _)
      _ = exp (∫ w in s..s_p, r w) * (exp (-(∫ w in s..v, σ w)) * |g v|) := by ring
  linarith

end SQG.PassageAux
