/-
`sqg.tex`, Section 2.3 (the linear part of the exterior velocity) and Section 3
(the increase in length, Lemma 3.1 = `l:stretch`).

This part of the paper is about `2 × 2` matrices and ordinary differential equations only.

Layout of this file:

* the definitions and the hypotheses and conclusions of Lemma 3.1 (up to `StretchConclusion`);
* the proof of Lemma 3.1 (section "Proof of Lemma 3.1"). The scalar analysis of the relative
  vector is in the files `Sqg/Stretch/*.lean` (`Tools`, `Algebra`, `Lip`, `Wave`, `Main`,
  `Asymp`, `Early`), which do not depend on this file; here it is connected with the matrices;
* `StretchConclusion.matLipOn_next` and the theorem `stretch` at the end.
-/
import Sqg.Skeleton.Params
import Sqg.Stretch.Early
import Sqg.Stretch.Algebra
import Sqg.Stretch.Lip

open Real Set

noncomputable section

namespace SQG

/-- Real `2 × 2` matrices. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

/-- The Euclidean norm of the entries of a matrix, as in (e:matrixerr). -/
def frob (A : Mat2) : ℝ := √(A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2)

/-- `F` solves `Ḟ = M F`, `F(0) = id` on `[0, T]`. -/
structure IsLinearFlow (M : ℝ → Mat2) (T : ℝ) (F : ℝ → Mat2) : Prop where
  init : F 0 = 1
  deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt F (M t * F t) (Icc 0 T) t

/-- `f` is Lipschitz with constant `K` on the interval `[a, b]`, with respect to `frob`.
This is how we state "`|ḟ| ≤ K` almost everywhere" for Lipschitz matrix functions. -/
def MatLipOn (f : ℝ → Mat2) (K a b : ℝ) : Prop :=
  ∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, frob (f t₁ - f t₂) ≤ K * |t₁ - t₂|

/-! ### The moving frame, (e:frame) -/

namespace Frame

variable (M F : ℝ → Mat2) (t : ℝ)

/-- `g = |F e₁|`. -/
def g : ℝ := √(F t 0 0 ^ 2 + F t 1 0 ^ 2)

/-- The unit vector `𝐞 = F e₁ / g`. -/
def e : Fin 2 → ℝ := ![F t 0 0 / g F t, F t 1 0 / g F t]

/-- `𝐞^⊥ = J 𝐞`, where `J(z₁, z₂) = (-z₂, z₁)`. -/
def ePerp : Fin 2 → ℝ := ![-(e F t 1), e F t 0]

/-- The orthonormal frame `O = (𝐞, 𝐞^⊥)`, as a matrix with these columns. -/
def O : Mat2 := !![e F t 0, -(e F t 1); e F t 1, e F t 0]

/-- `χ = 𝐞 · M 𝐞`, the logarithmic derivative of `g`. -/
def chi : ℝ := e F t ⬝ᵥ (M t).mulVec (e F t)

/-- `b_* = 𝐞 · M 𝐞^⊥ + 𝐞^⊥ · M 𝐞`. The matrix `M` and the frame (determined by `F`) are
separate arguments because Lemma 3.1 uses the frame of one matrix with another matrix. -/
def bStar : ℝ := e F t ⬝ᵥ (M t).mulVec (ePerp F t) + ePerp F t ⬝ᵥ (M t).mulVec (e F t)

end Frame

/-! ### The numbers attached to one strip -/

/-- The parameters used for strip `j`, with the subscript dropped as in Section 2.2:
`L = L_j`, `l = L_{j-1}`, `Q = Q_j`, `H = H_j`, `Hp = H_{j-1}`, `w = w_j`, `T = L₁^{12}`. -/
structure Level where
  L : ℝ
  l : ℝ
  Q : ℝ
  H : ℝ
  Hp : ℝ
  w : ℝ
  T : ℝ

/-- The parameters of strip `j` for a given `L₁`. -/
def level (L1 : ℝ) (j : ℕ) : Level where
  L := Params.L L1 j
  l := Params.L L1 (j - 1)
  Q := Params.Q L1 j
  H := Params.H L1 j
  Hp := Params.H L1 (j - 1)
  w := Params.w L1 j
  T := Params.T L1

namespace Level

variable (lv : Level) (F : ℝ → Mat2) (t : ℝ)

/-- `R = g(T)`. -/
def R : ℝ := Frame.g F lv.T

/-- The width `δ = w / g` of the strip at time `t`, (e:coords). -/
def delta : ℝ := lv.w / Frame.g F t

/-- The amplitude `a = H w / R`, (e:coords). -/
def amp : ℝ := lv.H * lv.w / lv.R F

/-- `ν = a / δ = H g / R`, (e:coords). -/
def nu : ℝ := lv.H * Frame.g F t / lv.R F

/-- The time variable `s = -∫_t^T ν`, (e:coords). -/
def s : ℝ := -∫ u in t..lv.T, lv.nu F u

/-- The last interval `[T - τ l^{12} / H_p, T]` of (e:lastold), on which the preceding strip
is stretching. For strip `j` this is the interval `I_{j-1}` of (e:matrixerr). -/
def lastInterval (τ : ℝ) : Set ℝ := Icc (lv.T - τ * lv.l ^ 12 / lv.Hp) lv.T

/-- The interval `I_j = [T - τ L^{12} / H, T]` of (e:matrixerr) for the current strip. -/
def ownInterval (τ : ℝ) : Set ℝ := Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T

/-- The rate `h = λ_f μ`, (e:intervals). -/
def h (lamf : ℝ) : ℝ := lamf / lv.L ^ 12

/-- The amplitude `r(s) = r₀ e^{hs}`, `r₀ = L^{-22}`, (e:intervals). -/
def r (lamf s : ℝ) : ℝ := exp (lv.h lamf * s) / lv.L ^ 22

/-- `S = (log Q)² / h`; the interval `𝒥` is `-S ≤ s ≤ 0`, (e:intervals). -/
def S (lamf : ℝ) : ℝ := log lv.Q ^ 2 / lv.h lamf

end Level

/-! ### Hypotheses -/

/-- The constants `c, C` in (e:old)–(e:nominal). -/
structure OldConsts where
  c : ℝ
  C : ℝ
  c_pos : 0 < c
  c_le_C : c ≤ C

/-- The assumptions (e:old), (e:lastold), (e:nominal) on the matrix `M` produced by the
preceding strips, for the application of Proposition 2.1 to the strip with parameters `lv`.
Here `F` is the linear flow of `M` and `b0` is the nominal off-diagonal sum. -/
structure OldHyp (K : OldConsts) (τ : ℝ) (lv : Level) (M F : ℝ → Mat2) (b0 : ℝ → ℝ) :
    Prop where
  cont : ContinuousOn M (Icc 0 lv.T)
  trace : ∀ t ∈ Icc 0 lv.T, (M t).trace = 0
  flow : IsLinearFlow M lv.T F
  /-- `|M| ≤ C H_p` -/
  bound : ∀ t ∈ Icc 0 lv.T, frob (M t) ≤ K.C * lv.Hp
  /-- `e^{cl} ≤ R ≤ e^{Cl}` -/
  R_lower : exp (K.c * lv.l) ≤ lv.R F
  R_upper : lv.R F ≤ exp (K.C * lv.l)
  /-- `sup_{0 ≤ u ≤ t ≤ T} g(u)/g(t) ≤ L` -/
  ratio : ∀ u t, 0 ≤ u → u ≤ t → t ≤ lv.T → Frame.g F u / Frame.g F t ≤ lv.L
  /-- `χ ≍ H_p / l^{11}` on the last interval -/
  chi_bd : ∀ t ∈ lv.lastInterval τ,
    K.c * lv.Hp / lv.l ^ 11 ≤ Frame.chi M F t ∧ Frame.chi M F t ≤ K.C * lv.Hp / lv.l ^ 11
  /-- `b_* ≍ H_p` on the last interval -/
  b_bd : ∀ t ∈ lv.lastInterval τ,
    K.c * lv.Hp ≤ Frame.bStar M F t ∧ Frame.bStar M F t ≤ K.C * lv.Hp
  /-- `|b_* - b_0| ≤ 2 exp(-l^{1/10})` -/
  b0_close : ∀ t ∈ lv.lastInterval τ,
    |Frame.bStar M F t - b0 t| ≤ 2 * exp (-lv.l ^ (1 / 10 : ℝ))
  /-- `|ḃ_0| ≤ C H_p² / l^{22}` -/
  b0_lip : ∀ t₁ ∈ lv.lastInterval τ, ∀ t₂ ∈ lv.lastInterval τ,
    |b0 t₁ - b0 t₂| ≤ K.C * lv.Hp ^ 2 / lv.l ^ 22 * |t₁ - t₂|

/-- The constants determined by the two shear profiles alone: the bounds `c, C` in
(e:matrixwave) and for `∂_s A` (also used as bounds for `λ_f` and `a₁`), the entry `β₀` of
the limiting shear in part (3) of Proposition 2.1, and the small number `γ`. -/
structure WaveConsts where
  c : ℝ
  C : ℝ
  beta0 : ℝ
  gamma : ℝ
  c_pos : 0 < c
  c_le_C : c ≤ C
  beta0_pos : 0 < beta0
  gamma_pos : 0 < gamma
  gamma_le : gamma ≤ 1 / 8

/-- The conclusions of part (3) of Proposition 2.1 (and of Proposition 2.2) on the matrix
`A(t) = D(K_d W)(t, 0)`, as a function of the original time `t ∈ [0, T]`.
The function `sfun` is the time variable `s` of the strip and `n₀` is the power of `1/Q`
to which `A` agrees with the constant shear before `s_e = -S`. -/
structure WaveHyp (W : WaveConsts) (τ : ℝ) (n₀ : ℕ) (lv : Level) (lamf : ℝ) (sfun : ℝ → ℝ)
    (A : ℝ → Mat2) : Prop where
  cont : ContinuousOn A (Icc 0 lv.T)
  trace : ∀ t ∈ Icc 0 lv.T, (A t).trace = 0
  /-- Up to `s_e`, `A` is close to `(0 β₀; 0 0)`. -/
  early : ∀ t ∈ Icc 0 lv.T, sfun t ≤ -lv.S lamf →
    frob (A t - !![0, W.beta0; 0, 0]) ≤ (lv.Q ^ n₀)⁻¹
  /-- (e:matrixwave) on `𝒥`. -/
  wave : ∀ t ∈ Icc 0 lv.T, -lv.S lamf ≤ sfun t →
    (W.c ≤ A t 0 1 ∧ A t 0 1 ≤ W.C) ∧
    |A t 0 0| ≤ W.C * lv.r lamf (sfun t) + (lv.L ^ 100)⁻¹ ∧
    (W.c * lv.r lamf (sfun t) - (lv.L ^ 100)⁻¹ ≤ A t 1 0 ∧
      A t 1 0 ≤ W.C * lv.r lamf (sfun t) + (lv.L ^ 100)⁻¹)
  /-- `|∂_s A| ≤ C L^{-22}` for `-2τ L^{12} ≤ s ≤ 0`. -/
  lip : ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T,
    -2 * τ * lv.L ^ 12 ≤ sfun t₁ → -2 * τ * lv.L ^ 12 ≤ sfun t₂ →
    frob (A t₁ - A t₂) ≤ W.C / lv.L ^ 22 * |sfun t₁ - sfun t₂|

/-- The allowed error (e:matrixerr) in the matrix of strip `j`: continuous and trace free,
`|𝓡| ≤ ρ`, and `|𝓡̇| ≤ H² L⁴` on `I_j`. -/
structure ErrHyp (τ ρ : ℝ) (lv : Level) (E : ℝ → Mat2) : Prop where
  cont : ContinuousOn E (Icc 0 lv.T)
  trace : ∀ t ∈ Icc 0 lv.T, (E t).trace = 0
  bound : ∀ t ∈ Icc 0 lv.T, frob (E t) ≤ ρ
  lip : MatLipOn E (lv.H ^ 2 * lv.L ^ 4) (lv.T - τ * lv.L ^ 12 / lv.H) lv.T

/-- (e:newmatrix): `M̂_j = M_{j-1} + ν_j O_j A_j O_jᵗ`. -/
def newMatrix (lv : Level) (M F A : ℝ → Mat2) (t : ℝ) : Mat2 :=
  M t + lv.nu F t • (Frame.O F t * A t * (Frame.O F t).transpose)

/-! ### Lemma 3.1 -/

/-- The conclusions of Lemma 3.1 for the matrix `M_j = M̂_j + 𝓡_j` of strip `j`:
it satisfies the assumptions for the application of Proposition 2.1 to strip `j + 1`,
with `b_0` computed from `M̂_j` in the frame of `M_j`; `|M_j(T)| ≥ c H_j`;
`|d M̂_j/dt| ≤ C H_j² / L_j^{22}` on `I_j`; and `g_{j-1} / g_j ≤ C`. -/
structure StretchConclusion (K : OldConsts) (τ : ℝ) (L1 : ℝ) (j : ℕ)
    (Mhat Mnew Fnew : ℝ → Mat2) (gOld : ℝ → ℝ) : Prop where
  next : OldHyp K τ (level L1 (j + 1)) Mnew Fnew (Frame.bStar Mhat Fnew)
  lower : K.c * Params.H L1 j ≤ frob (Mnew (Params.T L1))
  hat_lip : MatLipOn Mhat (K.C * Params.H L1 j ^ 2 / Params.L L1 j ^ 22)
    (Params.T L1 - τ * Params.L L1 j ^ 12 / Params.H L1 j) (Params.T L1)
  length : ∀ t ∈ Icc 0 (Params.T L1), gOld t / Frame.g Fnew t ≤ K.C

open Stretch

/-! ## Proof of Lemma 3.1

### Entries of matrix valued functions -/

theorem hasDerivWithinAt_entry {F : ℝ → Mat2} {F' : Mat2} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt F F' s t) (i j : Fin 2) :
    HasDerivWithinAt (fun t => F t i j) (F' i j) s t := by
  have h1 := hasDerivWithinAt_pi.1 h i
  exact hasDerivWithinAt_pi.1 h1 j

theorem continuousOn_entry {F : ℝ → Mat2} {s : Set ℝ} (h : ContinuousOn F s) (i j : Fin 2) :
    ContinuousOn (fun t => F t i j) s :=
  (continuous_apply_apply i j).comp_continuousOn h

theorem continuousOn_of_entries {F : ℝ → Mat2} {s : Set ℝ}
    (h : ∀ i j, ContinuousOn (fun t => F t i j) s) : ContinuousOn F s :=
  continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => h i j

theorem frob_sq (A : Mat2) : frob A ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem frob_nonneg (A : Mat2) : 0 ≤ frob A := Real.sqrt_nonneg _

theorem abs_entry_le_frob (A : Mat2) (i j : Fin 2) : |A i j| ≤ frob A := by
  apply Real.abs_le_sqrt
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1),
    sq_nonneg (A 1 0), sq_nonneg (A 1 1)]

theorem frob_le_of_entries {A : Mat2} {B : ℝ} (h : ∀ i j, |A i j| ≤ B) : frob A ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0 0)
  have h' : ∀ i j, A i j ^ 2 ≤ B ^ 2 := fun i j => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [h' 0 0, h' 0 1, h' 1 0, h' 1 1]

namespace Frame

/-- The angular velocity `𝐞^⊥ · M 𝐞` of the frame. -/
def om (M F : ℝ → Mat2) (t : ℝ) : ℝ := ePerp F t ⬝ᵥ (M t).mulVec (e F t)

/-- `𝐞 · M 𝐞^⊥`. -/
def m12 (M F : ℝ → Mat2) (t : ℝ) : ℝ := e F t ⬝ᵥ (M t).mulVec (ePerp F t)

/-- The relative vector `v = Oᵗ F' e₁ / g` of (e:relative), first component. -/
def v1 (F F' : ℝ → Mat2) (t : ℝ) : ℝ :=
  (F t 0 0 * F' t 0 0 + F t 1 0 * F' t 1 0) / (F t 0 0 ^ 2 + F t 1 0 ^ 2)

/-- The relative vector `v = Oᵗ F' e₁ / g` of (e:relative), second component. -/
def v2 (F F' : ℝ → Mat2) (t : ℝ) : ℝ :=
  (F t 0 0 * F' t 1 0 - F t 1 0 * F' t 0 0) / (F t 0 0 ^ 2 + F t 1 0 ^ 2)

variable (M N : ℝ → Mat2) (F F' : ℝ → Mat2) (t : ℝ)

theorem bStar_eq : bStar M F t = m12 M F t + om M F t := rfl

theorem g_sq : g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := Real.sq_sqrt (by positivity)

variable {F t}

theorem g_pos (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) : 0 < g F t := Real.sqrt_pos.mpr h

theorem e_sq (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) : e F t 0 ^ 2 + e F t 1 ^ 2 = 1 := by
  have hg := g_pos h
  have h2 := g_sq F t
  simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [div_pow, div_pow, ← add_div, ← h2]
  exact div_self (by positivity)

theorem chi_eq (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    chi M F t = chiR (M t 0 0) (M t 0 1) (M t 1 0) (M t 1 1) (F t 0 0) (F t 1 0) := by
  have hg := g_pos h
  have h2 := g_sq F t
  simp only [chi, e, chiR, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [← h2]
  field_simp

theorem om_eq (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    om M F t = omR (M t 0 0) (M t 0 1) (M t 1 0) (M t 1 1) (F t 0 0) (F t 1 0) := by
  have hg := g_pos h
  have h2 := g_sq F t
  simp only [om, e, ePerp, omR, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← h2]
  field_simp

theorem m12_eq (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    m12 M F t = m12R (M t 0 0) (M t 0 1) (M t 1 0) (M t 1 1) (F t 0 0) (F t 1 0) := by
  have hg := g_pos h
  have h2 := g_sq F t
  simp only [m12, e, ePerp, m12R, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← h2]
  field_simp

theorem abs_chi_le (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) : |chi M F t| ≤ frob (M t) := by
  rw [chi_eq M h]; exact Real.abs_le_sqrt (chiR_sq_le _ _ _ _ _ _ h)

theorem abs_om_le (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) : |om M F t| ≤ frob (M t) := by
  rw [om_eq M h]; exact Real.abs_le_sqrt (omR_sq_le _ _ _ _ _ _ h)

theorem abs_m12_le (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) : |m12 M F t| ≤ frob (M t) := by
  rw [m12_eq M h]; exact Real.abs_le_sqrt (m12R_sq_le _ _ _ _ _ _ h)

theorem abs_bStar_le (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) : |bStar M F t| ≤ 2 * frob (M t) := by
  rw [bStar_eq]
  have := abs_add_le (m12 M F t) (om M F t)
  linarith [abs_m12_le M h, abs_om_le M h]

/-! Linearity in the matrix. -/

variable (F t)

theorem chi_add : chi (fun t => M t + N t) F t = chi M F t + chi N F t := by
  simp only [chi, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply]; ring

theorem om_add : om (fun t => M t + N t) F t = om M F t + om N F t := by
  simp only [om, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply]; ring

theorem m12_add : m12 (fun t => M t + N t) F t = m12 M F t + m12 N F t := by
  simp only [m12, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.add_apply]; ring

theorem bStar_add : bStar (fun t => M t + N t) F t = bStar M F t + bStar N F t := by
  simp only [bStar_eq, m12_add, om_add]; ring

variable {F t}

/-- The frame components of `c O A Oᵗ` are the entries of `c A`. -/
theorem chi_conj (c : ℝ → ℝ) (A : ℝ → Mat2) (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    chi (fun t => c t • (O F t * A t * (O F t).transpose)) F t = c t * A t 0 0 := by
  have he := e_sq h
  simp only [chi, O, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  linear_combination (c t * A t 0 0 * (e F t 0 ^ 2 + e F t 1 ^ 2 + 1)) * he

theorem om_conj (c : ℝ → ℝ) (A : ℝ → Mat2) (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    om (fun t => c t • (O F t * A t * (O F t).transpose)) F t = c t * A t 1 0 := by
  have he := e_sq h
  simp only [om, ePerp, O, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  linear_combination (c t * A t 1 0 * (e F t 0 ^ 2 + e F t 1 ^ 2 + 1)) * he

theorem m12_conj (c : ℝ → ℝ) (A : ℝ → Mat2) (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    m12 (fun t => c t • (O F t * A t * (O F t).transpose)) F t = c t * A t 0 1 := by
  have he := e_sq h
  simp only [m12, ePerp, O, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  linear_combination (c t * A t 0 1 * (e F t 0 ^ 2 + e F t 1 ^ 2 + 1)) * he

end Frame

/-! ### Linear flows of trace free matrices -/

namespace IsLinearFlow

variable {M M' F F' : ℝ → Mat2} {T t : ℝ}

theorem entry (hF : IsLinearFlow M T F) (ht : t ∈ Icc 0 T) (i j : Fin 2) :
    HasDerivWithinAt (fun t => F t i j) (M t i 0 * F t 0 j + M t i 1 * F t 1 j) (Icc 0 T) t := by
  have := hasDerivWithinAt_entry (hF.deriv t ht) i j
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using this

/-- Liouville: the determinant of the flow of a trace free matrix is one. -/
theorem det (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) :
    ∀ t ∈ Icc 0 T, F t 0 0 * F t 1 1 - F t 0 1 * F t 1 0 = 1 := by
  intro t ht
  have hd : ∀ x ∈ Icc 0 T, HasDerivWithinAt (fun t => F t 0 0 * F t 1 1 - F t 0 1 * F t 1 0)
      ((M x 0 0 * F x 0 0 + M x 0 1 * F x 1 0) * F x 1 1 +
          F x 0 0 * (M x 1 0 * F x 0 1 + M x 1 1 * F x 1 1) -
        ((M x 0 0 * F x 0 1 + M x 0 1 * F x 1 1) * F x 1 0 +
          F x 0 1 * (M x 1 0 * F x 0 0 + M x 1 1 * F x 1 0))) (Icc 0 T) x := fun x hx =>
    ((hF.entry hx 0 0).fun_mul (hF.entry hx 1 1)).fun_sub
      ((hF.entry hx 0 1).fun_mul (hF.entry hx 1 0))
  have hb : ∀ x ∈ Icc 0 T, |(M x 0 0 * F x 0 0 + M x 0 1 * F x 1 0) * F x 1 1 +
          F x 0 0 * (M x 1 0 * F x 0 1 + M x 1 1 * F x 1 1) -
        ((M x 0 0 * F x 0 1 + M x 0 1 * F x 1 1) * F x 1 0 +
          F x 0 1 * (M x 1 0 * F x 0 0 + M x 1 1 * F x 1 0))| ≤ 0 := by
    intro x hx
    have h := htr x hx
    rw [Matrix.trace_fin_two] at h
    have : (M x 0 0 * F x 0 0 + M x 0 1 * F x 1 0) * F x 1 1 +
          F x 0 0 * (M x 1 0 * F x 0 1 + M x 1 1 * F x 1 1) -
        ((M x 0 0 * F x 0 1 + M x 0 1 * F x 1 1) * F x 1 0 +
          F x 0 1 * (M x 1 0 * F x 0 0 + M x 1 1 * F x 1 0)) = 0 := by
      linear_combination (F x 0 0 * F x 1 1 - F x 0 1 * F x 1 0) * h
    rw [this, abs_zero]
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have := abs_sub_le_of_deriv_bound hd hb t ht 0 h0
  simp only [hF.init, zero_mul, abs_nonpos_iff] at this
  simp at this
  linarith

theorem pos (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0)
    (ht : t ∈ Icc 0 T) : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := by
  have h := hF.det htr t ht
  by_contra hcon
  have h1 : F t 0 0 = 0 := by nlinarith [sq_nonneg (F t 0 0), sq_nonneg (F t 1 0)]
  have h2 : F t 1 0 = 0 := by nlinarith [sq_nonneg (F t 0 0), sq_nonneg (F t 1 0)]
  rw [h1, h2] at h
  simp at h

theorem g_pos (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0)
    (ht : t ∈ Icc 0 T) : 0 < Frame.g F t := Frame.g_pos (hF.pos htr ht)

theorem g_zero (hF : IsLinearFlow M T F) : Frame.g F 0 = 1 := by
  simp [Frame.g, hF.init]

/-- `g' = χ g`. -/
theorem g_hasDeriv (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (Frame.g F) (Frame.chi M F t * Frame.g F t) (Icc 0 T) t := by
  rw [Frame.chi_eq M (hF.pos htr ht)]
  exact hasDeriv_norm (hF.entry ht 0 0) (hF.entry ht 1 0) (hF.pos htr ht)

/-- `𝐞' = ω 𝐞^⊥`. -/
theorem e0_hasDeriv (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t => Frame.e F t 0) (-(Frame.om M F t) * Frame.e F t 1)
      (Icc 0 T) t := by
  rw [Frame.om_eq M (hF.pos htr ht)]
  exact hasDeriv_e0 (hF.entry ht 0 0) (hF.entry ht 1 0) (hF.pos htr ht)

theorem e1_hasDeriv (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun t => Frame.e F t 1) (Frame.om M F t * Frame.e F t 0)
      (Icc 0 T) t := by
  rw [Frame.om_eq M (hF.pos htr ht)]
  exact hasDeriv_e1 (hF.entry ht 0 0) (hF.entry ht 1 0) (hF.pos htr ht)

/-- The equation (e:relative) for the relative vector. -/
theorem v1_hasDeriv (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F')
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (Frame.v1 F F')
      ((Frame.chi M' F t - Frame.chi M F t) * Frame.v1 F F' t +
        (Frame.m12 M' F t + Frame.om M F t) * Frame.v2 F F' t) (Icc 0 T) t := by
  have hp := hF.pos htr ht
  rw [Frame.chi_eq M hp, Frame.chi_eq M' hp, Frame.m12_eq M' hp, Frame.om_eq M hp]
  have h1 := htr t ht
  have h2 := htr' t ht
  rw [Matrix.trace_fin_two] at h1 h2
  exact hasDeriv_v1 (hF.entry ht 0 0) (hF.entry ht 1 0) (hF'.entry ht 0 0) (hF'.entry ht 1 0)
    h1 h2 hp

theorem v2_hasDeriv (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F')
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0)
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (Frame.v2 F F')
      ((Frame.om M' F t - Frame.om M F t) * Frame.v1 F F' t -
        (Frame.chi M' F t + Frame.chi M F t) * Frame.v2 F F' t) (Icc 0 T) t := by
  have hp := hF.pos htr ht
  rw [Frame.chi_eq M hp, Frame.chi_eq M' hp, Frame.om_eq M' hp, Frame.om_eq M hp]
  have h1 := htr t ht
  have h2 := htr' t ht
  rw [Matrix.trace_fin_two] at h1 h2
  exact hasDeriv_v2 (hF.entry ht 0 0) (hF.entry ht 1 0) (hF'.entry ht 0 0) (hF'.entry ht 1 0)
    h1 h2 hp

theorem v1_zero (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F') :
    Frame.v1 F F' 0 = 1 := by
  simp [Frame.v1, hF.init, hF'.init]

theorem v2_zero (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F') :
    Frame.v2 F F' 0 = 0 := by
  simp [Frame.v2, hF.init, hF'.init]

/-- `g_j = g_{j-1} |v|`. -/
theorem g_new (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0)
    (ht : t ∈ Icc 0 T) :
    Frame.g F' t = Frame.g F t * √(Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2) := by
  have hp := hF.pos htr ht
  have h := new_norm_sq (P := F' t 0 0) (Qn := F' t 1 0) hp.ne' (rfl : Frame.v1 F F' t = _)
    (rfl : Frame.v2 F F' t = _)
  rw [Frame.g, Frame.g, h, Real.sqrt_mul hp.le]

theorem v_sq_pos (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F')
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0)
    (ht : t ∈ Icc 0 T) : 0 < Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2 := by
  have hp := hF.pos htr ht
  have hp' := hF'.pos htr' ht
  have h := new_norm_sq (P := F' t 0 0) (Qn := F' t 1 0) hp.ne' (rfl : Frame.v1 F F' t = _)
    (rfl : Frame.v2 F F' t = _)
  rw [h] at hp'
  by_contra hcon
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.mp hcon)]

/-- The new `χ` in terms of the old frame; `N` is any trace free matrix. -/
theorem chi_new (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F')
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0)
    (ht : t ∈ Icc 0 T) (N : ℝ → Mat2) (hN : (N t).trace = 0) :
    Frame.chi N F' t =
      (Frame.chi N F t * (Frame.v1 F F' t ^ 2 - Frame.v2 F F' t ^ 2) +
        Frame.v1 F F' t * Frame.v2 F F' t * Frame.bStar N F t) /
        (Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2) := by
  have hp := hF.pos htr ht
  have hp' := hF'.pos htr' ht
  rw [Matrix.trace_fin_two] at hN
  rw [Frame.bStar_eq, Frame.chi_eq N hp', Frame.chi_eq N hp, Frame.m12_eq N hp, Frame.om_eq N hp]
  exact chiR_new hp.ne' hp'.ne' hN rfl rfl

theorem bStar_new (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F')
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0)
    (ht : t ∈ Icc 0 T) (N : ℝ → Mat2) (hN : (N t).trace = 0) :
    Frame.bStar N F' t =
      (Frame.bStar N F t * (Frame.v1 F F' t ^ 2 - Frame.v2 F F' t ^ 2) -
        4 * (Frame.v1 F F' t * Frame.v2 F F' t) * Frame.chi N F t) /
        (Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2) := by
  have hp := hF.pos htr ht
  have hp' := hF'.pos htr' ht
  rw [Matrix.trace_fin_two] at hN
  rw [Frame.bStar_eq, Frame.bStar_eq, Frame.m12_eq N hp', Frame.om_eq N hp', Frame.chi_eq N hp,
    Frame.m12_eq N hp, Frame.om_eq N hp]
  exact bR_new hp.ne' hp'.ne' hN rfl rfl

theorem om_new (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F')
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0)
    (ht : t ∈ Icc 0 T) (N : ℝ → Mat2) (hN : (N t).trace = 0) :
    Frame.om N F' t =
      (Frame.om N F t * Frame.v1 F F' t ^ 2 -
        2 * (Frame.v1 F F' t * Frame.v2 F F' t) * Frame.chi N F t -
        Frame.v2 F F' t ^ 2 * Frame.m12 N F t) /
        (Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2) := by
  have hp := hF.pos htr ht
  have hp' := hF'.pos htr' ht
  rw [Matrix.trace_fin_two] at hN
  rw [Frame.om_eq N hp', Frame.chi_eq N hp, Frame.m12_eq N hp, Frame.om_eq N hp]
  exact omR_new hp.ne' hp'.ne' hN rfl rfl

end IsLinearFlow

/-! ### Lipschitz bounds for matrix valued functions -/

/-- All entries are bounded by `B` and Lipschitz with constant `K` on `S`. -/
def MatLipB (X : ℝ → Mat2) (K B : ℝ) (S : Set ℝ) : Prop :=
  ∀ i j, LipB (fun t => X t i j) K B S

namespace MatLipB

variable {X Y : ℝ → Mat2} {c : ℝ → ℝ} {K K' B B' K₁ K₂ B₁ B₂ : ℝ} {S S' : Set ℝ}

theorem mono (h : MatLipB X K B S) (hK : K ≤ K') (hB : B ≤ B') : MatLipB X K' B' S :=
  fun i j => (h i j).mono hK hB

theorem subset (h : MatLipB X K B S) (hS : S' ⊆ S) : MatLipB X K B S' :=
  fun i j => (h i j).subset hS

theorem add (h₁ : MatLipB X K₁ B₁ S) (h₂ : MatLipB Y K₂ B₂ S) :
    MatLipB (fun t => X t + Y t) (K₁ + K₂) (B₁ + B₂) S :=
  fun i j => ((h₁ i j).add (h₂ i j)).congr fun _ _ => by simp

theorem mul (h₁ : MatLipB X K₁ B₁ S) (h₂ : MatLipB Y K₂ B₂ S) :
    MatLipB (fun t => X t * Y t) (2 * (K₁ * B₂ + B₁ * K₂)) (2 * (B₁ * B₂)) S := fun i j =>
  ((((h₁ i 0).mul (h₂ 0 j)).add ((h₁ i 1).mul (h₂ 1 j))).mono (by linarith) (by linarith)).congr
    fun _ _ => by simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem transpose (h : MatLipB X K B S) : MatLipB (fun t => (X t).transpose) K B S :=
  fun i j => (h j i).congr fun _ _ => by simp

theorem smul (hc : LipB c K₁ B₁ S) (h : MatLipB X K₂ B₂ S) :
    MatLipB (fun t => c t • X t) (K₁ * B₂ + B₁ * K₂) (B₁ * B₂) S :=
  fun i j => (hc.mul (h i j)).congr fun _ _ => by simp

/-- Entrywise bounds give a Lipschitz bound in the norm `frob`. -/
theorem matLipOn {a b : ℝ} (h : MatLipB X K B (Icc a b)) : MatLipOn X (2 * K) a b := by
  intro t₁ h₁ t₂ h₂
  have := frob_le_of_entries (A := X t₁ - X t₂) (B := K * |t₁ - t₂|)
    (fun i j => by simpa using (h i j).2 t₁ h₁ t₂ h₂)
  linarith

end MatLipB

/-- A Lipschitz bound in `frob` gives entrywise bounds. -/
theorem MatLipOn.matLipB {X : ℝ → Mat2} {K B a b : ℝ} (h : MatLipOn X K a b)
    (hB : ∀ t ∈ Icc a b, frob (X t) ≤ B) : MatLipB X K B (Icc a b) := fun i j =>
  ⟨fun t ht => (abs_entry_le_frob _ i j).trans (hB t ht), fun t₁ h₁ t₂ h₂ => by
    have := abs_entry_le_frob (X t₁ - X t₂) i j
    simp only [Matrix.sub_apply] at this
    exact this.trans (h t₁ h₁ t₂ h₂)⟩

namespace Frame

variable {F : ℝ → Mat2} {t : ℝ}

theorem abs_e0_le (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) : |e F t 0| ≤ 1 := by
  have := e_sq h
  apply abs_le_one_iff_mul_self_le_one.mpr
  nlinarith [sq_nonneg (e F t 1)]

theorem abs_e1_le (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) : |e F t 1| ≤ 1 := by
  have := e_sq h
  apply abs_le_one_iff_mul_self_le_one.mpr
  nlinarith [sq_nonneg (e F t 0)]

theorem trace_conj (A : Mat2) (h : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    (O F t * A * (O F t).transpose).trace = A.trace := by
  have he := e_sq h
  simp only [Matrix.trace_fin_two, O, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (A 0 0 + A 1 1) * he

/-- The frame of the identity flow. -/
theorem e_one (t : ℝ) : e (fun _ => (1 : Mat2)) t = ![1, 0] := by
  simp [e, g]

end Frame

namespace IsLinearFlow

variable {M M' F F' : ℝ → Mat2} {T : ℝ}

/-- The frame `O` is Lipschitz with the bound on the angular velocity. -/
theorem O_matLipB (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0)
    {a Lo : ℝ} (ha : 0 ≤ a) (hom : ∀ t ∈ Icc a T, |Frame.om M F t| ≤ Lo) :
    MatLipB (Frame.O F) Lo 1 (Icc a T) := by
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ha le_rfl
  have h0 : LipB (fun t => Frame.e F t 0) Lo 1 (Icc a T) := by
    refine LipB.of_deriv (f' := fun t => -(Frame.om M F t) * Frame.e F t 1)
      (fun t ht => (hF.e0_hasDeriv htr (hsub ht)).mono hsub)
      (fun t ht => Frame.abs_e0_le (hF.pos htr (hsub ht))) (fun t ht => ?_)
    rw [abs_mul, abs_neg]
    have h1 := Frame.abs_e1_le (hF.pos htr (hsub ht))
    have h2 := hom t ht
    nlinarith [abs_nonneg (Frame.om M F t), abs_nonneg (Frame.e F t 1)]
  have h1 : LipB (fun t => Frame.e F t 1) Lo 1 (Icc a T) := by
    refine LipB.of_deriv (f' := fun t => Frame.om M F t * Frame.e F t 0)
      (fun t ht => (hF.e1_hasDeriv htr (hsub ht)).mono hsub)
      (fun t ht => Frame.abs_e1_le (hF.pos htr (hsub ht))) (fun t ht => ?_)
    rw [abs_mul]
    have h1 := Frame.abs_e0_le (hF.pos htr (hsub ht))
    have h2 := hom t ht
    nlinarith [abs_nonneg (Frame.om M F t), abs_nonneg (Frame.e F t 0)]
  intro i j
  fin_cases i <;> fin_cases j
  · exact h0.congr fun _ _ => by simp [Frame.O]
  · exact h1.neg.congr fun _ _ => by simp [Frame.O]
  · exact h1.congr fun _ _ => by simp [Frame.O]
  · exact h0.congr fun _ _ => by simp [Frame.O]

/-- `O A Oᵗ` is Lipschitz. -/
theorem conj_matLipB {A : ℝ → Mat2} {S : Set ℝ} {Lo La Ba : ℝ}
    (hO : MatLipB (Frame.O F) Lo 1 S) (hA : MatLipB A La Ba S) :
    MatLipB (fun t => Frame.O F t * A t * (Frame.O F t).transpose)
      (8 * Lo * Ba + 4 * La) (4 * Ba) S :=
  ((hO.mul hA).mul hO.transpose).mono (by ring_nf; rfl) (by ring_nf; rfl)

/-- The nominal `b_0` (computed from `M̂` in the frame of the flow `F'` of `Mnew`) is
Lipschitz, with a constant given by the Lipschitz constant and the size of `M̂` and by the
angular velocity of the frame. -/
theorem bStar_lip (hF' : IsLinearFlow M' T F') (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0)
    {Mhat : ℝ → Mat2} {a Ke Be Ω : ℝ} (ha : 0 ≤ a)
    (hhat : MatLipB Mhat Ke Be (Icc a T)) (hom : ∀ t ∈ Icc a T, |Frame.om M' F' t| ≤ Ω) :
    ∀ t₁ ∈ Icc a T, ∀ t₂ ∈ Icc a T,
      |Frame.bStar Mhat F' t₁ - Frame.bStar Mhat F' t₂| ≤ (8 * Ke + 16 * Be * Ω) * |t₁ - t₂| := by
  have hO := hF'.O_matLipB htr' ha hom
  have hc : LipB (fun t => Frame.e F' t 0) Ω 1 (Icc a T) :=
    (hO 0 0).congr fun _ _ => by simp [Frame.O]
  have hs : LipB (fun t => Frame.e F' t 1) Ω 1 (Icc a T) :=
    (hO 1 0).congr fun _ _ => by simp [Frame.O]
  have h1 := ((hhat 0 1).add (hhat 1 0)).mul ((hc.mul hc).sub (hs.mul hs))
  have h2 := ((hhat 1 1).sub (hhat 0 0)).mul ((hc.mul hs).const_mul 2)
  have h := (h1.add h2).congr (g := Frame.bStar Mhat F') (fun t _ => by
    simp only [Frame.bStar, Frame.ePerp, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring)
  intro t₁ h₁ t₂ h₂
  refine (h.2 t₁ h₁ t₂ h₂).trans (le_of_eq ?_)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

end IsLinearFlow

/-! ### Facts about the parameters -/

namespace ParamsAux

variable (L1 : ℝ) (j : ℕ)

theorem L_pos (h : 1 ≤ L1) : 0 < Params.L L1 j := lt_of_lt_of_le one_pos (Params.one_le_L L1 j h)

/-- `l = L^{4/5}`. -/
theorem L_pred (h : 1 ≤ L1) (hj : 1 ≤ j) : Params.L L1 (j - 1) = Params.L L1 j ^ (4 / 5 : ℝ) := by
  have h1 := Params.L_succ L1 (j - 1) (by linarith)
  rw [Nat.sub_add_cancel hj] at h1
  rw [h1, ← rpow_mul (L_pos L1 (j - 1) h).le]
  norm_num

theorem one_le_Q : 1 ≤ Params.Q L1 j := by
  unfold Params.Q; exact one_le_exp (sq_nonneg _)

theorem H_zero : Params.H L1 0 = 1 := by simp [Params.H]

theorem one_le_H : 1 ≤ Params.H L1 j := by
  induction j with
  | zero => rw [H_zero]
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; rw [Params.H_one]
    · rw [Params.H_succ L1 j hpos]
      exact one_le_mul_of_one_le_of_one_le (one_le_Q L1 (j + 1)) ih

theorem H_pos : 0 < Params.H L1 j := lt_of_lt_of_le one_pos (one_le_H L1 j)

/-- `H_j ≤ Q_j³`. -/
theorem H_le_Q_cube' (h : 1 ≤ L1) (hj : 1 ≤ j) : Params.H L1 j ≤ Params.Q L1 j ^ 3 := by
  induction j, hj using Nat.le_induction with
  | base => rw [Params.H_one]; exact one_le_pow₀ (one_le_Q L1 1)
  | succ j hj ih =>
    rw [Params.H_succ L1 j hj]
    have hQ : Params.Q L1 j ^ 3 ≤ Params.Q L1 (j + 1) ^ 2 := by
      unfold Params.Q
      rw [← exp_natCast_mul, ← exp_natCast_mul, Params.L_succ L1 j (by linarith),
        log_rpow (L_pos L1 j h)]
      apply exp_le_exp.mpr
      push_cast
      nlinarith [sq_nonneg (log (Params.L L1 j))]
    calc Params.Q L1 (j + 1) * Params.H L1 j ≤ Params.Q L1 (j + 1) * Params.Q L1 j ^ 3 :=
          mul_le_mul_of_nonneg_left ih (le_trans zero_le_one (one_le_Q L1 (j + 1)))
      _ ≤ Params.Q L1 (j + 1) * Params.Q L1 (j + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left hQ (le_trans zero_le_one (one_le_Q L1 (j + 1)))
      _ = Params.Q L1 (j + 1) ^ 3 := by ring

theorem one_le_T (h : 1 ≤ L1) : 1 ≤ Params.T L1 := one_le_pow₀ h

theorem T_le (h : 1 ≤ L1) (hj : 1 ≤ j) : Params.T L1 ≤ Params.L L1 j ^ 12 :=
  pow_le_pow_left₀ (by linarith) (Params.L1_le_L L1 j h hj) 12

/-- The last interval of the preceding strip lies in `[0, T]`. -/
theorem last_le (h : exp 12 ≤ L1) (hj : 2 ≤ j) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    τ * Params.L L1 (j - 1) ^ 12 / Params.H L1 (j - 1) ≤ Params.T L1 := by
  have h1 : (1 : ℝ) ≤ L1 := le_trans (one_le_exp (by norm_num)) h
  have hT := one_le_T L1 h1
  rcases Nat.eq_or_lt_of_le hj with h2 | h3
  · subst h2
    simp only [show 2 - 1 = 1 from rfl, Params.L_one, Params.H_one, div_one]
    unfold Params.T
    have : 0 ≤ L1 ^ 12 := by positivity
    nlinarith
  · -- `H_{j-1} ≥ Q_{j-1} ≥ l^{12}`
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hk : 1 ≤ k := by omega
    simp only [show k + 2 - 1 = k + 1 from rfl]
    have hl := Params.L1_le_L L1 (k + 1) h1 (by omega)
    have hlpos := L_pos L1 (k + 1) h1
    have hlog : 12 ≤ log (Params.L L1 (k + 1)) := by
      rw [← log_exp 12]
      exact log_le_log (exp_pos 12) (h.trans hl)
    have hQ : Params.L L1 (k + 1) ^ 12 ≤ Params.Q L1 (k + 1) := by
      unfold Params.Q
      rw [← exp_log (pow_pos hlpos 12), log_pow]
      apply exp_le_exp.mpr
      push_cast
      nlinarith
    have hH : Params.Q L1 (k + 1) ≤ Params.H L1 (k + 1) := by
      rw [Params.H_succ L1 k hk]
      have := one_le_H L1 k
      have hq := one_le_Q L1 (k + 1)
      nlinarith
    have hHpos := H_pos L1 (k + 1)
    have : τ * Params.L L1 (k + 1) ^ 12 / Params.H L1 (k + 1) ≤ 1 := by
      rw [div_le_one hHpos]
      have : 0 ≤ Params.L L1 (k + 1) ^ 12 := by positivity
      nlinarith
    linarith

end ParamsAux

/-! ### The constants of Lemma 3.1 -/

namespace WaveConsts

variable (W : WaveConsts)

/-- Lower bound for the off-diagonal coefficient of the relative system. -/
def c1 : ℝ := W.c / 2

/-- Upper bound for the coefficients of the relative system. -/
def C1 : ℝ := W.C + 1

/-- Lower bound for `λ_f` (which is `1` for the first strip). -/
def lam0 : ℝ := min W.c 1

/-- Upper bound for `λ_f`. -/
def lam1 : ℝ := max W.C 1

/-- Bound for the entries of the wave matrix `A`. -/
def Ba : ℝ := W.C + W.beta0 + 1

/-- The lower constant in (e:old)–(e:nominal). -/
def Kc : ℝ := cGrow W.c1 W.C1 W.lam1 / 2

/-- The upper constant in (e:old)–(e:nominal). -/
def KC : ℝ := Cchi W.c1 W.C1 + (W.C1 + 1) + 2 * CGrow W.c1 W.C1 W.lam0 + 4 + (16 * W.Ba + 4) +
  (8 * W.C + 1) + (4 * (8 * W.C + 1) + 16 * (4 * W.Ba + 1) * Com W.c1 W.C1)

theorem C_pos : 0 < W.C := lt_of_lt_of_le W.c_pos W.c_le_C
theorem c1_pos : 0 < W.c1 := half_pos W.c_pos
theorem c1_le_C1 : W.c1 ≤ W.C1 := by unfold c1 C1; linarith [W.c_pos, W.c_le_C]
theorem one_le_C1 : 1 ≤ W.C1 := by unfold C1; linarith [W.C_pos]
theorem C1_pos : 0 < W.C1 := lt_of_lt_of_le one_pos W.one_le_C1
theorem lam0_pos : 0 < W.lam0 := lt_min W.c_pos one_pos
theorem lam0_le_lam1 : W.lam0 ≤ W.lam1 := (min_le_right _ _).trans (le_max_right _ _)
theorem Ba_pos : 0 < W.Ba := by unfold Ba; linarith [W.C_pos, W.beta0_pos]

theorem Cu_pos : 0 < Cu W.c1 W.C1 := by unfold Cu; exact div_pos (by linarith [W.C1_pos]) W.c1_pos
theorem cz_pos : 0 < cz W.c1 W.C1 W.lam1 := by
  unfold cz; exact div_pos (mul_pos W.c1_pos (exp_pos _)) (by linarith [W.C1_pos])
theorem cGrow_pos : 0 < cGrow W.c1 W.C1 W.lam1 := by
  unfold cGrow; exact div_pos (mul_pos W.c1_pos W.cz_pos) (by norm_num)
theorem CGrow_pos : 0 < CGrow W.c1 W.C1 W.lam0 := by
  unfold CGrow
  have := div_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) W.C1_pos) W.Cu_pos) W.lam0_pos
  linarith
theorem Cchi_pos : 0 < Cchi W.c1 W.C1 := by
  unfold Cchi
  have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) W.Cu_pos)
    (by linarith [W.C1_pos] : 0 < W.C1 + 1)
  linarith
theorem Com_pos : 0 < Com W.c1 W.C1 := by
  unfold Com
  have h1 := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos W.Cu_pos 2))
    (by linarith [W.C1_pos] : 0 < W.C1 + 1)
  have h2 := W.Cu_pos
  have h3 := W.C1_pos
  linarith

theorem Kc_pos : 0 < W.Kc := half_pos W.cGrow_pos

theorem cGrow_le : cGrow W.c1 W.C1 W.lam1 ≤ W.C1 := by
  have h1 : cz W.c1 W.C1 W.lam1 ≤ 1 := by
    unfold cz
    rw [div_le_one (by linarith [W.C1_pos])]
    have : exp (-W.lam1 / 2) ≤ 1 := exp_le_one_iff.mpr (by
      have := W.lam0_pos; have := W.lam0_le_lam1; linarith)
    nlinarith [W.c1_pos, W.c1_le_C1, W.C1_pos]
  unfold cGrow
  have := W.c1_pos
  have := W.c1_le_C1
  have := W.cz_pos
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

theorem KC_facts : Cchi W.c1 W.C1 ≤ W.KC ∧ W.C1 + 1 ≤ W.KC ∧ 2 * CGrow W.c1 W.C1 W.lam0 ≤ W.KC ∧
    4 ≤ W.KC ∧ 16 * W.Ba + 4 ≤ W.KC ∧ 8 * W.C + 1 ≤ W.KC ∧
    4 * (8 * W.C + 1) + 16 * (4 * W.Ba + 1) * Com W.c1 W.C1 ≤ W.KC := by
  have h1 := W.Cchi_pos
  have h2 := W.C1_pos
  have h3 := W.CGrow_pos
  have h4 := W.Ba_pos
  have h5 := W.C_pos
  have h6 := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 16) (by linarith : 0 < 4 * W.Ba + 1))
    W.Com_pos
  unfold KC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The constants of (e:old)–(e:nominal) produced by Lemma 3.1. -/
def K : OldConsts where
  c := W.Kc
  C := W.KC
  c_pos := W.Kc_pos
  c_le_C := by
    have := W.cGrow_le
    have := W.KC_facts.2.1
    have := W.cGrow_pos
    unfold Kc
    linarith

end WaveConsts

theorem MatLipOn.mono {X : ℝ → Mat2} {K K' a b : ℝ} (h : MatLipOn X K a b) (hK : K ≤ K') :
    MatLipOn X K' a b := fun t₁ h₁ t₂ h₂ =>
  (h t₁ h₁ t₂ h₂).trans (mul_le_mul_of_nonneg_right hK (abs_nonneg _))

/-! ### The new frame on the last interval -/

/-- The coefficients of the relative system (e:relative) for the flows of `M` and `M'`. -/
def rel11 (M M' F : ℝ → Mat2) (t : ℝ) : ℝ := Frame.chi M' F t - Frame.chi M F t
/-- See `rel11`. -/
def rel12 (M M' F : ℝ → Mat2) (t : ℝ) : ℝ := Frame.m12 M' F t + Frame.om M F t
/-- See `rel11`. -/
def rel21 (M M' F : ℝ → Mat2) (t : ℝ) : ℝ := Frame.om M' F t - Frame.om M F t

namespace IsLinearFlow

variable {M M' F F' : ℝ → Mat2} {T : ℝ}

theorem rel_d1 (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F')
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (Frame.v1 F F')
      (rel11 M M' F t * Frame.v1 F F' t + rel12 M M' F t * Frame.v2 F F' t) (Icc 0 T) t :=
  fun _ ht => hF.v1_hasDeriv hF' htr htr' ht

theorem rel_d2 (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F')
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (Frame.v2 F F')
      (rel21 M M' F t * Frame.v1 F F' t -
        (2 * Frame.chi M F t + rel11 M M' F t) * Frame.v2 F F' t) (Icc 0 T) t := fun t ht =>
  (hF.v2_hasDeriv hF' htr htr' ht).congr_deriv (by unfold rel21 rel11; ring)

theorem rel_ne (hF : IsLinearFlow M T F) (hF' : IsLinearFlow M' T F')
    (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (htr' : ∀ t ∈ Icc 0 T, (M' t).trace = 0) :
    ∀ t ∈ Icc 0 T, Frame.v1 F F' t ≠ 0 ∨ Frame.v2 F F' t ≠ 0 := by
  intro t ht
  have := hF.v_sq_pos hF' htr htr' ht
  by_contra hcon
  push Not at hcon
  rw [hcon.1, hcon.2] at this
  simp at this

end IsLinearFlow

/-- **The end of the proof of Lemma 3.1**, common to all strips: the conclusions of
`SQG.Stretch.main` for the relative vector give the conclusions of the lemma.

`M, F` are the old matrix and its flow (`M = 0`, `F = 1` for the first strip), and
`χ, ω, a11, a12, a21` are the coefficients of the relative system. -/
theorem conclude (W : WaveConsts) {τ L1 : ℝ} {j : ℕ} {M Mhat E F F' : ℝ → Mat2}
    {χ ω a11 a12 a21 gOld : ℝ → ℝ} {Lr Ke Be : ℝ}
    (h1 : 1 ≤ L1) (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hF : IsLinearFlow M (Params.T L1) F) (htr : ∀ t ∈ Icc 0 (Params.T L1), (M t).trace = 0)
    (hF' : IsLinearFlow (fun t => Mhat t + E t) (Params.T L1) F')
    (htr' : ∀ t ∈ Icc 0 (Params.T L1), (Mhat t + E t).trace = 0)
    (hcont : ContinuousOn (fun t => Mhat t + E t) (Icc 0 (Params.T L1)))
    (hbound : ∀ t ∈ Icc 0 (Params.T L1), frob (Mhat t + E t) ≤ W.KC * Params.H L1 j)
    (hEb : ∀ t ∈ Icc 0 (Params.T L1), frob (E t) ≤ exp (-Params.L L1 j ^ (1 / 10 : ℝ)))
    (hmc : MainConcl W.c1 W.C1 W.lam0 W.lam1 (Params.L L1 j) (Params.H L1 j) (Params.T L1)
      (Frame.v1 F F') (Frame.v2 F F') a11 a12 a21 χ ω)
    (e1 : ∀ t ∈ Icc 0 (Params.T L1), χ t + a11 t = Frame.chi (fun t => Mhat t + E t) F t)
    (e2 : ∀ t ∈ Icc 0 (Params.T L1), a12 t + a21 t = Frame.bStar (fun t => Mhat t + E t) F t)
    (e3 : ∀ t ∈ Icc 0 (Params.T L1), ω t + a21 t = Frame.om (fun t => Mhat t + E t) F t)
    (e4 : ∀ t ∈ Icc 0 (Params.T L1), a12 t - ω t = Frame.m12 (fun t => Mhat t + E t) F t)
    (hratio : ∀ u t, 0 ≤ u → u ≤ t → t ≤ Params.T L1 → Frame.g F u / Frame.g F t ≤ Lr)
    (hLr : 4 * Lr ≤ Params.L L1 j ^ (5 / 4 : ℝ))
    (hgT1 : 1 ≤ Frame.g F (Params.T L1))
    (hgTu : Frame.g F (Params.T L1) * exp (CGrow W.c1 W.C1 W.lam0 * Params.L L1 j) ≤
      exp (W.KC * Params.L L1 j))
    (ha : 0 ≤ Params.T L1 - τ * Params.L L1 j ^ 12 / Params.H L1 j)
    (hhat : MatLipB Mhat Ke Be
      (Icc (Params.T L1 - τ * Params.L L1 j ^ 12 / Params.H L1 j) (Params.T L1)))
    (hKe : 2 * Ke ≤ W.KC * Params.H L1 j ^ 2 / Params.L L1 j ^ 22)
    (hKe2 : 8 * Ke + 16 * Be * (Com W.c1 W.C1 * Params.H L1 j / Params.L L1 j ^ 22) ≤
      W.KC * Params.H L1 j ^ 2 / Params.L L1 j ^ 22)
    (hgOld : ∀ t ∈ Icc 0 (Params.T L1), gOld t = Frame.g F t) :
    StretchConclusion W.K τ L1 j Mhat (fun t => Mhat t + E t) F' gOld := by
  have hLpos : 0 < Params.L L1 j := ParamsAux.L_pos L1 j h1
  have hHpos : 0 < Params.H L1 j := ParamsAux.H_pos L1 j
  have hT1 : 1 ≤ Params.T L1 := ParamsAux.one_le_T L1 h1
  have hT0 : (0 : ℝ) ≤ Params.T L1 := by linarith
  have hTm : Params.T L1 ∈ Icc 0 (Params.T L1) := ⟨hT0, le_rfl⟩
  have h0m : (0 : ℝ) ∈ Icc 0 (Params.T L1) := ⟨le_rfl, hT0⟩
  have hL12 : 0 < Params.L L1 j ^ 12 := by positivity
  have hsubI : Icc (Params.T L1 - τ * Params.L L1 j ^ 12 / Params.H L1 j) (Params.T L1) ⊆
      Icc 0 (Params.T L1) := Icc_subset_Icc ha le_rfl
  have hτle : τ * Params.L L1 j ^ 12 / Params.H L1 j ≤
      Params.L L1 j ^ 12 / (4 * Params.H L1 j) := by
    rw [div_le_div_iff₀ hHpos (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 4 * τ) (mul_nonneg hL12.le hHpos.le)]
  have hsubJ : Icc (Params.T L1 - τ * Params.L L1 j ^ 12 / Params.H L1 j) (Params.T L1) ⊆
      Icc (Params.T L1 - Params.L L1 j ^ 12 / (4 * Params.H L1 j)) (Params.T L1) :=
    Icc_subset_Icc (by linarith) le_rfl
  have hTa : Params.T L1 ∈
      Icc (Params.T L1 - τ * Params.L L1 j ^ 12 / Params.H L1 j) (Params.T L1) :=
    ⟨by linarith [div_nonneg (mul_nonneg hτ.le hL12.le) hHpos.le], le_rfl⟩
  have hKc : W.Kc = cGrow W.c1 W.C1 W.lam1 / 2 := rfl
  have hcG := W.cGrow_pos
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := W.KC_facts
  -- the new length
  have hgn : ∀ t ∈ Icc 0 (Params.T L1), Frame.g F' t =
      Frame.g F t * √(Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2) := fun t ht => hF.g_new htr ht
  have hV0 : √(Frame.v1 F F' 0 ^ 2 + Frame.v2 F F' 0 ^ 2) = 1 := by
    rw [hF.v1_zero hF', hF.v2_zero hF']; simp
  -- the new frame on the last interval
  have hchi : ∀ t ∈ Icc (Params.T L1 - τ * Params.L L1 j ^ 12 / Params.H L1 j) (Params.T L1),
      cGrow W.c1 W.C1 W.lam1 * Params.H L1 j / Params.L L1 j ^ 11 ≤
          Frame.chi (fun t => Mhat t + E t) F' t ∧
        Frame.chi (fun t => Mhat t + E t) F' t ≤
          Cchi W.c1 W.C1 * Params.H L1 j / Params.L L1 j ^ 11 := by
    intro t ht
    have ht0 := hsubI ht
    rw [hF.chi_new hF' htr htr' ht0 _ (htr' t ht0), ← e1 t ht0, ← e2 t ht0]
    exact ⟨hmc.chi_ge t (hsubJ ht), hmc.chi_le t (hsubJ ht)⟩
  have hb : ∀ t ∈ Icc (Params.T L1 - τ * Params.L L1 j ^ 12 / Params.H L1 j) (Params.T L1),
      cGrow W.c1 W.C1 W.lam1 * Params.H L1 j ≤ Frame.bStar (fun t => Mhat t + E t) F' t ∧
        Frame.bStar (fun t => Mhat t + E t) F' t ≤ (W.C1 + 1) * Params.H L1 j := by
    intro t ht
    have ht0 := hsubI ht
    rw [hF.bStar_new hF' htr htr' ht0 _ (htr' t ht0), ← e1 t ht0, ← e2 t ht0]
    exact ⟨hmc.b_ge t (hsubJ ht), hmc.b_le t (hsubJ ht)⟩
  have hom : ∀ t ∈ Icc (Params.T L1 - τ * Params.L L1 j ^ 12 / Params.H L1 j) (Params.T L1),
      |Frame.om (fun t => Mhat t + E t) F' t| ≤
        Com W.c1 W.C1 * Params.H L1 j / Params.L L1 j ^ 22 := by
    intro t ht
    have ht0 := hsubI ht
    rw [hF.om_new hF' htr htr' ht0 _ (htr' t ht0), ← e1 t ht0, ← e3 t ht0, ← e4 t ht0]
    exact hmc.om_abs t (hsubJ ht)
  have hL11 : 0 < Params.H L1 j / Params.L L1 j ^ 11 := by positivity
  refine ⟨⟨hcont, htr', hF', hbound, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- `R ≥ e^{cL}`
    show exp (W.Kc * Params.L L1 j) ≤ Frame.g F' (Params.T L1)
    rw [hgn _ hTm]
    have h2 := hmc.grow_ge
    have h3 : exp (W.Kc * Params.L L1 j) ≤ exp (cGrow W.c1 W.C1 W.lam1 * Params.L L1 j) :=
      exp_le_exp.mpr (by rw [hKc]; nlinarith)
    have h4 : (0 : ℝ) ≤ √(Frame.v1 F F' (Params.T L1) ^ 2 + Frame.v2 F F' (Params.T L1) ^ 2) :=
      Real.sqrt_nonneg _
    nlinarith
  · -- `R ≤ e^{CL}`
    show Frame.g F' (Params.T L1) ≤ exp (W.KC * Params.L L1 j)
    rw [hgn _ hTm]
    have h2 := hmc.grow_le
    have h3 : (0 : ℝ) ≤ Frame.g F (Params.T L1) := by linarith
    exact (mul_le_mul_of_nonneg_left h2 h3).trans hgTu
  · -- the ratio
    intro u t hu hut htT
    show Frame.g F' u / Frame.g F' t ≤ Params.L L1 (j + 1)
    rw [Params.L_succ L1 j (by linarith)]
    have htm : t ∈ Icc 0 (Params.T L1) := ⟨hu.trans hut, htT⟩
    have hum : u ∈ Icc 0 (Params.T L1) := ⟨hu, hut.trans htT⟩
    have hgt' := hF'.g_pos htr' htm
    have hgt := hF.g_pos htr htm
    have hgu := hF.g_pos htr hum
    rw [div_le_iff₀ hgt']
    have h2 := hmc.ratio u t hu hut htT
    have h3 := hratio u t hu hut htT
    rw [div_le_iff₀ hgt] at h3
    have hLr0 : 0 ≤ Lr := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hVt : (0 : ℝ) ≤ √(Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2) := Real.sqrt_nonneg _
    have hVu : (0 : ℝ) ≤ √(Frame.v1 F F' u ^ 2 + Frame.v2 F F' u ^ 2) := Real.sqrt_nonneg _
    rw [hgn u hum, hgn t htm]
    calc Frame.g F u * √(Frame.v1 F F' u ^ 2 + Frame.v2 F F' u ^ 2)
        ≤ (Lr * Frame.g F t) * (4 * √(Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2)) :=
          mul_le_mul h3 h2 hVu (mul_nonneg hLr0 hgt.le)
      _ = (4 * Lr) * (Frame.g F t * √(Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2)) := by ring
      _ ≤ Params.L L1 j ^ (5 / 4 : ℝ) *
            (Frame.g F t * √(Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2)) :=
          mul_le_mul_of_nonneg_right hLr (mul_nonneg hgt.le hVt)
  · -- `χ` on the last interval
    intro t ht
    obtain ⟨h2, h3⟩ := hchi t ht
    show W.Kc * Params.H L1 j / Params.L L1 j ^ 11 ≤ _ ∧
      _ ≤ W.KC * Params.H L1 j / Params.L L1 j ^ 11
    have e5 : ∀ c : ℝ, c * Params.H L1 j / Params.L L1 j ^ 11 =
        c * (Params.H L1 j / Params.L L1 j ^ 11) := fun c => by ring
    rw [e5] at h2 h3 ⊢
    rw [e5]
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ hL11.le) h2
      rw [hKc]; linarith
    · exact h3.trans (mul_le_mul_of_nonneg_right k1 hL11.le)
  · -- `b_*` on the last interval
    intro t ht
    obtain ⟨h2, h3⟩ := hb t ht
    show W.Kc * Params.H L1 j ≤ _ ∧ _ ≤ W.KC * Params.H L1 j
    constructor
    · refine le_trans (mul_le_mul_of_nonneg_right ?_ hHpos.le) h2
      rw [hKc]; linarith
    · exact h3.trans (mul_le_mul_of_nonneg_right k2 hHpos.le)
  · -- `b_0` is close to `b_*`
    intro t ht
    have ht0 := hsubI ht
    show |Frame.bStar (fun t => Mhat t + E t) F' t - Frame.bStar Mhat F' t| ≤
      2 * exp (-Params.L L1 j ^ (1 / 10 : ℝ))
    rw [Frame.bStar_add]
    have h2 := Frame.abs_bStar_le E (hF'.pos htr' ht0)
    have h3 := hEb t ht0
    have e5 : Frame.bStar Mhat F' t + Frame.bStar E F' t - Frame.bStar Mhat F' t =
        Frame.bStar E F' t := by ring
    rw [e5]
    linarith
  · -- `b_0` is Lipschitz
    intro t₁ h₁ t₂ h₂
    have h2 := hF'.bStar_lip htr' ha hhat hom t₁ h₁ t₂ h₂
    exact h2.trans (mul_le_mul_of_nonneg_right hKe2 (abs_nonneg _))
  · -- the lower bound for the matrix at `T`
    show W.Kc * Params.H L1 j ≤ frob (Mhat (Params.T L1) + E (Params.T L1))
    have h2 := (hb _ hTa).1
    have h3 := Frame.abs_bStar_le (fun t => Mhat t + E t) (hF'.pos htr' hTm)
    have h4 := le_abs_self (Frame.bStar (fun t => Mhat t + E t) F' (Params.T L1))
    rw [hKc]
    have h5 : frob ((fun t => Mhat t + E t) (Params.T L1)) =
      frob (Mhat (Params.T L1) + E (Params.T L1)) := rfl
    rw [h5] at h3
    linarith
  · -- the derivative of `M̂`
    exact hhat.matLipOn.mono hKe
  · -- the ratio of the lengths
    intro t ht
    rw [hgOld t ht]
    have hgt' := hF'.g_pos htr' ht
    have hgt := hF.g_pos htr ht
    rw [div_le_iff₀ hgt']
    have h2 := hmc.ratio 0 t le_rfl ht.1 ht.2
    rw [hV0] at h2
    rw [hgn t ht]
    show Frame.g F t ≤ W.KC * _
    nlinarith [mul_nonneg hgt.le
        (by linarith : (0:ℝ) ≤ 4 * √(Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2) - 1),
      mul_nonneg (by linarith : (0:ℝ) ≤ W.KC - 4)
        (mul_nonneg hgt.le (Real.sqrt_nonneg (Frame.v1 F F' t ^ 2 + Frame.v2 F F' t ^ 2)))]

/-! ### Auxiliary facts for the two cases of Lemma 3.1 -/

theorem continuousOn_matMul {X Y : ℝ → Mat2} {s : Set ℝ} (hX : ContinuousOn X s)
    (hY : ContinuousOn Y s) : ContinuousOn (fun t => X t * Y t) s := by
  refine continuousOn_of_entries fun i j => ?_
  have e : (fun t => (X t * Y t) i j) = fun t => X t i 0 * Y t 0 j + X t i 1 * Y t 1 j := by
    funext t; simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e]
  exact ((continuousOn_entry hX i 0).mul (continuousOn_entry hY 0 j)).add
    ((continuousOn_entry hX i 1).mul (continuousOn_entry hY 1 j))

theorem continuousOn_matTranspose {X : ℝ → Mat2} {s : Set ℝ} (hX : ContinuousOn X s) :
    ContinuousOn (fun t => (X t).transpose) s :=
  continuousOn_of_entries fun i j => continuousOn_entry hX j i

theorem continuousOn_matSmul {c : ℝ → ℝ} {X : ℝ → Mat2} {s : Set ℝ} (hc : ContinuousOn c s)
    (hX : ContinuousOn X s) : ContinuousOn (fun t => c t • X t) s := by
  refine continuousOn_of_entries fun i j => ?_
  have e : (fun t => (c t • X t) i j) = fun t => c t * X t i j := by
    funext t; simp
  rw [e]
  exact hc.mul (continuousOn_entry hX i j)

theorem continuousOn_matAdd {X Y : ℝ → Mat2} {s : Set ℝ} (hX : ContinuousOn X s)
    (hY : ContinuousOn Y s) : ContinuousOn (fun t => X t + Y t) s := by
  refine continuousOn_of_entries fun i j => ?_
  have e : (fun t => (X t + Y t) i j) = fun t => X t i j + Y t i j := by
    funext t; simp
  rw [e]
  exact (continuousOn_entry hX i j).add (continuousOn_entry hY i j)

theorem hasDerivWithinAt_of_entries {F : ℝ → Mat2} {F' : Mat2} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun t => F t i j) (F' i j) s t) : HasDerivWithinAt F F' s t :=
  hasDerivWithinAt_pi.2 fun i => hasDerivWithinAt_pi.2 fun j => h i j

/-- The flow of the zero matrix. -/
theorem IsLinearFlow.zero (T : ℝ) : IsLinearFlow (fun _ => (0 : Mat2)) T (fun _ => 1) :=
  ⟨rfl, fun t _ => hasDerivWithinAt_of_entries fun i j => by
    simpa using hasDerivWithinAt_const t (Icc 0 T) ((1 : Mat2) i j)⟩

namespace Frame

theorem g_one (t : ℝ) : g (fun _ => (1 : Mat2)) t = 1 := by simp [g]

theorem chi_one (M : ℝ → Mat2) (t : ℝ) : chi M (fun _ => (1 : Mat2)) t = M t 0 0 := by
  simp [chi, e_one, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

theorem om_one (M : ℝ → Mat2) (t : ℝ) : om M (fun _ => (1 : Mat2)) t = M t 1 0 := by
  simp [om, ePerp, e_one, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

theorem m12_one (M : ℝ → Mat2) (t : ℝ) : m12 M (fun _ => (1 : Mat2)) t = M t 0 1 := by
  simp [m12, ePerp, e_one, dotProduct, Matrix.mulVec, Fin.sum_univ_two]

theorem abs_O_le {F : ℝ → Mat2} {t : ℝ} (hp : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) (i j : Fin 2) :
    |O F t i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp [O] <;>
    first | exact abs_e0_le hp | exact abs_e1_le hp

/-- The entries of `O A Oᵗ` are bounded by four times those of `A`. -/
theorem conj_entry_le {F : ℝ → Mat2} {t : ℝ} (hp : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) {A : Mat2}
    {Ba : ℝ} (hA : ∀ i j, |A i j| ≤ Ba) (i j : Fin 2) :
    |(O F t * A * (O F t).transpose) i j| ≤ 4 * Ba := by
  have hO : MatLipB (fun _ : ℝ => O F t) 0 1 {t} := fun i j =>
    ⟨fun _ _ => abs_O_le hp i j, fun _ _ _ _ => by simp⟩
  have hA' : MatLipB (fun _ : ℝ => A) 0 Ba {t} := fun i j =>
    ⟨fun _ _ => hA i j, fun _ _ _ _ => by simp⟩
  have h := (((hO.mul hA').mul hO.transpose) i j).1 t (Set.mem_singleton t)
  beta_reduce at h
  linarith

end Frame

/-! The frame components of the new matrix (e:newmatrix). -/

section newMatrix

variable (lv : Level) (M F A E : ℝ → Mat2) {t : ℝ}

theorem chi_newMatrix (hp : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    Frame.chi (fun t => newMatrix lv M F A t + E t) F t =
      Frame.chi M F t + lv.nu F t * A t 0 0 + Frame.chi E F t := by
  have h1 := Frame.chi_add (newMatrix lv M F A) E F t
  have h2 : Frame.chi (newMatrix lv M F A) F t = Frame.chi M F t +
      Frame.chi (fun t => lv.nu F t • (Frame.O F t * A t * (Frame.O F t).transpose)) F t :=
    Frame.chi_add M _ F t
  have h3 := Frame.chi_conj (fun t => lv.nu F t) A hp
  rw [h1, h2, h3]

theorem om_newMatrix (hp : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    Frame.om (fun t => newMatrix lv M F A t + E t) F t =
      Frame.om M F t + lv.nu F t * A t 1 0 + Frame.om E F t := by
  have h1 := Frame.om_add (newMatrix lv M F A) E F t
  have h2 : Frame.om (newMatrix lv M F A) F t = Frame.om M F t +
      Frame.om (fun t => lv.nu F t • (Frame.O F t * A t * (Frame.O F t).transpose)) F t :=
    Frame.om_add M _ F t
  have h3 := Frame.om_conj (fun t => lv.nu F t) A hp
  rw [h1, h2, h3]

theorem m12_newMatrix (hp : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2) :
    Frame.m12 (fun t => newMatrix lv M F A t + E t) F t =
      Frame.m12 M F t + lv.nu F t * A t 0 1 + Frame.m12 E F t := by
  have h1 := Frame.m12_add (newMatrix lv M F A) E F t
  have h2 : Frame.m12 (newMatrix lv M F A) F t = Frame.m12 M F t +
      Frame.m12 (fun t => lv.nu F t • (Frame.O F t * A t * (Frame.O F t).transpose)) F t :=
    Frame.m12_add M _ F t
  have h3 := Frame.m12_conj (fun t => lv.nu F t) A hp
  rw [h1, h2, h3]

end newMatrix

/-- The entries of the wave matrix are bounded. -/
theorem WaveHyp.entry_le {W : WaveConsts} {τ : ℝ} {n₀ : ℕ} {lv : Level} {lamf : ℝ}
    {sfun : ℝ → ℝ} {A : ℝ → Mat2} (h : WaveHyp W τ n₀ lv lamf sfun A) (hL : 1 ≤ lv.L)
    (hQ : 1 ≤ lv.Q) (hlam : 0 ≤ lamf) {t : ℝ} (ht : t ∈ Icc 0 lv.T) (hs : sfun t ≤ 0)
    (i j : Fin 2) : |A t i j| ≤ W.Ba := by
  have hC := W.C_pos
  have hc := W.c_pos
  have hβ := W.beta0_pos
  have hBa : W.Ba = W.C + W.beta0 + 1 := rfl
  have htr := h.trace t ht
  rw [Matrix.trace_fin_two] at htr
  by_cases hcase : sfun t ≤ -lv.S lamf
  · have h1 := h.early t ht hcase
    have hQn : (lv.Q ^ n₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hQ)
    obtain ⟨b, hb⟩ : ∃ b, b = frob (A t - !![0, W.beta0; 0, 0]) := ⟨_, rfl⟩
    rw [← hb] at h1
    have h00 := abs_entry_le_frob (A t - !![0, W.beta0; 0, 0]) 0 0
    have h01 := abs_entry_le_frob (A t - !![0, W.beta0; 0, 0]) 0 1
    have h10 := abs_entry_le_frob (A t - !![0, W.beta0; 0, 0]) 1 0
    have h11 := abs_entry_le_frob (A t - !![0, W.beta0; 0, 0]) 1 1
    rw [← hb] at h00 h01 h10 h11
    simp at h00 h01 h10 h11
    have h01' := abs_le.mp h01
    rw [hBa]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linarith
    · rw [abs_le]; constructor <;> linarith
    · linarith
    · linarith
  · push Not at hcase
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h.wave t ht hcase.le
    have hLpos : 0 < lv.L := by linarith
    have hr0 : 0 ≤ lv.r lamf (sfun t) := by unfold Level.r; positivity
    have hr1 : lv.r lamf (sfun t) ≤ 1 := by
      unfold Level.r Level.h
      rw [div_le_one (by positivity)]
      have h6 : exp (lamf / lv.L ^ 12 * sfun t) ≤ 1 :=
        exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
      exact h6.trans (one_le_pow₀ hL)
    have hi0 : 0 ≤ (lv.L ^ 100)⁻¹ := by positivity
    have hi1 : (lv.L ^ 100)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL)
    have hCr : W.C * lv.r lamf (sfun t) ≤ W.C := by nlinarith
    have hcr : 0 ≤ W.c * lv.r lamf (sfun t) := by positivity
    have h3' := abs_le.mp h3
    have h11 : A t 1 1 = -A t 0 0 := by linarith
    rw [hBa]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [h11, abs_neg]; linarith

/-! ### Identities for the coefficients of the relative system -/

section rel

variable (M M' F : ℝ → Mat2) (t : ℝ)

theorem rel_e1 : Frame.chi M F t + rel11 M M' F t = Frame.chi M' F t := by unfold rel11; ring
theorem rel_e2 : rel12 M M' F t + rel21 M M' F t = Frame.bStar M' F t := by
  unfold rel12 rel21; rw [Frame.bStar_eq]; ring
theorem rel_e3 : Frame.om M F t + rel21 M M' F t = Frame.om M' F t := by unfold rel21; ring
theorem rel_e4 : rel12 M M' F t - Frame.om M F t = Frame.m12 M' F t := by unfold rel12; ring

end rel

/-! ### Largeness conditions -/

/-- The largeness conditions on `L = L_j` used in the assembly of Lemma 3.1, with
`l = L^{4/5}`, `Q = exp((log L)²)`, `ρ = exp(-L^{1/10})`. -/
structure TopLarge (W : WaveConsts) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  logQ : 1 ≤ log (exp (log L ^ 2)) ^ 2
  ρ60 : (L ^ 100)⁻¹ + exp (-L ^ (1 / 10 : ℝ)) ≤ 1 / L ^ 60
  ρc : 2 * exp (-L ^ (1 / 10 : ℝ)) ≤ W.c
  ρ1 : exp (-L ^ (1 / 10 : ℝ)) ≤ 1
  ratio : 4 * L ≤ L ^ (5 / 4 : ℝ)
  two_l : 2 * L ^ (4 / 5 : ℝ) ≤ L
  Qbig : 2 * (W.KC + 1 + 12 * W.Ba * W.KC) * L ^ 26 ≤ exp (log L ^ 2)
  KCQ : W.KC ≤ exp (log L ^ 2)
  Q4 : 4 ≤ exp (log L ^ 2)
  L12 : L ^ 12 ≤ exp (log L ^ 2)

theorem topLarge_of_le (W : WaveConsts) : ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → TopLarge W L := by
  have hev : ∀ᶠ L : ℝ in Filter.atTop, TopLarge W L := by
    filter_upwards [Filter.eventually_ge_atTop 256, ev_log_ge 1, ev_poly_Q_rho 2 60 0,
      ev_poly_Q_rho (2 / W.c) 0 0, ev_poly_le_Q (2 * (W.KC + 1 + 12 * W.Ba * W.KC)) 26,
      ev_poly_le_Q W.KC 0, ev_poly_le_Q 4 0, ev_poly_le_Q 1 12] with L h256 hx hρ60 hρc hQbig
      hKCQ hQ4 hL12
    have hL1 : (1 : ℝ) ≤ L := by linarith
    have hLpos : 0 < L := by linarith
    have hρpos : 0 < exp (-L ^ (1 / 10 : ℝ)) := exp_pos _
    refine ⟨hL1, ?_, ?_, ?_, ?_, ?_, ?_, hQbig, by simpa using hKCQ, by simpa using hQ4,
      by simpa using hL12⟩
    · rw [log_exp]
      have a1 : 1 ≤ log L ^ 2 := by nlinarith [hx.2]
      nlinarith
    · simp only [pow_zero, mul_one] at hρ60
      have h100 : (L ^ 100)⁻¹ ≤ 1 / L ^ 60 / 2 := by
        rw [div_div, ← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        have e : L ^ 100 = L ^ 60 * L ^ 40 := by ring
        rw [e]
        have : (2 : ℝ) ≤ L ^ 40 := le_trans (by linarith) (le_self_pow₀ hL1 (by norm_num))
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hρ : exp (-L ^ (1 / 10 : ℝ)) ≤ 1 / L ^ 60 / 2 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        linarith
      linarith
    · simp only [pow_zero, mul_one] at hρc
      rw [div_mul_eq_mul_div, div_le_iff₀ W.c_pos] at hρc
      linarith
    · exact exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hLpos.le _))
    · -- `4 L ≤ L^{5/4}`
      have e : L ^ (5 / 4 : ℝ) = L * L ^ (1 / 4 : ℝ) := by
        rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, rpow_add hLpos, rpow_one]
      have h4 : (4 : ℝ) ≤ L ^ (1 / 4 : ℝ) := by
        by_contra hcon
        push Not at hcon
        have h0 : (0 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_nonneg hLpos.le _
        have e2 : (L ^ (1 / 4 : ℝ)) ^ 4 = L := by
          rw [← rpow_natCast, ← rpow_mul hLpos.le]; norm_num
        have : (L ^ (1 / 4 : ℝ)) ^ 4 < 4 ^ 4 := pow_lt_pow_left₀ hcon h0 (by norm_num)
        rw [e2] at this
        norm_num at this
        linarith
      rw [e]
      nlinarith
    · -- `2 L^{4/5} ≤ L`
      have e : L = L ^ (4 / 5 : ℝ) * L ^ (1 / 5 : ℝ) := by
        rw [← rpow_add hLpos]; norm_num
      have h2 : (2 : ℝ) ≤ L ^ (1 / 5 : ℝ) := by
        by_contra hcon
        push Not at hcon
        have h0 : (0 : ℝ) ≤ L ^ (1 / 5 : ℝ) := Real.rpow_nonneg hLpos.le _
        have e2 : (L ^ (1 / 5 : ℝ)) ^ 5 = L := by
          rw [← rpow_natCast, ← rpow_mul hLpos.le]; norm_num
        have : (L ^ (1 / 5 : ℝ)) ^ 5 < 2 ^ 5 := pow_lt_pow_left₀ hcon h0 (by norm_num)
        rw [e2] at this
        norm_num at this
        linarith
      have h0 : (0 : ℝ) ≤ L ^ (4 / 5 : ℝ) := Real.rpow_nonneg hLpos.le _
      nlinarith
  exact Filter.eventually_atTop.mp hev

/-- The arithmetic of the Lipschitz constants of `M̂_j` for a strip `j ≥ 2`. -/
theorem lip_arith {KC Ba Cm WC L l Q H Hp : ℝ} (hKC : 0 ≤ KC) (hBa : 0 ≤ Ba) (hCm : 0 ≤ Cm)
    (hWC : 0 ≤ WC) (hL : 1 ≤ L) (hl : 1 ≤ l) (hlL : l ≤ L) (hHp : 1 ≤ Hp) (hH : H = Q * Hp)
    (hQ : 2 * (KC + 1 + 12 * Ba * KC) * L ^ 26 ≤ Q) (hKCQ : KC ≤ Q) (hQ1 : 1 ≤ Q)
    (hk : 4 * (8 * WC + 1) + 16 * (4 * Ba + 1) * Cm ≤ KC) :
    8 * ((KC * Hp ^ 2 / l ^ 22 + Hp ^ 2 * l ^ 4) +
        ((KC * Hp * H) * (4 * Ba) + H * (8 * (KC * Hp) * Ba + 4 * (WC * H / L ^ 22)))) +
      16 * (KC * Hp + H * (4 * Ba)) * (Cm * H / L ^ 22) ≤ KC * H ^ 2 / L ^ 22 ∧
    2 * ((KC * Hp ^ 2 / l ^ 22 + Hp ^ 2 * l ^ 4) +
        ((KC * Hp * H) * (4 * Ba) + H * (8 * (KC * Hp) * Ba + 4 * (WC * H / L ^ 22)))) ≤
      KC * H ^ 2 / L ^ 22 := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have hQ0 : 0 < Q := by linarith
  have hHp0 : 0 < Hp := by linarith
  have hH0 : 0 < H := by rw [hH]; positivity
  have hL22 : 0 < L ^ 22 := by positivity
  obtain ⟨u, hu⟩ : ∃ u, u = H ^ 2 / L ^ 22 := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hT1 : KC * Hp ^ 2 / l ^ 22 + Hp ^ 2 * l ^ 4 + 12 * Ba * KC * Hp * H ≤ u / 2 := by
    have a0 : KC * Hp ^ 2 / l ^ 22 ≤ KC * Hp ^ 2 := div_le_self (by positivity) (one_le_pow₀ hl)
    have a1 : Hp ^ 2 * l ^ 4 ≤ Hp ^ 2 * L ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0.le hlL 4) (by positivity)
    have a2 : (KC * Hp ^ 2 + Hp ^ 2 * L ^ 4 + 12 * Ba * KC * Hp * H) * L ^ 22 ≤ H ^ 2 / 2 := by
      rw [hH]
      have b1 : L ^ 22 ≤ L ^ 26 := pow_le_pow_right₀ hL (by norm_num)
      have b2 : L ^ 26 ≤ L ^ 26 * Q := le_mul_of_one_le_right (by positivity) hQ1
      have b3 : (KC + L ^ 4 + 12 * Ba * KC * Q) * L ^ 22 ≤
          (KC + 1 + 12 * Ba * KC) * L ^ 26 * Q := by
        have c1 : KC * L ^ 22 ≤ KC * (L ^ 26 * Q) := mul_le_mul_of_nonneg_left (b1.trans b2) hKC
        have c2 : 12 * Ba * KC * Q * L ^ 22 ≤ 12 * Ba * KC * Q * L ^ 26 :=
          mul_le_mul_of_nonneg_left b1 (by positivity)
        have c3 : L ^ 4 * L ^ 22 = L ^ 26 := by ring
        linarith
      have b4 : (KC + 1 + 12 * Ba * KC) * L ^ 26 * Q ≤ Q ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right hQ hQ0.le
        linarith
      have b5 := mul_le_mul_of_nonneg_left (b3.trans b4) (by positivity : (0 : ℝ) ≤ Hp ^ 2)
      linarith
    have a3 : KC * Hp ^ 2 + Hp ^ 2 * L ^ 4 + 12 * Ba * KC * Hp * H ≤ u / 2 := by
      rw [hu, div_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hT3 : KC * Hp * (Cm * H / L ^ 22) ≤ Cm * u := by
    have a1 : KC * Hp ≤ H := by rw [hH]; exact mul_le_mul_of_nonneg_right hKCQ hHp0.le
    have a2 : 0 ≤ Cm * H / L ^ 22 := by positivity
    have a3 := mul_le_mul_of_nonneg_right a1 a2
    have e : H * (Cm * H / L ^ 22) = Cm * u := by rw [hu]; ring
    linarith
  have e4 : H * (4 * Ba) * (Cm * H / L ^ 22) = 4 * Ba * Cm * u := by rw [hu]; ring
  have e5 : KC * H ^ 2 / L ^ 22 = KC * u := by rw [hu]; ring
  have e6 : H * (4 * (WC * H / L ^ 22)) = 4 * WC * u := by rw [hu]; ring
  have hfin : (4 * (8 * WC + 1) + 16 * (4 * Ba + 1) * Cm) * u ≤ KC * u :=
    mul_le_mul_of_nonneg_right hk hu0
  have h7 : 0 ≤ 16 * (4 * Ba + 1) * Cm * u := by positivity
  have h8 : 0 ≤ WC * u := by positivity
  rw [e5]
  constructor
  · linarith
  · linarith

/-! ### The first strip -/

set_option maxHeartbeats 1600000 in
theorem stretch_base (W : WaveConsts) {τ L1 : ℝ} (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4)
    (hML : MainLarge W.c1 W.C1 W.lam0 W.lam1 L1) (hTL : TopLarge W L1)
    {A E F' : ℝ → Mat2}
    (hA : WaveHyp W τ 7 (level L1 1) 1 (fun t => t - Params.T L1) A)
    (hE : ErrHyp τ (Params.rho L1 1) (level L1 1) E)
    (hF' : IsLinearFlow (fun t => A t + E t) (Params.T L1) F') :
    StretchConclusion W.K τ L1 1 A (fun t => A t + E t) F' (fun _ => 1) := by
  have h1 : 1 ≤ L1 := hTL.one_le
  have hLpos : 0 < L1 := by linarith
  have hLe : Params.L L1 1 = L1 := Params.L_one L1
  have hHe : Params.H L1 1 = 1 := Params.H_one L1
  have hTe : Params.T L1 = L1 ^ 12 := rfl
  have hT0 : 0 ≤ Params.T L1 := by rw [hTe]; positivity
  have hρe : Params.rho L1 1 = exp (-L1 ^ (1 / 10 : ℝ)) := by unfold Params.rho; rw [hLe]
  have hC := W.C_pos
  have hc := W.c_pos
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := W.KC_facts
  have hBa := W.Ba_pos
  have hρ60 := hTL.ρ60
  have hρc := hTL.ρc
  have hρ1 := hTL.ρ1
  -- the error
  have hEb : ∀ t ∈ Icc 0 (Params.T L1), frob (E t) ≤ exp (-L1 ^ (1 / 10 : ℝ)) := fun t ht => by
    have := hE.bound t ht; rwa [hρe] at this
  have hEe : ∀ t ∈ Icc 0 (Params.T L1), ∀ i j, |E t i j| ≤ exp (-L1 ^ (1 / 10 : ℝ)) :=
    fun t ht i j => (abs_entry_le_frob _ i j).trans (hEb t ht)
  -- the wave
  have hS : ∀ t ∈ Icc 0 (Params.T L1), -(level L1 1).S 1 ≤ t - Params.T L1 := by
    intro t ht
    have e : (level L1 1).S 1 = log (exp (log L1 ^ 2)) ^ 2 * L1 ^ 12 := by
      simp only [Level.S, Level.h, level, Params.Q, hLe]
      rw [div_div_eq_mul_div, div_one]
    rw [e, hTe]
    have := hTL.logQ
    have h12 : (0 : ℝ) ≤ L1 ^ 12 := by positivity
    nlinarith [ht.1]
  have hw : ∀ t ∈ Icc 0 (Params.T L1), (W.c ≤ A t 0 1 ∧ A t 0 1 ≤ W.C) ∧
      |A t 0 0| ≤ W.C * (exp (1 / L1 ^ 12 * (t - Params.T L1)) / L1 ^ 22) + (L1 ^ 100)⁻¹ ∧
      (W.c * (exp (1 / L1 ^ 12 * (t - Params.T L1)) / L1 ^ 22) - (L1 ^ 100)⁻¹ ≤ A t 1 0 ∧
        A t 1 0 ≤ W.C * (exp (1 / L1 ^ 12 * (t - Params.T L1)) / L1 ^ 22) + (L1 ^ 100)⁻¹) := by
    intro t ht
    have := hA.wave t ht (hS t ht)
    simp only [Level.r, Level.h, level, hLe] at this
    exact this
  have hr : ∀ t : ℝ, 0 ≤ exp (1 / L1 ^ 12 * (t - Params.T L1)) / L1 ^ 22 := fun t => by positivity
  have hAe : ∀ t ∈ Icc 0 (Params.T L1), ∀ i j, |A t i j| ≤ W.Ba := fun t ht i j =>
    hA.entry_le (Params.one_le_L L1 1 h1) (ParamsAux.one_le_Q L1 1) zero_le_one ht
      (sub_nonpos.mpr ht.2) i j
  -- the trivial old flow
  have hF := IsLinearFlow.zero (Params.T L1)
  have htr : ∀ t ∈ Icc 0 (Params.T L1), ((fun _ : ℝ => (0 : Mat2)) t).trace = 0 :=
    fun t _ => by simp
  have htr' : ∀ t ∈ Icc 0 (Params.T L1), (A t + E t).trace = 0 := fun t ht => by
    rw [Matrix.trace_add, hA.trace t ht, hE.trace t ht, add_zero]
  have hχ0 : ∀ t, Frame.chi (fun _ : ℝ => (0 : Mat2)) (fun _ => 1) t = 0 := fun t => by
    rw [Frame.chi_one]; rfl
  have hω0 : ∀ t, Frame.om (fun _ : ℝ => (0 : Mat2)) (fun _ => 1) t = 0 := fun t => by
    rw [Frame.om_one]; rfl
  have h11 : ∀ t, rel11 (fun _ : ℝ => (0 : Mat2)) (fun t => A t + E t) (fun _ => 1) t =
      A t 0 0 + E t 0 0 := fun t => by
    unfold rel11; rw [Frame.chi_one, Frame.chi_one]; simp
  have h12 : ∀ t, rel12 (fun _ : ℝ => (0 : Mat2)) (fun t => A t + E t) (fun _ => 1) t =
      A t 0 1 + E t 0 1 := fun t => by
    unfold rel12; rw [Frame.m12_one, Frame.om_one]; simp
  have h21 : ∀ t, rel21 (fun _ : ℝ => (0 : Mat2)) (fun t => A t + E t) (fun _ => 1) t =
      A t 1 0 + E t 1 0 := fun t => by
    unfold rel21; rw [Frame.om_one, Frame.om_one]; simp
  have hMH : MainHyp W.c1 W.C1 W.lam0 W.lam1 1 L1 1 (Params.T L1) 0
      (Frame.v1 (fun _ => 1) F') (Frame.v2 (fun _ => 1) F')
      (rel11 (fun _ : ℝ => (0 : Mat2)) (fun t => A t + E t) (fun _ => 1))
      (rel12 (fun _ : ℝ => (0 : Mat2)) (fun t => A t + E t) (fun _ => 1))
      (rel21 (fun _ : ℝ => (0 : Mat2)) (fun t => A t + E t) (fun _ => 1))
      (Frame.chi (fun _ : ℝ => (0 : Mat2)) (fun _ => 1))
      (Frame.om (fun _ : ℝ => (0 : Mat2)) (fun _ => 1)) (fun _ => 1)
      (fun t => t - Params.T L1) := by
    refine
      { c1_pos := W.c1_pos, c1_le := W.c1_le_C1, one_le_C1 := W.one_le_C1,
        lam0_pos := W.lam0_pos, lam_ge := min_le_right _ _, lam_le := le_max_right _ _,
        H_pos := one_pos, te_nonneg := le_rfl, dur_ge := ?_, dur_le := ?_,
        ν_ge := fun _ _ => by norm_num, ν_le := fun _ _ => le_rfl,
        ds := fun t _ => ((hasDerivAt_id' t).sub_const _).hasDerivWithinAt, sT := sub_self _,
        d1 := hF.rel_d1 hF' htr htr', d2 := hF.rel_d2 hF' htr htr',
        ne := hF.rel_ne hF' htr htr', early := ?_, a12_ge := ?_, a12_le := ?_,
        a11_abs := ?_, a22_abs := ?_, a21_ge := ?_, a21_le := ?_, χ_nonneg := ?_, χ_le := ?_,
        ω_abs := ?_ }
    · rw [hTe]
      have : (0 : ℝ) ≤ L1 ^ 12 := by positivity
      linarith
    · rw [hTe]
      have := pow_le_pow_right₀ h1 (show 12 ≤ 14 by norm_num)
      linarith
    · intro t ht
      have h0 : t = 0 := le_antisymm ht.2 ht.1
      rw [h0, hF.v1_zero hF', hF.v2_zero hF']
      refine ⟨by norm_num, ?_⟩
      rw [abs_zero]; positivity
    · intro t ht
      show W.c / 2 * 1 ≤ _
      rw [h12]
      have a := (hw t ht).1.1
      have b := abs_le.mp (hEe t ht 0 1)
      linarith
    · intro t ht
      show _ ≤ (W.C + 1) * 1
      rw [h12]
      have a := (hw t ht).1.2
      have b := abs_le.mp (hEe t ht 0 1)
      linarith
    · intro t ht
      show _ ≤ 1 * ((W.C + 1) * (exp (1 / L1 ^ 12 * (t - Params.T L1)) / L1 ^ 22) + 1 / L1 ^ 60)
      rw [h11]
      have a := (hw t ht).2.1
      have b := hEe t ht 0 0
      have c := abs_add_le (A t 0 0) (E t 0 0)
      have d := hr t
      linarith
    · intro t ht
      show |2 * Frame.chi (fun _ : ℝ => (0 : Mat2)) (fun _ => 1) t + _| ≤
        1 * ((W.C + 1) * (exp (1 / L1 ^ 12 * (t - Params.T L1)) / L1 ^ 22) + 1 / L1 ^ 60)
      rw [hχ0, h11, mul_zero, zero_add]
      have a := (hw t ht).2.1
      have b := hEe t ht 0 0
      have c := abs_add_le (A t 0 0) (E t 0 0)
      have d := hr t
      linarith
    · intro t ht
      show 1 * (W.c / 2 * (exp (1 / L1 ^ 12 * (t - Params.T L1)) / L1 ^ 22) - 1 / L1 ^ 60) ≤ _
      rw [h21]
      have a := (hw t ht).2.2.1
      have b := abs_le.mp (hEe t ht 1 0)
      have d := mul_nonneg hc.le (hr t)
      linarith
    · intro t ht
      show _ ≤ 1 * ((W.C + 1) * (exp (1 / L1 ^ 12 * (t - Params.T L1)) / L1 ^ 22) + 1 / L1 ^ 60)
      rw [h21]
      have a := (hw t ht).2.2.2
      have b := abs_le.mp (hEe t ht 1 0)
      have d := hr t
      linarith
    · intro t _
      exact (hχ0 t).ge
    · intro t _
      rw [hχ0]; positivity
    · intro t _
      rw [hω0, abs_zero]; positivity
  have hMC := main hML hMH
  have hbound : ∀ t ∈ Icc 0 (Params.T L1), frob (A t + E t) ≤ W.KC * Params.H L1 1 := by
    intro t ht
    rw [hHe, mul_one]
    have := frob_le_of_entries (A := A t + E t) (B := W.Ba + 1) (fun i j => by
      rw [Matrix.add_apply]
      have a := abs_add_le (A t i j) (E t i j)
      have b := hAe t ht i j
      have c := hEe t ht i j
      linarith)
    linarith
  have ha : 0 ≤ Params.T L1 - τ * Params.L L1 1 ^ 12 / Params.H L1 1 := by
    rw [hLe, hHe, div_one, hTe]; nlinarith [pow_pos hLpos 12]
  have hsub : Icc (Params.T L1 - τ * Params.L L1 1 ^ 12 / Params.H L1 1) (Params.T L1) ⊆
      Icc 0 (Params.T L1) := Icc_subset_Icc ha le_rfl
  have hhat : MatLipB A (W.C / L1 ^ 22) W.Ba
      (Icc (Params.T L1 - τ * Params.L L1 1 ^ 12 / Params.H L1 1) (Params.T L1)) := by
    intro i j
    refine ⟨fun t ht => hAe t (hsub ht) i j, fun t₁ h₁ t₂ h₂ => ?_⟩
    have hs : ∀ t ∈ Icc (Params.T L1 - τ * Params.L L1 1 ^ 12 / Params.H L1 1) (Params.T L1),
        -2 * τ * (level L1 1).L ^ 12 ≤ t - Params.T L1 := by
      intro t ht
      have h3 := ht.1
      show -2 * τ * Params.L L1 1 ^ 12 ≤ _
      rw [hLe]; rw [hLe, hHe, div_one] at h3
      nlinarith [pow_pos hLpos 12]
    have h4 := hA.lip t₁ (hsub h₁) t₂ (hsub h₂) (hs t₁ h₁) (hs t₂ h₂)
    have h5 := abs_entry_le_frob (A t₁ - A t₂) i j
    rw [Matrix.sub_apply] at h5
    have e : (t₁ - Params.T L1) - (t₂ - Params.T L1) = t₁ - t₂ := by ring
    simp only [level, hLe] at h4
    rw [e] at h4
    exact h5.trans h4
  have hKe : 2 * (W.C / L1 ^ 22) ≤ W.KC * Params.H L1 1 ^ 2 / Params.L L1 1 ^ 22 := by
    rw [hLe, hHe, one_pow, mul_one, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hKe2 : 8 * (W.C / L1 ^ 22) +
      16 * W.Ba * (Com W.c1 W.C1 * Params.H L1 1 / Params.L L1 1 ^ 22) ≤
      W.KC * Params.H L1 1 ^ 2 / Params.L L1 1 ^ 22 := by
    simp only [hLe, hHe, one_pow, mul_one]
    have e : 8 * (W.C / L1 ^ 22) + 16 * W.Ba * (Com W.c1 W.C1 / L1 ^ 22) =
        (8 * W.C + 16 * W.Ba * Com W.c1 W.C1) / L1 ^ 22 := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_pos hBa W.Com_pos, W.Com_pos])
      (by positivity)
  have hmc' : MainConcl W.c1 W.C1 W.lam0 W.lam1 (Params.L L1 1) (Params.H L1 1) (Params.T L1)
      (Frame.v1 (fun _ => 1) F') (Frame.v2 (fun _ => 1) F')
      (rel11 (fun _ : ℝ => (0 : Mat2)) (fun t => A t + E t) (fun _ => 1))
      (rel12 (fun _ : ℝ => (0 : Mat2)) (fun t => A t + E t) (fun _ => 1))
      (rel21 (fun _ : ℝ => (0 : Mat2)) (fun t => A t + E t) (fun _ => 1))
      (Frame.chi (fun _ : ℝ => (0 : Mat2)) (fun _ => 1))
      (Frame.om (fun _ : ℝ => (0 : Mat2)) (fun _ => 1)) := by
    rw [hLe, hHe]; exact hMC
  exact conclude W (j := 1) (M := fun _ => 0) (F := fun _ => 1) (Lr := 1) h1 hτ hτ4 hF htr hF'
    htr' (continuousOn_matAdd hA.cont hE.cont) hbound (by rw [hLe]; exact hEb) hmc'
    (fun t _ => rel_e1 _ _ _ t) (fun t _ => rel_e2 _ _ _ t) (fun t _ => rel_e3 _ _ _ t)
    (fun t _ => rel_e4 _ _ _ t)
    (fun u t _ _ _ => by rw [Frame.g_one, Frame.g_one]; norm_num)
    (by rw [hLe]; linarith [hTL.ratio]) (Frame.g_one _).ge
    (by
      rw [Frame.g_one, one_mul]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [W.CGrow_pos])
        (by rw [hLe]; linarith)))
    ha hhat hKe hKe2 (fun t _ => (Frame.g_one t).symm)

/-! ### The strips `j ≥ 2` -/

set_option maxHeartbeats 3200000 in
/-- The step `j ≥ 2` of Lemma 3.1, for arbitrary numbers `lv` with the relations used. -/
theorem step_core (W : WaveConsts) {τ ρ lamf : ℝ} {lv : Level} {M F A E F' : ℝ → Mat2}
    {b0 : ℝ → ℝ} (hτ : 0 < τ) (hτ4 : τ ≤ 1 / 4) (hlam1 : W.c ≤ lamf) (hlam2 : lamf ≤ W.C)
    (hML : MainLarge W.c1 W.C1 W.lam0 W.lam1 lv.L)
    (hPL : PreLarge W.c W.C W.beta0 W.Kc W.KC τ 7 lv.L lv.l lv.Q ρ)
    (hQbig : 2 * (W.KC + 1 + 12 * W.Ba * W.KC) * lv.L ^ 26 ≤ lv.Q) (hKCQ : W.KC ≤ lv.Q)
    (hQ4 : 4 ≤ lv.Q) (hL12 : lv.L ^ 12 ≤ lv.Q) (hlL : lv.l ≤ lv.L)
    (hHeq : lv.H = lv.Q * lv.Hp) (hHp : 1 ≤ lv.Hp) (hHle : lv.H ≤ lv.Q ^ 3) (hT1 : 1 ≤ lv.T)
    (hTle : lv.T ≤ lv.L ^ 12) (hlast : τ * lv.l ^ 12 / lv.Hp ≤ lv.T)
    (hO : OldHyp W.K τ lv M F b0)
    (hMlip : MatLipOn M (W.KC * lv.Hp ^ 2 / lv.l ^ 22 + lv.Hp ^ 2 * lv.l ^ 4)
      (lv.T - τ * lv.l ^ 12 / lv.Hp) lv.T)
    (hA : WaveHyp W τ 7 lv lamf (lv.s F) A) (hE : ErrHyp τ ρ lv E)
    (hF' : IsLinearFlow (fun t => newMatrix lv M F A t + E t) lv.T F') :
    (∀ t ∈ Icc 0 lv.T, (newMatrix lv M F A t + E t).trace = 0) ∧
    ContinuousOn (fun t => newMatrix lv M F A t + E t) (Icc 0 lv.T) ∧
    (∀ t ∈ Icc 0 lv.T, frob (newMatrix lv M F A t + E t) ≤ W.KC * lv.H) ∧
    MainConcl W.c1 W.C1 W.lam0 W.lam1 lv.L lv.H lv.T (Frame.v1 F F') (Frame.v2 F F')
      (fun t => lv.nu F t * A t 0 0 + Frame.chi E F t)
      (fun t => Frame.bStar M F t + lv.nu F t * A t 0 1 + Frame.m12 E F t)
      (fun t => lv.nu F t * A t 1 0 + Frame.om E F t) (Frame.chi M F) (Frame.om M F) ∧
    0 ≤ lv.T - τ * lv.L ^ 12 / lv.H ∧
    ∃ Ke Be, MatLipB (newMatrix lv M F A) Ke Be (Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T) ∧
      2 * Ke ≤ W.KC * lv.H ^ 2 / lv.L ^ 22 ∧
      8 * Ke + 16 * Be * (Com W.c1 W.C1 * lv.H / lv.L ^ 22) ≤ W.KC * lv.H ^ 2 / lv.L ^ 22 := by
  have htr := hO.trace
  have hF := hO.flow
  have hT0 : (0 : ℝ) ≤ lv.T := by linarith
  have hTm : lv.T ∈ Icc 0 lv.T := ⟨hT0, le_rfl⟩
  have hpos : ∀ t ∈ Icc 0 lv.T, 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := fun t ht => hF.pos htr ht
  have hgpos : ∀ t ∈ Icc 0 lv.T, 0 < Frame.g F t := fun t ht => hF.g_pos htr ht
  have hRpos : 0 < lv.R F := hgpos _ hTm
  have hL1 := hPL.one_le
  have hLpos : 0 < lv.L := by linarith
  have hl1 := hPL.one_le_l
  have hlpos : 0 < lv.l := by linarith
  have hQpos : 0 < lv.Q := by linarith
  have hQ1 : 1 ≤ lv.Q := by linarith
  have hHppos : 0 < lv.Hp := by linarith
  have hHpos : 0 < lv.H := by rw [hHeq]; positivity
  have hH1 : 1 ≤ lv.H := by rw [hHeq]; nlinarith
  have hc := W.c_pos
  have hC := W.C_pos
  have hBa := W.Ba_pos
  have hKcKC : W.Kc ≤ W.KC := W.K.c_le_C
  have hKC0 : 0 < W.KC := lt_of_lt_of_le W.Kc_pos hKcKC
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := W.KC_facts
  have hMb : ∀ t ∈ Icc 0 lv.T, frob (M t) ≤ W.KC * lv.Hp := hO.bound
  have hEb : ∀ t ∈ Icc 0 lv.T, frob (E t) ≤ ρ := hE.bound
  have hρ1 := hPL.ρ_le_one
  -- the new matrix is trace free and continuous
  have htrN : ∀ t ∈ Icc 0 lv.T, (newMatrix lv M F A t + E t).trace = 0 := by
    intro t ht
    rw [newMatrix, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Frame.trace_conj _ (hpos t ht), hA.trace t ht, hE.trace t ht, htr t ht]
    simp
  have hgc : ContinuousOn (Frame.g F) (Icc 0 lv.T) :=
    continuousOn_of_hasDerivWithinAt (fun t ht => hF.g_hasDeriv htr ht)
  have hνc : ContinuousOn (lv.nu F) (Icc 0 lv.T) := by
    have : ContinuousOn (fun t => lv.H * Frame.g F t / lv.R F) (Icc 0 lv.T) :=
      (continuousOn_const.mul hgc).div_const _
    exact this
  have he0c : ContinuousOn (fun t => Frame.e F t 0) (Icc 0 lv.T) :=
    continuousOn_of_hasDerivWithinAt (fun t ht => hF.e0_hasDeriv htr ht)
  have he1c : ContinuousOn (fun t => Frame.e F t 1) (Icc 0 lv.T) :=
    continuousOn_of_hasDerivWithinAt (fun t ht => hF.e1_hasDeriv htr ht)
  have hOc : ContinuousOn (Frame.O F) (Icc 0 lv.T) := by
    refine continuousOn_of_entries fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact he0c.congr fun t _ => by simp [Frame.O]
    · exact he1c.neg.congr fun t _ => by simp [Frame.O]
    · exact he1c.congr fun t _ => by simp [Frame.O]
    · exact he0c.congr fun t _ => by simp [Frame.O]
  have hcont : ContinuousOn (fun t => newMatrix lv M F A t + E t) (Icc 0 lv.T) := by
    have h1 : ContinuousOn
        (fun t => lv.nu F t • (Frame.O F t * A t * (Frame.O F t).transpose)) (Icc 0 lv.T) :=
      continuousOn_matSmul hνc
        (continuousOn_matMul (continuousOn_matMul hOc hA.cont) (continuousOn_matTranspose hOc))
    exact continuousOn_matAdd (continuousOn_matAdd hO.cont h1) hE.cont
  -- the scalar hypotheses
  have hPH : PreHyp W.c W.C W.beta0 W.Kc W.KC τ lamf 7 lv.L lv.l lv.Q lv.H lv.Hp lv.T (lv.R F) ρ
      (Frame.g F) (Frame.chi M F) (Frame.om M F) (Frame.bStar M F) (lv.nu F) (lv.s F)
      (fun t => A t 0 0) (fun t => A t 0 1) (fun t => A t 1 0)
      (Frame.chi E F) (Frame.m12 E F) (Frame.om E F) (Frame.v1 F F') (Frame.v2 F F') := by
    refine
      { Wc_pos := W.c_pos, Wc_le := W.c_le_C, β0_pos := W.beta0_pos, Kc_pos := W.Kc_pos,
        Kc_le := hKcKC, τ_pos := hτ, τ_le := hτ4, lam_ge := hlam1, lam_le := hlam2,
        H_eq := hHeq, one_le_Hp := hHp, H_le := hHle, one_le_T := hT1, T_le := hTle,
        last_le := hlast, g_pos := hgpos, dg := fun t ht => hF.g_hasDeriv htr ht, gT := rfl,
        ratio := hO.ratio,
        ω_abs := fun t ht => (Frame.abs_om_le M (hpos t ht)).trans (hMb t ht),
        bst_abs := ?_, χ_last := hO.chi_bd, bst_last := hO.b_bd, ν_def := fun t => rfl,
        ds := hasDerivWithinAt_neg_integral hνc, sT := ?_, early := ?_,
        wave := fun t ht hs => hA.wave t ht hs,
        err := fun t ht => ⟨(Frame.abs_chi_le E (hpos t ht)).trans (hEb t ht),
          (Frame.abs_m12_le E (hpos t ht)).trans (hEb t ht),
          (Frame.abs_om_le E (hpos t ht)).trans (hEb t ht)⟩,
        d1 := ?_, d2 := ?_, v10 := hF.v1_zero hF', v20 := hF.v2_zero hF',
        ne := hF.rel_ne hF' htr htrN }
    · intro t ht
      have a := Frame.abs_bStar_le M (hpos t ht)
      have b := hMb t ht
      linarith
    · simp [Level.s]
    · intro t ht hs
      have h1 := hA.early t ht hs
      obtain ⟨b, hb⟩ : ∃ b, b = frob (A t - !![0, W.beta0; 0, 0]) := ⟨_, rfl⟩
      rw [← hb] at h1
      have h00 := abs_entry_le_frob (A t - !![0, W.beta0; 0, 0]) 0 0
      have h01 := abs_entry_le_frob (A t - !![0, W.beta0; 0, 0]) 0 1
      have h10 := abs_entry_le_frob (A t - !![0, W.beta0; 0, 0]) 1 0
      rw [← hb] at h00 h01 h10
      simp at h00 h01 h10
      exact ⟨h00.trans h1, h01.trans h1, h10.trans h1⟩
    · intro t ht
      refine (hF.v1_hasDeriv hF' htr htrN ht).congr_deriv ?_
      rw [chi_newMatrix lv M F A E (hpos t ht), m12_newMatrix lv M F A E (hpos t ht),
        Frame.bStar_eq]
      ring
    · intro t ht
      refine (hF.v2_hasDeriv hF' htr htrN ht).congr_deriv ?_
      rw [chi_newMatrix lv M F A E (hpos t ht), om_newMatrix lv M F A E (hpos t ht)]
      ring
  obtain ⟨te, hMH, hgR, hs0, -⟩ := pre hPL hPH
  have hMC := main hML hMH
  -- bounds for `ν` and `A`
  have hν0 : ∀ t ∈ Icc 0 lv.T, 0 ≤ lv.nu F t := fun t ht => by
    show 0 ≤ lv.H * Frame.g F t / lv.R F
    have := hgpos t ht
    positivity
  have hνH : ∀ t ∈ Icc 0 lv.T, lv.nu F t ≤ lv.H := fun t ht => by
    show lv.H * Frame.g F t / lv.R F ≤ lv.H
    rw [div_le_iff₀ hRpos]
    exact mul_le_mul_of_nonneg_left (hgR t ht) hHpos.le
  have hνabs : ∀ t ∈ Icc 0 lv.T, |lv.nu F t| ≤ lv.H := fun t ht => by
    rw [abs_of_nonneg (hν0 t ht)]; exact hνH t ht
  have hAe : ∀ t ∈ Icc 0 lv.T, ∀ i j, |A t i j| ≤ W.Ba := fun t ht i j =>
    hA.entry_le hL1 hQ1 (hc.le.trans hlam1) ht (hs0 t ht) i j
  -- the size of the new matrix
  have hbound : ∀ t ∈ Icc 0 lv.T, frob (newMatrix lv M F A t + E t) ≤ W.KC * lv.H := by
    intro t ht
    have hent : ∀ i j, |(newMatrix lv M F A t + E t) i j| ≤
        W.KC * lv.Hp + lv.H * (4 * W.Ba) + 1 := by
      intro i j
      have e : (newMatrix lv M F A t + E t) i j = M t i j +
          lv.nu F t * (Frame.O F t * A t * (Frame.O F t).transpose) i j + E t i j := by
        simp only [newMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [e]
      have a1 := (abs_entry_le_frob (M t) i j).trans (hMb t ht)
      have a2 := Frame.conj_entry_le (hpos t ht) (hAe t ht) i j
      have a3 := (abs_entry_le_frob (E t) i j).trans (hEb t ht)
      have a4 : |lv.nu F t * (Frame.O F t * A t * (Frame.O F t).transpose) i j| ≤
          lv.H * (4 * W.Ba) := by
        rw [abs_mul]
        exact mul_le_mul (hνabs t ht) a2 (abs_nonneg _) hHpos.le
      have a5 := abs_add_le
        (M t i j + lv.nu F t * (Frame.O F t * A t * (Frame.O F t).transpose) i j) (E t i j)
      have a6 := abs_add_le (M t i j)
        (lv.nu F t * (Frame.O F t * A t * (Frame.O F t).transpose) i j)
      linarith
    have h1 := frob_le_of_entries hent
    have a1 : 4 * lv.Hp ≤ lv.H := by rw [hHeq]; nlinarith
    have a2 := mul_le_mul_of_nonneg_left a1 hKC0.le
    have a3 := mul_le_mul_of_nonneg_right k5 hHpos.le
    have a4 : (8 * W.Ba + 2) * 1 ≤ (8 * W.Ba + 2) * lv.H :=
      mul_le_mul_of_nonneg_left hH1 (by linarith)
    linarith
  -- the last interval
  have hle : τ * lv.L ^ 12 / lv.H ≤ τ * lv.l ^ 12 / lv.Hp := by
    rw [div_le_div_iff₀ hHpos hHppos, hHeq]
    have h1 : lv.L ^ 12 ≤ lv.l ^ 12 * lv.Q :=
      hL12.trans (le_mul_of_one_le_left hQpos.le (one_le_pow₀ hl1))
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hτ.le hHppos.le)
    linarith
  have ha' : 0 ≤ lv.T - τ * lv.l ^ 12 / lv.Hp := by linarith
  have ha : 0 ≤ lv.T - τ * lv.L ^ 12 / lv.H := by linarith
  have hsub0 : Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T ⊆ Icc 0 lv.T := Icc_subset_Icc ha le_rfl
  have hsub1 : Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T ⊆
      Icc (lv.T - τ * lv.l ^ 12 / lv.Hp) lv.T := Icc_subset_Icc (by linarith) le_rfl
  have hsub2 : Icc (lv.T - τ * lv.l ^ 12 / lv.Hp) lv.T ⊆ Icc 0 lv.T :=
    Icc_subset_Icc ha' le_rfl
  -- Lipschitz bounds
  have hMB : MatLipB M (W.KC * lv.Hp ^ 2 / lv.l ^ 22 + lv.Hp ^ 2 * lv.l ^ 4) (W.KC * lv.Hp)
      (Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T) :=
    (hMlip.matLipB (fun t ht => hMb t (hsub2 ht))).subset hsub1
  have hOB : MatLipB (Frame.O F) (W.KC * lv.Hp) 1 (Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T) :=
    hF.O_matLipB htr ha
      (fun t ht => (Frame.abs_om_le M (hpos t (hsub0 ht))).trans (hMb t (hsub0 ht)))
  have hds : ∀ t ∈ Icc 0 lv.T, HasDerivWithinAt (lv.s F) (lv.nu F t) (Icc 0 lv.T) t := hPH.ds
  have hsLip : ∀ t₁ ∈ Icc 0 lv.T, ∀ t₂ ∈ Icc 0 lv.T,
      |lv.s F t₁ - lv.s F t₂| ≤ lv.H * |t₁ - t₂| := abs_sub_le_of_deriv_bound hds hνabs
  have hsT : lv.s F lv.T = 0 := hPH.sT
  have hslow : ∀ t ∈ Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T, -2 * τ * lv.L ^ 12 ≤ lv.s F t := by
    intro t ht
    have h1 := hsLip t (hsub0 ht) lv.T hTm
    rw [hsT, sub_zero, abs_of_nonpos (by linarith [ht.2] : t - lv.T ≤ 0)] at h1
    have h2 := (abs_le.mp h1).1
    have h3 : lv.H * (lv.T - t) ≤ lv.H * (τ * lv.L ^ 12 / lv.H) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) hHpos.le
    have h4 : lv.H * (τ * lv.L ^ 12 / lv.H) = τ * lv.L ^ 12 := by field_simp
    have h5 : 0 ≤ τ * lv.L ^ 12 := by positivity
    linarith
  have hAB : MatLipB A (W.C * lv.H / lv.L ^ 22) W.Ba
      (Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T) := by
    intro i j
    refine ⟨fun t ht => hAe t (hsub0 ht) i j, fun t₁ h₁ t₂ h₂ => ?_⟩
    have h4 := hA.lip t₁ (hsub0 h₁) t₂ (hsub0 h₂) (hslow t₁ h₁) (hslow t₂ h₂)
    have h5 := abs_entry_le_frob (A t₁ - A t₂) i j
    rw [Matrix.sub_apply] at h5
    have h6 := hsLip t₁ (hsub0 h₁) t₂ (hsub0 h₂)
    have h7 : W.C / lv.L ^ 22 * |lv.s F t₁ - lv.s F t₂| ≤
        W.C / lv.L ^ 22 * (lv.H * |t₁ - t₂|) := mul_le_mul_of_nonneg_left h6 (by positivity)
    have e : W.C / lv.L ^ 22 * (lv.H * |t₁ - t₂|) = W.C * lv.H / lv.L ^ 22 * |t₁ - t₂| := by
      ring
    linarith
  have hνB : LipB (lv.nu F) (W.KC * lv.Hp * lv.H) lv.H
      (Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T) := by
    refine LipB.of_deriv (f' := fun t => lv.H * (Frame.chi M F t * Frame.g F t) / lv.R F)
      (fun t ht => ?_) (fun t ht => hνabs t (hsub0 ht)) (fun t ht => ?_)
    · exact (((hF.g_hasDeriv htr (hsub0 ht)).const_mul lv.H).div_const (lv.R F)).mono hsub0
    · have e : lv.H * (Frame.chi M F t * Frame.g F t) / lv.R F =
          Frame.chi M F t * lv.nu F t := by
        show _ = Frame.chi M F t * (lv.H * Frame.g F t / lv.R F)
        ring
      rw [e, abs_mul]
      have h1 := (Frame.abs_chi_le M (hpos t (hsub0 ht))).trans (hMb t (hsub0 ht))
      exact mul_le_mul h1 (hνabs t (hsub0 ht)) (abs_nonneg _) (by positivity)
  have hCB := IsLinearFlow.conj_matLipB hOB hAB
  have hSB := MatLipB.smul hνB hCB
  have hNB : MatLipB (newMatrix lv M F A) _ _ (Icc (lv.T - τ * lv.L ^ 12 / lv.H) lv.T) :=
    hMB.add hSB
  have harith := lip_arith hKC0.le hBa.le W.Com_pos.le hC.le hL1 hl1 hlL hHp hHeq hQbig hKCQ hQ1
    k7
  exact ⟨htrN, hcont, hbound, hMC, ha, _, _, hNB, harith.2, harith.1⟩

/-! ### The induction over the strips closes -/

theorem frob_add_le (A B : Mat2) : frob (A + B) ≤ frob A + frob B := by
  have hA := frob_nonneg A
  have hB := frob_nonneg B
  have hA2 := frob_sq A
  have hB2 := frob_sq B
  have hcs : A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 ≤
      frob A * frob B := by
    have h1 : (A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1) ^ 2 ≤
        (frob A * frob B) ^ 2 := by
      rw [mul_pow, hA2, hB2]
      nlinarith [sq_nonneg (A 0 0 * B 0 1 - A 0 1 * B 0 0),
        sq_nonneg (A 0 0 * B 1 0 - A 1 0 * B 0 0), sq_nonneg (A 0 0 * B 1 1 - A 1 1 * B 0 0),
        sq_nonneg (A 0 1 * B 1 0 - A 1 0 * B 0 1), sq_nonneg (A 0 1 * B 1 1 - A 1 1 * B 0 1),
        sq_nonneg (A 1 0 * B 1 1 - A 1 1 * B 1 0)]
    exact (abs_le_of_sq_le_sq' h1 (mul_nonneg hA hB)).2
  have h2 : frob (A + B) ^ 2 ≤ (frob A + frob B) ^ 2 := by
    rw [frob_sq]
    simp only [Matrix.add_apply]
    nlinarith
  exact (abs_le_of_sq_le_sq' h2 (add_nonneg hA hB)).2

theorem MatLipOn.add {X Y : ℝ → Mat2} {K₁ K₂ a b : ℝ} (h₁ : MatLipOn X K₁ a b)
    (h₂ : MatLipOn Y K₂ a b) : MatLipOn (fun t => X t + Y t) (K₁ + K₂) a b := by
  intro t₁ ht₁ t₂ ht₂
  show frob ((X t₁ + Y t₁) - (X t₂ + Y t₂)) ≤ _
  have e : (X t₁ + Y t₁) - (X t₂ + Y t₂) = (X t₁ - X t₂) + (Y t₁ - Y t₂) := by abel
  rw [e, add_mul]
  exact (frob_add_le _ _).trans (add_le_add (h₁ t₁ ht₁ t₂ ht₂) (h₂ t₁ ht₁ t₂ ht₂))

/-- The conclusion of Lemma 3.1 for strip `j`, together with the bound (e:matrixerr) for the
derivative of the error `𝓡_j`, gives the bound for the derivative of `M_j = M̂_j + 𝓡_j` which
Lemma 3.1 assumes for strip `j + 1` (see the comment before `stretch`). Together with
`StretchConclusion.next` this closes the induction over the strips. -/
theorem StretchConclusion.matLipOn_next {K : OldConsts} {τ ρ L1 : ℝ} {j : ℕ}
    {Mhat E Fnew : ℝ → Mat2} {gOld : ℝ → ℝ}
    (h : StretchConclusion K τ L1 j Mhat (fun t => Mhat t + E t) Fnew gOld)
    (hE : ErrHyp τ ρ (level L1 j) E) :
    MatLipOn (fun t => Mhat t + E t)
      (K.C * (level L1 (j + 1)).Hp ^ 2 / (level L1 (j + 1)).l ^ 22 +
        (level L1 (j + 1)).Hp ^ 2 * (level L1 (j + 1)).l ^ 4)
      ((level L1 (j + 1)).T - τ * (level L1 (j + 1)).l ^ 12 / (level L1 (j + 1)).Hp)
      (level L1 (j + 1)).T :=
  h.hat_lip.add hE.lip

/-
**Change with respect to the draft of this statement.**

In the case `j ≥ 2` there is one hypothesis more than in the draft (and than in the list
(e:old)–(e:nominal) of the paper):

    MatLipOn M (K.C * H_{j-1}² / L_{j-1}²² + H_{j-1}² * L_{j-1}⁴) (T - τ L_{j-1}¹² / H_{j-1}) T,

that is, `|Ṁ_{j-1}| ≤ C H_{j-1}² / L_{j-1}^{22} + H_{j-1}² L_{j-1}⁴` on the last interval
`I_{j-1}` of the preceding strip.

Reason. The conclusions `|d M̂_j / dt| ≤ C H_j² / L_j^{22}` (`hat_lip`) and
`|ḃ_0| ≤ C H_j² / L_j^{22}` (`b0_lip` in `next`) are about `M̂_j = M_{j-1} + ν_j O_j A_j O_jᵗ`,
so they need a bound for the derivative of `M_{j-1}` on `I_j ⊂ I_{j-1}`. The hypotheses
`OldHyp` contain no such bound (only one for the derivative of the scalar `b_0`), and without
one the conclusions cannot hold in general: adding to `M_{j-1}` a small, fast, trace free
oscillation preserves `OldHyp` (whenever its inequalities hold with some room) but destroys
both conclusions. The paper uses this bound tacitly: it is the conclusion
`|d M̂_{j-1} / dt| ≤ C H_{j-1}² / L_{j-1}^{22}` of the preceding step together with
`|𝓡̇_{j-1}| ≤ H_{j-1}² L_{j-1}⁴` from (e:matrixerr).

The induction over the strips still closes: `StretchConclusion.next` gives `OldHyp` for
strip `j + 1` and `StretchConclusion.matLipOn_next` (above) gives the new hypothesis for
strip `j + 1` from `hat_lip` and `ErrHyp.lip` of strip `j`. For the first strip nothing is
assumed. No definition was changed.

The constants produced by the proof are `τ₀ = 1/4`, `n₀ = 7` and `K = W.K`
(`K.c = W.Kc`, `K.C = W.KC`, defined above).
-/

/-- **Lemma 3.1** (`l:stretch`). Given the constants of the wave, for `τ` small there are
constants for (e:old)–(e:nominal) which are reproduced at every step, for `L₁` large.

* First strip: `M̂₁ = A₁` satisfies (e:matrixwave) with `s = t - T`, `λ_f = 1`.
* Strip `j ≥ 2`: `M̂_j = M_{j-1} + ν_j O_j A_j O_jᵗ`, where `M_{j-1}` satisfies
  (e:old)–(e:nominal) and the bound for its derivative on `I_{j-1}` explained in the comment
  above.

In both cases `M_j = M̂_j + 𝓡_j` with an error as in (e:matrixerr). -/
theorem stretch (W : WaveConsts) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∃ (K : OldConsts) (n₀ : ℕ) (L₀ : ℝ), ∀ L1 : ℝ, L₀ ≤ L1 →
      -- the first strip
      (∀ A E F' : ℝ → Mat2,
        WaveHyp W τ n₀ (level L1 1) 1 (fun t => t - Params.T L1) A →
        ErrHyp τ (Params.rho L1 1) (level L1 1) E →
        IsLinearFlow (fun t => A t + E t) (Params.T L1) F' →
        StretchConclusion K τ L1 1 A (fun t => A t + E t) F' (fun _ => 1)) ∧
      -- the strips `j ≥ 2`
      (∀ j : ℕ, 2 ≤ j → ∀ (lamf : ℝ) (M F : ℝ → Mat2) (b0 : ℝ → ℝ) (A E F' : ℝ → Mat2),
        W.c ≤ lamf → lamf ≤ W.C →
        OldHyp K τ (level L1 j) M F b0 →
        MatLipOn M (K.C * (level L1 j).Hp ^ 2 / (level L1 j).l ^ 22 +
            (level L1 j).Hp ^ 2 * (level L1 j).l ^ 4)
          ((level L1 j).T - τ * (level L1 j).l ^ 12 / (level L1 j).Hp) (level L1 j).T →
        WaveHyp W τ n₀ (level L1 j) lamf ((level L1 j).s F) A →
        ErrHyp τ (Params.rho L1 j) (level L1 j) E →
        IsLinearFlow (fun t => newMatrix (level L1 j) M F A t + E t) (Params.T L1) F' →
        StretchConclusion K τ L1 j (newMatrix (level L1 j) M F A)
          (fun t => newMatrix (level L1 j) M F A t + E t) F' (Frame.g F)) := by
  refine ⟨1 / 4, by norm_num, fun τ hτ hτ4 => ?_⟩
  obtain ⟨Λ1, hΛ1⟩ := mainLarge_of_le W.c1_pos W.c1_le_C1 W.one_le_C1 W.lam0_pos W.lam0_le_lam1
  obtain ⟨Λ2, hΛ2⟩ := preLarge_of_le (τ := τ) W.c_pos W.c_le_C W.beta0_pos W.Kc_pos
    (W.K.c_le_C : W.Kc ≤ W.KC) hτ
  obtain ⟨Λ3, hΛ3⟩ := topLarge_of_le W
  refine ⟨W.K, 7, max (exp 12) (max Λ1 (max Λ2 Λ3)), fun L1 hL1 => ?_⟩
  have h12 : exp 12 ≤ L1 := (le_max_left _ _).trans hL1
  have hL1' : max Λ1 (max Λ2 Λ3) ≤ L1 := (le_max_right _ _).trans hL1
  have hΛ1' : Λ1 ≤ L1 := (le_max_left _ _).trans hL1'
  have hL1'' : max Λ2 Λ3 ≤ L1 := (le_max_right _ _).trans hL1'
  have hΛ2' : Λ2 ≤ L1 := (le_max_left _ _).trans hL1''
  have hΛ3' : Λ3 ≤ L1 := (le_max_right _ _).trans hL1''
  have h1 : 1 ≤ L1 := (one_le_exp (by norm_num)).trans h12
  constructor
  · intro A E F' hA hE hF'
    exact stretch_base W hτ hτ4 (hΛ1 L1 hΛ1') (hΛ3 L1 hΛ3') hA hE hF'
  · intro j hj lamf M F b0 A E F' hlam1 hlam2 hO hMlip hA hE hF'
    have hj1 : 1 ≤ j := by omega
    have hLj : L1 ≤ Params.L L1 j := Params.L1_le_L L1 j h1 hj1
    have hLjpos : 0 < Params.L L1 j := ParamsAux.L_pos L1 j h1
    have hl : Params.L L1 (j - 1) = Params.L L1 j ^ (4 / 5 : ℝ) := ParamsAux.L_pred L1 j h1 hj1
    have hHeq : Params.H L1 j = Params.Q L1 j * Params.H L1 (j - 1) := by
      have := Params.H_succ L1 (j - 1) (by omega)
      rwa [Nat.sub_add_cancel hj1] at this
    have hTL := hΛ3 (Params.L L1 j) (hΛ3'.trans hLj)
    have hPL : PreLarge W.c W.C W.beta0 W.Kc W.KC τ 7 (Params.L L1 j) (Params.L L1 (j - 1))
        (Params.Q L1 j) (Params.rho L1 j) := by
      rw [hl]
      exact hΛ2 (Params.L L1 j) (hΛ2'.trans hLj)
    have hlL : Params.L L1 (j - 1) ≤ Params.L L1 j := by
      rw [hl]
      have := hTL.two_l
      have := Real.rpow_nonneg hLjpos.le (4 / 5 : ℝ)
      linarith
    have hlpos : 0 < Params.L L1 (j - 1) := ParamsAux.L_pos L1 (j - 1) h1
    obtain ⟨htrN, hcont, hbound, hMC, ha, Ke, Be, hhat, hKe, hKe2⟩ :=
      step_core W (lv := level L1 j) hτ hτ4 hlam1 hlam2 (hΛ1 _ (hΛ1'.trans hLj)) hPL hTL.Qbig
        hTL.KCQ hTL.Q4 hTL.L12 hlL hHeq (ParamsAux.one_le_H L1 (j - 1))
        (ParamsAux.H_le_Q_cube' L1 j h1 hj1) (ParamsAux.one_le_T L1 h1) (ParamsAux.T_le L1 j h1 hj1)
        (ParamsAux.last_le L1 j h12 hj hτ.le (by linarith)) hO hMlip hA hE hF'
    have htr := hO.trace
    have hF := hO.flow
    have hpos : ∀ t ∈ Icc 0 (Params.T L1), 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 :=
      fun t ht => hF.pos htr ht
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := W.KC_facts
    have hKC0 : 0 < W.KC := by linarith
    have hRl : exp (W.Kc * Params.L L1 (j - 1)) ≤ Frame.g F (Params.T L1) := hO.R_lower
    have hRu : Frame.g F (Params.T L1) ≤ exp (W.KC * Params.L L1 (j - 1)) := hO.R_upper
    refine conclude W (j := j) (M := M) (F := F) (Lr := Params.L L1 j) h1 hτ hτ4 hF htr hF' htrN
      hcont hbound hE.bound hMC ?_ ?_ ?_ ?_ hO.ratio hTL.ratio ?_ ?_ ha hhat hKe hKe2
      (fun t _ => rfl)
    · intro t ht
      rw [chi_newMatrix (level L1 j) M F A E (hpos t ht)]
      ring
    · intro t ht
      rw [Frame.bStar_eq (fun t => newMatrix (level L1 j) M F A t + E t),
        m12_newMatrix (level L1 j) M F A E (hpos t ht),
        om_newMatrix (level L1 j) M F A E (hpos t ht), Frame.bStar_eq M]
      ring
    · intro t ht
      rw [om_newMatrix (level L1 j) M F A E (hpos t ht)]
      ring
    · intro t ht
      rw [m12_newMatrix (level L1 j) M F A E (hpos t ht), Frame.bStar_eq M]
      ring
    · exact (one_le_exp (mul_nonneg W.Kc_pos.le hlpos.le)).trans hRl
    · have h2l : 2 * Params.L L1 (j - 1) ≤ Params.L L1 j := by rw [hl]; exact hTL.two_l
      have a1 := mul_le_mul_of_nonneg_left h2l hKC0.le
      have a2 := mul_le_mul_of_nonneg_right k3 hLjpos.le
      calc Frame.g F (Params.T L1) * exp (CGrow W.c1 W.C1 W.lam0 * Params.L L1 j)
          ≤ exp (W.KC * Params.L L1 (j - 1)) * exp (CGrow W.c1 W.C1 W.lam0 * Params.L L1 j) :=
            mul_le_mul_of_nonneg_right hRu (exp_pos _).le
        _ = exp (W.KC * Params.L L1 (j - 1) + CGrow W.c1 W.C1 W.lam0 * Params.L L1 j) := by
            rw [exp_add]
        _ ≤ exp (W.KC * Params.L L1 j) := exp_le_exp.mpr (by linarith)

end SQG
