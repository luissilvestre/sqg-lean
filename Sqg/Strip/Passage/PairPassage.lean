/-
Per-mode Hilbert-space pair ODE (`e' = κ 𝒦 f + g_e`, `f' = -κ 𝒟 e + g_f`) on
`L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi` across all passage regimes of `sqg.tex` §§9.1–9.6:
1. Smooth `C¹` operator paths `opDPath`, `opKPath`, `opH0Path`, `pairOpPath`, Schur-eigenvalue
   differentiation & `(e:transverse)` lower bound `-Δ_s ≥ c_tr η` on `|Δ| ≤ δ₀`.
2. Two-sided direct (`L²`), stable (`⟪e, 𝒟 e⟫ + ⟪f, 𝒦 f⟫`), and modified-crossing-energy
   (`modifiedEnergy`) bounds.
3. Adiabatic unstable interval `[s_m, s_p]` via ambient shooting (`v = v_inh + c • v_hom`,
   `w = v - (u_+/u_hom) • v_hom`), exact `(e:mixed)` forward/backward weighted bounds, and
   `(e:aligncone)` sharp alignment on `[s_mid, s_e]`.
4. Terminal subcritical (`σ_f < h`) frozen-semigroup Duhamel bound on `[s_b, s_e]`.
5. Unified per-mode pair passage solver `pair_passage_solver` covering all `k ∈ (0, 3/2]`.
-/
import Sqg.Strip.Passage.ModeOperators
import Sqg.Strip.Passage.Crossing
import Sqg.Strip.Passage.AdiabaticODE
import Sqg.Strip.Passage.SpectralDeriv
import Sqg.Strip.Passage.WeightAlign
import Sqg.Strip.Passage.ModeODE

open Real Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace SQG.PassageAux

/-! ### Part 1: `C¹` linear extension, smooth mode paths, and `(e:transverse)` differentiation -/

/-- `C¹(ℝ)` linear extension of a `C¹` function on `Icc a b` (for `a ≤ b`), allowing two-sided
`HasDerivAt` at all points of `Icc a b` including endpoints. -/
def extC1 (a b : ℝ) (f f' : ℝ → ℝ) (s : ℝ) : ℝ :=
  if s < a then f a + f' a * (s - a)
  else if b < s then f b + f' b * (s - b)
  else f s

lemma extC1_eq_on {a b : ℝ} (f f' : ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc a b) :
    extC1 a b f f' s = f s := by
  unfold extC1
  rw [ite_eq_right_iff.2 (fun h => absurd hs.1 (not_le.2 h)),
    ite_eq_right_iff.2 (fun h => absurd hs.2 (not_le.2 h))]

lemma hasDerivAt_extC1 {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivAt (extC1 a b f f') (f' s) s := by
  have hright : HasDerivWithinAt (extC1 a b f f') (f' s) (Ici s) s := by
    by_cases hsb : s = b
    · rw [hsb]
      have hlin : HasDerivWithinAt (fun t => f b + f' b * (t - b)) (f' b) (Ici b) b := by
        have h1 : HasDerivAt (fun t => f b + f' b * (t - b)) (f' b) b := by
          simpa using ((hasDerivAt_id b).sub_const b |>.const_mul (f' b)).const_add (f b)
        exact h1.hasDerivWithinAt
      refine hlin.congr (fun t ht => ?_) (by rw [extC1_eq_on f f' ⟨hab.le, le_rfl⟩]; ring)
      by_cases htb : t = b
      · rw [htb, extC1_eq_on f f' ⟨hab.le, le_rfl⟩]; ring
      · have hgt : b < t := lt_of_le_of_ne ht (Ne.symm htb)
        unfold extC1
        rw [ite_eq_right_iff.2 (fun h => by linarith), ite_eq_left_iff.2 (fun h => absurd hgt h)]
    · have hlt : s < b := lt_of_le_of_ne hs.2 hsb
      have hd : HasDerivWithinAt f (f' s) (Ici s) s :=
        (hderiv s hs).mono_of_mem_nhdsWithin (by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Iio b, isOpen_Iio.mem_nhds hlt, fun t ⟨htb, hts⟩ => ⟨hs.1.trans hts, htb.le⟩⟩)
      refine hd.congr_of_eventuallyEq ?_ (extC1_eq_on f f' hs)
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t htb hts
      exact extC1_eq_on f f' ⟨hs.1.trans hts, htb.le⟩
  have hleft : HasDerivWithinAt (extC1 a b f f') (f' s) (Iic s) s := by
    by_cases hsa : s = a
    · rw [hsa]
      have hlin : HasDerivWithinAt (fun t => f a + f' a * (t - a)) (f' a) (Iic a) a := by
        have h1 : HasDerivAt (fun t => f a + f' a * (t - a)) (f' a) a := by
          simpa using ((hasDerivAt_id a).sub_const a |>.const_mul (f' a)).const_add (f a)
        exact h1.hasDerivWithinAt
      refine hlin.congr (fun t ht => ?_) (by rw [extC1_eq_on f f' ⟨le_rfl, hab.le⟩]; ring)
      by_cases hta : t = a
      · rw [hta, extC1_eq_on f f' ⟨le_rfl, hab.le⟩]; ring
      · have hlt : t < a := lt_of_le_of_ne ht hta
        unfold extC1; rw [ite_eq_left_iff.2 (fun h => absurd hlt h)]
    · have hgt : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
      have hd : HasDerivWithinAt f (f' s) (Iic s) s :=
        (hderiv s hs).mono_of_mem_nhdsWithin (by
          rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
          exact ⟨Ioi a, isOpen_Ioi.mem_nhds hgt, fun t ⟨hta, hts⟩ => ⟨hta.le, hts.trans hs.2⟩⟩)
      refine hd.congr_of_eventuallyEq ?_ (extC1_eq_on f f' hs)
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t hta hts
      exact extC1_eq_on f f' ⟨hta.le, hts.trans hs.2⟩
  have hunion : HasDerivWithinAt (extC1 a b f f') (f' s) (Iic s ∪ Ici s) s :=
    hleft.union hright
  have hu : (Iic s ∪ Ici s : Set ℝ) = univ := by ext t; simp
  rw [hu, hasDerivWithinAt_univ] at hunion
  exact hunion

/-- Smooth mode-coefficient data on a compact interval `Icc s_a s_b` (`s_a < s_b`):
`κ > 0, B > 0, η > 0, dB ≥ 0`, `κ' = -η κ`, `B' = -dB`, with `cr η B ≤ dB ≤ Cr η B`. -/
structure SmoothMode (s_a s_b cr Cr : ℝ) where
  hab : s_a < s_b
  hcr : 0 < cr
  hcrCr : cr ≤ Cr
  κ : ℝ → ℝ
  B : ℝ → ℝ
  η : ℝ → ℝ
  dB : ℝ → ℝ
  κ_pos : ∀ s ∈ Icc s_a s_b, 0 < κ s
  B_pos : ∀ s ∈ Icc s_a s_b, 0 < B s
  η_pos : ∀ s ∈ Icc s_a s_b, 0 < η s
  η_cont : ContinuousOn η (Icc s_a s_b)
  dB_cont : ContinuousOn dB (Icc s_a s_b)
  κ_deriv : ∀ s ∈ Icc s_a s_b, HasDerivWithinAt κ (-(η s * κ s)) (Icc s_a s_b) s
  B_deriv : ∀ s ∈ Icc s_a s_b, HasDerivWithinAt B (-(dB s)) (Icc s_a s_b) s
  dB_lo : ∀ s ∈ Icc s_a s_b, cr * η s * B s ≤ dB s
  dB_hi : ∀ s ∈ Icc s_a s_b, dB s ≤ Cr * η s * B s

namespace SmoothMode

variable {s_a s_b cr Cr : ℝ} (M : SmoothMode s_a s_b cr Cr)

lemma κ_cont : ContinuousOn M.κ (Icc s_a s_b) :=
  fun s hs => (M.κ_deriv s hs).continuousWithinAt

lemma B_cont : ContinuousOn M.B (Icc s_a s_b) :=
  fun s hs => (M.B_deriv s hs).continuousWithinAt

lemma B_nn {s : ℝ} (hs : s ∈ Icc s_a s_b) : 0 ≤ M.B s := (M.B_pos s hs).le

lemma dB_nn {s : ℝ} (hs : s ∈ Icc s_a s_b) : 0 ≤ M.dB s :=
  le_trans (mul_nonneg (mul_nonneg M.hcr.le (M.η_pos s hs).le) (M.B_pos s hs).le) (M.dB_lo s hs)

/-- `C¹(ℝ)` extension of `κ` outside `Icc s_a s_b`. -/
def κExt : ℝ → ℝ := extC1 s_a s_b M.κ (fun s => -(M.η s * M.κ s))

/-- `C¹(ℝ)` extension of `B` outside `Icc s_a s_b`. -/
def BExt : ℝ → ℝ := extC1 s_a s_b M.B (fun s => -(M.dB s))

lemma κExt_eq {s : ℝ} (hs : s ∈ Icc s_a s_b) : M.κExt s = M.κ s :=
  extC1_eq_on _ _ hs

lemma BExt_eq {s : ℝ} (hs : s ∈ Icc s_a s_b) : M.BExt s = M.B s :=
  extC1_eq_on _ _ hs

lemma hasDerivAt_κExt {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    HasDerivAt M.κExt (-(M.η s * M.κ s)) s :=
  hasDerivAt_extC1 M.hab M.κ_deriv hs

lemma hasDerivAt_BExt {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    HasDerivAt M.BExt (-(M.dB s)) s :=
  hasDerivAt_extC1 M.hab M.B_deriv hs

lemma κExt_pos_eventually {s : ℝ} (hs : s ∈ Icc s_a s_b) : ∀ᶠ t in 𝓝 s, 0 < M.κExt t := by
  have hc := (M.hasDerivAt_κExt hs).continuousAt
  have hpos : 0 < M.κExt s := by rw [M.κExt_eq hs]; exact M.κ_pos s hs
  exact hc.eventually (lt_mem_nhds hpos)

lemma BExt_pos_eventually {s : ℝ} (hs : s ∈ Icc s_a s_b) : ∀ᶠ t in 𝓝 s, 0 < M.BExt t := by
  have hc := (M.hasDerivAt_BExt hs).continuousAt
  have hpos : 0 < M.BExt s := by rw [M.BExt_eq hs]; exact M.B_pos s hs
  exact hc.eventually (lt_mem_nhds hpos)

lemma κ_antitone : AntitoneOn M.κ (Icc s_a s_b) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hd : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt M.κ (-(M.η s * M.κ s)) (Icc t₁ t₂) s :=
    fun s hs => (M.κ_deriv s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩).mono (Icc_subset_Icc ht₁.1 ht₂.2)
  have hcont : ContinuousOn M.κ (Icc t₁ t₂) := M.κ_cont.mono (Icc_subset_Icc ht₁.1 ht₂.2)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂) hcont
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    (fun s hs => by
      have hsI : s ∈ Icc s_a s_b := ⟨ht₁.1.trans (interior_subset hs).1, (interior_subset hs).2.trans ht₂.2⟩
      exact neg_nonpos.2 (mul_nonneg (M.η_pos s hsI).le (M.κ_pos s hsI).le))
    (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle

lemma B_antitone : AntitoneOn M.B (Icc s_a s_b) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hd : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt M.B (-(M.dB s)) (Icc t₁ t₂) s :=
    fun s hs => (M.B_deriv s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩).mono (Icc_subset_Icc ht₁.1 ht₂.2)
  have hcont : ContinuousOn M.B (Icc t₁ t₂) := M.B_cont.mono (Icc_subset_Icc ht₁.1 ht₂.2)
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂) hcont
    (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
    (fun s hs => by
      have hsI : s ∈ Icc s_a s_b := ⟨ht₁.1.trans (interior_subset hs).1, (interior_subset hs).2.trans ht₂.2⟩
      exact neg_nonpos.2 (M.dB_nn hsI))
    (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle

/-- Restrict a `SmoothMode` to any subinterval `Icc t₁ t₂ ⊆ Icc s_a s_b` (`t₁ < t₂`). -/
def restrict {t₁ t₂ : ℝ} (ht : t₁ < t₂) (h1 : s_a ≤ t₁) (h2 : t₂ ≤ s_b) : SmoothMode t₁ t₂ cr Cr where
  hab := ht
  hcr := M.hcr
  hcrCr := M.hcrCr
  κ := M.κ
  B := M.B
  η := M.η
  dB := M.dB
  κ_pos := fun s hs => M.κ_pos s ⟨h1.trans hs.1, hs.2.trans h2⟩
  B_pos := fun s hs => M.B_pos s ⟨h1.trans hs.1, hs.2.trans h2⟩
  η_pos := fun s hs => M.η_pos s ⟨h1.trans hs.1, hs.2.trans h2⟩
  η_cont := M.η_cont.mono (Icc_subset_Icc h1 h2)
  dB_cont := M.dB_cont.mono (Icc_subset_Icc h1 h2)
  κ_deriv := fun s hs => (M.κ_deriv s ⟨h1.trans hs.1, hs.2.trans h2⟩).mono (Icc_subset_Icc h1 h2)
  B_deriv := fun s hs => (M.B_deriv s ⟨h1.trans hs.1, hs.2.trans h2⟩).mono (Icc_subset_Icc h1 h2)
  dB_lo := fun s hs => M.dB_lo s ⟨h1.trans hs.1, hs.2.trans h2⟩
  dB_hi := fun s hs => M.dB_hi s ⟨h1.trans hs.1, hs.2.trans h2⟩

end SmoothMode

/-- Smooth operator paths `opDExt`, `opKExt`, `opH0Ext` along `M.κExt, M.BExt` (matching
`opDCLM`, `opKCLM`, `(1 + B)⁻¹ • opDCLM` on `Icc s_a s_b`, with two-sided `HasDerivAt` at every
point of `Icc s_a s_b`). -/
def opDExt {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) (s : ℝ) : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  if h : 0 < M.κExt s ∧ 0 ≤ M.BExt s then opDCLM hS h.1 h.2 else 0

def opKExt {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) (s : ℝ) : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  if h : 0 < M.κExt s ∧ 0 ≤ M.BExt s then opKCLM hS h.1 h.2 else 0

def opH0Ext {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) (s : ℝ) : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  (1 + M.BExt s)⁻¹ • opDExt hS M s

/-- Derivative operators `B_e(s) = -D'(s) = dB(s) • opMultY + η(s) • opGevDerivK(κ s)` and
`B_o(s) = -K'(s) = dB(s) • opMultY + η(s) • opGodDerivK(κ s)`. -/
def opBe {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) (s : ℝ) : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  M.dB s • opMultY hS + M.η s • opGevDerivK hS (M.κ s)

def opBo {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) (s : ℝ) : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  M.dB s • opMultY hS + M.η s • opGodDerivK hS (M.κ s)

lemma opDExt_eq {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    opDExt hS M s = opDCLM hS (M.κ_pos s hs) (M.B_nn hs) := by
  unfold opDExt
  have hκ : M.κExt s = M.κ s := M.κExt_eq hs
  have hB : M.BExt s = M.B s := M.BExt_eq hs
  have h1 : 0 < M.κExt s := hκ ▸ M.κ_pos s hs
  have h2 : 0 ≤ M.BExt s := hB ▸ M.B_nn hs
  simp only [h1, h2, and_self, ↓reduceDIte]
  congr 1

lemma opKExt_eq {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    opKExt hS M s = opKCLM hS (M.κ_pos s hs) (M.B_nn hs) := by
  unfold opKExt
  have hκ : M.κExt s = M.κ s := M.κExt_eq hs
  have hB : M.BExt s = M.B s := M.BExt_eq hs
  have h1 : 0 < M.κExt s := hκ ▸ M.κ_pos s hs
  have h2 : 0 ≤ M.BExt s := hB ▸ M.B_nn hs
  simp only [h1, h2, and_self, ↓reduceDIte]
  congr 1

lemma opDExt_symm_eventually {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    ∀ᶠ t in 𝓝 s, ∀ x y : L2Eplus S.P.lo S.P.hi, ⟪x, opDExt hS M t y⟫ = ⟪opDExt hS M t x, y⟫ := by
  filter_upwards [M.κExt_pos_eventually hs, M.BExt_pos_eventually hs] with t hκt hBt x y
  unfold opDExt
  simp only [hκt, hBt.le, and_self, ↓reduceDIte]
  exact (opDCLM_isSymmetric hS hκt hBt.le x y).symm

lemma opKExt_symm_eventually {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    ∀ᶠ t in 𝓝 s, ∀ x y : L2Eplus S.P.lo S.P.hi, ⟪x, opKExt hS M t y⟫ = ⟪opKExt hS M t x, y⟫ := by
  filter_upwards [M.κExt_pos_eventually hs, M.BExt_pos_eventually hs] with t hκt hBt x y
  unfold opKExt
  simp only [hκt, hBt.le, and_self, ↓reduceDIte]
  exact (opKCLM_isSymmetric hS hκt hBt.le x y).symm

lemma hasDerivAt_opDExt {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    HasDerivAt (opDExt hS M) (-(opBe hS M s)) s := by
  have hκ0 : 0 < M.κExt s := by rw [M.κExt_eq hs]; exact M.κ_pos s hs
  have hB0 : 0 ≤ M.BExt s := by rw [M.BExt_eq hs]; exact M.B_nn hs
  have hd := hasDerivAt_opDCLM_path hS (M.κExt_pos_eventually hs)
    (M.BExt_pos_eventually hs |>.mono fun _ h => h.le)
    (M.hasDerivAt_κExt hs) (M.hasDerivAt_BExt hs) hκ0 hB0
  have heq : (-(M.dB s) • opMultY hS + (-(M.η s * M.κ s) / M.κExt s) • opGevDerivK hS (M.κExt s)) =
      -(opBe hS M s) := by
    rw [M.κExt_eq hs]
    have hdiv : -(M.η s * M.κ s) / M.κ s = -M.η s := by
      have hne := (M.κ_pos s hs).ne'; field_simp [hne]
    rw [hdiv]; unfold opBe; rw [neg_add, neg_smul, neg_smul]
  rw [heq] at hd
  exact hd

lemma hasDerivAt_opKExt {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    HasDerivAt (opKExt hS M) (-(opBo hS M s)) s := by
  have hκ0 : 0 < M.κExt s := by rw [M.κExt_eq hs]; exact M.κ_pos s hs
  have hB0 : 0 ≤ M.BExt s := by rw [M.BExt_eq hs]; exact M.B_nn hs
  have hd := hasDerivAt_opKCLM_path hS (M.κExt_pos_eventually hs)
    (M.BExt_pos_eventually hs |>.mono fun _ h => h.le)
    (M.hasDerivAt_κExt hs) (M.hasDerivAt_BExt hs) hκ0 hB0
  have heq : (-(M.dB s) • opMultY hS + (-(M.η s * M.κ s) / M.κExt s) • opGodDerivK hS (M.κExt s)) =
      -(opBo hS M s) := by
    rw [M.κExt_eq hs]
    have hdiv : -(M.η s * M.κ s) / M.κ s = -M.η s := by
      have hne := (M.κ_pos s hs).ne'; field_simp [hne]
    rw [hdiv]; unfold opBo; rw [neg_add, neg_smul, neg_smul]
  rw [heq] at hd
  exact hd

lemma hasDerivAt_opH0Ext {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    HasDerivAt (opH0Ext hS M)
      ((M.dB s / (1 + M.B s)) • opH0Ext hS M s - (1 + M.B s)⁻¹ • opBe hS M s) s := by
  have h1B : 0 < 1 + M.B s := by linarith [M.B_pos s hs]
  have h1B_ext : 1 + M.BExt s = 1 + M.B s := by rw [M.BExt_eq hs]
  have hinv : HasDerivAt (fun t => (1 + M.BExt t)⁻¹) (M.dB s / (1 + M.B s) ^ 2) s := by
    have h1 := ((M.hasDerivAt_BExt hs).const_add 1).inv (by rw [h1B_ext]; exact h1B.ne')
    convert h1 using 1
    rw [h1B_ext]; ring
  have hd := hinv.smul (hasDerivAt_opDExt hS M hs)
  have heq : (1 + M.BExt s)⁻¹ • (-(opBe hS M s)) + (M.dB s / (1 + M.B s) ^ 2) • opDExt hS M s =
      (M.dB s / (1 + M.B s)) • opH0Ext hS M s - (1 + M.B s)⁻¹ • opBe hS M s := by
    unfold opH0Ext
    rw [h1B_ext, smul_neg, add_comm, sub_eq_add_neg, smul_smul]
    congr 2; field_simp [h1B.ne']
  rw [heq] at hd
  exact hd

lemma continuousOn_opDExt {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) : ContinuousOn (opDExt hS M) (Icc s_a s_b) :=
  fun _ hs => (hasDerivAt_opDExt hS M hs).continuousAt.continuousWithinAt

lemma continuousOn_opKExt {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) : ContinuousOn (opKExt hS M) (Icc s_a s_b) :=
  fun _ hs => (hasDerivAt_opKExt hS M hs).continuousAt.continuousWithinAt

/-- Lower bound `S.Delta κ B * (1 + B) * ‖e‖² ≤ ⟪e, opDCLM e⟫` for ALL `e : L2Eplus`. -/
lemma delta_mul_le_inner_opDCLM {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (e : L2Eplus S.P.lo S.P.hi) :
    S.Delta κ B * (1 + B) * ‖e‖ ^ 2 ≤ ⟪e, opDCLM hS hκ hB e⟫ := by
  by_cases he : e = 0
  · subst he; simp
  have hne : 0 < ‖e‖ := norm_pos_iff.2 he
  have h1B : 0 < 1 + B := by linarith
  set v : L2Eplus S.P.lo S.P.hi := ‖e‖⁻¹ • e
  have hv_norm : ‖v‖ = 1 := by
    dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hne), inv_mul_cancel₀ hne.ne']
  have hv_ip : S.ip (v : ℝ → ℝ) (v : ℝ → ℝ) = 1 := by
    rw [← L2Eplus_inner_eq_ip hS, real_inner_self_eq_norm_sq, hv_norm, one_pow]
  have hmem : S.ip (v : ℝ → ℝ) (S.opD κ B (v : ℝ → ℝ)) / (1 + B) ∈
      {a | ∃ w, S.L2 w ∧ S.ip w w = 1 ∧ a = S.ip w (S.opD κ B w) / (1 + B)} :=
    ⟨(v : ℝ → ℝ), L2Eplus_is_L2 v, hv_ip, rfl⟩
  have hbdd : BddBelow {a | ∃ w, S.L2 w ∧ S.ip w w = 1 ∧ a = S.ip w (S.opD κ B w) / (1 + B)} := by
    refine ⟨-(C + S.mstar κ B), ?_⟩
    rintro a ⟨w, hwL, hw1, rfl⟩
    have hblk := (hS.blocks κ B hκ hB).A_bound w w hwL hwL
    rw [hw1, sqrt_one, mul_one, mul_one] at hblk
    have hu_le : S.ip w S.u ^ 2 ≤ 1 := by
      have hcs : |⟪(memLp_μEplus_iff.2 hwL).toLp w, uVec hS⟫| ≤ ‖(memLp_μEplus_iff.2 hwL).toLp w‖ * ‖uVec hS‖ :=
        abs_real_inner_le_norm _ _
      rw [uVec_norm, mul_one] at hcs
      have hwn : ‖(memLp_μEplus_iff.2 hwL).toLp w‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [one_pow, ← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
        have hcongr : S.ip ((memLp_μEplus_iff.2 hwL).toLp w : ℝ → ℝ)
            ((memLp_μEplus_iff.2 hwL).toLp w : ℝ → ℝ) = S.ip w w := by
          unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [ae_μEplus_iff.1 (MemLp.coeFn_toLp (memLp_μEplus_iff.2 hwL))] with y hy; rw [hy]
        rw [hcongr, hw1]
      rw [hwn] at hcs
      have hip_eq : ⟪(memLp_μEplus_iff.2 hwL).toLp w, uVec hS⟫ = S.ip w S.u := by
        rw [real_inner_comm, uVec_inner_eq]
        unfold Shear.ip; congr 1
        rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_
        filter_upwards [ae_μEplus_iff.1 (MemLp.coeFn_toLp (memLp_μEplus_iff.2 hwL))] with y hy; rw [hy]; ring
      rw [hip_eq] at hcs
      have := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [sq_abs, one_pow] at this
    have hms_nn : 0 ≤ S.mstar κ B := by
      unfold Shear.mstar; have := shear_normSqφ_pos hS; have := le_max_right (log (1 / κ)) 0; positivity
    have hsym_u : S.ip S.u w = S.ip w S.u := by
      unfold Shear.ip; congr 1; exact intervalIntegral.integral_congr fun _ _ => mul_comm _ _
    rw [hsym_u, mul_assoc, ← sq] at hblk
    have hlo := (abs_le.1 hblk).1
    nlinarith
  have hle_v : S.Delta κ B ≤ ⟪v, opDCLM hS hκ hB v⟫ / (1 + B) := by
    rw [opDCLM_inner]; exact csInf_le hbdd hmem
  have hv_inner : ⟪v, opDCLM hS hκ hB v⟫ = ‖e‖⁻¹ ^ 2 * ⟪e, opDCLM hS hκ hB e⟫ := by
    dsimp [v]; rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
  rw [hv_inner, le_div_iff₀ h1B] at hle_v
  have hmul := mul_le_mul_of_nonneg_right hle_v (sq_nonneg ‖e‖)
  have hcancel : ‖e‖⁻¹ ^ 2 * ⟪e, opDCLM hS hκ hB e⟫ * ‖e‖ ^ 2 = ⟪e, opDCLM hS hκ hB e⟫ := by
    field_simp [hne.ne']
  linarith

/-- Whenever `S.Delta κ B < c / 2`, `schurVal (uVec hS) ((1 + B)⁻¹ • opDCLM - Δ • id) = 0` and
the normalized Schur mode `e₀` is a unit eigenvector of `(1 + B)⁻¹ • opDCLM` with eigenvalue
`S.Delta κ B` and gap `c` on `e₀^⊥`! -/
lemma opD0_schur_eigen {S : Shear} {c C : ℝ} (hS : GoodShear S c C)
    {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B) (hΔ : S.Delta κ B < c / 2) :
    let H₀ : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi := (1 + B)⁻¹ • opDCLM hS hκ hB
    let e : L2Eplus S.P.lo S.P.hi :=
      SchurSpectral.schurMode (uVec hS) (H₀ - S.Delta κ B • ContinuousLinearMap.id ℝ _)
    let e₀ : L2Eplus S.P.lo S.P.hi := ‖e‖⁻¹ • e
    SchurSpectral.schurVal (uVec hS) (H₀ - S.Delta κ B • ContinuousLinearMap.id ℝ _) = 0 ∧
    ‖e₀‖ = 1 ∧ H₀ e₀ = S.Delta κ B • e₀ ∧
    ∀ v : L2Eplus S.P.lo S.P.hi, ⟪e₀, v⟫ = 0 → c * ‖v‖ ^ 2 ≤ ⟪v, H₀ v⟫ := by
  intro H₀ e e₀
  have h1B : 0 < 1 + B := by linarith
  have hc := hS.c_pos
  have hH₀_sym : ∀ x y : L2Eplus S.P.lo S.P.hi, ⟪x, H₀ y⟫ = ⟪H₀ x, y⟫ := fun x y => by
    change ⟪x, (1 + B)⁻¹ • opDCLM hS hκ hB y⟫ = ⟪(1 + B)⁻¹ • opDCLM hS hκ hB x, y⟫
    have hsym : ⟪x, opDCLM hS hκ hB y⟫ = ⟪opDCLM hS hκ hB x, y⟫ := (opDCLM_isSymmetric hS hκ hB x y).symm
    rw [inner_smul_right, inner_smul_left, conj_trivial, hsym]
  have hH₀_coerc : ∀ x : L2Eplus S.P.lo S.P.hi, ⟪uVec hS, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, H₀ x⟫ := fun x hx => by
    have h1 := (opDCLM_blocks_hilbert hS hκ hB).2 x hx
    change c * ‖x‖ ^ 2 ≤ ⟪x, (1 + B)⁻¹ • opDCLM hS hκ hB x⟫
    rw [inner_smul_right, ← div_eq_inv_mul]; exact h1
  -- Extract unit eigenvector from `SchurSpectral.blocks_eigen_abstract`
  obtain ⟨e₀', he₀'_norm, he₀'_eig, hgap⟩ := by
    have hlow : ∀ x : L2Eplus S.P.lo S.P.hi, S.Delta κ B * ‖x‖ ^ 2 ≤ ⟪x, H₀ x⟫ := fun x => by
      have h1 := delta_mul_le_inner_opDCLM hS hκ hB x
      change S.Delta κ B * ‖x‖ ^ 2 ≤ ⟪x, (1 + B)⁻¹ • opDCLM hS hκ hB x⟫
      rw [inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ h1B]
      linarith
    have hinf : ∀ ε > 0, ∃ x : L2Eplus S.P.lo S.P.hi, ‖x‖ = 1 ∧ ⟪x, H₀ x⟫ < S.Delta κ B + ε := by
      intro ε hε
      have hne : ({a | ∃ w, S.L2 w ∧ S.ip w w = 1 ∧ a = S.ip w (S.opD κ B w) / (1 + B)} : Set ℝ).Nonempty :=
        ⟨S.ip S.u (S.opD κ B S.u) / (1 + B), S.u, shear_u_L2 hS, shear_u_ip hS, rfl⟩
      have hlt_inf : S.Delta κ B < S.Delta κ B + ε := by linarith
      obtain ⟨a, ⟨w, hwL, hw1, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hne hlt_inf
      set x : L2Eplus S.P.lo S.P.hi := (memLp_μEplus_iff.2 hwL).toLp w
      have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] w := ae_μEplus_iff.1 (MemLp.coeFn_toLp _)
      have hx_norm : ‖x‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
        rw [one_pow, ← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
        have hcongr : S.ip (x : ℝ → ℝ) (x : ℝ → ℝ) = S.ip w w := by
          unfold Shear.ip; congr 1
          rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_; filter_upwards [hx_ae] with y hy; rw [hy]
        rw [hcongr, hw1]
      have hx_H : ⟪x, H₀ x⟫ = S.ip w (S.opD κ B w) / (1 + B) := by
        change ⟪x, (1 + B)⁻¹ • opDCLM hS hκ hB x⟫ = _
        rw [inner_smul_right, ← div_eq_inv_mul, opDCLM_inner]
        congr 1; unfold Shear.ip; congr 1
        rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        have hD_ae : S.opD κ B (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opD κ B w := by
          unfold Shear.opD Shear.Gev
          filter_upwards [hx_ae] with y hy
          rw [hy]
          have hint_eq : (∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * (x : ℝ → ℝ) y')) =
              ∫ y' in S.P.lo..S.P.hi, (S.g κ (y - y') + S.g κ (y + y')) * (S.P.φ y' * w y') := by
            rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
              MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
              ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
            refine integral_congr_ae ?_; filter_upwards [hx_ae] with y' hy'; rw [hy']
          rw [hint_eq]
        refine integral_congr_ae ?_; filter_upwards [hx_ae, hD_ae] with y h1 h2; rw [h1, h2]
      exact ⟨x, hx_norm, by rwa [hx_H]⟩
    exact SchurSpectral.blocks_eigen_abstract (uVec_norm hS) hc hH₀_sym hH₀_coerc hlow hinf (by linarith)
  set M₀ : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi := H₀ - S.Delta κ B • ContinuousLinearMap.id ℝ _
  have hM₀_sym : ∀ x y, ⟪x, M₀ y⟫ = ⟪M₀ x, y⟫ := fun x y => by
    change ⟪x, H₀ y - S.Delta κ B • y⟫ = ⟪H₀ x - S.Delta κ B • x, y⟫
    rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, conj_trivial, hH₀_sym]
  have hM₀_coerc : ∀ x, ⟪uVec hS, x⟫ = 0 → (c - S.Delta κ B) * ‖x‖ ^ 2 ≤ ⟪x, M₀ x⟫ := fun x hx => by
    change (c - S.Delta κ B) * ‖x‖ ^ 2 ≤ ⟪x, H₀ x - S.Delta κ B • x⟫
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    linarith [hH₀_coerc x hx]
  have hgap_pos : 0 < c - S.Delta κ B := by linarith
  have hu_ne : ⟪uVec hS, e₀'⟫ ≠ 0 := by
    intro h0
    have h1 := hH₀_coerc e₀' h0
    rw [he₀'_eig, inner_smul_right, real_inner_self_eq_norm_sq, he₀'_norm, one_pow, mul_one, mul_one] at h1
    linarith
  have hMq0 : M₀ (⟪uVec hS, e₀'⟫⁻¹ • e₀') = 0 := by
    rw [map_smul]
    change ⟪uVec hS, e₀'⟫⁻¹ • (H₀ e₀' - S.Delta κ B • e₀') = 0
    rw [he₀'_eig, sub_self, smul_zero]
  have huq0 : ⟪uVec hS, ⟪uVec hS, e₀'⟫⁻¹ • e₀'⟫ = 1 := by
    rw [inner_smul_right, inv_mul_cancel₀ hu_ne]
  obtain ⟨he_eq, hschur0⟩ := eq_schurMode_of_ker (uVec_norm hS) hgap_pos hM₀_sym hM₀_coerc hMq0 huq0
  have he_norm : ‖e‖ = |⟪uVec hS, e₀'⟫|⁻¹ := by
    change ‖SchurSpectral.schurMode (uVec hS) M₀‖ = _
    rw [← he_eq, norm_smul, he₀'_norm, mul_one, Real.norm_eq_abs, abs_inv]
  have he_pos : 0 < ‖e‖ := by rw [he_norm]; exact inv_pos.2 (abs_pos.2 hu_ne)
  have he₀_eq_sign : e₀ = (|⟪uVec hS, e₀'⟫| * ⟪uVec hS, e₀'⟫⁻¹) • e₀' := by
    dsimp only [e₀]; change ‖e‖⁻¹ • SchurSpectral.schurMode (uVec hS) M₀ = _
    rw [← he_eq, he_norm, inv_inv, smul_smul]
  have hsgn_abs : |(|⟪uVec hS, e₀'⟫| * ⟪uVec hS, e₀'⟫⁻¹)| = 1 := by
    rw [abs_mul, abs_abs, abs_inv, mul_inv_cancel₀ (abs_pos.2 hu_ne).ne']
  refine ⟨hschur0, ?_, ?_, ?_⟩
  · rw [he₀_eq_sign, norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul, he₀'_norm]
  · rw [he₀_eq_sign, map_smul, he₀'_eig, smul_comm]
  · intro v hv
    have horth : ⟪e₀', v⟫ = 0 := by
      rw [he₀_eq_sign, inner_smul_left, conj_trivial] at hv
      have hne : |⟪uVec hS, e₀'⟫| * ⟪uVec hS, e₀'⟫⁻¹ ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hsgn_abs; norm_num at hsgn_abs
      exact (mul_eq_zero.1 hv).resolve_left hne
    exact hgap v horth

/-- Continuity of `s ↦ S.Delta (M.κExt s) (M.BExt s)` on a neighborhood of any `s ∈ Icc s_a s_b`
(via Lipschitz continuity of `opDExt` + `sInf` perturbation). -/
lemma continuousAt_deltaExt {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {s : ℝ} (hs : s ∈ Icc s_a s_b) :
    ContinuousAt (fun t => S.Delta (M.κExt t) (M.BExt t)) s := by
  have hH0_cont : ContinuousAt (opH0Ext hS M) s := (hasDerivAt_opH0Ext hS M hs).continuousAt
  rw [Metric.continuousAt_iff] at hH0_cont ⊢
  intro ε hε
  obtain ⟨δ₁, hδ₁, hH0_d⟩ := hH0_cont ε hε
  obtain ⟨δ₂, hδ₂, hpos⟩ := Metric.eventually_nhds_iff.1
    ((M.κExt_pos_eventually hs).and (M.BExt_pos_eventually hs))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  have ht1 : dist t s < δ₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have ht2 : dist t s < δ₂ := lt_of_lt_of_le ht (min_le_right _ _)
  have ⟨hκt, hBt⟩ := hpos ht2
  have hκs : 0 < M.κExt s := by rw [M.κExt_eq hs]; exact M.κ_pos s hs
  have hBs : 0 < M.BExt s := by rw [M.BExt_eq hs]; exact M.B_pos s hs
  have hnorm_lt : ‖opH0Ext hS M t - opH0Ext hS M s‖ < ε := by
    have := hH0_d ht1; rwa [dist_eq_norm] at this
  -- `|Δ(t) - Δ(s)| ≤ ‖H₀(t) - H₀(s)‖` since `Δ = inf_{‖v‖=1} ⟪v, H₀ v⟫`!
  have hstep : ∀ {κ₁ B₁ κ₂ B₂ : ℝ} (hκ₁ : 0 < κ₁) (hB₁ : 0 ≤ B₁) (hκ₂ : 0 < κ₂) (hB₂ : 0 ≤ B₂),
      S.Delta κ₁ B₁ - S.Delta κ₂ B₂ ≤
        ‖(1 + B₁)⁻¹ • opDCLM hS hκ₁ hB₁ - (1 + B₂)⁻¹ • opDCLM hS hκ₂ hB₂‖ := by
    intro κ₁ B₁ κ₂ B₂ hκ₁ hB₁ hκ₂ hB₂
    set d := ‖(1 + B₁)⁻¹ • opDCLM hS hκ₁ hB₁ - (1 + B₂)⁻¹ • opDCLM hS hκ₂ hB₂‖
    have h1B₁ : 0 < 1 + B₁ := by linarith
    have h1B₂ : 0 < 1 + B₂ := by linarith
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hne : ({a | ∃ w, S.L2 w ∧ S.ip w w = 1 ∧ a = S.ip w (S.opD κ₂ B₂ w) / (1 + B₂)} : Set ℝ).Nonempty :=
      ⟨S.ip S.u (S.opD κ₂ B₂ S.u) / (1 + B₂), S.u, shear_u_L2 hS, shear_u_ip hS, rfl⟩
    obtain ⟨a, ⟨w, hwL, hw1, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hne (show S.Delta κ₂ B₂ < S.Delta κ₂ B₂ + η by linarith)
    set x : L2Eplus S.P.lo S.P.hi := (memLp_μEplus_iff.2 hwL).toLp w
    have hx_ae : (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] w := ae_μEplus_iff.1 (MemLp.coeFn_toLp _)
    have hx_norm : ‖x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq, L2Eplus_inner_eq_ip hS]
      have hcongr : S.ip (x : ℝ → ℝ) (x : ℝ → ℝ) = S.ip w w := by
        unfold Shear.ip; congr 1
        rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
        refine integral_congr_ae ?_; filter_upwards [hx_ae] with y hy; rw [hy]
      rw [hcongr, hw1]
    have hD1 : S.Delta κ₁ B₁ ≤ ⟪x, ((1 + B₁)⁻¹ • opDCLM hS hκ₁ hB₁) x⟫ := by
      have h1 := delta_mul_le_inner_opDCLM hS hκ₁ hB₁ x
      rw [hx_norm, one_pow, mul_one] at h1
      change S.Delta κ₁ B₁ ≤ ⟪x, (1 + B₁)⁻¹ • opDCLM hS hκ₁ hB₁ x⟫
      rw [inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ h1B₁]; linarith
    have hD2 : ⟪x, ((1 + B₂)⁻¹ • opDCLM hS hκ₂ hB₂) x⟫ = S.ip w (S.opD κ₂ B₂ w) / (1 + B₂) := by
      change ⟪x, (1 + B₂)⁻¹ • opDCLM hS hκ₂ hB₂ x⟫ = _
      rw [inner_smul_right, ← div_eq_inv_mul, opDCLM_inner]
      congr 1; unfold Shear.ip; congr 1
      rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
      have hD_ae : S.opD κ₂ B₂ (x : ℝ → ℝ) =ᵐ[volume.restrict S.P.Eplus] S.opD κ₂ B₂ w := by
        unfold Shear.opD Shear.Gev
        filter_upwards [hx_ae] with y hy; rw [hy]
        have hint_eq : (∫ y' in S.P.lo..S.P.hi, (S.g κ₂ (y - y') + S.g κ₂ (y + y')) * (S.P.φ y' * (x : ℝ → ℝ) y')) =
            ∫ y' in S.P.lo..S.P.hi, (S.g κ₂ (y - y') + S.g κ₂ (y + y')) * (S.P.φ y' * w y') := by
          rw [intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le, intervalIntegral.integral_of_le hS.strip.lo_lt_hi.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← MeasureTheory.integral_Icc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
          refine integral_congr_ae ?_; filter_upwards [hx_ae] with y' hy'; rw [hy']
        rw [hint_eq]
      refine integral_congr_ae ?_; filter_upwards [hx_ae, hD_ae] with y h1 h2; rw [h1, h2]
    have hdiff : ⟪x, ((1 + B₁)⁻¹ • opDCLM hS hκ₁ hB₁) x⟫ - ⟪x, ((1 + B₂)⁻¹ • opDCLM hS hκ₂ hB₂) x⟫ ≤ d := by
      rw [← inner_sub_right]
      change ⟪x, ((1 + B₁)⁻¹ • opDCLM hS hκ₁ hB₁ - (1 + B₂)⁻¹ • opDCLM hS hκ₂ hB₂) x⟫ ≤ d
      calc ⟪x, ((1 + B₁)⁻¹ • opDCLM hS hκ₁ hB₁ - (1 + B₂)⁻¹ • opDCLM hS hκ₂ hB₂) x⟫
          ≤ ‖x‖ * ‖((1 + B₁)⁻¹ • opDCLM hS hκ₁ hB₁ - (1 + B₂)⁻¹ • opDCLM hS hκ₂ hB₂) x‖ := real_inner_le_norm _ _
        _ ≤ ‖x‖ * (d * ‖x‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = d := by rw [hx_norm]; ring
    linarith
  have hH0t : opH0Ext hS M t = (1 + M.BExt t)⁻¹ • opDCLM hS hκt hBt.le := by
    unfold opH0Ext opDExt; simp only [hκt, hBt.le, and_self, ↓reduceDIte]
  have hH0s : opH0Ext hS M s = (1 + M.BExt s)⁻¹ • opDCLM hS hκs hBs.le := by
    unfold opH0Ext opDExt; simp only [hκs, hBs.le, and_self, ↓reduceDIte]
  rw [Real.dist_eq, abs_lt]
  have h1 := hstep hκt hBt.le hκs hBs.le
  have h2 := hstep hκs hBs.le hκt hBt.le
  rw [← hH0t, ← hH0s] at h1
  rw [← hH0t, ← hH0s, norm_sub_rev] at h2
  exact ⟨by linarith, by linarith⟩

/-- Full `(e:transverse)` differentiation package on `|S.Delta (M.κ s) (M.B s)| ≤ deltaThresh S c`:
gives `HasDerivAt` for `Δ(s)` and `Π₀(s)`, exact `-Δ'(s) ≥ c_tr * M.η s`, `|Δ'(s)| ≤ C_d * M.η s`,
`‖Π₀'(s)‖ ≤ C_Π * M.η s`, and spectral gap `c` on `ker Π₀(s)`! -/
theorem crossing_proj_and_delta_deriv {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) :
    ∃ c_tr C_d C_proj : ℝ, 0 < c_tr ∧ 0 < C_d ∧ 0 < C_proj ∧
      ∀ {s_a s_b : ℝ} (M : SmoothMode s_a s_b cr Cr) {s : ℝ}, s ∈ Icc s_a s_b →
        |S.Delta (M.κ s) (M.B s)| ≤ deltaThresh S c →
        let ΔExt : ℝ → ℝ := fun t => S.Delta (M.κExt t) (M.BExt t)
        let ePath : ℝ → L2Eplus S.P.lo S.P.hi := fun t =>
          SchurSpectral.schurMode (uVec hS) (opH0Ext hS M t - ΔExt t • ContinuousLinearMap.id ℝ _)
        let e0Path : ℝ → L2Eplus S.P.lo S.P.hi := fun t => ‖ePath t‖⁻¹ • ePath t
        let Pi0Path : ℝ → (L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi) :=
          fun t => rankOneProj (e0Path t)
        (∃ Δ' : ℝ, HasDerivAt ΔExt Δ' s ∧ c_tr * M.η s ≤ -Δ' ∧ |Δ'| ≤ C_d * M.η s) ∧
        (∃ Pi0' : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi,
          HasDerivAt Pi0Path Pi0' s ∧ ‖Pi0'‖ ≤ C_proj * M.η s) ∧
        (∀ x, Pi0Path s (Pi0Path s x) = Pi0Path s x) ∧
        (∀ x y, ⟪Pi0Path s x, y⟫ = ⟪x, Pi0Path s y⟫) ∧
        (∀ x, opH0Ext hS M s (Pi0Path s x) = ΔExt s • Pi0Path s x) ∧
        (∀ v, Pi0Path s v = 0 → c * ‖v‖ ^ 2 ≤ ⟪v, opH0Ext hS M s v⟫) := by
  have hc := hS.c_pos
  have hδ₀ := deltaThresh_pos hS
  have hδ₀_le : deltaThresh S c ≤ c / 4 := min_le_left _ _
  obtain ⟨c_tr, hctr_pos, htr⟩ := transverse_deriv_lower hS hcr
  obtain ⟨M_ev, hMev_nn, hMev⟩ := opGevDerivK_opNorm_le hS
  have hhi_pos : 0 < S.P.hi := lt_trans hS.strip.lo_pos hS.strip.lo_lt_hi
  obtain ⟨K₀, c₁, C₁, c₂, C₂, hK₀, hc₁, hC₁, hc₂, hC₂, hparam⟩ := transverse_param_bounds hS
  set M_mstar : ℝ := S.P.normSqφ / (π * c₁)
  have hMmstar_nn : 0 ≤ M_mstar := by dsimp [M_mstar]; have := shear_normSqφ_pos hS; positivity
  set C_H0 : ℝ := max C 0 + M_mstar + 1
  have hCH0_pos : 0 < C_H0 := by dsimp [C_H0]; linarith [le_max_right C 0]
  set C_d : ℝ := Cr * (C_H0 + S.P.hi) + M_ev + 1
  have hCd_pos : 0 < C_d := by dsimp [C_d]; positivity
  set C_proj : ℝ := 4 * C_d / (c / 2) + 1
  refine ⟨c_tr, C_d, C_proj, hctr_pos, hCd_pos, by dsimp [C_proj]; positivity, fun {s_a s_b} M {s} hs hΔ => ?_⟩
  intro ΔExt ePath e0Path Pi0Path
  have hκs : 0 < M.κ s := M.κ_pos s hs
  have hBs : 0 ≤ M.B s := M.B_nn hs
  have h1B : 0 < 1 + M.B s := by linarith
  have hΔ_lt : ΔExt s < c / 2 := by
    dsimp only [ΔExt]; rw [M.κExt_eq hs, M.BExt_eq hs]
    have h1 := (abs_le.1 hΔ).2; linarith
  have hΔ_cont : ContinuousAt ΔExt s := continuousAt_deltaExt hS M hs
  have hH0_sym : ∀ᶠ t in 𝓝 s, ∀ x y, ⟪x, opH0Ext hS M t y⟫ = ⟪opH0Ext hS M t x, y⟫ := by
    filter_upwards [opDExt_symm_eventually hS M hs] with t ht x y
    change ⟪x, (1 + M.BExt t)⁻¹ • opDExt hS M t y⟫ = ⟪(1 + M.BExt t)⁻¹ • opDExt hS M t x, y⟫
    rw [inner_smul_right, inner_smul_left, conj_trivial, ht]
  have hH0_coerc : ∀ x, ⟪uVec hS, x⟫ = 0 → c * ‖x‖ ^ 2 ≤ ⟪x, opH0Ext hS M s x⟫ := fun x hx => by
    change c * ‖x‖ ^ 2 ≤ ⟪x, (1 + M.BExt s)⁻¹ • opDExt hS M s x⟫
    rw [M.BExt_eq hs, opDExt_eq hS M hs, inner_smul_right, ← div_eq_inv_mul]
    exact (opDCLM_blocks_hilbert hS hκs hBs).2 x hx
  have hroot : ∀ᶠ t in 𝓝 s,
      SchurSpectral.schurVal (uVec hS) (opH0Ext hS M t - ΔExt t • ContinuousLinearMap.id ℝ _) = 0 := by
    filter_upwards [M.κExt_pos_eventually hs, M.BExt_pos_eventually hs,
      hΔ_cont.eventually (gt_mem_nhds hΔ_lt)] with t hκt hBt hΔt
    have hH0t : opH0Ext hS M t = (1 + M.BExt t)⁻¹ • opDCLM hS hκt hBt.le := by
      unfold opH0Ext opDExt; simp only [hκt, hBt.le, and_self, ↓reduceDIte]
    rw [hH0t]
    exact (opD0_schur_eigen hS hκt hBt.le hΔt).1
  have hdH0 := hasDerivAt_opH0Ext hS M hs
  set H0' := (M.dB s / (1 + M.B s)) • opH0Ext hS M s - (1 + M.B s)⁻¹ • opBe hS M s
  have hcd := crossing_eigenproj_hasDerivAt (uVec_norm hS) hH0_sym hH0_coerc hdH0
    (by linarith : ΔExt s < c) hΔ_cont hroot
  -- Bound `‖H0'‖ ≤ C_d * M.η s`
  have hH0_norm : ‖opH0Ext hS M s‖ ≤ C_H0 := by
    have h1 := (opDCLM_blocks_hilbert hS hκs hBs).1
    have hpar := hparam hκs hBs hΔ
    have hm_le : S.mstar (M.κ s) (M.B s) ≤ M_mstar := by
      unfold Shear.mstar
      have hlog_le : max (log (1 / M.κ s)) 0 ≤ ellRaw (M.κ s) := by unfold ellRaw; linarith
      have h1B_lo : c₁ * ellRaw (M.κ s) ≤ 1 + M.B s := hpar.2.1.1
      have hφ_nn : 0 ≤ S.P.normSqφ := (shear_normSqφ_pos hS).le
      have hdiv : max (log (1 / M.κ s)) 0 / (1 + M.B s) ≤ 1 / c₁ := by
        rw [div_le_div_iff₀ h1B hc₁, one_mul]
        calc max (log (1 / M.κ s)) 0 * c₁ ≤ ellRaw (M.κ s) * c₁ :=
              mul_le_mul_of_nonneg_right hlog_le hc₁.le
          _ = c₁ * ellRaw (M.κ s) := mul_comm _ _
          _ ≤ 1 + M.B s := h1B_lo
      dsimp only [M_mstar]
      calc S.P.normSqφ / (π * (1 + M.B s)) * max (log (1 / M.κ s)) 0
          = (S.P.normSqφ / π) * (max (log (1 / M.κ s)) 0 / (1 + M.B s)) := by
            rw [div_mul_eq_div_div, div_mul_eq_mul_div, mul_div_assoc]
        _ ≤ (S.P.normSqφ / π) * (1 / c₁) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = S.P.normSqφ / (π * c₁) := by rw [mul_one_div, div_div]
    refine ContinuousLinearMap.opNorm_le_bound _ hCH0_pos.le fun x => ?_
    by_cases hy : opH0Ext hS M s x = 0
    · rw [hy, norm_zero]; exact mul_nonneg hCH0_pos.le (norm_nonneg _)
    set f := opH0Ext hS M s x
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.2 hy
    have hinner := h1 x f
    have hEq : ⟪f, opDCLM hS hκs hBs x⟫ / (1 + M.B s) = ‖f‖ ^ 2 := by
      have hf_eq : f = (1 + M.B s)⁻¹ • opDCLM hS hκs hBs x := by
        change opH0Ext hS M s x = _; unfold opH0Ext; rw [M.BExt_eq hs, opDExt_eq hS M hs]; rfl
      rw [← real_inner_self_eq_norm_sq]
      calc ⟪f, opDCLM hS hκs hBs x⟫ / (1 + M.B s)
          = ⟪f, (1 + M.B s)⁻¹ • opDCLM hS hκs hBs x⟫ := by rw [inner_smul_right, ← div_eq_inv_mul]
        _ = ⟪f, f⟫ := by rw [← hf_eq]
    rw [hEq] at hinner
    have hfu : |⟪f, uVec hS⟫| ≤ ‖f‖ := by
      have := abs_real_inner_le_norm f (uVec hS); rwa [uVec_norm, mul_one] at this
    have hux : |⟪uVec hS, x⟫| ≤ ‖x‖ := by
      have := abs_real_inner_le_norm (uVec hS) x; rwa [uVec_norm, one_mul] at this
    have hms_nn : 0 ≤ S.mstar (M.κ s) (M.B s) := by
      unfold Shear.mstar; have := shear_normSqφ_pos hS; have := le_max_right (log (1 / M.κ s)) 0; positivity
    have hterm : |S.mstar (M.κ s) (M.B s) * ⟪f, uVec hS⟫ * ⟪uVec hS, x⟫| ≤ M_mstar * ‖f‖ * ‖x‖ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hms_nn]
      exact mul_le_mul (mul_le_mul hm_le hfu (abs_nonneg _) hMmstar_nn)
        hux (abs_nonneg _) (mul_nonneg hMmstar_nn (norm_nonneg _))
    have htri : ‖f‖ ^ 2 ≤ (max C 0 + M_mstar) * ‖f‖ * ‖x‖ := by
      have h1' := (abs_le.1 hinner).2
      have h2' := (abs_le.1 hterm).1
      have hC_le : C ≤ max C 0 := le_max_left _ _
      have hCf : C * ‖x‖ * ‖f‖ ≤ max C 0 * ‖x‖ * ‖f‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _)) (norm_nonneg _)
      linarith
    have hdiv : ‖f‖ ≤ (max C 0 + M_mstar) * ‖x‖ := by nlinarith
    calc ‖f‖ ≤ (max C 0 + M_mstar) * ‖x‖ := hdiv
      _ ≤ C_H0 * ‖x‖ := mul_le_mul_of_nonneg_right (by dsimp [C_H0]; linarith) (norm_nonneg _)
  have hY_norm : ‖opMultY hS‖ ≤ S.P.hi := by
    refine ContinuousLinearMap.opNorm_le_bound _ hhi_pos.le fun x => ?_
    by_cases hx : opMultY hS x = 0
    · rw [hx, norm_zero]; exact mul_nonneg hhi_pos.le (norm_nonneg _)
    set y := opMultY hS x
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hx
    have hY_pos : ∀ v, 0 ≤ ⟪v, opMultY hS v⟫ := fun v =>
      le_trans (mul_nonneg hS.strip.lo_pos.le (sq_nonneg _)) (opMultY_form_bounds hS v).1
    have hcs := symm_pos_cauchy_schwarz (opMultY hS) (fun a b => opMultY_isSymmetric hS a b) hY_pos x y
    have hy_sq : ⟪x, opMultY hS y⟫ = ‖y‖ ^ 2 := by
      have hsym : ⟪y, y⟫ = ⟪x, opMultY hS y⟫ := opMultY_isSymmetric hS x y
      rw [← hsym, real_inner_self_eq_norm_sq]
    rw [hy_sq] at hcs
    have h1 : ‖y‖ ^ 4 ≤ (S.P.hi * ‖x‖ ^ 2) * (S.P.hi * ‖y‖ ^ 2) := by
      have := hcs.trans (mul_le_mul (opMultY_form_bounds hS x).2 (opMultY_form_bounds hS y).2 (hY_pos y) (by positivity))
      simpa [show (‖y‖ ^ 2) ^ 2 = ‖y‖ ^ 4 by ring] using this
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hhi_pos.le (norm_nonneg _))).1 ?_
    have : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ (S.P.hi * ‖x‖) ^ 2 * ‖y‖ ^ 2 := by linarith
    exact le_of_mul_le_mul_right this (sq_pos_of_pos hy_pos)
  have hH0'_norm : ‖H0'‖ ≤ C_d * M.η s := by
    have hdB_le : M.dB s / (1 + M.B s) ≤ Cr * M.η s := by
      rw [div_le_iff₀ h1B]
      have h1 := M.dB_hi s hs
      have h2 : M.B s ≤ 1 + M.B s := by linarith
      have : 0 ≤ Cr * M.η s := mul_nonneg hCr (M.η_pos s hs).le
      nlinarith
    have hBe_norm : ‖(1 + M.B s)⁻¹ • opBe hS M s‖ ≤ (Cr * S.P.hi + M_ev) * M.η s := by
      unfold opBe
      rw [smul_add, smul_smul, smul_smul, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_pos.2 h1B).le (M.dB_nn hs)),
          ← div_eq_inv_mul]
        calc M.dB s / (1 + M.B s) * ‖opMultY hS‖ ≤ (Cr * M.η s) * S.P.hi :=
              mul_le_mul hdB_le hY_norm (norm_nonneg _) (mul_nonneg hCr (M.η_pos s hs).le)
          _ = Cr * S.P.hi * M.η s := by ring
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_pos.2 h1B).le (M.η_pos s hs).le)]
        have hinv1 : (1 + M.B s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        calc (1 + M.B s)⁻¹ * M.η s * ‖opGevDerivK hS (M.κ s)‖
            ≤ 1 * M.η s * M_ev :=
              mul_le_mul (mul_le_mul_of_nonneg_right hinv1 (M.η_pos s hs).le) (hMev (M.κ s)) (norm_nonneg _)
                (mul_nonneg zero_le_one (M.η_pos s hs).le)
          _ = M_ev * M.η s := by ring
    dsimp only [H0']
    refine (norm_sub_le _ _).trans ?_
    have hT1 : ‖(M.dB s / (1 + M.B s)) • opH0Ext hS M s‖ ≤ Cr * C_H0 * M.η s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (M.dB_nn hs) h1B.le)]
      calc M.dB s / (1 + M.B s) * ‖opH0Ext hS M s‖ ≤ (Cr * M.η s) * C_H0 :=
            mul_le_mul hdB_le hH0_norm (norm_nonneg _) (mul_nonneg hCr (M.η_pos s hs).le)
        _ = Cr * C_H0 * M.η s := by ring
    have hη_nn := (M.η_pos s hs).le
    dsimp only [C_d]; nlinarith
  -- Eigenproperties at `s` via `opD0_schur_eigen`
  have hH0s_eq : opH0Ext hS M s = (1 + M.B s)⁻¹ • opDCLM hS hκs hBs := by
    unfold opH0Ext; rw [M.BExt_eq hs, opDExt_eq hS M hs]
  have hΔs_eq : ΔExt s = S.Delta (M.κ s) (M.B s) := by dsimp [ΔExt]; rw [M.κExt_eq hs, M.BExt_eq hs]
  have heig_s := opD0_schur_eigen hS hκs hBs (by rw [← hΔs_eq]; exact hΔ_lt)
  have he0s_norm : ‖e0Path s‖ = 1 := by
    dsimp only [e0Path, ePath]; rw [hH0s_eq, hΔs_eq]; exact heig_s.2.1
  have he0s_eig : opH0Ext hS M s (e0Path s) = ΔExt s • e0Path s := by
    dsimp only [e0Path, ePath]; rw [hH0s_eq, hΔs_eq]; exact heig_s.2.2.1
  have he0s_gap : ∀ v, ⟪e0Path s, v⟫ = 0 → c * ‖v‖ ^ 2 ≤ ⟪v, opH0Ext hS M s v⟫ := by
    intro v hv; dsimp only [e0Path, ePath] at hv; rw [hH0s_eq]
    rw [hH0s_eq, hΔs_eq] at hv; exact heig_s.2.2.2 v hv
  refine ⟨⟨⟪e0Path s, H0' (e0Path s)⟫, hcd.1.1, ?_, hcd.1.2.trans hH0'_norm⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have htr_s := htr hκs hBs hΔ (M.η_pos s hs).le (M.dB_nn hs) (M.dB_lo s hs) (e0Path s) he0s_norm
      (by rwa [← hH0s_eq, ← hΔs_eq])
    have heq_neg : -⟪e0Path s, H0' (e0Path s)⟫ =
        (M.dB s / (1 + M.B s)) * (⟪e0Path s, opMultY hS (e0Path s)⟫ - S.Delta (M.κ s) (M.B s)) +
        (M.η s / (1 + M.B s)) * ⟪e0Path s, opGevDerivK hS (M.κ s) (e0Path s)⟫ := by
      change -⟪e0Path s, (M.dB s / (1 + M.B s)) • opH0Ext hS M s (e0Path s) -
          (1 + M.B s)⁻¹ • (M.dB s • opMultY hS (e0Path s) + M.η s • opGevDerivK hS (M.κ s) (e0Path s))⟫ = _
      simp only [inner_sub_right, inner_add_right, inner_smul_right, he0s_eig, hΔs_eq, real_inner_self_eq_norm_sq,
        he0s_norm, one_pow, mul_one]
      ring
    rw [heq_neg]; exact htr_s
  · obtain ⟨Pi0', hPi0_d, hPi0_n⟩ := hcd.2.2
    refine ⟨Pi0', hPi0_d, hPi0_n.trans ?_⟩
    have hgap_ge : c / 2 ≤ c - ΔExt s := by linarith
    have h4_nn : 0 ≤ 4 * (C_d * M.η s) := mul_nonneg (by norm_num) (mul_nonneg hCd_pos.le (M.η_pos s hs).le)
    calc 4 * ‖H0'‖ / (c - ΔExt s) ≤ 4 * (C_d * M.η s) / (c / 2) :=
          div_le_div₀ h4_nn (mul_le_mul_of_nonneg_left hH0'_norm (by norm_num)) (by positivity) hgap_ge
      _ = (4 * C_d / (c / 2)) * M.η s := by ring
      _ ≤ C_proj * M.η s := mul_le_mul_of_nonneg_right (by dsimp [C_proj]; linarith) (M.η_pos s hs).le
  · intro x
    change ⟪e0Path s, ⟪e0Path s, x⟫ • e0Path s⟫ • e0Path s = ⟪e0Path s, x⟫ • e0Path s
    rw [inner_smul_right, real_inner_self_eq_norm_sq, he0s_norm, one_pow, mul_one]
  · intro x y
    change ⟪⟪e0Path s, x⟫ • e0Path s, y⟫ = ⟪x, ⟪e0Path s, y⟫ • e0Path s⟫
    rw [inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm x (e0Path s)]; ring
  · intro x
    change opH0Ext hS M s (⟪e0Path s, x⟫ • e0Path s) = ΔExt s • (⟪e0Path s, x⟫ • e0Path s)
    rw [map_smul, he0s_eig, smul_comm]
  · intro v hv
    have horth : ⟪e0Path s, v⟫ = 0 := by
      have h1 : ‖(⟪e0Path s, v⟫ • e0Path s)‖ = 0 := by simpa [Pi0Path, rankOneProj] using hv
      rw [norm_smul, Real.norm_eq_abs, he0s_norm, mul_one, abs_eq_zero] at h1
      exact h1
    exact he0s_gap v horth

/-! ### Part 2: Direct (`L²`), Stable, and Modified-Crossing-Energy pair bounds -/

/-- Convenience helper: operator norm bound `‖pairOp κ opDCLM opKCLM‖ ≤ C_p * κ * (1 + B + log⁺(1/κ))`
actually even better: `‖opDCLM‖ ≤ (C + mstar) * (1 + B)` and `‖opKCLM‖ ≤ C * (1 + B)`, so
`‖pairOp κ opDCLM opKCLM‖ ≤ C_p * κ * (1 + B) * ellRaw κ` (and when `κ ≥ 1`, `ellRaw κ = 1`). -/
lemma pairOp_opNorm_le_blocks {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B),
      ‖pairOp κ (opDCLM hS hκ hB) (opKCLM hS hκ hB)‖ ≤ C_p * κ * (1 + B) * ellRaw κ := by
  set C_p : ℝ := max C 0 + S.P.normSqφ / π + 1
  have hφ_nn : 0 ≤ S.P.normSqφ := (shear_normSqφ_pos hS).le
  refine ⟨C_p, by dsimp [C_p]; positivity, fun {κ B} hκ hB => ?_⟩
  have h1B : 0 < 1 + B := by linarith
  have hell_ge : 1 ≤ ellRaw κ := ellRaw_ge_one κ
  have hD_le : ‖opDCLM hS hκ hB‖ ≤ C_p * (1 + B) * ellRaw κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    by_cases hx : opDCLM hS hκ hB x = 0
    · rw [hx, norm_zero]; positivity
    set f := opDCLM hS hκ hB x
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.2 hx
    have h1 := (opDCLM_blocks_hilbert hS hκ hB).1 x f
    rw [real_inner_self_eq_norm_sq] at h1
    have hfu : |⟪f, uVec hS⟫| ≤ ‖f‖ := by have := abs_real_inner_le_norm f (uVec hS); rwa [uVec_norm, mul_one] at this
    have hux : |⟪uVec hS, x⟫| ≤ ‖x‖ := by have := abs_real_inner_le_norm (uVec hS) x; rwa [uVec_norm, one_mul] at this
    have hms_nn : 0 ≤ S.mstar κ B := by
      unfold Shear.mstar; have := le_max_right (log (1 / κ)) 0; positivity
    have hms_le : S.mstar κ B * (1 + B) ≤ (S.P.normSqφ / π) * ellRaw κ := by
      unfold Shear.mstar ellRaw
      have h1' : S.P.normSqφ / (π * (1 + B)) * max (log (1 / κ)) 0 * (1 + B) =
          (S.P.normSqφ / π) * max (log (1 / κ)) 0 := by field_simp [h1B.ne']
      rw [h1']; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : ‖f‖ ^ 2 / (1 + B) ≤ C * ‖x‖ * ‖f‖ + S.mstar κ B * ‖f‖ * ‖x‖ := by
      have habs : |S.mstar κ B * ⟪f, uVec hS⟫ * ⟪uVec hS, x⟫| ≤ S.mstar κ B * ‖f‖ * ‖x‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg hms_nn]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hfu hms_nn) hux (abs_nonneg _) (by positivity)
      have h1' := (abs_le.1 h1).2
      have h2' := (abs_le.1 habs).1
      linarith
    have h3 : ‖f‖ ^ 2 ≤ (C * (1 + B) + S.mstar κ B * (1 + B)) * ‖x‖ * ‖f‖ := by
      have := mul_le_mul_of_nonneg_right h2 h1B.le
      rw [div_mul_cancel₀ _ h1B.ne'] at this; linarith
    have h4 : ‖f‖ ≤ (C * (1 + B) + S.mstar κ B * (1 + B)) * ‖x‖ := by nlinarith
    have hC_ell : C * (1 + B) + S.mstar κ B * (1 + B) ≤ C_p * (1 + B) * ellRaw κ := by
      have hC1 : C * (1 + B) ≤ max C 0 * (1 + B) * ellRaw κ := by
        have hC0 : C ≤ max C 0 := le_max_left _ _
        have hle1 : max C 0 * (1 + B) ≤ max C 0 * (1 + B) * ellRaw κ :=
          le_mul_of_one_le_right (mul_nonneg (le_max_right _ _) h1B.le) hell_ge
        nlinarith
      have hM1 : (S.P.normSqφ / π) * ellRaw κ ≤ (S.P.normSqφ / π) * (1 + B) * ellRaw κ := by
        have h1le : 1 ≤ 1 + B := by linarith
        have hnn : 0 ≤ (S.P.normSqφ / π) * ellRaw κ := mul_nonneg (by positivity) (ellRaw_pos κ).le
        have := le_mul_of_one_le_right hnn h1le
        linarith
      dsimp only [C_p]; nlinarith [ellRaw_pos κ]
    exact h4.trans (mul_le_mul_of_nonneg_right hC_ell (norm_nonneg _))
  have hK_le : ‖opKCLM hS hκ hB‖ ≤ C_p * (1 + B) * ellRaw κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    by_cases hx : opKCLM hS hκ hB x = 0
    · rw [hx, norm_zero]; positivity
    have hK_pos : ∀ v, 0 ≤ ⟪v, opKCLM hS hκ hB v⟫ := fun v => by
      have h1 := (opKCLM_blocks_hilbert hS hκ hB v).1
      have hϑ : 0 ≤ vartheta κ B := le_min zero_le_one (add_nonneg hB (mul_nonneg (sq_nonneg κ) (by unfold ell; linarith [le_max_right (log (1 / κ)) 0])))
      have hux : ⟪uVec hS, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
        have := abs_real_inner_le_norm (uVec hS) v; rw [uVec_norm, one_mul] at this
        have := pow_le_pow_left₀ (abs_nonneg _) this 2; rwa [sq_abs] at this
      have hnn : 0 ≤ c * (vartheta κ B * ⟪uVec hS, v⟫ ^ 2 + (‖v‖ ^ 2 - ⟪uVec hS, v⟫ ^ 2)) :=
        mul_nonneg hS.c_pos.le (add_nonneg (mul_nonneg hϑ (sq_nonneg _)) (by linarith))
      rw [le_div_iff₀ h1B] at h1; nlinarith
    have hK_up : ∀ v, ⟪v, opKCLM hS hκ hB v⟫ ≤ max C 0 * (1 + B) * ‖v‖ ^ 2 := fun v => by
      have h1 := (opKCLM_blocks_hilbert hS hκ hB v).2
      have hϑ : vartheta κ B ≤ 1 := min_le_left _ _
      have hq : vartheta κ B * ⟪uVec hS, v⟫ ^ 2 + (‖v‖ ^ 2 - ⟪uVec hS, v⟫ ^ 2) ≤ ‖v‖ ^ 2 := by
        nlinarith [sq_nonneg ⟪uVec hS, v⟫]
      rw [div_le_iff₀ h1B] at h1
      have hC0 : C ≤ max C 0 := le_max_left _ _
      have hnn : 0 ≤ vartheta κ B * ⟪uVec hS, v⟫ ^ 2 + (‖v‖ ^ 2 - ⟪uVec hS, v⟫ ^ 2) := by
        have hϑ0 : 0 ≤ vartheta κ B := le_min zero_le_one (add_nonneg hB (mul_nonneg (sq_nonneg κ) (by unfold ell; linarith [le_max_right (log (1 / κ)) 0])))
        have hux : ⟪uVec hS, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
          have := abs_real_inner_le_norm (uVec hS) v; rw [uVec_norm, one_mul] at this
          have := pow_le_pow_left₀ (abs_nonneg _) this 2; rwa [sq_abs] at this
        linarith [mul_nonneg hϑ0 (sq_nonneg ⟪uVec hS, v⟫)]
      nlinarith [mul_le_mul hC0 hq hnn (le_max_right C 0)]
    set y := opKCLM hS hκ hB x
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hx
    have hcs := symm_pos_cauchy_schwarz (opKCLM hS hκ hB) (fun a b => opKCLM_isSymmetric hS hκ hB a b) hK_pos x y
    have hy_sq : ⟪x, opKCLM hS hκ hB y⟫ = ‖y‖ ^ 2 := by
      have hsym : ⟪y, y⟫ = ⟪x, opKCLM hS hκ hB y⟫ := opKCLM_isSymmetric hS hκ hB x y
      rw [← hsym, real_inner_self_eq_norm_sq]
    rw [hy_sq] at hcs
    have h1 : ‖y‖ ^ 4 ≤ (max C 0 * (1 + B) * ‖x‖ ^ 2) * (max C 0 * (1 + B) * ‖y‖ ^ 2) := by
      have := hcs.trans (mul_le_mul (hK_up x) (hK_up y) (hK_pos y) (by positivity))
      simpa [show (‖y‖ ^ 2) ^ 2 = ‖y‖ ^ 4 by ring] using this
    have h2 : ‖y‖ ≤ max C 0 * (1 + B) * ‖x‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      have : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ (max C 0 * (1 + B) * ‖x‖) ^ 2 * ‖y‖ ^ 2 := by linarith
      exact le_of_mul_le_mul_right this (sq_pos_of_pos hy_pos)
    have h3 : max C 0 * (1 + B) ≤ C_p * (1 + B) * ellRaw κ := by
      have hle1 : max C 0 * (1 + B) ≤ max C 0 * (1 + B) * ellRaw κ :=
        le_mul_of_one_le_right (mul_nonneg (le_max_right _ _) h1B.le) hell_ge
      have hpos_rest : 0 ≤ (S.P.normSqφ / π + 1) * (1 + B) * ellRaw κ := by positivity
      have hsplit : C_p * (1 + B) * ellRaw κ = max C 0 * (1 + B) * ellRaw κ + (S.P.normSqφ / π + 1) * (1 + B) * ellRaw κ := by
        dsimp [C_p]; ring
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  rw [pairOp_apply, Prod.norm_def, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hκ]
  have hcoef_nn : 0 ≤ C_p * κ * (1 + B) * ellRaw κ := by positivity
  refine max_le ?_ ?_
  · calc κ * ‖opKCLM hS hκ hB p.2‖ ≤ κ * (C_p * (1 + B) * ellRaw κ * ‖p.2‖) :=
          mul_le_mul_of_nonneg_left ((opKCLM hS hκ hB).le_opNorm p.2 |>.trans (mul_le_mul_of_nonneg_right hK_le (norm_nonneg _))) hκ.le
      _ = (C_p * κ * (1 + B) * ellRaw κ) * ‖p.2‖ := by ring
      _ ≤ (C_p * κ * (1 + B) * ellRaw κ) * ‖p‖ := mul_le_mul_of_nonneg_left (norm_snd_le p) hcoef_nn
  · calc κ * ‖opDCLM hS hκ hB p.1‖ ≤ κ * (C_p * (1 + B) * ellRaw κ * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left ((opDCLM hS hκ hB).le_opNorm p.1 |>.trans (mul_le_mul_of_nonneg_right hD_le (norm_nonneg _))) hκ.le
      _ = (C_p * κ * (1 + B) * ellRaw κ) * ‖p.1‖ := by ring
      _ ≤ (C_p * κ * (1 + B) * ellRaw κ) * ‖p‖ := mul_le_mul_of_nonneg_left (norm_fst_le p) hcoef_nn

/-- Reusable two-sided Gronwall lemma for any nonnegative differentiable energy `En` on `Icc s_a s_b`:
if `|En'(t)| ≤ 2 r(t) En(t) + 2 √(En t) * f(t)`, then for ALL `s, s_star ∈ Icc s_a s_b`,
`√(En s) ≤ exp (∫ t in s_a..s_b, r t) * (√(En s_star) + ∫ t in s_a..s_b, f t)`. -/
lemma two_sided_sqrt_gronwall {s_a s_b s_star s : ℝ}
    (hss : s_star ∈ Icc s_a s_b) (hs : s ∈ Icc s_a s_b)
    {En En' r f : ℝ → ℝ}
    (hEn_nn : ∀ t ∈ Icc s_a s_b, 0 ≤ En t)
    (hEn_d : ∀ t ∈ Icc s_a s_b, HasDerivWithinAt En (En' t) (Icc s_a s_b) t)
    (hr_cont : ContinuousOn r (Icc s_a s_b)) (hf_cont : ContinuousOn f (Icc s_a s_b))
    (hr_nn : ∀ t ∈ Icc s_a s_b, 0 ≤ r t) (hf_nn : ∀ t ∈ Icc s_a s_b, 0 ≤ f t)
    (hbd : ∀ t ∈ Icc s_a s_b, |En' t| ≤ 2 * r t * En t + 2 * √(En t) * f t) :
    √(En s) ≤ exp (∫ t in s_a..s_b, r t) * (√(En s_star) + ∫ t in s_a..s_b, f t) := by
  let I := Icc s_a s_b
  set R_tot : ℝ := ∫ t in s_a..s_b, r t
  have hEn_cont : ContinuousOn En I := fun t ht => (hEn_d t ht).continuousWithinAt
  have hsub_int : ∀ {a b : ℝ}, s_a ≤ a → a ≤ b → b ≤ s_b →
      ∀ {φ : ℝ → ℝ}, ContinuousOn φ I → (∀ t ∈ I, 0 ≤ φ t) →
      (∫ t in a..b, φ t) ≤ ∫ t in s_a..s_b, φ t := by
    intro a b ha hab' hb φ hφ hφn
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hφ.mono (Icc_subset_Icc le_rfl (hab'.trans hb))).intervalIntegrable_of_Icc (μ := volume) ha)
      ((hφ.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc (μ := volume) hab')
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hφ.mono (Icc_subset_Icc le_rfl hb)).intervalIntegrable_of_Icc (μ := volume) (ha.trans hab'))
      ((hφ.mono (Icc_subset_Icc (ha.trans hab') le_rfl)).intervalIntegrable_of_Icc (μ := volume) hb)
    have hn1 : 0 ≤ ∫ t in s_a..a, φ t := intervalIntegral.integral_nonneg ha fun t ht => hφn t ⟨ht.1, ht.2.trans (hab'.trans hb)⟩
    have hn2 : 0 ≤ ∫ t in b..s_b, φ t := intervalIntegral.integral_nonneg hb fun t ht => hφn t ⟨(ha.trans hab').trans ht.1, ht.2⟩
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (exp R_tot + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let y : ℝ → ℝ := fun t => √(En t + δ ^ 2)
  let y' : ℝ → ℝ := fun t => En' t / (2 * y t)
  have hy_pos : ∀ t ∈ I, 0 < y t := fun t ht => sqrt_pos.2 (add_pos_of_nonneg_of_pos (hEn_nn t ht) (sq_pos_of_pos hδ))
  have hdy : ∀ t ∈ I, HasDerivWithinAt y (y' t) I t := fun t ht => by
    have h1 := ((hEn_d t ht).add_const (δ ^ 2)).sqrt (ne_of_gt (add_pos_of_nonneg_of_pos (hEn_nn t ht) (sq_pos_of_pos hδ)))
    convert h1 using 1
  have hy'_bd : ∀ t ∈ I, |y' t| ≤ r t * y t + f t := fun t ht => by
    dsimp only [y']
    rw [abs_div, abs_of_pos (mul_pos two_pos (hy_pos t ht)), div_le_iff₀ (mul_pos two_pos (hy_pos t ht))]
    have hE_le : En t ≤ y t ^ 2 := by
      rw [sq_sqrt (add_nonneg (hEn_nn t ht) (sq_nonneg δ))]; linarith [sq_nonneg δ]
    have hsq_le : √(En t) ≤ y t := sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hrE : 2 * r t * En t ≤ 2 * r t * y t ^ 2 := mul_le_mul_of_nonneg_left hE_le (by linarith [hr_nn t ht])
    have hfE : 2 * √(En t) * f t ≤ 2 * y t * f t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le two_pos.le) (hf_nn t ht)
    have h1 := hbd t ht
    nlinarith
  have hy_le : y s ≤ exp R_tot * (y s_star + ∫ t in s_a..s_b, f t) := by
    rcases le_total s_star s with hle | hle
    · have hsub : Icc s_star s ⊆ I := Icc_subset_Icc hss.1 hs.2
      have hfg := forward_gronwall_ode hle (fun t ht => (hdy t (hsub ht)).mono hsub)
        (hr_cont.mono hsub) (hf_cont.mono hsub)
        (fun t ht => hr_nn t (hsub ht)) (fun t ht => hf_nn t (hsub ht))
        (fun t ht => (le_abs_self _).trans (hy'_bd t (hsub ht))) s (right_mem_Icc.2 hle)
      have hR1 := hsub_int hss.1 hle hs.2 hr_cont hr_nn
      have hF1 := hsub_int hss.1 hle hs.2 hf_cont hf_nn
      have hy_nn : 0 ≤ y s_star + ∫ t in s_star..s, f t :=
        add_nonneg (hy_pos s_star hss).le (intervalIntegral.integral_nonneg hle fun t ht => hf_nn t (hsub ht))
      exact hfg.trans (mul_le_mul (exp_le_exp.2 hR1) (by linarith) hy_nn (exp_pos _).le)
    · let rev : ℝ → ℝ := fun τ => s_star + s - τ
      have hrev_mem : ∀ τ ∈ Icc s s_star, rev τ ∈ I := fun τ hτ => ⟨by linarith [hs.1, hτ.2], by linarith [hss.2, hτ.1]⟩
      have hrev_cont : Continuous rev := continuous_const.sub continuous_id
      have hrev_d : ∀ τ, HasDerivAt rev (-1) τ := fun τ => by
        have h1 : HasDerivAt (fun x : ℝ => s_star + s - x) (0 - 1) τ :=
          (hasDerivAt_const τ (s_star + s)).sub (hasDerivAt_id τ)
        simpa [rev] using h1
      have hdz : ∀ τ ∈ Icc s s_star, HasDerivWithinAt (y ∘ rev) (-(y' (rev τ))) (Icc s s_star) τ := fun τ hτ => by
        have h1 := (hdy (rev τ) (hrev_mem τ hτ)).comp τ (hrev_d τ).hasDerivWithinAt hrev_mem
        convert h1 using 1; ring
      have hfg := forward_gronwall_ode hle hdz
        (hr_cont.comp hrev_cont.continuousOn hrev_mem)
        (hf_cont.comp hrev_cont.continuousOn hrev_mem)
        (fun τ hτ => hr_nn (rev τ) (hrev_mem τ hτ))
        (fun τ hτ => hf_nn (rev τ) (hrev_mem τ hτ))
        (fun τ hτ => (neg_le_abs _).trans (hy'_bd (rev τ) (hrev_mem τ hτ))) s_star (right_mem_Icc.2 hle)
      simp only [Function.comp_apply, rev, add_sub_cancel_right, add_sub_cancel_left] at hfg
      have hch_r : (∫ τ in s..s_star, r (s_star + s - τ)) = ∫ t in s..s_star, r t :=
        (intervalIntegral.integral_comp_sub_left r (s_star + s)).trans (by congr 1 <;> ring)
      have hch_f : (∫ τ in s..s_star, f (s_star + s - τ)) = ∫ t in s..s_star, f t :=
        (intervalIntegral.integral_comp_sub_left f (s_star + s)).trans (by congr 1 <;> ring)
      rw [hch_r, hch_f] at hfg
      have hR1 := hsub_int hs.1 hle hss.2 hr_cont hr_nn
      have hF1 := hsub_int hs.1 hle hss.2 hf_cont hf_nn
      have hy_nn : 0 ≤ y s_star + ∫ t in s..s_star, f t :=
        add_nonneg (hy_pos s_star hss).le (intervalIntegral.integral_nonneg hle fun t ht => hf_nn t ⟨hs.1.trans ht.1, ht.2.trans hss.2⟩)
      exact hfg.trans (mul_le_mul (exp_le_exp.2 hR1) (by linarith) hy_nn (exp_pos _).le)
  have hsqrt_le : √(En s) ≤ y s := sqrt_le_sqrt (by linarith [sq_nonneg δ])
  have hy0_le : y s_star ≤ √(En s_star) + δ := by
    refine (sq_le_sq₀ (hy_pos s_star hss).le (add_nonneg (sqrt_nonneg _) hδ.le)).1 ?_
    rw [sq_sqrt (add_nonneg (hEn_nn s_star hss) (sq_nonneg δ))]
    nlinarith [sq_sqrt (hEn_nn s_star hss), sqrt_nonneg (En s_star), hδ]
  have hδe : exp R_tot * δ ≤ ε := by
    dsimp only [δ]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [exp_pos R_tot]
  calc √(En s) ≤ y s := hsqrt_le
    _ ≤ exp R_tot * (y s_star + ∫ t in s_a..s_b, f t) := hy_le
    _ ≤ exp R_tot * ((√(En s_star) + δ) + ∫ t in s_a..s_b, f t) :=
        mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = exp R_tot * (√(En s_star) + ∫ t in s_a..s_b, f t) + exp R_tot * δ := by ring
    _ ≤ exp R_tot * (√(En s_star) + ∫ t in s_a..s_b, f t) + ε := by linarith

/-- Continuity of `τ ↦ pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)` on `Icc s_a s_b`. -/
lemma continuousOn_pairOpExt {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) :
    ContinuousOn (fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)) (Icc s_a s_b) := by
  have h1 : ContinuousOn (fun τ => M.κ τ • opKExt hS M τ) (Icc s_a s_b) :=
    M.κ_cont.smul (continuousOn_opKExt hS M)
  have h2 : ContinuousOn (fun τ => (-(M.κ τ)) • opDExt hS M τ) (Icc s_a s_b) :=
    M.κ_cont.neg.smul (continuousOn_opDExt hS M)
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ₁, hδ₁, h1δ⟩ := Metric.continuousOn_iff.1 h1 t ht ε hε
  obtain ⟨δ₂, hδ₂, h2δ⟩ := Metric.continuousOn_iff.1 h2 t ht ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist => ?_⟩
  have hd1 : dist (M.κ τ • opKExt hS M τ) (M.κ t • opKExt hS M t) < ε :=
    h1δ τ hτ (lt_of_lt_of_le hdist (min_le_left _ _))
  have hd2 : dist ((-(M.κ τ)) • opDExt hS M τ) ((-(M.κ t)) • opDExt hS M t) < ε :=
    h2δ τ hτ (lt_of_lt_of_le hdist (min_le_right _ _))
  rw [dist_eq_norm] at hd1 hd2 ⊢
  set M_op := max ‖M.κ τ • opKExt hS M τ - M.κ t • opKExt hS M t‖
      ‖(-(M.κ τ)) • opDExt hS M τ - (-(M.κ t)) • opDExt hS M t‖
  have hMlt : M_op < ε := max_lt hd1 hd2
  refine lt_of_le_of_lt ?_ hMlt
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg _)) fun p => ?_
  change ‖(M.κ τ • opKExt hS M τ p.2 - M.κ t • opKExt hS M t p.2,
    (-(M.κ τ)) • opDExt hS M τ p.1 - (-(M.κ t)) • opDExt hS M t p.1)‖ ≤ M_op * ‖p‖
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · have hA : ‖(M.κ τ • opKExt hS M τ - M.κ t • opKExt hS M t) p.2‖ ≤
        ‖M.κ τ • opKExt hS M τ - M.κ t • opKExt hS M t‖ * ‖p.2‖ :=
      ContinuousLinearMap.le_opNorm _ _
    exact hA.trans (mul_le_mul (le_max_left _ _) (norm_snd_le p) (norm_nonneg _) (le_max_of_le_left (norm_nonneg _)))
  · have hB : ‖((-(M.κ τ)) • opDExt hS M τ - (-(M.κ t)) • opDExt hS M t) p.1‖ ≤
        ‖(-(M.κ τ)) • opDExt hS M τ - (-(M.κ t)) • opDExt hS M t‖ * ‖p.1‖ :=
      ContinuousLinearMap.le_opNorm _ _
    exact hB.trans (mul_le_mul (le_max_right _ _) (norm_fst_le p) (norm_nonneg _) (le_max_of_le_left (norm_nonneg _)))

/-- **Two-sided direct `L²` pair bound (`sqg.tex` §9.1 & `(e:taildirect)`):**
for ANY mild solution `ef` of `ef' = pairOp κ D K ef + g` on `Icc s_a s_b` anchored at `s_star ∈ Icc s_a s_b`,
`‖ef s‖ ≤ 2 * exp (2 * C_p * ∫ t in s_a..s_b, κ t * (1 + B t) * ellRaw (κ t)) * (‖ef ⟨s_star, _⟩‖ + ∫ t in s_a..s_b, ‖g t‖)`. -/
theorem pair_direct_bound {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {s_a s_b s_star : ℝ} (M : SmoothMode s_a s_b cr Cr) (hss : s_star ∈ Icc s_a s_b)
      {g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi},
      ContinuousOn g (Icc s_a s_b) →
      ∀ (ef : C(Icc s_a s_b, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)),
      (∀ t : Icc s_a s_b,
        ef t = ef ⟨s_star, hss⟩ + ∫ τ in s_star..(t : ℝ),
          (pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ) (ef (Set.projIcc s_a s_b M.hab.le τ)) + g τ)) →
      ∀ s : Icc s_a s_b,
        ‖ef s‖ ≤ 2 * exp (2 * C_p * ∫ t in s_a..s_b, M.κ t * (1 + M.B t) * ellRaw (M.κ t)) *
          (‖ef ⟨s_star, hss⟩‖ + ∫ t in s_a..s_b, ‖g t‖) := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := pairOp_opNorm_le_blocks hS
  refine ⟨C_p, hCp_pos, fun {s_a s_b s_star} M hss {g} hg_cont ef hmild s => ?_⟩
  let I := Icc s_a s_b
  let proj := Set.projIcc s_a s_b M.hab.le
  let Aop := fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
  have hAop_cont : ContinuousOn Aop I := continuousOn_pairOpExt hS M
  have hd_ef := linear_banach_ode_hasDerivWithinAt M.hab.le hss Aop g hAop_cont hg_cont ef hmild
  let r : ℝ → ℝ := fun t => 2 * C_p * (M.κ t * (1 + M.B t) * ellRaw (M.κ t))
  have hr_cont : ContinuousOn r I := by
    have hell_cont : ContinuousOn (fun t => ellRaw (M.κ t)) I := by
      unfold ellRaw
      refine continuousOn_const.add (ContinuousOn.sup ?_ continuousOn_const)
      exact (continuousOn_const.div M.κ_cont fun t ht => (M.κ_pos t ht).ne').log fun t ht =>
        ne_of_gt (div_pos one_pos (M.κ_pos t ht))
    exact continuousOn_const.mul ((M.κ_cont.mul (continuousOn_const.add M.B_cont)).mul hell_cont)
  have hr_nn : ∀ t ∈ I, 0 ≤ r t := fun t ht =>
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (M.κ_pos t ht).le (by linarith [M.B_nn ht])) (ellRaw_pos _).le)
  have hAop_bd : ∀ t ∈ I, ‖Aop t‖ ≤ (1 / 2 : ℝ) * r t := fun t ht => by
    dsimp only [Aop, r]; rw [opDExt_eq hS M ht, opKExt_eq hS M ht]
    have := hCp (M.κ_pos t ht) (M.B_nn ht); linarith
  let e_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).1
  let f_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).2
  let En : ℝ → ℝ := fun t => ‖e_fn t‖ ^ 2 + ‖f_fn t‖ ^ 2
  have hde : ∀ t ∈ I, HasDerivWithinAt e_fn (Aop t (ef (proj t)) + g t).1 I t := fun t ht =>
    (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
  have hdf : ∀ t ∈ I, HasDerivWithinAt f_fn (Aop t (ef (proj t)) + g t).2 I t := fun t ht =>
    (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
  let En' : ℝ → ℝ := fun t => 2 * ⟪e_fn t, (Aop t (ef (proj t)) + g t).1⟫ + 2 * ⟪f_fn t, (Aop t (ef (proj t)) + g t).2⟫
  have hdEn : ∀ t ∈ I, HasDerivWithinAt En (En' t) I t := fun t ht => by
    have hsum := ((hde t ht).inner ℝ (hde t ht)).add ((hdf t ht).inner ℝ (hdf t ht))
    have heq : ((fun τ => ⟪e_fn τ, e_fn τ⟫) + fun τ => ⟪f_fn τ, f_fn τ⟫) = En := by
      ext τ; simp [Pi.add_apply, En]
    rw [heq] at hsum
    convert hsum using 1
    dsimp only [En']; rw [real_inner_comm _ (e_fn t), real_inner_comm _ (f_fn t)]; ring
  have hEn'_cont : ContinuousOn En' I := by
    have hRHS : ContinuousOn (fun t => Aop t (ef (proj t)) + g t) I :=
      (hAop_cont.clm_apply (ef.continuous.comp continuous_projIcc).continuousOn).add hg_cont
    exact (continuousOn_const.mul ((continuous_fst.comp (ef.continuous.comp continuous_projIcc)).continuousOn.inner
      (continuous_fst.comp_continuousOn hRHS))).add
      (continuousOn_const.mul ((continuous_snd.comp (ef.continuous.comp continuous_projIcc)).continuousOn.inner
      (continuous_snd.comp_continuousOn hRHS)))
  have hEn'_bd : ∀ t ∈ I, |En' t| ≤ 2 * r t * En t + 2 * √(En t) * (2 * ‖g t‖) := fun t ht => by
    have he_le : ‖e_fn t‖ ≤ √(En t) := by
      nth_rw 1 [← sqrt_sq (norm_nonneg _)]; exact sqrt_le_sqrt (by dsimp [En]; linarith [sq_nonneg ‖f_fn t‖])
    have hf_le : ‖f_fn t‖ ≤ √(En t) := by
      nth_rw 1 [← sqrt_sq (norm_nonneg _)]; exact sqrt_le_sqrt (by dsimp [En]; linarith [sq_nonneg ‖e_fn t‖])
    have hef_le : ‖ef (proj t)‖ ≤ √(En t) := by rw [Prod.norm_def]; exact max_le he_le hf_le
    have hA_le : ‖Aop t (ef (proj t))‖ ≤ (1 / 2 : ℝ) * r t * √(En t) :=
      ((Aop t).le_opNorm _).trans (mul_le_mul (hAop_bd t ht) hef_le (norm_nonneg _) (by linarith [hr_nn t ht]))
    have hsqE : √(En t) * √(En t) = En t := mul_self_sqrt (by dsimp [En]; positivity)
    have h1 : |⟪e_fn t, (Aop t (ef (proj t)) + g t).1⟫| ≤ (1 / 2 : ℝ) * r t * En t + √(En t) * ‖g t‖ := by
      calc |⟪e_fn t, (Aop t (ef (proj t)) + g t).1⟫|
          ≤ ‖e_fn t‖ * ‖(Aop t (ef (proj t)) + g t).1‖ := abs_real_inner_le_norm _ _
        _ ≤ √(En t) * (‖Aop t (ef (proj t))‖ + ‖g t‖) :=
            mul_le_mul he_le ((norm_fst_le _).trans (norm_add_le _ _)) (norm_nonneg _) (sqrt_nonneg _)
        _ ≤ √(En t) * ((1 / 2 : ℝ) * r t * √(En t) + ‖g t‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hA_le le_rfl) (sqrt_nonneg _)
        _ = (1 / 2 : ℝ) * r t * (√(En t) * √(En t)) + √(En t) * ‖g t‖ := by ring
        _ = (1 / 2 : ℝ) * r t * En t + √(En t) * ‖g t‖ := by rw [hsqE]
    have h2 : |⟪f_fn t, (Aop t (ef (proj t)) + g t).2⟫| ≤ (1 / 2 : ℝ) * r t * En t + √(En t) * ‖g t‖ := by
      calc |⟪f_fn t, (Aop t (ef (proj t)) + g t).2⟫|
          ≤ ‖f_fn t‖ * ‖(Aop t (ef (proj t)) + g t).2‖ := abs_real_inner_le_norm _ _
        _ ≤ √(En t) * (‖Aop t (ef (proj t))‖ + ‖g t‖) :=
            mul_le_mul hf_le ((norm_snd_le _).trans (norm_add_le _ _)) (norm_nonneg _) (sqrt_nonneg _)
        _ ≤ √(En t) * ((1 / 2 : ℝ) * r t * √(En t) + ‖g t‖) :=
            mul_le_mul_of_nonneg_left (add_le_add hA_le le_rfl) (sqrt_nonneg _)
        _ = (1 / 2 : ℝ) * r t * (√(En t) * √(En t)) + √(En t) * ‖g t‖ := by ring
        _ = (1 / 2 : ℝ) * r t * En t + √(En t) * ‖g t‖ := by rw [hsqE]
    dsimp only [En']
    have habs := abs_add_le (2 * ⟪e_fn t, (Aop t (ef (proj t)) + g t).1⟫) (2 * ⟪f_fn t, (Aop t (ef (proj t)) + g t).2⟫)
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at habs; linarith
  have hgron := two_sided_sqrt_gronwall (f := fun t => 2 * ‖g t‖) hss s.2
    (fun t _ => by dsimp [En]; positivity)
    hdEn hr_cont (continuousOn_const.mul hg_cont.norm) hr_nn (fun t _ => mul_nonneg two_pos.le (norm_nonneg _)) hEn'_bd
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hgron
  have hp_s : proj s = s := Set.projIcc_of_mem M.hab.le s.2
  have hp_star : proj s_star = ⟨s_star, hss⟩ := Set.projIcc_of_mem M.hab.le hss
  have hnorm_s : ‖ef s‖ ≤ √(En s) := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · nth_rw 1 [← sqrt_sq (norm_nonneg _)]; apply sqrt_le_sqrt
      dsimp [En, e_fn]; rw [hp_s]; linarith [sq_nonneg ‖f_fn s‖]
    · nth_rw 1 [← sqrt_sq (norm_nonneg _)]; apply sqrt_le_sqrt
      dsimp [En, f_fn]; rw [hp_s]; linarith [sq_nonneg ‖e_fn s‖]
  have hnorm_star : √(En s_star) ≤ 2 * ‖ef ⟨s_star, hss⟩‖ := by
    refine (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1 ?_
    rw [sq_sqrt (by dsimp [En]; positivity)]; dsimp [En, e_fn, f_fn]; rw [hp_star]
    have h1 : ‖(ef ⟨s_star, hss⟩).1‖ ^ 2 ≤ ‖ef ⟨s_star, hss⟩‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2
    have h2 : ‖(ef ⟨s_star, hss⟩).2‖ ^ 2 ≤ ‖ef ⟨s_star, hss⟩‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2
    nlinarith
  calc ‖ef s‖ ≤ √(En s) := hnorm_s
    _ ≤ exp (2 * C_p * ∫ t in s_a..s_b, M.κ t * (1 + M.B t) * ellRaw (M.κ t)) *
        (√(En s_star) + 2 * ∫ t in s_a..s_b, ‖g t‖) := hgron
    _ ≤ exp (2 * C_p * ∫ t in s_a..s_b, M.κ t * (1 + M.B t) * ellRaw (M.κ t)) *
        (2 * ‖ef ⟨s_star, hss⟩‖ + 2 * ∫ t in s_a..s_b, ‖g t‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    _ = 2 * exp (2 * C_p * ∫ t in s_a..s_b, M.κ t * (1 + M.B t) * ellRaw (M.κ t)) *
        (‖ef ⟨s_star, hss⟩‖ + ∫ t in s_a..s_b, ‖g t‖) := by ring

/-- Derivative of a time-dependent symmetric quadratic form `τ ↦ ⟪v τ, T τ (v τ)⟫`. -/
lemma hasDerivWithinAt_quad_form {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Set ℝ} {t : ℝ} {v : ℝ → H} {v' : H} {T : ℝ → (H →L[ℝ] H)} {T' : H →L[ℝ] H}
    (hv : HasDerivWithinAt v v' I t) (hT : HasDerivAt T T' t)
    (hT_sym : ∀ x y : H, ⟪x, T t y⟫ = ⟪T t x, y⟫) :
    HasDerivWithinAt (fun τ => ⟪v τ, T τ (v τ)⟫) (2 * ⟪v', T t (v t)⟫ + ⟪v t, T' (v t)⟫) I t := by
  have hTv : HasDerivWithinAt (fun τ => T τ (v τ)) (T' (v t) + T t v') I t :=
    hT.hasDerivWithinAt.clm_apply hv
  have h := hv.inner ℝ hTv
  convert h using 1
  rw [inner_add_right, hT_sym (v t) v', real_inner_comm (T t (v t)) v']
  ring

/-- Operator norm bound for `opDCLM` and `opKCLM`: both are bounded by `C_p * (1 + B) * ellRaw κ`. -/
lemma opDK_opNorm_le_blocks {S : Shear} {c C : ℝ} (hS : GoodShear S c C) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B),
      ‖opDCLM hS hκ hB‖ ≤ C_p * (1 + B) * ellRaw κ ∧
      ‖opKCLM hS hκ hB‖ ≤ C_p * (1 + B) * ellRaw κ := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := pairOp_opNorm_le_blocks hS
  refine ⟨C_p, hCp_pos, fun {κ B} hκ hB => ?_⟩
  have hP := hCp hκ hB
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by have := ellRaw_pos κ; positivity) fun e => ?_
    have h1 := (pairOp κ (opDCLM hS hκ hB) (opKCLM hS hκ hB)).le_opNorm (e, 0)
    rw [pairOp_apply, map_zero, smul_zero, Prod.norm_def, Prod.norm_def, norm_zero,
      max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hκ] at h1
    have h2 : κ * ‖opDCLM hS hκ hB e‖ ≤ κ * (C_p * (1 + B) * ellRaw κ * ‖e‖) :=
      h1.trans (by
        have := mul_le_mul_of_nonneg_right hP (norm_nonneg e)
        linarith)
    exact le_of_mul_le_mul_left h2 hκ
  · refine ContinuousLinearMap.opNorm_le_bound _ (by have := ellRaw_pos κ; positivity) fun f => ?_
    have h1 := (pairOp κ (opDCLM hS hκ hB) (opKCLM hS hκ hB)).le_opNorm (0, f)
    rw [pairOp_apply, map_zero, smul_zero, Prod.norm_def, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
      abs_of_pos hκ] at h1
    have h2 : κ * ‖opKCLM hS hκ hB f‖ ≤ κ * (C_p * (1 + B) * ellRaw κ * ‖f‖) :=
      h1.trans (by
        have := mul_le_mul_of_nonneg_right hP (norm_nonneg f)
        linarith)
    exact le_of_mul_le_mul_left h2 hκ

/-- Continuity of `t ↦ ellRaw (M.κ t)` on `Icc s_a s_b`. -/
lemma continuousOn_ellRaw_κ {s_a s_b cr Cr : ℝ} (M : SmoothMode s_a s_b cr Cr) :
    ContinuousOn (fun t => ellRaw (M.κ t)) (Icc s_a s_b) := by
  unfold ellRaw
  refine continuousOn_const.add (ContinuousOn.sup ?_ continuousOn_const)
  exact (continuousOn_const.div M.κ_cont fun t ht => (M.κ_pos t ht).ne').log fun t ht =>
    ne_of_gt (div_pos one_pos (M.κ_pos t ht))

/-- **Forward stable energy bound (`sqg.tex` §9.1–9.2, zero exponential loss):**
on any interval `[s_a, s_b]` where `0 ≤ S.Delta (M.κ t) (M.B t)`, the natural pair energy
`En(t) = ⟪e(t), D(t) e(t)⟫ + ⟪f(t), K(t) f(t)⟫` is non-increasing up to the source term:
`√(En s) ≤ √(En s_a) + 2 * ∫ t in s_a..s, √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖`. -/
theorem pair_stable_forward_bound {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C) (hCr : 0 ≤ Cr) :
    ∃ C_p : ℝ, 0 < C_p ∧ ∀ {s_a s_b : ℝ} (M : SmoothMode s_a s_b cr Cr),
      (∀ t ∈ Icc s_a s_b, 0 ≤ S.Delta (M.κ t) (M.B t)) →
      ∀ {g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi},
      ContinuousOn g (Icc s_a s_b) →
      ∀ (ef : C(Icc s_a s_b, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)),
      (∀ t : Icc s_a s_b,
        ef t = ef ⟨s_a, left_mem_Icc.2 M.hab.le⟩ + ∫ τ in s_a..(t : ℝ),
          (pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ) (ef (Set.projIcc s_a s_b M.hab.le τ)) + g τ)) →
      ∀ s : Icc s_a s_b,
        let En : Icc s_a s_b → ℝ := fun t =>
          ⟪(ef t).1, opDExt hS M t (ef t).1⟫ + ⟪(ef t).2, opKExt hS M t (ef t).2⟫
        0 ≤ En s ∧
        √(En s) ≤ √(En ⟨s_a, left_mem_Icc.2 M.hab.le⟩) +
          2 * ∫ t in s_a..(s : ℝ), √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := opDK_opNorm_le_blocks hS
  obtain ⟨C_D, C_K, _, _, hdec⟩ := opDK_decreasing_bounds hS hCr
  refine ⟨C_p, hCp_pos, fun {s_a s_b} M hΔ {g} hg_cont ef hmild s => ?_⟩
  let I := Icc s_a s_b
  let proj := Set.projIcc s_a s_b M.hab.le
  let Aop := fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
  have hAop_cont : ContinuousOn Aop I := continuousOn_pairOpExt hS M
  have hd_ef := linear_banach_ode_hasDerivWithinAt M.hab.le (left_mem_Icc.2 M.hab.le) Aop g hAop_cont hg_cont ef hmild
  let e_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).1
  let f_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).2
  let En_r : ℝ → ℝ := fun t => ⟪e_fn t, opDExt hS M t (e_fn t)⟫ + ⟪f_fn t, opKExt hS M t (f_fn t)⟫
  have hD_nn : ∀ t ∈ I, ∀ v, 0 ≤ ⟪v, opDExt hS M t v⟫ := fun t ht v => by
    rw [opDExt_eq hS M ht]
    have h1 := delta_mul_le_inner_opDCLM hS (M.κ_pos t ht) (M.B_nn ht) v
    have h2 : 0 ≤ S.Delta (M.κ t) (M.B t) * (1 + M.B t) * ‖v‖ ^ 2 :=
      mul_nonneg (mul_nonneg (hΔ t ht) (by linarith [M.B_nn ht])) (sq_nonneg _)
    linarith
  have hK_nn : ∀ t ∈ I, ∀ v, 0 ≤ ⟪v, opKExt hS M t v⟫ := fun t ht v => by
    rw [opKExt_eq hS M ht]
    have h1 := (opKCLM_blocks_hilbert hS (M.κ_pos t ht) (M.B_nn ht) v).1
    have h1B : 0 < 1 + M.B t := by linarith [M.B_nn ht]
    have hϑ0 : 0 ≤ vartheta (M.κ t) (M.B t) :=
      le_min zero_le_one (add_nonneg (M.B_nn ht) (mul_nonneg (sq_nonneg _) (ellRaw_pos _).le))
    have hux : ⟪uVec hS, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
      have := abs_real_inner_le_norm (uVec hS) v; rw [uVec_norm, one_mul] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2; rwa [sq_abs] at this
    have hq_nn : 0 ≤ vartheta (M.κ t) (M.B t) * ⟪uVec hS, v⟫ ^ 2 + (‖v‖ ^ 2 - ⟪uVec hS, v⟫ ^ 2) := by
      linarith [mul_nonneg hϑ0 (sq_nonneg ⟪uVec hS, v⟫)]
    have hc_nn : 0 ≤ c * (vartheta (M.κ t) (M.B t) * ⟪uVec hS, v⟫ ^ 2 + (‖v‖ ^ 2 - ⟪uVec hS, v⟫ ^ 2)) :=
      mul_nonneg hS.c_pos.le hq_nn
    rw [le_div_iff₀ h1B] at h1
    nlinarith
  have hEn_nn : ∀ t ∈ I, 0 ≤ En_r t := fun t ht => add_nonneg (hD_nn t ht _) (hK_nn t ht _)
  have hp_s : proj s = s := Set.projIcc_of_mem M.hab.le s.2
  have hp_a : proj s_a = ⟨s_a, left_mem_Icc.2 M.hab.le⟩ := Set.projIcc_of_mem M.hab.le (left_mem_Icc.2 M.hab.le)
  refine ⟨by simpa [En_r, e_fn, f_fn, hp_s] using hEn_nn s s.2, ?_⟩
  let En' : ℝ → ℝ := fun t =>
    -⟪e_fn t, opBe hS M t (e_fn t)⟫ - ⟪f_fn t, opBo hS M t (f_fn t)⟫ +
    2 * ⟪(g t).1, opDExt hS M t (e_fn t)⟫ + 2 * ⟪(g t).2, opKExt hS M t (f_fn t)⟫
  have hdEn : ∀ t ∈ I, HasDerivWithinAt En_r (En' t) I t := fun t ht => by
    have hde : HasDerivWithinAt e_fn (Aop t (ef (proj t)) + g t).1 I t :=
      (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
    have hdf : HasDerivWithinAt f_fn (Aop t (ef (proj t)) + g t).2 I t :=
      (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
    have hDs : ∀ x y, ⟪x, opDExt hS M t y⟫ = ⟪opDExt hS M t x, y⟫ := fun x y => by
      rw [opDExt_eq hS M ht]; exact (opDCLM_isSymmetric hS (M.κ_pos t ht) (M.B_nn ht) x y).symm
    have hKs : ∀ x y, ⟪x, opKExt hS M t y⟫ = ⟪opKExt hS M t x, y⟫ := fun x y => by
      rw [opKExt_eq hS M ht]; exact (opKCLM_isSymmetric hS (M.κ_pos t ht) (M.B_nn ht) x y).symm
    have hd1 := hasDerivWithinAt_quad_form hde (hasDerivAt_opDExt hS M ht) hDs
    have hd2 := hasDerivWithinAt_quad_form hdf (hasDerivAt_opKExt hS M ht) hKs
    have hsum := hd1.add hd2
    convert hsum using 1
    dsimp only [En']
    change _ = 2 * ⟪M.κ t • opKExt hS M t (f_fn t) + (g t).1, opDExt hS M t (e_fn t)⟫ +
      ⟪e_fn t, -(opBe hS M t (e_fn t))⟫ +
      (2 * ⟪(-(M.κ t)) • opDExt hS M t (e_fn t) + (g t).2, opKExt hS M t (f_fn t)⟫ +
      ⟪f_fn t, -(opBo hS M t (f_fn t))⟫)
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
      inner_neg_right, inner_neg_right, real_inner_comm (opDExt hS M t (e_fn t)) (opKExt hS M t (f_fn t))]
    ring
  let f_src : ℝ → ℝ := fun t => 2 * √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖
  have hf_cont : ContinuousOn f_src I :=
    (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.add M.B_cont)).mul
      (continuousOn_ellRaw_κ M)).sqrt).mul hg_cont.norm
  have hf_nn : ∀ t ∈ I, 0 ≤ f_src t := fun t _ => by dsimp [f_src]; positivity
  have hEn'_le : ∀ t ∈ I, En' t ≤ 2 * √(En_r t) * f_src t := fun t ht => by
    have hBe_nn : 0 ≤ ⟪e_fn t, opBe hS M t (e_fn t)⟫ :=
      (hdec (M.κ_pos t ht) (M.B_nn ht) (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (e_fn t)).1.1
    have hBo_nn : 0 ≤ ⟪f_fn t, opBo hS M t (f_fn t)⟫ :=
      (hdec (M.κ_pos t ht) (M.B_nn ht) (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (f_fn t)).2.1
    have hDs : ∀ x y, ⟪opDExt hS M t x, y⟫ = ⟪x, opDExt hS M t y⟫ := fun x y => by
      rw [opDExt_eq hS M ht]; exact opDCLM_isSymmetric hS (M.κ_pos t ht) (M.B_nn ht) x y
    have hKs : ∀ x y, ⟪opKExt hS M t x, y⟫ = ⟪x, opKExt hS M t y⟫ := fun x y => by
      rw [opKExt_eq hS M ht]; exact opKCLM_isSymmetric hS (M.κ_pos t ht) (M.B_nn ht) x y
    have hDK_n := hCp (M.κ_pos t ht) (M.B_nn ht)
    have hDg1 : ⟪(g t).1, opDExt hS M t (g t).1⟫ ≤ C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2 := by
      rw [opDExt_eq hS M ht]
      calc ⟪(g t).1, opDCLM hS (M.κ_pos t ht) (M.B_nn ht) (g t).1⟫
          ≤ ‖(g t).1‖ * ‖opDCLM hS (M.κ_pos t ht) (M.B_nn ht) (g t).1‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖(g t).1‖ * (‖opDCLM hS (M.κ_pos t ht) (M.B_nn ht)‖ * ‖(g t).1‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖opDCLM hS (M.κ_pos t ht) (M.B_nn ht)‖ * ‖(g t).1‖ ^ 2 := by ring
        _ ≤ C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2 :=
            mul_le_mul hDK_n.1 (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2) (sq_nonneg _)
              (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity)
    have hKg2 : ⟪(g t).2, opKExt hS M t (g t).2⟫ ≤ C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2 := by
      rw [opKExt_eq hS M ht]
      calc ⟪(g t).2, opKCLM hS (M.κ_pos t ht) (M.B_nn ht) (g t).2⟫
          ≤ ‖(g t).2‖ * ‖opKCLM hS (M.κ_pos t ht) (M.B_nn ht) (g t).2‖ :=
            (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ ‖(g t).2‖ * (‖opKCLM hS (M.κ_pos t ht) (M.B_nn ht)‖ * ‖(g t).2‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = ‖opKCLM hS (M.κ_pos t ht) (M.B_nn ht)‖ * ‖(g t).2‖ ^ 2 := by ring
        _ ≤ C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2 :=
            mul_le_mul hDK_n.2 (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2) (sq_nonneg _)
              (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity)
    have hcs1 : ⟪(g t).1, opDExt hS M t (e_fn t)⟫ ≤ √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t) := by
      have hsq := symm_pos_cauchy_schwarz (opDExt hS M t) hDs (hD_nn t ht) (g t).1 (e_fn t)
      have hle_rhs : ⟪(g t).1, opDExt hS M t (g t).1⟫ * ⟪e_fn t, opDExt hS M t (e_fn t)⟫ ≤
          (√(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t)) ^ 2 := by
        have h1 : ⟪e_fn t, opDExt hS M t (e_fn t)⟫ ≤ En_r t := by dsimp [En_r]; linarith [hK_nn t ht (f_fn t)]
        calc ⟪(g t).1, opDExt hS M t (g t).1⟫ * ⟪e_fn t, opDExt hS M t (e_fn t)⟫
            ≤ (C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2) * En_r t :=
              mul_le_mul hDg1 h1 (hD_nn t ht _) (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity)
          _ = (√(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_sqrt (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity),
                sq_sqrt (hEn_nn t ht)]
      exact le_of_sq_le_sq (hsq.trans hle_rhs) (by positivity)
    have hcs2 : ⟪(g t).2, opKExt hS M t (f_fn t)⟫ ≤ √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t) := by
      have hsq := symm_pos_cauchy_schwarz (opKExt hS M t) hKs (hK_nn t ht) (g t).2 (f_fn t)
      have hle_rhs : ⟪(g t).2, opKExt hS M t (g t).2⟫ * ⟪f_fn t, opKExt hS M t (f_fn t)⟫ ≤
          (√(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t)) ^ 2 := by
        have h1 : ⟪f_fn t, opKExt hS M t (f_fn t)⟫ ≤ En_r t := by dsimp [En_r]; linarith [hD_nn t ht (e_fn t)]
        calc ⟪(g t).2, opKExt hS M t (g t).2⟫ * ⟪f_fn t, opKExt hS M t (f_fn t)⟫
            ≤ (C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2) * En_r t :=
              mul_le_mul hKg2 h1 (hK_nn t ht _) (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity)
          _ = (√(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_sqrt (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity),
                sq_sqrt (hEn_nn t ht)]
      exact le_of_sq_le_sq (hsq.trans hle_rhs) (by positivity)
    dsimp only [En', f_src]; linarith
  -- Apply `forward_gronwall_ode` with `r ≡ 0` to `y_δ(t) = √(En_r t + δ^2)` and let `δ → 0`
  have hgoal_r : √(En_r s) ≤ √(En_r s_a) + ∫ t in s_a..(s : ℝ), f_src t := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let y : ℝ → ℝ := fun t => √(En_r t + ε ^ 2)
    let y' : ℝ → ℝ := fun t => En' t / (2 * y t)
    have hy_pos : ∀ t ∈ I, 0 < y t := fun t ht => sqrt_pos.2 (add_pos_of_nonneg_of_pos (hEn_nn t ht) (sq_pos_of_pos hε))
    have hsub : Icc s_a (s : ℝ) ⊆ I := Icc_subset_Icc le_rfl s.2.2
    have hdy : ∀ t ∈ Icc s_a (s : ℝ), HasDerivWithinAt y (y' t) (Icc s_a (s : ℝ)) t := fun t ht => by
      have h1 := (((hdEn t (hsub ht)).mono hsub).add_const (ε ^ 2)).sqrt
        (ne_of_gt (add_pos_of_nonneg_of_pos (hEn_nn t (hsub ht)) (sq_pos_of_pos hε)))
      convert h1 using 1
    have hfg := forward_gronwall_ode (r := fun _ => 0) s.2.1 hdy continuousOn_const (hf_cont.mono hsub)
      (fun _ _ => le_rfl) (fun t ht => hf_nn t (hsub ht))
      (fun t ht => by
        dsimp only [y']
        rw [zero_mul, zero_add, div_le_iff₀ (mul_pos two_pos (hy_pos t (hsub ht)))]
        have hsq : √(En_r t) ≤ y t := sqrt_le_sqrt (by linarith [sq_nonneg ε])
        have h1 := hEn'_le t (hsub ht)
        have h2 : 2 * √(En_r t) * f_src t ≤ 2 * y t * f_src t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq two_pos.le) (hf_nn t (hsub ht))
        linarith) s (right_mem_Icc.2 s.2.1)
    rw [intervalIntegral.integral_zero, exp_zero, one_mul] at hfg
    have hsqrt_s : √(En_r s) ≤ y s := sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hy_a : y s_a ≤ √(En_r s_a) + ε := by
      refine (sq_le_sq₀ (hy_pos s_a (left_mem_Icc.2 M.hab.le)).le (add_nonneg (sqrt_nonneg _) hε.le)).1 ?_
      rw [sq_sqrt (add_nonneg (hEn_nn s_a (left_mem_Icc.2 M.hab.le)) (sq_nonneg ε))]
      nlinarith [sq_sqrt (hEn_nn s_a (left_mem_Icc.2 M.hab.le)), sqrt_nonneg (En_r s_a), hε]
    linarith
  have hpull : (∫ t in s_a..(s : ℝ), f_src t) =
      2 * ∫ t in s_a..(s : ℝ), √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by dsimp [f_src]; ring
  rw [hpull] at hgoal_r
  simpa [En_r, e_fn, f_fn, hp_s, hp_a] using hgoal_r

/-- **Two-sided stable energy bound (`sqg.tex` §9.2, `(e:stablelog)`):**
on `[s_a, s_b]` where `0 < S.Delta (M.κ t) (M.B t) < c / 2`, for ANY anchor `s_star ∈ [s_a, s_b]` and
any `s ∈ [s_a, s_b]`:
`√(En s) ≤ exp (∫_{s_a}^{s_b} (C_D * η / Δ + C_K * η) / 2) * (√(En s_star) + 2 ∫_{s_a}^{s_b} √(C_p (1 + B) ellRaw κ) ‖g‖)`. -/
theorem pair_stable_twosided_bound {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C) (hCr : 0 ≤ Cr) :
    ∃ C_p C_D C_K : ℝ, 0 < C_p ∧ 0 ≤ C_D ∧ 0 ≤ C_K ∧
      ∀ {s_a s_b s_star : ℝ} (M : SmoothMode s_a s_b cr Cr) (hss : s_star ∈ Icc s_a s_b),
        (∀ t ∈ Icc s_a s_b, 0 < S.Delta (M.κ t) (M.B t)) →
        ∀ {g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi},
        ContinuousOn g (Icc s_a s_b) →
        ∀ (ef : C(Icc s_a s_b, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)),
        (∀ t : Icc s_a s_b,
          ef t = ef ⟨s_star, hss⟩ + ∫ τ in s_star..(t : ℝ),
            (pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ) (ef (Set.projIcc s_a s_b M.hab.le τ)) + g τ)) →
        ∀ s : Icc s_a s_b,
          let En : Icc s_a s_b → ℝ := fun t =>
            ⟪(ef t).1, opDExt hS M t (ef t).1⟫ + ⟪(ef t).2, opKExt hS M t (ef t).2⟫
          0 ≤ En s ∧
          √(En s) ≤ exp (∫ t in s_a..s_b, (C_D * M.η t / S.Delta (M.κ t) (M.B t) + C_K * M.η t) / 2) *
            (√(En ⟨s_star, hss⟩) + 2 * ∫ t in s_a..s_b, √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖) := by
  obtain ⟨C_p, hCp_pos, hCp⟩ := opDK_opNorm_le_blocks hS
  obtain ⟨C_D, C_K, hCD_nn, hCK_nn, hdec⟩ := opDK_decreasing_bounds hS hCr
  refine ⟨C_p, C_D, C_K, hCp_pos, hCD_nn, hCK_nn, fun {s_a s_b s_star} M hss hΔ {g} hg_cont ef hmild s => ?_⟩
  let I := Icc s_a s_b
  let proj := Set.projIcc s_a s_b M.hab.le
  let Aop := fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
  have hAop_cont : ContinuousOn Aop I := continuousOn_pairOpExt hS M
  have hd_ef := linear_banach_ode_hasDerivWithinAt M.hab.le hss Aop g hAop_cont hg_cont ef hmild
  let e_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).1
  let f_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).2
  let En_r : ℝ → ℝ := fun t => ⟪e_fn t, opDExt hS M t (e_fn t)⟫ + ⟪f_fn t, opKExt hS M t (f_fn t)⟫
  have hD_nn : ∀ t ∈ I, ∀ v, 0 ≤ ⟪v, opDExt hS M t v⟫ := fun t ht v => by
    rw [opDExt_eq hS M ht]
    have h1 := delta_mul_le_inner_opDCLM hS (M.κ_pos t ht) (M.B_nn ht) v
    have h2 : 0 ≤ S.Delta (M.κ t) (M.B t) * (1 + M.B t) * ‖v‖ ^ 2 :=
      mul_nonneg (mul_nonneg (hΔ t ht).le (by linarith [M.B_nn ht])) (sq_nonneg _)
    linarith
  have hK_nn : ∀ t ∈ I, ∀ v, 0 ≤ ⟪v, opKExt hS M t v⟫ := fun t ht v => by
    rw [opKExt_eq hS M ht]
    have h1 := (opKCLM_blocks_hilbert hS (M.κ_pos t ht) (M.B_nn ht) v).1
    have h1B : 0 < 1 + M.B t := by linarith [M.B_nn ht]
    have hϑ0 : 0 ≤ vartheta (M.κ t) (M.B t) :=
      le_min zero_le_one (add_nonneg (M.B_nn ht) (mul_nonneg (sq_nonneg _) (ellRaw_pos _).le))
    have hux : ⟪uVec hS, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
      have := abs_real_inner_le_norm (uVec hS) v; rw [uVec_norm, one_mul] at this
      have := pow_le_pow_left₀ (abs_nonneg _) this 2; rwa [sq_abs] at this
    have hq_nn : 0 ≤ vartheta (M.κ t) (M.B t) * ⟪uVec hS, v⟫ ^ 2 + (‖v‖ ^ 2 - ⟪uVec hS, v⟫ ^ 2) := by
      linarith [mul_nonneg hϑ0 (sq_nonneg ⟪uVec hS, v⟫)]
    have hc_nn : 0 ≤ c * (vartheta (M.κ t) (M.B t) * ⟪uVec hS, v⟫ ^ 2 + (‖v‖ ^ 2 - ⟪uVec hS, v⟫ ^ 2)) :=
      mul_nonneg hS.c_pos.le hq_nn
    rw [le_div_iff₀ h1B] at h1
    nlinarith
  have hEn_nn : ∀ t ∈ I, 0 ≤ En_r t := fun t ht => add_nonneg (hD_nn t ht _) (hK_nn t ht _)
  have hp_s : proj s = s := Set.projIcc_of_mem M.hab.le s.2
  have hp_star : proj s_star = ⟨s_star, hss⟩ := Set.projIcc_of_mem M.hab.le hss
  refine ⟨by simpa [En_r, e_fn, f_fn, hp_s] using hEn_nn s s.2, ?_⟩
  let En' : ℝ → ℝ := fun t =>
    -⟪e_fn t, opBe hS M t (e_fn t)⟫ - ⟪f_fn t, opBo hS M t (f_fn t)⟫ +
    2 * ⟪(g t).1, opDExt hS M t (e_fn t)⟫ + 2 * ⟪(g t).2, opKExt hS M t (f_fn t)⟫
  have hdEn : ∀ t ∈ I, HasDerivWithinAt En_r (En' t) I t := fun t ht => by
    have hde : HasDerivWithinAt e_fn (Aop t (ef (proj t)) + g t).1 I t :=
      (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
    have hdf : HasDerivWithinAt f_fn (Aop t (ef (proj t)) + g t).2 I t :=
      (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
    have hDs : ∀ x y, ⟪x, opDExt hS M t y⟫ = ⟪opDExt hS M t x, y⟫ := fun x y => by
      rw [opDExt_eq hS M ht]; exact (opDCLM_isSymmetric hS (M.κ_pos t ht) (M.B_nn ht) x y).symm
    have hKs : ∀ x y, ⟪x, opKExt hS M t y⟫ = ⟪opKExt hS M t x, y⟫ := fun x y => by
      rw [opKExt_eq hS M ht]; exact (opKCLM_isSymmetric hS (M.κ_pos t ht) (M.B_nn ht) x y).symm
    have hsum := (hasDerivWithinAt_quad_form hde (hasDerivAt_opDExt hS M ht) hDs).add
      (hasDerivWithinAt_quad_form hdf (hasDerivAt_opKExt hS M ht) hKs)
    convert hsum using 1
    dsimp only [En']
    change _ = 2 * ⟪M.κ t • opKExt hS M t (f_fn t) + (g t).1, opDExt hS M t (e_fn t)⟫ +
      ⟪e_fn t, -(opBe hS M t (e_fn t))⟫ +
      (2 * ⟪(-(M.κ t)) • opDExt hS M t (e_fn t) + (g t).2, opKExt hS M t (f_fn t)⟫ +
      ⟪f_fn t, -(opBo hS M t (f_fn t))⟫)
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
      inner_neg_right, inner_neg_right, real_inner_comm (opDExt hS M t (e_fn t)) (opKExt hS M t (f_fn t))]
    ring
  let r : ℝ → ℝ := fun t => (C_D * M.η t / S.Delta (M.κ t) (M.B t) + C_K * M.η t) / 2
  let f_src : ℝ → ℝ := fun t => 2 * √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖
  have hΔ_cont : ContinuousOn (fun t => S.Delta (M.κ t) (M.B t)) I := by
    have h1 : ContinuousOn (fun t => S.Delta (M.κExt t) (M.BExt t)) I := fun t ht =>
      (continuousAt_deltaExt hS M ht).continuousWithinAt
    exact h1.congr fun t ht => by dsimp only; rw [M.κExt_eq ht, M.BExt_eq ht]
  have hr_cont : ContinuousOn r I :=
    (((continuousOn_const.mul M.η_cont).div hΔ_cont fun t ht => (hΔ t ht).ne').add
      (continuousOn_const.mul M.η_cont)).div_const 2
  have hf_cont : ContinuousOn f_src I :=
    (continuousOn_const.mul ((continuousOn_const.mul (continuousOn_const.add M.B_cont)).mul
      (continuousOn_ellRaw_κ M)).sqrt).mul hg_cont.norm
  have hr_nn : ∀ t ∈ I, 0 ≤ r t := fun t ht => by
    have := hΔ t ht; have := (M.η_pos t ht).le; dsimp [r]; positivity
  have hf_nn : ∀ t ∈ I, 0 ≤ f_src t := fun t _ => by dsimp [f_src]; positivity
  have hbd : ∀ t ∈ I, |En' t| ≤ 2 * r t * En_r t + 2 * √(En_r t) * f_src t := fun t ht => by
    have hBe := (hdec (M.κ_pos t ht) (M.B_nn ht) (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (e_fn t)).1
    have hBo := (hdec (M.κ_pos t ht) (M.B_nn ht) (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (f_fn t)).2
    have hBe_le : ⟪e_fn t, opBe hS M t (e_fn t)⟫ ≤ (C_D * M.η t / S.Delta (M.κ t) (M.B t)) * ⟪e_fn t, opDExt hS M t (e_fn t)⟫ := by
      have hDlo := delta_mul_le_inner_opDCLM hS (M.κ_pos t ht) (M.B_nn ht) (e_fn t)
      rw [opDExt_eq hS M ht]
      have hΔp := hΔ t ht
      rw [div_mul_eq_mul_div, le_div_iff₀ hΔp]
      have hmul : C_D * M.η t * (1 + M.B t) * ‖e_fn t‖ ^ 2 * S.Delta (M.κ t) (M.B t) =
          (C_D * M.η t) * (S.Delta (M.κ t) (M.B t) * (1 + M.B t) * ‖e_fn t‖ ^ 2) := by ring
      calc ⟪e_fn t, opBe hS M t (e_fn t)⟫ * S.Delta (M.κ t) (M.B t)
          ≤ (C_D * M.η t * (1 + M.B t) * ‖e_fn t‖ ^ 2) * S.Delta (M.κ t) (M.B t) :=
            mul_le_mul_of_nonneg_right hBe.2 hΔp.le
        _ = (C_D * M.η t) * (S.Delta (M.κ t) (M.B t) * (1 + M.B t) * ‖e_fn t‖ ^ 2) := hmul
        _ ≤ (C_D * M.η t) * ⟪e_fn t, opDCLM hS (M.κ_pos t ht) (M.B_nn ht) (e_fn t)⟫ :=
            mul_le_mul_of_nonneg_left hDlo (mul_nonneg hCD_nn (M.η_pos t ht).le)
    have hBo_le : ⟪f_fn t, opBo hS M t (f_fn t)⟫ ≤ C_K * M.η t * ⟪f_fn t, opKExt hS M t (f_fn t)⟫ := by
      rw [opKExt_eq hS M ht]; exact hBo.2
    have hB_sum : |(-⟪e_fn t, opBe hS M t (e_fn t)⟫) - ⟪f_fn t, opBo hS M t (f_fn t)⟫| ≤ 2 * r t * En_r t := by
      have hBe_nn : 0 ≤ ⟪e_fn t, opBe hS M t (e_fn t)⟫ := hBe.1
      have hBo_nn : 0 ≤ ⟪f_fn t, opBo hS M t (f_fn t)⟫ := hBo.1
      rw [show (-⟪e_fn t, opBe hS M t (e_fn t)⟫) - ⟪f_fn t, opBo hS M t (f_fn t)⟫ =
        -(⟪e_fn t, opBe hS M t (e_fn t)⟫ + ⟪f_fn t, opBo hS M t (f_fn t)⟫) by ring,
        abs_neg, abs_of_nonneg (add_nonneg hBe_nn hBo_nn)]
      have h1 : ⟪e_fn t, opDExt hS M t (e_fn t)⟫ ≤ En_r t := by dsimp [En_r]; linarith [hK_nn t ht (f_fn t)]
      have h2 : ⟪f_fn t, opKExt hS M t (f_fn t)⟫ ≤ En_r t := by dsimp [En_r]; linarith [hD_nn t ht (e_fn t)]
      have h3 : (C_D * M.η t / S.Delta (M.κ t) (M.B t)) * ⟪e_fn t, opDExt hS M t (e_fn t)⟫ ≤
          (C_D * M.η t / S.Delta (M.κ t) (M.B t)) * En_r t :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg (mul_nonneg hCD_nn (M.η_pos t ht).le) (hΔ t ht).le)
      have h4 : C_K * M.η t * ⟪f_fn t, opKExt hS M t (f_fn t)⟫ ≤ C_K * M.η t * En_r t :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hCK_nn (M.η_pos t ht).le)
      dsimp only [r]; linarith
    have hDs : ∀ x y, ⟪opDExt hS M t x, y⟫ = ⟪x, opDExt hS M t y⟫ := fun x y => by
      rw [opDExt_eq hS M ht]; exact opDCLM_isSymmetric hS (M.κ_pos t ht) (M.B_nn ht) x y
    have hKs : ∀ x y, ⟪opKExt hS M t x, y⟫ = ⟪x, opKExt hS M t y⟫ := fun x y => by
      rw [opKExt_eq hS M ht]; exact opKCLM_isSymmetric hS (M.κ_pos t ht) (M.B_nn ht) x y
    have hDK_n := hCp (M.κ_pos t ht) (M.B_nn ht)
    have hcs1 : |⟪(g t).1, opDExt hS M t (e_fn t)⟫| ≤ √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t) := by
      have hsq := symm_pos_cauchy_schwarz (opDExt hS M t) hDs (hD_nn t ht) (g t).1 (e_fn t)
      have hDg1 : ⟪(g t).1, opDExt hS M t (g t).1⟫ ≤ C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2 := by
        rw [opDExt_eq hS M ht]
        calc ⟪(g t).1, opDCLM hS (M.κ_pos t ht) (M.B_nn ht) (g t).1⟫
            ≤ ‖(g t).1‖ * ‖opDCLM hS (M.κ_pos t ht) (M.B_nn ht) (g t).1‖ :=
              (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ ‖(g t).1‖ * (‖opDCLM hS (M.κ_pos t ht) (M.B_nn ht)‖ * ‖(g t).1‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖opDCLM hS (M.κ_pos t ht) (M.B_nn ht)‖ * ‖(g t).1‖ ^ 2 := by ring
          _ ≤ C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2 :=
              mul_le_mul hDK_n.1 (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2) (sq_nonneg _)
                (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity)
      have hle_rhs : ⟪(g t).1, opDExt hS M t (g t).1⟫ * ⟪e_fn t, opDExt hS M t (e_fn t)⟫ ≤
          (√(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t)) ^ 2 := by
        have h1 : ⟪e_fn t, opDExt hS M t (e_fn t)⟫ ≤ En_r t := by dsimp [En_r]; linarith [hK_nn t ht (f_fn t)]
        calc ⟪(g t).1, opDExt hS M t (g t).1⟫ * ⟪e_fn t, opDExt hS M t (e_fn t)⟫
            ≤ (C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2) * En_r t :=
              mul_le_mul hDg1 h1 (hD_nn t ht _) (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity)
          _ = (√(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_sqrt (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity),
                sq_sqrt (hEn_nn t ht)]
      rw [← sq_abs] at hsq
      exact le_of_sq_le_sq (hsq.trans hle_rhs) (by positivity)
    have hcs2 : |⟪(g t).2, opKExt hS M t (f_fn t)⟫| ≤ √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t) := by
      have hsq := symm_pos_cauchy_schwarz (opKExt hS M t) hKs (hK_nn t ht) (g t).2 (f_fn t)
      have hKg2 : ⟪(g t).2, opKExt hS M t (g t).2⟫ ≤ C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2 := by
        rw [opKExt_eq hS M ht]
        calc ⟪(g t).2, opKCLM hS (M.κ_pos t ht) (M.B_nn ht) (g t).2⟫
            ≤ ‖(g t).2‖ * ‖opKCLM hS (M.κ_pos t ht) (M.B_nn ht) (g t).2‖ :=
              (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ ‖(g t).2‖ * (‖opKCLM hS (M.κ_pos t ht) (M.B_nn ht)‖ * ‖(g t).2‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖opKCLM hS (M.κ_pos t ht) (M.B_nn ht)‖ * ‖(g t).2‖ ^ 2 := by ring
          _ ≤ C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2 :=
              mul_le_mul hDK_n.2 (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2) (sq_nonneg _)
                (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity)
      have hle_rhs : ⟪(g t).2, opKExt hS M t (g t).2⟫ * ⟪f_fn t, opKExt hS M t (f_fn t)⟫ ≤
          (√(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t)) ^ 2 := by
        have h1 : ⟪f_fn t, opKExt hS M t (f_fn t)⟫ ≤ En_r t := by dsimp [En_r]; linarith [hD_nn t ht (e_fn t)]
        calc ⟪(g t).2, opKExt hS M t (g t).2⟫ * ⟪f_fn t, opKExt hS M t (f_fn t)⟫
            ≤ (C_p * (1 + M.B t) * ellRaw (M.κ t) * ‖g t‖ ^ 2) * En_r t :=
              mul_le_mul hKg2 h1 (hK_nn t ht _) (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity)
          _ = (√(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ * √(En_r t)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_sqrt (by have := M.B_nn ht; have := ellRaw_pos (M.κ t); positivity),
                sq_sqrt (hEn_nn t ht)]
      rw [← sq_abs] at hsq
      exact le_of_sq_le_sq (hsq.trans hle_rhs) (by positivity)
    dsimp only [En', f_src]
    have htri1 := abs_add_le ((-⟪e_fn t, opBe hS M t (e_fn t)⟫ - ⟪f_fn t, opBo hS M t (f_fn t)⟫) +
      2 * ⟪(g t).1, opDExt hS M t (e_fn t)⟫) (2 * ⟪(g t).2, opKExt hS M t (f_fn t)⟫)
    have htri2 := abs_add_le (-⟪e_fn t, opBe hS M t (e_fn t)⟫ - ⟪f_fn t, opBo hS M t (f_fn t)⟫)
      (2 * ⟪(g t).1, opDExt hS M t (e_fn t)⟫)
    rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at htri1 htri2
    linarith
  have hgron := two_sided_sqrt_gronwall hss s.2 hEn_nn hdEn hr_cont hf_cont hr_nn hf_nn hbd
  have hpull : (∫ t in s_a..s_b, f_src t) =
      2 * ∫ t in s_a..s_b, √(C_p * (1 + M.B t) * ellRaw (M.κ t)) * ‖g t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by dsimp [f_src]; ring
  rw [hpull] at hgron
  have h1 : En_r s = ⟪(ef s).1, opDExt hS M s (ef s).1⟫ + ⟪(ef s).2, opKExt hS M s (ef s).2⟫ := by
    dsimp [En_r, e_fn, f_fn]; rw [hp_s]
  have h2 : En_r s_star =
      ⟪(ef ⟨s_star, hss⟩).1, opDExt hS M s_star (ef ⟨s_star, hss⟩).1⟫ +
      ⟪(ef ⟨s_star, hss⟩).2, opKExt hS M s_star (ef ⟨s_star, hss⟩).2⟫ := by
    dsimp [En_r, e_fn, f_fn]; rw [hp_star]
  rw [h1, h2] at hgron
  exact hgron

/-- Named rank-one spectral projection path for the crossing layer (prevents `whnf` expansion). -/
private def crossingPi0 {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) (t : ℝ) :
    L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  let Δ := S.Delta (M.κExt t) (M.BExt t)
  let e := SchurSpectral.schurMode (uVec hS) (opH0Ext hS M t - Δ • ContinuousLinearMap.id ℝ _)
  rankOneProj (‖e‖⁻¹ • e)

/-- Named modified crossing operator `D_mod(t) = D(t) + (1 + B(t))(ε - Δ(t)) Π₀(t)`. -/
private def crossingDmod {S : Shear} {c C s_a s_b cr Cr : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) (ε t : ℝ) :
    L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
  opDExt hS M t + ((1 + M.BExt t) * (ε - S.Delta (M.κExt t) (M.BExt t))) • crossingPi0 hS M t

/-- Pointwise symmetry, coercivity, and upper bound for `crossingDmod`. -/
private lemma crossingDmod_props {S : Shear} {c C s_a s_b cr Cr ε : ℝ} (hS : GoodShear S c C)
    (M : SmoothMode s_a s_b cr Cr) {t : ℝ} (ht : t ∈ Icc s_a s_b)
    (hε_pos : 0 < ε) (hε_le : ε ≤ deltaThresh S c)
    (hΔ_bd : |S.Delta (M.κ t) (M.B t)| ≤ ε)
    (hPi_id : ∀ x, crossingPi0 hS M t (crossingPi0 hS M t x) = crossingPi0 hS M t x)
    (hPi_sym : ∀ x y, ⟪crossingPi0 hS M t x, y⟫ = ⟪x, crossingPi0 hS M t y⟫)
    (hPi_eig : ∀ x, opH0Ext hS M t (crossingPi0 hS M t x) =
      S.Delta (M.κExt t) (M.BExt t) • crossingPi0 hS M t x)
    (hPi_gap : ∀ v, crossingPi0 hS M t v = 0 → c * ‖v‖ ^ 2 ≤ ⟪v, opH0Ext hS M t v⟫) :
    (∀ x y, ⟪x, crossingDmod hS M ε t y⟫ = ⟪crossingDmod hS M ε t x, y⟫) ∧
    ∀ v : L2Eplus S.P.lo S.P.hi,
      ε * (1 + M.B t) * ‖v‖ ^ 2 ≤ ⟪v, crossingDmod hS M ε t v⟫ ∧
      ε * (1 + M.B t) * ‖crossingPi0 hS M t v‖ ^ 2 ≤ ⟪v, crossingDmod hS M ε t v⟫ ∧
      ⟪v, crossingDmod hS M ε t v⟫ ≤ (max C 0 + 2 * deltaThresh S c) * (1 + M.B t) * ‖v‖ ^ 2 := by
  have hc := hS.c_pos
  have hδ₀_le : deltaThresh S c ≤ c / 4 := min_le_left _ _
  have hκt := M.κ_pos t ht
  have hBt := M.B_nn ht
  have h1B : 0 < 1 + M.B t := by linarith
  have hΔeq : S.Delta (M.κExt t) (M.BExt t) = S.Delta (M.κ t) (M.B t) := by
    rw [M.κExt_eq ht, M.BExt_eq ht]
  constructor
  · intro x y
    change ⟪x, opDExt hS M t y + ((1 + M.BExt t) * (ε - S.Delta (M.κExt t) (M.BExt t))) • crossingPi0 hS M t y⟫ =
      ⟪opDExt hS M t x + ((1 + M.BExt t) * (ε - S.Delta (M.κExt t) (M.BExt t))) • crossingPi0 hS M t x, y⟫
    rw [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, conj_trivial]
    have hDs : ⟪x, opDExt hS M t y⟫ = ⟪opDExt hS M t x, y⟫ := by
      rw [opDExt_eq hS M ht]; exact (opDCLM_isSymmetric hS hκt hBt x y).symm
    rw [hDs, (hPi_sym x y).symm]
  · intro v
    set v₀ := crossingPi0 hS M t v
    set v₁ := v - v₀
    have hv_eq : v = v₀ + v₁ := by simp [v₁]
    have hv₁_ker : crossingPi0 hS M t v₁ = 0 := by
      rw [show v₁ = v - crossingPi0 hS M t v from rfl, map_sub, hPi_id v, sub_self]
    have horth : ⟪v₀, v₁⟫ = 0 := by
      calc ⟪v₀, v₁⟫ = ⟪crossingPi0 hS M t v, v₁⟫ := rfl
        _ = ⟪v, crossingPi0 hS M t v₁⟫ := hPi_sym v v₁
        _ = 0 := by rw [hv₁_ker, inner_zero_right]
    have hpyth : ‖v‖ ^ 2 = ‖v₀‖ ^ 2 + ‖v₁‖ ^ 2 := by
      rw [hv_eq, norm_add_sq_real, horth]; ring
    have hD_eq_H0 : ∀ x, opDExt hS M t x = (1 + M.B t) • opH0Ext hS M t x := fun x => by
      change opDExt hS M t x = (1 + M.B t) • ((1 + M.BExt t)⁻¹ • opDExt hS M t x)
      rw [M.BExt_eq ht, smul_smul, mul_inv_cancel₀ h1B.ne', one_smul]
    have hDv0 : opDExt hS M t v₀ = ((1 + M.B t) * S.Delta (M.κExt t) (M.BExt t)) • v₀ := by
      rw [hD_eq_H0, hPi_eig v, smul_smul]
    have hD_cross : ⟪v₀, opDExt hS M t v₁⟫ = 0 := by
      have hDs : ⟪v₀, opDExt hS M t v₁⟫ = ⟪opDExt hS M t v₀, v₁⟫ := by
        rw [opDExt_eq hS M ht]; exact (opDCLM_isSymmetric hS hκt hBt v₀ v₁).symm
      rw [hDs, hDv0, inner_smul_left, conj_trivial, horth, mul_zero]
    have hD_cross2 : ⟪v₁, opDExt hS M t v₀⟫ = 0 := by
      rw [hDv0, inner_smul_right, real_inner_comm v₀ v₁, horth, mul_zero]
    have hD_split : ⟪v, crossingDmod hS M ε t v⟫ = ε * (1 + M.B t) * ‖v₀‖ ^ 2 + ⟪v₁, opDExt hS M t v₁⟫ := by
      have hDmv : crossingDmod hS M ε t v =
          opDExt hS M t v₀ + opDExt hS M t v₁ + ((1 + M.B t) * (ε - S.Delta (M.κExt t) (M.BExt t))) • v₀ := by
        change opDExt hS M t v + ((1 + M.BExt t) * (ε - S.Delta (M.κExt t) (M.BExt t))) • v₀ = _
        rw [M.BExt_eq ht]; nth_rw 1 [hv_eq]; rw [map_add]
      rw [hDmv]; nth_rw 1 [hv_eq]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        hD_cross, hD_cross2, hDv0, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_comm v₀ v₁, horth, real_inner_self_eq_norm_sq]
      ring
    have hv1_lo : c * (1 + M.B t) * ‖v₁‖ ^ 2 ≤ ⟪v₁, opDExt hS M t v₁⟫ := by
      rw [hD_eq_H0, inner_smul_right]
      have := hPi_gap v₁ hv₁_ker; nlinarith
    have hε_lt_c : ε ≤ c := hε_le.trans (hδ₀_le.trans (by linarith))
    have hlo_v : ε * (1 + M.B t) * ‖v‖ ^ 2 ≤ ⟪v, crossingDmod hS M ε t v⟫ := by
      rw [hD_split, hpyth]
      have : ε * (1 + M.B t) * ‖v₁‖ ^ 2 ≤ c * (1 + M.B t) * ‖v₁‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hε_lt_c h1B.le) (sq_nonneg _)
      linarith
    have hlo_v0 : ε * (1 + M.B t) * ‖v₀‖ ^ 2 ≤ ⟪v, crossingDmod hS M ε t v⟫ := by
      rw [hD_split]; have : 0 ≤ c * (1 + M.B t) * ‖v₁‖ ^ 2 := by positivity
      linarith
    have hH0_up : ⟪v, opDExt hS M t v⟫ ≤ max C 0 * (1 + M.B t) * ‖v‖ ^ 2 := by
      rw [opDExt_eq hS M ht]
      have h1 := (opDCLM_blocks_hilbert hS hκt hBt).1 v v
      have hms_nn : 0 ≤ S.mstar (M.κ t) (M.B t) := by
        unfold Shear.mstar; have := (shear_normSqφ_pos hS).le; have := le_max_right (log (1 / M.κ t)) 0; positivity
      have htri := (abs_le.1 h1).2
      rw [real_inner_comm (uVec hS) v] at htri
      have hms_prod_nn : 0 ≤ S.mstar (M.κ t) (M.B t) * ⟪uVec hS, v⟫ * ⟪uVec hS, v⟫ := by
        rw [mul_assoc, ← sq]; exact mul_nonneg hms_nn (sq_nonneg _)
      have hC_le : C * ‖v‖ * ‖v‖ ≤ max C 0 * ‖v‖ ^ 2 := by
        rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      have hdiv_le : ⟪v, opDCLM hS hκt hBt v⟫ / (1 + M.B t) ≤ max C 0 * ‖v‖ ^ 2 := by linarith
      rw [div_le_iff₀ h1B] at hdiv_le; linarith
    have hup_v : ⟪v, crossingDmod hS M ε t v⟫ ≤ (max C 0 + 2 * deltaThresh S c) * (1 + M.B t) * ‖v‖ ^ 2 := by
      change ⟪v, opDExt hS M t v + ((1 + M.BExt t) * (ε - S.Delta (M.κExt t) (M.BExt t))) • v₀⟫ ≤ _
      rw [inner_add_right, inner_smul_right]
      have hv0_ip : ⟪v, v₀⟫ = ‖v₀‖ ^ 2 := by
        calc ⟪v, v₀⟫ = ⟪v₀ + v₁, v₀⟫ := by rw [hv_eq]
          _ = ⟪v₀, v₀⟫ + ⟪v₁, v₀⟫ := inner_add_left _ _ _
          _ = ‖v₀‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, real_inner_comm v₀ v₁, horth, add_zero]
      rw [hv0_ip]
      have hεΔ : ε - S.Delta (M.κExt t) (M.BExt t) ≤ 2 * deltaThresh S c := by
        rw [hΔeq]; have := (abs_le.1 hΔ_bd).1; linarith
      have hv0_le : ‖v₀‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith [hpyth, sq_nonneg ‖v₁‖]
      have hterm2 : (1 + M.BExt t) * (ε - S.Delta (M.κExt t) (M.BExt t)) * ‖v₀‖ ^ 2 ≤
          2 * deltaThresh S c * (1 + M.B t) * ‖v‖ ^ 2 := by
        rw [M.BExt_eq ht]
        have hεΔ' : ε - S.Delta (M.κExt t) (M.B t) ≤ 2 * deltaThresh S c := by
          rw [M.κExt_eq ht]; have := (abs_le.1 hΔ_bd).1; linarith
        calc (1 + M.B t) * (ε - S.Delta (M.κExt t) (M.B t)) * ‖v₀‖ ^ 2
            ≤ (1 + M.B t) * (2 * deltaThresh S c) * ‖v₀‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεΔ' h1B.le) (sq_nonneg _)
          _ = 2 * deltaThresh S c * (1 + M.B t) * ‖v₀‖ ^ 2 := by ring
          _ ≤ 2 * deltaThresh S c * (1 + M.B t) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hv0_le (by have := deltaThresh_pos hS; positivity)
      calc ⟪v, opDExt hS M t v⟫ + (1 + M.BExt t) * (ε - S.Delta (M.κExt t) (M.BExt t)) * ‖v₀‖ ^ 2
          ≤ max C 0 * (1 + M.B t) * ‖v‖ ^ 2 + 2 * deltaThresh S c * (1 + M.B t) * ‖v‖ ^ 2 :=
            add_le_add hH0_up hterm2
        _ = (max C 0 + 2 * deltaThresh S c) * (1 + M.B t) * ‖v‖ ^ 2 := by ring
    exact ⟨hlo_v, hlo_v0, hup_v⟩

/-- **Two-sided modified crossing-layer energy bound (`sqg.tex` §9.2, `(e:crossing)`):**
on `[s_a, s_b]` where `|S.Delta (M.κ t) (M.B t)| ≤ ε` with `0 < ε ≤ deltaThresh S c`, for ANY anchor
`s_star ∈ [s_a, s_b]` and any `s ∈ [s_a, s_b]`, letting
`R_c := C_r * ∫_{s_a}^{s_b} (η/ε + η + κ(1 + B)√ε)`:
`√(1 + B s) * ‖ef s‖ ≤ (C_m / √ε) * exp R_c * (√(1 + B s_star) * ‖ef s_star‖ + ∫_{s_a}^{s_b} √(1 + B t) * ‖g t‖)`.
Notice that when `ε = C₀ T_c^{-2/3}` (`Crossing.crossing_layer_integrals`), `R_c = O(1)`! -/
theorem pair_crossing_bound {S : Shear} {c C cr Cr : ℝ} (hS : GoodShear S c C)
    (hcr : 0 < cr) (hCr : 0 ≤ Cr) :
    ∃ C_r C_m : ℝ, 0 < C_r ∧ 0 < C_m ∧
      ∀ {s_a s_b s_star ε : ℝ} (M : SmoothMode s_a s_b cr Cr) (hss : s_star ∈ Icc s_a s_b),
        0 < ε → ε ≤ deltaThresh S c →
        (∀ t ∈ Icc s_a s_b, |S.Delta (M.κ t) (M.B t)| ≤ ε) →
        ∀ {g : ℝ → L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi},
        ContinuousOn g (Icc s_a s_b) →
        ∀ (ef : C(Icc s_a s_b, L2Eplus S.P.lo S.P.hi × L2Eplus S.P.lo S.P.hi)),
        (∀ t : Icc s_a s_b,
          ef t = ef ⟨s_star, hss⟩ + ∫ τ in s_star..(t : ℝ),
            (pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ) (ef (Set.projIcc s_a s_b M.hab.le τ)) + g τ)) →
        ∀ s : Icc s_a s_b,
          √(1 + M.B s) * ‖ef s‖ ≤
            (C_m / √ε) * exp (C_r * ∫ t in s_a..s_b, (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε)) *
              (√(1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖ + ∫ t in s_a..s_b, √(1 + M.B t) * ‖g t‖) := by
  have hδ₀_pos : 0 < deltaThresh S c := deltaThresh_pos hS
  obtain ⟨c_tr, C_d, C_proj, _, hCd_pos, hCproj_pos, hcross⟩ := crossing_proj_and_delta_deriv hS hcr hCr
  obtain ⟨C_D, C_K, hCD_nn, hCK_nn, hdec⟩ := opDK_decreasing_bounds hS hCr
  obtain ⟨K₀, c₁, C₁, c₂, C₂, _, _, _, hc₂, hC₂, hparam⟩ := transverse_param_bounds hS
  set C_up : ℝ := max C 0 + C₂ + 2 * deltaThresh S c + 1
  have hCup_pos : 0 < C_up := by positivity
  set C_r : ℝ := (C_D + 2 * Cr * deltaThresh S c + C_d) + (C_K + 2 * C_proj) + 2 * √C₂ + 1
  have hCr_pos : 0 < C_r := by positivity
  set C_m : ℝ := 2 * √(C_up * (1 + deltaThresh S c) / min 1 c₂)
  have hCm_pos : 0 < C_m := by have := lt_min zero_lt_one hc₂; positivity
  refine ⟨C_r, C_m, hCr_pos, hCm_pos, fun {s_a s_b s_star ε} M hss hε_pos hε_le hΔ_bd {g} hg_cont ef hmild s => ?_⟩
  let I := Icc s_a s_b
  let proj := Set.projIcc s_a s_b M.hab.le
  let Aop := fun τ => pairOp (M.κ τ) (opDExt hS M τ) (opKExt hS M τ)
  have hAop_cont : ContinuousOn Aop I := continuousOn_pairOpExt hS M
  have hd_ef := linear_banach_ode_hasDerivWithinAt M.hab.le hss Aop g hAop_cont hg_cont ef hmild
  let e_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).1
  let f_fn : ℝ → L2Eplus S.P.lo S.P.hi := fun t => (ef (proj t)).2
  let ΔExt : ℝ → ℝ := fun t => S.Delta (M.κExt t) (M.BExt t)
  let E_mod : ℝ → ℝ := fun t => ⟪f_fn t, opKExt hS M t (f_fn t)⟫ + ⟪e_fn t, crossingDmod hS M ε t (e_fn t)⟫
  have hD_props : ∀ t ∈ I,
      (∀ x y, ⟪x, crossingDmod hS M ε t y⟫ = ⟪crossingDmod hS M ε t x, y⟫) ∧
      ∀ v : L2Eplus S.P.lo S.P.hi,
        ε * (1 + M.B t) * ‖v‖ ^ 2 ≤ ⟪v, crossingDmod hS M ε t v⟫ ∧
        ε * (1 + M.B t) * ‖crossingPi0 hS M t v‖ ^ 2 ≤ ⟪v, crossingDmod hS M ε t v⟫ ∧
        ⟪v, crossingDmod hS M ε t v⟫ ≤ (max C 0 + 2 * deltaThresh S c) * (1 + M.B t) * ‖v‖ ^ 2 := fun t ht => by
    have hcr_t := hcross M ht ((hΔ_bd t ht).trans hε_le)
    exact crossingDmod_props hS M ht hε_pos hε_le (hΔ_bd t ht)
      hcr_t.2.2.1 hcr_t.2.2.2.1 hcr_t.2.2.2.2.1 hcr_t.2.2.2.2.2
  have hE_nn : ∀ t ∈ I, 0 ≤ E_mod t := fun t ht => by
    have hK := (hparam (M.κ_pos t ht) (M.B_nn ht) ((hΔ_bd t ht).trans hε_le)).2.2 (f_fn t)
    have hD := ((hD_props t ht).2 (e_fn t)).1
    dsimp [E_mod]; rw [opKExt_eq hS M ht]
    have h1B : 0 ≤ 1 + M.B t := by linarith [M.B_nn ht]
    linarith [mul_nonneg (mul_nonneg hc₂.le h1B) (sq_nonneg ‖f_fn t‖),
      mul_nonneg (mul_nonneg hε_pos.le h1B) (sq_nonneg ‖e_fn t‖)]
  let r_mod : ℝ → ℝ := fun t => C_r * (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε)
  let f_mod : ℝ → ℝ := fun t => 2 * √(C_up * (1 + M.B t)) * ‖g t‖
  have hr_cont : ContinuousOn r_mod I :=
    continuousOn_const.mul (((M.η_cont.div_const ε).add M.η_cont).add
      ((M.κ_cont.mul (continuousOn_const.add M.B_cont)).mul continuousOn_const))
  have hf_cont : ContinuousOn f_mod I :=
    (continuousOn_const.mul (continuousOn_const.mul (continuousOn_const.add M.B_cont)).sqrt).mul hg_cont.norm
  have hr_nn : ∀ t ∈ I, 0 ≤ r_mod t := fun t ht => by
    have := (M.η_pos t ht).le; have := (M.κ_pos t ht).le; have := M.B_nn ht
    dsimp [r_mod]; positivity
  have hf_nn : ∀ t ∈ I, 0 ≤ f_mod t := fun t _ => by dsimp [f_mod]; positivity
  have hderiv_and_bd : ∀ t ∈ I, ∃ E' : ℝ, HasDerivWithinAt E_mod E' I t ∧
      |E'| ≤ 2 * r_mod t * E_mod t + 2 * √(E_mod t) * f_mod t := fun t ht => by
    have hκt := M.κ_pos t ht
    have hBt := M.B_nn ht
    have h1B : 0 < 1 + M.B t := by linarith
    have hΔt : |S.Delta (M.κ t) (M.B t)| ≤ deltaThresh S c := (hΔ_bd t ht).trans hε_le
    have hcr_t := hcross M ht hΔt
    obtain ⟨Δ', hdΔ, _, hΔ'_bd⟩ := hcr_t.1
    obtain ⟨Pi0', hdPi0, hPi0'_bd⟩ := hcr_t.2.1
    have hpar := hparam hκt hBt hΔt
    have hΔeq : ΔExt t = S.Delta (M.κ t) (M.B t) := by dsimp [ΔExt]; rw [M.κExt_eq ht, M.BExt_eq ht]
    have hB_d : HasDerivAt (fun τ => 1 + M.BExt τ) (-(M.dB t)) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).add (M.hasDerivAt_BExt ht)
      convert h1 using 1; ring
    have hcoef_d : HasDerivAt (fun τ => (1 + M.BExt τ) * (ε - ΔExt τ))
        (-(M.dB t) * (ε - ΔExt t) + (1 + M.B t) * (-Δ')) t := by
      have h1 := hB_d.mul ((hasDerivAt_const t ε).sub hdΔ)
      have heq : -(M.dB t) * (ε - ΔExt t) + (1 + M.B t) * (-Δ') =
          -(M.dB t) * (ε - ΔExt t) + (1 + M.BExt t) * (0 - Δ') := by rw [M.BExt_eq ht]; ring
      rw [heq]; exact h1
    set c_mod' : ℝ := -(M.dB t) * (ε - ΔExt t) + (1 + M.B t) * (-Δ')
    set D_mod' : L2Eplus S.P.lo S.P.hi →L[ℝ] L2Eplus S.P.lo S.P.hi :=
      -(opBe hS M t) + c_mod' • crossingPi0 hS M t + ((1 + M.B t) * (ε - ΔExt t)) • Pi0'
    have hdDmod : HasDerivAt (crossingDmod hS M ε) D_mod' t := by
      have h1 := hcoef_d.smul (hdPi0 : HasDerivAt (crossingPi0 hS M) Pi0' t)
      have h2 := (hasDerivAt_opDExt hS M ht).add h1
      have heq : D_mod' = -(opBe hS M t) + (((1 + M.BExt t) * (ε - ΔExt t)) • Pi0' + c_mod' • crossingPi0 hS M t) := by
        dsimp only [D_mod']; rw [M.BExt_eq ht, add_assoc, add_comm (c_mod' • crossingPi0 hS M t)]
      rw [heq]; exact h2
    have hde : HasDerivWithinAt e_fn (Aop t (ef (proj t)) + g t).1 I t :=
      (ContinuousLinearMap.fst ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
    have hdf : HasDerivWithinAt f_fn (Aop t (ef (proj t)) + g t).2 I t :=
      (ContinuousLinearMap.snd ℝ (L2Eplus S.P.lo S.P.hi) (L2Eplus S.P.lo S.P.hi)).hasFDerivAt.comp_hasDerivWithinAt t (hd_ef t ht)
    have hKs : ∀ x y, ⟪x, opKExt hS M t y⟫ = ⟪opKExt hS M t x, y⟫ := fun x y => by
      rw [opKExt_eq hS M ht]; exact (opKCLM_isSymmetric hS hκt hBt x y).symm
    have hd1 := hasDerivWithinAt_quad_form hdf (hasDerivAt_opKExt hS M ht) hKs
    have hd2 := hasDerivWithinAt_quad_form hde hdDmod (hD_props t ht).1
    have hdE := hd1.add hd2
    set E' : ℝ :=
      2 * M.κ t * (1 + M.B t) * (ε - ΔExt t) * ⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫ -
      ⟪f_fn t, opBo hS M t (f_fn t)⟫ - ⟪e_fn t, opBe hS M t (e_fn t)⟫ +
      c_mod' * ⟪e_fn t, crossingPi0 hS M t (e_fn t)⟫ +
      (1 + M.B t) * (ε - ΔExt t) * ⟪e_fn t, Pi0' (e_fn t)⟫ +
      2 * ⟪(g t).2, opKExt hS M t (f_fn t)⟫ + 2 * ⟪(g t).1, crossingDmod hS M ε t (e_fn t)⟫
    have hdE' : HasDerivWithinAt E_mod E' I t := by
      convert hdE using 1
      dsimp only [E']
      change _ = 2 * ⟪(-(M.κ t)) • opDExt hS M t (e_fn t) + (g t).2, opKExt hS M t (f_fn t)⟫ +
        ⟪f_fn t, -(opBo hS M t (f_fn t))⟫ +
        (2 * ⟪M.κ t • opKExt hS M t (f_fn t) + (g t).1,
            opDExt hS M t (e_fn t) + ((1 + M.BExt t) * (ε - ΔExt t)) • crossingPi0 hS M t (e_fn t)⟫ +
          ⟪e_fn t, -(opBe hS M t (e_fn t)) + c_mod' • crossingPi0 hS M t (e_fn t) +
            ((1 + M.B t) * (ε - ΔExt t)) • Pi0' (e_fn t)⟫)
      rw [M.BExt_eq ht, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        conj_trivial, conj_trivial, inner_neg_right, inner_add_right, inner_add_right,
        inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_neg_right,
        real_inner_comm (opDExt hS M t (e_fn t)) (opKExt hS M t (f_fn t))]
      have hDmod_g : ⟪(g t).1, opDExt hS M t (e_fn t)⟫ +
          (1 + M.B t) * (ε - ΔExt t) * ⟪(g t).1, crossingPi0 hS M t (e_fn t)⟫ =
          ⟪(g t).1, crossingDmod hS M ε t (e_fn t)⟫ := by
        change _ = ⟪(g t).1, opDExt hS M t (e_fn t) + ((1 + M.BExt t) * (ε - ΔExt t)) • crossingPi0 hS M t (e_fn t)⟫
        rw [M.BExt_eq ht, inner_add_right, inner_smul_right]
      linarith
    refine ⟨E', hdE', ?_⟩
    have hK_nn : ∀ v, 0 ≤ ⟪v, opKExt hS M t v⟫ := fun v => by
      rw [opKExt_eq hS M ht]
      exact le_trans (by positivity) (hpar.2.2 v).1
    have hK_le_E : ⟪f_fn t, opKExt hS M t (f_fn t)⟫ ≤ E_mod t := by
      dsimp [E_mod]; linarith [((hD_props t ht).2 (e_fn t)).1, mul_nonneg (mul_nonneg hε_pos.le h1B.le) (sq_nonneg ‖e_fn t‖)]
    have hD_le_E : ⟪e_fn t, crossingDmod hS M ε t (e_fn t)⟫ ≤ E_mod t := by
      dsimp [E_mod]; linarith [hK_nn (f_fn t)]
    have hεΔ_abs : |ε - ΔExt t| ≤ 2 * ε := by
      rw [hΔeq]; have h1 := abs_le.1 (hΔ_bd t ht); rw [abs_le]; constructor <;> linarith
    have he_sq_le : (1 + M.B t) * ‖e_fn t‖ ^ 2 ≤ E_mod t / ε := by
      rw [le_div_iff₀ hε_pos]; linarith [((hD_props t ht).2 (e_fn t)).1]
    have hPi_sq_le : (1 + M.B t) * ‖crossingPi0 hS M t (e_fn t)‖ ^ 2 ≤ E_mod t / ε := by
      rw [le_div_iff₀ hε_pos]; linarith [((hD_props t ht).2 (e_fn t)).2.1]
    have hT1 : |2 * M.κ t * (1 + M.B t) * (ε - ΔExt t) * ⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫| ≤
        4 * √C₂ * M.κ t * (1 + M.B t) * √ε * E_mod t := by
      have hcs : |⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫| ≤ (√C₂ / √ε) * E_mod t := by
        rw [← hKs (f_fn t) (crossingPi0 hS M t (e_fn t))]
        have hsq := symm_pos_cauchy_schwarz (opKExt hS M t) (fun a b => (hKs a b).symm) hK_nn (f_fn t) (crossingPi0 hS M t (e_fn t))
        rw [← sq_abs] at hsq
        have hKPi : ⟪crossingPi0 hS M t (e_fn t), opKExt hS M t (crossingPi0 hS M t (e_fn t))⟫ ≤ (C₂ / ε) * E_mod t := by
          rw [opKExt_eq hS M ht]
          calc ⟪crossingPi0 hS M t (e_fn t), opKCLM hS hκt hBt (crossingPi0 hS M t (e_fn t))⟫
              ≤ C₂ * ((1 + M.B t) * ‖crossingPi0 hS M t (e_fn t)‖ ^ 2) := by
                have := (hpar.2.2 (crossingPi0 hS M t (e_fn t))).2; linarith
            _ ≤ C₂ * (E_mod t / ε) := mul_le_mul_of_nonneg_left hPi_sq_le hC₂.le
            _ = (C₂ / ε) * E_mod t := by ring
        have hrhs : ⟪f_fn t, opKExt hS M t (f_fn t)⟫ *
            ⟪crossingPi0 hS M t (e_fn t), opKExt hS M t (crossingPi0 hS M t (e_fn t))⟫ ≤
            ((√C₂ / √ε) * E_mod t) ^ 2 := by
          calc ⟪f_fn t, opKExt hS M t (f_fn t)⟫ *
                ⟪crossingPi0 hS M t (e_fn t), opKExt hS M t (crossingPi0 hS M t (e_fn t))⟫
              ≤ E_mod t * ((C₂ / ε) * E_mod t) :=
                mul_le_mul hK_le_E hKPi (hK_nn _) (hE_nn t ht)
            _ = ((√C₂ / √ε) * E_mod t) ^ 2 := by
                rw [mul_pow, div_pow, sq_sqrt hC₂.le, sq_sqrt hε_pos.le]; ring
        exact le_of_sq_le_sq (hsq.trans hrhs) (by have := hE_nn t ht; positivity)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hκt, abs_of_pos h1B]
      calc 2 * M.κ t * (1 + M.B t) * |ε - ΔExt t| * |⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫|
          ≤ 2 * M.κ t * (1 + M.B t) * (2 * ε) * ((√C₂ / √ε) * E_mod t) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hεΔ_abs (by positivity)) hcs (abs_nonneg _) (by positivity)
        _ = 4 * √C₂ * M.κ t * (1 + M.B t) * (ε / √ε) * E_mod t := by ring
        _ = 4 * √C₂ * M.κ t * (1 + M.B t) * √ε * E_mod t := by rw [div_sqrt]
    have hT2 : |⟪f_fn t, opBo hS M t (f_fn t)⟫| ≤ C_K * M.η t * E_mod t := by
      have hBo := (hdec hκt hBt (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (f_fn t)).2
      have hBo_nn : 0 ≤ ⟪f_fn t, opBo hS M t (f_fn t)⟫ := hBo.1
      rw [abs_of_nonneg hBo_nn]
      calc ⟪f_fn t, opBo hS M t (f_fn t)⟫ ≤ C_K * M.η t * ⟪f_fn t, opKExt hS M t (f_fn t)⟫ := by
            rw [opKExt_eq hS M ht]; exact hBo.2
        _ ≤ C_K * M.η t * E_mod t := mul_le_mul_of_nonneg_left hK_le_E (mul_nonneg hCK_nn (M.η_pos t ht).le)
    have hT3 : |⟪e_fn t, opBe hS M t (e_fn t)⟫| ≤ C_D * (M.η t / ε) * E_mod t := by
      have hBe := (hdec hκt hBt (M.η_pos t ht).le (M.dB_nn ht) (M.dB_hi t ht) (e_fn t)).1
      have hBe_nn : 0 ≤ ⟪e_fn t, opBe hS M t (e_fn t)⟫ := hBe.1
      have hBe_le : ⟪e_fn t, opBe hS M t (e_fn t)⟫ ≤ C_D * M.η t * (1 + M.B t) * ‖e_fn t‖ ^ 2 := hBe.2
      rw [abs_of_nonneg hBe_nn]
      calc ⟪e_fn t, opBe hS M t (e_fn t)⟫
          ≤ C_D * M.η t * ((1 + M.B t) * ‖e_fn t‖ ^ 2) := by linarith
        _ ≤ C_D * M.η t * (E_mod t / ε) := mul_le_mul_of_nonneg_left he_sq_le (mul_nonneg hCD_nn (M.η_pos t ht).le)
        _ = C_D * (M.η t / ε) * E_mod t := by ring
    have hT4 : |c_mod' * ⟪e_fn t, crossingPi0 hS M t (e_fn t)⟫| ≤
        (2 * Cr * deltaThresh S c + C_d) * (M.η t / ε) * E_mod t := by
      have hPi_ip : ⟪e_fn t, crossingPi0 hS M t (e_fn t)⟫ = ‖crossingPi0 hS M t (e_fn t)‖ ^ 2 := by
        have hPi_id : crossingPi0 hS M t (crossingPi0 hS M t (e_fn t)) = crossingPi0 hS M t (e_fn t) :=
          hcr_t.2.2.1 (e_fn t)
        have hPi_sym : ⟪crossingPi0 hS M t (e_fn t), crossingPi0 hS M t (e_fn t)⟫ =
            ⟪e_fn t, crossingPi0 hS M t (crossingPi0 hS M t (e_fn t))⟫ :=
          hcr_t.2.2.2.1 (e_fn t) (crossingPi0 hS M t (e_fn t))
        rw [hPi_id] at hPi_sym
        rw [← hPi_sym, real_inner_self_eq_norm_sq]
      have hcmod_abs : |c_mod'| ≤ (2 * Cr * deltaThresh S c + C_d) * (1 + M.B t) * M.η t := by
        dsimp only [c_mod']
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_of_nonneg (M.dB_nn ht), abs_mul, abs_of_pos h1B, abs_neg]
        have hdB1 : M.dB t ≤ Cr * M.η t * (1 + M.B t) := by
          have := M.dB_hi t ht; have : 0 ≤ Cr * M.η t := mul_nonneg hCr (M.η_pos t ht).le; nlinarith
        have h1 : M.dB t * |ε - ΔExt t| ≤ 2 * Cr * deltaThresh S c * (1 + M.B t) * M.η t := by
          have hη_nn := (M.η_pos t ht).le
          calc M.dB t * |ε - ΔExt t|
              ≤ (Cr * M.η t * (1 + M.B t)) * (2 * deltaThresh S c) :=
                mul_le_mul hdB1 (hεΔ_abs.trans (by linarith)) (abs_nonneg _) (by positivity)
            _ = 2 * Cr * deltaThresh S c * (1 + M.B t) * M.η t := by ring
        have h2 : (1 + M.B t) * |Δ'| ≤ C_d * (1 + M.B t) * M.η t := by
          calc (1 + M.B t) * |Δ'| ≤ (1 + M.B t) * (C_d * M.η t) := mul_le_mul_of_nonneg_left hΔ'_bd h1B.le
            _ = C_d * (1 + M.B t) * M.η t := by ring
        linarith
      rw [hPi_ip, abs_mul, abs_of_nonneg (sq_nonneg ‖crossingPi0 hS M t (e_fn t)‖)]
      calc |c_mod'| * ‖crossingPi0 hS M t (e_fn t)‖ ^ 2
          ≤ ((2 * Cr * deltaThresh S c + C_d) * (1 + M.B t) * M.η t) * ‖crossingPi0 hS M t (e_fn t)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcmod_abs (sq_nonneg _)
        _ = (2 * Cr * deltaThresh S c + C_d) * M.η t * ((1 + M.B t) * ‖crossingPi0 hS M t (e_fn t)‖ ^ 2) := by ring
        _ ≤ (2 * Cr * deltaThresh S c + C_d) * M.η t * (E_mod t / ε) :=
            mul_le_mul_of_nonneg_left hPi_sq_le (by have := (M.η_pos t ht).le; positivity)
        _ = (2 * Cr * deltaThresh S c + C_d) * (M.η t / ε) * E_mod t := by ring
    have hT5 : |(1 + M.B t) * (ε - ΔExt t) * ⟪e_fn t, Pi0' (e_fn t)⟫| ≤ 2 * C_proj * M.η t * E_mod t := by
      have hPi'_ip : |⟪e_fn t, Pi0' (e_fn t)⟫| ≤ C_proj * M.η t * ‖e_fn t‖ ^ 2 := by
        calc |⟪e_fn t, Pi0' (e_fn t)⟫| ≤ ‖e_fn t‖ * ‖Pi0' (e_fn t)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖e_fn t‖ * (‖Pi0'‖ * ‖e_fn t‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = ‖Pi0'‖ * ‖e_fn t‖ ^ 2 := by ring
          _ ≤ C_proj * M.η t * ‖e_fn t‖ ^ 2 := mul_le_mul_of_nonneg_right hPi0'_bd (sq_nonneg _)
      rw [abs_mul, abs_mul, abs_of_pos h1B]
      calc (1 + M.B t) * |ε - ΔExt t| * |⟪e_fn t, Pi0' (e_fn t)⟫|
          ≤ (1 + M.B t) * (2 * ε) * (C_proj * M.η t * ‖e_fn t‖ ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hεΔ_abs h1B.le) hPi'_ip (abs_nonneg _) (by positivity)
        _ = 2 * C_proj * M.η t * (ε * (1 + M.B t) * ‖e_fn t‖ ^ 2) := by ring
        _ ≤ 2 * C_proj * M.η t * E_mod t :=
            mul_le_mul_of_nonneg_left (((hD_props t ht).2 (e_fn t)).1.trans hD_le_E)
              (by have := (M.η_pos t ht).le; positivity)
    have hT6 : |⟪(g t).2, opKExt hS M t (f_fn t)⟫| ≤ √(C_up * (1 + M.B t)) * ‖g t‖ * √(E_mod t) := by
      have hsq := symm_pos_cauchy_schwarz (opKExt hS M t) (fun a b => (hKs a b).symm) hK_nn (g t).2 (f_fn t)
      rw [← sq_abs] at hsq
      have hKg2 : ⟪(g t).2, opKExt hS M t (g t).2⟫ ≤ C_up * (1 + M.B t) * ‖g t‖ ^ 2 := by
        rw [opKExt_eq hS M ht]
        have h1 := (hpar.2.2 (g t).2).2
        have h2 : C₂ ≤ C_up := by dsimp [C_up]; linarith [le_max_right C 0]
        calc ⟪(g t).2, opKCLM hS hκt hBt (g t).2⟫
            ≤ C₂ * (1 + M.B t) * ‖(g t).2‖ ^ 2 := h1
          _ ≤ C_up * (1 + M.B t) * ‖g t‖ ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h2 h1B.le)
                (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2) (sq_nonneg _) (by positivity)
      have hrhs : ⟪(g t).2, opKExt hS M t (g t).2⟫ * ⟪f_fn t, opKExt hS M t (f_fn t)⟫ ≤
          (√(C_up * (1 + M.B t)) * ‖g t‖ * √(E_mod t)) ^ 2 := by
        calc ⟪(g t).2, opKExt hS M t (g t).2⟫ * ⟪f_fn t, opKExt hS M t (f_fn t)⟫
            ≤ (C_up * (1 + M.B t) * ‖g t‖ ^ 2) * E_mod t :=
              mul_le_mul hKg2 hK_le_E (hK_nn _) (by positivity)
          _ = (√(C_up * (1 + M.B t)) * ‖g t‖ * √(E_mod t)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (hE_nn t ht)]
      exact le_of_sq_le_sq (hsq.trans hrhs) (by positivity)
    have hT7 : |⟪(g t).1, crossingDmod hS M ε t (e_fn t)⟫| ≤ √(C_up * (1 + M.B t)) * ‖g t‖ * √(E_mod t) := by
      have hD_nn : ∀ v, 0 ≤ ⟪v, crossingDmod hS M ε t v⟫ := fun v =>
        le_trans (by positivity) ((hD_props t ht).2 v).1
      have hsq := symm_pos_cauchy_schwarz (crossingDmod hS M ε t) (fun a b => ((hD_props t ht).1 a b).symm) hD_nn (g t).1 (e_fn t)
      rw [← sq_abs] at hsq
      have hDg1 : ⟪(g t).1, crossingDmod hS M ε t (g t).1⟫ ≤ C_up * (1 + M.B t) * ‖g t‖ ^ 2 := by
        have h1 := ((hD_props t ht).2 (g t).1).2.2
        have h2 : max C 0 + 2 * deltaThresh S c ≤ C_up := by dsimp [C_up]; linarith
        calc ⟪(g t).1, crossingDmod hS M ε t (g t).1⟫
            ≤ (max C 0 + 2 * deltaThresh S c) * (1 + M.B t) * ‖(g t).1‖ ^ 2 := h1
          _ ≤ C_up * (1 + M.B t) * ‖g t‖ ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h2 h1B.le)
                (pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2) (sq_nonneg _) (by positivity)
      have hrhs : ⟪(g t).1, crossingDmod hS M ε t (g t).1⟫ * ⟪e_fn t, crossingDmod hS M ε t (e_fn t)⟫ ≤
          (√(C_up * (1 + M.B t)) * ‖g t‖ * √(E_mod t)) ^ 2 := by
        calc ⟪(g t).1, crossingDmod hS M ε t (g t).1⟫ * ⟪e_fn t, crossingDmod hS M ε t (e_fn t)⟫
            ≤ (C_up * (1 + M.B t) * ‖g t‖ ^ 2) * E_mod t :=
              mul_le_mul hDg1 hD_le_E (hD_nn _) (by positivity)
          _ = (√(C_up * (1 + M.B t)) * ‖g t‖ * √(E_mod t)) ^ 2 := by
              rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (hE_nn t ht)]
      exact le_of_sq_le_sq (hsq.trans hrhs) (by positivity)
    have habs_sum : |E'| ≤
        |2 * M.κ t * (1 + M.B t) * (ε - ΔExt t) * ⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫| +
        |⟪f_fn t, opBo hS M t (f_fn t)⟫| + |⟪e_fn t, opBe hS M t (e_fn t)⟫| +
        |c_mod' * ⟪e_fn t, crossingPi0 hS M t (e_fn t)⟫| +
        |(1 + M.B t) * (ε - ΔExt t) * ⟪e_fn t, Pi0' (e_fn t)⟫| +
        2 * |⟪(g t).2, opKExt hS M t (f_fn t)⟫| + 2 * |⟪(g t).1, crossingDmod hS M ε t (e_fn t)⟫| := by
      dsimp only [E']
      have h1 := abs_add_le (2 * M.κ t * (1 + M.B t) * (ε - ΔExt t) * ⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫ -
        ⟪f_fn t, opBo hS M t (f_fn t)⟫ - ⟪e_fn t, opBe hS M t (e_fn t)⟫ + c_mod' * ⟪e_fn t, crossingPi0 hS M t (e_fn t)⟫ +
        (1 + M.B t) * (ε - ΔExt t) * ⟪e_fn t, Pi0' (e_fn t)⟫ + 2 * ⟪(g t).2, opKExt hS M t (f_fn t)⟫)
        (2 * ⟪(g t).1, crossingDmod hS M ε t (e_fn t)⟫)
      have h2 := abs_add_le (2 * M.κ t * (1 + M.B t) * (ε - ΔExt t) * ⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫ -
        ⟪f_fn t, opBo hS M t (f_fn t)⟫ - ⟪e_fn t, opBe hS M t (e_fn t)⟫ + c_mod' * ⟪e_fn t, crossingPi0 hS M t (e_fn t)⟫ +
        (1 + M.B t) * (ε - ΔExt t) * ⟪e_fn t, Pi0' (e_fn t)⟫)
        (2 * ⟪(g t).2, opKExt hS M t (f_fn t)⟫)
      have h3 := abs_add_le (2 * M.κ t * (1 + M.B t) * (ε - ΔExt t) * ⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫ -
        ⟪f_fn t, opBo hS M t (f_fn t)⟫ - ⟪e_fn t, opBe hS M t (e_fn t)⟫ + c_mod' * ⟪e_fn t, crossingPi0 hS M t (e_fn t)⟫)
        ((1 + M.B t) * (ε - ΔExt t) * ⟪e_fn t, Pi0' (e_fn t)⟫)
      have h4 := abs_add_le (2 * M.κ t * (1 + M.B t) * (ε - ΔExt t) * ⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫ -
        ⟪f_fn t, opBo hS M t (f_fn t)⟫ - ⟪e_fn t, opBe hS M t (e_fn t)⟫)
        (c_mod' * ⟪e_fn t, crossingPi0 hS M t (e_fn t)⟫)
      have h5 := abs_sub (2 * M.κ t * (1 + M.B t) * (ε - ΔExt t) * ⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫ -
        ⟪f_fn t, opBo hS M t (f_fn t)⟫) (⟪e_fn t, opBe hS M t (e_fn t)⟫)
      have h6 := abs_sub (2 * M.κ t * (1 + M.B t) * (ε - ΔExt t) * ⟪opKExt hS M t (f_fn t), crossingPi0 hS M t (e_fn t)⟫)
        (⟪f_fn t, opBo hS M t (f_fn t)⟫)
      rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at h1 h2
      linarith
    have hE_ge0 := hE_nn t ht
    have hη_ge0 := (M.η_pos t ht).le
    have hκB_ge0 : 0 ≤ M.κ t * (1 + M.B t) * √ε := by positivity
    have hCrδ_nn : 0 ≤ Cr * deltaThresh S c := mul_nonneg hCr hδ₀_pos.le
    have h1_c : (C_D + (2 * Cr * deltaThresh S c + C_d)) * (M.η t / ε) * E_mod t ≤
        2 * C_r * (M.η t / ε) * E_mod t := by
      have : C_D + (2 * Cr * deltaThresh S c + C_d) ≤ 2 * C_r := by dsimp [C_r]; linarith [sqrt_nonneg C₂]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hE_ge0
    have h2_c : (C_K + 2 * C_proj) * M.η t * E_mod t ≤ 2 * C_r * M.η t * E_mod t := by
      have : C_K + 2 * C_proj ≤ 2 * C_r := by dsimp [C_r]; linarith [sqrt_nonneg C₂, hCrδ_nn]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hη_ge0) hE_ge0
    have h3_c : 4 * √C₂ * M.κ t * (1 + M.B t) * √ε * E_mod t ≤
        2 * C_r * (M.κ t * (1 + M.B t) * √ε) * E_mod t := by
      have : 4 * √C₂ ≤ 2 * C_r := by dsimp [C_r]; linarith [hCD_nn, hCK_nn, hCd_pos, hCproj_pos, hCrδ_nn]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hκB_ge0) hE_ge0
      linarith
    dsimp only [r_mod, f_mod]
    linarith
  let E_mod' : ℝ → ℝ := fun t => if ht : t ∈ I then (hderiv_and_bd t ht).choose else 0
  have hgron := two_sided_sqrt_gronwall (En' := E_mod') hss s.2 hE_nn
    (fun t ht => by
      dsimp only [E_mod']; rw [dite_eq_left_of_eq_true (eq_true (ht : t ∈ I))]
      exact (hderiv_and_bd t ht).choose_spec.1)
    hr_cont hf_cont hr_nn hf_nn
    (fun t ht => by
      dsimp only [E_mod']; rw [dite_eq_left_of_eq_true (eq_true (ht : t ∈ I))]
      exact (hderiv_and_bd t ht).choose_spec.2)
  have hp_s : proj s = s := Set.projIcc_of_mem M.hab.le s.2
  have hp_star : proj s_star = ⟨s_star, hss⟩ := Set.projIcc_of_mem M.hab.le hss
  have hlo_s : √(min 1 c₂ / (1 + deltaThresh S c)) * √ε * (√(1 + M.B s) * ‖ef s‖) ≤ √(E_mod s) := by
    have h1B : 0 < 1 + M.B s := by linarith [M.B_nn s.2]
    have hpar_s := hparam (M.κ_pos s s.2) (M.B_nn s.2) ((hΔ_bd s s.2).trans hε_le)
    have hm_le_ε : min 1 c₂ / (1 + deltaThresh S c) * ε ≤ ε := by
      have h1 : min 1 c₂ / (1 + deltaThresh S c) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact (min_le_left _ _).trans (by linarith)
      nlinarith
    have hm_le_c2 : min 1 c₂ / (1 + deltaThresh S c) * ε ≤ c₂ := by
      have h1 : ε / (1 + deltaThresh S c) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have h2 : min 1 c₂ * (ε / (1 + deltaThresh S c)) ≤ min 1 c₂ * 1 :=
        mul_le_mul_of_nonneg_left h1 (le_min zero_le_one hc₂.le)
      have h3 : min 1 c₂ ≤ c₂ := min_le_right _ _
      linarith [show min 1 c₂ / (1 + deltaThresh S c) * ε = min 1 c₂ * (ε / (1 + deltaThresh S c)) by ring]
    have hE_lo : (min 1 c₂ / (1 + deltaThresh S c) * ε) * (1 + M.B s) * ‖ef s‖ ^ 2 ≤ E_mod s := by
      dsimp only [E_mod]; rw [opKExt_eq hS M s.2]
      have hK_lo := (hpar_s.2.2 (f_fn s)).1
      have hD_lo := ((hD_props s s.2).2 (e_fn s)).1
      have hK_lo' : (min 1 c₂ / (1 + deltaThresh S c) * ε) * (1 + M.B s) * ‖f_fn s‖ ^ 2 ≤
          ⟪f_fn s, opKCLM hS (M.κ_pos s s.2) (M.B_nn s.2) (f_fn s)⟫ :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le_c2 h1B.le) (sq_nonneg _)) hK_lo
      have hD_lo' : (min 1 c₂ / (1 + deltaThresh S c) * ε) * (1 + M.B s) * ‖e_fn s‖ ^ 2 ≤
          ⟪e_fn s, crossingDmod hS M ε s (e_fn s)⟫ :=
        le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le_ε h1B.le) (sq_nonneg _)) hD_lo
      have hnorm_sq : ‖ef s‖ ^ 2 ≤ ‖e_fn s‖ ^ 2 + ‖f_fn s‖ ^ 2 := by
        dsimp only [e_fn, f_fn]; rw [hp_s, Prod.norm_def]
        rcases le_total ‖(ef s).1‖ ‖(ef s).2‖ with hle | hle
        · rw [max_eq_right hle]; linarith [sq_nonneg ‖(ef s).1‖]
        · rw [max_eq_left hle]; linarith [sq_nonneg ‖(ef s).2‖]
      have hcoef_nn : 0 ≤ (min 1 c₂ / (1 + deltaThresh S c) * ε) * (1 + M.B s) := by
        have := lt_min zero_lt_one hc₂; positivity
      have := mul_le_mul_of_nonneg_left hnorm_sq hcoef_nn
      linarith
    have hmc_nn : 0 ≤ min 1 c₂ / (1 + deltaThresh S c) := by have := lt_min zero_lt_one hc₂; positivity
    refine (sq_le_sq₀ (by positivity) (sqrt_nonneg _)).1 ?_
    rw [sq_sqrt (hE_nn s s.2), mul_pow, mul_pow, mul_pow, sq_sqrt hmc_nn, sq_sqrt hε_pos.le, sq_sqrt h1B.le]
    linarith
  have hhi_star : √(E_mod s_star) ≤ 2 * √C_up * (√(1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖) := by
    have h1B : 0 < 1 + M.B s_star := by linarith [M.B_nn hss]
    have hpar_st := hparam (M.κ_pos s_star hss) (M.B_nn hss) ((hΔ_bd s_star hss).trans hε_le)
    have hE_up : E_mod s_star ≤ 4 * C_up * (1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖ ^ 2 := by
      dsimp only [E_mod]; rw [opKExt_eq hS M hss]
      have hK_up := (hpar_st.2.2 (f_fn s_star)).2
      have hD_up := ((hD_props s_star hss).2 (e_fn s_star)).2.2
      have hC2_le : C₂ ≤ C_up := by dsimp [C_up]; linarith [le_max_right C 0]
      have hCH_le : max C 0 + 2 * deltaThresh S c ≤ C_up := by dsimp [C_up]; linarith
      have hf_le : ‖f_fn s_star‖ ^ 2 ≤ ‖ef ⟨s_star, hss⟩‖ ^ 2 := by
        dsimp [f_fn]; rw [hp_star]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le _) 2
      have he_le : ‖e_fn s_star‖ ^ 2 ≤ ‖ef ⟨s_star, hss⟩‖ ^ 2 := by
        dsimp [e_fn]; rw [hp_star]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le _) 2
      have h1 : C₂ * (1 + M.B s_star) * ‖f_fn s_star‖ ^ 2 ≤ C_up * (1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC2_le h1B.le) hf_le (sq_nonneg _) (by positivity)
      have h2 : (max C 0 + 2 * deltaThresh S c) * (1 + M.B s_star) * ‖e_fn s_star‖ ^ 2 ≤
          C_up * (1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖ ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCH_le h1B.le) he_le (sq_nonneg _) (by positivity)
      linarith [mul_nonneg (mul_nonneg hCup_pos.le h1B.le) (sq_nonneg ‖ef ⟨s_star, hss⟩‖)]
    refine (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).1 ?_
    rw [sq_sqrt (hE_nn s_star hss), mul_pow, mul_pow, mul_pow, sq_sqrt hCup_pos.le, sq_sqrt h1B.le]
    linarith
  have hpull_r : (∫ t in s_a..s_b, r_mod t) =
      C_r * ∫ t in s_a..s_b, (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε) := by
    rw [intervalIntegral.integral_const_mul]
  have hpull_f : (∫ t in s_a..s_b, f_mod t) =
      2 * √C_up * ∫ t in s_a..s_b, √(1 + M.B t) * ‖g t‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by
      dsimp only [f_mod]; rw [sqrt_mul hCup_pos.le]; ring
  rw [hpull_r, hpull_f] at hgron
  have hden_pos : 0 < √(min 1 c₂ / (1 + deltaThresh S c)) * √ε := by
    have := lt_min zero_lt_one hc₂; positivity
  have hratio : 2 * √C_up / (√(min 1 c₂ / (1 + deltaThresh S c)) * √ε) = C_m / √ε := by
    have hmc_pos : 0 < min 1 c₂ := lt_min zero_lt_one hc₂
    dsimp only [C_m]
    rw [div_eq_div_iff hden_pos.ne' (sqrt_pos.2 hε_pos).ne']
    have hsq : √C_up = √(C_up * (1 + deltaThresh S c) / min 1 c₂) * √(min 1 c₂ / (1 + deltaThresh S c)) := by
      rw [← sqrt_mul (by positivity)]
      congr 1
      field_simp [hmc_pos.ne', (by positivity : (0 : ℝ) < 1 + deltaThresh S c).ne']
    rw [hsq]; ring
  have hcomb : √(min 1 c₂ / (1 + deltaThresh S c)) * √ε * (√(1 + M.B s) * ‖ef s‖) ≤
      2 * √C_up * exp (C_r * ∫ t in s_a..s_b, (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε)) *
        (√(1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖ + ∫ t in s_a..s_b, √(1 + M.B t) * ‖g t‖) := by
    calc √(min 1 c₂ / (1 + deltaThresh S c)) * √ε * (√(1 + M.B s) * ‖ef s‖)
        ≤ √(E_mod s) := hlo_s
      _ ≤ exp (C_r * ∫ t in s_a..s_b, (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε)) *
          (√(E_mod s_star) + 2 * √C_up * ∫ t in s_a..s_b, √(1 + M.B t) * ‖g t‖) := hgron
      _ ≤ exp (C_r * ∫ t in s_a..s_b, (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε)) *
          (2 * √C_up * (√(1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖) +
            2 * √C_up * ∫ t in s_a..s_b, √(1 + M.B t) * ‖g t‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hhi_star le_rfl) (exp_pos _).le
      _ = 2 * √C_up * exp (C_r * ∫ t in s_a..s_b, (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε)) *
          (√(1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖ + ∫ t in s_a..s_b, √(1 + M.B t) * ‖g t‖) := by ring
  rw [← le_div_iff₀' hden_pos] at hcomb
  calc √(1 + M.B s) * ‖ef s‖
      ≤ 2 * √C_up * exp (C_r * ∫ t in s_a..s_b, (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε)) *
          (√(1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖ + ∫ t in s_a..s_b, √(1 + M.B t) * ‖g t‖) /
          (√(min 1 c₂ / (1 + deltaThresh S c)) * √ε) := hcomb
    _ = (2 * √C_up / (√(min 1 c₂ / (1 + deltaThresh S c)) * √ε)) *
          exp (C_r * ∫ t in s_a..s_b, (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε)) *
          (√(1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖ + ∫ t in s_a..s_b, √(1 + M.B t) * ‖g t‖) := by ring
    _ = (C_m / √ε) * exp (C_r * ∫ t in s_a..s_b, (M.η t / ε + M.η t + M.κ t * (1 + M.B t) * √ε)) *
          (√(1 + M.B s_star) * ‖ef ⟨s_star, hss⟩‖ + ∫ t in s_a..s_b, √(1 + M.B t) * ‖g t‖) := by rw [hratio]

end SQG.PassageAux
