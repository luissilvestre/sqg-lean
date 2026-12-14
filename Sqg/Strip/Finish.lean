/-
`sqg.tex`, Section 13 (`s:finish`, lines 2372–2551): the solution in the strip, and the
conclusion of Propositions 2.1 and 2.2 from the nodes of `Sqg/Strip/`.

* Section 13.1: `PsiOK` ((e:smallfield)), `ref_residual` ((e:refresidual)), `LongOut`,
  `full_graph` ((e:fullgraph), (e:fullbounds)).
* Section 13.2: `HkPlaneLe`, `cutField`, `backscalar` (Lemma `l:backscalar`).
* Section 13.4: `gap_est` ((e:gapest)), and the REAL arithmetic lemma `wave_entry` which turns
  the expansions of the entries of `A` into (e:matrixwave).
* The top nodes: `OneStripPropStrong`, `one_strip`; REAL PROOFS `OneStripPropStrong.toDraft`,
  `one_strip_le` and the final theorem `strip_propositions_of_nodes`, which concludes
  `∃ W : WaveConsts, FirstStripProp W ∧ OneStripProp ϱ W` from `first_strip` and `one_strip`.

* Section 13.1, end: `tiny_match` ((e:tinymatch)). Section 13.3: `passive` ((e:passive)).

Not stated as separate nodes (see `NOTES.md`, Section 8): the vertical displacement and the
support/plateau of `W` (end of Section 13.3), the drift bound, the entries of the matrix on `𝒥`,
the bound on `∂_s A`, the mollification defining `q⁰`, and the continuity of Section 13.5. They
are listed in the docstring of `one_strip`.
-/
import Sqg.Strip.Nonlinear
import Sqg.Strip.Slow
import Sqg.Strip.Finish.GapEst
import Sqg.Strip.Finish.GraphCm
import Sqg.Strip.RefClose.FullGraph
import Sqg.Strip.BackScalar.BackScalar

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

/-! ### Section 13.1: the solution on the long cylinder -/

/-- The field `Ψ` of Section 13.1: `V₁` multiplied by `ϱ(X/R_b) ϱ(Y/R_b)`, divided by `ν`,
expressed in `x = λX` and extended periodically. We record its properties: it is odd, periodic,
continuous in time with its derivatives, bounded by `A` in `C^m` ((e:smallfield) with
`A = Q^{C_m} e^{-c₁L}`), and agrees exactly with `V₁/ν` on `|X|, |Y| ≤ R_b/2`. -/
structure PsiOK (lv : Level) (h : StripInput) (t0 : ℝ) (cf : Coeffs) (N : ℕ) (m : ℕ) (A : ℝ)
    (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  per : ∀ s ∈ Icc cf.s0 0, PerX N (Ψ s) ∧ ∀ p, Ψ s (-p) = -Ψ s p
  bd : ∀ s ∈ Icc cf.s0 0, FieldCmLe m (Ψ s) A
  cont : ∀ i ≤ m, ContinuousOn
    (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ i (Ψ a.1) a.2) (Icc cf.s0 0 ×ˢ univ)
  agree : ∀ t ∈ Icc t0 lv.T, ∀ p ∈ sqr (lv.Rb / 2),
    lv.nu h.F t • Ψ (lv.s h.F t) (cf.lam (lv.s h.F t) * p.1, p.2) = h.V1 t p

section Strip

variable {S : Shear} {c C : ℝ}

/-- **(e:refresidual)** (lines 2384–2404). For the graph `Z = Z_b + Z_p` on the long cylinder
(the short-period solution repeated `N` times), with the cut-off velocity, the shear `B̂` and the
prescribed field `Φ + Ψ`: `‖𝓕(Z) - Z_s‖_{W_*, H^m} ≤ D^{-1/5}`.

The order `m'` is the number of derivatives required of `Z_b, Φ, Ψ, Z_p`; `A` is a common bound
for the powers of `Q` in Lemma `l:slow`, (e:smallfield) and (e:pureearlier) at the order `m'`. -/
theorem ref_residual (ϱ : GevreyBump) (hS : GoodShear S c C) (τ cr Cr α₀ c₁ : ℝ)
    (hcr : 0 < cr) (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4) (m : ℕ) (hm : 8 ≤ m) :
    ∃ m' : ℕ, ∀ A : ℝ, ∃ Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ)
      (h : StripInput) (t0 : ℝ) (cf : Coeffs) (o : SlowOut) (Ψ : ℝ → ℝ × ℝ → ℝ × ℝ)
      (Zp : ℝ → ℝ × ℝ → ℝ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → Tuned S lv.L lamf q Pv →
      Joint lv lamf τ cr Cr h t0 cf → o.Good ϱ S.P lv h t0 cf m' A →
      PsiOK lv h t0 cf o.N m' (lv.Q ^ A * exp (-c₁ * lv.L)) Ψ →
      -- the pure wave of Section 11.4 at the order `m'`
      (∀ s ∈ Icc cf.s0 0, PerX 1 (Zp s) ∧ OddGraph (Zp s)) →
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => Zp a.1 a.2) (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E)) →
      IsGraphSol ϱ none S.P (Icc cf.s0 0) cf.lam cf.Bhat (fun _ _ => 0) Zp →
      WHmLe 1 S.P m' (Icc cf.s0 (lv.se lamf)) (lv.omega lamf α₀) Zp
        (lv.Q ^ A * lv.r lamf (lv.se lamf)) →
      (∀ s ∈ Icc (lv.se lamf) 0,
        HmLe 1 S.P m' (fun p => Zp s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
          (lv.r lamf s / lv.L ^ 10)) →
      WHmLe o.N S.P m (Icc cf.s0 0) (lv.Wstar lamf α₀)
        (RefData.res ϱ (some lv.d) S.P
          ⟨cf, fun s p => o.Φ s p + Ψ s p, fun s p => o.Zb s p + Zp s p⟩)
        (1 / lv.D ^ (1 / 5 : ℝ)) := by
  obtain ⟨m', hm'⟩ := SQG.RefClose.ref_residual_core ϱ hS τ cr Cr α₀ c₁ hcr hα₀ hαc m hm
  refine ⟨m', fun A => ?_⟩
  obtain ⟨Lm, hLm⟩ := hm' A
  exact ⟨Lm, fun L1 j lv lamf q Pv h t0 cf o Ψ Zp hlv hL1 hj hL hT hJ hSlow hPsi hPer hC1 hSol hEarly hLate =>
    hLm L1 j lv lamf q Pv h t0 cf o Ψ Zp hlv hL1 hj hL hT hJ hSlow
      hPsi.per hPsi.bd hPsi.cont hPsi.agree hPer hC1 hSol hEarly hLate⟩

end Strip

/-- The objects of Section 13.1 for one history: those of Lemma `l:slow`, the field `Ψ` and the
exact solution `Z₊` of the graph equation on the long cylinder. -/
structure LongOut where
  slow : SlowOut
  Ψ : ℝ → ℝ × ℝ → ℝ × ℝ
  Zplus : ℝ → ℝ × ℝ → ℝ

/-- The conclusions of Section 13.1 at the order `i` with the constant `Ci`: Lemma `l:slow`,
(e:smallfield), the graph equation for `Z₊` with the cut-off velocity, the shear `B̂` and the
prescribed field `Φ + Ψ`, and (e:fullbounds). -/
structure LongOut.Good (ϱ : GevreyBump) (S : Shear) (lv : Level) (lamf α₀ c₁ : ℝ)
    (q Pv : ℝ → ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs) (i : ℕ) (Ci : ℝ) (o : LongOut) :
    Prop where
  slow : o.slow.Good ϱ S.P lv h t0 cf i Ci
  psi : PsiOK lv h t0 cf o.slow.N i (lv.Q ^ Ci * exp (-c₁ * lv.L)) o.Ψ
  per : ∀ s ∈ Icc cf.s0 0,
    PerX o.slow.N (o.Zplus s) ∧ OddGraph (o.Zplus s) ∧ GraphOK S.P (o.Zplus s)
  c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => o.Zplus a.1 a.2)
    (Icc cf.s0 0 ×ˢ (univ ×ˢ S.P.E))
  eqn : IsGraphSol ϱ (some lv.d) S.P (Icc cf.s0 0) cf.lam cf.Bhat
    (fun s p => o.slow.Φ s p + o.Ψ s p) o.Zplus
  /-- (e:fullbounds) on `𝓘` -/
  early : ∀ s ∈ Icc cf.s0 (lv.se lamf),
    CmLe S.P i (fun p => o.Zplus s p - o.slow.Zb s p)
      (lv.omega lamf α₀ s * (lv.Q ^ Ci * lv.r lamf (lv.se lamf) + Ci / lv.D ^ (1 / 10 : ℝ)))
  /-- (e:fullbounds) on `𝒥` -/
  late : ∀ s ∈ Icc (lv.se lamf) 0,
    CmLe S.P i (fun p => o.Zplus s p - lv.r lamf s * Z1 S lamf (lv.L ^ 12)⁻¹ q Pv p)
      (Ci * lv.r lamf s / lv.L ^ 10 + 1 / lv.D ^ (1 / 12 : ℝ))

/-- Convergence of the objects of Section 13.1 in `C^i`, uniformly in time after identification
of the intervals. -/
def LongOut.Tendsto (P : Profile) (i : ℕ) (se : ℝ) (t0n : ℕ → ℝ) (t0 : ℝ) (s0n : ℕ → ℝ)
    (s0 : ℝ) (on : ℕ → LongOut) (o : LongOut) : Prop :=
  SlowOut.Tendsto P i se t0n t0 s0n s0 (fun n => (on n).slow) o.slow ∧
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀,
    (∀ τ ∈ Icc (0 : ℝ) 1,
      FieldCmLe i (fun p => (on n).Ψ (timeI (s0n n) se τ) p - o.Ψ (timeI s0 se τ) p) ε ∧
      CmLe P i (fun p => (on n).Zplus (timeI (s0n n) se τ) p - o.Zplus (timeI s0 se τ) p) ε) ∧
    ∀ s ∈ Icc se 0, FieldCmLe i (fun p => (on n).Ψ s p - o.Ψ s p) ε ∧
      CmLe P i (fun p => (on n).Zplus s p - o.Zplus s p) ε

section Strip

variable {S : Shear} {c C : ℝ}

/-- **The exact solution on the long cylinder, (e:fullgraph) and (e:fullbounds)** (Section 13.1,
lines 2376–2423). For every order `i` there is a constant `C_i` such that for `L = L_j` large and
every compact set of admissible histories (with their joining times and coefficients), there are
the objects of Lemma `l:slow`, the field `Ψ`, and an exact solution `Z₊ = Z_b + Z_p + f` of the
graph equation on the long cylinder with the bounds (e:fullbounds), depending continuously on the
history.

To be proved from: `slow`; `pure_wave` (applied to the compact set of coefficients
`{cf h : h ∈ 𝒦}`, by `joint_continuous`); the construction of `Ψ` with (e:smallfield);
`ref_residual`; `iteration_joined` with `b = D^{-1/10}`, `d₀ = D^{-1/5}` (the hypotheses
(e:earlyreference) and (e:reference) for `Z_b + Z_p`, `Φ + Ψ` follow from `SlowOut.Good`,
(e:pureearlier), (e:purelater), `Z1_bounds`, `Coeffs.freeze` and the separations of scales
`Params.sep_*`); the Sobolev embedding on the cylinder, uniform in `N`.

The number `α` of (e:earlyweight) is any `α₀ ≤ αs` with `α₀ < c₁/4`, where `αs > 0` depends only
on the profile: the paper says "Fix a small `α > 0`, with `α < c₁/4`" (line 1586). The linear
nodes of Sections 9–11 are stated for every `α₀ > 0`; if one of them turns out to need an
absolute smallness of `α₀`, it is absorbed here in `αs` and nothing downstream changes. -/
theorem full_graph (ϱ : GevreyBump) (hS : GoodShear S c C) :
    ∃ αs : ℝ, 0 < αs ∧ ∀ (K : OldConsts) (τ c₁ CV cr Cr α₀ : ℝ), 0 < τ → τ ≤ 1 → 0 < c₁ →
    0 < CV → 0 < cr → 0 < α₀ → α₀ ≤ αs → α₀ < c₁ / 4 → ∀ i : ℕ,
    ∃ Ci Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ)
      (𝒦 : Set StripInput) (t0 : StripInput → ℝ) (cf : StripInput → Coeffs),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → Tuned S lv.L lamf q Pv →
      (∀ h ∈ 𝒦, h.Admissible K τ c₁ CV lv ∧ Joint lv lamf τ cr Cr h (t0 h) (cf h)) →
      (∀ hn : ℕ → StripInput, (∀ n, hn n ∈ 𝒦) →
        ∃ h ∈ 𝒦, ∃ φ : ℕ → ℕ, StrictMono φ ∧ StripInput.Tendsto lv τ (hn ∘ φ) h) →
      ∃ sol : StripInput → LongOut,
        (∀ h ∈ 𝒦, (sol h).Good ϱ S lv lamf α₀ c₁ q Pv h (t0 h) (cf h) i Ci) ∧
        ∀ (hn : ℕ → StripInput) (h : StripInput), (∀ n, hn n ∈ 𝒦) → h ∈ 𝒦 →
          StripInput.Tendsto lv τ hn h →
          LongOut.Tendsto S.P i (lv.se lamf) (fun n => t0 (hn n)) (t0 h)
            (fun n => (cf (hn n)).s0) (cf h).s0 (fun n => sol (hn n)) (sol h) := by
  obtain ⟨αs, hαs, H⟩ := SQG.RefClose.full_graph_core ϱ hS
  refine ⟨αs, hαs, fun K τ c₁ CV cr Cr α₀ hτ hτ1 hc₁ hCV hcr hα₀ hαs_le hαc i => ?_⟩
  obtain ⟨Ci, Lm, H'⟩ := H K τ c₁ CV cr Cr α₀ hτ hτ1 hc₁ hCV hcr hα₀ hαs_le hαc i
  refine ⟨Ci, Lm, fun L1 j lv lamf q Pv 𝒦 t0 cf hlv hL1 hj hL hT hK hCpt => ?_⟩
  obtain ⟨o_slow, Ψ, Zplus, hGood, hTend⟩ :=
    H' L1 j lv lamf q Pv 𝒦 t0 cf hlv hL1 hj hL hT hK hCpt
  refine ⟨fun h => ⟨o_slow h, Ψ h, Zplus h⟩, fun h hh => ?_, fun hn h hhn hh hconv => hTend hn h hhn hh hconv⟩
  obtain ⟨hslow, ⟨hper, hbd, hcont, hagree⟩, hzper, hzc1, hzeqn, hze, hzl⟩ := hGood h hh
  exact ⟨hslow, ⟨hper, hbd, hcont, hagree⟩, hzper, hzc1, hzeqn, hze, hzl⟩

private lemma uniqueDiffOn_univ_prod_E_finish {P : Profile} (hP : P.IsStrip) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
  have hlt := hP.lo_lt_hi
  have hE : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := by
    ext y
    simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc, abs_le]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy] at h1; exact Or.inr ⟨h1, h3⟩
      · rw [abs_of_neg hy] at h1; exact Or.inl ⟨h2, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have hy : y < 0 := by linarith [hP.lo_pos]
        rw [abs_of_neg hy]; exact ⟨by linarith, h1, by linarith [hP.lo_pos]⟩
      · have hy : 0 ≤ y := by linarith [hP.lo_pos]
        rw [abs_of_nonneg hy]; exact ⟨h1, by linarith [hP.lo_pos], h2⟩
  have hE_ud : UniqueDiffOn ℝ P.E := by
    rw [hE]
    intro y hy
    rcases hy with hy1 | hy2
    · exact (uniqueDiffOn_Icc (by linarith : -P.hi < -P.lo) y hy1).mono subset_union_left
    · exact (uniqueDiffOn_Icc hlt y hy2).mono subset_union_right
  exact uniqueDiffOn_univ.prod hE_ud

private lemma cmLe_comp_scaleX {P : Profile} (hP : P.IsStrip) {m : ℕ} {f : ℝ × ℝ → ℝ}
    {lam B : ℝ} (hlam : 1 ≤ lam) (hB : 0 ≤ B) (hf : CmLe P m f B) :
    CmLe P m (fun z => f (lam * z.1, z.2)) (lam ^ m * B) := by
  let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (lam • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hS_norm : ‖S‖ ≤ lam := ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v => by
    change max |lam * v.1| |v.2| ≤ lam * max |v.1| |v.2|
    rw [abs_mul, abs_of_pos (by linarith)]
    exact max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
      (calc |v.2| = 1 * |v.2| := (one_mul _).symm
        _ ≤ lam * max |v.1| |v.2| := mul_le_mul hlam (le_max_right _ _) (abs_nonneg _) (by linarith))
  have hpre : S ⁻¹' (univ ×ˢ P.E) = univ ×ˢ P.E := by ext p; simp [S]
  have hUD := uniqueDiffOn_univ_prod_E_finish hP
  have heq : (fun z : ℝ × ℝ => f (lam * z.1, z.2)) = f ∘ S := rfl
  refine ⟨hf.1.comp S.contDiff.contDiffOn (fun p hp => ⟨mem_univ _, hp.2⟩), fun r hr p hp => ?_⟩
  have hr' : (r : WithTop ℕ∞) ≤ m := by exact_mod_cast hr
  have hcomp := S.iteratedFDerivWithin_comp_right hf.1 hUD (by rwa [hpre])
    (x := p) (show S p ∈ univ ×ˢ P.E from ⟨mem_univ _, hp.2⟩) hr'
  rw [hpre] at hcomp
  rw [heq, hcomp]
  have hle := (iteratedFDerivWithin ℝ r f (univ ×ˢ P.E) (S p)).norm_compContinuousLinearMap_le (fun _ => S)
  have hprod : ∏ _i : Fin r, ‖S‖ ≤ lam ^ r := by
    calc ∏ _i : Fin r, ‖S‖ ≤ ∏ _i : Fin r, lam := by
          have : ∀ (s : Finset (Fin r)), ∏ _i ∈ s, ‖S‖ ≤ ∏ _i ∈ s, lam := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              exact mul_le_mul hS_norm ih (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by linarith)
          exact this Finset.univ
      _ = lam ^ r := by simp
  calc _ ≤ ‖iteratedFDerivWithin ℝ r f (univ ×ˢ P.E) (S p)‖ * lam ^ r :=
        hle.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
    _ ≤ B * lam ^ r := mul_le_mul_of_nonneg_right (hf.2 r hr (S p) ⟨mem_univ _, hp.2⟩) (pow_nonneg (by linarith) _)
    _ = lam ^ r * B := mul_comm _ _
    _ ≤ lam ^ m * B := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam hr) hB

private lemma graphOK_of_cmLe_finish {P : Profile} (hP : P.IsStrip) {Z : ℝ × ℝ → ℝ} {B : ℝ}
    (hB : B ≤ min (P.lo / 2) (1 / 2)) (hZ : CmLe P 1 Z B) : GraphOK P Z := by
  have hUD := uniqueDiffOn_univ_prod_E_finish hP
  refine ⟨fun x y hy => ?_, fun x y₁ hy₁ y₂ hy₂ hsgn => ?_⟩
  · have h0 := hZ.2 0 (Nat.zero_le 1) (x, y) ⟨mem_univ _, hy⟩
    rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    exact h0.trans (hB.trans (min_le_left _ _))
  · have hseg : segment ℝ (x, y₁) (x, y₂) ⊆ (univ : Set ℝ) ×ˢ P.E := by
      intro q hq
      rw [segment_eq_image] at hq
      obtain ⟨t, ht, rfl⟩ := hq
      refine ⟨mem_univ _, ?_⟩
      change P.lo ≤ |(1 - t) * y₁ + t * y₂| ∧ |(1 - t) * y₁ + t * y₂| ≤ P.hi
      have hy1_ne : y₁ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hsgn; linarith
      rcases lt_or_gt_of_ne hy1_ne with h1n | h1p
      · have h2n : y₂ < 0 := by nlinarith
        have hneg : (1 - t) * y₁ + t * y₂ < 0 := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simpa using h1n
          · nlinarith [ht.2]
        rw [abs_of_neg hneg]
        have h1a := hy₁.1; have h1b := hy₁.2; have h2a := hy₂.1; have h2b := hy₂.2
        rw [abs_of_neg h1n] at h1a h1b; rw [abs_of_neg h2n] at h2a h2b
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      · have h2p : 0 < y₂ := by nlinarith
        have hpos : 0 < (1 - t) * y₁ + t * y₂ := by
          rcases eq_or_lt_of_le ht.1 with rfl | ht0
          · simpa using h1p
          · nlinarith [ht.2]
        rw [abs_of_pos hpos]
        have h1a := hy₁.1; have h1b := hy₁.2; have h2a := hy₂.1; have h2b := hy₂.2
        rw [abs_of_pos h1p] at h1a h1b; rw [abs_of_pos h2p] at h2a h2b
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    have hdiff : ∀ q ∈ segment ℝ (x, y₁) (x, y₂),
        DifferentiableWithinAt ℝ Z (segment ℝ (x, y₁) (x, y₂)) q := fun q hq =>
      (hZ.1.differentiableOn (by simp) q (hseg hq)).mono hseg
    have hfd_bd : ∀ q ∈ segment ℝ (x, y₁) (x, y₂),
        ‖fderivWithin ℝ Z (univ ×ˢ P.E) q‖ ≤ 1 / 2 := fun q hq => by
      have h1 := hZ.2 1 le_rfl q (hseg hq)
      rw [← norm_iteratedFDerivWithin_one (𝕜 := ℝ) (f := Z) (s := univ ×ˢ P.E) (x := q) (hUD q (hseg hq))]
      exact h1.trans (hB.trans (min_le_right _ _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := Z) (f' := fderivWithin ℝ Z (univ ×ˢ P.E)) (s := segment ℝ (x, y₁) (x, y₂))
      (fun q hq => ((hZ.1.differentiableOn (by simp) q (hseg hq)).hasFDerivWithinAt).mono hseg)
      hfd_bd (convex_segment _ _) (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs] at hmvt
    have hdist : ‖(x, y₁) - (x, y₂)‖ = |y₁ - y₂| := by
      simp [Prod.norm_def, Real.norm_eq_abs]
    rw [hdist] at hmvt
    linarith

/-- **(e:tinymatch)** (lines 2425–2430): at the joining time, on `|X| ≤ R_b/3`,
`‖W₊(t₀) - W_e(t₀)‖_{C^i} ≤ e^{-αL/2}`, where `W₊(t₀, X, Y) = θ_{Z₊(s₀)}(λ(t₀) X, Y)`.
The order `i'` is the number of derivatives required in `LongOut.Good`, with constant `A`. -/
theorem tiny_match (ϱ : GevreyBump) (hS : GoodShear S c C) (τ cr Cr α₀ c₁ : ℝ) (hcr : 0 < cr)
    (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4) (i : ℕ) :
    ∃ i' : ℕ, ∀ A : ℝ, ∃ Lm : ℝ, ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (q Pv : ℝ → ℝ)
      (h : StripInput) (t0 : ℝ) (cf : Coeffs) (o : LongOut) (M : ℕ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → Tuned S lv.L lamf q Pv →
      Joint lv lamf τ cr Cr h t0 cf → i' ≤ M → o.Good ϱ S lv lamf α₀ c₁ q Pv h t0 cf M A →
      ∀ k ≤ i, ∀ p ∈ {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 3},
        ‖iteratedFDerivWithin ℝ k
            (fun z => physScalar S.P (cf.lam cf.s0) (o.Zplus cf.s0) z - o.slow.We S.P t0 z)
            {z : ℝ × ℝ | |z.1| ≤ lv.Rb / 3} p‖ ≤ exp (-α₀ * lv.L / 2) := by
  have _ := hαc
  have hlc : 0 < S.lamC := (blocks_crossing hS 0 le_rfl).1
  have hlamlo : 0 < S.lamC / 2 := by linarith
  obtain ⟨ε₀, hε₀_pos, Cm, hCm_nn, hSub⟩ := FinishAux.graphScalar_sub_cm_le hS.strip i
  obtain ⟨ε₁, hε₁_pos, _, _, hCont⟩ := FinishAux.graphScalar_contDiff_and_bounds hS.strip (i + 1) (Nat.succ_pos i)
  let ε := min ε₀ ε₁
  have hε_pos : 0 < ε := lt_min hε₀_pos hε₁_pos
  refine ⟨i + 1, fun A => ?_⟩
  obtain ⟨L_sc, hSc⟩ := FinishAux.tiny_match_scales i A α₀ cr (S.lamC / 2) ε Cm S.P.lo
    hα₀ hcr hlamlo hε_pos hCm_nn hS.strip.lo_pos
  refine ⟨max L_sc 2, fun L1 j lv lamf q Pv h t0 cf o M hlv h1 hj hL htun hJ hM ho k hk p hp => ?_⟩
  have hL_sc : L_sc ≤ Params.L L1 j := by
    have h1' : L_sc ≤ lv.L := (le_max_left _ _).trans hL
    rwa [hlv] at h1'
  have hs0_low : cr * (level L1 j).Q * (level L1 j).l ^ 11 ≤ -cf.s0 := by
    rw [← hlv]; exact hJ.rates.s0_lower
  obtain ⟨hRb10, hZe_sm, hEar_sm, hZb_sm, hOm_le, hCm_exp⟩ :=
    hSc L1 j lamf cf.s0 h1 hj hL_sc htun.near hs0_low
  rw [← hlv] at hRb10 hZe_sm hEar_sm hZb_sm hOm_le hCm_exp
  have hLpos : 0 < lv.L := by rw [hlv]; exact Params.L_pos L1 j h1
  have hQ1 : 1 ≤ lv.Q := by rw [hlv]; exact Params.one_le_Q L1 j
  have hQpos : 0 < lv.Q := by rw [hlv]; exact Params.Q_pos L1 j
  have hDpos : 0 < lv.D := by rw [hlv]; exact exp_pos _
  have hlam0_eq : cf.lam cf.s0 = lv.Q ^ 3000 := hJ.rates.lam_s0
  have hlam0_ge1 : 1 ≤ cf.lam cf.s0 := by rw [hlam0_eq]; exact one_le_pow₀ hQ1
  have hs0_le_se : cf.s0 ≤ lv.se lamf := (hJ.s0_eq ▸ hJ.s0_lt).le
  have hse_le_0 : lv.se lamf ≤ 0 := by
    show -lv.S lamf ≤ 0
    unfold Level.S Level.h
    have hlamf_pos : 0 < lamf := lt_of_lt_of_le hlamlo htun.near
    have : 0 ≤ log lv.Q ^ 2 / (lamf / lv.L ^ 12) := by positivity
    linarith
  have hs0_mem_I : cf.s0 ∈ Icc cf.s0 (lv.se lamf) := ⟨le_rfl, hs0_le_se⟩
  have hs0_mem_all : cf.s0 ∈ Icc cf.s0 0 := ⟨le_rfl, hs0_le_se.trans hse_le_0⟩
  have ht0_mem : t0 ∈ Icc 0 t0 := ⟨hJ.t0_pos.le, le_rfl⟩
  -- Identify `lv.omega lamf α₀ cf.s0 = exp (-(α₀ * lv.L))` and `lv.r lamf (lv.se lamf)`
  have hlamf_pos : 0 < lamf := lt_of_lt_of_le hlamlo htun.near
  have hh_pos : 0 < lv.h lamf := div_pos hlamf_pos (pow_pos hLpos 12)
  have homega_eq : lv.omega lamf α₀ cf.s0 = exp (-(α₀ * lv.L)) := by
    unfold Level.omega Level.se
    congr 2
    exact min_eq_left hOm_le
  have hr_se_eq : lv.r lamf (lv.se lamf) = exp (-(log lv.Q ^ 2)) / lv.L ^ 22 := by
    unfold Level.r Level.se Level.S
    rw [mul_neg, mul_div_cancel₀ _ hh_pos.ne']
  have hlam0_pow : cf.lam cf.s0 ^ (i + 1) = lv.Q ^ ((3000 * (i + 1) : ℕ) : ℝ) := by
    rw [hlam0_eq, ← pow_mul, Real.rpow_natCast]
  -- Define `Z₁(X, y) := o.Zplus cf.s0 (lam0 * X, y)` and `Z₂ := o.slow.Ze t0`
  let Z₁ : ℝ × ℝ → ℝ := fun z => o.Zplus cf.s0 (cf.lam cf.s0 * z.1, z.2)
  let Z₂ : ℝ × ℝ → ℝ := o.slow.Ze t0
  have hUD := uniqueDiffOn_univ_prod_E_finish hS.strip
  -- `CmLe` bounds on `(Z₊ - Z_b) ∘ S_lam`, `Z_b ∘ S_lam`, and `Z_e`
  let B_ear : ℝ := lv.Q ^ A * (exp (-(log lv.Q ^ 2)) / lv.L ^ 22) + |A| / lv.D ^ (1 / 10 : ℝ)
  have hB_ear_nn : 0 ≤ B_ear := by dsimp only [B_ear]; positivity
  have hEar_raw : CmLe S.P (i + 1) (fun z => o.Zplus cf.s0 z - o.slow.Zb cf.s0 z)
      (exp (-(α₀ * lv.L)) * B_ear) := by
    have h1 := ho.early cf.s0 hs0_mem_I
    refine ⟨h1.1.of_le (by exact_mod_cast hM), fun r hr q hq => (h1.2 r (hr.trans hM) q hq).trans ?_⟩
    rw [homega_eq, hr_se_eq]
    have hA : A / lv.D ^ (1 / 10 : ℝ) ≤ |A| / lv.D ^ (1 / 10 : ℝ) :=
      div_le_div_of_nonneg_right (le_abs_self A) (Real.rpow_pos_of_pos hDpos _).le
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hA) (exp_pos _).le
  have hEar_sc : CmLe S.P (i + 1)
      (fun z => o.Zplus cf.s0 (cf.lam cf.s0 * z.1, z.2) - o.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2))
      (cf.lam cf.s0 ^ (i + 1) * (exp (-(α₀ * lv.L)) * B_ear)) :=
    cmLe_comp_scaleX hS.strip hlam0_ge1 (mul_nonneg (exp_pos _).le hB_ear_nn) hEar_raw
  have hEar_exp_bd : cf.lam cf.s0 ^ (i + 1) * (exp (-(α₀ * lv.L)) * B_ear) ≤
      exp (-(α₀ * lv.L)) * min (ε / 2) 1 := by
    rw [hlam0_pow, ← mul_assoc, mul_comm (lv.Q ^ ((3000 * (i + 1) : ℕ) : ℝ)) (exp (-(α₀ * lv.L))), mul_assoc]
    exact mul_le_mul_of_nonneg_left hEar_sm (exp_pos _).le
  have hExp_le1 : exp (-(α₀ * lv.L)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hα₀, hLpos])
  have hZb_raw : CmLe S.P (i + 1) (o.slow.Zb cf.s0) (lv.Q ^ A / lv.D ^ (9 / 10 : ℝ)) := by
    have h1 := (ho.slow.Zb_bd cf.s0 hs0_mem_all).2.2
    exact ⟨h1.1.of_le (by exact_mod_cast hM), fun r hr q hq => h1.2 r (hr.trans hM) q hq⟩
  have hZb_sc : CmLe S.P (i + 1) (fun z => o.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2)) (ε / 2) := by
    have h1 := cmLe_comp_scaleX hS.strip hlam0_ge1
      (div_nonneg (Real.rpow_pos_of_pos hQpos _).le (Real.rpow_pos_of_pos hDpos _).le) hZb_raw
    rw [hlam0_pow] at h1
    exact ⟨h1.1, fun r hr q hq => (h1.2 r hr q hq).trans hZb_sm⟩
  have hZ1_cm : CmLe S.P (i + 1) Z₁ ε := by
    have hsplit : Z₁ = (fun z => o.Zplus cf.s0 (cf.lam cf.s0 * z.1, z.2) -
        o.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2)) + (fun z => o.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2)) := by
      funext z; simp [Z₁]
    refine ⟨by rw [hsplit]; exact hEar_sc.1.add hZb_sc.1, fun r hr q hq => ?_⟩
    have hr' : (r : WithTop ℕ∞) ≤ (i + 1 : ℕ) := by exact_mod_cast hr
    rw [hsplit, iteratedFDerivWithin_add_apply (hEar_sc.1.contDiffWithinAt hq |>.of_le hr')
      (hZb_sc.1.contDiffWithinAt hq |>.of_le hr') hUD hq]
    have h1 := (hEar_sc.2 r hr q hq).trans (hEar_exp_bd.trans (by
      calc exp (-(α₀ * lv.L)) * min (ε / 2) 1 ≤ 1 * (ε / 2) :=
            mul_le_mul hExp_le1 (min_le_left _ _) (by positivity) zero_le_one
        _ = ε / 2 := one_mul _))
    have h2 := hZb_sc.2 r hr q hq
    exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  have hZ2_cm : CmLe S.P (i + 1) Z₂ ε := by
    have h1 := (ho.slow.Ze_bd t0 ht0_mem).2
    have hle : lv.Q ^ A / lv.D ^ (9 / 10 : ℝ) ≤ ε :=
      hZe_sm.trans ((min_le_left _ _).trans (by linarith only [hε_pos]))
    exact ⟨h1.1.of_le (by exact_mod_cast hM), fun r hr q hq => (h1.2 r (hr.trans hM) q hq).trans hle⟩
  -- `GraphOK` for `Z₁` and `Z₂`
  have hZ1_ok : GraphOK S.P Z₁ := by
    have hok := (ho.per cf.s0 hs0_mem_all).2.2
    exact ⟨fun x y hy => hok.small (cf.lam cf.s0 * x) y hy,
      fun x y hy y' hy' hsgn => hok.lip (cf.lam cf.s0 * x) y hy y' hy' hsgn⟩
  have hZ2_ok : GraphOK S.P Z₂ := by
    have h1 := (ho.slow.Ze_bd t0 ht0_mem).2
    have hcm1 : CmLe S.P 1 Z₂ (min (S.P.lo / 4) (1 / 2)) :=
      ⟨h1.1.of_le (by exact_mod_cast (show 1 ≤ M by omega)),
        fun r hr q hq => (h1.2 r (by omega) q hq).trans (hZe_sm.trans (min_le_right _ _))⟩
    exact graphOK_of_cmLe_finish hS.strip (min_le_min (by linarith only [hS.strip.lo_pos]) le_rfl) hcm1
  -- Difference bound `‖D^r (Z₁ - Z₂)‖ ≤ exp (-(α₀ * L)) + exp (-M')` on `Ioo (-Rb/2) (Rb/2) ×ˢ S.P.E`
  have hM'_eq : lv.calM' = lv.Q * lv.calM := by
    rw [hlv]; exact (fun (x : ℝ) (n : ℕ) => pow_succ' x n) (level L1 j).Q 10000
  have hslow_m := ho.slow.slowmatch
  generalize hRb_eq : lv.Rb = Rb at hRb10 hp hslow_m ⊢
  generalize hM'_gen : lv.calM' = M' at hslow_m hM'_eq
  have hR_pos : 0 < Rb / 2 := by linarith only [hRb10]
  have hDiff_bd : ∀ r ≤ i + 1, ∀ q ∈ Ioo (-(Rb / 2)) (Rb / 2) ×ˢ S.P.E,
      ‖iteratedFDerivWithin ℝ r (fun z => Z₁ z - Z₂ z) (univ ×ˢ S.P.E) q‖ ≤
        exp (-(α₀ * lv.L)) + exp (-M') := by
    intro r hr q hq
    have hq_u : q ∈ (univ : Set ℝ) ×ˢ S.P.E := ⟨mem_univ _, hq.2⟩
    have hr' : (r : WithTop ℕ∞) ≤ (i + 1 : ℕ) := by exact_mod_cast hr
    have hsplit : (fun z => Z₁ z - Z₂ z) =
        (fun z => o.Zplus cf.s0 (cf.lam cf.s0 * z.1, z.2) - o.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2)) +
        (fun z => o.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2) - o.slow.Ze t0 z) := by
      funext z; simp [Z₁, Z₂]
    have hcd2 : ContDiffOn ℝ (i + 1 : ℕ) (fun z => o.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2) - o.slow.Ze t0 z)
        (univ ×ˢ S.P.E) := hZb_sc.1.sub hZ2_cm.1
    rw [hsplit, iteratedFDerivWithin_add_apply (hEar_sc.1.contDiffWithinAt hq_u |>.of_le hr')
      (hcd2.contDiffWithinAt hq_u |>.of_le hr') hUD hq_u]
    have h1 : ‖iteratedFDerivWithin ℝ r
        (fun z => o.Zplus cf.s0 (cf.lam cf.s0 * z.1, z.2) - o.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2))
        (univ ×ˢ S.P.E) q‖ ≤ exp (-(α₀ * lv.L)) :=
      (hEar_sc.2 r hr q hq_u).trans (hEar_exp_bd.trans (by
        calc exp (-(α₀ * lv.L)) * min (ε / 2) 1 ≤ exp (-(α₀ * lv.L)) * 1 :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (exp_pos _).le
          _ = exp (-(α₀ * lv.L)) := mul_one _))
    have hq_abs : |q.1| < Rb / 2 := abs_lt.mpr ⟨hq.1.1, hq.1.2⟩
    have hset_eq : ((univ : Set ℝ) ×ˢ S.P.E) =ᶠ[𝓝 q]
        {z : ℝ × ℝ | |z.1| ≤ Rb / 2 ∧ z.2 ∈ S.P.E} := by
      have hopen : IsOpen {z : ℝ × ℝ | |z.1| < Rb / 2} :=
        isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [hopen.mem_nhds hq_abs] with z hz
      simp only [mem_prod, mem_univ, true_and]
      exact ⟨fun hE => ⟨hz.le, hE⟩, fun h => h.2⟩
    have h2 : ‖iteratedFDerivWithin ℝ r
        (fun z => o.slow.Zb cf.s0 (cf.lam cf.s0 * z.1, z.2) - o.slow.Ze t0 z)
        (univ ×ˢ S.P.E) q‖ ≤ exp (-M') := by
      rw [iteratedFDerivWithin_congr_set hset_eq r]
      exact hslow_m r (hr.trans hM) q ⟨hq_abs.le, hq.2⟩
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  -- Global `ContDiff ℝ (i + 1)` for `graphScalar S.P Z₁` and `graphScalar S.P Z₂`
  have hZ1_cm1 : CmLe S.P (i + 1) Z₁ ε₁ :=
    ⟨hZ1_cm.1, fun r hr q hq => (hZ1_cm.2 r hr q hq).trans (min_le_right _ _)⟩
  have hZ2_cm1 : CmLe S.P (i + 1) Z₂ ε₁ :=
    ⟨hZ2_cm.1, fun r hr q hq => (hZ2_cm.2 r hr q hq).trans (min_le_right _ _)⟩
  have hcd_diff : ContDiff ℝ (i + 1 : ℕ) (fun z => graphScalar S.P Z₁ z - graphScalar S.P Z₂ z) :=
    (hCont Z₁ hZ1_ok hZ1_cm1).1.sub (hCont Z₂ hZ2_ok hZ2_cm1).1
  have hUD_box : UniqueDiffOn ℝ {z : ℝ × ℝ | |z.1| ≤ Rb / 3} := by
    have heq : {z : ℝ × ℝ | |z.1| ≤ Rb / 3} = Icc (-(Rb / 3)) (Rb / 3) ×ˢ univ := by
      ext z; simp [abs_le]
    rw [heq]
    exact (uniqueDiffOn_Icc (by linarith only [hRb10])).prod uniqueDiffOn_univ
  have hphys_eq : (fun z => physScalar S.P (cf.lam cf.s0) (o.Zplus cf.s0) z - o.slow.We S.P t0 z) =
      fun z => graphScalar S.P Z₁ z - graphScalar S.P Z₂ z := rfl
  rw [hphys_eq, iteratedFDerivWithin_eq_iteratedFDeriv hUD_box
    (hcd_diff.contDiffAt.of_le (by exact_mod_cast (by omega : k ≤ i + 1))) hp]
  have hZ1_cm0 : CmLe S.P (i + 1) Z₁ ε₀ :=
    ⟨hZ1_cm.1, fun r hr q hq => (hZ1_cm.2 r hr q hq).trans (min_le_left _ _)⟩
  have hZ2_cm0 : CmLe S.P (i + 1) Z₂ ε₀ :=
    ⟨hZ2_cm.1, fun r hr q hq => (hZ2_cm.2 r hr q hq).trans (min_le_left _ _)⟩
  have hp_lt : |p.1| < Rb / 2 := lt_of_le_of_lt hp (by linarith only [hRb10])
  have hsub := hSub Z₁ Z₂ (Rb / 2) (exp (-(α₀ * lv.L)) + exp (-M')) hR_pos (by positivity)
    hZ1_ok hZ2_ok hZ1_cm0 hZ2_cm0 hDiff_bd k hk p hp_lt
  exact hsub.trans (hCm_exp M' hM'_eq)

end Strip

/-! ### Section 13.2: returning to time zero -/

/-- `u ∈ C^k(ℝ²)` and its derivatives of order at most `k` have `L²(ℝ²)` norm at most `A`.
(For a function in `H^{k+2}(ℝ²)` with norm at most `A` this holds for the continuous
representative.) -/
def HkPlaneLe (k : ℕ) (u : ℝ × ℝ → ℝ) (A : ℝ) : Prop :=
  ContDiff ℝ k u ∧ ∀ i ≤ k, Integrable (fun z => ‖iteratedFDeriv ℝ i u z‖ ^ 2) ∧
    ∫ z, ‖iteratedFDeriv ℝ i u z‖ ^ 2 ≤ A ^ 2

/-- The field `V¹`: `V₁` multiplied by `ϱ(X/ρ) ϱ(Y/ρ)` and extended by zero (line 2434, with
`ρ = R_b`). -/
def cutField (ϱ : GevreyBump) (ρ : ℝ) (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  open Classical in
  if p ∈ sqr ρ then (ϱ.toFun (p.1 / ρ) * ϱ.toFun (p.2 / ρ)) • V p else 0

/-- **Lemma `l:backscalar`** (lines 2449–2495), for general terminal data. Let `W_e, V^e` be as
in Lemma `l:slow` (at a sufficiently high order `m'`) and `V¹` the truncation of `V₁`. If the
terminal value `u(t₀) = u_T` has `H^{m'}` norm at most `e^{-αL/2 + C_k l}`, then the backward
problem (e:backscalar) has a solution on `[0, t₀]` with `sup_t ‖u(t)‖_{H^k} ≤ e^{-c₃L}`, where
`c₃ > 0` does not depend on the order.

The equation (e:backscalar) is stated in the equivalent form `𝒯(W_e + u) = 𝓔_e`
(line 2500), where `𝒯 = 𝒜 + (V^e + V¹ + ν K_d(W_e + u)) · ∇`. -/
theorem backscalar (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (K : OldConsts)
    (τ c₁ CV cr Cr lamlo lamhi α₀ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc₁ : 0 < c₁) (hCV : 0 < CV)
    (hcr : 0 < cr) (hlam : 0 < lamlo) (hα₀ : 0 < α₀) (hαc : α₀ < c₁ / 4) :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ k : ℕ, ∃ m' : ℕ, ∀ Ck A : ℝ, ∃ Lk : ℝ,
      ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
        (o : SlowOut) (uT : ℝ × ℝ → ℝ) (M : ℕ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lk ≤ lv.L → lamlo ≤ lamf → lamf ≤ lamhi →
      h.Admissible K τ c₁ CV lv → Joint lv lamf τ cr Cr h t0 cf →
      m' ≤ M → o.Good ϱ P lv h t0 cf M A →
      HkPlaneLe m' uT (exp (-α₀ * lv.L / 2 + Ck * lv.l)) →
      ∃ u : ℝ → ℝ × ℝ → ℝ,
        u t0 = uT ∧
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => u a.1 a.2) (Icc 0 t0 ×ˢ univ) ∧
        (∀ t ∈ Icc 0 t0, HkPlaneLe k (u t) (exp (-c₃ * lv.L))) ∧
        ∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
          stripResidual ϱ lv ⟨h.M, h.F, h.b0, o.Ve, fun t => cutField ϱ lv.Rb (h.V1 t)⟩
              ⟨fun t z => o.We P t z + u t z, fun _ => 0⟩ t p =
            o.resE ϱ lv P h t p :=
  SQG.BackScalar.backscalar_proof ϱ P hP K τ c₁ CV cr Cr lamlo lamhi α₀ hτ hτ1 hc₁ hCV hcr hlam hα₀ hαc

/-! ### Section 13.3: keeping the exact range of the scalar -/

/-- **The linear transport of Section 13.3 and (e:passive)** (lines 2498–2508). With the
velocity of (e:backscalar), now known, solve `𝒯W = 0`, `W(t₀) = W_e(t₀) + u(t₀)`. Then
`0 ≤ W ≤ 1` (when the terminal value has this range) and the error `e = W_e + u - W` satisfies
`sup_t ‖e(t)‖_{C^i} ≤ e^{-𝓜'/2}`.

The orders `m'` (for Lemma `l:slow`) and `k` (for Lemma `l:backscalar`) depend on `i`. -/
theorem passive (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (K : OldConsts)
    (τ c₁ CV cr Cr lamlo lamhi c₃ : ℝ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hc₁ : 0 < c₁) (hCV : 0 < CV)
    (hcr : 0 < cr) (hlam : 0 < lamlo) (hc₃ : 0 < c₃) (i : ℕ) :
    ∃ m' k : ℕ, ∀ A : ℝ, ∃ Lm : ℝ,
      ∀ (L1 : ℝ) (j : ℕ) (lv : Level) (lamf : ℝ) (h : StripInput) (t0 : ℝ) (cf : Coeffs)
        (o : SlowOut) (u : ℝ → ℝ × ℝ → ℝ) (M k' : ℕ),
      lv = level L1 j → 1 ≤ L1 → 2 ≤ j → Lm ≤ lv.L → lamlo ≤ lamf → lamf ≤ lamhi →
      h.Admissible K τ c₁ CV lv → Joint lv lamf τ cr Cr h t0 cf →
      m' ≤ M → o.Good ϱ P lv h t0 cf M A → k ≤ k' →
      ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => u a.1 a.2) (Icc 0 t0 ×ˢ univ) →
      (∀ t ∈ Icc 0 t0, HkPlaneLe k' (u t) (exp (-c₃ * lv.L))) →
      (∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
        stripResidual ϱ lv ⟨h.M, h.F, h.b0, o.Ve, fun t => cutField ϱ lv.Rb (h.V1 t)⟩
            ⟨fun t z => o.We P t z + u t z, fun _ => 0⟩ t p =
          o.resE ϱ lv P h t p) →
      (∀ p, 0 ≤ o.We P t0 p + u t0 p ∧ o.We P t0 p + u t0 p ≤ 1) →
      ∃ W : ℝ → ℝ × ℝ → ℝ,
        ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => W a.1 a.2) (Icc 0 t0 ×ˢ univ) ∧
        (∀ p, W t0 p = o.We P t0 p + u t0 p) ∧
        -- `𝒯W = 0`
        (∀ t ∈ Ioo 0 t0, ∀ p : ℝ × ℝ,
          deriv (fun s => W s p) t +
            (2 * Frame.chi h.M h.F t * p.1 + Frame.bStar h.M h.F t * p.2) *
              fderiv ℝ (W t) p (1, 0) +
            fderiv ℝ (W t) p
              (lv.nu h.F t • Kd ϱ lv.d (fun z => o.We P t z + u t z) p + o.Ve t p +
                cutField ϱ lv.Rb (h.V1 t) p) = 0) ∧
        (∀ t ∈ Icc 0 t0, ∀ p, 0 ≤ W t p ∧ W t p ≤ 1) ∧
        -- (e:passive)
        ∀ t ∈ Icc 0 t0, ∀ n ≤ i, ∀ p : ℝ × ℝ,
          ‖iteratedFDeriv ℝ n (fun z => o.We P t z + u t z - W t z) p‖ ≤
            exp (-lv.calM' / 2) :=
  SQG.BackScalar.passive_proof ϱ P hP K τ c₁ CV cr Cr lamlo lamhi c₃ hτ hτ1 hc₁ hCV hcr hlam hc₃ i

/-! ### Section 13.4: estimates in the gap -/

/-- **(e:gapest)** (lines 2516–2521): if `θ_Z` is the scalar of a small graph, then
`‖K_d(θ_Z - b)‖_{C¹({|Y| ≤ 3γ})} ≤ C ‖Z‖_∞`, uniformly in `d ≥ d₀` and in `λ` (the graph is
`Z(λX, y)`). The gap `|Y| ≤ 3γ` is separated from the support of `θ_Z - b` when
`3γ ≤ lo/4` and `|Z| ≤ lo/2`. -/
theorem gap_est (ϱ : GevreyBump) (P : Profile) (hP : P.IsStrip) (γ : ℝ) (hγ : 0 < γ)
    (hγ' : 3 * γ ≤ P.lo / 4) :
    ∃ C₁ d₀ : ℝ, ∀ (d lam δ : ℝ) (Z : ℝ × ℝ → ℝ), d₀ ≤ d → 0 < lam → GraphOK P Z →
      ContinuousOn Z (univ ×ˢ P.E) → (∀ p : ℝ × ℝ, p.2 ∈ P.E → |Z p| ≤ δ) →
      ∀ z : ℝ × ℝ, |z.2| ≤ 3 * γ →
        ‖Kd ϱ d (fun w => physScalar P lam Z w - P.b w.2) z‖ ≤ C₁ * δ ∧
        ‖fderiv ℝ (Kd ϱ d (fun w => physScalar P lam Z w - P.b w.2)) z‖ ≤ C₁ * δ :=
  FinishAux.gap_est_core ϱ P hP γ hγ hγ'

/-- REAL PROOF: the arithmetic behind (e:matrixwave) for the lower left entry (lines 2523–2528
and 2224). If `A₂₁ = r κ + O(E r) + O(δ)` with `κ₀ ≤ κ ≤ κ₁` and `E ≤ κ₀/2`, then
`(κ₀/2) r - δ ≤ A₂₁ ≤ (κ₁ + κ₀/2) r + δ`. In the application `κ = λ_f² G_{λ_f}(pF)(0)`,
`E = C(r₀ + L^{-10})` and `δ = D^{-1/12} + L^C/Q ≤ L^{-100}`. -/
theorem wave_entry {x r κ κ₀ κ₁ E δ : ℝ} (hr : 0 ≤ r) (hκ₀ : κ₀ ≤ κ) (hκ₁ : κ ≤ κ₁)
    (hE : E ≤ κ₀ / 2) (hx : |x - r * κ| ≤ E * r + δ) :
    κ₀ / 2 * r - δ ≤ x ∧ x ≤ (κ₁ + κ₀ / 2) * r + δ := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have hEr : E * r ≤ κ₀ / 2 * r := mul_le_mul_of_nonneg_right hE hr
  have hκr : r * κ₀ ≤ r * κ := mul_le_mul_of_nonneg_left hκ₀ hr
  have hκr' : r * κ ≤ r * κ₁ := mul_le_mul_of_nonneg_left hκ₁ hr
  constructor <;> nlinarith

end SQG
