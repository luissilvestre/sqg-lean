/-
Category B Classical External Results for the SQG Formalization.

Following `AGENTS.md` §2 and `lean_instructions.md` §§3–4, this module isolates established
textbook/literature theorems that are absent from Mathlib `v4.37.0-rc2` and whose development
from scratch would delay verification of the original mathematical contributions (Category C)
of `sqg.tex`.

RULES FOR THIS FILE:
1. ZERO custom `axiom` declarations. Every postponed classical result is stated as a `theorem`
   with `sorry`, so Lean's `#print axioms` transparently tracks `sorryAx` and every statement
   is type-checked by the kernel.
2. NEVER place an original mathematical contribution (Category C) of `sqg.tex` here.
3. Every declaration carries full metadata (precise statement, literature reference, hypotheses,
   role in `sqg.tex`, reason postponed, external Lean formalizations, difficulty estimate).
4. Keep imports shallow (`Sqg.Skeleton.Strip` only) to avoid Lake `.trace` warning blowup.

Contents (ALL FIVE Category B results are now **100% FORMALLY PROVED**, 0 `sorry`s,
strictly `[propext, Classical.choice, Quot.sound]`):
* **B1 — Local well-posedness and BKM/CMT continuation for periodic 2D SQG** (`sqg.tex` §5.1) —
  **BOTH FULLY PROVED** in `Sqg/CMT/{Smooth,Picard,LocalExist,LogVel,BKMBound,Main}.lean`:
  - `CMT_local_existence` (B1a — proved via `SQG.CMT.CMT_local_existence_proved`)
  - `CMT_bkm_criterion` (B1b — proved via `SQG.CMT.CMT_bkm_criterion_proved`)
* **B2 — Calderón–Zygmund $L^2$ and $L^p$ singular-integral bounds** (`sqg.tex` §2.1 `(e:riesz)`,
  §4 line 784) — **ALL THREE FULLY PROVED** in `Sqg/CZ/{KdL2,KdLp,VelLp}.lean`:
  - `CZ_Kd_L2_bound` (B2a — proved via `SQG.CZ.Kd_L2_bound_proved`)
  - `CZ_velocity_Lp_bound` (B2b — proved via `SQG.CZ.velocity_Lp_bound_proved`)
  - `CZ_Kd_Lp_bound` (B2c — proved via `SQG.CZ.Kd_Lp_bound_proved`)
-/
import Sqg.Skeleton.Strip
import Sqg.CZ.VelLp
import Sqg.CMT.Main

open Real Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

/-! ### B1: Local existence and CMT/BKM continuation for smooth periodic 2D SQG (`sqg.tex` §5.1) -/

/-- **Category B1a — Local smooth existence for 2D periodic SQG.**

* **Mathematical statement:** Every smooth `2π`-periodic initial datum `θ₀ ∈ C^∞(𝕋²)` admits a
  smooth solution `θ` of the 2D SQG equation `θ_t + u · ∇θ = 0`, `u = ∇^⊥(-Δ)^{-1/2} θ` on
  `[0, T)` for some `T > 0`.
* **Literature reference:** P. Constantin, A. J. Majda, and E. Tabak, *Formation of strong fronts
  in the 2-D quasigeostrophic thermal active scalar*, Nonlinearity **7** (1994), 1495–1533,
  §2–§3; also `sqg.tex` §5.1, lines 813–823.
* **Hypotheses:** `ContDiff ℝ ∞ θ₀` and `Periodic2 θ₀`.
* **Role in `sqg.tex`:** Establishes that the maximal smooth existence time `T_*` in Theorem 1.1
  (`t:main`) is strictly positive (`T_* > 0`). Not needed by `SQG.sqg_blowup`, which proves
  non-existence on `[0, T)` by contradiction; used only to form `SQG.sqg_blowup_full`.
* **Reason postponed:** Standard Galerkin / Fourier-truncation construction with $H^m$ ($m ≥ 4$)
  commutator energy estimates and compactness. Uniqueness and $C^∞$ continuous dependence are
  already proved in `Sqg/WellPosed/`; local existence is classical textbook PDE theory.
* **Existing formalizations:** None in Mathlib `v4.37.0-rc2` or compatible Lean 4 repositories
  (see `LIBRARIES.md`).
* **Difficulty:** Medium–Hard (~800–1,500 lines using `Sqg/WellPosed/` Sobolev/commutator bounds
  + finite-dimensional Galerkin ODE + Arzelà–Ascoli). -/
theorem CMT_local_existence {θ₀ : ℝ × ℝ → ℝ} (hsm : ContDiff ℝ ∞ θ₀) (hper : Periodic2 θ₀) :
    ∃ T : ℝ, 0 < T ∧ ∃ θ : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution θ₀ T θ :=
  SQG.CMT.CMT_local_existence_proved hsm hper

/-- **Category B1b — Constantin–Majda–Tabak / Beale–Kato–Majda continuation criterion for 2D SQG.**

* **Mathematical statement:** Let `θ` be a smooth solution of 2D periodic SQG on `[0, T_*)` with
  `T_* > 0`. If `∫_0^{T_*} ‖∇θ(t, ·)‖_{L^∞} dt < ∞` (formulated cleanly as an `ENNReal` Lebesgue
  integral over `[0, T_*)` of `⨆ x, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖` being `≠ ⊤`, avoiding any
  real-valued `sSup` junk value), then the solution extends smoothly past `T_*`: there exist
  `T' > T_*` and a smooth solution on `[0, T')`.
* **Literature reference:** P. Constantin, A. J. Majda, and E. Tabak, *Formation of strong fronts
  in the 2-D quasigeostrophic thermal active scalar*, Nonlinearity **7** (1994), 1495–1533,
  Theorem 1 (p. 1500), analogous to J. T. Beale, T. Kato, and A. Majda, *Remarks on the breakdown
  of smooth solutions for the 3-D Euler equations*, Comm. Math. Phys. **94** (1984), 61–66; also
  `sqg.tex` §5.1, lines 825–830.
* **Hypotheses:** `ContDiff ℝ ∞ θ₀`, `Periodic2 θ₀`, `0 < Tstar`, `IsSmoothSolution θ₀ Tstar θ`,
  and `(∫⁻ t in Ico 0 Tstar, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖) ≠ ⊤`.
* **Role in `sqg.tex`:** Deduces `∫_0^{T_*} ‖∇θ(t, ·)‖_{L^∞} dt = +∞` at the finite maximal time
  `T_*` in Theorem 1.1 (`t:main`), combining with `SQG.sqg_blowup` in `SQG.sqg_blowup_full`.
* **Reason postponed:** Requires Littlewood–Paley / dyadic annulus decomposition of `∇𝒰θ` with
  uniform $L^1$ kernel bounds, the logarithmic BKM Grönwall inequality for `log(2 + ‖θ‖_{H^4})`,
  and continuation from bounded $H^4$ norm.
* **Existing formalizations:** None in Mathlib `v4.37.0-rc2` or compatible Lean 4 repositories
  (see `LIBRARIES.md`).
* **Difficulty:** Hard (~1,000–2,000 lines). -/
theorem CMT_bkm_criterion {θ₀ : ℝ × ℝ → ℝ} (hsm : ContDiff ℝ ∞ θ₀) (hper : Periodic2 θ₀)
    {Tstar : ℝ} (hT : 0 < Tstar) {θ : ℝ → ℝ × ℝ → ℝ} (hsol : IsSmoothSolution θ₀ Tstar θ)
    (hfin : (∫⁻ t in Ico 0 Tstar, ⨆ x : ℝ × ℝ, ENNReal.ofReal ‖fderiv ℝ (θ t) x‖) ≠ ⊤) :
    ∃ T' : ℝ, Tstar < T' ∧ ∃ θ' : ℝ → ℝ × ℝ → ℝ, IsSmoothSolution θ₀ T' θ' :=
  SQG.CMT.CMT_bkm_criterion_proved hsm hper hT hsol hfin

/-! ### B2: Calderón–Zygmund $L^2$ and $L^p$ singular-integral bounds (`sqg.tex` §2.1, §4) -/

/-- **Category B2a — Uniform $L^2(\mathbb{R}^2)$ boundedness of the cut-off near-field operator
`K_d` (`sqg.tex` §2.1, eq. `(e:riesz)`, first inequality).**

* **Mathematical statement:** For a fixed Gevrey bump `ϱ`, there exists `C` independent of `d > 0`
  such that `‖K_d f‖_{L^2(ℝ²)}^2 ≤ C ‖f‖_{L^2(ℝ²)}^2` for all `f ∈ C^1_c(ℝ²)`.
* **Literature reference:** E. M. Stein, *Singular Integrals and Differentiability Properties of
  Functions*, Princeton Univ. Press (1970), Ch. II; `sqg.tex` §2.1, eq. `(e:riesz)` (lines
  247–252). By scaling one reduces to `d = 1`; the Fourier multiplier is bounded via oddness at
  low frequencies and subtraction of the full Riesz transform at high frequencies, then Plancherel
  yields the $L^2$ bound.
* **Hypotheses:** `0 < d`, `ContDiff ℝ 1 f`, `HasCompactSupport f`.
* **Role in `sqg.tex`:** Used in Lemma 4.3 (`Sqg/Local/Three.lean:comparison`) and §5.4 to bound
  `K_d(q - W)` in $L^2$; matches `Sqg/Choice/Kernel.lean:Kd_L2_bound` verbatim.
* **Reason postponed:** Classical Fourier-multiplier / Plancherel bound on `ℝ²`.
* **Existing formalizations:** Mathlib `v4.37.0-rc2` has `MeasureTheory.Lp.fourierTransformₗᵢ`
  (Plancherel on $L^2(\mathbb{R}^n)$), but lacks truncated Riesz multiplier bounds;
  `BlowupZoo` has `CZCore` for Calderon–Zygmund operators on `v4.29` (see `LIBRARIES.md`).
* **Difficulty:** Medium (~300–600 lines via scaling to `d = 1` + Plancherel). -/
theorem CZ_Kd_L2_bound (ϱ : GevreyBump) :
    ∃ C : ℝ, ∀ d : ℝ, 0 < d → ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      Integrable (fun z => ‖Kd ϱ d f z‖ ^ 2) ∧
      ∫ z, ‖Kd ϱ d f z‖ ^ 2 ≤ C * ∫ z, f z ^ 2 :=
  SQG.CZ.Kd_L2_bound_proved ϱ

/-- **Category B2b — Periodic Riesz transform $L^p(\mathbb{T}^2)$ bound with explicit $O(p)$
constant (`sqg.tex` §2.1, eq. `(e:riesz)`, second inequality).**

* **Mathematical statement:** There exists an absolute constant `C` such that for all `3 ≤ p < ∞`
  and every smooth `2π`-periodic `f : ℝ² → ℝ` with SQG velocity `u = 𝒰 f`,
  `∫_{[-π,π]²} ‖u(z)‖^p dz ≤ (C p)^p ∫_{[-π,π]²} |f(z)|^p dz`.
  Note that `Icc (-π) π ×ˢ Icc (-π) π` is definitionally equal (`rfl`) to `cell` in
  `Sqg/Torus/Kernel.lean`, so this matches `Sqg/Choice/Kernel.lean:velocity_Lp_bound` verbatim.
* **Literature reference:** E. M. Stein, *Singular Integrals and Differentiability Properties of
  Functions*, Princeton Univ. Press (1970), Ch. II & Ch. VII; L. Grafakos, *Classical Fourier
  Analysis* (3rd ed., 2014), §5.1–§5.2 (Calderón–Zygmund weak-$L^1$ bound + Marcinkiewicz
  interpolation + duality yielding the linear-in-`p` growth as `p → ∞`); `sqg.tex` §2.1,
  eq. `(e:riesz)` (lines 247–252).
* **Hypotheses:** `3 ≤ p`, `ContDiff ℝ ∞ f`, `Periodic2 f`, `IsSQGVelocity f u`.
* **Role in `sqg.tex`:** Crucial in Lemma 4.1 (`Sqg/Local/Three.lean:old_mass`, with `p = 𝓜^4`),
  Lemma 4.3 (`comparison`, with `p = 𝓜^2`), and Remark 4.4 (`first_compare`) to control large-$L^p$
  norms of the velocity via Hölder's inequality.
* **Reason postponed:** Requires Calderón–Zygmund decomposition, weak-$L^1$ singular-integral
  estimate, Marcinkiewicz real interpolation with explicit $p$-dependence, and duality.
* **Existing formalizations:** Absent from Mathlib `v4.37.0-rc2`; partial ingredients exist in
  `fpvandoorn/carleson` (`RealInterpolation`) and `BlowupZoo` (`CZCore`), both on older
  toolchains (see `LIBRARIES.md`).
* **Difficulty:** Hard (~1,500–3,000 lines). -/
theorem CZ_velocity_Lp_bound :
    ∃ C : ℝ, ∀ p : ℝ, 3 ≤ p → ∀ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ f →
      Periodic2 f → IsSQGVelocity f u →
      ∫ z in Icc (-π) π ×ˢ Icc (-π) π, ‖u z‖ ^ p ≤
        (C * p) ^ p * ∫ z in Icc (-π) π ×ˢ Icc (-π) π, |f z| ^ p :=
  SQG.CZ.velocity_Lp_bound_proved

/-- **Category B2c — Uniform-in-`d` $L^p(\mathbb{R}^2)$ Calderón–Zygmund bound for `K_d`
(`sqg.tex` §4, Lemma 4.3, line 784).**

* **Mathematical statement:** For a fixed Gevrey bump `ϱ`, there exists `C` independent of
  `d > 0` and `p ≥ 2` such that for all `f ∈ C^1_c(ℝ²)`,
  `‖K_d f‖_{L^p(ℝ²)}^p ≤ (C p)^p ‖f‖_{L^p(ℝ²)}^p`.
* **Literature reference:** E. M. Stein, *Singular Integrals and Differentiability Properties of
  Functions*, Princeton Univ. Press (1970), Ch. II; L. Grafakos, *Classical Fourier Analysis*
  (3rd ed., 2014), §5.1–§5.2; `sqg.tex` §4, line 784 ("We use `‖K_{δ d₁} v‖_p ≤ C p`, uniformly
  in the radius. This follows as in `(e:riesz)` from the uniform `L²` estimate and the size and
  first derivative bounds `C|z|^{-2}`, `C|z|^{-3}` for the kernel.").
* **Hypotheses:** `0 < d`, `2 ≤ p`, `ContDiff ℝ 1 f`, `HasCompactSupport f`.
* **Role in `sqg.tex`:** Used in Lemma 4.3 (`Sqg/Local/Three.lean:comparison`, line 784, with
  `p = 𝓜^2`) to bound the `K_{δ d₁} v` contribution in the moving-height iteration `(e:miteration)`.
* **Reason postponed:** Same Calderón–Zygmund weak-$L^1$ + Marcinkiewicz interpolation + duality
  infrastructure as B2b, uniform in the cutoff radius `d` by scaling.
* **Existing formalizations:** Absent from Mathlib `v4.37.0-rc2` (see `LIBRARIES.md`).
* **Difficulty:** Hard (~1,500–3,000 lines, shared with B2b). -/
theorem CZ_Kd_Lp_bound (ϱ : GevreyBump) :
    ∃ C : ℝ, ∀ d : ℝ, 0 < d → ∀ p : ℝ, 2 ≤ p →
      ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
        Integrable (fun z => ‖Kd ϱ d f z‖ ^ p) ∧
        ∫ z, ‖Kd ϱ d f z‖ ^ p ≤ (C * p) ^ p * ∫ z, |f z| ^ p :=
  SQG.CZ.Kd_Lp_bound_proved ϱ

end SQG
