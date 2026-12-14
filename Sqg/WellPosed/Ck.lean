/-
Comparison of the operator norms of the iterated Fréchet derivatives of a smooth periodic
function on `ℝ × ℝ` with its iterated partial derivatives `pdw` and its Sobolev norms `Hs`:

* `abs_pdw_le_norm_iteratedFDeriv`: `|∂^w f| ≤ ‖D^{|w|} f‖`;
* `norm_iteratedFDeriv_le_Hs`: `‖D^k f(z)‖ ≤ 2^k √(sobC · Hs s f)` for `s ≥ k + 2`;
* `Hs_le_of_iteratedFDeriv_le`: `Hs s f ≤ C B²` if `‖D^i f‖ ≤ B` for all `i ≤ s`.

Everything in this file is proved (no `sorry`).
-/
import Sqg.WellPosed.Sobolev

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory
open scoped ContDiff

noncomputable section

namespace SQG

variable {f : ℝ × ℝ → ℝ}

/-- Iterated partial derivatives are values of the iterated Fréchet derivative. -/
lemma iteratedFDeriv_apply_dir (hf : SP f) {n : ℕ} (w : Fin n → Bool) (z : ℝ × ℝ) :
    iteratedFDeriv ℝ n f z (fun i => dir (w i)) = pdw (List.ofFn w) f z := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedFDeriv_succ_apply_right]
    have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.smooth.fderiv_right (by simp)
    have h2 := (ContinuousLinearMap.apply ℝ ℝ (dir (w (Fin.last n)))).iteratedFDeriv_comp_left
      (h1.contDiffAt (x := z)) (i := n) (by exact_mod_cast le_top)
    have h3 : (⇑(ContinuousLinearMap.apply ℝ ℝ (dir (w (Fin.last n)))) ∘ fderiv ℝ f) =
        pd (w (Fin.last n)) f := rfl
    rw [h3] at h2
    have h4 := ih (hf.pd (w (Fin.last n))) (fun i => w i.castSucc)
    rw [h2] at h4
    rw [List.ofFn_succ', List.concat_eq_append, pdw_append]
    exact h4

lemma abs_pdw_le_norm_iteratedFDeriv (hf : SP f) (w : List Bool) (z : ℝ × ℝ) :
    |pdw w f z| ≤ ‖iteratedFDeriv ℝ w.length f z‖ := by
  have h1 := iteratedFDeriv_apply_dir hf (fun i => w.get i) z
  rw [List.ofFn_get] at h1
  rw [← h1, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ w.length f z).le_opNorm _).trans (le_of_eq ?_)
  simp [norm_dir]

/-- A multilinear form on `ℝ × ℝ` is bounded by the sum of its values on the coordinate
directions. -/
lemma norm_le_sum_dir {k : ℕ} (φ : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℝ) :
    ‖φ‖ ≤ ∑ s : Finset (Fin k), |φ (fun i => dir (decide (i ∈ s)))| := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    fun m => ?_
  have hm : m = (fun i => (m i).1 • dir true) + (fun i => (m i).2 • dir false) := by
    funext i
    simp
  have h1 : φ m = ∑ s : Finset (Fin k),
      φ (s.piecewise (fun i => (m i).1 • dir true) (fun i => (m i).2 • dir false)) := by
    conv_lhs => rw [hm]
    exact φ.map_add_univ _ _
  have h2 : ∀ s : Finset (Fin k),
      s.piecewise (fun i => (m i).1 • dir true) (fun i => (m i).2 • dir false) =
        fun i => (if i ∈ s then (m i).1 else (m i).2) • dir (decide (i ∈ s)) := by
    intro s
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi]
  rw [h1, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [h2 s, φ.map_smul_univ, norm_smul, Real.norm_eq_abs, mul_comm, Real.norm_eq_abs,
    Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  split_ifs
  · exact norm_fst_le (m i)
  · exact norm_snd_le (m i)

/-- **Sobolev embedding** for the iterated Fréchet derivatives. -/
theorem norm_iteratedFDeriv_le_Hs (hf : SP f) {k s : ℕ} (hs : k + 2 ≤ s) (z : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ k f z‖ ≤ 2 ^ k * √(sobC * Hs s f) := by
  refine (norm_le_sum_dir _).trans ?_
  have h1 : ∀ S : Finset (Fin k),
      |iteratedFDeriv ℝ k f z (fun i => dir (decide (i ∈ S)))| ≤ √(sobC * Hs s f) := by
    intro S
    rw [iteratedFDeriv_apply_dir hf (fun i => decide (i ∈ S)) z]
    refine Real.abs_le_sqrt ?_
    exact sobolev_Hs hf (by rw [List.length_ofFn]; exact hs) z
  refine (Finset.sum_le_sum fun S _ => h1 S).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  push_cast
  rfl

/-- The Sobolev norms are bounded by the `C^s` norms. -/
theorem Hs_le_of_iteratedFDeriv_le (hf : SP f) {s : ℕ} {B : ℝ}
    (hB : ∀ i ≤ s, ∀ z, ‖iteratedFDeriv ℝ i f z‖ ≤ B) :
    Hs s f ≤ (words s).card * (B ^ 2 * volume.real Q) := by
  unfold Hs
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun w hw => ?_
  have hwl := mem_words.mp hw
  have h1 : ∀ z, pdw w f z ^ 2 ≤ B ^ 2 := by
    intro z
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_pdw_le_norm_iteratedFDeriv hf w z).trans (hB _ hwl z)) 2
  have h2 := setIntegral_Q_mono (h₁ := fun z => pdw w f z ^ 2) (h₂ := fun _ => B ^ 2)
    (by have := (hf.pdw w).continuous; fun_prop) continuous_const h1
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
  exact h2

end SQG
