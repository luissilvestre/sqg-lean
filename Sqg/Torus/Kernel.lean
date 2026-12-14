/-
`sqg.tex`, Section 2.1: the periodic kernel `k` of the velocity operator
`𝒰 = J∇(-Δ)^{-1/2}` and the estimate (e:k).

"Periodize the Euclidean kernel, grouping opposite translates together."
The Euclidean kernel is `J∇(1/(2π|z|)) = -Jz/(2π|z|³)`, with `J(z₁, z₂) = (-z₂, z₁)`.

STATEMENT CHANGES: none. The definitions and the statements of the seven theorems
(`summable_kernelTerm`, `velKernel_odd`, `velKernel_periodic`, `velKernel_contDiffOn`,
`velKernel_bound`, `kernelTail_bound`, `kernelTail_contDiffOn`) are as originally stated; only
the definition of `kernelTail` was moved up in the file. All statements hold at the lattice
points too, with the junk value `euclidKernel 0 = 0`.

Auxiliary lemmas are in the namespace `SQG.KernelAux`. The main ones:
* `KernelAux.euclidKernel_bound`: `‖D^n K(z)‖ ≤ C^(n+1) n! / |z|^(n+2)` for the Euclidean
  kernel, from analyticity at `(1, 0)` and the rotation and dilation symmetries;
* `KernelAux.norm_euclidKernel_le`, `KernelAux.euclidKernel_neg`,
  `KernelAux.euclidKernel_contDiffAt`, `KernelAux.euclidKernel_analyticAt`;
* `KernelAux.norm_kernelTerm_le`: the grouped term is `O(|z| |n|⁻³)`;
* `KernelAux.tendsto_box_sum`: `velKernel z` is the limit of the symmetric square partial sums
  `∑_{|n|_∞ ≤ N} K(z + 2πn)`;
* `KernelAux.velKernel_add_latticePt`: `velKernel (z + latticePt m) = velKernel z`;
* `KernelAux.velKernel_swap`: the symmetry under exchange of the coordinates;
* `KernelAux.kernelTail_contDiffAt`: the tail is smooth at every `z` with `‖z‖ < 2π`;
* `KernelAux.velKernel_eq_add`: `velKernel = euclidKernel + kernelTail`.
-/
import Sqg.Defs
import Sqg.Torus.Kernel.Series

open Real Set MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

/-- The Euclidean length of a point of the plane. (The norm of `ℝ × ℝ` in Mathlib is the
maximum of the absolute values of the coordinates.) -/
def elen (z : ℝ × ℝ) : ℝ := √(z.1 ^ 2 + z.2 ^ 2)

/-- The kernel of `𝒰` in the plane: `-Jz/(2π|z|³) = (z₂, -z₁)/(2π|z|³)`. -/
def euclidKernel (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.2 / (2 * π * elen z ^ 3), -z.1 / (2 * π * elen z ^ 3))

/-- The point `2πn` of the lattice of periods. -/
def latticePt (n : ℤ × ℤ) : ℝ × ℝ := (2 * π * n.1, 2 * π * n.2)

/-- The term of the periodization attached to the pair of opposite translates `±2πn`. -/
def kernelTerm (z : ℝ × ℝ) (n : ℤ × ℤ) : ℝ × ℝ :=
  if n = 0 then 0
  else (1 / 2 : ℝ) • (euclidKernel (z + latticePt n) + euclidKernel (z - latticePt n))

/-- The periodic kernel `k` of the velocity operator `𝒰` on the torus. -/
def velKernel (z : ℝ × ℝ) : ℝ × ℝ := euclidKernel z + ∑' n : ℤ × ℤ, kernelTerm z n

/-- The complement of the lattice of periods. -/
def offLattice : Set (ℝ × ℝ) := {z | ∀ n : ℤ × ℤ, z ≠ latticePt n}

/-- The period square centered at the origin. -/
def cell : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-π) π

/-- The part of the kernel that is regular at the origin: `k` minus the Euclidean kernel. -/
def kernelTail (z : ℝ × ℝ) : ℝ × ℝ := ∑' n : ℤ × ℤ, kernelTerm z n

namespace KernelAux

/-! ### Elementary properties of the Euclidean kernel -/

lemma elen_nonneg (z : ℝ × ℝ) : 0 ≤ elen z := Real.sqrt_nonneg _

lemma norm_le_elen (z : ℝ × ℝ) : ‖z‖ ≤ elen z := by
  rw [Prod.norm_def, elen]
  apply max_le
  · apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg z.2]
  · apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg z.1]

lemma elen_le (z : ℝ × ℝ) : elen z ≤ 2 * ‖z‖ := by
  have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
  rw [elen]
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [sq_abs z.1, sq_abs z.2, abs_nonneg z.1, abs_nonneg z.2]

lemma elen_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < elen z :=
  lt_of_lt_of_le (norm_pos_iff.2 hz) (norm_le_elen z)

lemma elen_neg (z : ℝ × ℝ) : elen (-z) = elen z := by simp [elen]

lemma euclidKernel_zero : euclidKernel 0 = 0 := by simp [euclidKernel]

lemma euclidKernel_neg (z : ℝ × ℝ) : euclidKernel (-z) = -euclidKernel z := by
  simp [euclidKernel, elen_neg, neg_div]

lemma norm_euclidKernel_le (w : ℝ × ℝ) : ‖euclidKernel w‖ ≤ 1 / elen w ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [euclidKernel_zero, norm_zero]; positivity
  have he := elen_pos hw
  have h1 : |w.1| ≤ elen w := (norm_fst_le w).trans (norm_le_elen w)
  have h2 : |w.2| ≤ elen w := (norm_snd_le w).trans (norm_le_elen w)
  have key : ∀ t : ℝ, |t| ≤ elen w → |t / (2 * π * elen w ^ 3)| ≤ 1 / elen w ^ 2 := by
    intro t ht
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π * elen w ^ 3),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hpi : (1 : ℝ) ≤ 2 * π := by linarith [pi_gt_three]
    calc |t| * elen w ^ 2 ≤ elen w * elen w ^ 2 := by gcongr
      _ = 1 * elen w ^ 3 := by ring
      _ ≤ 2 * π * elen w ^ 3 := by gcongr
      _ = 1 * (2 * π * elen w ^ 3) := by ring
  rw [euclidKernel, Prod.norm_def]
  exact max_le (key _ h2) (by rw [neg_div, norm_neg]; exact key _ h1)

lemma euclidKernel_analyticAt {z : ℝ × ℝ} (hz : z ≠ 0) : AnalyticAt ℝ euclidKernel z := by
  have hpos : 0 < z.1 ^ 2 + z.2 ^ 2 := by
    have := elen_pos hz; rw [elen] at this; exact Real.sqrt_pos.1 this
  have hq : AnalyticAt ℝ (fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2) z :=
    (analyticAt_fst.pow 2).add (analyticAt_snd.pow 2)
  have he : AnalyticAt ℝ elen z := 
    AnalyticAt.comp (g := Real.sqrt) (f := fun w : ℝ × ℝ => w.1 ^ 2 + w.2 ^ 2)
      (analyticAt_sqrt hpos) hq
  have hden : AnalyticAt ℝ (fun w => 2 * π * elen w ^ 3) z := analyticAt_const.mul (he.pow 3)
  have hne : 2 * π * elen z ^ 3 ≠ 0 := by have := elen_pos hz; positivity
  exact (analyticAt_snd.div hden hne).prod ((analyticAt_fst.neg).div hden hne)

lemma euclidKernel_contDiffAt {z : ℝ × ℝ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ euclidKernel z :=
  (euclidKernel_analyticAt hz).contDiffAt

/-- The rotation and dilation of the plane taking `(1, 0)` to `(a, b)`. -/
def rotMap (a b : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (b • ContinuousLinearMap.fst ℝ ℝ ℝ + a • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma rotMap_apply (a b : ℝ) (w : ℝ × ℝ) :
    rotMap a b w = (a * w.1 - b * w.2, b * w.1 + a * w.2) := by
  simp [rotMap]

lemma norm_rotMap_le (a b : ℝ) : ‖rotMap a b‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [rotMap_apply, Prod.norm_def]
  have h1 : |w.1| ≤ ‖w‖ := norm_fst_le w
  have h2 : |w.2| ≤ ‖w‖ := norm_snd_le w
  apply max_le
  · calc ‖a * w.1 - b * w.2‖ ≤ ‖a * w.1‖ + ‖b * w.2‖ := norm_sub_le _ _
      _ = |a| * |w.1| + |b| * |w.2| := by simp
      _ ≤ |a| * ‖w‖ + |b| * ‖w‖ := by gcongr
      _ = (|a| + |b|) * ‖w‖ := by ring
  · calc ‖b * w.1 + a * w.2‖ ≤ ‖b * w.1‖ + ‖a * w.2‖ := norm_add_le _ _
      _ = |b| * |w.1| + |a| * |w.2| := by simp
      _ ≤ |b| * ‖w‖ + |a| * ‖w‖ := by gcongr
      _ = (|a| + |b|) * ‖w‖ := by ring

lemma elen_rotMap (a b : ℝ) (w : ℝ × ℝ) : elen (rotMap a b w) = elen (a, b) * elen w := by
  rw [rotMap_apply, elen, elen, elen, ← Real.sqrt_mul (by positivity)]
  congr 1; ring

lemma euclidKernel_rotMap (a b : ℝ) (h : (a, b) ≠ (0 : ℝ × ℝ)) (w : ℝ × ℝ) :
    euclidKernel (rotMap a b w) = (elen (a, b) ^ 3)⁻¹ • rotMap a b (euclidKernel w) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [euclidKernel_zero]
  have hr := elen_pos h
  have he := elen_pos hw
  rw [euclidKernel, elen_rotMap, rotMap_apply, rotMap_apply, euclidKernel]
  ext
  · simp only [Prod.smul_mk, smul_eq_mul]
    field_simp
    ring
  · simp only [Prod.smul_mk, smul_eq_mul]
    field_simp
    ring

/-- **Cauchy estimates for the Euclidean kernel**, from analyticity at `(1, 0)` and the
symmetries of the kernel under rotations and dilations. -/
theorem euclidKernel_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      ‖iteratedFDeriv ℝ n euclidKernel z‖
        ≤ C ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2) := by
  obtain ⟨C₀, hC₀, hb⟩ := exists_iteratedFDeriv_bound_of_analyticAt
    (euclidKernel_analyticAt (z := (1, 0)) (by simp))
  refine ⟨2 * C₀, by linarith, fun n z hz => ?_⟩
  set r := elen z with hr
  have hrpos : 0 < r := elen_pos hz
  have hr2 : z.1 ^ 2 + z.2 ^ 2 = r ^ 2 := by
    rw [hr, elen, Real.sq_sqrt (by positivity)]
  have hz1 : |z.1| ≤ r := (norm_fst_le z).trans (norm_le_elen z)
  have hz2 : |z.2| ≤ r := (norm_snd_le z).trans (norm_le_elen z)
  set A := rotMap z.1 z.2 with hA
  set B := (r ^ 2)⁻¹ • rotMap z.1 (-z.2) with hB
  have hBz : B z = (1, 0) := by
    rw [hB, smul_apply, rotMap_apply]
    ext
    · simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
      linarith
    · simp only [Prod.smul_mk, smul_eq_mul]
      ring
  have hAB : ∀ w, A (B w) = w := by
    intro w
    rw [hB, smul_apply, map_smul, hA, rotMap_apply, rotMap_apply]
    ext
    · simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
      linear_combination w.1 * hr2
    · simp only [Prod.smul_mk, smul_eq_mul]
      field_simp
      linear_combination w.2 * hr2
  have hfun : euclidKernel = ((r ^ 3)⁻¹ • A) ∘ (euclidKernel ∘ B) := by
    funext w
    simp only [Function.comp_apply, smul_apply]
    rw [hA, ← euclidKernel_rotMap z.1 z.2 hz, ← hA, hAB]
  have h0 : IsOpen ({0}ᶜ : Set (ℝ × ℝ)) := isOpen_compl_singleton
  have hK : ContDiffOn ℝ ∞ euclidKernel {0}ᶜ := fun w hw =>
    (euclidKernel_contDiffAt hw).contDiffWithinAt
  have hpre : IsOpen (B ⁻¹' {0}ᶜ) := h0.preimage B.continuous
  have hzpre : z ∈ B ⁻¹' {0}ᶜ := by simp [hBz]
  have h1 : iteratedFDeriv ℝ n (euclidKernel ∘ B) z
      = (iteratedFDeriv ℝ n euclidKernel (1, 0)).compContinuousLinearMap fun _ => B := by
    have := B.iteratedFDerivWithin_comp_right hK h0.uniqueDiffOn hpre.uniqueDiffOn (x := z)
      (by simp [hBz]) (i := n) (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen n hpre hzpre,
      iteratedFDerivWithin_of_isOpen n h0 (by simp [hBz]), hBz] at this
    exact this
  have hcd : ContDiffAt ℝ n (euclidKernel ∘ B) z :=
    ((hK.comp_continuousLinearMap B).contDiffAt (hpre.mem_nhds hzpre)).of_le
      (by exact_mod_cast le_top)
  have h2 : iteratedFDeriv ℝ n euclidKernel z = ((r ^ 3)⁻¹ • A).compContinuousMultilinearMap
      ((iteratedFDeriv ℝ n euclidKernel (1, 0)).compContinuousLinearMap fun _ => B) := by
    conv_lhs => rw [hfun]
    rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hcd le_rfl, h1]
  have hnA : ‖(r ^ 3)⁻¹ • A‖ ≤ 2 / r ^ 2 := by
    rw [norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hrpos.le]
    have : ‖A‖ ≤ 2 * r := (norm_rotMap_le _ _).trans (by linarith)
    calc (r ^ 3)⁻¹ * ‖A‖ ≤ (r ^ 3)⁻¹ * (2 * r) := by gcongr
      _ = 2 / r ^ 2 := by field_simp
  have hnB : ‖B‖ ≤ 2 / r := by
    rw [hB, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hrpos.le]
    have : ‖rotMap z.1 (-z.2)‖ ≤ 2 * r :=
      (norm_rotMap_le _ _).trans (by rw [abs_neg]; linarith)
    calc (r ^ 2)⁻¹ * ‖rotMap z.1 (-z.2)‖ ≤ (r ^ 2)⁻¹ * (2 * r) := by gcongr
      _ = 2 / r := by field_simp
  rw [h2]
  calc ‖((r ^ 3)⁻¹ • A).compContinuousMultilinearMap
        ((iteratedFDeriv ℝ n euclidKernel (1, 0)).compContinuousLinearMap fun _ => B)‖
      ≤ ‖(r ^ 3)⁻¹ • A‖ *
        ‖(iteratedFDeriv ℝ n euclidKernel (1, 0)).compContinuousLinearMap fun _ => B‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ (2 / r ^ 2) * (C₀ ^ (n + 1) * (n.factorial : ℝ) * (2 / r) ^ n) := by
        gcongr
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
        exact hb n
    _ = (2 * C₀) ^ (n + 1) * (n.factorial : ℝ) / r ^ (n + 2) := by
        rw [div_pow]
        field_simp
        ring

/-! ### The terms of the periodization -/

lemma norm_latticePt (n : ℤ × ℤ) : ‖latticePt n‖ = 2 * π * ‖n‖ := by
  have h : (0 : ℝ) ≤ 2 * π := by positivity
  simp only [latticePt, Prod.norm_def, Real.norm_eq_abs, Int.norm_eq_abs, abs_mul,
    abs_of_nonneg h]
  rw [mul_max_of_nonneg _ _ h]

lemma one_le_norm_int2 {n : ℤ × ℤ} (hn : n ≠ 0) : 1 ≤ ‖n‖ := by
  have h : n.1 ≠ 0 ∨ n.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hn (Prod.ext hcon.1 hcon.2)
  rcases h with h | h
  · have h1 : (1 : ℝ) ≤ |(n.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h
    exact h1.trans (by rw [← Int.norm_eq_abs]; exact norm_fst_le n)
  · have h1 : (1 : ℝ) ≤ |(n.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h
    exact h1.trans (by rw [← Int.norm_eq_abs]; exact norm_snd_le n)

lemma latticePt_neg (n : ℤ × ℤ) : latticePt (-n) = -latticePt n := by
  simp [latticePt]

lemma kernelTerm_zero (z : ℝ × ℝ) : kernelTerm z 0 = 0 := by simp [kernelTerm]

lemma kernelTerm_of_ne (z : ℝ × ℝ) {n : ℤ × ℤ} (hn : n ≠ 0) :
    kernelTerm z n
      = (1 / 2 : ℝ) • (euclidKernel (z + latticePt n) + euclidKernel (z - latticePt n)) := by
  simp [kernelTerm, hn]

lemma contDiffAt_euclidKernel_add {z a : ℝ × ℝ} (h : z + a ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => euclidKernel (z + a)) z :=
  ContDiffAt.comp z (euclidKernel_contDiffAt h) (contDiffAt_id.add contDiffAt_const)

lemma contDiffAt_euclidKernel_sub {z a : ℝ × ℝ} (h : z - a ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => euclidKernel (z - a)) z :=
  ContDiffAt.comp z (euclidKernel_contDiffAt h) (contDiffAt_id.sub contDiffAt_const)

lemma kernelTerm_contDiffAt {n : ℤ × ℤ} {z : ℝ × ℝ}
    (h1 : z + latticePt n ≠ 0) (h2 : z - latticePt n ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => kernelTerm z n) z := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [kernelTerm_zero]; exact contDiffAt_const
  · simp only [kernelTerm_of_ne _ hn]
    exact ((contDiffAt_euclidKernel_add h1).add (contDiffAt_euclidKernel_sub h2)).const_smul _

lemma iteratedFDeriv_kernelTerm {n : ℤ × ℤ} (hn : n ≠ 0) (m : ℕ) {z : ℝ × ℝ}
    (h1 : z + latticePt n ≠ 0) (h2 : z - latticePt n ≠ 0) :
    iteratedFDeriv ℝ m (fun z => kernelTerm z n) z =
      (1 / 2 : ℝ) • (iteratedFDeriv ℝ m euclidKernel (z + latticePt n)
        + iteratedFDeriv ℝ m euclidKernel (z - latticePt n)) := by
  have hf : (fun z => kernelTerm z n) = (1 / 2 : ℝ) •
      ((fun z => euclidKernel (z + latticePt n)) + (fun z => euclidKernel (z - latticePt n))) := by
    funext z; simp [kernelTerm_of_ne _ hn]
  have c1 : ContDiffAt ℝ m (fun z => euclidKernel (z + latticePt n)) z :=
    (contDiffAt_euclidKernel_add h1).of_le (by exact_mod_cast le_top)
  have c2 : ContDiffAt ℝ m (fun z => euclidKernel (z - latticePt n)) z :=
    (contDiffAt_euclidKernel_sub h2).of_le (by exact_mod_cast le_top)
  rw [hf, iteratedFDeriv_const_smul_apply (f := (fun z => euclidKernel (z + latticePt n))
      + (fun z => euclidKernel (z - latticePt n))) (c1.add c2), iteratedFDeriv_add_apply c1 c2,
    iteratedFDeriv_comp_add_right, iteratedFDeriv_comp_sub]

/-- The Cauchy estimates in terms of a lower bound for the (maximum) norm. -/
lemma euclidKernel_bound_of_le {C : ℝ}
    (hC : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      ‖iteratedFDeriv ℝ n euclidKernel z‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2))
    (hC1 : 1 ≤ C) (m : ℕ) {w : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hw : ρ ≤ ‖w‖) :
    ‖iteratedFDeriv ℝ m euclidKernel w‖ ≤ C ^ (m + 1) * (m.factorial : ℝ) / ρ ^ (m + 2) := by
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hρ.trans_le hw)
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC1
  refine (hC m w hw0).trans ?_
  have : ρ ≤ elen w := hw.trans (norm_le_elen w)
  gcongr

lemma norm_iteratedFDeriv_kernelTerm_le {C : ℝ}
    (hC : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      ‖iteratedFDeriv ℝ n euclidKernel z‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2))
    (hC1 : 1 ≤ C) {n : ℤ × ℤ} (hn : n ≠ 0) (m : ℕ) {z : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : ρ ≤ ‖z + latticePt n‖) (h2 : ρ ≤ ‖z - latticePt n‖) :
    ‖iteratedFDeriv ℝ m (fun z => kernelTerm z n) z‖
      ≤ C ^ (m + 1) * (m.factorial : ℝ) / ρ ^ (m + 2) := by
  rw [iteratedFDeriv_kernelTerm hn m (norm_pos_iff.1 (hρ.trans_le h1))
    (norm_pos_iff.1 (hρ.trans_le h2)), norm_smul]
  have e1 := euclidKernel_bound_of_le hC hC1 m hρ h1
  have e2 := euclidKernel_bound_of_le hC hC1 m hρ h2
  have e3 := norm_add_le (iteratedFDeriv ℝ m euclidKernel (z + latticePt n))
    (iteratedFDeriv ℝ m euclidKernel (z - latticePt n))
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

/-- The cancellation between opposite translates: the grouped term is `O(|z| |n|⁻³)`. -/
lemma norm_kernelTerm_le {C : ℝ}
    (hC : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      ‖iteratedFDeriv ℝ n euclidKernel z‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2))
    (hC1 : 1 ≤ C) {n : ℤ × ℤ} (hn : n ≠ 0) {z : ℝ × ℝ} (hz : ‖z‖ < ‖latticePt n‖) :
    ‖kernelTerm z n‖ ≤ C ^ 2 * ‖z‖ / (‖latticePt n‖ - ‖z‖) ^ 3 := by
  set L := latticePt n with hL
  set ρ := ‖L‖ - ‖z‖ with hρdef
  have hρ : 0 < ρ := sub_pos.2 hz
  have hball : ∀ w ∈ Metric.closedBall L ‖z‖, ρ ≤ ‖w‖ := by
    intro w hw
    rw [mem_closedBall_iff_norm] at hw
    have := norm_sub_norm_le L w
    rw [norm_sub_rev] at this
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := euclidKernel)
    (s := Metric.closedBall L ‖z‖) (C := C ^ 2 / ρ ^ 3) (x := L - z) (y := L + z)
    (fun w hw => (euclidKernel_contDiffAt
      (norm_pos_iff.1 (hρ.trans_le (hball w hw)))).differentiableAt (by simp))
    (fun w hw => by
      rw [← norm_iteratedFDeriv_one]
      have := euclidKernel_bound_of_le hC hC1 1 hρ (hball w hw)
      simpa using this)
    (convex_closedBall _ _) (by simp)
    (by simp)
  rw [kernelTerm_of_ne _ hn, ← hL]
  have e1 : euclidKernel (z - L) = -euclidKernel (L - z) := by
    rw [← euclidKernel_neg, neg_sub]
  have e2 : L + z - (L - z) = (2 : ℝ) • z := by
    ext <;> simp <;> ring
  rw [e1, add_comm z L, ← sub_eq_add_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [e2, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmv
  calc 1 / 2 * ‖euclidKernel (L + z) - euclidKernel (L - z)‖
      ≤ 1 / 2 * (C ^ 2 / ρ ^ 3 * (2 * ‖z‖)) := by gcongr
    _ = C ^ 2 * ‖z‖ / ρ ^ 3 := by ring

/-- The summable bound for the `m`-th derivative of the term `n` on the ball `‖z‖ < R`. -/
def tailBound (C R : ℝ) (m : ℕ) (n : ℤ × ℤ) : ℝ :=
  (C ^ 2) ^ (m + 1) * (m.factorial : ℝ) * (1 + R) / (min 1 (2 * π - R)) ^ (m + 3) * (‖n‖ ^ 3)⁻¹

lemma summable_tailBound (C R : ℝ) (m : ℕ) : Summable (tailBound C R m) :=
  (summable_inv_norm_pow_int2 le_rfl).mul_left _

lemma kernelTerm_bound_ball {C : ℝ}
    (hC : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      ‖iteratedFDeriv ℝ n euclidKernel z‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2))
    (hC1 : 1 ≤ C) {R : ℝ} (hR0 : 0 < R) (hR : R < 2 * π) (m : ℕ) (n : ℤ × ℤ) {z : ℝ × ℝ}
    (hz : ‖z‖ < R) :
    ‖iteratedFDeriv ℝ m (fun z => kernelTerm z n) z‖ ≤ tailBound C R m n := by
  set c := min 1 (2 * π - R) with hc
  have hc0 : 0 < c := lt_min one_pos (sub_pos.2 hR)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ 2 * π - R := min_le_right _ _
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC1
  rw [tailBound, ← hc]
  rcases eq_or_ne n 0 with rfl | hn
  · have : (fun z => kernelTerm z 0) = fun _ => (0 : ℝ × ℝ) := by
      funext z; exact kernelTerm_zero z
    have h0 : iteratedFDeriv ℝ m (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) = 0 :=
      iteratedFDeriv_zero
    rw [this, h0]
    simp
  have hn1 : 1 ≤ ‖n‖ := one_le_norm_int2 hn
  have hL : ‖latticePt n‖ = 2 * π * ‖n‖ := norm_latticePt n
  have hρ : c * ‖n‖ ≤ ‖latticePt n‖ - R := by
    rw [hL]; nlinarith
  have hcn : 0 < c * ‖n‖ := by positivity
  have hCm : C ^ (m + 1) ≤ (C ^ 2) ^ (m + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hC1 (by omega)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [norm_iteratedFDeriv_zero]
    have hlt : ‖z‖ < ‖latticePt n‖ := by linarith
    refine (norm_kernelTerm_le hC hC1 hn hlt).trans ?_
    have h3 : c * ‖n‖ ≤ ‖latticePt n‖ - ‖z‖ := by linarith
    calc C ^ 2 * ‖z‖ / (‖latticePt n‖ - ‖z‖) ^ 3
        ≤ C ^ 2 * (1 + R) / (c * ‖n‖) ^ 3 := by
          gcongr
          linarith
      _ = (C ^ 2) ^ (0 + 1) * ((Nat.factorial 0 : ℕ) : ℝ) * (1 + R) / c ^ (0 + 3)
            * (‖n‖ ^ 3)⁻¹ := by
          simp only [Nat.factorial_zero, Nat.cast_one]
          field_simp
          ring
  · have hρ0 : 0 < ‖latticePt n‖ - R := hcn.trans_le hρ
    have h1 : ‖latticePt n‖ - R ≤ ‖z + latticePt n‖ := by
      have := norm_sub_norm_le (latticePt n) (-z)
      rw [sub_neg_eq_add, norm_neg, add_comm] at this
      linarith
    have h2 : ‖latticePt n‖ - R ≤ ‖z - latticePt n‖ := by
      have := norm_sub_norm_le (latticePt n) z
      rw [norm_sub_rev] at this
      linarith
    refine (norm_iteratedFDeriv_kernelTerm_le hC hC1 hn m hρ0 h1 h2).trans ?_
    have h4 : c ^ (m + 3) * ‖n‖ ^ 3 ≤ (‖latticePt n‖ - R) ^ (m + 2) := by
      calc c ^ (m + 3) * ‖n‖ ^ 3 ≤ c ^ (m + 2) * ‖n‖ ^ (m + 2) := by
            have a1 : c ^ (m + 3) ≤ c ^ (m + 2) :=
              pow_le_pow_of_le_one hc0.le hc1 (by omega)
            have a2 : ‖n‖ ^ 3 ≤ ‖n‖ ^ (m + 2) := pow_le_pow_right₀ hn1 (by omega)
            gcongr
        _ = (c * ‖n‖) ^ (m + 2) := by ring
        _ ≤ (‖latticePt n‖ - R) ^ (m + 2) := by gcongr
    calc C ^ (m + 1) * (m.factorial : ℝ) / (‖latticePt n‖ - R) ^ (m + 2)
        ≤ (C ^ 2) ^ (m + 1) * (m.factorial : ℝ) * (1 + R) / (c ^ (m + 3) * ‖n‖ ^ 3) := by
          have : C ^ (m + 1) * (m.factorial : ℝ)
              ≤ (C ^ 2) ^ (m + 1) * (m.factorial : ℝ) * (1 + R) := by
            have : (0 : ℝ) ≤ (C ^ 2) ^ (m + 1) * (m.factorial : ℝ) := by positivity
            nlinarith [mul_le_mul_of_nonneg_right hCm (Nat.cast_nonneg (m.factorial) : (0:ℝ) ≤ _)]
          gcongr
      _ = (C ^ 2) ^ (m + 1) * (m.factorial : ℝ) * (1 + R) / c ^ (m + 3) * (‖n‖ ^ 3)⁻¹ := by
          field_simp

lemma kernelTerm_contDiffOn_ball {R : ℝ} (hR : R < 2 * π) (n : ℤ × ℤ) :
    ContDiffOn ℝ ∞ (fun z => kernelTerm z n) (Metric.ball 0 R) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  apply ContDiffAt.contDiffWithinAt
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [kernelTerm_zero]; exact contDiffAt_const
  have hn1 : 1 ≤ ‖n‖ := one_le_norm_int2 hn
  have hL : ‖latticePt n‖ = 2 * π * ‖n‖ := norm_latticePt n
  have hlt : ‖z‖ < ‖latticePt n‖ := by
    rw [hL]; nlinarith [pi_pos]
  refine kernelTerm_contDiffAt (fun h => ?_) (fun h => ?_)
  · have : latticePt n = -z := eq_neg_of_add_eq_zero_right h
    rw [this, norm_neg] at hlt
    exact lt_irrefl _ hlt
  · have : latticePt n = z := (sub_eq_zero.1 h).symm
    rw [this] at hlt
    exact lt_irrefl _ hlt

/-- The tail is smooth on balls of radius `R < 2π`, with the derivatives bounded by the sum of
the bounds for the terms. -/
lemma kernelTail_ball {C : ℝ}
    (hC : ∀ (n : ℕ) (z : ℝ × ℝ), z ≠ 0 →
      ‖iteratedFDeriv ℝ n euclidKernel z‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2))
    (hC1 : 1 ≤ C) {R : ℝ} (hR0 : 0 < R) (hR : R < 2 * π) :
    ContDiffOn ℝ ∞ kernelTail (Metric.ball 0 R) ∧
      ∀ (m : ℕ) (z : ℝ × ℝ), ‖z‖ < R →
        ‖iteratedFDeriv ℝ m kernelTail z‖ ≤ ∑' n, tailBound C R m n := by
  have hpc : IsPreconnected (Metric.ball (0 : ℝ × ℝ) R) := (convex_ball _ _).isPreconnected
  have hb : ∀ (k : ℕ) (n : ℤ × ℤ) (x : ℝ × ℝ), x ∈ Metric.ball (0 : ℝ × ℝ) R →
      ‖iteratedFDeriv ℝ k (fun z => kernelTerm z n) x‖ ≤ tailBound C R k n :=
    fun k n x hx => kernelTerm_bound_ball hC hC1 hR0 hR k n (mem_ball_zero_iff.1 hx)
  refine ⟨contDiffOn_tsum_of_isOpen Metric.isOpen_ball hpc (kernelTerm_contDiffOn_ball hR)
    (summable_tailBound C R) hb, fun m z hz => ?_⟩
  exact norm_iteratedFDeriv_tsum_le_of_isOpen Metric.isOpen_ball hpc
    (kernelTerm_contDiffOn_ball hR) (summable_tailBound C R) hb m (mem_ball_zero_iff.2 hz)

lemma kernelTail_contDiffAt {z : ℝ × ℝ} (hz : ‖z‖ < 2 * π) : ContDiffAt ℝ ∞ kernelTail z := by
  obtain ⟨C, hC1, hC⟩ := euclidKernel_bound
  obtain ⟨R, hR1, hR2⟩ := exists_between hz
  exact ((kernelTail_ball hC hC1 ((norm_nonneg z).trans_lt hR1) hR2).1).contDiffAt
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hR1))

lemma kernelTail_bound_aux :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (z : ℝ × ℝ), ‖z‖ < 4 →
      ‖iteratedFDeriv ℝ n kernelTail z‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) := by
  obtain ⟨C, hC1, hC⟩ := euclidKernel_bound
  have h4 : (4 : ℝ) < 2 * π := by linarith [pi_gt_three]
  have hmin : min 1 (2 * π - 4) = 1 := min_eq_left (by linarith [pi_gt_three])
  set S := ∑' n : ℤ × ℤ, ((‖n‖ : ℝ) ^ 3)⁻¹ with hS
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  have hC0 : (0 : ℝ) ≤ C := zero_le_one.trans hC1
  refine ⟨C ^ 2 * (5 * (S + 1)), ?_, fun m z hz => ?_⟩
  · nlinarith [one_le_pow₀ hC1 (n := 2)]
  refine ((kernelTail_ball hC hC1 (by norm_num) h4).2 m z hz).trans ?_
  simp only [tailBound, hmin, one_pow, div_one]
  rw [tsum_mul_left, ← hS, mul_pow]
  have h5 : 1 ≤ 5 * (S + 1) := by linarith
  have h6 : 5 * (S + 1) ≤ (5 * (S + 1)) ^ (m + 1) := le_self_pow₀ h5 (by omega)
  have h7 : (0 : ℝ) ≤ (C ^ 2) ^ (m + 1) * (m.factorial : ℝ) := by positivity
  calc (C ^ 2) ^ (m + 1) * (m.factorial : ℝ) * (1 + 4) * S
      = (C ^ 2) ^ (m + 1) * (m.factorial : ℝ) * (5 * S) := by ring
    _ ≤ (C ^ 2) ^ (m + 1) * (m.factorial : ℝ) * (5 * (S + 1)) ^ (m + 1) := by
        gcongr
        linarith
    _ = (C ^ 2) ^ (m + 1) * (5 * (S + 1)) ^ (m + 1) * (m.factorial : ℝ) := by ring

/-! ### Summability, oddness -/

end KernelAux

open KernelAux

/-- With opposite translates grouped, the series converges absolutely. -/
theorem summable_kernelTerm (z : ℝ × ℝ) : Summable (kernelTerm z) := by
  obtain ⟨C, hC1, hC⟩ := euclidKernel_bound
  have hs : Summable fun n : ℤ × ℤ => C ^ 2 * ‖z‖ * 8 / (2 * π) ^ 3 * ((‖n‖ : ℝ) ^ 3)⁻¹ :=
    (summable_inv_norm_pow_int2 le_rfl).mul_left _
  refine Summable.of_norm_bounded_eventually hs ?_
  have hfin := finite_norm_lt_int2 (‖z‖ / π)
  filter_upwards [hfin.compl_mem_cofinite] with n hn
  replace hn : ‖z‖ / π ≤ ‖n‖ := not_lt.1 hn
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [kernelTerm_zero]
  have hL : ‖latticePt n‖ = 2 * π * ‖n‖ := norm_latticePt n
  have hn1 := one_le_norm_int2 hn0
  have h2 : 2 * ‖z‖ ≤ ‖latticePt n‖ := by
    rw [hL]
    have := (div_le_iff₀ pi_pos).1 hn
    linarith
  have hLpos : 0 < ‖latticePt n‖ := by rw [hL]; positivity
  have hlt : ‖z‖ < ‖latticePt n‖ := by linarith [norm_nonneg z]
  refine (norm_kernelTerm_le hC hC1 hn0 hlt).trans ?_
  have h3 : ‖latticePt n‖ / 2 ≤ ‖latticePt n‖ - ‖z‖ := by linarith
  calc C ^ 2 * ‖z‖ / (‖latticePt n‖ - ‖z‖) ^ 3
      ≤ C ^ 2 * ‖z‖ / (‖latticePt n‖ / 2) ^ 3 := by gcongr
    _ = C ^ 2 * ‖z‖ * 8 / (2 * π) ^ 3 * ((‖n‖ : ℝ) ^ 3)⁻¹ := by
        rw [hL]; field_simp; ring

namespace KernelAux

lemma kernelTerm_neg (z : ℝ × ℝ) (n : ℤ × ℤ) : kernelTerm (-z) n = -kernelTerm z n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kernelTerm_zero]
  rw [kernelTerm_of_ne _ hn, kernelTerm_of_ne _ hn]
  have e1 : -z + latticePt n = -(z - latticePt n) := by abel
  have e2 : -z - latticePt n = -(z + latticePt n) := by abel
  rw [e1, e2, euclidKernel_neg, euclidKernel_neg, ← smul_neg]
  congr 1
  abel

end KernelAux

/-- The kernel is odd. -/
theorem velKernel_odd (z : ℝ × ℝ) : velKernel (-z) = -velKernel z := by
  unfold velKernel
  rw [euclidKernel_neg, neg_add]
  congr 1
  simp_rw [kernelTerm_neg]
  exact tsum_neg

namespace KernelAux

/-! ### Periodicity

The symmetric square partial sums `∑_{|n|_∞ ≤ N} K(z + 2πn)` converge to `velKernel z`, and
shifting `z` by a period changes them by two boundary layers of `2N + 1` terms of size
`O(N⁻²)` each. -/

/-- The square `|n|_∞ ≤ N` of the lattice. -/
def box (N : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

lemma mem_box {N : ℕ} {n : ℤ × ℤ} :
    n ∈ box N ↔ (-(N : ℤ) ≤ n.1 ∧ n.1 ≤ N) ∧ (-(N : ℤ) ≤ n.2 ∧ n.2 ≤ N) := by
  simp [box, Finset.mem_product]

lemma tendsto_box : Tendsto box atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun M N hMN n hn => ?_) (fun n => ?_)
  · rw [mem_box] at hn ⊢
    have : (M : ℤ) ≤ N := by exact_mod_cast hMN
    omega
  · refine ⟨n.1.natAbs + n.2.natAbs, ?_⟩
    rw [mem_box]
    omega

lemma sum_box_kernelTerm (z : ℝ × ℝ) (N : ℕ) :
    ∑ n ∈ box N, euclidKernel (z + latticePt n)
      = euclidKernel z + ∑ n ∈ box N, kernelTerm z n := by
  have h1 : ∀ n : ℤ × ℤ, kernelTerm z n
      = (1 / 2 : ℝ) • (euclidKernel (z + latticePt n) + euclidKernel (z - latticePt n))
        - if n = 0 then euclidKernel z else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : latticePt 0 = 0 := by simp [latticePt]
      simp only [kernelTerm_zero, this, ↓reduceIte, add_zero, sub_zero]
      rw [← two_smul ℝ, smul_smul]
      norm_num
    · simp only [kernelTerm_of_ne _ hn, hn, ↓reduceIte, sub_zero]
  have h2 : ∑ n ∈ box N, euclidKernel (z - latticePt n)
      = ∑ n ∈ box N, euclidKernel (z + latticePt n) := by
    refine Finset.sum_nbij' (fun n => -n) (fun n => -n) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [mem_box] at hn ⊢
      simp only [Prod.fst_neg, Prod.snd_neg]
      omega
    · intro n hn
      rw [mem_box] at hn ⊢
      simp only [Prod.fst_neg, Prod.snd_neg]
      omega
    · intro n _; simp
    · intro n _; simp
    · intro n _
      rw [latticePt_neg, sub_eq_add_neg]
  have h0 : (0 : ℤ × ℤ) ∈ box N := by
    rw [mem_box]; simp
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (box N) 0 (fun _ => euclidKernel z)]
  simp only [h0, ↓reduceIte]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, h2, ← two_smul ℝ, smul_smul]
  norm_num

lemma tendsto_box_sum (z : ℝ × ℝ) :
    Tendsto (fun N : ℕ => ∑ n ∈ box N, euclidKernel (z + latticePt n)) atTop
      (𝓝 (velKernel z)) := by
  simp_rw [sum_box_kernelTerm]
  exact tendsto_const_nhds.add ((summable_kernelTerm z).hasSum.comp tendsto_box)

lemma sum_Icc_shift (g : ℤ → ℝ × ℝ) (N : ℕ) :
    ∑ i ∈ Finset.Icc (-(N : ℤ)) N, g (i + 1) - ∑ i ∈ Finset.Icc (-(N : ℤ)) N, g i
      = g (N + 1) - g (-N) := by
  have h1 : ∑ i ∈ Finset.Icc (-(N : ℤ)) N, g (i + 1)
      = ∑ i ∈ Finset.Icc (-(N : ℤ) + 1) (N + 1), g i := by
    rw [← Finset.map_add_right_Icc, Finset.sum_map]
    simp
  have h2 : Finset.Icc (-(N : ℤ)) (N + 1)
      = insert (-(N : ℤ)) (Finset.Icc (-(N : ℤ) + 1) (N + 1)) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have h3 : Finset.Icc (-(N : ℤ)) (N + 1) = insert ((N : ℤ) + 1) (Finset.Icc (-(N : ℤ)) N) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have e1 : ∑ i ∈ Finset.Icc (-(N : ℤ)) (N + 1), g i
      = g (-N) + ∑ i ∈ Finset.Icc (-(N : ℤ) + 1) (N + 1), g i := by
    rw [h2, Finset.sum_insert (by simp)]
  have e2 : ∑ i ∈ Finset.Icc (-(N : ℤ)) (N + 1), g i
      = g (N + 1) + ∑ i ∈ Finset.Icc (-(N : ℤ)) N, g i := by
    rw [h3, Finset.sum_insert (by simp)]
  rw [h1, sub_eq_sub_iff_add_eq_add, add_comm, ← e1, e2]

lemma velKernel_add_fst (z : ℝ × ℝ) : velKernel (z + (2 * π, 0)) = velKernel z := by
  have hlim : Tendsto (fun N : ℕ => ∑ n ∈ box N, euclidKernel (z + (2 * π, 0) + latticePt n)
      - ∑ n ∈ box N, euclidKernel (z + latticePt n)) atTop
      (𝓝 (velKernel (z + (2 * π, 0)) - velKernel z)) :=
    (tendsto_box_sum _).sub (tendsto_box_sum _)
  have hrew : ∀ N : ℕ, ∑ n ∈ box N, euclidKernel (z + (2 * π, 0) + latticePt n)
      - ∑ n ∈ box N, euclidKernel (z + latticePt n)
      = ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (euclidKernel (z + latticePt ((N : ℤ) + 1, j))
          - euclidKernel (z + latticePt (-(N : ℤ), j))) := by
    intro N
    rw [box, Finset.sum_product_right, Finset.sum_product_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sum_Icc_shift (fun i => euclidKernel (z + latticePt (i, j))) N]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext <;> simp [latticePt]
    ring
  have hzero : Tendsto (fun N : ℕ => ∑ n ∈ box N, euclidKernel (z + (2 * π, 0) + latticePt n)
      - ∑ n ∈ box N, euclidKernel (z + latticePt n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 6)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|z.1| + 1)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [hrew]
    have hNge : |z.1| + 1 ≤ N := hN₀.trans (by exact_mod_cast hN)
    have hNpos : (1 : ℝ) ≤ N := by linarith [abs_nonneg z.1]
    have hb : ∀ w : ℝ × ℝ, (N : ℝ) ≤ |w.1| → ‖euclidKernel w‖ ≤ 1 / (N : ℝ) ^ 2 := by
      intro w hw
      refine (norm_euclidKernel_le w).trans ?_
      have : (N : ℝ) ≤ elen w := hw.trans ((norm_fst_le w).trans (norm_le_elen w))
      gcongr
    have hcard : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]; omega
    have hpi : (3 : ℝ) < π := pi_gt_three
    calc ‖∑ j ∈ Finset.Icc (-(N : ℤ)) N, (euclidKernel (z + latticePt ((N : ℤ) + 1, j))
          - euclidKernel (z + latticePt (-(N : ℤ), j)))‖
        ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, ‖euclidKernel (z + latticePt ((N : ℤ) + 1, j))
          - euclidKernel (z + latticePt (-(N : ℤ), j))‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (2 / (N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have b1 : ‖euclidKernel (z + latticePt ((N : ℤ) + 1, j))‖ ≤ 1 / (N : ℝ) ^ 2 := by
            apply hb
            simp only [latticePt, Prod.fst_add, Int.cast_add, Int.cast_natCast, Int.cast_one]
            have h := neg_abs_le z.1
            rw [le_abs]; left
            nlinarith
          have b2 : ‖euclidKernel (z + latticePt (-(N : ℤ), j))‖ ≤ 1 / (N : ℝ) ^ 2 := by
            apply hb
            simp only [latticePt, Prod.fst_add, Int.cast_neg, Int.cast_natCast]
            have h := le_abs_self z.1
            rw [le_abs]; right
            nlinarith
          calc _ ≤ ‖euclidKernel (z + latticePt ((N : ℤ) + 1, j))‖
                + ‖euclidKernel (z + latticePt (-(N : ℤ), j))‖ := norm_sub_le _ _
            _ ≤ 2 / (N : ℝ) ^ 2 := by
                have : (2 : ℝ) / (N : ℝ) ^ 2 = 1 / (N : ℝ) ^ 2 + 1 / (N : ℝ) ^ 2 := by ring
                linarith
      _ = (2 * (N : ℝ) + 1) * (2 / (N : ℝ) ^ 2) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ (3 * (N : ℝ)) * (2 / (N : ℝ) ^ 2) := by gcongr; linarith
      _ = 6 / (N : ℝ) := by field_simp; ring
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim hzero)

lemma elen_swap (z : ℝ × ℝ) : elen z.swap = elen z := by
  simp [elen, add_comm]

lemma euclidKernel_swap (z : ℝ × ℝ) : euclidKernel z.swap = -(euclidKernel z).swap := by
  simp [euclidKernel, elen_swap, neg_div]

lemma latticePt_swap (n : ℤ × ℤ) : latticePt n.swap = (latticePt n).swap := rfl

lemma kernelTerm_swap (z : ℝ × ℝ) (n : ℤ × ℤ) :
    kernelTerm z.swap n.swap = -(kernelTerm z n).swap := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [kernelTerm_zero]
  have hn' : n.swap ≠ 0 := fun h => hn (by simpa using congrArg Prod.swap h)
  rw [kernelTerm_of_ne _ hn, kernelTerm_of_ne _ hn', latticePt_swap, ← Prod.swap_add,
    ← Prod.swap_sub, euclidKernel_swap, euclidKernel_swap]
  ext <;> simp <;> ring

lemma velKernel_swap (z : ℝ × ℝ) : velKernel z.swap = -(velKernel z).swap := by
  unfold velKernel
  rw [euclidKernel_swap, Prod.swap_add, neg_add]
  congr 1
  rw [← (Equiv.prodComm ℤ ℤ).tsum_eq]
  simp_rw [Equiv.prodComm_apply, kernelTerm_swap]
  rw [tsum_neg]
  congr 1
  exact ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).map_tsum (f := kernelTerm z)).symm

lemma velKernel_add_snd (z : ℝ × ℝ) : velKernel (z + (0, 2 * π)) = velKernel z := by
  have h1 : z + (0, 2 * π) = (z.swap + (2 * π, 0)).swap := by ext <;> simp
  have h2 : z = z.swap.swap := by simp
  conv_rhs => rw [h2]
  rw [h1, velKernel_swap, velKernel_swap, velKernel_add_fst]

end KernelAux

/-- The kernel is periodic. -/
theorem velKernel_periodic : Periodic2 velKernel := by
  intro x y
  constructor
  · have := velKernel_add_fst (x, y)
    simpa using this
  · have := velKernel_add_snd (x, y)
    simpa using this

namespace KernelAux

lemma velKernel_add_latticePt (z : ℝ × ℝ) (m : ℤ × ℤ) :
    velKernel (z + latticePt m) = velKernel z := by
  have h1 : ∀ y, Function.Periodic (fun x => velKernel (x, y)) (2 * π) :=
    fun y x => (velKernel_periodic x y).1
  have h2 : ∀ x, Function.Periodic (fun y => velKernel (x, y)) (2 * π) :=
    fun x y => (velKernel_periodic x y).2
  have e1 : velKernel (z.1 + m.1 * (2 * π), z.2 + m.2 * (2 * π))
      = velKernel (z.1, z.2 + m.2 * (2 * π)) := (h1 (z.2 + m.2 * (2 * π))).int_mul m.1 z.1
  have e2 : velKernel (z.1, z.2 + m.2 * (2 * π)) = velKernel (z.1, z.2) :=
    (h2 z.1).int_mul m.2 z.2
  have : z + latticePt m = (z.1 + m.1 * (2 * π), z.2 + m.2 * (2 * π)) := by
    ext <;> simp [latticePt] <;> ring
  rw [this, e1, e2]

/-! ### Smoothness and the estimate (e:k) -/

lemma velKernel_eq_add : velKernel = euclidKernel + kernelTail := rfl

end KernelAux

/-- The kernel is smooth away from the lattice of periods. -/
theorem velKernel_contDiffOn : ContDiffOn ℝ ∞ velKernel offLattice := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  set m : ℤ × ℤ := (round (z.1 / (2 * π)), round (z.2 / (2 * π))) with hm
  set w := z - latticePt m with hw
  have hw0 : w ≠ 0 := fun h => hz m (sub_eq_zero.1 h)
  have hpi : (3 : ℝ) < π := pi_gt_three
  have key : ∀ t : ℝ, |t - 2 * π * (round (t / (2 * π)) : ℝ)| ≤ π := by
    intro t
    have h := abs_sub_round (t / (2 * π))
    have e : t - 2 * π * (round (t / (2 * π)) : ℝ)
        = (2 * π) * (t / (2 * π) - (round (t / (2 * π)) : ℝ)) := by
      field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith
  have hwn : ‖w‖ < 2 * π := by
    have : ‖w‖ ≤ π := by
      rw [Prod.norm_def]
      exact max_le (key z.1) (key z.2)
    linarith
  have h1 : ContDiffAt ℝ ∞ velKernel w := by
    rw [velKernel_eq_add]
    exact (euclidKernel_contDiffAt hw0).add (kernelTail_contDiffAt hwn)
  have h2 : velKernel = fun y => velKernel (y - latticePt m) := by
    funext y
    rw [← velKernel_add_latticePt (y - latticePt m) m, sub_add_cancel]
  rw [h2]
  exact ContDiffAt.comp z h1 (contDiffAt_id.sub contDiffAt_const)

namespace KernelAux

lemma norm_le_pi_of_mem_cell {z : ℝ × ℝ} (hz : z ∈ cell) : ‖z‖ ≤ π := by
  obtain ⟨h1, h2⟩ := hz
  rw [Prod.norm_def]
  exact max_le (abs_le.2 ⟨h1.1, h1.2⟩) (abs_le.2 ⟨h2.1, h2.2⟩)

end KernelAux

/-- "Away from the term at zero ... this gives a convergent series of analytic functions":
the difference between `k` and the Euclidean kernel is smooth on a neighborhood of the period
square, with derivatives bounded by `C^{n+1} n!` there. -/
theorem kernelTail_bound :
    ∃ C : ℝ, ∀ (n : ℕ) (z : ℝ × ℝ), z ∈ cell →
      ‖iteratedFDeriv ℝ n kernelTail z‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) := by
  obtain ⟨C, -, hC⟩ := kernelTail_bound_aux
  exact ⟨C, fun n z hz => hC n z ((norm_le_pi_of_mem_cell hz).trans_lt pi_lt_four)⟩

/-- The tail is smooth on the open square `(-2π, 2π)²`, which contains the period square. -/
theorem kernelTail_contDiffOn :
    ContDiffOn ℝ ∞ kernelTail (Ioo (-(2 * π)) (2 * π) ×ˢ Ioo (-(2 * π)) (2 * π)) := by
  intro z hz
  obtain ⟨h1, h2⟩ := hz
  refine (kernelTail_contDiffAt ?_).contDiffWithinAt
  rw [Prod.norm_def]
  exact max_lt (abs_lt.2 ⟨h1.1, h1.2⟩) (abs_lt.2 ⟨h2.1, h2.2⟩)

/-- **Estimate (e:k)**: `|∂^α k(z)| ≤ C^{n+1} n! |z|^{-2-n}` for `n = |α|`, where `|z|` is the
distance to zero on the torus. -/
theorem velKernel_bound :
    ∃ C : ℝ, ∀ (n : ℕ) (z : ℝ × ℝ), z ∈ cell → z ≠ 0 →
      ‖iteratedFDeriv ℝ n velKernel z‖ ≤ C ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := euclidKernel_bound
  obtain ⟨C₂, hC₂, h2⟩ := kernelTail_bound_aux
  refine ⟨C₁ + 49 * C₂, fun n z hz hz0 => ?_⟩
  have hzn : ‖z‖ ≤ π := norm_le_pi_of_mem_cell hz
  have hz4 : ‖z‖ < 4 := hzn.trans_lt pi_lt_four
  have he0 : 0 < elen z := elen_pos hz0
  have he7 : elen z ≤ 7 := (elen_le z).trans (by linarith [pi_lt_d2])
  have hsplit : iteratedFDeriv ℝ n velKernel z
      = iteratedFDeriv ℝ n euclidKernel z + iteratedFDeriv ℝ n kernelTail z := by
    rw [velKernel_eq_add]
    exact iteratedFDeriv_add_apply ((euclidKernel_contDiffAt hz0).of_le (by exact_mod_cast le_top))
      ((kernelTail_contDiffAt (by linarith [pi_gt_three])).of_le (by exact_mod_cast le_top))
  rw [hsplit]
  have hC₁0 : (0 : ℝ) ≤ C₁ := zero_le_one.trans hC₁
  have hC₂0 : (0 : ℝ) ≤ C₂ := zero_le_one.trans hC₂
  have h3 : C₂ ^ (n + 1) * (n.factorial : ℝ)
      ≤ (49 * C₂) ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h4 : elen z ^ (n + 2) ≤ 49 ^ (n + 1) := by
      calc elen z ^ (n + 2) ≤ 7 ^ (n + 2) := by gcongr
        _ ≤ 7 ^ (2 * (n + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 49 ^ (n + 1) := by rw [pow_mul]; norm_num
    calc C₂ ^ (n + 1) * (n.factorial : ℝ) * elen z ^ (n + 2)
        ≤ C₂ ^ (n + 1) * (n.factorial : ℝ) * 49 ^ (n + 1) := by gcongr
      _ = (49 * C₂) ^ (n + 1) * (n.factorial : ℝ) := by rw [mul_pow]; ring
  have h5 : C₁ ^ (n + 1) + (49 * C₂) ^ (n + 1) ≤ (C₁ + 49 * C₂) ^ (n + 1) :=
    pow_add_pow_le hC₁0 (by positivity) (by omega)
  calc ‖iteratedFDeriv ℝ n euclidKernel z + iteratedFDeriv ℝ n kernelTail z‖
      ≤ ‖iteratedFDeriv ℝ n euclidKernel z‖ + ‖iteratedFDeriv ℝ n kernelTail z‖ :=
        norm_add_le _ _
    _ ≤ C₁ ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2)
        + (49 * C₂) ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2) :=
        add_le_add (h1 n z hz0) ((h2 n z hz4).trans h3)
    _ = (C₁ ^ (n + 1) + (49 * C₂) ^ (n + 1)) * (n.factorial : ℝ) / elen z ^ (n + 2) := by ring
    _ ≤ (C₁ + 49 * C₂) ^ (n + 1) * (n.factorial : ℝ) / elen z ^ (n + 2) := by gcongr

end SQG
