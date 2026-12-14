/-
Cylinder Sobolev algebra (`C^m × H^m → H^m`, Banach algebra `H^m × H^m → H^m` for `m ≥ 3`,
`dx : H^{m+1} → H^m`), and period-uniform transport–projection commutator `(e:projecttransport)`
(`sqg.tex` line 1935) for `P_l = cylProj N {n | n / N ≤ R}` and `c = c_sm + c_r`.

All theorems are 100% unconditional (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
with flat imports (`Sqg.Strip.Cyl.Mollifier` only) and period-uniform constants independent of `N ≥ 1`.
-/
import Sqg.Strip.Cyl.Mollifier

set_option maxSynthPendingDepth 3

open Real Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace Classical Pointwise

noncomputable section

namespace SQG.Cyl

open SQG.PassageAux

/-! ### 1. Basic `weakL2Raw`, `HmLeRaw`, and `dxRaw` calculus -/

/-- Horizontal partial derivative `∂_x f`. -/
def dxRaw (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := deriv (fun x => f (x, q.2)) q.1

lemma perXRaw_dxRaw {N : ℝ} {f : ℝ × ℝ → ℝ} (hper : PerXRaw N f) : PerXRaw N (dxRaw f) := by
  intro q
  dsimp only [dxRaw]
  have hshift : (fun x => f (x, q.2)) = fun x => f (x + 2 * π * N, q.2) :=
    funext fun x => (hper (x, q.2)).symm
  conv_rhs => rw [hshift]
  exact (deriv_comp_add_const (fun x => f (x, q.2)) (2 * π * N) q.1).symm

lemma weakL2Raw_le_of_hmLeRaw {N lo hi : ℝ} {m i j : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hA : 0 ≤ A) (hij : i + j ≤ m) (hf : HmLeRaw N lo hi m f A) :
    weakL2Raw N lo hi i j f ≤ ENNReal.ofReal A :=
  weakL2Raw_le_of_HmLeJRaw hA hf hij (by omega)

/-- Assemble `HmLeRaw N lo hi m f ((m + 1) * B)` from `Integrable f (cylMeas N lo hi)` and
uniform termwise `weakL2Raw i j f ≤ ofReal B`. -/
lemma hmLeRaw_of_forall_weakL2Raw {N lo hi : ℝ} {m : ℕ} {f : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_int : Integrable f (cylMeas N lo hi))
    (h : ∀ i j : ℕ, i + j ≤ m → weakL2Raw N lo hi i j f ≤ ENNReal.ofReal B) :
    HmLeRaw N lo hi m f (((m + 1 : ℕ) : ℝ) * B) := by
  refine ⟨hf_int, ?_⟩
  unfold hmSqRaw
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range (min m (m - i) + 1), weakL2Raw N lo hi i j f ^ 2) ≤
        ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal B ^ 2 := fun i hi_mem => by
    have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi_mem)
    have hcard : min m (m - i) + 1 ≤ m + 1 := by omega
    calc ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2Raw N lo hi i j f ^ 2
        ≤ ∑ _j ∈ Finset.range (min m (m - i) + 1), ENNReal.ofReal B ^ 2 :=
          Finset.sum_le_sum fun j hj => by
            have hj' : j ≤ min m (m - i) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
            have hle := h i j (by omega)
            rw [sq, sq]; exact mul_le_mul' hle hle
      _ = ((min m (m - i) + 1 : ℕ) : ENNReal) * ENNReal.ofReal B ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal B ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) bot_le
  have hsum : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        weakL2Raw N lo hi i j f ^ 2) ≤
      (((m + 1 : ℕ) : ENNReal) * ((m + 1 : ℕ) : ENNReal)) * ENNReal.ofReal B ^ 2 := by
    calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2Raw N lo hi i j f ^ 2
        ≤ ∑ _i ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal B ^ 2 :=
          Finset.sum_le_sum hinner
      _ = (((m + 1 : ℕ) : ENNReal) * ((m + 1 : ℕ) : ENNReal)) * ENNReal.ofReal B ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  refine hsum.trans ?_
  have hcast : (((m + 1 : ℕ) : ℝ) * B) ^ 2 = (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) * (B * B) := by ring
  rw [hcast, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul hB, sq, ENNReal.ofReal_natCast]

lemma hmLeRaw_mono_bound {N lo hi : ℝ} {m : ℕ} {f : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hf : HmLeRaw N lo hi m f A) : HmLeRaw N lo hi m f B :=
  ⟨hf.1, hf.2.trans (ENNReal.ofReal_le_ofReal (by nlinarith))⟩

lemma hmLeRaw_mono_order {N lo hi : ℝ} {m₁ m₂ : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hm : m₁ ≤ m₂) (hf : HmLeRaw N lo hi m₂ f A) : HmLeRaw N lo hi m₁ f A := by
  refine ⟨hf.1, le_trans ?_ hf.2⟩
  unfold hmSqRaw
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hm)) fun _ _ _ => bot_le)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : min m₁ (m₁ - i) + 1 ≤ min m₂ (m₂ - i) + 1)) fun _ _ _ => bot_le

lemma weakL2Raw_add_le {N lo hi : ℝ} (hlo : 0 < lo) {i j : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hf : weakL2Raw N lo hi i j f ≤ ENNReal.ofReal A)
    (hg : weakL2Raw N lo hi i j g ≤ ENNReal.ofReal B) :
    weakL2Raw N lo hi i j (fun q => f q + g q) ≤ ENNReal.ofReal (A + B) := by
  obtain ⟨wf, hwf_n, hwf⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hA hf_int hf
  obtain ⟨wg, hwg_n, hwg⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hB hg_int hg
  have hsum : HasWeakDxy N lo hi i j (fun q => f q + g q) (wf + wg) := fun ψ hψ => by
    have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    have hmul_int : ∀ u : ℝ × ℝ → ℝ, IntegrableOn u (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume →
        Integrable (fun q => u q * dxyRaw i j ψ q) (cylMeas N lo hi) := fun u hu => by
      have hc : Continuous (dxyRaw i j ψ) := (contDiff_dxyRaw i j hψ.1).continuous
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
      rw [hmeas_eq]
      refine (hu.norm.const_mul (max M 0)).mono' (hu.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [Real.norm_eq_abs, abs_mul, mul_comm (max M 0)]
      have hbd : |dxyRaw i j ψ q| ≤ max M 0 := by
        have := (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left M 0)
        rwa [Real.norm_eq_abs] at this
      exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    have hl : (∫ q, (f q + g q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) =
        (∫ q, f q * dxyRaw i j ψ q ∂(cylMeas N lo hi)) +
        (∫ q, g q * dxyRaw i j ψ q ∂(cylMeas N lo hi)) := by
      have hrew : (fun q => (f q + g q) * dxyRaw i j ψ q) =
          fun q => f q * dxyRaw i j ψ q + g q * dxyRaw i j ψ q := funext fun _ => by ring
      rw [hrew, integral_add (hmul_int f hf_int) (hmul_int g hg_int)]
    have hr : (∫ q, ((wf + wg : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) =
        (∫ q, (wf : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) +
        (∫ q, (wg : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) := by
      have hcongr : (∫ q, ((wf + wg : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)) =
          ∫ q, ((wf : ℝ × ℝ → ℝ) q * ψ q + (wg : ℝ × ℝ → ℝ) q * ψ q) ∂(cylMeas N lo hi) := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add wf wg] with q hq
        rw [hq, Pi.add_apply]; ring
      have hint1 : Integrable (fun q => (wf : ℝ × ℝ → ℝ) q * ψ q) (cylMeas N lo hi) :=
        (Lp.memLp wf).integrable_mul (isCylTest_memLp hlo hψ)
      have hint2 : Integrable (fun q => (wg : ℝ × ℝ → ℝ) q * ψ q) (cylMeas N lo hi) :=
        (Lp.memLp wg).integrable_mul (isCylTest_memLp hlo hψ)
      rw [hcongr, integral_add hint1 hint2]
    rw [hl, hwf ψ hψ, hwg ψ hψ, hr]; ring
  exact (weakL2Raw_le_of_hasWeakDxy hlo hsum).trans
    (ENNReal.ofReal_le_ofReal ((norm_add_le wf wg).trans (add_le_add hwf_n hwg_n)))

lemma weakL2Raw_smul_le {N lo hi : ℝ} (c : ℝ) {i j : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : weakL2Raw N lo hi i j f ≤ ENNReal.ofReal A) :
    weakL2Raw N lo hi i j (fun q => c * f q) ≤ ENNReal.ofReal (|c| * A) := by
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
  have hrew : (fun q => c * f q * dxyRaw i j ψ q) = fun q => c * (f q * dxyRaw i j ψ q) :=
    funext fun _ => by ring
  rw [hrew, integral_const_mul, abs_mul]
  have h1 : ENNReal.ofReal |∫ q, f q * dxyRaw i j ψ q ∂(cylMeas N lo hi)| ≤ weakL2Raw N lo hi i j f :=
    le_iSup (fun x : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) ≤ 1} =>
      ENNReal.ofReal |∫ q, f q * dxyRaw i j x.1 q ∂(cylMeas N lo hi)|) ⟨ψ, hψ_test, hψ_L2⟩
  have hreal : |∫ q, f q * dxyRaw i j ψ q ∂(cylMeas N lo hi)| ≤ A :=
    (ENNReal.ofReal_le_ofReal_iff hA).1 (h1.trans hf)
  exact mul_le_mul_of_nonneg_left hreal (abs_nonneg c)

lemma hmLeRaw_add {N lo hi : ℝ} (hlo : 0 < lo) {m : ℕ} {f g : ℝ × ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hf : HmLeRaw N lo hi m f A) (hg : HmLeRaw N lo hi m g B) :
    HmLeRaw N lo hi m (fun q => f q + g q) (((m + 1 : ℕ) : ℝ) * (A + B)) :=
  hmLeRaw_of_forall_weakL2Raw (add_nonneg hA hB) (hf.1.add hg.1) fun _i _j hij =>
    weakL2Raw_add_le hlo hA hB hf_int hg_int
      (weakL2Raw_le_of_hmLeRaw hA hij hf) (weakL2Raw_le_of_hmLeRaw hB hij hg)

lemma hmLeRaw_smul {N lo hi : ℝ} (c : ℝ) {m : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ} (_hA : 0 ≤ A)
    (hf : HmLeRaw N lo hi m f A) :
    HmLeRaw N lo hi m (fun q => c * f q) (|c| * A) := by
  refine ⟨hf.1.const_mul c, ?_⟩
  unfold hmSqRaw
  have hterm : ∀ i j : ℕ, weakL2Raw N lo hi i j (fun q => c * f q) =
      ENNReal.ofReal |c| * weakL2Raw N lo hi i j f := fun i j => by
    unfold weakL2Raw
    rw [ENNReal.mul_iSup]
    refine iSup_congr fun ψ => ?_
    have hrew : (fun q => c * f q * dxyRaw i j ψ.1 q) = fun q => c * (f q * dxyRaw i j ψ.1 q) :=
      funext fun _ => by ring
    rw [hrew, integral_const_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
  have hsum_eq : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        weakL2Raw N lo hi i j (fun q => c * f q) ^ 2) =
      ENNReal.ofReal |c| ^ 2 * hmSqRaw N lo hi m m f := by
    unfold hmSqRaw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hterm i j, mul_pow]
  rw [hsum_eq]
  calc ENNReal.ofReal |c| ^ 2 * hmSqRaw N lo hi m m f
      ≤ ENNReal.ofReal |c| ^ 2 * ENNReal.ofReal (A ^ 2) := mul_le_mul_of_nonneg_left hf.2 bot_le
    _ = ENNReal.ofReal ((|c| * A) ^ 2) := by
        rw [sq, ← ENNReal.ofReal_mul (abs_nonneg c), ← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg c) (abs_nonneg c))]
        congr 1; ring

private lemma uniqueDiffOn_univ_prod_symE {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) :
    UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ symE lo hi) := by
  rw [symE_eq_union hlo]
  exact uniqueDiffOn_univ.prod (fun y hy => hy.elim
    (fun h => (uniqueDiffOn_Icc (show -hi < -lo by linarith) y h).mono subset_union_left)
    (fun h => (uniqueDiffOn_Icc hlt y h).mono subset_union_right))

/-- `weakL2Raw i j (dxRaw f) ≤ weakL2Raw (i + 1) j f` whenever `f` is `PerXRaw N` and `C¹` on `univ ×ˢ symE lo hi`. -/
theorem weakL2Raw_dxRaw_le {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    {f : ℝ × ℝ → ℝ} (hper : PerXRaw N f) (hcd : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE lo hi))
    (i j : ℕ) :
    weakL2Raw N lo hi i j (dxRaw f) ≤ weakL2Raw N lo hi (i + 1) j f := by
  obtain ⟨hmem, hw10⟩ := hasWeakDxy_of_contDiffOn hN hlo hlt hper 1 0 (by simpa using hcd)
  -- Identify `dxyWithinRaw lo hi 1 0 f` with `dxRaw f` on `univ ×ˢ symE lo hi`!
  have hdx_eq : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, dxyWithinRaw lo hi 1 0 f q = dxRaw f q := fun q hq => by
    have huE := uniqueDiffOn_univ_prod_symE hlo hlt q hq
    have hfd := (hcd.differentiableOn (by simp) q hq).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
      (hasDerivWithinAt_id q.1 univ).prodMk (hasDerivWithinAt_const q.1 univ q.2)
    have hcomp : HasDerivAt (fun x => f (x, q.2)) (fderivWithin ℝ f (univ ×ˢ symE lo hi) q (1, 0)) q.1 := by
      have h1 : HasDerivWithinAt (fun x => f (x, q.2)) (fderivWithin ℝ f (univ ×ˢ symE lo hi) q (1, 0)) univ q.1 := by
        simpa [Function.comp_def] using
          HasFDerivWithinAt.comp_hasDerivWithinAt q.1 hfd hline (fun x _ => Set.mk_mem_prod (mem_univ x) hq.2)
      exact h1.hasDerivAt Filter.univ_mem
    rw [dxRaw, hcomp.deriv, dxyWithinRaw]
    have h1 := iteratedFDerivWithin_one_apply (𝕜 := ℝ) (f := f) (s := (univ : Set ℝ) ×ˢ symE lo hi) (x := q)
      huE (m := fun _k : Fin 1 => ((1 : ℝ), (0 : ℝ)))
    simpa using h1
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ?_
  have h1 := hw10 (dxyRaw i j ψ) (isCylTest_dxyRaw i j hψ_test)
  have hcongr_w : (∫ q, (hmem.toLp (dxyWithinRaw lo hi 1 0 f) : ℝ × ℝ → ℝ) q * dxyRaw i j ψ q ∂(cylMeas N lo hi)) =
      ∫ q, dxRaw f q * dxyRaw i j ψ q ∂(cylMeas N lo hi) := by
    have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    refine integral_congr_ae ?_
    have hmem_E : ∀ᵐ q ∂(cylMeas N lo hi), q ∈ (univ : Set ℝ) ×ˢ symE lo hi := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      exact ⟨mem_univ _, hq.2⟩
    filter_upwards [hmem.coeFn_toLp, hmem_E] with q hq hE
    rw [hq, hdx_eq q hE]
  have hcongr_l : (∫ q, f q * dxyRaw 1 0 (dxyRaw i j ψ) q ∂(cylMeas N lo hi)) =
      ∫ q, f q * dxyRaw (i + 1) j ψ q ∂(cylMeas N lo hi) := by
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have hd : dxyRaw 1 0 (dxyRaw i j ψ) q = dxyRaw (i + 1) j ψ q := by
      rw [dxyRaw_eq_deriv_x 0 0 (contDiff_dxyRaw i j hψ_test.1) q,
        dxyRaw_eq_deriv_x i j hψ_test.1 q]
      have h0 : (fun x => dxyRaw 0 0 (dxyRaw i j ψ) (x, q.2)) = fun x => dxyRaw i j ψ (x, q.2) :=
        funext fun x => dxyRaw_zero_zero _ _
      rw [h0]
    dsimp only; rw [hd]
  rw [hcongr_w, hcongr_l] at h1
  simp only [add_zero, pow_one, neg_mul, one_mul] at h1
  have habs : |∫ q, dxRaw f q * dxyRaw i j ψ q ∂(cylMeas N lo hi)| =
      |∫ q, f q * dxyRaw (i + 1) j ψ q ∂(cylMeas N lo hi)| := by
    rw [show (∫ q, dxRaw f q * dxyRaw i j ψ q ∂(cylMeas N lo hi)) =
        -(∫ q, f q * dxyRaw (i + 1) j ψ q ∂(cylMeas N lo hi)) by linarith, abs_neg]
  rw [habs]
  exact le_iSup (fun x : {ψ : ℝ × ℝ → ℝ // IsCylTest N lo hi ψ ∧ ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) ≤ 1} =>
    ENNReal.ofReal |∫ q, f q * dxyRaw (i + 1) j x.1 q ∂(cylMeas N lo hi)|) ⟨ψ, hψ_test, hψ_L2⟩

/-- `dxRaw : H^{m+1} → H^m` with norm `≤ 1` (period-uniform). -/
theorem hmLeRaw_dxRaw {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    {m : ℕ} {f : ℝ × ℝ → ℝ} {A : ℝ}
    (hper : PerXRaw N f) (hcd : ContDiffOn ℝ (1 : ℕ) f (univ ×ˢ symE lo hi))
    (hf : HmLeRaw N lo hi (m + 1) f A) :
    HmLeRaw N lo hi m (dxRaw f) A := by
  have hdx_cont : ContinuousOn (dxRaw f) (univ ×ˢ symE lo hi) := by
    have hcont10 := continuousOn_dxyWithinRaw hlo hlt (show ContDiffOn ℝ (1 + 0 : ℕ) f (univ ×ˢ symE lo hi) by simpa using hcd)
    refine hcont10.congr fun q hq => ?_
    have hfd := (hcd.differentiableOn (by simp) q hq).hasFDerivWithinAt
    have hline : HasDerivWithinAt (fun x : ℝ => (x, q.2)) ((1 : ℝ), (0 : ℝ)) univ q.1 :=
      (hasDerivWithinAt_id q.1 univ).prodMk (hasDerivWithinAt_const q.1 univ q.2)
    have hcomp : HasDerivAt (fun x => f (x, q.2)) (fderivWithin ℝ f (univ ×ˢ symE lo hi) q (1, 0)) q.1 := by
      have h1 : HasDerivWithinAt (fun x => f (x, q.2)) (fderivWithin ℝ f (univ ×ˢ symE lo hi) q (1, 0)) univ q.1 := by
        simpa [Function.comp_def] using
          HasFDerivWithinAt.comp_hasDerivWithinAt q.1 hfd hline (fun x _ => Set.mk_mem_prod (mem_univ x) hq.2)
      exact h1.hasDerivAt Filter.univ_mem
    rw [dxRaw, hcomp.deriv, dxyWithinRaw]
    have h1 := iteratedFDerivWithin_one_apply (𝕜 := ℝ) (f := f) (s := (univ : Set ℝ) ×ˢ symE lo hi) (x := q)
      (uniqueDiffOn_univ_prod_symE hlo hlt q hq) (m := fun _k : Fin 1 => ((1 : ℝ), (0 : ℝ)))
    simpa using h1.symm
  have hdx_int : Integrable (dxRaw f) (cylMeas N lo hi) := by
    rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((hdx_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  refine ⟨hdx_int, le_trans ?_ hf.2⟩
  unfold hmSqRaw
  have hstep : (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min m (m - i) + 1),
        weakL2Raw N lo hi i j (dxRaw f) ^ 2) ≤
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min (m + 1) (m + 1 - (i + 1)) + 1),
        weakL2Raw N lo hi (i + 1) j f ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hinner : (∑ j ∈ Finset.range (min m (m - i) + 1), weakL2Raw N lo hi i j (dxRaw f) ^ 2) ≤
        ∑ j ∈ Finset.range (min m (m - i) + 1), weakL2Raw N lo hi (i + 1) j f ^ 2 :=
      Finset.sum_le_sum fun j _ => by
        have hle := weakL2Raw_dxRaw_le hN hlo hlt hper hcd i j
        rw [sq, sq]; exact mul_le_mul' hle hle
    exact hinner.trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega : min m (m - i) + 1 ≤ min (m + 1) (m + 1 - (i + 1)) + 1)) fun _ _ _ => bot_le)
  refine hstep.trans ?_
  have hsub : (Finset.range (m + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ ⊆ Finset.range (m + 2) := by
    intro k hk
    rcases Finset.mem_map.1 hk with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr ⊢
    exact Nat.succ_lt_succ hr
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (min (m + 1) (m + 1 - (i + 1)) + 1),
        weakL2Raw N lo hi (i + 1) j f ^ 2
      = ∑ i ∈ (Finset.range (m + 1)).map ⟨Nat.succ, Nat.succ_injective⟩,
          ∑ j ∈ Finset.range (min (m + 1) (m + 1 - i) + 1), weakL2Raw N lo hi i j f ^ 2 :=
        (Finset.sum_map _ ⟨Nat.succ, Nat.succ_injective⟩
          (fun i => ∑ j ∈ Finset.range (min (m + 1) (m + 1 - i) + 1), weakL2Raw N lo hi i j f ^ 2)).symm
    _ ≤ ∑ i ∈ Finset.range (m + 2),
          ∑ j ∈ Finset.range (min (m + 1) (m + 1 - i) + 1), weakL2Raw N lo hi i j f ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => bot_le

/-! ### 2. Master mollifier-limit Leibniz weak-derivative bound -/

private lemma moll2D_perExt_eq_of_ae {N lo hi ε : ℝ} (hNpos : 0 < N) (hlo : 0 < lo)
    (hε : 0 < ε) (hε_lt : ε < 1) {wg : Lp ℝ 2 (cylMeas N lo hi)} {G : ℝ × ℝ → ℝ}
    (hG_per : PerXRaw N G) (hG_cont : ContinuousOn G (univ ×ˢ symE lo hi))
    (hG_ae : ∀ᵐ q ∂(cylMeas N lo hi), (wg : ℝ × ℝ → ℝ) q = G q) (q : ℝ × ℝ) :
    moll2D lo hi ε (perExt N (wg : ℝ × ℝ → ℝ)) q = moll2D lo hi ε G q := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hfin_cyl : IsFiniteMeasure (cylMeas N lo hi) := by
    rw [hmeas_eq]
    exact ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (isCompact_symE hlo).measure_lt_top⟩
  let wgf : ℝ × ℝ → ℝ := (wg : ℝ × ℝ → ℝ)
  have hwg_int : IntegrableOn (perExt N wgf) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    have hwL1 : Integrable wgf (cylMeas N lo hi) := (Lp.memLp wg).integrable one_le_two
    rw [hmeas_eq] at hwL1
    refine hwL1.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_symE hlo))]
    have hsing : volume ({(2 * π * N : ℝ)} : Set ℝ) = 0 := measure_singleton _
    have hnull : (volume : Measure (ℝ × ℝ)) ({(2 * π * N : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hsing, zero_mul]
    filter_upwards [compl_mem_ae_iff.2 hnull] with p hp hmem
    exact (perExt_eq_on_Ico hNpos wgf ⟨hmem.1.1.le, lt_of_le_of_ne hmem.1.2 fun heq => hp ⟨heq, mem_univ _⟩⟩).symm
  have hG_int : IntegrableOn G (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hG_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  change moll2D lo hi ε (perExt N wgf) q = moll2D lo hi ε G q
  rw [moll2D_eq_box_integral hNpos hlo hε (perXRaw_perExt hNpos _) hwg_int (a := q.1 - 1) (b := q.1 + 1) ⟨by linarith, by linarith⟩,
    moll2D_eq_box_integral hNpos hlo hε hG_per hG_int (a := q.1 - 1) (b := q.1 + 1) ⟨by linarith, by linarith⟩]
  refine setIntegral_congr_ae (measurableSet_Icc.prod (measurableSet_symE hlo)) ?_
  have hae_all : ∀ᵐ p ∂volume, p.2 ∈ symE lo hi → perExt N wgf p = G p := by
    have hae_strip : ∀ᵐ p ∂(volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)),
        perExt N wgf p = G p := by
      have hG_ae' : ∀ᵐ p ∂(volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)), wgf p = G p := by
        rw [← hmeas_eq]; exact hG_ae
      have hsing : volume ({(2 * π * N : ℝ)} : Set ℝ) = 0 := measure_singleton _
      have hnull : (volume : Measure (ℝ × ℝ)) ({(2 * π * N : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hsing, zero_mul]
      have hne : ∀ᵐ p ∂(volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)), p.1 ≠ 2 * π * N := by
        rw [ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_symE hlo))]
        filter_upwards [compl_mem_ae_iff.2 hnull] with p hp _ heq
        exact hp ⟨heq, mem_univ _⟩
      filter_upwards [hG_ae', ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo)), hne] with p hpg hpm hpn
      rw [perExt_eq_on_Ico hNpos wgf ⟨hpm.1.1.le, lt_of_le_of_ne hpm.1.2 hpn⟩, hpg]
    have hae_k : ∀ k : ℤ, ∀ᵐ p ∂volume,
        p ∈ Ioc ((k : ℝ) * (2 * π * N)) (((k : ℝ) + 1) * (2 * π * N)) ×ˢ symE lo hi →
        perExt N wgf p = G p := fun k => by
      rw [ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_symE hlo))] at hae_strip
      have hmp := (measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) ((k : ℝ) * (2 * π * N), (0 : ℝ))).quasiMeasurePreserving
      filter_upwards [hmp.ae hae_strip] with p hp hmem
      have hmem0 : p - ((k : ℝ) * (2 * π * N), (0 : ℝ)) ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change p.1 - (k : ℝ) * (2 * π * N) > 0; linarith [hmem.1.1]
        · change p.1 - (k : ℝ) * (2 * π * N) ≤ 2 * π * N; linarith [hmem.1.2]
        · change p.2 - 0 ∈ symE lo hi; rw [sub_zero]; exact hmem.2
      have heq0 := hp hmem0
      have h1 := perXRaw_add_int (perXRaw_perExt hNpos wgf) k (p - ((k : ℝ) * (2 * π * N), (0 : ℝ)))
      have h2 := perXRaw_add_int hG_per k (p - ((k : ℝ) * (2 * π * N), (0 : ℝ)))
      have hpt : ((p - ((k : ℝ) * (2 * π * N), (0 : ℝ))).1 + (k : ℝ) * (2 * π * N),
          (p - ((k : ℝ) * (2 * π * N), (0 : ℝ))).2) = p := by
        ext <;> [change p.1 - _ + _ = p.1; change p.2 - 0 = p.2] <;> ring
      rw [hpt] at h1 h2
      rw [h1, h2, heq0]
    rw [← ae_all_iff] at hae_k
    filter_upwards [hae_k] with p hp hy
    have hL : 0 < 2 * π * N := by positivity
    let k : ℤ := ⌈p.1 / (2 * π * N)⌉ - 1
    refine hp k ⟨⟨?_, ?_⟩, hy⟩
    · have : (⌈p.1 / (2 * π * N)⌉ : ℝ) - 1 < p.1 / (2 * π * N) := by linarith [Int.ceil_lt_add_one (p.1 / (2 * π * N))]
      have := (lt_div_iff₀ hL).1 this; push_cast [k]; linarith
    · have : p.1 / (2 * π * N) ≤ (⌈p.1 / (2 * π * N)⌉ : ℝ) := Int.le_ceil _
      have := (div_le_iff₀ hL).1 this; push_cast [k]; linarith
  filter_upwards [hae_all] with p hp hmem
  rw [hp hmem.2]

private lemma integral_abs_mul_le_norm_of_le_one {N lo hi : ℝ} (hlo : 0 < lo)
    (w : Lp ℝ 2 (cylMeas N lo hi)) {ψ : ℝ × ℝ → ℝ} (hψ_test : IsCylTest N lo hi ψ)
    (hψ_norm : ‖(isCylTest_memLp hlo hψ_test).toLp ψ‖ ≤ 1) :
    (∫ q, |(w : ℝ × ℝ → ℝ) q * ψ q| ∂(cylMeas N lo hi)) ≤ ‖w‖ := by
  have hψ_lp := isCylTest_memLp hlo hψ_test
  have hmem_abs : MemLp (fun q => |(w : ℝ × ℝ → ℝ) q|) 2 (cylMeas N lo hi) := (Lp.memLp w).norm
  have hmem_ψabs : MemLp (fun q => |ψ q|) 2 (cylMeas N lo hi) := hψ_lp.norm
  let u1 := hmem_abs.toLp _
  let u2 := hmem_ψabs.toLp _
  have hcs := abs_real_inner_le_norm u1 u2
  have hinner_eq : ⟪u1, u2⟫ = ∫ q, |(w : ℝ × ℝ → ℝ) q * ψ q| ∂(cylMeas N lo hi) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem_abs.coeFn_toLp, hmem_ψabs.coeFn_toLp] with q h1 h2
    rw [h1, h2, real_inner_eq_re_inner]; simp [abs_mul, mul_comm]
  have hn1 : ‖u1‖ = ‖w‖ := by
    have hsq1 : ‖u1‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_abs.coeFn_toLp] with q hq
      rw [hq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    nlinarith [norm_nonneg u1, norm_nonneg w]
  have hn2 : ‖u2‖ ≤ 1 := by
    have hsq2 : ‖u2‖ ^ 2 = ‖hψ_lp.toLp ψ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hmem_ψabs.coeFn_toLp, hψ_lp.coeFn_toLp] with q h1 h2
      rw [h1, h2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    nlinarith [norm_nonneg u2, norm_nonneg (hψ_lp.toLp ψ)]
  rw [hinner_eq, hn1, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hcs
  exact hcs.trans (by nlinarith [norm_nonneg w])

private lemma leibniz_case1_main_bound {N lo hi B Mg : ℝ} (hlo : 0 < lo)
    {G ψ : ℝ × ℝ → ℝ} {wf : Lp ℝ 2 (cylMeas N lo hi)}
    (hψ_test : IsCylTest N lo hi ψ)
    (hψ_norm : ‖(isCylTest_memLp hlo hψ_test).toLp ψ‖ ≤ 1)
    (hG_cont : ContinuousOn G (univ ×ˢ symE lo hi))
    (hMg0 : 0 ≤ Mg) (hMg_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |G q| ≤ Mg)
    (hMg_B : Mg * ‖wf‖ ≤ B) :
    Integrable (fun q => (G q * (wf : ℝ × ℝ → ℝ) q) * ψ q) (cylMeas N lo hi) ∧
    |∫ q, (G q * (wf : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| ≤ B := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hae_cyl : ∀ᵐ q ∂(cylMeas N lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
    rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
  have hψ_lp := isCylTest_memLp hlo hψ_test
  have hwfψ_int : Integrable (fun q => (wf : ℝ × ℝ → ℝ) q * ψ q) (cylMeas N lo hi) :=
    (Lp.memLp wf).integrable_mul hψ_lp
  have hGwf_int : Integrable (fun q => (G q * (wf : ℝ × ℝ → ℝ) q) * ψ q) (cylMeas N lo hi) := by
    have hG_m : AEStronglyMeasurable G (cylMeas N lo hi) := by
      rw [hmeas_eq]
      exact (hG_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    refine (hwfψ_int.norm.const_mul Mg).mono'
      ((hG_m.mul (Lp.aestronglyMeasurable wf)).mul hψ_test.1.continuous.aestronglyMeasurable) ?_
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hMg_bd q ⟨mem_univ _, hq.2⟩) (abs_nonneg _)
  refine ⟨hGwf_int, ?_⟩
  have h1 : |∫ q, (G q * (wf : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| ≤
      ∫ q, |(G q * (wf : ℝ × ℝ → ℝ) q) * ψ q| ∂(cylMeas N lo hi) := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (f := fun q => (G q * (wf : ℝ × ℝ → ℝ) q) * ψ q) (μ := cylMeas N lo hi)
  have h2 : (∫ q, |(G q * (wf : ℝ × ℝ → ℝ) q) * ψ q| ∂(cylMeas N lo hi)) ≤
      Mg * ∫ q, |(wf : ℝ × ℝ → ℝ) q * ψ q| ∂(cylMeas N lo hi) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hGwf_int.abs (hwfψ_int.abs.const_mul Mg) ?_
    filter_upwards [hae_cyl] with q hq
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hMg_bd q ⟨mem_univ _, hq.2⟩) (abs_nonneg _)
  have h3 : (∫ q, |(wf : ℝ × ℝ → ℝ) q * ψ q| ∂(cylMeas N lo hi)) ≤ ‖wf‖ :=
    integral_abs_mul_le_norm_of_le_one hlo wf hψ_test hψ_norm
  exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 hMg0).trans hMg_B))

lemma leibniz_term_case1 {N lo hi δ η' B : ℝ} (hN : 1 ≤ N) (hlo : 0 < lo)
    (hδ : 0 < δ) (hη' : 0 < η') {a b : ℕ}
    {g G ψ : ℝ × ℝ → ℝ} {wg wf : Lp ℝ 2 (cylMeas N lo hi)}
    (hg_per : PerXRaw N g)
    (hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hwg : HasWeakDxy N lo hi a b g wg)
    (hψ_test : IsCylTest N lo hi ψ)
    (hψ_supp : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| → ψ q = 0)
    (hψ_norm : ‖(isCylTest_memLp hlo hψ_test).toLp ψ‖ ≤ 1)
    (hG_per : PerXRaw N G) (hG_cont : ContinuousOn G (univ ×ˢ symE lo hi))
    (hG_ae : ∀ᵐ q ∂(cylMeas N lo hi), (wg : ℝ × ℝ → ℝ) q = G q)
    {Mg : ℝ} (hMg0 : 0 ≤ Mg) (hMg_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |G q| ≤ Mg)
    (hMg_B : Mg * ‖wf‖ ≤ B) :
    ∃ ε_ab > 0, ∀ ε : ℝ, 0 < ε → ε < ε_ab →
      |∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| ≤ B + η' := by
  have hNpos : 0 < N := by linarith
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hψ_lp := isCylTest_memLp hlo hψ_test
  have hwfψ_int : Integrable (fun q => (wf : ℝ × ℝ → ℝ) q * ψ q) (cylMeas N lo hi) :=
    (Lp.memLp wf).integrable_mul hψ_lp
  obtain ⟨hGwf_int, hbd_G⟩ := leibniz_case1_main_bound hlo hψ_test hψ_norm hG_cont hMg0 hMg_bd hMg_B
  let L1 : ℝ := ∫ q, |(wf : ℝ × ℝ → ℝ) q * ψ q| ∂(cylMeas N lo hi)
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨ε₁, hε1_pos, hε1⟩ := moll2D_tendsto_uniform hNpos hlo hδ hG_per hG_cont
    (η' / (L1 + 1)) (by positivity)
  refine ⟨min (min ε₁ (δ / 2)) (min (π / 2) 1), lt_min (lt_min hε1_pos (by linarith)) (lt_min (by positivity) zero_lt_one),
    fun ε hε hε_lt => ?_⟩
  have hε_1 : ε < ε₁ := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hε_δ : ε < δ / 2 := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hε_π : ε < π / 2 := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hε_one : ε < 1 := lt_of_lt_of_le hε_lt ((min_le_right _ _).trans (min_le_right _ _))
  have hmoll_eq_G : ∀ q : ℝ × ℝ, moll2D lo hi ε (perExt N (wg : ℝ × ℝ → ℝ)) q = moll2D lo hi ε G q :=
    moll2D_perExt_eq_of_ae hNpos hlo hε hε_one hG_per hG_cont hG_ae
  have hdiff_pt : ∀ q : ℝ × ℝ,
      |(dxyRaw a b (moll2D lo hi ε g) q - G q) * ((wf : ℝ × ℝ → ℝ) q * ψ q)| ≤
        (η' / (L1 + 1)) * |(wf : ℝ × ℝ → ℝ) q * ψ q| := fun q => by
    by_cases hq : |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2|
    · rw [hψ_supp q hq, mul_zero, mul_zero, abs_zero, mul_zero]
    · rw [not_or] at hq; push Not at hq
      have h1 := dxyRaw_moll2D_eq_of_hasWeakDxy hN hlo hδ hε hε_δ hε_π hg_per hg_int hwg ⟨hq.1.le, hq.2.le⟩
      rw [h1, hmoll_eq_G q, abs_mul]
      exact mul_le_mul_of_nonneg_right (hε1 ε hε hε_1 q hq.1.le hq.2.le) (abs_nonneg _)
  have hMwf_int : Integrable (fun q => (dxyRaw a b (moll2D lo hi ε g) q *
      (wf : ℝ × ℝ → ℝ) q) * ψ q) (cylMeas N lo hi) := by
    have hc := (contDiff_dxyRaw a b (contDiff_and_dxyRaw_moll2D hNpos hlo hε hg_per hg_int).1).continuous
    obtain ⟨M0, hM0⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
    refine (hwfψ_int.norm.const_mul (max M0 0)).mono'
      ((hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable wf)).mul hψ_test.1.continuous.aestronglyMeasurable) ?_
    have hae_cyl : ∀ᵐ q ∂(cylMeas N lo hi), q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi := by
      rw [hmeas_eq]; exact ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))
    filter_upwards [hae_cyl] with q hq
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
    have := (hM0 q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left M0 0)
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have hbd_diff : |(∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) -
      (∫ q, (G q * (wf : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))| ≤ η' := by
    rw [← integral_sub hMwf_int hGwf_int]
    have hrew : (fun q => (dxyRaw a b (moll2D lo hi ε g) q * (wf : ℝ × ℝ → ℝ) q) * ψ q -
        (G q * (wf : ℝ × ℝ → ℝ) q) * ψ q) =
        fun q => (dxyRaw a b (moll2D lo hi ε g) q - G q) * ((wf : ℝ × ℝ → ℝ) q * ψ q) :=
      funext fun _ => by ring
    rw [hrew]
    have h1 : |∫ q, (dxyRaw a b (moll2D lo hi ε g) q - G q) * ((wf : ℝ × ℝ → ℝ) q * ψ q) ∂(cylMeas N lo hi)| ≤
        ∫ q, |(dxyRaw a b (moll2D lo hi ε g) q - G q) * ((wf : ℝ × ℝ → ℝ) q * ψ q)| ∂(cylMeas N lo hi) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => (dxyRaw a b (moll2D lo hi ε g) q - G q) * ((wf : ℝ × ℝ → ℝ) q * ψ q))
        (μ := cylMeas N lo hi)
    have h2 : (∫ q, |(dxyRaw a b (moll2D lo hi ε g) q - G q) * ((wf : ℝ × ℝ → ℝ) q * ψ q)| ∂(cylMeas N lo hi)) ≤
        (η' / (L1 + 1)) * L1 := by
      change (∫ q, |(dxyRaw a b (moll2D lo hi ε g) q - G q) * ((wf : ℝ × ℝ → ℝ) q * ψ q)| ∂(cylMeas N lo hi)) ≤
        (η' / (L1 + 1)) * ∫ q, |(wf : ℝ × ℝ → ℝ) q * ψ q| ∂(cylMeas N lo hi)
      rw [← integral_const_mul]
      refine integral_mono (((hMwf_int.sub hGwf_int).congr (Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring)).abs)
        (hwfψ_int.abs.const_mul _) hdiff_pt
    have h3 : (η' / (L1 + 1)) * L1 ≤ η' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < L1 + 1)]; nlinarith
    exact h1.trans (h2.trans h3)
  linarith [abs_sub_abs_le_abs_sub
    (∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))
    (∫ q, (G q * (wf : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi))]

lemma leibniz_term_case2 {N lo hi δ η' B : ℝ} (hN : 1 ≤ N) (hlo : 0 < lo)
    (hδ : 0 < δ) (hη' : 0 < η') {a b : ℕ}
    {g F ψ : ℝ × ℝ → ℝ} {wg wf : Lp ℝ 2 (cylMeas N lo hi)}
    (hg_per : PerXRaw N g)
    (hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hwg : HasWeakDxy N lo hi a b g wg)
    (hψ_test : IsCylTest N lo hi ψ)
    (hψ_supp : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| → ψ q = 0)
    (hψ_norm : ‖(isCylTest_memLp hlo hψ_test).toLp ψ‖ ≤ 1)
    (hF_per : PerXRaw N F) (hF_cont : ContinuousOn F (univ ×ˢ symE lo hi))
    (hF_ae : ∀ᵐ q ∂(cylMeas N lo hi), (wf : ℝ × ℝ → ℝ) q = F q)
    {Mf : ℝ} (hMf0 : 0 ≤ Mf) (hMf_bd : ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |F q| ≤ Mf)
    (hMf_B : ‖wg‖ * Mf ≤ B) :
    ∃ ε_ab > 0, ∀ ε : ℝ, 0 < ε → ε < ε_ab →
      |∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| ≤ B + η' := by
  have hNpos : 0 < N := by linarith
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hfin_cyl : IsFiniteMeasure (cylMeas N lo hi) := by
    rw [hmeas_eq]
    exact ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (isCompact_symE hlo).measure_lt_top⟩
  have hψ_lp := isCylTest_memLp hlo hψ_test
  let φ : ℝ × ℝ → ℝ := fun q => extE lo hi F q * ψ q
  have hφ_per : PerXRaw N φ := fun q => by
    dsimp only [φ, extE]; rw [hψ_test.2.1 q]; split_ifs with hy
    · rw [hF_per q]
    · rfl
  have hφ_supp : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2| → φ q = 0 := fun q hq => by
    dsimp only [φ]; rw [hψ_supp q hq, mul_zero]
  have hφ_cont : Continuous φ := by
    rw [continuous_iff_continuousAt]
    intro q₀
    by_cases hq : |q₀.2| < lo + δ / 2 ∨ hi - δ / 2 < |q₀.2|
    · have hev : φ =ᶠ[nhds q₀] 0 := by
        have hopen : IsOpen {q : ℝ × ℝ | |q.2| < lo + δ / 2 ∨ hi - δ / 2 < |q.2|} :=
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
            (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
        filter_upwards [hopen.mem_nhds hq] with q hqq
        exact hφ_supp q (hqq.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith)))
      exact continuousAt_const.congr hev.symm
    · push Not at hq
      have hmem_open : q₀ ∈ {q : ℝ × ℝ | lo < |q.2| ∧ |q.2| < hi} := ⟨by linarith, by linarith⟩
      have hopen : IsOpen {q : ℝ × ℝ | lo < |q.2| ∧ |q.2| < hi} :=
        (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      have hev : φ =ᶠ[nhds q₀] fun q => F q * ψ q := by
        filter_upwards [hopen.mem_nhds hmem_open] with q hqq
        dsimp only [φ, extE]
        have hE : q.2 ∈ symE lo hi := ⟨hqq.1.le, hqq.2.le⟩
        simp only [hE, ↓reduceIte]
      have hF_ca : ContinuousAt F q₀ := (hF_cont q₀ ⟨mem_univ _, hmem_open.1.le, hmem_open.2.le⟩).continuousAt
        (Filter.mem_of_superset (hopen.mem_nhds hmem_open) fun q hqq => ⟨mem_univ _, hqq.1.le, hqq.2.le⟩)
      exact (hF_ca.mul hψ_test.1.continuous.continuousAt).congr hev.symm
  let wgf : ℝ × ℝ → ℝ := (wg : ℝ × ℝ → ℝ)
  have hwg_L1 : Integrable wgf (cylMeas N lo hi) := (Lp.memLp wg).integrable one_le_two
  set I2 := ∫ q, |wgf q| ∂(cylMeas N lo hi)
  have hI2_nn : 0 ≤ I2 := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨ε₂, hε2_pos, hε2⟩ := moll2D_tendsto_uniform hNpos hlo (show 0 < δ / 2 by linarith) hφ_per hφ_cont.continuousOn
    (η' / (I2 + 1)) (by positivity)
  refine ⟨min (min ε₂ (δ / 2)) (π / 2), lt_min (lt_min hε2_pos (by linarith)) (by positivity),
    fun ε hε hε_lt => ?_⟩
  have hε_2 : ε < ε₂ := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_left _ _))
  have hε_δ : ε < δ / 2 := lt_of_lt_of_le hε_lt ((min_le_left _ _).trans (min_le_right _ _))
  have hε_π : ε < π / 2 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hwg_per_int : IntegrableOn (perExt N wgf) (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume := by
    have hwL1 := hwg_L1
    rw [hmeas_eq] at hwL1
    refine hwL1.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_Ioc.prod (measurableSet_symE hlo))]
    have hsing : volume ({(2 * π * N : ℝ)} : Set ℝ) = 0 := measure_singleton _
    have hnull : (volume : Measure (ℝ × ℝ)) ({(2 * π * N : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hsing, zero_mul]
    filter_upwards [compl_mem_ae_iff.2 hnull] with p hp hmem
    exact (perExt_eq_on_Ico hNpos wgf ⟨hmem.1.1.le, lt_of_le_of_ne hmem.1.2 fun heq => hp ⟨heq, mem_univ _⟩⟩).symm
  have hstep1 : (∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)) =
      ∫ q, moll2D lo hi ε (perExt N wgf) q * φ q ∂(cylMeas N lo hi) := by
    refine integral_congr_ae ?_
    have hmem_E : ∀ᵐ q ∂(cylMeas N lo hi), q.2 ∈ symE lo hi := by
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq; exact hq.2
    filter_upwards [hF_ae, hmem_E] with q hqF hqE
    dsimp only [φ, extE]; simp only [hqE, ↓reduceIte]
    by_cases hqs : |q.2| ≤ lo + δ ∨ hi - δ ≤ |q.2|
    · rw [hψ_supp q hqs, mul_zero, mul_zero, mul_zero]
    · rw [not_or] at hqs; push Not at hqs
      rw [hqF, dxyRaw_moll2D_eq_of_hasWeakDxy hN hlo hδ hε hε_δ hε_π hg_per hg_int hwg ⟨hqs.1.le, hqs.2.le⟩]
      ring
  rw [hstep1, integral_moll2D_mul_eq hNpos hlo hδ hε hε_δ (perXRaw_perExt hNpos _) hwg_per_int hφ_per hφ_cont hφ_supp]
  have hstep2 : (∫ q, perExt N wgf q * moll2D lo hi ε φ q ∂(cylMeas N lo hi)) =
      ∫ q, wgf q * moll2D lo hi ε φ q ∂(cylMeas N lo hi) := by
    rw [hmeas_eq]
    refine setIntegral_congr_ae (measurableSet_Ioc.prod (measurableSet_symE hlo)) ?_
    have hsing : volume ({(2 * π * N : ℝ)} : Set ℝ) = 0 := measure_singleton _
    have hnull : (volume : Measure (ℝ × ℝ)) ({(2 * π * N : ℝ)} ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hsing, zero_mul]
    filter_upwards [compl_mem_ae_iff.2 hnull] with p hp hmem
    rw [perExt_eq_on_Ico hNpos wgf ⟨hmem.1.1.le, lt_of_le_of_ne hmem.1.2 fun heq => hp ⟨heq, mem_univ _⟩⟩]
  rw [hstep2]
  have hmoll_φ_zero : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ / 2 ∨ hi - δ / 2 ≤ |q.2| → moll2D lo hi ε φ q = 0 := fun q hq => by
    dsimp only [moll2D]
    have hzero : ∀ u ∈ Icc (-ε) ε, ∀ v ∈ Icc (-ε) ε, extE lo hi φ (q.1 - u, q.2 - v) = 0 := fun u _ v hv => by
      dsimp only [extE]; split_ifs with hy
      · apply hφ_supp (q.1 - u, q.2 - v)
        have hab : |v| ≤ ε := abs_le.2 hv
        have htri1 : |q.2 - v| ≤ |q.2| + |v| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le q.2 (-v)
        have htri2 : |q.2| - |v| ≤ |q.2 - v| := by linarith [abs_sub_abs_le_abs_sub q.2 v]
        exact hq.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
      · rfl
    have h1 : ∀ u ∈ Icc (-ε) ε, (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi φ (q.1 - u, q.2 - v)) = 0 :=
      fun u hu => by
        have hcongr : (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi φ (q.1 - u, q.2 - v)) =
            ∫ _v in Icc (-ε) ε, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Icc fun v hv => by rw [hzero u hu v hv, mul_zero]
        rw [hcongr]; simp
    have h2 : (∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi φ (q.1 - u, q.2 - v)) =
        ∫ _u in Icc (-ε) ε, (0 : ℝ) := setIntegral_congr_fun measurableSet_Icc h1
    rw [h2]; simp
  have hdiff_φ : ∀ q : ℝ × ℝ, |moll2D lo hi ε φ q - φ q| ≤ η' / (I2 + 1) := fun q => by
    by_cases hq : |q.2| ≤ lo + δ / 2 ∨ hi - δ / 2 ≤ |q.2|
    · rw [hmoll_φ_zero q hq, hφ_supp q (hq.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))),
        sub_self, abs_zero]
      positivity
    · rw [not_or] at hq; push Not at hq
      exact hε2 ε hε hε_2 q hq.1.le hq.2.le
  have hφ_int : Integrable (fun q => wgf q * φ q) (cylMeas N lo hi) := by
    obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hφ_cont.continuousOn
    refine (hwg_L1.norm.const_mul (max Mφ 0)).mono'
      ((Lp.aestronglyMeasurable wg).mul hφ_cont.aestronglyMeasurable) ?_
    rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max Mφ 0)]
    have := (hMφ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mφ 0)
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hmoll_int : Integrable (fun q => wgf q * moll2D lo hi ε φ q) (cylMeas N lo hi) := by
    have hφ_int_box : IntegrableOn φ (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
      (hφ_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_symE hlo))).mono_set
        (prod_mono Ioc_subset_Icc_self subset_rfl)
    have hc := (contDiff_and_dxyRaw_moll2D hNpos hlo hε hφ_per hφ_int_box).1.continuous
    obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
    refine (hwg_L1.norm.const_mul (max Mφ 0)).mono'
      ((Lp.aestronglyMeasurable wg).mul hc.aestronglyMeasurable) ?_
    rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max Mφ 0)]
    have := (hMφ q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mφ 0)
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hbd_main : |∫ q, wgf q * φ q ∂(cylMeas N lo hi)| ≤ B := by
    have h1 : |∫ q, wgf q * φ q ∂(cylMeas N lo hi)| ≤ ∫ q, |wgf q * φ q| ∂(cylMeas N lo hi) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => wgf q * φ q) (μ := cylMeas N lo hi)
    have h2 : (∫ q, |wgf q * φ q| ∂(cylMeas N lo hi)) ≤
        Mf * ∫ q, |wgf q * ψ q| ∂(cylMeas N lo hi) := by
      rw [← integral_const_mul]
      refine integral_mono_ae hφ_int.abs (((Lp.memLp wg).integrable_mul hψ_lp).abs.const_mul Mf) ?_
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      dsimp only [φ, extE]; simp only [hq.2, ↓reduceIte]
      rw [abs_mul, abs_mul, abs_mul]
      have hbdF := hMf_bd q ⟨mem_univ _, hq.2⟩
      calc |wgf q| * (|F q| * |ψ q|) = |F q| * (|wgf q| * |ψ q|) := by ring
        _ ≤ Mf * (|wgf q| * |ψ q|) := mul_le_mul_of_nonneg_right hbdF (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h3 : (∫ q, |wgf q * ψ q| ∂(cylMeas N lo hi)) ≤ ‖wg‖ :=
      integral_abs_mul_le_norm_of_le_one hlo wg hψ_test hψ_norm
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left h3 hMf0).trans (by linarith [hMf_B])))
  have hbd_diff : |(∫ q, wgf q * moll2D lo hi ε φ q ∂(cylMeas N lo hi)) -
      (∫ q, wgf q * φ q ∂(cylMeas N lo hi))| ≤ η' := by
    rw [← integral_sub hmoll_int hφ_int]
    have hrew : (fun q => wgf q * moll2D lo hi ε φ q - wgf q * φ q) =
        fun q => wgf q * (moll2D lo hi ε φ q - φ q) := funext fun _ => by ring
    rw [hrew]
    have h1 : |∫ q, wgf q * (moll2D lo hi ε φ q - φ q) ∂(cylMeas N lo hi)| ≤
        ∫ q, |wgf q * (moll2D lo hi ε φ q - φ q)| ∂(cylMeas N lo hi) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => wgf q * (moll2D lo hi ε φ q - φ q)) (μ := cylMeas N lo hi)
    have h2 : (∫ q, |wgf q * (moll2D lo hi ε φ q - φ q)| ∂(cylMeas N lo hi)) ≤
        (η' / (I2 + 1)) * I2 := by
      rw [← integral_const_mul]
      refine integral_mono (((hmoll_int.sub hφ_int).congr (Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring)).abs)
        (hwg_L1.abs.const_mul _) fun q => ?_
      rw [abs_mul, mul_comm (η' / (I2 + 1))]
      exact mul_le_mul_of_nonneg_left (hdiff_φ q) (abs_nonneg _)
    have h3 : (η' / (I2 + 1)) * I2 ≤ η' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < I2 + 1)]; nlinarith
    exact h1.trans (h2.trans h3)
  linarith [abs_sub_abs_le_abs_sub
    (∫ q, wgf q * moll2D lo hi ε φ q ∂(cylMeas N lo hi))
    (∫ q, wgf q * φ q ∂(cylMeas N lo hi))]

/-- Master Leibniz bound for `g * f`: given `g` `PerXRaw N` `ContinuousOn` `univ ×ˢ symE lo hi`,
`f` `PerXRaw N` integrable on `Ioc 0 (2πN) ×ˢ symE lo hi`, strong weak derivative tables `wg, wf`
up to `(i, j)`, and for every `(a, b)` with `a ≤ i, b ≤ j` EITHER `wg a b` agrees a.e. with a
`PerXRaw N` `ContinuousOn` function bounded by `Mg` (so the term has `L²` bound `Mg * ‖wf (i-a) (j-b)‖`)
OR `wf (i-a) (j-b)` agrees a.e. with a `PerXRaw N` `ContinuousOn` function bounded by `Mf`
(so the term has `L²` bound `‖wg a b‖ * Mf`), then
`weakL2Raw N lo hi i j (g * f) ≤ ofReal (∑_{a≤i} ∑_{b≤j} C(i,a) C(j,b) * B a b)`. -/
theorem weakL2Raw_mul_leibniz {N lo hi : ℝ} (hN : 1 ≤ N) (hlo : 0 < lo)
    {i j : ℕ} {g f : ℝ × ℝ → ℝ}
    (hg_per : PerXRaw N g) (hg_cont : ContinuousOn g (univ ×ˢ symE lo hi))
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (wg wf : ℕ → ℕ → Lp ℝ 2 (cylMeas N lo hi))
    (hwg : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy N lo hi a b g (wg a b))
    (hwf : ∀ a ≤ i, ∀ b ≤ j, HasWeakDxy N lo hi a b f (wf a b))
    (B : ℕ → ℕ → ℝ) (hB_nn : ∀ a ≤ i, ∀ b ≤ j, 0 ≤ B a b)
    (hsplit : ∀ a ≤ i, ∀ b ≤ j,
      (∃ G : ℝ × ℝ → ℝ, PerXRaw N G ∧ ContinuousOn G (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas N lo hi), (wg a b : ℝ × ℝ → ℝ) q = G q) ∧
        ∃ Mg ≥ 0, (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |G q| ≤ Mg) ∧
          Mg * ‖wf (i - a) (j - b)‖ ≤ B a b) ∨
      (∃ F : ℝ × ℝ → ℝ, PerXRaw N F ∧ ContinuousOn F (univ ×ˢ symE lo hi) ∧
        (∀ᵐ q ∂(cylMeas N lo hi), (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q = F q) ∧
        ∃ Mf ≥ 0, (∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |F q| ≤ Mf) ∧
          ‖wg a b‖ * Mf ≤ B a b)) :
    weakL2Raw N lo hi i j (fun q => g q * f q) ≤
      ENNReal.ofReal (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (i.choose a * j.choose b : ℝ) * B a b) := by
  have hNpos : 0 < N := by linarith
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hg_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hfin_cyl : IsFiniteMeasure (cylMeas N lo hi) := by
    rw [hmeas_eq]
    exact ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (isCompact_symE hlo).measure_lt_top⟩
  have hsum_nn : 0 ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
      (i.choose a * j.choose b : ℝ) * B a b :=
    Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb =>
      mul_nonneg (by positivity) (hB_nn a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
        b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)))
  -- For any test function `ψ` with `‖ψ‖_{L²} ≤ 1`, pass `ε → 0⁺` in `hasWeakDxy_smooth_mul_leibniz`!
  refine iSup_le fun ⟨ψ, hψ_test, hψ_L2⟩ => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨δ, hδ, hψ_supp⟩ := hψ_test.2.2
  have hψ_lp := isCylTest_memLp hlo hψ_test
  have hψ_norm : ‖hψ_lp.toLp ψ‖ ≤ 1 := by
    have hsq : ‖hψ_lp.toLp ψ‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hcongr : (∫ q, ⟪(hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q, (hψ_lp.toLp ψ : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas N lo hi)) =
          ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) := by
        refine integral_congr_ae ?_
        filter_upwards [hψ_lp.coeFn_toLp] with q hq
        rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [hcongr]; simpa using hψ_L2
    nlinarith [norm_nonneg (hψ_lp.toLp ψ)]
  -- Show `|∫ (g * f) * dxyRaw i j ψ| ≤ (∑∑ C(i,a) C(j,b) B a b) + η` for EVERY `η > 0`!
  refine le_of_forall_pos_le_add fun η hη => ?_
  let K : ℝ := ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)
  have hK_pos : 0 < K + 1 := by
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
    linarith
  -- Step A: `ε_g` so that `|∫ (moll2D ε g - g) * (f * dxyRaw i j ψ)| ≤ η / 2`
  have hf_dxy_int : Integrable (fun q => f q * dxyRaw i j ψ q) (cylMeas N lo hi) := by
    have hc := (contDiff_dxyRaw i j hψ_test.1).continuous
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
    rw [hmeas_eq]
    refine (hf_int.norm.const_mul (max M 0)).mono' (hf_int.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_mul, mul_comm (max M 0)]
    have := (hM q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left M 0)
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  set Lf := ∫ q, |f q * dxyRaw i j ψ q| ∂(cylMeas N lo hi)
  have hLf_nn : 0 ≤ Lf := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨ε_g, hεg_pos, hεg⟩ := moll2D_tendsto_uniform hNpos hlo (show 0 < δ / 2 by linarith) hg_per hg_cont
    ((η / 2) / (Lf + 1)) (by positivity)
  -- Step B: For each `(a, b)` with `a ≤ i, b ≤ j`, choose `ε_{a,b} > 0` so that
  -- `|∫ (dxyRaw a b (moll2D ε g) * wf (i-a) (j-b)) * ψ| ≤ B a b + (η / 2) / (K + 1)`!
  have hterm_eps : ∀ a ≤ i, ∀ b ≤ j, ∃ ε_ab > 0, ∀ ε : ℝ, 0 < ε → ε < ε_ab →
      |∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| ≤
        B a b + (η / 2) / (K + 1) := by
    intro a ha b hb
    rcases hsplit a ha b hb with
      ⟨G, hG_per, hG_cont, hG_ae, Mg, hMg0, hMg_bd, hMg_B⟩ |
      ⟨F, hF_per, hF_cont, hF_ae, Mf, hMf0, hMf_bd, hMf_B⟩
    · exact leibniz_term_case1 hN hlo hδ (by positivity) hg_per hg_int (hwg a ha b hb)
        hψ_test hψ_supp hψ_norm hG_per hG_cont hG_ae hMg0 hMg_bd hMg_B
    · exact leibniz_term_case2 hN hlo hδ (by positivity) hg_per hg_int (hwg a ha b hb)
        hψ_test hψ_supp hψ_norm hF_per hF_cont hF_ae hMf0 hMf_bd hMf_B
  -- Pick one `ε > 0` smaller than `ε_g` and all `ε_{a,b}` for `a ≤ i, b ≤ j`!
  choose ε_ab hεab_pos hεab using hterm_eps
  let S_idx := Finset.range (i + 1) ×ˢ Finset.range (j + 1)
  have hε_exists : ∃ ε > 0, ε < ε_g ∧ ∀ p ∈ S_idx,
      ∀ ha : p.1 ≤ i, ∀ hb : p.2 ≤ j, ε < ε_ab p.1 ha p.2 hb := by
    let vals : Finset ℝ := S_idx.attach.image fun x =>
      ε_ab x.1.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 x.2).1))
        x.1.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 x.2).2))
    let all_vals : Finset ℝ := insert ε_g vals
    have hne : all_vals.Nonempty := Finset.insert_nonempty _ _
    let m0 := all_vals.min' hne
    have hm0_pos : 0 < m0 := by
      have hmem := Finset.min'_mem all_vals hne
      rcases Finset.mem_insert.1 hmem with hm0 | hvals
      · dsimp only [m0]; rw [hm0]; exact hεg_pos
      · rcases Finset.mem_image.1 hvals with ⟨x, _, hx⟩
        dsimp only [m0]; rw [← hx]; exact hεab_pos _ _ _ _
    refine ⟨m0 / 2, by linarith, lt_of_lt_of_le (by linarith : m0 / 2 < m0)
      (Finset.min'_le all_vals ε_g (Finset.mem_insert_self _ _)), fun p hp ha hb => ?_⟩
    refine lt_of_lt_of_le (by linarith : m0 / 2 < m0) (Finset.min'_le all_vals _ ?_)
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨ε, hε, hε_lt_g, hε_lt_ab⟩ := hε_exists
  -- Step C: Apply `hasWeakDxy_smooth_mul_leibniz` to `h = moll2D lo hi ε g`!
  have hleib := hasWeakDxy_smooth_mul_leibniz hlo wf hwf
    (contDiff_and_dxyRaw_moll2D hNpos hlo hε hg_per hg_int).1 (perXRaw_moll2D hg_per) hψ_test
  have hRHS_bd : |∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)| ≤
      (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) * B a b) + η / 2 := by
    rw [hleib, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) *
            ∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)|
        ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) *
            |∫ q, (dxyRaw a b (moll2D lo hi ε g) q * (wf (i - a) (j - b) : ℝ × ℝ → ℝ) q) * ψ q ∂(cylMeas N lo hi)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) *
            (B a b + (η / 2) / (K + 1)) := by
          refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
          have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
          have hb' : b ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
          exact mul_le_mul_of_nonneg_left
            (hεab a ha' b hb' ε hε (hε_lt_ab (a, b) (Finset.mem_product.2 ⟨ha, hb⟩) ha' hb')) (by positivity)
      _ = (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) * B a b) +
            K * ((η / 2) / (K + 1)) := by
          have h1 : ∀ a, (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) * (B a b + (η / 2) / (K + 1))) =
              (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) * B a b) +
              (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) * ((η / 2) / (K + 1)) := fun a => by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
      _ ≤ (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) * B a b) + η / 2 := by
          have hle : K * ((η / 2) / (K + 1)) ≤ η / 2 := by
            rw [mul_div_assoc', div_le_iff₀ hK_pos]; nlinarith
          linarith
  have hLHS_diff : |(∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi)) -
      (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi))| ≤ η / 2 := by
    have hg_mul_int : Integrable (fun q => (g q * f q) * dxyRaw i j ψ q) (cylMeas N lo hi) := by
      obtain ⟨Mg, hMg⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) (hg_cont.mono (prod_mono (subset_univ _) subset_rfl))
      have hg_m : AEStronglyMeasurable g (cylMeas N lo hi) := by
        rw [hmeas_eq]
        exact (hg_cont.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
          (measurableSet_Ioc.prod (measurableSet_symE hlo))
      refine (hf_dxy_int.norm.const_mul (max Mg 0)).mono'
        ((hg_m.mul (by rw [hmeas_eq]; exact hf_int.aestronglyMeasurable)).mul (contDiff_dxyRaw i j hψ_test.1).continuous.aestronglyMeasurable) ?_
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
      have := (hMg q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mg 0)
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hm_mul_int : Integrable (fun q => (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q) (cylMeas N lo hi) := by
      have hc := (contDiff_and_dxyRaw_moll2D hNpos hlo hε hg_per hg_int).1.continuous
      obtain ⟨Mm, hMm⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
        (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) hc.continuousOn
      refine (hf_dxy_int.norm.const_mul (max Mm 0)).mono'
        ((hc.aestronglyMeasurable.mul (by rw [hmeas_eq]; exact hf_int.aestronglyMeasurable)).mul
          (contDiff_dxyRaw i j hψ_test.1).continuous.aestronglyMeasurable) ?_
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
      have := (hMm q ⟨Ioc_subset_Icc_self hq.1, hq.2⟩).trans (le_max_left Mm 0)
      rw [Real.norm_eq_abs] at this
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    rw [← integral_sub hg_mul_int hm_mul_int]
    have hrew : (fun q => (g q * f q) * dxyRaw i j ψ q - (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q) =
        fun q => (g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q) := funext fun _ => by ring
    rw [hrew]
    have h1 : |∫ q, (g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q) ∂(cylMeas N lo hi)| ≤
        ∫ q, |(g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q)| ∂(cylMeas N lo hi) := by
      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun q => (g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q)) (μ := cylMeas N lo hi)
    have h2 : (∫ q, |(g q - moll2D lo hi ε g q) * (f q * dxyRaw i j ψ q)| ∂(cylMeas N lo hi)) ≤
        ((η / 2) / (Lf + 1)) * Lf := by
      rw [← integral_const_mul]
      refine integral_mono ((hg_mul_int.sub hm_mul_int).congr (Eventually.of_forall fun _ => by simp only [Pi.sub_apply]; ring) |>.abs)
        (hf_dxy_int.abs.const_mul _) fun q => ?_
      by_cases hq : |q.2| ≤ lo + δ / 2 ∨ hi - δ / 2 ≤ |q.2|
      · have hd0 : dxyRaw i j ψ q = 0 := by
          have hopen : IsOpen {p : ℝ × ℝ | |p.2| < lo + δ ∨ hi - δ < |p.2|} :=
            (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
              (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
          have hq_mem : q ∈ {p : ℝ × ℝ | |p.2| < lo + δ ∨ hi - δ < |p.2|} :=
            hq.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
          have hev : ψ =ᶠ[nhds q] (fun _ => (0 : ℝ)) := by
            filter_upwards [hopen.mem_nhds hq_mem] with p hp
            exact hψ_supp p (hp.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))
          dsimp only [dxyRaw]
          rw [(hev.iteratedFDeriv ℝ (i + j)).eq_of_nhds]; simp
        rw [hd0, mul_zero, mul_zero, abs_zero, mul_zero]
      · rw [not_or] at hq; push Not at hq
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hεg ε hε hε_lt_g q hq.1.le hq.2.le) (abs_nonneg _)
    have h3 : ((η / 2) / (Lf + 1)) * Lf ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < Lf + 1)]; nlinarith
    exact h1.trans (h2.trans h3)
  linarith [abs_sub_abs_le_abs_sub
    (∫ q, (g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi))
    (∫ q, (moll2D lo hi ε g q * f q) * dxyRaw i j ψ q ∂(cylMeas N lo hi))]

/-! ### 3. Cylinder Sobolev product theorems: `C^m × H^m → H^m` and `H^m × H^m → H^m` (`m ≥ 3`) -/

/-- Helper: `∑_{a ≤ i} ∑_{b ≤ j} C(i, a) C(j, b) = 2^(i + j)`. -/
private lemma sum_choose_prod (i j : ℕ) :
    (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) =
      (2 : ℝ) ^ (i + j) := by
  have h1 : ∀ n : ℕ, (∑ a ∈ Finset.range (n + 1), (n.choose a : ℝ)) = (2 : ℝ) ^ n := fun n => by
    exact_mod_cast Nat.sum_range_choose n
  calc ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)
      = ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) := by
        refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ = (∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ)) * (2 : ℝ) ^ j := by
        simp_rw [h1 j, ← Finset.sum_mul]
    _ = (2 : ℝ) ^ i * (2 : ℝ) ^ j := by rw [h1 i]
    _ = (2 : ℝ) ^ (i + j) := (pow_add 2 i j).symm

/-- **`C^m × H^m → H^m` product bound** (universal constant `(m + 1) * 2^m`, completely
independent of `lo, hi, N ≥ 1`). -/
theorem hmLeRaw_mul_cm {N lo hi : ℝ} (hN : 1 ≤ N) (hlo : 0 < lo) (hlt : lo < hi)
    {m : ℕ} {g f : ℝ × ℝ → ℝ} {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hg_per : PerXRaw N g) (hg_cd : ContDiffOn ℝ (m : ℕ) g (univ ×ˢ symE lo hi))
    (hg_bd : ∀ k ≤ m, ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi,
      ‖iteratedFDerivWithin ℝ k g (univ ×ˢ symE lo hi) q‖ ≤ M)
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume)
    (hf_hm : HmLeRaw N lo hi m f A) :
    HmLeRaw N lo hi m (fun q => g q * f q) (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * M * A) := by
  have hNpos : 0 < N := by linarith
  have h2m_nn : 0 ≤ (2 : ℝ) ^ m * M * A := by positivity
  have hgf_int : Integrable (fun q => g q * f q) (cylMeas N lo hi) := by
    have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
      rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
    rw [hmeas_eq]
    have hg_m : AEStronglyMeasurable g (volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)) :=
      (hg_cd.continuousOn.mono (prod_mono (subset_univ _) subset_rfl)).aestronglyMeasurable
        (measurableSet_Ioc.prod (measurableSet_symE hlo))
    refine (hf_int.norm.const_mul M).mono' (hg_m.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hg0 : |g q| ≤ M := by
      have := hg_bd 0 (Nat.zero_le m) q ⟨mem_univ _, hq.2⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at this
    exact mul_le_mul_of_nonneg_right hg0 (abs_nonneg _)
  have hgoal : HmLeRaw N lo hi m (fun q => g q * f q) (((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * M * A)) :=
    hmLeRaw_of_forall_weakL2Raw (B := (2 : ℝ) ^ m * M * A) h2m_nn hgf_int fun i j hij => by
      -- Build weak derivative tables `wg, wf` for `a ≤ i, b ≤ j`
      have hwf_ex : ∀ a b : ℕ, ∃ w : Lp ℝ 2 (cylMeas N lo hi),
          (a + b ≤ m → ‖w‖ ≤ A ∧ HasWeakDxy N lo hi a b f w) := fun a b => by
        by_cases h : a + b ≤ m
        · obtain ⟨w, hwn, hw⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hA hf_int (weakL2Raw_le_of_hmLeRaw hA h hf_hm)
          exact ⟨w, fun _ => ⟨hwn, hw⟩⟩
        · exact ⟨0, fun h' => (h h').elim⟩
      choose wf hwf_spec using hwf_ex
      have hwg_ex : ∀ a b : ℕ, ∃ w : Lp ℝ 2 (cylMeas N lo hi),
          (a + b ≤ m → HasWeakDxy N lo hi a b g w ∧
            ∀ᵐ q ∂(cylMeas N lo hi), (w : ℝ × ℝ → ℝ) q = dxyWithinRaw lo hi a b g q) := fun a b => by
        by_cases h : a + b ≤ m
        · have hcd_ab : ContDiffOn ℝ (a + b : ℕ) g (univ ×ˢ symE lo hi) :=
            hg_cd.of_le (by exact_mod_cast h)
          obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hg_per a b hcd_ab
          exact ⟨hmem.toLp _, fun _ => ⟨hw, hmem.coeFn_toLp⟩⟩
        · exact ⟨0, fun h' => (h h').elim⟩
      choose wg hwg_spec using hwg_ex
      have hleib := weakL2Raw_mul_leibniz hN hlo hg_per (hg_cd.continuousOn) hf_int wg wf
        (fun a ha b hb => (hwg_spec a b (by omega)).1)
        (fun a ha b hb => (hwf_spec a b (by omega)).2)
        (fun _ _ => M * A) (fun _ _ _ _ => mul_nonneg hM hA)
        (fun a ha b hb => Or.inl ⟨dxyWithinRaw lo hi a b g, dxyWithinRaw_perX hg_per,
          continuousOn_dxyWithinRaw hlo hlt (hg_cd.of_le (by exact_mod_cast (show a + b ≤ m by omega))),
          (hwg_spec a b (by omega)).2, M, hM,
          fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi a b g q).trans (hg_bd (a + b) (by omega) q hq),
          mul_le_mul_of_nonneg_left (hwf_spec (i - a) (j - b) (by omega)).1 hM⟩)
      refine hleib.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum_eq : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          (i.choose a * j.choose b : ℝ) * (M * A)) = (2 : ℝ) ^ (i + j) * M * A := by
        have h1 : ∀ a, (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) * (M * A)) =
            (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) * (M * A) := fun a =>
          (Finset.sum_mul _ _ _).symm
        simp_rw [h1, ← Finset.sum_mul, sum_choose_prod i j]; ring
      rw [hsum_eq]
      have hpow : (2 : ℝ) ^ (i + j) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hij
      nlinarith [mul_nonneg hM hA]
  exact hmLeRaw_mono_bound (by positivity) (le_of_eq (by ring)) hgoal

/-- If `u` is `PerXRaw N` and `ContinuousOn` `univ ×ˢ symE lo hi` with `HasWeakDxy c d f (hmem.toLp u)`
and `weakL2Raw c d f ≤ ofReal B` (`0 ≤ B`), then `‖hmem.toLp u‖ ≤ B`. -/
lemma norm_toLp_le_of_hasWeakDxy_continuousOn {N lo hi : ℝ} (hN : 0 < N) (hlo : 0 < lo) (hlt : lo < hi)
    {c d : ℕ} {f u : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu_per : PerXRaw N u) (hu_cont : ContinuousOn u (univ ×ˢ symE lo hi))
    (hmem : MemLp u 2 (cylMeas N lo hi))
    (hw : HasWeakDxy N lo hi c d f (hmem.toLp u))
    (hweak : weakL2Raw N lo hi c d f ≤ ENNReal.ofReal B) :
    ‖hmem.toLp u‖ ≤ B := by
  have hmeas_eq : cylMeas N lo hi = volume.restrict (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) := by
    rw [cylMeas, Measure.prod_restrict, Measure.volume_eq_prod]
  have hnorm_sq : ‖hmem.toLp u‖ ^ 2 = ∫ q, u q ^ 2 ∂(cylMeas N lo hi) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp] with q hq
    rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  -- Bound `|u|` on `univ ×ˢ symE lo hi` by `Mu`
  have hu_bd : ∃ Mu ≥ 0, ∀ q ∈ (univ : Set ℝ) ×ˢ symE lo hi, |u q| ≤ Mu := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_symE hlo)).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) (hu_cont.mono (prod_mono (subset_univ _) subset_rfl))
    refine ⟨max M 0, le_max_right _ _, fun q hq => ?_⟩
    have hL : 0 < 2 * π * N := by positivity
    let k : ℤ := ⌊q.1 / (2 * π * N)⌋
    let x₀ : ℝ := q.1 - (k : ℝ) * (2 * π * N)
    have hx₀ : x₀ ∈ Icc (0 : ℝ) (2 * π * N) := by
      constructor
      · have := (le_div_iff₀ hL).1 (Int.floor_le (q.1 / (2 * π * N))); linarith
      · have := (div_lt_iff₀ hL).1 (Int.lt_floor_add_one (q.1 / (2 * π * N))); linarith
    have hsh := perXRaw_add_int hu_per k (x₀, q.2)
    have hpt : x₀ + (k : ℝ) * (2 * π * N) = q.1 := by dsimp only [x₀]; ring
    dsimp only at hsh
    rw [hpt] at hsh
    rw [show u q = u (q.1, q.2) from rfl, hsh]
    have := (hM (x₀, q.2) ⟨hx₀, hq.2⟩).trans (le_max_left M 0)
    rwa [Real.norm_eq_abs] at this
  obtain ⟨Mu, hMu0, hMu⟩ := hu_bd
  -- Show `∫ u² ≤ B * ‖hmem.toLp u‖ + η` for every `η > 0` by cutting off near `∂(symE)` and mollifying!
  suffices hmain : ∀ η > 0, (∫ q, u q ^ 2 ∂(cylMeas N lo hi)) ≤ B * ‖hmem.toLp u‖ + η by
    have hle : ‖hmem.toLp u‖ ^ 2 ≤ B * ‖hmem.toLp u‖ := by
      rw [hnorm_sq]; exact le_of_forall_pos_le_add hmain
    rcases eq_or_lt_of_le (norm_nonneg (hmem.toLp u)) with h0 | hpos
    · rw [← h0]; exact hB
    · nlinarith
  intro η hη
  -- Step 1: Choose `δ > 0` small enough (`4 δ < hi - lo`) so that the collar `{lo ≤ |y| ≤ lo + 2δ ∨ hi - 2δ ≤ |y| ≤ hi}`
  -- contributes at most `η / 3` to `∫ u²`!
  have hL : 0 < 2 * π * N := by positivity
  let δ : ℝ := min ((hi - lo) / 8) ((η / 3) / (8 * (2 * π * N) * (Mu ^ 2 + 1)))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have h4δ : 4 * δ ≤ (hi - lo) / 2 := by have := min_le_left ((hi - lo) / 8) ((η / 3) / (8 * (2 * π * N) * (Mu ^ 2 + 1))); linarith
  -- Continuous piecewise-linear cutoff `χ(y)` = 0 on `|y| ≤ lo + δ ∨ |y| ≥ hi - δ`, = 1 on `lo + 2δ ≤ |y| ≤ hi - 2δ`, `0 ≤ χ ≤ 1`!
  let χ : ℝ → ℝ := fun y =>
    min 1 (max 0 (min ((|y| - (lo + δ)) / δ) (((hi - δ) - |y|) / δ)))
  have hχ_cont : Continuous χ :=
    continuous_const.min (continuous_const.max
      (((continuous_abs.sub continuous_const).div_const δ).min
        ((continuous_const.sub continuous_abs).div_const δ)))
  have hχ_01 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1 := fun y => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hχ_zero : ∀ y, |y| ≤ lo + δ ∨ hi - δ ≤ |y| → χ y = 0 := fun y hy => by
    have hmin_le : min ((|y| - (lo + δ)) / δ) (((hi - δ) - |y|) / δ) ≤ 0 := hy.elim
      (fun h => (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le))
      (fun h => (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le))
    dsimp only [χ]; rw [max_eq_left hmin_le, min_eq_right zero_le_one]
  have hχ_one : ∀ y, lo + 2 * δ ≤ |y| → |y| ≤ hi - 2 * δ → χ y = 1 := fun y h1 h2 => by
    have hmin_ge : 1 ≤ min ((|y| - (lo + δ)) / δ) (((hi - δ) - |y|) / δ) :=
      le_min ((one_le_div hδ_pos).2 (by linarith)) ((one_le_div hδ_pos).2 (by linarith))
    dsimp only [χ]; rw [max_eq_right (zero_le_one.trans hmin_ge), min_eq_left hmin_ge]
  let g : ℝ × ℝ → ℝ := fun q => χ q.2 * extE lo hi u q
  have hg_per : PerXRaw N g := fun q => by
    dsimp only [g, extE]; split_ifs with hy
    · rw [hu_per q]
    · rfl
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro q₀
    by_cases hq : |q₀.2| < lo + δ / 2 ∨ hi - δ / 2 < |q₀.2|
    · have hev : g =ᶠ[nhds q₀] (fun _ => (0 : ℝ)) := by
        have hopen : IsOpen {q : ℝ × ℝ | |q.2| < lo + δ / 2 ∨ hi - δ / 2 < |q.2|} :=
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).union
            (isOpen_lt continuous_const (continuous_abs.comp continuous_snd))
        filter_upwards [hopen.mem_nhds hq] with q hqq
        dsimp only [g]
        rw [hχ_zero q.2 (hqq.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))), zero_mul]
      exact continuousAt_const.congr hev.symm
    · push Not at hq
      have hopen : IsOpen {q : ℝ × ℝ | lo < |q.2| ∧ |q.2| < hi} :=
        (isOpen_lt continuous_const (continuous_abs.comp continuous_snd)).inter
          (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      have hq_mem : q₀ ∈ {q : ℝ × ℝ | lo < |q.2| ∧ |q.2| < hi} := ⟨by linarith, by linarith⟩
      have hev : g =ᶠ[nhds q₀] fun q => χ q.2 * u q := by
        filter_upwards [hopen.mem_nhds hq_mem] with q hqq
        dsimp only [g, extE]; simp only [show q.2 ∈ symE lo hi from ⟨hqq.1.le, hqq.2.le⟩, ↓reduceIte]
      have hu_ca : ContinuousAt u q₀ := (hu_cont q₀ ⟨mem_univ _, hq_mem.1.le, hq_mem.2.le⟩).continuousAt
        (Filter.mem_of_superset (hopen.mem_nhds hq_mem) fun q hqq => ⟨mem_univ _, hqq.1.le, hqq.2.le⟩)
      exact ((hχ_cont.comp continuous_snd).continuousAt.mul hu_ca).congr hev.symm
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_symE hlo))).mono_set
      (prod_mono Ioc_subset_Icc_self subset_rfl)
  -- Collar estimate: `∫ (u² - u * g) ≤ η / 3`!
  have hcollar : (∫ q, u q ^ 2 ∂(cylMeas N lo hi)) - (∫ q, u q * g q ∂(cylMeas N lo hi)) ≤ η / 3 := by
    have hu2_int : Integrable (fun q => u q ^ 2) (cylMeas N lo hi) :=
      (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).1 hmem
    have hug_int : Integrable (fun q => u q * g q) (cylMeas N lo hi) := by
      have hg_lp : MemLp g 2 (cylMeas N lo hi) := by
        rw [hmeas_eq]
        refine (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).2 ?_
        exact ((hg_cont.pow 2).continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
      exact hmem.integrable_mul hg_lp
    rw [← integral_sub hu2_int hug_int]
    -- Bound integrand by `Mu² * indicator(collar)`
    let collar : Set ℝ := Icc (-hi) (-hi + 2 * δ) ∪ Icc (-lo - 2 * δ) (-lo) ∪ Icc lo (lo + 2 * δ) ∪ Icc (hi - 2 * δ) hi
    have hmeas_col : MeasurableSet collar :=
      ((measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc).union measurableSet_Icc
    have hcol_vol : (volume collar).toReal ≤ 8 * δ := by
      have hv : volume collar ≤ volume (Icc (-hi) (-hi + 2 * δ)) + volume (Icc (-lo - 2 * δ) (-lo)) +
          volume (Icc lo (lo + 2 * δ)) + volume (Icc (hi - 2 * δ) hi) :=
        (measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _)) _)
      have h1 : volume (Icc (-hi) (-hi + 2 * δ)) = ENNReal.ofReal (2 * δ) := by
        rw [Real.volume_Icc]; congr 1; ring
      have h2 : volume (Icc (-lo - 2 * δ) (-lo)) = ENNReal.ofReal (2 * δ) := by
        rw [Real.volume_Icc]; congr 1; ring
      have h3 : volume (Icc lo (lo + 2 * δ)) = ENNReal.ofReal (2 * δ) := by
        rw [Real.volume_Icc]; congr 1; ring
      have h4 : volume (Icc (hi - 2 * δ) hi) = ENNReal.ofReal (2 * δ) := by
        rw [Real.volume_Icc]; congr 1; ring
      rw [h1, h2, h3, h4] at hv
      have hsum : ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) =
          ENNReal.ofReal (8 * δ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
      rw [hsum] at hv
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
      rwa [ENNReal.toReal_ofReal (by positivity)] at htr
    have hbd_int : Integrable (fun q : ℝ × ℝ => Set.indicator (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) (fun _ => Mu ^ 2) q)
        (cylMeas N lo hi) := by
      have hfin : IsFiniteMeasure (cylMeas N lo hi) := by
        rw [hmeas_eq]
        exact ⟨by
          rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top (by simp) (isCompact_symE hlo).measure_lt_top⟩
      exact (integrable_const (Mu ^ 2)).indicator (measurableSet_Ioc.prod hmeas_col)
    have hle1 : (∫ q, (u q ^ 2 - u q * g q) ∂(cylMeas N lo hi)) ≤
        ∫ q, Set.indicator (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) (fun _ => Mu ^ 2) q ∂(cylMeas N lo hi) := by
      refine integral_mono_ae (hu2_int.sub hug_int) hbd_int ?_
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      dsimp only [g, extE]; simp only [hq.2, ↓reduceIte]
      have hrew : u q ^ 2 - u q * (χ q.2 * u q) = (1 - χ q.2) * u q ^ 2 := by ring
      rw [hrew]
      by_cases hmid : lo + 2 * δ ≤ |q.2| ∧ |q.2| ≤ hi - 2 * δ
      · rw [hχ_one q.2 hmid.1 hmid.2, sub_self, zero_mul]
        exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
      · have hmem_col : q.2 ∈ collar := by
          have hE : lo ≤ |q.2| ∧ |q.2| ≤ hi := hq.2
          rcases le_or_gt 0 q.2 with hy0 | hy0
          · rw [abs_of_nonneg hy0] at hE hmid
            by_cases h1 : q.2 < lo + 2 * δ
            · exact Or.inl (Or.inr ⟨hE.1, h1.le⟩)
            · push Not at h1
              have h2 : hi - 2 * δ < q.2 := by by_contra hle; push Not at hle; exact hmid ⟨h1, hle⟩
              exact Or.inr ⟨h2.le, hE.2⟩
          · rw [abs_of_neg hy0] at hE hmid
            by_cases h1 : -q.2 < lo + 2 * δ
            · exact Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith⟩))
            · push Not at h1
              have h2 : hi - 2 * δ < -q.2 := by by_contra hle; push Not at hle; exact hmid ⟨h1, hle⟩
              exact Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith⟩))
        have hq_mem : q ∈ Ioc (0 : ℝ) (2 * π * N) ×ˢ collar := ⟨hq.1, hmem_col⟩
        rw [Set.indicator_of_mem hq_mem]
        have hu2 : u q ^ 2 ≤ Mu ^ 2 := by
          rw [← sq_abs (u q)]; exact pow_le_pow_left₀ (abs_nonneg _) (hMu q ⟨mem_univ _, hq.2⟩) 2
        have h1χ : 1 - χ q.2 ≤ 1 := by linarith [(hχ_01 q.2).1]
        have h1χ0 : 0 ≤ 1 - χ q.2 := by linarith [(hχ_01 q.2).2]
        nlinarith [sq_nonneg (u q)]
    have hle2 : (∫ q, Set.indicator (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) (fun _ => Mu ^ 2) q ∂(cylMeas N lo hi)) ≤
        (2 * π * N) * (8 * δ) * Mu ^ 2 := by
      rw [integral_indicator (measurableSet_Ioc.prod hmeas_col), setIntegral_const, smul_eq_mul]
      have hm_le : (cylMeas N lo hi (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar)).toReal ≤ (2 * π * N) * (8 * δ) := by
        rw [hmeas_eq, Measure.restrict_apply (measurableSet_Ioc.prod hmeas_col)]
        have hsub : (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) ∩ (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) ⊆
            Ioc (0 : ℝ) (2 * π * N) ×ˢ collar := inter_subset_left
        have hvol_le : volume ((Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) ∩ (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi)) ≤
            volume (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) := measure_mono hsub
        have hvol_prod : volume (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) =
            ENNReal.ofReal (2 * π * N) * volume collar := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_zero]
        have hfin_col : volume collar ≠ ⊤ := by
          have hv : volume collar ≤ volume (Icc (-hi) hi) := measure_mono fun y hy => by
            rcases hy with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> constructor <;> linarith
          exact ne_top_of_le_ne_top (by simp) hv
        have hfin_prod : volume (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) ≠ ⊤ := by
          rw [hvol_prod]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_col
        calc (volume ((Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) ∩ (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi))).toReal
            ≤ (volume (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar)).toReal := ENNReal.toReal_mono hfin_prod hvol_le
          _ = (2 * π * N) * (volume collar).toReal := by
              rw [hvol_prod, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le]
          _ ≤ (2 * π * N) * (8 * δ) := mul_le_mul_of_nonneg_left hcol_vol hL.le
      have hreal : (cylMeas N lo hi).real (Ioc (0 : ℝ) (2 * π * N) ×ˢ collar) ≤ (2 * π * N) * (8 * δ) := hm_le
      exact mul_le_mul_of_nonneg_right hreal (sq_nonneg Mu)
    have hle3 : (2 * π * N) * (8 * δ) * Mu ^ 2 ≤ η / 3 := by
      have hδ_le : δ ≤ (η / 3) / (8 * (2 * π * N) * (Mu ^ 2 + 1)) := min_le_right _ _
      have h1 : 8 * (2 * π * N) * (Mu ^ 2 + 1) * δ ≤ η / 3 := by
        have hpos : 0 < 8 * (2 * π * N) * (Mu ^ 2 + 1) := by positivity
        have := (le_div_iff₀ hpos).1 hδ_le
        linarith
      nlinarith [hδ_pos, hL]
    exact hle1.trans (hle2.trans hle3)
  -- Step 2: Mollify `g` with `ε < min ε₀ (δ / 2)` so `ψ := moll2D lo hi ε g` is `IsCylTest N lo hi`!
  have hvol_cyl : 0 ≤ ((cylMeas N lo hi) univ).toReal := ENNReal.toReal_nonneg
  set Vcyl := ((cylMeas N lo hi) univ).toReal
  have hfin_cyl : IsFiniteMeasure (cylMeas N lo hi) := by
    rw [hmeas_eq]
    exact ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (by simp) (isCompact_symE hlo).measure_lt_top⟩
  let η_eps : ℝ := min ((η / 3) / (Mu * Vcyl + 1)) ((η / 3) / ((B + 1) * (2 * Mu + 1) * (Vcyl + 1)))
  have hηeps_pos : 0 < η_eps := lt_min (by positivity) (by positivity)
  obtain ⟨ε₀, hε0_pos, hε0⟩ := moll2D_tendsto_uniform hN hlo (show 0 < δ / 2 by linarith)
    hg_per hg_cont.continuousOn η_eps hηeps_pos
  let ε : ℝ := min (ε₀ / 2) (δ / 4)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_lt0 : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_ltδ : ε < δ / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let ψ : ℝ × ℝ → ℝ := moll2D lo hi ε g
  have hψ_zero : ∀ q : ℝ × ℝ, |q.2| ≤ lo + δ / 2 ∨ hi - δ / 2 ≤ |q.2| → ψ q = 0 := fun q hq => by
    dsimp only [ψ, moll2D]
    have hz : ∀ u ∈ Icc (-ε) ε, ∀ v ∈ Icc (-ε) ε, extE lo hi g (q.1 - u, q.2 - v) = 0 := fun u _ v hv => by
      dsimp only [extE, g]; split_ifs with hy
      · have hab : |v| ≤ ε := abs_le.2 hv
        have htri1 : |q.2 - v| ≤ |q.2| + |v| := by simpa [sub_eq_add_neg, abs_neg] using abs_add_le q.2 (-v)
        have htri2 : |q.2| - |v| ≤ |q.2 - v| := by linarith [abs_sub_abs_le_abs_sub q.2 v]
        rw [hχ_zero (q.2 - v) (hq.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))), zero_mul]
      · rfl
    have h1 : ∀ u ∈ Icc (-ε) ε, (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi g (q.1 - u, q.2 - v)) = 0 :=
      fun u hu => by
        have hcongr : (∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi g (q.1 - u, q.2 - v)) =
            ∫ _v in Icc (-ε) ε, (0 : ℝ) :=
          setIntegral_congr_fun measurableSet_Icc fun v hv => by rw [hz u hu v hv, mul_zero]
        rw [hcongr]; simp
    have h2 : (∫ u in Icc (-ε) ε, ∫ v in Icc (-ε) ε, bumpEps ε u * bumpEps ε v * extE lo hi g (q.1 - u, q.2 - v)) =
        ∫ _u in Icc (-ε) ε, (0 : ℝ) := setIntegral_congr_fun measurableSet_Icc h1
    rw [h2]; simp
  have hψ_test : IsCylTest N lo hi ψ :=
    ⟨(contDiff_and_dxyRaw_moll2D hN hlo hε_pos hg_per hg_int).1, perXRaw_moll2D hg_per, ⟨δ / 2, by linarith, hψ_zero⟩⟩
  have hψ_diff : ∀ q : ℝ × ℝ, |ψ q - g q| ≤ η_eps := fun q => by
    by_cases hq : |q.2| ≤ lo + δ / 2 ∨ hi - δ / 2 ≤ |q.2|
    · rw [hψ_zero q hq]
      have hg0 : g q = 0 := by
        dsimp only [g]; rw [hχ_zero q.2 (hq.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))), zero_mul]
      rw [hg0, sub_self, abs_zero]; exact hηeps_pos.le
    · rw [not_or] at hq; push Not at hq
      exact hε0 ε hε_pos hε_lt0 q hq.1.le hq.2.le
  -- Bound `|∫ u * g - ∫ u * ψ| ≤ η / 3`!
  have hψ_lp := isCylTest_memLp hlo hψ_test
  have hg_lp : MemLp g 2 (cylMeas N lo hi) := by
    rw [hmeas_eq]
    refine (memLp_two_iff_integrable_sq hg_cont.aestronglyMeasurable).2 ?_
    exact ((hg_cont.pow 2).continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hug_diff : (∫ q, u q * g q ∂(cylMeas N lo hi)) - (∫ q, u q * ψ q ∂(cylMeas N lo hi)) ≤ η / 3 := by
    have h1 : Integrable (fun q => u q * g q) (cylMeas N lo hi) := hmem.integrable_mul hg_lp
    have h2 : Integrable (fun q => u q * ψ q) (cylMeas N lo hi) := hmem.integrable_mul hψ_lp
    rw [← integral_sub h1 h2]
    have h3 : (∫ q, (u q * g q - u q * ψ q) ∂(cylMeas N lo hi)) ≤
        ∫ q, (Mu * η_eps) ∂(cylMeas N lo hi) := by
      refine integral_mono_ae (h1.sub h2) (integrable_const _) ?_
      rw [hmeas_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
      calc u q * g q - u q * ψ q ≤ |u q * g q - u q * ψ q| := le_abs_self _
        _ = |u q| * |ψ q - g q| := by rw [show u q * g q - u q * ψ q = -(u q * (ψ q - g q)) by ring, abs_neg, abs_mul]
        _ ≤ Mu * η_eps := mul_le_mul (hMu q ⟨mem_univ _, hq.2⟩) (hψ_diff q) (abs_nonneg _) hMu0
    rw [integral_const, smul_eq_mul] at h3
    have hle : Vcyl * (Mu * η_eps) ≤ η / 3 := by
      have hη1 : η_eps ≤ (η / 3) / (Mu * Vcyl + 1) := min_le_left _ _
      have h2' : η_eps * (Mu * Vcyl + 1) ≤ η / 3 := (le_div_iff₀ (by positivity)).1 hη1
      nlinarith [hηeps_pos, hMu0, hvol_cyl]
    exact h3.trans hle
  -- Bound `|∫ u * ψ| ≤ B * ‖hψ_lp.toLp ψ‖` via `hw ψ hψ_test` and `abs_integral_dxyRaw_le_of_weakL2Raw`!
  have huψ_bd : (∫ q, u q * ψ q ∂(cylMeas N lo hi)) ≤ B * ‖hψ_lp.toLp ψ‖ := by
    have heq_w : (∫ q, u q * ψ q ∂(cylMeas N lo hi)) =
        ∫ q, (hmem.toLp u : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi) := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with q hq; rw [hq]
    have h1 := hw ψ hψ_test
    have habs : |∫ q, (hmem.toLp u : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)| =
        |∫ q, f q * dxyRaw c d ψ q ∂(cylMeas N lo hi)| := by
      rw [h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h2 := abs_integral_dxyRaw_le_of_weakL2Raw hB hweak hψ_test
      ((memLp_two_iff_integrable_sq hψ_lp.aestronglyMeasurable).1 hψ_lp)
    have hsq_ψ : √(∫ q, ψ q ^ 2 ∂(cylMeas N lo hi)) = ‖hψ_lp.toLp ψ‖ := by
      have hnsq : ‖hψ_lp.toLp ψ‖ ^ 2 = ∫ q, ψ q ^ 2 ∂(cylMeas N lo hi) := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψ_lp.coeFn_toLp] with q hq
        rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rw [← hnsq, Real.sqrt_sq (norm_nonneg _)]
    rw [heq_w]
    calc (∫ q, (hmem.toLp u : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi))
        ≤ |∫ q, (hmem.toLp u : ℝ × ℝ → ℝ) q * ψ q ∂(cylMeas N lo hi)| := le_abs_self _
      _ = |∫ q, f q * dxyRaw c d ψ q ∂(cylMeas N lo hi)| := habs
      _ ≤ B * √(∫ q, ψ q ^ 2 ∂(cylMeas N lo hi)) := by simpa [mul_comm] using h2
      _ = B * ‖hψ_lp.toLp ψ‖ := by rw [hsq_ψ]
  -- Finally bound `B * ‖hψ_lp.toLp ψ‖ ≤ B * ‖hmem.toLp u‖ + η / 3`!
  have hψ_norm_le : B * ‖hψ_lp.toLp ψ‖ ≤ B * ‖hmem.toLp u‖ + η / 3 := by
    have htri : ‖hψ_lp.toLp ψ‖ ≤ ‖hg_lp.toLp g‖ + ‖hψ_lp.toLp ψ - hg_lp.toLp g‖ := by
      have := norm_add_le (hg_lp.toLp g) (hψ_lp.toLp ψ - hg_lp.toLp g)
      simpa using this
    have hg_le_u : ‖hg_lp.toLp g‖ ≤ ‖hmem.toLp u‖ := by
      have hsq : ‖hg_lp.toLp g‖ ^ 2 ≤ ‖hmem.toLp u‖ ^ 2 := by
        rw [hnorm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq_g : (∫ q, ⟪(hg_lp.toLp g : ℝ × ℝ → ℝ) q, (hg_lp.toLp g : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas N lo hi)) =
            ∫ q, g q ^ 2 ∂(cylMeas N lo hi) := by
          refine integral_congr_ae ?_
          filter_upwards [hg_lp.coeFn_toLp] with q hq
          rw [hq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [heq_g]
        refine integral_mono_ae ((memLp_two_iff_integrable_sq hg_lp.aestronglyMeasurable).1 hg_lp)
          ((memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).1 hmem) ?_
        rw [hmeas_eq]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod (measurableSet_symE hlo))] with q hq
        dsimp only [g, extE]; simp only [hq.2, ↓reduceIte]
        have hχ1 : χ q.2 ^ 2 ≤ 1 := by nlinarith [(hχ_01 q.2).1, (hχ_01 q.2).2]
        rw [mul_pow]; nlinarith [sq_nonneg (u q)]
      nlinarith [norm_nonneg (hg_lp.toLp g), norm_nonneg (hmem.toLp u)]
    have hdiff_n : ‖hψ_lp.toLp ψ - hg_lp.toLp g‖ ≤ η_eps * (Vcyl + 1) := by
      have hsq : ‖hψ_lp.toLp ψ - hg_lp.toLp g‖ ^ 2 ≤ (η_eps * (Vcyl + 1)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq_d : (∫ q, ⟪((hψ_lp.toLp ψ - hg_lp.toLp g : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q,
              ((hψ_lp.toLp ψ - hg_lp.toLp g : Lp ℝ 2 (cylMeas N lo hi)) : ℝ × ℝ → ℝ) q⟫ ∂(cylMeas N lo hi)) =
            ∫ q, (ψ q - g q) ^ 2 ∂(cylMeas N lo hi) := by
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (hψ_lp.toLp ψ) (hg_lp.toLp g), hψ_lp.coeFn_toLp, hg_lp.coeFn_toLp] with q hs h1 h2
          rw [hs, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        rw [heq_d]
        have hle1 : (∫ q, (ψ q - g q) ^ 2 ∂(cylMeas N lo hi)) ≤ ∫ _q, η_eps ^ 2 ∂(cylMeas N lo hi) := by
          refine integral_mono ((memLp_two_iff_integrable_sq (hψ_lp.sub hg_lp).aestronglyMeasurable).1 (hψ_lp.sub hg_lp))
            (integrable_const _) fun q => by
              rw [← sq_abs (ψ q - g q)]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_diff q) 2
        rw [integral_const, smul_eq_mul] at hle1
        refine hle1.trans ?_
        have hV : Vcyl ≤ (Vcyl + 1) ^ 2 := by nlinarith [hvol_cyl]
        have hV2 : Vcyl * η_eps ^ 2 ≤ (Vcyl + 1) ^ 2 * η_eps ^ 2 := mul_le_mul_of_nonneg_right hV (sq_nonneg _)
        have hsq_eq : (η_eps * (Vcyl + 1)) ^ 2 = (Vcyl + 1) ^ 2 * η_eps ^ 2 := by ring
        change Vcyl * η_eps ^ 2 ≤ (η_eps * (Vcyl + 1)) ^ 2
        linarith
      nlinarith [norm_nonneg (hψ_lp.toLp ψ - hg_lp.toLp g), mul_nonneg hηeps_pos.le (show 0 ≤ Vcyl + 1 by linarith)]
    have hη2 : B * (η_eps * (Vcyl + 1)) ≤ η / 3 := by
      have h2 : η_eps ≤ (η / 3) / ((B + 1) * (2 * Mu + 1) * (Vcyl + 1)) := min_le_right _ _
      have h3 : η_eps * ((B + 1) * (2 * Mu + 1) * (Vcyl + 1)) ≤ η / 3 :=
        (le_div_iff₀ (show 0 < (B + 1) * (2 * Mu + 1) * (Vcyl + 1) by positivity)).1 h2
      have h4 : B ≤ (B + 1) * (2 * Mu + 1) := by nlinarith [hMu0, hB]
      have h5 : B * (η_eps * (Vcyl + 1)) ≤ ((B + 1) * (2 * Mu + 1)) * (η_eps * (Vcyl + 1)) :=
        mul_le_mul_of_nonneg_right h4 (mul_nonneg hηeps_pos.le (by linarith [hvol_cyl]))
      linarith
    nlinarith [hB]
  linarith

/-- **`H^m × H^m → H^m` Banach algebra bound** (`m ≥ 3`, period-uniform constant `C(lo, hi, m)`
independent of `N ≥ 1`). -/
theorem hmLeRaw_mul_hm {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) {m : ℕ} (hm : 3 ≤ m) :
    ∃ C > 0, ∀ (N : ℕ), 1 ≤ N → ∀ (g f : ℝ × ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      PerXRaw (N : ℝ) g → ContinuousOn g (univ ×ˢ symE lo hi) → HmLeRaw (N : ℝ) lo hi m g A →
      PerXRaw (N : ℝ) f → ContinuousOn f (univ ×ˢ symE lo hi) → HmLeRaw (N : ℝ) lo hi m f B →
      HmLeRaw (N : ℝ) lo hi m (fun q => g q * f q) (C * A * B) := by
  obtain ⟨C_sob, hCsob_pos, hsob⟩ := cyl_sobolev_Ck_embedding hlo hlt (m - 2)
  refine ⟨((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m * C_sob, by positivity,
    fun N hN g f A B hA hB hg_per hg_cont hg_hm hf_per hf_cont hf_hm => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hN
  have hsob_g := hsob N g A hN hA hg_per hg_cont (by simpa [show m - 2 + 2 = m by omega] using hg_hm)
  have hsob_f := hsob N f B hN hB hf_per hf_cont (by simpa [show m - 2 + 2 = m by omega] using hf_hm)
  have hg_int : IntegrableOn g (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hg_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hf_int : IntegrableOn f (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume :=
    ((hf_cont.mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hgf_int : Integrable (fun q => g q * f q) (cylMeas (N : ℝ) lo hi) := by
    rw [cylMeas, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (((hg_cont.mul hf_cont).mono (prod_mono (subset_univ _) subset_rfl)).integrableOn_compact
      (isCompact_Icc.prod (isCompact_symE hlo))).mono_set (prod_mono Ioc_subset_Icc_self subset_rfl)
  have hgoal : HmLeRaw (N : ℝ) lo hi m (fun q => g q * f q)
      (((m + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ m * C_sob * A * B)) :=
    hmLeRaw_of_forall_weakL2Raw (B := (2 : ℝ) ^ m * C_sob * A * B) (by positivity) hgf_int fun i j hij => by
      have htable : ∀ (u : ℝ × ℝ → ℝ) (U : ℝ), 0 ≤ U → PerXRaw (N : ℝ) u →
          IntegrableOn u (Ioc (0 : ℝ) (2 * π * N) ×ˢ symE lo hi) volume →
          HmLeRaw (N : ℝ) lo hi m u U →
          ContDiffOn ℝ (m - 2 : ℕ) u (univ ×ˢ symE lo hi) →
          ∃ w : ℕ → ℕ → Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
            (∀ a b, a + b ≤ m → ‖w a b‖ ≤ U ∧ HasWeakDxy (N : ℝ) lo hi a b u (w a b)) ∧
            (∀ a b, a + b ≤ m - 2 → ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (w a b : ℝ × ℝ → ℝ) q = dxyWithinRaw lo hi a b u q) := by
        intro u U hU hu_per hu_int hu_hm hu_cd
        have hex : ∀ a b : ℕ, ∃ w : Lp ℝ 2 (cylMeas (N : ℝ) lo hi),
            (a + b ≤ m → ‖w‖ ≤ U ∧ HasWeakDxy (N : ℝ) lo hi a b u w) ∧
            (a + b ≤ m - 2 → ∀ᵐ q ∂(cylMeas (N : ℝ) lo hi), (w : ℝ × ℝ → ℝ) q = dxyWithinRaw lo hi a b u q) := fun a b => by
          by_cases hlow : a + b ≤ m - 2
          · have hcd_ab : ContDiffOn ℝ (a + b : ℕ) u (univ ×ˢ symE lo hi) :=
              hu_cd.of_le (by exact_mod_cast hlow)
            obtain ⟨hmem, hw⟩ := hasWeakDxy_of_contDiffOn hNpos hlo hlt hu_per a b hcd_ab
            have hwn := norm_toLp_le_of_hasWeakDxy_continuousOn hNpos hlo hlt hU
              (dxyWithinRaw_perX hu_per) (continuousOn_dxyWithinRaw hlo hlt hcd_ab) hmem hw
              (weakL2Raw_le_of_hmLeRaw hU (by omega) hu_hm)
            exact ⟨hmem.toLp _, ⟨fun _ => ⟨hwn, hw⟩, fun _ => hmem.coeFn_toLp⟩⟩
          · by_cases hhi : a + b ≤ m
            · obtain ⟨w, hwn, hw⟩ := exists_hasWeakDxy_of_weakL2Raw hlo hU hu_int (weakL2Raw_le_of_hmLeRaw hU hhi hu_hm)
              exact ⟨w, ⟨fun _ => ⟨hwn, hw⟩, fun h => (hlow h).elim⟩⟩
            · exact ⟨0, ⟨fun h => (hhi h).elim, fun h => (hlow h).elim⟩⟩
        choose w hw1 hw2 using hex
        exact ⟨w, hw1, hw2⟩
      obtain ⟨wg, hwg1, hwg2⟩ := htable g A hA hg_per hg_int hg_hm hsob_g.1
      obtain ⟨wf, hwf1, hwf2⟩ := htable f B hB hf_per hf_int hf_hm hsob_f.1
      have hleib := weakL2Raw_mul_leibniz (i := i) (j := j) hN1 hlo hg_per hg_cont hf_int wg wf
        (fun a ha b hb => (hwg1 a b (by omega)).2)
        (fun a ha b hb => (hwf1 a b (by omega)).2)
        (fun _ _ => C_sob * A * B) (fun _ _ _ _ => by positivity)
        (fun a ha b hb => by
          by_cases hlow : a + b ≤ m - 2
          · left
            refine ⟨dxyWithinRaw lo hi a b g, dxyWithinRaw_perX hg_per,
              continuousOn_dxyWithinRaw hlo hlt (hsob_g.1.of_le (by exact_mod_cast hlow)),
              hwg2 a b hlow, C_sob * A, by positivity,
              fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi a b g q).trans (hsob_g.2 (a + b) hlow q hq), ?_⟩
            exact mul_le_mul_of_nonneg_left (hwf1 (i - a) (j - b) (by omega)).1 (by positivity)
          · right
            have hlow_f : (i - a) + (j - b) ≤ m - 2 := by omega
            refine ⟨dxyWithinRaw lo hi (i - a) (j - b) f, dxyWithinRaw_perX hf_per,
              continuousOn_dxyWithinRaw hlo hlt (hsob_f.1.of_le (by exact_mod_cast hlow_f)),
              hwf2 (i - a) (j - b) hlow_f, C_sob * B, by positivity,
              fun q hq => (abs_dxyWithinRaw_le_norm_iteratedFDerivWithin lo hi (i - a) (j - b) f q).trans
                (hsob_f.2 ((i - a) + (j - b)) hlow_f q hq), ?_⟩
            have h1 : ‖wg a b‖ * (C_sob * B) ≤ A * (C_sob * B) :=
              mul_le_mul_of_nonneg_right (hwg1 a b (by omega)).1 (by positivity)
            linarith)
      refine hleib.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum_eq : (∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          (i.choose a * j.choose b : ℝ) * (C_sob * A * B)) = (2 : ℝ) ^ (i + j) * C_sob * A * B := by
        have h1 : ∀ a, (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ) * (C_sob * A * B)) =
            (∑ b ∈ Finset.range (j + 1), (i.choose a * j.choose b : ℝ)) * (C_sob * A * B) := fun a =>
          (Finset.sum_mul _ _ _).symm
        simp_rw [h1, ← Finset.sum_mul, sum_choose_prod i j]; ring
      rw [hsum_eq]
      have hpow : (2 : ℝ) ^ (i + j) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hij
      nlinarith [show 0 ≤ C_sob * A * B by positivity]
  exact hmLeRaw_mono_bound (by positivity) (le_of_eq (by ring)) hgoal

end SQG.Cyl
