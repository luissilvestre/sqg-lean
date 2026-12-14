import Sqg.Strip.Slow.JetDiff
import Sqg.Skeleton.Bump

/-!
# Multilinear Slow-Potential Operators on `WienerLine` and `WienerPer`

Constructs and bounds the cut-off SQG self-induced nonlinear potential operators `(e:slowpot)` /
`(e:slowpotbound)` (`sqg.tex` §12, l.2270–2369) directly on the weighted vertical-jet Wiener
spaces `WienerLine ρ (JetC i lo hi)` and `WienerPer N ρ (JetC i lo hi)`.
-/

open MeasureTheory Filter Topology Real
open Complex (I)
open scoped ContDiff ENNReal Classical

noncomputable section

namespace SQG.Slow

private lemma cont_uncurry2 {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {F : β → γ → δ} {g₁ : α → β} {g₂ : α → γ}
    (hF : Continuous (fun p : β × γ => F p.1 p.2)) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    Continuous (fun x => F (g₁ x) (g₂ x)) :=
  hF.comp (hg₁.prodMk hg₂)

private lemma cont_uncurry3 {α β₁ β₂ β₃ δ : Type*} [TopologicalSpace α] [TopologicalSpace β₁]
    [TopologicalSpace β₂] [TopologicalSpace β₃] [TopologicalSpace δ]
    {F : β₁ → β₂ → β₃ → δ} {g₁ : α → β₁} {g₂ : α → β₂} {g₃ : α → β₃}
    (hF : Continuous (fun p : β₁ × β₂ × β₃ => F p.1 p.2.1 p.2.2))
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hg₃ : Continuous g₃) :
    Continuous (fun x => F (g₁ x) (g₂ x) (g₃ x)) :=
  hF.comp (hg₁.prodMk (hg₂.prodMk hg₃))

private lemma aesm_uncurry2 {α β γ δ : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {μ : Measure α}
    {F : β → γ → δ} {g₁ : α → β} {g₂ : α → γ}
    (hF : Continuous (fun p : β × γ => F p.1 p.2))
    (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ) :
    AEStronglyMeasurable (fun x => F (g₁ x) (g₂ x)) μ :=
  hF.comp_aestronglyMeasurable (hg₁.prodMk hg₂)

private lemma integral_comp_neg_vol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : (∫ ξ : ℝ, f (-ξ)) = ∫ ξ : ℝ, f ξ :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding f

/-! ### 0. Elementary geometric series helpers -/

section SeriesHelpers

lemma tsum_two_mul_add_two_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    Summable (fun n : ℕ => (2 * (n : ℝ) + 2) * r ^ n) ∧
    (∑' n : ℕ, (2 * (n : ℝ) + 2) * r ^ n) ≤ 16 := by
  have hgeom : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hlin : ∀ n : ℕ, (2 * (n : ℝ) + 2) * (1 / 2 : ℝ) ^ n ≤ 4 * (3 / 4 : ℝ) ^ n := by
    intro n
    have haux : ((n : ℝ) + 1) * (2 / 3 : ℝ) ^ n ≤ 2 := by
      clear hr0 hr r hgeom
      induction n with
      | zero => norm_num
      | succ k ih =>
        rcases eq_or_ne k 0 with rfl | hk0
        · norm_num
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
          have hstep : (((k + 1 : ℕ) : ℝ) + 1) * (2 / 3 : ℝ) ^ (k + 1) ≤
              ((k : ℝ) + 1) * (2 / 3 : ℝ) ^ k := by
            rw [pow_succ, Nat.cast_succ]
            have hpos : 0 ≤ (2 / 3 : ℝ) ^ k := by positivity
            nlinarith
          exact hstep.trans ih
    calc (2 * (n : ℝ) + 2) * (1 / 2 : ℝ) ^ n
        = 2 * (((n : ℝ) + 1) * (2 / 3 : ℝ) ^ n) * (3 / 4 : ℝ) ^ n := by
          rw [mul_assoc, mul_assoc, ← mul_pow]; norm_num; ring
      _ ≤ 2 * 2 * (3 / 4 : ℝ) ^ n := by gcongr
      _ = 4 * (3 / 4 : ℝ) ^ n := by ring
  have hdom : ∀ n : ℕ, (2 * (n : ℝ) + 2) * r ^ n ≤ 4 * (3 / 4 : ℝ) ^ n := fun n =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr n) (by positivity)).trans (hlin n)
  have hsum : Summable (fun n : ℕ => (2 * (n : ℝ) + 2) * r ^ n) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdom (hgeom.mul_left 4)
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, (2 * (n : ℝ) + 2) * r ^ n
      ≤ ∑' n : ℕ, 4 * (3 / 4 : ℝ) ^ n := hsum.tsum_le_tsum hdom (hgeom.mul_left 4)
    _ = 4 * ∑' n : ℕ, (3 / 4 : ℝ) ^ n := tsum_mul_left
    _ = 4 * (1 - 3 / 4 : ℝ)⁻¹ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 16 := by norm_num

lemma tsum_nat_mul_two_mul_add_two_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) :
    Summable (fun n : ℕ => (n : ℝ) * (2 * (n : ℝ) + 2) * r ^ (n - 1)) ∧
    (∑' n : ℕ, (n : ℝ) * (2 * (n : ℝ) + 2) * r ^ (n - 1)) ≤ 192 := by
  have hgeom : Summable (fun n : ℕ => (3 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hquad : ∀ n : ℕ, (n : ℝ) * (2 * (n : ℝ) + 2) * (1 / 2 : ℝ) ^ (n - 1) ≤
      48 * (3 / 4 : ℝ) ^ n := by
    intro n
    cases n with
    | zero => norm_num
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have haux : ((k + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ k ≤ 8 := by
        clear hr0 hr r hgeom
        induction k with
        | zero => norm_num
        | succ m ih =>
          rcases m with _ | _ | _ | _ | m
          · norm_num
          · norm_num
          · norm_num
          · norm_num
          · have hm4 : (4 : ℝ) ≤ (m + 4 : ℕ) := by exact_mod_cast Nat.le_add_left 4 m
            have hstep : ((m + 4 + 1 + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ (m + 4 + 1) ≤
                ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ (m + 4) := by
              rw [pow_succ]
              have hpos : 0 ≤ (2 / 3 : ℝ) ^ (m + 4) := by positivity
              have hsq : ((m + 4 + 1 + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ≤
                  ((m + 4 + 1 : ℕ) : ℝ) ^ 2 := by
                push_cast at hm4 ⊢
                nlinarith
              calc ((m + 4 + 1 + 1 : ℕ) : ℝ) ^ 2 * ((2 / 3 : ℝ) ^ (m + 4) * (2 / 3 : ℝ))
                  = (((m + 4 + 1 + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ)) * (2 / 3 : ℝ) ^ (m + 4) := by ring
                _ ≤ ((m + 4 + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ (m + 4) :=
                    mul_le_mul_of_nonneg_right hsq hpos
            exact hstep.trans ih
      have hle_sq : ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 2) ≤
          4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      calc ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ k
          ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k := by gcongr
        _ = 4 * (((k + 1 : ℕ) : ℝ) ^ 2 * (2 / 3 : ℝ) ^ k) * (3 / 4 : ℝ) ^ k := by
            have h12 : (1 / 2 : ℝ) ^ k = (2 / 3 : ℝ) ^ k * (3 / 4 : ℝ) ^ k := by
              rw [← mul_pow]; norm_num
            rw [h12]; ring
        _ ≤ 4 * 8 * (3 / 4 : ℝ) ^ k := by gcongr
        _ ≤ 48 * (3 / 4 : ℝ) ^ (k + 1) := by
            rw [pow_succ]
            have hnn : 0 ≤ (3 / 4 : ℝ) ^ k := by positivity
            linarith
  have hdom : ∀ n : ℕ, (n : ℝ) * (2 * (n : ℝ) + 2) * r ^ (n - 1) ≤ 48 * (3 / 4 : ℝ) ^ n := fun n =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr (n - 1)) (by positivity)).trans (hquad n)
  have hsum : Summable (fun n : ℕ => (n : ℝ) * (2 * (n : ℝ) + 2) * r ^ (n - 1)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hdom (hgeom.mul_left 48)
  refine ⟨hsum, ?_⟩
  calc ∑' n : ℕ, (n : ℝ) * (2 * (n : ℝ) + 2) * r ^ (n - 1)
      ≤ ∑' n : ℕ, 48 * (3 / 4 : ℝ) ^ n := hsum.tsum_le_tsum hdom (hgeom.mul_left 48)
    _ = 48 * ∑' n : ℕ, (3 / 4 : ℝ) ^ n := tsum_mul_left
    _ = 48 * (1 - 3 / 4 : ℝ)⁻¹ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 192 := by norm_num

end SeriesHelpers

/-! ### 1. `ℝ`-linear symmetry involutions on `WienerLine` and `WienerPer` -/

section SymmetryInvolutions

variable {i : ℕ} {lo hi ρ : ℝ} {N : ℕ}

/-- `JetC.conjJet` as an `ℝ`-continuous linear map. -/
def conjJetRLM : JetC i lo hi →L[ℝ] JetC i lo hi :=
  LinearMap.mkContinuous
    ({ toFun := JetC.conjJet
       map_add' := JetC.conjJet_add
       map_smul' := fun c f => by
         change JetC.conjJet ((c : ℂ) • f) = (c : ℂ) • JetC.conjJet f
         rw [JetC.conjJet_smul, Complex.conj_ofReal] } : JetC i lo hi →ₗ[ℝ] JetC i lo hi)
    1 (fun f => by change ‖JetC.conjJet f‖ ≤ 1 * ‖f‖; rw [one_mul, JetC.conjJet_norm])

/-- `JetC.negJet` as an `ℝ`-continuous linear map. -/
def negJetRLM : JetC i lo hi →L[ℝ] JetC i lo hi :=
  (JetC.negJetCLM (i := i) (lo := lo) (hi := hi)).restrictScalars ℝ

private lemma neg_ae_vol {P : ℝ → Prop} (h : ∀ᵐ ξ ∂volume, P ξ) :
    ∀ᵐ ξ ∂volume, P (-ξ) :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae h

private def shearEquivPK : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun := fun p => (p.1 - p.2, p.2)
  invFun := fun q => (q.1 + q.2, q.2)
  left_inv := fun p => by simp
  right_inv := fun q => by simp
  measurable_toFun := (continuous_fst.sub continuous_snd).measurable.prodMk continuous_snd.measurable
  measurable_invFun := (continuous_fst.add continuous_snd).measurable.prodMk continuous_snd.measurable

private lemma measurePreserving_shearPK :
    MeasurePreserving shearEquivPK (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) := by
  refine ⟨shearEquivPK.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply shearEquivPK.measurable hs, Measure.volume_eq_prod,
    Measure.prod_apply_symm (shearEquivPK.measurable hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun y => ?_
  have hpre : (fun x : ℝ => (x, y)) ⁻¹' (shearEquivPK ⁻¹' s) =
      (fun x : ℝ => x - y) ⁻¹' ((fun u : ℝ => (u, y)) ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_sub_right (volume : Measure ℝ) y).measure_preimage
    (measurable_prodMk_right hs).nullMeasurableSet

/-- `f ↦ (ξ ↦ conjJet (f (-ξ)))` on `WienerLine ρ (JetC i lo hi)`. -/
def conjFlipLineFun (f : WienerLine ρ (JetC i lo hi)) : WienerLine ρ (JetC i lo hi) :=
  let h := wienerLine_integrable_weight f
  have hmp : MeasurePreserving (fun ξ : ℝ => -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ => JetC.conjJet (f (-ξ))) volume :=
    conjJetRLM.continuous.comp_aestronglyMeasurable (h.1.comp_measurePreserving hmp)
  have hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖JetC.conjJet (f (-ξ))‖) volume := by
    have hcomp := hmp.integrable_comp_of_integrable h.2
    refine hcomp.congr (ae_of_all _ fun ξ => ?_)
    dsimp only [Function.comp_apply]
    rw [abs_neg, JetC.conjJet_norm]
  wienerLineOf (fun ξ : ℝ => JetC.conjJet (f (-ξ))) hmeas hint

lemma conjFlipLineFun_ae_eq (f : WienerLine ρ (JetC i lo hi)) :
    ∀ᵐ ξ ∂volume, (conjFlipLineFun f : ℝ → JetC i lo hi) ξ = JetC.conjJet (f (-ξ)) := by
  unfold conjFlipLineFun
  exact wienerLineOf_coeFn_ae _ _

lemma conjFlipLineFun_norm (f : WienerLine ρ (JetC i lo hi)) :
    ‖conjFlipLineFun f‖ = ‖f‖ := by
  rw [wienerLine_norm_eq, wienerLine_norm_eq]
  have h1 : (∫ ξ : ℝ, exp (ρ * |ξ|) * ‖(conjFlipLineFun f : ℝ → JetC i lo hi) ξ‖) =
      ∫ ξ : ℝ, exp (ρ * |-ξ|) * ‖f (-ξ)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [conjFlipLineFun_ae_eq f] with ξ hξ
    rw [hξ, JetC.conjJet_norm, abs_neg]
  rw [h1]
  exact integral_comp_neg_vol (fun ξ : ℝ => exp (ρ * |ξ|) * ‖f ξ‖)

/-- Continuous `ℝ`-linear involution `f ↦ (ξ ↦ conjJet (f (-ξ)))` on `WienerLine`. -/
def conjFlipLine : WienerLine ρ (JetC i lo hi) →L[ℝ] WienerLine ρ (JetC i lo hi) :=
  LinearMap.mkContinuous
    ({ toFun := conjFlipLineFun
       map_add' := fun f g => by
         apply Lp.ext
         refine (ae_lineWeight_iff _).2 ?_
         have hadd := neg_ae_vol ((ae_lineWeight_iff _).1 (Lp.coeFn_add f g))
         filter_upwards [conjFlipLineFun_ae_eq (f + g), conjFlipLineFun_ae_eq f,
           conjFlipLineFun_ae_eq g, hadd,
           (ae_lineWeight_iff _).1 (Lp.coeFn_add (conjFlipLineFun f) (conjFlipLineFun g))]
           with ξ hfg hf hg h1 h2
         rw [hfg, h2, Pi.add_apply, hf, hg, h1, Pi.add_apply, JetC.conjJet_add]
       map_smul' := fun c f => by
         apply Lp.ext
         refine (ae_lineWeight_iff _).2 ?_
         have hsmul := neg_ae_vol ((ae_lineWeight_iff _).1 (Lp.coeFn_smul c f))
         filter_upwards [conjFlipLineFun_ae_eq (c • f), conjFlipLineFun_ae_eq f, hsmul,
           (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (conjFlipLineFun f))]
           with ξ hcf hf h1 h2
         dsimp only [RingHom.id_apply]
         rw [hcf, h2, Pi.smul_apply, hf, h1, Pi.smul_apply]
         exact conjJetRLM.map_smul c (f (-ξ)) } :
      WienerLine ρ (JetC i lo hi) →ₗ[ℝ] WienerLine ρ (JetC i lo hi))
    1 (fun f => by change ‖conjFlipLineFun f‖ ≤ 1 * ‖f‖; rw [one_mul, conjFlipLineFun_norm])

lemma conjFlipLine_ae_eq (f : WienerLine ρ (JetC i lo hi)) :
    ∀ᵐ ξ ∂volume, (conjFlipLine f : ℝ → JetC i lo hi) ξ = JetC.conjJet (f (-ξ)) :=
  conjFlipLineFun_ae_eq f

lemma isRealLine_iff_conjFlipLine (f : WienerLine ρ (JetC i lo hi)) :
    IsRealLine f ↔ conjFlipLine f = f := by
  constructor
  · intro hf
    apply Lp.ext
    refine (ae_lineWeight_iff _).2 ?_
    filter_upwards [conjFlipLine_ae_eq f, hf] with ξ h1 h2
    rw [h1, h2, JetC.conjJet_conjJet]
  · intro h
    have hae : ∀ᵐ ξ ∂volume, (conjFlipLine f : ℝ → JetC i lo hi) ξ = f ξ := by
      rw [h]; exact Eventually.of_forall fun _ => rfl
    filter_upwards [conjFlipLine_ae_eq f, hae] with ξ h1 h2
    have h3 : JetC.conjJet (f (-ξ)) = f ξ := h1.symm.trans h2
    calc f (-ξ) = JetC.conjJet (JetC.conjJet (f (-ξ))) := (JetC.conjJet_conjJet _).symm
      _ = JetC.conjJet (f ξ) := congrArg JetC.conjJet h3

/-- `f ↦ (ξ ↦ negJet (f (-ξ)))` on `WienerLine ρ (JetC i lo hi)`. -/
def negFlipLineFun (f : WienerLine ρ (JetC i lo hi)) : WienerLine ρ (JetC i lo hi) :=
  let h := wienerLine_integrable_weight f
  have hmp : MeasurePreserving (fun ξ : ℝ => -ξ) volume volume :=
    Measure.measurePreserving_neg volume
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ => JetC.negJet (f (-ξ))) volume :=
    negJetRLM.continuous.comp_aestronglyMeasurable (h.1.comp_measurePreserving hmp)
  have hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖JetC.negJet (f (-ξ))‖) volume := by
    have hcomp := hmp.integrable_comp_of_integrable h.2
    refine hcomp.congr (ae_of_all _ fun ξ => ?_)
    dsimp only [Function.comp_apply]
    rw [abs_neg, JetC.negJet_norm]
  wienerLineOf (fun ξ : ℝ => JetC.negJet (f (-ξ))) hmeas hint

lemma negFlipLineFun_ae_eq (f : WienerLine ρ (JetC i lo hi)) :
    ∀ᵐ ξ ∂volume, (negFlipLineFun f : ℝ → JetC i lo hi) ξ = JetC.negJet (f (-ξ)) := by
  unfold negFlipLineFun
  exact wienerLineOf_coeFn_ae _ _

lemma negFlipLineFun_norm (f : WienerLine ρ (JetC i lo hi)) :
    ‖negFlipLineFun f‖ = ‖f‖ := by
  rw [wienerLine_norm_eq, wienerLine_norm_eq]
  have h1 : (∫ ξ : ℝ, exp (ρ * |ξ|) * ‖(negFlipLineFun f : ℝ → JetC i lo hi) ξ‖) =
      ∫ ξ : ℝ, exp (ρ * |-ξ|) * ‖f (-ξ)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [negFlipLineFun_ae_eq f] with ξ hξ
    rw [hξ, JetC.negJet_norm, abs_neg]
  rw [h1]
  exact integral_comp_neg_vol (fun ξ : ℝ => exp (ρ * |ξ|) * ‖f ξ‖)

/-- Continuous `ℝ`-linear involution `f ↦ (ξ ↦ negJet (f (-ξ)))` on `WienerLine`. -/
def negFlipLine : WienerLine ρ (JetC i lo hi) →L[ℝ] WienerLine ρ (JetC i lo hi) :=
  LinearMap.mkContinuous
    ({ toFun := negFlipLineFun
       map_add' := fun f g => by
         apply Lp.ext
         refine (ae_lineWeight_iff _).2 ?_
         have hadd := neg_ae_vol ((ae_lineWeight_iff _).1 (Lp.coeFn_add f g))
         filter_upwards [negFlipLineFun_ae_eq (f + g), negFlipLineFun_ae_eq f,
           negFlipLineFun_ae_eq g, hadd,
           (ae_lineWeight_iff _).1 (Lp.coeFn_add (negFlipLineFun f) (negFlipLineFun g))]
           with ξ hfg hf hg h1 h2
         rw [hfg, h2, Pi.add_apply, hf, hg, h1, Pi.add_apply, JetC.negJet_add]
       map_smul' := fun c f => by
         apply Lp.ext
         refine (ae_lineWeight_iff _).2 ?_
         have hsmul := neg_ae_vol ((ae_lineWeight_iff _).1 (Lp.coeFn_smul c f))
         filter_upwards [negFlipLineFun_ae_eq (c • f), negFlipLineFun_ae_eq f, hsmul,
           (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (negFlipLineFun f))]
           with ξ hcf hf h1 h2
         dsimp only [RingHom.id_apply]
         rw [hcf, h2, Pi.smul_apply, hf, h1, Pi.smul_apply]
         exact negJetRLM.map_smul c (f (-ξ)) } :
      WienerLine ρ (JetC i lo hi) →ₗ[ℝ] WienerLine ρ (JetC i lo hi))
    1 (fun f => by change ‖negFlipLineFun f‖ ≤ 1 * ‖f‖; rw [one_mul, negFlipLineFun_norm])

lemma negFlipLine_ae_eq (f : WienerLine ρ (JetC i lo hi)) :
    ∀ᵐ ξ ∂volume, (negFlipLine f : ℝ → JetC i lo hi) ξ = JetC.negJet (f (-ξ)) :=
  negFlipLineFun_ae_eq f

lemma isOddLine_iff_negFlipLine (f : WienerLine ρ (JetC i lo hi)) :
    IsOddLine f ↔ negFlipLine f = -f := by
  constructor
  · intro hf
    apply Lp.ext
    refine (ae_lineWeight_iff _).2 ?_
    filter_upwards [negFlipLine_ae_eq f, hf, (ae_lineWeight_iff _).1 (Lp.coeFn_neg f)]
      with ξ h1 h2 hneg
    rw [h1, h2, hneg, Pi.neg_apply, JetC.negJet_neg, JetC.negJet_negJet]
  · intro h
    have hae : ∀ᵐ ξ ∂volume, (negFlipLine f : ℝ → JetC i lo hi) ξ = -(f ξ) := by
      rw [h]
      filter_upwards [(ae_lineWeight_iff _).1 (Lp.coeFn_neg f)] with ξ hneg
      rw [hneg, Pi.neg_apply]
    filter_upwards [negFlipLine_ae_eq f, hae] with ξ h1 h2
    have h3 : JetC.negJet (f (-ξ)) = -(f ξ) := h1.symm.trans h2
    calc f (-ξ) = JetC.negJet (JetC.negJet (f (-ξ))) := (JetC.negJet_negJet _).symm
      _ = JetC.negJet (-(f ξ)) := congrArg JetC.negJet h3
      _ = -(JetC.negJet (f ξ)) := JetC.negJet_neg _

lemma isEvenLine_iff_negFlipLine (f : WienerLine ρ (JetC i lo hi)) :
    IsEvenLine f ↔ negFlipLine f = f := by
  constructor
  · intro hf
    apply Lp.ext
    refine (ae_lineWeight_iff _).2 ?_
    filter_upwards [negFlipLine_ae_eq f, hf] with ξ h1 h2
    rw [h1, h2, JetC.negJet_negJet]
  · intro h
    have hae : ∀ᵐ ξ ∂volume, (negFlipLine f : ℝ → JetC i lo hi) ξ = f ξ := by
      rw [h]; exact Eventually.of_forall fun _ => rfl
    filter_upwards [negFlipLine_ae_eq f, hae] with ξ h1 h2
    have h3 : JetC.negJet (f (-ξ)) = f ξ := h1.symm.trans h2
    calc f (-ξ) = JetC.negJet (JetC.negJet (f (-ξ))) := (JetC.negJet_negJet _).symm
      _ = JetC.negJet (f ξ) := congrArg JetC.negJet h3

/-- Generic fiberwise integrability for `wienerLineConv` abstracted over `A` to avoid `JetC` unfolding. -/
private lemma wienerLineConv_fiber_int_gen {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedSpace ℂ A] [IsScalarTower ℝ ℂ A] [CompleteSpace A]
    (mul : A →L[ℂ] A →L[ℂ] A) (hmul : ∀ a b, ‖mul a b‖ ≤ ‖a‖ * ‖b‖)
    (hρ : 0 ≤ ρ) (f g : WienerLine ρ A) :
    ∀ᵐ ξ ∂volume, Integrable (fun η : ℝ => mul (f (ξ - η)) (g η)) volume := by
  obtain ⟨hf_m, hf_i⟩ := wienerLine_integrable_weight f
  obtain ⟨hg_m, hg_i⟩ := wienerLine_integrable_weight g
  have hf0 : Integrable (fun ξ : ℝ => ‖f ξ‖) volume :=
    hf_i.mono' hf_m.norm (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
  have hg0 : Integrable (fun ξ : ℝ => ‖g ξ‖) volume :=
    hg_i.mono' hg_m.norm (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
  have hprod_norm : Integrable (fun q : ℝ × ℝ => ‖f q.1‖ * ‖g q.2‖) volume := by
    rw [Measure.volume_eq_prod]; exact hf0.mul_prod hg0
  have hshear_norm : Integrable (fun p : ℝ × ℝ => ‖f (p.1 - p.2)‖ * ‖g p.2‖) volume :=
    measurePreserving_shearPK.integrable_comp_of_integrable hprod_norm
  have hmeas_prod : AEStronglyMeasurable (fun q : ℝ × ℝ => mul (f q.1) (g q.2)) volume := by
    have hf_p : AEStronglyMeasurable (fun q : ℝ × ℝ => f q.1) (volume.prod volume) :=
      hf_m.comp_fst
    have hg_p : AEStronglyMeasurable (fun q : ℝ × ℝ => g q.2) (volume.prod volume) :=
      hg_m.comp_snd
    rw [Measure.volume_eq_prod]
    exact mul.isBoundedBilinearMap.continuous.comp_aestronglyMeasurable (hf_p.prodMk hg_p)
  have hmeas_shear : AEStronglyMeasurable (fun p : ℝ × ℝ => mul (f (p.1 - p.2)) (g p.2)) volume :=
    hmeas_prod.comp_measurePreserving measurePreserving_shearPK
  have hint_shear : Integrable (fun p : ℝ × ℝ => mul (f (p.1 - p.2)) (g p.2)) volume :=
    hshear_norm.mono' hmeas_shear (ae_of_all _ fun p => hmul _ _)
  rw [Measure.volume_eq_prod] at hint_shear
  exact hint_shear.prod_right_ae

private lemma wienerLineConv_comm_involution (hρ : 0 ≤ ρ)
    (T : JetC i lo hi →L[ℝ] JetC i lo hi)
    (hT_mul : ∀ a b, T (JetC.mulJet a b) = JetC.mulJet (T a) (T b))
    (Φ : WienerLine ρ (JetC i lo hi) →L[ℝ] WienerLine ρ (JetC i lo hi))
    (hΦ : ∀ h : WienerLine ρ (JetC i lo hi),
      ∀ᵐ ξ ∂volume, (Φ h : ℝ → JetC i lo hi) ξ = T (h (-ξ)))
    (f g : WienerLine ρ (JetC i lo hi)) :
    Φ (wienerLineConv hρ f g) = wienerLineConv hρ (Φ f) (Φ g) := by
  apply Lp.ext
  refine (ae_lineWeight_iff _).2 ?_
  have hfib : ∀ᵐ ξ ∂volume, Integrable (fun η : ℝ => JetC.mulJet (f (-ξ - η)) (g η)) volume := by
    have h0 := wienerLineConv_fiber_int_gen JetC.mulCLM JetC.mulJet_norm_le hρ f g
    have h0' : ∀ᵐ ξ ∂volume, Integrable (fun η : ℝ => JetC.mulJet (f (ξ - η)) (g η)) volume :=
      h0.mono fun ξ hξ => hξ.congr (ae_of_all _ fun _ => rfl)
    exact neg_ae_vol (P := fun ξ => Integrable (fun η : ℝ => JetC.mulJet (f (ξ - η)) (g η)) volume) h0'
  -- For a.e. `ξ`, for a.e. `u`, `(Φ f) (ξ - u) = T (f (-(ξ - u)))`
  have hTf_prod : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      (Φ f : ℝ → JetC i lo hi) (p.1 - p.2) = T (f (-(p.1 - p.2))) := by
    have h1 : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), (Φ f : ℝ → JetC i lo hi) q.1 = T (f (-q.1)) :=
      Measure.quasiMeasurePreserving_fst.ae (hΦ f)
    have h1' : ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), (Φ f : ℝ → JetC i lo hi) q.1 = T (f (-q.1)) := by
      rwa [Measure.volume_eq_prod]
    have h2 := measurePreserving_shearPK.quasiMeasurePreserving.ae h1'
    rwa [Measure.volume_eq_prod] at h2
  have hTf_ae : ∀ᵐ ξ ∂volume, ∀ᵐ u ∂volume,
      (Φ f : ℝ → JetC i lo hi) (ξ - u) = T (f (-(ξ - u))) :=
    Measure.ae_ae_of_ae_prod hTf_prod
  filter_upwards [hΦ (wienerLineConv hρ f g), neg_ae_vol (wienerLineConv_ae_eq hρ f g),
    wienerLineConv_ae_eq hρ (Φ f) (Φ g), hfib, hTf_ae]
    with ξ hL hconv_neg hR hfib_ξ hTf_ξ
  rw [hL, hconv_neg, hR]
  unfold wienerLineConvFun
  rw [← T.integral_comp_comm hfib_ξ]
  have hstep1 : (∫ η : ℝ, T (JetC.mulJet (f (-ξ - η)) (g η))) =
      ∫ u : ℝ, T (JetC.mulJet (f (-ξ - (-u))) (g (-u))) :=
    (integral_comp_neg_vol (fun η : ℝ => T (JetC.mulJet (f (-ξ - η)) (g η)))).symm
  rw [hstep1]
  refine integral_congr_ae ?_
  filter_upwards [hTf_ξ, hΦ g] with u hu1 hu2
  have harg : -ξ - (-u) = -(ξ - u) := by ring
  rw [harg, hT_mul, ← hu1, ← hu2]

lemma conjFlipLine_conv (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) :
    conjFlipLine (wienerLineConv hρ f g) =
      wienerLineConv hρ (conjFlipLine f) (conjFlipLine g) :=
  wienerLineConv_comm_involution hρ conjJetRLM JetC.conjJet_mulJet
    conjFlipLine conjFlipLine_ae_eq f g

lemma negFlipLine_conv (hρ : 0 ≤ ρ) (f g : WienerLine ρ (JetC i lo hi)) :
    negFlipLine (wienerLineConv hρ f g) =
      wienerLineConv hρ (negFlipLine f) (negFlipLine g) :=
  wienerLineConv_comm_involution hρ negJetRLM JetC.negJet_mulJet
    negFlipLine negFlipLine_ae_eq f g

lemma conjFlipLine_powConv (hρ : 0 ≤ ρ) (F Z : WienerLine ρ (JetC i lo hi)) (n : ℕ) :
    conjFlipLine (powConvLine hρ F Z n) =
      powConvLine hρ (conjFlipLine F) (conjFlipLine Z) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [powConvLine]
    rw [conjFlipLine_conv, ih]

lemma negFlipLine_powConv (hρ : 0 ≤ ρ) (F Z : WienerLine ρ (JetC i lo hi)) (n : ℕ) :
    negFlipLine (powConvLine hρ F Z n) =
      powConvLine hρ (negFlipLine F) (negFlipLine Z) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [powConvLine]
    rw [negFlipLine_conv, ih]

lemma wienerLineDeriv_isReal {Λ : ℝ} {f : WienerLine ρ (JetC i lo hi)} (hf : IsRealLine f) :
    IsRealLine (wienerLineDeriv Λ f) := by
  have hae := wienerLineDeriv_ae_eq Λ f
  filter_upwards [neg_ae_vol hae, hae, hf] with ξ hneg hpos hrf
  rw [hneg, hpos, abs_neg]
  split_ifs with hξ
  · rw [hrf, JetC.conjJet_smul]
    congr 1
    have h2 : (2 * π * (-ξ) : ℝ) = -(2 * π * ξ) := by ring
    rw [h2, Complex.ofReal_neg, neg_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  · ext k y; simp [JetC.conjJet]

lemma wienerLineDeriv_isEven_of_isOdd {Λ : ℝ} {f : WienerLine ρ (JetC i lo hi)} (hf : IsOddLine f) :
    IsEvenLine (wienerLineDeriv Λ f) := by
  have hae := wienerLineDeriv_ae_eq Λ f
  filter_upwards [neg_ae_vol hae, hae, hf] with ξ hneg hpos hof
  rw [hneg, hpos, abs_neg]
  split_ifs with hξ
  · rw [hof, JetC.negJet_smul, smul_neg]
    have hcoeff : ((2 * π * (-ξ) : ℝ) : ℂ) * I = -(((2 * π * ξ : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [hcoeff, neg_smul, neg_neg]
  · ext k y; simp [JetC.negJet]

/-- Continuous `ℝ`-linear involution `a ↦ (k ↦ conjJet (a (-k)))` on `WienerPer`. -/
def conjFlipPerFun (a : WienerPer N ρ (JetC i lo hi)) : WienerPer N ρ (JetC i lo hi) :=
  have hsum : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖JetC.conjJet (a (-k))‖) := by
    have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
    have hneg := ha.comp_injective (neg_injective : Function.Injective (fun k : ℤ => -k))
    refine hneg.congr fun k => ?_
    dsimp only [Function.comp_apply]
    rw [Int.cast_neg, neg_div, abs_neg, JetC.conjJet_norm]
  wienerPerOf (fun k : ℤ => JetC.conjJet (a (-k))) hsum

lemma conjFlipPerFun_apply (a : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    (conjFlipPerFun a : ℤ → JetC i lo hi) k = JetC.conjJet (a (-k)) := by
  unfold conjFlipPerFun
  exact wienerPerOf_apply _ k

lemma conjFlipPerFun_norm (a : WienerPer N ρ (JetC i lo hi)) :
    ‖conjFlipPerFun a‖ = ‖a‖ := by
  rw [wienerPer_norm_eq, wienerPer_norm_eq, perNorm, perNorm]
  have h1 : (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖(conjFlipPerFun a : ℤ → JetC i lo hi) k‖) =
      ∑' k : ℤ, exp (ρ * |((-k : ℤ) : ℝ) / N|) * ‖a (-k)‖ :=
    tsum_congr fun k => by
      rw [conjFlipPerFun_apply, JetC.conjJet_norm, Int.cast_neg, neg_div, abs_neg]
  rw [h1]
  exact (Equiv.neg ℤ).tsum_eq (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖)

def conjFlipPer : WienerPer N ρ (JetC i lo hi) →L[ℝ] WienerPer N ρ (JetC i lo hi) :=
  LinearMap.mkContinuous
    ({ toFun := conjFlipPerFun
       map_add' := fun a b => by
         apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
         have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_add a b) (-k)
         have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_add (conjFlipPerFun a) (conjFlipPerFun b)) k
         rw [conjFlipPerFun_apply, h2, Pi.add_apply, conjFlipPerFun_apply, conjFlipPerFun_apply,
           h1, Pi.add_apply, JetC.conjJet_add]
       map_smul' := fun c a => by
         apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
         have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c a) (-k)
         have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c (conjFlipPerFun a)) k
         dsimp only [RingHom.id_apply]
         rw [conjFlipPerFun_apply, h2, Pi.smul_apply, conjFlipPerFun_apply, h1, Pi.smul_apply]
         exact conjJetRLM.map_smul c (a (-k)) } :
      WienerPer N ρ (JetC i lo hi) →ₗ[ℝ] WienerPer N ρ (JetC i lo hi))
    1 (fun a => by change ‖conjFlipPerFun a‖ ≤ 1 * ‖a‖; rw [one_mul, conjFlipPerFun_norm])

lemma conjFlipPer_apply (a : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    (conjFlipPer a : ℤ → JetC i lo hi) k = JetC.conjJet (a (-k)) :=
  conjFlipPerFun_apply a k

lemma isRealPer_iff_conjFlipPer (a : WienerPer N ρ (JetC i lo hi)) :
    IsRealPer a ↔ conjFlipPer a = a := by
  constructor
  · intro ha
    apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
    rw [conjFlipPer_apply, ha k, JetC.conjJet_conjJet]
  · intro h k
    have h1 : JetC.conjJet (a (-k)) = a k := by
      rw [← conjFlipPer_apply, h]
    calc a (-k) = JetC.conjJet (JetC.conjJet (a (-k))) := (JetC.conjJet_conjJet _).symm
      _ = JetC.conjJet (a k) := congrArg JetC.conjJet h1

/-- Continuous `ℝ`-linear involution `a ↦ (k ↦ negJet (a (-k)))` on `WienerPer`. -/
def negFlipPerFun (a : WienerPer N ρ (JetC i lo hi)) : WienerPer N ρ (JetC i lo hi) :=
  have hsum : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖JetC.negJet (a (-k))‖) := by
    have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
    have hneg := ha.comp_injective (neg_injective : Function.Injective (fun k : ℤ => -k))
    refine hneg.congr fun k => ?_
    dsimp only [Function.comp_apply]
    rw [Int.cast_neg, neg_div, abs_neg, JetC.negJet_norm]
  wienerPerOf (fun k : ℤ => JetC.negJet (a (-k))) hsum

lemma negFlipPerFun_apply (a : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    (negFlipPerFun a : ℤ → JetC i lo hi) k = JetC.negJet (a (-k)) := by
  unfold negFlipPerFun
  exact wienerPerOf_apply _ k

lemma negFlipPerFun_norm (a : WienerPer N ρ (JetC i lo hi)) :
    ‖negFlipPerFun a‖ = ‖a‖ := by
  rw [wienerPer_norm_eq, wienerPer_norm_eq, perNorm, perNorm]
  have h1 : (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) * ‖(negFlipPerFun a : ℤ → JetC i lo hi) k‖) =
      ∑' k : ℤ, exp (ρ * |((-k : ℤ) : ℝ) / N|) * ‖a (-k)‖ :=
    tsum_congr fun k => by
      rw [negFlipPerFun_apply, JetC.negJet_norm, Int.cast_neg, neg_div, abs_neg]
  rw [h1]
  exact (Equiv.neg ℤ).tsum_eq (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖a k‖)

def negFlipPer : WienerPer N ρ (JetC i lo hi) →L[ℝ] WienerPer N ρ (JetC i lo hi) :=
  LinearMap.mkContinuous
    ({ toFun := negFlipPerFun
       map_add' := fun a b => by
         apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
         have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_add a b) (-k)
         have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_add (negFlipPerFun a) (negFlipPerFun b)) k
         rw [negFlipPerFun_apply, h2, Pi.add_apply, negFlipPerFun_apply, negFlipPerFun_apply,
           h1, Pi.add_apply, JetC.negJet_add]
       map_smul' := fun c a => by
         apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
         have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c a) (-k)
         have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c (negFlipPerFun a)) k
         dsimp only [RingHom.id_apply]
         rw [negFlipPerFun_apply, h2, Pi.smul_apply, negFlipPerFun_apply, h1, Pi.smul_apply]
         exact negJetRLM.map_smul c (a (-k)) } :
      WienerPer N ρ (JetC i lo hi) →ₗ[ℝ] WienerPer N ρ (JetC i lo hi))
    1 (fun a => by change ‖negFlipPerFun a‖ ≤ 1 * ‖a‖; rw [one_mul, negFlipPerFun_norm])

lemma negFlipPer_apply (a : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    (negFlipPer a : ℤ → JetC i lo hi) k = JetC.negJet (a (-k)) :=
  negFlipPerFun_apply a k

lemma isOddPer_iff_negFlipPer (a : WienerPer N ρ (JetC i lo hi)) :
    IsOddPer a ↔ negFlipPer a = -a := by
  constructor
  · intro ha
    apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
    have hneg := (ae_perWeight_iff _).1 (Lp.coeFn_neg a) k
    rw [negFlipPer_apply, hneg, Pi.neg_apply, ha k, JetC.negJet_neg, JetC.negJet_negJet]
  · intro h k
    have hneg := (ae_perWeight_iff _).1 (Lp.coeFn_neg a) k
    have h1 : JetC.negJet (a (-k)) = -(a k) := by
      rw [← negFlipPer_apply, h, hneg, Pi.neg_apply]
    calc a (-k) = JetC.negJet (JetC.negJet (a (-k))) := (JetC.negJet_negJet _).symm
      _ = JetC.negJet (-(a k)) := congrArg JetC.negJet h1
      _ = -(JetC.negJet (a k)) := JetC.negJet_neg _

lemma isEvenPer_iff_negFlipPer (a : WienerPer N ρ (JetC i lo hi)) :
    IsEvenPer a ↔ negFlipPer a = a := by
  constructor
  · intro ha
    apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
    rw [negFlipPer_apply, ha k, JetC.negJet_negJet]
  · intro h k
    have h1 : JetC.negJet (a (-k)) = a k := by rw [← negFlipPer_apply, h]
    calc a (-k) = JetC.negJet (JetC.negJet (a (-k))) := (JetC.negJet_negJet _).symm
      _ = JetC.negJet (a k) := congrArg JetC.negJet h1

private lemma wienerPerConv_sec_summable_pk (hρ : 0 ≤ ρ)
    (a b : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    Summable (fun j : ℤ => JetC.mulJet (a (k - j)) (b j)) := by
  have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  have hb := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp b))
  have ha0 : Summable (fun m : ℤ => ‖a m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) ha
  have hb0 : Summable (fun m : ℤ => ‖b m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))) hb
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ m : ℤ, ‖a m‖ ≤ M := by
    have hbdd := ha0.tendsto_cofinite_zero
    -- simpler: `‖a m‖ ≤ ∑' n, ‖a n‖`
    exact ⟨∑' n : ℤ, ‖a n‖, fun m => Summable.le_tsum ha0 m (fun _ _ => norm_nonneg _)⟩
  have hnorm : Summable (fun j : ℤ => ‖JetC.mulJet (a (k - j)) (b j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => (JetC.mulJet_norm_le _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)))
      (hb0.mul_left M)
  exact hnorm.of_norm

private lemma wienerPerConv_comm_involution (hρ : 0 ≤ ρ)
    (T : JetC i lo hi →L[ℝ] JetC i lo hi)
    (hT_mul : ∀ x y, T (JetC.mulJet x y) = JetC.mulJet (T x) (T y))
    (Φ : WienerPer N ρ (JetC i lo hi) →L[ℝ] WienerPer N ρ (JetC i lo hi))
    (hΦ : ∀ h : WienerPer N ρ (JetC i lo hi), ∀ k : ℤ,
      (Φ h : ℤ → JetC i lo hi) k = T (h (-k)))
    (a b : WienerPer N ρ (JetC i lo hi)) :
    Φ (wienerPerConv hρ a b) = wienerPerConv hρ (Φ a) (Φ b) := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  rw [hΦ, wienerPerConv_apply hρ a b (-k), wienerPerConv_apply hρ (Φ a) (Φ b) k]
  unfold wienerPerConvFun
  rw [T.map_tsum (wienerPerConv_sec_summable_pk hρ a b (-k))]
  rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => T (JetC.mulJet (a (-k - j)) (b j)))]
  refine tsum_congr fun j => ?_
  simp only [Equiv.neg_apply]
  have harg : -k - -j = -(k - j) := by ring
  rw [harg, hT_mul, ← hΦ a (k - j), ← hΦ b j]

lemma conjFlipPer_conv (hρ : 0 ≤ ρ) (a b : WienerPer N ρ (JetC i lo hi)) :
    conjFlipPer (wienerPerConv hρ a b) =
      wienerPerConv hρ (conjFlipPer a) (conjFlipPer b) :=
  wienerPerConv_comm_involution hρ conjJetRLM JetC.conjJet_mulJet
    conjFlipPer conjFlipPer_apply a b

lemma negFlipPer_conv (hρ : 0 ≤ ρ) (a b : WienerPer N ρ (JetC i lo hi)) :
    negFlipPer (wienerPerConv hρ a b) =
      wienerPerConv hρ (negFlipPer a) (negFlipPer b) :=
  wienerPerConv_comm_involution hρ negJetRLM JetC.negJet_mulJet
    negFlipPer negFlipPer_apply a b

lemma conjFlipPer_powConv (hρ : 0 ≤ ρ) (F Z : WienerPer N ρ (JetC i lo hi)) (n : ℕ) :
    conjFlipPer (powConvPer hρ F Z n) =
      powConvPer hρ (conjFlipPer F) (conjFlipPer Z) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [powConvPer]
    rw [conjFlipPer_conv, ih]

lemma negFlipPer_powConv (hρ : 0 ≤ ρ) (F Z : WienerPer N ρ (JetC i lo hi)) (n : ℕ) :
    negFlipPer (powConvPer hρ F Z n) =
      powConvPer hρ (negFlipPer F) (negFlipPer Z) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [powConvPer]
    rw [negFlipPer_conv, ih]

lemma wienerPerDeriv_isReal {Λ : ℝ} {a : WienerPer N ρ (JetC i lo hi)} (ha : IsRealPer a) :
    IsRealPer (wienerPerDeriv N Λ a) := fun k => by
  rw [wienerPerDeriv_apply, wienerPerDeriv_apply, Int.cast_neg, neg_div, abs_neg]
  split_ifs with hk
  · rw [ha k, JetC.conjJet_smul]
    congr 1
    rw [Complex.ofReal_neg, neg_mul, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  · ext m y; simp [JetC.conjJet]

lemma wienerPerDeriv_isEven_of_isOdd {Λ : ℝ} {a : WienerPer N ρ (JetC i lo hi)} (ha : IsOddPer a) :
    IsEvenPer (wienerPerDeriv N Λ a) := fun k => by
  rw [wienerPerDeriv_apply, wienerPerDeriv_apply, Int.cast_neg, neg_div, abs_neg]
  split_ifs with hk
  · rw [ha k, JetC.negJet_smul, smul_neg, Complex.ofReal_neg, neg_mul, neg_smul, neg_neg]
  · ext m y; simp [JetC.negJet]

end SymmetryInvolutions

/-! ### 2. Line difference operator `diffLine` and constant-jet multiplication `mulJetConstLine` -/

section LineDiffAndMul

variable {i : ℕ} {lo hi ρ : ℝ}

/-- Joint continuity of `(θ, v) ↦ jetDiff hlo hlt r s θ v` for fixed `(r, s)`. -/
lemma jetDiff_continuous_theta_val (hlo : 0 < lo) (hlt : lo < hi) (r s : ℝ) :
    Continuous (fun p : ℝ × JetC i lo hi => jetDiff hlo hlt r s p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨θ₀, v₀⟩ ε hε
  set C := jetDiffConst i hlo hlt
  have hC : 0 < C := jetDiffConst_pos i hlo hlt
  set M₂ : ℝ := C * (|r| + 1) * (‖v₀‖ + 1)
  have hM2 : 0 < M₂ := by positivity
  refine ⟨min 1 (min (ε / (2 * C)) (ε / (2 * M₂))), by positivity, ?_⟩
  rintro ⟨θ, v⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hθ_lt : |θ - θ₀| < min 1 (min (ε / (2 * C)) (ε / (2 * M₂))) := by
    simpa [Real.dist_eq] using hdist.1
  have hv_lt : ‖v - v₀‖ < min 1 (min (ε / (2 * C)) (ε / (2 * M₂))) := by
    simpa [dist_eq_norm] using hdist.2
  have hdiff_eq : jetDiff hlo hlt r s θ v - jetDiff hlo hlt r s θ₀ v₀ =
      jetDiff hlo hlt r s θ (v - v₀) + (jetDiff hlo hlt r s θ v₀ - jetDiff hlo hlt r s θ₀ v₀) := by
    have hlin : jetDiff hlo hlt r s θ (v - v₀) =
        jetDiff hlo hlt r s θ v - jetDiff hlo hlt r s θ v₀ := by
      have := jetDiff_add hlo hlt r s θ (v - v₀) v₀
      rw [sub_add_cancel] at this
      exact eq_sub_of_add_eq this.symm
    rw [hlin]; abel
  rw [dist_eq_norm, hdiff_eq]
  have h1 : ‖jetDiff hlo hlt r s θ (v - v₀)‖ < ε / 2 := by
    have hle := jetDiff_norm_le hlo hlt r s θ (v - v₀)
    have hv_lt1 : ‖v - v₀‖ < ε / (2 * C) :=
      lt_of_lt_of_le hv_lt ((min_le_right _ _).trans (min_le_left _ _))
    calc ‖jetDiff hlo hlt r s θ (v - v₀)‖
        ≤ C * ‖v - v₀‖ := hle
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hv_lt1 hC
      _ = ε / 2 := by field_simp [hC.ne']
  have h2 : ‖jetDiff hlo hlt r s θ v₀ - jetDiff hlo hlt r s θ₀ v₀‖ < ε / 2 := by
    have hle := jetDiff_sub_theta_norm_le hlo hlt r s θ θ₀ v₀
    have hθ_lt2 : |θ - θ₀| < ε / (2 * M₂) :=
      lt_of_lt_of_le hθ_lt ((min_le_right _ _).trans (min_le_right _ _))
    calc ‖jetDiff hlo hlt r s θ v₀ - jetDiff hlo hlt r s θ₀ v₀‖
        ≤ C * |r| * |θ - θ₀| * ‖v₀‖ := hle
      _ ≤ M₂ * |θ - θ₀| := by
          have hr1 : |r| ≤ |r| + 1 := by linarith
          have hv1 : ‖v₀‖ ≤ ‖v₀‖ + 1 := by linarith
          have hnn : 0 ≤ |θ - θ₀| := abs_nonneg _
          dsimp only [M₂]
          nlinarith [mul_nonneg hC.le (abs_nonneg r), mul_nonneg (norm_nonneg v₀) hnn]
      _ < M₂ * (ε / (2 * M₂)) := mul_lt_mul_of_pos_left hθ_lt2 hM2
      _ = ε / 2 := by field_simp [hM2.ne']
  linarith [norm_add_le (jetDiff hlo hlt r s θ (v - v₀))
    (jetDiff hlo hlt r s θ v₀ - jetDiff hlo hlt r s θ₀ v₀)]

/-- Norm factor `C_d * max 1 (2π |lam| max 0 Λ)` for `diffLine`. -/
def diffLineFactor (i : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (Λ lam : ℝ) : ℝ :=
  jetDiffConst i hlo hlt * max 1 (2 * π * |lam| * max 0 Λ)

lemma diffLineFactor_pos (i : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (Λ lam : ℝ) :
    0 < diffLineFactor i hlo hlt Λ lam :=
  mul_pos (jetDiffConst_pos i hlo hlt) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- Pointwise frequency-side difference function `diffLineFun` truncated to `|ξ| ≤ Λ`. -/
def diffLineFun (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) (ξ : ℝ) : JetC i lo hi :=
  if |ξ| ≤ Λ then jetDiff hlo hlt r s (2 * π * lam * ξ) (f ξ) else 0

lemma diffLineFun_aestronglyMeasurable (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) :
    AEStronglyMeasurable (diffLineFun hlo hlt Λ lam r s f) volume := by
  have hf := (wienerLine_integrable_weight f).1
  have hcomp : AEStronglyMeasurable
      (fun ξ : ℝ => jetDiff hlo hlt r s (2 * π * lam * ξ) (f ξ)) volume :=
    aesm_uncurry2 (F := fun θ v => jetDiff hlo hlt r s θ v)
      (jetDiff_continuous_theta_val hlo hlt r s)
      (continuous_const.mul continuous_id).aestronglyMeasurable hf
  have hset : MeasurableSet {ξ : ℝ | |ξ| ≤ Λ} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have heq : diffLineFun hlo hlt Λ lam r s f =
      Set.indicator {ξ : ℝ | |ξ| ≤ Λ} (fun ξ : ℝ => jetDiff hlo hlt r s (2 * π * lam * ξ) (f ξ)) := by
    ext ξ; simp [diffLineFun, Set.indicator]
  rw [heq]
  exact hcomp.indicator hset

private lemma max_one_two_pi_lam_xi_le {Λ lam ξ : ℝ} (hξ : |ξ| ≤ Λ) :
    max 1 |2 * π * lam * ξ| ≤ max 1 (2 * π * |lam| * max 0 Λ) := by
  refine max_le_max_left 1 ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have hξ' : |ξ| ≤ max 0 Λ := hξ.trans (le_max_right 0 Λ)
  exact mul_le_mul_of_nonneg_left hξ' (by positivity)

lemma diffLineFun_norm_le (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) (ξ : ℝ) :
    ‖diffLineFun hlo hlt Λ lam r s f ξ‖ ≤ diffLineFactor i hlo hlt Λ lam * ‖f ξ‖ := by
  dsimp only [diffLineFun]
  split_ifs with hξ
  · have hC : 0 ≤ jetDiffConst i hlo hlt := (jetDiffConst_pos i hlo hlt).le
    have h1 : (1 : ℝ) ≤ max 1 (2 * π * |lam| * max 0 Λ) := le_max_left _ _
    calc ‖jetDiff hlo hlt r s (2 * π * lam * ξ) (f ξ)‖
        ≤ jetDiffConst i hlo hlt * ‖f ξ‖ := jetDiff_norm_le hlo hlt r s _ _
      _ = jetDiffConst i hlo hlt * 1 * ‖f ξ‖ := by ring
      _ ≤ diffLineFactor i hlo hlt Λ lam * ‖f ξ‖ := by
          unfold diffLineFactor
          gcongr
  · rw [norm_zero]; exact mul_nonneg (diffLineFactor_pos i hlo hlt Λ lam).le (norm_nonneg _)

/-- Band-limited difference operator on `WienerLine ρ (JetC i lo hi)`. -/
def diffLine (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) : WienerLine ρ (JetC i lo hi) :=
  have hmeas := diffLineFun_aestronglyMeasurable hlo hlt Λ lam r s f
  have hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖diffLineFun hlo hlt Λ lam r s f ξ‖) volume := by
    refine ((wienerLine_integrable_weight f).2.const_mul (diffLineFactor i hlo hlt Λ lam)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
        hmeas.norm) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle := diffLineFun_norm_le hlo hlt Λ lam r s f ξ
    calc exp (ρ * |ξ|) * ‖diffLineFun hlo hlt Λ lam r s f ξ‖
        ≤ exp (ρ * |ξ|) * (diffLineFactor i hlo hlt Λ lam * ‖f ξ‖) := by gcongr
      _ = diffLineFactor i hlo hlt Λ lam * (exp (ρ * |ξ|) * ‖f ξ‖) := by ring
  wienerLineOf (diffLineFun hlo hlt Λ lam r s f) hmeas hint

lemma diffLine_ae_eq (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) :
    ∀ᵐ ξ ∂volume, (diffLine hlo hlt Λ lam r s f : ℝ → JetC i lo hi) ξ =
      diffLineFun hlo hlt Λ lam r s f ξ := by
  unfold diffLine
  exact wienerLineOf_coeFn_ae _ _

lemma diffLine_norm_le (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) :
    ‖diffLine hlo hlt Λ lam r s f‖ ≤ diffLineFactor i hlo hlt Λ lam * ‖f‖ := by
  rw [wienerLine_norm_eq, wienerLine_norm_eq, ← integral_const_mul]
  refine integral_mono_ae (wienerLine_integrable_weight _).2
    ((wienerLine_integrable_weight f).2.const_mul _) ?_
  filter_upwards [diffLine_ae_eq hlo hlt Λ lam r s f] with ξ hξ
  rw [hξ]
  have hle := diffLineFun_norm_le hlo hlt Λ lam r s f ξ
  calc exp (ρ * |ξ|) * ‖diffLineFun hlo hlt Λ lam r s f ξ‖
      ≤ exp (ρ * |ξ|) * (diffLineFactor i hlo hlt Λ lam * ‖f ξ‖) := by gcongr
    _ = diffLineFactor i hlo hlt Λ lam * (exp (ρ * |ξ|) * ‖f ξ‖) := by ring

lemma diffLine_add (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f g : WienerLine ρ (JetC i lo hi)) :
    diffLine hlo hlt Λ lam r s (f + g) =
      diffLine hlo hlt Λ lam r s f + diffLine hlo hlt Λ lam r s g := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [diffLine_ae_eq hlo hlt Λ lam r s (f + g),
    diffLine_ae_eq hlo hlt Λ lam r s f, diffLine_ae_eq hlo hlt Λ lam r s g,
    (ae_lineWeight_iff _).1 (Lp.coeFn_add f g),
    (ae_lineWeight_iff _).1 (Lp.coeFn_add (diffLine hlo hlt Λ lam r s f) (diffLine hlo hlt Λ lam r s g))]
    with ξ hfg hf hg h1 h2
  rw [hfg, h2, Pi.add_apply, hf, hg]
  dsimp only [diffLineFun]
  split_ifs with hξ
  · rw [h1, Pi.add_apply, jetDiff_add]
  · simp

lemma diffLine_smul (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (c : ℂ) (f : WienerLine ρ (JetC i lo hi)) :
    diffLine hlo hlt Λ lam r s (c • f) = c • diffLine hlo hlt Λ lam r s f := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [diffLine_ae_eq hlo hlt Λ lam r s (c • f),
    diffLine_ae_eq hlo hlt Λ lam r s f,
    (ae_lineWeight_iff _).1 (Lp.coeFn_smul c f),
    (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (diffLine hlo hlt Λ lam r s f))]
    with ξ hcf hf h1 h2
  rw [hcf, h2, Pi.smul_apply, hf]
  dsimp only [diffLineFun]
  split_ifs with hξ
  · rw [h1, Pi.smul_apply, jetDiff_smul]
  · simp

lemma diffLine_sub (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f g : WienerLine ρ (JetC i lo hi)) :
    diffLine hlo hlt Λ lam r s (f - g) =
      diffLine hlo hlt Λ lam r s f - diffLine hlo hlt Λ lam r s g := by
  have h1 := diffLine_add hlo hlt Λ lam r s (f - g) g
  rw [sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

lemma wienerLineSmallNorm_diffLine_le (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) :
    wienerLineSmallNorm (diffLine hlo hlt Λ lam r s f) ≤
      min 1 (Legendre.rad (r, s)) * diffLineFactor i hlo hlt Λ lam * ‖f‖ := by
  rw [wienerLineSmallNorm, wienerLine_norm_eq, ← integral_const_mul]
  refine integral_mono_ae (wienerLineSmallNorm_integrable _)
    ((wienerLine_integrable_weight f).2.const_mul _) ?_
  filter_upwards [diffLine_ae_eq hlo hlt Λ lam r s f] with ξ hξ
  rw [hξ]
  dsimp only [diffLineFun]
  split_ifs with hξ_le
  · have h1 := jetSmallNorm_jetDiff_le hlo hlt r s (2 * π * lam * ξ) (f ξ)
    have h2 : max 1 |2 * π * lam * ξ| ≤ max 1 (2 * π * |lam| * max 0 Λ) :=
      max_one_two_pi_lam_xi_le hξ_le
    have hmin_nn : 0 ≤ min 1 (Legendre.rad (r, s)) := le_min zero_le_one (Legendre.rad_nonneg _)
    have hCnn : 0 ≤ jetDiffConst i hlo hlt := (jetDiffConst_pos i hlo hlt).le
    have h3 : jetSmallNorm (jetDiff hlo hlt r s (2 * π * lam * ξ) (f ξ)) ≤
        min 1 (Legendre.rad (r, s)) * diffLineFactor i hlo hlt Λ lam * ‖f ξ‖ := by
      unfold diffLineFactor
      calc jetSmallNorm (jetDiff hlo hlt r s (2 * π * lam * ξ) (f ξ))
          ≤ jetDiffConst i hlo hlt * min 1 (Legendre.rad (r, s)) *
              max 1 |2 * π * lam * ξ| * ‖f ξ‖ := h1
        _ ≤ jetDiffConst i hlo hlt * min 1 (Legendre.rad (r, s)) *
              max 1 (2 * π * |lam| * max 0 Λ) * ‖f ξ‖ := by
            have hcm : 0 ≤ jetDiffConst i hlo hlt * min 1 (Legendre.rad (r, s)) :=
              mul_nonneg hCnn hmin_nn
            gcongr
        _ = min 1 (Legendre.rad (r, s)) *
              (jetDiffConst i hlo hlt * max 1 (2 * π * |lam| * max 0 Λ)) * ‖f ξ‖ := by ring
    calc exp (ρ * |ξ|) * jetSmallNorm (jetDiff hlo hlt r s (2 * π * lam * ξ) (f ξ))
        ≤ exp (ρ * |ξ|) * (min 1 (Legendre.rad (r, s)) * diffLineFactor i hlo hlt Λ lam * ‖f ξ‖) := by
          gcongr
      _ = min 1 (Legendre.rad (r, s)) * diffLineFactor i hlo hlt Λ lam * (exp (ρ * |ξ|) * ‖f ξ‖) := by
          ring
  · have h0 : jetSmallNorm (0 : JetC i lo hi) = 0 := by
      unfold jetSmallNorm; simp
    rw [h0, mul_zero]
    exact mul_nonneg (mul_nonneg (le_min zero_le_one (Legendre.rad_nonneg _))
      (diffLineFactor_pos i hlo hlt Λ lam).le) (mul_nonneg (exp_pos _).le (norm_nonneg _))

lemma wienerLineTopNorm_diffLine_le (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) :
    wienerLineTopNorm (diffLine hlo hlt Λ lam r s f) ≤
      diffLineFactor i hlo hlt Λ lam * ‖f‖ := by
  rw [wienerLineTopNorm, wienerLine_norm_eq, ← integral_const_mul]
  refine integral_mono_ae (wienerLineTopNorm_integrable _)
    ((wienerLine_integrable_weight f).2.const_mul _) ?_
  filter_upwards [diffLine_ae_eq hlo hlt Λ lam r s f] with ξ hξ
  rw [hξ]
  dsimp only [diffLineFun]
  split_ifs with hξ_le
  · have h1 := jetTopNorm_jetDiff_le hlo hlt r s (2 * π * lam * ξ) (f ξ)
    have h2 : max 1 |2 * π * lam * ξ| ≤ max 1 (2 * π * |lam| * max 0 Λ) :=
      max_one_two_pi_lam_xi_le hξ_le
    have hCnn : 0 ≤ jetDiffConst i hlo hlt := (jetDiffConst_pos i hlo hlt).le
    have h3 : jetTopNorm (jetDiff hlo hlt r s (2 * π * lam * ξ) (f ξ)) ≤
        diffLineFactor i hlo hlt Λ lam * ‖f ξ‖ := by
      unfold diffLineFactor
      exact h1.trans (by gcongr)
    calc exp (ρ * |ξ|) * jetTopNorm (jetDiff hlo hlt r s (2 * π * lam * ξ) (f ξ))
        ≤ exp (ρ * |ξ|) * (diffLineFactor i hlo hlt Λ lam * ‖f ξ‖) := by gcongr
      _ = diffLineFactor i hlo hlt Λ lam * (exp (ρ * |ξ|) * ‖f ξ‖) := by ring
  · have h0 : jetTopNorm (0 : JetC i lo hi) = 0 := by
      unfold jetTopNorm; simp
    rw [h0, mul_zero]
    exact mul_nonneg (diffLineFactor_pos i hlo hlt Λ lam).le (mul_nonneg (exp_pos _).le (norm_nonneg _))

lemma conjFlipLine_diffLine (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) :
    conjFlipLine (diffLine hlo hlt Λ lam r s f) =
      diffLine hlo hlt Λ lam r s (conjFlipLine f) := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [conjFlipLine_ae_eq (diffLine hlo hlt Λ lam r s f),
    neg_ae_vol (diffLine_ae_eq hlo hlt Λ lam r s f),
    diffLine_ae_eq hlo hlt Λ lam r s (conjFlipLine f),
    conjFlipLine_ae_eq f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3]
  dsimp only [diffLineFun]
  rw [abs_neg]
  split_ifs with hξ
  · rw [h4]
    have harg : 2 * π * lam * (-ξ) = -(2 * π * lam * ξ) := by ring
    rw [harg, ← jetDiff_conjJet, neg_neg]
  · ext k y; simp [JetC.conjJet]

lemma negFlipLine_diffLine (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) :
    negFlipLine (diffLine hlo hlt Λ lam r s f) =
      diffLine hlo hlt Λ lam (-r) (-s) (negFlipLine f) := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [negFlipLine_ae_eq (diffLine hlo hlt Λ lam r s f),
    neg_ae_vol (diffLine_ae_eq hlo hlt Λ lam r s f),
    diffLine_ae_eq hlo hlt Λ lam (-r) (-s) (negFlipLine f),
    negFlipLine_ae_eq f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3]
  dsimp only [diffLineFun]
  rw [abs_neg]
  split_ifs with hξ
  · rw [h4]
    have harg : 2 * π * lam * (-ξ) = -(2 * π * lam * ξ) := by ring
    rw [harg, ← jetDiff_negJet]
    simp only [neg_neg]
  · ext k y; simp [JetC.negJet]

lemma wienerLineForget_diffLine (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ) (Λ lam r s : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) :
    wienerLineForget hρ (diffLine hlo hlt Λ lam r s f) =
      diffLine hlo hlt Λ lam r s (wienerLineForget hρ f) := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineForget_ae_eq hρ (diffLine hlo hlt Λ lam r s f),
    diffLine_ae_eq hlo hlt Λ lam r s f,
    diffLine_ae_eq hlo hlt Λ lam r s (wienerLineForget hρ f),
    wienerLineForget_ae_eq hρ f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3]
  dsimp only [diffLineFun]
  split_ifs with hξ
  · rw [h4]
  · rfl

/-- Joint continuity of `(lam, r, s, f) ↦ diffLine hlo hlt Λ lam r s f`. -/
lemma diffLine_continuous_params (hlo : 0 < lo) (hlt : lo < hi) (Λ : ℝ)
    (f : WienerLine ρ (JetC i lo hi)) :
    Continuous (fun p : ℝ × ℝ × ℝ => diffLine hlo hlt Λ p.1 p.2.1 p.2.2 f) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨lam₀, r₀, s₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- By DCT, `∫ ξ, exp(ρ |ξ|) * ‖diffLineFun lam r s f ξ - diffLineFun lam₀ r₀ s₀ f ξ‖ → 0`
  have htend : Tendsto
      (fun p : ℝ × ℝ × ℝ => ∫ ξ : ℝ, exp (ρ * |ξ|) *
        ‖diffLineFun hlo hlt Λ p.1 p.2.1 p.2.2 f ξ -
          diffLineFun hlo hlt Λ lam₀ r₀ s₀ f ξ‖)
      (𝓝 (lam₀, r₀, s₀)) (𝓝 0) := by
    let bound : ℝ → ℝ := fun ξ =>
      2 * diffLineFactor i hlo hlt Λ (|lam₀| + 1) * (exp (ρ * |ξ|) * ‖f ξ‖)
    have hbound_int : Integrable bound volume :=
      (wienerLine_integrable_weight f).2.const_mul _
    have h_meas : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (lam₀, r₀, s₀),
        AEStronglyMeasurable (fun ξ : ℝ => exp (ρ * |ξ|) *
          ‖diffLineFun hlo hlt Λ p.1 p.2.1 p.2.2 f ξ -
            diffLineFun hlo hlt Λ lam₀ r₀ s₀ f ξ‖) volume :=
      Eventually.of_forall fun p =>
        (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
          ((diffLineFun_aestronglyMeasurable hlo hlt Λ p.1 p.2.1 p.2.2 f).sub
            (diffLineFun_aestronglyMeasurable hlo hlt Λ lam₀ r₀ s₀ f)).norm
    have h_dom : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (lam₀, r₀, s₀), ∀ᵐ ξ ∂volume,
        ‖exp (ρ * |ξ|) * ‖diffLineFun hlo hlt Λ p.1 p.2.1 p.2.2 f ξ -
          diffLineFun hlo hlt Λ lam₀ r₀ s₀ f ξ‖‖ ≤ bound ξ := by
      have hnbhd : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (lam₀, r₀, s₀), |p.1| ≤ |lam₀| + 1 := by
        have hopen : IsOpen {p : ℝ × ℝ × ℝ | |p.1 - lam₀| < 1} :=
          isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
        filter_upwards [hopen.mem_nhds (by simp)] with p hp
        have := abs_sub_abs_le_abs_sub p.1 lam₀
        linarith
      filter_upwards [hnbhd] with p hp
      refine ae_of_all _ fun ξ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hfac_mono : ∀ l : ℝ, |l| ≤ |lam₀| + 1 →
          diffLineFactor i hlo hlt Λ l ≤ diffLineFactor i hlo hlt Λ (|lam₀| + 1) := fun l hl => by
        unfold diffLineFactor
        have hC := (jetDiffConst_pos i hlo hlt).le
        have hpos : |(|lam₀| + 1)| = |lam₀| + 1 := abs_of_pos (by positivity)
        rw [hpos]
        gcongr
      have h1 := (diffLineFun_norm_le hlo hlt Λ p.1 p.2.1 p.2.2 f ξ).trans
        (mul_le_mul_of_nonneg_right (hfac_mono p.1 hp) (norm_nonneg _))
      have h2 := (diffLineFun_norm_le hlo hlt Λ lam₀ r₀ s₀ f ξ).trans
        (mul_le_mul_of_nonneg_right (hfac_mono lam₀ (by linarith)) (norm_nonneg _))
      have hsub := (norm_sub_le _ _).trans (add_le_add h1 h2)
      dsimp only [bound]
      calc exp (ρ * |ξ|) * ‖diffLineFun hlo hlt Λ p.1 p.2.1 p.2.2 f ξ -
            diffLineFun hlo hlt Λ lam₀ r₀ s₀ f ξ‖
          ≤ exp (ρ * |ξ|) * (diffLineFactor i hlo hlt Λ (|lam₀| + 1) * ‖f ξ‖ +
              diffLineFactor i hlo hlt Λ (|lam₀| + 1) * ‖f ξ‖) := by gcongr
        _ = 2 * diffLineFactor i hlo hlt Λ (|lam₀| + 1) * (exp (ρ * |ξ|) * ‖f ξ‖) := by ring
    have h_lim : ∀ᵐ ξ ∂volume, Tendsto
        (fun p : ℝ × ℝ × ℝ => exp (ρ * |ξ|) *
          ‖diffLineFun hlo hlt Λ p.1 p.2.1 p.2.2 f ξ -
            diffLineFun hlo hlt Λ lam₀ r₀ s₀ f ξ‖)
        (𝓝 (lam₀, r₀, s₀)) (𝓝 0) := by
      refine ae_of_all _ fun ξ => ?_
      have hcont_p : Continuous (fun p : ℝ × ℝ × ℝ =>
          diffLineFun hlo hlt Λ p.1 p.2.1 p.2.2 f ξ) := by
        dsimp only [diffLineFun]
        split_ifs with hξ
        · exact cont_uncurry2 (F := fun (rs : ℝ × ℝ) (θ' : ℝ) => jetDiff hlo hlt rs.1 rs.2 θ' (f ξ))
            (jetDiff_continuous_params hlo hlt (f ξ))
            continuous_snd
            ((continuous_const.mul continuous_fst).mul continuous_const)
        · exact continuous_const
      have hsub : Tendsto (fun p : ℝ × ℝ × ℝ =>
          exp (ρ * |ξ|) * ‖diffLineFun hlo hlt Λ p.1 p.2.1 p.2.2 f ξ -
            diffLineFun hlo hlt Λ lam₀ r₀ s₀ f ξ‖)
          (𝓝 (lam₀, r₀, s₀))
          (𝓝 (exp (ρ * |ξ|) * ‖diffLineFun hlo hlt Λ lam₀ r₀ s₀ f ξ -
            diffLineFun hlo hlt Λ lam₀ r₀ s₀ f ξ‖)) :=
        ((continuous_const.mul ((hcont_p.sub continuous_const).norm)).continuousAt).tendsto
      simpa using hsub
    have h0 := tendsto_integral_filter_of_dominated_convergence bound h_meas h_dom hbound_int h_lim
    simpa using h0
  filter_upwards [htend.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with p hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at hp
  rw [dist_eq_norm, wienerLine_norm_eq]
  have heq : (∫ ξ : ℝ, exp (ρ * |ξ|) *
        ‖((diffLine hlo hlt Λ p.1 p.2.1 p.2.2 f - diffLine hlo hlt Λ lam₀ r₀ s₀ f :
          WienerLine ρ (JetC i lo hi)) : ℝ → JetC i lo hi) ξ‖) =
      ∫ ξ : ℝ, exp (ρ * |ξ|) *
        ‖diffLineFun hlo hlt Λ p.1 p.2.1 p.2.2 f ξ -
          diffLineFun hlo hlt Λ lam₀ r₀ s₀ f ξ‖ := by
    refine integral_congr_ae ?_
    filter_upwards [(ae_lineWeight_iff _).1
      (Lp.coeFn_sub (diffLine hlo hlt Λ p.1 p.2.1 p.2.2 f) (diffLine hlo hlt Λ lam₀ r₀ s₀ f)),
      diffLine_ae_eq hlo hlt Λ p.1 p.2.1 p.2.2 f,
      diffLine_ae_eq hlo hlt Λ lam₀ r₀ s₀ f] with ξ hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  rw [heq]
  exact hp

/-- Exact evaluation of `diffLine` at `k = 0` when `f` has frequency support in `[-Λ, Λ]`. -/
lemma diffLine_eval_zero (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    {Λ lam r s : ℝ} {f : WienerLine ρ (JetC i lo hi)} (hf : HasFreqSupportLine Λ f)
    (x : ℝ) (y : Eset lo hi) (hys : y.1 - s ∈ Eset lo hi) :
    (wienerLineEval (diffLine hlo hlt Λ lam r s f) x).val 0 y =
      (wienerLineEval f x).val 0 y -
        (wienerLineEval f (x - lam * r)).val 0 ⟨y.1 - s, hys⟩ := by
  let ev0 : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 y
  let evS : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 ⟨y.1 - s, hys⟩
  have hint_fn : ∀ (g : WienerLine ρ (JetC i lo hi)) (x' : ℝ),
      Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * x' * ξ) * I) • (g : ℝ → JetC i lo hi) ξ) volume := by
    intro g x'
    obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight g
    refine hi'.mono'
      (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul hm)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
  have hL : (wienerLineEval (diffLine hlo hlt Λ lam r s f) x).val 0 y =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) *
        ((diffLine hlo hlt Λ lam r s f : ℝ → JetC i lo hi) ξ).val 0 y := by
    change ev0 (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) •
      (diffLine hlo hlt Λ lam r s f : ℝ → JetC i lo hi) ξ) = _
    rw [← ev0.integral_comp_comm (hint_fn _ x)]
    rfl
  have hR1 : (wienerLineEval f x).val 0 y =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y := by
    change ev0 (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • (f ξ)) = _
    rw [← ev0.integral_comp_comm (hint_fn f x)]
    rfl
  have hR2 : (wienerLineEval f (x - lam * r)).val 0 ⟨y.1 - s, hys⟩ =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * (x - lam * r) * ξ) * I) *
        (f ξ).val 0 ⟨y.1 - s, hys⟩ := by
    change evS (∫ ξ : ℝ, Complex.exp (↑(2 * π * (x - lam * r) * ξ) * I) • (f ξ)) = _
    rw [← evS.integral_comp_comm (hint_fn f (x - lam * r))]
    rfl
  have hsub1 : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y) volume :=
    ev0.integrable_comp (hint_fn f x)
  have hsub2 : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * (x - lam * r) * ξ) * I) *
      (f ξ).val 0 ⟨y.1 - s, hys⟩) volume :=
    evS.integrable_comp (hint_fn f (x - lam * r))
  rw [hL, hR1, hR2, ← integral_sub hsub1 hsub2]
  refine integral_congr_ae ?_
  filter_upwards [diffLine_ae_eq hlo hlt Λ lam r s f, hf] with ξ hξ hsupp
  rw [hξ]
  dsimp only [diffLineFun]
  by_cases hle : |ξ| ≤ Λ
  · simp only [hle, ↓reduceIte]
    rw [jetDiff_eval_zero hlo hlt r s (2 * π * lam * ξ) (f ξ) y hys]
    have hexp : Complex.exp (↑(2 * π * x * ξ) * I) *
        Complex.exp (-(↑(2 * π * lam * ξ * r) * I)) =
        Complex.exp (↑(2 * π * (x - lam * r) * ξ) * I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_sub, ← mul_assoc, hexp]
  · simp only [hle, ↓reduceIte, hsupp (lt_of_not_ge hle)]
    simp

/-- Bound `‖(wienerLineEval g x).val 0 y‖ ≤ wienerLineSmallNorm g` for `1 ≤ i`, `0 ≤ ρ`. -/
lemma norm_wienerLineEval_val_zero_le_smallNorm (hi1 : 1 ≤ i) (hρ : 0 ≤ ρ)
    (g : WienerLine ρ (JetC i lo hi)) (x : ℝ) (y : Eset lo hi) :
    ‖(wienerLineEval g x).val 0 y‖ ≤ wienerLineSmallNorm g := by
  let ev0 : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 y
  have hint_g : Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * x * ξ) * I) • (g : ℝ → JetC i lo hi) ξ) volume := by
    obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight g
    refine hi'.mono'
      (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul hm)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
  have hev : (wienerLineEval g x).val 0 y =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) * (g ξ).val 0 y := by
    change ev0 (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • (g ξ)) = _
    rw [← ev0.integral_comp_comm hint_g]
    rfl
  rw [hev]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [wienerLineSmallNorm]
  refine integral_mono (ev0.integrable_comp hint_g).norm (wienerLineSmallNorm_integrable g) fun ξ => ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hval_le : ‖(g ξ).val 0 y‖ ≤ jetSmallNorm (g ξ) := by
    have h0_lt : (0 : ℕ) < i := Nat.lt_of_lt_of_le Nat.zero_lt_one hi1
    have hle1 : ‖(g ξ).val 0 y‖ ≤ ‖(g ξ).val 0‖ := ContinuousMap.norm_coe_le_norm _ y
    have hle2 : ‖(g ξ).val 0‖ ≤ jetSmallNorm (g ξ) := by
      unfold jetSmallNorm
      have hterm : ‖(g ξ).val 0‖ =
          if (0 : Fin (i + 1)).1 < i then (1 / (Nat.factorial (0 : Fin (i + 1)).1 : ℝ)) * ‖(g ξ).val 0‖ else 0 := by
        simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, h0_lt, ↓reduceIte]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun k : Fin (i + 1) => if k.1 < i then (1 / (Nat.factorial k.1 : ℝ)) * ‖(g ξ).val k‖ else 0)
        (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ 0)
    exact hle1.trans hle2
  exact hval_le.trans (le_mul_of_one_le_left (jetSmallNorm_nonneg _)
    (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))

/-- Pointwise multiplication of `f : WienerLine ρ (JetC i lo hi)` by a constant vertical jet `g`. -/
def mulJetConstLine (g : JetC i lo hi) (f : WienerLine ρ (JetC i lo hi)) :
    WienerLine ρ (JetC i lo hi) :=
  let h := wienerLine_integrable_weight f
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ => JetC.mulJet g (f ξ)) volume :=
    (JetC.mulCLM g).continuous.comp_aestronglyMeasurable h.1
  have hint : Integrable (fun ξ : ℝ => exp (ρ * |ξ|) * ‖JetC.mulJet g (f ξ)‖) volume := by
    refine (h.2.const_mul ‖g‖).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable.mul
        hmeas.norm) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc exp (ρ * |ξ|) * ‖JetC.mulJet g (f ξ)‖
        ≤ exp (ρ * |ξ|) * (‖g‖ * ‖f ξ‖) := by gcongr; exact JetC.mulJet_norm_le g (f ξ)
      _ = ‖g‖ * (exp (ρ * |ξ|) * ‖f ξ‖) := by ring
  wienerLineOf (fun ξ : ℝ => JetC.mulJet g (f ξ)) hmeas hint

lemma mulJetConstLine_ae_eq (g : JetC i lo hi) (f : WienerLine ρ (JetC i lo hi)) :
    ∀ᵐ ξ ∂volume, (mulJetConstLine g f : ℝ → JetC i lo hi) ξ = JetC.mulJet g (f ξ) := by
  unfold mulJetConstLine
  exact wienerLineOf_coeFn_ae _ _

lemma mulJetConstLine_norm_le (g : JetC i lo hi) (f : WienerLine ρ (JetC i lo hi)) :
    ‖mulJetConstLine g f‖ ≤ ‖g‖ * ‖f‖ := by
  rw [wienerLine_norm_eq, wienerLine_norm_eq, ← integral_const_mul]
  refine integral_mono_ae (wienerLine_integrable_weight _).2
    ((wienerLine_integrable_weight f).2.const_mul ‖g‖) ?_
  filter_upwards [mulJetConstLine_ae_eq g f] with ξ hξ
  rw [hξ]
  calc exp (ρ * |ξ|) * ‖JetC.mulJet g (f ξ)‖
      ≤ exp (ρ * |ξ|) * (‖g‖ * ‖f ξ‖) := by gcongr; exact JetC.mulJet_norm_le g (f ξ)
    _ = ‖g‖ * (exp (ρ * |ξ|) * ‖f ξ‖) := by ring

lemma mulJetConstLine_add_left (g₁ g₂ : JetC i lo hi) (f : WienerLine ρ (JetC i lo hi)) :
    mulJetConstLine (g₁ + g₂) f = mulJetConstLine g₁ f + mulJetConstLine g₂ f := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [mulJetConstLine_ae_eq (g₁ + g₂) f, mulJetConstLine_ae_eq g₁ f,
    mulJetConstLine_ae_eq g₂ f,
    (ae_lineWeight_iff _).1 (Lp.coeFn_add (mulJetConstLine g₁ f) (mulJetConstLine g₂ f))]
    with ξ h12 h1 h2 hadd
  rw [h12, hadd, Pi.add_apply, h1, h2, JetC.mulJet_add_left]

lemma mulJetConstLine_sub_left (g₁ g₂ : JetC i lo hi) (f : WienerLine ρ (JetC i lo hi)) :
    mulJetConstLine (g₁ - g₂) f = mulJetConstLine g₁ f - mulJetConstLine g₂ f := by
  have h := mulJetConstLine_add_left (g₁ - g₂) g₂ f
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mulJetConstLine_add_right (g : JetC i lo hi) (f₁ f₂ : WienerLine ρ (JetC i lo hi)) :
    mulJetConstLine g (f₁ + f₂) = mulJetConstLine g f₁ + mulJetConstLine g f₂ := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [mulJetConstLine_ae_eq g (f₁ + f₂), mulJetConstLine_ae_eq g f₁,
    mulJetConstLine_ae_eq g f₂, (ae_lineWeight_iff _).1 (Lp.coeFn_add f₁ f₂),
    (ae_lineWeight_iff _).1 (Lp.coeFn_add (mulJetConstLine g f₁) (mulJetConstLine g f₂))]
    with ξ h12 h1 h2 ha1 ha2
  rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, JetC.mulJet_add_right]

lemma mulJetConstLine_sub_right (g : JetC i lo hi) (f₁ f₂ : WienerLine ρ (JetC i lo hi)) :
    mulJetConstLine g (f₁ - f₂) = mulJetConstLine g f₁ - mulJetConstLine g f₂ := by
  have h := mulJetConstLine_add_right g (f₁ - f₂) f₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mulJetConstLine_neg_left (g : JetC i lo hi) (f : WienerLine ρ (JetC i lo hi)) :
    mulJetConstLine (-g) f = -(mulJetConstLine g f) := by
  have h := mulJetConstLine_add_left (-g) g f
  have h0 : mulJetConstLine (0 : JetC i lo hi) f = 0 := by
    apply norm_eq_zero.1
    exact le_antisymm ((mulJetConstLine_norm_le 0 f).trans (by simp)) (norm_nonneg _)
  rw [neg_add_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma mulJetConstLine_neg_right (g : JetC i lo hi) (f : WienerLine ρ (JetC i lo hi)) :
    mulJetConstLine g (-f) = -(mulJetConstLine g f) := by
  have h := mulJetConstLine_add_right g (-f) f
  have h0 : mulJetConstLine g (0 : WienerLine ρ (JetC i lo hi)) = 0 := by
    apply norm_eq_zero.1
    exact le_antisymm ((mulJetConstLine_norm_le g 0).trans (by simp)) (norm_nonneg _)
  rw [neg_add_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma conjFlipLine_mulJetConstLine (g : JetC i lo hi) (f : WienerLine ρ (JetC i lo hi)) :
    conjFlipLine (mulJetConstLine g f) = mulJetConstLine (JetC.conjJet g) (conjFlipLine f) := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [conjFlipLine_ae_eq (mulJetConstLine g f),
    neg_ae_vol (mulJetConstLine_ae_eq g f),
    mulJetConstLine_ae_eq (JetC.conjJet g) (conjFlipLine f),
    conjFlipLine_ae_eq f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, JetC.conjJet_mulJet]

lemma negFlipLine_mulJetConstLine (g : JetC i lo hi) (f : WienerLine ρ (JetC i lo hi)) :
    negFlipLine (mulJetConstLine g f) = mulJetConstLine (JetC.negJet g) (negFlipLine f) := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [negFlipLine_ae_eq (mulJetConstLine g f),
    neg_ae_vol (mulJetConstLine_ae_eq g f),
    mulJetConstLine_ae_eq (JetC.negJet g) (negFlipLine f),
    negFlipLine_ae_eq f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, JetC.negJet_mulJet]

lemma wienerLineForget_mulJetConstLine (hρ : 0 ≤ ρ) (g : JetC i lo hi)
    (f : WienerLine ρ (JetC i lo hi)) :
    wienerLineForget hρ (mulJetConstLine g f) = mulJetConstLine g (wienerLineForget hρ f) := by
  apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
  filter_upwards [wienerLineForget_ae_eq hρ (mulJetConstLine g f),
    mulJetConstLine_ae_eq g f,
    mulJetConstLine_ae_eq g (wienerLineForget hρ f),
    wienerLineForget_ae_eq hρ f] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4]

lemma mulJetConstLine_eval_zero (hρ : 0 ≤ ρ) (g : JetC i lo hi)
    (f : WienerLine ρ (JetC i lo hi)) (x : ℝ) (y : Eset lo hi) :
    (wienerLineEval (mulJetConstLine g f) x).val 0 y =
      g.val 0 y * (wienerLineEval f x).val 0 y := by
  let ev0 : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 y
  have hint_fn : ∀ (h : WienerLine ρ (JetC i lo hi)),
      Integrable (fun ξ : ℝ => Complex.exp (↑(2 * π * x * ξ) * I) • (h : ℝ → JetC i lo hi) ξ) volume := by
    intro h
    obtain ⟨hm, hi'⟩ := wienerLine_integrable_weight h
    refine hi'.mono'
      (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable).smul hm)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
  have hL : (wienerLineEval (mulJetConstLine g f) x).val 0 y =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) *
        ((mulJetConstLine g f : ℝ → JetC i lo hi) ξ).val 0 y := by
    change ev0 (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • (mulJetConstLine g f : ℝ → JetC i lo hi) ξ) = _
    rw [← ev0.integral_comp_comm (hint_fn _)]
    rfl
  have hR : (wienerLineEval f x).val 0 y =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) * (f ξ).val 0 y := by
    change ev0 (∫ ξ : ℝ, Complex.exp (↑(2 * π * x * ξ) * I) • (f ξ)) = _
    rw [← ev0.integral_comp_comm (hint_fn f)]
    rfl
  rw [hL, hR, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mulJetConstLine_ae_eq g f] with ξ hξ
  rw [hξ]
  have h0 : (JetC.mulJet g (f ξ)).val 0 y = g.val 0 y * (f ξ).val 0 y := by
    change (∑ j : Fin 1, ((Nat.choose 0 j.1 : ℝ) : ℂ) *
      (g.val ⟨j.1, by omega⟩ y * (f ξ).val ⟨0 - j.1, by omega⟩ y)) = _
    simp
  rw [h0]; ring

/-- Joint continuity of `(g, f) ↦ mulJetConstLine g f`. -/
lemma mulJetConstLine_continuous :
    Continuous (fun p : JetC i lo hi × WienerLine ρ (JetC i lo hi) => mulJetConstLine p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨g₀, f₀⟩ ε hε
  set M : ℝ := ‖g₀‖ + ‖f₀‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), by positivity, ?_⟩
  rintro ⟨g, f⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hg_lt : ‖g - g₀‖ < min 1 (ε / (2 * M)) := by simpa [dist_eq_norm] using hdist.1
  have hf_lt : ‖f - f₀‖ < min 1 (ε / (2 * M)) := by simpa [dist_eq_norm] using hdist.2
  have hg_bd : ‖g‖ ≤ ‖g₀‖ + 1 := by
    have h1 : ‖g - g₀‖ ≤ 1 := (hg_lt.trans_le (min_le_left _ _)).le
    linarith [norm_sub_norm_le g g₀]
  have hsplit : mulJetConstLine g f - mulJetConstLine g₀ f₀ =
      mulJetConstLine g (f - f₀) + mulJetConstLine (g - g₀) f₀ := by
    rw [mulJetConstLine_sub_right, mulJetConstLine_sub_left]; abel
  rw [dist_eq_norm, hsplit]
  have h1 : ‖mulJetConstLine g (f - f₀)‖ < ε / 2 :=
    (mulJetConstLine_norm_le _ _).trans_lt (by
      have hf' : ‖f - f₀‖ < ε / (2 * M) := hf_lt.trans_le (min_le_right _ _)
      calc ‖g‖ * ‖f - f₀‖ ≤ M * ‖f - f₀‖ := by gcongr; dsimp [M]; linarith [norm_nonneg f₀]
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hf' hM
        _ = ε / 2 := by field_simp [hM.ne'])
  have h2 : ‖mulJetConstLine (g - g₀) f₀‖ < ε / 2 :=
    (mulJetConstLine_norm_le _ _).trans_lt (by
      have hg' : ‖g - g₀‖ < ε / (2 * M) := hg_lt.trans_le (min_le_right _ _)
      calc ‖g - g₀‖ * ‖f₀‖ ≤ ‖g - g₀‖ * M := by gcongr; dsimp [M]; linarith [norm_nonneg g₀]
        _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hg' hM
        _ = ε / 2 := by field_simp [hM.ne'])
  linarith [norm_add_le (mulJetConstLine g (f - f₀)) (mulJetConstLine (g - g₀) f₀)]

/-- Joint continuity of `wienerLineConv hρ`. -/
lemma wienerLineConv_continuous (hρ : 0 ≤ ρ) :
    Continuous (fun p : WienerLine ρ (JetC i lo hi) × WienerLine ρ (JetC i lo hi) =>
      wienerLineConv hρ p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨f₀, g₀⟩ ε hε
  set M : ℝ := ‖f₀‖ + ‖g₀‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), by positivity, ?_⟩
  rintro ⟨f, g⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hf_lt : ‖f - f₀‖ < min 1 (ε / (2 * M)) := by simpa [dist_eq_norm] using hdist.1
  have hg_lt : ‖g - g₀‖ < min 1 (ε / (2 * M)) := by simpa [dist_eq_norm] using hdist.2
  have hf_bd : ‖f‖ ≤ ‖f₀‖ + 1 := by
    have h1 : ‖f - f₀‖ ≤ 1 := (hf_lt.trans_le (min_le_left _ _)).le
    linarith [norm_sub_norm_le f f₀]
  have hsplit : wienerLineConv hρ f g - wienerLineConv hρ f₀ g₀ =
      wienerLineConv hρ f (g - g₀) + wienerLineConv hρ (f - f₀) g₀ := by
    rw [wienerLineConv_sub_right, wienerLineConv_sub_left]; abel
  rw [dist_eq_norm, hsplit]
  have h1 : ‖wienerLineConv hρ f (g - g₀)‖ < ε / 2 :=
    (wienerLineConv_norm_le hρ _ _).trans_lt (by
      have hg' : ‖g - g₀‖ < ε / (2 * M) := hg_lt.trans_le (min_le_right _ _)
      calc ‖f‖ * ‖g - g₀‖ ≤ M * ‖g - g₀‖ := by gcongr; dsimp [M]; linarith [norm_nonneg g₀]
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hg' hM
        _ = ε / 2 := by field_simp [hM.ne'])
  have h2 : ‖wienerLineConv hρ (f - f₀) g₀‖ < ε / 2 :=
    (wienerLineConv_norm_le hρ _ _).trans_lt (by
      have hf' : ‖f - f₀‖ < ε / (2 * M) := hf_lt.trans_le (min_le_right _ _)
      calc ‖f - f₀‖ * ‖g₀‖ ≤ ‖f - f₀‖ * M := by gcongr; dsimp [M]; linarith [norm_nonneg f₀]
        _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hf' hM
        _ = ε / 2 := by field_simp [hM.ne'])
  linarith [norm_add_le (wienerLineConv hρ f (g - g₀)) (wienerLineConv hρ (f - f₀) g₀)]

lemma powConvLine_continuous (hρ : 0 ≤ ρ) (n : ℕ) :
    Continuous (fun p : WienerLine ρ (JetC i lo hi) × WienerLine ρ (JetC i lo hi) =>
      powConvLine hρ p.1 p.2 n) := by
  induction n with
  | zero => exact continuous_fst
  | succ k ih =>
    simp only [powConvLine]
    exact cont_uncurry2 (F := wienerLineConv hρ) (wienerLineConv_continuous hρ) ih continuous_snd

end LineDiffAndMul

/-! ### 3. Line potential series `potTermLine` and `potOpLine` -/

section LinePotential

variable {i : ℕ} {lo hi ρ : ℝ}

/-- Integration rectangle `[-d, d] × [-2hi, 2hi]` for the cut-off potential operator. -/
def potRect (d hi : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-d) d ×ˢ Set.Icc (-2 * hi) (2 * hi)

lemma measurableSet_potRect (d hi : ℝ) : MeasurableSet (potRect d hi) :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Degree-`n` integrand for `potTermLine` in `WienerLine ρ (JetC i lo hi)`. -/
def potIntegrandLine (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (d Λ lam : ℝ) (n : ℕ)
    (F Z : WienerLine ρ (JetC i lo hi)) (q : ℝ × ℝ) : WienerLine ρ (JetC i lo hi) :=
  (-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * Legendre.K1 n q) •
    mulJetConstLine (profJet i lo hi p hp q.2)
      (powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F) (diffLine hlo hlt Λ lam q.1 q.2 Z) n)

/-- Degree-`n` term `potTermLine` of the slow potential series on `WienerLine`. -/
def potTermLine (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (d Λ lam : ℝ) (n : ℕ)
    (F Z : WienerLine ρ (JetC i lo hi)) : WienerLine ρ (JetC i lo hi) :=
  ∫ q in potRect d hi, potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q

/-- Full slow potential operator `potOpLine F Z = ∑' n, potTermLine n F Z` on `WienerLine`. -/
def potOpLine (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (d Λ lam : ℝ)
    (F Z : WienerLine ρ (JetC i lo hi)) : WienerLine ρ (JetC i lo hi) :=
  ∑' n : ℕ, potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z

private lemma profJet_norm_bounded_Icc {i : ℕ} {lo hi : ℝ} (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hhi : 0 < hi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C := by
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith : -2 * hi ≤ 2 * hi))
    (profJet_continuous (i := i) (lo := lo) (hi := hi) p hp).norm.continuousOn
  exact ⟨‖profJet i lo hi p hp s₀‖, norm_nonneg _, fun s hs => hmax hs⟩

private lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α}
    (hf : ∀ j ∈ s, ContinuousOn (f j) t) :
    ContinuousOn (fun x => ∑ j ∈ s, f j x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have heq : (fun x => ∑ j ∈ insert a s, f j x) = fun x => f a x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Continuity of `Legendre.K1 n` on `ℝ × ℝ \ {(0, 0)}`. -/
lemma continuousOn_K1_compl_zero (n : ℕ) :
    ContinuousOn (Legendre.K1 n) ({(0 : ℝ × ℝ)}ᶜ) := by
  have hrad_cont : Continuous Legendre.rad :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hrad_ne : ∀ z ∈ ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)), Legendre.rad z ≠ 0 := fun z hz =>
    (Legendre.rad_pos hz).ne'
  have hunit : ContinuousOn Legendre.unitDir ({(0 : ℝ × ℝ)}ᶜ) := by
    unfold Legendre.unitDir
    refine ContinuousOn.div ?_ (Complex.continuous_ofReal.comp hrad_cont).continuousOn
      (fun z hz => Complex.ofReal_ne_zero.2 (hrad_ne z hz))
    exact ((Complex.continuous_ofReal.comp continuous_snd.neg).add
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousOn
  have hLpoly : ContinuousOn (Legendre.Lpoly n) ({(0 : ℝ × ℝ)}ᶜ) := by
    unfold Legendre.Lpoly
    refine continuousOn_finset_sum' _ fun j _ => ?_
    refine continuousOn_const.mul ?_
    exact Complex.continuous_re.comp_continuousOn
      ((hunit.pow j).mul ((Complex.continuous_conj.comp_continuousOn hunit).pow (n - j)))
  unfold Legendre.K1
  exact ((hrad_cont.continuousOn.inv₀ hrad_ne).pow (n + 1)).mul hLpoly

lemma volume_singleton_prod_zero : volume ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) = 0 := by
  have heq : ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ)) = ({(0 : ℝ)} : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ) := by
    ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

lemma ae_ne_zero_prod : ∀ᵐ q : ℝ × ℝ ∂volume, q ≠ (0, 0) := by
  have h1 : ({q : ℝ × ℝ | q ≠ (0, 0)} : Set (ℝ × ℝ))ᶜ = {(0, 0)} := by ext q; simp
  rw [ae_iff]
  change volume ({q : ℝ × ℝ | ¬ q ≠ (0, 0)}) = 0
  have h2 : ({q : ℝ × ℝ | ¬ q ≠ (0, 0)} : Set (ℝ × ℝ)) = {(0, 0)} := by ext q; simp
  rw [h2]
  exact volume_singleton_prod_zero

lemma aemeas_K1 (n : ℕ) : AEStronglyMeasurable (Legendre.K1 n) volume := by
  have hopen : IsOpen ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) := isClosed_singleton.isOpen_compl
  have h1 : AEStronglyMeasurable (Legendre.K1 n) (volume.restrict ({(0 : ℝ × ℝ)}ᶜ)) :=
    (continuousOn_K1_compl_zero n).aestronglyMeasurable hopen.measurableSet
  have huniv : ({(0 : ℝ × ℝ)}ᶜ : Set (ℝ × ℝ)) =ᵐ[volume] (Set.univ : Set (ℝ × ℝ)) :=
    ae_eq_univ.2 (by rw [compl_compl]; exact volume_singleton_prod_zero)
  rwa [Measure.restrict_congr_set huniv, Measure.restrict_univ] at h1

lemma potIntegrandLine_aestronglyMeasurable (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (d Λ lam : ℝ) (n : ℕ)
    (F Z : WienerLine ρ (JetC i lo hi)) :
    AEStronglyMeasurable (potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z) volume := by
  unfold potIntegrandLine
  have hsc : AEStronglyMeasurable (fun q : ℝ × ℝ =>
      -(1 / (2 * π)) * ϱ.toFun (q.1 / d) * Legendre.K1 n q) volume :=
    ((continuous_const.mul ((ϱ.smooth.continuous).comp
      (continuous_fst.div_const d))).aestronglyMeasurable).mul (aemeas_K1 n)
  have hvec : Continuous (fun q : ℝ × ℝ =>
      mulJetConstLine (profJet i lo hi p hp q.2)
        (powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F)
          (diffLine hlo hlt Λ lam q.1 q.2 Z) n)) := by
    have hprof : Continuous (fun q : ℝ × ℝ => profJet i lo hi p hp q.2) :=
      (profJet_continuous p hp).comp continuous_snd
    have hdF : Continuous (fun q : ℝ × ℝ => diffLine hlo hlt Λ lam q.1 q.2 F) :=
      cont_uncurry3 (F := fun l r s => diffLine hlo hlt Λ l r s F)
        (diffLine_continuous_params hlo hlt Λ F) continuous_const continuous_fst continuous_snd
    have hdZ : Continuous (fun q : ℝ × ℝ => diffLine hlo hlt Λ lam q.1 q.2 Z) :=
      cont_uncurry3 (F := fun l r s => diffLine hlo hlt Λ l r s Z)
        (diffLine_continuous_params hlo hlt Λ Z) continuous_const continuous_fst continuous_snd
    have hpow : Continuous (fun q : ℝ × ℝ =>
        powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F) (diffLine hlo hlt Λ lam q.1 q.2 Z) n) :=
      cont_uncurry2 (F := fun a b => powConvLine hρ a b n) (powConvLine_continuous hρ n) hdF hdZ
    exact cont_uncurry2 (F := mulJetConstLine) mulJetConstLine_continuous hprof hpow
  exact hsc.smul hvec.aestronglyMeasurable

lemma potIntegrandLine_norm_le (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    (d Λ lam : ℝ) (n : ℕ) (F Z : WienerLine ρ (JetC i lo hi))
    {q : ℝ × ℝ} (hq_rect : q ∈ potRect d hi) (hq_nz : q ≠ (0, 0)) :
    ‖potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q‖ ≤
      (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) *
        (diffLineFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n *
        (Legendre.rad q)⁻¹ := by
  unfold potIntegrandLine
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)),
    abs_of_nonneg (ϱ.range _).1]
  have hϱ1 : ϱ.toFun (q.1 / d) ≤ 1 := (ϱ.range _).2
  have hprof : ‖profJet i lo hi p hp q.2‖ ≤ C_p := hCp q.2 hq_rect.2
  set M := diffLineFactor i hlo hlt Λ lam
  have hM : 0 ≤ M := (diffLineFactor_pos i hlo hlt Λ lam).le
  set u := min 1 (Legendre.rad q)
  have hu0 : 0 ≤ u := le_min zero_le_one (Legendre.rad_nonneg q)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hpow := powConvLine_smallTop_norm_le hi1 hρ hu0 hu1
    (mul_nonneg hM (norm_nonneg F)) (mul_nonneg hM (norm_nonneg Z))
    ((wienerLineSmallNorm_diffLine_le hlo hlt Λ lam q.1 q.2 F).trans_eq (mul_assoc _ _ _))
    (wienerLineTopNorm_diffLine_le hlo hlt Λ lam q.1 q.2 F)
    ((wienerLineSmallNorm_diffLine_le hlo hlt Λ lam q.1 q.2 Z).trans_eq (mul_assoc _ _ _))
    (wienerLineTopNorm_diffLine_le hlo hlt Λ lam q.1 q.2 Z) n
  have hmul : ‖mulJetConstLine (profJet i lo hi p hp q.2)
      (powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F) (diffLine hlo hlt Λ lam q.1 q.2 Z) n)‖ ≤
      C_p * ((2 * (n : ℝ) + 2) * u ^ n * (M * ‖F‖) * (M * ‖Z‖) ^ n) :=
    (mulJetConstLine_norm_le _ _).trans (mul_le_mul hprof hpow (norm_nonneg _) hCp_nn)
  have hK1 : |Legendre.K1 n q| * u ^ n ≤ (Legendre.rad q)⁻¹ :=
    abs_K1_mul_min_rad_pow_le n hq_nz
  calc (1 / (2 * π)) * ϱ.toFun (q.1 / d) * |Legendre.K1 n q| *
        ‖mulJetConstLine (profJet i lo hi p hp q.2)
          (powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F) (diffLine hlo hlt Λ lam q.1 q.2 Z) n)‖
      ≤ (1 / (2 * π)) * 1 * |Legendre.K1 n q| *
          (C_p * ((2 * (n : ℝ) + 2) * u ^ n * (M * ‖F‖) * (M * ‖Z‖) ^ n)) := by
        gcongr
    _ = (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n *
          (|Legendre.K1 n q| * u ^ n) := by
        rw [mul_pow, pow_succ]; ring
    _ ≤ (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n *
          (Legendre.rad q)⁻¹ := by
        gcongr

lemma potIntegrandLine_integrableOn (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ) (n : ℕ)
    (F Z : WienerLine ρ (JetC i lo hi)) :
    IntegrableOn (potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z) (potRect d hi) volume := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hrad := (integrableOn_inv_rad_rect hd hhi).1
  set K : ℝ := (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) *
    (diffLineFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n
  refine (hrad.const_mul K).mono'
    (potIntegrandLine_aestronglyMeasurable hlo hlt hρ ϱ p hp d Λ lam n F Z).restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
    ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
  exact (potIntegrandLine_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp d Λ lam n F Z hq_rect hq_nz).trans
    (by dsimp [K]; ring_nf; exact le_rfl)

/-- Norm bound for `potTermLine n`. -/
lemma potTermLine_norm_le (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ) (n : ℕ)
    (F Z : WienerLine ρ (JetC i lo hi)) :
    ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z‖ ≤
      ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
        (2 * (n : ℝ) + 2) * (diffLineFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨hrad_int, hrad_le⟩ := integrableOn_inv_rad_rect hd hhi
  set K : ℝ := (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) *
    (diffLineFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n
  have hK_nn : 0 ≤ K := by
    have := (diffLineFactor_pos i hlo hlt Λ lam).le; positivity
  unfold potTermLine
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle_int : (∫ q in potRect d hi, ‖potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q‖) ≤
      ∫ q in potRect d hi, K * (Legendre.rad q)⁻¹ := by
    refine integral_mono_ae
      (potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z).norm
      (hrad_int.const_mul K) ?_
    filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
      ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
    exact (potIntegrandLine_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp d Λ lam n F Z hq_rect hq_nz).trans
      (by dsimp [K]; ring_nf; exact le_rfl)
  refine hle_int.trans ?_
  rw [integral_const_mul]
  calc K * (∫ q in potRect d hi, (Legendre.rad q)⁻¹)
      ≤ K * ((16 * √(2 * hi) + 8 * hi) * (1 + log d)) :=
        mul_le_mul_of_nonneg_left hrad_le hK_nn
    _ = ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
          (2 * (n : ℝ) + 2) * (diffLineFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by
        dsimp only [K]; ring

/-- Lipschitz bound in `Z` for `potTermLine n`. -/
lemma potTermLine_sub_Z_norm_le (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    {d R : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ) (n : ℕ)
    (F Z₁ Z₂ : WienerLine ρ (JetC i lo hi))
    (hZ1 : ‖Z₁‖ ≤ R) (hZ2 : ‖Z₂‖ ≤ R) :
    ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z₁ -
        potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z₂‖ ≤
      ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
        (n : ℝ) * (2 * (n : ℝ) + 2) * (diffLineFactor i hlo hlt Λ lam) ^ (n + 1) *
        ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖ := by
  have hhi : 0 < hi := hlo.trans hlt
  have hR_nn : 0 ≤ R := (norm_nonneg Z₁).trans hZ1
  obtain ⟨hrad_int, hrad_le⟩ := integrableOn_inv_rad_rect hd hhi
  set M := diffLineFactor i hlo hlt Λ lam
  have hM : 0 ≤ M := (diffLineFactor_pos i hlo hlt Λ lam).le
  set K : ℝ := (1 / (2 * π)) * C_p * (n : ℝ) * (2 * (n : ℝ) + 2) *
    M ^ (n + 1) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖
  have hK_nn : 0 ≤ K := by positivity
  have hint1 := potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z₁
  have hint2 := potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z₂
  unfold potTermLine
  rw [← integral_sub hint1 hint2]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle_int : (∫ q in potRect d hi,
        ‖potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z₁ q -
          potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z₂ q‖) ≤
      ∫ q in potRect d hi, K * (Legendre.rad q)⁻¹ := by
    refine integral_mono_ae (hint1.sub hint2).norm (hrad_int.const_mul K) ?_
    filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
      ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
    unfold potIntegrandLine
    rw [← smul_sub, ← mulJetConstLine_sub_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)), abs_of_nonneg (ϱ.range _).1]
    set u := min 1 (Legendre.rad q)
    have hu0 : 0 ≤ u := le_min zero_le_one (Legendre.rad_nonneg q)
    have hu1 : u ≤ 1 := min_le_left _ _
    have hZ1s : wienerLineSmallNorm (diffLine hlo hlt Λ lam q.1 q.2 Z₁) ≤ u * (M * R) :=
      (wienerLineSmallNorm_diffLine_le hlo hlt Λ lam q.1 q.2 Z₁).trans
        (by rw [mul_assoc]; gcongr)
    have hZ1t : wienerLineTopNorm (diffLine hlo hlt Λ lam q.1 q.2 Z₁) ≤ M * R :=
      (wienerLineTopNorm_diffLine_le hlo hlt Λ lam q.1 q.2 Z₁).trans (by gcongr)
    have hZ2s : wienerLineSmallNorm (diffLine hlo hlt Λ lam q.1 q.2 Z₂) ≤ u * (M * R) :=
      (wienerLineSmallNorm_diffLine_le hlo hlt Λ lam q.1 q.2 Z₂).trans
        (by rw [mul_assoc]; gcongr)
    have hZ2t : wienerLineTopNorm (diffLine hlo hlt Λ lam q.1 q.2 Z₂) ≤ M * R :=
      (wienerLineTopNorm_diffLine_le hlo hlt Λ lam q.1 q.2 Z₂).trans (by gcongr)
    have hDs : wienerLineSmallNorm
        (diffLine hlo hlt Λ lam q.1 q.2 Z₁ - diffLine hlo hlt Λ lam q.1 q.2 Z₂) ≤
        u * (M * ‖Z₁ - Z₂‖) := by
      rw [← diffLine_sub]
      exact (wienerLineSmallNorm_diffLine_le hlo hlt Λ lam q.1 q.2 (Z₁ - Z₂)).trans
        (by rw [mul_assoc])
    have hDt : wienerLineTopNorm
        (diffLine hlo hlt Λ lam q.1 q.2 Z₁ - diffLine hlo hlt Λ lam q.1 q.2 Z₂) ≤
        M * ‖Z₁ - Z₂‖ := by
      rw [← diffLine_sub]
      exact wienerLineTopNorm_diffLine_le hlo hlt Λ lam q.1 q.2 (Z₁ - Z₂)
    have hpow := powConvLine_smallTop_lip hi1 hρ hu0 hu1
      (mul_nonneg hM (norm_nonneg F)) (mul_nonneg hM hR_nn) (mul_nonneg hM (norm_nonneg _))
      (wienerLineSmallNorm_diffLine_le hlo hlt Λ lam q.1 q.2 F |>.trans (by rw [mul_assoc]))
      (wienerLineTopNorm_diffLine_le hlo hlt Λ lam q.1 q.2 F)
      hZ1s hZ1t hZ2s hZ2t hDs hDt n
    have hmul : ‖mulJetConstLine (profJet i lo hi p hp q.2)
        (powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F) (diffLine hlo hlt Λ lam q.1 q.2 Z₁) n -
          powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F) (diffLine hlo hlt Λ lam q.1 q.2 Z₂) n)‖ ≤
        C_p * ((n : ℝ) * (2 * (n : ℝ) + 2) * u ^ n * (M * ‖F‖) * (M * R) ^ (n - 1) * (M * ‖Z₁ - Z₂‖)) :=
      (mulJetConstLine_norm_le _ _).trans (mul_le_mul (hCp q.2 hq_rect.2) hpow (norm_nonneg _) hCp_nn)
    have hK1 : |Legendre.K1 n q| * u ^ n ≤ (Legendre.rad q)⁻¹ :=
      abs_K1_mul_min_rad_pow_le n hq_nz
    have hpowM : (n : ℝ) * ((M * ‖F‖) * (M * R) ^ (n - 1) * (M * ‖Z₁ - Z₂‖)) =
        (n : ℝ) * (M ^ (n + 1) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
        ring
    calc (1 / (2 * π)) * ϱ.toFun (q.1 / d) * |Legendre.K1 n q| *
          ‖mulJetConstLine (profJet i lo hi p hp q.2)
            (powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F) (diffLine hlo hlt Λ lam q.1 q.2 Z₁) n -
              powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F) (diffLine hlo hlt Λ lam q.1 q.2 Z₂) n)‖
        ≤ (1 / (2 * π)) * 1 * |Legendre.K1 n q| *
            (C_p * ((n : ℝ) * (2 * (n : ℝ) + 2) * u ^ n * (M * ‖F‖) * (M * R) ^ (n - 1) * (M * ‖Z₁ - Z₂‖))) := by
          gcongr
          exact (ϱ.range _).2
      _ = (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) *
            ((n : ℝ) * ((M * ‖F‖) * (M * R) ^ (n - 1) * (M * ‖Z₁ - Z₂‖))) *
            (|Legendre.K1 n q| * u ^ n) := by ring
      _ = K * (|Legendre.K1 n q| * u ^ n) := by rw [hpowM]; dsimp only [K]; ring
      _ ≤ K * (Legendre.rad q)⁻¹ := by gcongr
  refine hle_int.trans ?_
  rw [integral_const_mul]
  calc K * (∫ q in potRect d hi, (Legendre.rad q)⁻¹)
      ≤ K * ((16 * √(2 * hi) + 8 * hi) * (1 + log d)) := mul_le_mul_of_nonneg_left hrad_le hK_nn
    _ = ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
          (n : ℝ) * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖ := by
        dsimp only [K]; ring

lemma potTermLine_sub_F (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ) (n : ℕ)
    (F₁ F₂ Z : WienerLine ρ (JetC i lo hi)) :
    potTermLine hlo hlt hρ ϱ p hp d Λ lam n F₁ Z -
        potTermLine hlo hlt hρ ϱ p hp d Λ lam n F₂ Z =
      potTermLine hlo hlt hρ ϱ p hp d Λ lam n (F₁ - F₂) Z := by
  have h1 := potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F₁ Z
  have h2 := potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F₂ Z
  unfold potTermLine
  rw [← integral_sub h1 h2]
  refine setIntegral_congr_fun (measurableSet_potRect d hi) fun q _ => ?_
  unfold potIntegrandLine
  rw [← smul_sub, ← mulJetConstLine_sub_right, diffLine_sub]
  have hpow_sub : powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F₁ - diffLine hlo hlt Λ lam q.1 q.2 F₂)
        (diffLine hlo hlt Λ lam q.1 q.2 Z) n =
      powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F₁) (diffLine hlo hlt Λ lam q.1 q.2 Z) n -
        powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F₂) (diffLine hlo hlt Λ lam q.1 q.2 Z) n := by
    have hadd := powConvLine_add_left hρ
      (diffLine hlo hlt Λ lam q.1 q.2 F₁ - diffLine hlo hlt Λ lam q.1 q.2 F₂)
      (diffLine hlo hlt Λ lam q.1 q.2 F₂) (diffLine hlo hlt Λ lam q.1 q.2 Z) n
    rw [sub_add_cancel] at hadd
    exact eq_sub_of_add_eq hadd.symm
  rw [hpow_sub]

/-- Summability and main norm bound for `potOpLine`. -/
theorem potOpLine_summable_and_norm_le (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    (F Z : WienerLine ρ (JetC i lo hi))
    (hZ : diffLineFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2) :
    Summable (fun n : ℕ => ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z‖) ∧
    ‖potOpLine hlo hlt hρ ϱ p hp d Λ lam F Z‖ ≤
      16 * ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
        diffLineFactor i hlo hlt Λ lam * ‖F‖ := by
  have hhi : 0 < hi := hlo.trans hlt
  set M := diffLineFactor i hlo hlt Λ lam
  set Cpot := (1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)
  have hM : 0 ≤ M := (diffLineFactor_pos i hlo hlt Λ lam).le
  have hlog : 0 ≤ log d := Real.log_nonneg hd
  have hCpot : 0 ≤ Cpot := by positivity
  obtain ⟨hser_sum, hser_le⟩ :=
    tsum_two_mul_add_two_mul_pow_le (mul_nonneg hM (norm_nonneg Z)) hZ
  have hterm : ∀ n : ℕ, ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z‖ ≤
      (Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n) := fun n => by
    have h1 := potTermLine_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam n F Z
    refine h1.trans_eq ?_
    rw [mul_pow, pow_succ]; ring
  have hnorm_sum : Summable (fun n : ℕ => ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hser_sum.mul_left _)
  refine ⟨hnorm_sum, ?_⟩
  unfold potOpLine
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  calc ∑' n : ℕ, ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z‖
      ≤ ∑' n : ℕ, (Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n) :=
        hnorm_sum.tsum_le_tsum hterm (hser_sum.mul_left _)
    _ = (Cpot * M * ‖F‖) * ∑' n : ℕ, (2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n := tsum_mul_left
    _ ≤ (Cpot * M * ‖F‖) * 16 := mul_le_mul_of_nonneg_left hser_le (by positivity)
    _ = 16 * Cpot * M * ‖F‖ := by ring

/-- Lipschitz bound in `Z` for `potOpLine`. -/
theorem potOpLine_lip_Z (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    {d R : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    (F Z₁ Z₂ : WienerLine ρ (JetC i lo hi))
    (hZ1 : ‖Z₁‖ ≤ R) (hZ2 : ‖Z₂‖ ≤ R)
    (hR : diffLineFactor i hlo hlt Λ lam * R ≤ 1 / 2) :
    ‖potOpLine hlo hlt hρ ϱ p hp d Λ lam F Z₁ -
        potOpLine hlo hlt hρ ϱ p hp d Λ lam F Z₂‖ ≤
      192 * ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
        (diffLineFactor i hlo hlt Λ lam) ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖ := by
  have hhi : 0 < hi := hlo.trans hlt
  set M := diffLineFactor i hlo hlt Λ lam
  set Cpot := (1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)
  have hM : 0 ≤ M := (diffLineFactor_pos i hlo hlt Λ lam).le
  have hR_nn : 0 ≤ R := (norm_nonneg Z₁).trans hZ1
  have hlog : 0 ≤ log d := Real.log_nonneg hd
  have hCpot : 0 ≤ Cpot := by positivity
  have hs1 := (potOpLine_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z₁
    ((mul_le_mul_of_nonneg_left hZ1 hM).trans hR)).1.of_norm
  have hs2 := (potOpLine_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z₂
    ((mul_le_mul_of_nonneg_left hZ2 hM).trans hR)).1.of_norm
  obtain ⟨hser_sum, hser_le⟩ :=
    tsum_nat_mul_two_mul_add_two_mul_pow_le (mul_nonneg hM hR_nn) hR
  have hterm : ∀ n : ℕ,
      ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z₁ -
          potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z₂‖ ≤
        (Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖) *
          ((n : ℝ) * (2 * (n : ℝ) + 2) * (M * R) ^ (n - 1)) := fun n => by
    have h1 := potTermLine_sub_Z_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam n F Z₁ Z₂ hZ1 hZ2
    refine h1.trans_eq ?_
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, mul_pow, pow_succ]
      ring
  have hdiff_sum : Summable (fun n : ℕ =>
      ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z₁ -
        potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z₂‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hser_sum.mul_left _)
  unfold potOpLine
  rw [← hs1.tsum_sub hs2]
  refine (norm_tsum_le_tsum_norm hdiff_sum).trans ?_
  calc ∑' n : ℕ, ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z₁ -
          potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z₂‖
      ≤ ∑' n : ℕ, (Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖) *
          ((n : ℝ) * (2 * (n : ℝ) + 2) * (M * R) ^ (n - 1)) :=
        hdiff_sum.tsum_le_tsum hterm (hser_sum.mul_left _)
    _ = (Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖) *
          ∑' n : ℕ, (n : ℝ) * (2 * (n : ℝ) + 2) * (M * R) ^ (n - 1) := tsum_mul_left
    _ ≤ (Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖) * 192 := mul_le_mul_of_nonneg_left hser_le (by positivity)
    _ = 192 * Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖ := by ring

/-- Linearity in `F` for `potOpLine`. -/
theorem potOpLine_sub_F (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    (F₁ F₂ Z : WienerLine ρ (JetC i lo hi))
    (hZ : diffLineFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2) :
    potOpLine hlo hlt hρ ϱ p hp d Λ lam F₁ Z -
        potOpLine hlo hlt hρ ϱ p hp d Λ lam F₂ Z =
      potOpLine hlo hlt hρ ϱ p hp d Λ lam (F₁ - F₂) Z := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hs1 := (potOpLine_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F₁ Z hZ).1.of_norm
  have hs2 := (potOpLine_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F₂ Z hZ).1.of_norm
  unfold potOpLine
  rw [← hs1.tsum_sub hs2]
  exact tsum_congr fun n => potTermLine_sub_F hi1 hlo hlt hρ ϱ p hp hd Λ lam n F₁ F₂ Z

/-- `potOpLine` preserves `IsRealLine`. -/
theorem potOpLine_isReal (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    {F Z : WienerLine ρ (JetC i lo hi)}
    (hF : IsRealLine F) (hZ : IsRealLine Z)
    (hZ_bd : diffLineFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2) :
    IsRealLine (potOpLine hlo hlt hρ ϱ p hp d Λ lam F Z) := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hs := (potOpLine_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z hZ_bd).1.of_norm
  rw [isRealLine_iff_conjFlipLine]
  unfold potOpLine
  rw [conjFlipLine.map_tsum hs]
  refine tsum_congr fun n => ?_
  unfold potTermLine
  rw [← conjFlipLine.integral_comp_comm
    (potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z)]
  refine setIntegral_congr_fun (measurableSet_potRect d hi) fun q _ => ?_
  unfold potIntegrandLine
  rw [conjFlipLine.map_smul, conjFlipLine_mulJetConstLine, profJet_conjJet,
    conjFlipLine_powConv, conjFlipLine_diffLine, conjFlipLine_diffLine,
    (isRealLine_iff_conjFlipLine F).1 hF, (isRealLine_iff_conjFlipLine Z).1 hZ]

/-- `potOpLine` produces an `IsOddLine` output when `p` is odd, `F` is even, and `Z` is odd. -/
theorem potOpLine_isOdd (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hp_odd : ∀ y, p (-y) = -p y)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    {F Z : WienerLine ρ (JetC i lo hi)}
    (hF : IsEvenLine F) (hZ : IsOddLine Z)
    (hZ_bd : diffLineFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2) :
    IsOddLine (potOpLine hlo hlt hρ ϱ p hp d Λ lam F Z) := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hs := (potOpLine_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z hZ_bd).1.of_norm
  rw [isOddLine_iff_negFlipLine]
  unfold potOpLine
  rw [negFlipLine.map_tsum hs, ← tsum_neg]
  refine tsum_congr fun n => ?_
  unfold potTermLine
  rw [← negFlipLine.integral_comp_comm
    (potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z), ← integral_neg]
  -- Change of variables `q ↦ -q` on symmetric rectangle `potRect d hi`
  have hpre : (fun q : ℝ × ℝ => -q) ⁻¹' potRect d hi = potRect d hi := by
    ext ⟨r, s⟩
    change (-r ∈ Set.Icc (-d) d ∧ -s ∈ Set.Icc (-2 * hi) (2 * hi)) ↔
      (r ∈ Set.Icc (-d) d ∧ s ∈ Set.Icc (-2 * hi) (2 * hi))
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp_prod : MeasurePreserving (fun q : ℝ × ℝ => -q)
      (volume.restrict (potRect d hi)) (volume.restrict (potRect d hi)) := by
    have hmp : MeasurePreserving (fun q : ℝ × ℝ => -q) (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
    conv_lhs => rw [← hpre]
    exact hmp.restrict_preimage (measurableSet_potRect d hi)
  have hstep : (∫ q in potRect d hi, -(potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q)) =
      ∫ q in potRect d hi, -(potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z (-q)) :=
    (hmp_prod.integral_comp (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun q => -(potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q))).symm
  rw [hstep]
  refine setIntegral_congr_fun (measurableSet_potRect d hi) fun q _ => ?_
  unfold potIntegrandLine
  have hprof_neg : (profJet i lo hi p hp q.2).negJet = -(profJet i lo hi p hp (-q.2)) := by
    have h1 := profJet_negJet (i := i) (lo := lo) (hi := hi) p hp hp_odd (-q.2)
    rwa [neg_neg] at h1
  rw [negFlipLine.map_smul, negFlipLine_mulJetConstLine,
    hprof_neg, negFlipLine_powConv,
    negFlipLine_diffLine, negFlipLine_diffLine,
    (isEvenLine_iff_negFlipLine F).1 hF, (isOddLine_iff_negFlipLine Z).1 hZ]
  -- Simplify `powConvLine _ (-a) n = (-1 : ℝ)^n • powConvLine _ a n`
  have hpow_neg : ∀ (A B : WienerLine ρ (JetC i lo hi)) (k : ℕ),
      powConvLine hρ A (-B) k = ((-1 : ℂ) ^ k) • powConvLine hρ A B k := by
    intro A B k
    induction k with
    | zero => simp [powConvLine]
    | succ m ih =>
      simp only [powConvLine]
      rw [ih, show -B = (-1 : ℂ) • B by simp, wienerLineConv_smul_left, wienerLineConv_smul_right,
        smul_smul, pow_succ, mul_comm]
  have hdiff_neg : diffLine hlo hlt Λ lam (-q.1) (-q.2) (-Z) =
      -(diffLine hlo hlt Λ lam (-q.1) (-q.2) Z) := by
    have h0 : diffLine hlo hlt Λ lam (-q.1) (-q.2) (-Z + Z) =
        diffLine hlo hlt Λ lam (-q.1) (-q.2) (-Z) + diffLine hlo hlt Λ lam (-q.1) (-q.2) Z :=
      diffLine_add hlo hlt Λ lam (-q.1) (-q.2) (-Z) Z
    have hz : diffLine hlo hlt Λ lam (-q.1) (-q.2) (0 : WienerLine ρ (JetC i lo hi)) = 0 := by
      apply norm_eq_zero.1
      exact le_antisymm ((diffLine_norm_le hlo hlt Λ lam (-q.1) (-q.2) 0).trans (by simp)) (norm_nonneg _)
    rw [neg_add_cancel, hz] at h0
    exact eq_neg_of_add_eq_zero_left h0.symm
  rw [hdiff_neg, hpow_neg]
  have hsmul_mul : ∀ (g : JetC i lo hi) (c : ℂ) (v : WienerLine ρ (JetC i lo hi)),
      mulJetConstLine g (c • v) = c • mulJetConstLine g v := by
    intro g c v
    apply Lp.ext; refine (ae_lineWeight_iff _).2 ?_
    filter_upwards [mulJetConstLine_ae_eq g (c • v), mulJetConstLine_ae_eq g v,
      (ae_lineWeight_iff _).1 (Lp.coeFn_smul c v),
      (ae_lineWeight_iff _).1 (Lp.coeFn_smul c (mulJetConstLine g v))] with ξ h1 h2 h3 h4
    rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, JetC.mulJet_smul_right]
  rw [mulJetConstLine_neg_left, hsmul_mul]
  -- Compare scalars at `q` vs `-q`
  have hϱ : ϱ.toFun ((-q).1 / d) = ϱ.toFun (q.1 / d) := by
    change ϱ.toFun (-q.1 / d) = _; rw [neg_div, ϱ.even]
  have hK : Legendre.K1 n (-q) = (-1 : ℝ) ^ n * Legendre.K1 n q := Legendre.K1_neg n q
  rw [hϱ, hK]
  set V : WienerLine ρ (JetC i lo hi) :=
    mulJetConstLine (profJet i lo hi p hp (-q.2))
      (powConvLine hρ (diffLine hlo hlt Λ lam (-q.1) (-q.2) F)
        (diffLine hlo hlt Λ lam (-q.1) (-q.2) Z) n)
  have hneg1 : ((-1 : ℂ) ^ n) • V = ((-1 : ℝ) ^ n) • V := by
    have hcast : ((-1 : ℂ) ^ n) = ((((-1 : ℝ) ^ n : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast]; rfl
  change (-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * Legendre.K1 n q) • -(((-1 : ℂ) ^ n) • V) =
    -((-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * ((-1 : ℝ) ^ n * Legendre.K1 n q)) • V)
  rw [hneg1, smul_neg, smul_smul, ← neg_smul, ← neg_smul]
  congr 1; ring

/-- `wienerLineForget hρ` commutes with `potOpLine`. -/
theorem wienerLineForget_potOpLine (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    (F Z : WienerLine ρ (JetC i lo hi))
    (hZ_bd : diffLineFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2) :
    wienerLineForget hρ (potOpLine hlo hlt hρ ϱ p hp d Λ lam F Z) =
      potOpLine hlo hlt le_rfl ϱ p hp d Λ lam
        (wienerLineForget hρ F) (wienerLineForget hρ Z) := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hs := (potOpLine_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z hZ_bd).1.of_norm
  unfold potOpLine
  rw [(wienerLineForget hρ).map_tsum hs]
  refine tsum_congr fun n => ?_
  unfold potTermLine
  change ((wienerLineForget hρ).restrictScalars ℝ)
    (∫ q in potRect d hi, potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q) = _
  rw [← ((wienerLineForget hρ).restrictScalars ℝ).integral_comp_comm
    (potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z)]
  refine setIntegral_congr_fun (measurableSet_potRect d hi) fun q _ => ?_
  unfold potIntegrandLine
  change ((wienerLineForget hρ).restrictScalars ℝ) _ = _
  rw [ContinuousLinearMap.map_smul]
  congr 1
  change wienerLineForget hρ _ = _
  rw [wienerLineForget_mulJetConstLine, wienerLineForget_powConv,
    wienerLineForget_diffLine, wienerLineForget_diffLine]

/-- Continuity of `lam ↦ potOpLine ... lam F Z` on any closed ball where `M * ‖Z‖ ≤ 1/2`. -/
theorem potOpLine_continuousOn_lam (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d Λ Lmax : ℝ} (hd : 1 ≤ d) (hLmax : 0 ≤ Lmax)
    (F Z : WienerLine ρ (JetC i lo hi))
    (hZ_bd : diffLineFactor i hlo hlt Λ Lmax * ‖Z‖ ≤ 1 / 2) :
    ContinuousOn (fun lam : ℝ => potOpLine hlo hlt hρ ϱ p hp d Λ lam F Z)
      (Set.Icc (-Lmax) Lmax) := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  set Mmax := diffLineFactor i hlo hlt Λ Lmax
  have hMmax : 0 ≤ Mmax := (diffLineFactor_pos i hlo hlt Λ Lmax).le
  have hM_le : ∀ lam ∈ Set.Icc (-Lmax) Lmax, diffLineFactor i hlo hlt Λ lam ≤ Mmax := fun lam hlam => by
    dsimp only [Mmax]
    unfold diffLineFactor
    have habs : |lam| ≤ Lmax := abs_le.2 hlam
    have hL : |Lmax| = Lmax := abs_of_nonneg hLmax
    have hC := (jetDiffConst_pos i hlo hlt).le
    rw [hL]; gcongr
  set Cpot := (1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)
  have hlog : 0 ≤ log d := Real.log_nonneg hd
  have hCpot : 0 ≤ Cpot := by positivity
  obtain ⟨hser_sum, _⟩ :=
    tsum_two_mul_add_two_mul_pow_le (mul_nonneg hMmax (norm_nonneg Z)) hZ_bd
  -- Uniform Weierstrass M-test on `Set.Icc (-Lmax) Lmax`
  let u : ℕ → ℝ := fun n => (Cpot * Mmax * ‖F‖) * ((2 * (n : ℝ) + 2) * (Mmax * ‖Z‖) ^ n)
  have hu_sum : Summable u := hser_sum.mul_left _
  have hu_bd : ∀ n : ℕ, ∀ lam ∈ Set.Icc (-Lmax) Lmax,
      ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z‖ ≤ u n := fun n lam hlam => by
    have h1 := potTermLine_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam n F Z
    have hM := hM_le lam hlam
    have hM_nn := (diffLineFactor_pos i hlo hlt Λ lam).le
    calc ‖potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z‖
        ≤ Cpot * (2 * (n : ℝ) + 2) * (diffLineFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := h1
      _ ≤ Cpot * (2 * (n : ℝ) + 2) * Mmax ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by gcongr
      _ = u n := by dsimp only [u]; rw [mul_pow, pow_succ]; ring
  have hterm_cont : ∀ n : ℕ,
      ContinuousOn (fun lam : ℝ => potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z)
        (Set.Icc (-Lmax) Lmax) := by
    intro n lam₀ hlam₀
    unfold potTermLine
    have hrad := (integrableOn_inv_rad_rect hd hhi).1
    set K : ℝ := (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) * Mmax ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n
    have hK_nn : 0 ≤ K := by positivity
    refine tendsto_integral_filter_of_dominated_convergence (fun q => K * (Legendre.rad q)⁻¹) ?_ ?_
      (hrad.const_mul K) ?_
    · exact Eventually.of_forall fun lam =>
        (potIntegrandLine_aestronglyMeasurable hlo hlt hρ ϱ p hp d Λ lam n F Z).restrict
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
        ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
      have h1 := potIntegrandLine_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp d Λ lam n F Z hq_rect hq_nz
      have hM := hM_le lam hlam
      have hM_nn := (diffLineFactor_pos i hlo hlt Λ lam).le
      have hrad_nn : 0 ≤ (Legendre.rad q)⁻¹ := inv_nonneg.2 (Legendre.rad_nonneg q)
      exact h1.trans (by dsimp only [K]; gcongr)
    · filter_upwards [ae_restrict_mem (measurableSet_potRect d hi)] with q _
      have hcont_lam : Continuous (fun lam : ℝ =>
          potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q) := by
        unfold potIntegrandLine
        have hdF : Continuous (fun lam : ℝ => diffLine hlo hlt Λ lam q.1 q.2 F) :=
          cont_uncurry3 (F := fun l r s => diffLine hlo hlt Λ l r s F)
            (diffLine_continuous_params hlo hlt Λ F) continuous_id continuous_const continuous_const
        have hdZ : Continuous (fun lam : ℝ => diffLine hlo hlt Λ lam q.1 q.2 Z) :=
          cont_uncurry3 (F := fun l r s => diffLine hlo hlt Λ l r s Z)
            (diffLine_continuous_params hlo hlt Λ Z) continuous_id continuous_const continuous_const
        have hpow : Continuous (fun lam : ℝ =>
            powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F)
              (diffLine hlo hlt Λ lam q.1 q.2 Z) n) :=
          cont_uncurry2 (F := fun a b => powConvLine hρ a b n) (powConvLine_continuous hρ n) hdF hdZ
        have hmul : Continuous (fun lam : ℝ =>
            mulJetConstLine (profJet i lo hi p hp q.2)
              (powConvLine hρ (diffLine hlo hlt Λ lam q.1 q.2 F)
                (diffLine hlo hlt Λ lam q.1 q.2 Z) n)) :=
          cont_uncurry2 (F := mulJetConstLine) mulJetConstLine_continuous continuous_const hpow
        exact hmul.const_smul (-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * Legendre.K1 n q : ℝ)
      exact (hcont_lam.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact continuousOn_tsum hterm_cont hu_sum hu_bd

/-- **Exact physical-space integral identity for `potOpLine`**:
when `F` and `Z` are real, band-limited to `|ξ| ≤ Λ`, `M * ‖Z‖ ≤ 1/2`, and `p` vanishes
outside `Eset lo hi`, the real part of `(wienerLineEval (potOpLine F Z) x).val 0 y` equals the
exact cut-off Biot–Savart difference integral over `r ∈ [-d, d]` and `y' ∈ Eset lo hi`. -/
theorem potOpLine_eval_eq_integral (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hp_supp : ∀ y' : ℝ, y' ∉ Eset lo hi → p y' = 0)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    {F Z : WienerLine ρ (JetC i lo hi)}
    (hF_supp : HasFreqSupportLine Λ F) (hZ_supp : HasFreqSupportLine Λ Z)
    (hF_real : IsRealLine F) (hZ_real : IsRealLine Z)
    (hZ_bd : diffLineFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2)
    (x : ℝ) (y : Eset lo hi) :
    ((wienerLineEval (potOpLine hlo hlt hρ ϱ p hp d Λ lam F Z) x).val 0 y).re =
      ∫ r in Set.Icc (-d) d, ∫ y' in Eset lo hi,
        (ϱ.toFun (r / d) / (2 * π *
          √(r ^ 2 + (y.1 - y' + (((wienerLineEval Z x).val 0 y).re -
            (if hy' : y' ∈ Eset lo hi then ((wienerLineEval Z (x - lam * r)).val 0 ⟨y', hy'⟩).re else 0))) ^ 2))) *
          p y' *
          ((if hy' : y' ∈ Eset lo hi then ((wienerLineEval F (x - lam * r)).val 0 ⟨y', hy'⟩).re else 0) -
            ((wienerLineEval F x).val 0 y).re) := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hs := (potOpLine_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z hZ_bd).1.of_norm
  let evC : WienerLine ρ (JetC i lo hi) →L[ℂ] ℂ := wienerLinePtCLM hρ x y
  let evR : WienerLine ρ (JetC i lo hi) →L[ℝ] ℝ := Complex.reCLM.comp (evC.restrictScalars ℝ)
  have hevR_apply : ∀ g : WienerLine ρ (JetC i lo hi), evR g = ((wienerLineEval g x).val 0 y).re :=
    fun _ => rfl
  -- Step 1: Pull `evR` inside `∑' n` and `∫ q in potRect d hi`
  change evR (potOpLine hlo hlt hρ ϱ p hp d Λ lam F Z) = _
  unfold potOpLine
  rw [evR.map_tsum hs]
  have hterm_eq : ∀ n : ℕ, evR (potTermLine hlo hlt hρ ϱ p hp d Λ lam n F Z) =
      ∫ q in potRect d hi, evR (potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q) := fun n => by
    unfold potTermLine
    rw [← evR.integral_comp_comm (potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z)]
  simp_rw [hterm_eq]
  -- Define real-valued scalar `ΔF q` and `ΔZ q`
  let ΔF : ℝ × ℝ → ℝ := fun q => ((wienerLineEval (diffLine hlo hlt Λ lam q.1 q.2 F) x).val 0 y).re
  let ΔZ : ℝ × ℝ → ℝ := fun q => ((wienerLineEval (diffLine hlo hlt Λ lam q.1 q.2 Z) x).val 0 y).re
  -- Step 2: Evaluate `evR (potIntegrandLine n q)` explicitly
  have hev_integrand : ∀ (n : ℕ) (q : ℝ × ℝ),
      evR (potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q) =
        (-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * p (y.1 - q.2) * ΔF q) *
          (Legendre.K1 n q * (ΔZ q) ^ n) := by
    intro n q
    unfold potIntegrandLine
    rw [evR.map_smul, smul_eq_mul, hevR_apply]
    rw [mulJetConstLine_eval_zero hρ, powConvLine_eval_zero hρ]
    have hp_val : (profJet i lo hi p hp q.2).val 0 y = (p (y.1 - q.2) : ℂ) := by
      rw [profJet_val]; simp
    have hF_im : ((wienerLineEval (diffLine hlo hlt Λ lam q.1 q.2 F) x).val 0 y).im = 0 := by
      have hreal : IsRealLine (diffLine hlo hlt Λ lam q.1 q.2 F) := by
        rw [isRealLine_iff_conjFlipLine, conjFlipLine_diffLine,
          (isRealLine_iff_conjFlipLine F).1 hF_real]
      exact isRealLine_eval_im_zero hρ hreal x y
    have hZ_im : ((wienerLineEval (diffLine hlo hlt Λ lam q.1 q.2 Z) x).val 0 y).im = 0 := by
      have hreal : IsRealLine (diffLine hlo hlt Λ lam q.1 q.2 Z) := by
        rw [isRealLine_iff_conjFlipLine, conjFlipLine_diffLine,
          (isRealLine_iff_conjFlipLine Z).1 hZ_real]
      exact isRealLine_eval_im_zero hρ hreal x y
    have hFc : (wienerLineEval (diffLine hlo hlt Λ lam q.1 q.2 F) x).val 0 y = (ΔF q : ℂ) :=
      Complex.ext rfl (by simp [hF_im])
    have hZc : (wienerLineEval (diffLine hlo hlt Λ lam q.1 q.2 Z) x).val 0 y = (ΔZ q : ℂ) :=
      Complex.ext rfl (by simp [hZ_im])
    rw [hp_val, hFc, hZc]
    have hcast : ((p (y.1 - q.2) : ℂ) * ((ΔF q : ℂ) * (ΔZ q : ℂ) ^ n)) =
        (((p (y.1 - q.2) * (ΔF q * (ΔZ q) ^ n) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    ring
  -- Step 3: Pointwise bounds on `|ΔZ q|` and `|ΔF q|`
  set M := diffLineFactor i hlo hlt Λ lam
  have hΔZ_le : ∀ q : ℝ × ℝ, |ΔZ q| ≤ min 1 (Legendre.rad q) * (M * ‖Z‖) := fun q => by
    have h1 : |ΔZ q| ≤ ‖(wienerLineEval (diffLine hlo hlt Λ lam q.1 q.2 Z) x).val 0 y‖ :=
      Complex.abs_re_le_norm _
    have h2 := norm_wienerLineEval_val_zero_le_smallNorm hi1 hρ
      (diffLine hlo hlt Λ lam q.1 q.2 Z) x y
    have h3 := wienerLineSmallNorm_diffLine_le hlo hlt Λ lam q.1 q.2 Z
    exact h1.trans (h2.trans (h3.trans_eq (mul_assoc _ _ _)))
  have hΔZ_lt_rad : ∀ {q : ℝ × ℝ}, q ≠ (0, 0) → |ΔZ q| < Legendre.rad q := fun {q} hq => by
    have hrad : 0 < Legendre.rad q := Legendre.rad_pos hq
    have h1 : |ΔZ q| ≤ (1 / 2 : ℝ) * Legendre.rad q :=
      (hΔZ_le q).trans (by
        calc min 1 (Legendre.rad q) * (M * ‖Z‖)
            ≤ Legendre.rad q * (1 / 2) :=
              mul_le_mul (min_le_right _ _) hZ_bd (mul_nonneg (diffLineFactor_pos i hlo hlt Λ lam).le (norm_nonneg Z)) hrad.le
          _ = (1 / 2 : ℝ) * Legendre.rad q := by ring)
    linarith
  have hΔF_le : ∀ q : ℝ × ℝ, |ΔF q| ≤ M * ‖F‖ := fun q => by
    have h1 : |ΔF q| ≤ ‖(wienerLineEval (diffLine hlo hlt Λ lam q.1 q.2 F) x).val 0 y‖ :=
      Complex.abs_re_le_norm _
    have h2 := norm_wienerLineEval_val_zero_le_smallNorm hi1 hρ
      (diffLine hlo hlt Λ lam q.1 q.2 F) x y
    have h3 := wienerLineSmallNorm_diffLine_le hlo hlt Λ lam q.1 q.2 F
    have hmin1 : min 1 (Legendre.rad q) ≤ 1 := min_le_left _ _
    have hMnn : 0 ≤ M * ‖F‖ := mul_nonneg (diffLineFactor_pos i hlo hlt Λ lam).le (norm_nonneg F)
    exact h1.trans (h2.trans (h3.trans (by
      calc min 1 (Legendre.rad q) * M * ‖F‖
          = min 1 (Legendre.rad q) * (M * ‖F‖) := by ring
        _ ≤ 1 * (M * ‖F‖) := mul_le_mul_of_nonneg_right hmin1 hMnn
        _ = M * ‖F‖ := one_mul _)))
  -- Step 4: Swap `∑' n` and `∫ q in potRect d hi` via `MeasureTheory.integral_tsum`
  let fn : ℕ → ℝ × ℝ → ℝ := fun n q => evR (potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q)
  have hfn_meas : ∀ n : ℕ, AEStronglyMeasurable (fn n) (volume.restrict (potRect d hi)) := fun n =>
    evR.continuous.comp_aestronglyMeasurable
      (potIntegrandLine_aestronglyMeasurable hlo hlt hρ ϱ p hp d Λ lam n F Z).restrict
  have hfn_lintegral : (∑' n : ℕ, ∫⁻ q in potRect d hi, ‖fn n q‖ₑ) ≠ ⊤ := by
    obtain ⟨hrad_int, hrad_le⟩ := integrableOn_inv_rad_rect hd hhi
    set Cpot := (1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)
    have hMnn : 0 ≤ M := (diffLineFactor_pos i hlo hlt Λ lam).le
    have hlog : 0 ≤ log d := Real.log_nonneg hd
    have hCpot : 0 ≤ Cpot := by positivity
    obtain ⟨hser_sum, _⟩ := tsum_two_mul_add_two_mul_pow_le (mul_nonneg hMnn (norm_nonneg Z)) hZ_bd
    have hbound_n : ∀ n : ℕ, (∫⁻ q in potRect d hi, ‖fn n q‖ₑ) ≤
        ENNReal.ofReal ((‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n)) := by
      intro n
      have hint_n := (potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z).norm
      have hfn_int : Integrable (fun q => ‖fn n q‖) (volume.restrict (potRect d hi)) :=
        (evR.integrable_comp (potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z)).norm
      rw [← ofReal_integral_norm_eq_lintegral_eNorm
        (evR.integrable_comp (potIntegrandLine_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (∫ q in potRect d hi, ‖fn n q‖) ≤
          ‖evR‖ * ∫ q in potRect d hi, ‖potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q‖ := by
        rw [← integral_const_mul]
        exact integral_mono hfn_int (hint_n.const_mul ‖evR‖) fun q => evR.le_opNorm _
      have h2 : (∫ q in potRect d hi, ‖potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q‖) ≤
          Cpot * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by
        set K := (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n
        have hK_nn : 0 ≤ K := by positivity
        have hmono : (∫ q in potRect d hi, ‖potIntegrandLine hlo hlt hρ ϱ p hp d Λ lam n F Z q‖) ≤
            ∫ q in potRect d hi, K * (Legendre.rad q)⁻¹ := by
          refine integral_mono_ae hint_n (hrad_int.const_mul K) ?_
          filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
            ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
          exact (potIntegrandLine_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp d Λ lam n F Z hq_rect hq_nz).trans
            (by dsimp [K, M]; ring_nf; exact le_rfl)
        refine hmono.trans ?_
        rw [integral_const_mul]
        calc K * (∫ q in potRect d hi, (Legendre.rad q)⁻¹)
            ≤ K * ((16 * √(2 * hi) + 8 * hi) * (1 + log d)) :=
              mul_le_mul_of_nonneg_left hrad_le hK_nn
          _ = Cpot * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by
              dsimp only [K, Cpot]; ring
      calc (∫ q in potRect d hi, ‖fn n q‖)
          ≤ ‖evR‖ * (Cpot * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = (‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n) := by
            rw [mul_pow, pow_succ]; ring
    have hsum_real : Summable (fun n : ℕ =>
        (‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n)) :=
      hser_sum.mul_left _
    have hlt_top : (∑' n : ℕ, ∫⁻ q in potRect d hi, ‖fn n q‖ₑ) < ⊤ := by
      calc (∑' n : ℕ, ∫⁻ q in potRect d hi, ‖fn n q‖ₑ)
          ≤ ∑' n : ℕ, ENNReal.ofReal ((‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n)) :=
            tsum_le_tsum hbound_n
        _ = ENNReal.ofReal (∑' n : ℕ, (‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact hlt_top.ne
  rw [← integral_tsum hfn_meas hfn_lintegral]
  -- Step 5: Evaluate `∑' n, fn n q` via `Legendre.hasSum_inv_sqrt_add`
  let G : ℝ × ℝ → ℝ := fun q =>
    (ϱ.toFun (q.1 / d) / (2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2))) * p (y.1 - q.2) * (-ΔF q)
  have hsum_eq_G : ∀ᵐ q ∂(volume.restrict (potRect d hi)), (∑' n : ℕ, fn n q) = G q := by
    filter_upwards [ae_restrict_of_ae ae_ne_zero_prod] with q hq
    simp_rw [fn, hev_integrand]
    rw [tsum_mul_left, (Legendre.hasSum_inv_sqrt_add hq (hΔZ_lt_rad hq)).tsum_eq]
    dsimp only [G]
    ring
  rw [integral_congr_ae hsum_eq_G]
  -- Step 6: `G` is integrable on `potRect d hi`, so Fubini splits `∫ q in potRect d hi`
  have hG_int : IntegrableOn G (potRect d hi) volume := by
    have hG_meas : AEStronglyMeasurable G (volume.restrict (potRect d hi)) :=
      (AEStronglyMeasurable.tsum (fun n => hfn_meas n)).congr hsum_eq_G
    obtain ⟨hrad_int, _⟩ := integrableOn_inv_rad_rect hd hhi
    -- On `potRect d hi`, `|p(y.1 - q.2)| ≤ C_p` and `|ΔZ q| ≤ (1/2) rad q`, so `√(r² + (s+ΔZ)²) ≥ (1/2) rad q`!
    have hMp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), |p (y.1 - s)| ≤ C_p := fun s hs => by
      have h1 : |p (y.1 - s)| = ‖(profJet i lo hi p hp s).val 0 y‖ := by
        rw [profJet_val]; simp [Complex.norm_real]
      rw [h1]
      have h2 : ‖(profJet i lo hi p hp s).val 0 y‖ ≤ ‖profJet i lo hi p hp s‖ := by
        simpa using JetC.apply_norm_le (profJet i lo hi p hp s) 0 y
      exact h2.trans (hCp s hs)
    set KG : ℝ := (1 / π) * C_p * (M * ‖F‖)
    refine (hrad_int.const_mul KG).mono' hG_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
      ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div,
      abs_of_nonneg (ϱ.range _).1,
      abs_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (Real.sqrt_nonneg _))]
    have hrad_pos : 0 < Legendre.rad q := Legendre.rad_pos hq_nz
    have hΔZ_half : |ΔZ q| ≤ (1 / 2 : ℝ) * Legendre.rad q :=
      (hΔZ_le q).trans (by
        calc min 1 (Legendre.rad q) * (M * ‖Z‖)
            ≤ Legendre.rad q * (1 / 2) :=
              mul_le_mul (min_le_right _ _) hZ_bd
                (mul_nonneg (diffLineFactor_pos i hlo hlt Λ lam).le (norm_nonneg Z)) hrad_pos.le
          _ = (1 / 2 : ℝ) * Legendre.rad q := by ring)
    have hsqrt_ge : (1 / 2 : ℝ) * Legendre.rad q ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) := by
      have hsq : ((1 / 2 : ℝ) * Legendre.rad q) ^ 2 ≤ q.1 ^ 2 + (q.2 + ΔZ q) ^ 2 := by
        have hrad2 : (Legendre.rad q) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
        have hq2_le : |q.2| ≤ Legendre.rad q := by
          rw [Legendre.rad, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])
        have hcross : -(2 * |q.2| * |ΔZ q|) ≤ 2 * q.2 * ΔZ q := by
          have := neg_abs_le (2 * q.2 * ΔZ q)
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
          exact this
        have h1 : |q.2| * |ΔZ q| ≤ (1 / 2 : ℝ) * (Legendre.rad q) ^ 2 := by
          have := mul_le_mul hq2_le hΔZ_half (abs_nonneg _) hrad_pos.le
          linarith
        -- Actually `√(q.1² + (q.2 + ΔZ)²) ≥ rad q - |ΔZ| ≥ (1/2) rad q` by triangle inequality!
        have htri : Legendre.rad q ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) + |ΔZ q| := by
          have hsq' : (Legendre.rad q) ^ 2 ≤ (√(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) + |ΔZ q|) ^ 2 := by
            have hnn : 0 ≤ q.1 ^ 2 + (q.2 + ΔZ q) ^ 2 := by positivity
            have hq2' : |q.2 + ΔZ q| ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])
            have hcross' : -2 * (q.2 + ΔZ q) * ΔZ q ≤ 2 * |q.2 + ΔZ q| * |ΔZ q| := by
              have hle := neg_abs_le (2 * (q.2 + ΔZ q) * ΔZ q)
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
              linarith
            rw [add_sq, Real.sq_sqrt hnn, sq_abs, hrad2]
            have hmul_le : |q.2 + ΔZ q| * |ΔZ q| ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) * |ΔZ q| :=
              mul_le_mul_of_nonneg_right hq2' (abs_nonneg _)
            nlinarith
          have hnonneg : 0 ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) + |ΔZ q| := by positivity
          nlinarith [sq_nonneg (Legendre.rad q - (√(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) + |ΔZ q|))]
        have hle_half : (1 / 2 : ℝ) * Legendre.rad q ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) := by linarith
        nlinarith [hrad_pos]
      exact Real.le_sqrt_of_sq_le hsq
    have hinv_le : (2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2))⁻¹ ≤ (1 / π) * (Legendre.rad q)⁻¹ := by
      have hpos : 0 < π * Legendre.rad q := by positivity
      have hden : π * Legendre.rad q ≤ 2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : (0 : ℝ) ≤ 2 * π)
        linarith
      calc (2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2))⁻¹
          ≤ (π * Legendre.rad q)⁻¹ := inv_anti₀ hpos hden
        _ = (1 / π) * (Legendre.rad q)⁻¹ := by rw [mul_inv, one_div]
    calc ϱ.toFun (q.1 / d) / (2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2)) * |p (y.1 - q.2)| * |ΔF q|
        ≤ 1 * ((1 / π) * (Legendre.rad q)⁻¹) * C_p * (M * ‖F‖) := by
          rw [div_eq_mul_inv]
          gcongr
          · exact (ϱ.range _).2
          · exact hMp q.2 hq_rect.2
          · exact hΔF_le q
      _ = KG * (Legendre.rad q)⁻¹ := by dsimp only [KG]; ring
  rw [potRect, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod G
    (by rwa [← Measure.volume_eq_prod])]
  -- Step 7: Inner substitution `y' = y.1 - s` and restriction to `Eset lo hi`
  refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
  let φEquiv : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft y.1)
  have hφ_eq : ∀ s : ℝ, φEquiv s = y.1 - s := fun s => by
    change y.1 + (-s) = y.1 - s; ring
  have hmp_s : MeasurePreserving φEquiv (volume.restrict (Set.Icc (-2 * hi) (2 * hi)))
      (volume.restrict (Set.Icc (y.1 - 2 * hi) (y.1 + 2 * hi))) := by
    have hmp0 : MeasurePreserving φEquiv volume volume :=
      (measurePreserving_add_left volume y.1).comp (Measure.measurePreserving_neg volume)
    have hpre : φEquiv ⁻¹' Set.Icc (y.1 - 2 * hi) (y.1 + 2 * hi) = Set.Icc (-2 * hi) (2 * hi) := by
      ext s; simp only [Set.mem_preimage, Set.mem_Icc, hφ_eq]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact hmp0.restrict_preimage measurableSet_Icc
  let H : ℝ → ℝ := fun y' =>
    (ϱ.toFun (r / d) / (2 * π *
      √(r ^ 2 + (y.1 - y' + (((wienerLineEval Z x).val 0 y).re -
        (if hy' : y' ∈ Eset lo hi then ((wienerLineEval Z (x - lam * r)).val 0 ⟨y', hy'⟩).re else 0))) ^ 2))) *
      p y' *
      ((if hy' : y' ∈ Eset lo hi then ((wienerLineEval F (x - lam * r)).val 0 ⟨y', hy'⟩).re else 0) -
        ((wienerLineEval F x).val 0 y).re)
  have hG_eq_H : ∀ s : ℝ, G (r, s) = H (φEquiv s) := fun s => by
    dsimp only [G, H]
    rw [hφ_eq]
    by_cases hys : y.1 - s ∈ Eset lo hi
    · have hsub_s : y.1 - (y.1 - s) = s := by ring
      have hZ_eq : ΔZ (r, s) = ((wienerLineEval Z x).val 0 y).re -
          ((wienerLineEval Z (x - lam * r)).val 0 ⟨y.1 - s, hys⟩).re := by
        dsimp only [ΔZ]
        rw [diffLine_eval_zero hlo hlt hρ hZ_supp x y hys, Complex.sub_re]
      have hF_eq : -(ΔF (r, s)) = ((wienerLineEval F (x - lam * r)).val 0 ⟨y.1 - s, hys⟩).re -
          ((wienerLineEval F x).val 0 y).re := by
        dsimp only [ΔF]
        rw [diffLine_eval_zero hlo hlt hρ hF_supp x y hys, Complex.sub_re]; ring
      simp only [hys, ↓reduceDIte]
      rw [hsub_s, hZ_eq, hF_eq]
    · simp [hp_supp (y.1 - s) hys]
  simp_rw [hG_eq_H]
  rw [hmp_s.integral_comp φEquiv.measurableEmbedding H]
  -- Restrict from `Icc (y.1 - 2 * hi) (y.1 + 2 * hi)` to `Eset lo hi` (since `H = 0` off `Eset lo hi`)
  have hE_sub : Eset lo hi ⊆ Set.Icc (y.1 - 2 * hi) (y.1 + 2 * hi) := by
    intro y' hy'
    have hy_abs : |y.1| ≤ hi := y.2.2
    have hy'_abs : |y'| ≤ hi := hy'.2
    rw [abs_le] at hy_abs hy'_abs
    exact ⟨by linarith, by linarith⟩
  exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_Icc.nullMeasurableSet hE_sub
    (ae_of_all _ fun y' hy' => by
      dsimp only [H]; simp [hp_supp y' hy'.2])

end LinePotential

/-! ### 4. Periodic difference, constant-jet multiplication, and potential series on `WienerPer` -/

section PerPotential

variable {i N : ℕ} {lo hi ρ : ℝ}

/-- Norm factor `C_d * max 1 (|lam| * max 0 Λ)` for `diffPer` (no `2π` factor on `WienerPer`). -/
def diffPerFactor (i : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (Λ lam : ℝ) : ℝ :=
  jetDiffConst i hlo hlt * max 1 (|lam| * max 0 Λ)

lemma diffPerFactor_pos (i : ℕ) {lo hi : ℝ} (hlo : 0 < lo) (hlt : lo < hi) (Λ lam : ℝ) :
    0 < diffPerFactor i hlo hlt Λ lam :=
  mul_pos (jetDiffConst_pos i hlo hlt) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- Pointwise mode-side difference function `diffPerFun` truncated to `|k / N| ≤ Λ`. -/
def diffPerFun (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a : WienerPer N ρ (JetC i lo hi)) (k : ℤ) : JetC i lo hi :=
  if |(k : ℝ) / (N : ℝ)| ≤ Λ then jetDiff hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k) else 0

private lemma max_one_lam_kN_le {Λ lam : ℝ} {k : ℤ} {N : ℕ} (hk : |(k : ℝ) / (N : ℝ)| ≤ Λ) :
    max 1 |lam * (k : ℝ) / (N : ℝ)| ≤ max 1 (|lam| * max 0 Λ) := by
  refine max_le_max_left 1 ?_
  rw [mul_div_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left (hk.trans (le_max_right 0 Λ)) (abs_nonneg _)

lemma diffPerFun_norm_le (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    ‖diffPerFun hlo hlt Λ lam r s a k‖ ≤ diffPerFactor i hlo hlt Λ lam * ‖a k‖ := by
  dsimp only [diffPerFun]
  split_ifs with hk
  · have hC : 0 ≤ jetDiffConst i hlo hlt := (jetDiffConst_pos i hlo hlt).le
    have h1 : (1 : ℝ) ≤ max 1 (|lam| * max 0 Λ) := le_max_left _ _
    calc ‖jetDiff hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k)‖
        ≤ jetDiffConst i hlo hlt * ‖a k‖ := jetDiff_norm_le hlo hlt r s _ _
      _ = jetDiffConst i hlo hlt * 1 * ‖a k‖ := by ring
      _ ≤ diffPerFactor i hlo hlt Λ lam * ‖a k‖ := by
          unfold diffPerFactor
          gcongr
  · rw [norm_zero]; exact mul_nonneg (diffPerFactor_pos i hlo hlt Λ lam).le (norm_nonneg _)

/-- Band-limited difference operator on `WienerPer N ρ (JetC i lo hi)`. -/
def diffPer (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a : WienerPer N ρ (JetC i lo hi)) : WienerPer N ρ (JetC i lo hi) :=
  have hsum : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖diffPerFun hlo hlt Λ lam r s a k‖) := by
    have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (ha.mul_left (diffPerFactor i hlo hlt Λ lam))
    have hle := diffPerFun_norm_le hlo hlt Λ lam r s a k
    calc exp (ρ * |(k : ℝ) / N|) * ‖diffPerFun hlo hlt Λ lam r s a k‖
        ≤ exp (ρ * |(k : ℝ) / N|) * (diffPerFactor i hlo hlt Λ lam * ‖a k‖) := by gcongr
      _ = diffPerFactor i hlo hlt Λ lam * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by ring
  wienerPerOf (diffPerFun hlo hlt Λ lam r s a) hsum

lemma diffPer_apply (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    (diffPer hlo hlt Λ lam r s a : ℤ → JetC i lo hi) k =
      diffPerFun hlo hlt Λ lam r s a k := by
  unfold diffPer
  exact wienerPerOf_apply _ k

lemma diffPer_add (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a b : WienerPer N ρ (JetC i lo hi)) :
    diffPer hlo hlt Λ lam r s (a + b) =
      diffPer hlo hlt Λ lam r s a + diffPer hlo hlt Λ lam r s b := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_add a b) k
  have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_add (diffPer hlo hlt Λ lam r s a) (diffPer hlo hlt Λ lam r s b)) k
  rw [diffPer_apply, h2, Pi.add_apply, diffPer_apply, diffPer_apply]
  dsimp only [diffPerFun]
  split_ifs with hk
  · rw [h1, Pi.add_apply, jetDiff_add]
  · simp

lemma diffPer_sub (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a b : WienerPer N ρ (JetC i lo hi)) :
    diffPer hlo hlt Λ lam r s (a - b) =
      diffPer hlo hlt Λ lam r s a - diffPer hlo hlt Λ lam r s b := by
  have h := diffPer_add hlo hlt Λ lam r s (a - b) b
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma wienerPerSmallNorm_diffPer_le (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a : WienerPer N ρ (JetC i lo hi)) :
    wienerPerSmallNorm (diffPer hlo hlt Λ lam r s a) ≤
      min 1 (Legendre.rad (r, s)) * diffPerFactor i hlo hlt Λ lam * ‖a‖ := by
  rw [wienerPerSmallNorm, wienerPer_norm_eq, perNorm, ← tsum_mul_left]
  have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  refine (wienerPerSmallNorm_summable _).tsum_le_tsum (fun k => ?_) (ha.mul_left _)
  rw [diffPer_apply]
  dsimp only [diffPerFun]
  split_ifs with hk
  · have h1 := jetSmallNorm_jetDiff_le hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k)
    have h2 := max_one_lam_kN_le (lam := lam) hk
    have hmin_nn : 0 ≤ min 1 (Legendre.rad (r, s)) := le_min zero_le_one (Legendre.rad_nonneg _)
    have hCnn : 0 ≤ jetDiffConst i hlo hlt := (jetDiffConst_pos i hlo hlt).le
    have h3 : jetSmallNorm (jetDiff hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k)) ≤
        min 1 (Legendre.rad (r, s)) * diffPerFactor i hlo hlt Λ lam * ‖a k‖ := by
      unfold diffPerFactor
      calc jetSmallNorm (jetDiff hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k))
          ≤ jetDiffConst i hlo hlt * min 1 (Legendre.rad (r, s)) *
              max 1 |lam * (k : ℝ) / (N : ℝ)| * ‖a k‖ := h1
        _ ≤ jetDiffConst i hlo hlt * min 1 (Legendre.rad (r, s)) *
              max 1 (|lam| * max 0 Λ) * ‖a k‖ := by
            have hcm : 0 ≤ jetDiffConst i hlo hlt * min 1 (Legendre.rad (r, s)) :=
              mul_nonneg hCnn hmin_nn
            gcongr
        _ = min 1 (Legendre.rad (r, s)) *
              (jetDiffConst i hlo hlt * max 1 (|lam| * max 0 Λ)) * ‖a k‖ := by ring
    calc exp (ρ * |(k : ℝ) / N|) * jetSmallNorm (jetDiff hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k))
        ≤ exp (ρ * |(k : ℝ) / N|) * (min 1 (Legendre.rad (r, s)) * diffPerFactor i hlo hlt Λ lam * ‖a k‖) := by
          gcongr
      _ = min 1 (Legendre.rad (r, s)) * diffPerFactor i hlo hlt Λ lam * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by
          ring
  · have h0 : jetSmallNorm (0 : JetC i lo hi) = 0 := by unfold jetSmallNorm; simp
    rw [h0, mul_zero]
    exact mul_nonneg (mul_nonneg (le_min zero_le_one (Legendre.rad_nonneg _))
      (diffPerFactor_pos i hlo hlt Λ lam).le) (mul_nonneg (exp_pos _).le (norm_nonneg _))

lemma wienerPerTopNorm_diffPer_le (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a : WienerPer N ρ (JetC i lo hi)) :
    wienerPerTopNorm (diffPer hlo hlt Λ lam r s a) ≤
      diffPerFactor i hlo hlt Λ lam * ‖a‖ := by
  rw [wienerPerTopNorm, wienerPer_norm_eq, perNorm, ← tsum_mul_left]
  have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  refine (wienerPerTopNorm_summable _).tsum_le_tsum (fun k => ?_) (ha.mul_left _)
  rw [diffPer_apply]
  dsimp only [diffPerFun]
  split_ifs with hk
  · have h1 := jetTopNorm_jetDiff_le hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k)
    have h2 := max_one_lam_kN_le (lam := lam) hk
    have hCnn : 0 ≤ jetDiffConst i hlo hlt := (jetDiffConst_pos i hlo hlt).le
    have h3 : jetTopNorm (jetDiff hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k)) ≤
        diffPerFactor i hlo hlt Λ lam * ‖a k‖ := by
      unfold diffPerFactor
      exact h1.trans (by gcongr)
    calc exp (ρ * |(k : ℝ) / N|) * jetTopNorm (jetDiff hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k))
        ≤ exp (ρ * |(k : ℝ) / N|) * (diffPerFactor i hlo hlt Λ lam * ‖a k‖) := by gcongr
      _ = diffPerFactor i hlo hlt Λ lam * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by ring
  · have h0 : jetTopNorm (0 : JetC i lo hi) = 0 := by unfold jetTopNorm; simp
    rw [h0, mul_zero]
    exact mul_nonneg (diffPerFactor_pos i hlo hlt Λ lam).le (mul_nonneg (exp_pos _).le (norm_nonneg _))

lemma conjFlipPer_diffPer (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a : WienerPer N ρ (JetC i lo hi)) :
    conjFlipPer (diffPer hlo hlt Λ lam r s a) =
      diffPer hlo hlt Λ lam r s (conjFlipPer a) := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  rw [conjFlipPer_apply, diffPer_apply, diffPer_apply]
  dsimp only [diffPerFun]
  rw [Int.cast_neg, neg_div, abs_neg]
  split_ifs with hk
  · rw [conjFlipPer_apply]
    have harg : lam * (-(k : ℝ)) / (N : ℝ) = -(lam * (k : ℝ) / (N : ℝ)) := by ring
    rw [harg, ← jetDiff_conjJet, neg_neg]
  · ext m y; simp [JetC.conjJet]

lemma negFlipPer_diffPer (hlo : 0 < lo) (hlt : lo < hi) (Λ lam r s : ℝ)
    (a : WienerPer N ρ (JetC i lo hi)) :
    negFlipPer (diffPer hlo hlt Λ lam r s a) =
      diffPer hlo hlt Λ lam (-r) (-s) (negFlipPer a) := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  rw [negFlipPer_apply, diffPer_apply, diffPer_apply]
  dsimp only [diffPerFun]
  rw [Int.cast_neg, neg_div, abs_neg]
  split_ifs with hk
  · rw [negFlipPer_apply]
    have harg : lam * (-(k : ℝ)) / (N : ℝ) = -(lam * (k : ℝ) / (N : ℝ)) := by ring
    rw [harg, ← jetDiff_negJet]
    simp only [neg_neg]
  · ext m y; simp [JetC.negJet]

lemma diffPer_continuous_params (hlo : 0 < lo) (hlt : lo < hi) (Λ : ℝ)
    (a : WienerPer N ρ (JetC i lo hi)) :
    Continuous (fun p : ℝ × ℝ × ℝ => diffPer hlo hlt Λ p.1 p.2.1 p.2.2 a) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨lam₀, r₀, s₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  let bound : ℤ → ℝ := fun k =>
    2 * diffPerFactor i hlo hlt Λ (|lam₀| + 1) * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖)
  have hbound_sum : Summable bound := ha.mul_left _
  have hfac_mono : ∀ l : ℝ, |l| ≤ |lam₀| + 1 →
      diffPerFactor i hlo hlt Λ l ≤ diffPerFactor i hlo hlt Λ (|lam₀| + 1) := fun l hl => by
    unfold diffPerFactor
    have hC := (jetDiffConst_pos i hlo hlt).le
    have hpos : |(|lam₀| + 1)| = |lam₀| + 1 := abs_of_pos (by positivity)
    rw [hpos]; gcongr
  have htend : Tendsto (fun p : ℝ × ℝ × ℝ => ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) *
        ‖diffPerFun hlo hlt Λ p.1 p.2.1 p.2.2 a k - diffPerFun hlo hlt Λ lam₀ r₀ s₀ a k‖)
      (𝓝 (lam₀, r₀, s₀)) (𝓝 0) := by
    have h_dom : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (lam₀, r₀, s₀), ∀ k : ℤ,
        ‖exp (ρ * |(k : ℝ) / N|) *
          ‖diffPerFun hlo hlt Λ p.1 p.2.1 p.2.2 a k -
            diffPerFun hlo hlt Λ lam₀ r₀ s₀ a k‖‖ ≤ bound k := by
      have hopen : IsOpen {p : ℝ × ℝ × ℝ | |p.1 - lam₀| < 1} :=
        isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
      filter_upwards [hopen.mem_nhds (by simp)] with p hp k
      have hpl : |p.1| ≤ |lam₀| + 1 := by linarith [abs_sub_abs_le_abs_sub p.1 lam₀]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 := (diffPerFun_norm_le hlo hlt Λ p.1 p.2.1 p.2.2 a k).trans
        (mul_le_mul_of_nonneg_right (hfac_mono p.1 hpl) (norm_nonneg _))
      have h2 := (diffPerFun_norm_le hlo hlt Λ lam₀ r₀ s₀ a k).trans
        (mul_le_mul_of_nonneg_right (hfac_mono lam₀ (by linarith)) (norm_nonneg _))
      have hsub := (norm_sub_le _ _).trans (add_le_add h1 h2)
      dsimp only [bound]
      calc exp (ρ * |(k : ℝ) / N|) *
            ‖diffPerFun hlo hlt Λ p.1 p.2.1 p.2.2 a k - diffPerFun hlo hlt Λ lam₀ r₀ s₀ a k‖
          ≤ exp (ρ * |(k : ℝ) / N|) *
              (diffPerFactor i hlo hlt Λ (|lam₀| + 1) * ‖a k‖ +
                diffPerFactor i hlo hlt Λ (|lam₀| + 1) * ‖a k‖) := by gcongr
        _ = 2 * diffPerFactor i hlo hlt Λ (|lam₀| + 1) * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by ring
    have h_lim : ∀ k : ℤ, Tendsto (fun p : ℝ × ℝ × ℝ => exp (ρ * |(k : ℝ) / N|) *
          ‖diffPerFun hlo hlt Λ p.1 p.2.1 p.2.2 a k - diffPerFun hlo hlt Λ lam₀ r₀ s₀ a k‖)
        (𝓝 (lam₀, r₀, s₀)) (𝓝 0) := fun k => by
      have hcont_p : Continuous (fun p : ℝ × ℝ × ℝ =>
          diffPerFun hlo hlt Λ p.1 p.2.1 p.2.2 a k) := by
        dsimp only [diffPerFun]
        split_ifs with hk
        · exact cont_uncurry2 (F := fun (rs : ℝ × ℝ) (θ' : ℝ) => jetDiff hlo hlt rs.1 rs.2 θ' (a k))
            (jetDiff_continuous_params hlo hlt (a k))
            continuous_snd
            ((continuous_fst.mul continuous_const).div_const _)
        · exact continuous_const
      have hsub : Tendsto (fun p : ℝ × ℝ × ℝ =>
          exp (ρ * |(k : ℝ) / N|) * ‖diffPerFun hlo hlt Λ p.1 p.2.1 p.2.2 a k -
            diffPerFun hlo hlt Λ lam₀ r₀ s₀ a k‖)
          (𝓝 (lam₀, r₀, s₀))
          (𝓝 (exp (ρ * |(k : ℝ) / N|) * ‖diffPerFun hlo hlt Λ lam₀ r₀ s₀ a k -
            diffPerFun hlo hlt Λ lam₀ r₀ s₀ a k‖)) :=
        ((continuous_const.mul ((hcont_p.sub continuous_const).norm)).continuousAt).tendsto
      simpa using hsub
    simpa using tendsto_tsum_of_dominated_convergence hbound_sum h_lim h_dom
  filter_upwards [htend.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with p hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hp
  rw [dist_eq_norm, wienerPer_norm_eq, perNorm]
  have heq : (∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) *
        ‖((diffPer hlo hlt Λ p.1 p.2.1 p.2.2 a - diffPer hlo hlt Λ lam₀ r₀ s₀ a :
          WienerPer N ρ (JetC i lo hi)) : ℤ → JetC i lo hi) k‖) =
      ∑' k : ℤ, exp (ρ * |(k : ℝ) / N|) *
        ‖diffPerFun hlo hlt Λ p.1 p.2.1 p.2.2 a k - diffPerFun hlo hlt Λ lam₀ r₀ s₀ a k‖ :=
    tsum_congr fun k => by
      have hsub := (ae_perWeight_iff _).1
        (Lp.coeFn_sub (diffPer hlo hlt Λ p.1 p.2.1 p.2.2 a) (diffPer hlo hlt Λ lam₀ r₀ s₀ a)) k
      rw [hsub, Pi.sub_apply, diffPer_apply, diffPer_apply]
  rw [heq]; exact hp

lemma diffPer_eval_zero (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    {Λ lam r s : ℝ} {a : WienerPer N ρ (JetC i lo hi)} (ha : HasFreqSupportPer N Λ a)
    (x : ℝ) (y : Eset lo hi) (hys : y.1 - s ∈ Eset lo hi) :
    (wienerPerEval (diffPer hlo hlt Λ lam r s a) x).val 0 y =
      (wienerPerEval a x).val 0 y -
        (wienerPerEval a (x - lam * r)).val 0 ⟨y.1 - s, hys⟩ := by
  let ev0 : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 y
  let evS : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 ⟨y.1 - s, hys⟩
  have hsum_fn : ∀ (b : WienerPer N ρ (JetC i lo hi)) (x' : ℝ),
      Summable (fun k : ℤ => Complex.exp (↑(x' * (k : ℝ) / N) * I) • (b : ℤ → JetC i lo hi) k) := by
    intro b x'
    have hb := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp b))
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hb).of_norm
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
  have hL : (wienerPerEval (diffPer hlo hlt Λ lam r s a) x).val 0 y =
      ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) *
        ((diffPer hlo hlt Λ lam r s a : ℤ → JetC i lo hi) k).val 0 y := by
    change ev0 (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • (diffPer hlo hlt Λ lam r s a : ℤ → JetC i lo hi) k) = _
    rw [ev0.map_tsum (hsum_fn _ x)]
    exact tsum_congr fun k => by rw [ev0.map_smul]; rfl
  have hR1 : (wienerPerEval a x).val 0 y =
      ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * (a k).val 0 y := by
    change ev0 (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • (a k)) = _
    rw [ev0.map_tsum (hsum_fn a x)]
    exact tsum_congr fun k => by rw [ev0.map_smul]; rfl
  have hR2 : (wienerPerEval a (x - lam * r)).val 0 ⟨y.1 - s, hys⟩ =
      ∑' k : ℤ, Complex.exp (↑((x - lam * r) * (k : ℝ) / N) * I) * (a k).val 0 ⟨y.1 - s, hys⟩ := by
    change evS (∑' k : ℤ, Complex.exp (↑((x - lam * r) * (k : ℝ) / N) * I) • (a k)) = _
    rw [evS.map_tsum (hsum_fn a (x - lam * r))]
    exact tsum_congr fun k => by rw [evS.map_smul]; rfl
  have hsub1 : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) * (a k).val 0 y) :=
    (ev0.summable (hsum_fn a x)).congr fun k => by rw [ev0.map_smul]; rfl
  have hsub2 : Summable (fun k : ℤ => Complex.exp (↑((x - lam * r) * (k : ℝ) / N) * I) *
      (a k).val 0 ⟨y.1 - s, hys⟩) :=
    (evS.summable (hsum_fn a (x - lam * r))).congr fun k => by rw [evS.map_smul]; rfl
  rw [hL, hR1, hR2, ← hsub1.tsum_sub hsub2]
  refine tsum_congr fun k => ?_
  rw [diffPer_apply]
  dsimp only [diffPerFun]
  by_cases hle : |(k : ℝ) / (N : ℝ)| ≤ Λ
  · simp only [hle, ↓reduceIte]
    rw [jetDiff_eval_zero hlo hlt r s (lam * (k : ℝ) / (N : ℝ)) (a k) y hys]
    have hexp : Complex.exp (↑(x * (k : ℝ) / N) * I) *
        Complex.exp (-(↑(lam * (k : ℝ) / N * r) * I)) =
        Complex.exp (↑((x - lam * r) * (k : ℝ) / N) * I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_sub, ← mul_assoc, hexp]
  · simp only [hle, ↓reduceIte, ha k (lt_of_not_ge hle)]
    simp

lemma norm_wienerPerEval_val_zero_le_smallNorm (hi1 : 1 ≤ i) (hρ : 0 ≤ ρ)
    (a : WienerPer N ρ (JetC i lo hi)) (x : ℝ) (y : Eset lo hi) :
    ‖(wienerPerEval a x).val 0 y‖ ≤ wienerPerSmallNorm a := by
  let ev0 : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 y
  have hsum_a : Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) • (a : ℤ → JetC i lo hi) k) := by
    have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ha).of_norm
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
  have hev : (wienerPerEval a x).val 0 y =
      ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * (a k).val 0 y := by
    change ev0 (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • (a k)) = _
    rw [ev0.map_tsum hsum_a]; rfl
  rw [hev]
  have hnorm_sum : Summable (fun k : ℤ => ‖Complex.exp (↑(x * (k : ℝ) / N) * I) * (a k).val 0 y‖) := by
    have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) ha
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hval0 : ‖(a k).val 0 y‖ ≤ ‖a k‖ := by simpa using JetC.apply_norm_le (a k) 0 y
    exact hval0.trans
      (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  rw [wienerPerSmallNorm]
  refine hnorm_sum.tsum_le_tsum (fun k => ?_) (wienerPerSmallNorm_summable a)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hval_le : ‖(a k).val 0 y‖ ≤ jetSmallNorm (a k) := by
    have h0_lt : (0 : ℕ) < i := Nat.lt_of_lt_of_le Nat.zero_lt_one hi1
    have hle1 : ‖(a k).val 0 y‖ ≤ ‖(a k).val 0‖ := ContinuousMap.norm_coe_le_norm _ y
    have hle2 : ‖(a k).val 0‖ ≤ jetSmallNorm (a k) := by
      unfold jetSmallNorm
      have hterm : ‖(a k).val 0‖ =
          if (0 : Fin (i + 1)).1 < i then (1 / (Nat.factorial (0 : Fin (i + 1)).1 : ℝ)) * ‖(a k).val 0‖ else 0 := by
        simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, h0_lt, ↓reduceIte]
      rw [hterm]
      exact Finset.single_le_sum
        (f := fun m : Fin (i + 1) => if m.1 < i then (1 / (Nat.factorial m.1 : ℝ)) * ‖(a k).val m‖ else 0)
        (fun m _ => by split_ifs <;> positivity) (Finset.mem_univ 0)
    exact hle1.trans hle2
  exact hval_le.trans (le_mul_of_one_le_left (jetSmallNorm_nonneg _)
    (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _))))

/-- Pointwise multiplication of `a : WienerPer N ρ (JetC i lo hi)` by a constant vertical jet `g`. -/
def mulJetConstPer (g : JetC i lo hi) (a : WienerPer N ρ (JetC i lo hi)) :
    WienerPer N ρ (JetC i lo hi) :=
  have hsum : Summable (fun k : ℤ => exp (ρ * |(k : ℝ) / N|) * ‖JetC.mulJet g (a k)‖) := by
    have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) (ha.mul_left ‖g‖)
    calc exp (ρ * |(k : ℝ) / N|) * ‖JetC.mulJet g (a k)‖
        ≤ exp (ρ * |(k : ℝ) / N|) * (‖g‖ * ‖a k‖) := by gcongr; exact JetC.mulJet_norm_le g (a k)
      _ = ‖g‖ * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by ring
  wienerPerOf (fun k : ℤ => JetC.mulJet g (a k)) hsum

lemma mulJetConstPer_apply (g : JetC i lo hi) (a : WienerPer N ρ (JetC i lo hi)) (k : ℤ) :
    (mulJetConstPer g a : ℤ → JetC i lo hi) k = JetC.mulJet g (a k) := by
  unfold mulJetConstPer
  exact wienerPerOf_apply _ k

lemma mulJetConstPer_norm_le (g : JetC i lo hi) (a : WienerPer N ρ (JetC i lo hi)) :
    ‖mulJetConstPer g a‖ ≤ ‖g‖ * ‖a‖ := by
  rw [wienerPer_norm_eq, wienerPer_norm_eq, perNorm, perNorm, ← tsum_mul_left]
  have ha := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp a))
  refine (integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp _))).tsum_le_tsum
    (fun k => ?_) (ha.mul_left ‖g‖)
  rw [mulJetConstPer_apply]
  calc exp (ρ * |(k : ℝ) / N|) * ‖JetC.mulJet g (a k)‖
      ≤ exp (ρ * |(k : ℝ) / N|) * (‖g‖ * ‖a k‖) := by gcongr; exact JetC.mulJet_norm_le g (a k)
    _ = ‖g‖ * (exp (ρ * |(k : ℝ) / N|) * ‖a k‖) := by ring

lemma mulJetConstPer_add_left (g₁ g₂ : JetC i lo hi) (a : WienerPer N ρ (JetC i lo hi)) :
    mulJetConstPer (g₁ + g₂) a = mulJetConstPer g₁ a + mulJetConstPer g₂ a := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  have h := (ae_perWeight_iff _).1 (Lp.coeFn_add (mulJetConstPer g₁ a) (mulJetConstPer g₂ a)) k
  rw [mulJetConstPer_apply, h, Pi.add_apply, mulJetConstPer_apply, mulJetConstPer_apply,
    JetC.mulJet_add_left]

lemma mulJetConstPer_sub_left (g₁ g₂ : JetC i lo hi) (a : WienerPer N ρ (JetC i lo hi)) :
    mulJetConstPer (g₁ - g₂) a = mulJetConstPer g₁ a - mulJetConstPer g₂ a := by
  have h := mulJetConstPer_add_left (g₁ - g₂) g₂ a
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mulJetConstPer_add_right (g : JetC i lo hi) (a₁ a₂ : WienerPer N ρ (JetC i lo hi)) :
    mulJetConstPer g (a₁ + a₂) = mulJetConstPer g a₁ + mulJetConstPer g a₂ := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_add a₁ a₂) k
  have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_add (mulJetConstPer g a₁) (mulJetConstPer g a₂)) k
  rw [mulJetConstPer_apply, h2, Pi.add_apply, mulJetConstPer_apply, mulJetConstPer_apply,
    h1, Pi.add_apply, JetC.mulJet_add_right]

lemma mulJetConstPer_sub_right (g : JetC i lo hi) (a₁ a₂ : WienerPer N ρ (JetC i lo hi)) :
    mulJetConstPer g (a₁ - a₂) = mulJetConstPer g a₁ - mulJetConstPer g a₂ := by
  have h := mulJetConstPer_add_right g (a₁ - a₂) a₂
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma mulJetConstPer_neg_left (g : JetC i lo hi) (a : WienerPer N ρ (JetC i lo hi)) :
    mulJetConstPer (-g) a = -(mulJetConstPer g a) := by
  have h := mulJetConstPer_add_left (-g) g a
  have h0 : mulJetConstPer (0 : JetC i lo hi) a = 0 := by
    apply norm_eq_zero.1
    exact le_antisymm ((mulJetConstPer_norm_le 0 a).trans (by simp)) (norm_nonneg _)
  rw [neg_add_cancel, h0] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma conjFlipPer_mulJetConstPer (g : JetC i lo hi) (a : WienerPer N ρ (JetC i lo hi)) :
    conjFlipPer (mulJetConstPer g a) = mulJetConstPer (JetC.conjJet g) (conjFlipPer a) := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  rw [conjFlipPer_apply, mulJetConstPer_apply, mulJetConstPer_apply, conjFlipPer_apply,
    JetC.conjJet_mulJet]

lemma negFlipPer_mulJetConstPer (g : JetC i lo hi) (a : WienerPer N ρ (JetC i lo hi)) :
    negFlipPer (mulJetConstPer g a) = mulJetConstPer (JetC.negJet g) (negFlipPer a) := by
  apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
  rw [negFlipPer_apply, mulJetConstPer_apply, mulJetConstPer_apply, negFlipPer_apply,
    JetC.negJet_mulJet]

lemma mulJetConstPer_eval_zero (hρ : 0 ≤ ρ) (g : JetC i lo hi)
    (a : WienerPer N ρ (JetC i lo hi)) (x : ℝ) (y : Eset lo hi) :
    (wienerPerEval (mulJetConstPer g a) x).val 0 y =
      g.val 0 y * (wienerPerEval a x).val 0 y := by
  let ev0 : JetC i lo hi →L[ℂ] ℂ := JetC.evalCLM 0 y
  have hsum_fn : ∀ (b : WienerPer N ρ (JetC i lo hi)),
      Summable (fun k : ℤ => Complex.exp (↑(x * (k : ℝ) / N) * I) • (b : ℤ → JetC i lo hi) k) := by
    intro b
    have hb := integrable_perWeight_iff.1 (memLp_one_iff_integrable.1 (Lp.memLp b))
    refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hb).of_norm
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hρ (abs_nonneg _)))
  have hL : (wienerPerEval (mulJetConstPer g a) x).val 0 y =
      ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) *
        ((mulJetConstPer g a : ℤ → JetC i lo hi) k).val 0 y := by
    change ev0 (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • (mulJetConstPer g a : ℤ → JetC i lo hi) k) = _
    rw [ev0.map_tsum (hsum_fn _)]; rfl
  have hR : (wienerPerEval a x).val 0 y =
      ∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) * (a k).val 0 y := by
    change ev0 (∑' k : ℤ, Complex.exp (↑(x * (k : ℝ) / N) * I) • (a k)) = _
    rw [ev0.map_tsum (hsum_fn a)]; rfl
  rw [hL, hR, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [mulJetConstPer_apply]
  have h0 : (JetC.mulJet g (a k)).val 0 y = g.val 0 y * (a k).val 0 y := by
    change (∑ j : Fin 1, ((Nat.choose 0 j.1 : ℝ) : ℂ) *
      (g.val ⟨j.1, by omega⟩ y * (a k).val ⟨0 - j.1, by omega⟩ y)) = _
    simp
  rw [h0]; ring

lemma mulJetConstPer_continuous :
    Continuous (fun p : JetC i lo hi × WienerPer N ρ (JetC i lo hi) => mulJetConstPer p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨g₀, a₀⟩ ε hε
  set M : ℝ := ‖g₀‖ + ‖a₀‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), by positivity, ?_⟩
  rintro ⟨g, a⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hg_lt : ‖g - g₀‖ < min 1 (ε / (2 * M)) := by simpa [dist_eq_norm] using hdist.1
  have ha_lt : ‖a - a₀‖ < min 1 (ε / (2 * M)) := by simpa [dist_eq_norm] using hdist.2
  have hg_bd : ‖g‖ ≤ ‖g₀‖ + 1 := by
    have h1 : ‖g - g₀‖ ≤ 1 := (hg_lt.trans_le (min_le_left _ _)).le
    linarith [norm_sub_norm_le g g₀]
  have hsplit : mulJetConstPer g a - mulJetConstPer g₀ a₀ =
      mulJetConstPer g (a - a₀) + mulJetConstPer (g - g₀) a₀ := by
    rw [mulJetConstPer_sub_right, mulJetConstPer_sub_left]; abel
  rw [dist_eq_norm, hsplit]
  have h1 : ‖mulJetConstPer g (a - a₀)‖ < ε / 2 :=
    (mulJetConstPer_norm_le _ _).trans_lt (by
      have ha' : ‖a - a₀‖ < ε / (2 * M) := ha_lt.trans_le (min_le_right _ _)
      calc ‖g‖ * ‖a - a₀‖ ≤ M * ‖a - a₀‖ := by gcongr; dsimp [M]; linarith [norm_nonneg a₀]
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left ha' hM
        _ = ε / 2 := by field_simp [hM.ne'])
  have h2 : ‖mulJetConstPer (g - g₀) a₀‖ < ε / 2 :=
    (mulJetConstPer_norm_le _ _).trans_lt (by
      have hg' : ‖g - g₀‖ < ε / (2 * M) := hg_lt.trans_le (min_le_right _ _)
      calc ‖g - g₀‖ * ‖a₀‖ ≤ ‖g - g₀‖ * M := by gcongr; dsimp [M]; linarith [norm_nonneg g₀]
        _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hg' hM
        _ = ε / 2 := by field_simp [hM.ne'])
  linarith [norm_add_le (mulJetConstPer g (a - a₀)) (mulJetConstPer (g - g₀) a₀)]

lemma wienerPerConv_continuous (hρ : 0 ≤ ρ) :
    Continuous (fun p : WienerPer N ρ (JetC i lo hi) × WienerPer N ρ (JetC i lo hi) =>
      wienerPerConv hρ p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro ⟨a₀, b₀⟩ ε hε
  set M : ℝ := ‖a₀‖ + ‖b₀‖ + 1
  have hM : 0 < M := by positivity
  refine ⟨min 1 (ε / (2 * M)), by positivity, ?_⟩
  rintro ⟨a, b⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have ha_lt : ‖a - a₀‖ < min 1 (ε / (2 * M)) := by simpa [dist_eq_norm] using hdist.1
  have hb_lt : ‖b - b₀‖ < min 1 (ε / (2 * M)) := by simpa [dist_eq_norm] using hdist.2
  have ha_bd : ‖a‖ ≤ ‖a₀‖ + 1 := by
    have h1 : ‖a - a₀‖ ≤ 1 := (ha_lt.trans_le (min_le_left _ _)).le
    linarith [norm_sub_norm_le a a₀]
  have hsplit : wienerPerConv hρ a b - wienerPerConv hρ a₀ b₀ =
      wienerPerConv hρ a (b - b₀) + wienerPerConv hρ (a - a₀) b₀ := by
    rw [wienerPerConv_sub_right, wienerPerConv_sub_left]; abel
  rw [dist_eq_norm, hsplit]
  have h1 : ‖wienerPerConv hρ a (b - b₀)‖ < ε / 2 :=
    (wienerPerConv_norm_le hρ _ _).trans_lt (by
      have hb' : ‖b - b₀‖ < ε / (2 * M) := hb_lt.trans_le (min_le_right _ _)
      calc ‖a‖ * ‖b - b₀‖ ≤ M * ‖b - b₀‖ := by gcongr; dsimp [M]; linarith [norm_nonneg b₀]
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hb' hM
        _ = ε / 2 := by field_simp [hM.ne'])
  have h2 : ‖wienerPerConv hρ (a - a₀) b₀‖ < ε / 2 :=
    (wienerPerConv_norm_le hρ _ _).trans_lt (by
      have ha' : ‖a - a₀‖ < ε / (2 * M) := ha_lt.trans_le (min_le_right _ _)
      calc ‖a - a₀‖ * ‖b₀‖ ≤ ‖a - a₀‖ * M := by gcongr; dsimp [M]; linarith [norm_nonneg a₀]
        _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right ha' hM
        _ = ε / 2 := by field_simp [hM.ne'])
  linarith [norm_add_le (wienerPerConv hρ a (b - b₀)) (wienerPerConv hρ (a - a₀) b₀)]

lemma powConvPer_continuous (hρ : 0 ≤ ρ) (n : ℕ) :
    Continuous (fun p : WienerPer N ρ (JetC i lo hi) × WienerPer N ρ (JetC i lo hi) =>
      powConvPer hρ p.1 p.2 n) := by
  induction n with
  | zero => exact continuous_fst
  | succ k ih =>
    simp only [powConvPer]
    exact cont_uncurry2 (F := wienerPerConv hρ) (wienerPerConv_continuous hρ) ih continuous_snd

/-- Degree-`n` integrand for `potTermPer` in `WienerPer N ρ (JetC i lo hi)`. -/
def potIntegrandPer (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (d Λ lam : ℝ) (n : ℕ)
    (F Z : WienerPer N ρ (JetC i lo hi)) (q : ℝ × ℝ) : WienerPer N ρ (JetC i lo hi) :=
  (-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * Legendre.K1 n q) •
    mulJetConstPer (profJet i lo hi p hp q.2)
      (powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F) (diffPer hlo hlt Λ lam q.1 q.2 Z) n)

/-- Degree-`n` term `potTermPer` of the slow potential series on `WienerPer`. -/
def potTermPer (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (d Λ lam : ℝ) (n : ℕ)
    (F Z : WienerPer N ρ (JetC i lo hi)) : WienerPer N ρ (JetC i lo hi) :=
  ∫ q in potRect d hi, potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q

/-- Full slow potential operator `potOpPer F Z = ∑' n, potTermPer n F Z` on `WienerPer`. -/
def potOpPer (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (d Λ lam : ℝ)
    (F Z : WienerPer N ρ (JetC i lo hi)) : WienerPer N ρ (JetC i lo hi) :=
  ∑' n : ℕ, potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z

lemma potIntegrandPer_aestronglyMeasurable (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (d Λ lam : ℝ) (n : ℕ)
    (F Z : WienerPer N ρ (JetC i lo hi)) :
    AEStronglyMeasurable (potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z) volume := by
  unfold potIntegrandPer
  have hsc : AEStronglyMeasurable (fun q : ℝ × ℝ =>
      -(1 / (2 * π)) * ϱ.toFun (q.1 / d) * Legendre.K1 n q) volume :=
    ((continuous_const.mul ((ϱ.smooth.continuous).comp
      (continuous_fst.div_const d))).aestronglyMeasurable).mul (aemeas_K1 n)
  have hvec : Continuous (fun q : ℝ × ℝ =>
      mulJetConstPer (profJet i lo hi p hp q.2)
        (powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F)
          (diffPer hlo hlt Λ lam q.1 q.2 Z) n)) := by
    have hprof : Continuous (fun q : ℝ × ℝ => profJet i lo hi p hp q.2) :=
      (profJet_continuous p hp).comp continuous_snd
    have hdF : Continuous (fun q : ℝ × ℝ => diffPer hlo hlt Λ lam q.1 q.2 F) :=
      cont_uncurry3 (F := fun l r s => diffPer hlo hlt Λ l r s F)
        (diffPer_continuous_params hlo hlt Λ F) continuous_const continuous_fst continuous_snd
    have hdZ : Continuous (fun q : ℝ × ℝ => diffPer hlo hlt Λ lam q.1 q.2 Z) :=
      cont_uncurry3 (F := fun l r s => diffPer hlo hlt Λ l r s Z)
        (diffPer_continuous_params hlo hlt Λ Z) continuous_const continuous_fst continuous_snd
    have hpow : Continuous (fun q : ℝ × ℝ =>
        powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F) (diffPer hlo hlt Λ lam q.1 q.2 Z) n) :=
      cont_uncurry2 (F := fun a b => powConvPer hρ a b n) (powConvPer_continuous hρ n) hdF hdZ
    exact cont_uncurry2 (F := mulJetConstPer) mulJetConstPer_continuous hprof hpow
  exact hsc.smul hvec.aestronglyMeasurable

lemma potIntegrandPer_norm_le (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    (d Λ lam : ℝ) (n : ℕ) (F Z : WienerPer N ρ (JetC i lo hi))
    {q : ℝ × ℝ} (hq_rect : q ∈ potRect d hi) (hq_nz : q ≠ (0, 0)) :
    ‖potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q‖ ≤
      (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) *
        (diffPerFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n *
        (Legendre.rad q)⁻¹ := by
  unfold potIntegrandPer
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)),
    abs_of_nonneg (ϱ.range _).1]
  have hprof : ‖profJet i lo hi p hp q.2‖ ≤ C_p := hCp q.2 hq_rect.2
  set M := diffPerFactor i hlo hlt Λ lam
  have hM : 0 ≤ M := (diffPerFactor_pos i hlo hlt Λ lam).le
  set u := min 1 (Legendre.rad q)
  have hu0 : 0 ≤ u := le_min zero_le_one (Legendre.rad_nonneg q)
  have hu1 : u ≤ 1 := min_le_left _ _
  have hpow := powConvPer_smallTop_norm_le hi1 hρ hu0 hu1
    (mul_nonneg hM (norm_nonneg F)) (mul_nonneg hM (norm_nonneg Z))
    (wienerPerSmallNorm_diffPer_le hlo hlt Λ lam q.1 q.2 F |>.trans (by rw [mul_assoc]))
    (wienerPerTopNorm_diffPer_le hlo hlt Λ lam q.1 q.2 F)
    (wienerPerSmallNorm_diffPer_le hlo hlt Λ lam q.1 q.2 Z |>.trans (by rw [mul_assoc]))
    (wienerPerTopNorm_diffPer_le hlo hlt Λ lam q.1 q.2 Z) n
  have hmul : ‖mulJetConstPer (profJet i lo hi p hp q.2)
      (powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F) (diffPer hlo hlt Λ lam q.1 q.2 Z) n)‖ ≤
      C_p * ((2 * (n : ℝ) + 2) * u ^ n * (M * ‖F‖) * (M * ‖Z‖) ^ n) :=
    (mulJetConstPer_norm_le _ _).trans (mul_le_mul hprof hpow (norm_nonneg _) hCp_nn)
  have hK1 : |Legendre.K1 n q| * u ^ n ≤ (Legendre.rad q)⁻¹ :=
    abs_K1_mul_min_rad_pow_le n hq_nz
  calc (1 / (2 * π)) * ϱ.toFun (q.1 / d) * |Legendre.K1 n q| *
        ‖mulJetConstPer (profJet i lo hi p hp q.2)
          (powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F) (diffPer hlo hlt Λ lam q.1 q.2 Z) n)‖
      ≤ (1 / (2 * π)) * 1 * |Legendre.K1 n q| *
          (C_p * ((2 * (n : ℝ) + 2) * u ^ n * (M * ‖F‖) * (M * ‖Z‖) ^ n)) := by
        gcongr
        exact (ϱ.range _).2
    _ = (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n *
          (|Legendre.K1 n q| * u ^ n) := by
        rw [mul_pow, pow_succ]; ring
    _ ≤ (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n *
          (Legendre.rad q)⁻¹ := by gcongr

lemma potIntegrandPer_integrableOn (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ) (n : ℕ)
    (F Z : WienerPer N ρ (JetC i lo hi)) :
    IntegrableOn (potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z) (potRect d hi) volume := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hrad := (integrableOn_inv_rad_rect hd hhi).1
  set K : ℝ := (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) *
    (diffPerFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n
  refine (hrad.const_mul K).mono'
    (potIntegrandPer_aestronglyMeasurable hlo hlt hρ ϱ p hp d Λ lam n F Z).restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
    ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
  exact (potIntegrandPer_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp d Λ lam n F Z hq_rect hq_nz).trans
    (by dsimp [K]; ring_nf; exact le_rfl)

lemma potTermPer_norm_le (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ) (n : ℕ)
    (F Z : WienerPer N ρ (JetC i lo hi)) :
    ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z‖ ≤
      ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
        (2 * (n : ℝ) + 2) * (diffPerFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨hrad_int, hrad_le⟩ := integrableOn_inv_rad_rect hd hhi
  set K : ℝ := (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) *
    (diffPerFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n
  have hK_nn : 0 ≤ K := by
    have := (diffPerFactor_pos i hlo hlt Λ lam).le; positivity
  unfold potTermPer
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle_int : (∫ q in potRect d hi, ‖potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q‖) ≤
      ∫ q in potRect d hi, K * (Legendre.rad q)⁻¹ := by
    refine integral_mono_ae
      (potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z).norm
      (hrad_int.const_mul K) ?_
    filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
      ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
    exact (potIntegrandPer_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp d Λ lam n F Z hq_rect hq_nz).trans
      (by dsimp [K]; ring_nf; exact le_rfl)
  refine hle_int.trans ?_
  rw [integral_const_mul]
  calc K * (∫ q in potRect d hi, (Legendre.rad q)⁻¹)
      ≤ K * ((16 * √(2 * hi) + 8 * hi) * (1 + log d)) :=
        mul_le_mul_of_nonneg_left hrad_le hK_nn
    _ = ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
          (2 * (n : ℝ) + 2) * (diffPerFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by
        dsimp only [K]; ring

lemma potTermPer_sub_Z_norm_le (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    {d R : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ) (n : ℕ)
    (F Z₁ Z₂ : WienerPer N ρ (JetC i lo hi))
    (hZ1 : ‖Z₁‖ ≤ R) (hZ2 : ‖Z₂‖ ≤ R) :
    ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z₁ -
        potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z₂‖ ≤
      ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
        (n : ℝ) * (2 * (n : ℝ) + 2) * (diffPerFactor i hlo hlt Λ lam) ^ (n + 1) *
        ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖ := by
  have hhi : 0 < hi := hlo.trans hlt
  have hR_nn : 0 ≤ R := (norm_nonneg Z₁).trans hZ1
  obtain ⟨hrad_int, hrad_le⟩ := integrableOn_inv_rad_rect hd hhi
  set M := diffPerFactor i hlo hlt Λ lam
  have hM : 0 ≤ M := (diffPerFactor_pos i hlo hlt Λ lam).le
  set K : ℝ := (1 / (2 * π)) * C_p * (n : ℝ) * (2 * (n : ℝ) + 2) *
    M ^ (n + 1) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖
  have hK_nn : 0 ≤ K := by positivity
  have hint1 := potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z₁
  have hint2 := potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z₂
  unfold potTermPer
  rw [← integral_sub hint1 hint2]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hle_int : (∫ q in potRect d hi,
        ‖potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z₁ q -
          potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z₂ q‖) ≤
      ∫ q in potRect d hi, K * (Legendre.rad q)⁻¹ := by
    refine integral_mono_ae (hint1.sub hint2).norm (hrad_int.const_mul K) ?_
    filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
      ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
    unfold potIntegrandPer
    rw [← smul_sub, ← mulJetConstPer_sub_right, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)), abs_of_nonneg (ϱ.range _).1]
    set u := min 1 (Legendre.rad q)
    have hu0 : 0 ≤ u := le_min zero_le_one (Legendre.rad_nonneg q)
    have hu1 : u ≤ 1 := min_le_left _ _
    have hZ1s : wienerPerSmallNorm (diffPer hlo hlt Λ lam q.1 q.2 Z₁) ≤ u * (M * R) :=
      (wienerPerSmallNorm_diffPer_le hlo hlt Λ lam q.1 q.2 Z₁).trans (by rw [mul_assoc]; gcongr)
    have hZ1t : wienerPerTopNorm (diffPer hlo hlt Λ lam q.1 q.2 Z₁) ≤ M * R :=
      (wienerPerTopNorm_diffPer_le hlo hlt Λ lam q.1 q.2 Z₁).trans (by gcongr)
    have hZ2s : wienerPerSmallNorm (diffPer hlo hlt Λ lam q.1 q.2 Z₂) ≤ u * (M * R) :=
      (wienerPerSmallNorm_diffPer_le hlo hlt Λ lam q.1 q.2 Z₂).trans (by rw [mul_assoc]; gcongr)
    have hZ2t : wienerPerTopNorm (diffPer hlo hlt Λ lam q.1 q.2 Z₂) ≤ M * R :=
      (wienerPerTopNorm_diffPer_le hlo hlt Λ lam q.1 q.2 Z₂).trans (by gcongr)
    have hDs : wienerPerSmallNorm
        (diffPer hlo hlt Λ lam q.1 q.2 Z₁ - diffPer hlo hlt Λ lam q.1 q.2 Z₂) ≤
        u * (M * ‖Z₁ - Z₂‖) := by
      rw [← diffPer_sub]
      exact (wienerPerSmallNorm_diffPer_le hlo hlt Λ lam q.1 q.2 (Z₁ - Z₂)).trans (by rw [mul_assoc])
    have hDt : wienerPerTopNorm
        (diffPer hlo hlt Λ lam q.1 q.2 Z₁ - diffPer hlo hlt Λ lam q.1 q.2 Z₂) ≤
        M * ‖Z₁ - Z₂‖ := by
      rw [← diffPer_sub]
      exact wienerPerTopNorm_diffPer_le hlo hlt Λ lam q.1 q.2 (Z₁ - Z₂)
    have hpow := powConvPer_smallTop_lip hi1 hρ hu0 hu1
      (mul_nonneg hM (norm_nonneg F)) (mul_nonneg hM hR_nn) (mul_nonneg hM (norm_nonneg _))
      (wienerPerSmallNorm_diffPer_le hlo hlt Λ lam q.1 q.2 F |>.trans (by rw [mul_assoc]))
      (wienerPerTopNorm_diffPer_le hlo hlt Λ lam q.1 q.2 F)
      hZ1s hZ1t hZ2s hZ2t hDs hDt n
    have hmul : ‖mulJetConstPer (profJet i lo hi p hp q.2)
        (powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F) (diffPer hlo hlt Λ lam q.1 q.2 Z₁) n -
          powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F) (diffPer hlo hlt Λ lam q.1 q.2 Z₂) n)‖ ≤
        C_p * ((n : ℝ) * (2 * (n : ℝ) + 2) * u ^ n * (M * ‖F‖) * (M * R) ^ (n - 1) * (M * ‖Z₁ - Z₂‖)) :=
      (mulJetConstPer_norm_le _ _).trans (mul_le_mul (hCp q.2 hq_rect.2) hpow (norm_nonneg _) hCp_nn)
    have hK1 : |Legendre.K1 n q| * u ^ n ≤ (Legendre.rad q)⁻¹ :=
      abs_K1_mul_min_rad_pow_le n hq_nz
    have hpowM : (n : ℝ) * ((M * ‖F‖) * (M * R) ^ (n - 1) * (M * ‖Z₁ - Z₂‖)) =
        (n : ℝ) * (M ^ (n + 1) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖) := by
      cases n with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel, mul_pow, pow_succ]; ring
    calc (1 / (2 * π)) * ϱ.toFun (q.1 / d) * |Legendre.K1 n q| *
          ‖mulJetConstPer (profJet i lo hi p hp q.2)
            (powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F) (diffPer hlo hlt Λ lam q.1 q.2 Z₁) n -
              powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F) (diffPer hlo hlt Λ lam q.1 q.2 Z₂) n)‖
        ≤ (1 / (2 * π)) * 1 * |Legendre.K1 n q| *
            (C_p * ((n : ℝ) * (2 * (n : ℝ) + 2) * u ^ n * (M * ‖F‖) * (M * R) ^ (n - 1) * (M * ‖Z₁ - Z₂‖))) := by
          gcongr; exact (ϱ.range _).2
      _ = (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) *
            ((n : ℝ) * ((M * ‖F‖) * (M * R) ^ (n - 1) * (M * ‖Z₁ - Z₂‖))) *
            (|Legendre.K1 n q| * u ^ n) := by ring
      _ = K * (|Legendre.K1 n q| * u ^ n) := by rw [hpowM]; dsimp only [K]; ring
      _ ≤ K * (Legendre.rad q)⁻¹ := by gcongr
  refine hle_int.trans ?_
  rw [integral_const_mul]
  calc K * (∫ q in potRect d hi, (Legendre.rad q)⁻¹)
      ≤ K * ((16 * √(2 * hi) + 8 * hi) * (1 + log d)) := mul_le_mul_of_nonneg_left hrad_le hK_nn
    _ = ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
          (n : ℝ) * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * R ^ (n - 1) * ‖Z₁ - Z₂‖ := by
        dsimp only [K]; ring

lemma potTermPer_sub_F (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ) (n : ℕ)
    (F₁ F₂ Z : WienerPer N ρ (JetC i lo hi)) :
    potTermPer hlo hlt hρ ϱ p hp d Λ lam n F₁ Z -
        potTermPer hlo hlt hρ ϱ p hp d Λ lam n F₂ Z =
      potTermPer hlo hlt hρ ϱ p hp d Λ lam n (F₁ - F₂) Z := by
  have h1 := potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F₁ Z
  have h2 := potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F₂ Z
  unfold potTermPer
  rw [← integral_sub h1 h2]
  refine setIntegral_congr_fun (measurableSet_potRect d hi) fun q _ => ?_
  unfold potIntegrandPer
  rw [← smul_sub, ← mulJetConstPer_sub_right, diffPer_sub]
  have hpow_sub : powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F₁ - diffPer hlo hlt Λ lam q.1 q.2 F₂)
        (diffPer hlo hlt Λ lam q.1 q.2 Z) n =
      powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F₁) (diffPer hlo hlt Λ lam q.1 q.2 Z) n -
        powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F₂) (diffPer hlo hlt Λ lam q.1 q.2 Z) n := by
    have hadd := powConvPer_add_left hρ
      (diffPer hlo hlt Λ lam q.1 q.2 F₁ - diffPer hlo hlt Λ lam q.1 q.2 F₂)
      (diffPer hlo hlt Λ lam q.1 q.2 F₂) (diffPer hlo hlt Λ lam q.1 q.2 Z) n
    rw [sub_add_cancel] at hadd
    exact eq_sub_of_add_eq hadd.symm
  rw [hpow_sub]

theorem potOpPer_summable_and_norm_le (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    (F Z : WienerPer N ρ (JetC i lo hi))
    (hZ : diffPerFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2) :
    Summable (fun n : ℕ => ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z‖) ∧
    ‖potOpPer hlo hlt hρ ϱ p hp d Λ lam F Z‖ ≤
      16 * ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
        diffPerFactor i hlo hlt Λ lam * ‖F‖ := by
  have hhi : 0 < hi := hlo.trans hlt
  set M := diffPerFactor i hlo hlt Λ lam
  set Cpot := (1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)
  have hM : 0 ≤ M := (diffPerFactor_pos i hlo hlt Λ lam).le
  have hlog : 0 ≤ log d := Real.log_nonneg hd
  have hCpot : 0 ≤ Cpot := by positivity
  obtain ⟨hser_sum, hser_le⟩ :=
    tsum_two_mul_add_two_mul_pow_le (mul_nonneg hM (norm_nonneg Z)) hZ
  have hterm : ∀ n : ℕ, ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z‖ ≤
      (Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n) := fun n => by
    have h1 := potTermPer_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam n F Z
    refine h1.trans_eq ?_
    rw [mul_pow, pow_succ]; ring
  have hnorm_sum : Summable (fun n : ℕ => ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hser_sum.mul_left _)
  refine ⟨hnorm_sum, ?_⟩
  unfold potOpPer
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  calc ∑' n : ℕ, ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z‖
      ≤ ∑' n : ℕ, (Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n) :=
        hnorm_sum.tsum_le_tsum hterm (hser_sum.mul_left _)
    _ = (Cpot * M * ‖F‖) * ∑' n : ℕ, (2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n := tsum_mul_left
    _ ≤ (Cpot * M * ‖F‖) * 16 := mul_le_mul_of_nonneg_left hser_le (by positivity)
    _ = 16 * Cpot * M * ‖F‖ := by ring

theorem potOpPer_lip_Z (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {C_p : ℝ} (hCp_nn : 0 ≤ C_p)
    (hCp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), ‖profJet i lo hi p hp s‖ ≤ C_p)
    {d R : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    (F Z₁ Z₂ : WienerPer N ρ (JetC i lo hi))
    (hZ1 : ‖Z₁‖ ≤ R) (hZ2 : ‖Z₂‖ ≤ R)
    (hR : diffPerFactor i hlo hlt Λ lam * R ≤ 1 / 2) :
    ‖potOpPer hlo hlt hρ ϱ p hp d Λ lam F Z₁ -
        potOpPer hlo hlt hρ ϱ p hp d Λ lam F Z₂‖ ≤
      192 * ((1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)) *
        (diffPerFactor i hlo hlt Λ lam) ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖ := by
  have hhi : 0 < hi := hlo.trans hlt
  set M := diffPerFactor i hlo hlt Λ lam
  set Cpot := (1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)
  have hM : 0 ≤ M := (diffPerFactor_pos i hlo hlt Λ lam).le
  have hR_nn : 0 ≤ R := (norm_nonneg Z₁).trans hZ1
  have hlog : 0 ≤ log d := Real.log_nonneg hd
  have hCpot : 0 ≤ Cpot := by positivity
  have hs1 := (potOpPer_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z₁
    ((mul_le_mul_of_nonneg_left hZ1 hM).trans hR)).1.of_norm
  have hs2 := (potOpPer_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z₂
    ((mul_le_mul_of_nonneg_left hZ2 hM).trans hR)).1.of_norm
  obtain ⟨hser_sum, hser_le⟩ :=
    tsum_nat_mul_two_mul_add_two_mul_pow_le (mul_nonneg hM hR_nn) hR
  have hterm : ∀ n : ℕ,
      ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z₁ -
          potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z₂‖ ≤
        (Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖) *
          ((n : ℝ) * (2 * (n : ℝ) + 2) * (M * R) ^ (n - 1)) := fun n => by
    have h1 := potTermPer_sub_Z_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam n F Z₁ Z₂ hZ1 hZ2
    refine h1.trans_eq ?_
    cases n with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, mul_pow, pow_succ]; ring
  have hdiff_sum : Summable (fun n : ℕ =>
      ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z₁ -
        potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z₂‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hser_sum.mul_left _)
  unfold potOpPer
  rw [← hs1.tsum_sub hs2]
  refine (norm_tsum_le_tsum_norm hdiff_sum).trans ?_
  calc ∑' n : ℕ, ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z₁ -
          potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z₂‖
      ≤ ∑' n : ℕ, (Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖) *
          ((n : ℝ) * (2 * (n : ℝ) + 2) * (M * R) ^ (n - 1)) :=
        hdiff_sum.tsum_le_tsum hterm (hser_sum.mul_left _)
    _ = (Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖) *
          ∑' n : ℕ, (n : ℝ) * (2 * (n : ℝ) + 2) * (M * R) ^ (n - 1) := tsum_mul_left
    _ ≤ (Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖) * 192 := mul_le_mul_of_nonneg_left hser_le (by positivity)
    _ = 192 * Cpot * M ^ 2 * ‖F‖ * ‖Z₁ - Z₂‖ := by ring

theorem potOpPer_sub_F (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    (F₁ F₂ Z : WienerPer N ρ (JetC i lo hi))
    (hZ : diffPerFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2) :
    potOpPer hlo hlt hρ ϱ p hp d Λ lam F₁ Z -
        potOpPer hlo hlt hρ ϱ p hp d Λ lam F₂ Z =
      potOpPer hlo hlt hρ ϱ p hp d Λ lam (F₁ - F₂) Z := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hs1 := (potOpPer_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F₁ Z hZ).1.of_norm
  have hs2 := (potOpPer_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F₂ Z hZ).1.of_norm
  unfold potOpPer
  rw [← hs1.tsum_sub hs2]
  exact tsum_congr fun n => potTermPer_sub_F hi1 hlo hlt hρ ϱ p hp hd Λ lam n F₁ F₂ Z

theorem potOpPer_isReal (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    {F Z : WienerPer N ρ (JetC i lo hi)}
    (hF : IsRealPer F) (hZ : IsRealPer Z)
    (hZ_bd : diffPerFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2) :
    IsRealPer (potOpPer hlo hlt hρ ϱ p hp d Λ lam F Z) := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hs := (potOpPer_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z hZ_bd).1.of_norm
  rw [isRealPer_iff_conjFlipPer]
  unfold potOpPer
  rw [conjFlipPer.map_tsum hs]
  refine tsum_congr fun n => ?_
  unfold potTermPer
  rw [← conjFlipPer.integral_comp_comm
    (potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z)]
  refine setIntegral_congr_fun (measurableSet_potRect d hi) fun q _ => ?_
  unfold potIntegrandPer
  rw [conjFlipPer.map_smul, conjFlipPer_mulJetConstPer, profJet_conjJet,
    conjFlipPer_powConv, conjFlipPer_diffPer, conjFlipPer_diffPer,
    (isRealPer_iff_conjFlipPer F).1 hF, (isRealPer_iff_conjFlipPer Z).1 hZ]

theorem potOpPer_isOdd (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hp_odd : ∀ y, p (-y) = -p y)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    {F Z : WienerPer N ρ (JetC i lo hi)}
    (hF : IsEvenPer F) (hZ : IsOddPer Z)
    (hZ_bd : diffPerFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2) :
    IsOddPer (potOpPer hlo hlt hρ ϱ p hp d Λ lam F Z) := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hs := (potOpPer_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z hZ_bd).1.of_norm
  rw [isOddPer_iff_negFlipPer]
  unfold potOpPer
  rw [negFlipPer.map_tsum hs, ← tsum_neg]
  refine tsum_congr fun n => ?_
  unfold potTermPer
  rw [← negFlipPer.integral_comp_comm
    (potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z), ← integral_neg]
  have hpre : (fun q : ℝ × ℝ => -q) ⁻¹' potRect d hi = potRect d hi := by
    ext ⟨r, s⟩
    change (-r ∈ Set.Icc (-d) d ∧ -s ∈ Set.Icc (-2 * hi) (2 * hi)) ↔
      (r ∈ Set.Icc (-d) d ∧ s ∈ Set.Icc (-2 * hi) (2 * hi))
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp_prod : MeasurePreserving (fun q : ℝ × ℝ => -q)
      (volume.restrict (potRect d hi)) (volume.restrict (potRect d hi)) := by
    have hmp : MeasurePreserving (fun q : ℝ × ℝ => -q) (volume : Measure (ℝ × ℝ)) volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
    conv_lhs => rw [← hpre]
    exact hmp.restrict_preimage (measurableSet_potRect d hi)
  have hstep : (∫ q in potRect d hi, -(potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q)) =
      ∫ q in potRect d hi, -(potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z (-q)) :=
    (hmp_prod.integral_comp (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun q => -(potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q))).symm
  rw [hstep]
  refine setIntegral_congr_fun (measurableSet_potRect d hi) fun q _ => ?_
  unfold potIntegrandPer
  have hprof_neg : (profJet i lo hi p hp q.2).negJet = -(profJet i lo hi p hp (-q.2)) := by
    have h1 := profJet_negJet (i := i) (lo := lo) (hi := hi) p hp hp_odd (-q.2)
    rwa [neg_neg] at h1
  rw [negFlipPer.map_smul, negFlipPer_mulJetConstPer,
    hprof_neg, negFlipPer_powConv,
    negFlipPer_diffPer, negFlipPer_diffPer,
    (isEvenPer_iff_negFlipPer F).1 hF, (isOddPer_iff_negFlipPer Z).1 hZ]
  have hpow_neg : ∀ (A B : WienerPer N ρ (JetC i lo hi)) (k : ℕ),
      powConvPer hρ A (-B) k = ((-1 : ℂ) ^ k) • powConvPer hρ A B k := by
    intro A B k
    induction k with
    | zero => simp [powConvPer]
    | succ m ih =>
      simp only [powConvPer]
      rw [ih, show -B = (-1 : ℂ) • B by simp, wienerPerConv_smul_left, wienerPerConv_smul_right,
        smul_smul, pow_succ, mul_comm]
  have hdiff_neg : diffPer hlo hlt Λ lam (-q.1) (-q.2) (-Z) =
      -(diffPer hlo hlt Λ lam (-q.1) (-q.2) Z) := by
    have h0 : diffPer hlo hlt Λ lam (-q.1) (-q.2) (-Z + Z) =
        diffPer hlo hlt Λ lam (-q.1) (-q.2) (-Z) + diffPer hlo hlt Λ lam (-q.1) (-q.2) Z :=
      diffPer_add hlo hlt Λ lam (-q.1) (-q.2) (-Z) Z
    have hz : diffPer hlo hlt Λ lam (-q.1) (-q.2) (0 : WienerPer N ρ (JetC i lo hi)) = 0 := by
      apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
      rw [diffPer_apply]
      have h0k : ((0 : WienerPer N ρ (JetC i lo hi)) : ℤ → JetC i lo hi) k = 0 :=
        (ae_perWeight_iff _).1 (Lp.coeFn_zero (JetC i lo hi) 1 (perWeightMeasure N ρ)) k
      dsimp only [diffPerFun]
      rw [h0k]
      split_ifs with hk
      · apply norm_eq_zero.1
        exact le_antisymm ((jetDiff_norm_le hlo hlt _ _ _ 0).trans (by simp)) (norm_nonneg _)
      · rfl
    rw [neg_add_cancel, hz] at h0
    exact eq_neg_of_add_eq_zero_left h0.symm
  rw [hdiff_neg, hpow_neg]
  have hsmul_mul : ∀ (g : JetC i lo hi) (c : ℂ) (v : WienerPer N ρ (JetC i lo hi)),
      mulJetConstPer g (c • v) = c • mulJetConstPer g v := by
    intro g c v
    apply Lp.ext; refine (ae_perWeight_iff _).2 fun k => ?_
    have h1 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c v) k
    have h2 := (ae_perWeight_iff _).1 (Lp.coeFn_smul c (mulJetConstPer g v)) k
    rw [mulJetConstPer_apply, h2, Pi.smul_apply, mulJetConstPer_apply, h1, Pi.smul_apply,
      JetC.mulJet_smul_right]
  rw [mulJetConstPer_neg_left, hsmul_mul]
  have hϱ : ϱ.toFun ((-q).1 / d) = ϱ.toFun (q.1 / d) := by
    change ϱ.toFun (-q.1 / d) = _; rw [neg_div, ϱ.even]
  have hK : Legendre.K1 n (-q) = (-1 : ℝ) ^ n * Legendre.K1 n q := Legendre.K1_neg n q
  rw [hϱ, hK]
  set V : WienerPer N ρ (JetC i lo hi) :=
    mulJetConstPer (profJet i lo hi p hp (-q.2))
      (powConvPer hρ (diffPer hlo hlt Λ lam (-q.1) (-q.2) F)
        (diffPer hlo hlt Λ lam (-q.1) (-q.2) Z) n)
  have hneg1 : ((-1 : ℂ) ^ n) • V = ((-1 : ℝ) ^ n) • V := by
    have hcast : ((-1 : ℂ) ^ n) = ((((-1 : ℝ) ^ n : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast]; rfl
  change (-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * Legendre.K1 n q) • -(((-1 : ℂ) ^ n) • V) =
    -((-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * ((-1 : ℝ) ^ n * Legendre.K1 n q)) • V)
  rw [hneg1, smul_neg, smul_smul, ← neg_smul, ← neg_smul]
  congr 1; ring

theorem potOpPer_continuousOn_lam (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    {d Λ Lmax : ℝ} (hd : 1 ≤ d) (hLmax : 0 ≤ Lmax)
    (F Z : WienerPer N ρ (JetC i lo hi))
    (hZ_bd : diffPerFactor i hlo hlt Λ Lmax * ‖Z‖ ≤ 1 / 2) :
    ContinuousOn (fun lam : ℝ => potOpPer hlo hlt hρ ϱ p hp d Λ lam F Z)
      (Set.Icc (-Lmax) Lmax) := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  set Mmax := diffPerFactor i hlo hlt Λ Lmax
  have hMmax : 0 ≤ Mmax := (diffPerFactor_pos i hlo hlt Λ Lmax).le
  have hM_le : ∀ lam ∈ Set.Icc (-Lmax) Lmax, diffPerFactor i hlo hlt Λ lam ≤ Mmax := fun lam hlam => by
    dsimp only [Mmax]
    unfold diffPerFactor
    have habs : |lam| ≤ Lmax := abs_le.2 hlam
    have hL : |Lmax| = Lmax := abs_of_nonneg hLmax
    have hC := (jetDiffConst_pos i hlo hlt).le
    rw [hL]; gcongr
  set Cpot := (1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)
  have hlog : 0 ≤ log d := Real.log_nonneg hd
  have hCpot : 0 ≤ Cpot := by positivity
  obtain ⟨hser_sum, _⟩ :=
    tsum_two_mul_add_two_mul_pow_le (mul_nonneg hMmax (norm_nonneg Z)) hZ_bd
  let u : ℕ → ℝ := fun n => (Cpot * Mmax * ‖F‖) * ((2 * (n : ℝ) + 2) * (Mmax * ‖Z‖) ^ n)
  have hu_sum : Summable u := hser_sum.mul_left _
  have hu_bd : ∀ n : ℕ, ∀ lam ∈ Set.Icc (-Lmax) Lmax,
      ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z‖ ≤ u n := fun n lam hlam => by
    have h1 := potTermPer_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam n F Z
    have hM := hM_le lam hlam
    have hM_nn := (diffPerFactor_pos i hlo hlt Λ lam).le
    calc ‖potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z‖
        ≤ Cpot * (2 * (n : ℝ) + 2) * (diffPerFactor i hlo hlt Λ lam) ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := h1
      _ ≤ Cpot * (2 * (n : ℝ) + 2) * Mmax ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by gcongr
      _ = u n := by dsimp only [u]; rw [mul_pow, pow_succ]; ring
  have hterm_cont : ∀ n : ℕ,
      ContinuousOn (fun lam : ℝ => potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z)
        (Set.Icc (-Lmax) Lmax) := by
    intro n lam₀ hlam₀
    unfold potTermPer
    have hrad := (integrableOn_inv_rad_rect hd hhi).1
    set K : ℝ := (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) * Mmax ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n
    refine tendsto_integral_filter_of_dominated_convergence (fun q => K * (Legendre.rad q)⁻¹) ?_ ?_
      (hrad.const_mul K) ?_
    · exact Eventually.of_forall fun lam =>
        (potIntegrandPer_aestronglyMeasurable hlo hlt hρ ϱ p hp d Λ lam n F Z).restrict
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
        ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
      have h1 := potIntegrandPer_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp d Λ lam n F Z hq_rect hq_nz
      have hM := hM_le lam hlam
      have hM_nn := (diffPerFactor_pos i hlo hlt Λ lam).le
      have hrad_nn : 0 ≤ (Legendre.rad q)⁻¹ := inv_nonneg.2 (Legendre.rad_nonneg q)
      exact h1.trans (by dsimp only [K]; gcongr)
    · filter_upwards [ae_restrict_mem (measurableSet_potRect d hi)] with q _
      have hcont_lam : Continuous (fun lam : ℝ =>
          potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q) := by
        unfold potIntegrandPer
        have hdF : Continuous (fun lam : ℝ => diffPer hlo hlt Λ lam q.1 q.2 F) :=
          cont_uncurry3 (F := fun l r s => diffPer hlo hlt Λ l r s F)
            (diffPer_continuous_params hlo hlt Λ F) continuous_id continuous_const continuous_const
        have hdZ : Continuous (fun lam : ℝ => diffPer hlo hlt Λ lam q.1 q.2 Z) :=
          cont_uncurry3 (F := fun l r s => diffPer hlo hlt Λ l r s Z)
            (diffPer_continuous_params hlo hlt Λ Z) continuous_id continuous_const continuous_const
        have hpow : Continuous (fun lam : ℝ =>
            powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F)
              (diffPer hlo hlt Λ lam q.1 q.2 Z) n) :=
          cont_uncurry2 (F := fun a b => powConvPer hρ a b n) (powConvPer_continuous hρ n) hdF hdZ
        have hmul : Continuous (fun lam : ℝ =>
            mulJetConstPer (profJet i lo hi p hp q.2)
              (powConvPer hρ (diffPer hlo hlt Λ lam q.1 q.2 F)
                (diffPer hlo hlt Λ lam q.1 q.2 Z) n)) :=
          cont_uncurry2 (F := mulJetConstPer) mulJetConstPer_continuous continuous_const hpow
        exact hmul.const_smul (-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * Legendre.K1 n q : ℝ)
      exact (hcont_lam.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact continuousOn_tsum hterm_cont hu_sum hu_bd

/-- **Exact physical-space integral identity for `potOpPer`**. -/
theorem potOpPer_eval_eq_integral (hi1 : 1 ≤ i) (hlo : 0 < lo) (hlt : lo < hi) (hρ : 0 ≤ ρ)
    (ϱ : GevreyBump) (p : ℝ → ℝ) (hp : ContDiff ℝ ∞ p)
    (hp_supp : ∀ y' : ℝ, y' ∉ Eset lo hi → p y' = 0)
    {d : ℝ} (hd : 1 ≤ d) (Λ lam : ℝ)
    {F Z : WienerPer N ρ (JetC i lo hi)}
    (hF_supp : HasFreqSupportPer N Λ F) (hZ_supp : HasFreqSupportPer N Λ Z)
    (hF_real : IsRealPer F) (hZ_real : IsRealPer Z)
    (hZ_bd : diffPerFactor i hlo hlt Λ lam * ‖Z‖ ≤ 1 / 2)
    (x : ℝ) (y : Eset lo hi) :
    ((wienerPerEval (potOpPer hlo hlt hρ ϱ p hp d Λ lam F Z) x).val 0 y).re =
      ∫ r in Set.Icc (-d) d, ∫ y' in Eset lo hi,
        (ϱ.toFun (r / d) / (2 * π *
          √(r ^ 2 + (y.1 - y' + (((wienerPerEval Z x).val 0 y).re -
            (if hy' : y' ∈ Eset lo hi then ((wienerPerEval Z (x - lam * r)).val 0 ⟨y', hy'⟩).re else 0))) ^ 2))) *
          p y' *
          ((if hy' : y' ∈ Eset lo hi then ((wienerPerEval F (x - lam * r)).val 0 ⟨y', hy'⟩).re else 0) -
            ((wienerPerEval F x).val 0 y).re) := by
  have hhi : 0 < hi := hlo.trans hlt
  obtain ⟨C_p, hCp_nn, hCp⟩ := profJet_norm_bounded_Icc (i := i) (lo := lo) (hi := hi) p hp hhi
  have hs := (potOpPer_summable_and_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp hd Λ lam F Z hZ_bd).1.of_norm
  let evC : WienerPer N ρ (JetC i lo hi) →L[ℂ] ℂ := wienerPerPtCLM hρ x y
  let evR : WienerPer N ρ (JetC i lo hi) →L[ℝ] ℝ := Complex.reCLM.comp (evC.restrictScalars ℝ)
  have hevR_apply : ∀ g : WienerPer N ρ (JetC i lo hi), evR g = ((wienerPerEval g x).val 0 y).re :=
    fun _ => rfl
  change evR (potOpPer hlo hlt hρ ϱ p hp d Λ lam F Z) = _
  unfold potOpPer
  rw [evR.map_tsum hs]
  have hterm_eq : ∀ n : ℕ, evR (potTermPer hlo hlt hρ ϱ p hp d Λ lam n F Z) =
      ∫ q in potRect d hi, evR (potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q) := fun n => by
    unfold potTermPer
    rw [← evR.integral_comp_comm (potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z)]
  simp_rw [hterm_eq]
  let ΔF : ℝ × ℝ → ℝ := fun q => ((wienerPerEval (diffPer hlo hlt Λ lam q.1 q.2 F) x).val 0 y).re
  let ΔZ : ℝ × ℝ → ℝ := fun q => ((wienerPerEval (diffPer hlo hlt Λ lam q.1 q.2 Z) x).val 0 y).re
  have hev_integrand : ∀ (n : ℕ) (q : ℝ × ℝ),
      evR (potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q) =
        (-(1 / (2 * π)) * ϱ.toFun (q.1 / d) * p (y.1 - q.2) * ΔF q) *
          (Legendre.K1 n q * (ΔZ q) ^ n) := by
    intro n q
    unfold potIntegrandPer
    rw [evR.map_smul, smul_eq_mul, hevR_apply]
    rw [mulJetConstPer_eval_zero hρ, powConvPer_eval_zero hρ]
    have hp_val : (profJet i lo hi p hp q.2).val 0 y = (p (y.1 - q.2) : ℂ) := by
      rw [profJet_val]; simp
    have hF_im : ((wienerPerEval (diffPer hlo hlt Λ lam q.1 q.2 F) x).val 0 y).im = 0 := by
      have hreal : IsRealPer (diffPer hlo hlt Λ lam q.1 q.2 F) := by
        rw [isRealPer_iff_conjFlipPer, conjFlipPer_diffPer,
          (isRealPer_iff_conjFlipPer F).1 hF_real]
      exact isRealPer_eval_im_zero hρ hreal x y
    have hZ_im : ((wienerPerEval (diffPer hlo hlt Λ lam q.1 q.2 Z) x).val 0 y).im = 0 := by
      have hreal : IsRealPer (diffPer hlo hlt Λ lam q.1 q.2 Z) := by
        rw [isRealPer_iff_conjFlipPer, conjFlipPer_diffPer,
          (isRealPer_iff_conjFlipPer Z).1 hZ_real]
      exact isRealPer_eval_im_zero hρ hreal x y
    have hFc : (wienerPerEval (diffPer hlo hlt Λ lam q.1 q.2 F) x).val 0 y = (ΔF q : ℂ) :=
      Complex.ext rfl (by simp [hF_im])
    have hZc : (wienerPerEval (diffPer hlo hlt Λ lam q.1 q.2 Z) x).val 0 y = (ΔZ q : ℂ) :=
      Complex.ext rfl (by simp [hZ_im])
    rw [hp_val, hFc, hZc]
    have hcast : ((p (y.1 - q.2) : ℂ) * ((ΔF q : ℂ) * (ΔZ q : ℂ) ^ n)) =
        (((p (y.1 - q.2) * (ΔF q * (ΔZ q) ^ n) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
    ring
  set M := diffPerFactor i hlo hlt Λ lam
  have hΔZ_le : ∀ q : ℝ × ℝ, |ΔZ q| ≤ min 1 (Legendre.rad q) * (M * ‖Z‖) := fun q => by
    have h1 : |ΔZ q| ≤ ‖(wienerPerEval (diffPer hlo hlt Λ lam q.1 q.2 Z) x).val 0 y‖ :=
      Complex.abs_re_le_norm _
    have h2 := norm_wienerPerEval_val_zero_le_smallNorm hi1 hρ
      (diffPer hlo hlt Λ lam q.1 q.2 Z) x y
    have h3 := wienerPerSmallNorm_diffPer_le hlo hlt Λ lam q.1 q.2 Z
    exact h1.trans (h2.trans (h3.trans_eq (mul_assoc _ _ _)))
  have hΔZ_lt_rad : ∀ {q : ℝ × ℝ}, q ≠ (0, 0) → |ΔZ q| < Legendre.rad q := fun {q} hq => by
    have hrad : 0 < Legendre.rad q := Legendre.rad_pos hq
    have h1 : |ΔZ q| ≤ (1 / 2 : ℝ) * Legendre.rad q :=
      (hΔZ_le q).trans (by
        calc min 1 (Legendre.rad q) * (M * ‖Z‖)
            ≤ Legendre.rad q * (1 / 2) :=
              mul_le_mul (min_le_right _ _) hZ_bd
                (mul_nonneg (diffPerFactor_pos i hlo hlt Λ lam).le (norm_nonneg Z)) hrad.le
          _ = (1 / 2 : ℝ) * Legendre.rad q := by ring)
    linarith
  have hΔF_le : ∀ q : ℝ × ℝ, |ΔF q| ≤ M * ‖F‖ := fun q => by
    have h1 : |ΔF q| ≤ ‖(wienerPerEval (diffPer hlo hlt Λ lam q.1 q.2 F) x).val 0 y‖ :=
      Complex.abs_re_le_norm _
    have h2 := norm_wienerPerEval_val_zero_le_smallNorm hi1 hρ
      (diffPer hlo hlt Λ lam q.1 q.2 F) x y
    have h3 := wienerPerSmallNorm_diffPer_le hlo hlt Λ lam q.1 q.2 F
    have hmin1 : min 1 (Legendre.rad q) ≤ 1 := min_le_left _ _
    have hMnn : 0 ≤ M * ‖F‖ := mul_nonneg (diffPerFactor_pos i hlo hlt Λ lam).le (norm_nonneg F)
    exact h1.trans (h2.trans (h3.trans (by
      calc min 1 (Legendre.rad q) * M * ‖F‖
          = min 1 (Legendre.rad q) * (M * ‖F‖) := by ring
        _ ≤ 1 * (M * ‖F‖) := mul_le_mul_of_nonneg_right hmin1 hMnn
        _ = M * ‖F‖ := one_mul _)))
  let fn : ℕ → ℝ × ℝ → ℝ := fun n q => evR (potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q)
  have hfn_meas : ∀ n : ℕ, AEStronglyMeasurable (fn n) (volume.restrict (potRect d hi)) := fun n =>
    evR.continuous.comp_aestronglyMeasurable
      (potIntegrandPer_aestronglyMeasurable hlo hlt hρ ϱ p hp d Λ lam n F Z).restrict
  have hfn_lintegral : (∑' n : ℕ, ∫⁻ q in potRect d hi, ‖fn n q‖ₑ) ≠ ⊤ := by
    obtain ⟨hrad_int, hrad_le⟩ := integrableOn_inv_rad_rect hd hhi
    set Cpot := (1 / (2 * π)) * C_p * (16 * √(2 * hi) + 8 * hi) * (1 + log d)
    have hMnn : 0 ≤ M := (diffPerFactor_pos i hlo hlt Λ lam).le
    have hlog : 0 ≤ log d := Real.log_nonneg hd
    have hCpot : 0 ≤ Cpot := by positivity
    obtain ⟨hser_sum, _⟩ := tsum_two_mul_add_two_mul_pow_le (mul_nonneg hMnn (norm_nonneg Z)) hZ_bd
    have hbound_n : ∀ n : ℕ, (∫⁻ q in potRect d hi, ‖fn n q‖ₑ) ≤
        ENNReal.ofReal ((‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n)) := by
      intro n
      have hint_n := (potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z).norm
      have hfn_int : Integrable (fun q => ‖fn n q‖) (volume.restrict (potRect d hi)) :=
        (evR.integrable_comp (potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z)).norm
      rw [← ofReal_integral_norm_eq_lintegral_eNorm
        (evR.integrable_comp (potIntegrandPer_integrableOn hi1 hlo hlt hρ ϱ p hp hd Λ lam n F Z))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (∫ q in potRect d hi, ‖fn n q‖) ≤
          ‖evR‖ * ∫ q in potRect d hi, ‖potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q‖ := by
        rw [← integral_const_mul]
        exact integral_mono hfn_int (hint_n.const_mul ‖evR‖) fun q => evR.le_opNorm _
      have h2 : (∫ q in potRect d hi, ‖potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q‖) ≤
          Cpot * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by
        set K := (1 / (2 * π)) * C_p * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n
        have hK_nn : 0 ≤ K := by positivity
        have hmono : (∫ q in potRect d hi, ‖potIntegrandPer hlo hlt hρ ϱ p hp d Λ lam n F Z q‖) ≤
            ∫ q in potRect d hi, K * (Legendre.rad q)⁻¹ := by
          refine integral_mono_ae hint_n (hrad_int.const_mul K) ?_
          filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
            ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
          exact (potIntegrandPer_norm_le hi1 hlo hlt hρ ϱ p hp hCp_nn hCp d Λ lam n F Z hq_rect hq_nz).trans
            (by dsimp [K, M]; ring_nf; exact le_rfl)
        refine hmono.trans ?_
        rw [integral_const_mul]
        calc K * (∫ q in potRect d hi, (Legendre.rad q)⁻¹)
            ≤ K * ((16 * √(2 * hi) + 8 * hi) * (1 + log d)) :=
              mul_le_mul_of_nonneg_left hrad_le hK_nn
          _ = Cpot * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n := by
              dsimp only [K, Cpot]; ring
      calc (∫ q in potRect d hi, ‖fn n q‖)
          ≤ ‖evR‖ * (Cpot * (2 * (n : ℝ) + 2) * M ^ (n + 1) * ‖F‖ * ‖Z‖ ^ n) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = (‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n) := by
            rw [mul_pow, pow_succ]; ring
    have hsum_real : Summable (fun n : ℕ =>
        (‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n)) :=
      hser_sum.mul_left _
    have hlt_top : (∑' n : ℕ, ∫⁻ q in potRect d hi, ‖fn n q‖ₑ) < ⊤ := by
      calc (∑' n : ℕ, ∫⁻ q in potRect d hi, ‖fn n q‖ₑ)
          ≤ ∑' n : ℕ, ENNReal.ofReal ((‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n)) :=
            tsum_le_tsum hbound_n
        _ = ENNReal.ofReal (∑' n : ℕ, (‖evR‖ * Cpot * M * ‖F‖) * ((2 * (n : ℝ) + 2) * (M * ‖Z‖) ^ n)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact hlt_top.ne
  rw [← integral_tsum hfn_meas hfn_lintegral]
  let G : ℝ × ℝ → ℝ := fun q =>
    (ϱ.toFun (q.1 / d) / (2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2))) * p (y.1 - q.2) * (-ΔF q)
  have hsum_eq_G : ∀ᵐ q ∂(volume.restrict (potRect d hi)), (∑' n : ℕ, fn n q) = G q := by
    filter_upwards [ae_restrict_of_ae ae_ne_zero_prod] with q hq
    simp_rw [fn, hev_integrand]
    rw [tsum_mul_left, (Legendre.hasSum_inv_sqrt_add hq (hΔZ_lt_rad hq)).tsum_eq]
    dsimp only [G]; ring
  rw [integral_congr_ae hsum_eq_G]
  have hG_int : IntegrableOn G (potRect d hi) volume := by
    have hG_meas : AEStronglyMeasurable G (volume.restrict (potRect d hi)) :=
      (AEStronglyMeasurable.tsum (fun n => hfn_meas n)).congr hsum_eq_G
    obtain ⟨hrad_int, _⟩ := integrableOn_inv_rad_rect hd hhi
    have hMp : ∀ s ∈ Set.Icc (-2 * hi) (2 * hi), |p (y.1 - s)| ≤ C_p := fun s hs => by
      have h1 : |p (y.1 - s)| = ‖(profJet i lo hi p hp s).val 0 y‖ := by
        rw [profJet_val]; simp [Complex.norm_real]
      rw [h1]
      have h2 : ‖(profJet i lo hi p hp s).val 0 y‖ ≤ ‖profJet i lo hi p hp s‖ := by
        simpa using JetC.apply_norm_le (profJet i lo hi p hp s) 0 y
      exact h2.trans (hCp s hs)
    set KG : ℝ := (1 / π) * C_p * (M * ‖F‖)
    refine (hrad_int.const_mul KG).mono' hG_meas ?_
    filter_upwards [ae_restrict_mem (measurableSet_potRect d hi),
      ae_restrict_of_ae ae_ne_zero_prod] with q hq_rect hq_nz
    dsimp only [G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_div,
      abs_of_nonneg (ϱ.range _).1,
      abs_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) (Real.sqrt_nonneg _))]
    have hrad_pos : 0 < Legendre.rad q := Legendre.rad_pos hq_nz
    have hΔZ_half : |ΔZ q| ≤ (1 / 2 : ℝ) * Legendre.rad q :=
      (hΔZ_le q).trans (by
        calc min 1 (Legendre.rad q) * (M * ‖Z‖)
            ≤ Legendre.rad q * (1 / 2) :=
              mul_le_mul (min_le_right _ _) hZ_bd
                (mul_nonneg (diffPerFactor_pos i hlo hlt Λ lam).le (norm_nonneg Z)) hrad_pos.le
          _ = (1 / 2 : ℝ) * Legendre.rad q := by ring)
    have hsqrt_ge : (1 / 2 : ℝ) * Legendre.rad q ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) := by
      have htri : Legendre.rad q ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) + |ΔZ q| := by
        have hsq' : (Legendre.rad q) ^ 2 ≤ (√(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) + |ΔZ q|) ^ 2 := by
          have hnn : 0 ≤ q.1 ^ 2 + (q.2 + ΔZ q) ^ 2 := by positivity
          have hrad2 : (Legendre.rad q) ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
          have hq2' : |q.2 + ΔZ q| ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])
          have hcross' : -2 * (q.2 + ΔZ q) * ΔZ q ≤ 2 * |q.2 + ΔZ q| * |ΔZ q| := by
            have hle := neg_abs_le (2 * (q.2 + ΔZ q) * ΔZ q)
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
            linarith
          rw [add_sq, Real.sq_sqrt hnn, sq_abs, hrad2]
          have hmul_le : |q.2 + ΔZ q| * |ΔZ q| ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) * |ΔZ q| :=
            mul_le_mul_of_nonneg_right hq2' (abs_nonneg _)
          nlinarith
        have hnonneg : 0 ≤ √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) + |ΔZ q| := by positivity
        nlinarith [sq_nonneg (Legendre.rad q - (√(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) + |ΔZ q|))]
      linarith
    have hinv_le : (2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2))⁻¹ ≤ (1 / π) * (Legendre.rad q)⁻¹ := by
      have hpos : 0 < π * Legendre.rad q := by positivity
      have hden : π * Legendre.rad q ≤ 2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsqrt_ge (by positivity : (0 : ℝ) ≤ 2 * π)
        linarith
      calc (2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2))⁻¹
          ≤ (π * Legendre.rad q)⁻¹ := inv_anti₀ hpos hden
        _ = (1 / π) * (Legendre.rad q)⁻¹ := by rw [mul_inv, one_div]
    calc ϱ.toFun (q.1 / d) / (2 * π * √(q.1 ^ 2 + (q.2 + ΔZ q) ^ 2)) * |p (y.1 - q.2)| * |ΔF q|
        ≤ 1 * ((1 / π) * (Legendre.rad q)⁻¹) * C_p * (M * ‖F‖) := by
          rw [div_eq_mul_inv]
          gcongr
          · exact (ϱ.range _).2
          · exact hMp q.2 hq_rect.2
          · exact hΔF_le q
      _ = KG * (Legendre.rad q)⁻¹ := by dsimp only [KG]; ring
  rw [potRect, Measure.volume_eq_prod, MeasureTheory.setIntegral_prod G
    (by rwa [← Measure.volume_eq_prod])]
  refine setIntegral_congr_fun measurableSet_Icc fun r _ => ?_
  let φEquiv : ℝ ≃ᵐ ℝ := (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft y.1)
  have hφ_eq : ∀ s : ℝ, φEquiv s = y.1 - s := fun s => by
    change y.1 + (-s) = y.1 - s; ring
  have hmp_s : MeasurePreserving φEquiv (volume.restrict (Set.Icc (-2 * hi) (2 * hi)))
      (volume.restrict (Set.Icc (y.1 - 2 * hi) (y.1 + 2 * hi))) := by
    have hmp0 : MeasurePreserving φEquiv volume volume :=
      (measurePreserving_add_left volume y.1).comp (Measure.measurePreserving_neg volume)
    have hpre : φEquiv ⁻¹' Set.Icc (y.1 - 2 * hi) (y.1 + 2 * hi) = Set.Icc (-2 * hi) (2 * hi) := by
      ext s; simp only [Set.mem_preimage, Set.mem_Icc, hφ_eq]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [← hpre]
    exact hmp0.restrict_preimage measurableSet_Icc
  let H : ℝ → ℝ := fun y' =>
    (ϱ.toFun (r / d) / (2 * π *
      √(r ^ 2 + (y.1 - y' + (((wienerPerEval Z x).val 0 y).re -
        (if hy' : y' ∈ Eset lo hi then ((wienerPerEval Z (x - lam * r)).val 0 ⟨y', hy'⟩).re else 0))) ^ 2))) *
      p y' *
      ((if hy' : y' ∈ Eset lo hi then ((wienerPerEval F (x - lam * r)).val 0 ⟨y', hy'⟩).re else 0) -
        ((wienerPerEval F x).val 0 y).re)
  have hG_eq_H : ∀ s : ℝ, G (r, s) = H (φEquiv s) := fun s => by
    dsimp only [G, H]
    rw [hφ_eq]
    by_cases hys : y.1 - s ∈ Eset lo hi
    · have hsub_s : y.1 - (y.1 - s) = s := by ring
      have hZ_eq : ΔZ (r, s) = ((wienerPerEval Z x).val 0 y).re -
          ((wienerPerEval Z (x - lam * r)).val 0 ⟨y.1 - s, hys⟩).re := by
        dsimp only [ΔZ]
        rw [diffPer_eval_zero hlo hlt hρ hZ_supp x y hys, Complex.sub_re]
      have hF_eq : -(ΔF (r, s)) = ((wienerPerEval F (x - lam * r)).val 0 ⟨y.1 - s, hys⟩).re -
          ((wienerPerEval F x).val 0 y).re := by
        dsimp only [ΔF]
        rw [diffPer_eval_zero hlo hlt hρ hF_supp x y hys, Complex.sub_re]; ring
      simp only [hys, ↓reduceDIte]
      rw [hsub_s, hZ_eq, hF_eq]
    · simp [hp_supp (y.1 - s) hys]
  simp_rw [hG_eq_H]
  rw [hmp_s.integral_comp φEquiv.measurableEmbedding H]
  have hE_sub : Eset lo hi ⊆ Set.Icc (y.1 - 2 * hi) (y.1 + 2 * hi) := by
    intro y' hy'
    have hy_abs : |y.1| ≤ hi := y.2.2
    have hy'_abs : |y'| ≤ hi := hy'.2
    rw [abs_le] at hy_abs hy'_abs
    exact ⟨by linarith, by linarith⟩
  exact setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_Icc.nullMeasurableSet hE_sub
    (ae_of_all _ fun y' hy' => by
      dsimp only [H]; simp [hp_supp y' hy'.2])

end PerPotential

end SQG.Slow
