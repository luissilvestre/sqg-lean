/-
Helper for `Sqg/Strip/Graphs.lean` (`scalar_of_graph`): the inverse function theorem in the
vertical variable, on a closed interval of labels, with the inverse clamped at the two ends.

Let `G(w, y)` be `C¹` on `W × [α, β]` (derivatives within this set; `W` is an arbitrary set of
parameters) with `G(w, y') - G(w, y) ≥ (y' - y)/2` for `y ≤ y'`. For `w ∈ W` and `Y ∈ ℝ` the
*clamped inverse* `c(w, Y) ∈ [α, β]` is the solution of `G(w, c) = Y` when there is one, `α` when
`Y < G(w, α)` and `β` when `Y > G(w, β)`. It is Lipschitz but not differentiable where the
clamping starts. If `b` is `C¹` with `b'(α) = b'(β) = 0` then `b ∘ c` is `C¹` on `W × ℝ`, and
its derivative is `b'(c) (dY - ∂_w G dw) / ∂_y G`.

No extension of `G` outside `W × [α, β]` is used: differentiability is proved directly from the
definition, so that parameters on the boundary of `W` (the endpoints of a time interval) need no
special treatment.
-/
import Mathlib

open Set Filter Asymptotics Topology

noncomputable section

namespace SQG.ClampInv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `c` is the clamped inverse of `G(w, ·)` on `[α, β]` at the level `Y`. -/
def IsClampInv (G : F × ℝ → ℝ) (α β : ℝ) (w : F) (Y c : ℝ) : Prop :=
  c ∈ Icc α β ∧ (Y = G (w, c) ∨ (c = α ∧ Y < G (w, α)) ∨ (c = β ∧ G (w, β) < Y))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The clamped inverse exists when `G(w, ·)` is continuous on `[α, β]`. -/
theorem exists_isClampInv {G : F × ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β) {w : F}
    (hc : ContinuousOn (fun y => G (w, y)) (Icc α β)) (Y : ℝ) : ∃ c, IsClampInv G α β w Y c := by
  rcases lt_or_ge Y (G (w, α)) with h1 | h1
  · exact ⟨α, left_mem_Icc.2 hαβ, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
  rcases lt_or_ge (G (w, β)) Y with h2 | h2
  · exact ⟨β, right_mem_Icc.2 hαβ, Or.inr (Or.inr ⟨rfl, h2⟩)⟩
  obtain ⟨c, hcI, hcY⟩ := intermediate_value_Icc hαβ hc ⟨h1, h2⟩
  exact ⟨c, hcI, Or.inl hcY.symm⟩

/-- The standing assumptions. -/
structure Hyp (W : Set F) (α β : ℝ) (G : F × ℝ → ℝ) (G' : F × ℝ → (F × ℝ →L[ℝ] ℝ))
    (b b' : ℝ → ℝ) : Prop where
  lt : α < β
  hG : ∀ p ∈ W ×ˢ Icc α β, HasFDerivWithinAt G (G' p) (W ×ˢ Icc α β) p
  hG' : ContinuousOn G' (W ×ˢ Icc α β)
  mono : ∀ w ∈ W, ∀ y ∈ Icc α β, ∀ y' ∈ Icc α β, y ≤ y' → (y' - y) / 2 ≤ G (w, y') - G (w, y)
  hb : ∀ y, HasDerivAt b (b' y) y
  hb' : Continuous b'
  b'α : b' α = 0
  b'β : b' β = 0

/-- The derivative of `b ∘ c`. -/
def L (G' : F × ℝ → (F × ℝ →L[ℝ] ℝ)) (b' : ℝ → ℝ) (c : F × ℝ → ℝ) (a : F × ℝ) :
    F × ℝ →L[ℝ] ℝ :=
  (b' (c a) / G' (a.1, c a) (0, 1)) •
    (ContinuousLinearMap.snd ℝ F ℝ -
      (G' (a.1, c a)).comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ)))

variable {W : Set F} {α β : ℝ} {G : F × ℝ → ℝ} {G' : F × ℝ → (F × ℝ →L[ℝ] ℝ)} {b b' : ℝ → ℝ}

namespace Hyp

variable (H : Hyp W α β G G' b b')
include H

/-- `c` is `2`-Lipschitz in `Y` and inverts `G`. -/
theorem lip {w : F} (hw : w ∈ W) {Y c : ℝ} (hc : IsClampInv G α β w Y c) {y : ℝ}
    (hy : y ∈ Icc α β) : |c - y| ≤ 2 * |Y - G (w, y)| := by
  obtain ⟨hcI, hc | ⟨rfl, hc⟩ | ⟨rfl, hc⟩⟩ := hc
  · subst hc
    rcases le_total c y with h | h
    · have := H.mono w hw c hcI y hy h
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have := H.mono w hw y hy c hcI h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  · have := H.mono w hw c hcI y hy hy.1
    rw [abs_of_nonpos (by linarith [hy.1]), abs_of_nonpos (by linarith [hy.1])]
    linarith
  · have := H.mono w hw y hy c hcI hy.2
    rw [abs_of_nonneg (by linarith [hy.2]), abs_of_nonneg (by linarith [hy.2])]
    linarith

/-- Restriction to a horizontal slice. -/
theorem hasFDerivWithinAt_slice {y : ℝ} (hy : y ∈ Icc α β) {a₀ : F × ℝ} (ha₀ : a₀ ∈ W ×ˢ univ) :
    HasFDerivWithinAt (fun a : F × ℝ => G (a.1, y))
      ((G' (a₀.1, y)).comp ((ContinuousLinearMap.fst ℝ F ℝ).prod 0)) (W ×ˢ (univ : Set ℝ)) a₀ := by
  have h1 : HasFDerivWithinAt (fun a : F × ℝ => (a.1, y))
      ((ContinuousLinearMap.fst ℝ F ℝ).prod 0) (W ×ˢ (univ : Set ℝ)) a₀ :=
    (hasFDerivAt_fst.prodMk (hasFDerivAt_const y a₀)).hasFDerivWithinAt
  have hm : MapsTo (fun a : F × ℝ => (a.1, y)) (W ×ˢ (univ : Set ℝ)) (W ×ˢ Icc α β) :=
    fun a ha => ⟨ha.1, hy⟩
  exact (H.hG (a₀.1, y) ⟨ha₀.1, hy⟩).comp a₀ h1 hm

theorem half_le_dy {p : F × ℝ} (hp : p ∈ W ×ˢ Icc α β) : 1 / 2 ≤ G' p (0, 1) := by
  obtain ⟨w, y⟩ := p
  have h1 : HasDerivWithinAt (fun t : ℝ => (w, t)) ((0 : F), (1 : ℝ)) (Icc α β) y :=
    (hasDerivWithinAt_const y (Icc α β) w).prodMk (hasDerivWithinAt_id y (Icc α β))
  have h2 : HasDerivWithinAt (fun t : ℝ => G (w, t)) (G' (w, y) (0, 1)) (Icc α β) y :=
    (H.hG (w, y) hp).comp_hasDerivWithinAt y h1 (fun t ht => ⟨hp.1, ht⟩)
  have h3 : HasDerivWithinAt (fun t : ℝ => G (w, t) - t / 2) (G' (w, y) (0, 1) - 1 / 2)
      (Icc α β) y := by
    convert h2.sub ((hasDerivWithinAt_id y (Icc α β)).div_const 2) using 1
    ext t; simp
  have hmono : MonotoneOn (fun t : ℝ => G (w, t) - t / 2) (Icc α β) := by
    intro t ht t' ht' htt'
    have := H.mono w hp.1 t ht t' ht' htt'
    simp only
    linarith
  have := hmono.derivWithin_nonneg (x := y)
  rw [h3.derivWithin (uniqueDiffOn_Icc H.lt y hp.2)] at this
  linarith

theorem continuousOn_slice {w : F} (hw : w ∈ W) :
    ContinuousOn (fun y => G (w, y)) (Icc α β) := by
  intro y hy
  have h1 : HasDerivWithinAt (fun t : ℝ => (w, t)) ((0 : F), (1 : ℝ)) (Icc α β) y :=
    (hasDerivWithinAt_const y (Icc α β) w).prodMk (hasDerivWithinAt_id y (Icc α β))
  have hm : MapsTo (fun t : ℝ => (w, t)) (Icc α β) (W ×ˢ Icc α β) := fun t ht => ⟨hw, ht⟩
  exact ((H.hG (w, y) ⟨hw, hy⟩).comp_hasDerivWithinAt y h1 hm).continuousWithinAt

/-- A clamped inverse exists. -/
theorem exists_c :
    ∃ c : F × ℝ → ℝ, ∀ a ∈ W ×ˢ (univ : Set ℝ), IsClampInv G α β a.1 a.2 (c a) := by
  classical
  have : ∀ a : F × ℝ, ∃ c, a ∈ W ×ˢ (univ : Set ℝ) → IsClampInv G α β a.1 a.2 c := by
    intro a
    by_cases ha : a ∈ W ×ˢ (univ : Set ℝ)
    · obtain ⟨c, hc⟩ := exists_isClampInv H.lt.le (H.continuousOn_slice ha.1) a.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose c hc using this
  exact ⟨c, hc⟩

variable {c : F × ℝ → ℝ} (hc : ∀ a ∈ W ×ˢ (univ : Set ℝ), IsClampInv G α β a.1 a.2 (c a))
include hc

theorem isBigO {a₀ : F × ℝ} (ha₀ : a₀ ∈ W ×ˢ (univ : Set ℝ)) :
    (fun a => c a - c a₀) =O[𝓝[W ×ˢ (univ : Set ℝ)] a₀] (fun a => a - a₀) := by
  have hc₀ := hc a₀ ha₀
  have hcI := hc₀.1
  obtain hex | ⟨hcα, hlt⟩ | ⟨hcβ, hlt⟩ := hc₀.2
  · -- the exact case
    have h1 : (fun a : F × ℝ => a.2 - G (a.1, c a₀)) =O[𝓝[W ×ˢ (univ : Set ℝ)] a₀]
        (fun a => a - a₀) := by
      have e1 : (fun a : F × ℝ => a.2 - a₀.2) =O[𝓝[W ×ˢ (univ : Set ℝ)] a₀] (fun a => a - a₀) :=
        isBigO_snd_prod' (f' := fun a : F × ℝ => a - a₀)
      have e2 := (H.hasFDerivWithinAt_slice hcI ha₀).isBigO_sub
      refine (e1.sub e2).congr_left fun a => ?_
      simp only [hex]
      ring
    refine IsBigO.trans (IsBigO.of_bound 2 ?_) h1
    filter_upwards [self_mem_nhdsWithin] with a ha
    simpa [Real.norm_eq_abs] using H.lip ha.1 (hc a ha) hcI
  · -- strictly clamped at `α`
    have hcont : ContinuousWithinAt (fun a : F × ℝ => G (a.1, α) - a.2) (W ×ˢ (univ : Set ℝ)) a₀ :=
      (H.hasFDerivWithinAt_slice (left_mem_Icc.2 H.lt.le) ha₀).continuousWithinAt.sub
        continuous_snd.continuousWithinAt
    have hev : ∀ᶠ a in 𝓝[W ×ˢ (univ : Set ℝ)] a₀, 0 < G (a.1, α) - a.2 :=
      hcont.eventually (lt_mem_nhds (by linarith))
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hev, self_mem_nhdsWithin] with a ha haW
    have hca := hc a haW
    have : c a = α := by
      obtain h | ⟨h, -⟩ | ⟨h, h'⟩ := hca.2
      · have h0 := H.mono a.1 haW.1 α (left_mem_Icc.2 H.lt.le) (c a) hca.1 hca.1.1
        rw [h] at ha
        linarith [hca.1.1]
      · exact h
      · have h0 := H.mono a.1 haW.1 α (left_mem_Icc.2 H.lt.le) β (right_mem_Icc.2 H.lt.le)
          H.lt.le
        linarith [H.lt]
    simp [this, hcα]
  · -- strictly clamped at `β`
    have hcont : ContinuousWithinAt (fun a : F × ℝ => a.2 - G (a.1, β)) (W ×ˢ (univ : Set ℝ)) a₀ :=
      continuous_snd.continuousWithinAt.sub
        (H.hasFDerivWithinAt_slice (right_mem_Icc.2 H.lt.le) ha₀).continuousWithinAt
    have hev : ∀ᶠ a in 𝓝[W ×ˢ (univ : Set ℝ)] a₀, 0 < a.2 - G (a.1, β) :=
      hcont.eventually (lt_mem_nhds (by linarith))
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hev, self_mem_nhdsWithin] with a ha haW
    have hca := hc a haW
    have : c a = β := by
      obtain h | ⟨h, h'⟩ | ⟨h, -⟩ := hca.2
      · have h0 := H.mono a.1 haW.1 (c a) hca.1 β (right_mem_Icc.2 H.lt.le) hca.1.2
        rw [h] at ha
        linarith [hca.1.2]
      · have h0 := H.mono a.1 haW.1 α (left_mem_Icc.2 H.lt.le) β (right_mem_Icc.2 H.lt.le)
          H.lt.le
        linarith [H.lt]
      · exact h
    simp [this, hcβ]

theorem tendsto {a₀ : F × ℝ} (ha₀ : a₀ ∈ W ×ˢ (univ : Set ℝ)) :
    Tendsto c (𝓝[W ×ˢ (univ : Set ℝ)] a₀) (𝓝 (c a₀)) := by
  have h1 : Tendsto (fun a : F × ℝ => a - a₀) (𝓝[W ×ˢ (univ : Set ℝ)] a₀) (𝓝 0) := by
    have : Tendsto (fun a : F × ℝ => a - a₀) (𝓝 a₀) (𝓝 (a₀ - a₀)) :=
      (continuous_id.sub continuous_const).tendsto a₀
    rw [sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (H.isBigO hc ha₀).trans_tendsto h1
  have h3 := h2.add_const (c a₀)
  simpa using h3

theorem continuousOn_c : ContinuousOn c (W ×ˢ (univ : Set ℝ)) := fun _ ha => H.tendsto hc ha

/-- **The derivative of `b ∘ c`.** -/
theorem hasFDerivWithinAt {a₀ : F × ℝ} (ha₀ : a₀ ∈ W ×ˢ (univ : Set ℝ)) :
    HasFDerivWithinAt (fun a => b (c a)) (L G' b' c a₀) (W ×ˢ (univ : Set ℝ)) a₀ := by
  have hc₀ := hc a₀ ha₀
  have hbigO := H.isBigO hc ha₀
  have htend := H.tendsto hc ha₀
  by_cases hb0 : b' (c a₀) = 0
  · -- the derivative vanishes: `c` is Lipschitz and `b(y) - b(c₀) = o(y - c₀)`
    have hL : L G' b' c a₀ = 0 := by simp [L, hb0]
    rw [hL, hasFDerivWithinAt_iff_isLittleO]
    have h1 := ((hasDerivAt_iff_isLittleO.1 (H.hb (c a₀))).comp_tendsto htend).trans_isBigO hbigO
    refine h1.congr_left fun a => ?_
    simp [hb0]
  · -- `c₀` is in the interior, the level is attained nearby, and `c` is differentiable
    have hcα : c a₀ ≠ α := fun h => hb0 (h ▸ H.b'α)
    have hcβ : c a₀ ≠ β := fun h => hb0 (h ▸ H.b'β)
    have hcIoo : c a₀ ∈ Ioo α β :=
      ⟨lt_of_le_of_ne hc₀.1.1 (Ne.symm hcα), lt_of_le_of_ne hc₀.1.2 hcβ⟩
    have hex₀ : a₀.2 = G (a₀.1, c a₀) := by
      obtain h | ⟨h, -⟩ | ⟨h, -⟩ := hc₀.2
      · exact h
      · exact absurd h hcα
      · exact absurd h hcβ
    have hev : ∀ᶠ a in 𝓝[W ×ˢ (univ : Set ℝ)] a₀, a.2 = G (a.1, c a) := by
      filter_upwards [htend (Ioo_mem_nhds hcIoo.1 hcIoo.2), self_mem_nhdsWithin] with a ha haW
      obtain h | ⟨h, -⟩ | ⟨h, -⟩ := (hc a haW).2
      · exact h
      · exact absurd h ha.1.ne'
      · exact absurd h ha.2.ne
    have hp₀S : (a₀.1, c a₀) ∈ W ×ˢ Icc α β := ⟨ha₀.1, hc₀.1⟩
    obtain ⟨A, hA⟩ : ∃ A, A = G' (a₀.1, c a₀) := ⟨_, rfl⟩
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = A (0, 1) := ⟨_, rfl⟩
    have hGA : HasFDerivWithinAt G A (W ×ˢ Icc α β) (a₀.1, c a₀) := hA ▸ H.hG _ hp₀S
    have hκpos : 0 < κ := by
      have := H.half_le_dy hp₀S
      rw [← hA, ← hκ] at this
      linarith
    -- the remainder of `G` along `a ↦ (a.1, c a)`
    have hφ : Tendsto (fun a : F × ℝ => (a.1, c a)) (𝓝[W ×ˢ (univ : Set ℝ)] a₀)
        (𝓝[W ×ˢ Icc α β] (a₀.1, c a₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (continuous_fst.continuousWithinAt.tendsto).prodMk_nhds htend
      · filter_upwards [self_mem_nhdsWithin] with a ha
        exact ⟨ha.1, (hc a ha).1⟩
    have hφO : (fun a : F × ℝ => (a.1, c a) - (a₀.1, c a₀)) =O[𝓝[W ×ˢ (univ : Set ℝ)] a₀]
        (fun a => a - a₀) := by
      have e1 : (fun a : F × ℝ => a.1 - a₀.1) =O[𝓝[W ×ˢ (univ : Set ℝ)] a₀] (fun a => a - a₀) :=
        isBigO_fst_prod' (f' := fun a : F × ℝ => a - a₀)
      exact e1.prod_left hbigO
    have hr := (((hasFDerivWithinAt_iff_isLittleO.1 hGA).comp_tendsto hφ).trans_isBigO hφO)
    -- `c` is differentiable
    have hc' : HasFDerivWithinAt c (κ⁻¹ • (ContinuousLinearMap.snd ℝ F ℝ -
        A.comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ))))
        (W ×ˢ (univ : Set ℝ)) a₀ := by
      rw [hasFDerivWithinAt_iff_isLittleO]
      refine (hr.const_mul_left (-κ⁻¹)).congr' ?_ EventuallyEq.rfl
      filter_upwards [hev] with a ha
      have hsplit : A ((a.1, c a) - (a₀.1, c a₀)) = A (a.1 - a₀.1, 0) + (c a - c a₀) * κ := by
        have : (((a.1, c a) : F × ℝ) - (a₀.1, c a₀)) =
            (a.1 - a₀.1, 0) + (c a - c a₀) • ((0 : F), (1 : ℝ)) := by
          ext <;> simp
        rw [this, map_add, map_smul, smul_eq_mul, hκ]
      simp only [Function.comp_apply, hsplit, smul_apply,
        sub_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.inl_apply, Prod.snd_sub, Prod.fst_sub,
        smul_eq_mul]
      rw [ha, hex₀]
      field_simp
      ring
    have := (H.hb (c a₀)).comp_hasFDerivWithinAt a₀ hc'
    have hL : L G' b' c a₀ = b' (c a₀) • (κ⁻¹ • (ContinuousLinearMap.snd ℝ F ℝ -
        A.comp ((ContinuousLinearMap.inl ℝ F ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ)))) := by
      rw [smul_smul, L, div_eq_mul_inv, hκ, hA]
    rw [hL]
    exact this

/-- The derivative is continuous. -/
theorem continuousOn_L : ContinuousOn (L G' b' c) (W ×ˢ (univ : Set ℝ)) := by
  have hφ : ContinuousOn (fun a : F × ℝ => (a.1, c a)) (W ×ˢ (univ : Set ℝ)) :=
    continuous_fst.continuousOn.prodMk (H.continuousOn_c hc)
  have hmaps : MapsTo (fun a : F × ℝ => (a.1, c a)) (W ×ˢ (univ : Set ℝ)) (W ×ˢ Icc α β) :=
    fun a ha => ⟨ha.1, (hc a ha).1⟩
  have hG'φ : ContinuousOn (fun a : F × ℝ => G' (a.1, c a)) (W ×ˢ (univ : Set ℝ)) :=
    H.hG'.comp hφ hmaps
  have hκ : ContinuousOn (fun a : F × ℝ => G' (a.1, c a) (0, 1)) (W ×ˢ (univ : Set ℝ)) :=
    hG'φ.clm_apply continuousOn_const
  have hb'c : ContinuousOn (fun a : F × ℝ => b' (c a)) (W ×ˢ (univ : Set ℝ)) :=
    H.hb'.comp_continuousOn (H.continuousOn_c hc)
  refine ContinuousOn.smul (hb'c.div hκ fun a ha => ?_) (continuousOn_const.sub ?_)
  · have := H.half_le_dy (hmaps ha)
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) this)
  · exact hG'φ.clm_comp continuousOn_const

/-- `b ∘ c` is `C¹`. -/
theorem contDiffOn (hΩ : UniqueDiffOn ℝ (W ×ˢ (univ : Set ℝ))) :
    ContDiffOn ℝ 1 (fun a => b (c a)) (W ×ˢ (univ : Set ℝ)) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hΩ]
  exact ⟨by simp, L G' b' c, contDiffOn_zero.2 (H.continuousOn_L hc),
    fun a ha => H.hasFDerivWithinAt hc ha⟩

end Hyp

end SQG.ClampInv
