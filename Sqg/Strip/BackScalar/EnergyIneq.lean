/-
Core PDE building blocks for Lemma 13.1 (`SQG.backscalar`, `sqg.tex` §13.2):
1. `contDiffOn_one_of_partials`: `ContDiffOn ℝ 1` on `Icc a b ×ˢ univ` from continuous
   time derivative `∂_t u` and spatial Fréchet derivative `D_z u` (also handles gluing across seams
   and passing to uniform `C¹` limits!).
2. `sqrt_integral_gronwall_le`: Bihari `√(y + δ²)` lemma turning
   `N(t)² ≤ C² + 2 ∫_t^{t₂} N(s) F(s) ds` into `N(t) ≤ C + ∫_t^{t₂} F(s) ds`.
3. `mollifyAux_L2_to_Hm` (Young's inequality `‖D^r (J_ε f)‖_{L²} ≤ C(ϱ, r, ε) ‖f‖_{L²}`)
   and `Kd_sobolev_Linf_le` (`‖Kd ϱ d v z‖ ≤ C * ‖v‖_{H²}` via `Kd_L2_bound_global` + `sobolev2D_Linf_le`).
4. `solveInhomTransport` & `solveInhomTransport_spec`: inhomogeneous backward linear transport
   `∂_t v + (L_aff + V_bd) · ∇v = f`, `v(t₂) = u_end`, with `ContDiffOn ℝ 1`, `C^r` joint continuity,
   and `H^r` bounds via 2D change of variables (`abs_det_fderiv_smul`).
5. `weighted_transport_L2_energy`: exact cutoff-limit weighted `L²` energy identity for any
   classical `H¹` solution of `∂_t v + (L_aff + V_bd) · ∇v = g` on `[t₁, t₂]`, yielding both
   Lipschitz continuity of `t ↦ w(t) ∫ v(t)²` and the exact divergence/dilation identity.

Zero `sorry`, strictly standard Lean axioms, no `Slow`/`GraphCm` imports (#66).
-/
import Sqg.Strip.BackScalar.LinearTransport
import Sqg.Strip.BackScalar.SobolevTools

open Real Set MeasureTheory Filter Topology
open scoped ContDiff NNReal

noncomputable section

namespace SQG.BackScalar

/-! ### Part 1: `ContDiffOn ℝ 1` from continuous partials, `√` Grönwall, mollifier `H^m`, `Kd` `L^∞` -/

/-- If `a < b`, `u : ℝ → ℝ × ℝ → ℝ` has continuous `∂_t u = ut` (within `Icc a b`) and continuous
spatial Fréchet derivative `D_z u = uz` on `Icc a b ×ˢ univ`, then `(t, z) ↦ u t z` is
`ContDiffOn ℝ 1` on `Icc a b ×ˢ univ`! -/
theorem contDiffOn_one_of_partials {a b : ℝ} (hab : a < b)
    {u ut : ℝ → ℝ × ℝ → ℝ} {uz : ℝ → ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ}
    (hut_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => ut q.1 q.2) (Icc a b ×ˢ univ))
    (huz_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => uz q.1 q.2) (Icc a b ×ˢ univ))
    (hdt : ∀ t ∈ Icc a b, ∀ z : ℝ × ℝ, HasDerivWithinAt (fun s => u s z) (ut t z) (Icc a b) t)
    (hdz : ∀ t ∈ Icc a b, ∀ z : ℝ × ℝ, HasFDerivAt (u t) (uz t z) z) :
    ContDiffOn ℝ 1 (fun q : ℝ × (ℝ × ℝ) => u q.1 q.2) (Icc a b ×ˢ univ) := by
  let S : Set (ℝ × (ℝ × ℝ)) := Icc a b ×ˢ univ
  have hS_ud : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  let L : ℝ × (ℝ × ℝ) → (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ := fun q =>
    (ut q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (uz q.1 q.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hL_cont : ContinuousOn L S := by
    have h1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
        (ut q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) S :=
      hut_cont.smul continuousOn_const
    have h2 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
        (uz q.1 q.2).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) S := by
      let compR : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] ((ℝ × (ℝ × ℝ)) →L[ℝ] ℝ) :=
        (ContinuousLinearMap.compL ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ) ℝ).flip
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      exact compR.continuous.comp_continuousOn huz_cont
    exact h1.add h2
  -- Prove `HasFDerivWithinAt` at every `q₀ = (t₀, z₀) ∈ S` via 1D FTC in time + `hdz` in space!
  have hfd : ∀ q₀ ∈ S, HasFDerivWithinAt (fun q : ℝ × (ℝ × ℝ) => u q.1 q.2) (L q₀) S q₀ := by
    rintro ⟨t₀, z₀⟩ ⟨ht₀, -⟩
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have h1 := Metric.continuousWithinAt_iff.mp (hut_cont (t₀, z₀) ⟨ht₀, mem_univ _⟩) (c / 2) (half_pos hc)
    obtain ⟨δ₁, hδ₁, hclose_t⟩ := h1
    have hdz_o := (hasFDerivAt_iff_isLittleO.mp (hdz t₀ ht₀ z₀))
    have h2 := Metric.eventually_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hdz_o (half_pos hc))
    obtain ⟨δ₂, hδ₂, hclose_z⟩ := h2
    refine Filter.eventually_iff.mpr (Metric.mem_nhdsWithin_iff.mpr ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩)
    rintro ⟨t, z⟩ ⟨hdist, ⟨ht, -⟩⟩
    rw [Metric.mem_ball] at hdist
    have hdt_lt : |t - t₀| < δ₁ := by
      have h1' : dist (t, z) (t₀, z₀) < δ₁ := hdist.trans_le (min_le_left _ _)
      rw [Prod.dist_eq, Real.dist_eq, max_lt_iff] at h1'; exact h1'.1
    have hdz_lt1 : ‖z - z₀‖ < δ₁ := by
      have h1' : dist (t, z) (t₀, z₀) < δ₁ := hdist.trans_le (min_le_left _ _)
      rw [Prod.dist_eq, dist_eq_norm, max_lt_iff] at h1'; exact h1'.2
    have hdz_lt2 : dist z z₀ < δ₂ := by
      have h2' : dist (t, z) (t₀, z₀) < δ₂ := hdist.trans_le (min_le_right _ _)
      rw [Prod.dist_eq, max_lt_iff] at h2'; exact h2'.2
    -- Split `u t z - u t₀ z₀ - L (t₀, z₀) (t - t₀, z - z₀)` into time part + space part!
    have hsplit : u t z - u t₀ z₀ - L (t₀, z₀) ((t, z) - (t₀, z₀)) =
        (u t z - u t₀ z - (t - t₀) * ut t₀ z₀) + (u t₀ z - u t₀ z₀ - uz t₀ z₀ (z - z₀)) := by
      change u t z - u t₀ z₀ - (ut t₀ z₀ * (t - t₀) + uz t₀ z₀ (z - z₀)) = _
      ring
    -- Time part via 1D FTC on `s ↦ u s z - s * ut t₀ z₀`!
    have htime : ‖u t z - u t₀ z - (t - t₀) * ut t₀ z₀‖ ≤ (c / 2) * |t - t₀| := by
      have hsub_uIcc : uIcc t₀ t ⊆ Icc a b := uIcc_subset_Icc ht₀ ht
      have hcont_s : ContinuousOn (fun s => ut s z) (uIcc t₀ t) :=
        (hut_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)).mono hsub_uIcc
      have hu_cont_s : ContinuousOn (fun s => u s z) (Icc a b) := fun s hs => (hdt s hs z).continuousWithinAt
      have hftc : u t z - u t₀ z = ∫ s in t₀..t, ut s z := by
        rcases le_total t₀ t with hle | hle
        · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
            (hu_cont_s.mono (Icc_subset_Icc ht₀.1 ht.2))
            (fun s hs => (hdt s ⟨ht₀.1.trans hs.1.le, hs.2.le.trans ht.2⟩ z).hasDerivAt
              (Icc_mem_nhds (ht₀.1.trans_lt hs.1) (hs.2.trans_le ht.2)))
            (by rw [Set.uIcc_of_le hle] at hcont_s; exact hcont_s.intervalIntegrable_of_Icc hle)).symm
        · have h1 := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
            (hu_cont_s.mono (Icc_subset_Icc ht.1 ht₀.2))
            (fun s hs => (hdt s ⟨ht.1.trans hs.1.le, hs.2.le.trans ht₀.2⟩ z).hasDerivAt
              (Icc_mem_nhds (ht.1.trans_lt hs.1) (hs.2.trans_le ht₀.2)))
            (by rw [Set.uIcc_of_ge hle] at hcont_s; exact hcont_s.intervalIntegrable_of_Icc hle)).symm
          rw [intervalIntegral.integral_symm t t₀]; linarith
      have hdiff_eq : u t z - u t₀ z - (t - t₀) * ut t₀ z₀ = ∫ s in t₀..t, (ut s z - ut t₀ z₀) := by
        rw [hftc, intervalIntegral.integral_sub hcont_s.intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul]
      rw [hdiff_eq]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
      have hs_Icc : s ∈ Icc a b := hsub_uIcc (Set.uIoc_subset_uIcc hs)
      have hs_dist : dist (s, z) (t₀, z₀) < δ₁ := by
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, max_lt_iff]
        refine ⟨?_, hdz_lt1⟩
        have hs' : s ∈ uIcc t₀ t := Set.uIoc_subset_uIcc hs
        rcases le_total t₀ t with hle | hle
        · rw [uIcc_of_le hle] at hs'
          rw [abs_of_nonneg (by linarith [hs'.1])]
          rw [abs_of_nonneg (by linarith)] at hdt_lt
          linarith [hs'.2]
        · rw [uIcc_of_ge hle] at hs'
          rw [abs_of_nonpos (by linarith [hs'.2])]
          rw [abs_of_nonpos (by linarith)] at hdt_lt
          linarith [hs'.1]
      have hcl := hclose_t ⟨hs_Icc, mem_univ _⟩ hs_dist
      rw [dist_eq_norm] at hcl
      exact hcl.le
    have hspace : ‖u t₀ z - u t₀ z₀ - uz t₀ z₀ (z - z₀)‖ ≤ (c / 2) * ‖z - z₀‖ := hclose_z hdz_lt2
    have hnorm_t : |t - t₀| ≤ ‖(t, z) - (t₀, z₀)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_fst_le ((t, z) - (t₀, z₀))
    have hnorm_z : ‖z - z₀‖ ≤ ‖(t, z) - (t₀, z₀)‖ := norm_snd_le ((t, z) - (t₀, z₀))
    change ‖u t z - u t₀ z₀ - L (t₀, z₀) ((t, z) - (t₀, z₀))‖ ≤ c * ‖(t, z) - (t₀, z₀)‖
    rw [hsplit]
    calc ‖(u t z - u t₀ z - (t - t₀) * ut t₀ z₀) + (u t₀ z - u t₀ z₀ - uz t₀ z₀ (z - z₀))‖
        ≤ ‖u t z - u t₀ z - (t - t₀) * ut t₀ z₀‖ + ‖u t₀ z - u t₀ z₀ - uz t₀ z₀ (z - z₀)‖ := norm_add_le _ _
      _ ≤ (c / 2) * |t - t₀| + (c / 2) * ‖z - z₀‖ := add_le_add htime hspace
      _ ≤ (c / 2) * ‖(t, z) - (t₀, z₀)‖ + (c / 2) * ‖(t, z) - (t₀, z₀)‖ := by gcongr
      _ = c * ‖(t, z) - (t₀, z₀)‖ := by ring
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin hS_ud]
  refine ⟨fun q hq => (hfd q hq).differentiableWithinAt, by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  exact hL_cont.congr fun q hq => (hfd q hq).fderivWithin (hS_ud q hq)

/-- Gluing two `HasDerivWithinAt` time derivatives across an interior seam `t_m ∈ Ioo a b`! -/
lemma hasDerivWithinAt_glue_Icc {a m b : ℝ} (ham : a < m) (hmb : m < b)
    {f g f' g' : ℝ → ℝ} (hglue : f m = g m) (hglue' : f' m = g' m)
    (hf : ∀ t ∈ Icc a m, HasDerivWithinAt f (f' t) (Icc a m) t)
    (hg : ∀ t ∈ Icc m b, HasDerivWithinAt g (g' t) (Icc m b) t) :
    ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => if s ≤ m then f s else g s)
        (if t ≤ m then f' t else g' t) (Icc a b) t := by
  let h : ℝ → ℝ := fun s => if s ≤ m then f s else g s
  intro t ht
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · simp only [hlt.le, ite_true]
    have h1 := hf t ⟨ht.1, hlt.le⟩
    have hnhds : Icc a m ∈ 𝓝[Icc a b] t :=
      mem_nhdsWithin.mpr ⟨Iio m, isOpen_Iio, hlt, fun s hs => ⟨hs.2.1, le_of_lt hs.1⟩⟩
    have hev : h =ᶠ[𝓝[Icc a b] t] f :=
      Filter.eventually_of_mem hnhds fun s hs => by simp [h, hs.2]
    have h1' : HasDerivWithinAt f (f' t) (Icc a b) t := by
      rw [hasDerivWithinAt_iff_tendsto_slope] at h1 ⊢
      have hnhds' : Icc a m \ {t} ∈ 𝓝[Icc a b \ {t}] t := by
        refine mem_nhdsWithin.mpr ⟨Iio m, isOpen_Iio, hlt, fun s hs => ⟨⟨hs.2.1.1, le_of_lt hs.1⟩, hs.2.2⟩⟩
      exact h1.mono_left (nhdsWithin_le_iff.mpr hnhds')
    exact h1'.congr_of_eventuallyEq hev (by simp only [hlt.le, ite_true])
  · simp only [le_rfl, ite_true]
    have hleft : HasDerivWithinAt h (f' t) (Icc a t) t :=
      (hf t ⟨ham.le, le_rfl⟩).congr (fun s hs => by simp [h, hs.2]) (by simp [h])
    have hright : HasDerivWithinAt h (f' t) (Icc t b) t := by
      rw [hglue']
      refine (hg t ⟨le_rfl, hmb.le⟩).congr (fun s hs => ?_) (by simp [h, hglue])
      dsimp [h]
      by_cases hle : s ≤ t
      · rw [le_antisymm hle hs.1]; simp only [le_rfl, ite_true, hglue]
      · simp [hle]
    have hunion : Icc a t ∪ Icc t b = Icc a b := Icc_union_Icc_eq_Icc ham.le hmb.le
    rw [← hunion]
    exact hleft.union hright
  · simp only [not_le.mpr hgt, ite_false]
    have h1 := hg t ⟨hgt.le, ht.2⟩
    have hnhds : Ioi m ∈ 𝓝 t := isOpen_Ioi.mem_nhds hgt
    have hev : h =ᶠ[𝓝[Icc a b] t] g :=
      Filter.eventually_of_mem (nhdsWithin_le_nhds hnhds) fun s hs => by
        simp [h, not_le.mpr (show m < s from hs)]
    have h1' : HasDerivWithinAt g (g' t) (Icc a b) t := by
      rw [hasDerivWithinAt_iff_tendsto_slope] at h1 ⊢
      have hnhds' : Icc m b \ {t} ∈ 𝓝[Icc a b \ {t}] t :=
        mem_nhdsWithin.mpr ⟨Ioi m, isOpen_Ioi, hgt, fun s hs => ⟨⟨le_of_lt hs.1, hs.2.1.2⟩, hs.2.2⟩⟩
      exact h1.mono_left (nhdsWithin_le_iff.mpr hnhds')
    exact h1'.congr_of_eventuallyEq hev (by simp only [not_le.mpr hgt, ite_false])

/-- **Bihari `√(y + δ²)` lemma**: turns the squared integral energy inequality
`N(t)² ≤ C² + 2 ∫_t^{t₂} N(s) F(s) ds` into `N(t) ≤ C + ∫_t^{t₂} F(s) ds`! -/
theorem sqrt_integral_gronwall_le {t₁ t₂ C : ℝ} (ht : t₁ ≤ t₂) (hC : 0 ≤ C) {N F : ℝ → ℝ}
    (hN_cont : ContinuousOn N (Icc t₁ t₂)) (hN_nn : ∀ t ∈ Icc t₁ t₂, 0 ≤ N t)
    (hF_cont : ContinuousOn F (Icc t₁ t₂)) (hF_nn : ∀ t ∈ Icc t₁ t₂, 0 ≤ F t)
    (hineq : ∀ t ∈ Icc t₁ t₂, N t ^ 2 ≤ C ^ 2 + 2 * ∫ s in t..t₂, N s * F s) :
    ∀ t ∈ Icc t₁ t₂, N t ≤ C + ∫ s in t..t₂, F s := by
  intro t ht_mem
  have hNF_cont : ContinuousOn (fun s => N s * F s) (Icc t₁ t₂) := hN_cont.mul hF_cont
  -- Prove `N t ≤ C + δ + ∫_t^{t₂} F` for every `δ > 0`, then conclude!
  suffices hδ : ∀ δ : ℝ, 0 < δ → N t ≤ C + δ + ∫ s in t..t₂, F s by
    by_contra hlt; push Not at hlt
    have h1 := hδ ((N t - (C + ∫ s in t..t₂, F s)) / 2) (by linarith)
    linarith
  intro δ hδ
  let Φ : ℝ → ℝ := fun s => √(C ^ 2 + δ ^ 2 + 2 * ∫ u in s..t₂, N u * F u)
  have hI_nn : ∀ s ∈ Icc t₁ t₂, 0 ≤ ∫ u in s..t₂, N u * F u := fun s hs =>
    intervalIntegral.integral_nonneg hs.2 fun u hu =>
      mul_nonneg (hN_nn u ⟨hs.1.trans hu.1, hu.2⟩) (hF_nn u ⟨hs.1.trans hu.1, hu.2⟩)
  have hrad_pos : ∀ s ∈ Icc t₁ t₂, 0 < C ^ 2 + δ ^ 2 + 2 * ∫ u in s..t₂, N u * F u := fun s hs => by
    have := hI_nn s hs; positivity
  have hN_le_Φ : ∀ s ∈ Icc t₁ t₂, N s ≤ Φ s := fun s hs => by
    have h1 : N s ^ 2 ≤ C ^ 2 + δ ^ 2 + 2 * ∫ u in s..t₂, N u * F u := by
      linarith [hineq s hs, sq_nonneg δ]
    have h2 : N s = √(N s ^ 2) := (Real.sqrt_sq (hN_nn s hs)).symm
    rw [h2]; exact Real.sqrt_le_sqrt h1
  -- Differentiate `Φ` on `Ioo t t₂` (if `t = t₂`, trivial!)
  rcases eq_or_lt_of_le ht_mem.2 with rfl | ht_lt
  · simp only [intervalIntegral.integral_same, add_zero]
    have h1 : N t ≤ √(C ^ 2 + δ ^ 2) := by
      have hsq := hineq t ht_mem
      simp only [intervalIntegral.integral_same, mul_zero, add_zero] at hsq
      rw [← Real.sqrt_sq (hN_nn t ht_mem)]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have h2 : √(C ^ 2 + δ ^ 2) ≤ C + δ :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    exact h1.trans h2
  have hI_cont : ContinuousOn (fun s => ∫ u in s..t₂, N u * F u) (Icc t t₂) := by
    have hint : IntegrableOn (fun u => N u * F u) (uIcc t₂ t) volume := by
      rw [Set.uIcc_of_ge ht_lt.le]
      exact (hNF_cont.mono (Icc_subset_Icc_left ht_mem.1)).integrableOn_Icc
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := t₂) (b := t) hint
    rw [Set.uIcc_of_ge ht_lt.le] at h1
    have hneg : (fun s => ∫ u in s..t₂, N u * F u) = fun s => -(∫ u in t₂..s, N u * F u) :=
      funext fun s => intervalIntegral.integral_symm t₂ s
    rw [hneg]; exact h1.neg
  have hΦ_cont : ContinuousOn Φ (Icc t t₂) :=
    ContinuousOn.sqrt ((continuousOn_const.add (continuousOn_const.mul hI_cont)))
  have hΦ_deriv : ∀ s ∈ Ioo t t₂, HasDerivAt Φ (-(N s * F s) / Φ s) s := by
    intro s hs
    have hs_Icc : s ∈ Icc t₁ t₂ := ⟨ht_mem.1.trans hs.1.le, hs.2.le⟩
    have hnhds : Icc t t₂ ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hsub : Icc t t₂ ⊆ Icc t₁ t₂ := Icc_subset_Icc_left ht_mem.1
    have hint_s : IntervalIntegrable (fun u => N u * F u) volume t₂ s :=
      (hNF_cont.mono (by rw [Set.uIcc_of_ge hs.2.le]; exact Icc_subset_Icc (ht_mem.1.trans hs.1.le) le_rfl)).intervalIntegrable
    have hcont_at : ContinuousAt (fun u => N u * F u) s := (hNF_cont.mono hsub s ⟨hs.1.le, hs.2.le⟩).continuousAt hnhds
    have hmeas : StronglyMeasurableAtFilter (fun u => N u * F u) (𝓝 s) volume :=
      ((hNF_cont.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
        (nhdsWithin_eq_nhds.mpr hnhds).ge
    have hI_d : HasDerivAt (fun τ => ∫ u in τ..t₂, N u * F u) (-(N s * F s)) s := by
      have h1 := (intervalIntegral.integral_hasDerivAt_right hint_s hmeas hcont_at).neg
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => intervalIntegral.integral_symm t₂ τ)
    have hrad_d : HasDerivAt (fun τ => C ^ 2 + δ ^ 2 + 2 * ∫ u in τ..t₂, N u * F u)
        (-(2 * (N s * F s))) s := by
      have h1 := (hasDerivAt_const s (C ^ 2 + δ ^ 2)).add (hI_d.const_mul 2)
      convert h1 using 1; ring
    have hsqrt := hrad_d.sqrt (hrad_pos s hs_Icc).ne'
    convert hsqrt using 1
    dsimp [Φ]; field_simp [(Real.sqrt_pos.mpr (hrad_pos s hs_Icc)).ne']
  -- Let `G(s) = Φ(s) + ∫ u in t..s, F u`; then `G'(s) = F(s) - N(s) F(s) / Φ(s) ≥ 0` on `(t, t₂)`!
  let G : ℝ → ℝ := fun s => Φ s + ∫ u in t..s, F u
  have hG_cont : ContinuousOn G (Icc t t₂) := by
    have hint : IntegrableOn F (uIcc t t₂) volume := by
      rw [Set.uIcc_of_le ht_lt.le]
      exact (hF_cont.mono (Icc_subset_Icc_left ht_mem.1)).integrableOn_Icc
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := t) (b := t₂) hint
    rw [Set.uIcc_of_le ht_lt.le] at h1
    exact hΦ_cont.add h1
  have hG_deriv : ∀ s ∈ Ioo t t₂, HasDerivAt G (F s - N s * F s / Φ s) s := by
    intro s hs
    have hsub : Icc t t₂ ⊆ Icc t₁ t₂ := Icc_subset_Icc_left ht_mem.1
    have hnhds : Icc t t₂ ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hint_s : IntervalIntegrable F volume t s :=
      (hF_cont.mono (by rw [Set.uIcc_of_le hs.1.le]; exact Icc_subset_Icc ht_mem.1 hs.2.le)).intervalIntegrable
    have hcont_at : ContinuousAt F s := (hF_cont.mono hsub s ⟨hs.1.le, hs.2.le⟩).continuousAt hnhds
    have hmeas : StronglyMeasurableAtFilter F (𝓝 s) volume :=
      ((hF_cont.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
        (nhdsWithin_eq_nhds.mpr hnhds).ge
    have h1 := (hΦ_deriv s hs).add (intervalIntegral.integral_hasDerivAt_right hint_s hmeas hcont_at)
    convert h1 using 1; ring
  have hG_mono : MonotoneOn G (Icc t t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t t₂) hG_cont
      (fun s hs => (hG_deriv s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    have hsO : s ∈ Ioo t t₂ := by rwa [interior_Icc] at hs
    have hsI : s ∈ Icc t₁ t₂ := ⟨ht_mem.1.trans hsO.1.le, hsO.2.le⟩
    rw [(hG_deriv s hsO).deriv]
    have hΦpos : 0 < Φ s := Real.sqrt_pos.mpr (hrad_pos s hsI)
    have hNle : N s ≤ Φ s := hN_le_Φ s hsI
    have hdiv : N s * F s / Φ s ≤ F s := by
      rw [div_le_iff₀ hΦpos]
      calc N s * F s ≤ Φ s * F s := mul_le_mul_of_nonneg_right hNle (hF_nn s hsI)
        _ = F s * Φ s := mul_comm _ _
    linarith
  have hGt := hG_mono ⟨le_rfl, ht_lt.le⟩ ⟨ht_lt.le, le_rfl⟩ ht_lt.le
  dsimp only [G] at hGt
  simp only [intervalIntegral.integral_same, add_zero] at hGt
  have hΦt2 : Φ t₂ ≤ C + δ := by
    dsimp [Φ]; simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  exact (hN_le_Φ t ht_mem).trans (by linarith)

/-- `L² → H^r` smoothing bound for `mollifyAux ϱ ε` at fixed `ε > 0` via Young's convolution inequality:
`HkPlaneLe r (mollifyAux ϱ ε f) (C * √(∫ f²))`! -/
lemma mollifyAux_L2_to_Hm (ϱ : GevreyBump) {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : ℝ} {f : ℝ × ℝ → ℝ}, Continuous f → (∀ z, |f z| ≤ B) →
      Integrable (fun z => (f z) ^ 2) volume →
      HkPlaneLe r (SQG.FinishAux.mollifyAux ϱ ε f) (C * √(∫ w, (f w) ^ 2)) := by
  let Kε : ℝ × ℝ → ℝ := normMollKer ϱ ε
  have hK_sm : ContDiff ℝ ∞ Kε := contDiff_const.mul (SQG.FinishAux.mollKer_contDiff ϱ ε)
  have hK_supp : ∀ v : ℝ × ℝ, ε ≤ |v.1| ∨ ε ≤ |v.2| → Kε v = 0 := fun v hv => by
    simp [Kε, normMollKer, SQG.FinishAux.mollKer_eq_zero_of_abs_ge ϱ hε hv]
  have hK_zero_open : ∀ (k : ℕ) (w : ℝ × ℝ), ε < |w.1| ∨ ε < |w.2| → iteratedFDeriv ℝ k Kε w = 0 := by
    have hopen : IsOpen {q : ℝ × ℝ | ε < |q.1| ∨ ε < |q.2|} :=
      (isOpen_lt continuous_const continuous_fst.abs).union (isOpen_lt continuous_const continuous_snd.abs)
    intro k
    induction k with
    | zero => intro w hw; ext v; simp [hK_supp w (hw.imp le_of_lt le_of_lt)]
    | succ k ih =>
      intro w hw
      have hev : iteratedFDeriv ℝ k Kε =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hw] with q hq; exact ih q hq
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq, fderiv_const_apply]
      ext v; simp
  have hK_supp_Dxy : ∀ (a b : ℕ) (w : ℝ × ℝ), ε < |w.1| ∨ ε < |w.2| → Dxy a b Kε w = 0 := fun a b w hw => by
    have h1 := abs_Dxy_le_norm_iteratedFDeriv a b (hK_sm.of_le (by simp)) w
    rw [hK_zero_open (a + b) w hw, norm_zero] at h1
    exact abs_nonpos_iff.mp h1
  have hK_Dxy_L1 : ∀ a b : ℕ, Integrable (fun y : ℝ × ℝ => |Dxy a b Kε y|) volume := fun a b => by
    have hcont : Continuous (fun y : ℝ × ℝ => |Dxy a b Kε y|) :=
      (contDiff_Dxy a b 0 (hK_sm.of_le (by simp))).continuous.abs
    refine hcont.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -ε) (b := ε)).prod (isCompact_Icc (a := -ε) (b := ε))) fun v hv => ?_
    by_contra hnot
    have hgt : ε < |v.1| ∨ ε < |v.2| := by
      simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with (h | h) | (h | h)
      · left; rw [abs_of_neg (by linarith)]; linarith
      · left; rw [abs_of_pos (by linarith)]; linarith
      · right; rw [abs_of_neg (by linarith)]; linarith
      · right; rw [abs_of_pos (by linarith)]; linarith
    exact hv (by simp [hK_supp_Dxy a b v hgt])
  -- Young's inequality: for any `g` with `|g| ∈ L¹`, `∫ (∫ g(y) f(z - y))² ≤ (∫ |g|)² * ∫ f²`!
  have hyoung : ∀ (g : ℝ × ℝ → ℝ), Continuous g → HasCompactSupport g →
      ∀ {B : ℝ} {f : ℝ × ℝ → ℝ}, Continuous f → (∀ z, |f z| ≤ B) →
      Integrable (fun z => (f z) ^ 2) volume →
      Integrable (fun z => (∫ y : ℝ × ℝ, g y * f (z - y)) ^ 2) volume ∧
      ∫ z, (∫ y : ℝ × ℝ, g y * f (z - y)) ^ 2 ≤ (∫ y, |g y|) ^ 2 * ∫ z, (f z) ^ 2 := by
    intro g hg_c hg_supp B f hf_c hf_bd hf_L2
    have hg_L1 : Integrable (fun y => |g y|) volume := hg_c.abs.integrable_of_hasCompactSupport hg_supp.abs
    set M1 := ∫ y : ℝ × ℝ, |g y|
    have hM1_nn : 0 ≤ M1 := integral_nonneg fun _ => abs_nonneg _
    have hpt : ∀ z : ℝ × ℝ, (∫ y : ℝ × ℝ, g y * f (z - y)) ^ 2 ≤
        M1 * ∫ y : ℝ × ℝ, |g y| * (f (z - y)) ^ 2 := by
      intro z
      have hconv_int : Integrable (fun y => |g y| * (f (z - y)) ^ 2) volume :=
        (hg_L1.mul_const ((max B 0) ^ 2)).mono'
          (hg_c.abs.mul ((hf_c.comp (continuous_const.sub continuous_id)).pow 2)).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
            have hsq : (f (z - y)) ^ 2 ≤ (max B 0) ^ 2 := by
              rw [← sq_abs (f (z - y))]; exact pow_le_pow_left₀ (abs_nonneg _) ((hf_bd _).trans (le_max_left _ _)) 2
            exact mul_le_mul_of_nonneg_left hsq (abs_nonneg _))
      have hlin_int : Integrable (fun y => |g y| * |f (z - y)|) volume :=
        (hg_L1.mul_const (max B 0)).mono'
          (hg_c.abs.mul (hf_c.comp (continuous_const.sub continuous_id)).abs).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
            exact mul_le_mul_of_nonneg_left ((hf_bd _).trans (le_max_left _ _)) (abs_nonneg _))
      by_cases hM0 : M1 = 0
      · have hg0 : ∀ y, g y = 0 := by
          intro y
          by_contra hne
          have hpos : 0 < |g y| / 2 := half_pos (abs_pos.mpr hne)
          obtain ⟨δ, hδ, hcl⟩ := Metric.continuousAt_iff.mp hg_c.abs.continuousAt (|g y| / 2) hpos
          let B : Set (ℝ × ℝ) := Icc (y.1 - δ / 2) (y.1 + δ / 2) ×ˢ Icc (y.2 - δ / 2) (y.2 + δ / 2)
          have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
          have hB_comp : IsCompact B := isCompact_Icc.prod isCompact_Icc
          have hge : ∀ w ∈ B, |g y| / 2 ≤ |g w| := fun w hw => by
            have hd : dist w y < δ := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
              simp only [B, mem_prod, mem_Icc] at hw
              exact ⟨abs_lt.mpr ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩,
                abs_lt.mpr ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩⟩
            have h1 := hcl hd; rw [Real.dist_eq] at h1
            linarith [(abs_lt.mp h1).1]
          have hvol : 0 < volume.real B := by
            rw [Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
            have hδ2 : 0 < δ := hδ
            have hlen : y.1 + δ / 2 - (y.1 - δ / 2) = δ := by ring
            have hlen2 : y.2 + δ / 2 - (y.2 - δ / 2) = δ := by ring
            rw [hlen, hlen2, ← ENNReal.ofReal_mul hδ.le, ENNReal.toReal_ofReal (by positivity)]
            positivity
          have hint_pos : 0 < ∫ w, |g w| := by
            calc 0 < volume.real B * (|g y| / 2) := mul_pos hvol hpos
              _ = ∫ _w in B, (|g y| / 2) := by rw [setIntegral_const, smul_eq_mul]
              _ ≤ ∫ w in B, |g w| := setIntegral_mono_on (integrableOn_const (hs := hB_comp.measure_lt_top.ne))
                  hg_L1.integrableOn hB_meas hge
              _ ≤ ∫ w, |g w| := setIntegral_le_integral hg_L1 (Eventually.of_forall fun _ => abs_nonneg _)
          linarith [show ∫ w, |g w| = 0 from hM0]
        simp [hg0, hM0]
      · have hMpos : 0 < M1 := lt_of_le_of_ne hM1_nn (Ne.symm hM0)
        set m := (∫ y : ℝ × ℝ, |g y| * |f (z - y)|) / M1
        have hnn : 0 ≤ ∫ y : ℝ × ℝ, |g y| * (|f (z - y)| - m) ^ 2 :=
          integral_nonneg fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _)
        have hexp : (fun y : ℝ × ℝ => |g y| * (|f (z - y)| - m) ^ 2) =
            fun y => (|g y| * (f (z - y)) ^ 2 - (2 * m) * (|g y| * |f (z - y)|)) + m ^ 2 * |g y| :=
          funext fun y => by rw [← sq_abs (f (z - y))]; ring
        have hI1 : ∫ y, |g y| * (|f (z - y)| - m) ^ 2 =
            (∫ y, |g y| * (f (z - y)) ^ 2) - (2 * m) * (∫ y, |g y| * |f (z - y)|) + m ^ 2 * M1 := by
          rw [hexp]
          have hsub : Integrable (fun y => |g y| * (f (z - y)) ^ 2 - (2 * m) * (|g y| * |f (z - y)|)) volume :=
            hconv_int.sub (hlin_int.const_mul (2 * m))
          rw [integral_add hsub (hg_L1.const_mul (m ^ 2)),
            integral_sub hconv_int (hlin_int.const_mul (2 * m)),
            integral_const_mul, integral_const_mul]
        rw [hI1] at hnn
        have hcs : (∫ y, |g y| * |f (z - y)|) ^ 2 ≤ M1 * ∫ y, |g y| * (f (z - y)) ^ 2 := by
          have hm_eq : ∫ y, |g y| * |f (z - y)| = m * M1 := by dsimp [m]; field_simp [hMpos.ne']
          rw [hm_eq] at hnn ⊢
          nlinarith [mul_nonneg hMpos.le hnn]
        have hnorm_le : |∫ y, g y * f (z - y)| ≤ ∫ y, |g y| * |f (z - y)| := by
          rw [← Real.norm_eq_abs]
          calc ‖∫ y, g y * f (z - y)‖ ≤ ∫ y, ‖g y * f (z - y)‖ := norm_integral_le_integral_norm _
            _ = ∫ y, |g y| * |f (z - y)| := by congr 1; funext y; rw [Real.norm_eq_abs, abs_mul]
        calc (∫ y, g y * f (z - y)) ^ 2 = |∫ y, g y * f (z - y)| ^ 2 := (sq_abs _).symm
          _ ≤ (∫ y, |g y| * |f (z - y)|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hnorm_le 2
          _ ≤ M1 * ∫ y, |g y| * (f (z - y)) ^ 2 := hcs
    -- Fubini on `(z, y) ↦ |g y| * (f (z - y))²`
    have hprod : Integrable (Function.uncurry fun z y : ℝ × ℝ => |g y| * (f (z - y)) ^ 2) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry fun z y : ℝ × ℝ => |g y| * (f (z - y)) ^ 2)
          (volume.prod volume) :=
        (hg_c.abs.comp continuous_snd).mul ((hf_c.comp (continuous_fst.sub continuous_snd)).pow 2)
          |>.aestronglyMeasurable
      refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun y => by
        change Integrable (fun z => |g y| * (f (z - y)) ^ 2) volume
        exact (hf_L2.comp_sub_right y).const_mul |g y|, ?_⟩
      have hnorm : (fun y : ℝ × ℝ => ∫ z : ℝ × ℝ, ‖|g y| * (f (z - y)) ^ 2‖) =
          fun y => |g y| * ∫ z : ℝ × ℝ, (f z) ^ 2 := funext fun y => by
        have habs : (fun z : ℝ × ℝ => ‖|g y| * (f (z - y)) ^ 2‖) = fun z => |g y| * (f (z - y)) ^ 2 :=
          funext fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        rw [habs, integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => (f z) ^ 2) y]
      change Integrable (fun y : ℝ × ℝ => ∫ z : ℝ × ℝ, ‖|g y| * (f (z - y)) ^ 2‖) volume
      rw [hnorm]; exact hg_L1.mul_const _
    have hrhs_int : Integrable (fun z => M1 * ∫ y, |g y| * (f (z - y)) ^ 2) volume :=
      hprod.integral_prod_left.const_mul M1
    have hrhs_eq : ∫ z, M1 * ∫ y, |g y| * (f (z - y)) ^ 2 = M1 ^ 2 * ∫ z, (f z) ^ 2 := by
      rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod]
      have hinner : ∀ y : ℝ × ℝ, ∫ z, |g y| * (f (z - y)) ^ 2 = |g y| * ∫ z, (f z) ^ 2 := fun y => by
        rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun z => (f z) ^ 2) y]
      simp_rw [hinner]
      rw [integral_mul_const]; ring
    have hconv_c : Continuous (fun z : ℝ × ℝ => ∫ y : ℝ × ℝ, g y * f (z - y)) := by
      refine continuous_of_dominated (bound := fun y => |g y| * max B 0) ?_ ?_ (hg_L1.mul_const _) ?_
      · intro z; exact (hg_c.mul (hf_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      · intro z; refine Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left ((hf_bd _).trans (le_max_left _ _)) (abs_nonneg _)
      · exact Eventually.of_forall fun y => continuous_const.mul (hf_c.comp (continuous_id.sub continuous_const))
    have hlhs_int : Integrable (fun z => (∫ y : ℝ × ℝ, g y * f (z - y)) ^ 2) volume :=
      hrhs_int.mono' (hconv_c.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
    exact ⟨hlhs_int, (integral_mono hlhs_int hrhs_int hpt).trans_eq hrhs_eq⟩
  -- For `Dxy a b (mollifyAux ϱ ε f) z = ∫ y, Dxy a b Kε y * f (z - y)`!
  have hDxy_conv : ∀ (a b : ℕ) {B : ℝ} {f : ℝ × ℝ → ℝ}, Continuous f → (∀ z, |f z| ≤ B) →
      Dxy a b (SQG.FinishAux.mollifyAux ϱ ε f) = fun z => ∫ y : ℝ × ℝ, Dxy a b Kε y * f (z - y) := by
    -- Differentiate `z ↦ ∫ u, f u * Kε (z - u)` under the integral sign using compact support!
    have hstep : ∀ (v : ℝ × ℝ) {g : ℝ × ℝ → ℝ}, ContDiff ℝ 1 g → HasCompactSupport g →
        ∀ {B : ℝ} {f : ℝ × ℝ → ℝ}, Continuous f → (∀ z, |f z| ≤ B) →
        (fun z => fderiv ℝ (fun q => ∫ y : ℝ × ℝ, g y * f (q - y)) z v) =
          fun z => ∫ y : ℝ × ℝ, fderiv ℝ g y v * f (z - y) := by
      intro v g hg hg_supp B f hf_c hf_bd
      have hchg : ∀ (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ), ∫ y : ℝ × ℝ, h y * f (q - y) = ∫ u : ℝ × ℝ, f u * h (q - u) := by
        intro h q
        have := MeasureTheory.integral_sub_left_eq_self (fun u => h (q - u) * f u) volume q
        simp_rw [sub_sub_cancel] at this
        rw [this]; congr 1; funext u; ring
      funext z
      have hfun : (fun q => ∫ y : ℝ × ℝ, g y * f (q - y)) = fun q => ∫ u : ℝ × ℝ, f u * g (q - u) :=
        funext fun q => hchg g q
      rw [hfun, hchg (fun y => fderiv ℝ g y v) z]
      -- Find `R > 0` with `supp g ⊆ [-R, R]²`
      obtain ⟨R, hR_pos, hR_supp⟩ : ∃ R : ℝ, 0 < R ∧ ∀ w, R ≤ |w.1| ∨ R ≤ |w.2| → g w = 0 := by
        obtain ⟨R0, hR0⟩ := (hg_supp.isBounded).subset_closedBall (0 : ℝ × ℝ)
        refine ⟨max R0 1 + 1, by positivity, fun w hw => ?_⟩
        by_contra hne
        have hmem : w ∈ Metric.closedBall (0 : ℝ × ℝ) R0 := hR0 (subset_tsupport g hne)
        rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hmem
        rcases hw with h1 | h2 <;> linarith [le_max_left R0 1, le_max_right R0 1]
      have hg_c : Continuous g := hg.continuous
      have hg'_c : Continuous (fderiv ℝ g) := (hg.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      obtain ⟨M0, hM0⟩ := hg_c.bounded_above_of_compact_support hg_supp
      obtain ⟨M1, hM1⟩ := hg'_c.bounded_above_of_compact_support (hg_supp.fderiv ℝ)
      let S : Set (ℝ × ℝ) := Icc (z.1 - (R + 1)) (z.1 + (R + 1)) ×ˢ Icc (z.2 - (R + 1)) (z.2 + (R + 1))
      have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
      have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
      have hB : 0 ≤ max B 0 := le_max_right _ _
      have hbd_int : Integrable (S.indicator fun _ : ℝ × ℝ => max B 0 * max M1 0) volume :=
        (integrableOn_const (hs := hS_comp.measure_lt_top.ne)).integrable_indicator hS_meas
      have hfd : HasFDerivAt (fun q : ℝ × ℝ => ∫ u : ℝ × ℝ, f u • g (q - u))
          (∫ u : ℝ × ℝ, f u • fderiv ℝ g (z - u)) z := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ)
          (F := fun q u => f u • g (q - u)) (F' := fun q u => f u • fderiv ℝ g (q - u))
          (Metric.ball_mem_nhds z one_pos) ?_ ?_ ?_ ?_ hbd_int ?_
        · exact Eventually.of_forall fun q => (hf_c.smul (hg_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        · refine ((integrableOn_const (hs := hS_comp.measure_lt_top.ne)).integrable_indicator hS_meas :
              Integrable (S.indicator fun _ : ℝ × ℝ => max B 0 * max M0 0) volume).mono'
            (hf_c.smul (hg_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
            (Eventually.of_forall fun u => ?_)
          by_cases hu : u ∈ S
          · rw [indicator_of_mem hu, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((hf_bd u).trans (le_max_left _ _)) ((hM0 _).trans (le_max_left _ _)) (norm_nonneg _) hB
          · rw [indicator_of_notMem hu]
            have hge : R ≤ |z.1 - u.1| ∨ R ≤ |z.2 - u.2| := by
              simp only [S, mem_prod, mem_Icc, not_and_or, not_le] at hu
              rcases hu with (h | h) | (h | h)
              · left; rw [abs_of_pos (by linarith)]; linarith
              · left; rw [abs_of_neg (by linarith)]; linarith
              · right; rw [abs_of_pos (by linarith)]; linarith
              · right; rw [abs_of_neg (by linarith)]; linarith
            simp [hR_supp (z - u) hge]
        · exact (hf_c.smul (hg'_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        · refine Eventually.of_forall fun u q hq => ?_
          have hq1 : |q.1 - z.1| < 1 ∧ |q.2 - z.2| < 1 := by
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hq; exact hq
          by_cases hu : u ∈ S
          · rw [indicator_of_mem hu, norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((hf_bd u).trans (le_max_left _ _)) ((hM1 _).trans (le_max_left _ _)) (norm_nonneg _) hB
          · rw [indicator_of_notMem hu]
            have hgt : R < |q.1 - u.1| ∨ R < |q.2 - u.2| := by
              simp only [S, mem_prod, mem_Icc, not_and_or, not_le] at hu
              rcases hu with (h | h) | (h | h)
              · left; rw [abs_of_pos (by linarith [(abs_lt.mp hq1.1).1])]; linarith [(abs_lt.mp hq1.1).1]
              · left; rw [abs_of_neg (by linarith [(abs_lt.mp hq1.1).2])]; linarith [(abs_lt.mp hq1.1).2]
              · right; rw [abs_of_pos (by linarith [(abs_lt.mp hq1.2).1])]; linarith [(abs_lt.mp hq1.2).1]
              · right; rw [abs_of_neg (by linarith [(abs_lt.mp hq1.2).2])]; linarith [(abs_lt.mp hq1.2).2]
            have hopen : IsOpen {w : ℝ × ℝ | R < |w.1| ∨ R < |w.2|} :=
              (isOpen_lt continuous_const continuous_fst.abs).union (isOpen_lt continuous_const continuous_snd.abs)
            have hev : g =ᶠ[𝓝 (q - u)] fun _ => 0 := by
              filter_upwards [hopen.mem_nhds hgt] with w hw; exact hR_supp w (hw.imp le_of_lt le_of_lt)
            rw [hev.fderiv_eq]; simp
        · refine Eventually.of_forall fun u q _ => ?_
          have hcomp := ((hg.differentiable (by simp) (q - u)).hasFDerivAt).comp q ((hasFDerivAt_id q).sub_const u)
          rw [ContinuousLinearMap.comp_id] at hcomp; exact hcomp.const_smul (f u)
      have hint_fd : Integrable (fun u : ℝ × ℝ => f u • fderiv ℝ g (z - u)) volume := by
        refine hbd_int.mono' (hf_c.smul (hg'_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          (Eventually.of_forall fun u => ?_)
        by_cases hu : u ∈ S
        · rw [indicator_of_mem hu, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((hf_bd u).trans (le_max_left _ _)) ((hM1 _).trans (le_max_left _ _)) (norm_nonneg _) hB
        · rw [indicator_of_notMem hu]
          have hgt : R < |z.1 - u.1| ∨ R < |z.2 - u.2| := by
            simp only [S, mem_prod, mem_Icc, not_and_or, not_le] at hu
            rcases hu with (h | h) | (h | h)
            · left; rw [abs_of_pos (by linarith)]; linarith
            · left; rw [abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith)]; linarith
          have hopen : IsOpen {w : ℝ × ℝ | R < |w.1| ∨ R < |w.2|} :=
            (isOpen_lt continuous_const continuous_fst.abs).union (isOpen_lt continuous_const continuous_snd.abs)
          have hev : g =ᶠ[𝓝 (z - u)] fun _ => 0 := by
            filter_upwards [hopen.mem_nhds hgt] with w hw; exact hR_supp w (hw.imp le_of_lt le_of_lt)
          rw [hev.fderiv_eq]; simp
      change fderiv ℝ (fun q => ∫ u : ℝ × ℝ, f u • g (q - u)) z v = _
      rw [hfd.fderiv]
      simpa [smul_eq_mul] using ((ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hint_fd).symm
    intro a b
    induction b with
    | zero =>
      induction a with
      | zero =>
        intro B f _ _; funext z; exact mollifyAux_eq_conv_normMollKer ϱ ε f z
      | succ a iha =>
        intro B f hf_c hf_bd
        rw [Dxy_succ_zero, iha hf_c hf_bd, Dxy_succ_zero]
        have hsupp : HasCompactSupport (Dxy a 0 Kε) :=
          HasCompactSupport.of_support_subset_isCompact
            ((isCompact_Icc (a := -ε) (b := ε)).prod (isCompact_Icc (a := -ε) (b := ε))) fun v hv => by
              by_contra hnot
              have hgt : ε < |v.1| ∨ ε < |v.2| := by
                simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
                rcases hnot with (h | h) | (h | h)
                · left; rw [abs_of_neg (by linarith)]; linarith
                · left; rw [abs_of_pos (by linarith)]; linarith
                · right; rw [abs_of_neg (by linarith)]; linarith
                · right; rw [abs_of_pos (by linarith)]; linarith
              exact hv (hK_supp_Dxy a 0 v hgt)
        exact hstep (1, 0) (contDiff_Dxy a 0 1 (hK_sm.of_le (by simp))) hsupp hf_c hf_bd
    | succ b ihb =>
      intro B f hf_c hf_bd
      rw [Dxy_succ_right, ihb hf_c hf_bd, Dxy_succ_right]
      have hsupp : HasCompactSupport (Dxy a b Kε) :=
        HasCompactSupport.of_support_subset_isCompact
          ((isCompact_Icc (a := -ε) (b := ε)).prod (isCompact_Icc (a := -ε) (b := ε))) fun v hv => by
            by_contra hnot
            have hgt : ε < |v.1| ∨ ε < |v.2| := by
              simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
              rcases hnot with (h | h) | (h | h)
              · left; rw [abs_of_neg (by linarith)]; linarith
              · left; rw [abs_of_pos (by linarith)]; linarith
              · right; rw [abs_of_neg (by linarith)]; linarith
              · right; rw [abs_of_pos (by linarith)]; linarith
            exact hv (hK_supp_Dxy a b v hgt)
      exact hstep (0, 1) (contDiff_Dxy a b 1 (hK_sm.of_le (by simp))) hsupp hf_c hf_bd
  -- Combine via `norm_iteratedFDeriv_sq_le_sum_Dxy_sq`!
  let M_L1 : ℝ := ∑ i ∈ Finset.range (r + 1), ∑ a ∈ Finset.range (i + 1), ∫ y, |Dxy a (i - a) Kε y|
  let C : ℝ := (2 : ℝ) ^ r * ((r : ℝ) + 1) * (M_L1 + 1)
  refine ⟨C, by dsimp [C, M_L1]; positivity, fun {B f} hf_c hf_bd hf_L2 => ?_⟩
  have hsm : ContDiff ℝ ∞ (SQG.FinishAux.mollifyAux ϱ ε f) := by
    obtain ⟨_, _, h⟩ := SQG.FinishAux.mollifyAux_smooth_and_Linf_bounds ϱ
    exact (h hε (le_max_right B 0) hf_c (fun z => (hf_bd z).trans (le_max_left _ _))).1
  refine ⟨hsm.of_le (by simp), fun i hi => ?_⟩
  have hDxy_bd : ∀ a ≤ i, Integrable (fun z => (Dxy a (i - a) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2) volume ∧
      ∫ z, (Dxy a (i - a) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2 ≤ M_L1 ^ 2 * ∫ z, (f z) ^ 2 := by
    intro a ha
    rw [hDxy_conv a (i - a) hf_c hf_bd]
    have hsupp : HasCompactSupport (Dxy a (i - a) Kε) :=
      HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -ε) (b := ε)).prod (isCompact_Icc (a := -ε) (b := ε))) fun v hv => by
          by_contra hnot
          have hgt : ε < |v.1| ∨ ε < |v.2| := by
            simp only [mem_prod, mem_Icc, not_and_or, not_le] at hnot
            rcases hnot with (h | h) | (h | h)
            · left; rw [abs_of_neg (by linarith)]; linarith
            · left; rw [abs_of_pos (by linarith)]; linarith
            · right; rw [abs_of_neg (by linarith)]; linarith
            · right; rw [abs_of_pos (by linarith)]; linarith
          exact hv (hK_supp_Dxy a (i - a) v hgt)
    obtain ⟨hint, hle⟩ := hyoung (Dxy a (i - a) Kε)
      (contDiff_Dxy a (i - a) 0 (hK_sm.of_le (by simp))).continuous hsupp hf_c hf_bd hf_L2
    have hM1 : ∫ y, |Dxy a (i - a) Kε y| ≤ M_L1 := by
      have hinner : ∫ y, |Dxy a (i - a) Kε y| ≤ ∑ a' ∈ Finset.range (i + 1), ∫ y, |Dxy a' (i - a') Kε y| :=
        Finset.single_le_sum (f := fun a' => ∫ y, |Dxy a' (i - a') Kε y|)
          (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
      exact hinner.trans (Finset.single_le_sum
        (f := fun k => ∑ a' ∈ Finset.range (k + 1), ∫ y, |Dxy a' (k - a') Kε y|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _)
        (Finset.mem_range.mpr (by omega)))
    refine ⟨hint, hle.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hM1 2)
      (integral_nonneg fun _ => sq_nonneg _))⟩
  have hint_sum : ∀ s : Finset ℕ, (∀ a ∈ s, a ≤ i) →
      Integrable (fun z => ∑ a ∈ s, (Dxy a (i - a) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2) volume ∧
      ∫ z, (∑ a ∈ s, (Dxy a (i - a) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2) =
        ∑ a ∈ s, ∫ z, (Dxy a (i - a) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      have ha_int := (hDxy_bd a (hs a (Finset.mem_insert_self _ _))).1
      obtain ⟨hs_int, hs_eq⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
      have heq : (fun z => ∑ b ∈ insert a s, (Dxy b (i - b) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2) =
          fun z => (Dxy a (i - a) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2 +
            ∑ b ∈ s, (Dxy b (i - b) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2 :=
        funext fun z => Finset.sum_insert ha
      refine ⟨heq ▸ ha_int.add hs_int, ?_⟩
      rw [heq, integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha]
  obtain ⟨hsum_int, hsum_eq⟩ := hint_sum (Finset.range (i + 1)) fun a ha => Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hcont_i : Continuous (fun z => ‖iteratedFDeriv ℝ i (SQG.FinishAux.mollifyAux ϱ ε f) z‖ ^ 2) :=
    ((hsm.continuous_iteratedFDeriv (by simp)).norm).pow 2
  have hi_int : Integrable (fun z => ‖iteratedFDeriv ℝ i (SQG.FinishAux.mollifyAux ϱ ε f) z‖ ^ 2) volume :=
    (hsum_int.const_mul ((4 : ℝ) ^ i)).mono' hcont_i.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact norm_iteratedFDeriv_sq_le_sum_Dxy_sq (hsm.of_le (by simp)) z)
  refine ⟨hi_int, ?_⟩
  have hM1_nn : 0 ≤ M_L1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => abs_nonneg _
  have h4i : (4 : ℝ) ^ i ≤ ((2 : ℝ) ^ r) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have h4 : ((2 : ℝ) ^ 2) ^ r = (4 : ℝ) ^ r := by norm_num
    rw [h4]; exact pow_le_pow_right₀ (by norm_num) hi
  have hi1 : ((i : ℝ) + 1) ≤ ((r : ℝ) + 1) ^ 2 := by
    have : (i : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hi 1
    nlinarith
  have hM1_sq : M_L1 ^ 2 ≤ (M_L1 + 1) ^ 2 := by nlinarith
  have hcoeff : (4 : ℝ) ^ i * ((i : ℝ) + 1) * M_L1 ^ 2 ≤ C ^ 2 := by
    have hC2 : C ^ 2 = ((2 : ℝ) ^ r) ^ 2 * ((r : ℝ) + 1) ^ 2 * (M_L1 + 1) ^ 2 := by dsimp [C]; ring
    rw [hC2]
    exact mul_le_mul (mul_le_mul h4i hi1 (by positivity) (by positivity)) hM1_sq (by positivity) (by positivity)
  calc ∫ z, ‖iteratedFDeriv ℝ i (SQG.FinishAux.mollifyAux ϱ ε f) z‖ ^ 2
      ≤ ∫ z, (4 : ℝ) ^ i * ∑ a ∈ Finset.range (i + 1), (Dxy a (i - a) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2 :=
        integral_mono hi_int (hsum_int.const_mul _) (norm_iteratedFDeriv_sq_le_sum_Dxy_sq (hsm.of_le (by simp)))
    _ = (4 : ℝ) ^ i * ∑ a ∈ Finset.range (i + 1), ∫ z, (Dxy a (i - a) (SQG.FinishAux.mollifyAux ϱ ε f) z) ^ 2 := by
        rw [integral_const_mul, hsum_eq]
    _ ≤ (4 : ℝ) ^ i * ∑ _a ∈ Finset.range (i + 1), (M_L1 ^ 2 * ∫ z, (f z) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
          (hDxy_bd a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).2) (by positivity)
    _ = ((4 : ℝ) ^ i * ((i : ℝ) + 1) * M_L1 ^ 2) * ∫ z, (f z) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ C ^ 2 * ∫ z, (f z) ^ 2 := mul_le_mul_of_nonneg_right hcoeff (integral_nonneg fun _ => sq_nonneg _)
    _ = (C * √(∫ w, (f w) ^ 2)) ^ 2 := by
        have hnn : 0 ≤ ∫ w : ℝ × ℝ, (f w) ^ 2 := integral_nonneg fun w => sq_nonneg (f w)
        symm
        rw [mul_pow, Real.sq_sqrt hnn]

/-- **Sobolev `H² → L^∞` bound for `Kd ϱ d`**:
`‖Kd ϱ d v z‖ ≤ C_K * A` with `C_K` independent of `d`!
Proved directly from `Kd_L2_bound_global` + `Dxy_Kd_commute` + `sobolev2D_Linf_le` (ZERO `log d` loss!). -/
theorem Kd_sobolev_Linf_le (ϱ : GevreyBump) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ {d B A : ℝ}, 2 ≤ d → 0 ≤ B → 0 ≤ A →
      ∀ {v : ℝ × ℝ → ℝ}, ContDiff ℝ 3 v →
        (∀ i ≤ 3, ∀ z, ‖iteratedFDeriv ℝ i v z‖ ≤ B) →
        HkPlaneLe 2 v A →
        ∀ z : ℝ × ℝ, ‖Kd ϱ d v z‖ ≤ C_K * A := by
  obtain ⟨C_cz, hCcz_pos, hCZ⟩ := Kd_L2_bound_global ϱ
  obtain ⟨C_sob, hCsob_pos, hSob⟩ := SQG.FinishAux.sobolev2D_Linf_le ϱ
  obtain ⟨_, hKd2⟩ := SQG.FinishAux.Kd_Cm_bound_core ϱ 2
  let C_K : ℝ := C_sob * (4 * √3 * √C_cz)
  refine ⟨C_K, by dsimp [C_K]; positivity, fun {d B A} hd2 hB hA {v} hv hv_bd hv_H2 z => ?_⟩
  have hd : 0 < d := by linarith
  have hcomp_cd : ContDiff ℝ 2 (fun w => (Kd ϱ d v w).1) ∧ ContDiff ℝ 2 (fun w => (Kd ϱ d v w).2) := by
    have hsm := hKd2 d B v hd2 hv hv_bd
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.comp hsm.1,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp hsm.1⟩
  have hDxy_L2 : ∀ a b : ℕ, a + b ≤ 2 →
      Integrable (fun w => ‖Kd ϱ d (Dxy a b v) w‖ ^ 2) volume ∧
      ∫ w, ‖Kd ϱ d (Dxy a b v) w‖ ^ 2 ≤ C_cz * A ^ 2 := by
    intro a b hab
    have hcd1 : ContDiff ℝ 1 (Dxy a b v) :=
      contDiff_Dxy a b 1 (hv.of_le (by exact_mod_cast (show 1 + a + b ≤ 3 by omega)))
    have hbd1 : ∀ w, |Dxy a b v w| ≤ B ∧ ‖fderiv ℝ (Dxy a b v) w‖ ≤ B := fun w =>
      ⟨(abs_Dxy_le_norm_iteratedFDeriv a b (hv.of_le (by exact_mod_cast (show a + b ≤ 3 by omega))) w).trans
          (hv_bd (a + b) (by omega) w),
       by
         rw [← norm_iteratedFDeriv_one]
         exact (norm_iteratedFDeriv_Dxy_le a b 1
           (hv.of_le (by exact_mod_cast (show 1 + a + b ≤ 3 by omega))) w).trans
           (hv_bd (1 + a + b) (by omega) w)⟩
    have hL2_ab : Integrable (fun w => (Dxy a b v w) ^ 2) volume ∧ ∫ w, (Dxy a b v w) ^ 2 ≤ A ^ 2 := by
      have hH := hv_H2.2 (a + b) hab
      have hpt : ∀ w, (Dxy a b v w) ^ 2 ≤ ‖iteratedFDeriv ℝ (a + b) v w‖ ^ 2 := fun w => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_Dxy_le_norm_iteratedFDeriv a b (hv.of_le (by exact_mod_cast (show a + b ≤ 3 by omega))) w) 2
      have hint : Integrable (fun w => (Dxy a b v w) ^ 2) volume :=
        hH.1.mono' (hcd1.continuous.pow 2).aestronglyMeasurable
          (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt w)
      exact ⟨hint, (integral_mono hint hH.1 hpt).trans hH.2⟩
    obtain ⟨hint, hle⟩ := hCZ d (Dxy a b v) hd hcd1 ⟨B, hbd1⟩ hL2_ab.1
    exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_left hL2_ab.2 hCcz_pos.le)⟩
  -- Apply `sobolev2D_Linf_le` to both components!
  have hcomp_bound : ∀ (f : ℝ × ℝ → ℝ), ContDiff ℝ 2 f →
      (∀ a b : ℕ, a + b ≤ 2 → ∀ w, (Dxy a b f w) ^ 2 ≤ ‖Kd ϱ d (Dxy a b v) w‖ ^ 2) →
      |f z| ≤ C_K * A := by
    intro f hf hdom
    have hA' : 0 ≤ 4 * √3 * √C_cz * A := by positivity
    have hL2 : ∀ i ≤ 2, Integrable (fun w => ‖iteratedFDeriv ℝ i f w‖ ^ 2) volume ∧
        ∫ w, ‖iteratedFDeriv ℝ i f w‖ ^ 2 ≤ (4 * √3 * √C_cz * A) ^ 2 := by
      intro i hi
      have hterm : ∀ a ≤ i, Integrable (fun w => (Dxy a (i - a) f w) ^ 2) volume ∧
          ∫ w, (Dxy a (i - a) f w) ^ 2 ≤ C_cz * A ^ 2 := fun a ha => by
        have hK := hDxy_L2 a (i - a) (by omega)
        have hsm := contDiff_Dxy a (i - a) 0 (hf.of_le (by exact_mod_cast (show 0 + a + (i - a) ≤ 2 by omega)))
        have hint : Integrable (fun w => (Dxy a (i - a) f w) ^ 2) volume :=
          hK.1.mono' (hsm.continuous.pow 2).aestronglyMeasurable
            (Eventually.of_forall fun w => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hdom a (i - a) (by omega) w)
        exact ⟨hint, (integral_mono hint hK.1 (hdom a (i - a) (by omega))).trans hK.2⟩
      have hsum_int : ∀ s : Finset ℕ, (∀ a ∈ s, a ≤ i) →
          Integrable (fun w => ∑ a ∈ s, (Dxy a (i - a) f w) ^ 2) volume ∧
          ∫ w, (∑ a ∈ s, (Dxy a (i - a) f w) ^ 2) = ∑ a ∈ s, ∫ w, (Dxy a (i - a) f w) ^ 2 := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a s ha ih =>
          intro hs
          have ha_int := (hterm a (hs a (Finset.mem_insert_self _ _))).1
          obtain ⟨hs_int, hs_eq⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
          have heq : (fun w => ∑ b ∈ insert a s, (Dxy b (i - b) f w) ^ 2) =
              fun w => (Dxy a (i - a) f w) ^ 2 + ∑ b ∈ s, (Dxy b (i - b) f w) ^ 2 :=
            funext fun w => Finset.sum_insert ha
          refine ⟨heq ▸ ha_int.add hs_int, ?_⟩
          rw [heq, integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha]
      obtain ⟨hs_int, hs_eq⟩ := hsum_int (Finset.range (i + 1)) fun a ha => Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hci : Continuous (fun w => ‖iteratedFDeriv ℝ i f w‖ ^ 2) :=
        ((hf.continuous_iteratedFDeriv (by exact_mod_cast hi)).norm).pow 2
      have hint_i : Integrable (fun w => ‖iteratedFDeriv ℝ i f w‖ ^ 2) volume :=
        (hs_int.const_mul ((4 : ℝ) ^ i)).mono' hci.aestronglyMeasurable
          (Eventually.of_forall fun w => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact norm_iteratedFDeriv_sq_le_sum_Dxy_sq (hf.of_le (by exact_mod_cast hi)) w)
      refine ⟨hint_i, ?_⟩
      have h4i : (4 : ℝ) ^ i * ((i : ℝ) + 1) ≤ 16 * 3 := by
        have h1 : (4 : ℝ) ^ i ≤ (4 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hi
        have h2 : (i : ℝ) + 1 ≤ 3 := by exact_mod_cast (show i + 1 ≤ 3 by omega)
        nlinarith
      calc ∫ w, ‖iteratedFDeriv ℝ i f w‖ ^ 2
          ≤ ∫ w, (4 : ℝ) ^ i * ∑ a ∈ Finset.range (i + 1), (Dxy a (i - a) f w) ^ 2 :=
            integral_mono hint_i (hs_int.const_mul _) (norm_iteratedFDeriv_sq_le_sum_Dxy_sq (hf.of_le (by exact_mod_cast hi)))
        _ = (4 : ℝ) ^ i * ∑ a ∈ Finset.range (i + 1), ∫ w, (Dxy a (i - a) f w) ^ 2 := by
            rw [integral_const_mul, hs_eq]
        _ ≤ (4 : ℝ) ^ i * ∑ _a ∈ Finset.range (i + 1), (C_cz * A ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
              (hterm a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).2) (by positivity)
        _ = ((4 : ℝ) ^ i * ((i : ℝ) + 1)) * (C_cz * A ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ (16 * 3) * (C_cz * A ^ 2) := mul_le_mul_of_nonneg_right h4i (by positivity)
        _ = (4 * √3 * √C_cz * A) ^ 2 := by
            have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
            have hc : (√C_cz) ^ 2 = C_cz := Real.sq_sqrt hCcz_pos.le
            calc (16 * 3) * (C_cz * A ^ 2) = 16 * (√3) ^ 2 * (√C_cz) ^ 2 * A ^ 2 := by rw [h3, hc]; ring
              _ = (4 * √3 * √C_cz * A) ^ 2 := by ring
    have h := hSob (4 * √3 * √C_cz * A) f hA' hf hL2 z
    dsimp [C_K]; linarith
  have h1 : |(Kd ϱ d v z).1| ≤ C_K * A := by
    refine hcomp_bound (fun w => (Kd ϱ d v w).1) hcomp_cd.1 fun a b hab w => ?_
    have hc := (Dxy_Kd_commute ϱ hd hB a b (hv.of_le (by exact_mod_cast (show a + b + 1 ≤ 3 by omega)))
      (fun i hi q => hv_bd i (by omega) q)).1
    rw [congrFun hc w, ← sq_abs]
    have hle : |(Kd ϱ d (Dxy a b v) w).1| ≤ ‖Kd ϱ d (Dxy a b v) w‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (Kd ϱ d (Dxy a b v) w)
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have h2 : |(Kd ϱ d v z).2| ≤ C_K * A := by
    refine hcomp_bound (fun w => (Kd ϱ d v w).2) hcomp_cd.2 fun a b hab w => ?_
    have hc := (Dxy_Kd_commute ϱ hd hB a b (hv.of_le (by exact_mod_cast (show a + b + 1 ≤ 3 by omega)))
      (fun i hi q => hv_bd i (by omega) q)).2
    rw [congrFun hc w, ← sq_abs]
    have hle : |(Kd ϱ d (Dxy a b v) w).2| ≤ ‖Kd ϱ d (Dxy a b v) w‖ := by
      simpa [Real.norm_eq_abs] using norm_snd_le (Kd ϱ d (Dxy a b v) w)
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  exact ⟨h1, h2⟩

/-! ### Part 2: Inhomogeneous Linear Transport `solveInhomTransport` & `H^r` Change-of-Variables -/

/-- Explicit `2×2` determinant formula for `L : ℝ² →L[ℝ] ℝ²`. -/
lemma det_clm_prod_eq (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    LinearMap.det L.toLinearMap = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let e : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p i => if i = 0 then p.1 else p.2
      invFun := fun v => (v 0, v 1)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c p => by ext i; fin_cases i <;> simp
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun v => by ext i; fin_cases i <;> simp }
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap)
  have h1 : LinearMap.det L.toLinearMap = LinearMap.det f := (LinearMap.det_conj L.toLinearMap e).symm
  rw [h1, ← LinearMap.det_toMatrix' f, Matrix.det_fin_two]
  simp [f, LinearMap.toMatrix'_apply, e]

/-- For any continuous linear map `L : ℝ² →L[ℝ] ℝ²`, `|det L| ≤ 2 * ‖L‖²`! -/
lemma abs_det_clm_prod_le (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    |LinearMap.det L.toLinearMap| ≤ 2 * ‖L‖ ^ 2 := by
  rw [det_clm_prod_eq]
  have h00 : |(L (1, 0)).1| ≤ ‖L‖ := by
    have h1 : |(L (1, 0)).1| ≤ ‖L (1, 0)‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (L (1, 0))
    exact h1.trans ((L.le_opNorm (1, 0)).trans (by simp [Prod.norm_def]))
  have h10 : |(L (1, 0)).2| ≤ ‖L‖ := by
    have h1 : |(L (1, 0)).2| ≤ ‖L (1, 0)‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (L (1, 0))
    exact h1.trans ((L.le_opNorm (1, 0)).trans (by simp [Prod.norm_def]))
  have h01 : |(L (0, 1)).1| ≤ ‖L‖ := by
    have h1 : |(L (0, 1)).1| ≤ ‖L (0, 1)‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (L (0, 1))
    exact h1.trans ((L.le_opNorm (0, 1)).trans (by simp [Prod.norm_def]))
  have h11 : |(L (0, 1)).2| ≤ ‖L‖ := by
    have h1 : |(L (0, 1)).2| ≤ ‖L (0, 1)‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (L (0, 1))
    exact h1.trans ((L.le_opNorm (0, 1)).trans (by simp [Prod.norm_def]))
  calc |(L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2|
      ≤ |(L (1, 0)).1 * (L (0, 1)).2| + |(L (0, 1)).1 * (L (1, 0)).2| := abs_sub _ _
    _ = |(L (1, 0)).1| * |(L (0, 1)).2| + |(L (0, 1)).1| * |(L (1, 0)).2| := by rw [abs_mul, abs_mul]
    _ ≤ ‖L‖ * ‖L‖ + ‖L‖ * ‖L‖ := add_le_add
        (mul_le_mul h00 h11 (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul h01 h10 (abs_nonneg _) (norm_nonneg _))
    _ = 2 * ‖L‖ ^ 2 := by ring

/-- Change of variables for `L²` integrals under a global `C¹` diffeomorphism `Φ, Ψ : ℝ² → ℝ²`
with `‖DΨ‖ ≤ B`! -/
lemma integral_comp_diffeo_le {Φ Ψ : ℝ × ℝ → ℝ × ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hΨ_c1 : ContDiff ℝ 1 Ψ) (hΨ_bd : ∀ q, ‖fderiv ℝ Ψ q‖ ≤ B)
    (hΦΨ : ∀ q, Φ (Ψ q) = q) (hΨΦ : ∀ p, Ψ (Φ p) = p)
    {g : ℝ × ℝ → ℝ} (hg_c : Continuous g) (hg_nn : ∀ q, 0 ≤ g q) (hg_int : Integrable g volume) :
    Integrable (fun p => g (Φ p)) volume ∧
    ∫ p, g (Φ p) ≤ (2 * B ^ 2) * ∫ q, g q := by
  have hΨ_fd : ∀ q ∈ (univ : Set (ℝ × ℝ)), HasFDerivWithinAt Ψ (fderiv ℝ Ψ q) univ q :=
    fun q _ => (hΨ_c1.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt
  have hΨ_inj : InjOn Ψ univ := fun q₁ _ q₂ _ h => by
    have := congrArg Φ h; rwa [hΦΨ, hΦΨ] at this
  have hΨ_img : Ψ '' univ = univ := by
    ext p; simp only [mem_image, mem_univ, true_and, iff_true]; exact ⟨Φ p, hΨΦ p⟩
  have hdet_le : ∀ q, |(fderiv ℝ Ψ q).det| ≤ 2 * B ^ 2 := fun q => by
    calc |(fderiv ℝ Ψ q).det| = |LinearMap.det (fderiv ℝ Ψ q).toLinearMap| := rfl
      _ ≤ 2 * ‖fderiv ℝ Ψ q‖ ^ 2 := abs_det_clm_prod_le _
      _ ≤ 2 * B ^ 2 := by gcongr; exact hΨ_bd q
  have hjac_int : Integrable (fun q => |(fderiv ℝ Ψ q).det| • g (Φ (Ψ q))) volume := by
    have hmeas : AEStronglyMeasurable (fun q => |(fderiv ℝ Ψ q).det| • g (Φ (Ψ q))) volume := by
      have hfd_c : Continuous (fderiv ℝ Ψ) := (hΨ_c1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      have hdet_c : Continuous (fun q => |(fderiv ℝ Ψ q).det|) := by
        have heq : (fun q => |(fderiv ℝ Ψ q).det|) =
            fun q => |(fderiv ℝ Ψ q (1, 0)).1 * (fderiv ℝ Ψ q (0, 1)).2 -
              (fderiv ℝ Ψ q (0, 1)).1 * (fderiv ℝ Ψ q (1, 0)).2| :=
          funext fun q => congrArg abs (det_clm_prod_eq _)
        have hc1 : Continuous (fun q => fderiv ℝ Ψ q (1, 0)) :=
          (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).continuous.comp hfd_c
        have hc2 : Continuous (fun q => fderiv ℝ Ψ q (0, 1)) :=
          (ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).continuous.comp hfd_c
        rw [heq]
        exact (((continuous_fst.comp hc1).mul (continuous_snd.comp hc2)).sub
          ((continuous_fst.comp hc2).mul (continuous_snd.comp hc1))).abs
      simp_rw [hΦΨ, smul_eq_mul]
      exact (hdet_c.mul hg_c).aestronglyMeasurable
    refine (hg_int.const_mul (2 * B ^ 2)).mono' hmeas (Eventually.of_forall fun q => ?_)
    rw [hΦΨ q, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (hg_nn q))]
    exact mul_le_mul_of_nonneg_right (hdet_le q) (hg_nn q)
  have hint_img : IntegrableOn (fun p => g (Φ p)) (Ψ '' univ) volume :=
    (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume MeasurableSet.univ hΨ_fd hΨ_inj
      (fun p => g (Φ p))).mpr (by simpa [integrableOn_univ] using hjac_int)
  rw [hΨ_img, integrableOn_univ] at hint_img
  refine ⟨hint_img, ?_⟩
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ hΨ_fd hΨ_inj
    (fun p => g (Φ p))
  rw [hΨ_img, setIntegral_univ, setIntegral_univ] at hcov
  rw [hcov]
  calc ∫ q, |(fderiv ℝ Ψ q).det| • g (Φ (Ψ q))
      ≤ ∫ q, (2 * B ^ 2) * g q := by
        refine integral_mono hjac_int (hg_int.const_mul (2 * B ^ 2)) fun q => ?_
        rw [hΦΨ q, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hdet_le q) (hg_nn q)
    _ = (2 * B ^ 2) * ∫ q, g q := integral_const_mul _ _

/-- Pullback of `HkPlaneLe r` under a global `C^r` diffeomorphism `Φ, Ψ : ℝ² → ℝ²` with bounded
derivatives `≤ B` (`1 ≤ B`)! -/
lemma HkPlaneLe_comp_diffeo {r : ℕ} (_hr : 1 ≤ r) {B M : ℝ} (hB : 1 ≤ B) (_hM : 0 ≤ M)
    {Φ Ψ : ℝ × ℝ → ℝ × ℝ} (hΦ : ContDiff ℝ r Φ) (hΨ : ContDiff ℝ 1 Ψ)
    (hΦ_bd : ∀ j, 1 ≤ j → j ≤ r → ∀ p, ‖iteratedFDeriv ℝ j Φ p‖ ≤ B)
    (hΨ_bd : ∀ q, ‖fderiv ℝ Ψ q‖ ≤ B)
    (hΦΨ : ∀ q, Φ (Ψ q) = q) (hΨΦ : ∀ p, Ψ (Φ p) = p)
    {h : ℝ × ℝ → ℝ} (hh : HkPlaneLe r h M) :
    HkPlaneLe r (h ∘ Φ) (√(2 * B ^ 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) * B ^ r * M) := by
  have hcd : ContDiff ℝ r (h ∘ Φ) := hh.1.comp hΦ
  refine ⟨hcd, fun i hi => ?_⟩
  have hi_le : (i : WithTop ℕ∞) ≤ r := by exact_mod_cast hi
  have hpt_sq : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ i (h ∘ Φ) p‖ ^ 2 ≤
      ((i.factorial : ℝ) * B ^ i) ^ 2 * ((i : ℝ) + 1) *
        ∑ j ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2 := by
    intro p
    let S_h : ℝ := ∑ j ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j h (Φ p)‖
    have hcomp := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := i) (N := (r : WithTop ℕ∞))
      (g := h) (f := Φ) hh.1 hΦ hi_le p (C := S_h) (D := B)
      (fun l hl => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega)))
      (fun l hl1 hli => (hΦ_bd l hl1 (hli.trans hi) p).trans (le_self_pow₀ hB (by omega)))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (i + 1))
      (fun _ => (1 : ℝ)) (fun j => ‖iteratedFDeriv ℝ j h (Φ p)‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    calc ‖iteratedFDeriv ℝ i (h ∘ Φ) p‖ ^ 2
        ≤ ((i.factorial : ℝ) * S_h * B ^ i) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcomp 2
      _ = ((i.factorial : ℝ) * B ^ i) ^ 2 * S_h ^ 2 := by ring
      _ ≤ ((i.factorial : ℝ) * B ^ i) ^ 2 * (((i : ℝ) + 1) * ∑ j ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
          rwa [← hcast]
      _ = ((i.factorial : ℝ) * B ^ i) ^ 2 * ((i : ℝ) + 1) * ∑ j ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2 := by
          ring
  have hterm : ∀ j ≤ i, Integrable (fun p => ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2) volume ∧
      ∫ p, ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2 ≤ (2 * B ^ 2) * M ^ 2 := fun j hj => by
    have hc : Continuous (fun q => ‖iteratedFDeriv ℝ j h q‖ ^ 2) :=
      ((hh.1.continuous_iteratedFDeriv (by exact_mod_cast (hj.trans hi))).norm).pow 2
    obtain ⟨hint, hle⟩ := integral_comp_diffeo_le (by linarith) hΨ hΨ_bd hΦΨ hΨΦ hc (fun _ => sq_nonneg _)
      (hh.2 j (hj.trans hi)).1
    exact ⟨hint, hle.trans (mul_le_mul_of_nonneg_left (hh.2 j (hj.trans hi)).2 (by positivity))⟩
  have hsum_int : ∀ s : Finset ℕ, (∀ j ∈ s, j ≤ i) →
      Integrable (fun p => ∑ j ∈ s, ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2) volume ∧
      ∫ p, (∑ j ∈ s, ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2) = ∑ j ∈ s, ∫ p, ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2 := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      have ha_int := (hterm a (hs a (Finset.mem_insert_self _ _))).1
      obtain ⟨hs_int, hs_eq⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
      have heq : (fun p => ∑ b ∈ insert a s, ‖iteratedFDeriv ℝ b h (Φ p)‖ ^ 2) =
          fun p => ‖iteratedFDeriv ℝ a h (Φ p)‖ ^ 2 + ∑ b ∈ s, ‖iteratedFDeriv ℝ b h (Φ p)‖ ^ 2 :=
        funext fun p => Finset.sum_insert ha
      refine ⟨heq ▸ ha_int.add hs_int, ?_⟩
      rw [heq, integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha]
  obtain ⟨hs_int, hs_eq⟩ := hsum_int (Finset.range (i + 1)) fun j hj => Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hci : Continuous (fun p => ‖iteratedFDeriv ℝ i (h ∘ Φ) p‖ ^ 2) :=
    ((hcd.continuous_iteratedFDeriv hi_le).norm).pow 2
  have hint_i : Integrable (fun p => ‖iteratedFDeriv ℝ i (h ∘ Φ) p‖ ^ 2) volume :=
    (hs_int.const_mul (((i.factorial : ℝ) * B ^ i) ^ 2 * ((i : ℝ) + 1))).mono' hci.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_sq p)
  refine ⟨hint_i, ?_⟩
  have hfac_le : (i.factorial : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hi
  have hBi_le : B ^ i ≤ B ^ r := pow_le_pow_right₀ hB hi
  have hi1_le : (i : ℝ) + 1 ≤ (r : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hi 1
  have hsq_coeff : ((i.factorial : ℝ) * B ^ i) ^ 2 * ((i : ℝ) + 1) ^ 2 ≤
      ((r : ℝ) + 1) ^ 2 * (r.factorial : ℝ) ^ 2 * (B ^ r) ^ 2 := by
    have h1 : (i.factorial : ℝ) * B ^ i ≤ (r.factorial : ℝ) * B ^ r :=
      mul_le_mul hfac_le hBi_le (by positivity) (by positivity)
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 := pow_le_pow_left₀ (by positivity) hi1_le 2
    calc ((i.factorial : ℝ) * B ^ i) ^ 2 * ((i : ℝ) + 1) ^ 2
        ≤ ((r.factorial : ℝ) * B ^ r) ^ 2 * ((r : ℝ) + 1) ^ 2 := mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = ((r : ℝ) + 1) ^ 2 * (r.factorial : ℝ) ^ 2 * (B ^ r) ^ 2 := by ring
  calc ∫ p, ‖iteratedFDeriv ℝ i (h ∘ Φ) p‖ ^ 2
      ≤ ∫ p, ((i.factorial : ℝ) * B ^ i) ^ 2 * ((i : ℝ) + 1) *
          ∑ j ∈ Finset.range (i + 1), ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2 :=
        integral_mono hint_i (hs_int.const_mul _) hpt_sq
    _ = ((i.factorial : ℝ) * B ^ i) ^ 2 * ((i : ℝ) + 1) *
          ∑ j ∈ Finset.range (i + 1), ∫ p, ‖iteratedFDeriv ℝ j h (Φ p)‖ ^ 2 := by
        rw [integral_const_mul, hs_eq]
    _ ≤ ((i.factorial : ℝ) * B ^ i) ^ 2 * ((i : ℝ) + 1) *
          ∑ _j ∈ Finset.range (i + 1), ((2 * B ^ 2) * M ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
          (hterm j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2) (by positivity)
    _ = (2 * B ^ 2) * (((i.factorial : ℝ) * B ^ i) ^ 2 * ((i : ℝ) + 1) ^ 2) * M ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 * B ^ 2) * (((r : ℝ) + 1) ^ 2 * (r.factorial : ℝ) ^ 2 * (B ^ r) ^ 2) * M ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_coeff (by positivity)) (sq_nonneg _)
    _ = (√(2 * B ^ 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) * B ^ r * M) ^ 2 := by
        have hsq : (√(2 * B ^ 2)) ^ 2 = 2 * B ^ 2 := Real.sq_sqrt (by positivity)
        calc (2 * B ^ 2) * (((r : ℝ) + 1) ^ 2 * (r.factorial : ℝ) ^ 2 * (B ^ r) ^ 2) * M ^ 2
            = (√(2 * B ^ 2)) ^ 2 * (((r : ℝ) + 1) ^ 2 * (r.factorial : ℝ) ^ 2 * (B ^ r) ^ 2) * M ^ 2 := by rw [hsq]
          _ = (√(2 * B ^ 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) * B ^ r * M) ^ 2 := by ring

/-- Flow semigroup composition property for `affFlow`:
`affFlow M F V_bd t0 τ s (affFlow M F V_bd t0 s t p) = affFlow M F V_bd t0 τ t p`! -/
lemma affFlow_comp {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) {t0 B : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {m : ℕ} (hm : 1 ≤ m) {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 m B V_bd)
    {τ s t : ℝ} (hτ : τ ∈ Icc 0 t0) (hs : s ∈ Icc 0 t0) (ht : t ∈ Icc 0 t0) (p : ℝ × ℝ) :
    affFlow M F V_bd t0 τ s (affFlow M F V_bd t0 s t p) = affFlow M F V_bd t0 τ t p := by
  obtain ⟨B_pull, hVp⟩ := boundedVel_pullbackVel hold ht0_pos ht0_le hV
  unfold affFlow
  rw [phiAffInvCLM_phiAffCLM (hold.flow.g_pos hold.trace ⟨hs.1, hs.2.trans ht0_le⟩).ne']
  rw [bdFlow_semigroup ht0_pos hm hVp hτ hs ht (phiAffInvCLM M F t p)]

/-- Backward time derivative of `affFlow`:
`d/dσ Φ(s, σ, q)|_{σ = t} = -D_q Φ(s, t, q) (affFieldCLM M F t q + V_bd t q)`! -/
lemma affFlow_hasDerivWithinAt_second {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) {t0 B : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {m : ℕ} (hm : 1 ≤ m) {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 m B V_bd)
    {s t : ℝ} (hs : s ∈ Icc 0 t0) (ht : t ∈ Icc 0 t0) (q : ℝ × ℝ) :
    HasDerivWithinAt (fun σ => affFlow M F V_bd t0 s σ q)
      (-(fderiv ℝ (fun p => affFlow M F V_bd t0 s t p) q (affFieldCLM M F t q + V_bd t q)))
      (Icc 0 t0) t := by
  let Φs : ℝ × (ℝ × ℝ) → ℝ × ℝ := fun a => affFlow M F V_bd t0 s a.1 a.2
  have hΦs_c1 : ContDiffOn ℝ 1 Φs (Icc 0 t0 ×ˢ univ) := contDiffOn_affFlow_one hold ht0_pos ht0_le hm hV hs
  have hΦs_fd : HasFDerivWithinAt Φs (fderivWithin ℝ Φs (Icc 0 t0 ×ˢ univ) (t, q)) (Icc 0 t0 ×ˢ univ) (t, q) :=
    (hΦs_c1.differentiableOn (by simp) (t, q) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  let L := fderivWithin ℝ Φs (Icc 0 t0 ×ˢ univ) (t, q)
  -- Partial in `σ` (keeping `q` fixed)
  have hpart_t : HasDerivWithinAt (fun σ => affFlow M F V_bd t0 s σ q) (L (1, (0 : ℝ × ℝ))) (Icc 0 t0) t := by
    have hcurve : HasDerivWithinAt (fun σ : ℝ => (σ, q)) ((1 : ℝ), (0 : ℝ × ℝ)) (Icc 0 t0) t :=
      (hasDerivWithinAt_id t (Icc 0 t0)).prodMk (hasDerivWithinAt_const t (Icc 0 t0) q)
    exact hΦs_fd.comp_hasDerivWithinAt t hcurve (fun (σ : ℝ) (hσ : σ ∈ Icc 0 t0) => (⟨hσ, mem_univ _⟩ : (σ, q) ∈ Icc 0 t0 ×ˢ univ))
  -- Partial in `q` (keeping `t` fixed)
  have hpart_q : ∀ v : ℝ × ℝ, L (0, v) = fderiv ℝ (fun p => affFlow M F V_bd t0 s t p) q v := by
    intro v
    have hsp : HasFDerivAt (fun p => affFlow M F V_bd t0 s t p)
        (L.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) q := by
      have hinj : HasFDerivAt (fun p : ℝ × ℝ => (t, p)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) q := by
        have h1 := (hasFDerivAt_const (𝕜 := ℝ) t q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q)
        have heq_clm : (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)) =
            ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) := by
          ext <;> simp
        exact heq_clm ▸ h1
      have hsub : HasFDerivWithinAt (fun p : ℝ × ℝ => (t, p)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) univ q :=
        hinj.hasFDerivWithinAt
      have hcomp := hΦs_fd.comp q hsub (fun (p : ℝ × ℝ) _ => (⟨ht, mem_univ _⟩ : (t, p) ∈ Icc 0 t0 ×ˢ univ))
      rwa [hasFDerivWithinAt_univ] at hcomp
    rw [hsp.fderiv]; rfl
  -- Differentiate `σ ↦ Φs (σ, affFlow M F V_bd t0 σ t q) = affFlow M F V_bd t0 s t q` (constant!) at `σ = t`!
  have hconst_eq : EqOn (fun σ => Φs (σ, affFlow M F V_bd t0 σ t q)) (fun _ => affFlow M F V_bd t0 s t q) (Icc 0 t0) :=
    fun σ hσ => affFlow_comp hold ht0_pos ht0_le hm hV hs hσ ht q
  have hγ : HasDerivWithinAt (fun σ => affFlow M F V_bd t0 σ t q)
      (affFieldCLM M F t q + V_bd t q) (Icc 0 t0) t := by
    have h1 := affFlow_hasDerivWithinAt hold ht0_pos ht0_le hm hV ht ht q
    rwa [affFlow_self hold ht0_pos ht0_le hm hV ht q] at h1
  have hcurve2 : HasDerivWithinAt (fun σ => (σ, affFlow M F V_bd t0 σ t q))
      ((1 : ℝ), affFieldCLM M F t q + V_bd t q) (Icc 0 t0) t :=
    (hasDerivWithinAt_id t (Icc 0 t0)).prodMk hγ
  have hcomp2 : HasDerivWithinAt (fun σ => Φs (σ, affFlow M F V_bd t0 σ t q))
      (L ((1 : ℝ), affFieldCLM M F t q + V_bd t q)) (Icc 0 t0) t := by
    have hself : (t, affFlow M F V_bd t0 t t q) = (t, q) := by rw [affFlow_self hold ht0_pos ht0_le hm hV ht q]
    have hΦs_fd' : HasFDerivWithinAt Φs L (Icc 0 t0 ×ˢ univ) (t, affFlow M F V_bd t0 t t q) := by
      rwa [hself]
    exact hΦs_fd'.comp_hasDerivWithinAt t hcurve2
      (fun (σ : ℝ) (hσ : σ ∈ Icc 0 t0) => (⟨hσ, mem_univ _⟩ : (σ, affFlow M F V_bd t0 σ t q) ∈ Icc 0 t0 ×ˢ univ))
  have hzero : HasDerivWithinAt (fun σ => Φs (σ, affFlow M F V_bd t0 σ t q)) 0 (Icc 0 t0) t :=
    (hasDerivWithinAt_const t (Icc 0 t0) (affFlow M F V_bd t0 s t q)).congr hconst_eq (hconst_eq ht)
  have hL0 : L ((1 : ℝ), affFieldCLM M F t q + V_bd t q) = 0 :=
    (hcomp2.derivWithin (uniqueDiffOn_Icc ht0_pos t ht)).symm.trans
      (hzero.derivWithin (uniqueDiffOn_Icc ht0_pos t ht))
  have hsplit : L ((1 : ℝ), affFieldCLM M F t q + V_bd t q) =
      L (1, (0 : ℝ × ℝ)) + L (0, affFieldCLM M F t q + V_bd t q) := by
    rw [← map_add]; congr 1; ext <;> simp
  rw [hsplit, hpart_q] at hL0
  have heq : L (1, (0 : ℝ × ℝ)) = -(fderiv ℝ (fun p => affFlow M F V_bd t0 s t p) q (affFieldCLM M F t q + V_bd t q)) :=
    eq_neg_of_add_eq_zero_left hL0
  rwa [heq] at hpart_t

/-- **Inhomogeneous backward linear transport solver**:
`v(t, p) = u_end(Φ(t₂, t, p)) - ∫ s in t..t₂, f(s, Φ(s, t, p))`
solves `∂_t v + (L_aff + V_bd) · ∇v = f`, `v(t₂) = u_end`! -/
def solveInhomTransport (M F : ℝ → Mat2) (V_bd : ℝ → ℝ × ℝ → ℝ × ℝ)
    (f : ℝ → ℝ × ℝ → ℝ) (t0 t₂ : ℝ) (u_end : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  u_end (affFlow M F V_bd t0 t₂ t p) - ∫ s in t..t₂, f s (affFlow M F V_bd t0 s t p)

/-- Joint continuity of `affFlow M F V_bd t0 s t p` in `(s, t, p)` on `(Icc 0 t0 ×ˢ Icc 0 t0) ×ˢ univ`. -/
lemma affFlow_continuousOn {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) {t0 B : ℝ} (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T)
    {m : ℕ} (hm : 1 ≤ m) {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 m B V_bd) :
    ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => affFlow M F V_bd t0 q.1.1 q.1.2 q.2)
      ((Icc 0 t0 ×ˢ Icc 0 t0) ×ˢ univ) := by
  obtain ⟨B_pull, hVp⟩ := boundedVel_pullbackVel hold ht0_pos ht0_le hV
  have hsub : Icc 0 t0 ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht0_le
  have hT_nn : 0 ≤ lv.T := ht0_pos.le.trans ht0_le
  have hphi := (continuousOn_phiAffCLM hold hT_nn).mono hsub
  have hphiInv := (continuousOn_phiAffInvCLM hold hT_nn).mono hsub
  have hbd := bdFlow_continuousOn ht0_pos hm hVp
  let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := (Icc 0 t0 ×ˢ Icc 0 t0) ×ˢ univ
  have harg : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1, phiAffInvCLM M F q.1.2 q.2)) S :=
    continuousOn_fst.prodMk ((hphiInv.comp (continuousOn_snd.comp continuousOn_fst (fun (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ S) => hq.1))
      (fun (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ S) => hq.1.2)).clm_apply continuousOn_snd)
  have hmid : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      bdFlow (pullbackVel M F V_bd) t0 q.1.1 q.1.2 (phiAffInvCLM M F q.1.2 q.2)) S :=
    hbd.comp harg (fun q hq => ⟨hq.1, mem_univ _⟩)
  exact (hphi.comp (continuousOn_fst.comp continuousOn_fst (fun (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ S) => hq.1))
    (fun (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ S) => hq.1.1)).clm_apply hmid

/-- Uniform flow derivative bound `B_Φ ≥ 1` covering all `1 ≤ j ≤ m` on `Icc 0 t0 ×ˢ Icc 0 t0`. -/
lemma exists_affFlow_deriv_bound (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ (C_m : ℝ) (c_m : ℕ), 1 ≤ C_m ∧
      ∀ {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ},
        OldHyp K τ_p lv M F b0 →
        ∀ {t0 Λ : ℝ}, 0 < t0 → t0 ≤ lv.T → 1 ≤ Λ →
          (∀ σ ∈ Icc 0 t0, ‖affFieldCLM M F σ‖ + B ≤ Λ) →
          ∀ {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ}, BoundedVel t0 m B V_bd →
          ∀ {s t : ℝ}, s ∈ Icc 0 t0 → t ∈ Icc 0 t0 →
          ∀ j, 1 ≤ j → j ≤ m → ∀ p : ℝ × ℝ,
            ‖iteratedFDeriv ℝ j (fun q => affFlow M F V_bd t0 s t q) p‖ ≤
              C_m * exp ((c_m : ℝ) * Λ * t0) := by
  have hex : ∀ j ∈ Finset.Icc 1 m, ∃ (Cj : ℝ) (cj : ℕ), 1 ≤ Cj ∧
      ∀ {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ},
        OldHyp K τ_p lv M F b0 →
        ∀ {t0 Λ : ℝ}, 0 < t0 → t0 ≤ lv.T → 1 ≤ Λ →
          (∀ σ ∈ Icc 0 t0, ‖affFieldCLM M F σ‖ + B ≤ Λ) →
          ∀ {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ}, BoundedVel t0 m B V_bd →
          ∀ {s t : ℝ}, s ∈ Icc 0 t0 → t ∈ Icc 0 t0 → ∀ p : ℝ × ℝ,
            ‖iteratedFDeriv ℝ j (fun q => affFlow M F V_bd t0 s t q) p‖ ≤
              Cj * exp ((cj : ℝ) * Λ * t0) := fun j hj =>
    norm_iteratedFDeriv_affFlow_le m B hB j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
  classical
  choose Cj cj hCj_ge1 hCj_bd using hex
  let C_m : ℝ := 1 + ∑ j ∈ (Finset.Icc 1 m).attach, Cj j.1 j.2
  let c_m : ℕ := (Finset.Icc 1 m).attach.sup (fun j => cj j.1 j.2)
  refine ⟨C_m, c_m, ?_, ?_⟩
  · have : 0 ≤ ∑ j ∈ (Finset.Icc 1 m).attach, Cj j.1 j.2 :=
      Finset.sum_nonneg fun j _ => by linarith [hCj_ge1 j.1 j.2]
    linarith
  intro K τ_p lv M F b0 hold t0 Λ ht0_pos ht0_le hΛ hΛ_bd V_bd hV s t hs ht j hj1 hjm p
  have hmem : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hj1, hjm⟩
  have h1 := hCj_bd j hmem hold ht0_pos ht0_le hΛ hΛ_bd hV hs ht p
  have hC_le : Cj j hmem ≤ C_m := by
    have hle : Cj j hmem ≤ ∑ k ∈ (Finset.Icc 1 m).attach, Cj k.1 k.2 :=
      Finset.single_le_sum (f := fun k : {x // x ∈ Finset.Icc 1 m} => Cj k.1 k.2)
        (fun k _ => by linarith [hCj_ge1 k.1 k.2]) (Finset.mem_attach _ ⟨j, hmem⟩)
    dsimp [C_m]; linarith
  have hc_le : (cj j hmem : ℝ) ≤ (c_m : ℝ) := by
    exact_mod_cast (Finset.le_sup (f := fun k : {x // x ∈ Finset.Icc 1 m} => cj k.1 k.2)
      (Finset.mem_attach _ ⟨j, hmem⟩))
  calc ‖iteratedFDeriv ℝ j (fun q => affFlow M F V_bd t0 s t q) p‖
      ≤ Cj j hmem * exp ((cj j hmem : ℝ) * Λ * t0) := h1
    _ ≤ C_m * exp ((c_m : ℝ) * Λ * t0) :=
        mul_le_mul hC_le (Real.exp_le_exp.mpr (by
          have : 0 ≤ Λ * t0 := mul_nonneg (by linarith) ht0_pos.le
          nlinarith)) (exp_pos _).le (by linarith [hCj_ge1 j hmem])

/-- 1-step differentiation under `∫ s in a..b` for any Banach space `E`. -/
private lemma intervalIntegral_hasFDerivAt_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b M : ℝ} (hab : a ≤ b) {G : ℝ → ℝ × ℝ → E}
    (hG_sm : ∀ s ∈ Icc a b, ContDiff ℝ 1 (G s))
    (hG_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (Icc a b ×ˢ univ))
    (hG'_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (G q.1) q.2) (Icc a b ×ˢ univ))
    (hG_bd : ∀ s ∈ Icc a b, ∀ p, ‖G s p‖ ≤ M)
    (hG'_bd : ∀ s ∈ Icc a b, ∀ p, ‖fderiv ℝ (G s) p‖ ≤ M) (p : ℝ × ℝ) :
    HasFDerivAt (fun q => ∫ s in a..b, G s q) (∫ s in a..b, fderiv ℝ (G s) p) p := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hIoc_sub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have heq1 : (fun q => ∫ s in a..b, G s q) = fun q => ∫ s, G s q ∂μ :=
    funext fun q => intervalIntegral.integral_of_le hab
  have heq2 : ∫ s in a..b, fderiv ℝ (G s) p = ∫ s, fderiv ℝ (G s) p ∂μ :=
    intervalIntegral.integral_of_le hab
  rw [heq1, heq2]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := E) (μ := μ)
    (F := fun q s => G s q) (F' := fun q s => fderiv ℝ (G s) q)
    (bound := fun _ => M) univ_mem ?_ ?_ ?_ ?_ (integrable_const M) ?_
  · refine Eventually.of_forall fun q => ?_
    have hc : ContinuousOn (fun s => G s q) (Icc a b) :=
      hG_c.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    exact (hc.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
  · have hc : ContinuousOn (fun s => G s p) (Icc a b) :=
      hG_c.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    refine (integrable_const M).mono' ((hc.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hG_bd s (hIoc_sub hs) p
  · have hc' : ContinuousOn (fun s => fderiv ℝ (G s) p) (Icc a b) :=
      hG'_c.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    exact (hc'.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs q _
    exact hG'_bd s (hIoc_sub hs) q
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs q _
    exact ((hG_sm s (hIoc_sub hs)).differentiable one_ne_zero q).hasFDerivAt

/-- Continuity of `p ↦ ∫ s in a..b, G s p` from joint continuity + uniform bound. -/
private lemma intervalIntegral_continuous_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b M : ℝ} (hab : a ≤ b) {G : ℝ → ℝ × ℝ → E}
    (hG_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) (Icc a b ×ˢ univ))
    (hG_bd : ∀ s ∈ Icc a b, ∀ p, ‖G s p‖ ≤ M) :
    Continuous (fun p => ∫ s in a..b, G s p) := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hIoc_sub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have heq : (fun p => ∫ s in a..b, G s p) = fun p => ∫ s, G s p ∂μ :=
    funext fun p => intervalIntegral.integral_of_le hab
  rw [heq]
  refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · intro p
    have hc : ContinuousOn (fun s => G s p) (Icc a b) :=
      hG_c.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
    exact (hc.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
  · intro p
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hG_bd s (hIoc_sub hs) p
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hc : ContinuousOn (fun p => G s p) univ :=
      hG_c.comp (continuousOn_const.prodMk continuousOn_id) (fun p _ => ⟨hIoc_sub hs, mem_univ _⟩)
    exact continuousOn_univ.mp hc

/-- Differentiating a compact-interval integral `p ↦ ∫ s in a..b, H s p` up to order `r`! -/
lemma contDiff_intervalIntegral_param {a b M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M) {r : ℕ}
    {H : ℝ → ℝ × ℝ → ℝ}
    (hH_sm : ∀ s ∈ Icc a b, ContDiff ℝ r (H s))
    (hH_jcont : ∀ j ≤ r, ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (H q.1) q.2) (Icc a b ×ˢ univ))
    (hH_bd : ∀ s ∈ Icc a b, ∀ j ≤ r, ∀ p, ‖iteratedFDeriv ℝ j (H s) p‖ ≤ M) :
    ContDiff ℝ r (fun p => ∫ s in a..b, H s p) ∧
    ∀ j ≤ r, ∀ p : ℝ × ℝ,
      iteratedFDeriv ℝ j (fun p => ∫ s in a..b, H s p) p = ∫ s in a..b, iteratedFDeriv ℝ j (H s) p := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hIoc_sub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  -- Prove representation of `iteratedFDeriv ℝ j` by induction on `j ≤ r`!
  have hrep : ∀ j ≤ r, ∀ p : ℝ × ℝ,
      iteratedFDeriv ℝ j (fun q => ∫ s in a..b, H s q) p = ∫ s in a..b, iteratedFDeriv ℝ j (H s) p := by
    intro j
    induction j with
    | zero =>
      intro _ p
      let e0 := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).symm.toContinuousLinearMap
      have he0 : iteratedFDeriv ℝ 0 (fun q => ∫ s in a..b, H s q) p = e0 (∫ s in a..b, H s p) := by
        ext v; simp [e0]
      have hint : Integrable (fun s => H s p) μ := by
        have hc : ContinuousOn (fun s => H s p) (Icc a b) := by
          have h0 := hH_jcont 0 (Nat.zero_le r)
          have hev : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ => T Fin.elim0) :=
            (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous
          exact (hev.comp_continuousOn h0).comp (continuousOn_id.prodMk continuousOn_const)
            (fun s hs => ⟨hs, mem_univ _⟩)
        exact (hc.integrableOn_Icc.mono_set hIoc_sub)
      rw [he0, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
      refine (e0.integral_comp_comm hint).symm.trans (integral_congr_ae (Eventually.of_forall fun s => ?_))
      ext v; simp [e0]
    | succ j ih =>
      intro hj p
      have heq_j : iteratedFDeriv ℝ j (fun q => ∫ s in a..b, H s q) =
          fun q => ∫ s in a..b, iteratedFDeriv ℝ j (H s) q := funext (ih (by omega))
      -- Continuity of `fderiv ℝ (iteratedFDeriv ℝ j (H s)) q` via `continuousMultilinearCurryLeftEquiv`!
      let eL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ × ℝ) ℝ).toContinuousLinearMap
      let eLs := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ × ℝ) ℝ).symm.toContinuousLinearMap
      have hfd_eq : ∀ s q, fderiv ℝ (iteratedFDeriv ℝ j (H s)) q = eL (iteratedFDeriv ℝ (j + 1) (H s) q) := by
        intro s q
        rw [iteratedFDeriv_succ_eq_comp_left]; simp [eL]
      have hG'_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (iteratedFDeriv ℝ j (H q.1)) q.2) (Icc a b ×ˢ univ) := by
        have h1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => eL (iteratedFDeriv ℝ (j + 1) (H q.1) q.2)) (Icc a b ×ˢ univ) :=
          eL.continuous.comp_continuousOn (hH_jcont (j + 1) hj)
        exact h1.congr fun q _ => hfd_eq q.1 q.2
      have hG'_bd : ∀ s ∈ Icc a b, ∀ q, ‖fderiv ℝ (iteratedFDeriv ℝ j (H s)) q‖ ≤ M := fun s hs q => by
        rw [hfd_eq s q]
        have hiso : ‖eL (iteratedFDeriv ℝ (j + 1) (H s) q)‖ = ‖iteratedFDeriv ℝ (j + 1) (H s) q‖ :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ × ℝ) ℝ).norm_map _
        rw [hiso]; exact hH_bd s hs (j + 1) hj q
      have hG_sm : ∀ s ∈ Icc a b, ContDiff ℝ 1 (iteratedFDeriv ℝ j (H s)) := fun s hs =>
        (hH_sm s hs).iteratedFDeriv_right (m := (1 : WithTop ℕ∞))
          (by exact_mod_cast (show 1 + j ≤ r by omega))
      have hfd := intervalIntegral_hasFDerivAt_param (M := M) hab (G := fun s => iteratedFDeriv ℝ j (H s))
        hG_sm (hH_jcont j (by omega)) hG'_c
        (fun s hs q => hH_bd s hs j (by omega) q) hG'_bd p
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, heq_j, hfd.fderiv]
      have hint_next : Integrable (fun s => iteratedFDeriv ℝ (j + 1) (H s) p) μ :=
        (((hH_jcont (j + 1) hj).comp (continuousOn_id.prodMk (continuousOn_const (c := p)))
          (fun s hs => ⟨hs, mem_univ _⟩)).integrableOn_Icc).mono_set hIoc_sub
      have heq_e : eLs (∫ s in a..b, fderiv ℝ (iteratedFDeriv ℝ j (H s)) p) =
          ∫ s in a..b, iteratedFDeriv ℝ (j + 1) (H s) p := by
        simp_rw [hfd_eq, intervalIntegral.integral_of_le hab]
        rw [eL.integral_comp_comm hint_next]
        exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ × ℝ) ℝ).symm_apply_apply _
      exact heq_e
  -- Prove `ContDiff ℝ r` from `hrep` + `hstep` + `hcont_int`!
  have hcd : ContDiff ℝ r (fun p => ∫ s in a..b, H s p) := by
    change ContDiff ℝ ((r : ℕ∞) : WithTop ℕ∞) _
    rw [contDiff_iff_continuous_differentiable]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have hj_nat : j ≤ r := by exact_mod_cast hj
      have heq_j : iteratedFDeriv ℝ j (fun q => ∫ s in a..b, H s q) =
          fun q => ∫ s in a..b, iteratedFDeriv ℝ j (H s) q := funext (hrep j hj_nat)
      rw [heq_j]
      exact intervalIntegral_continuous_param (M := M) hab (G := fun s => iteratedFDeriv ℝ j (H s))
        (hH_jcont j hj_nat) (fun s hs p => hH_bd s hs j hj_nat p)
    · have hj_nat : j < r := by exact_mod_cast hj
      have heq_j : iteratedFDeriv ℝ j (fun q => ∫ s in a..b, H s q) =
          fun q => ∫ s in a..b, iteratedFDeriv ℝ j (H s) q := funext (hrep j (by omega))
      rw [heq_j]
      intro p
      let eL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ × ℝ) ℝ).toContinuousLinearMap
      have hfd_eq : ∀ s q, fderiv ℝ (iteratedFDeriv ℝ j (H s)) q = eL (iteratedFDeriv ℝ (j + 1) (H s) q) := by
        intro s q; rw [iteratedFDeriv_succ_eq_comp_left]; simp [eL]
      have hG'_c : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (iteratedFDeriv ℝ j (H q.1)) q.2) (Icc a b ×ˢ univ) :=
        (eL.continuous.comp_continuousOn (hH_jcont (j + 1) (by omega))).congr fun q _ => hfd_eq q.1 q.2
      have hG'_bd : ∀ s ∈ Icc a b, ∀ q, ‖fderiv ℝ (iteratedFDeriv ℝ j (H s)) q‖ ≤ M := fun s hs q => by
        rw [hfd_eq s q]
        have hiso : ‖eL (iteratedFDeriv ℝ (j + 1) (H s) q)‖ = ‖iteratedFDeriv ℝ (j + 1) (H s) q‖ :=
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => ℝ × ℝ) ℝ).norm_map _
        rw [hiso]; exact hH_bd s hs (j + 1) (by omega) q
      have hG_sm : ∀ s ∈ Icc a b, ContDiff ℝ 1 (iteratedFDeriv ℝ j (H s)) := fun s hs =>
        (hH_sm s hs).iteratedFDeriv_right (m := (1 : WithTop ℕ∞))
          (by exact_mod_cast (show 1 + j ≤ r by omega))
      exact (intervalIntegral_hasFDerivAt_param (M := M) hab (G := fun s => iteratedFDeriv ℝ j (H s))
        hG_sm (hH_jcont j (by omega)) hG'_c
        (fun s hs q => hH_bd s hs j (by omega) q) hG'_bd p).differentiableAt
  exact ⟨hcd, hrep⟩

/-- 1st-order `fderiv` under a compact-interval integral (fast, avoids multilinear curry `isDefEq`!). -/
lemma fderiv_intervalIntegral_param {a b M : ℝ} (hab : a ≤ b) (_hM : 0 ≤ M)
    {H : ℝ → ℝ × ℝ → ℝ}
    (hH_sm : ∀ s ∈ Icc a b, ContDiff ℝ 1 (H s))
    (hH_c0 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => H q.1 q.2) (Icc a b ×ˢ univ))
    (hH_c1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (H q.1) q.2) (Icc a b ×ˢ univ))
    (hH_bd0 : ∀ s ∈ Icc a b, ∀ p, ‖H s p‖ ≤ M)
    (hH_bd1 : ∀ s ∈ Icc a b, ∀ p, ‖fderiv ℝ (H s) p‖ ≤ M) (p : ℝ × ℝ) :
    fderiv ℝ (fun q => ∫ s in a..b, H s q) p = ∫ s in a..b, fderiv ℝ (H s) p := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  have hIoc_sub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
  have heq1 : (fun q => ∫ s in a..b, H s q) = fun q => ∫ s, H s q ∂μ :=
    funext fun q => intervalIntegral.integral_of_le hab
  have heq2 : ∫ s in a..b, fderiv ℝ (H s) p = ∫ s, fderiv ℝ (H s) p ∂μ :=
    intervalIntegral.integral_of_le hab
  rw [heq1, heq2]
  have hfd : HasFDerivAt (fun q => ∫ s, H s q ∂μ) (∫ s, fderiv ℝ (H s) p ∂μ) p := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (E := ℝ) (μ := μ)
      (F := fun q s => H s q) (F' := fun q s => fderiv ℝ (H s) q)
      (bound := fun _ => M) univ_mem ?_ ?_ ?_ ?_ (integrable_const M) ?_
    · refine Eventually.of_forall fun q => ?_
      have hc : ContinuousOn (fun s => H s q) (Icc a b) :=
        hH_c0.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
      exact (hc.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
    · have hc : ContinuousOn (fun s => H s p) (Icc a b) :=
        hH_c0.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
      refine (integrable_const M).mono' ((hc.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hH_bd0 s (hIoc_sub hs) p
    · have hc' : ContinuousOn (fun s => fderiv ℝ (H s) p) (Icc a b) :=
        hH_c1.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
      exact (hc'.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs q _
      exact hH_bd1 s (hIoc_sub hs) q
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs q _
      exact ((hH_sm s (hIoc_sub hs)).differentiable (by simp) q).hasFDerivAt
  exact hfd.fderiv

/-- **Complete specification of `solveInhomTransport`** on `[t₁, t₂] ⊆ [0, t0]`:
Given `r ≥ 2`, `V_bd` of class `BoundedVel t0 (r + 1) B_V`, `f` smooth `C^{r+1}` in space with
jointly continuous `f` and uniform `C^{r+1}` + `H^r` bounds, and `u_end` of class `C^{r+1}` with
uniform `C^{r+1}` + `H^r` bounds, `v = solveInhomTransport M F V_bd f t0 t₂ u_end` satisfies:
1. `v t₂ = u_end`
2. `∀ t ∈ Icc t₁ t₂, ContDiff ℝ r (v t)` with uniform `C^r` bound depending only on `B_Φ`
3. `∀ j ≤ r - 1, ContinuousOn (fun a => iteratedFDeriv ℝ j (v a.1) a.2) (Icc t₁ t₂ ×ˢ univ)`
4. `∀ t ∈ Icc t₁ t₂, HkPlaneLe r (v t) (C_H * (M_end + (t₂ - t₁) * M_f))`
5. Exact PDE `HasDerivWithinAt (fun s => v s p) (-(fderiv ℝ (v t) p (L_aff t p + V_bd t p)) + f t p) (Icc t₁ t₂) t`
6. `ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ)`. -/
theorem solveInhomTransport_spec {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) {t0 t₁ t₂ B_V B_Φ B_end B_f M_end M_f : ℝ}
    (ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht12 : t₁ < t₂) (ht2_le : t₂ ≤ t0)
    (hBΦ : 1 ≤ B_Φ) (hBend : 0 ≤ B_end) (hBf : 0 ≤ B_f) (hMend : 0 ≤ M_end) (hMf : 0 ≤ M_f)
    {r : ℕ} (hr : 2 ≤ r)
    {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel t0 (r + 1) B_V V_bd)
    (hΦ_bd : ∀ s ∈ Icc 0 t0, ∀ t ∈ Icc 0 t0, ∀ j, 1 ≤ j → j ≤ r + 1 → ∀ p,
      ‖iteratedFDeriv ℝ j (fun q => affFlow M F V_bd t0 s t q) p‖ ≤ B_Φ)
    {f : ℝ → ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => f a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hf_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ (r + 1 : ℕ) (f s))
    (hf_Cbd : ∀ s ∈ Icc t₁ t₂, ∀ j ≤ r + 1, ∀ p, ‖iteratedFDeriv ℝ j (f s) p‖ ≤ B_f)
    (hf_Hbd : ∀ s ∈ Icc t₁ t₂, HkPlaneLe r (f s) M_f)
    {u_end : ℝ × ℝ → ℝ}
    (hu_sm : ContDiff ℝ (r + 1 : ℕ) u_end)
    (hu_Cbd : ∀ j ≤ r + 1, ∀ p, ‖iteratedFDeriv ℝ j u_end p‖ ≤ B_end)
    (hu_Hbd : HkPlaneLe r u_end M_end) :
    let v := solveInhomTransport M F V_bd f t0 t₂ u_end
    let C_C : ℝ := ((r + 1).factorial : ℝ) * B_Φ ^ (r + 1) * ((r : ℝ) + 2)
    let C_H : ℝ := 2 * √(2 * B_Φ ^ 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) * B_Φ ^ r
    v t₂ = u_end ∧
    (∀ t ∈ Icc t₁ t₂, ContDiff ℝ r (v t) ∧
      ∀ j ≤ r, ∀ p, ‖iteratedFDeriv ℝ j (v t) p‖ ≤ C_C * (B_end + (t₂ - t₁) * B_f)) ∧
    (∀ j ≤ r - 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (v a.1) a.2) (Icc t₁ t₂ ×ˢ univ)) ∧
    (∀ t ∈ Icc t₁ t₂, HkPlaneLe r (v t) (C_H * (M_end + (t₂ - t₁) * M_f))) ∧
    (∀ t ∈ Icc t₁ t₂, ∀ p : ℝ × ℝ,
      HasDerivWithinAt (fun s => v s p)
        (-(fderiv ℝ (v t) p (affFieldCLM M F t p + V_bd t p)) + f t p) (Icc t₁ t₂) t) ∧
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
  intro v C_C C_H
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  have ht2_mem : t₂ ∈ Icc 0 t0 := hsub12 ⟨ht12.le, le_rfl⟩
  have hΦ_cont := affFlow_continuousOn hold ht0_pos ht0_le (by omega : 1 ≤ r + 1) hV
  have hCC_nn : 0 ≤ C_C := by dsimp [C_C]; positivity
  -- Define the integrand `H s t p := f s (affFlow M F V_bd t0 s t p)`.
  let H : ℝ → ℝ → ℝ × ℝ → ℝ := fun s t p => f s (affFlow M F V_bd t0 s t p)
  have hH_sm : ∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂, ContDiff ℝ (r + 1 : ℕ) (H s t) := fun s hs t ht =>
    (hf_sm s hs).comp (contDiff_affFlow_space hold ht0_pos ht0_le (by omega) hV (hsub12 hs) (hsub12 ht))
  have hH_Cbd : ∀ s ∈ Icc t₁ t₂, ∀ t ∈ Icc t₁ t₂, ∀ j ≤ r + 1, ∀ p,
      ‖iteratedFDeriv ℝ j (H s t) p‖ ≤ C_C * B_f := by
    intro s hs t ht j hj p
    have hΦs := contDiff_affFlow_space hold ht0_pos ht0_le (by omega : 1 ≤ r + 1) hV (hsub12 hs) (hsub12 ht)
    have hcomp := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := j) (N := ((r + 1 : ℕ) : WithTop ℕ∞))
      (g := f s) (f := fun q => affFlow M F V_bd t0 s t q)
      (hf_sm s hs) hΦs (by exact_mod_cast hj) p (C := B_f) (D := B_Φ)
      (fun l hl => hf_Cbd s hs l (by omega) _)
      (fun l hl1 hlj => (hΦ_bd s (hsub12 hs) t (hsub12 ht) l hl1 (by omega) p).trans (le_self_pow₀ hBΦ (by omega)))
    have hfac : (j.factorial : ℝ) * B_Φ ^ j ≤ ((r + 1).factorial : ℝ) * B_Φ ^ (r + 1) :=
      mul_le_mul (by exact_mod_cast Nat.factorial_le hj) (pow_le_pow_right₀ hBΦ hj) (by positivity) (by positivity)
    have h1 : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    calc ‖iteratedFDeriv ℝ j (H s t) p‖
        ≤ (j.factorial : ℝ) * B_f * B_Φ ^ j := hcomp
      _ = ((j.factorial : ℝ) * B_Φ ^ j) * B_f := by ring
      _ ≤ (((r + 1).factorial : ℝ) * B_Φ ^ (r + 1)) * B_f := mul_le_mul_of_nonneg_right hfac hBf
      _ ≤ (((r + 1).factorial : ℝ) * B_Φ ^ (r + 1) * ((r : ℝ) + 2)) * B_f := by
          nlinarith [mul_nonneg (show 0 ≤ ((r + 1).factorial : ℝ) * B_Φ ^ (r + 1) by positivity) hBf]
      _ = C_C * B_f := rfl
  have hH_jcont_s : ∀ t ∈ Icc t₁ t₂, ∀ j ≤ r,
      ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (H a.1 t) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    intro t ht j hj
    have hH_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => H a.1 t a.2) (Icc t₁ t₂ ×ˢ univ) := by
      refine hf_cont.comp (f := fun a : ℝ × (ℝ × ℝ) => (a.1, affFlow M F V_bd t0 a.1 t a.2)) ?_
        (fun a ha => ⟨ha.1, mem_univ _⟩)
      refine continuousOn_fst.prodMk (hΦ_cont.comp (f := fun a : ℝ × (ℝ × ℝ) => ((a.1, t), a.2))
        ((continuousOn_fst.prodMk continuousOn_const).prodMk continuousOn_snd)
        (fun a ha => ⟨⟨hsub12 ha.1, hsub12 ht⟩, mem_univ _⟩))
    let g : ℝ → ℝ × ℝ → ℝ := fun τ p => H (t₁ + τ) t p
    have hg_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => g a.1 a.2) (Icc 0 (t₂ - t₁) ×ˢ univ) :=
      hH_c0.comp (f := fun a : ℝ × (ℝ × ℝ) => (t₁ + a.1, a.2))
        ((continuousOn_const.add continuousOn_fst).prodMk continuousOn_snd)
        (fun a ha => ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, mem_univ _⟩)
    have hcont_g := continuousOn_iteratedFDeriv_of_unif_bound (T := t₂ - t₁) (n := j) (B := C_C * B_f)
      (mul_nonneg hCC_nn hBf) hg_cont
      (fun τ hτ => (hH_sm (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ t ht).of_le
        (by exact_mod_cast (show j + 1 ≤ r + 1 by omega)))
      (fun τ hτ k hk p => hH_Cbd (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ t ht k (by omega) p)
    exact (hcont_g.comp (f := fun a : ℝ × (ℝ × ℝ) => (a.1 - t₁, a.2))
      ((continuousOn_fst.sub continuousOn_const).prodMk continuousOn_snd)
      (fun a ha => ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, mem_univ _⟩)).congr fun a _ => by simp [g]
  -- Apply `contDiff_intervalIntegral_param` to `I t p := ∫ s in t..t₂, H s t p`!
  let I : ℝ → ℝ × ℝ → ℝ := fun t p => ∫ s in t..t₂, H s t p
  have hI_param : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ r (I t) ∧
      ∀ j ≤ r, ∀ p : ℝ × ℝ, iteratedFDeriv ℝ j (I t) p = ∫ s in t..t₂, iteratedFDeriv ℝ j (H s t) p := by
    intro t ht
    refine contDiff_intervalIntegral_param ht.2 (mul_nonneg hCC_nn hBf)
      (fun s hs => (hH_sm s ⟨ht.1.trans hs.1, hs.2⟩ t ht).of_le (by exact_mod_cast (show r ≤ r + 1 by omega)))
      (fun j hj => (hH_jcont_s t ht j hj).mono (Set.prod_mono (Icc_subset_Icc_left ht.1) Subset.rfl))
      (fun s hs j hj p => hH_Cbd s ⟨ht.1.trans hs.1, hs.2⟩ t ht j (by omega) p)
  -- First term `U t p := u_end (affFlow M F V_bd t0 t₂ t p)`: `C^r` + uniform `C^r` bound `≤ C_C * B_end`!
  let U : ℝ → ℝ × ℝ → ℝ := fun t p => u_end (affFlow M F V_bd t0 t₂ t p)
  have hU_sm : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ r (U t) := fun t ht =>
    (hu_sm.of_le (by exact_mod_cast (show r ≤ r + 1 by omega))).comp
      (contDiff_affFlow_space hold ht0_pos ht0_le (by omega) hV ht2_mem (hsub12 ht) |>.of_le (by exact_mod_cast (show r ≤ r + 1 by omega)))
  have hU_Cbd : ∀ t ∈ Icc t₁ t₂, ∀ j ≤ r, ∀ p, ‖iteratedFDeriv ℝ j (U t) p‖ ≤ C_C * B_end := by
    intro t ht j hj p
    have hΦt : ContDiff ℝ r (fun q => affFlow M F V_bd t0 t₂ t q) :=
      (contDiff_affFlow_space hold ht0_pos ht0_le (by omega : 1 ≤ r + 1) hV ht2_mem (hsub12 ht)).of_le
        (by exact_mod_cast (show r ≤ r + 1 by omega))
    have hu_r : ContDiff ℝ r u_end := hu_sm.of_le (by exact_mod_cast (show r ≤ r + 1 by omega))
    have hcomp := norm_iteratedFDeriv_comp_le (𝕜 := ℝ) (n := j) (N := (r : WithTop ℕ∞))
      (g := u_end) (f := fun q => affFlow M F V_bd t0 t₂ t q)
      hu_r hΦt (by exact_mod_cast hj) p (C := B_end) (D := B_Φ)
      (fun l hl => hu_Cbd l (by omega) _)
      (fun l hl1 hlj => (hΦ_bd t₂ ht2_mem t (hsub12 ht) l hl1 (by omega) p).trans (le_self_pow₀ hBΦ (by omega)))
    have hfac : (j.factorial : ℝ) * B_Φ ^ j ≤ ((r + 1).factorial : ℝ) * B_Φ ^ (r + 1) :=
      mul_le_mul (by exact_mod_cast Nat.factorial_le (by omega)) (pow_le_pow_right₀ hBΦ (by omega)) (by positivity) (by positivity)
    have h1 : (1 : ℝ) ≤ (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    calc ‖iteratedFDeriv ℝ j (U t) p‖
        ≤ (j.factorial : ℝ) * B_end * B_Φ ^ j := hcomp
      _ = ((j.factorial : ℝ) * B_Φ ^ j) * B_end := by ring
      _ ≤ (((r + 1).factorial : ℝ) * B_Φ ^ (r + 1)) * B_end := mul_le_mul_of_nonneg_right hfac hBend
      _ ≤ (((r + 1).factorial : ℝ) * B_Φ ^ (r + 1) * ((r : ℝ) + 2)) * B_end := by
          nlinarith [mul_nonneg (show 0 ≤ ((r + 1).factorial : ℝ) * B_Φ ^ (r + 1) by positivity) hBend]
      _ = C_C * B_end := rfl
  -- Item 1: `v t₂ = u_end`
  have hv_end : v t₂ = u_end := funext fun p => by
    simp [v, solveInhomTransport, affFlow_self hold ht0_pos ht0_le (by omega : 1 ≤ r + 1) hV ht2_mem p]
  -- Item 2: `ContDiff ℝ r (v t)` and uniform `C^r` bound!
  have hv_Cr : ∀ t ∈ Icc t₁ t₂, ContDiff ℝ r (v t) ∧
      ∀ j ≤ r, ∀ p, ‖iteratedFDeriv ℝ j (v t) p‖ ≤ C_C * (B_end + (t₂ - t₁) * B_f) := by
    intro t ht
    have hsm : ContDiff ℝ r (v t) := (hU_sm t ht).sub (hI_param t ht).1
    refine ⟨hsm, fun j hj p => ?_⟩
    have hsub_id := iteratedFDeriv_sub_apply (x := p) (i := j)
      (((hU_sm t ht).of_le (by exact_mod_cast hj)).contDiffAt (x := p))
      ((((hI_param t ht).1).of_le (by exact_mod_cast hj)).contDiffAt (x := p))
    have hI_bd : ‖iteratedFDeriv ℝ j (I t) p‖ ≤ (t₂ - t₁) * (C_C * B_f) := by
      rw [(hI_param t ht).2 j hj p]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := t₂)
        (f := fun s => iteratedFDeriv ℝ j (H s t) p) (C := C_C * B_f) fun s hs => by
          have hs_u : s ∈ Icc t t₂ := by
            have := Set.uIoc_subset_uIcc hs; rwa [Set.uIcc_of_le ht.2] at this
          exact hH_Cbd s ⟨ht.1.trans hs_u.1, hs_u.2⟩ t ht j (by omega) p
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)] at h1
      calc ‖∫ s in t..t₂, iteratedFDeriv ℝ j (H s t) p‖ ≤ C_C * B_f * (t₂ - t) := h1
        _ ≤ C_C * B_f * (t₂ - t₁) := mul_le_mul_of_nonneg_left (by linarith [ht.1]) (mul_nonneg hCC_nn hBf)
        _ = (t₂ - t₁) * (C_C * B_f) := mul_comm _ _
    change ‖iteratedFDeriv ℝ j (U t - I t) p‖ ≤ _
    rw [hsub_id]
    calc ‖iteratedFDeriv ℝ j (U t) p - iteratedFDeriv ℝ j (I t) p‖
        ≤ ‖iteratedFDeriv ℝ j (U t) p‖ + ‖iteratedFDeriv ℝ j (I t) p‖ := norm_sub_le _ _
      _ ≤ C_C * B_end + (t₂ - t₁) * (C_C * B_f) := add_le_add (hU_Cbd t ht j hj p) hI_bd
      _ = C_C * (B_end + (t₂ - t₁) * B_f) := by ring
  -- Item 3: Joint continuity of `v` (first `j = 0`, then all `j ≤ r - 1` via `continuousOn_iteratedFDeriv_of_unif_bound`!)
  have hv_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have hU_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => U a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
      hu_sm.continuous.comp_continuousOn (hΦ_cont.comp (f := fun a : ℝ × (ℝ × ℝ) => ((t₂, a.1), a.2))
        ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
        (fun a ha => ⟨⟨ht2_mem, hsub12 ha.1⟩, mem_univ _⟩))
    have hI_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => I a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
      -- Rewrite `∫ s in t..t₂, H s t p = (t₂ - t) * ∫ u in 0..1, H (t + u * (t₂ - t)) t p`!
      have hrew : EqOn (fun a : ℝ × (ℝ × ℝ) => I a.1 a.2)
          (fun a => (t₂ - a.1) * ∫ u in Ioc (0 : ℝ) 1, H (a.1 + u * (t₂ - a.1)) a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
        rintro ⟨t, p⟩ ⟨ht, -⟩
        dsimp [I]
        rw [← intervalIntegral.integral_of_le zero_le_one]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp
        · have hne : t₂ - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
          have hch := intervalIntegral.integral_comp_mul_add (f := fun s => H s t p) (a := (0 : ℝ)) (b := 1)
            (c := t₂ - t) (d := t) hne
          simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hch
          have heq : (fun u : ℝ => H (t + u * (t₂ - t)) t p) = fun u => H ((t₂ - t) * u + t) t p :=
            funext fun u => by ring_nf
          rw [heq, hch, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      refine ContinuousOn.congr ?_ hrew
      refine (continuousOn_const.sub continuousOn_fst).mul ?_
      -- Continuity of `(t, p) ↦ ∫ u in Ioc 0 1, H (t + u * (t₂ - t)) t p` by DCT on `Ioc 0 1`!
      have hH_all_c : ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => H q.1.1 q.1.2 q.2)
          ((Icc t₁ t₂ ×ˢ Icc t₁ t₂) ×ˢ univ) := by
        refine hf_cont.comp (f := fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.1, affFlow M F V_bd t0 q.1.1 q.1.2 q.2)) ?_
          (fun q hq => ⟨hq.1.1, mem_univ _⟩)
        exact (continuousOn_fst.comp continuousOn_fst (fun (q : (ℝ × ℝ) × (ℝ × ℝ)) (hq : q ∈ (Icc t₁ t₂ ×ˢ Icc t₁ t₂) ×ˢ univ) => hq.1)).prodMk
          (hΦ_cont.mono (Set.prod_mono (Set.prod_mono hsub12 hsub12) Subset.rfl))
      have hμ01_fin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
      refine continuousOn_of_dominated (bound := fun _ => B_f) ?_ ?_ (integrable_const B_f) ?_
      · rintro ⟨t, p⟩ ⟨ht, -⟩
        have hc : ContinuousOn (fun u : ℝ => H (t + u * (t₂ - t)) t p) (Icc 0 1) :=
          hH_all_c.comp (f := fun u : ℝ => ((t + u * (t₂ - t), t), p))
            (((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).prodMk continuousOn_const).prodMk continuousOn_const)
            (fun u hu => ⟨⟨⟨by nlinarith [ht.1, ht.2, hu.1], by nlinarith [ht.1, ht.2, hu.2]⟩, ht⟩, mem_univ _⟩)
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · rintro ⟨t, p⟩ ⟨ht, -⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hs : t + u * (t₂ - t) ∈ Icc t₁ t₂ :=
          ⟨by nlinarith [ht.1, ht.2, hu.1], by nlinarith [ht.1, ht.2, hu.2]⟩
        simpa [H, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hf_Cbd _ hs 0 (Nat.zero_le _) _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact hH_all_c.comp (f := fun a : ℝ × (ℝ × ℝ) => ((a.1 + u * (t₂ - a.1), a.1), a.2))
          (((continuousOn_fst.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_fst))).prodMk
            continuousOn_fst).prodMk continuousOn_snd)
          (fun a ha => ⟨⟨⟨by nlinarith [ha.1.1, ha.1.2, hu.1], by nlinarith [ha.1.1, ha.1.2, hu.2]⟩, ha.1⟩, mem_univ _⟩)
    exact hU_c0.sub hI_c0
  have hv_jcont : ∀ j ≤ r - 1, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ j (v a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
    intro j hj
    let g : ℝ → ℝ × ℝ → ℝ := fun τ p => v (t₁ + τ) p
    have hg_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => g a.1 a.2) (Icc 0 (t₂ - t₁) ×ˢ univ) :=
      hv_c0.comp (f := fun a : ℝ × (ℝ × ℝ) => (t₁ + a.1, a.2))
        ((continuousOn_const.add continuousOn_fst).prodMk continuousOn_snd)
        (fun a ha => ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, mem_univ _⟩)
    have hcont_g := continuousOn_iteratedFDeriv_of_unif_bound (T := t₂ - t₁) (n := j)
      (B := C_C * (B_end + (t₂ - t₁) * B_f)) (by positivity) hg_cont
      (fun τ hτ => ((hv_Cr (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1).of_le
        (by exact_mod_cast (show j + 1 ≤ r by omega)))
      (fun τ hτ k hk p => (hv_Cr (t₁ + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).2 k (by omega) p)
    exact (hcont_g.comp (f := fun a : ℝ × (ℝ × ℝ) => (a.1 - t₁, a.2))
      ((continuousOn_fst.sub continuousOn_const).prodMk continuousOn_snd)
      (fun a ha => ⟨⟨by linarith [ha.1.1], by linarith [ha.1.2]⟩, mem_univ _⟩)).congr fun a _ => by simp [g]
  -- Item 4: `HkPlaneLe r (v t)` via `HkPlaneLe_comp_diffeo` + Fubini on `I t`!
  have hv_Hr : ∀ t ∈ Icc t₁ t₂, HkPlaneLe r (v t) (C_H * (M_end + (t₂ - t₁) * M_f)) := by
    intro t ht
    let C_d : ℝ := √(2 * B_Φ ^ 2) * ((r : ℝ) + 1) * (r.factorial : ℝ) * B_Φ ^ r
    have hCd_nn : 0 ≤ C_d := by dsimp [C_d]; positivity
    have hCH_eq : C_H = 2 * C_d := by dsimp [C_H, C_d]; ring
    have hU_Hr : HkPlaneLe r (U t) (C_d * M_end) := by
      refine HkPlaneLe_comp_diffeo (by omega) hBΦ hMend
        ((contDiff_affFlow_space hold ht0_pos ht0_le (by omega) hV ht2_mem (hsub12 ht)).of_le (by exact_mod_cast (show r ≤ r + 1 by omega)))
        ((contDiff_affFlow_space hold ht0_pos ht0_le (by omega) hV (hsub12 ht) ht2_mem).of_le (by exact_mod_cast (show 1 ≤ r + 1 by omega)))
        (fun j hj1 hjr p => hΦ_bd t₂ ht2_mem t (hsub12 ht) j hj1 (by omega) p)
        (fun q => by rw [← norm_iteratedFDeriv_one]; exact hΦ_bd t (hsub12 ht) t₂ ht2_mem 1 le_rfl (by omega) q)
        (fun q => by rw [affFlow_comp hold ht0_pos ht0_le (by omega) hV ht2_mem (hsub12 ht) ht2_mem q,
          affFlow_self hold ht0_pos ht0_le (by omega) hV ht2_mem q])
        (fun p => by rw [affFlow_comp hold ht0_pos ht0_le (by omega) hV (hsub12 ht) ht2_mem (hsub12 ht) p,
          affFlow_self hold ht0_pos ht0_le (by omega) hV (hsub12 ht) p])
        hu_Hbd
    have hH_Hr : ∀ s ∈ Icc t t₂, HkPlaneLe r (H s t) (C_d * M_f) := fun s hs =>
      HkPlaneLe_comp_diffeo (by omega) hBΦ hMf
        ((contDiff_affFlow_space hold ht0_pos ht0_le (by omega) hV (hsub12 ⟨ht.1.trans hs.1, hs.2⟩) (hsub12 ht)).of_le
          (by exact_mod_cast (show r ≤ r + 1 by omega)))
        ((contDiff_affFlow_space hold ht0_pos ht0_le (by omega) hV (hsub12 ht) (hsub12 ⟨ht.1.trans hs.1, hs.2⟩)).of_le
          (by exact_mod_cast (show 1 ≤ r + 1 by omega)))
        (fun j hj1 hjr p => hΦ_bd s (hsub12 ⟨ht.1.trans hs.1, hs.2⟩) t (hsub12 ht) j hj1 (by omega) p)
        (fun q => by rw [← norm_iteratedFDeriv_one]; exact hΦ_bd t (hsub12 ht) s (hsub12 ⟨ht.1.trans hs.1, hs.2⟩) 1 le_rfl (by omega) q)
        (fun q => by rw [affFlow_comp hold ht0_pos ht0_le (by omega) hV (hsub12 ⟨ht.1.trans hs.1, hs.2⟩) (hsub12 ht) (hsub12 ⟨ht.1.trans hs.1, hs.2⟩) q,
          affFlow_self hold ht0_pos ht0_le (by omega) hV (hsub12 ⟨ht.1.trans hs.1, hs.2⟩) q])
        (fun p => by rw [affFlow_comp hold ht0_pos ht0_le (by omega) hV (hsub12 ht) (hsub12 ⟨ht.1.trans hs.1, hs.2⟩) (hsub12 ht) p,
          affFlow_self hold ht0_pos ht0_le (by omega) hV (hsub12 ht) p])
        (hf_Hbd s ⟨ht.1.trans hs.1, hs.2⟩)
    -- `HkPlaneLe r (I t) ((t₂ - t₁) * C_d * M_f)` via Cauchy–Schwarz in `s` + Fubini!
    have hI_Hr : HkPlaneLe r (I t) ((t₂ - t₁) * (C_d * M_f)) := by
      refine ⟨(hI_param t ht).1, fun j hj => ?_⟩
      let μs : Measure ℝ := volume.restrict (Ioc t t₂)
      have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
      have hcs_s : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (I t) p‖ ^ 2 ≤
          (t₂ - t) * ∫ s in Ioc t t₂, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2 := by
        intro p
        rw [(hI_param t ht).2 j hj p]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · simp
        · set g : ℝ → ℝ := fun s => ‖iteratedFDeriv ℝ j (H s t) p‖
          have hg_c : ContinuousOn g (Icc t t₂) :=
            ((hH_jcont_s t ht j hj).comp (continuousOn_id.prodMk continuousOn_const)
              (fun (s : ℝ) (hs : s ∈ Icc t t₂) => ⟨⟨ht.1.trans hs.1, hs.2⟩, mem_univ _⟩)).norm
          have h1 : ‖∫ s in t..t₂, iteratedFDeriv ℝ j (H s t) p‖ ≤ ∫ s in t..t₂, g s :=
            intervalIntegral.norm_integral_le_integral_norm ht.2
          set m := (∫ s in t..t₂, g s) / (t₂ - t)
          have hnn : 0 ≤ ∫ s in t..t₂, (g s - m) ^ 2 :=
            intervalIntegral.integral_nonneg ht.2 fun _ _ => sq_nonneg _
          have hexp : (fun s => (g s - m) ^ 2) = fun s => ((g s) ^ 2 - (2 * m) * g s) + m ^ 2 :=
            funext fun s => by ring
          have hI1 : IntervalIntegrable (fun s => (g s) ^ 2) volume t t₂ := (hg_c.pow 2).intervalIntegrable_of_Icc ht.2
          have hI2 : IntervalIntegrable (fun s => (2 * m) * g s) volume t t₂ := (hg_c.const_mul _).intervalIntegrable_of_Icc ht.2
          rw [hexp, intervalIntegral.integral_add (hI1.sub hI2) intervalIntegrable_const,
            intervalIntegral.integral_sub hI1 hI2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const, smul_eq_mul] at hnn
          have hm_eq : ∫ s in t..t₂, g s = m * (t₂ - t) := by dsimp [m]; field_simp [(sub_pos.mpr hlt).ne']
          have hcs2 : (∫ s in t..t₂, g s) ^ 2 ≤ (t₂ - t) * ∫ s in t..t₂, (g s) ^ 2 := by
            rw [hm_eq] at hnn ⊢; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hnn]
          rw [← intervalIntegral.integral_of_le ht.2]
          exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hcs2
      -- Fubini on `(s, p) ↦ ‖iteratedFDeriv ℝ j (H s t) p‖²` over `μs.prod volume`!
      have hprod_swap : Integrable (fun q : ℝ × (ℝ × ℝ) => ‖iteratedFDeriv ℝ j (H q.1 t) q.2‖ ^ 2) (μs.prod volume) := by
        have hmeas : AEStronglyMeasurable (fun q : ℝ × (ℝ × ℝ) => ‖iteratedFDeriv ℝ j (H q.1 t) q.2‖ ^ 2)
            (μs.prod volume) := by
          have hc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => ‖iteratedFDeriv ℝ j (H q.1 t) q.2‖ ^ 2)
              (Icc t t₂ ×ˢ univ) :=
            (((hH_jcont_s t ht j hj).mono (Set.prod_mono (Icc_subset_Icc_left ht.1) Subset.rfl)).norm).pow 2
          have hsub_ms : Ioc t t₂ ×ˢ (univ : Set (ℝ × ℝ)) ⊆ Icc t t₂ ×ˢ univ :=
            Set.prod_mono Ioc_subset_Icc_self Subset.rfl
          have hprod_eq : μs.prod (volume : Measure (ℝ × ℝ)) =
              (volume.prod (volume : Measure (ℝ × ℝ))).restrict (Ioc t t₂ ×ˢ univ) := by
            rw [← Measure.prod_restrict, Measure.restrict_univ]
          rw [hprod_eq]
          exact (hc.mono hsub_ms).aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
        refine (integrable_prod_iff hmeas).mpr ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact ((hH_Hr s (Ioc_subset_Icc_self hs)).2 j hj).1
        · refine (integrable_const ((C_d * M_f) ^ 2)).mono' ?_ ?_
          · exact hmeas.norm.integral_prod_right'
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have hnn_int : 0 ≤ ∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2 :=
              integral_nonneg fun _ => sq_nonneg _
            have habs : (fun p : ℝ × ℝ => ‖‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2‖) =
                fun p => ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2 :=
              funext fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            rw [habs, Real.norm_eq_abs, abs_of_nonneg hnn_int]
            exact ((hH_Hr s (Ioc_subset_Icc_self hs)).2 j hj).2
      have hrhs_int : Integrable (fun p : ℝ × ℝ => (t₂ - t) * ∫ s in Ioc t t₂, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2) volume :=
        hprod_swap.integral_prod_right.const_mul (t₂ - t)
      have hlhs_int : Integrable (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ j (I t) p‖ ^ 2) volume :=
        hrhs_int.mono' ((((hI_param t ht).1.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm).pow 2).aestronglyMeasurable
          (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hcs_s p)
      refine ⟨hlhs_int, ?_⟩
      have hswap : ∫ p : ℝ × ℝ, (∫ s in Ioc t t₂, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2) =
          ∫ s in Ioc t t₂, ∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2 :=
        (MeasureTheory.integral_integral_swap hprod_swap).symm
      have hbd_s : ∫ s in Ioc t t₂, (∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2) ≤
          (t₂ - t) * (C_d * M_f) ^ 2 := by
        have hint_s : Integrable (fun s => ∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2) μs :=
          hprod_swap.integral_prod_left
        calc ∫ s in Ioc t t₂, (∫ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2)
            ≤ ∫ _s in Ioc t t₂, (C_d * M_f) ^ 2 := by
              refine integral_mono_ae hint_s (integrable_const _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              exact ((hH_Hr s (Ioc_subset_Icc_self hs)).2 j hj).2
          _ = (t₂ - t) * (C_d * M_f) ^ 2 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
      calc ∫ p, ‖iteratedFDeriv ℝ j (I t) p‖ ^ 2
          ≤ ∫ p, (t₂ - t) * ∫ s in Ioc t t₂, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2 :=
            integral_mono hlhs_int hrhs_int hcs_s
        _ = (t₂ - t) * ∫ p, ∫ s in Ioc t t₂, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2 := integral_const_mul _ _
        _ = (t₂ - t) * ∫ s in Ioc t t₂, ∫ p, ‖iteratedFDeriv ℝ j (H s t) p‖ ^ 2 := by rw [hswap]
        _ ≤ (t₂ - t) * ((t₂ - t) * (C_d * M_f) ^ 2) := mul_le_mul_of_nonneg_left hbd_s (sub_nonneg.mpr ht.2)
        _ ≤ (t₂ - t₁) * ((t₂ - t₁) * (C_d * M_f) ^ 2) := by
            have hle : t₂ - t ≤ t₂ - t₁ := by linarith [ht.1]
            have hnn : 0 ≤ t₂ - t := sub_nonneg.mpr ht.2
            exact mul_le_mul hle (mul_le_mul_of_nonneg_right hle (sq_nonneg _)) (by positivity) (by linarith)
        _ = ((t₂ - t₁) * (C_d * M_f)) ^ 2 := by ring
    -- Combine `U t - I t` via `(a - b)² ≤ 2 a² + 2 b² ≤ (2 (A + B))²`!
    refine ⟨(hv_Cr t ht).1, fun j hj => ?_⟩
    have hpt : ∀ p : ℝ × ℝ, ‖iteratedFDeriv ℝ j (v t) p‖ ^ 2 ≤
        2 * ‖iteratedFDeriv ℝ j (U t) p‖ ^ 2 + 2 * ‖iteratedFDeriv ℝ j (I t) p‖ ^ 2 := fun p => by
      have hsub_id := iteratedFDeriv_sub_apply (x := p) (i := j)
        (((hU_sm t ht).of_le (by exact_mod_cast hj)).contDiffAt (x := p))
        ((((hI_param t ht).1).of_le (by exact_mod_cast hj)).contDiffAt (x := p))
      change ‖iteratedFDeriv ℝ j (U t - I t) p‖ ^ 2 ≤ _
      rw [hsub_id]
      have h1 : ‖iteratedFDeriv ℝ j (U t) p - iteratedFDeriv ℝ j (I t) p‖ ≤
          ‖iteratedFDeriv ℝ j (U t) p‖ + ‖iteratedFDeriv ℝ j (I t) p‖ := norm_sub_le _ _
      nlinarith [norm_nonneg (iteratedFDeriv ℝ j (U t) p - iteratedFDeriv ℝ j (I t) p),
        sq_nonneg (‖iteratedFDeriv ℝ j (U t) p‖ - ‖iteratedFDeriv ℝ j (I t) p‖)]
    have hdom_int : Integrable (fun p => 2 * ‖iteratedFDeriv ℝ j (U t) p‖ ^ 2 + 2 * ‖iteratedFDeriv ℝ j (I t) p‖ ^ 2) volume :=
      ((hU_Hr.2 j hj).1.const_mul 2).add ((hI_Hr.2 j hj).1.const_mul 2)
    have hlhs_int : Integrable (fun p => ‖iteratedFDeriv ℝ j (v t) p‖ ^ 2) volume :=
      hdom_int.mono' ((((hv_Cr t ht).1.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt p)
    refine ⟨hlhs_int, ?_⟩
    calc ∫ p, ‖iteratedFDeriv ℝ j (v t) p‖ ^ 2
        ≤ ∫ p, (2 * ‖iteratedFDeriv ℝ j (U t) p‖ ^ 2 + 2 * ‖iteratedFDeriv ℝ j (I t) p‖ ^ 2) :=
          integral_mono hlhs_int hdom_int hpt
      _ = 2 * (∫ p, ‖iteratedFDeriv ℝ j (U t) p‖ ^ 2) + 2 * (∫ p, ‖iteratedFDeriv ℝ j (I t) p‖ ^ 2) := by
          rw [integral_add ((hU_Hr.2 j hj).1.const_mul 2) ((hI_Hr.2 j hj).1.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ ≤ 2 * (C_d * M_end) ^ 2 + 2 * ((t₂ - t₁) * (C_d * M_f)) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left (hU_Hr.2 j hj).2 (by norm_num))
            (mul_le_mul_of_nonneg_left (hI_Hr.2 j hj).2 (by norm_num))
      _ ≤ (C_H * (M_end + (t₂ - t₁) * M_f)) ^ 2 := by
          rw [hCH_eq]
          have h1 : 0 ≤ C_d * M_end := mul_nonneg hCd_nn hMend
          have h2 : 0 ≤ (t₂ - t₁) * (C_d * M_f) := mul_nonneg (sub_nonneg.mpr ht12.le) (mul_nonneg hCd_nn hMf)
          nlinarith [sq_nonneg (C_d * M_end), sq_nonneg ((t₂ - t₁) * (C_d * M_f))]
  -- Item 5: Exact PDE `HasDerivWithinAt` on `Icc t₁ t₂`!
  have hv_pde : ∀ t ∈ Icc t₁ t₂, ∀ p : ℝ × ℝ,
      HasDerivWithinAt (fun σ => v σ p)
        (-(fderiv ℝ (v t) p (affFieldCLM M F t p + V_bd t p)) + f t p) (Icc t₁ t₂) t := by
    intro t ht p
    let w : ℝ × ℝ := affFieldCLM M F t p + V_bd t p
    -- Part A: derivative of `σ ↦ U σ p = u_end (Φ(t₂, σ, p))`
    have hU_d : HasDerivWithinAt (fun σ => U σ p) (-(fderiv ℝ (U t) p w)) (Icc t₁ t₂) t := by
      have hΦ_d := (affFlow_hasDerivWithinAt_second hold ht0_pos ht0_le (by omega : 1 ≤ r + 1) hV ht2_mem (hsub12 ht) p).mono hsub12
      have hcomp := ((hu_sm.differentiable (by simp) (affFlow M F V_bd t0 t₂ t p)).hasFDerivAt).comp_hasDerivWithinAt t hΦ_d
      have hfd_U : fderiv ℝ (U t) p =
          (fderiv ℝ u_end (affFlow M F V_bd t0 t₂ t p)).comp (fderiv ℝ (fun q => affFlow M F V_bd t0 t₂ t q) p) := by
        have h1 := ((hu_sm.differentiable (by simp) (affFlow M F V_bd t0 t₂ t p)).hasFDerivAt).comp p
          ((contDiff_affFlow_space hold ht0_pos ht0_le (by omega) hV ht2_mem (hsub12 ht)).differentiable (by simp) p).hasFDerivAt
        exact h1.fderiv
      have heq_val : -(fderiv ℝ (U t) p w) =
          fderiv ℝ u_end (affFlow M F V_bd t0 t₂ t p)
            (-(fderiv ℝ (fun q => affFlow M F V_bd t0 t₂ t q) p w)) := by
        rw [hfd_U, ContinuousLinearMap.comp_apply, map_neg]
      rw [heq_val]
      exact hcomp
    -- Part B: derivative of `σ ↦ I σ p = ∫ s in σ..t₂, H s σ p` is `-f t p - fderiv ℝ (I t) p w`!
    have hI_d : HasDerivWithinAt (fun σ => I σ p) (-f t p - fderiv ℝ (I t) p w) (Icc t₁ t₂) t := by
      -- For every `s ∈ Icc t₁ t₂`, `σ ↦ H s σ p` has derivative `-fderiv ℝ (H s t) p w` at `σ = t` (within `Icc t₁ t₂`)
      -- AND uniform bound `|d/dτ H s τ p| ≤ B_dt` on `Icc t₁ t₂`!
      have hH_dt : ∀ s ∈ Icc t₁ t₂, ∀ τ ∈ Icc t₁ t₂,
          HasDerivWithinAt (fun σ => H s σ p)
            (-(fderiv ℝ (H s τ) p (affFieldCLM M F τ p + V_bd τ p))) (Icc t₁ t₂) τ := by
        intro s hs τ hτ
        have hΦ_d := (affFlow_hasDerivWithinAt_second hold ht0_pos ht0_le (by omega : 1 ≤ r + 1) hV
          (hsub12 hs) (hsub12 hτ) p).mono hsub12
        have hcomp := (((hf_sm s hs).differentiable (by simp) (affFlow M F V_bd t0 s τ p)).hasFDerivAt).comp_hasDerivWithinAt τ hΦ_d
        have hfd_H : fderiv ℝ (H s τ) p =
            (fderiv ℝ (f s) (affFlow M F V_bd t0 s τ p)).comp (fderiv ℝ (fun q => affFlow M F V_bd t0 s τ q) p) := by
          have h1 := (((hf_sm s hs).differentiable (by simp) (affFlow M F V_bd t0 s τ p)).hasFDerivAt).comp p
            ((contDiff_affFlow_space hold ht0_pos ht0_le (by omega) hV (hsub12 hs) (hsub12 hτ)).differentiable (by simp) p).hasFDerivAt
          exact h1.fderiv
        have heq_val : -(fderiv ℝ (H s τ) p (affFieldCLM M F τ p + V_bd τ p)) =
            fderiv ℝ (f s) (affFlow M F V_bd t0 s τ p)
              (-(fderiv ℝ (fun q => affFlow M F V_bd t0 s τ q) p (affFieldCLM M F τ p + V_bd τ p))) := by
          rw [hfd_H, ContinuousLinearMap.comp_apply, map_neg]
        rw [heq_val]
        exact hcomp
      -- Uniform bound on `|d/dτ H s τ p|` for `s, τ ∈ Icc t₁ t₂`!
      obtain ⟨M_aff, hM_aff⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_affFieldCLM hold).mono (Icc_subset_Icc_right ht0_le) |>.mono hsub12)
      let B_w : ℝ := max M_aff 0 * ‖p‖ + B_V
      have hBw_nn : 0 ≤ B_w := by dsimp [B_w]; have := hV.B_nonneg; positivity
      have hw_bd : ∀ τ ∈ Icc t₁ t₂, ‖affFieldCLM M F τ p + V_bd τ p‖ ≤ B_w := fun τ hτ =>
        (norm_add_le _ _).trans (add_le_add
          (((affFieldCLM M F τ).le_opNorm p).trans (mul_le_mul_of_nonneg_right ((hM_aff τ hτ).trans (le_max_left _ _)) (norm_nonneg _)))
          (hV.norm_le (hsub12 hτ) p))
      let B_dt : ℝ := C_C * B_f * B_w
      have hBdt_nn : 0 ≤ B_dt := mul_nonneg (mul_nonneg hCC_nn hBf) hBw_nn
      have hH_dt_bd : ∀ s ∈ Icc t₁ t₂, ∀ τ ∈ Icc t₁ t₂,
          ‖-(fderiv ℝ (H s τ) p (affFieldCLM M F τ p + V_bd τ p))‖ ≤ B_dt := fun s hs τ hτ => by
        rw [norm_neg]
        have h1 : ‖fderiv ℝ (H s τ) p‖ ≤ C_C * B_f := by
          rw [← norm_iteratedFDeriv_one]; exact hH_Cbd s hs τ hτ 1 (by omega) p
        exact ((fderiv ℝ (H s τ) p).le_opNorm _).trans (mul_le_mul h1 (hw_bd τ hτ) (norm_nonneg _) (mul_nonneg hCC_nn hBf))
      -- By MVT on `Icc t₁ t₂`, `|H s σ p - H s t p| ≤ B_dt * |σ - t|` for all `s, σ ∈ Icc t₁ t₂`!
      have hH_lip : ∀ s ∈ Icc t₁ t₂, ∀ σ ∈ Icc t₁ t₂, ‖H s σ p - H s t p‖ ≤ B_dt * |σ - t| := fun s hs σ hσ => by
        simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun τ => H s τ p) (hH_dt s hs) (hH_dt_bd s hs) (convex_Icc t₁ t₂) ht hσ
      -- Prove `HasDerivWithinAt` directly via `hasDerivWithinAt_iff_tendsto_slope`!
      rw [hasDerivWithinAt_iff_tendsto_slope]
      -- Split `slope (fun σ => I σ p) t σ` into:
      --   `(σ - t)⁻¹ * (∫ s in σ..t, H s t p)`  (tends to `-H t t p = -f t p`!)
      -- + `(σ - t)⁻¹ * (∫ s in t..t₂, (H s σ p - H s t p))`  (tends to `∫ s in t..t₂, -fderiv (H s t) p w = -fderiv (I t) p w` by DCT!)
      -- + `(σ - t)⁻¹ * (∫ s in σ..t, (H s σ p - H s t p))`  (bounded by `B_dt * |σ - t| → 0`!)
      have hH_c_s : ContinuousOn (fun s => H s t p) (Icc t₁ t₂) := by
        have h0 := hH_jcont_s t ht 0 (Nat.zero_le r)
        have hev : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ => T Fin.elim0) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous
        exact (hev.comp_continuousOn h0).comp (continuousOn_id.prodMk continuousOn_const)
          (fun s hs => ⟨hs, mem_univ _⟩)
      have hterm1 : Tendsto (fun σ => (σ - t)⁻¹ * ∫ s in σ..t, H s t p) (𝓝[Icc t₁ t₂ \ {t}] t) (𝓝 (-f t p)) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hcl⟩ := Metric.continuousWithinAt_iff.mp (hH_c_s t ht) (ε / 2) (half_pos hε)
        refine ⟨δ, hδ, fun σ hσ hdist => ?_⟩
        have hσ_ne : σ - t ≠ 0 := sub_ne_zero.mpr (Set.mem_sdiff_singleton.mp hσ).2
        have hsub_u : uIcc σ t ⊆ Icc t₁ t₂ := uIcc_subset_Icc hσ.1 ht
        have hHtt : H t t p = f t p := by
          simp [H, affFlow_self hold ht0_pos ht0_le (by omega : 1 ≤ r + 1) hV (hsub12 ht) p]
        have hdiff : (σ - t)⁻¹ * (∫ s in σ..t, H s t p) - (-f t p) =
            (σ - t)⁻¹ * ∫ s in σ..t, (H s t p - H t t p) := by
          rw [← hHtt, intervalIntegral.integral_sub ((hH_c_s.mono hsub_u).intervalIntegrable) intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, mul_sub]
          have h1 : (σ - t)⁻¹ * ((t - σ) * H t t p) = -H t t p := by
            have : t - σ = -(σ - t) := by ring
            rw [this, neg_mul, mul_neg, inv_mul_cancel_left₀ hσ_ne]
          rw [h1]
        rw [Real.dist_eq, hdiff, abs_mul, abs_inv]
        have hnorm : |∫ s in σ..t, (H s t p - H t t p)| ≤ (ε / 2) * |t - σ| := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
          have hs_u : s ∈ uIcc σ t := Set.uIoc_subset_uIcc hs
          have hs_dist : dist s t < δ := by
            rw [Real.dist_eq] at hdist ⊢
            rcases le_total σ t with hle | hle
            · rw [uIcc_of_le hle] at hs_u
              rw [abs_of_nonpos (by linarith [hs_u.2])]
              rw [abs_of_nonpos (by linarith)] at hdist; linarith [hs_u.1]
            · rw [uIcc_of_ge hle] at hs_u
              rw [abs_of_nonneg (by linarith [hs_u.1])]
              rw [abs_of_nonneg (by linarith)] at hdist; linarith [hs_u.2]
          have hc := hcl (hsub_u hs_u) hs_dist
          rw [dist_eq_norm] at hc; exact hc.le
        rw [abs_sub_comm t σ] at hnorm
        have hpos_abs : 0 < |σ - t| := abs_pos.mpr hσ_ne
        calc |σ - t|⁻¹ * |∫ s in σ..t, (H s t p - H t t p)|
            ≤ |σ - t|⁻¹ * ((ε / 2) * |σ - t|) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpos_abs.le)
          _ = ε / 2 := by field_simp [hpos_abs.ne']
          _ < ε := by linarith
      have hterm2 : Tendsto (fun σ => (σ - t)⁻¹ * ∫ s in t..t₂, (H s σ p - H s t p))
          (𝓝[Icc t₁ t₂ \ {t}] t) (𝓝 (-(fderiv ℝ (I t) p w))) := by
        let μs : Measure ℝ := volume.restrict (Ioc t t₂)
        have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
        have hfderiv_I : fderiv ℝ (I t) p w = ∫ s in t..t₂, fderiv ℝ (H s t) p w := by
          have hH_c0_t : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => H q.1 t q.2) (Icc t t₂ ×ˢ univ) := by
            have h0 := (hH_jcont_s t ht 0 (Nat.zero_le r)).mono (Set.prod_mono (Icc_subset_Icc_left ht.1) Subset.rfl)
            have hev : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ => T Fin.elim0) :=
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous
            exact hev.comp_continuousOn h0
          have hH_c1_t : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (H q.1 t) q.2) (Icc t t₂ ×ˢ univ) := by
            let e1 := (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).toContinuousLinearMap
            have h1 := (hH_jcont_s t ht 1 (by omega)).mono (Set.prod_mono (Icc_subset_Icc_left ht.1) Subset.rfl)
            exact (e1.continuous.comp_continuousOn h1).congr fun q _ => ContinuousLinearMap.ext fun v => by simp [e1]
          have hfd_I := fderiv_intervalIntegral_param ht.2 (mul_nonneg hCC_nn hBf)
            (fun s hs => (hH_sm s ⟨ht.1.trans hs.1, hs.2⟩ t ht).of_le (by exact_mod_cast (show 1 ≤ r + 1 by omega)))
            hH_c0_t hH_c1_t
            (fun s hs q => by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hH_Cbd s ⟨ht.1.trans hs.1, hs.2⟩ t ht 0 (Nat.zero_le _) q)
            (fun s hs q => by rw [← norm_iteratedFDeriv_one]; exact hH_Cbd s ⟨ht.1.trans hs.1, hs.2⟩ t ht 1 (by omega) q)
            p
          have hint1 : Integrable (fun s => fderiv ℝ (H s t) p) μs := by
            have hc : ContinuousOn (fun s => fderiv ℝ (H s t) p) (Icc t t₂) :=
              hH_c1_t.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
            exact (integrable_const (C_C * B_f)).mono' ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                  rw [← norm_iteratedFDeriv_one]
                  exact hH_Cbd s ⟨ht.1.trans hs.1.le, hs.2⟩ t ht 1 (by omega) p)
          change fderiv ℝ (fun q => ∫ s in t..t₂, H s t q) p w = _
          rw [hfd_I, intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
          exact ((ContinuousLinearMap.apply ℝ ℝ w).integral_comp_comm hint1).symm
        rw [hfderiv_I, ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht.2]
        have hrew : ∀ σ ∈ Icc t₁ t₂ \ {t},
            (σ - t)⁻¹ * (∫ s in t..t₂, (H s σ p - H s t p)) =
              ∫ s, ((σ - t)⁻¹ * (H s σ p - H s t p)) ∂μs := fun σ _ => by
          rw [intervalIntegral.integral_of_le ht.2, ← integral_const_mul]
        refine (tendsto_integral_filter_of_dominated_convergence (μ := μs)
          (F := fun σ s => (σ - t)⁻¹ * (H s σ p - H s t p))
          (f := fun s => -(fderiv ℝ (H s t) p w))
          (bound := fun _ => B_dt) ?_ ?_ (integrable_const B_dt) ?_).congr' ?_
        · refine Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ => ?_
          have hc_σ : ContinuousOn (fun s => H s σ p) (Icc t t₂) := by
            have h0 := hH_jcont_s σ hσ.1 0 (Nat.zero_le r)
            have hev : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ => T Fin.elim0) :=
              (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous
            exact (hev.comp_continuousOn h0).comp (continuousOn_id.prodMk continuousOn_const)
              (fun s hs => ⟨⟨ht.1.trans hs.1, hs.2⟩, mem_univ _⟩)
          have hc_diff : ContinuousOn (fun s => (σ - t)⁻¹ * (H s σ p - H s t p)) (Icc t t₂) :=
            continuousOn_const.mul (hc_σ.sub (hH_c_s.mono (Icc_subset_Icc_left ht.1)))
          exact (hc_diff.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
        · refine Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ => ?_
          have hσ_ne : σ - t ≠ 0 := sub_ne_zero.mpr (Set.mem_sdiff_singleton.mp hσ).2
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_mul, abs_inv]
          have h1 := hH_lip s ⟨ht.1.trans hs.1.le, hs.2⟩ σ hσ.1
          rw [Real.norm_eq_abs] at h1
          have hpos_abs : 0 < |σ - t| := abs_pos.mpr hσ_ne
          calc |σ - t|⁻¹ * |H s σ p - H s t p|
              ≤ |σ - t|⁻¹ * (B_dt * |σ - t|) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos_abs.le)
            _ = B_dt := by field_simp [hpos_abs.ne']
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hd := (hasDerivWithinAt_iff_tendsto_slope.mp (hH_dt s ⟨ht.1.trans hs.1.le, hs.2⟩ t ht))
          refine hd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun σ _ => ?_)
          simp [slope_def_field, div_eq_inv_mul]
        · exact Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ => (hrew σ hσ).symm
      have hterm3 : Tendsto (fun σ => (σ - t)⁻¹ * ∫ s in σ..t, (H s σ p - H s t p))
          (𝓝[Icc t₁ t₂ \ {t}] t) (𝓝 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        refine ⟨ε / (B_dt + 1), by positivity, fun σ hσ hdist => ?_⟩
        have hσ_ne : σ - t ≠ 0 := sub_ne_zero.mpr (Set.mem_sdiff_singleton.mp hσ).2
        have hsub_u : uIcc σ t ⊆ Icc t₁ t₂ := uIcc_subset_Icc hσ.1 ht
        rw [Real.dist_eq, sub_zero, abs_mul, abs_inv]
        have hnorm : |∫ s in σ..t, (H s σ p - H s t p)| ≤ (B_dt * |σ - t|) * |t - σ| := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
            hH_lip s (hsub_u (Set.uIoc_subset_uIcc hs)) σ hσ.1
        rw [abs_sub_comm t σ] at hnorm
        have hpos_abs : 0 < |σ - t| := abs_pos.mpr hσ_ne
        rw [Real.dist_eq] at hdist
        calc |σ - t|⁻¹ * |∫ s in σ..t, (H s σ p - H s t p)|
            ≤ |σ - t|⁻¹ * (B_dt * |σ - t| * |σ - t|) := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpos_abs.le)
          _ = B_dt * |σ - t| := by field_simp [hpos_abs.ne']
          _ ≤ (B_dt + 1) * |σ - t| := by nlinarith [hpos_abs]
          _ < (B_dt + 1) * (ε / (B_dt + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
          _ = ε := by field_simp [(show B_dt + 1 ≠ 0 by positivity)]
      -- Combine the 3 terms: `slope (I · p) t σ = term1 + term2 + term3`!
      have hcomb := (hterm1.add hterm2).add hterm3
      rw [add_zero] at hcomb
      refine hcomb.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ => ?_)
      have hc_σ : ContinuousOn (fun s => H s σ p) (Icc t₁ t₂) := by
        have h0 := hH_jcont_s σ hσ.1 0 (Nat.zero_le r)
        have hev : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ => T Fin.elim0) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) ℝ Fin.elim0).continuous
        exact (hev.comp_continuousOn h0).comp (continuousOn_id.prodMk continuousOn_const)
          (fun s hs => ⟨hs, mem_univ _⟩)
      have hsplit_int : I σ p - I t p =
          (∫ s in σ..t, H s t p) + (∫ s in t..t₂, (H s σ p - H s t p)) + (∫ s in σ..t, (H s σ p - H s t p)) := by
        dsimp [I]
        have hsub_σt : uIcc σ t ⊆ Icc t₁ t₂ := uIcc_subset_Icc hσ.1 ht
        have hsub_tt2 : uIcc t t₂ ⊆ Icc t₁ t₂ := uIcc_subset_Icc ht ⟨ht12.le, le_rfl⟩
        have h1 := (intervalIntegral.integral_add_adjacent_intervals
          ((hc_σ.mono hsub_σt).intervalIntegrable (μ := volume))
          ((hc_σ.mono hsub_tt2).intervalIntegrable (μ := volume))).symm
        have h2 := intervalIntegral.integral_sub
          ((hc_σ.mono hsub_tt2).intervalIntegrable (μ := volume))
          ((hH_c_s.mono hsub_tt2).intervalIntegrable (μ := volume))
        have h3 := intervalIntegral.integral_sub
          ((hc_σ.mono hsub_σt).intervalIntegrable (μ := volume))
          ((hH_c_s.mono hsub_σt).intervalIntegrable (μ := volume))
        linarith
      simp only [slope_def_field, div_eq_inv_mul, hsplit_int]
      ring
    -- Combine `U` and `I`!
    have hr_ne0 : ((r : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    have hfd_v : fderiv ℝ (v t) p = fderiv ℝ (U t) p - fderiv ℝ (I t) p := by
      have h1 := (((hU_sm t ht).differentiable hr_ne0 p).hasFDerivAt).sub
        ((((hI_param t ht).1).differentiable hr_ne0 p).hasFDerivAt)
      exact h1.fderiv
    have hsub := hU_d.sub hI_d
    have heq_sub : -(fderiv ℝ (v t) p w) + f t p = -(fderiv ℝ (U t) p w) - (-f t p - fderiv ℝ (I t) p w) := by
      rw [hfd_v]
      change -(fderiv ℝ (U t) p w - fderiv ℝ (I t) p w) + f t p = _
      ring
    rw [heq_sub]; exact hsub
  -- Item 6: `ContDiffOn ℝ 1` via `contDiffOn_one_of_partials`!
  have hv_c1 : ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
    have huz_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (v a.1) a.2) (Icc t₁ t₂ ×ˢ univ) := by
      let e1 := (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).toContinuousLinearMap
      have h1 := e1.continuous.comp_continuousOn (hv_jcont 1 (by omega))
      exact h1.congr fun a _ => ContinuousLinearMap.ext fun w => by simp [e1]
    have hvel_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => affFieldCLM M F a.1 a.2 + V_bd a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
      have h1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => affFieldCLM M F a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
        (((continuousOn_affFieldCLM hold).mono (Icc_subset_Icc_right ht0_le) |>.mono hsub12).comp
          continuousOn_fst (fun (a : ℝ × (ℝ × ℝ)) (ha : a ∈ Icc t₁ t₂ ×ˢ univ) => ha.1)).clm_apply continuousOn_snd
      have h2 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_bd a.1 a.2) (Icc t₁ t₂ ×ˢ univ) := by
        have h0 := (hV.cont 0 (Nat.zero_le _)).mono (Set.prod_mono hsub12 Subset.rfl)
        have hev : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) => T Fin.elim0) :=
          (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous
        exact hev.comp_continuousOn h0
      exact h1.add h2
    have hut_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) =>
        -(fderiv ℝ (v a.1) a.2 (affFieldCLM M F a.1 a.2 + V_bd a.1 a.2)) + f a.1 a.2) (Icc t₁ t₂ ×ˢ univ) :=
      (huz_cont.clm_apply hvel_cont).neg.add hf_cont
    have hr_ne0 : ((r : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    exact contDiffOn_one_of_partials (u := v)
      (ut := fun t p => -(fderiv ℝ (v t) p (affFieldCLM M F t p + V_bd t p)) + f t p)
      (uz := fun t p => fderiv ℝ (v t) p)
      ht12 hut_cont huz_cont hv_pde
      (fun t ht z => ((hv_Cr t ht).1.differentiable hr_ne0 z).hasFDerivAt)
  exact ⟨hv_end, hv_Cr, hv_jcont, hv_Hr, hv_pde, hv_c1⟩

/-! ### Part 3: Cutoff-Weighted `L²` Energy Identity for Linear Transport -/

/-- Exact `x`-partial derivative of the square cutoff `sqrCutoff ϱ R`. -/
lemma partialX_sqrCutoff (ϱ : GevreyBump) (R : ℝ) (z : ℝ × ℝ) :
    partialX (sqrCutoff ϱ R) z = R⁻¹ * deriv ϱ.toFun (z.1 / R) * ϱ.toFun (z.2 / R) := by
  rcases z with ⟨x0, y0⟩
  have h1_le_inf : (1 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hsm : ContDiff ℝ 1 (sqrCutoff ϱ R) := (sqrCutoff_contDiff ϱ R).of_le h1_le_inf
  have hcurve : HasDerivAt (fun x : ℝ => (x, y0)) ((1 : ℝ), (0 : ℝ)) x0 :=
    (hasDerivAt_id' x0).prodMk (hasDerivAt_const x0 y0)
  have hfd_χ : HasFDerivAt (sqrCutoff ϱ R) (fderiv ℝ (sqrCutoff ϱ R) (x0, y0)) (x0, y0) :=
    (hsm.differentiable one_ne_zero (x0, y0)).hasFDerivAt
  have hd1 : HasDerivAt (fun x : ℝ => sqrCutoff ϱ R (x, y0)) (partialX (sqrCutoff ϱ R) (x0, y0)) x0 := by
    unfold partialX
    exact hfd_χ.comp_hasDerivAt x0 hcurve
  have hd2 : HasDerivAt (fun x : ℝ => sqrCutoff ϱ R (x, y0))
      (R⁻¹ * deriv ϱ.toFun (x0 / R) * ϱ.toFun (y0 / R)) x0 := by
    have hdiv : HasDerivAt (fun x : ℝ => x / R) R⁻¹ x0 := by
      simpa [div_eq_inv_mul] using (hasDerivAt_id' x0).const_mul R⁻¹
    have hϱ1 : ContDiff ℝ 1 ϱ.toFun := ϱ.smooth.of_le h1_le_inf
    have hc : HasDerivAt (fun x : ℝ => ϱ.toFun (x / R)) (deriv ϱ.toFun (x0 / R) * R⁻¹) x0 :=
      (hϱ1.differentiable one_ne_zero (x0 / R)).hasDerivAt.comp x0 hdiv
    have hmul := hc.mul_const (ϱ.toFun (y0 / R))
    have heq_d : deriv ϱ.toFun (x0 / R) * R⁻¹ * ϱ.toFun (y0 / R) =
        R⁻¹ * deriv ϱ.toFun (x0 / R) * ϱ.toFun (y0 / R) := by ring
    rw [← heq_d]
    exact hmul
  exact hd1.unique hd2

/-- **Exact cutoff-limit weighted `L²` energy identity** for ANY classical `H¹` solution `v` of
`∂_t v + (L_aff + V_bd) · ∇v = g` on `[t₁, t₂] ⊆ [0, t0]`:
`w t₂ ∫ v(t₂)² - w t ∫ v(t)² = ∫ s in t..t₂, ((w' s + 2 χ(s) w s) ∫ v(s)² + w s ∫ (div V_bd s) v(s)² + 2 w s ∫ v(s) g(s))`
AND `t ↦ w t * ∫ (v t z)²` is continuous (in fact Lipschitz!) on `Icc t₁ t₂`! -/
theorem weighted_transport_L2_energy (ϱ : GevreyBump)
    {K : OldConsts} {τ_p : ℝ} {lv : Level} {M F : ℝ → Mat2} {b0 : ℝ → ℝ}
    (hold : OldHyp K τ_p lv M F b0) {t0 t₁ t₂ B_V B_v M_v B_g M_g : ℝ}
    (_ht0_pos : 0 < t0) (ht0_le : t0 ≤ lv.T) (ht1_nn : 0 ≤ t₁) (ht12 : t₁ ≤ t₂) (ht2_le : t₂ ≤ t0)
    (hBV : 0 ≤ B_V) (hBv : 0 ≤ B_v) (_hMv : 0 ≤ M_v) (hBg : 0 ≤ B_g) (_hMg : 0 ≤ M_g)
    {w w' : ℝ → ℝ}
    (hw_d : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt w (w' s) (Icc t₁ t₂) s)
    (hw'_c : ContinuousOn w' (Icc t₁ t₂))
    {V_bd : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV_sm : ∀ s ∈ Icc t₁ t₂, ContDiff ℝ 1 (V_bd s))
    (hV_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V_bd a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hV_bd0 : ∀ s ∈ Icc t₁ t₂, ∀ z, ‖V_bd s z‖ ≤ B_V)
    (hV_bd1 : ∀ s ∈ Icc t₁ t₂, ∀ z, ‖fderiv ℝ (V_bd s) z‖ ≤ B_V)
    {v g : ℝ → ℝ × ℝ → ℝ}
    (hv_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => v a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hv_c1 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (v a.1) a.2) (Icc t₁ t₂ ×ˢ univ))
    (hv_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |v s z| ≤ B_v ∧ ‖fderiv ℝ (v s) z‖ ≤ B_v)
    (hv_H1 : ∀ s ∈ Icc t₁ t₂, HkPlaneLe 1 (v s) M_v)
    (hg_c0 : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => g a.1 a.2) (Icc t₁ t₂ ×ˢ univ))
    (hg_bd : ∀ s ∈ Icc t₁ t₂, ∀ z, |g s z| ≤ B_g)
    (hg_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => (g s z) ^ 2) volume ∧ ∫ z, (g s z) ^ 2 ≤ M_g ^ 2)
    (hpde : ∀ s ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
      HasDerivWithinAt (fun σ => v σ z)
        (-(fderiv ℝ (v s) z (affFieldCLM M F s z + V_bd s z)) + g s z) (Icc t₁ t₂) s) :
    let E : ℝ → ℝ := fun s => w s * ∫ z : ℝ × ℝ, (v s z) ^ 2
    let R_int : ℝ → ℝ := fun s =>
      (w' s + 2 * Frame.chi M F s * w s) * (∫ z, (v s z) ^ 2) +
      w s * (∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2) +
      2 * w s * (∫ z, v s z * g s z)
    ContinuousOn E (Icc t₁ t₂) ∧
    (∀ t ∈ Icc t₁ t₂, IntervalIntegrable R_int volume t t₂ ∧ E t₂ - E t = ∫ s in t..t₂, R_int s) := by
  intro E R_int
  have hsub12 : Icc t₁ t₂ ⊆ Icc 0 t0 := Icc_subset_Icc ht1_nn ht2_le
  have hsubT : Icc t₁ t₂ ⊆ Icc 0 lv.T := hsub12.trans (Icc_subset_Icc_right ht0_le)
  have hchi_c : ContinuousOn (Frame.chi M F) (Icc t₁ t₂) := (continuousOn_frame_chi hold).mono hsubT
  have hbS_c : ContinuousOn (Frame.bStar M F) (Icc t₁ t₂) := (continuousOn_frame_bStar hold).mono hsubT
  have hw_c : ContinuousOn w (Icc t₁ t₂) := fun s hs => (hw_d s hs).continuousWithinAt
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_c
  obtain ⟨M_w', hM_w'⟩ := isCompact_Icc.exists_bound_of_continuousOn hw'_c
  obtain ⟨M_chi, hM_chi⟩ := isCompact_Icc.exists_bound_of_continuousOn hchi_c
  obtain ⟨M_bS, hM_bS⟩ := isCompact_Icc.exists_bound_of_continuousOn hbS_c
  obtain ⟨M_ϱ1, hMϱ1_nn, hMϱ1_raw⟩ := SQG.FinishAux.gevreyBump_deriv_bound ϱ 1
  have hMϱ1 : ∀ x : ℝ, |deriv ϱ.toFun x| ≤ M_ϱ1 := fun x => by
    simpa [iteratedDeriv_one, Real.norm_eq_abs] using hMϱ1_raw x
  -- Basic `L²` integrability of `v s`, `fderiv (v s)`, `v s * g s`, and `div V_bd * v²`!
  have hv_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => (v s z) ^ 2) volume ∧ ∫ z, (v s z) ^ 2 ≤ M_v ^ 2 := fun s hs => by
    have h0 := (hv_H1 s hs).2 0 (Nat.zero_le _)
    simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs] using h0
  have hv'_L2 : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => ‖fderiv ℝ (v s) z‖ ^ 2) volume := fun s hs => by
    have h1 := (hv_H1 s hs).2 1 le_rfl
    simpa [norm_iteratedFDeriv_one] using h1.1
  have hvg_int : ∀ s ∈ Icc t₁ t₂, Integrable (fun z => v s z * g s z) volume := fun s hs =>
    (((hv_L2 s hs).1.add (hg_L2 s hs).1).const_mul (1 / 2)).mono'
      ((hv_H1 s hs).1.continuous.mul (continuousOn_univ.mp
        (hg_c0.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, mem_univ _⟩)))).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|v s z| - |g s z|), sq_abs (v s z), sq_abs (g s z)])
  -- For each `n : ℕ`, let `R_n = (n : ℝ) + 1`, `χ_n = sqrCutoff ϱ R_n`, and `E_n(s) = w s * ∫ (χ_n z)² (v s z)²`!
  let χ : ℕ → ℝ × ℝ → ℝ := fun n => sqrCutoff ϱ ((n : ℝ) + 1)
  have hχ_01 : ∀ (n : ℕ) (z : ℝ × ℝ), 0 ≤ χ n z ∧ χ n z ≤ 1 := fun n z => by
    have r1 := ϱ.range (z.1 / ((n : ℝ) + 1)); have r2 := ϱ.range (z.2 / ((n : ℝ) + 1))
    dsimp [χ, sqrCutoff]; exact ⟨mul_nonneg r1.1 r2.1, by nlinarith⟩
  have hχ_supp : ∀ (n : ℕ) (z : ℝ × ℝ), (n : ℝ) + 1 ≤ |z.1| ∨ (n : ℝ) + 1 ≤ |z.2| → χ n z = 0 := fun n z hz => by
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [χ, sqrCutoff]
    rcases hz with h1 | h2
    · rw [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ (t := z.1 / ((n : ℝ) + 1))
        (by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact h1)]; ring
    · rw [SQG.FinishAux.gevreyBump_eq_zero_of_abs_ge_one ϱ (t := z.2 / ((n : ℝ) + 1))
        (by rw [abs_div, abs_of_pos hR, one_le_div hR]; exact h2)]; ring
  -- Key uniform bound on cutoff shear boundary error:
  have hχ_px : ∀ (n : ℕ) (z : ℝ × ℝ), partialX (χ n) z =
      ((n : ℝ) + 1)⁻¹ * deriv ϱ.toFun (z.1 / ((n : ℝ) + 1)) * ϱ.toFun (z.2 / ((n : ℝ) + 1)) :=
    fun n z => partialX_sqrCutoff ϱ ((n : ℝ) + 1) z
  have hbdry_bd : ∀ n (s : ℝ), s ∈ Icc t₁ t₂ → ∀ z : ℝ × ℝ,
      |χ n z * partialX (χ n) z * (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2)| ≤
        (2 * max M_chi 0 + max M_bS 0) * M_ϱ1 := by
    intro n s hs z
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    by_cases hout : (n : ℝ) + 1 ≤ |z.1| ∨ (n : ℝ) + 1 ≤ |z.2|
    · rw [hχ_supp n z hout, zero_mul, zero_mul, abs_zero]
      have : 0 ≤ 2 * max M_chi 0 + max M_bS 0 := by positivity
      exact mul_nonneg this hMϱ1_nn
    · push Not at hout
      have hχ1 : |χ n z| ≤ 1 := by rw [abs_of_nonneg (hχ_01 n z).1]; exact (hχ_01 n z).2
      have hpx : |partialX (χ n) z| ≤ ((n : ℝ) + 1)⁻¹ * M_ϱ1 := by
        rw [hχ_px n z, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hR), abs_of_nonneg (ϱ.range _).1]
        have h1 : |deriv ϱ.toFun (z.1 / ((n : ℝ) + 1))| * ϱ.toFun (z.2 / ((n : ℝ) + 1)) ≤ M_ϱ1 * 1 :=
          mul_le_mul (hMϱ1 _) (ϱ.range _).2 (ϱ.range _).1 hMϱ1_nn
        rw [mul_one] at h1
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR.le)
      have haff : |2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2| ≤
          (2 * max M_chi 0 + max M_bS 0) * ((n : ℝ) + 1) := by
        have hc : |Frame.chi M F s| ≤ max M_chi 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hM_chi s hs) (le_max_left _ _)
        have hb : |Frame.bStar M F s| ≤ max M_bS 0 :=
          le_trans (by simpa [Real.norm_eq_abs] using hM_bS s hs) (le_max_left _ _)
        calc |2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2|
            ≤ |2 * Frame.chi M F s * z.1| + |Frame.bStar M F s * z.2| := abs_add_le _ _
          _ = 2 * |Frame.chi M F s| * |z.1| + |Frame.bStar M F s| * |z.2| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * max M_chi 0 * ((n : ℝ) + 1) + max M_bS 0 * ((n : ℝ) + 1) :=
              add_le_add (mul_le_mul (by linarith) hout.1.le (abs_nonneg _) (by positivity))
                (mul_le_mul hb hout.2.le (abs_nonneg _) (by positivity))
          _ = (2 * max M_chi 0 + max M_bS 0) * ((n : ℝ) + 1) := by ring
      rw [abs_mul, abs_mul]
      calc |χ n z| * |partialX (χ n) z| * |2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2|
          ≤ 1 * (((n : ℝ) + 1)⁻¹ * M_ϱ1) * ((2 * max M_chi 0 + max M_bS 0) * ((n : ℝ) + 1)) :=
            mul_le_mul (mul_le_mul hχ1 hpx (abs_nonneg _) zero_le_one) haff (abs_nonneg _) (by positivity)
        _ = (2 * max M_chi 0 + max M_bS 0) * M_ϱ1 := by field_simp [hR.ne']
  -- Cutoff energy `En n s = w s * ∫ (χ n z)² (v s z)²` and its exact FTC identity on `[t, t₂]`!
  let En : ℕ → ℝ → ℝ := fun n s => w s * ∫ z : ℝ × ℝ, (χ n z) ^ 2 * (v s z) ^ 2
  let Rn : ℕ → ℝ → ℝ := fun n s =>
    w' s * (∫ z, (χ n z) ^ 2 * (v s z) ^ 2) +
    2 * w s * (Frame.chi M F s * ∫ z, (χ n z) ^ 2 * (v s z) ^ 2) +
    2 * w s * (∫ z, χ n z * partialX (χ n) z * (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * (v s z) ^ 2) -
    2 * w s * (∫ z, (χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))) +
    2 * w s * (∫ z, (χ n z) ^ 2 * (v s z * g s z))
  -- Step A: For each fixed `n`, `Rn n` is continuous on `Icc t₁ t₂` AND `En n t₂ - En n t = ∫ s in t..t₂, Rn n s`!
  have hEn_ftc : ∀ n : ℕ, ContinuousOn (Rn n) (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, En n t₂ - En n t = ∫ s in t..t₂, Rn n s := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    let S : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
    have hS_comp : IsCompact S := isCompact_Icc.prod isCompact_Icc
    have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
    have hχ_out : ∀ z, z ∉ S → χ n z = 0 := fun z hz => by
      apply hχ_supp n z
      simp only [S, mem_prod, mem_Icc, not_and_or, not_le] at hz
      rcases hz with (h | h) | (h | h)
      · left; rw [abs_of_neg (by linarith)]; linarith
      · left; rw [abs_of_pos (by linarith)]; linarith
      · right; rw [abs_of_neg (by linarith)]; linarith
      · right; rw [abs_of_pos (by linarith)]; linarith
    -- Uniform bound on `∂_s ((χ n z)² (v s z)²)` on `Icc t₁ t₂ × S`!
    let B_d : ℝ := 2 * B_v * (B_v * ((2 * max M_chi 0 + max M_bS 0) * R + B_V) + B_g)
    have hBd_nn : 0 ≤ B_d := by dsimp [B_d]; positivity
    have hIn_deriv : ∀ s ∈ Icc t₁ t₂,
        HasDerivWithinAt (fun σ => ∫ z : ℝ × ℝ, (χ n z) ^ 2 * (v σ z) ^ 2)
          (∫ z : ℝ × ℝ, (χ n z) ^ 2 * (2 * v s z * (-(fderiv ℝ (v s) z (affFieldCLM M F s z + V_bd s z)) + g s z)))
          (Icc t₁ t₂) s := by
      intro s hs
      let F_i : ℝ → ℝ × ℝ → ℝ := fun σ z => (χ n z) ^ 2 * (v σ z) ^ 2
      let F'_i : ℝ → ℝ × ℝ → ℝ := fun σ z =>
        (χ n z) ^ 2 * (2 * v σ z * (-(fderiv ℝ (v σ) z (affFieldCLM M F σ z + V_bd σ z)) + g σ z))
      have hbd_int : Integrable (S.indicator fun _ : ℝ × ℝ => B_d) volume :=
        (integrableOn_const (hs := hS_comp.measure_lt_top.ne)).integrable_indicator hS_meas
      have h0_int : Integrable (F_i s) volume :=
        ((hv_L2 s hs).1).mono'
          ((((sqrCutoff_contDiff ϱ R).continuous.pow 2).mul ((hv_H1 s hs).1.continuous.pow 2))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            have h1 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg (v s z)))
      have hderiv_pt : ∀ σ ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ,
          HasDerivWithinAt (fun τ => F_i τ z) (F'_i σ z) (Icc t₁ t₂) σ := fun σ hσ z => by
        have h1 := ((hpde σ hσ z).pow 2).const_mul ((χ n z) ^ 2)
        convert h1 using 1; dsimp [F'_i]; ring
      have hF'_bd : ∀ σ ∈ Icc t₁ t₂, ∀ z : ℝ × ℝ, ‖F'_i σ z‖ ≤ S.indicator (fun _ => B_d) z := by
        intro σ hσ z
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
          have hnorm_z : |z.1| ≤ R ∧ |z.2| ≤ R := by
            simp only [S, mem_prod, mem_Icc] at hz
            exact ⟨abs_le.mpr hz.1, abs_le.mpr hz.2⟩
          have haff_bd : ‖affFieldCLM M F σ z‖ ≤ (2 * max M_chi 0 + max M_bS 0) * R := by
            rw [affFieldCLM_apply, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
            have hc : |Frame.chi M F σ| ≤ max M_chi 0 :=
              le_trans (by simpa [Real.norm_eq_abs] using hM_chi σ hσ) (le_max_left _ _)
            have hb : |Frame.bStar M F σ| ≤ max M_bS 0 :=
              le_trans (by simpa [Real.norm_eq_abs] using hM_bS σ hσ) (le_max_left _ _)
            calc |2 * Frame.chi M F σ * z.1 + Frame.bStar M F σ * z.2|
                ≤ 2 * |Frame.chi M F σ| * |z.1| + |Frame.bStar M F σ| * |z.2| :=
                  (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos])
              _ ≤ 2 * max M_chi 0 * R + max M_bS 0 * R :=
                  add_le_add (mul_le_mul (by linarith) hnorm_z.1 (abs_nonneg _) (by positivity))
                    (mul_le_mul hb hnorm_z.2 (abs_nonneg _) (by positivity))
              _ = (2 * max M_chi 0 + max M_bS 0) * R := by ring
          have hvel_bd : ‖affFieldCLM M F σ z + V_bd σ z‖ ≤ (2 * max M_chi 0 + max M_bS 0) * R + B_V :=
            (norm_add_le _ _).trans (add_le_add haff_bd (hV_bd0 σ hσ z))
          have hfd_bd : |-(fderiv ℝ (v σ) z (affFieldCLM M F σ z + V_bd σ z)) + g σ z| ≤
              B_v * ((2 * max M_chi 0 + max M_bS 0) * R + B_V) + B_g := by
            refine (abs_add_le _ _).trans (add_le_add ?_ (hg_bd σ hσ z))
            rw [abs_neg, ← Real.norm_eq_abs]
            exact ((fderiv ℝ (v σ) z).le_opNorm _).trans
              (mul_le_mul (hv_bd σ hσ z).2 hvel_bd (norm_nonneg _) hBv)
          have h2v : |2 * v σ z * (-(fderiv ℝ (v σ) z (affFieldCLM M F σ z + V_bd σ z)) + g σ z)| ≤ B_d := by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hv_bd σ hσ z).1 (by norm_num)) hfd_bd
              (abs_nonneg _) (by positivity)
          calc (χ n z) ^ 2 * |2 * v σ z * (-(fderiv ℝ (v σ) z (affFieldCLM M F σ z + V_bd σ z)) + g σ z)|
              ≤ 1 * B_d := mul_le_mul hχ2 h2v (abs_nonneg _) zero_le_one
            _ = B_d := one_mul _
        · rw [indicator_of_notMem hz]; simp [F'_i, hχ_out z hz]
      -- Prove `HasDerivWithinAt` directly via `hasDerivWithinAt_iff_tendsto_slope` + DCT!
      rw [hasDerivWithinAt_iff_tendsto_slope]
      refine (tendsto_integral_filter_of_dominated_convergence
        (F := fun σ z => (σ - s)⁻¹ * (F_i σ z - F_i s z))
        (f := F'_i s) (bound := S.indicator fun _ => B_d) ?_ ?_ hbd_int ?_).congr' ?_
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ => ?_
        have hc : Continuous (fun z => (σ - s)⁻¹ * (F_i σ z - F_i s z)) :=
          continuous_const.mul ((((sqrCutoff_contDiff ϱ R).continuous.pow 2).mul ((hv_H1 σ hσ.1).1.continuous.pow 2)).sub
            (((sqrCutoff_contDiff ϱ R).continuous.pow 2).mul ((hv_H1 s hs).1.continuous.pow 2)))
        exact hc.aestronglyMeasurable
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ => Eventually.of_forall fun z => ?_
        have hσ_ne : σ - s ≠ 0 := sub_ne_zero.mpr (Set.mem_sdiff_singleton.mp hσ).2
        have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun τ => F_i τ z)
          (f' := fun τ => F'_i τ z) (C := S.indicator (fun _ => B_d) z)
          (fun τ hτ => hderiv_pt τ hτ z) (fun τ hτ => hF'_bd τ hτ z) (convex_Icc t₁ t₂) hs hσ.1
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hlip
        rw [Real.norm_eq_abs, abs_mul, abs_inv]
        have hpos_abs : 0 < |σ - s| := abs_pos.mpr hσ_ne
        calc |σ - s|⁻¹ * |F_i σ z - F_i s z|
            ≤ |σ - s|⁻¹ * (S.indicator (fun _ => B_d) z * |σ - s|) :=
              mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hpos_abs.le)
          _ = S.indicator (fun _ => B_d) z := by field_simp [hpos_abs.ne']
      · refine Eventually.of_forall fun z => ?_
        have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv_pt s hs z)
        exact hd.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun σ _ => by simp [slope_def_field, div_eq_inv_mul])
      · refine Filter.eventually_of_mem self_mem_nhdsWithin fun σ hσ => ?_
        have hσ_int : Integrable (F_i σ) volume :=
          ((hv_L2 σ hσ.1).1).mono'
            ((((sqrCutoff_contDiff ϱ R).continuous.pow 2).mul ((hv_H1 σ hσ.1).1.continuous.pow 2))).aestronglyMeasurable
            (Eventually.of_forall fun z => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
              have h1 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
              simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg (v σ z)))
        rw [slope_def_field, div_eq_inv_mul, ← integral_sub hσ_int h0_int, ← integral_const_mul]
    -- Identify the derivative of `En n` with `Rn n` via `affine_shear_cutoff_ibp`!
    have hEn_deriv : ∀ s ∈ Icc t₁ t₂, HasDerivWithinAt (En n) (Rn n s) (Icc t₁ t₂) s := by
      intro s hs
      have hprod := (hw_d s hs).mul (hIn_deriv s hs)
      convert hprod using 1
      -- Expand the integrand of `hIn_deriv` into affine shear + `V_bd` + `g`!
      have hsplit_int : ∫ z : ℝ × ℝ, (χ n z) ^ 2 * (2 * v s z *
            (-(fderiv ℝ (v s) z (affFieldCLM M F s z + V_bd s z)) + g s z)) =
          (-2 * ∫ z, (χ n z) ^ 2 * v s z * ((2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * partialX (v s) z)) -
          (2 * ∫ z, (χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))) +
          (2 * ∫ z, (χ n z) ^ 2 * (v s z * g s z)) := by
        have hsupp_χ2 : HasCompactSupport (fun z => (χ n z) ^ 2) :=
          HasCompactSupport.of_support_subset_isCompact hS_comp fun z hz => by
            by_contra hnot; exact hz (by simp [hχ_out z hnot])
        have h_c1 : Continuous (fun z => (χ n z) ^ 2 * v s z * ((2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * partialX (v s) z)) :=
          ((((sqrCutoff_contDiff ϱ R).continuous.pow 2).mul (hv_H1 s hs).1.continuous).mul
            (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).mul
              (contDiff_partialX (hv_H1 s hs).1).continuous))
        have h_i1 : Integrable (fun z => (χ n z) ^ 2 * v s z * ((2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * partialX (v s) z)) volume :=
          h_c1.integrable_of_hasCompactSupport (hsupp_χ2.mul_right.mul_right)
        have hV_s_c : Continuous (V_bd s) := (hV_sm s hs).continuous
        have hfd_s_c : Continuous (fderiv ℝ (v s)) := ((hv_H1 s hs).1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
        have h_i2 : Integrable (fun z => (χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))) volume :=
          (((sqrCutoff_contDiff ϱ R).continuous.pow 2).mul
            ((hv_H1 s hs).1.continuous.mul (hfd_s_c.clm_apply hV_s_c))).integrable_of_hasCompactSupport
            hsupp_χ2.mul_right
        have hg_s_c : Continuous (g s) := continuousOn_univ.mp
          (hg_c0.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, mem_univ _⟩))
        have h_i3 : Integrable (fun z => (χ n z) ^ 2 * (v s z * g s z)) volume :=
          (((sqrCutoff_contDiff ϱ R).continuous.pow 2).mul ((hv_H1 s hs).1.continuous.mul hg_s_c)).integrable_of_hasCompactSupport
            hsupp_χ2.mul_right
        have hpt : (fun z : ℝ × ℝ => (χ n z) ^ 2 * (2 * v s z *
              (-(fderiv ℝ (v s) z (affFieldCLM M F s z + V_bd s z)) + g s z))) =
            fun z => ((-2) * ((χ n z) ^ 2 * v s z * ((2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * partialX (v s) z)) -
              2 * ((χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z)))) +
              2 * ((χ n z) ^ 2 * (v s z * g s z)) := funext fun z => by
          rw [map_add]
          have haff_ev : fderiv ℝ (v s) z (affFieldCLM M F s z) =
              (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * partialX (v s) z := by
            have hv_eq : affFieldCLM M F s z = (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) • ((1 : ℝ), (0 : ℝ)) := by
              ext <;> simp [affFieldCLM_apply]
            rw [hv_eq, map_smul, smul_eq_mul]; rfl
          rw [haff_ev]; ring
        have h12 : Integrable (fun z =>
            -2 * ((χ n z) ^ 2 * v s z * ((2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * partialX (v s) z)) -
            2 * ((χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z)))) volume :=
          (h_i1.const_mul (-2)).sub (h_i2.const_mul 2)
        rw [hpt, integral_add h12 (h_i3.const_mul 2),
          integral_sub (h_i1.const_mul (-2)) (h_i2.const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hsplit_int, affine_shear_cutoff_ibp ϱ (Frame.chi M F s) (Frame.bStar M F s) R hR (hv_H1 s hs).1]
      dsimp only [Rn]; ring
    -- Continuity of `Rn n` on `Icc t₁ t₂` by DCT on compact `S`!
    have hRn_c : ContinuousOn (Rn n) (Icc t₁ t₂) := by
      have hI_cont : ∀ (F : ℝ → ℝ × ℝ → ℝ) (B : ℝ),
          ContinuousOn (fun a : ℝ × (ℝ × ℝ) => F a.1 a.2) (Icc t₁ t₂ ×ˢ univ) →
          (∀ s ∈ Icc t₁ t₂, ∀ z, ‖F s z‖ ≤ S.indicator (fun _ => B) z) →
          ContinuousOn (fun s => ∫ z, F s z) (Icc t₁ t₂) := by
        intro F B hFc hFbd
        refine continuousOn_of_dominated (bound := S.indicator fun _ => B) ?_ ?_
          ((integrableOn_const (hs := hS_comp.measure_lt_top.ne)).integrable_indicator hS_meas) ?_
        · intro s hs
          exact (continuousOn_univ.mp (hFc.comp (continuousOn_const.prodMk continuousOn_id)
            (fun _ _ => ⟨hs, mem_univ _⟩))).aestronglyMeasurable
        · intro s hs; exact Eventually.of_forall (hFbd s hs)
        · refine Eventually.of_forall fun z =>
            hFc.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, mem_univ _⟩)
      have hχc : Continuous (χ n) := (sqrCutoff_contDiff ϱ R).continuous
      have hχc_on : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => χ n a.2) (Icc t₁ t₂ ×ˢ univ) :=
        hχc.comp_continuousOn continuousOn_snd
      have h1 : ContinuousOn (fun s => ∫ z, (χ n z) ^ 2 * (v s z) ^ 2) (Icc t₁ t₂) :=
        hI_cont _ (B_v ^ 2) ((hχc_on.pow 2).mul (hv_c0.pow 2)) fun s hs z => by
          by_cases hz : z ∈ S
          · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
            have hv2 : (v s z) ^ 2 ≤ B_v ^ 2 := by rw [← sq_abs (v s z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd s hs z).1 2
            exact (mul_le_mul hχ2 hv2 (sq_nonneg _) zero_le_one).trans (by rw [one_mul])
          · rw [indicator_of_notMem hz]; simp [hχ_out z hz]
      have h2 : ContinuousOn (fun s => ∫ z, χ n z * partialX (χ n) z *
            (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * (v s z) ^ 2) (Icc t₁ t₂) := by
        have hpx_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => partialX (χ n) a.2) (Icc t₁ t₂ ×ˢ univ) :=
          (contDiff_partialX (n := 0) ((sqrCutoff_contDiff ϱ R).of_le (WithTop.coe_le_coe.mpr le_top : ((0 + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).continuous.comp_continuousOn continuousOn_snd
        have haff_c : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => 2 * Frame.chi M F a.1 * a.2.1 + Frame.bStar M F a.1 * a.2.2)
            (Icc t₁ t₂ ×ˢ univ) :=
          ((continuousOn_const.mul (hchi_c.comp continuousOn_fst (fun (a : ℝ × (ℝ × ℝ)) (h : a ∈ Icc t₁ t₂ ×ˢ univ) => h.1))).mul
            (continuous_fst.comp_continuousOn continuousOn_snd)).add
            ((hbS_c.comp continuousOn_fst (fun (a : ℝ × (ℝ × ℝ)) (h : a ∈ Icc t₁ t₂ ×ˢ univ) => h.1)).mul (continuous_snd.comp_continuousOn continuousOn_snd))
        refine hI_cont _ ((2 * max M_chi 0 + max M_bS 0) * M_ϱ1 * B_v ^ 2)
          (((hχc_on.mul hpx_c).mul haff_c).mul (hv_c0.pow 2)) fun s hs z => ?_
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v s z))]
          have hv2 : (v s z) ^ 2 ≤ B_v ^ 2 := by rw [← sq_abs (v s z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hv_bd s hs z).1 2
          exact mul_le_mul (hbdry_bd n s hs z) hv2 (sq_nonneg _) (by positivity)
        · rw [indicator_of_notMem hz]; simp [hχ_out z hz]
      have h3 : ContinuousOn (fun s => ∫ z, (χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))) (Icc t₁ t₂) :=
        hI_cont _ (B_v * (B_v * B_V)) ((hχc_on.pow 2).mul (hv_c0.mul (hv_c1.clm_apply hV_c0))) fun s hs z => by
          by_cases hz : z ∈ S
          · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
            have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
            have hfd_le : |fderiv ℝ (v s) z (V_bd s z)| ≤ B_v * B_V := by
              rw [← Real.norm_eq_abs]
              exact ((fderiv ℝ (v s) z).le_opNorm _).trans (mul_le_mul (hv_bd s hs z).2 (hV_bd0 s hs z) (norm_nonneg _) hBv)
            exact (mul_le_mul hχ2 (mul_le_mul (hv_bd s hs z).1 hfd_le (abs_nonneg _) hBv) (by positivity) zero_le_one).trans
              (by rw [one_mul])
          · rw [indicator_of_notMem hz]; simp [hχ_out z hz]
      have h4 : ContinuousOn (fun s => ∫ z, (χ n z) ^ 2 * (v s z * g s z)) (Icc t₁ t₂) :=
        hI_cont _ (B_v * B_g) ((hχc_on.pow 2).mul (hv_c0.mul hg_c0)) fun s hs z => by
          by_cases hz : z ∈ S
          · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
            have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
            exact (mul_le_mul hχ2 (mul_le_mul (hv_bd s hs z).1 (hg_bd s hs z) (abs_nonneg _) hBv) (by positivity) zero_le_one).trans
              (by rw [one_mul])
          · rw [indicator_of_notMem hz]; simp [hχ_out z hz]
      exact ((((hw'_c.mul h1).add ((continuousOn_const.mul hw_c).mul (hchi_c.mul h1))).add
        ((continuousOn_const.mul hw_c).mul h2)).sub ((continuousOn_const.mul hw_c).mul h3)).add
        ((continuousOn_const.mul hw_c).mul h4)
    refine ⟨hRn_c, fun t ht => ?_⟩
    have hEn_c : ContinuousOn (En n) (Icc t₁ t₂) := fun s hs => (hEn_deriv s hs).continuousWithinAt
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
      (hEn_c.mono (Icc_subset_Icc_left ht.1))
      (fun s hs => (hEn_deriv s ⟨ht.1.trans hs.1.le, hs.2.le⟩).hasDerivAt
        (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2))
      ((hRn_c.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2)).symm
  -- Step B: Pointwise limit `En n s → E s` and `Rn n s → R_int s` as `n → ∞` + uniform bound on `|Rn n s|`!
  have hχ_tend : ∀ z : ℝ × ℝ, Tendsto (fun n : ℕ => χ n z) atTop (𝓝 1) := fun z => by
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨⌈2 * (|z.1| + |z.2|)⌉₊, fun n hn => ?_⟩)
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hge : 2 * (|z.1| + |z.2|) ≤ (n : ℝ) + 1 := by
      have h1 : 2 * (|z.1| + |z.2|) ≤ (⌈2 * (|z.1| + |z.2|)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈2 * (|z.1| + |z.2|)⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hc1 : |z.1 / ((n : ℝ) + 1)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]; linarith [abs_nonneg z.2]
    have hc2 : |z.2 / ((n : ℝ) + 1)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hR, div_le_iff₀ hR]; linarith [abs_nonneg z.1]
    simp [χ, sqrCutoff, ϱ.one _ hc1, ϱ.one _ hc2]
  have hχ_px_tend : ∀ z : ℝ × ℝ, Tendsto (fun n : ℕ => partialX (χ n) z) atTop (𝓝 0) := fun z => by
    refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨⌈2 * (|z.1| + |z.2|)⌉₊ + 1, fun n hn => ?_⟩)
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hge : 2 * (|z.1| + |z.2|) < (n : ℝ) + 1 := by
      have h1 : 2 * (|z.1| + |z.2|) ≤ (⌈2 * (|z.1| + |z.2|)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈2 * (|z.1| + |z.2|)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hc1 : |z.1 / ((n : ℝ) + 1)| < 1 / 2 := by
      rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR]; linarith [abs_nonneg z.2]
    have hopen : IsOpen {x : ℝ | |x| < 1 / 2} := isOpen_lt continuous_abs continuous_const
    have hev : ϱ.toFun =ᶠ[𝓝 (z.1 / ((n : ℝ) + 1))] fun _ => 1 := by
      filter_upwards [hopen.mem_nhds hc1] with x hx; exact ϱ.one x hx.le
    dsimp only; rw [hχ_px n z, hev.deriv_eq]; simp
  have hEn_tend : ∀ s ∈ Icc t₁ t₂, Tendsto (fun n => En n s) atTop (𝓝 (E s)) := by
    intro s hs
    have h1 : Tendsto (fun n => ∫ z, (χ n z) ^ 2 * (v s z) ^ 2) atTop (𝓝 (∫ z, (v s z) ^ 2)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => (v s z) ^ 2) ?_ (hv_L2 s hs).1 ?_ ?_
      · intro n
        exact (((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).continuous.pow 2).mul ((hv_H1 s hs).1.continuous.pow 2)).aestronglyMeasurable
      · intro n; refine Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ2 (sq_nonneg (v s z))
      · refine Eventually.of_forall fun z => ?_
        simpa using ((hχ_tend z).pow 2).mul tendsto_const_nhds
    exact tendsto_const_nhds.mul h1
  have hRn_tend : ∀ s ∈ Icc t₁ t₂, Tendsto (fun n => Rn n s) atTop (𝓝 (R_int s)) := by
    intro s hs
    -- Limit of each of the 5 terms in `Rn n s`!
    have hL1 : Tendsto (fun n => ∫ z, (χ n z) ^ 2 * (v s z) ^ 2) atTop (𝓝 (∫ z, (v s z) ^ 2)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => (v s z) ^ 2) ?_ (hv_L2 s hs).1 ?_ ?_
      · intro n; exact (((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).continuous.pow 2).mul ((hv_H1 s hs).1.continuous.pow 2)).aestronglyMeasurable
      · intro n; refine Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ2 (sq_nonneg (v s z))
      · exact Eventually.of_forall fun z => by simpa using ((hχ_tend z).pow 2).mul tendsto_const_nhds
    have hL2 : Tendsto (fun n => ∫ z, χ n z * partialX (χ n) z *
        (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * (v s z) ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _z : ℝ × ℝ, (0 : ℝ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun z => ((2 * max M_chi 0 + max M_bS 0) * M_ϱ1) * (v s z) ^ 2)
        ?_ ((hv_L2 s hs).1.const_mul _) ?_ ?_
      · intro n
        exact ((((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).continuous.mul
          (contDiff_partialX (n := 0) ((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).of_le (WithTop.coe_le_coe.mpr le_top : ((0 + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).continuous).mul
          ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).mul
          ((hv_H1 s hs).1.continuous.pow 2)).aestronglyMeasurable
      · intro n; refine Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v s z))]
        exact mul_le_mul_of_nonneg_right (hbdry_bd n s hs z) (sq_nonneg _)
      · refine Eventually.of_forall fun z => ?_
        simpa using ((((hχ_tend z).mul (hχ_px_tend z)).mul tendsto_const_nhds).mul tendsto_const_nhds)
    obtain ⟨hV_int, hV_ibp⟩ := transport_vec_L2_ibp hBV (hV_sm s hs) (hV_bd0 s hs) (hV_bd1 s hs)
      (hv_H1 s hs).1 (hv_L2 s hs).1 (hv'_L2 s hs)
    have hL3 : Tendsto (fun n => ∫ z, (χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))) atTop
        (𝓝 (-(1 / 2 : ℝ) * ∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2)) := by
      rw [← hV_ibp]
      refine tendsto_integral_of_dominated_convergence (fun z => |v s z * fderiv ℝ (v s) z (V_bd s z)|)
        ?_ hV_int.norm ?_ ?_
      · intro n
        have hfd_s_c : Continuous (fderiv ℝ (v s)) := ((hv_H1 s hs).1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
        exact (((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).continuous.pow 2).mul
          ((hv_H1 s hs).1.continuous.mul (hfd_s_c.clm_apply (hV_sm s hs).continuous))).aestronglyMeasurable
      · intro n; refine Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ2 (abs_nonneg _)
      · exact Eventually.of_forall fun z => by simpa using ((hχ_tend z).pow 2).mul tendsto_const_nhds
    have hL4 : Tendsto (fun n => ∫ z, (χ n z) ^ 2 * (v s z * g s z)) atTop (𝓝 (∫ z, v s z * g s z)) := by
      refine tendsto_integral_of_dominated_convergence (fun z => |v s z * g s z|) ?_ (hvg_int s hs).norm ?_ ?_
      · intro n
        have hg_s_c : Continuous (g s) := continuousOn_univ.mp
          (hg_c0.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, mem_univ _⟩))
        exact (((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).continuous.pow 2).mul ((hv_H1 s hs).1.continuous.mul hg_s_c)).aestronglyMeasurable
      · intro n; refine Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ2 (abs_nonneg _)
      · exact Eventually.of_forall fun z => by simpa using ((hχ_tend z).pow 2).mul tendsto_const_nhds
    have hcomb := (((((tendsto_const_nhds (x := w' s)).mul hL1).add
      ((tendsto_const_nhds (x := 2 * w s)).mul ((tendsto_const_nhds (x := Frame.chi M F s)).mul hL1))).add
      ((tendsto_const_nhds (x := 2 * w s)).mul hL2)).sub
      ((tendsto_const_nhds (x := 2 * w s)).mul hL3)).add
      ((tendsto_const_nhds (x := 2 * w s)).mul hL4)
    have heq_lim : R_int s =
        w' s * (∫ z, (v s z) ^ 2) + 2 * w s * (Frame.chi M F s * ∫ z, (v s z) ^ 2) + 2 * w s * 0 -
        2 * w s * (-(1 / 2 : ℝ) * ∫ z, (partialX (fun q => (V_bd s q).1) z + partialY (fun q => (V_bd s q).2) z) * (v s z) ^ 2) +
        2 * w s * (∫ z, v s z * g s z) := by dsimp only [R_int]; ring
    rw [heq_lim]; exact hcomb
  -- Step C: Uniform bound on `|Rn n s|` for `s ∈ Icc t₁ t₂` so DCT applies on `∫ s in t..t₂`!
  let M_R : ℝ := max M_w' 0 * M_v ^ 2 +
    2 * max M_w 0 * (max M_chi 0 * M_v ^ 2 + ((2 * max M_chi 0 + max M_bS 0) * M_ϱ1) * M_v ^ 2 +
      B_V * M_v ^ 2 + (M_v ^ 2 + M_g ^ 2) / 2)
  have hRn_bd : ∀ n : ℕ, ∀ s ∈ Icc t₁ t₂, ‖Rn n s‖ ≤ M_R := by
    intro n s hs
    have hw_le : |w s| ≤ max M_w 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_w s hs) (le_max_left _ _)
    have hw'_le : |w' s| ≤ max M_w' 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_w' s hs) (le_max_left _ _)
    have hchi_le : |Frame.chi M F s| ≤ max M_chi 0 :=
      le_trans (by simpa [Real.norm_eq_abs] using hM_chi s hs) (le_max_left _ _)
    have hI1 : |∫ z, (χ n z) ^ 2 * (v s z) ^ 2| ≤ M_v ^ 2 := by
      have hnn : 0 ≤ ∫ z, (χ n z) ^ 2 * (v s z) ^ 2 := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [abs_of_nonneg hnn]
      have hint : Integrable (fun z => (χ n z) ^ 2 * (v s z) ^ 2) volume :=
        (hv_L2 s hs).1.mono' (((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).continuous.pow 2).mul ((hv_H1 s hs).1.continuous.pow 2)).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
            have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ2 (sq_nonneg (v s z)))
      refine (integral_mono hint (hv_L2 s hs).1 fun z => ?_).trans (hv_L2 s hs).2
      have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hχ2 (sq_nonneg (v s z))
    have hI2 : |∫ z, χ n z * partialX (χ n) z * (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * (v s z) ^ 2| ≤
        ((2 * max M_chi 0 + max M_bS 0) * M_ϱ1) * M_v ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_lhs : Integrable (fun z => ‖χ n z * partialX (χ n) z *
          (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * (v s z) ^ 2‖) volume :=
        ((hv_L2 s hs).1.const_mul _).mono'
          (((((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).continuous.mul
            (contDiff_partialX (n := 0) ((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).of_le (WithTop.coe_le_coe.mpr le_top : ((0 + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))).continuous).mul
            ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).mul
            ((hv_H1 s hs).1.continuous.pow 2)).norm).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v s z))]
            exact mul_le_mul_of_nonneg_right (hbdry_bd n s hs z) (sq_nonneg _))
      calc ∫ z, ‖χ n z * partialX (χ n) z * (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * (v s z) ^ 2‖
          ≤ ∫ z, ((2 * max M_chi 0 + max M_bS 0) * M_ϱ1) * (v s z) ^ 2 :=
            integral_mono hint_lhs ((hv_L2 s hs).1.const_mul _) fun z => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (v s z))]
              exact mul_le_mul_of_nonneg_right (hbdry_bd n s hs z) (sq_nonneg _)
        _ = ((2 * max M_chi 0 + max M_bS 0) * M_ϱ1) * ∫ z, (v s z) ^ 2 := integral_const_mul _ _
        _ ≤ ((2 * max M_chi 0 + max M_bS 0) * M_ϱ1) * M_v ^ 2 :=
            mul_le_mul_of_nonneg_left (hv_L2 s hs).2 (by positivity)
    have hI3 : |∫ z, (χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))| ≤ B_V * M_v ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hfd_s_c : Continuous (fderiv ℝ (v s)) := ((hv_H1 s hs).1.fderiv_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
      have hdom : Integrable (fun z => (B_V / 2) * ((v s z) ^ 2 + ‖fderiv ℝ (v s) z‖ ^ 2)) volume :=
        ((hv_L2 s hs).1.add (hv'_L2 s hs)).const_mul (B_V / 2)
      have hpt : ∀ z, ‖(χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))‖ ≤
          (B_V / 2) * ((v s z) ^ 2 + ‖fderiv ℝ (v s) z‖ ^ 2) := fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
        have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
        have hfd_le : |fderiv ℝ (v s) z (V_bd s z)| ≤ ‖fderiv ℝ (v s) z‖ * B_V := by
          rw [← Real.norm_eq_abs]
          exact ((fderiv ℝ (v s) z).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hV_bd0 s hs z) (norm_nonneg _))
        have h1 : |v s z| * |fderiv ℝ (v s) z (V_bd s z)| ≤ (B_V / 2) * ((v s z) ^ 2 + ‖fderiv ℝ (v s) z‖ ^ 2) := by
          have hmul : |v s z| * |fderiv ℝ (v s) z (V_bd s z)| ≤ B_V * (|v s z| * ‖fderiv ℝ (v s) z‖) := by
            calc |v s z| * |fderiv ℝ (v s) z (V_bd s z)| ≤ |v s z| * (‖fderiv ℝ (v s) z‖ * B_V) :=
                  mul_le_mul_of_nonneg_left hfd_le (abs_nonneg _)
              _ = B_V * (|v s z| * ‖fderiv ℝ (v s) z‖) := by ring
          nlinarith [sq_nonneg (|v s z| - ‖fderiv ℝ (v s) z‖), sq_abs (v s z)]
        exact (mul_le_mul hχ2 h1 (by positivity) zero_le_one).trans (by rw [one_mul])
      have hint_l : Integrable (fun z => ‖(χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))‖) volume :=
        hdom.mono' ((((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).continuous.pow 2).mul
          ((hv_H1 s hs).1.continuous.mul (hfd_s_c.clm_apply (hV_sm s hs).continuous))).norm).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt z)
      have hv'2 : ∫ z, ‖fderiv ℝ (v s) z‖ ^ 2 ≤ M_v ^ 2 := by
        simpa [norm_iteratedFDeriv_one] using ((hv_H1 s hs).2 1 le_rfl).2
      calc ∫ z, ‖(χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))‖
          ≤ ∫ z, (B_V / 2) * ((v s z) ^ 2 + ‖fderiv ℝ (v s) z‖ ^ 2) := integral_mono hint_l hdom hpt
        _ = (B_V / 2) * ((∫ z, (v s z) ^ 2) + ∫ z, ‖fderiv ℝ (v s) z‖ ^ 2) := by
            rw [integral_const_mul, integral_add (hv_L2 s hs).1 (hv'_L2 s hs)]
        _ ≤ (B_V / 2) * (M_v ^ 2 + M_v ^ 2) := mul_le_mul_of_nonneg_left (add_le_add (hv_L2 s hs).2 hv'2) (by positivity)
        _ = B_V * M_v ^ 2 := by ring
    have hI4 : |∫ z, (χ n z) ^ 2 * (v s z * g s z)| ≤ (M_v ^ 2 + M_g ^ 2) / 2 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hg_s_c : Continuous (g s) := continuousOn_univ.mp
        (hg_c0.comp (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hs, mem_univ _⟩))
      have hdom : Integrable (fun z => (1 / 2 : ℝ) * ((v s z) ^ 2 + (g s z) ^ 2)) volume :=
        ((hv_L2 s hs).1.add (hg_L2 s hs).1).const_mul (1 / 2)
      have hpt : ∀ z, ‖(χ n z) ^ 2 * (v s z * g s z)‖ ≤ (1 / 2 : ℝ) * ((v s z) ^ 2 + (g s z) ^ 2) := fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
        have hχ2 : (χ n z) ^ 2 ≤ 1 := by nlinarith [(hχ_01 n z).1, (hχ_01 n z).2]
        have h1 : |v s z| * |g s z| ≤ (1 / 2 : ℝ) * ((v s z) ^ 2 + (g s z) ^ 2) := by
          nlinarith [sq_nonneg (|v s z| - |g s z|), sq_abs (v s z), sq_abs (g s z)]
        exact (mul_le_mul hχ2 h1 (by positivity) zero_le_one).trans (by rw [one_mul])
      have hint_l : Integrable (fun z => ‖(χ n z) ^ 2 * (v s z * g s z)‖) volume :=
        hdom.mono' ((((sqrCutoff_contDiff ϱ ((n : ℝ) + 1)).continuous.pow 2).mul
          ((hv_H1 s hs).1.continuous.mul hg_s_c)).norm).aestronglyMeasurable
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt z)
      calc ∫ z, ‖(χ n z) ^ 2 * (v s z * g s z)‖
          ≤ ∫ z, (1 / 2 : ℝ) * ((v s z) ^ 2 + (g s z) ^ 2) := integral_mono hint_l hdom hpt
        _ = (1 / 2 : ℝ) * ((∫ z, (v s z) ^ 2) + ∫ z, (g s z) ^ 2) := by
            rw [integral_const_mul, integral_add (hv_L2 s hs).1 (hg_L2 s hs).1]
        _ ≤ (1 / 2 : ℝ) * (M_v ^ 2 + M_g ^ 2) := mul_le_mul_of_nonneg_left (add_le_add (hv_L2 s hs).2 (hg_L2 s hs).2) (by positivity)
        _ = (M_v ^ 2 + M_g ^ 2) / 2 := by ring
    rw [Real.norm_eq_abs]
    dsimp only [Rn, M_R]
    -- Apply triangle inequality cleanly!
    have htri : ∀ a b c d e : ℝ, |a + b + c - d + e| ≤ |a| + |b| + |c| + |d| + |e| := fun a b c d e => by
      calc |a + b + c - d + e| ≤ |a + b + c - d| + |e| := abs_add_le _ _
        _ ≤ |a + b + c| + |d| + |e| := by linarith [abs_sub (a + b + c) d]
        _ ≤ |a + b| + |c| + |d| + |e| := by linarith [abs_add_le (a + b) c]
        _ ≤ |a| + |b| + |c| + |d| + |e| := by linarith [abs_add_le a b]
    refine (htri _ _ _ _ _).trans ?_
    have h1 : |w' s * ∫ z, (χ n z) ^ 2 * (v s z) ^ 2| ≤ max M_w' 0 * M_v ^ 2 := by
      rw [abs_mul]; exact mul_le_mul hw'_le hI1 (abs_nonneg _) (le_max_right _ _)
    have h2 : |2 * w s * (Frame.chi M F s * ∫ z, (χ n z) ^ 2 * (v s z) ^ 2)| ≤ 2 * max M_w 0 * (max M_chi 0 * M_v ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul (by linarith) (mul_le_mul hchi_le hI1 (abs_nonneg _) (le_max_right _ _)) (by positivity) (by positivity)
    have h3 : |2 * w s * ∫ z, χ n z * partialX (χ n) z * (2 * Frame.chi M F s * z.1 + Frame.bStar M F s * z.2) * (v s z) ^ 2| ≤
        2 * max M_w 0 * (((2 * max M_chi 0 + max M_bS 0) * M_ϱ1) * M_v ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul (by linarith) hI2 (abs_nonneg _) (by positivity)
    have h4 : |2 * w s * ∫ z, (χ n z) ^ 2 * (v s z * fderiv ℝ (v s) z (V_bd s z))| ≤ 2 * max M_w 0 * (B_V * M_v ^ 2) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul (by linarith) hI3 (abs_nonneg _) (by positivity)
    have h5 : |2 * w s * ∫ z, (χ n z) ^ 2 * (v s z * g s z)| ≤ 2 * max M_w 0 * ((M_v ^ 2 + M_g ^ 2) / 2) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      exact mul_le_mul (by linarith) hI4 (abs_nonneg _) (by positivity)
    linarith
  -- Step D: Pass to `n → ∞` via DCT on `Ioc t t₂` to get BOTH the identity AND Lipschitz continuity of `E`!
  have hident : ∀ t ∈ Icc t₁ t₂, IntervalIntegrable R_int volume t t₂ ∧ E t₂ - E t = ∫ s in t..t₂, R_int s := by
    intro t ht
    let μs : Measure ℝ := volume.restrict (Ioc t t₂)
    have hμs_fin : IsFiniteMeasure μs := ⟨by simp [μs, Real.volume_Ioc]⟩
    have hIoc_sub : Ioc t t₂ ⊆ Icc t₁ t₂ := (Ioc_subset_Icc_self).trans (Icc_subset_Icc_left ht.1)
    have hRn_meas : ∀ n : ℕ, AEStronglyMeasurable (Rn n) μs := fun n =>
      (((hEn_ftc n).1).mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc
    have hRn_lim : ∀ᵐ s ∂μs, Tendsto (fun n => Rn n s) atTop (𝓝 (R_int s)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hRn_tend s (hIoc_sub hs)
    have hR_meas : AEStronglyMeasurable R_int μs := aestronglyMeasurable_of_tendsto_ae atTop hRn_meas hRn_lim
    have hR_bd_ae : ∀ᵐ s ∂μs, ‖R_int s‖ ≤ M_R := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact le_of_tendsto ((hRn_tend s (hIoc_sub hs)).norm) (Eventually.of_forall fun n => hRn_bd n s (hIoc_sub hs))
    have hR_int_μs : Integrable R_int μs := (integrable_const M_R).mono' hR_meas hR_bd_ae
    have hR_ii : IntervalIntegrable R_int volume t t₂ :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2 |>.mpr hR_int_μs
    have hDCT : Tendsto (fun n => ∫ s in t..t₂, Rn n s) atTop (𝓝 (∫ s in t..t₂, R_int s)) := by
      simp_rw [intervalIntegral.integral_of_le ht.2]
      exact tendsto_integral_of_dominated_convergence (fun _ => M_R) hRn_meas (integrable_const M_R)
        (fun n => by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hRn_bd n s (hIoc_sub hs))
        hRn_lim
    have hLHS : Tendsto (fun n => En n t₂ - En n t) atTop (𝓝 (E t₂ - E t)) :=
      (hEn_tend t₂ ⟨ht12, le_rfl⟩).sub (hEn_tend t ht)
    have hLHS' : Tendsto (fun n => ∫ s in t..t₂, Rn n s) atTop (𝓝 (E t₂ - E t)) :=
      hLHS.congr fun n => (hEn_ftc n).2 t ht
    exact ⟨hR_ii, tendsto_nhds_unique hLHS' hDCT⟩
  -- Continuity of `E` on `Icc t₁ t₂` follows immediately from `E t = E t₂ - ∫ s in t..t₂, R_int s`!
  have hE_cont : ContinuousOn E (Icc t₁ t₂) := by
    have hR_int_full : IntegrableOn R_int (uIcc t₂ t₁) volume := by
      rw [Set.uIcc_of_ge ht12]
      have h1 := (hident t₁ ⟨le_rfl, ht12⟩).1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht12] at h1
      exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr h1
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := t₂) (b := t₁) hR_int_full
    rw [Set.uIcc_of_ge ht12] at hprim
    have heq : EqOn E (fun t => E t₂ + ∫ s in t₂..t, R_int s) (Icc t₁ t₂) := fun t ht => by
      dsimp only
      have h1 := (hident t ht).2
      rw [intervalIntegral.integral_symm t t₂]; linarith
    exact (continuousOn_const.add hprim).congr heq
  exact ⟨hE_cont, hident⟩

end SQG.BackScalar



