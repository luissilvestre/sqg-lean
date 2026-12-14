/-
Proof of **Lemma 4.2** (`l:far`, `sqg.tex` lines 665–702):
  (e:confine)  `∫_{{|X|+|Y| ≤ D_*^{1/2}, |Y| ≥ 𝓜^5}} q dz ≤ exp (-𝓜^{3/2})`
  (e:farq)     `|∂^α [(𝒰 - K_{δ d}) q](δ O (X, Y)ᵗ)| ≤ C^{n+1} (n!)^2 d^{-n} (𝓜^5/d + R_b/D_*^{1/2} + e^{-𝓜})`
               on `|X|, |Y| ≤ 2 R_b`, with `C` depending ONLY on the bump `ϱ`.
-/
import Sqg.Local.OldMass

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG

namespace Local

/-! ### 1. Smooth periodization and `P_in` velocity estimates -/

/-- If `f : ℝ × ℝ → ℝ` is `C^∞` and vanishes outside `sqr (1 / 2)`, then `periodize f` is
`C^∞`, `Periodic2`, and agrees with `f` on `cell`. -/
lemma periodize_contDiff_and_periodic {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : ∀ z : ℝ × ℝ, z ∉ sqr (1 / 2) → f z = 0) :
    ContDiff ℝ ∞ (periodize f) ∧ Periodic2 (periodize f) ∧
      ∀ z ∈ cell, periodize f z = f z := by
  have hper : Periodic2 (periodize f) := fun x y =>
    ⟨by simp [periodize, wrap_add_two_pi], by simp [periodize, wrap_add_two_pi]⟩
  have hcell : ∀ z ∈ cell, periodize f z = f z := by
    intro z hz
    by_cases h1 : |z.1| < π ∧ |z.2| < π
    · simp [periodize, wrap_eq_self h1.1, wrap_eq_self h1.2]
    · have hnot_z : z ∉ sqr (1 / 2) := fun hsq =>
        h1 ⟨lt_of_le_of_lt hsq.1 (by linarith [pi_gt_three]),
            lt_of_le_of_lt hsq.2 (by linarith [pi_gt_three])⟩
      have hnot_w : (wrap z.1, wrap z.2) ∉ sqr (1 / 2) := by
        intro hsq
        have hwa : |z.1| = π ∨ |z.2| = π := by
          have hz1 : |z.1| ≤ π := abs_le.mpr hz.1
          have hz2 : |z.2| ≤ π := abs_le.mpr hz.2
          by_contra hne
          push Not at hne
          exact h1 ⟨lt_of_le_of_ne hz1 hne.1, lt_of_le_of_ne hz2 hne.2⟩
        have hwrap_pi : ∀ s : ℝ, |s| = π → |wrap s| = π := by
          intro s hs
          have hsub := abs_sub_round (s / (2 * π))
          rcases abs_eq (pi_pos.le) |>.mp hs with rfl | hneg
          · have h12 : π / (2 * π) = (1 / 2 : ℝ) := by field_simp [pi_pos.ne']
            unfold wrap; rw [h12]
            have hr : round (1 / 2 : ℝ) = 1 ∨ round (1 / 2 : ℝ) = 0 := by
              have hle : |(1 / 2 : ℝ) - (round (1 / 2 : ℝ) : ℝ)| ≤ 1 / 2 := abs_sub_round _
              rw [abs_le] at hle
              have h0 : (0 : ℤ) ≤ round (1 / 2 : ℝ) := by exact_mod_cast (by linarith : (0 : ℝ) ≤ round (1 / 2 : ℝ))
              have h1' : round (1 / 2 : ℝ) ≤ (1 : ℤ) := by exact_mod_cast (by linarith : (round (1 / 2 : ℝ) : ℝ) ≤ 1)
              omega
            rcases hr with hr | hr <;> rw [hr]
            · simp only [Int.cast_one, mul_one]; rw [show π - 2 * π = -π by ring, abs_neg, abs_of_pos pi_pos]
            · simp [abs_of_pos pi_pos]
          · have hs_eq : s = -π := hneg
            rw [hs_eq]
            have h12 : -π / (2 * π) = -(1 / 2 : ℝ) := by field_simp [pi_pos.ne']
            unfold wrap; rw [h12]
            have hr : round (-(1 / 2 : ℝ)) = 0 ∨ round (-(1 / 2 : ℝ)) = -1 := by
              have hle : |-(1 / 2 : ℝ) - (round (-(1 / 2 : ℝ)) : ℝ)| ≤ 1 / 2 := abs_sub_round _
              rw [abs_le] at hle
              have h0 : (-1 : ℤ) ≤ round (-(1 / 2 : ℝ)) := by
                exact_mod_cast (by linarith : (-1 : ℝ) ≤ round (-(1 / 2 : ℝ)))
              have h1' : round (-(1 / 2 : ℝ)) ≤ (0 : ℤ) := by
                exact_mod_cast (by linarith : (round (-(1 / 2 : ℝ)) : ℝ) ≤ 0)
              omega
            rcases hr with hr | hr <;> rw [hr]
            · simp [abs_of_pos pi_pos]
            · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add]
              rw [show -π + 2 * π = π by ring, abs_of_pos pi_pos]
        rcases hwa with hpi1 | hpi2
        · linarith [hwrap_pi z.1 hpi1, hsq.1, pi_gt_three]
        · linarith [hwrap_pi z.2 hpi2, hsq.2, pi_gt_three]
      rw [periodize, hsupp _ hnot_w, hsupp _ hnot_z]
  have hsm : ContDiff ℝ ∞ (periodize f) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h1 : |wrap z.1| ≤ 3 / 2 ∧ |wrap z.2| ≤ 3 / 2
    · set k1 : ℤ := round (z.1 / (2 * π))
      set k2 : ℤ := round (z.2 / (2 * π))
      have hloc : periodize f =ᶠ[𝓝 z] fun w => f (w.1 - 2 * π * k1, w.2 - 2 * π * k2) := by
        filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
        have hw1 : |w.1 - z.1| < 1 / 2 := (le_max_left _ _).trans_lt hw
        have hw2 : |w.2 - z.2| < 1 / 2 := (le_max_right _ _).trans_lt hw
        have hwa1 : |w.1 - 2 * π * k1| < π := by
          have : w.1 - 2 * π * k1 = (w.1 - z.1) + wrap z.1 := by unfold wrap; ring
          rw [this]; exact (abs_add_le _ _).trans_lt (by linarith [h1.1, pi_gt_three])
        have hwa2 : |w.2 - 2 * π * k2| < π := by
          have : w.2 - 2 * π * k2 = (w.2 - z.2) + wrap z.2 := by unfold wrap; ring
          rw [this]; exact (abs_add_le _ _).trans_lt (by linarith [h1.2, pi_gt_three])
        simp only [periodize, wrap_eq_sub_of_abs_sub_lt_pi hwa1, wrap_eq_sub_of_abs_sub_lt_pi hwa2]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
      exact (hf.comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const))).contDiffAt
    · have hfar : 3 / 2 < |wrap z.1| ∨ 3 / 2 < |wrap z.2| := by
        by_contra hcon; push Not at hcon; exact h1 hcon
      have hstep : ∀ {x t : ℝ}, 3 / 2 < |wrap x| → |t - x| < 1 / 4 → 1 < |wrap t| := by
        intro x t hx ht
        by_contra hle; push Not at hle
        set m : ℤ := round (t / (2 * π))
        have htm : |t - 2 * π * m| ≤ 1 := hle
        have hxm : |x - 2 * π * m| < π := by
          have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
          rw [this]
          have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
          exact (abs_add_le _ _).trans_lt (by linarith [pi_gt_three])
        have hwx : wrap x = x - 2 * π * m := wrap_eq_sub_of_abs_sub_lt_pi hxm
        have : |x - 2 * π * m| < 5 / 4 := by
          have : x - 2 * π * m = (x - t) + (t - 2 * π * m) := by ring
          rw [this]
          have hxt : |x - t| < 1 / 4 := by rwa [abs_sub_comm]
          exact (abs_add_le _ _).trans_lt (by linarith)
        rw [hwx] at hx; linarith
      have hloc : periodize f =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [Metric.ball_mem_nhds z (by norm_num : (0 : ℝ) < 1 / 4)] with w hw
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hw
        have hw1 : |w.1 - z.1| < 1 / 4 := (le_max_left _ _).trans_lt hw
        have hw2 : |w.2 - z.2| < 1 / 4 := (le_max_right _ _).trans_lt hw
        refine hsupp (wrap w.1, wrap w.2) fun hsq => ?_
        rcases hfar with hfx | hfy
        · linarith [hstep hfx hw1, hsq.1]
        · linarith [hstep hfy hw2, hsq.2]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  exact ⟨hsm, hper, hcell⟩

/-- Elementary Jensen inequality on `[0, t]`: for continuous `f ≥ 0` on `Icc 0 t` (`0 < t`)
and natural `k ≥ 1`, `(∫ s in 0..t, f s) ^ k ≤ t ^ (k - 1) * ∫ s in 0..t, (f s) ^ k`. -/
lemma jensen_interval_pow_le {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 t)) (hf_nn : ∀ s ∈ Icc 0 t, 0 ≤ f s)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ s in (0 : ℝ)..t, f s) ^ k ≤ t ^ (k - 1) * ∫ s in (0 : ℝ)..t, (f s) ^ k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have hkp : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    let q : ℝ := (k : ℝ) / ((k : ℝ) - 1)
    have hpq : (k : ℝ).HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hkp, ?_⟩
      dsimp only [q]
      have hne : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hq_pos : 0 < q := hpq.symm.pos
    have hIf_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (f s) ^ k :=
      intervalIntegral.integral_nonneg ht.le fun s hs => pow_nonneg (hf_nn s hs) k
    rcases hIf_nn.eq_or_lt with hIf0 | hIf_pos
    · -- If `∫ f^k = 0`, then `f = 0` on `Icc 0 t`, so `∫ f = 0`.
      have hfk_cont : ContinuousOn (fun s => (f s) ^ k) (Icc 0 t) := hf_cont.pow k
      have hf0 : ∀ s ∈ Icc 0 t, f s = 0 := by
        intro s hs
        by_contra hne
        have hpos : 0 < (f s) ^ k := pow_pos (lt_of_le_of_ne (hf_nn s hs) (Ne.symm hne)) k
        have hcontAt : ContinuousWithinAt (fun r => (f r) ^ k) (Icc 0 t) s := hfk_cont s hs
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hcontAt ((f s) ^ k / 2) (by positivity)
        -- Find a subinterval `[u, v] ⊆ Icc 0 t` of positive length where `(f r)^k ≥ (f s)^k / 2`:
        let u : ℝ := max 0 (s - δ / 2)
        let v : ℝ := min t (s + δ / 2)
        have huv : u < v := by
          dsimp only [u, v]
          simp only [max_lt_iff, lt_min_iff]
          exact ⟨⟨ht, by linarith [hs.2]⟩, ⟨by linarith [hs.1], by linarith⟩⟩
        have hsub : Icc u v ⊆ Icc 0 t := fun r hr =>
          ⟨(le_max_left _ _).trans hr.1, hr.2.trans (min_le_left _ _)⟩
        have hge : ∀ r ∈ Icc u v, (f s) ^ k / 2 ≤ (f r) ^ k := by
          intro r hr
          have hdist : dist r s < δ := by
            rw [Real.dist_eq, abs_lt]
            have h1 : s - δ / 2 ≤ r := (le_max_right _ _).trans hr.1
            have h2 : r ≤ s + δ / 2 := hr.2.trans (min_le_right _ _)
            exact ⟨by linarith, by linarith⟩
          have hbd := hball (hsub hr) hdist
          rw [Real.dist_eq, abs_lt] at hbd
          linarith
        have h1 : ∫ r in u..v, (f s) ^ k / 2 ≤ ∫ r in u..v, (f r) ^ k :=
          intervalIntegral.integral_mono_on huv.le intervalIntegrable_const
            ((hfk_cont.mono hsub).intervalIntegrable_of_Icc huv.le) hge
        rw [intervalIntegral.integral_const, smul_eq_mul] at h1
        have h2 : ∫ r in u..v, (f r) ^ k ≤ ∫ r in (0 : ℝ)..t, (f r) ^ k := by
          have h0u : (0 : ℝ) ≤ u := le_max_left _ _
          have hvt : v ≤ t := min_le_left _ _
          have hI0u : 0 ≤ ∫ r in (0 : ℝ)..u, (f r) ^ k :=
            intervalIntegral.integral_nonneg h0u fun r hr =>
              pow_nonneg (hf_nn r ⟨hr.1, hr.2.trans (huv.le.trans hvt)⟩) k
          have hIvt : 0 ≤ ∫ r in v..t, (f r) ^ k :=
            intervalIntegral.integral_nonneg hvt fun r hr =>
              pow_nonneg (hf_nn r ⟨(h0u.trans huv.le).trans hr.1, hr.2⟩) k
          have hadd1 := intervalIntegral.integral_add_adjacent_intervals
            ((hfk_cont.mono (Icc_subset_Icc_right (huv.le.trans hvt))).intervalIntegrable_of_Icc (μ := volume) h0u)
            ((hfk_cont.mono hsub).intervalIntegrable_of_Icc (μ := volume) huv.le)
          have hadd2 := intervalIntegral.integral_add_adjacent_intervals
            ((hfk_cont.mono (Icc_subset_Icc_right hvt)).intervalIntegrable_of_Icc (μ := volume) (h0u.trans huv.le))
            ((hfk_cont.mono (Icc_subset_Icc_left (h0u.trans huv.le))).intervalIntegrable_of_Icc (μ := volume) hvt)
          linarith
        have hpos_v : 0 < (v - u) * ((f s) ^ k / 2) := by positivity
        linarith
      have h0 : ∫ s in (0 : ℝ)..t, f s = 0 := by
        rw [intervalIntegral.integral_of_le ht.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => hf0 s ⟨hs.1.le, hs.2⟩
      rw [h0, zero_pow (by omega), ← hIf0, mul_zero]
    · set B : ℝ := (∫ s in (0 : ℝ)..t, (f s) ^ k) ^ (1 / (k : ℝ))
      set A : ℝ := t ^ (1 / q)
      have hA_pos : 0 < A := Real.rpow_pos_of_pos ht _
      have hB_pos : 0 < B := Real.rpow_pos_of_pos hIf_pos _
      have hpt : ∀ s ∈ Icc 0 t, f s / (A * B) ≤ (1 / A) ^ q / q + (f s / B) ^ (k : ℝ) / (k : ℝ) := by
        intro s hs
        have hy := Real.young_inequality_of_nonneg (div_nonneg zero_le_one hA_pos.le)
          (div_nonneg (hf_nn s hs) hB_pos.le) hpq.symm
        have heq : 1 / A * (f s / B) = f s / (A * B) := by ring
        rwa [heq] at hy
      have hI_lhs : IntervalIntegrable (fun s => f s / (A * B)) volume 0 t :=
        (hf_cont.div_const (A * B)).intervalIntegrable_of_Icc ht.le
      have hI_r1 : IntervalIntegrable (fun _ : ℝ => (1 / A) ^ q / q) volume 0 t :=
        intervalIntegrable_const
      have hI_r2 : IntervalIntegrable (fun s => (f s / B) ^ (k : ℝ) / (k : ℝ)) volume 0 t := by
        have hc : ContinuousOn (fun s => (B ^ k * (k : ℝ))⁻¹ * (f s) ^ k) (Icc 0 t) :=
          (hf_cont.pow k).const_mul _
        have hcr : ContinuousOn (fun s => (f s / B) ^ (k : ℝ) / (k : ℝ)) (Icc 0 t) :=
          hc.congr fun s _ => by rw [Real.rpow_natCast, div_pow]; field_simp
        exact hcr.intervalIntegrable_of_Icc ht.le
      have hmono := intervalIntegral.integral_mono_on ht.le hI_lhs (hI_r1.add hI_r2) hpt
      rw [intervalIntegral.integral_add hI_r1 hI_r2] at hmono
      have hlhs_eq : ∫ s in (0 : ℝ)..t, f s / (A * B) = (∫ s in (0 : ℝ)..t, f s) / (A * B) := by
        simp_rw [div_eq_inv_mul]; rw [intervalIntegral.integral_const_mul]
      have hr1_eq : ∫ _s in (0 : ℝ)..t, (1 / A) ^ q / q = 1 / q := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Real.div_rpow zero_le_one hA_pos.le,
          Real.one_rpow]
        have hAq : A ^ q = t := by
          dsimp only [A]; rw [← Real.rpow_mul ht.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        rw [hAq]; field_simp [ht.ne', hq_pos.ne']
      have hr2_eq : ∫ s in (0 : ℝ)..t, (f s / B) ^ (k : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
        have heq : EqOn (fun s => (f s / B) ^ (k : ℝ) / (k : ℝ))
            (fun s => (B ^ k * (k : ℝ))⁻¹ * (f s) ^ k) (uIcc 0 t) := by
          intro s _
          dsimp only
          rw [Real.rpow_natCast, div_pow]; field_simp
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
        have hBk : B ^ k = ∫ s in (0 : ℝ)..t, (f s) ^ k := by
          dsimp only [B]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hIf_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
        rw [hBk]; field_simp [hIf_pos.ne', hk_pos.ne']
      rw [hlhs_eq, hr1_eq, hr2_eq, add_comm, one_div, one_div, hpq.inv_add_inv_eq_one] at hmono
      have hle_AB : ∫ s in (0 : ℝ)..t, f s ≤ A * B := (div_le_one (mul_pos hA_pos hB_pos)).mp hmono
      have hI0 : 0 ≤ ∫ s in (0 : ℝ)..t, f s := intervalIntegral.integral_nonneg ht.le hf_nn
      calc (∫ s in (0 : ℝ)..t, f s) ^ k ≤ (A * B) ^ k := pow_le_pow_left₀ hI0 hle_AB k
        _ = A ^ k * B ^ k := mul_pow A B k
        _ = t ^ (k - 1) * ∫ s in (0 : ℝ)..t, (f s) ^ k := by
            have hAk : A ^ k = t ^ (k - 1) := by
              dsimp only [A]
              rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
              have hexp : 1 / q * (k : ℝ) = ((k - 1 : ℕ) : ℝ) := by
                dsimp only [q]; rw [Nat.cast_sub hk, Nat.cast_one]
                have hne : (k : ℝ) - 1 ≠ 0 := by linarith
                field_simp
              rw [hexp, Real.rpow_natCast]
            have hBk : B ^ k = ∫ s in (0 : ℝ)..t, (f s) ^ k := by
              dsimp only [B]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hIf_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
            rw [hAk, hBk]

/-- A transported scalar `g` is constant along backward characteristics `backFlow u t s z`. -/
lemma isTransported_comp_backFlow {T : ℝ} {u : ℝ → ℝ × ℝ → ℝ × ℝ} {g : ℝ → ℝ × ℝ → ℝ}
    (hu_sm : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hu_per : ∀ s ∈ Icc 0 T, Periodic2 (u s))
    (hg : IsTransported T u (g 0) g)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) (z : ℝ × ℝ) :
    g s (backFlow u t s z) = g t z := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hs0 : s = 0 := le_antisymm hs.2 hs.1
    rw [hs0, backFlow_self u hu_sm hu_per ht z]
  · let F : ℝ → ℝ := fun r => g r (backFlow u t r z)
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hbf_cont : ContinuousOn (fun r => backFlow u t r z) (Icc 0 t) :=
      fun r hr => (backFlow_hasDerivWithinAt hu_sm hu_per ht ht_pos z hr).continuousWithinAt
    have hF_cont : ContinuousOn F (Icc 0 t) :=
      hg.smooth.continuousOn.comp (continuousOn_id.prodMk hbf_cont) fun r hr => ⟨hsub hr, mem_univ _⟩
    have hF_deriv : ∀ r ∈ Ioo 0 t, HasDerivAt F 0 r := by
      intro r hr
      have hrI : r ∈ Icc 0 t := Ioo_subset_Icc_self hr
      have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
      have hbf_da : HasDerivAt (fun τ => backFlow u t τ z) (u r (backFlow u t r z)) r :=
        (backFlow_hasDerivWithinAt hu_sm hu_per ht ht_pos z hrI).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      have hopen : IsOpen (Ioo 0 T ×ˢ (univ : Set (ℝ × ℝ))) := isOpen_Ioo.prod isOpen_univ
      have hg_c1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (Icc 0 T ×ˢ univ) :=
        hg.smooth.of_le (by simp)
      have hg_diff : DifferentiableAt ℝ (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (r, backFlow u t r z) :=
        (hg_c1.differentiableOn one_ne_zero (r, backFlow u t r z) ⟨Ioo_subset_Icc_self hrT, mem_univ _⟩).differentiableAt
          (Filter.mem_of_superset (hopen.mem_nhds ⟨hrT, mem_univ _⟩) (prod_mono Ioo_subset_Icc_self Subset.rfl))
      have hcomp := hg_diff.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk hbf_da)
      -- Decompose `fderiv (fun p => g p.1 p.2) (r, w) (1, v) = ∂_t g(r, w) + D_z (g r) w v = 0`:
      let w : ℝ × ℝ := backFlow u t r z
      have hd_t : HasDerivAt (fun τ => g τ w)
          (fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (r, w) (1, 0)) r := by
        simpa [Function.comp_def] using
          hg_diff.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r w))
      have hd_z : HasFDerivAt (g r)
          ((fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (r, w)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) w := by
        have hinr : (0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ)) =
            ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ) := by
          ext <;> simp
        have hc := hg_diff.hasFDerivAt.comp w ((hasFDerivAt_const r w).prodMk (hasFDerivAt_id w))
        rw [hinr] at hc
        exact hc
      have hsum : fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (r, w) (1, u r w) = 0 := by
        have hsplit : ((1 : ℝ), u r w) = ((1 : ℝ), (0 : ℝ × ℝ)) + ((0 : ℝ), u r w) := by simp
        rw [hsplit, map_add, ← hd_t.deriv]
        have hz_eq : fderiv ℝ (fun p : ℝ × (ℝ × ℝ) => g p.1 p.2) (r, w) (0, u r w) =
            fderiv ℝ (g r) w (u r w) := by
          rw [hd_z.fderiv]; rfl
        rw [hz_eq]
        exact hg.eqn r hrT w
      rwa [hsum] at hcomp
    have hconst : F s = F t := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
        (hF_cont.mono (Icc_subset_Icc_left hs.1))
        (fun r hr => hF_deriv r ⟨lt_of_le_of_lt hs.1 hr.1, hr.2⟩)
        intervalIntegrable_const
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    simpa [F, backFlow_self u hu_sm hu_per ht z] using hconst

/-- Derivative of `g(s)^{-2} * X(s)` along a trajectory `γ` with `γ'(s) = M(s) γ(s) + r`:
`(g(s)^{-2} * X(s))' = g(s)^{-2} * (b_*(s) * Y(s) + (chartInv F s r).1)`. -/
lemma hasDerivWithinAt_inv_g_sq_mul_X (lv : Level) {M F : ℝ → Mat2} {T : ℝ}
    (hF : IsLinearFlow M T F) (htr : ∀ t ∈ Icc 0 T, (M t).trace = 0) (hw : lv.w ≠ 0)
    {s : Set ℝ} (hs : s ⊆ Icc 0 T) {u : ℝ} (hu : u ∈ s)
    {γ : ℝ → ℝ × ℝ} {r : ℝ × ℝ}
    (hγ : HasDerivWithinAt γ (mulP (M u) (γ u) + r) s u) :
    HasDerivWithinAt (fun τ => (Frame.g F τ)⁻¹ ^ 2 * (lv.chartInv F τ (γ τ)).1)
      ((Frame.g F u)⁻¹ ^ 2 * (Frame.bStar M F u * (lv.chartInv F u (γ u)).2 + (lv.chartInv F u r).1)) s u := by
  have huI : u ∈ Icc 0 T := hs hu
  have hpos : 0 < F u 0 0 ^ 2 + F u 1 0 ^ 2 := IsLinearFlow.pos hF htr huI
  have hg_pos : 0 < Frame.g F u := Real.sqrt_pos.mpr hpos
  have hF00 : HasDerivWithinAt (fun τ => F τ 0 0) (M u 0 0 * F u 0 0 + M u 0 1 * F u 1 0) s u :=
    (hF.entry huI 0 0).mono hs
  have hF10 : HasDerivWithinAt (fun τ => F τ 1 0) (M u 1 0 * F u 0 0 + M u 1 1 * F u 1 0) s u :=
    (hF.entry huI 1 0).mono hs
  have hsq : HasDerivWithinAt (fun τ => F τ 0 0 ^ 2 + F τ 1 0 ^ 2)
      (2 * F u 0 0 * (M u 0 0 * F u 0 0 + M u 0 1 * F u 1 0) +
        2 * F u 1 0 * (M u 1 0 * F u 0 0 + M u 1 1 * F u 1 0)) s u := by
    have h1 := (hF00.pow 2).add (hF10.pow 2)
    convert h1 using 1; ring
  have hg_sq : (Frame.g F u) ^ 2 = F u 0 0 ^ 2 + F u 1 0 ^ 2 := Real.sq_sqrt hpos.le
  have hchi_eq : 2 * Frame.chi M F u * (Frame.g F u) ^ 2 =
      2 * F u 0 0 * (M u 0 0 * F u 0 0 + M u 0 1 * F u 1 0) +
        2 * F u 1 0 * (M u 1 0 * F u 0 0 + M u 1 1 * F u 1 0) := by
    unfold Frame.chi Frame.e
    have hg0 : Frame.g F u ≠ 0 := hg_pos.ne'
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    field_simp [hg0]
  have hinv_g2 : HasDerivWithinAt (fun τ => (Frame.g F τ)⁻¹ ^ 2)
      (-2 * Frame.chi M F u * (Frame.g F u)⁻¹ ^ 2) s u := by
    have heq : EqOn (fun τ => (Frame.g F τ)⁻¹ ^ 2) (fun τ => (F τ 0 0 ^ 2 + F τ 1 0 ^ 2)⁻¹) s := by
      intro τ hτ
      have hp := IsLinearFlow.pos hF htr (hs hτ)
      dsimp only
      rw [inv_pow, Frame.g, Real.sq_sqrt hp.le]
    have h1 := hsq.inv hpos.ne'
    have hd : -(2 * F u 0 0 * (M u 0 0 * F u 0 0 + M u 0 1 * F u 1 0) +
          2 * F u 1 0 * (M u 1 0 * F u 0 0 + M u 1 1 * F u 1 0)) / (F u 0 0 ^ 2 + F u 1 0 ^ 2) ^ 2 =
        -2 * Frame.chi M F u * (Frame.g F u)⁻¹ ^ 2 := by
      rw [← hchi_eq, ← hg_sq]
      field_simp [hg_pos.ne']
    exact (h1.congr_deriv hd).congr heq (heq hu)
  have hX := (hasDerivWithinAt_chartInv_comp lv hF htr hw hs hu hγ).fst
  have hmul := hinv_g2.mul hX
  convert hmul using 1
  ring

/-! ### 2. Part A of Lemma 4.2: vertical confinement `(e:confine)` (`sqg.tex` lines 684–700) -/

/-- Scale inequalities for `level L1 j` (`j ≥ 2`) in Lemma 4.2, keeping all large literal powers
(`D^50`, `D^75`, `D_*`, `𝓜`) behind opaque existential variables so Lean never unfolds them. -/
lemma level_far_scales {K : OldConsts} {L1 : ℝ} {j : ℕ} (_hL1 : 2 ≤ L1) (_hj : 2 ≤ j)
    (hs : BasicScales K (level L1 j)) :
    let lv : Level := level L1 j
    ∃ (M D50 D75 Ds : ℝ),
      M = lv.calM ∧ D50 = lv.D ^ 50 ∧ D75 = lv.D ^ 75 ∧ Ds = lv.Dstar ∧
      0 < lv.H ∧ 2 ≤ M ∧ lv.Q ≤ M ∧ lv.Q ^ 6 ≤ M ∧
      M ^ 5 ≤ lv.D ∧ M ^ 50 ≤ D50 ∧ D50 ^ 2 = Ds ∧
      D50 * lv.D ^ 25 = D75 ∧ D75 * lv.D ^ 25 = Ds ∧
      lv.Q ^ 2 ≤ √M ∧ (6 * K.C + 20) * lv.l ≤ √M / 10 ∧
      lv.Rb ≤ lv.D ^ 2 ∧ lv.d = lv.D / (100 * M) ∧
      lv.w * lv.L * lv.D ^ 200 ≤ 1 := by
  intro lv
  have hQ2 := hs.Q_ge_two
  have hQ1 : 1 ≤ lv.Q := by linarith only [hQ2]
  have hD2 := hs.D_ge_two
  have hD1 : 1 ≤ lv.D := by linarith only [hD2]
  have hH_pos : 0 < lv.H := by
    change 0 < Params.H L1 j; unfold Params.H
    exact Finset.prod_pos fun _ _ => Params.Q_pos _ _
  have hM5 : lv.calM ^ 5 ≤ lv.D := by
    have heq : lv.calM ^ 5 = lv.Q ^ 50000 := by unfold Level.calM; rw [← pow_mul]
    rw [heq]; exact hs.Q_pow_le_D
  have hQ_M : lv.Q ≤ lv.calM := by
    unfold Level.calM
    have hge : 1 ≤ (10000 : ℕ) := by decide
    generalize (10000 : ℕ) = N at hge ⊢
    exact le_self_pow₀ hQ1 (by omega)
  have hQ6_M : lv.Q ^ 6 ≤ lv.calM := by
    unfold Level.calM
    have hle : (6 : ℕ) ≤ 10000 := by decide
    generalize (10000 : ℕ) = N at hle ⊢
    exact pow_le_pow_right₀ hQ1 hle
  refine ⟨lv.calM, lv.D ^ 50, lv.D ^ 75, lv.Dstar, rfl, rfl, rfl, rfl,
    hH_pos, hs.calM_ge_two, hQ_M, hQ6_M, hM5, ?_, ?_, ?_, ?_, ?_, hs.l_le_sqrtM, ?_, rfl, ?_⟩
  · have hM0 : 0 ≤ lv.calM := by linarith only [hs.calM_ge_two]
    have h1 : (lv.calM ^ 5) ^ 10 ≤ lv.D ^ 10 := pow_le_pow_left₀ (pow_nonneg hM0 5) hM5 10
    have h2 : lv.D ^ 10 ≤ lv.D ^ 50 := by
      have hle : (10 : ℕ) ≤ 50 := by decide
      generalize (50 : ℕ) = N at hle ⊢
      exact pow_le_pow_right₀ hD1 hle
    have heq : (lv.calM ^ 5) ^ 10 = lv.calM ^ 50 := by rw [← pow_mul]
    rw [← heq]; exact le_trans h1 h2
  · unfold Level.Dstar; rw [← pow_mul]
  · rw [← pow_add]
  · unfold Level.Dstar; rw [← pow_add]
  · rw [sqrt_calM_eq_Q_pow lv (by linarith only [hQ1])]
    have hle : (2 : ℕ) ≤ 5000 := by decide
    generalize (5000 : ℕ) = N at hle ⊢
    exact pow_le_pow_right₀ hQ1 hle
  · unfold Level.Rb
    have hQ1000 : lv.Q ^ 1000 ≤ lv.D := by
      have h1 : lv.Q ^ 1000 ≤ lv.Q ^ 50000 := by
        have hle : (1000 : ℕ) ≤ 50000 := by decide
        generalize (1000 : ℕ) = A at hle ⊢
        generalize (50000 : ℕ) = B at hle ⊢
        exact pow_le_pow_right₀ hQ1 hle
      exact le_trans h1 hs.Q_pow_le_D
    rw [sq]; exact mul_le_mul_of_nonneg_left hQ1000 (by linarith only [hD1])
  · -- `w * L * D^200 ≤ 1`: `L ≤ Q ≤ D`, so `L * D^200 ≤ D^201 = exp(0.201 √l) ≤ exp(√l) = w⁻¹`.
    have hL_D : lv.L ≤ lv.D := le_trans hs.L_le_Q (le_trans hQ_M (le_trans
      (le_self_pow₀ (by linarith only [hs.calM_ge_two]) (by norm_num : 5 ≠ 0)) hM5))
    have hD201 : lv.L * lv.D ^ 200 ≤ lv.D ^ 201 := by
      have hpow : lv.D ^ 201 = lv.D * lv.D ^ 200 := by
        have hadd : (201 : ℕ) = 1 + 200 := by decide
        generalize (201 : ℕ) = A at hadd ⊢
        generalize (200 : ℕ) = B at hadd ⊢
        rw [hadd, pow_add, pow_one]
      rw [hpow]
      exact mul_le_mul_of_nonneg_right hL_D (by generalize (200 : ℕ) = N; exact pow_nonneg (by linarith only [hD1]) N)
    have hD201_exp : lv.D ^ 201 ≤ exp (√(Params.L L1 (j - 1))) := by
      have hDeq : lv.D = exp (0.001 * √(Params.L L1 (j - 1))) := rfl
      rw [hDeq, ← Real.exp_natCast_mul]
      refine exp_le_exp.mpr ?_
      have hsq : 0 ≤ √(Params.L L1 (j - 1)) := sqrt_nonneg _
      push_cast; linarith only [hsq]
    have hweq : lv.w = exp (-√(Params.L L1 (j - 1))) := rfl
    have h_mul : lv.w * (lv.L * lv.D ^ 200) ≤ 1 := by
      calc lv.w * (lv.L * lv.D ^ 200)
          ≤ lv.w * exp (√(Params.L L1 (j - 1))) :=
            mul_le_mul_of_nonneg_left (le_trans hD201 hD201_exp) hs.w_pos.le
        _ = 1 := by rw [hweq, ← exp_add, neg_add_cancel, exp_zero]
    linarith only [h_mul, show lv.w * lv.L * lv.D ^ 200 = lv.w * (lv.L * lv.D ^ 200) by ring]

/-- Continuity of `(s, z) ↦ velOf (P_in s) z` on `Icc 0 lv.T ×ˢ univ` when `P_in` is smooth
and periodic in space with spatially Lipschitz constant uniformly bounded in `s ∈ [0, T]`. -/
private lemma continuousOn_velOf_family {T : ℝ} {f : ℝ → ℝ × ℝ → ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => f p.1 p.2) (Icc 0 T ×ˢ univ))
    (hf_sm : ∀ s ∈ Icc 0 T, ContDiff ℝ ∞ (f s))
    (hf_per : ∀ s ∈ Icc 0 T, Periodic2 (f s))
    {Lf : ℝ} (hLf : 0 ≤ Lf)
    (hf_lip : ∀ s ∈ Icc 0 T, ∀ z y : ℝ × ℝ, |f s (z - y) - f s z| ≤ Lf * ‖y‖) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => velOf (f p.1) p.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨Ck, hCk1, hvk_bd⟩ := velKernel_norm_le_cell
  have hCk : 0 ≤ Ck := zero_le_one.trans hCk1
  have hrepr : ∀ s ∈ Icc 0 T, ∀ z,
      velOf (f s) z = ∫ y in cell, (f s (z - y) - f s z) • velKernel y := by
    intro s hs z
    obtain ⟨_, huv_c⟩ := Repr.velKernel_repr_centered (hf_sm s hs) (hf_per s hs)
      (velOf_spec (hf_sm s hs) (hf_per s hs)) z
    rw [huv_c]
    have hcell_neg : Neg.neg ⁻¹' cell = cell := by
      ext ⟨a, b⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun y => (f s (z + y) - f s z) • velKernel (-y)) cell
    rw [hcell_neg] at h1
    simpa [sub_eq_add_neg] using h1.symm
  have hI_inv : IntegrableOn (fun y : ℝ × ℝ => ‖y‖⁻¹) cell := by
    have heq : cell = sqr π := by
      ext ⟨a, b⟩; simp only [cell, sqr, mem_prod, mem_Icc, mem_ofPred_eq, abs_le]
    rw [heq]; exact integrableOn_inv_norm_sqr pi_pos
  have hae0 : ∀ᵐ y ∂(volume.restrict cell), y ≠ 0 :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0))
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun_eq : (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ))).domRestrict (fun p => velOf (f p.1) p.2) =
      fun p : (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ))) =>
        ∫ y in cell, (f p.1.1 (p.1.2 - y) - f p.1.1 p.1.2) • velKernel y := by
    funext p; exact hrepr p.1.1 p.2.1 p.1.2
  rw [hfun_eq]
  refine MeasureTheory.continuous_of_dominated
    (F := fun (p : (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ)))) (y : ℝ × ℝ) =>
      (f p.1.1 (p.1.2 - y) - f p.1.1 p.1.2) • velKernel y)
    (μ := volume.restrict cell) (bound := fun y => (Lf * Ck) * ‖y‖⁻¹) ?_ ?_ ?_ ?_
  · intro p
    obtain ⟨hIv_c, _⟩ := Repr.velKernel_repr_centered (hf_sm p.1.1 p.2.1) (hf_per p.1.1 p.2.1)
      (velOf_spec (hf_sm p.1.1 p.2.1) (hf_per p.1.1 p.2.1)) p.1.2
    have hcell_neg : Neg.neg ⁻¹' cell = cell := by
      ext ⟨a, b⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (f := fun y => (f p.1.1 (p.1.2 + y) - f p.1.1 p.1.2) • velKernel (-y)) (s := cell)).mpr hIv_c
    rw [hcell_neg] at h1
    exact (h1.congr_fun (fun y _ => by simp [sub_eq_add_neg]) Repr.isCompact_cell.measurableSet).aestronglyMeasurable
  · intro p
    filter_upwards [ae_restrict_mem Repr.isCompact_cell.measurableSet, hae0] with y hy hy0
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := hf_lip p.1.1 p.2.1 p.1.2 y
    have h2 := hvk_bd y hy hy0
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    calc |f p.1.1 (p.1.2 - y) - f p.1.1 p.1.2| * ‖velKernel y‖
        ≤ (Lf * ‖y‖) * (Ck / ‖y‖ ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (Lf * Ck) * ‖y‖⁻¹ := by field_simp [hyn.ne']
  · exact hI_inv.const_mul (Lf * Ck)
  · filter_upwards [ae_restrict_mem Repr.isCompact_cell.measurableSet] with y _
    have hc1 : Continuous (fun p : (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ))) => f p.1.1 (p.1.2 - y)) :=
      (hf_cont.comp_continuous (continuous_subtypeVal.fst.prodMk
        (continuous_subtypeVal.snd.sub continuous_const)) fun p => ⟨p.2.1, mem_univ _⟩)
    have hc2 : Continuous (fun p : (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ))) => f p.1.1 p.1.2) :=
      (hf_cont.comp_continuous continuous_subtypeVal fun p => p.2)
    exact (hc1.sub hc2).smul continuous_const

/-- Helper for `confine_bound`: pointwise bound on the residual velocity
`D.u s z - mulP (D.M s) z - velOf (g_rem s) z - velOf (P_in s) z` inside `|X| + |Y| ≤ D^{75}`. -/
private lemma confine_err_bd {ϱ : GevreyBump} {K : OldConsts} {τ γ cε Cp : ℝ}
    {Ck : ℝ} (hCk1 : 1 ≤ Ck) (hvk_bd : ∀ w ∈ cell, w ≠ 0 → ‖velKernel w‖ ≤ Ck / ‖w‖ ^ 2)
    {lv : Level} {D : ThreeData} (h : ThreeHyp ϱ K τ γ cε Cp lv D) (hs : BasicScales K lv)
    {M D50 D75 Ds : ℝ} (hM_eq : M = lv.calM) (hDs_eq : Ds = lv.Dstar)
    (hQ_ge16 : 16 ≤ lv.Q) (hQ_le_M : lv.Q ≤ M) (hM50_D50 : M ^ 50 ≤ D50)
    (hD50_sq : D50 ^ 2 = Ds) (hD75_Ds : D75 * lv.D ^ 25 = Ds)
    (h16Ck_Q : 16 * Ck ≤ lv.Q) (hl_sqrtM : (6 * K.C + 20) * lv.l ≤ √M / 10)
    (hD50_pos : 0 < D50) (hD75_pos : 0 < D75) (hDs_pos : 0 < Ds)
    {P_in g_rem : ℝ → ℝ × ℝ → ℝ}
    (hPin_props : ∀ s ∈ Icc 0 lv.T, ContDiff ℝ ∞ (P_in s) ∧ Periodic2 (P_in s) ∧
      ∀ z ∈ cell, P_in s z = rectCutoff lv D.F Ds (Ds / 4) s z * D.Pf s z)
    (hgrem_def : ∀ s z, g_rem s z = lv.amp D.F * D.q s z + D.tail s z)
    (hgrem_sm : ∀ s ∈ Icc 0 lv.T, ContDiff ℝ ∞ (g_rem s))
    (hgrem_per : ∀ s ∈ Icc 0 lv.T, Periodic2 (g_rem s))
    {s : ℝ} (hs' : s ∈ Icc 0 lv.T) {z : ℝ × ℝ}
    (hz_in : |(lv.chartInv D.F s z).1| + |(lv.chartInv D.F s z).2| ≤ D75) :
    elen (D.u s z - mulP (D.M s) z - velOf (g_rem s) z - velOf (P_in s) z) / lv.delta D.F s ≤ 1 / lv.T := by
  have hQ_pos : 0 < lv.Q := by linarith only [hQ_ge16]
  have hQ1 : 1 ≤ lv.Q := by linarith only [hQ_ge16]
  have hM_ge16 : 16 ≤ M := le_trans hQ_ge16 hQ_le_M
  have hM_pos : 0 < M := by linarith only [hM_ge16]
  have hD1 : 1 ≤ lv.D := by linarith only [hs.D_ge_two]
  have hDs4_pos : 0 < Ds / 4 := by positivity
  let δmin : ℝ := exp (-(K.C + 2) * lv.l)
  have hδmin_pos : 0 < δmin := exp_pos _
  let φ_in : ℝ → ℝ × ℝ → ℝ := rectCutoff lv D.F Ds (Ds / 4)
  have hdb := delta_bounds_of_scales h.old hs hs'
  have hδ := lv_delta_pos h.old hs.w_pos hs'
  have hB1 := hdb.2.2.2.1
  have hBpos : 0 < lv.Bstar D.F s := zero_lt_one.trans_le hB1
  have hpos := lv_pos h.old hs'
  have hD25_ge4 : 4 ≤ lv.D ^ 25 := by
    have h1 : (4 : ℝ) ≤ lv.D ^ 2 := by nlinarith only [hs.D_ge_two]
    exact le_trans h1 (pow_le_pow_right₀ hD1 (by norm_num : 2 ≤ 25))
  have hD75_le_Ds4 : D75 ≤ Ds / 4 := by nlinarith only [hD75_Ds, hD25_ge4, hD75_pos]
  have hz_om34 : z ∈ lv.OmegaPhys D.F s (3 * Ds / 4) := by
    have hX : |(lv.chartInv D.F s z).1| ≤ D75 := by linarith only [hz_in, abs_nonneg (lv.chartInv D.F s z).2]
    have hY : |(lv.chartInv D.F s z).2| ≤ D75 := by linarith only [hz_in, abs_nonneg (lv.chartInv D.F s z).1]
    have hlt : D75 < 3 * Ds / 4 := by linarith only [hD75_le_Ds4, hDs_pos]
    exact ⟨lt_of_le_of_lt hX (lt_of_lt_of_le hlt (le_mul_of_one_le_right (by positivity) hB1)),
           lt_of_le_of_lt hY hlt⟩
  have hz_om2 : z ∈ lv.OmegaPhys D.F s (2 * lv.Dstar) := by
    rw [← hDs_eq]
    exact ⟨lt_of_lt_of_le hz_om34.1 (mul_le_mul_of_nonneg_right (by linarith only [hDs_pos]) hBpos.le),
           lt_of_lt_of_le hz_om34.2 (by linarith only [hDs_pos])⟩
  have hcont2 := omega_2Dstar_contained h hs hs' hz_om2
  have hPs_sm : ContDiff ℝ ∞ (D.Pf s) := contDiffOn_univ.mp
    (h.tP.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hs', mem_univ w⟩)
  have hr_pos : 0 < D.rstar s := lt_of_lt_of_le (by rw [← hDs_eq]; positivity) (h.rstar_ge s hs')
  have hr1 : D.rstar s ≤ 1 := h.rstar_le s hs'
  have hcut := cutoffAt_isCutoff ϱ hr_pos hr1
  let P_cut : ℝ × ℝ → ℝ := fun w => cutoffAt ϱ (D.rstar s) w * D.Pf s w
  let P_rem : ℝ × ℝ → ℝ := fun w => (1 - cutoffAt ϱ (D.rstar s) w) * D.Pf s w
  let P_diff : ℝ × ℝ → ℝ := fun w => P_rem w - P_in s w
  have hPcut_sm : ContDiff ℝ ∞ P_cut := hcut.1.mul hPs_sm
  have hPcut_per : Periodic2 P_cut := fun x y =>
    ⟨by simp [P_cut, (hcut.2 x y).1, (h.tP.periodic s hs' x y).1],
     by simp [P_cut, (hcut.2 x y).2, (h.tP.periodic s hs' x y).2]⟩
  have hPrem_sm : ContDiff ℝ ∞ P_rem := (contDiff_const.sub hcut.1).mul hPs_sm
  have hPrem_per : Periodic2 P_rem := fun x y =>
    ⟨by simp [P_rem, (hcut.2 x y).1, (h.tP.periodic s hs' x y).1],
     by simp [P_rem, (hcut.2 x y).2, (h.tP.periodic s hs' x y).2]⟩
  have hPdiff_sm : ContDiff ℝ ∞ P_diff := hPrem_sm.sub (hPin_props s hs').1
  have hPdiff_per : Periodic2 P_diff := fun x y =>
    ⟨by simp [P_diff, (hPrem_per x y).1, ((hPin_props s hs').2.1 x y).1],
     by simp [P_diff, (hPrem_per x y).2, ((hPin_props s hs').2.1 x y).2]⟩
  have hsplit_u : D.u s z - mulP (D.M s) z - velOf (g_rem s) z - velOf (P_in s) z =
      (velOf P_cut z - mulP (D.M s) z) + velOf P_diff z := by
    obtain ⟨c₀, hc₀⟩ := h.decomp
    have hθ_eq : D.θ s = fun w => (c₀ + (P_cut w + (P_diff w + P_in s w))) + g_rem s w := by
      funext w; have := hc₀ s hs' w; have hg := hgrem_def s w; dsimp only [P_cut, P_rem, P_diff]; linarith
    have hu_eq' : D.u s = velOf (D.θ s) := (velOf_eq (h.sol.vel s hs')).symm
    have hP12_sm : ContDiff ℝ ∞ (fun w => P_diff w + P_in s w) := hPdiff_sm.add (hPin_props s hs').1
    have hP12_per : Periodic2 (fun w => P_diff w + P_in s w) := fun x y =>
      ⟨by simp [(hPdiff_per x y).1, ((hPin_props s hs').2.1 x y).1],
       by simp [(hPdiff_per x y).2, ((hPin_props s hs').2.1 x y).2]⟩
    rw [hu_eq', hθ_eq,
      velOf_add (contDiff_const.add (hPcut_sm.add hP12_sm))
        (fun x y => ⟨by simp [(hPcut_per x y).1, (hP12_per x y).1],
                     by simp [(hPcut_per x y).2, (hP12_per x y).2]⟩) (hgrem_sm s hs') (hgrem_per s hs'),
      velOf_add contDiff_const (fun _ _ => ⟨rfl, rfl⟩) (hPcut_sm.add hP12_sm)
        (fun x y => ⟨by simp [(hPcut_per x y).1, (hP12_per x y).1],
                     by simp [(hPcut_per x y).2, (hP12_per x y).2]⟩),
      velOf_const c₀, velOf_add hPcut_sm hPcut_per hP12_sm hP12_per,
      velOf_add hPdiff_sm hPdiff_per (hPin_props s hs').1 (hPin_props s hs').2.1]
    simp only [Pi.zero_apply, zero_add]; abel
  rw [hsplit_u]
  have htay : ‖velOf P_cut z - mulP (D.M s) z‖ ≤ lv.delta D.F s / Ds ^ 2 := by
    have h1 := h.taylor s hs' z hcont2.2.1; rwa [← hDs_eq] at h1
  have hdiff_bd : ‖velOf P_diff z‖ ≤ Ck / lv.delta D.F s ^ 2 * exp (-√M) := by
    have hz_cell : z ∈ cell := by
      have h1 := abs_le.mp hcont2.2.2.1; have h2 := abs_le.mp hcont2.2.2.2
      exact ⟨⟨by linarith only [h1.1, pi_gt_three], by linarith only [h1.2, pi_gt_three]⟩,
             ⟨by linarith only [h2.1, pi_gt_three], by linarith only [h2.2, pi_gt_three]⟩⟩
    have hPdiff_z0 : P_diff z = 0 := by
      have hcut0 : cutoffAt ϱ (D.rstar s) z = 0 := cutoffAt_zero_of_elen_le ϱ hr_pos hr1 hcont2.1.le
      have hφ1 : φ_in s z = 1 := by
        have hz' : z ∈ lv.OmegaPhys D.F s (Ds - Ds / 4) := by convert hz_om34 using 2; ring
        exact rectCutoff_eq_one lv hDs4_pos hBpos hz'
      dsimp only [P_diff, P_rem]
      dsimp only [φ_in] at hφ1
      rw [(hPin_props s hs').2.2 z hz_cell, hcut0, hφ1]; ring
    obtain ⟨hIv_c, huv_c⟩ := Repr.velKernel_repr_centered hPdiff_sm hPdiff_per
      (velOf_spec hPdiff_sm hPdiff_per) z
    have hcell_neg : Neg.neg ⁻¹' cell = cell := by
      ext ⟨a, b⟩; simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hmp := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
    have hIv : IntegrableOn (fun y => P_diff (z - y) • velKernel y) cell := by
      have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
        (f := fun y => (P_diff (z + y) - P_diff z) • velKernel (-y)) (s := cell)).mpr hIv_c
      rw [hcell_neg] at h1
      exact h1.congr_fun (fun y _ => by simp [sub_eq_add_neg, hPdiff_z0]) Repr.isCompact_cell.measurableSet
    have huv : velOf P_diff z = ∫ y in cell, P_diff (z - y) • velKernel y := by
      rw [huv_c]
      have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
        (fun y => (P_diff (z + y) - P_diff z) • velKernel (-y)) cell
      rw [hcell_neg] at h1
      simpa [sub_eq_add_neg, hPdiff_z0] using h1.symm
    have hsupp_y : ∀ y ∈ cell, P_diff (z - y) ≠ 0 →
        z - y ∈ disk (D.rstar s) ∧ lv.delta D.F s ≤ ‖y‖ ∧ |P_diff (z - y)| ≤ |D.Pf s (z - y)| := by
      intro y hy hne
      let w0 : ℝ × ℝ := (wrap (z - y).1, wrap (z - y).2)
      have hw0_cell : w0 ∈ cell := ⟨abs_le.mp (abs_wrap_le_pi _), abs_le.mp (abs_wrap_le_pi _)⟩
      have hshift : P_diff (z - y) = P_diff w0 := by
        have h1 : ∀ (k : ℤ) (a b : ℝ), P_diff (a + 2 * π * k, b) = P_diff (a, b) := by
          intro k a b
          induction k with
          | zero => simp
          | succ n ih =>
            have hstep : a + 2 * π * (((n : ℤ) + 1 : ℤ) : ℝ) = (a + 2 * π * (n : ℝ)) + 2 * π := by push_cast; ring
            rw [hstep, (hPdiff_per _ _).1]; exact ih
          | pred n ih =>
            have hstep : (a + 2 * π * (((-(n : ℤ) - 1 : ℤ) : ℝ))) + 2 * π = a + 2 * π * (-(n : ℤ) : ℝ) := by push_cast; ring
            rw [← (hPdiff_per _ _).1, hstep]; exact ih
        have h2 : ∀ (k : ℤ) (a b : ℝ), P_diff (a, b + 2 * π * k) = P_diff (a, b) := by
          intro k a b
          induction k with
          | zero => simp
          | succ n ih =>
            have hstep : b + 2 * π * (((n : ℤ) + 1 : ℤ) : ℝ) = (b + 2 * π * (n : ℝ)) + 2 * π := by push_cast; ring
            rw [hstep, (hPdiff_per _ _).2]; exact ih
          | pred n ih =>
            have hstep : (b + 2 * π * (((-(n : ℤ) - 1 : ℤ) : ℝ))) + 2 * π = b + 2 * π * (-(n : ℤ) : ℝ) := by push_cast; ring
            rw [← (hPdiff_per _ _).2, hstep]; exact ih
        have heq1 : (z - y).1 = wrap (z - y).1 + 2 * π * (round ((z - y).1 / (2 * π)) : ℤ) := by unfold wrap; ring
        have heq2 : (z - y).2 = wrap (z - y).2 + 2 * π * (round ((z - y).2 / (2 * π)) : ℤ) := by unfold wrap; ring
        conv_lhs => rw [show z - y = ((z - y).1, (z - y).2) from rfl, heq1, heq2]
        rw [h1, h2]
      have hw0_disk : w0 ∈ disk (D.rstar s) := by
        by_contra hnot
        have hc1 : cutoffAt ϱ (D.rstar s) w0 = 1 := cutoffAt_one_of_not_mem_disk ϱ hr_pos hr1 hw0_cell hnot
        have hφ0 : φ_in s w0 = 0 := by
          refine rectCutoff_eq_zero lv hDs4_pos hBpos fun hmem => hnot ?_
          have hmem2 : w0 ∈ lv.OmegaPhys D.F s (2 * lv.Dstar) := by
            rw [← hDs_eq]; exact ⟨lt_of_lt_of_le hmem.1 (mul_le_mul_of_nonneg_right (by linarith only [hDs_pos]) hBpos.le),
              lt_of_lt_of_le hmem.2 (by linarith only [hDs_pos])⟩
          have hlt := (omega_2Dstar_contained h hs hs' hmem2).1
          change elen w0 < D.rstar s; linarith only [hlt, hr_pos]
        have h0 : P_diff w0 = 0 := by
          dsimp only [P_diff, P_rem]
          dsimp only [φ_in] at hφ0
          rw [(hPin_props s hs').2.2 w0 hw0_cell, hc1, hφ0]; ring
        exact hne (hshift.trans h0)
      have hw0_sqr1 : |w0.1| ≤ 1 ∧ |w0.2| ≤ 1 := by
        have h1 : |w0.1| ≤ elen w0 := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs w0.1, sq_nonneg w0.2])
        have h2 : |w0.2| ≤ elen w0 := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs w0.2, sq_nonneg w0.1])
        have hlt : elen w0 < D.rstar s := hw0_disk
        exact ⟨by linarith only [h1, hlt, hr1], by linarith only [h2, hlt, hr1]⟩
      have hzy_eq : z - y = w0 := by
        have hwrap_id : ∀ {a b : ℝ}, |a| ≤ 1 / 2 → |b| ≤ π → |wrap (a - b)| ≤ 1 → a - b = wrap (a - b) := by
          intro a b ha hb hwa
          have hab : |a - b| ≤ 1 / 2 + π := (abs_sub a b).trans (by linarith only [ha, hb])
          by_contra hne'
          have hk_ne : round ((a - b) / (2 * π)) ≠ 0 := fun hk0 =>
            hne' (by unfold wrap; rw [hk0]; simp)
          have hk1 : (1 : ℝ) ≤ |(round ((a - b) / (2 * π)) : ℝ)| := by
            have : (1 : ℤ) ≤ |round ((a - b) / (2 * π))| := Int.one_le_abs hk_ne
            exact_mod_cast this
          have htri : 2 * π * |(round ((a - b) / (2 * π)) : ℝ)| - |a - b| ≤ |wrap (a - b)| := by
            have h1 : wrap (a - b) = (a - b) - 2 * π * (round ((a - b) / (2 * π)) : ℝ) := rfl
            rw [h1, abs_sub_comm (a - b)]
            have h2 := abs_sub_abs_le_abs_sub (2 * π * (round ((a - b) / (2 * π)) : ℝ)) (a - b)
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h2
            exact h2
          nlinarith only [htri, hab, hk1, hwa, pi_gt_three]
        exact Prod.ext
          (hwrap_id hcont2.2.2.1 (abs_le.mpr hy.1) hw0_sqr1.1)
          (hwrap_id hcont2.2.2.2 (abs_le.mpr hy.2) hw0_sqr1.2)
      have hzy_disk : z - y ∈ disk (D.rstar s) := by rwa [hzy_eq]
      have hzy_not34 : z - y ∉ lv.OmegaPhys D.F s (3 * Ds / 4) := by
        intro hmem
        have hmem2 : z - y ∈ lv.OmegaPhys D.F s (2 * lv.Dstar) := by
          rw [← hDs_eq]
          exact ⟨lt_of_lt_of_le hmem.1 (mul_le_mul_of_nonneg_right (by linarith only [hDs_pos]) hBpos.le),
                 lt_of_lt_of_le hmem.2 (by linarith only [hDs_pos])⟩
        have hc0 : cutoffAt ϱ (D.rstar s) (z - y) = 0 :=
          cutoffAt_zero_of_elen_le ϱ hr_pos hr1 (omega_2Dstar_contained h hs hs' hmem2).1.le
        have hφ1 : φ_in s (z - y) = 1 := by
          have hz' : z - y ∈ lv.OmegaPhys D.F s (Ds - Ds / 4) := by convert hmem using 2; ring
          exact rectCutoff_eq_one lv hDs4_pos hBpos hz'
        have hzy_cell : z - y ∈ cell := by rw [hzy_eq]; exact hw0_cell
        have h0 : P_diff (z - y) = 0 := by
          dsimp only [P_diff, P_rem]
          dsimp only [φ_in] at hφ1
          rw [(hPin_props s hs').2.2 (z - y) hzy_cell, hc0, hφ1]; ring
        exact hne h0
      have hsep : lv.delta D.F s ≤ ‖y‖ := by
        simp only [Level.OmegaPhys, Level.OmegaXY, mem_ofPred_eq, not_and_or, not_lt] at hzy_not34
        have hlin : lv.chartInv D.F s y = lv.chartInv D.F s z - lv.chartInv D.F s (z - y) := by
          have : y = z - (z - y) := by abel
          conv_lhs => rw [this]
          rw [← chartInvCLM_apply, ← chartInvCLM_apply, ← chartInvCLM_apply, map_sub]
        have hdiff_ge : Ds / 2 ≤ elen (lv.chartInv D.F s y) := by
          rw [hlin]
          rcases hzy_not34 with hX' | hY'
          · have hXz : |(lv.chartInv D.F s z).1| ≤ Ds / 4 := by
              linarith only [hz_in, abs_nonneg (lv.chartInv D.F s z).2, hD75_le_Ds4]
            have hXzB : |(lv.chartInv D.F s z).1| ≤ (Ds / 4) * lv.Bstar D.F s :=
              hXz.trans (le_mul_of_one_le_right (by positivity) hB1)
            have htri : |(lv.chartInv D.F s (z - y)).1| - |(lv.chartInv D.F s z).1| ≤
                |(lv.chartInv D.F s z).1 - (lv.chartInv D.F s (z - y)).1| := by
              rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
            have hB2 : Ds / 2 ≤ (Ds / 2) * lv.Bstar D.F s := le_mul_of_one_le_right (by positivity) hB1
            have h1 : Ds / 2 ≤ |(lv.chartInv D.F s z).1 - (lv.chartInv D.F s (z - y)).1| := by
              linarith only [hXzB, hX', htri, hB2,
                show (3 * Ds / 4) * lv.Bstar D.F s - (Ds / 4) * lv.Bstar D.F s = (Ds / 2) * lv.Bstar D.F s by ring]
            exact h1.trans (by
              rw [elen]; simp only [Prod.fst_sub]
              refine Real.le_sqrt_of_sq_le ?_
              nlinarith only [sq_abs ((lv.chartInv D.F s z).1 - (lv.chartInv D.F s (z - y)).1),
                sq_nonneg ((lv.chartInv D.F s z - lv.chartInv D.F s (z - y)).2)])
          · have hYz : |(lv.chartInv D.F s z).2| ≤ Ds / 4 := by
              linarith only [hz_in, abs_nonneg (lv.chartInv D.F s z).1, hD75_le_Ds4]
            have htri : |(lv.chartInv D.F s (z - y)).2| - |(lv.chartInv D.F s z).2| ≤
                |(lv.chartInv D.F s z).2 - (lv.chartInv D.F s (z - y)).2| := by
              rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
            have h1 : Ds / 2 ≤ |(lv.chartInv D.F s z).2 - (lv.chartInv D.F s (z - y)).2| := by
              linarith only [hYz, hY', htri]
            exact h1.trans (by
              rw [elen]; simp only [Prod.snd_sub]
              refine Real.le_sqrt_of_sq_le ?_
              nlinarith only [sq_abs ((lv.chartInv D.F s z).2 - (lv.chartInv D.F s (z - y)).2),
                sq_nonneg ((lv.chartInv D.F s z - lv.chartInv D.F s (z - y)).1)])
        have helen_y : lv.delta D.F s * (Ds / 2) ≤ elen y := by
          have heq := elen_chartInv lv hpos hδ y
          have h1 : elen y = lv.delta D.F s * elen (lv.chartInv D.F s y) := by
            rw [heq]; field_simp [hδ.ne']
          rw [h1]; exact mul_le_mul_of_nonneg_left hdiff_ge hδ.le
        have hDs_ge4 : 4 ≤ Ds := by
          have h1 : (4 : ℝ) ≤ M ^ 50 := le_trans (by linarith only [hM_ge16])
            (le_self_pow₀ (by linarith only [hM_ge16]) (by norm_num : 50 ≠ 0))
          have h2 : 4 ≤ D50 := le_trans h1 hM50_D50
          nlinarith only [h2, hD50_sq]
        have h2n := KernelAux.elen_le y
        nlinarith only [helen_y, h2n, hδ, hDs_ge4]
      have hPdiff_le : |P_diff (z - y)| ≤ |D.Pf s (z - y)| := by
        have hzy_cell : z - y ∈ cell := by rw [hzy_eq]; exact hw0_cell
        dsimp only [P_diff, P_rem]
        rw [(hPin_props s hs').2.2 (z - y) hzy_cell, ← sub_mul, abs_mul]
        have hcr := cutoffAt_range ϱ (D.rstar s) (z - y)
        have hφr := rectCutoff_range lv D.F Ds (Ds / 4) s (z - y)
        have hfac : |1 - cutoffAt ϱ (D.rstar s) (z - y) - φ_in s (z - y)| ≤ 1 :=
          abs_le.mpr ⟨by linarith only [hcr.2, hφr.2], by linarith only [hcr.1, hφr.1]⟩
        calc |1 - cutoffAt ϱ (D.rstar s) (z - y) - φ_in s (z - y)| * |D.Pf s (z - y)|
            ≤ 1 * |D.Pf s (z - y)| := mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
          _ = |D.Pf s (z - y)| := one_mul _
      exact ⟨hzy_disk, hsep, hPdiff_le⟩
    have hdisk_meas : MeasurableSet (disk (D.rstar s)) :=
      (isOpen_lt (continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2)))
        continuous_const).measurableSet
    have hdisk_cell : disk (D.rstar s) ⊆ cell := fun w hw => by
      have h1 : |w.1| ≤ elen w := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs w.1, sq_nonneg w.2])
      have h2 : |w.2| ≤ elen w := by rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs w.2, sq_nonneg w.1])
      have ha1 := abs_le.mp (le_trans h1 (le_trans (le_of_lt hw) hr1))
      have ha2 := abs_le.mp (le_trans h2 (le_trans (le_of_lt hw) hr1))
      exact ⟨⟨by linarith only [ha1.1, pi_gt_three], by linarith only [ha1.2, pi_gt_three]⟩,
             ⟨by linarith only [ha2.1, pi_gt_three], by linarith only [ha2.2, pi_gt_three]⟩⟩
    let g_dom : ℝ × ℝ → ℝ := fun y =>
      (disk (D.rstar s)).indicator (fun z' => (Ck / lv.delta D.F s ^ 2) * |D.Pf s z'|) (z - y)
    have hI_disk : IntegrableOn (fun z' => (Ck / lv.delta D.F s ^ 2) * |D.Pf s z'|) (disk (D.rstar s)) :=
      ((hPs_sm.continuous.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set
        hdisk_cell).const_mul _
    have hI_all : Integrable (fun z' => (disk (D.rstar s)).indicator
        (fun u => (Ck / lv.delta D.F s ^ 2) * |D.Pf s u|) z') :=
      (integrable_indicator_iff hdisk_meas).mpr hI_disk
    have hg_dom_int : IntegrableOn g_dom cell := (hI_all.comp_sub_left z).integrableOn
    have hnorm_le : ‖velOf P_diff z‖ ≤ ∫ y in cell, g_dom y := by
      rw [huv]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hIv.norm hg_dom_int Repr.isCompact_cell.measurableSet fun y hy => ?_
      by_cases h0 : P_diff (z - y) = 0
      · rw [h0, zero_smul, norm_zero]
        dsimp only [g_dom]
        by_cases hm : z - y ∈ disk (D.rstar s)
        · rw [Set.indicator_of_mem hm]; positivity
        · rw [Set.indicator_of_notMem hm]
      · obtain ⟨hzd, hsep, hPdl⟩ := hsupp_y y hy h0
        rw [norm_smul, Real.norm_eq_abs]
        dsimp only [g_dom]; rw [Set.indicator_of_mem hzd]
        have hy0 : y ≠ 0 := fun h' => by rw [h', norm_zero] at hsep; linarith only [hsep, hδ]
        have hvk : ‖velKernel y‖ ≤ Ck / lv.delta D.F s ^ 2 :=
          (hvk_bd y hy hy0).trans (div_le_div_of_nonneg_left (zero_le_one.trans hCk1) (sq_pos_of_pos hδ)
            (sq_le_sq' (by linarith only [hδ, norm_nonneg y]) hsep))
        calc |P_diff (z - y)| * ‖velKernel y‖
            ≤ |D.Pf s (z - y)| * (Ck / lv.delta D.F s ^ 2) :=
              mul_le_mul hPdl hvk (norm_nonneg _) (abs_nonneg _)
          _ = (Ck / lv.delta D.F s ^ 2) * |D.Pf s (z - y)| := mul_comm _ _
    have hg_dom_le : ∫ y in cell, g_dom y ≤ (Ck / lv.delta D.F s ^ 2) * ∫ z' in disk (D.rstar s), |D.Pf s z'| := by
      have hmono : ∫ y in cell, g_dom y ≤ ∫ y, g_dom y :=
        setIntegral_le_integral (hI_all.comp_sub_left z) (Filter.Eventually.of_forall fun y => by
          dsimp only [g_dom]
          by_cases hm : z - y ∈ disk (D.rstar s)
          · rw [Set.indicator_of_mem hm]; positivity
          · rw [Set.indicator_of_notMem hm]; exact le_rfl)
      have hsub_eq : ∫ y, g_dom y = ∫ z', (disk (D.rstar s)).indicator
          (fun u => (Ck / lv.delta D.F s ^ 2) * |D.Pf s u|) z' :=
        MeasureTheory.integral_sub_left_eq_self _ volume z
      rw [hsub_eq, integral_indicator hdisk_meas, integral_const_mul] at hmono
      exact hmono
    have hmass := h.mass s hs'
    rw [← hM_eq] at hmass
    exact hnorm_le.trans (hg_dom_le.trans (mul_le_mul_of_nonneg_left hmass (by positivity)))
  have helen_sum : elen ((velOf P_cut z - mulP (D.M s) z) + velOf P_diff z) ≤
      2 * (lv.delta D.F s / Ds ^ 2 + Ck / lv.delta D.F s ^ 2 * exp (-√M)) := by
    have h1 := KernelAux.elen_le ((velOf P_cut z - mulP (D.M s) z) + velOf P_diff z)
    have h2 := norm_add_le (velOf P_cut z - mulP (D.M s) z) (velOf P_diff z)
    linarith only [h1, h2, htay, hdiff_bd]
  have hdiv_le : elen ((velOf P_cut z - mulP (D.M s) z) + velOf P_diff z) / lv.delta D.F s ≤
      2 / Ds ^ 2 + 2 * Ck / δmin ^ 3 * exp (-√M) := by
    rw [div_le_iff₀ hδ]
    have hδ3 : δmin ^ 3 ≤ lv.delta D.F s ^ 3 := pow_le_pow_left₀ hδmin_pos.le hdb.1 3
    have hinv2 : Ck / lv.delta D.F s ^ 2 ≤ Ck / δmin ^ 3 * lv.delta D.F s := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hδ) (pow_pos hδmin_pos 3)]
      have h2 : Ck * δmin ^ 3 ≤ Ck * lv.delta D.F s ^ 3 := mul_le_mul_of_nonneg_left hδ3 (zero_le_one.trans hCk1)
      linarith only [h2, show Ck * lv.delta D.F s * lv.delta D.F s ^ 2 = Ck * lv.delta D.F s ^ 3 by ring]
    have hmul : (2 / Ds ^ 2 + 2 * Ck / δmin ^ 3 * exp (-√M)) * lv.delta D.F s =
        2 * (lv.delta D.F s / Ds ^ 2 + (Ck / δmin ^ 3 * lv.delta D.F s) * exp (-√M)) := by ring
    rw [hmul]
    have h3 := mul_le_mul_of_nonneg_right hinv2 (exp_pos (-√M)).le
    linarith only [helen_sum, h3]
  have h2T : 0 < 2 * lv.T := mul_pos two_pos hs.T_pos
  have h1_half : 2 / Ds ^ 2 ≤ 1 / (2 * lv.T) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hDs_pos) h2T]
    have hT_M : lv.T ≤ M := le_trans hs.T_le_Q hQ_le_M
    have h4M_Ds : 4 * M ≤ Ds ^ 2 := by
      have hM_D50 : M ≤ D50 := le_trans (le_self_pow₀ (by linarith only [hM_ge16]) (by norm_num : 50 ≠ 0)) hM50_D50
      have h4_D50 : 4 ≤ D50 := by linarith only [hM_ge16, hM_D50]
      have h4M_Ds1 : 4 * M ≤ Ds := by rw [← hD50_sq, sq]; exact mul_le_mul h4_D50 hM_D50 hM_pos.le hD50_pos.le
      have hDs1 : 1 ≤ Ds := by linarith only [hM_ge16, h4M_Ds1]
      nlinarith only [h4M_Ds1, hDs1]
    linarith only [hT_M, h4M_Ds]
  have h2_half : 2 * Ck / δmin ^ 3 * exp (-√M) ≤ 1 / (2 * lv.T) := by
    have hδinv3 : (δmin ^ 3)⁻¹ ≤ exp (√M / 10) := by
      have heq : (δmin ^ 3)⁻¹ = exp (3 * ((K.C + 2) * lv.l)) := by
        dsimp only [δmin]
        rw [← Real.exp_natCast_mul 3 (-(K.C + 2) * lv.l), ← exp_neg]
        congr 1; push_cast; ring
      rw [heq]; exact exp_le_exp.mpr (by nlinarith only [hl_sqrtM, K.c_pos, K.c_le_C, hs.l_gt_one])
    have h4TCk : 4 * lv.T * Ck ≤ exp (√M / 10) := by
      have h1 : 4 * lv.T * Ck ≤ lv.Q ^ 2 := by
        have h4Ck_Q : 4 * Ck ≤ lv.Q := by linarith only [h16Ck_Q, hCk1]
        have hmul := mul_le_mul hs.T_le_Q h4Ck_Q (by positivity) hQ_pos.le
        linarith only [hmul, show 4 * lv.T * Ck = lv.T * (4 * Ck) by ring, show lv.Q * lv.Q = lv.Q ^ 2 by ring]
      have h2 : lv.Q ^ 2 ≤ exp (√M / 10) := by
        have hQ6_sqrt : lv.Q ^ 6 ≤ √M := by
          rw [hM_eq, sqrt_calM_eq_Q_pow lv hQ_pos.le]
          have hle : (6 : ℕ) ≤ 5000 := by decide
          generalize (5000 : ℕ) = N at hle ⊢
          exact pow_le_pow_right₀ hQ1 hle
        have hQ4_10 : 10 ≤ lv.Q ^ 4 := by
          have : (16 : ℝ) ^ 4 ≤ lv.Q ^ 4 := pow_le_pow_left₀ (by norm_num) hQ_ge16 4
          linarith only [this, show (16 : ℝ) ^ 4 = 65536 by norm_num]
        have hQ2_10 : lv.Q ^ 2 ≤ √M / 10 := by
          have hpow : lv.Q ^ 6 = lv.Q ^ 4 * lv.Q ^ 2 := by ring
          nlinarith only [hQ4_10, hQ6_sqrt, hpow, sq_nonneg lv.Q]
        linarith only [hQ2_10, Real.add_one_le_exp (√M / 10)]
      exact h1.trans h2
    have hmul : (2 * Ck / δmin ^ 3 * exp (-√M)) * (2 * lv.T) ≤ 1 := by
      have hrew : (2 * Ck / δmin ^ 3 * exp (-√M)) * (2 * lv.T) =
          (4 * lv.T * Ck) * (δmin ^ 3)⁻¹ * exp (-√M) := by ring
      rw [hrew]
      have ha : (4 * lv.T * Ck) * (δmin ^ 3)⁻¹ ≤ exp (√M / 10) * exp (√M / 10) :=
        mul_le_mul h4TCk hδinv3 (by positivity) (exp_pos _).le
      calc (4 * lv.T * Ck) * (δmin ^ 3)⁻¹ * exp (-√M)
          ≤ exp (√M / 10) * exp (√M / 10) * exp (-√M) := mul_le_mul_of_nonneg_right ha (exp_pos _).le
        _ = exp (√M / 10 + √M / 10 + -√M) := by rw [← exp_add, ← exp_add]
        _ ≤ exp 0 := exp_le_exp.mpr (by linarith only [sqrt_nonneg M])
        _ = 1 := exp_zero
    rwa [le_div_iff₀ h2T]
  have hsum_half : 1 / (2 * lv.T) + 1 / (2 * lv.T) = 1 / lv.T := by
    field_simp [hs.T_pos.ne']; ring
  linarith only [hdiv_le, h1_half, h2_half, hsum_half]

/-- Helper for `confine_bound`: any trajectory ending in `{|X|+|Y| ≤ D^{50}, |Y| ≥ M^5}` with
`I1 z < M^4` and `I2 z < 1` stays in `{|X|+|Y| ≤ D^{75}}` back to time `0`, hence `D.q t z = 0`. -/
private lemma confine_good_zero {ϱ : GevreyBump} {K : OldConsts} {τ γ cε Cp : ℝ}
    {lv : Level} {D : ThreeData} (h : ThreeHyp ϱ K τ γ cε Cp lv D) (hs : BasicScales K lv)
    (hHp_nn : 0 ≤ lv.Hp)
    {M D50 D75 : ℝ} (hD75_eq : D75 = lv.D ^ 75)
    (hQ_ge16 : 16 ≤ lv.Q) (hQ_le_M : lv.Q ≤ M) (hQ6_le_M : lv.Q ^ 6 ≤ M)
    (hM5_D : M ^ 5 ≤ lv.D) (hM50_D50 : M ^ 50 ≤ D50) (hD50_D75 : D50 * lv.D ^ 25 = D75)
    (h2KC_Q : 2 * K.C ≤ lv.Q) (hwLD200 : lv.w * lv.L * lv.D ^ 200 ≤ 1)
    (hD50_pos : 0 < D50)
    (hu_sm : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => D.u q.1 q.2) (Icc 0 lv.T ×ˢ univ))
    (hu_per : ∀ s ∈ Icc 0 lv.T, Periodic2 (D.u s))
    {v1 v2 : ℝ → ℝ × ℝ → ℝ × ℝ} {t : ℝ} (ht : t ∈ Icc 0 lv.T) (ht_pos : 0 < t)
    (hf1_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
      elen (v1 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) (Icc 0 t ×ˢ cell))
    (hf2_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
      elen (v2 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) (Icc 0 t ×ˢ cell))
    (hδ_cont : ContinuousOn (fun s => lv.delta D.F s) (Icc 0 lv.T))
    (herr_bd : ∀ s ∈ Icc 0 lv.T, ∀ z : ℝ × ℝ,
      |(lv.chartInv D.F s z).1| + |(lv.chartInv D.F s z).2| ≤ D75 →
      elen (D.u s z - mulP (D.M s) z - v1 s z - v2 s z) / lv.delta D.F s ≤ 1 / lv.T)
    {z : ℝ × ℝ} (hz : z ∈ cell ∧ |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2| ≤ D50 ∧
      M ^ 5 ≤ |(lv.chartInv D.F t z).2|)
    (hI1_lt : ∫ s in (0 : ℝ)..t, elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s < M ^ 4)
    (hI2_lt : ∫ s in (0 : ℝ)..t, elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s < 1) :
    D.q t z = 0 := by
  have hQ_pos : 0 < lv.Q := by linarith only [hQ_ge16]
  have hQ1 : 1 ≤ lv.Q := by linarith only [hQ_ge16]
  have hM_ge16 : 16 ≤ M := le_trans hQ_ge16 hQ_le_M
  have hM_pos : 0 < M := by linarith only [hM_ge16]
  have hD_pos : 0 < lv.D := by linarith only [hs.D_ge_two]
  have hD1 : 1 ≤ lv.D := by linarith only [hs.D_ge_two]
  have hsub0t : Icc 0 t ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht.2
  have hF_cont : ∀ i j, ContinuousOn (fun s => D.F s i j) (Icc 0 lv.T) :=
    fun i j s hs' => (h.old.flow.entry hs' i j).continuousWithinAt
  have hg_c : ContinuousOn (fun u => Frame.g D.F u) (Icc 0 lv.T) :=
    (((hF_cont 0 0).pow 2).add ((hF_cont 1 0).pow 2)).sqrt
  let γ : ℝ → ℝ × ℝ := fun s => backFlow D.u t s z
  let XY : ℝ → ℝ × ℝ := fun s => lv.chartInv D.F s (γ s)
  have hγ_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt γ (D.u s (γ s)) (Icc 0 t) s := fun s hs' =>
    backFlow_hasDerivWithinAt hu_sm hu_per ht ht_pos z hs'
  have hXY_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt XY
        (2 * Frame.chi D.M D.F s * (XY s).1 + Frame.bStar D.M D.F s * (XY s).2 +
          (lv.chartInv D.F s (D.u s (γ s) - mulP (D.M s) (γ s))).1,
         (lv.chartInv D.F s (D.u s (γ s) - mulP (D.M s) (γ s))).2) (Icc 0 t) s := by
    intro s hs'
    have hγ' : HasDerivWithinAt γ (mulP (D.M s) (γ s) + (D.u s (γ s) - mulP (D.M s) (γ s))) (Icc 0 t) s := by
      convert hγ_deriv s hs' using 1; abel
    exact hasDerivWithinAt_chartInv_comp lv h.old.flow h.old.trace hs.w_pos.ne' hsub0t hs' hγ'
  have hXY_cont : ContinuousOn XY (Icc 0 t) := fun s hs' => (hXY_deriv s hs').continuousWithinAt
  have hstay_est : ∀ s0 ∈ Icc 0 t, (∀ u ∈ Icc s0 t, |(XY u).1| + |(XY u).2| ≤ D75) →
      (∀ u ∈ Icc s0 t, |(XY u).2 - (XY t).2| ≤ M ^ 4 + 2) ∧ |(XY s0).1| + |(XY s0).2| < D75 := by
    intro s0 hs0 hall
    have hsub_s0t : Icc s0 t ⊆ Icc 0 t := Icc_subset_Icc_left hs0.1
    let R_int : ℝ → ℝ := fun u =>
      elen (v1 u (γ u)) / lv.delta D.F u + elen (v2 u (γ u)) / lv.delta D.F u + 1 / lv.T
    have hR_cont : ContinuousOn R_int (Icc 0 t) :=
      ((hf1_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, hz.1⟩).add
        (hf2_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, hz.1⟩)).add
        continuousOn_const
    have hR_nn : ∀ u ∈ Icc 0 t, 0 ≤ R_int u := fun u hu => by
      have hδ := lv_delta_pos h.old hs.w_pos (hsub0t hu)
      have h1 : 0 ≤ elen (v1 u (γ u)) / lv.delta D.F u := div_nonneg (elen_nonneg _) hδ.le
      have h2 : 0 ≤ elen (v2 u (γ u)) / lv.delta D.F u := div_nonneg (elen_nonneg _) hδ.le
      have h3 : 0 ≤ 1 / lv.T := div_nonneg zero_le_one hs.T_pos.le
      linarith only [h1, h2, h3]
    have hR_tot : ∀ u ∈ Icc s0 t, ∫ r in u..t, R_int r ≤ M ^ 4 + 2 := by
      intro u hu
      have h0u : 0 ≤ u := hs0.1.trans hu.1
      have hut : u ≤ t := hu.2
      have hle_0t : ∫ r in u..t, R_int r ≤ ∫ r in (0 : ℝ)..t, R_int r := by
        have hI0u : 0 ≤ ∫ r in (0 : ℝ)..u, R_int r :=
          intervalIntegral.integral_nonneg h0u fun r hr => hR_nn r ⟨hr.1, hr.2.trans hut⟩
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          ((hR_cont.mono (Icc_subset_Icc_right hut)).intervalIntegrable_of_Icc (μ := volume) h0u)
          ((hR_cont.mono (Icc_subset_Icc_left h0u)).intervalIntegrable_of_Icc (μ := volume) hut)
        linarith only [hI0u, hadd]
      have hI1_int : IntervalIntegrable (fun r => elen (v1 r (γ r)) / lv.delta D.F r) volume 0 t :=
        (hf1_cont.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨hr, hz.1⟩).intervalIntegrable_of_Icc ht_pos.le
      have hI2_int : IntervalIntegrable (fun r => elen (v2 r (γ r)) / lv.delta D.F r) volume 0 t :=
        (hf2_cont.comp (continuousOn_id.prodMk continuousOn_const) fun r hr => ⟨hr, hz.1⟩).intervalIntegrable_of_Icc ht_pos.le
      have hsplit_R : ∫ r in (0 : ℝ)..t, R_int r =
          (∫ r in (0 : ℝ)..t, elen (v1 r (γ r)) / lv.delta D.F r) +
          (∫ r in (0 : ℝ)..t, elen (v2 r (γ r)) / lv.delta D.F r) + t / lv.T := by
        dsimp only [R_int]
        rw [intervalIntegral.integral_add (hI1_int.add hI2_int) intervalIntegrable_const,
          intervalIntegral.integral_add hI1_int hI2_int, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
      have htT : t / lv.T ≤ 1 := (div_le_one hs.T_pos).mpr ht.2
      linarith only [hle_0t, hsplit_R, hI1_lt, hI2_lt, htT]
    have hrem_le : ∀ u ∈ Icc s0 t, elen (lv.chartInv D.F u (D.u u (γ u) - mulP (D.M u) (γ u))) ≤ R_int u := by
      intro u hu
      have huI : u ∈ Icc 0 lv.T := hsub0t (hsub_s0t hu)
      have hpos := lv_pos h.old huI
      have hδ := lv_delta_pos h.old hs.w_pos huI
      rw [elen_chartInv lv hpos hδ]
      have hdec : D.u u (γ u) - mulP (D.M u) (γ u) =
          v1 u (γ u) + v2 u (γ u) + (D.u u (γ u) - mulP (D.M u) (γ u) - v1 u (γ u) - v2 u (γ u)) := by abel
      rw [hdec]
      have helen_add : ∀ a b : ℝ × ℝ, elen (a + b) ≤ elen a + elen b := fun a b => by
        have ha := elen_nonneg a; have hb := elen_nonneg b
        have hsq : elen (a + b) ^ 2 ≤ (elen a + elen b) ^ 2 := by
          rw [elen, elen, elen, Real.sq_sqrt (by positivity)]
          have h1 : Real.sqrt (a.1 ^ 2 + a.2 ^ 2) ^ 2 = a.1 ^ 2 + a.2 ^ 2 := Real.sq_sqrt (by positivity)
          have h2 : Real.sqrt (b.1 ^ 2 + b.2 ^ 2) ^ 2 = b.1 ^ 2 + b.2 ^ 2 := Real.sq_sqrt (by positivity)
          have hcs : a.1 * b.1 + a.2 * b.2 ≤ Real.sqrt (a.1 ^ 2 + a.2 ^ 2) * Real.sqrt (b.1 ^ 2 + b.2 ^ 2) := by
            have hcs2 : (a.1 * b.1 + a.2 * b.2) ^ 2 ≤ (a.1 ^ 2 + a.2 ^ 2) * (b.1 ^ 2 + b.2 ^ 2) := by
              nlinarith only [sq_nonneg (a.1 * b.2 - a.2 * b.1)]
            rw [← Real.sqrt_mul (by positivity)]
            exact le_trans (le_abs_self _) (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs2)
          simp only [Prod.fst_add, Prod.snd_add]
          nlinarith only [h1, h2, hcs]
        exact le_of_sq_le_sq hsq (by linarith only [ha, hb])
      have htri := (helen_add (v1 u (γ u) + v2 u (γ u))
          (D.u u (γ u) - mulP (D.M u) (γ u) - v1 u (γ u) - v2 u (γ u))).trans
        (add_le_add (helen_add (v1 u (γ u)) (v2 u (γ u))) le_rfl)
      have herr := herr_bd u huI (γ u) (hall u hu)
      have hdiv : (elen (v1 u (γ u)) + elen (v2 u (γ u)) +
          elen (D.u u (γ u) - mulP (D.M u) (γ u) - v1 u (γ u) - v2 u (γ u))) / lv.delta D.F u =
          elen (v1 u (γ u)) / lv.delta D.F u + elen (v2 u (γ u)) / lv.delta D.F u +
          elen (D.u u (γ u) - mulP (D.M u) (γ u) - v1 u (γ u) - v2 u (γ u)) / lv.delta D.F u := by ring
      rw [← div_eq_inv_mul]
      calc elen (v1 u (γ u) + v2 u (γ u) + (D.u u (γ u) - mulP (D.M u) (γ u) - v1 u (γ u) - v2 u (γ u))) / lv.delta D.F u
          ≤ (elen (v1 u (γ u)) + elen (v2 u (γ u)) +
              elen (D.u u (γ u) - mulP (D.M u) (γ u) - v1 u (γ u) - v2 u (γ u))) / lv.delta D.F u :=
            div_le_div_of_nonneg_right htri hδ.le
        _ ≤ R_int u := by rw [hdiv]; dsimp only [R_int]; linarith only [herr]
    let r_vec : ℝ → ℝ × ℝ := fun u => lv.chartInv D.F u (D.u u (γ u) - mulP (D.M u) (γ u))
    have hr_vec_cont : ContinuousOn r_vec (Icc 0 t) := by
      have hO_cont : ContinuousOn (fun u => Frame.O D.F u) (Icc 0 lv.T) := by
        refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
        fin_cases i <;> fin_cases j <;> simp only [Frame.O, Frame.e, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        · exact (hF_cont 0 0).div hg_c fun u hu => (lv_g_pos h.old hu).ne'
        · exact ((hF_cont 1 0).div hg_c fun u hu => (lv_g_pos h.old hu).ne').neg
        · exact (hF_cont 1 0).div hg_c fun u hu => (lv_g_pos h.old hu).ne'
        · exact (hF_cont 0 0).div hg_c fun u hu => (lv_g_pos h.old hu).ne'
      have hv_diff_c : ContinuousOn (fun u => D.u u (γ u) - mulP (D.M u) (γ u)) (Icc 0 t) := by
        have hγ_c : ContinuousOn γ (Icc 0 t) := fun u hu => (hγ_deriv u hu).continuousWithinAt
        have hu_c : ContinuousOn (fun u => D.u u (γ u)) (Icc 0 t) :=
          hu_sm.continuousOn.comp (continuousOn_id.prodMk hγ_c) fun u hu => ⟨hsub0t hu, mem_univ _⟩
        have hM_c : ContinuousOn (fun u => mulP (D.M u) (γ u)) (Icc 0 t) := by
          have hMe : ∀ i j, ContinuousOn (fun u => D.M u i j) (Icc 0 t) := fun i j =>
            ((continuous_apply j : Continuous (fun v : Fin 2 → ℝ => v j)).comp
              (continuous_apply i : Continuous (fun A : Mat2 => A i))).comp_continuousOn (h.old.cont.mono hsub0t)
          exact (((hMe 0 0).mul hγ_c.fst).add ((hMe 0 1).mul hγ_c.snd)).prodMk
            (((hMe 1 0).mul hγ_c.fst).add ((hMe 1 1).mul hγ_c.snd))
        exact hu_c.sub hM_c
      have hOt_c : ∀ i j, ContinuousOn (fun u => (Frame.O D.F u).transpose i j) (Icc 0 t) := fun i j =>
        ((continuous_apply i : Continuous (fun v : Fin 2 → ℝ => v i)).comp
          (continuous_apply j : Continuous (fun A : Mat2 => A j))).comp_continuousOn (hO_cont.mono hsub0t)
      have hmul_c : ContinuousOn (fun u => mulP (Frame.O D.F u).transpose (D.u u (γ u) - mulP (D.M u) (γ u))) (Icc 0 t) :=
        (((hOt_c 0 0).mul hv_diff_c.fst).add ((hOt_c 0 1).mul hv_diff_c.snd)).prodMk
          (((hOt_c 1 0).mul hv_diff_c.fst).add ((hOt_c 1 1).mul hv_diff_c.snd))
      exact ((hδ_cont.mono hsub0t).inv₀ fun u hu => (lv_delta_pos h.old hs.w_pos (hsub0t hu)).ne').smul hmul_c
    have hY_bd : ∀ u ∈ Icc s0 t, |(XY u).2 - (XY t).2| ≤ M ^ 4 + 2 := by
      intro u hu
      have hftc : ∫ r in u..t, (r_vec r).2 = (XY t).2 - (XY u).2 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2
          (hXY_cont.snd.mono (Icc_subset_Icc_left (hs0.1.trans hu.1)))
          (fun r hr =>
            have hXY_at := (hXY_deriv r ⟨hs0.1.trans (hu.1.trans hr.1.le), hr.2.le⟩).hasDerivAt
              (Icc_mem_nhds (lt_of_le_of_lt (hs0.1.trans hu.1) hr.1) hr.2)
            by simpa [r_vec, Function.comp_def] using
              (hasFDerivAt_snd (𝕜 := ℝ) (p := XY r)).comp_hasDerivAt r hXY_at)
          ((hr_vec_cont.snd.mono (Icc_subset_Icc_left (hs0.1.trans hu.1))).intervalIntegrable_of_Icc hu.2)
      have habs : |(XY u).2 - (XY t).2| = |∫ r in u..t, (r_vec r).2| := by rw [hftc, abs_sub_comm]
      rw [habs]
      have hle1 : |∫ r in u..t, (r_vec r).2| ≤ ∫ r in u..t, R_int r := by
        calc |∫ r in u..t, (r_vec r).2| = ‖∫ r in u..t, (r_vec r).2‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ r in u..t, ‖(r_vec r).2‖ := intervalIntegral.norm_integral_le_integral_norm hu.2
          _ ≤ ∫ r in u..t, R_int r :=
              intervalIntegral.integral_mono_on hu.2
                ((hr_vec_cont.snd.norm.mono (Icc_subset_Icc_left (hs0.1.trans hu.1))).intervalIntegrable_of_Icc hu.2)
                ((hR_cont.mono (Icc_subset_Icc_left (hs0.1.trans hu.1))).intervalIntegrable_of_Icc hu.2)
                fun r hr => by
                  rw [Real.norm_eq_abs]
                  have h1 : |(r_vec r).2| ≤ elen (r_vec r) := by
                    rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs (r_vec r).2, sq_nonneg (r_vec r).1])
                  exact h1.trans (hrem_le r ⟨hu.1.trans hr.1, hr.2⟩)
      exact hle1.trans (hR_tot u hu)
    have hX_s0_bd : |(XY s0).1| + |(XY s0).2| < D75 := by
      have hXYt_le : |(XY t).1| + |(XY t).2| ≤ D50 := by
        have hγt : γ t = z := backFlow_self D.u hu_sm hu_per ht z
        dsimp only [XY]; rw [hγt]; exact hz.2.1
      have hXt_le : |(XY t).1| ≤ D50 := by linarith only [hXYt_le, abs_nonneg (XY t).2]
      have hYt_le : |(XY t).2| ≤ D50 := by linarith only [hXYt_le, abs_nonneg (XY t).1]
      have hM4_D50 : M ^ 4 + 2 ≤ D50 := by
        have hM5 : M ^ 5 = M * M ^ 4 := by ring
        have h5 : M ^ 5 ≤ M ^ 50 := pow_le_pow_right₀ (by linarith only [hM_ge16]) (by norm_num)
        have hM4_ge1 : 1 ≤ M ^ 4 := one_le_pow₀ (by linarith only [hM_ge16])
        have : M ^ 4 + 2 ≤ M ^ 50 := by nlinarith only [hM_ge16, hM5, h5, hM4_ge1]
        exact this.trans hM50_D50
      have hY_all : ∀ u ∈ Icc s0 t, |(XY u).2| ≤ 2 * D50 := by
        intro u hu
        have h1 := hY_bd u hu
        have htri : |(XY u).2| - |(XY t).2| ≤ |(XY u).2 - (XY t).2| := abs_sub_abs_le_abs_sub _ _
        linarith only [h1, htri, hYt_le, hM4_D50]
      let F_int : ℝ → ℝ := fun u => (Frame.g D.F u)⁻¹ ^ 2 * (Frame.bStar D.M D.F u * (XY u).2 + (r_vec u).1)
      have hbStar_c : ContinuousOn (fun u => Frame.bStar D.M D.F u) (Icc 0 lv.T) := by
        have hc0 : ContinuousOn (fun u => D.F u 0 0 / Frame.g D.F u) (Icc 0 lv.T) :=
          (hF_cont 0 0).div hg_c fun u hu => (lv_g_pos h.old hu).ne'
        have hc1 : ContinuousOn (fun u => D.F u 1 0 / Frame.g D.F u) (Icc 0 lv.T) :=
          (hF_cont 1 0).div hg_c fun u hu => (lv_g_pos h.old hu).ne'
        have hMe : ∀ i j, ContinuousOn (fun u => D.M u i j) (Icc 0 lv.T) := fun i j =>
          ((continuous_apply j : Continuous (fun v : Fin 2 → ℝ => v j)).comp
            (continuous_apply i : Continuous (fun A : Mat2 => A i))).comp_continuousOn h.old.cont
        have heq : EqOn (fun u => Frame.bStar D.M D.F u)
            (fun u =>
              let c := D.F u 0 0 / Frame.g D.F u
              let s := D.F u 1 0 / Frame.g D.F u
              c * (D.M u 0 0 * (-s) + D.M u 0 1 * c) + s * (D.M u 1 0 * (-s) + D.M u 1 1 * c) +
              ((-s) * (D.M u 0 0 * c + D.M u 0 1 * s) + c * (D.M u 1 0 * c + D.M u 1 1 * s)))
            (Icc 0 lv.T) := by
          intro u _
          unfold Frame.bStar Frame.ePerp Frame.e
          simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, div_eq_inv_mul]
        refine ContinuousOn.congr ?_ heq
        exact ((hc0.mul (((hMe 0 0).mul hc1.neg).add ((hMe 0 1).mul hc0))).add
          (hc1.mul (((hMe 1 0).mul hc1.neg).add ((hMe 1 1).mul hc0)))).add
          ((hc1.neg.mul (((hMe 0 0).mul hc0).add ((hMe 0 1).mul hc1))).add
            (hc0.mul (((hMe 1 0).mul hc0).add ((hMe 1 1).mul hc1))))
      have hF_int_c : ContinuousOn F_int (Icc 0 t) :=
        (((hg_c.mono hsub0t).inv₀ fun u hu => (lv_g_pos h.old (hsub0t hu)).ne').pow 2).mul
          (((hbStar_c.mono hsub0t).mul hXY_cont.snd).add hr_vec_cont.fst)
      have hg_inv2_X_c : ContinuousOn (fun u => (Frame.g D.F u)⁻¹ ^ 2 * (XY u).1) (Icc 0 t) :=
        (((hg_c.mono hsub0t).inv₀ fun u hu => (lv_g_pos h.old (hsub0t hu)).ne').pow 2).mul hXY_cont.fst
      have hftc_X : ∫ r in s0..t, F_int r =
          (Frame.g D.F t)⁻¹ ^ 2 * (XY t).1 - (Frame.g D.F s0)⁻¹ ^ 2 * (XY s0).1 :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0.2
          (hg_inv2_X_c.mono hsub_s0t)
          (fun r hr => by
            have hrI : r ∈ Icc 0 t := ⟨hs0.1.trans hr.1.le, hr.2.le⟩
            have hγ' : HasDerivWithinAt γ (mulP (D.M r) (γ r) + (D.u r (γ r) - mulP (D.M r) (γ r))) (Icc 0 t) r := by
              convert hγ_deriv r hrI using 1; abel
            exact (hasDerivWithinAt_inv_g_sq_mul_X lv h.old.flow h.old.trace hs.w_pos.ne' hsub0t hrI hγ').hasDerivAt
              (Icc_mem_nhds (lt_of_le_of_lt hs0.1 hr.1) hr.2))
          ((hF_int_c.mono hsub_s0t).intervalIntegrable_of_Icc hs0.2)
      have hgs0_pos : 0 < Frame.g D.F s0 := lv_g_pos h.old (hsub0t hs0)
      have hgs0_sq_pos : 0 < (Frame.g D.F s0) ^ 2 := sq_pos_of_pos hgs0_pos
      have hX_eq : (XY s0).1 = (Frame.g D.F s0 / Frame.g D.F t) ^ 2 * (XY t).1 -
          (Frame.g D.F s0) ^ 2 * ∫ r in s0..t, F_int r := by
        have h1 := congrArg (fun v => (Frame.g D.F s0) ^ 2 * v) hftc_X
        have hinv_s0 : (Frame.g D.F s0) ^ 2 * ((Frame.g D.F s0)⁻¹ ^ 2 * (XY s0).1) = (XY s0).1 := by
          field_simp [hgs0_pos.ne']
        have hinv_t : (Frame.g D.F s0) ^ 2 * ((Frame.g D.F t)⁻¹ ^ 2 * (XY t).1) =
            (Frame.g D.F s0 / Frame.g D.F t) ^ 2 * (XY t).1 := by
          field_simp [(lv_g_pos h.old ht).ne']
        linarith only [h1, hinv_s0, hinv_t,
          show (Frame.g D.F s0) ^ 2 * ((Frame.g D.F t)⁻¹ ^ 2 * (XY t).1 - (Frame.g D.F s0)⁻¹ ^ 2 * (XY s0).1) =
            (Frame.g D.F s0) ^ 2 * ((Frame.g D.F t)⁻¹ ^ 2 * (XY t).1) -
            (Frame.g D.F s0) ^ 2 * ((Frame.g D.F s0)⁻¹ ^ 2 * (XY s0).1) by ring]
      have hrat_t : (Frame.g D.F s0 / Frame.g D.F t) ^ 2 ≤ lv.L ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hgs0_pos.le (lv_g_pos h.old ht).le)
          (h.old.ratio s0 t hs0.1 hs0.2 ht.2) 2
      have hterm1 : |(Frame.g D.F s0 / Frame.g D.F t) ^ 2 * (XY t).1| ≤ lv.L ^ 2 * D50 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul hrat_t hXt_le (abs_nonneg _) (sq_nonneg lv.L)
      have hKC0 : 0 ≤ 2 * K.C * lv.Hp := by
        have hKC := lt_of_lt_of_le K.c_pos K.c_le_C; positivity
      have hterm2 : (Frame.g D.F s0) ^ 2 * |∫ r in s0..t, F_int r| ≤
          lv.L ^ 2 * (lv.T * (2 * K.C * lv.Hp) * (2 * D50) + (M ^ 4 + 2)) := by
        have hInt_bd : |∫ r in s0..t, F_int r| ≤
            (Frame.g D.F s0)⁻¹ ^ 2 * lv.L ^ 2 *
              ∫ r in s0..t, (2 * K.C * lv.Hp * (2 * D50) + R_int r) := by
          rw [← intervalIntegral.integral_const_mul]
          calc |∫ r in s0..t, F_int r| = ‖∫ r in s0..t, F_int r‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ r in s0..t, ‖F_int r‖ := intervalIntegral.norm_integral_le_integral_norm hs0.2
            _ ≤ ∫ r in s0..t, (Frame.g D.F s0)⁻¹ ^ 2 * lv.L ^ 2 * (2 * K.C * lv.Hp * (2 * D50) + R_int r) := by
                refine intervalIntegral.integral_mono_on hs0.2
                  ((hF_int_c.norm.mono hsub_s0t).intervalIntegrable_of_Icc hs0.2)
                  (((continuousOn_const.add (hR_cont.mono hsub_s0t)).const_mul _).intervalIntegrable_of_Icc hs0.2)
                  fun r hr => ?_
                rw [Real.norm_eq_abs]; dsimp only [F_int]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
                have hrI : r ∈ Icc 0 lv.T := hsub0t (hsub_s0t hr)
                have hgr_pos : 0 < Frame.g D.F r := lv_g_pos h.old hrI
                have hrat_r : (Frame.g D.F r)⁻¹ ^ 2 ≤ (Frame.g D.F s0)⁻¹ ^ 2 * lv.L ^ 2 := by
                  have h1 : Frame.g D.F s0 / Frame.g D.F r ≤ lv.L :=
                    h.old.ratio s0 r hs0.1 hr.1 (hr.2.trans ht.2)
                  have h2 : (Frame.g D.F s0 / Frame.g D.F r) ^ 2 ≤ lv.L ^ 2 :=
                    pow_le_pow_left₀ (div_nonneg hgs0_pos.le hgr_pos.le) h1 2
                  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg (Frame.g D.F s0)⁻¹)
                  have hrew : (Frame.g D.F s0)⁻¹ ^ 2 * (Frame.g D.F s0 / Frame.g D.F r) ^ 2 = (Frame.g D.F r)⁻¹ ^ 2 := by
                    field_simp [hgs0_pos.ne', hgr_pos.ne']
                  rwa [hrew] at h3
                have hbS : |Frame.bStar D.M D.F r| ≤ 2 * K.C * lv.Hp :=
                  (Frame.abs_bStar_le D.M (lv_pos h.old hrI)).trans (by linarith only [h.old.bound r hrI])
                have hYr : |(XY r).2| ≤ 2 * D50 := hY_all r hr
                have hr1 : |(r_vec r).1| ≤ R_int r := by
                  have h1 : |(r_vec r).1| ≤ elen (r_vec r) := by
                    rw [elen]; exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs (r_vec r).1, sq_nonneg (r_vec r).2])
                  exact h1.trans (hrem_le r hr)
                have hinner : |Frame.bStar D.M D.F r * (XY r).2 + (r_vec r).1| ≤
                    2 * K.C * lv.Hp * (2 * D50) + R_int r := by
                  refine (abs_add_le _ _).trans (add_le_add ?_ hr1)
                  rw [abs_mul]; exact mul_le_mul hbS hYr (abs_nonneg _) hKC0
                exact mul_le_mul hrat_r hinner (abs_nonneg _) (by positivity)
        have hmul := mul_le_mul_of_nonneg_left hInt_bd hgs0_sq_pos.le
        have hcancel : (Frame.g D.F s0) ^ 2 * ((Frame.g D.F s0)⁻¹ ^ 2 * lv.L ^ 2 *
            ∫ r in s0..t, (2 * K.C * lv.Hp * (2 * D50) + R_int r)) =
            lv.L ^ 2 * ∫ r in s0..t, (2 * K.C * lv.Hp * (2 * D50) + R_int r) := by
          field_simp [hgs0_pos.ne']
        rw [hcancel] at hmul
        have hsplit_I : ∫ r in s0..t, (2 * K.C * lv.Hp * (2 * D50) + R_int r) ≤
            lv.T * (2 * K.C * lv.Hp) * (2 * D50) + (M ^ 4 + 2) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const ((hR_cont.mono hsub_s0t).intervalIntegrable_of_Icc hs0.2),
            intervalIntegral.integral_const, smul_eq_mul]
          have hts0 : t - s0 ≤ lv.T := by linarith only [hs0.1, ht.2]
          have h1 : (t - s0) * (2 * K.C * lv.Hp * (2 * D50)) ≤ lv.T * (2 * K.C * lv.Hp) * (2 * D50) := by
            have := mul_le_mul_of_nonneg_right hts0 (mul_nonneg hKC0 (by positivity : (0 : ℝ) ≤ 2 * D50))
            linarith only [this, show lv.T * (2 * K.C * lv.Hp * (2 * D50)) = lv.T * (2 * K.C * lv.Hp) * (2 * D50) by ring]
          have h2 := hR_tot s0 ⟨le_rfl, hs0.2⟩
          linarith only [h1, h2]
        exact hmul.trans (mul_le_mul_of_nonneg_left hsplit_I (sq_nonneg lv.L))
      have hXs0 : |(XY s0).1| ≤ lv.L ^ 2 * D50 +
          lv.L ^ 2 * (lv.T * (2 * K.C * lv.Hp) * (2 * D50) + (M ^ 4 + 2)) := by
        rw [hX_eq]
        refine (abs_sub _ _).trans (add_le_add hterm1 ?_)
        rw [abs_mul, abs_of_nonneg hgs0_sq_pos.le]; exact hterm2
      have hYs0 : |(XY s0).2| ≤ 2 * D50 := hY_all s0 ⟨le_rfl, hs0.2⟩
      have hL2_le_D : lv.L ^ 2 ≤ lv.D := by
        have h1 : lv.L ^ 2 ≤ lv.Q ^ 2 := pow_le_pow_left₀ (by linarith only [hs.L_gt_one]) hs.L_le_Q 2
        have h2 : lv.Q ^ 2 ≤ lv.Q ^ 6 := pow_le_pow_right₀ hQ1 (by norm_num)
        have h3 : M ≤ lv.D := le_trans (le_self_pow₀ (by linarith only [hM_ge16]) (by norm_num : 5 ≠ 0)) hM5_D
        exact le_trans h1 (le_trans h2 (le_trans hQ6_le_M h3))
      have hcoeff_le_D : lv.L ^ 2 * (lv.T * (2 * K.C * lv.Hp)) ≤ lv.D := by
        have hprod : lv.L ^ 2 * (lv.T * (2 * K.C * lv.Hp)) ≤ lv.Q ^ 7 := by
          have hL2 : lv.L ^ 2 ≤ lv.Q ^ 2 := pow_le_pow_left₀ (by linarith only [hs.L_gt_one]) hs.L_le_Q 2
          have h2K : 2 * K.C * lv.Hp ≤ lv.Q * lv.Q ^ 3 :=
            mul_le_mul h2KC_Q hs.Hp_le_Q3 hHp_nn hQ_pos.le
          have hT2K : lv.T * (2 * K.C * lv.Hp) ≤ lv.Q * (lv.Q * lv.Q ^ 3) :=
            mul_le_mul hs.T_le_Q h2K hKC0 hQ_pos.le
          have htot := mul_le_mul hL2 hT2K (mul_nonneg hs.T_pos.le hKC0) (sq_nonneg lv.Q)
          linarith only [htot, show lv.Q ^ 2 * (lv.Q * (lv.Q * lv.Q ^ 3)) = lv.Q ^ 7 by ring]
        have hQ7_M2 : lv.Q ^ 7 ≤ M ^ 2 := by
          have h1 : lv.Q ^ 7 = lv.Q ^ 6 * lv.Q := by ring
          rw [h1]
          have := mul_le_mul hQ6_le_M hQ_le_M hQ_pos.le hM_pos.le
          linarith only [this, show M * M = M ^ 2 by ring]
        have hM2_D : M ^ 2 ≤ lv.D := le_trans (pow_le_pow_right₀ (by linarith only [hM_ge16]) (by norm_num : 2 ≤ 5)) hM5_D
        exact le_trans hprod (le_trans hQ7_M2 hM2_D)
      have hXs0_4D : |(XY s0).1| ≤ 4 * lv.D * D50 := by
        have h1 : lv.L ^ 2 * D50 ≤ lv.D * D50 := mul_le_mul_of_nonneg_right hL2_le_D hD50_pos.le
        have h2 : lv.L ^ 2 * (lv.T * (2 * K.C * lv.Hp) * (2 * D50)) ≤ lv.D * (2 * D50) := by
          have hrew : lv.L ^ 2 * (lv.T * (2 * K.C * lv.Hp) * (2 * D50)) =
              (lv.L ^ 2 * (lv.T * (2 * K.C * lv.Hp))) * (2 * D50) := by ring
          rw [hrew]; exact mul_le_mul_of_nonneg_right hcoeff_le_D (by positivity)
        have h3 : lv.L ^ 2 * (M ^ 4 + 2) ≤ lv.D * D50 :=
          mul_le_mul hL2_le_D hM4_D50 (by positivity) hD_pos.le
        have hexp : lv.L ^ 2 * (lv.T * (2 * K.C * lv.Hp) * (2 * D50) + (M ^ 4 + 2)) =
            lv.L ^ 2 * (lv.T * (2 * K.C * lv.Hp) * (2 * D50)) + lv.L ^ 2 * (M ^ 4 + 2) := by ring
        linarith only [hXs0, h1, h2, h3, hexp]
      have hD25_big : 4 * lv.D + 2 < lv.D ^ 25 := by
        have hD3 : 8 * lv.D ≤ lv.D ^ 4 := by
          have h4 : 8 ≤ lv.D ^ 3 := by
            have : (2 : ℝ) ^ 3 ≤ lv.D ^ 3 := pow_le_pow_left₀ (by norm_num) hs.D_ge_two 3
            linarith only [this, show (2 : ℝ) ^ 3 = 8 by norm_num]
          have hmul := mul_le_mul_of_nonneg_right h4 hD_pos.le
          linarith only [hmul, show lv.D ^ 3 * lv.D = lv.D ^ 4 by ring]
        have hD25 : lv.D ^ 4 ≤ lv.D ^ 25 := pow_le_pow_right₀ hD1 (by norm_num)
        linarith only [hs.D_ge_two, hD3, hD25]
      have hsum_lt : (4 * lv.D + 2) * D50 < lv.D ^ 25 * D50 :=
        mul_lt_mul_of_pos_right hD25_big hD50_pos
      linarith only [hXs0_4D, hYs0, hsum_lt, hD50_D75, show lv.D ^ 25 * D50 = D50 * lv.D ^ 25 by ring]
    exact ⟨hY_bd, hX_s0_bd⟩
  have hall_in : ∀ u ∈ Icc 0 t, |(XY u).1| + |(XY u).2| ≤ D75 := by
    by_contra hnot; push Not at hnot
    obtain ⟨u0, hu0, hgt⟩ := hnot
    let E : Set ℝ := {s ∈ Icc 0 t | D75 ≤ |(XY s).1| + |(XY s).2|}
    have hE_ne : E.Nonempty := ⟨u0, hu0, hgt.le⟩
    have hE_bdd : BddAbove E := ⟨t, fun s hs' => hs'.1.2⟩
    have hE_closed : IsClosed E :=
      (hXY_cont.fst.abs.add hXY_cont.snd.abs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let s0 : ℝ := sSup E
    have hs0_mem : s0 ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
    have hall_s0 : ∀ u ∈ Icc s0 t, |(XY u).1| + |(XY u).2| ≤ D75 := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · have hs0_lt_t : s0 < t := by
          rcases eq_or_lt_of_le hs0_mem.1.2 with heq | hlt'
          · exfalso
            have hγt : γ t = z := backFlow_self D.u hu_sm hu_per ht z
            have hD50_lt : D50 < D75 := by
              have h2 : 2 ≤ lv.D ^ 25 := le_trans hs.D_ge_two (le_self_pow₀ hD1 (by norm_num : 25 ≠ 0))
              nlinarith only [h2, hD50_pos, hD50_D75]
            have hXYt : |(XY t).1| + |(XY t).2| ≤ D50 := by dsimp only [XY]; rw [hγt]; exact hz.2.1
            have hs0_ge := hs0_mem.2; rw [heq] at hs0_ge
            linarith only [hs0_ge, hXYt, hD50_lt]
          · exact hlt'
        have hright : ∀ u' ∈ Ioo s0 t, |(XY u').1| + |(XY u').2| ≤ D75 := by
          intro u' hu'; by_contra hgt'; push Not at hgt'
          have hle := le_csSup hE_bdd ⟨⟨hs0_mem.1.1.trans hu'.1.le, hu'.2.le⟩, hgt'.le⟩
          linarith only [hu'.1, hle]
        have hne_bot : (𝓝[Ioo s0 t] s0).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsGT hs0_lt_t]; exact nhdsGT_neBot s0
        have htend' : Tendsto (fun s => |(XY s).1| + |(XY s).2|) (𝓝[Ioo s0 t] s0)
            (𝓝 (|(XY s0).1| + |(XY s0).2|)) :=
          ((hXY_cont.fst.abs.add hXY_cont.snd.abs) s0 hs0_mem.1).mono_left
            (nhdsWithin_mono s0 fun s hs' => ⟨hs0_mem.1.1.trans hs'.1.le, hs'.2.le⟩)
        exact le_of_tendsto htend' (eventually_nhdsWithin_of_forall hright)
      · by_contra hgt'; push Not at hgt'
        have hle := le_csSup hE_bdd ⟨⟨hs0_mem.1.1.trans hu.1, hu.2⟩, hgt'.le⟩
        linarith only [hlt, hle]
    have hbad := (hstay_est s0 hs0_mem.1 hall_s0).2
    linarith only [hs0_mem.2, hbad]
  have hY0_diff := (hstay_est 0 ⟨le_rfl, ht_pos.le⟩ hall_in).1 0 ⟨le_rfl, ht_pos.le⟩
  have hγt : γ t = z := backFlow_self D.u hu_sm hu_per ht z
  have hYt_ge : M ^ 5 ≤ |(XY t).2| := by dsimp only [XY]; rw [hγt]; exact hz.2.2
  have hY0_ge3 : 3 ≤ |(XY 0).2| := by
    have htri : |(XY t).2| - |(XY 0).2| ≤ |(XY 0).2 - (XY t).2| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    have hM5_big : M ^ 4 + 5 ≤ M ^ 5 := by
      have hM4_ge : 16 ≤ M ^ 4 := le_trans hM_ge16 (le_self_pow₀ (by linarith only [hM_ge16]) (by norm_num : 4 ≠ 0))
      have hM5 : M ^ 5 = M * M ^ 4 := by ring
      nlinarith only [hM_ge16, hM4_ge, hM5]
    linarith only [hY0_diff, hYt_ge, htri, hM5_big]
  have hF0 : D.F 0 = 1 := h.old.flow.init
  have hg0 : Frame.g D.F 0 = 1 := by unfold Frame.g; rw [hF0]; simp
  have hO0 : Frame.O D.F 0 = 1 := by
    unfold Frame.O Frame.e; rw [hF0, hg0]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hδ0 : lv.delta D.F 0 = lv.w := by unfold Level.delta; rw [hg0, div_one]
  have hγ0_eq : γ 0 = (lv.w * (XY 0).1, lv.w * (XY 0).2) := by
    have h0I : (0 : ℝ) ∈ Icc 0 lv.T := ⟨le_rfl, hs.T_pos.le⟩
    have hc := chart_chartInv lv (lv_pos h.old h0I) (lv_delta_pos h.old hs.w_pos h0I).ne' (γ 0)
    conv_lhs => rw [← hc]
    dsimp only [XY]; unfold Level.chart mulP; rw [hδ0, hO0]; ext <;> simp
  have hγ0_sum : |(XY 0).1| + |(XY 0).2| ≤ D75 := hall_in 0 ⟨le_rfl, ht_pos.le⟩
  have hwD75 : lv.w * D75 ≤ 1 := by
    have hD75_200 : D75 ≤ lv.D ^ 200 := by
      rw [hD75_eq]
      have hle : (75 : ℕ) ≤ 200 := by decide
      generalize (75 : ℕ) = A at hle ⊢
      generalize (200 : ℕ) = B at hle ⊢
      exact pow_le_pow_right₀ hD1 hle
    have hD200_nn : 0 ≤ lv.D ^ 200 := by generalize (200 : ℕ) = N; exact pow_nonneg hD_pos.le N
    have h1 : lv.w * D75 ≤ lv.w * lv.L * lv.D ^ 200 := by
      have hL1 : 1 ≤ lv.L := hs.L_gt_one.le
      have h2 : lv.w * D75 ≤ lv.w * lv.D ^ 200 := mul_le_mul_of_nonneg_left hD75_200 hs.w_pos.le
      have h3 : lv.w * lv.D ^ 200 ≤ lv.w * lv.L * lv.D ^ 200 := by
        have ha := mul_le_mul_of_nonneg_left hL1 hs.w_pos.le
        have hb := mul_le_mul_of_nonneg_right ha hD200_nn
        linarith only [hb, show lv.w * 1 * lv.D ^ 200 = lv.w * lv.D ^ 200 by ring]
      exact h2.trans h3
    exact h1.trans hwLD200
  have hγ0_1 : |(γ 0).1| ≤ π := by
    rw [hγ0_eq, abs_mul, abs_of_pos hs.w_pos]
    have hX0 : |(XY 0).1| ≤ D75 := by linarith only [hγ0_sum, abs_nonneg (XY 0).2]
    have h1 := (mul_le_mul_of_nonneg_left hX0 hs.w_pos.le).trans hwD75
    linarith only [h1, pi_gt_three]
  have hγ0_2 : |(γ 0).2| ≤ π := by
    rw [hγ0_eq, abs_mul, abs_of_pos hs.w_pos]
    have hY0 : |(XY 0).2| ≤ D75 := by linarith only [hγ0_sum, abs_nonneg (XY 0).1]
    have h1 := (mul_le_mul_of_nonneg_left hY0 hs.w_pos.le).trans hwD75
    linarith only [h1, pi_gt_three]
  have hγ0_2_ge : 3 * lv.w ≤ |(γ 0).2| := by
    rw [hγ0_eq, abs_mul, abs_of_pos hs.w_pos]; nlinarith only [hY0_ge3, hs.w_pos]
  have hq0_zero : D.q 0 (γ 0) = 0 := h.initq (γ 0) hγ0_1 hγ0_2 hγ0_2_ge
  exact (isTransported_comp_backFlow hu_sm hu_per h.tq ht ⟨le_rfl, ht_pos.le⟩ z).symm.trans hq0_zero

private lemma confine_final_arith {M Q C_CZ M_P δmin I1_int I2_int lhs : ℝ} {k : ℕ}
    (hM_ge16 : 16 ≤ M) (hQ_ge16 : 16 ≤ Q) (hCCZ_pos : 0 < C_CZ)
    (hk_ge_M2 : M ^ 2 ≤ (k : ℝ)) (hk_le_2M2 : (k : ℝ) ≤ 2 * M ^ 2)
    (hQ6_le_M : Q ^ 6 ≤ M) (hQ6_sqrt : Q ^ 6 ≤ √M)
    (h64C : 64 * C_CZ ≤ M) (h4MP : 4 * M_P ≤ Q)
    (hδinv2 : (δmin⁻¹) ^ 2 ≤ exp (√M / 10))
    (hmarkov : lhs ≤ ((M ^ 4) ^ k)⁻¹ * I1_int + I2_int)
    (hI1_pow_bd : I1_int ≤ 64 * (4 * C_CZ * (k : ℝ) * Q ^ 6) ^ k)
    (hI2_sq_bd : I2_int ≤ Q ^ 2 * (δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2))) :
    lhs ≤ exp (-M ^ (3 / 2 : ℝ)) := by
  have hM_pos : 0 < M := by linarith only [hM_ge16]
  have hQ_pos : 0 < Q := by linarith only [hQ_ge16]
  have hM32_le : M ^ (3 / 2 : ℝ) ≤ M ^ 2 / 2 := by
    have h1 : M ^ (1 / 2 : ℝ) = √M := (Real.sqrt_eq_rpow M).symm
    have h2 : 2 ≤ √M := by
      have : (2 : ℝ) ^ 2 ≤ M := by linarith only [hM_ge16]
      have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_sq (by norm_num)] at this
    have h3 : M ^ (3 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M ^ 2 := by
      rw [← Real.rpow_add hM_pos]; norm_num
    nlinarith only [h1, h2, h3, Real.rpow_nonneg hM_pos.le (3 / 2 : ℝ)]
  have hterm1_fin : ((M ^ 4) ^ k)⁻¹ * I1_int ≤ (1 / 2) * exp (-M ^ (3 / 2 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hI1_pow_bd (inv_nonneg.mpr (pow_nonneg (pow_nonneg hM_pos.le 4) k))
    have hrew : ((M ^ 4) ^ k)⁻¹ * (64 * (4 * C_CZ * (k : ℝ) * Q ^ 6) ^ k) =
        64 * (4 * C_CZ * (k : ℝ) * Q ^ 6 / M ^ 4) ^ k := by
      rw [div_pow, div_eq_inv_mul]; ring
    rw [hrew] at h1
    have hratio : 4 * C_CZ * (k : ℝ) * Q ^ 6 / M ^ 4 ≤ exp (-1) := by
      have hnum : 4 * C_CZ * (k : ℝ) * Q ^ 6 ≤ (1 / 8) * M ^ 4 := by
        have ha : 4 * C_CZ * (k : ℝ) ≤ 8 * C_CZ * M ^ 2 := by nlinarith only [hk_le_2M2, hCCZ_pos]
        have hb : 4 * C_CZ * (k : ℝ) * Q ^ 6 ≤ (8 * C_CZ * M ^ 2) * M :=
          mul_le_mul ha hQ6_le_M (pow_nonneg hQ_pos.le 6) (by positivity)
        have hc : (8 * C_CZ * M ^ 2) * M = (1 / 8) * (64 * C_CZ) * M ^ 3 := by ring
        have hd : (1 / 8) * (64 * C_CZ) * M ^ 3 ≤ (1 / 8) * M * M ^ 3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h64C (by norm_num : (0 : ℝ) ≤ 1 / 8))
            (pow_nonneg hM_pos.le 3)
        linarith only [hb, hc, hd, show (1 / 8 : ℝ) * M * M ^ 3 = (1 / 8) * M ^ 4 by ring]
      have hdiv : 4 * C_CZ * (k : ℝ) * Q ^ 6 / M ^ 4 ≤ 1 / 8 :=
        (div_le_iff₀ (pow_pos hM_pos 4)).mpr hnum
      have hexp1 : exp 1 ≤ 8 := by linarith only [Real.exp_one_lt_d9]
      have h18_exp : (1 / 8 : ℝ) ≤ exp (-1) := by
        rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos 1) hexp1
      exact hdiv.trans h18_exp
    have hpow_le : (4 * C_CZ * (k : ℝ) * Q ^ 6 / M ^ 4) ^ k ≤ exp (-M ^ 2) := by
      have hnonneg : 0 ≤ 4 * C_CZ * (k : ℝ) * Q ^ 6 / M ^ 4 := by positivity
      have h1' : (4 * C_CZ * (k : ℝ) * Q ^ 6 / M ^ 4) ^ k ≤ (exp (-1)) ^ k :=
        pow_le_pow_left₀ hnonneg hratio k
      have h2' : (exp (-1)) ^ k = exp (-(k : ℝ)) := by
        rw [← Real.exp_natCast_mul]; ring_nf
      have h3' : exp (-(k : ℝ)) ≤ exp (-M ^ 2) := exp_le_exp.mpr (by linarith only [hk_ge_M2])
      exact h1'.trans (h2'.trans_le h3')
    have h64_exp : 64 * exp (-M ^ 2) ≤ (1 / 2) * exp (-M ^ (3 / 2 : ℝ)) := by
      have h128 : (128 : ℝ) ≤ exp (M ^ 2 / 2) := by
        have hM2 : 128 ≤ M ^ 2 / 2 := by nlinarith only [hM_ge16]
        linarith only [hM2, Real.add_one_le_exp (M ^ 2 / 2)]
      have hmul : 128 * exp (-M ^ 2) ≤ exp (-M ^ (3 / 2 : ℝ)) := by
        calc 128 * exp (-M ^ 2) ≤ exp (M ^ 2 / 2) * exp (-M ^ 2) :=
              mul_le_mul_of_nonneg_right h128 (exp_pos _).le
          _ = exp (M ^ 2 / 2 + -M ^ 2) := (exp_add _ _).symm
          _ ≤ exp (-M ^ (3 / 2 : ℝ)) := exp_le_exp.mpr (by linarith only [hM32_le])
      linarith only [hmul]
    exact h1.trans ((mul_le_mul_of_nonneg_left hpow_le (by norm_num)).trans h64_exp)
  have hterm2_fin : I2_int ≤ (1 / 2) * exp (-M ^ (3 / 2 : ℝ)) := by
    refine hI2_sq_bd.trans ?_
    have h4Q2MP : 4 * Q ^ 2 * M_P ≤ exp (√M / 10) := by
      have h1 : 4 * Q ^ 2 * M_P ≤ Q ^ 3 := by
        have := mul_le_mul_of_nonneg_left h4MP (sq_nonneg Q)
        linarith only [this, show 4 * Q ^ 2 * M_P = Q ^ 2 * (4 * M_P) by ring,
          show Q ^ 2 * Q = Q ^ 3 by ring]
      have hQ3_10 : 10 ≤ Q ^ 3 := by
        have : (16 : ℝ) ^ 3 ≤ Q ^ 3 := pow_le_pow_left₀ (by norm_num) hQ_ge16 3
        linarith only [this, show (16 : ℝ) ^ 3 = 4096 by norm_num]
      have hQ3_le : Q ^ 3 ≤ √M / 10 := by
        have hpow : Q ^ 6 = Q ^ 3 * Q ^ 3 := by ring
        nlinarith only [hQ3_10, hQ6_sqrt, hpow, pow_nonneg hQ_pos.le 3]
      linarith only [h1, hQ3_le, Real.add_one_le_exp (√M / 10)]
    have hsqrt_le_M2 : √M ≤ M ^ 2 / 2 := by
      have h1 : √M ≤ M := by
        have hsq : M ≤ M ^ 2 := by nlinarith only [hM_ge16]
        have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq hM_pos.le] at this
      nlinarith only [h1, hM_ge16]
    have hmul : 2 * (Q ^ 2 * (δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2))) ≤ exp (-M ^ (3 / 2 : ℝ)) := by
      have hrew : 2 * (Q ^ 2 * (δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2))) =
          (4 * Q ^ 2 * M_P) * (δmin⁻¹) ^ 2 * exp (-M ^ 2) := by ring
      rw [hrew]
      have ha : (4 * Q ^ 2 * M_P) * (δmin⁻¹) ^ 2 ≤ exp (√M / 10) * exp (√M / 10) :=
        mul_le_mul h4Q2MP hδinv2 (sq_nonneg _) (exp_pos _).le
      calc (4 * Q ^ 2 * M_P) * (δmin⁻¹) ^ 2 * exp (-M ^ 2)
          ≤ exp (√M / 10) * exp (√M / 10) * exp (-M ^ 2) := mul_le_mul_of_nonneg_right ha (exp_pos _).le
        _ = exp (√M / 10 + √M / 10 + -M ^ 2) := by rw [← exp_add, ← exp_add]
        _ ≤ exp (-M ^ (3 / 2 : ℝ)) := exp_le_exp.mpr (by linarith only [hsqrt_le_M2, hM32_le, sqrt_nonneg M])
    linarith only [hmul]
  linarith only [hmarkov, hterm1_fin, hterm2_fin]

/-- Part A of Lemma 4.2: vertical confinement `(e:confine)` (`sqg.tex` lines 671–673, 684–700). -/
lemma confine_bound (ϱ : GevreyBump) (K : OldConsts) (τ γ cε Cp : ℝ)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hγ : 0 < γ) (hcε : 0 < cε) :
    ∀ᶠ L1 in atTop, ∀ j : ℕ, 2 ≤ j → ∀ D : ThreeData,
      ThreeHyp ϱ K τ γ cε Cp (level L1 j) D →
      ∀ t ∈ Icc 0 (level L1 j).T,
        let lv : Level := level L1 j
        let S : Set (ℝ × ℝ) :=
          {z ∈ cell | |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2| ≤ lv.D ^ 50 ∧
            lv.calM ^ 5 ≤ |(lv.chartInv D.F t z).2|}
        ∫ z in S, D.q t z ≤ exp (-lv.calM ^ (3 / 2 : ℝ)) := by
  obtain ⟨L0_sc, hL0_sc2, hL0_sc⟩ := exists_basicScales K
  obtain ⟨L0_om, hL0_om⟩ := Filter.eventually_atTop.mp (old_mass_proof ϱ K τ γ cε Cp hτ hτ1 hγ hcε)
  obtain ⟨Ck, hCk1, hvk_bd⟩ := velKernel_norm_le_cell
  obtain ⟨C_CZ0, hCZ0⟩ := velocity_Lp_bound
  let C_CZ : ℝ := max |C_CZ0| 1
  have hCCZ1 : 1 ≤ C_CZ := le_max_right _ _
  have hCCZ_pos : 0 < C_CZ := zero_lt_one.trans_le hCCZ1
  let M_P : ℝ := max Cp 1
  have hMP1 : 1 ≤ M_P := le_max_right _ _
  have hMP_pos : 0 < M_P := zero_lt_one.trans_le hMP1
  obtain ⟨C1, _C2, hC1, _hC2, hgrad⟩ := rectCutoff_grad_bounds
  -- Choose `B_const` dominating all fixed numerical factors (`C_CZ, Ck, M_P, K.C`):
  let B_const : ℝ := max (exp 4) (max (64 * C_CZ) (max (16 * M_P) (max (16 * Ck) (8 * K.C + 16))))
  have hB_ge : exp 4 ≤ B_const := le_max_left _ _
  have hB_pos : 0 < B_const := lt_of_lt_of_le (exp_pos 4) hB_ge
  let Q_req : ℝ := max 16 (max B_const (20 * |log B_const| + 40))
  have hQ_req_pos : 0 < Q_req := by positivity
  let L0 : ℝ := max L0_sc (max L0_om (max 2 (exp (√(max 0 (log Q_req)) + 1))))
  rw [Filter.eventually_atTop]
  refine ⟨L0, fun L1 hL1 j hj D h t ht => ?_⟩
  intro lv S
  have hL1_sc : L0_sc ≤ L1 := le_trans (le_max_left _ _) hL1
  have hL1_om : L0_om ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
  have hL1_2 : 2 ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL1
  have hs := hL0_sc L1 hL1_sc j hj
  have hom := hL0_om L1 hL1_om j hj D h
  -- Lower bound `lv.Q ≥ Q_req`:
  have hQ_ge_req : Q_req ≤ lv.Q := by
    have hL1_exp : exp (√(max 0 (log Q_req)) + 1) ≤ L1 :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL1
    have hL_ge_L1 : L1 ≤ lv.L := Params.L1_le_L L1 j (by linarith only [hL1_2]) (by omega)
    have hlogL : √(max 0 (log Q_req)) + 1 ≤ log lv.L := by
      have := Real.log_le_log (exp_pos _) (le_trans hL1_exp hL_ge_L1)
      rwa [Real.log_exp] at this
    have hlog_sq : log Q_req ≤ log lv.L ^ 2 := by
      have h1 : √(max 0 (log Q_req)) ≤ log lv.L := by linarith only [hlogL]
      have h2 : max 0 (log Q_req) ≤ log lv.L ^ 2 := by
        calc max 0 (log Q_req) = √(max 0 (log Q_req)) ^ 2 := (sq_sqrt (le_max_left _ _)).symm
          _ ≤ log lv.L ^ 2 := sq_le_sq' (by linarith only [sqrt_nonneg (max 0 (log Q_req)), h1]) h1
      exact le_trans (le_max_right _ _) h2
    calc Q_req = exp (log Q_req) := (Real.exp_log hQ_req_pos).symm
      _ ≤ exp (log lv.L ^ 2) := exp_le_exp.mpr hlog_sq
      _ = lv.Q := rfl
  have hQ_ge_B : B_const ≤ lv.Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ_ge_req
  have hQ_ge16 : 16 ≤ lv.Q := le_trans (le_max_left _ _) hQ_ge_req
  have hQ_pos : 0 < lv.Q := by linarith only [hQ_ge16]
  have hQ1 : 1 ≤ lv.Q := by linarith only [hQ_ge16]
  -- Extract opaque scale variables `M, D50, D75, Ds`!
  obtain ⟨M, D50, D75, Ds, hM_eq, hD50_eq, hD75_eq, hDs_eq,
    hH_pos, _hM2, hQ_le_M, hQ6_le_M, hM5_D, hM50_D50, hD50_sq, hD50_D75, hD75_Ds,
    hQ2_sqrtM, hl_sqrtM, _hRb_D2, _hd_eq, hwLD200⟩ := level_far_scales hL1_2 hj hs
  have hM_ge16 : 16 ≤ M := le_trans hQ_ge16 hQ_le_M
  have hM_pos : 0 < M := by linarith only [hM_ge16]
  have hD_pos : 0 < lv.D := by linarith only [hs.D_ge_two]
  have hD1 : 1 ≤ lv.D := by linarith only [hs.D_ge_two]
  have hD50_pos : 0 < D50 := lt_of_lt_of_le (pow_pos hM_pos 50) hM50_D50
  have hD75_pos : 0 < D75 := by rw [← hD50_D75]; exact mul_pos hD50_pos (pow_pos hD_pos 25)
  have hDs_pos : 0 < Ds := by rw [← hD50_sq]; exact sq_pos_of_pos hD50_pos
  have hsqrtM_ge_B : 20 * |log B_const| + 40 ≤ √M := by
    have h1 : 20 * |log B_const| + 40 ≤ lv.Q :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ_ge_req
    have h2 : lv.Q ≤ lv.Q ^ 2 := by nlinarith only [hQ_ge16]
    linarith only [h1, h2, hQ2_sqrtM]
  -- Rewrite the goal using `M` and `D50`:
  have hS_eq : S = {z ∈ cell | |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2| ≤ D50 ∧
      M ^ 5 ≤ |(lv.chartInv D.F t z).2|} := by
    dsimp only [S]; rw [hD50_eq, hM_eq]
  rw [← hM_eq, hS_eq]
  -- Case 1: `t = 0`: `D.q 0 = 0` everywhere on `S` by `h.initq`!
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hq0 : ∀ z ∈ {z ∈ cell | |(lv.chartInv D.F 0 z).1| + |(lv.chartInv D.F 0 z).2| ≤ D50 ∧
        M ^ 5 ≤ |(lv.chartInv D.F 0 z).2|}, D.q 0 z = 0 := by
      intro z hz
      have hF0 : D.F 0 = 1 := h.old.flow.init
      have hg0 : Frame.g D.F 0 = 1 := by
        unfold Frame.g; rw [hF0]; simp
      have hO0 : Frame.O D.F 0 = 1 := by
        unfold Frame.O Frame.e; rw [hF0, hg0]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have hδ0 : lv.delta D.F 0 = lv.w := by unfold Level.delta; rw [hg0, div_one]
      have hci0 : lv.chartInv D.F 0 z = (lv.w⁻¹ * z.1, lv.w⁻¹ * z.2) := by
        unfold Level.chartInv mulP; rw [hδ0, hO0]; ext <;> simp
      have hz2_ge : 3 * lv.w ≤ |z.2| := by
        have hY := hz.2.2
        rw [hci0, abs_mul, abs_of_pos (inv_pos.mpr hs.w_pos)] at hY
        have h3_M5 : 3 ≤ M ^ 5 := by
          have : (3 : ℝ) ≤ M := by linarith only [hM_ge16]
          exact le_trans this (le_self_pow₀ (by linarith only [hM_ge16]) (by norm_num : 5 ≠ 0))
        have h3_le : 3 ≤ lv.w⁻¹ * |z.2| := le_trans h3_M5 hY
        have hmul := mul_le_mul_of_nonneg_left h3_le hs.w_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ hs.w_pos.ne', one_mul] at hmul
        linarith only [hmul]
      exact h.initq z (abs_le.mpr hz.1.1) (abs_le.mpr hz.1.2) hz2_ge
    rw [setIntegral_eq_zero_of_forall_eq_zero hq0]
    exact (exp_pos _).le
  -- Case 2: `0 < t`:
  -- Smoothness, periodicity, divergence-freeness of `D.u`:
  obtain ⟨u', hu'_sm, hu'_vel⟩ := exists_velocity_family h.sol.smooth h.sol.periodic
  have hu_eq : ∀ s ∈ Icc 0 lv.T, D.u s = u' s := fun s hs' => (h.sol.vel s hs').unique (hu'_vel s hs')
  have hu_sm : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => D.u q.1 q.2) (Icc 0 lv.T ×ˢ univ) :=
    hu'_sm.congr fun q hq => congrFun (hu_eq q.1 hq.1) q.2
  have hu_per : ∀ s ∈ Icc 0 lv.T, Periodic2 (D.u s) := fun s hs' => (h.sol.vel s hs').2.1
  have hu_div : ∀ s ∈ Icc 0 lv.T, ∀ z, (fderiv ℝ (D.u s) z (1, 0)).1 + (fderiv ℝ (D.u s) z (0, 1)).2 = 0 := by
    intro s hs' z
    have hsp : ContDiff ℝ 1 (D.u s) := contDiffOn_univ.mp
      ((hu_sm.of_le (by simp)).comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hs', mem_univ w⟩)
    exact (h.sol.vel s hs').div_free hsp z
  -- Define `P_in s z = periodize (rectCutoff lv D.F Ds (Ds / 4) s * D.Pf s) z`:
  let φ_in : ℝ → ℝ × ℝ → ℝ := rectCutoff lv D.F Ds (Ds / 4)
  let P_in : ℝ → ℝ × ℝ → ℝ := fun s => periodize (fun w => φ_in s w * D.Pf s w)
  have hDs4_pos : 0 < Ds / 4 := by positivity
  have hDs4_lt : Ds / 4 < Ds := by linarith only [hDs_pos]
  have hφ_in_supp : ∀ s ∈ Icc 0 lv.T, ∀ w : ℝ × ℝ, w ∉ sqr (1 / 2) → φ_in s w * D.Pf s w = 0 := by
    intro s hs' w hw
    have hBpos : 0 < lv.Bstar D.F s := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs hs').2.2.2.1
    have hnot : w ∉ lv.OmegaPhys D.F s Ds := fun hmem => by
      have hmem2 : w ∈ lv.OmegaPhys D.F s (2 * lv.Dstar) := by
        rw [← hDs_eq]; exact ⟨lt_of_lt_of_le hmem.1 (mul_le_mul_of_nonneg_right (by linarith only [hDs_pos]) hBpos.le),
          lt_of_lt_of_le hmem.2 (by linarith only [hDs_pos])⟩
      exact hw (omega_2Dstar_contained h hs hs' hmem2).2.2
    dsimp only [φ_in]; rw [rectCutoff_eq_zero lv hDs4_pos hBpos hnot, zero_mul]
  have hPin_props : ∀ s ∈ Icc 0 lv.T, ContDiff ℝ ∞ (P_in s) ∧ Periodic2 (P_in s) ∧
      ∀ z ∈ cell, P_in s z = φ_in s z * D.Pf s z := by
    intro s hs'
    have hBpos : 0 < lv.Bstar D.F s := zero_lt_one.trans_le (delta_bounds_of_scales h.old hs hs').2.2.2.1
    have hPs : ContDiff ℝ ∞ (D.Pf s) := contDiffOn_univ.mp
      (h.tP.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hs', mem_univ w⟩)
    exact periodize_contDiff_and_periodic ((rectCutoff_contDiff_space lv hDs4_pos hDs4_lt hBpos.le).mul hPs)
      (hφ_in_supp s hs')
  -- Define `g_rem s z = lv.amp D.F * D.q s z + D.tail s z`, `v1 s = velOf (g_rem s)`, `v2 s = velOf (P_in s)`:
  let g_rem : ℝ → ℝ × ℝ → ℝ := fun s z => lv.amp D.F * D.q s z + D.tail s z
  have hgrem_sm : ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => g_rem q.1 q.2) (Icc 0 lv.T ×ˢ univ) :=
    (contDiffOn_const.mul h.tq.smooth).add h.ttail.smooth
  have hgrem_per : ∀ s ∈ Icc 0 lv.T, Periodic2 (g_rem s) := fun s hs' x y =>
    ⟨by simp [g_rem, (h.tq.periodic s hs' x y).1, (h.ttail.periodic s hs' x y).1],
     by simp [g_rem, (h.tq.periodic s hs' x y).2, (h.ttail.periodic s hs' x y).2]⟩
  obtain ⟨v1', hv1'_sm, hv1'_vel⟩ := exists_velocity_family hgrem_sm hgrem_per
  have hv1_eq : ∀ s ∈ Icc 0 lv.T, velOf (g_rem s) = v1' s := fun s hs' => velOf_eq (hv1'_vel s hs')
  have hv1_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => velOf (g_rem q.1) q.2) (Icc 0 lv.T ×ˢ univ) :=
    hv1'_sm.continuousOn.congr fun q hq => congrFun (hv1_eq q.1 hq.1) q.2
  -- Joint continuity of `v2 (s, z) = velOf (P_in s) z` via `continuousOn_velOf_family`:
  have hv2_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => velOf (P_in q.1) q.2) (Icc 0 lv.T ×ˢ univ) := by
    have hHp_lt2 : 2 * K.C * lv.Hp < 2 + 2 * lv.Q ^ 10 := by
      have hQ10 : (0 : ℝ) < 1 + lv.Q ^ 10 := by positivity
      linarith only [hs.Hp_lt_Q10, hQ10]
    have hφ_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => φ_in q.1 q.2) (Icc 0 lv.T ×ˢ univ) :=
      (rectCutoff_time_and_material h.old hs.w_pos hQ1 hs.Hp_lt_Q10 hDs4_pos (by linarith only [hDs_pos])).1
    have hPin_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => P_in q.1 q.2) (Icc 0 lv.T ×ˢ univ) := by
      -- Since `P_in` is `2π`-periodic in space, check continuity locally around `(s₀, z₀)` using
      -- `P_in s w = (φ_in s * D.Pf s) (w - (2π k1, 2π k2))` or `0`!
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_iff_continuousAt.mpr fun p0 => ?_
      set z0 := p0.1.2
      by_cases h1 : |wrap z0.1| ≤ 3 / 2 ∧ |wrap z0.2| ≤ 3 / 2
      · set k1 : ℤ := round (z0.1 / (2 * π))
        set k2 : ℤ := round (z0.2 / (2 * π))
        have hloc : (fun p : (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) => P_in p.1.1 p.1.2) =ᶠ[𝓝 p0]
            fun p => φ_in p.1.1 (p.1.2.1 - 2 * π * k1, p.1.2.2 - 2 * π * k2) *
              D.Pf p.1.1 (p.1.2.1 - 2 * π * k1, p.1.2.2 - 2 * π * k2) := by
          have hopen : IsOpen {p : (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) | ‖p.1.2 - z0‖ < 1 / 2} :=
            isOpen_lt ((continuous_subtypeVal.snd.sub continuous_const).norm) continuous_const
          have hmem : p0 ∈ {p : (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) | ‖p.1.2 - z0‖ < 1 / 2} := by
            simp [z0]
          filter_upwards [hopen.mem_nhds hmem] with p hp
          have hw : ‖p.1.2 - z0‖ < 1 / 2 := hp
          rw [Prod.norm_def] at hw
          have hw1 : |p.1.2.1 - z0.1| < 1 / 2 := (le_max_left _ _).trans_lt hw
          have hw2 : |p.1.2.2 - z0.2| < 1 / 2 := (le_max_right _ _).trans_lt hw
          have hwa1 : |p.1.2.1 - 2 * π * k1| < π := by
            have : p.1.2.1 - 2 * π * k1 = (p.1.2.1 - z0.1) + wrap z0.1 := by unfold wrap; ring
            rw [this]; exact (abs_add_le _ _).trans_lt (by linarith [h1.1, pi_gt_three])
          have hwa2 : |p.1.2.2 - 2 * π * k2| < π := by
            have : p.1.2.2 - 2 * π * k2 = (p.1.2.2 - z0.2) + wrap z0.2 := by unfold wrap; ring
            rw [this]; exact (abs_add_le _ _).trans_lt (by linarith [h1.2, pi_gt_three])
          simp only [P_in, periodize, wrap_eq_sub_of_abs_sub_lt_pi hwa1, wrap_eq_sub_of_abs_sub_lt_pi hwa2]
        refine ContinuousAt.congr ?_ hloc.symm
        have hmap : Continuous (fun p : (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) =>
            (p.1.1, (p.1.2.1 - 2 * π * k1, p.1.2.2 - 2 * π * k2))) :=
          continuous_subtypeVal.fst.prodMk
            ((continuous_subtypeVal.snd.fst.sub continuous_const).prodMk
              (continuous_subtypeVal.snd.snd.sub continuous_const))
        exact ((hφ_cont.mul h.tP.smooth.continuousOn).comp_continuous hmap fun p => ⟨p.2.1, mem_univ _⟩).continuousAt
      · have hfar : 3 / 2 < |wrap z0.1| ∨ 3 / 2 < |wrap z0.2| := by
          by_contra hcon; push Not at hcon; exact h1 hcon
        have hstep : ∀ {x u : ℝ}, 3 / 2 < |wrap x| → |u - x| < 1 / 4 → 1 < |wrap u| := by
          intro x u hx hu
          by_contra hle; push Not at hle
          set m : ℤ := round (u / (2 * π))
          have hum : |u - 2 * π * m| ≤ 1 := hle
          have hxm : |x - 2 * π * m| < π := by
            have : x - 2 * π * m = (x - u) + (u - 2 * π * m) := by ring
            rw [this]; rw [abs_sub_comm] at hu; exact (abs_add_le _ _).trans_lt (by linarith only [hu, hum, pi_gt_three])
          have hwx : wrap x = x - 2 * π * m := wrap_eq_sub_of_abs_sub_lt_pi hxm
          have : |x - 2 * π * m| < 5 / 4 := by
            have : x - 2 * π * m = (x - u) + (u - 2 * π * m) := by ring
            rw [this]; rw [abs_sub_comm] at hu; exact (abs_add_le _ _).trans_lt (by linarith only [hu, hum])
          rw [hwx] at hx; linarith only [hx, this]
        have hloc : (fun p : (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) => P_in p.1.1 p.1.2) =ᶠ[𝓝 p0] fun _ => (0 : ℝ) := by
          have hopen : IsOpen {p : (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) | ‖p.1.2 - z0‖ < 1 / 4} :=
            isOpen_lt ((continuous_subtypeVal.snd.sub continuous_const).norm) continuous_const
          filter_upwards [hopen.mem_nhds (by simp only [mem_ofPred_eq, z0, sub_self, norm_zero]; norm_num)] with p hp
          have hw : ‖p.1.2 - z0‖ < 1 / 4 := hp
          rw [Prod.norm_def] at hw
          refine hφ_in_supp p.1.1 p.2.1 (wrap p.1.2.1, wrap p.1.2.2) fun hsq => ?_
          rcases hfar with hfx | hfy
          · linarith [hstep hfx ((le_max_left _ _).trans_lt hw), hsq.1]
          · linarith [hstep hfy ((le_max_right _ _).trans_lt hw), hsq.2]
        exact continuousAt_const.congr hloc.symm
    -- Uniform spatial Lipschitz constant for `P_in s` over `s ∈ Icc 0 lv.T`:
    have hU_diff : UniqueDiffOn ℝ (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) :=
      (uniqueDiffOn_Icc hs.T_pos).prod uniqueDiffOn_univ
    have hP_fd_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (D.Pf q.1) q.2) (Icc 0 lv.T ×ˢ cell) := by
      have hfd_full : ContinuousOn (fderivWithin ℝ (fun q : ℝ × (ℝ × ℝ) => D.Pf q.1 q.2)
          (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ)))) (Icc 0 lv.T ×ˢ univ) :=
        (h.tP.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderivWithin hU_diff (by norm_num)
      have heq : EqOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (D.Pf q.1) q.2)
          (fun q => (fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => D.Pf p.1 p.2)
            (Icc 0 lv.T ×ˢ univ) q).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (Icc 0 lv.T ×ˢ cell) := by
        intro q hq
        have hda : HasFDerivWithinAt (fun p : ℝ × (ℝ × ℝ) => D.Pf p.1 p.2)
            (fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => D.Pf p.1 p.2) (Icc 0 lv.T ×ˢ univ) q)
            (Icc 0 lv.T ×ˢ univ) q :=
          ((h.tP.smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiableOn one_ne_zero q
            ⟨hq.1, mem_univ _⟩).hasFDerivWithinAt
        have hmap : HasFDerivWithinAt (fun w : ℝ × ℝ => (q.1, w)) (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) univ q.2 :=
          ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).hasFDerivWithinAt
        have hmaps : MapsTo (fun w : ℝ × ℝ => (q.1, w)) univ (Icc 0 lv.T ×ˢ (univ : Set (ℝ × ℝ))) :=
          fun w _ => ⟨hq.1, mem_univ w⟩
        have hcomp : HasFDerivAt (D.Pf q.1)
            ((fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => D.Pf p.1 p.2) (Icc 0 lv.T ×ˢ univ) q).comp
              (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) q.2 := by
          simpa [Function.comp_def] using (hda.comp q.2 hmap hmaps).hasFDerivAt univ_mem
        exact hcomp.fderiv
      have hcomp_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) =>
          (fderivWithin ℝ (fun p : ℝ × (ℝ × ℝ) => D.Pf p.1 p.2) (Icc 0 lv.T ×ˢ univ) q).comp
            (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) (Icc 0 lv.T ×ˢ cell) :=
        ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)) ℝ).flip
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))).continuous.comp_continuousOn
          (hfd_full.mono (prod_mono Subset.rfl (subset_univ _)))
      exact hcomp_cont.congr heq
    obtain ⟨MP_fd, hMP_fd⟩ := (isCompact_Icc.prod Repr.isCompact_cell).exists_bound_of_continuousOn hP_fd_cont
    let Lf : ℝ := max (C1 / (exp (-(K.C + 2) * lv.l) * (Ds / 4)) * M_P + max MP_fd 0) 1
    have hLf_nn : 0 ≤ Lf := zero_le_one.trans (le_max_right _ _)
    have hPin_lip : ∀ s ∈ Icc 0 lv.T, ∀ z y : ℝ × ℝ, |P_in s (z - y) - P_in s z| ≤ Lf * ‖y‖ := by
      intro s hs' z y
      have hPs_sm : ContDiff ℝ ∞ (D.Pf s) := contDiffOn_univ.mp
        (h.tP.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hs', mem_univ w⟩)
      have hdb := delta_bounds_of_scales h.old hs hs'
      have hδ := lv_delta_pos h.old hs.w_pos hs'
      have hB1 := hdb.2.2.2.1
      have hpos := lv_pos h.old hs'
      have hgrad_s := (hgrad lv hDs4_pos hDs4_lt hpos hδ hB1).1
      have hfd_cell : ∀ w ∈ cell, ‖fderiv ℝ (P_in s) w‖ ≤ Lf := by
        intro w hw
        by_cases hw_in : |w.1| < π ∧ |w.2| < π
        · have hev : P_in s =ᶠ[𝓝 w] fun u => φ_in s u * D.Pf s u := by
            have hopen : IsOpen (Ioo (-π) π ×ˢ Ioo (-π) π) := isOpen_Ioo.prod isOpen_Ioo
            filter_upwards [hopen.mem_nhds ⟨abs_lt.mp hw_in.1, abs_lt.mp hw_in.2⟩] with u hu
            exact (hPin_props s hs').2.2 u ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
          rw [hev.fderiv_eq]
          have hd1 : HasFDerivAt (φ_in s) (fderiv ℝ (φ_in s) w) w :=
            ((rectCutoff_contDiff_space lv hDs4_pos hDs4_lt (zero_le_one.trans hB1)).differentiable
              (by simp) w).hasFDerivAt
          have hd2 : HasFDerivAt (D.Pf s) (fderiv ℝ (D.Pf s) w) w :=
            (hPs_sm.differentiable (by simp) w).hasFDerivAt
          change ‖fderiv ℝ (φ_in s * D.Pf s) w‖ ≤ Lf
          rw [(hd1.mul hd2).fderiv]
          have hP_w : |D.Pf s w| ≤ M_P := by
            have hr := h.rangeP s hs' w; rw [abs_of_nonpos hr.2]
            exact le_trans (by linarith only [hr.1]) (le_max_left _ _)
          have hφ_w : |φ_in s w| ≤ 1 := by
            have hr := rectCutoff_range lv D.F Ds (Ds / 4) s w
            rw [abs_of_nonneg hr.1]; exact hr.2
          have h1 : ‖D.Pf s w • fderiv ℝ (φ_in s) w‖ ≤ C1 / (exp (-(K.C + 2) * lv.l) * (Ds / 4)) * M_P := by
            rw [norm_smul, Real.norm_eq_abs]
            have hδle : C1 / (lv.delta D.F s * (Ds / 4)) ≤ C1 / (exp (-(K.C + 2) * lv.l) * (Ds / 4)) :=
              div_le_div_of_nonneg_left hC1.le (mul_pos (exp_pos _) hDs4_pos)
                (mul_le_mul_of_nonneg_right hdb.1 hDs4_pos.le)
            calc |D.Pf s w| * ‖fderiv ℝ (φ_in s) w‖
                ≤ M_P * (C1 / (exp (-(K.C + 2) * lv.l) * (Ds / 4))) :=
                  mul_le_mul hP_w ((hgrad_s w).trans hδle) (norm_nonneg _) hMP_pos.le
              _ = C1 / (exp (-(K.C + 2) * lv.l) * (Ds / 4)) * M_P := mul_comm _ _
          have h2 : ‖φ_in s w • fderiv ℝ (D.Pf s) w‖ ≤ max MP_fd 0 := by
            rw [norm_smul, Real.norm_eq_abs]
            have hfd_w : ‖fderiv ℝ (D.Pf s) w‖ ≤ max MP_fd 0 :=
              (hMP_fd (s, w) ⟨hs', hw⟩).trans (le_max_left _ _)
            calc |φ_in s w| * ‖fderiv ℝ (D.Pf s) w‖ ≤ 1 * max MP_fd 0 :=
                  mul_le_mul hφ_w hfd_w (norm_nonneg _) zero_le_one
              _ = max MP_fd 0 := one_mul _
          have hle_sum : ‖φ_in s w • fderiv ℝ (D.Pf s) w + D.Pf s w • fderiv ℝ (φ_in s) w‖ ≤ Lf := by
            have htri := norm_add_le (φ_in s w • fderiv ℝ (D.Pf s) w) (D.Pf s w • fderiv ℝ (φ_in s) w)
            have hmax : C1 / (exp (-(K.C + 2) * lv.l) * (Ds / 4)) * M_P + max MP_fd 0 ≤ Lf := le_max_left _ _
            linarith only [htri, h1, h2, hmax]
          exact hle_sum
        · -- On `∂ cell`, `P_in s = 0` on a neighborhood of `w`!
          have hev : P_in s =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
            filter_upwards [Metric.ball_mem_nhds w (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
            rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def] at hu
            refine hφ_in_supp s hs' (wrap u.1, wrap u.2) fun hsq => ?_
            have hbd_pi : |w.1| = π ∨ |w.2| = π := by
              have h1 : |w.1| ≤ π := abs_le.mpr hw.1
              have h2 : |w.2| ≤ π := abs_le.mpr hw.2
              by_contra hne; push Not at hne
              exact hw_in ⟨lt_of_le_of_ne h1 hne.1, lt_of_le_of_ne h2 hne.2⟩
            have hstep' : ∀ {a b : ℝ}, |a| = π → |b - a| < 1 / 2 → 1 < |wrap b| := by
              intro a b ha hba
              by_contra hle; push Not at hle
              set k : ℤ := round (b / (2 * π))
              have hbk : |b - 2 * π * k| ≤ 1 := hle
              have hak : |a - 2 * π * k| < 3 / 2 := by
                have : a - 2 * π * k = (a - b) + (b - 2 * π * k) := by ring
                rw [this]; rw [abs_sub_comm] at hba
                exact (abs_add_le _ _).trans_lt (by linarith)
              rcases abs_eq pi_pos.le |>.mp ha with rfl | hneg
              · have hk_eq : |1 - 2 * (k : ℝ)| < 3 / (2 * π) := by
                  have h1 : (1 - 2 * (k : ℝ)) * π = π - 2 * π * k := by ring
                  have h2 : 3 / (2 * π) * π = 3 / 2 := by field_simp [pi_pos.ne']
                  rw [← mul_lt_mul_iff_left₀ pi_pos, h2, ← abs_of_pos pi_pos, ← abs_mul, h1]
                  exact hak
                have hlt1 : |1 - 2 * (k : ℝ)| < 1 := hk_eq.trans (by
                  rw [div_lt_one (by positivity)]; linarith only [pi_gt_three])
                have h2k : |1 - 2 * k| < 1 := by exact_mod_cast hlt1
                rw [abs_lt] at h2k; omega
              · have hneg' : a = -π := hneg; rw [hneg'] at hak
                have hk_eq : |-1 - 2 * (k : ℝ)| < 3 / (2 * π) := by
                  have h1 : (-1 - 2 * (k : ℝ)) * π = -π - 2 * π * k := by ring
                  have h2 : 3 / (2 * π) * π = 3 / 2 := by field_simp [pi_pos.ne']
                  rw [← mul_lt_mul_iff_left₀ pi_pos, h2, ← abs_of_pos pi_pos, ← abs_mul, h1]
                  exact hak
                have hlt1 : |-1 - 2 * (k : ℝ)| < 1 := hk_eq.trans (by
                  rw [div_lt_one (by positivity)]; linarith only [pi_gt_three])
                have h2k : |-1 - 2 * k| < 1 := by exact_mod_cast hlt1
                rw [abs_lt] at h2k; omega
            rcases hbd_pi with hpi1 | hpi2
            · linarith only [hstep' hpi1 ((le_max_left _ _).trans_lt hu), hsq.1]
            · linarith only [hstep' hpi2 ((le_max_right _ _).trans_lt hu), hsq.2]
          rw [hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
          exact hLf_nn
      -- Extend `‖fderiv (P_in s) w‖ ≤ Lf` from `cell` to all `w : ℝ × ℝ` by periodicity:
      have hfd_all : ∀ w : ℝ × ℝ, ‖fderiv ℝ (P_in s) w‖ ≤ Lf := by
        intro w
        have hper_f : Periodic2 (fderiv ℝ (P_in s)) := FarKernelAux.periodic2_fderiv (hPin_props s hs').2.1
        let w0 : ℝ × ℝ := (wrap w.1, wrap w.2)
        have hw0_cell : w0 ∈ cell := ⟨abs_le.mp (abs_wrap_le_pi w.1), abs_le.mp (abs_wrap_le_pi w.2)⟩
        have hshift : ∀ a : ℝ × ℝ, fderiv ℝ (P_in s) a = fderiv ℝ (P_in s) (wrap a.1, wrap a.2) := by
          intro a
          have h1 : ∀ (k : ℤ) (x y' : ℝ), fderiv ℝ (P_in s) (x + 2 * π * k, y') = fderiv ℝ (P_in s) (x, y') := by
            intro k x y'
            induction k with
            | zero => simp
            | succ n ih =>
              have hstep : x + 2 * π * (((n : ℤ) + 1 : ℤ) : ℝ) = (x + 2 * π * (n : ℝ)) + 2 * π := by push_cast; ring
              rw [hstep, (hper_f _ _).1]; exact ih
            | pred n ih =>
              have hstep : (x + 2 * π * (((-(n : ℤ) - 1 : ℤ) : ℝ))) + 2 * π = x + 2 * π * (-(n : ℤ) : ℝ) := by push_cast; ring
              rw [← (hper_f _ _).1, hstep]; exact ih
          have h2 : ∀ (k : ℤ) (x y' : ℝ), fderiv ℝ (P_in s) (x, y' + 2 * π * k) = fderiv ℝ (P_in s) (x, y') := by
            intro k x y'
            induction k with
            | zero => simp
            | succ n ih =>
              have hstep : y' + 2 * π * (((n : ℤ) + 1 : ℤ) : ℝ) = (y' + 2 * π * (n : ℝ)) + 2 * π := by push_cast; ring
              rw [hstep, (hper_f _ _).2]; exact ih
            | pred n ih =>
              have hstep : (y' + 2 * π * (((-(n : ℤ) - 1 : ℤ) : ℝ))) + 2 * π = y' + 2 * π * (-(n : ℤ) : ℝ) := by push_cast; ring
              rw [← (hper_f _ _).2, hstep]; exact ih
          have heq1 : a.1 = wrap a.1 + 2 * π * (round (a.1 / (2 * π)) : ℤ) := by unfold wrap; ring
          have heq2 : a.2 = wrap a.2 + 2 * π * (round (a.2 / (2 * π)) : ℤ) := by unfold wrap; ring
          conv_lhs => rw [show a = (a.1, a.2) from rfl, heq1, heq2]
          rw [h1, h2]
        rw [hshift w]; exact hfd_cell w0 hw0_cell
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (f := P_in s) (C := Lf)
        (fun w _ => ((hPin_props s hs').1.differentiable (by simp)).differentiableAt)
        (fun w _ => hfd_all w) convex_univ (mem_univ z) (mem_univ (z - y))
      simpa [Real.norm_eq_abs] using hmvt
    exact continuousOn_velOf_family hPin_cont (fun s hs' => (hPin_props s hs').1)
      (fun s hs' => (hPin_props s hs').2.1) hLf_nn hPin_lip
  -- Define `δmin := exp (-(K.C + 2) * lv.l)` and the two trajectory integrals `I1, I2`:
  let δmin : ℝ := exp (-(K.C + 2) * lv.l)
  have hδmin_pos : 0 < δmin := exp_pos _
  have hδ_cont : ContinuousOn (fun s => lv.delta D.F s) (Icc 0 lv.T) := by
    have hF_c : ∀ i j, ContinuousOn (fun s => D.F s i j) (Icc 0 lv.T) :=
      fun i j s hs' => (h.old.flow.entry hs' i j).continuousWithinAt
    have hg_cont : ContinuousOn (fun s => Frame.g D.F s) (Icc 0 lv.T) :=
      (((hF_c 0 0).pow 2).add ((hF_c 1 0).pow 2)).sqrt
    exact continuousOn_const.div hg_cont fun s hs' => (lv_g_pos h.old hs').ne'
  let v1 : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => velOf (g_rem s)
  let v2 : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => velOf (P_in s)
  let I1 : ℝ × ℝ → ℝ := fun z => ∫ s in (0 : ℝ)..t, elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s
  let I2 : ℝ × ℝ → ℝ := fun z => ∫ s in (0 : ℝ)..t, elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s
  have hbf_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => backFlow D.u t p.1 p.2) (Icc 0 t ×ˢ univ) :=
    backFlow_continuousOn hs.T_pos hu_sm hu_per ht
  have hsub0t : Icc 0 t ⊆ Icc 0 lv.T := Icc_subset_Icc_right ht.2
  have hf1_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
      elen (v1 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) (Icc 0 t ×ˢ cell) := by
    have helen_c : Continuous elen :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
    have hnum : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => elen (v1 p.1 (backFlow D.u t p.1 p.2))) (Icc 0 t ×ˢ cell) :=
      helen_c.comp_continuousOn (hv1_cont.comp (continuousOn_fst.prodMk (hbf_cont.mono (prod_mono Subset.rfl (subset_univ _))))
        fun p hp => ⟨hsub0t hp.1, mem_univ _⟩)
    exact hnum.div (hδ_cont.comp continuousOn_fst fun p hp => hsub0t hp.1)
      fun p hp => (lv_delta_pos h.old hs.w_pos (hsub0t hp.1)).ne'
  have hf2_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
      elen (v2 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) (Icc 0 t ×ˢ cell) := by
    have helen_c : Continuous elen :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt
    have hnum : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => elen (v2 p.1 (backFlow D.u t p.1 p.2))) (Icc 0 t ×ˢ cell) :=
      helen_c.comp_continuousOn (hv2_cont.comp (continuousOn_fst.prodMk (hbf_cont.mono (prod_mono Subset.rfl (subset_univ _))))
        fun p hp => ⟨hsub0t hp.1, mem_univ _⟩)
    exact hnum.div (hδ_cont.comp continuousOn_fst fun p hp => hsub0t hp.1)
      fun p hp => (lv_delta_pos h.old hs.w_pos (hsub0t hp.1)).ne'
  have hI1_cont : ContinuousOn I1 cell := by
    obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod Repr.isCompact_cell).exists_bound_of_continuousOn hf1_cont
    rw [continuousOn_iff_continuous_domRestrict]
    have hrew : cell.domRestrict I1 = fun z : cell =>
        ∫ s in Ioc 0 t, elen (v1 s (backFlow D.u t s z.1)) / lv.delta D.F s := by
      funext z; exact intervalIntegral.integral_of_le ht_pos.le
    rw [hrew]
    refine MeasureTheory.continuous_of_dominated
      (F := fun (z : cell) (s : ℝ) => elen (v1 s (backFlow D.u t s z.1)) / lv.delta D.F s)
      (μ := volume.restrict (Ioc 0 t)) (bound := fun _ => max Mb 1) ?_ ?_ ?_ ?_
    · intro z
      exact (hf1_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs' => ⟨Ioc_subset_Icc_self hs', z.2⟩).aestronglyMeasurable measurableSet_Ioc
    · intro z
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      exact (hMb (s, z.1) ⟨Ioc_subset_Icc_self hs', z.2⟩).trans (le_max_left _ _)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      exact continuousOn_iff_continuous_domRestrict.mp
        (hf1_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz => ⟨Ioc_subset_Icc_self hs', hz⟩)
  have hI2_cont : ContinuousOn I2 cell := by
    obtain ⟨Mb, hMb⟩ := (isCompact_Icc.prod Repr.isCompact_cell).exists_bound_of_continuousOn hf2_cont
    rw [continuousOn_iff_continuous_domRestrict]
    have hrew : cell.domRestrict I2 = fun z : cell =>
        ∫ s in Ioc 0 t, elen (v2 s (backFlow D.u t s z.1)) / lv.delta D.F s := by
      funext z; exact intervalIntegral.integral_of_le ht_pos.le
    rw [hrew]
    refine MeasureTheory.continuous_of_dominated
      (F := fun (z : cell) (s : ℝ) => elen (v2 s (backFlow D.u t s z.1)) / lv.delta D.F s)
      (μ := volume.restrict (Ioc 0 t)) (bound := fun _ => max Mb 1) ?_ ?_ ?_ ?_
    · intro z
      exact (hf2_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs' => ⟨Ioc_subset_Icc_self hs', z.2⟩).aestronglyMeasurable measurableSet_Ioc
    · intro z
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      exact (hMb (s, z.1) ⟨Ioc_subset_Icc_self hs', z.2⟩).trans (le_max_left _ _)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      exact continuousOn_iff_continuous_domRestrict.mp
        (hf2_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz => ⟨Ioc_subset_Icc_self hs', hz⟩)
  -- Pointwise bound on `R_err` and trajectory confinement via helper lemmas:
  have h16Ck_Q : 16 * Ck ≤ lv.Q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hQ_ge_B
  have h2KC_Q : 2 * K.C ≤ lv.Q := by
    have h1 : 8 * K.C + 16 ≤ B_const :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    linarith only [h1, hQ_ge_B, K.c_pos, K.c_le_C]
  have hHp_nn : 0 ≤ lv.Hp := by
    change 0 ≤ Params.H L1 (j - 1); unfold Params.H
    exact Finset.prod_nonneg fun _ _ => (Params.Q_pos _ _).le
  have herr_bd : ∀ s ∈ Icc 0 lv.T, ∀ z : ℝ × ℝ,
      |(lv.chartInv D.F s z).1| + |(lv.chartInv D.F s z).2| ≤ D75 →
      elen (D.u s z - mulP (D.M s) z - v1 s z - v2 s z) / lv.delta D.F s ≤ 1 / lv.T := fun s hs' z hz_in =>
    confine_err_bd hCk1 hvk_bd h hs hM_eq hDs_eq hQ_ge16 hQ_le_M hM50_D50 hD50_sq hD75_Ds h16Ck_Q
      hl_sqrtM hD50_pos hD75_pos hDs_pos hPin_props (fun _ _ => rfl)
      (fun r hr => contDiffOn_univ.mp (hgrem_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hr, mem_univ w⟩))
      hgrem_per hs' hz_in
  have hgood_zero : ∀ z ∈ {z ∈ cell | |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2| ≤ D50 ∧
      M ^ 5 ≤ |(lv.chartInv D.F t z).2|}, I1 z < M ^ 4 → I2 z < 1 → D.q t z = 0 := fun z hz h1 h2 =>
    confine_good_zero h hs hHp_nn hD75_eq hQ_ge16 hQ_le_M hQ6_le_M hM5_D hM50_D50 hD50_D75 h2KC_Q
      hwLD200 hD50_pos hu_sm hu_per ht ht_pos hf1_cont hf2_cont hδ_cont herr_bd hz h1 h2
  -- Markov/Chebyshev on `B1 := {z ∈ cell | M ^ 4 ≤ I1 z}` and `B2 := {z ∈ cell | 1 ≤ I2 z}`!
  let m : ℕ := max 2 (Nat.ceil (M ^ 2 / 2))
  let k : ℕ := 2 * m
  have hk_ge4 : 4 ≤ k := by omega
  have hk_pos : 1 ≤ k := by omega
  have hk_ge_M2 : M ^ 2 ≤ (k : ℝ) := by
    have h1 : M ^ 2 / 2 ≤ (Nat.ceil (M ^ 2 / 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (M ^ 2 / 2) : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 2 _
    have hk_eq : (k : ℝ) = 2 * (m : ℝ) := by push_cast [k]; rfl
    linarith only [h1, h2, hk_eq]
  have hk_le_2M2 : (k : ℝ) ≤ 2 * M ^ 2 := by
    have h1 : (Nat.ceil (M ^ 2 / 2) : ℝ) < M ^ 2 / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM2_ge : 256 ≤ M ^ 2 := by nlinarith only [hM_ge16]
    have hm_le : (m : ℝ) ≤ M ^ 2 := by
      dsimp only [m]; rw [Nat.cast_max]; exact max_le (by norm_num; linarith only [hM2_ge]) (by linarith only [h1, hM2_ge])
    have hk_eq : (k : ℝ) = 2 * (m : ℝ) := by push_cast [k]; rfl
    linarith only [hm_le, hk_eq]
  -- Bound `∫ z in cell, (I1 z) ^ k` via Jensen + Tonelli + `flow_integral_eq` + `velocity_Lp_bound`:
  have hI1_pow_bd : ∫ z in cell, (I1 z) ^ k ≤ 64 * (4 * C_CZ * (k : ℝ) * lv.Q ^ 6) ^ k := by
    have hI1_int : IntegrableOn (fun z => (I1 z) ^ k) cell :=
      (hI1_cont.pow k).integrableOn_compact Repr.isCompact_cell
    have hF1k_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
        (elen (v1 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) ^ k) (Icc 0 t ×ˢ cell) :=
      hf1_cont.pow k
    have hF1k_int_prod : IntegrableOn (fun p : ℝ × (ℝ × ℝ) =>
        (elen (v1 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) ^ k) (Ioc 0 t ×ˢ cell) :=
      (hF1k_cont.integrableOn_compact (isCompact_Icc.prod Repr.isCompact_cell)).mono_set
        (prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hF1k_int_prod' : Integrable (fun p : ℝ × (ℝ × ℝ) =>
        (elen (v1 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) ^ k)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict cell)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hF1k_int_prod
    have hswap : ∫ z in cell, ∫ s in Ioc 0 t,
          (elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s) ^ k =
        ∫ s in Ioc 0 t, ∫ z in cell,
          (elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s) ^ k :=
      (MeasureTheory.integral_integral_swap (μ := volume.restrict (Ioc 0 t))
        (ν := volume.restrict cell) (f := fun s z => (elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s) ^ k)
        hF1k_int_prod').symm
    have hjensen : ∫ z in cell, (I1 z) ^ k ≤
        t ^ (k - 1) * ∫ z in cell, ∫ s in Ioc 0 t,
          (elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s) ^ k := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hI1_int (hF1k_int_prod'.integral_prod_right.const_mul _)
        Repr.isCompact_cell.measurableSet fun z hz => ?_
      have h1 := jensen_interval_pow_le ht_pos
        (hf1_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs' => ⟨hs', hz⟩)
        (fun s hs' => div_nonneg (elen_nonneg _) (lv_delta_pos h.old hs.w_pos (hsub0t hs')).le) hk_pos
      conv_rhs at h1 => rw [intervalIntegral.integral_of_le ht_pos.le]
      exact h1
    -- For each `s ∈ Icc 0 t`, `∫ z in cell, (elen (v1 s (backFlow s z)) / δ s)^k ≤ 64 * (4 C_CZ k Q^5)^k`:
    have hslice1 : ∀ s ∈ Ioc 0 t,
        ∫ z in cell, (elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s) ^ k ≤
          64 * (4 * C_CZ * (k : ℝ) * lv.Q ^ 5) ^ k := by
      intro s hs'
      have hsI0t : s ∈ Icc 0 t := Ioc_subset_Icc_self hs'
      have hsI : s ∈ Icc 0 lv.T := hsub0t hsI0t
      have hδ := lv_delta_pos h.old hs.w_pos hsI
      have hdb := delta_bounds_of_scales h.old hs hsI
      have hpull : ∫ z in cell, (elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s) ^ k =
          (lv.delta D.F s)⁻¹ ^ k * ∫ z in cell, ((v1 s (backFlow D.u t s z)).1 ^ 2 +
            (v1 s (backFlow D.u t s z)).2 ^ 2) ^ m := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun Repr.isCompact_cell.measurableSet fun z _ => ?_
        rw [div_pow, div_eq_inv_mul, ← inv_pow]
        refine congrArg ((lv.delta D.F s)⁻¹ ^ k * ·) ?_
        dsimp only [k]
        rw [pow_mul, elen, Real.sq_sqrt (by positivity)]
      rw [hpull]
      have hv1s_sm : ContDiff ℝ ∞ (v1 s) := by
        dsimp only [v1]; rw [hv1_eq s hsI]
        exact contDiffOn_univ.mp (hv1'_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hsI, mem_univ w⟩)
      have hv1s_per : Periodic2 (v1 s) := by
        dsimp only [v1]; rw [hv1_eq s hsI]; exact (hv1'_vel s hsI).2.1
      have hpoly_sm : ContDiff ℝ ∞ (fun w : ℝ × ℝ => ((v1 s w).1 ^ 2 + (v1 s w).2 ^ 2) ^ m) :=
        (((contDiff_fst.comp hv1s_sm).pow 2).add ((contDiff_snd.comp hv1s_sm).pow 2)).pow m
      have hpoly_per : Periodic2 (fun w : ℝ × ℝ => ((v1 s w).1 ^ 2 + (v1 s w).2 ^ 2) ^ m) := fun x y =>
        ⟨by simp [(hv1s_per x y).1], by simp [(hv1s_per x y).2]⟩
      rw [flow_integral_eq hu_sm hu_per hu_div ht hsI0t hpoly_sm hpoly_per]
      -- Compare `((v1 s z).1^2 + (v1 s z).2^2)^m = (elen (v1 s z))^k ≤ (2 ‖v1 s z‖)^k`:
      have hpt_le : ∫ z in cell, ((v1 s z).1 ^ 2 + (v1 s z).2 ^ 2) ^ m ≤
          2 ^ k * ∫ z in cell, ‖v1 s z‖ ^ (k : ℝ) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          (hpoly_sm.continuous.continuousOn.integrableOn_compact Repr.isCompact_cell)
          ((hv1s_sm.continuous.norm.rpow_const fun _ => Or.inr (by positivity)).continuousOn.integrableOn_compact
            Repr.isCompact_cell |>.const_mul _)
          Repr.isCompact_cell.measurableSet fun z _ => ?_
        rw [Real.rpow_natCast, ← mul_pow]
        have heq : ((v1 s z).1 ^ 2 + (v1 s z).2 ^ 2) ^ m = elen (v1 s z) ^ k := by
          dsimp only [k]; rw [pow_mul, elen, Real.sq_sqrt (by positivity)]
        rw [heq]
        exact pow_le_pow_left₀ (elen_nonneg _) (KernelAux.elen_le _) k
      -- Apply `velocity_Lp_bound` at `p = (k : ℝ) ≥ 3`:
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      have hgrem_sm_s : ContDiff ℝ ∞ (g_rem s) := contDiffOn_univ.mp
        (hgrem_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hsI, mem_univ w⟩)
      have hcz := hCZ0 (k : ℝ) hk3 (g_rem s) (v1 s) hgrem_sm_s (hgrem_per s hsI)
        (by dsimp only [v1]; rw [hv1_eq s hsI]; exact hv1'_vel s hsI)
      have hCZ_le : (C_CZ0 * (k : ℝ)) ^ (k : ℝ) ≤ (C_CZ * (k : ℝ)) ^ k := by
        rw [Real.rpow_natCast]
        have heven : (C_CZ0 * (k : ℝ)) ^ k = |C_CZ0 * (k : ℝ)| ^ k := by
          dsimp only [k]; rw [pow_mul, pow_mul, sq_abs]
        rw [heven, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ))]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) k
      have ha_pos : 0 < lv.amp D.F := div_pos (mul_pos hH_pos hs.w_pos) (lv_R_pos h.old)
      have hg_bd : ∀ z, |g_rem s z| ≤ 2 * lv.amp D.F := fun z => by
        have hq := h.rangeq s hsI z; have ht' := h.rangetail s hsI z
        have hexp : exp (-cε * lv.L) ≤ 1 := exp_le_one_iff.mpr (by nlinarith only [hcε, hs.L_gt_one])
        dsimp only [g_rem]; rw [abs_of_nonneg (by nlinarith only [ha_pos, hq.1, ht'.1])]
        nlinarith only [ha_pos, hq.2, ht'.2, hexp]
      have hg_int : ∫ z in cell, |g_rem s z| ^ (k : ℝ) ≤ 64 * (2 * lv.amp D.F) ^ k := by
        have hI_g : IntegrableOn (fun z => |g_rem s z| ^ (k : ℝ)) cell :=
          (hgrem_sm_s.continuous.abs.rpow_const fun _ => Or.inr (by positivity)).continuousOn.integrableOn_compact
            Repr.isCompact_cell
        have h1 : ∫ z in cell, |g_rem s z| ^ (k : ℝ) ≤ ∫ _z in cell, (2 * lv.amp D.F) ^ k :=
          setIntegral_mono_on hI_g (integrableOn_const (hs := Repr.isCompact_cell.measure_lt_top.ne))
            Repr.isCompact_cell.measurableSet fun z _ => by
              rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd z) k
        refine h1.trans ?_
        have hvol : (volume cell).toReal ≤ 64 := by
          rw [cell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by linarith only [pi_pos])]
          nlinarith only [pi_lt_four, pi_pos]
        rw [setIntegral_const, Measure.real_def, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hvol (pow_nonneg (by positivity) k)
      have hnu_eq : (lv.delta D.F s)⁻¹ * lv.amp D.F = lv.nu D.F s := by
        unfold Level.amp Level.delta Level.nu
        have hg0 : Frame.g D.F s ≠ 0 := (lv_g_pos h.old hsI).ne'
        have hR0 : lv.R D.F ≠ 0 := (lv_R_pos h.old).ne'
        have hw0 : lv.w ≠ 0 := hs.w_pos.ne'
        field_simp
      have hnu_le : lv.nu D.F s ≤ lv.Q ^ 5 := hdb.2.2.2.2.2
      calc (lv.delta D.F s)⁻¹ ^ k * ∫ z in cell, ((v1 s z).1 ^ 2 + (v1 s z).2 ^ 2) ^ m
          ≤ (lv.delta D.F s)⁻¹ ^ k * (2 ^ k * ∫ z in cell, ‖v1 s z‖ ^ (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hpt_le (pow_nonneg (inv_nonneg.mpr hδ.le) k)
        _ ≤ (lv.delta D.F s)⁻¹ ^ k * (2 ^ k * ((C_CZ * (k : ℝ)) ^ k * (64 * (2 * lv.amp D.F) ^ k))) := by
            have h1 := hcz.trans (mul_le_mul hCZ_le hg_int
              (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity))
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
        _ = 64 * (4 * C_CZ * (k : ℝ) * ((lv.delta D.F s)⁻¹ * lv.amp D.F)) ^ k := by
            have hrew : (4 * C_CZ * (k : ℝ) * ((lv.delta D.F s)⁻¹ * lv.amp D.F)) ^ k =
                (lv.delta D.F s)⁻¹ ^ k * 2 ^ k * (C_CZ * (k : ℝ)) ^ k * (2 * lv.amp D.F) ^ k := by
              rw [← mul_pow, ← mul_pow, ← mul_pow]
              exact congrArg (· ^ k) (by ring)
            rw [hrew]; ring
        _ ≤ 64 * (4 * C_CZ * (k : ℝ) * lv.Q ^ 5) ^ k := by
            have hnu_nn : 0 ≤ lv.nu D.F s := by
              rw [← hnu_eq]; exact mul_nonneg (inv_nonneg.mpr hδ.le) ha_pos.le
            rw [hnu_eq]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by positivity) hnu_nn)
              (mul_le_mul_of_nonneg_left hnu_le (by positivity)) k) (by norm_num)
    -- Integrate `hslice1` over `s ∈ Ioc 0 t`:
    have hint_s : ∫ s in Ioc 0 t, ∫ z in cell, (elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s) ^ k ≤
        t * (64 * (4 * C_CZ * (k : ℝ) * lv.Q ^ 5) ^ k) := by
      have h1 := setIntegral_mono_on hF1k_int_prod'.integral_prod_left
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hslice1
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith only [ht_pos]),
        sub_zero, smul_eq_mul] at h1
      exact h1
    calc ∫ z in cell, (I1 z) ^ k
        ≤ t ^ (k - 1) * ∫ s in Ioc 0 t, ∫ z in cell,
            (elen (v1 s (backFlow D.u t s z)) / lv.delta D.F s) ^ k := by rw [← hswap]; exact hjensen
      _ ≤ t ^ (k - 1) * (t * (64 * (4 * C_CZ * (k : ℝ) * lv.Q ^ 5) ^ k)) :=
          mul_le_mul_of_nonneg_left hint_s (pow_nonneg ht_pos.le _)
      _ = 64 * (t * (4 * C_CZ * (k : ℝ) * lv.Q ^ 5)) ^ k := by
          have htk : t ^ (k - 1) * t = t ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          rw [mul_pow t (4 * C_CZ * (k : ℝ) * lv.Q ^ 5) k, ← htk]; ring
      _ ≤ 64 * (4 * C_CZ * (k : ℝ) * lv.Q ^ 6) ^ k := by
          have htQ : t ≤ lv.Q := ht.2.trans hs.T_le_Q
          have h1 : t * (4 * C_CZ * (k : ℝ) * lv.Q ^ 5) ≤ 4 * C_CZ * (k : ℝ) * lv.Q ^ 6 := by
            have := mul_le_mul_of_nonneg_right htQ (by positivity : (0 : ℝ) ≤ 4 * C_CZ * (k : ℝ) * lv.Q ^ 5)
            linarith only [this, show lv.Q * (4 * C_CZ * (k : ℝ) * lv.Q ^ 5) = 4 * C_CZ * (k : ℝ) * lv.Q ^ 6 by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 k) (by norm_num)
  -- Bound `∫ z in cell, (I2 z) ^ 2` via Jensen + Tonelli + `flow_integral_eq` + `velOf_L2_le` + `old_mass_proof`:
  have hI2_sq_bd : ∫ z in cell, (I2 z) ^ 2 ≤ lv.Q ^ 2 * (δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2)) := by
    have hI2_int : IntegrableOn (fun z => (I2 z) ^ 2) cell :=
      (hI2_cont.pow 2).integrableOn_compact Repr.isCompact_cell
    have hF2_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
        (elen (v2 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) ^ 2) (Icc 0 t ×ˢ cell) :=
      hf2_cont.pow 2
    have hF2_int_prod : IntegrableOn (fun p : ℝ × (ℝ × ℝ) =>
        (elen (v2 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) ^ 2) (Ioc 0 t ×ˢ cell) :=
      (hF2_cont.integrableOn_compact (isCompact_Icc.prod Repr.isCompact_cell)).mono_set
        (prod_mono Ioc_subset_Icc_self Subset.rfl)
    have hF2_int_prod' : Integrable (fun p : ℝ × (ℝ × ℝ) =>
        (elen (v2 p.1 (backFlow D.u t p.1 p.2)) / lv.delta D.F p.1) ^ 2)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict cell)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hF2_int_prod
    have hswap : ∫ z in cell, ∫ s in Ioc 0 t,
          (elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s) ^ 2 =
        ∫ s in Ioc 0 t, ∫ z in cell,
          (elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s) ^ 2 :=
      (MeasureTheory.integral_integral_swap (μ := volume.restrict (Ioc 0 t))
        (ν := volume.restrict cell) (f := fun s z => (elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s) ^ 2)
        hF2_int_prod').symm
    have hjensen : ∫ z in cell, (I2 z) ^ 2 ≤
        t * ∫ z in cell, ∫ s in Ioc 0 t,
          (elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s) ^ 2 := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hI2_int (hF2_int_prod'.integral_prod_right.const_mul _)
        Repr.isCompact_cell.measurableSet fun z hz => ?_
      have h1 := jensen_interval_pow_le ht_pos
        (hf2_cont.comp (continuousOn_id.prodMk continuousOn_const) fun s hs' => ⟨hs', hz⟩)
        (fun s hs' => div_nonneg (elen_nonneg _) (lv_delta_pos h.old hs.w_pos (hsub0t hs')).le) (by norm_num : 1 ≤ 2)
      simp only [Nat.reduceSub, pow_one] at h1
      conv_rhs at h1 => rw [intervalIntegral.integral_of_le ht_pos.le]
      exact h1
    have hslice2 : ∀ s ∈ Ioc 0 t,
        ∫ z in cell, (elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s) ^ 2 ≤
          (δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2)) := by
      intro s hs'
      have hsI0t : s ∈ Icc 0 t := Ioc_subset_Icc_self hs'
      have hsI : s ∈ Icc 0 lv.T := hsub0t hsI0t
      have hδ := lv_delta_pos h.old hs.w_pos hsI
      have hdb := delta_bounds_of_scales h.old hs hsI
      have hBpos : 0 < lv.Bstar D.F s := zero_lt_one.trans_le hdb.2.2.2.1
      have hpull : ∫ z in cell, (elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s) ^ 2 =
          (lv.delta D.F s)⁻¹ ^ 2 * ∫ z in cell, ((v2 s (backFlow D.u t s z)).1 ^ 2 +
            (v2 s (backFlow D.u t s z)).2 ^ 2) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun Repr.isCompact_cell.measurableSet fun z _ => ?_
        rw [div_pow, div_eq_inv_mul, inv_pow, elen, Real.sq_sqrt (by positivity)]
      rw [hpull]
      obtain ⟨w2, hw2_sm, hw2_spec⟩ := exists_velocity (hPin_props s hsI).1 (hPin_props s hsI).2.1
      have hv2s_sm : ContDiff ℝ ∞ (v2 s) := by dsimp only [v2]; rw [velOf_eq hw2_spec]; exact hw2_sm
      have hv2s_per : Periodic2 (v2 s) := by dsimp only [v2]; rw [velOf_eq hw2_spec]; exact hw2_spec.2.1
      have hpoly_sm : ContDiff ℝ ∞ (fun w : ℝ × ℝ => (v2 s w).1 ^ 2 + (v2 s w).2 ^ 2) :=
        ((contDiff_fst.comp hv2s_sm).pow 2).add ((contDiff_snd.comp hv2s_sm).pow 2)
      have hpoly_per : Periodic2 (fun w : ℝ × ℝ => (v2 s w).1 ^ 2 + (v2 s w).2 ^ 2) := fun x y =>
        ⟨by simp [(hv2s_per x y).1], by simp [(hv2s_per x y).2]⟩
      rw [flow_integral_eq hu_sm hu_per hu_div ht hsI0t hpoly_sm hpoly_per]
      have h2norm : ∫ z in cell, ((v2 s z).1 ^ 2 + (v2 s z).2 ^ 2) ≤ 2 * ∫ z in cell, ‖v2 s z‖ ^ 2 := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          (hpoly_sm.continuous.continuousOn.integrableOn_compact Repr.isCompact_cell)
          ((hv2s_sm.continuous.norm.pow 2).continuousOn.integrableOn_compact Repr.isCompact_cell |>.const_mul 2)
          Repr.isCompact_cell.measurableSet fun z _ => ?_
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : (v2 s z).1 ^ 2 ≤ max |(v2 s z).1| |(v2 s z).2| ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
        have h2 : (v2 s z).2 ^ 2 ≤ max |(v2 s z).1| |(v2 s z).2| ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
        linarith only [h1, h2]
      have hl2 := velOf_L2_le (hPin_props s hsI).1 (hPin_props s hsI).2.1
      have hPin_L2 : ∫ z in cell, (P_in s z) ^ 2 ≤ M_P * exp (-M ^ 2) := by
        have hOm_meas : MeasurableSet (lv.OmegaPhys D.F s Ds) :=
          ((isOpen_lt ((continuous_fst.comp (chartInvCLM lv D.F s).continuous).abs)
              (continuous_const (y := Ds * lv.Bstar D.F s))).inter
            (isOpen_lt ((continuous_snd.comp (chartInvCLM lv D.F s).continuous).abs)
              (continuous_const (y := Ds)))).measurableSet.congr
            (by ext z; simp [Level.OmegaPhys, Level.OmegaXY, chartInvCLM_apply])
        have hOm_cell : lv.OmegaPhys D.F s Ds ⊆ cell := fun z hz => by
          have hz2 : z ∈ lv.OmegaPhys D.F s (2 * lv.Dstar) := by
            rw [← hDs_eq]; exact ⟨lt_of_lt_of_le hz.1 (mul_le_mul_of_nonneg_right (by linarith only [hDs_pos]) hBpos.le),
              lt_of_lt_of_le hz.2 (by linarith only [hDs_pos])⟩
          have hsqr := (omega_2Dstar_contained h hs hsI hz2).2.2
          have h1 := abs_le.mp hsqr.1; have h2 := abs_le.mp hsqr.2
          exact ⟨⟨by linarith only [h1.1, pi_gt_three], by linarith only [h1.2, pi_gt_three]⟩,
                 ⟨by linarith only [h2.1, pi_gt_three], by linarith only [h2.2, pi_gt_three]⟩⟩
        have hI_sq : IntegrableOn (fun z => (P_in s z) ^ 2) cell :=
          ((hPin_props s hsI).1.continuous.pow 2).continuousOn.integrableOn_compact Repr.isCompact_cell
        have hres : ∫ z in cell, (P_in s z) ^ 2 = ∫ z in lv.OmegaPhys D.F s Ds, (P_in s z) ^ 2 := by
          conv_lhs => rw [← Set.union_sdiff_cancel hOm_cell]
          rw [MeasureTheory.setIntegral_union disjoint_sdiff_self_right
            (Repr.isCompact_cell.measurableSet.diff hOm_meas)
            (hI_sq.mono_set hOm_cell) (hI_sq.mono_set Set.sdiff_subset)]
          have h0 : ∀ z ∈ cell \ lv.OmegaPhys D.F s Ds, (P_in s z) ^ 2 = 0 := fun z hz => by
            rw [(hPin_props s hsI).2.2 z hz.1]; dsimp only [φ_in]
            rw [rectCutoff_eq_zero lv hDs4_pos hBpos hz.2, zero_mul, sq, zero_mul]
          rw [setIntegral_eq_zero_of_forall_eq_zero h0, add_zero]
        rw [hres]
        have hPs_sm : ContDiff ℝ ∞ (D.Pf s) := contDiffOn_univ.mp
          (h.tP.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨hsI, mem_univ w⟩)
        have hI_P : IntegrableOn (fun z => |D.Pf s z|) (lv.OmegaPhys D.F s Ds) :=
          (hPs_sm.continuous.abs.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hOm_cell
        have hle1 : ∫ z in lv.OmegaPhys D.F s Ds, (P_in s z) ^ 2 ≤
            M_P * ∫ z in lv.OmegaPhys D.F s Ds, |D.Pf s z| := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on (hI_sq.mono_set hOm_cell) (hI_P.const_mul M_P) hOm_meas fun z hz => ?_
          rw [(hPin_props s hsI).2.2 z (hOm_cell hz)]
          have hφr := rectCutoff_range lv D.F Ds (Ds / 4) s z
          have hP_bd : |D.Pf s z| ≤ M_P := by
            have hr := h.rangeP s hsI z; rw [abs_of_nonpos hr.2]
            exact le_trans (by linarith only [hr.1]) (le_max_left _ _)
          calc (φ_in s z * D.Pf s z) ^ 2 = (φ_in s z) ^ 2 * |D.Pf s z| ^ 2 := by rw [mul_pow, sq_abs]
            _ ≤ 1 * (M_P * |D.Pf s z|) := by
                have hφ2 : (φ_in s z) ^ 2 ≤ 1 := by nlinarith only [hφr.1, hφr.2]
                have hP2 : |D.Pf s z| ^ 2 ≤ M_P * |D.Pf s z| := by
                  rw [sq]; exact mul_le_mul_of_nonneg_right hP_bd (abs_nonneg _)
                exact mul_le_mul hφ2 hP2 (sq_nonneg _) zero_le_one
            _ = M_P * |D.Pf s z| := one_mul _
        have hom_s : ∫ z in lv.OmegaPhys D.F s Ds, |D.Pf s z| ≤ exp (-M ^ 2) := by
          have hcov := integral_OmegaPhys_eq lv (lv_pos h.old hsI) hδ lv.Dstar (fun z => |D.Pf s z|)
          have h1 := hom s hsI
          rw [← hcov, ← hDs_eq, ← hM_eq] at h1
          exact h1
        exact hle1.trans (mul_le_mul_of_nonneg_left hom_s hMP_pos.le)
      have hδinv : (lv.delta D.F s)⁻¹ ^ 2 ≤ (δmin⁻¹) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) (inv_anti₀ hδmin_pos hdb.1) 2
      have htot : ∫ z in cell, ((v2 s z).1 ^ 2 + (v2 s z).2 ^ 2) ≤ 2 * M_P * exp (-M ^ 2) := by
        have h1 := h2norm.trans (mul_le_mul_of_nonneg_left (hl2.trans hPin_L2) (by norm_num))
        linarith only [h1]
      exact mul_le_mul hδinv htot (integral_nonneg fun _ => by positivity) (by positivity)
    have hint_s : ∫ s in Ioc 0 t, ∫ z in cell, (elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s) ^ 2 ≤
        t * ((δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2))) := by
      have h1 := setIntegral_mono_on hF2_int_prod'.integral_prod_left
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hslice2
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith only [ht_pos]),
        sub_zero, smul_eq_mul] at h1
      exact h1
    have htQ : t ≤ lv.Q := ht.2.trans hs.T_le_Q
    have ht2 : t * t ≤ lv.Q ^ 2 := by rw [sq]; exact mul_le_mul htQ htQ ht_pos.le hQ_pos.le
    calc ∫ z in cell, (I2 z) ^ 2
        ≤ t * ∫ s in Ioc 0 t, ∫ z in cell, (elen (v2 s (backFlow D.u t s z)) / lv.delta D.F s) ^ 2 := by
          rw [← hswap]; exact hjensen
      _ ≤ t * (t * ((δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2)))) := mul_le_mul_of_nonneg_left hint_s ht_pos.le
      _ = (t * t) * ((δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2))) := by ring
      _ ≤ lv.Q ^ 2 * ((δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2))) :=
          mul_le_mul_of_nonneg_right ht2 (by positivity)
      _ = lv.Q ^ 2 * (δmin⁻¹) ^ 2 * (2 * M_P * exp (-M ^ 2)) := by ring
  -- Combine Markov bounds: `∫_S q t z ≤ (M^4)^{-k} * ∫_{cell} I1^k + ∫_{cell} I2^2 ≤ exp (-M^{3/2})`!
  let S_set : Set (ℝ × ℝ) := {z ∈ cell | |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2| ≤ D50 ∧
      M ^ 5 ≤ |(lv.chartInv D.F t z).2|}
  have hS_meas : MeasurableSet S_set := by
    have hc1 : Continuous (fun z : ℝ × ℝ => |(lv.chartInv D.F t z).1| + |(lv.chartInv D.F t z).2|) := by
      simp_rw [← chartInvCLM_apply]
      exact (continuous_fst.comp (chartInvCLM lv D.F t).continuous).abs.add
        (continuous_snd.comp (chartInvCLM lv D.F t).continuous).abs
    have hc2 : Continuous (fun z : ℝ × ℝ => |(lv.chartInv D.F t z).2|) := by
      simp_rw [← chartInvCLM_apply]
      exact (continuous_snd.comp (chartInvCLM lv D.F t).continuous).abs
    exact Repr.isCompact_cell.measurableSet.inter
      ((measurableSet_le hc1.measurable measurable_const).inter (measurableSet_le measurable_const hc2.measurable))
  have hq_pt : ∀ z ∈ S_set, D.q t z ≤ (I1 z / M ^ 4) ^ k + (I2 z) ^ 2 := by
    intro z hz
    have hI1_nn : 0 ≤ I1 z := intervalIntegral.integral_nonneg ht_pos.le fun s hs' =>
      div_nonneg (elen_nonneg _) (lv_delta_pos h.old hs.w_pos (hsub0t hs')).le
    have hI2_nn : 0 ≤ I2 z := intervalIntegral.integral_nonneg ht_pos.le fun s hs' =>
      div_nonneg (elen_nonneg _) (lv_delta_pos h.old hs.w_pos (hsub0t hs')).le
    by_cases h1 : M ^ 4 ≤ I1 z
    · have hge1 : 1 ≤ (I1 z / M ^ 4) ^ k :=
        one_le_pow₀ ((one_le_div (pow_pos hM_pos 4)).mpr h1)
      have hq1 := (h.rangeq t ht z).2
      have hsq : 0 ≤ (I2 z) ^ 2 := sq_nonneg _
      linarith only [hge1, hq1, hsq]
    · by_cases h2 : 1 ≤ I2 z
      · have hge1 : 1 ≤ (I2 z) ^ 2 := by nlinarith only [h2]
        have hq1 := (h.rangeq t ht z).2
        have hpk : 0 ≤ (I1 z / M ^ 4) ^ k := pow_nonneg (div_nonneg hI1_nn (pow_nonneg hM_pos.le 4)) k
        linarith only [hge1, hq1, hpk]
      · push Not at h1 h2
        rw [hgood_zero z hz h1 h2]
        positivity
  have hqs_sm : ContDiff ℝ ∞ (D.q t) := contDiffOn_univ.mp
    (h.tq.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) fun w _ => ⟨ht, mem_univ w⟩)
  have hS_sub_cell : S_set ⊆ cell := fun z hz => hz.1
  have hI_q : IntegrableOn (D.q t) S_set :=
    (hqs_sm.continuous.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hS_sub_cell
  have hI_rhs : IntegrableOn (fun z => (I1 z / M ^ 4) ^ k + (I2 z) ^ 2) cell :=
    (((hI1_cont.div_const (M ^ 4)).pow k).add (hI2_cont.pow 2)).integrableOn_compact Repr.isCompact_cell
  have hmarkov : ∫ z in S_set, D.q t z ≤
      ((M ^ 4) ^ k)⁻¹ * (∫ z in cell, (I1 z) ^ k) + ∫ z in cell, (I2 z) ^ 2 := by
    have h1 := setIntegral_mono_on hI_q (hI_rhs.mono_set hS_sub_cell) hS_meas hq_pt
    have h2 := setIntegral_mono_set hI_rhs
      (Filter.Eventually.of_forall fun z => by
        have h1' : 0 ≤ (I1 z / M ^ 4) ^ k := by
          dsimp only [k]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) m
        positivity)
      (MeasureTheory.ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr hS_sub_cell]; simp))
    have hI1k_c : IntegrableOn (fun z => (I1 z / M ^ 4) ^ k) cell :=
      ((hI1_cont.div_const (M ^ 4)).pow k).integrableOn_compact Repr.isCompact_cell
    have hI2sq_c : IntegrableOn (fun z => (I2 z) ^ 2) cell :=
      (hI2_cont.pow 2).integrableOn_compact Repr.isCompact_cell
    rw [integral_add hI1k_c hI2sq_c] at h2
    have hpull : ∫ z in cell, (I1 z / M ^ 4) ^ k = ((M ^ 4) ^ k)⁻¹ * ∫ z in cell, (I1 z) ^ k := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun Repr.isCompact_cell.measurableSet fun z _ => ?_
      rw [div_pow, div_eq_inv_mul]
    rw [hpull] at h2
    exact h1.trans h2
  -- Final arithmetic delegated to `confine_final_arith`
  have h64C : 64 * C_CZ ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hQ_ge_B hQ_le_M)
  have h4MP : 4 * M_P ≤ lv.Q := by
    have hMP_B : 16 * M_P ≤ B_const :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith only [hMP_B, hQ_ge_B, hMP_pos]
  have hQ6_sqrt : lv.Q ^ 6 ≤ √M := by
    rw [hM_eq, sqrt_calM_eq_Q_pow lv hQ_pos.le]
    have hle : (6 : ℕ) ≤ 5000 := by decide
    generalize (5000 : ℕ) = N at hle ⊢
    exact pow_le_pow_right₀ hQ1 hle
  have hδinv2 : (δmin⁻¹) ^ 2 ≤ exp (√M / 10) := by
    have heq : (δmin⁻¹) ^ 2 = exp (2 * ((K.C + 2) * lv.l)) := by
      dsimp only [δmin]
      rw [sq, ← exp_neg, ← exp_add]
      exact congrArg exp (by ring)
    rw [heq]; exact exp_le_exp.mpr (by nlinarith only [hl_sqrtM, K.c_pos, K.c_le_C, hs.l_gt_one])
  exact confine_final_arith hM_ge16 hQ_ge16 hCCZ_pos hk_ge_M2 hk_le_2M2
    hQ6_le_M hQ6_sqrt h64C h4MP hδinv2 hmarkov hI1_pow_bd hI2_sq_bd

/-! ### 3. Oriented periodic far kernel & `farXY` representation/derivatives -/

private lemma norm_le_elen_aux (z : ℝ × ℝ) : ‖z‖ ≤ elen z := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  constructor
  · calc |z.1| = √(z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
      _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg z.2])
  · calc |z.2| = √(z.2 ^ 2) := (Real.sqrt_sq_eq_abs z.2).symm
      _ ≤ √(z.1 ^ 2 + z.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg z.1])

private lemma elen_le_two_norm (z : ℝ × ℝ) : elen z ≤ 2 * ‖z‖ := by
  have h1 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h2 : |z.2| ≤ ‖z‖ := norm_snd_le z
  have hsq : z.1 ^ 2 + z.2 ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
    have ha : z.1 ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs z.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hb : z.2 ^ 2 ≤ ‖z‖ ^ 2 := by rw [← sq_abs z.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg ‖z‖]
  calc elen z = √(z.1 ^ 2 + z.2 ^ 2) := rfl
    _ ≤ √((2 * ‖z‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * ‖z‖ := Real.sqrt_sq (by positivity)

private lemma elen_smul_eq (c : ℝ) (z : ℝ × ℝ) : elen (c • z) = |c| * elen z := by
  unfold elen
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have h : (c * z.1) ^ 2 + (c * z.2) ^ 2 = c ^ 2 * (z.1 ^ 2 + z.2 ^ 2) := by ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma frame_e_sq_sum {F : ℝ → Mat2} {t : ℝ} (hg : 0 < Frame.g F t) :
    Frame.e F t 0 ^ 2 + Frame.e F t 1 ^ 2 = 1 := by
  have hgn : Frame.g F t ≠ 0 := hg.ne'
  have hdef : Frame.g F t ^ 2 = F t 0 0 ^ 2 + F t 1 0 ^ 2 := by
    unfold Frame.g; exact Real.sq_sqrt (by positivity)
  simp only [Frame.e, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hgn]
  linarith

private lemma frame_O_elen_transpose {F : ℝ → Mat2} {t : ℝ} (hg : 0 < Frame.g F t) (v : ℝ × ℝ) :
    elen (mulP (Frame.O F t).transpose v) = elen v := by
  have he := frame_e_sq_sum hg
  unfold elen mulP
  simp only [Frame.O, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  have h : (Frame.e F t 0 * v.1 + Frame.e F t 1 * v.2) ^ 2 +
      (-(Frame.e F t 1) * v.1 + Frame.e F t 0 * v.2) ^ 2 =
      (Frame.e F t 0 ^ 2 + Frame.e F t 1 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by ring
  rw [h, he, one_mul]

private lemma frame_O_elen {F : ℝ → Mat2} {t : ℝ} (hg : 0 < Frame.g F t) (v : ℝ × ℝ) :
    elen (mulP (Frame.O F t) v) = elen v := by
  have he := frame_e_sq_sum hg
  unfold elen mulP
  simp only [Frame.O, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  have h : (Frame.e F t 0 * v.1 + -(Frame.e F t 1) * v.2) ^ 2 +
      (Frame.e F t 1 * v.1 + Frame.e F t 0 * v.2) ^ 2 =
      (Frame.e F t 0 ^ 2 + Frame.e F t 1 ^ 2) * (v.1 ^ 2 + v.2 ^ 2) := by ring
  rw [h, he, one_mul]

private lemma frame_O_orth_left {F : ℝ → Mat2} {t : ℝ} (hg : 0 < Frame.g F t) :
    (Frame.O F t).transpose * Frame.O F t = 1 := by
  have he := frame_e_sq_sum hg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Frame.O, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma frame_O_orth_right {F : ℝ → Mat2} {t : ℝ} (hg : 0 < Frame.g F t) :
    Frame.O F t * (Frame.O F t).transpose = 1 := by
  have he := frame_e_sq_sum hg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Frame.O, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma frame_O_det {F : ℝ → Mat2} {t : ℝ} (hg : 0 < Frame.g F t) :
    (Frame.O F t).det = 1 := by
  have he := frame_e_sq_sum hg
  simp [Frame.O, Matrix.det_fin_two]; linarith

/-- Global Gevrey bound on `FarKernelAux.euclidFar ϱ d` valid for ALL `d > 0` and ALL `w : ℝ × ℝ`,
with constant depending ONLY on `ϱ`. -/
lemma euclidFar_bound_all (ϱ : GevreyBump) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ d : ℝ, 0 < d → ∀ (n : ℕ) (w : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) w‖ ≤
        C ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen w) ^ (n + 2) := by
  obtain ⟨CE, hCE1, hCE⟩ := KernelAux.euclidKernel_bound
  obtain ⟨C1, hC1, h1⟩ := FarKernelAux.euclidFar_unit_bound ϱ
  refine ⟨4 * CE + 9 * C1, by linarith, fun d hd n z => ?_⟩
  have hde_pos : 0 < d + elen z := add_pos_of_pos_of_nonneg hd (elen_nonneg z)
  by_cases hsmall : ‖z‖ < d / 2
  · have hopen : IsOpen (osqr (d / 2)) :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    have hmem : z ∈ osqr (d / 2) := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hsmall
      exact ⟨(le_max_left _ _).trans_lt hsmall, (le_max_right _ _).trans_lt hsmall⟩
    have hev : FarKernelAux.euclidFar ϱ d =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hopen.mem_nhds hmem] with w hw using
        FarKernelAux.euclidFar_eq_zero_of_mem_osqr ϱ hd hw
    have h0 : iteratedFDeriv ℝ n (fun _ : ℝ × ℝ => (0 : ℝ × ℝ)) = 0 := iteratedFDeriv_zero
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds, h0, Pi.zero_apply, norm_zero]
    positivity
  · push Not at hsmall
    by_cases hmid : ‖z‖ ≤ d
    · have hw : 1 / 2 ≤ ‖d⁻¹ • z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← div_eq_inv_mul,
          le_div_iff₀ hd]
        linarith
      have hde3 : d + elen z ≤ 3 * d := by
        have := elen_le_two_norm z; linarith
      refine (FarKernelAux.norm_iteratedFDeriv_euclidFar_scale ϱ hd n z).trans ?_
      refine (mul_le_mul_of_nonneg_left (h1 n (d⁻¹ • z) hw) (by positivity)).trans ?_
      rw [inv_mul_eq_div, div_le_div_iff₀ (pow_pos hd _) (pow_pos hde_pos _)]
      have h3 : (d + elen z) ^ (n + 2) ≤ 9 ^ (n + 1) * d ^ (n + 2) := by
        have h9 : (3 : ℝ) ^ (n + 2) ≤ 9 ^ (n + 1) := by
          calc (3 : ℝ) ^ (n + 2) ≤ 3 ^ (2 * (n + 1)) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 9 ^ (n + 1) := by rw [pow_mul]; norm_num
        calc (d + elen z) ^ (n + 2) ≤ (3 * d) ^ (n + 2) := by gcongr
          _ = 3 ^ (n + 2) * d ^ (n + 2) := by rw [mul_pow]
          _ ≤ 9 ^ (n + 1) * d ^ (n + 2) := by gcongr
      calc C1 ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (d + elen z) ^ (n + 2)
          ≤ C1 ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (9 ^ (n + 1) * d ^ (n + 2)) := by gcongr
        _ = (9 * C1) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * d ^ (n + 2) := by rw [mul_pow]; ring
        _ ≤ (4 * CE + 9 * C1) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * d ^ (n + 2) := by
            gcongr; linarith
    · push Not at hmid
      obtain ⟨r, hr, hfar⟩ := FarKernelAux.euclidFar_eq_euclidKernel_of_far ϱ hd
      have hopen : IsOpen {w : ℝ × ℝ | r * d < |w.1| ∨ r * d < |w.2|} :=
        (isOpen_lt continuous_const continuous_fst.abs).union
          (isOpen_lt continuous_const continuous_snd.abs)
      have hmem : z ∈ {w : ℝ × ℝ | r * d < |w.1| ∨ r * d < |w.2|} := by
        have hrd : r * d < d := by nlinarith
        have hlt : r * d < ‖z‖ := hrd.trans hmid
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff] at hlt
        exact hlt
      have hev : FarKernelAux.euclidFar ϱ d =ᶠ[𝓝 z] euclidKernel := by
        filter_upwards [hopen.mem_nhds hmem] with w hw using hfar w hw
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds]
      have hz0 : z ≠ 0 := norm_pos_iff.1 (hd.trans hmid)
      have hez_pos : 0 < elen z := elen_pos hz0
      refine (hCE n z hz0).trans ?_
      have hde2 : d + elen z ≤ 2 * elen z := by
        have := norm_le_elen_aux z; linarith
      have hfac : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
        nlinarith
      have h4 : (2 : ℝ) ^ (n + 2) ≤ 4 ^ (n + 1) := by
        calc (2 : ℝ) ^ (n + 2) ≤ 2 ^ (2 * (n + 1)) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
          _ = 4 ^ (n + 1) := by rw [pow_mul]; norm_num
      rw [div_le_div_iff₀ (pow_pos hez_pos _) (pow_pos hde_pos _)]
      have hez_pow : 0 ≤ elen z ^ (n + 2) := (pow_pos hez_pos _).le
      calc CE ^ (n + 1) * (n.factorial : ℝ) * (d + elen z) ^ (n + 2)
          ≤ CE ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (2 * elen z) ^ (n + 2) := by gcongr
        _ = (2 ^ (n + 2) * CE ^ (n + 1)) * (n.factorial : ℝ) ^ 2 * elen z ^ (n + 2) := by
            rw [mul_pow]; ring
        _ ≤ (4 ^ (n + 1) * CE ^ (n + 1)) * (n.factorial : ℝ) ^ 2 * elen z ^ (n + 2) := by
            gcongr
        _ = (4 * CE) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * elen z ^ (n + 2) := by
            rw [mul_pow]
        _ ≤ (4 * CE + 9 * C1) ^ (n + 1) * (n.factorial : ℝ) ^ 2 * elen z ^ (n + 2) := by
            gcongr; linarith

lemma Gcut_scale (ϱ : GevreyBump) {s dd : ℝ} (hs : 0 < s) (u : ℝ × ℝ) :
    Gcut ϱ (s * dd) (s • u) = s⁻¹ * Gcut ϱ dd u := by
  simp only [Gcut, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [mul_div_mul_left _ _ hs.ne', mul_div_mul_left _ _ hs.ne']
  have hsq : (s * u.1) ^ 2 + (s * u.2) ^ 2 = s ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  by_cases h0 : √(u.1 ^ 2 + u.2 ^ 2) = 0
  · simp [h0]
  · field_simp [hs.ne', pi_ne_zero, h0]

lemma nearKernel_scale (ϱ : GevreyBump) {s dd : ℝ} (hs : 0 < s) (hdd : 0 < dd) (u : ℝ × ℝ) :
    nearKernel ϱ (s * dd) (s • u) = (s ^ 2)⁻¹ • nearKernel ϱ dd u := by
  by_cases hu : u = 0
  · subst hu
    rw [smul_zero, FarKernelAux.nearKernel_zero ϱ (mul_pos hs hdd),
      FarKernelAux.nearKernel_zero ϱ hdd, smul_zero]
  · have hsu : s • u ≠ 0 := smul_ne_zero hs.ne' hu
    have hdiff_s : DifferentiableAt ℝ (Gcut ϱ (s * dd)) (s • u) := by
      have hG : Gcut ϱ (s * dd) = FarKernelAux.bumpProd ϱ (s * dd) * FarKernelAux.euclidPot :=
        funext (FarKernelAux.Gcut_eq_mul ϱ (s * dd))
      rw [hG]
      exact ((FarKernelAux.hasFDerivAt_bumpProd ϱ (d := s * dd) (s • u)).mul
        (FarKernelAux.hasFDerivAt_euclidPot hsu)).differentiableAt
    have hdiff_1 : DifferentiableAt ℝ (Gcut ϱ dd) u := by
      have hG : Gcut ϱ dd = FarKernelAux.bumpProd ϱ dd * FarKernelAux.euclidPot :=
        funext (FarKernelAux.Gcut_eq_mul ϱ dd)
      rw [hG]
      exact ((FarKernelAux.hasFDerivAt_bumpProd ϱ (d := dd) u).mul
        (FarKernelAux.hasFDerivAt_euclidPot hu)).differentiableAt
    have hcomp : (fun v : ℝ × ℝ => Gcut ϱ (s * dd) (s • v)) = fun v => s⁻¹ * Gcut ϱ dd v :=
      funext (Gcut_scale ϱ hs)
    have hd1 : HasFDerivAt (fun v : ℝ × ℝ => Gcut ϱ (s * dd) (s • v))
        ((fderiv ℝ (Gcut ϱ (s * dd)) (s • u)).comp (s • ContinuousLinearMap.id ℝ (ℝ × ℝ))) u :=
      hdiff_s.hasFDerivAt.comp u ((hasFDerivAt_id u).const_smul s)
    have hd2 : HasFDerivAt (fun v : ℝ × ℝ => Gcut ϱ (s * dd) (s • v))
        (s⁻¹ • fderiv ℝ (Gcut ϱ dd) u) u := by
      rw [hcomp]
      exact hdiff_1.hasFDerivAt.const_mul s⁻¹
    have heq := hd1.unique hd2
    have hfd : ∀ v : ℝ × ℝ,
        fderiv ℝ (Gcut ϱ (s * dd)) (s • u) v = (s ^ 2)⁻¹ * fderiv ℝ (Gcut ϱ dd) u v := by
      intro v
      have hv := congrArg (fun L => L v) heq
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at hv
      have := congrArg (s⁻¹ * ·) hv
      field_simp [hs.ne'] at this ⊢
      linarith
    ext <;> simp [nearKernel, hfd, mul_neg]

lemma Gcut_zero_of_not_mem_sqr (ϱ : GevreyBump) {dd : ℝ} (hdd : 0 < dd)
    {w : ℝ × ℝ} (hw : w ∉ sqr dd) : Gcut ϱ dd w = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  simp only [sqr, mem_ofPred_eq, not_and_or, not_le] at hw
  unfold Gcut
  rcases hw with h1 | h2
  · have hge : r ≤ |w.1 / dd| := by
      rw [abs_div, abs_of_pos hdd, le_div_iff₀ hdd]; nlinarith
    simp [hsupp _ hge]
  · have hge : r ≤ |w.2 / dd| := by
      rw [abs_div, abs_of_pos hdd, le_div_iff₀ hdd]; nlinarith
    simp [hsupp _ hge]

lemma nearKernel_zero_of_not_mem_sqr (ϱ : GevreyBump) {dd : ℝ} (hdd : 0 < dd)
    {w : ℝ × ℝ} (hw : w ∉ sqr dd) : nearKernel ϱ dd w = 0 := by
  obtain ⟨r, hr, hsupp⟩ := ϱ.support
  simp only [sqr, mem_ofPred_eq, not_and_or, not_le] at hw
  have hopen : IsOpen {z : ℝ × ℝ | r * dd < |z.1| ∨ r * dd < |z.2|} :=
    (isOpen_lt continuous_const continuous_fst.abs).union
      (isOpen_lt continuous_const continuous_snd.abs)
  have hmem : w ∈ {z : ℝ × ℝ | r * dd < |z.1| ∨ r * dd < |z.2|} := by
    have hrd : r * dd < dd := by nlinarith
    rcases hw with h1 | h2
    · exact Or.inl (hrd.trans h1)
    · exact Or.inr (hrd.trans h2)
  have hev : Gcut ϱ dd =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    unfold Gcut
    rcases hz with h1 | h2
    · have hge : r ≤ |z.1 / dd| := by
        rw [abs_div, abs_of_pos hdd, le_div_iff₀ hdd]; linarith
      simp [hsupp _ hge]
    · have hge : r ≤ |z.2 / dd| := by
        rw [abs_div, abs_of_pos hdd, le_div_iff₀ hdd]; linarith
      simp [hsupp _ hge]
  have hfd : fderiv ℝ (Gcut ϱ dd) w = 0 := by
    rw [hev.fderiv_eq, fderiv_fun_const]; rfl
  simp [nearKernel, hfd]

lemma integral_comp_smul_plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (f : ℝ × ℝ → E) :
    ∫ w : ℝ × ℝ, f (s • w) = (s ^ 2)⁻¹ • ∫ y : ℝ × ℝ, f y := by
  have h1 := Measure.integral_comp_smul (μ := (volume : Measure (ℝ × ℝ))) (f := f) s
  rw [Module.finrank_prod, Module.finrank_self, show (1 + 1 : ℕ) = 2 by norm_num,
    abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))] at h1
  exact h1

lemma setIntegral_image_smul_plane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (f : ℝ × ℝ → E) :
    ∫ y in (fun w : ℝ × ℝ => s • w) '' A, f y = s ^ 2 • ∫ w in A, f (s • w) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun w => s • w
  have hinj : InjOn g A := fun x _ y _ hxy => smul_right_injective (ℝ × ℝ) hs.ne' hxy
  have hfd : ∀ w ∈ A, HasFDerivWithinAt g (s • ContinuousLinearMap.id ℝ (ℝ × ℝ)) A w := fun w _ =>
    ((hasFDerivAt_id w).const_smul s).hasFDerivWithinAt
  have hdet : |(s • ContinuousLinearMap.id ℝ (ℝ × ℝ)).det| = s ^ 2 := by
    have heqL : (s • ContinuousLinearMap.id ℝ (ℝ × ℝ)).toLinearMap =
        (mulPCLM (s • (1 : Mat2))).toLinearMap := by
      ext <;> simp [mulPCLM]
    rw [ContinuousLinearMap.det, heqL, det_mulPCLM]
    simp [sq]
  have h := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hA hfd hinj f
  simp only [hdet] at h
  rw [h, integral_smul]

/-- For any `C^∞` function `h` on `ℝ²` and any `dd > 0`, `Kd ϱ dd h p` equals the convergent
principal-value integral over `sqr dd` with `nearKernel ϱ dd`. -/
lemma Kd_repr_sqr (ϱ : GevreyBump) {dd : ℝ} (hdd : 0 < dd)
    {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (p : ℝ × ℝ) :
    IntegrableOn (fun w => (h (p - w) - h p) • nearKernel ϱ dd w) (sqr dd) ∧
      Kd ϱ dd h p = ∫ w in sqr dd, (h (p - w) - h p) • nearKernel ϱ dd w := by
  let s : ℝ := 16 * dd
  have hs : 0 < s := by positivity
  have hdd_eq : s * (1 / 16) = dd := by dsimp only [s]; ring
  let φ : ℝ × ℝ → ℝ := fun u => FarKernelAux.bumpProd ϱ (1 / 2) u * h (p + s • u)
  have hφ_sm : ContDiff ℝ ∞ φ := by
    have hbp : ContDiff ℝ ∞ (FarKernelAux.bumpProd ϱ (1 / 2)) :=
      (ϱ.smooth.comp (contDiff_fst.div_const (1 / 2))).mul
        (ϱ.smooth.comp (contDiff_snd.div_const (1 / 2)))
    have haff : ContDiff ℝ ∞ (fun u : ℝ × ℝ => p + s • u) :=
      contDiff_const.add (contDiff_id.const_smul s)
    exact hbp.mul (hh.comp haff)
  have hφ_supp : ∀ u ∉ sqr (1 / 2), φ u = 0 := by
    intro u hu
    obtain ⟨r, hr, hsupp⟩ := ϱ.support
    simp only [sqr, mem_ofPred_eq, not_and_or, not_le] at hu
    dsimp only [φ, FarKernelAux.bumpProd]
    rcases hu with h1 | h2
    · have hge : r ≤ |u.1 * 2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have h0 : ϱ.toFun (u.1 / (1 / 2)) = 0 := by
        rw [show u.1 / (1 / 2 : ℝ) = u.1 * 2 by ring]; exact hsupp _ hge
      rw [h0, zero_mul, zero_mul]
    · have hge : r ≤ |u.2 * 2| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have h0 : ϱ.toFun (u.2 / (1 / 2)) = 0 := by
        rw [show u.2 / (1 / 2 : ℝ) = u.2 * 2 by ring]; exact hsupp _ hge
      rw [h0, mul_zero, zero_mul]
  obtain ⟨hg_sm, hg_per, hg_cell⟩ := periodize_contDiff_and_periodic hφ_sm hφ_supp
  let g : ℝ × ℝ → ℝ := periodize φ
  have hg_eq : ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 / 4 → g u = h (p + s • u) := by
    intro u hu
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hu
    have hu_cell : u ∈ cell :=
      ⟨⟨by linarith [pi_gt_three, (abs_le.mp hu.1).1], by linarith [pi_gt_three, (abs_le.mp hu.1).2]⟩,
       ⟨by linarith [pi_gt_three, (abs_le.mp hu.2).1], by linarith [pi_gt_three, (abs_le.mp hu.2).2]⟩⟩
    rw [show g u = periodize φ u from rfl, hg_cell u hu_cell]
    dsimp only [φ, FarKernelAux.bumpProd]
    have h1 : |u.1 / (1 / 2)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have h2 : |u.2 / (1 / 2)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    rw [ϱ.one _ h1, ϱ.one _ h2, mul_one, one_mul]
  have hpot_eq : ∀ x : ℝ × ℝ, ‖s⁻¹ • (x - p)‖ < 1 / 16 →
      nearPotential ϱ dd h x = s * nearPotential ϱ (1 / 16) g (s⁻¹ • (x - p)) := by
    intro x hx
    set v := s⁻¹ • (x - p) with hv_def
    have hx_eq : x = p + s • v := by
      rw [hv_def, smul_inv_smul₀ hs.ne', add_sub_cancel]
    have hsub1 : nearPotential ϱ dd h x = ∫ w, Gcut ϱ dd w * h (x - w) := by
      unfold nearPotential
      simpa using MeasureTheory.integral_sub_left_eq_self (fun w => Gcut ϱ dd w * h (x - w)) volume x
    have hsub2 : nearPotential ϱ (1 / 16) g v = ∫ u, Gcut ϱ (1 / 16) u * g (v - u) := by
      unfold nearPotential
      simpa using MeasureTheory.integral_sub_left_eq_self (fun u => Gcut ϱ (1 / 16) u * g (v - u)) volume v
    rw [hsub1, hsub2]
    have hsc := integral_comp_smul_plane hs (fun w => Gcut ϱ dd w * h (x - w))
    have hsc' : ∫ w, Gcut ϱ dd w * h (x - w) = s ^ 2 * ∫ u, Gcut ϱ dd (s • u) * h (x - s • u) := by
      have h1 := congrArg (s ^ 2 * ·) hsc
      simp only [smul_eq_mul] at h1
      rw [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hs).ne', one_mul] at h1
      exact h1.symm
    rw [hsc']
    have hcongr : ∀ u : ℝ × ℝ,
        Gcut ϱ dd (s • u) * h (x - s • u) = s⁻¹ * (Gcut ϱ (1 / 16) u * g (v - u)) := by
      intro u
      rw [← hdd_eq, Gcut_scale ϱ hs u]
      by_cases hu : u ∈ sqr (1 / 16)
      · have hu_norm : ‖u‖ ≤ 1 / 16 := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hu.1 hu.2
        have hvu : ‖v - u‖ ≤ 1 / 4 := by
          calc ‖v - u‖ ≤ ‖v‖ + ‖u‖ := norm_sub_le v u
            _ ≤ 1 / 16 + 1 / 16 := by linarith
            _ ≤ 1 / 4 := by norm_num
        rw [hg_eq (v - u) hvu, hx_eq, show p + s • v - s • u = p + s • (v - u) by
          rw [smul_sub]; abel]
        ring
      · have hG0 : Gcut ϱ (1 / 16) u = 0 := Gcut_zero_of_not_mem_sqr ϱ (by norm_num) hu
        rw [hG0]; ring
    simp_rw [hcongr, integral_const_mul]
    field_simp [hs.ne']
  have hfd_eq : fderiv ℝ (nearPotential ϱ dd h) p = fderiv ℝ (nearPotential ϱ (1 / 16) g) 0 := by
    have hcont_aff : Continuous (fun x : ℝ × ℝ => ‖s⁻¹ • (x - p)‖) :=
      ((continuous_id.sub continuous_const).const_smul s⁻¹).norm
    have hopen : IsOpen {x : ℝ × ℝ | ‖s⁻¹ • (x - p)‖ < 1 / 16} :=
      isOpen_lt hcont_aff continuous_const
    have hmem : p ∈ {x : ℝ × ℝ | ‖s⁻¹ • (x - p)‖ < 1 / 16} := by simp
    have hev : nearPotential ϱ dd h =ᶠ[𝓝 p]
        fun x => s * nearPotential ϱ (1 / 16) g (s⁻¹ • (x - p)) := by
      filter_upwards [hopen.mem_nhds hmem] with x hx using hpot_eq x hx
    rw [hev.fderiv_eq]
    have hdiff0 : DifferentiableAt ℝ (nearPotential ϱ (1 / 16) g) 0 := by
      obtain ⟨M1, _, hg'bdd⟩ := FarKernelAux.periodic2_continuous_bdd (hg_sm.continuous_fderiv (by simp))
        (FarKernelAux.periodic2_fderiv hg_per)
      have hGint : Integrable (Gcut ϱ (1 / 16)) := by
        have hc := FarKernelAux.integrableOn_Gcut_cell ϱ (d := 1 / 16)
        rw [← integrable_indicator_iff Repr.measurableSet_cell] at hc
        refine hc.congr (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ cell
        · simp [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]
          exact (FarKernelAux.Gcut_zero_of_not_mem_cell ϱ (by norm_num) (by norm_num) hy).symm
      have heq_pot : nearPotential ϱ (1 / 16) g = fun z => ∫ y, Gcut ϱ (1 / 16) y * g (z - y) := by
        funext z; unfold nearPotential
        simpa using MeasureTheory.integral_sub_left_eq_self (fun y => Gcut ϱ (1 / 16) y * g (z - y)) volume z
      rw [heq_pot]
      have hfd0 := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
        (F := fun z y => Gcut ϱ (1 / 16) y * g (z - y))
        (F' := fun z y => Gcut ϱ (1 / 16) y • fderiv ℝ g (z - y))
        (x₀ := (0 : ℝ × ℝ)) (s := univ) (bound := fun y => ‖Gcut ϱ (1 / 16) y‖ * M1)
        univ_mem
        (Filter.Eventually.of_forall fun z =>
          hGint.aestronglyMeasurable.mul
            (hg_sm.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (by
          obtain ⟨M0, _, hg0bdd⟩ := FarKernelAux.periodic2_continuous_bdd hg_sm.continuous hg_per
          refine Integrable.mono' (hGint.norm.const_mul M0)
            (hGint.aestronglyMeasurable.mul
              (hg_sm.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
            (ae_of_all _ fun y => by
              rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hg0bdd _) (norm_nonneg _)))
        (hGint.aestronglyMeasurable.smul
          ((hg_sm.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (ae_of_all _ fun y z _ => by
          rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hg'bdd _) (norm_nonneg _))
        (hGint.norm.mul_const M1)
        (ae_of_all _ fun y z _ => by
          have hd1 := ((hg_sm.differentiable (by simp) _).hasFDerivAt.comp z
            ((hasFDerivAt_id z).sub_const y)).const_mul (Gcut ϱ (1 / 16) y)
          simpa using hd1)
      exact hfd0.differentiableAt
    have haff : HasFDerivAt (fun x : ℝ × ℝ => s⁻¹ • (x - p))
        (s⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
      ((hasFDerivAt_id p).sub_const p).const_smul s⁻¹
    have hdiff_at : HasFDerivAt (nearPotential ϱ (1 / 16) g)
        (fderiv ℝ (nearPotential ϱ (1 / 16) g) 0) (s⁻¹ • (p - p)) := by
      simpa [sub_self] using hdiff0.hasFDerivAt
    have hcomp := (hdiff_at.comp p haff).const_mul s
    change fderiv ℝ (fun y => s * (nearPotential ϱ (1 / 16) g ∘ fun x => s⁻¹ • (x - p)) y) p = _
    rw [hcomp.fderiv]
    ext <;> simp [← mul_assoc, mul_inv_cancel₀ hs.ne']
  have hKd_eq : Kd ϱ dd h p = Kd ϱ (1 / 16) g 0 := by simp [Kd, hfd_eq]
  obtain ⟨hint_cell, hrepr_cell⟩ := FarKernelAux.Kd_repr_cell ϱ (d := 1 / 16) (by norm_num)
    (by norm_num) hg_sm hg_per 0
  have hsqr_sub_cell : sqr (1 / 16) ⊆ cell := by
    intro u hu
    exact ⟨⟨by linarith [pi_gt_three, (abs_le.mp hu.1).1],
            by linarith [pi_gt_three, (abs_le.mp hu.1).2]⟩,
           ⟨by linarith [pi_gt_three, (abs_le.mp hu.2).1],
            by linarith [pi_gt_three, (abs_le.mp hu.2).2]⟩⟩
  have hsqr_meas_16 : MeasurableSet (sqr (1 / 16)) := by
    have : sqr (1 / 16) = Icc (-(1 / 16 : ℝ)) (1 / 16) ×ˢ Icc (-(1 / 16 : ℝ)) (1 / 16) := by
      ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
    rw [this]; exact measurableSet_Icc.prod measurableSet_Icc
  have himg_sqr : (fun u : ℝ × ℝ => s • u) '' sqr (1 / 16) = sqr dd := by
    ext ⟨x, y⟩
    simp only [mem_image, sqr, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨u1, u2⟩, ⟨h1, h2⟩, hxy⟩
      have hx : s * u1 = x := congrArg Prod.fst hxy
      have hy : s * u2 = y := congrArg Prod.snd hxy
      rw [← hx, ← hy]
      have ha1 : |s * u1| = s * |u1| := by rw [abs_mul, abs_of_pos hs]
      have ha2 : |s * u2| = s * |u2| := by rw [abs_mul, abs_of_pos hs]
      rw [ha1, ha2, ← hdd_eq]
      exact ⟨mul_le_mul_of_nonneg_left h1 hs.le, mul_le_mul_of_nonneg_left h2 hs.le⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(s⁻¹ * x, s⁻¹ * y), ⟨?_, ?_⟩, ?_⟩
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, hdd_eq]; exact h1
      · rw [abs_mul, abs_of_pos (inv_pos.mpr hs), inv_mul_le_iff₀ hs, hdd_eq]; exact h2
      · ext <;> simp [mul_inv_cancel_left₀ hs.ne']
  have hint_16 : IntegrableOn (fun u => (h (p - s • u) - h p) • nearKernel ϱ (1 / 16) u)
      (sqr (1 / 16)) := by
    refine (hint_cell.mono_set hsqr_sub_cell).congr_fun (fun u hu => ?_) hsqr_meas_16
    have hu1 : ‖-u‖ ≤ 1 / 4 := by
      rw [norm_neg, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (max_le hu.1 hu.2).trans (by norm_num)
    have h01 : ‖(0 : ℝ × ℝ)‖ ≤ 1 / 4 := by simp
    simp only [zero_sub]
    change (g (-u) - g 0) • nearKernel ϱ (1 / 16) u = _
    rw [hg_eq (-u) hu1, hg_eq 0 h01, smul_neg, ← sub_eq_add_neg, smul_zero, add_zero]
  have hint_dd : IntegrableOn (fun w => (h (p - w) - h p) • nearKernel ϱ dd w) (sqr dd) := by
    rw [← himg_sqr]
    have hinj : InjOn (fun u : ℝ × ℝ => s • u) (sqr (1 / 16)) :=
      fun x _ y _ hxy => smul_right_injective (ℝ × ℝ) hs.ne' hxy
    have hfd : ∀ u ∈ sqr (1 / 16),
        HasFDerivWithinAt (fun u : ℝ × ℝ => s • u) (s • ContinuousLinearMap.id ℝ (ℝ × ℝ))
          (sqr (1 / 16)) u := fun u _ => ((hasFDerivAt_id u).const_smul s).hasFDerivWithinAt
    have hdet : |(s • ContinuousLinearMap.id ℝ (ℝ × ℝ)).det| = s ^ 2 := by
      have heqL : (s • ContinuousLinearMap.id ℝ (ℝ × ℝ)).toLinearMap =
          (mulPCLM (s • (1 : Mat2))).toLinearMap := by
        ext <;> simp [mulPCLM]
      rw [ContinuousLinearMap.det, heqL, det_mulPCLM]
      simp [sq]
    rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hsqr_meas_16 hfd hinj]
    simp only [hdet]
    refine hint_16.congr_fun (fun u _ => ?_) hsqr_meas_16
    rw [← hdd_eq, nearKernel_scale ϱ hs (by norm_num) u, smul_smul, smul_smul,
      mul_assoc, mul_comm (h (p - s • u) - h p), ← mul_assoc,
      mul_inv_cancel₀ (sq_pos_of_pos hs).ne', one_mul]
  refine ⟨hint_dd, ?_⟩
  rw [hKd_eq, hrepr_cell]
  have hcell_to_sqr :
      ∫ u in cell, (g (0 - u) - g 0) • nearKernel ϱ (1 / 16) u =
      ∫ u in sqr (1 / 16), (h (p - s • u) - h p) • nearKernel ϱ (1 / 16) u := by
    rw [← MeasureTheory.integral_indicator Repr.measurableSet_cell,
      ← MeasureTheory.integral_indicator hsqr_meas_16]
    congr 1; funext u
    by_cases hu : u ∈ sqr (1 / 16)
    · rw [Set.indicator_of_mem (hsqr_sub_cell hu), Set.indicator_of_mem hu]
      have hu1 : ‖-u‖ ≤ 1 / 4 := by
        rw [norm_neg, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (max_le hu.1 hu.2).trans (by norm_num)
      have h01 : ‖(0 : ℝ × ℝ)‖ ≤ 1 / 4 := by simp
      simp only [zero_sub]
      rw [hg_eq (-u) hu1, hg_eq 0 h01, smul_neg, ← sub_eq_add_neg, smul_zero, add_zero]
    · rw [Set.indicator_of_notMem hu]
      by_cases huc : u ∈ cell
      · rw [Set.indicator_of_mem huc, nearKernel_zero_of_not_mem_sqr ϱ (by norm_num) hu, smul_zero]
      · rw [Set.indicator_of_notMem huc]
  rw [hcell_to_sqr, ← himg_sqr, setIntegral_image_smul_plane hs hsqr_meas_16, ← integral_smul]
  refine setIntegral_congr_fun hsqr_meas_16 fun u _ => ?_
  rw [← hdd_eq, nearKernel_scale ϱ hs (by norm_num) u, smul_smul, smul_smul,
    mul_assoc, mul_comm (h (p - s • u) - h p), ← mul_assoc,
    mul_inv_cancel₀ (sq_pos_of_pos hs).ne', one_mul]

/-- Special-orthogonal rotation + scaling identity for `euclidKernel`. -/
lemma mulP_O_transpose_euclidKernel {F : ℝ → Mat2} {t δ : ℝ}
    (hg : 0 < Frame.g F t) (hδ : 0 < δ) (y : ℝ × ℝ) :
    mulP (Frame.O F t).transpose (euclidKernel y) =
      (δ ^ 2)⁻¹ • euclidKernel (δ⁻¹ • mulP (Frame.O F t).transpose y) := by
  have hO_elen := frame_O_elen_transpose hg y
  have hscale_elen : elen (δ⁻¹ • mulP (Frame.O F t).transpose y) = δ⁻¹ * elen y := by
    rw [elen_smul_eq, abs_of_pos (inv_pos.mpr hδ), hO_elen]
  by_cases hy : y = 0
  · subst hy
    simp [euclidKernel, mulP]
  · have hne : elen y ≠ 0 := (elen_pos hy).ne'
    unfold euclidKernel
    rw [hscale_elen]
    ext <;>
    · simp only [mulP, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Frame.O, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hδ.ne', pi_ne_zero, hne]
      ring

/-- The oriented periodic near kernel `(δ²)⁻¹ nearKernel ϱ dd (δ⁻¹ Oᵗ (wrap y₁, wrap y₂))`. -/
def nearKernelRotPer (ϱ : GevreyBump) (O : Mat2) (δ dd : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  (δ ^ 2)⁻¹ • nearKernel ϱ dd (δ⁻¹ • mulP O.transpose (wrap y.1, wrap y.2))

/-- The oriented periodic far kernel `Oᵗ k(y) - nearKernelRotPer ϱ O δ dd y`. -/
def farKernelRotPer (ϱ : GevreyBump) (O : Mat2) (δ dd : ℝ) (y : ℝ × ℝ) : ℝ × ℝ :=
  mulP O.transpose (velKernel y) - nearKernelRotPer ϱ O δ dd y

lemma farKernelRotPer_periodic (ϱ : GevreyBump) (O : Mat2) (δ dd : ℝ) :
    Periodic2 (farKernelRotPer ϱ O δ dd) := by
  intro x y
  constructor <;>
  · simp only [farKernelRotPer, nearKernelRotPer, wrap_add_two_pi]
    have h1 := velKernel_periodic x y
    first | rw [h1.1] | rw [h1.2]

private lemma abs_wrap_pi : |wrap π| = π ∧ |wrap (-π)| = π := by
  have hneg : wrap (-π) = -π := by
    unfold wrap
    have hdiv : -π / (2 * π) = -(1 / 2 : ℝ) := by field_simp [pi_ne_zero]
    rw [hdiv]
    have hr : round (-(1 / 2 : ℝ)) = 0 := by rw [round_eq]; norm_num
    rw [hr]; simp
  have hpos : wrap π = -π := by
    have := wrap_add_two_pi (-π)
    rw [show -π + 2 * π = π by ring] at this
    exact this.trans hneg
  exact ⟨by rw [hpos, abs_neg, abs_of_pos pi_pos], by rw [hneg, abs_neg, abs_of_pos pi_pos]⟩

/-- On `‖y‖ < 4` (with `2 * δ * dd ≤ 1 / 2`), `farKernelRotPer` coincides identically with
`(δ²)⁻¹ • euclidFar ϱ dd (δ⁻¹ • Oᵗ y) + Oᵗ (kernelTail y)` (no `wrap` boundary effects!). -/
lemma farKernelRotPer_eq_of_norm_lt_four (ϱ : GevreyBump) {F : ℝ → Mat2} {t δ dd : ℝ}
    (hg : 0 < Frame.g F t) (hδ : 0 < δ) (hdd : 0 < dd) (h2 : 2 * δ * dd ≤ 1 / 2)
    {y : ℝ × ℝ} (hy : ‖y‖ < 4) :
    farKernelRotPer ϱ (Frame.O F t) δ dd y =
      (δ ^ 2)⁻¹ • FarKernelAux.euclidFar ϱ dd (δ⁻¹ • mulP (Frame.O F t).transpose y) +
      mulP (Frame.O F t).transpose (kernelTail y) := by
  set O := Frame.O F t
  have hnear_eq : nearKernelRotPer ϱ O δ dd y =
      (δ ^ 2)⁻¹ • nearKernel ϱ dd (δ⁻¹ • mulP O.transpose y) := by
    unfold nearKernelRotPer
    by_cases hlt : |y.1| < π ∧ |y.2| < π
    · rw [wrap_eq_self hlt.1, wrap_eq_self hlt.2]
    · have hnot : ∀ v : ℝ × ℝ, 2 < ‖v‖ →
          nearKernel ϱ dd (δ⁻¹ • mulP O.transpose v) = 0 := by
        intro v hv
        refine nearKernel_zero_of_not_mem_sqr ϱ hdd ?_
        intro hmem
        have h1 : elen (δ⁻¹ • mulP O.transpose v) ≤ 2 * dd := by
          have hle := elen_le_two_norm (δ⁻¹ • mulP O.transpose v)
          have hnorm : ‖δ⁻¹ • mulP O.transpose v‖ ≤ dd := by
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hmem.1 hmem.2
          linarith
        have h2' : 2 < elen v := lt_of_lt_of_le hv (norm_le_elen_aux v)
        rw [elen_smul_eq, abs_of_pos (inv_pos.mpr hδ), frame_O_elen_transpose hg v,
          inv_mul_le_iff₀ hδ] at h1
        linarith
      have hge : π ≤ |y.1| ∨ π ≤ |y.2| := by
        rw [not_and_or, not_lt, not_lt] at hlt; exact hlt
      have hyn2 : 2 < ‖y‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff]
        rcases hge with h1 | h2
        · exact Or.inl (by linarith [pi_gt_three])
        · exact Or.inr (by linarith [pi_gt_three])
      have hwrap_gt2 : ∀ x : ℝ, π ≤ |x| → |x| < 4 → 2 < |wrap x| := by
        intro x h1 h2
        have hpi3 : (3 : ℝ) < π := pi_gt_three
        have hpi32 : π < 3.2 := pi_lt_d2.trans (by norm_num)
        rcases le_or_gt 0 x with hx | hx
        · rw [abs_of_nonneg hx] at h1 h2
          rcases eq_or_lt_of_le h1 with rfl | hLt
          · rw [abs_wrap_pi.1]; linarith
          · have hsub : |x - 2 * π| < π := abs_lt.mpr ⟨by linarith, by linarith⟩
            have hw : wrap x = x - 2 * π := by
              have hmod := wrap_add_two_pi (x - 2 * π)
              rw [show x - 2 * π + 2 * π = x by ring] at hmod
              rw [hmod, wrap_eq_self hsub]
            rw [hw, abs_of_neg (by linarith)]; linarith
        · rw [abs_of_neg hx] at h1 h2
          rcases eq_or_lt_of_le h1 with hEq | hLt
          · have hx_eq : x = -π := by linarith
            rw [hx_eq, abs_wrap_pi.2]; linarith
          · have hadd : |x + 2 * π| < π := abs_lt.mpr ⟨by linarith, by linarith⟩
            have hw : wrap x = x + 2 * π := by
              rw [← wrap_add_two_pi x, wrap_eq_self hadd]
            rw [hw, abs_of_pos (by linarith)]; linarith
      have hwn2 : 2 < ‖(wrap y.1, wrap y.2)‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, lt_max_iff]
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hy
        rcases hge with h1 | h2
        · exact Or.inl (hwrap_gt2 y.1 h1 hy.1)
        · exact Or.inr (hwrap_gt2 y.2 h2 hy.2)
      rw [hnot y hyn2, hnot (wrap y.1, wrap y.2) hwn2]
  unfold farKernelRotPer
  rw [hnear_eq, KernelAux.velKernel_eq_add, Pi.add_apply, mulP_add,
    mulP_O_transpose_euclidKernel hg hδ y]
  simp only [FarKernelAux.euclidFar, smul_sub]
  abel

lemma kernelTail_odd (z : ℝ × ℝ) : kernelTail (-z) = -kernelTail z := by
  have h1 := velKernel_odd z
  have h2 := KernelAux.euclidKernel_neg z
  have h3 : ∀ w, kernelTail w = velKernel w - euclidKernel w := fun w => by
    rw [KernelAux.velKernel_eq_add, Pi.add_apply, add_sub_cancel_left]
  rw [h3 (-z), h3 z, h1, h2]
  abel

lemma euclidFar_odd (ϱ : GevreyBump) {dd : ℝ} (hdd : 0 < dd) (w : ℝ × ℝ) :
    FarKernelAux.euclidFar ϱ dd (-w) = -FarKernelAux.euclidFar ϱ dd w := by
  simp only [FarKernelAux.euclidFar, KernelAux.euclidKernel_neg, FarKernelAux.nearKernel_odd ϱ hdd]
  abel

/-- Changing variables `y = lv.chart F t w` writes `Kd ϱ dd (f ∘ lv.chart F t) p` as a cell integral
against `nearKernelRotPer`. -/
private lemma Kd_chart_eq_cell (ϱ : GevreyBump) {lv : Level} {F : ℝ → Mat2} {t dd : ℝ}
    (hg : 0 < Frame.g F t) (hδ : 0 < lv.delta F t) (hdd : 0 < dd)
    (h2 : 2 * lv.delta F t * dd ≤ 1 / 2)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    let O := Frame.O F t
    let δ := lv.delta F t
    let z := lv.chart F t p
    IntegrableOn (fun y => (f (z - y) - f z) • nearKernelRotPer ϱ O δ dd y) cell ∧
      Kd ϱ dd (fun p' => f (lv.chart F t p')) p =
        ∫ y in cell, (f (z - y) - f z) • nearKernelRotPer ϱ O δ dd y := by
  intro O δ z
  have hf_chart_sm : ContDiff ℝ ∞ (fun p' => f (lv.chart F t p')) := by
    have hch : ContDiff ℝ ∞ (lv.chart F t) := by
      have heq : lv.chart F t = mulPCLM (lv.delta F t • Frame.O F t) :=
        funext fun w => by ext <;> simp [Level.chart, mulPCLM, mulP] <;> ring
      rw [heq]; exact (mulPCLM _).contDiff
    exact hf.comp hch
  obtain ⟨hKd_int_sqr, hKd_eq_sqr⟩ := Kd_repr_sqr ϱ hdd hf_chart_sm p
  have hsqr_meas : MeasurableSet (sqr dd) := by
    have : sqr dd = Icc (-dd) dd ×ˢ Icc (-dd) dd := by
      ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
    rw [this]; exact measurableSet_Icc.prod measurableSet_Icc
  have hch_inv : ∀ w, lv.chartInv F t (lv.chart F t w) = w := fun w => by
    unfold Level.chartInv Level.chart
    rw [mulP_smul, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul, ← mulP_mul,
      frame_O_orth_left hg, mulP_one]
  have hch_sub : lv.chart F t '' sqr dd ⊆ Ioo (-π) π ×ˢ Ioo (-π) π := by
    rintro _ ⟨w, hw, rfl⟩
    have hel : elen (lv.chart F t w) ≤ 2 * δ * dd := by
      have hw_el : elen w ≤ 2 * dd := by
        have := elen_le_two_norm w
        have hwn : ‖w‖ ≤ dd := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hw.1 hw.2
        linarith
      unfold Level.chart
      rw [elen_smul_eq, abs_of_pos hδ, frame_O_elen hg w]
      nlinarith
    have hnorm : ‖lv.chart F t w‖ ≤ 1 / 2 := (norm_le_elen_aux _).trans (hel.trans h2)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hnorm
    exact ⟨⟨by linarith [pi_gt_three, (abs_le.mp hnorm.1).1],
            by linarith [pi_gt_three, (abs_le.mp hnorm.1).2]⟩,
           ⟨by linarith [pi_gt_three, (abs_le.mp hnorm.2).1],
            by linarith [pi_gt_three, (abs_le.mp hnorm.2).2]⟩⟩
  have hch_sub_cell : lv.chart F t '' sqr dd ⊆ cell :=
    hch_sub.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hch_lin : ∀ a b, lv.chart F t (a - b) = lv.chart F t a - lv.chart F t b := fun a b => by
    unfold Level.chart; rw [mulP_sub, smul_sub]
  let chL : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (δ * O 0 0, δ * O 1 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (δ * O 0 1, δ * O 1 1)
  have hchL : ∀ w, chL w = lv.chart F t w := fun w => by
    ext <;> simp [chL, Level.chart, mulP, O, δ] <;> ring
  have hch_inj : InjOn (lv.chart F t) (sqr dd) := fun x _ y _ hxy => by
    have := congrArg (lv.chartInv F t) hxy; rwa [hch_inv, hch_inv] at this
  have hch_fd : ∀ w ∈ sqr dd, HasFDerivWithinAt (lv.chart F t) chL (sqr dd) w := fun w _ => by
    have : lv.chart F t = fun u => chL u := funext fun u => (hchL u).symm
    rw [this]; exact chL.hasFDerivAt.hasFDerivWithinAt
  have hch_det : |chL.det| = δ ^ 2 := by
    have heqL : chL.toLinearMap = (mulPCLM (δ • O)).toLinearMap := by
      ext <;> simp [chL, mulPCLM]
    rw [ContinuousLinearMap.det, heqL, det_mulPCLM]
    have hd : O 0 0 * O 1 1 - O 0 1 * O 1 0 = 1 := by
      have := frame_O_det hg; rwa [Matrix.det_fin_two] at this
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hval : δ * O 0 0 * (δ * O 1 1) - δ * O 0 1 * (δ * O 1 0) = δ ^ 2 := by
      linear_combination δ ^ 2 * hd
    rw [hval, abs_of_nonneg (sq_nonneg δ)]
  have hKd_img_int : IntegrableOn
      (fun y => (f (z - y) - f z) • nearKernelRotPer ϱ O δ dd y) (lv.chart F t '' sqr dd) := by
    rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hsqr_meas
      hch_fd hch_inj]
    simp only [hch_det]
    refine hKd_int_sqr.congr_fun (fun w hw => ?_) hsqr_meas
    have hmem_ioo := hch_sub ⟨w, hw, rfl⟩
    have hwr1 : wrap (lv.chart F t w).1 = (lv.chart F t w).1 :=
      wrap_eq_self (abs_lt.mpr hmem_ioo.1)
    have hwr2 : wrap (lv.chart F t w).2 = (lv.chart F t w).2 :=
      wrap_eq_self (abs_lt.mpr hmem_ioo.2)
    dsimp only [nearKernelRotPer]
    rw [hwr1, hwr2, show δ⁻¹ • mulP O.transpose (lv.chart F t w) = w from hch_inv w,
      ← hch_lin, smul_smul, smul_smul, mul_assoc, mul_comm (f (lv.chart F t (p - w)) - f z),
      ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hδ).ne', one_mul]
  have hnear_zero_outside : ∀ y ∈ cell, y ∉ lv.chart F t '' sqr dd →
      nearKernelRotPer ϱ O δ dd y = 0 := by
    intro y hyc hy_not
    by_cases hlt : |y.1| < π ∧ |y.2| < π
    · have hci_not : lv.chartInv F t y ∉ sqr dd := by
        intro hmem
        apply hy_not
        refine ⟨lv.chartInv F t y, hmem, ?_⟩
        unfold Level.chart Level.chartInv
        rw [mulP_smul, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, ← mulP_mul,
          frame_O_orth_right hg, mulP_one]
      unfold nearKernelRotPer
      rw [wrap_eq_self hlt.1, wrap_eq_self hlt.2]
      change (δ ^ 2)⁻¹ • nearKernel ϱ dd (lv.chartInv F t y) = 0
      rw [nearKernel_zero_of_not_mem_sqr ϱ hdd hci_not, smul_zero]
    · have hge : π ≤ |y.1| ∨ π ≤ |y.2| := by rw [not_and_or, not_lt, not_lt] at hlt; exact hlt
      have hwn : π ≤ ‖(wrap y.1, wrap y.2)‖ := by
        have hwr_pi : ∀ x : ℝ, |x| = π → |wrap x| = π := fun x hx => by
          rcases (abs_eq pi_pos.le).mp hx with rfl | rfl
          · exact abs_wrap_pi.1
          · exact abs_wrap_pi.2
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, le_max_iff]
        rcases hge with h1 | h2
        · exact Or.inl (by rw [hwr_pi y.1 (le_antisymm (abs_le.mpr hyc.1) h1)])
        · exact Or.inr (by rw [hwr_pi y.2 (le_antisymm (abs_le.mpr hyc.2) h2)])
      unfold nearKernelRotPer
      rw [nearKernel_zero_of_not_mem_sqr ϱ hdd, smul_zero]
      intro hmem
      have h1 : elen (δ⁻¹ • mulP O.transpose (wrap y.1, wrap y.2)) ≤ 2 * dd := by
        have := elen_le_two_norm (δ⁻¹ • mulP O.transpose (wrap y.1, wrap y.2))
        have hn : ‖δ⁻¹ • mulP O.transpose (wrap y.1, wrap y.2)‖ ≤ dd := by
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hmem.1 hmem.2
        linarith
      rw [elen_smul_eq, abs_of_pos (inv_pos.mpr hδ), frame_O_elen_transpose hg,
        inv_mul_le_iff₀ hδ] at h1
      have h2' : π ≤ elen (wrap y.1, wrap y.2) := hwn.trans (norm_le_elen_aux _)
      linarith [pi_gt_three]
  have himg_meas : MeasurableSet (lv.chart F t '' sqr dd) := by
    have hcont_ch : Continuous (lv.chart F t) := by
      have : lv.chart F t = fun u => chL u := funext fun u => (hchL u).symm
      rw [this]; exact chL.continuous
    have hcomp_sqr : IsCompact (sqr dd) := by
      have : sqr dd = Icc (-dd) dd ×ˢ Icc (-dd) dd := by
        ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
      rw [this]; exact isCompact_Icc.prod isCompact_Icc
    exact (hcomp_sqr.image hcont_ch).measurableSet
  have hIn_cell : IntegrableOn (fun y => (f (z - y) - f z) • nearKernelRotPer ϱ O δ dd y) cell := by
    rw [← integrable_indicator_iff Repr.measurableSet_cell]
    rw [← integrable_indicator_iff himg_meas] at hKd_img_int
    refine hKd_img_int.congr (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ lv.chart F t '' sqr dd
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hch_sub_cell hy)]
    · rw [Set.indicator_of_notMem hy]
      by_cases hyc : y ∈ cell
      · rw [Set.indicator_of_mem hyc, hnear_zero_outside y hyc hy, smul_zero]
      · rw [Set.indicator_of_notMem hyc]
  refine ⟨hIn_cell, ?_⟩
  have h1 := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hsqr_meas
    hch_fd hch_inj (fun y => (f (z - y) - f z) • nearKernelRotPer ϱ O δ dd y)
  simp only [hch_det] at h1
  have h2 : ∫ y in lv.chart F t '' sqr dd, (f (z - y) - f z) • nearKernelRotPer ϱ O δ dd y =
      ∫ w in sqr dd, (f (lv.chart F t (p - w)) - f z) • nearKernel ϱ dd w := by
    rw [h1]
    refine setIntegral_congr_fun hsqr_meas fun w hw => ?_
    have hmem_ioo := hch_sub ⟨w, hw, rfl⟩
    have hwr1 : wrap (lv.chart F t w).1 = (lv.chart F t w).1 :=
      wrap_eq_self (abs_lt.mpr hmem_ioo.1)
    have hwr2 : wrap (lv.chart F t w).2 = (lv.chart F t w).2 :=
      wrap_eq_self (abs_lt.mpr hmem_ioo.2)
    dsimp only [nearKernelRotPer]
    rw [hwr1, hwr2, show δ⁻¹ • mulP O.transpose (lv.chart F t w) = w from hch_inv w,
      hch_lin, smul_smul, smul_smul, mul_assoc, mul_comm (f (z - lv.chart F t w) - f z),
      ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hδ).ne', one_mul]
  rw [hKd_eq_sqr, ← h2]
  rw [← MeasureTheory.integral_indicator himg_meas,
    ← MeasureTheory.integral_indicator Repr.measurableSet_cell]
  congr 1; funext y
  by_cases hy : y ∈ lv.chart F t '' sqr dd
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hch_sub_cell hy)]
  · rw [Set.indicator_of_notMem hy]
    by_cases hyc : y ∈ cell
    · rw [Set.indicator_of_mem hyc, hnear_zero_outside y hyc hy, smul_zero]
    · rw [Set.indicator_of_notMem hyc]

/-- Convolution representation of `lv.farXY ϱ F t dd f p` over `cell`. -/
lemma farXY_eq_conv (ϱ : GevreyBump) {lv : Level} {F : ℝ → Mat2} {t dd : ℝ}
    (hg : 0 < Frame.g F t) (hδ : 0 < lv.delta F t) (hdd : 0 < dd)
    (h2 : 2 * lv.delta F t * dd ≤ 1 / 2)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic2 f) (p : ℝ × ℝ) :
    lv.farXY ϱ F t dd f p =
      ∫ z' in cell, f z' • farKernelRotPer ϱ (Frame.O F t) (lv.delta F t) dd (lv.chart F t p - z') := by
  set O := Frame.O F t
  set δ := lv.delta F t
  set z := lv.chart F t p
  let LO : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (O.transpose 0 0, O.transpose 1 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (O.transpose 0 1, O.transpose 1 1)
  have hLO : ∀ v, LO v = mulP O.transpose v := fun v => by
    ext <;> simp [LO, mulP] <;> ring
  obtain ⟨hIv_c, huv_c⟩ := Repr.velKernel_repr_centered hf hper (velOf_spec hf hper) z
  have hcell_neg : Neg.neg ⁻¹' cell = cell := by
    ext ⟨x, y⟩
    simp only [mem_preimage, cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
  have hIv : IntegrableOn (fun y => (f (z - y) - f z) • velKernel y) cell := by
    have h1 := (hmp_neg.integrableOn_comp_preimage (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (f := fun y => (f (z + y) - f z) • velKernel (-y)) (s := cell)).mpr hIv_c
    rw [hcell_neg] at h1
    exact h1.congr_fun (fun y _ => by simp [sub_eq_add_neg]) Repr.measurableSet_cell
  have hvel_eq : velOf f z = ∫ y in cell, (f (z - y) - f z) • velKernel y := by
    have h1 := hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun y => (f (z + y) - f z) • velKernel (-y)) cell
    rw [hcell_neg] at h1
    rw [huv_c, ← h1]
    exact setIntegral_congr_fun Repr.measurableSet_cell fun y _ => by simp [sub_eq_add_neg]
  have hIvO : IntegrableOn (fun y => (f (z - y) - f z) • mulP O.transpose (velKernel y)) cell := by
    have := LO.integrable_comp hIv
    refine this.congr (ae_of_all _ fun y => ?_)
    simp [hLO, mulP_smul]
  have hframe_eq : lv.frameV F t (velOf f) p =
      ∫ y in cell, (f (z - y) - f z) • mulP O.transpose (velKernel y) := by
    change mulP O.transpose (velOf f z) = _
    rw [← hLO, hvel_eq, ← LO.integral_comp_comm hIv]
    refine setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_
    simp [hLO, mulP_smul]
  obtain ⟨hIn_cell, hKd_eq_cell⟩ := Kd_chart_eq_cell ϱ hg hδ hdd h2 hf p
  have hfar_diff : lv.farXY ϱ F t dd f p =
      ∫ y in cell, (f (z - y) - f z) • farKernelRotPer ϱ O δ dd y := by
    unfold Level.farXY
    rw [hframe_eq, hKd_eq_cell, ← integral_sub hIvO hIn_cell]
    refine setIntegral_congr_fun Repr.measurableSet_cell fun y _ => ?_
    simp [farKernelRotPer, smul_sub, O, δ, z]
  have hK_cont : ContinuousOn (farKernelRotPer ϱ O δ dd) cell := by
    have hcont_rhs : ContinuousOn
        (fun y => (δ ^ 2)⁻¹ • FarKernelAux.euclidFar ϱ dd (δ⁻¹ • mulP O.transpose y) +
          mulP O.transpose (kernelTail y)) cell := by
      have h1 : ContinuousOn (fun y => (δ ^ 2)⁻¹ •
          FarKernelAux.euclidFar ϱ dd (δ⁻¹ • mulP O.transpose y)) cell := by
        have hLOc : Continuous (fun y => mulP O.transpose y) := by
          rw [show (fun y => mulP O.transpose y) = LO from funext fun y => (hLO y).symm]
          exact LO.continuous
        exact (((FarKernelAux.euclidFar_contDiff ϱ hdd).continuous.comp
          (hLOc.const_smul δ⁻¹)).const_smul (δ ^ 2)⁻¹).continuousOn
      have h2' : ContinuousOn (fun y => mulP O.transpose (kernelTail y)) cell := by
        rw [show (fun y => mulP O.transpose (kernelTail y)) = LO ∘ kernelTail from
          funext fun y => (hLO _).symm]
        exact LO.continuous.comp_continuousOn
          (kernelTail_contDiffOn.continuousOn.mono fun y hy => by
            have := norm_le_pi_of_mem_cell hy
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at this
            exact ⟨⟨by linarith [pi_pos, (abs_le.mp this.1).1], by linarith [pi_pos, (abs_le.mp this.1).2]⟩,
                   ⟨by linarith [pi_pos, (abs_le.mp this.2).1], by linarith [pi_pos, (abs_le.mp this.2).2]⟩⟩)
      exact h1.add h2'
    exact hcont_rhs.congr fun y hy =>
      farKernelRotPer_eq_of_norm_lt_four ϱ hg hδ hdd h2 ((norm_le_pi_of_mem_cell hy).trans_lt pi_lt_four)
  have hK_int : IntegrableOn (farKernelRotPer ϱ O δ dd) cell :=
    hK_cont.integrableOn_compact Repr.isCompact_cell
  have hfK_int : IntegrableOn (fun y => f (z - y) • farKernelRotPer ϱ O δ dd y) cell :=
    ((hf.continuous.comp (continuous_const.sub continuous_id)).continuousOn.smul hK_cont).integrableOn_compact
      Repr.isCompact_cell
  have hK_odd_zero : ∫ y in cell, farKernelRotPer ϱ O δ dd y = 0 := by
    have heq : ∫ y in cell, farKernelRotPer ϱ O δ dd y =
        ∫ y in cell, ((δ ^ 2)⁻¹ • FarKernelAux.euclidFar ϱ dd (δ⁻¹ • mulP O.transpose y) +
          mulP O.transpose (kernelTail y)) :=
      setIntegral_congr_fun Repr.measurableSet_cell fun y hy =>
        farKernelRotPer_eq_of_norm_lt_four ϱ hg hδ hdd h2 ((norm_le_pi_of_mem_cell hy).trans_lt pi_lt_four)
    rw [heq]
    refine FarKernelAux.integral_cell_odd fun y => ?_
    rw [mulP_neg, smul_neg, euclidFar_odd ϱ hdd, smul_neg, kernelTail_odd, mulP_neg, neg_add]
  have hfar_conv_y : lv.farXY ϱ F t dd f p =
      ∫ y in cell, f (z - y) • farKernelRotPer ϱ O δ dd y := by
    rw [hfar_diff]
    have hsplit : (fun y => (f (z - y) - f z) • farKernelRotPer ϱ O δ dd y) =
        fun y => f (z - y) • farKernelRotPer ϱ O δ dd y -
          (f z • farKernelRotPer ϱ O δ dd) y := funext fun y => sub_smul _ _ _
    have hK_smul : IntegrableOn (f z • farKernelRotPer ϱ O δ dd) cell := hK_int.smul (f z)
    rw [hsplit, integral_sub hfK_int hK_smul]
    have hsm : ∫ y in cell, (f z • farKernelRotPer ϱ O δ dd) y = f z • ∫ y in cell, farKernelRotPer ϱ O δ dd y :=
      integral_smul (f z) (farKernelRotPer ϱ O δ dd)
    rw [hsm, hK_odd_zero, smul_zero, sub_zero]
  rw [hfar_conv_y]
  have hneg_eq : ∫ y in cell, f (z - y) • farKernelRotPer ϱ O δ dd y =
      ∫ u in cell, f (z + u) • farKernelRotPer ϱ O δ dd (-u) := by
    have h1 := hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (fun y => f (z - y) • farKernelRotPer ϱ O δ dd y) cell
    rw [hcell_neg] at h1
    rw [← h1]
    refine setIntegral_congr_fun Repr.measurableSet_cell fun u _ => by simp [sub_neg_eq_add]
  rw [hneg_eq]
  let Fsh : ℝ × ℝ → ℝ × ℝ := fun w => f w • farKernelRotPer ϱ O δ dd (z - w)
  have hFsh_per : Periodic2 Fsh := fun x y => by
    have hfp := hper x y
    have hkp' : Periodic2 (fun w => farKernelRotPer ϱ O δ dd (z - w)) := fun a b => by
      constructor
      · have h := (farKernelRotPer_periodic ϱ O δ dd (z.1 - (a + 2 * π)) (z.2 - b)).1
        have heq1 : (z.1 - (a + 2 * π) + 2 * π, z.2 - b) = (z.1 - a, z.2 - b) := by ext <;> ring
        rw [heq1] at h; exact h.symm
      · have h := (farKernelRotPer_periodic ϱ O δ dd (z.1 - a) (z.2 - (b + 2 * π))).2
        have heq2 : (z.1 - a, z.2 - (b + 2 * π) + 2 * π) = (z.1 - a, z.2 - b) := by ext <;> ring
        rw [heq2] at h; exact h.symm
    exact ⟨by dsimp only [Fsh]; rw [hfp.1]; exact congrArg _ (hkp' x y).1,
           by dsimp only [Fsh]; rw [hfp.2]; exact congrArg _ (hkp' x y).2⟩
  have hFsh_int : IntegrableOn (fun u => Fsh (z + u)) cell := by
    have h1 := (hmp_neg.integrableOn_comp_preimage (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
      (f := fun y => f (z - y) • farKernelRotPer ϱ O δ dd y) (s := cell)).mpr hfK_int
    rw [hcell_neg] at h1
    refine h1.congr (ae_of_all _ fun u => ?_)
    dsimp only [Fsh]; simp [sub_add_cancel_left]
  have hshift := (Repr.integral_cell_shift hFsh_per z hFsh_int).2
  have hcongr : ∫ u in cell, f (z + u) • farKernelRotPer ϱ O δ dd (-u) =
      ∫ u in cell, Fsh (z + u) :=
    setIntegral_congr_fun Repr.measurableSet_cell fun u _ => by
      dsimp only [Fsh]; simp [sub_add_cancel_left]
  exact hcongr.trans hshift.symm

private lemma conv_subset_zero
    {U V E K : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hE_meas : MeasurableSet E) (hK_comp : IsCompact K) (hEK : E ⊆ K)
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : Continuous φ)
    {k : ℝ × ℝ → ℝ × ℝ} (hk : ContDiffOn ℝ ∞ k V)
    (hmaps : ∀ q ∈ U, ∀ z' ∈ K, q - φ z' ∈ V)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bd : ∀ z' ∈ E, |f z'| ≤ Mf) :
    ContDiffOn ℝ 0 (fun q => ∫ z' in E, f z' • k (q - φ z')) U ∧
      ∀ q ∈ U, iteratedFDeriv ℝ 0 (fun q => ∫ z' in E, f z' • k (q - φ z')) q =
        ∫ z' in E, f z' • iteratedFDeriv ℝ 0 k (q - φ z') := by
  let G : ℝ × ℝ → ℝ × ℝ := fun q => ∫ z' in E, f z' • k (q - φ z')
  have hE_fin : volume E < ⊤ := (measure_mono hEK).trans_lt hK_comp.measure_lt_top
  have hMf_nn : 0 ≤ max Mf 0 := le_max_right _ _
  have heq0 : ∀ q ∈ U, iteratedFDeriv ℝ 0 G q = ∫ z' in E, f z' • iteratedFDeriv ℝ 0 k (q - φ z') := by
    intro q hq
    have hk0_cont : ContinuousOn (fun z' => k (q - φ z')) K :=
      hk.continuousOn.comp (continuous_const.sub hφ).continuousOn fun z' hz' => hmaps q hq z' hz'
    obtain ⟨B0, hB0⟩ := hK_comp.exists_bound_of_continuousOn hk0_cont
    have hint0 : IntegrableOn (fun z' => f z' • iteratedFDeriv ℝ 0 k (q - φ z')) E :=
      Integrable.mono'
        (integrableOn_const (hs := hE_fin.ne) (C := max Mf 0 * max B0 0))
        (hf_meas.aestronglyMeasurable.smul
          (((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm.continuous.comp_continuousOn
            (hk0_cont.mono hEK)).aestronglyMeasurable hE_meas))
        ((ae_restrict_mem hE_meas).mono fun z' hz' => by
          rw [norm_smul, Real.norm_eq_abs, norm_iteratedFDeriv_zero]
          exact mul_le_mul ((hf_bd z' hz').trans (le_max_left _ _))
            ((hB0 z' (hEK hz')).trans (le_max_left _ _)) (norm_nonneg _) hMf_nn)
    apply ContinuousMultilinearMap.ext
    intro v
    rw [ContinuousMultilinearMap.integral_apply hint0]
    simp only [iteratedFDeriv_zero_apply, smul_apply]
    rfl
  have hcont0 : ContinuousOn G U := by
    intro q hq
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU q hq
    have hr2 : 0 < r / 2 := half_pos hr
    have hcb : Metric.closedBall q (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub
    have hcp : IsCompact (Metric.closedBall q (r / 2) ×ˢ K) :=
      (isCompact_closedBall q (r / 2)).prod hK_comp
    have hk_cont : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => k (p.1 - φ p.2))
        (Metric.closedBall q (r / 2) ×ˢ K) :=
      hk.continuousOn.comp (continuous_fst.sub (hφ.comp continuous_snd)).continuousOn
        fun p hp => hmaps p.1 (hcb hp.1) p.2 hp.2
    obtain ⟨B0, hB0⟩ := hcp.exists_bound_of_continuousOn hk_cont
    have hca : ContinuousAt G q := by
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun _ => max Mf 0 * max B0 0) ?_ ?_
        (integrableOn_const (hs := hE_fin.ne)) ?_
      · filter_upwards [Metric.ball_mem_nhds q hr2] with w hw
        exact hf_meas.aestronglyMeasurable.smul
          (((hk.continuousOn.comp (continuous_const.sub hφ).continuousOn
            fun z' hz' => hmaps w (hcb (Metric.ball_subset_closedBall hw)) z' hz').mono hEK).aestronglyMeasurable hE_meas)
      · filter_upwards [Metric.ball_mem_nhds q hr2] with w hw
        refine (ae_restrict_mem hE_meas).mono fun z' hz' => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((hf_bd z' hz').trans (le_max_left _ _))
          ((hB0 (w, z') ⟨Metric.ball_subset_closedBall hw, hEK hz'⟩).trans (le_max_left _ _))
          (norm_nonneg _) hMf_nn
      · refine (ae_restrict_mem hE_meas).mono fun z' hz' => ?_
        have hka : ContinuousAt (k ∘ fun w => w - φ z') q :=
          ContinuousAt.comp (f := fun w => w - φ z')
            (hk.continuousOn.continuousAt (hV.mem_nhds (hmaps q hq z' (hEK hz'))))
            (continuous_sub_right (φ z')).continuousAt
        exact ContinuousAt.const_smul hka (f z')
    exact hca.continuousWithinAt
  exact ⟨contDiffOn_zero.mpr hcont0, heq0⟩

private lemma conv_subset_succ
    {U V E K : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hE_meas : MeasurableSet E) (hK_comp : IsCompact K) (hEK : E ⊆ K)
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : Continuous φ)
    {k : ℝ × ℝ → ℝ × ℝ} (hk : ContDiffOn ℝ ∞ k V)
    (hmaps : ∀ q ∈ U, ∀ z' ∈ K, q - φ z' ∈ V)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bd : ∀ z' ∈ E, |f z'| ≤ Mf)
    (m : ℕ)
    (ih1 : ContDiffOn ℝ m (fun q => ∫ z' in E, f z' • k (q - φ z')) U)
    (ih2 : ∀ q ∈ U, iteratedFDeriv ℝ m (fun q => ∫ z' in E, f z' • k (q - φ z')) q =
      ∫ z' in E, f z' • iteratedFDeriv ℝ m k (q - φ z')) :
    ContDiffOn ℝ (m + 1 : ℕ) (fun q => ∫ z' in E, f z' • k (q - φ z')) U ∧
      ∀ q ∈ U, iteratedFDeriv ℝ (m + 1) (fun q => ∫ z' in E, f z' • k (q - φ z')) q =
        ∫ z' in E, f z' • iteratedFDeriv ℝ (m + 1) k (q - φ z') := by
  let G : ℝ × ℝ → ℝ × ℝ := fun q => ∫ z' in E, f z' • k (q - φ z')
  have hE_fin : volume E < ⊤ := (measure_mono hEK).trans_lt hK_comp.measure_lt_top
  have hMf_nn : 0 ≤ max Mf 0 := le_max_right _ _
  have hkm : ContinuousOn (iteratedFDeriv ℝ m k) V :=
    (hk.continuousOn_iteratedFDerivWithin (mod_cast le_top) hV.uniqueDiffOn).congr
      fun w hw => (iteratedFDerivWithin_of_isOpen m hV hw).symm
  have hkm1 : ContinuousOn (iteratedFDeriv ℝ (m + 1) k) V :=
    (hk.continuousOn_iteratedFDerivWithin (mod_cast le_top) hV.uniqueDiffOn).congr
      fun w hw => (iteratedFDerivWithin_of_isOpen (m + 1) hV hw).symm
  have hcd_m : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m k) V := fun w hw =>
    ((hk.contDiffAt (hV.mem_nhds hw)).iteratedFDeriv_right (i := m) (m := ∞) (by simp)).contDiffWithinAt
  have hfd_eq_curry : ∀ w, fderiv ℝ (iteratedFDeriv ℝ m k) w =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ) (ℝ × ℝ))
        (iteratedFDeriv ℝ (m + 1) k w) := fun w => by
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have hfd_norm_eq : ∀ w, ‖fderiv ℝ (iteratedFDeriv ℝ m k) w‖ =
      ‖iteratedFDeriv ℝ (m + 1) k w‖ := fun w => by
    rw [hfd_eq_curry, LinearIsometryEquiv.norm_map]
  let F' : (ℝ × ℝ) → (ℝ × ℝ) →
      ((ℝ × ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × ℝ) (ℝ × ℝ)) :=
    fun w z' => f z' • fderiv ℝ (iteratedFDeriv ℝ m k) (w - φ z')
  have hfd_int : ∀ q ∈ U, HasFDerivAt (iteratedFDeriv ℝ m G) (∫ z' in E, F' q z') q := by
    intro q hq
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU q hq
    have hr2 : 0 < r / 2 := half_pos hr
    have hcb : Metric.closedBall q (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub
    have hcp : IsCompact (Metric.closedBall q (r / 2) ×ˢ K) :=
      (isCompact_closedBall q (r / 2)).prod hK_comp
    obtain ⟨Bk1, hBk1⟩ := hcp.exists_bound_of_continuousOn
      (hkm1.comp (continuous_fst.sub (hφ.comp continuous_snd)).continuousOn
        fun p hp => hmaps p.1 (hcb hp.1) p.2 hp.2)
    have hhas := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := volume.restrict E)
      (F := fun w z' => f z' • iteratedFDeriv ℝ m k (w - φ z'))
      (F' := F') (x₀ := q) (s := Metric.ball q (r / 2))
      (bound := fun _ => max Mf 0 * max Bk1 0)
      (Metric.ball_mem_nhds q hr2) ?_ ?_ ?_ ?_
      (integrableOn_const (hs := hE_fin.ne)) ?_
    · have hev : iteratedFDeriv ℝ m G =ᶠ[𝓝 q]
          fun w => ∫ z' in E, f z' • iteratedFDeriv ℝ m k (w - φ z') := by
        filter_upwards [hU.mem_nhds hq] with w hw using ih2 w hw
      exact hhas.congr_of_eventuallyEq hev
    · filter_upwards [hU.mem_nhds hq] with w hw
      exact hf_meas.aestronglyMeasurable.smul
        (((hkm.comp (continuous_const.sub hφ).continuousOn
          fun z' hz' => hmaps w hw z' hz').mono hEK).aestronglyMeasurable hE_meas)
    · obtain ⟨Bk0, hBk0⟩ := hK_comp.exists_bound_of_continuousOn
        (hkm.comp (continuous_const.sub hφ).continuousOn fun z' hz' => hmaps q hq z' hz')
      refine Integrable.mono'
        (integrableOn_const (hs := hE_fin.ne) (C := max Mf 0 * max Bk0 0))
        (hf_meas.aestronglyMeasurable.smul
          (((hkm.comp (continuous_const.sub hφ).continuousOn
            fun z' hz' => hmaps q hq z' hz').mono hEK).aestronglyMeasurable hE_meas))
        ((ae_restrict_mem hE_meas).mono fun z' hz' => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((hf_bd z' hz').trans (le_max_left _ _))
            ((hBk0 z' (hEK hz')).trans (le_max_left _ _)) (norm_nonneg _) hMf_nn)
    · have h_aesm : AEStronglyMeasurable
          (fun z' => f z' • iteratedFDeriv ℝ (m + 1) k (q - φ z')) (volume.restrict E) :=
        hf_meas.aestronglyMeasurable.smul
          (((hkm1.comp (continuous_const.sub hφ).continuousOn
            fun z' hz' => hmaps q hq z' hz').mono hEK).aestronglyMeasurable hE_meas)
      have hcomp := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ)
        (ℝ × ℝ)).continuous.comp_aestronglyMeasurable h_aesm
      exact hcomp.congr (ae_of_all _ fun z' => by
        simp only [LinearIsometryEquiv.map_smul, F', hfd_eq_curry])
    · refine (ae_restrict_mem hE_meas).mono fun z' hz' w hw => ?_
      rw [norm_smul, Real.norm_eq_abs, hfd_norm_eq]
      exact mul_le_mul ((hf_bd z' hz').trans (le_max_left _ _))
        ((hBk1 (w, z') ⟨Metric.ball_subset_closedBall hw, hEK hz'⟩).trans (le_max_left _ _))
        (norm_nonneg _) hMf_nn
    · refine (ae_restrict_mem hE_meas).mono fun z' hz' w hw => ?_
      have hfd := ((hcd_m.contDiffAt (hV.mem_nhds
        (hmaps w (hcb (Metric.ball_subset_closedBall hw)) z' (hEK hz')))).differentiableAt
        (by simp)).hasFDerivAt
      have hsm := (hfd.comp w ((hasFDerivAt_id w).sub_const (φ z'))).const_smul (f z')
      have hcomp_id : (fderiv ℝ (iteratedFDeriv ℝ m k) (w - φ z')).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) = fderiv ℝ (iteratedFDeriv ℝ m k) (w - φ z') :=
        ContinuousLinearMap.comp_id _
      have heq_f : (fun u => f z' • iteratedFDeriv ℝ m k (u - φ z')) =
          fun u => f z' • ((iteratedFDeriv ℝ m k) ∘ fun v => v - φ z') u := rfl
      rw [heq_f]
      rwa [hcomp_id] at hsm
  have heq_m1 : ∀ q ∈ U, iteratedFDeriv ℝ (m + 1) G q =
      ∫ z' in E, f z' • iteratedFDeriv ℝ (m + 1) k (q - φ z') := by
    intro q hq
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, (hfd_int q hq).fderiv]
    have hkm1_K : ContinuousOn (fun z' => iteratedFDeriv ℝ (m + 1) k (q - φ z')) K :=
      hkm1.comp (continuous_const.sub hφ).continuousOn fun z' hz' => hmaps q hq z' hz'
    obtain ⟨Bk1, hBk1⟩ := hK_comp.exists_bound_of_continuousOn hkm1_K
    have hint_m1 : IntegrableOn (fun z' => f z' • iteratedFDeriv ℝ (m + 1) k (q - φ z')) E :=
      Integrable.mono'
        (integrableOn_const (hs := hE_fin.ne) (C := max Mf 0 * max Bk1 0))
        (hf_meas.aestronglyMeasurable.smul ((hkm1_K.mono hEK).aestronglyMeasurable hE_meas))
        ((ae_restrict_mem hE_meas).mono fun z' hz' => by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((hf_bd z' hz').trans (le_max_left _ _))
            ((hBk1 z' (hEK hz')).trans (le_max_left _ _)) (norm_nonneg _) hMf_nn)
    have hF'_aesm : AEStronglyMeasurable (F' q) (volume.restrict E) := by
      have hcomp := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ)
        (ℝ × ℝ)).continuous.comp_aestronglyMeasurable hint_m1.aestronglyMeasurable
      exact hcomp.congr (ae_of_all _ fun z' => by
        simp only [LinearIsometryEquiv.map_smul, F', hfd_eq_curry])
    have hF'_int : @Integrable _ PseudoMetricSpace.toUniformSpace.toTopologicalSpace
        SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm _ _ (F' q) (volume.restrict E) := by
      refine ⟨hF'_aesm, ?_⟩
      show ∫⁻ z' in E, @ENorm.eNorm _ SeminormedAddGroup.toESeminormedAddMonoid.toENorm (F' q z') < ⊤
      have heq_enorm : (fun z' => @ENorm.eNorm _ SeminormedAddGroup.toESeminormedAddMonoid.toENorm (F' q z')) =
          fun z' => ‖f z' • iteratedFDeriv ℝ (m + 1) k (q - φ z')‖ₑ := by
        funext z'
        rw [← ofReal_norm, ← ofReal_norm]
        simp only [F', norm_smul, hfd_norm_eq]
      rw [heq_enorm]
      exact hint_m1.2
    apply ContinuousMultilinearMap.ext
    intro v
    have h1 : ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ)
        (ℝ × ℝ)).symm (∫ z' in E, F' q z')) v = ((∫ z' in E, F' q z') (v 0)) (Fin.tail v) := rfl
    rw [h1, ContinuousLinearMap.integral_apply hF'_int,
      ContinuousMultilinearMap.integral_apply (hF'_int.apply_continuousLinearMap _),
      ContinuousMultilinearMap.integral_apply hint_m1]
    refine setIntegral_congr_fun hE_meas fun z' _ => ?_
    simp only [F', hfd_eq_curry, smul_apply]
    rfl
  have hcont_m1 : ContinuousOn (iteratedFDeriv ℝ (m + 1) G) U := by
    intro q hq
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU q hq
    have hr2 : 0 < r / 2 := half_pos hr
    have hcb : Metric.closedBall q (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hsub
    have hcp : IsCompact (Metric.closedBall q (r / 2) ×ˢ K) :=
      (isCompact_closedBall q (r / 2)).prod hK_comp
    obtain ⟨Bk1, hBk1⟩ := hcp.exists_bound_of_continuousOn
      (hkm1.comp (continuous_fst.sub (hφ.comp continuous_snd)).continuousOn
        fun p hp => hmaps p.1 (hcb hp.1) p.2 hp.2)
    have hca : ContinuousAt (fun w => ∫ z' in E, f z' • iteratedFDeriv ℝ (m + 1) k (w - φ z')) q := by
      refine MeasureTheory.continuousAt_of_dominated
        (bound := fun _ => max Mf 0 * max Bk1 0) ?_ ?_
        (integrableOn_const (hs := hE_fin.ne)) ?_
      · filter_upwards [Metric.ball_mem_nhds q hr2] with w hw
        exact hf_meas.aestronglyMeasurable.smul
          (((hkm1.comp (continuous_const.sub hφ).continuousOn
            fun z' hz' => hmaps w (hcb (Metric.ball_subset_closedBall hw)) z' hz').mono hEK).aestronglyMeasurable hE_meas)
      · filter_upwards [Metric.ball_mem_nhds q hr2] with w hw
        refine (ae_restrict_mem hE_meas).mono fun z' hz' => ?_
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((hf_bd z' hz').trans (le_max_left _ _))
          ((hBk1 (w, z') ⟨Metric.ball_subset_closedBall hw, hEK hz'⟩).trans (le_max_left _ _))
          (norm_nonneg _) hMf_nn
      · refine (ae_restrict_mem hE_meas).mono fun z' hz' => ?_
        have hka : ContinuousAt (iteratedFDeriv ℝ (m + 1) k ∘ fun w => w - φ z') q :=
          ContinuousAt.comp (f := fun w => w - φ z')
            (hkm1.continuousAt (hV.mem_nhds (hmaps q hq z' (hEK hz'))))
            (continuous_sub_right (φ z')).continuousAt
        exact ContinuousAt.const_smul hka (f z')
    have hev : iteratedFDeriv ℝ (m + 1) G =ᶠ[𝓝 q]
        fun w => ∫ z' in E, f z' • iteratedFDeriv ℝ (m + 1) k (w - φ z') := by
      filter_upwards [hU.mem_nhds hq] with w hw using heq_m1 w hw
    exact (hca.congr hev.symm).continuousWithinAt
  have hcd_m1 : ContDiffOn ℝ (m + 1 : ℕ) G U := by
    have ih_ch := (contDiffOn_iff_continuousOn_differentiableOn hU.uniqueDiffOn).1 ih1
    refine contDiffOn_of_continuousOn_differentiableOn (n := ((m + 1 : ℕ) : ℕ∞))
      (fun j hj => ?_) (fun j hj => ?_)
    · have hj' : j ≤ m + 1 := by exact_mod_cast hj
      rcases lt_or_eq_of_le hj' with hlt | hj_eq
      · exact ih_ch.1 j (by exact_mod_cast Nat.lt_succ_iff.1 hlt)
      · rw [hj_eq]
        exact hcont_m1.congr fun w hw => iteratedFDerivWithin_of_isOpen (m + 1) hU hw
    · have hj' : j < m + 1 := by exact_mod_cast hj
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hj') with hlt | hj_eq
      · exact ih_ch.2 j (by exact_mod_cast hlt)
      · rw [hj_eq]
        intro q hq
        have hdiff := (hfd_int q hq).differentiableAt.differentiableWithinAt (s := U)
        exact hdiff.congr (fun w hw => iteratedFDerivWithin_of_isOpen m hU hw)
          (iteratedFDerivWithin_of_isOpen m hU hq)
  exact ⟨hcd_m1, heq_m1⟩

/-- Differentiating a smooth convolution `G(q) = ∫ z' in E, f z' • k (q - φ z')` under the
integral sign to arbitrary order `n` on an open set `U`. -/
lemma conv_subset_contDiffOn_and_iteratedFDeriv
    {U V E K : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hE_meas : MeasurableSet E) (hK_comp : IsCompact K) (hEK : E ⊆ K)
    {φ : ℝ × ℝ → ℝ × ℝ} (hφ : Continuous φ)
    {k : ℝ × ℝ → ℝ × ℝ} (hk : ContDiffOn ℝ ∞ k V)
    (hmaps : ∀ q ∈ U, ∀ z' ∈ K, q - φ z' ∈ V)
    {f : ℝ × ℝ → ℝ} (hf_meas : Measurable f) {Mf : ℝ} (hf_bd : ∀ z' ∈ E, |f z'| ≤ Mf) :
    ContDiffOn ℝ ∞ (fun q => ∫ z' in E, f z' • k (q - φ z')) U ∧
      ∀ (n : ℕ) (q : ℝ × ℝ), q ∈ U →
        iteratedFDeriv ℝ n (fun q => ∫ z' in E, f z' • k (q - φ z')) q =
          ∫ z' in E, f z' • iteratedFDeriv ℝ n k (q - φ z') := by
  have hstep : ∀ m : ℕ, ContDiffOn ℝ m (fun q => ∫ z' in E, f z' • k (q - φ z')) U ∧
      ∀ q ∈ U, iteratedFDeriv ℝ m (fun q => ∫ z' in E, f z' • k (q - φ z')) q =
        ∫ z' in E, f z' • iteratedFDeriv ℝ m k (q - φ z') := by
    intro m
    induction m with
    | zero => exact conv_subset_zero hU hV hE_meas hK_comp hEK hφ hk hmaps hf_meas hf_bd
    | succ m ih => exact conv_subset_succ hU hV hE_meas hK_comp hEK hφ hk hmaps hf_meas hf_bd m ih.1 ih.2
  exact ⟨contDiffOn_infty.mpr fun n => (hstep n).1, fun n q hq => (hstep n).2 q hq⟩

/-! ### 4. Proof of Part B of Lemma 4.2 (`far_strip_proof`, `(e:farq)`) -/

/-- Norm bound for `q ↦ Oᵗ (H (lv.chart F t q))` on an open set `U` mapping into `ball 0 (1/2)`. -/
private lemma norm_iteratedFDeriv_mulP_comp {lv : Level} {F : ℝ → Mat2} {t : ℝ}
    (hg : 0 < Frame.g F t) (hδ : 0 < lv.delta F t)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {H : ℝ × ℝ → ℝ × ℝ} (hH : ContDiffOn ℝ ∞ H (Metric.ball (0 : ℝ × ℝ) (1 / 2)))
    (hmaps : ∀ q ∈ U, lv.chart F t q ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2)) :
    ContDiffOn ℝ ∞ (fun q => mulP (Frame.O F t).transpose (H (lv.chart F t q))) U ∧
      ∀ (n : ℕ) (p : ℝ × ℝ), p ∈ U →
        ‖iteratedFDeriv ℝ n (fun q => mulP (Frame.O F t).transpose (H (lv.chart F t q))) p‖ ≤
          2 * (2 * lv.delta F t) ^ n * ‖iteratedFDeriv ℝ n H (lv.chart F t p)‖ := by
  set O := Frame.O F t
  set δ := lv.delta F t
  let Lout : ℝ × ℝ →L[ℝ] ℝ × ℝ := mulPCLM O.transpose
  let Lin : ℝ × ℝ →L[ℝ] ℝ × ℝ := mulPCLM (δ • O)
  have hLout : ∀ v, Lout v = mulP O.transpose v := fun v => mulPCLM_apply _ v
  have hLin : ∀ v, Lin v = lv.chart F t v := fun v => by
    rw [mulPCLM_apply]; ext <;> simp [Level.chart, mulP, O, δ] <;> ring
  have he_sq := frame_e_sq_sum hg
  have he0_le : |Frame.e F t 0| ≤ 1 := by
    have : Frame.e F t 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (Frame.e F t 1)]
    have h1 := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at h1
  have he1_le : |Frame.e F t 1| ≤ 1 := by
    have : Frame.e F t 1 ^ 2 ≤ 1 := by linarith [sq_nonneg (Frame.e F t 0)]
    have h1 := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at h1
  have hLout_norm : ‖Lout‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
    rw [hLout, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    have hv1 : |v.1| ≤ ‖v‖ := norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := norm_snd_le v
    simp only [mulP, O, Frame.O, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · calc |Frame.e F t 0 * v.1 + Frame.e F t 1 * v.2|
          ≤ |Frame.e F t 0 * v.1| + |Frame.e F t 1 * v.2| := abs_add_le _ _
        _ = |Frame.e F t 0| * |v.1| + |Frame.e F t 1| * |v.2| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := add_le_add (mul_le_mul he0_le hv1 (abs_nonneg _) zero_le_one)
            (mul_le_mul he1_le hv2 (abs_nonneg _) zero_le_one)
        _ = 2 * ‖v‖ := by ring
    · calc |-(Frame.e F t 1) * v.1 + Frame.e F t 0 * v.2|
          ≤ |-(Frame.e F t 1) * v.1| + |Frame.e F t 0 * v.2| := abs_add_le _ _
        _ = |Frame.e F t 1| * |v.1| + |Frame.e F t 0| * |v.2| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := add_le_add (mul_le_mul he1_le hv1 (abs_nonneg _) zero_le_one)
            (mul_le_mul he0_le hv2 (abs_nonneg _) zero_le_one)
        _ = 2 * ‖v‖ := by ring
  have hLin_norm : ‖Lin‖ ≤ 2 * δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [hLin, Level.chart, norm_smul, Real.norm_of_nonneg hδ.le]
    have hOv : ‖mulP O v‖ ≤ 2 * ‖v‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
      have hv1 : |v.1| ≤ ‖v‖ := norm_fst_le v
      have hv2 : |v.2| ≤ ‖v‖ := norm_snd_le v
      simp only [mulP, O, Frame.O, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor
      · calc |Frame.e F t 0 * v.1 + -(Frame.e F t 1) * v.2|
            ≤ |Frame.e F t 0 * v.1| + |-(Frame.e F t 1) * v.2| := abs_add_le _ _
          _ = |Frame.e F t 0| * |v.1| + |Frame.e F t 1| * |v.2| := by rw [abs_mul, abs_mul, abs_neg]
          _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := add_le_add (mul_le_mul he0_le hv1 (abs_nonneg _) zero_le_one)
              (mul_le_mul he1_le hv2 (abs_nonneg _) zero_le_one)
          _ = 2 * ‖v‖ := by ring
      · calc |Frame.e F t 1 * v.1 + Frame.e F t 0 * v.2|
            ≤ |Frame.e F t 1 * v.1| + |Frame.e F t 0 * v.2| := abs_add_le _ _
          _ = |Frame.e F t 1| * |v.1| + |Frame.e F t 0| * |v.2| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * ‖v‖ + 1 * ‖v‖ := add_le_add (mul_le_mul he1_le hv1 (abs_nonneg _) zero_le_one)
              (mul_le_mul he0_le hv2 (abs_nonneg _) zero_le_one)
          _ = 2 * ‖v‖ := by ring
    calc δ * ‖mulP O v‖ ≤ δ * (2 * ‖v‖) := mul_le_mul_of_nonneg_left hOv hδ.le
      _ = 2 * δ * ‖v‖ := by ring
  have hfun : (fun q => mulP O.transpose (H (lv.chart F t q))) = Lout ∘ (H ∘ Lin) := by
    funext q; simp only [Function.comp_apply, hLout, hLin]
  have hHLin : ContDiffOn ℝ ∞ (H ∘ Lin) U :=
    hH.comp Lin.contDiff.contDiffOn fun q hq => by rw [hLin]; exact hmaps q hq
  refine ⟨by rw [hfun]; exact Lout.contDiff.contDiffOn.comp hHLin (mapsTo_univ _ _), fun n p hp => ?_⟩
  rw [hfun]
  have hLin_mem : Lin p ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) := by rw [hLin]; exact hmaps p hp
  have hcomp_Lout : iteratedFDeriv ℝ n (Lout ∘ (H ∘ Lin)) p =
      Lout.compContinuousMultilinearMap (iteratedFDeriv ℝ n (H ∘ Lin) p) :=
    Lout.iteratedFDeriv_comp_left
      ((hHLin.contDiffAt (hU.mem_nhds hp)).of_le (mod_cast le_top)) le_rfl
  have hcomp_Lin : iteratedFDeriv ℝ n (H ∘ Lin) p =
      (iteratedFDeriv ℝ n H (Lin p)).compContinuousLinearMap fun _ => Lin := by
    have hpre_open : IsOpen (Lin ⁻¹' Metric.ball (0 : ℝ × ℝ) (1 / 2)) :=
      Metric.isOpen_ball.preimage Lin.continuous
    have h1 := Lin.iteratedFDerivWithin_comp_right hH Metric.isOpen_ball.uniqueDiffOn
      hpre_open.uniqueDiffOn (x := p) hLin_mem (i := n) (mod_cast le_top)
    rwa [iteratedFDerivWithin_of_isOpen n hpre_open hLin_mem,
      iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hLin_mem] at h1
  rw [hcomp_Lout, hcomp_Lin, hLin]
  calc ‖Lout.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ n H (lv.chart F t p)).compContinuousLinearMap fun _ => Lin)‖
      ≤ ‖Lout‖ * ‖(iteratedFDeriv ℝ n H (lv.chart F t p)).compContinuousLinearMap fun _ => Lin‖ :=
        Lout.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖Lout‖ * (‖iteratedFDeriv ℝ n H (lv.chart F t p)‖ * ∏ _i : Fin n, ‖Lin‖) :=
        mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _)
          (norm_nonneg _)
    _ = ‖Lout‖ * ‖Lin‖ ^ n * ‖iteratedFDeriv ℝ n H (lv.chart F t p)‖ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    _ ≤ 2 * (2 * δ) ^ n * ‖iteratedFDeriv ℝ n H (lv.chart F t p)‖ := by
        gcongr

/-- Abstract scale inequalities needed for Part B of Lemma 4.2 `(e:farq)`. -/
private lemma far_strip_scales {K : OldConsts} {τ : ℝ} {lv : Level} {M_mat F : ℝ → Mat2}
    {b0 : ℝ → ℝ} (h : OldHyp K τ lv M_mat F b0) (hs : BasicScales K lv)
    (hD256 : 256 ≤ lv.D) (hM16 : 16 ≤ lv.calM)
    (hl_sqrtM : 2 * (K.C + 2) * lv.l ≤ √lv.calM / 10)
    (hw_eq : lv.w = exp (-√lv.l)) :
    ∃ M D50 d Rb : ℝ,
      M = lv.calM ∧ D50 = lv.D ^ 50 ∧ d = lv.d ∧ Rb = lv.Rb ∧
      16 ≤ M ∧ 1 ≤ d ∧ d ≤ Rb ∧ d ≤ D50 ∧ 1 ≤ Rb ∧ 16 ≤ D50 ∧ 4 * Rb ≤ D50 / 2 ∧
      ∀ t ∈ Icc 0 lv.T,
        let δ := lv.delta F t
        0 < δ ∧ 2 * δ * d ≤ 1 / 2 ∧ 2 * δ * d * D50 ≤ 1 ∧ 2 * δ * D50 ≤ 1 ∧
        8 * δ ^ 2 * D50 * M ^ 5 ≤ 1 / D50 ∧
        6 * δ * (2 * Rb + 1) < 1 / 4 ∧
        ((δ * d)⁻¹) ^ 2 * exp (-M ^ (3 / 2 : ℝ)) ≤ exp (-M) := by
  have hQ1 : 1 ≤ lv.Q := by linarith only [hs.Q_ge_two]
  have hD1 : 1 ≤ lv.D := by linarith only [hs.D_ge_two]
  have hD_pos : 0 < lv.D := by linarith only [hs.D_ge_two]
  have hM5_le_D0 : lv.calM ^ 5 ≤ lv.D := by
    have hpow : ∀ (x : ℝ) (a b c : ℕ), a * b = c → (x ^ a) ^ b = x ^ c := fun x a b c hab => by
      rw [← pow_mul, hab]
    exact (hpow lv.Q 10000 5 50000 (by decide)).trans_le hs.Q_pow_le_D
  have hQ1000_le_D : lv.Q ^ 1000 ≤ lv.D := by
    have hpow : lv.Q ^ 1000 ≤ lv.Q ^ 50000 := by
      have hle : (1000 : ℕ) ≤ 50000 := by decide
      generalize (1000 : ℕ) = A at hle ⊢
      generalize (50000 : ℕ) = B at hle ⊢
      exact pow_le_pow_right₀ hQ1 hle
    exact hpow.trans hs.Q_pow_le_D
  have hQ1000_ge1 : 1 ≤ lv.Q ^ 1000 := one_le_pow₀ hQ1
  have hD_le_D50_0 : lv.D ≤ lv.D ^ 50 := by
    have hle : (1 : ℕ) ≤ 50 := by decide
    generalize (50 : ℕ) = N at hle ⊢
    exact le_self_pow₀ hD1 (by omega)
  have hD5_le_D50_0 : lv.D ^ 5 ≤ lv.D ^ 50 := by
    have hle : (5 : ℕ) ≤ 50 := by decide
    generalize (50 : ℕ) = N at hle ⊢
    exact pow_le_pow_right₀ hD1 hle
  have hD52_eq_0 : lv.D * lv.D * lv.D ^ 50 = lv.D ^ 52 := by
    have hadd : (52 : ℕ) = 1 + (1 + 50) := by decide
    generalize (52 : ℕ) = A at hadd ⊢; generalize (50 : ℕ) = B at hadd ⊢
    rw [hadd, pow_add, pow_add, pow_one]; ring
  have hD50sq_0 : lv.D ^ 50 * lv.D ^ 50 = lv.D ^ 100 := by
    have hpow2 : ∀ (x : ℝ) (a b : ℕ), a + a = b → x ^ a * x ^ a = x ^ b := fun x a b hab => by
      rw [← pow_add, hab]
    exact hpow2 lv.D 50 100 (by decide)
  have hd_eq0 : lv.d = lv.D / (100 * lv.calM) := rfl
  have hRb_eq0 : lv.Rb = lv.D * lv.Q ^ 1000 := rfl
  -- Now abstract `M`, `D50`, `d`, `Rb`, `D1000` as opaque variables to prevent `whnf` unfolding!
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = lv.calM := ⟨lv.calM, rfl⟩
  obtain ⟨D50, hD50_def⟩ : ∃ D50 : ℝ, D50 = lv.D ^ 50 := ⟨lv.D ^ 50, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = lv.d := ⟨lv.d, rfl⟩
  obtain ⟨Rb, hRb_def⟩ : ∃ Rb : ℝ, Rb = lv.Rb := ⟨lv.Rb, rfl⟩
  obtain ⟨D1000, hD1000_def⟩ : ∃ D1000 : ℝ, D1000 = exp (√lv.l) := ⟨exp (√lv.l), rfl⟩
  rw [← hM_def] at hM16 hl_sqrtM hM5_le_D0 hd_eq0
  rw [← hD50_def] at hD_le_D50_0 hD5_le_D50_0 hD52_eq_0 hD50sq_0
  rw [← hd_def] at hd_eq0
  rw [← hRb_def] at hRb_eq0
  have hM_pos : 0 < M := by linarith only [hM16]
  have hM5_le_D : M ^ 5 ≤ lv.D := hM5_le_D0
  have h100M_le_D : 100 * M ≤ lv.D := by
    have hM2 : 100 ≤ M ^ 2 := by nlinarith only [hM16]
    have h1 : 100 * M ≤ M ^ 3 := by
      have h3 : M ^ 3 = M ^ 2 * M := by ring
      nlinarith only [hM2, hM_pos, h3]
    have h2 : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ (by linarith only [hM16]) (by norm_num)
    linarith only [h1, h2, hM5_le_D]
  have hd_ge1 : 1 ≤ d := by
    rw [hd_eq0, le_div_iff₀ (by linarith only [hM_pos])]; linarith only [h100M_le_D]
  have hd_le_D : d ≤ lv.D := by
    rw [hd_eq0, div_le_iff₀ (by linarith only [hM_pos])]; nlinarith only [hD_pos, hM16]
  have hRb_le_D2 : Rb ≤ lv.D ^ 2 := by
    rw [hRb_eq0, sq]; exact mul_le_mul_of_nonneg_left hQ1000_le_D hD_pos.le
  have hd_le_Rb : d ≤ Rb := by
    have hD_Rb : lv.D ≤ Rb := by
      rw [hRb_eq0]; nlinarith only [hQ1000_ge1, hD_pos]
    linarith only [hd_le_D, hD_Rb]
  have hRb_ge1 : 1 ≤ Rb := le_trans hd_ge1 hd_le_Rb
  have hD_le_D50 : lv.D ≤ D50 := hD_le_D50_0
  have hd_le_D50 : d ≤ D50 := le_trans hd_le_D hD_le_D50
  have hD50_ge16 : 16 ≤ D50 := by linarith only [hD256, hD_le_D50]
  have hD5_le_D50 : lv.D ^ 5 ≤ D50 := hD5_le_D50_0
  have h4Rb : 4 * Rb ≤ D50 / 2 := by
    have h8D2 : 8 * lv.D ^ 2 ≤ lv.D ^ 5 := by
      have hD2 : 8 ≤ lv.D ^ 2 := by nlinarith only [hD256]
      have h8 : (8 : ℝ) ≤ lv.D ^ 3 := by
        have h3 : lv.D ^ 3 = lv.D ^ 2 * lv.D := by ring
        nlinarith only [hD2, hD_pos, h3, hD256]
      have := mul_le_mul_of_nonneg_right h8 (sq_nonneg lv.D)
      linarith only [this, show lv.D ^ 3 * lv.D ^ 2 = lv.D ^ 5 by ring]
    linarith only [hRb_le_D2, h8D2, hD5_le_D50]
  have hwD1000 : lv.w * D1000 = 1 := by
    rw [hw_eq, hD1000_def, ← exp_add, neg_add_cancel, exp_zero]
  have hD_pow_le : ∀ k : ℕ, k ≤ 1000 → lv.D ^ k ≤ D1000 := fun k hk => by
    have h1 : lv.D ^ k = exp ((k : ℝ) * (0.001 * √lv.l)) := by
      change (exp (0.001 * √lv.l)) ^ k = _; rw [← Real.exp_natCast_mul]
    rw [h1, hD1000_def]
    apply exp_le_exp.mpr
    have hk' : (k : ℝ) ≤ 1000 := by exact_mod_cast hk
    have hsq : 0 ≤ √lv.l := sqrt_nonneg _
    nlinarith only [hk', hsq]
  have hL_le_D : lv.L ≤ lv.D := by
    have hQ1_le : lv.Q ≤ lv.Q ^ 50000 := by
      have hge : (1 : ℕ) ≤ 50000 := by decide
      generalize (50000 : ℕ) = N at hge ⊢
      exact le_self_pow₀ hQ1 (by omega)
    exact (hs.L_le_Q.trans hQ1_le).trans hs.Q_pow_le_D
  refine ⟨M, D50, d, Rb, hM_def, hD50_def, hd_def, hRb_def, hM16, hd_ge1, hd_le_Rb, hd_le_D50,
    hRb_ge1, hD50_ge16, h4Rb, fun t ht => ?_⟩
  set δ := lv.delta F t
  have hδ_pos := lv_delta_pos h hs.w_pos ht
  have hdb := delta_bounds_of_scales h hs ht
  have hδ_le : δ ≤ lv.w * lv.D := hdb.2.1.trans (mul_le_mul_of_nonneg_left hL_le_D hs.w_pos.le)
  have hD52_eq : lv.D * lv.D * D50 = lv.D ^ 52 := hD52_eq_0
  have h2δdD : 2 * δ * d * D50 ≤ 1 := by
    have hD53 : 2 * lv.D * lv.D * D50 ≤ D1000 := by
      have h1 : 2 * lv.D * lv.D * D50 ≤ lv.D ^ 53 := by
        calc 2 * lv.D * lv.D * D50 = 2 * (lv.D * lv.D * D50) := by ring
          _ = 2 * lv.D ^ 52 := by rw [hD52_eq]
          _ ≤ lv.D * lv.D ^ 52 := mul_le_mul_of_nonneg_right (by linarith only [hD256]) (pow_nonneg hD_pos.le 52)
          _ = lv.D ^ 53 := (pow_succ' lv.D 52).symm
      exact h1.trans (hD_pow_le 53 (by decide))
    calc 2 * δ * d * D50 ≤ 2 * (lv.w * lv.D) * lv.D * D50 := by
          have ha : 2 * δ * d ≤ 2 * (lv.w * lv.D) * lv.D :=
            mul_le_mul (by linarith only [hδ_le]) hd_le_D (by linarith only [hd_ge1])
              (by nlinarith only [hs.w_pos, hD_pos])
          exact mul_le_mul_of_nonneg_right ha (by linarith only [hD50_ge16])
      _ = lv.w * (2 * lv.D * lv.D * D50) := by ring
      _ ≤ lv.w * D1000 := mul_le_mul_of_nonneg_left hD53 hs.w_pos.le
      _ = 1 := hwD1000
  have h2δd : 2 * δ * d ≤ 1 / 2 := by
    have h1 : 2 * δ * d * 16 ≤ 2 * δ * d * D50 :=
      mul_le_mul_of_nonneg_left hD50_ge16 (by nlinarith only [hδ_pos, hd_ge1])
    linarith only [h1, h2δdD]
  have h2δD : 2 * δ * D50 ≤ 1 := by
    have h1 : 2 * δ * 1 * D50 ≤ 2 * δ * d * D50 := by
      have ha : 2 * δ * 1 ≤ 2 * δ * d := by nlinarith only [hδ_pos, hd_ge1]
      exact mul_le_mul_of_nonneg_right ha (by linarith only [hD50_ge16])
    linarith only [h1, h2δdD]
  have hstrip_tail : 8 * δ ^ 2 * D50 * M ^ 5 ≤ 1 / D50 := by
    rw [le_div_iff₀ (by linarith only [hD50_ge16])]
    have hD50sq : D50 * D50 = lv.D ^ 100 := hD50sq_0
    have hD103_eq : lv.D ^ 2 * lv.D ^ 100 * lv.D = lv.D ^ 103 := by
      have hadd : (103 : ℕ) = 2 + 100 + 1 := by decide
      generalize (103 : ℕ) = A at hadd ⊢; generalize (100 : ℕ) = B at hadd ⊢
      rw [hadd, pow_add, pow_add, pow_one]
    have hD104 : 8 * lv.D ^ 2 * lv.D ^ 100 * lv.D ≤ D1000 := by
      have h2 : 8 * lv.D ^ 103 ≤ lv.D ^ 104 := by
        calc 8 * lv.D ^ 103 ≤ lv.D * lv.D ^ 103 :=
              mul_le_mul_of_nonneg_right (by linarith only [hD256]) (pow_nonneg hD_pos.le 103)
          _ = lv.D ^ 104 := (pow_succ' lv.D 103).symm
      rw [show 8 * lv.D ^ 2 * lv.D ^ 100 * lv.D = 8 * (lv.D ^ 2 * lv.D ^ 100 * lv.D) by ring, hD103_eq]
      exact h2.trans (hD_pow_le 104 (by decide))
    have hδ2 : δ ^ 2 ≤ lv.w * lv.D ^ 2 := by
      have h1 : δ ^ 2 ≤ (lv.w * lv.D) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le 2
      have h2 : (lv.w * lv.D) ^ 2 = lv.w * (lv.w * lv.D ^ 2) := by ring
      have h3 : lv.w * (lv.w * lv.D ^ 2) ≤ 1 * (lv.w * lv.D ^ 2) :=
        mul_le_mul_of_nonneg_right hs.w_le_one (mul_nonneg hs.w_pos.le (sq_nonneg lv.D))
      linarith only [h1, h2, h3]
    calc 8 * δ ^ 2 * D50 * M ^ 5 * D50
        = 8 * δ ^ 2 * (D50 * D50) * M ^ 5 := by ring
      _ = 8 * δ ^ 2 * lv.D ^ 100 * M ^ 5 := by rw [hD50sq]
      _ ≤ 8 * (lv.w * lv.D ^ 2) * lv.D ^ 100 * lv.D := by
          have ha : 8 * δ ^ 2 ≤ 8 * (lv.w * lv.D ^ 2) := by linarith only [hδ2]
          have hb : 8 * δ ^ 2 * lv.D ^ 100 ≤ 8 * (lv.w * lv.D ^ 2) * lv.D ^ 100 :=
            mul_le_mul_of_nonneg_right ha (pow_nonneg hD_pos.le 100)
          exact mul_le_mul hb hM5_le_D (pow_nonneg hM_pos.le 5)
            (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hs.w_pos.le (sq_nonneg lv.D)))
              (pow_nonneg hD_pos.le 100))
      _ = lv.w * (8 * lv.D ^ 2 * lv.D ^ 100 * lv.D) := by ring
      _ ≤ lv.w * D1000 := mul_le_mul_of_nonneg_left hD104 hs.w_pos.le
      _ = 1 := hwD1000
  have hchart_ball : 6 * δ * (2 * Rb + 1) < 1 / 4 := by
    have h2Rb1 : 2 * Rb + 1 ≤ 3 * lv.D ^ 2 := by
      have h1D2 : 1 ≤ lv.D ^ 2 := by nlinarith only [hD256]
      linarith only [hRb_le_D2, h1D2]
    have h72 : 72 * lv.D ^ 3 < D1000 := by
      have h1 : 72 * lv.D ^ 3 < lv.D ^ 4 := by
        calc 72 * lv.D ^ 3 < lv.D * lv.D ^ 3 :=
              mul_lt_mul_of_pos_right (by linarith only [hD256]) (pow_pos hD_pos 3)
          _ = lv.D ^ 4 := (pow_succ' lv.D 3).symm
      exact h1.trans_le (hD_pow_le 4 (by decide))
    calc 6 * δ * (2 * Rb + 1) ≤ 6 * (lv.w * lv.D) * (3 * lv.D ^ 2) :=
          mul_le_mul (by linarith only [hδ_le]) h2Rb1 (by linarith only [hRb_ge1])
            (mul_nonneg (by norm_num) (mul_nonneg hs.w_pos.le hD_pos.le))
      _ = (1 / 4) * (lv.w * (72 * lv.D ^ 3)) := by ring
      _ < (1 / 4) * (lv.w * D1000) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h72 hs.w_pos) (by norm_num)
      _ = 1 / 4 := by rw [hwD1000, mul_one]
  have hhigh_exp : ((δ * d)⁻¹) ^ 2 * exp (-M ^ (3 / 2 : ℝ)) ≤ exp (-M) := by
    have hδ_lo : exp (-(K.C + 2) * lv.l) ≤ δ := hdb.1
    have hδinv : δ⁻¹ ≤ exp ((K.C + 2) * lv.l) := by
      have h1 := inv_anti₀ (exp_pos _) hδ_lo
      rwa [← exp_neg, neg_mul, neg_neg] at h1
    have hδinv2 : (δ⁻¹) ^ 2 ≤ exp (√M / 10) := by
      have h1 : (δ⁻¹) ^ 2 ≤ (exp ((K.C + 2) * lv.l)) ^ 2 :=
        pow_le_pow_left₀ (inv_nonneg.mpr hδ_pos.le) hδinv 2
      have h2 : (exp ((K.C + 2) * lv.l)) ^ 2 = exp (2 * ((K.C + 2) * lv.l)) := by
        rw [sq, ← exp_add]; exact congrArg exp (by ring)
      rw [h2] at h1
      exact h1.trans (exp_le_exp.mpr (by linarith only [hl_sqrtM]))
    have hdinv2 : (d⁻¹) ^ 2 ≤ 1 := by
      have : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
      nlinarith only [this, inv_nonneg.mpr (by linarith only [hd_ge1] : (0 : ℝ) ≤ d)]
    have hprod : ((δ * d)⁻¹) ^ 2 ≤ exp (√M / 10) := by
      rw [mul_inv, mul_pow]
      calc (δ⁻¹) ^ 2 * (d⁻¹) ^ 2 ≤ (δ⁻¹) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hdinv2 (sq_nonneg _)
        _ = (δ⁻¹) ^ 2 := mul_one _
        _ ≤ exp (√M / 10) := hδinv2
    have hM32_ge : M + √M / 10 ≤ M ^ (3 / 2 : ℝ) := by
      have hsq : √M ≥ 4 := by
        have h16 : (4 : ℝ) ^ 2 ≤ M := by linarith only [hM16]
        have := Real.sqrt_le_sqrt h16; rwa [Real.sqrt_sq (by norm_num)] at this
      have hmul : M ^ (3 / 2 : ℝ) = M * √M := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hM_pos.le (by norm_num)]; norm_num
      have hsqrt_le : √M ≤ M := by
        have : M ≤ M ^ 2 := by nlinarith only [hM16]
        have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_sq hM_pos.le] at this
      nlinarith only [hsq, hmul, hsqrt_le, hM16]
    calc ((δ * d)⁻¹) ^ 2 * exp (-M ^ (3 / 2 : ℝ))
        ≤ exp (√M / 10) * exp (-M ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hprod (exp_pos _).le
      _ = exp (√M / 10 + -M ^ (3 / 2 : ℝ)) := (exp_add _ _).symm
      _ ≤ exp (-M) := exp_le_exp.mpr (by linarith only [hM32_ge])
  exact ⟨hδ_pos, h2δd, h2δdD, h2δD, hstrip_tail, hchart_ball, hhigh_exp⟩

/-- Arithmetic combiner for Part B of Lemma 4.2 `(e:farq)`. -/
private lemma far_strip_combine_arith {C_ef C_T d M Rb D50 : ℝ} {n : ℕ}
    (hCef1 : 1 ≤ C_ef) (hCT1 : 1 ≤ C_T) (hd_pos : 0 < d) (hM_pos : 0 < M)
    (hRb_pos : 0 < Rb) (hD50_pos : 0 < D50) (lhs : ℝ)
    (hle : lhs ≤
      4 * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (M ^ 5 / d) +
      (C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n +
       (if n = 0 then (64 * C_ef ^ 2 + 160 * C_T ^ 2) else
          (8 * 4 ^ n * C_ef ^ (n + 1) + 80 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n)) * (Rb / D50) +
      (C_ef ^ (n + 1) + 2 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M)) :
    lhs ≤ (256 * (C_ef + C_T + 1) ^ 2) ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n *
      (M ^ 5 / d + Rb / D50 + exp (-M)) := by
  set Cf : ℝ := 256 * (C_ef + C_T + 1) ^ 2
  have hS : 1 ≤ C_ef + C_T + 1 := by linarith only [hCef1, hCT1]
  have hS_sq : C_ef + C_T + 1 ≤ (C_ef + C_T + 1) ^ 2 := by nlinarith only [hS]
  have hCef_pow : C_ef ^ (n + 1) ≤ (C_ef + C_T + 1) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith only [hCef1]) (by linarith only [hCT1]) (n + 1)
  have hCT_pow : C_T ^ (n + 1) ≤ (C_ef + C_T + 1) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith only [hCT1]) (by linarith only [hCef1]) (n + 1)
  have hS_pow_sq : (C_ef + C_T + 1) ^ (n + 1) ≤ ((C_ef + C_T + 1) ^ 2) ^ (n + 1) :=
    pow_le_pow_left₀ (by linarith only [hS]) hS_sq (n + 1)
  have hCf_eq : Cf ^ (n + 1) = 256 ^ (n + 1) * ((C_ef + C_T + 1) ^ 2) ^ (n + 1) := by
    dsimp only [Cf]; rw [mul_pow]
  have h4_le : (4 : ℝ) ≤ 256 ^ (n + 1) := by
    have h1 : (256 : ℝ) ≤ 256 ^ (n + 1) := le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)
    linarith only [h1]
  have hcoef1 : 4 * C_ef ^ (n + 1) ≤ Cf ^ (n + 1) := by
    rw [hCf_eq]
    exact mul_le_mul h4_le (hCef_pow.trans hS_pow_sq) (by positivity) (by positivity)
  have hcoef3 : C_ef ^ (n + 1) + 2 * C_T ^ (n + 1) ≤ Cf ^ (n + 1) := by
    rw [hCf_eq]
    have h1 : C_ef ^ (n + 1) + 2 * C_T ^ (n + 1) ≤ 3 * ((C_ef + C_T + 1) ^ 2) ^ (n + 1) := by
      linarith only [hCef_pow.trans hS_pow_sq, hCT_pow.trans hS_pow_sq]
    have h3 : (3 : ℝ) ≤ 256 ^ (n + 1) := by linarith only [h4_le]
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hcoef2 : C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n +
      (if n = 0 then (64 * C_ef ^ 2 + 160 * C_T ^ 2) else
        (8 * 4 ^ n * C_ef ^ (n + 1) + 80 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n) ≤
      Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n := by
    split_ifs with hn0
    · subst hn0
      simp only [Nat.factorial_zero, Nat.cast_one, one_pow, pow_zero, div_one, mul_one,
        Nat.zero_add, pow_one]
      have hCT2 : C_T ≤ C_T ^ 2 := by nlinarith only [hCT1]
      have hsq : C_ef ^ 2 + C_T ^ 2 ≤ (C_ef + C_T + 1) ^ 2 := by nlinarith only [hCef1, hCT1]
      dsimp only [Cf]
      nlinarith only [hCT2, hsq, sq_nonneg C_ef, sq_nonneg C_T]
    · have hrew : C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n +
          (8 * 4 ^ n * C_ef ^ (n + 1) + 80 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n =
          (8 * 4 ^ n * C_ef ^ (n + 1) + 81 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (pow_nonneg hd_pos.le n)
      rw [hCf_eq]
      have hnum : (8 : ℝ) * 4 ^ n + 81 ≤ 256 ^ (n + 1) := by
        have h4n : (4 : ℝ) ^ n ≤ 256 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
        have h1n : (1 : ℝ) ≤ 256 ^ n := one_le_pow₀ (by norm_num)
        have hpow : (256 : ℝ) ^ (n + 1) = 256 * 256 ^ n := pow_succ' 256 n
        linarith only [h4n, h1n, hpow]
      calc 8 * 4 ^ n * C_ef ^ (n + 1) + 81 * C_T ^ (n + 1)
          ≤ 8 * 4 ^ n * ((C_ef + C_T + 1) ^ 2) ^ (n + 1) +
            81 * ((C_ef + C_T + 1) ^ 2) ^ (n + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left (hCef_pow.trans hS_pow_sq) (by positivity))
              (mul_le_mul_of_nonneg_left (hCT_pow.trans hS_pow_sq) (by norm_num))
        _ = (8 * 4 ^ n + 81) * ((C_ef + C_T + 1) ^ 2) ^ (n + 1) := by ring
        _ ≤ 256 ^ (n + 1) * ((C_ef + C_T + 1) ^ 2) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
  have h1 : 4 * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (M ^ 5 / d) ≤
      Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (M ^ 5 / d) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef1 (sq_nonneg _)) (pow_nonneg hd_pos.le n))
      (div_nonneg (pow_nonneg hM_pos.le 5) hd_pos.le)
  have h2 : (C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n +
      (if n = 0 then (64 * C_ef ^ 2 + 160 * C_T ^ 2) else
        (8 * 4 ^ n * C_ef ^ (n + 1) + 80 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n)) * (Rb / D50) ≤
      Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) :=
    mul_le_mul_of_nonneg_right hcoef2 (div_nonneg hRb_pos.le hD50_pos.le)
  have h3 : (C_ef ^ (n + 1) + 2 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) ≤
      Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef3 (sq_nonneg _)) (pow_nonneg hd_pos.le n))
      (exp_pos _).le
  linarith only [hle, h1, h2, h3,
    show Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (M ^ 5 / d + Rb / D50 + exp (-M)) =
      Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (M ^ 5 / d) +
      Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) +
      Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) by ring]

/-- `w ↦ (‖w‖ ^ (n + 2))⁻¹` is integrable on `{w : ℝ × ℝ | r ≤ ‖w‖}` for `0 < r` and `1 ≤ n`. -/
private lemma integrableOn_inv_norm_pow_exterior {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) :
    IntegrableOn (fun w : ℝ × ℝ => (‖w‖ ^ (n + 2))⁻¹) {w : ℝ × ℝ | r ≤ ‖w‖} := by
  let g : ℝ → ℝ := fun x => ((r + |x|) ^ (3 / 2 : ℝ))⁻¹
  have hg_pos_int : IntegrableOn g (Ici 0) := by
    have h1 : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Ioi r) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hr
    have h2 : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Ici r) :=
      h1.congr_set_ae Ioi_ae_eq_Ici.symm
    have hmp := measurePreserving_add_left (volume : Measure ℝ) r
    have hpre : (fun x : ℝ => r + x) ⁻¹' Ici r = Ici 0 := by ext x; simp
    have h3 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.addLeft r).measurableEmbedding
      (f := fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (s := Ici r)).mpr h2
    rw [hpre] at h3
    refine h3.congr_fun (fun x hx => ?_) measurableSet_Ici
    dsimp only [g, Function.comp_apply]
    rw [abs_of_nonneg hx, Real.rpow_neg (by linarith [mem_Ici.mp hx])]
  have hg_neg_int : IntegrableOn g (Iic 0) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic 0 := by ext x; simp
    have h1 := (hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := g) (s := Ici 0)).mpr hg_pos_int
    rw [hpre] at h1
    refine h1.congr_fun (fun x _ => ?_) measurableSet_Iic
    simp [g]
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, show (univ : Set ℝ) = Ici 0 ∪ Iic 0 from by ext x; simp]
    exact hg_pos_int.union hg_neg_int
  have hprod_int : Integrable (fun w : ℝ × ℝ => (8 / r ^ (n - 1)) * (g w.1 * g w.2)) := by
    have h1 : Integrable (fun w : ℝ × ℝ => g w.1 * g w.2) := by
      rw [Measure.volume_eq_prod]; exact hg_int.mul_prod hg_int
    exact h1.const_mul (8 / r ^ (n - 1))
  have hS_m : MeasurableSet {w : ℝ × ℝ | r ≤ ‖w‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  refine Integrable.mono' hprod_int.integrableOn ?_ ?_
  · exact ((continuous_norm.pow (n + 2)).measurable.inv).aestronglyMeasurable
  · refine (ae_restrict_mem hS_m).mono fun w hw => ?_
    have hwr : r ≤ ‖w‖ := hw
    have hwn : 0 < ‖w‖ := hr.trans_le hwr
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : r + |w.1| ≤ 2 * ‖w‖ := by
      have := norm_fst_le w; rw [Real.norm_eq_abs] at this; linarith
    have h2 : r + |w.2| ≤ 2 * ‖w‖ := by
      have := norm_snd_le w; rw [Real.norm_eq_abs] at this; linarith
    have hprod_le : (r + |w.1|) * (r + |w.2|) ≤ 4 * ‖w‖ ^ 2 := by
      calc (r + |w.1|) * (r + |w.2|) ≤ (2 * ‖w‖) * (2 * ‖w‖) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 4 * ‖w‖ ^ 2 := by ring
    have hrpow_le : ((r + |w.1|) * (r + |w.2|)) ^ (3 / 2 : ℝ) ≤ 8 * ‖w‖ ^ 3 := by
      have h4 : (4 * ‖w‖ ^ 2) ^ (3 / 2 : ℝ) = 8 * ‖w‖ ^ 3 := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast ‖w‖ 2,
          ← Real.rpow_mul (norm_nonneg w)]
        have h432 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast 2 2, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h432, show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by push_cast; norm_num, Real.rpow_natCast]
      exact (Real.rpow_le_rpow (by positivity) hprod_le (by norm_num)).trans_eq h4
    have h3_le : (‖w‖ ^ 3)⁻¹ ≤ 8 * (g w.1 * g w.2) := by
      dsimp only [g]
      rw [← mul_inv, ← Real.mul_rpow (by positivity) (by positivity),
        ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos hwn 3) (Real.rpow_pos_of_pos (by positivity) _)]
      linarith
    have hpow_split : ‖w‖ ^ (n + 2) = ‖w‖ ^ (n - 1) * ‖w‖ ^ 3 := by
      rw [← pow_add, show n - 1 + 3 = n + 2 by omega]
    have hr_le : r ^ (n - 1) ≤ ‖w‖ ^ (n - 1) := pow_le_pow_left₀ hr.le hw _
    calc (‖w‖ ^ (n + 2))⁻¹ = (‖w‖ ^ (n - 1))⁻¹ * (‖w‖ ^ 3)⁻¹ := by rw [hpow_split, mul_inv]
      _ ≤ (r ^ (n - 1))⁻¹ * (8 * (g w.1 * g w.2)) :=
          mul_le_mul (inv_anti₀ (pow_pos hr _) hr_le) h3_le (by positivity) (by positivity)
      _ = 8 / r ^ (n - 1) * (g w.1 * g w.2) := by rw [div_eq_mul_inv]; ring

/-- `euclidFar` exterior integral bound for `E_out` when `1 ≤ n`. -/
private lemma far_strip_est_out_ef (ϱ : GevreyBump) {C_ef : ℝ} (hCef1 : 1 ≤ C_ef)
    (hCef : ∀ d > 0, ∀ (n : ℕ) (w : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) w‖ ≤
        C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen w) ^ (n + 2))
    {lv : Level} {F : ℝ → Mat2} {t : ℝ} {q : ℝ × ℝ → ℝ}
    (hg : 0 < Frame.g F t) (hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ_pos : 0 < lv.delta F t) (hci_cont : Continuous (lv.chartInv F t))
    (hq_meas : Measurable q) (hq_abs : ∀ z' ∈ cell, |q z'| ≤ 1)
    {D50 d Rb : ℝ} (hd_pos : 0 < d) (hD50_pos : 0 < D50) (h4Rb : 4 * Rb ≤ D50 / 2)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ × ℝ} (hp : p ∈ sqr (2 * Rb)) :
    let E_out : Set (ℝ × ℝ) :=
      {z' ∈ cell | D50 < |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2|}
    ((lv.delta F t) ^ 2)⁻¹ *
      ‖∫ z' in E_out, q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖ ≤
      8 * 4 ^ n * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / D50 ^ n := by
  intro E_out
  set O := Frame.O F t
  set δ := lv.delta F t
  have hCef_pos : 0 < C_ef := by linarith only [hCef1]
  have hmeas_sum : Measurable (fun z' : ℝ × ℝ => |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2|) :=
    ((continuous_fst.comp hci_cont).abs.add (continuous_snd.comp hci_cont).abs).measurable
  have hEo_m : MeasurableSet E_out :=
    Repr.measurableSet_cell.inter (measurableSet_lt measurable_const hmeas_sum)
  have hEo_sub : E_out ⊆ cell := fun _ h => h.1
  let Ext_p : Set (ℝ × ℝ) := {p' : ℝ × ℝ | D50 / 4 ≤ ‖p' - p‖}
  have hExt_m : MeasurableSet Ext_p :=
    measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable
  have hEo_sub_ext : E_out ⊆ lv.chart F t '' Ext_p := by
    intro z' hz'
    refine ⟨lv.chartInv F t z', ?_, chart_chartInv lv hposF hδ_pos.ne' z'⟩
    set p' := lv.chartInv F t z'
    have hp_sum : |p.1| + |p.2| ≤ 4 * Rb := by linarith [hp.1, hp.2]
    have htri1 : |p'.1| - |p.1| ≤ |p'.1 - p.1| := abs_sub_abs_le_abs_sub p'.1 p.1
    have htri2 : |p'.2| - |p.2| ≤ |p'.2 - p.2| := abs_sub_abs_le_abs_sub p'.2 p.2
    have hsum_diff : D50 / 2 ≤ |p'.1 - p.1| + |p'.2 - p.2| := by
      linarith only [hz'.2, hp_sum, h4Rb, htri1, htri2]
    have hnorm_ge : D50 / 4 ≤ ‖p' - p‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub]
      rcases le_total |p'.1 - p.1| |p'.2 - p.2| with hle | hle
      · rw [max_eq_right hle]; linarith only [hsum_diff, hle]
      · rw [max_eq_left hle]; linarith only [hsum_diff, hle]
    exact hnorm_ge
  have hdom_int_p : IntegrableOn (fun p' : ℝ × ℝ => (‖p' - p‖ ^ (n + 2))⁻¹) Ext_p := by
    have hshift := measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) p
    have hpre : (fun p' => p' - p) ⁻¹' {w : ℝ × ℝ | D50 / 4 ≤ ‖w‖} = Ext_p := rfl
    rw [← hpre]
    exact (hshift.integrableOn_comp_preimage (MeasurableEquiv.subRight p).measurableEmbedding
      (f := fun w : ℝ × ℝ => (‖w‖ ^ (n + 2))⁻¹) (s := {w : ℝ × ℝ | D50 / 4 ≤ ‖w‖})).mpr
      (integrableOn_inv_norm_pow_exterior (by positivity) hn)
  have hExt_img_int : IntegrableOn
      (fun z' : ℝ × ℝ => C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 *
        (‖lv.chartInv F t z' - p‖ ^ (n + 2))⁻¹) (lv.chart F t '' Ext_p) := by
    let chL : ℝ × ℝ →L[ℝ] ℝ × ℝ := mulPCLM (δ • O)
    have hchL : ∀ w, chL w = lv.chart F t w := fun w => by
      rw [mulPCLM_apply]; ext <;> simp [Level.chart, mulP, O, δ] <;> ring
    have hch_inj : InjOn (lv.chart F t) Ext_p := fun x _ y _ hxy => by
      have := congrArg (lv.chartInv F t) hxy
      rwa [chartInv_chart lv hposF hδ_pos.ne', chartInv_chart lv hposF hδ_pos.ne'] at this
    have hch_fd : ∀ w ∈ Ext_p, HasFDerivWithinAt (lv.chart F t) chL Ext_p w := fun w _ => by
      have : lv.chart F t = fun u => chL u := funext fun u => (hchL u).symm
      rw [this]; exact chL.hasFDerivAt.hasFDerivWithinAt
    have hch_det : |chL.det| = δ ^ 2 := by
      rw [ContinuousLinearMap.det, det_mulPCLM]
      have hd : O 0 0 * O 1 1 - O 0 1 * O 1 0 = 1 := by
        have := frame_O_det hg; rwa [Matrix.det_fin_two] at this
      simp only [Matrix.smul_apply, smul_eq_mul]
      have hval : δ * O 0 0 * (δ * O 1 1) - δ * O 0 1 * (δ * O 1 0) = δ ^ 2 := by
        linear_combination δ ^ 2 * hd
      rw [hval, abs_of_nonneg (sq_nonneg δ)]
    rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hExt_m
      hch_fd hch_inj]
    simp only [hch_det, smul_eq_mul]
    have hcm : IntegrableOn (fun p' : ℝ × ℝ =>
        δ ^ 2 * (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2) * (‖p' - p‖ ^ (n + 2))⁻¹) Ext_p :=
      hdom_int_p.const_mul (δ ^ 2 * (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2))
    refine hcm.congr_fun (fun p' _ => ?_) hExt_m
    rw [chartInv_chart lv hposF hδ_pos.ne' p']; ring
  have h1 : ‖∫ z' in E_out, q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖ ≤
      ∫ z' in lv.chart F t '' Ext_p,
        C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (‖lv.chartInv F t z' - p‖ ^ (n + 2))⁻¹ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hcont_ef : ContinuousOn (fun z' => iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')) cell :=
      ((FarKernelAux.euclidFar_contDiff ϱ hd_pos).continuous_iteratedFDeriv (mod_cast le_top)).comp
        (continuous_const.sub hci_cont) |>.continuousOn
    have hpt_bd : ∀ z' ∈ E_out,
        ‖q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖ ≤
        C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (‖lv.chartInv F t z' - p‖ ^ (n + 2))⁻¹ := by
      intro z' hz'
      rw [norm_smul, Real.norm_eq_abs]
      have hmem_ext : D50 / 4 ≤ ‖lv.chartInv F t z' - p‖ := by
        rcases hEo_sub_ext hz' with ⟨p', hp', hpeq⟩
        rwa [← hpeq, chartInv_chart lv hposF hδ_pos.ne' p']
      have hnorm_pos : 0 < ‖lv.chartInv F t z' - p‖ := lt_of_lt_of_le (by positivity) hmem_ext
      have helen_ge : ‖lv.chartInv F t z' - p‖ ≤ d + elen (p - lv.chartInv F t z') := by
        have h1' : ‖p - lv.chartInv F t z'‖ ≤ elen (p - lv.chartInv F t z') := norm_le_elen_aux _
        rw [norm_sub_rev] at h1'; linarith
      have hdiv_le : C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t z')) ^ (n + 2) ≤
          C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (‖lv.chartInv F t z' - p‖ ^ (n + 2))⁻¹ := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hnorm_pos _)
          (pow_le_pow_left₀ hnorm_pos.le helen_ge _)
      calc |q z'| * ‖iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖
          ≤ 1 * (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (‖lv.chartInv F t z' - p‖ ^ (n + 2))⁻¹) :=
            mul_le_mul (hq_abs z' (hEo_sub hz')) ((hCef d hd_pos n _).trans hdiv_le) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hint_n : IntegrableOn (fun z' => ‖q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖) E_out :=
      Integrable.mono' (hExt_img_int.mono_set hEo_sub_ext)
        (hq_meas.aestronglyMeasurable.smul ((hcont_ef.mono hEo_sub).aestronglyMeasurable hEo_m)).norm
        ((ae_restrict_mem hEo_m).mono fun z' hz' => by rw [norm_norm]; exact hpt_bd z' hz')
    exact (setIntegral_mono_on hint_n (hExt_img_int.mono_set hEo_sub_ext) hEo_m hpt_bd).trans
      (setIntegral_mono_set hExt_img_int (ae_of_all _ fun _ => by positivity)
        (Filter.Eventually.of_forall hEo_sub_ext))
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg δ))
  rw [integral_image_chart lv hposF hδ_pos hExt_m, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (sq_pos_of_pos hδ_pos).ne', one_mul] at h2
  refine h2.trans ?_
  have hcongr_ext : ∫ p' in Ext_p,
      C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (‖lv.chartInv F t (lv.chart F t p') - p‖ ^ (n + 2))⁻¹ =
      C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * ∫ p' in Ext_p, (‖p' - p‖ ^ (n + 2))⁻¹ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hExt_m fun p' _ => ?_
    rw [chartInv_chart lv hposF hδ_pos.ne' p']
  rw [hcongr_ext]
  have hshift_eq : ∫ p' in Ext_p, (‖p' - p‖ ^ (n + 2))⁻¹ =
      ∫ w in {w : ℝ × ℝ | D50 / 4 ≤ ‖w‖}, (‖w‖ ^ (n + 2))⁻¹ := by
    have hshift := measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) p
    exact hshift.setIntegral_preimage_emb (MeasurableEquiv.subRight p).measurableEmbedding
      (fun w : ℝ × ℝ => (‖w‖ ^ (n + 2))⁻¹) {w : ℝ × ℝ | D50 / 4 ≤ ‖w‖}
  rw [hshift_eq]
  have hext_bd := integral_inv_norm_pow_exterior_le (by positivity : 0 < D50 / 4) hn
  have hrew_div : 8 / (D50 / 4) ^ n = 8 * 4 ^ n / D50 ^ n := by
    rw [div_pow, div_div_eq_mul_div]
  rw [hrew_div] at hext_bd
  calc C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * ∫ w in {w : ℝ × ℝ | D50 / 4 ≤ ‖w‖}, (‖w‖ ^ (n + 2))⁻¹
      ≤ C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (8 * 4 ^ n / D50 ^ n) :=
        mul_le_mul_of_nonneg_left hext_bd (by positivity)
    _ = 8 * 4 ^ n * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / D50 ^ n := by ring

/-- `euclidFar` strip integral bound for `E_strip`. -/
private lemma far_strip_est_strip_ef (ϱ : GevreyBump) {C_ef : ℝ} (hCef1 : 1 ≤ C_ef)
    (hCef : ∀ d > 0, ∀ (n : ℕ) (w : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) w‖ ≤
        C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen w) ^ (n + 2))
    {lv : Level} {F : ℝ → Mat2} {t : ℝ} {q : ℝ × ℝ → ℝ}
    (hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2)
    (hδ_pos : 0 < lv.delta F t) (hci_cont : Continuous (lv.chartInv F t))
    (hq_meas : Measurable q) (hq_abs : ∀ z' ∈ cell, |q z'| ≤ 1)
    {M D50 d : ℝ} (hM_pos : 0 < M) (hd_pos : 0 < d) (hD50_pos : 0 < D50)
    (n : ℕ) (p : ℝ × ℝ) :
    let E_strip : Set (ℝ × ℝ) :=
      {z' ∈ cell | |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2| ≤ D50 ∧
        |(lv.chartInv F t z').2| < M ^ 5}
    ((lv.delta F t) ^ 2)⁻¹ *
      ‖∫ z' in E_strip, q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖ ≤
      4 * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (M ^ 5 / d) := by
  intro E_strip
  set O := Frame.O F t
  set δ := lv.delta F t
  have hCef_pos : 0 < C_ef := by linarith only [hCef1]
  have hmeas_sum : Measurable (fun z' : ℝ × ℝ => |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2|) :=
    ((continuous_fst.comp hci_cont).abs.add (continuous_snd.comp hci_cont).abs).measurable
  have hmeas_Y : Measurable (fun z' : ℝ × ℝ => |(lv.chartInv F t z').2|) :=
    (continuous_snd.comp hci_cont).abs.measurable
  have hEs_m : MeasurableSet E_strip :=
    Repr.measurableSet_cell.inter ((measurableSet_le hmeas_sum measurable_const).inter
      (measurableSet_lt hmeas_Y measurable_const))
  have hEs_sub : E_strip ⊆ cell := fun _ h => h.1
  let R_box : Set (ℝ × ℝ) := Icc (-D50) D50 ×ˢ Icc (-M ^ 5) (M ^ 5)
  have hR_m : MeasurableSet R_box := measurableSet_Icc.prod measurableSet_Icc
  have hEs_sub_img : E_strip ⊆ lv.chart F t '' R_box := by
    intro z' hz'
    refine ⟨lv.chartInv F t z', ⟨abs_le.mp ?_, abs_le.mp hz'.2.2.le⟩,
      chart_chartInv lv hposF hδ_pos.ne' z'⟩
    linarith [hz'.2.1, abs_nonneg (lv.chartInv F t z').2]
  have hEf_c : Continuous (fun w : ℝ × ℝ =>
      C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t w)) ^ (n + 2)) := by
    refine continuous_const.div ?_ (fun w => pow_ne_zero (n + 2)
      (add_pos_of_pos_of_nonneg hd_pos (elen_nonneg _)).ne')
    exact (continuous_const.add ((continuous_const.sub hci_cont).fst.pow 2 |>.add
      ((continuous_const.sub hci_cont).snd.pow 2) |>.sqrt)).pow (n + 2)
  have hint_dom_img : IntegrableOn (fun w : ℝ × ℝ =>
      C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t w)) ^ (n + 2))
      (lv.chart F t '' R_box) := by
    have hcomp : IsCompact (lv.chart F t '' R_box) := by
      have hch_c : Continuous (lv.chart F t) := by
        have heq : lv.chart F t = mulPCLM (δ • O) :=
          funext fun w => by ext <;> simp [Level.chart, mulPCLM, mulP, O, δ] <;> ring
        rw [heq]; exact (mulPCLM _).continuous
      exact (isCompact_Icc.prod isCompact_Icc).image hch_c
    exact hEf_c.continuousOn.integrableOn_compact hcomp
  have h1 : ‖∫ z' in E_strip, q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖ ≤
      ∫ z' in lv.chart F t '' R_box,
        C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t z')) ^ (n + 2) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hcont_ef : ContinuousOn (fun z' => iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')) cell :=
      ((FarKernelAux.euclidFar_contDiff ϱ hd_pos).continuous_iteratedFDeriv (mod_cast le_top)).comp
        (continuous_const.sub hci_cont) |>.continuousOn
    have hint_n : IntegrableOn (fun z' => ‖q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖) E_strip :=
      Integrable.mono' (hint_dom_img.mono_set hEs_sub_img)
        (hq_meas.aestronglyMeasurable.smul ((hcont_ef.mono hEs_sub).aestronglyMeasurable hEs_m)).norm
        ((ae_restrict_mem hEs_m).mono fun z' hz' => by
          rw [norm_norm, norm_smul, Real.norm_eq_abs]
          calc |q z'| * ‖iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖
              ≤ 1 * (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t z')) ^ (n + 2)) :=
                mul_le_mul (hq_abs z' (hEs_sub hz')) (hCef d hd_pos n _) (norm_nonneg _) zero_le_one
            _ = _ := one_mul _)
    have h1' : ∫ z' in E_strip, ‖q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖ ≤
        ∫ z' in E_strip, C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t z')) ^ (n + 2) := by
      refine setIntegral_mono_on hint_n (hint_dom_img.mono_set hEs_sub_img) hEs_m fun z' hz' => ?_
      rw [norm_smul, Real.norm_eq_abs]
      calc |q z'| * ‖iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖
          ≤ 1 * (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t z')) ^ (n + 2)) :=
            mul_le_mul (hq_abs z' (hEs_sub hz')) (hCef d hd_pos n _) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    refine h1'.trans (setIntegral_mono_set hint_dom_img
      (ae_of_all _ fun _ => div_nonneg (mul_nonneg (pow_nonneg hCef_pos.le _) (sq_nonneg _))
        (pow_nonneg (add_nonneg hd_pos.le (elen_nonneg _)) _))
      (Filter.Eventually.of_forall hEs_sub_img))
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (sq_nonneg δ))
  rw [integral_image_chart lv hposF hδ_pos hR_m, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (sq_pos_of_pos hδ_pos).ne', one_mul] at h2
  refine h2.trans ?_
  have hcongr_R : ∫ p' in R_box,
      C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t (lv.chart F t p'))) ^ (n + 2) =
      C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 *
        ∫ p' in R_box, ((d + elen (p - p')) ^ (n + 2))⁻¹ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hR_m fun p' _ => ?_
    rw [chartInv_chart lv hposF hδ_pos.ne' p', div_eq_mul_inv]
  rw [hcongr_R]
  have hbox_le : ∫ p' in R_box, ((d + elen (p - p')) ^ (n + 2))⁻¹ ≤ 4 * M ^ 5 / d ^ (n + 1) := by
    have hdom_c : Continuous (fun p' : ℝ × ℝ => ((d + |p'.1 - p.1|) ^ (n + 2))⁻¹) :=
      ((continuous_const.add (continuous_fst.sub continuous_const).abs).pow (n + 2)).inv₀
        fun _ => pow_ne_zero (n + 2) (add_pos_of_pos_of_nonneg hd_pos (abs_nonneg _)).ne'
    have h1_c : Continuous (fun p' : ℝ × ℝ => ((d + elen (p - p')) ^ (n + 2))⁻¹) :=
      ((continuous_const.add (((continuous_const.sub continuous_id).fst.pow 2 |>.add
        ((continuous_const.sub continuous_id).snd.pow 2)).sqrt)).pow (n + 2)).inv₀
        fun _ => pow_ne_zero (n + 2) (add_pos_of_pos_of_nonneg hd_pos (elen_nonneg _)).ne'
    have hR_comp : IsCompact R_box := isCompact_Icc.prod isCompact_Icc
    have hmono : ∫ p' in R_box, ((d + elen (p - p')) ^ (n + 2))⁻¹ ≤
        ∫ p' in R_box, ((d + |p'.1 - p.1|) ^ (n + 2))⁻¹ := by
      refine setIntegral_mono_on (h1_c.continuousOn.integrableOn_compact hR_comp)
        (hdom_c.continuousOn.integrableOn_compact hR_comp) hR_m fun p' _ => ?_
      refine inv_anti₀ (pow_pos (add_pos_of_pos_of_nonneg hd_pos (abs_nonneg _)) _)
        (pow_le_pow_left₀ (add_nonneg hd_pos.le (abs_nonneg _)) ?_ _)
      have hge : |p'.1 - p.1| ≤ elen (p - p') := by
        rw [abs_sub_comm]
        have h' := (norm_fst_le (p - p')).trans (norm_le_elen_aux (p - p'))
        rwa [Real.norm_eq_abs, Prod.fst_sub] at h'
      linarith
    refine hmono.trans ?_
    have hM5_nn : (0 : ℝ) ≤ M ^ 5 - -M ^ 5 := by
      have := pow_nonneg hM_pos.le 5; linarith
    have hprod : ∫ p' in R_box, ((d + |p'.1 - p.1|) ^ (n + 2))⁻¹ =
        (∫ x in Icc (-D50) D50, ((d + |x - p.1|) ^ (n + 2))⁻¹) * (2 * M ^ 5) := by
      dsimp only [R_box]
      rw [Measure.volume_eq_prod,
        setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hdom_c.continuousOn.integrableOn_compact hR_comp)]
      simp_rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal hM5_nn, smul_eq_mul,
        show M ^ 5 - -M ^ 5 = 2 * M ^ 5 by ring, integral_const_mul, mul_comm (2 * M ^ 5)]
    rw [hprod]
    have hline := integral_line_inv_pow_le hd_pos n (by linarith only [hD50_pos] : -D50 ≤ D50) p.1
    calc (∫ x in Icc (-D50) D50, ((d + |x - p.1|) ^ (n + 2))⁻¹) * (2 * M ^ 5)
        ≤ (2 / d ^ (n + 1)) * (2 * M ^ 5) := mul_le_mul_of_nonneg_right hline (by positivity)
      _ = 4 * M ^ 5 / d ^ (n + 1) := by ring
  calc C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * ∫ p' in R_box, ((d + elen (p - p')) ^ (n + 2))⁻¹
      ≤ C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (4 * M ^ 5 / d ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hbox_le (mul_nonneg (pow_nonneg hCef_pos.le _) (sq_nonneg _))
    _ = 4 * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (M ^ 5 / d) := by
        rw [pow_succ]; ring

/-- Combining the `n ≥ 1` `E_out` bounds into the `(Rb / D50) / d ^ n` form. -/
private lemma far_strip_out_pos_combine {C_ef C_T d Rb D50 δ a b : ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hCef1 : 1 ≤ C_ef) (hCT1 : 1 ≤ C_T) (hd_pos : 0 < d) (hRb_ge1 : 1 ≤ Rb)
    (hd_le_Rb : d ≤ Rb) (hd_le_D50 : d ≤ D50) (hD50_pos : 0 < D50) (hδ_pos : 0 < δ)
    (h2δd : 2 * δ * d ≤ 1 / 2) (h2δdD : 2 * δ * d * D50 ≤ 1)
    (ha : a ≤ 8 * 4 ^ n * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / D50 ^ n)
    (hb : b ≤ 80 * (2 * δ) ^ n * C_T ^ (n + 1) * (n.factorial : ℝ)) :
    a + b ≤ (8 * 4 ^ n * C_ef ^ (n + 1) + 80 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) := by
  have hCef_pos : 0 < C_ef := by linarith only [hCef1]
  have hCT_pos : 0 < C_T := by linarith only [hCT1]
  have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn1).symm
  have hD50_pow : 1 / D50 ^ n ≤ (1 / d ^ n) * (Rb / D50) := by
    conv_lhs => rw [hn_eq, pow_succ]
    conv_rhs => rw [hn_eq, pow_succ]
    have h1 : (D50 ^ (n - 1))⁻¹ ≤ (d ^ (n - 1))⁻¹ :=
      inv_anti₀ (pow_pos hd_pos _) (pow_le_pow_left₀ hd_pos.le hd_le_D50 _)
    have h2 : 1 / D50 ≤ (1 / d) * (Rb / D50) := by
      have : 1 ≤ Rb / d := (one_le_div hd_pos).mpr hd_le_Rb
      calc 1 / D50 = 1 * (1 / D50) := (one_mul _).symm
        _ ≤ (Rb / d) * (1 / D50) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (1 / d) * (Rb / D50) := by ring
    calc 1 / (D50 ^ (n - 1) * D50) = (D50 ^ (n - 1))⁻¹ * (1 / D50) := by rw [one_div, mul_inv, one_div]
      _ ≤ (d ^ (n - 1))⁻¹ * ((1 / d) * (Rb / D50)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 / (d ^ (n - 1) * d) * (Rb / D50) := by rw [one_div, one_div, mul_inv]; ring
  have h2δ_pow : (2 * δ) ^ n ≤ (1 / d ^ n) * (Rb / D50) := by
    conv_lhs => rw [hn_eq, pow_succ]
    conv_rhs => rw [hn_eq, pow_succ]
    have h1 : (2 * δ) ^ (n - 1) ≤ (d ^ (n - 1))⁻¹ := by
      rw [← inv_pow]; refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [← one_div, le_div_iff₀ hd_pos]; linarith only [h2δd]
    have h2 : 2 * δ ≤ (1 / d) * (Rb / D50) := by
      have h2' : 2 * δ ≤ (1 / d) * (1 / D50) := by
        rw [one_div_mul_one_div, le_div_iff₀ (mul_pos hd_pos hD50_pos)]
        linarith only [h2δdD]
      exact h2'.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hRb_ge1 hD50_pos.le) (by positivity))
    calc (2 * δ) ^ (n - 1) * (2 * δ)
        ≤ (d ^ (n - 1))⁻¹ * ((1 / d) * (Rb / D50)) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 / (d ^ (n - 1) * d) * (Rb / D50) := by rw [one_div, one_div, mul_inv]; ring
  have hfac_sq : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
    nlinarith
  have ho1' : a ≤ 8 * 4 ^ n * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) := by
    calc a ≤ 8 * 4 ^ n * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * (1 / D50 ^ n) := by
          rw [mul_one_div]; exact ha
      _ ≤ 8 * 4 ^ n * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 * ((1 / d ^ n) * (Rb / D50)) :=
          mul_le_mul_of_nonneg_left hD50_pow (by positivity)
      _ = 8 * 4 ^ n * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) := by ring
  have ho2' : b ≤ 80 * C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) := by
    calc b ≤ 80 * ((1 / d ^ n) * (Rb / D50)) * C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 := by
          refine hb.trans ?_; gcongr
      _ = 80 * C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) := by ring
  linarith only [ho1', ho2',
    show (8 * 4 ^ n * C_ef ^ (n + 1) + 80 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) =
      8 * 4 ^ n * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) +
      80 * C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) by ring]

/-- Fixed-time pointwise bound for Part B of Lemma 4.2 `(e:farq)` on `sqr (2 * Rb)`. -/
private lemma far_strip_pointwise_bound (ϱ : GevreyBump) {C_ef C_T : ℝ}
    (hCef1 : 1 ≤ C_ef) (hCT1 : 1 ≤ C_T)
    (hCef : ∀ d > 0, ∀ (n : ℕ) (w : ℝ × ℝ),
      ‖iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) w‖ ≤
        C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen w) ^ (n + 2))
    (hCT : ∀ (n : ℕ) (z : ℝ × ℝ), ‖z‖ < 4 →
      ‖iteratedFDeriv ℝ n kernelTail z‖ ≤ C_T ^ (n + 1) * (n.factorial : ℝ))
    {lv : Level} {F : ℝ → Mat2} {t : ℝ} {q : ℝ × ℝ → ℝ}
    (hg : 0 < Frame.g F t) (hq_sm : ContDiff ℝ ∞ q) (hq_per : Periodic2 q)
    (hq_even : ∀ z, q (-z) = q z) (hq_range : ∀ z, 0 ≤ q z ∧ q z ≤ 1)
    {M D50 d Rb : ℝ} (hM_pos : 0 < M) (hd_ge1 : 1 ≤ d) (hd_le_Rb : d ≤ Rb) (hd_le_D50 : d ≤ D50)
    (hRb_ge1 : 1 ≤ Rb) (hD50_ge16 : 16 ≤ D50) (h4Rb : 4 * Rb ≤ D50 / 2)
    (hδ_pos : 0 < lv.delta F t) (h2δd : 2 * lv.delta F t * d ≤ 1 / 2)
    (h2δdD : 2 * lv.delta F t * d * D50 ≤ 1) (h2δD : 2 * lv.delta F t * D50 ≤ 1)
    (hstrip_tail : 8 * lv.delta F t ^ 2 * D50 * M ^ 5 ≤ 1 / D50)
    (hchart_ball : 6 * lv.delta F t * (2 * Rb + 1) < 1 / 4)
    (hhigh_exp : ((lv.delta F t * d)⁻¹) ^ 2 * exp (-M ^ (3 / 2 : ℝ)) ≤ exp (-M))
    (hconfine : ∫ z' in {z' ∈ cell | |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2| ≤ D50 ∧
      M ^ 5 ≤ |(lv.chartInv F t z').2|}, q z' ≤ exp (-M ^ (3 / 2 : ℝ))) :
    let Cf : ℝ := 256 * (C_ef + C_T + 1) ^ 2
    ContDiffOn ℝ ∞ (lv.farXY ϱ F t d q) (sqr (2 * Rb)) ∧
      ∀ n : ℕ, ∀ p ∈ sqr (2 * Rb),
        ‖iteratedFDerivWithin ℝ n (lv.farXY ϱ F t d q) (sqr (2 * Rb)) p‖ ≤
          Cf ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n *
            (M ^ 5 / d + Rb / D50 + exp (-M)) := by
  intro Cf
  set O := Frame.O F t
  set δ := lv.delta F t
  have hd_pos : 0 < d := by linarith only [hd_ge1]
  have hD50_pos : 0 < D50 := by linarith only [hD50_ge16]
  have hRb_pos : 0 < Rb := by linarith only [hRb_ge1]
  have hposF : 0 < F t 0 0 ^ 2 + F t 1 0 ^ 2 := by
    by_contra hle; push Not at hle
    have h0 : F t 0 0 ^ 2 + F t 1 0 ^ 2 = 0 := le_antisymm hle (by positivity)
    have : Frame.g F t = 0 := by unfold Frame.g; rw [h0, Real.sqrt_zero]
    linarith
  let U : Set (ℝ × ℝ) := osqr (2 * Rb + 1)
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hsqr_sub_U : sqr (2 * Rb) ⊆ U := fun p hp =>
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hsqr_ud : UniqueDiffOn ℝ (sqr (2 * Rb)) := by
    have hEq : sqr (2 * Rb) = Icc (-(2 * Rb)) (2 * Rb) ×ˢ Icc (-(2 * Rb)) (2 * Rb) := by
      ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
    rw [hEq]
    exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))
  have hU_maps_ball : ∀ q0 ∈ U, lv.chart F t q0 ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2) := by
    intro q0 hq0
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖lv.chart F t q0‖ ≤ elen (lv.chart F t q0) := norm_le_elen_aux _
    have h2 : elen (lv.chart F t q0) = δ * elen q0 := by
      unfold Level.chart; rw [elen_smul_eq, abs_of_pos hδ_pos, frame_O_elen hg]
    have h3 : elen q0 ≤ 2 * (2 * Rb + 1) := by
      have := elen_le_two_norm q0
      have hn : ‖q0‖ ≤ 2 * Rb + 1 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le hq0.1.le hq0.2.le
      linarith
    have h4 : δ * elen q0 ≤ 2 * δ * (2 * Rb + 1) := by nlinarith only [h3, hδ_pos]
    linarith only [h1, h2, h4, hchart_ball, hδ_pos, hRb_pos]
  have hball_diff : ∀ z ∈ Metric.ball (0 : ℝ × ℝ) (1 / 2), ∀ z' ∈ cell,
      z - z' ∈ Metric.ball (0 : ℝ × ℝ) 4 := by
    intro z hz z' hz'
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    calc ‖z - z'‖ ≤ ‖z‖ + ‖z'‖ := norm_sub_le z z'
      _ < 1 / 2 + π := add_lt_add_of_lt_of_le hz (norm_le_pi_of_mem_cell hz')
      _ < 4 := by linarith [pi_lt_d2]
  have hci_cont : Continuous (lv.chartInv F t) := by
    have heq : lv.chartInv F t = mulPCLM (δ⁻¹ • O.transpose) :=
      funext fun w => by ext <;> simp [Level.chartInv, mulPCLM, mulP, O, δ] <;> ring
    rw [heq]; exact (mulPCLM _).continuous
  have hkt_sm : ContDiffOn ℝ ∞ kernelTail (Metric.ball (0 : ℝ × ℝ) 4) := fun w hw => by
    have h4 : ‖w‖ < 2 * π := by
      rw [Metric.mem_ball, dist_zero_right] at hw; linarith [pi_gt_three]
    exact (KernelAux.kernelTail_contDiffAt h4).contDiffWithinAt
  -- Three disjoint measurable subsets partitioning `cell`
  let E_strip : Set (ℝ × ℝ) :=
    {z' ∈ cell | |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2| ≤ D50 ∧
      |(lv.chartInv F t z').2| < M ^ 5}
  let E_high : Set (ℝ × ℝ) :=
    {z' ∈ cell | |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2| ≤ D50 ∧
      M ^ 5 ≤ |(lv.chartInv F t z').2|}
  let E_out : Set (ℝ × ℝ) :=
    {z' ∈ cell | D50 < |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2|}
  have hmeas_sum : Measurable (fun z' : ℝ × ℝ => |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2|) :=
    ((continuous_fst.comp hci_cont).abs.add (continuous_snd.comp hci_cont).abs).measurable
  have hmeas_Y : Measurable (fun z' : ℝ × ℝ => |(lv.chartInv F t z').2|) :=
    (continuous_snd.comp hci_cont).abs.measurable
  have hEs_m : MeasurableSet E_strip :=
    Repr.measurableSet_cell.inter ((measurableSet_le hmeas_sum measurable_const).inter
      (measurableSet_lt hmeas_Y measurable_const))
  have hEh_m : MeasurableSet E_high :=
    Repr.measurableSet_cell.inter ((measurableSet_le hmeas_sum measurable_const).inter
      (measurableSet_le measurable_const hmeas_Y))
  have hEo_m : MeasurableSet E_out :=
    Repr.measurableSet_cell.inter (measurableSet_lt measurable_const hmeas_sum)
  have hEs_sub : E_strip ⊆ cell := fun _ h => h.1
  have hEh_sub : E_high ⊆ cell := fun _ h => h.1
  have hEo_sub : E_out ⊆ cell := fun _ h => h.1
  have hdisj_sh : Disjoint E_strip E_high := Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2.2 h1.2.2
  have hdisj_so : Disjoint (E_strip ∪ E_high) E_out := Set.disjoint_left.mpr fun _ h1 h2 => by
    rcases h1 with ha | hb
    · exact not_lt_of_ge ha.2.1 h2.2
    · exact not_lt_of_ge hb.2.1 h2.2
  have hunion_cell : (E_strip ∪ E_high) ∪ E_out = cell := by
    ext z'
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hz'
      by_cases hsum : |(lv.chartInv F t z').1| + |(lv.chartInv F t z').2| ≤ D50
      · by_cases hY : |(lv.chartInv F t z').2| < M ^ 5
        · exact Or.inl (Or.inl ⟨hz', hsum, hY⟩)
        · push Not at hY; exact Or.inl (Or.inr ⟨hz', hsum, hY⟩)
      · push Not at hsum; exact Or.inr ⟨hz', hsum⟩
  have hq_meas : Measurable q := hq_sm.continuous.measurable
  have hq_abs : ∀ z' ∈ cell, |q z'| ≤ 1 := fun z' _ =>
    abs_le.mpr ⟨by linarith [(hq_range z').1], (hq_range z').2⟩
  let F_ef : Set (ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ := fun E p =>
    (δ ^ 2)⁻¹ • ∫ z' in E, q z' • FarKernelAux.euclidFar ϱ d (p - lv.chartInv F t z')
  let H_kt : Set (ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ := fun E z =>
    ∫ z' in E, q z' • kernelTail (z - z')
  let F_kt : Set (ℝ × ℝ) → ℝ × ℝ → ℝ × ℝ := fun E p =>
    mulP O.transpose (H_kt E (lv.chart F t p))
  have hF_ef_sm : ∀ (E : Set (ℝ × ℝ)), MeasurableSet E → E ⊆ cell →
      ContDiffOn ℝ ∞ (F_ef E) U ∧ ∀ n p, p ∈ U →
        iteratedFDeriv ℝ n (F_ef E) p =
          (δ ^ 2)⁻¹ • ∫ z' in E, q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z') := by
    intro E hEm hEc
    obtain ⟨hsm, hder⟩ := conv_subset_contDiffOn_and_iteratedFDeriv hU_open isOpen_univ hEm
      Repr.isCompact_cell hEc hci_cont (FarKernelAux.euclidFar_contDiff ϱ hd_pos).contDiffOn
      (fun _ _ _ _ => mem_univ _) hq_meas (fun z' hz' => hq_abs z' (hEc hz'))
    refine ⟨hsm.const_smul (δ ^ 2)⁻¹, fun n p hp => ?_⟩
    have hcdAt : ContDiffAt ℝ n (fun w => ∫ z' in E, q z' • FarKernelAux.euclidFar ϱ d (w - lv.chartInv F t z')) p :=
      (hsm.contDiffAt (hU_open.mem_nhds hp)).of_le (by simp)
    rw [show F_ef E = (δ ^ 2)⁻¹ • (fun w => ∫ z' in E, q z' • FarKernelAux.euclidFar ϱ d (w - lv.chartInv F t z')) from rfl,
      iteratedFDeriv_const_smul_apply hcdAt, hder n p hp]
  have hF_kt_sm : ∀ (E : Set (ℝ × ℝ)), MeasurableSet E → E ⊆ cell →
      ContDiffOn ℝ ∞ (F_kt E) U ∧ ∀ n p, p ∈ U →
        ‖iteratedFDeriv ℝ n (F_kt E) p‖ ≤
          2 * (2 * δ) ^ n * ‖∫ z' in E, q z' • iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖ := by
    intro E hEm hEc
    obtain ⟨hsm, hder⟩ := conv_subset_contDiffOn_and_iteratedFDeriv Metric.isOpen_ball Metric.isOpen_ball hEm
      Repr.isCompact_cell hEc continuous_id hkt_sm
      (fun z hz z' hz' => hball_diff z hz z' hz') hq_meas (fun z' hz' => hq_abs z' (hEc hz'))
    obtain ⟨hsm', hbd'⟩ := norm_iteratedFDeriv_mulP_comp hg hδ_pos hU_open hsm hU_maps_ball
    refine ⟨hsm', fun n p hp => ?_⟩
    have h1 := hbd' n p hp
    rwa [hder n (lv.chart F t p) (hU_maps_ball p hp)] at h1
  -- Smoothness of all 6 pieces on `U`
  obtain ⟨hEs_ef_sm, hEs_ef_der⟩ := hF_ef_sm E_strip hEs_m hEs_sub
  obtain ⟨hEh_ef_sm, hEh_ef_der⟩ := hF_ef_sm E_high hEh_m hEh_sub
  obtain ⟨hEo_ef_sm, hEo_ef_der⟩ := hF_ef_sm E_out hEo_m hEo_sub
  obtain ⟨hEs_kt_sm, hEs_kt_bd⟩ := hF_kt_sm E_strip hEs_m hEs_sub
  obtain ⟨hEh_kt_sm, hEh_kt_bd⟩ := hF_kt_sm E_high hEh_m hEh_sub
  obtain ⟨hEo_kt_sm, hEo_kt_bd⟩ := hF_kt_sm E_out hEo_m hEo_sub
  let F_tot : ℝ × ℝ → ℝ × ℝ := fun p =>
    (F_ef E_strip p + F_kt E_strip p) + (F_ef E_high p + F_kt E_high p) +
      (F_ef E_out p + F_kt E_out p)
  have hF_tot_sm : ContDiffOn ℝ ∞ F_tot U :=
    ((hEs_ef_sm.add hEs_kt_sm).add (hEh_ef_sm.add hEh_kt_sm)).add (hEo_ef_sm.add hEo_kt_sm)
  have hfar_eq_U : ∀ p ∈ U, lv.farXY ϱ F t d q p = F_tot p := by
    intro p hp
    rw [farXY_eq_conv ϱ hg hδ_pos hd_pos h2δd hq_sm hq_per p]
    have hcongr_cell : ∫ z' in cell, q z' • farKernelRotPer ϱ O δ d (lv.chart F t p - z') =
        ∫ z' in cell, ((δ ^ 2)⁻¹ • (q z' • FarKernelAux.euclidFar ϱ d (p - lv.chartInv F t z')) +
          mulP O.transpose (q z' • kernelTail (lv.chart F t p - z'))) := by
      refine setIntegral_congr_fun Repr.measurableSet_cell fun z' hz' => ?_
      have h4 : ‖lv.chart F t p - z'‖ < 4 := by
        have := hball_diff (lv.chart F t p) (hU_maps_ball p hp) z' hz'
        rwa [Metric.mem_ball, dist_zero_right] at this
      rw [farKernelRotPer_eq_of_norm_lt_four ϱ hg hδ_pos hd_pos h2δd h4]
      have hsub_ci : δ⁻¹ • mulP O.transpose (lv.chart F t p - z') = p - lv.chartInv F t z' := by
        have hinv : δ⁻¹ • mulP O.transpose (lv.chart F t p) = p :=
          chartInv_chart lv hposF hδ_pos.ne' p
        rw [mulP_sub, smul_sub, hinv]; rfl
      rw [hsub_ci, smul_add, smul_comm (q z') (δ ^ 2)⁻¹, mulP_smul]
    have hint_ef : IntegrableOn (fun z' => q z' • FarKernelAux.euclidFar ϱ d (p - lv.chartInv F t z')) cell :=
      (hq_sm.continuous.smul ((FarKernelAux.euclidFar_contDiff ϱ hd_pos).continuous.comp
        (continuous_const.sub hci_cont))).continuousOn.integrableOn_compact Repr.isCompact_cell
    have hint_kt : IntegrableOn (fun z' => q z' • kernelTail (lv.chart F t p - z')) cell := by
      have hc : ContinuousOn (fun z' => q z' • kernelTail (lv.chart F t p - z')) cell :=
        hq_sm.continuous.continuousOn.smul
          (hkt_sm.continuousOn.comp (continuous_const.sub continuous_id).continuousOn
            fun z' hz' => hball_diff (lv.chart F t p) (hU_maps_ball p hp) z' hz')
      exact hc.integrableOn_compact Repr.isCompact_cell
    have hint_ef_s : IntegrableOn
        (fun z' => (δ ^ 2)⁻¹ • (q z' • FarKernelAux.euclidFar ϱ d (p - lv.chartInv F t z'))) cell :=
      hint_ef.smul (δ ^ 2)⁻¹
    have hint_kt_O : IntegrableOn (fun z' => mulP O.transpose (q z' • kernelTail (lv.chart F t p - z'))) cell :=
      ((mulPCLM O.transpose).integrable_comp hint_kt).congr (ae_of_all _ fun _ => mulPCLM_apply _ _)
    rw [hcongr_cell, integral_add hint_ef_s hint_kt_O, integral_smul]
    have hkt_pull : ∫ z' in cell, mulP O.transpose (q z' • kernelTail (lv.chart F t p - z')) =
        mulP O.transpose (∫ z' in cell, q z' • kernelTail (lv.chart F t p - z')) := by
      rw [← mulPCLM_apply O.transpose, ← (mulPCLM O.transpose).integral_comp_comm hint_kt]
      exact setIntegral_congr_fun Repr.measurableSet_cell fun _ _ => (mulPCLM_apply _ _).symm
    rw [hkt_pull]
    have hpart_ef : ∫ z' in cell, q z' • FarKernelAux.euclidFar ϱ d (p - lv.chartInv F t z') =
        (∫ z' in E_strip, q z' • FarKernelAux.euclidFar ϱ d (p - lv.chartInv F t z')) +
        (∫ z' in E_high, q z' • FarKernelAux.euclidFar ϱ d (p - lv.chartInv F t z')) +
        (∫ z' in E_out, q z' • FarKernelAux.euclidFar ϱ d (p - lv.chartInv F t z')) := by
      rw [← hunion_cell,
        setIntegral_union hdisj_so hEo_m (hint_ef.mono_set (union_subset hEs_sub hEh_sub)) (hint_ef.mono_set hEo_sub),
        setIntegral_union hdisj_sh hEh_m (hint_ef.mono_set hEs_sub) (hint_ef.mono_set hEh_sub)]
    have hpart_kt : ∫ z' in cell, q z' • kernelTail (lv.chart F t p - z') =
        H_kt E_strip (lv.chart F t p) + H_kt E_high (lv.chart F t p) + H_kt E_out (lv.chart F t p) := by
      rw [← hunion_cell,
        setIntegral_union hdisj_so hEo_m (hint_kt.mono_set (union_subset hEs_sub hEh_sub)) (hint_kt.mono_set hEo_sub),
        setIntegral_union hdisj_sh hEh_m (hint_kt.mono_set hEs_sub) (hint_kt.mono_set hEh_sub)]
    rw [hpart_ef, hpart_kt, smul_add, smul_add, mulP_add, mulP_add]
    dsimp only [F_tot, F_ef, F_kt]
    abel
  -- Reusable norm bound for `F_kt E` on any measurable `E ⊆ cell`
  have hkt_vol_bd : ∀ (E : Set (ℝ × ℝ)), MeasurableSet E → E ⊆ cell → ∀ n p, p ∈ U →
      ‖iteratedFDeriv ℝ n (F_kt E) p‖ ≤
        2 * (2 * δ) ^ n * (C_T ^ (n + 1) * (n.factorial : ℝ)) * (volume E).toReal := by
    intro E hEm hEc n p hp
    have hbd1 := (hF_kt_sm E hEm hEc).2 n p hp
    have hE_fin : volume E < ⊤ := (measure_mono hEc).trans_lt Repr.isCompact_cell.measure_lt_top
    have hint_const : IntegrableOn (fun _ : ℝ × ℝ => C_T ^ (n + 1) * (n.factorial : ℝ)) E :=
      integrableOn_const (hs := hE_fin.ne)
    have hnorm_le : ‖∫ z' in E, q z' • iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖ ≤
        ∫ _z' in E, C_T ^ (n + 1) * (n.factorial : ℝ) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hkt_c : ContinuousOn (fun z' => iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')) E := by
        have hkm : ContinuousOn (iteratedFDeriv ℝ n kernelTail) (Metric.ball (0 : ℝ × ℝ) 4) :=
          (hkt_sm.continuousOn_iteratedFDerivWithin (mod_cast le_top) Metric.isOpen_ball.uniqueDiffOn).congr
            fun w hw => (iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hw).symm
        exact hkm.comp (continuous_const.sub continuous_id).continuousOn fun z' hz' =>
          hball_diff (lv.chart F t p) (hU_maps_ball p hp) z' (hEc hz')
      have hint_n : IntegrableOn (fun z' => ‖q z' • iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖) E :=
        Integrable.mono' hint_const
          (hq_meas.aestronglyMeasurable.smul (hkt_c.aestronglyMeasurable hEm)).norm
          ((ae_restrict_mem hEm).mono fun z' hz' => by
            rw [norm_norm, norm_smul, Real.norm_eq_abs]
            have h4 : ‖lv.chart F t p - z'‖ < 4 := by
              have := hball_diff (lv.chart F t p) (hU_maps_ball p hp) z' (hEc hz')
              rwa [Metric.mem_ball, dist_zero_right] at this
            calc |q z'| * ‖iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖
                ≤ 1 * (C_T ^ (n + 1) * (n.factorial : ℝ)) :=
                  mul_le_mul (hq_abs z' (hEc hz')) (hCT n _ h4) (norm_nonneg _) zero_le_one
              _ = C_T ^ (n + 1) * (n.factorial : ℝ) := one_mul _)
      refine setIntegral_mono_on hint_n hint_const hEm fun z' hz' => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h4 : ‖lv.chart F t p - z'‖ < 4 := by
        have := hball_diff (lv.chart F t p) (hU_maps_ball p hp) z' (hEc hz')
        rwa [Metric.mem_ball, dist_zero_right] at this
      calc |q z'| * ‖iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖
          ≤ 1 * (C_T ^ (n + 1) * (n.factorial : ℝ)) :=
            mul_le_mul (hq_abs z' (hEc hz')) (hCT n _ h4) (norm_nonneg _) zero_le_one
        _ = C_T ^ (n + 1) * (n.factorial : ℝ) := one_mul _
    rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm (volume E).toReal] at hnorm_le
    calc ‖iteratedFDeriv ℝ n (F_kt E) p‖
        ≤ 2 * (2 * δ) ^ n * ‖∫ z' in E, q z' • iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖ := hbd1
      _ ≤ 2 * (2 * δ) ^ n * (C_T ^ (n + 1) * (n.factorial : ℝ) * (volume E).toReal) :=
          mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      _ = 2 * (2 * δ) ^ n * (C_T ^ (n + 1) * (n.factorial : ℝ)) * (volume E).toReal := by ring
  -- Bound 1: `E_strip` (for all `n : ℕ`, `p ∈ U`)
  have hbd_strip : ∀ n p, p ∈ U →
      ‖iteratedFDeriv ℝ n (F_ef E_strip) p‖ ≤
        4 * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (M ^ 5 / d) ∧
      ‖iteratedFDeriv ℝ n (F_kt E_strip) p‖ ≤
        C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) := by
    intro n p hp
    let R_box : Set (ℝ × ℝ) := Icc (-D50) D50 ×ˢ Icc (-M ^ 5) (M ^ 5)
    have hR_m : MeasurableSet R_box := measurableSet_Icc.prod measurableSet_Icc
    have hEs_sub_img : E_strip ⊆ lv.chart F t '' R_box := by
      intro z' hz'
      refine ⟨lv.chartInv F t z', ⟨abs_le.mp ?_, abs_le.mp hz'.2.2.le⟩,
        chart_chartInv lv hposF hδ_pos.ne' z'⟩
      linarith [hz'.2.1, abs_nonneg (lv.chartInv F t z').2]
    have h2δd_pow : (2 * δ) ^ n ≤ (d ^ n)⁻¹ := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      rw [← one_div, le_div_iff₀ hd_pos]; linarith only [h2δd]
    have hfac_sq : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
      nlinarith
    constructor
    · rw [hEs_ef_der n p hp, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg δ))]
      exact far_strip_est_strip_ef ϱ hCef1 hCef hposF hδ_pos hci_cont hq_meas hq_abs
        hM_pos hd_pos hD50_pos n p
    · refine (hkt_vol_bd E_strip hEs_m hEs_sub n p hp).trans ?_
      have hM5_nn : (0 : ℝ) ≤ M ^ 5 - -M ^ 5 := by have := pow_nonneg hM_pos.le 5; linarith
      have hvol_Es : (volume E_strip).toReal ≤ 4 * δ ^ 2 * D50 * M ^ 5 := by
        have hle1 : (volume E_strip).toReal ≤ (volume (lv.chart F t '' R_box)).toReal :=
          ENNReal.toReal_mono (by
            have hcomp : IsCompact (lv.chart F t '' R_box) := by
              have hch_c : Continuous (lv.chart F t) := by
                have heq : lv.chart F t = mulPCLM (δ • O) :=
                  funext fun w => by ext <;> simp [Level.chart, mulPCLM, mulP, O, δ] <;> ring
                rw [heq]; exact (mulPCLM _).continuous
              exact (isCompact_Icc.prod isCompact_Icc).image hch_c
            exact hcomp.measure_lt_top.ne) (measure_mono hEs_sub_img)
        have hvol_img : (volume (lv.chart F t '' R_box)).toReal = 4 * δ ^ 2 * D50 * M ^ 5 := by
          have h1 : (volume (lv.chart F t '' R_box)).toReal = ∫ _z in lv.chart F t '' R_box, (1 : ℝ) := by
            rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
          rw [h1, integral_image_chart lv hposF hδ_pos hR_m, smul_eq_mul, setIntegral_const,
            Measure.real_def, smul_eq_mul, mul_one]
          have hvolR : (volume R_box).toReal = 4 * D50 * M ^ 5 := by
            dsimp only [R_box]
            rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
              Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [hD50_pos]),
              ENNReal.toReal_ofReal hM5_nn]
            ring
          rw [hvolR]; ring
        linarith only [hle1, hvol_img]
      have h1D_RbD : 1 / D50 ≤ Rb / D50 := div_le_div_of_nonneg_right hRb_ge1 hD50_pos.le
      calc 2 * (2 * δ) ^ n * (C_T ^ (n + 1) * (n.factorial : ℝ)) * (volume E_strip).toReal
          ≤ 2 * (d ^ n)⁻¹ * (C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2) * (4 * δ ^ 2 * D50 * M ^ 5) := by
            gcongr
        _ = C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (8 * δ ^ 2 * D50 * M ^ 5) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (Rb / D50) :=
            mul_le_mul_of_nonneg_left (hstrip_tail.trans h1D_RbD) (by positivity)
  -- Bound 2: `E_high` (for all `n : ℕ`, `p ∈ U`), using `hconfine`!
  have hbd_high : ∀ n p, p ∈ U →
      ‖iteratedFDeriv ℝ n (F_ef E_high) p‖ + ‖iteratedFDeriv ℝ n (F_kt E_high) p‖ ≤
        (C_ef ^ (n + 1) + 2 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) := by
    intro n p hp
    have hfac_sq : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
      nlinarith
    have h2δd_pow : (2 * δ) ^ n ≤ (d ^ n)⁻¹ := by
      rw [← inv_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ n
      rw [← one_div, le_div_iff₀ hd_pos]; linarith only [h2δd]
    have hq_int_Eh : IntegrableOn q E_high :=
      (hq_sm.continuous.continuousOn.integrableOn_compact Repr.isCompact_cell).mono_set hEh_sub
    have h1 : ‖iteratedFDeriv ℝ n (F_ef E_high) p‖ ≤
        C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) := by
      rw [hEh_ef_der n p hp, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hbound : ‖∫ z' in E_high, q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖ ≤
          C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ (n + 2) * ∫ z' in E_high, q z' := by
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        have hcont_ef : ContinuousOn (fun z' => iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')) cell :=
          ((FarKernelAux.euclidFar_contDiff ϱ hd_pos).continuous_iteratedFDeriv (mod_cast le_top)).comp
            (continuous_const.sub hci_cont) |>.continuousOn
        have hint_n : IntegrableOn (fun z' => ‖q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖) E_high :=
          Integrable.mono' (hq_int_Eh.const_mul (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ (n + 2)))
            (hq_meas.aestronglyMeasurable.smul ((hcont_ef.mono hEh_sub).aestronglyMeasurable hEh_m)).norm
            ((ae_restrict_mem hEh_m).mono fun z' _ => by
              rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq_range z').1]
              have hle_d : d ^ (n + 2) ≤ (d + elen (p - lv.chartInv F t z')) ^ (n + 2) :=
                pow_le_pow_left₀ hd_pos.le (by linarith [elen_nonneg (p - lv.chartInv F t z')]) _
              have hdiv : C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t z')) ^ (n + 2) ≤
                  C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ (n + 2) :=
                div_le_div_of_nonneg_left (by positivity) (pow_pos hd_pos _) hle_d
              calc q z' * ‖iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖
                  ≤ q z' * (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ (n + 2)) :=
                    mul_le_mul_of_nonneg_left ((hCef d hd_pos n _).trans hdiv) (hq_range z').1
                _ = _ := mul_comm _ _)
        refine setIntegral_mono_on hint_n (hq_int_Eh.const_mul _) hEh_m fun z' _ => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq_range z').1]
        have hle_d : d ^ (n + 2) ≤ (d + elen (p - lv.chartInv F t z')) ^ (n + 2) :=
          pow_le_pow_left₀ hd_pos.le (by linarith [elen_nonneg (p - lv.chartInv F t z')]) _
        have hdiv : C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / (d + elen (p - lv.chartInv F t z')) ^ (n + 2) ≤
            C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ (n + 2) :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hd_pos _) hle_d
        calc q z' * ‖iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖
            ≤ q z' * (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ (n + 2)) :=
              mul_le_mul_of_nonneg_left ((hCef d hd_pos n _).trans hdiv) (hq_range z').1
          _ = _ := mul_comm _ _
      calc (δ ^ 2)⁻¹ * ‖∫ z' in E_high, q z' • iteratedFDeriv ℝ n (FarKernelAux.euclidFar ϱ d) (p - lv.chartInv F t z')‖
          ≤ (δ ^ 2)⁻¹ * (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ (n + 2) * ∫ z' in E_high, q z') :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ ≤ (δ ^ 2)⁻¹ * (C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ (n + 2) * exp (-M ^ (3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hconfine (by positivity)) (by positivity)
        _ = C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * (((δ * d)⁻¹) ^ 2 * exp (-M ^ (3 / 2 : ℝ))) := by
            rw [mul_inv, mul_pow, pow_add d n 2, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]; ring
        _ ≤ C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) :=
            mul_le_mul_of_nonneg_left hhigh_exp (by positivity)
    have h2 : ‖iteratedFDeriv ℝ n (F_kt E_high) p‖ ≤
        2 * C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) := by
      have hbd1 := hEh_kt_bd n p hp
      have hnorm_le : ‖∫ z' in E_high, q z' • iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖ ≤
          C_T ^ (n + 1) * (n.factorial : ℝ) * ∫ z' in E_high, q z' := by
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        have hkm : ContinuousOn (iteratedFDeriv ℝ n kernelTail) (Metric.ball (0 : ℝ × ℝ) 4) :=
          (hkt_sm.continuousOn_iteratedFDerivWithin (mod_cast le_top) Metric.isOpen_ball.uniqueDiffOn).congr
            fun w hw => (iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hw).symm
        have hkt_c : ContinuousOn (fun z' => iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')) E_high :=
          hkm.comp (continuous_const.sub continuous_id).continuousOn fun z' hz' =>
            hball_diff (lv.chart F t p) (hU_maps_ball p hp) z' (hEh_sub hz')
        have hint_n : IntegrableOn (fun z' => ‖q z' • iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖) E_high :=
          Integrable.mono' (hq_int_Eh.const_mul (C_T ^ (n + 1) * (n.factorial : ℝ)))
            (hq_meas.aestronglyMeasurable.smul (hkt_c.aestronglyMeasurable hEh_m)).norm
            ((ae_restrict_mem hEh_m).mono fun z' hz' => by
              rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq_range z').1]
              have h4 : ‖lv.chart F t p - z'‖ < 4 := by
                have := hball_diff (lv.chart F t p) (hU_maps_ball p hp) z' (hEh_sub hz')
                rwa [Metric.mem_ball, dist_zero_right] at this
              calc q z' * ‖iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖
                  ≤ q z' * (C_T ^ (n + 1) * (n.factorial : ℝ)) :=
                    mul_le_mul_of_nonneg_left (hCT n _ h4) (hq_range z').1
                _ = _ := mul_comm _ _)
        refine setIntegral_mono_on hint_n (hq_int_Eh.const_mul _) hEh_m fun z' hz' => ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq_range z').1]
        have h4 : ‖lv.chart F t p - z'‖ < 4 := by
          have := hball_diff (lv.chart F t p) (hU_maps_ball p hp) z' (hEh_sub hz')
          rwa [Metric.mem_ball, dist_zero_right] at this
        calc q z' * ‖iteratedFDeriv ℝ n kernelTail (lv.chart F t p - z')‖
            ≤ q z' * (C_T ^ (n + 1) * (n.factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (hCT n _ h4) (hq_range z').1
          _ = _ := mul_comm _ _
      have hexp_le : exp (-M ^ (3 / 2 : ℝ)) ≤ exp (-M) := by
        have h1' : (1 : ℝ) ≤ ((δ * d)⁻¹) ^ 2 := by
          have h1'' : 1 ≤ (δ * d)⁻¹ := by
            rw [one_le_inv₀ (mul_pos hδ_pos hd_pos)]; linarith only [h2δd]
          nlinarith only [h1'']
        calc exp (-M ^ (3 / 2 : ℝ)) = 1 * exp (-M ^ (3 / 2 : ℝ)) := (one_mul _).symm
          _ ≤ ((δ * d)⁻¹) ^ 2 * exp (-M ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h1' (exp_pos _).le
          _ ≤ exp (-M) := hhigh_exp
      have hqEh_nn : 0 ≤ ∫ z' in E_high, q z' :=
        setIntegral_nonneg hEh_m fun z' _ => (hq_range z').1
      calc ‖iteratedFDeriv ℝ n (F_kt E_high) p‖
          ≤ 2 * (2 * δ) ^ n * (C_T ^ (n + 1) * (n.factorial : ℝ) * ∫ z' in E_high, q z') :=
            hbd1.trans (mul_le_mul_of_nonneg_left hnorm_le (by positivity))
        _ ≤ 2 * (d ^ n)⁻¹ * (C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 * exp (-M ^ (3 / 2 : ℝ))) := by
            gcongr
        _ ≤ 2 * (d ^ n)⁻¹ * (C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 * exp (-M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
        _ = 2 * C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) := by
            rw [div_eq_mul_inv]; ring
    linarith only [h1, h2,
      show (C_ef ^ (n + 1) + 2 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) =
        C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) +
        2 * C_T ^ (n + 1) * (n.factorial : ℝ) ^ 2 / d ^ n * exp (-M) by ring]
  -- Bound 3: `E_out` for `n ≥ 1` (exact bound with `1 / D50^n` and `80 * (2 δ)^n`)
  have hbd_out_pos : ∀ n, 1 ≤ n → ∀ p ∈ sqr (2 * Rb),
      ‖iteratedFDeriv ℝ n (F_ef E_out) p‖ ≤ 8 * 4 ^ n * C_ef ^ (n + 1) * (n.factorial : ℝ) ^ 2 / D50 ^ n ∧
      ‖iteratedFDeriv ℝ n (F_kt E_out) p‖ ≤ 80 * (2 * δ) ^ n * C_T ^ (n + 1) * (n.factorial : ℝ) := by
    intro n hn p hp
    have hpU : p ∈ U := hsqr_sub_U hp
    constructor
    · rw [hEo_ef_der n p hpU, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg δ))]
      exact far_strip_est_out_ef ϱ hCef1 hCef hg hposF hδ_pos hci_cont hq_meas hq_abs
        hd_pos hD50_pos h4Rb hn hp
    · refine (hkt_vol_bd E_out hEo_m hEo_sub n p hpU).trans ?_
      have hvol_Eo : (volume E_out).toReal ≤ 40 := by
        have h1 : (volume E_out).toReal ≤ (volume cell).toReal :=
          ENNReal.toReal_mono Repr.isCompact_cell.measure_lt_top.ne (measure_mono hEo_sub)
        have hcell_vol : (volume cell).toReal = (2 * π) ^ 2 := by
          rw [cell, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith [pi_pos])]
          ring
        have hpi2 : (2 * π) ^ 2 ≤ 40 := by nlinarith [pi_lt_d2, pi_pos]
        linarith only [h1, hcell_vol, hpi2]
      calc 2 * (2 * δ) ^ n * (C_T ^ (n + 1) * (n.factorial : ℝ)) * (volume E_out).toReal
          ≤ 2 * (2 * δ) ^ n * (C_T ^ (n + 1) * (n.factorial : ℝ)) * 40 :=
            mul_le_mul_of_nonneg_left hvol_Eo (by positivity)
        _ = 80 * (2 * δ) ^ n * C_T ^ (n + 1) * (n.factorial : ℝ) := by ring
  -- Bound 4: `E_out` for `n = 0` via `F_out 0 = 0` (`hq_even` + oddness) and MVT on `sqr (2 * Rb)`!
  have hbd_out_zero : ∀ p ∈ sqr (2 * Rb),
      ‖F_ef E_out p + F_kt E_out p‖ ≤ (64 * C_ef ^ 2 + 160 * C_T ^ 2) * (Rb / D50) := by
    intro p hp
    let F_out : ℝ × ℝ → ℝ × ℝ := fun q0 => F_ef E_out q0 + F_kt E_out q0
    have hFout_sm : ContDiffOn ℝ ∞ F_out U := hEo_ef_sm.add hEo_kt_sm
    have hFout_zero : F_out 0 = 0 := by
      have hEo_neg : Neg.neg ⁻¹' E_out = E_out := by
        ext z'
        simp only [mem_preimage, E_out, mem_ofPred_eq]
        have hcell_n : -z' ∈ cell ↔ z' ∈ cell := by
          simp only [cell, mem_prod, mem_Icc, Prod.fst_neg, Prod.snd_neg]
          constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        have hci_n : lv.chartInv F t (-z') = -lv.chartInv F t z' := by
          unfold Level.chartInv; rw [mulP_neg, smul_neg]
        rw [hcell_n, hci_n, Prod.fst_neg, Prod.snd_neg, abs_neg, abs_neg]
      have hmp_neg := Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))
      have hodd_int : ∀ (G : ℝ × ℝ → ℝ × ℝ), (∀ z', G (-z') = -G z') → ∫ z' in E_out, G z' = 0 := by
        intro G hGodd
        have h1 : ∫ z' in E_out, G z' = ∫ z' in E_out, G (-z') := by
          have := hmp_neg.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding G E_out
          rw [hEo_neg] at this; exact this.symm
        have h2 : ∫ z' in E_out, G (-z') = -∫ z' in E_out, G z' := by
          simp_rw [hGodd]; exact integral_neg G
        have h3 : (2 : ℝ) • ∫ z' in E_out, G z' = 0 := by
          rw [two_smul]; calc (∫ z' in E_out, G z') + ∫ z' in E_out, G z'
              = (∫ z' in E_out, G z') + -(∫ z' in E_out, G z') := by rw [← h2, ← h1]
            _ = 0 := add_neg_cancel _
        exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
      have h1 : F_ef E_out 0 = 0 := by
        dsimp only [F_ef]
        rw [hodd_int (fun z' => q z' • FarKernelAux.euclidFar ϱ d (0 - lv.chartInv F t z')) (fun z' => ?_),
          smul_zero]
        have hci_n : lv.chartInv F t (-z') = -lv.chartInv F t z' := by
          unfold Level.chartInv; rw [mulP_neg, smul_neg]
        rw [hq_even z', hci_n, zero_sub, zero_sub, neg_neg, euclidFar_odd ϱ hd_pos, smul_neg, neg_neg]
      have h2 : F_kt E_out 0 = 0 := by
        dsimp only [F_kt, H_kt]
        have hch0 : lv.chart F t 0 = 0 := by unfold Level.chart; simp [mulP]
        rw [hch0, hodd_int (fun z' => q z' • kernelTail (0 - z')) (fun z' => ?_), mulP_zero]
        rw [hq_even z', zero_sub, zero_sub, neg_neg, kernelTail_odd, smul_neg, neg_neg]
      dsimp only [F_out]; rw [h1, h2, add_zero]
    have hconv_sqr : Convex ℝ (sqr (2 * Rb)) := by
      have hEq : sqr (2 * Rb) = Icc (-(2 * Rb)) (2 * Rb) ×ˢ Icc (-(2 * Rb)) (2 * Rb) := by
        ext ⟨x, y⟩; simp only [sqr, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
      rw [hEq]; exact (convex_Icc _ _).prod (convex_Icc _ _)
    have h0_mem : (0 : ℝ × ℝ) ∈ sqr (2 * Rb) := ⟨by simp [hRb_pos.le], by simp [hRb_pos.le]⟩
    have hfderiv_bd : ∀ q0 ∈ sqr (2 * Rb), ‖fderiv ℝ F_out q0‖ ≤ (32 * C_ef ^ 2 + 80 * C_T ^ 2) / D50 := by
      intro q0 hq0
      have hq0U : q0 ∈ U := hsqr_sub_U hq0
      rw [← norm_iteratedFDeriv_one]
      have hadd : iteratedFDeriv ℝ 1 F_out q0 =
          iteratedFDeriv ℝ 1 (F_ef E_out) q0 + iteratedFDeriv ℝ 1 (F_kt E_out) q0 :=
        iteratedFDeriv_add_apply ((hEo_ef_sm.contDiffAt (hU_open.mem_nhds hq0U)).of_le (mod_cast le_top))
          ((hEo_kt_sm.contDiffAt (hU_open.mem_nhds hq0U)).of_le (mod_cast le_top))
      rw [hadd]
      obtain ⟨h1, h2⟩ := hbd_out_pos 1 le_rfl q0 hq0
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_pow, mul_one] at h1 h2
      have h2' : 80 * (2 * δ) * C_T ^ 2 ≤ 80 * C_T ^ 2 / D50 := by
        rw [le_div_iff₀ hD50_pos]
        have : 2 * δ * D50 ≤ 1 := h2δD
        nlinarith only [this, sq_nonneg C_T]
      have h1' : ‖iteratedFDeriv ℝ 1 (F_ef E_out) q0‖ ≤ 32 * C_ef ^ 2 / D50 := by
        linarith only [h1, show 8 * (4 : ℝ) * C_ef ^ 2 / D50 = 32 * C_ef ^ 2 / D50 by ring]
      calc ‖iteratedFDeriv ℝ 1 (F_ef E_out) q0 + iteratedFDeriv ℝ 1 (F_kt E_out) q0‖
          ≤ ‖iteratedFDeriv ℝ 1 (F_ef E_out) q0‖ + ‖iteratedFDeriv ℝ 1 (F_kt E_out) q0‖ := norm_add_le _ _
        _ ≤ 32 * C_ef ^ 2 / D50 + 80 * C_T ^ 2 / D50 := add_le_add h1' (h2.trans h2')
        _ = (32 * C_ef ^ 2 + 80 * C_T ^ 2) / D50 := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun q0 hq0 => ((hFout_sm.contDiffAt (hU_open.mem_nhds (hsqr_sub_U hq0))).differentiableAt (by simp)))
      hfderiv_bd hconv_sqr h0_mem hp
    rw [hFout_zero, sub_zero, sub_zero] at hmvt
    have hp_norm : ‖p‖ ≤ 2 * Rb := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le hp.1 hp.2
    calc ‖F_out p‖ ≤ (32 * C_ef ^ 2 + 80 * C_T ^ 2) / D50 * ‖p‖ := hmvt
      _ ≤ (32 * C_ef ^ 2 + 80 * C_T ^ 2) / D50 * (2 * Rb) :=
          mul_le_mul_of_nonneg_left hp_norm (by positivity)
      _ = (64 * C_ef ^ 2 + 160 * C_T ^ 2) * (Rb / D50) := by ring
  -- Assemble smoothness and derivative estimate on `sqr (2 * Rb)`
  refine ⟨(hF_tot_sm.mono hsqr_sub_U).congr (fun p hp => hfar_eq_U p (hsqr_sub_U hp)), fun n p hp => ?_⟩
  have hpU : p ∈ U := hsqr_sub_U hp
  have hev_far : lv.farXY ϱ F t d q =ᶠ[𝓝 p] F_tot := by
    filter_upwards [hU_open.mem_nhds hpU] with q0 hq0 using hfar_eq_U q0 hq0
  have hwithin_eq : iteratedFDerivWithin ℝ n (lv.farXY ϱ F t d q) (sqr (2 * Rb)) p =
      iteratedFDeriv ℝ n F_tot p := by
    have hcdAt_far : ContDiffAt ℝ n (lv.farXY ϱ F t d q) p :=
      ((hF_tot_sm.contDiffAt (hU_open.mem_nhds hpU)).of_le (mod_cast le_top)).congr_of_eventuallyEq hev_far
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hsqr_ud hcdAt_far hp,
      (hev_far.iteratedFDeriv ℝ n).eq_of_nhds]
  rw [hwithin_eq]
  have hcd_add : ∀ {f1 f2 : ℝ × ℝ → ℝ × ℝ}, ContDiffOn ℝ ∞ f1 U → ContDiffOn ℝ ∞ f2 U →
      iteratedFDeriv ℝ n (fun x => f1 x + f2 x) p =
        iteratedFDeriv ℝ n f1 p + iteratedFDeriv ℝ n f2 p := fun hf1 hf2 =>
    iteratedFDeriv_add_apply ((hf1.contDiffAt (hU_open.mem_nhds hpU)).of_le (mod_cast le_top))
      ((hf2.contDiffAt (hU_open.mem_nhds hpU)).of_le (mod_cast le_top))
  have hsplit_tot : ‖iteratedFDeriv ℝ n F_tot p‖ ≤
      ‖iteratedFDeriv ℝ n (F_ef E_strip) p‖ + ‖iteratedFDeriv ℝ n (F_kt E_strip) p‖ +
      (‖iteratedFDeriv ℝ n (F_ef E_high) p‖ + ‖iteratedFDeriv ℝ n (F_kt E_high) p‖) +
      ‖iteratedFDeriv ℝ n (fun x => F_ef E_out x + F_kt E_out x) p‖ := by
    have h1 := hcd_add ((hEs_ef_sm.add hEs_kt_sm).add (hEh_ef_sm.add hEh_kt_sm)) (hEo_ef_sm.add hEo_kt_sm)
    have h2 := hcd_add (hEs_ef_sm.add hEs_kt_sm) (hEh_ef_sm.add hEh_kt_sm)
    have h3 := hcd_add hEs_ef_sm hEs_kt_sm
    have h4 := hcd_add hEh_ef_sm hEh_kt_sm
    change ‖iteratedFDeriv ℝ n (fun x => ((F_ef E_strip x + F_kt E_strip x) +
      (F_ef E_high x + F_kt E_high x)) + (F_ef E_out x + F_kt E_out x)) p‖ ≤ _
    rw [h1, h2, h3, h4]
    calc ‖iteratedFDeriv ℝ n (F_ef E_strip) p + iteratedFDeriv ℝ n (F_kt E_strip) p +
          (iteratedFDeriv ℝ n (F_ef E_high) p + iteratedFDeriv ℝ n (F_kt E_high) p) +
          iteratedFDeriv ℝ n (fun x => F_ef E_out x + F_kt E_out x) p‖
        ≤ ‖iteratedFDeriv ℝ n (F_ef E_strip) p + iteratedFDeriv ℝ n (F_kt E_strip) p +
          (iteratedFDeriv ℝ n (F_ef E_high) p + iteratedFDeriv ℝ n (F_kt E_high) p)‖ +
          ‖iteratedFDeriv ℝ n (fun x => F_ef E_out x + F_kt E_out x) p‖ := norm_add_le _ _
      _ ≤ (‖iteratedFDeriv ℝ n (F_ef E_strip) p + iteratedFDeriv ℝ n (F_kt E_strip) p‖ +
          ‖iteratedFDeriv ℝ n (F_ef E_high) p + iteratedFDeriv ℝ n (F_kt E_high) p‖) +
          ‖iteratedFDeriv ℝ n (fun x => F_ef E_out x + F_kt E_out x) p‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖iteratedFDeriv ℝ n (F_ef E_strip) p‖ + ‖iteratedFDeriv ℝ n (F_kt E_strip) p‖ +
          (‖iteratedFDeriv ℝ n (F_ef E_high) p‖ + ‖iteratedFDeriv ℝ n (F_kt E_high) p‖)) +
          ‖iteratedFDeriv ℝ n (fun x => F_ef E_out x + F_kt E_out x) p‖ :=
          add_le_add (add_le_add (norm_add_le _ _) (norm_add_le _ _)) le_rfl
  obtain ⟨hs1, hs2⟩ := hbd_strip n p hpU
  have hh := hbd_high n p hpU
  have hout_fin : ‖iteratedFDeriv ℝ n (fun x => F_ef E_out x + F_kt E_out x) p‖ ≤
      (if n = 0 then (64 * C_ef ^ 2 + 160 * C_T ^ 2) else
        (8 * 4 ^ n * C_ef ^ (n + 1) + 80 * C_T ^ (n + 1)) * (n.factorial : ℝ) ^ 2 / d ^ n) * (Rb / D50) := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [↓reduceIte, norm_iteratedFDeriv_zero]
      exact hbd_out_zero p hp
    · simp only [hn0, ↓reduceIte]
      have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      rw [hcd_add hEo_ef_sm hEo_kt_sm]
      obtain ⟨ho1, ho2⟩ := hbd_out_pos n hn1 p hp
      exact (norm_add_le _ _).trans (far_strip_out_pos_combine hn1 hCef1 hCT1 hd_pos hRb_ge1
        hd_le_Rb hd_le_D50 hD50_pos hδ_pos h2δd h2δdD ho1 ho2)
  refine far_strip_combine_arith hCef1 hCT1 hd_pos hM_pos hRb_pos hD50_pos _ ?_
  linarith only [hsplit_tot, hs1, hs2, hh, hout_fin]

/-- **Lemma 4.2** (`l:far`, `sqg.tex` lines 665–702), estimate `(e:farq)`. -/
theorem far_strip_proof (ϱ : GevreyBump) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ (K : OldConsts) (τ γ cε Cp : ℝ), 0 < τ → τ ≤ 1 → 0 < γ → 0 < cε →
      ∀ᶠ L1 in atTop, ∀ j : ℕ, 2 ≤ j → ∀ D : ThreeData,
        ThreeHyp ϱ K τ γ cε Cp (level L1 j) D → FarQ ϱ Cf (level L1 j) D.F D.q := by
  obtain ⟨C_ef, hCef1, hCef⟩ := euclidFar_bound_all ϱ
  obtain ⟨C_T, hCT1, hCT⟩ := KernelAux.kernelTail_bound_aux
  let Cf : ℝ := 256 * (C_ef + C_T + 1) ^ 2
  refine ⟨Cf, by positivity, fun K τ γ cε Cp hτ hτ1 hγ hcε => ?_⟩
  obtain ⟨L0_sc, hL0_sc2, hsc_all⟩ := exists_basicScales K
  have hconf := confine_bound ϱ K τ γ cε Cp hτ hτ1 hγ hcε
  obtain ⟨L0_conf, hL0_conf⟩ := eventually_atTop.mp hconf
  -- Choose threshold `L0` so `D ≥ 256`, `calM ≥ 16`, and `2 * (K.C + 2) * l ≤ √calM / 10`
  have h_l_sqrtM : ∀ᶠ L1 in atTop, ∀ j : ℕ, 2 ≤ j →
      2 * (K.C + 2) * (level L1 j).l ≤ √(level L1 j).calM / 10 ∧
      256 ≤ (level L1 j).D ∧ 16 ≤ (level L1 j).calM := by
    let B : ℝ := max 256 (max (20 * (K.C + 2) + 1) (exp (1000 * Real.log 256)))
    have hB_pos : 0 < B := by positivity
    refine eventually_atTop.mpr ⟨max 2 (max L0_sc (exp (√(Real.log B + 1) + 1))), fun L1 hL1 j hj => ?_⟩
    have hL1_2 : 2 ≤ L1 := le_trans (le_max_left _ _) hL1
    have hL1_sc : L0_sc ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
    have hs := hsc_all L1 hL1_sc j hj
    have hL_ge : L1 ≤ (level L1 j).L := Params.L1_le_L L1 j (by linarith only [hL1_2]) (by omega)
    have hl_ge : L1 ≤ (level L1 j).l := by
      have : 1 ≤ j - 1 := by omega
      exact Params.L1_le_L L1 (j - 1) (by linarith only [hL1_2]) this
    have hQ1 : 1 ≤ (level L1 j).Q := by linarith only [hs.Q_ge_two]
    have hM_ge16 : 16 ≤ (level L1 j).calM := by
      change 16 ≤ (level L1 j).Q ^ 10000
      have hle : (4 : ℕ) ≤ 10000 := by decide
      have h16 : (16 : ℝ) ≤ (level L1 j).Q ^ 4 := by
        have : (2 : ℝ) ^ 4 ≤ (level L1 j).Q ^ 4 := pow_le_pow_left₀ (by norm_num) hs.Q_ge_two 4
        linarith only [this, show (2 : ℝ) ^ 4 = 16 by norm_num]
      generalize (10000 : ℕ) = N at hle ⊢
      exact h16.trans (pow_le_pow_right₀ hQ1 hle)
    have hQ_ge_B : B ≤ (level L1 j).Q := by
      have hlogL : √(Real.log B + 1) + 1 ≤ Real.log (level L1 j).L := by
        have h1 : exp (√(Real.log B + 1) + 1) ≤ (level L1 j).L :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hL1.trans hL_ge)
        have h2 := Real.log_le_log (exp_pos _) h1
        rwa [Real.log_exp] at h2
      have hsq : Real.log B ≤ Real.log (level L1 j).L ^ 2 := by
        have hnn : 0 ≤ √(Real.log B + 1) := sqrt_nonneg _
        have hsq1 : Real.log B + 1 = √(Real.log B + 1) ^ 2 := (Real.sq_sqrt (by
          have : 1 ≤ B := le_trans (by norm_num : (1 : ℝ) ≤ 256) (le_max_left _ _)
          linarith [Real.log_nonneg this])).symm
        nlinarith only [hlogL, hnn, hsq1]
      change B ≤ exp (Real.log (level L1 j).L ^ 2)
      calc B = exp (Real.log B) := (Real.exp_log hB_pos).symm
        _ ≤ exp (Real.log (level L1 j).L ^ 2) := exp_le_exp.mpr hsq
    have hD_ge256 : 256 ≤ (level L1 j).D := by
      have hQ_le_D : (level L1 j).Q ≤ (level L1 j).D := by
        have h1 : (level L1 j).Q ≤ (level L1 j).Q ^ 50000 := by
          have hge : (1 : ℕ) ≤ 50000 := by decide
          generalize (50000 : ℕ) = N at hge ⊢
          exact le_self_pow₀ hQ1 (by omega)
        exact h1.trans hs.Q_pow_le_D
      exact (le_max_left _ _).trans (hQ_ge_B.trans hQ_le_D)
    have hl_bd : 2 * (K.C + 2) * (level L1 j).l ≤ √(level L1 j).calM / 10 := by
      -- `hs.l_le_sqrtM : lv.l ≤ √lv.calM`? No, `hs.l_le_sqrtM` is `lv.l ≤ lv.Q` (or `lv.l * lv.Q ≤ √lv.calM`)!
      -- Check: `lv.l ≤ lv.L ≤ lv.Q`, and `√lv.calM = lv.Q ^ 5000`, so `20 * (K.C + 2) * lv.l ≤ B * lv.Q ≤ lv.Q ^ 2 ≤ lv.Q ^ 5000 = √lv.calM`!
      have hl_le_Q : (level L1 j).l ≤ (level L1 j).Q := hs.l_le_L.trans hs.L_le_Q
      have h20_le_Q : 20 * (K.C + 2) ≤ (level L1 j).Q := by
        have h1 : 20 * (K.C + 2) ≤ B :=
          le_trans (by linarith : 20 * (K.C + 2) ≤ 20 * (K.C + 2) + 1)
            (le_trans (le_max_left _ _) (le_max_right _ _))
        exact h1.trans hQ_ge_B
      have hQ2_le_sqrtM : (level L1 j).Q ^ 2 ≤ √(level L1 j).calM := by
        rw [sqrt_calM_eq_Q_pow (level L1 j) (by linarith only [hs.Q_ge_two])]
        have hle : (2 : ℕ) ≤ 5000 := by decide
        generalize (5000 : ℕ) = N at hle ⊢
        exact pow_le_pow_right₀ hQ1 hle
      have hprod : 20 * (K.C + 2) * (level L1 j).l ≤ (level L1 j).Q ^ 2 := by
        rw [sq]
        exact mul_le_mul h20_le_Q hl_le_Q (by linarith only [hs.l_gt_one]) (by linarith only [hs.Q_ge_two])
      linarith only [hprod, hQ2_le_sqrtM]
    exact ⟨hl_bd, hD_ge256, hM_ge16⟩
  obtain ⟨L0_aux, hL0_aux⟩ := eventually_atTop.mp h_l_sqrtM
  refine eventually_atTop.mpr ⟨max L0_sc (max L0_conf L0_aux), fun L1 hL1 j hj D h => ?_⟩
  have hL1_sc : L0_sc ≤ L1 := le_trans (le_max_left _ _) hL1
  have hL1_conf : L0_conf ≤ L1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1
  have hL1_aux : L0_aux ≤ L1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1
  have hs := hsc_all L1 hL1_sc j hj
  obtain ⟨hl_sqrtM, hD256, hM16⟩ := hL0_aux L1 hL1_aux j hj
  have hw_eq : (level L1 j).w = exp (-√(level L1 j).l) := rfl
  obtain ⟨M, D50, d, Rb, hM_eq, hD50_eq, hd_eq, hRb_eq, hM_ge16, hd_ge1, hd_le_Rb, hd_le_D50,
    hRb_ge1, hD50_ge16, h4Rb, htime⟩ := far_strip_scales h.old hs hD256 hM16 hl_sqrtM hw_eq
  intro t ht
  obtain ⟨hδ_pos, h2δd, h2δdD, h2δD, hstrip_tail, hchart_ball, hhigh_exp⟩ := htime t ht
  have hg := lv_g_pos h.old ht
  have hq_sm : ContDiff ℝ ∞ (D.q t) :=
    contDiffOn_univ.mp (h.tq.smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
      fun z _ => ⟨ht, mem_univ z⟩)
  have hconf_t := hL0_conf L1 hL1_conf j hj D h t ht
  dsimp only at hconf_t
  rw [← hM_eq, ← hD50_eq] at hconf_t
  have hpt := far_strip_pointwise_bound ϱ hCef1 hCT1 hCef hCT hg hq_sm (h.tq.periodic t ht)
    (h.evenq t ht) (h.rangeq t ht) (by linarith only [hM_ge16]) hd_ge1 hd_le_Rb hd_le_D50
    hRb_ge1 hD50_ge16 h4Rb hδ_pos h2δd h2δdD h2δD hstrip_tail hchart_ball hhigh_exp hconf_t
  rw [hM_eq, hD50_eq, hd_eq, hRb_eq] at hpt
  exact hpt

end Local

end SQG


