/-
`sqg.tex`, Section 11.5 (lines 2230–2240): full proof of Proposition 2.2 (`SQG.first_strip`)
from `SQG.first_graph` (`first_strip_of_first_graph`), using ONLY verified upstream modules
(`Sqg.Strip.Wave.TorusVel`, `Sqg.Torus.KernelJac`, `Sqg.Strip.Nonlinear.PureAndFirst`,
`Sqg.Strip.Graphs`, `Sqg.Strip.Wave`, `Sqg.Strip.Spectrum`).

Zero `sorry`s, strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Sqg.Strip.Wave.TorusVel
import Sqg.Torus.KernelJac
import Sqg.Strip.Nonlinear.PureAndFirst

open Real Set MeasureTheory Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace SQG.NonlinClose

open SQG.WaveTorusVel SQG.WaveStripTaylor SQG.WaveTaylor

/-! ### Section 0: Small reusable helpers -/

private lemma periodic2_bdd {E : Type*} [NormedAddCommGroup E] {g : ℝ × ℝ → E}
    (hg : Continuous g) (hper : Periodic2 g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ × ℝ, ‖g z‖ ≤ M := by
  obtain ⟨M0, hM0⟩ := isCompact_cell.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M0 0, le_max_right _ _, fun z => ?_⟩
  set r1 := toIocMod Real.two_pi_pos (-π) z.1
  set r2 := toIocMod Real.two_pi_pos (-π) z.2
  have hr1 : r1 ∈ Icc (-π) π := by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-π) z.1
    exact ⟨this.1.le, by linarith [this.2]⟩
  have hr2 : r2 ∈ Icc (-π) π := by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-π) z.2
    exact ⟨this.1.le, by linarith [this.2]⟩
  have h1 := toIocMod_sub_self Real.two_pi_pos (-π) z.1
  have h2 := toIocMod_sub_self Real.two_pi_pos (-π) z.2
  set k1 : ℤ := toIocDiv Real.two_pi_pos (-π) z.1
  set k2 : ℤ := toIocDiv Real.two_pi_pos (-π) z.2
  rw [zsmul_eq_mul, Int.cast_neg] at h1 h2
  have hz1 : z.1 = r1 + (k1 : ℝ) * (2 * π) := by dsimp only [r1] at h1 ⊢; linarith
  have hz2 : z.2 = r2 + (k2 : ℝ) * (2 * π) := by dsimp only [r2] at h2 ⊢; linarith
  have heq : g z = g (r1, r2) := by
    have hp1 : Function.Periodic (fun t => g (t, z.2)) (2 * π) := fun t => (hper t z.2).1
    have hp2 : Function.Periodic (fun t => g (r1, t)) (2 * π) := fun t => (hper r1 t).2
    calc g z = g (r1 + (k1 : ℝ) * (2 * π), z.2) := by rw [← hz1]
      _ = g (r1, z.2) := hp1.int_mul k1 r1
      _ = g (r1, r2 + (k2 : ℝ) * (2 * π)) := by rw [← hz2]
      _ = g (r1, r2) := hp2.int_mul k2 r2
  rw [heq]
  exact (hM0 (r1, r2) ⟨hr1, hr2⟩).trans (le_max_left _ _)

private lemma offLattice_of_snd_bounds {w : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (h1 : r ≤ |w.2|) (h2 : |w.2| < 2 * π) : w ∈ offLattice := by
  intro n hwn
  have h2eq : w.2 = 2 * π * (n.2 : ℝ) := congrArg Prod.snd hwn
  rw [h2eq, abs_mul, abs_of_pos Real.two_pi_pos] at h1 h2
  have hn_ne : n.2 ≠ 0 := by intro h0; rw [h0] at h1; simp at h1; linarith
  have hn_ge : (1 : ℝ) ≤ |(n.2 : ℝ)| := by exact_mod_cast Int.one_le_abs hn_ne
  nlinarith [pi_pos]

private lemma isOpen_offLattice : IsOpen offLattice := by
  have hcl : IsClosed {w : ℝ × ℝ | ∃ n : ℤ × ℤ, w = latticePt n} := by
    rw [← isSeqClosed_iff_isClosed]
    intro u p hu hlim
    choose m hm using hu
    have h1 : Tendsto (fun k => ((m k).1 : ℝ)) atTop (𝓝 (p.1 / (2 * π))) := by
      have := (continuous_fst.continuousAt.tendsto.comp hlim).div_const (2 * π)
      refine this.congr fun k => ?_
      have hk : (u k).1 = 2 * π * ((m k).1 : ℝ) := congrArg Prod.fst (hm k)
      simp only [Function.comp_apply, hk, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    have h2 : Tendsto (fun k => ((m k).2 : ℝ)) atTop (𝓝 (p.2 / (2 * π))) := by
      have := (continuous_snd.continuousAt.tendsto.comp hlim).div_const (2 * π)
      refine this.congr fun k => ?_
      have hk : (u k).2 = 2 * π * ((m k).2 : ℝ) := congrArg Prod.snd (hm k)
      simp only [Function.comp_apply, hk, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    obtain ⟨N1, hN1⟩ := Metric.cauchySeq_iff.mp h1.cauchySeq (1 / 2) (by norm_num)
    obtain ⟨N2, hN2⟩ := Metric.cauchySeq_iff.mp h2.cauchySeq (1 / 2) (by norm_num)
    have hm1 : ∀ k ≥ N1, (m k).1 = (m N1).1 := fun k hk => by
      have hlt := hN1 k hk N1 le_rfl
      rw [Real.dist_eq] at hlt
      have h1' : |((m k).1 - (m N1).1 : ℤ)| < 1 := by
        exact_mod_cast (show |(((m k).1 - (m N1).1 : ℤ) : ℝ)| < 1 by push_cast; linarith)
      exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp h1')
    have hm2 : ∀ k ≥ N2, (m k).2 = (m N2).2 := fun k hk => by
      have hlt := hN2 k hk N2 le_rfl
      rw [Real.dist_eq] at hlt
      have h2' : |((m k).2 - (m N2).2 : ℤ)| < 1 := by
        exact_mod_cast (show |(((m k).2 - (m N2).2 : ℤ) : ℝ)| < 1 by push_cast; linarith)
      exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp h2')
    refine ⟨((m N1).1, (m N2).2), Prod.ext ?_ ?_⟩
    · exact tendsto_nhds_unique (continuous_fst.continuousAt.tendsto.comp hlim)
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N1, fun k hk => by
          have hk1 : (u k).1 = 2 * π * ((m k).1 : ℝ) := congrArg Prod.fst (hm k)
          change 2 * π * ((m N1).1 : ℝ) = (u k).1
          rw [hk1, hm1 k hk]⟩))
    · exact tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hlim)
        (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N2, fun k hk => by
          have hk2 : (u k).2 = 2 * π * ((m k).2 : ℝ) := congrArg Prod.snd (hm k)
          change 2 * π * ((m N2).2 : ℝ) = (u k).2
          rw [hk2, hm2 k hk]⟩))
  have hcompl : offLattice = {w : ℝ × ℝ | ∃ n : ℤ × ℤ, w = latticePt n}ᶜ := by
    ext w; simp [offLattice]
  rw [hcompl]; exact hcl.isOpen_compl

private lemma norm_setIntegral_le_of_bound {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set α} {f : α → E} {C : ℝ}
    (hs : μ s ≠ ⊤) (hf : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ‖∫ x in s, f x ∂μ‖ ≤ C * μ.real s :=
  MeasureTheory.norm_setIntegral_le_of_norm_le_const hs.lt_top hf

/-! ### Section 1: `IsSQGVelocity` linearity and `C¹` kernel representations -/

lemma isSQGVelocity_const (c : ℝ) : IsSQGVelocity (fun _ => c) (fun _ => (0, 0)) := by
  have hfc : ∀ k : ℤ × ℤ, k ≠ 0 → fourierCoeff (fun _ : ℝ × ℝ => (c : ℂ)) k = 0 := fun k hk => by
    have hconst : ∀ a : ℤ, a ≠ 0 → ∫ t in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (a : ℂ) * t) = 0 := fun a ha => by
      have ha' : (-Complex.I * (a : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Int.cast_ne_zero.mpr ha)
      have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (-Complex.I * (a : ℂ))⁻¹ * Complex.exp (-Complex.I * (a : ℂ) * s))
          (Complex.exp (-Complex.I * (a : ℂ) * t)) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => (-Complex.I * (a : ℂ)) * (s : ℂ)) (-Complex.I * (a : ℂ)) t := by
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
            (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (a : ℂ))
        exact (h1.cexp.const_mul (-Complex.I * (a : ℂ))⁻¹).congr_deriv (by field_simp [ha'])
      have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (-Complex.I * (a : ℂ) * t)) volume 0 (2 * π) :=
        Continuous.intervalIntegrable (by fun_prop) 0 (2 * π)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
      have he2pi : Complex.exp (-Complex.I * (a : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
        have harg : -Complex.I * (a : ℂ) * ((2 * π : ℝ) : ℂ) = ((-a : ℤ) : ℂ) * (2 * π * Complex.I) := by
          push_cast; ring
        rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-a)
      rw [he2pi]; simp
    unfold fourierCoeff
    have hsplit : ∀ x : ℝ, (∫ y in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) * (c : ℂ)) =
        ((c : ℂ) * Complex.exp (-Complex.I * (k.1 : ℂ) * x)) *
          ∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (k.2 : ℂ) * y) := fun x => by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [show -Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y) =
        (-Complex.I * (k.1 : ℂ) * x) + (-Complex.I * (k.2 : ℂ) * y) by ring, Complex.exp_add]
      ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
    have hne : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · rw [hconst k.1 h1]; simp
    · rw [hconst k.2 h2]; simp
  refine ⟨continuous_const, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, fun k hk => ?_⟩
  · simp [fourierCoeff]
  · simp [fourierCoeff]
  · rw [hfc k hk]; simp [fourierCoeff]

lemma isSQGVelocity_add {θ₁ θ₂ : ℝ × ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ × ℝ}
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (h1 : IsSQGVelocity θ₁ u₁) (h2 : IsSQGVelocity θ₂ u₂) :
    IsSQGVelocity (fun z => θ₁ z + θ₂ z) (fun z => u₁ z + u₂ z) := by
  have hu1_1 : Continuous (fun z => ((u₁ z).1 : ℂ)) := Complex.continuous_ofReal.comp (continuous_fst.comp h1.1)
  have hu2_1 : Continuous (fun z => ((u₂ z).1 : ℂ)) := Complex.continuous_ofReal.comp (continuous_fst.comp h2.1)
  have hu1_2 : Continuous (fun z => ((u₁ z).2 : ℂ)) := Complex.continuous_ofReal.comp (continuous_snd.comp h1.1)
  have hu2_2 : Continuous (fun z => ((u₂ z).2 : ℂ)) := Complex.continuous_ofReal.comp (continuous_snd.comp h2.1)
  have ht1 : Continuous (fun z => (θ₁ z : ℂ)) := Complex.continuous_ofReal.comp hθ₁
  have ht2 : Continuous (fun z => (θ₂ z : ℂ)) := Complex.continuous_ofReal.comp hθ₂
  refine ⟨h1.1.add h2.1, fun x y => ⟨by simp [(h1.2.1 x y).1, (h2.2.1 x y).1],
    by simp [(h1.2.1 x y).2, (h2.2.1 x y).2]⟩, ?_, ?_, fun k hk => ?_⟩
  · simpa only [Prod.fst_add, Complex.ofReal_add, add_zero] using
      (fourierCoeff_add hu1_1 hu2_1 0).trans (by rw [h1.2.2.1, h2.2.2.1, add_zero])
  · simpa only [Prod.snd_add, Complex.ofReal_add, add_zero] using
      (fourierCoeff_add hu1_2 hu2_2 0).trans (by rw [h1.2.2.2.1, h2.2.2.2.1, add_zero])
  · constructor
    · calc fourierCoeff (fun z => (((u₁ z + u₂ z).1 : ℝ) : ℂ)) k
          = fourierCoeff (fun z => ((u₁ z).1 : ℂ) + ((u₂ z).1 : ℂ)) k := by
            simp only [Prod.fst_add, Complex.ofReal_add]
        _ = fourierCoeff (fun z => ((u₁ z).1 : ℂ)) k + fourierCoeff (fun z => ((u₂ z).1 : ℂ)) k :=
            fourierCoeff_add hu1_1 hu2_1 k
        _ = Complex.I * -(k.2 : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
              (fourierCoeff (fun z => (θ₁ z : ℂ)) k + fourierCoeff (fun z => (θ₂ z : ℂ)) k) := by
            rw [(h1.2.2.2.2 k hk).1, (h2.2.2.2.2 k hk).1]; ring
        _ = _ := by rw [← fourierCoeff_add ht1 ht2 k]; simp only [Complex.ofReal_add]
    · calc fourierCoeff (fun z => (((u₁ z + u₂ z).2 : ℝ) : ℂ)) k
          = fourierCoeff (fun z => ((u₁ z).2 : ℂ) + ((u₂ z).2 : ℂ)) k := by
            simp only [Prod.snd_add, Complex.ofReal_add]
        _ = fourierCoeff (fun z => ((u₁ z).2 : ℂ)) k + fourierCoeff (fun z => ((u₂ z).2 : ℂ)) k :=
            fourierCoeff_add hu1_2 hu2_2 k
        _ = Complex.I * (k.1 : ℂ) / (√((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) : ℝ) *
              (fourierCoeff (fun z => (θ₁ z : ℂ)) k + fourierCoeff (fun z => (θ₂ z : ℂ)) k) := by
            rw [(h1.2.2.2.2 k hk).2, (h2.2.2.2.2 k hk).2]; ring
        _ = _ := by rw [← fourierCoeff_add ht1 ht2 k]; simp only [Complex.ofReal_add]

lemma isSQGVelocity_smul {θ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} (c : ℝ)
    (h : IsSQGVelocity θ u) :
    IsSQGVelocity (fun z => c * θ z) (fun z => c • u z) := by
  have hfc_smul : ∀ (g : ℝ × ℝ → ℂ) (k : ℤ × ℤ),
      fourierCoeff (fun z => (c : ℂ) * g z) k = (c : ℂ) * fourierCoeff g k := fun g k => by
    unfold fourierCoeff
    have h1 : ∀ x y : ℝ, Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) * ((c : ℂ) * g (x, y)) =
        (c : ℂ) * (Complex.exp (-Complex.I * ((k.1 : ℂ) * x + (k.2 : ℂ) * y)) * g (x, y)) := fun _ _ => by ring
    simp_rw [h1, intervalIntegral.integral_const_mul]; ring
  refine ⟨(continuous_const (y := c)).smul h.1, fun x y => ⟨by simp [(h.2.1 x y).1], by simp [(h.2.1 x y).2]⟩,
    ?_, ?_, fun k hk => ?_⟩
  · simp only [Prod.smul_fst, smul_eq_mul, Complex.ofReal_mul]
    rw [hfc_smul, h.2.2.1, mul_zero]
  · simp only [Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
    rw [hfc_smul, h.2.2.2.1, mul_zero]
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul]
    rw [hfc_smul, hfc_smul, hfc_smul, (h.2.2.2.2 k hk).1, (h.2.2.2.2 k hk).2]
    exact ⟨by ring, by ring⟩

lemma isSQGVelocity_sub {θ₁ θ₂ : ℝ × ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ × ℝ}
    (hθ₁ : Continuous θ₁) (hθ₂ : Continuous θ₂)
    (h1 : IsSQGVelocity θ₁ u₁) (h2 : IsSQGVelocity θ₂ u₂) :
    IsSQGVelocity (fun z => θ₁ z - θ₂ z) (fun z => u₁ z - u₂ z) := by
  have hneg := isSQGVelocity_smul (-1 : ℝ) h2
  have hsum := isSQGVelocity_add hθ₁ (continuous_const.mul hθ₂) h1 hneg
  convert hsum using 1 <;> (funext z; simp [sub_eq_add_neg])

lemma isSQGVelocity_affine {θ : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ}
    (hθ : Continuous θ) (c a : ℝ) (h : IsSQGVelocity θ u) :
    IsSQGVelocity (fun z => (θ z - c) / a) (fun z => a⁻¹ • u z) := by
  have hsub := isSQGVelocity_sub hθ continuous_const h (isSQGVelocity_const c)
  have hsm := isSQGVelocity_smul a⁻¹ hsub
  convert hsm using 1
  · funext z; rw [div_eq_inv_mul]
  · funext z; ext <;> simp

private lemma volume_real_cell : volume.real cell = (2 * π) ^ 2 := by
  rw [Measure.real, show cell = Icc (-π) π ×ˢ Icc (-π) π from rfl,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    show π - -π = 2 * π by ring, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * π),
    ENNReal.toReal_ofReal (by positivity), sq]

/-- Universal `L^∞` bound on the SQG velocity `u` of any `C¹` periodic scalar `f`:
`‖u x‖ ≤ C_vel * M` whenever `‖fderiv ℝ f z‖ ≤ M` everywhere. -/
lemma vel_norm_le_of_fderiv_bound :
    ∃ C_vel : ℝ, 0 < C_vel ∧ ∀ (f : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) (M : ℝ),
      0 ≤ M → ContDiff ℝ 1 f → Periodic2 f → IsSQGVelocity f u →
      (∀ z : ℝ × ℝ, ‖fderiv ℝ f z‖ ≤ M) → ∀ x : ℝ × ℝ, ‖u x‖ ≤ C_vel * M := by
  obtain ⟨Ck, hCk⟩ := velKernel_bound
  set Ck' : ℝ := max Ck 1
  have hCk'_pos : 0 < Ck' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set I_inv : ℝ := ∫ z in cell, (elen z)⁻¹
  have hI_nn : 0 ≤ I_inv := setIntegral_nonneg measurableSet_cell fun z _ => inv_nonneg.2 (elen_nonneg z)
  set C_vel : ℝ := Ck' * I_inv + 1
  refine ⟨C_vel, by positivity, fun f u M hM hf hper hu hMbd x => ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεu⟩ := mollify_tendsto_uniform hu.1 hu.2.1 δ hδ
  have hf_lip : ∀ a b : ℝ × ℝ, |f a - f b| ≤ M * ‖a - b‖ := fun a b => by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (f := f) (C := M)
      (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hMbd z)
      convex_univ (mem_univ b) (mem_univ a)
    simpa only [Real.norm_eq_abs] using h
  have hfε_lip : ∀ z : ℝ × ℝ, |mollify ε f (x + z) - mollify ε f x| ≤ M * ‖z‖ := fun z => by
    have h1 : mollify ε f (x + z) - mollify ε f x =
        ∫ w : ℝ × ℝ, mollKer ε w * (f (x + z - w) - f (x - w)) := by
      unfold mollify
      obtain ⟨Mf, _, hMf⟩ := periodic2_bdd hf.continuous hper
      have hi1 : Integrable (fun w => mollKer ε w • f (x + z - w)) volume :=
        ((mollKer_integrable hε).norm.const_mul Mf).mono'
          ((mollKer_contDiff.continuous.aestronglyMeasurable).smul
            (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hMf _) (norm_nonneg _))
      have hi2 : Integrable (fun w => mollKer ε w • f (x - w)) volume :=
        ((mollKer_integrable hε).norm.const_mul Mf).mono'
          ((mollKer_contDiff.continuous.aestronglyMeasurable).smul
            (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun w => by
            rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hMf _) (norm_nonneg _))
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_); simp [smul_eq_mul, mul_sub]
    rw [h1]
    have hi : Integrable (fun w => mollKer ε w * (M * ‖z‖)) volume :=
      (mollKer_integrable hε).mul_const (M * ‖z‖)
    have hle : ‖∫ w : ℝ × ℝ, mollKer ε w * (f (x + z - w) - f (x - w))‖ ≤
        ∫ w : ℝ × ℝ, mollKer ε w * (M * ‖z‖) :=
      norm_integral_le_of_norm_le hi (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollKer_nonneg hε w)]
        have hsub : (x + z - w) - (x - w) = z := by abel
        have hsub_le : |f (x + z - w) - f (x - w)| ≤ M * ‖z‖ := by
          simpa only [hsub] using hf_lip (x + z - w) (x - w)
        exact mul_le_mul_of_nonneg_left hsub_le (mollKer_nonneg hε w))
    rw [Real.norm_eq_abs, integral_mul_const, integral_mollKer hε, one_mul] at hle
    exact hle
  have hrepr := Repr.velKernel_repr_centered (mollify_contDiff hε hf.continuous hper)
    (mollify_periodic2 hper) (isSQGVelocity_mollify hε hf.continuous hper hu) x
  have huε_bd : ‖mollify ε u x‖ ≤ (Ck' * I_inv) * M := by
    rw [hrepr.2]
    have hdom : IntegrableOn (fun z : ℝ × ℝ => (M * Ck') * (elen z)⁻¹) cell :=
      integrableOn_inv_elen_cell.const_mul (M * Ck')
    have hae0 : ∀ᵐ z ∂(volume.restrict cell), z ∈ cell ∧ z ≠ 0 := by
      have h1 : ∀ᵐ z ∂(volume.restrict cell), z ∈ cell := ae_restrict_mem measurableSet_cell
      have h2 : ∀ᵐ z ∂(volume.restrict cell), z ≠ 0 :=
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0))
      filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1, hz2⟩
    have hle : ‖∫ z in cell, (mollify ε f (x + z) - mollify ε f x) • velKernel (-z)‖ ≤
        ∫ z in cell, (M * Ck') * (elen z)⁻¹ :=
      norm_integral_le_of_norm_le hdom (by
        filter_upwards [hae0] with z ⟨hz, hz0⟩
        rw [norm_smul, Real.norm_eq_abs]
        have hkb : ‖velKernel (-z)‖ ≤ Ck' / elen z ^ 2 := by
          have h0 := hCk 0 (-z) (neg_mem_cell hz) (neg_ne_zero.mpr hz0)
          rw [norm_iteratedFDeriv_zero, elen_neg] at h0
          simp only [zero_add, pow_one, Nat.factorial_zero, Nat.cast_one, mul_one] at h0
          exact h0.trans (div_le_div_of_nonneg_right (le_max_left Ck 1) (by positivity))
        have hzn : ‖z‖ ≤ elen z := by
          rw [Prod.norm_def]; refine max_le ?_ ?_
          · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.2])
          · rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.1])
        have helen_pos : 0 < elen z := elen_pos hz0
        have hmul_eq : (M * elen z) * (Ck' / elen z ^ 2) = (M * Ck') * (elen z)⁻¹ := by
          rw [div_eq_mul_inv, sq, mul_inv]
          calc (M * elen z) * (Ck' * ((elen z)⁻¹ * (elen z)⁻¹))
              = (M * Ck') * ((elen z * (elen z)⁻¹) * (elen z)⁻¹) := by ring
            _ = (M * Ck') * (elen z)⁻¹ := by rw [mul_inv_cancel₀ helen_pos.ne', one_mul]
        calc |mollify ε f (x + z) - mollify ε f x| * ‖velKernel (-z)‖
            ≤ (M * ‖z‖) * (Ck' / elen z ^ 2) := mul_le_mul (hfε_lip z) hkb (norm_nonneg _) (by positivity)
          _ ≤ (M * elen z) * (Ck' / elen z ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzn hM) (by positivity)
          _ = (M * Ck') * (elen z)⁻¹ := hmul_eq)
    rw [integral_const_mul] at hle
    have hIeq : ∫ z in cell, (elen z)⁻¹ = I_inv := rfl
    rw [hIeq] at hle
    calc ‖∫ z in cell, (mollify ε f (x + z) - mollify ε f x) • velKernel (-z)‖
        ≤ M * Ck' * I_inv := hle
      _ = (Ck' * I_inv) * M := by ring
  have hdiff : ‖u x - mollify ε u x‖ ≤ δ := by
    rw [norm_sub_rev]; exact hεu ε hε le_rfl x
  calc ‖u x‖ = ‖(u x - mollify ε u x) + mollify ε u x‖ := by abel_nf
    _ ≤ ‖u x - mollify ε u x‖ + ‖mollify ε u x‖ := norm_add_le _ _
    _ ≤ δ + (Ck' * I_inv) * M := add_le_add hdiff huε_bd
    _ ≤ C_vel * M + δ := by dsimp only [C_vel]; nlinarith

/-- If `f` is `C¹`, `Periodic2`, `IsSQGVelocity f u`, and `f y = 0` for `|y.2| ≤ r₀` (`0 < r₀ < π`),
then for every `x` with `|x.2| ≤ r₀ / 2`, `u x = ∫ y in cell, f y • velKernel (x - y)`. -/
lemma velKernel_repr_zero_strip {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀_pi : r₀ < π)
    (hf : ContDiff ℝ 1 f) (hper : Periodic2 f) (hu : IsSQGVelocity f u)
    (hzero : ∀ y : ℝ × ℝ, |y.2| ≤ r₀ → f y = 0)
    {x : ℝ × ℝ} (hx : |x.2| ≤ r₀ / 2) :
    u x = ∫ y in cell, f y • velKernel (x - y) := by
  set S : Set (ℝ × ℝ) := cell ∩ {y : ℝ × ℝ | 3 * r₀ / 4 ≤ |y.2|}
  have hS_comp : IsCompact S :=
    isCompact_cell.inter_right (isClosed_le continuous_const (continuous_abs.comp continuous_snd))
  have hS_meas : MeasurableSet S :=
    measurableSet_cell.inter (measurableSet_le measurable_const (measurable_abs.comp measurable_snd))
  have hS_off : ∀ y ∈ S, x - y ∈ offLattice := fun y hy => by
    refine offLattice_of_snd_bounds (r := r₀ / 4) (by positivity) ?_ ?_
    · simp only [Prod.snd_sub]; have hy2 : 3 * r₀ / 4 ≤ |y.2| := hy.2
      have := abs_sub_abs_le_abs_sub y.2 x.2; rw [abs_sub_comm] at this; linarith
    · simp only [Prod.snd_sub]; have := abs_sub x.2 y.2; have := abs_le.2 hy.1.2; linarith
  have hk_cont_S : ContinuousOn (fun y => velKernel (x - y)) S :=
    velKernel_contDiffOn.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hS_off
  obtain ⟨Mk, hMk⟩ := hS_comp.exists_bound_of_continuousOn hk_cont_S
  set Mk' : ℝ := max Mk 0
  have hMk'_nn : 0 ≤ Mk' := le_max_right _ _
  have hS_vol : volume.real S ≤ (2 * π) ^ 2 := by
    rw [← volume_real_cell]
    exact measureReal_mono Set.inter_subset_left (isCompact_cell.measure_lt_top.ne)
  refine eq_of_forall_dist_le fun δ hδ => ?_
  rw [dist_eq_norm]
  set η : ℝ := δ / (2 * (Mk' * (2 * π) ^ 2 + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨ε1, hε1, h1⟩ := mollify_tendsto_uniform hu.1 hu.2.1 (δ / 2) (by positivity)
  obtain ⟨ε2, hε2, h2⟩ := mollify_tendsto_uniform hf.continuous hper η hη_pos
  set ε : ℝ := min (r₀ / 4) (min ε1 ε2)
  have hε : 0 < ε := lt_min (by positivity) (lt_min hε1 hε2)
  have hε_r0 : ε ≤ r₀ / 4 := min_le_left _ _
  have hε_le1 : ε ≤ ε1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le2 : ε ≤ ε2 := (min_le_right _ _).trans (min_le_right _ _)
  have hfε_zero : ∀ y : ℝ × ℝ, |y.2| ≤ 3 * r₀ / 4 → mollify ε f y = 0 := fun y hy => by
    unfold mollify
    have h0 : ∀ w : ℝ × ℝ, mollKer ε w • f (y - w) = 0 := fun w => by
      by_cases hw : ε ≤ |w.2|
      · rw [mollKer_eq_zero_of_ge hε (Or.inr hw), zero_smul]
      · push Not at hw
        have hyw : |(y - w).2| ≤ r₀ := by
          simp only [Prod.snd_sub]; have := abs_sub y.2 w.2; linarith
        rw [hzero (y - w) hyw, smul_zero]
    simp_rw [h0]; exact integral_zero _ _
  have hfε_x0 : mollify ε f x = 0 := hfε_zero x (by linarith)
  have hrepr_ε := (velKernel_repr (mollify_contDiff hε hf.continuous hper)
    (mollify_periodic2 hper) (isSQGVelocity_mollify hε hf.continuous hper hu) x).2
  simp_rw [hfε_x0, sub_zero] at hrepr_ε
  have hint_eq_S : ∀ g : ℝ × ℝ → ℝ × ℝ, (∀ y ∈ cell, y ∉ S → g y = 0) →
      ∫ y in cell, g y = ∫ y in S, g y := fun g hg => by
    rw [← integral_indicator measurableSet_cell, ← integral_indicator hS_meas]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hyS : y ∈ S
    · simp [hyS, hyS.1]
    · by_cases hyC : y ∈ cell
      · simp [hyS, hyC, hg y hyC hyS]
      · simp [hyS, hyC]
  have hI_f : ∫ y in cell, f y • velKernel (x - y) = ∫ y in S, f y • velKernel (x - y) :=
    hint_eq_S _ fun y hy hny => by
      have hlt : |y.2| < 3 * r₀ / 4 := by by_contra hge; push Not at hge; exact hny ⟨hy, hge⟩
      rw [hzero y (by linarith), zero_smul]
  have hI_fε : ∫ y in cell, mollify ε f y • velKernel (x - y) =
      ∫ y in S, mollify ε f y • velKernel (x - y) :=
    hint_eq_S _ fun y hy hny => by
      have hlt : |y.2| < 3 * r₀ / 4 := by by_contra hge; push Not at hge; exact hny ⟨hy, hge⟩
      rw [hfε_zero y hlt.le, zero_smul]
  have hi1 : IntegrableOn (fun y => mollify ε f y • velKernel (x - y)) S :=
    (((mollify_contDiff hε hf.continuous hper).continuous.continuousOn).smul hk_cont_S).integrableOn_compact hS_comp
  have hi2 : IntegrableOn (fun y => f y • velKernel (x - y)) S :=
    (hf.continuous.continuousOn.smul hk_cont_S).integrableOn_compact hS_comp
  have hI_diff : ‖mollify ε u x - ∫ y in cell, f y • velKernel (x - y)‖ ≤ δ / 2 := by
    rw [hrepr_ε, hI_fε, hI_f, ← integral_sub hi1 hi2]
    have hbound : ∀ y ∈ S, ‖mollify ε f y • velKernel (x - y) - f y • velKernel (x - y)‖ ≤ η * Mk' := fun y hy => by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      have hfy : |mollify ε f y - f y| ≤ η := by
        simpa only [Real.norm_eq_abs] using h2 ε hε hε_le2 y
      exact mul_le_mul hfy ((hMk y hy).trans (le_max_left _ _)) (norm_nonneg _) hη_pos.le
    calc ‖∫ y in S, (mollify ε f y • velKernel (x - y) - f y • velKernel (x - y))‖
        ≤ η * Mk' * volume.real S := norm_setIntegral_le_of_bound hS_comp.measure_lt_top.ne hbound
      _ ≤ η * Mk' * (2 * π) ^ 2 := mul_le_mul_of_nonneg_left hS_vol (by positivity)
      _ ≤ δ / 2 := by
          dsimp only [η]
          have hden : 0 < 2 * (Mk' * (2 * π) ^ 2 + 1) := by positivity
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          nlinarith
  have hu_diff : ‖u x - mollify ε u x‖ ≤ δ / 2 := by
    rw [norm_sub_rev]; exact h1 ε hε hε_le1 x
  calc ‖u x - ∫ y in cell, f y • velKernel (x - y)‖
      = ‖(u x - mollify ε u x) + (mollify ε u x - ∫ y in cell, f y • velKernel (x - y))‖ := by abel_nf
    _ ≤ ‖u x - mollify ε u x‖ + ‖mollify ε u x - ∫ y in cell, f y • velKernel (x - y)‖ := norm_add_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hu_diff hI_diff
    _ = δ := by ring

/-- Derivative at the origin and zero-trace property of `u` when `f` vanishes on `|y.2| ≤ r₀`. -/
lemma hasFDerivAt_and_trace_vel_zero_of_zero_strip {f : ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ × ℝ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hr₀_pi : r₀ < π)
    (hf : ContDiff ℝ 1 f) (hper : Periodic2 f) (hu : IsSQGVelocity f u)
    (hzero : ∀ y : ℝ × ℝ, |y.2| ≤ r₀ → f y = 0) :
    HasFDerivAt u (∫ y in cell, f y • fderiv ℝ velKernel (-y)) 0 ∧
      (jac u 0).trace = 0 := by
  set r : ℝ := min (r₀ / 2) 1
  have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
  have hr_le1 : r ≤ 1 := min_le_right _ _
  have hr_r0 : r ≤ r₀ / 2 := min_le_left _ _
  -- Helper: on `ball 0 (r / 2)`, `u x = ∫ y in cell \ ball 0 r, f y • velKernel (x - y)`!
  have hev : u =ᶠ[𝓝 (0 : ℝ × ℝ)] fun x => ∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • velKernel (x - y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : (0 : ℝ) < r / 2))] with x hx
    have hx2 : |x.2| ≤ r₀ / 2 := by
      have h1 : |x.2| ≤ ‖x‖ := norm_snd_le x
      have h2 : ‖x‖ < r / 2 := by simpa using hx
      linarith
    rw [velKernel_repr_zero_strip hr₀ hr₀_pi hf hper hu hzero hx2]
    rw [← integral_indicator measurableSet_cell, ← integral_indicator (measurableSet_cell.diff measurableSet_ball)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hyC : y ∈ cell
    · by_cases hyB : y ∈ ball (0 : ℝ × ℝ) r
      · have hy2 : |y.2| ≤ r₀ := by
          have h1 : |y.2| ≤ ‖y‖ := norm_snd_le y
          have h2 : ‖y‖ < r := by simpa using hyB
          linarith
        simp [hyC, hyB, hzero y hy2]
      · simp [hyC, hyB]
    · simp [hyC]
  have hfd_diff : HasFDerivAt u (∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • fderiv ℝ velKernel (0 - y)) 0 :=
    (hasFDerivAt_kernel_integral hf.continuous hr_pos hr_le1).congr_of_eventuallyEq hev
  have hint_eq : ∫ y in cell \ ball (0 : ℝ × ℝ) r, f y • fderiv ℝ velKernel (0 - y) =
      ∫ y in cell, f y • fderiv ℝ velKernel (-y) := by
    rw [← integral_indicator (measurableSet_cell.diff measurableSet_ball), ← integral_indicator measurableSet_cell]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hyC : y ∈ cell
    · by_cases hyB : y ∈ ball (0 : ℝ × ℝ) r
      · have hy2 : |y.2| ≤ r₀ := by
          have h1 : |y.2| ≤ ‖y‖ := norm_snd_le y
          have h2 : ‖y‖ < r := by simpa using hyB
          linarith
        simp [hyC, hyB, hzero y hy2]
      · simp [hyC, hyB]
    · simp [hyC]
  rw [hint_eq] at hfd_diff
  refine ⟨hfd_diff, ?_⟩
  -- Trace zero via smooth mollification `mollify ε f` (`0 < ε ≤ r₀ / 4`)!
  set r' : ℝ := min (r₀ / 4) 1
  have hr'_pos : 0 < r' := lt_min (by positivity) zero_lt_one
  have hr'_le1 : r' ≤ 1 := min_le_right _ _
  have hr'_r0 : r' ≤ r₀ / 4 := min_le_left _ _
  set K : Set (ℝ × ℝ) := cell \ ball (0 : ℝ × ℝ) r'
  have hK_comp : IsCompact K := isCompact_cell.diff isOpen_ball
  have hK_meas : MeasurableSet K := measurableSet_cell.diff measurableSet_ball
  have hK_sub : ∀ y ∈ K, -y ∈ annulus (r' / 2) := fun y hy => by
    have h1 : ‖-y‖ ≤ π := by rw [norm_neg]; exact norm_le_pi_of_mem_cell hy.1
    have h2 : r' ≤ ‖-y‖ := by rw [norm_neg]; simpa using hy.2
    exact ⟨by linarith, by linarith [pi_pos]⟩
  have hfk'_cont : ContinuousOn (fun y => fderiv ℝ velKernel (-y)) K :=
    ((velKernel_contDiffOn.mono (annulus_subset_offLattice (by positivity))).continuousOn_fderiv_of_isOpen
      (isOpen_annulus (r' / 2)) (by simp)).comp continuous_neg.continuousOn hK_sub
  obtain ⟨Mk', hMk'⟩ := hK_comp.exists_bound_of_continuousOn hfk'_cont
  set M1 : ℝ := max Mk' 0
  have hM1_nn : 0 ≤ M1 := le_max_right _ _
  have hK_vol : volume.real K ≤ (2 * π) ^ 2 := by
    rw [← volume_real_cell]
    exact measureReal_mono Set.sdiff_subset isCompact_cell.measure_lt_top.ne
  -- Show `|(jac u 0).trace| ≤ δ` for every `δ > 0`!
  have htr_abs : |(jac u 0).trace| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    set η : ℝ := δ / (2 * (M1 * (2 * π) ^ 2 + 1))
    have hη_pos : 0 < η := by positivity
    obtain ⟨ε0, hε0, hεf⟩ := mollify_tendsto_uniform hf.continuous hper η hη_pos
    set ε : ℝ := min (r₀ / 4) ε0
    have hε_pos : 0 < ε := lt_min (by positivity) hε0
    have hε_r0 : ε ≤ r₀ / 4 := min_le_left _ _
    have hε_le0 : ε ≤ ε0 := min_le_right _ _
    have hfε_zero : ∀ y : ℝ × ℝ, |y.2| ≤ 3 * r₀ / 4 → mollify ε f y = 0 := fun y hy => by
      unfold mollify
      have h0 : ∀ w : ℝ × ℝ, mollKer ε w • f (y - w) = 0 := fun w => by
        by_cases hw : ε ≤ |w.2|
        · rw [mollKer_eq_zero_of_ge hε_pos (Or.inr hw), zero_smul]
        · push Not at hw
          have hyw : |(y - w).2| ≤ r₀ := by
            simp only [Prod.snd_sub]; have := abs_sub y.2 w.2; linarith
          rw [hzero (y - w) hyw, smul_zero]
      simp_rw [h0]; exact integral_zero _ _
    have huε_sqg := isSQGVelocity_mollify hε_pos hf.continuous hper hu
    have huε_cd : ContDiff ℝ 1 (mollify ε u) := (mollify_contDiff hε_pos hu.1 hu.2.1).of_le (by simp)
    have htr_ε : (jac (mollify ε u) 0).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, jac, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact huε_sqg.div_free huε_cd 0
    -- Compute `fderiv ℝ (mollify ε u) 0` via the same kernel integral on `K`!
    have hev_ε : mollify ε u =ᶠ[𝓝 (0 : ℝ × ℝ)]
        fun x => ∫ y in K, mollify ε f y • velKernel (x - y) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : (0 : ℝ) < r' / 2))] with x hx
      have hx2 : |x.2| ≤ (3 * r₀ / 4) / 2 := by
        have h1 : |x.2| ≤ ‖x‖ := norm_snd_le x
        have h2 : ‖x‖ < r' / 2 := by simpa using hx
        linarith
      rw [velKernel_repr_zero_strip (by positivity : 0 < 3 * r₀ / 4) (by linarith)
        ((mollify_contDiff hε_pos hf.continuous hper).of_le (by simp)) (mollify_periodic2 hper) huε_sqg hfε_zero hx2]
      rw [← integral_indicator measurableSet_cell, ← integral_indicator hK_meas]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hyC : y ∈ cell
      · by_cases hyB : y ∈ ball (0 : ℝ × ℝ) r'
        · have hy2 : |y.2| ≤ 3 * r₀ / 4 := by
            have h1 : |y.2| ≤ ‖y‖ := norm_snd_le y
            have h2 : ‖y‖ < r' := by simpa using hyB
            linarith
          simp [K, hyC, hyB, hfε_zero y hy2]
        · simp [K, hyC, hyB]
      · simp [K, hyC]
    have hfd_ε : HasFDerivAt (mollify ε u) (∫ y in K, mollify ε f y • fderiv ℝ velKernel (0 - y)) 0 :=
      (hasFDerivAt_kernel_integral (mollify_contDiff hε_pos hf.continuous hper).continuous hr'_pos hr'_le1).congr_of_eventuallyEq hev_ε
    have hfd_u_K : fderiv ℝ u 0 = ∫ y in K, f y • fderiv ℝ velKernel (-y) := by
      rw [hfd_diff.fderiv, ← integral_indicator measurableSet_cell, ← integral_indicator hK_meas]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hyC : y ∈ cell
      · by_cases hyB : y ∈ ball (0 : ℝ × ℝ) r'
        · have hy2 : |y.2| ≤ r₀ := by
            have h1 : |y.2| ≤ ‖y‖ := norm_snd_le y
            have h2 : ‖y‖ < r' := by simpa using hyB
            linarith
          simp [K, hyC, hyB, hzero y hy2]
        · simp [K, hyC, hyB]
      · simp [K, hyC]
    have hfd_ε_K : fderiv ℝ (mollify ε u) 0 = ∫ y in K, mollify ε f y • fderiv ℝ velKernel (-y) := by
      simpa only [zero_sub] using hfd_ε.fderiv
    have hi1 : IntegrableOn (fun y => mollify ε f y • fderiv ℝ velKernel (-y)) K :=
      (((mollify_contDiff hε_pos hf.continuous hper).continuous.continuousOn).smul hfk'_cont).integrableOn_compact hK_comp
    have hi2 : IntegrableOn (fun y => f y • fderiv ℝ velKernel (-y)) K :=
      (hf.continuous.continuousOn.smul hfk'_cont).integrableOn_compact hK_comp
    have hnorm_diff : ‖fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0‖ ≤ δ / 2 := by
      rw [hfd_ε_K, hfd_u_K, ← integral_sub hi1 hi2]
      have hbd : ∀ y ∈ K, ‖mollify ε f y • fderiv ℝ velKernel (-y) - f y • fderiv ℝ velKernel (-y)‖ ≤ η * M1 := fun y hy => by
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        have hfy : |mollify ε f y - f y| ≤ η := by
          simpa only [Real.norm_eq_abs] using hεf ε hε_pos hε_le0 y
        exact mul_le_mul hfy ((hMk' y hy).trans (le_max_left _ _)) (norm_nonneg _) hη_pos.le
      calc ‖∫ y in K, (mollify ε f y • fderiv ℝ velKernel (-y) - f y • fderiv ℝ velKernel (-y))‖
          ≤ η * M1 * volume.real K := norm_setIntegral_le_of_bound hK_comp.measure_lt_top.ne hbd
        _ ≤ η * M1 * (2 * π) ^ 2 := mul_le_mul_of_nonneg_left hK_vol (by positivity)
        _ ≤ δ / 2 := by
            dsimp only [η]
            have hden : 0 < 2 * (M1 * (2 * π) ^ 2 + 1) := by positivity
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
            nlinarith
    have htr_diff : |(jac u 0).trace| = |(jac u 0).trace - (jac (mollify ε u) 0).trace| := by
      rw [htr_ε, sub_zero]
    rw [htr_diff]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, jac, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : |((fderiv ℝ u 0 (1, 0)).1 - (fderiv ℝ (mollify ε u) 0 (1, 0)).1)| ≤
        ‖fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0‖ := by
      have hle : ‖(fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0) (1, 0)‖ ≤
          ‖fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0‖ := by
        have := (fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0).le_opNorm (1, 0)
        simpa [Prod.norm_def] using this
      calc |((fderiv ℝ u 0 (1, 0)).1 - (fderiv ℝ (mollify ε u) 0 (1, 0)).1)|
          = |((fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0) (1, 0)).1| := by
            rw [abs_sub_comm]; rfl
        _ ≤ ‖(fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0) (1, 0)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_fst_le _
        _ ≤ _ := hle
    have h2 : |((fderiv ℝ u 0 (0, 1)).2 - (fderiv ℝ (mollify ε u) 0 (0, 1)).2)| ≤
        ‖fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0‖ := by
      have hle : ‖(fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0) (0, 1)‖ ≤
          ‖fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0‖ := by
        have := (fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0).le_opNorm (0, 1)
        simpa [Prod.norm_def] using this
      calc |((fderiv ℝ u 0 (0, 1)).2 - (fderiv ℝ (mollify ε u) 0 (0, 1)).2)|
          = |((fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0) (0, 1)).2| := by
            rw [abs_sub_comm]; rfl
        _ ≤ ‖(fderiv ℝ (mollify ε u) 0 - fderiv ℝ u 0) (0, 1)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_snd_le _
        _ ≤ _ := hle
    calc |((fderiv ℝ u 0 (1, 0)).1 + (fderiv ℝ u 0 (0, 1)).2) -
            ((fderiv ℝ (mollify ε u) 0 (1, 0)).1 + (fderiv ℝ (mollify ε u) 0 (0, 1)).2)|
        = |((fderiv ℝ u 0 (1, 0)).1 - (fderiv ℝ (mollify ε u) 0 (1, 0)).1) +
            ((fderiv ℝ u 0 (0, 1)).2 - (fderiv ℝ (mollify ε u) 0 (0, 1)).2)| := by ring_nf
      _ ≤ |((fderiv ℝ u 0 (1, 0)).1 - (fderiv ℝ (mollify ε u) 0 (1, 0)).1)| +
            |((fderiv ℝ u 0 (0, 1)).2 - (fderiv ℝ (mollify ε u) 0 (0, 1)).2)| := abs_add_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add (h1.trans hnorm_diff) (h2.trans hnorm_diff)
      _ = δ := by ring
  exact abs_eq_zero.mp htr_abs

/-- The flat torus shear `(torusU P z.2, 0)` is differentiable at `0` with Jacobian `!![0, U'(0); 0, 0]`. -/
lemma torusU_hasFDerivAt_zero {P : Profile} (hP : P.IsTorus) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => (torusU P z.2, (0 : ℝ))) 0 ∧
      jac (fun z : ℝ × ℝ => (torusU P z.2, (0 : ℝ))) 0 = !![0, deriv (torusU P) 0; 0, 0] := by
  have hb_cd : ContDiff ℝ 1 (fun z : ℝ × ℝ => P.b z.2 - P.b 0) :=
    ((hP.b_smooth.of_le (by simp)).comp contDiff_snd).sub contDiff_const
  have hb_per : Periodic2 (fun z : ℝ × ℝ => P.b z.2 - P.b 0) := fun _ y =>
    ⟨rfl, by simp [torus_b_periodic hP y]⟩
  have hb_sqg : IsSQGVelocity (fun z : ℝ × ℝ => P.b z.2 - P.b 0) (fun z => (torusU P z.2, 0)) := by
    have h1 := isSQGVelocity_sub (hP.b_smooth.continuous.comp continuous_snd) continuous_const
      (torusU_isSQGVelocity hP) (isSQGVelocity_const (P.b 0))
    convert h1 using 1
    · funext z; rfl
    · funext z; ext <;> simp
  have hb_zero : ∀ y : ℝ × ℝ, |y.2| ≤ P.lo → P.b y.2 - P.b 0 = 0 := fun y hy => by
    have h := (Nonlinear.torus_profile_even_and_bounds hP).2.1 y.2 (abs_le.mp hy)
    linarith
  have hfd := (hasFDerivAt_and_trace_vel_zero_of_zero_strip hP.lo_pos
    (lt_trans hP.lo_lt_hi hP.hi_lt_pi) hb_cd hb_per hb_sqg hb_zero).1
  let fU : ℝ × ℝ → ℝ × ℝ := fun z => (torusU P z.2, (0 : ℝ))
  obtain ⟨L0, hL0⟩ : ∃ L0, HasFDerivAt fU L0 ((0 : ℝ), (0 : ℝ)) := ⟨_, hfd⟩
  refine ⟨hL0.differentiableAt, ?_⟩
  have h10 : L0 (1, 0) = (0, 0) := by
    have hcomp := HasFDerivAt.comp (g := fU) (f := fun t : ℝ => (t, (0 : ℝ))) (0 : ℝ) hL0
      ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ)))
    have hline : HasFDerivAt (fU ∘ fun t : ℝ => (t, (0 : ℝ))) (0 : ℝ →L[ℝ] ℝ × ℝ) 0 :=
      hasFDerivAt_const (fU (0, 0)) (0 : ℝ)
    have hEq := hcomp.unique hline
    have h0 : L0 (1, 0) = (0 : ℝ × ℝ) := by
      simpa using congrArg (fun (L : ℝ →L[ℝ] ℝ × ℝ) => L 1) hEq
    exact h0
  have hU_diff : DifferentiableAt ℝ (torusU P) 0 :=
    (HasFDerivAt.comp (g := fU) (f := fun t : ℝ => ((0 : ℝ), t)) (0 : ℝ) hL0
      ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))).fst.differentiableAt
  have h01 : L0 (0, 1) = (deriv (torusU P) 0, 0) := by
    have hcomp := HasFDerivAt.comp (g := fU) (f := fun t : ℝ => ((0 : ℝ), t)) (0 : ℝ) hL0
      ((hasFDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ)))
    have hline : HasFDerivAt (fU ∘ fun t : ℝ => ((0 : ℝ), t))
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (torusU P) 0)).prod (0 : ℝ →L[ℝ] ℝ)) 0 :=
      hU_diff.hasDerivAt.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ))
    have hEq := hcomp.unique hline
    simpa using congrArg (fun (L : ℝ →L[ℝ] ℝ × ℝ) => L 1) hEq
  have hfderiv_eq : fderiv ℝ (fun z : ℝ × ℝ => (torusU P z.2, (0 : ℝ))) 0 = L0 := hL0.fderiv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jac, hfderiv_eq, h10, h01]

/-! ### Section 2: `graphScalarT` uniform gradient & difference-from-`b` gradient bounds -/

/-- Uniform bound on `|deriv (deriv P.b) y|` for a torus profile `P.IsTorus`. -/
lemma torus_b_deriv2_le {P : Profile} (hP : P.IsTorus) {Cφ0 Cφ1 : ℝ}
    (h0 : ∀ y, |P.φ y| ≤ Cφ0) (h1 : ∀ y, |deriv P.φ y| ≤ Cφ1) (y : ℝ) :
    |deriv (deriv P.b) y| ≤ 2 * Cφ0 * Cφ1 := by
  have hC0 : 0 ≤ Cφ0 := (abs_nonneg _).trans (h0 0)
  have hC1 : 0 ≤ Cφ1 := (abs_nonneg _).trans (h1 0)
  -- Reduce by `2π`-periodicity of `deriv P.b` to `y ∈ [-π, π]`!
  have hper' : Function.Periodic (deriv P.b) (2 * π) := fun t => by
    have hcomp := deriv_comp_add_const P.b (2 * π) t
    have hfn : (fun s => P.b (s + 2 * π)) = P.b := funext (torus_b_periodic hP)
    rw [hfn] at hcomp; exact hcomp.symm
  have hper'' : Function.Periodic (deriv (deriv P.b)) (2 * π) := fun t => by
    have hcomp := deriv_comp_add_const (deriv P.b) (2 * π) t
    have hfn : (fun s => deriv P.b (s + 2 * π)) = deriv P.b := funext hper'
    rw [hfn] at hcomp; exact hcomp.symm
  set r : ℝ := toIocMod Real.two_pi_pos (-π) y
  have hr_mem : r ∈ Ioc (-π) π := by
    have := toIocMod_mem_Ioc Real.two_pi_pos (-π) y
    rwa [show -π + 2 * π = π by ring] at this
  have hshift : deriv (deriv P.b) y = deriv (deriv P.b) r := by
    have hk := toIocMod_sub_self Real.two_pi_pos (-π) y
    set k : ℤ := toIocDiv Real.two_pi_pos (-π) y
    rw [zsmul_eq_mul, Int.cast_neg] at hk
    have hy_eq : y = r + (k : ℝ) * (2 * π) := by dsimp only [r] at hk ⊢; linarith
    rw [hy_eq]; exact hper''.int_mul k r
  rw [hshift]
  have hφ_diff : Differentiable ℝ P.φ := hP.φ_smooth.differentiable (by simp)
  by_cases hpos : r ∈ Ioo (0 : ℝ) π
  · have hev : deriv P.b =ᶠ[𝓝 r] fun t => -(P.φ t ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hpos] with t ht
      rw [hP.b_deriv t, Real.sign_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2), one_mul]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t => -(P.φ t ^ 2)) (-(2 * P.φ r * deriv P.φ r)) r := by
      have hsq : HasDerivAt (fun t => P.φ t ^ 2) (2 * P.φ r * deriv P.φ r) r := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hφ_diff r).hasDerivAt.fun_pow 2
      exact hsq.fun_neg
    rw [hd.deriv, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |P.φ r| * |deriv P.φ r| = 2 * (|P.φ r| * |deriv P.φ r|) := by ring
      _ ≤ 2 * (Cφ0 * Cφ1) := mul_le_mul_of_nonneg_left (mul_le_mul (h0 r) (h1 r) (abs_nonneg _) hC0) (by norm_num)
      _ = 2 * Cφ0 * Cφ1 := by ring
  · by_cases hneg : r ∈ Ioo (-π) (0 : ℝ)
    · have hev : deriv P.b =ᶠ[𝓝 r] fun t => P.φ t ^ 2 := by
        filter_upwards [isOpen_Ioo.mem_nhds hneg] with t ht
        have hs : sin t < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr ht.2) (by linarith [ht.1])
          rw [Real.sin_neg] at this; linarith
        rw [hP.b_deriv t, Real.sign_of_neg hs]; ring
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun t => P.φ t ^ 2) (2 * P.φ r * deriv P.φ r) r := by
        simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hφ_diff r).hasDerivAt.fun_pow 2
      rw [hd.deriv, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |P.φ r| * |deriv P.φ r| = 2 * (|P.φ r| * |deriv P.φ r|) := by ring
        _ ≤ 2 * (Cφ0 * Cφ1) := mul_le_mul_of_nonneg_left (mul_le_mul (h0 r) (h1 r) (abs_nonneg _) hC0) (by norm_num)
        _ = 2 * Cφ0 * Cφ1 := by ring
    · -- `r = 0` or `r = π`: `deriv P.b` vanishes identically on an open neighborhood!
      have hr0pi : r = 0 ∨ r = π := by
        rcases lt_trichotomy r 0 with hlt | h0r | hgt
        · exfalso; exact hneg ⟨hr_mem.1, hlt⟩
        · exact Or.inl h0r
        · rcases lt_or_eq_of_le hr_mem.2 with hlt | heq
          · exfalso; exact hpos ⟨hgt, hlt⟩
          · exact Or.inr heq
      have hev0 : deriv P.b =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
        rcases hr0pi with h0r | hpir
        · rw [h0r]
          filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hP.lo_pos) hP.lo_pos] with t ht
          rw [hP.b_deriv t]
          have hφ0 : P.φ t = 0 := by
            rcases le_total 0 t with h0t | h0t
            · exact hP.φ_zero t ⟨h0t, by linarith [ht.2, hP.lo_lt_hi, hP.hi_lt_pi]⟩ (fun h => by linarith [h.1, ht.2])
            · rw [← hP.φ_even t]
              exact hP.φ_zero (-t) ⟨by linarith, by linarith [ht.1, hP.lo_lt_hi, hP.hi_lt_pi]⟩ (fun h => by linarith [h.1, ht.1])
          simp [hφ0]
        · rw [hpir]
          filter_upwards [Ioo_mem_nhds hP.hi_lt_pi (show π < 2 * π - P.hi by linarith [hP.hi_lt_pi])] with t ht
          rw [hP.b_deriv t]
          have hφ0 : P.φ t = 0 := by
            rcases le_total t π with htpi | htpi
            · exact hP.φ_zero t ⟨by linarith [hP.lo_pos, hP.lo_lt_hi, ht.1], htpi⟩ (fun h => by linarith [h.2, ht.1])
            · have hperφ : P.φ t = P.φ (t - 2 * π) := by
                have := hP.φ_periodic (t - 2 * π); rwa [sub_add_cancel] at this
              rw [hperφ, ← hP.φ_even]
              exact hP.φ_zero (-(t - 2 * π)) ⟨by linarith [ht.2, hP.lo_pos, hP.lo_lt_hi], by linarith⟩
                (fun h => by linarith [h.2, ht.2])
          simp [hφ0]
      rw [hev0.deriv_eq, deriv_const, abs_zero]
      positivity

/-- Uniform gradient bound on `graphScalarT P Z` AND on `graphScalarT P Z - P.b` for a small `C¹`
torus graph `Z`. -/
lemma graphScalarT_and_sub_b_fderiv_le {P : Profile} (hP : P.IsTorus)
    {M0 M1 Cφ0 Cφ1 : ℝ} {Z : ℝ × ℝ → ℝ}
    (hSmall : SmallZ P 1 M0 M1 Z) (hper : PerX 1 Z)
    (hM0_lo : M0 < P.lo / 2) (hM0_hi : M0 ≤ (π - P.hi) / 2) (hM1 : M1 ≤ 1 / 2)
    (hφ0 : ∀ y, |P.φ y| ≤ Cφ0) (hφ1 : ∀ y, |deriv P.φ y| ≤ Cφ1) :
    (∀ z : ℝ × ℝ, ‖fderiv ℝ (graphScalarT P Z) z‖ ≤ 4 * Cφ0 ^ 2) ∧
    (∀ z : ℝ × ℝ, ‖fderiv ℝ (fun w => graphScalarT P Z w - P.b w.2) z‖ ≤
      (4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (M0 + M1)) := by
  have hC0 : 0 ≤ Cφ0 := (abs_nonneg _).trans (hφ0 0)
  have hC1 : 0 ≤ Cφ1 := (abs_nonneg _).trans (hφ1 0)
  have hM0_nn : 0 ≤ M0 := hSmall.M0_nonneg
  have hM1_nn : 0 ≤ M1 := hSmall.M1_nonneg
  obtain ⟨hθ_c1, hθ_per⟩ := graphScalarT_c1 hP hSmall hper hM0_hi
  have hb_c1 : ContDiff ℝ 1 (fun w : ℝ × ℝ => P.b w.2) := (hP.b_smooth.of_le (by simp)).comp contDiff_snd
  have hb'_bd : ∀ y : ℝ, |deriv P.b y| ≤ Cφ0 ^ 2 := fun y => by
    rw [hP.b_deriv y, abs_neg, abs_mul, abs_pow]
    have hs : |Real.sign (sin y)| ≤ 1 := by
      rcases lt_trichotomy (sin y) 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    calc |Real.sign (sin y)| * |P.φ y| ^ 2 ≤ 1 * Cφ0 ^ 2 :=
          mul_le_mul hs (pow_le_pow_left₀ (abs_nonneg _) (hφ0 y) 2) (sq_nonneg _) zero_le_one
      _ = Cφ0 ^ 2 := one_mul _
  have hb'_lip : ∀ a b : ℝ, |deriv P.b a - deriv P.b b| ≤ (2 * Cφ0 * Cφ1) * |a - b| := fun a b => by
    have hb2 : ContDiff ℝ ((1 : ℕ∞) + 1) P.b := hP.b_smooth.of_le (by simp)
    have hdiff : Differentiable ℝ (deriv P.b) :=
      ((contDiff_succ_iff_deriv.mp hb2).2.2).differentiable (by simp)
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := deriv P.b) (C := 2 * Cφ0 * Cφ1)
      (fun t _ => hdiff t) (fun t _ => by
        simpa only [Real.norm_eq_abs] using torus_b_deriv2_le hP hφ0 hφ1 t)
      convex_univ (mem_univ b) (mem_univ a)
    simpa only [Real.norm_eq_abs] using h
  have hb'_end : deriv P.b P.lo = 0 ∧ deriv P.b P.hi = 0 ∧ deriv P.b (-P.lo) = 0 ∧ deriv P.b (-P.hi) = 0 := by
    have hφ_lo : P.φ P.lo = 0 :=
      hP.φ_zero P.lo ⟨hP.lo_pos.le, (lt_trans hP.lo_lt_hi hP.hi_lt_pi).le⟩ (fun h => lt_irrefl _ h.1)
    have hφ_hi : P.φ P.hi = 0 :=
      hP.φ_zero P.hi ⟨(lt_trans hP.lo_pos hP.lo_lt_hi).le, hP.hi_lt_pi.le⟩ (fun h => lt_irrefl _ h.2)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hP.b_deriv, hP.φ_even, hφ_lo, hφ_hi]
  -- Helper: `‖L‖ ≤ |L (1, 0)| + |L (0, 1)|` for any `L : ℝ × ℝ →L[ℝ] ℝ`
  have hop_le : ∀ L : (ℝ × ℝ) →L[ℝ] ℝ, ‖L‖ ≤ |L (1, 0)| + |L (0, 1)| := fun L =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
      calc |v.1 * L (1, 0) + v.2 * L (0, 1)|
          ≤ |v.1 * L (1, 0)| + |v.2 * L (0, 1)| := abs_add_le _ _
        _ = |v.1| * |L (1, 0)| + |v.2| * |L (0, 1)| := by rw [abs_mul, abs_mul]
        _ ≤ ‖v‖ * |L (1, 0)| + ‖v‖ * |L (0, 1)| :=
            add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le v) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (norm_snd_le v) (abs_nonneg _))
        _ = (|L (1, 0)| + |L (0, 1)|) * ‖v‖ := by ring
  -- Bounds on `|Z_x|` and `|Z_y|` on `ℝ × P.E`
  have hE_eq : P.E = Icc P.lo P.hi ∪ Icc (-P.hi) (-P.lo) := by
    ext y; simp only [Profile.E, mem_ofPred_eq, mem_union, mem_Icc]
    rcases le_total 0 y with h0 | h0
    · rw [abs_of_nonneg h0]
      exact ⟨fun h => Or.inl h, fun h => h.elim id (fun h' => by linarith [hP.lo_pos])⟩
    · rw [abs_of_nonpos h0]
      exact ⟨fun h => Or.inr ⟨by linarith, by linarith⟩,
        fun h => h.elim (fun h' => by linarith [hP.lo_pos]) (fun h' => ⟨by linarith, by linarith⟩)⟩
  have hE_ud : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, Set.prod_union]
    intro q hq
    rcases hq with hq | hq
    · exact (uniqueDiffOn_strip (a := -P.hi) (b := -P.lo) (by linarith [hP.lo_lt_hi]) q hq).mono subset_union_left
    · exact (uniqueDiffOn_strip (a := P.lo) (b := P.hi) hP.lo_lt_hi q hq).mono subset_union_right
  have hZ_cd1 : ContDiffOn ℝ 1 Z (univ ×ˢ P.E) := by simpa only [Nat.cast_one] using hSmall.bound1.1
  have hZ_fderiv_bd : ∀ q : ℝ × ℝ, q.2 ∈ P.E → ‖fderivWithin ℝ Z (univ ×ˢ P.E) q‖ ≤ M1 := fun q hq => by
    have h1 := hSmall.bound1.2 1 le_rfl q ⟨trivial, hq⟩
    rwa [norm_iteratedFDerivWithin_one Z (hE_ud q ⟨trivial, hq⟩)] at h1
  have htight := SmallZ.toTightGraph_torus hP hSmall
  have hstrict : ∀ (x y₁ y₂ : ℝ), y₁ ∈ P.E → y₂ ∈ P.E → y₁ < y₂ → y₁ + Z (x, y₁) < y₂ + Z (x, y₂) :=
    fun x y₁ y₂ hy₁ hy₂ hlt => by
      by_cases hsame : 0 < y₁ * y₂
      · have hlip := htight.lip_y x y₁ hy₁ y₂ hy₂ hsame
        rw [abs_of_neg (sub_neg.mpr hlt)] at hlip
        linarith [(abs_le.mp hlip).2]
      · have hy1_neg : y₁ ≤ -P.lo := by
          rcases le_total 0 y₁ with h0 | h0
          · exfalso
            have hy1_pos : 0 < y₁ := lt_of_lt_of_le hP.lo_pos (by have := hy₁.1; rwa [abs_of_nonneg h0] at this)
            exact hsame (mul_pos hy1_pos (lt_trans hy1_pos hlt))
          · have := hy₁.1; rw [abs_of_nonpos h0] at this; linarith
        have hy2_pos : P.lo ≤ y₂ := by
          rcases le_total 0 y₂ with h0 | h0
          · have := hy₂.1; rwa [abs_of_nonneg h0] at this
          · exfalso
            have hy2_neg : y₂ < 0 := by have := hy₂.1; rw [abs_of_nonpos h0] at this; linarith [hP.lo_pos]
            exact hsame (mul_pos_of_neg_of_neg (lt_trans hlt hy2_neg) hy2_neg)
        have h1 : Z (x, y₁) ≤ P.lo / 4 := (abs_le.mp (htight.small x y₁ hy₁)).2
        have h2 : -(P.lo / 4) ≤ Z (x, y₂) := (abs_le.mp (htight.small x y₂ hy₂)).1
        linarith [hP.lo_pos]
  have hmono_E : ∀ (x y₁ y₂ : ℝ), y₁ ∈ P.E → y₂ ∈ P.E → y₁ ≤ y₂ → y₁ + Z (x, y₁) ≤ y₂ + Z (x, y₂) :=
    fun x y₁ y₂ hy₁ hy₂ hle => by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact (hstrict x y₁ y₂ hy₁ hy₂ hlt).le
  -- `graphScalarT P Z (x, y + Z (x, y)) = P.b y` for all `x ∈ ℝ` and `y ∈ P.E`!
  have hval_graph : ∀ (x y : ℝ), y ∈ P.E → graphScalarT P Z (x, y + Z (x, y)) = P.b y := fun x y hy => by
    have hZy : |Z (x, y)| ≤ M0 := hSmall.bound0 (x, y) ⟨trivial, hy⟩
    have hy_in : y + Z (x, y) ∈ Ioo (-π) π := by
      have h1 := abs_le.mp hy.2; have h2 := abs_le.mp hZy
      exact ⟨by linarith [hP.hi_lt_pi], by linarith [hP.hi_lt_pi]⟩
    have hmod : toIocMod Real.two_pi_pos (-π) (y + Z (x, y)) = y + Z (x, y) :=
      (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hy_in.1, by linarith [hy_in.2]⟩
    unfold graphScalarT graphScalar
    rw [hmod]
    dsimp only
    have hex : ∃ y' ∈ P.E, y' + Z (x, y') ≤ y + Z (x, y) := ⟨y, hy, le_rfl⟩
    simp only [hex, ↓reduceIte]
    have hsup : sSup {y' | y' ∈ P.E ∧ y' + Z (x, y') ≤ y + Z (x, y)} = y := by
      apply le_antisymm
      · refine csSup_le hex fun y' hy' => ?_
        by_contra hgt; push Not at hgt
        have hlt := hstrict x y y' hy hy'.1 hgt
        linarith [hy'.2]
      · exact le_csSup ⟨P.hi, fun y' hy' => (abs_le.mp hy'.1.2).2⟩ ⟨hy, le_rfl⟩
    rw [hsup]
  -- Reduce any `z` by `2π`-periodicity in `z.2` to `z.2 ∈ Ioc (-π) π` (even `Ioo (-π) π` or `±π`)!
  have hfderiv_per2 : ∀ (g : ℝ × ℝ → ℝ), Periodic2 g → ∀ (z : ℝ × ℝ) (k : ℤ),
      fderiv ℝ g (z.1, z.2 + (k : ℝ) * (2 * π)) = fderiv ℝ g z := fun g hg z k => by
    have hfn : (fun w : ℝ × ℝ => g (w + ((0 : ℝ), (k : ℝ) * (2 * π)))) = g := funext fun w => by
      have hp : Function.Periodic (fun t => g (w.1, t)) (2 * π) := fun t => (hg w.1 t).2
      change g (w.1 + 0, w.2 + (k : ℝ) * (2 * π)) = g (w.1, w.2)
      rw [add_zero]; exact hp.int_mul k w.2
    have hcomp : fderiv ℝ (fun w : ℝ × ℝ => g (w + ((0 : ℝ), (k : ℝ) * (2 * π)))) z =
        fderiv ℝ g (z + ((0 : ℝ), (k : ℝ) * (2 * π))) :=
      fderiv_comp_add_right ((0 : ℝ), (k : ℝ) * (2 * π))
    rw [hfn] at hcomp
    have hpt : z + ((0 : ℝ), (k : ℝ) * (2 * π)) = (z.1, z.2 + (k : ℝ) * (2 * π)) := Prod.ext (add_zero _) rfl
    rw [hpt] at hcomp
    exact hcomp.symm
  have hpoint : ∀ (x Y : ℝ), Y ∈ Icc (-π) π →
      ‖fderiv ℝ (graphScalarT P Z) (x, Y)‖ ≤ 4 * Cφ0 ^ 2 ∧
      ‖fderiv ℝ (fun w => graphScalarT P Z w - P.b w.2) (x, Y)‖ ≤
        (4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (M0 + M1) := fun x Y hY => by
    have hE_lo : P.lo ∈ P.E := ⟨by rw [abs_of_pos hP.lo_pos], by rw [abs_of_pos hP.lo_pos]; exact hP.lo_lt_hi.le⟩
    have hE_hi : P.hi ∈ P.E := ⟨by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
      by rw [abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]⟩
    have hE_nlo : -P.lo ∈ P.E := ⟨by rw [abs_neg, abs_of_pos hP.lo_pos],
      by rw [abs_neg, abs_of_pos hP.lo_pos]; exact hP.lo_lt_hi.le⟩
    have hE_nhi : -P.hi ∈ P.E := ⟨by rw [abs_neg, abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]; exact hP.lo_lt_hi.le,
      by rw [abs_neg, abs_of_pos (lt_trans hP.lo_pos hP.lo_lt_hi)]⟩
    have hcont_y : ∀ I : Set ℝ, I ⊆ P.E → ContinuousOn (fun y => y + Z (x, y)) I := fun I hI =>
      continuousOn_id.add ((hZ_cd1.continuousOn).comp
        (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨trivial, hI hy⟩)
    -- Helper: if `Y = y + Z (x, y)` for `y ∈ I` where `I = Icc P.lo P.hi` or `I = Icc (-P.hi) (-P.lo)`
    have hon_band : ∀ (a₁ a₂ : ℝ), a₁ < a₂ → Icc a₁ a₂ ⊆ P.E →
        ∀ y ∈ Icc a₁ a₂, Y = y + Z (x, y) →
        ‖fderiv ℝ (graphScalarT P Z) (x, Y)‖ ≤ 4 * Cφ0 ^ 2 ∧
        ‖fderiv ℝ (fun w => graphScalarT P Z w - P.b w.2) (x, Y)‖ ≤
          (4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (M0 + M1) := fun a₁ a₂ hlt hIE y hy hYy => by
      set Lθ := fderiv ℝ (graphScalarT P Z) (x, Y)
      have hθ_fd : HasFDerivAt (graphScalarT P Z) Lθ (x, Y) :=
        (hθ_c1.differentiable one_ne_zero (x, Y)).hasFDerivAt
      -- Differentiate `y' ↦ θ (x, y' + Z (x, y')) = P.b y'` within `Icc a₁ a₂` at `y`!
      have hZy_fd : HasFDerivWithinAt (fun t => Z (x, t))
          ((fderivWithin ℝ Z (univ ×ˢ P.E) (x, y)).comp
            ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) (Icc a₁ a₂) y :=
        (hZ_cd1.differentiableOn (by simp) (x, y) ⟨trivial, hIE hy⟩).hasFDerivWithinAt.comp y
          ((hasFDerivWithinAt_const x y (Icc a₁ a₂)).prodMk (hasFDerivWithinAt_id y (Icc a₁ a₂)))
          (fun t ht => ⟨trivial, hIE ht⟩)
      set Zy : ℝ := fderivWithin ℝ Z (univ ×ˢ P.E) (x, y) (0, 1)
      have hZy_abs : |Zy| ≤ M1 := by
        have h1 := (fderivWithin ℝ Z (univ ×ˢ P.E) (x, y)).le_opNorm (0, 1)
        simp only [Real.norm_eq_abs, Prod.norm_def, abs_zero, abs_one, max_eq_right zero_le_one, mul_one] at h1
        exact h1.trans (hZ_fderiv_bd (x, y) (hIE hy))
      have hZy_d : HasDerivWithinAt (fun t => Z (x, t)) Zy (Icc a₁ a₂) y := by
        simpa [Zy] using hZy_fd.hasDerivWithinAt
      have hθ_fd' : HasFDerivAt (graphScalarT P Z) Lθ (x, y + Z (x, y)) := hYy ▸ hθ_fd
      have hcomp_y : HasDerivWithinAt (fun t => graphScalarT P Z (x, t + Z (x, t)))
          (Lθ (0, 1 + Zy)) (Icc a₁ a₂) y := by
        have hmap : HasDerivWithinAt (fun t => (x, t + Z (x, t))) ((0 : ℝ), 1 + Zy) (Icc a₁ a₂) y :=
          (hasDerivWithinAt_const y (Icc a₁ a₂) x).prodMk ((hasDerivWithinAt_id y (Icc a₁ a₂)).add hZy_d)
        have h1 := hθ_fd'.comp_hasDerivWithinAt y hmap
        simpa only [Function.comp_def] using h1
      have hcomp_y_eq : HasDerivWithinAt (fun t => graphScalarT P Z (x, t + Z (x, t))) (deriv P.b y) (Icc a₁ a₂) y :=
        ((hP.b_smooth.differentiable (by simp) y).hasDerivAt.hasDerivWithinAt).congr
          (fun t ht => hval_graph x t (hIE ht)) (hval_graph x y (hIE hy))
      have hLy : Lθ (0, 1) * (1 + Zy) = deriv P.b y := by
        have hu : Lθ (0, 1 + Zy) = deriv P.b y :=
          (hcomp_y.derivWithin (uniqueDiffOn_Icc hlt y hy)).symm.trans
            (hcomp_y_eq.derivWithin (uniqueDiffOn_Icc hlt y hy))
        have hsm : ((0 : ℝ), 1 + Zy) = (1 + Zy) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hsm, map_smul, smul_eq_mul, mul_comm] at hu
        exact hu
      -- Differentiate `x' ↦ θ (x', y + Z (x', y)) = P.b y` at `x`!
      have hZx_fd : HasFDerivWithinAt (fun t => Z (t, y))
          ((fderivWithin ℝ Z ((univ : Set ℝ) ×ˢ P.E) (x, y)).comp
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) (univ : Set ℝ) x := by
        have hmaps : MapsTo (fun t : ℝ => (t, y)) (univ : Set ℝ) ((univ : Set ℝ) ×ˢ P.E) :=
          fun _ _ => ⟨trivial, hIE hy⟩
        exact (hZ_cd1.differentiableOn (by simp) (x, y) ⟨trivial, hIE hy⟩).hasFDerivWithinAt.comp x
          ((hasFDerivWithinAt_id x (univ : Set ℝ)).prodMk (hasFDerivWithinAt_const y x (univ : Set ℝ))) hmaps
      set Zx : ℝ := fderivWithin ℝ Z (univ ×ˢ P.E) (x, y) (1, 0)
      have hZx_abs : |Zx| ≤ M1 := by
        have h1 := (fderivWithin ℝ Z (univ ×ˢ P.E) (x, y)).le_opNorm (1, 0)
        simp only [Real.norm_eq_abs, Prod.norm_def, abs_one, abs_zero, max_eq_left zero_le_one, mul_one] at h1
        exact h1.trans (hZ_fderiv_bd (x, y) (hIE hy))
      have hZx_d : HasDerivAt (fun t => Z (t, y)) Zx x := by
        simpa [Zx] using hZx_fd.hasDerivWithinAt.hasDerivAt Filter.univ_mem
      have hcomp_x : HasDerivAt (fun t => graphScalarT P Z (t, y + Z (t, y)))
          (Lθ (1, Zx)) x := by
        have hmap : HasDerivAt (fun t => (t, y + Z (t, y))) ((1 : ℝ), Zx) x :=
          (hasDerivAt_id x).prodMk (hZx_d.const_add y)
        have h1 := hθ_fd'.comp_hasDerivAt x hmap
        simpa only [Function.comp_def] using h1
      have hcomp_x_eq : HasDerivAt (fun t => graphScalarT P Z (t, y + Z (t, y))) 0 x :=
        (hasDerivAt_const x (P.b y)).congr_of_eventuallyEq (Eventually.of_forall fun t => hval_graph t y (hIE hy))
      have hLx : Lθ (1, 0) + Zx * Lθ (0, 1) = 0 := by
        have hu := hcomp_x.unique hcomp_x_eq
        have hsp : ((1 : ℝ), Zx) = ((1 : ℝ), (0 : ℝ)) + Zx • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hsp, map_add, map_smul, smul_eq_mul] at hu
        exact hu
      have h1Zy : (1 / 2 : ℝ) ≤ 1 + Zy := by linarith [(abs_le.mp hZy_abs).1]
      have h1Zy_pos : 0 < 1 + Zy := by linarith
      have hL01_eq : Lθ (0, 1) = deriv P.b y / (1 + Zy) := eq_div_of_mul_eq h1Zy_pos.ne' hLy
      have hL10_eq : Lθ (1, 0) = -(Zx * Lθ (0, 1)) := by linarith
      have hL01_abs : |Lθ (0, 1)| ≤ 2 * Cφ0 ^ 2 := by
        rw [hL01_eq, abs_div, abs_of_pos h1Zy_pos, div_le_iff₀ h1Zy_pos]
        have := hb'_bd y; nlinarith
      have hL10_abs : |Lθ (1, 0)| ≤ 2 * Cφ0 ^ 2 * M1 := by
        rw [hL10_eq, abs_neg, abs_mul, mul_comm]
        exact mul_le_mul hL01_abs hZx_abs (abs_nonneg _) (by positivity)
      constructor
      · calc ‖Lθ‖ ≤ |Lθ (1, 0)| + |Lθ (0, 1)| := hop_le Lθ
          _ ≤ 2 * Cφ0 ^ 2 * M1 + 2 * Cφ0 ^ 2 := add_le_add hL10_abs hL01_abs
          _ ≤ 4 * Cφ0 ^ 2 := by nlinarith [sq_nonneg Cφ0]
      · -- Now bound `‖fderiv (θ - b) (x, Y)‖`!
        have hb_fd : HasFDerivAt (fun w : ℝ × ℝ => P.b w.2)
            ((deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, Y) := by
          have h1 := ((hP.b_smooth.differentiable (by simp) Y).hasDerivAt.hasFDerivAt).comp (x, Y)
            (hasFDerivAt_snd (𝕜 := ℝ))
          have hL : ContinuousLinearMap.toSpanSingleton ℝ (deriv P.b Y) ∘SL ContinuousLinearMap.snd ℝ ℝ ℝ =
              (deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
            ContinuousLinearMap.ext fun v => by simp [mul_comm]
          rwa [hL] at h1
        have hsub_fd : fderiv ℝ (fun w => graphScalarT P Z w - P.b w.2) (x, Y) =
            Lθ - (deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ := (hθ_fd.sub hb_fd).fderiv
        rw [hsub_fd]
        set D := Lθ - (deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ
        have hD10 : |D (1, 0)| ≤ 2 * Cφ0 ^ 2 * M1 := by
          have : D (1, 0) = Lθ (1, 0) := by simp [D]
          rw [this]; exact hL10_abs
        have hD01 : |D (0, 1)| ≤ 2 * Cφ0 ^ 2 * M1 + 2 * Cφ0 * Cφ1 * M0 := by
          have hD01_eq : D (0, 1) = Lθ (0, 1) - deriv P.b Y := by simp [D]
          rw [hD01_eq]
          have hsp : Lθ (0, 1) - deriv P.b Y =
              -(Lθ (0, 1) * Zy) + (deriv P.b y - deriv P.b Y) := by linarith
          rw [hsp]
          have h1 : |-(Lθ (0, 1) * Zy)| ≤ 2 * Cφ0 ^ 2 * M1 := by
            rw [abs_neg, abs_mul]; exact mul_le_mul hL01_abs hZy_abs (abs_nonneg _) (by positivity)
          have h2 : |deriv P.b y - deriv P.b Y| ≤ 2 * Cφ0 * Cφ1 * M0 := by
            have hdist : |y - Y| ≤ M0 := by
              rw [hYy, show y - (y + Z (x, y)) = -Z (x, y) by ring, abs_neg]
              exact hSmall.bound0 (x, y) ⟨trivial, hIE hy⟩
            exact (hb'_lip y Y).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
          exact (abs_add_le _ _).trans (add_le_add h1 h2)
        calc ‖D‖ ≤ |D (1, 0)| + |D (0, 1)| := hop_le D
          _ ≤ 2 * Cφ0 ^ 2 * M1 + (2 * Cφ0 ^ 2 * M1 + 2 * Cφ0 * Cφ1 * M0) := add_le_add hD10 hD01
          _ ≤ (4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (M0 + M1) := by nlinarith [sq_nonneg Cφ0, mul_nonneg hC0 hC1]
    -- Helper: if `graphScalarT P Z` is locally constant near `(x, Y)`, `fderiv θ = 0`!
    have hloc_const : ∀ (c₀ : ℝ), (graphScalarT P Z =ᶠ[𝓝 (x, Y)] fun _ => c₀) →
        |deriv P.b Y| ≤ 2 * Cφ0 * Cφ1 * M0 →
        ‖fderiv ℝ (graphScalarT P Z) (x, Y)‖ ≤ 4 * Cφ0 ^ 2 ∧
        ‖fderiv ℝ (fun w => graphScalarT P Z w - P.b w.2) (x, Y)‖ ≤
          (4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (M0 + M1) := fun c₀ hev hbY => by
      have hfd0 : fderiv ℝ (graphScalarT P Z) (x, Y) = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply c₀
      have hb_fd : HasFDerivAt (fun w : ℝ × ℝ => P.b w.2)
          ((deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, Y) := by
        have h1 := ((hP.b_smooth.differentiable (by simp) Y).hasDerivAt.hasFDerivAt).comp (x, Y)
          (hasFDerivAt_snd (𝕜 := ℝ))
        have hL : ContinuousLinearMap.toSpanSingleton ℝ (deriv P.b Y) ∘SL ContinuousLinearMap.snd ℝ ℝ ℝ =
            (deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
          ContinuousLinearMap.ext fun v => by simp [mul_comm]
        rwa [hL] at h1
      have hθ_fd : HasFDerivAt (graphScalarT P Z) 0 (x, Y) :=
        hfd0 ▸ (hθ_c1.differentiable one_ne_zero (x, Y)).hasFDerivAt
      have hsub_fd : fderiv ℝ (fun w => graphScalarT P Z w - P.b w.2) (x, Y) =
          -((deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        simpa only [zero_sub] using (hθ_fd.fun_sub hb_fd).fderiv
      constructor
      · rw [hfd0, norm_zero]; positivity
      · rw [hsub_fd, norm_neg]
        have hle : ‖(deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |deriv P.b Y| := by
          calc ‖(deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
              ≤ |((deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 0)| +
                |((deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1)| := hop_le _
            _ = |deriv P.b Y| := by simp
        calc ‖(deriv P.b Y) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
            ≤ |deriv P.b Y| := hle
          _ ≤ 2 * Cφ0 * Cφ1 * M0 := hbY
          _ ≤ (4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (M0 + M1) := by nlinarith [sq_nonneg Cφ0, mul_nonneg hC0 hC1]
    -- Split `Y ∈ [-π, π]` into the 5 regions relative to the two bands!
    by_cases hpos_band : Y ∈ Icc (P.lo + Z (x, P.lo)) (P.hi + Z (x, P.hi))
    · have hsubE : Icc P.lo P.hi ⊆ P.E := fun t ht =>
        ⟨by rw [abs_of_pos (lt_of_lt_of_le hP.lo_pos ht.1)]; exact ht.1,
         by rw [abs_of_pos (lt_of_lt_of_le hP.lo_pos ht.1)]; exact ht.2⟩
      obtain ⟨y, hy, hYy⟩ := intermediate_value_Icc hP.lo_lt_hi.le (hcont_y (Icc P.lo P.hi) hsubE) hpos_band
      exact hon_band P.lo P.hi hP.lo_lt_hi hsubE y hy hYy.symm
    · by_cases hneg_band : Y ∈ Icc (-P.hi + Z (x, -P.hi)) (-P.lo + Z (x, -P.lo))
      · have hsubE : Icc (-P.hi) (-P.lo) ⊆ P.E := fun t ht =>
          ⟨by rw [abs_of_neg (by linarith [ht.2, hP.lo_pos])]; linarith [ht.2],
           by rw [abs_of_neg (by linarith [ht.2, hP.lo_pos])]; linarith [ht.1]⟩
        obtain ⟨y, hy, hYy⟩ := intermediate_value_Icc (by linarith [hP.lo_lt_hi])
          (hcont_y (Icc (-P.hi) (-P.lo)) hsubE) hneg_band
        exact hon_band (-P.hi) (-P.lo) (by linarith [hP.lo_lt_hi]) hsubE y hy hYy.symm
      · -- Outside both bands: locally constant!
        have hlo_lt_hi : P.lo + Z (x, P.lo) < P.hi + Z (x, P.hi) :=
          hstrict x P.lo P.hi hE_lo hE_hi hP.lo_lt_hi
        have hnhi_lt_nlo : -P.hi + Z (x, -P.hi) < -P.lo + Z (x, -P.lo) :=
          hstrict x (-P.hi) (-P.lo) hE_nhi hE_nlo (by linarith [hP.lo_lt_hi])
        have hnlo_lt_lo : -P.lo + Z (x, -P.lo) < P.lo + Z (x, P.lo) :=
          hstrict x (-P.lo) P.lo hE_nlo hE_lo (by linarith [hP.lo_pos])
        -- Three open gaps: middle `(-lo+Z, lo+Z)`, top `(hi+Z, π]`, bottom `[-π, -hi+Z)`!
        by_cases hmid : -P.lo + Z (x, -P.lo) < Y ∧ Y < P.lo + Z (x, P.lo)
        · -- Middle gap: locally constant `= P.b 0`!
          have hZcont_lo : Continuous (fun t => Z (t, P.lo)) :=
            (hZ_cd1.continuousOn).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hE_lo⟩
          have hZcont_nlo : Continuous (fun t => Z (t, -P.lo)) :=
            (hZ_cd1.continuousOn).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hE_nlo⟩
          have hopen : IsOpen {w : ℝ × ℝ | -P.lo + Z (w.1, -P.lo) < w.2 ∧ w.2 < P.lo + Z (w.1, P.lo) ∧ -π < w.2 ∧ w.2 < π} := by
            refine (isOpen_lt (continuous_const.add (hZcont_nlo.comp continuous_fst)) continuous_snd).inter
              ((isOpen_lt continuous_snd (continuous_const.add (hZcont_lo.comp continuous_fst))).inter
                ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
          have hmem : (x, Y) ∈ {w : ℝ × ℝ | -P.lo + Z (w.1, -P.lo) < w.2 ∧ w.2 < P.lo + Z (w.1, P.lo) ∧ -π < w.2 ∧ w.2 < π} := by
            have h1 := abs_le.mp (hSmall.bound0 (x, -P.lo) ⟨trivial, hE_nlo⟩)
            have h2 := abs_le.mp (hSmall.bound0 (x, P.lo) ⟨trivial, hE_lo⟩)
            exact ⟨hmid.1, hmid.2, by linarith [hP.lo_lt_hi, hP.hi_lt_pi], by linarith [hP.lo_lt_hi, hP.hi_lt_pi]⟩
          have hev : graphScalarT P Z =ᶠ[𝓝 (x, Y)] fun _ => P.b 0 := by
            filter_upwards [hopen.mem_nhds hmem] with w hw
            have hmod : toIocMod Real.two_pi_pos (-π) w.2 = w.2 :=
              (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hw.2.2.1, by linarith [hw.2.2.2]⟩
            unfold graphScalarT graphScalar
            rw [hmod]; dsimp only
            have hex : ∃ y' ∈ P.E, y' + Z (w.1, y') ≤ w.2 := ⟨-P.lo, hE_nlo, hw.1.le⟩
            simp only [hex, ↓reduceIte]
            have hsup : sSup {y' | y' ∈ P.E ∧ y' + Z (w.1, y') ≤ w.2} = -P.lo := by
              apply le_antisymm
              · refine csSup_le hex fun y' hy' => ?_
                by_contra hgt; push Not at hgt
                have hy'_ge : P.lo ≤ y' := by
                  rcases le_total 0 y' with h0 | h0
                  · have := hy'.1.1; rwa [abs_of_nonneg h0] at this
                  · have := hy'.1.1; rw [abs_of_nonpos h0] at this; linarith
                have hle := hmono_E w.1 P.lo y' hE_lo hy'.1 hy'_ge
                linarith [hw.2.1, hy'.2]
              · exact le_csSup ⟨P.hi, fun y' hy' => (abs_le.mp hy'.1.2).2⟩ ⟨hE_nlo, hw.1.le⟩
            rw [hsup]
            exact (Nonlinear.torus_profile_even_and_bounds hP).2.1 (-P.lo) ⟨le_rfl, by linarith [hP.lo_pos]⟩
          have hbY : |deriv P.b Y| ≤ 2 * Cφ0 * Cφ1 * M0 := by
            by_cases hYlo : |Y| ≤ P.lo
            · have h0 : deriv P.b Y = 0 := by
                rw [hP.b_deriv Y]
                have hφ0' : P.φ Y = 0 := by
                  rcases le_total 0 Y with h0 | h0
                  · exact hP.φ_zero Y ⟨h0, by linarith [abs_le.mp hYlo, hP.lo_lt_hi, hP.hi_lt_pi]⟩
                      (fun h => by linarith [h.1, (abs_le.mp hYlo).2])
                  · rw [← hP.φ_even Y]
                    exact hP.φ_zero (-Y) ⟨by linarith, by linarith [abs_le.mp hYlo, hP.lo_lt_hi, hP.hi_lt_pi]⟩
                      (fun h => by linarith [h.1, (abs_le.mp hYlo).1])
                simp [hφ0']
              rw [h0, abs_zero]; positivity
            · push Not at hYlo
              rcases le_total 0 Y with h0 | h0
              · rw [abs_of_nonneg h0] at hYlo
                have hdist : |Y - P.lo| ≤ M0 := by
                  have hZlo := (abs_le.mp (hSmall.bound0 (x, P.lo) ⟨trivial, hE_lo⟩)).2
                  rw [abs_of_pos (by linarith)]; linarith [hmid.2]
                have hd0 : deriv P.b P.lo = 0 := hb'_end.1
                rw [← sub_zero (deriv P.b Y), ← hd0]
                exact (hb'_lip Y P.lo).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
              · rw [abs_of_nonpos h0] at hYlo
                have hdist : |Y - (-P.lo)| ≤ M0 := by
                  have hZnlo := (abs_le.mp (hSmall.bound0 (x, -P.lo) ⟨trivial, hE_nlo⟩)).1
                  rw [abs_of_neg (by linarith)]; linarith [hmid.1]
                have hd0 : deriv P.b (-P.lo) = 0 := hb'_end.2.2.1
                rw [← sub_zero (deriv P.b Y), ← hd0]
                exact (hb'_lip Y (-P.lo)).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
          exact hloc_const (P.b 0) hev hbY
        · -- Outer region: `Y > P.hi + Z(x, P.hi)` or `Y < -P.hi + Z(x, -P.hi)` → locally constant `= P.b π`!
          have houter : P.hi + Z (x, P.hi) < Y ∨ Y < -P.hi + Z (x, -P.hi) := by
            simp only [mem_Icc, not_and_or, not_le] at hpos_band hneg_band
            push Not at hmid
            rcases hpos_band with h1 | h1
            · rcases hneg_band with h2 | h2
              · exact Or.inr h2
              · exfalso; exact not_lt.mpr (hmid h2) h1
            · exact Or.inl h1
          have hZcont_hi : Continuous (fun t => Z (t, P.hi)) :=
            (hZ_cd1.continuousOn).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hE_hi⟩
          have hZcont_nhi : Continuous (fun t => Z (t, -P.hi)) :=
            (hZ_cd1.continuousOn).comp_continuous (continuous_id.prodMk continuous_const) fun _ => ⟨trivial, hE_nhi⟩
          -- Use `toIocMod` neighborhood: `|toIocMod (2π) (-π) w.2|` stays above `P.hi + Z(w.1, P.hi)` or below `-P.hi + Z(w.1, -P.hi)`!
          have hev : graphScalarT P Z =ᶠ[𝓝 (x, Y)] fun _ => P.b π := by
            -- Choose a tiny `δ > 0` such that on `ball (x, Y) δ`, `graphScalarT P Z w = P.b π`!
            have hε_gap : ∃ δ > 0, ∀ w : ℝ × ℝ, ‖w - (x, Y)‖ < δ →
                (P.hi + Z (w.1, P.hi) < toIocMod Real.two_pi_pos (-π) w.2 ∨
                  toIocMod Real.two_pi_pos (-π) w.2 < -P.hi + Z (w.1, -P.hi)) := by
              have hhi_lt : P.hi + Z (x, P.hi) < π := by
                have := (abs_le.mp (hSmall.bound0 (x, P.hi) ⟨trivial, hE_hi⟩)).2
                linarith [hP.hi_lt_pi]
              have hnhi_gt : -π < -P.hi + Z (x, -P.hi) := by
                have := (abs_le.mp (hSmall.bound0 (x, -P.hi) ⟨trivial, hE_nhi⟩)).1
                linarith [hP.hi_lt_pi]
              rcases houter with htop | hbot
              · set g : ℝ := min (Y - (P.hi + Z (x, P.hi))) (π - (P.hi + Z (x, P.hi)))
                have hg_pos : 0 < g := lt_min (by linarith) (by linarith)
                have hgap_bot : 0 < (-P.hi + Z (x, -P.hi)) - (-π) := by linarith
                set g2 : ℝ := min (g / 3) (((-P.hi + Z (x, -P.hi)) - (-π)) / 3)
                have hg2 : 0 < g2 := lt_min (by positivity) (by positivity)
                obtain ⟨δ1, hδ1, hc1⟩ := Metric.continuous_iff.mp hZcont_hi x g2 hg2
                obtain ⟨δ2, hδ2, hc2⟩ := Metric.continuous_iff.mp hZcont_nhi x g2 hg2
                refine ⟨min g2 (min δ1 δ2), lt_min hg2 (lt_min hδ1 hδ2), fun w hw => ?_⟩
                have hw1 : |w.1 - x| < min δ1 δ2 :=
                  lt_of_le_of_lt (norm_fst_le (w - (x, Y))) (lt_of_lt_of_le hw (min_le_right _ _))
                have hw2 : |w.2 - Y| < g2 :=
                  lt_of_le_of_lt (norm_snd_le (w - (x, Y))) (lt_of_lt_of_le hw (min_le_left _ _))
                have hZ1 : |Z (w.1, P.hi) - Z (x, P.hi)| < g2 :=
                  hc1 w.1 (lt_of_lt_of_le hw1 (min_le_left _ _))
                have hZ2 : |Z (w.1, -P.hi) - Z (x, -P.hi)| < g2 :=
                  hc2 w.1 (lt_of_lt_of_le hw1 (min_le_right _ _))
                by_cases hw_pi : w.2 ≤ π
                · left
                  have hw_ioc : w.2 ∈ Ioc (-π) (-π + 2 * π) := ⟨by
                    have := (abs_lt.mp hw2).1
                    have hg_le : g ≤ Y - (P.hi + Z (x, P.hi)) := min_le_left _ _
                    have hg2_le : g2 ≤ g / 3 := min_le_left _ _
                    linarith [hnhi_gt, hnhi_lt_nlo, hnlo_lt_lo, hlo_lt_hi],
                    by linarith⟩
                  rw [(toIocMod_eq_self Real.two_pi_pos).mpr hw_ioc]
                  have := (abs_lt.mp hw2).1; have := (abs_lt.mp hZ1).2
                  have hg_le : g ≤ Y - (P.hi + Z (x, P.hi)) := min_le_left _ _
                  have hg2_le : g2 ≤ g / 3 := min_le_left _ _
                  linarith
                · right
                  push Not at hw_pi
                  have hw_shift : w.2 - 2 * π ∈ Ioc (-π) (-π + 2 * π) := by
                    have := (abs_lt.mp hw2).2; have hg2_le : g2 ≤ ((-P.hi + Z (x, -P.hi)) - (-π)) / 3 := min_le_right _ _
                    exact ⟨by linarith, by linarith [hY.2, hP.hi_lt_pi, hnhi_gt]⟩
                  have hmod : toIocMod Real.two_pi_pos (-π) w.2 = w.2 - 2 * π := by
                    have hrew : w.2 = (w.2 - 2 * π) + (1 : ℤ) • (2 * π) := by simp
                    conv_lhs => rw [hrew]
                    rw [toIocMod_add_zsmul]
                    exact (toIocMod_eq_self Real.two_pi_pos).mpr hw_shift
                  rw [hmod]
                  have := (abs_lt.mp hw2).2; have := (abs_lt.mp hZ2).1
                  have hg2_le : g2 ≤ ((-P.hi + Z (x, -P.hi)) - (-π)) / 3 := min_le_right _ _
                  linarith [hY.2]
              · set g : ℝ := min ((-P.hi + Z (x, -P.hi)) - Y) ((-P.hi + Z (x, -P.hi)) - (-π))
                have hg_pos : 0 < g := lt_min (by linarith) (by linarith)
                set g2 : ℝ := min (g / 3) ((π - (P.hi + Z (x, P.hi))) / 3)
                have hg2 : 0 < g2 := lt_min (by positivity) (by positivity)
                obtain ⟨δ1, hδ1, hc1⟩ := Metric.continuous_iff.mp hZcont_hi x g2 hg2
                obtain ⟨δ2, hδ2, hc2⟩ := Metric.continuous_iff.mp hZcont_nhi x g2 hg2
                refine ⟨min g2 (min δ1 δ2), lt_min hg2 (lt_min hδ1 hδ2), fun w hw => ?_⟩
                have hw1 : |w.1 - x| < min δ1 δ2 :=
                  lt_of_le_of_lt (norm_fst_le (w - (x, Y))) (lt_of_lt_of_le hw (min_le_right _ _))
                have hw2 : |w.2 - Y| < g2 :=
                  lt_of_le_of_lt (norm_snd_le (w - (x, Y))) (lt_of_lt_of_le hw (min_le_left _ _))
                have hZ1 : |Z (w.1, P.hi) - Z (x, P.hi)| < g2 :=
                  hc1 w.1 (lt_of_lt_of_le hw1 (min_le_left _ _))
                have hZ2 : |Z (w.1, -P.hi) - Z (x, -P.hi)| < g2 :=
                  hc2 w.1 (lt_of_lt_of_le hw1 (min_le_right _ _))
                by_cases hw_npi : -π < w.2
                · right
                  have hw_ioc : w.2 ∈ Ioc (-π) (-π + 2 * π) := ⟨hw_npi, by
                    have := (abs_lt.mp hw2).2; have hg2_le : g2 ≤ g / 3 := min_le_left _ _
                    have hg_le : g ≤ (-P.hi + Z (x, -P.hi)) - Y := min_le_left _ _
                    linarith [hP.lo_pos, hP.lo_lt_hi, hnhi_gt, hhi_lt, hP.hi_lt_pi]⟩
                  rw [(toIocMod_eq_self Real.two_pi_pos).mpr hw_ioc]
                  have := (abs_lt.mp hw2).2; have := (abs_lt.mp hZ2).1
                  have hg_le : g ≤ (-P.hi + Z (x, -P.hi)) - Y := min_le_left _ _
                  have hg2_le : g2 ≤ g / 3 := min_le_left _ _
                  linarith
                · left
                  push Not at hw_npi
                  have hw_shift : w.2 + 2 * π ∈ Ioc (-π) (-π + 2 * π) := by
                    have := (abs_lt.mp hw2).1; have hg2_le : g2 ≤ (π - (P.hi + Z (x, P.hi))) / 3 := min_le_right _ _
                    exact ⟨by linarith [hY.1, hP.hi_lt_pi, hhi_lt], by linarith⟩
                  have hmod : toIocMod Real.two_pi_pos (-π) w.2 = w.2 + 2 * π := by
                    have hrew : w.2 = (w.2 + 2 * π) + (-1 : ℤ) • (2 * π) := by simp
                    conv_lhs => rw [hrew]
                    rw [toIocMod_add_zsmul]
                    exact (toIocMod_eq_self Real.two_pi_pos).mpr hw_shift
                  rw [hmod]
                  have := (abs_lt.mp hw2).1; have := (abs_lt.mp hZ1).2
                  have hg2_le : g2 ≤ (π - (P.hi + Z (x, P.hi))) / 3 := min_le_right _ _
                  linarith [hY.1]
            obtain ⟨δ, hδ, hgap⟩ := hε_gap
            filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hδ)] with w hw
            have hgw := hgap w (by simpa [dist_eq_norm] using hw)
            unfold graphScalarT graphScalar
            dsimp only
            rcases hgw with htop' | hbot'
            · have hex : ∃ y' ∈ P.E, y' + Z (w.1, y') ≤ toIocMod Real.two_pi_pos (-π) w.2 :=
                ⟨P.hi, hE_hi, htop'.le⟩
              simp only [hex, ↓reduceIte]
              have hsup : sSup {y' | y' ∈ P.E ∧ y' + Z (w.1, y') ≤ toIocMod Real.two_pi_pos (-π) w.2} = P.hi :=
                le_antisymm (csSup_le hex fun y' hy' => (abs_le.mp hy'.1.2).2)
                  (le_csSup ⟨P.hi, fun y' hy' => (abs_le.mp hy'.1.2).2⟩ ⟨hE_hi, htop'.le⟩)
              rw [hsup]
              exact torus_b_eq_pi_on_Icc hP ⟨le_rfl, hP.hi_lt_pi.le⟩
            · have hnot : ¬∃ y' ∈ P.E, y' + Z (w.1, y') ≤ toIocMod Real.two_pi_pos (-π) w.2 := by
                rintro ⟨y', hy', hle⟩
                have hy'_ge : -P.hi ≤ y' := (abs_le.mp hy'.2).1
                have hm := hmono_E w.1 (-P.hi) y' hE_nhi hy' hy'_ge
                linarith
              simp only [hnot, ↓reduceIte]
              exact torus_b_eq_pi_on_Icc hP ⟨le_rfl, hP.hi_lt_pi.le⟩
          have hbY : |deriv P.b Y| ≤ 2 * Cφ0 * Cφ1 * M0 := by
            by_cases hYhi : P.hi ≤ |Y|
            · have h0 : deriv P.b Y = 0 := by
                rw [hP.b_deriv Y]
                have hφ0' : P.φ Y = 0 := by
                  rcases le_total 0 Y with h0 | h0
                  · rw [abs_of_nonneg h0] at hYhi
                    exact hP.φ_zero Y ⟨h0, hY.2⟩ (fun h => by linarith [h.2])
                  · rw [abs_of_nonpos h0] at hYhi; rw [← hP.φ_even Y]
                    exact hP.φ_zero (-Y) ⟨by linarith, by linarith [hY.1]⟩ (fun h => by linarith [h.2])
                simp [hφ0']
              rw [h0, abs_zero]; positivity
            · push Not at hYhi
              rcases houter with htop | hbot
              · have hdist : |Y - P.hi| ≤ M0 := by
                  have hZhi := (abs_le.mp (hSmall.bound0 (x, P.hi) ⟨trivial, hE_hi⟩)).1
                  have hYlt : Y < P.hi := lt_of_le_of_lt (le_abs_self Y) hYhi
                  rw [abs_of_neg (by linarith)]; linarith
                have hd0 : deriv P.b P.hi = 0 := hb'_end.2.1
                rw [← sub_zero (deriv P.b Y), ← hd0]
                exact (hb'_lip Y P.hi).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
              · have hdist : |Y - (-P.hi)| ≤ M0 := by
                  have hZnhi := (abs_le.mp (hSmall.bound0 (x, -P.hi) ⟨trivial, hE_nhi⟩)).2
                  have hYgt : -P.hi < Y := by have := (abs_lt.mp hYhi).1; linarith
                  rw [abs_of_pos (by linarith)]; linarith
                have hd0 : deriv P.b (-P.hi) = 0 := hb'_end.2.2.2
                rw [← sub_zero (deriv P.b Y), ← hd0]
                exact (hb'_lip Y (-P.hi)).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
          exact hloc_const (P.b π) hev hbY
  -- Extend from `Y ∈ [-π, π]` to all `z : ℝ × ℝ` via `2π`-periodicity!
  have hper_sub : Periodic2 (fun w => graphScalarT P Z w - P.b w.2) := fun x y =>
    ⟨by simp [(hθ_per x y).1], by simp [(hθ_per x y).2, torus_b_periodic hP y]⟩
  constructor <;> intro z
  · set r := toIocMod Real.two_pi_pos (-π) z.2
    have hr_mem : r ∈ Icc (-π) π := by
      have := toIocMod_mem_Ioc Real.two_pi_pos (-π) z.2
      exact ⟨this.1.le, by linarith [this.2]⟩
    have hk := toIocMod_sub_self Real.two_pi_pos (-π) z.2
    set k : ℤ := toIocDiv Real.two_pi_pos (-π) z.2
    rw [zsmul_eq_mul, Int.cast_neg] at hk
    have hz_eq : z = (z.1, r + (k : ℝ) * (2 * π)) := Prod.ext rfl (by dsimp only [r] at hk ⊢; linarith)
    rw [hz_eq, hfderiv_per2 _ hθ_per (z.1, r) k]
    exact (hpoint z.1 r hr_mem).1
  · set r := toIocMod Real.two_pi_pos (-π) z.2
    have hr_mem : r ∈ Icc (-π) π := by
      have := toIocMod_mem_Ioc Real.two_pi_pos (-π) z.2
      exact ⟨this.1.le, by linarith [this.2]⟩
    have hk := toIocMod_sub_self Real.two_pi_pos (-π) z.2
    set k : ℤ := toIocDiv Real.two_pi_pos (-π) z.2
    rw [zsmul_eq_mul, Int.cast_neg] at hk
    have hz_eq : z = (z.1, r + (k : ℝ) * (2 * π)) := Prod.ext rfl (by dsimp only [r] at hk ⊢; linarith)
    rw [hz_eq, hfderiv_per2 _ hper_sub (z.1, r) k]
    exact (hpoint z.1 r hr_mem).2

/-! ### Section 3: Exact torus plateau velocity, Jacobian stability, and `(e:saddlesign)` -/

set_option maxHeartbeats 600000 in
/-- For a torus profile `P.IsTorus` with `P.lo = a`, `P.hi = π - a` (`0 < a < π / 4`),
and a small `C¹` `PerX 1` graph `Z` (`|Z| ≤ M0 ≤ a / 4`), the velocity difference
`u(x) - (torusU P x.2, 0)` on `|x.2| ≤ a / 2` and its Jacobian at `0` are given by smooth
integrals over `[-π, π] × P.E`. -/
lemma torus_graph_plateau_and_jac {a : ℝ} (ha : 0 < a) (ha' : a < π / 4) :
    ∃ (C_drift C_jac : ℝ), 0 < C_drift ∧ 0 < C_jac ∧
      ∀ (P : Profile), P.IsTorus → P.lo = a → P.hi = π - a →
        ∀ (Cφ0 : ℝ), 0 ≤ Cφ0 → (∀ y, |P.φ y| ≤ Cφ0) →
        -- 1. Vertical velocity on `|x.2| ≤ a / 4`
        (∀ (Z : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) (M0 M1 : ℝ),
          SmallZ P 1 M0 M1 Z → PerX 1 Z → M0 ≤ a / 8 →
          IsSQGVelocity (graphScalarT P Z) u →
          (∀ x : ℝ × ℝ, |x.2| ≤ a / 4 → |(u x).2| ≤ C_drift * Cφ0 ^ 2 * M0) ∧
          (jac u 0).trace = 0 ∧
          |jac u 0 0 1 - deriv (torusU P) 0| ≤ C_jac * Cφ0 ^ 2 * M0 ∧
          |jac u 0 0 0| ≤ C_jac * Cφ0 ^ 2 * M0) ∧
        -- 2. Stability of `jac u 0` in `sup_{P.E} |Z - Z'|`
        (∀ (Z Z' : ℝ × ℝ → ℝ) (u u' : ℝ × ℝ → ℝ × ℝ) (M0 M1 δ : ℝ),
          SmallZ P 1 M0 M1 Z → PerX 1 Z → M0 ≤ a / 8 → IsSQGVelocity (graphScalarT P Z) u →
          SmallZ P 1 M0 M1 Z' → PerX 1 Z' → IsSQGVelocity (graphScalarT P Z') u' →
          0 ≤ δ → (∀ q : ℝ × ℝ, q.2 ∈ P.E → |Z q - Z' q| ≤ δ) →
          frob (jac u 0 - jac u' 0) ≤ C_jac * Cφ0 ^ 2 * δ) ∧
        -- 3. Explicit `(1, 0)`-entry expansion against any smooth `F(x, y)` supported on `P.E`
        (∀ (Z : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) (M0 M1 : ℝ),
          SmallZ P 1 M0 M1 Z → PerX 1 Z → M0 ≤ a / 8 → IsSQGVelocity (graphScalarT P Z) u →
          ∀ (Zref : ℝ × ℝ → ℝ) (δ : ℝ), 0 ≤ δ →
          (∀ q : ℝ × ℝ, q.2 ∈ P.E → |Z q - Zref q| ≤ δ) →
          ContinuousOn Zref (univ ×ˢ P.E) →
          |jac u 0 1 0 - ∫ x' in (-π)..π, ∫ y in P.E,
              P.p y * Zref (x', y) * (fderiv ℝ velKernel (-x', -y) (1, 0)).2| ≤
            C_jac * Cφ0 ^ 2 * (δ + M0 ^ 2)) := by
  -- Compact set `K0` in `offLattice` containing `(x₁ - w₁, x₂ - σ)` for `|x₂| ≤ a / 2`, `|σ| ∈ [3a/4, π - 3a/4]`!
  -- Actually `x₁ - w₁ ∈ [-2π, 2π]`? By `2π`-periodicity of `velKernel`, reduce `x₁ - w₁` via `toIocMod` — even simpler:
  -- on `cell` (`|w₁| ≤ π, |w₂| ≤ π`), for `x₁ = 0` or general `x₁` we use `velKernel_periodic`!
  -- For `velKernel` on `{w | |w.2| ∈ [a/4, 2π - a/4]}`, `w ∈ offLattice` ALWAYS (independent of `w.1`!)!
  set Strip : Set (ℝ × ℝ) := Icc (-π) π ×ˢ (Icc (a / 4) (2 * π - a / 4) ∪ Icc (-(2 * π - a / 4)) (-a / 4))
  have hStrip_comp : IsCompact Strip :=
    isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
  have hStrip_off : ∀ w ∈ Strip, w ∈ offLattice := fun w hw => by
    refine offLattice_of_snd_bounds (r := a / 4) (by positivity) ?_ ?_
    · rcases hw.2 with h | h
      · rw [abs_of_pos (by linarith [h.1])]; exact h.1
      · rw [abs_of_neg (by linarith [h.2])]; linarith [h.2]
    · rcases hw.2 with h | h
      · rw [abs_of_pos (by linarith [h.1])]; linarith [h.2]
      · rw [abs_of_neg (by linarith [h.2])]; linarith [h.1]
  have hk_cd : ContDiffOn ℝ ∞ velKernel offLattice := velKernel_contDiffOn
  have hopen_off : IsOpen offLattice := isOpen_offLattice
  obtain ⟨Mk0_raw, hMk0_raw⟩ := hStrip_comp.exists_bound_of_continuousOn (hk_cd.continuousOn.mono hStrip_off)
  obtain ⟨Mk1_raw, hMk1_raw⟩ := hStrip_comp.exists_bound_of_continuousOn
    ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).mono hStrip_off)
  have hk2_cont : ContinuousOn (iteratedFDeriv ℝ 2 velKernel) Strip := fun w hw =>
    ((hk_cd.contDiffAt (hopen_off.mem_nhds (hStrip_off w hw))).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨Mk2_raw, hMk2_raw⟩ := hStrip_comp.exists_bound_of_continuousOn hk2_cont
  set Mk0 : ℝ := max Mk0_raw 1
  set Mk1 : ℝ := max Mk1_raw 1
  set Mk2 : ℝ := max Mk2_raw 1
  have hMk0_pos : 0 < Mk0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMk1_pos : 0 < Mk1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMk2_pos : 0 < Mk2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Extend `Mk0, Mk1, Mk2` to ALL `w.1 ∈ ℝ` by `2π`-periodicity of `velKernel` in `w.1`!
  have hk_per1 : ∀ (x y : ℝ), velKernel (x + 2 * π, y) = velKernel (x, y) := fun x y => (velKernel_periodic x y).1
  have hk_all : ∀ w : ℝ × ℝ, a / 4 ≤ |w.2| → |w.2| ≤ 2 * π - a / 4 →
      ‖velKernel w‖ ≤ Mk0 ∧ ‖fderiv ℝ velKernel w‖ ≤ Mk1 ∧ ‖iteratedFDeriv ℝ 2 velKernel w‖ ≤ Mk2 := fun w hlo hhi => by
    set r1 := toIocMod Real.two_pi_pos (-π) w.1
    have hr1 : r1 ∈ Icc (-π) π := by
      have := toIocMod_mem_Ioc Real.two_pi_pos (-π) w.1
      exact ⟨this.1.le, by linarith [this.2]⟩
    have hmem : (r1, w.2) ∈ Strip := by
      refine ⟨hr1, ?_⟩
      rcases le_total 0 w.2 with h0 | h0
      · left; rw [abs_of_nonneg h0] at hlo hhi; exact ⟨hlo, hhi⟩
      · right; rw [abs_of_nonpos h0] at hlo hhi; exact ⟨by linarith, by linarith⟩
    have hk_shift : ∀ (k : ℤ), (fun z : ℝ × ℝ => velKernel (z + ((k : ℝ) * (2 * π), (0 : ℝ)))) = velKernel := fun k =>
      funext fun z => by
        have hp : Function.Periodic (fun t => velKernel (t, z.2)) (2 * π) := fun t => hk_per1 t z.2
        change velKernel (z.1 + (k : ℝ) * (2 * π), z.2 + 0) = velKernel (z.1, z.2)
        rw [add_zero]
        exact hp.int_mul k z.1
    have hdiv := toIocMod_sub_self Real.two_pi_pos (-π) w.1
    set k : ℤ := toIocDiv Real.two_pi_pos (-π) w.1
    rw [zsmul_eq_mul, Int.cast_neg] at hdiv
    have hw_eq : w = (r1, w.2) + ((k : ℝ) * (2 * π), (0 : ℝ)) := by
      ext <;> simp [r1]; linarith
    have heq0 : velKernel w = velKernel (r1, w.2) := by
      conv_lhs => rw [hw_eq]
      exact congrFun (hk_shift k) (r1, w.2)
    have heq1 : fderiv ℝ velKernel w = fderiv ℝ velKernel (r1, w.2) := by
      have hc : fderiv ℝ (fun z : ℝ × ℝ => velKernel (z + ((k : ℝ) * (2 * π), (0 : ℝ)))) (r1, w.2) =
          fderiv ℝ velKernel ((r1, w.2) + ((k : ℝ) * (2 * π), (0 : ℝ))) :=
        fderiv_comp_add_right ((k : ℝ) * (2 * π), (0 : ℝ))
      rw [hk_shift k] at hc; conv_lhs => rw [hw_eq]
      exact hc.symm
    have heq2 : iteratedFDeriv ℝ 2 velKernel w = iteratedFDeriv ℝ 2 velKernel (r1, w.2) := by
      have hc : iteratedFDeriv ℝ 2 (fun z : ℝ × ℝ => velKernel (z + ((k : ℝ) * (2 * π), (0 : ℝ)))) (r1, w.2) =
          iteratedFDeriv ℝ 2 velKernel ((r1, w.2) + ((k : ℝ) * (2 * π), (0 : ℝ))) :=
        iteratedFDeriv_comp_add_right 2 ((k : ℝ) * (2 * π), (0 : ℝ)) (r1, w.2)
      rw [hk_shift k] at hc; conv_lhs => rw [hw_eq]
      exact hc.symm
    rw [heq0, heq1, heq2]
    exact ⟨(hMk0_raw _ hmem).trans (le_max_left _ _),
      (hMk1_raw _ hmem).trans (le_max_left _ _),
      (hMk2_raw _ hmem).trans (le_max_left _ _)⟩
  -- Define uniform constants `C_drift` and `C_jac`!
  set volE_max : ℝ := 2 * π
  set C_drift : ℝ := (2 * π) * volE_max * Mk0 + 1
  set C_jac : ℝ := 4 * (2 * π) * volE_max * (Mk1 + Mk2) + 1
  refine ⟨C_drift, C_jac, by positivity, by positivity, fun P hP hlo hhi Cφ0 hCφ0 hφ0 => ?_⟩
  have hvolE : volume.real P.E ≤ volE_max := by
    have hsub : P.E ⊆ Icc (-π) π := fun y hy => abs_le.mp (hy.2.trans hP.hi_lt_pi.le)
    have hvolI : volume.real (Icc (-π) π) = 2 * π := by
      rw [Measure.real, Real.volume_Icc, show π - -π = 2 * π by ring, ENNReal.toReal_ofReal (by positivity)]
    dsimp only [volE_max]; rw [← hvolI]; exact measureReal_mono hsub (isCompact_Icc.measure_lt_top.ne)
  have hp_bd : ∀ y : ℝ, |P.p y| ≤ Cφ0 ^ 2 := fun y => by
    unfold Profile.p; rw [abs_mul, abs_pow]
    have hs : |Real.sign y| ≤ 1 := by
      rcases lt_trichotomy y 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    calc |Real.sign y| * |P.φ y| ^ 2 ≤ 1 * Cφ0 ^ 2 :=
          mul_le_mul hs (pow_le_pow_left₀ (abs_nonneg _) (hφ0 y) 2) (sq_nonneg _) zero_le_one
      _ = Cφ0 ^ 2 := one_mul _
  -- Helper: setup for any small graph `Z` with `IsSQGVelocity (graphScalarT P Z) u`
  have hsetup : ∀ (Z : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) (M0 M1 : ℝ),
      SmallZ P 1 M0 M1 Z → PerX 1 Z → M0 ≤ a / 8 → IsSQGVelocity (graphScalarT P Z) u →
      ContDiff ℝ 1 (fun w => graphScalarT P Z w - P.b w.2) ∧
      Periodic2 (fun w => graphScalarT P Z w - P.b w.2) ∧
      IsSQGVelocity (fun w => graphScalarT P Z w - P.b w.2) (fun w => u w - (torusU P w.2, 0)) ∧
      (∀ w : ℝ × ℝ, |w.2| ≤ 3 * a / 4 → graphScalarT P Z w - P.b w.2 = 0) :=
    fun Z u M0 M1 hSm hper hM0 hu => by
      have hM0_hi : M0 ≤ (π - P.hi) / 2 := by rw [hhi]; linarith
      obtain ⟨hθ_c1, hθ_per⟩ := graphScalarT_c1 hP hSm hper hM0_hi
      have hb_c1 : ContDiff ℝ 1 (fun w : ℝ × ℝ => P.b w.2) := (hP.b_smooth.of_le (by simp)).comp contDiff_snd
      have hb_per : Periodic2 (fun w : ℝ × ℝ => P.b w.2) := fun _ y => ⟨rfl, torus_b_periodic hP y⟩
      refine ⟨hθ_c1.sub hb_c1, fun x y => ⟨by simp [(hθ_per x y).1], by simp [(hθ_per x y).2, torus_b_periodic hP y]⟩,
        isSQGVelocity_sub hθ_c1.continuous hb_c1.continuous hu (torusU_isSQGVelocity hP), fun w hw => ?_⟩
      have hroom : 4 * (3 * a / 16) + M0 < P.lo := by rw [hlo]; linarith
      have hplat : graphScalarT P Z w = P.b 0 :=
        Nonlinear.graphScalarT_plateau hP (by positivity) hSm.M0_nonneg hroom
          (fun x y hy => hSm.bound0 (x, y) ⟨trivial, hy⟩) w (by linarith)
      have hb0 : P.b w.2 = P.b 0 :=
        (Nonlinear.torus_profile_even_and_bounds hP).2.1 w.2 (abs_le.mp (by rw [hlo]; linarith))
      rw [hplat, hb0, sub_self]
  -- Helper: integral formula for `∫_{cell} (θ_Z - b) * G` via `integral_mul_graphScalarT_sub_b`!
  have hcell_fubini : ∀ (Z : ℝ × ℝ → ℝ) (M0 M1 : ℝ) (G : ℝ × ℝ → ℝ),
      SmallZ P 1 M0 M1 Z → PerX 1 Z → M0 ≤ a / 8 →
      ContinuousOn G (Icc (-π) π ×ˢ (Icc (3 * a / 4) π ∪ Icc (-π) (-(3 * a / 4)))) →
      ∫ w in cell, (graphScalarT P Z w - P.b w.2) * G w =
        ∫ x' in (-π)..π, ∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ) := by
    intro Z M0 M1 G hSm hper hM0 hG
    have hM0_hi : M0 ≤ (π - P.hi) / 2 := by rw [hhi]; linarith
    let Gext : ℝ × ℝ → ℝ := fun w =>
      if 3 * a / 4 ≤ w.2 then G (w.1, w.2)
      else if w.2 ≤ -(3 * a / 4) then G (w.1, w.2)
      else ((w.2 + 3 * a / 4) / (3 * a / 2)) * G (w.1, 3 * a / 4) +
           ((3 * a / 4 - w.2) / (3 * a / 2)) * G (w.1, -(3 * a / 4))
    have hGext_eq : ∀ w : ℝ × ℝ, 3 * a / 4 ≤ |w.2| → Gext w = G w := fun w hw => by
      dsimp only [Gext]
      rcases le_total 0 w.2 with h0 | h0
      · rw [abs_of_nonneg h0] at hw; simp [hw]
      · rw [abs_of_nonpos h0] at hw
        have hnot : ¬(3 * a / 4 ≤ w.2) := by linarith
        have hle : w.2 ≤ -(3 * a / 4) := by linarith
        simp [hnot, hle]
    have hGext_cont : ContinuousOn Gext cell := by
      let C1 : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (3 * a / 4) π
      let C2 : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-π) (-(3 * a / 4))
      let C3 : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-(3 * a / 4)) (3 * a / 4)
      have hC1 : ContinuousOn Gext C1 :=
        (hG.mono fun w hw => by dsimp only [C1] at hw; exact ⟨hw.1, Or.inl hw.2⟩).congr fun w hw =>
          hGext_eq w (by dsimp only [C1] at hw; rw [abs_of_pos (by linarith [hw.2.1])]; exact hw.2.1)
      have hC2 : ContinuousOn Gext C2 :=
        (hG.mono fun w hw => by dsimp only [C2] at hw; exact ⟨hw.1, Or.inr hw.2⟩).congr fun w hw =>
          hGext_eq w (by dsimp only [C2] at hw; rw [abs_of_neg (by linarith [hw.2.2])]; linarith [hw.2.2])
      have hC3 : ContinuousOn Gext C3 := by
        have hpos : ContinuousOn (fun w : ℝ × ℝ => G (w.1, 3 * a / 4)) C3 :=
          hG.comp (continuousOn_fst.prodMk continuousOn_const) fun w hw => by
            dsimp only [C3] at hw; exact ⟨hw.1, Or.inl ⟨le_rfl, by linarith⟩⟩
        have hneg : ContinuousOn (fun w : ℝ × ℝ => G (w.1, -(3 * a / 4))) C3 :=
          hG.comp (continuousOn_fst.prodMk continuousOn_const) fun w hw => by
            dsimp only [C3] at hw; exact ⟨hw.1, Or.inr ⟨by linarith, le_rfl⟩⟩
        have hlin : ContinuousOn (fun w : ℝ × ℝ =>
            ((w.2 + 3 * a / 4) / (3 * a / 2)) * G (w.1, 3 * a / 4) +
            ((3 * a / 4 - w.2) / (3 * a / 2)) * G (w.1, -(3 * a / 4))) C3 :=
          (((continuousOn_snd.add continuousOn_const).div_const _).mul hpos).add
            (((continuousOn_const.sub continuousOn_snd).div_const _).mul hneg)
        refine hlin.congr fun w hw => ?_
        dsimp only [Gext]
        have hne : 3 * a / 2 ≠ 0 := by positivity
        split_ifs with h1 h2
        · have heq : w.2 = 3 * a / 4 := le_antisymm hw.2.2 h1
          rw [heq]; field_simp [hne]; ring
        · have heq : w.2 = -(3 * a / 4) := le_antisymm h2 hw.2.1
          rw [heq]; field_simp [hne]; ring
        · rfl
      have hcov : cell ⊆ (C1 ∪ C2) ∪ C3 := fun w hw => by
        rcases le_total (3 * a / 4) w.2 with h1 | h1
        · exact Or.inl (Or.inl ⟨hw.1, h1, hw.2.2⟩)
        · rcases le_total w.2 (-(3 * a / 4)) with h2 | h2
          · exact Or.inl (Or.inr ⟨hw.1, hw.2.1, h2⟩)
          · exact Or.inr ⟨hw.1, h2, h1⟩
      have hcl1 : IsClosed C1 := isClosed_Icc.prod isClosed_Icc
      have hcl2 : IsClosed C2 := isClosed_Icc.prod isClosed_Icc
      have hcl3 : IsClosed C3 := isClosed_Icc.prod isClosed_Icc
      exact ((hC1.union_of_isClosed hC2 hcl1 hcl2).union_of_isClosed hC3 (hcl1.union hcl2) hcl3).mono hcov
    -- Replace `G` by `Gext` on `cell` (since `θ_Z - b = 0` on `|w.2| ≤ 3a/4`), then Fubini + `integral_mul_graphScalarT_sub_b`!
    have hθ_zero : ∀ w : ℝ × ℝ, |w.2| ≤ 3 * a / 4 → graphScalarT P Z w - P.b w.2 = 0 := fun w hw => by
      have hroom : 4 * (3 * a / 16) + M0 < P.lo := by rw [hlo]; linarith
      have hplat := Nonlinear.graphScalarT_plateau hP (by positivity) hSm.M0_nonneg hroom
        (fun x y hy => hSm.bound0 (x, y) ⟨trivial, hy⟩) w (by linarith)
      have hb0 := (Nonlinear.torus_profile_even_and_bounds hP).2.1 w.2 (abs_le.mp (by rw [hlo]; linarith))
      rw [hplat, hb0, sub_self]
    have hcongr_cell : ∫ w in cell, (graphScalarT P Z w - P.b w.2) * G w =
        ∫ w in cell, (graphScalarT P Z w - P.b w.2) * Gext w := by
      refine setIntegral_congr_fun measurableSet_cell fun w _ => ?_
      by_cases hw : 3 * a / 4 ≤ |w.2|
      · rw [hGext_eq w hw]
      · push Not at hw; rw [hθ_zero w hw.le, zero_mul, zero_mul]
    rw [hcongr_cell]
    obtain ⟨hθ_c1, _⟩ := graphScalarT_c1 hP hSm hper hM0_hi
    have hint_prod : IntegrableOn (fun w : ℝ × ℝ => (graphScalarT P Z w - P.b w.2) * Gext w) cell :=
      (((hθ_c1.continuous.sub (hP.b_smooth.continuous.comp continuous_snd)).continuousOn).mul hGext_cont).integrableOn_compact
        isCompact_cell
    rw [show cell = Icc (-π) π ×ˢ Icc (-π) π from rfl,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    refine intervalIntegral.integral_congr fun x' hx' => ?_
    rw [uIcc_of_le (by linarith [pi_pos])] at hx'
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    have hinner : ∫ Y in (-π)..π, (graphScalarT P Z (x', Y) - P.b Y) * Gext (x', Y) =
        ∫ Y in (-π)..π, Gext (x', Y) * (graphScalarT P Z (x', Y) - P.b Y) :=
      intervalIntegral.integral_congr fun Y _ => mul_comm _ _
    have hGext_x : ContinuousOn (fun Y => Gext (x', Y)) (Icc (-π) π) :=
      hGext_cont.comp (continuousOn_const.prodMk continuousOn_id) fun Y hY => ⟨hx', hY⟩
    rw [hinner, integral_mul_graphScalarT_sub_b hP hSm hM0_hi x' hGext_x]
    refine setIntegral_congr_fun (measurableSet_le measurable_const measurable_abs |>.inter
      (measurableSet_le measurable_abs measurable_const)) fun y hy => ?_
    congr 1
    refine intervalIntegral.integral_congr fun σ hσ => ?_
    have hσ_abs : 3 * a / 4 ≤ |σ| := by
      have hZy := abs_le.mp (hSm.bound0 (x', y) ⟨trivial, hy⟩)
      have h1 : P.lo ≤ |y| := hy.1
      rw [hlo] at h1
      rcases le_total 0 y with h0 | h0
      · rw [abs_of_nonneg h0] at h1
        have hσ_lo : y - M0 ≤ σ := by
          rcases le_total y (y + Z (x', y)) with hle | hle
          · rw [uIcc_of_le hle] at hσ; linarith [hσ.1, hSm.M0_nonneg]
          · rw [uIcc_of_ge hle] at hσ; linarith [hσ.1, hZy.1]
        rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_nonpos h0] at h1
        have hσ_hi : σ ≤ y + M0 := by
          rcases le_total y (y + Z (x', y)) with hle | hle
          · rw [uIcc_of_le hle] at hσ; linarith [hσ.2, hZy.2]
          · rw [uIcc_of_ge hle] at hσ; linarith [hσ.2, hSm.M0_nonneg]
        rw [abs_of_neg (by linarith)]; linarith
    exact hGext_eq (x', σ) hσ_abs
  -- Helper: bound `|∫_{-π}^π ∫_{P.E} P.p y * (∫_y^{y+Z} G(x', σ) dσ)|` when `|G| ≤ B`!
  have hint_est : ∀ (Z : ℝ × ℝ → ℝ) (M0 : ℝ) (G : ℝ × ℝ → ℝ) (B : ℝ),
      0 ≤ M0 → 0 ≤ B → (∀ q : ℝ × ℝ, q.2 ∈ P.E → |Z q| ≤ M0) →
      (∀ x' ∈ Icc (-π) π, ∀ y ∈ P.E, ∀ σ ∈ uIcc y (y + Z (x', y)), |G (x', σ)| ≤ B) →
      |∫ x' in (-π)..π, ∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)| ≤
        (2 * π) * volE_max * Cφ0 ^ 2 * B * M0 := by
    intro Z M0 G B hM0 hB hZ hG
    have hinner : ∀ x' ∈ uIcc (-π) π,
        |∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)| ≤
          volE_max * Cφ0 ^ 2 * B * M0 := fun x' hx' => by
      rw [uIcc_of_le (by linarith [pi_pos])] at hx'
      have hE_meas : volume P.E ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono (show P.E ⊆ Icc (-π) π from fun y hy => abs_le.mp (hy.2.trans hP.hi_lt_pi.le)))
          isCompact_Icc.measure_lt_top).ne
      have hpt : ∀ y ∈ P.E, ‖P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)‖ ≤ Cφ0 ^ 2 * B * M0 := fun y hy => by
        rw [Real.norm_eq_abs, abs_mul]
        have hI : |∫ σ in y..(y + Z (x', y)), G (x', σ)| ≤ B * M0 := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (fun σ hσ => by
            rw [Real.norm_eq_abs]
            exact hG x' hx' y hy σ (Ioc_subset_Icc_self hσ))
          rw [Real.norm_eq_abs] at h1
          have h2 : |y + Z (x', y) - y| ≤ M0 := by simpa only [add_sub_cancel_left] using hZ (x', y) hy
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hB)
        calc |P.p y| * |∫ σ in y..(y + Z (x', y)), G (x', σ)|
            ≤ Cφ0 ^ 2 * (B * M0) := mul_le_mul (hp_bd y) hI (abs_nonneg _) (by positivity)
          _ = Cφ0 ^ 2 * B * M0 := by ring
      have hle := norm_setIntegral_le_of_bound hE_meas hpt
      rw [Real.norm_eq_abs] at hle
      calc |∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)|
          ≤ (Cφ0 ^ 2 * B * M0) * volume.real P.E := hle
        _ ≤ (Cφ0 ^ 2 * B * M0) * volE_max := mul_le_mul_of_nonneg_left hvolE (by positivity)
        _ = volE_max * Cφ0 ^ 2 * B * M0 := by ring
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const (C := volE_max * Cφ0 ^ 2 * B * M0)
      (fun x' hx' => by
        rw [Real.norm_eq_abs]; exact hinner x' (Ioc_subset_Icc_self hx'))
    rw [Real.norm_eq_abs, show |π - -π| = 2 * π by rw [show π - -π = 2 * π by ring, abs_of_pos Real.two_pi_pos]] at houter
    linarith
  -- Helper: check `|x₂ - σ| ∈ [a/4, 2π - a/4]` for `|x₂| ≤ a/2`, `y ∈ P.E`, `σ ∈ uIcc y (y + Z)` with `|Z| ≤ a/4`!
  have hσ_in : ∀ (x₂ y σ z : ℝ), |x₂| ≤ a / 2 → y ∈ P.E → |z| ≤ a / 4 → σ ∈ uIcc y (y + z) →
      a / 4 ≤ |x₂ - σ| ∧ |x₂ - σ| ≤ 2 * π - a / 4 := fun x₂ y σ z hx₂ hy hz hσ => by
    have hlo_y : a ≤ |y| := by rw [← hlo]; exact hy.1
    have hhi_y : |y| ≤ π - a := by rw [← hhi]; exact hy.2
    have hσ_dist : |σ - y| ≤ a / 4 := by
      rcases le_total y (y + z) with hle | hle
      · rw [uIcc_of_le hle] at hσ; rw [abs_of_nonneg (by linarith [hσ.1])]; linarith [hσ.2, (abs_le.mp hz).2]
      · rw [uIcc_of_ge hle] at hσ; rw [abs_of_nonpos (by linarith [hσ.2])]; linarith [hσ.1, (abs_le.mp hz).1]
    have hσ_lo : 3 * a / 4 ≤ |σ| := by
      have := abs_sub_abs_le_abs_sub y σ; rw [abs_sub_comm] at this; linarith
    have hσ_hi : |σ| ≤ π - 3 * a / 4 := by
      have := abs_sub_abs_le_abs_sub σ y; linarith
    constructor
    · have := abs_sub_abs_le_abs_sub σ x₂; rw [abs_sub_comm] at this; linarith
    · have := abs_sub x₂ σ; linarith
  -- Helper: entry extraction from `fderiv ℝ (u - (torusU P, 0)) 0`!
  have hjac_entry : ∀ (Z : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) (M0 M1 : ℝ),
      SmallZ P 1 M0 M1 Z → PerX 1 Z → M0 ≤ a / 8 → IsSQGVelocity (graphScalarT P Z) u →
      ∀ (e : ℝ × ℝ) (proj : ℝ × ℝ →L[ℝ] ℝ),
        proj (fderiv ℝ (fun w => u w - (torusU P w.2, 0)) 0 e) =
          ∫ x' in (-π)..π, ∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)),
            proj (fderiv ℝ velKernel (-x', -σ) e) := by
    intro Z u M0 M1 hSm hper hM0 hu e proj
    obtain ⟨hcd, hper_d, hsqg_d, hzero_d⟩ := hsetup Z u M0 M1 hSm hper hM0 hu
    have hfd := (hasFDerivAt_and_trace_vel_zero_of_zero_strip (by positivity : 0 < 3 * a / 4)
      (by linarith) hcd hper_d hsqg_d hzero_d).1.fderiv
    rw [hfd]
    -- Commute `proj ∘ eval e` through `∫ w in cell, ...`!
    set L_eval : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ := proj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) e)
    have hint_cell : IntegrableOn (fun w => (graphScalarT P Z w - P.b w.2) • fderiv ℝ velKernel (-w)) cell := by
      set S0 : Set (ℝ × ℝ) := cell ∩ {w | 3 * a / 4 ≤ |w.2|}
      have hS0_comp : IsCompact S0 := isCompact_cell.inter_right (isClosed_le continuous_const (continuous_abs.comp continuous_snd))
      have hS0_sub : ∀ w ∈ S0, -w ∈ offLattice := fun w hw =>
        offLattice_of_snd_bounds (r := a / 4) (by positivity)
          (by have hw2 : 3 * a / 4 ≤ |w.2| := hw.2; rw [Prod.snd_neg, abs_neg]; linarith)
          (by rw [Prod.snd_neg, abs_neg]; have := abs_le.mpr hw.1.2; linarith)
      have hk'_cont : ContinuousOn (fun w => fderiv ℝ velKernel (-w)) S0 :=
        (hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp continuous_neg.continuousOn hS0_sub
      have hI_S0 : IntegrableOn (fun w => (graphScalarT P Z w - P.b w.2) • fderiv ℝ velKernel (-w)) S0 :=
        (hcd.continuous.continuousOn.smul hk'_cont).integrableOn_compact hS0_comp
      have hS0_meas : MeasurableSet S0 :=
        measurableSet_cell.inter (measurableSet_le measurable_const (measurable_abs.comp measurable_snd))
      rw [← integrable_indicator_iff measurableSet_cell]
      rw [← integrable_indicator_iff hS0_meas] at hI_S0
      refine hI_S0.congr (Eventually.of_forall fun w => ?_)
      by_cases hwC : w ∈ cell
      · by_cases hwS : w ∈ S0
        · simp [hwC, hwS]
        · have hlt : |w.2| < 3 * a / 4 := by by_contra hge; push Not at hge; exact hwS ⟨hwC, hge⟩
          simp [hwC, hwS, hzero_d w hlt.le]
      · have hwS : w ∉ S0 := fun h => hwC h.1
        simp [hwC, hwS]
    have hcomm := L_eval.integral_comp_comm hint_cell
    change L_eval (∫ w in cell, (graphScalarT P Z w - P.b w.2) • fderiv ℝ velKernel (-w)) = _
    rw [← hcomm]
    have hsimp : (fun w => L_eval ((graphScalarT P Z w - P.b w.2) • fderiv ℝ velKernel (-w))) =
        fun w => (graphScalarT P Z w - P.b w.2) * proj (fderiv ℝ velKernel (-w) e) := funext fun w => by
      simp [L_eval, smul_eq_mul]
    rw [hsimp]
    have hG_cont : ContinuousOn (fun w : ℝ × ℝ => proj (fderiv ℝ velKernel (-w) e))
        (Icc (-π) π ×ˢ (Icc (3 * a / 4) π ∪ Icc (-π) (-(3 * a / 4)))) := by
      have hsub : ∀ w ∈ Icc (-π) π ×ˢ (Icc (3 * a / 4) π ∪ Icc (-π) (-(3 * a / 4))), -w ∈ offLattice := fun w hw => by
        have h1 : a / 4 ≤ |-w.2| ∧ |-w.2| < 2 * π := by
          rw [abs_neg]
          rcases hw.2 with h | h
          · rw [abs_of_pos (by linarith [h.1])]; exact ⟨by linarith [h.1], by linarith [h.2, pi_pos]⟩
          · rw [abs_of_neg (by linarith [h.2])]; exact ⟨by linarith [h.2], by linarith [h.1, pi_pos]⟩
        exact offLattice_of_snd_bounds (r := a / 4) (by positivity) h1.1 h1.2
      exact L_eval.continuous.comp_continuousOn
        ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp continuous_neg.continuousOn hsub)
    simpa only [Prod.neg_mk] using hcell_fubini Z M0 M1 (fun w => proj (fderiv ℝ velKernel (-w) e)) hSm hper hM0 hG_cont
  -- Helper: `fderiv ℝ u 0 = fderiv ℝ (u - (torusU P, 0)) 0 + fderiv ℝ (torusU P, 0) 0`!
  have hjac_split : ∀ (Z : ℝ × ℝ → ℝ) (u : ℝ × ℝ → ℝ × ℝ) (M0 M1 : ℝ),
      SmallZ P 1 M0 M1 Z → PerX 1 Z → M0 ≤ a / 8 → IsSQGVelocity (graphScalarT P Z) u →
      jac u 0 = jac (fun w => u w - (torusU P w.2, 0)) 0 + !![0, deriv (torusU P) 0; 0, 0] := fun Z u M0 M1 hSm hper hM0 hu => by
    obtain ⟨hcd, hper_d, hsqg_d, hzero_d⟩ := hsetup Z u M0 M1 hSm hper hM0 hu
    have hfd_d := (hasFDerivAt_and_trace_vel_zero_of_zero_strip (by positivity : 0 < 3 * a / 4)
      (by linarith) hcd hper_d hsqg_d hzero_d).1
    obtain ⟨hU_d, hU_jac⟩ := torusU_hasFDerivAt_zero hP
    have hsum : u = fun w => (u w - (torusU P w.2, 0)) + (torusU P w.2, 0) := funext fun w => by simp
    have hfd_u : fderiv ℝ u 0 = fderiv ℝ (fun w => u w - (torusU P w.2, 0)) 0 +
        fderiv ℝ (fun w => (torusU P w.2, 0)) 0 := by
      conv_lhs => rw [hsum]
      exact (hfd_d.differentiableAt.hasFDerivAt.add hU_d.hasFDerivAt).fderiv
    rw [← hU_jac]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jac, hfd_u]
  -- Now prove the 3 conclusions!
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: vertical velocity, trace zero, and `01`/`00` Jacobian entries!
    intro Z u M0 M1 hSm hper hM0 hu
    obtain ⟨hcd, hper_d, hsqg_d, hzero_d⟩ := hsetup Z u M0 M1 hSm hper hM0 hu
    have htr_d := (hasFDerivAt_and_trace_vel_zero_of_zero_strip (by positivity : 0 < 3 * a / 4)
      (by linarith) hcd hper_d hsqg_d hzero_d).2
    have hsp := hjac_split Z u M0 M1 hSm hper hM0 hu
    refine ⟨fun x hx => ?_, ?_, ?_, ?_⟩
    · -- `|(u x).2| ≤ C_drift * Cφ0^2 * M0`
      have hx_r0 : |x.2| ≤ (3 * a / 4) / 2 := by linarith
      have hrepr := velKernel_repr_zero_strip (by positivity : 0 < 3 * a / 4) (by linarith)
        hcd hper_d hsqg_d hzero_d hx_r0
      have hu2_eq : (u x).2 = (∫ w in cell, (graphScalarT P Z w - P.b w.2) • velKernel (x - w)).2 := by
        have := congrArg Prod.snd hrepr; simpa only [Prod.snd_sub, sub_zero] using this
      rw [hu2_eq]
      -- Commute `Prod.snd` through `∫ w in cell, ...`!
      set S0 : Set (ℝ × ℝ) := cell ∩ {w | 3 * a / 4 ≤ |w.2|}
      have hS0_comp : IsCompact S0 := isCompact_cell.inter_right (isClosed_le continuous_const (continuous_abs.comp continuous_snd))
      have hS0_meas : MeasurableSet S0 :=
        measurableSet_cell.inter (measurableSet_le measurable_const (measurable_abs.comp measurable_snd))
      have hS0_off : ∀ w ∈ S0, x - w ∈ offLattice := fun w hw =>
        offLattice_of_snd_bounds (r := a / 4) (by positivity)
          (by have hw2 : 3 * a / 4 ≤ |w.2| := hw.2; simp only [Prod.snd_sub]; have := abs_sub_abs_le_abs_sub w.2 x.2; rw [abs_sub_comm] at this; linarith)
          (by simp only [Prod.snd_sub]; have := abs_sub x.2 w.2; have := abs_le.mpr hw.1.2; linarith)
      have hk_S0 : ContinuousOn (fun w => velKernel (x - w)) S0 :=
        hk_cd.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hS0_off
      have hint_cell : IntegrableOn (fun w => (graphScalarT P Z w - P.b w.2) • velKernel (x - w)) cell := by
        have hI_S0 : IntegrableOn (fun w => (graphScalarT P Z w - P.b w.2) • velKernel (x - w)) S0 :=
          (hcd.continuous.continuousOn.smul hk_S0).integrableOn_compact hS0_comp
        rw [← integrable_indicator_iff measurableSet_cell]
        rw [← integrable_indicator_iff hS0_meas] at hI_S0
        refine hI_S0.congr (Eventually.of_forall fun w => ?_)
        by_cases hwC : w ∈ cell
        · by_cases hwS : w ∈ S0
          · simp [hwC, hwS]
          · have hlt : |w.2| < 3 * a / 4 := by by_contra hge; push Not at hge; exact hwS ⟨hwC, hge⟩
            simp [hwC, hwS, hzero_d w hlt.le]
        · simp [hwC, show w ∉ S0 from fun h => hwC h.1]
      have hcomm := (ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hint_cell
      change |(ContinuousLinearMap.snd ℝ ℝ ℝ) (∫ w in cell, (graphScalarT P Z w - P.b w.2) • velKernel (x - w))| ≤ _
      rw [← hcomm]
      have hsimp : (fun w => (ContinuousLinearMap.snd ℝ ℝ ℝ) ((graphScalarT P Z w - P.b w.2) • velKernel (x - w))) =
          fun w => (graphScalarT P Z w - P.b w.2) * (velKernel (x - w)).2 := funext fun w => by simp [smul_eq_mul]
      rw [hsimp]
      have hG_cont : ContinuousOn (fun w : ℝ × ℝ => (velKernel (x - w)).2)
          (Icc (-π) π ×ˢ (Icc (3 * a / 4) π ∪ Icc (-π) (-(3 * a / 4)))) := by
        have hsub : ∀ w ∈ Icc (-π) π ×ˢ (Icc (3 * a / 4) π ∪ Icc (-π) (-(3 * a / 4))), x - w ∈ offLattice := fun w hw => by
          have hw2 : 3 * a / 4 ≤ |w.2| ∧ |w.2| ≤ π := by
            rcases hw.2 with h | h
            · rw [abs_of_pos (by linarith [h.1])]; exact h
            · rw [abs_of_neg (by linarith [h.2])]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
          exact hS0_off w ⟨⟨hw.1, abs_le.mp hw2.2⟩, hw2.1⟩
        exact continuous_snd.comp_continuousOn (hk_cd.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hsub)
      rw [hcell_fubini Z M0 M1 (fun w => (velKernel (x - w)).2) hSm hper hM0 hG_cont]
      have hbd := hint_est Z M0 (fun w => (velKernel (x - w)).2) Mk0 hSm.M0_nonneg hMk0_pos.le
        (fun q hq => hSm.bound0 q ⟨trivial, hq⟩) (fun x' _ y hy σ hσ => by
          have hσb := hσ_in x.2 y σ (Z (x', y)) (by linarith) hy ((hSm.bound0 (x', y) ⟨trivial, hy⟩).trans (by linarith)) hσ
          have hk0 := (hk_all (x - (x', σ)) hσb.1 hσb.2).1
          rw [← Real.norm_eq_abs]; exact (norm_snd_le _).trans hk0)
      calc |∫ x' in (-π)..π, ∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), (velKernel (x - (x', σ))).2|
          ≤ 2 * π * volE_max * Cφ0 ^ 2 * Mk0 * M0 := hbd
        _ ≤ C_drift * Cφ0 ^ 2 * M0 := by
            dsimp only [C_drift]; nlinarith [sq_nonneg Cφ0, hSm.M0_nonneg, pi_pos]
    · rw [hsp, Matrix.trace_add, htr_d]
      simp [Matrix.trace]
    · have h01 : jac u 0 0 1 - deriv (torusU P) 0 =
          (ContinuousLinearMap.fst ℝ ℝ ℝ) ((fderiv ℝ (fun w => u w - (torusU P w.2, 0)) 0) (0, 1)) := by
        rw [hsp]; simp [jac]
      rw [h01, hjac_entry Z u M0 M1 hSm hper hM0 hu (0, 1) (ContinuousLinearMap.fst ℝ ℝ ℝ)]
      have hbd := hint_est Z M0 (fun w => (fderiv ℝ velKernel (-w.1, -w.2) (0, 1)).1) Mk1 hSm.M0_nonneg hMk1_pos.le
        (fun q hq => hSm.bound0 q ⟨trivial, hq⟩) (fun x' _ y hy σ hσ => by
          have hσb := hσ_in 0 y σ (Z (x', y)) (by simp; positivity) hy (hSm.bound0 (x', y) ⟨trivial, hy⟩ |>.trans (by linarith)) hσ
          simp only [zero_sub, abs_neg] at hσb
          have hk1 := (hk_all (-x', -σ) (by rw [abs_neg]; exact hσb.1) (by rw [abs_neg]; exact hσb.2)).2.1
          have hle := (fderiv ℝ velKernel (-x', -σ)).le_opNorm (0, 1)
          simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero, abs_one, max_eq_right zero_le_one, mul_one] at hle
          rw [← Real.norm_eq_abs]; exact (norm_fst_le _).trans (hle.trans hk1))
      calc |∫ x' in (-π)..π, ∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), (fderiv ℝ velKernel (-x', -σ) (0, 1)).1|
          ≤ 2 * π * volE_max * Cφ0 ^ 2 * Mk1 * M0 := hbd
        _ ≤ C_jac * Cφ0 ^ 2 * M0 := by
            have hvol_nn : 0 ≤ volE_max := by dsimp only [volE_max]; positivity
            have h1 : 2 * π * volE_max * Mk1 ≤ C_jac := by dsimp only [C_jac]; nlinarith [pi_pos, hMk1_pos, hMk2_pos]
            have h2 : 0 ≤ Cφ0 ^ 2 * M0 := mul_nonneg (sq_nonneg Cφ0) hSm.M0_nonneg
            calc 2 * π * volE_max * Cφ0 ^ 2 * Mk1 * M0
                = (2 * π * volE_max * Mk1) * (Cφ0 ^ 2 * M0) := by ring
              _ ≤ C_jac * (Cφ0 ^ 2 * M0) := mul_le_mul_of_nonneg_right h1 h2
              _ = C_jac * Cφ0 ^ 2 * M0 := by ring
    · have h00 : jac u 0 0 0 =
          (ContinuousLinearMap.fst ℝ ℝ ℝ) ((fderiv ℝ (fun w => u w - (torusU P w.2, 0)) 0) (1, 0)) := by
        rw [hsp]; simp [jac]
      rw [h00, hjac_entry Z u M0 M1 hSm hper hM0 hu (1, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ)]
      have hbd := hint_est Z M0 (fun w => (fderiv ℝ velKernel (-w.1, -w.2) (1, 0)).1) Mk1 hSm.M0_nonneg hMk1_pos.le
        (fun q hq => hSm.bound0 q ⟨trivial, hq⟩) (fun x' _ y hy σ hσ => by
          have hσb := hσ_in 0 y σ (Z (x', y)) (by simp; positivity) hy (hSm.bound0 (x', y) ⟨trivial, hy⟩ |>.trans (by linarith)) hσ
          simp only [zero_sub, abs_neg] at hσb
          have hk1 := (hk_all (-x', -σ) (by rw [abs_neg]; exact hσb.1) (by rw [abs_neg]; exact hσb.2)).2.1
          have hle := (fderiv ℝ velKernel (-x', -σ)).le_opNorm (1, 0)
          simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left zero_le_one, mul_one] at hle
          rw [← Real.norm_eq_abs]; exact (norm_fst_le _).trans (hle.trans hk1))
      calc |∫ x' in (-π)..π, ∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), (fderiv ℝ velKernel (-x', -σ) (1, 0)).1|
          ≤ 2 * π * volE_max * Cφ0 ^ 2 * Mk1 * M0 := hbd
        _ ≤ C_jac * Cφ0 ^ 2 * M0 := by
            have hvol_nn : 0 ≤ volE_max := by dsimp only [volE_max]; positivity
            have h1 : 2 * π * volE_max * Mk1 ≤ C_jac := by dsimp only [C_jac]; nlinarith [pi_pos, hMk1_pos, hMk2_pos]
            have h2 : 0 ≤ Cφ0 ^ 2 * M0 := mul_nonneg (sq_nonneg Cφ0) hSm.M0_nonneg
            calc 2 * π * volE_max * Cφ0 ^ 2 * Mk1 * M0
                = (2 * π * volE_max * Mk1) * (Cφ0 ^ 2 * M0) := by ring
              _ ≤ C_jac * (Cφ0 ^ 2 * M0) := mul_le_mul_of_nonneg_right h1 h2
              _ = C_jac * Cφ0 ^ 2 * M0 := by ring
  · -- Part 2: Stability `frob (jac u 0 - jac u' 0) ≤ C_jac * Cφ0^2 * δ`!
    intro Z Z' u u' M0 M1 δ hSm hper hM0 hu hSm' hper' hu' hδ hdiff
    have hsp1 := hjac_split Z u M0 M1 hSm hper hM0 hu
    have hsp2 := hjac_split Z' u' M0 M1 hSm' hper' hM0 hu'
    have hent_diff : ∀ (e : ℝ × ℝ) (proj : ℝ × ℝ →L[ℝ] ℝ), ‖e‖ = 1 → ‖proj‖ ≤ 1 →
        |proj (fderiv ℝ (fun w => u w - (torusU P w.2, 0)) 0 e) -
          proj (fderiv ℝ (fun w => u' w - (torusU P w.2, 0)) 0 e)| ≤
          2 * π * volE_max * Cφ0 ^ 2 * Mk1 * δ := fun e proj he hpr => by
      rw [hjac_entry Z u M0 M1 hSm hper hM0 hu e proj, hjac_entry Z' u' M0 M1 hSm' hper' hM0 hu' e proj]
      set G : ℝ × ℝ → ℝ := fun w => proj (fderiv ℝ velKernel (-w.1, -w.2) e)
      have hG_bd : ∀ (x' y σ : ℝ), y ∈ P.E → a / 4 ≤ |σ| → |σ| ≤ 2 * π - a / 4 → |G (x', σ)| ≤ Mk1 :=
        fun x' y σ _ h1 h2 => by
          have hk1 := (hk_all (-x', -σ) (by rw [abs_neg]; exact h1) (by rw [abs_neg]; exact h2)).2.1
          calc |proj (fderiv ℝ velKernel (-x', -σ) e)|
              ≤ ‖proj‖ * ‖fderiv ℝ velKernel (-x', -σ) e‖ := proj.le_opNorm _
            _ ≤ 1 * (‖fderiv ℝ velKernel (-x', -σ)‖ * ‖e‖) :=
                mul_le_mul hpr ((fderiv ℝ velKernel (-x', -σ)).le_opNorm e) (norm_nonneg _) zero_le_one
            _ ≤ Mk1 := by rw [he, mul_one, one_mul]; exact hk1
      have hG_cont_y : ∀ (x' y : ℝ), y ∈ P.E → ContinuousOn (fun σ => G (x', σ)) (Icc (y - a / 4) (y + a / 4)) := by
        intro x' y hy
        have hsub : ∀ σ ∈ Icc (y - a / 4) (y + a / 4), (-x', -σ) ∈ offLattice := fun σ hσ => by
          have hσb := hσ_in 0 y σ (σ - y) (by simp; positivity) hy
            (abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
            (by rw [add_sub_cancel]; exact right_mem_uIcc)
          simp only [zero_sub, abs_neg] at hσb
          exact offLattice_of_snd_bounds (r := a / 4) (by positivity)
            (by rw [abs_neg]; exact hσb.1) (by rw [abs_neg]; linarith [hσb.2])
        exact (proj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) e)).continuous.comp_continuousOn
          ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp
            (continuousOn_const.prodMk continuousOn_neg) hsub)
      -- Combine the two integrals via `integral_sub` and `∫_y^{y+Z} - ∫_y^{y+Z'} = ∫_{y+Z'}^{y+Z}`!
      have hinner_diff : ∀ x' ∈ Icc (-π) π,
          |(∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)) -
            (∫ y in P.E, P.p y * ∫ σ in y..(y + Z' (x', y)), G (x', σ))| ≤
            volE_max * Cφ0 ^ 2 * Mk1 * δ := fun x' hx' => by
        have hE_meas : volume P.E ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono (show P.E ⊆ Icc (-π) π from fun y hy => abs_le.mp (hy.2.trans hP.hi_lt_pi.le)))
            isCompact_Icc.measure_lt_top).ne
        -- Integrability of each inner term on `P.E` (bounded & continuous on compact `P.E`!)
        have hI_int : ∀ (W : ℝ × ℝ → ℝ), SmallZ P 1 M0 M1 W →
            IntegrableOn (fun y => P.p y * ∫ σ in y..(y + W (x', y)), G (x', σ)) P.E := fun W hSW => by
          have hcont_I : ContinuousOn (fun y => ∫ σ in y..(y + W (x', y)), G (x', σ)) P.E := by
            -- Continuous via dominated convergence / continuity on each interval `Icc P.lo P.hi`, `Icc (-P.hi) (-P.lo)`!
            -- Even simpler: `|P.p y * ∫ G|` is bounded on `P.E` and `y ↦ ∫_y^{y+W(x',y)} G(x', σ)` is continuous on `P.E`!
            have hW_c : ContinuousOn (fun y => W (x', y)) P.E :=
              (hSW.bound1.1.continuousOn).comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨trivial, hy⟩
            -- On each connected component of `P.E`, `G(x', ·)` is continuous on `[a - a/4, π - a + a/4]` (resp. neg),
            -- so `y ↦ ∫_{a}^y G` is continuous, hence `∫_y^{y+W} = (∫_c^{y+W}) - (∫_c^y)` is continuous!
            have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hP.lo_pos
            rw [hE_eq]
            refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
            · have hGc : ContinuousOn (fun σ => G (x', σ)) (Icc (-P.hi - a / 4) (-P.lo + a / 4)) := by
                have hsub : ∀ σ ∈ Icc (-P.hi - a / 4) (-P.lo + a / 4), (-x', -σ) ∈ offLattice := fun σ hσ =>
                  offLattice_of_snd_bounds (r := a / 4) (by positivity)
                    (by rw [abs_neg, abs_of_neg (by rw [hlo] at hσ; linarith [hσ.2])]; rw [hlo] at hσ; linarith [hσ.2])
                    (by rw [abs_neg, abs_of_neg (by rw [hlo] at hσ; linarith [hσ.2])]; rw [hhi] at hσ; linarith [hσ.1])
                exact (proj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) e)).continuous.comp_continuousOn
                  ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp
                    (continuousOn_const.prodMk continuousOn_neg) hsub)
              have hle_neg : -P.hi - a / 4 ≤ -P.lo + a / 4 := by rw [hlo, hhi]; linarith
              have hF : ContinuousOn (fun t => ∫ σ in (-P.hi - a / 4)..t, G (x', σ)) (Icc (-P.hi - a / 4) (-P.lo + a / 4)) := by
                have hI : IntegrableOn (fun σ => G (x', σ)) (uIcc (-P.hi - a / 4) (-P.lo + a / 4)) := by
                  rw [uIcc_of_le hle_neg]; exact hGc.integrableOn_Icc
                simpa only [uIcc_of_le hle_neg] using
                  intervalIntegral.continuousOn_primitive_interval (f := fun σ => G (x', σ)) hI
              have hW_sub : ContinuousOn (fun y => y + W (x', y)) (Icc (-P.hi) (-P.lo)) :=
                continuousOn_id.add (hW_c.mono fun y hy => by rw [hE_eq]; exact Or.inl hy)
              refine ((hF.comp hW_sub fun y hy => ?_).sub (hF.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)).congr fun y hy => ?_
              · have hWy := abs_le.mp ((hSW.bound0 (x', y) ⟨trivial, by rw [hE_eq]; exact Or.inl hy⟩).trans hM0)
                exact ⟨by linarith [hy.1, hWy.1], by linarith [hy.2, hWy.2]⟩
              · have hWy := abs_le.mp ((hSW.bound0 (x', y) ⟨trivial, by rw [hE_eq]; exact Or.inl hy⟩).trans hM0)
                have hInt1 : IntervalIntegrable (fun σ => G (x', σ)) volume (-P.hi - a / 4) y :=
                  (hGc.mono (uIcc_subset_Icc ⟨le_rfl, hle_neg⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
                have hInt2 : IntervalIntegrable (fun σ => G (x', σ)) volume y (y + W (x', y)) :=
                  (hGc.mono (uIcc_subset_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩
                    ⟨by linarith [hy.1, hWy.1], by linarith [hy.2, hWy.2]⟩)).intervalIntegrable
                dsimp only [Pi.sub_apply, Function.comp_apply]
                linarith [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
            · have hGc : ContinuousOn (fun σ => G (x', σ)) (Icc (P.lo - a / 4) (P.hi + a / 4)) := by
                have hsub : ∀ σ ∈ Icc (P.lo - a / 4) (P.hi + a / 4), (-x', -σ) ∈ offLattice := fun σ hσ =>
                  offLattice_of_snd_bounds (r := a / 4) (by positivity)
                    (by rw [abs_neg, abs_of_pos (by rw [hlo] at hσ; linarith [hσ.1])]; rw [hlo] at hσ; linarith [hσ.1])
                    (by rw [abs_neg, abs_of_pos (by rw [hlo] at hσ; linarith [hσ.1])]; rw [hhi] at hσ; linarith [hσ.2])
                exact (proj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) e)).continuous.comp_continuousOn
                  ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp
                    (continuousOn_const.prodMk continuousOn_neg) hsub)
              have hle_pos : P.lo - a / 4 ≤ P.hi + a / 4 := by rw [hlo, hhi]; linarith
              have hF : ContinuousOn (fun t => ∫ σ in (P.lo - a / 4)..t, G (x', σ)) (Icc (P.lo - a / 4) (P.hi + a / 4)) := by
                have hI : IntegrableOn (fun σ => G (x', σ)) (uIcc (P.lo - a / 4) (P.hi + a / 4)) := by
                  rw [uIcc_of_le hle_pos]; exact hGc.integrableOn_Icc
                simpa only [uIcc_of_le hle_pos] using
                  intervalIntegral.continuousOn_primitive_interval (f := fun σ => G (x', σ)) hI
              have hW_sub : ContinuousOn (fun y => y + W (x', y)) (Icc P.lo P.hi) :=
                continuousOn_id.add (hW_c.mono fun y hy => by rw [hE_eq]; exact Or.inr hy)
              refine ((hF.comp hW_sub fun y hy => ?_).sub (hF.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)).congr fun y hy => ?_
              · have hWy := abs_le.mp ((hSW.bound0 (x', y) ⟨trivial, by rw [hE_eq]; exact Or.inr hy⟩).trans hM0)
                exact ⟨by linarith [hy.1, hWy.1], by linarith [hy.2, hWy.2]⟩
              · have hWy := abs_le.mp ((hSW.bound0 (x', y) ⟨trivial, by rw [hE_eq]; exact Or.inr hy⟩).trans hM0)
                have hInt1 : IntervalIntegrable (fun σ => G (x', σ)) volume (P.lo - a / 4) y :=
                  (hGc.mono (uIcc_subset_Icc ⟨le_rfl, hle_pos⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
                have hInt2 : IntervalIntegrable (fun σ => G (x', σ)) volume y (y + W (x', y)) :=
                  (hGc.mono (uIcc_subset_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩
                    ⟨by linarith [hy.1, hWy.1], by linarith [hy.2, hWy.2]⟩)).intervalIntegrable
                dsimp only [Pi.sub_apply, Function.comp_apply]
                linarith [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
          have hE_comp : IsCompact P.E := by
            rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
          have hp_cont : ContinuousOn P.p P.E := by
            rw [WaveCosine.profile_E_eq_union hP.lo_pos]
            refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
            · exact (hP.φ_smooth.continuous.pow 2).neg.continuousOn.congr fun y hy => by
                change P.p y = -(P.φ y ^ 2)
                unfold Profile.p; rw [Real.sign_of_neg (by linarith [hy.2, hP.lo_pos])]; ring
            · exact (hP.φ_smooth.continuous.pow 2).continuousOn.congr fun y hy => by
                change P.p y = P.φ y ^ 2
                unfold Profile.p; rw [Real.sign_of_pos (lt_of_lt_of_le hP.lo_pos hy.1)]; ring
          exact (hp_cont.mul hcont_I).integrableOn_compact hE_comp
        rw [← integral_sub (hI_int Z hSm) (hI_int Z' hSm')]
        have hpt : ∀ y ∈ P.E, ‖P.p y * (∫ σ in y..(y + Z (x', y)), G (x', σ)) -
            P.p y * (∫ σ in y..(y + Z' (x', y)), G (x', σ))‖ ≤ Cφ0 ^ 2 * Mk1 * δ := fun y hy => by
          rw [← mul_sub, Real.norm_eq_abs, abs_mul]
          have hZy := abs_le.mp ((hSm.bound0 (x', y) ⟨trivial, hy⟩).trans hM0)
          have hZy' := abs_le.mp ((hSm'.bound0 (x', y) ⟨trivial, hy⟩).trans hM0)
          have hsub_int : (∫ σ in y..(y + Z (x', y)), G (x', σ)) -
              (∫ σ in y..(y + Z' (x', y)), G (x', σ)) =
              ∫ σ in (y + Z' (x', y))..(y + Z (x', y)), G (x', σ) := by
            have hi1 : IntervalIntegrable (fun σ => G (x', σ)) volume y (y + Z' (x', y)) :=
              ((hG_cont_y x' y hy).mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩
                ⟨by linarith [hZy'.1], by linarith [hZy'.2]⟩)).intervalIntegrable
            have hi2 : IntervalIntegrable (fun σ => G (x', σ)) volume (y + Z' (x', y)) (y + Z (x', y)) :=
              ((hG_cont_y x' y hy).mono (uIcc_subset_Icc ⟨by linarith [hZy'.1], by linarith [hZy'.2]⟩
                ⟨by linarith [hZy.1], by linarith [hZy.2]⟩)).intervalIntegrable
            linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          rw [hsub_int]
          have hI : |∫ σ in (y + Z' (x', y))..(y + Z (x', y)), G (x', σ)| ≤ Mk1 * δ := by
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun σ => G (x', σ))
              (a := y + Z' (x', y)) (b := y + Z (x', y)) (C := Mk1) (fun σ hσ => by
              rw [Real.norm_eq_abs]
              have hσ_mem : σ ∈ Icc (y - a / 4) (y + a / 4) :=
                uIcc_subset_Icc ⟨by linarith [hZy'.1, ha], by linarith [hZy'.2, ha]⟩
                  ⟨by linarith [hZy.1, ha], by linarith [hZy.2, ha]⟩ (Ioc_subset_Icc_self hσ)
              have hσb := hσ_in 0 y σ (σ - y) (by simp; positivity) hy
                (abs_le.mpr ⟨by linarith [hσ_mem.1], by linarith [hσ_mem.2]⟩)
                (by rw [add_sub_cancel]; exact right_mem_uIcc)
              simp only [zero_sub, abs_neg] at hσb
              exact hG_bd x' y σ hy hσb.1 hσb.2)
            rw [Real.norm_eq_abs] at h1
            have h2 : |y + Z (x', y) - (y + Z' (x', y))| ≤ δ := by
              rw [show y + Z (x', y) - (y + Z' (x', y)) = Z (x', y) - Z' (x', y) by ring]
              exact hdiff (x', y) hy
            exact h1.trans (mul_le_mul_of_nonneg_left h2 hMk1_pos.le)
          calc |P.p y| * |∫ σ in (y + Z' (x', y))..(y + Z (x', y)), G (x', σ)|
              ≤ Cφ0 ^ 2 * (Mk1 * δ) := mul_le_mul (hp_bd y) hI (abs_nonneg _) (by positivity)
            _ = Cφ0 ^ 2 * Mk1 * δ := by ring
        have hle := norm_setIntegral_le_of_bound hE_meas hpt
        rw [Real.norm_eq_abs] at hle
        calc |∫ y in P.E, (P.p y * (∫ σ in y..(y + Z (x', y)), G (x', σ)) -
                P.p y * (∫ σ in y..(y + Z' (x', y)), G (x', σ)))|
            ≤ (Cφ0 ^ 2 * Mk1 * δ) * volume.real P.E := hle
          _ ≤ (Cφ0 ^ 2 * Mk1 * δ) * volE_max := mul_le_mul_of_nonneg_left hvolE (by positivity)
          _ = volE_max * Cφ0 ^ 2 * Mk1 * δ := by ring
      -- Subtract outer `x'`-integrals!
      have houter_int : ∀ (W : ℝ × ℝ → ℝ), SmallZ P 1 M0 M1 W → PerX 1 W →
          IntervalIntegrable (fun x' => ∫ y in P.E, P.p y * ∫ σ in y..(y + W (x', y)), G (x', σ)) volume (-π) π := by
        intro W hSW hWper
        -- Continuity of `x' ↦ ∫_P.E ...` follows from `fubini`: it equals `∫_Y (θ_W - b) * Gext`, which is continuous in `x'`!
        -- Even simpler: use `intervalIntegrable_of_norm_le` or `hcell_fubini`!
        -- Wait: `∫ y in P.E, P.p y * ∫ σ, G` is equal to `∫ Y in (-π)..π, (θ_W(x', Y) - b Y) * Gext(x', Y)` which is continuous in `x'`!
        -- Let's prove measurability directly from `Integrable.integral_prod_left` on `cell`!
        have hM0_hi : M0 ≤ (π - P.hi) / 2 := by rw [hhi]; linarith
        obtain ⟨hθW_c1, _⟩ := graphScalarT_c1 hP hSW hWper hM0_hi
        have hG_cont : ContinuousOn G (Icc (-π) π ×ˢ (Icc (3 * a / 4) π ∪ Icc (-π) (-(3 * a / 4)))) := by
          have hsub : ∀ w ∈ Icc (-π) π ×ˢ (Icc (3 * a / 4) π ∪ Icc (-π) (-(3 * a / 4))), -w ∈ offLattice := fun w hw => by
            have h1 : a / 4 ≤ |-w.2| ∧ |-w.2| < 2 * π := by
              rw [abs_neg]
              rcases hw.2 with h | h
              · rw [abs_of_pos (by linarith [h.1])]; exact ⟨by linarith [h.1], by linarith [h.2, pi_pos]⟩
              · rw [abs_of_neg (by linarith [h.2])]; exact ⟨by linarith [h.2], by linarith [h.1, pi_pos]⟩
            exact offLattice_of_snd_bounds (r := a / 4) (by positivity) h1.1 h1.2
          exact (proj.comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) e)).continuous.comp_continuousOn
            ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp continuous_neg.continuousOn hsub)
        -- Use `IntegrableOn` on `cell` → `Integrable.integral_prod_left`!
        let S0 : Set (ℝ × ℝ) := cell ∩ {w | 3 * a / 4 ≤ |w.2|}
        have hS0_comp : IsCompact S0 := isCompact_cell.inter_right (isClosed_le continuous_const (continuous_abs.comp continuous_snd))
        have hS0_meas : MeasurableSet S0 :=
          measurableSet_cell.inter (measurableSet_le measurable_const (measurable_abs.comp measurable_snd))
        have hG_S0 : ContinuousOn G S0 := hG_cont.mono fun w hw => ⟨hw.1.1, by
          have hw2 : 3 * a / 4 ≤ |w.2| := hw.2
          rcases le_total 0 w.2 with h0 | h0
          · left; rw [abs_of_nonneg h0] at hw2; exact ⟨hw2, hw.1.2.2⟩
          · right; rw [abs_of_nonpos h0] at hw2; exact ⟨hw.1.2.1, by linarith⟩⟩
        have hW_zero : ∀ w : ℝ × ℝ, |w.2| ≤ 3 * a / 4 → graphScalarT P W w - P.b w.2 = 0 := fun w hw => by
          have hroom : 4 * (3 * a / 16) + M0 < P.lo := by rw [hlo]; linarith
          have hplat := Nonlinear.graphScalarT_plateau hP (by positivity) hSW.M0_nonneg hroom
            (fun x y hy => hSW.bound0 (x, y) ⟨trivial, hy⟩) w (by linarith)
          have hb0 := (Nonlinear.torus_profile_even_and_bounds hP).2.1 w.2 (abs_le.mp (by rw [hlo]; linarith))
          rw [hplat, hb0, sub_self]
        have hint_c : IntegrableOn (fun w : ℝ × ℝ => (graphScalarT P W w - P.b w.2) * G w) cell := by
          have hI_S0 : IntegrableOn (fun w => (graphScalarT P W w - P.b w.2) * G w) S0 :=
            (((hθW_c1.continuous.sub (hP.b_smooth.continuous.comp continuous_snd)).continuousOn).mul hG_S0).integrableOn_compact hS0_comp
          rw [← integrable_indicator_iff measurableSet_cell]
          rw [← integrable_indicator_iff hS0_meas] at hI_S0
          refine hI_S0.congr (Eventually.of_forall fun w => ?_)
          by_cases hwC : w ∈ cell
          · by_cases hwS : w ∈ S0
            · simp [hwC, hwS]
            · have hlt : |w.2| < 3 * a / 4 := by by_contra hge; push Not at hge; exact hwS ⟨hwC, hge⟩
              simp [hwC, hwS, hW_zero w hlt.le]
          · have hwS : w ∉ S0 := fun h => hwC h.1
            simp [hwC, hwS]
        have hprod : Integrable (fun w : ℝ × ℝ => (graphScalarT P W w - P.b w.2) * G w)
            ((volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (-π) π))) := by
          rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        have hleft : IntegrableOn (fun x' => ∫ Y in Icc (-π) π, (graphScalarT P W (x', Y) - P.b Y) * G (x', Y)) (Icc (-π) π) :=
          hprod.integral_prod_left
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])]
        refine hleft.congr_fun (fun x' hx' => ?_) measurableSet_Icc
        dsimp only
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
        -- Same `Gext` trick for fixed `x'`!
        let g1 : ℝ → ℝ := fun Y =>
          if 3 * a / 4 ≤ Y then G (x', Y)
          else if Y ≤ -(3 * a / 4) then G (x', Y)
          else ((Y + 3 * a / 4) / (3 * a / 2)) * G (x', 3 * a / 4) +
               ((3 * a / 4 - Y) / (3 * a / 2)) * G (x', -(3 * a / 4))
        have hg1_eq : ∀ Y : ℝ, 3 * a / 4 ≤ |Y| → g1 Y = G (x', Y) := fun Y hY => by
          dsimp only [g1]
          rcases le_total 0 Y with h0 | h0
          · rw [abs_of_nonneg h0] at hY; simp [hY]
          · rw [abs_of_nonpos h0] at hY; simp [show ¬(3 * a / 4 ≤ Y) by linarith, show Y ≤ -(3 * a / 4) by linarith]
        have hg1_cont : ContinuousOn g1 (Icc (-π) π) := by
          have h1 : ContinuousOn g1 (Icc (3 * a / 4) π) :=
            (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun Y hY => ⟨hx', Or.inl hY⟩).congr
              fun Y hY => hg1_eq Y (by rw [abs_of_pos (by linarith [hY.1])]; exact hY.1)
          have h2 : ContinuousOn g1 (Icc (-π) (-(3 * a / 4))) :=
            (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun Y hY => ⟨hx', Or.inr hY⟩).congr
              fun Y hY => hg1_eq Y (by rw [abs_of_neg (by linarith [hY.2])]; linarith [hY.2])
          have h3 : ContinuousOn g1 (Icc (-(3 * a / 4)) (3 * a / 4)) := by
            have hlin : ContinuousOn (fun Y : ℝ =>
                ((Y + 3 * a / 4) / (3 * a / 2)) * G (x', 3 * a / 4) +
                ((3 * a / 4 - Y) / (3 * a / 2)) * G (x', -(3 * a / 4))) (Icc (-(3 * a / 4)) (3 * a / 4)) := by
              fun_prop
            refine hlin.congr fun Y hY => ?_
            dsimp only [g1]
            have hne : 3 * a / 2 ≠ 0 := by positivity
            split_ifs with ha1 ha2
            · have heq : Y = 3 * a / 4 := le_antisymm hY.2 ha1
              rw [heq]; field_simp [hne]; ring
            · have heq : Y = -(3 * a / 4) := le_antisymm ha2 hY.1
              rw [heq]; field_simp [hne]; ring
            · rfl
          refine ((h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).union_of_isClosed h3
            (isClosed_Icc.union isClosed_Icc) isClosed_Icc).mono fun Y hY => ?_
          rcases le_total (3 * a / 4) Y with h1' | h1'
          · exact Or.inl (Or.inl ⟨h1', hY.2⟩)
          · rcases le_total Y (-(3 * a / 4)) with h2' | h2'
            · exact Or.inl (Or.inr ⟨hY.1, h2'⟩)
            · exact Or.inr ⟨h2', h1'⟩
        have hstep1 : ∫ Y in (-π)..π, (graphScalarT P W (x', Y) - P.b Y) * G (x', Y) =
            ∫ Y in (-π)..π, g1 Y * (graphScalarT P W (x', Y) - P.b Y) :=
          intervalIntegral.integral_congr fun Y _ => by
            by_cases hY : 3 * a / 4 ≤ |Y|
            · rw [hg1_eq Y hY, mul_comm]
            · push Not at hY; rw [hW_zero (x', Y) hY.le, zero_mul, mul_zero]
        rw [hstep1, integral_mul_graphScalarT_sub_b hP hSW hM0_hi x' hg1_cont]
        refine setIntegral_congr_fun (measurableSet_le measurable_const measurable_abs |>.inter
          (measurableSet_le measurable_abs measurable_const)) fun y hy => ?_
        congr 1
        refine intervalIntegral.integral_congr fun σ hσ => ?_
        have hσ_abs : 3 * a / 4 ≤ |σ| := by
          have hZy := abs_le.mp ((hSW.bound0 (x', y) ⟨trivial, hy⟩).trans hM0)
          have h1 : a ≤ |y| := by rw [← hlo]; exact hy.1
          rcases le_total 0 y with h0 | h0
          · rw [abs_of_nonneg h0] at h1
            have hσ_lo : y - a / 4 ≤ σ := by
              rcases le_total y (y + W (x', y)) with hle | hle
              · rw [uIcc_of_le hle] at hσ; linarith [hσ.1]
              · rw [uIcc_of_ge hle] at hσ; linarith [hσ.1, hZy.1]
            rw [abs_of_pos (by linarith)]; linarith
          · rw [abs_of_nonpos h0] at h1
            have hσ_hi : σ ≤ y + a / 4 := by
              rcases le_total y (y + W (x', y)) with hle | hle
              · rw [uIcc_of_le hle] at hσ; linarith [hσ.2, hZy.2]
              · rw [uIcc_of_ge hle] at hσ; linarith [hσ.2]
            rw [abs_of_neg (by linarith)]; linarith
        exact hg1_eq σ hσ_abs
      rw [← intervalIntegral.integral_sub (houter_int Z hSm hper) (houter_int Z' hSm' hper')]
      have houter := intervalIntegral.norm_integral_le_of_norm_le_const (C := volE_max * Cφ0 ^ 2 * Mk1 * δ)
        (fun x' hx' => by
          rw [Real.norm_eq_abs]
          have hx'' : x' ∈ Icc (-π) π := by
            rw [← uIcc_of_le (by linarith [pi_pos] : (-π : ℝ) ≤ π)]; exact Ioc_subset_Icc_self hx'
          exact hinner_diff x' hx'')
      rw [Real.norm_eq_abs, show |π - -π| = 2 * π by rw [show π - -π = 2 * π by ring, abs_of_pos Real.two_pi_pos]] at houter
      linarith
    -- Assemble Frobenius norm from the 4 matrix entries!
    have hnorm_e1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hnorm_e2 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hnorm_p1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_fst_le v
    have hnorm_p2 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_snd_le v
    set B := 2 * π * volE_max * Cφ0 ^ 2 * Mk1 * δ
    have hB_nn : 0 ≤ B := by positivity
    have h00 : |(jac u 0 - jac u' 0) 0 0| ≤ B := by
      rw [hsp1, hsp2, add_sub_add_right_eq_sub]
      change |(ContinuousLinearMap.fst ℝ ℝ ℝ) _ - (ContinuousLinearMap.fst ℝ ℝ ℝ) _| ≤ B
      exact hent_diff (1, 0) (ContinuousLinearMap.fst ℝ ℝ ℝ) hnorm_e1 hnorm_p1
    have h01 : |(jac u 0 - jac u' 0) 0 1| ≤ B := by
      rw [hsp1, hsp2, add_sub_add_right_eq_sub]
      change |(ContinuousLinearMap.fst ℝ ℝ ℝ) _ - (ContinuousLinearMap.fst ℝ ℝ ℝ) _| ≤ B
      exact hent_diff (0, 1) (ContinuousLinearMap.fst ℝ ℝ ℝ) hnorm_e2 hnorm_p1
    have h10 : |(jac u 0 - jac u' 0) 1 0| ≤ B := by
      rw [hsp1, hsp2, add_sub_add_right_eq_sub]
      change |(ContinuousLinearMap.snd ℝ ℝ ℝ) _ - (ContinuousLinearMap.snd ℝ ℝ ℝ) _| ≤ B
      exact hent_diff (1, 0) (ContinuousLinearMap.snd ℝ ℝ ℝ) hnorm_e1 hnorm_p2
    have h11 : |(jac u 0 - jac u' 0) 1 1| ≤ B := by
      rw [hsp1, hsp2, add_sub_add_right_eq_sub]
      change |(ContinuousLinearMap.snd ℝ ℝ ℝ) _ - (ContinuousLinearMap.snd ℝ ℝ ℝ) _| ≤ B
      exact hent_diff (0, 1) (ContinuousLinearMap.snd ℝ ℝ ℝ) hnorm_e2 hnorm_p2
    have hfrob_le : frob (jac u 0 - jac u' 0) ≤ 2 * B := by
      unfold frob
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have b00 := sq_le_sq' (abs_le.mp h00).1 (abs_le.mp h00).2
      have b01 := sq_le_sq' (abs_le.mp h01).1 (abs_le.mp h01).2
      have b10 := sq_le_sq' (abs_le.mp h10).1 (abs_le.mp h10).2
      have b11 := sq_le_sq' (abs_le.mp h11).1 (abs_le.mp h11).2
      nlinarith
    calc frob (jac u 0 - jac u' 0) ≤ 2 * B := hfrob_le
      _ ≤ C_jac * Cφ0 ^ 2 * δ := by
          have h1 : 4 * π * volE_max * Mk1 ≤ C_jac := by
            dsimp only [C_jac, volE_max]
            have : 0 ≤ π * π * Mk1 := by positivity
            have : 0 ≤ π * π * Mk2 := by positivity
            nlinarith [pi_pos, hMk1_pos, hMk2_pos]
          have h2 : 0 ≤ Cφ0 ^ 2 * δ := mul_nonneg (sq_nonneg Cφ0) hδ
          calc 2 * B = (4 * π * volE_max * Mk1) * (Cφ0 ^ 2 * δ) := by dsimp only [B]; ring
            _ ≤ C_jac * (Cφ0 ^ 2 * δ) := mul_le_mul_of_nonneg_right h1 h2
            _ = C_jac * Cφ0 ^ 2 * δ := by ring
  · -- Part 3: Explicit `(1, 0)`-entry linear expansion with `O(δ + M0^2)` error!
    intro Z u M0 M1 hSm hper hM0 hu Zref δ hδ hdiff hZref_c
    have hsp := hjac_split Z u M0 M1 hSm hper hM0 hu
    have h10 : jac u 0 1 0 =
        (ContinuousLinearMap.snd ℝ ℝ ℝ) ((fderiv ℝ (fun w => u w - (torusU P w.2, 0)) 0) (1, 0)) := by
      rw [hsp]; simp [jac]
    rw [h10, hjac_entry Z u M0 M1 hSm hper hM0 hu (1, 0) (ContinuousLinearMap.snd ℝ ℝ ℝ)]
    set G : ℝ × ℝ → ℝ := fun w => (fderiv ℝ velKernel (-w.1, -w.2) (1, 0)).2
    -- Lipschitz bound on `σ ↦ G (x', σ)` with constant `Mk2`!
    have hG_lip : ∀ (x' y σ : ℝ), y ∈ P.E → σ ∈ Icc (y - a / 4) (y + a / 4) →
        |G (x', σ) - G (x', y)| ≤ Mk2 * |σ - y| := fun x' y σ hy hσ => by
      have hconv : Convex ℝ (Icc (y - a / 4) (y + a / 4)) := convex_Icc _ _
      have hsub_off : ∀ t ∈ Icc (y - a / 4) (y + a / 4), (-x', -t) ∈ offLattice := fun t ht => by
        have htb := hσ_in 0 y t (t - y) (by simp; positivity) hy
          (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (by rw [add_sub_cancel]; exact right_mem_uIcc)
        simp only [zero_sub, abs_neg] at htb
        exact offLattice_of_snd_bounds (r := a / 4) (by positivity)
          (by rw [abs_neg]; exact htb.1) (by rw [abs_neg]; linarith [htb.2])
      have hdiff_t : ∀ t ∈ Icc (y - a / 4) (y + a / 4),
          DifferentiableAt ℝ (fun s => G (x', s)) t ∧ ‖deriv (fun s => G (x', s)) t‖ ≤ Mk2 := fun t ht => by
        have hcd2 : ContDiffAt ℝ 2 velKernel (-x', -t) :=
          (hk_cd.contDiffAt (hopen_off.mem_nhds (hsub_off t ht))).of_le (by simp)
        have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ velKernel) (-x', -t) :=
          hcd2.fderiv_right (m := 1) (by norm_num)
        set ev : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))
        have hev_norm : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
          have h1 := L.le_opNorm (1, 0)
          simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left zero_le_one, mul_one] at h1
          change ‖(L (1, 0)).2‖ ≤ 1 * ‖L‖
          rw [one_mul]; exact (norm_snd_le _).trans h1
        have hline : HasDerivAt (fun s : ℝ => (-x', -s)) (0, -1) t :=
          (hasDerivAt_const t (-x')).prodMk (hasDerivAt_neg t)
        have hcomp : HasDerivAt (fun s => G (x', s))
            (ev (fderiv ℝ (fderiv ℝ velKernel) (-x', -t) (0, -1))) t := by
          have h1 := ((ev.hasFDerivAt.comp (-x', -t) (hfd1.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t hline)
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
            ContinuousLinearMap.apply_apply, ev, G] using h1
        refine ⟨hcomp.differentiableAt, ?_⟩
        rw [hcomp.deriv]
        have htb := hσ_in 0 y t (t - y) (by simp; positivity) hy
          (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (by rw [add_sub_cancel]; exact right_mem_uIcc)
        simp only [zero_sub, abs_neg] at htb
        have hk2 := (hk_all (-x', -t) (by rw [abs_neg]; exact htb.1) (by rw [abs_neg]; exact htb.2)).2.2
        have hnorm_fd2 : ‖fderiv ℝ (fderiv ℝ velKernel) (-x', -t)‖ = ‖iteratedFDeriv ℝ 2 velKernel (-x', -t)‖ := by
          rw [← norm_iteratedFDeriv_one (fderiv ℝ velKernel), norm_iteratedFDeriv_fderiv]
        have h0n1 : ‖((0 : ℝ), (-1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        calc ‖ev (fderiv ℝ (fderiv ℝ velKernel) (-x', -t) (0, -1))‖
            ≤ ‖ev‖ * ‖fderiv ℝ (fderiv ℝ velKernel) (-x', -t) (0, -1)‖ := ev.le_opNorm _
          _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ velKernel) (-x', -t)‖ * ‖((0 : ℝ), (-1 : ℝ))‖) :=
              mul_le_mul hev_norm ((fderiv ℝ (fderiv ℝ velKernel) (-x', -t)).le_opNorm _) (norm_nonneg _) zero_le_one
          _ = ‖iteratedFDeriv ℝ 2 velKernel (-x', -t)‖ := by rw [h0n1, hnorm_fd2, one_mul, mul_one]
          _ ≤ Mk2 := hk2
      have hy_mem : y ∈ Icc (y - a / 4) (y + a / 4) := ⟨by linarith, by linarith⟩
      have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => G (x', s))
        (f' := fun t => deriv (fun s => G (x', s)) t) (C := Mk2)
        (fun t ht => (hdiff_t t ht).1.hasDerivAt.hasDerivWithinAt)
        (fun t ht => (hdiff_t t ht).2) hy_mem hσ
      simpa only [Real.norm_eq_abs] using hmvt
    -- Integrability of both outer integrals on `[-π, π]`!
    have hE_comp : IsCompact P.E := by
      rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact isCompact_Icc.union isCompact_Icc
    have hE_meas : volume P.E ≠ ⊤ := hE_comp.measure_lt_top.ne
    have hp_cont : ContinuousOn P.p P.E := by
      rw [WaveCosine.profile_E_eq_union hP.lo_pos]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact (hP.φ_smooth.continuous.pow 2).neg.continuousOn.congr fun y hy => by
          change P.p y = -(P.φ y ^ 2)
          unfold Profile.p; rw [Real.sign_of_neg (by linarith [hy.2, hP.lo_pos])]; ring
      · exact (hP.φ_smooth.continuous.pow 2).continuousOn.congr fun y hy => by
          change P.p y = P.φ y ^ 2
          unfold Profile.p; rw [Real.sign_of_pos (lt_of_lt_of_le hP.lo_pos hy.1)]; ring
    have hG_on_E : ContinuousOn G (Icc (-π) π ×ˢ P.E) := by
      have hsub : ∀ w ∈ Icc (-π) π ×ˢ P.E, -w ∈ offLattice := fun w hw => by
        have h1 : a / 4 ≤ |-w.2| ∧ |-w.2| ≤ 2 * π - a / 4 := by
          rw [abs_neg]; have := hw.2.1; have := hw.2.2; rw [hlo] at *; rw [hhi] at *; exact ⟨by linarith, by linarith⟩
        exact hStrip_off (-w) ⟨⟨by simp; linarith [hw.1.2], by simp; linarith [hw.1.1]⟩,
          by simp only [Prod.snd_neg]
             rcases le_total 0 (-w.2) with h0 | h0
             · left; rw [abs_of_nonneg h0] at h1; exact h1
             · right; rw [abs_of_nonpos h0] at h1; exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩⟩
      exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))).continuous.comp_continuousOn
        ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp continuous_neg.continuousOn hsub)
    have hInt_ref : IntervalIntegrable (fun x' => ∫ y in P.E, P.p y * Zref (x', y) * G (x', y)) volume (-π) π := by
      have hcont_prod : ContinuousOn (fun w : ℝ × ℝ => P.p w.2 * Zref w * G w) (Icc (-π) π ×ˢ P.E) :=
        ((hp_cont.comp continuousOn_snd fun w (hw : w ∈ Icc (-π) π ×ˢ P.E) => hw.2).mul
          (hZref_c.mono fun w (hw : w ∈ Icc (-π) π ×ˢ P.E) => ⟨trivial, hw.2⟩)).mul hG_on_E
      have hI : IntegrableOn (fun w : ℝ × ℝ => P.p w.2 * Zref w * G w) (Icc (-π) π ×ˢ P.E) volume :=
        hcont_prod.integrableOn_compact (isCompact_Icc.prod hE_comp)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])]
      exact hI.integral_prod_left
    -- For the first integral, reuse `hcell_fubini`'s `IntegrableOn` on `cell`!
    have hInt_Z : IntervalIntegrable (fun x' => ∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)) volume (-π) π := by
      have hM0_hi : M0 ≤ (π - P.hi) / 2 := by rw [hhi]; linarith
      obtain ⟨hθ_c1, _⟩ := graphScalarT_c1 hP hSm hper hM0_hi
      set S0 : Set (ℝ × ℝ) := cell ∩ {w | 3 * a / 4 ≤ |w.2|}
      have hS0_comp : IsCompact S0 := isCompact_cell.inter_right (isClosed_le continuous_const (continuous_abs.comp continuous_snd))
      have hS0_meas : MeasurableSet S0 :=
        measurableSet_cell.inter (measurableSet_le measurable_const (measurable_abs.comp measurable_snd))
      have hG_S0 : ContinuousOn G S0 := by
        have hsub : ∀ w ∈ S0, -w ∈ offLattice := fun w hw => by
          have hw2 : 3 * a / 4 ≤ |w.2| := hw.2
          have h1 : a / 4 ≤ |-w.2| ∧ |-w.2| ≤ 2 * π - a / 4 := by
            rw [abs_neg]; exact ⟨by linarith, by have := abs_le.mpr hw.1.2; linarith⟩
          exact hStrip_off (-w) ⟨⟨by simp; linarith [hw.1.1.2], by simp; linarith [hw.1.1.1]⟩,
            by simp only [Prod.snd_neg]
               rcases le_total 0 (-w.2) with h0 | h0
               · left; rw [abs_of_nonneg h0] at h1; exact h1
               · right; rw [abs_of_nonpos h0] at h1; exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩⟩
        exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))).continuous.comp_continuousOn
          ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp continuous_neg.continuousOn hsub)
      have hZ_zero : ∀ w : ℝ × ℝ, |w.2| ≤ 3 * a / 4 → graphScalarT P Z w - P.b w.2 = 0 := fun w hw => by
        have hroom : 4 * (3 * a / 16) + M0 < P.lo := by rw [hlo]; linarith
        have hplat := Nonlinear.graphScalarT_plateau hP (by positivity) hSm.M0_nonneg hroom
          (fun x y hy => hSm.bound0 (x, y) ⟨trivial, hy⟩) w (by linarith)
        have hb0 := (Nonlinear.torus_profile_even_and_bounds hP).2.1 w.2 (abs_le.mp (by rw [hlo]; linarith))
        rw [hplat, hb0, sub_self]
      have hint_c : IntegrableOn (fun w : ℝ × ℝ => (graphScalarT P Z w - P.b w.2) * G w) cell := by
        have hI_S0 : IntegrableOn (fun w => (graphScalarT P Z w - P.b w.2) * G w) S0 :=
          (((hθ_c1.continuous.sub (hP.b_smooth.continuous.comp continuous_snd)).continuousOn).mul hG_S0).integrableOn_compact hS0_comp
        rw [← integrable_indicator_iff measurableSet_cell]
        rw [← integrable_indicator_iff hS0_meas] at hI_S0
        refine hI_S0.congr (Eventually.of_forall fun w => ?_)
        by_cases hwC : w ∈ cell
        · by_cases hwS : w ∈ S0
          · simp [hwC, hwS]
          · have hlt : |w.2| < 3 * a / 4 := by by_contra hge; push Not at hge; exact hwS ⟨hwC, hge⟩
            simp [hwC, hwS, hZ_zero w hlt.le]
        · have hwS : w ∉ S0 := fun h => hwC h.1
          simp [hwC, hwS]
      have hprod : Integrable (fun w : ℝ × ℝ => (graphScalarT P Z w - P.b w.2) * G w)
          ((volume.restrict (Icc (-π) π)).prod (volume.restrict (Icc (-π) π))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hleft : IntegrableOn (fun x' => ∫ Y in Icc (-π) π, (graphScalarT P Z (x', Y) - P.b Y) * G (x', Y)) (Icc (-π) π) :=
        hprod.integral_prod_left
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])]
      refine hleft.congr_fun (fun x' hx' => ?_) measurableSet_Icc
      dsimp only
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
      let g1 : ℝ → ℝ := fun Y =>
        if 3 * a / 4 ≤ Y then G (x', Y)
        else if Y ≤ -(3 * a / 4) then G (x', Y)
        else ((Y + 3 * a / 4) / (3 * a / 2)) * G (x', 3 * a / 4) +
             ((3 * a / 4 - Y) / (3 * a / 2)) * G (x', -(3 * a / 4))
      have hg1_eq : ∀ Y : ℝ, 3 * a / 4 ≤ |Y| → g1 Y = G (x', Y) := fun Y hY => by
        dsimp only [g1]
        rcases le_total 0 Y with h0 | h0
        · rw [abs_of_nonneg h0] at hY; simp [hY]
        · rw [abs_of_nonpos h0] at hY; simp [show ¬(3 * a / 4 ≤ Y) by linarith, show Y ≤ -(3 * a / 4) by linarith]
      have hg1_cont : ContinuousOn g1 (Icc (-π) π) := by
        have h1 : ContinuousOn g1 (Icc (3 * a / 4) π) :=
          (hG_S0.comp (continuousOn_const.prodMk continuousOn_id) fun Y (hY : Y ∈ Icc (3 * a / 4) π) =>
            ⟨⟨hx', ⟨by change -π ≤ Y; linarith [hY.1, ha, pi_pos], hY.2⟩⟩,
              by change 3 * a / 4 ≤ |Y|; rw [abs_of_pos (by linarith [hY.1])]; exact hY.1⟩).congr
            fun Y hY => hg1_eq Y (by rw [abs_of_pos (by linarith [hY.1])]; exact hY.1)
        have h2 : ContinuousOn g1 (Icc (-π) (-(3 * a / 4))) :=
          (hG_S0.comp (continuousOn_const.prodMk continuousOn_id) fun Y (hY : Y ∈ Icc (-π) (-(3 * a / 4))) =>
            ⟨⟨hx', ⟨hY.1, by change Y ≤ π; linarith [hY.2, ha, pi_pos]⟩⟩,
              by change 3 * a / 4 ≤ |Y|; rw [abs_of_neg (by linarith [hY.2])]; linarith [hY.2]⟩).congr
            fun Y hY => hg1_eq Y (by rw [abs_of_neg (by linarith [hY.2])]; linarith [hY.2])
        have h3 : ContinuousOn g1 (Icc (-(3 * a / 4)) (3 * a / 4)) := by
          have hlin : ContinuousOn (fun Y : ℝ =>
              ((Y + 3 * a / 4) / (3 * a / 2)) * G (x', 3 * a / 4) +
              ((3 * a / 4 - Y) / (3 * a / 2)) * G (x', -(3 * a / 4))) (Icc (-(3 * a / 4)) (3 * a / 4)) := by
            fun_prop
          refine hlin.congr fun Y hY => ?_
          dsimp only [g1]
          have hne : 3 * a / 2 ≠ 0 := by positivity
          split_ifs with ha1 ha2
          · have heq : Y = 3 * a / 4 := le_antisymm hY.2 ha1
            rw [heq]; field_simp [hne]; ring
          · have heq : Y = -(3 * a / 4) := le_antisymm ha2 hY.1
            rw [heq]; field_simp [hne]; ring
          · rfl
        refine ((h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc).union_of_isClosed h3
          (isClosed_Icc.union isClosed_Icc) isClosed_Icc).mono fun Y hY => ?_
        rcases le_total (3 * a / 4) Y with h1' | h1'
        · exact Or.inl (Or.inl ⟨h1', hY.2⟩)
        · rcases le_total Y (-(3 * a / 4)) with h2' | h2'
          · exact Or.inl (Or.inr ⟨hY.1, h2'⟩)
          · exact Or.inr ⟨h2', h1'⟩
      have hstep1 : ∫ Y in (-π)..π, (graphScalarT P Z (x', Y) - P.b Y) * G (x', Y) =
          ∫ Y in (-π)..π, g1 Y * (graphScalarT P Z (x', Y) - P.b Y) :=
        intervalIntegral.integral_congr fun Y _ => by
          by_cases hY : 3 * a / 4 ≤ |Y|
          · rw [hg1_eq Y hY, mul_comm]
          · push Not at hY; rw [hZ_zero (x', Y) hY.le, zero_mul, mul_zero]
      rw [hstep1, integral_mul_graphScalarT_sub_b hP hSm hM0_hi x' hg1_cont]
      refine setIntegral_congr_fun (measurableSet_le measurable_const measurable_abs |>.inter
        (measurableSet_le measurable_abs measurable_const)) fun y hy => ?_
      congr 1
      refine intervalIntegral.integral_congr fun σ hσ => ?_
      have hZy := abs_le.mp ((hSm.bound0 (x', y) ⟨trivial, hy⟩).trans hM0)
      have h1 : a ≤ |y| := by rw [← hlo]; exact hy.1
      have hσ_abs : 3 * a / 4 ≤ |σ| := by
        rcases le_total 0 y with h0 | h0
        · rw [abs_of_nonneg h0] at h1
          have hσ_lo : y - a / 4 ≤ σ := by
            rcases le_total y (y + Z (x', y)) with hle | hle
            · rw [uIcc_of_le hle] at hσ; linarith [hσ.1]
            · rw [uIcc_of_ge hle] at hσ; linarith [hσ.1, hZy.1]
          rw [abs_of_pos (by linarith)]; linarith
        · rw [abs_of_nonpos h0] at h1
          have hσ_hi : σ ≤ y + a / 4 := by
            rcases le_total y (y + Z (x', y)) with hle | hle
            · rw [uIcc_of_le hle] at hσ; linarith [hσ.2, hZy.2]
            · rw [uIcc_of_ge hle] at hσ; linarith [hσ.2]
          rw [abs_of_neg (by linarith)]; linarith
      exact hg1_eq σ hσ_abs
    change |(∫ x' in (-π)..π, ∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)) -
      (∫ x' in (-π)..π, ∫ y in P.E, P.p y * Zref (x', y) * G (x', y))| ≤ _
    rw [← intervalIntegral.integral_sub hInt_Z hInt_ref]
    have hinner_est : ∀ x' ∈ Icc (-π) π,
        |(∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)) -
          (∫ y in P.E, P.p y * Zref (x', y) * G (x', y))| ≤
          volE_max * Cφ0 ^ 2 * (Mk1 * δ + Mk2 * M0 ^ 2) := fun x' hx' => by
      -- Integrability of both `y`-integrands on `P.E`!
      have hIy1 : IntegrableOn (fun y => P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)) P.E := by
        -- Bounded and continuous on compact `P.E` (exact same proof as Part 2)!
        have hZ_c : ContinuousOn (fun y => Z (x', y)) P.E :=
          (hSm.bound1.1.continuousOn).comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨trivial, hy⟩
        have hE_eq : P.E = Icc (-P.hi) (-P.lo) ∪ Icc P.lo P.hi := WaveCosine.profile_E_eq_union hP.lo_pos
        have hcont_I : ContinuousOn (fun y => ∫ σ in y..(y + Z (x', y)), G (x', σ)) P.E := by
          rw [hE_eq]
          refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
          · have hGc : ContinuousOn (fun σ => G (x', σ)) (Icc (-P.hi - a / 4) (-P.lo + a / 4)) := by
              have hsub : ∀ σ ∈ Icc (-P.hi - a / 4) (-P.lo + a / 4), (-x', -σ) ∈ offLattice := fun σ hσ =>
                offLattice_of_snd_bounds (r := a / 4) (by positivity)
                  (by rw [abs_neg, abs_of_neg (by rw [hlo] at hσ; linarith [hσ.2])]; rw [hlo] at hσ; linarith [hσ.2])
                  (by rw [abs_neg, abs_of_neg (by rw [hlo] at hσ; linarith [hσ.2])]; rw [hhi] at hσ; linarith [hσ.1])
              exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))).continuous.comp_continuousOn
                ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp
                  (continuousOn_const.prodMk continuousOn_neg) hsub)
            have hle_neg : -P.hi - a / 4 ≤ -P.lo + a / 4 := by rw [hlo, hhi]; linarith
            have hF : ContinuousOn (fun t => ∫ σ in (-P.hi - a / 4)..t, G (x', σ)) (Icc (-P.hi - a / 4) (-P.lo + a / 4)) := by
              have hI : IntegrableOn (fun σ => G (x', σ)) (uIcc (-P.hi - a / 4) (-P.lo + a / 4)) := by
                rw [uIcc_of_le hle_neg]; exact hGc.integrableOn_Icc
              simpa only [uIcc_of_le hle_neg] using
                intervalIntegral.continuousOn_primitive_interval (f := fun σ => G (x', σ)) hI
            have hZ_sub : ContinuousOn (fun y => y + Z (x', y)) (Icc (-P.hi) (-P.lo)) :=
              continuousOn_id.add (hZ_c.mono fun y hy => by rw [hE_eq]; exact Or.inl hy)
            refine ((hF.comp hZ_sub fun y hy => ?_).sub (hF.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)).congr fun y hy => ?_
            · have hZy := abs_le.mp ((hSm.bound0 (x', y) ⟨trivial, by rw [hE_eq]; exact Or.inl hy⟩).trans hM0)
              exact ⟨by linarith [hy.1, hZy.1], by linarith [hy.2, hZy.2]⟩
            · have hZy := abs_le.mp ((hSm.bound0 (x', y) ⟨trivial, by rw [hE_eq]; exact Or.inl hy⟩).trans hM0)
              have hInt1 : IntervalIntegrable (fun σ => G (x', σ)) volume (-P.hi - a / 4) y :=
                (hGc.mono (uIcc_subset_Icc ⟨le_rfl, hle_neg⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
              have hInt2 : IntervalIntegrable (fun σ => G (x', σ)) volume y (y + Z (x', y)) :=
                (hGc.mono (uIcc_subset_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩
                  ⟨by linarith [hy.1, hZy.1], by linarith [hy.2, hZy.2]⟩)).intervalIntegrable
              dsimp only [Pi.sub_apply, Function.comp_apply]
              linarith [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
          · have hGc : ContinuousOn (fun σ => G (x', σ)) (Icc (P.lo - a / 4) (P.hi + a / 4)) := by
              have hsub : ∀ σ ∈ Icc (P.lo - a / 4) (P.hi + a / 4), (-x', -σ) ∈ offLattice := fun σ hσ =>
                offLattice_of_snd_bounds (r := a / 4) (by positivity)
                  (by rw [abs_neg, abs_of_pos (by rw [hlo] at hσ; linarith [hσ.1])]; rw [hlo] at hσ; linarith [hσ.1])
                  (by rw [abs_neg, abs_of_pos (by rw [hlo] at hσ; linarith [hσ.1])]; rw [hhi] at hσ; linarith [hσ.2])
              exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))).continuous.comp_continuousOn
                ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp
                  (continuousOn_const.prodMk continuousOn_neg) hsub)
            have hle_pos : P.lo - a / 4 ≤ P.hi + a / 4 := by rw [hlo, hhi]; linarith
            have hF : ContinuousOn (fun t => ∫ σ in (P.lo - a / 4)..t, G (x', σ)) (Icc (P.lo - a / 4) (P.hi + a / 4)) := by
              have hI : IntegrableOn (fun σ => G (x', σ)) (uIcc (P.lo - a / 4) (P.hi + a / 4)) := by
                rw [uIcc_of_le hle_pos]; exact hGc.integrableOn_Icc
              simpa only [uIcc_of_le hle_pos] using
                intervalIntegral.continuousOn_primitive_interval (f := fun σ => G (x', σ)) hI
            have hZ_sub : ContinuousOn (fun y => y + Z (x', y)) (Icc P.lo P.hi) :=
              continuousOn_id.add (hZ_c.mono fun y hy => by rw [hE_eq]; exact Or.inr hy)
            refine ((hF.comp hZ_sub fun y hy => ?_).sub (hF.mono fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)).congr fun y hy => ?_
            · have hZy := abs_le.mp ((hSm.bound0 (x', y) ⟨trivial, by rw [hE_eq]; exact Or.inr hy⟩).trans hM0)
              exact ⟨by linarith [hy.1, hZy.1], by linarith [hy.2, hZy.2]⟩
            · have hZy := abs_le.mp ((hSm.bound0 (x', y) ⟨trivial, by rw [hE_eq]; exact Or.inr hy⟩).trans hM0)
              have hInt1 : IntervalIntegrable (fun σ => G (x', σ)) volume (P.lo - a / 4) y :=
                (hGc.mono (uIcc_subset_Icc ⟨le_rfl, hle_pos⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
              have hInt2 : IntervalIntegrable (fun σ => G (x', σ)) volume y (y + Z (x', y)) :=
                (hGc.mono (uIcc_subset_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩
                  ⟨by linarith [hy.1, hZy.1], by linarith [hy.2, hZy.2]⟩)).intervalIntegrable
              dsimp only [Pi.sub_apply, Function.comp_apply]
              linarith [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
        exact (hp_cont.mul hcont_I).integrableOn_compact hE_comp
      have hIy2 : IntegrableOn (fun y => P.p y * Zref (x', y) * G (x', y)) P.E :=
        ((hp_cont.mul (hZref_c.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨trivial, hy⟩)).mul
          (hG_on_E.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨hx', hy⟩)).integrableOn_compact hE_comp
      rw [← integral_sub hIy1 hIy2]
      have hpt : ∀ y ∈ P.E, ‖P.p y * (∫ σ in y..(y + Z (x', y)), G (x', σ)) -
          P.p y * Zref (x', y) * G (x', y)‖ ≤ Cφ0 ^ 2 * (Mk1 * δ + Mk2 * M0 ^ 2) := fun y hy => by
        have hZy := hSm.bound0 (x', y) ⟨trivial, hy⟩
        have hZy_a := hZy.trans hM0
        have hG_c_seg : ContinuousOn (fun σ => G (x', σ)) (Icc (y - a / 4) (y + a / 4)) := by
          have hsub : ∀ σ ∈ Icc (y - a / 4) (y + a / 4), (-x', -σ) ∈ offLattice := fun σ hσ => by
            have hσb := hσ_in 0 y σ (σ - y) (by simp; positivity) hy
              (abs_le.mpr ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
              (by rw [add_sub_cancel]; exact right_mem_uIcc)
            simp only [zero_sub, abs_neg] at hσb
            exact offLattice_of_snd_bounds (r := a / 4) (by positivity)
              (by rw [abs_neg]; exact hσb.1) (by rw [abs_neg]; linarith [hσb.2])
          exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))).continuous.comp_continuousOn
            ((hk_cd.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp
              (continuousOn_const.prodMk continuousOn_neg) hsub)
        have hInt_G : IntervalIntegrable (fun σ => G (x', σ)) volume y (y + Z (x', y)) :=
          (hG_c_seg.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩
            ⟨by linarith [(abs_le.mp hZy_a).1], by linarith [(abs_le.mp hZy_a).2]⟩)).intervalIntegrable
        have hconst_int : ∫ _ in y..(y + Z (x', y)), G (x', y) = Z (x', y) * G (x', y) := by
          rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
        have hdecomp : P.p y * (∫ σ in y..(y + Z (x', y)), G (x', σ)) - P.p y * Zref (x', y) * G (x', y) =
            P.p y * ((Z (x', y) - Zref (x', y)) * G (x', y) +
              ∫ σ in y..(y + Z (x', y)), (G (x', σ) - G (x', y))) := by
          rw [intervalIntegral.integral_sub hInt_G intervalIntegrable_const, hconst_int]; ring
        rw [hdecomp, Real.norm_eq_abs, abs_mul]
        have hGy : |G (x', y)| ≤ Mk1 := by
          have hyb : a / 4 ≤ |y| ∧ |y| ≤ 2 * π - a / 4 := by
            have := hy.1; have := hy.2; rw [hlo] at *; rw [hhi] at *; exact ⟨by linarith, by linarith⟩
          have hk1 := (hk_all (-x', -y) (by rw [abs_neg]; exact hyb.1) (by rw [abs_neg]; exact hyb.2)).2.1
          have hle := (fderiv ℝ velKernel (-x', -y)).le_opNorm (1, 0)
          simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left zero_le_one, mul_one] at hle
          rw [← Real.norm_eq_abs]; exact (norm_snd_le _).trans (hle.trans hk1)
        have ht1 : |(Z (x', y) - Zref (x', y)) * G (x', y)| ≤ Mk1 * δ := by
          rw [abs_mul, mul_comm]; exact mul_le_mul hGy (hdiff (x', y) hy) (abs_nonneg _) hMk1_pos.le
        have ht2 : |∫ σ in y..(y + Z (x', y)), (G (x', σ) - G (x', y))| ≤ Mk2 * M0 ^ 2 := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun σ => G (x', σ) - G (x', y)) (a := y) (b := y + Z (x', y)) (C := Mk2 * M0) (fun σ hσ => by
            rw [Real.norm_eq_abs]
            have hσ_mem : σ ∈ Icc (y - a / 4) (y + a / 4) :=
              uIcc_subset_Icc ⟨by linarith, by linarith⟩
                ⟨by linarith [(abs_le.mp hZy_a).1], by linarith [(abs_le.mp hZy_a).2]⟩ (Ioc_subset_Icc_self hσ)
            have hσ_dist : |σ - y| ≤ M0 := by
              have hmem := Ioc_subset_Icc_self hσ
              rcases le_total y (y + Z (x', y)) with hle | hle
              · rw [min_eq_left hle, max_eq_right hle] at hmem; rw [abs_of_nonneg (by linarith [hmem.1])]; linarith [hmem.2, (abs_le.mp hZy).2]
              · rw [min_eq_right hle, max_eq_left hle] at hmem; rw [abs_of_nonpos (by linarith [hmem.2])]; linarith [hmem.1, (abs_le.mp hZy).1]
            exact (hG_lip x' y σ hy hσ_mem).trans (mul_le_mul_of_nonneg_left hσ_dist hMk2_pos.le))
          rw [Real.norm_eq_abs, add_sub_cancel_left] at h1
          calc |∫ σ in y..(y + Z (x', y)), (G (x', σ) - G (x', y))|
              ≤ Mk2 * M0 * |Z (x', y)| := h1
            _ ≤ Mk2 * M0 * M0 := mul_le_mul_of_nonneg_left hZy (mul_nonneg hMk2_pos.le hSm.M0_nonneg)
            _ = Mk2 * M0 ^ 2 := by ring
        exact mul_le_mul (hp_bd y) ((abs_add_le _ _).trans (add_le_add ht1 ht2)) (abs_nonneg _) (by positivity)
      have hle := norm_setIntegral_le_of_bound hE_meas hpt
      rw [Real.norm_eq_abs] at hle
      calc |∫ y in P.E, (P.p y * (∫ σ in y..(y + Z (x', y)), G (x', σ)) - P.p y * Zref (x', y) * G (x', y))|
          ≤ (Cφ0 ^ 2 * (Mk1 * δ + Mk2 * M0 ^ 2)) * volume.real P.E := hle
        _ ≤ (Cφ0 ^ 2 * (Mk1 * δ + Mk2 * M0 ^ 2)) * volE_max := mul_le_mul_of_nonneg_left hvolE (by positivity)
        _ = volE_max * Cφ0 ^ 2 * (Mk1 * δ + Mk2 * M0 ^ 2) := by ring
    have houter := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x' => (∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)) -
        (∫ y in P.E, P.p y * Zref (x', y) * G (x', y))) (a := -π) (b := π)
      (C := volE_max * Cφ0 ^ 2 * (Mk1 * δ + Mk2 * M0 ^ 2))
      (fun x' hx' => by
        rw [Real.norm_eq_abs]
        have hx'' : x' ∈ Icc (-π) π := by
          rw [← uIcc_of_le (by linarith [pi_pos] : (-π : ℝ) ≤ π)]; exact Ioc_subset_Icc_self hx'
        exact hinner_est x' hx'')
    rw [Real.norm_eq_abs, show |π - -π| = 2 * π by rw [show π - -π = 2 * π by ring, abs_of_pos Real.two_pi_pos]] at houter
    calc |∫ x' in (-π)..π, ((∫ y in P.E, P.p y * ∫ σ in y..(y + Z (x', y)), G (x', σ)) -
            (∫ y in P.E, P.p y * Zref (x', y) * G (x', y)))|
        ≤ volE_max * Cφ0 ^ 2 * (Mk1 * δ + Mk2 * M0 ^ 2) * (2 * π) := houter
      _ ≤ C_jac * Cφ0 ^ 2 * (δ + M0 ^ 2) := by
          have h1 : 2 * π * volE_max * (Mk1 + Mk2) ≤ C_jac := by
            dsimp only [C_jac, volE_max]
            have : 0 ≤ π * π * (Mk1 + Mk2) := by positivity
            linarith
          have h2 : Mk1 * δ + Mk2 * M0 ^ 2 ≤ (Mk1 + Mk2) * (δ + M0 ^ 2) := by
            nlinarith [hMk1_pos, hMk2_pos, hδ, sq_nonneg M0]
          calc volE_max * Cφ0 ^ 2 * (Mk1 * δ + Mk2 * M0 ^ 2) * (2 * π)
              = (2 * π * volE_max) * Cφ0 ^ 2 * (Mk1 * δ + Mk2 * M0 ^ 2) := by ring
            _ ≤ (2 * π * volE_max) * Cφ0 ^ 2 * ((Mk1 + Mk2) * (δ + M0 ^ 2)) :=
                mul_le_mul_of_nonneg_left h2 (by dsimp only [volE_max]; positivity)
            _ = (2 * π * volE_max * (Mk1 + Mk2)) * (Cφ0 ^ 2 * (δ + M0 ^ 2)) := by ring
            _ ≤ C_jac * (Cφ0 ^ 2 * (δ + M0 ^ 2)) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = C_jac * Cφ0 ^ 2 * (δ + M0 ^ 2) := by ring

/-- Exact linear-mode identification at the origin for the first harmonic `Z₁` on the square torus:
`∫_{-π}^π ∫_{P.E} P.p y * Z₁(x', y) * (∂_1 velKernel (-x', -y)).2 dy dx' = saddleCoeff (torusShear P) 1 μ q`. -/
lemma torus_linear_saddle_integral {P : Profile} (hP : P.IsTorus)
    {c μ : ℝ} (hc : 0 < c) (hU_lo : ∀ y ∈ P.Eplus, c ≤ torusU P y)
    (hU_odd : ∀ y, torusU P (-y) = -torusU P y)
    {q Pv : ℝ → ℝ} (hcrit : (torusShear P).IsCritical 1 0 μ q Pv)
    (hZ1_cd : ContDiffOn ℝ 1 (Z1 (torusShear P) 1 μ q Pv) (univ ×ˢ P.E)) :
    ∫ x' in (-π)..π, ∫ y in P.E,
      P.p y * Z1 (torusShear P) 1 μ q Pv (x', y) * (fderiv ℝ velKernel (-x', -y) (1, 0)).2 =
      saddleCoeff (torusShear P) 1 μ q := by
  set A : ℝ → ℝ := waveFre (torusShear P) 1 μ q Pv
  set B : ℝ → ℝ := waveFim (torusShear P) 1 μ q Pv
  have hA_odd : ∀ y, A (-y) = -A y := fun y => (waveF_parity (torusShear P) hU_odd 1 μ q Pv y).1
  have hB_even : ∀ y, B (-y) = B y := fun y => (waveF_parity (torusShear P) hU_odd 1 μ q Pv y).2
  have hA_cd : ContDiffOn ℝ 1 A P.E := by
    have hcomp := hZ1_cd.comp (contDiffOn_const (c := (0 : ℝ)) |>.prodMk contDiffOn_id) fun y hy => ⟨trivial, hy⟩
    exact hcomp.neg.congr fun y _ => by simp [Z1, A]
  have hB_cd : ContDiffOn ℝ 1 B P.E := by
    have hcomp := hZ1_cd.comp (contDiffOn_const (c := π / 2) |>.prodMk contDiffOn_id) fun y hy => ⟨trivial, hy⟩
    exact hcomp.congr fun y _ => by simp [Z1, B, Real.cos_pi_div_two, Real.sin_pi_div_two]
  let fA : ℝ → ℝ := torusExt P A
  let fB : ℝ → ℝ := torusExt P B
  have hfA_c1 : ContDiff ℝ 1 fA := torusExt_c1 hP hA_cd
  have hfB_c1 : ContDiff ℝ 1 fB := torusExt_c1 hP hB_cd
  have hfA_per : Function.Periodic fA (2 * π) := torusExt_periodic hP A
  have hfB_per : Function.Periodic fB (2 * π) := torusExt_periodic hP B
  let f_lin : ℝ × ℝ → ℝ := fun w => -(Real.cos w.1 * fA w.2) + Real.sin w.1 * fB w.2
  have hf_c1 : ContDiff ℝ 1 f_lin :=
    (((Real.contDiff_cos.comp contDiff_fst).of_le le_top).mul (hfA_c1.comp contDiff_snd)).neg.add
      (((Real.contDiff_sin.comp contDiff_fst).of_le le_top).mul (hfB_c1.comp contDiff_snd))
  have hf_per : Periodic2 f_lin := fun x y =>
    ⟨by simp [f_lin, Real.cos_add_two_pi, Real.sin_add_two_pi], by simp [f_lin, hfA_per y, hfB_per y]⟩
  -- Explicit velocity `v_lin` satisfying `IsSQGVelocity f_lin v_lin` (adapted at `k = 1` from `torus_mode_vel`)!
  let v_lin : ℝ × ℝ → ℝ × ℝ := fun w =>
    (Real.cos w.1 * WaveFourier.gkerTRawConv 1 (deriv fA) w.2 -
     Real.sin w.1 * WaveFourier.gkerTRawConv 1 (deriv fB) w.2,
     Real.sin w.1 * WaveFourier.gkerTRawConv 1 fA w.2 +
     Real.cos w.1 * WaveFourier.gkerTRawConv 1 fB w.2)
  have hmemLp_cont : ∀ g : ℝ → ℝ, Continuous g → MemLp g 2 (volume.restrict (Icc (-π) π)) := fun g hg => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
    exact (memLp_const (max M 0)).mono' hg.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t ht => (hM t ht).trans (le_max_left _ _)))
  have hfA_memLp : MemLp fA 2 (volume.restrict (Icc (-π) π)) := hmemLp_cont fA hfA_c1.continuous
  have hfB_memLp : MemLp fB 2 (volume.restrict (Icc (-π) π)) := hmemLp_cont fB hfB_c1.continuous
  have hfA'_memLp : MemLp (deriv fA) 2 (volume.restrict (Icc (-π) π)) := hmemLp_cont _ (hfA_c1.continuous_deriv le_rfl)
  have hfB'_memLp : MemLp (deriv fB) 2 (volume.restrict (Icc (-π) π)) := hmemLp_cont _ (hfB_c1.continuous_deriv le_rfl)
  have hGA_c := WaveFourier.continuous_gkerTRawConv one_pos hfA_memLp
  have hGB_c := WaveFourier.continuous_gkerTRawConv one_pos hfB_memLp
  have hGA'_c := WaveFourier.continuous_gkerTRawConv one_pos hfA'_memLp
  have hGB'_c := WaveFourier.continuous_gkerTRawConv one_pos hfB'_memLp
  have hGA_p := WaveFourier.periodic_gkerTRawConv 1 fA
  have hGB_p := WaveFourier.periodic_gkerTRawConv 1 fB
  have hGA'_p := WaveFourier.periodic_gkerTRawConv 1 (deriv fA)
  have hGB'_p := WaveFourier.periodic_gkerTRawConv 1 (deriv fB)
  have hv_sqg : IsSQGVelocity f_lin v_lin := by
    have hfc_sep : ∀ (w : ℝ → ℂ) (g : ℝ → ℝ), Continuous w → Continuous g → Function.Periodic g (2 * π) →
        ∀ m : ℤ × ℤ, fourierCoeff (fun q => w q.1 * (g q.2 : ℂ)) m =
          (((2 * π : ℝ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (m.1 : ℂ) * x) * w x) *
          WaveFourier.fcoeff (fun y => (g y : ℂ)) m.2 := fun w g _ _ hgp m => by
      unfold fourierCoeff WaveFourier.fcoeff
      have hfact : ∀ x : ℝ, (∫ y in (0 : ℝ)..(2 * π),
          Complex.exp (-Complex.I * ((m.1 : ℂ) * x + (m.2 : ℂ) * y)) * (w x * (g y : ℂ))) =
          (Complex.exp (-Complex.I * (m.1 : ℂ) * x) * w x) *
            ∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (m.2 : ℂ) * y) * (g y : ℂ) := fun x => by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun y _ => ?_
        rw [show -Complex.I * ((m.1 : ℂ) * x + (m.2 : ℂ) * y) =
          (-Complex.I * (m.1 : ℂ) * x) + (-Complex.I * (m.2 : ℂ) * y) by ring, Complex.exp_add]; ring
      have hper_y : Function.Periodic (fun y : ℝ => Complex.exp (-Complex.I * (m.2 : ℂ) * y) * (g y : ℂ)) (2 * π) := fun y => by
        have he : Complex.exp (-Complex.I * (m.2 : ℂ) * ((y + 2 * π : ℝ) : ℂ)) = Complex.exp (-Complex.I * (m.2 : ℂ) * y) := by
          rw [show -Complex.I * (m.2 : ℂ) * ((y + 2 * π : ℝ) : ℂ) =
            (-Complex.I * (m.2 : ℂ) * y) + ((-m.2 : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        change Complex.exp (-Complex.I * (m.2 : ℂ) * ((y + 2 * π : ℝ) : ℂ)) * (g (y + 2 * π) : ℂ) = _
        rw [he, hgp y]
      have hshift_y : (∫ y in (0 : ℝ)..(2 * π), Complex.exp (-Complex.I * (m.2 : ℂ) * y) * (g y : ℂ)) =
          ∫ y in (-π)..π, (g y : ℂ) * Complex.exp (-Complex.I * (m.2 : ℂ) * y) := by
        have h1 := hper_y.intervalIntegral_add_eq (t := 0) (s := -π)
        rw [zero_add, show -π + 2 * π = π by ring] at h1
        rw [h1]; exact intervalIntegral.integral_congr fun y _ => mul_comm _ _
      simp_rw [hfact, intervalIntegral.integral_mul_const, hshift_y]
      push_cast; rw [sq, mul_inv]; ring
    have hexp_int : ∀ a : ℤ, ((2 * π : ℝ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * π),
        Complex.exp (Complex.I * (a : ℂ) * x) = if a = 0 then 1 else 0 := fun a => by
      by_cases ha : a = 0
      · subst ha; simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
          intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, ite_true]
        have hne : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
        rw [inv_mul_cancel₀ hne]
      · simp only [ha, ite_false]
        have ha' : (Complex.I * (a : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr ha)
        have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (Complex.I * (a : ℂ))⁻¹ * Complex.exp (Complex.I * (a : ℂ) * s))
            (Complex.exp (Complex.I * (a : ℂ) * t)) t := fun t => by
          have h1 : HasDerivAt (fun s : ℝ => (Complex.I * (a : ℂ)) * (s : ℂ)) (Complex.I * (a : ℂ)) t := by
            simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
              (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (a : ℂ))
          exact (h1.cexp.const_mul (Complex.I * (a : ℂ))⁻¹).congr_deriv (by field_simp [ha'])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
          (Continuous.intervalIntegrable (by fun_prop) 0 (2 * π))]
        have he : Complex.exp (Complex.I * (a : ℂ) * ((2 * π : ℝ) : ℂ)) = 1 := by
          rw [show Complex.I * (a : ℂ) * ((2 * π : ℝ) : ℂ) = (a : ℂ) * (2 * π * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I a
        rw [he]; simp
    have hIcos : ∀ m1 : ℤ, ((2 * π : ℝ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * (m1 : ℂ) * x) * (Real.cos x : ℂ) =
        if m1 = 1 then (1 / 2 : ℂ) else if m1 = -1 then (1 / 2 : ℂ) else 0 := fun m1 => by
      have hrew : ∀ x : ℝ, Complex.exp (-Complex.I * (m1 : ℂ) * x) * (Real.cos x : ℂ) =
          (1 / 2 : ℂ) * Complex.exp (Complex.I * ((1 - m1 : ℤ) : ℂ) * x) +
          (1 / 2 : ℂ) * Complex.exp (Complex.I * ((-1 - m1 : ℤ) : ℂ) * x) := fun x => by
        rw [Complex.ofReal_cos, Complex.cos]
        push_cast
        have h1 : Complex.exp (-Complex.I * (m1 : ℂ) * x) * Complex.exp ((x : ℂ) * Complex.I) =
            Complex.exp (Complex.I * ((1 : ℂ) - (m1 : ℂ)) * x) := by rw [← Complex.exp_add]; congr 1; ring
        have h2 : Complex.exp (-Complex.I * (m1 : ℂ) * x) * Complex.exp (-(x : ℂ) * Complex.I) =
            Complex.exp (Complex.I * (-(1 : ℂ) - (m1 : ℂ)) * x) := by rw [← Complex.exp_add]; congr 1; ring
        rw [mul_div_assoc', mul_add, h1, h2]; ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add,
        ← mul_assoc, mul_comm (((2 * π : ℝ) : ℂ)⁻¹) (1 / 2 : ℂ), mul_assoc, hexp_int (1 - m1),
        ← mul_assoc, mul_comm (((2 * π : ℝ) : ℂ)⁻¹) (1 / 2 : ℂ), mul_assoc, hexp_int (-1 - m1)]
      by_cases h1 : m1 = 1
      · subst h1; simp
      · by_cases h2 : m1 = -1
        · subst h2; simp
        · have ha : (1 - m1 : ℤ) ≠ 0 := by omega
          have hb : (-1 - m1 : ℤ) ≠ 0 := by omega
          simp [h1, h2, ha, hb]
    have hIsin : ∀ m1 : ℤ, ((2 * π : ℝ) : ℂ)⁻¹ * ∫ x in (0 : ℝ)..(2 * π),
        Complex.exp (-Complex.I * (m1 : ℂ) * x) * (Real.sin x : ℂ) =
        if m1 = 1 then (-Complex.I / 2 : ℂ) else if m1 = -1 then (Complex.I / 2 : ℂ) else 0 := fun m1 => by
      have hrew : ∀ x : ℝ, Complex.exp (-Complex.I * (m1 : ℂ) * x) * (Real.sin x : ℂ) =
          (-Complex.I / 2 : ℂ) * Complex.exp (Complex.I * ((1 - m1 : ℤ) : ℂ) * x) +
          (Complex.I / 2 : ℂ) * Complex.exp (Complex.I * ((-1 - m1 : ℤ) : ℂ) * x) := fun x => by
        rw [Complex.ofReal_sin, Complex.sin]
        push_cast
        have h1 : Complex.exp (-Complex.I * (m1 : ℂ) * x) * Complex.exp ((x : ℂ) * Complex.I) =
            Complex.exp (Complex.I * ((1 : ℂ) - (m1 : ℂ)) * x) := by rw [← Complex.exp_add]; congr 1; ring
        have h2 : Complex.exp (-Complex.I * (m1 : ℂ) * x) * Complex.exp (-(x : ℂ) * Complex.I) =
            Complex.exp (Complex.I * (-(1 : ℂ) - (m1 : ℂ)) * x) := by rw [← Complex.exp_add]; congr 1; ring
        rw [mul_div_assoc', ← mul_assoc, mul_sub, h2, h1]; ring
      simp_rw [hrew]
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add,
        ← mul_assoc, mul_comm (((2 * π : ℝ) : ℂ)⁻¹) (-Complex.I / 2 : ℂ), mul_assoc, hexp_int (1 - m1),
        ← mul_assoc, mul_comm (((2 * π : ℝ) : ℂ)⁻¹) (Complex.I / 2 : ℂ), mul_assoc, hexp_int (-1 - m1)]
      by_cases h1 : m1 = 1
      · subst h1; simp
      · by_cases h2 : m1 = -1
        · subst h2; simp
        · have ha : (1 - m1 : ℤ) ≠ 0 := by omega
          have hb : (-1 - m1 : ℤ) ≠ 0 := by omega
          simp [h1, h2, ha, hb]
    have hfcoeff_deriv : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → Function.Periodic g (2 * π) → ∀ n : ℤ,
        WaveFourier.fcoeff (fun y => ((deriv g y : ℝ) : ℂ)) n =
          Complex.I * (n : ℂ) * WaveFourier.fcoeff (fun y => (g y : ℂ)) n := fun g hg hgp n => by
      unfold WaveFourier.fcoeff
      have hprod : ∀ y : ℝ, HasDerivAt (fun t : ℝ => (g t : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * t))
          (((deriv g y : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y) +
            (-Complex.I * (n : ℂ)) * ((g y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y))) y := fun y => by
        have h1 : HasDerivAt (fun t : ℝ => (-Complex.I * (n : ℂ)) * (t : ℂ)) (-Complex.I * (n : ℂ)) y := by
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
            (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I * (n : ℂ))
        have h2 : HasDerivAt (fun t : ℝ => (g t : ℂ)) ((deriv g y : ℝ) : ℂ) y :=
          ((hg.differentiable one_ne_zero y).hasDerivAt).ofReal_comp
        exact (h2.mul h1.cexp).congr_deriv (by ring)
      have hint1 : IntervalIntegrable (fun y : ℝ => ((deriv g y : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y)) volume (-π) π :=
        (Continuous.intervalIntegrable ((Complex.continuous_ofReal.comp (hg.continuous_deriv le_rfl)).mul (by fun_prop)) (-π) π)
      have hint2 : IntervalIntegrable (fun y : ℝ => (-Complex.I * (n : ℂ)) * ((g y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y))) volume (-π) π :=
        (Continuous.intervalIntegrable (by fun_prop) (-π) π)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hprod y) (hint1.add hint2)
      have he2pi : Complex.exp (-Complex.I * (n : ℂ) * (π : ℂ)) = Complex.exp (-Complex.I * (n : ℂ) * ((-π : ℝ) : ℂ)) := by
        rw [show -Complex.I * (n : ℂ) * (π : ℂ) =
          (-Complex.I * (n : ℂ) * ((-π : ℝ) : ℂ)) + ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hbdry : (g π : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (π : ℂ)) -
          (g (-π) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * ((-π : ℝ) : ℂ)) = 0 := by
        have hgpi : g π = g (-π) := by simpa [show -π + 2 * π = π by ring] using hgp (-π)
        rw [he2pi, hgpi, sub_self]
      rw [hbdry, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
      have hsol : ∫ y in (-π)..π, ((deriv g y : ℝ) : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y) =
          (Complex.I * (n : ℂ)) * ∫ y in (-π)..π, (g y : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * y) := by
        linear_combination hftc
      rw [hsol]; ring
    have hfc_f : ∀ m : ℤ × ℤ, fourierCoeff (fun q => (f_lin q : ℂ)) m =
        -(if m.1 = 1 then (1 / 2 : ℂ) else if m.1 = -1 then (1 / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (fA y : ℂ)) m.2 +
        (if m.1 = 1 then (-Complex.I / 2 : ℂ) else if m.1 = -1 then (Complex.I / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (fB y : ℂ)) m.2 := fun m => by
      have heq : (fun q => (f_lin q : ℂ)) =
          fun q => -((Real.cos q.1 : ℂ) * (fA q.2 : ℂ)) + (Real.sin q.1 : ℂ) * (fB q.2 : ℂ) := funext fun q => by simp [f_lin]
      rw [heq, fourierCoeff_add (by fun_prop) (by fun_prop), fourierCoeff_neg,
        hfc_sep (fun x => (Real.cos x : ℂ)) fA (by fun_prop) hfA_c1.continuous hfA_per,
        hfc_sep (fun x => (Real.sin x : ℂ)) fB (by fun_prop) hfB_c1.continuous hfB_per,
        hIcos m.1, hIsin m.1]; ring
    have hfc_v1 : ∀ m : ℤ × ℤ, fourierCoeff (fun q => ((v_lin q).1 : ℂ)) m =
        (if m.1 = 1 then (1 / 2 : ℂ) else if m.1 = -1 then (1 / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv 1 (deriv fA) y : ℂ)) m.2 -
        (if m.1 = 1 then (-Complex.I / 2 : ℂ) else if m.1 = -1 then (Complex.I / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv 1 (deriv fB) y : ℂ)) m.2 := fun m => by
      have heq : (fun q => ((v_lin q).1 : ℂ)) =
          fun q => (Real.cos q.1 : ℂ) * (WaveFourier.gkerTRawConv 1 (deriv fA) q.2 : ℂ) -
            (Real.sin q.1 : ℂ) * (WaveFourier.gkerTRawConv 1 (deriv fB) q.2 : ℂ) := funext fun q => by simp [v_lin]
      rw [heq, fourierCoeff_sub (by fun_prop) (by fun_prop),
        hfc_sep (fun x => (Real.cos x : ℂ)) _ (by fun_prop) hGA'_c hGA'_p,
        hfc_sep (fun x => (Real.sin x : ℂ)) _ (by fun_prop) hGB'_c hGB'_p,
        hIcos m.1, hIsin m.1]
    have hfc_v2 : ∀ m : ℤ × ℤ, fourierCoeff (fun q => ((v_lin q).2 : ℂ)) m =
        (if m.1 = 1 then (-Complex.I / 2 : ℂ) else if m.1 = -1 then (Complex.I / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv 1 fA y : ℂ)) m.2 +
        (if m.1 = 1 then (1 / 2 : ℂ) else if m.1 = -1 then (1 / 2 : ℂ) else 0) *
          WaveFourier.fcoeff (fun y => (WaveFourier.gkerTRawConv 1 fB y : ℂ)) m.2 := fun m => by
      have heq : (fun q => ((v_lin q).2 : ℂ)) =
          fun q => (Real.sin q.1 : ℂ) * (WaveFourier.gkerTRawConv 1 fA q.2 : ℂ) +
            (Real.cos q.1 : ℂ) * (WaveFourier.gkerTRawConv 1 fB q.2 : ℂ) := funext fun q => by simp [v_lin]
      rw [heq, fourierCoeff_add (by fun_prop) (by fun_prop),
        hfc_sep (fun x => (Real.sin x : ℂ)) _ (by fun_prop) hGA_c hGA_p,
        hfc_sep (fun x => (Real.cos x : ℂ)) _ (by fun_prop) hGB_c hGB_p,
        hIsin m.1, hIcos m.1]
    refine ⟨Continuous.prodMk
      (((Real.continuous_cos.comp continuous_fst).mul (hGA'_c.comp continuous_snd)).sub
        ((Real.continuous_sin.comp continuous_fst).mul (hGB'_c.comp continuous_snd)))
      (((Real.continuous_sin.comp continuous_fst).mul (hGA_c.comp continuous_snd)).add
        ((Real.continuous_cos.comp continuous_fst).mul (hGB_c.comp continuous_snd))),
      fun x y => ⟨by simp [v_lin, Real.cos_add_two_pi, Real.sin_add_two_pi],
        by simp [v_lin, hGA_p y, hGB_p y, hGA'_p y, hGB'_p y]⟩,
      by change fourierCoeff _ (0, 0) = 0; rw [hfc_v1 (0, 0)]; simp,
      by change fourierCoeff _ (0, 0) = 0; rw [hfc_v2 (0, 0)]; simp, fun m _ => ?_⟩
    have hrpow_inv : (((1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ))) = (√(1 + (m.2 : ℝ) ^ 2))⁻¹ := by
      rw [one_pow, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
    rw [hfc_v1 m, hfc_v2 m, hfc_f m,
      WaveFourier.fcoeff_gkerTRawConv one_pos hfA'_memLp m.2,
      WaveFourier.fcoeff_gkerTRawConv one_pos hfB'_memLp m.2,
      WaveFourier.fcoeff_gkerTRawConv one_pos hfA_memLp m.2,
      WaveFourier.fcoeff_gkerTRawConv one_pos hfB_memLp m.2,
      hfcoeff_deriv fA hfA_c1 hfA_per m.2, hfcoeff_deriv fB hfB_c1 hfB_per m.2, hrpow_inv]
    by_cases hm1 : m.1 = 1
    · rw [hm1]; simp only [ite_true, Int.cast_one, one_pow, Complex.ofReal_inv]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      constructor
      · ring
      · linear_combination (2⁻¹ * (√(1 + (m.2 : ℝ) ^ 2) : ℂ)⁻¹ *
          WaveFourier.fcoeff (fun y => (fB y : ℂ)) m.2) * hI2
    · by_cases hm2 : m.1 = -1
      · rw [hm2]; simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false, ite_true, Int.cast_neg,
          Int.cast_one, neg_sq, one_pow, Complex.ofReal_inv]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        constructor
        · ring
        · linear_combination (2⁻¹ * (√(1 + (m.2 : ℝ) ^ 2) : ℂ)⁻¹ *
            WaveFourier.fcoeff (fun y => (fB y : ℂ)) m.2) * hI2
      · simp [hm1, hm2]
  -- Now compare the two formulas for `(fderiv ℝ v_lin 0 (1, 0)).2`!
  have hf_zero : ∀ w : ℝ × ℝ, |w.2| ≤ P.lo / 2 → f_lin w = 0 := fun w hw => by
    have hnot : w.2 ∉ P.E := fun h => by linarith [h.1, hP.lo_pos]
    have hcc : w.2 ∈ Icc (-π) π := abs_le.mp (by linarith [hP.lo_pos, hP.lo_lt_hi, hP.hi_lt_pi])
    have h1 : fA w.2 = 0 := by dsimp only [fA]; rw [torusExt_eq_on_Icc hP A hcc]; simp [hnot]
    have h2 : fB w.2 = 0 := by dsimp only [fB]; rw [torusExt_eq_on_Icc hP B hcc]; simp [hnot]
    simp [f_lin, h1, h2]
  have hfd_v := (hasFDerivAt_and_trace_vel_zero_of_zero_strip (by linarith [hP.lo_pos])
    (by linarith [hP.lo_pos, hP.lo_lt_hi, hP.hi_lt_pi]) hf_c1 hf_per hv_sqg hf_zero).1
  -- On one hand: `(fderiv ℝ v_lin 0 (1, 0)).2 = gkerTRawConv 1 fA 0`!
  have hLHS_v : (fderiv ℝ v_lin 0 (1, 0)).2 = WaveFourier.gkerTRawConv 1 fA 0 := by
    have hline : HasDerivAt (fun x : ℝ => (v_lin (x, 0)).2) (WaveFourier.gkerTRawConv 1 fA 0) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => Real.sin x * WaveFourier.gkerTRawConv 1 fA 0 +
          Real.cos x * WaveFourier.gkerTRawConv 1 fB 0)
          (Real.cos 0 * WaveFourier.gkerTRawConv 1 fA 0 + (-Real.sin 0) * WaveFourier.gkerTRawConv 1 fB 0) 0 :=
        ((Real.hasDerivAt_sin 0).mul_const _).add ((Real.hasDerivAt_cos 0).mul_const _)
      simpa only [Real.cos_zero, Real.sin_zero, one_mul, neg_zero, zero_mul, add_zero] using h1
    have hcomp : HasDerivAt (fun x : ℝ => (v_lin (x, 0)).2) (fderiv ℝ v_lin 0 (1, 0)).2 0 := by
      have hfd_v0 : HasFDerivAt v_lin (fderiv ℝ v_lin 0) ((0 : ℝ), (0 : ℝ)) := hfd_v.differentiableAt.hasFDerivAt
      have h1 := HasFDerivAt.comp (g := v_lin) (f := fun x : ℝ => (x, (0 : ℝ))) (0 : ℝ) hfd_v0
        ((hasFDerivAt_id (0 : ℝ)).prodMk (hasFDerivAt_const (0 : ℝ) (0 : ℝ)))
      have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (0 : ℝ) h1
      simpa [Function.comp_def] using h2.hasDerivAt
    exact hcomp.unique hline
  -- On the other hand: `(fderiv ℝ v_lin 0 (1, 0)).2 = ∫_{-π}^π ∫_{P.E} P.p y * Z1(x', y) * (fderiv velKernel (-x', -y) (1, 0)).2`!
  have hRHS_v : (fderiv ℝ v_lin 0 (1, 0)).2 =
      ∫ x' in (-π)..π, ∫ y in P.E, P.p y * Z1 (torusShear P) 1 μ q Pv (x', y) *
        (fderiv ℝ velKernel (-x', -y) (1, 0)).2 := by
    rw [hfd_v.fderiv]
    set L_ev : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) (1, 0))
    set S0 : Set (ℝ × ℝ) := cell ∩ {w | P.lo / 2 ≤ |w.2|}
    have hS0_comp : IsCompact S0 := isCompact_cell.inter_right (isClosed_le continuous_const (continuous_abs.comp continuous_snd))
    have hS0_meas : MeasurableSet S0 :=
      measurableSet_cell.inter (measurableSet_le measurable_const (measurable_abs.comp measurable_snd))
    have hopen_off : IsOpen offLattice := isOpen_offLattice
    have hS0_sub : ∀ w ∈ S0, -w ∈ offLattice := fun w hw =>
      offLattice_of_snd_bounds (r := P.lo / 2) (by linarith [hP.lo_pos])
        (by rw [Prod.snd_neg, abs_neg]; exact hw.2)
        (by rw [Prod.snd_neg, abs_neg]; have := abs_le.mpr hw.1.2; linarith [pi_pos])
    have hk'_cont : ContinuousOn (fun w => fderiv ℝ velKernel (-w)) S0 :=
      (velKernel_contDiffOn.continuousOn_fderiv_of_isOpen hopen_off (by simp)).comp continuous_neg.continuousOn hS0_sub
    have hint_cell : IntegrableOn (fun w => f_lin w • fderiv ℝ velKernel (-w)) cell := by
      have hI_S0 : IntegrableOn (fun w => f_lin w • fderiv ℝ velKernel (-w)) S0 volume :=
        (hf_c1.continuous.continuousOn.smul hk'_cont).integrableOn_compact hS0_comp
      rw [← integrable_indicator_iff measurableSet_cell]
      rw [← integrable_indicator_iff hS0_meas] at hI_S0
      refine hI_S0.congr (Eventually.of_forall fun w => ?_)
      by_cases hwC : w ∈ cell
      · by_cases hwS : w ∈ S0
        · simp [hwC, hwS]
        · have hlt : |w.2| < P.lo / 2 := by by_contra hge; push Not at hge; exact hwS ⟨hwC, hge⟩
          simp [hwC, hwS, hf_zero w hlt.le]
      · simp [hwC, show w ∉ S0 from fun h => hwC h.1]
    have hcomm := L_ev.integral_comp_comm hint_cell
    change L_ev (∫ w in cell, f_lin w • fderiv ℝ velKernel (-w)) = _
    rw [← hcomm]
    have hint_sc : IntegrableOn (fun w : ℝ × ℝ => f_lin w * (fderiv ℝ velKernel (-w) (1, 0)).2) cell :=
      (L_ev.integrable_comp hint_cell).congr (Eventually.of_forall fun w => by
        show L_ev (f_lin w • fderiv ℝ velKernel (-w)) = f_lin w * (fderiv ℝ velKernel (-w) (1, 0)).2
        simp [L_ev, smul_eq_mul])
    have heq_f : (fun w => L_ev (f_lin w • fderiv ℝ velKernel (-w))) =
        fun w => f_lin w * (fderiv ℝ velKernel (-w) (1, 0)).2 := funext fun w => by simp [L_ev, smul_eq_mul]
    rw [heq_f, show cell = Icc (-π) π ×ˢ Icc (-π) π from rfl, Measure.volume_eq_prod, ← Measure.prod_restrict,
      MeasureTheory.integral_prod _ (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    refine intervalIntegral.integral_congr fun x' _ => ?_
    have hE_meas : MeasurableSet P.E :=
      (measurableSet_le measurable_const measurable_abs).inter (measurableSet_le measurable_abs measurable_const)
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator hE_meas]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hyE : y ∈ P.E
    · have hyI : y ∈ Icc (-π) π := abs_le.mp (hyE.2.trans hP.hi_lt_pi.le)
      simp only [indicator_of_mem hyI, indicator_of_mem hyE]
      have hfA_y : fA y = P.p y * A y := by
        dsimp only [fA]; rw [torusExt_eq_on_Icc hP A hyI]; simp [hyE]
      have hfB_y : fB y = P.p y * B y := by
        dsimp only [fB]; rw [torusExt_eq_on_Icc hP B hyI]; simp [hyE]
      dsimp only [f_lin, Z1, A, B]
      rw [hfA_y, hfB_y]; simp only [Prod.neg_mk]; ring
    · by_cases hyI : y ∈ Icc (-π) π
      · simp only [indicator_of_mem hyI, indicator_of_notMem hyE]
        have hfA_y : fA y = 0 := by dsimp only [fA]; rw [torusExt_eq_on_Icc hP A hyI]; simp [hyE]
        have hfB_y : fB y = 0 := by dsimp only [fB]; rw [torusExt_eq_on_Icc hP B hyI]; simp [hyE]
        simp [f_lin, hfA_y, hfB_y]
      · simp [hyI, hyE]
  -- Finally identify `gkerTRawConv 1 fA 0 = saddleCoeff (torusShear P) 1 μ q`!
  rw [← hRHS_v, hLHS_v]
  have hfA_even : ∀ y, fA (-y) = fA y := fun y => by
    classical
    have hcc : ∀ t, t ∈ Icc (-π) π → fA t = if t ∈ P.E then P.p t * A t else 0 :=
      fun t ht => torusExt_eq_on_Icc hP A ht
    -- Reduce by `2π`-periodicity of `fA`!
    set r := toIocMod Real.two_pi_pos (-π) y
    have hr : r ∈ Ioc (-π) π := by
      have := toIocMod_mem_Ioc Real.two_pi_pos (-π) y
      rwa [show -π + 2 * π = π by ring] at this
    have hk := toIocMod_sub_self Real.two_pi_pos (-π) y
    set k : ℤ := toIocDiv Real.two_pi_pos (-π) y
    rw [zsmul_eq_mul, Int.cast_neg] at hk
    have hy_eq : y = r + (k : ℝ) * (2 * π) := by dsimp only [r] at hk ⊢; linarith
    have hny_eq : -y = -r + ((-k : ℤ) : ℝ) * (2 * π) := by rw [hy_eq]; push_cast; ring
    rw [hny_eq, hy_eq, hfA_per.int_mul k r, hfA_per.int_mul (-k) (-r)]
    have hr_cc : r ∈ Icc (-π) π := ⟨hr.1.le, hr.2⟩
    have hnr_cc : -r ∈ Icc (-π) π := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    rw [hcc (-r) hnr_cc, hcc r hr_cc]
    have hE_iff : (-r ∈ P.E) ↔ (r ∈ P.E) := by simp [Profile.E]
    by_cases hrE : r ∈ P.E
    · simp only [hrE, hE_iff.mpr hrE, ite_true, Profile.p, Real.sign_neg, hP.φ_even, hA_odd r]; ring
    · simp [hrE, mt hE_iff.mp hrE]
  have hsupp_fA : ∀ y ∈ Icc (-π) π, y ∉ Icc (-P.hi) (-P.lo) → y ∉ Icc P.lo P.hi → fA y = 0 := fun y hy h1 h2 => by
    dsimp only [fA]
    rw [torusExt_eq_on_Icc hP A hy]
    have hnot : y ∉ P.E := by rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact not_or.mpr ⟨h1, h2⟩
    simp [hnot]
  have hK_int : ∀ y : ℝ, IntervalIntegrable (fun y' => WaveFourier.gkerTRaw 1 (y - y') * fA y') volume (-π) π := fun y => by
    have hm1c := WaveFourier.gkerTRaw_sub_memLp one_pos y
    have hm1 : MemLp (fun y' => WaveFourier.gkerTRaw 1 (y - y')) 2 (volume.restrict (Icc (-π) π)) :=
      hm1c.mono
        (by simpa only [Function.comp_def, Complex.ofReal_re] using
          Complex.continuous_re.comp_aestronglyMeasurable hm1c.aestronglyMeasurable)
        (Eventually.of_forall fun y' => by rw [Complex.norm_real])
    have hi : IntegrableOn (fun y' => WaveFourier.gkerTRaw 1 (y - y') * fA y') (Icc (-π) π) :=
      hm1.integrable_mul hfA_memLp
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [pi_pos])).mpr hi
  unfold WaveFourier.gkerTRawConv
  rw [WaveZ1.integral_even_kernel_even_fun hP.lo_pos hP.lo_lt_hi.le hP.hi_lt_pi.le
    (WaveFourier.gkerTRaw_even 1) hfA_even hsupp_fA hK_int 0]
  simp only [abs_zero]
  unfold saddleCoeff Shear.Gev torusShear
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  -- Pointwise a.e. equality on `Eplus = Icc P.lo P.hi`: `P.p y * A y = μ * (P.φ y * q y)`!
  have hpA_ae : ∀ᵐ y ∂(volume.restrict P.Eplus), P.p y * A y = μ * (P.φ y * q y) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hcrit.eqD, hcrit.eqK] with y hy hD hK
    have hy_pos : 0 < y := lt_of_lt_of_le hP.lo_pos hy.1
    have hU_pos : 0 < torusU P y := lt_of_lt_of_le hc (hU_lo y hy)
    have hUB : |(torusShear P).UB 0 y| = torusU P y := by
      simp only [torusShear, Shear.UB, zero_mul, add_zero, abs_of_pos hU_pos]
    simp only [Shear.opD, Shear.opK, hUB] at hD hK
    dsimp only [torusShear] at hD hK
    have hp_y : P.p y = P.φ y ^ 2 := by simp [Profile.p, Real.sign_of_pos hy_pos]
    have hμ0 : 0 < μ := hcrit.z_pos
    have hden : torusU P y ^ 2 + μ ^ 2 ≠ 0 := by positivity
    dsimp only [A, waveFre, torusShear]
    rw [abs_of_pos hy_pos, Real.sign_of_pos hy_pos, one_mul, hp_y, mul_div_assoc', div_eq_iff hden]
    linear_combination -(μ * P.φ y * torusU P y) * hD + (μ ^ 2 * P.φ y) * hK
  rw [intervalIntegral.integral_of_le hP.lo_lt_hi.le, intervalIntegral.integral_of_le hP.lo_lt_hi.le,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hpA_ae] with y hy heq
  have hy_cc : y ∈ Icc (-π) π := ⟨by linarith [hy.1, hP.lo_pos, pi_pos], by linarith [hy.2, hP.hi_lt_pi]⟩
  have hy_E : y ∈ P.E := by rw [WaveCosine.profile_E_eq_union hP.lo_pos]; exact Or.inr hy
  have hfA_y : fA y = P.p y * A y := by dsimp only [fA]; rw [torusExt_eq_on_Icc hP A hy_cc]; simp [hy_E]
  rw [hfA_y, heq]
  have hgk : WaveFourier.gkerTRaw 1 (0 - y) + WaveFourier.gkerTRaw 1 (0 + y) =
      gkerT 1 (0 - y) + gkerT 1 (0 + y) := rfl
  rw [hgk]; ring

/-! ### Section 4: Assembly of Proposition 2.2 (`first_strip_of_first_graph`) -/

/-- Type of `SQG.first_graph` (`Sqg/Strip/Nonlinear.lean:296–334`), factored so `FirstStrip.lean`
stays strictly upstream of `Nonlinear.lean` and proves `first_strip` with zero `sorry`s! -/
def FirstGraphType : Prop :=
  ∀ {a c C μ₀ : ℝ} {fam : ℝ → Profile}, SquareFam a c C μ₀ fam →
    ∀ (c₁ : ℝ) (Cs : ℕ → ℝ), 0 < c₁ → ∀ (i : ℕ),
      ∃ Ci L₀ : ℝ, ∀ L1 : ℝ, L₀ ≤ L1 → ∀ q Pv : ℝ → ℝ, TunedT fam (level L1 1).L q Pv →
        ∃ (Z0 : ℝ × ℝ → ℝ) (Zs : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ)
          (us : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ),
          SmoothBdd (fam ((level L1 1).L ^ 12)⁻¹) Z0 ∧ OddGraph Z0 ∧ PerX 1 Z0 ∧
          ContDiff ℝ ∞ (graphScalarT (fam ((level L1 1).L ^ 12)⁻¹) Z0) ∧
          (∀ V, TorusField (Params.T L1) V →
            FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
            (∀ p : ℝ × ℝ, p.2 ∈ (fam ((level L1 1).L ^ 12)⁻¹).E →
              Zs V (-Params.T L1) p = Z0 p) ∧
            ContDiffOn ℝ 1 (fun x : ℝ × (ℝ × ℝ) => Zs V x.1 x.2)
              (Icc (-Params.T L1) 0 ×ˢ (univ ×ˢ (fam ((level L1 1).L ^ 12)⁻¹).E)) ∧
            (∀ s ∈ Icc (-Params.T L1) 0, PerX 1 (Zs V s) ∧ OddGraph (Zs V s)) ∧
            IsGraphSolT (fam ((level L1 1).L ^ 12)⁻¹) (Icc (-Params.T L1) 0)
              (fun s => V (s + Params.T L1)) (Zs V) (us V) ∧
            (∀ s ∈ Icc (-Params.T L1) 0,
              CmLe (fam ((level L1 1).L ^ 12)⁻¹) i
                (fun p => Zs V s p - (level L1 1).r 1 s *
                  Z1 (torusShear (fam ((level L1 1).L ^ 12)⁻¹)) 1 ((level L1 1).L ^ 12)⁻¹ q Pv p)
                ((level L1 1).r 1 s / (level L1 1).L ^ 10)) ∧
            ∀ s ∈ Icc (-Params.T L1) 0,
              CmLe (fam ((level L1 1).L ^ 12)⁻¹) 1
                (fun p => derivWithin (fun σ => Zs V σ p) (Icc (-Params.T L1) 0) s)
                (Ci / (level L1 1).L ^ 22)) ∧
          ∀ (Vn : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ),
            (∀ n, TorusField (Params.T L1) (Vn n) ∧
              FieldBound (Params.T L1) (Vn n) (fun i => Cs i * exp (-c₁ * L1))) →
            TorusField (Params.T L1) V →
            FieldBound (Params.T L1) V (fun i => Cs i * exp (-c₁ * L1)) →
            TorusFieldTendsto (Params.T L1) Vn V →
            ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ s ∈ Icc (-Params.T L1) 0,
              CmLe (fam ((level L1 1).L ^ 12)⁻¹) i (fun p => Zs (Vn n) s p - Zs V s p) ε

set_option maxHeartbeats 1200000 in
/-- **Full proof of `SQG.first_strip` (Proposition 2.2) from `FirstGraphType` (`SQG.first_graph`)**.
Zero `sorry`s, strictly `[propext, Classical.choice, Quot.sound]`! -/
theorem first_strip_of_first_graph (hFG : FirstGraphType) :
    ∃ c₁ C₁ γ₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ 0 < γ₁ ∧
      ∀ W : WaveConsts, W.c = c₁ → W.C = C₁ → W.gamma ≤ γ₁ → FirstStripProp W := by
  obtain ⟨a, c, C, μ₀, fam, hF⟩ := square_tuning
  have ha : 0 < a := hF.a_pos
  have ha' : a < π / 4 := hF.a_lt
  have hc : 0 < c := hF.c_pos
  obtain ⟨c_s, C_s, L_s, hcs_pos, hsad_pos⟩ := saddle_positive_torus hF
  obtain ⟨C_Z1_raw, L_Z1, hZ1_bd⟩ := Z1_bounds_torus hF 1
  obtain ⟨L_tun, hLtun1, htun⟩ := exists_tunedT hF
  obtain ⟨Cφ0_raw, hCφ0_raw⟩ := hF.smooth 0
  obtain ⟨Cφ1_raw, hCφ1_raw⟩ := hF.smooth 1
  obtain ⟨C_vel, hCvel_pos, hvel_bd⟩ := vel_norm_le_of_fderiv_bound
  obtain ⟨C_drift, C_jac, hCd_pos, hCj_pos, hplat_jac⟩ := torus_graph_plateau_and_jac ha ha'
  set Cφ0 : ℝ := max Cφ0_raw 1
  set Cφ1 : ℝ := max Cφ1_raw 1
  set C_Z1 : ℝ := max C_Z1_raw 1
  have hCφ0 : 0 < Cφ0 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCφ1 : 0 < Cφ1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCZ1 : 0 < C_Z1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Universal `L^∞` bound on `torusU (fam μ)` via `vel_norm_le_of_fderiv_bound`!
  set M_U : ℝ := C_vel * Cφ0 ^ 2
  have hM_U : ∀ μ ∈ Ioc 0 μ₀, ∀ y : ℝ, |torusU (fam μ) y| ≤ M_U := fun μ hμ y => by
    have hP := hF.torus μ hμ
    have hb_cd : ContDiff ℝ 1 (fun w : ℝ × ℝ => (fam μ).b w.2) := (hP.b_smooth.of_le (by simp)).comp contDiff_snd
    have hb_per : Periodic2 (fun w : ℝ × ℝ => (fam μ).b w.2) := fun _ t => ⟨rfl, torus_b_periodic hP t⟩
    have hb_fd : ∀ z : ℝ × ℝ, ‖fderiv ℝ (fun w : ℝ × ℝ => (fam μ).b w.2) z‖ ≤ Cφ0 ^ 2 := fun z => by
      have hfd : HasFDerivAt (fun w : ℝ × ℝ => (fam μ).b w.2)
          ((deriv (fam μ).b z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
        have h1 := ((hP.b_smooth.differentiable (by simp) z.2).hasDerivAt.hasFDerivAt).comp z (hasFDerivAt_snd (𝕜 := ℝ))
        have hL : ContinuousLinearMap.toSpanSingleton ℝ (deriv (fam μ).b z.2) ∘SL ContinuousLinearMap.snd ℝ ℝ ℝ =
            (deriv (fam μ).b z.2) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
          ContinuousLinearMap.ext fun v => by simp [mul_comm]
        rwa [hL] at h1
      rw [hfd.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg Cφ0) fun v => ?_
      change |deriv (fam μ).b z.2 * v.2| ≤ Cφ0 ^ 2 * ‖v‖
      rw [abs_mul]
      have hderiv : |deriv (fam μ).b z.2| ≤ Cφ0 ^ 2 := by
        rw [hP.b_deriv z.2, abs_neg, abs_mul, abs_pow]
        have hs : |Real.sign (sin z.2)| ≤ 1 := by
          rcases lt_trichotomy (sin z.2) 0 with h | h | h
          · rw [Real.sign_of_neg h]; norm_num
          · rw [h, Real.sign_zero]; norm_num
          · rw [Real.sign_of_pos h]; norm_num
        have hφy : |(fam μ).φ z.2| ≤ Cφ0 :=
          (by simpa [iteratedDeriv_zero] using hCφ0_raw μ hμ z.2 : |(fam μ).φ z.2| ≤ Cφ0_raw).trans (le_max_left _ _)
        calc |Real.sign (sin z.2)| * |(fam μ).φ z.2| ^ 2 ≤ 1 * Cφ0 ^ 2 :=
              mul_le_mul hs (pow_le_pow_left₀ (abs_nonneg _) hφy 2) (sq_nonneg _) zero_le_one
          _ = Cφ0 ^ 2 := one_mul _
      exact mul_le_mul hderiv (by rw [← Real.norm_eq_abs]; exact norm_snd_le v) (abs_nonneg _) (sq_nonneg Cφ0)
    have hu := hvel_bd (fun w => (fam μ).b w.2) (fun w => (torusU (fam μ) w.2, 0)) (Cφ0 ^ 2)
      (sq_nonneg _) hb_cd hb_per (torusU_isSQGVelocity hP) hb_fd (0, y)
    exact (norm_fst_le (torusU (fam μ) y, (0 : ℝ))).trans hu
  -- Universal constants `C_Z_dot`, `C_lip`, `c_wav`, `C_wav`, `γ₁` (depending ONLY on `SquareFam`!)
  set M_Z : ℝ := C_Z1 + 1
  set C_du : ℝ := C_vel * (4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (2 * M_Z)
  set C_Z_dot : ℝ := C_du + 1 + (M_U + C_du + 1) * M_Z
  set C_lip : ℝ := C_jac * Cφ0 ^ 2 * C_Z_dot
  set C_diag : ℝ := C_jac * Cφ0 ^ 2 * M_Z
  set c_base : ℝ := min c c_s
  set C_base : ℝ := max C (max C_s 1)
  have hc_base : 0 < c_base := lt_min hc hcs_pos
  set c₁_out : ℝ := c_base / 2
  set C₁_out : ℝ := max (2 * C_base) (max C_diag C_lip)
  set γ₁_out : ℝ := a / 16
  have hc₁_pos : 0 < c₁_out := by positivity
  have hγ₁_pos : 0 < γ₁_out := by positivity
  have hcC_le : c₁_out ≤ C₁_out := by
    have h1 : c_base ≤ C := (min_le_left c c_s).trans (by
      have hμ0 : μ₀ ∈ Ioc 0 μ₀ := ⟨hF.μ₀_pos, le_rfl⟩
      exact (hF.amp_lower μ₀ hμ0).trans (hF.amp_upper μ₀ hμ0))
    have h2 : C ≤ C_base := le_max_left _ _
    have h3 : 2 * C_base ≤ C₁_out := le_max_left _ _
    dsimp only [c₁_out]; linarith
  refine ⟨c₁_out, C₁_out, γ₁_out, hc₁_pos, hcC_le, hγ₁_pos, fun W hWc hWC hWγ c_fld Cs hc_fld => ?_⟩
  -- Apply `hFG` at `i = 1` with nonnegative `Cs' := fun i => max (Cs i) 0`!
  let Cs' : ℕ → ℝ := fun i => max (Cs i) 0
  have hCs'_nn : ∀ i, 0 ≤ Cs' i := fun i => le_max_right _ _
  have hFb_mono : ∀ (T L1 : ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ),
      FieldBound T V (fun i => Cs i * exp (-c_fld * L1)) →
      FieldBound T V (fun i => Cs' i * exp (-c_fld * L1)) := fun T L1 V hV t ht i x =>
    (hV t ht i x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  obtain ⟨Ci_fg, L_fg, hfg⟩ := hFG hF c_fld Cs' hc_fld 1
  -- Thresholds from `PureAndFirst.lean`:
  -- 1. Uniform gradient bound `4 * Cφ0^2 / c ≤ Q₁^{100}`
  obtain ⟨L_grad, hLgrad3, hgrad_bd⟩ := Nonlinear.first_strip_grad_bound (4 * Cφ0 ^ 2 / c)
  -- 2. Drift bound with `Cd := C_drift * Cφ0^2 * M_Z + Cs' 0`
  set Cd_tot : ℝ := C_drift * Cφ0 ^ 2 * M_Z + Cs' 0
  obtain ⟨L_drift, hLdrift3, hdrift_bd⟩ := Nonlinear.first_strip_drift_bound hc_fld W.gamma_pos (by positivity : 0 ≤ Cd_tot)
  -- 3. Exponential decay: `(Cs' 0 + 1) * exp (-c_fld * L1) ≤ 1 / L1 ^ 22`!
  set K23 : ℝ := (Nat.factorial 23 : ℝ) / c_fld ^ 23
  set L_exp : ℝ := max 3 ((Cs' 0 + 1) * K23 + 1)
  -- 4. Smallness of `M_Z / L1 ^ 22 ≤ min (a / 8) (1 / 2)` and error terms in `WaveHyp`:
  set C_err : ℝ := C_jac * Cφ0 ^ 2 * (1 + M_Z ^ 2)
  set L_small : ℝ := max 3 (max (8 * M_Z / a + 8 * M_Z + 1) (max (4 * (C_err + C_diag + 1) / c_base + 1) (max (μ₀⁻¹ + 1) 1)))
  set L₀ : ℝ := max (max L_fg L_tun) (max (max L_s L_Z1) (max (max L_grad L_drift) (max L_exp L_small)))
  refine ⟨L₀, fun L1 hL1 => ?_⟩
  have hL_fg : L_fg ≤ L1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hL1
  have hL_tun : L_tun ≤ L1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hL1
  have hL_s : L_s ≤ L1 := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL1
  have hL_Z1 : L_Z1 ≤ L1 := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hL1
  have hL_grad : L_grad ≤ L1 := ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL1
  have hL_drift : L_drift ≤ L1 := ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL1
  have hL_exp : L_exp ≤ L1 := ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL1
  have hL_small : L_small ≤ L1 := ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hL1
  have hL3 : 3 ≤ L1 := (le_max_left _ _).trans hL_small
  have hL0 : 0 < L1 := by linarith
  have hL1_ge1 : 1 ≤ L1 := by linarith
  have hL_eq : (level L1 1).L = L1 := Params.L_one L1
  have hT_eq : (level L1 1).T = Params.T L1 := rfl
  have hT_pos : 0 < Params.T L1 := by unfold Params.T; positivity
  -- Obtain tuned direction and `first_graph` solution!
  obtain ⟨hμ_mem, q, Pv, hTuned⟩ := htun L1 hL_tun
  have hTuned' : TunedT fam (level L1 1).L q Pv := by rwa [hL_eq]
  obtain ⟨Z0, Zs, us, hZ0_sm, hZ0_odd, hZ0_per, hZ0_cd, hsol_all, hcont_V⟩ := hfg L1 hL_fg q Pv hTuned'
  set μ : ℝ := ((level L1 1).L ^ 12)⁻¹
  have hμ_mem' : μ ∈ Ioc 0 μ₀ := by dsimp only [μ]; rwa [hL_eq]
  set P : Profile := fam μ
  have hP : P.IsTorus := hF.torus μ hμ_mem'
  have hPlo : P.lo = a := hF.lo_eq μ hμ_mem'
  have hPhi : P.hi = π - a := hF.hi_eq μ hμ_mem'
  have hφ0_P : ∀ y, |P.φ y| ≤ Cφ0 := fun y =>
    (by simpa [iteratedDeriv_zero] using hCφ0_raw μ hμ_mem' y : |P.φ y| ≤ Cφ0_raw).trans (le_max_left _ _)
  have hφ1_P : ∀ y, |deriv P.φ y| ≤ Cφ1 := fun y =>
    (by simpa [iteratedDeriv_one] using hCφ1_raw μ hμ_mem' y : |deriv P.φ y| ≤ Cφ1_raw).trans (le_max_left _ _)
  set a₁ : ℝ := P.b 0 - P.b π
  have hnorm_strip := Nonlinear.first_strip_normalization hF (max_le hL1_ge1 (by
    have := ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_small)))
    have := (le_max_left (μ₀⁻¹ + 1) 1).trans this
    linarith))
  have ha₁_bds : c ≤ a₁ ∧ a₁ ≤ C := hnorm_strip.2.1
  have ha₁_pos : 0 < a₁ := hnorm_strip.2.2.1
  have ha₁_W : W.c ≤ a₁ ∧ a₁ ≤ W.C := by
    rw [hWc, hWC]
    refine ⟨?_, ?_⟩
    · have : c_base ≤ c := min_le_left _ _; dsimp only [c₁_out]; linarith
    · have h1 : C ≤ C_base := le_max_left _ _; have h2 : 2 * C_base ≤ C₁_out := le_max_left _ _
      have h3 : 0 < C_base := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
      linarith
  -- Bounds on `r(s)` and `Z1`!
  have hh_pos : 0 < (level L1 1).h 1 := by unfold Level.h; rw [hL_eq]; positivity
  have hr_bds : ∀ s ∈ Icc (-Params.T L1) 0, 0 < (level L1 1).r 1 s ∧ (level L1 1).r 1 s ≤ 1 / L1 ^ 22 := fun s hs => by
    unfold Level.r; rw [hL_eq]
    refine ⟨by positivity, div_le_div_of_nonneg_right
      (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh_pos.le hs.2)) (by positivity)⟩
  have hZ1_cm1 : CmLe P 1 (Z1 (torusShear P) 1 μ q Pv) C_Z1 := by
    have h := hZ1_bd L1 q Pv hL_Z1 hTuned
    have h' : CmLe P 1 (Z1 (torusShear P) 1 μ q Pv) C_Z1_raw := by
      simpa only [P, μ, hL_eq] using h
    exact ⟨h'.1, fun k hk q' hq' => (h'.2 k hk q' hq').trans (le_max_left _ _)⟩
  -- Key smallness inequalities for `L1`!
  have hL22_ge : L1 ≤ L1 ^ 22 := by
    calc L1 = L1 ^ 1 := (pow_one L1).symm
      _ ≤ L1 ^ 22 := pow_le_pow_right₀ hL1_ge1 (by norm_num)
  have hMZ_small : M_Z / L1 ^ 22 ≤ min (a / 8) (1 / 8) := by
    have h1 : 8 * M_Z / a + 8 * M_Z + 1 ≤ L1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_small
    have hMZ_pos : 0 < M_Z := by dsimp only [M_Z]; positivity
    have h8a_pos : 0 < 8 * M_Z / a := by positivity
    refine le_min ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      have h2 : 8 * M_Z / a ≤ L1 := by linarith
      rw [div_le_iff₀ ha] at h2
      nlinarith [hL22_ge, ha]
    · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      nlinarith [hL22_ge]
  have hexp_L22 : (Cs' 0 + 1) * exp (-c_fld * L1) ≤ 1 / L1 ^ 22 := by
    have hpow := Real.pow_div_factorial_le_exp (c_fld * L1) (by positivity) 23
    have h1 : (c_fld * L1) ^ 23 / (Nat.factorial 23 : ℝ) * exp (-c_fld * L1) ≤ 1 := by
      calc (c_fld * L1) ^ 23 / (Nat.factorial 23 : ℝ) * exp (-c_fld * L1)
          ≤ exp (c_fld * L1) * exp (-c_fld * L1) := mul_le_mul_of_nonneg_right hpow (exp_pos _).le
        _ = 1 := by rw [← exp_add]; simp
    have hK23_pos : 0 < K23 := by dsimp only [K23]; positivity
    have h2 : L1 ^ 22 * exp (-c_fld * L1) ≤ K23 / L1 := by
      rw [le_div_iff₀ hL0]
      have hrew : L1 ^ 22 * exp (-c_fld * L1) * L1 =
          K23 * ((c_fld * L1) ^ 23 / (Nat.factorial 23 : ℝ) * exp (-c_fld * L1)) := by
        dsimp only [K23]; field_simp [hc_fld.ne', (show (Nat.factorial 23 : ℝ) ≠ 0 by positivity)]
      rw [hrew]; nlinarith
    have h3 : (Cs' 0 + 1) * K23 ≤ L1 := by
      have := (le_max_right (3 : ℝ) _).trans hL_exp; linarith
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < L1 ^ 22)]
    calc (Cs' 0 + 1) * exp (-c_fld * L1) * L1 ^ 22
        = (Cs' 0 + 1) * (L1 ^ 22 * exp (-c_fld * L1)) := by ring
      _ ≤ (Cs' 0 + 1) * (K23 / L1) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((Cs' 0 + 1) * K23) / L1 := by ring
      _ ≤ L1 / L1 := div_le_div_of_nonneg_right h3 hL0.le
      _ = 1 := div_self hL0.ne'
  -- Local `CmLe` helpers (so we stay decoupled from `LinFEarly.lean`)
  have hU_PE : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ P.E) := by
    rw [WaveCosine.profile_E_eq_union hP.lo_pos, Set.prod_union]
    intro q hq
    rcases hq with hq | hq
    · exact (uniqueDiffOn_strip (a := -P.hi) (b := -P.lo) (by linarith [hP.lo_lt_hi]) q hq).mono subset_union_left
    · exact (uniqueDiffOn_strip (a := P.lo) (b := P.hi) hP.lo_lt_hi q hq).mono subset_union_right
  have hcm_add : ∀ {f g : ℝ × ℝ → ℝ} {A B : ℝ}, CmLe P 1 f A → CmLe P 1 g B →
      CmLe P 1 (fun p => f p + g p) (A + B) := fun {f g A B} hf hg => by
    refine ⟨hf.1.add hg.1, fun k hk p hp => ?_⟩
    have hfk : ContDiffWithinAt ℝ k f ((univ : Set ℝ) ×ˢ P.E) p := (hf.1 p hp).of_le (by exact_mod_cast hk)
    have hgk : ContDiffWithinAt ℝ k g ((univ : Set ℝ) ×ˢ P.E) p := (hg.1 p hp).of_le (by exact_mod_cast hk)
    change ‖iteratedFDerivWithin ℝ k (f + g) ((univ : Set ℝ) ×ˢ P.E) p‖ ≤ A + B
    rw [iteratedFDerivWithin_add_apply hfk hgk hU_PE hp]
    exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk p hp) (hg.2 k hk p hp))
  have hcm_smul : ∀ {f : ℝ × ℝ → ℝ} (c0 : ℝ) {A : ℝ}, CmLe P 1 f A →
      CmLe P 1 (fun p => c0 * f p) (|c0| * A) := fun {f} c0 {A} hf => by
    refine ⟨contDiffOn_const.mul hf.1, fun k hk p hp => ?_⟩
    have hfk : ContDiffWithinAt ℝ k f ((univ : Set ℝ) ×ˢ P.E) p := (hf.1 p hp).of_le (by exact_mod_cast hk)
    have h1 := iteratedFDerivWithin_const_smul_apply (a := c0) hfk hU_PE hp
    change ‖iteratedFDerivWithin ℝ k (c0 • f) ((univ : Set ℝ) ×ˢ P.E) p‖ ≤ _
    rw [h1, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hf.2 k hk p hp) (abs_nonneg c0)
  -- Helper: any admissible `V` (w.r.t. `Cs'`) gives `SmallZ P 1 (M_Z * r(s)) (M_Z * r(s)) (Zs V s)`!
  have hSmall_Zs : ∀ V, TorusField (Params.T L1) V →
      FieldBound (Params.T L1) V (fun i => Cs' i * exp (-c_fld * L1)) →
      ∀ s ∈ Icc (-Params.T L1) 0,
        SmallZ P 1 (M_Z * (level L1 1).r 1 s) (M_Z * (level L1 1).r 1 s) (Zs V s) := fun V hVt hVb s hs => by
    have hV := hsol_all V hVt hVb
    have hdiff := hV.2.2.2.2.1 s hs
    have hr := hr_bds s hs
    set r := (level L1 1).r 1 s
    have hcm1 : CmLe P 1 (Zs V s) (M_Z * r) := by
      have hdecomp : Zs V s = fun p => (Zs V s p - r * Z1 (torusShear P) 1 μ q Pv p) +
          r * Z1 (torusShear P) 1 μ q Pv p := funext fun p => by ring
      have hsum := hcm_add hdiff (hcm_smul r hZ1_cm1)
      have hbd_le : r / (level L1 1).L ^ 10 + |r| * C_Z1 ≤ M_Z * r := by
        rw [abs_of_pos hr.1, hL_eq]
        have h1 : 1 / L1 ^ 10 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hL1_ge1) (by positivity)
        have : r / L1 ^ 10 = r * (1 / L1 ^ 10) := by ring
        rw [this]; dsimp only [M_Z]; nlinarith [hr.1]
      rw [hdecomp]
      exact ⟨hsum.1, fun k hk p hp => (hsum.2 k hk p hp).trans hbd_le⟩
    have hMZ_nn : 0 ≤ M_Z := by dsimp only [M_Z]; positivity
    have hMr_le : M_Z * r ≤ min (a / 8) (1 / 8) := by
      calc M_Z * r ≤ M_Z * (1 / L1 ^ 22) := mul_le_mul_of_nonneg_left hr.2 hMZ_nn
        _ = M_Z / L1 ^ 22 := by ring
        _ ≤ min (a / 8) (1 / 8) := hMZ_small
    refine ⟨mul_nonneg hMZ_nn hr.1.le, mul_nonneg hMZ_nn hr.1.le, fun p hp => ?_, hcm1, ?_, ?_⟩
    · have h0 := hcm1.2 0 (Nat.zero_le 1) p hp
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    · rw [hPlo]; exact (hMr_le.trans (min_le_left _ _)).trans (by linarith)
    · have h8 := hMr_le.trans (min_le_right _ _); linarith
  -- Helper: `SmallZ` for `Z0` via `V = 0`!
  have hZero_tf : TorusField (Params.T L1) (fun _ _ => (0, 0)) :=
    ⟨fun _ _ => contDiff_const, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => by simp,
     fun _ _ _ _ hε => ⟨1, zero_lt_one, fun _ _ _ _ => by simp [hε.le]⟩⟩
  have hZero_fb : FieldBound (Params.T L1) (fun _ _ => (0, 0)) (fun i => Cs' i * exp (-c_fld * L1)) := fun _ _ i _ => by
    cases i with
    | zero => simp; exact mul_nonneg (hCs'_nn 0) (exp_pos _).le
    | succ k => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; simp; exact mul_nonneg (hCs'_nn _) (exp_pos _).le
  have hZ0_eq_Zs : ∀ p : ℝ × ℝ, p.2 ∈ P.E → Zs (fun _ _ => (0, 0)) (-Params.T L1) p = Z0 p :=
    (hsol_all _ hZero_tf hZero_fb).1
  have hZ0_small : SmallZ P 1 (M_Z * (level L1 1).r 1 (-Params.T L1)) (M_Z * (level L1 1).r 1 (-Params.T L1)) Z0 := by
    have hS0 := hSmall_Zs _ hZero_tf hZero_fb (-Params.T L1) ⟨le_rfl, by linarith⟩
    have hcm_eq : CmLe P 1 Z0 (M_Z * (level L1 1).r 1 (-Params.T L1)) := by
      refine ⟨hS0.bound1.1.congr fun p hp => (hZ0_eq_Zs p hp.2).symm, fun k hk p hp => ?_⟩
      have heq : iteratedFDerivWithin ℝ k Z0 ((univ : Set ℝ) ×ˢ P.E) p =
          iteratedFDerivWithin ℝ k (Zs (fun _ _ => (0, 0)) (-Params.T L1)) ((univ : Set ℝ) ×ˢ P.E) p :=
        iteratedFDerivWithin_congr (fun q (hq : q ∈ (univ : Set ℝ) ×ˢ P.E) => (hZ0_eq_Zs q hq.2).symm) hp k
      rw [heq]; exact hS0.bound1.2 k hk p hp
    exact ⟨hS0.M0_nonneg, hS0.M1_nonneg, fun p hp => by rw [← hZ0_eq_Zs p hp.2]; exact hS0.bound0 p hp,
      hcm_eq, hS0.small0, hS0.small1⟩
  have hZ0_M0_le : M_Z * (level L1 1).r 1 (-Params.T L1) ≤ min (a / 8) (1 / 8) := by
    calc M_Z * (level L1 1).r 1 (-Params.T L1) ≤ M_Z * (1 / L1 ^ 22) :=
          mul_le_mul_of_nonneg_left (hr_bds (-Params.T L1) ⟨le_rfl, by linarith⟩).2 (by dsimp only [M_Z]; positivity)
      _ = M_Z / L1 ^ 22 := by ring
      _ ≤ min (a / 8) (1 / 8) := hMZ_small
  have hMZ_nn : 0 ≤ M_Z := by dsimp only [M_Z]; positivity
  -- Helper: `us W' s` is differentiable at `0` for any admissible `W'`!
  have hus_diff0 : ∀ W', TorusField (Params.T L1) W' →
      FieldBound (Params.T L1) W' (fun i => Cs' i * exp (-c_fld * L1)) →
      ∀ s ∈ Icc (-Params.T L1) 0, DifferentiableAt ℝ (us W' s) 0 := fun W' hW't hW'b s hs => by
    have hSm := hSmall_Zs W' hW't hW'b s hs
    have hM_le : M_Z * (level L1 1).r 1 s ≤ a / 8 := by
      calc M_Z * (level L1 1).r 1 s ≤ M_Z * (1 / L1 ^ 22) := mul_le_mul_of_nonneg_left (hr_bds s hs).2 hMZ_nn
        _ = M_Z / L1 ^ 22 := by ring
        _ ≤ a / 8 := hMZ_small.trans (min_le_left _ _)
    have hM0_hi : M_Z * (level L1 1).r 1 s ≤ (π - P.hi) / 2 := by rw [hPhi]; linarith
    obtain ⟨hθ_c1, hθ_per⟩ := graphScalarT_c1 hP hSm ((hsol_all W' hW't hW'b).2.2.1 s hs).1 hM0_hi
    have hb_c1 : ContDiff ℝ 1 (fun w : ℝ × ℝ => P.b w.2) := (hP.b_smooth.of_le (by simp)).comp contDiff_snd
    have hzero : ∀ w : ℝ × ℝ, |w.2| ≤ 3 * a / 4 → graphScalarT P (Zs W' s) w - P.b w.2 = 0 := fun w hw => by
      have hplat := Nonlinear.graphScalarT_plateau hP (γ := 3 * a / 16) (by positivity) hSm.M0_nonneg
        (by rw [hPlo]; linarith [hM_le]) (fun x y hy => hSm.bound0 (x, y) ⟨trivial, hy⟩) w (by linarith)
      have hb0 := (Nonlinear.torus_profile_even_and_bounds hP).2.1 w.2 (abs_le.mp (by rw [hPlo]; linarith))
      rw [hplat, hb0, sub_self]
    have hd_sub := (hasFDerivAt_and_trace_vel_zero_of_zero_strip (by positivity : 0 < 3 * a / 4) (by linarith)
      (hθ_c1.sub hb_c1)
      (fun x y => ⟨by simp [(hθ_per x y).1], by simp [(hθ_per x y).2, torus_b_periodic hP y]⟩)
      (isSQGVelocity_sub hθ_c1.continuous hb_c1.continuous ((hsol_all W' hW't hW'b).2.2.2.1 s hs).1 (torusU_isSQGVelocity hP))
      hzero).1.differentiableAt
    have hd_U := (torusU_hasFDerivAt_zero hP).1
    have hsum : us W' s = fun w => (us W' s w - (torusU P w.2, 0)) + (torusU P w.2, 0) := funext fun w => by simp
    rw [hsum]; exact hd_sub.add hd_U
  -- Define `q0`, `sol`, `vel`!
  let q0 : ℝ × ℝ → ℝ := fun x => (graphScalarT P Z0 x - P.b π) / a₁
  let sol : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ :=
    fun V t x => (graphScalarT P (Zs V (t - Params.T L1)) x - P.b π) / a₁
  let vel : (ℝ → ℝ × ℝ → ℝ × ℝ) → ℝ → ℝ × ℝ → ℝ × ℝ :=
    fun V t x => a₁⁻¹ • us V (t - Params.T L1) x
  have hq0_norm := hnorm_strip.2.2.2 (graphScalarT P Z0)
  have hplat_Z0 : ∀ x : ℝ × ℝ, |x.2| ≤ 4 * W.gamma → graphScalarT P Z0 x = P.b 0 := fun x hx => by
    have hM0_8 : M_Z * (level L1 1).r 1 (-Params.T L1) ≤ a / 8 := hZ0_M0_le.trans (min_le_left _ _)
    have hWγ' : W.gamma ≤ a / 16 := hWγ
    exact Nonlinear.graphScalarT_plateau hP W.gamma_pos.le hZ0_small.M0_nonneg
      (by rw [hPlo]; linarith) (fun x' y hy => hZ0_small.bound0 (x', y) ⟨trivial, hy⟩) x hx
  refine ⟨a₁, q0, sol, vel, ha₁_W,
    (hZ0_cd.sub contDiff_const).div_const a₁,
    hq0_norm.2.2.1 (Nonlinear.graphScalarT_periodic P hZ0_per),
    hq0_norm.2.1 (graphScalarT_even hP hZ0_small hZ0_odd (by rw [hPhi]; linarith [hZ0_M0_le.trans (min_le_left _ _)])),
    hq0_norm.1 (Nonlinear.graphScalarT_range hP Z0),
    fun x hx => hq0_norm.2.2.2 x (hplat_Z0 x hx), ?_, ?_⟩
  · -- Existence of `FirstStripSolution` for every admissible `V`!
    intro V hVt hVb0
    have hVb : FieldBound (Params.T L1) V (fun i => Cs' i * exp (-c_fld * L1)) := hFb_mono _ _ V hVb0
    obtain ⟨hZs_init, hZs_c1, hZs_per_odd, hZs_sol, hZs_approx, _⟩ := hsol_all V hVt hVb
    -- Apply `scalar_of_graph_torus` to `Zs V` with velocity `v(s) = us V s + V (s + T)`!
    let v_tot : ℝ → ℝ × ℝ → ℝ × ℝ := fun s z => us V s z + V (s + Params.T L1) z
    have hv_per : ∀ s ∈ Icc (-Params.T L1) 0, Periodic2 (v_tot s) := fun s hs x y => by
      have hu_p := (hZs_sol s hs).1.2.1 x y
      have hV_p := hVt.periodic (s + Params.T L1) ⟨by linarith [hs.1], by linarith [hs.2]⟩ x y
      exact ⟨by simp [v_tot, hu_p.1, hV_p.1], by simp [v_tot, hu_p.2, hV_p.2]⟩
    have hok_all : ∀ s ∈ Icc (-Params.T L1) 0,
        GraphOK P (Zs V s) ∧ ∀ x, ∀ y ∈ P.E, |Zs V s (x, y)| ≤ (π - P.hi) / 2 := fun s hs => by
      have hSm := hSmall_Zs V hVt hVb s hs
      have hM_le : M_Z * (level L1 1).r 1 s ≤ a / 8 := by
        calc M_Z * (level L1 1).r 1 s ≤ M_Z * (1 / L1 ^ 22) := mul_le_mul_of_nonneg_left (hr_bds s hs).2 (by positivity)
          _ = M_Z / L1 ^ 22 := by ring
          _ ≤ a / 8 := hMZ_small.trans (min_le_left _ _)
      have hSm_s : SmallZ (stripOfTorus P) 1 (M_Z * (level L1 1).r 1 s) (M_Z * (level L1 1).r 1 s) (Zs V s) :=
        ⟨hSm.M0_nonneg, hSm.M1_nonneg, hSm.bound0, hSm.bound1, hSm.small0, hSm.small1⟩
      have hok_s := hSm_s.toGraphOK (stripOfTorus_isStrip hP) one_pos
      exact ⟨⟨hok_s.small, hok_s.lip⟩, fun x y hy =>
        (hSm.bound0 (x, y) ⟨trivial, hy⟩).trans (by rw [hPhi]; linarith)⟩
    have heq_s : ∀ s ∈ Icc (-Params.T L1) 0, ∀ q' : ℝ × ℝ, q'.2 ∈ P.E →
        HasDerivWithinAt (fun σ => Zs V σ q')
          ((v_tot s (q'.1, q'.2 + Zs V s q')).2 -
            (v_tot s (q'.1, q'.2 + Zs V s q')).1 * deriv (fun x => Zs V s (x, q'.2)) q'.1)
          (Icc (-Params.T L1) 0) s := fun s hs q' hq' => by
      have h1 := (hZs_sol s hs).2 q' hq'
      refine h1.congr_deriv ?_
      dsimp only [graphRHS, graphC, graphA, v_tot]
      simp only [div_one, one_mul, zero_mul, add_zero, Prod.fst_add, Prod.snd_add]
    obtain ⟨hθ_c1_s, hθ_per_s, hθ_pde_s⟩ := scalar_of_graph_torus P hP (-Params.T L1) 0
      (by linarith) v_tot hv_per (Zs V) hZs_c1 (fun s hs => (hZs_per_odd s hs).1) hok_all heq_s
    -- Shift time `t ↦ t - T` to get `sol V` on `[0, T]`!
    have hshift_mem : ∀ t ∈ Icc (0 : ℝ) (Params.T L1), t - Params.T L1 ∈ Icc (-Params.T L1) 0 :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsol_c1 : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => sol V p.1 p.2) (Icc 0 (Params.T L1) ×ˢ univ) := by
      have hmap : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × ℝ) => (p.1 - Params.T L1, p.2)) (Icc 0 (Params.T L1) ×ˢ univ) :=
        ((contDiffOn_fst.sub contDiffOn_const).prodMk contDiffOn_snd)
      have hcomp := hθ_c1_s.comp hmap fun p hp => ⟨hshift_mem p.1 hp.1, trivial⟩
      exact (hcomp.sub contDiffOn_const).div_const a₁
    have hsol_per : ∀ t ∈ Icc 0 (Params.T L1), Periodic2 (sol V t) := fun t ht =>
      (hnorm_strip.2.2.2 _).2.2.1 (hθ_per_s (t - Params.T L1) (hshift_mem t ht))
    have hsol_init : sol V 0 = q0 := funext fun x => by
      have hgs_eq : graphScalarT P (Zs V (-Params.T L1)) x = graphScalarT P Z0 x := by
        unfold graphScalarT graphScalar
        have hcond : ∀ y ∈ P.E, y + Zs V (-Params.T L1) (x.1, y) = y + Z0 (x.1, y) := fun y hy => by
          rw [hZs_init (x.1, y) hy]
        have hset : {y | y ∈ P.E ∧ y + Zs V (-Params.T L1) (x.1, y) ≤ toIocMod Real.two_pi_pos (-π) x.2} =
            {y | y ∈ P.E ∧ y + Z0 (x.1, y) ≤ toIocMod Real.two_pi_pos (-π) x.2} := by
          ext y; exact and_congr_right fun hy => by rw [hcond y hy]
        have hex : (∃ y ∈ P.E, y + Zs V (-Params.T L1) (x.1, y) ≤ toIocMod Real.two_pi_pos (-π) x.2) ↔
            (∃ y ∈ P.E, y + Z0 (x.1, y) ≤ toIocMod Real.two_pi_pos (-π) x.2) :=
          exists_congr fun y => and_congr_right fun hy => by rw [hcond y hy]
        by_cases hc' : ∃ y ∈ P.E, y + Z0 (x.1, y) ≤ toIocMod Real.two_pi_pos (-π) x.2
        · simp only [hex.mpr hc', hc', ↓reduceIte, hset]
        · simp only [mt hex.mp hc', hc', ↓reduceIte]
      dsimp only [sol, q0]; rw [zero_sub, hgs_eq]
    have hsol_vel : ∀ t ∈ Icc 0 (Params.T L1), IsSQGVelocity (sol V t) (vel V t) := fun t ht => by
      have hs := hshift_mem t ht
      have hSm := hSmall_Zs V hVt hVb (t - Params.T L1) hs
      have hM_le : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ (π - P.hi) / 2 := by
        have hMZ_nn : 0 ≤ M_Z := by dsimp only [M_Z]; positivity
        have h1 : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ a / 8 := by
          calc M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ M_Z * (1 / L1 ^ 22) :=
                mul_le_mul_of_nonneg_left (hr_bds _ hs).2 hMZ_nn
            _ = M_Z / L1 ^ 22 := by ring
            _ ≤ a / 8 := hMZ_small.trans (min_le_left _ _)
        rw [hPhi]; linarith
      exact isSQGVelocity_affine (graphScalarT_c1 hP hSm (hZs_per_odd _ hs).1 hM_le).1.continuous
        (P.b π) a₁ (hZs_sol (t - Params.T L1) hs).1
    have hsol_eqn : ∀ t ∈ Ioo 0 (Params.T L1), ∀ x : ℝ × ℝ,
        deriv (fun s => sol V s x) t + fderiv ℝ (sol V t) x (a₁ • vel V t x + V t x) = 0 := fun t ht x => by
      have hs_ioo : t - Params.T L1 ∈ Ioo (-Params.T L1) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hs_icc : t - Params.T L1 ∈ Icc (-Params.T L1) 0 := ⟨hs_ioo.1.le, hs_ioo.2.le⟩
      have hd_θ_within := hθ_pde_s (t - Params.T L1) hs_icc x
      have hd_θ : HasDerivAt (fun σ => graphScalarT P (Zs V σ) x)
          (-(fderiv ℝ (graphScalarT P (Zs V (t - Params.T L1))) x (v_tot (t - Params.T L1) x)))
          (t - Params.T L1) :=
        hd_θ_within.hasDerivAt (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
      have hd_sol : HasDerivAt (fun s => sol V s x)
          ((-(fderiv ℝ (graphScalarT P (Zs V (t - Params.T L1))) x (v_tot (t - Params.T L1) x))) / a₁) t := by
        have hcomp := hd_θ.comp t ((hasDerivAt_id t).sub_const (Params.T L1))
        exact ((hcomp.sub_const (P.b π)).div_const a₁).congr_deriv (by ring)
      have hfd_sol : fderiv ℝ (sol V t) x = a₁⁻¹ • fderiv ℝ (graphScalarT P (Zs V (t - Params.T L1))) x := by
        have hSm := hSmall_Zs V hVt hVb (t - Params.T L1) hs_icc
        have hM_le : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ (π - P.hi) / 2 := by
          have hMZ_nn : 0 ≤ M_Z := by dsimp only [M_Z]; positivity
          have h1 : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ a / 8 := by
            calc M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ M_Z * (1 / L1 ^ 22) :=
                  mul_le_mul_of_nonneg_left (hr_bds _ hs_icc).2 hMZ_nn
              _ = M_Z / L1 ^ 22 := by ring
              _ ≤ a / 8 := hMZ_small.trans (min_le_left _ _)
          rw [hPhi]; linarith
        have hθ_d := ((graphScalarT_c1 hP hSm (hZs_per_odd _ hs_icc).1 hM_le).1.differentiable one_ne_zero x).hasFDerivAt
        have h1 : HasFDerivAt (fun y => a₁⁻¹ * (graphScalarT P (Zs V (t - Params.T L1)) y - P.b π))
            (a₁⁻¹ • fderiv ℝ (graphScalarT P (Zs V (t - Params.T L1))) x) x :=
          (hθ_d.sub_const (P.b π)).const_mul a₁⁻¹
        have hfun : sol V t = fun y => a₁⁻¹ * (graphScalarT P (Zs V (t - Params.T L1)) y - P.b π) :=
          funext fun y => by simp [sol, div_eq_inv_mul]
        rw [hfun, h1.fderiv]
      have hv_eq : a₁ • vel V t x + V t x = v_tot (t - Params.T L1) x := by
        dsimp only [vel, v_tot]
        rw [smul_smul, mul_inv_cancel₀ ha₁_pos.ne', one_smul, sub_add_cancel]
      rw [hd_sol.deriv, hfd_sol, hv_eq]
      change -(fderiv ℝ (graphScalarT P (Zs V (t - Params.T L1))) x (v_tot (t - Params.T L1) x)) / a₁ +
        a₁⁻¹ * fderiv ℝ (graphScalarT P (Zs V (t - Params.T L1))) x (v_tot (t - Params.T L1) x) = 0
      ring
    -- Uniform gradient bound `‖fderiv ℝ (sol V t) x‖ ≤ Q₁^{100}`!
    have hsol_grad : ∀ t ∈ Icc 0 (Params.T L1), ∀ x, ‖fderiv ℝ (sol V t) x‖ ≤ Params.Q L1 1 ^ 100 := fun t ht x => by
      have hs := hshift_mem t ht
      have hSm := hSmall_Zs V hVt hVb (t - Params.T L1) hs
      have hMr_le : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ min (a / 8) (1 / 8) :=
        (mul_le_mul_of_nonneg_left (hr_bds _ hs).2 hMZ_nn).trans
          (by rw [show M_Z * (1 / L1 ^ 22) = M_Z / L1 ^ 22 by ring]; exact hMZ_small)
      have hθ_grad := (graphScalarT_and_sub_b_fderiv_le hP hSm (hZs_per_odd _ hs).1
        (by rw [hPlo]; linarith [hMr_le.trans (min_le_left _ _)])
        (by rw [hPhi]; linarith [hMr_le.trans (min_le_left _ _)])
        ((hMr_le.trans (min_le_right _ _)).trans (by norm_num)) hφ0_P hφ1_P).1 x
      have hfd_sol : fderiv ℝ (sol V t) x = a₁⁻¹ • fderiv ℝ (graphScalarT P (Zs V (t - Params.T L1))) x := by
        have hθ_d := ((graphScalarT_c1 hP hSm (hZs_per_odd _ hs).1
          (by rw [hPhi]; linarith [hMr_le.trans (min_le_left _ _)])).1.differentiable one_ne_zero x).hasFDerivAt
        have hfun : sol V t = fun y => a₁⁻¹ * (graphScalarT P (Zs V (t - Params.T L1)) y - P.b π) :=
          funext fun y => by simp [sol, div_eq_inv_mul]
        rw [hfun, ((hθ_d.sub_const (P.b π)).const_mul a₁⁻¹).fderiv]
      rw [hfd_sol, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha₁_pos)]
      calc a₁⁻¹ * ‖fderiv ℝ (graphScalarT P (Zs V (t - Params.T L1))) x‖
          ≤ a₁⁻¹ * (4 * Cφ0 ^ 2) := mul_le_mul_of_nonneg_left hθ_grad (inv_nonneg.mpr ha₁_pos.le)
        _ = 4 * Cφ0 ^ 2 / a₁ := by ring
        _ ≤ 4 * Cφ0 ^ 2 / c := div_le_div_of_nonneg_left (by positivity) hc ha₁_bds.1
        _ ≤ Params.Q L1 1 ^ 100 := hgrad_bd L1 hL_grad
    -- Evenness, range, plateau!
    have hsol_even : ∀ t ∈ Icc 0 (Params.T L1), ∀ x, sol V t (-x) = sol V t x := fun t ht => by
      have hs := hshift_mem t ht
      have hSm := hSmall_Zs V hVt hVb (t - Params.T L1) hs
      have hM_le : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ (π - P.hi) / 2 := by
        have h1 : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ a / 8 :=
          (mul_le_mul_of_nonneg_left (hr_bds _ hs).2 hMZ_nn).trans
            (by rw [show M_Z * (1 / L1 ^ 22) = M_Z / L1 ^ 22 by ring]; exact hMZ_small.trans (min_le_left _ _))
        rw [hPhi]; linarith
      exact (hnorm_strip.2.2.2 _).2.1 (graphScalarT_even hP hSm (hZs_per_odd _ hs).2 hM_le)
    have hsol_range : ∀ t ∈ Icc 0 (Params.T L1), ∀ x, 0 ≤ sol V t x ∧ sol V t x ≤ 1 := fun t _ =>
      (hnorm_strip.2.2.2 _).1 (Nonlinear.graphScalarT_range hP _)
    have hsol_plateau : ∀ t ∈ Icc 0 (Params.T L1), ∀ x : ℝ × ℝ, |x.2| ≤ 4 * W.gamma → sol V t x = 1 := fun t ht x hx => by
      have hs := hshift_mem t ht
      have hSm := hSmall_Zs V hVt hVb (t - Params.T L1) hs
      have hM_le : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ a / 8 :=
        (mul_le_mul_of_nonneg_left (hr_bds _ hs).2 hMZ_nn).trans
          (by rw [show M_Z * (1 / L1 ^ 22) = M_Z / L1 ^ 22 by ring]; exact hMZ_small.trans (min_le_left _ _))
      have hWγ' : W.gamma ≤ a / 16 := hWγ
      exact (hnorm_strip.2.2.2 _).2.2.2 x (Nonlinear.graphScalarT_plateau hP W.gamma_pos.le hSm.M0_nonneg
        (by rw [hPlo]; linarith) (fun x' y hy => hSm.bound0 (x', y) ⟨trivial, hy⟩) x hx)
    -- Drift bound (`|a₁ • vel V t x + V t x|.2 ≤ Cd_tot * (r(t - T) + exp(-c_fld L1))` on `|x.2| ≤ 3γ`)!
    have hsol_drift : ∃ f : ℝ → ℝ, IntervalIntegrable f volume 0 (Params.T L1) ∧
        (∀ t ∈ Icc 0 (Params.T L1), ∀ x : ℝ × ℝ, |x.2| ≤ 3 * W.gamma → |(a₁ • vel V t x + V t x).2| ≤ f t) ∧
        ∫ t in (0 : ℝ)..(Params.T L1), f t ≤ W.gamma / 4 := by
      obtain ⟨hI_dr, hbd_dr⟩ := hdrift_bd L1 hL_drift
      refine ⟨fun t => Cd_tot * ((level L1 1).r 1 (t - Params.T L1) + exp (-c_fld * L1)), hI_dr, fun t ht x hx => ?_, hbd_dr⟩
      have hs := hshift_mem t ht
      have hSm := hSmall_Zs V hVt hVb (t - Params.T L1) hs
      have hM_le : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ a / 8 :=
        (mul_le_mul_of_nonneg_left (hr_bds _ hs).2 hMZ_nn).trans
          (by rw [show M_Z * (1 / L1 ^ 22) = M_Z / L1 ^ 22 by ring]; exact hMZ_small.trans (min_le_left _ _))
      have hWγ' : W.gamma ≤ a / 16 := hWγ
      have hu2 := ((hplat_jac P hP hPlo hPhi Cφ0 hCφ0.le hφ0_P).1 (Zs V (t - Params.T L1)) (us V (t - Params.T L1))
        _ _ hSm (hZs_per_odd _ hs).1 hM_le (hZs_sol _ hs).1).1 x (by linarith)
      have hV2 : |(V t x).2| ≤ Cs' 0 * exp (-c_fld * L1) := by
        have h0 := hVb t ht 0 x
        rw [norm_iteratedFDeriv_zero] at h0
        rw [← Real.norm_eq_abs]; exact (norm_snd_le (V t x)).trans h0
      have hv_eq : (a₁ • vel V t x + V t x).2 = (us V (t - Params.T L1) x).2 + (V t x).2 := by
        dsimp only [vel]; rw [smul_smul, mul_inv_cancel₀ ha₁_pos.ne', one_smul]; rfl
      rw [hv_eq]
      have hr_nn : 0 ≤ (level L1 1).r 1 (t - Params.T L1) := (hr_bds _ hs).1.le
      have hCd_ge1 : C_drift * Cφ0 ^ 2 * M_Z ≤ Cd_tot := by dsimp only [Cd_tot]; linarith [hCs'_nn 0]
      have hCd_ge2 : Cs' 0 ≤ Cd_tot := by
        dsimp only [Cd_tot]
        have hpos : 0 ≤ C_drift * Cφ0 ^ 2 * M_Z := mul_nonneg (mul_nonneg hCd_pos.le (sq_nonneg Cφ0)) hMZ_nn
        linarith
      calc |(us V (t - Params.T L1) x).2 + (V t x).2|
          ≤ |(us V (t - Params.T L1) x).2| + |(V t x).2| := abs_add_le _ _
        _ ≤ C_drift * Cφ0 ^ 2 * (M_Z * (level L1 1).r 1 (t - Params.T L1)) + Cs' 0 * exp (-c_fld * L1) :=
            add_le_add hu2 hV2
        _ ≤ Cd_tot * (level L1 1).r 1 (t - Params.T L1) + Cd_tot * exp (-c_fld * L1) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_right hCd_ge2 (exp_pos _).le)
            rw [show C_drift * Cφ0 ^ 2 * (M_Z * (level L1 1).r 1 (t - Params.T L1)) =
              (C_drift * Cφ0 ^ 2 * M_Z) * (level L1 1).r 1 (t - Params.T L1) by ring]
            exact mul_le_mul_of_nonneg_right hCd_ge1 hr_nn
        _ = Cd_tot * ((level L1 1).r 1 (t - Params.T L1) + exp (-c_fld * L1)) := by ring
    -- Wave matrix `WaveHyp` for `A t = a₁ • jac (vel V t) 0 = jac (us V (t - T)) 0`!
    have hA_eq : ∀ t ∈ Icc (0 : ℝ) (Params.T L1), a₁ • jac (vel V t) 0 = jac (us V (t - Params.T L1)) 0 := fun t ht => by
      have hvel_eq : vel V t = a₁⁻¹ • us V (t - Params.T L1) := rfl
      have hfd_eq : fderiv ℝ (vel V t) 0 = a₁⁻¹ • fderiv ℝ (us V (t - Params.T L1)) 0 := by
        rw [hvel_eq]; exact fderiv_const_smul (hus_diff0 V hVt hVb (t - Params.T L1) (hshift_mem t ht)) a₁⁻¹
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jac, hfd_eq, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha₁_pos.ne']
    -- Universal Lipschitz bound `|∂_s (Zs V) s p| ≤ C_Z_dot / L1 ^ 22`!
    have hZs_dot_bd : ∀ s ∈ Icc (-Params.T L1) 0, ∀ p : ℝ × ℝ, p.2 ∈ P.E →
        |graphRHS 1 0 (V (s + Params.T L1)) (us V s) (Zs V s) p| ≤ C_Z_dot / L1 ^ 22 := fun s hs p hp => by
      have hSm := hSmall_Zs V hVt hVb s hs
      have hr := hr_bds s hs
      have hMr_le : M_Z * (level L1 1).r 1 s ≤ min (a / 8) (1 / 8) :=
        (mul_le_mul_of_nonneg_left hr.2 hMZ_nn).trans
          (by rw [show M_Z * (1 / L1 ^ 22) = M_Z / L1 ^ 22 by ring]; exact hMZ_small)
      have hM0_hi : M_Z * (level L1 1).r 1 s ≤ (π - P.hi) / 2 := by rw [hPhi]; linarith [hMr_le.trans (min_le_left _ _)]
      -- Bound `‖us V s z - (torusU P z.2, 0)‖ ≤ C_du / L1 ^ 22` everywhere via `vel_norm_le_of_fderiv_bound`!
      have hsub_fd := (graphScalarT_and_sub_b_fderiv_le hP hSm (hZs_per_odd s hs).1
        (by rw [hPlo]; linarith [hMr_le.trans (min_le_left _ _)]) hM0_hi
        ((hMr_le.trans (min_le_right _ _)).trans (by norm_num)) hφ0_P hφ1_P).2
      obtain ⟨hθ_c1, hθ_per⟩ := graphScalarT_c1 hP hSm (hZs_per_odd s hs).1 hM0_hi
      have hb_c1 : ContDiff ℝ 1 (fun w : ℝ × ℝ => P.b w.2) := (hP.b_smooth.of_le (by simp)).comp contDiff_snd
      have hCdu_nn : 0 ≤ C_du := by dsimp only [C_du]; positivity
      have hdu_bd : ∀ z : ℝ × ℝ, ‖us V s z - (torusU P z.2, 0)‖ ≤ C_du / L1 ^ 22 := fun z => by
        have hbd_nn : 0 ≤ (4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (2 * (M_Z * (level L1 1).r 1 s)) :=
          mul_nonneg (by positivity) (mul_nonneg (by norm_num) (mul_nonneg hMZ_nn hr.1.le))
        have h1 := hvel_bd (fun w => graphScalarT P (Zs V s) w - P.b w.2)
          (fun w => us V s w - (torusU P w.2, 0))
          ((4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (2 * (M_Z * (level L1 1).r 1 s))) hbd_nn
          (hθ_c1.sub hb_c1)
          (fun x y => ⟨by simp [(hθ_per x y).1], by simp [(hθ_per x y).2, torus_b_periodic hP y]⟩)
          (isSQGVelocity_sub hθ_c1.continuous hb_c1.continuous (hZs_sol s hs).1 (torusU_isSQGVelocity hP))
          (fun w => by have := hsub_fd w; linarith) z
        calc ‖us V s z - (torusU P z.2, 0)‖
            ≤ C_vel * ((4 * Cφ0 ^ 2 + 4 * Cφ0 * Cφ1) * (2 * (M_Z * (level L1 1).r 1 s))) := h1
          _ = C_du * (level L1 1).r 1 s := by dsimp only [C_du]; ring
          _ ≤ C_du * (1 / L1 ^ 22) := mul_le_mul_of_nonneg_left hr.2 hCdu_nn
          _ = C_du / L1 ^ 22 := by ring
      set z := (p.1, p.2 + Zs V s p)
      have hu2 : |(us V s z).2| ≤ C_du / L1 ^ 22 := by
        have h1 : |((us V s z - (torusU P z.2, 0)).2)| ≤ C_du / L1 ^ 22 := by
          rw [← Real.norm_eq_abs]; exact (norm_snd_le _).trans (hdu_bd z)
        simpa only [Prod.snd_sub, sub_zero] using h1
      have hu1 : |(us V s z).1| ≤ M_U + C_du / L1 ^ 22 := by
        have h1 : |(us V s z).1 - torusU P z.2| ≤ C_du / L1 ^ 22 := by
          change |((us V s z - (torusU P z.2, 0)).1)| ≤ C_du / L1 ^ 22
          rw [← Real.norm_eq_abs]; exact (norm_fst_le _).trans (hdu_bd z)
        have h2 := hM_U μ hμ_mem' z.2
        have h3 := abs_sub_abs_le_abs_sub (us V s z).1 (torusU P z.2)
        linarith
      have hV_bd : ‖V (s + Params.T L1) z‖ ≤ 1 / L1 ^ 22 := by
        have h0 := hVb (s + Params.T L1) ⟨by linarith [hs.1], by linarith [hs.2]⟩ 0 z
        rw [norm_iteratedFDeriv_zero] at h0
        exact h0.trans (le_trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le) hexp_L22)
      have hV1 : |(V (s + Params.T L1) z).1| ≤ 1 / L1 ^ 22 := by rw [← Real.norm_eq_abs]; exact (norm_fst_le _).trans hV_bd
      have hV2 : |(V (s + Params.T L1) z).2| ≤ 1 / L1 ^ 22 := by rw [← Real.norm_eq_abs]; exact (norm_snd_le _).trans hV_bd
      have hZx : |deriv (fun x => Zs V s (x, p.2)) p.1| ≤ M_Z / L1 ^ 22 := by
        have hZ_cd1 : ContDiffOn ℝ 1 (Zs V s) ((univ : Set ℝ) ×ˢ P.E) := by simpa only [Nat.cast_one] using hSm.bound1.1
        have hcomp : HasFDerivWithinAt (fun x => Zs V s (x, p.2))
            ((fderivWithin ℝ (Zs V s) ((univ : Set ℝ) ×ˢ P.E) p).comp
              ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) (univ : Set ℝ) p.1 := by
          have hmaps : MapsTo (fun x : ℝ => (x, p.2)) (univ : Set ℝ) ((univ : Set ℝ) ×ˢ P.E) :=
            fun _ _ => ⟨trivial, hp⟩
          exact (hZ_cd1.differentiableOn (by simp) p ⟨trivial, hp⟩).hasFDerivWithinAt.comp p.1
            ((hasFDerivWithinAt_id p.1 (univ : Set ℝ)).prodMk (hasFDerivWithinAt_const p.2 p.1 (univ : Set ℝ))) hmaps
        have hd : HasDerivAt (fun x => Zs V s (x, p.2)) (fderivWithin ℝ (Zs V s) ((univ : Set ℝ) ×ˢ P.E) p (1, 0)) p.1 := by
          simpa using hcomp.hasDerivWithinAt.hasDerivAt Filter.univ_mem
        rw [hd.deriv]
        have h1 := (fderivWithin ℝ (Zs V s) ((univ : Set ℝ) ×ˢ P.E) p).le_opNorm (1, 0)
        simp only [Real.norm_eq_abs, Prod.norm_def, abs_one, abs_zero, max_eq_left zero_le_one, mul_one] at h1
        have h2 := hSm.bound1.2 1 le_rfl p ⟨trivial, hp⟩
        rw [norm_iteratedFDerivWithin_one (Zs V s) (hU_PE p ⟨trivial, hp⟩)] at h2
        calc |fderivWithin ℝ (Zs V s) ((univ : Set ℝ) ×ˢ P.E) p (1, 0)|
            ≤ M_Z * (level L1 1).r 1 s := h1.trans h2
          _ ≤ M_Z * (1 / L1 ^ 22) := mul_le_mul_of_nonneg_left hr.2 hMZ_nn
          _ = M_Z / L1 ^ 22 := by ring
      have hL22_ge1 : (1 : ℝ) ≤ L1 ^ 22 := one_le_pow₀ hL1_ge1
      have hdu1_le : M_U + C_du / L1 ^ 22 + 1 / L1 ^ 22 ≤ M_U + C_du + 1 := by
        have ha1 : C_du / L1 ^ 22 ≤ C_du := div_le_self hCdu_nn hL22_ge1
        have ha2 : 1 / L1 ^ 22 ≤ 1 := div_le_one_of_le₀ hL22_ge1 (by positivity)
        linarith
      dsimp only [graphRHS, graphC, graphA]
      simp only [div_one, one_mul, zero_mul, add_zero]
      calc |(us V s z).2 + (V (s + Params.T L1) z).2 - ((us V s z).1 + (V (s + Params.T L1) z).1) *
              deriv (fun x => Zs V s (x, p.2)) p.1|
          ≤ |(us V s z).2| + |(V (s + Params.T L1) z).2| +
              (|(us V s z).1| + |(V (s + Params.T L1) z).1|) * |deriv (fun x => Zs V s (x, p.2)) p.1| := by
            have h1 := abs_sub ((us V s z).2 + (V (s + Params.T L1) z).2)
              (((us V s z).1 + (V (s + Params.T L1) z).1) * deriv (fun x => Zs V s (x, p.2)) p.1)
            rw [abs_mul] at h1
            have h2 := abs_add_le (us V s z).2 (V (s + Params.T L1) z).2
            have h3 := abs_add_le (us V s z).1 (V (s + Params.T L1) z).1
            have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (deriv (fun x => Zs V s (x, p.2)) p.1))
            linarith
        _ ≤ C_du / L1 ^ 22 + 1 / L1 ^ 22 + (M_U + C_du + 1) * (M_Z / L1 ^ 22) := by
            refine add_le_add (add_le_add hu2 hV2) ?_
            exact mul_le_mul (by linarith) hZx (abs_nonneg _) (by dsimp only [M_U]; positivity)
        _ = C_Z_dot / L1 ^ 22 := by dsimp only [C_Z_dot]; ring
    -- Lipschitz bound on `t ↦ jac (us V (t - T)) 0`!
    have hA_lip : ∀ t₁ ∈ Icc 0 (Params.T L1), ∀ t₂ ∈ Icc 0 (Params.T L1),
        frob (jac (us V (t₁ - Params.T L1)) 0 - jac (us V (t₂ - Params.T L1)) 0) ≤
          C_lip / L1 ^ 22 * |t₁ - t₂| := fun t₁ ht₁ t₂ ht₂ => by
      have hs₁ := hshift_mem t₁ ht₁
      have hs₂ := hshift_mem t₂ ht₂
      have hZ_diff : ∀ p : ℝ × ℝ, p.2 ∈ P.E →
          |Zs V (t₁ - Params.T L1) p - Zs V (t₂ - Params.T L1) p| ≤ C_Z_dot / L1 ^ 22 * |t₁ - t₂| := fun p hp => by
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-Params.T L1) 0)
          (f := fun σ => Zs V σ p) (f' := fun σ => graphRHS 1 0 (V (σ + Params.T L1)) (us V σ) (Zs V σ) p)
          (C := C_Z_dot / L1 ^ 22) (fun σ hσ => (hZs_sol σ hσ).2 p hp)
          (fun σ hσ => by rw [Real.norm_eq_abs]; exact hZs_dot_bd σ hσ p hp) (convex_Icc _ _) hs₂ hs₁
        simpa only [Real.norm_eq_abs, show (t₁ - Params.T L1) - (t₂ - Params.T L1) = t₁ - t₂ by ring] using hmvt
      have hSm1 := hSmall_Zs V hVt hVb (t₁ - Params.T L1) hs₁
      have hSm2 := hSmall_Zs V hVt hVb (t₂ - Params.T L1) hs₂
      have hrmax_nn : 0 ≤ max ((level L1 1).r 1 (t₁ - Params.T L1)) ((level L1 1).r 1 (t₂ - Params.T L1)) :=
        (hr_bds _ hs₁).1.le.trans (le_max_left _ _)
      have hrmax_le : max ((level L1 1).r 1 (t₁ - Params.T L1)) ((level L1 1).r 1 (t₂ - Params.T L1)) ≤ 1 / L1 ^ 22 :=
        max_le (hr_bds _ hs₁).2 (hr_bds _ hs₂).2
      set M_hi : ℝ := M_Z * max ((level L1 1).r 1 (t₁ - Params.T L1)) ((level L1 1).r 1 (t₂ - Params.T L1))
      have hM_hi_min : M_hi ≤ min (a / 8) (1 / 8) :=
        (mul_le_mul_of_nonneg_left hrmax_le hMZ_nn).trans
          (by rw [show M_Z * (1 / L1 ^ 22) = M_Z / L1 ^ 22 by ring]; exact hMZ_small)
      have hM_max : M_hi ≤ a / 8 := hM_hi_min.trans (min_le_left _ _)
      have hM_hi_8 : M_hi ≤ 1 / 8 := hM_hi_min.trans (min_le_right _ _)
      have hSm1' : SmallZ P 1 M_hi M_hi (Zs V (t₁ - Params.T L1)) :=
        ⟨mul_nonneg hMZ_nn hrmax_nn, mul_nonneg hMZ_nn hrmax_nn,
         fun p hp => (hSm1.bound0 p hp).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hMZ_nn),
         ⟨hSm1.bound1.1, fun k hk p hp => (hSm1.bound1.2 k hk p hp).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hMZ_nn)⟩,
         by rw [hPlo]; linarith, by linarith⟩
      have hSm2' : SmallZ P 1 M_hi M_hi (Zs V (t₂ - Params.T L1)) :=
        ⟨mul_nonneg hMZ_nn hrmax_nn, mul_nonneg hMZ_nn hrmax_nn,
         fun p hp => (hSm2.bound0 p hp).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hMZ_nn),
         ⟨hSm2.bound1.1, fun k hk p hp => (hSm2.bound1.2 k hk p hp).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hMZ_nn)⟩,
         by rw [hPlo]; linarith, by linarith⟩
      have hCZdot_nn : 0 ≤ C_Z_dot := by dsimp only [C_Z_dot, M_U, C_du]; positivity
      have hst := (hplat_jac P hP hPlo hPhi Cφ0 hCφ0.le hφ0_P).2.1
        (Zs V (t₁ - Params.T L1)) (Zs V (t₂ - Params.T L1))
        (us V (t₁ - Params.T L1)) (us V (t₂ - Params.T L1)) M_hi M_hi (C_Z_dot / L1 ^ 22 * |t₁ - t₂|)
        hSm1' (hZs_per_odd _ hs₁).1 hM_max (hZs_sol _ hs₁).1 hSm2' (hZs_per_odd _ hs₂).1 (hZs_sol _ hs₂).1
        (by positivity) hZ_diff
      calc frob (jac (us V (t₁ - Params.T L1)) 0 - jac (us V (t₂ - Params.T L1)) 0)
          ≤ C_jac * Cφ0 ^ 2 * (C_Z_dot / L1 ^ 22 * |t₁ - t₂|) := hst
        _ = C_lip / L1 ^ 22 * |t₁ - t₂| := by dsimp only [C_lip]; ring
    -- Continuity of `t ↦ a₁ • jac (vel V t) 0` on `[0, T]` entrywise directly from `hA_lip`!
    have hent_le_frob : ∀ (M : Mat2) (i j : Fin 2), |M i j| ≤ frob M := fun M i j => by
      rw [← Real.sqrt_sq_eq_abs]; unfold frob; apply Real.sqrt_le_sqrt
      fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
        nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
    have hA_cont : ContinuousOn (fun t => a₁ • jac (vel V t) 0) (Icc 0 (Params.T L1)) := by
      refine ContinuousOn.congr (f := fun t => jac (us V (t - Params.T L1)) 0) ?_ (fun t ht => hA_eq t ht)
      refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      rw [Metric.continuousOn_iff]
      intro t₀ ht₀ ε hε
      have hClip_nn : 0 ≤ C_lip := by dsimp only [C_lip, C_Z_dot, M_U, C_du]; positivity
      refine ⟨ε / (C_lip / L1 ^ 22 + 1), by positivity, fun t ht hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hfrob := hA_lip t ht t₀ ht₀
      have hent_le : |jac (us V (t - Params.T L1)) 0 i j - jac (us V (t₀ - Params.T L1)) 0 i j| ≤
          frob (jac (us V (t - Params.T L1)) 0 - jac (us V (t₀ - Params.T L1)) 0) :=
        hent_le_frob (jac (us V (t - Params.T L1)) 0 - jac (us V (t₀ - Params.T L1)) 0) i j
      calc |jac (us V (t - Params.T L1)) 0 i j - jac (us V (t₀ - Params.T L1)) 0 i j|
          ≤ frob (jac (us V (t - Params.T L1)) 0 - jac (us V (t₀ - Params.T L1)) 0) := hent_le
        _ ≤ C_lip / L1 ^ 22 * |t - t₀| := hfrob
        _ < (C_lip / L1 ^ 22 + 1) * (ε / (C_lip / L1 ^ 22 + 1)) := by
            have h1 : C_lip / L1 ^ 22 * |t - t₀| ≤ (C_lip / L1 ^ 22 + 1) * |t - t₀| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
            exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hdist (by positivity))
        _ = ε := mul_div_cancel₀ ε (by positivity)
    -- Verify `WaveHyp` directly!
    have hsol_wave : ∀ n₀ : ℕ, WaveHyp W 1 n₀ (level L1 1) 1 (fun t => t - Params.T L1)
        (fun t => a₁ • jac (vel V t) 0) := fun n₀ => by
      refine ⟨by rwa [hT_eq], fun t ht => ?_, fun t ht hle => ?_, fun t ht _ => ?_, fun t₁ ht₁ t₂ ht₂ _ _ => ?_⟩
      · rw [hA_eq t (hT_eq ▸ ht)]
        have hs := hshift_mem t (hT_eq ▸ ht)
        have hSm := hSmall_Zs V hVt hVb (t - Params.T L1) hs
        have hM_le : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ a / 8 :=
          (mul_le_mul_of_nonneg_left (hr_bds _ hs).2 hMZ_nn).trans
            (by rw [show M_Z * (1 / L1 ^ 22) = M_Z / L1 ^ 22 by ring]; exact hMZ_small.trans (min_le_left _ _))
        exact ((hplat_jac P hP hPlo hPhi Cφ0 hCφ0.le hφ0_P).1 _ _ _ _ hSm (hZs_per_odd _ hs).1 hM_le (hZs_sol _ hs).1).2.1
      · exfalso
        have hlog : 1 < log L1 := by rw [Real.lt_log_iff_exp_lt hL0]; linarith [Real.exp_one_lt_d9]
        have hS : (level L1 1).S 1 = (log L1 ^ 2) ^ 2 * L1 ^ 12 := by
          unfold Level.S Level.h level; simp only [Params.log_Q, Params.L_one]; rw [div_div_eq_mul_div, div_one]
        have h1 : 1 < log L1 ^ 2 := one_lt_pow₀ hlog (by norm_num)
        have h2 : 1 < (log L1 ^ 2) ^ 2 := one_lt_pow₀ h1 (by norm_num)
        have hT_lt_S : Params.T L1 < (level L1 1).S 1 := by
          unfold Params.T; rw [hS]
          have hL12 : (0 : ℝ) < L1 ^ 12 := by positivity
          simpa only [one_mul] using mul_lt_mul_of_pos_right h2 hL12
        linarith [ht.1]
      · rw [hA_eq t (hT_eq ▸ ht)]
        have hs := hshift_mem t (hT_eq ▸ ht)
        have hr := hr_bds (t - Params.T L1) hs
        set r := (level L1 1).r 1 (t - Params.T L1)
        have hr_pos : 0 < r := hr.1
        have hSm := hSmall_Zs V hVt hVb (t - Params.T L1) hs
        have hM_le : M_Z * r ≤ a / 8 :=
          (mul_le_mul_of_nonneg_left hr.2 hMZ_nn).trans
            (by rw [show M_Z * (1 / L1 ^ 22) = M_Z / L1 ^ 22 by ring]; exact hMZ_small.trans (min_le_left _ _))
        have h1_part := (hplat_jac P hP hPlo hPhi Cφ0 hCφ0.le hφ0_P).1 _ _ _ _ hSm (hZs_per_odd _ hs).1 hM_le (hZs_sol _ hs).1
        have h01_err : |jac (us V (t - Params.T L1)) 0 0 1 - deriv (torusU P) 0| ≤ C_diag * r := by
          simpa only [C_diag, mul_assoc] using h1_part.2.2.1
        have h00_err : |jac (us V (t - Params.T L1)) 0 0 0| ≤ C_diag * r := by
          simpa only [C_diag, mul_assoc] using h1_part.2.2.2
        -- Lower-left entry `jac 1 0` via Part 3 + `torus_linear_saddle_integral`!
        have h10_part := (hplat_jac P hP hPlo hPhi Cφ0 hCφ0.le hφ0_P).2.2 _ _ _ _ hSm (hZs_per_odd _ hs).1 hM_le (hZs_sol _ hs).1
          (fun p => r * Z1 (torusShear P) 1 μ q Pv p) (r / L1 ^ 10) (by positivity)
          (fun p hp => by
            have h0 := (hZs_approx (t - Params.T L1) hs).2 0 (Nat.zero_le 1) p ⟨trivial, hp⟩
            rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, hL_eq] at h0)
          (continuousOn_const.mul hZ1_cm1.1.continuousOn)
        have hlin_id : ∫ x' in (-π)..π, ∫ y in P.E,
            P.p y * (r * Z1 (torusShear P) 1 μ q Pv (x', y)) * (fderiv ℝ velKernel (-x', -y) (1, 0)).2 =
            r * saddleCoeff (torusShear P) 1 μ q := by
          have hpull : ∀ x' : ℝ, (∫ y in P.E, P.p y * (r * Z1 (torusShear P) 1 μ q Pv (x', y)) *
              (fderiv ℝ velKernel (-x', -y) (1, 0)).2) =
              r * ∫ y in P.E, P.p y * Z1 (torusShear P) 1 μ q Pv (x', y) *
                (fderiv ℝ velKernel (-x', -y) (1, 0)).2 := fun x' => by
            rw [← integral_const_mul]; refine setIntegral_congr_fun
              ((measurableSet_le measurable_const measurable_abs).inter (measurableSet_le measurable_abs measurable_const))
              fun y _ => by ring
          simp_rw [hpull]
          rw [intervalIntegral.integral_const_mul]
          congr 1
          exact torus_linear_saddle_integral hP hc (hF.U_lower μ hμ_mem') (hF.U_odd μ hμ_mem') hTuned'
            (by simpa only [Nat.cast_one] using hZ1_cm1.1)
        rw [hlin_id] at h10_part
        have h10_err : |jac (us V (t - Params.T L1)) 0 1 0 - r * saddleCoeff (torusShear P) 1 μ q| ≤
            C_err * (r / L1 ^ 10 + r ^ 2) := by
          have h1 : r / L1 ^ 10 + (M_Z * r) ^ 2 ≤ (1 + M_Z ^ 2) * (r / L1 ^ 10 + r ^ 2) := by
            have hA : r / L1 ^ 10 ≤ (1 + M_Z ^ 2) * (r / L1 ^ 10) :=
              le_mul_of_one_le_left (by positivity) (by linarith [sq_nonneg M_Z])
            have hB : (M_Z * r) ^ 2 ≤ (1 + M_Z ^ 2) * r ^ 2 := by
              rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg r)
            have hadd := add_le_add hA hB
            linarith
          calc _ ≤ C_jac * Cφ0 ^ 2 * (r / L1 ^ 10 + (M_Z * r) ^ 2) := h10_part
            _ ≤ C_jac * Cφ0 ^ 2 * ((1 + M_Z ^ 2) * (r / L1 ^ 10 + r ^ 2)) :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg hCj_pos.le (sq_nonneg Cφ0))
            _ = C_err * (r / L1 ^ 10 + r ^ 2) := by dsimp only [C_err]; ring
        -- Bounds on `deriv (torusU P) 0` and `saddleCoeff`!
        have hU'_lo : c_base ≤ deriv (torusU P) 0 := (min_le_left _ _).trans (hF.U'_lower μ hμ_mem')
        have hU'_hi : deriv (torusU P) 0 ≤ C_base := (hF.U'_upper μ hμ_mem').trans (le_max_left _ _)
        have hcb_le_Cb : c_base ≤ C_base := hU'_lo.trans hU'_hi
        have hsad_bds := hsad_pos L1 q Pv hL_s hTuned
        have hsad_lo : c_base ≤ saddleCoeff (torusShear P) 1 μ q :=
          (min_le_right _ _).trans (by simpa only [P, μ, hL_eq] using hsad_bds.1)
        have hsad_hi : saddleCoeff (torusShear P) 1 μ q ≤ C_base :=
          (show saddleCoeff (torusShear P) 1 μ q ≤ C_s by simpa only [P, μ, hL_eq] using hsad_bds.2).trans
            ((le_max_left _ _).trans (le_max_right _ _))
        -- Smallness: `(C_err + C_diag) * (1 / L1 ^ 10 + r) ≤ c_base / 2`!
        have hCerr_nn : 0 ≤ C_err := by dsimp only [C_err]; positivity
        have hCdiag_nn : 0 ≤ C_diag := by dsimp only [C_diag]; positivity
        have herr_small : (C_err + C_diag) * (1 / L1 ^ 10 + r) ≤ c_base / 2 := by
          have hL_cb : 4 * (C_err + C_diag + 1) / c_base + 1 ≤ L1 :=
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_small
          have h1 : 1 / L1 ^ 10 ≤ 1 / L1 := one_div_le_one_div_of_le hL0 (by
            calc L1 = L1 ^ 1 := (pow_one L1).symm
              _ ≤ L1 ^ 10 := pow_le_pow_right₀ hL1_ge1 (by norm_num))
          have h2 : r ≤ 1 / L1 := hr.2.trans (one_div_le_one_div_of_le hL0 hL22_ge)
          have h3 : 2 * (C_err + C_diag + 1) / L1 ≤ c_base / 2 := by
            rw [div_le_iff₀ hL0]
            have h4 : 4 * (C_err + C_diag + 1) / c_base ≤ L1 := by linarith
            rw [div_le_iff₀ hc_base] at h4; linarith
          calc (C_err + C_diag) * (1 / L1 ^ 10 + r)
              ≤ (C_err + C_diag + 1) * (1 / L1 + 1 / L1) :=
                mul_le_mul (by linarith) (add_le_add h1 h2) (by positivity) (by positivity)
            _ = 2 * (C_err + C_diag + 1) / L1 := by ring
            _ ≤ c_base / 2 := h3
        have hCdiag_r : C_diag * r ≤ c_base / 2 := by
          have h1 : C_diag * r ≤ (C_err + C_diag) * (1 / L1 ^ 10 + r) :=
            mul_le_mul (le_add_of_nonneg_left hCerr_nn) (le_add_of_nonneg_left (by positivity))
              hr_pos.le (add_nonneg hCerr_nn hCdiag_nn)
          exact h1.trans herr_small
        have hCerr_r : C_err * (r / L1 ^ 10 + r ^ 2) ≤ (c_base / 2) * r := by
          have h1 : C_err * (r / L1 ^ 10 + r ^ 2) = C_err * (1 / L1 ^ 10 + r) * r := by ring
          have h2 : C_err * (1 / L1 ^ 10 + r) * r ≤ (C_err + C_diag) * (1 / L1 ^ 10 + r) * r :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCdiag_nn) (by positivity))
              hr_pos.le
          rw [h1]
          exact h2.trans (mul_le_mul_of_nonneg_right herr_small hr_pos.le)
        have hWc_eq : W.c = c_base / 2 := hWc
        have hWC_2Cb : 2 * C_base ≤ W.C := hWC.symm ▸ le_max_left _ _
        have hWC_diag : C_diag ≤ W.C := hWC.symm ▸ (le_max_left _ _).trans (le_max_right _ _)
        have hinv_nn : (0 : ℝ) ≤ ((level L1 1).L ^ 100)⁻¹ := by rw [hL_eq]; positivity
        refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
        · linarith [(abs_le.mp h01_err).1]
        · linarith [(abs_le.mp h01_err).2]
        · have : C_diag * r ≤ W.C * r := mul_le_mul_of_nonneg_right hWC_diag hr_pos.le
          linarith
        · have h1 : c_base * r ≤ r * saddleCoeff (torusShear P) 1 μ q := by
            rw [mul_comm r]; exact mul_le_mul_of_nonneg_right hsad_lo hr_pos.le
          rw [hWc_eq]
          linarith [(abs_le.mp h10_err).1]
        · have h1 : r * saddleCoeff (torusShear P) 1 μ q ≤ C_base * r := by
            rw [mul_comm r]; exact mul_le_mul_of_nonneg_right hsad_hi hr_pos.le
          have h3 : (C_base + c_base / 2) * r ≤ W.C * r := mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
          linarith [(abs_le.mp h10_err).2]
      · rw [hA_eq t₁ (hT_eq ▸ ht₁), hA_eq t₂ (hT_eq ▸ ht₂), hL_eq, show (t₁ - Params.T L1) - (t₂ - Params.T L1) = t₁ - t₂ by ring]
        have hWC_lip : C_lip ≤ W.C := hWC.symm ▸ (le_max_right _ _).trans (le_max_right _ _)
        exact (hA_lip t₁ (hT_eq ▸ ht₁) t₂ (hT_eq ▸ ht₂)).trans
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hWC_lip (by positivity)) (abs_nonneg _))
    exact {
      c1 := hsol_c1
      periodic := hsol_per
      init := hsol_init
      vel := hsol_vel
      eqn := hsol_eqn
      grad := hsol_grad
      even := hsol_even
      range := hsol_range
      plateau := hsol_plateau
      drift := hsol_drift
      wave := hsol_wave
    }
  · -- Continuity of `V ↦ (t ↦ a₁ • jac (vel V t) 0)` uniformly on `[0, T]`!
    intro Vn V hVn hVt hVb hTend ε hε
    have hVn' : ∀ n, TorusField (Params.T L1) (Vn n) ∧
        FieldBound (Params.T L1) (Vn n) (fun i => Cs' i * exp (-c_fld * L1)) :=
      fun n => ⟨(hVn n).1, hFb_mono _ _ (Vn n) (hVn n).2⟩
    have hVb' := hFb_mono _ _ V hVb
    set δ : ℝ := ε / (C_jac * Cφ0 ^ 2 + 1)
    obtain ⟨n₀, hn₀⟩ := hcont_V Vn V hVn' hVt hVb' hTend δ (by positivity)
    refine ⟨n₀, fun n hn t ht => ?_⟩
    have hs : t - Params.T L1 ∈ Icc (-Params.T L1) 0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hA_eq_any : ∀ W', TorusField (Params.T L1) W' →
        FieldBound (Params.T L1) W' (fun i => Cs' i * exp (-c_fld * L1)) →
        a₁ • jac (vel W' t) 0 = jac (us W' (t - Params.T L1)) 0 := fun W' hW't hW'b => by
      have hfd_eq : fderiv ℝ (vel W' t) 0 = a₁⁻¹ • fderiv ℝ (us W' (t - Params.T L1)) 0 := by
        change fderiv ℝ (a₁⁻¹ • us W' (t - Params.T L1)) 0 = _
        exact fderiv_const_smul (hus_diff0 W' hW't hW'b (t - Params.T L1) hs) a₁⁻¹
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jac, hfd_eq, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha₁_pos.ne']
    dsimp only
    rw [hA_eq_any (Vn n) (hVn' n).1 (hVn' n).2, hA_eq_any V hVt hVb']
    have hSm1 := hSmall_Zs (Vn n) (hVn' n).1 (hVn' n).2 (t - Params.T L1) hs
    have hSm2 := hSmall_Zs V hVt hVb' (t - Params.T L1) hs
    have hM_le : M_Z * (level L1 1).r 1 (t - Params.T L1) ≤ a / 8 :=
      (mul_le_mul_of_nonneg_left (hr_bds _ hs).2 hMZ_nn).trans
        (by rw [show M_Z * (1 / L1 ^ 22) = M_Z / L1 ^ 22 by ring]; exact hMZ_small.trans (min_le_left _ _))
    have hdiff_pt : ∀ q' : ℝ × ℝ, q'.2 ∈ P.E →
        |Zs (Vn n) (t - Params.T L1) q' - Zs V (t - Params.T L1) q'| ≤ δ := fun q' hq' => by
      have h0 := (hn₀ n hn (t - Params.T L1) hs).2 0 (Nat.zero_le 1) q' ⟨trivial, hq'⟩
      rwa [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h0
    have hst := (hplat_jac P hP hPlo hPhi Cφ0 hCφ0.le hφ0_P).2.1
      (Zs (Vn n) (t - Params.T L1)) (Zs V (t - Params.T L1))
      (us (Vn n) (t - Params.T L1)) (us V (t - Params.T L1)) _ _ δ
      hSm1 ((hsol_all _ (hVn' n).1 (hVn' n).2).2.2.1 _ hs).1 hM_le
      ((hsol_all _ (hVn' n).1 (hVn' n).2).2.2.2.1 _ hs).1
      hSm2 ((hsol_all _ hVt hVb').2.2.1 _ hs).1 ((hsol_all _ hVt hVb').2.2.2.1 _ hs).1
      (by positivity) hdiff_pt
    calc frob (jac (us (Vn n) (t - Params.T L1)) 0 - jac (us V (t - Params.T L1)) 0)
        ≤ C_jac * Cφ0 ^ 2 * δ := hst
      _ ≤ (C_jac * Cφ0 ^ 2 + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

end SQG.NonlinClose

