/-
`C^m` spatial regularity and `C¹` joint `(t, ξ)` regularity of the global characteristic flow
`Ψ(s, t, ξ)` of a time-continuous, spatially-`C^m` bounded velocity field `V : ℝ → ℝ² → ℝ²`
on `[0, T] × ℝ²` (requiring NO time differentiability of `V`).

Zero `sorry`, strictly standard Lean axioms.
-/
import Sqg.Transport.Volterra
import Sqg.Transport.Nemytskii
import Sqg.Transport.ImplicitWithin

open Real Set Filter Topology
open scoped ContDiff NNReal

local notation "I" => unitInterval

noncomputable section

namespace SQG.BackScalar

/-! ### Part 1: Finite-order `C^m` Nemytskii theorem (no time derivatives needed) -/

section SpatialNem

universe u
variable {P F : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Spatial `C^m` regularity hypothesis on a time-dependent map `g : ℝ → P → F` on `[0, 1] × P`. -/
def SpatialContDiff (m : ℕ) (g : ℝ → P → F) : Prop :=
  (∀ σ ∈ Icc (0 : ℝ) 1, ContDiff ℝ m (g σ)) ∧
  (∀ r ≤ m, ContinuousOn (fun q : ℝ × P => iteratedFDeriv ℝ r (g q.1) q.2) (Icc (0 : ℝ) 1 ×ˢ univ))

lemma SpatialContDiff.continuousOn {m : ℕ} {g : ℝ → P → F} (hg : SpatialContDiff m g) :
    ContinuousOn (fun q : ℝ × P => g q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have h0 := hg.2 0 (Nat.zero_le m)
  have heq : (fun q : ℝ × P => g q.1 q.2) =
      (fun T => T (Fin.elim0)) ∘ (fun q : ℝ × P => iteratedFDeriv ℝ 0 (g q.1) q.2) := by
    funext q; simp
  rw [heq]
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => P) F Fin.elim0).continuous).comp_continuousOn h0

lemma SpatialContDiff.deriv_space {m : ℕ} {g : ℝ → P → F} (hg : SpatialContDiff (m + 1) g) :
    SpatialContDiff m (fun σ p => _root_.fderiv ℝ (g σ) p) := by
  refine ⟨fun σ hσ => (hg.1 σ hσ).fderiv_right (by norm_cast), fun r hr => ?_⟩
  have h1 := hg.2 (r + 1) (by omega)
  have heq : (fun q : ℝ × P => iteratedFDeriv ℝ r (fun p => _root_.fderiv ℝ (g q.1) p) q.2) =
      (continuousMultilinearCurryRightEquiv' ℝ r P F) ∘
        (fun q : ℝ × P => iteratedFDeriv ℝ (r + 1) (g q.1) q.2) := by
    funext q
    have h := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := g q.1) (n := r) (x := q.2)
    exact (LinearIsometryEquiv.symm_apply_eq _).mp h.symm
  rw [heq]
  exact (continuousMultilinearCurryRightEquiv' ℝ r P F).continuous.comp_continuousOn h1

lemma hasFDerivAt_nem_spatial {g : ℝ → P → F} (hg : SpatialContDiff 1 g) (β : C(I, P)) :
    HasFDerivAt (nem g) (appC (nem (fun σ p => fderiv ℝ (g σ) p) β)) β := by
  have hgc : ContinuousOn (fun q : ℝ × P => g q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ univ) := hg.continuousOn
  have hdc : ContinuousOn (fun q : ℝ × P => fderiv ℝ (g q.1) q.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hg.deriv_space.continuousOn
  have hβ : β ∈ curvesIn (univ : Set P) := fun _ => mem_univ _
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := exists_dist_lt_near_curve hdc hβ hε
  filter_upwards [Metric.ball_mem_nhds β hδ] with β' hβ'
  have hβ'_mem : β' ∈ curvesIn (univ : Set P) := fun _ => mem_univ _
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro σ
  have hnem_d : nem (fun σ p => fderiv ℝ (g σ) p) β σ = fderiv ℝ (g σ) (β σ) :=
    nem_apply (S := univ) (g := fun σ p => fderiv ℝ (g σ) p) hdc hβ σ
  have e : (nem g β' - nem g β - appC (nem (fun σ p => fderiv ℝ (g σ) p) β) (β' - β)) σ =
      g σ (β' σ) - g σ (β σ) - fderiv ℝ (g σ) (β σ) (β' σ - β σ) := by
    simp only [sub_apply, appC_apply, nem_apply hgc hβ'_mem, nem_apply hgc hβ, hnem_d]
  rw [e]
  have hconv : Convex ℝ (Metric.ball (β σ) δ) := convex_ball _ _
  have key := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := g σ)
    (f' := fderiv ℝ (g σ)) (φ := fderiv ℝ (g σ) (β σ)) (C := ε)
    (s := Metric.ball (β σ) δ)
    (fun x _ => ((hg.1 σ σ.2).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (fun x hx => by rw [← dist_eq_norm]; exact (h σ x (mem_univ _) hx).le)
    (Metric.mem_ball_self hδ)
    (lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist σ) hβ')
  exact key.trans (mul_le_mul_of_nonneg_left ((β' - β).norm_coe_le_norm σ) hε.le)

theorem contDiff_nem_spatial : ∀ (m : ℕ) (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → P → F), SpatialContDiff m g → ContDiff ℝ m (nem g) := by
  intro m
  induction m with
  | zero =>
    intro F _ _ g hg
    rw [Nat.cast_zero, contDiff_zero]
    have hcont := continuousOn_nem hg.continuousOn
    have huniv : curvesIn (univ : Set P) = univ := by ext β; simp [curvesIn]
    rw [huniv, continuousOn_univ] at hcont
    exact hcont
  | succ m ih =>
    intro F _ _ g hg
    have h1 : SpatialContDiff 1 g :=
      ⟨fun σ hσ => (hg.1 σ hσ).of_le (by exact_mod_cast (show 1 ≤ m + 1 by omega)),
       fun r hr => hg.2 r (by omega)⟩
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun β => (hasFDerivAt_nem_spatial h1 β).differentiableAt, by simp, ?_⟩
    have hfderiv_eq : fderiv ℝ (nem g) = fun β => appC (nem (fun σ p => fderiv ℝ (g σ) p) β) :=
      funext fun β => (hasFDerivAt_nem_spatial h1 β).fderiv
    rw [hfderiv_eq]
    have h0 : ContDiff ℝ (m : WithTop ℕ∞) (appC (P := P) (F := F)) :=
      ContinuousLinearMap.contDiff _
    exact h0.comp (ih (P →L[ℝ] F) (fun σ p => fderiv ℝ (g σ) p) hg.deriv_space)

end SpatialNem

/-! ### Part 2: Finite-order `C^m` Implicit Function Theorem on `univ` -/

theorem contDiff_of_implicit_nat {P B : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [CompleteSpace P] [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {m : ℕ} (hm : 1 ≤ m) {G : P × B → B} (hG : ContDiff ℝ m G)
    {Y : P → B} (hY : Continuous Y) (hGY : ∀ p, G (p, Y p) = 0)
    (hinv : ∀ p, ∃ e : B ≃L[ℝ] B, (e : B →L[ℝ] B) =
      (fderiv ℝ G (p, Y p)).comp (ContinuousLinearMap.inr ℝ P B)) :
    ContDiff ℝ m Y := by
  set G' : P × B → (P × B →L[ℝ] B) := fderiv ℝ G
  have hG'c : ContDiff ℝ (m - 1 : ℕ) G' := by
    have hm' : ((m : ℕ) : WithTop ℕ∞) = ((m - 1 : ℕ) : WithTop ℕ∞) + 1 := by
      exact_mod_cast (show m = m - 1 + 1 by omega)
    rw [hm'] at hG
    exact hG.fderiv_right le_rfl
  set Φ : P → (P →L[ℝ] B) := fun p => (ContinuousLinearMap.snd ℝ P B).comp
    ((ContinuousLinearMap.inverse (graphMap (G' (p, Y p)))).comp (ContinuousLinearMap.inl ℝ P B))
  have hder : ∀ p, HasFDerivAt Y (Φ p) p := by
    intro p
    obtain ⟨e, he⟩ := hinv p
    set f : P × B → P × B := fun q => (q.1, G q)
    set g : P × B → P × B := fun q => (q.1, Y q.1)
    set s : Set (P × B) := univ ×ˢ {0}
    have hGd : HasFDerivAt G (G' (p, Y p)) (p, Y p) :=
      (hG.differentiable (by exact_mod_cast (show m ≠ 0 by omega)) (p, Y p)).hasFDerivAt
    have hfd : HasFDerivWithinAt f
        ((graphEquiv (G' (p, Y p)) e he : (P × B) ≃L[ℝ] (P × B)) : P × B →L[ℝ] P × B) univ
        (g (p, 0)) := by
      have h1 : HasFDerivAt f ((ContinuousLinearMap.fst ℝ P B).prod (G' (p, Y p))) (p, Y p) :=
        hasFDerivAt_fst.prodMk hGd
      have h2 := h1.hasFDerivWithinAt (s := univ)
      convert h2 using 1
      apply ContinuousLinearMap.ext; intro x; ext <;> simp [coe_graphEquiv]
    have hgc : Tendsto g (𝓝[s] (p, 0)) (𝓝[univ] (g (p, 0))) := by
      have hc : Continuous g := continuous_fst.prodMk (hY.comp continuous_fst)
      exact hc.continuousWithinAt.tendsto_nhdsWithin (fun _ _ => mem_univ _)
    have hfg : ∀ᶠ x in 𝓝[s] (p, 0), f (g x) = x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx2 : x.2 = 0 := hx.2
      simp only [f, g, hGY x.1, ← hx2]
    have key := HasFDerivWithinAt.of_local_left_inverse hgc hfd (show (p, (0 : B)) ∈ s from ⟨mem_univ _, rfl⟩) hfg
    have hinl : HasFDerivWithinAt (fun q : P => (q, (0 : B))) (ContinuousLinearMap.inl ℝ P B) univ p :=
      (hasFDerivAt_prodMk_left p (0 : B)).hasFDerivWithinAt
    have h3 := key.comp p hinl (show MapsTo (fun q : P => (q, (0 : B))) univ s from fun _ _ => ⟨mem_univ _, rfl⟩)
    have h4 := (ContinuousLinearMap.snd ℝ P B).hasFDerivAt.comp_hasFDerivWithinAt p h3
    have e1 : Φ p = (ContinuousLinearMap.snd ℝ P B).comp
        ((((graphEquiv (G' (p, Y p)) e he).symm : (P × B) ≃L[ℝ] (P × B)) : P × B →L[ℝ] P × B).comp
          (ContinuousLinearMap.inl ℝ P B)) := by
      simp only [Φ]
      rw [← coe_graphEquiv (G' (p, Y p)) e he, ContinuousLinearMap.inverse_equiv]
    rw [e1]
    exact hasFDerivWithinAt_univ.mp h4
  have hfw : fderiv ℝ Y = Φ := funext fun p => (hder p).fderiv
  have hstep : ∀ n : ℕ, n ≤ m - 1 → ContDiff ℝ n Y → ContDiff ℝ n Φ := by
    intro n hn hYn
    have h1 : ContDiff ℝ n (fun p => G' (p, Y p)) :=
      (hG'c.of_le (by exact_mod_cast hn)).comp (contDiff_id.prodMk hYn)
    have h2 : ContDiff ℝ n (fun p => graphMap (G' (p, Y p))) := by
      simp only [graphMap]
      exact contDiff_const.add (contDiff_const.clm_comp h1)
    have h3 : ContDiff ℝ n (fun p => ContinuousLinearMap.inverse (graphMap (G' (p, Y p)))) := by
      rw [contDiff_iff_contDiffAt]
      intro p
      obtain ⟨e, he⟩ := hinv p
      have h4 : ContDiffAt ℝ n ContinuousLinearMap.inverse (graphMap (G' (p, Y p))) := by
        rw [← coe_graphEquiv (G' (p, Y p)) e he]
        exact contDiffAt_map_inverse _
      exact h4.comp p (h2.contDiffAt)
    exact contDiff_const.clm_comp (h3.clm_comp contDiff_const)
  have hall : ∀ n : ℕ, n ≤ m → ContDiff ℝ n Y := by
    intro n
    induction n with
    | zero => intro _; rw [Nat.cast_zero, contDiff_zero]; exact hY
    | succ n ih =>
      intro hn
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
      refine ⟨fun p => (hder p).differentiableAt, by simp, ?_⟩
      rw [hfw]
      exact hstep n (by omega) (ih (by omega))
  exact hall m le_rfl

/-! ### Part 3: Global characteristic flow `Ψ(s, t, ξ)` of a bounded velocity field -/

/-- A time-continuous, spatially-`C^m` bounded velocity field on `[0, T] × ℝ²`. -/
structure BoundedVel (T : ℝ) (m : ℕ) (B : ℝ) (V : ℝ → ℝ × ℝ → ℝ × ℝ) : Prop where
  B_nonneg : 0 ≤ B
  smooth : ∀ t ∈ Icc 0 T, ContDiff ℝ m (V t)
  cont : ∀ r ≤ m, ContinuousOn (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V a.1) a.2)
    (Icc 0 T ×ˢ univ)
  bound : ∀ t ∈ Icc 0 T, ∀ r ≤ m, ∀ x : ℝ × ℝ, ‖iteratedFDeriv ℝ r (V t) x‖ ≤ B

lemma BoundedVel.continuousOn {T B : ℝ} {m : ℕ} {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV : BoundedVel T m B V) :
    ContinuousOn (fun a : ℝ × (ℝ × ℝ) => V a.1 a.2) (Icc 0 T ×ˢ univ) := by
  have h0 := hV.cont 0 (Nat.zero_le m)
  have heq : (fun a : ℝ × (ℝ × ℝ) => V a.1 a.2) =
      (fun T => T Fin.elim0) ∘ (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 0 (V a.1) a.2) := by
    funext a; simp
  rw [heq]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => ℝ × ℝ) (ℝ × ℝ) Fin.elim0).continuous.comp_continuousOn h0

lemma BoundedVel.norm_le {T B : ℝ} {m : ℕ} {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV : BoundedVel T m B V) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ × ℝ) : ‖V t x‖ ≤ B := by
  have := hV.bound t ht 0 (Nat.zero_le m) x
  rwa [norm_iteratedFDeriv_zero] at this

lemma BoundedVel.fderiv_norm_le {T B : ℝ} {m : ℕ} (hm : 1 ≤ m) {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV : BoundedVel T m B V) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ × ℝ) :
    ‖fderiv ℝ (V t) x‖ ≤ B := by
  have := hV.bound t ht 1 hm x
  rwa [norm_iteratedFDeriv_one] at this

lemma BoundedVel.lipschitzWith {T B : ℝ} {m : ℕ} (hm : 1 ≤ m) {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV : BoundedVel T m B V) {t : ℝ} (ht : t ∈ Icc 0 T) :
    LipschitzWith B.toNNReal (V t) := by
  refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    (fun x => (hV.smooth t ht).differentiable (by exact_mod_cast (show m ≠ 0 by omega)) x) fun x => ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal B hV.B_nonneg]
  exact hV.fderiv_norm_le hm ht x

/-- Two-sided global ODE existence on `[0, T]` through `(t, ξ)`. -/
lemma exists_ode_two_sided {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, γ t = ξ ∧
      ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (V s (γ s)) (Icc 0 T) s := by
  have hcont_t : ∀ x, ContinuousOn (fun s => V s x) (Icc 0 T) := fun x =>
    hV.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, mem_univ _⟩
  let M : ℝ≥0 := B.toNNReal
  have hM : ∀ s ∈ Icc 0 T, ∀ x, ‖V s x‖ ≤ M := fun s hs x => by
    rw [Real.coe_toNNReal B hV.B_nonneg]; exact hV.norm_le hs x
  have hpl : IsPicardLindelof V (tmin := 0) (tmax := T) ⟨t, ht⟩ ξ (M * T.toNNReal) 0 M M :=
    { lipschitzOnWith := fun s hs => (hV.lipschitzWith hm hs).lipschitzOnWith
      continuousOn := fun x _ => hcont_t x
      norm_le := fun s hs x _ => hM s hs x
      mul_max_le := by
        simp only [sub_zero, NNReal.coe_zero, NNReal.coe_mul, Real.coe_toNNReal T hT.le]
        have hmax : max (T - t) t ≤ T := max_le (by linarith [ht.1]) ht.2
        exact mul_le_mul_of_nonneg_left hmax M.coe_nonneg }
  obtain ⟨γ, h0, h1⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ, h0, h1⟩

/-- General two-sided linear Grönwall lemma for any normed-space curve `f : ℝ → E` on `[0, T]`. -/
lemma two_sided_gronwall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K ε : ℝ} (_hK : 0 ≤ K) (_hε : 0 ≤ ε) {f f' : ℝ → E}
    (hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s)
    (hbd : ∀ s ∈ Icc 0 T, ‖f' s‖ ≤ K * ‖f s‖ + ε)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖f s‖ ≤ gronwallBound ‖f t‖ K ε |s - t| := by
  rcases le_total t s with hts | hst
  · have hsub : Icc t s ⊆ Icc 0 T := Icc_subset_Icc ht.1 hs.2
    have hcont : ContinuousOn f (Icc t s) := fun τ hτ => (hf τ (hsub hτ)).continuousWithinAt.mono hsub
    have hd : ∀ τ ∈ Ico t s, HasDerivWithinAt f (f' τ) (Ici τ) τ := fun τ hτ =>
      (hf τ (hsub (Ico_subset_Icc_self hτ))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht.1.trans hτ.1, hτ.2.trans_le hs.2⟩)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖f t‖) (K := K) (ε := ε)
      hcont hd le_rfl (fun τ hτ => hbd τ (hsub (Ico_subset_Icc_self hτ))) s ⟨hts, le_rfl⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hts)]
  · let δf : ℝ → E := fun u => f (t - u)
    have hmem : ∀ u ∈ Icc 0 (t - s), t - u ∈ Icc 0 T := fun u hu =>
      ⟨by linarith [hs.1, hu.2], by linarith [ht.2, hu.1]⟩
    have hδf : ∀ u ∈ Icc 0 (t - s), HasDerivWithinAt δf (-(f' (t - u))) (Icc 0 (t - s)) u := by
      intro u hu
      have hlin : HasDerivWithinAt (fun v : ℝ => t - v) (-1) (Icc 0 (t - s)) u :=
        ((hasDerivAt_id u).const_sub t).hasDerivWithinAt
      have hcomp := (hf (t - u) (hmem u hu)).scomp u hlin hmem
      have heq : (-1 : ℝ) • f' (t - u) = -(f' (t - u)) := neg_one_smul ℝ _
      rw [heq] at hcomp
      exact hcomp
    have hcont : ContinuousOn δf (Icc 0 (t - s)) := fun u hu => (hδf u hu).continuousWithinAt
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖f t‖) (K := K) (ε := ε)
      hcont
      (fun u hu => (hδf u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
      (by simp [δf])
      (fun u hu => by rw [norm_neg]; exact hbd _ (hmem u (Ico_subset_Icc_self hu)))
      (t - s) ⟨sub_nonneg.mpr hst, le_rfl⟩
    have habs : |s - t| = t - s := by rw [abs_of_nonpos (sub_nonpos.mpr hst)]; ring
    simpa [δf, habs] using hgr

/-- Two-sided Grönwall stability for two ODE solutions on `[0, T]`. -/
lemma ode_dist_le {T B : ℝ} {m : ℕ} (hm : 1 ≤ m) {V : ℝ → ℝ × ℝ → ℝ × ℝ}
    (hV : BoundedVel T m B V) {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hγ₁ : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ₁ (V s (γ₁ s)) (Icc 0 T) s)
    (hγ₂ : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ₂ (V s (γ₂ s)) (Icc 0 T) s)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) :
    ‖γ₁ s - γ₂ s‖ ≤ ‖γ₁ t - γ₂ t‖ * exp (B * |s - t|) := by
  have hgr := two_sided_gronwall (E := ℝ × ℝ) (K := B) (ε := 0) hV.B_nonneg le_rfl
    (f := fun u => γ₁ u - γ₂ u) (f' := fun u => V u (γ₁ u) - V u (γ₂ u))
    (fun u hu => (hγ₁ u hu).sub (hγ₂ u hu))
    (fun u hu => by
      rw [add_zero]
      have h := (hV.lipschitzWith hm hu).dist_le_mul (γ₁ u) (γ₂ u)
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal B hV.B_nonneg] at h)
    ht hs
  simpa [gronwallBound_ε0] using hgr

/-- Canonical flow `bdFlow V T` of a bounded velocity field `V` on `[0, T]`. -/
def bdFlow (V : ℝ → ℝ × ℝ → ℝ × ℝ) (T : ℝ) (s t : ℝ) (ξ : ℝ × ℝ) : ℝ × ℝ :=
  open Classical in
  if h : ∃ γ : ℝ → ℝ × ℝ, γ t = ξ ∧ ∀ σ ∈ Icc 0 T, HasDerivWithinAt γ (V σ (γ σ)) (Icc 0 T) σ
  then h.choose s
  else ξ

lemma bdFlow_spec {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : ℝ × ℝ) :
    bdFlow V T t t ξ = ξ ∧
    ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun σ => bdFlow V T σ t ξ) (V s (bdFlow V T s t ξ)) (Icc 0 T) s := by
  have hex := exists_ode_two_sided hT hm hV ht ξ
  have heq : ∀ σ, bdFlow V T σ t ξ = hex.choose σ := fun σ => by
    simp only [bdFlow, hex, ↓reduceDIte]
  simp_rw [heq]
  exact hex.choose_spec

lemma bdFlow_unique {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {t : ℝ} (ht : t ∈ Icc 0 T) {ξ : ℝ × ℝ} {γ : ℝ → ℝ × ℝ}
    (hγ0 : γ t = ξ) (hγ : ∀ s ∈ Icc 0 T, HasDerivWithinAt γ (V s (γ s)) (Icc 0 T) s)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    γ s = bdFlow V T s t ξ := by
  obtain ⟨h0, h1⟩ := bdFlow_spec hT hm hV ht ξ
  have hle := ode_dist_le hm hV hγ h1 ht hs
  rw [hγ0, h0, sub_self, norm_zero, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

lemma bdFlow_semigroup {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {s₂ s₁ t : ℝ} (hs₂ : s₂ ∈ Icc 0 T) (hs₁ : s₁ ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (ξ : ℝ × ℝ) :
    bdFlow V T s₂ s₁ (bdFlow V T s₁ t ξ) = bdFlow V T s₂ t ξ := by
  obtain ⟨_, h1⟩ := bdFlow_spec hT hm hV ht ξ
  exact (bdFlow_unique hT hm hV hs₁ rfl h1 hs₂).symm

lemma bdFlow_lipschitz {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (ξ₁ ξ₂ : ℝ × ℝ) :
    ‖bdFlow V T s t ξ₁ - bdFlow V T s t ξ₂‖ ≤ ‖ξ₁ - ξ₂‖ * exp (B * |s - t|) := by
  obtain ⟨h01, h11⟩ := bdFlow_spec hT hm hV ht ξ₁
  obtain ⟨h02, h12⟩ := bdFlow_spec hT hm hV ht ξ₂
  have := ode_dist_le hm hV h11 h12 ht hs
  rwa [h01, h02] at this

lemma bdFlow_disp_le {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (ξ : ℝ × ℝ) :
    ‖bdFlow V T s t ξ - ξ‖ ≤ B * |s - t| := by
  obtain ⟨h0, h1⟩ := bdFlow_spec hT hm hV ht ξ
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun σ => bdFlow V T σ t ξ)
    (f' := fun σ => V σ (bdFlow V T σ t ξ)) (s := Icc 0 T) (C := B)
    h1 (fun σ hσ => hV.norm_le hσ _) (convex_Icc 0 T) ht hs
  simpa [h0, Real.norm_eq_abs] using hmvt

lemma bdFlow_continuousOn {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V) :
    ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => bdFlow V T q.1.1 q.1.2 q.2)
      ((Icc 0 T ×ˢ Icc 0 T) ×ˢ univ) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨⟨s₀, t₀⟩, ξ₀⟩ ⟨⟨hs₀, ht₀⟩, -⟩ ε hε
  let K : ℝ := exp (B * T)
  have hK_pos : 0 < K := exp_pos _
  have hB1_pos : 0 < B + 1 := by linarith [hV.B_nonneg]
  let δ : ℝ := ε / (3 * K * (B + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨⟨s, t⟩, ξ⟩ ⟨⟨hs, ht⟩, -⟩ hdist
  have hds : |s - s₀| < δ := by
    have h1 : dist (s, t) (s₀, t₀) < δ := (le_max_left _ _).trans_lt hdist
    have h2 : dist s s₀ < δ := (le_max_left _ _).trans_lt h1
    rwa [Real.dist_eq] at h2
  have hdt : |t - t₀| < δ := by
    have h1 : dist (s, t) (s₀, t₀) < δ := (le_max_left _ _).trans_lt hdist
    have h2 : dist t t₀ < δ := (le_max_right _ _).trans_lt h1
    rwa [Real.dist_eq] at h2
  have hdξ : ‖ξ - ξ₀‖ < δ := by
    have h1 : dist ξ ξ₀ < δ := (le_max_right _ _).trans_lt hdist
    rwa [dist_eq_norm] at h1
  have h1 : ‖bdFlow V T s t ξ - bdFlow V T s₀ t ξ‖ ≤ B * |s - s₀| := by
    have hsem := bdFlow_semigroup hT hm hV hs hs₀ ht ξ
    rw [← hsem]
    exact bdFlow_disp_le hT hm hV hs hs₀ _
  have h2 : ‖bdFlow V T s₀ t ξ - bdFlow V T s₀ t₀ ξ₀‖ ≤ K * (‖ξ - ξ₀‖ + B * |t - t₀|) := by
    have hsem := bdFlow_semigroup hT hm hV hs₀ ht ht₀ ξ₀
    rw [← hsem]
    have hlip := bdFlow_lipschitz hT hm hV hs₀ ht ξ (bdFlow V T t t₀ ξ₀)
    have hst_le : |s₀ - t| ≤ T := by rw [abs_le]; constructor <;> linarith [hs₀.1, hs₀.2, ht.1, ht.2]
    have hexp_le : exp (B * |s₀ - t|) ≤ K := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst_le hV.B_nonneg)
    have hdisp := bdFlow_disp_le hT hm hV ht ht₀ ξ₀
    have htri : ‖ξ - bdFlow V T t t₀ ξ₀‖ ≤ ‖ξ - ξ₀‖ + B * |t - t₀| := by
      calc ‖ξ - bdFlow V T t t₀ ξ₀‖ = ‖(ξ - ξ₀) - (bdFlow V T t t₀ ξ₀ - ξ₀)‖ := by congr 1; abel
        _ ≤ ‖ξ - ξ₀‖ + ‖bdFlow V T t t₀ ξ₀ - ξ₀‖ := norm_sub_le _ _
        _ ≤ ‖ξ - ξ₀‖ + B * |t - t₀| := add_le_add le_rfl hdisp
    have hnn : 0 ≤ ‖ξ - ξ₀‖ + B * |t - t₀| := add_nonneg (norm_nonneg _) (mul_nonneg hV.B_nonneg (abs_nonneg _))
    calc ‖bdFlow V T s₀ t ξ - bdFlow V T s₀ t (bdFlow V T t t₀ ξ₀)‖
        ≤ ‖ξ - bdFlow V T t t₀ ξ₀‖ * exp (B * |s₀ - t|) := hlip
      _ ≤ (‖ξ - ξ₀‖ + B * |t - t₀|) * K := mul_le_mul htri hexp_le (exp_pos _).le hnn
      _ = K * (‖ξ - ξ₀‖ + B * |t - t₀|) := mul_comm _ _
  have hK1 : 1 ≤ K := one_le_exp (mul_nonneg hV.B_nonneg hT.le)
  rw [dist_eq_norm]
  calc ‖bdFlow V T s t ξ - bdFlow V T s₀ t₀ ξ₀‖
      ≤ ‖bdFlow V T s t ξ - bdFlow V T s₀ t ξ‖ + ‖bdFlow V T s₀ t ξ - bdFlow V T s₀ t₀ ξ₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B * |s - s₀| + K * (‖ξ - ξ₀‖ + B * |t - t₀|) := add_le_add h1 h2
    _ ≤ K * (B * δ) + K * (δ + B * δ) := by
        have ha : B * |s - s₀| ≤ K * (B * δ) := by
          have : B * |s - s₀| ≤ B * δ := mul_le_mul_of_nonneg_left hds.le hV.B_nonneg
          nlinarith [mul_nonneg hV.B_nonneg hδ.le]
        have hb : ‖ξ - ξ₀‖ + B * |t - t₀| ≤ δ + B * δ := by
          have : B * |t - t₀| ≤ B * δ := mul_le_mul_of_nonneg_left hdt.le hV.B_nonneg
          linarith
        nlinarith
    _ = K * (2 * B + 1) * δ := by ring
    _ < 3 * K * (B + 1) * δ := by
        have : 0 < K * (B + 2) * δ := mul_pos (mul_pos hK_pos (by linarith [hV.B_nonneg])) hδ
        linarith
    _ = ε := by dsimp [δ]; field_simp [hK_pos.ne', hB1_pos.ne']

/-! ### Part 4: `ContDiff ℝ m` spatial regularity of `ξ ↦ bdFlow V T s t ξ` -/

/-- Constant curve CLM `ℝ² →L[ℝ] C(I, ℝ²)`. -/
def constCurveCLM : (ℝ × ℝ) →L[ℝ] C(I, ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const I x
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
    1 (fun x => by rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg x)]; intro _; exact le_rfl)

@[simp] lemma constCurveCLM_apply (x : ℝ × ℝ) (σ : I) : constCurveCLM x σ = x := rfl

/-- Rescaled characteristic curve `Y_{s, t}(ξ) : C(I, ℝ²)`. -/
def rescaledCurve (V : ℝ → ℝ × ℝ → ℝ × ℝ) (T s t : ℝ) (ξ : ℝ × ℝ) : C(I, ℝ × ℝ) :=
  open Classical in
  if h : Continuous (fun σ : I => bdFlow V T (t + (σ : ℝ) * (s - t)) t ξ)
  then ⟨fun σ : I => bdFlow V T (t + (σ : ℝ) * (s - t)) t ξ, h⟩
  else 0

lemma rescaledCurve_apply {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (ξ : ℝ × ℝ) (σ : I) :
    rescaledCurve V T s t ξ σ = bdFlow V T (t + (σ : ℝ) * (s - t)) t ξ := by
  have hmem : ∀ τ : I, t + (τ : ℝ) * (s - t) ∈ Icc 0 T := fun τ => by
    have h0 := τ.2.1; have h1 := τ.2.2
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  have hc : Continuous (fun τ : I => bdFlow V T (t + (τ : ℝ) * (s - t)) t ξ) :=
    (bdFlow_continuousOn hT hm hV).comp_continuous
      (f := fun τ : I => ((t + (τ : ℝ) * (s - t), t), ξ)) (by fun_prop)
      (fun τ => ⟨⟨hmem τ, ht⟩, mem_univ _⟩)
  simp only [rescaledCurve, hc, ↓reduceDIte]; rfl

lemma hasDerivWithinAt_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b : ℝ} {s t : Set ℝ} {x : ℝ}
    (hf : HasDerivWithinAt f f' t (a + x * b))
    (hmap : MapsTo (fun u => a + u * b) s t) :
    HasDerivWithinAt (fun u => f (a + u * b)) (b • f') s x := by
  have h1 : HasDerivAt (fun u : ℝ => a + u * b) b x := by
    have h := ((hasDerivAt_id' x).mul_const b).const_add a
    rwa [one_mul] at h
  have h2 := hf.hasFDerivWithinAt.comp x h1.hasFDerivAt.hasFDerivWithinAt hmap
  have h3 := h2.hasDerivWithinAt
  have hval : ((ContinuousLinearMap.toSpanSingleton ℝ f').comp
      (ContinuousLinearMap.toSpanSingleton ℝ b)) 1 = b • f' := by
    simp
  rwa [hval] at h3

theorem contDiff_rescaledCurve {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ m (rescaledCurve V T s t) := by
  have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, t + σ * (s - t) ∈ Icc 0 T := fun σ hσ => by
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hσ.1, hσ.2]
  let g : ℝ → ℝ × ℝ → ℝ × ℝ := fun σ x => (s - t) • V (t + σ * (s - t)) x
  have hg_sp : SpatialContDiff m g := by
    refine ⟨fun σ hσ => (contDiff_const (c := s - t)).smul (hV.smooth _ (hmem σ hσ)), fun r hr => ?_⟩
    let smL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (s - t) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
    have hcongr : EqOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (g q.1) q.2)
        (fun q => smL.compContinuousMultilinearMap (iteratedFDeriv ℝ r (V (t + q.1 * (s - t))) q.2))
        (Icc (0 : ℝ) 1 ×ˢ univ) := by
      rintro ⟨σ, p⟩ ⟨hσ, -⟩
      exact smL.iteratedFDeriv_comp_left
        ((hV.smooth _ (hmem σ hσ)).contDiffAt (x := p)) (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast hr)
    refine ContinuousOn.congr ?_ hcongr
    have hcontV : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V (t + q.1 * (s - t))) q.2)
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (hV.cont r hr).comp (f := fun q : ℝ × (ℝ × ℝ) => (t + q.1 * (s - t), q.2))
        (by fun_prop) (fun q hq => ⟨hmem q.1 hq.1, mem_univ _⟩)
    exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin r => ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) smL).continuous.comp_continuousOn hcontV
  let G : (ℝ × ℝ) × C(I, ℝ × ℝ) → C(I, ℝ × ℝ) :=
    fun q => q.2 - constCurveCLM q.1 - intC (nem g q.2)
  have hG_sm : ContDiff ℝ m G :=
    (contDiff_snd.sub (constCurveCLM.contDiff.comp contDiff_fst)).sub
      (intC.contDiff.comp ((contDiff_nem_spatial m (ℝ × ℝ) g hg_sp).comp contDiff_snd))
  have hY_cont : Continuous (rescaledCurve V T s t) := by
    rw [Metric.continuous_iff]
    intro ξ₀ ε hε
    let K := exp (B * T)
    have hKpos : 0 < K := exp_pos _
    refine ⟨ε / (K + 1), by positivity, fun ξ hd => ?_⟩
    rw [dist_eq_norm] at hd ⊢
    have hle : ‖rescaledCurve V T s t ξ - rescaledCurve V T s t ξ₀‖ ≤ K * ‖ξ - ξ₀‖ := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro σ
      change ‖rescaledCurve V T s t ξ σ - rescaledCurve V T s t ξ₀ σ‖ ≤ K * ‖ξ - ξ₀‖
      rw [rescaledCurve_apply hT hm hV hs ht ξ σ, rescaledCurve_apply hT hm hV hs ht ξ₀ σ]
      have hst : |t + (σ : ℝ) * (s - t) - t| ≤ T := by
        have h1 : t + (σ : ℝ) * (s - t) - t = (σ : ℝ) * (s - t) := by ring
        rw [h1, abs_mul, abs_of_nonneg σ.2.1]
        have h2 : |s - t| ≤ T := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
        calc (σ : ℝ) * |s - t| ≤ 1 * T := mul_le_mul σ.2.2 h2 (abs_nonneg _) zero_le_one
          _ = T := one_mul T
      have hlip := bdFlow_lipschitz hT hm hV (hmem σ σ.2) ht ξ ξ₀
      have hexp : exp (B * |t + (σ : ℝ) * (s - t) - t|) ≤ K :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hV.B_nonneg)
      calc ‖bdFlow V T (t + (σ : ℝ) * (s - t)) t ξ - bdFlow V T (t + (σ : ℝ) * (s - t)) t ξ₀‖
          ≤ ‖ξ - ξ₀‖ * exp (B * |t + (σ : ℝ) * (s - t) - t|) := hlip
        _ ≤ ‖ξ - ξ₀‖ * K := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
        _ = K * ‖ξ - ξ₀‖ := mul_comm _ _
    calc ‖rescaledCurve V T s t ξ - rescaledCurve V T s t ξ₀‖
        ≤ K * ‖ξ - ξ₀‖ := hle
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hd.le hKpos.le
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hGY : ∀ ξ, G (ξ, rescaledCurve V T s t ξ) = 0 := by
    intro ξ
    apply ContinuousMap.ext; intro σ
    change rescaledCurve V T s t ξ σ - ξ - intC (nem g (rescaledCurve V T s t ξ)) σ = 0
    have hβ_deriv : ∀ τ : I, HasDerivWithinAt (fun u : ℝ => bdFlow V T (t + u * (s - t)) t ξ)
        (nem g (rescaledCurve V T s t ξ) τ) (Icc (0 : ℝ) 1) τ := by
      intro τ
      have hflow := (bdFlow_spec hT hm hV ht ξ).2 (t + (τ : ℝ) * (s - t)) (hmem τ τ.2)
      have hcomp := hasDerivWithinAt_comp_affine (f := fun σ => bdFlow V T σ t ξ) hflow hmem
      have hnem : nem g (rescaledCurve V T s t ξ) τ =
          (s - t) • V (t + (τ : ℝ) * (s - t)) (bdFlow V T (t + (τ : ℝ) * (s - t)) t ξ) := by
        have h1 := nem_apply (S := univ) (g := g) hg_sp.continuousOn
          (β := rescaledCurve V T s t ξ) (fun _ => mem_univ _) τ
        rw [h1, rescaledCurve_apply hT hm hV hs ht ξ τ]
      exact hnem.symm ▸ hcomp
    have hftc := eq_add_intC_of_hasDerivWithinAt hβ_deriv σ
    have h0 : bdFlow V T (t + 0 * (s - t)) t ξ = ξ := by
      simp [(bdFlow_spec hT hm hV ht ξ).1]
    rw [rescaledCurve_apply hT hm hV hs ht ξ σ, hftc, h0]
    abel
  have hinv : ∀ ξ, ∃ e : C(I, ℝ × ℝ) ≃L[ℝ] C(I, ℝ × ℝ),
      (e : C(I, ℝ × ℝ) →L[ℝ] C(I, ℝ × ℝ)) =
        (fderiv ℝ G (ξ, rescaledCurve V T s t ξ)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(I, ℝ × ℝ)) := by
    intro ξ
    have hg1 : SpatialContDiff 1 g :=
      ⟨fun σ hσ => (hg_sp.1 σ hσ).of_le (by exact_mod_cast hm),
       fun r hr => hg_sp.2 r (hr.trans hm)⟩
    set β := rescaledCurve V T s t ξ
    set W : C(I, ℝ × ℝ) →L[ℝ] C(I, ℝ × ℝ) :=
      -(intC.comp (appC (nem (fun σ p => fderiv ℝ (g σ) p) β)))
    have hGder : HasFDerivAt (fun b => G (ξ, b)) (ContinuousLinearMap.id ℝ C(I, ℝ × ℝ) + W) β := by
      have h1 : HasFDerivAt (fun b : C(I, ℝ × ℝ) => b - constCurveCLM ξ)
          (ContinuousLinearMap.id ℝ C(I, ℝ × ℝ)) β :=
        (hasFDerivAt_id β).sub_const (constCurveCLM ξ)
      have h2 : HasFDerivAt (fun b => intC (nem g b)) (-W) β := by
        have hcomp := (intC (F := ℝ × ℝ)).hasFDerivAt.comp β (hasFDerivAt_nem_spatial hg1 β)
        have hnegW : intC.comp (appC (nem (fun σ p => fderiv ℝ (g σ) p) β)) = -W := by
          simp [W]
        rw [hnegW] at hcomp
        exact hcomp
      have hsub := h1.sub h2
      have hder_eq : ContinuousLinearMap.id ℝ C(I, ℝ × ℝ) - (-W) = ContinuousLinearMap.id ℝ C(I, ℝ × ℝ) + W :=
        sub_neg_eq_add _ _
      rwa [hder_eq] at hsub
    have hcomp_eq : (fderiv ℝ G (ξ, β)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(I, ℝ × ℝ)) =
        ContinuousLinearMap.id ℝ C(I, ℝ × ℝ) + W := by
      have hGd : DifferentiableAt ℝ G (ξ, β) :=
        hG_sm.differentiable (by exact_mod_cast (show m ≠ 0 by omega)) (ξ, β)
      have hcomp := hGd.hasFDerivAt.comp β (hasFDerivAt_prodMk_right ξ β)
      exact hcomp.unique hGder
    have hW_volt : ∀ (h : C(I, ℝ × ℝ)) (σ : I),
        ‖W h σ‖ ≤ (|s - t| * B) * ∫ τ in (0 : ℝ)..σ, ‖h (projIcc 0 1 zero_le_one τ)‖ := by
      intro h σ
      have hdc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => fderiv ℝ (g q.1) q.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
        hg1.deriv_space.continuousOn
      have hnorm_apply : ∀ τ : I, ‖(appC (nem (fun σ p => fderiv ℝ (g σ) p) β) h) τ‖ ≤
          (|s - t| * B) * ‖h τ‖ := by
        intro τ
        rw [appC_apply, nem_apply (S := univ) (g := fun σ p => fderiv ℝ (g σ) p) hdc (fun _ => mem_univ _) τ]
        have hfd_g : fderiv ℝ (g τ) (β τ) = (s - t) • fderiv ℝ (V (t + (τ : ℝ) * (s - t))) (β τ) :=
          fderiv_const_smul ((hV.smooth _ (hmem τ τ.2)).differentiable (by exact_mod_cast (show m ≠ 0 by omega)) _) (s - t)
        rw [hfd_g]
        change ‖(s - t) • fderiv ℝ (V (t + (τ : ℝ) * (s - t))) (β τ) (h τ)‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs]
        have h1 := (fderiv ℝ (V (t + (τ : ℝ) * (s - t))) (β τ)).le_opNorm (h τ)
        have h2 := hV.fderiv_norm_le hm (hmem τ τ.2) (β τ)
        calc |s - t| * ‖fderiv ℝ (V (t + (τ : ℝ) * (s - t))) (β τ) (h τ)‖
            ≤ |s - t| * (‖fderiv ℝ (V (t + (τ : ℝ) * (s - t))) (β τ)‖ * ‖h τ‖) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ ≤ |s - t| * (B * ‖h τ‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (abs_nonneg _)
          _ = (|s - t| * B) * ‖h τ‖ := by ring
      have hrew : ‖W h σ‖ = ‖intC (appC (nem (fun σ p => fderiv ℝ (g σ) p) β) h) σ‖ := by
        change ‖-(intC (appC (nem (fun σ p => fderiv ℝ (g σ) p) β) h) σ)‖ = _
        rw [norm_neg]
      rw [hrew, intC_apply]
      calc ‖∫ τ in (0 : ℝ)..σ, (appC (nem (fun σ p => fderiv ℝ (g σ) p) β) h) (projIcc 0 1 zero_le_one τ)‖
          ≤ ∫ τ in (0 : ℝ)..σ, ‖(appC (nem (fun σ p => fderiv ℝ (g σ) p) β) h) (projIcc 0 1 zero_le_one τ)‖ :=
            intervalIntegral.norm_integral_le_integral_norm σ.2.1
        _ ≤ ∫ τ in (0 : ℝ)..σ, (|s - t| * B) * ‖h (projIcc 0 1 zero_le_one τ)‖ := by
            refine intervalIntegral.integral_mono_on σ.2.1
              ((continuous_comp_projIcc _).norm.intervalIntegrable _ _)
              (((continuous_comp_projIcc h).norm.const_mul _).intervalIntegrable _ _)
              fun τ _ => hnorm_apply (projIcc 0 1 zero_le_one τ)
        _ = (|s - t| * B) * ∫ τ in (0 : ℝ)..σ, ‖h (projIcc 0 1 zero_le_one τ)‖ :=
            intervalIntegral.integral_const_mul _ _
    obtain ⟨e, he⟩ := exists_equiv_one_add_volterra W (|s - t| * B) hW_volt
    exact ⟨e, he.trans hcomp_eq.symm⟩
  exact contDiff_of_implicit_nat hm hG_sm hY_cont hGY hinv

/-- Spatial `C^m` smoothness of the flow `ξ ↦ bdFlow V T s t ξ` for any `s, t ∈ [0, T]`. -/
theorem contDiff_bdFlow_space {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ m (fun ξ => bdFlow V T s t ξ) := by
  let ev1 : C(I, ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    LinearMap.mkContinuous
      { toFun := fun f => f 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      1 (fun f => by rw [one_mul]; exact f.norm_coe_le_norm 1)
  have heq : (fun ξ => bdFlow V T s t ξ) = ev1 ∘ rescaledCurve V T s t := by
    funext ξ
    change bdFlow V T s t ξ = rescaledCurve V T s t ξ 1
    rw [rescaledCurve_apply hT hm hV hs ht ξ 1]
    simp
  rw [heq]
  exact ev1.contDiff.comp (contDiff_rescaledCurve hT hm hV hs ht)

/-! ### Part 5: Variational ODE and joint `C¹` regularity in `(t, ξ)` -/

/-- Directional variational ODE for `u ↦ fderiv ℝ (fun y => bdFlow V T u t y) ξ v`. -/
lemma bdFlow_fderiv_ode_apply {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ξ v : ℝ × ℝ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    HasDerivWithinAt (fun u => fderiv ℝ (fun y => bdFlow V T u t y) ξ v)
      (fderiv ℝ (V s) (bdFlow V T s t ξ) (fderiv ℝ (fun y => bdFlow V T s t y) ξ v))
      (Icc 0 T) s := by
  let gfull : ℝ → ℝ × ℝ → ℝ × ℝ := fun σ x => T • V (σ * T) x
  have hmemI : ∀ σ ∈ Icc (0 : ℝ) 1, σ * T ∈ Icc 0 T := fun σ hσ =>
    ⟨mul_nonneg hσ.1 hT.le, by nlinarith [hσ.2, hT]⟩
  have hm1 : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
  have hg_sp : SpatialContDiff 1 gfull := by
    refine ⟨fun σ hσ => (contDiff_const (c := T)).smul ((hV.smooth _ (hmemI σ hσ)).of_le hm1),
      fun r hr => ?_⟩
    let smL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := T • ContinuousLinearMap.id ℝ (ℝ × ℝ)
    have hcongr : EqOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (gfull q.1) q.2)
        (fun q => smL.compContinuousMultilinearMap (iteratedFDeriv ℝ r (V (q.1 * T)) q.2))
        (Icc (0 : ℝ) 1 ×ˢ univ) := by
      rintro ⟨σ, p⟩ ⟨hσ, -⟩
      exact smL.iteratedFDeriv_comp_left
        ((hV.smooth _ (hmemI σ hσ)).contDiffAt (x := p))
        (show (r : WithTop ℕ∞) ≤ m by exact_mod_cast (hr.trans hm))
    refine ContinuousOn.congr ?_ hcongr
    have hcontV : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ r (V (q.1 * T)) q.2)
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (hV.cont r (hr.trans hm)).comp (f := fun q : ℝ × (ℝ × ℝ) => (q.1 * T, q.2))
        (by fun_prop) (fun q hq => ⟨hmemI q.1 hq.1, mem_univ _⟩)
    exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin r => ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) smL).continuous.comp_continuousOn hcontV
  let Yfull : (ℝ × ℝ) → C(I, ℝ × ℝ) := fun y => rescaledCurve V T T 0 (bdFlow V T 0 t y)
  have hYfull_apply : ∀ y (σ : I), Yfull y σ = bdFlow V T ((σ : ℝ) * T) t y := fun y σ => by
    dsimp only [Yfull]
    rw [rescaledCurve_apply hT hm hV ⟨hT.le, le_rfl⟩ ⟨le_rfl, hT.le⟩ _ σ]
    simpa [zero_add, sub_zero] using bdFlow_semigroup hT hm hV (hmemI σ σ.2) ⟨le_rfl, hT.le⟩ ht y
  have hYfull_cd : ContDiff ℝ 1 Yfull :=
    ((contDiff_rescaledCurve hT hm hV ⟨hT.le, le_rfl⟩ ⟨le_rfl, hT.le⟩).of_le hm1).comp
      ((contDiff_bdFlow_space hT hm hV ⟨le_rfl, hT.le⟩ ht).of_le hm1)
  have hYfull_eq : Yfull = fun y => constCurveCLM (bdFlow V T 0 t y) + intC (nem gfull (Yfull y)) := by
    funext y
    apply ContinuousMap.ext; intro σ
    change Yfull y σ = bdFlow V T 0 t y + intC (nem gfull (Yfull y)) σ
    have hderiv : ∀ τ : I, HasDerivWithinAt (fun u : ℝ => bdFlow V T (u * T) t y)
        (nem gfull (Yfull y) τ) (Icc (0 : ℝ) 1) τ := by
      intro τ
      have hfl := (bdFlow_spec hT hm hV ht y).2 (0 + (τ : ℝ) * T) (by simpa using hmemI τ τ.2)
      have hcomp0 := hasDerivWithinAt_comp_affine (f := fun σ => bdFlow V T σ t y) (a := 0) (b := T)
        hfl (fun u hu => by simpa using hmemI u hu)
      have hcomp : HasDerivWithinAt (fun u : ℝ => bdFlow V T (u * T) t y)
          (T • V ((τ : ℝ) * T) (bdFlow V T ((τ : ℝ) * T) t y)) (Icc (0 : ℝ) 1) τ := by
        simpa only [zero_add] using hcomp0
      have hnem : nem gfull (Yfull y) τ = T • V ((τ : ℝ) * T) (bdFlow V T ((τ : ℝ) * T) t y) := by
        have h1 := nem_apply (S := univ) (g := gfull) hg_sp.continuousOn
          (β := Yfull y) (fun _ => mem_univ _) τ
        rw [h1, hYfull_apply y τ]
      exact hnem.symm ▸ hcomp
    have hftc := eq_add_intC_of_hasDerivWithinAt hderiv σ
    simpa [hYfull_apply y σ, zero_mul] using hftc
  let DY : (ℝ × ℝ) →L[ℝ] C(I, ℝ × ℝ) := fderiv ℝ Yfull ξ
  have hDY_at : HasFDerivAt Yfull DY ξ := (hYfull_cd.differentiable (by simp) ξ).hasFDerivAt
  have h0_at : HasFDerivAt (fun y => bdFlow V T 0 t y) (fderiv ℝ (fun y => bdFlow V T 0 t y) ξ) ξ :=
    ((contDiff_bdFlow_space hT hm hV ⟨le_rfl, hT.le⟩ ht).differentiable
      (by exact_mod_cast (show m ≠ 0 by omega)) ξ).hasFDerivAt
  have h1_at : HasFDerivAt (fun y => constCurveCLM (bdFlow V T 0 t y))
      (constCurveCLM.comp (fderiv ℝ (fun y => bdFlow V T 0 t y) ξ)) ξ :=
    constCurveCLM.hasFDerivAt.comp ξ h0_at
  have h2_at : HasFDerivAt (fun y => intC (nem gfull (Yfull y)))
      ((intC (F := ℝ × ℝ)).comp ((appC (nem (fun σ p => fderiv ℝ (gfull σ) p) (Yfull ξ))).comp DY)) ξ :=
    (intC (F := ℝ × ℝ)).hasFDerivAt.comp ξ ((hasFDerivAt_nem_spatial hg_sp (Yfull ξ)).comp ξ hDY_at)
  have hDY_eq : DY = constCurveCLM.comp (fderiv ℝ (fun y => bdFlow V T 0 t y) ξ) +
      (intC (F := ℝ × ℝ)).comp ((appC (nem (fun σ p => fderiv ℝ (gfull σ) p) (Yfull ξ))).comp DY) := by
    have hsum := h1_at.add h2_at
    rw [hYfull_eq] at hDY_at
    exact hDY_at.unique hsum
  have hDY_eval : ∀ (σ : I), DY v σ = fderiv ℝ (fun y => bdFlow V T ((σ : ℝ) * T) t y) ξ v := by
    intro σ
    let ev : C(I, ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      LinearMap.mkContinuous
        { toFun := fun f => f σ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
        1 (fun f => by rw [one_mul]; exact f.norm_coe_le_norm σ)
    have hcomp := ev.hasFDerivAt.comp ξ hDY_at
    have hfun : ev ∘ Yfull = fun y => bdFlow V T ((σ : ℝ) * T) t y := funext fun y => hYfull_apply y σ
    rw [hfun] at hcomp
    exact (congrFun (congrArg DFunLike.coe hcomp.fderiv) v).symm
  set hcurve : C(I, ℝ × ℝ) := appC (nem (fun σ p => fderiv ℝ (gfull σ) p) (Yfull ξ)) (DY v)
  have hcurve_eq : ∀ τ : I, hcurve τ =
      T • fderiv ℝ (V ((τ : ℝ) * T)) (bdFlow V T ((τ : ℝ) * T) t ξ)
        (fderiv ℝ (fun y => bdFlow V T ((τ : ℝ) * T) t y) ξ v) := by
    intro τ
    dsimp only [hcurve]
    rw [appC_apply, nem_apply (S := univ) (g := fun σ p => fderiv ℝ (gfull σ) p)
      hg_sp.deriv_space.continuousOn (fun _ => mem_univ _) τ, hYfull_apply ξ τ, hDY_eval τ]
    have hfd : fderiv ℝ (gfull τ) (bdFlow V T ((τ : ℝ) * T) t ξ) =
        T • fderiv ℝ (V ((τ : ℝ) * T)) (bdFlow V T ((τ : ℝ) * T) t ξ) :=
      fderiv_const_smul ((hV.smooth _ (hmemI τ τ.2)).differentiable
        (by exact_mod_cast (show m ≠ 0 by omega)) _) T
    rw [hfd]; rfl
  let σs : I := ⟨s / T, div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
  have hd_int := hasDerivWithinAt_intC hcurve σs
  have hmaps : MapsTo (fun u : ℝ => u / T) (Icc 0 T) (Icc (0 : ℝ) 1) := fun u hu =>
    ⟨div_nonneg hu.1 hT.le, (div_le_one hT).mpr hu.2⟩
  have hmaps' : MapsTo (fun u : ℝ => 0 + u * (1 / T)) (Icc 0 T) (Icc (0 : ℝ) 1) := fun u hu => by
    show 0 + u * (1 / T) ∈ Icc 0 1
    rw [zero_add, mul_one_div]
    exact hmaps hu
  have hd_int' : HasDerivWithinAt
      (fun σ : ℝ => fderiv ℝ (fun y => bdFlow V T 0 t y) ξ v + intC hcurve (projIcc 0 1 zero_le_one σ))
      (hcurve σs) (Icc (0 : ℝ) 1) (0 + s * (1 / T)) := by
    have heq : 0 + s * (1 / T) = (σs : ℝ) := by simp [σs, div_eq_mul_inv]
    rw [heq]
    exact hd_int.const_add (fderiv ℝ (fun y => bdFlow V T 0 t y) ξ v)
  have hcomp0 := hasDerivWithinAt_comp_affine hd_int' hmaps'
  have hcomp : HasDerivWithinAt
      (fun u : ℝ => fderiv ℝ (fun y => bdFlow V T 0 t y) ξ v + intC hcurve (projIcc 0 1 zero_le_one (u / T)))
      ((1 / T) • hcurve σs) (Icc 0 T) s := by
    refine hcomp0.congr (fun u _ => by simp [div_eq_mul_inv]) (by simp [div_eq_mul_inv])
  have hcongr : ∀ u ∈ Icc 0 T,
      fderiv ℝ (fun y => bdFlow V T 0 t y) ξ v + intC hcurve (projIcc 0 1 zero_le_one (u / T)) =
        fderiv ℝ (fun y => bdFlow V T u t y) ξ v := by
    intro u hu
    have huI : u / T ∈ Icc (0 : ℝ) 1 := hmaps hu
    rw [projIcc_of_mem zero_le_one huI]
    set τu : I := ⟨u / T, huI⟩
    have h1 := congrFun (congrArg (fun f : C(I, ℝ × ℝ) => (f : I → ℝ × ℝ))
      (congrFun (congrArg DFunLike.coe hDY_eq) v)) τu
    have h2 := hDY_eval τu
    have huT : (τu : ℝ) * T = u := div_mul_cancel₀ u hT.ne'
    rw [huT] at h2
    rw [← h2, h1]
    rfl
  have hderiv_val : (1 / T) • hcurve σs =
      fderiv ℝ (V s) (bdFlow V T s t ξ) (fderiv ℝ (fun y => bdFlow V T s t y) ξ v) := by
    rw [hcurve_eq σs]
    have hsT : (σs : ℝ) * T = s := div_mul_cancel₀ s hT.ne'
    rw [hsT, smul_smul, one_div_mul_cancel hT.ne', one_smul]
  rw [hderiv_val] at hcomp
  exact hcomp.congr (fun u hu => (hcongr u hu).symm) (hcongr s hs).symm

/-- CLM variational ODE for `J(s, t, ξ) = fderiv ℝ (fun y => bdFlow V T s t y) ξ`. -/
lemma bdFlow_fderiv_ode {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {t : ℝ} (ht : t ∈ Icc 0 T) (ξ : ℝ × ℝ) :
    fderiv ℝ (fun y => bdFlow V T t t y) ξ = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
    ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun σ => fderiv ℝ (fun y => bdFlow V T σ t y) ξ)
      ((fderiv ℝ (V s) (bdFlow V T s t ξ)).comp (fderiv ℝ (fun y => bdFlow V T s t y) ξ))
      (Icc 0 T) s := by
  have h0 : fderiv ℝ (fun y => bdFlow V T t t y) ξ = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have heq : (fun y => bdFlow V T t t y) = id := funext fun y => (bdFlow_spec hT hm hV ht y).1
    rw [heq, fderiv_id]
  refine ⟨h0, fun s hs => ?_⟩
  let mkCLM : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    LinearMap.mkContinuous
      { toFun := fun ab =>
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ab.1 +
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ab.2
        map_add' := fun a b => by apply ContinuousLinearMap.ext; intro v; simp [smul_add]; abel
        map_smul' := fun c a => by
          apply ContinuousLinearMap.ext; intro v
          change v.1 • (c • a.1) + v.2 • (c • a.2) = c • (v.1 • a.1 + v.2 • a.2)
          rw [smul_add, smul_comm v.1 c, smul_comm v.2 c] }
      2 (fun ab => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        change ‖v.1 • ab.1 + v.2 • ab.2‖ ≤ 2 * ‖ab‖ * ‖v‖
        have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
        have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
        have ha1 : ‖ab.1‖ ≤ ‖ab‖ := norm_fst_le ab
        have ha2 : ‖ab.2‖ ≤ ‖ab‖ := norm_snd_le ab
        calc ‖v.1 • ab.1 + v.2 • ab.2‖ ≤ ‖v.1 • ab.1‖ + ‖v.2 • ab.2‖ := norm_add_le _ _
          _ = |v.1| * ‖ab.1‖ + |v.2| * ‖ab.2‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖v‖ * ‖ab‖ + ‖v‖ * ‖ab‖ := add_le_add
                (mul_le_mul hv1 ha1 (norm_nonneg _) (norm_nonneg _))
                (mul_le_mul hv2 ha2 (norm_nonneg _) (norm_nonneg _))
          _ = 2 * ‖ab‖ * ‖v‖ := by ring)
  have hmk : ∀ T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ), mkCLM (T (1, 0), T (0, 1)) = T := by
    intro T; apply ContinuousLinearMap.ext; intro v
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_rhs => rw [hv, map_add, map_smul, map_smul]
    rfl
  have hd_pair := (bdFlow_fderiv_ode_apply hT hm hV ht ξ (1, 0) hs).prodMk
    (bdFlow_fderiv_ode_apply hT hm hV ht ξ (0, 1) hs)
  have hd_clm := mkCLM.hasFDerivAt.comp_hasDerivWithinAt s hd_pair
  change HasDerivWithinAt (fun u => mkCLM (fderiv ℝ (fun y => bdFlow V T u t y) ξ (1, 0),
      fderiv ℝ (fun y => bdFlow V T u t y) ξ (0, 1)))
    (mkCLM (((fderiv ℝ (V s) (bdFlow V T s t ξ)).comp (fderiv ℝ (fun y => bdFlow V T s t y) ξ)) (1, 0),
      ((fderiv ℝ (V s) (bdFlow V T s t ξ)).comp (fderiv ℝ (fun y => bdFlow V T s t y) ξ)) (0, 1)))
    (Icc 0 T) s at hd_clm
  have hfun_eq : (fun u => mkCLM (fderiv ℝ (fun y => bdFlow V T u t y) ξ (1, 0),
      fderiv ℝ (fun y => bdFlow V T u t y) ξ (0, 1))) =
      fun u => fderiv ℝ (fun y => bdFlow V T u t y) ξ := funext fun u => hmk _
  rw [hfun_eq, hmk ((fderiv ℝ (V s) (bdFlow V T s t ξ)).comp (fderiv ℝ (fun y => bdFlow V T s t y) ξ))] at hd_clm
  exact hd_clm

/-- Operator-norm bound on `J(s, t, ξ)`: `‖fderiv (bdFlow V T s t) ξ‖ ≤ exp (B * |s - t|)`. -/
lemma norm_fderiv_bdFlow_le {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (ξ : ℝ × ℝ) :
    ‖fderiv ℝ (fun y => bdFlow V T s t y) ξ‖ ≤ exp (B * |s - t|) := by
  obtain ⟨h0, hode⟩ := bdFlow_fderiv_ode hT hm hV ht ξ
  have hgr := two_sided_gronwall (E := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (K := B) (ε := 0)
    hV.B_nonneg le_rfl hode (fun σ hσ => by
      rw [add_zero]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hV.fderiv_norm_le hm hσ _) (norm_nonneg _)))
    ht hs
  rw [h0, gronwallBound_ε0] at hgr
  have hid : ‖ContinuousLinearMap.id ℝ (ℝ × ℝ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  exact hgr.trans (by simp)

/-- Joint continuity of `J(s, t, ξ) = fderiv ℝ (fun y => bdFlow V T s t y) ξ` on `[0, T] × [0, T] × ℝ²`. -/
lemma continuousOn_fderiv_bdFlow {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V) :
    ContinuousOn (fun q : (ℝ × ℝ) × (ℝ × ℝ) => fderiv ℝ (fun y => bdFlow V T q.1.1 q.1.2 y) q.2)
      ((Icc 0 T ×ˢ Icc 0 T) ×ˢ univ) := by
  have hDV_cont : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (V a.1) a.2) (Icc 0 T ×ˢ univ) := by
    have h1 := hV.cont 1 hm
    have heq : (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (V a.1) a.2) =
        (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)) ∘
          (fun a : ℝ × (ℝ × ℝ) => iteratedFDeriv ℝ 1 (V a.1) a.2) := by
      funext a; apply ContinuousLinearMap.ext; intro v; simp
    rw [heq]
    exact (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).continuous.comp_continuousOn h1
  have hA_cont : ContinuousOn
      (fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => fderiv ℝ (V q.1) (bdFlow V T q.1 q.2.1.2 q.2.2))
      (Icc 0 T ×ˢ ((Icc 0 T ×ˢ Icc 0 T) ×ˢ univ)) := by
    refine hDV_cont.comp (f := fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
        (q.1, bdFlow V T q.1 q.2.1.2 q.2.2)) ?_ (fun q hq => ⟨hq.1, mem_univ _⟩)
    refine continuousOn_fst.prodMk ?_
    exact (bdFlow_continuousOn hT hm hV).comp
      (f := fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => ((q.1, q.2.1.2), q.2.2))
      (by fun_prop) (fun q hq => ⟨⟨hq.1, hq.2.1.2⟩, mem_univ _⟩)
  rw [Metric.continuousOn_iff]
  rintro ⟨⟨s₀, t₀⟩, ξ₀⟩ ⟨⟨hs₀, ht₀⟩, -⟩ ε hε
  let K := exp (B * T)
  have hKpos : 0 < K := exp_pos _
  have hB1pos : 0 < B + 1 := by linarith [hV.B_nonneg]
  have hT1pos : 0 < T + 1 := by linarith
  let η : ℝ := ε / (4 * K * K * (T + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  have hA_unif : ∃ δ₁ > 0, ∀ τ ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ ξ : ℝ × ℝ,
      dist ((s₀, t), ξ) ((s₀, t₀), ξ₀) < δ₁ →
      ‖fderiv ℝ (V τ) (bdFlow V T τ t ξ) - fderiv ℝ (V τ) (bdFlow V T τ t₀ ξ₀)‖ < η := by
    let D : Set (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) := Icc 0 T ×ˢ ((Icc 0 T ×ˢ Icc 0 T) ×ˢ univ)
    let c : Icc 0 T → D := fun τ => ⟨(τ.1, ((s₀, t₀), ξ₀)), ⟨τ.2, ⟨hs₀, ht₀⟩, mem_univ _⟩⟩
    have hc : Continuous c := by fun_prop
    have hKc : IsCompact (range c) := isCompact_range hc
    have hA' : Continuous (D.domRestrict fun q => fderiv ℝ (V q.1) (bdFlow V T q.1 q.2.1.2 q.2.2)) :=
      continuousOn_iff_continuous_domRestrict.mp hA_cont
    have key := hKc.uniformContinuousAt_of_continuousAt _ (fun a _ => hA'.continuousAt)
      (Metric.dist_mem_uniformity hη)
    rw [Metric.mem_uniformity_dist] at key
    obtain ⟨δ₁, hδ₁, hclose⟩ := key
    refine ⟨δ₁, hδ₁, fun τ hτ t ht ξ hd => ?_⟩
    let p₁ : D := ⟨(τ, ((s₀, t), ξ)), ⟨hτ, ⟨hs₀, ht⟩, mem_univ _⟩⟩
    let p₀ : D := c ⟨τ, hτ⟩
    have hdp : dist p₀ p₁ < δ₁ := by
      rw [Subtype.dist_eq, Prod.dist_eq]
      simpa [p₁, p₀, c, dist_comm] using hd
    have hres := hclose hdp (mem_range_self (⟨τ, hτ⟩ : Icc 0 T))
    change dist (fderiv ℝ (V τ) (bdFlow V T τ t₀ ξ₀)) (fderiv ℝ (V τ) (bdFlow V T τ t ξ)) < η at hres
    rwa [dist_comm, dist_eq_norm] at hres
  obtain ⟨δ₁, hδ₁, hA_close⟩ := hA_unif
  let δ₂ : ℝ := ε / (4 * K * K * (B + 1))
  have hδ₂ : 0 < δ₂ := div_pos hε (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨⟨s, t⟩, ξ⟩ ⟨⟨hs, ht⟩, -⟩ hdist
  have hd1 : dist ((s₀, t), ξ) ((s₀, t₀), ξ₀) < δ₁ := by
    have h1 : dist ((s₀, t), ξ) ((s₀, t₀), ξ₀) ≤ dist ((s, t), ξ) ((s₀, t₀), ξ₀) := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, dist_self]
      exact max_le_max (max_le_max dist_nonneg le_rfl) le_rfl
    exact h1.trans_lt (hdist.trans_le (min_le_left _ _))
  have hds : |s - s₀| < δ₂ := by
    have h1 : dist (s, t) (s₀, t₀) < δ₂ := ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
    have h2 : dist s s₀ < δ₂ := (le_max_left _ _).trans_lt h1
    rwa [Real.dist_eq] at h2
  have hdt : |t - t₀| < δ₂ := by
    have h1 : dist (s, t) (s₀, t₀) < δ₂ := ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
    have h2 : dist t t₀ < δ₂ := (le_max_right _ _).trans_lt h1
    rwa [Real.dist_eq] at h2
  set J₁ : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun σ => fderiv ℝ (fun y => bdFlow V T σ t y) ξ
  set J₀ : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun σ => fderiv ℝ (fun y => bdFlow V T σ t₀ y) ξ₀
  have hJ1_ode := bdFlow_fderiv_ode hT hm hV ht ξ
  have hJ0_ode := bdFlow_fderiv_ode hT hm hV ht₀ ξ₀
  have hJ1_bd : ∀ σ ∈ Icc 0 T, ‖J₁ σ‖ ≤ K := fun σ hσ =>
    (norm_fderiv_bdFlow_le hT hm hV hσ ht ξ).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2, ht.1, ht.2]) hV.B_nonneg))
  have hJ0_bd : ∀ σ ∈ Icc 0 T, ‖J₀ σ‖ ≤ K := fun σ hσ =>
    (norm_fderiv_bdFlow_le hT hm hV hσ ht₀ ξ₀).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2, ht₀.1, ht₀.2]) hV.B_nonneg))
  have hstep1 : ‖J₁ s - J₁ s₀‖ ≤ B * K * |s - s₀| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := J₁)
      (f' := fun σ => (fderiv ℝ (V σ) (bdFlow V T σ t ξ)).comp (J₁ σ))
      (s := Icc 0 T) (C := B * K) hJ1_ode.2 (fun σ hσ =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hV.fderiv_norm_le hm hσ _) (hJ1_bd σ hσ) (norm_nonneg _) hV.B_nonneg))
      (convex_Icc 0 T) hs₀ hs
    simpa [Real.norm_eq_abs] using hmvt
  have hinit : ‖J₁ t - J₀ t‖ ≤ B * K * |t - t₀| := by
    have h1 : J₁ t = ContinuousLinearMap.id ℝ (ℝ × ℝ) := hJ1_ode.1
    have h0 : J₀ t₀ = ContinuousLinearMap.id ℝ (ℝ × ℝ) := hJ0_ode.1
    rw [h1, ← h0, norm_sub_rev]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := J₀)
      (f' := fun σ => (fderiv ℝ (V σ) (bdFlow V T σ t₀ ξ₀)).comp (J₀ σ))
      (s := Icc 0 T) (C := B * K) hJ0_ode.2 (fun σ hσ =>
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hV.fderiv_norm_le hm hσ _) (hJ0_bd σ hσ) (norm_nonneg _) hV.B_nonneg))
      (convex_Icc 0 T) ht₀ ht
    simpa [Real.norm_eq_abs] using hmvt
  have hD_deriv_bd : ∀ σ ∈ Icc 0 T,
      ‖(fderiv ℝ (V σ) (bdFlow V T σ t ξ)).comp (J₁ σ) -
        (fderiv ℝ (V σ) (bdFlow V T σ t₀ ξ₀)).comp (J₀ σ)‖ ≤
      B * ‖J₁ σ - J₀ σ‖ + η * K := by
    intro σ hσ
    have hsplit : (fderiv ℝ (V σ) (bdFlow V T σ t ξ)).comp (J₁ σ) -
        (fderiv ℝ (V σ) (bdFlow V T σ t₀ ξ₀)).comp (J₀ σ) =
        (fderiv ℝ (V σ) (bdFlow V T σ t ξ)).comp (J₁ σ - J₀ σ) +
        (fderiv ℝ (V σ) (bdFlow V T σ t ξ) - fderiv ℝ (V σ) (bdFlow V T σ t₀ ξ₀)).comp (J₀ σ) := by
      apply ContinuousLinearMap.ext; intro v
      change fderiv ℝ (V σ) (bdFlow V T σ t ξ) (J₁ σ v) -
          fderiv ℝ (V σ) (bdFlow V T σ t₀ ξ₀) (J₀ σ v) =
        fderiv ℝ (V σ) (bdFlow V T σ t ξ) (J₁ σ v - J₀ σ v) +
          (fderiv ℝ (V σ) (bdFlow V T σ t ξ) (J₀ σ v) -
            fderiv ℝ (V σ) (bdFlow V T σ t₀ ξ₀) (J₀ σ v))
      rw [map_sub]; abel
    rw [hsplit]
    have h1 : ‖(fderiv ℝ (V σ) (bdFlow V T σ t ξ)).comp (J₁ σ - J₀ σ)‖ ≤ B * ‖J₁ σ - J₀ σ‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hV.fderiv_norm_le hm hσ _) (norm_nonneg _))
    have h2 : ‖(fderiv ℝ (V σ) (bdFlow V T σ t ξ) - fderiv ℝ (V σ) (bdFlow V T σ t₀ ξ₀)).comp (J₀ σ)‖ ≤
        η * K :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hA_close σ hσ t ht ξ hd1).le (hJ0_bd σ hσ) (norm_nonneg _) hη.le)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hgr := two_sided_gronwall (E := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (K := B) (ε := η * K)
    hV.B_nonneg (mul_nonneg hη.le hKpos.le)
    (f := fun σ => J₁ σ - J₀ σ)
    (f' := fun σ => (fderiv ℝ (V σ) (bdFlow V T σ t ξ)).comp (J₁ σ) -
      (fderiv ℝ (V σ) (bdFlow V T σ t₀ ξ₀)).comp (J₀ σ))
    (fun σ hσ => (hJ1_ode.2 σ hσ).sub (hJ0_ode.2 σ hσ)) hD_deriv_bd ht hs₀
  have hstep2 : ‖J₁ s₀ - J₀ s₀‖ ≤ (B * K * |t - t₀| + T * (η * K)) * K := by
    set u := |s₀ - t|
    have hu0 : 0 ≤ u := abs_nonneg _
    have huT : u ≤ T := by rw [abs_le]; constructor <;> linarith [hs₀.1, hs₀.2, ht.1, ht.2]
    have hexp : exp (B * u) ≤ K := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huT hV.B_nonneg)
    have hgr_mono : gronwallBound ‖J₁ t - J₀ t‖ B (η * K) u ≤
        gronwallBound (B * K * |t - t₀|) B (η * K) u := by
      unfold gronwallBound
      split_ifs
      · linarith
      · exact add_le_add (mul_le_mul_of_nonneg_right hinit (exp_pos _).le) le_rfl
    refine (hgr.trans hgr_mono).trans ?_
    unfold gronwallBound
    split_ifs with hB0
    · simp only [hB0, zero_mul, zero_add, K, Real.exp_zero, mul_one]
      nlinarith [mul_nonneg hη.le (exp_pos (0 * T)).le]
    · have hBpos : 0 < B := lt_of_le_of_ne hV.B_nonneg (Ne.symm hB0)
      have h1 : (exp (B * u) - 1) / B ≤ u * exp (B * u) := by
        have hexp_sub : exp (B * u) - 1 ≤ B * u * exp (B * u) := by
          have := Real.add_one_le_exp (-(B * u))
          have hmul := mul_le_mul_of_nonneg_right this (exp_pos (B * u)).le
          rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
          linarith
        rw [div_le_iff₀ hBpos]; linarith
      have h2 : η * K / B * (exp (B * u) - 1) = (η * K) * ((exp (B * u) - 1) / B) := by ring
      rw [h2]
      calc (B * K * |t - t₀|) * exp (B * u) + (η * K) * ((exp (B * u) - 1) / B)
          ≤ (B * K * |t - t₀|) * K + (η * K) * (u * exp (B * u)) :=
            add_le_add (mul_le_mul_of_nonneg_left hexp (by positivity))
              (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ ≤ (B * K * |t - t₀|) * K + (η * K) * (T * K) := by
            have : u * exp (B * u) ≤ T * K := mul_le_mul huT hexp (exp_pos _).le hT.le
            linarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ η * K)]
        _ = (B * K * |t - t₀| + T * (η * K)) * K := by ring
  have hK1 : 1 ≤ K := one_le_exp (mul_nonneg hV.B_nonneg hT.le)
  have h1_lt : B * K * |s - s₀| < ε / 4 := by
    have h1 : B * K * |s - s₀| ≤ B * K * δ₂ := mul_le_mul_of_nonneg_left hds.le (mul_nonneg hV.B_nonneg hKpos.le)
    have h2 : B * K < K * K * (B + 1) := by
      have : B * K ≤ B * (K * K) := by nlinarith [hV.B_nonneg, hK1]
      nlinarith [hKpos]
    calc B * K * |s - s₀| ≤ B * K * δ₂ := h1
      _ < (K * K * (B + 1)) * δ₂ := mul_lt_mul_of_pos_right h2 hδ₂
      _ = ε / 4 := by dsimp [δ₂]; field_simp [hKpos.ne', hB1pos.ne']
  have h2a_lt : B * K * |t - t₀| * K < ε / 4 := by
    have h1 : B * K * |t - t₀| * K ≤ B * K * δ₂ * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdt.le (mul_nonneg hV.B_nonneg hKpos.le)) hKpos.le
    have h2 : B * K * K < K * K * (B + 1) := by nlinarith [hV.B_nonneg, hKpos]
    calc B * K * |t - t₀| * K ≤ (B * K * K) * δ₂ := by linarith
      _ < (K * K * (B + 1)) * δ₂ := mul_lt_mul_of_pos_right h2 hδ₂
      _ = ε / 4 := by dsimp [δ₂]; field_simp [hKpos.ne', hB1pos.ne']
  have h2b_lt : T * (η * K) * K < ε / 4 := by
    have h2 : T * K * K < (T + 1) * K * K := by nlinarith [hKpos]
    calc T * (η * K) * K = (T * K * K) * η := by ring
      _ < ((T + 1) * K * K) * η := mul_lt_mul_of_pos_right h2 hη
      _ = ε / 4 := by dsimp [η]; field_simp [hKpos.ne', hT1pos.ne']
  rw [dist_eq_norm]
  calc ‖J₁ s - J₀ s₀‖ ≤ ‖J₁ s - J₁ s₀‖ + ‖J₁ s₀ - J₀ s₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B * K * |s - s₀| + (B * K * |t - t₀| + T * (η * K)) * K := add_le_add hstep1 hstep2
    _ = B * K * |s - s₀| + B * K * |t - t₀| * K + T * (η * K) * K := by ring
    _ < ε := by linarith

/-- **Joint `C¹` regularity in `(t, ξ)` of `bdFlow V T s t ξ`**, with exact transport derivative! -/
theorem hasFDerivWithinAt_bdFlow {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {s : ℝ} (hs : s ∈ Icc 0 T) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) (ξ₀ : ℝ × ℝ) :
    HasFDerivWithinAt (fun a : ℝ × (ℝ × ℝ) => bdFlow V T s a.1 a.2)
      ((fderiv ℝ (fun y => bdFlow V T s t₀ y) ξ₀).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) -
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (V t₀ ξ₀)))
      (Icc 0 T ×ˢ univ) (t₀, ξ₀) := by
  set J₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fderiv ℝ (fun y => bdFlow V T s t₀ y) ξ₀
  set L : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
    J₀.comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) -
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (V t₀ ξ₀))
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hB1pos : 0 < B + 1 := by linarith [hV.B_nonneg]
  have hB2pos : 0 < B + 2 := by linarith [hV.B_nonneg]
  have hJ_cont := continuousOn_fderiv_bdFlow hT hm hV ((s, t₀), ξ₀) ⟨⟨hs, ht₀⟩, mem_univ _⟩
  let η₁ : ℝ := ε / (2 * (B + 1))
  have hη₁ : 0 < η₁ := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, hJ_close⟩ := Metric.continuousWithinAt_iff.mp hJ_cont η₁ hη₁
  have hchar := (bdFlow_spec hT hm hV ht₀ ξ₀).2 t₀ ht₀
  have hchar_o := Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp hchar)
    (c := ε / (2 * (‖J₀‖ + 1))) (by positivity)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hchar_o
  obtain ⟨δ₂, hδ₂, hchar_close⟩ := hchar_o
  let δ : ℝ := min (δ₁ / (B + 2)) δ₂
  have hδ : 0 < δ := lt_min (div_pos hδ₁ hB2pos) hδ₂
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨t, ξ⟩ hdist hmem
  have ht : t ∈ Icc 0 T := hmem.1
  have hdt : |t - t₀| < δ := by
    have h1 : dist t t₀ < δ := (le_max_left _ _).trans_lt hdist
    rwa [Real.dist_eq] at h1
  have hdξ : ‖ξ - ξ₀‖ < δ := by
    have h1 : dist ξ ξ₀ < δ := (le_max_right _ _).trans_lt hdist
    rwa [dist_eq_norm] at h1
  set p := bdFlow V T t t₀ ξ₀
  have hsem : bdFlow V T s t₀ ξ₀ = bdFlow V T s t p := (bdFlow_semigroup hT hm hV hs ht ht₀ ξ₀).symm
  have hsplit : (bdFlow V T s t ξ - bdFlow V T s t₀ ξ₀) - L ((t, ξ) - (t₀, ξ₀)) =
      (bdFlow V T s t ξ - bdFlow V T s t p - J₀ (ξ - p)) -
        J₀ (p - ξ₀ - (t - t₀) • V t₀ ξ₀) := by
    rw [hsem]
    have hLval : L ((t, ξ) - (t₀, ξ₀)) = J₀ ((ξ - ξ₀) - (t - t₀) • V t₀ ξ₀) := rfl
    rw [hLval]
    have hJ : J₀ (ξ - p) + J₀ (p - ξ₀ - (t - t₀) • V t₀ ξ₀) = J₀ ((ξ - ξ₀) - (t - t₀) • V t₀ ξ₀) := by
      rw [← map_add]; congr 1; abel
    rw [← hJ]; abel
  rw [hsplit]
  have hp_dist : ‖p - ξ₀‖ ≤ B * |t - t₀| := bdFlow_disp_le hT hm hV ht ht₀ ξ₀
  have hp_in : p ∈ Metric.ball ξ₀ δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hδ1 : δ ≤ δ₁ / (B + 2) := min_le_left _ _
    have hlt : B * (δ₁ / (B + 2)) < δ₁ := by
      rw [mul_div_assoc', div_lt_iff₀ hB2pos]; nlinarith [hδ₁]
    calc ‖p - ξ₀‖ ≤ B * |t - t₀| := hp_dist
      _ ≤ B * δ := mul_le_mul_of_nonneg_left hdt.le hV.B_nonneg
      _ ≤ B * (δ₁ / (B + 2)) := mul_le_mul_of_nonneg_left hδ1 hV.B_nonneg
      _ < δ₁ := hlt
  have hξ_in : ξ ∈ Metric.ball ξ₀ δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hδ1 : δ ≤ δ₁ / (B + 2) := min_le_left _ _
    have hlt : δ₁ / (B + 2) < δ₁ := by rw [div_lt_iff₀ hB2pos]; nlinarith [hV.B_nonneg, hδ₁]
    linarith
  have hpiece1 : ‖bdFlow V T s t ξ - bdFlow V T s t p - J₀ (ξ - p)‖ ≤ η₁ * ‖ξ - p‖ := by
    exact (convex_ball ξ₀ δ₁).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := fun y => bdFlow V T s t y) (f' := fun y => fderiv ℝ (fun z => bdFlow V T s t z) y)
      (φ := J₀) (C := η₁) (s := Metric.ball ξ₀ δ₁)
      (fun y _ => ((contDiff_bdFlow_space hT hm hV hs ht).differentiable
        (by exact_mod_cast (show m ≠ 0 by omega)) y).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => by
        have hdt1 : dist t t₀ < δ₁ := by
          rw [Real.dist_eq]
          have hδ1 : δ ≤ δ₁ / (B + 2) := min_le_left _ _
          have hlt : δ₁ / (B + 2) < δ₁ := by rw [div_lt_iff₀ hB2pos]; nlinarith [hV.B_nonneg, hδ₁]
          linarith
        have hdy1 : dist y ξ₀ < δ₁ := Metric.mem_ball.mp hy
        have hcl := hJ_close (x := ((s, t), y)) ⟨⟨hs, ht⟩, mem_univ _⟩ (by
          rw [Prod.dist_eq, Prod.dist_eq, dist_self]
          exact max_lt (max_lt hδ₁ hdt1) hdy1)
        rw [dist_eq_norm] at hcl
        exact hcl.le)
      hp_in hξ_in
  have hξp : ‖ξ - p‖ ≤ (B + 1) * ‖(t, ξ) - (t₀, ξ₀)‖ := by
    have h1 : ‖ξ - ξ₀‖ ≤ ‖(t, ξ) - (t₀, ξ₀)‖ := norm_snd_le ((t, ξ) - (t₀, ξ₀))
    have h2 : |t - t₀| ≤ ‖(t, ξ) - (t₀, ξ₀)‖ := by
      have := norm_fst_le ((t, ξ) - (t₀, ξ₀)); rwa [Real.norm_eq_abs] at this
    calc ‖ξ - p‖ = ‖(ξ - ξ₀) - (p - ξ₀)‖ := by congr 1; abel
      _ ≤ ‖ξ - ξ₀‖ + ‖p - ξ₀‖ := norm_sub_le _ _
      _ ≤ ‖(t, ξ) - (t₀, ξ₀)‖ + B * |t - t₀| := add_le_add h1 hp_dist
      _ ≤ ‖(t, ξ) - (t₀, ξ₀)‖ + B * ‖(t, ξ) - (t₀, ξ₀)‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hV.B_nonneg)
      _ = (B + 1) * ‖(t, ξ) - (t₀, ξ₀)‖ := by ring
  have hpiece1_bd : ‖bdFlow V T s t ξ - bdFlow V T s t p - J₀ (ξ - p)‖ ≤ (ε / 2) * ‖(t, ξ) - (t₀, ξ₀)‖ := by
    calc ‖bdFlow V T s t ξ - bdFlow V T s t p - J₀ (ξ - p)‖
        ≤ η₁ * ‖ξ - p‖ := hpiece1
      _ ≤ η₁ * ((B + 1) * ‖(t, ξ) - (t₀, ξ₀)‖) := mul_le_mul_of_nonneg_left hξp hη₁.le
      _ = (ε / 2) * ‖(t, ξ) - (t₀, ξ₀)‖ := by dsimp only [η₁]; field_simp [hB1pos.ne']
  have hpiece2_bd : ‖J₀ (p - ξ₀ - (t - t₀) • V t₀ ξ₀)‖ ≤ (ε / 2) * ‖(t, ξ) - (t₀, ξ₀)‖ := by
    have hdt2 : dist t t₀ < δ₂ := by
      rw [Real.dist_eq]; exact hdt.trans_le (min_le_right _ _)
    have hc := hchar_close hdt2 ht
    rw [(bdFlow_spec hT hm hV ht₀ ξ₀).1, Real.norm_eq_abs] at hc
    have h2 : |t - t₀| ≤ ‖(t, ξ) - (t₀, ξ₀)‖ := by
      have := norm_fst_le ((t, ξ) - (t₀, ξ₀)); rwa [Real.norm_eq_abs] at this
    have hJ1pos : 0 < ‖J₀‖ + 1 := by linarith [norm_nonneg J₀]
    calc ‖J₀ (p - ξ₀ - (t - t₀) • V t₀ ξ₀)‖
        ≤ ‖J₀‖ * ‖p - ξ₀ - (t - t₀) • V t₀ ξ₀‖ := J₀.le_opNorm _
      _ ≤ ‖J₀‖ * ((ε / (2 * (‖J₀‖ + 1))) * |t - t₀|) := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
      _ ≤ (‖J₀‖ + 1) * ((ε / (2 * (‖J₀‖ + 1))) * ‖(t, ξ) - (t₀, ξ₀)‖) := by
          have ha : (ε / (2 * (‖J₀‖ + 1))) * |t - t₀| ≤ (ε / (2 * (‖J₀‖ + 1))) * ‖(t, ξ) - (t₀, ξ₀)‖ :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          exact mul_le_mul (by linarith) ha (by positivity) hJ1pos.le
      _ = (ε / 2) * ‖(t, ξ) - (t₀, ξ₀)‖ := by field_simp [hJ1pos.ne']
  exact (norm_sub_le _ _).trans (by linarith)

theorem contDiffOn_bdFlow_one {T B : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m)
    {V : ℝ → ℝ × ℝ → ℝ × ℝ} (hV : BoundedVel T m B V)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    ContDiffOn ℝ 1 (fun a : ℝ × (ℝ × ℝ) => bdFlow V T s a.1 a.2) (Icc 0 T ×ˢ univ) := by
  have hud : UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ : Set (ℝ × ℝ))) :=
    (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin hud]
  refine ⟨fun a ha => (hasFDerivWithinAt_bdFlow hT hm hV hs ha.1 a.2).differentiableWithinAt,
    by simp, ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  have hcongr : EqOn (fderivWithin ℝ (fun a : ℝ × (ℝ × ℝ) => bdFlow V T s a.1 a.2) (Icc 0 T ×ˢ univ))
      (fun a => (fderiv ℝ (fun y => bdFlow V T s a.1 y) a.2).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) -
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (V a.1 a.2)))
      (Icc 0 T ×ˢ univ) := fun a ha =>
    (hasFDerivWithinAt_bdFlow hT hm hV hs ha.1 a.2).fderivWithin (hud a ha)
  refine ContinuousOn.congr ?_ hcongr
  have hJ : ContinuousOn (fun a : ℝ × (ℝ × ℝ) => fderiv ℝ (fun y => bdFlow V T s a.1 y) a.2)
      (Icc 0 T ×ˢ univ) :=
    (continuousOn_fderiv_bdFlow hT hm hV).comp
      (f := fun a : ℝ × (ℝ × ℝ) => ((s, a.1), a.2)) (by fun_prop)
      (fun a ha => ⟨⟨hs, ha.1⟩, mem_univ _⟩)
  let mkFstSmul : (ℝ × ℝ) →L[ℝ] ((ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ)) :=
    LinearMap.mkContinuous
      { toFun := fun w => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight w
        map_add' := fun w₁ w₂ => by apply ContinuousLinearMap.ext; intro v; simp [smul_add]
        map_smul' := fun c w => by
          apply ContinuousLinearMap.ext; intro v
          change v.1 • (c • w) = c • (v.1 • w)
          rw [smul_comm] }
      1 (fun w => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        change ‖v.1 • w‖ ≤ 1 * ‖w‖ * ‖v‖
        rw [one_mul, norm_smul, Real.norm_eq_abs]
        have hv1 : |v.1| ≤ ‖v‖ := by have := norm_fst_le v; rwa [Real.norm_eq_abs] at this
        calc |v.1| * ‖w‖ ≤ ‖v‖ * ‖w‖ := mul_le_mul_of_nonneg_right hv1 (norm_nonneg _)
          _ = ‖w‖ * ‖v‖ := mul_comm _ _)
  have hV_smul : ContinuousOn
      (fun a : ℝ × (ℝ × ℝ) => (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (V a.1 a.2))
      (Icc 0 T ×ˢ univ) :=
    mkFstSmul.continuous.comp_continuousOn hV.continuousOn
  exact hJ.clm_comp (continuousOn_const.sub hV_smul)

end SQG.BackScalar
