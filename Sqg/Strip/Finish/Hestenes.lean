/-
Hestenes (1941) `C^m` extension operator in the vertical variable `y` (keeping `x` fixed),
extending functions from `ℝ × [a, b]` to `ℝ²` linearly, with pointwise-in-`x` `C^m` norm control.

Used in `Sqg/Strip/Finish/GraphCm.lean` to prove higher-order `C^m` smoothness and `C^m`
stability of `graphScalar P Z` for `(e:tinymatch)` (`SQG.tiny_match`) and `SQG.terminal_data`.
-/
import Sqg.Strip.Finish.LateScalar
import Mathlib.LinearAlgebra.Lagrange

open Real Set MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace SQG.FinishAux

private lemma eventuallyEq_iteratedFDeriv_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  rw [← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
  exact Filter.EventuallyEq.iteratedFDerivWithin_eq
    (by rwa [nhdsWithin_univ]) h.self_of_nhds n

private lemma iteratedFDeriv_zero_fun_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (x : E) : iteratedFDeriv ℝ n (0 : E → ℝ) x = 0 := by
  cases n with
  | zero => ext v; simp
  | succ n =>
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero n) (0 : ℝ)) x

private lemma prod_le_pow_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hC : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a t)
    have haC : f a ≤ C := hC a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have htC : ∏ i ∈ t, f i ≤ C ^ t.card :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => hC i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul haC htC ht0 (le_trans ha0 haC)

private lemma continuousOn_finset_sum_aux {X E ι : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {s : Set X} {t : Finset ι} {f : ι → X → E}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

/-! ### Part 1: Hestenes reflection weights via Lagrange interpolation -/

/-- The `m + 1` reflection nodes `x_k = -(k + 1)` for `k : Fin (m + 1)`. -/
def hestenesNode (m : ℕ) (k : Fin (m + 1)) : ℝ := -((k.1 : ℝ) + 1)

lemma hestenesNode_inj (m : ℕ) :
    Set.InjOn (hestenesNode m) ↑(Finset.univ : Finset (Fin (m + 1))) := by
  intro i _ j _ hij
  unfold hestenesNode at hij
  have h1 : (i.1 : ℝ) = (j.1 : ℝ) := by linarith
  exact Fin.ext (Nat.cast_injective h1)

/-- The Hestenes reflection weights `c_k = L_k(1)` where `L_k` is the `k`-th Lagrange basis
polynomial on `hestenesNode m`. -/
def hestenesWeight (m : ℕ) (k : Fin (m + 1)) : ℝ :=
  (Lagrange.basis Finset.univ (hestenesNode m) k).eval 1

/-- Key moment identity: `∑_{k=0}^m c_k (-(k + 1))^j = 1` for every `j ≤ m`. -/
lemma sum_hestenesWeight_mul_pow (m : ℕ) {j : ℕ} (hj : j ≤ m) :
    ∑ k : Fin (m + 1), hestenesWeight m k * (hestenesNode m k) ^ j = 1 := by
  have hdeg : (Polynomial.X ^ j : Polynomial ℝ).degree <
      ↑(Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hj
  have hinterp := Lagrange.eq_interpolate (hestenesNode_inj m) hdeg
  have heval := congrArg (Polynomial.eval (1 : ℝ)) hinterp
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow] at heval
  rw [Lagrange.interpolate_apply] at heval
  have hsum_eval : Polynomial.eval (1 : ℝ) (∑ i : Fin (m + 1),
      Polynomial.C (hestenesNode m i ^ j) * Lagrange.basis Finset.univ (hestenesNode m) i) =
      ∑ i : Fin (m + 1), hestenesWeight m i * hestenesNode m i ^ j := by
    change (Polynomial.evalRingHom (1 : ℝ)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, hestenesWeight]
    ring
  rw [hsum_eval] at heval
  exact heval.symm

/-- The reflection linear map `T_k(dx, dy) = (dx, -(k + 1) * dy)` on `ℝ × ℝ`. -/
def reflectCLM (m : ℕ) (k : Fin (m + 1)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (hestenesNode m k • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma reflectCLM_apply (m : ℕ) (k : Fin (m + 1)) (v : ℝ × ℝ) :
    reflectCLM m k v = (v.1, hestenesNode m k * v.2) := by
  simp [reflectCLM]

lemma norm_reflectCLM_le (m : ℕ) (k : Fin (m + 1)) :
    ‖reflectCLM m k‖ ≤ (m : ℝ) + 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [reflectCLM_apply, Prod.norm_def, Prod.norm_def]
  have hnode : |hestenesNode m k| ≤ (m : ℝ) + 1 := by
    unfold hestenesNode
    rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (k.1 : ℝ) + 1)]
    have hk : (k.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
    linarith
  have hv1 : ‖v.1‖ ≤ max ‖v.1‖ ‖v.2‖ := le_max_left _ _
  have hv2 : ‖v.2‖ ≤ max ‖v.1‖ ‖v.2‖ := le_max_right _ _
  refine max_le ?_ ?_
  · calc ‖v.1‖ = 1 * ‖v.1‖ := (one_mul _).symm
      _ ≤ ((m : ℝ) + 1) * max ‖v.1‖ ‖v.2‖ :=
        mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) m]) hv1 (norm_nonneg _) (by positivity)
  · rw [Real.norm_eq_abs, abs_mul]
    have hv2' : |v.2| ≤ max ‖v.1‖ ‖v.2‖ := by simp [Real.norm_eq_abs]
    calc |hestenesNode m k| * |v.2|
        ≤ ((m : ℝ) + 1) * max ‖v.1‖ ‖v.2‖ :=
          mul_le_mul hnode hv2' (abs_nonneg _) (by positivity)

private lemma sum_hestenesWeight_eval_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) :
    ∀ (r d : ℕ), r + d ≤ m →
      ∀ (M : ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × ℝ) E) (v : Fin r → ℝ × ℝ),
        ∑ k : Fin (m + 1), (hestenesWeight m k * hestenesNode m k ^ d) •
          M (fun i => reflectCLM m k (v i)) = M v := by
  intro r
  induction r with
  | zero =>
    intro d hd M v
    have heq : ∀ k : Fin (m + 1), (fun i : Fin 0 => reflectCLM m k (v i)) = v := fun _ =>
      funext fun i => i.elim0
    simp_rw [heq]
    rw [← Finset.sum_smul, sum_hestenesWeight_mul_pow m (by omega), one_smul]
  | succ r ih =>
    intro d hd M v
    let e1 : ℝ × ℝ := ((v 0).1, 0)
    let e2 : ℝ × ℝ := (0, (v 0).2)
    let v' : Fin r → ℝ × ℝ := Fin.tail v
    have hv : v = Fin.cons (e1 + e2) v' := by
      ext i
      · refine Fin.cases ?_ (fun j => rfl) i
        simp [e1, e2]
      · refine Fin.cases ?_ (fun j => rfl) i
        simp [e1, e2]
    let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => ℝ × ℝ) E M
    have hsplit : ∀ k : Fin (m + 1),
        M (fun i => reflectCLM m k (v i)) =
          (C e1) (fun j => reflectCLM m k (v' j)) +
          hestenesNode m k • (C e2) (fun j => reflectCLM m k (v' j)) := fun k => by
      have harg : (fun i : Fin (r + 1) => reflectCLM m k (v i)) =
          Fin.cons (e1 + hestenesNode m k • e2) (fun j => reflectCLM m k (v' j)) := by
        ext i
        · refine Fin.cases ?_ (fun j => rfl) i
          simp [e1, e2, reflectCLM_apply]
        · refine Fin.cases ?_ (fun j => rfl) i
          simp [e1, e2, reflectCLM_apply]
      rw [harg]
      change (C (e1 + hestenesNode m k • e2)) (fun j => reflectCLM m k (v' j)) = _
      rw [map_add, map_smul, add_apply, smul_apply]
    simp_rw [hsplit, smul_add, Finset.sum_add_distrib, smul_smul]
    have hpow : ∀ k : Fin (m + 1),
        hestenesWeight m k * hestenesNode m k ^ d * hestenesNode m k =
          hestenesWeight m k * hestenesNode m k ^ (d + 1) := fun k => by
      rw [pow_succ]; ring
    simp_rw [hpow]
    rw [ih d (by omega) (C e1) v', ih (d + 1) (by omega) (C e2) v']
    rw [hv]
    change (C e1) v' + (C e2) v' = (C (e1 + e2)) v'
    rw [map_add, add_apply]

/-- Auxiliary algebraic identity: for any multilinear map `M` of order `r ≤ m` on `ℝ × ℝ`,
summing `M.compContinuousLinearMap (reflectCLM m k)` with `hestenesWeight m k` recovers `M`! -/
lemma sum_hestenesWeight_compContinuousLinearMap {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) {r : ℕ} (hr : r ≤ m)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × ℝ) E) :
    ∑ k : Fin (m + 1), hestenesWeight m k • M.compContinuousLinearMap (fun _ => reflectCLM m k) = M := by
  ext v
  have h := sum_hestenesWeight_eval_gen m r 0 (by omega) M v
  simp only [pow_zero, mul_one] at h
  simpa [sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply] using h

/-! ### Part 2: Gluing `HasFDerivAt` across a horizontal hyperplane `y = a` -/

/-- Elementary 1D MVT for `φ` continuous on `[0, 1]` and differentiable on `(0, 1)` with `‖φ'‖ ≤ C`. -/
private lemma norm_sub_le_of_continuousOn_Icc_hasDerivAt_Ioo {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ φ' : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (hcont : ContinuousOn φ (Icc 0 1))
    (hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t)
    (hbd : ∀ t ∈ Ioo (0 : ℝ) 1, ‖φ' t‖ ≤ C) :
    ‖φ 1 - φ 0‖ ≤ C := by
  -- For any `0 < s < t < 1`, `‖φ t - φ s‖ ≤ C * (t - s) ≤ C`, then let `s → 0⁺` and `t → 1⁻`!
  have hst : ∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → ‖φ t - φ s‖ ≤ C := by
    intro s t hs hst ht
    have hsub : Icc s t ⊆ Ioo 0 1 := fun u hu => ⟨lt_of_lt_of_le hs hu.1, lt_of_le_of_lt hu.2 ht⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => (hderiv u (hsub hu)).hasDerivWithinAt)
      (fun u hu => hbd u (hsub hu))
      (convex_Icc s t) ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hmvt
    calc ‖φ t - φ s‖ ≤ C * (t - s) := hmvt
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (by linarith) hC
      _ = C := mul_one _
  have ht_lim : ∀ t ∈ Ioo (0 : ℝ) 1, ‖φ t - φ 0‖ ≤ C := by
    intro t ht
    have hsub0 : Ioo (0 : ℝ) t ⊆ Icc 0 1 := fun u hu => ⟨hu.1.le, hu.2.le.trans ht.2.le⟩
    have h0_cont : ContinuousWithinAt (fun s => ‖φ t - φ s‖) (Ioo 0 t) 0 :=
      (continuousWithinAt_const.sub ((hcont 0 ⟨le_rfl, zero_le_one⟩).mono hsub0)).norm
    have hne : (𝓝[Ioo (0 : ℝ) t] 0).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ht.1]
      exact nhdsGT_neBot 0
    refine le_of_tendsto h0_cont ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hst s t hs.1 hs.2.le ht.2
  have hsub1 : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := fun u hu => ⟨hu.1.le, hu.2.le⟩
  have h1_cont : ContinuousWithinAt (fun t => ‖φ t - φ 0‖) (Ioo 0 1) 1 :=
    (((hcont 1 ⟨zero_le_one, le_rfl⟩).mono hsub1).sub continuousWithinAt_const).norm
  have hne1 : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
    exact nhdsLT_neBot 1
  refine le_of_tendsto h1_cont ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ht_lim t ht

/-- If `g : ℝ² → E` is continuous on an open set `U`, `g'` is continuous on `U`, `HasFDerivAt g (g' p) p`
holds on `U ∩ {y ≠ a}`, and `HasFDerivWithinAt g (g' p) (U ∩ {a ≤ y}) p` holds on `U ∩ {y = a}`,
then `HasFDerivAt g (g' p) p` holds at EVERY point `p ∈ U`! -/
lemma hasFDerivAt_glue_hyperplane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (a : ℝ)
    {g : ℝ × ℝ → E} {g' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] E}
    (hg_cont : ContinuousOn g U) (hg'_cont : ContinuousOn g' U)
    (hdiff_ne : ∀ p ∈ U, p.2 ≠ a → HasFDerivAt g (g' p) p)
    (hdiff_eq : ∀ p ∈ U, p.2 = a → HasFDerivWithinAt g (g' p) (U ∩ {q : ℝ × ℝ | a ≤ q.2}) p) :
    ∀ p ∈ U, HasFDerivAt g (g' p) p := by
  intro p hp
  by_cases hpa : p.2 = a
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hg'_at : ContinuousAt g' p := hg'_cont.continuousAt (hU.mem_nhds hp)
    obtain ⟨r₁, hr₁, hsubU⟩ := Metric.isOpen_iff.mp hU p hp
    obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.continuousAt_iff.mp hg'_at ε hε
    have hbdg' : ∀ q ∈ Metric.ball p r₂, ‖g' q - g' p‖ ≤ ε :=
      fun q hq => le_of_lt (by simpa [dist_eq_norm] using hr₂_bd hq)
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hr] with h hh
    have hh_norm : ‖h‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hh
    let φ : ℝ → E := fun t => g (p + t • h) - g' p (t • h)
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, p + t • h ∈ Metric.ball p r := fun t ht => by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ = ‖h‖ := one_mul _
        _ < r := hh_norm
    have hγ_U : ∀ t ∈ Icc (0 : ℝ) 1, p + t • h ∈ U := fun t ht =>
      hsubU (Metric.ball_subset_ball (min_le_left _ _) (hγ_ball t ht))
    have hφ_cont : ContinuousOn φ (Icc 0 1) := by
      have hγ_cont : ContinuousOn (fun t : ℝ => p + t • h) (Icc 0 1) :=
        continuousOn_const.add (continuousOn_id.smul continuousOn_const)
      have h1 : ContinuousOn (fun t : ℝ => g (p + t • h)) (Icc 0 1) :=
        hg_cont.comp hγ_cont fun t ht => hγ_U t ht
      have h2 : ContinuousOn (fun t : ℝ => g' p (t • h)) (Icc 0 1) :=
        (g' p).continuous.continuousOn.comp (continuousOn_id.smul continuousOn_const)
          (fun _ _ => mem_univ _)
      exact h1.sub h2
    have hφ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt φ ((g' (p + t • h) - g' p) h) t := by
      intro t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      let γ : ℝ → ℝ × ℝ := fun s => p + s • h
      have hsm_f : HasFDerivAt (fun s : ℝ => s • h) (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h) t :=
        (hasFDerivAt_id t).smul_const h
      have hline_f : HasFDerivAt γ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h) t := by
        have h1 : HasFDerivAt γ (0 + ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h) t :=
          HasFDerivAt.fun_add (hasFDerivAt_const p t) hsm_f
        rwa [zero_add] at h1
      have hline : HasDerivAt γ h t := by
        simpa using hline_f.hasDerivAt
      have hlin2 : HasDerivAt (fun s : ℝ => g' p (s • h)) (g' p h) t := by
        have hsm : HasDerivAt (fun s : ℝ => s • h) h t := by simpa using hsm_f.hasDerivAt
        exact (g' p).hasFDerivAt.comp_hasDerivAt t hsm
      have h1 : HasDerivAt (g ∘ γ) (g' (γ t) h) t := by
        by_cases hh2 : h.2 = 0
        · have hmem_half : MapsTo γ (Icc 0 1) (U ∩ {q : ℝ × ℝ | a ≤ q.2}) :=
            fun s hs => ⟨hγ_U s hs, by simp [γ, hpa, hh2]⟩
          have hpt_eq : (γ t).2 = a := by simp [γ, hpa, hh2]
          have hfd := hdiff_eq (γ t) (hγ_U t htI) hpt_eq
          have hcomp : HasFDerivWithinAt (g ∘ γ)
              ((g' (γ t)).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h)) (Icc 0 1) t :=
            HasFDerivWithinAt.comp t hfd (hline_f.hasFDerivWithinAt (s := Icc 0 1)) hmem_half
          have hval : ((g' (γ t)).comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) h)) 1 =
              g' (γ t) h := by
            simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
          have hd := hcomp.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
          rwa [hval] at hd
        · have hne : (γ t).2 ≠ a := by
            simp only [γ, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hpa]
            intro heq
            have hmul : t * h.2 = 0 := by linarith
            rcases mul_eq_zero.mp hmul with ht0 | hh0
            · linarith [ht.1]
            · exact hh2 hh0
          exact (hdiff_ne (γ t) (hγ_U t htI) hne).comp_hasDerivAt t hline
      exact HasDerivAt.fun_sub h1 hlin2
    have hφ_bd : ∀ t ∈ Ioo (0 : ℝ) 1, ‖(g' (p + t • h) - g' p) h‖ ≤ ε * ‖h‖ := fun t ht => by
      have hq : p + t • h ∈ Metric.ball p r₂ :=
        Metric.ball_subset_ball (min_le_right _ _) (hγ_ball t ⟨ht.1.le, ht.2.le⟩)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hbdg' _ hq) (norm_nonneg _))
    have hmvt := norm_sub_le_of_continuousOn_Icc_hasDerivAt_Ioo
      (mul_nonneg hε.le (norm_nonneg _)) hφ_cont hφ_deriv hφ_bd
    have hval : φ 1 - φ 0 = g (p + h) - g p - g' p h := by
      simp only [φ, one_smul, zero_smul, add_zero, map_zero, sub_zero]
      abel
    rwa [hval] at hmvt
  · exact hdiff_ne p hp hpa

/-! ### Part 3: Left reflection `reflectLeft` and its `C^m` smoothness + derivative formula -/

/-- Left Hestenes reflection of `f : ℝ × ℝ → ℝ` across `y = a`. -/
def reflectLeft (m : ℕ) (a : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if a ≤ p.2 then f p else
    ∑ k : Fin (m + 1), hestenesWeight m k * f (p.1, a + (k.1 + 1 : ℝ) * (a - p.2))

/-- The corresponding reflection operator on `r`-th multilinear derivatives. -/
def reflectMultilinear (m : ℕ) (a : ℝ) {r : ℕ}
    (M : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × ℝ) ℝ) (p : ℝ × ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × ℝ) ℝ :=
  if a ≤ p.2 then M p else
    ∑ k : Fin (m + 1), hestenesWeight m k •
      (M (p.1, a + (k.1 + 1 : ℝ) * (a - p.2))).compContinuousLinearMap (fun _ => reflectCLM m k)

/-- Affine map `p ↦ (p.1, a + (k + 1)(a - p.2))`. -/
private def reflectMap (m : ℕ) (a : ℝ) (k : Fin (m + 1)) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, a + ((k.1 : ℝ) + 1) * (a - p.2))

private lemma hasFDerivAt_reflectMap (m : ℕ) (a : ℝ) (k : Fin (m + 1)) (p : ℝ × ℝ) :
    HasFDerivAt (reflectMap m a k) (reflectCLM m k) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => a + ((k.1 : ℝ) + 1) * (a - q.2))
      (hestenesNode m k • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hsub := (hasFDerivAt_const a p).sub hsnd
    have hmul := hsub.const_mul ((k.1 : ℝ) + 1)
    have hadd := (hasFDerivAt_const a p).add hmul
    convert hadd using 1
    ext
    · simp [hestenesNode]
    · simp [hestenesNode]
  exact h1.prodMk h2

private lemma reflectMap_mem_Ioo {m : ℕ} {a b δ : ℝ} (hδ : δ = (b - a) / (2 * ((m : ℝ) + 1)))
    (hab : a < b) (k : Fin (m + 1)) {p : ℝ × ℝ} (hp1 : a - δ < p.2) (hp2 : p.2 < a) :
    reflectMap m a k p ∈ (univ : Set ℝ) ×ˢ Ioo a b := by
  refine ⟨mem_univ _, ?_, ?_⟩
  · simp only [reflectMap]
    have hk : (0 : ℝ) < (k.1 : ℝ) + 1 := by positivity
    nlinarith
  · simp only [reflectMap]
    have hk : (k.1 : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (k.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.2
      linarith
    have hpos : 0 < a - p.2 := by linarith
    have hδ_pos : 0 < δ := by rw [hδ]; positivity
    have hlt : ((k.1 : ℝ) + 1) * (a - p.2) < ((m : ℝ) + 1) * δ := by
      calc ((k.1 : ℝ) + 1) * (a - p.2) ≤ ((m : ℝ) + 1) * (a - p.2) :=
            mul_le_mul_of_nonneg_right hk hpos.le
        _ < ((m : ℝ) + 1) * δ := mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have hprod : ((m : ℝ) + 1) * δ = (b - a) / 2 := by
      rw [hδ]; field_simp
    linarith

private lemma reflectMap_mem_Icc {m : ℕ} {a b δ : ℝ} (hδ : δ = (b - a) / (2 * ((m : ℝ) + 1)))
    (hab : a < b) (k : Fin (m + 1)) {p : ℝ × ℝ} (hp1 : a - δ < p.2) (hp2 : p.2 ≤ a) :
    reflectMap m a k p ∈ (univ : Set ℝ) ×ˢ Icc a b := by
  rcases hp2.lt_or_eq with hlt | rfl
  · have hm := reflectMap_mem_Ioo hδ hab k hp1 hlt
    exact ⟨mem_univ _, hm.2.1.le, hm.2.2.le⟩
  · simp only [reflectMap, sub_self, mul_zero, add_zero]
    exact ⟨mem_univ _, le_rfl, hab.le⟩

/-- Continuity of `reflectMultilinear m a M` on `univ ×ˢ Ioo (a - δ) b` whenever `r ≤ m`
and `M` is continuous on `univ ×ˢ Icc a b`. -/
private lemma continuousOn_reflectMultilinear {m r : ℕ} (hr : r ≤ m) {a b : ℝ} (hab : a < b)
    {M : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × ℝ) ℝ}
    (hM : ContinuousOn M ((univ : Set ℝ) ×ˢ Icc a b)) :
    let δ := (b - a) / (2 * ((m : ℝ) + 1))
    ContinuousOn (reflectMultilinear m a M) ((univ : Set ℝ) ×ˢ Ioo (a - δ) b) := by
  intro δ
  let U : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo (a - δ) b
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  let B_neg : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × ℝ) ℝ := fun p =>
    ∑ k : Fin (m + 1), hestenesWeight m k •
      (M (reflectMap m a k p)).compContinuousLinearMap (fun _ => reflectCLM m k)
  have hB_neg_cont : ContinuousOn B_neg (U ∩ {p : ℝ × ℝ | p.2 ≤ a}) := by
    refine continuousOn_finset_sum_aux fun k _ => ?_
    have hcompL : Continuous (fun L : ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × ℝ) ℝ =>
        L.compContinuousLinearMap (fun _ => reflectCLM m k)) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => reflectCLM m k)).continuous
    have hmap_cont : Continuous (reflectMap m a k) :=
      continuous_fst.prodMk (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_snd)))
    have hM_comp : ContinuousOn (fun p => M (reflectMap m a k p)) (U ∩ {p : ℝ × ℝ | p.2 ≤ a}) :=
      hM.comp hmap_cont.continuousOn fun p hp => reflectMap_mem_Icc rfl hab k hp.1.2.1 hp.2
    exact (hcompL.comp_continuousOn hM_comp).const_smul (hestenesWeight m k)
  have hB_pos_cont : ContinuousOn M (U ∩ {p : ℝ × ℝ | a ≤ p.2}) :=
    hM.mono fun p hp => ⟨mem_univ _, hp.2, hp.1.2.2.le⟩
  have hagree : ∀ p ∈ U, p.2 = a → B_neg p = M p := fun p _ hpa => by
    have hp_eq : (p.1, a) = p := Prod.ext rfl hpa.symm
    simp only [B_neg, reflectMap, hpa, sub_self, mul_zero, add_zero, hp_eq]
    exact sum_hestenesWeight_compContinuousLinearMap m hr (M p)
  intro p hp
  rcases lt_trichotomy p.2 a with hlt | heq | hgt
  · have hev : reflectMultilinear m a M =ᶠ[𝓝 p] B_neg := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with q hq
      simp only [reflectMultilinear, not_le.mpr hq, ↓reduceIte, B_neg, reflectMap]
    have hnhds : U ∩ {q : ℝ × ℝ | q.2 ≤ a} ∈ 𝓝 p :=
      Filter.inter_mem (hU_open.mem_nhds hp)
        (Filter.mem_of_superset ((isOpen_lt continuous_snd continuous_const).mem_nhds hlt)
          fun q hq => show q.2 ≤ a from le_of_lt hq)
    exact (((hB_neg_cont p ⟨hp, hlt.le⟩).continuousAt hnhds).congr hev.symm).continuousWithinAt
  · have h1 : ContinuousWithinAt (reflectMultilinear m a M) (U ∩ {q : ℝ × ℝ | a ≤ q.2}) p :=
      (hB_pos_cont p ⟨hp, heq.ge⟩).congr (fun q hq => by
        have hqa : a ≤ q.2 := hq.2
        simp only [reflectMultilinear, hqa, ↓reduceIte])
        (by simp only [reflectMultilinear, heq.ge, ↓reduceIte])
    have h2 : ContinuousWithinAt (reflectMultilinear m a M) (U ∩ {q : ℝ × ℝ | q.2 ≤ a}) p :=
      (hB_neg_cont p ⟨hp, heq.le⟩).congr (fun q hq => by
        by_cases hqa : a ≤ q.2
        · have hqeq : q.2 = a := le_antisymm hq.2 hqa
          simp only [reflectMultilinear, hqa, ↓reduceIte, hagree q hq.1 hqeq]
        · simp only [reflectMultilinear, hqa, ↓reduceIte, B_neg, reflectMap])
        (by simp only [reflectMultilinear, heq.ge, ↓reduceIte, hagree p hp heq])
    have hunion : (U ∩ {q : ℝ × ℝ | a ≤ q.2}) ∪ (U ∩ {q : ℝ × ℝ | q.2 ≤ a}) = U := by
      ext q; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun h => h.elim And.left And.left,
        fun h => (le_total a q.2).imp (And.intro h) (And.intro h)⟩
    have hcont_u : ContinuousWithinAt (reflectMultilinear m a M)
        ((U ∩ {q : ℝ × ℝ | a ≤ q.2}) ∪ (U ∩ {q : ℝ × ℝ | q.2 ≤ a})) p := h1.union h2
    rwa [hunion] at hcont_u
  · have hev : reflectMultilinear m a M =ᶠ[𝓝 p] M := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hgt] with q hq
      simp only [reflectMultilinear, hq.le, ↓reduceIte]
    have hnhds : U ∩ {q : ℝ × ℝ | a ≤ q.2} ∈ 𝓝 p :=
      Filter.inter_mem (hU_open.mem_nhds hp)
        (Filter.mem_of_superset ((isOpen_lt continuous_const continuous_snd).mem_nhds hgt)
          fun q hq => show a ≤ q.2 from le_of_lt hq)
    exact (((hB_pos_cont p ⟨hp, hgt.le⟩).continuousAt hnhds).congr hev.symm).continuousWithinAt

/-- Derivative of `reflectMultilinear m a (iteratedFDerivWithin ℝ r f S)` is
`curryLeft ∘ reflectMultilinear m a (iteratedFDerivWithin ℝ (r + 1) f S)` for `r < m`! -/
private lemma hasFDerivAt_reflectMultilinear {m r : ℕ} (hr : r < m) {a b : ℝ} (hab : a < b)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f ((univ : Set ℝ) ×ˢ Icc a b)) :
    let δ := (b - a) / (2 * ((m : ℝ) + 1))
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc a b
    let U : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo (a - δ) b
    let eL := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => ℝ × ℝ) ℝ
    ∀ p ∈ U,
      HasFDerivAt (reflectMultilinear m a (iteratedFDerivWithin ℝ r f S))
        (eL (reflectMultilinear m a (iteratedFDerivWithin ℝ (r + 1) f S) p)) p := by
  intro δ S U eL
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  have hMr_cont : ContinuousOn (iteratedFDerivWithin ℝ r f S) S :=
    hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hr.le) hS_ud
  have hMr1_cont : ContinuousOn (iteratedFDerivWithin ℝ (r + 1) f S) S :=
    hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hr) hS_ud
  have hg_cont : ContinuousOn (reflectMultilinear m a (iteratedFDerivWithin ℝ r f S)) U :=
    continuousOn_reflectMultilinear hr.le hab hMr_cont
  have hg'_cont : ContinuousOn
      (fun p => eL (reflectMultilinear m a (iteratedFDerivWithin ℝ (r + 1) f S) p)) U :=
    eL.continuous.comp_continuousOn (continuousOn_reflectMultilinear hr hab hMr1_cont)
  have hMr_hasFD : ∀ q ∈ S, HasFDerivWithinAt (iteratedFDerivWithin ℝ r f S)
      (eL (iteratedFDerivWithin ℝ (r + 1) f S q)) S q := by
    intro q hq
    have hdiff : DifferentiableOn ℝ (iteratedFDerivWithin ℝ r f S) S :=
      hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hr) hS_ud
    have hfd := (hdiff q hq).hasFDerivWithinAt
    have heq : fderivWithin ℝ (iteratedFDerivWithin ℝ r f S) S q =
        eL (iteratedFDerivWithin ℝ (r + 1) f S q) := by
      rw [iteratedFDerivWithin_succ_eq_comp_left]
      simp [eL]
    rwa [heq] at hfd
  refine hasFDerivAt_glue_hyperplane hU_open a hg_cont hg'_cont ?_ ?_
  · intro p hp hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsum : HasFDerivAt
          (fun q => ∑ k : Fin (m + 1), hestenesWeight m k •
            (iteratedFDerivWithin ℝ r f S (reflectMap m a k q)).compContinuousLinearMap
              (fun _ => reflectCLM m k))
          (∑ k : Fin (m + 1), hestenesWeight m k •
            ((ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => reflectCLM m k)).comp
              ((eL (iteratedFDerivWithin ℝ (r + 1) f S (reflectMap m a k p))).comp
                (reflectCLM m k)))) p := by
        refine HasFDerivAt.fun_sum fun k _ => ?_
        have hm_open : reflectMap m a k p ∈ (univ : Set ℝ) ×ˢ Ioo a b :=
          reflectMap_mem_Ioo rfl hab k hp.2.1 hlt
        have hnhds : S ∈ 𝓝 (reflectMap m a k p) :=
          Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds hm_open)
            (fun q hq => ⟨mem_univ _, hq.2.1.le, hq.2.2.le⟩)
        have hMr_at : HasFDerivAt (iteratedFDerivWithin ℝ r f S)
            (eL (iteratedFDerivWithin ℝ (r + 1) f S (reflectMap m a k p))) (reflectMap m a k p) :=
          (hMr_hasFD _ (mem_of_mem_nhds hnhds)).hasFDerivAt hnhds
        have hcomp1 := hMr_at.comp p (hasFDerivAt_reflectMap m a k p)
        have hcomp2 := (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin r => reflectCLM m k)).hasFDerivAt.comp p hcomp1
        exact hcomp2.const_smul (hestenesWeight m k)
      have hev : reflectMultilinear m a (iteratedFDerivWithin ℝ r f S) =ᶠ[𝓝 p]
          fun q => ∑ k : Fin (m + 1), hestenesWeight m k •
            (iteratedFDerivWithin ℝ r f S (reflectMap m a k q)).compContinuousLinearMap
              (fun _ => reflectCLM m k) := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hlt] with q hq
        simp only [reflectMultilinear, not_le.mpr hq, ↓reduceIte, reflectMap]
      have hderiv_eq : (∑ k : Fin (m + 1), hestenesWeight m k •
            ((ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => reflectCLM m k)).comp
              ((eL (iteratedFDerivWithin ℝ (r + 1) f S (reflectMap m a k p))).comp
                (reflectCLM m k)))) =
          eL (reflectMultilinear m a (iteratedFDerivWithin ℝ (r + 1) f S) p) := by
        simp only [reflectMultilinear, not_le.mpr hlt, ↓reduceIte]
        refine ContinuousLinearMap.ext fun v => ContinuousMultilinearMap.ext fun w => ?_
        simp only [ContinuousLinearMap.comp_apply,
          ContinuousMultilinearMap.compContinuousLinearMapL_apply,
          ContinuousMultilinearMap.compContinuousLinearMap_apply,
          sum_apply, smul_apply,
          eL, continuousMultilinearCurryLeftEquiv_apply, reflectMap]
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 2
        ext i
        · refine Fin.cases rfl (fun _ => rfl) i
        · refine Fin.cases rfl (fun _ => rfl) i
      rw [← hderiv_eq]
      exact hsum.congr_of_eventuallyEq hev
    · have hm_open : p ∈ (univ : Set ℝ) ×ˢ Ioo a b := ⟨mem_univ _, hgt, hp.2.2⟩
      have hnhds : S ∈ 𝓝 p :=
        Filter.mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds hm_open)
          (fun q hq => ⟨mem_univ _, hq.2.1.le, hq.2.2.le⟩)
      have hMr_at := (hMr_hasFD p (mem_of_mem_nhds hnhds)).hasFDerivAt hnhds
      have hev : reflectMultilinear m a (iteratedFDerivWithin ℝ r f S) =ᶠ[𝓝 p]
          iteratedFDerivWithin ℝ r f S := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds hgt] with q hq
        simp only [reflectMultilinear, hq.le, ↓reduceIte]
      have hval : reflectMultilinear m a (iteratedFDerivWithin ℝ (r + 1) f S) p =
          iteratedFDerivWithin ℝ (r + 1) f S p := by
        simp only [reflectMultilinear, hgt.le, ↓reduceIte]
      rw [hval]
      exact hMr_at.congr_of_eventuallyEq hev
  · intro p hp hpa
    have hpS : p ∈ S := ⟨mem_univ _, hpa.ge, hp.2.2.le⟩
    have hsub : U ∩ {q : ℝ × ℝ | a ≤ q.2} ⊆ S := fun q hq => ⟨mem_univ _, hq.2, hq.1.2.2.le⟩
    have h1 := (hMr_hasFD p hpS).mono hsub
    have hval : reflectMultilinear m a (iteratedFDerivWithin ℝ (r + 1) f S) p =
        iteratedFDerivWithin ℝ (r + 1) f S p := by
      simp only [reflectMultilinear, hpa.ge, ↓reduceIte]
    rw [hval]
    exact h1.congr (fun q hq => by
        have hqa : a ≤ q.2 := hq.2
        simp only [reflectMultilinear, hqa, ↓reduceIte])
      (by simp only [reflectMultilinear, hpa.ge, ↓reduceIte])

/-- Main theorem for `reflectLeft`: `reflectLeft m a f` is `C^m` on `univ ×ˢ Ioo (a - δ) b`
and its `r`-th Fréchet derivative (`r ≤ m`) is `reflectMultilinear m a (iteratedFDerivWithin ℝ r f S)`! -/
theorem reflectLeft_contDiffOn_and_iteratedFDeriv {m : ℕ} {a b : ℝ} (hab : a < b)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ m f ((univ : Set ℝ) ×ˢ Icc a b)) :
    let δ := (b - a) / (2 * ((m : ℝ) + 1))
    let S : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc a b
    let U : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo (a - δ) b
    ContDiffOn ℝ m (reflectLeft m a f) U ∧
    ∀ r ≤ m, ∀ p ∈ U,
      iteratedFDeriv ℝ r (reflectLeft m a f) p =
        reflectMultilinear m a (iteratedFDerivWithin ℝ r f S) p := by
  intro δ S U
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  have hS_ud : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hab)
  have hderiv_eq : ∀ r ≤ m, ∀ p ∈ U,
      iteratedFDeriv ℝ r (reflectLeft m a f) p =
        reflectMultilinear m a (iteratedFDerivWithin ℝ r f S) p := by
    intro r
    induction r with
    | zero =>
      intro _ p _
      ext v
      simp only [iteratedFDeriv_zero_apply, reflectMultilinear, reflectLeft]
      split_ifs with h
      · simp [iteratedFDerivWithin_zero_apply]
      · simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDerivWithin_zero_apply]
    | succ r ih =>
      intro hr p hp
      have hfd_r : HasFDerivAt (reflectMultilinear m a (iteratedFDerivWithin ℝ r f S))
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => ℝ × ℝ) ℝ)
            (reflectMultilinear m a (iteratedFDerivWithin ℝ (r + 1) f S) p)) p :=
        hasFDerivAt_reflectMultilinear (by omega) hab hf p hp
      have hev : iteratedFDeriv ℝ r (reflectLeft m a f) =ᶠ[𝓝 p]
          reflectMultilinear m a (iteratedFDerivWithin ℝ r f S) := by
        filter_upwards [hU_open.mem_nhds hp] with q hq
        exact ih (by omega) q hq
      have hfd_it := hfd_r.congr_of_eventuallyEq hev
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfd_it.fderiv]
      simp
  have hcd : ContDiffOn ℝ m (reflectLeft m a f) U := by
    rw [show (m : WithTop ℕ∞) = ((m : ℕ∞) : WithTop ℕ∞) from rfl,
      contDiffOn_iff_continuousOn_differentiableOn hU_open.uniqueDiffOn]
    constructor
    · intro r hr
      have hr' : r ≤ m := by exact_mod_cast hr
      have hMr_cont : ContinuousOn (iteratedFDerivWithin ℝ r f S) S :=
        hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hr') hS_ud
      refine (continuousOn_reflectMultilinear hr' hab hMr_cont).congr fun p hp => ?_
      rw [iteratedFDerivWithin_of_isOpen r hU_open hp, hderiv_eq r hr' p hp]
    · intro r hr
      have hr' : r < m := by exact_mod_cast hr
      intro p hp
      have hfd_r := hasFDerivAt_reflectMultilinear hr' hab hf p hp
      have hev : iteratedFDerivWithin ℝ r (reflectLeft m a f) U =ᶠ[𝓝 p]
          reflectMultilinear m a (iteratedFDerivWithin ℝ r f S) := by
        filter_upwards [hU_open.mem_nhds hp] with q hq
        rw [iteratedFDerivWithin_of_isOpen r hU_open hq, hderiv_eq r hr'.le q hq]
      exact (hfd_r.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  exact ⟨hcd, hderiv_eq⟩

/-! ### Part 4: Two-sided smooth cutoff Hestenes extension `hestenesExt` -/

/-- Smooth 1D cutoff equal to `1` on `[a, b]` and `0` outside `(a - δ/2, b + δ/2)`. -/
def stripCutoff (a b δ y : ℝ) : ℝ :=
  Real.smoothTransition ((y - (a - δ / 2)) / (δ / 2)) *
    Real.smoothTransition (((b + δ / 2) - y) / (δ / 2))

lemma stripCutoff_smooth (a b δ : ℝ) : ContDiff ℝ ∞ (stripCutoff a b δ) := by
  unfold stripCutoff
  have h1 : ContDiff ℝ ∞ (fun y : ℝ => (y - (a - δ / 2)) / (δ / 2)) :=
    (contDiff_id.sub contDiff_const).div_const _
  have h2 : ContDiff ℝ ∞ (fun y : ℝ => ((b + δ / 2) - y) / (δ / 2)) :=
    (contDiff_const.sub contDiff_id).div_const _
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

lemma stripCutoff_eq_one {a b δ y : ℝ} (hδ : 0 < δ) (hy : y ∈ Icc a b) :
    stripCutoff a b δ y = 1 := by
  unfold stripCutoff
  have hδ2 : 0 < δ / 2 := by linarith
  have h1 : 1 ≤ (y - (a - δ / 2)) / (δ / 2) := by rw [one_le_div hδ2]; linarith [hy.1]
  have h2 : 1 ≤ ((b + δ / 2) - y) / (δ / 2) := by rw [one_le_div hδ2]; linarith [hy.2]
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

lemma stripCutoff_eq_zero {a b δ y : ℝ} (hδ : 0 < δ) (hy : y ≤ a - δ / 2 ∨ b + δ / 2 ≤ y) :
    stripCutoff a b δ y = 0 := by
  unfold stripCutoff
  have hδ2 : 0 < δ / 2 := by linarith
  rcases hy with h1 | h2
  · have : (y - (a - δ / 2)) / (δ / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ2.le
    rw [Real.smoothTransition.zero_of_nonpos this, zero_mul]
  · have : ((b + δ / 2) - y) / (δ / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ2.le
    rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]

/-- Two-sided Hestenes `C^m` extension of `f` from `univ ×ˢ Icc a b` to all of `ℝ²`,
linear in `f`, equal to `f` on `univ ×ˢ Icc a b`, and supported in `univ ×ˢ Ioo (a - η/2) (b + η/2)`. -/
def hestenesExt (m : ℕ) (a b η : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  stripCutoff a b η p.2 *
    reflectLeft m (-b) (fun q => reflectLeft m a f (q.1, -q.2)) (p.1, -p.2)

/-- Vertical flip linear equivalence `(x, y) ↦ (x, -y)`. -/
private def flipYCLM : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ)

private lemma flipYCLM_apply (p : ℝ × ℝ) : flipYCLM p = (p.1, -p.2) := by
  rfl

lemma hestenesExt_sub (m : ℕ) (a b η : ℝ) (f₁ f₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    hestenesExt m a b η (fun q => f₁ q - f₂ q) p =
      hestenesExt m a b η f₁ p - hestenesExt m a b η f₂ p := by
  have hrl : ∀ (a' : ℝ) (g₁ g₂ : ℝ × ℝ → ℝ) (q : ℝ × ℝ),
      reflectLeft m a' (fun z => g₁ z - g₂ z) q = reflectLeft m a' g₁ q - reflectLeft m a' g₂ q := by
    intro a' g₁ g₂ q
    simp only [reflectLeft]
    split_ifs
    · rfl
    · simp_rw [mul_sub, Finset.sum_sub_distrib]
  unfold hestenesExt
  have h1 : (fun q : ℝ × ℝ => reflectLeft m a (fun z => f₁ z - f₂ z) (q.1, -q.2)) =
      fun q => reflectLeft m a f₁ (q.1, -q.2) - reflectLeft m a f₂ (q.1, -q.2) :=
    funext fun q => hrl a f₁ f₂ (q.1, -q.2)
  rw [h1, hrl (-b), mul_sub]

lemma hestenesExt_eq_on {m : ℕ} {a b η : ℝ} (hη : 0 < η) (f : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p.2 ∈ Icc a b) :
    hestenesExt m a b η f p = f p := by
  unfold hestenesExt
  rw [stripCutoff_eq_one hη hp, one_mul]
  have h1 : -b ≤ -p.2 := by linarith [hp.2]
  simp only [reflectLeft, h1, ↓reduceIte, neg_neg, hp.1]

lemma hestenesExt_eq_zero {m : ℕ} {a b η : ℝ} (hη : 0 < η) (f : ℝ × ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p.2 ≤ a - η / 2 ∨ b + η / 2 ≤ p.2) :
    hestenesExt m a b η f p = 0 := by
  unfold hestenesExt
  rw [stripCutoff_eq_zero hη hp, zero_mul]

/-- **Main Hestenes Extension Theorem**: for `a < b` and `0 < η ≤ (b - a) / (4 * (m + 1))`,
there is a constant `K_m ≥ 1` (depending only on `m, a, b, η`) such that for every
`f : ℝ × ℝ → ℝ` with `ContDiffOn ℝ m f (univ ×ˢ Icc a b)`:
1. `ContDiff ℝ m (hestenesExt m a b η f)` globally on `ℝ²`;
2. **Pointwise in `x`**: for any `x : ℝ` and `B ≥ 0`, if
   `∀ j ≤ m, ∀ y ∈ Icc a b, ‖iteratedFDerivWithin ℝ j f (univ ×ˢ Icc a b) (x, y)‖ ≤ B`, then
   `∀ j ≤ m, ∀ y : ℝ, ‖iteratedFDeriv ℝ j (hestenesExt m a b η f) (x, y)‖ ≤ K_m * B`! -/
theorem hestenesExt_contDiff_and_pointwise_bound (m : ℕ) {a b η : ℝ} (hab : a < b)
    (hη_pos : 0 < η) (hη_le : η ≤ (b - a) / (4 * ((m : ℝ) + 1))) :
    ∃ Km : ℝ, 1 ≤ Km ∧ ∀ (f : ℝ × ℝ → ℝ),
      ContDiffOn ℝ m f ((univ : Set ℝ) ×ˢ Icc a b) →
      ContDiff ℝ m (hestenesExt m a b η f) ∧
      ∀ (x B : ℝ), 0 ≤ B →
        (∀ j ≤ m, ∀ y ∈ Icc a b,
          ‖iteratedFDerivWithin ℝ j f ((univ : Set ℝ) ×ˢ Icc a b) (x, y)‖ ≤ B) →
        ∀ j ≤ m, ∀ y : ℝ,
          ‖iteratedFDeriv ℝ j (hestenesExt m a b η f) (x, y)‖ ≤ Km * B := by
  have hχ_bd : ∀ j : ℕ, ∃ Mχ ≥ (0 : ℝ), ∀ y : ℝ,
      ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => stripCutoff a b η p.2) (0, y)‖ ≤ Mχ := by
    intro j
    have hsm : ContDiff ℝ ∞ (fun p : ℝ × ℝ => stripCutoff a b η p.2) :=
      (stripCutoff_smooth a b η).comp contDiff_snd
    have hcont : Continuous (fun y : ℝ =>
        ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => stripCutoff a b η p.2) (0, y)‖) :=
      ((hsm.continuous_iteratedFDeriv (by simp : (j : WithTop ℕ∞) ≤ ∞)).comp
        (continuous_const.prodMk continuous_id)).norm
    obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by linarith : a - η ≤ b + η)) hcont.continuousOn
    refine ⟨max 0 ‖iteratedFDeriv ℝ j (fun p : ℝ × ℝ => stripCutoff a b η p.2) (0, y₀)‖,
      le_max_left _ _, fun y => ?_⟩
    by_cases hy : y ∈ Icc (a - η) (b + η)
    · exact (hy₀ hy).trans (le_max_right _ _)
    · have hev : (fun p : ℝ × ℝ => stripCutoff a b η p.2) =ᶠ[𝓝 (0, y)] 0 := by
        simp only [mem_Icc, not_and_or, not_le] at hy
        rcases hy with hlt | hgt
        · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
            (show ((0 : ℝ), y).2 < a - η / 2 by simp; linarith)] with q hq
          exact stripCutoff_eq_zero hη_pos (Or.inl hq.le)
        · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
            (show b + η / 2 < ((0 : ℝ), y).2 by simp; linarith)] with q hq
          exact stripCutoff_eq_zero hη_pos (Or.inr hq.le)
      rw [eventuallyEq_iteratedFDeriv_eq hev j, iteratedFDeriv_zero_fun_aux, norm_zero]
      exact le_max_left _ _
  choose Mχ hMχ_nn hMχ using hχ_bd
  have hχ_all : ∀ j (p : ℝ × ℝ),
      ‖iteratedFDeriv ℝ j (fun q : ℝ × ℝ => stripCutoff a b η q.2) p‖ ≤ Mχ j := fun j p => by
    have hshift : (fun q : ℝ × ℝ => stripCutoff a b η q.2) =
        fun q => (fun z : ℝ × ℝ => stripCutoff a b η z.2) (q + (-p.1, 0)) := by
      funext q; simp
    have hcomp := iteratedFDeriv_comp_add_right (𝕜 := ℝ)
      (f := fun z : ℝ × ℝ => stripCutoff a b η z.2) j (-p.1, 0) p
    rw [← hshift] at hcomp
    rw [hcomp]
    have h0 : p + (-p.1, 0) = (0, p.2) := by ext <;> simp
    rw [h0]
    exact hMχ j p.2
  let Wm : ℝ := max 1 (∑ k : Fin (m + 1), |hestenesWeight m k| * ((m : ℝ) + 1) ^ m)
  have hWm_ge : 1 ≤ Wm := le_max_left _ _
  let Km : ℝ := max 1 (∑ j ∈ Finset.range (m + 1),
    ∑ s ∈ Finset.range (j + 1), (j.choose s : ℝ) * Mχ s * (Wm * Wm))
  refine ⟨Km, le_max_left _ _, fun f hf => ?_⟩
  let δ₁ := (b - a) / (2 * ((m : ℝ) + 1))
  have hη_δ₁ : 2 * η ≤ δ₁ := by
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : (b - a) / (2 * ((m : ℝ) + 1)) = 2 * ((b - a) / (4 * ((m : ℝ) + 1))) := by
      field_simp [hpos.ne']; ring
    dsimp only [δ₁]; linarith [hη_le]
  obtain ⟨hg₁_cd, hg₁_it⟩ := reflectLeft_contDiffOn_and_iteratedFDeriv hab hf
  have hg₁_Icc : ContDiffOn ℝ m (reflectLeft m a f) ((univ : Set ℝ) ×ˢ Icc (a - η) b) := by
    intro p hp
    by_cases hpb : p.2 < b
    · have hpU : p ∈ (univ : Set ℝ) ×ˢ Ioo (a - δ₁) b := ⟨mem_univ _, by linarith [hp.2.1], hpb⟩
      exact ((hg₁_cd p hpU).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hpU)).contDiffWithinAt
    · have hp_eq : p.2 = b := le_antisymm hp.2.2 (not_lt.mp hpb)
      have hpS : p ∈ (univ : Set ℝ) ×ˢ Icc a b := ⟨mem_univ _, by linarith, hp.2.2⟩
      have hnhds : (univ : Set ℝ) ×ˢ Icc a b ∈ 𝓝[(univ : Set ℝ) ×ˢ Icc (a - η) b] p := by
        rw [mem_nhdsWithin]
        refine ⟨(univ : Set ℝ) ×ˢ Ioi a, isOpen_univ.prod isOpen_Ioi,
          ⟨mem_univ _, show a < p.2 by linarith⟩, ?_⟩
        intro q hq
        exact ⟨mem_univ _, le_of_lt hq.1.2, hq.2.2.2⟩
      have hev : reflectLeft m a f =ᶠ[𝓝[(univ : Set ℝ) ×ˢ Icc (a - η) b] p] f := by
        filter_upwards [hnhds] with q hq
        simp only [reflectLeft, hq.2.1, ↓reduceIte]
      exact ((hf p hpS).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hev
        (by simp only [reflectLeft, show a ≤ p.2 by linarith, ↓reduceIte])
  have hg₁_Icc_it : ∀ r ≤ m, ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (a - η) b,
      iteratedFDerivWithin ℝ r (reflectLeft m a f) ((univ : Set ℝ) ×ˢ Icc (a - η) b) p =
        reflectMultilinear m a (iteratedFDerivWithin ℝ r f ((univ : Set ℝ) ×ˢ Icc a b)) p := by
    intro r hr p hp
    have hUD : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (a - η) b) :=
      uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith))
    by_cases hpb : p.2 < b
    · have hpU : p ∈ (univ : Set ℝ) ×ˢ Ioo (a - δ₁) b := ⟨mem_univ _, by linarith [hp.2.1], hpb⟩
      have hcdAt : ContDiffAt ℝ r (reflectLeft m a f) p :=
        ((hg₁_cd p hpU).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hpU)).of_le (by exact_mod_cast hr)
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hUD hcdAt hp, hg₁_it r hr p hpU]
    · have hp_eq : p.2 = b := le_antisymm hp.2.2 (not_lt.mp hpb)
      have hset_eq : ((univ : Set ℝ) ×ˢ Icc (a - η) b : Set (ℝ × ℝ)) =ᶠ[𝓝 p] (univ : Set ℝ) ×ˢ Icc a b := by
        rw [Filter.eventuallyEqSet_iff]
        have hopen : (univ : Set ℝ) ×ˢ Ioi a ∈ 𝓝 p :=
          (isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, show a < p.2 by linarith⟩
        filter_upwards [hopen] with q hq
        exact ⟨fun h => ⟨mem_univ _, le_of_lt hq.2, h.2.2⟩,
          fun h => ⟨mem_univ _, by linarith [h.2.1], h.2.2⟩⟩
      have hfun_eq : reflectLeft m a f =ᶠ[𝓝 p] f := by
        filter_upwards [(isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, show a < p.2 by linarith⟩] with q hq
        have haq : a ≤ q.2 := le_of_lt hq.2
        simp only [reflectLeft, haq, ↓reduceIte]
      rw [iteratedFDerivWithin_congr_set hset_eq r]
      have h1 : reflectLeft m a f =ᶠ[𝓝[(univ : Set ℝ) ×ˢ Icc a b] p] f :=
        hfun_eq.filter_mono nhdsWithin_le_nhds
      rw [Filter.EventuallyEq.iteratedFDerivWithin_eq h1 hfun_eq.self_of_nhds r]
      simp only [reflectMultilinear, show a ≤ p.2 by linarith, ↓reduceIte]
  let f₂ : ℝ × ℝ → ℝ := fun q => reflectLeft m a f (flipYCLM q)
  have hf₂_cd : ContDiffOn ℝ m f₂ ((univ : Set ℝ) ×ˢ Icc (-b) (-a + η)) := by
    refine hg₁_Icc.comp flipYCLM.contDiff.contDiffOn fun q hq => ?_
    exact ⟨mem_univ _, by simp [flipYCLM_apply]; linarith [hq.2.2], by simp [flipYCLM_apply]; linarith [hq.2.1]⟩
  have hlt2 : -b < -a + η := by linarith
  let δ₂ := ((-a + η) - (-b)) / (2 * ((m : ℝ) + 1))
  have hη_δ₂ : 2 * η ≤ δ₂ := by
    have h1 : δ₁ ≤ δ₂ := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  obtain ⟨hg₂_cd, hg₂_it⟩ := reflectLeft_contDiffOn_and_iteratedFDeriv hlt2 hf₂_cd
  let g : ℝ × ℝ → ℝ := fun p => reflectLeft m (-b) f₂ (flipYCLM p)
  let V : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo (a - η) (b + δ₂)
  have hV_open : IsOpen V := isOpen_univ.prod isOpen_Ioo
  have hg_cd : ContDiffOn ℝ m g V := by
    refine hg₂_cd.comp flipYCLM.contDiff.contDiffOn fun p hp => ?_
    have hp2 : p.2 < b + δ₂ := hp.2.2
    have hδ₂_eq : δ₂ = (-a + η + b) / (2 * ((m : ℝ) + 1)) := by dsimp only [δ₂]; ring
    exact ⟨mem_univ _, by simp [flipYCLM_apply]; linarith only [hp2, hδ₂_eq],
      by simp [flipYCLM_apply]; linarith [hp.2.1]⟩
  have hExt_cd : ContDiff ℝ m (hestenesExt m a b η f) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hpV : p.2 ∈ Ioo (a - η) (b + η)
    · have hpV' : p ∈ V := ⟨mem_univ _, hpV.1, by linarith [hpV.2]⟩
      have hχ_at : ContDiffAt ℝ m (fun q : ℝ × ℝ => stripCutoff a b η q.2) p :=
        ((stripCutoff_smooth a b η).comp contDiff_snd).contDiffAt.of_le (by simp)
      have hg_at : ContDiffAt ℝ m g p := (hg_cd p hpV').contDiffAt (hV_open.mem_nhds hpV')
      exact hχ_at.mul hg_at
    · simp only [mem_Ioo, not_and_or, not_lt] at hpV
      have hev : hestenesExt m a b η f =ᶠ[𝓝 p] 0 := by
        rcases hpV with hle | hge
        · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
            (show p.2 < a - η / 2 by linarith)] with q hq
          exact hestenesExt_eq_zero hη_pos f (Or.inl hq.le)
        · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
            (show b + η / 2 < p.2 by linarith)] with q hq
          exact hestenesExt_eq_zero hη_pos f (Or.inr hq.le)
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨hExt_cd, fun x B hB hf_bd j hj y => ?_⟩
  by_cases hy : y ∈ Ioo (a - η) (b + η)
  · have hrm_norm : ∀ {r : ℕ} {a' : ℝ}
        {M : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ × ℝ) ℝ}
        (hr : r ≤ m) (C' : ℝ) (hC' : 0 ≤ C') (q : ℝ × ℝ)
        (_ : a' ≤ q.2 → ‖M q‖ ≤ C')
        (_ : q.2 < a' → ∀ k : Fin (m + 1), ‖M (reflectMap m a' k q)‖ ≤ C'),
        ‖reflectMultilinear m a' M q‖ ≤ Wm * C' := by
      intro r a' M hr C' hC' q hpos hneg
      unfold reflectMultilinear
      split_ifs with h
      · calc ‖M q‖ ≤ 1 * C' := by rw [one_mul]; exact hpos h
          _ ≤ Wm * C' := mul_le_mul_of_nonneg_right hWm_ge hC'
      · push Not at h
        calc ‖∑ k : Fin (m + 1), hestenesWeight m k •
                (M (q.1, a' + (k.1 + 1 : ℝ) * (a' - q.2))).compContinuousLinearMap (fun _ => reflectCLM m k)‖
            ≤ ∑ k : Fin (m + 1), ‖hestenesWeight m k •
                (M (reflectMap m a' k q)).compContinuousLinearMap (fun _ => reflectCLM m k)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ k : Fin (m + 1), |hestenesWeight m k| * (((m : ℝ) + 1) ^ m * C') := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have hcomp := (M (reflectMap m a' k q)).norm_compContinuousLinearMap_le (fun _ => reflectCLM m k)
              have hprod : ∏ _i : Fin r, ‖reflectCLM m k‖ ≤ ((m : ℝ) + 1) ^ m := by
                have h1 := prod_le_pow_aux (Finset.univ : Finset (Fin r))
                  (f := fun _ => ‖reflectCLM m k‖) (C := (m : ℝ) + 1)
                  (fun _ _ => norm_nonneg _) (fun _ _ => norm_reflectCLM_le m k)
                simp only [Finset.card_univ, Fintype.card_fin] at h1
                exact h1.trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hr)
              calc ‖(M (reflectMap m a' k q)).compContinuousLinearMap (fun _ => reflectCLM m k)‖
                  ≤ ‖M (reflectMap m a' k q)‖ * ∏ _i : Fin r, ‖reflectCLM m k‖ := hcomp
                _ ≤ C' * ((m : ℝ) + 1) ^ m := mul_le_mul (hneg h k) hprod (by positivity) hC'
                _ = ((m : ℝ) + 1) ^ m * C' := mul_comm _ _
          _ = (∑ k : Fin (m + 1), |hestenesWeight m k| * ((m : ℝ) + 1) ^ m) * C' := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          _ ≤ Wm * C' := mul_le_mul_of_nonneg_right (le_max_right _ _) hC'
    have hg₁_bd : ∀ r ≤ m, ∀ z ∈ Icc (a - η) b,
        ‖iteratedFDerivWithin ℝ r (reflectLeft m a f) ((univ : Set ℝ) ×ˢ Icc (a - η) b) (x, z)‖ ≤ Wm * B := by
      intro r hr z hz
      rw [hg₁_Icc_it r hr (x, z) ⟨mem_univ _, hz⟩]
      refine hrm_norm hr B hB (x, z) (fun h => hf_bd r hr z ⟨h, hz.2⟩) (fun h k => ?_)
      have hm := reflectMap_mem_Icc (b := b) rfl hab k (by linarith [hz.1]) h.le
      exact hf_bd r hr (reflectMap m a k (x, z)).2 hm.2
    have hflip_norm : ‖(flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      simp [flipYCLM_apply, Prod.norm_def]
    have hf₂_bd : ∀ r ≤ m, ∀ z ∈ Icc (-b) (-a + η),
        ‖iteratedFDerivWithin ℝ r f₂ ((univ : Set ℝ) ×ˢ Icc (-b) (-a + η)) (x, z)‖ ≤ Wm * B := by
      intro r hr z hz
      let S₁ : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Icc (a - η) b
      have hpre : (flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ⁻¹' S₁ = (univ : Set ℝ) ×ˢ Icc (-b) (-a + η) := by
        ext q
        simp only [mem_preimage, S₁, mem_prod, mem_univ, true_and, mem_Icc,
          ContinuousLinearEquiv.coe_coe, flipYCLM_apply]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hUD_S₁ : UniqueDiffOn ℝ S₁ := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc (by linarith))
      have hUD_pre : UniqueDiffOn ℝ ((flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ⁻¹' S₁) := by
        rw [hpre]; exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hlt2)
      have hcomp := flipYCLM.toContinuousLinearMap.iteratedFDerivWithin_comp_right
        hg₁_Icc hUD_S₁ hUD_pre (x := (x, z))
        (by simp [flipYCLM_apply]; constructor <;> linarith [hz.1, hz.2])
        (by exact_mod_cast hr)
      rw [hpre] at hcomp
      change ‖iteratedFDerivWithin ℝ r (reflectLeft m a f ∘ (flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) _ (x, z)‖ ≤ _
      rw [hcomp]
      have hle := (iteratedFDerivWithin ℝ r (reflectLeft m a f) S₁ (x, -z)).norm_compContinuousLinearMap_le
        (fun _ => (flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
      have hprod : ∏ _i : Fin r, ‖(flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ 1 := by
        simpa using prod_le_pow_aux (Finset.univ : Finset (Fin r))
          (f := fun _ => ‖(flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖) (C := 1)
          (fun _ _ => norm_nonneg _) (fun _ _ => hflip_norm)
      calc _ ≤ ‖iteratedFDerivWithin ℝ r (reflectLeft m a f) S₁ (x, -z)‖ * 1 :=
            hle.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
        _ = ‖iteratedFDerivWithin ℝ r (reflectLeft m a f) S₁ (x, -z)‖ := mul_one _
        _ ≤ Wm * B := hg₁_bd r hr (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hg_bd : ∀ r ≤ m, ‖iteratedFDeriv ℝ r g (x, y)‖ ≤ Wm * Wm * B := by
      intro r hr
      let U₂ : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ioo (-b - δ₂) (-a + η)
      have hU₂_open : IsOpen U₂ := isOpen_univ.prod isOpen_Ioo
      have hpreV : (flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ⁻¹' U₂ = V := by
        ext q
        simp only [mem_preimage, U₂, V, mem_prod, mem_univ, true_and, mem_Ioo,
          ContinuousLinearEquiv.coe_coe, flipYCLM_apply]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hpU₂ : flipYCLM (x, y) ∈ U₂ :=
        ⟨mem_univ _, by simp [flipYCLM_apply]; linarith [hy.2], by simp [flipYCLM_apply]; linarith [hy.1]⟩
      have hpV : (x, y) ∈ V := ⟨mem_univ _, hy.1, by linarith [hy.2]⟩
      have hUD_preV : UniqueDiffOn ℝ ((flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ⁻¹' U₂) := by
        rw [hpreV]; exact hV_open.uniqueDiffOn
      rw [← iteratedFDerivWithin_of_isOpen r hV_open hpV]
      have hcompW := flipYCLM.toContinuousLinearMap.iteratedFDerivWithin_comp_right
        hg₂_cd hU₂_open.uniqueDiffOn hUD_preV (x := (x, y)) hpU₂ (by exact_mod_cast hr)
      rw [hpreV] at hcompW
      change ‖iteratedFDerivWithin ℝ r (reflectLeft m (-b) f₂ ∘ (flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) V (x, y)‖ ≤ _
      rw [hcompW]
      have hopen2 : IsOpen ((univ : Set ℝ) ×ˢ Ioo (-b - ((-a + η) - (-b)) / (2 * ((m : ℝ) + 1))) (-a + η)) :=
        hU₂_open
      rw [show (↑flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (x, y) = flipYCLM (x, y) from rfl,
        iteratedFDerivWithin_of_isOpen r hopen2 hpU₂, hg₂_it r hr _ hpU₂]
      have hle := (reflectMultilinear m (-b) (iteratedFDerivWithin ℝ r f₂ ((univ : Set ℝ) ×ˢ Icc (-b) (-a + η)))
        (x, -y)).norm_compContinuousLinearMap_le (fun _ => (flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
      have hprod : ∏ _i : Fin r, ‖(flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ 1 := by
        simpa using prod_le_pow_aux (Finset.univ : Finset (Fin r))
          (f := fun _ => ‖(flipYCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖) (C := 1)
          (fun _ _ => norm_nonneg _) (fun _ _ => hflip_norm)
      have hrm := hrm_norm (a' := -b) hr (Wm * B) (by positivity) (x, -y)
        (fun h => hf₂_bd r hr (-y) ⟨h, by linarith [hy.1]⟩)
        (fun h k => by
          have hm := reflectMap_mem_Icc (a := -b) (b := -a + η) rfl hlt2 k (by linarith [hy.2]) h.le
          exact hf₂_bd r hr (reflectMap m (-b) k (x, -y)).2 hm.2)
      calc _ ≤ ‖reflectMultilinear m (-b) (iteratedFDerivWithin ℝ r f₂ ((univ : Set ℝ) ×ˢ Icc (-b) (-a + η))) (x, -y)‖ * 1 :=
            hle.trans (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))
        _ = ‖reflectMultilinear m (-b) (iteratedFDerivWithin ℝ r f₂ ((univ : Set ℝ) ×ˢ Icc (-b) (-a + η))) (x, -y)‖ := mul_one _
        _ ≤ Wm * (Wm * B) := hrm
        _ = Wm * Wm * B := by ring
    -- Localize `g` smoothly near `y` inside `V` via `ε_y := min (y - (a - η)) ((b + η) - y) / 4 > 0`
    let εy : ℝ := min (y - (a - η)) ((b + η) - y) / 4
    have hεy_pos : 0 < εy := by
      dsimp only [εy]
      have h1 : 0 < y - (a - η) := by linarith [hy.1]
      have h2 : 0 < (b + η) - y := by linarith [hy.2]
      have := lt_min h1 h2
      linarith
    have hεy_lo : a - η < y - 2 * εy := by
      have : εy ≤ (y - (a - η)) / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith
    have hεy_hi : y + 2 * εy < b + η := by
      have : εy ≤ ((b + η) - y) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith
    let χ₂ : ℝ × ℝ → ℝ := fun q => stripCutoff (y - εy) (y + εy) (2 * εy) q.2
    have hχ₂_sm : ContDiff ℝ ∞ χ₂ := (stripCutoff_smooth (y - εy) (y + εy) (2 * εy)).comp contDiff_snd
    let g_loc : ℝ × ℝ → ℝ := fun q => χ₂ q * g q
    have hg_loc_cd : ContDiff ℝ m g_loc := by
      rw [contDiff_iff_contDiffAt]
      intro q
      by_cases hq : q.2 ∈ Ioo (a - η) (b + η)
      · have hqV : q ∈ V := ⟨mem_univ _, hq.1, by linarith [hq.2]⟩
        exact (hχ₂_sm.contDiffAt.of_le (by simp)).mul ((hg_cd q hqV).contDiffAt (hV_open.mem_nhds hqV))
      · simp only [mem_Ioo, not_and_or, not_lt] at hq
        have hev : g_loc =ᶠ[𝓝 q] 0 := by
          rcases hq with hle | hge
          · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
              (show q.2 < (y - εy) - (2 * εy) / 2 by linarith)] with z hz
            have h0 := stripCutoff_eq_zero (a := y - εy) (b := y + εy) (δ := 2 * εy)
              (by linarith) (Or.inl hz.le)
            show χ₂ z * g z = 0
            dsimp only [χ₂]; rw [h0, zero_mul]
          · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
              (show (y + εy) + (2 * εy) / 2 < q.2 by linarith)] with z hz
            have h0 := stripCutoff_eq_zero (a := y - εy) (b := y + εy) (δ := 2 * εy)
              (by linarith) (Or.inr hz.le)
            show χ₂ z * g z = 0
            dsimp only [χ₂]; rw [h0, zero_mul]
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hg_loc_eq : g_loc =ᶠ[𝓝 (x, y)] g := by
      filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds
        (show (x, y) ∈ (univ : Set ℝ) ×ˢ Ioo (y - εy) (y + εy) from ⟨mem_univ _, by linarith, by linarith⟩)] with q hq
      have h1 := stripCutoff_eq_one (a := y - εy) (b := y + εy) (δ := 2 * εy)
        (by linarith) ⟨hq.2.1.le, hq.2.2.le⟩
      show χ₂ q * g q = g q
      dsimp only [χ₂]; rw [h1, one_mul]
    have hExt_eq : hestenesExt m a b η f =ᶠ[𝓝 (x, y)] fun q => stripCutoff a b η q.2 * g_loc q := by
      filter_upwards [hg_loc_eq] with q hq
      show stripCutoff a b η q.2 * g q = stripCutoff a b η q.2 * g_loc q
      rw [hq]
    rw [eventuallyEq_iteratedFDeriv_eq hExt_eq j]
    have hleib := norm_iteratedFDeriv_mul_le
      (((stripCutoff_smooth a b η).comp contDiff_snd).of_le (by simp : (m : WithTop ℕ∞) ≤ ∞))
      hg_loc_cd (x, y) (by exact_mod_cast hj)
    have hsum_le : ∑ s ∈ Finset.range (j + 1),
        (j.choose s : ℝ) * ‖iteratedFDeriv ℝ s (fun q : ℝ × ℝ => stripCutoff a b η q.2) (x, y)‖ *
          ‖iteratedFDeriv ℝ (j - s) g_loc (x, y)‖ ≤ Km * B := by
      calc ∑ s ∈ Finset.range (j + 1),
            (j.choose s : ℝ) * ‖iteratedFDeriv ℝ s (fun q : ℝ × ℝ => stripCutoff a b η q.2) (x, y)‖ *
              ‖iteratedFDeriv ℝ (j - s) g_loc (x, y)‖
          ≤ ∑ s ∈ Finset.range (j + 1), (j.choose s : ℝ) * Mχ s * (Wm * Wm * B) := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [eventuallyEq_iteratedFDeriv_eq hg_loc_eq (j - s)]
            have h1 := hχ_all s (x, y)
            have h2 := hg_bd (j - s) (by omega)
            have hc : 0 ≤ (j.choose s : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 (norm_nonneg _)
              (mul_nonneg hc (hMχ_nn s))
        _ = (∑ s ∈ Finset.range (j + 1), (j.choose s : ℝ) * Mχ s * (Wm * Wm)) * B := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
        _ ≤ Km * B := by
            apply mul_le_mul_of_nonneg_right _ hB
            refine le_trans ?_ (le_max_right _ _)
            exact Finset.single_le_sum
              (f := fun k => ∑ s ∈ Finset.range (k + 1), (k.choose s : ℝ) * Mχ s * (Wm * Wm))
              (fun k _ => Finset.sum_nonneg fun s _ => by have := hMχ_nn s; positivity)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact hleib.trans hsum_le
  · simp only [mem_Ioo, not_and_or, not_lt] at hy
    have hev : hestenesExt m a b η f =ᶠ[𝓝 (x, y)] 0 := by
      rcases hy with hle | hge
      · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
          (show ((x, y) : ℝ × ℝ).2 < a - η / 2 by simp; linarith)] with q hq
        exact hestenesExt_eq_zero hη_pos f (Or.inl hq.le)
      · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
          (show b + η / 2 < ((x, y) : ℝ × ℝ).2 by simp; linarith)] with q hq
        exact hestenesExt_eq_zero hη_pos f (Or.inr hq.le)
    rw [eventuallyEq_iteratedFDeriv_eq hev j, iteratedFDeriv_zero_fun_aux, norm_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hB

end SQG.FinishAux
