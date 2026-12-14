/-
Topological and convergence properties of `dataSet P` and `sumData`:
- `sumData_tendsto`
- `dataSet_seq_compact`
- `continuousOn_of_dataTendsto`
-/
import Sqg.Choice.Periodize
import Sqg.Skeleton.DataCompact

open Real Set Filter Topology
open scoped ContDiff

noncomputable section

namespace SQG

namespace ChoiceAux

/-! ### `sumData_tendsto` -/

lemma sumData_iteratedFDeriv {P : DataParams} (hP : P.Valid) {x : DataSpace} (hx : x ∈ dataSet P)
    (k : ℕ) (z : ℝ × ℝ) :
    iteratedFDeriv ℝ k (sumData x) z = ∑' j, (x j).1 • iteratedFDeriv ℝ k (x j).2 z := by
  have hfam := dataSet_stripFamily P hP hx
  choose b hb hbd using hfam.summable
  have hf : ∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => (x j).1 * (x j).2 y) :=
    fun j => contDiff_const.mul (hfam.smooth j)
  have hv : ∀ m : ℕ, (m : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (b m) := fun m _ => hb m
  have h'f : ∀ (m : ℕ) (j : ℕ) (y : ℝ × ℝ), (m : ℕ∞) ≤ (⊤ : ℕ∞) →
      ‖iteratedFDeriv ℝ m (fun y => (x j).1 * (x j).2 y) y‖ ≤ b m j := by
    intro m j y _
    have hc : ContDiffAt ℝ m (x j).2 y := (hfam.smooth j).contDiffAt.of_le (mod_cast le_top)
    have hmul : (fun y => (x j).1 * (x j).2 y) = fun y => (x j).1 • (x j).2 y := rfl
    rw [hmul, iteratedFDeriv_const_smul_apply' (a := (x j).1) hc, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hfam.a_pos j)]
    exact hbd m j y
  have h1 := iteratedFDeriv_tsum_apply hf hv h'f (k := k) le_top z
  refine h1.trans (tsum_congr fun j => ?_)
  have hc : ContDiffAt ℝ k (x j).2 z := (hfam.smooth j).contDiffAt.of_le (mod_cast le_top)
  exact iteratedFDeriv_const_smul_apply' (a := (x j).1) hc

theorem sumData_tendsto_proof {P : DataParams} (hP : P.Valid) {xn : ℕ → DataSpace} {x : DataSpace}
    (hs : SeqIn P xn x) : SmoothTendsto (fun n => sumData (xn n)) (sumData x) := by
  intro k ε hε
  have hsum : Summable (fun j => P.aHi j * P.bnd j k) := hP.summable k
  have htail_lim : Tendsto (fun J : ℕ => ∑' j : ((Finset.range J : Set ℕ)ᶜ : Set ℕ), P.aHi j * P.bnd j k)
      atTop (𝓝 0) := by
    have h := tendsto_tsum_compl_atTop_zero (fun j => P.aHi j * P.bnd j k)
    have hcomp : Tendsto (fun J : ℕ => Finset.range J) atTop atTop :=
      tendsto_atTop_atTop.2 fun s => ⟨s.sup id + 1, fun J hJ a ha =>
        Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) ha) hJ)⟩
    exact h.comp hcomp
  obtain ⟨J0, hJ0⟩ := Metric.tendsto_atTop.1 htail_lim (ε / 4) (by positivity)
  set J : ℕ := max J0 1
  have hJ1 : 1 ≤ J := le_max_right _ _
  have hJtail : ∑' j : ((Finset.range J : Set ℕ)ᶜ : Set ℕ), P.aHi j * P.bnd j k ≤ ε / 4 := by
    have h1 := hJ0 J (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans h1.le
  have hterm_bd : ∀ y ∈ dataSet P, ∀ j, 1 ≤ j → ∀ z,
      ‖(y j).1 • iteratedFDeriv ℝ k (y j).2 z‖ ≤ P.aHi j * P.bnd j k := by
    intro y hy j hj z
    obtain ⟨ha1, ha2, hsh⟩ := hy.2 j hj
    have ha0 : 0 ≤ (y j).1 := (hP.aLo_pos j hj).le.trans ha1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    exact mul_le_mul ha2 (hsh.bound k z) (norm_nonneg _) (ha0.trans ha2)
  have hterm_sum : ∀ y ∈ dataSet P, ∀ z,
      Summable (fun j => (y j).1 • iteratedFDeriv ℝ k (y j).2 z) := by
    intro y hy z
    refine Summable.of_norm_bounded_eventually (g := fun j => P.aHi j * P.bnd j k) hsum ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 1] with j hj
    exact hterm_bd y hy j hj z
  have hfin : ∀ j : ℕ, ∃ Nj, ∀ n ≥ Nj, ∀ z,
      ‖(xn n j).1 • iteratedFDeriv ℝ k (xn n j).2 z - (x j).1 • iteratedFDeriv ℝ k (x j).2 z‖ ≤
        ε / (2 * J) := by
    intro j
    have hfam := dataSet_stripFamily P hP hs.lim
    obtain ⟨Bj, hBj⟩ := periodic2_iteratedFDeriv_bound (hfam.smooth j) (hfam.periodic j) k
    have hBj0 : 0 ≤ Bj := (norm_nonneg _).trans (hBj 0)
    have hJpos : (0 : ℝ) < J := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hJ1)
    have hη : 0 < ε / (4 * J * (Bj + 1)) := by positivity
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hs.tendsto j).1 _ hη
    have hη2 : 0 < ε / (4 * J * (|(x j).1| + 1)) := by positivity
    obtain ⟨N2, hN2⟩ := (hs.tendsto j).2 k _ hη2
    obtain ⟨N3, hN3⟩ := Metric.tendsto_atTop.1 (hs.tendsto j).1 1 one_pos
    refine ⟨max N1 (max N2 N3), fun n hn z => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn3 : N3 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have ha_bd : |(xn n j).1| ≤ |(x j).1| + 1 := by
      have h3 := hN3 n hn3
      rw [Real.dist_eq] at h3
      have := abs_sub_abs_le_abs_sub (xn n j).1 (x j).1
      linarith
    have e : (xn n j).1 • iteratedFDeriv ℝ k (xn n j).2 z - (x j).1 • iteratedFDeriv ℝ k (x j).2 z =
        (xn n j).1 • (iteratedFDeriv ℝ k (xn n j).2 z - iteratedFDeriv ℝ k (x j).2 z) +
        ((xn n j).1 - (x j).1) • iteratedFDeriv ℝ k (x j).2 z := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have t1 : |(xn n j).1| * ‖iteratedFDeriv ℝ k (xn n j).2 z - iteratedFDeriv ℝ k (x j).2 z‖ ≤
        ε / (4 * J) := by
      calc |(xn n j).1| * ‖iteratedFDeriv ℝ k (xn n j).2 z - iteratedFDeriv ℝ k (x j).2 z‖
          ≤ (|(x j).1| + 1) * (ε / (4 * J * (|(x j).1| + 1))) :=
            mul_le_mul ha_bd (hN2 n hn2 z) (norm_nonneg _) (by positivity)
        _ = ε / (4 * J) := by field_simp
    have t2 : |(xn n j).1 - (x j).1| * ‖iteratedFDeriv ℝ k (x j).2 z‖ ≤ ε / (4 * J) := by
      have h1 := hN1 n hn1
      rw [Real.dist_eq] at h1
      calc |(xn n j).1 - (x j).1| * ‖iteratedFDeriv ℝ k (x j).2 z‖
          ≤ (ε / (4 * J * (Bj + 1))) * (Bj + 1) :=
            mul_le_mul h1.le (by linarith [hBj z]) (norm_nonneg _) (by positivity)
        _ = ε / (4 * J) := by field_simp
    have hadd : ε / (4 * J) + ε / (4 * J) = ε / (2 * J) := by ring
    linarith
  choose Nfin hNfin using hfin
  refine ⟨(Finset.range J).sup Nfin, fun n hn z => ?_⟩
  rw [sumData_iteratedFDeriv hP (hs.mem n) k z, sumData_iteratedFDeriv hP hs.lim k z]
  have hs1 := hterm_sum (xn n) (hs.mem n) z
  have hs2 := hterm_sum x hs.lim z
  rw [← hs1.tsum_sub hs2]
  have hsplit := (hs1.sub hs2).sum_add_tsum_compl (s := Finset.range J)
  rw [← hsplit]
  refine (norm_add_le _ _).trans ?_
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hJ1)
  have hhead : ‖∑ j ∈ Finset.range J, ((xn n j).1 • iteratedFDeriv ℝ k (xn n j).2 z -
      (x j).1 • iteratedFDeriv ℝ k (x j).2 z)‖ ≤ ε / 2 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range J, ‖(xn n j).1 • iteratedFDeriv ℝ k (xn n j).2 z -
            (x j).1 • iteratedFDeriv ℝ k (x j).2 z‖
        ≤ ∑ _j ∈ Finset.range J, (ε / (2 * J)) := by
          refine Finset.sum_le_sum fun j hj => hNfin j n (le_trans (Finset.le_sup hj) hn) z
      _ = (J : ℝ) * (ε / (2 * J)) := by simp
      _ = ε / 2 := by field_simp
  have htail_bd : ‖∑' j : ((Finset.range J : Set ℕ)ᶜ : Set ℕ),
      ((xn n j).1 • iteratedFDeriv ℝ k (xn n j).2 z - (x j).1 • iteratedFDeriv ℝ k (x j).2 z)‖ ≤
      ε / 2 := by
    have hsum_c : Summable (fun j : ((Finset.range J : Set ℕ)ᶜ : Set ℕ) => 2 * (P.aHi j * P.bnd j k)) :=
      (hsum.subtype _).mul_left 2
    have hbd_c : ∀ j : ((Finset.range J : Set ℕ)ᶜ : Set ℕ),
        ‖(xn n j).1 • iteratedFDeriv ℝ k (xn n j).2 z - (x j).1 • iteratedFDeriv ℝ k (x j).2 z‖ ≤
          2 * (P.aHi j * P.bnd j k) := by
      intro ⟨j, hj⟩
      simp only [Finset.coe_range, mem_compl_iff, mem_Iio, not_lt] at hj
      have hj1 : 1 ≤ j := hJ1.trans hj
      have b1 := hterm_bd (xn n) (hs.mem n) j hj1 z
      have b2 := hterm_bd x hs.lim j hj1 z
      exact (norm_sub_le _ _).trans (by linarith)
    have hsum_norm : Summable (fun j : ((Finset.range J : Set ℕ)ᶜ : Set ℕ) =>
        ‖(xn n j).1 • iteratedFDeriv ℝ k (xn n j).2 z - (x j).1 • iteratedFDeriv ℝ k (x j).2 z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd_c hsum_c
    refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
    have h1 := Summable.tsum_le_tsum hbd_c hsum_norm hsum_c
    refine h1.trans ?_
    rw [tsum_mul_left]
    linarith
  linarith

/-! ### Pointwise convergence implies `SmoothTendsto` on `StripShape` -/

lemma iteratedFDeriv_tendsto_pointwise {qn : ℕ → ℝ × ℝ → ℝ} {q : ℝ × ℝ → ℝ} {bnd : ℕ → ℝ}
    (hsm : ∀ n, ContDiff ℝ ∞ (qn n)) (hbd : ∀ n i z, ‖iteratedFDeriv ℝ i (qn n) z‖ ≤ bnd i)
    (hpt : ∀ z, Tendsto (fun n => qn n z) atTop (𝓝 (q z))) :
    ∀ i z, Tendsto (fun n => iteratedFDeriv ℝ i (qn n) z) atTop (𝓝 (iteratedFDeriv ℝ i q z)) := by
  -- Use `tendsto_iff_ultrafilter`: every ultrafilter `𝒰 ≤ atTop` gives the unique limit `D^i q z`.
  intro i z
  rw [tendsto_iff_ultrafilter]
  intro 𝒰 h𝒰
  have hptU : ∀ y, Tendsto (fun n => qn n y) 𝒰 (𝓝 (q y)) := fun y => (hpt y).mono_left h𝒰
  have hex : ∀ (m : ℕ) (y : ℝ × ℝ), ∃ G : (ℝ × ℝ) [×m]→L[ℝ] ℝ, ‖G‖ ≤ bnd m ∧
      Tendsto (fun n => iteratedFDeriv ℝ m (qn n) y) 𝒰 (𝓝 G) := by
    intro m y
    obtain ⟨G, hG, hle⟩ :=
      (isCompact_closedBall (0 : (ℝ × ℝ) [×m]→L[ℝ] ℝ) (bnd m)).ultrafilter_le_nhds'
        (𝒰.map fun n => iteratedFDeriv ℝ m (qn n) y) (by
          rw [Ultrafilter.mem_map]
          exact Filter.Eventually.of_forall fun n => by simpa using hbd n m y)
    exact ⟨G, by simpa using hG, hle⟩
  choose G _hGb hGt using hex
  have h0 : ∀ y, (G 0 y).curry0 = q y := by
    intro y
    have h1 : Tendsto (fun n => continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ
        (iteratedFDeriv ℝ 0 (qn n) y)) 𝒰 (𝓝 (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ (G 0 y))) :=
      ((continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ).continuous.tendsto _).comp (hGt 0 y)
    exact tendsto_nhds_unique h1 (hptU y)
  have hG : ∀ m y, HasFDerivAt (G m) (G (m + 1) y).curryLeft y := by
    intro m y
    refine hasFDerivAt_of_tendsto_of_lipschitz (l := (𝒰 : Filter ℕ))
      (f := fun n => iteratedFDeriv ℝ m (qn n))
      (f' := fun n w => (iteratedFDeriv ℝ (m + 1) (qn n) w).curryLeft)
      (g' := fun w => (G (m + 1) w).curryLeft) (L := bnd (m + 2)) ?_ ?_ (hGt m) ?_ y
    · exact Filter.Eventually.of_forall fun n w =>
        ((hsm n).differentiable_iteratedFDeriv (m := m) (mod_cast ENat.natCast_lt_top m) w).hasFDerivAt
    · exact Filter.Eventually.of_forall fun n x₁ x₂ => by
        have := dist_iteratedFDeriv_le (hsm n) (i := m + 1) (hbd n (m + 2)) x₁ x₂
        rwa [← (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => ℝ × ℝ) ℝ).dist_map]
          at this
    · intro w
      exact ((continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (m + 1) => ℝ × ℝ) ℝ).continuous.tendsto _).comp (hGt (m + 1) w)
  have hchain := (contDiff_of_hasFDerivAt_chain h0 hG).2
  rw [hchain i z]
  exact hGt i z

lemma iteratedFDeriv_periodic2 {f : ℝ × ℝ → ℝ} (hper : Periodic2 f) (k : ℕ) (z : ℝ × ℝ) :
    iteratedFDeriv ℝ k f z = iteratedFDeriv ℝ k f (wrap z.1, wrap z.2) := by
  set m₁ : ℤ := round (z.1 / (2 * π))
  set m₂ : ℤ := round (z.2 / (2 * π))
  set c : ℝ × ℝ := (2 * π * (m₁ : ℝ), 2 * π * (m₂ : ℝ))
  have hshift : (fun y : ℝ × ℝ => f (y - c)) = f := by
    funext y
    have h1 : ∀ b, Function.Periodic (fun a => f (a, b)) (2 * π) := fun b a => (hper a b).1
    have h2 : ∀ a, Function.Periodic (fun b => f (a, b)) (2 * π) := fun a b => (hper a b).2
    have e1 := (h1 (y.2 + ((-m₂ : ℤ) : ℝ) * (2 * π))).int_mul (-m₁) y.1
    have e2 := (h2 y.1).int_mul (-m₂) y.2
    have eq1 : y - c = (y.1 + ((-m₁ : ℤ) : ℝ) * (2 * π), y.2 + ((-m₂ : ℤ) : ℝ) * (2 * π)) := by
      ext <;> simp [c] <;> ring
    rw [eq1, e1, e2]
  have h1 := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := f) (n := k) (a := c) (x := z)
  rw [hshift] at h1
  have h2 : z - c = (wrap z.1, wrap z.2) := by ext <;> simp [c, wrap, m₁, m₂]
  rwa [h2] at h1

lemma smoothTendsto_of_pointwise_stripShape {rad wid core : ℝ} {bnd : ℕ → ℝ}
    {qn : ℕ → ℝ × ℝ → ℝ} {q : ℝ × ℝ → ℝ}
    (hqn : ∀ n, StripShape rad wid core bnd (qn n)) (hq : StripShape rad wid core bnd q)
    (hpt : ∀ z, Tendsto (fun n => qn n z) atTop (𝓝 (q z))) :
    SmoothTendsto qn q := by
  have hptD := iteratedFDeriv_tendsto_pointwise (fun n => (hqn n).smooth) (fun n => (hqn n).bound) hpt
  intro k ε hε
  set L : ℝ := |bnd (k + 1)| + 1
  have hLpos : 0 < L := by positivity
  have hLb : bnd (k + 1) ≤ L := (le_abs_self _).trans (by linarith)
  set δ : ℝ := ε / (3 * L)
  have hδ : 0 < δ := by positivity
  -- Finite cover of `cell` by `δ`-balls
  obtain ⟨S, hScell, hcov⟩ := isCompact_cell.elim_nhds_subcover (fun z => Metric.ball z δ)
    (fun z _ => Metric.ball_mem_nhds z hδ)
  have hfin : ∀ y ∈ S, ∃ Ny, ∀ n ≥ Ny, ‖iteratedFDeriv ℝ k (qn n) y - iteratedFDeriv ℝ k q y‖ ≤ ε / 3 := by
    intro y _
    obtain ⟨Ny, hNy⟩ := Metric.tendsto_atTop.1 (hptD k y) (ε / 3) (by positivity)
    exact ⟨Ny, fun n hn => by rw [← dist_eq_norm]; exact (hNy n hn).le⟩
  choose Nfin hNfin using fun y : S => hfin y.1 y.2
  refine ⟨S.attach.sup Nfin, fun n hn z => ?_⟩
  rw [iteratedFDeriv_periodic2 (hqn n).periodic k z, iteratedFDeriv_periodic2 hq.periodic k z]
  set w : ℝ × ℝ := (wrap z.1, wrap z.2)
  have hwcell : w ∈ cell :=
    ⟨abs_le.1 (PeriodizeAux.abs_wrap_le_pi z.1), abs_le.1 (PeriodizeAux.abs_wrap_le_pi z.2)⟩
  obtain ⟨y, hyS, hwy⟩ := mem_iUnion₂.1 (hcov hwcell)
  rw [Metric.mem_ball] at hwy
  have h1 : dist (iteratedFDeriv ℝ k (qn n) w) (iteratedFDeriv ℝ k (qn n) y) ≤ ε / 3 := by
    calc dist (iteratedFDeriv ℝ k (qn n) w) (iteratedFDeriv ℝ k (qn n) y)
        ≤ bnd (k + 1) * dist w y := dist_iteratedFDeriv_le (hqn n).smooth ((hqn n).bound (k + 1)) w y
      _ ≤ L * δ := mul_le_mul hLb hwy.le dist_nonneg hLpos.le
      _ = ε / 3 := by unfold δ; field_simp
  have h2 : dist (iteratedFDeriv ℝ k (qn n) y) (iteratedFDeriv ℝ k q y) ≤ ε / 3 := by
    rw [dist_eq_norm]
    exact hNfin ⟨y, hyS⟩ n (le_trans (Finset.le_sup (Finset.mem_attach S ⟨y, hyS⟩)) hn)
  have h3 : dist (iteratedFDeriv ℝ k q y) (iteratedFDeriv ℝ k q w) ≤ ε / 3 := by
    calc dist (iteratedFDeriv ℝ k q y) (iteratedFDeriv ℝ k q w)
        ≤ bnd (k + 1) * dist y w := dist_iteratedFDeriv_le hq.smooth (hq.bound (k + 1)) y w
      _ = bnd (k + 1) * dist w y := by rw [dist_comm]
      _ ≤ L * δ := mul_le_mul hLb hwy.le dist_nonneg hLpos.le
      _ = ε / 3 := by unfold δ; field_simp
  rw [← dist_eq_norm]
  exact (dist_triangle4 _ _ _ _).trans (by linarith)

lemma dataTendsto_of_tendsto_dataSet {P : DataParams} {xn : ℕ → DataSpace} {x : DataSpace}
    (hxn : ∀ n, xn n ∈ dataSet P) (hx : x ∈ dataSet P)
    (ht : Tendsto xn atTop (𝓝 x)) : DataTendsto xn x := by
  intro j
  have hj := ((continuous_apply j).tendsto x).comp ht
  refine ⟨((continuous_fst).tendsto (x j)).comp hj, ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · intro k ε hε
    refine ⟨0, fun n _ z => ?_⟩
    have e1 : (xn n 0).2 = P.q₁ := congrArg Prod.snd (hxn n).1
    have e2 : (x 0).2 = P.q₁ := congrArg Prod.snd hx.1
    dsimp only
    rw [e1, e2, sub_self, norm_zero]
    exact hε.le
  · refine smoothTendsto_of_pointwise_stripShape (fun n => ((hxn n).2 j hj1).2.2)
      ((hx.2 j hj1).2.2) fun z => ?_
    exact ((continuous_apply z).tendsto (x j).2).comp (((continuous_snd).tendsto (x j)).comp hj)

/-! ### Metrizability / homeomorphism onto a second-countable space -/

/-- Evaluation of a `DataSpace` element at all rational pairs `(r₁, r₂) ∈ ℚ × ℚ`. -/
def ratEval (x : DataSpace) : ℕ → ℝ × (ℚ × ℚ → ℝ) :=
  fun j => ((x j).1, fun r => (x j).2 (r.1, r.2))

lemma continuous_ratEval : Continuous ratEval := by
  refine continuous_pi fun j => ?_
  refine Continuous.prodMk ?_ ?_
  · exact continuous_fst.comp (continuous_apply j)
  · refine continuous_pi fun r => ?_
    exact (continuous_apply ((r.1 : ℝ), (r.2 : ℝ))).comp (continuous_snd.comp (continuous_apply j))

lemma ratEval_injOn (P : DataParams) : Set.InjOn ratEval (dataSet P) := by
  intro x hx y hy hxy
  funext j
  have hj : ratEval x j = ratEval y j := congrFun hxy j
  have hfst : (x j).1 = (y j).1 := by simpa [ratEval] using congrArg Prod.fst hj
  have hsnd_rat : ∀ r : ℚ × ℚ, (x j).2 (r.1, r.2) = (y j).2 (r.1, r.2) :=
    fun r => by simpa [ratEval] using congrFun (congrArg Prod.snd hj) r
  have hsnd : (x j).2 = (y j).2 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [congrArg Prod.snd hx.1, congrArg Prod.snd hy.1]
    · have hcx : Continuous (x j).2 := ((hx.2 j hj1).2.2).smooth.continuous
      have hcy : Continuous (y j).2 := ((hy.2 j hj1).2.2).smooth.continuous
      have hdense : DenseRange (fun r : ℚ × ℚ => ((r.1 : ℝ), (r.2 : ℝ))) :=
        Rat.denseRange_cast.prodMap Rat.denseRange_cast
      exact hdense.equalizer hcx hcy (funext hsnd_rat)
  exact Prod.ext hfst hsnd

/-- `dataSet P` (as a subtype) is homeomorphic to a subspace of the second-countable space
`ℕ → ℝ × (ℚ × ℚ → ℝ)`. -/
def ratEvalHomeo (P : DataParams) :
    dataSet P ≃ₜ Set.range (fun x : dataSet P => ratEval x.1) :=
  have : CompactSpace (dataSet P) := isCompact_iff_compactSpace.1 (dataSet_isCompact P)
  have hcont : Continuous (fun x : dataSet P => ratEval x.1) :=
    continuous_ratEval.comp continuous_subtypeVal
  have hinj : Function.Injective (fun x : dataSet P => ratEval x.1) := fun a b h =>
    Subtype.ext (ratEval_injOn P a.2 b.2 h)
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective _ hinj) (by
    exact hcont.subtype_mk _)

lemma firstCountable_dataSet (P : DataParams) :
    FirstCountableTopology (dataSet P) :=
  (ratEvalHomeo P).isInducing.firstCountableTopology

theorem dataSet_seq_compact_proof (P : DataParams) (xn : ℕ → DataSpace)
    (hxn : ∀ n, xn n ∈ dataSet P) :
    ∃ x ∈ dataSet P, ∃ φ : ℕ → ℕ, StrictMono φ ∧ DataTendsto (xn ∘ φ) x := by
  have : FirstCountableTopology (dataSet P) := firstCountable_dataSet P
  have : CompactSpace (dataSet P) := isCompact_iff_compactSpace.1 (dataSet_isCompact P)
  have : SeqCompactSpace (dataSet P) := inferInstance
  obtain ⟨⟨x, hx⟩, φ, hφ, hconv⟩ := SeqCompactSpace.tendsto_subseq (fun n => (⟨xn n, hxn n⟩ : dataSet P))
  have hconv' : Tendsto (xn ∘ φ) atTop (𝓝 x) :=
    (continuous_subtypeVal.tendsto ⟨x, hx⟩).comp hconv
  exact ⟨x, hx, φ, hφ, dataTendsto_of_tendsto_dataSet (fun n => hxn (φ n)) hx hconv'⟩

theorem continuousOn_of_dataTendsto_proof (P : DataParams) (Φ : DataSpace → DataSpace)
    (h : ∀ (xn : ℕ → DataSpace) (x : DataSpace), SeqIn P xn x →
      DataTendsto (fun n => Φ (xn n)) (Φ x)) :
    ContinuousOn Φ (dataSet P) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : FirstCountableTopology (dataSet P) := firstCountable_dataSet P
  rw [continuous_iff_seqContinuous]
  intro xn x hconv
  have hconv' : Tendsto (fun n => (xn n).1) atTop (𝓝 x.1) :=
    (continuous_subtypeVal.tendsto x).comp hconv
  have hdt : DataTendsto (fun n => (xn n).1) x.1 :=
    dataTendsto_of_tendsto_dataSet (fun n => (xn n).2) x.2 hconv'
  have hΦ : DataTendsto (fun n => Φ (xn n).1) (Φ x.1) :=
    h (fun n => (xn n).1) x.1 ⟨fun n => (xn n).2, x.2, hdt⟩
  rw [tendsto_pi_nhds]
  intro j
  refine Tendsto.prodMk_nhds (hΦ j).1 ?_
  rw [tendsto_pi_nhds]
  intro z
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (hΦ j).2 0 (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn z
  have h2 : |(Φ (xn n).1 j).2 z - (Φ x.1 j).2 z| =
      ‖iteratedFDeriv ℝ 0 (Φ (xn n).1 j).2 z - iteratedFDeriv ℝ 0 (Φ x.1 j).2 z‖ := by
    have e : (Φ (xn n).1 j).2 z - (Φ x.1 j).2 z =
        (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℝ)
          (iteratedFDeriv ℝ 0 (Φ (xn n).1 j).2 z - iteratedFDeriv ℝ 0 (Φ x.1 j).2 z) := by
      simp [map_sub]
    rw [e, ← Real.norm_eq_abs, LinearIsometryEquiv.norm_map]
  rw [Real.dist_eq, h2]
  exact h1.trans_lt (by linarith)

end ChoiceAux

end SQG
