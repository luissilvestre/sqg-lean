# Lean 4 Formalization of Singularity Formation for SQG

A complete, `sorry`-free Lean 4 / Mathlib (`v4.37.0-rc2`, with [`TauCeti`](https://github.com/TauCetiProject/TauCeti) `main-2026-12-12`) formalization of **Theorem 1.1** of [sqg.pdf](sqg.pdf) (*Formation of singularities for the surface quasi-geostrophic equation*).

* **294 `.lean` files** (`Sqg.lean` + 293 files under `Sqg/`), **521,187 lines**, **7,847 `theorem`/`lemma` declarations**
* **0 `sorry`**, **0 `admit`**, **0 custom `axiom`**, **0 `native_decide`**
* Both main theorems (`SQG.sqg_blowup` and `SQG.sqg_blowup_full`) depend **solely** on Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.

---

## What Has to Be Trusted

Only two files need to be audited by a human to trust the statement of Theorem 1.1:

* [`Sqg/Defs.lean`](Sqg/Defs.lean) — $2\pi$-periodic functions on $\mathbb{R}^2$ (`Periodic2`), Fourier coefficients (`fourierCoeff`), the SQG velocity relation $u = \nabla^\perp (-\Delta)^{-1/2}\theta$ (`IsSQGVelocity`), and smooth solutions (`IsSmoothSolution`).
* [`Sqg/MainTheorem.lean`](Sqg/MainTheorem.lean) —
  * `SQG.sqg_blowup`: existence of a smooth, $2\pi$-periodic, mean-zero, even initial datum $\theta_0$ with a strict unique maximum at $2\pi\mathbb{Z}^2$ where all derivatives vanish, admitting no smooth SQG solution on $[0, T)$ for some finite $T > 0$.
  * `SQG.sqg_blowup_full`: full Theorem 1.1 statement including finite maximal smooth existence time $T_* > 0$ and the Constantin–Majda–Tabak / Beale–Kato–Majda blow-up criterion $\int_0^{T_*} \|\nabla\theta(t,\cdot)\|_{L^\infty}\,dt = +\infty$.

Everything else is kernel-checked by Lean:

```lean
import Sqg
#print axioms SQG.sqg_blowup
-- 'SQG.sqg_blowup' depends on axioms: [propext, Classical.choice, Quot.sound]
#print axioms SQG.sqg_blowup_full
-- 'SQG.sqg_blowup_full' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Building and Verifying

### Prerequisites
* [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.37.0-rc2` from `lean-toolchain`)
* Python 3 (used by `scripts/verify.sh` for topological build scheduling and comment-stripped audits)

### 1. Fetch precompiled Mathlib and TauCeti caches
Do **not** compile Mathlib or `TauCeti` from scratch; fetch their precompiled `.olean` caches first:

```bash
git clone https://github.com/luissilvestre/sqg-lean.git
cd sqg-lean

lake exe cache get
lake cache get --package=TauCeti --mappings-only
```

### 2. Build all modules and run the axiom & `sorry` audit
```bash
./scripts/verify.sh
```

If `.olean` files are already built and you only want to re-run the forbidden-construct scan and `#print axioms` audit (~5 seconds):

```bash
./scripts/verify.sh --audit-only
```

> **Why `scripts/verify.sh` instead of bare `lake build`?**
> In Lean `v4.37.0-rc2`, Lake replays `consider adding module` warnings transitively across import diamonds into `.trace` files, causing exponential `.trace` growth on deep non-`module` dependency graphs. `scripts/verify.sh` uses `lake build` only to pull the required precompiled `TauCeti` `.olean`s on demand from S3, then builds all `Sqg` modules in parallel topological order via `lake env lean -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false -o ... -i ...`, and finally verifies zero `sorry`/`admit`/`axiom`/`native_decide` and runs `#print axioms`.

---

## Proof Architecture

Top-level dependency tree of `SQG.sqg_blowup` and `SQG.sqg_blowup_full`:

```text
[x] sqg_blowup (+ sqg_blowup_full)      Sqg/MainTheorem.lean       Theorem 1.1
 ├─[x] IsBlowupDatum.sub_average        Sqg/Reduction.lean         §5.5: subtract the average
 ├─[x] CMT_local_existence / BKM        Sqg/ExternalResults.lean   §5.1: local existence & BKM (Sqg/CMT/*)
 └─[x] exists_blowup_datum              Sqg/Skeleton/Data.lean
    ├─[x] StripFamily.shape             Sqg/Skeleton/Shape.lean    §5.2: smooth even flat max
    └─[x] exists_strips_without_solution
       ├─[x] schauder_tychonoff         Sqg/Skeleton/FixedPoint.lean
       │  └─[x] brouwer_fixed_point     Sqg/Skeleton/Brouwer.lean, Sqg/Brouwer/*
       └─[x] fixed_point_setup
          ├─[x] dataSet_isCompact       Sqg/Skeleton/DataCompact.lean   §5.2 (Arzelà–Ascoli)
          ├─[x] dataSet_convex / ...    Sqg/Skeleton/DataSet.lean
          └─[x] fixed_point_map
             ├─[x] partial_sums_matrix_bounded     Sqg/Skeleton/Solutions.lean  §5.5
             │  ├─[x] velocity_jac_bound_quadratic Sqg/Torus/Kernel*.lean
             │  └─[x] partial_sums_quadratic       Sqg/Skeleton/{Transport,WellPosed}.lean
             └─[x] fixed_point_construction        Sqg/Choice/Main.lean ← Sqg/Strip/Assembly.lean
```

### Section-by-Section Map to `sqg.pdf`

| Module(s) | Paper | Contents |
| --- | --- | --- |
| `Sqg/Defs.lean`, `Sqg/MainTheorem.lean`, `Sqg/Reduction.lean` | §1, §5.5 | Trusted interface, Theorem 1.1 (`sqg_blowup`, `sqg_blowup_full`), mean-zero reduction |
| `Sqg/ExternalResults.lean`, `Sqg/CZ/*.lean`, `Sqg/CMT/*.lean` | §2.1, §4, §5.1 | Calderón–Zygmund $L^2$/$L^p$ bounds (via `TauCeti`), CMT local existence & BKM criterion |
| `Sqg/Torus/*.lean`, `Sqg/WellPosed/*.lean`, `Sqg/Transport/*.lean`, `Sqg/Brouwer/*.lean` | §2.1, §5.1–5.2, §5.5 | Periodic velocity & kernels, $H^s$ stability, $C^\infty$ transport, Brouwer / Schauder–Tychonoff |
| `Sqg/Skeleton/{Params,Bump,LinearFlow}.lean`, `Sqg/Stretch/*.lean` | §2.1–2.3, §3 | Scale hierarchy, Gevrey bump, **Lemma 3.1 (`stretch`)** |
| `Sqg/Choice/*.lean`, `Sqg/Local/*.lean` | §2.1, §4, §5.2–5.4 | **Lemmas 4.1–4.3**, **Remark 4.4**, **Lemma 5.1**, fixed-point recovery |
| `Sqg/Strip/Graphs.lean`, `Sqg/Strip/Graphs/*.lean` | §6 | Graph scalar, **Lemma 6.1**, **Lemma 6.2**, Remark 6.3, quadratic bounds |
| `Sqg/Strip/Spectrum.lean`, `Sqg/Strip/Spectrum/*.lean` | §7 | **Lemmas 7.1–7.2**, **Corollary 7.3**, tuning, §7.5 `square_tuning` |
| `Sqg/Strip/Wave.lean`, `Sqg/Strip/Wave/*.lean` | §8 | First harmonic, saddle sign, **Lemma 8.1** (`series`, `series_torus`) |
| `Sqg/Strip/Passage.lean`, `Sqg/Strip/Passage/*.lean` | §2.4, §9 | Scaling rates, lift bounds, **Proposition 9.1 (`earlylow`)** |
| `Sqg/Strip/Terminal.lean`, `Sqg/Strip/Terminal/*.lean`, `Sqg/Strip/TermClose/*.lean`, `Sqg/Strip/Cyl/*.lean` | §10 | **Lemma 10.1 (`earlyall`)**, **Proposition 10.2 (`terminal`)** |
| `Sqg/Strip/Nonlinear.lean`, `Sqg/Strip/Nonlinear/*.lean`, `Sqg/Strip/NonlinClose/*.lean`, `Sqg/Strip/NonlinClose2/*.lean` | §11 | **Lemma 11.1 (`join`)**, quasilinear iteration, pure wave, **Proposition 2.2 (`first_strip`)** |
| `Sqg/Strip/Slow.lean`, `Sqg/Strip/Slow/*.lean` | §12 | Joining-time continuity, **Lemma 12.1 (`slow`)** |
| `Sqg/Strip/{Finish,Assembly}.lean`, `Sqg/Strip/{Finish,BackScalar,RefClose}/*.lean` | §13 | **Lemma 13.1 (`backscalar`)**, passive transport, **Proposition 2.1 (`strip_propositions`)** |

---

## Reusable Classical Theorems Proved in This Repository

In addition to the paper-specific blow-up construction, this repository contains self-contained, `sorry`-free proofs (depending only on `[propext, Classical.choice, Quot.sound]`) of several classical theorems in topology, harmonic analysis, and PDE that may be useful in other Lean 4 formalizations:

### Fixed-Point Theorems & Topology
* **Brouwer fixed-point theorem** (Milnor–Rogers smooth no-retraction proof): `SQG.brouwer_fixed_point`, `SQG.brouwer_of_compact_convex` ([`Sqg/Skeleton/Brouwer.lean`](Sqg/Skeleton/Brouwer.lean), `Sqg/Brouwer/{NoRetraction,SmoothBall}.lean`).
* **Schauder–Tychonoff fixed-point theorem** (general locally convex topological vector spaces): `SQG.schauder_tychonoff` ([`Sqg/Skeleton/FixedPoint.lean`](Sqg/Skeleton/FixedPoint.lean)).
* **Continuous partitions of unity** on sequentially compact pseudometric spaces: `SQG.PassageAux.seqCompact_partition_of_unity` ([`Sqg/Strip/Passage/CompactGluing.lean`](Sqg/Strip/Passage/CompactGluing.lean)).

### 2D Periodic SQG Well-Posedness, CMT/BKM Criterion & Functional Inequalities
* **Local smooth well-posedness, uniqueness, and $C^\infty$ stability for 2D periodic SQG**: `SQG.CMT_local_existence` ([`Sqg/CMT/LocalExist.lean`](Sqg/CMT/LocalExist.lean)), `SQG.SmoothSolutionOn.unique`, `SQG.SmoothSolutionOn.tendsto` ([`Sqg/Skeleton/WellPosed.lean`](Sqg/Skeleton/WellPosed.lean), `Sqg/WellPosed/*.lean`), and spacetime smoothness bootstrap `SQG.CMT.contDiffOn_of_eqn` ([`Sqg/CMT/Smooth.lean`](Sqg/CMT/Smooth.lean)).
* **Constantin–Majda–Tabak / Beale–Kato–Majda blow-up criterion on $\mathbb{T}^2$**: `SQG.CMT_bkm_criterion` ([`Sqg/CMT/Main.lean`](Sqg/CMT/Main.lean)) and `SQG.CMT.Hs5_bounded_of_bkm` ([`Sqg/CMT/BKMBound.lean`](Sqg/CMT/BKMBound.lean)).
* **Brezis–Gallouët logarithmic Sobolev inequality, logarithmic Riesz-gradient bound, and Gagliardo–Nirenberg $L^4$ interpolation on $\mathbb{T}^2$**: `SQG.CMT.brezis_gallouet`, `SQG.CMT.grad_vel_log_bound`, and `SQG.CMT.sqrt_integral_pow_four_pd_le` ([`Sqg/CMT/LogVel.lean`](Sqg/CMT/LogVel.lean)).

### Singular Integrals, Calderón–Zygmund & Torus Riesz Transform
* **Sharp $O(p)$ Calderón–Zygmund $L^p$ bounds** for the 2D periodic SQG velocity and truncated plane kernels (built via `TauCeti`'s CZ strong-type & Marcinkiewicz theorems): `SQG.CZ_velocity_Lp_bound` ([`Sqg/CZ/VelLp.lean`](Sqg/CZ/VelLp.lean)), `SQG.CZ_Kd_Lp_bound` ([`Sqg/CZ/KdLp.lean`](Sqg/CZ/KdLp.lean)), and `SQG.CZ_Kd_L2_bound` ([`Sqg/CZ/KdL2.lean`](Sqg/CZ/KdL2.lean)).
* **Periodic Riesz kernel & heat-kernel / Poisson representation on $\mathbb{T}^2$**: `SQG.velKernel_repr`, `SQG.velKernel_repr_centered` ([`Sqg/Torus/KernelRepr.lean`](Sqg/Torus/KernelRepr.lean), `Sqg/Torus/Kernel*.lean`).
* **Odd homogeneous degree-$-2$ singular integral $L^2$ bounds** on $\mathbb{R}^2$ and period-uniformly on cylinders $\mathbb{R}/(P\mathbb{Z}) \times E$: `SQG.OddSI.conv_oddKernel_L2_plane`, `SQG.OddSI.conv_oddKernel_L2_cyl` ([`Sqg/Strip/Graphs/OddSI.lean`](Sqg/Strip/Graphs/OddSI.lean)).

### Sobolev Spaces, Extensions, Interpolation, Gevrey Bumps & ODE/Transport Tools
* **Gevrey-2 compactly supported smooth bump function**: `SQG.exists_gevreyBump` ([`Sqg/Skeleton/Bump.lean`](Sqg/Skeleton/Bump.lean)).
* **Hestenes (1941) arbitrary-order $C^m$ reflection extension operator**: `SQG.FinishAux.hestenesExt_contDiff_and_pointwise_bound` ([`Sqg/Strip/Finish/Hestenes.lean`](Sqg/Strip/Finish/Hestenes.lean)).
* **2D Landau–Kolmogorov derivative interpolation**: `SQG.BackScalar.norm_iteratedFDeriv_interp_2d` ([`Sqg/Strip/BackScalar/Interpolation.lean`](Sqg/Strip/BackScalar/Interpolation.lean)).
* **2D plane & period-uniform cylinder Sobolev embeddings and algebras**, plus 1D Sobolev spaces & the Du Bois-Reymond lemma: `sobolev2D_Linf_le` / `sobolev2D_Cm_le` ([`Sqg/Strip/Finish/Sobolev2D.lean`](Sqg/Strip/Finish/Sobolev2D.lean)), `cyl_sobolev_Ck_embedding` ([`Sqg/Strip/Cyl/Sobolev.lean`](Sqg/Strip/Cyl/Sobolev.lean)), `HmCyl_mul_general` ([`Sqg/Strip/Graphs/CylAlgebra.lean`](Sqg/Strip/Graphs/CylAlgebra.lean)), and `du_bois_reymond_Icc` ([`Sqg/Strip/Passage/H1DSpace.lean`](Sqg/Strip/Passage/H1DSpace.lean)).
* **Global Banach-space Carathéodory linear ODE existence, uniqueness, and stability** & **smooth 2D periodic linear transport**: `linear_banach_ode_exists_unique` ([`Sqg/Strip/Passage/ModeODE.lean`](Sqg/Strip/Passage/ModeODE.lean)), `SQG.exists_transported` ([`Sqg/Skeleton/Transport.lean`](Sqg/Skeleton/Transport.lean), `Sqg/Transport/*.lean`).
* **Analytic-strip weighted Fourier $L^1$ Wiener Banach algebras**: `WienerLine`, `WienerPer` ([`Sqg/Strip/Slow/WienerSpace.lean`](Sqg/Strip/Slow/WienerSpace.lean), [`Sqg/Strip/Slow/WienerAlg.lean`](Sqg/Strip/Slow/WienerAlg.lean)).
