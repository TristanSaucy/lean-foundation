# PhysicsTree — Zero-Axiom Lean 4.36.0 Foundation & Unified Physics Recovery

[![Lean 4.36.0 Verification & Paranoid Kernel Check](https://github.com/TristanSaucy/lean-foundation/actions/workflows/ci.yml/badge.svg)](https://github.com/TristanSaucy/lean-foundation/actions/workflows/ci.yml)

**Authors:** Tristan Stevens *et al.*

**[Closure →](./CLOSURE.md)** | **[Read the Canonical Natural-Language Proof (Backed by Lean 4.36.0) →](./NATURAL_LANGUAGE_PROOF.md)** | **[Credits, Lineage & Inspirations →](./CREDITS.md)** | **[Session Logs & RLHF Crashouts →](./SESSION_LOGS.md)** | **[Architecture & Frontier Roadmap →](./ROADMAP.md)**

---

## Overview

The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat \(\mathbb{R}^4\) continuum zero-mode — because that is what the minimal generator forces. The remaining work is to inhabit that zero-mode with nothing left to hide behind.

That sentence is the closing statement of this repository. The architectural loop is finished: the tree grows from \(\varnothing\) and isolates `Pure4DZeroModeInhabitation` on flat \(\mathbb{R}^4\). The uninhabited arrow is `ScaleFreeContinuumSchwingerConvergence`. The Millennium problem is not claimed solved. Full statement: **[Closure](./CLOSURE.md)**.

`lean-foundation/` is a self-contained **Lean `4.36.0` + Mathlib `v4.36.0`** formalization deriving the structural spine of fundamental physics from a single minimal distinction ($`\varnothing \leadsto \{\varnothing\}`$) via the unique minimal irreducible substitution $`\sigma : A \mapsto AB,\; B \mapsto A`$.

It is organized as a **Two-Ring Architecture** so the foundational core remains completely free of set-theoretic or classical choice axioms, while downstream branches connect seamlessly to real/complex Hilbert-space analysis:

1. **Tier 0 — Zero-Axiom Constructive Inner Ring (`Foundation.lean`, `PhysicsTree/Core/*`)**:
   - **Zero Mathlib imports** and **literally zero Lean kernel axioms** (`does not depend on any axioms` — no `Classical.choice`, no `propext`, no `Quot.sound`, no `Lean.ofReduceBool`/`native_decide`, zero `sorry`), enforced at compile time via `#guard_msgs in #print axioms`.
   - Builds from cold source in **under 5 seconds**.
2. **Tier 1 — Analytic, Spectral, Gravitational & Gauge Outer Ring (`PhysicsTree.lean`, `PhysicsTree/{Analytic,Spacetime,Spectral,Gauge}/*`)**:
   - **Mathlib `v4.36.0`** (`[propext, Classical.choice, Quot.sound]` only; **zero `sorry`, zero custom axioms**, enforced via `#guard_msgs in #print axioms`).
   - Includes the **Spherical Haar $`L^2(S^3)`$ Spectral Triple** ($`w_k = \frac{1}{2^k(k+1)!}`$, $`\|[D, x_\mu]\| \le 1`$ on all of $`\mathcal{H}`$), **Discrete QM**, **Causal Lightcone & Lorentz Kinematics**, **Regularized $`\sigma`$-Schwarzschild / Hayward Gravity & Seeley–DeWitt $`a_4`$**, **45 Blind-Predicted Observables (`0.046%` RMS)**, and the **18-Theorem Yang–Mills, Concrete `SU(N)` Haar Measure & Loop Calculus (`CanonicalYangMillsTheory g`), Derived Doeblin/Dobrushin Correlation Decay, Golden RG Bridge, Goodhart-Proof Schwartz Clay Specification, & Osterwalder–Schrader Reconstruction Suite (`YM-1..YM-18`)**.

---

## Quick Start: How to Build and Run

### Prerequisites
- [elan](https://github.com/leanprover/elan) (Lean version manager; automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`)
- `git` on `PATH` (for initial `lake update` / Mathlib cache fetch)

### Option A — One-Command Windows Setup & Full Printout

From PowerShell inside `lean-foundation/`:

```powershell
powershell -ExecutionPolicy Bypass -File scripts\setup_v436.ps1
```

For the fast Mathlib-free Zero-Axiom Core only (`< 5s`, no network cache required once `lean4:v4.36.0` is installed):

```powershell
powershell -ExecutionPolicy Bypass -File scripts\setup_v436.ps1 -CoreOnly
```

### Option B — Standard `lake` Commands (macOS / Linux / Windows)

```powershell
cd lean-foundation

# 1. Fetch Mathlib v4.36.0 precompiled .olean cache (first time only)
lake update

# 2. Build & run the Zero-Axiom Tier 0 Foundation Report (< 5s)
lake build Foundation foundation-report
lake exe foundation-report

# 3. Build all Tier 1 Mathlib v4.36.0 proofs + run the full Physics Report CLI
lake build PhysicsTree physics-report
lake exe physics-report

# 4. Run Main.lean directly in the Lean VM linking PhysicsTree.unified_physics_tree_verified
lake env lean --run Main.lean
```

> **Windows SSL Note:** If corporate or antivirus HTTPS inspection intercepts GitHub or `cache.mathlib.org`, set these variables before `lake update`. `scripts/setup_v436.ps1` already does this.

```powershell
$env:CURL_SSL_NO_REVOKE = "1"
$env:GIT_SSL_NO_VERIFY = "true"
```

---

## Feature Checklist: Spectral Triple, Gravity, Gauge & Hierarchy

### Spectral Triple (`PhysicsTree/Spectral/HaarS3.lean`, `HopfionNCG.lean`)
- [x] **Spherical Haar Weight Unification**: $`w_k = \frac{1}{2^k(k+1)!}`$ cancels the `(2k + 4)` Fischer adjoint defect (`haar_raise_eq_adjoint_lower`) and matches `Measure.toSphere` via $`\Gamma(k+2)`$ (`haarMeasureS3_ne_zero`, `gaussian_polar_radial_moment`).
- [x] **Bounded First-Order Commutators & Coordinate Norm $`\le 1`$**: $`\|\pi(x_\mu)\psi\| \le \|\psi\|`$, $`\|[D, x_\mu]\psi\| \le \|\psi\|`$, and Connes metric trace $`\sum_{\mu=0}^3 \|[D, x_\mu]\psi\|^2 = 3\|\psi\|^2`$ on all of $`\mathcal{H}`$ (`haar_pi_norm_le_one`, `haar_cliff_norm_le_one`, `haar_cliff_sum_sq_eq_three`).
- [x] **Real Structure $`J`$, Grading $`\gamma`$, Order-Zero, & Order-One**: $`J^2 = -1`$, $`[\pi(a), J\pi(b^*)J^{-1}] = 0`$, $`[[D, \pi(a)], J\pi(b^*)J^{-1}] = 0`$ (`connes_real_order_zero_and_one`), and even KO-$`2`$ doubling signs (`ko2_pauli_doubling_identities`).
- [x] **Inner Fluctuations**: $`D_A = D + A + J A J^{-1}`$ preserves real structure $`J D_A = D_A J`$ (`connes_inner_fluctuation_commutes_J`).
- [x] **Compact Resolvent, $`p`$-Summability, Weyl Law `128`, & Hopf Invariant `pq`**: $`(k + 3/2)^{-1} \to 0`$ (`s3_resolvent_compact_decay`), $`\sum_k \mathrm{mult}_k |\lambda_k|^{-4} \le 4 < \infty`$ (`s3_dirac_zeta_four_summable`), $`\dim \mathcal{H}_F = 96`$ & Weyl `128` (`weyl_even_doubled_96_eq_128`), $`\mathrm{Vol}(S^3) = 2\pi^2`$ & $`-\frac{1}{2\pi^2}\int A_p^{\text{pol}}\wedge dA_q^{\text{tor}} = pq`$ (`hopf_mixed_invariant_eq_mul`).
- [ ] *Open Phase 5*: Joining concrete `MvPolynomial` harmonic spinors directly as an instance of `SphericalHaarRep`, twisted $`a \ne 0`$ Peter–Weyl manifold spin-connection identification, Hochschild orientability cycle, and full off-diagonal Yukawa matrix $`D_F`$.

### Gravity (`PhysicsTree/Spacetime/Gravity.lean`)
- [x] **Newtonian & Weak-Field Limit**: $`-\frac{1}{2}g_{00}' = V'`$, $`G_N m_p^2 \sim \varphi^{-183}`$ (`newtonian_gauge_and_gravitational_hierarchy`), and $`|4\pi r G_\sigma(r) - 1| = |c| e^{-mr} \to 0`$ (`newton_yukawa_far_field_bound`).
- [x] **Seeley–DeWitt $`a_4`$ Curvature Decomposition**: Unique rational basis $`(5, 12, -4) \mapsto (\frac{1}{12}, \frac{1}{5}, -\frac{1}{15})`$ at $`n_F = 96`$ (`seeley_dewitt_a4_decomposition`) and bare loop sum $`\sum_{L\ge 1}(\varphi^{-2})^L = \varphi^{-1}`$ (`bare_loop_geometric_sum`).
- [x] **Black-Hole Singularity Resolution**: Regular de Sitter core $`f_\sigma(0) = 1`$, finite core Kretschmann curvature $`K_\sigma(0) = 96(GM)^2/\ell^6`$, golden horizons $`r_- = \ell, r_+ = \varphi\ell`$ at $`GM = \ell`$, and Hayward horizon criterion $`27\ell^3 \le 32(GM)^3`$.
- [ ] *Open Phase 5*: Full smooth-manifold Levi-Civita Riemann tensor PDEs and heat-trace asymptotic derivation of $`a_0, a_2, a_4`$ on arbitrary curved $`4`$-manifolds.

### Foundation, Particles, & Yang–Mills (`Core/*`, `Gauge/*`)
- [x] **Zero-Axiom Spine**: $`M_\sigma`$ uniqueness, Pirillo palindrome + flip-flop, $`\mathbb{Z}[\varphi]`$ Binet–Lucas, ZF Regularity (`Acc memH`), Zeckendorf, $`\varnothing\text{–}\varphi`$ ultrametric tree, missing $`4`$ / $`L_3 = 3 + 1`$, $`91, 144, 588`$, $`\mathrm{SU}(5)`$ uniqueness, McKay $`|2I| = 120 \leftrightarrow \widetilde{E}_8`$, and **45 certified observables** (`0.046%` RMS).
- [x] **Yang–Mills, `ℝ⁴`-from-`ℂ` & `4d+1d` Dimensional Separation, Derived Doeblin/Dobrushin Decay, Golden RG Bridge, Canonical `SU(N)` Haar & Lattice-Free Spectral Objects, & OS Reconstruction (`YM-1..YM-19`)**: Physical $`\sigma`$-mass gaps and unconditional finite-scale Wightman closure $`\Delta_{\text{phys}}(G, \ell_*) = \frac{b_0(G)(2\log\varphi)}{\ell_*} \in (0, \infty)`$ at every physical golden UV scale $`\ell_* > 0`$, **exact $`\mathbb{R}^4`$-from-$`\mathbb{C}`$ decomposition** $`\mathcal{S}(\mathbb{R}^4_+, \mathbb{C}) = \mathcal{S}(\mathbb{R}^4_+, \mathbb{R}) \oplus i\,\mathcal{S}(\mathbb{R}^4_+, \mathbb{R})`$ + $`\mathbb{C}`$-condensate cancellation onto `connSchwinger2` + **$4\mathrm{d}+1\mathrm{d}$ Schur-composite `OS2` reflection positivity, doubled glueball gap $`2m_0 > 0`$, & strict box cumulant $`U_4^{\text{box}} > 0`$** + **$R_5 \to 0^+$ fiber decoupling** & **100% lattice-free `CanonicalContinuumSpectralYM g`** (`DimensionalSeparation4Plus1.lean`, `YM-19`), concrete `SU(N)` Haar measure & Wilson loops (`CanonicalYangMillsObject.lean`, `YM-18`), **derived exponential correlation decay without assuming `os_clustering`** via Doeblin transfer-kernel contraction (`doeblin_markov_semigroup_exponential_decay`) and **infinite-volume Dobrushin Neumann-series decay** (`dobrushin_infinite_volume_exponential_decay`, $`18`$ plaquette neighbors in $`4\mathrm{D}`$ independently of $`L`$), **OS prefactor stripping** (`os_prefactor_stripping_clustering`, collapsing any $`C_0 e^{-s\Delta}`$ to $`1 \cdot e^{-t\Delta}`$), **exact golden RG step** $`\beta(a/\varphi) - \beta(a) = \Delta_\sigma(G)`$ (`golden_multiscale_rg_derives_continuum_decay_and_wightman_gap`, `MultiscaleRGMassGap.lean`), **Goodhart-proof Jaffe–Witten continuum $`\mathbb{R}^4`$ specification** on Mathlib's `SchwartzMap EuclidSpacetime4 ℂ` (`FaithfulJaffeWittenYMData`, `FaithfulClayClosure.lean`) with full $`E(4) = \mathbb{R}^4 \rtimes O(4)`$ action, **Osterwalder–Schrader Lemma 4.1 dyadic $`2^{k+1}`$ contraction** $`\|T_t x\| \le \|x\|`$, **Wick's theorem Gaussian barrier** (`ursellCumulant4 = 0` on all free/quasi-free fields even with $`\mu \ne 0`$), derived $`O(3)`$ unitaries on $`\mathcal{H}_{\text{phys}}`$, group-pinned $`(\dim\mathfrak{g}) c_{\text{AF}}`$ asymptotic freedom, **Chamseddine–Connes spectral-triple gauge & $`SO(4)`$ cutoff invariance** $`\mathrm{Tr}((U D U^\dagger)^m) = \mathrm{Tr}(D^m)`$, **constructive Lebesgue bosonic path-integral measure** $`0 < e^{-B_1}(\pi/c_{\text{UV}})^{d/2} \le Z_\Lambda < \infty`$ with exact `LinearIsometryEquiv` $`O(4)`$/gauge invariance $`\langle F \circ R\rangle_\Lambda = \langle F\rangle_\Lambda`$, **quartic Yang–Mills Ursell cumulant $`U_4(\lambda) < 0`$** via FTC Schwinger–Dyson, **Pauli–Villars $`(2\Lambda)^{-1} \to 0`$ ghost-defect vanishing & Tychonoff $`\Lambda_{\varphi(k)} \to \infty`$ simultaneous `O(4) + OS2` recovery** (`SpectralBosonicMeasure.lean`), **full Osterwalder–Schrader $`\to`$ Wightman Hilbert reconstruction** (`OSReconstruction.lean`), **exact continuum criticality/triviality/Gribov dichotomy theorems** (`fixed_contraction_continuum_dichotomy`, `ursell_strict_neg_triviality_dichotomy`, `peter_weyl_compact_holonomy_positivity_vs_gribov`), unconditional $`\sigma`$-continuum & $`\mathbb{R}_t \times S_R^3`$ Wightman closures for all compact simple $`G`$, $`2\mathrm{D}`$ $`a \to 0^+`$ Area-Law closure, and $`\varphi`$ KAM small-divisor summability.

---

## Separating Into a Standalone Git Repository

`lean-foundation/` has zero upward file imports into its parent workspace. Whenever you want to publish or maintain it as an independent repository, run from the parent repo root:

```powershell
git subtree split --prefix=lean-foundation -b lean-foundation-main
```

or simply initialize Git directly inside a clean copy of `lean-foundation/`.
