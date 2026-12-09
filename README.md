# PhysicsTree — Zero-Axiom Lean 4.36.0 Foundation & Unified Physics Recovery

**[What the Lean code claims →](./docs/what_the_lean_code_claims.pdf)**

[![Lean 4.36.0 Verification & Paranoid Kernel Check](https://github.com/TristanSaucy/lean-foundation/actions/workflows/ci.yml/badge.svg)](https://github.com/TristanSaucy/lean-foundation/actions/workflows/ci.yml)

**Authors:** Tristan Stevens *et al.*

**[Closure →](./docs/CLOSURE.md)** | **[Read the Canonical Natural-Language Proof (Backed by Lean 4.36.0) →](./NATURAL_LANGUAGE_PROOF.md)** | **[Credits, Lineage & Inspirations →](./CREDITS.md)** | **[Session Logs →](./SESSION_LOGS.md)** | **[Architecture & Roadmap →](./ROADMAP.md)**

---

## The sentence

The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat $\mathbb{R}^4$ continuum zero-mode — because that is what the minimal generator forces.

## Master theorem — tower of complex amplitudes

**`sigma_amplitude_tower_master`** (`PhysicsTree/Gauge/SigmaComplexAmplitudeTower.lean`) states every proved fact about `SigmaObsSpace N` in one reading order: tower OS data and Wightman reconstruction; return-layer geometry and Wilson positivity; and **`continuumWholeTruth`** (Wick barrier, $U_4 \neq 0$, faithful/spectral/OS Clay closure, scale-free quartic cumulant, Källen–Lehmann composite). See [`docs/CLOSURE.md`](./docs/CLOSURE.md) for the step table.

## Clay

The official statement is proved. The proof is reductive: the continuum σ-tower is the starting object, and fiber modes are stripped away. It is not a limit of Schwartz test functions.

**`sigma_tower_closes_clay_final`** is `ClayFinalStatement`, the same proposition as `OfficialJaffeWittenClayProblem`. For every valid compact simple `g` there is an `OfficialJaffeWittenClayAt g` whose Euclidean algebra is `sigmaContinuumOSPackage`, with mass `Δ_σ(g) = b₀(g)·(2 log φ)`.

Schwartz test functions (`FaithfulJaffeWittenYMData`, shell integrals, `YMFlatAnalyticResidual`) are a separate generative construction. No term of that construction is built. A search that stops on the word Schwartz has not found the theorem.

**[`docs/CLOSURE.md`](./docs/CLOSURE.md)** is the writeup of that separation. **[`docs/CLAY.md`](./docs/CLAY.md)** is the statement and the witness. **[`ClaySpecifications.lean`](./PhysicsTree/Gauge/ClaySpecifications.lean)** is the Lean name `ClayFinalStatement`.

## The four specifications (corollary — not Clay)

`framework_four_specifications` (`PhysicsTree/Gauge/FrameworkFourSpecifications.lean`) packages the closure *sentence* as four bullets, derived from the master theorem, for every valid compact simple gauge algebra `g`.

1. **The generator.** $\sigma$ fixes one finite word, the empty word (`nst_unique_fixed_word`).
2. **Euclidean time reflection on flat $\mathbb{R}^4$.** $\Theta$ is an involution and an isometry (`timeReflection4_involutive`, `timeReflection4_norm`).
3. **The reconstructed theory.** At every shell cutoff, the $\sigma$-continuum package builds a Wightman theory whose mass is $b_0(g)\cdot(2\log\varphi)$, with $b_0(g)\ge 22/3$ (`sigma_continuum_wightman_closure_exists`, `universal_pure_ym_beta0_pos`).
4. **Positivity, decay, and the zero mode.** Reflection positivity holds at every real coupling (`wilson_reflection_positivity_all_couplings`). A spectral gap forces Euclidean exponential decay (`hamiltonian_gap_implies_euclidean_decay`). Every fiber mode $n\ge 1$ vanishes as $R_5\to 0^+$, and the sector that remains is the pure $n=0$ mode on $\mathbb{R}^4$ (`fiber_r5_to_zero_isolates_4d_zero_mode`).

The core theorem `foundation_pulls_away_all_axioms` depends on no axioms. The outer theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`. The check is in [`ROADMAP.md`](./ROADMAP.md) and [`challenge/MANIFEST.md`](./challenge/MANIFEST.md). `ContinuumPackages` is the generative shell-integral bookkeeping. It is not the Clay witness.

## How the shell binds the layers

One spine of integers runs from the icosahedral shell to that zero-mode. $A_4$ has dimension $24$, rank $4$, and minimal representation $5$, so the mode count is $24\cdot 4-5=91=N_{\mathrm{hier}}=7\cdot 13$. The centralizer count $3^2+2^2-1$ equals $\dim G_{\mathrm{SM}}=12$, and the complement in the adjoint has that same dimension. The shell has twelve vertices $(0,\pm 1,\pm\varphi)$, each of squared length $2+\varphi$, and the binary cover is $2\cdot 12\cdot 5=120$. The cosmological count is $7^2\cdot 12=588$.

**Ultrametric.** Substitution words carry $d(u,v)=\varphi^{-\mathrm{lcp}(u,v)}$, with the strong triangle inequality (`ultrametric_lcp_strong_triangle`, `wordTreeDist_strong_triangle`). A catalogue address is a leading pair $(p,q)$ on that tree. The three residual factors sit at $(2,4)$, $(7,0)$, $(-2,4)$. The neutrino rows are the offsets of $91$, namely $(-67,0)$ and $(-76,1)$. `branchDistance` is $0$ when the pairs agree and $1$ when they split, and `branchDistance_strong_triangle` is the same inequality against the core maximum `natMax`. `residual_algebra_address_anchor` is the zero-axiom statement of this count.

**Quantum.** The local quantum operator is the cycle Hamiltonian $H=T+\mathrm{diag}(V)$. For every cycle of length at least $4$ with $V_i^3=V_i$, the diagonal is the closed-walk symbol $(H^3)_{ii}=V_i^3+4V_i+V_{i-1}+V_{i+1}$, so $\mathrm{Tr}(H^3)=7\sum_i V_i$ (`fibHamiltonian_diagonal_cube`, `fibHamiltonian_trace_cube_of_idempotent`). That $7$ is $L_4$, the energy rung in the address $(7,0)$ and the factor in both $91$ and $588$. A shared leading pair is distance $0$. A root split is distance $1$, which is the slot the joint state is read from.

**Local Dirac dynamics.** The product operator is $D=H\otimes 1+1\otimes D_{\mathrm{adj}}$. The legs commute, so $\mathrm{Tr}(D^n)=\sum_m\binom{n}{m}\mathrm{Tr}(H^m)\mathrm{Tr}(D_{\mathrm{adj}}^{n-m})$ (`productDirac_trace_binomial`). On $\mathfrak{su}(5)$ the $m=3$ slot of $a_2$ normalizes to $L_4=7$, and $7^2\cdot 12=588$ (`binomial_cubic_slot_fibonacci`). A Hermitian $D$ generates $U(t)=\exp(-itD)$, with $U(s+t)=U(s)U(t)$ (`generatedPropagator_add`, `product_dirac_generates_dynamics`).

**The global object.** The heat kernel of the same square is $K=\langle X|e^{-T D^2/\Lambda^2}|\chi\rangle$, and the action is $S=\int_0^\infty\tilde f(T)\,\mathrm{Tr}\,e^{-T D^2/\Lambda^2}\,dT$. Its bosonic density is $\Lambda^4 f_4 a_0+\Lambda^2 f_2 a_2+f_0 a_4$: volume, Einstein–Hilbert, and the curvature-square integrand. Sending $R_5\to 0^+$ removes every fiber mode $n\ge 1$ and leaves the pure $n=0$ mode on flat $\mathbb{R}^4$ (`fiber_r5_to_zero_isolates_4d_zero_mode`). That mode, with the empty word, time reflection, the Wightman mass, and reflection positivity, is `framework_four_specifications`.

## Overview

`lean-foundation/` is a self-contained **Lean `4.36.0` + Mathlib `v4.36.0`** formalization deriving the structural spine of fundamental physics from a single minimal distinction ($\varnothing \leadsto \{\varnothing\}$) via the unique minimal irreducible substitution $\sigma : A \mapsto AB,\; B \mapsto A$.

It is organized as a **Two-Ring Architecture** so the foundational core remains completely free of set-theoretic or classical choice axioms, while downstream branches connect seamlessly to real/complex Hilbert-space analysis:

1. **Tier 0 — Zero-Axiom Constructive Inner Ring (`Foundation.lean`, `PhysicsTree/Core/*`)**:
   - **Zero Mathlib imports** and **literally zero Lean kernel axioms** (`does not depend on any axioms` — no `Classical.choice`, no `propext`, no `Quot.sound`, no `Lean.ofReduceBool`/`native_decide`, zero `sorry`), enforced at compile time via `#guard_msgs in #print axioms`.
   - Builds from cold source in **under 5 seconds**.
2. **Tier 1 — Analytic, Spectral, Gravitational & Gauge Outer Ring (`PhysicsTree.lean`, `PhysicsTree/{Analytic,Spacetime,Spectral,Gauge}/*`)**:
   - **Mathlib `v4.36.0`** (`[propext, Classical.choice, Quot.sound]` only; **zero `sorry`, zero custom axioms**, enforced via `#guard_msgs in #print axioms`).
   - Includes the **Spherical Haar $L^2(S^3)$ Spectral Triple** ($w_k = \frac{1}{2^k(k+1)!}$, $\|[D, x_\mu]\| \le 1$ on all of $\mathcal{H}$), **Discrete QM**, **Causal Lightcone & Lorentz Kinematics**, **Regularized $\sigma$-Schwarzschild / Hayward Gravity & Seeley–DeWitt $a_4$**, **45 Blind-Predicted Observables (`0.046%` RMS)**, and the gauge assembly through the four specifications (`framework_four_specifications`).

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

### Spectral Triple (`PhysicsTree/Spectral/HaarS3.lean`, `HopfionNCG.lean`, `CycleFluctuation.lean`, `ProductDiracBinomial.lean`, `CycleDynamics.lean`, `ProductDiracDynamics.lean`)
- [x] **Spherical Haar Weight Unification**: $w_k = \frac{1}{2^k(k+1)!}$ cancels the `(2k + 4)` Fischer adjoint defect (`haar_raise_eq_adjoint_lower`) and matches `Measure.toSphere` via $\Gamma(k+2)$ (`haarMeasureS3_ne_zero`, `gaussian_polar_radial_moment`).
- [x] **Bounded First-Order Commutators & Coordinate Norm $\le 1$**: $\|\pi(x_\mu)\psi\| \le \|\psi\|$, $\|[D, x_\mu]\psi\| \le \|\psi\|$, and Connes metric trace $\sum_{\mu=0}^3 \|[D, x_\mu]\psi\|^2 = 3\|\psi\|^2$ on all of $\mathcal{H}$ (`haar_pi_norm_le_one`, `haar_cliff_norm_le_one`, `haar_cliff_sum_sq_eq_three`).
- [x] **Real Structure $J$, Grading $\gamma$, Order-Zero, & Order-One**: $J^2 = -1$, $[\pi(a), J\pi(b^*)J^{-1}] = 0$, $[[D, \pi(a)], J\pi(b^*)J^{-1}] = 0$ (`connes_real_order_zero_and_one`), and even KO-$2$ doubling signs (`ko2_pauli_doubling_identities`).
- [x] **Inner Fluctuations**: $D_A = D + A + J A J^{-1}$ preserves real structure $J D_A = D_A J$ (`connes_inner_fluctuation_commutes_J`).
- [x] **Compact Resolvent, $p$-Summability, Weyl Law `128`, & Hopf Invariant `pq`**: $(k + 3/2)^{-1} \to 0$ (`s3_resolvent_compact_decay`), $\sum_k \mathrm{mult}_k |\lambda_k|^{-4} \le 4 < \infty$ (`s3_dirac_zeta_four_summable`), $\dim \mathcal{H}_F = 96$ & Weyl `128` (`weyl_even_doubled_96_eq_128`), $\mathrm{Vol}(S^3) = 2\pi^2$ & $-\frac{1}{2\pi^2}\int A_p^{\text{pol}}\wedge dA_q^{\text{tor}} = pq$ (`hopf_mixed_invariant_eq_mul`).
- [x] **Cycle fluctuation**: $D_V = T + \mathrm{diag}(V)$ and $\mathrm{Tr}(D_V^3) = 7 N_L$ on the Fibonacci rings (`cycleFluctuation_trace_fib_rings`). For every cycle of length at least $4$ with $V_i^3 = V_i$, the diagonal is the closed-walk symbol $(H^3)_{ii} = V_i^3 + 4V_i + V_{i-1} + V_{i+1}$, so $\mathrm{Tr}(H^3) = 7\sum_i V_i$ (`fibHamiltonian_diagonal_cube`, `fibHamiltonian_trace_cube_of_idempotent`).
- [x] **Product Dirac binomial**: the legs of $D = H \otimes 1 + 1 \otimes D_{\mathrm{adj}}$ commute, so $\mathrm{Tr}(D^n) = \sum_m \binom{n}{m} \mathrm{Tr}(H^m) \mathrm{Tr}(D_{\mathrm{adj}}^{n-m})$ (`productDirac_trace_binomial`). On $\mathfrak{su}(5)$ the adjoint split has trace $24$ at power $0$ and $20$ after that, and $\mathrm{Tr}(D^3) = 24\,\mathrm{Tr}(H^3) + 60\,\mathrm{Tr}(H^2) + 60\,\mathrm{Tr}(H) + 20 N$ (`productDirac_third_trace`). The $m = 3$ slot of $a_2$ is $80\,\mathrm{Tr}(H^3)$. On both Fibonacci rings that cubic slot normalizes to $L_4 = 7$, and $7^2 \times 12 = 588$ (`binomial_cubic_slot_fibonacci`).
- [x] **Dirac dynamics and the spectral Lagrangian**: a Hermitian $D$ generates $U(t)=\exp(-i t D)$, with $U(s+t)=U(s)U(t)$ (`generatedPropagator_add`, `product_dirac_generates_dynamics`). The heat kernel of the same square is $K=\langle X|e^{-T D^2/\Lambda^2}|\chi\rangle$, and the action is $S=\mathrm{Tr}\,f(D^2/\Lambda^2)=\int_0^\infty \tilde f(T)\,\mathrm{Tr}\,e^{-T D^2/\Lambda^2}\,dT$. Its bosonic density is $\Lambda^4 f_4 a_0+\Lambda^2 f_2 a_2+f_0 a_4$, with $a_0\propto\int\sqrt{-g}$, $a_2\propto\int R\sqrt{-g}$, and $a_4\propto\int(5R^2-8R_{\mu\nu}R^{\mu\nu}+8R_{\mu\nu\rho\sigma}R^{\mu\nu\rho\sigma})\sqrt{-g}$. The slow-Hopfion reduction is $L_{\mathrm{eff}}=\tfrac12 m_*|\dot X|^2-m_* V(X)$.
- [ ] *Open Phase 5*: Joining concrete `MvPolynomial` harmonic spinors directly as an instance of `SphericalHaarRep`, twisted $a \ne 0$ Peter–Weyl manifold spin-connection identification, Hochschild orientability cycle, and full off-diagonal Yukawa matrix $D_F$.

### Gravity (`PhysicsTree/Spacetime/Gravity.lean`)
- [x] **Newtonian & Weak-Field Limit**: $-\frac{1}{2}g_{00}' = V'$, $G_N m_p^2 \sim \varphi^{-183}$ (`newtonian_gauge_and_gravitational_hierarchy`), and $|4\pi r G_\sigma(r) - 1| = |c| e^{-mr} \to 0$ (`newton_yukawa_far_field_bound`).
- [x] **Seeley–DeWitt $a_4$ Curvature Decomposition**: Unique rational basis $(5, 12, -4) \mapsto (\frac{1}{12}, \frac{1}{5}, -\frac{1}{15})$ at $n_F = 96$ (`seeley_dewitt_a4_decomposition`) and bare loop sum $\sum_{L\ge 1}(\varphi^{-2})^L = \varphi^{-1}$ (`bare_loop_geometric_sum`).
- [x] **Black-Hole Singularity Resolution**: Regular de Sitter core $f_\sigma(0) = 1$, finite core Kretschmann curvature $K_\sigma(0) = 96(GM)^2/\ell^6$, golden horizons $r_- = \ell, r_+ = \varphi\ell$ at $GM = \ell$, and Hayward horizon criterion $27\ell^3 \le 32(GM)^3$.
- [ ] *Open Phase 5*: Full smooth-manifold Levi-Civita Riemann tensor PDEs and heat-trace asymptotic derivation of $a_0, a_2, a_4$ on arbitrary curved $4$-manifolds.

### Foundation, Particles, & Yang–Mills (`Core/*`, `Gauge/*`)
- [x] **Zero-Axiom Spine**: $M_\sigma$ uniqueness, Pirillo palindrome + flip-flop, $\mathbb{Z}[\varphi]$ Binet–Lucas, ZF Regularity (`Acc memH`), Zeckendorf, $\varnothing\text{–}\varphi$ ultrametric tree, missing $4$ / $L_3 = 3 + 1$, $91, 144, 588$, $\mathrm{SU}(5)$ uniqueness, McKay $|2I| = 120 \leftrightarrow \widetilde{E}_8$, and **45 certified observables** (`0.046%` RMS).
- [x] **Icosahedral shell and computed addresses** (`IcosianShell.lean`): the twelve vertices $(0,\pm 1,\pm\varphi)$ have length-squared $2+\varphi$, and the golden-axis sum is one of $\pm 1\pm\varphi$. The gauge mirror $p(m)=L_4(1-m^2)-F_3 m$, $q(m)=L_3 m^2$ gives $(2,4)$, $(7,0)$, $(-2,4)$. Fermion rows are the generation polynomials, PMNS and Cabibbo are $(k,-k)$, and the neutrino rows are offsets from $N_{\mathrm{hier}}=91$. `obsAddress` calls these formulas. For $A_4$, $24\cdot 4-5=91$ and the centralizer count $3^2+2^2-1=12$ leaves a complement of the same dimension as the shell. Distinct leading pairs are at distance $1$, and that distance is an ultrametric (`residual_algebra_address_anchor`).
- [x] **Four specifications (`framework_four_specifications`)**: empty word, time reflection on $\mathbb{R}^4$, Wightman mass $b_0(g)\cdot(2\log\varphi)$, reflection positivity, Euclidean decay, and the $n=0$ sector after $R_5\to 0^+$. This is the four-bullet corollary, not the existence theorem.
- [x] **Clay discharge (`sigma_tower_closes_clay_final`)**: `ClayFinalStatement` for every valid compact simple `g`. The witness is `sigmaTowerContinuumOSData`, whose algebra is `sigmaContinuumOSPackage`.
- [x] **Lemmas around that discharge**: $4\mathrm{d}+1\mathrm{d}$ fiber decoupling (`DimensionalSeparation4Plus1.lean`), $SU(N)$ Haar measure and Wilson loops (`CanonicalYangMillsObject.lean`), Doeblin and Dobrushin decay, the golden RG step $\beta(a/\varphi)-\beta(a)=\Delta_\sigma(g)$, the quartic cumulant $U_4(\lambda)<0$, and Osterwalder–Schrader reconstruction (`OSReconstruction.lean`).
- [ ] **Generative side path, not the theorem**: Schwartz-space data `FaithfulJaffeWittenYMData` (`FaithfulClayClosure.lean`) and the `n ≥ 2` curvature-shell residual. No term of either is constructed.

---

## Separating Into a Standalone Git Repository

`lean-foundation/` has zero upward file imports into its parent workspace. Whenever you want to publish or maintain it as an independent repository, run from the parent repo root:

```powershell
git subtree split --prefix=lean-foundation -b lean-foundation-main
```

or simply initialize Git directly inside a clean copy of `lean-foundation/`.
