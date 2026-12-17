# PhysicsTree — Zero-Axiom Lean 4.36.0 Foundation & Unified Physics Recovery

**[What the Lean code claims →](./docs/what_the_lean_code_claims.pdf)**

[![Lean 4.36.0 Verification & Paranoid Kernel Check](https://github.com/TristanSaucy/lean-foundation/actions/workflows/ci.yml/badge.svg)](https://github.com/TristanSaucy/lean-foundation/actions/workflows/ci.yml)

**Authors:** Tristan Stevens *et al.*

**[Closure →](./docs/CLOSURE.md)** | **[Natural-Language Proof (Lean 4.36.0) →](./NATURAL_LANGUAGE_PROOF.md)** | **[σ Continuum & W0–W6 →](./docs/SIGMA_CONTINUUM_WIGHTMAN.md)** | **[Credits →](./CREDITS.md)** | **[Roadmap →](./ROADMAP.md)**

---

## The sentence

The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat $\mathbb{R}^4$ continuum zero-mode — because that is what the minimal generator forces.

---

## Top-Down Architecture: Minimal Generator $\sigma \implies$ Forced Spacetime Projections

The codebase is organized **top-down** rather than from a lattice upward:

1. **Origin (`Foundation.lean`, zero kernel axioms):** Everything starts at the minimal binary distinction $\varnothing \leadsto \{\varnothing\}$, which uniquely forces the substitution $\sigma : A \mapsto AB,\; B \mapsto A$ with matrix $M_\sigma = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ and its algebraic spine: the golden ring $\mathbb{Z}[\varphi]$, missing Fibonacci slot $4 = 3 + 1 = F_4 + F_2$, the hierarchy integers $(7, 13, 91, 12, 144, 588)$, unique Cartan embedding $A_4 = \mathrm{SU}(5) \to G_{\mathrm{SM}}$, and the $S^3$ spinor double cover $2I \leftrightarrow \widetilde{E}_8$.
2. **Forced Projections ("Residue" Geometries):** Euclidean $\mathbb{R}^4$ ($E(4) = \mathbb{R}^4 \rtimes SO(4)$, palindrome reflection $E_0$–$E_4$), Minkowski $\mathbb{R}^{3,1}$ (hyperbolic eigenvalue pair $(\varphi, -\psi)$ with $\varphi\psi = -1$, Poincaré covariance $W_0$–$W_6$), and the 4D non-abelian Wilson lattice are dual projections cast by $\sigma$, not separate starting assumptions.
3. **Why Lattice RG Crossover Is Not a Bottleneck for the Top-Down Route:** Both constructive routes reduce to the same route-agnostic target `ContinuumClayFrontier` (and its non-abelian sharpening `TrueYMContinuumClayFrontier`). Bottom-up lattice RG crossover (driving $\beta(a) \to \infty$ into the IR Dobrushin ball $\gamma_{\mathrm{IR}} < 1$) is required only for **Route A** (`ofLatticeFrontier`), whereas **Route B** (`ofTopDownSpectralLimit` / `QuarticDressedFrontierExtension`) operates directly on the continuum $\mathbb{R}^4$ and $\mathbb{R}^{3,1}$ shadows.

---

## 4-Layer Proof Map

| Layer | Entry Point | File | Axiom Audit | Status & Exact Scope |
|---|---|---|---|---|
| **1 — Zero-Axiom Core** | `foundation_pulls_away_all_axioms` | `Foundation.lean` | **0 axioms** (`does not depend on any axioms`) | **Proved.** $\sigma$ uniqueness, $\mathbb{Z}[\varphi]$, ZF Regularity (`Acc memH`), ultrametric tree, $4 = 3 + 1$, $(7, 13, 91, 12, 144, 588)$, $\mathrm{SU}(5)$ uniqueness, $2I \leftrightarrow \widetilde{E}_8$, and 45 blind observables (`0.046%` RMS). |
| **2 — Local $\sigma$-Tower & Legacy $N = 0$ Witness** | `sigma_tower_closes_clay_final` | `PhysicsTree/Gauge/SigmaTowerYmEquivalence.lean` | `[propext, Classical.choice, Quot.sound]` | **Proved.** Legacy $N = 0$ shell witness for `ClayFinalStatement` (`OfficialJaffeWittenClayAt`) with local gap $\Delta_\sigma(g) = b_0(g)\cdot(2\log\varphi)$ and `framework_four_specifications`. Explicitly **not** the 4D interacting continuum QFT ([`docs/CLAY.md`](./docs/CLAY.md)). |
| **3 — 4D Continuum & Lattice Master Closure** | `yang_mills_master_closure`, `constructive_qft_resummation_master`, `cell_coupled_polymer_4d_master`, `continuum_nonabelian_spectral_4d_master` & `golden_spectral_continuum_bridge_master` (wired into `sigma_continuum_wightman_facts`) | `YangMillsMasterClosure.lean`, `ConstructiveQFTResummation.lean`, `CellCoupledPolymer4D.lean`, `ContinuumNonAbelianSpectral4D.lean`, `GoldenSpectralContinuumBridge.lean` | `[propext, Classical.choice, Quot.sound]` | **Proved.** Unifies all 7 master pillars (4D Wilson lattice `OS1_lat`/`OS2_4D`/Dobrushin gap/$\mathbb{Z}_N$ confinement/$\mathrm{SU}(2)$ $U_4 = -1/16 < 0$; 4D classical non-abelian curvature & Bianchi identity; 4D Minkowski AF Källén–Lehmann $U_4 = 0$; 4D continuum $:\!\phi^2\!:$ $\operatorname{Re}(U_4) > 0$; 4D first-order $n = 4$ quartic-dressed `quarticDressedSchwinger4D` & `quarticDressedWightman4D` with same-field $\operatorname{Re}(U_4^{(\lambda)}) < 0$; exact trichotomy obstructions; and OS II forward-tube continuation + Streater–Wightman $W_0$–$W_6$ reconstruction), the constructive-QFT resummation engine (`nonPerturbativeQuarticField4D`, polymer $u_k \le (k-1)!\, R^k \implies E_0'$, exponential clustering, uniform negative $U_4$ ceilings, and $W_0$–$W_5$ / $\operatorname{Re}(U_4) < 0$ limit preservation), the finite phase-cell coupled 4D quartic witness (`CellCoupledPolymer4D.lean`), the pure-continuum zero-grid 4D non-abelian $\mathrm{SU}(N)$ spectral module (`ContinuumNonAbelianSpectral4D.lean`), **and** the 5-lemma golden-ratio spectral-cutoff continuum bridge (`GoldenSpectralContinuumBridge.lean`: KAM $\varphi^{-\alpha k}$ Cauchy convergence + `E0`/`E0'`, super-exponential heat-kernel RP defect decay & exact `OS2` heat-kernel AF regulator $G_{\Lambda_m}^{\mathrm{HK}} \to G_{\mathrm{KL}}$, exact 1-loop transmutation $\Lambda_m e^{-1/(b_0 g_m^2)} = \Delta_\sigma(g)$ & BRST Ward defect vanishing, uniform exponential clustering $\implies$ `E4`, and non-cancellation $\operatorname{Re}(U_4) \le -c_{\mathrm{ren}} < 0 \implies$ `IsInteracting4` promoting `GoldenSpectralContinuumBridge → PureContinuumSpectralYMLimit → TrueYMContinuumClayFrontier`). |
| **4 — Open Clay Millennium Frontier** | `TrueYMContinuumClayFrontier`, `QuarticDressedFrontierExtension`, `PolymerResummedFrontierBridge`, `CellRefinementContinuumLimit`, `PureContinuumSpectralYMLimit` & `GoldenSpectralContinuumBridge` | `ContinuumCompositeNonGaussian4D.lean`, `YangMillsMasterClosure.lean`, `ConstructiveQFTResummation.lean`, `CellCoupledPolymer4D.lean`, `ContinuumNonAbelianSpectral4D.lean`, `GoldenSpectralContinuumBridge.lean` | — | **Open Frontier.** Constructing an inhabitant for compact simple non-abelian $G$ (e.g. $\mathrm{SU}(2)$, $\mathrm{SU}(3)$) remains the open [Jaffe–Witten Clay Millennium Problem](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf). |

---

## End-to-End Hand-Off Pipeline & First-Order ($n = 4$) Nuance

In `PhysicsTree/Gauge/YangMillsMasterClosure.lean`, the top-down promotion pipeline into full Streater–Wightman QFT reconstruction is kernel-verified with zero `sorry`:

$$
\mathrm{QuarticDressedFrontierExtension} \xrightarrow{\mathrm{toTrueYMFrontier}} \mathrm{TrueYMContinuumClayFrontier} \xrightarrow{\mathrm{toContinuumClayFrontier}} \mathrm{ContinuumClayFrontier} \xrightarrow{\mathrm{reconstructFullQFT}} \text{Wightman QFT } (\Delta > 0)
$$

- **Non-Abelian Guardrails Inside `TrueYMContinuumClayFrontier`:**
  1. `negative_quartic_witness` requires a **same-field** strictly negative connected 4-point cumulant $\operatorname{Re}(U_4) < 0$ on nonnegative momentum-space tests, unconditionally ruling out both Gaussian/Wick fields ($U_4 = 0$, `no_gaussian_in_clay_frontier`) and free composite squares $:\!\phi^2\!:$ ($\operatorname{Re}(U_4) \ge 0$ for every scalar label $v_0 \in \mathbb{R}$, `compositeSqWightman_obstructs_same_field_negative_quartic` and `trueYM_W_ne_compositeSqWightman`).
  2. `hg : isValidCompactSimple g` inside `ContinuumClayFrontier` restricts strictly to compact **simple** non-abelian Lie algebras ($A_r\ (r \ge 1), B_r, C_r, D_r, G_2, F_4, E_6, E_7, E_8$, with $b_0(g) = \frac{11}{3} h^\vee(g) \ge \frac{22}{3}$), ruling out abelian $U(1)$ at the Cartan level alongside the proved 4D continuum non-abelian geometry (`UnifiedSigmaYMArchitecture.classical_ym_geometry`: $F_{\mu\nu}(A^g) = g F_{\mu\nu}(A) g^{-1}$, $\operatorname{Tr}(F^2)$ invariance, $D_\lambda F_{\mu\nu} + D_\mu F_{\nu\lambda} + D_\nu F_{\lambda\mu} = 0$).
- **First-Order ($n = 4$) Contact-Dressing Nuance:** `quarticDressedSchwinger4D` and `quarticDressedWightman4D` use `addAtFour`, an exact first-order ($n = 4$) connected contact dressing built from `quarticYMUrsell4 lam < 0` that leaves $n = 2$ and $n \ge 6$ Gaussian. This proves $E_0, E_1, E_3$ (Euclidean), $W_0$–$W_3$ and `WightmanHasMassGap` at $\Delta_\sigma(g)$ (Minkowski), and same-field $\operatorname{Re}(U_4^{(\lambda)}) < 0$ unconditionally—while cleanly isolating the remaining all-order non-perturbative obligations ($n \ge 6$ connected resummation, all-$n$ mixed-degree Borchers positivity $W_4$/$E_2$, spacelike microcausality $W_5$, clustering $E_4$/$W_6$, and uniform factorial growth bounds $E_0'$ as the UV cutoff $\Lambda \to \infty$) inside `QuarticDressedFrontierExtension`.

---

## The four specifications (corollary — not Clay)

`framework_four_specifications` (`PhysicsTree/Gauge/FrameworkFourSpecifications.lean`) packages the closure *sentence* as four bullets for every valid compact simple gauge algebra `g` (see [`docs/CLOSURE.md`](./docs/CLOSURE.md)):

1. **The generator.** $\sigma$ fixes one finite word, the empty word (`nst_unique_fixed_word`).
2. **Euclidean time reflection on flat $\mathbb{R}^4$.** $\Theta$ is an involution and an isometry (`timeReflection4_involutive`, `timeReflection4_norm`).
3. **The reconstructed tower.** At every shell cutoff, the local Hilbert-space record has gap $b_0(g)\cdot(2\log\varphi)$ with $b_0(g) \ge 22/3$ (`sigma_continuum_wightman_closure_exists`, `universal_pure_ym_beta0_pos`).
4. **Positivity, decay, and the zero mode.** Reflection positivity holds at every real coupling (`wilson_reflection_positivity_all_couplings`); a spectral gap forces Euclidean exponential decay (`hamiltonian_gap_implies_euclidean_decay`); and every fiber mode $n \ge 1$ vanishes as $R_5 \to 0^+$, leaving the pure $n = 0$ mode on $\mathbb{R}^4$ (`fiber_r5_to_zero_isolates_4d_zero_mode`).

## How the shell binds the layers

One spine of integers runs from the icosahedral shell to that zero-mode. $A_4$ has dimension $24$, rank $4$, and minimal representation $5$, giving $24 \cdot 4 - 5 = 91 = N_{\mathrm{hier}} = 7 \cdot 13$. The centralizer count $3^2 + 2^2 - 1 = 12 = \dim G_{\mathrm{SM}}$ matches both the adjoint complement and the twelve icosahedral vertices $(0, \pm 1, \pm\varphi)$ of squared norm $2 + \varphi$, with spinor double cover $2 \cdot 12 \cdot 5 = 120 = |2I|$ and cosmological exponent $7^2 \cdot 12 = 588$.

- **Ultrametric:** Words carry $d(u, v) = \varphi^{-\mathrm{lcp}(u, v)}$ obeying the strong triangle inequality (`ultrametric_lcp_strong_triangle`, `wordTreeDist_strong_triangle`). Leading catalogue pairs $(p, q)$ sit on that tree (`residual_algebra_address_anchor`).
- **Quantum:** On any cycle of length $\ge 4$ with $V_i^3 = V_i$, $(H^3)_{ii} = V_i^3 + 4 V_i + V_{i-1} + V_{i+1}$ gives $\operatorname{Tr}(H^3) = 7 \sum_i V_i$ (`fibHamiltonian_trace_cube_of_idempotent`).
- **Local Dirac dynamics:** $D = H \otimes 1 + 1 \otimes D_{\mathrm{adj}}$ splits binomially (`productDirac_trace_binomial`), normalizing the $m = 3$ slot of $a_2$ to $L_4 = 7$ ($7^2 \cdot 12 = 588$), and generates $U(t) = \exp(-i t D)$ (`product_dirac_generates_dynamics`).
- **Global heat trace & stripping:** The heat kernel $K = \langle X | e^{-T D^2/\Lambda^2} | \chi \rangle$ gives bosonic density $\Lambda^4 f_4 a_0 + \Lambda^2 f_2 a_2 + f_0 a_4$; sending $R_5 \to 0^+$ removes every $n \ge 1$ fiber mode and isolates the pure $n = 0$ mode on flat $\mathbb{R}^4$.

---

## Quick Start: How to Build and Run

### Prerequisites
- [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`)
- `git` on `PATH`

### Option A — One-Command Windows Setup & Full Printout

```powershell
powershell -ExecutionPolicy Bypass -File scripts\setup_v436.ps1
# Or fast Zero-Axiom Core only (< 5s, no Mathlib cache required):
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

> **Windows SSL Note:** If corporate or antivirus HTTPS inspection intercepts GitHub or `cache.mathlib.org`, set `$env:CURL_SSL_NO_REVOKE = "1"` and `$env:GIT_SSL_NO_VERIFY = "true"` before `lake update` (handled automatically by `scripts/setup_v436.ps1`).

---

## Feature Checklist

### Spectral Triple (`PhysicsTree/Spectral/*`)
- [x] **Spherical Haar Weight Unification (`HaarS3.lean`):** $w_k = \frac{1}{2^k(k+1)!}$ cancels the $(2k + 4)$ Fischer adjoint defect (`haar_raise_eq_adjoint_lower`), matches `Measure.toSphere` via $\Gamma(k+2)$, and gives uniform bounds $\|\pi(x_\mu)\| \le 1$, $\|[D, x_\mu]\| \le 1$, and $\sum_{\mu=0}^3 \|[D, x_\mu]\psi\|^2 = 3\|\psi\|^2$.
- [x] **Connes Spectral Triple & Hopf Linking (`HopfionNCG.lean`):** $J^2 = -1$, Order-Zero/One, inner fluctuations $J D_A = D_A J$, compact resolvent $(k + 3/2)^{-1} \to 0$, $|D|^{-4}$ summability, $\dim \mathcal{H}_F = 96$ & Weyl `128`, $\operatorname{Vol}(S^3) = 2\pi^2$, and $-\frac{1}{2\pi^2}\int A_p^{\mathrm{pol}} \wedge dA_q^{\mathrm{tor}} = pq$ recovering $91$ and $588$.
- [x] **Product Dirac Binomial & Unitary Dynamics (`CycleFluctuation.lean`, `ProductDiracBinomial.lean`, `CycleDynamics.lean`, `ProductDiracDynamics.lean`):** $\operatorname{Tr}(H^3) = 7\sum_i V_i$, binomial trace split, $U(t) = \exp(-i t D)$, and spectral-action density $\Lambda^4 f_4 a_0 + \Lambda^2 f_2 a_2 + f_0 a_4$.
- [ ] *Open further structure:* concrete `MvPolynomial` harmonic-spinor instance of `SphericalHaarRep`, twisted manifold spin-connection identification, Hochschild orientability cycle, and full off-diagonal Yukawa matrix $D_F$.

### Gravity (`PhysicsTree/Spacetime/Gravity.lean`)
- [x] **Newtonian Limit, Seeley–DeWitt $a_4$, & Nonsingular Golden Horizons:** $-\frac{1}{2}g_{00}' = V'$, $G_N m_p^2 \sim \varphi^{-183}$, unique basis $(5, 12, -4) \mapsto (\frac{1}{12}, \frac{1}{5}, -\frac{1}{15})$ at $n_F = 96$, finite de Sitter core $f_\sigma(0) = 1$, $K_\sigma(0) = 96(GM)^2/\ell^6$, golden horizons $r_- = \ell, r_+ = \varphi\ell$ at $GM = \ell$, and Hayward criterion $27\ell^3 \le 32(GM)^3$.
- [ ] *Open further structure:* curved $4$-manifold Levi-Civita Riemann tensor PDEs and heat-trace asymptotic derivation of $a_0, a_2, a_4$.

### Foundation, Particles, & 4D Yang–Mills (`Core/*`, `Gauge/*`)
- [x] **Zero-Axiom Spine (`Foundation.lean`):** $M_\sigma$ uniqueness, Pirillo palindrome + flip-flop, $\mathbb{Z}[\varphi]$ Binet–Lucas, ZF Regularity (`Acc memH`), Zeckendorf, $\varnothing\text{–}\varphi$ ultrametric, missing $4 = 3 + 1$, $(7, 13, 91, 12, 144, 588)$, $\mathrm{SU}(5)$ uniqueness, McKay $2I \leftrightarrow \widetilde{E}_8$, and 45 blind observables (`0.046%` RMS).
- [x] **Legacy Local $\sigma$-Tower & Four Specifications (`FrameworkFourSpecifications.lean`, `SigmaTowerYmEquivalence.lean`):** `framework_four_specifications` and `sigma_tower_closes_clay_final` (`ClayFinalStatement` at $N = 0$).
- [x] **4D Continuum & Lattice Master Closure (`YangMillsMasterClosure.lean`, `SigmaContinuumWightman.lean`):** all 7 pillars of `yang_mills_master_closure` — 4D Wilson lattice `OS1_lat`/`OS2_4D`/`LatticeYMHilbert`/Dobrushin gap/$\mathbb{Z}_N$ confinement/$\mathrm{SU}(2)$ $U_4 = -1/16 < 0$/Peierls & Balaban free-energy bounds; 4D classical non-abelian curvature & Bianchi identity; 4D Minkowski AF Källén–Lehmann ($U_4 = 0$); 4D continuum $:\!\phi^2\!:$ ($\operatorname{Re}(U_4) > 0$); 4D Euclidean & Minkowski quartic-dressed hierarchies (`quarticDressedSchwinger4D`, `quarticDressedWightman4D`) with same-field $\operatorname{Re}(U_4^{(\lambda)}) < 0$ at $n = 4$; trichotomy obstructions; OS II Wick holomorphicity; and full Streater–Wightman $W_0$–$W_6$ reconstruction.
- [x] **Constructive-QFT Resummation, All-$n$ Positivity, $E_0'$ & Negative-$U_4$ Persistence (`ConstructiveQFTResummation.lean`):** all-order $n \in \mathbb{N}$ `nonPerturbativeQuarticField4D` on smooth 4D radial balls ($E_0 + E_0' + SO(4) + \text{all-}n\ E_2 + \text{all-}n\ W_4 + E_3 + W_3 + W_5 + \text{same-field}\ \operatorname{Re}(U_4) < 0$, IR-pinned around $0$); polymer cumulant resummation ($u_k \le (k-1)!\, R^k \implies a_n \le n!\,(2R)^n \to E_0'$); exponential cross-cluster decay $\to$ factorization; uniform negative ceiling $\mathrm{quarticYMUrsell4}(\lambda) \le -c_0 < 0$ on compact $[\lambda_{\min}, \lambda_{\max}] \subset (0, \infty)$; limit preservation of $W_0$–$W_5$, `WightmanHasMassGap`, and $\operatorname{Re}(U_4) \le -c < 0$; and upgraded bridge `PolymerResummedFrontierBridge → TrueYMContinuumClayFrontier`.
- [ ] **Open Clay Millennium Frontier (`TrueYMContinuumClayFrontier` / `PolymerResummedFrontierBridge`):** combining all-order polymer resummation, uniform $E_0'$, all-$n$ mixed-degree $E_2$/$W_4$, and persistent same-field $\operatorname{Re}(U_4) < 0$ with **full 4D translation invariance, spatial clustering ($E_4$/$W_6$), and quantized non-abelian $\mathrm{SU}(N)$ gauge dynamics** as $\Lambda \to \infty$ (or Route A lattice UV stability + UV-to-IR crossover into $\gamma_{\mathrm{IR}} < 1$).

---

## Separating Into a Standalone Git Repository

`lean-foundation/` has zero upward file imports into its parent workspace:

```powershell
git subtree split --prefix=lean-foundation -b lean-foundation-main
```
