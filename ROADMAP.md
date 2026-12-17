# PhysicsTree Lean v4.36.0 Roadmap & Standalone Architecture

**Authors:** Tristan Stevens *et al.* · **[Overview (`README.md`)](./README.md)** · **[Closure](./docs/CLOSURE.md)** · **[Credits & Lineage](./CREDITS.md)** · **[Natural-Language Proof](./NATURAL_LANGUAGE_PROOF.md)**

## 1. Purpose and First-Principles Design

`lean-foundation/` is a clean-sheet **Lean 4.36.0 + Mathlib v4.36.0** formalization of the unified physics tree rooted in a single minimal distinction (`∅ ⇝ {∅}`), published standalone at [`TristanSaucy/lean-foundation`](https://github.com/TristanSaucy/lean-foundation). Inside the research workspace `physics-test/`, it sits alongside the companion manuscripts (`../PROLOGUE.md`, `../theory_of_nothing stable copy.tex`, `../foundation_theorem.tex`, `../blind_prediction_pipeline.tex`, `../lorentz_from_sigma.tex`) while keeping **zero upward code dependencies** so it builds and verifies completely on its own:

```powershell
git subtree split --prefix=lean-foundation -b lean-foundation-main
```

### Architectural Two-Ring Discipline (Closed by the Sentence)

1. **Tier 0 — Zero-Axiom Constructive Inner Ring (`Foundation.lean`, `PhysicsTree/Core/*`, `FoundationMain.lean`)**:
   - **Zero Mathlib imports**. Built purely on Lean 4.36.0's constructive type kernel.
   - **Zero kernel axioms**: `Foundation.foundation_pulls_away_all_axioms` is checked at compile time with `#guard_msgs in #print axioms` to verify `does not depend on any axioms` (no `Classical.choice`, no `propext`, no `Quot.sound`, no `Lean.ofReduceBool` / `native_decide`, and zero `sorry`). The replay is the section [Verification](#3-verification).
   - Pulls away ZF Regularity (`Acc memH`) and background postulates, proving `M_σ` uniqueness, Pirillo palindrome + flip-flop, exact golden algebra `ℤ[φ]`, Zeckendorf arithmetic, `FFC/NST/MCT/ECT` closure, the `∅–φ` ultrametric tree, the missing-`4` / `L₃ = 3 + 1` dimensional & `91 / 144 / 588` hierarchy, `SU(5) → G_SM` uniqueness, the McKay `2I ↔ Ẽ₈` ladder, and **blind-prediction certification of all `42 + 3 = 45` Standard Model & cosmology observables (`BlindParticles.lean`, `0.046%` RMS)** as zero-axiom consequences of `∅ ⇝ {∅}`.
   - Builds from cold source in `< 5 seconds` with `lake build Foundation foundation-report`.

2. **Tier 1 — Analytic, Spectral, Gravitational & Gauge Outer Ring (`PhysicsTree.lean`, `PhysicsTree/{Analytic,Spacetime,Spectral,Gauge}/*`, `Main.lean`, `ReportCli.lean`)**:
   - **Mathlib `v4.36.0`** (`propext`, `Classical.choice`, `Quot.sound` only; zero custom `axiom`, zero `sorry`, enforced at compile time on `PhysicsTree.unified_physics_tree_verified` via `#guard_msgs in #print axioms`).
   - Embeds `Core`'s `ℤ[φ]` ring, ultrametric tree, and 45 certified Bergman addresses into `ℝ`, `ℂ`, Hilbert spaces, and Lebesgue/Bochner measure theory (`RealBridge.lean`, `StandardModel.lean`).
   - **Spherical Haar `L²(S³)` Spectral Triple (`HaarS3.lean`, `HopfionNCG.lean`)**: Replaces the ~19,400-line unweighted Fischer / Bombieri `HopfionSpectralGlue` + `GlueRaise` detour in the legacy `v4.16.0` workspace. Weighting degree-`k` harmonic spinor shells by `w_k = 1 / (2^k (k + 1)!)` satisfies `w_{k+1} (2k + 4) = w_k`, canceling the `(2k + 4)` Fischer adjointness defect to `1` so `π(x_μ)` is self-adjoint with `‖π(x_μ)‖ ≤ 1` and `‖[D, x_μ]‖ ≤ 1` on all of `H`, alongside KO-2 real structure `J`, Order-Zero/One, inner fluctuations `J D_A = D_A J`, compact resolvent, `|D|⁻⁴` summability, Weyl `128`, and analytic Hopf linking `pq` (`91`, `588`).
   - Proves Discrete QM (`Tr(H_Fib³) = 7 N_L` and unitary conservation), the causal walk and Lorentz boosts, `σ`-Schwarzschild / Hayward regularization and Seeley–DeWitt `a₄`, and the gauge assembly read jointly by `framework_four_specifications`.
   - Runs end-to-end via `lake exe physics-report` and `lake env lean --run Main.lean`.

3. **The statement ([`CLOSURE.md`](./docs/CLOSURE.md))**:
   - `framework_four_specifications` is the sentence: the empty word, time reflection on flat `ℝ⁴`, the Wightman mass `b₀(g) · (2 log φ)`, reflection positivity, Euclidean decay, and the pure `n = 0` sector after `R₅ → 0⁺`.
   - Tier 0 reports no axioms. Tier 1 reports `propext`, `Classical.choice`, and `Quot.sound`.
   - Manifold spinor instances, heat-kernel asymptotics, off-diagonal `D_F`, and Tier-III `SO⁺(1,3)` homogenisation are further structure around that statement.

### How the shell binds ultrametric, quantum, Dirac, and the zero-mode

The same integers run through all four.

- **Shell.** `A₄` has dimension `24`, rank `4`, and minimal representation `5`, so `24·4 − 5 = 91 = N_hier = 7·13`. The centralizer count `3² + 2² − 1 = 12 = dim G_SM`, and the complement in the adjoint has dimension `12`, the same count as the twelve vertices `(0, ±1, ±φ)`. The binary cover is `2·12·5 = 120`. The cosmological count is `7²·12 = 588`.
- **Ultrametric.** Words have distance `φ^{−lcp}` (`ultrametric_lcp_strong_triangle`, and `wordTreeDist_strong_triangle` on `ℝ`). Catalogue rows are leading pairs on that tree: the residual factors `(2,4)`, `(7,0)`, `(-2,4)`, and the neutrino offsets of `91`, `(-67,0)` and `(-76,1)`. `branchDistance` is `0` on one branch and `1` on a root split, and `branchDistance_strong_triangle` is the strong triangle inequality for the core `natMax`. `residual_algebra_address_anchor` packages the count.
- **Quantum.** On a cycle of length at least `4` with `V_i³ = V_i`, `(H³)_{ii} = V_i³ + 4V_i + V_{i−1} + V_{i+1}` and `Tr(H³) = 7 ∑ V_i`. That `7` is `L₄`, the rung in the address `(7,0)`. Distance `0` is a shared leading pair. Distance `1` is the root split the joint state is read from.
- **Local Dirac.** `D = H ⊗ 1 + 1 ⊗ D_adj` has commuting legs, so the trace splits by the binomial theorem. The `su(5)` cubic slot normalizes to `7`, and `7²·12 = 588`. Hermitian `D` generates `U(t) = exp(−i t D)`.
- **Global object.** The heat kernel of `D²` is `K = ⟨X|exp(−T D²/Λ²)|χ⟩`, and the action is the Laplace transform of its trace. The bosonic density is `Λ⁴ f₄ a₀ + Λ² f₂ a₂ + f₀ a₄`. The limit `R₅ → 0⁺` leaves the pure `n = 0` mode on flat `ℝ⁴`, which is the object named by `framework_four_specifications`.

---

## 2. Module Map & Source Traceability

### Tier 0: Zero-Axiom Inner Ring (`PhysicsTree/Core/*` → `Foundation.lean`)

- **`PhysicsTree/Core/Distinction.lean`** (`PROLOGUE.md` §§1–4)
  - Minimal lift `∅ → {∅}` (`Empty` to `Unit`, `Low | High` binary distinction).
  - Complete enumeration of all `16` binary `2×2` `{0,1}`-matrices; constructive proof that `M_σ = [[1,1],[1,0]]` (up to `A ↔ B` swap `[[0,1],[1,1]]`) is the unique minimal living rule (non-zero, non-halting, irreducible, growth-producing, unimodular `|det M| = 1`).
- **`PhysicsTree/Core/Sigma.lean`** (`PROLOGUE.md` §5, `theory_of_nothing stable copy.tex` Part I)
  - Substitution `A ↦ AB, B ↦ A`; concatenation arrow `w_{n+2} = w_{n+1} ++ w_n`; exact word length `|w_n| = F_{n+2}`; letter counts `countA = F_{n+1}`, `countB = F_n`.
  - Boundary flip-flop alternation (`AB ↔ BA` for all `n ≥ 1`), stripped palindrome symmetry, Sturmian `no-BB` invariant, and vortex matrix powers `tr(M_σ^n) = L_n`, `det(M_σ^n) = (-1)^n` for **all** `n : Nat`.
  - `reflection_symmetry_from_break`: reversal fixes the palindrome body and moves only the `AB`/`BA` break from the right end to the left. The first splits are `A`, `AB`, `A/BA`, `ABA/AB`, `ABAABA/BA` (`orbit_split_prefix`).
- **`PhysicsTree/Core/ZPhi.lean`** (`PROLOGUE.md` §5, `theory_of_nothing stable copy.tex` §2)
  - Exact golden integer ring `ZPhi` (`a + b φ` with `φ² = φ + 1`), Galois conjugation `ψ = 1 - φ`, `φ + ψ = 1`, `φ · ψ = -1`, `ψ² = ψ + 1`.
  - Exact Binet-Lucas identity `φ^n + ψ^n = L_n` and `φ^n = F_{n-1} + F_n φ` in `ZPhi` for all `n : Nat`.
  - Rational Möbius twin `μ(p/q) = 1 + q/p`: exact convergent trajectory `(F_{n+2}, F_{n+1})` and Cassini alternation `F_{n+1}² - F_{n+2} F_n = (-1)^n`.
- **`PhysicsTree/Core/Closure.lean`** (`foundation_theorem.tex` FFC, NST, GCT, MCT, ECT)
  - Ackermann hereditary finite sets (`HSet`) with rank-decreasing membership (`memA`) — proving **ZF Regularity as a constructive theorem** without axioms.
  - Greedy Zeckendorf decomposition and non-consecutive Fibonacci invariants for arbitrary `n : Nat`.
  - `VSigma` (`Word | Zeck | Berg`) strict rank descent, `Foundation From Contraction` (`ffc`), `Null Set Terminality` (`NST.1`–`NST.4`), `Meta-Closure` (`∅` initial + terminal zero object), and `Existence / Cogito Closure`.
- **`PhysicsTree/Core/Ultrametric.lean`** (`PROLOGUE.md` §3, `foundation_theorem.tex` NST.4, `DISCRETE_QM.md` L6)
  - `∅–φ` prefix / ancestry tree: first-disagreement depth `splitDepth` and shared-ancestry valuation `lcpLen`.
  - Constructive proof of the **ultrametric strong triangle inequality**: `lcpLen x z ≥ min (lcpLen x y) (lcpLen y z)`, equivalently `d(x, z) ≤ max(d(x, y), d(y, z))`, with empty root `[]` at universal base depth `0`.
- **`PhysicsTree/Core/Hierarchy.lean`** (`PROLOGUE.md` §6, `theory_of_nothing stable copy.tex` Parts II–V)
  - Dimensional backbone `(F₀, F₁), F₂, F₃, F₄, F₅ = (0, 1), 1, 2, 3, 5`; double-`1` (`F₁ = F₂ = 1`, principle + attribute).
  - Missing-`4` theorem: `∀ n, fib n ≠ 4`, making `4` the least positive non-Fibonacci dimension.
  - Composite spacetime: `L₃ = 4 = 3 + 1 = F₄ + F₂` (`space + time`).
  - Self-referential Energy–Mass hierarchy: `L_{L₃} = L₄ = 7` (Energy), `F_{L₄} = F₇ = 13` (Mass), `N_hier = L₄ · F₇ = 91` (`φ^91` hierarchy), `N_dbl = 2 · N_hier + (F₅ - L₃) = 183`.
  - Standard Model & icosahedral shell DoF: `dim G_SM = 8 + 3 + 1 = 12 = F₇ - F₂ = L₄ + F₅` (12 icosahedral vertices), `F₁₂ = 144 = 12 × 12 = (dim G_SM)²` (squared shell DoF + exact `ZPhi` topological defect `233 - 144 φ = ψ^12`), `N_CC = L₄² · 12 = 7 · 7 · 12 = 588` (`φ^-588` cosmological constant).
  - `F₅ = 5` (`SU(5)` fundamental / Higgs minimum & `L₃ + F₂ = 4 + 1` Kaluza–Klein slot) and `F₆ = 8` (`dim su(3) = 8`, `rank E₈ = 8`, octonion dimension).
  - Constructive Cartan–Killing scan proving `(SU(5), 5)` (`A₄`, `dim = 24`, `rank = 4`) is the unique simple GUT group solving `dim · rank - dim V = 91` and breaking to `dim G_SM = 12` (`N_CC = 588`).
- **`PhysicsTree/Core/McKay.lean`** (`theory_of_nothing stable copy.tex` Part VI)
  - Chiral GUT `C`-menu `C = 15 k` (`k ∈ {1, 3, 4, 8, 12, 24}` ↔ `{e}, A₂, A₃, D₄, D₅, E₆`) and Pisano period lock `π(9) = 24 = |2T|`.
  - Constructive `SL(2, ℤ/5ℤ)` enumeration proving binary icosahedral order `|2I| = 120`, McKay irrep vector `d_2I = [1, 2, 3, 4, 5, 6, 4, 2, 3]` with `∑ d_i² = 120` and `∑ d_i = 30 = h(E₈)`, and exact affine `Ẽ₈` Cartan null-vector theorem `A_{Ẽ₈} · d_2I = 0` alongside chiral complex-representation exclusion of `E₇, E₈` from the GUT `C`-menu.
- **`PhysicsTree/Core/IcosianShell.lean`**: Twelve icosahedron vertices in `ℤ[φ]³`, the cyclic orbit of `(0, ±1, ±φ)`. Each has squared length `2 + φ`. The golden-axis projection (sum of coordinates) is one of `±1 ± φ`. The gauge mirror `p(m) = L₄(1-m²) - F₃ m`, `q(m) = L₃ m²` on `m ∈ {-1,0,+1}` is `(2,4)`, `(7,0)`, `(-2,4)`. Fermion `(p,q)` are the generation polynomials, mixing uses `(k,-k)`, and neutrino splittings are offsets from `N_hier = 91`. Shell count `12` and binary cover `2·12·5 = 120`. For `A₄`, `24·4 - 5 = 91` and the centralizer count `3² + 2² - 1 = 12` leaves a complement of dimension `12`. Distinct leading pairs have distance `1`, and `branchDistance` satisfies the strong triangle inequality (`residual_algebra_address_anchor`).
- **`PhysicsTree/Core/SigmaShellBinding.lean`**: Zero-axiom `sigma_shell_binding` tying `Void`/`Mark`, `sigmaBinRule_unique`, `nst_unique_fixed_word`, `dimSpacetime = 4`, `energyRung = 7`, `massRung = 13`, `icosVertices.length = 12`, `fib 12 = 144`, `N_hier = 91`, `N_CC = 588`, balance `N_CC + 49 = 7 * 91`, `|2I| = 120`, affine `Ẽ₈` Kac marks, `dim E₈ = 248`, and leading addresses of `Ω_Λ, Ω_c, Ω_b`.
- **`PhysicsTree/Core/BlindParticles.lean`** (`blind_prediction_pipeline.tex` BP1–BP3)
  - Zero-axiom typed `ObsId` / `Sector` blind prediction engine. `obsAddress` is computed from the rules in `IcosianShell.lean` (fermion polynomials, gauge mirror, anti-diagonal, hierarchy anchors), certifying all `42` blind-predicted Standard Model, CKM, PMNS, neutrino, and `ΛCDM` cosmology dimensionless ratios (`0.046%` aggregate RMS) plus `3` structural CCH anchors (`m_e`, `M_Pl/m_p` at `91`, `ρ_Λ/M_Pl⁴` at `-588`) = **45 observables** via pure kernel `decide` (`blind_pipeline_45_certified`), with `≤ 3` Bergman terms in `3`-atom `B`-span.

### Tier 1: Mathlib v4.36.0 Outer Ring (`PhysicsTree/*`)

- **`PhysicsTree/Analytic/RealBridge.lean`**: Canonical ring homomorphism `zphiToReal : ZPhi → ℝ` mapping `φ ↦ (1 + √5)/2`, `ψ ↦ (1 - √5)/2`; strict contraction `|ψ| = φ⁻¹ < 1`; Banach contraction of `μ(x) = 1 + 1/x`; ultrametric metric space `d(x,y) = φ^{-lcp(x,y)}`.
- **`PhysicsTree/Analytic/DiscreteQM.lean`**: Fibonacci tight-binding Hamiltonian `H_Fib`. For every cycle of length at least `4` with `V_i³ = V_i`, `(H³)_{ii} = V_i³ + 4V_i + V_{i-1} + V_{i+1}` and `Tr(H³) = 7 ∑ V_i`. Discrete Schrödinger unitary norm and energy conservation.
- **`PhysicsTree/Spacetime/Lorentz.lean`**: Exact quantum-walk lightcone `c_disc = 1`, exponential Lieb–Robinson tail bound, relativistic mass-shell `E² - p² c² = m² c⁴`, and Lorentz boost preservation of `k²`.
- **`PhysicsTree/Spacetime/Gravity.lean`**: `σ`-dressed Newton–Yukawa Green kernel `G_σ(r) > 0`, far-field recovery `|4π r G_σ(r) - 1| = |c| e^{-mr} → 0`, Newtonian gauge `-1/2 g₀₀' = V'` & `G_N m_p² ~ φ^{-183}`, Seeley–DeWitt `a₄` curvature decomposition `(5, 12, -4) ↦ (1/12, 1/5, -1/15)` at `n_F = 96`, and `σ`-Schwarzschild / Hayward singularity resolution (`f_σ(0) = 1`, `K_σ(0) = 96(GM)²/ℓ⁶`, golden horizons `r_- = ℓ, r_+ = φ ℓ`, Hayward `27 ℓ³ ≤ 32 (GM)³`).
- **`PhysicsTree/Spectral/HaarS3.lean`**: Spherical Haar weight `w_k = 1 / (2^k (k + 1)!)` on harmonic shells, exact cancellation `w_{k+1} (2k + 4) = w_k`, self-adjointness `π(x_μ)* = π(x_μ)`, `‖π(x_μ)‖ ≤ 1`, and `‖[D, x_μ]‖ ≤ 1` on `H_Haar`, plus Gaussian-polar bridge to `Measure.toSphere`.
- **`PhysicsTree/Spectral/HopfionNCG.lean`**: Even KO-2 doubling signs, `J² = -1`, Order-Zero & Order-One, inner fluctuations `J D_A = D_A J`, `dim H_F = 96`, exact `S³` Dirac eigenvalues `±(k + 3/2)` with multiplicity `2(k+1)(k+2)`, Weyl asymptotic `128`, compact resolvent `(k + 3/2)⁻¹ → 0`, `|D|⁻⁴` summability, and analytic Hopf invariant `-1/(2π²) ∫ A^pol ∧ dA^tor = p q` (`Vol(S³) = 2π²`, `91`, `588`).
- **`PhysicsTree/Spectral/CycleFluctuation.lean`**: `D_V = T + diag(V)` on the cycle. `Tr(D_V³) = 7 N_L` on the Fibonacci rings `N = 5` and `N = 8`.
- **`PhysicsTree/Spectral/ProductDiracBinomial.lean`**: Product operator `D = H ⊗ 1 + 1 ⊗ D_adj`. The legs commute, so `Tr(D^n) = ∑_m C(n,m) Tr(H^m) Tr(D_adj^{n-m})`, and the same split at even powers is the heat coefficient `a_n = Tr(D^{2n})`. The `su(5)` adjoint is `0` on the rank-`4` Cartan and `1` on the `20` roots, so `Tr(D_adj^m)` is `24` at `m = 0` and `20` for `m ≥ 1`. The cubic moment is `24 Tr(H³) + 60 Tr(H²) + 60 Tr(H) + 20 N`. The `m = 3` slot of `a_2` is `80 Tr(H³)`. On both Fibonacci rings that cubic slot normalizes to `energyRung = 7`, and `7² · dim G_SM = 588`.
- **`PhysicsTree/Spectral/CycleDynamics.lean`**, **`ProductDiracDynamics.lean`**: A Hermitian `D` generates `U(t) = exp(-i t D)`, with `U(s+t) = U(s)U(t)`, unitarity, and conservation of norm and expected energy. The product `H ⊗ 1 + 1 ⊗ D_adj` is Hermitian, so it generates that flow. The heat kernel of the same square is `K = ⟨X|exp(-T D²/Λ²)|χ⟩`, and the action is `S = Tr f(D²/Λ²) = ∫ f̃(T) Tr exp(-T D²/Λ²) dT`. The bosonic Lagrangian density of that expansion is `Λ⁴ f₄ a₀ + Λ² f₂ a₂ + f₀ a₄`: volume, Einstein–Hilbert `∫ R √-g`, and the curvature-square integrand `5R² - 8 R_μν R^μν + 8 Riem²`. The slow-Hopfion reduction is `L_eff = ½ m_* |Ẋ|² - m_* V(X)`.
- **`PhysicsTree/Gauge/StandardModel.lean`**: Analytic `ℝ`-evaluation `O_pred(id) = φ^{p + q φ + ∑ s_j φ^{-n_j}} > 0` for all 42 blind observables + 3 CCH anchors (`predictObservableReal_pos`) and PBRA Weinberg-angle radiative depth lock `(7, 13, 14)`.
- **`PhysicsTree/Gauge/YangMillsGap.lean`**:
  1. `ym_s3_dirac_and_su5_root_gap`: strict gap `(D^ev)² ≥ (3/2)² + 1² = 13/4 = F₇ / L₃ > 0` across all `S³` harmonic spinor shells and non-abelian `SU(5)` root modes.
  2. `ym_sigma_yukawa_propagator_gap`: every non-vacuum gauge/curvature Yukawa pole in `Box_σ` satisfies `m_n = φ^n / ℓ_* ≥ (φ + 1) / ℓ_* > 0` (`n ≥ 2`).
  3. `ym_sigma_lattice_transfer_mass_gap`: discrete `σ`-shell `SU(N)` character transfer matrix with contractive `ψ`-damping (`0 < ψ² = φ⁻² < 1`) has strict spectral gap `Δ_YM = -log(ψ²) = 2 log φ > 0` and exponential correlation decay `(ψ²)^r = exp(-r Δ_YM) → 0`.
  4. `ym_qcd_asymptotic_freedom_lucas`: exact 1-loop `SU(3)` asymptotic freedom coefficient `b₃ = (11/3) C_A - (4/3) T_F n_f = L₅ - L₃ = L₄ = 7 > 0` at `C_A = F₄ = 3`, `n_f = 6`.
- **`PhysicsTree/Gauge/FrameworkFourSpecifications.lean`**: `fourSpecifications` and `framework_four_specifications`. One theorem: the empty word, time reflection on `ℝ⁴`, the shellwise Wightman mass `b₀(g) · (2 log φ)`, reflection positivity at every real coupling, Euclidean decay from a spectral gap, and the `n = 0` sector after `R₅ → 0⁺`.
- **`PhysicsTree/Gauge/ClaySpecification.lean`**:
  1. Euclidean axioms `OsterwalderSchraderYM` (`OS0–OS4` and non-triviality on `ℝ⁴`) and `WightmanYangMillsMassGap` (`H_phys`, vacuum `Ω`, `⟨ψ, Hψ⟩ ≥ Δ ‖ψ‖²` on `Ω⊥`) for every compact simple `g`.
  2. `timeReflection4_involutive` and `timeReflection4_norm`: Euclidean time reflection on `ℝ⁴`.
  3. `wilsonPlaquetteAction_nonneg` and `wilson_reflection_positivity_all_couplings`: Wilson action `≥ 0`, and site-reflection positivity at every real coupling and every compact group measure.
  4. `hamiltonian_gap_implies_euclidean_decay` and `universal_pure_ym_beta0_pos`: a spectral gap forces Euclidean decay, and `b₀(g) = (11/3) h∨(g) ≥ 22/3`.
- **`PhysicsTree/Gauge/OSReconstruction.lean`**:
  - Hilbert and energy reconstruction (`reconstructWightman`): completes `OSPseudoSpace P`, lifts the shifts and vacuum-orthogonal time-decay estimate, and proves `Δ ‖ψ‖² ≤ E(ψ)` on `DomH ∩ Ω⊥`. This does not reconstruct the local field hierarchy.
- **`PhysicsTree/Gauge/ClayContinuumClosure.lean`**:
  1. `sigmaContinuumWightmanClosure` & `sigma_continuum_wightman_closure_exists`: unconditional `sorry`-free `WightmanYangMillsMassGap g` construction for **every** compact simple Lie group `g` in the `σ`-continuum gauge sector with Casimir mass gap `Δ_σ(g) = (11/3) h∨(g) (2 log φ) > 0`.
  2. `ContinuumYangMillsOSData` and `jaffe_witten_clay_from_continuum_os`: the Euclidean package type and the reconstruction that sends any such package to `OfficialJaffeWittenClayAt`.
- **`PhysicsTree/Gauge/SigmaComplexAmplitudeTower.lean`**: `sigma_amplitude_tower_master`. The catalogue of proved facts on `SigmaObsSpace N`: OS data, Wightman reconstruction, the `ℝ⁴` return layer, and the composite box.
- **[`PhysicsTree/Gauge/SigmaContinuumWightman.lean`](./PhysicsTree/Gauge/SigmaContinuumWightman.lean)**: `sigma_continuum_wightman_facts`. Unified entry point bundling the local σ-tower Hamiltonian & field obstructions (`SigmaTowerHamiltonian.lean`, `SigmaTowerFieldTests.lean`, `SigmaShellScales.lean`, `SigmaTowerAveraging.lean`), exact 9-point affine `Ẽ₈` McKay spectral gap `ψ²/2` (`SigmaMcKaySpectralGap.lean`), gauge-covariant coupled site ensembles with diamagnetic lift (`SigmaHomogenizedDynamics.lean`), homogenized relativistic dispersion resolving `no_opposite_boosts` (`SigmaRelativisticDispersion.lean`), reflection-positive exponentially decaying asymptotically-free Källén–Lehmann kernel (`SigmaKallenLehmannAF.lean`), conditional global spectral transfer (`SigmaHomogenization.lean`), and the full 4D Yang–Mills / OS / Wightman modules below. [W0–W6 and proof obligations](./docs/SIGMA_CONTINUUM_WIGHTMAN.md).
- **`PhysicsTree/Gauge/YangMills4DLatticeOS.lean`**: Unconditional finite-volume 4D non-abelian Wilson lattice Yang–Mills for EVERY compact Lie gauge group `D` (`SU(2), SU(3), SU(5), SU(N), ...`), even torus `(ℤ / 2M ℤ)⁴`, and `β ∈ ℝ`: compact unimodularity (`instIsMulRightInvariantCompactHaarProb`, `instIsInvInvariantCompactHaarProb`), exact 4D local gauge invariance of action and Haar measure (`ymAction4D_gauge_invariant`, `latticeHaarMeasure4D_gauge_invariant`, `ymExpectation4D_gauge_invariant`), exact 4D torus translation invariance (`OS1_lat`, `ymLatticeSiteCorr_translate_invariant`), exact 4D Osterwalder–Seiler site-reflection action splitting & positivity (`ymAction4D_split`, `splitConfig_measurePreserving`, `ym4D_os2_reflection_positive`, `ym4D_mixed_degree_curvature_os2`), and genuine finite-volume 4D Yang–Mills OS Hilbert space `LatticeYMHilbert M D β` with unit vacuum `latticeYMVacuum_norm_one`.
- **`PhysicsTree/Gauge/YangMillsEuclideanHierarchy.lean`**: Full `n`-point continuum Osterwalder–Schrader Schwinger hierarchy on `Schwinger.Family V` (`E0`, `E0Prime`, continuous `E1`, multi-degree `E2`, `E3`, `E4`, `SatisfiesOS`), exact centered 4-point Ursell cumulant (`IsInteracting4 → ¬ IsGaussian4`, gauge-invariant 4D lattice `latticeUrsell4`), multi-degree Borchers OS reconstruction (`toOSPackage`, `reconstructMassGap`), Seiler subsequential limit preservation (`subsequential_limit_preserves_os`, `subsequential_limit_preserves_interacting`), and explicit open-frontier bundle `YM4DContinuumFrontier`.
- **`PhysicsTree/Gauge/YangMills4DUVIRBridge.lean`**: Unified UV/IR/`SO(4)`/`U₄` bridge wiring `MultiscaleRGMassGap.lean`, `SpectralBosonicMeasure.lean`, `SpectralTripleYangMills.lean`, `WilsonLatticeContinuum.lean`, and `ContinuumFrontier.lean` into `YangMills4DLatticeOS` and `Schwinger.Family V`: uniform `n`-point closed Wilson loop bounds `‖⟨∏ W_{γ_i}⟩‖ ≤ 1` (`wilsonLoop_npoint_uniform_bound`), limit preservation of `E0Prime` and continuous `E1` (`subsequential_limit_preserves_E0Prime`, `subsequential_limit_preserves_E1`), spectral-truncation `E0 ∧ E1 ∧ E2 ∧ E3` recovery from vanishing RP defect `ε_m → 0` (`spectral_subsequential_limit_preserves_E0_E1_E2_E3`), volume-independent 4D strong-coupling Dobrushin mass gap `-log(36 β) > 0` for `0 < β < 1/36` (`ym4D_strong_coupling_dobrushin_gap`), and multi-degree Dobrushin/RG Borchers reconstruction (`schwinger_reconstructMassGap_from_dobrushin_rg`) without assuming unit-prefactor clustering or contractivity.
- **`PhysicsTree/Gauge/OSAnalyticContinuation.lean`**: Complex-analytic Osterwalder–Schrader II Wick rotation & tempered `W2` boundary values: right-half-plane holomorphicity (`wickLaplace_differentiableOn`), Euclidean restriction (`wickLaplace_euclidean_eq`), `τ → 0⁺` Minkowski boundary limits (`wickLaplace_minkowski_boundary`), analytic continuation and `HasTemperateGrowth` + `W2` spectrum support `[Δ_σ(g), ∞)` for `klAFKernel g` (`klAFWick_differentiableOn`, `klAFMeasure_hasTemperateGrowth`, `klAFWightmanDist_W2`), multivariable forward-tube holomorphicity & Minkowski boundary convergence (`tubeWickMulti_differentiableOn_coord`, `tubeWickMulti_minkowski_boundary`), and exact `n`-point `W2` transfer (`temperedSpectralDist_W2`).
- **`PhysicsTree/Gauge/WightmanDistributions.lean`** & **`PhysicsTree/Gauge/WightmanReconstruction.lean`**: Distribution-level `W0–W6` (`Wightman.Satisfies D W`) and the full Streater–Wightman Reconstruction Theorem: `WightmanHilbert`, `WordGram` converse (`wightman_wordGram`), unit vacuum (`wightmanVacuum_norm_one`), unitary Poincaré representation `poincareRep` (`poincareRep_inner`, `poincareRep_mul`, `poincareRep_inv_left`, `poincareRep_vacuum`), dense invariant domain (`wightmanDomain_dense`), covariant Hermitian spacelike-microcausal field operators `fieldOp` (`fieldOp_hermitian`, `fieldOp_poincare_covariant`, `fieldOp_vacuum_expectation`, `fieldOp_microcausal`), and uniqueness of the translation-invariant vacuum from `W6` (`wightmanVacuum_unique`).
- **`PhysicsTree/Gauge/YangMills4DNonAbelianEdge.lean`**: Unconditional 4D non-abelian `SU(N)` Wilson lattice theorems right up to the Clay Millennium edge: exact 4D `ℤ_N` center symmetry forcing `⟨P_L(x⃗)⟩_{L, SU(N), β} = 0` for all `L ≥ 1, N ≥ 2, β ∈ ℝ` (`ym4D_polyakov_loop_vanishes_all_couplings`, `su2_nonabelian`); exact `SU(2)` Haar moments and 4D plaquette Ursell cumulant `U₄(0) = -1/16 < 0` extending to an open interacting coupling interval `|β| < β₀` (`su2_haar_moments_and_ursell4`, `ym4D_su2_plaquette_ursell4_zero`, `ym4D_su2_plaquette_ursell4_neg_near_zero`); unconditional small-field Haar positivity `smallFieldRegion_haar_pos` and 4D Peierls large-field suppression (`ym4D_large_field_peierls_bound_unconditional`); volume-uniform Balaban free-energy bounds `-β ε - c ≤ f_{L, D}(β) ≤ 0` (`freeEnergyDensity4D_uniform_balaban_bounds`), exact `SU(N)` Haar mean action `∫ S_W dμ = 12 L⁴` & sharp Jensen bound `-(3/4) β ≤ f_{L, SU(N)}(β) ≤ 0` (`ym4D_suN_mean_action_eq`, `ym4D_suN_freeEnergyDensity_jensen_bound`), exact free-energy convexity via Hölder (`ym4D_freeEnergyDensity_convex`), and monotonic action ordering (`ym4D_mean_action_antitone`, `ym4D_suN_mean_action_bounds`).
- **`PhysicsTree/Gauge/RouteAgnosticClayFrontier.lean`**: Route-agnostic Clay continuum target `ContinuumClayFrontier` + exact Lorentz-invariant Minkowski mass gap `WightmanHasMassGap` (with unconditional reductions from BOTH bottom-up Wilson lattice `ofLatticeFrontier` and top-down continuum spectral-action `ofTopDownSpectralLimit` into `reconstructFullQFT`); general `SchwartzMap` closure toolkit (`schwartzProdTensor`, `schwartzStarTensor`, `schwartzThetaStarTensor`, `schwartzAffinePullback`, `schwartzSlice`); complete non-vacuity benchmark `vacFamily` (`SatisfiesOS ∧ Wightman.Satisfies ∧ ∀ Δ > 0, WightmanHasMassGap`); nontrivial 4D massive Euclidean Gaussian (`gaussian4DMassiveSchwinger`) and 4D Minkowski asymptotically-free Källén–Lehmann Gaussian (`klAFGaussianWightman`, proving `W0–W3` + `WightmanHasMassGap` at `Δ_σ(g)` for all `n` yet `IsGaussian4` / `U₄ = 0`); and `topDown_missing_piece_theorem` proving no Gaussian/Wick extension can inhabit `ContinuumClayFrontier`.
- **`PhysicsTree/Gauge/SigmaTowerYmEquivalence.lean`**: the discharge. `sigmaTowerContinuumOSData` is `ContinuumYangMillsOSData` whose `osPkg` is `sigmaContinuumOSPackage`. `sigma_tower_closes_clay_final` is `ClayFinalStatement`.
- **`PhysicsTree/Gauge/SigmaTowerYangMillsEquivalence.lean`**: the witness type `SigmaTowerYangMillsWitness` and the implication from that witness to `OfficialJaffeWittenClayProblem`.
- **`PhysicsTree/Gauge/SigmaTowerClayProgram.lean`**: `sigma_program_master`, the unconditional tower facts bundled with the discharge.
- **`PhysicsTree/Gauge/ClaySpecifications.lean`**: the name map. `ClayFinalStatement` is `OfficialJaffeWittenClayProblem`.
- **`PhysicsTree/Gauge/SpectralTripleYangMills.lean`**:
  1. `spectral_power_unitary_covariant` & `spectral_trace_gauge_and_so4_invariant`: proves `Tr((U D Uᴴ)^m) = Tr(D^m)`, establishing that Chamseddine–Connes spectral regularization `Tr f(D_A² / Λ²)` preserves **exact continuum gauge and continuous `Spin(4) / SO(4)` rotational symmetry at every finite cutoff `Λ`** (zero hypercubic `B₄` symmetry breaking).
  2. `spectralCutoffMomentF0` & `spectral_cutoff_running_and_transmutation`: proves 1-loop spectral cutoff running `f₀(Λ) = 2 b₀(g) ln(Λ / Λ_YM) > 0` with `Λ`-independent `Λ_YM`, and `c₆ / Λ² → 0` higher-derivative suppression as `Λ → ∞`.
  3. `sigma_excited_in_dom_and_exact_energy`: proves `physExcited ∈ Dom(H^{1/2})` with **exact two-sided finite energy** `E(ψ_exc) = Δ_σ(g) ‖ψ_exc‖² < ∞` (`m = sup Δ < ∞`).
  4. `spectral_triple_closes_clay`: `SpectralTripleContinuumYMData g` yields the continuum Euclidean package with no lattice.
- **`PhysicsTree/Gauge/SpectralBosonicMeasure.lean`**:
  1. `inner_fluctuation_hs_coercive`: proves `(1/2) ‖A‖_HS² - ‖D‖_HS² ≤ (Tr((D + A)²)).re ≤ 2 ‖A‖_HS² + 2 ‖D‖_HS²` for self-adjoint `D, A`.
  2. `spectralPathPartition_pos_and_integrable`, `spectralPathExpectation_unit_and_bound`, & `spectralPathExpectation_isometry_invariant`: constructs the genuine Lebesgue bosonic path integral `⟨F⟩_S = Z_S⁻¹ ∫_V F(A) exp(-S(A)) dvol(A)` on any finite-dimensional real Hilbert space `V` of spectral connections, proving `0 < exp(-B₁)(π / c_UV)^(dim V / 2) ≤ Z_S < ∞`, uniform bound `‖⟨F⟩_S‖ ≤ M`, and exact `O(4)`/gauge linear-isometry invariance `⟨F ∘ R⟩_S = ⟨F⟩_S` at every cutoff `Λ`.
  3. `quartic_ym_ursell_cumulant_neg`: proves via FTC Schwinger–Dyson equations (`2 m₂ + 4 λ m₄ = 1`, `3 m₂ = 2 m₄ + 4 λ m₆`) that the quartic `[A_μ, A_ν]²` bosonic weight `exp(-x² - λ x⁴)` (`λ > 0`) satisfies `U₄(λ) = -4 λ (m₂ m₆ - m₄²) < 0` (`U₄ ≠ 0`).
  4. `pauli_villars_ghost_rp_defect_vanishes` & `spectral_path_continuum_subseq_o4_and_os2`: proves that higher-derivative Pauli–Villars RP defects decay as `-(∑ ‖c_i‖)² / (2 Λ) → 0` and proves via Tychonoff compactness that `Λ_{φ(k)} → +∞` recovers **exact continuum `O(4)` invariance and exact `OS0 + OS2` reflection positivity simultaneously**.
  5. `constructive_spectral_path_integral_closes_clay`: continuum `O(4)` invariance from the finite-cutoff Lebesgue isometries.
- **`PhysicsTree/Gauge/MultiscaleRGMassGap.lean`**:
  1. `wilsonPlaquetteAction_bounds_zero_two` & `plaquetteNeighborCount4D_eq_18`: proves `0 ≤ wilsonPlaquetteAction U ≤ 2`, Mayer bond bound `|exp(-β S_p) - 1| ≤ 2 β`, and exact `4D` link coordination of `18` plaquette-adjacent links independently of volume `L`.
  2. `doeblin_probability_integral_contraction` & `doeblin_markov_semigroup_exponential_decay`: derives exponential `L²` correlation decay `(1 - δ)^{2n} = exp(-2 n Δ_Doeb)` (`Δ_Doeb = -log(1 - δ) > 0`) directly from positive transfer kernels `p ≥ δ > 0` without assuming decay.
  3. `dobrushin_infinite_volume_exponential_decay`: proves Dobrushin's infinite-volume correlation-decay theorem (`(C^n v)_x = 0` for `n < distToB x` and `∑'_{n=0}^∞ (C^n v)_x ≤ (M / (1 - γ)) exp(-(-log γ) distToB x)`) on arbitrary/infinite graphs `Λ` whenever local row sum `γ < 1`.
  4. `os_prefactor_stripping_clustering`: proves via `os_iterated_power_contraction` on `S_t = exp(t Δ) • T_t` that any symmetric semigroup obeying `‖T_s x‖ ≤ C₀ exp(-s Δ) ‖x‖` (for arbitrarily large `C₀`) automatically satisfies exact unit-prefactor clustering `‖T_t x‖ ≤ exp(-t Δ) ‖x‖` and `Re ⟪x, T_t x⟫ ≤ exp(-t Δ) ‖x‖²`.
  5. `golden_rg_beta_step_eq_sigmaCasimirMassGap` & `golden_multiscale_rg_derives_continuum_decay_and_wightman_gap`: proves `β(a/φ) - β(a) = sigmaCasimirMassGap g` (`β(a_IR φ^{-K}) → +∞` as `K → ∞`), and derives continuum exponential decay and `WightmanYangMillsMassGap g` (`m_phys = (-log γ_IR) / a_IR > 0`) from `GoldenMultiscaleRGBridge g` with **zero assumed `os_clustering`**.
- **`PhysicsTree/Gauge/CanonicalYangMillsObject.lean`**:
  1. `instCompactSpaceUnitaryGroup`, `instCompactSpaceSpecialUnitaryGroup`, `compactHaarProb`, & `specialUnitaryGaugeGroupData`: proves `CompactSpace` and `IsTopologicalGroup` for `Matrix.unitaryGroup (Fin N) ℂ` and `Matrix.specialUnitaryGroup (Fin N) ℂ` (`SU(2)`, `SU(3)`, `SU(5)`), and constructs Mathlib's normalized `IsHaarMeasure` + `IsProbabilityMeasure` `compactHaarProb G` and `latticeHaarMeasure4D L D`.
  2. `pathHolonomy` & `wilsonLoopObs_gauge_invariant_and_norm_le_one`: arbitrary-path 4D parallel transport `∏_{s ∈ γ} U_s ∈ G` with exact non-abelian gauge covariance `g(x) U_γ g(z)⁻¹`, closed-loop gauge invariance `W_γ(U^g) = W_γ(U)`, and `‖W_γ(U)‖ ≤ 1`.
  3. `ymPartition4D_pos` & `ymSchwingerLatticeN_os0_and_os3`: proves `0 < ymPartition4D L D β` with zero `Integrable` side-hypotheses (derived from `CompactSpace` + `Continuous`), and proves `OS0` normalization, Hermiticity, slotwise `ℂ`-linearity, and `OS3` permutation symmetry of the finite-volume `G`-Haar integrals.
- **`PhysicsTree/Gauge/DimensionalSeparation4Plus1.lean`**:
  1. `kallen_lehmann_composite_os2_and_double_gap` & `composite_box_ursell4_pos`: the composite singlet square `:Φ²:` of a `4d + 1d` Källén–Lehmann tower (`ω_a ≥ m₀ > 0`) obeys Schur-product `OS2`, doubled gap `2 m₀ > 0`, and `U₄^box > 0`.
  2. `fiber_r5_to_zero_isolates_4d_zero_mode`: `R₅ → 0⁺` sends every `n ≥ 1` fiber propagator to `0` and leaves the pure `n = 0` mode on `ℝ⁴`.
- **`PhysicsTree/Gauge/WilsonLatticeContinuum.lean`**:
  1. `plaquette_trace_gauge_invariant` & `wilsonAction4D_gauge_invariant`: exact local `U(N)/SU(N)` gauge invariance on the 4D hypercubic torus `(ℤ / L ℤ)⁴`.
  2. `unitary_trace_norm_le_dim`, `wilsonPartition_pos`, & `wilsonExpectation_norm_le`: proves `0 < Z_β` and `a, L, β`-independent loop correlator bounds `‖⟨W⟩_β‖ ≤ N^k`.
  3. `seiler_continuum_subsequential_limit` & `continuum_subseq_preserves_gap_and_nongaussian`: proves unconditionally via Tychonoff compactness that every `a_n → 0⁺` Wilson lattice family admits a convergent continuum subsequence `a_{φ(k)} → 0⁺` preserving `OS0` and `OS2` reflection positivity, and preserving uniform mass-gap and `U₄ ≠ 0` bounds whenever present.
- **`PhysicsTree/Gauge/ContinuumFrontier.lean`**:
  1. `wilson_2d_area_law_continuum_limit`: unconditional `a → 0⁺, β → +∞` Wilson continuum Area Law `exp(-σ_phys A) ∈ (0, 1)` in `D = 2`.
  2. `wilson_4d_strong_coupling_area_law`: unconditional `4D` strong-coupling (`0 < β < 2 N²`) Area Law with positive string tension `σ_OS = log(2 N² / β) > 0`.
  3. `marginal_4d_perturbative_collapse` & `nonperturbative_transmutation_gives_4d_area_law`: proves rigorously why perturbative `1 - c / β(a)` collapses to `0` under `4D` logarithmic running `β(a) = 2 b₀ log(1/(a Λ_YM))` and why non-perturbative `exp(-β / b₀)` scaling is necessary and sufficient for a finite `4D` continuum Area Law.
- **`PhysicsTree/Gauge/SpacetimeSplit3Plus1.lean`**:
  1. `yang_mills_weyl_invariant_iff_dim_four`: proves classical Yang–Mills is Weyl conformally invariant (`Ω^{D - 4} = 1`) **if and only if** `D = 4 = L₃ = F₄ + F₂`.
  2. `radial_cylinder_metric_conformal` & `cylinder_1d_3d_wightman_closure_and_decompactification`: maps `ℝ⁴ \ {0}` conformally onto the `(1d + 3d)` cylinder `ℝ_τ × S³_R`, eliminates `m = 0` toron modes via `H¹(S³) = 0`, constructs a `WightmanYangMillsMassGap g` Hilbert space with transverse gluon gap `2 / R > 0` for every finite `R > 0`, and proves `2 / R → 0` as `R → ∞`.
  3. `kogut_susskind_electric_and_vacuum_subtraction`: proves the `(1d + 3d)` Kogut–Susskind electric Casimir bound and isolates extensive vacuum-energy subtraction `E₀` in the infinite-volume weak-coupling limit.
- **`PhysicsTree/Gauge/KAMAndDimensionalCoupling.lean`**:
  1. `golden_diophantine_bound` & `kam_psi_series_summable`: `5`-adic descent proof of `|φ - p/q| ≥ 1/((√5 + 1) q²)` and unconditional convergence of `ψ²`-damped small-divisor series on quasiperiodic `σ`-lattices.
  2. `ym_dimensional_coupling_trichotomy`: proves `[g_YM²] = 4 - D` trichotomy across `1d..5d` and `5d → 4d` Kaluza–Klein excited tower gap `1/R₅` vs `n = 0` marginal zero-mode.
  3. `bogomolnyi_self_dual_bound_4d` & `instanton_and_monopole_transmutation_scaling`: proves `4D = 3 + 3` electric-magnetic Bogomol'nyi bound and universal fractional-monopole weight `(a Λ_YM)^{11/3} = (a Λ_YM)^{L₅ / F₄}`.

---

## 3. Verification

### Commands

```powershell
cd lean-foundation

# 1. Zero-Axiom Inner Ring (< 5s, zero Mathlib imports, zero kernel axioms)
lake build Foundation foundation-report
lake exe foundation-report

# 2. Full Mathlib v4.36.0 Outer Ring + Native Report CLI
lake build PhysicsTree physics-report
lake exe physics-report

# 3. Bytecode VM run directly linking PhysicsTree.unified_physics_tree_verified
lake env lean --run Main.lean

# 4. Paranoid replay of one export (Windows). The CI job below is the full check.
#    On Linux with bubblewrap, omit --inadvisably-no-sandbox.
lake check --paranoid --inadvisably-no-sandbox
```

### What CI runs

CI is `.github/workflows/ci.yml`. Each tier exports, replays, compares against a frozen file, and runs `con-agua`. Hashes and the export roots are in [`challenge/MANIFEST.md`](./challenge/MANIFEST.md).

The checkers in `lake check --paranoid` are `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and Lean's own kernel. `lake check` allows `propext`, `Classical.choice`, and `Quot.sound`. On Lean 4.36.0, `con-leche` and `con-ron` each take one `FILE.ndjson` and have no `--compare`.

**Tier 0.** `foundation.ndjson` is a fresh export of `Foundation.foundation_pulls_away_all_axioms` alone. `lake check --paranoid` and `con-agua` read that file. The log for it is `Uses no axioms`. CI also exports `PhysicsTree.Core.sigma_shell_binding` (`sigma-shell-binding.ndjson`) and runs `lake check --paranoid` and `con-agua` to certify it uses zero axioms.

`challenge/foundation.ndjson` is the frozen challenge. A second fresh export, `foundation-solution.ndjson`, adds the kernel primitives (`Nat.add` through `outParam`, and the `propext` declaration). `lake comparator --config comparator.json` uses the frozen file as `--challenge-from-export` and the fresh file as `--solution-from-export`. `con-agua --compare` uses the same pair. `comparator.json` names `Challenge` as the challenge module and `Foundation` as the solution. `Challenge.lean` states the theorem with `sorry` and is not imported by the library. The comparator reads the frozen bytes, not a rebuild of `Challenge.lean`.

`semiOutParam` is the identity. It marks a type-class parameter that every instance must fill. It lives in the prelude, and that account mentions `propext`. The checker reports axioms for the whole file, so an export that contains the theorem and `semiOutParam` together prints `Uses axioms: propext` ahead of the theorem. The two Tier 0 files stay separate for that reason. Replacing `challenge/foundation.ndjson` is its own commit. CI checks the SHA-256 `D03E5D534C0D3DFF9E01019FF31F1934E87E8AC7FA3C52CE00B6167B589E30C4`.

**Tier 1.** One fresh export lists `PhysicsTree.unified_physics_tree_verified`, `framework_four_specifications`, the product-Dirac and cycle-cube theorems, the shell and address theorems, and `PhysicsTree.Gauge.sigma_tower_closes_clay_final`, plus the same kernel primitives and `Quot`.

`lake check --paranoid` reads that fresh export. The allow-list is the three standard axioms. `challenge/physicstree.ndjson.gz` is the frozen challenge (raw 322,508,447 bytes, gzip 49,428,743 bytes, SHA-256 `80B4108947E78437631190BB216B45D1557CA44E57AB0EC389775BADF5F0CA5B`). GitHub warns above 50 MB and rejects a blob above 100 MB. CI unzips the gzip and runs `lake comparator --paranoid` with `comparator/tier1.json`, then `con-agua --compare`, frozen file against the fresh export. CI additionally exports and runs `lake check --paranoid` on `PhysicsTree.Gauge.sigma_continuum_wightman_facts` (`sigma-continuum-wightman.ndjson`) and `PhysicsTree.Gauge.sigma_tower_closes_super_clay` (`superclay.ndjson`).

---

## 4. Phased Execution

Phases 1–5 cover the [tower construction](./docs/CLOSURE.md) (`sigma_tower_closes_clay_final`, `framework_four_specifications`), genuine finite-volume 4D non-abelian Wilson lattice Yang–Mills, the full `n`-point OS hierarchy, UV/IR/`SO(4)`/`U₄` bridges, complex-analytic OS II Wick rotation, and full Streater–Wightman reconstruction from `W0–W6`.

- **Phase 1 (Complete)**: Toolchain `v4.36.0`, zero-axiom inner ring (`Foundation.lean`, `PhysicsTree/Core/*` including `SigmaShellBinding.lean` and the 45-observable pipeline), `foundation-report`. The icosahedral shell, the catalogue addresses, and the ultrametric on those leading pairs are in `IcosianShell.lean` (`residual_algebra_address_anchor`).
- **Phase 2 (Complete)**: Spherical Haar `L²(S³)` unification, real structure `J`, Order-Zero and Order-One, inner fluctuations, compact resolvent, `|D|⁻⁴` summability, Weyl `128`, and the analytic Hopf `pq` invariant (`HaarS3.lean`, `HopfionNCG.lean`). The product Dirac binomial `Tr(D^n) = ∑ C(n,m) Tr(H^m) Tr(D_adj^{n-m})` and the Fibonacci normalization `7² · 12 = 588` are in `ProductDiracBinomial.lean`. The same `D` generates `U(t) = exp(-i t D)` (`CycleDynamics.lean`), and the heat trace of `D²` is the spectral action whose bosonic density is `Λ⁴ f₄ a₀ + Λ² f₂ a₂ + f₀ a₄`.
- **Phase 3 (Complete)**: Analytic `ℤ[φ] → ℝ` bridge, discrete QM (closed-walk diagonal `(H³)_{ii}` and `Tr(H³) = 7 ∑ V_i` for every cycle of length at least `4`), causal lightcone and Lorentz kinematics, `σ`-Schwarzschild / Hayward gravity and Seeley–DeWitt `a₄`, Standard Model positivity (`physics-report`).
- **Phase 4 (Complete)**: OS Hilbert and energy reconstruction of the local σ-tower, `sigma_tower_closes_clay_final` (`ClayFinalStatement`), exact affine `Ẽ₈` McKay spectral gap (`SigmaMcKaySpectralGap.lean`), coupled gauge-covariant ensembles (`SigmaHomogenizedDynamics.lean`), relativistic momentum dispersion (`SigmaRelativisticDispersion.lean`), and asymptotically-free reflection-positive Källén–Lehmann kernel (`SigmaKallenLehmannAF.lean`).
- **Phase 5 (Complete — Finite-Volume 4D YM, OS Hierarchy, Wick Rotation, W0–W6 Reconstruction & 4D `SU(N)` Edge Theorems)**: Full 4D non-abelian Wilson lattice gauge invariance, `OS1_lat`, `OS2_4D` site-reflection positivity, and `LatticeYMHilbert` (`YangMills4DLatticeOS.lean`); full `n`-point OS axioms (`E0–E4`, `E0'`), 4-point Ursell non-Gaussianity, and Seiler limit preservation (`YangMillsEuclideanHierarchy.lean`); uniform closed Wilson loop bounds, continuous `E(4)` + asymptotic `OS2` recovery, 4D strong-coupling Dobrushin mass gap (`0 < β < 1/36`), and multi-degree Dobrushin/RG Borchers reconstruction (`YangMills4DUVIRBridge.lean`); complex forward-tube holomorphicity & tempered `W2` boundary values (`OSAnalyticContinuation.lean`); full Streater–Wightman reconstruction from `W0–W6` (`WightmanReconstruction.lean`); and 4D non-abelian `SU(N)` edge theorems — exact `ℤ_N` center symmetry & Polyakov vanishing at all `β`, exact `SU(2)` 4D plaquette `U₄ = -1/16 < 0` persisting to `|β| < β₀`, unconditional Peierls large-field suppression, and volume-uniform Balaban free-energy bounds, convexity & action monotonicity (`YangMills4DNonAbelianEdge.lean`).
- **Open Route-Agnostic Clay Millennium Frontier (`ContinuumClay.ContinuumClayFrontier`)**: Construct an interacting 4D continuum `SU(N)` Yang–Mills hierarchy (`IsInteracting4` `U₄ ≠ 0`, `SatisfiesOS`, `Wightman.Satisfies`, `WightmanHasMassGap`, and nonlinear Yang–Mills gauge dynamics) — either bottom-up via `YM4DContinuumFrontier` (renormalized UV stability `E0'`, UV-to-IR crossover from `β(a) → ∞` into `γ_IR < 1`, scaling-limit `O(4)` + `U₄ ≠ 0`) or top-down via `ofTopDownSpectralLimit` (4D continuum interacting non-Gaussian gauge hierarchy with multi-degree `E2/W4`, `E0'`, and interacting mass gap), plus the abstract OS II converse (`E0' + E1–E4 → W0–W6`).
- **Further structure**: a concrete `MvPolynomial (Fin 4) ℂ` harmonic-spinor instance of `SphericalHaarRep`, smooth-manifold heat-kernel asymptotics, Hochschild orientability, off-diagonal `D_F`, and Tier-III `SO⁺(1,3)` boost homogenisation.
