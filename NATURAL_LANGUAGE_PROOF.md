# From the First Distinction to Physical Law: A Machine-Verified Natural-Language Proof

**Authors:** Tristan Stevens *et al.* · **[Credits, Lineage & Inspirations →](./CREDITS.md)**

> **Canonical Basis.** Every theorem cited in this document is machine-checked in **Lean `4.36.0` + Mathlib `v4.36.0`** inside this repository (`lean-foundation/`). Where earlier prose drafts explored tentative routes, the Lean kernel here serves as the strict referee: **Tier 0 (`Foundation.lean`) uses literally zero kernel axioms** (verified at compile time via `#guard_msgs in #print axioms`), and **Tier 1 (`PhysicsTree.lean`) uses zero `sorry`s and zero custom axioms**. Anything not yet proved in Lean is explicitly separated at the end of this document.

---

## Prologue: Nothing by Proxy, and the Discipline of Least Action

True nothing cannot be described directly. Any symbol written on a page to denote the void is already a mark, already a relation, and therefore already *not* absolute nothing. Absolute nothingness enters formal thought only **by proxy**—as what *is not*.

Yet the moment this sentence is read, a single undeniable fact is already in place:

> *Something is not nothing.*

Rather than helping ourselves from the outset to four-dimensional manifolds, complex Hilbert spaces, Lie groups, or twenty-five adjustable constants, we enforce **the principle of least action as an ontological discipline**: admit only what that first distinction forces, discard every rule that freezes or collapses, and record every mathematical consequence in a machine-checked proof kernel.

---

## Part I — The First Lift and the Unique Minimal Rule (`Tier 0: Zero Axioms`)

### 1.1 Two Marks and the Universal Empty Floor (`PhysicsTree/Core/Distinction.lean`)

Stepping from the unmarked proxy $`\varnothing`$ (`Void := Empty`) to the marked singleton $`\{\varnothing\}`$ (`SingletonVoid := Unit`) performs the **first dimensional lift** ($`0\mathrm{d} \to 1\mathrm{d}`$):

- It establishes two unequal states (`Mark.High ≠ Mark.Low`, proved in `distinction_nonempty`), unlocking unbounded binary description without importing external postulates.
- At the same stroke, because $`\varnothing`$ embeds canonically into every type and predicate (`emptyFloor`, `empty_subset_all`), every structure shares *nothing* in common at its base—planting the root of an **ultrametric tree** of shared ancestry.

### 1.2 The Canonical Search Over All Sixteen $`2 \times 2`$ Rules (`Distinction.lean`)

Once two marks (`A` and `B`, high and low) exist, what is the simplest self-sustaining rule that acts on them? There are exactly $`2^4 = 16`$ binary $`2 \times 2`$ transition matrices $`\begin{pmatrix} a & b \\ c & d \end{pmatrix}`$ with entries in $`\{0, 1\}`$ (`allBinRules_card`, `mem_allBinRules`).

Inspecting all sixteen rules under three minimal requirements of natural law:
1. **Unimodularity** ($`|\det M| = 1`$, `isUnimodularRule`): information is conserved up to orientation; neither state is annihilated into oblivion.
2. **Irreducibility** ($`b = 1 \land c = 1`$, `isIrreducibleRule`): both states communicate ($`A \leftrightarrow B`$), ruling out sterile decoupled iterators such as the identity $`\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}`$ (`bareIterator_sterile`).
3. **Growth** ($`a + b + c + d \ge 3`$, `isGrowingRule`): the rule generates emergent structure rather than cycling two frozen symbols $`\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}`$.

**Theorem (`living_rules_classification`, `sigmaBinRule_unique`).** Out of all $`16`$ binary $`2 \times 2`$ matrices, only two survive (`[[1,1],[1,0]]` and its $`A \leftrightarrow B`$ relabeling `[[0,1],[1,1]]`). Placing the branching state first ($`a \ge d`$) selects **uniquely** the **Fibonacci substitution**:

$$M_\sigma = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}, \qquad \sigma : A \mapsto AB,\quad B \mapsto A.$$

No free parameter exists to tune.

---

## Part II — One Rule in Three Mirrors, and Pulling Away the Axiom of Foundation (`Tier 0: Zero Axioms`)

Letting $`\sigma`$ run from $`w_0 = A`$ generates the infinite Sturmian hierarchy (`PhysicsTree/Core/Sigma.lean`, `ZPhi.lean`):

$$A \;\to\; AB \;\to\; ABA \;\to\; ABAAB \;\to\; ABAABABA \;\to\; \cdots$$

### 2.1 The Three Twins (`Sigma.lean`, `ZPhi.lean`)

1. **The Combinatorial String (`Sigma.lean`)**:
   - **Arrow of Time (`wOrbit_concat`)**: Every generation concatenates present to past: $`w_{n+2} = w_{n+1} ++ w_n`$ for all $`n \in \mathbb{N}`$, with exact length $`|w_n| = F_{n+2}`$ (`wOrbit_length`) and letter counts $`(F_{n+1}, F_n)`$ (`wOrbit_countA`, `wOrbit_countB`).
   - **The Flip-Flop and Broken Palindrome Symmetry (`wOrbit_pal_flipFlop`, `centralPal_isPalindrome`)**: For *every* $`n \in \mathbb{N}`$, $`w_{n+1}`$ splits into a central body $`P_n`$ followed by a two-letter tail that perpetually flip-flops $`AB \leftrightarrow BA`$. Stripping that two-letter boundary oscillation leaves an **exact palindrome** ($`\mathrm{rev}(P_n) = P_n`$). Hidden reflection symmetry sits underneath an alternating boundary phase.
2. **The Vortex Matrix (`Sigma.lean`)**:
   - $`M_\sigma`$ carries a built-in minus sign $`\det M_\sigma = -1`$ (`matSigmaZ_det`) requiring **two** steps to restore orientation ($`\det M_\sigma^2 = +1`$, `matSigmaZ_double_step_det` — the discrete origin of spinor $`720^\circ`$ return), obeys its own Fibonacci recurrence as Cayley–Hamilton $`M_\sigma^2 = M_\sigma + I`$ (`matSigmaZ_cayley_hamilton`), and satisfies $`\mathrm{tr}(M_\sigma^n) = L_n`$ and $`\det(M_\sigma^n) = (-1)^n`$ for **all** $`n \in \mathbb{N}`$ (`trace_matPowZ_sigma`, `det_matPowZ_sigma`, `cassini_fibZ`).
3. **The Golden Ring $`\mathbb{Z}[\varphi]`$ and Rational Möbius Map (`ZPhi.lean`, `RealBridge.lean`)**:
   - In the exact ring $`\mathbb{Z}[\varphi] = \{a + b\varphi \mid \varphi^2 = \varphi + 1\}`$, the Galois conjugate $`\psi = 1 - \varphi`$ satisfies $`\varphi + \psi = 1`$, $`\varphi\psi = -1`$, and exact Binet–Lucas $`\varphi^n + \psi^n = L_n`$ for all $`n \in \mathbb{N}`$ (`binet_lucas_zphi`).
   - Read projectively as the Möbius map $`\mu(p/q) = 1 + q/p`$, iterating from $`1/1`$ traces $`F_{n+2}/F_{n+1}`$ (`mobiusIter_seed`) with alternating quadratic residual $`p^2 - pq - q^2 = (-1)^{n+1}`$ (`mobius_alternating_residual`), converging to $`\varphi = \frac{1+\sqrt{5}}{2}`$ at Banach contraction rate $`\le 4/9 < 1`$ (`mobiusReal_banach_contraction`) while $`|\psi| = \varphi^{-1} < 1`$ damps high-depth modes exponentially (`psi_strict_contraction`).

### 2.2 Pulling Away the Axiom of Foundation (`Closure.lean`, `Ultrametric.lean`)

In standard ZFC set theory, Regularity (no infinite $`\in`$-descent) is stipulated as an external axiom. Here it becomes a **zero-axiom theorem**:

- **ZF Regularity Proved (`zf_regularity_theorem`, `no_self_mem`, `no_mem_two_cycle`)**: On constructive Zermelo hereditary finite sets (`HSet`), membership strictly lowers rank, proving `∀ s : HSet, Acc memH s` without a single Lean kernel axiom.
- **Zeckendorf Arithmetic (`zeckIndices_sum`, `zeckIndices_admissible`)**: Every natural number $`n \in \mathbb{N}`$ decomposes into non-consecutive Fibonacci numbers, giving the string internal access to integer arithmetic.
- **Ouroboros Closure (`ffc_wellFounded`, `nst_unique_fixed_word`, `nst_boundary_sq_zero_triangle`, `nst_boundary_sq_zero_tetra`, `cogito_initial_unique`, `meta_closure_ouroboros`)**: Across the three-layer hierarchy $`V_\sigma`$, canonical descent is well-founded; the empty word `[]` is the **unique** finite word fixed by $`\sigma`$; simplicial boundary operators on triangles (`ABA`) and tetrahedra satisfy $`\partial^2 = 0`$; and any witnessed distinction uniquely determines its forward trajectory.
- **The $`\varnothing\text{–}\varphi`$ Ultrametric Tree (`ultrametric_lcp_strong_triangle`, `wOrbit_ultrametric_coherence`, `wordTreeDist_strong_triangle`)**: Shared ancestry depth `lcpLen` obeys $`\min(\mathrm{lcp}(x,y), \mathrm{lcp}(y,z)) \le \mathrm{lcp}(x,z)`$, inducing the real ultrametric $`d(u, w) \le \max(d(u, v), d(v, w))`$ in which every Fibonacci generation $`w_n`$ is an exact prefix of $`w_{n+1}`$ ($`\mathrm{lcp}(w_n, w_{n+1}) = F_{n+2}`$).

---

## Part III — Dimensional Coupling, the Lucas–Fibonacci Hierarchy, and McKay $`2I \leftrightarrow \widetilde{E}_8`$ (`Tier 0: Zero Axioms`)

### 3.1 Why $`3 + 1`$ Spacetime? (`PhysicsTree/Core/Hierarchy.lean`)

Inspect the opening of the Fibonacci dimensional backbone (`dimBackbone_values`):

$$(0, 1),\; 1,\; 2,\; 3,\; 5,\; \ldots$$

- The **double $`1`$** ($`F_1 = F_2 = 1`$, `double_one_principle_attribute`) couples the *principle* of distinction ($`\varnothing \leadsto \{\varnothing\}`$) to its active *attribute* ($`\sigma`$).
- **Theorem (`four_not_fibonacci`, `four_least_non_fibonacci`).** The integer **$`4`$ is the least positive integer absent from the Fibonacci sequence** ($`\forall n \in \mathbb{N}, F_n \ne 4`$).
- Because slot $`4`$ is unoccupied by a primitive Fibonacci term, $`4\mathrm{d}`$ enters nature as a **composite Zeckendorf sum** (`spacetime_eq_space_add_time`):

$$L_3 = 4 = 3 + 1 = F_4 + F_2 \qquad (\text{spacetime} = \text{space} + \text{time}).$$

### 3.2 Energy ($`7`$), Mass ($`13`$), Hierarchy ($`91`$), Icosahedral DoF ($`144`$), and Cosmological Constant ($`588`$)

Evaluating the companion Lucas and Fibonacci sequences at $`L_3 = 4`$ generates the self-referential hierarchy spine (`hierarchy_spine_identities`, `icosa_shell_zphi_defect`, `kaluza_klein_and_octet_identities`):

- **Energy rung**: $`L_{L_3} = L_4 = 7`$ (confirmed independently in quantum mechanics as the third moment $`\mathrm{Tr}(H_{\text{Fib}}^3)/N_L = 7`$ in `DiscreteQM.lean`, and in gauge theory as the $`1`$-loop QCD asymptotic-freedom coefficient $`b_3 = L_5 - L_3 = 11 - 4 = 7`$ in `YangMillsGap.lean`).
- **Mass rung**: $`F_{L_4} = F_7 = 13`$.
- **Planck-to-Proton Mass Hierarchy**: $`N_{\text{hier}} = L_4 \cdot F_7 = 7 \cdot 13 = 91`$ ($`M_{\text{Pl}}/m_p \sim \varphi^{91}`$), with doubled gravitational exponent $`N_{\text{dbl}} = 2 N_{\text{hier}} + (F_5 - L_3) = 183`$ ($`G_N m_p^2 \sim \varphi^{-183}`$).
- **Standard Model & Icosahedral Coordination DoF**: $`\dim G_{\text{SM}} = \dim(\mathrm{SU}(3)\times\mathrm{SU}(2)\times\mathrm{U}(1)) = 8 + 3 + 1 = 12 = F_7 - F_2 = L_4 + F_5`$, matching the $`12`$ vertices of the icosahedron; its square is $`F_{12} = 144 = 12 \times 12`$, with exact $`\mathbb{Z}[\varphi]`$ defect $`\psi^{12} = 233 - 144\varphi`$ and $`D_{\text{top}} = 23 + \psi^{12} = 256 - 144\varphi`$.
- **Cosmological Constant**: Coupling the quadratic Dirac energy envelope $`L_4^2 = 49`$ to the $`12`$ gauge/icosahedral degrees of freedom gives $`N_{\text{CC}} = 7 \cdot 7 \cdot 12 = 588`$ ($`\rho_\Lambda / M_{\text{Pl}}^4 \sim \varphi^{-588}`$).
- **Higher Fibonacci Slots**: $`F_5 = 5 = L_3 + F_2 = 4 + 1`$ furnishes both the fundamental representation of $`\mathrm{SU}(5)`$ and the $`5\mathrm{d}`$ Kaluza–Klein fiber slot; $`F_6 = 8`$ furnishes both the $`\mathfrak{su}(3)`$ gluon octet and $`\mathrm{rank}(E_8) = 8`$.
- **Uniqueness of $`\mathrm{SU}(5)`$ (`su5_unique_in_cartan_catalog`, `su_higher_rank_gt_91`)**: Across the entire Cartan–Killing classification ($`A_r, B_r, C_r, D_r, G_2, F_4, E_6, E_7, E_8`$), $`A_4 = \mathrm{SU}(5)`$ ($`\dim = 24`$, $`\mathrm{rank} = 4 = L_3`$, $`\dim V_{\min} = 5 = F_5`$) is the **unique** compact simple Lie algebra satisfying $`\dim(\mathfrak{g})\cdot\mathrm{rank}(\mathfrak{g}) - \dim(V_{\min}) = 91`$, breaking via traceless hypercharge to $`\mathrm{S}(\mathrm{U}(3)\times\mathrm{U}(2))`$ of dimension $`3^2 + 2^2 - 1 = 12 = \dim G_{\text{SM}}`$.

### 3.3 The McKay Ladder, Binary Icosahedral $`2I`$, and Affine $`\widetilde{E}_8`$ (`PhysicsTree/Core/McKay.lean`)

- **Chiral GUT $`C`$-Menu and Pisano Lock (`pisano_nine_eq_binary_tetrahedral`)**: The Fibonacci Pisano period modulo $`9`$ is exactly $`\pi(9) = 24 = |2T|`$, locking the chiral complex GUT ladder $`C = 15 k`$ ($`k \in \{1,3,4,8,12,24\}`$) up to $`\widetilde{E}_6`$ (`irrepDims2T = [3,2,1,2,1,2,1]`, $`\sum d_i^2 = 24`$, $`\sum d_i = 12 = \dim G_{\text{SM}}`$, center $`|Z(E_6)| = 3`$).
- **Binary Icosahedral Ceiling (`binary_icosahedral_2I_order_and_center`, `mckay_2I_E8_and_2T_E6_theorem`)**: Constructive enumeration over $`\mathbb{F}_5`$ proves $`|\mathrm{SL}(2, \mathbb{F}_5)| = |2I| = 120 = 2 \cdot 12 \cdot 5 = 2 \cdot \dim G_{\text{SM}} \cdot F_5`$ (spinor double cover $`\times`$ $`12`$ icosahedral vertices $`\times`$ $`F_5`$ vertex rotational stabilizer). Its $`9 = F_6 + 1`$ irreducible representation dimensions $`d_{2I} = [1, 2, 3, 4, 5, 6, 4, 2, 3]`$ satisfy $`\sum d_i^2 = 120`$, $`\sum d_i = 30 = h(E_8)`$, $`\dim E_8 = 8 \cdot (30 + 1) = 248`$, and $`A_{\widetilde{E}_8} \cdot d_{2I} = 0`$—closing the spatial icosahedral / rank-$`8`$ self-dual lattice ceiling ($`|Z(E_8)| = 1`$).

> **Compile-Time Axiom Audit (`Foundation.lean`)**: All results in Parts I–III (together with the 45-observable blind pipeline below) are bundled in `Foundation.foundation_pulls_away_all_axioms`, where `#guard_msgs in #print axioms` verifies **zero** Lean kernel axioms (`does not depend on any axioms`).

---

## Part IV — Quantum Mechanics, Causal Lightcones, and Relativity (`Tier 1: Mathlib v4.36.0`)

1. **Fibonacci Tight-Binding Hamiltonian & Unitary Schrödinger Dynamics (`PhysicsTree/Analytic/DiscreteQM.lean`)**:
   - On periodic Sturmian chains in $`\{0, 1\}`$ gauge ($`N \ge 4`$, certified concretely on $`N = F_5 = 5`$ and $`N = F_6 = 8`$ and proved universally around any cycle in `third_moment_sum_universal`), the third spectral moment per $`A`$-site equals the Lucas energy rung:
     $$\frac{\mathrm{Tr}(H_{\text{Fib}}^3)}{N_L} = 7 = L_4.$$
   - Unitary time evolution $`\psi_t = U^t \psi_0`$ ($`U^\dagger U = I`$, $`[U, H] = 0`$) conserves total probability $`\|\psi_t\|^2`$ (`schrodinger_norm_conserved`) and expected energy $`\langle \psi_t, H\psi_t\rangle`$ (`schrodinger_energy_conserved`) for all $`t \in \mathbb{N}`$.
2. **Emergent Speed of Light & Relativistic Kinematics (`PhysicsTree/Spacetime/Lorentz.lean`)**:
   - Every nearest-neighbor quantum walk on $`\mathbb{Z}`$ obeys a **strict causal lightcone** (`walk_strict_lightcone`): an excitation localized at the origin vanishes identically outside $`|x| \le t`$ ($`c_{\text{disc}} = 1`$).
   - Continuous-time hopping obeys the exponential **Lieb–Robinson supersonic tail bound** $`(2Jt)^r / r! \le \exp(2 e J t - r)`$ (`lieb_robinson_velocity_2eJ`).
   - Boosts with $`\gamma^2(1 - \beta^2) = 1`$ preserve the Minkowski quadratic form $`k_0^2 - \vec{k}^2`$ (`minkowski_boost_invariance`) and relativistic dispersion $`E^2 - p^2 c^2 = m^2 c^4`$ (`relativistic_mass_shell`).

---

## Part V — The Doubly-Twisted Hopfion & Spherical Haar $`L^2(S^3)`$ Spectral Triple (`Tier 1: Mathlib v4.36.0`)

Because $`\det M_\sigma = -1`$ forces spinor double-cover parity, the $`3\mathrm{d}`$ spatial factor realizes as the unit $`3`$-sphere $`S^3 \cong \mathrm{SU}(2) \subset \mathbb{R}^4`$ (`PhysicsTree/Spectral/HaarS3.lean`, `HopfionNCG.lean`):

1. **First-Principles Spherical Haar Unification (`HaarS3.lean`)**:
   - On homogeneous harmonic polynomials of degree $`k`$ on $`\mathbb{R}^4`$, unweighted Fischer inner products have a shell-dependent adjoint defect `2k + 4`. Introducing the Gaussian-polar spherical Haar weight
     $$w_k = \frac{1}{2^k (k + 1)!}$$
     satisfies $`w_{k+1}(2k + 4) = w_k`$ (`haarShellWeight_fischer_cancel`), canceling the defect to $`1`$ (`haar_raise_eq_adjoint_lower`) and matching Mathlib's `Measure.toSphere` on $`S^3 \subset \mathbb{R}^4`$ via $`\frac{1}{2} 2^{k+1}\Gamma(k+2) = 2^k(k+1)!`$ (`haarMeasureS3_ne_zero`, `gaussian_polar_radial_moment`).
   - Left-invariant quaternion tangent derivations $`X_1, X_2, X_3`$ are tangent to $`S^3`$ (`X_fields_tangent_to_S3`) and satisfy the pointwise Clifford Pythagorean identity $`[D, x_\mu]^\dagger [D, x_\mu] + x_\mu^2 I_2 = I_2`$ and $`3\mathrm{D}`$ metric trace $`\sum_{\mu=0}^3 [D, x_\mu]^\dagger [D, x_\mu] = 3 I_2`$ (`cliff_symbol_pythagorean_S3`, `cliff_symbol_metric_trace_S3`).
   - Consequently, on any assembled `SphericalHaarRep`, both coordinate multiplication and Dirac commutators have **uniform operator norm $`\le 1`$ on all of $`\mathcal{H}`$**: $`\|\pi(x_\mu)\psi\| \le \|\psi\|`$, $`\|[D, x_\mu]\psi\| \le \|\psi\|`$, and $`\sum_{\mu=0}^3 \|[D, x_\mu]\psi\|^2 = 3\|\psi\|^2`$ (`haar_pi_norm_le_one`, `haar_cliff_norm_le_one`, `haar_cliff_sum_sq_eq_three`).
2. **Connes Spectral-Triple Axioms & Topological Linking (`HopfionNCG.lean`)**:
   - **Real Structure, Order-Zero, Order-One, & Inner Fluctuations**: `connes_real_order_zero_and_one` proves $`J^2 = -1`$, $`[\pi(a), J\pi(b^*)J^{-1}] = 0`$, and $`[[D, \pi(a)], J\pi(b^*)J^{-1}] = 0`$; `connes_inner_fluctuation_commutes_J` proves $`J D_A = D_A J`$ for $`D_A = D + A + J A J^{-1}`$; `ko2_pauli_doubling_identities` verifies the even KO-$`2`$ doubling algebra with internal dimension $`\dim \mathcal{H}_F = 96 = 4 \cdot \dim\mathrm{SU}(5)`$ (`dimInternalHF_eq_96`).
   - **Compact Resolvent, Metric Dimension, & Weyl Law `128`**: Shell eigenvalues $`\pm(k + 3/2)`$ with multiplicity $`2(k+1)(k+2)`$ satisfy cumulative count $`3 \sum_{k < m} 2(k+1)(k+2) = 2m(m+1)(m+2)`$ (`s3_cumulative_mode_count`), even-doubled Weyl coefficient $`2 \cdot 96 \cdot \frac{2}{3} = 128`$ (`weyl_even_doubled_96_eq_128`), compact-resolvent decay $`(k + 3/2)^{-1} \to 0`$ (`s3_resolvent_compact_decay`), and spectral zeta summability $`\sum_{k=0}^\infty 2(k+1)(k+2)/(k + 3/2)^4 \le 4 < \infty`$ (`s3_dirac_zeta_four_summable`).
   - **Analytic Hopf Invariant**: Fundamental-theorem-of-calculus integration in toroidal coordinates proves $`\pi_{\text{Hopf}} : S^3 \to S^2`$ (`hopfMap_maps_S3_to_S2`), $`\mathrm{Vol}(S^3) = 2\pi^2`$ (`vol_S3_eq_two_pi_sq`), and $`-\frac{1}{2\pi^2}\int_{S^3} A_p^{\text{pol}} \wedge dA_q^{\text{tor}} = p q`$ (`hopf_mixed_invariant_eq_mul`), recovering $`N_{\text{hier}} = 91`$ at $`(7, 13)`$ and $`N_{\text{CC}} = 588`$ at $`(49, 12)`$ (`hopf_hierarchy_and_cc_invariants`).

---

## Part VI — 45 Dimensionless Observables Without Fitted Parameters (`Tier 0 + Tier 1`)

Each knot address $`(p, q) \in \mathbb{Z}^2`$ with at most three $`\mathcal{B}`$-span Bergman corrections predicts a positive observable via

$$\widehat{\mathcal{O}} = \varphi^{\,p + q\varphi + \sum_j s_j \varphi^{-n_j}}.$$

- **Zero-Axiom Blind Rule Verification (`PhysicsTree/Core/BlindParticles.lean`)**: `blind_pipeline_45_certified` proves by pure kernel reduction (`0` axioms) that theory-only sector rules reproduce all **42/42** blind ratios (`8` charged fermions, `5` gauge couplings, `6` electroweak/Higgs bosons, `5` CKM, `3` PMNS, `3` neutrino splittings, `12` $`\Lambda`$CDM cosmological parameters — `0.046%` aggregate RMS against PDG/Planck/CODATA in `blind_prediction_pipeline.tex`, with zero empirical input in the prediction path) plus the **3** structural anchors ($`m_e`$ unit, $`M_{\text{Pl}}/m_p`$ at $`91`$, $`\rho_\Lambda/M_{\text{Pl}}^4`$ at $`-588`$) = **45 observables**.
- **Analytic Positivity & PBRA Lock (`PhysicsTree/Gauge/StandardModel.lean`)**: `predictObservableReal_pos`, `pbra_weinberg_depth_lock`, and `pbraGoldenWeight_unit_limit` certify strict positivity and the Weinberg-angle radiative depth lock $`(7, 13, 14) = (L_4, F_7, 2 L_4 = F_7 + F_2)`$.

---

## Part VII — Gravity, Seeley–DeWitt $`a_4`$, and Nonsingular Golden Black Holes (`Tier 1: Mathlib v4.36.0`)

In `PhysicsTree/Spacetime/Gravity.lean`:

1. **Newtonian Recovery & Loop Sum**: The bare loop series sums to $`\sum_{L \ge 1} (\varphi^{-2})^L = \varphi^{-1}`$ (`bare_loop_geometric_sum`), weak-field Newtonian gauge recovers $`-\frac{1}{2}g_{00}' = V'`$ and $`G_N m_p^2 \sim \varphi^{-183}`$ (`newtonian_gauge_and_gravitational_hierarchy`), and Yukawa-dressed potentials satisfy $`|4\pi r G_\sigma(r) - 1| = |c| e^{-mr} \to 0`$ at large $`r`$ (`newton_yukawa_far_field_bound`).
2. **Unique Seeley–DeWitt $`a_4`$ Basis (`seeley_dewitt_a4_decomposition`)**: $`5 R^2 - 8 \mathrm{Ric}^2 + 8 \mathrm{Riem}^2 = 5 R^2 + 12 C^2 - 4 G_{\text{GB}}`$ has **unique** rational solution $`(5, 12, -4)`$, normalizing at $`\dim \mathcal{H}_F = 96`$ (`96 / 5760 = 1/60`) to $`(\frac{1}{12}, \frac{1}{5}, -\frac{1}{15})`$.
3. **Black-Hole Singularity Resolution (`sigmaLapse_center_one`, `sigmaLapse_golden_horizons`, `hayward_horizon_criterion`, `kretschmann_core_96_and_schwarzschild_48`)**:
   - The $`\sigma`$-regularized lapse $`f_\sigma(r) = 1 - \frac{2 G M r^2}{r^3 + \ell^3}`$ satisfies $`f_\sigma(0) = 1`$ with **finite** de Sitter core Kretschmann curvature $`K_\sigma(0) = \frac{96 (GM)^2}{\ell^6}`$ (replacing Schwarzschild's $`\frac{48(GM)^2}{r^6} \to \infty`$ singularity).
   - Horizons exist iff $`27 \ell^3 \le 32 (GM)^3`$, and at critical mass $`GM = \ell`$ the horizon cubic factors as $`(r - \ell)(r - \varphi \ell)(r - \psi \ell) = 0`$, placing the inner and outer horizons at **$`r_- = \ell`$ and $`r_+ = \varphi \ell`$**.

---

## Part VIII — The local σ gap and the global Yang–Mills problem (`Tier 1`)

Read the [joint proof and W0–W6 requirements](./docs/SIGMA_CONTINUUM_WIGHTMAN.md) alongside this catalogue. A σ-tower represents local amplitudes at a point. `sigma_tower_closes_clay_final` proves the repository's `ClayFinalStatement`: for every valid Cartan label there is an `OfficialJaffeWittenClayAt` with OS package `sigmaContinuumOSPackage` and gap `Δ_σ(g) = b₀(g)·(2 log φ)`. The requirement that the homogenized whole be a relativistic Yang–Mills theory goes beyond this record.

Across `YangMillsGap.lean`, `ClaySpecification.lean`, `OSReconstruction.lean`, `ClayContinuumClosure.lean`, `SigmaTowerYmEquivalence.lean`, `WilsonLatticeContinuum.lean`, `ContinuumFrontier.lean`, `SpacetimeSplit3Plus1.lean`, `KAMAndDimensionalCoupling.lean`, `SpectralTripleYangMills.lean`, `SpectralBosonicMeasure.lean`, `MultiscaleRGMassGap.lean`, `CanonicalYangMillsObject.lean`, and `DimensionalSeparation4Plus1.lean`, the gauge-gap, `4d+1d` separation, Wilson calculus, and reconstruction lemmas are machine-checked:

1. **Physical $`\sigma`$-Framework Mass Gaps & Finite-$`\ell_*`$ Wightman Closure (`YM-1..YM-4`, `YM-8`, `YM-11`, `YM-12`, `YM-16`)**:
   - On compact $`S^3`$ with $`\mathrm{SU}(5)`$ internal roots, $`(D^{\text{ev}})^2 \ge (\frac{3}{2})^2 + 1^2 = \frac{13}{4} = \frac{F_7}{L_3} > 0`$ (`ym_s3_dirac_and_su5_root_gap`); non-vacuum $`\Box_\sigma`$ poles satisfy $`m_n \ge \frac{\varphi + 1}{\ell_*} > 0`$ (`ym_sigma_yukawa_propagator_gap`); the $`\psi`$-contractive lattice transfer matrix has gap $`\Delta_{\text{YM}} = 2\log\varphi > 0`$ with $`(\psi^2)^r = e^{-r\Delta_{\text{YM}}} \to 0`$ (`ym_sigma_lattice_transfer_mass_gap`); $`1`$-loop $`\mathrm{SU}(3)`$ asymptotic freedom with $`6`$ flavors equals $`b_3 = L_5 - L_3 = L_4 = 7 > 0`$ (`ym_qcd_asymptotic_freedom_lucas`), and pure-gauge $`b_0(G) = \frac{L_5}{F_4}h^\vee(G) = \frac{11}{3}h^\vee(G) \ge \frac{22}{3} > 0`$ holds for **every** compact simple Lie group $`G`$ (`universal_pure_ym_beta0_pos`).
   - At every shell cutoff, `sigma_continuum_wightman_closure_exists` constructs a certified `WightmanYangMillsMassGap g` whose mass is `b₀(g)·(2 log φ)`.
   - Classical Yang–Mills is Weyl conformally invariant ($`\Omega^{D-4} = 1`$) **if and only if** $`D = 4 = L_3 = F_4 + F_2`$ (`yang_mills_weyl_invariant_iff_dim_four`), mapping $`\mathbb{R}^4 \setminus \{0\}`$ conformally onto $`\mathbb{R}_\tau^1 \times S_R^3`$ (`radial_cylinder_metric_conformal`) where $`\pi_1(S^3) = 0`$ eliminates toron zero-modes and gives transverse gluon gap $`2/R > 0`$ (`s3_transverse_gluon_gap`).
   - On quasiperiodic $`\sigma`$-lattices, $`\varphi`$'s $`5`$-adic Diophantine bound $`|\varphi - p/q| \ge \frac{1}{(\sqrt{5}+1)q^2}`$ makes $`\psi^2`$-damped small-divisor perturbation series unconditionally `Summable` (`golden_diophantine_bound`, `kam_psi_series_summable`).
2. **Constructive Spectral Bosonic Measure & OS $`\to`$ Wightman Reconstruction (`YM-5`, `YM-7..YM-14`, `YM-17`)**:
   - **Osterwalder–Schrader Lemma 4.1 (`OSReconstruction.lean`)**: `os_iterated_power_contraction` proves that dyadic $`2^{k+1}`$ iteration of a symmetric semigroup with bounded forward orbits forces $`\|T_t x\| \le \|x\|`$.
   - **Concrete `SU(N)` Haar Measure and Loop Calculus (`CanonicalYangMillsObject.lean`)**: Proves `CompactSpace` for `Matrix.unitaryGroup` and `Matrix.specialUnitaryGroup`, constructs `latticeHaarMeasure4D`, proves closed-loop gauge invariance `wilsonLoopObs_gauge_invariant_and_norm_le_one`, and proves `OS0`/`OS3` of the finite-volume Haar integrals `ymSchwingerLatticeN`.
   - **$`4\mathrm{d}+1\mathrm{d}`$ Dimensional Separation (`DimensionalSeparation4Plus1.lean`)**: The composite singlet square $`:\!\Phi^2\!:`$ obeys Schur-product `OS2`, doubled gap $`2m_0 > 0`$, and $`U_4^{\text{box}} > 0`$ (`kallen_lehmann_composite_os2_and_double_gap`, `composite_box_ursell4_pos`). Sending $`R_5 \to 0^+`$ decouples every $`n \ge 1`$ fiber mode (`fiber_r5_to_zero_isolates_4d_zero_mode`).
   - **Derived Doeblin & Infinite-Volume Dobrushin Decay + Multiscale Golden RG Bridge (`MultiscaleRGMassGap.lean`, `YM-17`)**: Rather than assuming Euclidean exponential decay (`os_clustering`), `doeblin_markov_semigroup_exponential_decay` derives $`\|P^n f\|_{L^2(w)}^2 \le e^{-2n(-\ln(1-\delta))}\|f\|_{L^2(w)}^2`$ from positive transfer kernels $`p \ge \delta > 0`$, and `dobrushin_infinite_volume_exponential_decay` proves on **arbitrary / infinite** graphs $`\Lambda`$ (where `plaquetteNeighborCount4D_eq_18` proves $`18`$ plaquette neighbors in $`4\mathrm{D}`$ independently of box size $`L`$) that uniform row-sum contraction $`\gamma < 1`$ forces strict locality $`(C^n v)_x = 0`$ for $`n < \mathrm{dist}(x, B)`$ and infinite-volume exponential Neumann decay $`\sum_{n=0}^\infty (C^n v)_x \le \frac{M}{1-\gamma}e^{-(-\ln\gamma)\,\mathrm{dist}(x, B)}`$. Combining this with `os_prefactor_stripping_clustering` (which collapses **any** prefactor $`C_0 e^{-s\Delta}`$ to exact $`1 \cdot e^{-t\Delta}`$) and `golden_rg_beta_step_eq_sigmaCasimirMassGap` ($`\beta(a/\varphi) - \beta(a) = \Delta_\sigma(G)`$), `golden_multiscale_rg_derives_continuum_decay_and_wightman_gap` **derives** continuum exponential clustering and the Wightman mass gap $`m_{\text{phys}} = (-\ln\gamma_{\text{IR}})/a_{\text{IR}} > 0`$ from coarse-graining $`K`$ golden UV shells into the IR Dobrushin regime (`GoldenMultiscaleRGBridge g`).
   - **Inner-Fluctuation Coercivity & Constructive Bosonic Measure (`SpectralBosonicMeasure.lean`, `YM-14`)**: For self-adjoint truncated Dirac operators $`D`$ and inner fluctuations $`A`$ on $`\mathcal{H}_{\le \Lambda}`$, `inner_fluctuation_hs_coercive` proves $`\frac{1}{2}\|A\|_{\text{HS}}^2 - \|D\|_{\text{HS}}^2 \le \mathrm{Tr}((D + A)^2) \le 2\|A\|_{\text{HS}}^2 + 2\|D\|_{\text{HS}}^2`$. On any finite-dimensional real Hilbert space $`V`$ of self-adjoint spectral connections, `spectralPathPartition_pos_and_integrable` and `spectralPathExpectation_isometry_invariant` construct the **genuine Lebesgue bosonic path integral** $`\langle F\rangle_\Lambda = Z_\Lambda^{-1} \int_V F(A) e^{-S_\Lambda(A)}\, d\mathrm{vol}(A)`$, proving $`0 < e^{-B_1}(\pi/c_{\text{UV}})^{\dim V / 2} \le Z_\Lambda < \infty`$, $`\|\langle F\rangle_\Lambda\| \le M`$ uniformly in $`\Lambda`$ and $`\dim V`$, and **exact quantum gauge and continuous $`SO(4)/O(4)`$ path-integral invariance** $`\langle F \circ R\rangle_\Lambda = \langle F\rangle_\Lambda`$ at **every finite cutoff $`\Lambda`$** via `LinearIsometryEquiv.measurePreserving`.
   - **Strict Non-Gaussianity of the Quartic Yang–Mills Vertex (`quartic_ym_ursell_cumulant_neg`)**: Via the Fundamental Theorem of Calculus on $`\mathbb{R}`$, proves the exact Schwinger–Dyson equations $`2m_2 + 4\lambda m_4 = 1`$ and $`3m_2 = 2m_4 + 4\lambda m_6`$ for $`w_\lambda(x) = e^{-x^2 - \lambda x^4}`$ ($`\lambda > 0`$) and derives the **Lebowitz–Glimm–Jaffe connected 4-point cumulant identity** $`U_4(\lambda) = m_4 - 3m_2^2 = -4\lambda(m_2 m_6 - m_4^2) < 0`$ ($`U_4(\lambda) \ne 0`$).
   - **Higher-Derivative Ghost Defect Vanishing & Simultaneous Continuum `O(4) + OS2` Recovery (`pauli_villars_ghost_rp_defect_vanishes`, `spectral_path_continuum_subseq_o4_and_os2`)**: Proves that the finite-$`\Lambda`$ higher-derivative / Pauli–Villars propagator $`C_\Lambda(t) = \frac{e^{-mt}}{2m} - \frac{e^{-\Lambda t}}{2\Lambda}`$ violates positive-time reflection positivity by at most $`-(\sum_i \|c_i\|)^2 / (2\Lambda) \to 0`$ as $`\Lambda \to +\infty`$, and proves via Tychonoff compactness that **every** uniformly bounded sequence of $`O(4)`$-invariant spectral path integrals with vanishing RP defect $`\varepsilon_n \to 0`$ unconditionally admits a continuum subsequence $`\Lambda_{\varphi(k)} \to +\infty`$ simultaneously satisfying **OS0, exact continuous $`O(4)`$ rotational invariance, and exact `OS2` Osterwalder–Schrader reflection positivity**.
   - **Hilbert completion and energy bound (`OSReconstruction.reconstructWightman`)**: The GNS seminorm and `UniformSpace.Completion` give a Hilbert space, unit vacuum and contractive time shifts. The Dirichlet energy satisfies $`\Delta \|\psi\|^2 \le E(\psi)`$ on its vacuum-orthogonal domain. For the σ-tower, `SigmaTower.form_eq` identifies this energy on the entire completion with the expectation of the self-adjoint shell Hamiltonian; `SigmaTower.greatest_gap` gives its exact spectral gap. For the separate cylinder construction, `cylinder_1d_3d_wightman_closure_and_decompactification` gives a gap $`2/R`$ tending to zero.
3. **Full 4D Non-Abelian Wilson Lattice OS, Multi-Degree OS Hierarchy, UV/IR/$`SO(4)`$ Bridge, Wick Rotation & Streater–Wightman Reconstruction (`YangMills4DLatticeOS.lean`, `YangMillsEuclideanHierarchy.lean`, `YangMills4DUVIRBridge.lean`, `OSAnalyticContinuation.lean`, `WightmanReconstruction.lean`)**:
   - **Genuine 4D Non-Abelian Wilson Lattice Yang–Mills (`YangMills4DLatticeOS.lean`)**: For every compact Lie gauge group `D` (`SU(2), SU(3), SU(5), SU(N), ...`), even torus $`(\mathbb{Z}/2M\mathbb{Z})^4`$, and $`\beta \in \mathbb{R}`$, proves compact unimodularity (`instIsMulRightInvariantCompactHaarProb`, `instIsInvInvariantCompactHaarProb`), exact 4D local gauge invariance of action and Haar measure (`ymAction4D_gauge_invariant`, `latticeHaarMeasure4D_gauge_invariant`, `ymExpectation4D_gauge_invariant`), exact 4D torus translation invariance (`OS1_lat`, `ymLatticeSiteCorr_translate_invariant`), exact 4D Osterwalder–Seiler site-reflection action splitting and multi-degree positivity (`ymAction4D_split`, `splitConfig_measurePreserving`, `ym4D_os2_reflection_positive`, `ym4D_mixed_degree_curvature_os2`), and constructs the finite-volume 4D Yang–Mills OS Hilbert space `LatticeYMHilbert M D β` with unit vacuum `latticeYMVacuum_norm_one`.
   - **Full $`n`$-Point OS Hierarchy, UV/IR/$`SO(4)`$ Bridge & Non-Gaussianity (`YangMillsEuclideanHierarchy.lean`, `YangMills4DUVIRBridge.lean`)**: Formalizes `E0, E0', E1, E2, E3, E4`, proves `IsInteracting4 → ¬ IsGaussian4` via the centered 4-point Ursell cumulant, proves uniform $`n`$-point closed Wilson loop bounds $`\|\langle\prod W_{\gamma_i}\rangle\| \le 1`$, proves Seiler subsequential continuum-limit preservation of `E0, E0', E1, E2, E3, U_4` (including recovery of exact `E0 ∧ E1 ∧ E2 ∧ E3` from continuum $`SO(4)`$-covariant spectral truncations with vanishing RP defect $`\varepsilon_m \to 0`$), proves volume-independent 4D strong-coupling Dobrushin decay with gap $`-\log(36\beta) > 0`$ for $`0 < \beta < 1/36`$, and lifts `GoldenMultiscaleRGBridge` + prefactor stripping directly onto the multi-degree Borchers space `PosBorchers V` without assuming unit-prefactor clustering.
   - **OS II Complex-Analytic Wick Rotation & Streater–Wightman Reconstruction (`OSAnalyticContinuation.lean`, `WightmanReconstruction.lean`)**: Proves complex right-half-plane & multivariable forward-tube holomorphicity (`DifferentiableOn ℂ`), Euclidean restriction, $`\tau \to 0^+`$ Minkowski boundary limits, and exact `W2` spectrum support (including for the asymptotically-free Källén–Lehmann kernel `klAFKernel` via `Measure.HasTemperateGrowth`); and proves the full Streater–Wightman Reconstruction Theorem from `Wightman.Satisfies` (`W0`–`W6`): `WightmanHilbert`, `WordGram` converse, unit vacuum, unitary Poincaré representation `poincareRep`, dense invariant domain `wightmanDomain`, covariant Hermitian spacelike-microcausal field operators `fieldOp`, and uniqueness of the translation-invariant vacuum from `W6` (`wightmanVacuum_unique`).
   - **4D Non-Abelian $`SU(N)`$ Edge Theorems (`YangMills4DNonAbelianEdge.lean`)**: Proves unconditionally on `LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ)` exact 4D $`\mathbb{Z}_N`$ center symmetry forcing $`\langle P_L(\vec{x})\rangle_{L, SU(N), \beta} = 0`$ at all $`L \ge 1, N \ge 2, \beta \in \mathbb{R}`$ (`ym4D_polyakov_loop_vanishes_all_couplings`); exact 4D $`SU(2)`$ Haar moments and gauge-invariant plaquette Ursell cumulant $`U_4(\beta = 0) = -1/16 < 0`$ persisting on an open interacting coupling interval $`|\beta| < \beta_0`$ (`ym4D_su2_plaquette_ursell4_zero`, `ym4D_su2_plaquette_ursell4_neg_near_zero`); unconditional small-field Haar positivity and 4D Peierls large-field suppression (`smallFieldRegion_haar_pos`, `ym4D_large_field_peierls_bound_unconditional`); volume-uniform Balaban free-energy density bounds $`-\beta\varepsilon - c \le f_{L, D}(\beta) \le 0`$, exact $`SU(N)`$ Haar mean action $`\int S_W\,d\mu = 12 L^4`$ giving the sharp Jensen bound $`-\frac{3}{4}\beta \le f_{L, SU(N)}(\beta) \le 0`$, exact convexity via Hölder's inequality (`ym4D_freeEnergyDensity_convex`), and monotonic action ordering $`\beta_1 \le \beta_2 \implies \langle S_W\rangle_{\beta_2} \le \langle S_W\rangle_{\beta_1}`$ (`ym4D_mean_action_antitone`, `ym4D_suN_mean_action_bounds`).
   - **Route-Agnostic Clay Continuum Frontier & 4D Källén–Lehmann / Gaussian Benchmarks (`RouteAgnosticClayFrontier.lean`)**: Decouples the Jaffe–Witten §4 target (`ContinuumClayFrontier` + Lorentz-invariant `WightmanHasMassGap`) from any single constructive method, proving both bottom-up Wilson lattice (`ofLatticeFrontier`) and top-down continuum spectral-action (`ofTopDownSpectralLimit`) routes feed into full Streater–Wightman QFT reconstruction (`reconstructFullQFT`). Proves non-vacuity of `SatisfiesOS + Wightman.Satisfies + WightmanHasMassGap` via `vacFamily`, constructs nontrivial 4D massive Euclidean (`gaussian4DMassiveSchwinger`) and 4D Minkowski asymptotically-free Källén–Lehmann (`klAFGaussianWightman`, proving `W0–W3` + `WightmanHasMassGap` at $`\Delta_\sigma(g)`$ for all $`n \in \mathbb{N}`$) Gaussian Wick benchmarks, and proves (`topDown_missing_piece_theorem`) that no Gaussian/Wick extension can inhabit `ContinuumClayFrontier`.
   - **Continuum 4D Non-Gaussian Composite Field (`:φ²:`, $`U_4 > 0`$), $`U_4`$ Sign Dichotomy & Exact 4D Non-Abelian Yang–Mills Geometry (`ContinuumCompositeNonGaussian4D.lean`)**: Directly breaks the continuum 4D $`U_4 = 0`$ barrier via `compositeSqWightman g hg` ($`:\!\phi(x)^2\!:`$ built from `klAFMeasure4D g` with all-order `Measure.HasTemperateGrowth` and zero UV subtractions), proving unconditionally for all $`n \in \mathbb{N}`$: `W0`, full 4D Poincaré covariance `W1`, `W2`, **`WightmanHasMassGap` at doubled gap $`2\Delta_\sigma(g)`$**, Hermiticity `W3`, normal ordering $`W_1 = 0`$, strict 2-point positivity, and **`Schwinger.IsInteracting4` (`U₄ > 0`, `¬ IsGaussian4`)** from the 48 connected 4D 1-loop box graphs (`compositeSqWightman_master`). Proves the exact $`U_4`$ sign dichotomy (`compositeSqWightman_obstructs_negative_quartic`: $`0 \le \operatorname{Re}(U_4)`$ on all nonnegative momentum tests) separating free composite squares from genuine non-abelian Yang–Mills ($`U_4 < 0`$), proves exact continuum 4D $`SU(N)`$ non-abelian curvature gauge covariance $`F_{\mu\nu}(A^g) = g F_{\mu\nu}(A) g^{-1}`$, action gauge invariance $`\operatorname{Tr}(F_{\mu\nu}(A^g)^2) = \operatorname{Tr}(F_{\mu\nu}(A)^2)`$, and Bianchi identity $`D_\lambda F_{\mu\nu} + D_\mu F_{\nu\lambda} + D_\nu F_{\lambda\mu} = 0`$, and upgrades the frontier to `TrueYMContinuumClayFrontier` requiring a strictly negative same-field connected quartic witness ($`\operatorname{Re}(U_4) < 0`$).
   - **Master Unification & 4D Continuum Quartic Non-Abelian Dressing (`YangMillsMasterClosure.lean`)**: Bundles all five unconditional continuum & lattice pillars into `UnifiedSigmaYMArchitecture` / `yang_mills_master_closure`, proving unconditionally `TrueYMContinuumClayFrontier → ContinuumClayFrontier → WightmanReconstruction` (`WightmanHilbert`, `poincareRep`, `fieldOp`, vacuum uniqueness, `WightmanHasMassGap`, Hamiltonian gap $`\Delta > 0`$, `¬ IsGaussian4`, and strict separation `F.W ≠ compositeSqWightman g hg`). Couples `quarticYMUrsell4 lam < 0` to 4D massive propagators at $`\Delta_\sigma(g) > 0`$ to construct BOTH UV-regulated 4D Euclidean (`quarticDressedSchwinger4D`: `E0`, continuous `E1`, `E3`, and strictly negative $`\operatorname{Re}(U_4^{(\lambda)}) < 0`$) and 4D Minkowski AF (`quarticDressedWightman4D`: `W0–W3`, `WightmanHasMassGap` at $`\Delta_\sigma(g)`$, and $`\operatorname{Re}(U_4^{(\lambda)}) < 0`$) quartic-dressed hierarchies clearing `compositeSqWightman_obstructs_negative_quartic`, and isolates the exact remaining non-perturbative UV-removal obligations (`E0'`, all-$`n`$ `E2`/`W4`, `E4`/`W5`/`W6`, and negative $`U_4`$ persistence as $`\Lambda \to \infty`$) inside `QuarticDressedFrontierExtension`. Constructing an inhabitant of `TrueYMContinuumClayFrontier` for 4D non-abelian $`SU(N)`$ remains the open Clay Millennium Problem.

---

## Part IX — Closure

The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat \(\mathbb{R}^4\) continuum zero-mode — because that is what the minimal generator forces.

That sentence describes the [fiber reduction](./docs/CLOSURE.md). The [global gap transfer](./PhysicsTree/Gauge/SigmaHomogenization.lean) needs norm recovery and a time-correlation comparison for the same global dynamics. Fiber reduction by itself supplies neither estimate.

Manifold spin-connection PDEs, heat-kernel asymptotics on arbitrary curved \(4\)-manifolds, off-diagonal \(D_F\), and Tier-III boost homogenisation are further structure around the same spine. They are not a second Clay statement.
