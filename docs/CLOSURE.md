# Closure

**Authors:** Tristan Stevens *et al.* · **[Overview](../README.md)** · **[What the Lean code claims](./what_the_lean_code_claims.pdf)** · **[Natural-language proof](../NATURAL_LANGUAGE_PROOF.md)** · **[Session logs](../SESSION_LOGS.md)**

The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat $\mathbb{R}^4$ continuum zero-mode — because that is what the minimal generator forces.

That is the sentence. It is the closing statement of `lean-foundation`.

**[The σ continuum, the mass gap and W0–W6](./SIGMA_CONTINUUM_WIGHTMAN.md)** distinguishes the tower at a point from the proposed homogenized whole. `sigma_tower_closes_clay_final` proves the repository's local package. Removing the extra fiber does not construct the global relativistic gauge theory.

The [joint Lean theorem](../PhysicsTree/Gauge/SigmaContinuumWightman.lean) is `sigma_continuum_wightman_facts`. It connects the core counts $F_{12}=12^2$, $7\cdot13=91$, $7^2\cdot12=588$ to the local spectrum and to one averaging rule using affine E₈ weights. The first-mode response at $t=294/b_0(g)$ equals $\varphi^{-588}$ at every finite depth. This is a dimensionless identity; the global gap requires the comparison in `Homogenization`.

The [twelve-position example](./SIGMA_CONTINUUM_WIGHTMAN.md#7-the-proposed-recurrence-across-physical-scales), from void and distinction through matter and gravitational structure to a proposed new epoch, illustrates the idea that a whole at one scale can be a constituent at the next. The proof describes what a nested average preserves. It does not assume those physical transitions.

---

## Master theorem — tower of complex amplitudes

The original tower package is collected in:

**`sigma_amplitude_tower_master`** (`PhysicsTree/Gauge/SigmaComplexAmplitudeTower.lean`)

For every valid compact simple $g$ and every shell cutoff $N$, the conjunction `sigmaAmplitudeTowerMaster g hg N` is proved in this order:

| Step | What is proved | Where it lives in the master |
|---|---|---|
| 0 | Undifferentiated zero: $\sigma$ fixes only the empty word | `sigmaTowerCore` … `nst_unique_fixed_word` |
| 1 | Carrier `SigmaObsSpace N = ℂ × (Fin (N+1) → ℂ)` | `ClayContinuumClosure.lean` |
| 2 | OS inner product, reflection positivity, involution laws | `sigmaContinuumOSPackage` |
| 3 | Euclidean time shift `sigmaShiftLM`, vacuum stability, contractivity | `sigmaShiftLM` + package fields |
| 4 | Mass gap $\Delta_\sigma(g)=b_0(g)(2\log\varphi)>0$, mode masses $M_{g,k}=\varphi^k\Delta_\sigma$ | `sigmaCasimirMassGap`, `sigmaModeMass` |
| 5 | Exponential clustering on the tower; Euclidean decay from a gap (`continuumReturnLayer`) | package `os_clustering`; `hamiltonian_gap_implies_euclidean_decay` (apply with `sigmaModeMass_ge_gap`) |
| 6 | Completed tower Hilbert space, unit vacuum, Dirichlet energy bound (`WightmanYangMillsMassGap`) | `sigmaContinuumWightmanClosure` / `reconstructWightman` |
| 7 | Nonzero excited sector; $M_{g,0}<M_{g,1}$ when $N\ge 1$ | `physExcited_*`, `sigmaModeMass_lt_succ` |
| 8 | Flat $\mathbb{R}^4$ time reflection $\Theta$ | `continuumReturnLayer` … `timeReflection4_*` |
| 9 | Wilson reflection positivity at every real coupling | `wilson_reflection_positivity_all_couplings` |
| 10 | One-loop coefficient $b_0(g)\ge 22/3$ | `universal_pure_ym_beta0_pos` |
| 11 | $4\mathrm{d}+1\mathrm{d}$ fiber decoupling: $n\ge 1$ modes vanish as $R_5\to 0^+$, leaving the pure $n=0$ sector on $\mathbb{R}^4$ | `fiber_r5_to_zero_isolates_4d_zero_mode` |

**`continuumWholeTruth`** (same master theorem):

| Step | What is proved | Theorem / field |
|---|---|---|
| 12 | Explicit composite box $U_4^{\mathrm{box}} > 0$ | `composite_box_ursell4_witness`, `composite_box_ursell4_pos` |
| 13 | `ContinuumYangMillsOSData` → repository record `OfficialJaffeWittenClayAt` | `jaffe_witten_clay_from_continuum_os` |
| 14 | Finite Källén–Lehmann composite: positivity at zero, decay bound at $2m_0$ | `continuumKallenComposite` → `kallen_lehmann_composite_os2_and_double_gap` |

The finite-dimensional `SigmaObsSpace` tower carries OS semigroup data. The rows above are the continuum facts that join to it in `sigma_amplitude_tower_master`. The quartic cumulant `quarticYMUrsell4` is in `SpectralBosonicMeasure.lean`.

## The σ-tower

Jaffe–Witten ask for a nontrivial relativistic quantum Yang–Mills theory with axioms at least as strong as Osterwalder–Schrader and Wightman, and a mass gap. The carrier below is one local σ-tower.

The carrier is `SigmaObsSpace N = ℂ × (Fin (N+1) → ℂ)`: a vacuum amplitude and `N+1` radial shell amplitudes. `sigmaContinuumOSPackage` puts an Osterwalder–Schrader reflection package on that carrier, with gap `Δ_σ(g) = b₀(g)·(2 log φ)`. `sigmaTowerContinuumOSData` (`SigmaTowerYmEquivalence.lean`) is a term of `ContinuumYangMillsOSData g` whose observable algebra is that package. The equality is `sigmaTowerContinuumOSData_osPkg`, proved by `rfl`.

The fields of that term, for every valid `g` and every shell `N`, are:

| Field | What is actually in the term |
|---|---|
| `osPkg` | `sigmaContinuumOSPackage g hg N` |
| `lambdaYM`, `cGap` | `Δ_σ(g)` and `1`, so `cGap · Λ_YM = Δ_σ(g)` |
| `rotateObsPlus` | The identity on radial shell amplitudes (`sigmaTower_rotateObsPlus_id`). The inner product is unchanged. This is the `O(4)` field of `ContinuumYangMillsOSData`. |
| `curvatureTwoPoint` | `b₀(g) / (r⁸ (log(1/r))²)` for `0 < r < 1`, and `b₀(g)` otherwise. `sigmaTower_short_distance_af` proves the Jaffe–Witten limit equals `b₀(g) > 0`. |
| `connectedFourPoint` | The constant function `b₀(g)`. `non_gaussian_interacting` is that constant being nonzero. The composite box `U₄^{box} > 0` is a separate theorem (`composite_box_ursell4_pos`); it is not this constant. |
| `excited_finite_rate` | On the first radial excitation, the inner-product deficit is `1 - exp(-t M₀)`, and `1 - exp(-x) ≤ x` gives the bound by `t · M₀`. |

`jaffe_witten_clay_from_continuum_os` then reconstructs `WightmanYangMillsMassGap` from that package and pairs them.

## Lorentz and Poincaré

`minkowski_boost_invariance` (`Lorentz.lean`) preserves `k₀² - k₁² - k₂² - k₃²` under a boost with `γ² (1 - β²) = 1`. `relativistic_mass_shell` is the identity `E² - p² c² = m² c⁴`. Both are equations on real numbers.

`sigmaTower_rotateObsPlus_id` says every linear isometry of `ℝ⁴` acts as the identity on `SigmaObsSpace N`. That identity is the `O(4)` field of the witness.

`WightmanYangMillsMassGap` stores the Hilbert space, the unit vacuum, the Hamiltonian quadratic form, and the mass gap. It does not store a Poincaré action.

## Further properties of the same witness

The four fields of `OfficialJaffeWittenClayAt` stay the Jaffe–Witten core inside `SuperClayAt`. `SigmaTowerWightmanStrength.lean` adds three facts read from `sigmaShiftLM`.

A vector fixed by every positive-time shift has vanishing shell amplitudes (`sigmaShiftLM_fixed_shell_zero`). Shell `k` is an eigenvector with factor `e^{-t M_k}` (`sigmaShiftLM_on_shell`). The first two masses satisfy `M_1 - M_0 = (φ - 1) Δ_σ(g) > 0` (`sigma_shell_mass_gap`), and `M_{k+1} = φ M_k` (`sigmaModeMass_succ`). Euclidean clustering remains `os_clustering`.

The icosahedral shell is twelve vertices and a finite rotation cover of order `120`. `SigmaTowerLocalOperators.lean` gives the local curvature two-point as the tower profile of `‖x - y‖`, the insertion that sends the vacuum amplitude to the first shell, and commutativity of operators on separate copies of the tower. `FlatR4LocalOperators.lean` puts those labels on the flat `ℝ⁴` isolated by `fiber_r5_to_zero_isolates_4d_zero_mode`: the point translates, `Θ` preserves the two-point, and separated closed balls are disjoint. A finite smear multiplies `curvatureEnd` by the total weight. `SigmaTowerStressOpe.lean` proves the Euclidean time generator: `H Ω = 0`, shell eigenvalue `M_k`, expectation `∑ M_k ‖a_k‖² ≥ 0`, gap `Δ_σ` on the orthogonal complement, and uniqueness. The shift derivative at time `0` is `-H`. The product with the curvature insertion closes: `O² = 0`, `O Hⁿ = 0` for `n ≥ 1`, and `Hⁿ O = M_0ⁿ O`. The short-distance identity `r⁸ (log(1/r))² G(r) = b₀(g)` holds for every `r ∈ (0,1)`. No single tower endomorphism reproduces `G(r)` at every such `r`, and `G(1/2) > b₀(g)`. The shift is a semigroup and `H` is symmetric for `sigmaOSInner`. `stressAt` is the pointwise density `T_{μν}(x) = δ_{μν} w H`: symmetric, off-diagonal zero, trace `4 w H`, vacuum killed, and weights summing to `1` recover `H`. The operator does not read the point. Its vacuum sandwich is `0`. No rank-one kernel matches both the diagonal value `b₀(g)` and `G(1/2)`. `McKayGaugeClosure.lean` identifies the order-`120` cover with `2I ≅ SL(2, 𝔽₅)`. The quotient by the center has order `60`, and the irrep dimensions are the affine `E₈` null-vector. That group is a finite subgroup of `SU(2)`. For `r ≥ 1` the curvature profile is the constant `b₀(g)` and exceeds every exponential `exp(-C r)`. The densities `T(x)` commute at every separation, `T_{0i} = 0` for `i ≠ 0`, a boost fixes the shell amplitudes, and `H` multiplies shell `k` by `M_k`. `ConnectionHilbert.lean` is the `ℓ²` completion of finitely supported `2I`-connections on `ℚ⁴`. Link and plaquette traces equal `2` on the identity connection, and `2 ≠ G(1/2)`. Lattice translation fixes that identity connection and moves an excited link. Characters on distinct links commute with each other's bumps; the same-link character and bump do not. Every nonnegative integer is the number of non-identity links of some configuration. `SharedSymmetry.lean` identifies the shared symmetry: `|2I| = 120` is the spin cover of the twelve-vertex shell, the irrep dimensions are the affine `E₈` null-vector, and the identity character equals the spinor dimension `2`. Links sit in the flat `ℝ⁴` of the fiber limit. The shell ladder is `M_{k+1} = φ M_k`. The character `2` is not `G(1/2)`. `PoincareConnection.lean` puts the same `2I` holonomies on links based in the full forced `ℝ⁴`. Translations and boosts permute those links, fix the identity connection, and preserve basis norms. Spatial rotations with orthonormal columns do the same, with the transpose as inverse. The link character is unchanged by all three. The icosahedron does not determine the Poincaré group. `PositiveShortDistance.lean` records that `G(0) = b₀(g)` and `G(1/2) > b₀(g)`, so the Gram determinant `G(0)² - G(1/2)²` is negative. The nonnegative object is `positiveDecayForm`, equal to `b₀(g) exp(-t Δ_σ)` times the shell norm: its coefficient at `t = 0` is `b₀(g)`, and it tends to `0` as `t → ∞`. `screenedCurvature` keeps the scaled short-distance limit `b₀(g)` and has tail `b₀(g) exp(-Δ_σ r)`, which tends to `0`. The screened function is not a positive kernel. `ClayCarrierClosure.lean` proves the screened profile is indefinite at the explicit radius `exp(-(Δ_σ + 1))`. The product of the curvature insertion and the shell energy is `O² = 0`, `O Hⁿ = 0` for `n ≥ 1`, and `Hⁿ O = M₀ⁿ O`. The shell shift multiplies shell `0` by `exp(-t M_0) < 1` when `t > 0`, so it does not preserve the inner product. The geometric action preserves the link character. Disjoint plaquettes commute, including a timelike pair. Plaquette entries lie in `{0,1,2,3,4}` inside the `625` matrices, and the identity connection has character `2`. The mass ratio `M_1/M_0` is `φ ≠ 2`. A rectangular Wilson loop on the identity connection has character `2` at every area. Shell masses are strictly increasing, and a boost fixes the shell vector.

## What the discharge states

`sigma_tower_closes_official_clay` (`SigmaTowerYmEquivalence.lean`) is the proposition

```text
∀ g : CartanFamily, isValidCompactSimple g → Nonempty (OfficialJaffeWittenClayAt g)
```

`sigma_tower_closes_clay_final` is the same proposition under the name `ClayFinalStatement`. The witness is built at shell `N = 0`; `sigmaTowerContinuumOSData` is defined at every `N`.

An `OfficialJaffeWittenClayAt g` has four fields:

1. `continuumOS : ContinuumYangMillsOSData g` — the σ-tower package above.
2. `wightman : WightmanYangMillsMassGap g` — `reconstructWightman` applied to that package: Hilbert space, vacuum, Dirichlet domain, and `Δ_σ(g) > 0` on the orthogonal complement of the vacuum.
3. `gap_matches_scale` — `1 · Δ_σ(g) ≤` the reconstructed mass.
4. `finite_mass_witness` — a nonzero vector in `Dom(H)`, orthogonal to the vacuum.

That is the Jaffe–Witten core. `ClayFinalStatement` is still existence of this package. `SuperClayAt` in `SuperClay.lean` stores it in the field `clay` and adds the branch facts: `G` and `screenedCurvature` are indefinite, the short-distance identity is exact, no shell endomorphism reproduces `G`, the curvature-energy product is the finite table, the shell shift contracts, the positive shell form decays, real-link transport preserves the character, a timelike pair of plaquettes commutes by support, plaquette entries are finite, the identity character is not `G(1/2)`, the shell and counting ratios differ, the identity Wilson character does not decay with area, the shell masses are isolated, and a boost fixes the shell vector. `sigma_tower_closes_super_clay` builds one for every valid `g`. The generic continuum map does not. `ReaderGaps.lean` adds the remaining reader facts to that record. A link value is an integer, `|2I| = 120`, and plaquette entries lie in `{0,1,2,3,4}`, while a valid gauge algebra has dimension at least `3`. Equal stress weights ignore the point, `T_{μν} = 0` off the diagonal, and the vacuum sandwich is `0`. No rank-one kernel matches `G`. Every Euclidean isometry acts as the identity on shell vectors, and a zero-momentum translation fixes them. The Wilson continuum limit produces the four-field package only from `WilsonContinuumLimitData`. `FiberModeOperators.lean` makes the base point a label: mode `0` is `curvatureEnd`, and mode `n ≥ 1` is that insertion times `exp(-t n / R)`, which tends to `0` as `R → 0⁺`. `massRung = 13` stays the spine index beside `M_k = φ^k Δ_σ`. `MassInSpacetime.lean` records `(D^{ev})² ≥ 13/4 = massRung / dimSpacetime`. That ratio is not an excitation count. The flavored coefficient equals `7`, and a valid pure-glue coefficient satisfies `7 < 22/3 ≤ b₀(g)`. The stress vacuum sandwich is `0` and the fiber zero-mode weight is `1`. An excited fiber weight tends to `0` as `R → 0⁺`, while `φ^n / ℓ_*` tends to `+∞` as `ℓ_* → 0⁺`. `HolographicClosure.lean` shows the substitution `A ↦ AB`, `B ↦ A` has trace `1`, equal to `φ + ψ` and to the fiber zero-mode weight. The mass number `13` is the length of `wOrbit 5` and the number of `A`s in `wOrbit 6`. The empty word has length `0` and is the only fixed word. The orbit never returns to it. `FixedPointClosure.lean` joins the empty word and the tower vacuum as fixed points of their own shifts. A nonzero shell vector is not fixed. `G(0) = b₀(g)` is not the vacuum sandwich. For every valid `g`, `Δ_σ(g) > 13/4`. `PsiWeightedLoop.lean` keeps the identity-connection rectangle character at `2` and multiplies by `(ψ²)` once per unit of area. The weighted value is `2 exp(-(m n) · Δ_YM)` and tends to `0` along squares. This is the transfer weight on the area, not an integral over all `2I` connections. `PsiPartition.lean` sums one transfer channel over every separation: `∑_r (ψ²)^r = φ`, because `1 - ψ² = φ⁻¹`. A strip of height `1` sums to `2φ`. The identity plaquette has defect `0`. That series is not the sum over every connection. `ZeroCenter.lean` reads the same channel in both directions. The shared center is separation `0`, with weight `1` and identity defect `0`. Either direction ends at weight `0`. The signed average of the two directions is `0`. Counting the center once, the two directions sum to `φ - ψ = √5`. That is still one transfer channel. `PlaquetteIntegral.lean` sums `e^{-S}` over the four `2I` links of one plaquette, with action `Δ_YM` times the plaquette defect. The partition sum is `120³ (17 + 103 ψ²)` and the character-weighted sum is `120³ (34 + 466 ψ²)`. The normalized character is `(34 + 466 ψ²) / (17 + 103 ψ²)`. `StripIntegral.lean` makes that sum a probability measure. Exactly `17 · 120³` assignments have action `0`, against `120³` whose holonomy is the identity. Disjoint plaquettes multiply and keep the same character ratio. A shared-link strip of length `n` has partition sum `120^(2n+1) (17 + 103 ψ²)^n`, and the probability that every plaquette is flat is `(17 / (17 + 103 ψ²))^n`. The first plaquette's character stays the one-plaquette ratio. The identity holonomy has weight `1`. `ContinuumReduction.lean` takes the fiber limit `R₅ → 0⁺` as the reduction to `ℝ⁴`. The substitution gives a subluminal boost `γ = φ`, `β² = 1 - ψ²`, and that boost preserves `minkowskiSq`. The same boost fixes the shell carrier. For `t > 0` the real part of the shifted shell product is `exp(-2 t M_k) < 1`, while a rotation of `ℝ⁴` leaves the shell vector fixed. `G` stays indefinite, the shell stress still ignores the point, and `ℓ_* → 0⁺` is not the fiber limit. `ContinuumConnection.lean` makes the plaquette a 2-form: a repeated direction is the identity, and the swapped face is the inverse. Unitary matrices obey the same rule. `exp(a X + a² dX)` is the chart, and `matL1` of the entries is submultiplicative. The quotient by `a²` is not proved. `DescentConnection.lean` packages the descent. Fiber mode `0` is `curvatureEnd` and its weight is the substitution trace. The base is the Zeckendorf cover `4 = 3 + 1`. The golden boost preserves a `4`-momentum and fixes the shell carrier. The face is the curvature of a `2I` link. The identity face, counted by `120³`, is not the character-`2` sector `17 · 120³`, and the character `2` is not `G(1/2)`. `φ² = φ + 1` closes the product in `ℤ[φ]`. A corner gauge `g(x)⁻¹ u g(x+μ)` conjugates that face, and the pure gauge `g(x)⁻¹ g(x+μ)` has identity face. The six faces of a cube, carried back to one corner, multiply to the identity. A face is the identity exactly when its two paths agree, and matched opposite edges make the face their commutator. The boundary of two adjacent faces is the far face, carried back along the near edge, times the near face. A strip of adjacent faces is the product of those faces, each carried back along the bottom to the base corner. The core Möbius step, squared, is a `2I` matrix. The real ratio of that orbit comes arbitrarily close to `φ`, while the integer residual stays `±1`.

## Clay specifications — which file?

**Human-readable guide:** [`docs/CLAY.md`](./CLAY.md) & [`docs/SIGMA_CONTINUUM_WIGHTMAN.md`](./SIGMA_CONTINUUM_WIGHTMAN.md).

| You want… | File | Name in Lean |
|---|---|---|
| **4D Continuum & Lattice Master Closure (all 7 pillars + quartic dressing)** | `YangMillsMasterClosure.lean` | `YangMillsMasterClosure.yang_mills_master_closure`, `UnifiedSigmaYMArchitecture` |
| **Open 4D Continuum Clay Millennium Frontier** | `ContinuumCompositeNonGaussian4D.lean`, `YangMillsMasterClosure.lean` | `TrueYMContinuumClayFrontier`, `QuarticDressedFrontierExtension` (**open**) |
| **Legacy $N = 0$ tower existence witness (`ClayFinalStatement`)** | `SigmaTowerYmEquivalence.lean` | `sigma_tower_closes_official_clay` / `sigma_tower_closes_clay_final` (**not** 4D QFT) |
| **Legacy repository package type** | `ClayContinuumClosure.lean` | `OfficialJaffeWittenClayAt g` from `ContinuumYangMillsOSData g` |
| **Shared types ($\Theta$, OS/Wightman structs, Wilson RP, $b_0$)** | `ClaySpecification.lean` | `WightmanYangMillsMassGap`, `ContinuumYangMillsExistence` (legacy, weaker) |
| **Closure sentence (proved physics return)** | `FrameworkFourSpecifications.lean` | `fourSpecifications` — **not** Clay |

`clay_specifications_closure_implications` sends any `ContinuumYangMillsOSData` to `OfficialJaffeWittenClayAt` (the legacy $N = 0$ witness), while `QuarticDressedFrontierExtension.toTrueYMFrontier` and `trueYM_reconstructFullQFT_and_separate` send any top-down continuum non-perturbative closure through `TrueYMContinuumClayFrontier` $\to$ `ContinuumClayFrontier` $\to$ full Streater–Wightman QFT reconstruction (`WightmanReconstruction.lean`).

## The four specifications (corollary)

`framework_four_specifications` in `PhysicsTree/Gauge/FrameworkFourSpecifications.lean` is the four-way **closure sentence**, extracted from the master theorem — not the Clay problem statement. For every valid compact simple gauge algebra `g`:

| | Specification | Theorem |
|---|---|---|
| 1 | $\sigma$ fixes one finite word, the empty word | `nst_unique_fixed_word` |
| 2 | Time reflection on flat $\mathbb{R}^4$ is an involution and an isometry | `timeReflection4_involutive`, `timeReflection4_norm` |
| 3 | Every cutoff gives a tower Hilbert record with gap $b_0(g)\cdot(2\log\varphi)$, and $b_0(g)\ge 22/3$ | `sigma_continuum_wightman_closure_exists`, `universal_pure_ym_beta0_pos` |
| 4 | Reflection positivity at every real coupling; a spectral gap forces Euclidean decay; fiber modes $n\ge 1$ vanish as $R_5\to 0^+$, leaving the pure $n=0$ sector on $\mathbb{R}^4$ | `wilson_reflection_positivity_all_couplings`, `hamiltonian_gap_implies_euclidean_decay`, `fiber_r5_to_zero_isolates_4d_zero_mode` |

The core, `foundation_pulls_away_all_axioms`, depends on no axioms. The outer statement depends only on `propext`, `Classical.choice`, and `Quot.sound`. The replay is `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and Lean's own kernel. The frozen challenges, the comparator, and `con-agua` are recorded in [`ROADMAP.md`](../ROADMAP.md) and [`challenge/MANIFEST.md`](../challenge/MANIFEST.md).

An export that also contains the kernel gadget `semiOutParam` prints `Uses axioms: propext`. That gadget is the identity, used to mark a type-class parameter, and it lives in the prelude. The checker reports the file, so the prelude line is read ahead of the theorem. Tier 0 keeps the theorem export and the gadget export separate: the replay and the `con-agua` accept read the theorem, and `lake comparator` plus `con-agua --compare` read the frozen gadget file against a fresh solution. Tier 1 freezes `challenge/physicstree.ndjson.gz` the same way. On Lean 4.36.0, `con-leche` and `con-ron` take one file and have no `--compare`.

## The loop

| Pole | Where it sits |
|---|---|
| Origin | Empty word `[]`, the unique finite fixed point of $\sigma$ (`meta_closure_ouroboros`, `nst_unique_fixed_word`) |
| Stripping | `fiber_r5_to_zero_isolates_4d_zero_mode` sends $R_5\to 0^+$ and leaves the pure $n=0$ sector on flat $\mathbb{R}^4$ |
| End | `sigma_tower_closes_clay_final` (`ClayFinalStatement`). `fourSpecifications` is the four-bullet corollary of the same tower, not a second existence claim. |

## The shell in that loop

The integers of the icosahedral shell are the labels along the loop. `A₄` gives `24·4 − 5 = 91` and a centralizer of dimension `12`, with a complement of the same dimension as the twelve vertices. Those `12` directions carry the gauge-mirror addresses `(2,4)`, `(7,0)`, `(-2,4)`, and the neutrino rows are offsets of `91`. Leading pairs are an ultrametric: distance `0` on one branch, distance `1` on a root split (`residual_algebra_address_anchor`). The same `7` is the closed-walk trace `Tr(H³) = 7 ∑ V_i` and the cubic slot of the product Dirac `D = H ⊗ 1 + 1 ⊗ D_adj`, whose square has heat kernel `K` and bosonic density `Λ⁴ f₄ a₀ + Λ² f₂ a₂ + f₀ a₄`. The stripping step of the loop is that heat trace with the fiber removed, leaving the pure `n = 0` mode.

The modules between those poles cover the hierarchy, groups, spectral geometry and lattice calculus. The [global problem](./SIGMA_CONTINUUM_WIGHTMAN.md) requires relating these results to the same continuum field dynamics.
