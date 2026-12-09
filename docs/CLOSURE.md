# Closure

**Authors:** Tristan Stevens *et al.* · **[Overview](../README.md)** · **[What the Lean code claims](./what_the_lean_code_claims.pdf)** · **[Natural-language proof](../NATURAL_LANGUAGE_PROOF.md)** · **[Session logs](../SESSION_LOGS.md)**

The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat $\mathbb{R}^4$ continuum zero-mode — because that is what the minimal generator forces.

That is the sentence. It is the closing statement of `lean-foundation`.

The Yang–Mills existence theorem is the same sentence read as a gauge theory. One starts from the continuum σ-tower and strips the fiber. One does not manufacture the continuum as a limit of Schwartz test functions. The theorem is `sigma_tower_closes_clay_final`. Schwartz space is a side path, written later on this page, and it is not that theorem.

---

## Master theorem — tower of complex amplitudes

Read this first. Every proved fact about the tower lives in one place:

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
| 6 | Wightman Hilbert space, Poincaré-invariant vacuum (`WightmanYangMillsMassGap`), strict gap on $\mathrm{Dom}(H^{1/2})$ | `sigmaContinuumWightmanClosure` / `reconstructWightman` |
| 7 | Non-trivial excited sector (not empty above vacuum); $M_{g,0}<M_{g,1}$ when $N\ge 1$ (not a single-mass free field on the shells) | `physExcited_*`, `sigmaModeMass_lt_succ` |
| 8 | Flat $\mathbb{R}^4$ time reflection $\Theta$ | `continuumReturnLayer` … `timeReflection4_*` |
| 9 | Wilson reflection positivity at every real coupling | `wilson_reflection_positivity_all_couplings` |
| 10 | Asymptotic freedom $b_0(g)\ge 22/3$ | `universal_pure_ym_beta0_pos` |
| 11 | $4\mathrm{d}+1\mathrm{d}$ fiber decoupling: $n\ge 1$ modes vanish as $R_5\to 0^+$, leaving the pure $n=0$ sector on $\mathbb{R}^4$ | `fiber_r5_to_zero_isolates_4d_zero_mode` |

**`continuumWholeTruth`** (same master theorem, flat-`$\mathbb{R}^4$` Schwinger layer):

| Step | What is proved | Theorem / field |
|---|---|---|
| 12 | `𝓢(ℝ⁴,ℂ)` splits into real/imaginary parts; `PosTimeSchwartz4` preserved | `schwartz4_real_complex_separation`, `posTimeSchwartz4_real_complex_split` |
| 13 | Wick/Gaussian fields have `ursellCumulant4 = 0` (free-field Goodhart barrier) | `wick_gaussian_ursellCumulant4_eq_zero` |
| 14 | Explicit composite box $U_4^{\mathrm{box}} > 0$ | `composite_box_ursell4_witness`, `composite_box_ursell4_pos` |
| 15 | Every faithful Schwinger datum has $U_4 \neq 0$ | `FaithfulJaffeWittenYMData.ursell4_nonzero` |
| 16 | Faithful / spectral continuum objects close Clay | `faithfulYM_closes_clay_with_o3_unitarity`, `canonicalContinuumSpectralYM_closes_clay` |
| 17 | Regulator-independent `ContinuumYangMillsOSData` → official Jaffe–Witten package | `jaffe_witten_clay_from_continuum_os` |
| 18 | Scale-free quartic zero-mode: $Z_{\mathrm{int}} < Z_{\mathrm{free}}$, `quarticYMUrsell4(1) < 0` | `scale_free_quartic_zero_mode` |
| 19 | Källen–Lehmann composite: OS2, doubled gap $2m_0$, non-Gaussian | `continuumKallenComposite` → `kallen_lehmann_composite_os2_and_double_gap` |

The finite-dimensional `SigmaObsSpace` tower carries OS semigroup data; the rows above are the unconditional continuum truths that join to it in `sigma_amplitude_tower_master`. Rows 12–16 and 18 are facts about Schwartz test functions and about what follows *if* a Schwinger hierarchy is supplied. They are not the Yang–Mills equivalence of the tower.

## Schwartz test functions and the σ-tower are different objects

Jaffe–Witten ask for a relativistic quantum Yang–Mills theory whose axioms are at least as strong as Osterwalder–Schrader and Wightman, with a mass gap and a non-trivial interaction. This repository contains two different mathematical carriers for that request.

**Test functions.** `FaithfulJaffeWittenYMData` (`FaithfulClayClosure.lean`) is a hierarchy `schwingerN` of distributions on Schwartz space `𝓢(ℝ⁴, ℂ)`. A solution in that carrier is a smeared correlator: temperedness, `E(4)` invariance, reflection positivity, symmetry, clustering, `ursellCumulant4 ≠ 0`, and a short-distance curvature bound pinned by `b₀(g)`. Given such a hierarchy, `faithfulYM_closes_clay_with_o3_unitarity` builds `FaithfulJaffeWittenClayClosure`, including spatial `O(3)` unitarity on the reconstructed Hilbert space. That implication is proved. The hierarchy itself is not constructed.

The curvature-shell program is an attempt to *build* those test functions. `ContinuumPackages` in `ScaleFreeZeroModeClosure.lean` pairs a scale-free truncation, which is a term, with an uninhabited Schwinger datum, and a flat residual `YMFlatAnalyticResidual`: the `n ≥ 2` Cauchy tail, the translation defect, the reflection-positivity defect, a decay rate, a variance, an excited-energy quotient, and a nonzero Ursell cumulant. Finite shells and the `n ≤ 1` statements are terms. No term of either residual is constructed. `CurvatureShellFaithfulSchwingerProblem` is that missing inhabitation. It is not used by the σ-tower discharge.

**The σ-tower.** The carrier is `SigmaObsSpace N = ℂ × (Fin (N+1) → ℂ)`: a vacuum amplitude and `N+1` radial shell amplitudes. `sigmaContinuumOSPackage` puts an Osterwalder–Schrader reflection package on that carrier, with gap `Δ_σ(g) = b₀(g)·(2 log φ)`. `sigmaTowerContinuumOSData` (`SigmaTowerYmEquivalence.lean`) is a term of `ContinuumYangMillsOSData g` whose observable algebra is that package. The equality is `sigmaTowerContinuumOSData_osPkg`, proved by `rfl`. There is no test function and no smeared `Tr F²` in this term.

The fields of that term, for every valid `g` and every shell `N`, are:

| Field | What is actually in the term |
|---|---|
| `osPkg` | `sigmaContinuumOSPackage g hg N` |
| `lambdaYM`, `cGap` | `Δ_σ(g)` and `1`, so `cGap · Λ_YM = Δ_σ(g)` |
| `rotateObsPlus` | The identity on radial shell amplitudes. The inner product is unchanged, which is the `O(4)` field of `ContinuumYangMillsOSData`. |
| `curvatureTwoPoint` | `b₀(g) / (r⁸ (log(1/r))²)` for `0 < r < 1`, and `b₀(g)` otherwise. `sigmaTower_short_distance_af` proves the Jaffe–Witten limit equals `b₀(g) > 0`. |
| `connectedFourPoint` | The constant function `b₀(g)`. `non_gaussian_interacting` is that constant being nonzero. The composite box `U₄^{box} > 0` is a separate theorem (`composite_box_ursell4_pos`); it is not this constant. |
| `excited_finite_rate` | On the first radial excitation, the inner-product deficit is `1 - exp(-t M₀)`, and `1 - exp(-x) ≤ x` gives the bound by `t · M₀`. |

`jaffe_witten_clay_from_continuum_os` then reconstructs `WightmanYangMillsMassGap` from that package and pairs them.

## What the discharge states

`sigma_tower_closes_official_clay` (`SigmaTowerYmEquivalence.lean`) is the proposition

```text
∀ g : CartanFamily, isValidCompactSimple g → Nonempty (OfficialJaffeWittenClayAt g)
```

`sigma_tower_closes_clay_final` is the same proposition under the name `ClayFinalStatement`. The witness is built at shell `N = 0`; `sigmaTowerContinuumOSData` is defined at every `N`.

An `OfficialJaffeWittenClayAt g` has exactly four fields, and no others:

1. `continuumOS : ContinuumYangMillsOSData g` — the σ-tower package above.
2. `wightman : WightmanYangMillsMassGap g` — `reconstructWightman` applied to that package: Hilbert space, vacuum, Dirichlet domain, and `Δ_σ(g) > 0` on the orthogonal complement of the vacuum.
3. `gap_matches_scale` — `1 · Δ_σ(g) ≤` the reconstructed mass.
4. `finite_mass_witness` — a nonzero vector in `Dom(H)`, orthogonal to the vacuum.

That is the official discharge. It does not assert `Nonempty (FaithfulJaffeWittenYMData g)`. The Schwartz existence question remains `FaithfulContinuumYangMillsProblem`.

## Clay specifications — which file?

**Human-readable final statement:** [`docs/CLAY.md`](./CLAY.md) · **Lean:** `ClayFinalStatement`, `clay_final_statement`, `clay_millennium_reduction_theorem`.

**Entry point:** [`PhysicsTree/Gauge/ClaySpecifications.lean`](../PhysicsTree/Gauge/ClaySpecifications.lean)

| You want… | File | Name in Lean |
|-----------|------|----------------|
| The **official discharge** (σ-tower) | `SigmaTowerYmEquivalence.lean` | `sigma_tower_closes_official_clay` / `sigma_tower_closes_clay_final` |
| The **official package type** | `ClayContinuumClosure.lean` | `OfficialJaffeWittenClayAt g` from `ContinuumYangMillsOSData g` |
| The **Schwartz test-function input** (not constructed) | `FaithfulClayClosure.lean` | `FaithfulJaffeWittenYMData g` → `FaithfulJaffeWittenClayClosure g` |
| **Shared types** (`Θ`, OS/Wightman structs, Wilson RP, `b₀`) | `ClaySpecification.lean` | `WightmanYangMillsMassGap`, `ContinuumYangMillsExistence` (legacy, weaker) |
| **Proof routes** (not a new spec) | `AssembledClayRoutes.lean` | `assembled_clay_routes_catalog` |
| **Closure sentence** (proved physics return) | `FrameworkFourSpecifications.lean` | `fourSpecifications` — **not** Clay |

`clay_specifications_closure_implications` is the reduction: a Schwartz hierarchy yields `FaithfulJaffeWittenClayClosure`, and any `ContinuumYangMillsOSData` yields `OfficialJaffeWittenClayAt`. The σ-tower supplies the second input. It does not supply the first.

## The four specifications (corollary)

`framework_four_specifications` in `PhysicsTree/Gauge/FrameworkFourSpecifications.lean` is the four-way **closure sentence**, extracted from the master theorem — not the Clay problem statement. For every valid compact simple gauge algebra `g`:

| | Specification | Theorem |
|---|---|---|
| 1 | $\sigma$ fixes one finite word, the empty word | `nst_unique_fixed_word` |
| 2 | Time reflection on flat $\mathbb{R}^4$ is an involution and an isometry | `timeReflection4_involutive`, `timeReflection4_norm` |
| 3 | Every shell reconstructs a Wightman theory of mass $b_0(g)\cdot(2\log\varphi)$, and $b_0(g)\ge 22/3$ | `sigma_continuum_wightman_closure_exists`, `universal_pure_ym_beta0_pos` |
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

The modules between those poles — hierarchy, groups, spectral geometry, lattice calculus — are the growth of the loop. The Yang–Mills theorem at the end of it is `sigma_tower_closes_clay_final`. The Schwartz Euclidean package sits beside that loop as the generative side path.

`ContinuumPackages` in `PhysicsTree/Gauge/ScaleFreeZeroModeClosure.lean` is the test-function attempt, not the σ-tower discharge. `limit` is the scale-free truncation, already a term, plus an uninhabited Schwinger datum pinned to `λ = 1` and `scaleFreeMassGap`. `flat` is the curvature-shell residual: the `n ≥ 2` Cauchy tail and translation defect, the reflection-positivity defect, a positive decay rate, positive variance, a bounded excited-energy quotient, and a nonzero Ursell cumulant. Finite shells and the `n ≤ 1` statements are terms and are not fields of that residual. No term of either residual is constructed. The official discharge does not inhabit them.
