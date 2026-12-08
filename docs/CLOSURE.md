# Closure

**Authors:** Tristan Stevens *et al.* · **[Overview](../README.md)** · **[What the Lean code claims](./index.html)** · **[Natural-language proof](../NATURAL_LANGUAGE_PROOF.md)** · **[Session logs](../SESSION_LOGS.md)**

The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat $\mathbb{R}^4$ continuum zero-mode — because that is what the minimal generator forces.

That is the sentence. It is the closing statement of `lean-foundation`.

---

## The four specifications

The sentence is `framework_four_specifications` in `PhysicsTree/Gauge/FrameworkFourSpecifications.lean`. For every valid compact simple gauge algebra `g`:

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
| End | `fourSpecifications`, proved by `framework_four_specifications` |

## The shell in that loop

The integers of the icosahedral shell are the labels along the loop. `A₄` gives `24·4 − 5 = 91` and a centralizer of dimension `12`, with a complement of the same dimension as the twelve vertices. Those `12` directions carry the gauge-mirror addresses `(2,4)`, `(7,0)`, `(-2,4)`, and the neutrino rows are offsets of `91`. Leading pairs are an ultrametric: distance `0` on one branch, distance `1` on a root split (`residual_algebra_address_anchor`). The same `7` is the closed-walk trace `Tr(H³) = 7 ∑ V_i` and the cubic slot of the product Dirac `D = H ⊗ 1 + 1 ⊗ D_adj`, whose square has heat kernel `K` and bosonic density `Λ⁴ f₄ a₀ + Λ² f₂ a₂ + f₀ a₄`. The stripping step of the loop is that heat trace with the fiber removed, leaving the pure `n = 0` mode.

The modules between those poles — hierarchy, groups, spectral geometry, lattice calculus, the Schwartz Euclidean package — are the growth of the loop. The joint theorem is the place they are read together.

`ContinuumPackages` in `PhysicsTree/Gauge/ScaleFreeZeroModeClosure.lean` gathers the continuum facts. `limit` is the scale-free truncation, already a term, plus the uninhabited Schwinger datum pinned to `λ = 1` and `scaleFreeMassGap`. `flat` is the curvature-shell residual: the `n ≥ 2` Cauchy tail and translation defect, the reflection-positivity defect, a positive decay rate, positive variance, a bounded excited-energy quotient, and a nonzero Ursell cumulant. Finite shells and the `n ≤ 1` statements are terms and are not fields of that residual. `ContinuumPackages.read` projects the pair onto the lattice-free spectral object, the pure `n = 0` inhabitation, and the `ℝ⁴` zero-mode record. No term of either residual is constructed.
