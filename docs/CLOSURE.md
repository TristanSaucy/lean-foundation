# Closure

**Authors:** Tristan Stevens *et al.* · **[Overview](../README.md)** · **[Natural-language proof](../NATURAL_LANGUAGE_PROOF.md)** · **[Session logs](../SESSION_LOGS.md)**

The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat \(\mathbb{R}^4\) continuum zero-mode — because that is what the minimal generator forces.

That is the sentence. It is the closing statement of `lean-foundation`.

---

## The four specifications

The sentence is `framework_four_specifications` in `PhysicsTree/Gauge/FrameworkFourSpecifications.lean`. For every valid compact simple gauge algebra `g`:

| | Specification | Theorem |
|---|---|---|
| 1 | \(\sigma\) fixes one finite word, the empty word | `nst_unique_fixed_word` |
| 2 | Time reflection on flat \(\mathbb{R}^4\) is an involution and an isometry | `timeReflection4_involutive`, `timeReflection4_norm` |
| 3 | Every shell reconstructs a Wightman theory of mass \(b_0(g)\cdot(2\log\varphi)\), and \(b_0(g)\ge 22/3\) | `sigma_continuum_wightman_closure_exists`, `universal_pure_ym_beta0_pos` |
| 4 | Reflection positivity at every real coupling; a spectral gap forces Euclidean decay; fiber modes \(n\ge 1\) vanish as \(R_5\to 0^+\), leaving the pure \(n=0\) sector on \(\mathbb{R}^4\) | `wilson_reflection_positivity_all_couplings`, `hamiltonian_gap_implies_euclidean_decay`, `fiber_r5_to_zero_isolates_4d_zero_mode` |

The core, `foundation_pulls_away_all_axioms`, depends on no axioms. The outer statement depends only on `propext`, `Classical.choice`, and `Quot.sound`. The six-kernel replay accepted the export: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and Lean's own kernel.

## The loop

| Pole | Where it sits |
|---|---|
| Origin | Empty word `[]`, the unique finite fixed point of \(\sigma\) (`meta_closure_ouroboros`, `nst_unique_fixed_word`) |
| Stripping | `fiber_r5_to_zero_isolates_4d_zero_mode` sends \(R_5\to 0^+\) and leaves the pure \(n=0\) sector on flat \(\mathbb{R}^4\) |
| End | `fourSpecifications`, proved by `framework_four_specifications` |

The modules between those poles — hierarchy, groups, spectral geometry, lattice calculus, the Schwartz Euclidean package — are the growth of the loop. The joint theorem is the place they are read together.

Open `sorry` tactics are in `held/ScaleFreeZeroModeClosure.lean`, outside the library. They are not part of this statement.
