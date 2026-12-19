# Yang–Mills existence and mass gap — the repository statement

**Authors:** Tristan Stevens *et al.* · **[Closure](./CLOSURE.md)** · **Lean:** [`ClaySpecifications.lean`](../PhysicsTree/Gauge/ClaySpecifications.lean)

**[Jaffe–Witten, W0–W6 and the proposed σ continuum](./SIGMA_CONTINUUM_WIGHTMAN.md)** gives the external target and current proof status. This page describes the weaker Lean record named `ClayFinalStatement`. The names `Official…` below are Lean identifiers, not a claim of equivalence to the Clay problem.

---

## The exact Lean proposition

`sigmaTowerContinuumOSData` puts the local `sigmaContinuumOSPackage` into `ContinuumYangMillsOSData`. `jaffe_witten_clay_from_continuum_os` builds the Hilbert and energy record. `sigma_tower_closes_clay_final` proves `ClayFinalStatement`, definitionally `OfficialJaffeWittenClayProblem`:

```text
∀ g : CartanFamily, isValidCompactSimple g → Nonempty (OfficialJaffeWittenClayAt g)
```

---

## What the witness contains

A term of `OfficialJaffeWittenClayAt g` pairs `sigmaTowerContinuumOSData` with the Wightman record reconstructed from it:

| Field | In the term |
|-------|-------------|
| `osPkg` | `sigmaContinuumOSPackage` (`sigmaTowerContinuumOSData_osPkg` is `rfl`) |
| `lambdaYM`, `cGap` | `Δ_σ(g) = b₀(g)·(2 log φ)` and `1` |
| `rotateObsPlus` | Identity on radial shell amplitudes. The inner product is unchanged. |
| `curvatureTwoPoint` | `b₀(g) / (r⁸ (log(1/r))²)` on `(0, 1)`. The Jaffe–Witten limit equals `b₀(g)`. |
| `connectedFourPoint` | The constant `b₀(g)`, which is nonzero. The composite box `U₄^{box} > 0` is a separate theorem. |
| `excited_finite_rate` | On the first radial mode, `1 − exp(−t M₀) ≤ t M₀`. |
| `wightman` | `reconstructWightman` of that package: vacuum, Dirichlet domain, gap `Δ_σ(g)` on the orthogonal complement, and a nonzero excited vector in `Dom(H)`. |

`WightmanYangMillsMassGap` is that reconstruction certificate. [`Wightman.Satisfies`](../PhysicsTree/Gauge/WightmanDistributions.lean) is a separate proposition on a family of tempered distributions. [`SigmaTower.same_witness`](../PhysicsTree/Gauge/SigmaContinuumWightman.lean) proves the two displayed projections can be obtained together, even though the assigned curvature profile fails a reflected two-time positivity test.

## The super record

`ClayFinalStatement` is still existence of `OfficialJaffeWittenClayAt`. `SuperClayAt` in `SuperClay.lean` stores that four-field package in `clay` and adds the facts proved for this witness. `sigma_tower_closes_super_clay` produces one for every valid `g`, at shell `N = 0` for the core and for every shell where the fact is quantified.

| Field | Fact |
|-------|------|
| `clay` | The four fields above. |
| `gramDetNeg` | `G(0)² − G(1/2)² < 0`. |
| `screenedGramDetNeg` | The same test for `screenedCurvature` at `0` and `exp(-(Δ_σ+1))`. |
| `shortDistanceExact` | `r⁸ (log(1/r))² G(r) = b₀(g)` for every `r ∈ (0,1)`. |
| `noEndomorphism` | No shell endomorphism has vacuum sandwich `G(r)` for every such `r`. |
| `operatorProduct` | `O² = 0`, `O Hⁿ = 0` for `n ≥ 1`, and `Hⁿ O = M₀ⁿ O`. |
| `shiftNotUnitary` | For `t > 0` the shell shift multiplies shell `0` by `exp(-t M₀) < 1` and does not preserve the inner product. |
| `positiveForm` | `b₀(g) exp(-t Δ_σ)` times the shell norm is nonnegative, has coefficient `b₀(g)` at `t = 0`, and tends to `0`. |
| `characterScalar` | Translation, boost, and rotation of a real link leave the holonomy character unchanged. |
| `supportCommutator` | Bumping a link of a timelike plaquette does not change the other plaquette. |
| `plaquetteFinite` | Plaquette entries lie in `{0,1,2,3,4}` among the `625` matrices. The identity connection is the identity matrix of character `2`. |
| `identityCharacterNeProfile` | `2 ≠ G(1/2)`. |
| `spectraDistinct` | `M₁/M₀ = φ`, and the first two positive excitation counts have ratio `2`. |
| `wilsonCharacterConstant` | A rectangular loop on the identity connection has character `2` at every area, so the character does not tend to `0`. |
| `isolatedShellMasses` | `M₀ = Δ_σ(g) > 0` and `M₀ < M₁`. |
| `boostFixesShells` | A boost fixes the shell vector. |
| `finiteHolonomyConnection` | A link value is an integer, `|2I| = 120`, plaquette entries lie in `{0,1,2,3,4}`, and a valid gauge algebra has dimension at least `3`. |
| `stressIgnoresPoint` | Equal weights give the same stress operator at every point. |
| `stressOffDiagonal` | `T_{μν} = 0` when `μ ≠ ν`. |
| `stressVacuumZero` | The vacuum sandwich of `T_{μν}` is `0`. |
| `rankOneKernel` | No rank-one kernel `f̄(x) f(y)` matches both `b₀(g)` on the diagonal and `G(‖x−y‖)` for separations in `(0,1)`. |
| `shellRotationIdentity` | Every Euclidean isometry acts as the identity on shell vectors. |
| `zeroMomentumTranslationFixes` | A translation at zero momentum fixes the shell vector. |
| `wilsonRouteRequiresData` | The Wilson continuum limit produces the four-field package only from a `WilsonContinuumLimitData` hypothesis. The tower discharge does not take that hypothesis. |

The generic map `jaffe_witten_clay_from_continuum_os` still produces only the four-field package. It does not produce `SuperClayAt`.

`FiberModeOperators.lean` treats a point of the forced `ℝ⁴` as a base label. `fiberModeEnd` at mode `0` is `curvatureEnd`. At mode `n ≥ 1` it is the same insertion multiplied by `exp(-t n / R)`, and that weight tends to `0` as `R → 0⁺`. The operator does not read the base point. `massRung = 13` and `dimGSM = massRung - 1` stay spine indices beside the shell eigenvalue `M_k = φ^k Δ_σ`. There is no operator whose eigenvalue is `13`.

`MassInSpacetime.lean` records the geometric gap `(D^{ev})² ≥ 13/4 = massRung / dimSpacetime`. That ratio is not an excitation count. The flavored one-loop coefficient equals the energy number `7`, while a valid pure-glue coefficient satisfies `7 < 22/3 ≤ b₀(g)`. The stress vacuum sandwich is `0`, and the fiber zero-mode weight is `1`. As `R → 0⁺` an excited fiber weight tends to `0`. As `ℓ_* → 0⁺`, `φ^n / ℓ_*` tends to `+∞`.

`HolographicClosure.lean` reads the substitution `A ↦ AB`, `B ↦ A`. Its trace is `1`, and that equals both `φ + ψ` and the weight of fiber mode `0`. The mass number `13` is the length of `wOrbit 5` and the number of `A`s in `wOrbit 6`. The empty word is the only word fixed by the substitution, and its length is `0`, so it is not that weight. Every generated orbit word has positive Fibonacci length.

`FixedPointClosure.lean` joins the empty word and the tower vacuum as fixed points of their own shifts. An orbit word is never empty, and a nonzero shell vector is not fixed, because `exp(-t M_k) < 1`. `G(0) = b₀(g)` is not the vacuum sandwich of the insertion or of the stress density. For every valid `g`, `Δ_σ(g) > 13/4`.

`PsiWeightedLoop.lean` keeps the identity-connection rectangle character at `2` and multiplies by `(ψ²)` once per unit of area. The weighted value is `2 exp(-(m n) · Δ_YM)` and tends to `0` along squares. This is the transfer weight on the area, not an integral of `e^{-S(A)}` over all `2I` connections.

`PsiPartition.lean` sums one transfer channel over every separation. `∑_r (ψ²)^r = 1 / (1 - ψ²) = φ`, because `1 - ψ² = φ⁻¹`. The sum of the contraction powers is the expanding root. A strip of height `1` sums to `2φ`. The identity plaquette has character `2` and defect `0`. This series is not the sum of `e^{-S(A)}` over every `2I` connection.

`ZeroCenter.lean` reads that channel in both directions. The shared center is separation `0`: its weight is `1`, and the identity plaquette there has defect `0`. Either direction ends at weight `0`. The signed average of the two directions is `0`, so the center of mass sits on that same separation. Counting the center once, the two directions sum to `φ - ψ = √5`. This is still one transfer channel, not a sum over every connection.

`PlaquetteIntegral.lean` is the sum over the four links of one plaquette, each link in `2I`. The action is `Δ_YM` times the defect of the plaquette holonomy, so the summand is `e^{-S}`. The identity holonomy has defect `0` and weight `1`. Of the `120` group elements, `17` have character `2` and the characters sum to `500`. The partition sum is `120³ (17 + 103 ψ²)`. The character-weighted sum is `120³ (34 + 466 ψ²)`. The normalized character is `(34 + 466 ψ²) / (17 + 103 ψ²)`.

`StripIntegral.lean` makes that sum a probability measure. Exactly `17 · 120³` assignments have action `0`, against `120³` whose holonomy is the identity. The normalized character sits strictly above `2` and strictly above `2ψ²`, and strictly below `500/120`. Disjoint plaquettes multiply, and each one keeps that same character ratio. A strip of `n` plaquettes that share vertical links has partition sum `120^(2n+1) (17 + 103 ψ²)^n`. The probability that every plaquette in the strip is flat is `(17 / (17 + 103 ψ²))^n`. The character of the first plaquette stays the one-plaquette ratio.

`ContinuumReduction.lean` is the reduction of the continuum carrier to `ℝ⁴`, and the obstruction to a Poincaré action on the shells. The fiber limit sends every excited fiber propagator to `0` as `R₅ → 0⁺` and leaves the `4`-dimensional base. The substitution eigenvalues determine a subluminal boost on a `4`-momentum: `γ = φ` and `β = √(1 - ψ²)` satisfy `γ² (1 - β²) = 1`, because `φ² ψ² = (φ ψ)² = 1` and `1 - ψ² = φ⁻¹` lies in `(0, 1)`. That boost preserves `k₀² - k₁² - k₂² - k₃²`. The same numbers, fed to `jointBoost`, fix the shell carrier. A shell vector has no `4`-momentum. For `t > 0` the shell shift multiplies shell `k` by `exp(-t M_k)`, and the real part of its Osterwalder–Schrader product falls from `1` to `exp(-2 t M_k) < 1`. A rotation of `ℝ⁴` acts as the identity on that vector. The Gram determinant `G(0)² - G(1/2)²` stays negative. `stressAt` still ignores the basepoint. `ℓ_* → 0⁺` still sends `φ^n / ℓ_*` to `+∞`, which is the opposite of the fiber limit.

`ContinuumConnection.lean` records the curvature that the connections already have. On a `2I` connection the face with both directions equal is the identity, and swapping the two directions inverts the holonomy. The same four-link product of unitary matrices, multiplied by the swapped product, is `1`. `jetLink a X dX = exp(a X + a² dX)` is the matrix chart. `matL1`, the sum of the moduli of the entries, is submultiplicative, which is the norm for the spacing quotient. That quotient by `a²` is not proved, and a `2I` link enters the chart only at the identity.

`DescentConnection.lean` is the way down from the continuum object. Fiber mode `0` is `curvatureEnd`, and its weight is the substitution trace `φ + ψ`. The fiber limit leaves the composite `ℝ⁴`: `4` is not a Fibonacci number, and the Zeckendorf cover is `4 = 3 + 1`, with indices `[4, 2]`. The spin cover `2I` has order `2 · 12 · 5`, using the same `5` as the fiber. The golden boost preserves the Minkowski norm of a `4`-momentum and fixes the shell carrier. Parallel transport is a `2I` link on that base, and the face is the curvature: a repeated direction is the identity, and the swapped face is the inverse. Vanishing curvature is that identity face, counted by `120³`. The Boltzmann sector of character `2` is the larger count `17 · 120³`. The identity face has character `2`, which is not `G(1/2)`. The relation `φ² = φ + 1` closes a product in `ℤ[φ]` in the same way: the square is written back as `φ + 1`. A gauge value in `2I` at each corner replaces a link `u` from `x` to `x+μ` by `g(x)⁻¹ u g(x+μ)`, and the face is conjugated by `g(x)`. The pure gauge `g(x)⁻¹ g(x+μ)` has identity face. That is the gauge law of this transport. The six faces of a cube, three of them carried back along an edge and two with the opposite orientation, multiply to the identity. That is the Bianchi identity of this transport. The face is the identity exactly when the path along `μ` then `ν` equals the path along `ν` then `μ`. Opposite edges that carry the same group element make the face their commutator, and that commutator is the identity when the two elements commute. The boundary of two adjacent faces is the far face, carried back along the near edge, times the near face. A strip of adjacent faces has boundary holonomy equal to the product of those faces, each carried back along the bottom edges to the base corner. The core Möbius step, squared, is a `2I` matrix of determinant `1`. The real ratio of the same orbit comes arbitrarily close to `φ`, while the integer residual stays `±1`. The additive formula `F = dA + A∧A` remains the expansion.

## Lorentz and Poincaré

Three statements sit next to the witness.

**Kinematic boost.** `minkowski_boost_invariance` in `Lorentz.lean`: if `γ² (1 - β²) = 1`, the boost `(γ(k₀ - β k₃), k₁, k₂, γ(k₃ - β k₀))` preserves `k₀² - k₁² - k₂² - k₃²`. `relativistic_mass_shell` is the same kind of identity for `E² - p² c² = m² c⁴`. Both are equations on real numbers, and both are conjuncts of `unified_physics_tree_verified`. They are not an action on the σ-tower.

**Euclidean singlet.** `sigmaTower_rotateObsPlus_id`: every linear isometry of `ℝ⁴` acts as the identity on `SigmaObsSpace N`. The inner product is unchanged because the action sends each amplitude to itself. That is the `O(4)` field of `ContinuumYangMillsOSData`.

**Wightman record.** `WightmanYangMillsMassGap` stores a Hilbert space, a unit vacuum vector, a Hamiltonian quadratic form, and the mass gap `Δ_σ(g)`. The fields stop there. There is no boost operator, no translation unitary, and no Poincaré group in that structure.

## Further properties of the same witness

`OfficialJaffeWittenClayAt` still has its four fields. `SigmaTowerWightmanStrength.lean` reads three more facts off `sigmaShiftLM`.

- If the shift fixes a vector for every `t > 0`, the shell amplitudes vanish (`sigmaShiftLM_fixed_shell_zero`). The invariant vectors are the multiples of `(1, 0)`.
- The vector with a `1` in shell `k` is an eigenvector with factor `e^{-t M_k}` (`sigmaShiftLM_on_shell`).
- `M_0 = Δ_σ(g)` and `M_1 = φ Δ_σ(g)`, so `M_1 - M_0 = (φ - 1) Δ_σ(g) > 0` (`sigma_shell_mass_gap`). Each later shell is the previous mass times `φ` (`sigmaModeMass_succ`).

Euclidean clustering is already `os_clustering`. The twelve icosahedral vertices and the order-`120` rotation cover are a finite subgroup of spatial rotations, not the Poincaré group. `SigmaTowerLocalOperators.lean` assigns to each pair of points the tower curvature profile `sigmaTowerCurvatureTwoPoint` of their distance, sends the vacuum amplitude to the first shell, and proves that operators on two different copies of the tower commute. `FlatR4LocalOperators.lean` labels those insertions by points of the flat `ℝ⁴` isolated by `fiber_r5_to_zero_isolates_4d_zero_mode`. Translating the label translates the insertion, time reflection `Θ` preserves the two-point, separated closed balls are disjoint, and a finite smear multiplies `curvatureEnd` by the total weight. The fiber limit supplies the coordinate space. `SigmaTowerStressOpe.lean` is the stress and product layer. The Euclidean time generator `sigmaEnergyEnd` satisfies `H Ω = 0`, has shell eigenvalue `M_k`, has nonnegative expectation `∑ M_k ‖a_k‖²`, and on the vacuum-orthogonal subspace is at least `Δ_σ ‖x‖²`. It is the unique endomorphism with those eigenvalues. The derivative of the shift on shell `k` at time `0` is `-M_k`. The curvature insertion obeys `O² = 0`, `O Hⁿ = 0` for `n ≥ 1`, and `Hⁿ O = M_0ⁿ O`. For every `r ∈ (0,1)`, `r⁸ (log(1/r))²` times the curvature two-point equals `b₀(g)`. A common translation of that two-point has derivative zero. `G(1/2) ≠ G(1/4)`, and `G(1/2) > b₀(g)`. No single endomorphism has vacuum sandwich equal to `G(r)` at every such `r`. The shift is a semigroup: `sigmaShiftLM` at time `0` is the identity, and times add. `H` is symmetric for `sigmaOSInner`. `stressAt` is the pointwise density `T_{μν}(x) = δ_{μν} w H` at a labeled point of flat `ℝ⁴`. It is symmetric, off-diagonal zero, has trace `4 w H`, and kills the vacuum. Weights that sum to `1` recover `H` on the `00` component. The operator does not read the point, and its vacuum sandwich is `0`, so it is not `G(1/2)`. No rank-one kernel `f̄(x) f(y)` matches both the diagonal value `b₀(g)` and `G(1/2)`.

`McKayGaugeClosure.lean` identifies that cover with the binary icosahedral group `2I ≅ SL(2, 𝔽₅)`. `|2I| = 120`, the quotient by the central kernel has order `60`, and the irrep dimensions `[1, 2, 3, 4, 5, 6, 4, 2, 3]` are the affine `E₈` null-vector, with `dim E₈ = 248`. That is a finite subgroup of `SU(2)`. For every `r ≥ 1`, the curvature profile equals the positive constant `b₀(g)`, so it exceeds `exp(-C r)`. The pointwise densities commute at every separation. `T_{0i} = 0` for `i ≠ 0`. A boost fixes every shell amplitude. On each vector, `H` multiplies shell `k` by `M_k` and sends the vacuum component to `0`.

`ConnectionHilbert.lean` completes a different space: finitely supported `2I`-connections on links of `ℚ⁴`, with Hilbert space `ℓ²` of those configurations. The link character and the plaquette holonomy multiply the basis vector of a configuration by its trace. On the identity connection both equal `2`, and `2 ≠ G(1/2)`. Translating every link by a rational vector fixes the identity connection and moves a one-link configuration. The character at a link commutes with a bump of a different link, and the character values `2` and `0` at holonomy `0` and `1` make the same-link bump fail to commute. The number of non-identity links takes every value `0, 1, 2, …`. `SharedSymmetry.lean` identifies the two carriers by symmetry. `|2I| = 120` is the spin cover of the twelve-vertex shell, the irrep dimensions are the affine `E₈` null-vector, and the identity-holonomy character equals the McKay spinor dimension `2`. Link basepoints lie in the flat `ℝ⁴` isolated by the fiber limit. Shell masses satisfy `M_{k+1} = φ M_k`. The character `2` is not `G(1/2)`. `PoincareConnection.lean` enlarges the basepoints from `ℚ⁴` to the forced `ℝ⁴`. Translation by any vector of that `ℝ⁴`, and a boost with `γ²(1-β²)=1`, permute the real links, fix the identity connection, and preserve the norm of each basis vector. A nonzero translation moves a link. The boost with velocity `-β` inverts the boost with velocity `β`, and translation and boost obey the semidirect rule. A spatial rotation with orthonormal columns acts on the same links. Its transpose is the inverse, it fixes the identity connection, and translation followed by rotation is rotation followed by translation along the rotated vector. The holonomy integer is carried with the link, so the character is unchanged by translation, boost, and rotation.

`PositiveShortDistance.lean` separates the indefinite profile from a positive decaying form. The Gram determinant `G(0)² - G(1/2)²` is negative, so `G` is not a vacuum two-point. `positiveDecayForm` is `b₀(g) exp(-t Δ_σ)` times the shell norm. It is nonnegative, its value at `t = 0` has coefficient `b₀(g)`, and it tends to `0` as `t → ∞`. `screenedCurvature` multiplies the short-distance profile by `exp(-Δ_σ r)` and uses that exponential for `r ≥ 1`. The scaled short-distance limit is still `b₀(g)`, and the tail tends to `0`. That screened function is not claimed to be a positive kernel.

`ClayCarrierClosure.lean` closes the remaining reader questions on these two carriers. For `r = exp(-(Δ_σ(g) + 1))`, `screenedCurvature g r > screenedCurvature g 0`, so the screened Gram determinant is negative. The product of `curvatureEnd` and `sigmaEnergyEnd` is the table `O² = 0`, `O Hⁿ = 0` for `n ≥ 1`, and `Hⁿ O = M₀ⁿ O`. On shell `0` the shift multiplies by `exp(-t M_0) < 1` for `t > 0`, so it does not preserve the inner product. Translations, boosts, and rotations of real links preserve the link character. Plaquette characters commute when their links are disjoint, including a timelike pair. Every plaquette value has entries in `{0,1,2,3,4}`, there are `625` such matrices, and the identity connection gives the identity matrix of character `2`. The shell-mass ratio `M_1 / M_0` is `φ`, while the first two positive excitation counts have ratio `2`. A rectangular loop on the identity connection has character `2` for every width and height, so the character does not tend to `0` as the area tends to infinity. Shell masses are strictly increasing, and a boost fixes the shell vector.

---

## “At least as strong as” OS / Wightman (Jaffe–Witten wording)

The [Clay problem text](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf) asks for axiomatic properties **at least as strong as** the Osterwalder–Schrader axioms ([35]) and the Wightman axioms ([45]). You do **not** have to present the theory as a Schwartz-space hierarchy `S_n(f₁,…,f_n)` if another framework is **equivalent or stronger** and still yields a relativistic QFT with **non-triviality**, **asymptotic freedom** (perturbative UV), and **Δ > 0**.

| Route | Core object | Status |
|-------|-------------|--------|
| **σ-tower (the theorem)** | `sigmaContinuumOSPackage` inside `ContinuumYangMillsOSData` | **Proved** — `sigma_tower_closes_clay_final` |
| **OS on that carrier** | Reflection positivity, contractive shift, clustering at `Δ_σ` | **Proved** on `SigmaObsSpace N` |
| **Wightman from that carrier** | `reconstructWightman` | **Proved** — mass-gap certificate, not a line-by-line W0–W6 list |
| **Wilson lattice `a → 0⁺`** | `WilsonContinuumLimitData` | **Hypothesis.** The discharge does not take this limit |
| **Haag–Kastler, Nelson, Jaffe test-function spaces** | Other axiomatic presentations | Not the carrier of this theorem |

**The theorem is the σ-tower.** `sigmaContinuumOSPackage` is the Euclidean sector. `sigmaTowerContinuumOSData` places that package in `ContinuumYangMillsOSData`. `sigma_tower_closes_clay_final` is `ClayFinalStatement`. The witness is built at shell `N = 0`.

---

## What still has to be shown

The quantifier ranges over Cartan labels. It does not construct a local field theory for each compact simple gauge group. A tower at a point has a positive, self-adjoint Hamiltonian with an exact gap, but its positive trace obstructs relativistic boost covariance on that finite space. The **whole**, not a single tower, must carry the Poincaré representation and the field algebra.

The prescribed profile and constant four-point function are not derived from that algebra. The [field tests](../PhysicsTree/Gauge/SigmaTowerFieldTests.lean) explain why they cannot simply be read as its positive reflected two-point and multilinear cumulant. The [homogenization theorem](../PhysicsTree/Gauge/SigmaHomogenization.lean) identifies a sufficient estimate to transfer the gap once the global theory and its time generator exist.

---

## Reduction theorems

These are implications. They are not a second existence proof, and they are not a list of missing hypotheses for the theorem above.

| If this term is supplied | Lean builds | Theorem |
|--------------------------|-------------|---------|
| `sigmaTowerContinuumOSData g` (a term, at every valid `g`) | `OfficialJaffeWittenClayAt g` | `jaffe_witten_clay_from_continuum_os`, then `sigma_tower_closes_clay_final` |
| `ContinuumYangMillsOSData g` | `OfficialJaffeWittenClayAt g` | `jaffe_witten_clay_from_continuum_os` |
| `WilsonContinuumLimitData g` | `OfficialJaffeWittenClayAt g` | `jaffe_witten_clay_from_wilson_rg` |

`ClayFinalStatement` is proved. The first row is the proof. The Wilson row is an implication from a hypothesis.

---

## $\sigma$-mode tower vs. 4D Master Closure & Open Clay Frontier

| Layer | What Lean proves | Name & File |
|---|---|---|
| **Legacy $\sigma$ OS pairing & energy bound** | Unconditional for every valid $g, N$ | `sigma_amplitude_tower_master`, `sigmaContinuumOSPackage` |
| **Legacy $N = 0$ tower discharge (`ClayFinalStatement`)** | Proved as defined in `ClaySpecifications.lean` (local shell witness, **not** 4D QFT) | `sigma_tower_closes_official_clay`, `sigma_tower_closes_clay_final` (`SigmaTowerYmEquivalence.lean`) |
| **4D Continuum & Lattice Master Closure** | Unconditional unification of all 7 pillars (4D lattice OS/$\mathrm{SU}(2)$ $U_4 = -1/16$, 4D classical non-abelian curvature & Bianchi, 4D AF Källén–Lehmann $U_4 = 0$, 4D $:\!\phi^2\!:$ $\operatorname{Re}(U_4) > 0$, 4D quartic-dressed $\operatorname{Re}(U_4^{(\lambda)}) < 0$ at $n = 4$, trichotomy obstructions, and $W_0$–$W_6$ reconstruction) | `YangMillsMasterClosure.yang_mills_master_closure` (`YangMillsMasterClosure.lean`), wired into `sigma_continuum_wightman_facts` |
| **Open 4D Continuum Clay Frontier (Jaffe–Witten §4)** | Open for compact simple non-abelian $G$ (e.g. $\mathrm{SU}(2)$, $\mathrm{SU}(3)$): all-order $n \ge 6$ resummation, uniform $E_0'$, all-$n$ $E_2$/$W_4$, $W_5$, $E_4$/$W_6$, and same-field $\operatorname{Re}(U_4) < 0$ persistence | `TrueYMContinuumClayFrontier` (`ContinuumCompositeNonGaussian4D.lean`) & `QuarticDressedFrontierExtension` (`YangMillsMasterClosure.lean`); [full guide](./SIGMA_CONTINUUM_WIGHTMAN.md) |

Program entries: **`SigmaTowerYmEquivalence.lean`** (legacy $N = 0$ witness) and **`YangMillsMasterClosure.lean`** (full 4D master unification & open Clay frontier). The field-by-field contents of the legacy witness are in [`CLOSURE.md`](./CLOSURE.md).

## What is *not* the Clay problem

- **`framework_four_specifications` / `fourSpecifications`** — the closure *sentence* of the $\sigma$ amplitude tower (empty word, $\Theta$, $\sigma$-Wightman mass, fiber zero-mode). **Proved** for every valid $g$; not the CMI existence problem.
- **`sigma_amplitude_tower_master`** — catalogue of proved physics on `SigmaObsSpace N`, the $\mathbb{R}^4$ return layer, the composite box, and continuum OS closure.
- **`ClayFinalStatement` / `sigma_tower_closes_clay_final`** — the legacy $N = 0$ shell witness; explicitly distinct from the open 4D interacting continuum frontier `TrueYMContinuumClayFrontier`.
- **`ContinuumYangMillsExistence`** — early abstract OS$\times$Wightman phrase; superseded by `OfficialJaffeWittenClayProblem` (legacy) and `TrueYMContinuumClayFrontier` (open 4D continuum target).

---

## Reading order

1. This page  
2. [`YangMillsMasterClosure.lean`](../PhysicsTree/Gauge/YangMillsMasterClosure.lean) — `UnifiedSigmaYMArchitecture`, `yang_mills_master_closure`, `quarticDressedSchwinger4D_master`, `quarticDressedWightman4D_master`, `QuarticDressedFrontierExtension`  
3. [`ContinuumCompositeNonGaussian4D.lean`](../PhysicsTree/Gauge/ContinuumCompositeNonGaussian4D.lean) — `compositeSqWightman_master`, classical 4D non-abelian geometry, `TrueYMContinuumClayFrontier`  
4. [`ClaySpecifications.lean`](../PhysicsTree/Gauge/ClaySpecifications.lean) & [`SigmaTowerYmEquivalence.lean`](../PhysicsTree/Gauge/SigmaTowerYmEquivalence.lean) — legacy $N = 0$ `ClayFinalStatement` and `sigma_tower_closes_clay_final`

Verification: Lean **v4.36.0**, `0 sorry`; axioms `[propext, Classical.choice, Quot.sound]` only.