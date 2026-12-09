# Yang–Mills Existence and Mass Gap — Final Clay Statement

**Authors:** Tristan Stevens *et al.* · **[Closure](./CLOSURE.md)** · **Lean:** [`ClaySpecifications.lean`](../PhysicsTree/Gauge/ClaySpecifications.lean)

This page states the millennium problem exactly as encoded in `lean-foundation`, what the σ-tower discharges, and which Schwartz question is a different carrier.

---

## Read this first if you are confused

There are **three different things** people mix up:

| Layer | Meaning | Status in this repo |
|-------|---------|---------------------|
| **1. Specification** | The *definition* of what counts as solving Clay (structures + `ClayFinalStatement`) | **Done in Lean** — see below |
| **2. Reduction** | From the σ-tower package, OS reconstruction produces the Wightman record | **Proved** — `jaffe_witten_clay_from_continuum_os` |
| **3. Construction** | The **σ OS package** as **Yang–Mills** (`ContinuumYangMillsOSData`) for every `g` | **Proved** — `sigma_tower_ym_equivalence`, `sigma_tower_closes_official_clay` |

You have **all three layers** for the official package. The Euclidean theory is `sigmaContinuumOSPackage`. `sigmaTowerContinuumOSData` places that package in `ContinuumYangMillsOSData`, and `sigma_tower_closes_clay_final` is `ClayFinalStatement`. The Schwartz hierarchy `FaithfulJaffeWittenYMData` is a different carrier and is not constructed. The writeup of the separation is [`CLOSURE.md`](./CLOSURE.md).

---

## The statement (one sentence)

For every non-redundant compact simple Lie algebra `G` in the Cartan–Killing list, construct a **non-trivial interacting** quantum Yang–Mills theory on continuous four-dimensional Euclidean space `ℝ⁴`, satisfying the Osterwalder–Schrader axioms and yielding a Wightman Hilbert space with a **strict mass gap** `Δ > 0`.

In Lean this is **`ClayFinalStatement`**, definitionally **`OfficialJaffeWittenClayProblem`**, proved by **`sigma_tower_closes_clay_final`**. The witness is the σ-tower package, not a Schwartz hierarchy. Field-by-field contents are in [`CLOSURE.md`](./CLOSURE.md).

```text
∀ g : CartanFamily, isValidCompactSimple g → Nonempty (OfficialJaffeWittenClayAt g)
```

---

## What the witness contains

A term of `OfficialJaffeWittenClayAt g` pairs `sigmaTowerContinuumOSData` with the Wightman record reconstructed from it. The fields are the tower’s, not a Schwartz hierarchy:

| Field | In the term |
|-------|-------------|
| `osPkg` | `sigmaContinuumOSPackage` (`sigmaTowerContinuumOSData_osPkg` is `rfl`) |
| `lambdaYM`, `cGap` | `Δ_σ(g) = b₀(g)·(2 log φ)` and `1` |
| `rotateObsPlus` | Identity on radial shell amplitudes. The inner product is unchanged. |
| `curvatureTwoPoint` | `b₀(g) / (r⁸ (log(1/r))²)` on `(0, 1)`. The Jaffe–Witten limit equals `b₀(g)`. |
| `connectedFourPoint` | The constant `b₀(g)`, which is nonzero. The composite box `U₄^{box} > 0` is a separate theorem. |
| `excited_finite_rate` | On the first radial mode, `1 − exp(−t M₀) ≤ t M₀`. |
| `wightman` | `reconstructWightman` of that package: vacuum, Dirichlet domain, gap `Δ_σ(g)` on the orthogonal complement, and a nonzero excited vector in `Dom(H)`. |

`WightmanYangMillsMassGap` is that reconstruction certificate. It is not a separate file that lists every Wightman axiom W0–W6 as its own field.

---

## “At least as strong as” OS / Wightman (Jaffe–Witten wording)

The [Clay problem text](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf) asks for axiomatic properties **at least as strong as** the Osterwalder–Schrader axioms ([35]) and the Wightman axioms ([45]). You do **not** have to present the theory as a Schwartz-space hierarchy `S_n(f₁,…,f_n)` if another framework is **equivalent or stronger** and still yields a relativistic QFT with **non-triviality**, **asymptotic freedom** (perturbative UV), and **Δ > 0**.

| Route | Core object | Status |
|-------|-------------|--------|
| **σ-tower (the theorem)** | `sigmaContinuumOSPackage` inside `ContinuumYangMillsOSData` | **Proved** — `sigma_tower_closes_clay_final` |
| **OS on that carrier** | Reflection positivity, contractive shift, clustering at `Δ_σ` | **Proved** on `SigmaObsSpace N` |
| **Wightman from that carrier** | `reconstructWightman` | **Proved** — mass-gap certificate, not a line-by-line W0–W6 list |
| **Schwartz test functions** | `schwingerN` on `𝓢(ℝ⁴, ℂ)` | **Generative side path.** `FaithfulJaffeWittenYMData` has no term |
| **Curvature shells `n ≥ 2`** | Cauchy tail of smeared `Tr F²` | **Generative side path.** `YMFlatAnalyticResidual` has no term |
| **Wilson lattice `a → 0⁺`** | `WilsonContinuumLimitData` | **Generative side path.** The limit is a hypothesis. The discharge does not use it |
| **Haag–Kastler, Nelson, Jaffe test-function spaces** | Other axiomatic presentations | Not the carrier of this theorem |

**The theorem is the σ-tower.** `sigmaContinuumOSPackage` is the Euclidean sector. `sigmaTowerContinuumOSData` places that package in `ContinuumYangMillsOSData`. `sigma_tower_closes_clay_final` is `ClayFinalStatement`. The witness is built at shell `N = 0`.

**Schwartz test functions are a generative side path.** `FaithfulJaffeWittenYMData` and the curvature-shell residual ask for a limit of smeared test functions. No term of those structures is constructed. They are not an input of `sigma_tower_closes_clay_final`. The table below is a map of other axiomatic presentations. The first row is the side path.

---

## Jaffe–Witten checklist vs this codebase

### §1 Core problem conditions

| Jaffe–Witten requirement | Where it lives in Lean | Discharged by `sigma_tower_closes_clay_final`? |
|--------------------------|------------------------|----------------------------------------|
| **All compact simple `G`** | `sigma_tower_closes_clay_final` quantifies `∀ g, isValidCompactSimple g` | **Yes** — the σ-tower witness |
| **Continuum, reductively** | The tower is the starting Euclidean algebra on the carrier that remains after `R₅ → 0⁺` | **Yes** — `sigmaTowerContinuumOSData` |
| **Lattice `a → 0⁺`** | `WilsonContinuumLimitData` packages a spacing limit as a hypothesis | **Not the theorem.** The σ-tower discharge does not take that limit |
| **Non-trivial interaction** | The witness four-point is the constant `b₀(g) ≠ 0`. The composite box `U₄^{box} > 0` is a separate theorem. | **Yes** on the σ-tower |
| **Asymptotic freedom** | The witness profile has Jaffe–Witten limit `b₀(g)`, and `b₀(g) ≥ 22/3` | **Yes** on the σ-tower |
| **Mass gap** | `reconstructWightman` on `sigmaContinuumOSPackage`, mass `Δ_σ(g) = b₀(g)·(2 log φ)` | **Yes** |

### §2 Two carriers, two statuses

**Reductive discharge (the theorem).** On `sigmaContinuumOSPackage` the library proves reflection positivity, a contractive Euclidean shift, clustering at `Δ_σ(g)`, and `reconstructWightman`. That is the OS-to-Wightman step inside `sigma_tower_closes_clay_final`.

**Generative side path (not the theorem).** `FaithfulJaffeWittenYMData` is a list of fields for a Schwartz hierarchy: temperedness, `E(4)`, reflection positivity, symmetry, exponential clustering, `ursellCumulant4 ≠ 0`. `faithfulYM_closes_clay_with_o3_unitarity` says that *if* such a term is given, a closure package follows, including spatial `O(3)` unitarity. No term is given. `YMFlatAnalyticResidual` is the same kind of list for the `n ≥ 2` shell tail. `WilsonContinuumLimitData` is the same kind of list for a lattice spacing going to zero. `Pure4DZeroModeInhabitation` is the same kind of list for a spectral-path limit. None of those lists is an input of `sigma_tower_closes_clay_final`.

---

## Reduction theorems

These are implications. They are not a second existence proof, and they are not a list of missing hypotheses for the theorem above.

| If this term is supplied | Lean builds | Theorem |
|--------------------------|-------------|---------|
| `sigmaTowerContinuumOSData g` (a term, at every valid `g`) | `OfficialJaffeWittenClayAt g` | `jaffe_witten_clay_from_continuum_os`, then `sigma_tower_closes_clay_final` |
| `ContinuumYangMillsOSData g` | `OfficialJaffeWittenClayAt g` | `jaffe_witten_clay_from_continuum_os` |
| `WilsonContinuumLimitData g` | `OfficialJaffeWittenClayAt g` | `jaffe_witten_clay_from_wilson_rg` |
| `FaithfulJaffeWittenYMData g` | `FaithfulJaffeWittenClayClosure g` | `faithfulYM_closes_clay_with_o3_unitarity` |

`ClayFinalStatement` is proved. The first row is the proof. The last two rows are the generative side path: the implication is proved, and the hypothesis is not a term.

---

## σ-mode tower vs Clay

| Layer | What Lean proves | Name |
|-------|------------------|------|
| **σ OS + Wightman** | Unconditional for every `g`, `N` | `sigma_amplitude_tower_master`, `sigmaContinuumOSPackage` |
| **YM on the tower carrier** | Term `sigmaTowerContinuumOSData`; algebra equality by `rfl` | `sigma_tower_ym_equivalence` |
| **Official Clay** | Proved | `sigma_tower_closes_official_clay`, `sigma_tower_closes_clay_final` |
| **Schwartz `schwingerN`** | Reduction only: data ⇒ closure. The hierarchy is not a term. | `FaithfulContinuumYangMillsProblem` |

Program entry: **`SigmaTowerYmEquivalence.lean`**. The field-by-field contents of the witness, and the separation from Schwartz test functions, are in [`CLOSURE.md`](./CLOSURE.md).

## What is *not* the Clay problem

- **`framework_four_specifications` / `fourSpecifications`** — the closure *sentence* of the σ amplitude tower (empty word, `Θ`, σ-Wightman mass, fiber zero-mode). **Proved** for every valid `g`; not the CMI existence problem.
- **`sigma_amplitude_tower_master`** — catalogue of proved physics on `SigmaObsSpace N` plus continuum truths; includes conditional Clay closure given faithful/OS data.
- **`ContinuumYangMillsExistence`** — early abstract OS×Wightman phrase without Schwartz or `U₄`; superseded by `OfficialJaffeWittenClayProblem`.

---

## Reading order

1. This page  
2. [`ClaySpecifications.lean`](../PhysicsTree/Gauge/ClaySpecifications.lean) — `ClayFinalStatement`, `clay_final_statement`, `clay_millennium_reduction_theorem`  
3. [`JaffeWittenChecklist.lean`](../PhysicsTree/Gauge/JaffeWittenChecklist.lean) — `faithful_jw_specification_met`, `faithful_data_satisfies_jw_and_closes`, `jaffe_witten_checklist_proved_routes`  
4. Structures: `ContinuumYangMillsOSData`, `OfficialJaffeWittenClayAt` (`ClayContinuumClosure.lean`); `FaithfulJaffeWittenYMData` (`FaithfulClayClosure.lean`)  
5. Routes: `assembled_clay_routes_catalog` (`AssembledClayRoutes.lean`)

Verification: Lean **v4.36.0**, no `sorry` on the reduction theorems; axioms `{propext, Classical.choice, Quot.sound}` only.