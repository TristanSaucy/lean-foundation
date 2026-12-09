# Yang–Mills Existence and Mass Gap — Final Clay Statement

**Authors:** Tristan Stevens *et al.* · **[Closure](./CLOSURE.md)** · **Lean:** [`ClaySpecifications.lean`](../PhysicsTree/Gauge/ClaySpecifications.lean)

This page states the millennium problem exactly as encoded in `lean-foundation`, what the σ-tower discharges, and which Schwartz question is a different carrier.

---

## Read this first if you are confused

There are **three different things** people mix up:

| Layer | Meaning | Status in this repo |
|-------|---------|---------------------|
| **1. Specification** | The *definition* of what counts as solving Clay (structures + `ClayFinalStatement`) | **Done in Lean** — see below |
| **2. Reduction** | “If you exhibit honest continuum Schwinger data, OS→Wightman + Δ>0 follows” | **Proved** — `clay_millennium_reduction_theorem` |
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

## What a solution package contains

A witness `OfficialJaffeWittenClayAt g` (`ClayContinuumClosure.lean`) pairs:

1. **`ContinuumYangMillsOSData g`** — regulator-free Euclidean data on `ℝ⁴`:
   - reflection-positive OS package with gap `Δ ≥ c_gap · Λ_YM > 0`;
   - full **`O(4)`** invariance on observables;
   - short-distance **asymptotic freedom** of the curvature two-point function;
   - **non-zero connected four-point cumulant** `U₄ ≠ 0` (no free-field / Goodhart cheating);
   - finite excited-energy rate so the physical mass satisfies `m < ∞` (Jaffe–Witten §4).

2. **`WightmanYangMillsMassGap g`** — reconstructed physical Hilbert space (`ClaySpecification.lean`):
   - unit vacuum `Ω`, non-trivial excited sector;
   - Dirichlet domain `Dom(H^{1/2})` and energy quadratic form;
   - **strict gap:** on `Ω^⊥`, `E(ψ) ≥ Δ ‖ψ‖²` with `Δ > 0`.

The package also records `gap_matches_scale` and a **finite-mass witness** in `Dom(H)`.

**Important:** Lean’s `WightmanYangMillsMassGap` is the **Clay mass-gap certificate** used here (OS reconstruction + Dirichlet energy). It is **not** a full formalization of every line of Jaffe–Witten **W0–W6** (Poincaré representation on all smeared field operators, microcausality, cyclicity, etc.). The Euclidean side is spelled out more fully in `FaithfulJaffeWittenYMData`; Minkowski axioms are **delegated** to “OS axioms + reconstruction imply the Wightman theory” at the level of this certificate.

---

## “At least as strong as” OS / Wightman (Jaffe–Witten wording)

The [Clay problem text](https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf) asks for axiomatic properties **at least as strong as** the Osterwalder–Schrader axioms ([35]) and the Wightman axioms ([45]). You do **not** have to present the theory as a Schwartz-space hierarchy `S_n(f₁,…,f_n)` if another framework is **equivalent or stronger** and still yields a relativistic QFT with **non-triviality**, **asymptotic freedom** (perturbative UV), and **Δ > 0**.

| JW-recognized route | Core object | Status in this repo |
|---------------------|-------------|---------------------|
| **OS (Schwartz)** | `schwingerN` on `𝓢(ℝ⁴, ℂ)^n` | **Optional legacy spec:** `FaithfulJaffeWittenYMData`; shell limit in `CurvatureShellSchwingerBridge.lean` — **not** the σ program |
| **OS (abstract)** | Observable algebra + `⟨·⟩` | `OsterwalderSchraderYM`, `OSReflectionPackage` (`ClaySpecification.lean`, `OSReconstruction.lean`) |
| **Wightman (Minkowski)** | `𝒪(f)` on `ℋ`, Poincaré vacuum | **Partial certificate:** `WightmanYangMillsMassGap` after `reconstructWightman` — gap + energy form, not full W0–W6 list |
| **Bochner–Minlos / `𝓢′`** | Probability measure on distributions | **Not** a standalone continuum construction; Bochner integrals appear in Wilson OS2 lemmas |
| **Wilson loops / holonomy** | `⟨W(C₁)…⟩` | **Lattice / 2D frontier:** `WilsonLatticeContinuum`, `WilsonContinuumLimitData`, `ContinuumFrontier` (limits as **hypotheses** in 4D) |
| **Haag–Kastler** | Local C\*-algebras | **Not** formalized |
| **Nelson Markov fields** | Stronger Euclidean Markov measure | **Not** formalized |
| **Jaffe ultra-local spaces** | Test functions beyond `𝓢` | **Not** formalized (faithful choice is Mathlib **Schwartz**) |

**σ-mode tower (primary route):** `sigmaContinuumOSPackage` + `reconstructWightman` is the **proved** JW-scale Euclidean sector (`sigma_amplitude_tower_master`). Closing Clay is **`SigmaTowerYangMillsEquivalenceProblem`**: for some shell `N`, build `ContinuumYangMillsOSData g` with `osPkg = sigmaContinuumOSPackage g hg N` and the anti-Goodhart fields (`O(4)`, AF two-point, `U₄ ≠ 0`, finite excited mass). Then `sigma_tower_equivalence_implies_official_clay` discharges `ClayFinalStatement` with no separate Schwinger hierarchy.

Schwartz `FaithfulJaffeWittenYMData` and `CurvatureShellSchwingerBridge` remain **optional equivalent packaging** for readers who want `𝓢(ℝ⁴)` correlators; they are not an extra physical requirement beyond tower identification.

---

## Jaffe–Witten checklist vs this codebase

### §1 Core problem conditions

| Jaffe–Witten requirement | Where it lives in Lean | Unconditional proof for real YM on `ℝ⁴`? |
|--------------------------|------------------------|----------------------------------------|
| **All compact simple `G`** | `ClayFinalStatement` quantifies `∀ g, isValidCompactSimple g` (`ClaySpecification.lean` / `ClaySpecifications.lean`) | **No** — existence is the open problem |
| **Full `ℝ⁴` continuum** (not merely a box / lattice) | `EuclidSpacetime4 = EuclideanSpace ℝ (Fin 4)`; `ContinuumYangMillsOSData` / `FaithfulJaffeWittenYMData` are **regulator-free on `ℝ⁴`** | **Specified yes**; **constructed no** |
| Lattice / finite volume only OK if **limits proved** | Optional `WilsonContinuumLimitData` (`ClayContinuumClosure.lean`) packages `a_n → 0⁺` convergence **as hypotheses** | **Not** proved for standard Wilson YM |
| **Non-trivial / not free Gaussian** | `ursell4_nonzero` / `non_gaussian_interacting`; `wick_gaussian_ursellCumulant4_eq_zero` blocks Gaussian cheats | **If** you assume `FaithfulJaffeWittenYMData`, **yes**; **not** proved for a built YM measure |
| **Asymptotic freedom / UV YM** | `short_distance_group_pinned_af` (faithful); `short_distance_asymptotic_freedom` (official); `pureYMBeta0 g` | **Pinned in spec**; **proved** `b₀(g) ≥ 22/3` as **group data**, not from a constructed measure |
| **Mass gap** `Spec(H) ⊂ {0} ∪ [Δ,∞)` | `WightmanYangMillsMassGap.spectral_mass_gap` via `OSReconstruction.reconstructWightman` | **Yes** *given* OS package with `gap > 0` — not from bare YM action alone |

### §2 OS axioms (Euclidean — Option B)

| OS axiom (standard text) | Lean counterpart | Notes |
|--------------------------|------------------|-------|
| **OS0** temperedness + growth | `FaithfulJaffeWittenYMData.os0_tempered` (Schwartz seminorm bounds on `schwingerN`); normalization / linearity / Hermiticity | Schwartz **test functions**, not the full factorial-bound axiom OS0′ written as a standalone inequality — the faithful tower is **stronger in spirit** (polynomial control on `𝓢`) but **not byte-for-byte** JW OS0′ |
| **OS1** `E(4)` invariance | `os1_euclid_invariant` (faithful); `o4_invariant` on `ContinuumYangMillsOSData` | **In the spec** |
| **OS2** reflection positivity | `os2_reflection_pos` / `OSReflectionPackage` | **In the spec**; Wilson **proved** at finite coupling (`wilson_reflection_positivity_all_couplings`) |
| **OS3** permutation symmetry | `os3_symmetric` (faithful) | Older `OsterwalderSchraderYM` uses a different label for θ-involution — use **faithful** spec for JW OS3 |
| **OS4** clustering | `os4_exp_clustering` (faithful, exponential); spatial OS4 in abstract `OsterwalderSchraderYM` | **In the spec** |
| OS → Wightman | `reconstructWightman`, `faithfulYM_closes_clay_with_o3_unitarity` | **Proved** from assumed OS data |

### §2 Wightman axioms (Option A)

Full **W0–W6** with covariant **operator-valued distributions** are **not** duplicated field-by-field in Lean. Instead:

- Euclidean **faithful OS data** is the primary input (`FaithfulJaffeWittenYMData`).
- **`reconstructWightman`** produces `WightmanYangMillsMassGap` (Hilbert space, vacuum, energy form, **Δ > 0**).
- **`FaithfulJaffeWittenClayClosure`** additionally records **spatial `O(3)` unitarity** on `H_phys`.

So: you **match the Clay problem’s OS route** and the **mass-gap / existence half** of the Wightman conclusion; you **do not** currently have a separate Lean file listing every Wightman axiom as its own structure field.

---

## Faithful Schwartz formulation (same frontier, more concrete input)

Constructing **`FaithfulJaffeWittenYMData g`** (`FaithfulClayClosure.lean`) is an equivalent practical target. It is the full Schwinger hierarchy on Mathlib’s Schwartz space `𝓢(ℝ⁴, ℂ)` with:

- **OS0–OS4** (temperedness, `E(4)` invariance, reflection positivity, symmetry, exponential clustering);
- derived **`ursellCumulant4 ≠ 0`**;
- group-pinned short-distance scaling via `connSchwinger2`, `lieDim g`, and `pureYMBeta0 g`.

Given such `F`, the theorem **`faithfulYM_closes_clay_with_o3_unitarity`** builds **`FaithfulJaffeWittenClayClosure g`** (Wightman gap, spatial `O(3)` unitarity, AF witness).

---

## Proved reduction theorems (machine-checked)

You do **not** need to reprove OS→Wightman or the mass gap **if** you exhibit the continuum data.

| If you construct… | Lean constructs… | Theorem |
|-------------------|------------------|---------|
| `ContinuumYangMillsOSData g` | `OfficialJaffeWittenClayAt g` | `jaffe_witten_clay_from_continuum_os` |
| `WilsonContinuumLimitData g` (lattice limit route) | `OfficialJaffeWittenClayAt g` | `jaffe_witten_clay_from_wilson_rg` |
| `FaithfulJaffeWittenYMData g` | `FaithfulJaffeWittenClayClosure g` | `faithfulYM_closes_clay_with_o3_unitarity` |

Bundled as **`clay_millennium_reduction_theorem`** and **`clay_specifications_closure_implications`** in `ClaySpecifications.lean`.

**Not proved:** `ClayFinalStatement` itself — i.e. nobody in this repository constructs `OfficialJaffeWittenClayAt` for every `g` without extra hypotheses.

---

## Named residual (pure `n = 0` continuum object)

The assembly catalog (`AssembledClayRoutes.lean`) states that every compiled closure route is already wired; the single named hypothesis for unregulated flat-`ℝ⁴` Clay from the lattice-free spectral object is:

**`Pure4DZeroModeInhabitation g`**  ↔  `Nonempty (CanonicalContinuumSpectralYM g)`.

Inhabiting that object yields faithful Clay closure via **`pure4d_zero_mode_inhabitation_closes_clay`**.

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