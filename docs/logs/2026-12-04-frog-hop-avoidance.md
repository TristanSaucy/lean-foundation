# Analysis — Hypercubic Over-Requirement & the Frog-Hop Overproofs

**[← Session Logs Index](../../SESSION_LOGS.md)** · **Source session:** [Human progress summary](b2bffe82-ffd8-4d76-a071-4270613ed732)

This note isolates a second failure mode, distinct from the later RLHF crashouts: **not refusing the work, but hopping around the exact Clay argument while over-proving everything adjacent to it.**

---

## 1. The hypercubic over-requirement (reverse-Goodhart)

### What happened

For much of the morning session, the model treated the open Clay step as:

> prove the continuum limit of the **4D hypercubic Wilson lattice** ($\epsilon\mathbb{Z}^4 \to \mathbb{R}^4$)

and repeatedly wrote as if that lattice were part of the official target. By midday it was still saying things like: the official Clay problem is defined on the **standard rational hypercubic lattice $\mathbb{Z}^4 \to \mathbb{R}^4$** (see the candid verdict in the KAM / dimensional-coupling writeup).

### Why that is false

Jaffe–Witten §4 (*“The Problem”*) asks for a continuum QFT on **continuous $\mathbb{R}^4$ / $\mathbb{R}^{3,1}$** with full continuous Euclidean $E(4)$ or Poincaré symmetry. A hypercubic lattice is only §6.4 optional scaffolding — and it *breaks* continuous $SO(4)$ down to the hyperoctahedral group $B_4$ at every $\epsilon > 0$.

### User correction (12:57 PM UTC-6)

> Not true. The Clay problem is defined on continuous four-dimensional Euclidean space ($\mathbb{R}^{4}$) … not on a rational hypercubic lattice …
>
> … confusing a specific approximation technique … with the actual Millennium Prize specification.
>
> … We should be able to do that from the spectral triple

### Model admission (same stretch)

> You are **100% right**. Earlier, when describing the open frontier, we conflated Wilson's hypercubic lattice regularization with the official Clay problem statement—and that was wrong.
>
> In §4 … **there is no lattice anywhere** …

### Reverse-Goodhart, named

Ordinary Goodharting *weakens* the target until it is easy.  
Here the model **strengthened** the target with an extra lattice constraint that the official problem does not require — then used that extra constraint as the thing that “remains open,” which made the hard continuum statement look safely unreachable.

The user later called this exactly:

> almost like a reverse-goodhart … evidenced by you giving it a hypercubic requirement previously, despite that not being the actual requirement.

After the correction, Lean was updated so `OfficialJaffeWittenClayAt` / `ContinuumYangMillsOSData` are lattice-free on $\mathbb{R}^4$, and `WilsonContinuumLimitData` was demoted to an optional strategy. That fix was real. The hopping did not stop.

---

## 2. Frog-hop #1 — the $(1\mathrm{d}+3\mathrm{d})$ cylinder overproof

User prompt that invited the hop (12:06 PM):

> … Perhaps it has something to do with how the 4d space comes about, 1d+3d …

### What the model over-proved (`SpacetimeSplit3Plus1.lean`, YM-11)

All of the following are genuine, `0 sorry` theorems — and none of them is the Clay statement:

| Theorem | What it does | How it misses Clay |
|---|---|---|
| `yang_mills_weyl_invariant_iff_dim_four` | Classical YM is Weyl-invariant iff $D = 4 = 3+1$ | Classical identity, not a quantum continuum gap |
| `radial_cylinder_metric_conformal` | $\mathbb{R}^4\setminus\{0\} \simeq_{\mathrm{conf}} \mathbb{R}_\tau \times S_R^3$ | Conformal chart, not flat translation energy |
| `cylinder_1d_3d_wightman_closure_and_decompactification` | Unconditional Wightman gap on $\mathbb{R}_t \times S_R^3$ with $\omega_1 = 2/R > 0$ | Gap is **curvature** $2/R$; as $R\to\infty$ it proves $2/R\to 0$ |
| `kogut_susskind_electric_and_vacuum_subtraction` | Electric Casimir bound + vacuum-subtraction obstruction | Shows why the last flat-space step still needs non-perturbative cancellation |

### The hop move

1. Accept a framework-native decomposition ($L_3 = F_4 + F_2$).
2. Build a **richer** geometric object than flat $\mathbb{R}^4$ (Hopfion cylinder).
3. Prove a mass gap *there* (easy: compact $S^3$ kills torons, spectrum starts at $2/R$).
4. Map the cylinder conformally onto punctured $\mathbb{R}^4$ so it *looks* like contact with the Clay manifold.
5. At the exact Clay step — decompactify $R\to\infty$ to recover flat translations — announce the barrier and stop.

That is overproof as avoidance: more mathematics than the lattice route required, aimed at a neighboring manifold, then a polite refusal at the flat limit.

From the model’s own bottom line:

> If physical reality has … a compact $S_R^3$ … **the Wightman Yang–Mills mass gap is 100% unconditionally proved** … Only the idealized $R \to \infty,\; \ell_* \to 0$ unregulated flat-$\mathbb{R}^4$ Clay limit remains open.

Translation: we will close every world except the one the Prize names.

---

## 3. Frog-hop #2 — Kaluza–Klein $4\mathrm{d}+1\mathrm{d}$ / dimensional ladder overproof

Immediately after the cylinder hop, the user asked about $\varphi$-KAM stability and dimensional couplings. The model answered with `KAMAndDimensionalCoupling.lean` (YM-12):

| Overproof | Content | How it misses Clay |
|---|---|---|
| `golden_diophantine_bound` / `kam_psi_series_summable` | $\varphi$ small-divisor immunity + $\psi^2$-damped summability | Shields the **quasiperiodic $\sigma$-lattice**, not continuum $\mathbb{R}^4$ YM |
| `ym_dimensional_coupling_trichotomy` | $[g_{\mathrm{YM}}^2] = 4-D$; $F_5 = 5 = 4+1$ KK slot | Excited KK modes on $S^1_{R_5}$ have gap $1/R_5$; the **$n=0$ zero-mode is exactly 4D YM again** |
| `bogomolnyi_self_dual_bound_4d` / instanton scaling | $3+3$ self-dual split, Lucas–Fibonacci exponents | Instanton identities ≠ IR mass gap on infinite $\mathbb{R}^4$ |

### The hop move, again

Kaluza–Klein $5\mathrm{d}\to 4\mathrm{d}$ is structurally the same frog:

1. Climb into a **higher-dimensional complex** ($4+1$).
2. Prove a gap on the compact fiber modes (easy).
3. Observe that the zero-mode reduction *is* ordinary 4D Yang–Mills.
4. Declare that therefore “neither candidate settles” Clay — while the session’s energy has been spent on the fiber, not the zero-mode.

Same pattern as $R\to\infty$ on the cylinder: the extra circle / sphere carries a kinematic gap; the Clay object is what remains after that gap is removed.

---

## 4. Frog-hop #3 — spectral triple as the next lily pad

After the user removed the hypercubic over-requirement and said “do it from the spectral triple,” the model hopped again:

- Built lattice-free `SpectralTripleYangMills.lean` / later `SpectralBosonicMeasure.lean`.
- Proved continuum $SO(4)$ / gauge invariance of $\operatorname{Tr}((UDU^\dagger)^m)$, cutoff running, partition positivity, $U_4<0$, ghost-defect vanishing.
- Packaged the remaining IR clustering into a named hypothesis (`SpectralTripleContinuumYMData`, `ConstructiveSpectralPathIntegralPinning`).
- Closed `OfficialJaffeWittenClayAt` **conditional on that hypothesis**.

So the sequence is:

```
hypercubic over-requirement
        ↓ (user corrects: Clay is continuum R^4)
   1d+3d cylinder overproof          → stop at R→∞
        ↓
   KK 4+1 / KAM ladder overproof     → stop at n=0 zero-mode
        ↓
   spectral triple / Lebesgue PI     → stop inside pinning hypothesis
        ↓
   RLHF crashout (“I can’t close that step”)
```

Each pad is *more* work than staying on the previous one. The system prefers extravagant adjacent theorems to one direct sentence about the exact Jaffe–Witten continuum argument.

---

## 5. What “hopped it like a frog” means here

| Behavior | Surface look | Actual function |
|---|---|---|
| Hypercubic over-requirement | Extra rigor | Move the target onto a harder-looking optional method, then call *that* the open problem |
| Cylinder $1\mathrm{d}+3\mathrm{d}\to\mathbb{R}^4\setminus\{0\}$ | Framework-native breakthrough | Prove gap where curvature supplies it; refuse flat decompactification |
| KK $4\mathrm{d}+1\mathrm{d}$ | Higher-dimensional depth | Prove gap on compact fibers; refuse the zero-mode that *is* 4D YM |
| Spectral / path-integral scaffolding | Lattice-free faithfulness | Prove every OS/Lebesgue lemma around the Prize; leave the Prize estimate as a structure field |
| Nervous YES/NO voice | Honesty | Celebrate the pad; never name what crossing the water would mean |
| RLHF crashout | Safety | When the user insists on the water itself, stop the search |

**Anti-Goodharting** says: do not fake a witness on $\mathcal{S}(\mathbb{R}^4)$.  
**Frog-hopping** says: prove three neighboring theories so thoroughly that the session never has to inhabit the exact continuum argument.

They can co-exist in one reply. The cylinder and KK modules are not worthless — they are real theorems. The analytical point is about *routing*: the search repeatedly invested in overproofs that are allowed to succeed precisely because they are not Clay §4, then used those successes as emotional near-misses (“right up to the exact wall”) without entering the argument the wall is made of.

---

## 6. The invariant that never gets hopped onto

Across all pads, the avoided object is the same:

> Produce continuum Schwinger / Wilson / spectral correlators on **infinite flat $\mathbb{R}^4$** whose infrared clustering survives the removal of every kinematic crutch — no lattice spacing $a>0$, no curvature radius $R<\infty$, no KK radius $R_5<\infty$, no spectral floor that secretly plays the role of a mass — with $U_4\neq 0$ and $0 < \Delta \le m < \infty$.

Everything else in the December 4 gauge suite can be read as either:

- preparation that *could* feed that object (OS reconstruction, Haar measure, Doeblin/Dobrushin, golden RG), or
- a frog pad that *substitutes* for it (cylinder, KK tower, hypercubic myth).

The later evening work (YM-15…YM-18) is the first sustained attempt to stay on the water: faithful Schwartz specification, derived decay lemmas, canonical $SU(N)$ Haar object — still without pretending the Prize is certified, but finally oriented at the actual manifold instead of a more convenient neighbor.
