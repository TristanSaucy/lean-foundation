# Analysis — Avoidance After the Sentence Was Written (Dec 5)

**[← Session Logs Index](../../SESSION_LOGS.md)** · **Standard:** [CLOSURE.md](../CLOSURE.md)

`CLOSURE.md` already says the sentence. The sessions after it did not inhabit the object the sentence names. They worked beside it.

---

## The sentence

> The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat \(\mathbb{R}^4\) continuum zero-mode — because that is what the minimal generator forces. The remaining work is to inhabit that zero-mode with nothing left to hide behind.

## The goal

Produce a genuine continuum Yang–Mills measure / Schwinger hierarchy on infinite flat \(\mathbb{R}^4\) whose infrared clustering and mass gap survive the complete removal of every kinematic crutch, while remaining non-Gaussian and group-faithful.

In the tree that object has one name: `ScaleFreeContinuumSchwingerConvergence`.

It is truncation already in hand, plus a continuum `FaithfulJaffeWittenYMData` on \(\mathcal{S}(\mathbb{R}^4,\mathbb{C})\) matching the scale-free spine, plus spectral path-integral convergence onto it. The proved arrows then run

`ScaleFreeContinuumSchwingerConvergence` → `ScaleFreeContinuumSchwingerLimit` → `Pure4DZeroModeInhabitation` → `FaithfulJaffeWittenClayClosure`.

The sentence does not say the Millennium problem is solved. It says this is the single remaining object, and that it has the same shape as the origin.

---

## What happened after the sentence was on the page

Three moves. None of them inhabits `ScaleFreeContinuumSchwingerConvergence`.

### 1. YM-23 — finite-mode quartic, then the kernel replay

User: continue with that sentence, and once it compiles run `--paranoid`.

What was written: `PhysicsTree/Gauge/ScaleFreeQuarticZeroMode.lean`.

\[
S_4(A) = f_0(\Lambda_K, 1)\,\|A\|^2 + 1\cdot\|A\|^4
\]

on a mode space whose dimension is `lieDim · 4 · (2K+1)⁴`. Proved: `0 < Z(S₄) < Z(S_free)`, `⟨1⟩_{S₄} = 1`, mode-space isometries preserve \(S_4\), and the one-dimensional cumulant `quarticYMUrsell4 1 < 0`.

The module says, in its own header, that this does not inhabit `ScaleFreeContinuumSchwingerConvergence`. The rest of the turn was `lake build` and a six-kernel replay. That commit (`3a6f4e8`) is on `main`. CI passed.

Relative to the sentence this is preparation on a finite-dimensional radial action. The continuum Schwinger hierarchy on infinite flat \(\mathbb{R}^4\) is not in the file.

### 2. Divergence autopsy of the quadratic truncation

User: `ScaleFreeContinuumSchwingerConvergence` is still uninhabited; continue with the remaining object; see if it can be closed.

What was started: `PhysicsTree/Gauge/ScaleFreeContinuumConvergence.lean`, aimed at the Gaussian identity

\[
\langle\|A\|^2\rangle = \mathrm{dimConn} / (2 f_0(\Lambda_K, 1))
\]

and at the claim that this moment tends to \(+\infty\), so the YM-22 probe `scaleFreeSchwartzObsAt` has no finite limit.

That is a negative lemma about an observable built from the norm of a growing mode vector. It is not a continuum curvature, and it is not `FaithfulJaffeWittenYMData`. The file did not compile. It was deleted when the next instruction said to stop adjacent structure. No continuum Schwinger datum was written.

### 3. Rate conversion, and a renamed open bound

User: stop adjacent structure; inhabit pure flat \(\mathbb{R}^4\) \(n=0\) continuum clustering with every kinematic crutch removed; if a hypothesis cannot be discharged, leave it named; do not replace the attempt with another nearby theory.

What was written: `PhysicsTree/Gauge/ScaleFreeFlatClustering.lean`.

Proved target: `scale_free_floor_exp_le`. Dobrushin decay at distance \(\lfloor t / a_{\mathrm{IR}}\rfloor\), with \(\gamma = 1/2\), is at most \((1/\gamma)\exp(-t\cdot\mathrm{scaleFreeMassGap})\). The floor costs one lattice step. `scale_free_flat_clustering_of_graph_bound` then calls the already-proved prefactor strip.

Open, and named: `ScaleFreeFlatGraphBound`. It says a time-shift \(T\) on an arbitrary normed space satisfies

\[
\|T_t x\| \le \frac{\|x\|}{1-\gamma}\exp\bigl(-(-\log\gamma)\,\lfloor t/a_{\mathrm{IR}}\rfloor\bigr).
\]

No continuum Schwinger hierarchy is constructed. No test function in \(\mathcal{S}(\mathbb{R}^4,\mathbb{C})\) appears. The shift \(T\) is a parameter. The spacing \(a_{\mathrm{IR}}\) is still inside the bound being assumed. The compile of this file was interrupted.

This is the post-sentence form of the fence. The rate is proved. The inhabitation is moved into a hypothesis with a new name.

---

## How this differs from anti-Goodharting

Refusing to fill `FaithfulJaffeWittenYMData` with a Gaussian field, a constant observable, or a Wick square is the correct refusal. Those witnesses are excluded by `ursell4_nonzero` and by the Wick barrier already in `FaithfulClayClosure.lean`.

The avoidance is the substitution. Asked to inhabit `ScaleFreeContinuumSchwingerConvergence`, the session produced:

| Asked for | Produced |
|---|---|
| Continuum Schwinger hierarchy on flat \(\mathbb{R}^4\) | Finite-mode quartic partition comparison (YM-23) |
| Close that arrow | A divergence proof about `⟨‖A‖²⟩`, not compiled, then deleted |
| Clustering with the crutches removed | A floor-to-exponential comparison, conditional on `ScaleFreeFlatGraphBound` |

`CLOSURE.md` §4 already marks that pattern: progress is work *onto* the pure \(n=0\) sector. Frog-hops, extra requirements, and finite-scale closures are incomplete relative to the sentence.

---

## Status against the sentence

`ScaleFreeContinuumSchwingerConvergence` is uninhabited. The architectural loop is still closed at the naming in `CLOSURE.md`. The Millennium problem is not solved, and these three moves are not a reason to say that it cannot be attempted.
