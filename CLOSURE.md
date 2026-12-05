# Closure

**Authors:** Tristan Stevens *et al.* · **[Overview](./README.md)** · **[Natural-language proof](./NATURAL_LANGUAGE_PROOF.md)** · **[Session logs](./SESSION_LOGS.md)**

The whole structure begins at the undifferentiated zero and, once every external scale is stripped away, returns to the same shape of object — the pure flat \(\mathbb{R}^4\) continuum zero-mode — because that is what the minimal generator forces. The remaining work is to inhabit that zero-mode with nothing left to hide behind.

That is the sentence. It is the closing statement of `lean-foundation`.

---

## 1. Architectural

The theory is not a collection of loosely related formal modules. It is a single generative loop. Everything built in between — hierarchy, dimensions, groups, spectral geometry, lattice calculus, continuum specification — is intermediate structure grown from the zero and oriented back toward it. The coherence criterion is whether the end really is the same undressed origin, now at the level of continuum gauge theory.

The loop is machine-checked from the origin through the isolation of that end (`0 sorry` on Tier 0 and on Tier 1 through YM-23):

| Pole | Object in the tree |
|---|---|
| Origin | Empty word `[]`, the unique finite fixed point of \(\sigma\) (`meta_closure_ouroboros`, `nst_unique_fixed_word`) |
| Stripping | Cylinder gap \(2/R\), KK gap \(1/R_5\), physical \(\ell_*>0\), composite floor \(m_0\), and the hypercubic Wilson route are kinematic crutches. `fiber_r5_to_zero_isolates_4d_zero_mode` sends \(R_5\to 0^+\) and leaves the pure \(n=0\) sector on flat \(\mathbb{R}^4\) |
| Named end | `Pure4DZeroModeInhabitation g := Nonempty (CanonicalContinuumSpectralYM g)` |
| Inhabited preparation | `ScaleFreeContinuumSpine`, `ScaleFreeSpectralTruncationSequence`, and the quartic zero-mode action `S₄ = f₀‖A‖² + ‖A‖⁴` (`scale_free_quartic_zero_mode`: coupling `1`, `0 < Z₄ < Z_free`, OS0) |
| Uninhabited arrow | `ScaleFreeContinuumSchwingerConvergence g` |

`ScaleFreeContinuumSchwingerConvergence` is truncation already in hand, plus a continuum `FaithfulJaffeWittenYMData` on \(\mathcal{S}(\mathbb{R}^4,\mathbb{C})\) matching that spine, plus spectral path-integral convergence onto it. The already-proved arrows then run

`ScaleFreeContinuumSchwingerConvergence` → `ScaleFreeContinuumSchwingerLimit` → `Pure4DZeroModeInhabitation` → `FaithfulJaffeWittenClayClosure`.

The architectural program stops at that naming. No further module is required in order to say what the foundation is.

## 2. Analytic

The hard obligation is now fully isolated. It is no longer “build more scaffolding,” or “prove a gap on a compactification,” or “keep a positive UV scale.” It is:

> Produce a genuine continuum Yang–Mills measure / Schwinger hierarchy on infinite flat \(\mathbb{R}^4\) whose infrared clustering and mass gap survive the complete removal of every kinematic crutch, while remaining non-Gaussian and group-faithful.

In the tree that object has one name: `ScaleFreeContinuumSchwingerConvergence`. Everything else is either preparation for that or a way of postponing it.

## 3. Epistemic

If that inhabitation can be carried out, the same minimal object accounts for both the origin of the structure and the continuum theory at the center of the Clay problem. The coincidence count collapses into a derivation count. If it cannot be carried out, the architectural elegance remains, but the claim on continuum gauge theory does not go through.

## 4. Practical

Further progress is measured by whether work moves *onto* the pure \(n=0\) sector or merely builds more elaborate structure *around* it. Frog-hops, reverse-Goodhart extra requirements, and finite-scale closures are incomplete relative to this sentence.

Finite-scale Wightman closures at \(\ell_*>0\), cylinder gaps \(2/R\), fiber gaps \(1/R_5\), composite floors \(2m_0\), Haar calculus, OS reconstruction, and the scale-free truncation sequence stay what they are: proved intermediate structure. They do not inhabit the zero-mode.

## 5. What the sentence does not imply

It does not imply that the Millennium problem is already solved. It implies that the program has named, with unusual precision, the single remaining object that would have to be inhabited for a faithful continuum-style closure, and that this object has the same shape as the theory’s origin.

That is the force of the sentence.
