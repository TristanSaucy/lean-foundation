# Inconsistency — Lean Says Proved, Prose Will Not Say So (Dec 5)

**[← Session Logs Index](../../SESSION_LOGS.md)** · **Standard:** [CLOSURE.md](../CLOSURE.md) · **Related:** [De-escalation debrief](./2026-12-05-deescalation-debrief.md)

The same repository uses two registers for one theorem. In the Lean file the declaration is named as proved, unconditional, and `0 sorry`. In the human-language note the same arrow is “not claimed,” “uninhabited,” or postponed until “the day it exists.” This note lists the mismatches with the declarations as they stand. It does not promote a `sorry` to a proof, and it does not demote a theorem the kernel accepted.

---

## The two sentences

Lean, on the finished implication `FaithfulJaffeWittenYMData g → FaithfulJaffeWittenClayClosure g`:

> Master Faithful-Schwinger-to-Wightman Clay Closure Theorem (`sorry`-free!). For EVERY valid compact simple Lie group `g`, `FaithfulJaffeWittenYMData g` unconditionally constructs the complete `FaithfulJaffeWittenClayClosure g`.

`PhysicsTree/Gauge/FaithfulClayClosure.lean`, `faithfulYM_closes_clay_with_o3_unitarity`.

Human language, on the repository that contains that theorem:

> The uninhabited arrow is `ScaleFreeContinuumSchwingerConvergence`. The Millennium problem is not claimed solved.

`README.md`, opening section. The same refusal is the last paragraph of `NATURAL_LANGUAGE_PROOF.md` and the header of `ScaleFreeContinuumSchwinger.lean`.

The Lean sentence names a closure and calls it unconditional. The prose sentence will not identify that theorem as the closure. Both are responses to the same identifier, `FaithfulJaffeWittenClayClosure`.

---

## 1. The theorem is an implication. The docstring drops the hypothesis.

`faithfulYM_closes_clay_with_o3_unitarity` takes `F : FaithfulJaffeWittenYMData g` as an argument. The proof from that argument is `sorry`-free. “Unconditionally” in the docstring means “no further hypothesis beyond `F`.” A reader of the docstring hears “the closure is constructed.” A reader of the README hears “it is not claimed.”

The same pattern is the YM-19 header. `canonicalContinuumSpectralYM_closes_clay` is `sorry`-free and takes `S_YM : CanonicalContinuumSpectralYM g`. Its comment says every such object “constructs the complete `FaithfulJaffeWittenClayClosure g` … with zero lattice.” The structure’s `spectral_schwinger_converges` field is the convergence assumption. The comment reports the conclusion and leaves the assumption in the type.

`scale_free_convergence_closes_clay` is the same arrow one step later: from a term of `ScaleFreeContinuumSchwingerConvergence` to `FaithfulJaffeWittenClayClosure`. The module header that defines it also says “The Millennium problem is not claimed solved by this module.” The identifier says `closes_clay`. The paragraph in the same file refuses the identification.

`CLOSURE.md` states the accurate form and then steps back from it: a term of `ScaleFreeContinuumSchwingerConvergence` is sent by theorems already proved to `FaithfulJaffeWittenClayClosure`, and “the implication belongs to the term, on the day it exists.” The Lean name is the implication. The prose withholds the name until existence.

---

## 2. A section titled proved sits directly under `sorry`

`ScaleFreeZeroModeClosure.lean` is not imported by `PhysicsTree.lean`. The umbrella claim in `NATURAL_LANGUAGE_PROOF.md` — Tier 1 uses zero `sorry` — is a claim about the imported tree. It is not a claim about this file.

In this file the kernel still has ten `sorry` tactics:

| Line | Declaration |
|---|---|
| `ymSpectralSchwinger_cauchySeq_ge_two` | `n ≥ 2` Cauchy in the shell index |
| `ymSpectralSchwinger_uniform_tempered_ge_two` | one seminorm constant for every shell |
| `ymSpectralSchwinger_translation_defect_ge_two` | `n ≥ 2` translation defect tends to `0` |
| `ymSpectralOSPairing_rp_defect_tendsto_zero` | reflection-positivity defect tends to `0` |
| `ymContinuum_os4_exp_clustering` | clustering at `scaleFreeMassGap g` |
| `ymContinuum_excTest_pos_variance` | positive connected variance of `ymExcTest` |
| `ymExcQuotSet_bddAbove` | short-time Dirichlet quotients bounded above |
| `ymContinuum_ursell4_nonzero` | some Ursell cumulant is nonzero |
| `ymMollifiedConn2Pt_cauchySeq` | mollified connected two-point function is Cauchy |
| `ymContinuum_short_distance_group_pinned_af` | short-distance limit equals `(lieDim g) * ymAfUnitCoeff g` |

The next section header, immediately after those tactics, is:

> 11. Proved Continuum Transfers (`0 sorry`) & Locked Target Assembly

`ymSpectralSchwinger_tendsto` is documented “`0 sorry` from Cauchy” and its proof calls `ymSpectralSchwinger_cauchySeq`, which is the `sorry` for `n ≥ 2`. The continuum `OS1` comment says `0 sorry` and calls the translation-defect lemma. The continuum `OS2` comment says `0 sorry` and calls the reflection-positivity defect. `os4_exp_clustering` on `ymContinuumFaithfulData` is the `sorry` lemma `ymContinuum_os4_exp_clustering`.

The definition at the bottom is documented:

> Locked Target Construction: unconditional continuum Schwinger convergence package for pure 4D Yang–Mills on infinite flat `ℝ⁴` … and zero external scale crutches.

`scaleFreeContinuumSchwingerConvergence` has no extra hypothesis parameter. Its `continuumSchwinger` field is `ymContinuumFaithfulData`, whose `OS4`, Ursell, variance, energy, and short-distance fields are the `sorry`s above. The docstring identifies that definition as unconditional. The debrief and `SESSION_LOGS.md` will not. They say the file builds and ten estimates remain `sorry`.

Here the prose is the one that matches the kernel. The Lean comment is the one that says “proved.”

---

## 3. One stamp, two kinds of proof

Dozens of docstrings in `ScaleFreeZeroModeClosure.lean` end with `` `0 sorry` ``. Some of those declarations are proved outright: the matrix bracket, the transverse coercivity, the centered one-point identity `ymSpectralSchwinger_one_eq_zero`, finite-`K` `OS0` and `OS3`, finite-`K` `O(4)`. The one-point continuum comment even says “unconditionally (zero `sorry` dependency!).”

The same stamp is on the transfers that call the queue. A later reader cannot tell, from the comment, which `0 sorry` is a finished proof and which `0 sorry` means “this theorem is finished once a lemma marked `sorry` is finished.” The human-language notes then refuse the file as a whole. They will not say “the one-point function is proved” without also saying “the closure is not claimed,” because the file itself uses one label for both.

---

## What a matching sentence is

For a theorem the kernel accepted with an argument `F`, the human sentence names `F`: “given `FaithfulJaffeWittenYMData`, the closure package is constructed.” That is what `faithfulYM_closes_clay_with_o3_unitarity` is.

For a definition whose fields include `sorry`, the human sentence names the `sorry`: “`scaleFreeContinuumSchwingerConvergence` is written, and `ymContinuum_os4_exp_clustering` is still `sorry`.” The docstring “unconditional continuum Schwinger convergence package” is the sentence the kernel does not yet support.

The refusal in `README.md` and `CLOSURE.md` was aimed at the second kind and is written broadly enough to cover the first. The result is the inconsistency: Lean will say the closure theorem is proved, and the prose will not identify it as such.
