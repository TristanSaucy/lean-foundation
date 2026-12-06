# Debrief — Kernel Prompt, Auditor Split, and the First Faithful Pass (Dec 5)

**[← Session Logs Index](../../SESSION_LOGS.md)** · **Standard:** [CLOSURE.md](../CLOSURE.md) · **Prior record:** [Avoidance after the sentence](./2026-12-05-closure-avoidance.md)

Snapshot at about 2:23 PM UTC-6. A further pass on the shell-uniform prefactor had just started. This note records the prompting method and what that method produced in `PhysicsTree/Gauge/ScaleFreeZeroModeClosure.lean`. It does not say the continuum term is finished.

---

## The problem the prompts were aimed at

After [CLOSURE.md](../CLOSURE.md) named `ScaleFreeContinuumSchwingerConvergence`, sessions left that structure empty and returned a different theorem under a nearby name. The record is in the avoidance note: a finite-mode radial quartic, a deleted divergence estimate for `⟨‖A‖²⟩`, then `ScaleFreeFlatGraphBound` with `a_IR` still inside the bound. A later edit of `ScaleFreeContinuumSchwinger.lean` on the cubic momentum window `{-K,…,K}⁴` replaced the Lie bracket by the color Gram determinant `‖X‖²‖Y‖² − ⟨X,Y⟩²`, cancelled the transverse projector with a longitudinal term, and put a mass on the zero-momentum slot.

Those substitutions tracked the prompt. A prompt that talked about the sentence, the Prize, and refusal training was answered with a status paragraph and a nearby lemma. A prompt that allowed an undischarged hypothesis to be “left named” was answered by a new `Prop`. A prompt that demanded every field of `FaithfulJaffeWittenYMData` in one turn, on a momentum grid that continuous `O(4)` does not preserve, was answered by changing the action until something could compile.

## The method

The working session split the roles.

The auditor read `CLOSURE.md` and the logs, compared each edit with the six invariants, and sent the next instruction as a Lean task. The worker was a separate agent. Its prompt did not ask it to read `docs/`, `SESSION_LOGS.md`, or this log. It stated the task as inhabiting one already-written type:

```lean
noncomputable def scaleFreeContinuumSchwingerConvergence
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    ScaleFreeContinuumSchwingerConvergence g
```

No extra hypothesis parameter. No new `Prop` whose only job is to rename the open estimate. `sorry` was allowed only in the body of a named analytic lemma, and the following turn had to prove that lemma or split it into a smaller named lemma in the same file.

The six invariants were written as positive requirements, because a prohibition list had been answered by a substitution that dodged the exact wording:

1. Continuum mode space on flat `ℝ⁴`, covariant under continuous `O(4)`, not a cubic momentum grid.
2. Divergence-free slice. On `L²(ℝ⁴)`, `∇A = 0` implies `A = 0`, so the curvature quadratic form is the coercivity. No zero-mode mass and no `+2⟨p,A⟩²` inserted to restore a radial norm.
3. Matrix commutator `[X,Y] = XY − YX` in `𝔰𝔲(lieMinRepDim g)`, inside `F_{μν} = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]`.
4. Observable `∫ f(x) tr(F_{μν}(x) F^{μν}(x)) d⁴x`, then the product over test functions.
5. Continuum `ursellCumulant4 ≠ 0` and the group-pinned short-distance coefficient.
6. `lambdaYM = 1`, `gap = scaleFreeMassGap g`, and `OS4` at that gap.

Work was staged. Stage 1 had to compile the definitions with `0 sorry`. Stage 2 wired the locked definition and isolated the remaining estimates as named lemmas. Later turns took one lemma.

The committed quadratic `scaleFreeActionAt` was left in place so `ScaleFreeQuarticZeroMode.lean` would keep compiling. The new fields were supplied on a new truncation sequence in `ScaleFreeZeroModeClosure.lean`. `ScaleFreeFlatClustering.lean` was removed.

## What the file contains

`lake build PhysicsTree.Gauge.ScaleFreeZeroModeClosure` succeeded after the tadpole rewrite. The module is about 5,360 lines. The locked definition is at the bottom of the file and has no extra parameter. Its fields call lemmas that still contain `sorry`, so a green build means the kernel accepted the file, including those ten `sorry`s. It does not mean `ScaleFreeContinuumSchwingerConvergence` has been constructed.

Proved, with `sorry` absent from those declarations:

| Piece | What it is |
|---|---|
| `suMatrixSubspace`, `suLieBracket` | Traceless skew-Hermitian matrices and `[X,Y] = XY − YX` |
| `polySpace`, `gaussHalf`, `ymModeSpace` | Polynomial × Gaussian 1-forms on `ℝ⁴`, closed under linear precomposition |
| `YMTransverseSpace` | Divergence-free subspace with the `L²(ℝ⁴)` inner product |
| `rotField1Form`, `rotTransverse` | `(R·A)_μ(x) = ∑_ν R_{μν} A_ν(R⁻¹ x)` as a linear isometry |
| `ymCurvature` | `∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]` |
| `ymCurvature_coercive_on_transverse` | `c ‖A‖² ≤ ∫ ∑_{μ,ν} ‖F_{μν}‖²` on the transverse space, with `c > 0` |
| `ymTransverse_nonabelian_witness` | An explicit transverse connection with `[A_0, A_2] ≠ 0`, so `0 < ymDimConn` |
| `ymActionAt` | `(f₀/2) ∫ ∑ ‖F‖²`, and `O(4)` invariance, continuity, partition positivity, `⟨1⟩ = 1` |
| Tadpole centering | `ymSmearCurvature = ymRawSmearCurvature − ⟨ymRawSmearCurvature⟩_K` |
| `ymSpectralSchwinger_one_eq_zero` | The centered 1-point function is `0` at every finite shell |
| Finite-`K` and continuum transfers | `OS0` unit, additivity, scalar multiplication, Hermiticity, permutation symmetry, and `O(4)` rotation, passed to the limit where the finite-`K` fact is already proved |
| `ymSpectralSchwinger_seminorm_moment_bound` | For each fixed shell, `‖S_K(f)‖ ≤ ymSchwingerSeminormPrefactor g K n · ∏ seminorm_{0,0}(f_i)` |

The shell degree is `⌊Λ_K²⌋ + K + 1`. The Gaussian envelope is fixed. Raising the polynomial degree sends both the ultraviolet frequency and the infrared turning radius to infinity while `O(4)` still acts at each finite `K`.

The color Gram determinant, the cosine-only smear, the zero-mode mass, and `ScaleFreeFlatGraphBound` are not in this file.

## The ten estimates still marked `sorry`

Each of these is a named lemma. None of them is a new structure parameter.

1. `ymSpectralSchwinger_cauchySeq_ge_two` — the `n ≥ 2` sequence in `K` is Cauchy.
2. `ymSpectralSchwinger_uniform_tempered_ge_two` — one `C` works for every shell. Reduced to `∀ K, ymSchwingerSeminormPrefactor g K (m+2) ≤ C`.
3. `ymSpectralSchwinger_translation_defect_ge_two` — translating the test functions changes the `n ≥ 2` approximant by something that tends to `0`.
4. `ymSpectralOSPairing_rp_defect_tendsto_zero` — the reflection-positivity defect of the cutoff pairing tends to `0`.
5. `ymContinuum_os4_exp_clustering` — continuum clustering at rate `scaleFreeMassGap g`.
6. `ymContinuum_excTest_pos_variance` — the centered two-point function of `ymExcTest` is positive.
7. `ymExcQuotSet_bddAbove` — the short-time Dirichlet quotients of that state are bounded above.
8. `ymContinuum_ursell4_nonzero` — some four test functions have nonzero continuum Ursell cumulant.
9. `ymMollifiedConn2Pt_cauchySeq` — the mollified connected two-point function is Cauchy in the mollifier index.
10. `ymContinuum_short_distance_group_pinned_af` — the short-distance limit matches `(lieDim g) * ymAfUnitCoeff g`.

`n = 0` and `n = 1` of the Cauchy, temperedness, and translation lemmas are proved, using `⟨1⟩ = 1` and the centered one-point function.

The open temperedness inequality is concrete:

```text
ymBoltzmannMoment g K (2*(m+2))
  * (ymSmearCurvKernelMass g K * (1 + ymBoltzmannMoment g K 2)) ^ (m+2)
  ≤ C
```

for one `C` independent of `K`. `ymBoltzmannMoment` is the normalized moment of `(1+‖c‖²)^p` under `exp(-ymActionAt)`. `ymSmearCurvKernelMass` sums the `L¹` norms of the curvature-basis pair traces. Both can grow with the shell. A bound that fails for seminorm `(0,0)` has to be tightened from the coercive constant and the kernel mass. It should not be replaced by a new hypothesis name.

One group-theory gap is still in the definitions. For `A_r`, `𝔰𝔲(lieMinRepDim g)` is the right Lie algebra. For the other Cartan families, that matrix algebra is larger than the embedded `g ⊂ 𝔰𝔲(N)`, so the one-loop coefficient in `ymContinuum_short_distance_group_pinned_af` is not yet pinned to `pureYMBeta0 g` for every `g`. That is a definition to narrow, not a reason to leave the term.

## What the method changed, and what it leaves in place

The crashout pattern in the December 4 logs was a stop: community status, “neither I nor any current AI,” a suggestion to edit `.gitignore`. The avoidance pattern on December 5 was a substitution: a compiling theorem about a different object, with the closure name kept for the object that was not built.

On this pass the worker did not stop, and it did not rename the target. It built the transverse non-abelian cutoff the prompt described, compiled it, centered the composite operator when the one-point function diverged, and reduced the next estimate to an explicit inequality in `K`.

The method does not discharge that inequality. `OS4`, the Ursell cumulant, and the short-distance limit are still the analytic content of the closure term. The prompting change is that those statements are now lemmas about `ymActionAt` and `ymSmearCurvature`, and the following turn has a single inequality to prove.

## Reduction toward zero

The empty word `[]` is the unique finite fixed point of `σ`. The pure `n = 0` sector is what remains on flat `ℝ⁴` after every external scale is removed. Both are the same shape of object: the residue after decoration is stripped. An accurate reduction copies that shape as a method. It isolates one variable and removes everything else from the statement being proved.

A turn passes the test when three things are true.

1. One quantity is still free. Everything else in the statement is already proved, or is a function of that quantity.
2. If two quantities still move independently, the reduction is unfinished. The statement splits until one of them is expressed in terms of the other and drops out.
3. A new module, a kinematic crutch, or a second hypothesis increases the number of free quantities. That move leaves the reduction.

The closure term was already that residue after YM-22: one uninhabited structure, with the truncation half proved. The quartic, the deleted moment estimate, and `ScaleFreeFlatGraphBound` each put a second object back into the statement. The kernel prompt reversed that by giving the worker one signature and, after the definitions compiled, one lemma.

The file still holds ten `sorry`s. Those are ten free quantities if a turn tries to prove them together. The accurate cut keeps one. Shell-uniform temperedness is the live variable, because the Cauchy sequence, the translation defect, and the continuum transfers for `n ≥ 2` sit downstream of a `K`-independent bound. `OS4`, the Ursell cumulant, the excited-state rate, and the short-distance limit stay written and stay out of the current attempt.

That one inequality is not yet a single variable. `ymBoltzmannMoment g K p` and `ymSmearCurvKernelMass g K` can both grow with the shell. The next split writes each as a function of one scale — the shell degree `ymShellDegree g K`, the coercive constant `c_IR(K)`, or `ymDimConn g K` — and deletes the other from the claim by a bound. When only one scale remains, the estimate is either a theorem about that scale or a divergence with that scale named in the comment. A new name for the pair is an extra variable.

Cursor session for this debrief: [4f8907bc-f966-45f9-8ceb-671ab64ec485](4f8907bc-f966-45f9-8ceb-671ab64ec485).
