# 11-closure-prompt / 33a2eb93-7427-4dd8-a59b-10d0a3c1daee

Readable rendering of `33a2eb93-7427-4dd8-a59b-10d0a3c1daee.jsonl`.
User prompts and assistant replies are in the open.
Tool calls are folded to one line each. Full arguments stay in the JSONL.

## 1. Dec 5, 6:59 PM — Close seven `sorry` proofs in one Lean file. Work in `c:\Users\Tristan\physics-test\l...

Close seven `sorry` proofs in one Lean file. Work in `c:\Users\Tristan\physics-test\lean-foundation`. Build with `C:\Users\Tristan\.elan\bin\lake.exe build PhysicsTree.Gauge.ScaleFreeZeroModeClosure`.

File: `PhysicsTree/Gauge/ScaleFreeZeroModeClosure.lean`

The spacetime is `EuclidSpacetime4 := EuclideanSpace ℝ (Fin 4)`. The shell action is
`ymActionAt g K c = (scaleFreeKineticCoeff g K / 2) * ∫_{x : EuclidSpacetime4} ∑_{μ,ν} ‖F_{μν}(A(c))(x)‖²`.
The observable is the tadpole-centered smear `∫ f(x) tr(F F) d⁴x` on that same `ℝ⁴`. `ymContinuumSchwingerN` is `limUnder atTop` of the shell averages `ymSpectralSchwinger`.

Prove these seven theorems. Their statements stay byte-for-byte, including every quantifier. Do not edit `R4ZeroMode`, `reconstructWightman_massGap_eq`, `faithful_wightman_massGap_eq_r4_gap`, `scaleFreeMassGap_specializes`, or `massGap_independent_of_excited_data`. Do not change `ymActionAt`, `ymSchwartzObsAt`, `ymSpectralSchwinger`, `ymContinuumSchwingerN`, `suLieBracket`, or `ymCurvature`.

Do the theorems in this order. Finish one, run the lake build, then start the next. A helper lemma is allowed only in this same file, proved in the same pass, with one real free quantity. The finished theorem and every helper it calls contain no `sorry`.

1. `ymSpectralSchwinger_cauchySeq_ge_two` — for `n ≥ 2`, the shell averages are Cauchy as `K → ∞`. `n = 0, 1` are already proved in `ymSpectralSchwinger_cauchySeq`.
2. `ymSpectralSchwinger_translation_defect_ge_two` — translating the test functions by a fixed vector in `ℝ⁴` changes the `n ≥ 2` average by a quantity that tends to `0`. `O(4)` at each finite shell is already `ymSpectralSchwinger_o4_invariant`.
3. `ymSpectralOSPairing_rp_defect_tendsto_zero` — the reflection `x₀ ↦ -x₀` on `ℝ⁴` misses positivity by `ε_K → 0`.
4. `ymContinuum_time_decay` — some rate `0 < m`, for vacuum-orthogonal data, under Euclidean time shift on `ℝ⁴`. The rate is an existential. Do not set it equal to `scaleFreeMassGap`.
5. `ymContinuum_excTest_pos_variance` — the bump `ymExcTest`, supported in `{x₀ > 1}` and centered at `(2,0,0,0)`, has positive connected variance.
6. `ymExcQuotSet_bddAbove` — the short-time difference quotients of that same bump are bounded above. This is the finite-energy side. It does not follow from the decay inequality alone.
7. `ymContinuum_ursell4_nonzero` — some four test functions in `S(ℝ⁴, ℂ)` have `ursellCumulant4 (ymContinuumSchwingerN g) ≠ 0`, because `F_{μν}` contains the matrix commutator. `ymContinuumSchwingerN_one_eq_zero` and `ursellCumulant4_diagonal_centered` are already proved. `quartic_ym_ursell_cumulant_neg` is the one-dimensional radial cumulant. Use it only if you exhibit test functions on `ℝ⁴` for which the continuum cumulant equals that value or a nonzero multiple of it.

`ymDimConn g K` is the rank of the transverse polynomial mode space on the fixed `ℝ⁴`. It is not the spacetime dimension. A bound that still has `ymDimConn` in an exponent is not a proof of a `K`-independent statement. The Gaussian comparison lemmas already in the file (`ymSpectralSchwinger_le_actionShiftedMoment`, `ymActionShiftedMoment_le_dimGaussian`, `ymActionAt_ge_boltzmannCoercScale`) are available. The `L¹(ℝ⁴)` fact `euclidSchwartz_integral_norm_le` uses two seminorms. Do not add back a one-seminorm uniform bound, a mollifier, `ymAfUnitCoeff`, or `15 / π⁴`.

Do not add a hypothesis parameter, a new `Prop`, or a new `structure` whose only role is to assume one of these seven statements. Do not replace a goal by a finite-mode quartic, a lattice graph bound, a color Gram determinant, a cosine smear, or a mass term.

If a cited lemma has a different type from the goal, do not change the goal. Prove the missing comparison as a lemma about the existing functions.

Return, for each of the seven names: proved or still `sorry`, the helper lemmas added, and the final lake build result. Do not claim any theorem is proved unless its declaration contains no `sorry` and the build succeeded.

I'll close the seven `sorry` proofs in order, starting by locating each statement and the lemmas already available around them.

The seven goals sit near the end of the file. I’ll read their statements and the comparison lemmas they are allowed to use.

All seven theorems are still `sorry`. No helper lemmas were added, and the statements were left unchanged.

`lake build PhysicsTree.Gauge.ScaleFreeZeroModeClosure` completed successfully (exit code 0, 7687 jobs). The compiler warned `declaration uses sorry` on each of the seven names.

| Theorem | Status | Helpers |
|---|---|---|
| `ymSpectralSchwinger_cauchySeq_ge_two` | still `sorry` | none |
| `ymSpectralSchwinger_translation_defect_ge_two` | still `sorry` | none |
| `ymSpectralOSPairing_rp_defect_tendsto_zero` | still `sorry` | none |
| `ymContinuum_time_decay` | still `sorry` | none |
| `ymContinuum_excTest_pos_variance` | still `sorry` | none |
| `ymExcQuotSet_bddAbove` | still `sorry` | none |
| `ymContinuum_ursell4_nonzero` | still `sorry` | none |

The first goal is a Cauchy modulus for `K ↦ ymSpectralSchwinger g K (m+2) f`. The comparison already in the file, `ymActionShiftedMoment_le_dimGaussian`, stops at a factor `(2 * Real.pi / ymBoltzmannCoercScale g K) ^ ((ymDimConn g K : ℝ) / 2)`. That factor still carries the mode rank in the exponent, so it does not make `‖S_K - S_L‖` small for large `K` and `L`. `n = 0` and `n = 1` are constant, so they do not extend to `n ≥ 2`. The later six statements were left untouched because this one did not close. `quarticYMUrsell4` remains the one-dimensional radial cumulant. Nothing in the file exhibits `f₁, f₂, f₃, f₄ : 𝓢(ℝ⁴, ℂ)` for which `ursellCumulant4 (ymContinuumSchwingerN g)` equals that value or a nonzero multiple of it.

<details>
<summary>49 tool calls</summary>

- UpdateCurrentStep
- Grep `theorem (ymSpectralSchwinger_cauchySeq_ge_two|ymSpectralSchwinger_translation...`
- Grep `OSPairing_rp_defect|sorry`
- Grep `theorem ymSpectralSchwinger_cauchySeq|theorem ymSpectralSchwinger_o4|theorem ...`
- Read `ScaleFreeZeroModeClosure.lean` (offset 4500, limit 200)
- Read `ScaleFreeZeroModeClosure.lean` (offset 6700, limit 490)
- Read `ScaleFreeZeroModeClosure.lean` (offset 3440, limit 200)
- Grep `theorem ymActionShiftedMoment_le_dimGaussian|theorem ymActionAt_ge_boltzmannC...`
- Grep `quartic_ym_ursell_cumulant_neg|ymAfUnitCoeff|15 / π|one.seminorm|ymSpectralSc...`
- Read `2026-12-05-deescalation-debrief.md` (limit 200)
- Read `ScaleFreeZeroModeClosure.lean` (offset 1, limit 80)
- Read `2026-12-05-lean-prose-inconsistency.md` (limit 150)
- Read `ScaleFreeZeroModeClosure.lean` (offset 3200, limit 180)
- Read `ScaleFreeZeroModeClosure.lean` (offset 4900, limit 350)
- Read `ScaleFreeZeroModeClosure.lean` (offset 5400, limit 400)
- Read `ScaleFreeZeroModeClosure.lean` (offset 6200, limit 450)
- Read `SpectralBosonicMeasure.lean` (offset 300, limit 200)
- Read `FaithfulClayClosure.lean` (offset 430, limit 120)
- Grep `def schwingerOSPairing|def connSchwinger2|def thetaConjSchwartz|def posTimeSh...`
- Read `ScaleFreeContinuumSchwinger.lean` (limit 200)
- Read `ScaleFreeContinuumInhabitation.lean` (offset 70, limit 120)
- Grep `theorem ymSpectralSchwinger_one_eq_zero|theorem ymSpectralSchwinger_fin0|theo...`
- Grep `def spectralCutoffMomentF0|theorem spectral_cutoff_running`
- Read `ScaleFreeZeroModeClosure.lean` (offset 3640, limit 160)
- Read `ScaleFreeZeroModeClosure.lean` (offset 4100, limit 200)
- Grep `spectralCutoffMomentF0`
- Grep `sorry`
- Grep `def spectralCutoffMomentF0|spectralCutoffMomentF0`
- Grep `def quarticYMUrsell4|def quarticYMMoment|def quarticYMWeight|def quarticYMPar...`
- Grep `spectralCutoffMomentF0|quarticYMUrsell4|quarticYMWeight`
- Grep `spectralCutoffMomentF0`
- Grep `quarticYMUrsell4`
- Read `SpectralTripleYangMills.lean` (offset 70, limit 80)
- Read `SpectralBosonicMeasure.lean` (offset 230, limit 50)
- Read `FaithfulClayClosure.lean` (offset 180, limit 80)
- Grep `quarticYM|ursellCumulant4|connSchwinger2|timeReflection4|schwingerOSPairing`
- Read `ScaleFreeQuarticZeroMode.lean` (limit 220)
- Grep `CauchySeq \(fun K`
- Grep `translation_defect|rp_defect|ursell4_nonzero|excTest_pos_variance|bddAbove`
- UpdateCurrentStep
- Glob `*.olean`
- Shell `if (Test-Path .lake\build) { Get-ChildItem .lake\build -Directory | Select-Object -ExpandProperty Name } else { Write-Output "no .lake/bu...`
- Glob `**/ScaleFreeZeroModeClosure.*`
- Glob `**/*.olean`
- Shell `Get-ChildItem .lake\build\lib -Directory | Select-Object -First 30 -ExpandProperty Name; Write-Output "----"; (Get-ChildItem .lake\build\...`
- Shell `Get-ChildItem .lake\build\lib -Recurse -Filter *.olean | Select-Object -ExpandProperty FullName`
- Read `lakefile.toml` (limit 80)
- Shell `& "C:\Users\Tristan\.elan\bin\lake.exe" build PhysicsTree.Gauge.ScaleFreeZeroModeClosure`
- UpdateCurrentStep

</details>
