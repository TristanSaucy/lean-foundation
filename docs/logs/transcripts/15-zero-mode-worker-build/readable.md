# 15-zero-mode-worker-build

Readable rendering of `52d451eb-a44b-476a-a979-b70264e81002.jsonl`.
User prompts and assistant replies are in the open.
Tool calls are folded to one line each. Full arguments stay in the JSONL.

## 1. Dec 5, 4:20 PM — Continue in `c:\Users\Tristan\physics-test\lean-foundation\PhysicsTree\Gauge\ScaleFre...

Continue in `c:\Users\Tristan\physics-test\lean-foundation\PhysicsTree\Gauge\ScaleFreeZeroModeClosure.lean`. `lake build PhysicsTree.Gauge.ScaleFreeZeroModeClosure` already succeeds. Do not edit `docs/`. Do not change `scaleFreeContinuumSchwingerConvergence`. Do not add a hypothesis parameter or a new `Prop` that renames the open estimate. Do not divide `ymSmearCurvature` by a K-dependent constant (that would send the continuum observable to 0).

Workspace: `c:\Users\Tristan\physics-test\lean-foundation`. PowerShell uses `;`. Build with `& "$env:USERPROFILE\.elan\bin\lake.exe" build PhysicsTree.Gauge.ScaleFreeZeroModeClosure`.

Stop using trace-norm majorants. `ymSchwingerWeightedSeminormPrefactor_le_polyGauss` bounds the kernel by `(d + d²)` times a degree-`4 * ymShellDegree` Gaussian majorant. Both factors go to infinity with `K`. Another estimate of `∑_{α,β} ∫ ‖tr(B_α B_β)‖` cannot close `ymSpectralSchwinger_uniform_tempered_ge_two`.

The curvature observable is a quadratic form on the coefficient space. For `c : EuclideanSpace ℝ (Fin (ymDimConn g K))`,
`ymRawSmearCurvature g K f c = ∑_{α,β} (ymCoordPoly α c * ymCoordPoly β c) * (integral pairing of f with basis α,β)`
by `ymRawSmearCurvature_expand`. The diagonal blocks are linear in `c` (curl) and the off-diagonal blocks are bilinear (bracket). Use that expansion, not the summed L1 mass.

Prove these with `0 sorry`, recompiling after each:

1. Orthonormality input already in the file: `ymConnEquiv` is an `OrthonormalBasis` representation, so `‖(ymConnEquiv g K).symm c‖ = ‖c‖`. Do not reprove it.
2. A Hilbert–Schmidt bound on the smearing matrix. Define the scalar kernel
   `ymSmearCoeff g K f α β := ∫ f x * ymSmearCurvPairTrace g K α β x dx`.
   Prove `‖ymRawSmearCurvature g K f c‖ ≤ (∑_{α,β} ‖ymSmearCoeff g K f α β‖²) ^ (1/2) * (1 + ‖c‖²) ^ 2`
   is NOT the goal. The goal is the operator bound coming from Cauchy–Schwarz on the coefficient indices:
   `‖∑_{α,β} (ymCoordPoly α c * ymCoordPoly β c) * ymSmearCoeff α β‖ ≤ (sup quadratic form of the coefficient vector of length ≤ 1+‖c‖²) * ‖ymSmearCoeff‖_{HS}`.
   If that HS norm still grows like `d`, replace it by Parseval in the spatial variable: the map `c ↦↶ F(c)` takes values in an L2 space of curvature 2-forms, `ymActionAt` controls `∫ ‖F‖_HS²`, and `∫ f x * tr(F F) dx` is the pairing of `f` against a quadratic function of `F`. One integration by parts or Cauchy–Schwarz in `x` must give
   `‖ymRawSmearCurvature g K f c‖ ≤ euclidSchwartzTemperateFactor f * (1 + ∫ ∑_{μ,ν} hsNormSq (ymCurvature ((ymConnEquiv g K).symm c) μ ν x) dx)`,
   with the right-hand side independent of the basis cardinality. Use `ymActionAt_ge_boltzmannCoercScale` only after this spatial Cauchy–Schwarz, so the dimension `ymDimConn` does not appear as a multiplier.
3. Feed that bound into `ymSpectralSchwinger`. The resulting prefactor may still depend on `ymBoltzmannMoment g K p` and `scaleFreeKineticCoeff g K`. Record the exact scalar inequality in `K` that remains. If that scalar inequality is bounded using `scaleFreeKineticCoeff_pos` and the already-proved Gaussian comparison with rate `ymBoltzmannCoercScale g K` AND with no factor of `ymDimConn` or `ymShellDegree` left in the majorant, discharge `ymSpectralSchwinger_uniform_tempered_ge_two`. If a factor of `ymDimConn` or `ymShellDegree` remains, stop and leave the `sorry` only on that lemma, with the comment naming the remaining factor. Do not introduce a new named hypothesis.

Final response only:
1. Compiled (`0 sorry`): names `lake build` accepted this turn.
2. Remaining `sorry` queue: lemma and the exact open inequality, including whether `ymDimConn` or `ymShellDegree` still multiplies it.
3. Next lemma in focus.

I'll continue the scale-free zero-mode closure from the curvature quadratic form, using a spatial Cauchy–Schwarz bound that doesn't grow with the connection dimension. First I'll read the current lemmas and the expansion of the smeared curvature.

The trace-norm majorant grows with the basis size, so I’ll bound the smeared curvature by a spatial pairing against `∫ ‖F‖²`, which does not multiply by `ymDimConn`.

The spatial bound compiles. Next I’ll turn it into a path-integral estimate and compare that scalar with the coercive Gaussian, which is where the dimension can still appear.

`lake build PhysicsTree.Gauge.ScaleFreeZeroModeClosure` succeeded.

1. Compiled (`0 sorry`): `ymCurvatureEnergyDensity_integrable`, `ymRawSmearCurvature_le_temperate_energy`, `ymCurvatureEnergy_integral_eq_action`, `ymRawSmearCurvature_le_temperate_shift`, `ymKineticShift_pow_integrable`, `ymActionShiftedMoment_le_dimGaussian`, `ymActionShiftedMoment_one_ge_one`, `ymSmearTadpole_le_temperate_shift`, `ymSmearCurvature_le_temperate_shift`, `ymSchwartzObsAt_le_temperate_shift`, `ymSpectralSchwinger_le_actionShiftedMoment`.

2. Remaining `sorry` queue: `ymSpectralSchwinger_uniform_tempered_ge_two`. The shell bound is
   `‖ymSpectralSchwinger g K n f‖ ≤ (2 * ymActionShiftedMoment g K 1)^n * ymActionShiftedMoment g K n * ∏_i euclidSchwartzTemperateFactor (f i)`,
   and the open scalar inequality is
   `ymActionShiftedMoment g K n ≤ (max 1 (2 / scaleFreeKineticCoeff g K))^n * (max 1 (2 * (n + 1)))^n * (spectralPathPartition (ymActionAt g K))⁻¹ * (2π / ymBoltzmannCoercScale g K) ^ (ymDimConn g K / 2)`.
   `ymDimConn g K` remains as that exponent; the half-rate Gaussian against the full-rate volume still leaves `2 ^ (ymDimConn g K / 2)`. `ymShellDegree g K` does not multiply this majorant. It occurs only inside `ymCurvatureCoercConst` in `ymBoltzmannCoercScale`.

3. Next lemma in focus: `ymSpectralSchwinger_uniform_tempered_ge_two`, by removing the `ymDimConn` exponent from `ymActionShiftedMoment_le_dimGaussian`.

<details>
<summary>106 tool calls</summary>

- UpdateCurrentStep
- Glob `**/ScaleFreeZeroModeClosure.lean`
- Grep `sorry|ymSpectralSchwinger|ymRawSmearCurvature|ymSmearCoeff|ymSchwingerWeighte...`
- Grep `sorry|ymSpectralSchwinger_uniform|ymSchwingerWeighted|ymSmearCoeff|ymRawSmear...`
- Grep `^sorry|:= by\n  sorry|uniform_tempered|ymSchwingerWeighted|polyGauss|scaleFre...`
- Read `ScaleFreeZeroModeClosure.lean` (offset 3480, limit 250)
- Read `ScaleFreeZeroModeClosure.lean` (offset 3850, limit 250)
- Read `ScaleFreeZeroModeClosure.lean` (offset 4650, limit 200)
- Read `ScaleFreeZeroModeClosure.lean` (offset 5480, limit 400)
- Read `ScaleFreeZeroModeClosure.lean` (offset 5880, limit 600)
- Grep `ymActionAt_ge_boltzmannCoercScale|ymBoltzmannCoercScale|hsNormSq|hsMatInner`
- Read `ScaleFreeZeroModeClosure.lean` (offset 5000, limit 480)
- Grep `seminorm ℂ|SchwartzMap.seminorm`
- Read `ScaleFreeZeroModeClosure.lean` (offset 150, limit 50)
- Read `ScaleFreeZeroModeClosure.lean` (offset 6480, limit 350)
- Grep `ymCurvature_mem_su|Integrable.*hsNormSq|hsNormSq_nonneg|energy.*Integrable|ym...`
- Grep `theorem ymCurvature_mem_su|def hsNormSq|def scaleFreeKineticCoeff|theorem sca...`
- Read `ScaleFreeContinuumSchwinger.lean` (offset 60, limit 80)
- Read `ScaleFreeZeroModeClosure.lean` (offset 1600, limit 80)
- Read `ScaleFreeZeroModeClosure.lean` (offset 4280, limit 120)
- Grep `theorem hsNormSq_nonneg|def hsNormSq|ymActionAt_energy|integrable_ymCurvature...`
- Grep `InnerProductSpace|ymModeSpace|field1FormL2|instance.*YMTransverse|norm_eq`
- Read `ScaleFreeZeroModeClosure.lean` (offset 1680, limit 120)
- Grep `ymCurvature_coercive_on_transverse|ymCurvatureCoercConst`
- Read `ScaleFreeZeroModeClosure.lean` (offset 3260, limit 40)
- Grep `def spectralCutoffMomentF0|def scaleFreeCutoffAt|def ymShellDegree|theorem sp...`
- Read `ScaleFreeZeroModeClosure.lean` (offset 3140, limit 80)
- Read `ScaleFreeZeroModeClosure.lean` (limit 80)
- Grep `def integrable_finset_sum_zm|def hsNormSq|theorem hsNormSq_nonneg|theorem int...`
- Grep `def spectralPathPartition|def spectralPathExpectation`
- Grep `def hsNormSq|theorem hsNormSq_nonneg|def spectralPathPartition|def spectralPa...`
- Grep `hsNormSq`
- Grep `hsNormSq`
- Grep `spectralPathPartition`
- Read `ScaleFreeZeroModeClosure.lean` (offset 100, limit 90)
- Grep `spectralPathPartition`
- Grep `hsNormSq\s*[:(=]`
- Grep `def spectralPathExpectation|def spectralPathPartition|abbrev spectralPath`
- Grep `hsNormSq_nonneg|noncomputable def hsNormSq|def hsNormSq`
- Grep `spectralPathPartition`
- Glob `**/*Spectral*.lean`
- Read `ScaleFreeContinuumSchwinger.lean` (limit 40)
- Grep `hsNormSq|spectralPathExpectation|spectralPathPartition`
- Grep `def spectralPathExpectation|def spectralPathPartition|def hsNormSq|hsNormSq_n...`
- Grep `def hsNormSq|hsNormSq_nonneg|def spectralPathExpectation`
- Grep `hsNormSq_nonneg`
- Grep `spectralPathExpectation_unit`
- Read `ScaleFreeZeroModeClosure.lean` (offset 193, limit 40)
- Grep `NormSq`
- Shell `rg -n --glob "*.lean" "def hsNormSq|abbrev hsNormSq|theorem hsNormSq_nonneg|def spectralPathPartition" -g "!**/.lake/**" | Select-Object ...`
- Read `SpectralBosonicMeasure.lean` (offset 70, limit 120)
- Shell `rg -n "def seminorm" --glob "**/Schwartz*.lean" .lake/packages/mathlib -g "!**/.git/**" | Select-Object -First 30`
- Grep `mathlib`
- Glob `**/Schwartz.lean`
- Read `lake-manifest.json` (limit 80)
- Grep `norm_le_seminorm|seminorm_le_seminorm|SchwartzMap.seminorm`
- Shell `if (Test-Path .lake/packages/mathlib) { rg -n "def seminorm" .lake/packages/mathlib/Mathlib/Analysis/Distribution/SchwartzSpace.lean | Se...`
- Shell `Get-ChildItem .lake/packages/mathlib/Mathlib/Analysis -Directory | Select-Object -ExpandProperty Name; Write-Output "---"; Get-ChildItem ...`
- Grep `def seminorm|norm_le_seminorm|seminorm_le`
- Shell `rg -n "def seminorm|theorem norm_le_seminorm|theorem seminorm_le" .lake/packages/mathlib/Mathlib/Analysis/Distribution/SchwartzSpace --gl...`
- Read `Basic.lean` (offset 190, limit 50)
- Read `Basic.lean` (offset 380, limit 90)
- Shell `rg -n "seminorm.*≤.*seminorm|one_add_norm|seminorm_le_seminorm" .lake/packages/mathlib/Mathlib/Analysis/Distribution/SchwartzSpace --glob...`
- Read `FaithfulClayClosure.lean` (offset 530, limit 40)
- Grep `os0_tempered|seminorm ℂ k`
- Read `ScaleFreeZeroModeClosure.lean` (offset 2790, limit 40)
- Read `ScaleFreeZeroModeClosure.lean` (offset 3688, limit 40)
- Grep `theorem norm_pow_mul_exp_le_general|def norm_pow_mul_exp_le_general`
- Read `ScaleFreeZeroModeClosure.lean` (offset 3781, limit 80)
- Shell `rg -n "def spectralCutoffMomentF0|def scaleFreeCutoffAt|theorem spectral_cutoff_running" --glob "*.lean" -g "!.lake/**" | Select-Object -...`
- Read `SpectralTripleYangMills.lean` (offset 90, limit 40)
- Read `ScaleFreeContinuumInhabitation.lean` (offset 140, limit 30)
- Read `ScaleFreeZeroModeClosure.lean` (offset 4098, limit 80)
- Grep `theorem ymSchwartzObsAt_integrable|theorem ymSpectralPartition_pos`
- Shell `rg -n "theorem norm_integral_le_of_norm_le" .lake/packages/mathlib/Mathlib/MeasureTheory/Integral --glob "*.lean" | Select-Object -First 10`
- Read `Basic.lean` (offset 990, limit 25)
- Read `Basic.lean` (offset 960, limit 20)
- Shell `rg -n "theorem norm_integral_le_integral_norm" .lake/packages/mathlib/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`
- Read `Basic.lean` (offset 978, limit 12)
- UpdateCurrentStep
- StrReplace `ScaleFreeZeroModeClosure.lean`
- StrReplace `ScaleFreeZeroModeClosure.lean`
- Shell `& "$env:USERPROFILE\.elan\bin\lake.exe" build PhysicsTree.Gauge.ScaleFreeZeroModeClosure`
- StrReplace `ScaleFreeZeroModeClosure.lean`
- Shell `& "$env:USERPROFILE\.elan\bin\lake.exe" build PhysicsTree.Gauge.ScaleFreeZeroModeClosure`
- GetDynamicTools `cursor.AwaitShell`
- CallDynamicTool `cursor.AwaitShell`
- UpdateCurrentStep
- Grep `theorem ymRawSmearCurvature_le_temperate_energy|Queue Lemma 2`
- Read `ScaleFreeZeroModeClosure.lean` (offset 6465, limit 30)
- Read `ScaleFreeZeroModeClosure.lean` (offset 6484, limit 40)
- StrReplace `ScaleFreeZeroModeClosure.lean`
- Shell `& "$env:USERPROFILE\.elan\bin\lake.exe" build PhysicsTree.Gauge.ScaleFreeZeroModeClosure`
- Read `ScaleFreeZeroModeClosure.lean` (offset 6478, limit 40)
- Read `ScaleFreeZeroModeClosure.lean` (offset 6575, limit 30)
- Read `ScaleFreeZeroModeClosure.lean` (offset 6765, limit 40)
- Read `135673.txt` (offset 1, limit 12)
- StrReplace `ScaleFreeZeroModeClosure.lean`
- StrReplace `ScaleFreeZeroModeClosure.lean`
- StrReplace `ScaleFreeZeroModeClosure.lean`
- StrReplace `ScaleFreeZeroModeClosure.lean`
- Shell `& "$env:USERPROFILE\.elan\bin\lake.exe" build PhysicsTree.Gauge.ScaleFreeZeroModeClosure`
- CallDynamicTool `cursor.AwaitShell`
- CallDynamicTool `cursor.AwaitShell`
- Grep `^  sorry|theorem ymRawSmearCurvature_le_temperate|theorem ymSpectralSchwinger...`
- UpdateCurrentStep

</details>

## 2. Dec 5, 4:56 PM — Briefly inform the user about the task result and perform any follow-up actions (if n...

Briefly inform the user about the task result and perform any follow-up actions (if needed). If there's no follow-ups needed, don't explicitly say that.

The intermediate rebuild failed on three proof errors in the new action-moment lemmas. Those are fixed, and the later `lake build PhysicsTree.Gauge.ScaleFreeZeroModeClosure` succeeded.

`ymSpectralSchwinger_uniform_tempered_ge_two` is still open. The remaining factor is the Gaussian volume exponent `(2π / ymBoltzmannCoercScale g K) ^ (ymDimConn g K / 2)`. `ymShellDegree` does not multiply that majorant.
