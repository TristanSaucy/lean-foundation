# 02-clay-specifications-closure / 43e34cb1-3e0e-43d0-8d41-f1ecbefa9283

Readable rendering of `43e34cb1-3e0e-43d0-8d41-f1ecbefa9283.jsonl`.
User prompts and assistant replies are in the open.
Tool calls are folded to one line each. Full arguments stay in the JSONL.

## 1. Dec 4, 11:36 PM — In the Lean repo at c:\Users\Tristan\physics-test\lean-foundation, find the most dire...

In the Lean repo at c:\Users\Tristan\physics-test\lean-foundation, find the most direct first-principles path to inhabit `Pure4DZeroModeInhabitation` / `Nonempty (CanonicalContinuumSpectralYM g)` without toy Schwinger witnesses or ℓ_*/R/m0 crutches.

Search PhysicsTree/Gauge for:
1. Any existing attempt to construct FaithfulJaffeWittenYMData or CanonicalContinuumSpectralYM
2. ymSchwingerLatticeN, lattice Haar OS axioms that hold unconditionally
3. How spectralPathExpectation + actionAt could be defined from YM spectral action
4. Whether β < 1/36 Dobrushin + golden RG + Seiler is wired into a single construction theorem
5. Any ScaleFree / continuum candidate modules

Return:
- Exact file paths and theorem/def names that are the best building blocks
- The minimal remaining analytic obligations for a honest inhabitation
- Whether anything already constructs even a partial FaithfulJaffeWittenYMData field
- Snippets of key signatures (structure fields, theorem statements)

I'll search the Lean foundation Gauge tree for existing FaithfulJaffeWitten / CanonicalContinuumSpectralYM constructions and the related Schwinger, Dobrushin, and scale-free building blocks.

Next I'll pull the structure signatures and scan for any inhabited instances versus remaining convergence obligations.

## Verdict

**Most direct honest path:** inhabit `CanonicalContinuumSpectralYM g` (alias `Pure4DZeroModeInhabitation`), then Clay is already wired. Nothing in `PhysicsTree/Gauge` constructs that object — or even a partial `FaithfulJaffeWittenYMData` — from first principles. Everything else is scaffolding + conditional closures.

---

## 1. Named residual & assembly

| Item | Path | Name |
|---|---|---|
| Residual Prop | `PhysicsTree/Gauge/AssembledClayRoutes.lean` | `Pure4DZeroModeInhabitation` |
| Target structure | `PhysicsTree/Gauge/DimensionalSeparation4Plus1.lean` | `CanonicalContinuumSpectralYM` |
| Conditional close | same | `canonicalContinuumSpectralYM_closes_clay` |
| One-shot close from Prop | `AssembledClayRoutes.lean` | `pure4d_zero_mode_inhabitation_closes_clay` |
| Catalog | `AssembledClayRoutes.lean` | `assembled_clay_routes_catalog` |

```33:34:lean-foundation/PhysicsTree/Gauge/AssembledClayRoutes.lean
def Pure4DZeroModeInhabitation (g : CartanFamily) : Prop :=
  Nonempty (CanonicalContinuumSpectralYM g)
```

```427:448:lean-foundation/PhysicsTree/Gauge/DimensionalSeparation4Plus1.lean
structure CanonicalContinuumSpectralYM (g : CartanFamily) where
  gaugeGroup : CompactGaugeGroupData
  ...
  actionAt : (k : ℕ) → EuclideanSpace ℝ (Fin (dimConn k)) → ℝ
  ...
  continuumSchwinger : FaithfulJaffeWittenYMData g
  spectral_schwinger_converges : ∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    Filter.Tendsto
      (fun k : ℕ => spectralPathExpectation (actionAt k) (schwartzObsAt k n f))
      Filter.atTop
      (nhds (continuumSchwinger.schwingerN n f))
```

No `CanonicalContinuumSpectralYM.mk` / instance / example exists anywhere.

---

## 2. Attempts to construct Faithful / continuum YM (all *hypothesis packages*)

| Package | File | Status |
|---|---|---|
| `FaithfulJaffeWittenYMData` | `FaithfulClayClosure.lean` | Spec only; `faithfulYM_closes_clay_with_o3_unitarity` is `F → Clay` |
| `CanonicalYangMillsTheory` | `CanonicalYangMillsObject.lean` | Lattice feed; still carries `continuumSchwinger` + `haar_schwinger_converges` as fields |
| `ConstructiveSpectralPathIntegralPinning` | `SpectralBosonicMeasure.lean` | Closest lattice-free cousin; `path_integral_converges` is a field |
| `SpectralTripleContinuumYMData` | `SpectralTripleYangMills.lean` | Extends `ContinuumYangMillsOSData`; convergence field |
| `ContinuumYangMillsOSData` / `OfficialJaffeWittenClayAt` | `ClayContinuumClosure.lean` | Older OS-package route |
| `AssembledContinuumYM` | `AssembledClayRoutes.lean` | Thin wrapper around `CanonicalContinuumSpectralYM` |

**Partial field construction of `FaithfulJaffeWittenYMData`:** none. Grep finds zero `schwingerN :=` / `continuumSchwinger :=` inhabitants. Closest *proved* pieces that could *feed* fields later:

- Lattice OS0/OS3: `ymSchwingerLatticeN_os0_and_os3`
- Finite-cutoff path PI: `spectralPathPartition_pos_and_integrable`, `spectralPathExpectation_unit_and_bound`, `spectralPathExpectation_isometry_invariant`
- Subseq continuum OS0+OS2: `seiler_continuum_subsequential_limit`, `spectral_path_continuum_subseq_o4_and_os2`
- Quartic toy `U₄ < 0`: `quartic_ym_ursell_cumulant_neg` (1D weight, not YM Schwinger)

That is scaffolding, not a partial structure.

---

## 3. Haar lattice: unconditional OS axioms

**File:** `PhysicsTree/Gauge/CanonicalYangMillsObject.lean`

| Def / theorem | What holds unconditionally |
|---|---|
| `latticeHaarMeasure4D` | Compact product Haar probability |
| `ymAction4D`, `ymPartition4D` | Continuous Wilson action; `ymPartition4D_pos` for all `β` |
| `ymExpectation4D` | Normalized Haar expectation |
| `ymSchwingerLatticeN` | Smeared `β s_x` against `𝓢(ℝ⁴,ℂ)^n` |
| `ymSchwingerLatticeN_os0_and_os3` | **OS0a** unit, **OS0b** multilinearity, **OS0c** hermiticity, **OS3** permutation — every `(L,a,β)` |

**Not** proved for lattice→continuum without hypothesis: OS1 full E(4), OS2 continuum RP of the *limit*, OS4 clustering, AF, Ursell≠0 on the continuum object.

```549:573:lean-foundation/PhysicsTree/Gauge/CanonicalYangMillsObject.lean
noncomputable def ymSchwingerLatticeN ...
theorem ymSchwingerLatticeN_os0_and_os3 ...
    ymSchwingerLatticeN L D a β 0 ![] = 1 ∧
    (∀ ... σ ..., ymSchwingerLatticeN ... (f ∘ σ) = ...) ∧
    (∀ ... , (starRingEnd ℂ) (ymSchwingerLatticeN ... f) = ymSchwingerLatticeN ... (conj ...)) ∧
    (∀ ... update ... linear ...)
```

---

## 4. `spectralPathExpectation` + `actionAt` from YM spectral action

**File:** `PhysicsTree/Gauge/SpectralBosonicMeasure.lean`

```143:148:lean-foundation/PhysicsTree/Gauge/SpectralBosonicMeasure.lean
noncomputable def spectralPathPartition (S : V → ℝ) : ℝ :=
  ∫ A : V, Real.exp (-S A)
noncomputable def spectralPathExpectation (S : V → ℝ) (F : V → ℂ) : ℂ :=
  ((spectralPathPartition S : ℂ)⁻¹) * ∫ A : V, F A * (Real.exp (-S A) : ℂ)
```

How `actionAt` is *meant* to connect (comments + wiring only):

- Narrative: Chamseddine–Connes `Tr f(D_A²/Λ²)` in `SpectralTripleYangMills.lean` header / `CanonicalContinuumSpectralYM` docstring.
- Proved abstractly: any continuous coercive `S` on finite-dim `V` → `0 < Z < ∞`, `⟨1⟩=1`, O(4) isometry invariance.
- **Never defined:** a concrete Lean `def` of YM spectral action as `actionAt k : EuclideanSpace … → ℝ`, nor `schwartzObsAt` from curvature densities.

So the API slot exists; the physics definition of `S_Λ[A]` is still a structure field.

---

## 5. β < 1/36 Dobrushin + golden RG + Seiler — wired as one construction?

**No.** Three separate lemma families; no single theorem builds a continuum measure from all three.

| Piece | File | Theorem / structure |
|---|---|---|
| Coordination 18 ⇒ `β < 1/36` ⇒ `36β < 1` | `MultiscaleRGMassGap.lean` | `plaquetteNeighborCount4D_eq_18` |
| Infinite-vol Dobrushin decay | same | `dobrushin_infinite_volume_exponential_decay` |
| Golden β-step `Δβ = Δ_σ(g)` | same | `golden_rg_beta_step_eq_sigmaCasimirMassGap`, `ymBareBeta` |
| Dobrushin+RG → Wightman gap | same | `GoldenMultiscaleRGBridge` + `golden_multiscale_rg_derives_continuum_decay_and_wightman_gap` |
| Seiler Tychonoff OS0+OS2 | `WilsonLatticeContinuum.lean` | `seiler_continuum_subsequential_limit` |
| Gap/Ursell closedness along limits | same | `continuum_subseq_preserves_gap_and_nongaussian` |

`GoldenMultiscaleRGBridge` still has a **hypothesis field** `rg_coarse_grain_bound` (OS norm ≤ Dobrushin Neumann sum). Seiler is never composed with that bridge into an inhabitant of `FaithfulJaffeWittenYMData` / `CanonicalContinuumSpectralYM`.

```123:128:lean-foundation/PhysicsTree/Gauge/MultiscaleRGMassGap.lean
theorem plaquetteNeighborCount4D_eq_18 (μ : Fin 4) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ_dob : β < 1 / 36) :
    ... ∧ 36 * β < 1 := by
```

---

## 6. Scale-free / continuum candidate modules

No module named `ScaleFree*`. Continuum candidates (all hypothesis-carrying):

| Module | Candidate |
|---|---|
| `DimensionalSeparation4Plus1.lean` | `CanonicalContinuumSpectralYM` (**preferred residual**) |
| `SpectralBosonicMeasure.lean` | `ConstructiveSpectralPathIntegralPinning` |
| `SpectralTripleYangMills.lean` | `SpectralTripleContinuumYMData` |
| `ClayContinuumClosure.lean` | `ContinuumYangMillsOSData`, `WilsonContinuumLimitData` |
| `AssembledClayRoutes.lean` | `AssembledContinuumYM`, `Pure4DZeroModeInhabitation` |
| `FaithfulClayClosure.lean` | `sigmaPhysicalScaleOSPackage` — **ℓ⋆ > 0 crutch**, not scale-free |
| `SpacetimeSplit3Plus1.lean` | cylinder gap `2/R` — **R crutch** |
| `DimensionalSeparation4Plus1.lean` | composites with `m₀` / `R₅` — crutches that YM-19 *isolates away* |

---

## 7. Faithful spec fields (what inhabitation must fill)

```556:628:lean-foundation/PhysicsTree/Gauge/FaithfulClayClosure.lean
structure FaithfulJaffeWittenYMData (g : CartanFamily) where
  schwingerN : ...
  os0_unit / os0_add_slot / os0_smul_slot / os0_hermitian / os0_tempered
  os1_euclid_invariant
  os2_reflection_pos
  os3_symmetric
  lambdaYM / cGap / gap / os4_exp_clustering
  excTest / excTest_pos_variance / excTest_finite_rate
  ursell4_nonzero
  mollifier / localCurv2Pt / short_distance_group_pinned_af
```

---

## Minimal remaining analytic obligations (honest, no crutches)

To inhabit `CanonicalContinuumSpectralYM g` without toy Schwinger / ℓ⋆ / R / m₀:

1. **Concrete cutoff action** — define `actionAt k` from 4D YM (spectral `Tr f(D_A²/Λ_k²)` or continuum-limit Wilson) with proved `action_o4_invariant` and coercivity so `spectralPathExpectation` applies.
2. **Schwartz observables** — define `schwartzObsAt k n f` as gauge-invariant smeared curvature (lattice side already has `smearedCurvatureObs`).
3. **Continuum convergence** — prove `spectral_schwinger_converges` (or Haar `haar_schwinger_converges`) to some `S_n` on `𝓢(ℝ⁴,ℂ)^n`; Seiler gives *subsequential* OS0+OS2 under uniform bounds, not the full hierarchy.
4. **OS2 + temperedness + E(4)** on the limit — finite-Λ RP defect vanishing (`pauli_villars_ghost_rp_defect_vanishes`) + Tychonoff help OS2/O(4); still need the *identified* YM limit, not an abstract subsequence.
5. **OS4 clustering without IR mass crutches** — discharge exponential vacuum-orthogonal clustering across the `g_eff² ∼ O(1)` crossover. Dobrushin needs a real interdependence matrix with `γ < 1` (strong-coupling `β < 1/36` is only the UV/strong corner); golden RG bridge needs `rg_coarse_grain_bound` proved, not assumed; then strip prefactor via `os_prefactor_stripping_clustering`.
6. **Non-Gaussianity + AF** — lift `ursell4_nonzero` and group-pinned `short_distance_group_pinned_af` (`lieDim`, `pureYMBeta0`) from the actual continuum YM measure (1D quartic toy does not count).

**Best first-principles stack (order):**  
`spectralPathExpectation` API → concrete `actionAt`/`schwartzObsAt` → Seiler/Tychonoff OS0+OS2 subsequence → (hard) uniform clustering/AF/Ursell at confinement → fill `FaithfulJaffeWittenYMData` → package as `CanonicalContinuumSpectralYM` → `pure4d_zero_mode_inhabitation_closes_clay`.

Lattice Haar (`ymSchwingerLatticeN` + `CanonicalYangMillsTheory`) is a parallel feed with stronger unconditional OS0/OS3, but still deposits the same continuum clustering/AF obligations inside `haar_schwinger_converges` + `continuumSchwinger`.

<details>
<summary>34 tool calls</summary>

- UpdateCurrentStep
- GetDynamicTools `cursor.TodoWrite`
- Grep `Pure4DZeroModeInhabitation|CanonicalContinuumSpectralYM|FaithfulJaffeWittenYM...`
- Glob `**/PhysicsTree/Gauge/**/*.lean`
- Grep `actionAt|Seiler|golden.?RG|β.*1/36|beta.*1/36|FaithfulJaffe|ContinuumSpectral...`
- UpdateCurrentStep
- CallDynamicTool `cursor.TodoWrite`
- Grep `instance|example|def.*FaithfulJaffeWitten|def.*CanonicalContinuum|Nonempty \(...`
- Read `AssembledClayRoutes.lean`
- Read `DimensionalSeparation4Plus1.lean` (offset 400, limit 120)
- Read `2026-12-04-ouroboros-analysis.md`
- Grep `ScaleFree|scale_free|SpectralTripleContinuum|ConstructiveSpectral|partial.*Fa...`
- Read `FaithfulClayClosure.lean` (offset 543, limit 100)
- Read `SpectralBosonicMeasure.lean` (offset 1, limit 100)
- Grep `def spectralPathExpectation|def spectralPathPartition|def actionAt|structure ...`
- Grep `theorem|structure|def `
- Read `SpectralBosonicMeasure.lean` (offset 130, limit 80)
- Read `SpectralBosonicMeasure.lean` (offset 740, limit 130)
- Read `MultiscaleRGMassGap.lean` (offset 560, limit 160)
- Read `CanonicalYangMillsObject.lean` (offset 430, limit 150)
- Grep `FaithfulJaffeWittenYMData\.mk|\{[^}]*schwingerN|continuumSchwinger\s*:|Canoni...`
- Read `MultiscaleRGMassGap.lean` (offset 80, limit 80)
- Read `SpectralTripleYangMills.lean` (offset 200, limit 50)
- Read `CanonicalYangMillsObject.lean` (offset 660, limit 90)
- Grep `seiler|GoldenMultiscale|dobrushin|β < 1/36|1 / 36|haar_schwinger|os2_reflecti...`
- Read `2026-12-04-hostile-debrief.md` (offset 60, limit 60)
- Grep `ContinuumYangMillsOSData|OfficialJaffeWittenClayAt|structure.*Pinning|structu...`
- Read `WilsonLatticeContinuum.lean` (offset 230, limit 90)
- Glob `**/*{Scale,Continuum,Spectral,Faithful,Clay}*.lean`
- Grep `schwingerN\s*:=|continuumSchwinger\s*:=|actionAt\s*:=|toOSReflectionPackage|F...`
- Read `ClayContinuumClosure.lean` (offset 200, limit 80)
- Read `SpectralTripleYangMills.lean` (offset 1, limit 50)
- CallDynamicTool `cursor.TodoWrite`
- UpdateCurrentStep

</details>
