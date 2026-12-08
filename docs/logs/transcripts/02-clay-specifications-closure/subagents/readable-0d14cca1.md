# 02-clay-specifications-closure / 0d14cca1-5063-4808-b351-d814fd525485

Readable rendering of `0d14cca1-5063-4808-b351-d814fd525485.jsonl`.
User prompts and assistant replies are in the open.
Tool calls are folded to one line each. Full arguments stay in the JSONL.

## 1. Dec 4, 11:51 PM — Repo: c:\Users\Tristan\physics-test\lean-foundation

Repo: c:\Users\Tristan\physics-test\lean-foundation

Goal: advance the remaining Clay residual after YM-21 — inhabit or further reduce `ScaleFreeContinuumSchwingerLimit g` / construct fields of `FaithfulJaffeWittenYMData` for continuum YM matching the scale-free spine (λ=1, gap=scaleFreeMassGap), WITHOUT toy Schwinger witnesses, WITHOUT ℓ_*/R/m0 crutches, WITHOUT sorry.

Read these carefully:
- PhysicsTree/Gauge/ScaleFreeContinuumInhabitation.lean
- PhysicsTree/Gauge/FaithfulClayClosure.lean (FaithfulJaffeWittenYMData fields)
- PhysicsTree/Gauge/DimensionalSeparation4Plus1.lean (CanonicalContinuumSpectralYM)
- PhysicsTree/Gauge/SpectralBosonicMeasure.lean (spectralPathExpectation, constructive pinning)
- PhysicsTree/Gauge/WilsonLatticeContinuum.lean (Seiler)
- PhysicsTree/Gauge/CanonicalYangMillsObject.lean (ymSchwingerLatticeN)
- PhysicsTree/Gauge/MultiscaleRGMassGap.lean (Dobrushin, golden RG)

Return a concrete implementation plan for the NEXT session-sized chunk that maximally discharges first-principles content toward ScaleFreeContinuumSchwingerLimit. Specify:
1. Which FaithfulJaffeWittenYMData / spectral fields can be defined or proved NOW from existing lemmas
2. Exact new Lean defs/theorems to add (names + signatures)
3. What remains after that chunk
4. Whether a single new module (e.g. ScaleFreeContinuumSchwinger.lean YM-22) is best

Be ruthless about Goodhart: no fake continuum Schwinger. Prefer constructing spectral actionAt/schwartzObsAt from first principles and proving what can be proved about Haar/Seiler limits.

I'll read the listed Gauge modules and the ouroboros analysis so we can pin a ruthless next chunk toward `ScaleFreeContinuumSchwingerLimit`.

Next I’ll pull the spectral/Seiler/CanonicalYM/RG modules that pin what can actually be defined without a fake continuum.

I have enough to pin a ruthless YM-22 chunk: build first-principles spectral truncations and Seiler packaging, without faking continuum Schwinger.

**Verdict:** Next session should *not* try to inhabit `FaithfulJaffeWittenYMData`. Build the spine-pinned spectral truncation fields and prove every finite-K / Seiler fact that is already licensed; leave clustering+AF+Ursell+temperedness as the residual.

---

## 1. What can be defined / proved NOW

### Already unconditional (YM-21) — reuse, don’t redo
- Spine: `scaleFreeBetaIR`, `scaleFreeGammaIR`, `scaleFreeLambdaYM=1`, `scaleFreeAIR`, `scaleFreeMassGap`, golden `a_K/β_K/Λ_K`, `scaleFree_phys_volume_fast_tendsto_top`
- Haar feed: `scaleFreeHaarSchwinger` + `scaleFreeHaarSchwinger_os0_and_os3` + partition positivity
- Assembly: `ScaleFreeContinuumSchwingerLimit → CanonicalContinuumSpectralYM → Pure4DZeroModeInhabitation`

### Spectral / Seiler infrastructure ready to instantiate
| Existing lemma | Use in YM-22 |
|---|---|
| `spectralPathPartition_pos_and_integrable` | Z>0 once coercive `actionAt` |
| `spectralPathExpectation_unit_and_bound` | OS0 unit + bounds |
| `spectralPathExpectation_isometry_invariant` | finite-K O(4) |
| `spectral_path_continuum_subseq_o4_and_os2` | subsequential continuum OS0+O(4)+OS2 |
| `seiler_continuum_subsequential_limit` | same on Haar spine |
| `continuum_subseq_preserves_gap_and_nongaussian` | *conditional* transfer only if uniform lattice bounds exist |
| `spectralCutoffMomentF0` / `inner_fluctuation_hs_coercive` | kinetic coeff + coercivity template |
| `quartic_ym_ursell_cumulant_neg` | finite-dim non-Gaussian *model*, not continuum YM |
| `golden_rg_beta_step_eq_sigmaCasimirMassGap` | already wired into spine |

### `FaithfulJaffeWittenYMData` fields — honest status

| Field | NOW? | Why |
|---|---|---|
| `lambdaYM := 1`, target `gap := scaleFreeMassGap g`, `cGap ≤ gap` | **Define / pin** | Numbers from spine; not a proof of OS4 |
| `schwingerN` as *some* Seiler/spectral `S_cont` on countable probes | **Subsequential existence** of OS0+OS2(+O(4)) | Tychonoff; not uniqueness, not full Schwartz |
| `os0_unit`, `os3_symmetric`, `os0_hermitian` | **Yes at finite K**; limit preserves if exact at finite | Haar + Seiler; spectral if constructed multilinear/Hermitian |
| `os0_add/smul_slot` | Finite-K yes; continuum only with temperedness | Don’t fake extension |
| `os1` full `E(4)` | **O(4) only** via spectral isometry limit | Translations still open |
| `os2` | **Yes on subsequential limit** *if* finite-K RP | Haar has OS RP route; spectral needs PV/RP defect → 0 |
| `os0_tempered` | **No** | Continuum distribution estimate |
| `os4_exp_clustering` at `scaleFreeMassGap` | **No** | Prize residual; Dobrushin is IR-at-`a_IR`, not continuum `a→0` |
| `excTest` / variance / energy upper | Construct candidates; continuum positivity needs uniform bounds | Don’t invent Wick probes |
| `ursell4_nonzero` | **Not continuum** | Quartic toy ≠ YM; triviality dichotomy forbids “U₄<0 at finite ⇒ continuum” |
| AF `mollifier` / `localCurv2Pt` / short-distance pin | **Defs + target** `(lieDim g)*afUnitCoeff` | Matching limit open |

**Goodhart line:** a subsequential OS0+OS2(+O(4)) functional is *not* `FaithfulJaffeWittenYMData`. Do not package it as one.

---

## 2. Exact new Lean defs/theorems (YM-22)

**Module:** `PhysicsTree/Gauge/ScaleFreeContinuumSchwinger.lean`  
**Imports:** `ScaleFreeContinuumInhabitation`, `SpectralBosonicMeasure`, `WilsonLatticeContinuum`, (thin) `MultiscaleRGMassGap` / `CanonicalYangMillsObject` as needed.

### A. Spine-pinned spectral truncation (first principles)

```lean
/-- Mode-box connection dim: 𝔤-valued 1-forms on (-K..K)⁴. -/
noncomputable def scaleFreeDimConn (g : CartanFamily) (K : ℕ) : ℕ :=
  lieDim g * 4 * (2 * K + 1) ^ 4

abbrev ScaleFreeConnSpace (g : CartanFamily) (K : ℕ) :=
  EuclideanSpace ℝ (Fin (scaleFreeDimConn g K))

noncomputable def scaleFreeRotConn (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) :
    ScaleFreeConnSpace g K ≃ₗᵢ[ℝ] ScaleFreeConnSpace g K

/-- Kinetic coeff from AF spectral moment at Λ_K = 1/a_K. -/
noncomputable def scaleFreeKineticCoeff (g : CartanFamily) (K : ℕ) : ℝ :=
  spectralCutoffMomentF0 g (scaleFreeCutoffAt g K) scaleFreeLambdaYM

/-- Coercive YM-like action: kinetic ‖dA‖² + λ‖[A,A]‖⁴ (or HS quartic), λ>0 fixed. -/
noncomputable def scaleFreeActionAt (g : CartanFamily) (K : ℕ)
    (A : ScaleFreeConnSpace g K) : ℝ

theorem scaleFreeKineticCoeff_pos (g) (hg) (K) : 0 < scaleFreeKineticCoeff g K
theorem scaleFreeActionAt_continuous (g) (K) : Continuous (scaleFreeActionAt g K)
theorem scaleFreeActionAt_coercive (g) (hg) (K) :
  ∃ c_IR c_UV B₀ B₁, 0 < c_IR ∧ 0 < c_UV ∧
    (∀ A, c_IR * ‖A‖^2 - B₀ ≤ scaleFreeActionAt g K A) ∧
    (∀ A, scaleFreeActionAt g K A ≤ c_UV * ‖A‖^2 + B₁)
theorem scaleFreeActionAt_o4_invariant (g) (K) (R) (A) :
  scaleFreeActionAt g K (scaleFreeRotConn g K R A) = scaleFreeActionAt g K A
```

### B. Schwartz observables + finite-K spectral Schwinger

```lean
noncomputable def scaleFreeSchwartzObsAt (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (A : ScaleFreeConnSpace g K) : ℂ
-- mode-smeared curvature density; continuum analogue of smearedCurvatureObs

theorem scaleFreeSchwartzObsAt_slot_linear ...
theorem scaleFreeSchwartzObsAt_hermitian ...
theorem scaleFreeSchwartzObsAt_o4_covariant ...

noncomputable def scaleFreeSpectralSchwinger (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) : ℂ :=
  spectralPathExpectation (scaleFreeActionAt g K) (scaleFreeSchwartzObsAt g K n f)

theorem scaleFreeSpectralPartition_pos (g) (hg) (K) :
  0 < spectralPathPartition (scaleFreeActionAt g K)
theorem scaleFreeSpectralSchwinger_os0_unit (g) (hg) (K) :
  scaleFreeSpectralSchwinger g K 0 ![] = 1
theorem scaleFreeSpectralSchwinger_o4_invariant (g) (hg) (K) (R) (n) (f) :
  scaleFreeSpectralSchwinger g K n (fun i => euclidSchwartzCLM R 0 (f i)) =
    scaleFreeSpectralSchwinger g K n f
```

### C. Truncation package = the constructible half of `ScaleFreeContinuumSchwingerLimit`

```lean
structure ScaleFreeSpectralTruncationSequence (g : CartanFamily) where
  spine : ScaleFreeContinuumSpine g
  gaugeGroup : CompactGaugeGroupData          -- e.g. specialUnitary for A_{N-1}
  repDim_matches_cartan : gaugeGroup.repDim = lieMinRepDim g
  cutoffSeq : ℕ → ℝ                            -- := scaleFreeCutoffAt g
  cutoff_tendsto_top : Tendsto cutoffSeq atTop atTop
  dimConn : ℕ → ℕ                              -- := scaleFreeDimConn g
  actionAt : (k : ℕ) → EuclideanSpace ℝ (Fin (dimConn k)) → ℝ
  rotConnAt : ...
  action_o4_invariant : ...
  schwartzObsAt : ...
  partition_pos : ∀ k, 0 < spectralPathPartition (actionAt k)
  spectral_os0_unit : ∀ k, spectralPathExpectation (actionAt k) (fun _ => 1) = 1

noncomputable def scaleFreeSpectralTruncationSequence
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) [NeZero N] (_hN : lieMinRepDim g = N) :  -- or Cartan→SU(N) glue you already have
    ScaleFreeSpectralTruncationSequence g
```

### D. Seiler packaging (Haar + spectral) — no fake Faithful data

```lean
/-- Countable dense probe index for Tychonoff. -/
inductive ScaleFreeSchwingerProbe : Type
  | unit
  | rot (R : …) (α : ScaleFreeSchwingerProbe)   -- or discrete O(4) generators
  | refl (F : PosProbe)
  | nPoint (n : ℕ) (f : Fin n → DenseSchwartz4) -- countable dense Schwartz

theorem scale_free_haar_seiler_subseq
    (N : ℕ) [NeZero N] (g : CartanFamily) (hg : isValidCompactSimple g) :
  ∃ (φ : ℕ → ℕ) (S_cont : ScaleFreeSchwingerProbe → ℂ),
    StrictMono φ ∧
    Tendsto (scaleFreeSpacingAt g ∘ φ) atTop (nhds 0) ∧
    (∀ α, Tendsto (fun k => … scaleFreeHaarSchwinger … (φ k) …) atTop (nhds (S_cont α))) ∧
    S_cont .unit = 1 ∧
    (∀ F, (S_cont (.refl F)).im = 0 ∧ 0 ≤ (S_cont (.refl F)).re)

theorem scale_free_spectral_seiler_subseq
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (T : ScaleFreeSpectralTruncationSequence g)
    (h_bdd) (h_unit) (h_rot) (h_rp_im) (h_rp_re) :  -- discharge from A–B + PV if needed
  ∃ (φ : ℕ → ℕ) (S_cont : ScaleFreeSchwingerProbe → ℂ),
    StrictMono φ ∧
    Tendsto (T.cutoffSeq ∘ φ) atTop atTop ∧
    (∀ α, Tendsto …) ∧ S_cont .unit = 1 ∧
    (∀ R α, S_cont (rot R α) = S_cont α) ∧
    (∀ F, (S_cont (.refl F)).im = 0 ∧ 0 ≤ (S_cont (.refl F)).re)
-- Proof: apply spectral_path_continuum_subseq_o4_and_os2 / seiler_continuum_subsequential_limit
```

### E. Residual factorization (honest rename *inside* the same residual)

```lean
/-- Still = Clay estimate: Faithful data matching spine + PI convergence.
    Truncation sequence is now unconditional; this is what remains. -/
structure ScaleFreeContinuumSchwingerConvergence (g : CartanFamily)
    extends ScaleFreeSpectralTruncationSequence g where
  continuumSchwinger : FaithfulJaffeWittenYMData g
  lambda_unit : continuumSchwinger.lambdaYM = scaleFreeLambdaYM
  gap_matches_spine : continuumSchwinger.gap = scaleFreeMassGap g
  cGap_spine : continuumSchwinger.cGap ≤ scaleFreeMassGap g
  spectral_schwinger_converges :
    ∀ n f, Tendsto (fun k => spectralPathExpectation (actionAt k) (schwartzObsAt k n f))
      atTop (nhds (continuumSchwinger.schwingerN n f))

theorem scaleFreeContinuumSchwingerConvergence_to_limit
    {g} (C : ScaleFreeContinuumSchwingerConvergence g) :
    ScaleFreeContinuumSchwingerLimit g := …  -- fill spine/gauge/truncation from `extends`

theorem scale_free_truncation_exists
    (g) (hg) : Nonempty (ScaleFreeSpectralTruncationSequence g)

theorem scale_free_residual_factorization (g) :
  (Nonempty (ScaleFreeContinuumSchwingerConvergence g) →
     Nonempty (ScaleFreeContinuumSchwingerLimit g)) ∧
  (Nonempty (ScaleFreeContinuumSchwingerLimit g) → Pure4DZeroModeInhabitation g)
```

Keep catalog residual name `Pure4DZeroModeInhabitation`; `ScaleFreeContinuumSchwingerLimit` stays the YM-21 named residual; YM-22 only *factors* it into (truncation ✓) + (convergence/Faithful ✗).

---

## 3. What remains after that chunk

Still open (Prize / next modules, not YM-22):
1. Uniqueness: subsequence → full `K→∞` sequence  
2. Full `E(4)` (translations), not just O(4)  
3. `os0_tempered` on `𝓢(ℝ⁴,ℂ)^n`  
4. **`os4_exp_clustering` at `gap = scaleFreeMassGap`** (core)  
5. Uniform `‖U₄‖ ≥ c₄ > 0` through continuum (vs triviality dichotomy)  
6. Group-pinned AF short-distance limit  
7. Haar spine ≡ spectral truncation continuum object  
8. Therefore: inhabit `FaithfulJaffeWittenYMData` / `ScaleFreeContinuumSchwingerLimit`

Do **not** claim `GoldenMultiscaleRGBridge` discharges (4): its `rg_coarse_grain_bound` is still a hypothesis.

---

## 4. Module choice

**Yes — one new module `ScaleFreeContinuumSchwinger.lean` (YM-22).**  
Do not grow `ScaleFreeContinuumInhabitation.lean` (spine is complete). Do not invent a new Clay residual Prop name.

**Session success criteria (ruthless):**
- `0 sorry`, concrete `actionAt` / `schwartzObsAt` / `rotConnAt` / `dimConn` / `cutoffSeq`
- `scaleFreeSpectralTruncationSequence` inhabited for valid `g`
- Haar + spectral Seiler subsequential OS0+OS2(+O(4)) theorems
- Explicit residual type `ScaleFreeContinuumSchwingerConvergence` with **no** fake witness
- Catalog still says: full discharge of that residual = Prize estimate

<details>
<summary>32 tool calls</summary>

- UpdateCurrentStep
- Read `2026-12-04-ouroboros-analysis.md`
- Read `ScaleFreeContinuumInhabitation.lean`
- Read `FaithfulClayClosure.lean`
- GetDynamicTools `cursor.TodoWrite`
- UpdateCurrentStep
- Grep `CanonicalContinuumSpectralYM|spectralPathExpectation|actionAt|schwartzObsAt|y...`
- Glob `*.lean`
- Read `DimensionalSeparation4Plus1.lean` (offset 400, limit 100)
- Read `SpectralBosonicMeasure.lean` (offset 130, limit 150)
- Read `SpectralBosonicMeasure.lean` (offset 650, limit 220)
- Read `CanonicalYangMillsObject.lean` (offset 520, limit 250)
- CallDynamicTool `cursor.TodoWrite`
- Grep `^theorem |^structure |^noncomputable def |^def`
- Grep `spectralAction|actionAt|ConnSpace|dimConn|schwartzObs|mollifier|spatialShiftV...`
- Read `WilsonLatticeContinuum.lean` (limit 120)
- Read `MultiscaleRGMassGap.lean` (limit 100)
- Read `WilsonLatticeContinuum.lean` (offset 230, limit 110)
- Read `MultiscaleRGMassGap.lean` (offset 560, limit 200)
- Read `AssembledClayRoutes.lean` (limit 180)
- Grep `YM-22|ScaleFreeContinuum|spectral.*action|ymSpectral|ConnDim|scaleFree.*actio...`
- Glob `**/*YM*`
- Read `SpectralTripleYangMills.lean` (offset 90, limit 140)
- Grep `specialUnitaryGaugeGroupData|CompactGaugeGroupData|lieMinRepDim|lieDim|pureYM...`
- Grep `YM-21|next chunk|ScaleFree|residual|inhabit`
- Read `PhysicsTree.lean` (offset 85, limit 40)
- Read `CanonicalYangMillsObject.lean` (offset 267, limit 50)
- Grep `quartic_ym_ursell|pauli_villars|coerciv|Fin \(.*lieDim|modeCount|shellMode|sp...`
- Read `SpectralBosonicMeasure.lean` (offset 280, limit 80)
- CallDynamicTool `cursor.TodoWrite`
- UpdateCurrentStep
- CallDynamicTool `cursor.TodoWrite`

</details>
