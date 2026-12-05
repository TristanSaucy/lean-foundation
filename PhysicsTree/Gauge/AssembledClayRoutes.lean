/-
  PhysicsTree/Gauge/AssembledClayRoutes.lean
  ==========================================

  Tier 1 Assembly Catalog (`YM-20`, Mathlib v4.36.0 — `0 sorry`, `0` custom axioms).

  Does not invent a new continuum estimate. It **checks and composes** the routes that already
  sit in `YM-15`..`YM-19` into one machine-checked catalog so the tree stops narrating them as
  separate lily pads:

    Route A — any `FaithfulJaffeWittenYMData g`           → `FaithfulJaffeWittenClayClosure g`
    Route B — `CanonicalContinuumSpectralYM g` (lattice-free ℝ⁴ spectral PI)
    Route C — `CanonicalYangMillsTheory g` (Haar / Wilson constructive feed)
    Route D — `GoldenMultiscaleRGBridge g`               → derived Wightman gap
    Route E — physical `ℓ_* > 0` σ-scale package         → exact finite Wightman energy
    Geometry — `ℝ⁴`-from-`ℂ` split + `4d+1d` fiber isolation (`R₅ → 0⁺` leaves `n = 0`)

  The remaining open inhabitation of pure `n = 0` continuum clustering is named once, as a
  `Prop`, instead of being rediscovered by frog-hop commentary.

  Route F (YM-21) — scale-free spine (`β_IR`, `γ_IR`, `a_IR`, golden UV) is imported from
  `ScaleFreeContinuumInhabitation` after this catalog; see that module for the inhabitation
  factorization through `ScaleFreeContinuumSchwingerLimit`.
-/

import PhysicsTree.Gauge.DimensionalSeparation4Plus1

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic Filter Topology

/-- **Named residual for the pure-`n = 0` continuum inhabitation.**
    This is the single hypothesis that still has to be discharged to finish unregulated
    flat-`ℝ⁴` Clay from the lattice-free spectral object — not a new obstacle, just the
    one already carried by `CanonicalContinuumSpectralYM.spectral_schwinger_converges`
    together with infrared clustering of the limiting `FaithfulJaffeWittenYMData`. -/
def Pure4DZeroModeInhabitation (g : CartanFamily) : Prop :=
  Nonempty (CanonicalContinuumSpectralYM g)

/-- **Assembled continuum package**: lattice-free spectral object whose Schwinger data is
    already the continuum `FaithfulJaffeWittenYMData` on `𝓢(ℝ⁴, ℂ)`. -/
structure AssembledContinuumYM (g : CartanFamily) where
  spectral : CanonicalContinuumSpectralYM g

/-- Extract the faithful continuum Schwinger data already sitting on the assembled object. -/
noncomputable def AssembledContinuumYM.schwingerData {g : CartanFamily}
    (A : AssembledContinuumYM g) : FaithfulJaffeWittenYMData g :=
  A.spectral.continuumSchwinger

/-- **Assembly Theorem AC-1 — Continuum spectral object closes faithful Clay.** -/
theorem assembled_continuum_closes_faithful_clay
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (A : AssembledContinuumYM g) :
    Nonempty (FaithfulJaffeWittenClayClosure g) :=
  (canonicalContinuumSpectralYM_closes_clay g hg A.spectral).1

/-- **Assembly Theorem AC-2 — Every faithful Schwinger datum closes Clay (YM-15).** -/
theorem assembled_faithful_data_closes_clay
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (F : FaithfulJaffeWittenYMData g) :
    Nonempty (FaithfulJaffeWittenClayClosure g) :=
  faithfulYM_closes_clay_with_o3_unitarity g hg F

/-- **Assembly Theorem AC-3 — Haar / Wilson constructive feed closes Clay (YM-18).** -/
theorem assembled_haar_wilson_closes_clay
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (YM : CanonicalYangMillsTheory g) :
    Nonempty (FaithfulJaffeWittenClayClosure g) :=
  (canonicalYM_provides_wightman_and_wilson_calculus g hg YM).1

/-- **Assembly Theorem AC-4 — Golden RG bridge derives a Wightman gap (YM-17).** -/
theorem assembled_golden_rg_derives_wightman_gap
    (g : CartanFamily) (B : GoldenMultiscaleRGBridge g) :
    ∃ W : WightmanYangMillsMassGap g,
      W.massGap = (-Real.log B.γ_IR) / B.a_IR ∧ 0 < W.massGap :=
  golden_multiscale_rg_derives_continuum_decay_and_wightman_gap g B

/-- **Assembly Theorem AC-5 — Physical `ℓ_* > 0` σ-scale exact Wightman energy (YM-16).** -/
theorem assembled_sigma_physical_exact_wightman
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {ellStar : ℝ} (hell : 0 < ellStar) (N : ℕ) :
    let P := sigmaPhysicalScaleOSPackage g hg ellStar hell N
    let W := OSReconstruction.reconstructWightman g P
    W.massGap = ((pureYMBeta0 g : ℝ) * (2 * Real.log phi)) / ellStar ∧
    0 < W.massGap ∧
    ∃ (hmem : OSReconstruction.physExcited P ∈ W.DomH),
      W.energyExpectation ⟨OSReconstruction.physExcited P, hmem⟩ =
        W.massGap * ‖OSReconstruction.physExcited P‖ ^ 2 :=
  sigma_physical_uv_scale_wightman_closure g hg hell N

/-- **Assembly Theorem AC-6 — Geometry already on the board (`ℝ⁴`/`ℂ` + `4d+1d`).**
    Composes YM-19 separations that do not depend on any open analytic estimate. -/
theorem assembled_geometry_separations :
    (dimKaluzaKlein = dimSpacetime + fib 2) ∧
    (∀ {R₅ pSq : ℝ} (n : ℕ), 0 < R₅ → 0 ≤ pSq → 1 ≤ n →
      1 / R₅ ≤ Real.sqrt (pSq + ((n : ℝ) / R₅) ^ 2)) ∧
    (∀ {t : ℝ} (n : ℕ), 0 < t → 1 ≤ n →
      Tendsto
        (fun R₅ : ℝ => Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0)) ∧
    (∀ f : PosTimeSchwartz4,
      reSchwartz f.1 + Complex.I • imSchwartz f.1 = f.1 ∧
      reSchwartz f.1 ∈ PosTimeSchwartz4 ∧
      imSchwartz f.1 ∈ PosTimeSchwartz4) := by
  refine ⟨fiber_r5_to_zero_isolates_4d_zero_mode.1,
          fiber_r5_to_zero_isolates_4d_zero_mode.2.1,
          fiber_r5_to_zero_isolates_4d_zero_mode.2.2, ?_⟩
  intro f
  exact ⟨(schwartz4_real_complex_separation f.1 (.refl ℝ EuclidSpacetime4) 0).1,
         (posTimeSchwartz4_real_complex_split f).1,
         (posTimeSchwartz4_real_complex_split f).2⟩

/-- **Master Assembly Catalog (`assembled_clay_routes_catalog`, YM-20)**:
    One theorem listing every compiled closure route and the unconditional geometry.
    Pure-`n = 0` inhabitation remains exactly `Pure4DZeroModeInhabitation g`
    (`Nonempty (CanonicalContinuumSpectralYM g)`), i.e. inhabiting the lattice-free
    continuum object whose Schwinger limit is already wired to faithful Clay closure. -/
theorem assembled_clay_routes_catalog (g : CartanFamily) (hg : isValidCompactSimple g) :
    (∀ F : FaithfulJaffeWittenYMData g, Nonempty (FaithfulJaffeWittenClayClosure g)) ∧
    (∀ S : CanonicalContinuumSpectralYM g, Nonempty (FaithfulJaffeWittenClayClosure g)) ∧
    (∀ YM : CanonicalYangMillsTheory g, Nonempty (FaithfulJaffeWittenClayClosure g)) ∧
    (∀ A : AssembledContinuumYM g, Nonempty (FaithfulJaffeWittenClayClosure g)) ∧
    (∀ B : GoldenMultiscaleRGBridge g,
      ∃ W : WightmanYangMillsMassGap g,
        W.massGap = (-Real.log B.γ_IR) / B.a_IR ∧ 0 < W.massGap) ∧
    (∀ {ellStar : ℝ} (hell : 0 < ellStar) (N : ℕ),
      (OSReconstruction.reconstructWightman g
        (sigmaPhysicalScaleOSPackage g hg ellStar hell N)).massGap =
          ((pureYMBeta0 g : ℝ) * (2 * Real.log phi)) / ellStar ∧
      0 < (OSReconstruction.reconstructWightman g
        (sigmaPhysicalScaleOSPackage g hg ellStar hell N)).massGap) ∧
    (dimKaluzaKlein = dimSpacetime + fib 2 ∧
      (∀ {R₅ pSq : ℝ} (n : ℕ), 0 < R₅ → 0 ≤ pSq → 1 ≤ n →
        1 / R₅ ≤ Real.sqrt (pSq + ((n : ℝ) / R₅) ^ 2)) ∧
      (∀ {t : ℝ} (n : ℕ), 0 < t → 1 ≤ n →
        Tendsto
          (fun R₅ : ℝ => Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds 0)) ∧
      (∀ f : PosTimeSchwartz4,
        reSchwartz f.1 + Complex.I • imSchwartz f.1 = f.1 ∧
        reSchwartz f.1 ∈ PosTimeSchwartz4 ∧
        imSchwartz f.1 ∈ PosTimeSchwartz4)) ∧
    (Pure4DZeroModeInhabitation g ↔ Nonempty (CanonicalContinuumSpectralYM g)) := by
  refine ⟨fun F => assembled_faithful_data_closes_clay g hg F,
          fun S => (canonicalContinuumSpectralYM_closes_clay g hg S).1,
          fun YM => assembled_haar_wilson_closes_clay g hg YM,
          fun A => assembled_continuum_closes_faithful_clay g hg A,
          fun B => assembled_golden_rg_derives_wightman_gap g B,
          ?_,
          assembled_geometry_separations,
          Iff.rfl⟩
  intro ellStar hell N
  have h := assembled_sigma_physical_exact_wightman g hg hell N
  exact ⟨h.1, h.2.1⟩

/-- Inhabiting the pure-`n = 0` continuum spectral object immediately yields faithful Clay
    closure — this is the assembly step that was being narrated around instead of stated. -/
theorem pure4d_zero_mode_inhabitation_closes_clay
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (h : Pure4DZeroModeInhabitation g) :
    Nonempty (FaithfulJaffeWittenClayClosure g) := by
  obtain ⟨S⟩ := h
  exact (canonicalContinuumSpectralYM_closes_clay g hg S).1

end PhysicsTree.Gauge
