/-

  PhysicsTree/Gauge/ClaySpecifications.lean

  ========================================



  **Start here for Yang–Mills Clay specifications.**



  This module is the map of the Clay names that remain. The discharge is `sigma_tower_closes_clay_final`.
  The Schwartz hierarchy and the shell-limit modules have been removed.



  | File | Role |

  |------|------|

  | **`ClaySpecification.lean`** | Shared geometry (`EuclidSpacetime4`, `timeReflection4`) and **abstract** `OsterwalderSchraderYM` / `WightmanYangMillsMassGap` types; proved Wilson reflection positivity, gap⇒decay, `b₀(g)`. Legacy existence phrase `ContinuumYangMillsExistence` (no Schwartz, no `U₄`). |

  | **`ClayContinuumClosure.lean`** | Types `ContinuumYangMillsOSData` and `OfficialJaffeWittenClayAt`. The σ-tower inhabits the first and `sigma_tower_closes_clay_final` proves `OfficialJaffeWittenClayProblem`. |

  | **`SigmaComplexAmplitudeTower.lean`** | Master theorem of proved physics on the tower: OS data, the `ℝ⁴` return layer, the composite box, and continuum OS closure. |

  | **`SigmaTowerYangMillsEquivalence.lean`** | Tower OS = `ContinuumYangMillsOSData` witness type; `sigma_tower_equivalence_implies_official_clay`. |

  | **`SigmaTowerYmEquivalence.lean`** | **The discharge.** `sigmaTowerContinuumOSData` and `sigma_tower_closes_clay_final`. |

  | **`SigmaTowerClayProgram.lean`** | Bundles unconditional `sigma_amplitude_tower_master` with the equivalence frontier (`sigma_program_master`). |

  | **`FrameworkFourSpecifications.lean`** | Four bullets of the closure sentence (generator, Θ, σ-Wightman mass, fiber zero-mode), corollary of the master tower. Not a second existence claim. |



  **Canonical Clay statement, proved:** `ClayFinalStatement` by `sigma_tower_closes_clay_final`

  in `SigmaTowerYmEquivalence.lean`. Human write-up: `docs/CLAY.md` and

  `docs/what_the_lean_code_claims.pdf`. `clay_millennium_reduction_theorem` is the

  implication from supplied data, not a second unproved existence claim.



  No `sorry`. No custom axioms in the closure implications below.

-/



import PhysicsTree.Gauge.ClaySpecification

import PhysicsTree.Gauge.ClayContinuumClosure



namespace PhysicsTree.Gauge



open PhysicsTree.Core



/-- **Final Clay millennium statement** — public name for the CMI target (Jaffe–Witten §4). -/

abbrev ClayFinalStatement : Prop := OfficialJaffeWittenClayProblem



/-- Synonym kept for older references. -/

abbrev ClayMillenniumTarget : Prop := ClayFinalStatement



/-- Per-group existence of an official Jaffe–Witten solution package on `ℝ⁴`. -/

abbrev ClayMillenniumAt (g : CartanFamily) : Prop := Nonempty (OfficialJaffeWittenClayAt g)



/-- Weaker early formalization (abstract OS×Wightman only). -/

abbrev ClayLegacyExistenceStatement : Prop := ContinuumYangMillsExistence



/-- Unfolding of `ClayFinalStatement` for readers and `#check`. -/

theorem clay_final_statement :

    ClayFinalStatement ↔

      ∀ (g : CartanFamily), isValidCompactSimple g → ClayMillenniumAt g :=

  Iff.rfl



/-- Continuum OS data at one group ⇒ official Clay at that group. -/

theorem clay_constructing_continuum_os_data_suffices

    (g : CartanFamily) (C : ContinuumYangMillsOSData g) : ClayMillenniumAt g :=

  jaffe_witten_clay_from_continuum_os g C



/-- Wilson lattice continuum limit data ⇒ official Clay. -/

theorem clay_wilson_continuum_limit_suffices (g : CartanFamily)

    (W : WilsonContinuumLimitData g) : ClayMillenniumAt g :=

  jaffe_witten_clay_from_wilson_rg g W



/-- **Proved reduction:** continuum OS data, including the σ-tower term, reconstructs the official package.
    The Wilson lattice route is an implication from a hypothesis, not the discharge. -/

theorem clay_millennium_reduction_theorem :

    (∀ (g : CartanFamily) (C : ContinuumYangMillsOSData g), ClayMillenniumAt g) ∧

      (∀ (g : CartanFamily) (W : WilsonContinuumLimitData g), ClayMillenniumAt g) :=

  ⟨clay_constructing_continuum_os_data_suffices,

   clay_wilson_continuum_limit_suffices⟩



/-- Continuum OS data reconstructs the official Clay package. -/

theorem clay_specifications_closure_implications :

    ∀ (g : CartanFamily) (C : ContinuumYangMillsOSData g),

      Nonempty (OfficialJaffeWittenClayAt g) :=

  jaffe_witten_clay_from_continuum_os



/-- info: 'PhysicsTree.Gauge.clay_millennium_reduction_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/

#guard_msgs in

#print axioms clay_millennium_reduction_theorem



end PhysicsTree.Gauge
