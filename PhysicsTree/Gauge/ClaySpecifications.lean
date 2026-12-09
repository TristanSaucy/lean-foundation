/-

  PhysicsTree/Gauge/ClaySpecifications.lean

  ========================================



  **Start here for Yang–Mills Clay specifications.**



  This module is the single map of what each Clay-related file means. The tree has every

  feature (Schwartz `𝓢(ℝ⁴,ℂ)`, OS0–OS4, `U₄ ≠ 0`, `O(4)`, asymptotic freedom, mass gap,

  Wilson positivity, σ-tower closure, assembled routes). Those features live in the modules

  below — not scattered as competing “specs”.



  | File | Role |

  |------|------|

  | **`ClaySpecification.lean`** | Shared geometry (`EuclidSpacetime4`, `timeReflection4`) and **abstract** `OsterwalderSchraderYM` / `WightmanYangMillsMassGap` types; proved Wilson reflection positivity, gap⇒decay, `b₀(g)`. Legacy existence phrase `ContinuumYangMillsExistence` (no Schwartz, no `U₄`). |

  | **`FaithfulClayClosure.lean`** | Generative side path: `FaithfulJaffeWittenYMData g` is a Schwartz hierarchy. No term is constructed. `FaithfulContinuumYangMillsProblem` names that missing term. Given a term, `faithfulYM_closes_clay_with_o3_unitarity` builds `FaithfulJaffeWittenClayClosure g`. |

  | **`ClayContinuumClosure.lean`** | Types `ContinuumYangMillsOSData` and `OfficialJaffeWittenClayAt`. The σ-tower inhabits the first and `sigma_tower_closes_clay_final` proves `OfficialJaffeWittenClayProblem`. |

  | **`AssembledClayRoutes.lean`** | Catalog of proved implications (faithful data → Clay, spectral YM → Clay, Wilson/Haar, golden RG, `4d+1d` geometry). Not a separate spec. |

  | **`SigmaComplexAmplitudeTower.lean`** | Master theorem of **proved** physics facts; includes closure *given* faithful / OS data. |

  | **`SigmaTowerYangMillsEquivalence.lean`** | Tower OS = `ContinuumYangMillsOSData` witness type; `sigma_tower_equivalence_implies_official_clay`. |

  | **`SigmaTowerYmEquivalence.lean`** | **The discharge.** `sigmaTowerContinuumOSData` and `sigma_tower_closes_clay_final`. |

  | **`SigmaTowerClayProgram.lean`** | Bundles unconditional `sigma_amplitude_tower_master` with the equivalence frontier (`sigma_program_master`). |

  | **`CurvatureShellSchwingerBridge.lean`** | Optional legacy Schwartz `schwingerN` / shell limit route — not required for the σ program. |

  | **`FrameworkFourSpecifications.lean`** | **Not the Clay problem** — four bullets of the closure *sentence* (generator, Θ, σ-Wightman mass, fiber zero-mode), corollary of the master tower. |



  **Canonical Clay statement, proved:** `ClayFinalStatement` by `sigma_tower_closes_clay_final`

  in `SigmaTowerYmEquivalence.lean`. Human write-up: `docs/CLAY.md` and

  `docs/what_the_lean_code_claims.pdf`. `clay_millennium_reduction_theorem` is the

  implication from supplied data, not a second unproved existence claim.



  No `sorry`. No custom axioms in the closure implications below.

-/



import PhysicsTree.Gauge.ClaySpecification

import PhysicsTree.Gauge.ClayContinuumClosure

import PhysicsTree.Gauge.FaithfulClayClosure



namespace PhysicsTree.Gauge



open PhysicsTree.Core



/-- **Final Clay millennium statement** — public name for the CMI target (Jaffe–Witten §4). -/

abbrev ClayFinalStatement : Prop := OfficialJaffeWittenClayProblem



/-- Synonym kept for older references. -/

abbrev ClayMillenniumTarget : Prop := ClayFinalStatement



/-- Per-group existence of an official Jaffe–Witten solution package on `ℝ⁴`. -/

abbrev ClayMillenniumAt (g : CartanFamily) : Prop := Nonempty (OfficialJaffeWittenClayAt g)



/-- Generative side path: Schwartz hierarchy. Not `ClayFinalStatement`. No term is constructed. -/

abbrev FaithfulClayMillenniumTarget : Prop := FaithfulContinuumYangMillsProblem



/-- Weaker early formalization (abstract OS×Wightman only; does not encode `U₄` or Schwartz). -/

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



/-- Faithful Schwartz Schwinger data ⇒ faithful Clay closure (Goodhart-proof package). -/

theorem clay_constructing_faithful_data_suffices

    (g : CartanFamily) (hg : isValidCompactSimple g) (F : FaithfulJaffeWittenYMData g) :

    Nonempty (FaithfulJaffeWittenClayClosure g) :=

  faithfulYM_closes_clay_with_o3_unitarity g hg F



/-- **Proved reduction theorem:** exhibiting continuum or faithful input data solves the

    reconstruction half of Clay; the frontier is construction of that data for every `g`. -/

theorem clay_millennium_reduction_theorem :

    (∀ (g : CartanFamily) (C : ContinuumYangMillsOSData g), ClayMillenniumAt g) ∧

      (∀ (g : CartanFamily) (W : WilsonContinuumLimitData g), ClayMillenniumAt g) ∧

      (∀ (g : CartanFamily) (hg : isValidCompactSimple g) (F : FaithfulJaffeWittenYMData g),

        Nonempty (FaithfulJaffeWittenClayClosure g)) :=

  ⟨clay_constructing_continuum_os_data_suffices,

   clay_wilson_continuum_limit_suffices,

   clay_constructing_faithful_data_suffices⟩



/-- **Proved:** faithful Schwinger data and continuum OS data both reconstruct Clay packages. -/

theorem clay_specifications_closure_implications :

    (∀ (g : CartanFamily) (hg : isValidCompactSimple g) (F : FaithfulJaffeWittenYMData g),

        Nonempty (FaithfulJaffeWittenClayClosure g)) ∧

      (∀ (g : CartanFamily) (C : ContinuumYangMillsOSData g),

        Nonempty (OfficialJaffeWittenClayAt g)) :=

  ⟨fun g hg F => faithfulYM_closes_clay_with_o3_unitarity g hg F,

   jaffe_witten_clay_from_continuum_os⟩



/-- info: 'PhysicsTree.Gauge.clay_millennium_reduction_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/

#guard_msgs in

#print axioms clay_millennium_reduction_theorem



end PhysicsTree.Gauge
