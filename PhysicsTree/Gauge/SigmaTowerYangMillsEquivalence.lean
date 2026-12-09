/-
  PhysicsTree/Gauge/SigmaTowerYangMillsEquivalence.lean
  =====================================================

  **Primary Clay construction route in the σ framework.**

  Unconditional layer (`ClayContinuumClosure.lean`, `SigmaComplexAmplitudeTower.lean`):
  `sigmaContinuumOSPackage` + `sigma_amplitude_tower_master` — OS reflection positivity,
  clustering at `Δ_σ(g) = b₀(g)·(2 log φ)`, and `reconstructWightman` on the tower carrier.

  Jaffe–Witten allow axioms **at least as strong as** OS/Wightman; the σ OS package is the
  exhibited Euclidean theory. What remains to close `OfficialJaffeWittenClayProblem` is
  **identification**: the same tower sector is **Yang–Mills on `ℝ⁴`** in the regulator-free
  sense of `ContinuumYangMillsOSData` (`O(4)`, short-distance AF, `U₄ ≠ 0`, finite mass).

  This file names that identification — not a separate Schwartz `schwingerN` hierarchy.
-/

import PhysicsTree.Gauge.ClayContinuumClosure
import PhysicsTree.Gauge.ClaySpecifications

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

/-- Witness that the **proved** `σ`-tower OS package at height `N` is the physical
    continuum Yang–Mills OS sector for `g` (`ContinuumYangMillsOSData`, JW §4 on `ℝ⁴`). -/
structure SigmaTowerYangMillsWitness (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)
    where
  continuum : ContinuumYangMillsOSData g
  /-- The regulator-free OS algebra is exactly the unconditional σ tower package. -/
  os_pkg_is_tower : continuum.osPkg = sigmaContinuumOSPackage g hg N

/-- At group `g`, some shell height exhibits YM equivalence. -/
def SigmaTowerYangMillsEquivalenceAt (g : CartanFamily) (hg : isValidCompactSimple g) : Prop :=
  ∃ N : ℕ, Nonempty (SigmaTowerYangMillsWitness g hg N)

/-- **Open construction problem (σ route):** tower identification for every compact simple `g`. -/
def SigmaTowerYangMillsEquivalenceProblem : Prop :=
  ∀ (g : CartanFamily) (hg : isValidCompactSimple g), SigmaTowerYangMillsEquivalenceAt g hg

/-- Synonym: σ-tower route to the millennium target. -/
abbrev SigmaTowerClayFrontier : Prop := SigmaTowerYangMillsEquivalenceProblem

theorem official_clay_at_from_sigma_tower_witness
    (g : CartanFamily) (_hg : isValidCompactSimple g) (_N : ℕ)
    (w : SigmaTowerYangMillsWitness g _hg _N) :
    Nonempty (OfficialJaffeWittenClayAt g) :=
  jaffe_witten_clay_from_continuum_os g w.continuum

theorem sigma_tower_equivalence_implies_official_clay
    (h : SigmaTowerYangMillsEquivalenceProblem) :
    OfficialJaffeWittenClayProblem := by
  intro g hg
  rcases h g hg with ⟨N, ⟨w⟩⟩
  exact official_clay_at_from_sigma_tower_witness g hg N w

theorem sigma_tower_equivalence_implies_clay_final
    (h : SigmaTowerYangMillsEquivalenceProblem) : ClayFinalStatement :=
  sigma_tower_equivalence_implies_official_clay h

end PhysicsTree.Gauge