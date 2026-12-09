/-
  PhysicsTree/Gauge/SigmaTowerClayProgram.lean
  ============================================

  **σ-tower Clay program** — map of what is proved vs the single open identification step.

  **Unconditional (every valid `g`, every shell `N`):** `sigma_amplitude_tower_master` —
  OS + Wightman mass gap on `SigmaObsSpace N` with `Δ_σ(g) = b₀(g)·(2 log φ)`.

  **Open (discharges Clay):** `SigmaTowerYangMillsEquivalenceProblem` — prove
  `SigmaTowerYangMillsWitness` (tower OS package = physical `ContinuumYangMillsOSData`).

  Equivalence is `sigma_tower_ym_equivalence` in `SigmaTowerYmEquivalence.lean`
  (`sigmaTowerContinuumOSData`). Plumbing: `sigma_tower_ym_plumbing`.
-/

import PhysicsTree.Gauge.SigmaComplexAmplitudeTower
import PhysicsTree.Gauge.SigmaTowerYangMillsEquivalence
import PhysicsTree.Gauge.SigmaTowerYmEquivalence
import PhysicsTree.Gauge.ClaySpecifications
import PhysicsTree.Gauge.JaffeWittenChecklist

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic
open JaffeWittenChecklist

noncomputable abbrev sigmaSpineMass (g : CartanFamily) : ℝ := sigmaCasimirMassGap g

noncomputable abbrev scaleFreeSpineMass (g : CartanFamily) : ℝ := scaleFreeMassGap g

theorem sigma_and_scalefree_spine_masses_pos (g : CartanFamily) (hg : isValidCompactSimple g) :
    0 < sigmaSpineMass g ∧ 0 < scaleFreeSpineMass g :=
  ⟨sigmaCasimirMassGap_pos g hg, (scaleFreeMassGap_pos g hg).1⟩

theorem sigma_tower_unconditional (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) :
    sigmaAmplitudeTowerMaster g hg N :=
  sigma_amplitude_tower_master g hg N

theorem official_clay_from_sigma_tower_witness
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)
    (w : SigmaTowerYangMillsWitness g hg N) :
    Nonempty (OfficialJaffeWittenClayAt g) :=
  official_clay_at_from_sigma_tower_witness g hg N w

/-- **Program statement:** proved σ facts + tower YM equivalence ⇒ official Clay at `g`. -/
theorem sigma_program_master (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) :
    sigmaAmplitudeTowerMaster g hg N ∧
      (SigmaTowerYangMillsEquivalenceAt g hg → Nonempty (OfficialJaffeWittenClayAt g)) := by
  refine ⟨sigma_amplitude_tower_master g hg N, ?_⟩
  intro hEq
  obtain ⟨N', ⟨w⟩⟩ := hEq
  exact official_clay_from_sigma_tower_witness g hg N' w

theorem sigma_program_master_global
    (h : SigmaTowerYangMillsEquivalenceProblem) :
    OfficialJaffeWittenClayProblem :=
  sigma_tower_equivalence_implies_official_clay h

theorem sigma_program_from_identification
    (h : SigmaTowerYmIdentificationProblem) :
    OfficialJaffeWittenClayProblem :=
  sigma_tower_identification_implies_official_clay h

theorem sigma_plumbing_unconditional (g : CartanFamily) (hg : isValidCompactSimple g) :
    SigmaTowerYmPlumbing g hg :=
  sigma_tower_ym_plumbing g hg

theorem official_clay_from_continuum_os_data
    (g : CartanFamily) (_hg : isValidCompactSimple g) (C : ContinuumYangMillsOSData g) :
    Nonempty (OfficialJaffeWittenClayAt g) :=
  jaffe_witten_clay_from_continuum_os g C

end PhysicsTree.Gauge