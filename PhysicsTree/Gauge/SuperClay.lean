/-
  PhysicsTree/Gauge/SuperClay.lean

  The Jaffe–Witten core stays the four fields of `OfficialJaffeWittenClayAt`.
  `SuperClayAt` stores that package and the facts proved on this branch:
  the curvature profile and its screened version are indefinite, the short-distance
  identity is exact, no shell endomorphism reproduces `G`, the curvature-energy
  product is the finite table, the shell shift contracts, the positive shell form
  decays, real-link Poincaré transport preserves the character, disjoint plaquettes
  commute, plaquette entries are finite, the identity character is not `G(1/2)`,
  the shell and counting ratios differ, the identity Wilson character does not
  decay with area, the shell masses are isolated, and a boost fixes shell vectors.
  The link holonomy is an integer in a finite matrix group, while the gauge
  algebra has dimension at least 3. The stress density ignores the point.
  No rank-one kernel reproduces `G`. Shell rotations and zero-momentum
  translations fix the shell vector. The Wilson continuum limit is a hypothesis.
-/

import PhysicsTree.Gauge.ClayCarrierClosure
import PhysicsTree.Gauge.ReaderGaps

namespace PhysicsTree.Gauge

open PhysicsTree.Core

structure SuperClayAt (g : CartanFamily) where
  clay : OfficialJaffeWittenClayAt g
  gramDetNeg :
    sigmaTowerCurvatureTwoPoint g 0 ^ 2 - sigmaTowerCurvatureTwoPoint g (1 / 2) ^ 2 < 0
  screenedGramDetNeg :
    screenedCurvature g 0 ^ 2 - screenedCurvature g (screenedRadius g) ^ 2 < 0
  shortDistanceExact :
    ∀ r : ℝ, 0 < r → r < 1 →
      r ^ 8 * (Real.log (1 / r)) ^ 2 * sigmaTowerCurvatureTwoPoint g r = (pureYMBeta0 g : ℝ)
  noEndomorphism :
    ∀ N : ℕ, ¬ ∃ A : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N,
      ∀ r : ℝ, 0 < r → r < 1 →
        (sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) (A ((1 : ℂ), 0))).re =
          sigmaTowerCurvatureTwoPoint g r
  operatorProduct :
    ∀ N n : ℕ, 1 ≤ n →
      curvatureEnd (N := N) * curvatureEnd = 0 ∧
        curvatureEnd * (sigmaEnergyEnd g N) ^ n = 0 ∧
        (sigmaEnergyEnd g N) ^ n * curvatureEnd =
          (((sigmaModeMass g 0 : ℝ) : ℂ) ^ n) • curvatureEnd
  shiftNotUnitary :
    ∀ (N : ℕ) (t : ℝ), 0 < t →
      sigmaShiftLM g N t (sigmaShellVec (0 : Fin (N + 1))) =
          ((Real.exp (-t * sigmaModeMass g 0) : ℝ) : ℂ) • sigmaShellVec 0 ∧
        Real.exp (-t * sigmaModeMass g 0) < 1 ∧
        sigmaOSInner (sigmaShiftLM g N t (sigmaShellVec (0 : Fin (N + 1))))
            (sigmaShiftLM g N t (sigmaShellVec 0)) ≠
          sigmaOSInner (sigmaShellVec (0 : Fin (N + 1))) (sigmaShellVec 0)
  positiveForm :
    (∀ (N : ℕ) (t : ℝ) (x : SigmaObsSpace N), 0 ≤ positiveDecayForm g N t x) ∧
      (∀ (N : ℕ) (x : SigmaObsSpace N),
        positiveDecayForm g N 0 x =
          (pureYMBeta0 g : ℝ) * ∑ k : Fin (N + 1), Complex.normSq (x.2 k)) ∧
      (∀ (N : ℕ) (x : SigmaObsSpace N),
        Filter.Tendsto (fun t : ℝ => positiveDecayForm g N t x) Filter.atTop (nhds 0))
  characterScalar :
    ∀ (a : EuclidSpacetime4) (axis : Fin 3) (γ β : ℝ),
      γ ^ 2 * (1 - β ^ 2) = 1 →
      ∀ (R : Fin 3 → Fin 3 → ℝ), IsSpatialRotation R →
        ∀ (c : RConn) (ℓ : RLink),
          linkCharacter ((translateRConn a c) (translateRLink a ℓ)) = linkCharacter (c ℓ) ∧
            linkCharacter ((boostRConn axis γ β c) (boostRLink axis γ β ℓ)) =
              linkCharacter (c ℓ) ∧
            linkCharacter ((rotateRConn R c) (rotateRLink R ℓ)) = linkCharacter (c ℓ)
  supportCommutator :
    ∀ (c : QConn) (ℓ : QLink),
      (∃ j, ℓ = plaquetteLinks timeShiftQ 2 3 j) →
        plaquetteHolonomy (bumpConn ℓ c) originQ 0 1 = plaquetteHolonomy c originQ 0 1
  plaquetteFinite :
    ∀ (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4),
      (plaquetteHolonomy c q μ ν).a < 5 ∧ (plaquetteHolonomy c q μ ν).b < 5 ∧
        (plaquetteHolonomy c q μ ν).c < 5 ∧ (plaquetteHolonomy c q μ ν).d < 5 ∧
        allMat2F5.length = 625 ∧
        plaquetteHolonomy 0 q μ ν = idMat2F5 ∧
        ((plaquetteHolonomy 0 q μ ν).a : ℤ) + (plaquetteHolonomy 0 q μ ν).d = 2
  identityCharacterNeProfile :
    (2 : ℝ) ≠ sigmaTowerCurvatureTwoPoint g (1 / 2)
  spectraDistinct :
    sigmaModeMass g 1 / sigmaModeMass g 0 ≠
      ((excitedConn 2).support.card : ℝ) / ((excitedConn 1).support.card : ℝ)
  wilsonCharacterConstant :
    ¬ Filter.Tendsto (fun k : ℕ => (matTrace (rectangleHolonomy 0 k k) : ℝ))
      Filter.atTop (nhds 0)
  isolatedShellMasses :
    sigmaModeMass g 0 = sigmaCasimirMassGap g ∧
      0 < sigmaModeMass g 0 ∧
      sigmaModeMass g 0 < sigmaModeMass g 1
  boostFixesShells :
    ∀ (N : ℕ) (γ β : ℝ) (s : LocalizedTower N),
      (jointBoost N γ β s).global = s.global
  finiteHolonomyConnection :
    ∀ (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4),
      (∃ n : ℤ, c (q, μ) = n) ∧
        binaryIcosahedral2I.length = 120 ∧
        (plaquetteHolonomy c q μ ν).a < 5 ∧
        (plaquetteHolonomy c q μ ν).b < 5 ∧
        (plaquetteHolonomy c q μ ν).c < 5 ∧
        (plaquetteHolonomy c q μ ν).d < 5 ∧
        (isValidCompactSimple g → 3 ≤ lieDim g)
  stressIgnoresPoint :
    ∀ (N : ℕ) (s s' : StressSample N), s.weight = s'.weight →
      ∀ μ ν : Fin 4, stressAt g N s μ ν = stressAt g N s' μ ν
  stressOffDiagonal :
    ∀ (N : ℕ) (s : StressSample N) (μ ν : Fin 4), μ ≠ ν → stressAt g N s μ ν = 0
  stressVacuumZero :
    ∀ (N : ℕ) (s : StressSample N) (μ ν : Fin 4),
      sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ))
        (stressAt g N s μ ν ((1 : ℂ), (0 : Fin (N + 1) → ℂ))) = 0
  rankOneKernel :
    ∀ f : EuclidSpacetime4 → ℂ,
      (∀ x : EuclidSpacetime4, star (f x) * f x = ((pureYMBeta0 g : ℝ) : ℂ)) →
        (∀ x y : EuclidSpacetime4, 0 < ‖x - y‖ → ‖x - y‖ < 1 →
          star (f x) * f y = ((sigmaTowerCurvatureTwoPoint g ‖x - y‖ : ℝ) : ℂ)) →
          False
  shellRotationIdentity :
    ∀ (hg : isValidCompactSimple g) (N : ℕ)
      (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) (x : SigmaObsSpace N),
      (sigmaTowerContinuumOSData g hg N).rotateObsPlus R x = x
  zeroMomentumTranslationFixes :
    ∀ (N : ℕ) (a : Fin 4 → ℝ) (x : SigmaObsSpace N),
      (jointTranslate a { global := x, momentum := zeroMomentum }).global = x
  wilsonRouteRequiresData :
    ∀ W : WilsonContinuumLimitData g, Nonempty (OfficialJaffeWittenClayAt g)

noncomputable def sigmaTowerSuperClay (g : CartanFamily) (hg : isValidCompactSimple g) :
    SuperClayAt g where
  clay := Classical.choice
    (jaffe_witten_clay_from_continuum_os g (sigmaTowerContinuumOSData g hg 0))
  gramDetNeg := curvature_gram_det_neg g hg
  screenedGramDetNeg := screened_gram_det_neg g hg
  shortDistanceExact := fun r hr0 hr1 => curvature_singularity_exact g hr0 hr1
  noEndomorphism := fun N => no_endomorphism_matches_curvature_profile g hg N
  operatorProduct := curvature_energy_products g
  shiftNotUnitary := shell_shift_not_unitary g hg
  positiveForm :=
    ⟨fun N t x => positiveDecayForm_nonneg g hg N t x,
      fun N x => positiveDecayForm_coeff g N x,
      fun N x => positiveDecayForm_tendsto_zero g hg N x⟩
  characterScalar := link_character_scalar_under_poincare
  supportCommutator := timelike_support_commutes
  plaquetteFinite := plaquette_entries_finite
  identityCharacterNeProfile := wilson_vacuum_coefficient_ne_profile g hg
  spectraDistinct := spectra_ratio_distinct g hg
  wilsonCharacterConstant := rectangle_trace_not_area_decay
  isolatedShellMasses := shell_masses_isolated g hg
  boostFixesShells := boost_fixes_shell_carrier
  finiteHolonomyConnection := connection_not_continuum_curvature g
  stressIgnoresPoint := stress_ignores_point g
  stressOffDiagonal := stress_off_diagonal g
  stressVacuumZero := stress_vacuum_zero g
  rankOneKernel := no_rank_one_pointwise_kernel g hg
  shellRotationIdentity := shell_rotation_identity g
  zeroMomentumTranslationFixes := zero_momentum_translation_fixes
  wilsonRouteRequiresData := wilson_route_requires_data g

def SuperClayProblem : Prop :=
  ∀ g : CartanFamily, isValidCompactSimple g → Nonempty (SuperClayAt g)

theorem sigma_tower_closes_super_clay : SuperClayProblem :=
  fun g hg => ⟨sigmaTowerSuperClay g hg⟩

end PhysicsTree.Gauge
