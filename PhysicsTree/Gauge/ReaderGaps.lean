/-
  PhysicsTree/Gauge/ReaderGaps.lean

  The remaining Yang–Mills reader gaps, as exact statements on the carriers
  that exist. The link datum is an integer, the plaquette is a finite matrix,
  and the gauge algebra has dimension at least 3. The stress density ignores
  the point, vanishes off the diagonal, and kills the vacuum. No rank-one
  kernel reproduces `G`. A Euclidean isometry acts as the identity on shell
  vectors, and a zero-momentum translation fixes them. The Wilson continuum
  limit is an extra hypothesis.
-/

import PhysicsTree.Gauge.ClayCarrierClosure

namespace PhysicsTree.Gauge

open PhysicsTree.Core

theorem link_holonomy_integer (c : QConn) (ℓ : QLink) : ∃ n : ℤ, c ℓ = n :=
  ⟨c ℓ, rfl⟩

theorem connection_not_continuum_curvature (g : CartanFamily) (c : QConn)
    (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    (∃ n : ℤ, c (q, μ) = n) ∧
      binaryIcosahedral2I.length = 120 ∧
      (plaquetteHolonomy c q μ ν).a < 5 ∧
      (plaquetteHolonomy c q μ ν).b < 5 ∧
      (plaquetteHolonomy c q μ ν).c < 5 ∧
      (plaquetteHolonomy c q μ ν).d < 5 ∧
      (isValidCompactSimple g → 3 ≤ lieDim g) := by
  have h := plaquette_entries_finite c q μ ν
  exact ⟨link_holonomy_integer c (q, μ), binary_icosahedral_2I_order_and_center.2.1,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, valid_lieDim_ge_three g⟩

theorem stress_ignores_point (g : CartanFamily) (N : ℕ) (s s' : StressSample N)
    (h : s.weight = s'.weight) (μ ν : Fin 4) :
    stressAt g N s μ ν = stressAt g N s' μ ν :=
  stressAt_ignores_point g N s s' h μ ν

theorem stress_off_diagonal (g : CartanFamily) (N : ℕ) (s : StressSample N)
    (μ ν : Fin 4) (h : μ ≠ ν) :
    stressAt g N s μ ν = 0 :=
  stressAt_off_diag g N s h

theorem stress_vacuum_zero (g : CartanFamily) (N : ℕ) (s : StressSample N) (μ ν : Fin 4) :
    sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ))
      (stressAt g N s μ ν ((1 : ℂ), (0 : Fin (N + 1) → ℂ))) = 0 :=
  stress_vacuum_sandwich g N s μ ν

theorem shell_rotation_identity (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) (x : SigmaObsSpace N) :
    (sigmaTowerContinuumOSData g hg N).rotateObsPlus R x = x :=
  sigmaTower_rotateObsPlus_id g hg N R x

theorem zero_momentum_translation_fixes (N : ℕ) (a : Fin 4 → ℝ) (x : SigmaObsSpace N) :
    (jointTranslate a { global := x, momentum := zeroMomentum }).global = x := by
  simp [jointTranslate, scaleGlobal, translationPhase_zero, one_mul]

theorem wilson_route_requires_data (g : CartanFamily) (W : WilsonContinuumLimitData g) :
    Nonempty (OfficialJaffeWittenClayAt g) :=
  jaffe_witten_clay_from_wilson_rg g W

end PhysicsTree.Gauge
