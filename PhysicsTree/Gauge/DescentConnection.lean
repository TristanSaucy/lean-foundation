/-
  PhysicsTree/Gauge/DescentConnection.lean

  The way down from the continuum object. The substitution trace is the weight
  of fiber mode `0`, and that mode is `curvatureEnd`. Sending the fiber radius
  to `0` leaves the composite `ℝ⁴`, which exists because `4` is not Fibonacci:
  `4 = 3 + 1`. The spin cover `2I` uses that same fiber count. Parallel
  transport on the resulting base is a `2I` link, and its curvature is the
  face.

  The identity face is not the character-`2` sector, and its character is not
  the two-point of the operator that survived the fiber limit. This file does
  not take a logarithm of a link.
-/

import PhysicsTree.Gauge.ContinuumConnection
import PhysicsTree.Gauge.ContinuumReduction
import PhysicsTree.Gauge.HolographicClosure
import PhysicsTree.Gauge.McKayGaugeClosure

namespace PhysicsTree.Gauge

open PhysicsTree.Analytic PhysicsTree.Core PhysicsTree.Spacetime

theorem zeckendorf_cover_of_missing_four :
    (∀ n : ℕ, fib n ≠ 4) ∧
      dimSpacetime = dimSpace + dimTime ∧
      zeckIndices dimSpacetime = [4, 2] :=
  ⟨four_not_fibonacci, spacetime_eq_space_add_time.2.2.2.1,
    spacetime_eq_space_add_time.2.2.2.2⟩

theorem spin_cover_uses_fiber :
    binaryIcosahedral2I.length = 2 * icosVertices.length * dimKaluzaKlein :=
  binary_icosahedral_eq_icoshell_cover

theorem surviving_operator_is_substitution_trace (t R : ℝ) {N : ℕ} :
    fiberModeEnd (N := N) t R 0 = curvatureEnd ∧
      phi + psi = fiberWeight t R 0 :=
  ⟨fiberModeEnd_zero t R, (trace_eq_golden_sum_and_fiber_weight t R).2⟩

theorem descent_base_is_composite_r4 :
    dimKaluzaKlein = dimSpacetime + fib 2 ∧
      dimSpacetime = dimSpace + dimTime ∧
      (∀ n : ℕ, fib n ≠ 4) :=
  ⟨fiber_reduction_isolates_r4.1, spacetime_eq_space_add_time.2.2.2.1,
    four_not_fibonacci⟩

theorem golden_boost_moves_coordinates_not_shells (N : ℕ) (s : LocalizedTower N)
    (k0 k1 k2 k3 : ℝ) :
    minkowskiSq (phi * (k0 - Real.sqrt (1 - psi ^ 2) * k3)) k1 k2
        (phi * (k3 - Real.sqrt (1 - psi ^ 2) * k0)) =
      minkowskiSq k0 k1 k2 k3 ∧
      (jointBoost N phi (Real.sqrt (1 - psi ^ 2)) s).global = s.global :=
  ⟨substitution_boost_preserves_minkowski k0 k1 k2 k3, golden_boost_fixes_shells N s⟩

theorem face_is_transport_curvature (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    plaquetteHolonomy c q μ μ = idMat2F5 ∧
      plaquetteHolonomy c q ν μ = invMat2F5 (plaquetteHolonomy c q μ ν) :=
  ⟨plaquette_face_identity c q μ, plaquette_face_inverse c q μ ν⟩

theorem flat_sector_is_not_identity_face :
    (∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
        if plaquetteLinkHol u1 u2 u3 u4 = idMat2F5 then (1 : ℝ) else 0) <
      (∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
        if matTrace (plaquetteLinkHol u1 u2 u3 u4) = 2 then (1 : ℝ) else 0) := by
  rw [identity_assignment_count, flat_assignment_count]
  nlinarith

theorem identity_face_character_ne_surviving_two_point
    (g : CartanFamily) (hg : isValidCompactSimple g) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    ((plaquetteHolonomy 0 q μ ν).a : ℤ) + (plaquetteHolonomy 0 q μ ν).d = 2 ∧
      (2 : ℝ) ≠ sigmaTowerCurvatureTwoPoint g (1 / 2) :=
  ⟨plaquette_vacuum_character q μ ν, wilson_vacuum_coefficient_ne_profile g hg⟩

end PhysicsTree.Gauge
