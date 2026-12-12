/-
  PhysicsTree/Gauge/PsiPartition.lean

  One transfer channel, summed over every separation, closes on itself.
  `∑_r (ψ²)^r = 1 / (1 - ψ²) = φ`, because `1 - ψ² = φ⁻¹`.
  The expanding root is the sum of all the contraction powers.

  The identity plaquette has character `2` and defect `0`. This sum is not
  the sum of `e^{-S(A)}` over every `2I` connection.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import PhysicsTree.Gauge.PsiWeightedLoop

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

def plaquetteDefect (χ : ℤ) : ℝ :=
  if χ = 2 then 0 else 1

theorem identity_plaquette_defect : plaquetteDefect 2 = 0 := by
  simp [plaquetteDefect]

theorem vacuum_plaquette_defect (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    plaquetteDefect (((plaquetteHolonomy 0 q μ ν).a : ℤ) + (plaquetteHolonomy 0 q μ ν).d) = 0 := by
  rw [plaquette_vacuum_character]
  exact identity_plaquette_defect

theorem transfer_channel_sums_to_phi :
    ∑' r : ℕ, (psi ^ 2) ^ r = phi := by
  have hgap := ym_sigma_lattice_transfer_mass_gap
  have hpos : 0 < psi ^ 2 := by
    rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2
  have hlt : psi ^ 2 < 1 := by
    rw [psi_strict_contraction.2.2.1]
    exact psi_strict_contraction.2.2.2
  have hsum := tsum_geometric_of_lt_one (le_of_lt hpos) hlt
  have hinv : (1 - psi ^ 2)⁻¹ = phi := by
    rw [hgap.1, inv_inv]
  simpa [hinv] using hsum

theorem weighted_strip_sums_to_two_phi :
    ∑' r : ℕ, psiWeightedRectangle 1 r = 2 * phi := by
  have hterm : ∀ r : ℕ, psiWeightedRectangle 1 r = 2 * (psi ^ 2) ^ r := by
    intro r
    simp [psiWeightedRectangle, rectangleArea]
  simp_rw [hterm]
  rw [tsum_mul_left, transfer_channel_sums_to_phi]

end PhysicsTree.Gauge
