/-
  PhysicsTree/Gauge/SharedSymmetry.lean

  The identity shared by the shell tower and the connection Hilbert space is
  the symmetry, not the vacuum expectation.

  Both use the binary icosahedral group `2I` of order `120`, the spin cover of
  the twelve-vertex shell, with McKay null-vector the affine `E₈` diagram.
  Link basepoints are points of `ℚ⁴` inside the flat `ℝ⁴` isolated by the
  fiber limit. Shell masses are the radial ladder `M_{k+1} = φ M_k`.
  The identity-connection character equals the McKay spinor dimension `2`.
  That number is not `G(1/2)`.
-/

import PhysicsTree.Gauge.ConnectionHilbert
import PhysicsTree.Gauge.McKayGaugeClosure

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

theorem twelve_vertex_shell : icosVertices.length = 12 := by
  rw [icoshell_golden_axis.1]
  exact hierarchy_spine_identities.2.2.2.1

/-- `|2I| = 120` is the spin cover of the twelve-vertex shell, and the irrep
    dimensions are the affine `E₈` null-vector. -/
theorem shared_binary_icosahedral_group :
    binaryIcosahedral2I.length = 120 ∧
      icosVertices.length = 12 ∧
      binaryIcosahedral2I.length = 2 * icosVertices.length * dimKaluzaKlein ∧
      listSumSq irrepDims2I = binaryIcosahedral2I.length ∧
      matVecInt affineE8Cartan (irrepDims2I.map Int.ofNat) =
        [0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      lieDim CartanFamily.E8 = 248 ∧
      irrepDims2I.get ⟨1, by decide⟩ = 2 := by
  refine ⟨binary_icosahedral_2I_order_and_center.2.1, twelve_vertex_shell,
    binary_icosahedral_eq_icoshell_cover, mckay_e8_gauge_identification.1,
    mckay_e8_gauge_identification.2.1, mckay_e8_gauge_identification.2.2.1, ?_⟩
  simpa using mckay_e8_gauge_identification.2.2.2

/-- The trace of the identity holonomy is the McKay spinor dimension. -/
theorem identity_character_is_spinor_dimension :
    linkCharacter 0 = (2 : ℤ) ∧ irrepDims2I.get ⟨1, by decide⟩ = 2 := by
  exact ⟨linkCharacter_zero, shared_binary_icosahedral_group.2.2.2.2.2.2⟩

theorem qEmbed_coord (q : Fin 4 → ℚ) (μ : Fin 4) : qEmbed q μ = (q μ : ℝ) := rfl

/-- Every connection link is a point of the flat `ℝ⁴` isolated by the fiber limit. -/
theorem links_lie_in_forced_r4 :
    (∀ ℓ : QLink, (linkToR4 ℓ).1 = qEmbed ℓ.1 ∧ (linkToR4 ℓ).2 = ℓ.2) ∧
      (dimKaluzaKlein = dimSpacetime + fib 2 ∧
        (∀ {R₅ pSq : ℝ} (n : ℕ), 0 < R₅ → 0 ≤ pSq → 1 ≤ n →
          1 / R₅ ≤ Real.sqrt (pSq + ((n : ℝ) / R₅) ^ 2)) ∧
        (∀ {t : ℝ} (n : ℕ), 0 < t → 1 ≤ n →
          Filter.Tendsto
            (fun R₅ : ℝ => Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅)))
            (nhdsWithin 0 (Set.Ioi 0))
            (nhds 0))) := by
  refine ⟨fun ℓ => ⟨rfl, rfl⟩, fiber_r5_to_zero_isolates_4d_zero_mode⟩

/-- Same symmetry, two carriers: the golden shell ladder and the link-counting spectrum.
    The identity character `2` is not the profile `G(1/2)`. -/
theorem two_carriers_one_symmetry
    (g : CartanFamily) (hg : isValidCompactSimple g) (n k : ℕ) :
    sigmaModeMass g (k + 1) = phi * sigmaModeMass g k ∧
      (excitedConn n).support.card = n ∧
      linkCharacter 0 = 2 ∧
      (2 : ℝ) ≠ sigmaTowerCurvatureTwoPoint g (1 / 2) :=
  ⟨sigmaModeMass_succ g k, excitationCount_excited n, linkCharacter_zero,
    wilson_vacuum_coefficient_ne_profile g hg⟩

end PhysicsTree.Gauge
