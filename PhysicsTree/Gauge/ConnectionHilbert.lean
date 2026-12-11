/-
  PhysicsTree/Gauge/ConnectionHilbert.lean

  Completion through connections. A connection is a finitely supported
  assignment of binary-icosahedral holonomies `2I` to links of the rational
  lattice `ℚ⁴`. The Hilbert space is `ℓ²` of those connections: the completion
  of finitely supported cylinder functions in the orthonormal basis of
  configurations.

  A link character and a plaquette holonomy are multiplication operators on
  that basis. On the identity connection both equal `2`. That constant is not
  the curvature profile `G(1/2)`.
-/

import Mathlib.Analysis.Normed.Lp.lpSpace
import PhysicsTree.Core.McKay
import PhysicsTree.Gauge.SigmaTowerStressOpe

namespace PhysicsTree.Gauge

open PhysicsTree.Core

abbrev QLink := (Fin 4 → ℚ) × Fin 4

abbrev QConn := QLink →₀ ℤ

noncomputable abbrev ConnectionHilbert := lp (fun (_ : QConn) => ℂ) (2 : ENNReal)

def qEmbed (q : Fin 4 → ℚ) : EuclidSpacetime4 :=
  WithLp.equiv 2 (Fin 4 → ℝ) |>.symm fun μ => (q μ : ℝ)

def linkToR4 (ℓ : QLink) : EuclidSpacetime4 × Fin 4 :=
  (qEmbed ℓ.1, ℓ.2)

noncomputable def twoIFin (n : ℤ) : Fin binaryIcosahedral2I.length :=
  ⟨(Int.natAbs n - 1) % binaryIcosahedral2I.length,
    Nat.mod_lt _ (by
      have hlen : binaryIcosahedral2I.length = 120 := binary_icosahedral_2I_order_and_center.2.1
      omega)⟩

noncomputable def linkMatrix (n : ℤ) : Mat2F5 :=
  if n = 0 then idMat2F5 else binaryIcosahedral2I.get (twoIFin n)

noncomputable def linkCharacter (n : ℤ) : ℤ :=
  let M := linkMatrix n
  (M.a : ℤ) + (M.d : ℤ)

theorem linkCharacter_zero : linkCharacter 0 = 2 := by
  simp [linkCharacter, linkMatrix, idMat2F5]

noncomputable def connectionVacuum : ConnectionHilbert :=
  lp.single (2 : ENNReal) (0 : QConn) (1 : ℂ)

theorem connectionVacuum_norm : ‖connectionVacuum‖ = 1 := by
  have hp : (0 : ENNReal) < 2 := by norm_num
  have h :=
    lp.norm_single (p := (2 : ENNReal)) (E := fun _ : QConn => ℂ) hp (0 : QConn) (1 : ℂ)
  simpa [connectionVacuum, norm_one] using h

/-- Multiplication by the link character on one configuration basis vector. -/
noncomputable def wilsonBasis (ℓ : QLink) (c : QConn) : ConnectionHilbert :=
  (linkCharacter (c ℓ) : ℂ) • lp.single (2 : ENNReal) c (1 : ℂ)

theorem wilsonBasis_vacuum (ℓ : QLink) :
    wilsonBasis ℓ 0 = (2 : ℂ) • connectionVacuum := by
  simp [wilsonBasis, connectionVacuum, linkCharacter_zero]

def invMat2F5 (M : Mat2F5) : Mat2F5 :=
  ⟨M.d, (5 - M.b % 5) % 5, (5 - M.c % 5) % 5, M.a⟩

def shiftQ (q : Fin 4 → ℚ) (μ : Fin 4) : Fin 4 → ℚ :=
  fun ν => if ν = μ then q ν + 1 else q ν

noncomputable def plaquetteHolonomy (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4) : Mat2F5 :=
  let U1 := linkMatrix (c (q, μ))
  let U2 := linkMatrix (c (shiftQ q μ, ν))
  let U3 := linkMatrix (c (shiftQ q ν, μ))
  let U4 := linkMatrix (c (q, ν))
  mulMat2F5 (mulMat2F5 (mulMat2F5 U1 U2) (invMat2F5 U3)) (invMat2F5 U4)

theorem plaquette_vacuum (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    plaquetteHolonomy 0 q μ ν = idMat2F5 := by
  simp [plaquetteHolonomy, linkMatrix, invMat2F5, idMat2F5, mulMat2F5]

theorem plaquette_vacuum_character (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    ((plaquetteHolonomy 0 q μ ν).a : ℤ) + (plaquetteHolonomy 0 q μ ν).d = 2 := by
  simp [plaquette_vacuum, idMat2F5]

theorem wilson_vacuum_coefficient_ne_profile
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    (2 : ℝ) ≠ sigmaTowerCurvatureTwoPoint g (1 / 2) := by
  have hgt : (pureYMBeta0 g : ℝ) < sigmaTowerCurvatureTwoPoint g (1 / 2) :=
    curvature_half_gt_beta0 g hg
  have hb : ↑(22 / 3 : ℚ) ≤ (pureYMBeta0 g : ℝ) :=
    Rat.cast_le.mpr ((universal_pure_ym_beta0_pos g hg).2.2.1)
  have h2 : (2 : ℝ) < ↑(22 / 3 : ℚ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (by norm_num : (2 : ℚ) < 22 / 3)
  linarith

end PhysicsTree.Gauge
