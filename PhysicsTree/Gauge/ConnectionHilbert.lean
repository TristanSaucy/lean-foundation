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

  Lattice translation permutes configurations and fixes the identity connection.
  The link character commutes with a bump of a different link and fails to
  commute with a bump of the same link. The number of non-identity links is an
  eigenvalue `0, 1, 2, …`.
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

def translatePoint (a q : Fin 4 → ℚ) : Fin 4 → ℚ :=
  fun μ => q μ + a μ

def translateLink (a : Fin 4 → ℚ) (ℓ : QLink) : QLink :=
  (translatePoint a ℓ.1, ℓ.2)

theorem translateLink_injective (a : Fin 4 → ℚ) : Function.Injective (translateLink a) := by
  intro ℓ ℓ' h
  cases ℓ with
  | mk q μ =>
    cases ℓ' with
    | mk q' μ' =>
      simp [translateLink] at h
      refine Prod.ext ?_ h.2
      funext ν
      exact add_right_cancel (congr_fun h.1 ν)

noncomputable def translateConn (a : Fin 4 → ℚ) (c : QConn) : QConn :=
  c.mapDomain (translateLink a)

theorem translateConn_zero (a : Fin 4 → ℚ) : translateConn a 0 = 0 := by
  simp [translateConn]

theorem translateConn_single (a : Fin 4 → ℚ) (ℓ : QLink) (n : ℤ) :
    translateConn a (Finsupp.single ℓ n) = Finsupp.single (translateLink a ℓ) n := by
  simp [translateConn, Finsupp.mapDomain_single]

def originLink : QLink := (fun _ => 0, 0)

theorem translate_fixes_vacuum (a : Fin 4 → ℚ) :
    lp.single (2 : ENNReal) (translateConn a 0) (1 : ℂ) = connectionVacuum := by
  simp [translateConn_zero, connectionVacuum]

theorem translate_moves (a : Fin 4 → ℚ) (ha : a ≠ fun _ => 0) :
    translateConn a (Finsupp.single originLink 1) ≠ Finsupp.single originLink 1 := by
  intro h
  have hlink : translateLink a originLink ≠ originLink := by
    intro heq
    apply ha
    ext μ
    have hpt := congr_fun (congrArg Prod.fst heq) μ
    simpa [translateLink, translatePoint, originLink] using hpt
  rw [translateConn_single] at h
  exact hlink ((Finsupp.single_left_injective (by decide : (1 : ℤ) ≠ 0)) h)

noncomputable def bumpConn (ℓ : QLink) (c : QConn) : QConn :=
  c + Finsupp.single ℓ 1

theorem bumpConn_self (ℓ : QLink) (c : QConn) : bumpConn ℓ c ℓ = c ℓ + 1 := by
  simp [bumpConn]

theorem bumpConn_other (ℓ ℓ' : QLink) (c : QConn) (h : ℓ ≠ ℓ') :
    bumpConn ℓ' c ℓ = c ℓ := by
  simp [bumpConn, Finsupp.single_eq_of_ne h]

theorem twoI_get_zero :
    binaryIcosahedral2I.get ⟨0, by
      have hlen : binaryIcosahedral2I.length = 120 := binary_icosahedral_2I_order_and_center.2.1
      omega⟩ = ⟨0, 1, 4, 0⟩ := by
  decide

theorem linkCharacter_one : linkCharacter 1 = 0 := by
  unfold linkCharacter linkMatrix
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide : (1 : ℤ) ≠ 0))]
  have hfin : twoIFin 1 = ⟨0, by
      have hlen : binaryIcosahedral2I.length = 120 := binary_icosahedral_2I_order_and_center.2.1
      omega⟩ := by
    apply Fin.ext
    have hlen : binaryIcosahedral2I.length = 120 := binary_icosahedral_2I_order_and_center.2.1
    simp [twoIFin, hlen]
  rw [hfin, twoI_get_zero]
  dsimp

noncomputable def electricBasis (ℓ : QLink) (c : QConn) : ConnectionHilbert :=
  lp.single (2 : ENNReal) (bumpConn ℓ c) (1 : ℂ)

theorem same_link_commutator (ℓ : QLink) :
    (linkCharacter (bumpConn ℓ 0 ℓ) : ℂ) ≠ linkCharacter ((0 : QConn) ℓ) := by
  simp [bumpConn_self, linkCharacter_zero, linkCharacter_one]

theorem disjoint_link_character (ℓ ℓ' : QLink) (c : QConn) (h : ℓ ≠ ℓ') :
    linkCharacter (bumpConn ℓ' c ℓ) = linkCharacter (c ℓ) := by
  rw [bumpConn_other ℓ ℓ' c h]

def axisLink (k : ℕ) : QLink :=
  (fun μ => if μ = 0 then (k : ℚ) else 0, 0)

theorem axisLink_injective : Function.Injective axisLink := by
  intro i j h
  have h0 := congr_fun (congrArg Prod.fst h) 0
  simpa [axisLink] using Nat.cast_injective h0

noncomputable def excitedConn : ℕ → QConn
  | 0 => 0
  | n + 1 => excitedConn n + Finsupp.single (axisLink n) 1

theorem excitedConn_support (n : ℕ) :
    (excitedConn n).support = (Finset.range n).image axisLink := by
  induction n with
  | zero =>
      simp [excitedConn]
  | succ n ih =>
      have hdis : Disjoint (excitedConn n).support
          (Finsupp.single (axisLink n) (1 : ℤ)).support := by
        rw [ih, Finsupp.support_single _ (by decide : (1 : ℤ) ≠ 0),
          Finset.disjoint_singleton_right]
        intro hk
        rcases Finset.mem_image.mp hk with ⟨k, hk, heq⟩
        have hklt : k < n := Finset.mem_range.mp hk
        exact absurd (axisLink_injective heq) (ne_of_lt hklt)
      rw [excitedConn, Finsupp.support_add_eq hdis,
        Finsupp.support_single _ (by decide : (1 : ℤ) ≠ 0), ih, Finset.range_add_one,
        Finset.image_insert, Finset.union_comm, Finset.insert_eq]

theorem excitationCount_excited (n : ℕ) :
    (excitedConn n).support.card = n := by
  rw [excitedConn_support, Finset.card_image_of_injective _ axisLink_injective, Finset.card_range]

noncomputable def countingBasis (c : QConn) : ConnectionHilbert :=
  (c.support.card : ℂ) • lp.single (2 : ENNReal) c (1 : ℂ)

theorem countingBasis_zero : countingBasis 0 = 0 := by
  simp [countingBasis, Finsupp.support_zero]

theorem countingBasis_excited (n : ℕ) :
    countingBasis (excitedConn n) =
      (n : ℂ) • lp.single (2 : ENNReal) (excitedConn n) (1 : ℂ) := by
  simp [countingBasis, excitationCount_excited]

end PhysicsTree.Gauge
