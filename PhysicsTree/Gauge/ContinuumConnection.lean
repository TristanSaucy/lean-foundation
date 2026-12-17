/-
  PhysicsTree/Gauge/ContinuumConnection.lean

  The `2I` plaquette is a group-valued 2-form. The face with both directions
  equal is the identity, and swapping the two directions inverts the holonomy.

  On square matrices the same four-link product of unitaries is a 2-form:
  the original plaquette times the swapped plaquette is `1`. `jetLink a X dX`
  is `exp(a X + a² dX)`. `matL1` is the sum of the moduli of the entries; it is
  the norm in which the spacing quotient will be estimated. That quotient is
  not proved in this file.

  A `2I` link is not one of these jets unless it is the identity, and
  `curvatureEnd` is not this plaquette.
-/

import PhysicsTree.Gauge.StripIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

namespace PhysicsTree.Gauge

open PhysicsTree.Core

theorem linkMatrix_mem_2I (n : ℤ) : linkMatrix n ∈ binaryIcosahedral2I := by
  unfold linkMatrix
  split_ifs with hn
  · exact id_mem_2I
  · exact List.get_mem binaryIcosahedral2I (twoIFin n)

theorem inv_mul_2I {a b : Mat2F5}
    (ha : a ∈ binaryIcosahedral2I) (hb : b ∈ binaryIcosahedral2I) :
    invMat2F5 (mulMat2F5 a b) = mulMat2F5 (invMat2F5 b) (invMat2F5 a) := by
  have hab : mulMat2F5 a b ∈ binaryIcosahedral2I := mul_mem_2I ha hb
  have hia : invMat2F5 a ∈ binaryIcosahedral2I := inv_mem_2I ha
  have hib : invMat2F5 b ∈ binaryIcosahedral2I := inv_mem_2I hb
  have hprod : mulMat2F5 (invMat2F5 b) (invMat2F5 a) ∈ binaryIcosahedral2I :=
    mul_mem_2I hib hia
  have hcancel :
      mulMat2F5 (mulMat2F5 (invMat2F5 b) (invMat2F5 a)) (mulMat2F5 a b) = idMat2F5 := by
    have hassoc :
        mulMat2F5 (mulMat2F5 (invMat2F5 b) (invMat2F5 a)) (mulMat2F5 a b) =
          mulMat2F5 (invMat2F5 b)
            (mulMat2F5 (invMat2F5 a) (mulMat2F5 a b)) :=
      mul_assoc_2I (invMat2F5 b) (invMat2F5 a) (mulMat2F5 a b) hib hia hab
    have hinner :
        mulMat2F5 (invMat2F5 a) (mulMat2F5 a b) =
          mulMat2F5 (mulMat2F5 (invMat2F5 a) a) b :=
      (mul_assoc_2I (invMat2F5 a) a b hia ha hb).symm
    rw [hassoc, hinner, inv_mul_self_2I ha, mul_id_left_2I hb, inv_mul_self_2I hb]
  have hinv : mulMat2F5 (mulMat2F5 a b) (invMat2F5 (mulMat2F5 a b)) = idMat2F5 :=
    mul_inv_self_2I hab
  exact (calc
    mulMat2F5 (invMat2F5 b) (invMat2F5 a)
        = mulMat2F5 (mulMat2F5 (invMat2F5 b) (invMat2F5 a)) idMat2F5 :=
          (mul_id_right_2I hprod).symm
    _ = mulMat2F5 (mulMat2F5 (invMat2F5 b) (invMat2F5 a))
          (mulMat2F5 (mulMat2F5 a b) (invMat2F5 (mulMat2F5 a b))) := by rw [hinv]
    _ = mulMat2F5
          (mulMat2F5 (mulMat2F5 (invMat2F5 b) (invMat2F5 a)) (mulMat2F5 a b))
          (invMat2F5 (mulMat2F5 a b)) :=
          (mul_assoc_2I (mulMat2F5 (invMat2F5 b) (invMat2F5 a)) (mulMat2F5 a b)
            (invMat2F5 (mulMat2F5 a b)) hprod hab (inv_mem_2I hab)).symm
    _ = mulMat2F5 idMat2F5 (invMat2F5 (mulMat2F5 a b)) := by rw [hcancel]
    _ = invMat2F5 (mulMat2F5 a b) := mul_id_left_2I (inv_mem_2I hab)).symm

theorem plaquetteLink_diagonal {u1 u2 : Mat2F5}
    (h1 : u1 ∈ binaryIcosahedral2I) (h2 : u2 ∈ binaryIcosahedral2I) :
    plaquetteLinkHol u1 u2 u2 u1 = idMat2F5 := by
  unfold plaquetteLinkHol
  have h12 : mulMat2F5 u1 u2 ∈ binaryIcosahedral2I := mul_mem_2I h1 h2
  have hi2 : invMat2F5 u2 ∈ binaryIcosahedral2I := inv_mem_2I h2
  have hassoc :
      mulMat2F5 (mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u2)) (invMat2F5 u1) =
        mulMat2F5 (mulMat2F5 u1 (mulMat2F5 u2 (invMat2F5 u2))) (invMat2F5 u1) := by
    have hre :
        mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u2) =
          mulMat2F5 u1 (mulMat2F5 u2 (invMat2F5 u2)) :=
      mul_assoc_2I u1 u2 (invMat2F5 u2) h1 h2 hi2
    rw [hre]
  rw [hassoc, mul_inv_self_2I h2, mul_id_right_2I h1, mul_inv_self_2I h1]

theorem plaquetteLink_antisym {u1 u2 u3 u4 : Mat2F5}
    (h1 : u1 ∈ binaryIcosahedral2I) (h2 : u2 ∈ binaryIcosahedral2I)
    (h3 : u3 ∈ binaryIcosahedral2I) (h4 : u4 ∈ binaryIcosahedral2I) :
    plaquetteLinkHol u4 u3 u2 u1 = invMat2F5 (plaquetteLinkHol u1 u2 u3 u4) := by
  unfold plaquetteLinkHol
  have hi3 : invMat2F5 u3 ∈ binaryIcosahedral2I := inv_mem_2I h3
  have hi4 : invMat2F5 u4 ∈ binaryIcosahedral2I := inv_mem_2I h4
  have h12 : mulMat2F5 u1 u2 ∈ binaryIcosahedral2I := mul_mem_2I h1 h2
  have hprefix : mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u3) ∈ binaryIcosahedral2I :=
    mul_mem_2I h12 hi3
  have hwhole :
      mulMat2F5 (mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u3)) (invMat2F5 u4) ∈
        binaryIcosahedral2I :=
    mul_mem_2I hprefix hi4
  rw [inv_mul_2I hprefix hi4, inv_inv_2I h4, inv_mul_2I h12 hi3, inv_inv_2I h3,
    inv_mul_2I h1 h2]
  have hi1 : invMat2F5 u1 ∈ binaryIcosahedral2I := inv_mem_2I h1
  have hi2 : invMat2F5 u2 ∈ binaryIcosahedral2I := inv_mem_2I h2
  have h43 : mulMat2F5 u4 u3 ∈ binaryIcosahedral2I := mul_mem_2I h4 h3
  have htail : mulMat2F5 (mulMat2F5 u4 u3) (invMat2F5 u2) ∈ binaryIcosahedral2I :=
    mul_mem_2I h43 hi2
  have hreassoc :
      mulMat2F5 u4 (mulMat2F5 u3 (mulMat2F5 (invMat2F5 u2) (invMat2F5 u1))) =
        mulMat2F5 (mulMat2F5 (mulMat2F5 u4 u3) (invMat2F5 u2)) (invMat2F5 u1) := by
    have h1s :
        mulMat2F5 u3 (mulMat2F5 (invMat2F5 u2) (invMat2F5 u1)) =
          mulMat2F5 (mulMat2F5 u3 (invMat2F5 u2)) (invMat2F5 u1) :=
      (mul_assoc_2I u3 (invMat2F5 u2) (invMat2F5 u1) h3 hi2 hi1).symm
    rw [h1s]
    have h2s :
        mulMat2F5 u4 (mulMat2F5 (mulMat2F5 u3 (invMat2F5 u2)) (invMat2F5 u1)) =
          mulMat2F5 (mulMat2F5 u4 (mulMat2F5 u3 (invMat2F5 u2))) (invMat2F5 u1) :=
      (mul_assoc_2I u4 (mulMat2F5 u3 (invMat2F5 u2)) (invMat2F5 u1) h4
        (mul_mem_2I h3 hi2) hi1).symm
    rw [h2s]
    have h3s :
        mulMat2F5 u4 (mulMat2F5 u3 (invMat2F5 u2)) =
          mulMat2F5 (mulMat2F5 u4 u3) (invMat2F5 u2) :=
      (mul_assoc_2I u4 u3 (invMat2F5 u2) h4 h3 hi2).symm
    rw [h3s]
  exact hreassoc.symm

theorem plaquette_face_identity (c : QConn) (q : Fin 4 → ℚ) (μ : Fin 4) :
    plaquetteHolonomy c q μ μ = idMat2F5 := by
  unfold plaquetteHolonomy
  exact plaquetteLink_diagonal (linkMatrix_mem_2I (c (q, μ)))
    (linkMatrix_mem_2I (c (shiftQ q μ, μ)))

theorem plaquette_face_inverse (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    plaquetteHolonomy c q ν μ = invMat2F5 (plaquetteHolonomy c q μ ν) := by
  unfold plaquetteHolonomy
  exact plaquetteLink_antisym (linkMatrix_mem_2I (c (q, μ)))
    (linkMatrix_mem_2I (c (shiftQ q μ, ν)))
    (linkMatrix_mem_2I (c (shiftQ q ν, μ)))
    (linkMatrix_mem_2I (c (q, ν)))

section MatrixJets

open scoped Matrix

variable {n : ℕ}

def matrixCommutator (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A * B - B * A

/-- Four unitary links, in the same order as the Wilson plaquette. -/
def unitaryPlaquette (U1 U2 U3 U4 : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  U1 * U2 * U3.conjTranspose * U4.conjTranspose

theorem unitaryPlaquette_swap
    {U1 U2 U3 U4 : Matrix (Fin n) (Fin n) ℂ}
    (h1 : U1.conjTranspose * U1 = 1) (h2 : U2.conjTranspose * U2 = 1)
    (h3 : U3.conjTranspose * U3 = 1) (h4 : U4.conjTranspose * U4 = 1) :
    unitaryPlaquette U1 U2 U3 U4 * unitaryPlaquette U4 U3 U2 U1 = 1 := by
  have h1r : U1 * U1.conjTranspose = 1 := (mul_eq_one_comm.mp h1)
  have h2r : U2 * U2.conjTranspose = 1 := (mul_eq_one_comm.mp h2)
  unfold unitaryPlaquette
  simp only [Matrix.mul_assoc]
  have hcancel {A B C : Matrix (Fin n) (Fin n) ℂ} (h : A * B = 1) : A * (B * C) = C := by
    rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  rw [hcancel h4, hcancel h3, hcancel h2r, h1r]

noncomputable def generatorJet (a : ℝ) (X dX : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (a : ℂ) • X + (a : ℂ) ^ 2 • dX

noncomputable def algebraJet (a : ℝ) (X dX : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  1 + (a : ℂ) • X + (a : ℂ) ^ 2 • (dX + (2⁻¹ : ℂ) • (X * X))

noncomputable def jetLink (a : ℝ) (X dX : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  NormedSpace.exp (generatorJet a X dX)

/-- Sum of the moduli of the entries. Submultiplicative, and it does not
    replace the topology used to sum the exponential series. -/
noncomputable def matL1 (M : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ‖M i j‖

theorem matL1_nonneg (M : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ matL1 M := by
  unfold matL1
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem entry_le_matL1 (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖M i j‖ ≤ matL1 M := by
  unfold matL1
  have hj : ‖M i j‖ ≤ ∑ j' : Fin n, ‖M i j'‖ :=
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have hi : (∑ j' : Fin n, ‖M i j'‖) ≤ ∑ i' : Fin n, ∑ j' : Fin n, ‖M i' j'‖ :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  exact hj.trans hi

theorem matL1_add (A B : Matrix (Fin n) (Fin n) ℂ) :
    matL1 (A + B) ≤ matL1 A + matL1 B := by
  unfold matL1
  simp only [Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact norm_add_le _ _

theorem matL1_smul (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    matL1 (c • A) = ‖c‖ * matL1 A := by
  unfold matL1
  simp only [Matrix.smul_apply, norm_smul, Finset.mul_sum]

theorem matL1_mul (A B : Matrix (Fin n) (Fin n) ℂ) :
    matL1 (A * B) ≤ matL1 A * matL1 B := by
  unfold matL1
  have hentry : ∀ i j : Fin n,
      ‖(A * B) i j‖ ≤ ∑ k : Fin n, ‖A i k‖ * ‖B k j‖ := by
    intro i j
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_mul_le _ _)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j).trans ?_
  have hre : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ‖A i k‖ * ‖B k j‖ =
      ∑ k : Fin n, (∑ i : Fin n, ‖A i k‖) * (∑ j : Fin n, ‖B k j‖) := by
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ‖A i k‖ * ‖B k j‖
          = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ‖A i k‖ * ‖B k j‖ := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin n, ∑ k : Fin n, ‖A i k‖ * ∑ j : Fin n, ‖B k j‖ := by
            simp_rw [← Finset.mul_sum]
      _ = ∑ k : Fin n, ∑ i : Fin n, ‖A i k‖ * ∑ j : Fin n, ‖B k j‖ := by
            exact Finset.sum_comm
      _ = ∑ k : Fin n, (∑ i : Fin n, ‖A i k‖) * (∑ j : Fin n, ‖B k j‖) := by
            simp_rw [Finset.sum_mul]
  rw [hre]
  have hB : ∀ k : Fin n, ∑ j : Fin n, ‖B k j‖ ≤ matL1 B := by
    intro k
    unfold matL1
    exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ k)
  have hstep : ∑ k : Fin n, (∑ i : Fin n, ‖A i k‖) * (∑ j : Fin n, ‖B k j‖) ≤
      ∑ k : Fin n, (∑ i : Fin n, ‖A i k‖) * matL1 B := by
    refine Finset.sum_le_sum fun k _ => ?_
    exact mul_le_mul_of_nonneg_left (hB k) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine hstep.trans ?_
  simp only [Finset.sum_mul]
  unfold matL1
  rw [Finset.sum_comm]

theorem matL1_pow_succ (Z : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    matL1 (Z ^ (m + 1)) ≤ matL1 Z ^ (m + 1) := by
  induction m with
  | zero => simp [pow_one]
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by omega, pow_succ]
    exact (matL1_mul (Z ^ (m + 1)) Z).trans
      (mul_le_mul_of_nonneg_right ih (matL1_nonneg Z))

end MatrixJets

end PhysicsTree.Gauge
