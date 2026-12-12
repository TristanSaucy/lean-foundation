/-
  PhysicsTree/Gauge/ZeroCenter.lean

  The transfer channel read in both directions. The shared center is separation
  `0`: its weight is `1` and the identity plaquette there has defect `0`.
  Either direction ends at weight `0`. The signed average of the two
  directions is `0`, so the center of mass sits on that same separation.

  Counting the center once, the two directions sum to the gap between the
  roots, `φ - ψ`. This is still one transfer channel, not a sum of
  `e^{-S(A)}` over every `2I` connection.
-/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import PhysicsTree.Gauge.PsiPartition

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

private theorem psi_sq_unit : 0 < psi ^ 2 ∧ psi ^ 2 < 1 := by
  constructor
  · rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2
  · rw [psi_strict_contraction.2.2.1]
    exact psi_strict_contraction.2.2.2

noncomputable def twoSidedTransfer (k : ℤ) : ℝ :=
  (psi ^ 2) ^ k.natAbs

noncomputable def signedCenter (k : ℤ) : ℝ :=
  (k : ℝ) * twoSidedTransfer k

theorem twoSidedTransfer_even (k : ℤ) : twoSidedTransfer (-k) = twoSidedTransfer k := by
  simp [twoSidedTransfer]

theorem signedCenter_odd (k : ℤ) : signedCenter (-k) = -signedCenter k := by
  simp [signedCenter, twoSidedTransfer_even]

theorem center_weight_and_defect : twoSidedTransfer 0 = 1 ∧ plaquetteDefect 2 = 0 := by
  constructor
  · simp [twoSidedTransfer]
  · exact identity_plaquette_defect

theorem two_sided_transfer_sums_to_root_gap :
    ∑' k : ℤ, twoSidedTransfer k = phi - psi ∧ phi - psi = Real.sqrt 5 := by
  have hunit := psi_sq_unit
  have hsum : Summable (fun n : ℕ => (psi ^ 2) ^ n) :=
    summable_geometric_of_lt_one (le_of_lt hunit.1) hunit.2
  have hNat : Summable (fun n : ℕ => twoSidedTransfer n) :=
    hsum.congr fun n => by simp [twoSidedTransfer]
  have hNeg : Summable (fun n : ℕ => twoSidedTransfer (-n)) :=
    hNat.congr fun n => by simp [twoSidedTransfer]
  have hZ := Summable.tsum_of_nat_of_neg hNat hNeg
  have hNatSum : ∑' n : ℕ, twoSidedTransfer n = phi := by
    have hterm : ∀ n : ℕ, twoSidedTransfer n = (psi ^ 2) ^ n := by
      intro n
      simp [twoSidedTransfer]
    rw [tsum_congr hterm]
    exact transfer_channel_sums_to_phi
  have hNegSum : ∑' n : ℕ, twoSidedTransfer (-n) = phi := by
    have hterm : ∀ n : ℕ, twoSidedTransfer (-n) = twoSidedTransfer n := by
      intro n
      simp [twoSidedTransfer]
    rw [tsum_congr hterm, hNatSum]
  have hzero : twoSidedTransfer 0 = 1 := center_weight_and_defect.1
  refine ⟨?_, ?_⟩
  · rw [hZ, hNatSum, hNegSum, hzero]
    have hpsi : psi = 1 - phi := by linarith [phi_add_psi]
    rw [hpsi]
    ring
  · unfold phi psi
    ring

private theorem signed_nat_summable : Summable (fun n : ℕ => (n : ℝ) * (psi ^ 2) ^ n) := by
  have hunit := psi_sq_unit
  have hnorm : ‖psi ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hunit.1]
    exact hunit.2
  simpa [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm

theorem signed_center_sums_to_zero : ∑' k : ℤ, signedCenter k = 0 := by
  have hNat : Summable (fun n : ℕ => signedCenter n) :=
    signed_nat_summable.congr fun n => by simp [signedCenter, twoSidedTransfer]
  have hNeg : Summable (fun n : ℕ => signedCenter (-n)) := by
    have hflip : Summable (fun n : ℕ => -signedCenter n) := hNat.neg
    exact hflip.congr fun n => by simp [signedCenter_odd]
  have hZ := Summable.tsum_of_nat_of_neg hNat hNeg
  have hNegSum : ∑' n : ℕ, signedCenter (-n) = -∑' n : ℕ, signedCenter n := by
    have hterm : ∀ n : ℕ, signedCenter (-n) = -signedCenter n := fun n => signedCenter_odd _
    rw [tsum_congr hterm, tsum_neg]
  have hzero : signedCenter 0 = 0 := by simp [signedCenter]
  rw [hZ, hNegSum, hzero]
  ring

theorem two_sided_center_of_mass :
    (∑' k : ℤ, signedCenter k) / (∑' k : ℤ, twoSidedTransfer k) = 0 := by
  rw [signed_center_sums_to_zero, zero_div]

theorem transfer_ends_at_zero :
    Filter.Tendsto (fun n : ℕ => twoSidedTransfer n) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ => twoSidedTransfer (-n)) Filter.atTop (nhds 0) := by
  have hdecay := ym_sigma_lattice_transfer_mass_gap.2.2.2.2
  have hpos : Filter.Tendsto (fun n : ℕ => twoSidedTransfer n) Filter.atTop (nhds 0) :=
    hdecay.congr fun n => by simp [twoSidedTransfer]
  refine ⟨hpos, ?_⟩
  exact hpos.congr fun n => by simp [twoSidedTransfer]

theorem zero_is_start_end_and_center :
    twoSidedTransfer 0 = 1 ∧
      plaquetteDefect 2 = 0 ∧
      Filter.Tendsto (fun n : ℕ => twoSidedTransfer n) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun n : ℕ => twoSidedTransfer (-n)) Filter.atTop (nhds 0) ∧
      (∑' k : ℤ, signedCenter k) / (∑' k : ℤ, twoSidedTransfer k) = 0 := by
  refine ⟨center_weight_and_defect.1, center_weight_and_defect.2,
    transfer_ends_at_zero.1, transfer_ends_at_zero.2, two_sided_center_of_mass⟩

end PhysicsTree.Gauge
