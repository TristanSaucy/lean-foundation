/-
  PhysicsTree/Gauge/PsiWeightedLoop.lean

  The identity connection gives every rectangle the character `2`. The
  transfer weight `(ψ²)` is applied once per unit of area. The weighted
  value is `2 * exp(-area · Δ_YM)` and tends to `0` along squares.

  This is not an integral of `e^{-S(A)}` over all `2I` connections.
-/

import PhysicsTree.Gauge.ClayCarrierClosure
import PhysicsTree.Gauge.YangMillsGap

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

def rectangleArea (m n : ℕ) : ℕ := m * n

noncomputable def psiWeightedRectangle (m n : ℕ) : ℝ :=
  2 * (psi ^ 2) ^ rectangleArea m n

theorem psiWeightedRectangle_exp (m n : ℕ) :
    psiWeightedRectangle m n =
      2 * Real.exp (-(rectangleArea m n : ℝ) * sigmaLatticeMassGap) := by
  unfold psiWeightedRectangle
  rw [ym_sigma_lattice_transfer_mass_gap.2.2.2.1 (rectangleArea m n)]

theorem rectangle_bare_character (m n : ℕ) :
    matTrace (rectangleHolonomy 0 m n) = 2 :=
  rectangle_vacuum_trace m n

private theorem tendsto_square_atTop :
    Filter.Tendsto (fun k : ℕ => k * k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro N
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun k hk => ?_⟩
  have hkN : N ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  calc
    N ≤ k := hkN
    _ = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * k := Nat.mul_le_mul_left k hk1

theorem psiWeightedSquare_tendsto_zero :
    Filter.Tendsto (fun k : ℕ => psiWeightedRectangle k k) Filter.atTop (nhds 0) := by
  have hdecay : Filter.Tendsto (fun r : ℕ => (psi ^ 2) ^ r) Filter.atTop (nhds 0) :=
    ym_sigma_lattice_transfer_mass_gap.2.2.2.2
  have h2 : Filter.Tendsto (fun _ : ℕ => (2 : ℝ)) Filter.atTop (nhds (2 : ℝ)) :=
    tendsto_const_nhds
  have hmul : Filter.Tendsto (fun r : ℕ => (2 : ℝ) * (psi ^ 2) ^ r) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using h2.mul hdecay
  have hcomp := hmul.comp tendsto_square_atTop
  refine hcomp.congr fun k => ?_
  simp [psiWeightedRectangle, rectangleArea, Nat.mul_comm]

end PhysicsTree.Gauge
