/-
  PhysicsTree/Spectral/CycleFluctuation.lean

  `D_V = T + diag(V)` is the cycle hop of `DiscreteQM` fluctuated by a diagonal
  site potential. On the Fibonacci rings this is the Hamiltonian whose cubic
  trace is `energyRung * N_L`. The same integer is the coefficient in the
  scalar identity `∑ (V_i³ + 4 V_i + V_{i-1} + V_{i+1}) = energyRung * ∑ V_i`
  whenever `V_i³ = V_i`.

  `FischerShellFamily.innerF` reweights harmonic shells. It is not this trace.
  `KAMAndDimensionalCoupling.lean` does not define this pairing.
-/

import PhysicsTree.Analytic.DiscreteQM

open BigOperators Matrix

namespace PhysicsTree.Spectral

open PhysicsTree.Core PhysicsTree.Analytic

variable {N : ℕ} [NeZero N]

/-- Site potential as a diagonal matrix. -/
def sitePotential (V : ZMod N → ℤ) : Matrix (ZMod N) (ZMod N) ℤ :=
  Matrix.diagonal V

/-- Finite fluctuation of the cycle hop by a diagonal potential: `D_V = T + V`. -/
def cycleFluctuation (V : ZMod N → ℤ) : Matrix (ZMod N) (ZMod N) ℤ :=
  fibHamiltonianZ N V

theorem cycleFluctuation_eq (V : ZMod N → ℤ) :
    cycleFluctuation V = cycleHopMatrix N + sitePotential V := rfl

/-- On the Fibonacci rings, `Tr(D_V³) = energyRung * N_L`. -/
theorem cycleFluctuation_trace_fib_rings :
    Matrix.trace (cycleFluctuation potFib5 * cycleFluctuation potFib5 *
        cycleFluctuation potFib5) = (energyRung : ℤ) * 3 ∧
    Matrix.trace (cycleFluctuation potFib8 * cycleFluctuation potFib8 *
        cycleFluctuation potFib8) = (energyRung : ℤ) * 5 := by
  simpa [cycleFluctuation] using fibHamiltonian_trace_cube_rings

/-- The scalar symbol `V_i³ + 4 V_i + V_{i-1} + V_{i+1}` sums to
    `energyRung * ∑ V_i` whenever `V_i³ = V_i`. -/
theorem fluctuation_symbol_sums_to_energyRung (V : ZMod N → ℝ)
    (hidem : ∀ i : ZMod N, (V i) ^ 3 = V i) :
    (∑ i : ZMod N, ((V i) ^ 3 + 4 * V i + V (i - 1) + V (i + 1))) =
      (energyRung : ℝ) * ∑ i : ZMod N, V i :=
  third_moment_sum_universal N V hidem

end PhysicsTree.Spectral
