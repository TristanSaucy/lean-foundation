/-
  PhysicsTree/Gauge/HolographicClosure.lean

  The substitution `A ↦ AB`, `B ↦ A` has trace `1`. That trace equals
  `φ + ψ` and the weight of fiber mode `0`. The mass number `13` is the
  length of `wOrbit 5` and the number of `A`s in `wOrbit 6`. The empty
  word is the only fixed word and has length `0`, so it is not that weight.
  The generated orbit is never empty.
-/

import PhysicsTree.Analytic.RealBridge
import PhysicsTree.Core.Closure
import PhysicsTree.Gauge.FiberModeOperators

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

theorem substitution_trace :
    countLetter Letter.A (sigmaLetter Letter.A) +
        countLetter Letter.B (sigmaLetter Letter.B) = 1 := by
  decide

theorem trace_eq_golden_sum_and_fiber_weight (t R : ℝ) :
    ((countLetter Letter.A (sigmaLetter Letter.A) +
        countLetter Letter.B (sigmaLetter Letter.B) : ℕ) : ℝ) = phi + psi ∧
      phi + psi = fiberWeight t R 0 := by
  have htrace := substitution_trace
  refine ⟨?_, ?_⟩
  · rw [htrace, phi_add_psi]
    rfl
  · rw [phi_add_psi, fiberWeight_zero]

theorem mass_rung_is_orbit_length :
    (wOrbit 5).length = massRung ∧ massRung = 13 := by
  have hlen : (wOrbit 5).length = fib 7 := wOrbit_length 5
  have hener : energyRung = 7 := hierarchy_spine_identities.1
  have hmass : massRung = 13 := hierarchy_spine_identities.2.1
  refine ⟨?_, hmass⟩
  rw [hlen]
  show fib 7 = massRung
  rw [show massRung = fib energyRung from rfl, hener]

theorem mass_rung_is_countA :
    countLetter Letter.A (wOrbit 6) = massRung := by
  rw [wOrbit_countA]
  show fib 7 = massRung
  rw [show massRung = fib energyRung from rfl, hierarchy_spine_identities.1]

theorem empty_word_is_fixed : sigmaApply ([] : Word) = [] := rfl

theorem empty_word_length : ([] : Word).length = 0 := rfl

theorem fixed_word_unique (w : Word) : sigmaApply w = w ↔ w = [] :=
  nst_unique_fixed_word w

theorem fiber_weight_ne_empty_length (t R : ℝ) :
    fiberWeight t R 0 ≠ (([] : Word).length : ℝ) := by
  rw [fiberWeight_zero, empty_word_length]
  norm_num

theorem orbit_length_pos (n : Nat) : 1 ≤ (wOrbit n).length := by
  rw [wOrbit_length]
  exact fib_pos (n + 1)

theorem orbit_ne_empty (n : Nat) : wOrbit n ≠ [] := by
  intro h
  have hlen := orbit_length_pos n
  rw [h, empty_word_length] at hlen
  exact Nat.not_succ_le_zero 0 hlen

end PhysicsTree.Gauge
