/-
  PhysicsTree/Gauge/PoincareJoint.lean

  Joint carrier for a Poincaré action. `global` is one `σ`-tower vector.
  `momentum` is a 4-vector attached to it. Time acts by `sigmaShiftLM` on the
  tower and leaves the momentum fixed. A boost in the `3`-direction acts by the
  mix in `minkowski_boost_invariance` and leaves the shell amplitudes fixed.

  The product-Dirac unitary group `U(t) = exp(-i t D)` is a time evolution on a
  different index (a cycle site times an `su(5)` adjoint slot). It is not this boost.
-/

import PhysicsTree.Gauge.ClayContinuumClosure
import PhysicsTree.Spacetime.Lorentz

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Spacetime

/-- Continuum `σ`-tower vector together with a local 4-momentum. -/
structure LocalizedTower (N : ℕ) where
  global : SigmaObsSpace N
  momentum : Fin 4 → ℝ

/-- Tower vacuum amplitude `(1, 0)`, at an arbitrary momentum. -/
def towerVacuum (N : ℕ) (p : Fin 4 → ℝ) : LocalizedTower N where
  global := ((1 : ℂ), 0)
  momentum := p

/-- Zero 4-momentum. -/
def zeroMomentum : Fin 4 → ℝ := fun _ => 0

/-- Euclidean time on the tower. The 4-momentum is unchanged. -/
noncomputable def jointTime (g : CartanFamily) (N : ℕ) (t : ℝ)
    (s : LocalizedTower N) : LocalizedTower N where
  global := sigmaShiftLM g N t s.global
  momentum := s.momentum

/-- Boost of a 4-momentum in the `3`-direction. -/
def boostMomentum (γ β : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ =>
    if μ = 0 then γ * (p 0 - β * p 3)
    else if μ = 3 then γ * (p 3 - β * p 0)
    else p μ

/-- Boost on the joint carrier. Shell amplitudes stay put. -/
def jointBoost (N : ℕ) (γ β : ℝ) (s : LocalizedTower N) : LocalizedTower N where
  global := s.global
  momentum := boostMomentum γ β s.momentum

theorem boostMomentum_zero (γ β : ℝ) :
    boostMomentum γ β zeroMomentum = zeroMomentum := by
  ext μ
  fin_cases μ <;> simp [boostMomentum, zeroMomentum]

theorem boostMomentum_preserves_minkowski (γ β : ℝ) (p : Fin 4 → ℝ)
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    minkowskiSq (boostMomentum γ β p 0) (boostMomentum γ β p 1)
        (boostMomentum γ β p 2) (boostMomentum γ β p 3) =
      minkowskiSq (p 0) (p 1) (p 2) (p 3) := by
  have h0 : boostMomentum γ β p 0 = γ * (p 0 - β * p 3) := by simp [boostMomentum]
  have h1 : boostMomentum γ β p 1 = p 1 := by simp [boostMomentum]
  have h2 : boostMomentum γ β p 2 = p 2 := by simp [boostMomentum]
  have h3 : boostMomentum γ β p 3 = γ * (p 3 - β * p 0) := by simp [boostMomentum]
  rw [h0, h1, h2, h3]
  exact minkowski_boost_invariance (p 0) (p 1) (p 2) (p 3) γ β hγ

theorem jointTime_fixes_vacuum (g : CartanFamily) (N : ℕ) (t : ℝ) (p : Fin 4 → ℝ) :
    jointTime g N t (towerVacuum N p) = towerVacuum N p := by
  unfold jointTime towerVacuum
  congr 1
  apply Prod.ext
  · rfl
  · funext k
    simp [sigmaShiftLM]

theorem jointBoost_fixes_zero_momentum (γ β : ℝ) (N : ℕ) (x : SigmaObsSpace N) :
    jointBoost N γ β { global := x, momentum := zeroMomentum } =
      { global := x, momentum := zeroMomentum } := by
  simp [jointBoost, boostMomentum_zero]

theorem jointTime_comm_jointBoost (g : CartanFamily) (N : ℕ) (t γ β : ℝ)
    (s : LocalizedTower N) :
    jointTime g N t (jointBoost N γ β s) = jointBoost N γ β (jointTime g N t s) := by
  rfl

/-- The vacuum at zero momentum is fixed by time and by the boost. -/
theorem rest_vacuum_fixed (g : CartanFamily) (N : ℕ) (t γ β : ℝ) :
    jointTime g N t (towerVacuum N zeroMomentum) = towerVacuum N zeroMomentum ∧
      jointBoost N γ β (towerVacuum N zeroMomentum) = towerVacuum N zeroMomentum := by
  refine ⟨jointTime_fixes_vacuum g N t zeroMomentum, ?_⟩
  simpa [towerVacuum] using
    jointBoost_fixes_zero_momentum γ β N ((1 : ℂ), 0)

end PhysicsTree.Gauge
