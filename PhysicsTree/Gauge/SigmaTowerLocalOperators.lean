/-
  PhysicsTree/Gauge/SigmaTowerLocalOperators.lean

  Local curvature operators compatible with the σ-tower.

  The two-point assigned to a pair of points is `sigmaTowerCurvatureTwoPoint` of
  their Euclidean distance, so the short-distance quotient is the tower's
  asymptotic-freedom limit. The connected four-point is the tower's constant
  `b₀(g)`. Operators acting on different copies of `SigmaObsSpace` commute.

  A stress tensor and a general operator product expansion are not constructed.
  The two-point singularity that is constructed is the one already proved for
  `sigmaTowerCurvatureTwoPoint`.
-/

import PhysicsTree.Gauge.SigmaTowerYmEquivalence
import PhysicsTree.Gauge.SigmaTowerWightmanStrength

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

/-- Vacuum two-point of curvature insertions at `x` and `y`, taken from the tower profile. -/
noncomputable def curvatureCorrelator (g : CartanFamily) (x y : EuclidSpacetime4) : ℝ :=
  sigmaTowerCurvatureTwoPoint g ‖x - y‖

theorem curvatureCorrelator_eq_tower (g : CartanFamily) (x y : EuclidSpacetime4) :
    curvatureCorrelator g x y = sigmaTowerCurvatureTwoPoint g ‖x - y‖ := rfl

theorem curvatureCorrelator_translation (g : CartanFamily)
    (x y a : EuclidSpacetime4) :
    curvatureCorrelator g (x + a) (y + a) = curvatureCorrelator g x y := by
  unfold curvatureCorrelator
  congr 1
  have hxy : x + a - (y + a) = x - y := by abel
  simp [hxy]

/-- The short-distance quotient of the local two-point is the tower's coefficient `b₀(g)`. -/
theorem curvatureCorrelator_short_distance (g : CartanFamily) :
    Filter.Tendsto
      (fun r : ℝ => r ^ 8 * (Real.log (1 / r)) ^ 2 * sigmaTowerCurvatureTwoPoint g r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pureYMBeta0 g : ℝ)) :=
  sigmaTower_short_distance_af g

/-- Connected four-point of the tower witness: the constant `b₀(g)`. -/
theorem sigma_tower_connected_four_point
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) (v : SigmaObsSpace N) :
    (sigmaTowerContinuumOSData g hg N).connectedFourPoint v = (pureYMBeta0 g : ℝ) := by
  simp [sigmaTowerContinuumOSData]

/-- Curvature insertion on one tower: the vacuum amplitude is sent to the first shell. -/
def curvatureEnd {N : ℕ} : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N where
  toFun x := (0, fun j => if j = 0 then x.1 else 0)
  map_add' x y := by
    apply Prod.ext
    · simp
    · funext j
      by_cases hj : j = 0 <;> simp [hj]
  map_smul' c x := by
    apply Prod.ext
    · simp
    · funext j
      by_cases hj : j = 0 <;> simp [hj]

theorem curvatureEnd_on_vacuum {N : ℕ} :
    curvatureEnd ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) = sigmaShellVec (0 : Fin (N + 1)) := by
  apply Prod.ext
  · simp [curvatureEnd, sigmaShellVec]
  · funext j
    by_cases hj : j = 0 <;> simp [curvatureEnd, sigmaShellVec, hj]

/-- Operator supported on the first tower factor. -/
def leftEnd {N : ℕ} (A : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N) :
    SigmaObsSpace N × SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N × SigmaObsSpace N :=
  A.prodMap LinearMap.id

/-- Operator supported on the second tower factor. -/
def rightEnd {N : ℕ} (B : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N) :
    SigmaObsSpace N × SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N × SigmaObsSpace N :=
  LinearMap.id.prodMap B

/-- Insertions on different supports commute. -/
theorem separated_support_commute {N : ℕ}
    (A B : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N) :
    (leftEnd A).comp (rightEnd B) = (rightEnd B).comp (leftEnd A) := by
  apply LinearMap.ext
  intro v
  cases v with
  | mk p q =>
    simp [leftEnd, rightEnd, LinearMap.prodMap_apply]

end PhysicsTree.Gauge
