/-
  PhysicsTree/Gauge/FlatR4LocalOperators.lean

  Curvature insertions labeled by points of the flat `ℝ⁴` that
  `fiber_r5_to_zero_isolates_4d_zero_mode` isolates.

  A point of `EuclidSpacetime4` is the support label. Translating the label
  translates the insertion, and the vacuum two-point is the tower profile of
  the Euclidean distance, so it is invariant under a common translation and
  under time reflection `Θ`. A finite smear keeps that two-point. The
  endomorphism on `SigmaObsSpace` is `curvatureEnd` for every label; a finite
  smear multiplies it by the total weight. Operators placed on two copies of
  the tower commute, and separated closed balls in `ℝ⁴` are disjoint.

  The fiber theorem supplies the coordinate space. It does not build these
  operators. A stress tensor and a general operator product expansion are not
  constructed.
-/

import PhysicsTree.Gauge.SigmaTowerLocalOperators

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

/-- Curvature insertion at one point of the flat `ℝ⁴`. -/
structure FlatCurvature (N : ℕ) where
  atPoint : EuclidSpacetime4

/-- The tower endomorphism of an insertion. It does not read the point. -/
def flatOp {N : ℕ} (_c : FlatCurvature N) : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N :=
  curvatureEnd

/-- Translate the support point. -/
def translateFlat {N : ℕ} (a : EuclidSpacetime4) (c : FlatCurvature N) : FlatCurvature N where
  atPoint := c.atPoint + a

theorem translateFlat_point {N : ℕ} (a : EuclidSpacetime4) (c : FlatCurvature N) :
    (translateFlat a c).atPoint = c.atPoint + a := rfl

theorem translateFlat_op {N : ℕ} (a : EuclidSpacetime4) (c : FlatCurvature N) :
    flatOp (translateFlat a c) = flatOp c := rfl

theorem flatOp_on_vacuum {N : ℕ} (c : FlatCurvature N) :
    flatOp c ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) = sigmaShellVec (0 : Fin (N + 1)) := by
  simpa [flatOp] using curvatureEnd_on_vacuum (N := N)

theorem flat_correlator_translation (g : CartanFamily) {N : ℕ}
    (a : EuclidSpacetime4) (c d : FlatCurvature N) :
    curvatureCorrelator g (translateFlat a c).atPoint (translateFlat a d).atPoint =
      curvatureCorrelator g c.atPoint d.atPoint := by
  simp [translateFlat, curvatureCorrelator_translation]

/-- Time reflection preserves the tower two-point, because `Θ` is an isometry. -/
theorem curvatureCorrelator_timeReflection (g : CartanFamily) (x y : EuclidSpacetime4) :
    curvatureCorrelator g (timeReflection4 x) (timeReflection4 y) =
      curvatureCorrelator g x y := by
  unfold curvatureCorrelator
  congr 1
  have hsub : timeReflection4 x - timeReflection4 y = timeReflection4 (x - y) := by
    ext μ
    fin_cases μ <;> simp [timeReflection4_apply] <;> ring
  rw [hsub, timeReflection4_norm]

/-- Closed ball of radius `r` about the insertion point. -/
noncomputable def flatSupport {N : ℕ} (c : FlatCurvature N) (r : ℝ) : Set EuclidSpacetime4 :=
  Metric.closedBall c.atPoint r

theorem flatSupport_disjoint_of_separated {N : ℕ}
    (c d : FlatCurvature N) {r s : ℝ} (h : r + s < ‖c.atPoint - d.atPoint‖) :
    Disjoint (flatSupport c r) (flatSupport d s) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rw [flatSupport, Metric.mem_closedBall, dist_eq_norm] at hz hz'
  have hzc : ‖c.atPoint - z‖ ≤ r := by simpa [norm_sub_rev] using hz
  have hzd : ‖z - d.atPoint‖ ≤ s := by simpa [norm_sub_rev] using hz'
  have htri : ‖c.atPoint - d.atPoint‖ ≤ ‖c.atPoint - z‖ + ‖z - d.atPoint‖ := by
    have hsum : c.atPoint - d.atPoint = (c.atPoint - z) + (z - d.atPoint) := by abel
    rw [hsum]
    exact norm_add_le _ _
  have hle : ‖c.atPoint - d.atPoint‖ ≤ r + s := by linarith
  exact (lt_irrefl ‖c.atPoint - d.atPoint‖) (lt_of_le_of_lt hle h)

/-- Insertions whose support balls are disjoint, placed on two copies of the tower, commute. -/
theorem flat_separated_insertions_commute {N : ℕ}
    (c d : FlatCurvature N) {r s : ℝ} (h : r + s < ‖c.atPoint - d.atPoint‖) :
    Disjoint (flatSupport c r) (flatSupport d s) ∧
      (leftEnd (flatOp c)).comp (rightEnd (flatOp d)) =
        (rightEnd (flatOp d)).comp (leftEnd (flatOp c)) := by
  refine ⟨flatSupport_disjoint_of_separated c d h, ?_⟩
  simpa [flatOp] using separated_support_commute (N := N) curvatureEnd curvatureEnd

/-- Finitely supported smear: a weight and a point of `ℝ⁴` at each sample. -/
structure FiniteSmear (N n : ℕ) where
  weight : Fin n → ℂ
  point : Fin n → EuclidSpacetime4

/-- Translate every sample point. -/
def translateSmear {N n : ℕ} (a : EuclidSpacetime4) (s : FiniteSmear N n) : FiniteSmear N n where
  weight := s.weight
  point := fun i => s.point i + a

/-- Smeared endomorphism. It depends on the weights and not on the sample points. -/
def smearOp {N n : ℕ} (s : FiniteSmear N n) : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N :=
  (∑ i : Fin n, s.weight i) • curvatureEnd

theorem smearOp_eq_total_weight {N n : ℕ} (s : FiniteSmear N n) :
    smearOp s = (∑ i : Fin n, s.weight i) • curvatureEnd := rfl

theorem translateSmear_op {N n : ℕ} (a : EuclidSpacetime4) (s : FiniteSmear N n) :
    smearOp (translateSmear a s) = smearOp s := by
  simp [smearOp, translateSmear]

/-- Vacuum two-point of two finite smears, summed from the tower profile. -/
noncomputable def smearTwoPoint (g : CartanFamily) {N n : ℕ}
    (s t : FiniteSmear N n) : ℂ :=
  ∑ i : Fin n, ∑ j : Fin n,
    star (s.weight i) * t.weight j *
      ((curvatureCorrelator g (s.point i) (t.point j) : ℝ) : ℂ)

theorem smearTwoPoint_translation (g : CartanFamily) {N n : ℕ}
    (a : EuclidSpacetime4) (s t : FiniteSmear N n) :
    smearTwoPoint g (translateSmear a s) (translateSmear a t) = smearTwoPoint g s t := by
  simp only [smearTwoPoint, translateSmear]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [curvatureCorrelator_translation]

/-- The coordinate space of these labels is the flat return isolated by the fiber limit. -/
theorem flat_labels_use_isolated_r4 :
    dimKaluzaKlein = dimSpacetime + fib 2 ∧
      (∀ {R₅ pSq : ℝ} (n : ℕ), 0 < R₅ → 0 ≤ pSq → 1 ≤ n →
        1 / R₅ ≤ Real.sqrt (pSq + ((n : ℝ) / R₅) ^ 2)) ∧
      (∀ {t : ℝ} (n : ℕ), 0 < t → 1 ≤ n →
        Filter.Tendsto
          (fun R₅ : ℝ => Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds 0)) :=
  fiber_r5_to_zero_isolates_4d_zero_mode

end PhysicsTree.Gauge
