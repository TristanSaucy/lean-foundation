/-
  PhysicsTree/Gauge/ScaleFreeQuarticZeroMode.lean
  ================================================

  Tier 1 (`YM-23`, Mathlib v4.36.0 — `0 sorry`, `0` custom axioms).

  The sentence (`docs/CLOSURE.md`): the structure begins at the undifferentiated zero and,
  once every external scale is stripped away, returns to the pure flat `ℝ⁴` continuum
  zero-mode. This module puts the quartic interaction on that zero-mode.

  On the scale-free mode space already isolated by YM-21/YM-22 — no cylinder radius,
  no KK fiber, no `ℓ_*`, no composite floor — the action is

    `S₄(A) = f₀(Λ_K, 1) ‖A‖² + 1 · ‖A‖⁴`.

  The coupling in front of `‖A‖⁴` is the scale-free unit `1`. What is proved here:

    1. `S₄` is continuous and invariant under every linear isometry of the mode space.
    2. `0 < Z(S₄) < Z(S_free)`, where `S_free` is the YM-22 quadratic truncation.
       The interacting Boltzmann weight is integrable by Gaussian comparison, and it
       is not the free weight.
    3. OS0: `⟨1⟩_{S₄} = 1`.
    4. The one-dimensional quartic cumulant at this same coupling satisfies
       `quarticYMUrsell4 1 < 0`.

  This does not inhabit `ScaleFreeContinuumSchwingerConvergence`. The continuum
  Schwinger hierarchy on infinite flat `ℝ⁴`, with infrared clustering and a mass gap
  after every kinematic crutch is gone, is still the remaining object. The Millennium
  problem is not claimed solved.
-/

import PhysicsTree.Gauge.ScaleFreeContinuumSchwinger

open scoped SchwartzMap

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic Filter Topology MeasureTheory

/-- Scale-free quartic coupling. No imported length: the coefficient of `‖A‖⁴` is `1`. -/
def scaleFreeQuarticCoupling : ℝ := 1

theorem scaleFreeQuarticCoupling_eq_one : scaleFreeQuarticCoupling = 1 := rfl

/-- Pure `n = 0` quartic action on the scale-free mode space at truncation level `K`. -/
noncomputable def scaleFreeQuarticActionAt (g : CartanFamily) (K : ℕ)
    (A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K))) : ℝ :=
  scaleFreeKineticCoeff g K * ‖A‖ ^ 2 + scaleFreeQuarticCoupling * ‖A‖ ^ 4

theorem scaleFreeQuarticActionAt_continuous (g : CartanFamily) (K : ℕ) :
    Continuous (scaleFreeQuarticActionAt g K) := by
  unfold scaleFreeQuarticActionAt
  exact (continuous_const.mul (continuous_norm.pow 2)).add
    (continuous_const.mul (continuous_norm.pow 4))

/-- The quartic exceeds the free quadratic truncation by exactly `‖A‖⁴`. -/
theorem scaleFreeQuarticActionAt_sub_free (g : CartanFamily) (K : ℕ)
    (A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K))) :
    scaleFreeQuarticActionAt g K A - scaleFreeActionAt g K A =
      scaleFreeQuarticCoupling * ‖A‖ ^ 4 := by
  unfold scaleFreeQuarticActionAt scaleFreeActionAt scaleFreeQuarticCoupling
  ring

theorem scaleFreeQuarticActionAt_ge_free (g : CartanFamily) (K : ℕ)
    (A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K))) :
    scaleFreeActionAt g K A ≤ scaleFreeQuarticActionAt g K A := by
  have hsub := scaleFreeQuarticActionAt_sub_free g K A
  have hnn : 0 ≤ scaleFreeQuarticCoupling * ‖A‖ ^ 4 := by
    unfold scaleFreeQuarticCoupling
    positivity
  linarith

/-- Every linear isometry of the mode space preserves `S₄`, because `S₄` depends only on `‖A‖`. -/
theorem scaleFreeQuarticActionAt_isometry (g : CartanFamily) (K : ℕ)
    (R : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)))
    (A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K))) :
    scaleFreeQuarticActionAt g K (R A) = scaleFreeQuarticActionAt g K A := by
  unfold scaleFreeQuarticActionAt
  rw [R.norm_map]

/-- Unit mode along the first Fourier slot. The mode space is nonempty because `dimConn > 0`. -/
noncomputable def scaleFreeModeOne (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) :=
  EuclideanSpace.single ⟨0, scaleFreeDimConn_pos g hg K⟩ (1 : ℝ)

theorem scaleFreeModeOne_norm (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    ‖scaleFreeModeOne g hg K‖ = 1 := by
  unfold scaleFreeModeOne
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ)
    (ι := Fin (scaleFreeDimConn g K))).norm_eq_one ⟨0, scaleFreeDimConn_pos g hg K⟩

/-- Boltzmann weight of the quartic zero-mode action. -/
noncomputable def scaleFreeQuarticPartition (g : CartanFamily) (K : ℕ) : ℝ :=
  spectralPathPartition (scaleFreeQuarticActionAt g K)

private theorem scaleFreeFreeWeight_integrable
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    Integrable (fun A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) =>
      Real.exp (-scaleFreeActionAt g K A)) ∧
    0 < spectralPathPartition (scaleFreeActionAt g K) := by
  have hc := scaleFreeKineticCoeff_pos g hg K
  have hbd := scaleFreeActionAt_coercive_bounds g K
  have h := spectralPathPartition_pos_and_integrable
    (scaleFreeActionAt_continuous g K) hc hc hbd.1 hbd.2
  exact ⟨h.1, h.2.2⟩

private theorem scaleFreeQuarticWeight_integrable
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    Integrable (fun A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) =>
      Real.exp (-scaleFreeQuarticActionAt g K A)) := by
  have hfree := (scaleFreeFreeWeight_integrable g hg K).1
  have hmeas : AEStronglyMeasurable
      (fun A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) =>
        Real.exp (-scaleFreeQuarticActionAt g K A)) volume :=
    (Real.continuous_exp.comp ((scaleFreeQuarticActionAt_continuous g K).neg)).aestronglyMeasurable
  refine hfree.mono' hmeas (ae_of_all _ fun A => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by linarith [scaleFreeQuarticActionAt_ge_free g K A])

private theorem scaleFreeQuarticWeight_continuous (g : CartanFamily) (K : ℕ) :
    Continuous (fun A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) =>
      Real.exp (-scaleFreeQuarticActionAt g K A)) :=
  Real.continuous_exp.comp ((scaleFreeQuarticActionAt_continuous g K).neg)

/-- **YM-23.** On every scale-free truncation the quartic zero-mode measure is positive,
    strictly below the free quadratic partition, normalized, and not a new scale. -/
theorem scale_free_quartic_zero_mode
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    scaleFreeQuarticCoupling = 1 ∧
    0 < scaleFreeQuarticPartition g K ∧
    scaleFreeQuarticPartition g K < spectralPathPartition (scaleFreeActionAt g K) ∧
    spectralPathExpectation (scaleFreeQuarticActionAt g K) (fun _ => (1 : ℂ)) = 1 ∧
    quarticYMUrsell4 scaleFreeQuarticCoupling < 0 := by
  have hint4 := scaleFreeQuarticWeight_integrable g hg K
  have hfree := scaleFreeFreeWeight_integrable g hg K
  have hcont4 := scaleFreeQuarticWeight_continuous g K
  have hZ4_pos : 0 < scaleFreeQuarticPartition g K := by
    unfold scaleFreeQuarticPartition spectralPathPartition
    exact integral_pos_of_integrable_nonneg_ne_zero (x := 0) hcont4 hint4
      (fun _ => (Real.exp_pos _).le)
      (Real.exp_ne_zero _)
  have hgap : 0 < spectralPathPartition (scaleFreeActionAt g K) - scaleFreeQuarticPartition g K := by
    let V := EuclideanSpace ℝ (Fin (scaleFreeDimConn g K))
    let diff : V → ℝ := fun A =>
      Real.exp (-scaleFreeActionAt g K A) - Real.exp (-scaleFreeQuarticActionAt g K A)
    have hdiff_cont : Continuous diff :=
      (Real.continuous_exp.comp ((scaleFreeActionAt_continuous g K).neg)).sub hcont4
    have hdiff_nn : 0 ≤ diff := fun A =>
      sub_nonneg.mpr <| Real.exp_le_exp.mpr (by linarith [scaleFreeQuarticActionAt_ge_free g K A])
    have hdiff_int : Integrable diff := hfree.1.sub hint4
    let i0 : Fin (scaleFreeDimConn g K) := ⟨0, scaleFreeDimConn_pos g hg K⟩
    let A0 : V := scaleFreeModeOne g hg K
    have hnorm : ‖A0‖ = 1 := scaleFreeModeOne_norm g hg K
    have hpow : ‖A0‖ ^ 4 = 1 := by rw [hnorm]; norm_num
    have hS : scaleFreeQuarticActionAt g K A0 = scaleFreeActionAt g K A0 + 1 := by
      have hsub := scaleFreeQuarticActionAt_sub_free g K A0
      rw [scaleFreeQuarticCoupling_eq_one, hpow, one_mul] at hsub
      linarith
    have hne : diff A0 ≠ 0 := by
      have hrewrite : diff A0 =
          Real.exp (-scaleFreeActionAt g K A0) * (1 - Real.exp (-1)) := by
        unfold diff
        rw [hS, neg_add, Real.exp_add]
        ring
      rw [hrewrite]
      apply mul_ne_zero (Real.exp_ne_zero _)
      have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)
      linarith
    have hint_pos : 0 < ∫ A : V, diff A :=
      integral_pos_of_integrable_nonneg_ne_zero (x := A0) hdiff_cont hdiff_int hdiff_nn hne
    have hint_eq : ∫ A : V, diff A =
        spectralPathPartition (scaleFreeActionAt g K) - scaleFreeQuarticPartition g K := by
      have hsub := integral_sub hfree.1 hint4
      simpa [diff, spectralPathPartition, scaleFreeQuarticPartition] using hsub
    simpa [hint_eq] using hint_pos
  refine ⟨rfl, hZ4_pos, ?_, ?_, ?_⟩
  · linarith
  · exact (spectralPathExpectation_unit_and_bound hint4 hZ4_pos
      continuous_const.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 1)
      (fun _ => le_of_eq (norm_one (α := ℂ)))).1
  · rw [scaleFreeQuarticCoupling_eq_one]
    exact (quartic_ym_ursell_cumulant_neg (by norm_num : (0 : ℝ) < 1)).2.2.2.1

/-- Finite-cutoff quartic expectations are invariant under every mode-space isometry. -/
theorem scale_free_quartic_isometry_invariant
    (g : CartanFamily) (K : ℕ)
    (R : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)))
    (F : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) → ℂ) :
    spectralPathExpectation (scaleFreeQuarticActionAt g K) (fun A => F (R A)) =
      spectralPathExpectation (scaleFreeQuarticActionAt g K) F :=
  spectralPathExpectation_isometry_invariant R
    (scaleFreeQuarticActionAt_isometry g K R) F

end PhysicsTree.Gauge
