/-
  PhysicsTree/Gauge/CurvatureShellSchwingerBridge.lean
  ===================================================

  Curvature-shell path integrals → continuum Schwinger functional → Clay input.

  • `ymSpectralSchwinger g K n f` — finite-shell smeared-curvature expectations on `ℝ⁴`.
  • `ymContinuumSchwingerN g n f` — `K → ∞` limit (`limUnder Filter.atTop`).

  Given `YMFlatAnalyticResidual`, `ScaleFreeZeroModeClosure` proves OS0–OS4 on the limit.
  `YMFlatFaithfulSchwingerPackage` adds temperedness + group-pinned AF →
  `FaithfulJaffeWittenYMData`, convergence from `ymSpectralTruncationSequence`,
  and faithful Clay closure.

  **Open:** `Nonempty (YMFlatFaithfulSchwingerPackage g hg)` — inhabit the residual fields.
-/

import PhysicsTree.Gauge.ScaleFreeZeroModeClosure
import PhysicsTree.Gauge.FaithfulClayClosure
import PhysicsTree.Gauge.AssembledClayRoutes

open Filter Topology
open scoped SchwartzMap

set_option maxHeartbeats 800000

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

theorem ym_continuum_schwinger_is_shell_limit (g : CartanFamily) (n : ℕ)
    (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ymContinuumSchwingerN g n f =
      limUnder Filter.atTop (fun K : ℕ => ymSpectralSchwinger g K n f) := rfl

structure YMFlatFaithfulSchwingerPackage (g : CartanFamily) (hg : isValidCompactSimple g)
    extends YMFlatAnalyticResidual g hg where
  gap_eq_spine : gap = scaleFreeMassGap g
  os0_tempered :
    ∀ n : ℕ, ∃ (k m : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ f : Fin n → 𝓢(EuclidSpacetime4, ℂ),
        ‖ymContinuumSchwingerN g n f‖ ≤ C * ∏ i : Fin n, SchwartzMap.seminorm ℂ k m (f i)
  mollifier : ℕ → 𝓢(EuclidSpacetime4, ℂ)
  localCurv2Pt : ℝ → ℝ
  afUnitCoeff : ℝ
  afUnitCoeff_pos : 0 < afUnitCoeff
  localCurv2Pt_from_schwinger : ∀ r : ℝ, 0 < r →
    Filter.Tendsto
      (fun k : ℕ =>
        (connSchwinger2 (ymContinuumSchwingerN g) (mollifier k)
          (euclidSchwartzCLM (.refl ℝ EuclidSpacetime4) (spatialShiftVec r) (mollifier k))).re)
      Filter.atTop
      (nhds (localCurv2Pt r))
  short_distance_group_pinned_af :
    Filter.Tendsto
      (fun r : ℝ =>
        r ^ 8 * (2 * (pureYMBeta0 g : ℝ) * Real.log (1 / (r * scaleFreeLambdaYM))) ^ 2 *
          localCurv2Pt r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((lieDim g : ℝ) * afUnitCoeff))

private def residualOf {g : CartanFamily} {hg : isValidCompactSimple g}
    (P : YMFlatFaithfulSchwingerPackage g hg) : YMFlatAnalyticResidual g hg :=
  P.toYMFlatAnalyticResidual

private theorem ym_truncation_path_expectation_eq_spectral
    (g : CartanFamily) (_hg : isValidCompactSimple g)
    (K n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    spectralPathExpectation (ymActionAt g K) (ymSchwartzObsAt g K n f) =
      ymSpectralSchwinger g K n f := rfl

private theorem ym_truncation_sequence_expectation_eq
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (K n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    spectralPathExpectation ((ymSpectralTruncationSequence g hg).actionAt K)
      ((ymSpectralTruncationSequence g hg).schwartzObsAt K n f) =
      ymSpectralSchwinger g K n f := by
  unfold ymSpectralTruncationSequence
  exact ym_truncation_path_expectation_eq_spectral g hg K n f

noncomputable def YMFlatFaithfulSchwingerPackage.toFaithfulJaffeWittenYMData
    {g : CartanFamily} {hg : isValidCompactSimple g}
    (P : YMFlatFaithfulSchwingerPackage g hg) : FaithfulJaffeWittenYMData g where
  schwingerN := ymContinuumSchwingerN g
  os0_unit := ymContinuum_os0_unit g hg (residualOf P)
  os0_add_slot := ymContinuum_os0_add_slot g hg (residualOf P)
  os0_smul_slot := ymContinuum_os0_smul_slot g hg (residualOf P)
  os0_hermitian := ymContinuum_os0_hermitian g hg (residualOf P)
  os0_tempered := P.os0_tempered
  os1_euclid_invariant := ymContinuum_os1_euclid_invariant g hg (residualOf P)
  os2_reflection_pos := ymContinuum_os2_reflection_pos g hg (residualOf P)
  os3_symmetric := ymContinuum_os3_symmetric g hg (residualOf P)
  lambdaYM := scaleFreeLambdaYM
  cGap := scaleFreeMassGap g
  gap := scaleFreeMassGap g
  lambdaYM_pos := scaleFreeLambdaYM_pos
  cGap_pos := (scaleFreeMassGap_pos g hg).1
  gap_lower_bound := by
    show scaleFreeMassGap g * scaleFreeLambdaYM ≤ scaleFreeMassGap g
    unfold scaleFreeLambdaYM
    simp only [mul_one, le_refl]
  os4_exp_clustering := fun t ht X h => by
    have h' := (residualOf P).time_decay t ht X h
    rw [← P.gap_eq_spine]
    exact h'
  excTest := ymExcTest
  excTest_pos_variance := (residualOf P).exc_variance
  excitedEnergyUpper := ymExcitedEnergyUpper g
  excTest_finite_rate := ymContinuum_excTest_finite_rate g hg (residualOf P)
  ursell4_nonzero := (residualOf P).ursell_nonzero
  mollifier := P.mollifier
  localCurv2Pt := P.localCurv2Pt
  afUnitCoeff := P.afUnitCoeff
  afUnitCoeff_pos := P.afUnitCoeff_pos
  localCurv2Pt_from_schwinger := P.localCurv2Pt_from_schwinger
  short_distance_group_pinned_af := P.short_distance_group_pinned_af

noncomputable def YMFlatFaithfulSchwingerPackage.toScaleFreeContinuumSchwingerLimit
    {g : CartanFamily} {hg : isValidCompactSimple g}
    (P : YMFlatFaithfulSchwingerPackage g hg) : ScaleFreeContinuumSchwingerLimit g where
  truncation := ymSpectralTruncationSequence g hg
  continuumSchwinger := P.toFaithfulJaffeWittenYMData
  lambda_unit := rfl
  gap_matches_spine := rfl
  cGap_spine := le_rfl
  spectral_schwinger_converges := fun n f => by
    have ht := ymSpectralSchwinger_tendsto g hg (residualOf P) n f
    rw [show P.toFaithfulJaffeWittenYMData.schwingerN n f = ymContinuumSchwingerN g n f from rfl]
    convert ht using 1
    funext K
    exact ym_truncation_sequence_expectation_eq g hg K n f

def CurvatureShellFaithfulSchwingerProblem (g : CartanFamily) (hg : isValidCompactSimple g) :
    Prop :=
  Nonempty (YMFlatFaithfulSchwingerPackage g hg)

theorem curvature_shell_faithful_schwinger_closes_faithful_clay
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (h : CurvatureShellFaithfulSchwingerProblem g hg) :
    Nonempty (FaithfulJaffeWittenClayClosure g) :=
  faithfulYM_closes_clay_with_o3_unitarity g hg h.some.toFaithfulJaffeWittenYMData

theorem curvature_shell_schwinger_bridge
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (P : YMFlatFaithfulSchwingerPackage g hg) :
    (∀ n (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
        Filter.Tendsto (fun K : ℕ => ymSpectralSchwinger g K n f) Filter.atTop
          (nhds (P.toFaithfulJaffeWittenYMData.schwingerN n f))) ∧
      Nonempty (ScaleFreeContinuumSchwingerLimit g) ∧
      Nonempty (FaithfulJaffeWittenClayClosure g) ∧
      Pure4DZeroModeInhabitation g := by
  refine ⟨fun n f => ?_, ⟨P.toScaleFreeContinuumSchwingerLimit⟩, ?_, ?_⟩
  · rw [show P.toFaithfulJaffeWittenYMData.schwingerN n f = ymContinuumSchwingerN g n f from rfl]
    exact ymSpectralSchwinger_tendsto g hg (residualOf P) n f
  · exact faithfulYM_closes_clay_with_o3_unitarity g hg P.toFaithfulJaffeWittenYMData
  · exact scale_free_continuum_limit_inhabits_pure4d g P.toScaleFreeContinuumSchwingerLimit

theorem ym_flat_residual_is_r4_zero_mode
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg) :
    R.toR4ZeroMode.schwingerN = ymContinuumSchwingerN g := rfl

end PhysicsTree.Gauge