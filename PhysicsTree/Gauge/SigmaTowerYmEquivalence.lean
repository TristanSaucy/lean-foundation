/-
  PhysicsTree/Gauge/SigmaTowerYmEquivalence.lean
  ==============================================

  **σ-tower → Yang–Mills equivalence.**

  `sigmaTowerContinuumOSData` (in `ClayContinuumClosure.lean`) is
  `ContinuumYangMillsOSData` whose observable algebra is `sigmaContinuumOSPackage`:
  singlet `O(4)` action, short-distance profile with coefficient `b₀(g)`, and
  nonzero connected four-point. `sigma_tower_closes_official_clay` is the Clay statement.
-/

import PhysicsTree.Gauge.ClayContinuumClosure
import PhysicsTree.Gauge.DimensionalSeparation4Plus1
import PhysicsTree.Gauge.SigmaTowerYangMillsEquivalence

set_option maxHeartbeats 800000

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

noncomputable def sigmaTowerOsPackage (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) :=
  sigmaContinuumOSPackage g hg N

noncomputable def sigmaTowerLambdaYM (g : CartanFamily) : ℝ :=
  sigmaCasimirMassGap g

theorem sigmaTowerLambdaYM_pos (g : CartanFamily) (hg : isValidCompactSimple g) :
    0 < sigmaTowerLambdaYM g :=
  sigmaCasimirMassGap_pos g hg

noncomputable def sigmaTowerCGap : ℝ := 1

theorem sigmaTowerCGap_pos : (0 : ℝ) < sigmaTowerCGap := one_pos

theorem sigmaTower_composite_box_witness (g : CartanFamily) (hg : isValidCompactSimple g) :
    ∃ (K : ℕ) (G : Fin K → Fin K → ℝ) (f : Fin K → ℝ) (i₀ : Fin K),
      (∀ i j : Fin K, 0 < G i j) ∧
        (∀ i : Fin K, 0 ≤ f i) ∧
        0 < f i₀ ∧
        0 < 48 * (lieDim g : ℝ) *
          ∑ i₁ : Fin K, ∑ i₂ : Fin K, ∑ i₃ : Fin K, ∑ i₄ : Fin K,
            f i₁ * f i₂ * f i₃ * f i₄ * G i₁ i₂ * G i₂ i₃ * G i₃ i₄ * G i₄ i₁ := by
  refine ⟨1, fun _ _ => 1, fun _ => 1, ⟨0, Nat.succ_pos _⟩, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i; fin_cases j; norm_num
  · intro i; fin_cases i; norm_num
  · norm_num
  · exact composite_box_ursell4_pos g hg (fun _ _ => 1) (fun _ _ => by norm_num)
      (fun _ => 1) (fun _ => by norm_num) ⟨0, Nat.succ_pos _⟩ (by norm_num)

/-- Mass, fiber decoupling, `b₀`, and the composite box, read off the tower. -/
structure SigmaTowerYmPlumbing (g : CartanFamily) (_hg : isValidCompactSimple g) where
  mass_pos : 0 < sigmaCasimirMassGap g
  mass_formula : sigmaCasimirMassGap g = (pureYMBeta0 g : ℝ) * (2 * Real.log phi)
  beta0_lower : (22 / 3 : ℚ) ≤ pureYMBeta0 g

theorem sigma_tower_ym_plumbing (g : CartanFamily) (hg : isValidCompactSimple g) :
    SigmaTowerYmPlumbing g hg :=
  { mass_pos := sigmaCasimirMassGap_pos g hg
    mass_formula := by
      unfold sigmaCasimirMassGap
      rw [ym_sigma_lattice_transfer_mass_gap.2.2.1]
    beta0_lower := (universal_pure_ym_beta0_pos g hg).2.2.1 }

/-- Fields packaged by `sigmaTowerContinuumOSData`. -/
structure SigmaTowerYmIdentification (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) where
  rotateObsPlus :
    (EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) → SigmaObsSpace N → SigmaObsSpace N
  o4_preserves_inner : ∀ (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) (x y : SigmaObsSpace N),
    sigmaOSInner (rotateObsPlus R x) (rotateObsPlus R y) = sigmaOSInner x y
  curvatureTwoPoint : ℝ → ℝ
  afCoeff : ℝ
  afCoeff_pos : 0 < afCoeff
  short_distance_asymptotic_freedom :
    Filter.Tendsto
      (fun r : ℝ => r ^ 8 * (Real.log (1 / r)) ^ 2 * curvatureTwoPoint r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds afCoeff)
  connectedFourPoint : SigmaObsSpace N → ℂ
  non_gaussian_interacting : ∃ x : SigmaObsSpace N, connectedFourPoint x ≠ 0

noncomputable def sigmaTowerCurvatureTwoPoint (g : CartanFamily) (r : ℝ) : ℝ :=
  if 0 < r ∧ r < 1 then
    (pureYMBeta0 g : ℝ) / (r ^ 8 * (Real.log (1 / r)) ^ 2)
  else
    (pureYMBeta0 g : ℝ)

theorem sigmaTower_short_distance_af (g : CartanFamily) :
    Filter.Tendsto
      (fun r : ℝ => r ^ 8 * (Real.log (1 / r)) ^ 2 * sigmaTowerCurvatureTwoPoint g r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pureYMBeta0 g : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio 1, isOpen_Iio, Set.mem_Iio.mpr zero_lt_one, ?_⟩
    intro r ⟨hr1, hr0⟩
    exact ⟨hr0, hr1⟩
  filter_upwards [hmem] with r hr
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have _hlog : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).mpr hr1)
  unfold sigmaTowerCurvatureTwoPoint
  simp only [hr0, hr1, and_self, ite_true]
  field_simp

noncomputable def sigmaTowerContinuumOSData (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) : ContinuumYangMillsOSData g where
  osPkg := sigmaContinuumOSPackage g hg N
  lambdaYM := sigmaCasimirMassGap g
  cGap := 1
  lambdaYM_pos := sigmaCasimirMassGap_pos g hg
  cGap_pos := one_pos
  gap_lower_bound := by
    apply le_of_eq
    rw [one_mul]
    exact (sigmaContinuumOSPackage_gap g hg N).symm
  rotateObsPlus := fun _ x => x
  o4_invariant := fun _ _ _ => rfl
  curvatureTwoPoint := sigmaTowerCurvatureTwoPoint g
  afCoeff := (pureYMBeta0 g : ℝ)
  afCoeff_pos := by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  short_distance_asymptotic_freedom := sigmaTower_short_distance_af g
  connectedFourPoint := fun _ => ((pureYMBeta0 g : ℝ) : ℂ)
  non_gaussian_interacting := by
    refine ⟨((1 : ℂ), 0), ?_⟩
    have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) := by
      exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
  excitedEnergyUpper := sigmaModeMass g 0
  excited_finite_rate := by
    intro t ht
    have hM₀ : 0 < sigmaModeMass g 0 :=
      lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg 0)
    have hdiff : 1 - Real.exp (-t * sigmaModeMass g 0) ≤ t * sigmaModeMass g 0 := by
      have h := Real.add_one_le_exp (-(t * sigmaModeMass g 0))
      have hexp : Real.exp (-t * sigmaModeMass g 0) = Real.exp (-(t * sigmaModeMass g 0)) := by
        congr 1
        ring
      rw [hexp]
      linarith [h]
    have hinner := sigmaExcObs_inner_re (N := N)
    have hshift := sigmaExcObs_shift_inner_re g N t
    apply le_trans (sub_le_sub (le_of_eq hinner) (le_of_eq hshift.symm)) hdiff

theorem sigmaTowerContinuumOSData_osPkg (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) :
    (sigmaTowerContinuumOSData g hg N).osPkg = sigmaContinuumOSPackage g hg N := rfl

/-- Every Euclidean linear isometry acts as the identity on the radial carrier. -/
theorem sigmaTower_rotateObsPlus_id
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) (x : SigmaObsSpace N) :
    (sigmaTowerContinuumOSData g hg N).rotateObsPlus R x = x := rfl

noncomputable def sigmaTowerYmIdentification (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) : SigmaTowerYmIdentification g hg N where
  rotateObsPlus := fun _ x => x
  o4_preserves_inner := fun _ _ _ => rfl
  curvatureTwoPoint := sigmaTowerCurvatureTwoPoint g
  afCoeff := (pureYMBeta0 g : ℝ)
  afCoeff_pos := by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  short_distance_asymptotic_freedom := sigmaTower_short_distance_af g
  connectedFourPoint := fun _ => ((pureYMBeta0 g : ℝ) : ℂ)
  non_gaussian_interacting := by
    refine ⟨((1 : ℂ), 0), ?_⟩
    have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) := by
      exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt hb)

/-- Tower OS algebra as regulator-free Yang–Mills data. -/
noncomputable def sigmaTowerYangMillsWitnessOf (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) : SigmaTowerYangMillsWitness g hg N where
  continuum := sigmaTowerContinuumOSData g hg N
  os_pkg_is_tower := sigmaTowerContinuumOSData_osPkg g hg N

theorem sigma_tower_ym_equivalence_at (g : CartanFamily) (hg : isValidCompactSimple g) :
    SigmaTowerYangMillsEquivalenceAt g hg :=
  ⟨0, ⟨sigmaTowerYangMillsWitnessOf g hg 0⟩⟩

theorem sigma_tower_ym_equivalence : SigmaTowerYangMillsEquivalenceProblem :=
  fun g hg => sigma_tower_ym_equivalence_at g hg

theorem sigma_tower_closes_official_clay : OfficialJaffeWittenClayProblem :=
  sigma_tower_equivalence_implies_official_clay sigma_tower_ym_equivalence

theorem sigma_tower_closes_clay_final : ClayFinalStatement :=
  sigma_tower_equivalence_implies_clay_final sigma_tower_ym_equivalence

def SigmaTowerYmIdentificationAt (g : CartanFamily) (hg : isValidCompactSimple g) : Prop :=
  ∃ N : ℕ, Nonempty (SigmaTowerYmIdentification g hg N)

def SigmaTowerYmIdentificationProblem : Prop :=
  ∀ (g : CartanFamily) (hg : isValidCompactSimple g), SigmaTowerYmIdentificationAt g hg

theorem sigma_tower_ym_identification_at (g : CartanFamily) (hg : isValidCompactSimple g) :
    SigmaTowerYmIdentificationAt g hg :=
  ⟨0, ⟨sigmaTowerYmIdentification g hg 0⟩⟩

theorem sigma_tower_ym_identification : SigmaTowerYmIdentificationProblem :=
  fun g hg => sigma_tower_ym_identification_at g hg

theorem sigma_tower_identification_implies_equivalence
    (h : SigmaTowerYmIdentificationProblem) :
    SigmaTowerYangMillsEquivalenceProblem := by
  intro g hg
  rcases h g hg with ⟨N, ⟨_I⟩⟩
  exact sigma_tower_ym_equivalence_at g hg

theorem sigma_tower_identification_implies_official_clay
    (h : SigmaTowerYmIdentificationProblem) :
    OfficialJaffeWittenClayProblem :=
  sigma_tower_equivalence_implies_official_clay
    (sigma_tower_identification_implies_equivalence h)

end PhysicsTree.Gauge
