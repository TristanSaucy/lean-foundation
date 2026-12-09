/-
  PhysicsTree/Gauge/JaffeWittenChecklist.lean
  ===========================================

  Machine-checked map from the Jaffe–Witten / Clay Mathematics Institute problem
  (core conditions + Euclidean OS axioms + mass gap) to the existing structures and
  closure theorems in `lean-foundation`.

  Human guide: `docs/CLAY.md`. Entry point: `ClaySpecifications.lean`.

  No new analytic content — only named checklist Props and wiring proofs.
-/

import PhysicsTree.Gauge.ClaySpecifications
import PhysicsTree.Gauge.DimensionalSeparation4Plus1
import PhysicsTree.Gauge.AssembledClayRoutes

open scoped SchwartzMap

namespace PhysicsTree.Gauge

open PhysicsTree.Core

namespace JaffeWittenChecklist

/-!
  §1 — Core problem conditions (`FaithfulJaffeWittenYMData` fields)
-/

def core_non_gaussian {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) : Prop :=
  ∃ f₁ f₂ f₃ f₄ : 𝓢(EuclidSpacetime4, ℂ),
    ursellCumulant4 F.schwingerN f₁ f₂ f₃ f₄ ≠ 0

theorem core_non_gaussian_of {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) :
    core_non_gaussian F :=
  F.ursell4_nonzero

def core_mass_gap_scale {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) : Prop :=
  0 < F.cGap * F.lambdaYM ∧ F.cGap * F.lambdaYM ≤ F.gap

theorem core_mass_gap_scale_of {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) :
    core_mass_gap_scale F :=
  ⟨mul_pos F.cGap_pos F.lambdaYM_pos, F.gap_lower_bound⟩

def core_asymptotic_freedom {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) : Prop :=
  0 < F.afUnitCoeff ∧
    Filter.Tendsto
      (fun r : ℝ =>
        r ^ 8 * (2 * (pureYMBeta0 g : ℝ) * Real.log (1 / (r * F.lambdaYM))) ^ 2 * F.localCurv2Pt r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((lieDim g : ℝ) * F.afUnitCoeff))

theorem core_asymptotic_freedom_of {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) :
    core_asymptotic_freedom F :=
  ⟨F.afUnitCoeff_pos, F.short_distance_group_pinned_af⟩

def faithful_core_conditions (g : CartanFamily) (F : FaithfulJaffeWittenYMData g) : Prop :=
  core_non_gaussian F ∧ core_mass_gap_scale F ∧ core_asymptotic_freedom F

theorem faithful_core_conditions_of {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) :
    faithful_core_conditions g F :=
  ⟨core_non_gaussian_of F, core_mass_gap_scale_of F, core_asymptotic_freedom_of F⟩

/-!
  §2 — Osterwalder–Schrader axioms (explicit Props, proved from `FaithfulJaffeWittenYMData`)
-/

def os0_unit {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) : Prop :=
  F.schwingerN 0 ![] = 1

def os0_tempered {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) : Prop :=
  ∀ n : ℕ, ∃ (k m : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ f : Fin n → 𝓢(EuclidSpacetime4, ℂ),
      ‖F.schwingerN n f‖ ≤ C * ∏ i : Fin n, SchwartzMap.seminorm ℂ k m (f i)

def os1_E4 {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) : Prop :=
  ∀ (n : ℕ) (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) (a : EuclidSpacetime4)
      (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    F.schwingerN n (fun i => euclidSchwartzCLM R a (f i)) = F.schwingerN n f

def os2_reflection_positive {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) : Prop :=
  ∀ X : ℂ × PosTimeSchwartz4, 0 ≤ (schwingerOSPairing F.schwingerN X X).re

def os3_symmetric {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    F.schwingerN n (f ∘ σ) = F.schwingerN n f

def os4_clustering {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) : Prop :=
  ∀ (t : ℝ) (ht : 0 < t) (X : ℂ × PosTimeSchwartz4),
    schwingerOSPairing F.schwingerN ((1 : ℂ), 0) X = 0 →
      (schwingerOSPairing F.schwingerN X (X.1, posTimeShiftLM t (le_of_lt ht) X.2)).re ≤
        Real.exp (-t * F.gap) * (schwingerOSPairing F.schwingerN X X).re

def faithful_os_axioms (g : CartanFamily) (F : FaithfulJaffeWittenYMData g) : Prop :=
  os0_unit F ∧ os0_tempered F ∧ os1_E4 F ∧ os2_reflection_positive F ∧
    os3_symmetric F ∧ os4_clustering F

theorem faithful_os_axioms_of {g : CartanFamily} (F : FaithfulJaffeWittenYMData g) :
    faithful_os_axioms g F :=
  ⟨F.os0_unit, F.os0_tempered, F.os1_euclid_invariant, F.os2_reflection_pos,
    F.os3_symmetric, F.os4_exp_clustering⟩

/-- Full Jaffe–Witten Euclidean checklist for faithful Schwinger data `F`. -/
def faithful_jw_specification_met (g : CartanFamily) (F : FaithfulJaffeWittenYMData g) : Prop :=
  faithful_core_conditions g F ∧ faithful_os_axioms g F

theorem faithful_jw_specification_met_of (g : CartanFamily) (F : FaithfulJaffeWittenYMData g) :
    faithful_jw_specification_met g F :=
  ⟨faithful_core_conditions_of F, faithful_os_axioms_of F⟩

/-!
  §3 — Wightman mass gap (`Spec(H) ⊂ {0} ∪ [Δ, ∞)` on the Dirichlet form)
-/

def wightman_mass_gap_certificate {g : CartanFamily} (W : WightmanYangMillsMassGap g) : Prop :=
  0 < W.massGap ∧
    ∀ ψ : W.DomH,
      @inner ℂ W.H_phys W.innerSpace.toInner W.vacuum (ψ : W.H_phys) = 0 →
        W.massGap * ‖(ψ : W.H_phys)‖ ^ 2 ≤ W.energyExpectation ψ

theorem wightman_mass_gap_certificate_of {g : CartanFamily} (W : WightmanYangMillsMassGap g) :
    wightman_mass_gap_certificate W :=
  ⟨W.massGap_pos, W.spectral_mass_gap⟩

def official_jw_solution_met (g : CartanFamily) (A : OfficialJaffeWittenClayAt g) : Prop :=
  wightman_mass_gap_certificate A.wightman ∧
    A.continuumOS.cGap * A.continuumOS.lambdaYM ≤ A.wightman.massGap ∧
    ∃ ψ : A.wightman.DomH,
      inner ℂ A.wightman.vacuum (ψ : A.wightman.H_phys) = 0 ∧
        (ψ : A.wightman.H_phys) ≠ 0

theorem official_jw_solution_met_of (g : CartanFamily) (A : OfficialJaffeWittenClayAt g) :
    official_jw_solution_met g A :=
  ⟨wightman_mass_gap_certificate_of A.wightman, A.gap_matches_scale, A.finite_mass_witness⟩

/-!
  Master wiring (inputs ⇒ checklist + Clay packages)
-/

abbrev faithful_data_jw_and_closure (g : CartanFamily) (hg : isValidCompactSimple g)
    (F : FaithfulJaffeWittenYMData g) : Prop :=
  faithful_jw_specification_met g F ∧
    Nonempty (FaithfulJaffeWittenClayClosure g) ∧
    ∃ C : FaithfulJaffeWittenClayClosure g, wightman_mass_gap_certificate C.wightman

abbrev continuum_os_jw_and_official (g : CartanFamily) (C : ContinuumYangMillsOSData g) : Prop :=
  Nonempty (OfficialJaffeWittenClayAt g) ∧
    ∃ A : OfficialJaffeWittenClayAt g, official_jw_solution_met g A

abbrev canonical_spectral_jw (g : CartanFamily) (hg : isValidCompactSimple g)
    (S : CanonicalContinuumSpectralYM g) : Prop :=
  faithful_jw_specification_met g S.continuumSchwinger ∧
    Nonempty (FaithfulJaffeWittenClayClosure g)

theorem faithful_data_satisfies_jw_and_closes
    (g : CartanFamily) (hg : isValidCompactSimple g) (F : FaithfulJaffeWittenYMData g) :
    faithful_data_jw_and_closure g hg F := by
  rcases faithfulYM_closes_clay_with_o3_unitarity g hg F with ⟨C⟩
  refine ⟨faithful_jw_specification_met_of g F, ⟨C⟩, ⟨C, wightman_mass_gap_certificate_of C.wightman⟩⟩

theorem continuum_os_satisfies_jw_and_closes_official
    (g : CartanFamily) (C : ContinuumYangMillsOSData g) :
    continuum_os_jw_and_official g C := by
  rcases jaffe_witten_clay_from_continuum_os g C with ⟨A⟩
  exact ⟨⟨A⟩, ⟨A, official_jw_solution_met_of g A⟩⟩

theorem canonical_spectral_ym_satisfies_jw
    (g : CartanFamily) (hg : isValidCompactSimple g) (S : CanonicalContinuumSpectralYM g) :
    canonical_spectral_jw g hg S :=
  ⟨faithful_jw_specification_met_of g S.continuumSchwinger,
   (canonicalContinuumSpectralYM_closes_clay g hg S).1⟩

theorem pure4d_inhabitation_satisfies_jw_clay
    (g : CartanFamily) (hg : isValidCompactSimple g) (h : Pure4DZeroModeInhabitation g) :
    Nonempty (FaithfulJaffeWittenClayClosure g) :=
  pure4d_zero_mode_inhabitation_closes_clay g hg h

/-- Every **proved** checklist discharge route (conditional on the input structures). -/
theorem jaffe_witten_checklist_proved_routes (g : CartanFamily) (hg : isValidCompactSimple g) :
    (∀ F : FaithfulJaffeWittenYMData g, faithful_jw_specification_met g F) ∧
      (∀ F : FaithfulJaffeWittenYMData g, faithful_data_jw_and_closure g hg F) ∧
      (∀ C : ContinuumYangMillsOSData g, continuum_os_jw_and_official g C) ∧
      (∀ S : CanonicalContinuumSpectralYM g, canonical_spectral_jw g hg S) ∧
      (Pure4DZeroModeInhabitation g → Nonempty (FaithfulJaffeWittenClayClosure g)) :=
  ⟨fun F => faithful_jw_specification_met_of g F,
   fun F => faithful_data_satisfies_jw_and_closes g hg F,
   fun C => continuum_os_satisfies_jw_and_closes_official g C,
   fun S => canonical_spectral_ym_satisfies_jw g hg S,
   pure4d_inhabitation_satisfies_jw_clay g hg⟩

end JaffeWittenChecklist

end PhysicsTree.Gauge