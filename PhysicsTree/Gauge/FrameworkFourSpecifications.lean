/-
  PhysicsTree/Gauge/FrameworkFourSpecifications.lean
  ==================================================

  The four specifications, as one theorem of the generator.

  1. Euclidean time reflection on flat `ℝ⁴`.
  2. The Wightman specification, inhabited by the `σ`-continuum reconstruction,
     with mass `(11/3) h∨(g) · (2 log φ)`.
  3. Osterwalder–Seiler reflection positivity at every real coupling.
  4. A spectral gap forces Euclidean decay, `b₀(g) > 0`, and the `σ` mass is that gap.
     The fiber theorem removes every `n ≥ 1` mode and leaves the `n = 0` sector on `ℝ⁴`.

  No added hypothesis. No `sorry`.
-/

import PhysicsTree.Core.Closure
import PhysicsTree.Gauge.ClayContinuumClosure
import PhysicsTree.Gauge.DimensionalSeparation4Plus1

open MeasureTheory

namespace PhysicsTree.Gauge

open PhysicsTree.Core

/-- The four specifications under the generator.

`σ` fixes one finite word, the empty word. Time reflection on `ℝ⁴` is an
involution and an isometry. For every valid compact simple `g` and every
shell cutoff, the `σ`-continuum package reconstructs a Wightman theory whose
mass is `b₀(g) · (2 log φ)`. Reflection positivity holds at every real
coupling. A spectral gap forces Euclidean decay, `b₀(g) ≥ 22/3`, and the
fiber modes `n ≥ 1` vanish as `R₅ → 0⁺`. -/
abbrev fourSpecifications (g : CartanFamily) (_hg : isValidCompactSimple g) : Prop :=
    (∀ w : Word, sigmaApply w = w ↔ w = []) ∧
    (∀ x : EuclidSpacetime4,
      timeReflection4 (timeReflection4 x) = x ∧ ‖timeReflection4 x‖ = ‖x‖) ∧
    (∀ _N : ℕ, ∃ W : WightmanYangMillsMassGap g,
      W.massGap = (pureYMBeta0 g : ℝ) * (2 * Real.log Analytic.phi) ∧ 0 < W.massGap) ∧
    (∀ {Ω_plus Ω_zero : Type*} [MeasurableSpace Ω_plus] [MeasurableSpace Ω_zero]
        (μ_plus : Measure Ω_plus) (μ_zero : Measure Ω_zero)
        (β : ℝ) (S_plus : Ω_plus → Ω_zero → ℝ) (S_zero : Ω_zero → ℝ)
        (F : Ω_plus → Ω_zero → ℂ) {Z : ℝ},
        0 < Z →
        (wilsonReflectedPairing μ_plus μ_zero β S_plus S_zero F).im = 0 ∧
        0 ≤ (wilsonReflectedPairing μ_plus μ_zero β S_plus S_zero F).re ∧
        0 ≤ ((wilsonReflectedPairing μ_plus μ_zero β S_plus S_zero F) / (Z : ℂ)).re) ∧
    (∀ {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
        (E : ι → ℝ) (ψ : ι → H) {Δ t : ℝ},
        0 ≤ t → (∀ i : ι, Δ ≤ E i) →
        (∑ i : ι, ‖Real.exp (-t * E i) • ψ i‖ ^ 2) ≤
          Real.exp (-2 * t * Δ) * ∑ i : ι, ‖ψ i‖ ^ 2) ∧
    ((22 / 3 : ℚ) ≤ pureYMBeta0 g ∧ (0 : ℚ) < pureYMBeta0 g) ∧
    (0 < sigmaCasimirMassGap g ∧
      sigmaCasimirMassGap g = (pureYMBeta0 g : ℝ) * (2 * Real.log Analytic.phi)) ∧
    (dimKaluzaKlein = dimSpacetime + fib 2 ∧
      (∀ {R₅ pSq : ℝ} (n : ℕ), 0 < R₅ → 0 ≤ pSq → 1 ≤ n →
        1 / R₅ ≤ Real.sqrt (pSq + ((n : ℝ) / R₅) ^ 2)) ∧
      (∀ {t : ℝ} (n : ℕ), 0 < t → 1 ≤ n →
        Filter.Tendsto
          (fun R₅ : ℝ => Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅)))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds 0)))

theorem framework_four_specifications
    (g : CartanFamily) (hg : isValidCompactSimple g) : fourSpecifications g hg := by
  refine ⟨nst_unique_fixed_word, ?_, ?_, ?_, ?_, ?_, ?_, fiber_r5_to_zero_isolates_4d_zero_mode⟩
  · intro x
    exact ⟨timeReflection4_involutive x, timeReflection4_norm x⟩
  · intro N
    exact sigma_continuum_wightman_closure_exists g hg N
  · intro Ω_plus Ω_zero _ _ μ_plus μ_zero β S_plus S_zero F Z hZ
    simpa using
      wilson_reflection_positivity_all_couplings μ_plus μ_zero β S_plus S_zero F hZ
  · intro ι H _ _ _ E ψ Δ t ht hgap
    exact hamiltonian_gap_implies_euclidean_decay E ψ ht hgap
  · exact ⟨(universal_pure_ym_beta0_pos g hg).2.2.1, (universal_pure_ym_beta0_pos g hg).2.2.2⟩
  · exact ⟨sigmaCasimirMassGap_pos g hg, by
      unfold sigmaCasimirMassGap
      rw [ym_sigma_lattice_transfer_mass_gap.2.2.1]⟩

/-- info: 'PhysicsTree.Gauge.framework_four_specifications' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms framework_four_specifications

end PhysicsTree.Gauge
