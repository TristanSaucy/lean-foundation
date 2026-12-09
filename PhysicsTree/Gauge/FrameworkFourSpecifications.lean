/-

  PhysicsTree/Gauge/FrameworkFourSpecifications.lean

  ==================================================



  Corollary packaging of `sigma_amplitude_tower_master` (`SigmaComplexAmplitudeTower.lean`).

  **This is not the Clay millennium specification.** For Clay targets and witness types,
  use `ClaySpecifications.lean` → `OfficialJaffeWittenClayProblem` /
  `OfficialJaffeWittenClayProblem`.

  Read the σ-tower master first; `fourSpecifications` is the four-bullet closure *sentence*
  (generator, Θ on `ℝ⁴`, σ-Wightman mass, Wilson positivity + fiber zero-mode) extracted from
  that master bundle.

  No added hypothesis. No `sorry`.

-/



import PhysicsTree.Gauge.SigmaComplexAmplitudeTower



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

    (∀ {Ω_plus Ω_zero : Type} [MeasurableSpace Ω_plus] [MeasurableSpace Ω_zero]

        (μ_plus : Measure Ω_plus) (μ_zero : Measure Ω_zero)

        (β : ℝ) (S_plus : Ω_plus → Ω_zero → ℝ) (S_zero : Ω_zero → ℝ)

        (F : Ω_plus → Ω_zero → ℂ) {Z : ℝ},

        0 < Z →

        (wilsonReflectedPairing μ_plus μ_zero β S_plus S_zero F).im = 0 ∧

        0 ≤ (wilsonReflectedPairing μ_plus μ_zero β S_plus S_zero F).re ∧

        0 ≤ ((wilsonReflectedPairing μ_plus μ_zero β S_plus S_zero F) / (Z : ℂ)).re) ∧

    (∀ {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]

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

  rcases sigma_amplitude_tower_master g hg 0 with ⟨_, hret, _, _⟩

  rcases hret with ⟨hΘ, hdecay, hwilson, hβ, hfiber⟩

  refine ⟨?gen, hΘ, ?wightman, hwilson, hdecay, hβ, ?σgap, hfiber⟩

  · rcases sigma_amplitude_tower_master g hg 0 with ⟨hcore, _, _, _⟩; exact hcore.1

  · intro N

    rcases sigma_amplitude_tower_master g hg N with ⟨hcore, _, _, _⟩

    rcases hcore with ⟨_, _, _, _, ⟨_hΔpos, hΔeq⟩, _, ⟨hWmg, hWpos, _⟩, _, _, _⟩

    refine ⟨sigmaContinuumWightmanClosure g hg N, ?_, hWpos⟩

    simpa [hWmg] using hΔeq

  · rcases sigma_amplitude_tower_master g hg 0 with ⟨hcore, _, _, _⟩

    rcases hcore with ⟨_, _, _, _, ⟨hΔpos, hΔeq⟩, _, _, _, _, _⟩

    exact ⟨hΔpos, hΔeq⟩



/-- info: 'PhysicsTree.Gauge.framework_four_specifications' depends on axioms: [propext, Classical.choice, Quot.sound] -/

#guard_msgs in

#print axioms framework_four_specifications



end PhysicsTree.Gauge
