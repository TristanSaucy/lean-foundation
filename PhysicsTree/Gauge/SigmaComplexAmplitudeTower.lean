/-
  PhysicsTree/Gauge/SigmaComplexAmplitudeTower.lean
  =================================================

  **Master theorem — tower of complex amplitudes**

  Reading order (how to learn the tower):

  1. The undifferentiated zero: `σ` fixes only the empty word; the tower vacuum is
     `vacObs = (1, 0) ∈ SigmaObsSpace N`.
  2. The carrier: `SigmaObsSpace N = ℂ × (Fin (N + 1) → ℂ)` — vacuum amplitude plus
     radial `σ`-shell excitation amplitudes.
  3. Osterwalder–Schrader data on that tower: `sigmaOSInner`, reflection positivity,
     Euclidean time shift `sigmaShiftLM`, Casimir gap `Δ_σ(g)`, and exponential clustering.
  4. Wightman reconstruction: `sigmaContinuumWightmanClosure` — complete Hilbert space,
     Poincaré-invariant vacuum (`WightmanYangMillsMassGap`), Dirichlet domain, strict mass gap.
  5. Euclidean decay on shell indices; mode masses `M_{g,k} = φ^k Δ_σ` (not one mass when
     `N ≥ 1`).
  6. Return to flat `ℝ⁴`: time reflection on `EuclidSpacetime4`, Wilson reflection positivity,
     `b₀(g)`, and `4d + 1d` fiber decoupling isolating the `n = 0` zero-mode.

  The closing sentence is in `docs/CLOSURE.md`. This file is the single Lean entry point
  for every **proved** fact in that story about `SigmaObsSpace`.

  Layer **`continuumWholeTruth`**: Schwartz `ℝ⁴`/`ℂ` split, Wick barrier, explicit box
  `U₄ > 0`, faithful / spectral / OS continuum closure routes, scale-free quartic `U₄ < 0`,
  and Källen–Lehmann composite non-Gaussianity.

  No `sorry`. No custom axioms.
-/

import PhysicsTree.Core.Closure
import PhysicsTree.Gauge.ClayContinuumClosure
import PhysicsTree.Gauge.DimensionalSeparation4Plus1
import PhysicsTree.Gauge.FaithfulClayClosure
import PhysicsTree.Gauge.ScaleFreeQuarticZeroMode

open MeasureTheory
open scoped SchwartzMap

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

/-- Facts proved directly on the `σ`-shell complex amplitude tower at cutoff `N`,
    before adjoining the flat-`ℝ⁴` return maps. -/
abbrev sigmaTowerCore (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) : Prop :=
  (∀ w : Word, sigmaApply w = w ↔ w = []) ∧
  (∀ x : SigmaObsSpace N, 0 ≤ (sigmaOSInner x x).re) ∧
  (∀ (t : ℝ), 0 < t →
    sigmaShiftLM g N t (((1 : ℂ), 0) : SigmaObsSpace N) = ((1 : ℂ), 0)) ∧
  (∀ (t : ℝ) (x : SigmaObsSpace N), 0 < t →
    (sigmaOSInner (sigmaShiftLM g N t x) (sigmaShiftLM g N t x)).re ≤
      (sigmaOSInner x x).re) ∧
  (0 < sigmaCasimirMassGap g ∧
    sigmaCasimirMassGap g = (pureYMBeta0 g : ℝ) * (2 * Real.log phi)) ∧
  (∀ (t : ℝ) (x : SigmaObsSpace N), 0 < t → sigmaOSInner ((1 : ℂ), 0) x = 0 →
    (sigmaOSInner x (sigmaShiftLM g N t x)).re ≤
      Real.exp (-t * sigmaCasimirMassGap g) * (sigmaOSInner x x).re) ∧
  ((let W := sigmaContinuumWightmanClosure g hg N;
    W.massGap = sigmaCasimirMassGap g ∧
    0 < W.massGap ∧
    (∀ ψ : W.DomH,
      @inner ℂ W.H_phys W.innerSpace.toInner W.vacuum (ψ : W.H_phys) = 0 →
        W.massGap * ‖(ψ : W.H_phys)‖ ^ 2 ≤ W.energyExpectation ψ))) ∧
  (OSReconstruction.physExcited (sigmaContinuumOSPackage g hg N) ≠ 0) ∧
  (∀ k : ℕ, sigmaCasimirMassGap g ≤ sigmaModeMass g k) ∧
  (1 ≤ N → sigmaModeMass g 0 < sigmaModeMass g 1)

/-- The flat-`ℝ⁴` return layer: geometry, coupling positivity, and fiber stripping
    (independent of the shell cutoff `N`). -/
abbrev continuumReturnLayer (g : CartanFamily) (_hg : isValidCompactSimple g) : Prop :=
  (∀ x : EuclidSpacetime4,
    timeReflection4 (timeReflection4 x) = x ∧ ‖timeReflection4 x‖ = ‖x‖) ∧
  (∀ {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
      (E : ι → ℝ) (ψ : ι → H) {Δ t : ℝ},
      0 ≤ t → (∀ i : ι, Δ ≤ E i) →
      (∑ i : ι, ‖Real.exp (-t * E i) • ψ i‖ ^ 2) ≤
        Real.exp (-2 * t * Δ) * ∑ i : ι, ‖ψ i‖ ^ 2) ∧
  (∀ {Ω_plus Ω_zero : Type} [MeasurableSpace Ω_plus] [MeasurableSpace Ω_zero]
      (μ_plus : Measure Ω_plus) (μ_zero : Measure Ω_zero)
      (β : ℝ) (S_plus : Ω_plus → Ω_zero → ℝ) (S_zero : Ω_zero → ℝ)
      (F : Ω_plus → Ω_zero → ℂ) {Z : ℝ},
      0 < Z →
      (wilsonReflectedPairing μ_plus μ_zero β S_plus S_zero F).im = 0 ∧
      0 ≤ (wilsonReflectedPairing μ_plus μ_zero β S_plus S_zero F).re ∧
      0 ≤ ((wilsonReflectedPairing μ_plus μ_zero β S_plus S_zero F) / (Z : ℂ)).re) ∧
  ((22 / 3 : ℚ) ≤ pureYMBeta0 g ∧ (0 : ℚ) < pureYMBeta0 g) ∧
  (dimKaluzaKlein = dimSpacetime + fib 2 ∧
    (∀ {R₅ pSq : ℝ} (n : ℕ), 0 < R₅ → 0 ≤ pSq → 1 ≤ n →
      1 / R₅ ≤ Real.sqrt (pSq + ((n : ℝ) / R₅) ^ 2)) ∧
    (∀ {t : ℝ} (n : ℕ), 0 < t → 1 ≤ n →
      Filter.Tendsto
        (fun R₅ : ℝ => Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0)))

/-- Källen–Lehmann composite OS2 / doubled-gap clause. -/
abbrev continuumKallenComposite (g : CartanFamily) : Prop :=
  ∀ (M K : ℕ) (w ω : Fin M → ℝ) (ψ : Fin M → Fin K → ℂ) {m₀ : ℝ}
      (hw : ∀ a : Fin M, 0 ≤ w a) (hω : ∀ a : Fin M, m₀ ≤ ω a) (coeff : Fin K → ℂ),
    (0 ≤ (∑ i : Fin K, ∑ j : Fin K,
          star (coeff i) * coeff j * klCompositeKernel g w ω ψ 0 i j).re ∧
      ∀ t : ℝ, 0 ≤ t →
        (∑ i : Fin K, ∑ j : Fin K,
            star (coeff i) * coeff j * klCompositeKernel g w ω ψ t i j).re ≤
          Real.exp (-t * (2 * m₀)) *
            (∑ i : Fin K, ∑ j : Fin K,
                star (coeff i) * coeff j * klCompositeKernel g w ω ψ 0 i j).re)

theorem continuum_kallen_composite (g : CartanFamily) : continuumKallenComposite g := by
  intro M K w ω ψ m₀ hw hω coeff
  simpa using kallen_lehmann_composite_os2_and_double_gap g w ω ψ hw hω coeff

/-- Unconditional continuum interaction and closure facts on `𝓢(ℝ⁴, ℂ)`:
    non-Gaussian cumulants, faithful Clay reconstruction, and scale-free quartic mode. -/
abbrev continuumWholeTruth (g : CartanFamily) (hg : isValidCompactSimple g) : Prop :=
  (∀ f : 𝓢(EuclidSpacetime4, ℂ),
      reSchwartz f + Complex.I • imSchwartz f = f) ∧
  (∀ f : PosTimeSchwartz4,
      reSchwartz f.1 ∈ PosTimeSchwartz4 ∧ imSchwartz f.1 ∈ PosTimeSchwartz4) ∧
  (∀ {α : Type} (S : (n : ℕ) → (Fin n → α) → ℂ) (μ : α → ℂ) (C : α → α → ℂ)
      (f₁ f₂ f₃ f₄ : α)
      (h1 : ∀ a : α, S 1 ![a] = μ a)
      (h2 : ∀ a b : α, S 2 ![a, b] = C a b + μ a * μ b)
      (h3 : ∀ a b c : α, S 3 ![a, b, c] =
        C a b * μ c + C a c * μ b + C b c * μ a + μ a * μ b * μ c)
      (h4 : ∀ a b c d : α, S 4 ![a, b, c, d] =
        (C a b * C c d + C a c * C b d + C a d * C b c) +
          (C a b * μ c * μ d + C a c * μ b * μ d + C a d * μ b * μ c +
           C b c * μ a * μ d + C b d * μ a * μ c + C c d * μ a * μ b) +
          μ a * μ b * μ c * μ d),
      ursellCumulant4 S f₁ f₂ f₃ f₄ = 0) ∧
  (∃ (K : ℕ) (G : Fin K → Fin K → ℝ) (f : Fin K → ℝ) (i₀ : Fin K),
      (∀ i j : Fin K, 0 < G i j) ∧
      (∀ i : Fin K, 0 ≤ f i) ∧
      0 < f i₀ ∧
      0 < 48 * (lieDim g : ℝ) *
        ∑ i₁ : Fin K, ∑ i₂ : Fin K, ∑ i₃ : Fin K, ∑ i₄ : Fin K,
          f i₁ * f i₂ * f i₃ * f i₄ * G i₁ i₂ * G i₂ i₃ * G i₃ i₄ * G i₄ i₁) ∧
  (∀ F : FaithfulJaffeWittenYMData g,
      ∃ f₁ f₂ f₃ f₄ : 𝓢(EuclidSpacetime4, ℂ),
        ursellCumulant4 F.schwingerN f₁ f₂ f₃ f₄ ≠ 0) ∧
  (∀ F : FaithfulJaffeWittenYMData g, Nonempty (FaithfulJaffeWittenClayClosure g)) ∧
  (∀ S : CanonicalContinuumSpectralYM g, Nonempty (FaithfulJaffeWittenClayClosure g)) ∧
  (∀ C : ContinuumYangMillsOSData g, Nonempty (OfficialJaffeWittenClayAt g)) ∧
  (∀ K : ℕ,
      quarticYMUrsell4 scaleFreeQuarticCoupling < 0 ∧
      0 < scaleFreeQuarticPartition g K ∧
      scaleFreeQuarticPartition g K < spectralPathPartition (scaleFreeActionAt g K))

/-- Witness for `composite_box_ursell4_pos` at `K = 1` (hence `U₄^box ≠ 0`). -/
theorem composite_box_ursell4_witness (g : CartanFamily) (hg : isValidCompactSimple g) :
    ∃ (K : ℕ) (G : Fin K → Fin K → ℝ) (f : Fin K → ℝ) (i₀ : Fin K),
      (∀ i j : Fin K, 0 < G i j) ∧
      (∀ i : Fin K, 0 ≤ f i) ∧
      0 < f i₀ ∧
      0 < 48 * (lieDim g : ℝ) *
        ∑ i₁ : Fin K, ∑ i₂ : Fin K, ∑ i₃ : Fin K, ∑ i₄ : Fin K,
          f i₁ * f i₂ * f i₃ * f i₄ * G i₁ i₂ * G i₂ i₃ * G i₃ i₄ * G i₄ i₁ := by
  let K : ℕ := 1
  let G : Fin K → Fin K → ℝ := fun _ _ => 1
  let f : Fin K → ℝ := fun _ => 1
  let i₀ : Fin K := ⟨0, Nat.succ_pos _⟩
  refine ⟨K, G, f, i₀, ?_, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; fin_cases i; norm_num
  · norm_num [f, i₀]
  · exact
      composite_box_ursell4_pos g hg G (fun _ _ => by norm_num) f (fun _ => by norm_num) i₀
        (by norm_num [f, i₀])

/-- **Master theorem** — all proved facts about the tower of complex amplitudes,
    for every valid compact simple `g` and every shell height `N`. -/
abbrev sigmaAmplitudeTowerMaster (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) :
    Prop :=
  sigmaTowerCore g hg N ∧ continuumReturnLayer g hg ∧ continuumWholeTruth g hg ∧
  continuumKallenComposite g

theorem sigmaModeMass_lt_succ (g : CartanFamily) (hg : isValidCompactSimple g) :
    sigmaModeMass g 0 < sigmaModeMass g 1 := by
  have hphi : (1 : ℝ) < phi := phi_bounds.1
  have hgap : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  dsimp [sigmaModeMass]
  rw [pow_zero, pow_one]
  exact mul_lt_mul_of_pos_right hphi hgap

theorem sigma_amplitude_tower_master
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) :
    sigmaAmplitudeTowerMaster g hg N := by
  dsimp [sigmaAmplitudeTowerMaster, sigmaTowerCore, continuumReturnLayer, continuumWholeTruth]
  set P := sigmaContinuumOSPackage g hg N
  set W := sigmaContinuumWightmanClosure g hg N
  refine ⟨?tower, ?layer, ?truth, continuum_kallen_composite g⟩
  · refine ⟨nst_unique_fixed_word, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; exact P.os_re_nonneg x
    · intro t ht; exact P.shift_vac t ht
    · intro t x ht; exact P.shift_contractive t x ht
    · exact ⟨sigmaCasimirMassGap_pos g hg, by
        unfold sigmaCasimirMassGap
        rw [ym_sigma_lattice_transfer_mass_gap.2.2.1]⟩
    · intro t x ht horth; exact P.os_clustering t x ht horth
    · refine ⟨?_, W.massGap_pos, ?_⟩
      · dsimp [sigmaContinuumWightmanClosure, W]; rfl
      · intro ψ horth; simpa using W.spectral_mass_gap ψ horth
    · exact (OSReconstruction.physExcited_orthog_and_nonzero P).2
    · exact ⟨fun k => sigmaModeMass_ge_gap g hg k, fun _hN => sigmaModeMass_lt_succ g hg⟩
  · refine ⟨?Θ, ?decay, ?wilson, ?β, fiber_r5_to_zero_isolates_4d_zero_mode⟩
    · intro x; exact ⟨timeReflection4_involutive x, timeReflection4_norm x⟩
    · intro ι H _ _ _ E ψ Δ t ht hgap
      exact hamiltonian_gap_implies_euclidean_decay E ψ ht hgap
    · intro Ω_plus Ω_zero _ _ μ_plus μ_zero β S_plus S_zero F Z hZ
      simpa using
        wilson_reflection_positivity_all_couplings μ_plus μ_zero β S_plus S_zero F hZ
    · exact ⟨(universal_pure_ym_beta0_pos g hg).2.2.1, (universal_pure_ym_beta0_pos g hg).2.2.2⟩
  · refine ⟨?sch, ?pos, ?wick, composite_box_ursell4_witness g hg, ?faith, ?faithClose, ?spec, ?os, ?quart⟩
    · intro f
      exact (schwartz4_real_complex_separation f (.refl ℝ EuclidSpacetime4) 0).1
    · intro f; exact posTimeSchwartz4_real_complex_split f
    · intro α S μ C f₁ f₂ f₃ f₄ h1 h2 h3 h4
      exact wick_gaussian_ursellCumulant4_eq_zero S μ C h1 h2 h3 h4 f₁ f₂ f₃ f₄
    · intro F; exact F.ursell4_nonzero
    · intro F; exact faithfulYM_closes_clay_with_o3_unitarity g hg F
    · intro S; exact (canonicalContinuumSpectralYM_closes_clay g hg S).1
    · intro C; exact jaffe_witten_clay_from_continuum_os g C
    · intro K
      have h := scale_free_quartic_zero_mode g hg K
      exact ⟨h.2.2.2.2, h.2.1, h.2.2.1⟩

/-- info: 'PhysicsTree.Gauge.sigma_amplitude_tower_master' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sigma_amplitude_tower_master

end PhysicsTree.Gauge