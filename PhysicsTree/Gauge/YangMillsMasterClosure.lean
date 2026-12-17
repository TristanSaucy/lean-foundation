import PhysicsTree.Gauge.ContinuumCompositeNonGaussian4D

/-!
# Yang–Mills Master Closure: Unification, Trichotomy Separation & 4D Quartic Non-Abelian Dressing

Glues the complete 4D continuum and lattice Yang–Mills architecture into a single top-level closure
module (`0 sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

## 1. Master Unification & Strict Trichotomy Separation (`UnifiedSigmaYMArchitecture`, `yang_mills_master_closure`)

Bundles all proved unconditional pillars side by side for every valid compact simple Lie algebra `g`:
- **(a) Classical 4D continuum non-abelian Yang–Mills differential geometry**
  (`ymCurvature_antisymm`, `ymCurvature_gauge_covariant`, `ymActionDensity_gauge_invariant`,
   `ymBianchi_identity`),
- **(b) 4D Minkowski asymptotically-free Källén–Lehmann Gaussian benchmark**
  (`klAFGaussianWightman_benchmark`: `W0–W3`, `WightmanHasMassGap` at `Δ_σ(g)`, `U₄ = 0`),
- **(c) 4D continuum composite Wick-square `:φ²:` benchmark**
  (`compositeSqWightman_master`: `W0–W3`, `WightmanHasMassGap` at `2 Δ_σ(g)`,
   `IsInteracting4` with `Re(U₄) > 0`),
- **(d) Both negative obstruction theorems**
  (`no_gaussian_in_clay_frontier` and `compositeSqWightman_obstructs_same_field_negative_quartic`
   for EVERY scalar field label `v₀ : ℝ`, yielding `TrueYMContinuumClayFrontier.W_ne_compositeSqWightman`),
- **(e) 4D non-abelian `SU(2)` Wilson lattice witness**
  (`ym4D_su2_plaquette_ursell4_zero` `U₄(0) = -1/16`, `ym4D_su2_plaquette_ursell4_neg_near_zero` on
   `|β| < β₀`, plus unbroken 4D `ℤ_N` Polyakov confinement `ym4D_polyakov_loop_vanishes_all_couplings`),
- **(f) Full reconstruction & strict separation** (`TrueYMContinuumClayFrontier.reconstructFullQFT_and_separate`):
  connects `TrueYMContinuumClayFrontier → ContinuumClayFrontier → WightmanReconstruction`
  (`WightmanHilbert`, `poincareRep`, `fieldOp`, vacuum uniqueness, `WightmanHasMassGap` at `Δ > 0`,
  and Hamiltonian spectral gap `Δ > 0`), proving unconditionally that any inhabitant strictly
  separates from BOTH the free/Gaussian regime (`U₄ = 0`) and the composite-square regime (`Re(U₄) ≥ 0`).

## 2. 4D Continuum Quartic Non-Abelian Dressing (`quarticDressedSchwinger4D` & `quarticDressedWightman4D`)

Couples the exact quartic `[A_μ, A_ν]²` negative cumulant `quarticYMUrsell4 lam < 0`
(`SpectralBosonicMeasure.lean`) directly to 4D continuum massive propagators at `Δ_σ(g) > 0`:
- **UV-regulated 4D Euclidean quartic-dressed hierarchy (`quarticDressedSchwinger4D g hg lam Λ hΛ`)**
  on `Schwinger.Family ℝ`, proving unconditionally:
  1. `E0` (normalization & temperedness on `Test n →L[ℂ] ℂ` for ALL `n`),
  2. `E1` (full continuous 4D Euclidean `E(4) = ℝ⁴ ⋊ SO(4)` covariance for ALL `n`),
  3. `E3` (full `S_n` bosonic permutation symmetry for ALL `n`),
  4. Exact `S_1 = 0`, strict 2-point positivity, and **strictly negative connected 4-point Ursell
     cumulant `Re(U₄^(λ)) < 0`** on nonnegative momentum-space tests (`IsInteracting4 ∧ ¬ IsGaussian4`,
     strictly clearing `compositeSqWightman_obstructs_negative_quartic`)!
- **4D Minkowski quartic-dressed hierarchy (`quarticDressedWightman4D g hg lam`)** built directly
  from `klAFMeasure4D g` + `quarticYMUrsell4 lam < 0`, proving unconditionally:
  1. `W0`, full 4D Poincaré covariance `W1` (`ℝ⁴ ⋊ SO⁺(1,3)`), `W2`, **`WightmanHasMassGap` at
     `sigmaCasimirMassGap g`**, and exact Hermiticity `W3` for ALL `n`,
  2. Exact `W_1 = 0`, strict 2-point positivity, and **strictly negative same-field quartic cumulant
     `Re(U₄^(λ)) < 0`** on nonnegative momentum tests (`IsInteracting4 ∧ ¬ IsGaussian4`, clearing
     `compositeSqWightman_obstructs_negative_quartic`)!
- **Exact Non-Perturbative Frontier Bridge (`QuarticDressedFrontierExtension`)**:
  isolates cleanly the remaining non-perturbative estimates (uniform `E0'` factorial bounds,
  all-`n` mixed-degree `E2`/`W4` positivity, `E4`/`W5`/`W6`, and persistence of `Re(U₄) < 0` as
  `Λ → ∞`) and proves unconditionally that supplying them produces an inhabitant of
  `TrueYMContinuumClayFrontier` → `WightmanReconstruction`.
-/

namespace PhysicsTree.Gauge.YangMillsMasterClosure

open MeasureTheory Filter Topology Real Complex
open scoped SchwartzMap FourierTransform ENNReal NNReal
  PhysicsTree.Gauge.Schwinger PhysicsTree.Gauge.Wightman
open PhysicsTree.Core PhysicsTree.Analytic PhysicsTree.Gauge
open PhysicsTree.Gauge.ContinuumClay PhysicsTree.Gauge.ContinuumNonGaussian

noncomputable section

abbrev Event := Wightman.Event
abbrev Points (n : ℕ) := Wightman.Points n
abbrev Test (n : ℕ) := Wightman.Test n

private theorem integral_complex_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ) :
    (∫ x, ((g x : ℝ) : ℂ) ∂μ) = ((∫ x, g x ∂μ : ℝ) : ℂ) := by
  simpa [RCLike.ofReal_eq_complex_ofReal] using integral_ofReal (𝕜 := ℂ) (μ := μ) (f := g)

private theorem hasTemperateGrowth_of_isFinite {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ] :
    μ.HasTemperateGrowth := by
  refine ⟨⟨0, ?_⟩⟩
  simp

private def so4ToIsometry (R : Schwinger.so4) : Event ≃ₗᵢ[ℝ] Event where
  toLinearEquiv := R.val
  norm_map' := R.property.2

-- =====================================================================
-- 0.  Small Reusable Helper: Perturbing a Hierarchy at Degree `n = 4`
-- =====================================================================

/-- Add a 4-point tempered multilinear perturbation `V4` at degree `n = 4` without modifying
any other degree `n ≠ 4`. -/
def addAtFour (F : Schwinger.Family ℝ) (V4 : (Fin 4 → ℝ) →ₘₗ[ℝ] (Test 4 →L[ℂ] ℂ)) :
    Schwinger.Family ℝ
  | 4 => F 4 + V4
  | n => F n

theorem addAtFour_of_ne (F : Schwinger.Family ℝ) (V4 : (Fin 4 → ℝ) →ₘₗ[ℝ] (Test 4 →L[ℂ] ℂ))
    {n : ℕ} (hn : n ≠ 4) : addAtFour F V4 n = F n := by
  match n with
  | 0 | 1 | 2 | 3 | _ + 5 => rfl
  | 4 => exact absurd rfl hn

/-- Build a scalar multilinear `Fin 4 → ℝ →ₘₗ[ℝ] (Test 4 →L[ℂ] ℂ)` from a single continuous
linear distribution `L : Test 4 →L[ℂ] ℂ` by multiplying by `∏ i : Fin 4, v i`. -/
def scalarMultilinear4 (L : Test 4 →L[ℂ] ℂ) : (Fin 4 → ℝ) →ₘₗ[ℝ] (Test 4 →L[ℂ] ℂ) where
  toFun := fun v => (∏ i : Fin 4, v i) • L
  map_update_add' := fun v i x y => by
    ext f
    simp only [smul_apply, add_apply, Complex.real_smul]
    have hsum : (∏ j : Fin 4, Function.update v i (x + y) j) =
        (∏ j : Fin 4, Function.update v i x j) + (∏ j : Fin 4, Function.update v i y j) := by
      have hsplit (a : ℝ) : (∏ j : Fin 4, Function.update v i a j) =
          a * ∏ j ∈ Finset.univ.erase i, v j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) a v
      rw [hsplit (x + y), hsplit x, hsplit y]; ring
    rw [hsum, Complex.ofReal_add, add_mul]
  map_update_smul' := fun v i c x => by
    ext f
    simp only [smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
    have hsmul : (∏ j : Fin 4, Function.update v i (c * x) j) =
        c * (∏ j : Fin 4, Function.update v i x j) := by
      have hsplit (a : ℝ) : (∏ j : Fin 4, Function.update v i a j) =
          a * ∏ j ∈ Finset.univ.erase i, v j := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) a v
      rw [hsplit (c * x), hsplit x]; ring
    rw [hsmul, Complex.ofReal_mul, mul_assoc]

@[simp] theorem scalarMultilinear4_apply (L : Test 4 →L[ℂ] ℂ) (v : Fin 4 → ℝ) (f : Test 4) :
    scalarMultilinear4 L v f = ((∏ i : Fin 4, v i : ℝ) : ℂ) * L f := by
  change ((∏ i : Fin 4, v i) • L) f = _
  rw [smul_apply, Complex.real_smul]

/-- **Exact Ursell Cumulant Addition Formula for Gaussian + Connected Perturbation**:
whenever `F` satisfies `IsGaussian4 F`, adding `scalarMultilinear4 L` at `n = 4` yields the
exact connected 4-point cumulant `U₄(addAtFour F (scalarMultilinear4 L)) = (∏ v_i) * L f4`! -/
theorem ursell4_addAtFour_of_isGaussian4 (F : Schwinger.Family ℝ) (hG : Schwinger.IsGaussian4 F)
    (L : Test 4 →L[ℂ] ℂ) (v : Fin 4 → ℝ) (f : Fin 4 → Test 1) (f4 : Test 4)
    (f01 f23 f02 f13 f03 f12 : Test 2)
    (hf4 : ∀ x, f4 x = Schwinger.prodTensor4 f x)
    (hf01 : ∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x)
    (hf23 : ∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x)
    (hf02 : ∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x)
    (hf13 : ∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x)
    (hf03 : ∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x)
    (hf12 : ∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) :
    let S := addAtFour F (scalarMultilinear4 L)
    Schwinger.ursell4FromValues
      (S 4 v f4)
      (S 2 ![v 0, v 1] f01) (S 2 ![v 2, v 3] f23)
      (S 2 ![v 0, v 2] f02) (S 2 ![v 1, v 3] f13)
      (S 2 ![v 0, v 3] f03) (S 2 ![v 1, v 2] f12) =
    ((∏ i : Fin 4, v i : ℝ) : ℂ) * L f4 := by
  dsimp only
  have hwick := hG v f f4 f01 f23 f02 f13 f03 f12 hf4 hf01 hf23 hf02 hf13 hf03 hf12
  unfold Schwinger.ursell4FromValues
  change (F 4 v f4 + scalarMultilinear4 L v f4) -
    F 2 ![v 0, v 1] f01 * F 2 ![v 2, v 3] f23 -
    F 2 ![v 0, v 2] f02 * F 2 ![v 1, v 3] f13 -
    F 2 ![v 0, v 3] f03 * F 2 ![v 1, v 2] f12 = _
  rw [hwick, scalarMultilinear4_apply]
  ring

-- =====================================================================
-- 1.  Same-Field Composite Obstruction & `TrueYMContinuumClayFrontier`
--     Reconstruction + Strict Trichotomy Separation
-- =====================================================================

section TrichotomyAndSeparation

/-- **Unconditional Same-Field Free-Composite Obstruction (All `v₀ : ℝ`)**:
for EVERY real field scale `v₀ : ℝ` and EVERY quartet of nonnegative momentum tests, the
same-field connected 4-point cumulant of `compositeSqWightman g hg` satisfies `0 ≤ Re(U₄)`. -/
theorem compositeSqWightman_obstructs_same_field_negative_quartic
    (g : CartanFamily) (hg : isValidCompactSimple g) (v₀ : ℝ) :
    ∀ (f : Fin 4 → Test 1) (f4 : Test 4) (f01 f23 f02 f13 f03 f12 : Test 2),
      (∀ x, f4 x = Schwinger.prodTensor4 f x) →
      (∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x) →
      (∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x) →
      (∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x) →
      (∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x) →
      (∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x) →
      (∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) →
      (∀ (j : Fin 4) (q : Points 1), ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re) →
      0 ≤ (Schwinger.ursell4FromValues
        (compositeSqWightman g hg 4 (fun _ => v₀) f4)
        (compositeSqWightman g hg 2 (fun _ => v₀) f01) (compositeSqWightman g hg 2 (fun _ => v₀) f23)
        (compositeSqWightman g hg 2 (fun _ => v₀) f02) (compositeSqWightman g hg 2 (fun _ => v₀) f13)
        (compositeSqWightman g hg 2 (fun _ => v₀) f03) (compositeSqWightman g hg 2 (fun _ => v₀) f12)).re := by
  intro f f4 f01 f23 f02 f13 f03 f12 hf4 hf01 hf23 hf02 hf13 hf03 hf12 hnn
  have h1 := compositeSqWightman_obstructs_negative_quartic g hg f f4 f01 f23 f02 f13 f03 f12
    hf4 hf01 hf23 hf02 hf13 hf03 hf12 hnn
  have hscale4 : compositeSqWightman g hg 4 (fun _ => v₀) f4 =
      ((v₀ ^ 4 : ℝ) : ℂ) * compositeSqWightman g hg 4 (fun _ => 1) f4 := by
    have hsm : (fun _ : Fin 4 => v₀) = fun _ : Fin 4 => v₀ • (1 : ℝ) := by ext _; simp
    rw [hsm, MultilinearMap.map_smul_univ]
    simp [smul_apply, Complex.real_smul]
  have hscale2 (h : Test 2) : compositeSqWightman g hg 2 (fun _ => v₀) h =
      ((v₀ ^ 2 : ℝ) : ℂ) * compositeSqWightman g hg 2 (fun _ => 1) h := by
    have hsm : (fun _ : Fin 2 => v₀) = fun _ : Fin 2 => v₀ • (1 : ℝ) := by ext _; simp
    rw [hsm, MultilinearMap.map_smul_univ]
    simp [smul_apply, Complex.real_smul]
  have hu : Schwinger.ursell4FromValues
        (compositeSqWightman g hg 4 (fun _ => v₀) f4)
        (compositeSqWightman g hg 2 (fun _ => v₀) f01) (compositeSqWightman g hg 2 (fun _ => v₀) f23)
        (compositeSqWightman g hg 2 (fun _ => v₀) f02) (compositeSqWightman g hg 2 (fun _ => v₀) f13)
        (compositeSqWightman g hg 2 (fun _ => v₀) f03) (compositeSqWightman g hg 2 (fun _ => v₀) f12) =
      ((v₀ ^ 4 : ℝ) : ℂ) * Schwinger.ursell4FromValues
        (compositeSqWightman g hg 4 (fun _ => 1) f4)
        (compositeSqWightman g hg 2 (fun _ => 1) f01) (compositeSqWightman g hg 2 (fun _ => 1) f23)
        (compositeSqWightman g hg 2 (fun _ => 1) f02) (compositeSqWightman g hg 2 (fun _ => 1) f13)
        (compositeSqWightman g hg 2 (fun _ => 1) f03) (compositeSqWightman g hg 2 (fun _ => 1) f12) := by
    unfold Schwinger.ursell4FromValues
    rw [hscale4, hscale2 f01, hscale2 f23, hscale2 f02, hscale2 f13, hscale2 f03, hscale2 f12]
    push_cast; ring
  rw [hu, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (by positivity) h1

/-- Any inhabitant of `TrueYMContinuumClayFrontier` has genuinely interacting (non-Gaussian)
Minkowski Wightman hierarchy `F.W` (`IsInteracting4 F.W ∧ ¬ IsGaussian4 F.W`). -/
theorem trueYM_W_isInteracting4 {g : CartanFamily}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
    (F : TrueYMContinuumClayFrontier g V R_rep L_rep) :
    Schwinger.IsInteracting4 F.W ∧ ¬ Schwinger.IsGaussian4 F.W := by
  rcases F.negative_quartic_witness with
    ⟨v₀, f, f4, f01, f23, f02, f13, f03, f12, _, hf4, hf01, hf23, hf02, hf13, hf03, hf12, hneg⟩
  have hv2 : (![v₀, v₀] : Fin 2 → V) = fun _ => v₀ := by
    ext i; fin_cases i <;> rfl
  have hne : Schwinger.ursell4FromValues
      (F.W 4 (fun _ => v₀) f4)
      (F.W 2 ![v₀, v₀] f01) (F.W 2 ![v₀, v₀] f23)
      (F.W 2 ![v₀, v₀] f02) (F.W 2 ![v₀, v₀] f13)
      (F.W 2 ![v₀, v₀] f03) (F.W 2 ![v₀, v₀] f12) ≠ 0 := by
    rw [hv2]
    intro h0; rw [h0, Complex.zero_re] at hneg; linarith
  have hI : Schwinger.IsInteracting4 F.W :=
    ⟨fun _ => v₀, f, f4, f01, f23, f02, f13, f03, f12,
     hf4, hf01, hf23, hf02, hf13, hf03, hf12, hne⟩
  exact ⟨hI, Schwinger.not_isGaussian4_of_isInteracting4 hI⟩

/-- **Strict Separation from the Free Composite-Square Regime**:
NO inhabitant `F : TrueYMContinuumClayFrontier g ℝ 1 1` can equal `compositeSqWightman g hg`! -/
theorem trueYM_W_ne_compositeSqWightman {g : CartanFamily}
    (hg : isValidCompactSimple g)
    (F : TrueYMContinuumClayFrontier g ℝ
      (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ))) :
    F.W ≠ compositeSqWightman g hg := by
  intro heq
  rcases F.negative_quartic_witness with
    ⟨v₀, f, f4, f01, f23, f02, f13, f03, f12, hnn, hf4, hf01, hf23, hf02, hf13, hf03, hf12, hneg⟩
  rw [heq] at hneg
  have hge := compositeSqWightman_obstructs_same_field_negative_quartic g hg v₀
    f f4 f01 f23 f02 f13 f03 f12 hf4 hf01 hf23 hf02 hf13 hf03 hf12 hnn
  linarith

/-- **Full Master QFT Reconstruction & Strict Regime Separation**:
any inhabitant `F : TrueYMContinuumClayFrontier g V R_rep L_rep` reduces cleanly through
`ContinuumClayFrontier` → `WightmanReconstruction`, producing:
1. Complete `WightmanHilbert F.wightman`, unit vacuum, `WordGram`, dense invariant domain,
   unitary Poincaré representation `poincareRep` fixing `Ω`, spacelike-microcausal field algebra
   `fieldOp`, and vacuum uniqueness (`wightmanVacuum_unique`);
2. Strict Lorentz-invariant mass gap `WightmanHasMassGap F.W F.Δ` with `0 < F.Δ` AND Hamiltonian
   spectral gap `F.ym_gap_record.massGap = F.Δ` (`∀ ψ ∈ DomH, ⟨Ω, ψ⟩ = 0 → F.Δ ‖ψ‖² ≤ E(ψ)`);
3. Strict separation from BOTH the free/Gaussian regime (`¬ IsGaussian4 F.S ∧ ¬ IsGaussian4 F.W`)
   and the free composite-square regime (`Re(U₄) < 0` same-field witness on nonnegative momentum tests). -/
theorem trueYM_reconstructFullQFT_and_separate {g : CartanFamily}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
    (F : TrueYMContinuumClayFrontier g V R_rep L_rep) :
    Schwinger.SatisfiesOS R_rep F.S ∧
    ¬ Schwinger.IsGaussian4 F.S ∧
    Schwinger.IsInteracting4 F.W ∧
    ¬ Schwinger.IsGaussian4 F.W ∧
    0 < F.Δ ∧
    WightmanHasMassGap F.W F.Δ ∧
    (F.ym_gap_record.massGap = F.Δ ∧
     ∀ ψ : F.ym_gap_record.DomH,
       @inner ℂ F.ym_gap_record.H_phys F.ym_gap_record.innerSpace.toInner
         F.ym_gap_record.vacuum (ψ : F.ym_gap_record.H_phys) = 0 →
       F.Δ * @norm F.ym_gap_record.H_phys F.ym_gap_record.normedGrp.toNorm
         (ψ : F.ym_gap_record.H_phys) ^ 2 ≤ F.ym_gap_record.energyExpectation ψ) ∧
    Wightman.WordGram F.W (Wightman.Reconstruction.wightmanWord F.wightman) ∧
    ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1 ∧
    Dense (Wightman.Reconstruction.wightmanDomain F.wightman :
      Set (Wightman.Reconstruction.WightmanHilbert F.wightman)) ∧
    (∀ (a : Event) (L : Wightman.lorentz),
      Wightman.Reconstruction.poincareRep F.wightman a L
        (Wightman.Reconstruction.wightmanVacuum F.wightman) =
      Wightman.Reconstruction.wightmanVacuum F.wightman) ∧
    (∀ (v w : V) (f₁ f₂ : Test 1),
      (∀ x ∈ tsupport f₁, ∀ y ∈ tsupport f₂, Wightman.q (x 0 - y 0) < 0) →
      ∀ ψ : Wightman.Reconstruction.wightmanDomain F.wightman,
        Wightman.Reconstruction.fieldOp F.wightman v f₁
          (Wightman.Reconstruction.fieldOp F.wightman w f₂ ψ) =
        Wightman.Reconstruction.fieldOp F.wightman w f₂
          (Wightman.Reconstruction.fieldOp F.wightman v f₁ ψ)) ∧
    (∀ ψ : Wightman.Reconstruction.WightmanHilbert F.wightman,
      (∀ a : Event, Wightman.Reconstruction.poincareRep F.wightman a 1 ψ = ψ) →
      ψ = inner ℂ (Wightman.Reconstruction.wightmanVacuum F.wightman) ψ •
        Wightman.Reconstruction.wightmanVacuum F.wightman) ∧
    (∃ (v₀ : V) (f : Fin 4 → Test 1) (f4 : Test 4) (f01 f23 f02 f13 f03 f12 : Test 2),
      (∀ (j : Fin 4) (q : Points 1), ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re) ∧
      (∀ x, f4 x = Schwinger.prodTensor4 f x) ∧
      (∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x) ∧
      (∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x) ∧
      (∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x) ∧
      (∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x) ∧
      (∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x) ∧
      (∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) ∧
      (Schwinger.ursell4FromValues
        (F.W 4 (fun _ => v₀) f4)
        (F.W 2 (fun _ => v₀) f01) (F.W 2 (fun _ => v₀) f23)
        (F.W 2 (fun _ => v₀) f02) (F.W 2 (fun _ => v₀) f13)
        (F.W 2 (fun _ => v₀) f03) (F.W 2 (fun _ => v₀) f12)).re < 0) := by
  have hQFT := F.toContinuumClayFrontier.reconstructFullQFT
  have hIW := trueYM_W_isInteracting4 F
  have hΔpos : 0 < F.Δ := F.gap_eq ▸ F.ym_gap_record.massGap_pos
  have hHam : ∀ ψ : F.ym_gap_record.DomH,
      @inner ℂ F.ym_gap_record.H_phys F.ym_gap_record.innerSpace.toInner
        F.ym_gap_record.vacuum (ψ : F.ym_gap_record.H_phys) = 0 →
      F.Δ * @norm F.ym_gap_record.H_phys F.ym_gap_record.normedGrp.toNorm
        (ψ : F.ym_gap_record.H_phys) ^ 2 ≤ F.ym_gap_record.energyExpectation ψ := by
    intro ψ hψ
    rw [← F.gap_eq]
    exact F.ym_gap_record.spectral_mass_gap ψ hψ
  exact ⟨hQFT.1, hQFT.2.1, hIW.1, hIW.2, hΔpos, hQFT.2.2.1, ⟨F.gap_eq, hHam⟩,
    hQFT.2.2.2.1, hQFT.2.2.2.2.1, hQFT.2.2.2.2.2.1, hQFT.2.2.2.2.2.2.1,
    hQFT.2.2.2.2.2.2.2.1, hQFT.2.2.2.2.2.2.2.2, F.negative_quartic_witness⟩

end TrichotomyAndSeparation

-- =====================================================================
-- 2.  UV-Regulated 4D Continuum Euclidean Quartic-Dressed Hierarchy
--     (`quarticDressedSchwinger4D`: `E0`, `E1`, `E3`, & `Re(U₄) < 0`)
-- =====================================================================

section QuarticDressedEuclidean4D

/-- UV-regulated, `SO(4)`-invariant, massive 4D Euclidean momentum weight at Casimir mass
`Δ_σ(g)` and UV cutoff scale `Λ > 0`:
  `w_{g,Λ}(p) = exp(-‖p‖² / Λ²) / (‖p‖² + Δ_σ(g)²)`. -/
def eucRegWeight4D (g : CartanFamily) (Λ : ℝ) (p : Event) : ℝ :=
  Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) / (‖p‖ ^ 2 + (sigmaCasimirMassGap g) ^ 2)

/-- UV-regulated 4D Euclidean massive measure `dμ_{g,Λ}(p) = w_{g,Λ}(p) d⁴p`. -/
def eucRegMeasure4D (g : CartanFamily) (Λ : ℝ) : Measure Event :=
  (volume : Measure Event).withDensity fun p => ENNReal.ofReal (eucRegWeight4D g Λ p)

theorem eucRegWeight4D_pos (g : CartanFamily) (hg : isValidCompactSimple g) (Λ : ℝ) (p : Event) :
    0 < eucRegWeight4D g Λ p := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  unfold eucRegWeight4D
  positivity

theorem eucRegWeight4D_le (g : CartanFamily) (hg : isValidCompactSimple g) (Λ : ℝ) (p : Event) :
    eucRegWeight4D g Λ p ≤
      ((sigmaCasimirMassGap g) ^ 2)⁻¹ * Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  unfold eucRegWeight4D
  rw [div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact inv_anti₀ (sq_pos_of_pos hΔ) (by linarith [sq_nonneg ‖p‖])

theorem eucRegWeight4D_le_const (g : CartanFamily) (hg : isValidCompactSimple g) (Λ : ℝ) (p : Event) :
    eucRegWeight4D g Λ p ≤ ((sigmaCasimirMassGap g) ^ 2)⁻¹ := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hexp : Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  calc
    eucRegWeight4D g Λ p ≤ ((sigmaCasimirMassGap g) ^ 2)⁻¹ * Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) :=
      eucRegWeight4D_le g hg Λ p
    _ ≤ ((sigmaCasimirMassGap g) ^ 2)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ((sigmaCasimirMassGap g) ^ 2)⁻¹ := mul_one _

theorem eucRegWeight4D_continuous (g : CartanFamily) (hg : isValidCompactSimple g) (Λ : ℝ) :
    Continuous (eucRegWeight4D g Λ) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  unfold eucRegWeight4D
  refine Continuous.div ?_ ?_
    (fun p => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ‖p‖) (sq_pos_of_pos hΔ)))
  · exact Real.continuous_exp.comp (((continuous_norm.pow 2).div_const _).neg)
  · exact (continuous_norm.pow 2).add continuous_const

theorem eucRegWeight4D_radial (g : CartanFamily) (Λ : ℝ) {p q : Event} (hn : ‖p‖ = ‖q‖) :
    eucRegWeight4D g Λ p = eucRegWeight4D g Λ q := by
  unfold eucRegWeight4D; rw [hn]

private theorem lintegral_exp_neg_norm_sq_lt_top {Λ : ℝ} (hΛ : 0 < Λ) :
    ∫⁻ p : Event, ENNReal.ofReal (Real.exp (-(‖p‖ ^ 2 / Λ ^ 2))) ∂volume < ⊤ := by
  let C : ℝ := 32 + 192 * Λ ^ 6
  have hCpos : 0 < C := by positivity
  have hpt (p : Event) : Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) ≤ C * (1 + ‖p‖) ^ (-(5 : ℝ)) := by
    have h1p : 0 < 1 + ‖p‖ := by positivity
    rw [Real.rpow_neg h1p.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hmul : Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) * (1 + ‖p‖) ^ 5 ≤ C := by
      rcases le_or_gt ‖p‖ 1 with h1 | h1
      · have hp5 : (1 + ‖p‖) ^ 5 ≤ 32 := by
          have : 1 + ‖p‖ ≤ 2 := by linarith
          calc (1 + ‖p‖) ^ 5 ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ h1p.le this 5
            _ = 32 := by norm_num
        have hexp : Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        calc Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) * (1 + ‖p‖) ^ 5
            ≤ 1 * 32 := mul_le_mul hexp hp5 (by positivity) zero_le_one
          _ ≤ C := by dsimp only [C]; linarith [show 0 ≤ 192 * Λ ^ 6 by positivity]
      · have h2p : 1 + ‖p‖ ≤ 2 * ‖p‖ := by linarith
        have hp5 : (1 + ‖p‖) ^ 5 ≤ 32 * ‖p‖ ^ 6 := by
          have h56 : ‖p‖ ^ 5 ≤ ‖p‖ ^ 6 := by
            have := pow_le_pow_right₀ h1.le (by norm_num : 5 ≤ 6)
            exact this
          calc (1 + ‖p‖) ^ 5 ≤ (2 * ‖p‖) ^ 5 := pow_le_pow_left₀ h1p.le h2p 5
            _ = 32 * ‖p‖ ^ 5 := by ring
            _ ≤ 32 * ‖p‖ ^ 6 := by linarith
        have hfac : (‖p‖ ^ 2 / Λ ^ 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (‖p‖ ^ 2 / Λ ^ 2) :=
          Real.pow_div_factorial_le_exp (‖p‖ ^ 2 / Λ ^ 2) (by positivity) 3
        have hfac6 : ‖p‖ ^ 6 ≤ 6 * Λ ^ 6 * Real.exp (‖p‖ ^ 2 / Λ ^ 2) := by
          have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
          rw [hfact, div_pow, ← pow_mul, ← pow_mul] at hfac
          have hpos6 : (0 : ℝ) < 6 * Λ ^ 6 := by positivity
          have hdiv : ‖p‖ ^ 6 / (6 * Λ ^ 6) ≤ Real.exp (‖p‖ ^ 2 / Λ ^ 2) := by
            simpa [div_div, mul_comm] using hfac
          exact (div_le_iff₀ hpos6).mp hdiv |> fun h => by linarith
        have hcancel : Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) * Real.exp (‖p‖ ^ 2 / Λ ^ 2) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) * (1 + ‖p‖) ^ 5
            ≤ Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) * (32 * ‖p‖ ^ 6) :=
              mul_le_mul_of_nonneg_left hp5 (Real.exp_pos _).le
          _ ≤ Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) * (32 * (6 * Λ ^ 6 * Real.exp (‖p‖ ^ 2 / Λ ^ 2))) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = 192 * Λ ^ 6 * (Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)) * Real.exp (‖p‖ ^ 2 / Λ ^ 2)) := by ring
          _ = 192 * Λ ^ 6 := by rw [hcancel, mul_one]
          _ ≤ C := by dsimp only [C]; linarith
    exact (le_mul_inv_iff₀ (pow_pos h1p 5)).mpr hmul
  have hint5 : Integrable (fun p : Event => (1 + ‖p‖) ^ (-(5 : ℝ))) (volume : Measure Event) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  calc
    ∫⁻ p : Event, ENNReal.ofReal (Real.exp (-(‖p‖ ^ 2 / Λ ^ 2))) ∂volume
        ≤ ∫⁻ p : Event, ENNReal.ofReal C * ‖(1 + ‖p‖) ^ (-(5 : ℝ))‖ₑ ∂volume := by
          refine lintegral_mono fun p => ?_
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _),
              ← ENNReal.ofReal_mul hCpos.le]
          exact ENNReal.ofReal_le_ofReal (hpt p)
    _ = ENNReal.ofReal C * ∫⁻ p : Event, ‖(1 + ‖p‖) ^ (-(5 : ℝ))‖ₑ ∂volume :=
          lintegral_const_mul _ (by fun_prop)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (hasFiniteIntegral_iff_eNorm.mp hint5.hasFiniteIntegral)

theorem eucRegMeasure4D_isFinite (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) : IsFiniteMeasure (eucRegMeasure4D g Λ) := by
  constructor
  unfold eucRegMeasure4D
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hm_exp : Measurable (fun p : Event => ENNReal.ofReal (Real.exp (-(‖p‖ ^ 2 / Λ ^ 2)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  calc
    ∫⁻ p : Event, ENNReal.ofReal (eucRegWeight4D g Λ p) ∂volume
        ≤ ∫⁻ p : Event,
            ENNReal.ofReal (((sigmaCasimirMassGap g) ^ 2)⁻¹) *
              ENNReal.ofReal (Real.exp (-(‖p‖ ^ 2 / Λ ^ 2))) ∂volume := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
          exact ENNReal.ofReal_le_ofReal (eucRegWeight4D_le g hg Λ p)
    _ = ENNReal.ofReal (((sigmaCasimirMassGap g) ^ 2)⁻¹) *
          ∫⁻ p : Event, ENNReal.ofReal (Real.exp (-(‖p‖ ^ 2 / Λ ^ 2))) ∂volume :=
          lintegral_const_mul _ hm_exp
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_exp_neg_norm_sq_lt_top hΛ)

theorem eucRegMeasure4D_hasTemperateGrowth (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) : (eucRegMeasure4D g Λ).HasTemperateGrowth :=
  @hasTemperateGrowth_of_isFinite _ _ _ _ (eucRegMeasure4D g Λ) (eucRegMeasure4D_isFinite g hg hΛ)

theorem eucRegMeasure4D_so4_invariant (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ : ℝ) (R : Schwinger.so4) :
    MeasurePreserving (R.val.symm : Event → Event) (eucRegMeasure4D g Λ) (eucRegMeasure4D g Λ) := by
  let iso : Event ≃ₗᵢ[ℝ] Event := (so4ToIsometry R).symm
  have hmp : MeasurePreserving (iso : Event → Event) volume volume := iso.measurePreserving
  have hcoe : (iso : Event → Event) = (R.val.symm : Event → Event) := rfl
  refine ⟨iso.continuous.measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [← hcoe, Measure.map_apply iso.continuous.measurable hs]
  unfold eucRegMeasure4D
  rw [withDensity_apply _ (iso.continuous.measurable hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (iso.continuous.measurable hs), ← lintegral_indicator hs]
  have hmeas_ind : Measurable (s.indicator (ENNReal.ofReal ∘ eucRegWeight4D g Λ)) :=
    (ENNReal.measurable_ofReal.comp (eucRegWeight4D_continuous g hg Λ).measurable).indicator hs
  have hcomp := hmp.lintegral_comp hmeas_ind
  change ∫⁻ a, (iso ⁻¹' s).indicator (ENNReal.ofReal ∘ eucRegWeight4D g Λ) a ∂volume =
    ∫⁻ b, s.indicator (ENNReal.ofReal ∘ eucRegWeight4D g Λ) b ∂volume
  rw [← hcomp]
  refine lintegral_congr fun p => ?_
  by_cases hp : iso p ∈ s
  · have hp' : p ∈ iso ⁻¹' s := hp
    simp only [Set.indicator_of_mem hp', Set.indicator_of_mem hp, Function.comp_apply]
    rw [eucRegWeight4D_radial g Λ (iso.norm_map p).symm]
  · have hp' : p ∉ iso ⁻¹' s := hp
    simp only [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]

theorem eucRegMeasure4D_neg_invariant (g : CartanFamily) (hg : isValidCompactSimple g) (Λ : ℝ) :
    MeasurePreserving (fun p : Event => -p) (eucRegMeasure4D g Λ) (eucRegMeasure4D g Λ) := by
  have hmp : MeasurePreserving (fun p : Event => -p) (volume : Measure Event) volume :=
    Measure.measurePreserving_neg volume
  refine ⟨measurable_neg, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply measurable_neg hs]
  unfold eucRegMeasure4D
  rw [withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have hmeas_ind : Measurable (s.indicator (ENNReal.ofReal ∘ eucRegWeight4D g Λ)) :=
    (ENNReal.measurable_ofReal.comp (eucRegWeight4D_continuous g hg Λ).measurable).indicator hs
  have hcomp := hmp.lintegral_comp hmeas_ind
  change ∫⁻ a, (Neg.neg ⁻¹' s).indicator (ENNReal.ofReal ∘ eucRegWeight4D g Λ) a ∂volume =
    ∫⁻ b, s.indicator (ENNReal.ofReal ∘ eucRegWeight4D g Λ) b ∂volume
  rw [← hcomp]
  refine lintegral_congr fun p => ?_
  by_cases hp : -p ∈ s
  · have hp' : p ∈ Neg.neg ⁻¹' s := hp
    simp only [Set.indicator_of_mem hp', Set.indicator_of_mem hp, Function.comp_apply]
    rw [eucRegWeight4D_radial g Λ (norm_neg p).symm]
  · have hp' : p ∉ Neg.neg ⁻¹' s := hp
    simp only [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]

theorem eucRegMeasure4D_ball_pos (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ : ℝ) (c : Event) {r : ℝ} (hr : 0 < r) :
    0 < eucRegMeasure4D g Λ (Metric.ball c r) := by
  unfold eucRegMeasure4D
  rw [withDensity_apply _ measurableSet_ball]
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  let M : ℝ := ‖c‖ + r
  let c₀ : ℝ := Real.exp (-(M ^ 2 / Λ ^ 2)) / (M ^ 2 + (sigmaCasimirMassGap g) ^ 2)
  have hc₀ : 0 < c₀ := by positivity
  have hlow : ENNReal.ofReal c₀ * (volume : Measure Event) (Metric.ball c r) ≤
      ∫⁻ p in Metric.ball c r, ENNReal.ofReal (eucRegWeight4D g Λ p) ∂volume := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_ball fun p hp => ENNReal.ofReal_le_ofReal ?_
    have hd : ‖p - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hnp : ‖p‖ ≤ M := by
      have htri := norm_sub_le p c
      have := norm_add_le (p - c) c
      rw [sub_add_cancel] at this
      linarith
    have hnsq : ‖p‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg p]
    unfold eucRegWeight4D c₀
    refine div_le_div₀ (Real.exp_pos _).le ?_ (by positivity) (by linarith)
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hnsq (sq_nonneg Λ)))
  have hvpos : 0 < (volume : Measure Event) (Metric.ball c r) :=
    Metric.measure_ball_pos volume c hr
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀).ne' hvpos.ne') hlow

-- ---------------------------------------------------------------------
-- 4D Continuum Momentum-Conserving Local Quartic Contact Vertex `V_4^{Euc}`
-- ---------------------------------------------------------------------

/-- Momentum-conserving hyperplane embedding `(p₀, p₁, p₂) ↦ (p₀, p₁, p₂, -(p₀ + p₁ + p₂))`. -/
def contactEmbed4 (p : Fin 3 → Event) : Points 4 :=
  WithLp.toLp 2 ![p 0, p 1, p 2, -(p 0 + p 1 + p 2)]

theorem continuous_contactEmbed4 : Continuous contactEmbed4 := by
  unfold contactEmbed4
  refine (PiLp.continuous_toLp 2 _).comp ?_
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 2
  · exact ((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2) |>.neg

theorem measurable_contactEmbed4 : Measurable contactEmbed4 :=
  continuous_contactEmbed4.measurable

theorem contactEmbed4_sum_zero (p : Fin 3 → Event) :
    ∑ j : Fin 4, contactEmbed4 p j = 0 := by
  rw [Fin.sum_univ_four]
  change p 0 + p 1 + p 2 + -(p 0 + p 1 + p 2) = 0
  abel

/-- Product of all four UV-regulated weights on the momentum-conserving 4-vertex hyperplane:
  `W₄(p₀, p₁, p₂) = w(p₀) w(p₁) w(p₂) w(-(p₀ + p₁ + p₂))`. -/
def contactWeight4Euc (g : CartanFamily) (Λ : ℝ) (p : Fin 3 → Event) : ℝ :=
  ∏ j : Fin 4, eucRegWeight4D g Λ (contactEmbed4 p j)

theorem contactWeight4Euc_pos (g : CartanFamily) (hg : isValidCompactSimple g) (Λ : ℝ)
    (p : Fin 3 → Event) : 0 < contactWeight4Euc g Λ p :=
  Finset.prod_pos fun _ _ => eucRegWeight4D_pos g hg Λ _

theorem contactWeight4Euc_continuous (g : CartanFamily) (hg : isValidCompactSimple g) (Λ : ℝ) :
    Continuous (contactWeight4Euc g Λ) := by
  have hc (j : Fin 4) : Continuous (fun p : Fin 3 → Event => eucRegWeight4D g Λ (contactEmbed4 p j)) :=
    (eucRegWeight4D_continuous g hg Λ).comp
      (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp continuous_contactEmbed4)
  have heq : contactWeight4Euc g Λ = fun p =>
      eucRegWeight4D g Λ (contactEmbed4 p 0) * eucRegWeight4D g Λ (contactEmbed4 p 1) *
      eucRegWeight4D g Λ (contactEmbed4 p 2) * eucRegWeight4D g Λ (contactEmbed4 p 3) := by
    funext p; unfold contactWeight4Euc; rw [Fin.prod_univ_four]
  rw [heq]
  exact (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3)

/-- Base finite measure on `(Fin 3 → Event)` weighted by `W₄(p₀, p₁, p₂)`. -/
def contactBaseMeasure4Euc (g : CartanFamily) (Λ : ℝ) : Measure (Fin 3 → Event) :=
  (volume : Measure (Fin 3 → Event)).withDensity fun p =>
    ENNReal.ofReal (contactWeight4Euc g Λ p)

/-- Pushforward 4-point local contact measure `ν₄^{Euc}` on `Points 4`. -/
def contactVertex4EucMeasure (g : CartanFamily) (Λ : ℝ) : Measure (Points 4) :=
  Measure.map contactEmbed4 (contactBaseMeasure4Euc g Λ)

theorem contactBaseMeasure4Euc_isFinite (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) : IsFiniteMeasure (contactBaseMeasure4Euc g Λ) := by
  constructor
  unfold contactBaseMeasure4Euc
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hμfin := eucRegMeasure4D_isFinite g hg hΛ
  have h1 : (∫⁻ x : Event, ENNReal.ofReal (eucRegWeight4D g Λ x) ∂volume) < ⊤ := by
    have h := hμfin.measure_univ_lt_top
    unfold eucRegMeasure4D at h
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  calc
    ∫⁻ p : Fin 3 → Event, ENNReal.ofReal (contactWeight4Euc g Λ p) ∂volume
        ≤ ∫⁻ p : Fin 3 → Event,
            ENNReal.ofReal (((sigmaCasimirMassGap g) ^ 2)⁻¹) *
              ∏ i : Fin 3, ENNReal.ofReal (eucRegWeight4D g Λ (p i)) ∂volume := by
          refine lintegral_mono fun p => ?_
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (eucRegWeight4D_pos g hg Λ _).le),
              ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold contactWeight4Euc
          rw [Fin.prod_univ_four, Fin.prod_univ_three]
          have h0 : contactEmbed4 p 0 = p 0 := rfl
          have h1' : contactEmbed4 p 1 = p 1 := rfl
          have h2 : contactEmbed4 p 2 = p 2 := rfl
          rw [h0, h1', h2, mul_comm (((sigmaCasimirMassGap g) ^ 2)⁻¹)]
          exact mul_le_mul_of_nonneg_left (eucRegWeight4D_le_const g hg Λ _)
            (mul_nonneg (mul_nonneg (eucRegWeight4D_pos g hg Λ _).le (eucRegWeight4D_pos g hg Λ _).le)
              (eucRegWeight4D_pos g hg Λ _).le)
    _ = ENNReal.ofReal (((sigmaCasimirMassGap g) ^ 2)⁻¹) *
          ∫⁻ p : Fin 3 → Event, ∏ i : Fin 3, ENNReal.ofReal (eucRegWeight4D g Λ (p i)) ∂volume :=
          lintegral_const_mul _ (Finset.measurable_prod _ fun i _ =>
            ENNReal.measurable_ofReal.comp ((eucRegWeight4D_continuous g hg Λ).measurable.comp
              (measurable_pi_apply i)))
    _ = ENNReal.ofReal (((sigmaCasimirMassGap g) ^ 2)⁻¹) *
          (∫⁻ x : Event, ENNReal.ofReal (eucRegWeight4D g Λ x) ∂volume) ^ Fintype.card (Fin 3) := by
          congr 1
          exact lintegral_pi_fintype_prod (ι := Fin 3) (volume : Measure Event)
            (fun x => ENNReal.ofReal (eucRegWeight4D g Λ x))
            (ENNReal.measurable_ofReal.comp (eucRegWeight4D_continuous g hg Λ).measurable)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top h1)

theorem contactVertex4EucMeasure_isFinite (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) : IsFiniteMeasure (contactVertex4EucMeasure g Λ) := by
  have := contactBaseMeasure4Euc_isFinite g hg hΛ
  unfold contactVertex4EucMeasure
  exact Measure.isFiniteMeasure_map _ _

theorem contactVertex4EucMeasure_hasTemperateGrowth (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) : (contactVertex4EucMeasure g Λ).HasTemperateGrowth :=
  @hasTemperateGrowth_of_isFinite _ _ _ _ (contactVertex4EucMeasure g Λ)
    (contactVertex4EucMeasure_isFinite g hg hΛ)

/-- Continuous linear 4-point local Euclidean contact functional `V₄^{Euc} : Test 4 →L[ℂ] ℂ`. -/
def contactVertex4EucCLM (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) : Test 4 →L[ℂ] ℂ :=
  haveI : (contactVertex4EucMeasure g Λ).HasTemperateGrowth :=
    contactVertex4EucMeasure_hasTemperateGrowth g hg hΛ
  (SchwartzMap.integralCLM ℂ (contactVertex4EucMeasure g Λ)).comp
    (SchwartzMap.fourierTransformCLM ℂ)

theorem contactVertex4EucCLM_apply (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) (f : Test 4) :
    contactVertex4EucCLM g hg hΛ f =
      ∫ p : Fin 3 → Event,
        ((contactWeight4Euc g Λ p : ℝ) : ℂ) * (𝓕 f : Test 4) (contactEmbed4 p) ∂volume := by
  have : (contactVertex4EucMeasure g Λ).HasTemperateGrowth :=
    contactVertex4EucMeasure_hasTemperateGrowth g hg hΛ
  have : IsFiniteMeasure (contactBaseMeasure4Euc g Λ) :=
    contactBaseMeasure4Euc_isFinite g hg hΛ
  unfold contactVertex4EucCLM
  rw [ContinuousLinearMap.comp_apply, SchwartzMap.integralCLM_apply]
  change ∫ q : Points 4, (𝓕 f : Test 4) q ∂(Measure.map contactEmbed4 (contactBaseMeasure4Euc g Λ)) = _
  rw [integral_map measurable_contactEmbed4.aemeasurable
    ((𝓕 f : Test 4).continuous.aestronglyMeasurable)]
  unfold contactBaseMeasure4Euc
  change ∫ x : Fin 3 → Event, (𝓕 f : Test 4) (contactEmbed4 x)
      ∂volume.withDensity (ENNReal.ofReal ∘ contactWeight4Euc g Λ) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (ENNReal.measurable_ofReal.comp (contactWeight4Euc_continuous g hg Λ).measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change (ENNReal.ofReal (contactWeight4Euc g Λ p)).toReal • (𝓕 f : Test 4) (contactEmbed4 p) = _
  rw [ENNReal.toReal_ofReal (contactWeight4Euc_pos g hg Λ p).le, Complex.real_smul]

/-- **Exact 4D `E(4) = ℝ⁴ ⋊ SO(4)` Covariance of `contactVertex4EucCLM`**. -/
theorem contactVertex4EucCLM_E1 (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) (R : Schwinger.so4) (a : Event) (f : Test 4) :
    contactVertex4EucCLM g hg hΛ (schwartzAffinePullback R.val.symm a f) =
      contactVertex4EucCLM g hg hΛ f := by
  rw [contactVertex4EucCLM_apply, contactVertex4EucCLM_apply]
  let iso : Event ≃ₗᵢ[ℝ] Event := so4ToIsometry R
  have hdet : LinearEquiv.det R.val = 1 := R.property.1
  have hadj : ∀ x y : Event, inner ℝ (R.val x) y = inner ℝ x (R.val.symm y) := fun x y => by
    have := iso.inner_map_map x (R.val.symm y)
    simpa [iso, so4ToIsometry] using this
  have hpt (p : Fin 3 → Event) :
      ((contactWeight4Euc g Λ p : ℝ) : ℂ) *
        (𝓕 (schwartzAffinePullback R.val.symm a f) : Test 4) (contactEmbed4 p) =
      ((contactWeight4Euc g Λ (fun i => R.val.symm (p i)) : ℝ) : ℂ) *
        (𝓕 f : Test 4) (contactEmbed4 (fun i => R.val.symm (p i))) := by
    rw [fourier_schwartzAffinePullback R.val R.val.symm hdet hadj
      a f (contactEmbed4 p) (contactEmbed4_sum_zero p)]
    have hemb : pointsLinEquiv R.val.symm (contactEmbed4 p) =
        contactEmbed4 (fun i => R.val.symm (p i)) := by
      refine PiLp.ext fun j => ?_
      fin_cases j
      · rfl
      · rfl
      · rfl
      · change R.val.symm (-(p 0 + p 1 + p 2)) = -(R.val.symm (p 0) + R.val.symm (p 1) + R.val.symm (p 2))
        simp [map_neg, map_add]
    have hwt : contactWeight4Euc g Λ p = contactWeight4Euc g Λ (fun i => R.val.symm (p i)) := by
      unfold contactWeight4Euc
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hemb]
      exact eucRegWeight4D_radial g Λ (iso.symm.norm_map _).symm
    rw [hemb, hwt]
  simp_rw [hpt]
  let eR : (Fin 3 → Event) ≃ᵐ (Fin 3 → Event) :=
    MeasurableEquiv.piCongrRight fun _ => iso.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eR (volume : Measure (Fin 3 → Event)) volume := by
    refine ⟨eR.measurable, ?_⟩
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin 3 => (volume : Measure Event))
      (f := fun _ : Fin 3 => (iso.symm : Event → Event))
      (hμ := fun _ => by rw [iso.symm.measurePreserving.map_eq]; infer_instance)
      (fun _ => iso.symm.continuous.measurable.aemeasurable)
    have hcoe : (eR : (Fin 3 → Event) → (Fin 3 → Event)) = fun p i => iso.symm (p i) := rfl
    change Measure.map eR (Measure.pi fun _ : Fin 3 => (volume : Measure Event)) =
      Measure.pi fun _ : Fin 3 => (volume : Measure Event)
    rw [hcoe, h1]
    simp [iso.symm.measurePreserving.map_eq]
  exact hmp.integral_comp' (f := eR) (fun p =>
    ((contactWeight4Euc g Λ p : ℝ) : ℂ) * (𝓕 f : Test 4) (contactEmbed4 p))

-- Exact `S_4` permutation symmetry (`E3`) of `contactVertex4EucCLM` via Fubini + swap induction!

/-- Induced action of `σ : Equiv.Perm (Fin 4)` on the 3 independent momenta `Fin 3 → Event`. -/
private def permAction4 (σ : Equiv.Perm (Fin 4)) (p : Fin 3 → Event) : Fin 3 → Event :=
  fun i => contactEmbed4 p (σ i.castSucc)

private theorem contactEmbed4_permAction4 (σ : Equiv.Perm (Fin 4)) (p : Fin 3 → Event) :
    contactEmbed4 (permAction4 σ p) = pointsPermEquiv σ (contactEmbed4 p) := by
  refine PiLp.ext fun j => ?_
  fin_cases j
  · rfl
  · rfl
  · rfl
  · change -(contactEmbed4 p (σ 0) + contactEmbed4 p (σ 1) + contactEmbed4 p (σ 2)) =
      contactEmbed4 p (σ 3)
    have hsum : ∑ k : Fin 4, contactEmbed4 p (σ k) = 0 := by
      rw [Equiv.sum_comp σ (fun k => contactEmbed4 p k)]
      exact contactEmbed4_sum_zero p
    rw [Fin.sum_univ_four] at hsum
    exact eq_of_sub_eq_zero (by
      calc
        -(contactEmbed4 p (σ 0) + contactEmbed4 p (σ 1) + contactEmbed4 p (σ 2)) -
            contactEmbed4 p (σ 3)
            = -(contactEmbed4 p (σ 0) + contactEmbed4 p (σ 1) + contactEmbed4 p (σ 2) +
                contactEmbed4 p (σ 3)) := by abel
        _ = -0 := by rw [hsum]
        _ = 0 := neg_zero)

private theorem permAction4_mul (σ τ : Equiv.Perm (Fin 4)) (p : Fin 3 → Event) :
    permAction4 (σ * τ) p = permAction4 τ (permAction4 σ p) := by
  ext i μ
  change contactEmbed4 p (σ (τ i.castSucc)) μ = contactEmbed4 (permAction4 σ p) (τ i.castSucc) μ
  rw [contactEmbed4_permAction4]
  rfl

private theorem permAction4_one (p : Fin 3 → Event) : permAction4 1 p = p := by
  ext i μ; fin_cases i <;> rfl

private theorem measurable_permAction4 (σ : Equiv.Perm (Fin 4)) : Measurable (permAction4 σ) :=
  Measurable.of_eval fun i =>
    ((measurable_pi_apply (σ i.castSucc)).comp (PiLp.continuous_ofLp 2 _).measurable).comp
      measurable_contactEmbed4

private theorem measurePreserving_permAction4_fin3 (τ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (fun p : Fin 3 → Event => p ∘ τ)
      (volume : Measure (Fin 3 → Event)) volume := by
  have hm : Measurable (fun p : Fin 3 → Event => p ∘ τ) :=
    Measurable.of_eval fun i => measurable_pi_apply (τ i)
  refine ⟨hm, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : Fin 3 → Event => p ∘ τ) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin 3 => s (τ.symm i)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Function.comp_apply]
    exact ⟨fun h i => by simpa using h (τ.symm i), fun h i => by simpa using h (τ i)⟩
  rw [hpre]
  change (Measure.pi fun _ : Fin 3 => (volume : Measure Event)) (Set.univ.pi fun i => s (τ.symm i)) = _
  rw [Measure.pi_pi]
  exact Equiv.prod_comp τ.symm fun i => (volume : Measure Event) (s i)

private theorem measurePreserving_permAction4_swap23 :
    MeasurePreserving (permAction4 (Equiv.swap (2 : Fin 4) 3))
      (volume : Measure (Fin 3 → Event)) volume := by
  have hhm : Measurable (permAction4 (Equiv.swap (2 : Fin 4) 3)) :=
    measurable_permAction4 _
  let e : (Fin 3 → Event) ≃ᵐ ((Fin 2 → Event) × Event) :=
    { toFun := fun p => (fun i : Fin 2 => p i.castSucc, p 2)
      invFun := fun qr => ![qr.1 0, qr.1 1, qr.2]
      left_inv := fun p => funext fun i => by fin_cases i <;> rfl
      right_inv := fun qr => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
      measurable_toFun := Measurable.prodMk
        (Measurable.of_eval fun i : Fin 2 => measurable_pi_apply i.castSucc) (measurable_pi_apply 2)
      measurable_invFun := Measurable.of_eval fun i : Fin 3 => by
        fin_cases i
        · change Measurable fun qr : (Fin 2 → Event) × Event => qr.1 0
          exact (measurable_pi_apply 0).comp measurable_fst
        · change Measurable fun qr : (Fin 2 → Event) × Event => qr.1 1
          exact (measurable_pi_apply 1).comp measurable_fst
        · change Measurable fun qr : (Fin 2 → Event) × Event => qr.2
          exact measurable_snd }
  have hsymm : MeasurePreserving e.symm
      ((volume : Measure (Fin 2 → Event)).prod (volume : Measure Event))
      (volume : Measure (Fin 3 → Event)) := by
    refine ⟨e.symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun u hu => ?_
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hu)]
    have hpre2 : e.symm ⁻¹' Set.univ.pi u =
        (Set.univ.pi (fun i : Fin 2 => u i.castSucc)) ×ˢ (u 2) := by
      ext ⟨q, r⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, e]
      constructor
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i
          · exact h 0
          · exact h 1
        · exact h 2
      · intro ⟨hq, hr⟩ j
        fin_cases j
        · exact hq 0
        · exact hq 1
        · exact hr
    rw [hpre2, Measure.prod_prod]
    change (Measure.pi fun _ : Fin 2 => (volume : Measure Event))
        (Set.univ.pi fun i : Fin 2 => u i.castSucc) * volume (u 2) = _
    rw [Measure.pi_pi, Fin.prod_univ_three, Fin.prod_univ_two]
    rfl
  refine ⟨hhm, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hhm hA, ← lintegral_indicator_one hA,
      ← lintegral_indicator_one (hhm hA)]
  rw [← hsymm.map_eq]
  change (∫⁻ a, (permAction4 (Equiv.swap (2 : Fin 4) 3) ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) a
      ∂Measure.map e.symm (volume.prod volume)) =
    ∫⁻ a, A.indicator (fun _ => (1 : ℝ≥0∞)) a ∂Measure.map e.symm (volume.prod volume)
  rw [lintegral_map (measurable_const.indicator (hhm hA)) e.symm.measurable,
      lintegral_map (measurable_const.indicator hA) e.symm.measurable]
  rw [lintegral_prod
        (fun a => (permAction4 (Equiv.swap (2 : Fin 4) 3) ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) (e.symm a))
        ((measurable_const.indicator (hhm hA)).comp e.symm.measurable).aemeasurable,
      lintegral_prod
        (fun a => A.indicator (fun _ => (1 : ℝ≥0∞)) (e.symm a))
        ((measurable_const.indicator hA).comp e.symm.measurable).aemeasurable]
  refine lintegral_congr fun q => ?_
  have hshift (r : Event) :
      permAction4 (Equiv.swap (2 : Fin 4) 3) (e.symm (q, r)) =
        e.symm (q, -(q 0 + q 1 + r)) := by
    ext i μ
    fin_cases i <;> rfl
  have hind (r : Event) :
      Set.indicator (permAction4 (Equiv.swap (2 : Fin 4) 3) ⁻¹' A) (fun _ => (1 : ℝ≥0∞))
        (e.symm (q, r)) =
      Set.indicator A (fun _ => (1 : ℝ≥0∞)) (e.symm (q, -(q 0 + q 1 + r))) := by
    rw [← hshift r]
    by_cases h : permAction4 (Equiv.swap (2 : Fin 4) 3) (e.symm (q, r)) ∈ A
    · have h' : e.symm (q, r) ∈ permAction4 (Equiv.swap (2 : Fin 4) 3) ⁻¹' A := h
      simp [Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : e.symm (q, r) ∉ permAction4 (Equiv.swap (2 : Fin 4) 3) ⁻¹' A := h
      simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  simp_rw [hind]
  calc
    ∫⁻ r : Event, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (e.symm (q, -(q 0 + q 1 + r))) ∂volume
        = ∫⁻ r : Event, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (e.symm (q, -r)) ∂volume :=
          MeasureTheory.lintegral_add_left_eq_self
            (fun r : Event => Set.indicator A (fun _ => (1 : ℝ≥0∞)) (e.symm (q, -r))) (q 0 + q 1)
    _ = ∫⁻ r : Event, Set.indicator A (fun _ => (1 : ℝ≥0∞)) (e.symm (q, r)) ∂volume :=
          MeasureTheory.lintegral_neg_eq_self
            (fun r : Event => Set.indicator A (fun _ => (1 : ℝ≥0∞)) (e.symm (q, r)))

private theorem measurePreserving_permAction4_swap (i j : Fin 4) :
    MeasurePreserving (permAction4 (Equiv.swap i j))
      (volume : Measure (Fin 3 → Event)) volume := by
  have h01 : MeasurePreserving (permAction4 (Equiv.swap (0 : Fin 4) 1)) volume volume := by
    have heq : permAction4 (Equiv.swap (0 : Fin 4) 1) = fun p => p ∘ Equiv.swap (0 : Fin 3) 1 := by
      ext p k μ; fin_cases k <;> rfl
    rw [heq]; exact measurePreserving_permAction4_fin3 _
  have h02 : MeasurePreserving (permAction4 (Equiv.swap (0 : Fin 4) 2)) volume volume := by
    have heq : permAction4 (Equiv.swap (0 : Fin 4) 2) = fun p => p ∘ Equiv.swap (0 : Fin 3) 2 := by
      ext p k μ; fin_cases k <;> rfl
    rw [heq]; exact measurePreserving_permAction4_fin3 _
  have h12 : MeasurePreserving (permAction4 (Equiv.swap (1 : Fin 4) 2)) volume volume := by
    have heq : permAction4 (Equiv.swap (1 : Fin 4) 2) = fun p => p ∘ Equiv.swap (1 : Fin 3) 2 := by
      ext p k μ; fin_cases k <;> rfl
    rw [heq]; exact measurePreserving_permAction4_fin3 _
  have h23 := measurePreserving_permAction4_swap23
  have h03 : MeasurePreserving (permAction4 (Equiv.swap (0 : Fin 4) 3)) volume volume := by
    have hsw : Equiv.swap (0 : Fin 4) 3 =
        Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 0 2 := by decide
    rw [hsw]
    have hc : permAction4 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 3 * Equiv.swap 0 2) =
        permAction4 (Equiv.swap 0 2) ∘ permAction4 (Equiv.swap 2 3) ∘ permAction4 (Equiv.swap 0 2) := by
      funext p; rw [permAction4_mul, permAction4_mul]; rfl
    rw [hc]; exact h02.comp (h23.comp h02)
  have h13 : MeasurePreserving (permAction4 (Equiv.swap (1 : Fin 4) 3)) volume volume := by
    have hsw : Equiv.swap (1 : Fin 4) 3 =
        Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by decide
    rw [hsw]
    have hc : permAction4 (Equiv.swap (1 : Fin 4) 2 * Equiv.swap 2 3 * Equiv.swap 1 2) =
        permAction4 (Equiv.swap 1 2) ∘ permAction4 (Equiv.swap 2 3) ∘ permAction4 (Equiv.swap 1 2) := by
      funext p; rw [permAction4_mul, permAction4_mul]; rfl
    rw [hc]; exact h12.comp (h23.comp h12)
  have hid : MeasurePreserving (permAction4 (1 : Equiv.Perm (Fin 4))) volume volume := by
    have : permAction4 (1 : Equiv.Perm (Fin 4)) = id := funext permAction4_one
    rw [this]; exact MeasurePreserving.id _
  fin_cases i <;> fin_cases j
  · rw [Equiv.swap_self]; exact hid
  · exact h01
  · exact h02
  · exact h03
  · rw [Equiv.swap_comm]; exact h01
  · rw [Equiv.swap_self]; exact hid
  · exact h12
  · exact h13
  · rw [Equiv.swap_comm]; exact h02
  · rw [Equiv.swap_comm]; exact h12
  · rw [Equiv.swap_self]; exact hid
  · exact h23
  · rw [Equiv.swap_comm]; exact h03
  · rw [Equiv.swap_comm]; exact h13
  · rw [Equiv.swap_comm]; exact h23
  · rw [Equiv.swap_self]; exact hid

private theorem measurePreserving_permAction4 (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (permAction4 σ) (volume : Measure (Fin 3 → Event)) volume := by
  refine Equiv.Perm.swap_induction_on σ ?_ ?_
  · have : permAction4 (1 : Equiv.Perm (Fin 4)) = id := funext permAction4_one
    rw [this]; exact MeasurePreserving.id _
  · intro τ i j _ ih
    have hc : permAction4 (Equiv.swap i j * τ) = permAction4 τ ∘ permAction4 (Equiv.swap i j) := by
      funext p; exact permAction4_mul _ _ p
    rw [hc]
    exact ih.comp (measurePreserving_permAction4_swap i j)

/-- **Exact Full `S_4` Bosonic Permutation Symmetry (`E3`) of `contactVertex4EucCLM`**. -/
theorem contactVertex4EucCLM_E3 (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) (σ : Equiv.Perm (Fin 4)) (f : Test 4) :
    contactVertex4EucCLM g hg hΛ (schwartzPerm σ f) = contactVertex4EucCLM g hg hΛ f := by
  rw [contactVertex4EucCLM_apply, contactVertex4EucCLM_apply]
  have hwt (p : Fin 3 → Event) :
      contactWeight4Euc g Λ p = contactWeight4Euc g Λ (permAction4 σ p) := by
    unfold contactWeight4Euc
    rw [contactEmbed4_permAction4 σ p]
    exact (Equiv.prod_comp σ fun j => eucRegWeight4D g Λ (contactEmbed4 p j)).symm
  have hpt (p : Fin 3 → Event) :
      ((contactWeight4Euc g Λ p : ℝ) : ℂ) * (𝓕 (schwartzPerm σ f) : Test 4) (contactEmbed4 p) =
      ((contactWeight4Euc g Λ (permAction4 σ p) : ℝ) : ℂ) *
        (𝓕 f : Test 4) (contactEmbed4 (permAction4 σ p)) := by
    rw [fourier_schwartzPerm σ f (contactEmbed4 p), ← contactEmbed4_permAction4 σ p, hwt p]
  simp_rw [hpt]
  let eσ : (Fin 3 → Event) ≃ᵐ (Fin 3 → Event) :=
    { toFun := permAction4 σ
      invFun := permAction4 σ⁻¹
      left_inv := fun p => by rw [← permAction4_mul, mul_inv_cancel, permAction4_one]
      right_inv := fun p => by rw [← permAction4_mul, inv_mul_cancel, permAction4_one]
      measurable_toFun := measurable_permAction4 σ
      measurable_invFun := measurable_permAction4 σ⁻¹ }
  have hmp : MeasurePreserving eσ (volume : Measure (Fin 3 → Event)) volume :=
    measurePreserving_permAction4 σ
  exact hmp.integral_comp' (f := eσ) (fun p =>
    ((contactWeight4Euc g Λ p : ℝ) : ℂ) * (𝓕 f : Test 4) (contactEmbed4 p))

/-- Strict positivity of `contactVertex4EucCLM` on nonnegative Fourier bump tests around `0`. -/
theorem contactVertex4EucCLM_pos_on_bumps (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    let b : Test 1 := mkBumpFourierTest 0 (by norm_num : (0 : ℝ) < 3)
    let f4 : Test 4 := schwartzProdTensor (schwartzProdTensor b b) (schwartzProdTensor b b)
    (contactVertex4EucCLM g hg hΛ f4).im = 0 ∧ 0 < (contactVertex4EucCLM g hg hΛ f4).re := by
  intro b f4
  let f : Fin 4 → Test 1 := fun _ => b
  have hf4 : ∀ x : Points 4, f4 x = Schwinger.prodTensor4 f x := schwartzProdTensor_four f
  have hnn (j : Fin 4) (q : Points 1) : ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re :=
    fourier_mkBumpFourierTest_nonneg 0 (by norm_num) q
  rw [contactVertex4EucCLM_apply]
  have hreal (p : Fin 3 → Event) :
      ((contactWeight4Euc g Λ p : ℝ) : ℂ) * (𝓕 f4 : Test 4) (contactEmbed4 p) =
        ((contactWeight4Euc g Λ p *
          ∏ j : Fin 4, ((𝓕 (f j)) (WithLp.toLp 2 fun _ : Fin 1 => contactEmbed4 p j)).re : ℝ) : ℂ) := by
    rw [fourier_prod_fin f f4 hf4, Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    exact Finset.prod_congr rfl fun j _ => Complex.ext rfl (hnn j _).1
  simp_rw [hreal]
  rw [integral_complex_ofReal]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  set G : (Fin 3 → Event) → ℝ := fun p =>
    contactWeight4Euc g Λ p *
      ∏ j : Fin 4, ((𝓕 (f j)) (WithLp.toLp 2 fun _ : Fin 1 => contactEmbed4 p j)).re
  have hG_nonneg : ∀ p, 0 ≤ G p := fun p =>
    mul_nonneg (contactWeight4Euc_pos g hg Λ p).le (Finset.prod_nonneg fun j _ => (hnn j _).2)
  have hG_int : Integrable G volume := by
    have : (contactVertex4EucMeasure g Λ).HasTemperateGrowth :=
      contactVertex4EucMeasure_hasTemperateGrowth g hg hΛ
    have : IsFiniteMeasure (contactBaseMeasure4Euc g Λ) :=
      contactBaseMeasure4Euc_isFinite g hg hΛ
    have hint1 : Integrable (fun q : Points 4 => (𝓕 f4 : Test 4) q) (contactVertex4EucMeasure g Λ) :=
      SchwartzMap.integrable (𝓕 f4)
    have hint2 : Integrable (fun p : Fin 3 → Event => (𝓕 f4 : Test 4) (contactEmbed4 p))
        (contactBaseMeasure4Euc g Λ) :=
      (integrable_map_measure ((𝓕 f4 : Test 4).continuous.aestronglyMeasurable)
        measurable_contactEmbed4.aemeasurable).mp hint1
    have hint2_re : Integrable (fun p : Fin 3 → Event => ((𝓕 f4 : Test 4) (contactEmbed4 p)).re)
        ((volume : Measure (Fin 3 → Event)).withDensity (ENNReal.ofReal ∘ contactWeight4Euc g Λ)) :=
      Complex.reCLM.integrable_comp hint2
    have h := (integrable_withDensity_iff (μ := (volume : Measure (Fin 3 → Event)))
      (f := ENNReal.ofReal ∘ contactWeight4Euc g Λ)
      (g := fun p => ((𝓕 f4 : Test 4) (contactEmbed4 p)).re)
      (ENNReal.measurable_ofReal.comp (contactWeight4Euc_continuous g hg Λ).measurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hint2_re
    refine h.congr (ae_of_all _ fun p => ?_)
    have hre_p : ((𝓕 f4 : Test 4) (contactEmbed4 p)).re =
        ∏ j : Fin 4, ((𝓕 (f j)) (WithLp.toLp 2 fun _ : Fin 1 => contactEmbed4 p j)).re := by
      have hp := hreal p
      have hre := congrArg Complex.re hp
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.ofReal_re] at hre
      exact mul_left_cancel₀ (contactWeight4Euc_pos g hg Λ p).ne' hre
    change ((𝓕 f4 : Test 4) (contactEmbed4 p)).re * (ENNReal.ofReal (contactWeight4Euc g Λ p)).toReal = G p
    rw [ENNReal.toReal_ofReal (contactWeight4Euc_pos g hg Λ p).le, hre_p, mul_comm]
  let B : Set (Fin 3 → Event) := Set.univ.pi fun _ : Fin 3 => Metric.ball (0 : Event) 1
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_ball
  have hB_pos : 0 < (volume : Measure (Fin 3 → Event)) B := by
    change 0 < (Measure.pi fun _ : Fin 3 => (volume : Measure Event)) B
    rw [Measure.pi_pi, Fin.prod_univ_three]
    have h1 := Metric.measure_ball_pos (volume : Measure Event) (0 : Event) zero_lt_one
    exact ENNReal.mul_pos (ENNReal.mul_pos h1.ne' h1.ne').ne' h1.ne'
  have hB_fin : (volume : Measure (Fin 3 → Event)) B ≠ ⊤ := by
    change (Measure.pi fun _ : Fin 3 => (volume : Measure Event)) B ≠ ⊤
    rw [Measure.pi_pi]
    exact (ENNReal.prod_lt_top fun _ _ => measure_ball_lt_top).ne
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  let c₀ : ℝ := (Real.exp (-(9 / Λ ^ 2)) / (9 + (sigmaCasimirMassGap g) ^ 2)) ^ 4
  have hc₀ : 0 < c₀ := by positivity
  have hG_ge : ∀ p ∈ B, c₀ ≤ G p := by
    intro p hp
    have hpi (i : Fin 3) : ‖p i‖ < 1 := by
      have := hp i (Set.mem_univ i)
      simpa [Metric.mem_ball, dist_eq_norm] using this
    have hnorm (j : Fin 4) : ‖contactEmbed4 p j‖ ≤ 3 := by
      fin_cases j
      · exact (hpi 0).le.trans (by norm_num)
      · exact (hpi 1).le.trans (by norm_num)
      · exact (hpi 2).le.trans (by norm_num)
      · change ‖-(p 0 + p 1 + p 2)‖ ≤ 3
        rw [norm_neg]
        linarith [norm_add_le (p 0 + p 1) (p 2), norm_add_le (p 0) (p 1), hpi 0, hpi 1, hpi 2]
    have hone (j : Fin 4) :
        ((𝓕 (f j)) (WithLp.toLp 2 fun _ : Fin 1 => contactEmbed4 p j)).re = 1 := by
      have hhd : ‖contactEmbed4 p j - 0‖ ≤ 3 := by simpa using hnorm j
      have h1 := fourier_mkBumpFourierTest_one_of_dist 0 (contactEmbed4 p j)
        (by norm_num : (0 : ℝ) < 3) hhd
      change ((𝓕 (mkBumpFourierTest 0 (by norm_num : (0 : ℝ) < 3))) _).re = 1
      rw [h1]; simp
    have hprod1 : ∏ j : Fin 4,
        ((𝓕 (f j)) (WithLp.toLp 2 fun _ : Fin 1 => contactEmbed4 p j)).re = 1 :=
      Finset.prod_eq_one fun j _ => hone j
    change c₀ ≤ contactWeight4Euc g Λ p * _
    rw [hprod1, mul_one]
    unfold contactWeight4Euc c₀
    have hbound (j : Fin 4) :
        Real.exp (-(9 / Λ ^ 2)) / (9 + (sigmaCasimirMassGap g) ^ 2) ≤
          eucRegWeight4D g Λ (contactEmbed4 p j) := by
      have hnsq : ‖contactEmbed4 p j‖ ^ 2 ≤ 9 := by nlinarith [hnorm j, norm_nonneg (contactEmbed4 p j)]
      unfold eucRegWeight4D
      refine div_le_div₀ (Real.exp_pos _).le ?_ (by positivity) (by linarith)
      exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hnsq (sq_nonneg Λ)))
    have hnonneg : 0 ≤ Real.exp (-(9 / Λ ^ 2)) / (9 + (sigmaCasimirMassGap g) ^ 2) := by positivity
    rw [Fin.prod_univ_four]
    have hb0 := hbound 0; have hb1 := hbound 1; have hb2 := hbound 2; have hb3 := hbound 3
    have h01 := mul_le_mul hb0 hb1 hnonneg (le_trans hnonneg hb0)
    have h23 := mul_le_mul hb2 hb3 hnonneg (le_trans hnonneg hb2)
    have h0123 := mul_le_mul h01 h23 (mul_nonneg hnonneg hnonneg)
      (mul_nonneg (le_trans hnonneg hb0) (le_trans hnonneg hb1))
    calc
      (Real.exp (-(9 / Λ ^ 2)) / (9 + (sigmaCasimirMassGap g) ^ 2)) ^ 4
          = (Real.exp (-(9 / Λ ^ 2)) / (9 + (sigmaCasimirMassGap g) ^ 2) *
             (Real.exp (-(9 / Λ ^ 2)) / (9 + (sigmaCasimirMassGap g) ^ 2))) *
            (Real.exp (-(9 / Λ ^ 2)) / (9 + (sigmaCasimirMassGap g) ^ 2) *
             (Real.exp (-(9 / Λ ^ 2)) / (9 + (sigmaCasimirMassGap g) ^ 2))) := by ring
      _ ≤ (eucRegWeight4D g Λ (contactEmbed4 p 0) * eucRegWeight4D g Λ (contactEmbed4 p 1)) *
          (eucRegWeight4D g Λ (contactEmbed4 p 2) * eucRegWeight4D g Λ (contactEmbed4 p 3)) := h0123
      _ = eucRegWeight4D g Λ (contactEmbed4 p 0) * eucRegWeight4D g Λ (contactEmbed4 p 1) *
          eucRegWeight4D g Λ (contactEmbed4 p 2) * eucRegWeight4D g Λ (contactEmbed4 p 3) := by ring
  have hlow : c₀ * (volume : Measure (Fin 3 → Event)).real B ≤ ∫ p, G p ∂volume := by
    calc
      c₀ * (volume : Measure (Fin 3 → Event)).real B
          = ∫ _ in B, c₀ ∂volume := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ p in B, G p ∂volume :=
          setIntegral_mono_on (integrableOn_const hB_fin) hG_int.integrableOn hB_meas hG_ge
      _ ≤ ∫ p, G p ∂volume :=
          setIntegral_le_integral hG_int (ae_of_all _ hG_nonneg)
  have hreal_pos : 0 < (volume : Measure (Fin 3 → Event)).real B :=
    ENNReal.toReal_pos hB_pos.ne' hB_fin
  exact lt_of_lt_of_le (mul_pos hc₀ hreal_pos) hlow

/-- **UV-Regulated 4D Continuum Euclidean Quartic-Dressed Hierarchy (`quarticDressedSchwinger4D`)**:
couples the exact quartic Yang–Mills commutator cumulant `quarticYMUrsell4 lam < 0`
(`SpectralBosonicMeasure.lean`) to the UV-regulated massive 4D `SO(4)`-invariant propagator
`eucRegMeasure4D g Λ` via the local 4D momentum-conserving contact vertex `contactVertex4EucCLM`. -/
def quarticDressedSchwinger4D (g : CartanFamily) (hg : isValidCompactSimple g)
    (lam : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) : Schwinger.Family ℝ :=
  haveI : (eucRegMeasure4D g Λ).HasTemperateGrowth := eucRegMeasure4D_hasTemperateGrowth g hg hΛ
  haveI : IsFiniteMeasure (eucRegMeasure4D g Λ) := eucRegMeasure4D_isFinite g hg hΛ
  addAtFour (wickGaussianFamily (eucRegMeasure4D g Λ))
    (scalarMultilinear4 ((quarticYMUrsell4 lam : ℂ) • contactVertex4EucCLM g hg hΛ))

/-- **Master Theorem for `quarticDressedSchwinger4D` (UV-Regulated 4D Euclidean Quartic Dressing)**:
for EVERY valid compact simple `g`, EVERY quartic coupling `lam > 0`, and EVERY UV cutoff `Λ > 0`:
1. `E0` (normalization & temperedness on `Test n →L[ℂ] ℂ` for ALL `n`),
2. `E1` (full continuous 4D Euclidean `E(4) = ℝ⁴ ⋊ SO(4)` covariance for ALL `n`),
3. `E3` (full `S_n` bosonic permutation symmetry for ALL `n`),
4. Strict 2-point positivity (`∃ f, 0 < (S 2 1 (f* ⊗ f)).re`),
5. Exact connected 4-point Ursell identity `U₄(S^(λ)) = (∏ v_i) · quarticYMUrsell4(lam) · V₄^{Euc}`,
6. **Strict negative same-field quartic cumulant `Re(U₄^(λ)) < 0`** on nonnegative Fourier bump tests
   (`Schwinger.IsInteracting4 ∧ ¬ Schwinger.IsGaussian4`), strictly clearing the free-composite
   `0 ≤ Re(U₄)` barrier! -/
theorem quarticDressedSchwinger4D_master (g : CartanFamily) (hg : isValidCompactSimple g)
    {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 < Λ) :
    let S := quarticDressedSchwinger4D g hg lam hΛ
    Schwinger.E0 S ∧
    Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
    Schwinger.E3 S ∧
    (∃ f : Test 1, 0 < (S 2 (fun _ => 1) (schwartzStarTensor f f)).re) ∧
    (∃ (f : Fin 4 → Test 1) (f4 : Test 4) (f01 f23 f02 f13 f03 f12 : Test 2),
      (∀ (j : Fin 4) (q : Points 1), ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re) ∧
      (∀ x, f4 x = Schwinger.prodTensor4 f x) ∧
      (∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x) ∧
      (∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x) ∧
      (∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x) ∧
      (∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x) ∧
      (∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x) ∧
      (∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) ∧
      (Schwinger.ursell4FromValues
        (S 4 (fun _ => 1) f4)
        (S 2 (fun _ => 1) f01) (S 2 (fun _ => 1) f23)
        (S 2 (fun _ => 1) f02) (S 2 (fun _ => 1) f13)
        (S 2 (fun _ => 1) f03) (S 2 (fun _ => 1) f12)).re < 0) ∧
    Schwinger.IsInteracting4 S ∧
    ¬ Schwinger.IsGaussian4 S := by
  have : (eucRegMeasure4D g Λ).HasTemperateGrowth := eucRegMeasure4D_hasTemperateGrowth g hg hΛ
  have : IsFiniteMeasure (eucRegMeasure4D g Λ) := eucRegMeasure4D_isFinite g hg hΛ
  let μ := eucRegMeasure4D g Λ
  let L4 : Test 4 →L[ℂ] ℂ := (quarticYMUrsell4 lam : ℂ) • contactVertex4EucCLM g hg hΛ
  -- 1. E0
  have hE0 : Schwinger.E0 (quarticDressedSchwinger4D g hg lam hΛ) :=
    wickGaussianFamily_E0 μ
  -- 2. E1
  have hE1 : Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ))
      (quarticDressedSchwinger4D g hg lam hΛ) := by
    refine ⟨inferInstance, fun _ => continuous_const, fun n v R a f => ?_⟩
    refine ⟨schwartzAffinePullback R.val.symm a f,
      fun x => schwartzAffinePullback_apply R.val.symm a f x, ?_⟩
    let iso : Event ≃ₗᵢ[ℝ] Event := so4ToIsometry R
    have hdet : LinearEquiv.det R.val = 1 := R.property.1
    have hadj : ∀ x y : Event, inner ℝ (R.val x) y = inner ℝ x (R.val.symm y) := fun x y => by
      have := iso.inner_map_map x (R.val.symm y)
      simpa [iso, so4ToIsometry] using this
    have h1v : ((1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) R) ∘ v = v := rfl
    rw [h1v]
    have hGauss := wickGaussianFamily_covariant μ R.val R.val.symm
      hdet hadj (eucRegMeasure4D_so4_invariant g hg Λ R) n v a f
    rcases eq_or_ne n 4 with rfl | hn4
    · change wickGaussianFamily μ 4 v (schwartzAffinePullback R.val.symm a f) +
          scalarMultilinear4 L4 v (schwartzAffinePullback R.val.symm a f) =
        wickGaussianFamily μ 4 v f + scalarMultilinear4 L4 v f
      rw [hGauss, scalarMultilinear4_apply, scalarMultilinear4_apply]
      refine congrArg (wickGaussianFamily μ 4 v f + ·) ?_
      change ((∏ i : Fin 4, v i : ℝ) : ℂ) * ((quarticYMUrsell4 lam : ℂ) *
          contactVertex4EucCLM g hg hΛ (schwartzAffinePullback R.val.symm a f)) =
        ((∏ i : Fin 4, v i : ℝ) : ℂ) * ((quarticYMUrsell4 lam : ℂ) * contactVertex4EucCLM g hg hΛ f)
      rw [contactVertex4EucCLM_E1 g hg hΛ R a f]
    · unfold quarticDressedSchwinger4D; rw [addAtFour_of_ne _ _ hn4]; exact hGauss
  -- 3. E3
  have hE3 : Schwinger.E3 (quarticDressedSchwinger4D g hg lam hΛ) := by
    intro n v σ f
    refine ⟨schwartzPerm σ f, fun x => schwartzPerm_apply σ f x, ?_⟩
    have hGauss := wickGaussianFamily_E3 μ (eucRegMeasure4D_neg_invariant g hg Λ) n v σ f
    rcases hGauss with ⟨h, hh, hGeq⟩
    have hfeq : h = schwartzPerm σ f :=
      SchwartzMap.ext fun x => (hh x).trans (schwartzPerm_apply σ f x).symm
    rw [hfeq] at hGeq
    rcases eq_or_ne n 4 with rfl | hn4
    · change wickGaussianFamily μ 4 (v ∘ σ) (schwartzPerm σ f) +
          scalarMultilinear4 L4 (v ∘ σ) (schwartzPerm σ f) =
        wickGaussianFamily μ 4 v f + scalarMultilinear4 L4 v f
      rw [hGeq, scalarMultilinear4_apply, scalarMultilinear4_apply]
      have hv : (∏ i : Fin 4, (v ∘ σ) i) = ∏ i : Fin 4, v i := Equiv.prod_comp σ v
      rw [hv]
      refine congrArg (wickGaussianFamily μ 4 v f + ·) ?_
      change ((∏ i : Fin 4, v i : ℝ) : ℂ) * ((quarticYMUrsell4 lam : ℂ) *
          contactVertex4EucCLM g hg hΛ (schwartzPerm σ f)) =
        ((∏ i : Fin 4, v i : ℝ) : ℂ) * ((quarticYMUrsell4 lam : ℂ) * contactVertex4EucCLM g hg hΛ f)
      rw [contactVertex4EucCLM_E3 g hg hΛ σ f]
    · unfold quarticDressedSchwinger4D; rw [addAtFour_of_ne _ _ hn4]; exact hGeq
  -- 4. 2-point positivity
  have h2pos : ∃ f : Test 1,
      0 < (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) (schwartzStarTensor f f)).re :=
    wickGaussianFamily_nontrivial μ (0 : Event) zero_lt_one
      (eucRegMeasure4D_ball_pos g hg Λ 0 zero_lt_one)
      (measure_lt_top μ _).ne
  -- 5. Strict negative connected quartic cumulant `Re(U₄^(λ)) < 0` on nonnegative Fourier bumps
  let b : Test 1 := mkBumpFourierTest 0 (by norm_num : (0 : ℝ) < 3)
  let fb : Fin 4 → Test 1 := fun _ => b
  let f2 : Test 2 := schwartzProdTensor b b
  let f4 : Test 4 := schwartzProdTensor f2 f2
  have hf4 : ∀ x : Points 4, f4 x = Schwinger.prodTensor4 fb x := schwartzProdTensor_four fb
  have hf2 : ∀ x : Points 2, f2 x = Schwinger.prodTensor2 b b x := schwartzProdTensor_one_one b b
  have hnn (j : Fin 4) (q : Points 1) : ((𝓕 (fb j)) q).im = 0 ∧ 0 ≤ ((𝓕 (fb j)) q).re :=
    fourier_mkBumpFourierTest_nonneg 0 (by norm_num) q
  have h11 : (![(1 : ℝ), (1 : ℝ)] : Fin 2 → ℝ) = fun _ => 1 := by
    ext i; fin_cases i <;> rfl
  have hU_eq := ursell4_addAtFour_of_isGaussian4 (wickGaussianFamily μ)
    (wickGaussianFamily_isGaussian4 μ).1 L4 (fun _ => 1) fb f4 f2 f2 f2 f2 f2 f2
    hf4 hf2 hf2 hf2 hf2 hf2 hf2
  have hV_pos := contactVertex4EucCLM_pos_on_bumps g hg hΛ
  have hQ_neg : quarticYMUrsell4 lam < 0 := (quartic_ym_ursell_cumulant_neg hlam).2.2.2.1
  have hU_re_neg :
      (Schwinger.ursell4FromValues
        (quarticDressedSchwinger4D g hg lam hΛ 4 (fun _ => 1) f4)
        (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
        (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
        (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
        (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
        (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
        (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)).re < 0 := by
    have hU' : Schwinger.ursell4FromValues
          (quarticDressedSchwinger4D g hg lam hΛ 4 (fun _ => 1) f4)
          (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
          (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
          (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
          (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
          (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2)
          (quarticDressedSchwinger4D g hg lam hΛ 2 (fun _ => 1) f2) =
        (quarticYMUrsell4 lam : ℂ) * contactVertex4EucCLM g hg hΛ f4 := by
      rw [← h11]
      have := hU_eq
      simp only [Finset.prod_const_one, Complex.ofReal_one, one_mul] at this
      exact this
    rw [hU', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos hQ_neg hV_pos.2
  have hU_ne : Schwinger.ursell4FromValues
      (quarticDressedSchwinger4D g hg lam hΛ 4 (fun _ => 1) f4)
      (quarticDressedSchwinger4D g hg lam hΛ 2 ![1, 1] f2)
      (quarticDressedSchwinger4D g hg lam hΛ 2 ![1, 1] f2)
      (quarticDressedSchwinger4D g hg lam hΛ 2 ![1, 1] f2)
      (quarticDressedSchwinger4D g hg lam hΛ 2 ![1, 1] f2)
      (quarticDressedSchwinger4D g hg lam hΛ 2 ![1, 1] f2)
      (quarticDressedSchwinger4D g hg lam hΛ 2 ![1, 1] f2) ≠ 0 := by
    rw [h11]; intro h0; rw [h0, Complex.zero_re] at hU_re_neg; linarith
  have hInt : Schwinger.IsInteracting4 (quarticDressedSchwinger4D g hg lam hΛ) :=
    ⟨fun _ => 1, fb, f4, f2, f2, f2, f2, f2, f2, hf4, hf2, hf2, hf2, hf2, hf2, hf2, hU_ne⟩
  exact ⟨hE0, hE1, hE3, h2pos,
    ⟨fb, f4, f2, f2, f2, f2, f2, f2, hnn, hf4, hf2, hf2, hf2, hf2, hf2, hf2, hU_re_neg⟩,
    hInt, Schwinger.not_isGaussian4_of_isInteracting4 hInt⟩

end QuarticDressedEuclidean4D

-- =====================================================================
-- 3.  4D Continuum Minkowski Quartic-Dressed Hierarchy Coupled Directly
--     to `klAFMeasure4D g` (`quarticDressedWightman4D`: `W0–W3`,
--     `WightmanHasMassGap` at `Δ_σ(g)`, & `Re(U₄^(λ)) < 0`)
-- =====================================================================

section QuarticDressedMinkowski4D

/-- Forward-hyperboloid momentum-conserving 4-vertex embedding `A`:
  `(p₀, p₁, k) ↦ (p₀, p₁, k - p₀ - p₁, -k)`.
All three proper partial sums are `p₀`, `p₀ + p₁`, and `k` (all in `futureMass Δ`),
and the total momentum sum is identically `0`. -/
def minkEmbed4A (p : Fin 3 → Event) : Points 4 :=
  WithLp.toLp 2 ![p 0, p 1, p 2 - p 0 - p 1, -(p 2)]

/-- `W3`-reversed partner embedding `B`:
  `(p₀, p₁, k) ↦ (k, p₀ + p₁ - k, -p₁, -p₀)`.
Satisfies `-(minkEmbed4A p ∘ Fin.rev) = minkEmbed4B p`, with proper partial sums `k`, `p₀ + p₁`,
and `p₀` (all in `futureMass Δ`), and total sum `0`. -/
def minkEmbed4B (p : Fin 3 → Event) : Points 4 :=
  WithLp.toLp 2 ![p 2, p 0 + p 1 - p 2, -(p 1), -(p 0)]

theorem continuous_minkEmbed4A : Continuous minkEmbed4A := by
  unfold minkEmbed4A
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact ((continuous_apply 2).sub (continuous_apply 0)).sub (continuous_apply 1)
  · exact (continuous_apply 2).neg

theorem continuous_minkEmbed4B : Continuous minkEmbed4B := by
  unfold minkEmbed4B
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact continuous_apply 2
  · exact ((continuous_apply 0).add (continuous_apply 1)).sub (continuous_apply 2)
  · exact (continuous_apply 1).neg
  · exact (continuous_apply 0).neg

theorem minkEmbed4A_sum_zero (p : Fin 3 → Event) : ∑ j : Fin 4, minkEmbed4A p j = 0 := by
  rw [Fin.sum_univ_four]
  change p 0 + p 1 + (p 2 - p 0 - p 1) + -(p 2) = 0
  abel

theorem minkEmbed4B_sum_zero (p : Fin 3 → Event) : ∑ j : Fin 4, minkEmbed4B p j = 0 := by
  rw [Fin.sum_univ_four]
  change p 2 + (p 0 + p 1 - p 2) + -(p 1) + -(p 0) = 0
  abel

theorem minkEmbed4A_rev_neg (p : Fin 3 → Event) :
    -(pointsPermEquiv Fin.revPerm (minkEmbed4A p)) = minkEmbed4B p := by
  refine PiLp.ext fun j => ?_
  fin_cases j
  · change -(-(p 2)) = p 2; abel
  · change -(p 2 - p 0 - p 1) = p 0 + p 1 - p 2; abel
  · rfl
  · rfl

theorem minkEmbed4B_rev_neg (p : Fin 3 → Event) :
    -(pointsPermEquiv Fin.revPerm (minkEmbed4B p)) = minkEmbed4A p := by
  refine PiLp.ext fun j => ?_
  fin_cases j
  · change -(-(p 0)) = p 0; abel
  · change -(-(p 1)) = p 1; abel
  · change -(p 0 + p 1 - p 2) = p 2 - p 0 - p 1; abel
  · rfl

/-- Pushforward measures `ν₄^A, ν₄^B` of `(klAFMeasure4D g)⊗3` along `minkEmbed4A, minkEmbed4B`. -/
def contactMinkMeasureA (g : CartanFamily) : Measure (Points 4) :=
  Measure.map minkEmbed4A (Measure.pi fun _ : Fin 3 => klAFMeasure4D g)

def contactMinkMeasureB (g : CartanFamily) : Measure (Points 4) :=
  Measure.map minkEmbed4B (Measure.pi fun _ : Fin 3 => klAFMeasure4D g)

private theorem pi_map_hasTemperateGrowth_of_coord_bound {μ : Measure Event}
    [hμ : μ.HasTemperateGrowth] [SigmaFinite μ]
    (E : (Fin 3 → Event) → Points 4) (hEm : Measurable E)
    (hbound : ∀ (p : Fin 3 → Event) (i : Fin 3), ‖p i‖ ≤ ‖E p‖) :
    (Measure.map E (Measure.pi fun _ : Fin 3 => μ)).HasTemperateGrowth := by
  obtain ⟨k, hk⟩ := hμ.exists_integrable
  have hfin : (∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ) < ⊤ := by
    rw [← hasFiniteIntegral_iff_eNorm]; exact hk.hasFiniteIntegral
  refine ⟨⟨3 * k, ?_⟩⟩
  refine ⟨(by fun_prop : Measurable fun q : Points 4 => (1 + ‖q‖) ^ (-((3 * k : ℕ) : ℝ))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_map (by fun_prop) hEm]
  calc
    ∫⁻ p : Fin 3 → Event, ‖(1 + ‖E p‖) ^ (-((3 * k : ℕ) : ℝ))‖ₑ
        ∂Measure.pi (fun _ : Fin 3 => μ)
        ≤ ∫⁻ p : Fin 3 → Event, ∏ i : Fin 3, ‖(1 + ‖p i‖) ^ (-(k : ℝ))‖ₑ
            ∂Measure.pi (fun _ : Fin 3 => μ) := by
          refine lintegral_mono fun p => ?_
          rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)]
          have hprod : (∏ i : Fin 3, ‖(1 + ‖p i‖) ^ (-(k : ℝ))‖ₑ) =
              ENNReal.ofReal (∏ i : Fin 3, (1 + ‖p i‖) ^ (-(k : ℝ))) := by
            rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)]
            exact Finset.prod_congr rfl fun i _ =>
              Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)
          rw [hprod]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : (1 + ‖E p‖) ^ (-((3 * k : ℕ) : ℝ)) =
              ∏ _ : Fin 3, (1 + ‖E p‖) ^ (-(k : ℝ)) := by
            rw [Finset.prod_const, Finset.card_fin,
                ← Real.rpow_natCast ((1 + ‖E p‖) ^ (-(k : ℝ))) 3,
                ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
          rw [h3, Fin.prod_univ_three, Fin.prod_univ_three]
          have hle (i : Fin 3) : (1 + ‖E p‖) ^ (-(k : ℝ)) ≤ (1 + ‖p i‖) ^ (-(k : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hbound p i]) (by simp)
          have hnn0 : 0 ≤ (1 + ‖E p‖) ^ (-(k : ℝ)) := Real.rpow_nonneg (by positivity) _
          have h01 := mul_le_mul (hle 0) (hle 1) hnn0 (le_trans hnn0 (hle 0))
          exact mul_le_mul h01 (hle 2) hnn0 (mul_nonneg (le_trans hnn0 (hle 0)) (le_trans hnn0 (hle 1)))
    _ = (∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ) ^ Fintype.card (Fin 3) :=
          lintegral_pi_fintype_prod (ι := Fin 3) μ
            (fun x => ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ) (by fun_prop)
    _ < ⊤ := ENNReal.pow_lt_top hfin

theorem contactMinkMeasureA_hasTemperateGrowth (g : CartanFamily) (hg : isValidCompactSimple g) :
    (contactMinkMeasureA g).HasTemperateGrowth := by
  have : (klAFMeasure4D g).HasTemperateGrowth := klAFMeasure4D_hasTemperateGrowth g hg
  have : SigmaFinite (klAFMeasure4D g) := klAFMeasure4D_sigmaFinite g hg
  refine pi_map_hasTemperateGrowth_of_coord_bound minkEmbed4A continuous_minkEmbed4A.measurable
    fun p i => ?_
  fin_cases i
  · exact PiLp.norm_apply_le (minkEmbed4A p) 0
  · exact PiLp.norm_apply_le (minkEmbed4A p) 1
  · have h3 := PiLp.norm_apply_le (minkEmbed4A p) 3
    simpa [minkEmbed4A, norm_neg] using h3

theorem contactMinkMeasureB_hasTemperateGrowth (g : CartanFamily) (hg : isValidCompactSimple g) :
    (contactMinkMeasureB g).HasTemperateGrowth := by
  have : (klAFMeasure4D g).HasTemperateGrowth := klAFMeasure4D_hasTemperateGrowth g hg
  have : SigmaFinite (klAFMeasure4D g) := klAFMeasure4D_sigmaFinite g hg
  refine pi_map_hasTemperateGrowth_of_coord_bound minkEmbed4B continuous_minkEmbed4B.measurable
    fun p i => ?_
  fin_cases i
  · have h3 := PiLp.norm_apply_le (minkEmbed4B p) 3
    simpa [minkEmbed4B, norm_neg] using h3
  · have h2 := PiLp.norm_apply_le (minkEmbed4B p) 2
    simpa [minkEmbed4B, norm_neg] using h2
  · exact PiLp.norm_apply_le (minkEmbed4B p) 0

/-- `W3`-Hermitian, `SO⁺(1,3)`-invariant, forward-hyperboloid 4-point contact vertex CLM
`V₄^{Mink} : Test 4 →L[ℂ] ℂ` built directly from `klAFMeasure4D g`. -/
def contactVertex4MinkCLM (g : CartanFamily) (hg : isValidCompactSimple g) : Test 4 →L[ℂ] ℂ :=
  haveI : (contactMinkMeasureA g).HasTemperateGrowth := contactMinkMeasureA_hasTemperateGrowth g hg
  haveI : (contactMinkMeasureB g).HasTemperateGrowth := contactMinkMeasureB_hasTemperateGrowth g hg
  (((SchwartzMap.integralCLM ℂ (contactMinkMeasureA g)) +
    (SchwartzMap.integralCLM ℂ (contactMinkMeasureB g)) : Test 4 →L[ℂ] ℂ)).comp
      (SchwartzMap.fourierTransformCLM ℂ)

theorem contactVertex4MinkCLM_apply (g : CartanFamily) (hg : isValidCompactSimple g) (f : Test 4) :
    contactVertex4MinkCLM g hg f =
      (∫ p : Fin 3 → Event, (𝓕 f : Test 4) (minkEmbed4A p) ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) +
      (∫ p : Fin 3 → Event, (𝓕 f : Test 4) (minkEmbed4B p) ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) := by
  have : (contactMinkMeasureA g).HasTemperateGrowth := contactMinkMeasureA_hasTemperateGrowth g hg
  have : (contactMinkMeasureB g).HasTemperateGrowth := contactMinkMeasureB_hasTemperateGrowth g hg
  unfold contactVertex4MinkCLM
  rw [ContinuousLinearMap.comp_apply, add_apply,
      SchwartzMap.integralCLM_apply, SchwartzMap.integralCLM_apply]
  change (∫ q, (𝓕 f : Test 4) q ∂Measure.map minkEmbed4A _) +
      (∫ q, (𝓕 f : Test 4) q ∂Measure.map minkEmbed4B _) = _
  rw [integral_map continuous_minkEmbed4A.measurable.aemeasurable
        (𝓕 f : Test 4).continuous.aestronglyMeasurable,
      integral_map continuous_minkEmbed4B.measurable.aemeasurable
        (𝓕 f : Test 4).continuous.aestronglyMeasurable]

/-- Exact 4D Poincaré covariance (`W1`) of `contactVertex4MinkCLM`. -/
theorem contactVertex4MinkCLM_W1 (g : CartanFamily) (hg : isValidCompactSimple g)
    (L : Wightman.lorentz) (a : Event) (f : Test 4) :
    contactVertex4MinkCLM g hg (schwartzAffinePullback L.val.symm a f) =
      contactVertex4MinkCLM g hg f := by
  have : SigmaFinite (klAFMeasure4D g) := klAFMeasure4D_sigmaFinite g hg
  rw [contactVertex4MinkCLM_apply, contactVertex4MinkCLM_apply]
  let B : Event ≃ₗ[ℝ] Event := (lorentzConjParity L⁻¹).val
  have hB_mp : MeasurePreserving B (klAFMeasure4D g) (klAFMeasure4D g) :=
    klAFMeasure4D_lorentz_invariant g hg (lorentzConjParity L⁻¹)
  have hdet : LinearEquiv.det L.val = 1 := L.property.1
  have hadj : ∀ x y : Event, inner ℝ (L.val x) y = inner ℝ x (B y) :=
    lorentz_euclidean_adjoint L
  let eB : (Fin 3 → Event) ≃ᵐ (Fin 3 → Event) :=
    MeasurableEquiv.piCongrRight fun _ => B.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp_pi : MeasurePreserving eB
      (Measure.pi fun _ : Fin 3 => klAFMeasure4D g)
      (Measure.pi fun _ : Fin 3 => klAFMeasure4D g) := by
    refine ⟨eB.measurable, ?_⟩
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin 3 => klAFMeasure4D g)
      (f := fun _ : Fin 3 => (B : Event → Event))
      (hμ := fun _ => by rw [hB_mp.map_eq]; infer_instance)
      (fun _ => B.toContinuousLinearEquiv.continuous.measurable.aemeasurable)
    have hcoe : (eB : (Fin 3 → Event) → (Fin 3 → Event)) = fun p i => B (p i) := rfl
    rw [hcoe, h1]; simp [hB_mp.map_eq]
  have hA : (∫ p : Fin 3 → Event,
        (𝓕 (schwartzAffinePullback L.val.symm a f) : Test 4) (minkEmbed4A p)
        ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) =
      ∫ p : Fin 3 → Event, (𝓕 f : Test 4) (minkEmbed4A p)
        ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g) := by
    have hpt (p : Fin 3 → Event) :
        (𝓕 (schwartzAffinePullback L.val.symm a f) : Test 4) (minkEmbed4A p) =
        (𝓕 f : Test 4) (minkEmbed4A (eB p)) := by
      rw [fourier_schwartzAffinePullback L.val B hdet hadj a f (minkEmbed4A p) (minkEmbed4A_sum_zero p)]
      congr 1; refine PiLp.ext fun j => ?_
      fin_cases j
      · rfl
      · rfl
      · change B (p 2 - p 0 - p 1) = B (p 2) - B (p 0) - B (p 1); simp [map_sub]
      · change B (-(p 2)) = -(B (p 2)); simp [map_neg]
    simp_rw [hpt]
    exact hmp_pi.integral_comp' (f := eB) (fun p => (𝓕 f : Test 4) (minkEmbed4A p))
  have hB : (∫ p : Fin 3 → Event,
        (𝓕 (schwartzAffinePullback L.val.symm a f) : Test 4) (minkEmbed4B p)
        ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) =
      ∫ p : Fin 3 → Event, (𝓕 f : Test 4) (minkEmbed4B p)
        ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g) := by
    have hpt (p : Fin 3 → Event) :
        (𝓕 (schwartzAffinePullback L.val.symm a f) : Test 4) (minkEmbed4B p) =
        (𝓕 f : Test 4) (minkEmbed4B (eB p)) := by
      rw [fourier_schwartzAffinePullback L.val B hdet hadj a f (minkEmbed4B p) (minkEmbed4B_sum_zero p)]
      congr 1; refine PiLp.ext fun j => ?_
      fin_cases j
      · rfl
      · change B (p 0 + p 1 - p 2) = B (p 0) + B (p 1) - B (p 2); simp [map_add, map_sub]
      · change B (-(p 1)) = -(B (p 1)); simp [map_neg]
      · change B (-(p 0)) = -(B (p 0)); simp [map_neg]
    simp_rw [hpt]
    exact hmp_pi.integral_comp' (f := eB) (fun p => (𝓕 f : Test 4) (minkEmbed4B p))
  rw [hA, hB]

/-- Exact Hermiticity (`W3`) of `contactVertex4MinkCLM`: reversal swaps `minkEmbed4A ↔ minkEmbed4B`. -/
theorem contactVertex4MinkCLM_W3 (g : CartanFamily) (hg : isValidCompactSimple g) (f : Test 4) :
    contactVertex4MinkCLM g hg (schwartzRevStar f) = star (contactVertex4MinkCLM g hg f) := by
  rw [contactVertex4MinkCLM_apply, contactVertex4MinkCLM_apply, star_add, add_comm]
  have h1 : (∫ p : Fin 3 → Event, (𝓕 (schwartzRevStar f) : Test 4) (minkEmbed4A p)
        ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) =
      star (∫ p : Fin 3 → Event, (𝓕 f : Test 4) (minkEmbed4B p)
        ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) := by
    have hpt (p : Fin 3 → Event) :
        (𝓕 (schwartzRevStar f) : Test 4) (minkEmbed4A p) =
        star ((𝓕 f : Test 4) (minkEmbed4B p)) := by
      rw [fourier_schwartzRevStar f (minkEmbed4A p), minkEmbed4A_rev_neg]
    simp_rw [hpt]
    exact integral_conj
  have h2 : (∫ p : Fin 3 → Event, (𝓕 (schwartzRevStar f) : Test 4) (minkEmbed4B p)
        ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) =
      star (∫ p : Fin 3 → Event, (𝓕 f : Test 4) (minkEmbed4A p)
        ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) := by
    have hpt (p : Fin 3 → Event) :
        (𝓕 (schwartzRevStar f) : Test 4) (minkEmbed4B p) =
        star ((𝓕 f : Test 4) (minkEmbed4A p)) := by
      rw [fourier_schwartzRevStar f (minkEmbed4B p), minkEmbed4B_rev_neg]
    simp_rw [hpt]
    exact integral_conj
  rw [h1, h2]

private theorem minkEmbed4A_gappedMomenta {Δ : ℝ} (hΔ : 0 < Δ) {p : Fin 3 → Event}
    (hp : ∀ i : Fin 3, futureMass Δ (p i)) :
    gappedMomenta Δ (minkEmbed4A p) := by
  refine ⟨minkEmbed4A_sum_zero p, fun r => ?_⟩
  fin_cases r
  · right
    change futureMass Δ (∑ i ∈ Finset.Iic (0 : Fin 4), minkEmbed4A p i)
    have hs : Finset.Iic (0 : Fin 4) = {0} := by decide
    rw [hs, Finset.sum_singleton]; exact hp 0
  · right
    change futureMass Δ (∑ i ∈ Finset.Iic (1 : Fin 4), minkEmbed4A p i)
    have hs : Finset.Iic (1 : Fin 4) = {0, 1} := by decide
    rw [hs, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    exact futureMass_add hΔ (hp 0) (hp 1)
  · right
    change futureMass Δ (∑ i ∈ Finset.Iic (2 : Fin 4), minkEmbed4A p i)
    have hs : Finset.Iic (2 : Fin 4) = {0, 1, 2} := by decide
    rw [hs, Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    have hsum : minkEmbed4A p 0 + (minkEmbed4A p 1 + minkEmbed4A p 2) = p 2 := by
      change p 0 + (p 1 + (p 2 - p 0 - p 1)) = p 2; abel
    rw [hsum]; exact hp 2
  · left
    change (∑ i ∈ Finset.Iic (3 : Fin 4), minkEmbed4A p i) = 0
    have hs : Finset.Iic (3 : Fin 4) = Finset.univ := by decide
    rw [hs]; exact minkEmbed4A_sum_zero p

private theorem minkEmbed4B_gappedMomenta {Δ : ℝ} (hΔ : 0 < Δ) {p : Fin 3 → Event}
    (hp : ∀ i : Fin 3, futureMass Δ (p i)) :
    gappedMomenta Δ (minkEmbed4B p) := by
  refine ⟨minkEmbed4B_sum_zero p, fun r => ?_⟩
  fin_cases r
  · right
    change futureMass Δ (∑ i ∈ Finset.Iic (0 : Fin 4), minkEmbed4B p i)
    have hs : Finset.Iic (0 : Fin 4) = {0} := by decide
    rw [hs, Finset.sum_singleton]; exact hp 2
  · right
    change futureMass Δ (∑ i ∈ Finset.Iic (1 : Fin 4), minkEmbed4B p i)
    have hs : Finset.Iic (1 : Fin 4) = {0, 1} := by decide
    rw [hs, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    have hsum : minkEmbed4B p 0 + minkEmbed4B p 1 = p 0 + p 1 := by
      change p 2 + (p 0 + p 1 - p 2) = p 0 + p 1; abel
    rw [hsum]; exact futureMass_add hΔ (hp 0) (hp 1)
  · right
    change futureMass Δ (∑ i ∈ Finset.Iic (2 : Fin 4), minkEmbed4B p i)
    have hs : Finset.Iic (2 : Fin 4) = {0, 1, 2} := by decide
    rw [hs, Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)]
    have hsum : minkEmbed4B p 0 + (minkEmbed4B p 1 + minkEmbed4B p 2) = p 0 := by
      change p 2 + ((p 0 + p 1 - p 2) + -(p 1)) = p 0; abel
    rw [hsum]; exact hp 0
  · left
    change (∑ i ∈ Finset.Iic (3 : Fin 4), minkEmbed4B p i) = 0
    have hs : Finset.Iic (3 : Fin 4) = Finset.univ := by decide
    rw [hs]; exact minkEmbed4B_sum_zero p

/-- Exact `WightmanHasMassGap` vanishing of `contactVertex4MinkCLM` at `sigmaCasimirMassGap g`. -/
theorem contactVertex4MinkCLM_massGap (g : CartanFamily) (hg : isValidCompactSimple g)
    (f : Test 4)
    (hdisj : Disjoint (tsupport (f : Points 4 → ℂ))
      {q : Points 4 | gappedMomenta (sigmaCasimirMassGap g) q}) :
    contactVertex4MinkCLM g hg (𝓕⁻ f) = 0 := by
  have : SigmaFinite (klAFMeasure4D g) := klAFMeasure4D_sigmaFinite g hg
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  rw [contactVertex4MinkCLM_apply]
  have hsupp := klAFMeasure4D_support_futureMass g hg
  have hae_each (i : Fin 3) :
      ∀ᵐ p : Fin 3 → Event ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g),
        futureMass (sigmaCasimirMassGap g) (p i) := by
    rw [ae_iff]
    have hzero : klAFMeasure4D g {x : Event | ¬ futureMass (sigmaCasimirMassGap g) x} = 0 :=
      ae_iff.mp hsupp
    let s : Fin 3 → Set Event :=
      Function.update (fun _ => Set.univ) i {x : Event | ¬ futureMass (sigmaCasimirMassGap g) x}
    have hsub : {p : Fin 3 → Event | ¬ futureMass (sigmaCasimirMassGap g) (p i)} ⊆ Set.univ.pi s := by
      intro p hp j _
      by_cases hj : j = i
      · subst hj; simpa [s] using hp
      · simp [s, hj]
    have hmeas0 : (Measure.pi fun _ : Fin 3 => klAFMeasure4D g) (Set.univ.pi s) = 0 := by
      rw [Measure.pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simpa [s] using hzero
    exact measure_mono_null hsub hmeas0
  have hae_all : ∀ᵐ p : Fin 3 → Event ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g),
      ∀ i : Fin 3, futureMass (sigmaCasimirMassGap g) (p i) := ae_all_iff.mpr hae_each
  have hA0 : (∫ p : Fin 3 → Event, (𝓕 (𝓕⁻ f) : Test 4) (minkEmbed4A p)
      ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) = 0 := by
    rw [FourierInvPair.fourier_fourierInv_eq f]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_all] with p hp
    have hnot : minkEmbed4A p ∉ tsupport (f : Points 4 → ℂ) :=
      Set.disjoint_right.mp hdisj (minkEmbed4A_gappedMomenta hΔ hp)
    exact image_eq_zero_of_notMem_tsupport hnot
  have hB0 : (∫ p : Fin 3 → Event, (𝓕 (𝓕⁻ f) : Test 4) (minkEmbed4B p)
      ∂Measure.pi (fun _ : Fin 3 => klAFMeasure4D g)) = 0 := by
    rw [FourierInvPair.fourier_fourierInv_eq f]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae_all] with p hp
    have hnot : minkEmbed4B p ∉ tsupport (f : Points 4 → ℂ) :=
      Set.disjoint_right.mp hdisj (minkEmbed4B_gappedMomenta hΔ hp)
    exact image_eq_zero_of_notMem_tsupport hnot
  rw [hA0, hB0, add_zero]

/-- Strict positivity of `contactVertex4MinkCLM` on nonnegative Fourier bumps centered at
`(p₀, p₀, -p₀, -p₀)` where `p₀ = (Δ_σ(g) + 2, 0, 0, 0)` (note BOTH `minkEmbed4A` and
`minkEmbed4B` map `(p₀, p₀, p₀)` to `(p₀, p₀, -p₀, -p₀)`!). -/
theorem contactVertex4MinkCLM_pos_on_bumps (g : CartanFamily) (hg : isValidCompactSimple g) :
    let p₀ : Event := WithLp.toLp 2 ![sigmaCasimirMassGap g + 2, 0, 0, 0]
    let f : Fin 4 → Test 1 :=
      ![mkBumpFourierTest p₀ (by norm_num : (0 : ℝ) < 1),
        mkBumpFourierTest p₀ (by norm_num : (0 : ℝ) < 1),
        mkBumpFourierTest (-p₀) (by norm_num : (0 : ℝ) < 1),
        mkBumpFourierTest (-p₀) (by norm_num : (0 : ℝ) < 1)]
    let f4 : Test 4 := schwartzProdTensor (schwartzProdTensor (f 0) (f 1)) (schwartzProdTensor (f 2) (f 3))
    (contactVertex4MinkCLM g hg f4).im = 0 ∧ 0 < (contactVertex4MinkCLM g hg f4).re := by
  intro p₀ f f4
  have : (klAFMeasure4D g).HasTemperateGrowth := klAFMeasure4D_hasTemperateGrowth g hg
  have : SigmaFinite (klAFMeasure4D g) := klAFMeasure4D_sigmaFinite g hg
  have : (contactMinkMeasureA g).HasTemperateGrowth := contactMinkMeasureA_hasTemperateGrowth g hg
  have : (contactMinkMeasureB g).HasTemperateGrowth := contactMinkMeasureB_hasTemperateGrowth g hg
  have hf4 : ∀ x : Points 4, f4 x = Schwinger.prodTensor4 f x := schwartzProdTensor_four f
  have hnn (j : Fin 4) (q : Points 1) : ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re := by
    fin_cases j <;> exact fourier_mkBumpFourierTest_nonneg _ (by norm_num) q
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hball_sub : Metric.ball p₀ (1 / 4) ⊆ massHyperboloid (sigmaCasimirMassGap g) := by
    intro p hp
    have hd : ‖p - p₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hcoord (i : Fin 4) : |p i - p₀ i| < 1 / 4 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) i) hd
    have h0 : sigmaCasimirMassGap g + 7 / 4 < p 0 := by
      have hc := (abs_lt.mp (hcoord 0)).1
      have hp00 : p₀ 0 = sigmaCasimirMassGap g + 2 := rfl
      linarith
    have h1 : |p 1| < 1 / 4 := by simpa [p₀] using hcoord 1
    have h2 : |p 2| < 1 / 4 := by simpa [p₀] using hcoord 2
    have h3 : |p 3| < 1 / 4 := by simpa [p₀] using hcoord 3
    have hs1 : (p 1) ^ 2 < 1 / 16 := by nlinarith [abs_nonneg (p 1), sq_abs (p 1)]
    have hs2 : (p 2) ^ 2 < 1 / 16 := by nlinarith [abs_nonneg (p 2), sq_abs (p 2)]
    have hs3 : (p 3) ^ 2 < 1 / 16 := by nlinarith [abs_nonneg (p 3), sq_abs (p 3)]
    refine ⟨by linarith, ?_⟩
    unfold Wightman.q Spacetime.minkowskiSq
    nlinarith
  have hball_pos : 0 < klAFMeasure4D g (Metric.ball p₀ (1 / 4)) := by
    have hb0 : 0 < (pureYMBeta0 g : ℝ) := by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
    have he : Real.exp 1 < sigmaCasimirMassGap g := SigmaTower.exp_one_lt_casimir_gap g hg
    unfold klAFMeasure4D
    rw [withDensity_apply _ measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.mpr hball_sub]
    let c₀ : ℝ := ((pureYMBeta0 g : ℝ) / 5040) *
      ((sigmaCasimirMassGap g) ^ 7 / (Real.log (sigmaCasimirMassGap g + 3)) ^ 2)
    have hlog_pos : 0 < Real.log (sigmaCasimirMassGap g + 3) :=
      Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hc₀_pos : 0 < c₀ := by positivity
    have hlow : ENNReal.ofReal c₀ * (volume : Measure Event) (Metric.ball p₀ (1 / 4)) ≤
        ∫⁻ p in Metric.ball p₀ (1 / 4),
          ENNReal.ofReal (SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p))) ∂volume := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball fun p hp => ENNReal.ofReal_le_ofReal ?_
      have hmem := hball_sub hp
      have hsqrt_gt : sigmaCasimirMassGap g < Real.sqrt (Wightman.q p) := by
        rw [← Real.sqrt_sq hΔ.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hmem.2
      have hd : ‖p - p₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      have hp0_lt : p 0 < sigmaCasimirMassGap g + 3 := by
        have hc := (abs_lt.mp (lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) 0) hd)).2
        have hp00 : p₀ 0 = sigmaCasimirMassGap g + 2 := rfl
        linarith
      have hsqrt_lt : Real.sqrt (Wightman.q p) < sigmaCasimirMassGap g + 3 := by
        have hq_le : Wightman.q p ≤ (p 0) ^ 2 := by
          unfold Wightman.q Spacetime.minkowskiSq
          nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
        calc
          Real.sqrt (Wightman.q p) ≤ Real.sqrt ((p 0) ^ 2) := Real.sqrt_le_sqrt hq_le
          _ = p 0 := Real.sqrt_sq hmem.1.le
          _ < sigmaCasimirMassGap g + 3 := hp0_lt
      have hlog_pos_s : 0 < Real.log (Real.sqrt (Wightman.q p)) := by
        have h1 : Real.exp 1 < Real.sqrt (Wightman.q p) := lt_trans he hsqrt_gt
        have h2 := Real.log_lt_log (Real.exp_pos 1) h1
        rw [Real.log_exp] at h2; linarith
      have hlog_le : Real.log (Real.sqrt (Wightman.q p)) ≤ Real.log (sigmaCasimirMassGap g + 3) :=
        Real.log_le_log (lt_trans hΔ hsqrt_gt) hsqrt_lt.le
      unfold SigmaTower.afSpectralDensity
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div₀ (pow_nonneg (lt_trans hΔ hsqrt_gt).le 7)
        (pow_le_pow_left₀ hΔ.le hsqrt_gt.le 7) (sq_pos_of_pos hlog_pos_s)
        (pow_le_pow_left₀ hlog_pos_s.le hlog_le 2)
    have hvpos : 0 < (volume : Measure Event) (Metric.ball p₀ (1 / 4)) :=
      Metric.measure_ball_pos volume p₀ (by norm_num)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne' hvpos.ne') hlow
  have hball_fin : klAFMeasure4D g (Metric.ball p₀ (1 / 4)) ≠ ⊤ :=
    (measure_ball_lt_top_of_hasTemperateGrowth (klAFMeasure4D g) p₀ (by norm_num)).ne
  let μ3 : Measure (Fin 3 → Event) := Measure.pi fun _ : Fin 3 => klAFMeasure4D g
  have hreal_pt (q : Points 4) :
      (𝓕 f4 : Test 4) q =
        ((∏ j : Fin 4, ((𝓕 (f j)) (WithLp.toLp 2 fun _ : Fin 1 => q j)).re : ℝ) : ℂ) := by
    rw [fourier_prod_fin f f4 hf4, Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => Complex.ext rfl (hnn j _).1
  rw [contactVertex4MinkCLM_apply]
  change (∫ p, (𝓕 f4 : Test 4) (minkEmbed4A p) ∂μ3 + ∫ p, (𝓕 f4 : Test 4) (minkEmbed4B p) ∂μ3).im = 0 ∧
    0 < (∫ p, (𝓕 f4 : Test 4) (minkEmbed4A p) ∂μ3 + ∫ p, (𝓕 f4 : Test 4) (minkEmbed4B p) ∂μ3).re
  simp_rw [hreal_pt, integral_complex_ofReal]
  refine ⟨by simp, ?_⟩
  rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  have hB_ge0 : 0 ≤ ∫ p : Fin 3 → Event,
      (∏ j : Fin 4, ((𝓕 (f j)) (WithLp.toLp 2 fun _ : Fin 1 => minkEmbed4B p j)).re) ∂μ3 :=
    integral_nonneg fun p => Finset.prod_nonneg fun j _ => (hnn j _).2
  -- Show the `A` integral is strictly positive on `B = (ball p₀ (1/4))³`!
  set GA : (Fin 3 → Event) → ℝ := fun p =>
    ∏ j : Fin 4, ((𝓕 (f j)) (WithLp.toLp 2 fun _ : Fin 1 => minkEmbed4A p j)).re
  have hGA_int : Integrable GA μ3 := by
    have hint1 : Integrable (fun q : Points 4 => (𝓕 f4 : Test 4) q) (contactMinkMeasureA g) :=
      SchwartzMap.integrable (𝓕 f4)
    have hint2 : Integrable (fun p : Fin 3 → Event => (𝓕 f4 : Test 4) (minkEmbed4A p)) μ3 :=
      (integrable_map_measure (𝓕 f4 : Test 4).continuous.aestronglyMeasurable
        continuous_minkEmbed4A.measurable.aemeasurable).mp hint1
    have hre : GA = fun p => ((𝓕 f4 : Test 4) (minkEmbed4A p)).re := by
      funext p; rw [hreal_pt (minkEmbed4A p), Complex.ofReal_re]
    rw [hre]; exact Complex.reCLM.integrable_comp hint2
  let B : Set (Fin 3 → Event) := Set.univ.pi fun _ : Fin 3 => Metric.ball p₀ (1 / 4)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ => measurableSet_ball
  have hB_pos : 0 < μ3 B := by
    dsimp only [μ3, B]; rw [Measure.pi_pi, Fin.prod_univ_three]
    exact ENNReal.mul_pos (ENNReal.mul_pos hball_pos.ne' hball_pos.ne').ne' hball_pos.ne'
  have hB_fin : μ3 B ≠ ⊤ := by
    dsimp only [μ3, B]; rw [Measure.pi_pi]
    exact (ENNReal.prod_lt_top fun _ _ => lt_top_iff_ne_top.mpr hball_fin).ne
  have hGA_ge1 : ∀ p ∈ B, (1 : ℝ) ≤ GA p := by
    intro p hp
    have hpi (i : Fin 3) : ‖p i - p₀‖ < 1 / 4 := by
      have := hp i (Set.mem_univ i)
      simpa [Metric.mem_ball, dist_eq_norm] using this
    have h0 : ‖minkEmbed4A p 0 - p₀‖ ≤ 1 := by
      change ‖p 0 - p₀‖ ≤ 1; linarith [hpi 0]
    have h1 : ‖minkEmbed4A p 1 - p₀‖ ≤ 1 := by
      change ‖p 1 - p₀‖ ≤ 1; linarith [hpi 1]
    have h2 : ‖minkEmbed4A p 2 - (-p₀)‖ ≤ 1 := by
      change ‖(p 2 - p 0 - p 1) - (-p₀)‖ ≤ 1
      have heq : (p 2 - p 0 - p 1) - (-p₀) = (p 2 - p₀) - (p 0 - p₀) - (p 1 - p₀) := by abel
      rw [heq]
      linarith [norm_sub_le ((p 2 - p₀) - (p 0 - p₀)) (p 1 - p₀),
        norm_sub_le (p 2 - p₀) (p 0 - p₀), hpi 0, hpi 1, hpi 2]
    have h3 : ‖minkEmbed4A p 3 - (-p₀)‖ ≤ 1 := by
      change ‖-(p 2) - (-p₀)‖ ≤ 1
      have heq : -(p 2) - (-p₀) = -(p 2 - p₀) := by abel
      rw [heq, norm_neg]; linarith [hpi 2]
    have hv (j : Fin 4) : ((𝓕 (f j)) (WithLp.toLp 2 fun _ : Fin 1 => minkEmbed4A p j)).re = 1 := by
      fin_cases j
      · change ((𝓕 (mkBumpFourierTest p₀ (by norm_num : (0 : ℝ) < 1)))
          (WithLp.toLp 2 fun _ : Fin 1 => minkEmbed4A p 0)).re = 1
        rw [fourier_mkBumpFourierTest_one_of_dist p₀ _ (by norm_num : (0 : ℝ) < 1) h0]; simp
      · change ((𝓕 (mkBumpFourierTest p₀ (by norm_num : (0 : ℝ) < 1)))
          (WithLp.toLp 2 fun _ : Fin 1 => minkEmbed4A p 1)).re = 1
        rw [fourier_mkBumpFourierTest_one_of_dist p₀ _ (by norm_num : (0 : ℝ) < 1) h1]; simp
      · change ((𝓕 (mkBumpFourierTest (-p₀) (by norm_num : (0 : ℝ) < 1)))
          (WithLp.toLp 2 fun _ : Fin 1 => minkEmbed4A p 2)).re = 1
        rw [fourier_mkBumpFourierTest_one_of_dist (-p₀) _ (by norm_num : (0 : ℝ) < 1) h2]; simp
      · change ((𝓕 (mkBumpFourierTest (-p₀) (by norm_num : (0 : ℝ) < 1)))
          (WithLp.toLp 2 fun _ : Fin 1 => minkEmbed4A p 3)).re = 1
        rw [fourier_mkBumpFourierTest_one_of_dist (-p₀) _ (by norm_num : (0 : ℝ) < 1) h3]; simp
    have hprod : GA p = 1 := Finset.prod_eq_one fun j _ => hv j
    linarith
  have hA_pos : 0 < ∫ p, GA p ∂μ3 := by
    have hlow : (1 : ℝ) * μ3.real B ≤ ∫ p, GA p ∂μ3 := by
      calc
        (1 : ℝ) * μ3.real B = ∫ _ in B, (1 : ℝ) ∂μ3 := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ p in B, GA p ∂μ3 :=
            setIntegral_mono_on (integrableOn_const hB_fin) hGA_int.integrableOn hB_meas hGA_ge1
        _ ≤ ∫ p, GA p ∂μ3 :=
            setIntegral_le_integral hGA_int (ae_of_all _ fun p => Finset.prod_nonneg fun j _ => (hnn j _).2)
    have hreal_pos : 0 < μ3.real B := ENNReal.toReal_pos hB_pos.ne' hB_fin
    linarith
  linarith

/-- **4D Continuum Minkowski Quartic-Dressed Hierarchy (`quarticDressedWightman4D`)**:
couples `klAFGaussianWightman g hg` directly to the negative non-abelian quartic cumulant
`quarticYMUrsell4 lam < 0` via the Lorentz-invariant, `W3`-Hermitian, forward-hyperboloid
contact vertex `contactVertex4MinkCLM g hg`. -/
def quarticDressedWightman4D (g : CartanFamily) (hg : isValidCompactSimple g) (lam : ℝ) :
    Wightman.Family ℝ :=
  addAtFour (klAFGaussianWightman g hg)
    (scalarMultilinear4 ((quarticYMUrsell4 lam : ℂ) • contactVertex4MinkCLM g hg))

/-- **Master Theorem for `quarticDressedWightman4D` (4D Minkowski AF Quartic Dressing)**:
for EVERY valid compact simple `g` and EVERY quartic coupling `lam > 0`,
`W := quarticDressedWightman4D g hg lam` satisfies unconditionally:
1. `W0` (normalization & temperedness on `Test n →L[ℂ] ℂ` for ALL `n`),
2. `W1` (full 4D Poincaré covariance `ℝ⁴ ⋊ SO⁺(1,3)` for ALL `n`),
3. **`W2` AND `WightmanHasMassGap` at `sigmaCasimirMassGap g`** for ALL `n`,
4. `W3` (exact Hermiticity for ALL `n`),
5. Strict 2-point positivity (`∃ f, 0 < (W 2 1 (f* ⊗ f)).re`),
6. **Strict negative same-field quartic cumulant `Re(U₄^(λ)) < 0`** on nonnegative Fourier bump tests
   (`Schwinger.IsInteracting4 ∧ ¬ Schwinger.IsGaussian4`), strictly clearing
   `compositeSqWightman_obstructs_negative_quartic`! -/
theorem quarticDressedWightman4D_master (g : CartanFamily) (hg : isValidCompactSimple g)
    {lam : ℝ} (hlam : 0 < lam) :
    let W := quarticDressedWightman4D g hg lam
    Wightman.W0 W ∧
    Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W ∧
    Wightman.W2 W ∧
    WightmanHasMassGap W (sigmaCasimirMassGap g) ∧
    Wightman.W3 W ∧
    (∃ f : Test 1, 0 < (W 2 (fun _ => 1) (schwartzStarTensor f f)).re) ∧
    (∃ (f : Fin 4 → Test 1) (f4 : Test 4) (f01 f23 f02 f13 f03 f12 : Test 2),
      (∀ (j : Fin 4) (q : Points 1), ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re) ∧
      (∀ x, f4 x = Schwinger.prodTensor4 f x) ∧
      (∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x) ∧
      (∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x) ∧
      (∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x) ∧
      (∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x) ∧
      (∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x) ∧
      (∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) ∧
      (Schwinger.ursell4FromValues
        (W 4 (fun _ => 1) f4)
        (W 2 (fun _ => 1) f01) (W 2 (fun _ => 1) f23)
        (W 2 (fun _ => 1) f02) (W 2 (fun _ => 1) f13)
        (W 2 (fun _ => 1) f03) (W 2 (fun _ => 1) f12)).re < 0) ∧
    Schwinger.IsInteracting4 W ∧
    ¬ Schwinger.IsGaussian4 W := by
  have hBase := klAFGaussianWightman_benchmark g hg
  let L4 : Test 4 →L[ℂ] ℂ := (quarticYMUrsell4 lam : ℂ) • contactVertex4MinkCLM g hg
  -- 1. W0
  have hW0 : Wightman.W0 (quarticDressedWightman4D g hg lam) := hBase.1
  -- 2. W1
  have hW1 : Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ))
      (quarticDressedWightman4D g hg lam) := by
    refine ⟨inferInstance, fun _ => continuous_const, fun n v L a f => ?_⟩
    refine ⟨schwartzAffinePullback L.val.symm a f,
      fun x => schwartzAffinePullback_apply L.val.symm a f x, ?_⟩
    have h1v : ((1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) L) ∘ v = v := rfl
    rw [h1v]
    rcases hBase.2.1.2.2 n v L a f with ⟨h, hh, hBeq⟩
    have hfeq : h = schwartzAffinePullback L.val.symm a f :=
      SchwartzMap.ext fun x => (hh x).trans (schwartzAffinePullback_apply L.val.symm a f x).symm
    rw [hfeq, h1v] at hBeq
    rcases eq_or_ne n 4 with rfl | hn4
    · change klAFGaussianWightman g hg 4 v (schwartzAffinePullback L.val.symm a f) +
          scalarMultilinear4 L4 v (schwartzAffinePullback L.val.symm a f) =
        klAFGaussianWightman g hg 4 v f + scalarMultilinear4 L4 v f
      rw [hBeq, scalarMultilinear4_apply, scalarMultilinear4_apply]
      refine congrArg (klAFGaussianWightman g hg 4 v f + ·) ?_
      change ((∏ i : Fin 4, v i : ℝ) : ℂ) * ((quarticYMUrsell4 lam : ℂ) *
          contactVertex4MinkCLM g hg (schwartzAffinePullback L.val.symm a f)) =
        ((∏ i : Fin 4, v i : ℝ) : ℂ) * ((quarticYMUrsell4 lam : ℂ) * contactVertex4MinkCLM g hg f)
      rw [contactVertex4MinkCLM_W1 g hg L a f]
    · unfold quarticDressedWightman4D; rw [addAtFour_of_ne _ _ hn4]; exact hBeq
  -- 3. WightmanHasMassGap & W2
  have hGap : WightmanHasMassGap (quarticDressedWightman4D g hg lam) (sigmaCasimirMassGap g) := by
    refine ⟨sigmaCasimirMassGap_pos g hg, fun n v f hdisj => ?_⟩
    have hBase0 := hBase.2.2.2.1.2 n v f hdisj
    rcases eq_or_ne n 4 with rfl | hn4
    · change klAFGaussianWightman g hg 4 v (𝓕⁻ f) + scalarMultilinear4 L4 v (𝓕⁻ f) = 0
      rw [hBase0, zero_add, scalarMultilinear4_apply]
      change ((∏ i : Fin 4, v i : ℝ) : ℂ) *
        ((quarticYMUrsell4 lam : ℂ) * contactVertex4MinkCLM g hg (𝓕⁻ f)) = 0
      rw [contactVertex4MinkCLM_massGap g hg f hdisj, mul_zero, mul_zero]
    · unfold quarticDressedWightman4D; rw [addAtFour_of_ne _ _ hn4]; exact hBase0
  -- 4. W3
  have hW3 : Wightman.W3 (quarticDressedWightman4D g hg lam) := by
    intro n v f
    refine ⟨schwartzRevStar f, fun x => schwartzRevStar_apply f x, ?_⟩
    rcases hBase.2.2.2.2.1 n v f with ⟨h, hh, hBeq⟩
    have hfeq : h = schwartzRevStar f :=
      SchwartzMap.ext fun x => (hh x).trans (schwartzRevStar_apply f x).symm
    rw [hfeq] at hBeq
    rcases eq_or_ne n 4 with rfl | hn4
    · change klAFGaussianWightman g hg 4 (v ∘ Fin.rev) (schwartzRevStar f) +
          scalarMultilinear4 L4 (v ∘ Fin.rev) (schwartzRevStar f) =
        star (klAFGaussianWightman g hg 4 v f + scalarMultilinear4 L4 v f)
      rw [star_add, hBeq, scalarMultilinear4_apply, scalarMultilinear4_apply]
      refine congrArg (star (klAFGaussianWightman g hg 4 v f) + ·) ?_
      have hrev : (∏ i : Fin 4, (v ∘ Fin.rev) i) = ∏ i : Fin 4, v i :=
        Equiv.prod_comp Fin.revPerm v
      rw [hrev]
      change ((∏ i : Fin 4, v i : ℝ) : ℂ) * ((quarticYMUrsell4 lam : ℂ) *
          contactVertex4MinkCLM g hg (schwartzRevStar f)) =
        star (((∏ i : Fin 4, v i : ℝ) : ℂ) * ((quarticYMUrsell4 lam : ℂ) *
          contactVertex4MinkCLM g hg f))
      rw [contactVertex4MinkCLM_W3 g hg f, star_mul', star_mul',
          Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    · unfold quarticDressedWightman4D; rw [addAtFour_of_ne _ _ hn4]; exact hBeq
  -- 5. 2-point positivity
  have h2pos : ∃ f : Test 1,
      0 < (quarticDressedWightman4D g hg lam 2 (fun _ => 1) (schwartzStarTensor f f)).re :=
    hBase.2.2.2.2.2.1
  -- 6. Strict negative same-field quartic cumulant `Re(U₄^(λ)) < 0` on nonnegative Fourier bumps
  let p₀ : Event := WithLp.toLp 2 ![sigmaCasimirMassGap g + 2, 0, 0, 0]
  let fb : Fin 4 → Test 1 :=
    ![mkBumpFourierTest p₀ (by norm_num : (0 : ℝ) < 1),
      mkBumpFourierTest p₀ (by norm_num : (0 : ℝ) < 1),
      mkBumpFourierTest (-p₀) (by norm_num : (0 : ℝ) < 1),
      mkBumpFourierTest (-p₀) (by norm_num : (0 : ℝ) < 1)]
  let f01 : Test 2 := schwartzProdTensor (fb 0) (fb 1)
  let f23 : Test 2 := schwartzProdTensor (fb 2) (fb 3)
  let f02 : Test 2 := schwartzProdTensor (fb 0) (fb 2)
  let f13 : Test 2 := schwartzProdTensor (fb 1) (fb 3)
  let f03 : Test 2 := schwartzProdTensor (fb 0) (fb 3)
  let f12 : Test 2 := schwartzProdTensor (fb 1) (fb 2)
  let f4 : Test 4 := schwartzProdTensor f01 f23
  have hf4 : ∀ x : Points 4, f4 x = Schwinger.prodTensor4 fb x := schwartzProdTensor_four fb
  have hnn (j : Fin 4) (q : Points 1) : ((𝓕 (fb j)) q).im = 0 ∧ 0 ≤ ((𝓕 (fb j)) q).re := by
    fin_cases j <;> exact fourier_mkBumpFourierTest_nonneg _ (by norm_num) q
  have h11 : (![(1 : ℝ), (1 : ℝ)] : Fin 2 → ℝ) = fun _ => 1 := by
    ext i; fin_cases i <;> rfl
  have hU_eq := ursell4_addAtFour_of_isGaussian4 (klAFGaussianWightman g hg) hBase.2.2.2.2.2.2.1
    L4 (fun _ => 1) fb f4 f01 f23 f02 f13 f03 f12
    hf4 (schwartzProdTensor_one_one _ _) (schwartzProdTensor_one_one _ _)
    (schwartzProdTensor_one_one _ _) (schwartzProdTensor_one_one _ _)
    (schwartzProdTensor_one_one _ _) (schwartzProdTensor_one_one _ _)
  have hV_pos := contactVertex4MinkCLM_pos_on_bumps g hg
  have hQ_neg : quarticYMUrsell4 lam < 0 := (quartic_ym_ursell_cumulant_neg hlam).2.2.2.1
  have hU_re_neg :
      (Schwinger.ursell4FromValues
        (quarticDressedWightman4D g hg lam 4 (fun _ => 1) f4)
        (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f01)
        (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f23)
        (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f02)
        (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f13)
        (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f03)
        (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f12)).re < 0 := by
    have hU' : Schwinger.ursell4FromValues
          (quarticDressedWightman4D g hg lam 4 (fun _ => 1) f4)
          (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f01)
          (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f23)
          (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f02)
          (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f13)
          (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f03)
          (quarticDressedWightman4D g hg lam 2 (fun _ => 1) f12) =
        (quarticYMUrsell4 lam : ℂ) * contactVertex4MinkCLM g hg f4 := by
      rw [← h11]
      have := hU_eq
      simp only [Finset.prod_const_one, Complex.ofReal_one, one_mul] at this
      exact this
    rw [hU', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_neg_of_pos hQ_neg hV_pos.2
  have hU_ne : Schwinger.ursell4FromValues
      (quarticDressedWightman4D g hg lam 4 (fun _ => 1) f4)
      (quarticDressedWightman4D g hg lam 2 ![1, 1] f01)
      (quarticDressedWightman4D g hg lam 2 ![1, 1] f23)
      (quarticDressedWightman4D g hg lam 2 ![1, 1] f02)
      (quarticDressedWightman4D g hg lam 2 ![1, 1] f13)
      (quarticDressedWightman4D g hg lam 2 ![1, 1] f03)
      (quarticDressedWightman4D g hg lam 2 ![1, 1] f12) ≠ 0 := by
    rw [h11]; intro h0; rw [h0, Complex.zero_re] at hU_re_neg; linarith
  have hInt : Schwinger.IsInteracting4 (quarticDressedWightman4D g hg lam) :=
    ⟨fun _ => 1, fb, f4, f01, f23, f02, f13, f03, f12, hf4,
      schwartzProdTensor_one_one _ _, schwartzProdTensor_one_one _ _,
      schwartzProdTensor_one_one _ _, schwartzProdTensor_one_one _ _,
      schwartzProdTensor_one_one _ _, schwartzProdTensor_one_one _ _, hU_ne⟩
  exact ⟨hW0, hW1, hGap.toW2, hGap, hW3, h2pos,
    ⟨fb, f4, f01, f23, f02, f13, f03, f12, hnn, hf4,
      schwartzProdTensor_one_one _ _, schwartzProdTensor_one_one _ _,
      schwartzProdTensor_one_one _ _, schwartzProdTensor_one_one _ _,
      schwartzProdTensor_one_one _ _, schwartzProdTensor_one_one _ _, hU_re_neg⟩,
    hInt, Schwinger.not_isGaussian4_of_isInteracting4 hInt⟩

end QuarticDressedMinkowski4D

-- =====================================================================
-- 4.  Exact Non-Perturbative Frontier Bridge & Master Unification
--     (`QuarticDressedFrontierExtension`, `UnifiedSigmaYMArchitecture`,
--      `yang_mills_master_closure`)
-- =====================================================================

section MasterUnification

/-- **Exact Isolation of Remaining Non-Perturbative Estimates (`QuarticDressedFrontierExtension`)**:
given a UV-cutoff removal sequence `(lam_m, Λ_m)` of `quarticDressedSchwinger4D` functionals
(which ALREADY unconditionally satisfy `E0`, continuous 4D `E1`, `E3`, and `Re(U₄^(λ_m)) < 0` at
every finite cutoff `Λ_m > 0`), isolates the EXACT non-perturbative estimates required to cross
into `TrueYMContinuumClayFrontier` as the UV regulator is removed:
1. Pointwise convergence `S_m → S` (automatically inheriting `E0, E1, E3` via `ofTopDownSpectralLimit`!),
2. Uniform `E0'` factorial growth bound (`Schwinger.E0Prime S`),
3. Asymptotic all-`n` mixed-degree reflection positivity (`ε_m → 0`) and spatial clustering `E4`,
4. Full Minkowski Wightman axioms `W0–W6` with `WightmanHasMassGap W Δ` and Hamiltonian gap `Δ > 0`,
5. Persistence of the strictly negative connected quartic cumulant (`Re(U₄) < 0` on `W` and
   `IsInteracting4 S`) in the UV-removed limit! -/
structure QuarticDressedFrontierExtension (g : CartanFamily) (hg : isValidCompactSimple g) where
  lam : ℕ → ℝ
  Λ : ℕ → ℝ
  hlam : ∀ m, 0 < lam m
  hΛ : ∀ m, 0 < Λ m
  S : Schwinger.Family ℝ
  hlim : ∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
    Tendsto (fun m => quarticDressedSchwinger4D g hg (lam m) (hΛ m) n v f) atTop (nhds (S n v f))
  /-- Remaining Non-Perturbative Estimate 1: Uniform OS II factorial UV growth bound `E0'`. -/
  nonpert_E0Prime : Schwinger.E0Prime S
  /-- Remaining Non-Perturbative Estimate 2: Asymptotic all-`n` reflection positivity as `Λ_m → ∞`. -/
  nonpert_asymptotic_E2 :
    ∀ (r : ℕ) (n : Fin r → ℕ) (v : (i : Fin r) → Fin (n i) → ℝ)
      (f : (i : Fin r) → Test (n i)),
      (∀ i, Schwinger.posTimeSupport (f i)) →
      ∃ (k : (i j : Fin r) → Test (n i + n j)) (ε : ℕ → ℝ),
        (∀ i j x, k i j x = Schwinger.thetaStarTensor (f i) (f j) x) ∧
        Tendsto ε atTop (nhds 0) ∧
        ∀ m,
          let z := ∑ i, ∑ j,
            quarticDressedSchwinger4D g hg (lam m) (hΛ m) (n i + n j)
              (Fin.append (v i ∘ Fin.rev) (v j)) (k i j)
          |z.im| ≤ ε m ∧ -ε m ≤ z.re
  /-- Remaining Non-Perturbative Estimate 3: Spatial clustering `E4` & persistent `IsInteracting4 S`. -/
  nonpert_E4 : Schwinger.E4 S
  nonpert_S_interacting : Schwinger.IsInteracting4 S
  /-- Remaining Non-Perturbative Estimate 4: Full Minkowski Wightman reconstruction & negative `U₄` persistence. -/
  W : Wightman.Family ℝ
  nonpert_wightman : Wightman.Satisfies (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W
  Δ : ℝ
  nonpert_mass_gap : WightmanHasMassGap W Δ
  nonpert_ym_gap : WightmanYangMillsMassGap g
  nonpert_gap_eq : nonpert_ym_gap.massGap = Δ
  nonpert_negative_quartic :
    ∃ (v₀ : ℝ) (f : Fin 4 → Test 1) (f4 : Test 4) (f01 f23 f02 f13 f03 f12 : Test 2),
      (∀ (j : Fin 4) (q : Points 1), ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re) ∧
      (∀ x, f4 x = Schwinger.prodTensor4 f x) ∧
      (∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x) ∧
      (∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x) ∧
      (∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x) ∧
      (∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x) ∧
      (∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x) ∧
      (∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) ∧
      (Schwinger.ursell4FromValues
        (W 4 (fun _ => v₀) f4)
        (W 2 (fun _ => v₀) f01) (W 2 (fun _ => v₀) f23)
        (W 2 (fun _ => v₀) f02) (W 2 (fun _ => v₀) f13)
        (W 2 (fun _ => v₀) f03) (W 2 (fun _ => v₀) f12)).re < 0

/-- **Unconditional Promotion of `QuarticDressedFrontierExtension` into `TrueYMContinuumClayFrontier`**:
automatically feeds the proved `E0`, continuous `E1`, and `E3` of `quarticDressedSchwinger4D`
through `ContinuumClayFrontier.ofTopDownSpectralLimit` into `TrueYMContinuumClayFrontier`. -/
def QuarticDressedFrontierExtension.toTrueYMFrontier {g : CartanFamily}
    {hg : isValidCompactSimple g} (E : QuarticDressedFrontierExtension g hg) :
    TrueYMContinuumClayFrontier g ℝ
      (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) :=
  let base := ContinuumClayFrontier.ofTopDownSpectralLimit hg
    (fun m => quarticDressedSchwinger4D g hg (E.lam m) (E.hΛ m)) E.S E.hlim
    (fun m => (quarticDressedSchwinger4D_master g hg (E.hlam m) (E.hΛ m)).1)
    (fun m => (quarticDressedSchwinger4D_master g hg (E.hlam m) (E.hΛ m)).2.1)
    (fun m => (quarticDressedSchwinger4D_master g hg (E.hlam m) (E.hΛ m)).2.2.1)
    E.nonpert_asymptotic_E2 E.nonpert_E0Prime E.nonpert_E4 E.nonpert_S_interacting
    E.W E.nonpert_wightman E.nonpert_mass_gap E.nonpert_ym_gap E.nonpert_gap_eq
  { toContinuumClayFrontier := base
    negative_quartic_witness := E.nonpert_negative_quartic }

/-- **Master Unification Structure (`UnifiedSigmaYMArchitecture g`)**:
collects EVERY proved unconditional pillar of the 4D continuum & lattice Yang–Mills architecture
alongside the exact `TrueYMContinuumClayFrontier → WightmanReconstruction` closure and trichotomy
separation theorems. -/
structure UnifiedSigmaYMArchitecture (g : CartanFamily) (hg : isValidCompactSimple g) : Prop where
  /-- **(a)** Classical 4D continuum non-abelian `SU(N)` Yang–Mills differential geometry:
  antisymmetry, gauge covariance `F_{μν}(A^g) = g F_{μν}(A) g⁻¹`, action density gauge
  invariance `Tr(F_{μν}(A^g)²) = Tr(F_{μν}(A)²)`, and non-abelian Bianchi identity. -/
  classical_ym_geometry :
    (∀ {M : ℕ} (A : Conn4D M) (μ ν : Fin 4) (x : Event),
      ymCurvature A μ ν x = -ymCurvature A ν μ x) ∧
    (∀ {M : ℕ} (gMap gInv : Event → Matrix (Fin M) (Fin M) ℂ),
      MatrixContDiff2 gMap → (∀ x, MatrixDiffAt gInv x) →
      (∀ x, gInv x * gMap x = 1) → (∀ x, gMap x * gInv x = 1) →
      ∀ (A : Conn4D M), (∀ μ x, MatrixDiffAt (A μ) x) →
      ∀ (μ ν : Fin 4) (x : Event),
        ymCurvature (gaugeTransformConn gMap gInv A) μ ν x =
          gMap x * ymCurvature A μ ν x * gInv x ∧
        Matrix.trace (ymCurvature (gaugeTransformConn gMap gInv A) μ ν x *
          ymCurvature (gaugeTransformConn gMap gInv A) μ ν x) =
        Matrix.trace (ymCurvature A μ ν x * ymCurvature A μ ν x)) ∧
    (∀ {M : ℕ} (A : Conn4D M), (∀ μ, MatrixContDiff2 (A μ)) →
      ∀ (lam μ ν : Fin 4) (x : Event),
        covDeriv A lam (ymCurvature A μ ν) x +
        covDeriv A μ (ymCurvature A ν lam) x +
        covDeriv A ν (ymCurvature A lam μ) x = 0)
  /-- **(b)** 4D Minkowski asymptotically-free Källén–Lehmann Gaussian benchmark:
  `W0–W3`, `WightmanHasMassGap` at `Δ_σ(g)`, strict 2-pt positivity, and `IsGaussian4` (`U₄ = 0`). -/
  kl_af_gaussian_benchmark :
    let W := klAFGaussianWightman g hg
    Wightman.W0 W ∧
    Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W ∧
    Wightman.W2 W ∧
    WightmanHasMassGap W (sigmaCasimirMassGap g) ∧
    Wightman.W3 W ∧
    (∃ f : Test 1, 0 < (W 2 (fun _ => 1) (schwartzStarTensor f f)).re) ∧
    Schwinger.IsGaussian4 W ∧
    ¬ Schwinger.IsInteracting4 W
  /-- **(c)** 4D continuum composite Wick-square `:φ²:` benchmark:
  `W0–W3`, `WightmanHasMassGap` at `2 Δ_σ(g)`, `W 1 = 0`, strict 2-pt positivity, and
  `IsInteracting4` (`Re(U₄) > 0`, `¬ IsGaussian4`). -/
  composite_wick_square_benchmark :
    let W := compositeSqWightman g hg
    Wightman.W0 W ∧
    Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W ∧
    Wightman.W2 W ∧
    WightmanHasMassGap W (2 * sigmaCasimirMassGap g) ∧
    Wightman.W3 W ∧
    (∀ v f, W 1 v f = 0) ∧
    (∃ f : Test 1, 0 < (W 2 (fun _ => 1) (schwartzStarTensor f f)).re) ∧
    Schwinger.IsInteracting4 W ∧
    ¬ Schwinger.IsGaussian4 W
  /-- **(d)** Both negative obstruction theorems: no Gaussian hierarchy in `ContinuumClayFrontier`,
  `0 ≤ Re(U₄)` for `compositeSqWightman` at every scalar label `v₀ : ℝ`, and `F.W ≠ compositeSqWightman`
  for every scalar `TrueYMContinuumClayFrontier`. -/
  negative_obstructions :
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
      (F : ContinuumClayFrontier g V R_rep L_rep), ¬ Schwinger.IsGaussian4 F.S) ∧
    (∀ (v₀ : ℝ) (f : Fin 4 → Test 1) (f4 : Test 4) (f01 f23 f02 f13 f03 f12 : Test 2),
      (∀ x, f4 x = Schwinger.prodTensor4 f x) →
      (∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x) →
      (∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x) →
      (∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x) →
      (∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x) →
      (∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x) →
      (∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) →
      (∀ (j : Fin 4) (q : Points 1), ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re) →
      0 ≤ (Schwinger.ursell4FromValues
        (compositeSqWightman g hg 4 (fun _ => v₀) f4)
        (compositeSqWightman g hg 2 (fun _ => v₀) f01) (compositeSqWightman g hg 2 (fun _ => v₀) f23)
        (compositeSqWightman g hg 2 (fun _ => v₀) f02) (compositeSqWightman g hg 2 (fun _ => v₀) f13)
        (compositeSqWightman g hg 2 (fun _ => v₀) f03) (compositeSqWightman g hg 2 (fun _ => v₀) f12)).re) ∧
    (∀ (F : TrueYMContinuumClayFrontier g ℝ
      (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ))),
      F.W ≠ compositeSqWightman g hg)
  /-- **(e)** Genuine 4D non-abelian `SU(2)` Wilson lattice witness: exact `U₄(0) = -1/16 < 0`,
  open interacting interval `|β| < β₀` with `Re(U₄(β)) < 0 ∧ U₄(β) ≠ 0`, and unbroken 4D `ℤ_N`
  Polyakov confinement at all couplings. -/
  lattice_su2_nongaussian_witness :
    (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (x : Site4D L) {μ ν : Fin 4}, μ ≠ ν →
      NonAbelian4D.plaqUrsell4 L x μ ν 0 = ((-(1 / 16 : ℝ) : ℝ) : ℂ) ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, |β| < β₀ →
        (NonAbelian4D.plaqUrsell4 L x μ ν β).re < 0 ∧ NonAbelian4D.plaqUrsell4 L x μ ν β ≠ 0) ∧
    (∀ (L N : ℕ) [NeZero L] [NeZero N], 2 ≤ N → ∀ (β : ℝ) (xSp : Fin 3 → ZMod L),
      ymExpectation4D L (specialUnitaryGaugeGroupData N) β
        (NonAbelian4D.polyakovLoop4D L N xSp) = 0)
  /-- **(f)** Quartic non-abelian dressed 4D continuum hierarchies clearing `Re(U₄) ≥ 0`:
  both UV-regulated Euclidean (`E0, E1, E3, Re(U₄) < 0`) and AF Minkowski (`W0–W3, WightmanHasMassGap
  at Δ_σ(g), Re(U₄) < 0`) for every quartic coupling `lam > 0` and UV cutoff `Λ > 0`. -/
  quartic_dressed_continuum_4d :
    (∀ {lam Λ : ℝ}, 0 < lam → (hΛ : 0 < Λ) →
      let S := quarticDressedSchwinger4D g hg lam hΛ
      Schwinger.E0 S ∧ Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧ Schwinger.E3 S ∧
      (∃ (f : Fin 4 → Test 1) (f4 : Test 4) (f01 f23 f02 f13 f03 f12 : Test 2),
        (∀ (j : Fin 4) (q : Points 1), ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re) ∧
        (∀ x, f4 x = Schwinger.prodTensor4 f x) ∧
        (∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x) ∧
        (∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x) ∧
        (∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x) ∧
        (∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x) ∧
        (∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x) ∧
        (∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) ∧
        (Schwinger.ursell4FromValues
          (S 4 (fun _ => 1) f4)
          (S 2 (fun _ => 1) f01) (S 2 (fun _ => 1) f23)
          (S 2 (fun _ => 1) f02) (S 2 (fun _ => 1) f13)
          (S 2 (fun _ => 1) f03) (S 2 (fun _ => 1) f12)).re < 0) ∧
      Schwinger.IsInteracting4 S ∧ ¬ Schwinger.IsGaussian4 S) ∧
    (∀ {lam : ℝ}, 0 < lam →
      let W := quarticDressedWightman4D g hg lam
      Wightman.W0 W ∧ Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W ∧
      Wightman.W2 W ∧ WightmanHasMassGap W (sigmaCasimirMassGap g) ∧ Wightman.W3 W ∧
      (∃ (f : Fin 4 → Test 1) (f4 : Test 4) (f01 f23 f02 f13 f03 f12 : Test 2),
        (∀ (j : Fin 4) (q : Points 1), ((𝓕 (f j)) q).im = 0 ∧ 0 ≤ ((𝓕 (f j)) q).re) ∧
        (∀ x, f4 x = Schwinger.prodTensor4 f x) ∧
        (∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x) ∧
        (∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x) ∧
        (∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x) ∧
        (∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x) ∧
        (∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x) ∧
        (∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) ∧
        (Schwinger.ursell4FromValues
          (W 4 (fun _ => 1) f4)
          (W 2 (fun _ => 1) f01) (W 2 (fun _ => 1) f23)
          (W 2 (fun _ => 1) f02) (W 2 (fun _ => 1) f13)
          (W 2 (fun _ => 1) f03) (W 2 (fun _ => 1) f12)).re < 0) ∧
      Schwinger.IsInteracting4 W ∧ ¬ Schwinger.IsGaussian4 W)
  /-- **(g)** Master Closure Implication:
  `TrueYMContinuumClayFrontier → ContinuumClayFrontier → WightmanReconstruction`
  (complete `WightmanHilbert`, `poincareRep`, microcausal `fieldOp`, unique vacuum,
  `WightmanHasMassGap`, Hamiltonian gap `Δ > 0`, and strict separation from BOTH `U₄ = 0`
  and `Re(U₄) ≥ 0`), PLUS direct promotion from `QuarticDressedFrontierExtension`. -/
  master_frontier_closure :
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
      (F : TrueYMContinuumClayFrontier g V R_rep L_rep),
      Schwinger.SatisfiesOS R_rep F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      0 < F.Δ ∧
      WightmanHasMassGap F.W F.Δ ∧
      (F.ym_gap_record.massGap = F.Δ ∧
       ∀ ψ : F.ym_gap_record.DomH,
         @inner ℂ F.ym_gap_record.H_phys F.ym_gap_record.innerSpace.toInner
           F.ym_gap_record.vacuum (ψ : F.ym_gap_record.H_phys) = 0 →
         F.Δ * @norm F.ym_gap_record.H_phys F.ym_gap_record.normedGrp.toNorm
           (ψ : F.ym_gap_record.H_phys) ^ 2 ≤ F.ym_gap_record.energyExpectation ψ) ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1 ∧
      (∀ (a : Event) (L : Wightman.lorentz),
        Wightman.Reconstruction.poincareRep F.wightman a L
          (Wightman.Reconstruction.wightmanVacuum F.wightman) =
        Wightman.Reconstruction.wightmanVacuum F.wightman) ∧
      (∀ ψ : Wightman.Reconstruction.WightmanHilbert F.wightman,
        (∀ a : Event, Wightman.Reconstruction.poincareRep F.wightman a 1 ψ = ψ) →
        ψ = inner ℂ (Wightman.Reconstruction.wightmanVacuum F.wightman) ψ •
          Wightman.Reconstruction.wightmanVacuum F.wightman)) ∧
    (∀ (E : QuarticDressedFrontierExtension g hg),
      let F := E.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ compositeSqWightman g hg ∧
      0 < F.Δ ∧
      WightmanHasMassGap F.W F.Δ)

/-- **Top-Level Master Closure Theorem (`yang_mills_master_closure`)**:
unconditionally certifies `UnifiedSigmaYMArchitecture g hg` for EVERY valid compact simple
Lie algebra `g`, using zero `sorry` and only Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`. -/
theorem yang_mills_master_closure (g : CartanFamily) (hg : isValidCompactSimple g) :
    UnifiedSigmaYMArchitecture g hg where
  classical_ym_geometry :=
    ⟨fun A μ ν x => ymCurvature_antisymm A ν μ x,
     fun gMap gInv hg2 hgInv hinvL hinvR A hA μ ν x =>
       ⟨ymCurvature_gauge_covariant gMap gInv hg2 hgInv hinvL hinvR A hA μ ν x,
        ymActionDensity_gauge_invariant gMap gInv hg2 hgInv hinvL hinvR A hA μ ν x⟩,
     fun A hA2 lam μ ν x => ymBianchi_identity A hA2 lam μ ν x⟩
  kl_af_gaussian_benchmark := klAFGaussianWightman_benchmark g hg
  composite_wick_square_benchmark := compositeSqWightman_master g hg
  negative_obstructions :=
    ⟨fun F => no_gaussian_in_clay_frontier F,
     fun v₀ => compositeSqWightman_obstructs_same_field_negative_quartic g hg v₀,
     fun F => trueYM_W_ne_compositeSqWightman hg F⟩
  lattice_su2_nongaussian_witness :=
    ⟨fun L _ hL x _ _ hμν =>
       ⟨NonAbelian4D.ym4D_su2_plaquette_ursell4_zero L hL x hμν,
        NonAbelian4D.ym4D_su2_plaquette_ursell4_neg_near_zero L hL x hμν⟩,
     fun L N _ _ hN β xSp =>
       NonAbelian4D.ym4D_polyakov_loop_vanishes_all_couplings L N hN β xSp⟩
  quartic_dressed_continuum_4d :=
    ⟨fun hlam hΛ =>
       let h := quarticDressedSchwinger4D_master g hg hlam hΛ
       ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩,
     fun hlam =>
       let h := quarticDressedWightman4D_master g hg hlam
       ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩⟩
  master_frontier_closure :=
    ⟨fun F =>
       let h := trueYM_reconstructFullQFT_and_separate F
       ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
     fun E =>
       let F := E.toTrueYMFrontier
       let h := trueYM_reconstructFullQFT_and_separate F
       ⟨h.1, h.2.1, h.2.2.2.1, trueYM_W_ne_compositeSqWightman hg F, h.2.2.2.2.1, h.2.2.2.2.2.1⟩⟩

/--
info: 'PhysicsTree.Gauge.YangMillsMasterClosure.yang_mills_master_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yang_mills_master_closure

end MasterUnification

end

end PhysicsTree.Gauge.YangMillsMasterClosure
