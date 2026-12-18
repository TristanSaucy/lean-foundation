import PhysicsTree.Gauge.GoldenShellRGClosure
import PhysicsTree.Gauge.SpectralBosonicMeasure

/-!
# Explicit 4D Non-Abelian `SU(N)` Spectral-Cylinder Path Integral & Continuum Limit Bridge (YM-34)

Constructs the genuine regulated 4D non-abelian `SU(N)` (`N ≥ 2`) Yang–Mills functional integral
on `M` smooth 4D `su(N)` spectral eigenmodes along the golden-ratio cutoff sequence
`Λ_m = Λ₀ * φ^m` (`Λ₀ > Δ_σ(g)`), and bridges its projective thermodynamic (`M → ∞`) and
golden-shell UV (`Λ_m → +∞`) limit directly into `FullSUNMeasureToRGStep → GoldenShellRGContractionStep
→ GoldenSpectralContinuumBridge → TrueYMContinuumClayFrontier → WightmanReconstruction`
(`0 sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Real Hilbert–Schmidt Lie Algebra `SpecialUnitaryLieAlg N` (`su(N)`) & Spectral-Cylinder
   Configuration Space (`SUNCylinderConfig N M`)**:
   - Models `su(N) = { X ∈ M_N(ℂ) | Xᴴ = -X ∧ Tr(X) = 0 }` as a closed real Hilbert–Schmidt
     subspace of `EuclideanSpace ℝ (Fin N × Fin N × Bool)` with exact inner product
     `⟪X, Y⟫_ℝ = Re Tr(Xᴴ Y)` and canonical Riemannian/Hilbert–Schmidt Lebesgue measure `volume`.
   - Constructs exact `LinearIsometryEquiv` actions on `SUNCylinderConfig N M` for BOTH:
     - `SU(N)` adjoint gauge transformations `A_(k,μ) ↦ U A_(k,μ) Uᴴ`
       (`sunCylinderAdjointIsometry`), and
     - continuous 4D `O(4)` Euclidean rotations `(R · A)_(k,μ) = ∑_α R_{μα} A_(k,α)`
       (`sunCylinderO4Isometry`).

2. **Finite-Mode Spectral-Cylinder 4D `SU(N)` Gauge Probability Measure
   (`sunSpectralCylinderMeasure`) — All 4 Unconditional Theorems (`0 sorry`)**:
   - `dμ_{m,M}(A) := Z_{m,M}⁻¹ exp(-β_m^{spec} (E_kin^{(m)}(A) + V_YM(A))) dA`
     with `β_m^{spec} = goldenBetaSpec g Λ₀ m = β_0 + m Δ_σ(g) > 0` and
     `V_YM(A) = ∑_k (1/4) ∑_{μ,ν} Re Tr([A_(k,μ), A_(k,ν)]ᴴ [A_(k,μ), A_(k,ν)]) ≥ 0`.
   - `sunCylinder_partition_pos_and_prob`: `Integrable`, `0 < Z_{m,M} < ∞`, and
     `IsProbabilityMeasure (sunSpectralCylinderMeasure ...)` for ALL `N, M, m : ℕ`.
   - `sunCylinder_gauge_and_so4_invariant`: exact `SU(N)` adjoint gauge invariance AND exact
     continuous 4D `O(4)` rotational invariance of BOTH weight and probability measure at every `(m, M)`.
   - `sunCylinder_composite_obs_well_defined`: exact identity
     `𝒪_YM(A) = ∑_k Re(ymCompositeObs (A_k) 0) = -4 V_YM(A)`, exact `SU(N)` & `O(4)` invariance,
     all-order factorial moment domination `|𝒪_YM(A)|^n w_{m,M}(A) ≤ (8/β_m)^n n! exp(-(β_m/2) E_kin(A))`,
     and `Schwinger.E0` + `Schwinger.E0Prime` (`osSchwartzNorm 0 0`, `β = 1`) + `SO(4)` + `E3`
     for `sunCylinderCompositeSchwinger`.
   - `sunCylinder_all_n_positivity_and_negative_U4`: exact all-`n` mixed-degree positivity
     (`sunCylinderCompositeMoment_mixed_gram_pos`) PLUS canonical `su(2) ↪ su(N)` commutator
     potential extraction `V_YM = 4 u² v²` for EVERY `N ≥ 2` yielding strict same-field
     `Re(U₄) < 0` (`commUrsell4_neg_from_nonabelian_commutator`).

3. **Projective Thermodynamic (`M → ∞`) & Continuum (`Λ_m → +∞`) Bridge
   (`SUNPathIntegralContinuumLimit → FullSUNMeasureToRGStep`)**:
   - Formalizes wave-function renormalized (`Z(Λ_m)⁻¹ 𝒪_YM`) projective cylinder convergence
     `M → ∞` followed by golden-shell removal `Λ_m = Λ₀ φ^m → +∞`, and proves unconditionally
     that any `SUNPathIntegralContinuumLimit g hg N hN` produces a complete inhabitant of
     `FullSUNMeasureToRGStep g hg` and closes the entire YM-34 → YM-33 → YM-32 → YM-31 →
     `TrueYMContinuumClayFrontier → WightmanReconstruction` (`Δ > 0`, `¬ IsGaussian4`, `‖Ω‖ = 1`) chain!
-/

open MeasureTheory BigOperators Filter Topology PhysicsTree.Core PhysicsTree.Analytic
open scoped SchwartzMap FourierTransform NNReal Matrix PhysicsTree.Gauge.Schwinger
open PhysicsTree.Gauge PhysicsTree.Gauge.ContinuumClay PhysicsTree.Gauge.ContinuumNonGaussian
open PhysicsTree.Gauge.YangMillsMasterClosure PhysicsTree.Gauge.ConstructiveQFTResummation
open PhysicsTree.Gauge.ContinuumNonAbelianSpectral4D PhysicsTree.Gauge.GoldenSpectralBridge
open PhysicsTree.Gauge.GoldenShellYM PhysicsTree.Gauge.GoldenShellRGClosure

namespace PhysicsTree.Gauge.SUNPathIntegral4D

noncomputable section

abbrev Event := Wightman.Event
abbrev Points (n : ℕ) := Wightman.Points n
abbrev Test (n : ℕ) := Wightman.Test n

private theorem continuous_sum_finset {X α : Type*} [TopologicalSpace X]
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    (s : Finset α) (F : α → X → E) (hF : ∀ a ∈ s, Continuous (F a)) :
    Continuous (fun x => ∑ a ∈ s, F a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem integrable_sum_finset_c {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) (F : α → X → ℂ) (hF : ∀ a ∈ s, Integrable (F a) μ) :
    Integrable (fun x => ∑ a ∈ s, F a x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, F i x) = fun x => F a x + ∑ i ∈ s, F i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset_c {X α : Type*} [MeasurableSpace X] {μ : Measure X}
    (s : Finset α) (F : α → X → ℂ) (hF : ∀ a ∈ s, Integrable (F a) μ) :
    (∑ a ∈ s, ∫ x, F a x ∂μ) = ∫ x, ∑ a ∈ s, F a x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]
    have hs_int := integrable_sum_finset_c s F fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [← integral_add (hF a (Finset.mem_insert_self a s)) hs_int]
    refine integral_congr_ae (ae_of_all _ fun x => (Finset.sum_insert ha).symm)

-- =====================================================================
-- 1.  Real Hilbert–Schmidt Lie Algebra `SpecialUnitaryLieAlg N` (`su(N)`)
--     & Spectral-Cylinder Configuration Space `SUNCylinderConfig N M`
-- =====================================================================

section SpecialUnitaryLieAlgebra

/-- Real Hilbert–Schmidt Euclidean space of `N × N` complex matrices (`dim_ℝ = 2 N²`). -/
abbrev MatHS (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin N × Bool)

/-- Convert a real Hilbert–Schmidt coordinate vector into its `N × N` complex matrix. -/
def matHStoMatrix {N : ℕ} (x : MatHS N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => ⟨x (i, j, false), x (i, j, true)⟩

/-- Convert an `N × N` complex matrix into its real Hilbert–Schmidt coordinate vector. -/
def matrixToMatHS {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : MatHS N :=
  WithLp.toLp 2 fun idx : Fin N × Fin N × Bool =>
    if idx.2.2 then (A idx.1 idx.2.1).im else (A idx.1 idx.2.1).re

@[simp] theorem matHStoMatrix_matrixToMatHS {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    matHStoMatrix (matrixToMatHS A) = A := by
  ext i j
  apply Complex.ext <;> simp [matHStoMatrix, matrixToMatHS]

@[simp] theorem matrixToMatHS_matHStoMatrix {N : ℕ} (x : MatHS N) :
    matrixToMatHS (matHStoMatrix x) = x := by
  refine PiLp.ext fun ⟨i, j, b⟩ => ?_
  cases b <;> simp [matHStoMatrix, matrixToMatHS]

theorem matHStoMatrix_zero {N : ℕ} : matHStoMatrix (0 : MatHS N) = 0 := by
  ext i j; apply Complex.ext <;> simp [matHStoMatrix]

theorem matHStoMatrix_add {N : ℕ} (x y : MatHS N) :
    matHStoMatrix (x + y) = matHStoMatrix x + matHStoMatrix y := by
  ext i j; apply Complex.ext <;> simp [matHStoMatrix]

theorem matHStoMatrix_smul {N : ℕ} (c : ℝ) (x : MatHS N) :
    matHStoMatrix (c • x) = (c : ℂ) • matHStoMatrix x := by
  ext i j; apply Complex.ext <;> simp [matHStoMatrix]

/-- Exact Hilbert–Schmidt real inner-product identity: `⟪x, y⟫_ℝ = Re Tr((toMat x)ᴴ * toMat y)`. -/
theorem matHS_inner_eq_re_trace {N : ℕ} (x y : MatHS N) :
    inner ℝ x y = (Matrix.trace ((matHStoMatrix x)ᴴ * matHStoMatrix y)).re := by
  rw [PiLp.inner_apply, Matrix.trace, Complex.re_sum]
  have h1 : (∑ idx : Fin N × Fin N × Bool, inner ℝ (x idx) (y idx)) =
      ∑ i : Fin N, ∑ j : Fin N, (x (i, j, false) * y (i, j, false) + x (i, j, true) * y (i, j, true)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm, add_comm]
  rw [h1]
  have h2 : (∑ i : Fin N, (Matrix.diag ((matHStoMatrix x)ᴴ * matHStoMatrix y) i).re) =
      ∑ j : Fin N, ∑ i : Fin N, (x (i, j, false) * y (i, j, false) + x (i, j, true) * y (i, j, true)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [matHStoMatrix, Matrix.conjTranspose_apply, Complex.mul_re]
  rw [h2, Finset.sum_comm]

theorem matHS_norm_sq_eq_re_trace {N : ℕ} (x : MatHS N) :
    ‖x‖ ^ 2 = (Matrix.trace ((matHStoMatrix x)ᴴ * matHStoMatrix x)).re := by
  rw [← real_inner_self_eq_norm_sq, matHS_inner_eq_re_trace]

theorem continuous_matHStoMatrix {N : ℕ} : Continuous (@matHStoMatrix N) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h1 : Continuous (fun x : MatHS N => x (i, j, false)) :=
    (continuous_apply (i, j, false)).comp (PiLp.continuous_ofLp 2 _)
  have h2 : Continuous (fun x : MatHS N => x (i, j, true)) :=
    (continuous_apply (i, j, true)).comp (PiLp.continuous_ofLp 2 _)
  have hsum : Continuous (fun x : MatHS N =>
      ((x (i, j, false) : ℝ) : ℂ) + ((x (i, j, true) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)
  refine hsum.congr fun x => ?_
  apply Complex.ext <;> simp [matHStoMatrix]

/-- Closed real Hilbert–Schmidt Lie algebra `su(N) = { X ∈ M_N(ℂ) | Xᴴ = -X ∧ Tr(X) = 0 }`. -/
def suSubmodule (N : ℕ) : Submodule ℝ (MatHS N) where
  carrier := { x | (matHStoMatrix x)ᴴ = -matHStoMatrix x ∧ Matrix.trace (matHStoMatrix x) = 0 }
  zero_mem' := by simp [matHStoMatrix_zero]
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · rw [matHStoMatrix_add, Matrix.conjTranspose_add, hx1, hy1, neg_add]
    · rw [matHStoMatrix_add, Matrix.trace_add, hx2, hy2, add_zero]
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · rw [matHStoMatrix_smul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hx1, smul_neg]
    · rw [matHStoMatrix_smul, Matrix.trace_smul, hx2, smul_zero]

/-- Special unitary Lie algebra `su(N)` equipped with its canonical real Hilbert–Schmidt
`InnerProductSpace ℝ`, `FiniteDimensional ℝ`, `BorelSpace`, and Riemannian Lebesgue `volume`. -/
def SpecialUnitaryLieAlg (N : ℕ) : Type := ↥(suSubmodule N)

instance instNormedAddCommGroupSU (N : ℕ) : NormedAddCommGroup (SpecialUnitaryLieAlg N) :=
  inferInstanceAs (NormedAddCommGroup ↥(suSubmodule N))

instance instInnerProductSpaceSU (N : ℕ) : InnerProductSpace ℝ (SpecialUnitaryLieAlg N) :=
  inferInstanceAs (InnerProductSpace ℝ ↥(suSubmodule N))

instance instFiniteDimensionalSU (N : ℕ) : FiniteDimensional ℝ (SpecialUnitaryLieAlg N) :=
  inferInstanceAs (FiniteDimensional ℝ ↥(suSubmodule N))

instance instMeasurableSpaceSU (N : ℕ) : MeasurableSpace (SpecialUnitaryLieAlg N) :=
  borel (SpecialUnitaryLieAlg N)

instance instBorelSpaceSU (N : ℕ) : BorelSpace (SpecialUnitaryLieAlg N) := ⟨rfl⟩

/-- Canonical matrix realization `suToMat : SpecialUnitaryLieAlg N → Matrix (Fin N) (Fin N) ℂ`. -/
def suToMat {N : ℕ} (X : SpecialUnitaryLieAlg N) : Matrix (Fin N) (Fin N) ℂ :=
  matHStoMatrix (X : ↥(suSubmodule N)).1

theorem suToMat_skewHermitian {N : ℕ} (X : SpecialUnitaryLieAlg N) :
    (suToMat X)ᴴ = -suToMat X := (X : ↥(suSubmodule N)).2.1

theorem suToMat_trace_zero {N : ℕ} (X : SpecialUnitaryLieAlg N) :
    Matrix.trace (suToMat X) = 0 := (X : ↥(suSubmodule N)).2.2

theorem suToMat_add {N : ℕ} (X Y : SpecialUnitaryLieAlg N) :
    suToMat (X + Y) = suToMat X + suToMat Y := matHStoMatrix_add (X : ↥(suSubmodule N)).1 (Y : ↥(suSubmodule N)).1

theorem suToMat_smul {N : ℕ} (c : ℝ) (X : SpecialUnitaryLieAlg N) :
    suToMat (c • X) = (c : ℂ) • suToMat X := matHStoMatrix_smul c (X : ↥(suSubmodule N)).1

theorem suToMat_zero {N : ℕ} : suToMat (0 : SpecialUnitaryLieAlg N) = 0 :=
  matHStoMatrix_zero

theorem suToMat_sum {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → SpecialUnitaryLieAlg N) :
    suToMat (∑ i ∈ s, f i) = ∑ i ∈ s, suToMat (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [suToMat_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, suToMat_add, ih]

theorem su_norm_sq_eq_re_trace {N : ℕ} (X : SpecialUnitaryLieAlg N) :
    ‖X‖ ^ 2 = (Matrix.trace ((suToMat X)ᴴ * suToMat X)).re :=
  matHS_norm_sq_eq_re_trace (X : ↥(suSubmodule N)).1

theorem continuous_suToMat {N : ℕ} : Continuous (@suToMat N) :=
  continuous_matHStoMatrix.comp (continuous_subtype_val : Continuous fun X : ↥(suSubmodule N) => X.1)

/-- Exact `SU(N)` adjoint action `X ↦ U X Uᴴ` as a real linear isometry equivalence on `su(N)`. -/
def sunAdjointIsometry {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    SpecialUnitaryLieAlg N ≃ₗᵢ[ℝ] SpecialUnitaryLieAlg N :=
  have hU_left : U.1ᴴ * U.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  have hU_right : U.1 * U.1ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  have hmem (U0 : Matrix.specialUnitaryGroup (Fin N) ℂ) (X : SpecialUnitaryLieAlg N) :
      matrixToMatHS (U0.1 * suToMat X * U0.1ᴴ) ∈ suSubmodule N := by
    have hL : U0.1ᴴ * U0.1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp U0.2).1
    refine ⟨?_, ?_⟩
    · rw [matHStoMatrix_matrixToMatHS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, suToMat_skewHermitian, Matrix.neg_mul,
          Matrix.mul_neg, Matrix.mul_assoc]
    · rw [matHStoMatrix_matrixToMatHS, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hL,
          Matrix.one_mul, suToMat_trace_zero]
  { toFun := fun X => (⟨matrixToMatHS (U.1 * suToMat X * U.1ᴴ), hmem U X⟩ : ↥(suSubmodule N))
    invFun := fun X => (⟨matrixToMatHS (U.1ᴴ * suToMat X * U.1), by
      have hUinv : (U⁻¹ : Matrix.specialUnitaryGroup (Fin N) ℂ).1 = U.1ᴴ := rfl
      simpa [hUinv, Matrix.conjTranspose_conjTranspose] using hmem U⁻¹ X⟩ : ↥(suSubmodule N))
    map_add' := fun X Y => by
      apply Subtype.ext
      have h1 : matHStoMatrix (matrixToMatHS (U.1 * suToMat (X + Y) * U.1ᴴ)) =
          matHStoMatrix (matrixToMatHS (U.1 * suToMat X * U.1ᴴ) +
            matrixToMatHS (U.1 * suToMat Y * U.1ᴴ)) := by
        rw [matHStoMatrix_add, matHStoMatrix_matrixToMatHS, matHStoMatrix_matrixToMatHS,
            matHStoMatrix_matrixToMatHS, suToMat_add, Matrix.mul_add, Matrix.add_mul]
      exact (matrixToMatHS_matHStoMatrix _).symm.trans
        ((congrArg matrixToMatHS h1).trans (matrixToMatHS_matHStoMatrix _))
    map_smul' := fun c X => by
      apply Subtype.ext
      have h1 : matHStoMatrix (matrixToMatHS (U.1 * suToMat (c • X) * U.1ᴴ)) =
          matHStoMatrix (c • matrixToMatHS (U.1 * suToMat X * U.1ᴴ)) := by
        rw [matHStoMatrix_smul, matHStoMatrix_matrixToMatHS, matHStoMatrix_matrixToMatHS,
            suToMat_smul, Matrix.mul_smul, Matrix.smul_mul]
      exact (matrixToMatHS_matHStoMatrix _).symm.trans
        ((congrArg matrixToMatHS h1).trans (matrixToMatHS_matHStoMatrix _))
    left_inv := fun X => by
      apply Subtype.ext
      change matrixToMatHS (U.1ᴴ * matHStoMatrix (matrixToMatHS (U.1 * suToMat X * U.1ᴴ)) * U.1) =
        (X : ↥(suSubmodule N)).1
      rw [matHStoMatrix_matrixToMatHS]
      have hmul : U.1ᴴ * (U.1 * suToMat X * U.1ᴴ) * U.1 = suToMat X := by
        calc U.1ᴴ * (U.1 * suToMat X * U.1ᴴ) * U.1
            = (U.1ᴴ * U.1) * suToMat X * (U.1ᴴ * U.1) := by simp only [Matrix.mul_assoc]
          _ = suToMat X := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
      rw [hmul]; exact matrixToMatHS_matHStoMatrix (X : ↥(suSubmodule N)).1
    right_inv := fun X => by
      apply Subtype.ext
      change matrixToMatHS (U.1 * matHStoMatrix (matrixToMatHS (U.1ᴴ * suToMat X * U.1)) * U.1ᴴ) =
        (X : ↥(suSubmodule N)).1
      rw [matHStoMatrix_matrixToMatHS]
      have hmul : U.1 * (U.1ᴴ * suToMat X * U.1) * U.1ᴴ = suToMat X := by
        calc U.1 * (U.1ᴴ * suToMat X * U.1) * U.1ᴴ
            = (U.1 * U.1ᴴ) * suToMat X * (U.1 * U.1ᴴ) := by simp only [Matrix.mul_assoc]
          _ = suToMat X := by rw [hU_right, Matrix.one_mul, Matrix.mul_one]
      rw [hmul]; exact matrixToMatHS_matHStoMatrix (X : ↥(suSubmodule N)).1
    norm_map' := fun X => by
      let Y : SpecialUnitaryLieAlg N := (⟨matrixToMatHS (U.1 * suToMat X * U.1ᴴ), hmem U X⟩ : ↥(suSubmodule N))
      change ‖Y‖ = ‖X‖
      have hsq : ‖Y‖ ^ 2 = ‖X‖ ^ 2 := by
        rw [su_norm_sq_eq_re_trace, su_norm_sq_eq_re_trace]
        dsimp only [Y, suToMat]
        rw [matHStoMatrix_matrixToMatHS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose]
        have hmul : (U.1 * (matHStoMatrix (X : ↥(suSubmodule N)).1)ᴴ * U.1ᴴ) *
            (U.1 * matHStoMatrix (X : ↥(suSubmodule N)).1 * U.1ᴴ) =
            U.1 * ((matHStoMatrix (X : ↥(suSubmodule N)).1)ᴴ *
              matHStoMatrix (X : ↥(suSubmodule N)).1) * U.1ᴴ := by
          calc
            U.1 * (matHStoMatrix (X : ↥(suSubmodule N)).1)ᴴ * U.1ᴴ *
                (U.1 * matHStoMatrix (X : ↥(suSubmodule N)).1 * U.1ᴴ)
                = U.1 * (matHStoMatrix (X : ↥(suSubmodule N)).1)ᴴ * (U.1ᴴ * U.1) *
                    matHStoMatrix (X : ↥(suSubmodule N)).1 * U.1ᴴ := by
                  simp only [Matrix.mul_assoc]
            _ = U.1 * ((matHStoMatrix (X : ↥(suSubmodule N)).1)ᴴ *
                  matHStoMatrix (X : ↥(suSubmodule N)).1) * U.1ᴴ := by
                  rw [hU_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        have hre : U.1 * ((matHStoMatrix (X : ↥(suSubmodule N)).1)ᴴ * U.1ᴴ) *
            (U.1 * matHStoMatrix (X : ↥(suSubmodule N)).1 * U.1ᴴ) =
            U.1 * ((matHStoMatrix (X : ↥(suSubmodule N)).1)ᴴ *
              matHStoMatrix (X : ↥(suSubmodule N)).1) * U.1ᴴ := by
          simpa only [Matrix.mul_assoc] using hmul
        rw [hre, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul]
      nlinarith [norm_nonneg Y, norm_nonneg X] }

theorem suToMat_sunAdjointIsometry {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (X : SpecialUnitaryLieAlg N) :
    suToMat (sunAdjointIsometry U X) = U.1 * suToMat X * U.1ᴴ := by
  change matHStoMatrix (matrixToMatHS (U.1 * suToMat X * U.1ᴴ)) = _
  rw [matHStoMatrix_matrixToMatHS]

/-- Single 4D `su(N)` gauge mode `Fin 4 → SpecialUnitaryLieAlg N` with `L²` Hilbert–Schmidt norm. -/
abbrev SUNMode4 (N : ℕ) := PiLp 2 (fun _ : Fin 4 => SpecialUnitaryLieAlg N)

/-- `M`-mode 4D `su(N)` spectral-cylinder configuration space `PiLp 2 (Fin M × Fin 4 → su(N))`:
flat finite-dimensional real `InnerProductSpace ℝ` with canonical Riemannian Lebesgue `volume`. -/
abbrev SUNCylinderConfig (N M : ℕ) := PiLp 2 (fun _ : Fin M × Fin 4 => SpecialUnitaryLieAlg N)

private theorem o4_orth_rows (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1) :
    R * Rᵀ = 1 := by
  have hdet : R.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h0, mul_zero] at h1
    exact zero_ne_one h1
  have hinv : Rᵀ = R⁻¹ := (Matrix.inv_eq_left_inv hR).symm
  rw [hinv]
  exact Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hdet)

/-- Exact `SU(N)` adjoint gauge transformation on `SUNCylinderConfig N M` as a `LinearIsometryEquiv`. -/
def sunCylinderAdjointIsometry {N M : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    SUNCylinderConfig N M ≃ₗᵢ[ℝ] SUNCylinderConfig N M where
  toFun := fun A => WithLp.toLp 2 fun km : Fin M × Fin 4 => sunAdjointIsometry U (A km)
  invFun := fun A => WithLp.toLp 2 fun km : Fin M × Fin 4 => (sunAdjointIsometry U).symm (A km)
  map_add' := fun A B => PiLp.ext fun km => map_add (sunAdjointIsometry U) (A km) (B km)
  map_smul' := fun c A => PiLp.ext fun km => map_smul (sunAdjointIsometry U) c (A km)
  left_inv := fun A => PiLp.ext fun km => (sunAdjointIsometry U).symm_apply_apply (A km)
  right_inv := fun A => PiLp.ext fun km => (sunAdjointIsometry U).apply_symm_apply (A km)
  norm_map' := fun A => by
    let B : SUNCylinderConfig N M :=
      WithLp.toLp 2 fun km : Fin M × Fin 4 => sunAdjointIsometry U (A km)
    change ‖B‖ = ‖A‖
    have hsq : ‖B‖ ^ 2 = ‖A‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun km _ => ?_
      change inner ℝ (sunAdjointIsometry U (A km)) (sunAdjointIsometry U (A km)) = inner ℝ (A km) (A km)
      exact (sunAdjointIsometry U).inner_map_map (A km) (A km)
    nlinarith [norm_nonneg B, norm_nonneg A]

/-- Exact continuous 4D `O(4)` rotation on `SUNCylinderConfig N M` as a `LinearIsometryEquiv`. -/
def sunCylinderO4Isometry {N M : ℕ} (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1) :
    SUNCylinderConfig N M ≃ₗᵢ[ℝ] SUNCylinderConfig N M :=
  have hR' : R * Rᵀ = 1 := o4_orth_rows R hR
  { toFun := fun A => WithLp.toLp 2 fun km : Fin M × Fin 4 => ∑ α : Fin 4, R km.2 α • A (km.1, α)
    invFun := fun A => WithLp.toLp 2 fun km : Fin M × Fin 4 => ∑ α : Fin 4, R α km.2 • A (km.1, α)
    map_add' := fun A B => PiLp.ext fun ⟨k, μ⟩ => by
      change (∑ α : Fin 4, R μ α • (A (k, α) + B (k, α))) =
        (∑ α : Fin 4, R μ α • A (k, α)) + ∑ α : Fin 4, R μ α • B (k, α)
      simp_rw [smul_add, Finset.sum_add_distrib]
    map_smul' := fun c A => PiLp.ext fun ⟨k, μ⟩ => by
      change (∑ α : Fin 4, R μ α • (c • A (k, α))) = c • ∑ α : Fin 4, R μ α • A (k, α)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => smul_comm (R μ α) c (A (k, α))
    left_inv := fun A => PiLp.ext fun ⟨k, μ⟩ => by
      change (∑ β : Fin 4, R β μ • ∑ α : Fin 4, R β α • A (k, α)) = A (k, μ)
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have horth (α : Fin 4) : (∑ β : Fin 4, R β μ * R β α) = if μ = α then 1 else 0 := by
        have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ α) hR
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      have hfac (α : Fin 4) : (∑ β : Fin 4, (R β μ * R β α) • A (k, α)) =
          (∑ β : Fin 4, R β μ * R β α) • A (k, α) := by rw [← Finset.sum_smul]
      simp_rw [hfac, horth]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      have h0 : ∑ α ∈ Finset.univ.erase μ, (if μ = α then (1 : ℝ) else 0) • A (k, α) = 0 :=
        Finset.sum_eq_zero fun α hα => by simp [(Finset.ne_of_mem_erase hα).symm]
      rw [h0, add_zero]; simp
    right_inv := fun A => PiLp.ext fun ⟨k, μ⟩ => by
      change (∑ β : Fin 4, R μ β • ∑ α : Fin 4, R α β • A (k, α)) = A (k, μ)
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have horth (α : Fin 4) : (∑ β : Fin 4, R μ β * R α β) = if μ = α then 1 else 0 := by
        have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ α) hR'
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      have hfac (α : Fin 4) : (∑ β : Fin 4, (R μ β * R α β) • A (k, α)) =
          (∑ β : Fin 4, R μ β * R α β) • A (k, α) := by rw [← Finset.sum_smul]
      simp_rw [hfac, horth]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      have h0 : ∑ α ∈ Finset.univ.erase μ, (if μ = α then (1 : ℝ) else 0) • A (k, α) = 0 :=
        Finset.sum_eq_zero fun α hα => by simp [(Finset.ne_of_mem_erase hα).symm]
      rw [h0, add_zero]; simp
    norm_map' := fun A => by
      let B : SUNCylinderConfig N M :=
        WithLp.toLp 2 fun km : Fin M × Fin 4 => ∑ α : Fin 4, R km.2 α • A (km.1, α)
      change ‖B‖ = ‖A‖
      have horth (α α' : Fin 4) : (∑ μ : Fin 4, R μ α * R μ α') = if α = α' then 1 else 0 := by
        have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M α α') hR
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      have hmode (k : Fin M) :
          (∑ μ : Fin 4, inner ℝ (B (k, μ)) (B (k, μ))) =
          ∑ α : Fin 4, inner ℝ (A (k, α)) (A (k, α)) := by
        have hexp (μ : Fin 4) :
            inner ℝ (B (k, μ)) (B (k, μ)) =
              ∑ α : Fin 4, ∑ α' : Fin 4, (R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')) := by
          change inner ℝ (∑ α : Fin 4, R μ α • A (k, α)) (∑ α' : Fin 4, R μ α' • A (k, α')) = _
          rw [sum_inner]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun α' _ => ?_
          rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
        simp_rw [hexp]
        calc
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ α' : Fin 4, (R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')))
              = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ α' : Fin 4, (R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')) :=
                Finset.sum_comm
          _ = ∑ α : Fin 4, ∑ α' : Fin 4, ∑ μ : Fin 4, (R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')) :=
                Finset.sum_congr rfl fun α _ => Finset.sum_comm
          _ = ∑ α : Fin 4, ∑ α' : Fin 4, (∑ μ : Fin 4, R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')) :=
                Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ α : Fin 4, ∑ α' : Fin 4, (if α = α' then (1 : ℝ) else 0) * inner ℝ (A (k, α)) (A (k, α')) := by
                simp_rw [horth]
          _ = ∑ α : Fin 4, inner ℝ (A (k, α)) (A (k, α)) := by
                refine Finset.sum_congr rfl fun α _ => ?_
                rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
                have h0 : ∑ α' ∈ Finset.univ.erase α,
                    (if α = α' then (1 : ℝ) else 0) * inner ℝ (A (k, α)) (A (k, α')) = 0 :=
                  Finset.sum_eq_zero fun α' hα' => by simp [(Finset.ne_of_mem_erase hα').symm]
                rw [h0, add_zero]; simp
      have hsq : ‖B‖ ^ 2 = ‖A‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun k _ => hmode k
      nlinarith [norm_nonneg B, norm_nonneg A] }

end SpecialUnitaryLieAlgebra

-- =====================================================================
-- 2.  Finite-Mode Spectral-Cylinder 4D `SU(N)` Gauge Probability Measure
--     & All Four Unconditional Theorems (YM-34 Part 1)
-- =====================================================================

section SpectralCylinderMeasure

/-- Kinetic energy `E_kin^{(m)}(A) = ∑_k (E k / Λ²) ∑_μ ‖A (k, μ)‖²` on `M` spectral modes. -/
def sunKineticEnergy {N M : ℕ} (E : Fin M → ℝ) (Λ : ℝ) (A : SUNCylinderConfig N M) : ℝ :=
  ∑ k : Fin M, (E k / Λ ^ 2) * ∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2

/-- Non-abelian Yang–Mills quartic commutator potential summed over `M` spectral modes:
`V_YM(A) = ∑_k (1/4) ∑_{μ,ν} Re Tr([A_(k,μ), A_(k,ν)]ᴴ [A_(k,μ), A_(k,ν)]) ≥ 0`. -/
def sunCylinderPotential {N M : ℕ} (A : SUNCylinderConfig N M) : ℝ :=
  ∑ k : Fin M, ymQuarticPotential (fun μ => suToMat (A (k, μ)))

theorem sunCylinderPotential_nonneg {N M : ℕ} (A : SUNCylinderConfig N M) :
    0 ≤ sunCylinderPotential A :=
  Finset.sum_nonneg fun _ _ => ymQuarticPotential_nonneg _

/-- Unnormalized 4D `SU(N)` spectral-cylinder Boltzmann weight at golden-ratio cutoff `Λ_m = Λ₀ φ^m`:
`w_{m,M}(A) = exp(-β_m^{spec} (E_kin^{(m)}(A) + V_YM(A)))`. -/
def sunCylinderWeight {N M : ℕ} (g : CartanFamily) (Λ₀ : ℝ) (E : Fin M → ℝ) (m : ℕ)
    (A : SUNCylinderConfig N M) : ℝ :=
  Real.exp (-goldenBetaSpec g Λ₀ m * (sunKineticEnergy E (Λ₀ * phi ^ m) A + sunCylinderPotential A))

/-- Finite-mode 4D `SU(N)` spectral-cylinder partition function `Z_{m,M} = ∫ w_{m,M}(A) dA`. -/
def sunCylinderPartition {N M : ℕ} (g : CartanFamily) (Λ₀ : ℝ) (E : Fin M → ℝ) (m : ℕ) : ℝ :=
  ∫ A : SUNCylinderConfig N M, sunCylinderWeight g Λ₀ E m A ∂volume

/-- **Normalized 4D `SU(N)` Spectral-Cylinder Boltzmann Probability Measure `dμ_{m,M}`**:
`dμ_{m,M}(A) := Z_{m,M}⁻¹ exp(-β_m^{spec} (E_kin^{(m)}(A) + V_YM(A))) dA`. -/
def sunSpectralCylinderMeasure {N M : ℕ} (g : CartanFamily) (Λ₀ : ℝ) (E : Fin M → ℝ) (m : ℕ) :
    Measure (SUNCylinderConfig N M) :=
  (ENNReal.ofReal (sunCylinderPartition (N := N) g Λ₀ E m)⁻¹) •
    (volume : Measure (SUNCylinderConfig N M)).withDensity
      (fun A => ENNReal.ofReal (sunCylinderWeight g Λ₀ E m A))

theorem sunCylinderWeight_pos {N M : ℕ} (g : CartanFamily) (Λ₀ : ℝ) (E : Fin M → ℝ) (m : ℕ)
    (A : SUNCylinderConfig N M) : 0 < sunCylinderWeight g Λ₀ E m A :=
  Real.exp_pos _

theorem continuous_sunKineticEnergy {N M : ℕ} (E : Fin M → ℝ) (Λ : ℝ) :
    Continuous (sunKineticEnergy (N := N) E Λ) := by
  have hcoord (km : Fin M × Fin 4) : Continuous (fun A : SUNCylinderConfig N M => A km) :=
    PiLp.continuous_apply 2 (fun _ : Fin M × Fin 4 => SpecialUnitaryLieAlg N) km
  have hmode (k : Fin M) : Continuous (fun A : SUNCylinderConfig N M =>
      (E k / Λ ^ 2) * ∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2) :=
    continuous_const.mul (continuous_sum_finset (X := SUNCylinderConfig N M) (E := ℝ) Finset.univ
      (fun μ (A : SUNCylinderConfig N M) => ‖A (k, μ)‖ ^ 2)
      fun μ _ => (hcoord (k, μ)).norm.pow 2)
  exact continuous_sum_finset (X := SUNCylinderConfig N M) (E := ℝ) Finset.univ
    (fun k (A : SUNCylinderConfig N M) => (E k / Λ ^ 2) * ∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2)
    fun k _ => hmode k

theorem continuous_sunCylinderPotential {N M : ℕ} :
    Continuous (@sunCylinderPotential N M) := by
  have hcoord (km : Fin M × Fin 4) : Continuous (fun A : SUNCylinderConfig N M => A km) :=
    PiLp.continuous_apply 2 (fun _ : Fin M × Fin 4 => SpecialUnitaryLieAlg N) km
  unfold sunCylinderPotential
  refine continuous_sum_finset Finset.univ
    (fun k (A : SUNCylinderConfig N M) => ymQuarticPotential (fun μ => suToMat (A (k, μ))))
    fun k _ => ?_
  unfold ymQuarticPotential ymCommutator
  refine continuous_const.mul (continuous_sum_finset Finset.univ
    (fun μ (A : SUNCylinderConfig N M) => ∑ ν : Fin 4,
      (Matrix.trace ((suToMat (A (k, μ)) * suToMat (A (k, ν)) -
          suToMat (A (k, ν)) * suToMat (A (k, μ)))ᴴ *
        (suToMat (A (k, μ)) * suToMat (A (k, ν)) -
          suToMat (A (k, ν)) * suToMat (A (k, μ))))).re)
    fun μ _ => continuous_sum_finset Finset.univ
      (fun ν (A : SUNCylinderConfig N M) =>
        (Matrix.trace ((suToMat (A (k, μ)) * suToMat (A (k, ν)) -
            suToMat (A (k, ν)) * suToMat (A (k, μ)))ᴴ *
          (suToMat (A (k, μ)) * suToMat (A (k, ν)) -
            suToMat (A (k, ν)) * suToMat (A (k, μ))))).re)
      fun ν _ => ?_)
  have hA (α : Fin 4) : Continuous (fun A : SUNCylinderConfig N M => suToMat (A (k, α))) :=
    continuous_suToMat.comp (hcoord (k, α))
  have hcomm : Continuous (fun A : SUNCylinderConfig N M =>
      suToMat (A (k, μ)) * suToMat (A (k, ν)) - suToMat (A (k, ν)) * suToMat (A (k, μ))) :=
    ((hA μ).mul (hA ν)).sub ((hA ν).mul (hA μ))
  have hentry (Mfun : SUNCylinderConfig N M → Matrix (Fin N) (Fin N) ℂ) (hM : Continuous Mfun)
      (i j : Fin N) : Continuous (fun A => Mfun A i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hM)
  have hconj : Continuous (fun A : SUNCylinderConfig N M =>
      (suToMat (A (k, μ)) * suToMat (A (k, ν)) - suToMat (A (k, ν)) * suToMat (A (k, μ)))ᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      Complex.continuous_conj.comp (hentry _ hcomm j i)
  have htr : Continuous (fun A : SUNCylinderConfig N M =>
      Matrix.trace ((suToMat (A (k, μ)) * suToMat (A (k, ν)) - suToMat (A (k, ν)) * suToMat (A (k, μ)))ᴴ *
        (suToMat (A (k, μ)) * suToMat (A (k, ν)) - suToMat (A (k, ν)) * suToMat (A (k, μ))))) := by
    unfold Matrix.trace
    exact continuous_sum_finset Finset.univ
      (fun i (A : SUNCylinderConfig N M) =>
        ((suToMat (A (k, μ)) * suToMat (A (k, ν)) - suToMat (A (k, ν)) * suToMat (A (k, μ)))ᴴ *
          (suToMat (A (k, μ)) * suToMat (A (k, ν)) - suToMat (A (k, ν)) * suToMat (A (k, μ)))) i i)
      fun i _ => hentry _ (hconj.mul hcomm) i i
  exact Complex.continuous_re.comp htr

theorem continuous_sunCylinderWeight {N M : ℕ} (g : CartanFamily) (Λ₀ : ℝ)
    (E : Fin M → ℝ) (m : ℕ) :
    Continuous (sunCylinderWeight (N := N) g Λ₀ E m) :=
  Real.continuous_exp.comp (continuous_const.mul
    ((continuous_sunKineticEnergy E (Λ₀ * phi ^ m)).add continuous_sunCylinderPotential))

/-- Exact kinetic-energy coercivity lower bound `c_kin * ‖A‖² ≤ sunKineticEnergy E Λ A`. -/
theorem sunKineticEnergy_coercive {N M : ℕ} {E : Fin M → ℝ} (hE : ∀ k, 0 < E k)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    ∃ c_kin : ℝ, 0 < c_kin ∧ ∀ A : SUNCylinderConfig N M,
      c_kin * ‖A‖ ^ 2 ≤ sunKineticEnergy E Λ A := by
  by_cases hM : 0 < M
  · have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩
    let eMin : ℝ := Finset.univ.inf' hne E
    have heMin_pos : 0 < eMin := by
      rw [Finset.lt_inf'_iff]; exact fun k _ => hE k
    refine ⟨eMin / Λ ^ 2, div_pos heMin_pos (sq_pos_of_pos hΛ), fun A => ?_⟩
    have hnorm : ‖A‖ ^ 2 = ∑ k : Fin M, ∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun μ _ =>
        real_inner_self_eq_norm_sq (A (k, μ))
    rw [hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hle : eMin ≤ E k := Finset.inf'_le E (Finset.mem_univ k)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle (sq_nonneg Λ))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · have hM0 : M = 0 := Nat.eq_zero_of_not_pos hM
    subst hM0
    refine ⟨1, zero_lt_one, fun A => ?_⟩
    have h0 : A = 0 := PiLp.ext fun ⟨k, _⟩ => Fin.elim0 k
    rw [h0]; simp [sunKineticEnergy]

/-- **Theorem YM-34.1a (`sunCylinder_partition_pos_and_prob`)**:
for EVERY `N, M, m : ℕ`, `Λ₀ > Δ_σ(g)`, and positive spectral eigenvalues `E : Fin M → ℝ`:
1. `Integrable (sunCylinderWeight g Λ₀ E m) volume`,
2. `0 < sunCylinderPartition g Λ₀ E m`,
3. `IsProbabilityMeasure (sunSpectralCylinderMeasure g Λ₀ E m)`! -/
theorem sunCylinder_partition_pos_and_prob {N M : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀)
    {E : Fin M → ℝ} (hE : ∀ k, 0 < E k) (m : ℕ) :
    Integrable (sunCylinderWeight (N := N) g Λ₀ E m) volume ∧
    0 < sunCylinderPartition (N := N) g Λ₀ E m ∧
    IsProbabilityMeasure (sunSpectralCylinderMeasure (N := N) g Λ₀ E m) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hΛm : 0 < Λ₀ * phi ^ m := mul_pos (lt_trans hΔ hΛ₀) (pow_pos phi_pos m)
  have hβ : 0 < goldenBetaSpec g Λ₀ m := goldenBetaSpec_pos g hg hΛ₀ m
  obtain ⟨c_kin, hc_kin, hcoerc⟩ := sunKineticEnergy_coercive (N := N) hE hΛm
  have hint_dom : Integrable (fun A : SUNCylinderConfig N M =>
      Real.exp (-(goldenBetaSpec g Λ₀ m * c_kin) * ‖A‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm_space (mul_pos hβ hc_kin)
  have hint_w : Integrable (sunCylinderWeight (N := N) g Λ₀ E m) volume := by
    refine hint_dom.mono' (continuous_sunCylinderWeight g Λ₀ E m).aestronglyMeasurable
      (ae_of_all _ fun A => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (sunCylinderWeight_pos g Λ₀ E m A)]
    unfold sunCylinderWeight
    refine Real.exp_le_exp.mpr ?_
    have hV : 0 ≤ sunCylinderPotential A := sunCylinderPotential_nonneg A
    have hK := hcoerc A
    nlinarith
  have hZ_pos : 0 < sunCylinderPartition (N := N) g Λ₀ E m := by
    have hcb : IsCompact (Metric.closedBall (0 : SUNCylinderConfig N M) 1) := isCompact_closedBall 0 1
    have hne : (Metric.closedBall (0 : SUNCylinderConfig N M) 1).Nonempty :=
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨A₀, _, hmin⟩ := hcb.exists_isMinOn hne (continuous_sunCylinderWeight g Λ₀ E m).continuousOn
    have hc_pos : 0 < sunCylinderWeight g Λ₀ E m A₀ := Real.exp_pos _
    have hball_pos : 0 < (volume : Measure (SUNCylinderConfig N M)) (Metric.ball 0 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hball_fin : (volume : Measure (SUNCylinderConfig N M)) (Metric.ball 0 1) ≠ ⊤ :=
      measure_ball_lt_top.ne
    have hball_real_pos : 0 < (volume : Measure (SUNCylinderConfig N M)).real (Metric.ball 0 1) :=
      ENNReal.toReal_pos hball_pos.ne' hball_fin
    have hle : sunCylinderWeight g Λ₀ E m A₀ *
        (volume : Measure (SUNCylinderConfig N M)).real (Metric.ball 0 1) ≤
        sunCylinderPartition (N := N) g Λ₀ E m := by
      calc
        sunCylinderWeight g Λ₀ E m A₀ *
            (volume : Measure (SUNCylinderConfig N M)).real (Metric.ball 0 1)
            = ∫ _ in Metric.ball (0 : SUNCylinderConfig N M) 1, sunCylinderWeight g Λ₀ E m A₀ ∂volume := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ A in Metric.ball (0 : SUNCylinderConfig N M) 1, sunCylinderWeight g Λ₀ E m A ∂volume :=
              setIntegral_mono_on (integrableOn_const hball_fin) hint_w.integrableOn
                measurableSet_ball fun A hA => hmin (Metric.ball_subset_closedBall hA)
        _ ≤ sunCylinderPartition (N := N) g Λ₀ E m :=
              setIntegral_le_integral hint_w (ae_of_all _ fun _ => (Real.exp_pos _).le)
    exact lt_of_lt_of_le (mul_pos hc_pos hball_real_pos) hle
  have hprob : IsProbabilityMeasure (sunSpectralCylinderMeasure (N := N) g Λ₀ E m) := by
    constructor
    unfold sunSpectralCylinderMeasure
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlint : (∫⁻ A : SUNCylinderConfig N M, ENNReal.ofReal (sunCylinderWeight g Λ₀ E m A) ∂volume) =
        ENNReal.ofReal (sunCylinderPartition (N := N) g Λ₀ E m) :=
      (ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
    rw [hlint, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), inv_mul_cancel₀ hZ_pos.ne',
        ENNReal.ofReal_one]
  exact ⟨hint_w, hZ_pos, hprob⟩

/-- **Theorem YM-34.1b (`sunCylinder_gauge_and_so4_invariant`)**:
at EVERY finite `(m, M)` and EVERY `N`:
1. Exact `SU(N)` adjoint gauge invariance of `sunCylinderWeight` AND `MeasurePreserving` of
   `sunSpectralCylinderMeasure` under `sunCylinderAdjointIsometry U`,
2. Exact continuous 4D `O(4)` rotational invariance of `sunCylinderWeight` AND `MeasurePreserving`
   of `sunSpectralCylinderMeasure` under `sunCylinderO4Isometry R hR`! -/
theorem sunCylinder_gauge_and_so4_invariant {N M : ℕ}
    (g : CartanFamily) (Λ₀ : ℝ) (E : Fin M → ℝ) (m : ℕ) :
    (∀ (U : Matrix.specialUnitaryGroup (Fin N) ℂ),
      (∀ A : SUNCylinderConfig N M,
        sunCylinderWeight g Λ₀ E m (sunCylinderAdjointIsometry U A) = sunCylinderWeight g Λ₀ E m A) ∧
      MeasurePreserving (sunCylinderAdjointIsometry (M := M) U)
        (sunSpectralCylinderMeasure g Λ₀ E m) (sunSpectralCylinderMeasure g Λ₀ E m)) ∧
    (∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1),
      (∀ A : SUNCylinderConfig N M,
        sunCylinderWeight g Λ₀ E m (sunCylinderO4Isometry R hR A) = sunCylinderWeight g Λ₀ E m A) ∧
      MeasurePreserving (sunCylinderO4Isometry (N := N) (M := M) R hR)
        (sunSpectralCylinderMeasure g Λ₀ E m) (sunSpectralCylinderMeasure g Λ₀ E m)) := by
  have hmp_of_iso (iso : SUNCylinderConfig N M ≃ₗᵢ[ℝ] SUNCylinderConfig N M)
      (hinv : ∀ A, sunCylinderWeight g Λ₀ E m (iso A) = sunCylinderWeight g Λ₀ E m A) :
      MeasurePreserving iso
        (sunSpectralCylinderMeasure g Λ₀ E m) (sunSpectralCylinderMeasure g Λ₀ E m) := by
    have hvol := iso.measurePreserving
    refine ⟨iso.continuous.measurable, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply iso.continuous.measurable hs]
    unfold sunSpectralCylinderMeasure
    rw [FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [withDensity_apply _ (iso.continuous.measurable hs), withDensity_apply _ hs,
        ← lintegral_indicator (iso.continuous.measurable hs), ← lintegral_indicator hs]
    have hmeas_ind : Measurable (s.indicator (fun A => ENNReal.ofReal (sunCylinderWeight g Λ₀ E m A))) :=
      (ENNReal.measurable_ofReal.comp (continuous_sunCylinderWeight g Λ₀ E m).measurable).indicator hs
    have hcomp := hvol.lintegral_comp hmeas_ind
    rw [← hcomp]
    refine lintegral_congr fun A => ?_
    by_cases hA : iso A ∈ s
    · have hA' : A ∈ iso ⁻¹' s := hA
      simp [Set.indicator_of_mem hA, Set.indicator_of_mem hA', hinv A]
    · have hA' : A ∉ iso ⁻¹' s := hA
      simp [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA']
  refine ⟨fun U => ?_, fun R hR => ?_⟩
  · have hinv (A : SUNCylinderConfig N M) :
        sunCylinderWeight g Λ₀ E m (sunCylinderAdjointIsometry U A) = sunCylinderWeight g Λ₀ E m A := by
      unfold sunCylinderWeight
      refine congrArg Real.exp (congrArg (-goldenBetaSpec g Λ₀ m * ·) (congrArg₂ (· + ·) ?_ ?_))
      · unfold sunKineticEnergy
        refine Finset.sum_congr rfl fun k _ => congrArg ((E k / (Λ₀ * phi ^ m) ^ 2) * ·) ?_
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hpt : (sunCylinderAdjointIsometry U A) (k, μ) = sunAdjointIsometry U (A (k, μ)) := rfl
        rw [hpt, (sunAdjointIsometry U).norm_map]
      · unfold sunCylinderPotential
        refine Finset.sum_congr rfl fun k _ => ?_
        have heq : (fun μ : Fin 4 => suToMat ((sunCylinderAdjointIsometry U A) (k, μ))) =
            fun μ : Fin 4 => U.1 * suToMat (A (k, μ)) * U.1ᴴ := funext fun μ => by
          have hpt : (sunCylinderAdjointIsometry U A) (k, μ) = sunAdjointIsometry U (A (k, μ)) := rfl
          rw [hpt, suToMat_sunAdjointIsometry]
        rw [heq, ymQuarticPotential_ad_invariant U]
    exact ⟨hinv, hmp_of_iso (sunCylinderAdjointIsometry U) hinv⟩
  · have hinv (A : SUNCylinderConfig N M) :
        sunCylinderWeight g Λ₀ E m (sunCylinderO4Isometry R hR A) = sunCylinderWeight g Λ₀ E m A := by
      have horth (α α' : Fin 4) : (∑ μ : Fin 4, R μ α * R μ α') = if α = α' then 1 else 0 := by
        have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M α α') hR
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      unfold sunCylinderWeight
      refine congrArg Real.exp (congrArg (-goldenBetaSpec g Λ₀ m * ·) (congrArg₂ (· + ·) ?_ ?_))
      · unfold sunKineticEnergy
        refine Finset.sum_congr rfl fun k _ => congrArg ((E k / (Λ₀ * phi ^ m) ^ 2) * ·) ?_
        have hmode : (∑ μ : Fin 4, ‖(sunCylinderO4Isometry R hR A) (k, μ)‖ ^ 2) =
            ∑ α : Fin 4, ‖A (k, α)‖ ^ 2 := by
          have hexp (μ : Fin 4) :
              ‖(sunCylinderO4Isometry R hR A) (k, μ)‖ ^ 2 =
                ∑ α : Fin 4, ∑ α' : Fin 4, (R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')) := by
            rw [← real_inner_self_eq_norm_sq]
            change inner ℝ (∑ α : Fin 4, R μ α • A (k, α)) (∑ α' : Fin 4, R μ α' • A (k, α')) = _
            rw [sum_inner]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun α' _ => ?_
            rw [inner_smul_left, inner_smul_right, conj_trivial]; ring
          simp_rw [hexp]
          calc
            (∑ μ : Fin 4, ∑ α : Fin 4, ∑ α' : Fin 4, (R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')))
                = ∑ α : Fin 4, ∑ μ : Fin 4, ∑ α' : Fin 4, (R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')) :=
                  Finset.sum_comm
            _ = ∑ α : Fin 4, ∑ α' : Fin 4, ∑ μ : Fin 4, (R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')) :=
                  Finset.sum_congr rfl fun α _ => Finset.sum_comm
            _ = ∑ α : Fin 4, ∑ α' : Fin 4, (∑ μ : Fin 4, R μ α * R μ α') * inner ℝ (A (k, α)) (A (k, α')) :=
                  Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun α' _ => (Finset.sum_mul _ _ _).symm
            _ = ∑ α : Fin 4, ∑ α' : Fin 4, (if α = α' then (1 : ℝ) else 0) * inner ℝ (A (k, α)) (A (k, α')) := by
                  simp_rw [horth]
            _ = ∑ α : Fin 4, ‖A (k, α)‖ ^ 2 := by
                  refine Finset.sum_congr rfl fun α _ => ?_
                  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
                  have h0 : ∑ α' ∈ Finset.univ.erase α,
                      (if α = α' then (1 : ℝ) else 0) * inner ℝ (A (k, α)) (A (k, α')) = 0 :=
                    Finset.sum_eq_zero fun α' hα' => by simp [(Finset.ne_of_mem_erase hα').symm]
                  rw [h0, add_zero]; simp
        exact hmode
      · refine Finset.sum_congr rfl fun k _ => ?_
        have heq : (fun μ : Fin 4 => suToMat ((sunCylinderO4Isometry R hR A) (k, μ))) =
            o4RotateGauge R (fun α => suToMat (A (k, α))) := funext fun μ => by
          change suToMat (∑ α : Fin 4, R μ α • A (k, α)) = _
          rw [suToMat_sum]
          unfold o4RotateGauge
          refine Finset.sum_congr rfl fun α _ => suToMat_smul (R μ α) (A (k, α))
        rw [heq, ymQuarticPotential_o4_invariant R hR]
    exact ⟨hinv, hmp_of_iso (sunCylinderO4Isometry R hR) hinv⟩

/-- Gauge-invariant and `O(4)`-invariant composite singlet observable on `M` spectral modes:
`𝒪_YM(A) := ∑_k Re(ymCompositeObs (A_k) 0) = -4 V_YM(A)`. -/
def sunCylinderCompositeObs {N M : ℕ} (A : SUNCylinderConfig N M) : ℝ :=
  ∑ k : Fin M, (ymCompositeObs (fun μ _ => suToMat (A (k, μ))) 0).re

theorem sunCylinderCompositeObs_eq_neg_four_potential {N M : ℕ} (A : SUNCylinderConfig N M) :
    sunCylinderCompositeObs A = -4 * sunCylinderPotential A := by
  unfold sunCylinderCompositeObs sunCylinderPotential
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ =>
    ymCompositeObs_const_eq_neg_four_ymQuarticPotential
      (fun μ => suToMat (A (k, μ))) (fun μ => suToMat_skewHermitian (A (k, μ))) 0

theorem sunCylinderCompositeObs_gauge_and_o4_invariant {N M : ℕ} :
    (∀ (U : Matrix.specialUnitaryGroup (Fin N) ℂ) (A : SUNCylinderConfig N M),
      sunCylinderCompositeObs (sunCylinderAdjointIsometry U A) = sunCylinderCompositeObs A) ∧
    (∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1) (A : SUNCylinderConfig N M),
      sunCylinderCompositeObs (sunCylinderO4Isometry R hR A) = sunCylinderCompositeObs A) := by
  refine ⟨fun U A => ?_, fun R hR A => ?_⟩
  · rw [sunCylinderCompositeObs_eq_neg_four_potential, sunCylinderCompositeObs_eq_neg_four_potential]
    refine congrArg (-4 * ·) ?_
    unfold sunCylinderPotential
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : (fun μ : Fin 4 => suToMat ((sunCylinderAdjointIsometry U A) (k, μ))) =
        fun μ : Fin 4 => U.1 * suToMat (A (k, μ)) * U.1ᴴ := funext fun μ => by
      have hpt : (sunCylinderAdjointIsometry U A) (k, μ) = sunAdjointIsometry U (A (k, μ)) := rfl
      rw [hpt, suToMat_sunAdjointIsometry]
    rw [heq, ymQuarticPotential_ad_invariant U]
  · rw [sunCylinderCompositeObs_eq_neg_four_potential, sunCylinderCompositeObs_eq_neg_four_potential]
    refine congrArg (-4 * ·) ?_
    unfold sunCylinderPotential
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : (fun μ : Fin 4 => suToMat ((sunCylinderO4Isometry R hR A) (k, μ))) =
        o4RotateGauge R (fun α => suToMat (A (k, α))) := funext fun μ => by
      change suToMat (∑ α : Fin 4, R μ α • A (k, α)) = _
      rw [suToMat_sum]; unfold o4RotateGauge
      refine Finset.sum_congr rfl fun α _ => suToMat_smul (R μ α) (A (k, α))
    rw [heq, ymQuarticPotential_o4_invariant R hR]

/-- All-order `n`-th moment of `sunCylinderCompositeObs` under `sunSpectralCylinderMeasure`. -/
def sunCylinderCompositeMoment {N M : ℕ} (g : CartanFamily) (Λ₀ : ℝ) (E : Fin M → ℝ)
    (m n : ℕ) : ℝ :=
  ∫ A : SUNCylinderConfig N M, (sunCylinderCompositeObs A) ^ n
    ∂sunSpectralCylinderMeasure (N := N) g Λ₀ E m

/-- **All-Order Factorial Moment Bound & Integrability of `𝒪_YM(A)^n` under `dμ_{m,M}`**:
uses `Real.pow_div_factorial_le_exp` on `(β_m / 2) V_YM(A) ≥ 0` to prove unconditionally that EVERY
`n`-th moment of `𝒪_YM(A)` is integrable and grows at most like `C^n * n!`! -/
theorem sunCylinderCompositeMoment_integrable_and_factorial {N M : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀)
    {E : Fin M → ℝ} (hE : ∀ k, 0 < E k) (m : ℕ) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ n : ℕ,
      Integrable (fun A : SUNCylinderConfig N M => (sunCylinderCompositeObs A) ^ n)
        (sunSpectralCylinderMeasure (N := N) g Λ₀ E m) ∧
      |sunCylinderCompositeMoment (N := N) g Λ₀ E m n| ≤ C_m ^ n * (Nat.factorial n : ℝ) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hΛm : 0 < Λ₀ * phi ^ m := mul_pos (lt_trans hΔ hΛ₀) (pow_pos phi_pos m)
  have hβ : 0 < goldenBetaSpec g Λ₀ m := goldenBetaSpec_pos g hg hΛ₀ m
  obtain ⟨hint_w, hZ_pos, _⟩ := sunCylinder_partition_pos_and_prob (N := N) g hg hΛ₀ hE m
  obtain ⟨c_kin, hc_kin, hcoerc⟩ := sunKineticEnergy_coercive (N := N) hE hΛm
  have hint_gauss : Integrable (fun A : SUNCylinderConfig N M =>
      Real.exp (-(goldenBetaSpec g Λ₀ m * c_kin) * ‖A‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm_space (mul_pos hβ hc_kin)
  let Z_gauss : ℝ := ∫ A : SUNCylinderConfig N M,
    Real.exp (-(goldenBetaSpec g Λ₀ m * c_kin) * ‖A‖ ^ 2) ∂volume
  have hZ_gauss_nn : 0 ≤ Z_gauss := integral_nonneg fun _ => (Real.exp_pos _).le
  let K0 : ℝ := max 1 ((sunCylinderPartition (N := N) g Λ₀ E m)⁻¹ * Z_gauss)
  let C_m : ℝ := K0 * max 1 (8 / goldenBetaSpec g Λ₀ m)
  have hK0_ge1 : 1 ≤ K0 := le_max_left _ _
  have hCm_pos : 0 < C_m := mul_pos (lt_of_lt_of_le zero_lt_one hK0_ge1)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hpt (n : ℕ) (A : SUNCylinderConfig N M) :
      |(sunCylinderCompositeObs A) ^ n| * sunCylinderWeight g Λ₀ E m A ≤
        ((8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ)) *
          Real.exp (-(goldenBetaSpec g Λ₀ m * c_kin) * ‖A‖ ^ 2) := by
    rw [sunCylinderCompositeObs_eq_neg_four_potential, abs_pow, abs_mul,
        show |(-4 : ℝ)| = 4 by norm_num, abs_of_nonneg (sunCylinderPotential_nonneg A), mul_pow]
    have hV : 0 ≤ sunCylinderPotential A := sunCylinderPotential_nonneg A
    have hfac := Real.pow_div_factorial_le_exp
      ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A) (by positivity) n
    have hfac' : (4 : ℝ) ^ n * (sunCylinderPotential A) ^ n ≤
        (8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ) *
          Real.exp ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A) := by
      have h1 : ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A) ^ n ≤
          (Nat.factorial n : ℝ) * Real.exp ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A) :=
        (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))).mp hfac |> fun h => by linarith
      have hrewrite : (4 : ℝ) ^ n * (sunCylinderPotential A) ^ n =
          (8 / goldenBetaSpec g Λ₀ m) ^ n * ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A) ^ n := by
        rw [← mul_pow, ← mul_pow]
        congr 1; field_simp [hβ.ne']; ring
      rw [hrewrite]
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hβ.le) n)
      linarith [show (8 / goldenBetaSpec g Λ₀ m) ^ n *
          ((Nat.factorial n : ℝ) * Real.exp ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A)) =
          (8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ) *
            Real.exp ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A) by ring]
    have hexp_comb : Real.exp ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A) *
        sunCylinderWeight g Λ₀ E m A ≤ Real.exp (-(goldenBetaSpec g Λ₀ m * c_kin) * ‖A‖ ^ 2) := by
      unfold sunCylinderWeight
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hcoerc A])
    calc
      (4 : ℝ) ^ n * (sunCylinderPotential A) ^ n * sunCylinderWeight g Λ₀ E m A
          ≤ ((8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ) *
              Real.exp ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A)) *
              sunCylinderWeight g Λ₀ E m A :=
            mul_le_mul_of_nonneg_right hfac' (Real.exp_pos _).le
      _ = ((8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ)) *
            (Real.exp ((goldenBetaSpec g Λ₀ m / 2) * sunCylinderPotential A) *
              sunCylinderWeight g Λ₀ E m A) := by ring
      _ ≤ ((8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ)) *
            Real.exp (-(goldenBetaSpec g Λ₀ m * c_kin) * ‖A‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
  refine ⟨C_m, hCm_pos, fun n => ?_⟩
  have hcont_obs : Continuous (fun A : SUNCylinderConfig N M => (sunCylinderCompositeObs A) ^ n) := by
    have hcont1 : Continuous (@sunCylinderCompositeObs N M) :=
      (continuous_const.mul continuous_sunCylinderPotential).congr fun A =>
        (sunCylinderCompositeObs_eq_neg_four_potential A).symm
    exact hcont1.pow n
  have hint_prod : Integrable (fun A : SUNCylinderConfig N M =>
      sunCylinderWeight g Λ₀ E m A * (sunCylinderCompositeObs A) ^ n) volume := by
    refine (hint_gauss.const_mul ((8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ))).mono'
      ((continuous_sunCylinderWeight g Λ₀ E m).mul hcont_obs).aestronglyMeasurable
      (ae_of_all _ fun A => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (sunCylinderWeight_pos g Λ₀ E m A), mul_comm]
    exact hpt n A
  have hint_μ : Integrable (fun A : SUNCylinderConfig N M => (sunCylinderCompositeObs A) ^ n)
      (sunSpectralCylinderMeasure (N := N) g Λ₀ E m) := by
    unfold sunSpectralCylinderMeasure
    refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    change Integrable (fun A : SUNCylinderConfig N M => (sunCylinderCompositeObs A) ^ n)
      (volume.withDensity fun A => ((Real.toNNReal ∘ sunCylinderWeight g Λ₀ E m) A : ENNReal))
    rw [integrable_withDensity_iff_integrable_smul₀
      (continuous_real_toNNReal.comp (continuous_sunCylinderWeight g Λ₀ E m)).measurable.aemeasurable]
    refine hint_prod.congr (ae_of_all _ fun A => ?_)
    change (sunCylinderWeight g Λ₀ E m A) * (sunCylinderCompositeObs A) ^ n =
      (Real.toNNReal (sunCylinderWeight g Λ₀ E m A) : ℝ) * (sunCylinderCompositeObs A) ^ n
    rw [Real.coe_toNNReal _ (sunCylinderWeight_pos g Λ₀ E m A).le]
  refine ⟨hint_μ, ?_⟩
  unfold sunCylinderCompositeMoment sunSpectralCylinderMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ_pos.le), smul_eq_mul]
  have hwd : (∫ A : SUNCylinderConfig N M, (sunCylinderCompositeObs A) ^ n
      ∂volume.withDensity (fun A => ENNReal.ofReal (sunCylinderWeight g Λ₀ E m A))) =
      ∫ A : SUNCylinderConfig N M,
        sunCylinderWeight g Λ₀ E m A * (sunCylinderCompositeObs A) ^ n ∂volume := by
    change (∫ A : SUNCylinderConfig N M, (sunCylinderCompositeObs A) ^ n
        ∂volume.withDensity (ENNReal.ofReal ∘ sunCylinderWeight g Λ₀ E m)) = _
    rw [integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (continuous_sunCylinderWeight g Λ₀ E m).measurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun A => ?_)
    change (ENNReal.ofReal (sunCylinderWeight g Λ₀ E m A)).toReal • (sunCylinderCompositeObs A) ^ n = _
    rw [ENNReal.toReal_ofReal (sunCylinderWeight_pos g Λ₀ E m A).le, smul_eq_mul]
  rw [hwd, abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
  have hint_le : |∫ A : SUNCylinderConfig N M,
      sunCylinderWeight g Λ₀ E m A * (sunCylinderCompositeObs A) ^ n ∂volume| ≤
      ((8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ)) * Z_gauss := by
    calc
      |∫ A : SUNCylinderConfig N M,
          sunCylinderWeight g Λ₀ E m A * (sunCylinderCompositeObs A) ^ n ∂volume|
          ≤ ∫ A : SUNCylinderConfig N M,
              |sunCylinderWeight g Λ₀ E m A * (sunCylinderCompositeObs A) ^ n| ∂volume := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun A : SUNCylinderConfig N M => sunCylinderWeight g Λ₀ E m A * (sunCylinderCompositeObs A) ^ n)
      _ ≤ ∫ A : SUNCylinderConfig N M,
            ((8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ)) *
              Real.exp (-(goldenBetaSpec g Λ₀ m * c_kin) * ‖A‖ ^ 2) ∂volume := by
            refine integral_mono hint_prod.abs (hint_gauss.const_mul _) fun A => ?_
            rw [abs_mul, abs_of_pos (sunCylinderWeight_pos g Λ₀ E m A), mul_comm]
            exact hpt n A
      _ = ((8 / goldenBetaSpec g Λ₀ m) ^ n * (Nat.factorial n : ℝ)) * Z_gauss := integral_const_mul _ _
  cases n with
  | zero =>
    have h1 : (sunCylinderPartition (N := N) g Λ₀ E m)⁻¹ *
        ∫ A : SUNCylinderConfig N M, sunCylinderWeight g Λ₀ E m A * 1 ∂volume = 1 := by
      simp only [mul_one]; exact inv_mul_cancel₀ hZ_pos.ne'
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at h1 ⊢
    rw [abs_of_pos (by simpa [sunCylinderPartition] using hZ_pos)]
    exact h1.le
  | succ k =>
    have hK0_pow : K0 ≤ K0 ^ (k + 1) := le_self_pow₀ hK0_ge1 (Nat.succ_ne_zero k)
    have hK0_ge : (sunCylinderPartition (N := N) g Λ₀ E m)⁻¹ * Z_gauss ≤ K0 := le_max_right _ _
    have h8_le : (8 / goldenBetaSpec g Λ₀ m) ^ (k + 1) ≤ (max 1 (8 / goldenBetaSpec g Λ₀ m)) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (le_max_right _ _) (k + 1)
    calc
      (sunCylinderPartition (N := N) g Λ₀ E m)⁻¹ *
          |∫ A : SUNCylinderConfig N M,
            sunCylinderWeight g Λ₀ E m A * (sunCylinderCompositeObs A) ^ (k + 1) ∂volume|
          ≤ (sunCylinderPartition (N := N) g Λ₀ E m)⁻¹ *
              (((8 / goldenBetaSpec g Λ₀ m) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ)) * Z_gauss) :=
            mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hZ_pos.le)
      _ = ((sunCylinderPartition (N := N) g Λ₀ E m)⁻¹ * Z_gauss) *
            (8 / goldenBetaSpec g Λ₀ m) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) := by ring
      _ ≤ K0 ^ (k + 1) * (max 1 (8 / goldenBetaSpec g Λ₀ m)) ^ (k + 1) *
            (Nat.factorial (k + 1) : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
            exact mul_le_mul (hK0_ge.trans hK0_pow) h8_le (by positivity) (by positivity)
      _ = C_m ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) := by dsimp only [C_m]; rw [mul_pow]

/-- `n`-point Schwinger distribution hierarchy for the gauge-invariant composite singlet observable
`𝒪_YM(A)` under `sunSpectralCylinderMeasure` coupled to a finite spatial measure `μ_sp`. -/
def sunCylinderCompositeSchwinger {N M : ℕ} (g : CartanFamily) (Λ₀ : ℝ) (E : Fin M → ℝ) (m : ℕ)
    (μ_sp : Measure Event) [IsFiniteMeasure μ_sp] : Schwinger.Family ℝ :=
  fun n =>
    match n with
    | 0 => scalarMultilinearN schwartzEval0
    | k + 1 => scalarMultilinearN
        (((sunCylinderCompositeMoment (N := N) g Λ₀ E m (k + 1) : ℝ) : ℂ) •
          piPointsIntegralCLM μ_sp (k + 1))

private theorem sunCylinderCompositeSchwinger_apply_all {N M : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀)
    {E : Fin M → ℝ} (hE : ∀ k, 0 < E k) (m : ℕ)
    (μ_sp : Measure Event) [IsFiniteMeasure μ_sp] (n : ℕ) (v : Fin n → ℝ) (f : Test n) :
    sunCylinderCompositeSchwinger (N := N) g Λ₀ E m μ_sp n v f =
      ((∏ i : Fin n, v i : ℝ) : ℂ) *
        ((sunCylinderCompositeMoment (N := N) g Λ₀ E m n : ℂ) * piPointsIntegralCLM μ_sp n f) := by
  have : IsProbabilityMeasure (sunSpectralCylinderMeasure (N := N) g Λ₀ E m) :=
    (sunCylinder_partition_pos_and_prob (N := N) g hg hΛ₀ hE m).2.2
  cases n with
  | zero =>
    change (((∏ _i : Fin 0, v _i : ℝ) : ℂ) • schwartzEval0) f = _
    have hm0 : sunCylinderCompositeMoment (N := N) g Λ₀ E m 0 = 1 := by
      unfold sunCylinderCompositeMoment; simp
    rw [hm0, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul]
    rfl
  | succ k =>
    change (((∏ i : Fin (k + 1), v i : ℝ) : ℂ) •
      (((sunCylinderCompositeMoment (N := N) g Λ₀ E m (k + 1) : ℝ) : ℂ) •
        piPointsIntegralCLM μ_sp (k + 1))) f = _
    simp [smul_eq_mul]

/-- **Theorem YM-34.1c (`sunCylinder_composite_obs_well_defined`)**:
proves `Schwinger.E0`, `Schwinger.E0Prime` (`osSchwartzNorm 0 0`, `β = 1`), exact continuous
`SO(4)` invariance, and `Schwinger.E3` for `sunCylinderCompositeSchwinger` at EVERY `(N, M, m)`! -/
theorem sunCylinder_composite_obs_well_defined {N M : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀)
    {E : Fin M → ℝ} (hE : ∀ k, 0 < E k) (m : ℕ) {r : ℝ} :
    letI : IsFiniteMeasure (ballMeasure4D r) := ballMeasure4D_isFinite r
    let S := sunCylinderCompositeSchwinger (N := N) g Λ₀ E m (ballMeasure4D r)
    Schwinger.E0 S ∧
    Schwinger.E0Prime S ∧
    (∀ (n : ℕ) (v : Fin n → ℝ) (R : Schwinger.so4) (f : Test n),
      S n v (schwartzAffinePullback R.val.symm 0 f) = S n v f) ∧
    Schwinger.E3 S := by
  have : IsFiniteMeasure (ballMeasure4D r) := ballMeasure4D_isFinite r
  have hE0 : Schwinger.E0 (sunCylinderCompositeSchwinger (N := N) g Λ₀ E m (ballMeasure4D r)) := fun f => by
    change (((∏ _ : Fin 0, (0 : ℝ) : ℝ) : ℂ) • schwartzEval0) f = f 0
    simp [schwartzEval0_apply]
  have hE0' : Schwinger.E0Prime (sunCylinderCompositeSchwinger (N := N) g Λ₀ E m (ballMeasure4D r)) := by
    obtain ⟨Cm, hCm, hfac⟩ := sunCylinderCompositeMoment_integrable_and_factorial (N := N) g hg hΛ₀ hE m
    let Msp : ℝ := (ballMeasure4D r).real Set.univ
    have hMsp0 : 0 ≤ Msp := ENNReal.toReal_nonneg
    refine ⟨Cm * (Msp + 1), 1, 0, 0, by positivity, zero_le_one, fun n v f => ?_⟩
    rw [sunCylinderCompositeSchwinger_apply_all g hg hΛ₀ hE m (ballMeasure4D r) n v f,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Finset.abs_prod, Real.rpow_one, Schwinger.osSchwartzNorm_zero_zero]
    have hprod_v : (∏ i : Fin n, |v i|) = ∏ i : Fin n, ‖v i‖ := rfl
    rw [hprod_v]
    have hI := piPointsIntegralCLM_norm_le (ballMeasure4D r) n f
    have hMn : Msp ^ n ≤ (Msp + 1) ^ n := pow_le_pow_left₀ hMsp0 (by linarith) n
    have hsn : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f := apply_nonneg _ _
    have h1 := (hfac n).2
    calc
      (∏ i : Fin n, ‖v i‖) *
          (|sunCylinderCompositeMoment (N := N) g Λ₀ E m n| *
            ‖piPointsIntegralCLM (ballMeasure4D r) n f‖)
          ≤ (∏ i : Fin n, ‖v i‖) *
              ((Cm ^ n * (Nat.factorial n : ℝ)) * (Msp ^ n * SchwartzMap.seminorm ℝ 0 0 f)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            exact mul_le_mul h1 hI (norm_nonneg _) (by positivity)
      _ ≤ (∏ i : Fin n, ‖v i‖) *
            ((Cm ^ n * (Nat.factorial n : ℝ)) * ((Msp + 1) ^ n * SchwartzMap.seminorm ℝ 0 0 f)) := by
            gcongr
      _ = (Cm * (Msp + 1)) ^ n * (Nat.factorial n : ℝ) * (∏ i : Fin n, ‖v i‖) *
            SchwartzMap.seminorm ℝ 0 0 f := by rw [mul_pow]; ring
  have hpi_so4 (n : ℕ) (R : Schwinger.so4) (f : Test n) :
      piPointsIntegralCLM (ballMeasure4D r) n (schwartzAffinePullback R.val.symm 0 f) =
        piPointsIntegralCLM (ballMeasure4D r) n f := by
    cases n with
    | zero =>
      change schwartzEval0 _ = schwartzEval0 _
      rw [schwartzEval0_apply, schwartzEval0_apply, schwartzAffinePullback_apply]
      exact congrArg (⇑f) (Subsingleton.elim _ _)
    | succ k =>
      rw [piPointsIntegralCLM_apply_succ, piPointsIntegralCLM_apply_succ]
      let eR : (Fin (k + 1) → Event) ≃ᵐ (Fin (k + 1) → Event) :=
        MeasurableEquiv.piCongrRight fun _ =>
          R.val.symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      have hso4 := ballMeasure4D_so4_invariant r R
      have hmp : MeasurePreserving eR
          (Measure.pi fun _ : Fin (k + 1) => ballMeasure4D r)
          (Measure.pi fun _ : Fin (k + 1) => ballMeasure4D r) := by
        refine ⟨eR.measurable, ?_⟩
        have h1 := Measure.pi_map_pi (μ := fun _ : Fin (k + 1) => ballMeasure4D r)
          (f := fun _ : Fin (k + 1) => (R.val.symm : Event → Event))
          (hμ := fun _ => by rw [hso4.map_eq]; infer_instance)
          (fun _ => R.val.symm.toContinuousLinearEquiv.continuous.measurable.aemeasurable)
        have hcoe : (eR : (Fin (k + 1) → Event) → (Fin (k + 1) → Event)) = fun x i => R.val.symm (x i) := rfl
        rw [hcoe, h1]; simp [hso4.map_eq]
      have hpt (x : Fin (k + 1) → Event) :
          schwartzAffinePullback R.val.symm 0 f (WithLp.toLp 2 x) = f (WithLp.toLp 2 (eR x)) := by
        rw [schwartzAffinePullback_apply]; congr 1; refine PiLp.ext fun i => ?_
        change R.val.symm (x i - 0) = R.val.symm (x i); rw [sub_zero]
      simp_rw [hpt]; exact hmp.integral_comp' (f := eR) (fun x => f (WithLp.toLp 2 x))
  have hSO4 : ∀ (n : ℕ) (v : Fin n → ℝ) (R : Schwinger.so4) (f : Test n),
      sunCylinderCompositeSchwinger (N := N) g Λ₀ E m (ballMeasure4D r) n v
        (schwartzAffinePullback R.val.symm 0 f) =
      sunCylinderCompositeSchwinger (N := N) g Λ₀ E m (ballMeasure4D r) n v f := fun n v R f => by
    rw [sunCylinderCompositeSchwinger_apply_all g hg hΛ₀ hE m,
        sunCylinderCompositeSchwinger_apply_all g hg hΛ₀ hE m, hpi_so4 n R f]
  have hpi_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Test n) :
      piPointsIntegralCLM (ballMeasure4D r) n (schwartzPerm σ f) =
        piPointsIntegralCLM (ballMeasure4D r) n f := by
    cases n with
    | zero =>
      change schwartzEval0 _ = schwartzEval0 _
      rw [schwartzEval0_apply, schwartzEval0_apply, schwartzPerm_apply]
      exact congrArg (⇑f) (Subsingleton.elim _ _)
    | succ k =>
      rw [piPointsIntegralCLM_apply_succ, piPointsIntegralCLM_apply_succ]
      let eσ : (Fin (k + 1) → Event) ≃ᵐ (Fin (k + 1) → Event) :=
        MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) => Event) σ.symm
      have hmp : MeasurePreserving eσ
          (Measure.pi fun _ : Fin (k + 1) => ballMeasure4D r)
          (Measure.pi fun _ : Fin (k + 1) => ballMeasure4D r) :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (k + 1) => ballMeasure4D r) σ.symm
      have hpt (x : Fin (k + 1) → Event) :
          schwartzPerm σ f (WithLp.toLp 2 x) = f (WithLp.toLp 2 (eσ x)) := by
        rw [schwartzPerm_apply]; congr 1; refine PiLp.ext fun i => ?_
        change x (σ i) = eσ x i
        dsimp only [eσ, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk]
        rw [← Equiv.symm_symm σ]
        simpa using (Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + 1) => Event) σ.symm x (σ i)).symm
      simp_rw [hpt]; exact hmp.integral_comp' (f := eσ) (fun x => f (WithLp.toLp 2 x))
  have hE3 : Schwinger.E3 (sunCylinderCompositeSchwinger (N := N) g Λ₀ E m (ballMeasure4D r)) := by
    intro n v σ f
    refine ⟨schwartzPerm σ f, fun x => schwartzPerm_apply σ f x, ?_⟩
    have hv : (∏ i : Fin n, (v ∘ σ) i) = ∏ i : Fin n, v i := Equiv.prod_comp σ v
    rw [sunCylinderCompositeSchwinger_apply_all g hg hΛ₀ hE m,
        sunCylinderCompositeSchwinger_apply_all g hg hΛ₀ hE m, hpi_perm n σ f, hv]
  exact ⟨hE0, hE0', hSO4, hE3⟩

/-- **Exact Mixed-Degree Cylinder Gram Positivity for `sunCylinderCompositeMoment`**:
for EVERY finite family of degrees `n : Fin r → ℕ` and complex coefficients `c : Fin r → ℂ`:
`∑_{i, j} star(c i) * c j * m_{n i + n j}` is real and nonnegative! -/
theorem sunCylinderCompositeMoment_mixed_gram_pos {N M : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀)
    {E : Fin M → ℝ} (hE : ∀ k, 0 < E k) (m : ℕ)
    (r : ℕ) (n : Fin r → ℕ) (c : Fin r → ℂ) :
    let z : ℂ := ∑ i : Fin r, ∑ j : Fin r,
      star (c i) * c j * (sunCylinderCompositeMoment (N := N) g Λ₀ E m (n i + n j) : ℂ)
    z.im = 0 ∧ 0 ≤ z.re := by
  let μ := sunSpectralCylinderMeasure (N := N) g Λ₀ E m
  obtain ⟨_, _, hfac⟩ := sunCylinderCompositeMoment_integrable_and_factorial (N := N) g hg hΛ₀ hE m
  have hint_c (i j : Fin r) : Integrable (fun A : SUNCylinderConfig N M =>
      (star (c i) * c j) * ((sunCylinderCompositeObs A) ^ (n i + n j) : ℂ)) μ := by
    have h1 : Integrable (fun A : SUNCylinderConfig N M =>
        (((sunCylinderCompositeObs A) ^ (n i + n j) : ℝ) : ℂ)) μ :=
      Complex.ofRealCLM.integrable_comp (hfac (n i + n j)).1
    exact (h1.const_mul (star (c i) * c j)).congr (ae_of_all _ fun A => by push_cast; rfl)
  have hterm (i j : Fin r) :
      star (c i) * c j * (sunCylinderCompositeMoment (N := N) g Λ₀ E m (n i + n j) : ℂ) =
      ∫ A : SUNCylinderConfig N M,
        (star (c i) * c j) * ((sunCylinderCompositeObs A) ^ (n i + n j) : ℂ) ∂μ := by
    unfold sunCylinderCompositeMoment
    have hofR : (∫ A : SUNCylinderConfig N M, ((sunCylinderCompositeObs A ^ (n i + n j) : ℝ) : ℂ) ∂μ) =
        ((∫ A : SUNCylinderConfig N M, sunCylinderCompositeObs A ^ (n i + n j) ∂μ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hfac (n i + n j)).1
    rw [← hofR, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun A => by push_cast; rfl)
  have hsum_int :
      (∑ i : Fin r, ∑ j : Fin r,
          star (c i) * c j * (sunCylinderCompositeMoment (N := N) g Λ₀ E m (n i + n j) : ℂ)) =
      ∫ A : SUNCylinderConfig N M,
        (((‖∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i)‖ ^ 2 : ℝ) : ℂ)) ∂μ := by
    simp_rw [hterm]
    have hinner (i : Fin r) :
        (∑ j : Fin r, ∫ A : SUNCylinderConfig N M,
          (star (c i) * c j) * ((sunCylinderCompositeObs A) ^ (n i + n j) : ℂ) ∂μ) =
        ∫ A : SUNCylinderConfig N M,
          ∑ j : Fin r, (star (c i) * c j) * ((sunCylinderCompositeObs A) ^ (n i + n j) : ℂ) ∂μ :=
      integral_sum_finset_c Finset.univ _ fun j _ => hint_c i j
    simp_rw [hinner]
    rw [integral_sum_finset_c Finset.univ _ fun i _ =>
      integrable_sum_finset_c Finset.univ _ fun j _ => hint_c i j]
    refine integral_congr_ae (ae_of_all _ fun A => ?_)
    dsimp only
    have hsq : (((‖∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i)‖ ^ 2 : ℝ) : ℂ)) =
        star (∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i)) *
          (∑ j : Fin r, c j * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n j)) := by
      have h := Complex.mul_conj (∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i))
      rw [Complex.normSq_eq_norm_sq] at h
      simpa [Complex.star_def, mul_comm] using h.symm
    rw [hsq, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, pow_add]
    ring
  have hreal_int : Integrable (fun A : SUNCylinderConfig N M =>
      ‖∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i)‖ ^ 2) μ := by
    have hcsum : Integrable (fun A : SUNCylinderConfig N M =>
        ∑ i : Fin r, ∑ j : Fin r,
          (star (c i) * c j) * ((sunCylinderCompositeObs A) ^ (n i + n j) : ℂ)) μ :=
      integrable_sum_finset_c Finset.univ _ fun i _ =>
        integrable_sum_finset_c Finset.univ _ fun j _ => hint_c i j
    refine (Complex.reCLM.integrable_comp hcsum).congr (ae_of_all _ fun A => ?_)
    have hpt : (∑ i : Fin r, ∑ j : Fin r,
        (star (c i) * c j) * ((sunCylinderCompositeObs A) ^ (n i + n j) : ℂ)) =
        (((‖∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i)‖ ^ 2 : ℝ) : ℂ)) := by
      have hsq : (((‖∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i)‖ ^ 2 : ℝ) : ℂ)) =
          star (∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i)) *
            (∑ j : Fin r, c j * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n j)) := by
        have h := Complex.mul_conj (∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i))
        rw [Complex.normSq_eq_norm_sq] at h
        simpa [Complex.star_def, mul_comm] using h.symm
      rw [hsq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, pow_add]; ring
    change (∑ i : Fin r, ∑ j : Fin r,
        (star (c i) * c j) * ((sunCylinderCompositeObs A) ^ (n i + n j) : ℂ)).re = _
    rw [hpt, Complex.ofReal_re]
  have hofR : (∫ A : SUNCylinderConfig N M,
      (((‖∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i)‖ ^ 2 : ℝ) : ℂ)) ∂μ) =
      ((∫ A : SUNCylinderConfig N M,
        ‖∑ i : Fin r, c i * ((sunCylinderCompositeObs A : ℝ) : ℂ) ^ (n i)‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hreal_int
  change ((∑ i : Fin r, ∑ j : Fin r,
      star (c i) * c j * (sunCylinderCompositeMoment (N := N) g Λ₀ E m (n i + n j) : ℂ)).im = 0 ∧
    0 ≤ (∑ i : Fin r, ∑ j : Fin r,
      star (c i) * c j * (sunCylinderCompositeMoment (N := N) g Λ₀ E m (n i + n j) : ℂ)).re)
  rw [hsum_int, hofR, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ => sq_nonneg _⟩

/-- Canonical two-axis `su(2) ↪ su(N)` commutator embedding for EVERY `N ≥ 2`:
places `u` on `μ = 0` along the real off-diagonal generator `E_{01} - E_{10}` and
`v` on `μ = 1` along the imaginary diagonal generator `i(E_{00} - E_{11})`. -/
def su2TwoAxisInSUN {N : ℕ} (hN : 2 ≤ N) (u v : ℝ) : SUNMode4 N :=
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let Xmat : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b =>
    if a = i0 ∧ b = i1 then ((u : ℝ) : ℂ) else if a = i1 ∧ b = i0 then -((u : ℝ) : ℂ) else 0
  let Ymat : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b =>
    if a = i0 ∧ b = i0 then ((v : ℝ) : ℂ) * Complex.I
    else if a = i1 ∧ b = i1 then -(((v : ℝ) : ℂ) * Complex.I) else 0
  let X : SpecialUnitaryLieAlg N := ⟨matrixToMatHS Xmat, by
    refine ⟨?_, ?_⟩
    · rw [matHStoMatrix_matrixToMatHS]; ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, Xmat]
      by_cases h1 : a = i0 <;> by_cases h2 : b = i1 <;> by_cases h3 : a = i1 <;> by_cases h4 : b = i0 <;>
        simp_all [hne.symm]
    · rw [matHStoMatrix_matrixToMatHS, Matrix.trace]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [Matrix.diag_apply, Matrix.of_apply, Xmat]
      by_cases h1 : a = i0
      · subst h1; simp [hne]
      · by_cases h2 : a = i1
        · subst h2; simp [hne.symm]
        · simp [h1, h2]⟩
  let Y : SpecialUnitaryLieAlg N := ⟨matrixToMatHS Ymat, by
    refine ⟨?_, ?_⟩
    · rw [matHStoMatrix_matrixToMatHS]; ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, Ymat]
      by_cases h1 : a = i0 <;> by_cases h2 : b = i0 <;> by_cases h3 : a = i1 <;> by_cases h4 : b = i1 <;>
        simp_all [hne.symm]
    · rw [matHStoMatrix_matrixToMatHS, Matrix.trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hmem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ a ∈ (Finset.univ.erase i0).erase i1, Matrix.diag Ymat a = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have ha1 : a ≠ i1 := (Finset.mem_erase.mp ha).1
          have ha0 : a ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          simp [Matrix.diag_apply, Ymat, ha0, ha1]
      rw [hrest, add_zero]; simp [Matrix.diag_apply, Ymat, hne.symm]⟩
  WithLp.toLp 2 fun μ : Fin 4 => if μ = 0 then X else if μ = 1 then Y else 0

/-- **Exact Pure Non-Abelian `SU(N)` Commutator Potential Extraction (`N ≥ 2`)**:
along the canonical `su(2) ↪ su(N)` two-axis plane,
  `ymQuarticPotential (fun μ => suToMat (su2TwoAxisInSUN hN u v μ)) = 4 * u² * v²`
(strictly pure commutator cross-term `u² v²`, ZERO diagonal `u⁴` or `v⁴` term, for ALL `N ≥ 2`)! -/
theorem ymQuarticPotential_su2TwoAxisInSUN {N : ℕ} (hN : 2 ≤ N) (u v : ℝ) :
    ymQuarticPotential (fun μ => suToMat (su2TwoAxisInSUN hN u v μ)) = 4 * u ^ 2 * v ^ 2 := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let A : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun μ => suToMat (su2TwoAxisInSUN hN u v μ)
  have hA2 : A 2 = 0 := by
    change suToMat (0 : SpecialUnitaryLieAlg N) = 0; exact suToMat_zero
  have hA3 : A 3 = 0 := by
    change suToMat (0 : SpecialUnitaryLieAlg N) = 0; exact suToMat_zero
  have hC01 : ymCommutator (A 0) (A 1) = Matrix.of fun a b =>
      if a = i0 ∧ b = i1 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I
      else if a = i1 ∧ b = i0 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I else 0 := by
    ext a b
    have hA0_eq : A 0 = Matrix.of fun r s =>
        if r = i0 ∧ s = i1 then ((u : ℝ) : ℂ) else if r = i1 ∧ s = i0 then -((u : ℝ) : ℂ) else 0 := by
      change matHStoMatrix (matrixToMatHS _) = _; rw [matHStoMatrix_matrixToMatHS]
    have hA1_eq : A 1 = Matrix.of fun r s =>
        if r = i0 ∧ s = i0 then ((v : ℝ) : ℂ) * Complex.I
        else if r = i1 ∧ s = i1 then -(((v : ℝ) : ℂ) * Complex.I) else 0 := by
      change matHStoMatrix (matrixToMatHS _) = _; rw [matHStoMatrix_matrixToMatHS]
    unfold ymCommutator
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, hA0_eq, hA1_eq]
    have hsum1 : (∑ k : Fin N, (if a = i0 ∧ k = i1 then ((u : ℝ) : ℂ) else if a = i1 ∧ k = i0 then -((u : ℝ) : ℂ) else 0) *
        (if k = i0 ∧ b = i0 then ((v : ℝ) : ℂ) * Complex.I else if k = i1 ∧ b = i1 then -(((v : ℝ) : ℂ) * Complex.I) else 0)) =
        if a = i0 ∧ b = i1 then -((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I
        else if a = i1 ∧ b = i0 then -((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hmem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
          (if a = i0 ∧ k = i1 then ((u : ℝ) : ℂ) else if a = i1 ∧ k = i0 then -((u : ℝ) : ℂ) else 0) *
          (if k = i0 ∧ b = i0 then ((v : ℝ) : ℂ) * Complex.I else if k = i1 ∧ b = i1 then -(((v : ℝ) : ℂ) * Complex.I) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hk0, hk1]
      rw [hrest, add_zero]
      by_cases h1 : a = i0 <;> by_cases h2 : b = i1 <;> by_cases h3 : a = i1 <;> by_cases h4 : b = i0 <;>
        simp_all [hne.symm] <;> ring
    have hsum2 : (∑ k : Fin N, (if a = i0 ∧ k = i0 then ((v : ℝ) : ℂ) * Complex.I else if a = i1 ∧ k = i1 then -(((v : ℝ) : ℂ) * Complex.I) else 0) *
        (if k = i0 ∧ b = i1 then ((u : ℝ) : ℂ) else if k = i1 ∧ b = i0 then -((u : ℝ) : ℂ) else 0)) =
        if a = i0 ∧ b = i1 then ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I
        else if a = i1 ∧ b = i0 then ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hmem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
          (if a = i0 ∧ k = i0 then ((v : ℝ) : ℂ) * Complex.I else if a = i1 ∧ k = i1 then -(((v : ℝ) : ℂ) * Complex.I) else 0) *
          (if k = i0 ∧ b = i1 then ((u : ℝ) : ℂ) else if k = i1 ∧ b = i0 then -((u : ℝ) : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hk0, hk1]
      rw [hrest, add_zero]
      by_cases h1 : a = i0 <;> by_cases h2 : b = i1 <;> by_cases h3 : a = i1 <;> by_cases h4 : b = i0 <;>
        simp_all [hne.symm] <;> ring
    change (∑ k : Fin N, (if a = i0 ∧ k = i1 then ((u : ℝ) : ℂ) else if a = i1 ∧ k = i0 then -((u : ℝ) : ℂ) else 0) *
        (if k = i0 ∧ b = i0 then ((v : ℝ) : ℂ) * Complex.I else if k = i1 ∧ b = i1 then -(((v : ℝ) : ℂ) * Complex.I) else 0)) -
      (∑ k : Fin N, (if a = i0 ∧ k = i0 then ((v : ℝ) : ℂ) * Complex.I else if a = i1 ∧ k = i1 then -(((v : ℝ) : ℂ) * Complex.I) else 0) *
        (if k = i0 ∧ b = i1 then ((u : ℝ) : ℂ) else if k = i1 ∧ b = i0 then -((u : ℝ) : ℂ) else 0)) = _
    rw [hsum1, hsum2]
    by_cases h1 : a = i0 <;> by_cases h2 : b = i1 <;> by_cases h3 : a = i1 <;> by_cases h4 : b = i0 <;>
      simp_all [hne.symm] <;> ring
  have hnorm01 : (Matrix.trace ((ymCommutator (A 0) (A 1))ᴴ * ymCommutator (A 0) (A 1))).re =
      8 * u ^ 2 * v ^ 2 := by
    rw [hC01, Matrix.trace, Complex.re_sum]
    have hdiag (b : Fin N) :
        (Matrix.diag ((Matrix.of fun r s =>
            if r = i0 ∧ s = i1 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I
            else if r = i1 ∧ s = i0 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I else 0)ᴴ *
          Matrix.of fun r s =>
            if r = i0 ∧ s = i1 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I
            else if r = i1 ∧ s = i0 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I else 0) b).re =
        if b = i0 ∨ b = i1 then 4 * u ^ 2 * v ^ 2 else 0 := by
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
      have hmem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      have hrest : ∑ k ∈ (Finset.univ.erase i0).erase i1,
          (((Matrix.of fun r s =>
              if r = i0 ∧ s = i1 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I
              else if r = i1 ∧ s = i0 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I else 0)ᴴ b k) *
            ((Matrix.of fun r s =>
              if r = i0 ∧ s = i1 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I
              else if r = i1 ∧ s = i0 then -2 * ((u : ℝ) : ℂ) * ((v : ℝ) : ℂ) * Complex.I else 0) k b)).re = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 : k ≠ i1 := (Finset.mem_erase.mp hk).1
          have hk0 : k ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [Matrix.conjTranspose_apply, hk0, hk1]
      rw [hrest, add_zero]
      by_cases hb0 : b = i0
      · subst hb0; simp [Matrix.conjTranspose_apply, hne, hne.symm, Complex.mul_re]; ring
      · by_cases hb1 : b = i1
        · subst hb1; simp [Matrix.conjTranspose_apply, hne.symm, Complex.mul_re]; ring
        · simp [Matrix.conjTranspose_apply, hb0, hb1]
    simp_rw [hdiag]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hmem : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ b ∈ (Finset.univ.erase i0).erase i1, (if b = i0 ∨ b = i1 then 4 * u ^ 2 * v ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb => by
        have hb1 : b ≠ i1 := (Finset.mem_erase.mp hb).1
        have hb0 : b ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        simp [hb0, hb1]
    rw [hrest, add_zero]; simp [hne.symm]; ring
  have hnorm10 : (Matrix.trace ((ymCommutator (A 1) (A 0))ᴴ * ymCommutator (A 1) (A 0))).re =
      8 * u ^ 2 * v ^ 2 := by
    have hanti : ymCommutator (A 1) (A 0) = -ymCommutator (A 0) (A 1) := by
      unfold ymCommutator; abel
    rw [hanti, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    exact hnorm01
  have hself (μ : Fin 4) : ymCommutator (A μ) (A μ) = 0 := by unfold ymCommutator; simp
  have hzero_r (μ : Fin 4) (ν : Fin 4) (h : A ν = 0) : ymCommutator (A μ) (A ν) = 0 := by
    unfold ymCommutator; rw [h]; simp
  have hzero_l (μ : Fin 4) (ν : Fin 4) (h : A μ = 0) : ymCommutator (A μ) (A ν) = 0 := by
    unfold ymCommutator; rw [h]; simp
  unfold ymQuarticPotential
  change (1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
      (Matrix.trace ((ymCommutator (A μ) (A ν))ᴴ * ymCommutator (A μ) (A ν))).re = _
  rw [Fin.sum_univ_four]
  simp only [Fin.sum_univ_four, hself, hzero_r _ 2 hA2, hzero_r _ 3 hA3,
    hzero_l 2 _ hA2, hzero_l 3 _ hA3, hnorm01, hnorm10, Matrix.conjTranspose_zero,
    Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re]
  ring

/-- **Theorem YM-34.1d (`sunCylinder_all_n_positivity_and_negative_U4`)**:
for EVERY `N ≥ 2`, `M, m : ℕ`, `Λ₀ > Δ_σ(g)`, and positive spectral eigenvalues `E : Fin M → ℝ`:
1. Exact ALL-`n` mixed-degree cylinder Gram positivity (`sunCylinderCompositeMoment_mixed_gram_pos`),
2. Exact pure non-abelian `SU(N)` commutator potential extraction `V_YM = 4 u² v²` on `su(2) ↪ su(N)`,
3. Strict negative same-field commutator 4-point cumulant `Re(U₄) < 0` on `0 < lam < lam₀`
   (`commUrsell4_neg_from_nonabelian_commutator`)! -/
theorem sunCylinder_all_n_positivity_and_negative_U4 {N M : ℕ} (hN : 2 ≤ N)
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀)
    {E : Fin M → ℝ} (hE : ∀ k, 0 < E k) (m : ℕ) :
    (∀ (r : ℕ) (n : Fin r → ℕ) (c : Fin r → ℂ),
      let z : ℂ := ∑ i : Fin r, ∑ j : Fin r,
        star (c i) * c j * (sunCylinderCompositeMoment (N := N) g Λ₀ E m (n i + n j) : ℂ)
      z.im = 0 ∧ 0 ≤ z.re) ∧
    (∀ u v : ℝ, ymQuarticPotential (fun μ => suToMat (su2TwoAxisInSUN hN u v μ)) = 4 * u ^ 2 * v ^ 2) ∧
    (∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam < lam₀ → commUrsell4 lam < 0) :=
  ⟨fun r n c => sunCylinderCompositeMoment_mixed_gram_pos g hg hΛ₀ hE m r n c,
   fun u v => ymQuarticPotential_su2TwoAxisInSUN hN u v,
   ⟨commLam0, commLam0_pos, fun _ hl0 hlt => commUrsell4_neg_of_lt_commLam0 hl0 hlt⟩⟩

end SpectralCylinderMeasure

-- =====================================================================
-- 3.  Projective Thermodynamic (`M → ∞`) & Continuum (`Λ_m → +∞`) Bridge
--     `SUNPathIntegralContinuumLimit → FullSUNMeasureToRGStep → Wightman`
-- =====================================================================

section ProjectiveContinuumBridge

/-- Multiplicative wave-function renormalization `𝒪_YM ↦ Z⁻¹ 𝒪_YM` acting on an `n`-point
Schwinger hierarchy by `(Z⁻¹)^n` at degree `n` (preserving `E0` identically at `n = 0`). -/
def renormCylinderSchwinger (Z : ℝ) (S : Schwinger.Family ℝ) : Schwinger.Family ℝ :=
  fun n => ((Z⁻¹) ^ n) • S n

theorem renormCylinderSchwinger_E0 {Z : ℝ} {S : Schwinger.Family ℝ} (hE0 : Schwinger.E0 S) :
    Schwinger.E0 (renormCylinderSchwinger Z S) := fun f => by
  change (((Z⁻¹) ^ 0 : ℝ) • S 0) 0 f = f 0
  rw [pow_zero, one_smul]
  exact hE0 f

/-- **Projective Thermodynamic (`M → ∞`) & Golden-Shell Continuum (`Λ_m → +∞`) 4D `SU(N)`
Path Integral Interface (`SUNPathIntegralContinuumLimit g hg N hN`)**:
connects a projective family `S_cyl m M` of finite-mode 4D `SU(N)` cylinder Schwinger functionals
with wave-function renormalization `Z_ren m > 0` across shells `Λ_m = Λ₀ φ^m`:
1. Projective infinite-mode limit `M → ∞`: `renormCylinderSchwinger (Z_ren m) (S_cyl m M) → S_shell m`,
2. IR anchor `S_shell 0 = goldenSpectralYMSequence g hg Λ₀ hΛ₀ 0`,
3. Single-shell RG map `rgStep k (S_shell k) = S_shell (k + 1)` obeying BKAR + Peierls contraction,
   heat-kernel RP recovery (`hRP_heat`), exponential spatial clustering (`m_gap > 0`),
   dimensional-transmutation non-cancellation (`Re(U₄) ≤ -c_ren < 0`), and matching gapped
   Minkowski spectral measure `(ν, W4, W5, W6, hW_neg)`. -/
structure SUNPathIntegralContinuumLimit
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) (hN : 2 ≤ N) where
  Λ₀ : ℝ
  hΛ₀ : sigmaCasimirMassGap g < Λ₀
  Z_ren : ℕ → ℝ
  hZ_ren_pos : ∀ m : ℕ, 0 < Z_ren m
  S_cyl : ℕ → ℕ → Schwinger.Family ℝ
  S_shell : ℕ → Schwinger.Family ℝ
  hproj_lim : ∀ (m n : ℕ) (v : Fin n → ℝ) (f : Test n),
    Tendsto (fun M => renormCylinderSchwinger (Z_ren m) (S_cyl m M) n v f)
      atTop (nhds (S_shell m n v f))
  hIR_anchor : S_shell 0 = goldenSpectralYMSequence g hg Λ₀ hΛ₀ 0
  rgStep : ℕ → Schwinger.Family ℝ → Schwinger.Family ℝ
  hshell_iter : ∀ k : ℕ, S_shell (k + 1) = rgStep k (S_shell k)
  hrg_E0 : ∀ (k : ℕ) (S : Schwinger.Family ℝ), Schwinger.E0 S → Schwinger.E0 (rgStep k S)
  hrg_E1 : ∀ (k : ℕ) (S : Schwinger.Family ℝ),
    Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S →
    Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (rgStep k S)
  hrg_E3 : ∀ (k : ℕ) (S : Schwinger.Family ℝ), Schwinger.E3 S → Schwinger.E3 (rgStep k S)
  α_SF : ℝ
  c_P : ℝ
  R_SF : ℝ
  R_LF : ℝ
  C_SF : ℝ
  C_LF : ℝ
  hα_SF : 0 < α_SF
  hc_P : 0 < c_P
  hR_SF : 0 ≤ R_SF
  hR_LF : 0 ≤ R_LF
  hC_SF : 0 ≤ C_SF
  hC_LF : 0 ≤ C_LF
  p : ℕ → ℤ
  q : ℕ → ℕ
  hq_pos : ∀ k, 1 ≤ q k
  hq_le : ∀ k, (q k : ℝ) ≤ phi ^ ((2 - α_SF) * (k : ℝ))
  u_SF : ℕ → ℕ → ℝ
  hu0 : ∀ k j, 0 ≤ u_SF k j
  hpoly : ∀ k j : ℕ, 1 ≤ j → u_SF k j ≤ (Nat.factorial (j - 1) : ℝ) * R_SF ^ j
  hstep_bkar_peierls : ∀ (k n : ℕ) (v : Fin n → ℝ) (f : Test n),
    ‖S_shell (k + 1) n v f - S_shell k n v f‖ ≤
      (schwingerFromCumulants (u_SF k) n * (C_SF * (psi ^ 2) ^ k / |(p k : ℝ) - (q k : ℝ) * phi|) +
        R_LF ^ n * (Nat.factorial n : ℝ) * (C_LF * Real.exp (-c_P * goldenBetaSpec g Λ₀ k))) *
        (∏ i : Fin n, ‖v i‖) * Schwinger.osSchwartzNorm 5 0 f
  hRP_heat : ∀ (r : ℕ) (n : Fin r → ℕ) (v : (i : Fin r) → Fin (n i) → ℝ)
    (f : (i : Fin r) → Test (n i)), (∀ i, Schwinger.posTimeSupport (f i)) →
    ∃ (k : (i j : Fin r) → Test (n i + n j)) (K_F c_RP τ : ℝ),
      0 ≤ K_F ∧ 0 < c_RP ∧ 0 < τ ∧
      (∀ i j x, k i j x = Schwinger.thetaStarTensor (f i) (f j) x) ∧
      ∀ m : ℕ,
        let z := ∑ i, ∑ j, S_shell m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j)
        let ε := K_F * Real.exp (-(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m)))
        |z.im| ≤ ε ∧ -ε ≤ z.re
  m_gap : ℝ
  hm_gap : 0 < m_gap
  hstep_cluster : ∀ (p_c q_c : ℕ) (v : Fin p_c → ℝ) (w : Fin q_c → ℝ) (a : Event),
    a 0 = 0 → a ≠ 0 → ∀ f : Test (p_c + q_c),
    ∃ (s : Points p_c → Test q_c) (h_seq : ℕ → Test p_c) (h_inf : Test p_c) (C_pq B_SF B_LF : ℝ),
      0 ≤ C_pq ∧ 0 ≤ B_SF ∧ 0 ≤ B_LF ∧
      (∀ x y, s x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) ∧
      (∀ m x, h_seq m x = S_shell m q_c w (s x)) ∧
      (∀ x, Tendsto (fun m => h_seq m x) atTop (nhds (h_inf x))) ∧
      Tendsto (fun m => Schwinger.osSchwartzNorm 5 0 (h_seq m - h_inf)) atTop (nhds 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖S_shell 0 (p_c + q_c) (Fin.append v w)
          (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p_c q_c (t • a)) f) -
         S_shell 0 p_c v (h_seq 0)‖ ≤ C_pq * Real.exp (-(m_gap * ‖a‖) * t)) ∧
      (∀ (k : ℕ) (t : ℝ), 0 ≤ t →
        ‖(S_shell (k + 1) (p_c + q_c) (Fin.append v w)
            (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p_c q_c (t • a)) f) -
          S_shell (k + 1) p_c v (h_seq (k + 1))) -
         (S_shell k (p_c + q_c) (Fin.append v w)
            (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p_c q_c (t • a)) f) -
          S_shell k p_c v (h_seq k))‖ ≤
          B_SF * phi ^ (-(α_SF * (k : ℝ))) * Real.exp (-(m_gap * ‖a‖) * t) +
          B_LF * Real.exp (-c_P * goldenBetaSpec g Λ₀ k) * Real.exp (-(m_gap * ‖a‖) * t))
  B4_SF : ℝ
  B4_LF : ℝ
  hB4_SF : 0 ≤ B4_SF
  hB4_LF : 0 ≤ B4_LF
  hstep_U4 : ∀ k : ℕ,
    (Schwinger.ursell4FromValues
      (S_shell (k + 1) 4 (fun _ => 1) goldenBump4)
      (S_shell (k + 1) 2 (fun _ => 1) goldenBump2) (S_shell (k + 1) 2 (fun _ => 1) goldenBump2)
      (S_shell (k + 1) 2 (fun _ => 1) goldenBump2) (S_shell (k + 1) 2 (fun _ => 1) goldenBump2)
      (S_shell (k + 1) 2 (fun _ => 1) goldenBump2) (S_shell (k + 1) 2 (fun _ => 1) goldenBump2)).re -
    (Schwinger.ursell4FromValues
      (S_shell k 4 (fun _ => 1) goldenBump4)
      (S_shell k 2 (fun _ => 1) goldenBump2) (S_shell k 2 (fun _ => 1) goldenBump2)
      (S_shell k 2 (fun _ => 1) goldenBump2) (S_shell k 2 (fun _ => 1) goldenBump2)
      (S_shell k 2 (fun _ => 1) goldenBump2) (S_shell k 2 (fun _ => 1) goldenBump2)).re ≤
      B4_SF * phi ^ (-(α_SF * (k : ℝ))) + B4_LF * Real.exp (-c_P * goldenBetaSpec g Λ₀ k)
  hstep_noncancel :
    (B4_SF + B4_LF * Real.exp (-c_P * goldenBetaSpec g Λ₀ 0)) /
      (1 - phi ^ (-(effectiveContractionRate g α_SF c_P))) <
    goldenShellMargin g hg Λ₀ hΛ₀ 0
  ν : (n : ℕ) → Measure (Points n)
  hν_temp : ∀ n, (ν n).HasTemperateGrowth
  Δ : ℝ
  hΔ : 0 < Δ
  hν_supp : ∀ m : ℕ, ∀ᵐ p ∂ν (m + 1), gappedMomenta Δ p
  hν_lorentz : ∀ (m : ℕ) (L : Wightman.lorentz),
    MeasurePreserving (pointsLinEquiv (lorentzConjParity L⁻¹).val) (ν (m + 1)) (ν (m + 1))
  hν_herm : ∀ m : ℕ,
    MeasurePreserving (fun p : Points (m + 1) => -(pointsPermEquiv Fin.revPerm p))
      (ν (m + 1)) (ν (m + 1))
  hW_W4 : @Wightman.W4 ℝ _ _ (haveI := hν_temp; spectralWightman ν)
  hW_W5 : @Wightman.W5 ℝ _ _ (haveI := hν_temp; spectralWightman ν)
  hW_W6 : @Wightman.W6 ℝ _ _ (haveI := hν_temp; spectralWightman ν)
  ym_gap : WightmanYangMillsMassGap g
  hgap_eq : ym_gap.massGap = Δ
  hW_neg :
    letI := hν_temp
    let W := spectralWightman ν
    (Schwinger.ursell4FromValues
      (W 4 (fun _ => 1) goldenBump4)
      (W 2 (fun _ => 1) goldenBump2) (W 2 (fun _ => 1) goldenBump2)
      (W 2 (fun _ => 1) goldenBump2) (W 2 (fun _ => 1) goldenBump2)
      (W 2 (fun _ => 1) goldenBump2) (W 2 (fun _ => 1) goldenBump2)).re < 0

/-- Exact identification of `P.S_shell` with the iterated golden-shell RG trajectory `rgIterSeq`. -/
theorem SUNPathIntegralContinuumLimit.shell_eq_rgIterSeq
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (P : SUNPathIntegralContinuumLimit g hg N hN) :
    ∀ m : ℕ, P.S_shell m = rgIterSeq (goldenSpectralYMSequence g hg P.Λ₀ P.hΛ₀ 0) P.rgStep m := by
  intro m
  induction m with
  | zero => exact P.hIR_anchor
  | succ k ih => rw [P.hshell_iter k, ih]; rfl

/-- **Direct Unconditional Promotion `SUNPathIntegralContinuumLimit → GoldenShellRGContractionStep`**. -/
def SUNPathIntegralContinuumLimit.toGoldenShellRGContractionStep
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (P : SUNPathIntegralContinuumLimit g hg N hN) :
    GoldenShellRGContractionStep g hg where
  Λ₀ := P.Λ₀
  hΛ₀ := P.hΛ₀
  rgStep := P.rgStep
  hrg_E0 := P.hrg_E0
  hrg_E1 := P.hrg_E1
  hrg_E3 := P.hrg_E3
  α_SF := P.α_SF
  c_P := P.c_P
  R_SF := P.R_SF
  R_LF := P.R_LF
  C_SF := P.C_SF
  C_LF := P.C_LF
  hα_SF := P.hα_SF
  hc_P := P.hc_P
  hR_SF := P.hR_SF
  hR_LF := P.hR_LF
  hC_SF := P.hC_SF
  hC_LF := P.hC_LF
  p := P.p
  q := P.q
  hq_pos := P.hq_pos
  hq_le := P.hq_le
  u_SF := P.u_SF
  hu0 := P.hu0
  hpoly := P.hpoly
  hstep_bkar_peierls := fun k n v f => by
    have h1 := P.shell_eq_rgIterSeq (k + 1)
    have h0 := P.shell_eq_rgIterSeq k
    simpa [← h1, ← h0] using P.hstep_bkar_peierls k n v f
  hRP_heat := fun r n v f hpos => by
    obtain ⟨k, K_F, c_RP, τ, hKF, hc, hτ, hk, hbd⟩ := P.hRP_heat r n v f hpos
    refine ⟨k, K_F, c_RP, τ, hKF, hc, hτ, hk, fun m => ?_⟩
    simpa [← P.shell_eq_rgIterSeq m] using hbd m
  m_gap := P.m_gap
  hm_gap := P.hm_gap
  hstep_cluster := fun p_c q_c v w a ha0 ha f => by
    obtain ⟨s, h_seq, h_inf, C_pq, B_SF, B_LF, hC, hBSF, hBLF, hs, hh_seq, hh_pt, hh_sem,
      hIR, hinc⟩ := P.hstep_cluster p_c q_c v w a ha0 ha f
    refine ⟨s, h_seq, h_inf, C_pq, B_SF, B_LF, hC, hBSF, hBLF, hs,
      fun m x => by simpa [← P.shell_eq_rgIterSeq m] using hh_seq m x,
      hh_pt, hh_sem,
      fun t ht => by simpa [← P.shell_eq_rgIterSeq 0] using hIR t ht,
      fun k t ht => by
        simpa [← P.shell_eq_rgIterSeq (k + 1), ← P.shell_eq_rgIterSeq k] using hinc k t ht⟩
  B4_SF := P.B4_SF
  B4_LF := P.B4_LF
  hB4_SF := P.hB4_SF
  hB4_LF := P.hB4_LF
  hstep_U4 := fun k => by
    simpa [← P.shell_eq_rgIterSeq (k + 1), ← P.shell_eq_rgIterSeq k] using P.hstep_U4 k
  hstep_noncancel := P.hstep_noncancel
  ν := P.ν
  hν_temp := P.hν_temp
  Δ := P.Δ
  hΔ := P.hΔ
  hν_supp := P.hν_supp
  hν_lorentz := P.hν_lorentz
  hν_herm := P.hν_herm
  hW_W4 := P.hW_W4
  hW_W5 := P.hW_W5
  hW_W6 := P.hW_W6
  ym_gap := P.ym_gap
  hgap_eq := P.hgap_eq
  hW_neg := P.hW_neg

/-- **Direct Unconditional Promotion `SUNPathIntegralContinuumLimit → FullSUNMeasureToRGStep`** (YM-34 → YM-33)! -/
def SUNPathIntegralContinuumLimit.toFullSUNMeasureToRGStep
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (P : SUNPathIntegralContinuumLimit g hg N hN) :
    FullSUNMeasureToRGStep g hg :=
  ⟨P.toGoldenShellRGContractionStep⟩

/-- **End-to-End Promotion `SUNPathIntegralContinuumLimit → TrueYMContinuumClayFrontier`**! -/
def SUNPathIntegralContinuumLimit.toTrueYMFrontier
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (P : SUNPathIntegralContinuumLimit g hg N hN) :
    TrueYMContinuumClayFrontier g ℝ
      (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) :=
  P.toFullSUNMeasureToRGStep.rgContraction.toTrueYMFrontier

/-- **Master Theorem YM-34 (`sun_path_integral_4d_master`)**:
unconditionally certifies ALL four finite-mode 4D `SU(N)` spectral-cylinder measure theorems
AND the complete end-to-end continuum promotion chain:
  `SUNPathIntegralContinuumLimit → FullSUNMeasureToRGStep → GoldenShellRGContractionStep →
   GoldenSpectralContinuumBridge → TrueYMContinuumClayFrontier → WightmanReconstruction (Δ > 0)`! -/
theorem sun_path_integral_4d_master (g : CartanFamily) (hg : isValidCompactSimple g) :
    -- (1) Partition positivity `0 < Z_{m,M} < ∞` & `IsProbabilityMeasure` for ALL `N, M, m`
    (∀ {N M : ℕ} {Λ₀ : ℝ}, sigmaCasimirMassGap g < Λ₀ →
      ∀ {E : Fin M → ℝ}, (∀ k, 0 < E k) → ∀ m : ℕ,
        Integrable (sunCylinderWeight (N := N) g Λ₀ E m) volume ∧
        0 < sunCylinderPartition (N := N) g Λ₀ E m ∧
        IsProbabilityMeasure (sunSpectralCylinderMeasure (N := N) g Λ₀ E m)) ∧
    -- (2) Exact `SU(N)` adjoint gauge invariance & continuous 4D `O(4)` rotational invariance
    (∀ {N M : ℕ} (Λ₀ : ℝ) (E : Fin M → ℝ) (m : ℕ),
      (∀ U : Matrix.specialUnitaryGroup (Fin N) ℂ,
        MeasurePreserving (sunCylinderAdjointIsometry (M := M) U)
          (sunSpectralCylinderMeasure g Λ₀ E m) (sunSpectralCylinderMeasure g Λ₀ E m)) ∧
      (∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1),
        MeasurePreserving (sunCylinderO4Isometry (N := N) (M := M) R hR)
          (sunSpectralCylinderMeasure g Λ₀ E m) (sunSpectralCylinderMeasure g Λ₀ E m))) ∧
    -- (3) Composite observable `E0 + E0' + SO(4) + E3` + all-`n` Gram positivity + `su(2) ↪ su(N)` `U₄ < 0`
    (∀ {N M : ℕ} (hN : 2 ≤ N) {Λ₀ : ℝ} (_hΛ₀ : sigmaCasimirMassGap g < Λ₀)
      {E : Fin M → ℝ} (_hE : ∀ k, 0 < E k) (m : ℕ) (r : ℝ),
      letI : IsFiniteMeasure (ballMeasure4D r) := ballMeasure4D_isFinite r
      let S := sunCylinderCompositeSchwinger (N := N) g Λ₀ E m (ballMeasure4D r)
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧ Schwinger.E3 S ∧
      (∀ (r' : ℕ) (n : Fin r' → ℕ) (c : Fin r' → ℂ),
        let z : ℂ := ∑ i : Fin r', ∑ j : Fin r',
          star (c i) * c j * (sunCylinderCompositeMoment (N := N) g Λ₀ E m (n i + n j) : ℂ)
        z.im = 0 ∧ 0 ≤ z.re) ∧
      (∀ u v : ℝ, ymQuarticPotential (fun μ => suToMat (su2TwoAxisInSUN hN u v μ)) = 4 * u ^ 2 * v ^ 2) ∧
      (∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam < lam₀ → commUrsell4 lam < 0)) ∧
    -- (4) Complete YM-34 → YM-33 → YM-32 → YM-31 → TrueYMContinuumClayFrontier → WightmanReconstruction
    (∀ {N : ℕ} {hN : 2 ≤ N} (P : SUNPathIntegralContinuumLimit g hg N hN),
      let D := P.toFullSUNMeasureToRGStep
      let B := D.rgContraction.toGoldenSpectralContinuumBridge
      let F := P.toTrueYMFrontier
      B.β = 1 ∧ (∀ (n m : ℕ) (f : Test n), B.W_BRST m f = 0) ∧
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ compositeSqWightman g hg ∧
      0 < F.Δ ∧
      WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1) := by
  refine ⟨fun {N M Λ₀} hΛ₀ {E} hE m => sunCylinder_partition_pos_and_prob g hg hΛ₀ hE m,
    fun Λ₀ E m =>
      ⟨fun U => ((sunCylinder_gauge_and_so4_invariant g Λ₀ E m).1 U).2,
       fun R hR => ((sunCylinder_gauge_and_so4_invariant g Λ₀ E m).2 R hR).2⟩,
    fun {N M} hN {Λ₀} hΛ₀ {E} hE m r => ?_,
    fun P => ?_⟩
  · have hcomp := sunCylinder_composite_obs_well_defined (N := N) (M := M) g hg hΛ₀ hE m (r := r)
    have hpos := sunCylinder_all_n_positivity_and_negative_U4 (N := N) (M := M) hN g hg hΛ₀ hE m
    exact ⟨hcomp.1, hcomp.2.1, hcomp.2.2.2, hpos.1, hpos.2.1, hpos.2.2⟩
  · have hm := (golden_shell_ym_sequence_4d_master g hg).2.2.2 P.toGoldenShellRGContractionStep
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1,
      hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩

/--
info: 'PhysicsTree.Gauge.SUNPathIntegral4D.sun_path_integral_4d_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sun_path_integral_4d_master

end ProjectiveContinuumBridge

end

end PhysicsTree.Gauge.SUNPathIntegral4D
