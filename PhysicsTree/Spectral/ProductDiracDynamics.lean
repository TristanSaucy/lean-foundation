/-
  PhysicsTree/Spectral/ProductDiracDynamics.lean

  The cycle fluctuation and the `su(5)` adjoint split are real symmetric, so the
  product Dirac operator is Hermitian. `CycleDynamics` then supplies the flow
  `U(t) = exp(-i t D)`: a unitary group that conserves norm and expected energy.
-/

import PhysicsTree.Spectral.CycleDynamics
import PhysicsTree.Spectral.CycleFluctuation
import PhysicsTree.Spectral.ProductDiracBinomial

open Matrix
open scoped Kronecker

namespace PhysicsTree.Spectral

open PhysicsTree.Core PhysicsTree.Analytic

variable {α : Type*}

/-- Real-symmetric integer matrices become Hermitian after casting to `ℂ`. -/
theorem realSymmetric_cast_hermitian (A : Matrix α α ℤ) (hA : Aᵀ = A) :
    (A.map (Int.cast : ℤ → ℂ)).IsHermitian := by
  rw [IsHermitian.ext_iff]
  intro i j
  have hswap : A j i = A i j := by
    simpa [transpose_apply] using congr_fun (congr_fun hA i) j
  simp [map_apply, hswap, star_intCast]

theorem cycleHopMatrix_transpose (N : ℕ) [NeZero N] :
    (cycleHopMatrix N)ᵀ = cycleHopMatrix N := by
  ext i j
  simp only [transpose_apply, cycleHopMatrix, of_apply]
  have e1 : (i = j + 1) ↔ (j = i - 1) := by
    rw [eq_comm, eq_sub_iff_add_eq, add_comm]
  have e2 : (i = j - 1) ↔ (j = i + 1) := by
    rw [eq_comm, sub_eq_iff_eq_add]
  simp [e1, e2, add_comm]

theorem cycleFluctuation_transpose {N : ℕ} [NeZero N] (V : ZMod N → ℤ) :
    (cycleFluctuation V)ᵀ = cycleFluctuation V := by
  rw [cycleFluctuation_eq, transpose_add, cycleHopMatrix_transpose,
    sitePotential, diagonal_transpose]

theorem su5AdjointDirac_transpose : su5AdjointDiracᵀ = su5AdjointDirac :=
  diagonal_transpose _

/-- The product `D = H ⊗ 1 + 1 ⊗ D_adj` generates the dynamics. `U(t) = exp(-i t D)`
    is unitary, commutes with `D`, and conserves norm and expected energy.
    The group law is `generatedPropagator_add`. -/
theorem product_dirac_generates_dynamics {N : ℕ} [NeZero N] (V : ZMod N → ℤ)
    (t : ℝ) (ψ : (ZMod N × Fin (lieDim (CartanFamily.A 4))) → ℂ) :
    let D := (cycleFluctuation V).map (Int.cast : ℤ → ℂ) ⊗ₖ
        (1 : Matrix (Fin (lieDim (CartanFamily.A 4)))
          (Fin (lieDim (CartanFamily.A 4))) ℂ) +
      (1 : Matrix (ZMod N) (ZMod N) ℂ) ⊗ₖ su5AdjointDirac.map (Int.cast : ℤ → ℂ)
    let U := generatedPropagator D t
    D.IsHermitian ∧
      generatedPropagator D 0 = 1 ∧
      Uᴴ * U = 1 ∧
      U * D = D * U ∧
      stateNormSq (U *ᵥ ψ) = stateNormSq ψ ∧
      expectedEnergy D (U *ᵥ ψ) = expectedEnergy D ψ := by
  intro D U
  have hD : D.IsHermitian := by
    unfold D
    rw [IsHermitian, conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker,
      realSymmetric_cast_hermitian _ (cycleFluctuation_transpose V),
      realSymmetric_cast_hermitian _ su5AdjointDirac_transpose,
      conjTranspose_one, conjTranspose_one]
  exact ⟨hD, generatedPropagator_zero D, hermitian_generates_dynamics D hD t ψ⟩

end PhysicsTree.Spectral
