/-
  PhysicsTree/Spectral/ProductDiracBinomial.lean

  The product operator `D = H ⊗ 1 + 1 ⊗ D_adj` has commuting summands, so

    `Tr(D^n) = ∑_m C(n, m) Tr(H^m) Tr(D_adj^(n-m))`.

  `D_adj` is the `SU(5)` adjoint split: `0` on the `4` Cartan generators and `1`
  on the `20` roots. The `m = 3` slot is the first one that multiplies `Tr(H^3)`.
  On the Fibonacci rings that slot normalizes to `energyRung`, and the square of
  `energyRung` times `dimGSM` is `N_CC`.
-/

import PhysicsTree.Analytic.DiscreteQM
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Nat.Choose.Sum

open BigOperators Matrix
open scoped Kronecker

namespace PhysicsTree.Spectral

open PhysicsTree.Core PhysicsTree.Analytic

/-- Adjoint Dirac operator on `𝔰𝔲(5)`: zero on the Cartan, one on every root. -/
def su5AdjointSplit (i : Fin (lieDim (CartanFamily.A 4))) : ℤ :=
  if i.val < lieRank (CartanFamily.A 4) then 0 else 1

def su5AdjointDirac : Matrix (Fin (lieDim (CartanFamily.A 4))) (Fin (lieDim (CartanFamily.A 4))) ℤ :=
  diagonal su5AdjointSplit

theorem su5_adjoint_dimensions :
    lieDim (CartanFamily.A 4) = 24 ∧
    lieRank (CartanFamily.A 4) = 4 ∧
    lieDim (CartanFamily.A 4) - lieRank (CartanFamily.A 4) = 20 := by
  decide

theorem su5AdjointDirac_trace_pow (m : ℕ) :
    Matrix.trace (su5AdjointDirac ^ m) =
      if m = 0 then (lieDim (CartanFamily.A 4) : ℤ)
      else ((lieDim (CartanFamily.A 4) - lieRank (CartanFamily.A 4) : ℕ) : ℤ) := by
  by_cases hm : m = 0
  · subst hm
    rw [pow_zero, trace_one, Fintype.card_fin, ite_eq_left rfl]
  · rw [su5AdjointDirac, diagonal_pow, trace_diagonal, ite_eq_right hm]
    have hpow : su5AdjointSplit ^ m = su5AdjointSplit := by
      funext i
      rw [Pi.pow_apply]
      unfold su5AdjointSplit
      split_ifs with h
      · exact zero_pow hm
      · exact one_pow m
    rw [hpow, su5_adjoint_dimensions.2.2]
    unfold su5AdjointSplit
    decide

/-- Right-multiplication by a scalar matrix pulls out of the trace. -/
lemma trace_mul_natCast {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ) (k : ℕ) :
    Matrix.trace (M * (k : Matrix n n ℤ)) = (k : ℤ) * Matrix.trace M := by
  have hk : (k : Matrix n n ℤ) = diagonal fun _ => (k : ℤ) := by
    rw [diagonal_natCast]
  rw [hk]
  simp_rw [Matrix.trace, diag_apply, mul_diagonal, mul_comm (M _ _) (k : ℤ)]
  rw [← Finset.mul_sum]

/-- Powers pass inside a Kronecker product. -/
lemma kronecker_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) (n : ℕ) :
    (A ⊗ₖ B) ^ n = (A ^ n) ⊗ₖ (B ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_kronecker_one]
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, ← mul_kronecker_mul]

/-- The two legs of `H ⊗ 1 + 1 ⊗ D_adj` commute. -/
theorem productDirac_factors_commute {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix ι ι ℤ) (Dadj : Matrix κ κ ℤ) :
    Commute (H ⊗ₖ (1 : Matrix κ κ ℤ)) ((1 : Matrix ι ι ℤ) ⊗ₖ Dadj) := by
  rw [commute_iff_eq]
  calc
    (H ⊗ₖ (1 : Matrix κ κ ℤ)) * ((1 : Matrix ι ι ℤ) ⊗ₖ Dadj)
        = (H * 1) ⊗ₖ ((1 : Matrix κ κ ℤ) * Dadj) := (mul_kronecker_mul _ _ _ _).symm
    _ = H ⊗ₖ Dadj := by simp
    _ = ((1 : Matrix ι ι ℤ) * H) ⊗ₖ (Dadj * (1 : Matrix κ κ ℤ)) := by simp
    _ = ((1 : Matrix ι ι ℤ) ⊗ₖ Dadj) * (H ⊗ₖ (1 : Matrix κ κ ℤ)) := mul_kronecker_mul _ _ _ _

/-- Binomial splitting of the product-operator moments. -/
theorem productDirac_trace_binomial {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix ι ι ℤ) (Dadj : Matrix κ κ ℤ) (n : ℕ) :
    Matrix.trace ((H ⊗ₖ (1 : Matrix κ κ ℤ) + (1 : Matrix ι ι ℤ) ⊗ₖ Dadj) ^ n) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : ℤ) * (Matrix.trace (H ^ m) * Matrix.trace (Dadj ^ (n - m))) := by
  rw [(productDirac_factors_commute H Dadj).add_pow, trace_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [kronecker_pow, kronecker_pow, one_pow, one_pow, ← mul_kronecker_mul]
  simp only [mul_one, one_mul]
  rw [trace_mul_natCast, trace_kronecker]

/-- Even heat-kernel coefficient `a_n = Tr(D^{2n})`, split the same way. -/
theorem productDirac_heat_coefficient {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Matrix ι ι ℤ) (Dadj : Matrix κ κ ℤ) (n : ℕ) :
    Matrix.trace ((H ⊗ₖ (1 : Matrix κ κ ℤ) + (1 : Matrix ι ι ℤ) ⊗ₖ Dadj) ^ (2 * n)) =
      ∑ m ∈ Finset.range (2 * n + 1),
        ((2 * n).choose m : ℤ) *
          (Matrix.trace (H ^ m) * Matrix.trace (Dadj ^ (2 * n - m))) :=
  productDirac_trace_binomial H Dadj (2 * n)

/-- The cubic moment with the `4 + 20` adjoint split. The `Tr(H³)` slot has coefficient
    `dim 𝔰𝔲(5) = 24`; every lower slot has coefficient `3` times the `20` roots. -/
theorem productDirac_third_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) :
    Matrix.trace ((H ⊗ₖ (1 : Matrix (Fin (lieDim (CartanFamily.A 4)))
        (Fin (lieDim (CartanFamily.A 4))) ℤ) +
        (1 : Matrix ι ι ℤ) ⊗ₖ su5AdjointDirac) ^ 3) =
      (lieDim (CartanFamily.A 4) : ℤ) * Matrix.trace (H ^ 3) +
        (3 : ℤ) * ((lieDim (CartanFamily.A 4) - lieRank (CartanFamily.A 4) : ℕ) : ℤ) *
          Matrix.trace (H ^ 2) +
        (3 : ℤ) * ((lieDim (CartanFamily.A 4) - lieRank (CartanFamily.A 4) : ℕ) : ℤ) *
          Matrix.trace H +
        (Fintype.card ι : ℤ) *
          ((lieDim (CartanFamily.A 4) - lieRank (CartanFamily.A 4) : ℕ) : ℤ) := by
  rw [productDirac_trace_binomial]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have htr0 : Matrix.trace (su5AdjointDirac ^ 0) = (lieDim (CartanFamily.A 4) : ℤ) := by
    rw [su5AdjointDirac_trace_pow, ite_eq_left rfl]
  have htr (k : ℕ) (hk : 0 < k) : Matrix.trace (su5AdjointDirac ^ k) =
      ((lieDim (CartanFamily.A 4) - lieRank (CartanFamily.A 4) : ℕ) : ℤ) := by
    rw [su5AdjointDirac_trace_pow, ite_eq_right (ne_of_gt hk)]
  rw [htr 3 (by decide), htr 2 (by decide), htr 1 (by decide), htr0,
    su5_adjoint_dimensions.2.2, su5_adjoint_dimensions.1]
  simp only [Nat.choose_zero_right, Nat.choose_self,
    show (3).choose 1 = 3 by decide, show (3).choose 2 = 3 by decide,
    Nat.cast_one, Nat.cast_ofNat, one_mul, pow_zero, pow_one, trace_one]
  ring

/-- The `m = 3` summand of `a_2 = Tr(D^4)` is `4 * 20 * Tr(H³)`. -/
theorem heat_a2_third_summand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) :
    ((4).choose 3 : ℤ) * (Matrix.trace (H ^ 3) * Matrix.trace (su5AdjointDirac ^ 1)) =
      ((4 * (lieDim (CartanFamily.A 4) - lieRank (CartanFamily.A 4)) : ℕ) : ℤ) *
        Matrix.trace (H ^ 3) := by
  rw [su5AdjointDirac_trace_pow, ite_eq_right (by decide : (1 : ℕ) ≠ 0),
    su5_adjoint_dimensions.2.2]
  have hc : ((4).choose 3 : ℤ) = 4 := by decide
  rw [hc]
  ring

/-- On both Fibonacci rings the normalized cubic slot is `energyRung`, and
    `energyRung² * dimGSM = N_CC`. -/
theorem binomial_cubic_slot_fibonacci :
    let slot (N : ℕ) [NeZero N] (V : ZMod N → ℤ) (nL : ℤ) :=
      ((3).choose 3 : ℤ) * (Matrix.trace ((fibHamiltonianZ N V) ^ 3) *
        Matrix.trace (su5AdjointDirac ^ 0)) /
      ((lieDim (CartanFamily.A 4) : ℤ) * nL)
    slot 5 potFib5 3 = (energyRung : ℤ) ∧
    slot 8 potFib8 5 = (energyRung : ℤ) ∧
    (energyRung : ℤ) ^ 2 * (dimGSM : ℤ) = (N_CC : ℤ) := by
  have htrace := fibHamiltonian_trace_cube_rings
  have hdim := su5_adjoint_dimensions.1
  have hpow : su5AdjointDirac ^ 0 = 1 := pow_zero _
  simp only [hpow, trace_one, hdim, Nat.choose_self, Nat.cast_one, one_mul] at *
  -- `(H ^ 3) = H * H * H` matches the ring computation already proved.
  have hcube5 : (fibHamiltonianZ 5 potFib5) ^ 3 =
      fibHamiltonianZ 5 potFib5 * fibHamiltonianZ 5 potFib5 * fibHamiltonianZ 5 potFib5 := by
    simp [pow_succ, mul_assoc]
  have hcube8 : (fibHamiltonianZ 8 potFib8) ^ 3 =
      fibHamiltonianZ 8 potFib8 * fibHamiltonianZ 8 potFib8 * fibHamiltonianZ 8 potFib8 := by
    simp [pow_succ, mul_assoc]
  rw [hcube5, hcube8, htrace.1, htrace.2, hierarchy_spine_identities.1,
    hierarchy_spine_identities.2.2.2.1, hierarchy_spine_identities.2.2.2.2.2.2.2.2.1]
  norm_num

end PhysicsTree.Spectral
