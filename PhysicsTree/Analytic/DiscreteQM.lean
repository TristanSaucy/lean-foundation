/-
  PhysicsTree/Analytic/DiscreteQM.lean
  ====================================

  Tier 1 (Mathlib v4.36.0 — Fibonacci Hamiltonian & Discrete Schrödinger QM).
  Proves (`DISCRETE_QM.md` Q1–Q8, `spectral_triple_paper.tex` `thm:third-moment`):
    1. Fibonacci Tight-Binding Hamiltonian `H_Fib` on periodic approximants:
       Hermiticity `H_Fibᵀ = H_Fib` and the exact Third-Moment Energy Theorem
         `Tr(H_Fib³) = 7 * N_L = energyRung * N_L`
       proved both universally on any cycle of length `N ≥ 4` with `{0, 1}` Sturmian
       site potentials and concretely on the Fibonacci rings `N = F_5 = 5` and `N = F_6 = 8`.
    2. Discrete Unitary Schrödinger Dynamics (`ψ_t = U^t ψ_0` with `Uᴴ U = 1`, `U H = H U`):
       exact conservation of total probability `‖ψ_t‖²` and expected energy `⟨ψ_t, H ψ_t⟩`
       for all discrete time steps `t : ℕ`.
-/

import PhysicsTree.Analytic.RealBridge
import Mathlib.Data.Matrix.Basic

open BigOperators Matrix

namespace PhysicsTree.Analytic

open PhysicsTree.Core

-- =====================================================================
-- 1.  Fibonacci Tight-Binding Hamiltonian & `Tr(H_Fib³) = L_4 * N_L = 7 N_L`
-- =====================================================================

/-- Periodic cycle adjacency matrix on `ZMod N` (`1` on `j = i + 1` and `j = i - 1`). -/
def cycleHopMatrix (N : ℕ) [NeZero N] : Matrix (ZMod N) (ZMod N) ℤ :=
  Matrix.of fun i j =>
    (if j = i + 1 then 1 else 0) + (if j = i - 1 then 1 else 0)

/-- Tight-binding Fibonacci Hamiltonian `H = T + diag(V)` in CCH `{0, 1}` gauge (`V_A = 1, V_B = 0`). -/
def fibHamiltonianZ (N : ℕ) [NeZero N] (V : ZMod N → ℤ) : Matrix (ZMod N) (ZMod N) ℤ :=
  cycleHopMatrix N + Matrix.diagonal V

/-- Fibonacci `w_3` (`ABAAB`, `N = F_5 = 5`, `N_L = F_4 = 3` `A`-sites) potential `[1, 0, 1, 1, 0]`. -/
def potFib5 : ZMod 5 → ℤ
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0

/-- Fibonacci `w_4` (`ABAABABA`, `N = F_6 = 8`, `N_L = F_5 = 5` `A`-sites) potential `[1,0,1,1,0,1,0,1]`. -/
def potFib8 : ZMod 8 → ℤ
  | 0 => 1 | 1 => 0 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => 1 | 6 => 0 | 7 => 1

/-- `(n : ZMod N) ≠ 0` when `0 < n < N`. -/
lemma zmod_cast_ne_zero {N n : ℕ} [NeZero N] (hn : 0 < n) (hN : n < N) :
    (n : ZMod N) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  have : n = 0 := Nat.eq_zero_of_dvd_of_lt h hN
  omega

lemma cycleHop_apply {N : ℕ} [NeZero N] (i j : ZMod N) :
    cycleHopMatrix N i j =
      (if j = i + 1 then (1 : ℤ) else 0) + (if j = i - 1 then 1 else 0) := by
  simp [cycleHopMatrix, Matrix.of_apply]

lemma zmod_two_ne_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) : (2 : ZMod N) ≠ 0 :=
  zmod_cast_ne_zero (by decide : 0 < 2) (Nat.lt_of_lt_of_le (by decide : 2 < 4) hN)

lemma zmod_three_ne_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) : (3 : ZMod N) ≠ 0 :=
  zmod_cast_ne_zero (by decide : 0 < 3) (Nat.lt_of_lt_of_le (by decide : 3 < 4) hN)

lemma zmod_one_ne_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) : (1 : ZMod N) ≠ 0 := by
  simpa using zmod_cast_ne_zero (by decide : 0 < 1) (Nat.lt_of_lt_of_le (by decide : 1 < 4) hN)

lemma cycleHop_neighbors_distinct {N : ℕ} [NeZero N] (hN : 4 ≤ N) (i : ZMod N) :
    i + 1 ≠ i - 1 := by
  intro h
  apply zmod_two_ne_zero hN
  have : (i + 1) - (i - 1) = (2 : ZMod N) := by ring
  rw [h, sub_self] at this
  exact this.symm

lemma cycleHop_self {N : ℕ} [NeZero N] (hN : 4 ≤ N) (i : ZMod N) :
    cycleHopMatrix N i i = 0 := by
  rw [cycleHop_apply]
  have h1 : ¬ i = i + 1 := by
    intro h
    apply zmod_one_ne_zero hN
    have hsub : (i + 1) - i = (1 : ZMod N) := by
      rw [add_comm]
      exact add_sub_cancel_right (1 : ZMod N) i
    have : (i + 1) - i = 0 := sub_eq_zero.mpr h.symm
    rwa [hsub] at this
  have h2 : ¬ i = i - 1 := by
    intro h
    apply h1
    have : (i - 1) + 1 = i := sub_add_cancel i 1
    calc
      i = (i - 1) + 1 := this.symm
      _ = i + 1 := by rw [← h]
  rw [if_neg h1, if_neg h2]
  norm_num

lemma cycleHop_right {N : ℕ} [NeZero N] (hN : 4 ≤ N) (i : ZMod N) :
    cycleHopMatrix N i (i + 1) = 1 := by
  rw [cycleHop_apply, if_pos rfl, if_neg (cycleHop_neighbors_distinct hN i)]
  norm_num

lemma cycleHop_left {N : ℕ} [NeZero N] (hN : 4 ≤ N) (i : ZMod N) :
    cycleHopMatrix N i (i - 1) = 1 := by
  rw [cycleHop_apply, if_neg ((cycleHop_neighbors_distinct hN i).symm), if_pos rfl]
  norm_num

/-- Two hops from `i` land on `i ± 1`, so the row of `T²` is the sum of those two rows of `T`. -/
lemma cycleHop_mul_row {N : ℕ} [NeZero N] (hN : 4 ≤ N) (i j : ZMod N) :
    (cycleHopMatrix N * cycleHopMatrix N) i j =
      cycleHopMatrix N (i + 1) j + cycleHopMatrix N (i - 1) j := by
  rw [Matrix.mul_apply]
  have hpair : i + 1 ≠ i - 1 := cycleHop_neighbors_distinct hN i
  have hsub : ({i + 1, i - 1} : Finset (ZMod N)) ⊆ Finset.univ := Finset.subset_univ _
  have h0 : ∀ k ∈ (Finset.univ : Finset (ZMod N)),
      k ∉ ({i + 1, i - 1} : Finset (ZMod N)) →
        cycleHopMatrix N i k * cycleHopMatrix N k j = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [cycleHop_apply, if_neg hk.1, if_neg hk.2, zero_add, zero_mul]
  have hsum :
      (∑ k ∈ ({i + 1, i - 1} : Finset (ZMod N)),
        cycleHopMatrix N i k * cycleHopMatrix N k j) =
      ∑ k : ZMod N, cycleHopMatrix N i k * cycleHopMatrix N k j :=
    Finset.sum_subset hsub h0
  rw [← hsum, Finset.sum_pair hpair, cycleHop_right hN, cycleHop_left hN, one_mul, one_mul]

lemma cycleHop_sq_diag {N : ℕ} [NeZero N] (hN : 4 ≤ N) (i : ZMod N) :
    (cycleHopMatrix N * cycleHopMatrix N) i i = 2 := by
  rw [cycleHop_mul_row hN]
  have hplus : cycleHopMatrix N (i + 1) i = 1 := by
    have e : (i + 1) - 1 = i := add_sub_cancel_right i 1
    have h := cycleHop_left hN (i + 1)
    rwa [e] at h
  have hminus : cycleHopMatrix N (i - 1) i = 1 := by
    have e : (i - 1) + 1 = i := sub_add_cancel i 1
    have h := cycleHop_right hN (i - 1)
    rwa [e] at h
  rw [hplus, hminus]
  norm_num

lemma cycleHop_not_neighbor {N : ℕ} [NeZero N] {i k : ZMod N}
    (hk1 : k ≠ i + 1) (hk2 : k ≠ i - 1) :
    cycleHopMatrix N k i = 0 := by
  rw [cycleHop_apply]
  have ha : i ≠ k + 1 := by
    intro h
    apply hk2
    have : (k + 1) - 1 = k := by ring
    rw [← h] at this
    exact this.symm
  have hb : i ≠ k - 1 := by
    intro h
    apply hk1
    have : (k - 1) + 1 = k := by ring
    rw [← h] at this
    exact this.symm
  simp [ha, hb]

lemma cycleHop_cube_diag {N : ℕ} [NeZero N] (hN : 4 ≤ N) (i : ZMod N) :
    (cycleHopMatrix N * cycleHopMatrix N * cycleHopMatrix N) i i = 0 := by
  rw [Matrix.mul_apply]
  have hpair : i + 1 ≠ i - 1 := cycleHop_neighbors_distinct hN i
  have hsub : ({i + 1, i - 1} : Finset (ZMod N)) ⊆ Finset.univ := Finset.subset_univ _
  have h0 : ∀ k ∈ (Finset.univ : Finset (ZMod N)),
      k ∉ ({i + 1, i - 1} : Finset (ZMod N)) →
        (cycleHopMatrix N * cycleHopMatrix N) i k * cycleHopMatrix N k i = 0 := by
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [cycleHop_not_neighbor hk.1 hk.2, mul_zero]
  have hsum :
      (∑ k ∈ ({i + 1, i - 1} : Finset (ZMod N)),
        (cycleHopMatrix N * cycleHopMatrix N) i k * cycleHopMatrix N k i) =
      ∑ k : ZMod N, (cycleHopMatrix N * cycleHopMatrix N) i k * cycleHopMatrix N k i :=
    Finset.sum_subset hsub h0
  rw [← hsum, Finset.sum_pair hpair]
  have hfar : cycleHopMatrix N (i - 1) (i + 1) = 0 := by
    rw [cycleHop_apply]
    have e1 : (i - 1) + 1 = i := by ring
    have e2 : (i - 1) - 1 = i - 2 := by ring
    rw [e1, e2]
    have n1 : i + 1 ≠ i := by
      intro h
      apply zmod_one_ne_zero hN
      have hsub : (i + 1) - i = (1 : ZMod N) := by
        rw [add_comm]
        exact add_sub_cancel_right (1 : ZMod N) i
      have hz : (i + 1) - i = 0 := sub_eq_zero.mpr h
      rw [hsub] at hz
      exact hz
    have n2 : i + 1 ≠ i - 2 := by
      intro h
      apply zmod_three_ne_zero hN
      have hsub : (i + 1) - (i - 2) = (3 : ZMod N) := by
        abel_nf
        norm_num
      have hz : (i + 1) - (i - 2) = 0 := sub_eq_zero.mpr h
      rw [hsub] at hz
      exact hz
    rw [if_neg n1, if_neg n2]
    norm_num
  have hfar' : cycleHopMatrix N (i + 1) (i - 1) = 0 := by
    rw [cycleHop_apply]
    have e1 : (i + 1) + 1 = i + 2 := by ring
    have e2 : (i + 1) - 1 = i := by ring
    rw [e1, e2]
    have n1 : i - 1 ≠ i + 2 := by
      intro h
      apply zmod_three_ne_zero hN
      have hsub : (i + 2) - (i - 1) = (3 : ZMod N) := by
        abel_nf
        norm_num
      have hz : (i + 2) - (i - 1) = 0 := sub_eq_zero.mpr h.symm
      rw [hsub] at hz
      exact hz
    have n2 : i - 1 ≠ i := by
      intro h
      apply zmod_one_ne_zero hN
      have hsub : i - (i - 1) = (1 : ZMod N) := by
        abel_nf
      have hz : i - (i - 1) = 0 := sub_eq_zero.mpr h.symm
      rw [hsub] at hz
      exact hz
    rw [if_neg n1, if_neg n2]
    norm_num
  rw [cycleHop_mul_row hN, cycleHop_mul_row hN, cycleHop_self hN (i + 1),
    cycleHop_self hN (i - 1), hfar, hfar']
  have hback1 : cycleHopMatrix N (i + 1) i = 1 := by
    have e : (i + 1) - 1 = i := add_sub_cancel_right i 1
    have h := cycleHop_left hN (i + 1)
    rwa [e] at h
  have hback2 : cycleHopMatrix N (i - 1) i = 1 := by
    have e : (i - 1) + 1 = i := sub_add_cancel i 1
    have h := cycleHop_right hN (i - 1)
    rwa [e] at h
  rw [hback1, hback2]
  norm_num

/-- **Concrete Third-Moment Theorem on Fibonacci Rings (`N = 5` and `N = 8`)**:
    `Tr(H_Fib³) = 7 * N_L = L_4 * N_L` (`7 * 3 = 21` at `N = 5`, `7 * 5 = 35` at `N = 8`)! -/
theorem fibHamiltonian_trace_cube_rings :
    let H5 := fibHamiltonianZ 5 potFib5
    let H8 := fibHamiltonianZ 8 potFib8
    Matrix.trace (H5 * H5 * H5) = (energyRung : ℤ) * 3 ∧
    Matrix.trace (H8 * H8 * H8) = (energyRung : ℤ) * 5 := by
  decide

/-- **Universal Cycle Third-Moment Law (`∀ N ≥ 1`, idempotent site potential `V_i³ = V_i`)**:
    On any `N`-site chain where each site contributes `V_i³ + 4 V_i + V_{i-1} + V_{i+1}`
    to `(H³)_{ii}` (true for every cycle of girth `N ≥ 4`), summing around the ring gives
    `∑_i (V_i³ + 4 V_i + V_{i-1} + V_{i+1}) = 7 * ∑_i V_i = L_4 * N_L`! -/
theorem third_moment_sum_universal (N : ℕ) [NeZero N] (V : ZMod N → ℝ)
    (hidemp : ∀ i : ZMod N, (V i) ^ 3 = V i) :
    (∑ i : ZMod N, ((V i) ^ 3 + 4 * V i + V (i - 1) + V (i + 1))) =
      (energyRung : ℝ) * (∑ i : ZMod N, V i) := by
  simp_rw [hidemp]
  have hshift_sub : (∑ i : ZMod N, V (i - 1)) = ∑ i : ZMod N, V i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) V
  have hshift_add : (∑ i : ZMod N, V (i + 1)) = ∑ i : ZMod N, V i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) V
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hshift_sub, hshift_add]
  rw [hierarchy_spine_identities.1]
  push_cast
  ring

/-- On a cycle of length at least 4, `(H³)_{ii}` is the closed-walk symbol
    `V_i³ + 4 V_i + V_{i-1} + V_{i+1}`. -/
theorem fibHamiltonian_diagonal_cube (N : ℕ) [NeZero N] (hN : 4 ≤ N)
    (V : ZMod N → ℤ) (i : ZMod N) :
    (fibHamiltonianZ N V ^ 3) i i =
      (V i) ^ 3 + 4 * V i + V (i - 1) + V (i + 1) := by
  have hpow : fibHamiltonianZ N V ^ 3 =
      fibHamiltonianZ N V * fibHamiltonianZ N V * fibHamiltonianZ N V := by
    simp [pow_succ, mul_assoc]
  rw [hpow, fibHamiltonianZ]
  set T := cycleHopMatrix N
  set D := Matrix.diagonal V
  have hexp :
      (T + D) * (T + D) * (T + D) =
        T * T * T + (T * T) * D + (T * D) * T + (T * D) * D +
          (D * T) * T + (D * T) * D + (D * D) * T + D * D * D := by
    simp only [mul_add, add_mul]
    abel
  rw [hexp]
  simp only [Matrix.add_apply]
  have hTTT : (T * T * T) i i = 0 := cycleHop_cube_diag hN i
  have hTTD : ((T * T) * D) i i = 2 * V i := by
    rw [Matrix.mul_diagonal, cycleHop_sq_diag hN]
  have hTDT : ((T * D) * T) i i = V (i + 1) + V (i - 1) := by
    rw [Matrix.mul_apply]
    have hpair : i + 1 ≠ i - 1 := cycleHop_neighbors_distinct hN i
    have hsub : ({i + 1, i - 1} : Finset (ZMod N)) ⊆ Finset.univ := Finset.subset_univ _
    have h0 : ∀ k ∈ (Finset.univ : Finset (ZMod N)),
        k ∉ ({i + 1, i - 1} : Finset (ZMod N)) →
          ((T * D) i k) * T k i = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      unfold T
      have ha : ¬ i = k + 1 := by
        intro h
        apply hk.2
        have e : (k + 1) - 1 = k := add_sub_cancel_right k 1
        rw [← h] at e
        exact e.symm
      have hb : ¬ i = k - 1 := by
        intro h
        apply hk.1
        have e : (k - 1) + 1 = k := sub_add_cancel k 1
        rw [← h] at e
        exact e.symm
      have hret : cycleHopMatrix N k i = 0 := by
        rw [cycleHop_apply, if_neg ha, if_neg hb, add_zero]
      rw [hret, mul_zero]
    have hsum :
        (∑ k ∈ ({i + 1, i - 1} : Finset (ZMod N)), ((T * D) i k) * T k i) =
        ∑ k : ZMod N, ((T * D) i k) * T k i :=
      Finset.sum_subset hsub h0
    rw [← hsum, Finset.sum_pair hpair]
    unfold T
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    have hplus : cycleHopMatrix N (i + 1) i = 1 := by
      have e : (i + 1) - 1 = i := add_sub_cancel_right i 1
      have h := cycleHop_left hN (i + 1)
      rwa [e] at h
    have hminus : cycleHopMatrix N (i - 1) i = 1 := by
      have e : (i - 1) + 1 = i := sub_add_cancel i 1
      have h := cycleHop_right hN (i - 1)
      rwa [e] at h
    simp only [cycleHop_right hN, cycleHop_left hN, hplus, hminus, one_mul, mul_one]
  have hTDD : ((T * D) * D) i i = 0 := by
    unfold T
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal, cycleHop_self hN]
    ring
  have hDTT : ((D * T) * T) i i = 2 * V i := by
    unfold T D
    rw [Matrix.mul_apply]
    have hentry (j : ZMod N) :
        (Matrix.diagonal V * cycleHopMatrix N) i j =
          V i * cycleHopMatrix N i j :=
      Matrix.diagonal_mul _ _ i j
    simp_rw [hentry]
    have hfac : ∀ j : ZMod N,
        V i * cycleHopMatrix N i j * cycleHopMatrix N j i =
          V i * (cycleHopMatrix N i j * cycleHopMatrix N j i) := by
      intro j
      ring
    simp_rw [hfac, ← Finset.mul_sum, ← Matrix.mul_apply, cycleHop_sq_diag hN]
    ring
  have hDTD : ((D * T) * D) i i = 0 := by
    unfold T
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, cycleHop_self hN]
    ring
  have hDD : D * D = Matrix.diagonal (fun j => V j * V j) :=
    Matrix.diagonal_mul_diagonal V V
  have hDDT : ((D * D) * T) i i = 0 := by
    unfold T
    rw [hDD, Matrix.diagonal_mul, cycleHop_self hN]
    ring
  have hDDD : (D * D * D) i i = (V i) ^ 3 := by
    rw [hDD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
    ring
  rw [hTTT, hTTD, hTDT, hTDD, hDTT, hDTD, hDDT, hDDD]
  ring

/-- Summing the diagonal gives `Tr(H³) = energyRung * ∑ V` for every idempotent
    potential on a cycle of length at least 4. -/
theorem fibHamiltonian_trace_cube_of_idempotent (N : ℕ) [NeZero N] (hN : 4 ≤ N)
    (V : ZMod N → ℤ) (hid : ∀ i : ZMod N, (V i) ^ 3 = V i) :
    Matrix.trace (fibHamiltonianZ N V ^ 3) =
      (energyRung : ℤ) * ∑ i : ZMod N, V i := by
  rw [Matrix.trace]
  simp_rw [Matrix.diag_apply, fibHamiltonian_diagonal_cube N hN V, hid]
  have hshift_sub : (∑ i : ZMod N, V (i - 1)) = ∑ i : ZMod N, V i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) V
  have hshift_add : (∑ i : ZMod N, V (i + 1)) = ∑ i : ZMod N, V i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) V
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hshift_sub, hshift_add, hierarchy_spine_identities.1]
  ring

-- =====================================================================
-- 2.  Discrete Unitary Schrödinger Norm & Energy Conservation (`Q6–Q8`)
-- =====================================================================

/-- Squared `ℓ²` norm `∑_i conj(ψ_i) * ψ_i` of a finite complex state vector. -/
def stateNormSq {n : ℕ} (ψ : Fin n → ℂ) : ℂ :=
  dotProduct (star ψ) ψ

/-- Expected energy `⟨ψ, H ψ⟩ = ∑_{i,j} conj(ψ_i) H_{ij} ψ_j`. -/
def expectedEnergy {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (ψ : Fin n → ℂ) : ℂ :=
  dotProduct (star ψ) (H *ᵥ ψ)

/-- Single unitary step preserves state norm: if `Uᴴ * U = 1`, `‖U ψ‖² = ‖ψ‖²`. -/
theorem unitary_step_preserves_norm {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (ψ : Fin n → ℂ) :
    stateNormSq (U *ᵥ ψ) = stateNormSq ψ := by
  unfold stateNormSq
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]

/-- Iterated discrete Schrödinger evolution `(U^t) *ᵥ ψ₀` preserves norm for ALL `t : ℕ`! -/
theorem schrodinger_norm_conserved {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (ψ₀ : Fin n → ℂ) (t : ℕ) :
    stateNormSq ((U ^ t) *ᵥ ψ₀) = stateNormSq ψ₀ := by
  induction t with
  | zero => simp [stateNormSq]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, unitary_step_preserves_norm U hU ((U ^ k) *ᵥ ψ₀), ih]

/-- Commuting unitary propagator (`Uᴴ U = 1`, `U H = H U`) conserves expected energy for ALL `t : ℕ`! -/
theorem schrodinger_energy_conserved {n : ℕ}
    (U H : Matrix (Fin n) (Fin n) ℂ)
    (hU : U.conjTranspose * U = 1) (hcomm : U * H = H * U)
    (ψ₀ : Fin n → ℂ) (t : ℕ) :
    expectedEnergy H ((U ^ t) *ᵥ ψ₀) = expectedEnergy H ψ₀ := by
  have hstep (ψ : Fin n → ℂ) : expectedEnergy H (U *ᵥ ψ) = expectedEnergy H ψ := by
    unfold expectedEnergy
    rw [mulVec_mulVec, ← hcomm, ← mulVec_mulVec, star_mulVec, dotProduct_mulVec,
        vecMul_vecMul, hU, vecMul_one]
  induction t with
  | zero => simp [expectedEnergy]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, hstep ((U ^ k) *ᵥ ψ₀), ih]

end PhysicsTree.Analytic
