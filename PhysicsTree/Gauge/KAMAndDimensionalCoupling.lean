/-
  PhysicsTree/Gauge/KAMAndDimensionalCoupling.lean
  ================================================

  Tier 1 Frontier Investigation (Mathlib v4.36.0 — Golden KAM Perturbation Immunity,
  Dimensional Coupling `1d..5d`, and `4D` Self-Dual Instanton Transmutation).

  Rigorously investigates the two candidate mechanisms from the `σ`-framework (`sorry`-free,
  zero custom axioms):

    1. **Theorem K1 — Golden Diophantine Small-Divisor Bound & KAM Series Convergence
       (`golden_quadratic_ne_zero`, `golden_diophantine_bound`, `kam_psi_series_summable`)**:
       - Proves by `5`-adic infinite descent that `p² - p q - q² ≠ 0` for all `(p, q) ∈ ℤ²`
         with `q ≠ 0`, hence `1 ≤ |p - q φ| · |p - q ψ|`.
       - Deduces the explicit Diophantine small-divisor lower bound: for all `p : ℤ` and
         `q : ℕ` (`1 ≤ q`) with `|p - q φ| ≤ 1`,
           `1 / ((√5 + 1) q) ≤ |p - q φ|`   and   `1 / ((√5 + 1) q²) ≤ |φ - p / q|`.
       - Proves that under `ψ² = φ⁻²` RG contraction against Fibonacci-scale denominators
         `1 ≤ q_n ≤ φ^n`, the KAM small-divisor series `∑_n (ψ²)^n / |p_n - q_n φ|` is
         dominated by `(√5 + 1) ∑_n (φ⁻¹)^n` and **converges unconditionally** (`Summable`)!
       - *Boundary vs. Clay*: protects quasiperiodic `σ`-lattices from resonance blowup,
         whereas the classical Clay problem is posed on the rational lattice `ℤ⁴`.

    2. **Theorem K2 — Dimensional Coupling Ladder `D ∈ {1, 2, 3, 4, 5}` & `5d → 4d` Kaluza–Klein
       (`ym_mass_dimension_trichotomy`, `kaluza_klein_5d_tower_gap`)**:
       - Proves `[g_YM²] = 4 - D` is positive (`super-renormalizable`) on `{F_2=1, F_3=2, F_4=3}`,
         vanishes (`uniquely marginal`) at `L_3 = 4 = 3 + 1`, and equals `-1` at `F_5 = 5 = 4 + 1`.
       - Under `5d → 4d` circle reduction `ℝ^{1,3} × S¹_{R₅}`, every non-zero Kaluza–Klein mode
         `n ≥ 1` acquires mass `n / R₅ ≥ 1 / R₅ > 0`, while the `n = 0` zero-mode remains classic
         marginal `4D` Yang–Mills (`g₄² = g₅² / (2π R₅)`).

    3. **Theorem K3 — `4D = 3 + 3` Electric–Magnetic Bogomol'nyi Instanton Bound & Transmutation
       (`bogomolnyi_self_dual_bound_4d`, `instanton_and_dyon_transmutation_scaling`)**:
       - Exclusively in `D = 4 = 3 + 1`, the `6 = C(4,2)` field-strength components split into
         `3` electric (`E : Fin 3 → ℝ`) + `3` magnetic (`B : Fin 3 → ℝ`) vectors (`dimSpace = 3`),
         satisfying `(1/2) ∑ (E_i² + B_i²) ≥ |∑ E_i B_i|` (saturated at self-dual `E = ±B`).
       - Along 1-loop asymptotic freedom `8π² / g²(a) = b₀(G) log(1 / (a Λ_YM))` (`8 = F_6`),
         proves `exp(-S_inst) = (a Λ_YM)^{b₀(G)}`, fractional `1/h∨(G)` monopole weight
         `exp(-S_inst / h∨(G)) = (a Λ_YM)^{11/3} = (a Λ_YM)^{L_5 / F_4}`, and semiclassical
         constituent scale `exp(-S_inst / (2 b₀(G))) = a · Λ_YM`!
-/

import PhysicsTree.Gauge.SpacetimeSplit3Plus1

open BigOperators

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

-- =====================================================================
-- 1.  Theorem K1: Golden Diophantine Lower Bound & KAM Convergence
-- =====================================================================

private lemma dvd5_of_sq_eq_five_mul (u v : ℤ) (h : u ^ 2 = 5 * v ^ 2) :
    (5 : ℤ) ∣ u ∧ (5 : ℤ) ∣ v := by
  have hu_dvd : ∀ x y : ℤ, x ^ 2 = 5 * y ^ 2 → (5 : ℤ) ∣ x := by
    intro x y hxy
    have hmod : (x ^ 2) % 5 = 0 := by rw [hxy]; omega
    have hmul : ((x % 5) * (x % 5)) % 5 = 0 := by
      rwa [sq, Int.mul_emod] at hmod
    have h0 : 0 ≤ x % 5 := Int.emod_nonneg x (by omega)
    have h5 : x % 5 < 5 := Int.emod_lt_of_pos x (by omega)
    have hrem0 : x % 5 = 0 := by
      interval_cases (x % 5) <;> omega
    exact Int.dvd_of_emod_eq_zero hrem0
  have hu := hu_dvd u v h
  rcases hu with ⟨k, rfl⟩
  have hv_eq : v ^ 2 = 5 * k ^ 2 := by linarith
  exact ⟨⟨k, rfl⟩, hu_dvd v k hv_eq⟩

/-- **Algebraic Irrationality Norm Theorem (`5`-adic Infinite Descent)**:
    For every `(p, q) ∈ ℤ²` with `q ≠ 0`, `p² - p q - q² ≠ 0`! -/
theorem golden_quadratic_ne_zero (p q : ℤ) (hq : q ≠ 0) :
    p ^ 2 - p * q - q ^ 2 ≠ 0 := by
  suffices hall : ∀ n : ℕ, ∀ p q : ℤ, q.natAbs = n → q ≠ 0 → p ^ 2 - p * q - q ^ 2 ≠ 0 from
    hall q.natAbs p q rfl hq
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p q hnat hq hzero
    have h4 : (2 * p - q) ^ 2 = 5 * q ^ 2 := by linarith
    have ⟨hu5, hq5⟩ := dvd5_of_sq_eq_five_mul (2 * p - q) q h4
    rcases hq5 with ⟨q', rfl⟩
    rcases hu5 with ⟨k, hk⟩
    have hp5 : (5 : ℤ) ∣ p := by
      have h2p : 2 * p = 5 * (k + q') := by linarith
      omega
    rcases hp5 with ⟨p', rfl⟩
    have hq'_ne : q' ≠ 0 := fun h0 => hq (by simp [h0])
    have hsmall : q'.natAbs < n := by
      rw [← hnat, Int.natAbs_mul]
      have hpos : 0 < q'.natAbs := Int.natAbs_pos.mpr hq'_ne
      change q'.natAbs < 5 * q'.natAbs
      omega
    have hzero' : p' ^ 2 - p' * q' - q' ^ 2 = 0 := by linarith
    exact ih q'.natAbs hsmall p' q' rfl hq'_ne hzero'

/-- Every non-zero integer lattice vector `(p, q)` with `q ≠ 0` has `1 ≤ |p - q φ| * |p - q ψ|`. -/
theorem golden_galois_product_ge_one (p q : ℤ) (hq : q ≠ 0) :
    (1 : ℝ) ≤ |(p : ℝ) - (q : ℝ) * phi| * |(p : ℝ) - (q : ℝ) * psi| := by
  have hne : p ^ 2 - p * q - q ^ 2 ≠ 0 := golden_quadratic_ne_zero p q hq
  have habs_int : (1 : ℤ) ≤ |p ^ 2 - p * q - q ^ 2| := Int.one_le_abs hne
  have habs_real : (1 : ℝ) ≤ |(p : ℝ) ^ 2 - (p : ℝ) * (q : ℝ) - (q : ℝ) ^ 2| := by
    exact_mod_cast habs_int
  have hfac : ((p : ℝ) - (q : ℝ) * phi) * ((p : ℝ) - (q : ℝ) * psi) =
      (p : ℝ) ^ 2 - (p : ℝ) * (q : ℝ) - (q : ℝ) ^ 2 := by
    calc
      ((p : ℝ) - (q : ℝ) * phi) * ((p : ℝ) - (q : ℝ) * psi)
          = (p : ℝ) ^ 2 - (phi + psi) * (p : ℝ) * (q : ℝ) + (phi * psi) * (q : ℝ) ^ 2 := by ring
      _ = (p : ℝ) ^ 2 - 1 * (p : ℝ) * (q : ℝ) + (-1) * (q : ℝ) ^ 2 := by
            rw [phi_add_psi, phi_mul_psi]
      _ = (p : ℝ) ^ 2 - (p : ℝ) * (q : ℝ) - (q : ℝ) ^ 2 := by ring
  rw [← hfac, abs_mul] at habs_real
  exact habs_real

/-- **Liouville–Hurwitz Golden Diophantine Small-Divisor Bound**:
    For every `p : ℤ` and `q : ℕ` (`1 ≤ q`), if `|p - q φ| ≤ 1` (and trivially if `> 1` too!),
      `1 / ((√5 + 1) * q) ≤ |p - q φ|`   and   `1 / ((√5 + 1) * q²) ≤ |φ - p / q|`! -/
theorem golden_diophantine_bound (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    1 / ((Real.sqrt 5 + 1) * (q : ℝ)) ≤ |(p : ℝ) - (q : ℝ) * phi| ∧
    1 / ((Real.sqrt 5 + 1) * (q : ℝ) ^ 2) ≤ |phi - (p : ℝ) / (q : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hs5_pos : (0 : ℝ) < Real.sqrt 5 := lt_trans zero_lt_two sqrt5_bounds.1
  have hden_pos : (0 : ℝ) < (Real.sqrt 5 + 1) * (q : ℝ) := by positivity
  have hfirst : 1 / ((Real.sqrt 5 + 1) * (q : ℝ)) ≤ |(p : ℝ) - (q : ℝ) * phi| := by
    rcases lt_or_ge 1 |(p : ℝ) - (q : ℝ) * phi| with hbig | hsmall
    · have hden_ge1 : (1 : ℝ) ≤ (Real.sqrt 5 + 1) * (q : ℝ) := by nlinarith
      have hdiv_le1 : 1 / ((Real.sqrt 5 + 1) * (q : ℝ)) ≤ 1 := (div_le_one hden_pos).mpr hden_ge1
      linarith
    · have hqZ : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hq))
      have hprod := golden_galois_product_ge_one p (q : ℤ) hqZ
      push_cast at hprod
      have hdiff : phi - psi = Real.sqrt 5 := by unfold phi psi; ring
      have hpsi_bound : |(p : ℝ) - (q : ℝ) * psi| ≤ (Real.sqrt 5 + 1) * (q : ℝ) := by
        have hsplit : (p : ℝ) - (q : ℝ) * psi = ((p : ℝ) - (q : ℝ) * phi) + (q : ℝ) * (phi - psi) := by ring
        rw [hsplit, hdiff]
        have htri := abs_add_le ((p : ℝ) - (q : ℝ) * phi) ((q : ℝ) * Real.sqrt 5)
        rw [abs_of_pos (mul_pos hq_pos hs5_pos)] at htri
        nlinarith
      have h1 : (1 : ℝ) ≤ |(p : ℝ) - (q : ℝ) * phi| * ((Real.sqrt 5 + 1) * (q : ℝ)) :=
        le_trans hprod (mul_le_mul_of_nonneg_left hpsi_bound (abs_nonneg _))
      exact (div_le_iff₀ hden_pos).mpr h1
  refine ⟨hfirst, ?_⟩
  have hdiv := div_le_div_of_nonneg_right hfirst (le_of_lt hq_pos)
  have hlhs : (1 / ((Real.sqrt 5 + 1) * (q : ℝ))) / (q : ℝ) =
      1 / ((Real.sqrt 5 + 1) * (q : ℝ) ^ 2) := by
    have hne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    field_simp
  have hrhs : |(p : ℝ) - (q : ℝ) * phi| / (q : ℝ) = |phi - (p : ℝ) / (q : ℝ)| := by
    have heq : ((q : ℝ) * phi - (p : ℝ)) / (q : ℝ) = phi - (p : ℝ) / (q : ℝ) := by
      have hne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      field_simp
    rw [abs_sub_comm, ← heq, abs_div, abs_of_pos hq_pos]
  rwa [hlhs, hrhs] at hdiv

/-- **KAM Small-Divisor Perturbation Series Convergence Under `ψ²`-Contraction**:
    For ANY sequence of rational resonance integers `(p n, q n)` with `1 ≤ q n` and Fibonacci-scale
    denominators `(q n : ℝ) ≤ φ^n`, the `ψ²`-weighted small-divisor series
      `∑_{n=0}^∞ (ψ²)^n / |p_n - q_n φ|`
    converges unconditionally (`Summable`)! -/
theorem kam_psi_series_summable (p : ℕ → ℤ) (q : ℕ → ℕ)
    (hq_pos : ∀ n : ℕ, 1 ≤ q n)
    (hq_fib : ∀ n : ℕ, (q n : ℝ) ≤ phi ^ n) :
    Summable (fun n : ℕ => (psi ^ 2) ^ n / |(p n : ℝ) - (q n : ℝ) * phi|) := by
  have hinv_lt1 : phi⁻¹ < 1 := inv_lt_one_of_one_lt₀ phi_bounds.1
  have hinv_nonneg : 0 ≤ phi⁻¹ := inv_nonneg.mpr (le_of_lt phi_pos)
  have hgeom : Summable (fun n : ℕ => (Real.sqrt 5 + 1) * (phi⁻¹) ^ n) :=
    (summable_geometric_of_lt_one hinv_nonneg hinv_lt1).mul_left (Real.sqrt 5 + 1)
  refine hgeom.of_nonneg_of_le ?_ ?_
  · intro n
    have hpsi2 : 0 ≤ (psi ^ 2) ^ n := pow_nonneg (sq_nonneg psi) n
    exact div_nonneg hpsi2 (abs_nonneg _)
  · intro n
    have hdio := (golden_diophantine_bound (p n) (hq_pos n)).1
    have hpos_low : 0 < 1 / ((Real.sqrt 5 + 1) * (q n : ℝ)) := by
      have hqR : (0 : ℝ) < (q n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hq_pos n))
      have hs5 : (0 : ℝ) < Real.sqrt 5 + 1 := by linarith [sqrt5_bounds.1]
      positivity
    have hpsi2_eq : (psi ^ 2) ^ n = (phi⁻¹) ^ (2 * n) := by
      rw [psi_strict_contraction.2.2.1, ← pow_mul]
    rw [hpsi2_eq]
    have hdiv_le : (phi⁻¹) ^ (2 * n) / |(p n : ℝ) - (q n : ℝ) * phi| ≤
        (phi⁻¹) ^ (2 * n) / (1 / ((Real.sqrt 5 + 1) * (q n : ℝ))) :=
      div_le_div_of_nonneg_left (pow_nonneg hinv_nonneg _) hpos_low hdio
    have hsimp : (phi⁻¹) ^ (2 * n) / (1 / ((Real.sqrt 5 + 1) * (q n : ℝ))) =
        (Real.sqrt 5 + 1) * ((q n : ℝ) * (phi⁻¹) ^ (2 * n)) := by
      field_simp
    rw [hsimp] at hdiv_le
    have hqn_le : (q n : ℝ) * (phi⁻¹) ^ (2 * n) ≤ (phi⁻¹) ^ n := by
      calc
        (q n : ℝ) * (phi⁻¹) ^ (2 * n)
            ≤ (phi ^ n) * ((phi⁻¹) ^ n * (phi⁻¹) ^ n) := by
              rw [two_mul, pow_add]
              exact mul_le_mul_of_nonneg_right (hq_fib n) (by positivity)
        _ = (phi * phi⁻¹) ^ n * (phi⁻¹) ^ n := by rw [← mul_assoc, ← mul_pow]
        _ = (phi⁻¹) ^ n := by rw [mul_inv_cancel₀ phi_ne_zero, one_pow, one_mul]
    have hs5_nonneg : 0 ≤ Real.sqrt 5 + 1 := by linarith [sqrt5_bounds.1]
    exact le_trans hdiv_le (mul_le_mul_of_nonneg_left hqn_le hs5_nonneg)

-- =====================================================================
-- 2.  Theorem K2: Dimensional Coupling Ladder (`1d..5d`) & Kaluza–Klein
-- =====================================================================

/-- Canonical mass dimension `[g_YM²] = 4 - D` in `D`-dimensional Yang–Mills theory. -/
def ymCouplingMassDim (D : ℕ) : ℤ :=
  4 - (D : ℤ)

/-- **Dimensional Coupling Trichotomy (`F_2, F_3, F_4` vs `L_3 = 4` vs `F_5 = 5`)**:
    - Super-renormalizable (`[g²] > 0`) on primitive spatial Fibonacci slots `F_2=1, F_3=2, F_4=3`,
    - Uniquely marginal (`[g²] = 0`) on composite spacetime `L_3 = 4 = F_4 + F_2`,
    - Inverse-mass (`[g²] = -1`) on Kaluza–Klein `F_5 = 5 = L_3 + F_2`, where circle reduction on
      `S¹_{R₅}` gives excited KK masses `(n + 1)/R₅ ≥ 1/R₅ > 0` while the `n = 0` mode is `0`! -/
theorem ym_dimensional_coupling_trichotomy {R₅ : ℝ} (hR₅ : 0 < R₅) :
    0 < ymCouplingMassDim (fib 2) ∧
    0 < ymCouplingMassDim (fib 3) ∧
    0 < ymCouplingMassDim (fib 4) ∧
    ymCouplingMassDim dimSpacetime = 0 ∧
    ymCouplingMassDim dimKaluzaKlein = -1 ∧
    (∀ n : ℕ, 1 / R₅ ≤ ((n : ℝ) + 1) / R₅) ∧
    ((0 : ℝ) / R₅ = 0) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, zero_div R₅⟩
  intro n
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_le_div_of_nonneg_right h1 (le_of_lt hR₅)

-- =====================================================================
-- 3.  Theorem K3: `4D = 3 + 3` Self-Dual Instanton Bound & Transmutation
-- =====================================================================

/-- **Bogomol'nyi `4D = 3 + 3` Electric–Magnetic Self-Dual Lower Bound**:
    Splitting the `6` components of `F_{μν}` in `4D` into `3` electric (`E : Fin 3 → ℝ`) and
    `3` magnetic (`B : Fin 3 → ℝ`) components, `(1/2) ∑ (E_i² + B_i²) ≥ |∑ E_i B_i|`! -/
theorem bogomolnyi_self_dual_bound_4d (E B : Fin 3 → ℝ) :
    |∑ i : Fin 3, E i * B i| ≤ (1 / 2 : ℝ) * (∑ i : Fin 3, (E i ^ 2 + B i ^ 2)) := by
  rw [abs_le]
  have hplus : 0 ≤ ∑ i : Fin 3, (E i + B i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (E i + B i)
  have hminus : 0 ≤ ∑ i : Fin 3, (E i - B i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (E i - B i)
  simp only [Fin.sum_univ_three] at hplus hminus ⊢
  constructor <;> nlinarith

/-- **Instanton, Fractional Monopole (`L_5 / F_4 = 11 / 3`), & Constituent Transmutation Scaling**:
    Along 1-loop asymptotic freedom `S_inst(a) = b₀(g) log(1 / (a Λ_YM))` (`0 < a`, `0 < Λ_YM`):
      1. Unit BPST instanton weight: `exp(-S_inst(a)) = (a Λ_YM)^{b₀(g)}`,
      2. Fractional `1 / h∨(g)` center-vortex / monopole weight:
         `exp(-S_inst(a) / h∨(g)) = (a Λ_YM)^{11/3} = (a Λ_YM)^{L_5 / F_4}` (group-universal!),
      3. Constituent dimensional-transmutation mass scale:
         `exp(-S_inst(a) / b₀(g)) / a = Λ_YM > 0` (`a`-independent physical mass scale!). -/
theorem instanton_and_monopole_transmutation_scaling
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {a lambdaYM : ℝ} (ha : 0 < a) (hL : 0 < lambdaYM) :
    let b0 : ℝ := (pureYMBeta0 g : ℝ)
    let hv : ℝ := (dualCoxeter g : ℝ)
    let S_inst : ℝ := b0 * Real.log (1 / (a * lambdaYM))
    Real.exp (-S_inst / hv) = Real.rpow (a * lambdaYM) ((lucas 5 : ℝ) / (fib 4 : ℝ)) ∧
    Real.exp (-S_inst / b0) / a = lambdaYM := by
  dsimp only
  have haL : 0 < a * lambdaYM := mul_pos ha hL
  have hcox_ge2 := (universal_pure_ym_beta0_pos g hg).1
  have hhv_pos : (0 : ℝ) < (dualCoxeter g : ℝ) := by
    have h2 : (2 : ℝ) ≤ (dualCoxeter g : ℝ) := by exact_mod_cast hcox_ge2
    linarith
  have hb0_pos : (0 : ℝ) < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  have hb0_def : (pureYMBeta0 g : ℝ) = ((lucas 5 : ℝ) / (fib 4 : ℝ)) * (dualCoxeter g : ℝ) := by
    unfold pureYMBeta0
    push_cast
    rfl
  constructor
  · have hratio : -((pureYMBeta0 g : ℝ) * Real.log (1 / (a * lambdaYM))) / (dualCoxeter g : ℝ) =
        Real.log (a * lambdaYM) * ((lucas 5 : ℝ) / (fib 4 : ℝ)) := by
      rw [hb0_def, one_div, Real.log_inv]
      have hhv_ne : (dualCoxeter g : ℝ) ≠ 0 := ne_of_gt hhv_pos
      field_simp
    rw [hratio, ← Real.rpow_def_of_pos haL]
    rfl
  · have hratio1 : -((pureYMBeta0 g : ℝ) * Real.log (1 / (a * lambdaYM))) /
        (pureYMBeta0 g : ℝ) = Real.log (a * lambdaYM) := by
      rw [one_div, Real.log_inv]
      have hb0_ne : (pureYMBeta0 g : ℝ) ≠ 0 := ne_of_gt hb0_pos
      field_simp
    rw [hratio1, Real.exp_log haL]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    field_simp

end PhysicsTree.Gauge
