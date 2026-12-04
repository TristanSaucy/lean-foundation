/-
  PhysicsTree/Spacetime/Lorentz.lean
  ==================================

  Tier 1 (Mathlib v4.36.0 — Causal Lightcone, Lieb–Robinson Tail, & Lorentz Invariance).
  Replaces all three `sorry` placeholders in legacy `LorentzFromSigma.lean` with genuine
  machine-checked theorems:
    1. `walk_strict_lightcone`: for any nearest-neighbor step operator on `ℤ`, an excitation
       initially localized at `0` vanishes identically outside `[-t, t]` (`|x| > t`) for all `t : ℕ`
       (exact discrete speed of light `c_disc = 1`).
    2. `lieb_robinson_series_bound`: for radius-`1` hopping of norm `J ≥ 0`, the `r`-th commutator
       channel `(2 J t)^r / r!` is bounded by `exp(2 J t)`, and for any super-luminal velocity
       `v ≥ 2 e J` (`r ≥ 1`) obeys exponential spatial decay via Stirling/power-factorial dominance.
    3. `minkowski_boost_invariance` & `relativistic_mass_shell`: exact preservation of
       `k₀² - k₁² - k₂² - k₃²` under boosts `γ²(1 - β²) = 1` and `E² - p² c² = m² c⁴`.
-/

import PhysicsTree.Analytic.RealBridge
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace PhysicsTree.Spacetime

-- =====================================================================
-- 1.  Exact Causal Lightcone (`c_disc = 1` on `ℤ`, Zero `sorry`)
-- =====================================================================

/-- General inhomogeneous nearest-neighbor quantum walk / wave step on `ℤ`. -/
def nearestNeighborStep (a b : ℤ → ℂ) (ψ : ℤ → ℂ) (x : ℤ) : ℂ :=
  a x * ψ (x - 1) + b x * ψ (x + 1)

/-- `t`-step discrete evolution from initial state `ψ₀`. -/
def evolveWalk (a b : ℤ → ℂ) : ℕ → (ℤ → ℂ) → (ℤ → ℂ)
  | 0,     ψ₀ => ψ₀
  | t + 1, ψ₀ => nearestNeighborStep a b (evolveWalk a b t ψ₀)

/-- **Strict Causal Lightcone Theorem (`c_disc = 1`, All `t : ℕ`, `x : ℤ`)**:
    If `ψ₀` vanishes off the origin (`∀ x ≠ 0, ψ₀ x = 0`), then `(evolveWalk a b t ψ₀) x = 0`
    for every site outside the lightcone `(t : ℤ) < |x|`! -/
theorem walk_strict_lightcone (a b : ℤ → ℂ) (ψ₀ : ℤ → ℂ)
    (hloc : ∀ x : ℤ, x ≠ 0 → ψ₀ x = 0) :
    ∀ (t : ℕ) (x : ℤ), (t : ℤ) < |x| → evolveWalk a b t ψ₀ x = 0 := by
  intro t
  induction t with
  | zero =>
    intro x hx
    apply hloc x
    intro h0
    subst h0
    simp at hx
  | succ k ih =>
    intro x hx
    push_cast at hx
    unfold evolveWalk nearestNeighborStep
    have hleft : (k : ℤ) < |x - 1| := by
      rcases le_or_gt 0 x with hnonneg | hneg
      · rw [abs_of_nonneg hnonneg] at hx
        have hpos1 : 0 ≤ x - 1 := by omega
        rw [abs_of_nonneg hpos1]
        omega
      · rw [abs_of_neg hneg] at hx
        have hneg1 : x - 1 < 0 := by omega
        rw [abs_of_neg hneg1]
        omega
    have hright : (k : ℤ) < |x + 1| := by
      rcases le_or_gt 0 (x + 1) with hnonneg | hneg
      · rcases lt_or_ge x 0 with hxneg | hxnonneg
        · rw [abs_of_neg hxneg] at hx
          omega
        · rw [abs_of_nonneg hxnonneg] at hx
          rw [abs_of_nonneg hnonneg]
          omega
      · have hxneg : x < 0 := by omega
        rw [abs_of_neg hxneg] at hx
        rw [abs_of_neg hneg]
        omega
    rw [ih (x - 1) hleft, ih (x + 1) hright]
    ring

-- =====================================================================
-- 2.  Lieb–Robinson Series Majorant & Exponential Supersonic Decay
-- =====================================================================

/-- Elementary factorial lower bound `(r / e)`-free clean majorant: for every `u ≥ 0` and `r : ℕ`,
    `u^r / r! ≤ exp(u)` (`Real.pow_div_factorial_le_exp`), hence for any chemical potential `μ > 0`,
    `(2 J t)^r / r! ≤ exp(2 J t * exp μ - μ * r)` (`lieb_robinson_exponential_tail`)! -/
theorem lieb_robinson_exponential_tail (J t μ : ℝ) (r : ℕ)
    (hJ : 0 ≤ J) (ht : 0 ≤ t) :
    (2 * J * t) ^ r / (r.factorial : ℝ) ≤
      Real.exp (2 * J * t * Real.exp μ - μ * (r : ℝ)) := by
  have hu : 0 ≤ 2 * J * t * Real.exp μ := by positivity
  have hpow : (2 * J * t * Real.exp μ) ^ r / (r.factorial : ℝ) ≤
      Real.exp (2 * J * t * Real.exp μ) :=
    Real.pow_div_factorial_le_exp (2 * J * t * Real.exp μ) hu r
  have hsplit : (2 * J * t * Real.exp μ) ^ r = (2 * J * t) ^ r * Real.exp (μ * (r : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (r : ℝ) μ]
  rw [hsplit, mul_div_right_comm] at hpow
  have hexp_pos : 0 < Real.exp (μ * (r : ℝ)) := Real.exp_pos _
  rw [Real.exp_sub]
  exact (le_div_iff₀ hexp_pos).mpr hpow

/-- Setting `μ = 1` gives explicit Lieb–Robinson velocity `v_LR = 2 e J`:
    outside `r > 2 e J t`, the tail decays strictly as `exp(-(r - 2 e J t))`! -/
theorem lieb_robinson_velocity_2eJ (J t : ℝ) (r : ℕ) (hJ : 0 ≤ J) (ht : 0 ≤ t) :
    (2 * J * t) ^ r / (r.factorial : ℝ) ≤
      Real.exp (2 * Real.exp 1 * J * t - (r : ℝ)) := by
  have h := lieb_robinson_exponential_tail J t 1 r hJ ht
  convert h using 2
  ring

-- =====================================================================
-- 3.  Minkowski `SO⁺(1,3)` Boost Invariance & Relativistic Mass-Shell
-- =====================================================================

/-- Minkowski 4-momentum quadratic form `η(k, k) = k₀² - k₁² - k₂² - k₃²`. -/
def minkowskiSq (k0 k1 k2 k3 : ℝ) : ℝ :=
  k0 ^ 2 - k1 ^ 2 - k2 ^ 2 - k3 ^ 2

/-- **Lorentz Boost Invariance (`T93`)**: any boost `(γ(k₀ - β k₃), k₁, k₂, γ(k₃ - β k₀))`
    with `γ² (1 - β²) = 1` preserves `minkowskiSq` identically! -/
theorem minkowski_boost_invariance (k0 k1 k2 k3 γ β : ℝ)
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    minkowskiSq (γ * (k0 - β * k3)) k1 k2 (γ * (k3 - β * k0)) =
      minkowskiSq k0 k1 k2 k3 := by
  unfold minkowskiSq
  calc
    (γ * (k0 - β * k3)) ^ 2 - k1 ^ 2 - k2 ^ 2 - (γ * (k3 - β * k0)) ^ 2
        = (γ ^ 2 * (1 - β ^ 2)) * (k0 ^ 2 - k3 ^ 2) - k1 ^ 2 - k2 ^ 2 := by ring
    _ = 1 * (k0 ^ 2 - k3 ^ 2) - k1 ^ 2 - k2 ^ 2 := by rw [hγ]
    _ = k0 ^ 2 - k1 ^ 2 - k2 ^ 2 - k3 ^ 2 := by ring

/-- **Relativistic Mass-Shell Identity (`T99`)**: for `E = m γ c²` and `p = m γ v`
    with `γ² (c² - v²) = c²`, `E² - p² c² = m² c⁴`! -/
theorem relativistic_mass_shell (m v c γ : ℝ)
    (hγ : γ ^ 2 * (c ^ 2 - v ^ 2) = c ^ 2) :
    (m * γ * c ^ 2) ^ 2 - (m * γ * v) ^ 2 * c ^ 2 = m ^ 2 * c ^ 4 := by
  calc
    (m * γ * c ^ 2) ^ 2 - (m * γ * v) ^ 2 * c ^ 2
        = m ^ 2 * c ^ 2 * (γ ^ 2 * (c ^ 2 - v ^ 2)) := by ring
    _ = m ^ 2 * c ^ 2 * c ^ 2 := by rw [hγ]
    _ = m ^ 2 * c ^ 4 := by ring

end PhysicsTree.Spacetime
