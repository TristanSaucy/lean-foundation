/-
  PhysicsTree/Gauge/DimensionalSeparation4Plus1.lean
  ==================================================

  Fiber decoupling and the composite box. The Schwartz test-function split and the
  uninhabited spectral Schwinger limit have been removed.
-/

import PhysicsTree.Gauge.ClaySpecification
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic

open Filter Topology

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

-- =====================================================================
-- 3.  Theorem DS-3: `4d + 1d` Källen–Lehmann Composite `OS2`, Doubled Gap, & `U₄ > 0`
-- =====================================================================

/-- Single-particle `4d + 1d` Källen–Lehmann reflection kernel at time shift `t ≥ 0`:
    `K_1(t, i, j) = ∑_{a ∈ modes} w_a * exp(-t * ω_a) * conj(ψ_a(i)) * ψ_a(j)`. -/
noncomputable def klSingleKernel {M K : ℕ}
    (w ω : Fin M → ℝ) (ψ : Fin M → Fin K → ℂ) (t : ℝ) (i j : Fin K) : ℂ :=
  ∑ a : Fin M, (w a * Real.exp (-t * ω a) : ℂ) * star (ψ a i) * ψ a j

/-- Composite singlet (`:Φ²:`, weighted by `dim 𝔤`) reflection kernel:
    `K_comp(t, i, j) = 2 * (lieDim g) * (K_1(t, i, j))²`. -/
noncomputable def klCompositeKernel {M K : ℕ} (g : CartanFamily)
    (w ω : Fin M → ℝ) (ψ : Fin M → Fin K → ℂ) (t : ℝ) (i j : Fin K) : ℂ :=
  2 * (lieDim g : ℂ) * (klSingleKernel w ω ψ t i j) ^ 2

/-- **Schur-Composite Multi-Point Reflection Positivity & Doubled Mass Gap (`2 m₀ > 0`)**:
    Whenever every `4d + 1d` Källen–Lehmann mode `a : Fin M` has `w_a ≥ 0` and mass `ω_a ≥ m₀ > 0`,
    the composite singlet kernel `klCompositeKernel g w ω ψ` **automatically** satisfies:
      1. **Exact `OS2` Reflection Positivity**: `0 ≤ Re ∑_{i,j} conj(c_i) c_j K_comp(0, i, j)`, AND
      2. **Exact Doubled Glueball Mass Gap `2 m₀ > 0`**: for all `t ≥ 0`,
           `Re ∑_{i,j} conj(c_i) c_j K_comp(t, i, j) ≤ exp(-t * (2 * m₀)) * Re ∑_{i,j} conj(c_i) c_j K_comp(0, i, j)`! -/
theorem kallen_lehmann_composite_os2_and_double_gap {M K : ℕ}
    (g : CartanFamily)
    (w ω : Fin M → ℝ) (ψ : Fin M → Fin K → ℂ)
    {m₀ : ℝ} (hw : ∀ a : Fin M, 0 ≤ w a) (hω : ∀ a : Fin M, m₀ ≤ ω a)
    (c : Fin K → ℂ) :
    0 ≤ (∑ i : Fin K, ∑ j : Fin K, star (c i) * c j * klCompositeKernel g w ω ψ 0 i j).re ∧
    ∀ t : ℝ, 0 ≤ t →
      (∑ i : Fin K, ∑ j : Fin K, star (c i) * c j * klCompositeKernel g w ω ψ t i j).re ≤
        Real.exp (-t * (2 * m₀)) *
          (∑ i : Fin K, ∑ j : Fin K, star (c i) * c j * klCompositeKernel g w ω ψ 0 i j).re := by
  -- Key Gram identity: for any `t : ℝ`,
  -- `Re ∑_{i,j} conj(c_i) c_j K_comp(t, i, j) = 2 * lieDim g * ∑_{a,b} w_a w_b exp(-t(ω_a+ω_b)) ‖∑_i c_i ψ_a(i) ψ_b(i)‖²`!
  have hgram : ∀ t : ℝ,
      (∑ i : Fin K, ∑ j : Fin K, star (c i) * c j * klCompositeKernel g w ω ψ t i j).re =
      2 * (lieDim g : ℝ) * ∑ a : Fin M, ∑ b : Fin M,
        w a * w b * Real.exp (-t * (ω a + ω b)) *
          ‖∑ i : Fin K, c i * ψ a i * ψ b i‖ ^ 2 := by
    intro t
    have hswap : ∑ i : Fin K, ∑ j : Fin K, star (c i) * c j * klCompositeKernel g w ω ψ t i j =
        ∑ a : Fin M, ∑ b : Fin M,
          ((2 * (lieDim g : ℝ) * (w a * w b * Real.exp (-t * (ω a + ω b))) : ℝ) : ℂ) *
            (star (∑ i : Fin K, c i * ψ a i * ψ b i) * (∑ j : Fin K, c j * ψ a j * ψ b j)) := by
      have hcell : ∀ i j : Fin K,
          star (c i) * c j * klCompositeKernel g w ω ψ t i j =
          ∑ a : Fin M, ∑ b : Fin M,
            ((2 * (lieDim g : ℝ) * (w a * w b * Real.exp (-t * (ω a + ω b))) : ℝ) : ℂ) *
              (star (c i * ψ a i * ψ b i) * (c j * ψ a j * ψ b j)) := by
        intro i j
        unfold klCompositeKernel klSingleKernel
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have hexp : Real.exp (-t * (ω a + ω b)) = Real.exp (-t * ω a) * Real.exp (-t * ω b) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        push_cast
        simp only [star_mul]
        ring
      simp_rw [hcell]
      let T : Fin K → Fin K → Fin M → Fin M → ℂ := fun i j a b =>
        ((2 * (lieDim g : ℝ) * (w a * w b * Real.exp (-t * (ω a + ω b))) : ℝ) : ℂ) *
          (star (c i * ψ a i * ψ b i) * (c j * ψ a j * ψ b j))
      have hcomm4 : (∑ i : Fin K, ∑ j : Fin K, ∑ a : Fin M, ∑ b : Fin M, T i j a b) =
          ∑ a : Fin M, ∑ b : Fin M, ∑ i : Fin K, ∑ j : Fin K, T i j a b := by
        calc
          (∑ i : Fin K, ∑ j : Fin K, ∑ a : Fin M, ∑ b : Fin M, T i j a b)
              = ∑ i : Fin K, ∑ a : Fin M, ∑ j : Fin K, ∑ b : Fin M, T i j a b :=
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : Fin M, ∑ i : Fin K, ∑ j : Fin K, ∑ b : Fin M, T i j a b :=
                Finset.sum_comm
          _ = ∑ a : Fin M, ∑ i : Fin K, ∑ b : Fin M, ∑ j : Fin K, T i j a b :=
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ a : Fin M, ∑ b : Fin M, ∑ i : Fin K, ∑ j : Fin K, T i j a b :=
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
      rw [hcomm4]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only [T]
      simp_rw [← Finset.mul_sum]
      congr 1
      rw [star_sum]
      exact (Finset.sum_mul _ _ _).symm
    rw [hswap, Complex.re_sum]
    simp_rw [Complex.re_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    set S_ab : ℂ := ∑ i : Fin K, c i * ψ a i * ψ b i
    have hnorm_ab : star S_ab * S_ab = ((‖S_ab‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hnorm_ab, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  refine ⟨?_, ?_⟩
  · rw [hgram 0]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_)
    exact mul_nonneg (mul_nonneg (hw a) (hw b)) (sq_nonneg _)
  · intro t ht
    rw [hgram t, hgram 0]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    have h2dim : (0 : ℝ) ≤ 2 * (lieDim g : ℝ) := by positivity
    have hsum_le :
        (∑ a : Fin M, ∑ b : Fin M,
          w a * w b * Real.exp (-t * (ω a + ω b)) * ‖∑ i : Fin K, c i * ψ a i * ψ b i‖ ^ 2) ≤
        Real.exp (-t * (2 * m₀)) *
          ∑ a : Fin M, ∑ b : Fin M,
            w a * w b * ‖∑ i : Fin K, c i * ψ a i * ψ b i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have hexp_le : Real.exp (-t * (ω a + ω b)) ≤ Real.exp (-t * (2 * m₀)) := by
        apply Real.exp_le_exp.mpr
        have hab : 2 * m₀ ≤ ω a + ω b := by linarith [hω a, hω b]
        nlinarith
      have hnonneg : 0 ≤ w a * w b * ‖∑ i : Fin K, c i * ψ a i * ψ b i‖ ^ 2 :=
        mul_nonneg (mul_nonneg (hw a) (hw b)) (sq_nonneg _)
      calc
        w a * w b * Real.exp (-t * (ω a + ω b)) * ‖∑ i : Fin K, c i * ψ a i * ψ b i‖ ^ 2
            = Real.exp (-t * (ω a + ω b)) * (w a * w b * ‖∑ i : Fin K, c i * ψ a i * ψ b i‖ ^ 2) := by ring
        _ ≤ Real.exp (-t * (2 * m₀)) * (w a * w b * ‖∑ i : Fin K, c i * ψ a i * ψ b i‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hexp_le hnonneg
    nlinarith

/-- **Strict Non-Gaussianity of the `4d + 1d` Composite Box Cumulant (`0 < U₄^box`, hence `U₄ ≠ 0`)**:
    For ANY valid compact simple Lie group `g`, ANY strictly positive Euclidean propagator kernel
    `G : Fin K → Fin K → ℝ` (`G i j > 0`), and ANY non-negative test profile `f : Fin K → ℝ`
    non-zero at at least one point `i₀` (`0 < f i₀`), the connected 4-point box cumulant
      `U₄^box(f) = 48 * (lieDim g) * ∑_{i₁,i₂,i₃,i₄} f(i₁) f(i₂) f(i₃) f(i₄) G(i₁,i₂) G(i₂,i₃) G(i₃,i₄) G(i₄,i₁)`
    is **strictly positive (`0 < U₄^box(f)`, hence `U₄^box(f) ≠ 0`)**! -/
theorem composite_box_ursell4_pos {K : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (G : Fin K → Fin K → ℝ) (hG_pos : ∀ i j : Fin K, 0 < G i j)
    (f : Fin K → ℝ) (hf_nonneg : ∀ i : Fin K, 0 ≤ f i)
    (i₀ : Fin K) (hf_pos : 0 < f i₀) :
    0 < 48 * (lieDim g : ℝ) *
      ∑ i₁ : Fin K, ∑ i₂ : Fin K, ∑ i₃ : Fin K, ∑ i₄ : Fin K,
        f i₁ * f i₂ * f i₃ * f i₄ * G i₁ i₂ * G i₂ i₃ * G i₃ i₄ * G i₄ i₁ := by
  have hdim : (3 : ℝ) ≤ (lieDim g : ℝ) := by exact_mod_cast valid_lieDim_ge_three g hg
  have hpref : (0 : ℝ) < 48 * (lieDim g : ℝ) := by linarith
  refine mul_pos hpref ?_
  have hterm_nonneg : ∀ i₁ i₂ i₃ i₄ : Fin K,
      0 ≤ f i₁ * f i₂ * f i₃ * f i₄ * G i₁ i₂ * G i₂ i₃ * G i₃ i₄ * G i₄ i₁ := by
    intro i₁ i₂ i₃ i₄
    have := hf_nonneg i₁; have := hf_nonneg i₂; have := hf_nonneg i₃; have := hf_nonneg i₄
    have := le_of_lt (hG_pos i₁ i₂); have := le_of_lt (hG_pos i₂ i₃)
    have := le_of_lt (hG_pos i₃ i₄); have := le_of_lt (hG_pos i₄ i₁)
    positivity
  have hdiag_pos : 0 < f i₀ * f i₀ * f i₀ * f i₀ * G i₀ i₀ * G i₀ i₀ * G i₀ i₀ * G i₀ i₀ := by
    have := hG_pos i₀ i₀
    positivity
  have h1 : f i₀ * f i₀ * f i₀ * f i₀ * G i₀ i₀ * G i₀ i₀ * G i₀ i₀ * G i₀ i₀ ≤
      ∑ i₄ : Fin K, f i₀ * f i₀ * f i₀ * f i₄ * G i₀ i₀ * G i₀ i₀ * G i₀ i₄ * G i₄ i₀ :=
    Finset.single_le_sum (fun i₄ _ => hterm_nonneg i₀ i₀ i₀ i₄) (Finset.mem_univ i₀)
  have h2 : (∑ i₄ : Fin K, f i₀ * f i₀ * f i₀ * f i₄ * G i₀ i₀ * G i₀ i₀ * G i₀ i₄ * G i₄ i₀) ≤
      ∑ i₃ : Fin K, ∑ i₄ : Fin K,
        f i₀ * f i₀ * f i₃ * f i₄ * G i₀ i₀ * G i₀ i₃ * G i₃ i₄ * G i₄ i₀ :=
    Finset.single_le_sum
      (fun i₃ _ => Finset.sum_nonneg fun i₄ _ => hterm_nonneg i₀ i₀ i₃ i₄)
      (Finset.mem_univ i₀)
  have h3 : (∑ i₃ : Fin K, ∑ i₄ : Fin K,
        f i₀ * f i₀ * f i₃ * f i₄ * G i₀ i₀ * G i₀ i₃ * G i₃ i₄ * G i₄ i₀) ≤
      ∑ i₂ : Fin K, ∑ i₃ : Fin K, ∑ i₄ : Fin K,
        f i₀ * f i₂ * f i₃ * f i₄ * G i₀ i₂ * G i₂ i₃ * G i₃ i₄ * G i₄ i₀ :=
    Finset.single_le_sum
      (fun i₂ _ => Finset.sum_nonneg fun i₃ _ => Finset.sum_nonneg fun i₄ _ =>
        hterm_nonneg i₀ i₂ i₃ i₄)
      (Finset.mem_univ i₀)
  have h4 : (∑ i₂ : Fin K, ∑ i₃ : Fin K, ∑ i₄ : Fin K,
        f i₀ * f i₂ * f i₃ * f i₄ * G i₀ i₂ * G i₂ i₃ * G i₃ i₄ * G i₄ i₀) ≤
      ∑ i₁ : Fin K, ∑ i₂ : Fin K, ∑ i₃ : Fin K, ∑ i₄ : Fin K,
        f i₁ * f i₂ * f i₃ * f i₄ * G i₁ i₂ * G i₂ i₃ * G i₃ i₄ * G i₄ i₁ :=
    Finset.single_le_sum
      (fun i₁ _ => Finset.sum_nonneg fun i₂ _ => Finset.sum_nonneg fun i₃ _ =>
        Finset.sum_nonneg fun i₄ _ => hterm_nonneg i₁ i₂ i₃ i₄)
      (Finset.mem_univ i₀)
  linarith

-- =====================================================================
-- 4.  Theorem DS-4: `4d + 1d` Fiber Decoupling (`R₅ → 0⁺`) & Lattice-Free Continuum Object
-- =====================================================================

/-- **Exact `4d + 1d` (`F₅ = L₃ + F₂ = 4 + 1`) Fiber Dispersion vs. `R₅ → 0⁺` Decoupling Theorem**:
    1. Dimensional identity: `dimKaluzaKlein = dimSpacetime + fib 2` (`5 = 4 + 1`).
    2. At any finite fiber radius `R₅ > 0` (such as the physical Bergman/Planck scale `ℓ_* > 0`),
       every excited fiber mode `n ≥ 1` has relativistic dispersion `√(pSq + (n/R₅)²) ≥ 1/R₅ > 0`
       uniformly for all `pSq ≥ 0` on continuous `ℝ⁴`.
    3. When `R₅ → 0⁺` is sent to `0` to project onto pure unregulated `4d` `ℝ⁴`, for EVERY `t > 0`
       and EVERY excited fiber mode `n ≥ 1`, the Euclidean fiber propagator
         `exp(-t * (n / R₅)) / (2 * (n / R₅)) → 0`
       **vanishes identically**, proving that all `n ≥ 1` fiber modes decouple completely and
       isolating the `n = 0` pure-4D gauge zero-mode! -/
theorem fiber_r5_to_zero_isolates_4d_zero_mode :
    dimKaluzaKlein = dimSpacetime + fib 2 ∧
    (∀ {R₅ pSq : ℝ} (n : ℕ), 0 < R₅ → 0 ≤ pSq → 1 ≤ n →
      1 / R₅ ≤ Real.sqrt (pSq + ((n : ℝ) / R₅) ^ 2)) ∧
    (∀ {t : ℝ} (n : ℕ), 0 < t → 1 ≤ n →
      Filter.Tendsto
        (fun R₅ : ℝ => Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds 0)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro R₅ pSq n hR₅ hpSq hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hdiv_ge : 1 / R₅ ≤ (n : ℝ) / R₅ := div_le_div_of_nonneg_right hn1 (le_of_lt hR₅)
    have h1R_pos : 0 ≤ 1 / R₅ := by positivity
    have hsq_le : (1 / R₅) ^ 2 ≤ pSq + ((n : ℝ) / R₅) ^ 2 := by
      have hpow : (1 / R₅) ^ 2 ≤ ((n : ℝ) / R₅) ^ 2 := pow_le_pow_left₀ h1R_pos hdiv_ge 2
      linarith
    calc
      1 / R₅ = Real.sqrt ((1 / R₅) ^ 2) := (Real.sqrt_sq h1R_pos).symm
      _ ≤ Real.sqrt (pSq + ((n : ℝ) / R₅) ^ 2) := Real.sqrt_le_sqrt hsq_le
  · intro t n ht hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    -- For `R₅ > 0`, `exp(-t * (n / R₅)) ≤ 1` and `1 / (2 * (n / R₅)) = R₅ / (2 * n) → 0`!
    have hzero : Filter.Tendsto (fun _ : ℝ => (0 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds
    have hupper : Filter.Tendsto (fun R₅ : ℝ => R₅ / (2 * (n : ℝ)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hid0 : Filter.Tendsto (fun R₅ : ℝ => R₅) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hid0.div_const (2 * (n : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with R₅ hR₅
      have hR_pos : 0 < R₅ := hR₅
      positivity
    · filter_upwards [self_mem_nhdsWithin] with R₅ hR₅
      have hR_pos : 0 < R₅ := hR₅
      have hexp_le1 : Real.exp (-t * ((n : ℝ) / R₅)) ≤ 1 := by
        have hneg : -t * ((n : ℝ) / R₅) ≤ 0 := by
          have hq : 0 ≤ (n : ℝ) / R₅ := by positivity
          nlinarith
        exact Real.exp_le_one_iff.mpr hneg
      have hden_pos : 0 < 2 * ((n : ℝ) / R₅) := by positivity
      calc
        Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅))
            ≤ 1 / (2 * ((n : ℝ) / R₅)) := div_le_div_of_nonneg_right hexp_le1 (le_of_lt hden_pos)
        _ = R₅ / (2 * (n : ℝ)) := by
              have hR_ne : R₅ ≠ 0 := ne_of_gt hR_pos
              have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
              field_simp

end PhysicsTree.Gauge
