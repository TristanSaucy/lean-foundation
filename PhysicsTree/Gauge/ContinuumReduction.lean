/-
  PhysicsTree/Gauge/ContinuumReduction.lean

  The fiber limit `R₅ → 0⁺` is the reduction of the continuum carrier to `ℝ⁴`.
  The substitution eigenvalues determine a subluminal boost on a 4-momentum:
  `γ = φ` and `β² = 1 - ψ²` satisfy `γ² (1 - β²) = 1`, so that boost preserves
  `k₀² - k₁² - k₂² - k₃²`.

  A shell vector has no 4-momentum. The same boost, applied through `jointBoost`,
  fixes the shell carrier. The shell shift multiplies an excited shell by
  `exp(-t M_k)` and the real part of its Osterwalder–Schrader product becomes
  `exp(-2 t M_k) < 1`, so the shift is not that boost. Rotations of `ℝ⁴` act
  as the identity on shell vectors. `G` stays indefinite,
  the shell stress still ignores the basepoint, and `ℓ_* → 0⁺` still sends
  `φ^n / ℓ_*` to `+∞` while the fiber propagator goes to `0`.
-/

import PhysicsTree.Gauge.MassInSpacetime
import PhysicsTree.Gauge.ReaderGaps
import PhysicsTree.Spacetime.Lorentz

namespace PhysicsTree.Gauge

open PhysicsTree.Analytic PhysicsTree.Core PhysicsTree.Spacetime

theorem fiber_reduction_isolates_r4 :
    dimKaluzaKlein = dimSpacetime + fib 2 ∧
      (∀ {t : ℝ} (n : ℕ), 0 < t → 1 ≤ n →
        Filter.Tendsto
          (fun R₅ : ℝ => Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :=
  ⟨fiber_r5_to_zero_isolates_4d_zero_mode.1,
    fiber_r5_to_zero_isolates_4d_zero_mode.2.2⟩

theorem golden_rapidity_subluminal : 0 < 1 - psi ^ 2 ∧ 1 - psi ^ 2 < 1 := by
  rw [ym_sigma_lattice_transfer_mass_gap.1]
  exact ⟨inv_pos.mpr phi_pos, inv_lt_one_of_one_lt₀ phi_bounds.1⟩

theorem substitution_boost_condition :
    phi ^ 2 * (1 - (Real.sqrt (1 - psi ^ 2)) ^ 2) = 1 := by
  have hnonneg : 0 ≤ 1 - psi ^ 2 := le_of_lt golden_rapidity_subluminal.1
  rw [Real.sq_sqrt hnonneg]
  calc
    phi ^ 2 * (1 - (1 - psi ^ 2)) = phi ^ 2 * psi ^ 2 := by ring
    _ = (phi * psi) ^ 2 := by ring
    _ = (-1 : ℝ) ^ 2 := by rw [phi_mul_psi]
    _ = 1 := by norm_num

theorem substitution_boost_preserves_minkowski (k0 k1 k2 k3 : ℝ) :
    minkowskiSq (phi * (k0 - Real.sqrt (1 - psi ^ 2) * k3)) k1 k2
        (phi * (k3 - Real.sqrt (1 - psi ^ 2) * k0)) =
      minkowskiSq k0 k1 k2 k3 :=
  minkowski_boost_invariance k0 k1 k2 k3 phi (Real.sqrt (1 - psi ^ 2))
    substitution_boost_condition

/-- The same boost fixes the shell carrier. It does not move a shell vector. -/
theorem golden_boost_fixes_shells (N : ℕ) (s : LocalizedTower N) :
    (jointBoost N phi (Real.sqrt (1 - psi ^ 2)) s).global = s.global :=
  boost_fixes_shell_carrier N phi (Real.sqrt (1 - psi ^ 2)) s

theorem shell_vec_self {N : ℕ} (k : Fin (N + 1)) :
    sigmaOSInner (sigmaShellVec k) (sigmaShellVec k) = 1 := by
  unfold sigmaOSInner sigmaShellVec
  simp only [map_zero, zero_mul, zero_add]
  have hsingle : ∑ j : Fin (N + 1),
      (if j = k then (1 : ℂ) else 0) = 1 := by
    simp
  have hterm : ∀ j : Fin (N + 1),
      (starRingEnd ℂ) (if j = k then (1 : ℂ) else 0) * (if j = k then (1 : ℂ) else 0) =
        if j = k then (1 : ℂ) else 0 := by
    intro j
    by_cases hj : j = k
    · simp [hj]
    · simp [hj]
  simp_rw [hterm, hsingle]

theorem shell_shift_self_re (g : CartanFamily) (N : ℕ) (t : ℝ) (k : Fin (N + 1)) :
    (sigmaOSInner (sigmaShiftLM g N t (sigmaShellVec k))
        (sigmaShiftLM g N t (sigmaShellVec k))).re =
      Real.exp (-(2 * t * sigmaModeMass g k.val)) := by
  classical
  rw [sigmaShiftLM_on_shell]
  unfold sigmaOSInner sigmaShellVec
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_zero, map_zero,
    zero_add]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true, mul_one]
    rw [RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.ofReal_re]
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  · intro j _ hj
    simp [hj, mul_zero, map_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

theorem shell_shift_drops_norm (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) (t : ℝ) (ht : 0 < t) (k : Fin (N + 1)) :
    (sigmaOSInner (sigmaShiftLM g N t (sigmaShellVec k))
        (sigmaShiftLM g N t (sigmaShellVec k))).re <
      (sigmaOSInner (sigmaShellVec k) (sigmaShellVec k)).re := by
  rw [shell_shift_self_re, shell_vec_self, Complex.one_re]
  have hM : 0 < sigmaModeMass g k.val :=
    lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k.val)
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith [ht, hM])

theorem shell_shift_not_rotation (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) (t : ℝ) (ht : 0 < t) (k : Fin (N + 1))
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) :
    (sigmaOSInner (sigmaShiftLM g N t (sigmaShellVec k))
        (sigmaShiftLM g N t (sigmaShellVec k))).re <
      (sigmaOSInner ((sigmaTowerContinuumOSData g hg N).rotateObsPlus R (sigmaShellVec k))
        ((sigmaTowerContinuumOSData g hg N).rotateObsPlus R (sigmaShellVec k))).re := by
  rw [shell_rotation_identity]
  exact shell_shift_drops_norm g hg N t ht k

theorem gram_survives_reduction (g : CartanFamily) (hg : isValidCompactSimple g) :
    sigmaTowerCurvatureTwoPoint g 0 ^ 2 - sigmaTowerCurvatureTwoPoint g (1 / 2) ^ 2 < 0 :=
  curvature_gram_det_neg g hg

theorem shell_stress_forgets_basepoint (g : CartanFamily) (N : ℕ) (s s' : StressSample N)
    (h : s.weight = s'.weight) (μ ν : Fin 4) :
    stressAt g N s μ ν = stressAt g N s' μ ν :=
  stress_ignores_point g N s s' h μ ν

theorem ell_star_is_not_fiber_reduction {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun R : ℝ => fiberWeight t R n) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun ell : ℝ => sigmaPropagatorMass ell n)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  fiber_limit_not_yukawa_limit ht hn

end PhysicsTree.Gauge
