/-
  PhysicsTree/Gauge/FixedPointClosure.lean

  The empty word and the tower vacuum `(1, 0)` are fixed points of their own
  shifts. An orbit word is never empty, and a nonzero shell vector is not fixed.
  `G(0) = b₀(g)` is not the vacuum sandwich. For every valid `g`,
  `Δ_σ(g) > 13/4`.
-/

import PhysicsTree.Gauge.HolographicClosure
import PhysicsTree.Gauge.MassInSpacetime
import PhysicsTree.Gauge.PositiveShortDistance

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

theorem vacuum_fixed_by_shift (g : CartanFamily) (N : ℕ) (t : ℝ) :
    sigmaShiftLM g N t ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) =
      ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) := by
  apply Prod.ext
  · simp [sigmaShiftLM]
  · funext k
    simp [sigmaShiftLM]

theorem empty_word_and_vacuum_fixed (g : CartanFamily) (N : ℕ) (t : ℝ) (n : Nat) :
    sigmaApply ([] : Word) = [] ∧
      sigmaShiftLM g N t ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) =
        ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) ∧
      wOrbit n ≠ [] :=
  ⟨empty_word_is_fixed, vacuum_fixed_by_shift g N t, orbit_ne_empty n⟩

theorem shell_vector_not_fixed (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) (t : ℝ) (ht : 0 < t) (k : Fin (N + 1)) :
    sigmaShiftLM g N t (sigmaShellVec k) ≠ sigmaShellVec k := by
  have hM : 0 < sigmaModeMass g k.val :=
    lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k.val)
  have hexp : Real.exp (-(t * sigmaModeMass g k.val)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [ht, hM])
  intro hEq
  rw [sigmaShiftLM_on_shell] at hEq
  apply_fun (fun v : SigmaObsSpace N => v.2 k) at hEq
  have hre : Real.exp (-(t * sigmaModeMass g k.val)) = 1 := by
    apply Complex.ofReal_injective
    simpa [sigmaShellVec, Prod.smul_snd] using hEq
  exact hexp.ne hre

private theorem exp_quarter_lt_three_halves : Real.exp (1 / 4) < 3 / 2 := by
  have hle := Real.exp_bound' (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    (n := 4) (by decide)
  have hlt : (∑ m ∈ Finset.range 4, (1 / 4 : ℝ) ^ m / m.factorial) +
      (1 / 4 : ℝ) ^ 4 * ((4 : ℕ) + 1) / ((4 : ℕ).factorial * 4) < 3 / 2 := by
    norm_num
  exact lt_of_le_of_lt hle hlt

private theorem log_three_halves_gt_quarter : (1 / 4 : ℝ) < Real.log (3 / 2) := by
  have hpos : (0 : ℝ) < 3 / 2 := by norm_num
  rw [← Real.exp_lt_exp, Real.exp_log hpos]
  exact exp_quarter_lt_three_halves

private theorem phi_gt_three_halves : (3 / 2 : ℝ) < phi := by
  have hsqrt : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) ^ 2 < 5)
  unfold phi
  linarith

theorem casimir_gap_gt_mass_ratio (g : CartanFamily) (hg : isValidCompactSimple g) :
    ((13 / 4 : ℚ) : ℝ) < sigmaCasimirMassGap g := by
  have hlog_phi : (1 / 4 : ℝ) < Real.log phi := by
    have hlog32 : (1 / 4 : ℝ) < Real.log (3 / 2) := log_three_halves_gt_quarter
    have hpos32 : (0 : ℝ) < 3 / 2 := by norm_num
    exact lt_trans hlog32
      (Real.log_lt_log (x := (3 / 2 : ℝ)) (y := phi) hpos32 phi_gt_three_halves)
  have hb : ((22 / 3 : ℚ) : ℝ) ≤ (pureYMBeta0 g : ℝ) :=
    Rat.cast_le.mpr (universal_pure_ym_beta0_pos g hg).2.2.1
  have hlattice : sigmaLatticeMassGap = 2 * Real.log phi :=
    ym_sigma_lattice_transfer_mass_gap.2.2.1
  have hΔ : sigmaCasimirMassGap g = (pureYMBeta0 g : ℝ) * sigmaLatticeMassGap := rfl
  have hlower : ((11 / 3 : ℚ) : ℝ) < ((22 / 3 : ℚ) : ℝ) * (2 * Real.log phi) := by
    have htwo : (1 / 2 : ℝ) < 2 * Real.log phi := by linarith
    have hposlog : 0 < Real.log phi := lt_trans (by norm_num : (0 : ℝ) < 1 / 4) hlog_phi
    nlinarith
  have hcmp : ((13 / 4 : ℚ) : ℝ) < ((11 / 3 : ℚ) : ℝ) := by
    exact Rat.cast_lt.mpr (by norm_num)
  have hprod : ((22 / 3 : ℚ) : ℝ) * (2 * Real.log phi) ≤
      (pureYMBeta0 g : ℝ) * (2 * Real.log phi) :=
    mul_le_mul_of_nonneg_right hb (by linarith [hlog_phi])
  rw [hΔ, hlattice]
  exact lt_of_lt_of_le (lt_trans hcmp hlower) hprod

theorem distance_zero_ne_insertion_sandwich (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) :
    sigmaTowerCurvatureTwoPoint g 0 ≠
        (sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ))
          (curvatureEnd ((1 : ℂ), (0 : Fin (N + 1) → ℂ)))).re ∧
      (∀ (s : StressSample N) (μ ν : Fin 4),
        sigmaTowerCurvatureTwoPoint g 0 ≠
          (sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ))
            (stressAt g N s μ ν ((1 : ℂ), (0 : Fin (N + 1) → ℂ)))).re) := by
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) :=
    Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2
  have hG : sigmaTowerCurvatureTwoPoint g 0 = (pureYMBeta0 g : ℝ) := curvature_at_zero g
  have hcurv : sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ))
      (curvatureEnd ((1 : ℂ), (0 : Fin (N + 1) → ℂ))) = 0 := by
    rw [curvatureEnd_on_vacuum]
    simp [sigmaOSInner, sigmaShellVec]
  refine ⟨?_, ?_⟩
  · rw [hG, hcurv]
    simpa using hb.ne'
  · intro s μ ν
    rw [hG, stress_vacuum_sandwich]
    simpa using hb.ne'

end PhysicsTree.Gauge
