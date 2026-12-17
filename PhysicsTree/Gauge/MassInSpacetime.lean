/-
  PhysicsTree/Gauge/MassInSpacetime.lean

  `13/4 = massRung / dimSpacetime` is the lower bound of `(D^ev)²` on the
  `S³` root sector. It is not an excitation count, not the pure-glue
  coefficient, not the stress vacuum sandwich, and not the fiber zero-mode
  weight. The fiber limit `R → 0⁺` sends an excited weight to `0`. The
  fundamental-length limit `ℓ_* → 0⁺` sends `φ^n / ℓ_*` to `+∞`.
-/

import PhysicsTree.Gauge.FiberModeOperators
import PhysicsTree.Gauge.YangMillsGap

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

theorem mass_over_spacetime (k : ℕ) :
    (13 / 4 : ℚ) ≤ su5RootDiracSq k ∧
      (13 / 4 : ℚ) = (massRung : ℚ) / (dimSpacetime : ℚ) :=
  ⟨(ym_s3_dirac_and_su5_root_gap k).1, (ym_s3_dirac_and_su5_root_gap k).2.1⟩

theorem mass_ratio_not_excitation_count :
    ¬ ∃ k : ℕ, (massRung : ℚ) / (dimSpacetime : ℚ) = (k : ℚ) := by
  intro ⟨k, hk⟩
  rw [← (ym_s3_dirac_and_su5_root_gap 0).2.1] at hk
  have hmul : (13 : ℚ) = (k * 4 : ℕ) := by
    have hfour : (13 : ℚ) = (k : ℚ) * 4 := by
      simpa [div_eq_iff (by norm_num : (4 : ℚ) ≠ 0), mul_comm] using hk
    simpa [Nat.cast_mul] using hfour
  have hnat : 13 = k * 4 := Nat.cast_injective hmul
  have hmod : 13 % 4 = (k * 4) % 4 := congrArg (fun n => n % 4) hnat
  rw [mul_comm k 4, Nat.mul_mod_right] at hmod
  have hone : 13 % 4 = 1 := by decide
  exact absurd (hone.symm.trans hmod) (by decide)

theorem energy_rung_below_pure_glue (g : CartanFamily) (hg : isValidCompactSimple g) :
    (energyRung : ℚ) < pureYMBeta0 g ∧
      (11 / 3 : ℚ) * (fib 4 : ℚ) - (4 / 3 : ℚ) * (1 / 2) * 6 = (energyRung : ℚ) := by
  have h7 : energyRung = 7 := hierarchy_spine_identities.1
  have hle : (22 / 3 : ℚ) ≤ pureYMBeta0 g := (universal_pure_ym_beta0_pos g hg).2.2.1
  have hlt : (7 : ℚ) < 22 / 3 := by norm_num
  have hflav := ym_qcd_asymptotic_freedom_lucas
  refine ⟨?_, hflav.1.trans hflav.2.1⟩
  rw [h7]
  exact lt_of_lt_of_le hlt hle

theorem stress_sandwich_not_mass_ratio (g : CartanFamily) (N : ℕ) (s : StressSample N)
    (μ ν : Fin 4) :
    sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ))
        (stressAt g N s μ ν ((1 : ℂ), (0 : Fin (N + 1) → ℂ))) ≠
      ((13 / 4 : ℝ) : ℂ) := by
  rw [stress_vacuum_sandwich]
  exact (Complex.ofReal_ne_zero.mpr (by norm_num : (13 / 4 : ℝ) ≠ 0)).symm

theorem fiber_zero_weight_not_mass_ratio (t R : ℝ) :
    fiberWeight t R 0 = 1 ∧ (1 : ℚ) ≠ 13 / 4 :=
  ⟨fiberWeight_zero t R, by norm_num⟩

theorem shell_mass_beside_ratio (g : CartanFamily) (k : ℕ) :
    sigmaModeMass g k = phi ^ k * sigmaCasimirMassGap g :=
  shell_mass_formula g k

private theorem tendsto_pos_div_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun R : ℝ => c / R) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  have hmax : (0 : ℝ) < max b 1 := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  have hε : 0 < c / max b 1 := div_pos hc hmax
  have hmem : Set.Ioo (0 : ℝ) (c / max b 1) ∈ nhdsWithin 0 (Set.Ioi 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (c / max b 1), isOpen_Iio, Set.mem_Iio.mpr hε, ?_⟩
    intro R ⟨hRε, hR0⟩
    exact ⟨hR0, hRε⟩
  filter_upwards [hmem] with R hR
  have hR0 : 0 < R := hR.1
  have hRε : R < c / max b 1 := hR.2
  have hmul : R * max b 1 < c := by
    simpa [mul_comm] using (lt_div_iff₀ hmax).mp hRε
  have hgt : max b 1 < c / R := by
    rw [lt_div_iff₀ hR0]
    simpa [mul_comm] using hmul
  exact le_of_lt (lt_of_le_of_lt (le_max_left b 1) hgt)

theorem yukawa_tendsto_atTop (n : ℕ) :
    Filter.Tendsto (fun ell : ℝ => sigmaPropagatorMass ell n)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  simpa [sigmaPropagatorMass] using tendsto_pos_div_atTop (pow_pos phi_pos n)

theorem fiber_limit_not_yukawa_limit {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun R : ℝ => fiberWeight t R n)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun ell : ℝ => sigmaPropagatorMass ell n)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  ⟨fiberWeight_excited_tendsto ht hn, yukawa_tendsto_atTop n⟩

end PhysicsTree.Gauge
