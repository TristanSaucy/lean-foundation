import PhysicsTree.Core.SigmaShellBinding
import PhysicsTree.Gauge.FixedPointClosure
import PhysicsTree.Gauge.SigmaTowerFieldTests
import PhysicsTree.Analytic.DiscreteQM

/-!
# Local dynamics, the McKay marks and the two dimensionless scale anchors

These equalities are internal to the σ formulas. In particular the time used
in `cc_first_mode` is specified, not selected by a cosmological equation.
-/

namespace PhysicsTree.Gauge.SigmaTower

open PhysicsTree.Core PhysicsTree.Analytic

/-- The same cubic trace controls *both* products, without dividing by a
possibly zero sum of site potentials. -/
theorem trace_bindings (n : ℕ) [NeZero n] (hn : 4 ≤ n) (V : ZMod n → ℤ)
    (hV : ∀ i, V i ^ 3 = V i) :
    let T := Matrix.trace (fibHamiltonianZ n V ^ 3)
    T * massRung = (N_hier : ℤ) * ∑ i, V i ∧
      T ^ 2 * icosVertices.length = (N_CC : ℤ) * (∑ i, V i) ^ 2 := by
  dsimp only
  rw [fibHamiltonian_trace_cube_of_idempotent n hn V hV, sigma_shell_binding.hierarchy.1,
    sigma_shell_binding.cosmological.1]
  push_cast
  constructor <;> ring

/-- In the E₈ specialization the Coxeter factor in the tower gap is the
sum of the nine marks, not the cover order or the vertex count. -/
theorem e8_gap :
    dualCoxeter .E8 = listSum irrepDims2I ∧ pureYMBeta0 .E8 = 110 ∧
    sigmaCasimirMassGap .E8 = 220 * Real.log phi := by
  have hcox : dualCoxeter .E8 = listSum irrepDims2I := sigma_shell_binding.marks.2.symm
  have hb : pureYMBeta0 .E8 = 110 := by
    rw [(universal_pure_ym_beta0_pos .E8 trivial).2.1, hcox, sigma_shell_binding.marks.2]
    norm_num
  refine ⟨hcox, hb, ?_⟩
  rw [(sigma_tower_ym_plumbing .E8 trivial).mass_formula, hb]
  push_cast
  ring

/-- The shell law is independent of the starting index and of the size of a step. -/
theorem stack (g : CartanFamily) (k r : ℕ) :
    sigmaModeMass g (k + r) = phi ^ r * sigmaModeMass g k := by
  rw [sigmaModeMass, sigmaModeMass, pow_add]
  ring

theorem anchor_shifts (g : CartanFamily) (k : ℕ) :
    sigmaModeMass g (k + N_hier) = hierarchyScaleReal * sigmaModeMass g k ∧
    cosmoConstantScaleReal * sigmaModeMass g (k + N_CC) = sigmaModeMass g k := by
  change _ = phi ^ (N_hier : ℝ) * _ ∧ phi ^ (-(N_CC : ℝ)) * _ = _
  rw [stack, stack g k N_CC, Real.rpow_neg phi_pos.le, Real.rpow_natCast, Real.rpow_natCast,
    inv_mul_cancel_left₀ (pow_ne_zero _ phi_ne_zero)]
  exact ⟨rfl, rfl⟩

/-- In multiplicative units the core balance is `Cσ · A^7 = φ^49`. -/
theorem anchor_balance :
    cosmoConstantScaleReal * hierarchyScaleReal ^ energyRung = phi ^ (energyRung * energyRung) := by
  change phi ^ (-(N_CC : ℝ)) * (phi ^ (N_hier : ℝ)) ^ energyRung = _
  rw [Real.rpow_neg phi_pos.le, Real.rpow_natCast, Real.rpow_natCast, ← pow_mul,
    Nat.mul_comm N_hier, ← sigma_shell_binding.balance, pow_add,
    inv_mul_cancel_left₀ (pow_ne_zero _ phi_ne_zero)]

theorem cc_transfer :
    cosmoConstantScaleReal = (psi ^ 2) ^ 294 ∧
    cosmoConstantScaleReal = Real.exp (-294 * sigmaLatticeMassGap) := by
  have h : cosmoConstantScaleReal = (psi ^ 2) ^ 294 := by
    change phi ^ (-(N_CC : ℝ)) = _
    rw [Real.rpow_neg phi_pos.le, Real.rpow_natCast, psi_strict_contraction.2.2.1,
      ← pow_mul, inv_pow, sigma_shell_binding.cosmological.2]
  exact ⟨h, h.trans (by simpa using ym_sigma_lattice_transfer_mass_gap.2.2.2.1 294)⟩

theorem cc_first_mode (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) :
    let t := 294 / (pureYMBeta0 g : ℝ)
    let v := curvatureEnd (N := N) (1, 0)
    0 < t ∧ cosmoConstantScaleReal = Real.exp (-t * sigmaCasimirMassGap g) ∧
      cosmoConstantScaleReal = (sigmaOSInner v (sigmaShiftLM g N t v)).re := by
  intro t v
  have hb : 0 < (pureYMBeta0 g : ℝ) :=
    Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2
  have h : cosmoConstantScaleReal = Real.exp (-t * sigmaCasimirMassGap g) := by
    rw [cc_transfer.2, sigmaCasimirMassGap]
    congr 1
    dsimp [t]
    field_simp
  exact ⟨div_pos (by norm_num) hb, h, h.trans (insertion_pairing g N t).symm⟩

/-- A positive scale is not the zero vacuum expectation of the shell stress. -/
theorem stress_not_cc (g : CartanFamily) (N : ℕ) (s : StressSample N) :
    (sigmaOSInner ((1 : ℂ), 0) (stressAt g N s 0 0 (1, 0))).re ≠ cosmoConstantScaleReal := by
  rw [stress_vacuum_sandwich, Complex.zero_re]
  exact structural_anchors_scales.2.2.1.ne

end PhysicsTree.Gauge.SigmaTower
