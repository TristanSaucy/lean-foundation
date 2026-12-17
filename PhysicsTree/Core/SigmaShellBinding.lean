import PhysicsTree.Core.BlindParticles
import PhysicsTree.Core.McKay

/-!
# The arithmetic shared by the local σ rule and the icosahedral shell

The counts below use the existing words, vertices, Cartan matrix and labels.
They are not observations of an energy density or laws of cosmic evolution.
-/

namespace PhysicsTree.Core

structure SigmaShellBinding : Prop where
  distinction : Mark.High ≠ Mark.Low
  rule : ∀ r : BinRule2, (isLivingRule r && isCanonicalOrientation r) = true ↔ r = sigmaBinRule
  fixed : ∀ w : Word, sigmaApply w = w ↔ w = []
  spacetime : dimSpacetime = dimSpace + dimTime ∧ dimSpacetime = 4
  energy : energyRung = lucas dimSpacetime ∧ energyRung = 7
  mass : massRung = fib energyRung ∧ (wOrbit 5).length = massRung ∧ massRung = 13
  shell : icosVertices.length = dimGSM ∧ icosVertices.length + 1 = massRung
  square : fib 12 = icosVertices.length * icosVertices.length ∧ icosaShellDoF = 144
  hierarchy : N_hier = energyRung * massRung ∧ N_hier = 91
  cosmological : N_CC = energyRung * energyRung * icosVertices.length ∧ N_CC = 588
  balance : N_CC + energyRung * energyRung = energyRung * N_hier
  cover : binaryIcosahedral2I.length = 2 * icosVertices.length * dimKaluzaKlein ∧
    binaryIcosahedral2I.length = 120
  marks : listSumSq irrepDims2I = binaryIcosahedral2I.length ∧ listSum irrepDims2I = 30
  affine : matVecInt affineE8Cartan (irrepDims2I.map Int.ofNat) = [0, 0, 0, 0, 0, 0, 0, 0, 0]
  rank : lieRank CartanFamily.E8 = fib 6 ∧ lieDim CartanFamily.E8 = 248
  addresses : obsAddress .Omega_L = (-4, 2) ∧ obsAddress .Omega_c = (2, -3) ∧
    obsAddress .Omega_b = (-3, -2)

theorem sigma_shell_binding : SigmaShellBinding := by
  obtain ⟨e, m, h, _, _, _, s, sq, c, _⟩ := hierarchy_spine_identities
  obtain ⟨_, d2, d, _, null, _⟩ := mckay_2I_E8_and_2T_E6_theorem
  have vertices := icoshell_golden_axis.1
  have size := binary_icosahedral_2I_order_and_center.2.1
  exact {
    distinction := distinction_nonempty
    rule := sigmaBinRule_unique
    fixed := nst_unique_fixed_word
    spacetime := ⟨spacetime_eq_space_add_time.2.2.2.1, spacetime_eq_space_add_time.1⟩
    energy := ⟨rfl, e⟩
    mass := ⟨rfl, wOrbit_length 5, m⟩
    shell := ⟨vertices, by rw [vertices]; rfl⟩
    square := ⟨by rw [vertices]; exact sq, s⟩
    hierarchy := ⟨rfl, h⟩
    cosmological := ⟨by rw [vertices]; rfl, c⟩
    balance := by rw [c, e, h]
    cover := ⟨size.trans icoshell_golden_axis.2.2.2.symm, size⟩
    marks := ⟨d2, d⟩
    affine := null
    rank := ⟨rfl, rfl⟩
    addresses := ⟨rfl, rfl, rfl⟩
  }

/-- info: 'PhysicsTree.Core.sigma_shell_binding' does not depend on any axioms -/
#guard_msgs in
#print axioms sigma_shell_binding

end PhysicsTree.Core
