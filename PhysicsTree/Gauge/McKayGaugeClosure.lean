/-
  PhysicsTree/Gauge/McKayGaugeClosure.lean

  The gauge object in the core is the binary icosahedral group `2I ≅ SL(2, 𝔽₅)`,
  order `120`, with McKay null-vector the affine `E₈` diagram. That is the same
  order as the icosahedral rotational cover. It is a finite subgroup of `SU(2)`.

  The reader gaps that this carrier does not fill are proved as equalities:
  the curvature profile is eventually the positive constant `b₀(g)`; the
  pointwise density commutes at every separation; the spatial densities
  `T_{0i}` are zero; a boost fixes every shell amplitude; and `H` has one
  eigenvalue for each shell.
-/

import PhysicsTree.Core.IcosianShell
import PhysicsTree.Core.McKay
import PhysicsTree.Gauge.PoincareJoint
import PhysicsTree.Gauge.SigmaTowerStressOpe

namespace PhysicsTree.Gauge

open PhysicsTree.Core

/-- `|2I|` is the icosahedral rotational cover order `2 * 12 * 5`. -/
theorem binary_icosahedral_eq_icoshell_cover :
    binaryIcosahedral2I.length = 2 * icosVertices.length * dimKaluzaKlein := by
  have hlen : icosVertices.length = dimGSM := icoshell_golden_axis.1
  have h2I : binaryIcosahedral2I.length = 2 * dimGSM * dimKaluzaKlein :=
    binary_icosahedral_2I_order_and_center.2.2.2.2.2
  rw [hlen]
  exact h2I

/-- Quotient by the central spinor kernel `{-I, I}` has order `60`. -/
theorem binary_icosahedral_center_quotient :
    binaryIcosahedral2I.length / 2 = dimGSM * dimKaluzaKlein ∧
      dimGSM * dimKaluzaKlein = 60 := by
  have h2I : binaryIcosahedral2I.length = 2 * dimGSM * dimKaluzaKlein :=
    binary_icosahedral_2I_order_and_center.2.2.2.2.2
  have h120 : binaryIcosahedral2I.length = 120 :=
    binary_icosahedral_2I_order_and_center.2.1
  refine ⟨?_, ?_⟩
  · rw [h2I, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · have hmul : 2 * (dimGSM * dimKaluzaKlein) = 120 := by
      rw [← Nat.mul_assoc, ← h2I, h120]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul

/-- The `2I` irrep dimensions are the affine `E₈` null-vector, and `dim E₈ = 248`. -/
theorem mckay_e8_gauge_identification :
    listSumSq irrepDims2I = binaryIcosahedral2I.length ∧
      matVecInt affineE8Cartan (irrepDims2I.map Int.ofNat) =
        [0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      lieDim CartanFamily.E8 = 248 ∧
      irrepDims2I.get ⟨1, by decide⟩ = 2 := by
  rcases mckay_2I_E8_and_2T_E6_theorem with ⟨_, hsq, _, _, hnull, _, _, _, _, _⟩
  exact ⟨hsq, hnull, rfl, rfl⟩

/-- The single-operator and rank-one obstructions for the curvature profile. -/
theorem curvature_profile_not_a_sandwich
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) :
    (¬ ∃ A : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N,
        ∀ r : ℝ, 0 < r → r < 1 →
          (sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) (A ((1 : ℂ), 0))).re =
            sigmaTowerCurvatureTwoPoint g r) ∧
      (∀ f : EuclidSpacetime4 → ℂ,
        (∀ x, star (f x) * f x = ((pureYMBeta0 g : ℝ) : ℂ)) →
        (∀ x y, 0 < ‖x - y‖ → ‖x - y‖ < 1 →
          star (f x) * f y = ((sigmaTowerCurvatureTwoPoint g ‖x - y‖ : ℝ) : ℂ)) →
        False) :=
  ⟨no_endomorphism_matches_curvature_profile g hg N,
    fun f hdiag hoff => no_rank_one_pointwise_kernel g hg f hdiag hoff⟩

theorem curvature_profile_tail (g : CartanFamily) {r : ℝ} (hr : 1 ≤ r) :
    sigmaTowerCurvatureTwoPoint g r = (pureYMBeta0 g : ℝ) := by
  have hnot : ¬ (0 < r ∧ r < 1) := fun h => not_lt_of_ge hr h.2
  simp [sigmaTowerCurvatureTwoPoint, hnot]

/-- For every decay rate `C > 0`, the constant tail of `G` exceeds `exp(-C r)`. -/
theorem curvature_profile_exceeds_exponential
    (g : CartanFamily) (hg : isValidCompactSimple g) (C : ℝ) (hC : 0 < C) :
    ∃ r : ℝ, 1 ≤ r ∧ Real.exp (-C * r) < sigmaTowerCurvatureTwoPoint g r := by
  refine ⟨1, le_rfl, ?_⟩
  rw [curvature_profile_tail g le_rfl]
  have hexp : Real.exp (-C * 1) < 1 := by
    have hlt : -C * 1 < 0 := by simpa [mul_one] using neg_lt_zero.mpr hC
    have hcmp : Real.exp (-C * 1) < Real.exp 0 := Real.exp_lt_exp.mpr hlt
    simpa [Real.exp_zero] using hcmp
  have hone : (1 : ℚ) < 22 / 3 := by norm_num
  have hle : (22 / 3 : ℚ) ≤ pureYMBeta0 g :=
    (universal_pure_ym_beta0_pos g hg).2.2.1
  have hb : (1 : ℝ) < (pureYMBeta0 g : ℝ) :=
    (Rat.cast_lt).mpr (lt_of_lt_of_le hone hle)
  exact lt_trans hexp hb

lemma smul_energy_comm (g : CartanFamily) (N : ℕ) (c d : ℂ) :
    (c • sigmaEnergyEnd g N) * (d • sigmaEnergyEnd g N) =
      (d • sigmaEnergyEnd g N) * (c • sigmaEnergyEnd g N) := by
  conv_lhs => rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  conv_rhs => rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm c d]

/-- `T(x)` and `T(y)` commute for every pair of labels, at every distance. -/
theorem stress_commutes_at_every_separation
    (g : CartanFamily) (N : ℕ) (s s' : StressSample N) (μ ν μ' ν' : Fin 4) :
    stressAt g N s μ ν * stressAt g N s' μ' ν' =
      stressAt g N s' μ' ν' * stressAt g N s μ ν := by
  simpa [stressAt] using
    smul_energy_comm g N (euclidDelta μ ν * s.weight) (euclidDelta μ' ν' * s'.weight)

theorem stress_commutes_below_any_scale
    (g : CartanFamily) (N : ℕ) (ε : ℝ) (hε : 0 < ε) (s s' : StressSample N)
    (hdist : ‖s.point - s'.point‖ < ε) (μ ν μ' ν' : Fin 4) :
    stressAt g N s μ ν * stressAt g N s' μ' ν' =
      stressAt g N s' μ' ν' * stressAt g N s μ ν := by
  have _ := hε
  have _ := hdist
  exact stress_commutes_at_every_separation g N s s' μ ν μ' ν'

theorem stress_spatial_momentum_zero
    (g : CartanFamily) (N : ℕ) (s : StressSample N) (i : Fin 4) (hi : i ≠ 0) :
    stressAt g N s 0 i = 0 :=
    stressAt_off_diag g N s hi.symm

theorem jointBoost_fixes_shells (N : ℕ) (γ β : ℝ) (s : LocalizedTower N) :
    (jointBoost N γ β s).global = s.global := rfl

theorem jointBoostAxis_fixes_shells (N : ℕ) (axis : Fin 3) (γ β : ℝ) (s : LocalizedTower N) :
    (jointBoostAxis axis γ β s).global = s.global := rfl

theorem sigma_energy_shell_eigenvalues (g : CartanFamily) (N : ℕ) :
    sigmaEnergyEnd g N ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) = 0 ∧
      ∀ k : Fin (N + 1),
        sigmaEnergyEnd g N (sigmaShellVec k) =
          ((sigmaModeMass g k.val : ℝ) : ℂ) • sigmaShellVec k :=
  ⟨sigmaEnergyEnd_vacuum g N, fun k => sigmaEnergyEnd_shell g N k⟩

theorem sigma_energy_finite_image (g : CartanFamily) (N : ℕ) (x : SigmaObsSpace N) :
    (sigmaEnergyEnd g N x).1 = 0 ∧
      ∀ k : Fin (N + 1),
        (sigmaEnergyEnd g N x).2 k = ((sigmaModeMass g k.val : ℝ) : ℂ) * x.2 k := by
  constructor
  · simp only [sigmaEnergyEnd, LinearMap.coe_mk, AddHom.coe_mk]
  · intro k
    simp only [sigmaEnergyEnd, LinearMap.coe_mk, AddHom.coe_mk]

end PhysicsTree.Gauge
