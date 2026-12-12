/-
  PhysicsTree/Gauge/FiberModeOperators.lean

  A point of the forced `ℝ⁴` is a base label. The fiber mode `n = 0` is
  `curvatureEnd`. An excited mode is that same insertion multiplied by
  `exp(-t n / R)`, which tends to `0` as `R → 0⁺`. The operator does not
  read the base point.

  `massRung = 13` and `dimGSM = massRung - 1` stay spine indices. Shell `k`
  is multiplied by `M_k = φ^k Δ_σ`. There is no operator whose eigenvalue is `13`.
-/

import PhysicsTree.Core.Hierarchy
import PhysicsTree.Gauge.DimensionalSeparation4Plus1
import PhysicsTree.Gauge.SigmaTowerStressOpe

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

noncomputable def fiberWeight (t R : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else Real.exp (-(t * (n : ℝ) / R))

theorem fiberWeight_zero (t R : ℝ) : fiberWeight t R 0 = 1 := by
  simp [fiberWeight]

noncomputable def fiberModeEnd (t R : ℝ) (n : ℕ) {N : ℕ} :
    SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N :=
  ((fiberWeight t R n : ℝ) : ℂ) • curvatureEnd

noncomputable def fiberLabeledEnd (base : EuclidSpacetime4) (t R : ℝ) (n : ℕ) {N : ℕ} :
    SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N :=
  fiberModeEnd t R n

theorem fiberModeEnd_zero (t R : ℝ) {N : ℕ} :
    fiberModeEnd (N := N) t R 0 = curvatureEnd := by
  simp [fiberModeEnd, fiberWeight_zero, one_smul]

theorem fiberModeEnd_excited (t R : ℝ) {n : ℕ} (hn : n ≠ 0) {N : ℕ} :
    fiberModeEnd (N := N) t R n =
      ((Real.exp (-(t * (n : ℝ) / R)) : ℝ) : ℂ) • curvatureEnd := by
  simp [fiberModeEnd, fiberWeight, hn]

theorem fiberLabeledEnd_ignores_base (base base' : EuclidSpacetime4) (t R : ℝ) (n : ℕ)
    {N : ℕ} :
    fiberLabeledEnd (N := N) base t R n = fiberLabeledEnd (N := N) base' t R n :=
  rfl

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

theorem fiberWeight_excited_tendsto {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun R : ℝ => fiberWeight t R n)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have harg : Filter.Tendsto (fun R : ℝ => t * (n : ℝ) / R)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa [mul_div_assoc] using tendsto_pos_div_atTop (mul_pos ht hn_pos)
  have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
  refine hexp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R _
  have hn0 : n ≠ 0 := by omega
  simp [fiberWeight, hn0]

theorem fiber_excited_propagator_limit {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun R₅ : ℝ => Real.exp (-t * ((n : ℝ) / R₅)) / (2 * ((n : ℝ) / R₅)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  fiber_r5_to_zero_isolates_4d_zero_mode.2.2 (t := t) n ht hn

theorem shell_mass_formula (g : CartanFamily) (k : ℕ) :
    sigmaModeMass g k = phi ^ k * sigmaCasimirMassGap g := rfl

theorem mass_index_beside_shell_eigenvalue (g : CartanFamily) (N : ℕ) (k : Fin (N + 1)) :
    massRung = 13 ∧ dimGSM = massRung - 1 ∧
      sigmaEnergyEnd g N (sigmaShellVec k) =
        ((sigmaModeMass g k.val : ℝ) : ℂ) • sigmaShellVec k := by
  have hspine := hierarchy_spine_identities
  refine ⟨hspine.2.1, ?_, sigmaEnergyEnd_shell g N k⟩
  have hm : massRung = 13 := hspine.2.1
  have hd : dimGSM = 12 := hspine.2.2.2.1
  rw [hm, hd]

end PhysicsTree.Gauge
