import PhysicsTree.Gauge.SigmaTowerStressOpe
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Hamiltonian on the actual OS completion of the σ tower

At fixed `N` completion adds no new directions. Transport the diagonal energy
through the canonical inclusion, identify its quadratic form with the supremum
used by `reconstructWightman`, and compute its spectrum. The same identification
lets us test a necessary consequence of Lorentz covariance on this space.
No claim about an infinite-volume field Hamiltonian is involved.
-/

namespace PhysicsTree.Gauge.SigmaTower

open PhysicsTree.Core OSReconstruction UniformSpace

noncomputable section

variable (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)

abbrev Physical := OSHilbertSpace (sigmaContinuumOSPackage g hg N)

private def includeObs : SigmaObsSpace N →ₗ[ℂ] Physical g hg N where
  toFun x := ((⟨x⟩ : OSPseudoSpace (sigmaContinuumOSPackage g hg N)) : Physical g hg N)
  map_add' x y := Completion.coe_add (⟨x⟩ : OSPseudoSpace (sigmaContinuumOSPackage g hg N)) ⟨y⟩
  map_smul' c x := Completion.coe_smul c (⟨x⟩ : OSPseudoSpace (sigmaContinuumOSPackage g hg N))

private theorem includeObs_inner (x y : SigmaObsSpace N) :
    inner ℂ (includeObs g hg N x) (includeObs g hg N y) = sigmaOSInner x y :=
  Completion.inner_coe (𝕜 := ℂ) (⟨x⟩ : OSPseudoSpace (sigmaContinuumOSPackage g hg N)) ⟨y⟩

/-- The OS form has no null directions, and the dense finite-dimensional range is closed. -/
def toPhysical : SigmaObsSpace N ≃ₗ[ℂ] Physical g hg N := by
  refine LinearEquiv.ofBijective (includeObs g hg N) ⟨?_, ?_⟩
  · intro x y h
    have same (v : SigmaObsSpace N) : sigmaOSInner v x = sigmaOSInner v y := by
      rw [← includeObs_inner g hg N, ← includeObs_inner g hg N, h]
    refine Prod.ext ?_ (funext fun k => ?_)
    · simpa only [sigmaOSInner_vacuum_coord] using same (1, 0)
    · simpa [sigmaOSInner, sigmaShellVec] using same (sigmaShellVec k)
  · intro u
    let J := includeObs g hg N
    have := J.finiteDimensional_range
    change u ∈ LinearMap.range J
    exact Completion.induction_on u (LinearMap.range J).isClosed_of_finiteDimensional
      fun x => ⟨x.val, rfl⟩

theorem inner_toPhysical (x y : SigmaObsSpace N) :
    inner ℂ (toPhysical g hg N x) (toPhysical g hg N y) = sigmaOSInner x y :=
  includeObs_inner g hg N x y

theorem physical_finrank : Module.finrank ℂ (Physical g hg N) = N + 2 := by
  rw [← (toPhysical g hg N).finrank_eq]
  simp [SigmaObsSpace, Module.finrank_prod]
  omega

theorem shift_toPhysical (t : ℝ) (ht : 0 < t) (x : SigmaObsSpace N) :
    physShift (sigmaContinuumOSPackage g hg N) t ht (toPhysical g hg N x) =
      toPhysical g hg N (sigmaShiftLM g N t x) :=
  physShift_coe (sigmaContinuumOSPackage g hg N) t ht ⟨x⟩

/-- Uniqueness for Euclidean time shifts, not yet for a Poincaré representation. -/
theorem fixed_iff (u : Physical g hg N) :
    (∀ t ht, physShift (sigmaContinuumOSPackage g hg N) t ht u = u) ↔
      ∃ c : ℂ, u = c • physVacuum (sigmaContinuumOSPackage g hg N) := by
  constructor
  · obtain ⟨x, rfl⟩ := (toPhysical g hg N).surjective u
    intro h
    have hx := sigmaShiftLM_fixed_shell_zero g hg N x fun t ht =>
      (toPhysical g hg N).injective ((shift_toPhysical g hg N t ht x).symm.trans (h t ht))
    refine ⟨x.1, ?_⟩
    change toPhysical g hg N x = x.1 • toPhysical g hg N (1, 0)
    rw [← map_smul]
    simpa using congrArg (toPhysical g hg N) hx
  · rintro ⟨c, rfl⟩ t ht
    rw [map_smul, physShift_vacuum]

def hamiltonian : Module.End ℂ (Physical g hg N) :=
  (toPhysical g hg N).conj (sigmaEnergyEnd g N)

theorem hamiltonian_apply (x : SigmaObsSpace N) :
    hamiltonian g hg N (toPhysical g hg N x) = toPhysical g hg N (sigmaEnergyEnd g N x) := by
  simp [hamiltonian, LinearEquiv.conj_apply]

theorem selfAdjoint :
    letI := (toPhysical g hg N).finiteDimensional
    IsSelfAdjoint (hamiltonian g hg N) := by
  have := (toPhysical g hg N).finiteDimensional
  apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
  intro u v
  obtain ⟨x, rfl⟩ := (toPhysical g hg N).surjective u
  obtain ⟨y, rfl⟩ := (toPhysical g hg N).surjective v
  rw [hamiltonian_apply, hamiltonian_apply, inner_toPhysical, inner_toPhysical]
  exact (sigmaEnergy_inner_symm g N x y).symm

private theorem deficit (t : ℝ) (ht : 0 < t) (x : SigmaObsSpace N) :
    dirichletNum (sigmaContinuumOSPackage g hg N) t ht (toPhysical g hg N x) =
      ∑ k : Fin (N + 1), (1 - Real.exp (-t * sigmaModeMass g k.val)) * Complex.normSq (x.2 k) := by
  rw [dirichletNum, norm_sq_eq_re_inner (𝕜 := ℂ), shift_toPhysical, inner_toPhysical,
    inner_toPhysical]
  change (sigmaOSInner x x).re - _ = _
  simp only [sigmaOSInner, sigmaShiftLM, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re,
    Complex.re_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul_self, star_mul_mass, Complex.ofReal_re, Complex.ofReal_re, sub_mul, one_mul]

/-- The Dirichlet domain is all of the completed space. The supremum in its
energy is exactly the expectation of the transported operator, for every vector. -/
theorem form_eq (u : Physical g hg N) :
    let P := sigmaContinuumOSPackage g hg N
    ∃ hu : u ∈ dirichletDom P,
      dirichletEnergy P ⟨u, hu⟩ = (inner ℂ u (hamiltonian g hg N u)).re := by
  intro P
  obtain ⟨x, rfl⟩ := (toPhysical g hg N).surjective u
  rw [hamiltonian_apply, inner_toPhysical, sigmaEnergy_expectation, Complex.ofReal_re]
  let M (k : Fin (N + 1)) := sigmaModeMass g k.val
  let w (k : Fin (N + 1)) := Complex.normSq (x.2 k)
  let E := ∑ k, M k * w k
  have bound (t : ℝ) (ht : 0 < t) :
      dirichletNum P t ht (toPhysical g hg N x) / t ≤ E := by
    rw [deficit, div_le_iff₀ ht, show E = ∑ k, M k * w k from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h : 1 - Real.exp (-t * M k) ≤ t * M k := by
      linarith [Real.add_one_le_exp (-t * M k)]
    exact (mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg (x.2 k))).trans_eq
      (by dsimp [w]; ring)
  have hmem : toPhysical g hg N x ∈ dirichletDom P :=
    ⟨E, (div_nonneg (dirichletNum_nonneg P 1 one_pos _) zero_le_one).trans
      (bound 1 one_pos), bound⟩
  refine ⟨hmem, le_antisymm (csSup_le (dirichletQuotSet_nonempty P _) ?_) ?_⟩
  · rintro r ⟨t, ht, rfl⟩
    exact bound t ht
  · -- Every quotient is bounded above by the supremum; its right limit is E.
    let f (t : ℝ) := ∑ k, (1 - Real.exp (-t * M k)) * w k
    have hf : HasDerivAt f E 0 := by
      apply HasDerivAt.fun_sum
      intro k _
      have h : HasDerivAt (fun t : ℝ => -t * M k) (-M k) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).neg.mul_const (M k)
      simpa using (h.exp.const_sub 1).mul_const (w k)
    have hz : f 0 = 0 := by simp [f]
    have hl : Filter.Tendsto (fun t => f t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds E) := by
      simpa only [zero_add, hz, sub_zero, smul_eq_mul, div_eq_inv_mul] using
        hf.tendsto_slope_zero_right
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply le_csSup (dirichletQuotSet_bddAbove P ⟨_, hmem⟩)
    exact ⟨t, ht, by rw [deficit]⟩

/-- No spectral points are lost or added by OS completion. -/
theorem spectrum_iff (z : ℂ) :
    z ∈ spectrum ℂ (hamiltonian g hg N) ↔
      z = 0 ∨ ∃ k : Fin (N + 1), z = (sigmaModeMass g k.val : ℂ) := by
  change z ∈ spectrum ℂ ((LinearEquiv.conjAlgEquiv ℂ (toPhysical g hg N))
    (sigmaEnergyEnd g N)) ↔ _
  rw [AlgEquiv.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum,
    Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff]
  constructor
  · rintro ⟨x, hx, hne⟩
    by_cases hz : z = 0
    · exact Or.inl hz
    right
    by_contra h
    apply hne
    refine Prod.ext ?_ (funext fun k => ?_)
    · have e : z * x.1 = 0 := congrArg Prod.fst hx.symm
      exact (mul_eq_zero.mp e).resolve_left hz
    · have e : z * x.2 k = (sigmaModeMass g k.val : ℂ) * x.2 k :=
        congrFun (congrArg Prod.snd hx.symm) k
      by_contra hk
      exact h ⟨k, mul_right_cancel₀ hk e⟩
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨(1, 0), by rw [sigmaEnergyEnd_vacuum, zero_smul], by simp⟩
    · refine ⟨sigmaShellVec k, sigmaEnergyEnd_shell g N k, ?_⟩
      intro h
      simpa [sigmaShellVec] using congrFun (congrArg Prod.snd h) k

/-- The §4 supremum of excluded open intervals is finite and is attained here. -/
theorem greatest_gap :
    IsGreatest {d : ℝ | 0 < d ∧ ∀ r ∈ Set.Ioo (0 : ℝ) d,
      (r : ℂ) ∉ spectrum ℂ (hamiltonian g hg N)} (sigmaCasimirMassGap g) := by
  refine ⟨⟨sigmaCasimirMassGap_pos g hg, ?_⟩, ?_⟩
  · rintro r ⟨hr, hr'⟩ h
    rcases (spectrum_iff g hg N _).mp h with h0 | ⟨k, hk⟩
    · exact hr.ne' (Complex.ofReal_eq_zero.mp h0)
    · exact hr'.not_ge ((Complex.ofReal_injective hk).symm ▸ sigmaModeMass_ge_gap g hg k.val)
  · rintro d ⟨_, hd⟩
    by_contra! h
    apply hd _ ⟨sigmaCasimirMassGap_pos g hg, h⟩
    exact (spectrum_iff g hg N _).mpr (Or.inr ⟨0, by simp [sigmaModeMass_zero]⟩)

theorem trace_pos : 0 < (LinearMap.trace ℂ _ (hamiltonian g hg N)).re := by
  let D : Module.End ℂ (Fin (N + 1) → ℂ) :=
    LinearMap.pi fun k => (sigmaModeMass g k.val : ℂ) • LinearMap.proj k
  have hD : sigmaEnergyEnd g N = LinearMap.prodMap (0 : Module.End ℂ ℂ) D := rfl
  rw [hamiltonian, LinearMap.trace_conj', hD, LinearMap.trace_prodMap', map_zero, zero_add,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (N + 1)))]
  simp [Matrix.trace, D, Complex.re_sum]
  exact Finset.sum_pos (fun k _ => (sigmaCasimirMassGap_pos g hg).trans_le
    (sigmaModeMass_ge_gap g hg k.val)) Finset.univ_nonempty

/-- For opposite boosts the momentum terms in `γ (H ± β P)` cancel.
Even this necessary identity fails for *any* invertible linear implementers
on the completed tower, not just for the particular `jointBoost` map. -/
theorem no_opposite_boosts (γ : ℝ) (hγ : 1 < γ)
    (B C : Physical g hg N ≃ₗ[ℂ] Physical g hg N) :
    B.conj (hamiltonian g hg N) + C.conj (hamiltonian g hg N) ≠
      ((2 * γ : ℝ) : ℂ) • hamiltonian g hg N := by
  intro h
  have ht := congrArg (LinearMap.trace ℂ _) h
  rw [map_add, LinearMap.trace_conj', LinearMap.trace_conj', map_smul, smul_eq_mul] at ht
  have hr := congrArg Complex.re ht
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  nlinarith [trace_pos g hg N]

end

end PhysicsTree.Gauge.SigmaTower
