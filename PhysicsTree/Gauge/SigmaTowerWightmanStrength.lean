/-
  PhysicsTree/Gauge/SigmaTowerWightmanStrength.lean

  Further properties of the σ-tower that follow from `sigmaShiftLM`:
  the vacuum amplitude is fixed, and shell `k` is multiplied by `e^{-t M_k}`.

  Proved here: the only vectors fixed by every positive-time shift are the
  complex multiples of the vacuum `(1, 0)`; shell `k` is an eigenvector with
  factor `e^{-t M_k}`; `M_1 - M_0 = (φ - 1) Δ_σ(g) > 0`; and
  `M_{k+1} = φ M_k`.

  The icosahedral shell is twelve vertices and a finite rotation cover of order
  `120`. That is not the Poincaré group. The integrated time generator, its
  commutator with the curvature insertion, and the exact short-distance
  identity of the curvature two-point are in `SigmaTowerStressOpe.lean`.
  A pointwise density `T_{μν}(x)` is not defined there. The vacuum sandwich of
  one endomorphism is not that two-point.
  `OfficialJaffeWittenClayAt` is unchanged.
-/

import PhysicsTree.Gauge.ClayContinuumClosure

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

/-- A vector fixed by every positive-time shift has vanishing shell amplitudes. -/
theorem sigmaShiftLM_fixed_shell_zero
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)
    (x : SigmaObsSpace N)
    (hfix : ∀ t : ℝ, 0 < t → sigmaShiftLM g N t x = x) :
    x = (x.1, 0) := by
  refine Prod.ext rfl ?_
  ext k
  have h := congr_fun (congr_arg Prod.snd (hfix 1 one_pos)) k
  have hleft : (sigmaShiftLM g N 1 x).2 k =
      ((Real.exp (-sigmaModeMass g k.val) : ℝ) : ℂ) * x.2 k := by
    simp [sigmaShiftLM]
  rw [hleft] at h
  have hM : 0 < sigmaModeMass g k.val :=
    lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k.val)
  have hexp_lt : Real.exp (-sigmaModeMass g k.val) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr hM)
  have hexp_ne : ((Real.exp (-sigmaModeMass g k.val) : ℝ) : ℂ) ≠ 1 := by
    exact_mod_cast hexp_lt.ne
  have hsub : (((Real.exp (-sigmaModeMass g k.val) : ℝ) : ℂ) - 1) * x.2 k = 0 := by
    have hdiff : ((Real.exp (-sigmaModeMass g k.val) : ℝ) : ℂ) * x.2 k - x.2 k = 0 :=
      sub_eq_zero.mpr h
    simpa [sub_mul, one_mul] using hdiff
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hexp_ne)

/-- The one-shell vector with a `1` in slot `k`. -/
def sigmaShellVec {N : ℕ} (k : Fin (N + 1)) : SigmaObsSpace N :=
  (0, fun j => if j = k then 1 else 0)

theorem sigmaShiftLM_on_shell
    (g : CartanFamily) (N : ℕ) (t : ℝ) (k : Fin (N + 1)) :
    sigmaShiftLM g N t (sigmaShellVec k) =
      ((Real.exp (-t * sigmaModeMass g k.val) : ℝ) : ℂ) • sigmaShellVec k := by
  apply Prod.ext
  · simp only [sigmaShiftLM, LinearMap.coe_mk, AddHom.coe_mk, sigmaShellVec,
      Prod.smul_fst, smul_eq_mul, mul_zero]
  · funext j
    simp only [sigmaShiftLM, LinearMap.coe_mk, AddHom.coe_mk, sigmaShellVec,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = k
    · simp [hj, mul_one]
    · simp [hj, mul_zero]

theorem sigma_shell_mass_gap (g : CartanFamily) (hg : isValidCompactSimple g) :
    sigmaModeMass g 1 - sigmaModeMass g 0 = (phi - 1) * sigmaCasimirMassGap g ∧
      0 < sigmaModeMass g 1 - sigmaModeMass g 0 := by
  have h0 : sigmaModeMass g 0 = sigmaCasimirMassGap g := by
    simp [sigmaModeMass, pow_zero, one_mul]
  have h1 : sigmaModeMass g 1 = phi * sigmaCasimirMassGap g := by
    simp [sigmaModeMass, pow_one]
  rw [h0, h1]
  refine ⟨by ring, ?_⟩
  have hphi : (1 : ℝ) < phi := phi_bounds.1
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  nlinarith

theorem sigmaModeMass_succ (g : CartanFamily) (k : ℕ) :
    sigmaModeMass g (k + 1) = phi * sigmaModeMass g k := by
  simp [sigmaModeMass, pow_succ, mul_left_comm, mul_assoc]

end PhysicsTree.Gauge
