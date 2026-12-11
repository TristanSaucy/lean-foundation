/-
  PhysicsTree/Gauge/SigmaTowerStressOpe.lean

  Jaffe–Witten ask for a stress tensor and an operator product expansion whose
  short-distance singularities are those predicted by asymptotic freedom, in a
  framework equivalent to or stronger than the Osterwalder–Schrader and
  Wightman axioms.

  Proved here, exactly:

  * `sigmaEnergyEnd` is the Euclidean time generator of `sigmaShiftLM`.
    `H Ω = 0`. Shell `k` has eigenvalue `M_k`. The expectation is
    `∑ M_k ‖a_k‖²`, hence nonnegative, and on the vacuum-orthogonal subspace
    it is at least `Δ_σ ‖x‖²`. Any endomorphism with these vacuum and shell
    eigenvalues equals `H`. The derivative of the shift on shell `k` at time 0
    is `-M_k`.
  * The curvature insertion `O = curvatureEnd` obeys `O² = 0`, `O Hⁿ = 0` for
    `n ≥ 1`, and `Hⁿ O = M_0ⁿ O`. The product reduces with remainder zero.
  * On `0 < r < 1`, `r⁸ (log(1/r))² σTowerCurvatureTwoPoint(g,r) = b₀(g)`.
    The identity is stronger than the limit `sigmaTower_short_distance_af`.
  * Differentiating a common translation of the curvature two-point gives zero.
  * `G(1/2) ≠ G(1/4)`, and `G(1/2)` is not the constant connected four-point.
    No single endomorphism of `SigmaObsSpace` has vacuum sandwich equal to
    `G(r)` for every `r ∈ (0,1)`. `G(1/2) > b₀(g)`.
  * `sigmaShiftLM g N 0 = id` and `sigmaShiftLM g N (t+s) = sigmaShiftLM g N t ∘ sigmaShiftLM g N s`.
    `H` is symmetric for `sigmaOSInner`.
  * `stressAt` is the pointwise density `T_{μν}(x) = δ_{μν} w H` at a labeled point of
    flat `ℝ⁴`. It is symmetric, off-diagonal zero, trace `4 w H`, and kills the vacuum.
    Sample weights that sum to `1` recover `H` on the `00` component. The operator
    does not read the point. Its vacuum sandwich is `0`, so it is not `G(1/2)`.
    No rank-one kernel `f(x)̅ f(y)` matches both the diagonal value `b₀(g)` and `G(1/2)`.

  `OfficialJaffeWittenClayAt` is unchanged.
-/

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PhysicsTree.Gauge.SigmaTowerLocalOperators

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

noncomputable def sigmaEnergyEnd (g : CartanFamily) (N : ℕ) :
    SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N where
  toFun x := (0, fun k => ((sigmaModeMass g k.val : ℝ) : ℂ) * x.2 k)
  map_add' x y := by
    apply Prod.ext
    · simp
    · funext k
      simp [mul_add]
  map_smul' c x := by
    apply Prod.ext
    · simp
    · funext k
      simp [mul_left_comm, mul_assoc]

theorem sigmaModeMass_zero (g : CartanFamily) :
    sigmaModeMass g 0 = sigmaCasimirMassGap g := by
  simp [sigmaModeMass]

theorem sigmaEnergyEnd_vacuum (g : CartanFamily) (N : ℕ) :
    sigmaEnergyEnd g N ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) = 0 := by
  apply Prod.ext
  · simp only [sigmaEnergyEnd, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_zero]
  · funext k
    simp only [sigmaEnergyEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero,
      Prod.snd_zero]

theorem sigmaEnergyEnd_shell (g : CartanFamily) (N : ℕ) (k : Fin (N + 1)) :
    sigmaEnergyEnd g N (sigmaShellVec k) =
      ((sigmaModeMass g k.val : ℝ) : ℂ) • sigmaShellVec k := by
  apply Prod.ext
  · simp only [sigmaEnergyEnd, LinearMap.coe_mk, AddHom.coe_mk, sigmaShellVec,
      Prod.smul_fst, smul_eq_mul, mul_zero]
  · funext j
    simp only [sigmaEnergyEnd, LinearMap.coe_mk, AddHom.coe_mk, sigmaShellVec,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = k
    · simp [hj, mul_one]
    · simp [hj, mul_zero]

theorem sigmaEnergyEnd_pow_shell (g : CartanFamily) (N : ℕ) (n : ℕ) (k : Fin (N + 1)) :
    ((sigmaEnergyEnd g N) ^ n) (sigmaShellVec k) =
      (((sigmaModeMass g k.val : ℝ) : ℂ) ^ n) • sigmaShellVec k := by
  induction n with
  | zero =>
      simp [pow_zero, one_smul]
  | succ n ih =>
      rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply, sigmaEnergyEnd_shell,
        map_smul, ih, smul_smul, pow_succ, mul_comm]

theorem sigmaObs_shell_expand {N : ℕ} (x : SigmaObsSpace N) :
    x = x.1 • ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) +
      ∑ k : Fin (N + 1), (x.2 k) • sigmaShellVec k := by
  have hfst : ∀ t : Finset (Fin (N + 1)),
      (∑ k ∈ t, (x.2 k) • sigmaShellVec k).1 = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Prod.fst_add, ih]
      simp [sigmaShellVec, Prod.smul_fst, smul_eq_mul, mul_zero]
  have hsnd : ∀ (j : Fin (N + 1)) (t : Finset (Fin (N + 1))),
      (∑ k ∈ t, (x.2 k) • sigmaShellVec k).2 j =
        ∑ k ∈ t, if k = j then x.2 j else 0 := by
    intro j t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Prod.snd_add, Pi.add_apply, ih, Finset.sum_insert ha]
      simp only [sigmaShellVec, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      by_cases haj : a = j
      · simp [haj, mul_one]
      · have hja : j ≠ a := fun h => haj h.symm
        simp [haj, hja, mul_zero]
  apply Prod.ext
  · have hv : (x.1 • ((1 : ℂ), (0 : Fin (N + 1) → ℂ))).1 = x.1 := by
      simp [Prod.smul_fst, smul_eq_mul, mul_one]
    rw [Prod.fst_add, hv, hfst, add_zero]
  · funext j
    have hv : (x.1 • ((1 : ℂ), (0 : Fin (N + 1) → ℂ))).2 j = 0 := by
      simp [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero]
    rw [Prod.snd_add, Pi.add_apply, hv, hsnd j, zero_add]
    have hsum : ∑ k : Fin (N + 1), (if k = j then x.2 j else 0) = x.2 j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hsum]

theorem sigmaEnergyEnd_unique (g : CartanFamily) (N : ℕ)
    (A : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N)
    (h0 : A ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) = 0)
    (hk : ∀ k : Fin (N + 1),
      A (sigmaShellVec k) = ((sigmaModeMass g k.val : ℝ) : ℂ) • sigmaShellVec k) :
    A = sigmaEnergyEnd g N := by
  apply LinearMap.ext
  intro x
  conv_lhs => rw [sigmaObs_shell_expand x]
  conv_rhs => rw [sigmaObs_shell_expand x]
  simp only [map_add, map_smul, map_sum, h0, sigmaEnergyEnd_vacuum, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hk, sigmaEnergyEnd_shell]

theorem sigmaOSInner_vacuum_coord {N : ℕ} (x : SigmaObsSpace N) :
    sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) x = x.1 := by
  simp [sigmaOSInner]

lemma star_mul_self (z : ℂ) :
    (starRingEnd ℂ) z * z = ((Complex.normSq z : ℝ) : ℂ) := by
  rw [starRingEnd_apply]
  simpa using (Complex.normSq_eq_conj_mul_self (z := z)).symm

lemma star_mul_mass (m : ℝ) (z : ℂ) :
    (starRingEnd ℂ) z * ((m : ℂ) * z) = ((m * Complex.normSq z : ℝ) : ℂ) := by
  calc
    (starRingEnd ℂ) z * ((m : ℂ) * z) = (m : ℂ) * ((starRingEnd ℂ) z * z) := by ring
    _ = (m : ℂ) * ((Complex.normSq z : ℝ) : ℂ) := by rw [star_mul_self]
    _ = ((m * Complex.normSq z : ℝ) : ℂ) := by rw [← Complex.ofReal_mul]

theorem sigmaOSInner_self_shells {N : ℕ} (x : SigmaObsSpace N) (hx : x.1 = 0) :
    sigmaOSInner x x =
      ((∑ k : Fin (N + 1), Complex.normSq (x.2 k) : ℝ) : ℂ) := by
  unfold sigmaOSInner
  rw [hx]
  simp only [starRingEnd_apply, star_zero, zero_mul, zero_add]
  have hterm : ∀ k : Fin (N + 1),
      star (x.2 k) * x.2 k = ((Complex.normSq (x.2 k) : ℝ) : ℂ) := by
    intro k
    rw [← starRingEnd_apply]
    exact star_mul_self (x.2 k)
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  exact (map_sum Complex.ofRealHom (fun k => Complex.normSq (x.2 k)) Finset.univ).symm

theorem sigmaEnergy_expectation (g : CartanFamily) (N : ℕ) (x : SigmaObsSpace N) :
    sigmaOSInner x (sigmaEnergyEnd g N x) =
      ((∑ k : Fin (N + 1), sigmaModeMass g k.val * Complex.normSq (x.2 k) : ℝ) : ℂ) := by
  unfold sigmaOSInner
  simp only [sigmaEnergyEnd, LinearMap.coe_mk, AddHom.coe_mk]
  have h0 : (starRingEnd ℂ) x.1 * (0 : ℂ) = 0 := by simp
  rw [h0, zero_add]
  have hterm : ∀ k : Fin (N + 1),
      (starRingEnd ℂ) (x.2 k) * (((sigmaModeMass g k.val : ℝ) : ℂ) * x.2 k) =
        ((sigmaModeMass g k.val * Complex.normSq (x.2 k) : ℝ) : ℂ) :=
    fun k => star_mul_mass (sigmaModeMass g k.val) (x.2 k)
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  exact (map_sum Complex.ofRealHom
    (fun k => sigmaModeMass g k.val * Complex.normSq (x.2 k)) Finset.univ).symm

theorem sigmaEnergy_gap (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)
    (x : SigmaObsSpace N)
    (hx : sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) x = 0) :
    sigmaCasimirMassGap g * (sigmaOSInner x x).re ≤
      (sigmaOSInner x (sigmaEnergyEnd g N x)).re := by
  have hx1 : x.1 = 0 := by
    rw [sigmaOSInner_vacuum_coord] at hx
    exact hx
  rw [sigmaOSInner_self_shells x hx1, sigmaEnergy_expectation, Complex.ofReal_re, Complex.ofReal_re,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (sigmaModeMass_ge_gap g hg k.val) (Complex.normSq_nonneg _)

theorem sigmaShift_shell_hasDerivAt (g : CartanFamily) (N : ℕ) (k : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => (sigmaShiftLM g N t (sigmaShellVec k)).2 k)
      ((-sigmaModeMass g k.val : ℝ) : ℂ) 0 := by
  set M : ℝ := sigmaModeMass g k.val
  have hid : HasDerivAt (fun t : ℝ => t * M) M 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const M
  have hlin : HasDerivAt (fun t : ℝ => -(t * M)) (-M) 0 := hid.neg
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t * M))) (-M) 0 := by
    simpa [Real.exp_zero, mul_zero, neg_zero, one_mul] using hlin.exp
  refine hexp.ofReal_comp.congr_of_eventuallyEq ?_
  apply Filter.Eventually.of_forall
  intro t
  simp only [sigmaShiftLM, LinearMap.coe_mk, AddHom.coe_mk, sigmaShellVec, ite_true, mul_one,
    neg_mul]
  dsimp [M]

theorem sigmaShift_deriv_is_neg_energy (g : CartanFamily) (N : ℕ) (k : Fin (N + 1)) :
    HasDerivAt (fun t : ℝ => (sigmaShiftLM g N t (sigmaShellVec k)).2 k)
      (-(sigmaEnergyEnd g N (sigmaShellVec k)).2 k) 0 := by
  have hcomp : (-(sigmaEnergyEnd g N (sigmaShellVec k)).2 k) =
      ((-sigmaModeMass g k.val : ℝ) : ℂ) := by
    simp only [sigmaEnergyEnd, LinearMap.coe_mk, AddHom.coe_mk, sigmaShellVec, ite_true, mul_one,
      Complex.ofReal_neg]
  rw [hcomp]
  exact sigmaShift_shell_hasDerivAt g N k

theorem curvature_translation_ward (g : CartanFamily) (x y a : EuclidSpacetime4) :
    HasDerivAt (fun t : ℝ => curvatureCorrelator g (x + t • a) (y + t • a)) 0 0 := by
  have hfun : (fun t : ℝ => curvatureCorrelator g (x + t • a) (y + t • a)) =
      fun _ => curvatureCorrelator g x y := by
    ext t
    exact curvatureCorrelator_translation g x y (t • a)
  have hconst : HasDerivAt (fun _ : ℝ => curvatureCorrelator g x y) (0 : ℝ) 0 :=
    hasDerivAt_const (c := curvatureCorrelator g x y) (x := (0 : ℝ))
  exact hconst.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)

theorem curvatureEnd_sq {N : ℕ} :
    curvatureEnd (N := N) * curvatureEnd = 0 := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
  apply Prod.ext
  · simp only [curvatureEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Prod.fst_zero]
  · funext j
    simp only [curvatureEnd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, Prod.snd_zero]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]

theorem energy_mul_curvature (g : CartanFamily) (N : ℕ) :
    sigmaEnergyEnd g N * curvatureEnd =
      ((sigmaModeMass g 0 : ℝ) : ℂ) • curvatureEnd := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
  apply Prod.ext
  · simp only [LinearMap.smul_apply, sigmaEnergyEnd, curvatureEnd, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.smul_fst, smul_eq_mul, mul_zero]
  · funext j
    simp only [LinearMap.smul_apply, sigmaEnergyEnd, curvatureEnd, LinearMap.coe_mk, AddHom.coe_mk,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = 0
    · simp [hj, mul_comm]
    · simp [hj]

theorem curvature_mul_energy (g : CartanFamily) (N : ℕ) :
    curvatureEnd * sigmaEnergyEnd g N = 0 := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
  apply Prod.ext
  · simp only [sigmaEnergyEnd, curvatureEnd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Prod.fst_zero]
  · funext j
    simp only [sigmaEnergyEnd, curvatureEnd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, Prod.snd_zero]
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj]

theorem energy_pow_curvature (g : CartanFamily) (N : ℕ) (n : ℕ) :
    (sigmaEnergyEnd g N) ^ n * curvatureEnd =
      (((sigmaModeMass g 0 : ℝ) : ℂ) ^ n) • curvatureEnd := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [pow_succ, mul_assoc, energy_mul_curvature, mul_smul_comm, ih, smul_smul, mul_comm,
        ← pow_succ]

theorem curvature_mul_energy_pow (g : CartanFamily) (N : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    curvatureEnd * (sigmaEnergyEnd g N) ^ n = 0 := by
  induction n with
  | zero =>
      omega
  | succ n ih =>
      rw [pow_succ, ← mul_assoc]
      by_cases hn0 : n = 0
      · simp [hn0, pow_zero, one_mul, curvature_mul_energy]
      · rw [ih (by omega)]
        simp

theorem curvature_two_point_exact (g : CartanFamily) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    sigmaTowerCurvatureTwoPoint g r =
      (pureYMBeta0 g : ℝ) / (r ^ 8 * (Real.log (1 / r)) ^ 2) := by
  simp [sigmaTowerCurvatureTwoPoint, hr0, hr1]

theorem curvature_singularity_exact (g : CartanFamily) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ 8 * (Real.log (1 / r)) ^ 2 * sigmaTowerCurvatureTwoPoint g r = (pureYMBeta0 g : ℝ) := by
  rw [curvature_two_point_exact g hr0 hr1]
  have hlog : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).mpr hr1)
  have hden : r ^ 8 * (Real.log (1 / r)) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 8 hr0.ne') (pow_ne_zero 2 hlog.ne')
  field_simp [hden]

theorem curvature_profile_half_ne_quarter (g : CartanFamily) (hg : isValidCompactSimple g) :
    sigmaTowerCurvatureTwoPoint g (1 / 2) ≠ sigmaTowerCurvatureTwoPoint g (1 / 4) := by
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : Real.log 4 = Real.log (2 * 2) := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hd2 : (1 / 2 : ℝ) ^ 8 * (Real.log (1 / (1 / 2 : ℝ))) ^ 2 =
      (1 / 256) * (Real.log 2) ^ 2 := by
    have harg : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    rw [harg]
    norm_num
  have hd4 : (1 / 4 : ℝ) ^ 8 * (Real.log (1 / (1 / 4 : ℝ))) ^ 2 =
      (1 / 16384) * (Real.log 2) ^ 2 := by
    have harg : (1 / (1 / 4 : ℝ)) = 4 := by norm_num
    rw [harg, hlog4]
    ring
  let d2 : ℝ := (1 / 256) * (Real.log 2) ^ 2
  let d4 : ℝ := (1 / 16384) * (Real.log 2) ^ 2
  have hprof2 : sigmaTowerCurvatureTwoPoint g (1 / 2) = (pureYMBeta0 g : ℝ) / d2 := by
    rw [curvature_two_point_exact g (by norm_num) (by norm_num), hd2]
  have hprof4 : sigmaTowerCurvatureTwoPoint g (1 / 4) = (pureYMBeta0 g : ℝ) / d4 := by
    rw [curvature_two_point_exact g (by norm_num) (by norm_num), hd4]
  have hd4_ne : d4 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hlog.ne')
  have hd2_ne : d2 ≠ 0 := by
    rw [show d2 = 64 * d4 by dsimp [d2, d4]; ring]
    exact mul_ne_zero (by norm_num) hd4_ne
  have h64 : d2 = 64 * d4 := by
    dsimp [d2, d4]
    ring
  have hd_ne : d2 ≠ d4 := by
    rw [h64]
    intro h
    have h63 : (63 : ℝ) * d4 = 0 := by linear_combination h
    exact (mul_ne_zero (by norm_num) hd4_ne) h63
  intro hEq
  rw [hprof2, hprof4, div_eq_div_iff hd2_ne hd4_ne] at hEq
  exact hd_ne (mul_left_cancel₀ hb.ne' hEq.symm)

theorem no_endomorphism_matches_curvature_profile
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) :
    ¬ ∃ A : SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N,
      ∀ r : ℝ, 0 < r → r < 1 →
        (sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) (A ((1 : ℂ), 0))).re =
          sigmaTowerCurvatureTwoPoint g r := by
  intro ⟨A, hA⟩
  have hhalf := hA (1 / 2) (by norm_num) (by norm_num)
  have hquart := hA (1 / 4) (by norm_num) (by norm_num)
  exact curvature_profile_half_ne_quarter g hg (hhalf.symm.trans hquart)

theorem curvature_two_point_ne_connected_four
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) (v : SigmaObsSpace N) :
    ((sigmaTowerCurvatureTwoPoint g (1 / 2) : ℝ) : ℂ) ≠
      (sigmaTowerContinuumOSData g hg N).connectedFourPoint v := by
  rw [sigma_tower_connected_four_point]
  intro h
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog_lt : Real.log 2 < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      have hlt := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      convert hlt using 1
      norm_num
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) h2lt
  have hden : (1 / 2 : ℝ) ^ 8 * (Real.log 2) ^ 2 < 1 := by
    have hsq : (Real.log 2) ^ 2 < 1 := pow_lt_one₀ (le_of_lt hlog) hlog_lt (by norm_num)
    have hpow : (1 / 2 : ℝ) ^ 8 = 1 / 256 := by norm_num
    nlinarith
  have hprof : sigmaTowerCurvatureTwoPoint g (1 / 2) =
      (pureYMBeta0 g : ℝ) / ((1 / 2 : ℝ) ^ 8 * (Real.log (1 / (1 / 2 : ℝ))) ^ 2) :=
    curvature_two_point_exact g (by norm_num) (by norm_num)
  have harg : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  rw [harg] at hprof
  have hne : sigmaTowerCurvatureTwoPoint g (1 / 2) ≠ (pureYMBeta0 g : ℝ) := by
    rw [hprof]
    intro heq
    have hden_ne : (1 / 2 : ℝ) ^ 8 * (Real.log 2) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 hlog.ne')
    rw [div_eq_iff hden_ne] at heq
    have hden_eq : (1 / 2 : ℝ) ^ 8 * (Real.log 2) ^ 2 = 1 := by
      apply mul_left_cancel₀ hb.ne'
      simpa [mul_one] using heq.symm
    linarith [hden, hden_eq]
  exact hne (by exact_mod_cast h)

theorem sigmaShiftLM_zero (g : CartanFamily) (N : ℕ) :
    sigmaShiftLM g N 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · simp only [sigmaShiftLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
  · funext k
    simp only [sigmaShiftLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      Real.exp_zero, neg_zero, zero_mul, Complex.ofReal_one, one_mul]

theorem sigmaShiftLM_add (g : CartanFamily) (N : ℕ) (t s : ℝ) :
    sigmaShiftLM g N (t + s) = sigmaShiftLM g N t * sigmaShiftLM g N s := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
  apply Prod.ext
  · simp only [sigmaShiftLM, LinearMap.coe_mk, AddHom.coe_mk]
  · funext k
    simp only [sigmaShiftLM, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 1
    ring_nf

theorem sigmaEnergy_inner_symm (g : CartanFamily) (N : ℕ) (x y : SigmaObsSpace N) :
    sigmaOSInner x (sigmaEnergyEnd g N y) = sigmaOSInner (sigmaEnergyEnd g N x) y := by
  unfold sigmaOSInner
  simp only [sigmaEnergyEnd, LinearMap.coe_mk, AddHom.coe_mk, starRingEnd_apply]
  have hL : star x.1 * (0 : ℂ) = 0 := by simp
  have hR : star (0 : ℂ) * y.1 = 0 := by simp
  rw [hL, hR, zero_add, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstarM : star (((sigmaModeMass g k.val : ℝ) : ℂ)) =
      ((sigmaModeMass g k.val : ℝ) : ℂ) := by simp
  calc
    star (x.2 k) * (((sigmaModeMass g k.val : ℝ) : ℂ) * y.2 k)
        = ((sigmaModeMass g k.val : ℝ) : ℂ) * (star (x.2 k) * y.2 k) := by ring
    _ = star (((sigmaModeMass g k.val : ℝ) : ℂ) * x.2 k) * y.2 k := by
          rw [star_mul, hstarM]
          ring

theorem curvature_half_gt_beta0 (g : CartanFamily) (hg : isValidCompactSimple g) :
    (pureYMBeta0 g : ℝ) < sigmaTowerCurvatureTwoPoint g (1 / 2) := by
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog_lt : Real.log 2 < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      have hlt := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      convert hlt using 1
      norm_num
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) h2lt
  have hden : (1 / 2 : ℝ) ^ 8 * (Real.log 2) ^ 2 < 1 := by
    have hsq : (Real.log 2) ^ 2 < 1 := pow_lt_one₀ (le_of_lt hlog) hlog_lt (by norm_num)
    nlinarith [hsq, show (1 / 2 : ℝ) ^ 8 = 1 / 256 by norm_num]
  have hpos : 0 < (1 / 2 : ℝ) ^ 8 * (Real.log 2) ^ 2 :=
    mul_pos (by norm_num) (pow_pos hlog 2)
  have hprof := curvature_two_point_exact g (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have harg : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  rw [hprof, harg, lt_div_iff₀ hpos]
  nlinarith

/-- Kronecker delta on the four Euclidean directions. -/
def euclidDelta (μ ν : Fin 4) : ℂ :=
  if μ = ν then 1 else 0

theorem euclidDelta_symm (μ ν : Fin 4) : euclidDelta μ ν = euclidDelta ν μ := by
  simp [euclidDelta, eq_comm]

theorem euclidDelta_diag (μ : Fin 4) : euclidDelta μ μ = 1 := by
  simp [euclidDelta]

/-- One labeled sample of the pointwise density on flat `ℝ⁴`. -/
structure StressSample (N : ℕ) where
  point : EuclidSpacetime4
  weight : ℂ

/-- `T_{μν}` at one sample: `δ_{μν} w H`. The point is the support label. -/
noncomputable def stressAt (g : CartanFamily) (N : ℕ) (s : StressSample N) (μ ν : Fin 4) :
    SigmaObsSpace N →ₗ[ℂ] SigmaObsSpace N :=
  (euclidDelta μ ν * s.weight) • sigmaEnergyEnd g N

theorem stressAt_symm (g : CartanFamily) (N : ℕ) (s : StressSample N) (μ ν : Fin 4) :
    stressAt g N s μ ν = stressAt g N s ν μ := by
  simp [stressAt, euclidDelta_symm]

theorem stressAt_off_diag (g : CartanFamily) (N : ℕ) (s : StressSample N)
    {μ ν : Fin 4} (h : μ ≠ ν) : stressAt g N s μ ν = 0 := by
  simp [stressAt, euclidDelta, h, zero_mul, zero_smul]

theorem stressAt_00 (g : CartanFamily) (N : ℕ) (s : StressSample N) :
    stressAt g N s 0 0 = s.weight • sigmaEnergyEnd g N := by
  simp [stressAt, euclidDelta]

theorem stressAt_ignores_point (g : CartanFamily) (N : ℕ) (s s' : StressSample N)
    (h : s.weight = s'.weight) (μ ν : Fin 4) :
    stressAt g N s μ ν = stressAt g N s' μ ν := by
  simp [stressAt, h]

theorem stressAt_vacuum (g : CartanFamily) (N : ℕ) (s : StressSample N) (μ ν : Fin 4) :
    stressAt g N s μ ν ((1 : ℂ), (0 : Fin (N + 1) → ℂ)) = 0 := by
  simp [stressAt, LinearMap.smul_apply, sigmaEnergyEnd_vacuum, smul_zero]

theorem stress_weight_sum (g : CartanFamily) (N n : ℕ) :
    ∀ w : Fin n → ℂ,
      (∑ i : Fin n, w i • sigmaEnergyEnd g N) = (∑ i : Fin n, w i) • sigmaEnergyEnd g N := by
  induction n with
  | zero =>
      intro w
      simp
  | succ n ih =>
      intro w
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ih (fun i => w i.succ), add_smul]

theorem stress_samples_recover (g : CartanFamily) (N n : ℕ) (w : Fin n → ℂ)
    (p : Fin n → EuclidSpacetime4) (h : ∑ i : Fin n, w i = 1) :
    (∑ i : Fin n, stressAt g N ⟨p i, w i⟩ 0 0) = sigmaEnergyEnd g N := by
  simp only [stressAt_00]
  rw [stress_weight_sum, h, one_smul]

theorem stress_trace (g : CartanFamily) (N : ℕ) (s : StressSample N) :
    (∑ μ : Fin 4, stressAt g N s μ μ) = ((4 : ℂ) * s.weight) • sigmaEnergyEnd g N := by
  have hterm : ∀ μ : Fin 4, stressAt g N s μ μ = s.weight • sigmaEnergyEnd g N := by
    intro μ
    simp [stressAt, euclidDelta]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  simp

theorem stress_vacuum_sandwich (g : CartanFamily) (N : ℕ) (s : StressSample N) (μ ν : Fin 4) :
    sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ))
      (stressAt g N s μ ν ((1 : ℂ), (0 : Fin (N + 1) → ℂ))) = 0 := by
  rw [stressAt_vacuum]
  simp [sigmaOSInner]

theorem stress_sandwich_ne_curvature (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) (s : StressSample N) (μ ν : Fin 4) :
    sigmaOSInner ((1 : ℂ), (0 : Fin (N + 1) → ℂ))
        (stressAt g N s μ ν ((1 : ℂ), (0 : Fin (N + 1) → ℂ))) ≠
      ((sigmaTowerCurvatureTwoPoint g (1 / 2) : ℝ) : ℂ) := by
  rw [stress_vacuum_sandwich]
  have hpos : (0 : ℝ) < sigmaTowerCurvatureTwoPoint g (1 / 2) :=
    lt_trans (by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2)
      (curvature_half_gt_beta0 g hg)
  have hne : ((sigmaTowerCurvatureTwoPoint g (1 / 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact hne.symm

theorem no_rank_one_matches_profile (g : CartanFamily) (hg : isValidCompactSimple g)
    (f : EuclidSpacetime4 → ℂ) (x y : EuclidSpacetime4)
    (hsep : ‖x - y‖ = 1 / 2)
    (hx : star (f x) * f x = ((pureYMBeta0 g : ℝ) : ℂ))
    (hy : star (f y) * f y = ((pureYMBeta0 g : ℝ) : ℂ))
    (hxy : star (f x) * f y =
      ((sigmaTowerCurvatureTwoPoint g ‖x - y‖ : ℝ) : ℂ)) : False := by
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  have hgt : (pureYMBeta0 g : ℝ) < sigmaTowerCurvatureTwoPoint g (1 / 2) :=
    curvature_half_gt_beta0 g hg
  have hxnorm : ‖f x‖ ^ 2 = (pureYMBeta0 g : ℝ) := by
    have h := congrArg norm hx
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at h
    rw [sq]
    exact h
  have hynorm : ‖f y‖ ^ 2 = (pureYMBeta0 g : ℝ) := by
    have h := congrArg norm hy
    rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at h
    rw [sq]
    exact h
  have hxyNorm := congrArg norm hxy
  rw [norm_mul, norm_star, hsep, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (lt_trans hb hgt)] at hxyNorm
  have hprod : ‖f x‖ * ‖f y‖ = (pureYMBeta0 g : ℝ) := by
    have hx0 : 0 ≤ ‖f x‖ := norm_nonneg _
    have hy0 : 0 ≤ ‖f y‖ := norm_nonneg _
    calc
      ‖f x‖ * ‖f y‖ = Real.sqrt (‖f x‖ ^ 2) * Real.sqrt (‖f y‖ ^ 2) := by
        simp [Real.sqrt_sq hx0, Real.sqrt_sq hy0]
      _ = Real.sqrt (pureYMBeta0 g : ℝ) * Real.sqrt (pureYMBeta0 g : ℝ) := by rw [hxnorm, hynorm]
      _ = (pureYMBeta0 g : ℝ) := by rw [← Real.sqrt_mul hb.le, Real.sqrt_mul_self hb.le]
  rw [hprod] at hxyNorm
  exact ne_of_gt hgt hxyNorm.symm

theorem spatialShiftVec_apply (R : ℝ) (μ : Fin 4) :
    spatialShiftVec R μ = ![0, R, 0, 0] μ := rfl

theorem spatialShiftVec_norm (R : ℝ) (hR : 0 ≤ R) : ‖spatialShiftVec R‖ = R := by
  rw [EuclideanSpace.norm_eq]
  have hcoord : ∀ μ : Fin 4, spatialShiftVec R μ = if μ = 1 then R else 0 := by
    intro μ
    fin_cases μ <;> rfl
  simp only [hcoord, Fin.sum_univ_four, Real.norm_eq_abs]
  simp [show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 1 by decide, abs_of_nonneg hR, abs_zero]
  rw [Real.sqrt_sq hR]

theorem exists_half_separation : ∃ x y : EuclidSpacetime4, ‖x - y‖ = 1 / 2 := by
  refine ⟨spatialShiftVec (1 / 2), 0, ?_⟩
  rw [sub_zero, spatialShiftVec_norm (1 / 2) (by norm_num)]

theorem no_rank_one_pointwise_kernel (g : CartanFamily) (hg : isValidCompactSimple g)
    (f : EuclidSpacetime4 → ℂ)
    (hdiag : ∀ x : EuclidSpacetime4, star (f x) * f x = ((pureYMBeta0 g : ℝ) : ℂ))
    (hoff : ∀ x y : EuclidSpacetime4, 0 < ‖x - y‖ → ‖x - y‖ < 1 →
      star (f x) * f y = ((sigmaTowerCurvatureTwoPoint g ‖x - y‖ : ℝ) : ℂ)) : False := by
  obtain ⟨x, y, hsep⟩ := exists_half_separation
  have hxy : 0 < ‖x - y‖ ∧ ‖x - y‖ < 1 := by
    rw [hsep]
    norm_num
  exact no_rank_one_matches_profile g hg f x y hsep (hdiag x) (hdiag y) (hoff x y hxy.1 hxy.2)

end PhysicsTree.Gauge
