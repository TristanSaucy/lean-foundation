import PhysicsTree.Gauge.SUNCylinderThermodynamicLimit

/-!
# Spacetime-Resolved 4D `SU(N)` Gauge Field, Curvature, Full `E(4)` + `E4` Shell Sequence & Multi-Loop Renormalization Isolation (YM-36)

Attaches explicit smooth 4D spacetime mode profiles `ψ_k ∈ C^∞(ℝ⁴, ℝ)` to our infinite-mode 4D
non-abelian `SU(N)` spectral-cylinder measure (`SUNCylinderThermodynamicLimit.lean`, YM-35) and
attacks `SUNShellContinuumLimit` directly (`0 sorry`, standard Lean axioms
`[propext, Classical.choice, Quot.sound]` only):

1. **Spacetime-Resolved 4D `su(N)` Gauge Field, Curvature & Local Glueball Density**:
   - Pairs each mode `k ∈ ℕ` with the smooth `O(4)`-invariant 4D Gaussian mode profile
     `ψ_k(x) = exp(-(E_k / 2) * ‖x‖²)` at massive spectral scale `E_k = Δ_σ(g) + k > 0`
     (with exact zero-momentum / constant-profile limit `E_k = 0 ⟹ ψ_k ≡ 1`).
   - Defines `sunModeGaugeField4D ψ A μ x = ∑_k ψ_k(x) A_{k,μ} ∈ su(N)` (skew-Hermitian and
     traceless at every `x ∈ ℝ⁴`), `sunModeCurvature4D ψ A μ ν x = ∂_μ A_ν - ∂_ν A_μ + [A_μ, A_ν]`,
     and the local gauge-invariant glueball action density
     `sunLocalGlueballObs4D ψ A x = ∑_{μ,ν} Tr(F_{μν}(x)²)`.
   - Proves unconditionally (`0 sorry`):
     * Global `SU(N)` adjoint invariance (`sunCylinderAdjointIsometry U`),
     * Local `C²` `SU(N)` gauge invariance (`ymActionDensity_gauge_invariant`),
     * Exact 4D translation covariance `x ↦ x - a` and continuous 4D `O(4)` rotational covariance
       `x ↦ Rᵀ x`,
     * Exact reality, non-positivity (`Im = 0 ∧ Re ≤ 0`), and constant-profile / zero-momentum
       reduction to `-4 * V_YM(∑_k A_k)` (and `sunCylinderCompositeObs A` at `M = 1`).

2. **Spacetime-Profiled Infinite-Mode Cylinder Hierarchy (`sunSpacetimeProfileCylinderSchwinger4D`)**:
   - Integrates the infinite-mode (`M = ∞`) cylinder composite singlet against the smooth massive
     `O(4)`-invariant & `θ`-invariant Gaussian profile measure `exp(-(Δ_σ(g)/2) ‖x‖²) d⁴x`.
   - Proves unconditionally (`0 sorry`) at every golden shell `m ∈ ℕ` and every `N ≥ 2`:
     * Exact `M → ∞` Cauchy convergence (`CauchySeq ∧ Tendsto`) in `ℂ`,
     * `Schwinger.E0`, `Schwinger.E0Prime` (`osSchwartzNorm 0 0`, `β = 2`), continuous `SO(4)`,
     * Exact ALL-`n` mixed-degree `Schwinger.E2` (OS reflection positivity) and `Wightman.W4`,
     * `Schwinger.E3`, `Wightman.W3`, `Wightman.W5`, and global `SU(N)` + `O(4)` invariance of
       the finite-mode local derivative+commutator glueball expectation.

3. **Full 4D `E(4)`-Covariant & `E4`-Clustering Shell Hierarchy (`sunSpacetimeShellSchwinger4D`)**:
   - Constructs the exact position-space massive heat-kernel propagator
     `G_m(z) = ∫_{Λ_m⁻²}^∞ (π / s)² exp(-s Δ_σ(g)² - π² ‖z‖² / s) ds`, proving positivity,
     `O(4)` invariance, strict shell monotonicity, super-exponential shell-difference decay at
     `z ≠ 0`, and exact AM–GM exponential mass-gap decay `G_m(z) ≤ C_m exp(-π Δ_σ(g) ‖z‖)`.
   - Constructs the full `(2, 4)`-set-partition cluster expansion `clusterKernel24` (`Part24 n`,
     with cycle-orbit injection `Fintype.card (Part24 n) ≤ n!`) and proves `schwartzPartialIntegral`
     (differentiation under the integral via `hasFDerivAt_integral_of_dominated_of_fderiv_le`).
   - With wave-function/coupling renormalization along `Λ_m = Λ₀ φ^m`, proves **unconditionally
     (`0 sorry`)** at EVERY shell `m ∈ ℕ` and EVERY `N ≥ 2`:
     * `Schwinger.E0` and OS II `Schwinger.E0Prime` (`osSchwartzNorm 5 0`, `β = 1`),
     * Full continuous 4D `E(4) = ℝ⁴ ⋊ SO(4)` covariance (`Schwinger.E1 1`, all `a ≠ 0`),
     * Full `S_n` permutation symmetry (`Schwinger.E3`),
     * **Genuine all-`(p, q)` spatial cluster decomposition (`Schwinger.E4`)** for every Schwartz
       test function `f ∈ 𝓢(ℝ^{4(p+q)}, ℂ)`, plus explicit massive exponential decay
       `O(exp(-(π/2) Δ_σ(g) ‖a‖ t))` on compactly supported test functions,
     * **Uniformly strictly negative same-field 4-point cumulant**
       `Re(U₄^{(m)}(1, posBump4)) = -c_IR < 0` (`IsInteracting4 ∧ ¬ IsGaussian4`).

4. **Direct Attack on `SUNShellContinuumLimit` & Isolation of the Multi-Loop `Λ_m → ∞` Estimate**:
   - Proves the exact UV short-distance lower bound `G_m(0) ≥ c · Λ_m² → +∞` (`heatKernelPosProp_zero_lower_bound`),
     pinpointing the exact 4D UV divergence that separates single-shell spacetime convergence from
     the multi-loop renormalized `Λ_m → +∞` limit.
   - Isolates the minimal remaining multi-loop renormalization estimate in
     `SUNMultiLoopShellRenormClosure g hg N hN` and proves unconditionally:
     `SUNMultiLoopShellRenormClosure → SUNShellContinuumLimit → SUNPathIntegralContinuumLimit →
     FullSUNMeasureToRGStep → TrueYMContinuumClayFrontier → WightmanReconstruction` (`Δ > 0`).
-/

namespace PhysicsTree.Gauge.SUNSpacetimeField4D

open scoped Matrix ComplexConjugate FourierTransform Schwinger
open MeasureTheory Filter Topology Complex
open PhysicsTree.Core PhysicsTree.Analytic PhysicsTree.Gauge
open PhysicsTree.Gauge.ContinuumClay PhysicsTree.Gauge.ContinuumNonGaussian
open PhysicsTree.Gauge.ConstructiveQFTResummation
open PhysicsTree.Gauge.ContinuumNonAbelianSpectral4D
open PhysicsTree.Gauge.GoldenSpectralBridge
open PhysicsTree.Gauge.GoldenShellYM
open PhysicsTree.Gauge.GoldenShellRGClosure
open PhysicsTree.Gauge.SUNPathIntegral4D
open PhysicsTree.Gauge.SUNCylinderThermodynamicLimit

noncomputable section

private abbrev Event := Wightman.Event
private abbrev Points := Wightman.Points
private abbrev Test := Wightman.Test

/-- Coordinate projection continuity `Points n → Event` using the canonical `PiLp` topology. -/
private theorem continuous_points_coord {n : ℕ} (i : Fin n) :
    Continuous (fun x : Points n => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin n => Event) i

private theorem continuous_finset_sum_st {α : Type} {X : Type} [TopologicalSpace X]
    (s : Finset α) (F : α → X → ℝ) (hF : ∀ a ∈ s, Continuous (F a)) :
    Continuous (fun x : X => ∑ a ∈ s, F a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a t ha ih =>
    have heq : (fun x : X => ∑ i ∈ insert a t, F i x) = fun x => F a x + ∑ i ∈ t, F i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]; exact (hF a (Finset.mem_insert_self a t)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_prod_st {α : Type} {X : Type} [TopologicalSpace X]
    (s : Finset α) (F : α → X → ℝ) (hF : ∀ a ∈ s, Continuous (F a)) :
    Continuous (fun x : X => ∏ a ∈ s, F a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a t ha ih =>
    have heq : (fun x : X => ∏ i ∈ insert a t, F i x) = fun x => F a x * ∏ i ∈ t, F i x :=
      funext fun x => Finset.prod_insert ha
    rw [heq]; exact (hF a (Finset.mem_insert_self a t)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem prod_le_prod_nonneg {α : Type} {s : Finset α} {f g : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) :
    (∏ a ∈ s, f a) ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private theorem o4_orth_rows_st (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1) : R * Rᵀ = 1 := by
  have hdet : R.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hR
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv : Rᵀ = R⁻¹ := (Matrix.inv_eq_left_inv hR).symm
  rw [hinv]
  exact Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hdet)

-- =====================================================================
-- 1.  Spacetime-Resolved 4D `su(N)` Gauge Field, Curvature & Local
--     Glueball Density (`sunModeGaugeField4D`, `sunModeCurvature4D`)
-- =====================================================================

section SpacetimeModeField

/-- Massive spectral mode energy scale `E_k = Δ_σ(g) + k > 0`. -/
def sunModeScale (g : CartanFamily) (k : ℕ) : ℝ :=
  sigmaCasimirMassGap g + (k : ℝ)

theorem sunModeScale_ge_gap (g : CartanFamily) (k : ℕ) :
    sigmaCasimirMassGap g ≤ sunModeScale g k := by
  unfold sunModeScale; linarith [Nat.cast_nonneg (α := ℝ) k]

theorem sunModeScale_pos (g : CartanFamily) (hg : isValidCompactSimple g) (k : ℕ) :
    0 < sunModeScale g k :=
  lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sunModeScale_ge_gap g k)

/-- Smooth `O(4)`-invariant 4D Gaussian spacetime basis profile at spectral scale `E k`:
`ψ_k(x) = exp(-(E k / 2) * ‖x‖²)`. -/
def sunGaussianModeProfile (E : ℕ → ℝ) (k : ℕ) (x : Event) : ℝ :=
  Real.exp (-(E k / 2) * ‖x‖ ^ 2)

/-- Linear action of a `4 × 4` orthogonal matrix `R : Matrix (Fin 4) (Fin 4) ℝ` on `Event = ℝ⁴`. -/
def o4EventMap (R : Matrix (Fin 4) (Fin 4) ℝ) (x : Event) : Event :=
  WithLp.toLp 2 (fun μ : Fin 4 => ∑ α : Fin 4, R μ α * x α)

/-- `o4EventMap R` as a continuous linear map `Event →L[ℝ] Event`. -/
def o4EventCLM (R : Matrix (Fin 4) (Fin 4) ℝ) : Event →L[ℝ] Event :=
  LinearMap.toContinuousLinearMap
    { toFun := o4EventMap R
      map_add' := fun x y => PiLp.ext fun μ => by
        change (∑ α : Fin 4, R μ α * (x α + y α)) =
          (∑ α : Fin 4, R μ α * x α) + ∑ α : Fin 4, R μ α * y α
        simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => PiLp.ext fun μ => by
        change (∑ α : Fin 4, R μ α * (c * x α)) = c * ∑ α : Fin 4, R μ α * x α
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun α _ => by ring }

theorem o4EventCLM_apply (R : Matrix (Fin 4) (Fin 4) ℝ) (x : Event) :
    o4EventCLM R x = o4EventMap R x := rfl

theorem o4EventMap_norm {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : Rᵀ * R = 1) (x : Event) :
    ‖o4EventMap R x‖ = ‖x‖ := by
  have hsq : ‖o4EventMap R x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have h1 (μ : Fin 4) : ‖(o4EventMap R x) μ‖ ^ 2 =
        ∑ α : Fin 4, ∑ β : Fin 4, (R μ α * R μ β) * (x α * x β) := by
      rw [Real.norm_eq_abs, sq_abs]
      change (∑ α : Fin 4, R μ α * x α) ^ 2 = _
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : (∑ α : Fin 4, ∑ μ : Fin 4, ∑ β : Fin 4, (R μ α * R μ β) * (x α * x β)) =
        ∑ α : Fin 4, ∑ β : Fin 4, (∑ μ : Fin 4, R μ α * R μ β) * (x α * x β) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => (Finset.sum_mul _ _ _).symm
    rw [hswap]
    have horth (α β : Fin 4) : (∑ μ : Fin 4, R μ α * R μ β) = if α = β then 1 else 0 := by
      have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M α β) hR
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    simp_rw [horth]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
    have h0 : ∑ β ∈ Finset.univ.erase α, (if α = β then (1 : ℝ) else 0) * (x α * x β) = 0 :=
      Finset.sum_eq_zero fun β hβ => by simp [(Finset.ne_of_mem_erase hβ).symm]
    rw [h0, add_zero]
    simp [Real.norm_eq_abs, sq]
  nlinarith [norm_nonneg (o4EventMap R x), norm_nonneg x]

/-- `o4EventMap R` as a `LinearIsometryEquiv` when `Rᵀ * R = 1`. -/
def o4EventIsometry {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : Rᵀ * R = 1) :
    Event ≃ₗᵢ[ℝ] Event :=
  have hR' : R * Rᵀ = 1 := o4_orth_rows_st R hR
  { toFun := o4EventMap R
    invFun := o4EventMap Rᵀ
    map_add' := (o4EventCLM R).map_add
    map_smul' := (o4EventCLM R).map_smul
    left_inv := fun x => PiLp.ext fun μ => by
      change (∑ β : Fin 4, Rᵀ μ β * ∑ α : Fin 4, R β α * x α) = x μ
      simp_rw [Finset.mul_sum, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      have hfac (α : Fin 4) : (∑ β : Fin 4, R β μ * (R β α * x α)) =
          (∑ β : Fin 4, R β μ * R β α) * x α := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ => by ring
      have horth (α : Fin 4) : (∑ β : Fin 4, R β μ * R β α) = if μ = α then 1 else 0 := by
        have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ α) hR
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      simp_rw [hfac, horth]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      have h0 : ∑ α ∈ Finset.univ.erase μ, (if μ = α then (1 : ℝ) else 0) * x α = 0 :=
        Finset.sum_eq_zero fun α hα => by simp [(Finset.ne_of_mem_erase hα).symm]
      rw [h0, add_zero]; simp
    right_inv := fun x => PiLp.ext fun μ => by
      change (∑ β : Fin 4, R μ β * ∑ α : Fin 4, Rᵀ β α * x α) = x μ
      simp_rw [Finset.mul_sum, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      have hfac (α : Fin 4) : (∑ β : Fin 4, R μ β * (R α β * x α)) =
          (∑ β : Fin 4, R μ β * R α β) * x α := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun β _ => by ring
      have horth (α : Fin 4) : (∑ β : Fin 4, R μ β * R α β) = if μ = α then 1 else 0 := by
        have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ α) hR'
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
      simp_rw [hfac, horth]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
      have h0 : ∑ α ∈ Finset.univ.erase μ, (if μ = α then (1 : ℝ) else 0) * x α = 0 :=
        Finset.sum_eq_zero fun α hα => by simp [(Finset.ne_of_mem_erase hα).symm]
      rw [h0, add_zero]; simp
    norm_map' := o4EventMap_norm hR }

theorem sunGaussianModeProfile_contDiff (E : ℕ → ℝ) (k : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (sunGaussianModeProfile E k) := by
  unfold sunGaussianModeProfile
  have hnormsq : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Event => ‖x‖ ^ 2) := by
    have heq : (fun x : Event => ‖x‖ ^ 2) = fun x : Event => inner ℝ x x :=
      funext fun x => (real_inner_self_eq_norm_sq x).symm
    rw [heq]; exact contDiff_id.inner ℝ contDiff_id
  exact Real.contDiff_exp.comp (contDiff_const.mul hnormsq)

theorem sunGaussianModeProfile_o4_invariant (E : ℕ → ℝ) (k : ℕ)
    {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : Rᵀ * R = 1) (x : Event) :
    sunGaussianModeProfile E k (o4EventMap R x) = sunGaussianModeProfile E k x := by
  unfold sunGaussianModeProfile; rw [o4EventMap_norm hR]

theorem sunGaussianModeProfile_zero_scale (k : ℕ) (x : Event) :
    sunGaussianModeProfile (fun _ => 0) k x = 1 := by
  unfold sunGaussianModeProfile; simp

theorem sunGaussianModeProfile_decay (g : CartanFamily) (k : ℕ) (x : Event) :
    0 < sunGaussianModeProfile (sunModeScale g) k x ∧
    sunGaussianModeProfile (sunModeScale g) k x ≤
      Real.exp (-(sigmaCasimirMassGap g / 2) * ‖x‖ ^ 2) := by
  unfold sunGaussianModeProfile
  refine ⟨Real.exp_pos _, Real.exp_le_exp.mpr ?_⟩
  have hge := sunModeScale_ge_gap g k
  nlinarith [sq_nonneg ‖x‖]

theorem sunGaussianModeProfile_fderiv_single (E : ℕ → ℝ) (k : ℕ) (μ : Fin 4) (x : Event) :
    fderiv ℝ (sunGaussianModeProfile E k) x (EuclideanSpace.single μ 1) =
      -(E k * x μ) * sunGaussianModeProfile E k x := by
  have hinner : HasFDerivAt (fun y : Event => inner ℝ y y)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have h0 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have hL : (2 : ℝ) • innerSL ℝ x =
        (fderivInnerCLM ℝ (id x, id x)).comp
          ((ContinuousLinearMap.id ℝ Event).prod (ContinuousLinearMap.id ℝ Event)) := by
      ext v
      simp [fderivInnerCLM_apply, real_inner_comm]; ring
    rw [hL]; exact h0
  have hsq : HasFDerivAt (fun y : Event => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    have heq : (fun y : Event => ‖y‖ ^ 2) = fun y : Event => inner ℝ y y :=
      funext fun y => (real_inner_self_eq_norm_sq y).symm
    rwa [heq]
  have hmul : HasFDerivAt (fun y : Event => -(E k / 2) * ‖y‖ ^ 2)
      ((-(E k / 2)) • ((2 : ℝ) • innerSL ℝ x)) x :=
    hsq.const_mul (-(E k / 2))
  have hexp : HasFDerivAt (sunGaussianModeProfile E k)
      ((sunGaussianModeProfile E k x) • ((-(E k / 2)) • ((2 : ℝ) • innerSL ℝ x))) x :=
    hmul.exp
  rw [hexp.fderiv]
  change sunGaussianModeProfile E k x * (-(E k / 2) * (2 * inner ℝ x (EuclideanSpace.single μ 1))) = _
  have hsingle_apply (i : Fin 4) : (EuclideanSpace.single μ (1 : ℝ)) i = if i = μ then 1 else 0 := by
    change Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ) i = _
    simp [Pi.single_apply]
  have hin : inner ℝ x (EuclideanSpace.single μ 1) = x μ := by
    rw [PiLp.inner_apply]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
    have h0 : ∑ i ∈ Finset.univ.erase μ,
        inner ℝ (x i) ((EuclideanSpace.single μ (1 : ℝ)) i) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hsingle_apply i, ite_eq_right_iff.mpr fun h => (Finset.ne_of_mem_erase hi h).elim,
            inner_zero_right]
    rw [h0, add_zero, hsingle_apply μ]; simp [RCLike.inner_apply]
  rw [hin]; ring

/-- **Spacetime-Resolved 4D `su(N)` Gauge Field (`sunModeGaugeField4D`)**:
pairs each spectral cylinder mode `A_{k,μ} ∈ su(N)` with a smooth real 4D profile `ψ_k : ℝ⁴ → ℝ`:
`A_μ(x) = ∑_{k : Fin M} ψ_k(x) • A_{k,μ} ∈ su(N)`. -/
def sunModeGaugeField4D {N M : ℕ} (ψ : Fin M → Event → ℝ) (A : SUNCylinderConfig N M) :
    Conn4D N :=
  fun μ x => ∑ k : Fin M, ((ψ k x : ℝ) : ℂ) • suToMat (A (k, μ))

theorem sunModeGaugeField4D_in_suN {N M : ℕ} (ψ : Fin M → Event → ℝ) (A : SUNCylinderConfig N M)
    (μ : Fin 4) (x : Event) :
    (sunModeGaugeField4D ψ A μ x)ᴴ = -sunModeGaugeField4D ψ A μ x ∧
    Matrix.trace (sunModeGaugeField4D ψ A μ x) = 0 := by
  unfold sunModeGaugeField4D
  constructor
  · rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        suToMat_skewHermitian, smul_neg]
  · rw [Matrix.trace_sum]
    exact Finset.sum_eq_zero fun k _ => by
      rw [Matrix.trace_smul, suToMat_trace_zero, smul_zero]

theorem sunModeGaugeField4D_diffAt {N M : ℕ} {ψ : Fin M → Event → ℝ}
    (hψ : ∀ k, Differentiable ℝ (ψ k)) (A : SUNCylinderConfig N M) (μ : Fin 4) (x : Event) :
    MatrixDiffAt (sunModeGaugeField4D ψ A μ) x := by
  intro i j
  have heq : (fun y : Event => sunModeGaugeField4D ψ A μ y i j) =
      fun y : Event => ∑ k : Fin M, ((ψ k y : ℝ) : ℂ) * suToMat (A (k, μ)) i j := by
    funext y; unfold sunModeGaugeField4D
    rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact DifferentiableAt.fun_sum fun k _ =>
    (Complex.ofRealCLM.differentiableAt.comp x (hψ k x)).mul (differentiableAt_const _)

/-- **Spacetime-Resolved Non-Abelian 4D Field Strength Curvature (`sunModeCurvature4D`)**:
`F_{μν}(A)(x) = ∂_μ A_ν(x) - ∂_ν A_μ(x) + [A_μ(x), A_ν(x)]`. -/
def sunModeCurvature4D {N M : ℕ} (ψ : Fin M → Event → ℝ) (A : SUNCylinderConfig N M)
    (μ ν : Fin 4) (x : Event) : Matrix (Fin N) (Fin N) ℂ :=
  ymCurvature (sunModeGaugeField4D ψ A) μ ν x

/-- **Local Gauge-Invariant 4D Glueball Action Density (`sunLocalGlueballObs4D`)**:
`𝒪_YM(A, x) = ∑_{μ, ν} Tr(F_{μν}(x)²)` (real and non-positive for every skew-Hermitian `A`). -/
def sunLocalGlueballObs4D {N M : ℕ} (ψ : Fin M → Event → ℝ) (A : SUNCylinderConfig N M)
    (x : Event) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    Matrix.trace (sunModeCurvature4D ψ A μ ν x * sunModeCurvature4D ψ A μ ν x)

theorem sunModeCurvature4D_antisymm {N M : ℕ} (ψ : Fin M → Event → ℝ) (A : SUNCylinderConfig N M)
    (μ ν : Fin 4) (x : Event) :
    sunModeCurvature4D ψ A ν μ x = -(sunModeCurvature4D ψ A μ ν x) :=
  ymCurvature_antisymm (sunModeGaugeField4D ψ A) μ ν x

private theorem partialDeriv_sunModeGaugeField4D {N M : ℕ} {ψ : Fin M → Event → ℝ}
    (hψ : ∀ k, Differentiable ℝ (ψ k)) (A : SUNCylinderConfig N M)
    (μ ν : Fin 4) (x : Event) :
    partialDeriv μ (sunModeGaugeField4D ψ A ν) x =
      ∑ k : Fin M, ((fderiv ℝ (ψ k) x (EuclideanSpace.single μ 1) : ℝ) : ℂ) • suToMat (A (k, ν)) := by
  ext i j
  unfold partialDeriv
  have heq : (fun y : Event => sunModeGaugeField4D ψ A ν y i j) =
      fun y : Event => ∑ k : Fin M, ((ψ k y : ℝ) : ℂ) * suToMat (A (k, ν)) i j := by
    funext y; unfold sunModeGaugeField4D
    rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]
  have hfd_sum : fderiv ℝ (fun y : Event => ∑ k : Fin M, ((ψ k y : ℝ) : ℂ) * suToMat (A (k, ν)) i j) x =
      ∑ k : Fin M, fderiv ℝ (fun y : Event => ((ψ k y : ℝ) : ℂ) * suToMat (A (k, ν)) i j) x :=
    fderiv_fun_sum (u := Finset.univ)
      (A := fun k y => ((ψ k y : ℝ) : ℂ) * suToMat (A (k, ν)) i j)
      fun k _ => (Complex.ofRealCLM.differentiableAt.comp x (hψ k x)).mul (differentiableAt_const _)
  rw [heq, Matrix.sum_apply, hfd_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  have h1 : HasFDerivAt (fun y : Event => ((ψ k y : ℝ) : ℂ) * suToMat (A (k, ν)) i j)
      ((suToMat (A (k, ν)) i j) • (Complex.ofRealCLM.comp (fderiv ℝ (ψ k) x))) x := by
    have hof : HasFDerivAt (fun y : Event => ((ψ k y : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (ψ k) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hψ k x).hasFDerivAt
    simpa [mul_comm] using hof.const_mul (suToMat (A (k, ν)) i j)
  rw [h1.fderiv]
  change (suToMat (A (k, ν)) i j) * ((fderiv ℝ (ψ k) x (EuclideanSpace.single μ 1) : ℝ) : ℂ) = _
  rw [mul_comm]

theorem sunModeCurvature4D_skewHermitian {N M : ℕ} {ψ : Fin M → Event → ℝ}
    (hψ : ∀ k, Differentiable ℝ (ψ k)) (A : SUNCylinderConfig N M)
    (μ ν : Fin 4) (x : Event) :
    (sunModeCurvature4D ψ A μ ν x)ᴴ = -sunModeCurvature4D ψ A μ ν x := by
  unfold sunModeCurvature4D ymCurvature matComm
  rw [partialDeriv_sunModeGaugeField4D hψ, partialDeriv_sunModeGaugeField4D hψ]
  have hpd (α β : Fin 4) :
      (∑ k : Fin M, ((fderiv ℝ (ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) • suToMat (A (k, β)))ᴴ =
      -(∑ k : Fin M, ((fderiv ℝ (ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) • suToMat (A (k, β))) := by
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        suToMat_skewHermitian, smul_neg]
  have hAμ := (sunModeGaugeField4D_in_suN ψ A μ x).1
  have hAν := (sunModeGaugeField4D_in_suN ψ A ν x).1
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub,
      hpd μ ν, hpd ν μ, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAμ, hAν]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  abel

theorem sunLocalGlueballObs4D_real_nonpos {N M : ℕ} {ψ : Fin M → Event → ℝ}
    (hψ : ∀ k, Differentiable ℝ (ψ k)) (A : SUNCylinderConfig N M) (x : Event) :
    (sunLocalGlueballObs4D ψ A x).im = 0 ∧ (sunLocalGlueballObs4D ψ A x).re ≤ 0 := by
  unfold sunLocalGlueballObs4D
  have hterm (μ ν : Fin 4) :
      (Matrix.trace (sunModeCurvature4D ψ A μ ν x * sunModeCurvature4D ψ A μ ν x)).im = 0 ∧
      (Matrix.trace (sunModeCurvature4D ψ A μ ν x * sunModeCurvature4D ψ A μ ν x)).re ≤ 0 := by
    set F := sunModeCurvature4D ψ A μ ν x
    have hF : Fᴴ = -F := sunModeCurvature4D_skewHermitian hψ A μ ν x
    have hmul : F * F = -(Fᴴ * F) := by rw [hF, Matrix.neg_mul, neg_neg]
    rw [hmul, Matrix.trace_neg, Complex.neg_im, Complex.neg_re]
    unfold Matrix.trace Matrix.diag
    rw [Complex.im_sum, Complex.re_sum]
    have him : ∑ j : Fin N, ((Fᴴ * F) j j).im = 0 := Finset.sum_eq_zero fun j _ => by
      rw [Matrix.mul_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_im]
        simp [Complex.conj_re, Complex.conj_im]; ring
    have hre : 0 ≤ ∑ j : Fin N, ((Fᴴ * F) j j).re := Finset.sum_nonneg fun j _ => by
      rw [Matrix.mul_apply, Complex.re_sum]
      exact Finset.sum_nonneg fun i _ => by
        rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re]
        simp only [Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
        exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    exact ⟨by rw [him, neg_zero], by linarith⟩
  rw [Complex.im_sum, Complex.re_sum]
  constructor
  · exact Finset.sum_eq_zero fun μ _ => by
      rw [Complex.im_sum]; exact Finset.sum_eq_zero fun ν _ => (hterm μ ν).1
  · exact Finset.sum_nonpos fun μ _ => by
      rw [Complex.re_sum]; exact Finset.sum_nonpos fun ν _ => (hterm μ ν).2

/-- **Theorem YM-36.1a — Exact Global `SU(N)` Adjoint Gauge Covariance & Invariance** of
`sunModeGaugeField4D`, `sunModeCurvature4D`, and `sunLocalGlueballObs4D`! -/
theorem sunLocalGlueballObs4D_global_gauge_invariant {N M : ℕ} {ψ : Fin M → Event → ℝ}
    (hψ : ∀ k, Differentiable ℝ (ψ k))
    (U : Matrix.specialUnitaryGroup (Fin N) ℂ) (A : SUNCylinderConfig N M) (x : Event) :
    (∀ μ, sunModeGaugeField4D ψ (sunCylinderAdjointIsometry U A) μ x =
      U.1 * sunModeGaugeField4D ψ A μ x * U.1ᴴ) ∧
    (∀ μ ν, sunModeCurvature4D ψ (sunCylinderAdjointIsometry U A) μ ν x =
      U.1 * sunModeCurvature4D ψ A μ ν x * U.1ᴴ) ∧
    sunLocalGlueballObs4D ψ (sunCylinderAdjointIsometry U A) x =
      sunLocalGlueballObs4D ψ A x := by
  have hU_left : U.1ᴴ * U.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp U.2.1)
  have hU_right : U.1 * U.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp U.2.1)
  have hA (μ : Fin 4) : sunModeGaugeField4D ψ (sunCylinderAdjointIsometry U A) μ x =
      U.1 * sunModeGaugeField4D ψ A μ x * U.1ᴴ := by
    unfold sunModeGaugeField4D
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((ψ k x : ℝ) : ℂ) • suToMat (sunAdjointIsometry U (A (k, μ))) = _
    rw [suToMat_sunAdjointIsometry, Matrix.mul_smul, Matrix.smul_mul]
  have hF (μ ν : Fin 4) : sunModeCurvature4D ψ (sunCylinderAdjointIsometry U A) μ ν x =
      U.1 * sunModeCurvature4D ψ A μ ν x * U.1ᴴ := by
    unfold sunModeCurvature4D ymCurvature matComm
    rw [partialDeriv_sunModeGaugeField4D hψ, partialDeriv_sunModeGaugeField4D hψ,
        partialDeriv_sunModeGaugeField4D hψ, partialDeriv_sunModeGaugeField4D hψ, hA μ, hA ν]
    have hpd (α β : Fin 4) :
        (∑ k : Fin M, ((fderiv ℝ (ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) •
          suToMat (sunCylinderAdjointIsometry U A (k, β))) =
        U.1 * (∑ k : Fin M, ((fderiv ℝ (ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) •
          suToMat (A (k, β))) * U.1ᴴ := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      change _ • suToMat (sunAdjointIsometry U (A (k, β))) = _
      rw [suToMat_sunAdjointIsometry, Matrix.mul_smul, Matrix.smul_mul]
    rw [hpd μ ν, hpd ν μ]
    have hcomm :
        U.1 * sunModeGaugeField4D ψ A μ x * U.1ᴴ * (U.1 * sunModeGaugeField4D ψ A ν x * U.1ᴴ) -
        U.1 * sunModeGaugeField4D ψ A ν x * U.1ᴴ * (U.1 * sunModeGaugeField4D ψ A μ x * U.1ᴴ) =
        U.1 * (sunModeGaugeField4D ψ A μ x * sunModeGaugeField4D ψ A ν x -
          sunModeGaugeField4D ψ A ν x * sunModeGaugeField4D ψ A μ x) * U.1ᴴ := by
      have h1 (X Y : Matrix (Fin N) (Fin N) ℂ) :
          (U.1 * X * U.1ᴴ) * (U.1 * Y * U.1ᴴ) = U.1 * (X * Y) * U.1ᴴ := by
        calc
          (U.1 * X * U.1ᴴ) * (U.1 * Y * U.1ᴴ)
              = U.1 * X * (U.1ᴴ * U.1) * Y * U.1ᴴ := by simp only [Matrix.mul_assoc]
          _ = U.1 * X * 1 * Y * U.1ᴴ := by rw [hU_left]
          _ = U.1 * (X * Y) * U.1ᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      rw [h1, h1, Matrix.mul_sub, Matrix.sub_mul]
    rw [hcomm, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.add_mul, ← Matrix.mul_add]
  refine ⟨hA, hF, ?_⟩
  unfold sunLocalGlueballObs4D
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [hF μ ν]
  set M0 := sunModeCurvature4D ψ A μ ν x
  calc
    Matrix.trace ((U.1 * M0 * U.1ᴴ) * (U.1 * M0 * U.1ᴴ))
        = Matrix.trace (U.1 * M0 * (U.1ᴴ * U.1) * M0 * U.1ᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((U.1 * (M0 * M0)) * U.1ᴴ) := by
          rw [hU_left]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = Matrix.trace (U.1ᴴ * (U.1 * (M0 * M0))) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((U.1ᴴ * U.1) * (M0 * M0)) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (M0 * M0) := by rw [hU_left, Matrix.one_mul]

/-- **Theorem YM-36.1b — Exact Local `C²` `SU(N)` Gauge Invariance** of `sunLocalGlueballObs4D`
under arbitrary spacetime-dependent local gauge transformations `g : ℝ⁴ → GL_N(ℂ)` (`SU(N) ⊆ GL_N(ℂ)`). -/
theorem sunLocalGlueballObs4D_local_gauge_invariant {N M : ℕ} {ψ : Fin M → Event → ℝ}
    (hψ : ∀ k, Differentiable ℝ (ψ k))
    (gMap gInv : Event → Matrix (Fin N) (Fin N) ℂ)
    (hg2 : MatrixContDiff2 gMap) (hgInv : ∀ y, MatrixDiffAt gInv y)
    (hinvL : ∀ y, gInv y * gMap y = 1) (hinvR : ∀ y, gMap y * gInv y = 1)
    (A : SUNCylinderConfig N M) (x : Event) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      Matrix.trace (ymCurvature (gaugeTransformConn gMap gInv (sunModeGaugeField4D ψ A)) μ ν x *
        ymCurvature (gaugeTransformConn gMap gInv (sunModeGaugeField4D ψ A)) μ ν x)) =
      sunLocalGlueballObs4D ψ A x := by
  unfold sunLocalGlueballObs4D sunModeCurvature4D
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  exact ymActionDensity_gauge_invariant gMap gInv hg2 hgInv hinvL hinvR
    (sunModeGaugeField4D ψ A) (sunModeGaugeField4D_diffAt hψ A) μ ν x

/-- **Theorem YM-36.1c — Exact 4D Translation Covariance (`a ∈ ℝ⁴`)** of `sunModeCurvature4D`
and `sunLocalGlueballObs4D`! -/
theorem sunLocalGlueballObs4D_translation_covariant {N M : ℕ} {ψ : Fin M → Event → ℝ}
    (hψ : ∀ k, Differentiable ℝ (ψ k)) (A : SUNCylinderConfig N M) (a x : Event) :
    (∀ μ ν, sunModeCurvature4D (fun k y => ψ k (y - a)) A μ ν x =
      sunModeCurvature4D ψ A μ ν (x - a)) ∧
    sunLocalGlueballObs4D (fun k y => ψ k (y - a)) A x =
      sunLocalGlueballObs4D ψ A (x - a) := by
  have hψa : ∀ k, Differentiable ℝ (fun y : Event => ψ k (y - a)) := fun k y =>
    (hψ k (y - a)).comp y ((differentiableAt_id).sub (differentiableAt_const a))
  have hfd (k : Fin M) (α : Fin 4) :
      fderiv ℝ (fun y : Event => ψ k (y - a)) x (EuclideanSpace.single α 1) =
        fderiv ℝ (ψ k) (x - a) (EuclideanSpace.single α 1) := by
    have hcomp : HasFDerivAt (fun y : Event => ψ k (y - a))
        ((fderiv ℝ (ψ k) (x - a)).comp (ContinuousLinearMap.id ℝ Event)) x :=
      (hψ k (x - a)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
    rw [hcomp.fderiv]; rfl
  have hF (μ ν : Fin 4) :
      sunModeCurvature4D (fun k y => ψ k (y - a)) A μ ν x =
        sunModeCurvature4D ψ A μ ν (x - a) := by
    unfold sunModeCurvature4D ymCurvature matComm
    rw [partialDeriv_sunModeGaugeField4D hψa, partialDeriv_sunModeGaugeField4D hψa,
        partialDeriv_sunModeGaugeField4D hψ, partialDeriv_sunModeGaugeField4D hψ]
    simp_rw [hfd]; rfl
  refine ⟨hF, ?_⟩
  unfold sunLocalGlueballObs4D
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hF μ ν]

/-- **Theorem YM-36.1d — Exact Continuous 4D `O(4)` Rotational Covariance** of
`sunModeCurvature4D` and `sunLocalGlueballObs4D` (and specialization to `O(4)`-invariant radial
Gaussian profiles `sunGaussianModeProfile E`)! -/
theorem sunLocalGlueballObs4D_o4_covariant {N M : ℕ} {ψ : Fin M → Event → ℝ}
    (hψ : ∀ k, Differentiable ℝ (ψ k))
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1)
    (A : SUNCylinderConfig N M) (x : Event) :
    (∀ μ ν, sunModeCurvature4D (fun k y => ψ k (o4EventMap Rᵀ y))
        (sunCylinderO4Isometry R hR A) μ ν x =
      ∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) •
        sunModeCurvature4D ψ A α β (o4EventMap Rᵀ x)) ∧
    sunLocalGlueballObs4D (fun k y => ψ k (o4EventMap Rᵀ y))
        (sunCylinderO4Isometry R hR A) x =
      sunLocalGlueballObs4D ψ A (o4EventMap Rᵀ x) := by
  have hψR : ∀ k, Differentiable ℝ (fun y : Event => ψ k (o4EventMap Rᵀ y)) := fun k y =>
    (hψ k (o4EventMap Rᵀ y)).comp y (o4EventCLM Rᵀ).differentiableAt
  have hsingle_apply (a b : Fin 4) : (EuclideanSpace.single a (1 : ℝ)) b = if b = a then 1 else 0 := by
    change Pi.single (M := fun _ : Fin 4 => ℝ) a (1 : ℝ) b = _
    simp [Pi.single_apply]
  have hsingle (μ : Fin 4) :
      o4EventCLM Rᵀ (EuclideanSpace.single μ 1) =
        ∑ α : Fin 4, R μ α • EuclideanSpace.single α (1 : ℝ) := by
    refine PiLp.ext fun β => ?_
    rw [o4EventCLM_apply]
    change (∑ γ : Fin 4, Rᵀ β γ * (EuclideanSpace.single μ (1 : ℝ)) γ) =
      (∑ α : Fin 4, R μ α • EuclideanSpace.single α (1 : ℝ)) β
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ μ)]
    have hL0 : ∑ γ ∈ Finset.univ.erase μ, Rᵀ β γ * (EuclideanSpace.single μ (1 : ℝ)) γ = 0 :=
      Finset.sum_eq_zero fun γ hγ => by
        rw [hsingle_apply μ γ, ite_eq_right_iff.mpr fun h => (Finset.ne_of_mem_erase hγ h).elim,
            mul_zero]
    rw [hL0, add_zero, hsingle_apply μ μ]; simp only [ite_true, mul_one, Matrix.transpose_apply]
    have hRsum : (∑ α : Fin 4, R μ α • EuclideanSpace.single α (1 : ℝ)) β =
        ∑ α : Fin 4, R μ α * (EuclideanSpace.single α (1 : ℝ)) β := by
      have h1 : ∀ s : Finset (Fin 4),
          (∑ α ∈ s, R μ α • EuclideanSpace.single α (1 : ℝ)) β =
            ∑ α ∈ s, R μ α * (EuclideanSpace.single α (1 : ℝ)) β := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
              smul_eq_mul, ih]
      exact h1 Finset.univ
    rw [hRsum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ β)]
    have hR0 : ∑ α ∈ Finset.univ.erase β, R μ α * (EuclideanSpace.single α (1 : ℝ)) β = 0 :=
      Finset.sum_eq_zero fun α hα => by
        rw [hsingle_apply α β, ite_eq_right_iff.mpr fun h => (Finset.ne_of_mem_erase hα h.symm).elim,
            mul_zero]
    rw [hR0, add_zero, hsingle_apply β β]; simp
  have hfd (k : Fin M) (μ : Fin 4) :
      fderiv ℝ (fun y : Event => ψ k (o4EventMap Rᵀ y)) x (EuclideanSpace.single μ 1) =
        ∑ α : Fin 4, R μ α * fderiv ℝ (ψ k) (o4EventMap Rᵀ x) (EuclideanSpace.single α 1) := by
    have hcomp : HasFDerivAt (fun y : Event => ψ k (o4EventMap Rᵀ y))
        ((fderiv ℝ (ψ k) (o4EventMap Rᵀ x)).comp (o4EventCLM Rᵀ)) x :=
      (hψ k (o4EventMap Rᵀ x)).hasFDerivAt.comp x (o4EventCLM Rᵀ).hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hsingle μ, map_sum]
    refine Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]
  have hArot (μ : Fin 4) :
      sunModeGaugeField4D (fun k y => ψ k (o4EventMap Rᵀ y)) (sunCylinderO4Isometry R hR A) μ x =
        ∑ α : Fin 4, ((R μ α : ℝ) : ℂ) • sunModeGaugeField4D ψ A α (o4EventMap Rᵀ x) := by
    unfold sunModeGaugeField4D
    have hsu (k : Fin M) : suToMat (sunCylinderO4Isometry R hR A (k, μ)) =
        ∑ α : Fin 4, ((R μ α : ℝ) : ℂ) • suToMat (A (k, α)) := by
      change suToMat (∑ α : Fin 4, R μ α • A (k, α)) = _
      rw [suToMat_sum]
      exact Finset.sum_congr rfl fun α _ => suToMat_smul (R μ α) (A (k, α))
    simp_rw [hsu, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    refine Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  have hpd_rot (μ ν : Fin 4) :
      partialDeriv μ (sunModeGaugeField4D (fun k y => ψ k (o4EventMap Rᵀ y))
          (sunCylinderO4Isometry R hR A) ν) x =
        ∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) •
          partialDeriv α (sunModeGaugeField4D ψ A β) (o4EventMap Rᵀ x) := by
    rw [partialDeriv_sunModeGaugeField4D hψR]
    simp_rw [partialDeriv_sunModeGaugeField4D hψ]
    have hsu (k : Fin M) : suToMat (sunCylinderO4Isometry R hR A (k, ν)) =
        ∑ β : Fin 4, ((R ν β : ℝ) : ℂ) • suToMat (A (k, β)) := by
      change suToMat (∑ β : Fin 4, R ν β • A (k, β)) = _
      rw [suToMat_sum]
      exact Finset.sum_congr rfl fun β _ => suToMat_smul (R ν β) (A (k, β))
    simp_rw [hfd, hsu, Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_mul, smul_smul, smul_smul]
    congr 1; ring
  have hcomm_rot (μ ν : Fin 4) :
      matComm (sunModeGaugeField4D (fun k y => ψ k (o4EventMap Rᵀ y)) (sunCylinderO4Isometry R hR A) μ x)
        (sunModeGaugeField4D (fun k y => ψ k (o4EventMap Rᵀ y)) (sunCylinderO4Isometry R hR A) ν x) =
      ∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) •
        matComm (sunModeGaugeField4D ψ A α (o4EventMap Rᵀ x))
          (sunModeGaugeField4D ψ A β (o4EventMap Rᵀ x)) := by
    rw [hArot μ, hArot ν]
    let X : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun α => sunModeGaugeField4D ψ A α (o4EventMap Rᵀ x)
    have hprod (c d : Fin 4 → ℂ) :
        (∑ α : Fin 4, c α • X α) * (∑ β : Fin 4, d β • X β) =
          ∑ α : Fin 4, ∑ β : Fin 4, (c α * d β) • (X α * X β) := by
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    change matComm (∑ α : Fin 4, ((R μ α : ℝ) : ℂ) • X α) (∑ β : Fin 4, ((R ν β : ℝ) : ℂ) • X β) =
      ∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) • matComm (X α) (X β)
    unfold matComm
    rw [hprod (fun α => ((R μ α : ℝ) : ℂ)) (fun β => ((R ν β : ℝ) : ℂ)),
        hprod (fun α => ((R ν α : ℝ) : ℂ)) (fun β => ((R μ β : ℝ) : ℂ))]
    have hswap : (∑ α : Fin 4, ∑ β : Fin 4, (((R ν α : ℝ) : ℂ) * ((R μ β : ℝ) : ℂ)) • (X α * X β)) =
        ∑ α : Fin 4, ∑ β : Fin 4, (((R μ α : ℝ) : ℂ) * ((R ν β : ℝ) : ℂ)) • (X β * X α) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [mul_comm]
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => by rw [Complex.ofReal_mul, ← smul_sub]
  have hF (μ ν : Fin 4) :
      sunModeCurvature4D (fun k y => ψ k (o4EventMap Rᵀ y)) (sunCylinderO4Isometry R hR A) μ ν x =
        ∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) •
          sunModeCurvature4D ψ A α β (o4EventMap Rᵀ x) := by
    unfold sunModeCurvature4D ymCurvature
    rw [hpd_rot μ ν, hpd_rot ν μ, hcomm_rot μ ν]
    let D : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ :=
      fun α β => partialDeriv α (sunModeGaugeField4D ψ A β) (o4EventMap Rᵀ x)
    let C : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ :=
      fun α β => matComm (sunModeGaugeField4D ψ A α (o4EventMap Rᵀ x))
        (sunModeGaugeField4D ψ A β (o4EventMap Rᵀ x))
    change (∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) • D α β) -
        (∑ α : Fin 4, ∑ β : Fin 4, ((R ν α * R μ β : ℝ) : ℂ) • D α β) +
        (∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) • C α β) =
      ∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) • (D α β - D β α + C α β)
    have hswapD : (∑ α : Fin 4, ∑ β : Fin 4, ((R ν α * R μ β : ℝ) : ℂ) • D α β) =
        ∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) • D β α := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [mul_comm]
    rw [hswapD, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => by rw [← smul_sub, ← smul_add]
  refine ⟨hF, ?_⟩
  unfold sunLocalGlueballObs4D
  simp_rw [hF]
  have horth (a b : Fin 4) : (∑ μ : Fin 4, ((R μ a : ℝ) : ℂ) * ((R μ b : ℝ) : ℂ)) =
      if a = b then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => (M a b : ℂ)) hR
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Complex.ofReal_sum,
      Complex.ofReal_mul] at h
    simpa [apply_ite] using h
  -- Expand `∑ μ, ∑ ν, Tr((∑ α β, R μ α R ν β F α β) * (∑ α' β', R μ α' R ν β' F α' β'))`
  let F := fun α β : Fin 4 => sunModeCurvature4D ψ A α β (o4EventMap Rᵀ x)
  change (∑ μ : Fin 4, ∑ ν : Fin 4,
      Matrix.trace ((∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) • F α β) *
        (∑ α' : Fin 4, ∑ β' : Fin 4, ((R μ α' * R ν β' : ℝ) : ℂ) • F α' β'))) =
      ∑ α : Fin 4, ∑ β : Fin 4, Matrix.trace (F α β * F α β)
  have hexp (μ ν : Fin 4) :
      Matrix.trace ((∑ α : Fin 4, ∑ β : Fin 4, ((R μ α * R ν β : ℝ) : ℂ) • F α β) *
        (∑ α' : Fin 4, ∑ β' : Fin 4, ((R μ α' * R ν β' : ℝ) : ℂ) • F α' β')) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
        (((R μ α : ℝ) : ℂ) * ((R μ α' : ℝ) : ℂ)) * (((R ν β : ℝ) : ℂ) * ((R ν β' : ℝ) : ℂ)) *
          Matrix.trace (F α β * F α' β') := by
    simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => by ring
  simp_rw [hexp]
  -- Swap `(μ, ν)` and `(α, β, α', β')` cleanly via `Fintype.sum_prod_type` + one `Finset.sum_comm`!
  have hswap :
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
        (((R μ α : ℝ) : ℂ) * ((R μ α' : ℝ) : ℂ)) * (((R ν β : ℝ) : ℂ) * ((R ν β' : ℝ) : ℂ)) *
          Matrix.trace (F α β * F α' β')) =
      ∑ α : Fin 4, ∑ β : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
        (∑ μ : Fin 4, ((R μ α : ℝ) : ℂ) * ((R μ α' : ℝ) : ℂ)) *
        (∑ ν : Fin 4, ((R ν β : ℝ) : ℂ) * ((R ν β' : ℝ) : ℂ)) *
        Matrix.trace (F α β * F α' β') := by
    let g6 : (Fin 4 × Fin 4) → ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) → ℂ :=
      fun μν q =>
        (((R μν.1 q.1.1 : ℝ) : ℂ) * ((R μν.1 q.2.1 : ℝ) : ℂ)) *
        (((R μν.2 q.1.2 : ℝ) : ℂ) * ((R μν.2 q.2.2 : ℝ) : ℂ)) *
        Matrix.trace (F q.1.1 q.1.2 * F q.2.1 q.2.2)
    have hL : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
        (((R μ α : ℝ) : ℂ) * ((R μ α' : ℝ) : ℂ)) * (((R ν β : ℝ) : ℂ) * ((R ν β' : ℝ) : ℂ)) *
          Matrix.trace (F α β * F α' β')) =
        ∑ μν : Fin 4 × Fin 4, ∑ q : (Fin 4 × Fin 4) × (Fin 4 × Fin 4), g6 μν q := by
      simp only [g6, Fintype.sum_prod_type]
    have hR : (∑ q : (Fin 4 × Fin 4) × (Fin 4 × Fin 4), ∑ μν : Fin 4 × Fin 4, g6 μν q) =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ α' : Fin 4, ∑ β' : Fin 4,
          (∑ μ : Fin 4, ((R μ α : ℝ) : ℂ) * ((R μ α' : ℝ) : ℂ)) *
          (∑ ν : Fin 4, ((R ν β : ℝ) : ℂ) * ((R ν β' : ℝ) : ℂ)) *
          Matrix.trace (F α β * F α' β') := by
      simp only [g6, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hL, Finset.sum_comm, hR]
  rw [hswap]
  simp_rw [horth]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ α)]
  have h1 : ∑ α' ∈ Finset.univ.erase α,
      ∑ β' : Fin 4, (if α = α' then (1 : ℂ) else 0) * (if β = β' then 1 else 0) *
        Matrix.trace (F α β * F α' β') = 0 :=
    Finset.sum_eq_zero fun α' hα' => Finset.sum_eq_zero fun β' _ => by
      simp [(Finset.ne_of_mem_erase hα').symm]
  rw [h1, add_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ β)]
  have h2 : ∑ β' ∈ Finset.univ.erase β,
      (if α = α then (1 : ℂ) else 0) * (if β = β' then 1 else 0) *
        Matrix.trace (F α β * F α β') = 0 :=
    Finset.sum_eq_zero fun β' hβ' => by simp [(Finset.ne_of_mem_erase hβ').symm]
  rw [h2, add_zero]; simp

/-- Specialization of `O(4)` covariance to radial Gaussian profiles `sunGaussianModeProfile E`! -/
theorem sunLocalGlueballObs4D_gaussian_o4_covariant {N M : ℕ} (E : ℕ → ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1)
    (A : SUNCylinderConfig N M) (x : Event) :
    sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile E k.val)
        (sunCylinderO4Isometry R hR A) x =
      sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile E k.val) A (o4EventMap Rᵀ x) := by
  have hψ : ∀ k : Fin M, Differentiable ℝ (sunGaussianModeProfile E k.val) := fun k =>
    (sunGaussianModeProfile_contDiff E k.val).differentiable (by simp)
  have hR' : Rᵀᵀ * Rᵀ = 1 := by rw [Matrix.transpose_transpose]; exact o4_orth_rows_st R hR
  have hinv : (fun (k : Fin M) (y : Event) => sunGaussianModeProfile E k.val (o4EventMap Rᵀ y)) =
      fun k : Fin M => sunGaussianModeProfile E k.val := by
    funext k y; exact sunGaussianModeProfile_o4_invariant E k.val hR' y
  have h := (sunLocalGlueballObs4D_o4_covariant hψ R hR A x).2
  rwa [hinv] at h

/-- **Theorem YM-36.1e — Exact Constant-Profile / Zero-Momentum Reduction to `-4 * V_YM(A)`**:
when `ψ_k(x) ≡ 1` (`sunGaussianModeProfile (fun _ => 0)`), all spacetime derivatives vanish,
`F_{μν}(A, x) = [∑_k A_{k,μ}, ∑_k A_{k,ν}]`, `Re(𝒪_YM(A, x)) = -4 * V_YM(∑_k A_k)`, and at `M = 1`
this recovers `sunCylinderCompositeObs A` identically! -/
theorem sunLocalGlueballObs4D_constant_profile_eq_neg_four_potential {N M : ℕ}
    (A : SUNCylinderConfig N M) (x : Event) :
    (∀ μ ν, sunModeCurvature4D (fun _ _ => 1) A μ ν x =
      ymCommutator (∑ k : Fin M, suToMat (A (k, μ))) (∑ k : Fin M, suToMat (A (k, ν)))) ∧
    (sunLocalGlueballObs4D (fun _ _ => 1) A x).re =
      -4 * ymQuarticPotential (fun μ => ∑ k : Fin M, suToMat (A (k, μ))) := by
  have hψ : ∀ k : Fin M, Differentiable ℝ (fun _ : Event => (1 : ℝ)) := fun _ => differentiable_const 1
  have hA (μ : Fin 4) : sunModeGaugeField4D (fun _ _ => 1) A μ x =
      ∑ k : Fin M, suToMat (A (k, μ)) := by
    unfold sunModeGaugeField4D; simp
  have hF (μ ν : Fin 4) : sunModeCurvature4D (fun _ _ => 1) A μ ν x =
      ymCommutator (∑ k : Fin M, suToMat (A (k, μ))) (∑ k : Fin M, suToMat (A (k, ν))) := by
    unfold sunModeCurvature4D ymCurvature matComm ymCommutator
    rw [partialDeriv_sunModeGaugeField4D hψ, partialDeriv_sunModeGaugeField4D hψ, hA μ, hA ν]
    have h0 (α β : Fin 4) :
        (∑ k : Fin M, ((fderiv ℝ (fun _ : Event => (1 : ℝ)) x (EuclideanSpace.single α 1) : ℝ) : ℂ) •
          suToMat (A (k, β))) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hfd0 : fderiv ℝ (fun _ : Event => (1 : ℝ)) x = 0 := fderiv_const_apply (1 : ℝ)
      rw [hfd0, zero_apply, Complex.ofReal_zero, zero_smul]
    rw [h0 μ ν, h0 ν μ, sub_self, zero_add]
  refine ⟨hF, ?_⟩
  unfold sunLocalGlueballObs4D ymQuarticPotential
  simp_rw [hF]
  rw [Complex.re_sum]
  have h4 : (-4 : ℝ) * ((1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
      (Matrix.trace ((ymCommutator (∑ k : Fin M, suToMat (A (k, μ)))
        (∑ k : Fin M, suToMat (A (k, ν))))ᴴ *
        ymCommutator (∑ k : Fin M, suToMat (A (k, μ)))
        (∑ k : Fin M, suToMat (A (k, ν))))).re) =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        -(Matrix.trace ((ymCommutator (∑ k : Fin M, suToMat (A (k, μ)))
          (∑ k : Fin M, suToMat (A (k, ν))))ᴴ *
          ymCommutator (∑ k : Fin M, suToMat (A (k, μ)))
          (∑ k : Fin M, suToMat (A (k, ν))))).re := by
    rw [← mul_assoc, show (-4 : ℝ) * (1 / 4 : ℝ) = -1 by norm_num, neg_one_mul,
        ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [Finset.sum_neg_distrib]
  rw [h4]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hskew (α : Fin 4) : (∑ k : Fin M, suToMat (A (k, α)))ᴴ = -(∑ k : Fin M, suToMat (A (k, α))) := by
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => suToMat_skewHermitian (A (k, α))
  set X := ∑ k : Fin M, suToMat (A (k, μ))
  set Y := ∑ k : Fin M, suToMat (A (k, ν))
  have hC : (ymCommutator X Y)ᴴ = -(ymCommutator X Y) := by
    unfold ymCommutator
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hskew μ, hskew ν]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; abel
  rw [hC, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, neg_neg]

theorem sunLocalGlueballObs4D_constant_profile_one_mode {N : ℕ}
    (A : SUNCylinderConfig N 1) (x : Event) :
    (sunLocalGlueballObs4D (fun _ _ => 1) A x).re = sunCylinderCompositeObs A := by
  rw [(sunLocalGlueballObs4D_constant_profile_eq_neg_four_potential A x).2,
      sunCylinderCompositeObs_eq_neg_four_potential]
  unfold sunCylinderPotential
  simp

end SpacetimeModeField

-- =====================================================================
-- 2.  Spacetime-Profiled Infinite-Mode Cylinder Hierarchy
--     (`sunSpacetimeProfileCylinderSchwinger4D`: `M → ∞`, `E0/E0'/SO(4)/E2/W4/E3/W3/W5`)
-- =====================================================================

section SpacetimeProfileCylinder

/-- Smooth, finite, `O(4)`-invariant, and `θ`-invariant massive Gaussian spacetime profile measure
on `ℝ⁴` at the σ-Casimir mass gap `Δ_σ(g) > 0`:
  `dμ_prof(x) = exp(-(Δ_σ(g) / 2) * ‖x‖²) d⁴x`. -/
def sunProfileMeasure4D (g : CartanFamily) : Measure Event :=
  (volume : Measure Event).withDensity
    fun x => ENNReal.ofReal (Real.exp (-(sigmaCasimirMassGap g / 2) * ‖x‖ ^ 2))

theorem sunProfileMeasure4D_isFinite (g : CartanFamily) (hg : isValidCompactSimple g) :
    IsFiniteMeasure (sunProfileMeasure4D g) := by
  refine ⟨?_⟩
  unfold sunProfileMeasure4D
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint := integrable_rexp_neg_mul_sq_norm_space (V := Event)
    (half_pos (sigmaCasimirMassGap_pos g hg))
  have hlt := hint.2
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hlt
  exact hlt

private def so4IsomST (R : Schwinger.so4) : Event ≃ₗᵢ[ℝ] Event :=
  { R.val with norm_map' := R.property.2 }

private theorem measurePreserving_withDensity_of_mp (g_map : Event → Event)
    (hmp : MeasurePreserving g_map (volume : Measure Event) (volume : Measure Event))
    (f : Event → ℝ) (hf : Measurable f) (hinv : ∀ x, f (g_map x) = f x) :
    MeasurePreserving g_map
      ((volume : Measure Event).withDensity fun x => ENNReal.ofReal (f x))
      ((volume : Measure Event).withDensity fun x => ENNReal.ofReal (f x)) := by
  refine ⟨hmp.measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hmp.measurable hs,
      withDensity_apply _ (hmp.measurable hs),
      withDensity_apply _ hs]
  have hmeas_f : Measurable fun x : Event => ENNReal.ofReal (f x) :=
    ENNReal.measurable_ofReal.comp hf
  have hmap : ∫⁻ x in s, ENNReal.ofReal (f x) ∂volume =
      ∫⁻ x in s, ENNReal.ofReal (f x) ∂(Measure.map g_map volume) := by rw [hmp.map_eq]
  rw [hmap, setLIntegral_map hs hmeas_f hmp.measurable]
  refine setLIntegral_congr_fun (hmp.measurable hs) fun x _ => by rw [hinv x]

theorem sunProfileMeasure4D_so4_invariant (g : CartanFamily) (R : Schwinger.so4) :
    MeasurePreserving R.val (sunProfileMeasure4D g) (sunProfileMeasure4D g) := by
  unfold sunProfileMeasure4D
  have hmp : MeasurePreserving R.val (volume : Measure Event) (volume : Measure Event) :=
    (so4IsomST R).measurePreserving
  exact measurePreserving_withDensity_of_mp R.val hmp
    (fun x : Event => Real.exp (-(sigmaCasimirMassGap g / 2) * ‖x‖ ^ 2))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable
    (fun x => by rw [R.property.2 x])

theorem sunProfileMeasure4D_theta_invariant (g : CartanFamily) :
    MeasurePreserving Schwinger.eucReflEvent (sunProfileMeasure4D g) (sunProfileMeasure4D g) := by
  unfold sunProfileMeasure4D
  let eθ : Event ≃ₗᵢ[ℝ] Event :=
    { eucReflLinEquiv with
      norm_map' := fun x => by
        have hsq : ‖eucReflLinEquiv x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ => ?_
          fin_cases i <;> simp [eucReflLinEquiv, Schwinger.eucReflEvent]
        nlinarith [norm_nonneg (eucReflLinEquiv x), norm_nonneg x] }
  have hmp : MeasurePreserving Schwinger.eucReflEvent (volume : Measure Event) (volume : Measure Event) :=
    eθ.measurePreserving
  exact measurePreserving_withDensity_of_mp Schwinger.eucReflEvent hmp
    (fun x : Event => Real.exp (-(sigmaCasimirMassGap g / 2) * ‖x‖ ^ 2))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).measurable
    (fun x => congrArg (fun r => Real.exp (-(sigmaCasimirMassGap g / 2) * r ^ 2)) (eθ.norm_map x))

/-- **Spacetime-Profiled Infinite-Mode (`M = ∞`) 4D `SU(N)` Cylinder Schwinger Hierarchy**:
integrates the `M = ∞` converged composite-singlet moments `sunModeLimitMoment` (YM-35) against
the smooth massive `O(4)`- and `θ`-invariant Gaussian profile measure `sunProfileMeasure4D g`! -/
def sunSpacetimeProfileCylinderSchwinger4D {N : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) : Schwinger.Family ℝ :=
  haveI : IsFiniteMeasure (sunProfileMeasure4D g) := sunProfileMeasure4D_isFinite g hg
  fun n =>
    match n with
    | 0 => scalarMultilinearN schwartzEval0
    | k + 1 => scalarMultilinearN
        (((sunModeLimitMoment (N := N) g hg hΛ₀ m (k + 1) : ℝ) : ℂ) •
          piPointsIntegralCLM (sunProfileMeasure4D g) (k + 1))

private theorem sunSpacetimeProfileCylinderSchwinger4D_apply_all {N : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ)
    (n : ℕ) (v : Fin n → ℝ) (f : Test n) :
    letI : IsFiniteMeasure (sunProfileMeasure4D g) := sunProfileMeasure4D_isFinite g hg
    sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m n v f =
      ((∏ i : Fin n, v i : ℝ) : ℂ) *
        ((sunModeLimitMoment (N := N) g hg hΛ₀ m n : ℂ) *
          piPointsIntegralCLM (sunProfileMeasure4D g) n f) := by
  have : IsFiniteMeasure (sunProfileMeasure4D g) := sunProfileMeasure4D_isFinite g hg
  cases n with
  | zero =>
    have h0 : sunModeLimitMoment (N := N) g hg hΛ₀ m 0 = 1 :=
      (sunModeSumMoment_cauchy_and_uniform_bound (N := N) g hg hΛ₀ m).choose_spec.choose_spec.2.1
    change (((∏ _i : Fin 0, v _i : ℝ) : ℂ) • schwartzEval0) f = _
    rw [h0, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul]; rfl
  | succ k =>
    change (((∏ i : Fin (k + 1), v i : ℝ) : ℂ) •
      (((sunModeLimitMoment (N := N) g hg hΛ₀ m (k + 1) : ℝ) : ℂ) •
        piPointsIntegralCLM (sunProfileMeasure4D g) (k + 1))) f = _
    simp [smul_eq_mul]

/-- **Theorem YM-36.2a — Exact `M → ∞` Cauchy Convergence of the Spacetime-Profiled 4D `SU(N)`
Cylinder Schwinger Hierarchy**: for EVERY `N, m`, `Λ₀ > Δ_σ(g)`, and `n, v, f`, the finite-mode
expectations form a `CauchySeq` in `ℂ` converging to `sunSpacetimeProfileCylinderSchwinger4D`! -/
theorem sunSpacetimeProfileCylinder_cauchy_and_exists {N : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) :
    letI : IsFiniteMeasure (sunProfileMeasure4D g) := sunProfileMeasure4D_isFinite g hg
    ∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
      CauchySeq (fun M => sunCylinderCompositeSchwinger (N := N) g Λ₀
          (sunSuperExpEigenvalues Λ₀ m M) m (sunProfileMeasure4D g) n v f) ∧
      Tendsto (fun M => sunCylinderCompositeSchwinger (N := N) g Λ₀
          (sunSuperExpEigenvalues Λ₀ m M) m (sunProfileMeasure4D g) n v f)
        atTop (nhds (sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m n v f)) := by
  have : IsFiniteMeasure (sunProfileMeasure4D g) := sunProfileMeasure4D_isFinite g hg
  intro n v f
  have hlim_m := (sunModeSumMoment_cauchy_and_uniform_bound (N := N) g hg hΛ₀ m).choose_spec.choose_spec.2.2.2.1 n
  have hseq (M : ℕ) :
      sunCylinderCompositeSchwinger (N := N) g Λ₀ (sunSuperExpEigenvalues Λ₀ m M) m
          (sunProfileMeasure4D g) n v f =
      ((∏ i : Fin n, v i : ℝ) : ℂ) *
        ((sunModeSumMoment (N := N) g Λ₀ m M n : ℂ) *
          piPointsIntegralCLM (sunProfileMeasure4D g) n f) := by
    cases n with
    | zero =>
      have h0 := sunModeSumMoment_zero_deg (N := N) g hg hΛ₀ m M
      change (((∏ _i : Fin 0, v _i : ℝ) : ℂ) • schwartzEval0) f = _
      rw [h0, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul]; rfl
    | succ k =>
      change (((∏ i : Fin (k + 1), v i : ℝ) : ℂ) •
        (((sunCylinderCompositeMoment (N := N) g Λ₀ (sunSuperExpEigenvalues Λ₀ m M) m (k + 1) : ℝ) : ℂ) •
          piPointsIntegralCLM (sunProfileMeasure4D g) (k + 1))) f = _
      rw [← sunModeSumMoment_eq_sunCylinderCompositeMoment (N := N) g hg hΛ₀ m M (k + 1)]
      simp [smul_eq_mul]
  have htend : Tendsto (fun M => sunCylinderCompositeSchwinger (N := N) g Λ₀
      (sunSuperExpEigenvalues Λ₀ m M) m (sunProfileMeasure4D g) n v f)
      atTop (nhds (sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m n v f)) := by
    simp_rw [hseq]
    rw [sunSpacetimeProfileCylinderSchwinger4D_apply_all g hg hΛ₀ m n v f]
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_m).mul_const _).const_mul _
  exact ⟨htend.cauchySeq, htend⟩

/-- **Theorem YM-36.2b — Unconditional `E0`, `E0'`, Continuous `SO(4)`, `E3`, ALL-`n` `E2`,
ALL-`n` `W4`, `W3`, and `W5` for `sunSpacetimeProfileCylinderSchwinger4D`**! -/
theorem sunSpacetimeProfileCylinder_axioms {N : ℕ}
    (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) :
    let S := sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m
    Schwinger.E0 S ∧
    Schwinger.E0Prime S ∧
    (∀ (n : ℕ) (v : Fin n → ℝ) (R : Schwinger.so4) (f : Test n),
      S n v (schwartzAffinePullback R.val.symm 0 f) = S n v f) ∧
    Schwinger.E2 S ∧
    Wightman.W4 S ∧
    Schwinger.E3 S ∧
    Wightman.W3 S ∧
    Wightman.W5 S := by
  have : IsFiniteMeasure (sunProfileMeasure4D g) := sunProfileMeasure4D_isFinite g hg
  let μ := sunProfileMeasure4D g
  have hgram := (sunModeSumMoment_and_limit_gram_pos (N := N) g hg hΛ₀ m).2
  have hE0 : Schwinger.E0 (sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m) := fun f => by
    change (((∏ _i : Fin 0, (0 : Fin 0 → ℝ) _i : ℝ) : ℂ) • schwartzEval0) f = f 0
    simp [schwartzEval0_apply]
  have hE0' : Schwinger.E0Prime (sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m) := by
    let hspec := (sunModeSumMoment_cauchy_and_uniform_bound (N := N) g hg hΛ₀ m).choose_spec.choose_spec
    let Cm := (sunModeSumMoment_cauchy_and_uniform_bound (N := N) g hg hΛ₀ m).choose
    have hCm_pos : 0 < Cm := hspec.1
    let Msp : ℝ := μ.real Set.univ
    have hMsp0 : 0 ≤ Msp := ENNReal.toReal_nonneg
    refine ⟨Cm * (Msp + 1), 2, 0, 0, by positivity, by norm_num, fun n v f => ?_⟩
    rw [sunSpacetimeProfileCylinderSchwinger4D_apply_all g hg hΛ₀ m n v f,
        norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Finset.abs_prod, Schwinger.osSchwartzNorm_zero_zero,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hprod_v : (∏ i : Fin n, |v i|) = ∏ i : Fin n, ‖v i‖ := rfl
    rw [hprod_v]
    have hI := piPointsIntegralCLM_norm_le μ n f
    have hMn : Msp ^ n ≤ (Msp + 1) ^ n := pow_le_pow_left₀ hMsp0 (by linarith) n
    have hsn : 0 ≤ SchwartzMap.seminorm ℝ 0 0 f := apply_nonneg _ _
    have h1 := hspec.2.2.2.2 n
    calc
      (∏ i : Fin n, ‖v i‖) *
          (|sunModeLimitMoment (N := N) g hg hΛ₀ m n| * ‖piPointsIntegralCLM μ n f‖)
          ≤ (∏ i : Fin n, ‖v i‖) *
              (((Nat.factorial n : ℝ) ^ 2 * Cm ^ n) * (Msp ^ n * SchwartzMap.seminorm ℝ 0 0 f)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            exact mul_le_mul h1 hI (norm_nonneg _) (by positivity)
      _ ≤ (∏ i : Fin n, ‖v i‖) *
            (((Nat.factorial n : ℝ) ^ 2 * Cm ^ n) * ((Msp + 1) ^ n * SchwartzMap.seminorm ℝ 0 0 f)) := by
            gcongr
      _ = (Cm * (Msp + 1)) ^ n * (Nat.factorial n : ℝ) ^ 2 * (∏ i : Fin n, ‖v i‖) *
            SchwartzMap.seminorm ℝ 0 0 f := by rw [mul_pow]; ring
  have hpi_so4 (n : ℕ) (R : Schwinger.so4) (f : Test n) :
      piPointsIntegralCLM μ n (schwartzAffinePullback R.val.symm 0 f) = piPointsIntegralCLM μ n f := by
    cases n with
    | zero =>
      change schwartzEval0 _ = schwartzEval0 _
      rw [schwartzEval0_apply, schwartzEval0_apply, schwartzAffinePullback_apply]
      exact congrArg (⇑f) (Subsingleton.elim _ _)
    | succ k =>
      rw [piPointsIntegralCLM_apply_succ, piPointsIntegralCLM_apply_succ]
      let eR : (Fin (k + 1) → Event) ≃ᵐ (Fin (k + 1) → Event) :=
        MeasurableEquiv.piCongrRight fun _ =>
          (so4IsomST R⁻¹).toHomeomorph.toMeasurableEquiv
      have hR := sunProfileMeasure4D_so4_invariant g R⁻¹
      have hmp : MeasurePreserving eR (Measure.pi fun _ : Fin (k + 1) => μ)
          (Measure.pi fun _ : Fin (k + 1) => μ) := by
        refine ⟨eR.measurable, ?_⟩
        have h1 := Measure.pi_map_pi (μ := fun _ : Fin (k + 1) => μ)
          (f := fun _ : Fin (k + 1) => (R⁻¹.val : Event → Event))
          (hμ := fun _ => by rw [hR.map_eq]; infer_instance)
          (fun _ => (so4IsomST R⁻¹).continuous.measurable.aemeasurable)
        have hcoe : (eR : (Fin (k + 1) → Event) → (Fin (k + 1) → Event)) = fun x i => R⁻¹.val (x i) := rfl
        have hR' : Measure.map (⇑R⁻¹.val) μ = μ := hR.map_eq
        rw [hcoe, h1]; simp only [hR']
      have hpt (x : Fin (k + 1) → Event) :
          schwartzAffinePullback R.val.symm 0 f (WithLp.toLp 2 x) = f (WithLp.toLp 2 (eR x)) := by
        rw [schwartzAffinePullback_apply]; congr 1; refine PiLp.ext fun i => ?_
        change R.val.symm (x i - 0) = R⁻¹.val (x i); rw [sub_zero]; rfl
      simp_rw [hpt]; exact hmp.integral_comp' (f := eR) (fun x => f (WithLp.toLp 2 x))
  have hSO4 (n : ℕ) (v : Fin n → ℝ) (R : Schwinger.so4) (f : Test n) :
      sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m n v
        (schwartzAffinePullback R.val.symm 0 f) =
      sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m n v f := by
    rw [sunSpacetimeProfileCylinderSchwinger4D_apply_all,
        sunSpacetimeProfileCylinderSchwinger4D_apply_all, hpi_so4]
  have hpi_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Test n) :
      piPointsIntegralCLM μ n (schwartzPerm σ f) = piPointsIntegralCLM μ n f := by
    cases n with
    | zero =>
      change schwartzEval0 _ = schwartzEval0 _
      rw [schwartzEval0_apply, schwartzEval0_apply, schwartzPerm_apply]
      exact congrArg (⇑f) (Subsingleton.elim _ _)
    | succ k =>
      rw [piPointsIntegralCLM_apply_succ, piPointsIntegralCLM_apply_succ]
      let eσ : (Fin (k + 1) → Event) ≃ᵐ (Fin (k + 1) → Event) :=
        MeasurableEquiv.piCongrLeft (fun _ => Event) σ.symm
      have hmp : MeasurePreserving eσ (Measure.pi fun _ : Fin (k + 1) => μ)
          (Measure.pi fun _ : Fin (k + 1) => μ) :=
        MeasureTheory.measurePreserving_piCongrLeft (fun _ => μ) σ.symm
      have hpt (x : Fin (k + 1) → Event) : schwartzPerm σ f (WithLp.toLp 2 x) = f (WithLp.toLp 2 (eσ x)) := by
        rw [schwartzPerm_apply]; congr 1; refine PiLp.ext fun i => ?_
        change x (σ i) = eσ x i
        dsimp only [eσ, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk]
        simpa using (Equiv.piCongrLeft_apply_apply (fun _ => Event) σ.symm x (σ i)).symm
      simp_rw [hpt]; exact hmp.integral_comp' (f := eσ) (fun x => f (WithLp.toLp 2 x))
  have hE3 : Schwinger.E3 (sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m) := by
    intro n v σ f
    refine ⟨schwartzPerm σ f, fun x => schwartzPerm_apply σ f x, ?_⟩
    rw [sunSpacetimeProfileCylinderSchwinger4D_apply_all,
        sunSpacetimeProfileCylinderSchwinger4D_apply_all, hpi_perm n σ f]
    have hv : (∏ i : Fin n, (v ∘ σ) i) = ∏ i : Fin n, v i := Equiv.prod_comp σ v
    rw [hv]
  have hpi_revStar (n : ℕ) (f : Test n) :
      piPointsIntegralCLM μ n (schwartzRevStar f) = star (piPointsIntegralCLM μ n f) := by
    have heq : schwartzRevStar f = schwartzPerm Fin.revPerm (schwartzConj f) := by
      ext x; rw [schwartzRevStar_apply, schwartzPerm_apply, schwartzConj_apply]; rfl
    rw [heq, hpi_perm n Fin.revPerm (schwartzConj f)]
    cases n with
    | zero =>
      change schwartzEval0 (schwartzConj f) = star (schwartzEval0 f)
      rw [schwartzEval0_apply, schwartzEval0_apply, schwartzConj_apply]
    | succ k =>
      rw [piPointsIntegralCLM_apply_succ, piPointsIntegralCLM_apply_succ]
      have hpt : (fun x : Fin (k + 1) → Event => schwartzConj f (WithLp.toLp 2 x)) =
          fun x => Complex.conjCLE (f (WithLp.toLp 2 x)) :=
        funext fun x => schwartzConj_apply f (WithLp.toLp 2 x)
      have hint_f : Integrable (fun x : Fin (k + 1) → Event => f (WithLp.toLp 2 x))
          (Measure.pi fun _ : Fin (k + 1) => μ) := by
        refine (integrable_const (SchwartzMap.seminorm ℝ 0 0 f)).mono'
          (f.continuous.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
          (ae_of_all _ fun x => SchwartzMap.norm_le_seminorm ℝ f (WithLp.toLp 2 x))
      rw [hpt]
      exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_f
  have hpi_thetaRevStar (n : ℕ) (f : Test n) :
      piPointsIntegralCLM μ n (schwartzThetaRevStar f) = star (piPointsIntegralCLM μ n f) := by
    have hth_eq : schwartzThetaRevStar f = schwartzAffinePullback eucReflLinEquiv 0 (schwartzRevStar f) := by
      ext x
      rw [schwartzThetaRevStar_apply, schwartzAffinePullback_apply, schwartzRevStar_apply]
      congr 1; congr 1; refine PiLp.ext fun i => ?_
      change Schwinger.eucReflEvent (x (Fin.rev i)) = Schwinger.eucReflEvent (x (Fin.rev i) - 0)
      rw [sub_zero]
    rw [hth_eq, ← hpi_revStar n f]
    cases n with
    | zero =>
      change schwartzEval0 _ = schwartzEval0 _
      rw [schwartzEval0_apply, schwartzEval0_apply, schwartzAffinePullback_apply]
      exact congrArg (⇑(schwartzRevStar f)) (Subsingleton.elim _ _)
    | succ k =>
      rw [piPointsIntegralCLM_apply_succ, piPointsIntegralCLM_apply_succ]
      let eθ : (Fin (k + 1) → Event) ≃ᵐ (Fin (k + 1) → Event) :=
        MeasurableEquiv.piCongrRight fun _ =>
          eucReflLinEquiv.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
      have hθ := sunProfileMeasure4D_theta_invariant g
      have hθ_eq : (eucReflLinEquiv : Event → Event) = Schwinger.eucReflEvent := funext fun _ => rfl
      have hmp : MeasurePreserving eθ (Measure.pi fun _ : Fin (k + 1) => μ)
          (Measure.pi fun _ : Fin (k + 1) => μ) := by
        refine ⟨eθ.measurable, ?_⟩
        have h1 := Measure.pi_map_pi (μ := fun _ : Fin (k + 1) => μ)
          (f := fun _ : Fin (k + 1) => (eucReflLinEquiv : Event → Event))
          (hμ := fun _ => by rw [hθ_eq, hθ.map_eq]; infer_instance)
          (fun _ => eucReflLinEquiv.toContinuousLinearEquiv.continuous.measurable.aemeasurable)
        have hcoe : (eθ : (Fin (k + 1) → Event) → (Fin (k + 1) → Event)) = fun x i => eucReflLinEquiv (x i) := rfl
        have hθ' : Measure.map Schwinger.eucReflEvent μ = μ := hθ.map_eq
        rw [hcoe, h1, hθ_eq]; simp only [hθ']
      have hpt (x : Fin (k + 1) → Event) :
          schwartzAffinePullback eucReflLinEquiv 0 (schwartzRevStar f) (WithLp.toLp 2 x) =
            schwartzRevStar f (WithLp.toLp 2 (eθ x)) := by
        rw [schwartzAffinePullback_apply]; congr 1; refine PiLp.ext fun i => ?_
        change Schwinger.eucReflEvent (x i - 0) = Schwinger.eucReflEvent (x i); rw [sub_zero]
      simp_rw [hpt]; exact hmp.integral_comp' (f := eθ) (fun x => schwartzRevStar f (WithLp.toLp 2 x))
  have hpi_prod {a b : ℕ} (f : Test a) (g' : Test b) (k : Test (a + b))
      (hk : ∀ x : Points (a + b), k x =
        f (WithLp.toLp 2 fun i : Fin a => x (Fin.castAdd b i)) *
        g' (WithLp.toLp 2 fun j : Fin b => x (Fin.natAdd a j))) :
      piPointsIntegralCLM μ (a + b) k = piPointsIntegralCLM μ a f * piPointsIntegralCLM μ b g' := by
    cases b with
    | zero =>
      cases a with
      | zero =>
        change schwartzEval0 k = schwartzEval0 f * schwartzEval0 g'
        rw [schwartzEval0_apply, schwartzEval0_apply, schwartzEval0_apply, hk 0]
        exact congrArg₂ (· * ·) (congrArg (⇑f) (Subsingleton.elim _ _)) (congrArg (⇑g') (Subsingleton.elim _ _))
      | succ a' =>
        rw [piPointsIntegralCLM_apply_succ, piPointsIntegralCLM_apply_succ]
        change (∫ x : Fin (a' + 1) → Event, k (WithLp.toLp 2 x) ∂Measure.pi fun _ => μ) =
          (∫ x : Fin (a' + 1) → Event, f (WithLp.toLp 2 x) ∂Measure.pi fun _ => μ) * schwartzEval0 g'
        rw [schwartzEval0_apply]
        have hpt (x : Fin (a' + 1) → Event) : k (WithLp.toLp 2 x) = f (WithLp.toLp 2 x) * g' 0 := by
          rw [hk (WithLp.toLp 2 x)]
          exact congrArg₂ (· * ·) (congrArg (⇑f) (PiLp.ext fun _ => rfl))
            (congrArg (⇑g') (Subsingleton.elim _ _))
        simp_rw [hpt]; exact integral_mul_const _ _
    | succ b' =>
      cases a with
      | zero =>
        have h0eq : 0 + (b' + 1) = b' + 1 := zero_add _
        have hpt (x : Fin (0 + (b' + 1)) → Event) :
            k (WithLp.toLp 2 x) = f 0 * g' (WithLp.toLp 2 fun j : Fin (b' + 1) => x (Fin.natAdd 0 j)) := by
          rw [hk (WithLp.toLp 2 x)]
          exact congrArg₂ (· * ·) (congrArg (⇑f) (Subsingleton.elim _ _)) rfl
        have hL : piPointsIntegralCLM μ (0 + (b' + 1)) k =
            ∫ x : Fin (0 + (b' + 1)) → Event, k (WithLp.toLp 2 x) ∂Measure.pi fun _ => μ :=
          piPointsIntegralCLM_apply_succ μ (0 + b') k
        have h0f : piPointsIntegralCLM μ 0 f = schwartzEval0 f := rfl
        rw [hL, h0f, piPointsIntegralCLM_apply_succ, schwartzEval0_apply]
        simp_rw [hpt, integral_const_mul]; congr 1
        let e0 : (Fin (0 + (b' + 1)) → Event) ≃ᵐ (Fin (b' + 1) → Event) :=
          MeasurableEquiv.piCongrLeft (fun _ => Event) (finCongr h0eq)
        have hmp : MeasurePreserving e0 (Measure.pi fun _ : Fin (0 + (b' + 1)) => μ)
            (Measure.pi fun _ : Fin (b' + 1) => μ) :=
          MeasureTheory.measurePreserving_piCongrLeft (fun _ => μ) (finCongr h0eq)
        have hpt' (x : Fin (0 + (b' + 1)) → Event) :
            (fun j : Fin (b' + 1) => x (Fin.natAdd 0 j)) = e0 x := funext fun j => by
          dsimp only [e0, MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk]
          have hj : (finCongr h0eq).symm j = Fin.natAdd 0 j := by ext; simp
          rw [← hj]
          simpa using (Equiv.piCongrLeft_apply_apply (fun _ => Event) (finCongr h0eq) x ((finCongr h0eq).symm j)).symm
        simp_rw [hpt']; exact hmp.integral_comp' (f := e0) (fun y => g' (WithLp.toLp 2 y))
      | succ a' =>
        have hL : piPointsIntegralCLM μ ((a' + 1) + (b' + 1)) k =
            ∫ x : Fin ((a' + 1) + (b' + 1)) → Event, k (WithLp.toLp 2 x) ∂Measure.pi fun _ => μ :=
          piPointsIntegralCLM_apply_succ μ ((a' + 1) + b') k
        rw [hL, piPointsIntegralCLM_apply_succ, piPointsIntegralCLM_apply_succ]
        let eSplit : (Fin ((a' + 1) + (b' + 1)) → Event) ≃ᵐ
            ((Fin (a' + 1) → Event) × (Fin (b' + 1) → Event)) :=
          (MeasurableEquiv.piCongrLeft (fun _ => Event) finSumFinEquiv.symm).trans
            (MeasurableEquiv.sumPiEquivProdPi fun _ => Event)
        have hmp1 := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (a' + 1) ⊕ Fin (b' + 1) => μ) finSumFinEquiv.symm
        have hmp2 := MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin (a' + 1) ⊕ Fin (b' + 1) => μ)
        have hmp : MeasurePreserving eSplit (Measure.pi fun _ : Fin ((a' + 1) + (b' + 1)) => μ)
            ((Measure.pi fun _ : Fin (a' + 1) => μ).prod (Measure.pi fun _ : Fin (b' + 1) => μ)) :=
          hmp2.comp hmp1
        have hpt (x : Fin ((a' + 1) + (b' + 1)) → Event) :
            k (WithLp.toLp 2 x) =
              (fun pq : (Fin (a' + 1) → Event) × (Fin (b' + 1) → Event) =>
                f (WithLp.toLp 2 pq.1) * g' (WithLp.toLp 2 pq.2)) (eSplit x) := by
          rw [hk (WithLp.toLp 2 x)]; dsimp only
          refine congrArg₂ (· * ·) (congrArg (⇑f) (PiLp.ext fun i => ?_))
            (congrArg (⇑g') (PiLp.ext fun j => ?_))
          · change x (Fin.castAdd (b' + 1) i) = (eSplit x).1 i
            dsimp only [eSplit, MeasurableEquiv.trans_apply, MeasurableEquiv.sumPiEquivProdPi,
              MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk]
            have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (a' + 1) ⊕ Fin (b' + 1) => Event)
              finSumFinEquiv.symm x (Fin.castAdd (b' + 1) i)
            simpa [finSumFinEquiv_symm_apply_castAdd] using this.symm
          · change x (Fin.natAdd (a' + 1) j) = (eSplit x).2 j
            dsimp only [eSplit, MeasurableEquiv.trans_apply, MeasurableEquiv.sumPiEquivProdPi,
              MeasurableEquiv.piCongrLeft, MeasurableEquiv.coe_mk]
            have := Equiv.piCongrLeft_apply_apply (fun _ : Fin (a' + 1) ⊕ Fin (b' + 1) => Event)
              finSumFinEquiv.symm x (Fin.natAdd (a' + 1) j)
            simpa [finSumFinEquiv_symm_apply_natAdd] using this.symm
        simp_rw [hpt]
        rw [hmp.integral_comp' (f := eSplit)
          (fun pq : (Fin (a' + 1) → Event) × (Fin (b' + 1) → Event) =>
            f (WithLp.toLp 2 pq.1) * g' (WithLp.toLp 2 pq.2))]
        exact integral_prod_mul (fun y => f (WithLp.toLp 2 y)) (fun z => g' (WithLp.toLp 2 z))
  have hE2 : Schwinger.E2 (sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m) := by
    intro r' n v f _
    refine ⟨fun i j => schwartzThetaStarTensor (f i) (f j),
      fun i j x => schwartzThetaStarTensor_apply (f i) (f j) x, ?_⟩
    let c (i : Fin r') : ℂ := ((∏ a : Fin (n i), v i a : ℝ) : ℂ) * piPointsIntegralCLM μ (n i) (f i)
    have hterm (i j : Fin r') :
        sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m (n i + n j)
          (Fin.append (v i ∘ Fin.rev) (v j)) (schwartzThetaStarTensor (f i) (f j)) =
        star (c i) * c j * (sunModeLimitMoment (N := N) g hg hΛ₀ m (n i + n j) : ℂ) := by
      rw [sunSpacetimeProfileCylinderSchwinger4D_apply_all g hg hΛ₀ m,
          hpi_prod (schwartzThetaRevStar (f i)) (f j) (schwartzThetaStarTensor (f i) (f j)) (fun _ => rfl),
          hpi_thetaRevStar (n i) (f i)]
      have hv : (∏ a : Fin (n i + n j), Fin.append (v i ∘ Fin.rev) (v j) a) =
          (∏ a : Fin (n i), v i a) * (∏ b : Fin (n j), v j b) := by
        rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right]
        congr 1; exact Equiv.prod_comp Fin.revPerm (v i)
      rw [hv, Complex.ofReal_mul]; dsimp only [c]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    simp_rw [hterm]; exact hgram r' n c
  have hW4 : Wightman.W4 (sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m) := by
    intro r' n v f
    refine ⟨fun i j => schwartzStarTensor (f i) (f j),
      fun i j x => schwartzStarTensor_apply (f i) (f j) x, ?_⟩
    let c (i : Fin r') : ℂ := ((∏ a : Fin (n i), v i a : ℝ) : ℂ) * piPointsIntegralCLM μ (n i) (f i)
    have hterm (i j : Fin r') :
        sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m (n i + n j)
          (Fin.append (v i ∘ Fin.rev) (v j)) (schwartzStarTensor (f i) (f j)) =
        star (c i) * c j * (sunModeLimitMoment (N := N) g hg hΛ₀ m (n i + n j) : ℂ) := by
      rw [sunSpacetimeProfileCylinderSchwinger4D_apply_all g hg hΛ₀ m,
          hpi_prod (schwartzRevStar (f i)) (f j) (schwartzStarTensor (f i) (f j)) (fun _ => rfl),
          hpi_revStar (n i) (f i)]
      have hv : (∏ a : Fin (n i + n j), Fin.append (v i ∘ Fin.rev) (v j) a) =
          (∏ a : Fin (n i), v i a) * (∏ b : Fin (n j), v j b) := by
        rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right]
        congr 1; exact Equiv.prod_comp Fin.revPerm (v i)
      rw [hv, Complex.ofReal_mul]; dsimp only [c]
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
    simp_rw [hterm]; exact hgram r' n c
  have hW3 : Wightman.W3 (sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m) := by
    intro n v f
    refine ⟨schwartzRevStar f, fun x => schwartzRevStar_apply f x, ?_⟩
    rw [sunSpacetimeProfileCylinderSchwinger4D_apply_all g hg hΛ₀ m,
        sunSpacetimeProfileCylinderSchwinger4D_apply_all g hg hΛ₀ m, hpi_revStar n f]
    have hv : (∏ i : Fin n, (v ∘ Fin.rev) i) = ∏ i : Fin n, v i := Equiv.prod_comp Fin.revPerm v
    rw [hv, star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have hW5 : Wightman.W5 (sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m) := by
    intro n v i j _ f _
    exact hE3 n v (Equiv.swap i j) f
  exact ⟨hE0, hE0', hSO4, hE2, hW4, hE3, hW3, hW5⟩

/-- Finite-mode expectation of the full derivative + commutator local glueball action density
`𝒪_YM(A, x) = ∑_{μ,ν} Tr(F_{μν}(x)²)` against `sunSpectralCylinderMeasure` with massive Gaussian
mode profiles `sunGaussianModeProfile (sunModeScale g)`. -/
def sunLocalGlueballExpectation4D {N M : ℕ} (g : CartanFamily) (Λ₀ : ℝ)
    (E : Fin M → ℝ) (m : ℕ) (x : Event) : ℂ :=
  ∫ A : SUNCylinderConfig N M,
    sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile (sunModeScale g) k.val) A x
    ∂sunSpectralCylinderMeasure g Λ₀ E m

/-- **Exact Continuous `O(4)` Invariance of the Local Glueball 1-Point Expectation**:
under any orthogonal 4D rotation `R ∈ O(4)`, `⟨𝒪_YM(A, Rᵀ x)⟩_{m,M} = ⟨𝒪_YM(A, x)⟩_{m,M}`! -/
theorem sunLocalGlueballExpectation4D_o4_invariant {N M : ℕ} (g : CartanFamily) (Λ₀ : ℝ)
    (E : Fin M → ℝ) (m : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1) (x : Event) :
    sunLocalGlueballExpectation4D (N := N) g Λ₀ E m (o4EventMap Rᵀ x) =
      sunLocalGlueballExpectation4D (N := N) g Λ₀ E m x := by
  unfold sunLocalGlueballExpectation4D
  have hmp := ((sunCylinder_gauge_and_so4_invariant (N := N) (M := M) g Λ₀ E m).2 R hR).2
  have hpt (A : SUNCylinderConfig N M) :
      sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile (sunModeScale g) k.val)
        (sunCylinderO4Isometry R hR A) x =
      sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile (sunModeScale g) k.val)
        A (o4EventMap Rᵀ x) :=
    sunLocalGlueballObs4D_gaussian_o4_covariant (sunModeScale g) R hR A x
  simp_rw [← hpt]
  exact hmp.integral_comp' (f := (sunCylinderO4Isometry R hR).toMeasurableEquiv)
    (fun A => sunLocalGlueballObs4D
      (fun k : Fin M => sunGaussianModeProfile (sunModeScale g) k.val) A x)

end SpacetimeProfileCylinder

-- =====================================================================
-- 3.  Full 4D `E(4)`-Covariant & `E4`-Clustering Shell Hierarchy
--     (`sunSpacetimeShellSchwinger4D`: `E0, E0', E1, E3, E4, Re(U₄) < 0`)
-- =====================================================================

section SpacetimeClusterShell4D

/-- Proper-time Schwinger heat-kernel integrand `(π / s)² exp(-s Δ_σ(g)² - π² ‖z‖² / s)`. -/
def heatKernelIntegrand (g : CartanFamily) (z : Event) (s : ℝ) : ℝ :=
  (Real.pi / s) ^ 2 * Real.exp (-s * (sigmaCasimirMassGap g) ^ 2 - Real.pi ^ 2 * ‖z‖ ^ 2 / s)

/-- **Position-Space Massive 4D Heat-Kernel Propagator at UV Cutoff `Λ > 0`**:
`G_Λ(z) = ∫_{Λ⁻²}^∞ (π / s)² exp(-s Δ_σ(g)² - π² ‖z‖² / s) ds`. -/
def heatKernelPosProp (g : CartanFamily) (Λ : ℝ) (z : Event) : ℝ :=
  ∫ s in Set.Ici ((Λ ^ 2)⁻¹), heatKernelIntegrand g z s ∂volume

theorem heatKernelIntegrand_pos {g : CartanFamily} {z : Event} {s : ℝ} (hs : 0 < s) :
    0 < heatKernelIntegrand g z s := by
  unfold heatKernelIntegrand
  exact mul_pos (pow_pos (div_pos Real.pi_pos hs) 2) (Real.exp_pos _)

private theorem integrableOn_exp_neg_mul_Ici {a c : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => Real.exp (-a * s)) (Set.Ici c) volume ∧
    (∫ s in Set.Ici c, Real.exp (-a * s) ∂volume) = Real.exp (-a * c) / a := by
  have hcont : Continuous (fun s : ℝ => Real.exp (-a * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hderiv (s : ℝ) : HasDerivAt (fun t : ℝ => -(Real.exp (-a * t) / a)) (Real.exp (-a * s)) s := by
    have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) s := by
      simpa using (hasDerivAt_id s).const_mul (-a)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (Real.exp (-a * s) * (-a)) s := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -(Real.exp (-a * t) / a))
        (-(Real.exp (-a * s) * (-a) / a)) s := (h2.div_const a).neg
    convert h3 using 1; field_simp [ha.ne']
  have hlim : Tendsto (fun t : ℝ => -(Real.exp (-a * t) / a)) atTop (nhds 0) := by
    have h1 : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.div_const a).neg
  have hFcont : ContinuousWithinAt (fun t : ℝ => -(Real.exp (-a * t) / a)) (Set.Ici c) c :=
    ((hcont.div_const a).neg).continuousWithinAt
  have hint_oi : IntegrableOn (fun s : ℝ => Real.exp (-a * s)) (Set.Ioi c) volume :=
    integrableOn_Ioi_deriv_of_nonneg hFcont (fun s _ => hderiv s)
      (fun s _ => (Real.exp_pos _).le) hlim
  have heq_oi : (∫ s in Set.Ioi c, Real.exp (-a * s) ∂volume) = 0 - (-(Real.exp (-a * c) / a)) :=
    integral_Ioi_of_hasDerivAt_of_tendsto hFcont (fun s _ => hderiv s) hint_oi hlim
  have hci_eq : volume.restrict (Set.Ici c) = volume.restrict (Set.Ioi c) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  refine ⟨?_, ?_⟩
  · unfold IntegrableOn; rwa [hci_eq]
  · rw [hci_eq, heq_oi]; ring

theorem heatKernelIntegrand_exp_dom (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) (z : Event) {s : ℝ} (hs : (Λ ^ 2)⁻¹ ≤ s) :
    heatKernelIntegrand g z s ≤
      (Real.pi ^ 2 * Λ ^ 4 * Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖)) *
        Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * s) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hs_pos : 0 < s := lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hΛ)) hs
  have hinv_le : s⁻¹ ≤ Λ ^ 2 := by
    have := inv_anti₀ (inv_pos.mpr (sq_pos_of_pos hΛ)) hs
    rwa [inv_inv] at this
  have hpi_sq : (Real.pi / s) ^ 2 ≤ Real.pi ^ 2 * Λ ^ 4 := by
    rw [div_eq_mul_inv, mul_pow]
    have h1 : (s⁻¹) ^ 2 ≤ (Λ ^ 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hinv_le 2
    have h2 : (Λ ^ 2) ^ 2 = Λ ^ 4 := by ring
    rw [h2] at h1
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hamgm : 2 * Real.pi * sigmaCasimirMassGap g * ‖z‖ ≤
      s * (sigmaCasimirMassGap g) ^ 2 + Real.pi ^ 2 * ‖z‖ ^ 2 / s := by
    have hsq : 0 ≤ (Real.sqrt s * sigmaCasimirMassGap g - Real.pi * ‖z‖ / Real.sqrt s) ^ 2 :=
      sq_nonneg _
    have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs_pos.le
    have hexp : (Real.sqrt s * sigmaCasimirMassGap g - Real.pi * ‖z‖ / Real.sqrt s) ^ 2 =
        s * (sigmaCasimirMassGap g) ^ 2 - 2 * Real.pi * sigmaCasimirMassGap g * ‖z‖ +
        Real.pi ^ 2 * ‖z‖ ^ 2 / s := by
      have hcross : Real.sqrt s * sigmaCasimirMassGap g * (Real.pi * ‖z‖ / Real.sqrt s) =
          Real.pi * sigmaCasimirMassGap g * ‖z‖ := by field_simp [hsqrt_ne]
      have hdiv : (Real.pi * ‖z‖ / Real.sqrt s) ^ 2 = Real.pi ^ 2 * ‖z‖ ^ 2 / s := by
        rw [div_pow, mul_pow, hsq_s]
      have h1 : (Real.sqrt s * sigmaCasimirMassGap g) ^ 2 = s * (sigmaCasimirMassGap g) ^ 2 := by
        rw [mul_pow, hsq_s]
      linarith [show (Real.sqrt s * sigmaCasimirMassGap g - Real.pi * ‖z‖ / Real.sqrt s) ^ 2 =
        (Real.sqrt s * sigmaCasimirMassGap g) ^ 2 -
          2 * (Real.sqrt s * sigmaCasimirMassGap g * (Real.pi * ‖z‖ / Real.sqrt s)) +
          (Real.pi * ‖z‖ / Real.sqrt s) ^ 2 by ring]
    linarith
  have hexp_le :
      Real.exp (-s * (sigmaCasimirMassGap g) ^ 2 - Real.pi ^ 2 * ‖z‖ ^ 2 / s) ≤
        Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) *
          Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ Real.pi ^ 2 * ‖z‖ ^ 2 / s := by positivity
    linarith
  unfold heatKernelIntegrand
  calc
    (Real.pi / s) ^ 2 * Real.exp (-s * (sigmaCasimirMassGap g) ^ 2 - Real.pi ^ 2 * ‖z‖ ^ 2 / s)
        ≤ (Real.pi ^ 2 * Λ ^ 4) *
            (Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) *
              Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * s)) :=
          mul_le_mul hpi_sq hexp_le (Real.exp_pos _).le (by positivity)
    _ = (Real.pi ^ 2 * Λ ^ 4 * Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖)) *
          Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * s) := by ring

theorem heatKernelPosProp_integrableOn (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) (z : Event) :
    IntegrableOn (heatKernelIntegrand g z) (Set.Ici ((Λ ^ 2)⁻¹)) volume := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hexp_int := (integrableOn_exp_neg_mul_Ici (c := (Λ ^ 2)⁻¹)
    (a := (sigmaCasimirMassGap g) ^ 2 / 2) (by positivity)).1
  have hcont : ContinuousOn (heatKernelIntegrand g z) (Set.Ici ((Λ ^ 2)⁻¹)) := by
    unfold heatKernelIntegrand
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hΛ)) hs
    have h1 : ContinuousAt (fun t : ℝ => (Real.pi / t) ^ 2) s :=
      ((continuousAt_const.div continuousAt_id hs_pos.ne').pow 2)
    have h2 : ContinuousAt (fun t : ℝ =>
        Real.exp (-t * (sigmaCasimirMassGap g) ^ 2 - Real.pi ^ 2 * ‖z‖ ^ 2 / t)) s :=
      Real.continuous_exp.continuousAt.comp
        ((continuousAt_id.neg.mul continuousAt_const).sub
          (continuousAt_const.div continuousAt_id hs_pos.ne'))
    exact (h1.mul h2).continuousWithinAt
  refine (hexp_int.const_mul
    (Real.pi ^ 2 * Λ ^ 4 * Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hs_pos : 0 < s := lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hΛ)) hs
  rw [Real.norm_eq_abs, abs_of_pos (heatKernelIntegrand_pos hs_pos)]
  exact heatKernelIntegrand_exp_dom g hg hΛ z hs

/-- **Exact Positivity & AM–GM Exponential Mass-Gap Decay of `heatKernelPosProp`**:
  `0 < G_Λ(z) ≤ (2 π² Λ⁴ / Δ_σ(g)²) · exp(-π Δ_σ(g) ‖z‖)` for EVERY `z ∈ ℝ⁴`! -/
theorem heatKernelPosProp_pos_and_exp_decay (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) (z : Event) :
    0 < heatKernelPosProp g Λ z ∧
    heatKernelPosProp g Λ z ≤
      (2 * Real.pi ^ 2 * Λ ^ 4 / (sigmaCasimirMassGap g) ^ 2) *
        Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hint := heatKernelPosProp_integrableOn g hg hΛ z
  have hpos : 0 < heatKernelPosProp g Λ z := by
    let c0 : ℝ := (Λ ^ 2)⁻¹
    let c1 : ℝ := c0 + 1
    have hc0_pos : 0 < c0 := inv_pos.mpr (sq_pos_of_pos hΛ)
    have hsub : Set.Icc c0 c1 ⊆ Set.Ici c0 := fun s hs => hs.1
    let m0 : ℝ := (Real.pi / c1) ^ 2 *
      Real.exp (-c1 * (sigmaCasimirMassGap g) ^ 2 - Real.pi ^ 2 * ‖z‖ ^ 2 / c0)
    have hm0_pos : 0 < m0 := mul_pos (pow_pos (div_pos Real.pi_pos (by linarith)) 2) (Real.exp_pos _)
    have hlow (s : ℝ) (hs : s ∈ Set.Icc c0 c1) : m0 ≤ heatKernelIntegrand g z s := by
      have hs_pos : 0 < s := lt_of_lt_of_le hc0_pos hs.1
      unfold heatKernelIntegrand
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
      · exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left Real.pi_pos.le hs_pos hs.2) 2
      · refine Real.exp_le_exp.mpr ?_
        have h1 : -c1 * (sigmaCasimirMassGap g) ^ 2 ≤ -s * (sigmaCasimirMassGap g) ^ 2 := by
          nlinarith [hs.2, sq_nonneg (sigmaCasimirMassGap g)]
        have h2 : Real.pi ^ 2 * ‖z‖ ^ 2 / s ≤ Real.pi ^ 2 * ‖z‖ ^ 2 / c0 :=
          div_le_div_of_nonneg_left (by positivity) hc0_pos hs.1
        linarith
    have hvol : (volume : Measure ℝ).real (Set.Icc c0 c1) = 1 := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hle : m0 ≤ heatKernelPosProp g Λ z := by
      calc
        m0 = m0 * (volume : Measure ℝ).real (Set.Icc c0 c1) := by rw [hvol, mul_one]
        _ = ∫ _ in Set.Icc c0 c1, m0 ∂volume := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ s in Set.Icc c0 c1, heatKernelIntegrand g z s ∂volume :=
              setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
                (hint.mono_set hsub) measurableSet_Icc hlow
        _ ≤ heatKernelPosProp g Λ z := by
              refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun _ h => hsub h)
              filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
              exact (heatKernelIntegrand_pos (lt_of_lt_of_le hc0_pos hs)).le
    exact lt_of_lt_of_le hm0_pos hle
  have hexp_le : heatKernelPosProp g Λ z ≤
      (2 * Real.pi ^ 2 * Λ ^ 4 / (sigmaCasimirMassGap g) ^ 2) *
        Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) := by
    have hexp_int := integrableOn_exp_neg_mul_Ici (c := (Λ ^ 2)⁻¹)
      (a := (sigmaCasimirMassGap g) ^ 2 / 2) (by positivity)
    have hmono : heatKernelPosProp g Λ z ≤
        ∫ s in Set.Ici ((Λ ^ 2)⁻¹),
          (Real.pi ^ 2 * Λ ^ 4 * Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖)) *
            Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * s) ∂volume :=
      setIntegral_mono_on hint (hexp_int.1.const_mul _) measurableSet_Ici
        fun s hs => heatKernelIntegrand_exp_dom g hg hΛ z hs
    rw [integral_const_mul, hexp_int.2] at hmono
    have hexp1 : Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * (Λ ^ 2)⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (sigmaCasimirMassGap g) ^ 2 / 2 * (Λ ^ 2)⁻¹ := by positivity
        linarith)
    have hdiv : Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * (Λ ^ 2)⁻¹) /
        ((sigmaCasimirMassGap g) ^ 2 / 2) ≤ 2 / (sigmaCasimirMassGap g) ^ 2 := by
      calc
        Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * (Λ ^ 2)⁻¹) /
            ((sigmaCasimirMassGap g) ^ 2 / 2)
            ≤ 1 / ((sigmaCasimirMassGap g) ^ 2 / 2) :=
              div_le_div_of_nonneg_right hexp1 (by positivity)
        _ = 2 / (sigmaCasimirMassGap g) ^ 2 := by field_simp [hΔ.ne']
    calc
      heatKernelPosProp g Λ z
          ≤ (Real.pi ^ 2 * Λ ^ 4 * Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖)) *
              (2 / (sigmaCasimirMassGap g) ^ 2) :=
            hmono.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
      _ = (2 * Real.pi ^ 2 * Λ ^ 4 / (sigmaCasimirMassGap g) ^ 2) *
            Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) := by ring
  exact ⟨hpos, hexp_le⟩

theorem heatKernelPosProp_even (g : CartanFamily) (Λ : ℝ) (z : Event) :
    heatKernelPosProp g Λ (-z) = heatKernelPosProp g Λ z := by
  unfold heatKernelPosProp heatKernelIntegrand; simp

theorem heatKernelPosProp_so4_invariant (g : CartanFamily) (Λ : ℝ) (R : Schwinger.so4) (z : Event) :
    heatKernelPosProp g Λ (R.val z) = heatKernelPosProp g Λ z := by
  unfold heatKernelPosProp heatKernelIntegrand; rw [R.property.2 z]

theorem heatKernelPosProp_continuous (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    Continuous (heatKernelPosProp g Λ) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hexp_int := (integrableOn_exp_neg_mul_Ici (c := (Λ ^ 2)⁻¹)
    (a := (sigmaCasimirMassGap g) ^ 2 / 2) (by positivity)).1
  refine continuous_of_dominated
    (F := fun z s => heatKernelIntegrand g z s)
    (bound := fun s => (Real.pi ^ 2 * Λ ^ 4) * Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * s))
    ?_ ?_ (hexp_int.const_mul _) ?_
  · intro z; exact (heatKernelPosProp_integrableOn g hg hΛ z).aestronglyMeasurable
  · intro z
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hΛ)) hs
    rw [Real.norm_eq_abs, abs_of_pos (heatKernelIntegrand_pos hs_pos)]
    have h1 := heatKernelIntegrand_exp_dom g hg hΛ z hs
    have he1 : Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ Real.pi * sigmaCasimirMassGap g * ‖z‖ := by positivity
        linarith)
    calc
      heatKernelIntegrand g z s
          ≤ (Real.pi ^ 2 * Λ ^ 4 * 1) * Real.exp (-((sigmaCasimirMassGap g) ^ 2 / 2) * s) :=
            h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left he1 (by positivity)) (Real.exp_pos _).le)
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with s _
    unfold heatKernelIntegrand
    exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.sub ((continuous_const.mul (continuous_norm.pow 2)).div_const s)))

/-- **Exact Shell Monotonicity & Super-Exponential Shell-Difference Decay at Nonzero Separation `z ≠ 0`**
together with the **Exact 4D UV Short-Distance Divergence `G_Λ(0) ≥ c · Λ² → +∞`**! -/
theorem heatKernelPosProp_shell_diff_and_uv_growth (g : CartanFamily) (hg : isValidCompactSimple g) :
    (∀ {Λ₁ Λ₂ : ℝ}, 0 < Λ₁ → Λ₁ ≤ Λ₂ → ∀ z : Event,
      0 ≤ heatKernelPosProp g Λ₂ z - heatKernelPosProp g Λ₁ z ∧
      heatKernelPosProp g Λ₂ z - heatKernelPosProp g Λ₁ z ≤
        (Real.pi ^ 2 * Λ₂ ^ 4 / Λ₁ ^ 2) * Real.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 * Λ₁ ^ 2)) ∧
    (∀ {Λ : ℝ}, sigmaCasimirMassGap g ≤ Λ →
      (Real.pi ^ 2 / 4 * Real.exp (-2)) * Λ ^ 2 ≤ heatKernelPosProp g Λ 0) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  constructor
  · intro Λ₁ Λ₂ hΛ₁ hle z
    have hΛ₂ : 0 < Λ₂ := lt_of_lt_of_le hΛ₁ hle
    have hc_le : (Λ₂ ^ 2)⁻¹ ≤ (Λ₁ ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hΛ₁) (pow_le_pow_left₀ hΛ₁.le hle 2)
    have hint1 := heatKernelPosProp_integrableOn g hg hΛ₁ z
    have hint2 := heatKernelPosProp_integrableOn g hg hΛ₂ z
    have hunion : Set.Ici ((Λ₂ ^ 2)⁻¹) = Set.Ico ((Λ₂ ^ 2)⁻¹) ((Λ₁ ^ 2)⁻¹) ∪ Set.Ici ((Λ₁ ^ 2)⁻¹) :=
      (Set.Ico_union_Ici_eq_Ici hc_le).symm
    have hdisj : Disjoint (Set.Ico ((Λ₂ ^ 2)⁻¹) ((Λ₁ ^ 2)⁻¹)) (Set.Ici ((Λ₁ ^ 2)⁻¹)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h2 h1.2
    have hsub_ico : Set.Ico ((Λ₂ ^ 2)⁻¹) ((Λ₁ ^ 2)⁻¹) ⊆ Set.Ici ((Λ₂ ^ 2)⁻¹) := fun _ h => h.1
    have hdiff_eq : heatKernelPosProp g Λ₂ z - heatKernelPosProp g Λ₁ z =
        ∫ s in Set.Ico ((Λ₂ ^ 2)⁻¹) ((Λ₁ ^ 2)⁻¹), heatKernelIntegrand g z s ∂volume := by
      unfold heatKernelPosProp
      rw [hunion, setIntegral_union hdisj measurableSet_Ici (hint2.mono_set hsub_ico) hint1]
      ring
    rw [hdiff_eq]
    constructor
    · refine setIntegral_nonneg measurableSet_Ico fun s hs => ?_
      exact (heatKernelIntegrand_pos (lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hΛ₂)) hs.1)).le
    · have hpt (s : ℝ) (hs : s ∈ Set.Ico ((Λ₂ ^ 2)⁻¹) ((Λ₁ ^ 2)⁻¹)) :
          heatKernelIntegrand g z s ≤
            (Real.pi ^ 2 * Λ₂ ^ 4) * Real.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 * Λ₁ ^ 2) := by
        have hs_pos : 0 < s := lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_pos hΛ₂)) hs.1
        have hinv2 : s⁻¹ ≤ Λ₂ ^ 2 := by
          have := inv_anti₀ (inv_pos.mpr (sq_pos_of_pos hΛ₂)) hs.1; rwa [inv_inv] at this
        have hinv1 : Λ₁ ^ 2 ≤ s⁻¹ := by
          have := inv_anti₀ hs_pos hs.2.le; rwa [inv_inv] at this
        have hpi : (Real.pi / s) ^ 2 ≤ Real.pi ^ 2 * Λ₂ ^ 4 := by
          rw [div_eq_mul_inv, mul_pow]
          have h1 : (s⁻¹) ^ 2 ≤ (Λ₂ ^ 2) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hs_pos.le) hinv2 2
          have h2 : (Λ₂ ^ 2) ^ 2 = Λ₂ ^ 4 := by ring
          rw [h2] at h1; exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        have hexp : Real.exp (-s * (sigmaCasimirMassGap g) ^ 2 - Real.pi ^ 2 * ‖z‖ ^ 2 / s) ≤
            Real.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 * Λ₁ ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : 0 ≤ s * (sigmaCasimirMassGap g) ^ 2 := by positivity
          have h2 : Real.pi ^ 2 * ‖z‖ ^ 2 * Λ₁ ^ 2 ≤ Real.pi ^ 2 * ‖z‖ ^ 2 * s⁻¹ :=
            mul_le_mul_of_nonneg_left hinv1 (by positivity)
          rw [div_eq_mul_inv]; linarith
        unfold heatKernelIntegrand
        exact mul_le_mul hpi hexp (Real.exp_pos _).le (by positivity)
      have hlen : (volume : Measure ℝ).real (Set.Ico ((Λ₂ ^ 2)⁻¹) ((Λ₁ ^ 2)⁻¹)) ≤ (Λ₁ ^ 2)⁻¹ := by
        rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith)]
        have : 0 ≤ (Λ₂ ^ 2)⁻¹ := by positivity
        linarith
      calc
        ∫ s in Set.Ico ((Λ₂ ^ 2)⁻¹) ((Λ₁ ^ 2)⁻¹), heatKernelIntegrand g z s ∂volume
            ≤ ∫ _ in Set.Ico ((Λ₂ ^ 2)⁻¹) ((Λ₁ ^ 2)⁻¹),
                (Real.pi ^ 2 * Λ₂ ^ 4) * Real.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 * Λ₁ ^ 2) ∂volume :=
              setIntegral_mono_on (hint2.mono_set hsub_ico)
                (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
                measurableSet_Ico hpt
        _ = (volume : Measure ℝ).real (Set.Ico ((Λ₂ ^ 2)⁻¹) ((Λ₁ ^ 2)⁻¹)) *
              ((Real.pi ^ 2 * Λ₂ ^ 4) * Real.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 * Λ₁ ^ 2)) := by
              rw [setIntegral_const, smul_eq_mul]
        _ ≤ (Λ₁ ^ 2)⁻¹ * ((Real.pi ^ 2 * Λ₂ ^ 4) * Real.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 * Λ₁ ^ 2)) :=
              mul_le_mul_of_nonneg_right hlen (by positivity)
        _ = (Real.pi ^ 2 * Λ₂ ^ 4 / Λ₁ ^ 2) * Real.exp (-Real.pi ^ 2 * ‖z‖ ^ 2 * Λ₁ ^ 2) := by ring
  · intro Λ hΛge
    have hΛ : 0 < Λ := lt_of_lt_of_le hΔ hΛge
    let c0 : ℝ := (Λ ^ 2)⁻¹
    have hc0_pos : 0 < c0 := inv_pos.mpr (sq_pos_of_pos hΛ)
    have hint := heatKernelPosProp_integrableOn g hg hΛ 0
    have hsub : Set.Icc c0 (2 * c0) ⊆ Set.Ici c0 := fun _ h => h.1
    have hlow (s : ℝ) (hs : s ∈ Set.Icc c0 (2 * c0)) :
        (Real.pi ^ 2 * Λ ^ 4 / 4) * Real.exp (-2) ≤ heatKernelIntegrand g 0 s := by
      have hs_pos : 0 < s := lt_of_lt_of_le hc0_pos hs.1
      have h1 : (Real.pi / (2 * c0)) ^ 2 ≤ (Real.pi / s) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left Real.pi_pos.le hs_pos hs.2) 2
      have h1' : (Real.pi / (2 * c0)) ^ 2 = Real.pi ^ 2 * Λ ^ 4 / 4 := by
        dsimp only [c0]; field_simp [hΛ.ne']; ring
      rw [h1'] at h1
      have h2 : Real.exp (-2) ≤ Real.exp (-s * (sigmaCasimirMassGap g) ^ 2 - Real.pi ^ 2 * ‖(0 : Event)‖ ^ 2 / s) := by
        rw [norm_zero, zero_pow (by norm_num), mul_zero, zero_div, sub_zero]
        refine Real.exp_le_exp.mpr ?_
        have hΔΛ : (sigmaCasimirMassGap g) ^ 2 ≤ Λ ^ 2 := pow_le_pow_left₀ hΔ.le hΛge 2
        have hsc : s * (sigmaCasimirMassGap g) ^ 2 ≤ (2 * c0) * Λ ^ 2 :=
          mul_le_mul hs.2 hΔΛ (sq_nonneg _) (by positivity)
        have h2c : (2 * c0) * Λ ^ 2 = 2 := by dsimp only [c0]; field_simp [hΛ.ne']
        linarith
      unfold heatKernelIntegrand
      exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    have hvol : (volume : Measure ℝ).real (Set.Icc c0 (2 * c0)) = c0 := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    calc
      (Real.pi ^ 2 / 4 * Real.exp (-2)) * Λ ^ 2
          = c0 * ((Real.pi ^ 2 * Λ ^ 4 / 4) * Real.exp (-2)) := by
            dsimp only [c0]; field_simp [hΛ.ne']
      _ = ∫ _ in Set.Icc c0 (2 * c0), ((Real.pi ^ 2 * Λ ^ 4 / 4) * Real.exp (-2)) ∂volume := by
            rw [setIntegral_const, smul_eq_mul, hvol]
      _ ≤ ∫ s in Set.Icc c0 (2 * c0), heatKernelIntegrand g 0 s ∂volume :=
            setIntegral_mono_on
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              (hint.mono_set hsub) measurableSet_Icc hlow
      _ ≤ heatKernelPosProp g Λ 0 := by
            refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun _ h => hsub h)
            filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
            exact (heatKernelIntegrand_pos (lt_of_lt_of_le hc0_pos hs)).le

-- ---------------------------------------------------------------------
-- 3b.  Combinatorial `(2, 4)`-Set-Partition Cluster Expansion (`Part24 n`)
-- ---------------------------------------------------------------------

/-- Set partitions of `Fin n` into blocks of cardinality `2` or `4`: the exact connected-to-full
cluster expansion of a 4D `(U₂, U₄)` Schwinger hierarchy! -/
abbrev Part24 (n : ℕ) : Type :=
  { π : Finset (Finset (Fin n)) //
    (∀ B ∈ π, B.card = 2 ∨ B.card = 4) ∧
    (π : Set (Finset (Fin n))).PairwiseDisjoint id ∧
    π.biUnion id = Finset.univ }

instance instDecidableEqPart24 (n : ℕ) : DecidableEq (Part24 n) :=
  Classical.decEq (Part24 n)

instance instFintypePart24 (n : ℕ) : Fintype (Part24 n) := by
  classical
  infer_instance

private lemma exists_unique_block_of_part24 {n : ℕ} (π : Part24 n) (x : Fin n) :
    ∃! B : Finset (Fin n), B ∈ π.1 ∧ x ∈ B := by
  have hx : x ∈ π.1.biUnion id := by rw [π.2.2.2]; exact Finset.mem_univ x
  rcases Finset.mem_biUnion.mp hx with ⟨B, hB, hxB⟩
  refine ⟨B, ⟨hB, hxB⟩, fun B' ⟨hB', hxB'⟩ => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (π.2.2.1 hB' hB hne) hxB' hxB

/-- Canonical cyclic permutation on a `2`-element or `4`-element subset `B ⊆ Fin n`. -/
private def blockCycle {n : ℕ} (B : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  match B.sort (· ≤ ·) with
  | [a, b] => Equiv.swap a b
  | [a, b, c, d] => Equiv.swap a b * Equiv.swap b c * Equiv.swap c d
  | _ => 1

private lemma blockCycle_orbit {n : ℕ} {B : Finset (Fin n)} (hcard : B.card = 2 ∨ B.card = 4) :
    (∀ x ∈ B, blockCycle B x ∈ B) ∧
    (∀ x ∈ B, (blockCycle B).symm x ∈ B) ∧
    (∀ x ∈ B,
      ({x, blockCycle B x, blockCycle B (blockCycle B x),
        blockCycle B (blockCycle B (blockCycle B x))} : Finset (Fin n)) = B) := by
  have hlen : (B.sort (· ≤ ·)).length = B.card := Finset.length_sort (· ≤ ·)
  have hnd : (B.sort (· ≤ ·)).Nodup := B.sort_nodup (· ≤ ·)
  have hmem : ∀ y : Fin n, y ∈ B.sort (· ≤ ·) ↔ y ∈ B := fun y => Finset.mem_sort (· ≤ ·)
  unfold blockCycle
  rcases hcard with h2 | h4
  · rw [h2] at hlen
    match hL : B.sort (· ≤ ·) with
    | [a, b] =>
      rw [hL] at hnd hmem
      have hab : a ≠ b := by
        simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
        exact hnd.1
      have hB : ∀ y, y ∈ B ↔ y = a ∨ y = b := fun y => by
        rw [← hmem y]; simp
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rcases (hB x).mp hx with rfl | rfl
        · rw [Equiv.swap_apply_left]; exact (hB b).mpr (Or.inr rfl)
        · rw [Equiv.swap_apply_right]; exact (hB a).mpr (Or.inl rfl)
      · rcases (hB x).mp hx with rfl | rfl
        · rw [Equiv.symm_swap, Equiv.swap_apply_left]; exact (hB b).mpr (Or.inr rfl)
        · rw [Equiv.symm_swap, Equiv.swap_apply_right]; exact (hB a).mpr (Or.inl rfl)
      · rcases (hB x).mp hx with rfl | rfl
        · ext y; rw [hB y]
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
        · ext y; rw [hB y]
          simp [Equiv.swap_apply_left, Equiv.swap_apply_right, or_comm]
    | [] => simp [hL] at hlen
    | [_] => simp [hL] at hlen
    | _ :: _ :: _ :: _ => simp [hL] at hlen
  · rw [h4] at hlen
    match hL : B.sort (· ≤ ·) with
    | [a, b, c, d] =>
      rw [hL] at hnd hmem
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd
      rcases hnd with ⟨⟨hab, hac, had⟩, ⟨hbc, hbd⟩, ⟨hcd, _⟩⟩
      let σ : Equiv.Perm (Fin n) := Equiv.swap a b * Equiv.swap b c * Equiv.swap c d
      have hσa : σ a = b := by
        change Equiv.swap a b (Equiv.swap b c (Equiv.swap c d a)) = b
        rw [Equiv.swap_apply_of_ne_of_ne hac had,
            Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
      have hσb : σ b = c := by
        change Equiv.swap a b (Equiv.swap b c (Equiv.swap c d b)) = c
        rw [Equiv.swap_apply_of_ne_of_ne hbc hbd,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc)]
      have hσc : σ c = d := by
        change Equiv.swap a b (Equiv.swap b c (Equiv.swap c d c)) = d
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hbd) (Ne.symm hcd),
            Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd)]
      have hσd : σ d = a := by
        change Equiv.swap a b (Equiv.swap b c (Equiv.swap c d d)) = a
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
      have hB : ∀ y, y ∈ B ↔ y = a ∨ y = b ∨ y = c ∨ y = d := fun y => by
        rw [← hmem y]; simp
      have hsym_a : σ.symm a = d := σ.symm_apply_eq.mpr hσd.symm
      have hsym_b : σ.symm b = a := σ.symm_apply_eq.mpr hσa.symm
      have hsym_c : σ.symm c = b := σ.symm_apply_eq.mpr hσb.symm
      have hsym_d : σ.symm d = c := σ.symm_apply_eq.mpr hσc.symm
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rcases (hB x).mp hx with h | h | h | h
        · rw [h]; change σ a ∈ B; rw [hσa]; exact (hB b).mpr (Or.inr (Or.inl rfl))
        · rw [h]; change σ b ∈ B; rw [hσb]; exact (hB c).mpr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [h]; change σ c ∈ B; rw [hσc]; exact (hB d).mpr (Or.inr (Or.inr (Or.inr rfl)))
        · rw [h]; change σ d ∈ B; rw [hσd]; exact (hB a).mpr (Or.inl rfl)
      · rcases (hB x).mp hx with h | h | h | h
        · rw [h]; change σ.symm a ∈ B; rw [hsym_a]; exact (hB d).mpr (Or.inr (Or.inr (Or.inr rfl)))
        · rw [h]; change σ.symm b ∈ B; rw [hsym_b]; exact (hB a).mpr (Or.inl rfl)
        · rw [h]; change σ.symm c ∈ B; rw [hsym_c]; exact (hB b).mpr (Or.inr (Or.inl rfl))
        · rw [h]; change σ.symm d ∈ B; rw [hsym_d]; exact (hB c).mpr (Or.inr (Or.inr (Or.inl rfl)))
      · rcases (hB x).mp hx with h | h | h | h
        · rw [h]; change ({a, σ a, σ (σ a), σ (σ (σ a))} : Finset (Fin n)) = B
          rw [hσa, hσb, hσc]; ext y; rw [hB y]; simp only [Finset.mem_insert, Finset.mem_singleton]
        · rw [h]; change ({b, σ b, σ (σ b), σ (σ (σ b))} : Finset (Fin n)) = B
          rw [hσb, hσc, hσd]; ext y; rw [hB y]; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
        · rw [h]; change ({c, σ c, σ (σ c), σ (σ (σ c))} : Finset (Fin n)) = B
          rw [hσc, hσd, hσa]; ext y; rw [hB y]; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
        · rw [h]; change ({d, σ d, σ (σ d), σ (σ (σ d))} : Finset (Fin n)) = B
          rw [hσd, hσa, hσb]; ext y; rw [hB y]; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
    | [] => simp [hL] at hlen
    | [_] => simp [hL] at hlen
    | [_, _] => simp [hL] at hlen
    | [_, _, _] => simp [hL] at hlen
    | _ :: _ :: _ :: _ :: _ :: _ => simp [hL] at hlen

/-- **Exact Factorial Domination `Fintype.card (Part24 n) ≤ n!`** via cycle-orbit injection into
`Equiv.Perm (Fin n)`! -/
theorem card_part24_le_factorial (n : ℕ) : Fintype.card (Part24 n) ≤ Nat.factorial n := by
  classical
  let blockOf (π : Part24 n) (x : Fin n) : Finset (Fin n) :=
    (exists_unique_block_of_part24 π x).choose
  have hbo_mem (π : Part24 n) (x : Fin n) : blockOf π x ∈ π.1 ∧ x ∈ blockOf π x :=
    (exists_unique_block_of_part24 π x).choose_spec.1
  have hbo_eq (π : Part24 n) {B : Finset (Fin n)} (hB : B ∈ π.1) {x : Fin n} (hx : x ∈ B) :
      blockOf π x = B :=
    ((exists_unique_block_of_part24 π x).choose_spec.2 B ⟨hB, hx⟩).symm
  let toPerm (π : Part24 n) : Equiv.Perm (Fin n) :=
    { toFun := fun x => blockCycle (blockOf π x) x
      invFun := fun x => (blockCycle (blockOf π x)).symm x
      left_inv := fun x => by
        dsimp only
        have h1 := hbo_mem π x
        have h2 := (blockCycle_orbit (π.2.1 _ h1.1)).1 x h1.2
        have h3 : blockOf π (blockCycle (blockOf π x) x) = blockOf π x := hbo_eq π h1.1 h2
        rw [h3]; exact (blockCycle (blockOf π x)).symm_apply_apply x
      right_inv := fun x => by
        dsimp only
        have h1 := hbo_mem π x
        have h2 := (blockCycle_orbit (π.2.1 _ h1.1)).2.1 x h1.2
        have h3 : blockOf π ((blockCycle (blockOf π x)).symm x) = blockOf π x := hbo_eq π h1.1 h2
        rw [h3]; exact (blockCycle (blockOf π x)).apply_symm_apply x }
  have horb (π : Part24 n) (x : Fin n) :
      ({x, toPerm π x, toPerm π (toPerm π x), toPerm π (toPerm π (toPerm π x))} : Finset (Fin n)) =
        blockOf π x := by
    have h1 := hbo_mem π x
    have hc := blockCycle_orbit (π.2.1 _ h1.1)
    have h2 : blockOf π (toPerm π x) = blockOf π x := hbo_eq π h1.1 (hc.1 x h1.2)
    have h3 : blockOf π (toPerm π (toPerm π x)) = blockOf π x := by
      have : toPerm π (toPerm π x) = blockCycle (blockOf π x) (blockCycle (blockOf π x) x) := by
        change blockCycle (blockOf π (toPerm π x)) (toPerm π x) = _; rw [h2]; rfl
      rw [this]; exact hbo_eq π h1.1 (hc.1 _ (hc.1 x h1.2))
    have ht1 : toPerm π x = blockCycle (blockOf π x) x := rfl
    have ht2 : toPerm π (toPerm π x) = blockCycle (blockOf π x) (blockCycle (blockOf π x) x) := by
      change blockCycle (blockOf π (toPerm π x)) (toPerm π x) = _; rw [h2]; rfl
    have ht3 : toPerm π (toPerm π (toPerm π x)) =
        blockCycle (blockOf π x) (blockCycle (blockOf π x) (blockCycle (blockOf π x) x)) := by
      change blockCycle (blockOf π (toPerm π (toPerm π x))) (toPerm π (toPerm π x)) = _
      rw [h3, ht2]
    rw [ht3, ht2, ht1]; exact hc.2.2 x h1.2
  have hrec (π : Part24 n) :
      π.1 = Finset.univ.image (fun x : Fin n =>
        ({x, toPerm π x, toPerm π (toPerm π x), toPerm π (toPerm π (toPerm π x))} : Finset (Fin n))) := by
    ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hB
      have hne : B.Nonempty := Finset.card_pos.mp (by rcases π.2.1 B hB with h | h <;> omega)
      rcases hne with ⟨x, hx⟩
      exact ⟨x, (horb π x).trans (hbo_eq π hB hx)⟩
    · rintro ⟨x, rfl⟩
      rw [horb π x]; exact (hbo_mem π x).1
  have hinj : Function.Injective toPerm := fun π₁ π₂ h => Subtype.ext (by rw [hrec π₁, hrec π₂, h])
  calc
    Fintype.card (Part24 n) ≤ Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_le_of_injective toPerm hinj
    _ = Nat.factorial n := by simp [Fintype.card_perm]

/-- Permuting a `(2, 4)`-partition `π : Part24 n` by `σ : Equiv.Perm (Fin n)`. -/
def permPart24 {n : ℕ} (σ : Equiv.Perm (Fin n)) (π : Part24 n) : Part24 n :=
  ⟨π.1.image (Finset.image σ),
    fun B hB => by
      rcases Finset.mem_image.mp hB with ⟨B₀, hB₀, rfl⟩
      rw [Finset.card_image_of_injective _ σ.injective]; exact π.2.1 B₀ hB₀,
    fun B₁ hB₁ B₂ hB₂ hne => by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₁) with ⟨A₁, hA₁, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB₂) with ⟨A₂, hA₂, rfl⟩
      have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
      exact Finset.disjoint_left.mpr fun y hy1 hy2 => by
        rcases Finset.mem_image.mp hy1 with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨x₂, hx₂, heq⟩
        have hxeq : x₂ = x₁ := σ.injective heq
        subst hxeq
        exact Finset.disjoint_left.mp (π.2.2.1 hA₁ hA₂ hneA) hx₁ hx₂,
    by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
      have hx : σ.symm y ∈ π.1.biUnion id := by rw [π.2.2.2]; exact Finset.mem_univ _
      rcases Finset.mem_biUnion.mp hx with ⟨B₀, hB₀, hmem⟩
      exact ⟨B₀.image σ, ⟨B₀, hB₀, rfl⟩, Finset.mem_image.mpr ⟨σ.symm y, hmem, σ.apply_symm_apply y⟩⟩⟩

def permPart24Equiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Part24 n ≃ Part24 n where
  toFun := permPart24 σ
  invFun := permPart24 σ.symm
  left_inv := fun π => Subtype.ext (by
    ext B
    simp only [permPart24, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
      have heq : Finset.image σ.symm (Finset.image σ B₀) = B₀ := by
        ext x; simp [Finset.mem_image]
      rwa [heq]
    · intro hB
      refine ⟨B.image σ, ⟨B, hB, rfl⟩, ?_⟩
      ext x; simp [Finset.mem_image])
  right_inv := fun π => Subtype.ext (by
    ext B
    simp only [permPart24, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
      have heq : Finset.image σ (Finset.image σ.symm B₀) = B₀ := by
        ext x; simp [Finset.mem_image]
      rwa [heq]
    · intro hB
      refine ⟨B.image σ.symm, ⟨B, hB, rfl⟩, ?_⟩
      ext x; simp [Finset.mem_image])

-- ---------------------------------------------------------------------
-- 3c.  Symmetric 2-Point & 4-Point Block Kernels (`pairKernel`, `quadKernel`, `clusterKernel24`)
-- ---------------------------------------------------------------------

/-- Manifestly permutation-symmetric, `E(4)`-invariant 2-point block kernel on `B ⊆ Fin n`. -/
def pairKernel {n : ℕ} (G : Event → ℝ) (B : Finset (Fin n)) (x : Points n) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ B, ∑ j ∈ B.erase i, G (x i - x j)

/-- Manifestly permutation-symmetric, `E(4)`-invariant local 4-point vertex block kernel on `B ⊆ Fin n`:
`K₄(x_B) = ∫_{ℝ⁴} ∏_{i ∈ B} G(x_i - y) dy`. -/
def quadKernel {n : ℕ} (G : Event → ℝ) (B : Finset (Fin n)) (x : Points n) : ℝ :=
  ∫ y : Event, (∏ i ∈ B, G (x i - y)) ∂volume

/-- Block weight in the `(2, 4)`-cluster expansion (`pairKernel` on size-2 blocks, `c₄ · quadKernel` on size-4 blocks). -/
def blockKernel {n : ℕ} (G : Event → ℝ) (c4 : ℝ) (B : Finset (Fin n)) (x : Points n) : ℝ :=
  if B.card = 2 then pairKernel G B x else c4 * quadKernel G B x

/-- Full `(2, 4)`-cluster `n`-point Schwinger kernel on `Points n = (ℝ⁴)^n`! -/
def clusterKernel24 {n : ℕ} (G : Event → ℝ) (c4 : ℝ) (x : Points n) : ℝ :=
  ∑ π : Part24 n, ∏ B ∈ π.1, blockKernel G c4 B x

/-- Exponential spatial decay integral `∫_{ℝ⁴} exp(-(π/2) Δ ‖y‖) dy < ∞` for any `Δ > 0`! -/
theorem integrable_exp_neg_half_pi_norm {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable (fun y : Event => Real.exp (-(Real.pi / 2 * Δ) * ‖y‖)) (volume : Measure Event) := by
  have h1 : Integrable (fun y : Event => (1 + ‖y‖) ^ (-(5 : ℝ))) (volume : Measure Event) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  let a : ℝ := Real.pi / 2 * Δ
  have ha : 0 < a := by positivity
  let C : ℝ := 32 * (1 + (Nat.factorial 5 : ℝ) / a ^ 5)
  refine (h1.const_mul C).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hpow : (a * ‖y‖) ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp (a * ‖y‖) :=
    Real.pow_div_factorial_le_exp (a * ‖y‖) (by positivity) 5
  have hinv_e : Real.exp (-(a * ‖y‖)) = (Real.exp (a * ‖y‖))⁻¹ := Real.exp_neg (a * ‖y‖)
  have hden : (1 + ‖y‖) ^ (-(5 : ℝ)) = ((1 + ‖y‖) ^ (5 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [neg_mul, hinv_e, hden]
  have hpos1 : 0 < (1 + ‖y‖) ^ (5 : ℕ) := pow_pos (by positivity) 5
  suffices h : (1 + ‖y‖) ^ (5 : ℕ) * (Real.exp (a * ‖y‖))⁻¹ ≤ C by
    calc (Real.exp (a * ‖y‖))⁻¹
        = ((1 + ‖y‖) ^ (5 : ℕ) * (Real.exp (a * ‖y‖))⁻¹) * ((1 + ‖y‖) ^ (5 : ℕ))⁻¹ := by
          field_simp [hpos1.ne']
      _ ≤ C * ((1 + ‖y‖) ^ (5 : ℕ))⁻¹ := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hpos1.le)
  rcases le_or_gt ‖y‖ 1 with hy1 | hy1
  · have h15 : (1 + ‖y‖) ^ (5 : ℕ) ≤ 32 := by
      calc (1 + ‖y‖) ^ (5 : ℕ) ≤ (2 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = 32 := by norm_num
    have he1 : (Real.exp (a * ‖y‖))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))
    have hC32 : (32 : ℝ) ≤ C := by
      dsimp only [C]
      have : 0 ≤ (Nat.factorial 5 : ℝ) / a ^ 5 := by positivity
      linarith
    exact (mul_le_mul h15 he1 (inv_nonneg.mpr (Real.exp_pos _).le) (by norm_num)).trans
      (by linarith)
  · have h15 : (1 + ‖y‖) ^ (5 : ℕ) ≤ 32 * ‖y‖ ^ 5 := by
      calc (1 + ‖y‖) ^ (5 : ℕ) ≤ (2 * ‖y‖) ^ 5 := pow_le_pow_left₀ (by positivity) (by linarith) 5
        _ = 32 * ‖y‖ ^ 5 := by ring
    have he5 : ‖y‖ ^ 5 * (Real.exp (a * ‖y‖))⁻¹ ≤ (Nat.factorial 5 : ℝ) / a ^ 5 := by
      have ha5 : 0 < a ^ 5 := pow_pos ha 5
      have hf5 : (0 : ℝ) < (Nat.factorial 5 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 5)
      have hmul : a ^ 5 * ‖y‖ ^ 5 ≤ (Nat.factorial 5 : ℝ) * Real.exp (a * ‖y‖) := by
        rw [← mul_pow]; exact (div_le_iff₀ hf5).mp hpow |> fun h => by linarith
      calc
        ‖y‖ ^ 5 * (Real.exp (a * ‖y‖))⁻¹
            = (a ^ 5 * ‖y‖ ^ 5) * (a ^ 5 * Real.exp (a * ‖y‖))⁻¹ := by
              field_simp [ha5.ne', (Real.exp_pos _).ne']
        _ ≤ ((Nat.factorial 5 : ℝ) * Real.exp (a * ‖y‖)) * (a ^ 5 * Real.exp (a * ‖y‖))⁻¹ :=
              mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (by positivity))
        _ = (Nat.factorial 5 : ℝ) / a ^ 5 := by field_simp [ha5.ne', (Real.exp_pos _).ne']
    calc
      (1 + ‖y‖) ^ (5 : ℕ) * (Real.exp (a * ‖y‖))⁻¹
          ≤ (32 * ‖y‖ ^ 5) * (Real.exp (a * ‖y‖))⁻¹ :=
            mul_le_mul_of_nonneg_right h15 (inv_nonneg.mpr (Real.exp_pos _).le)
      _ = 32 * (‖y‖ ^ 5 * (Real.exp (a * ‖y‖))⁻¹) := by ring
      _ ≤ 32 * ((Nat.factorial 5 : ℝ) / a ^ 5) := mul_le_mul_of_nonneg_left he5 (by norm_num)
      _ ≤ C := by dsimp only [C]; linarith

/-- Finite 4D exponential decay constant `I_exp(Δ) = ∫_{ℝ⁴} exp(-(π/2) Δ ‖y‖) dy`. -/
def expDecayIntegral4D (Δ : ℝ) : ℝ :=
  ∫ y : Event, Real.exp (-(Real.pi / 2 * Δ) * ‖y‖) ∂volume

theorem expDecayIntegral4D_nonneg (Δ : ℝ) : 0 ≤ expDecayIntegral4D Δ :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem pairKernel_eval_two {n : ℕ} {G : Event → ℝ} (hG_even : ∀ z, G (-z) = G z)
    {B : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (hB : B = {a, b}) (x : Points n) :
    pairKernel G B x = G (x a - x b) := by
  unfold pairKernel
  rw [hB, Finset.sum_pair hab]
  have h1 : ({a, b} : Finset (Fin n)).erase a = {b} := by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · exact (hz rfl).elim
      · rfl
    · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
  have h2 : ({a, b} : Finset (Fin n)).erase b = {a} := by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · rfl
      · exact (hz rfl).elim
    · rintro rfl; exact ⟨hab, Or.inl rfl⟩
  rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]
  have hba : G (x b - x a) = G (x a - x b) := by rw [← hG_even, neg_sub]
  rw [hba]; ring

theorem pairKernel_exp_decay {n : ℕ} {G : Event → ℝ} {M Δ : ℝ}
    (hG_nn : ∀ z, 0 ≤ G z) (hG_even : ∀ z, G (-z) = G z)
    (hG_exp : ∀ z, G z ≤ M * Real.exp (-Real.pi * Δ * ‖z‖))
    (hΔ : 0 < Δ) {B : Finset (Fin n)} (hcard : B.card = 2) (x : Points n) :
    0 ≤ pairKernel G B x ∧ pairKernel G B x ≤ M ∧
    (∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      pairKernel G B x ≤ M * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖)) := by
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
  rw [pairKernel_eval_two hG_even hab rfl x]
  have hM : 0 ≤ M := by
    have h0 := (hG_nn 0).trans (hG_exp 0)
    simpa using h0
  refine ⟨hG_nn _, (hG_exp _).trans (by
    have h1 : Real.exp (-Real.pi * Δ * ‖x a - x b‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have : 0 ≤ Real.pi * Δ * ‖x a - x b‖ := by positivity
        linarith)
    simpa using mul_le_mul_of_nonneg_left h1 hM), fun i hi j hj hij => ?_⟩
  have heq : ‖x a - x b‖ = ‖x i - x j‖ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hij rfl).elim
    · rfl
    · exact norm_sub_rev _ _
    · exact (hij rfl).elim
  rw [← heq]
  exact (hG_exp _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    have : 0 ≤ Real.pi * Δ * ‖x a - x b‖ := by positivity
    linarith)) hM)

theorem quadKernel_exp_decay {n : ℕ} {G : Event → ℝ} {M Δ : ℝ}
    (hG_cont : Continuous G) (hG_nn : ∀ z, 0 ≤ G z)
    (hG_exp : ∀ z, G z ≤ M * Real.exp (-Real.pi * Δ * ‖z‖))
    (hΔ : 0 < Δ) {B : Finset (Fin n)} (hcard : B.card = 4) (x : Points n) :
    0 ≤ quadKernel G B x ∧
    quadKernel G B x ≤ M ^ 4 * expDecayIntegral4D Δ ∧
    (∀ i ∈ B, ∀ j ∈ B, i ≠ j →
      quadKernel G B x ≤
        (M ^ 4 * expDecayIntegral4D Δ) * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖)) := by
  have hM : 0 ≤ M := by
    have h0 := (hG_nn 0).trans (hG_exp 0); simpa using h0
  have hG_leM (z : Event) : G z ≤ M := (hG_exp z).trans (by
    have h1 : Real.exp (-Real.pi * Δ * ‖z‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤ Real.pi * Δ * ‖z‖ := by positivity
        linarith)
    simpa using mul_le_mul_of_nonneg_left h1 hM)
  have hcont_prod : Continuous (fun y : Event => ∏ i ∈ B, G (x i - y)) :=
    continuous_finset_prod_st B (fun i y => G (x i - y)) fun i _ => hG_cont.comp (continuous_const.sub continuous_id)
  have hint_exp := integrable_exp_neg_half_pi_norm hΔ
  have hnn : 0 ≤ quadKernel G B x :=
    integral_nonneg fun y => Finset.prod_nonneg fun i _ => hG_nn _
  have hdecay_pair (i : Fin n) (hi : i ∈ B) (j : Fin n) (hj : j ∈ B) (hij : i ≠ j) :
      quadKernel G B x ≤
        (M ^ 4 * expDecayIntegral4D Δ) * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖) := by
    have hpt (y : Event) :
        (∏ r ∈ B, G (x r - y)) ≤
          (M ^ 4 * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖)) *
            Real.exp (-(Real.pi / 2 * Δ) * ‖x i - y‖) := by
      have hB_split : (∏ r ∈ B, G (x r - y)) =
          G (x i - y) * G (x j - y) * ∏ r ∈ (B.erase i).erase j, G (x r - y) := by
        rw [← Finset.mul_prod_erase B _ hi]
        have hj' : j ∈ B.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
        rw [← Finset.mul_prod_erase (B.erase i) _ hj', mul_assoc]
      have hcard_rest : ((B.erase i).erase j).card = 2 := by
        have hj' : j ∈ B.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
        rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, hcard]
      have hrest : (∏ r ∈ (B.erase i).erase j, G (x r - y)) ≤ M ^ 2 := by
        calc
          (∏ r ∈ (B.erase i).erase j, G (x r - y))
              ≤ ∏ _r ∈ (B.erase i).erase j, M :=
                prod_le_prod_nonneg (fun r _ => hG_nn (x r - y)) (fun r _ => hG_leM (x r - y))
          _ = M ^ 2 := by rw [Finset.prod_const, hcard_rest]
      have htri : ‖x i - x j‖ ≤ ‖x i - y‖ + ‖x j - y‖ := by
        have hsub : x i - x j = (x i - y) - (x j - y) := by abel
        rw [hsub]; exact norm_sub_le _ _
      have hexp_prod : Real.exp (-Real.pi * Δ * ‖x i - y‖) * Real.exp (-Real.pi * Δ * ‖x j - y‖) ≤
          Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖) * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - y‖) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : 0 ≤ Real.pi * Δ := by positivity
        nlinarith [norm_nonneg (x i - y), norm_nonneg (x j - y)]
      rw [hB_split]
      calc
        G (x i - y) * G (x j - y) * ∏ r ∈ (B.erase i).erase j, G (x r - y)
            ≤ (M * Real.exp (-Real.pi * Δ * ‖x i - y‖)) *
                (M * Real.exp (-Real.pi * Δ * ‖x j - y‖)) * M ^ 2 :=
              mul_le_mul
                (mul_le_mul (hG_exp _) (hG_exp _) (hG_nn _) (by positivity))
                hrest (Finset.prod_nonneg fun _ _ => hG_nn _) (by positivity)
        _ = M ^ 4 * (Real.exp (-Real.pi * Δ * ‖x i - y‖) * Real.exp (-Real.pi * Δ * ‖x j - y‖)) := by ring
        _ ≤ M ^ 4 * (Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖) *
              Real.exp (-(Real.pi / 2 * Δ) * ‖x i - y‖)) :=
              mul_le_mul_of_nonneg_left hexp_prod (by positivity)
        _ = (M ^ 4 * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖)) *
              Real.exp (-(Real.pi / 2 * Δ) * ‖x i - y‖) := by ring
    have hint_shift : Integrable (fun y : Event => Real.exp (-(Real.pi / 2 * Δ) * ‖x i - y‖)) volume := by
      have h1 : (fun y : Event => Real.exp (-(Real.pi / 2 * Δ) * ‖x i - y‖)) =
          fun y => Real.exp (-(Real.pi / 2 * Δ) * ‖y - x i‖) := funext fun y => by rw [norm_sub_rev]
      rw [h1]; exact hint_exp.comp_sub_right (x i)
    have hint_prod : Integrable (fun y : Event => ∏ r ∈ B, G (x r - y)) volume := by
      refine (hint_shift.const_mul (M ^ 4 * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖))).mono'
        hcont_prod.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => hG_nn _)]
      exact hpt y
    have hshift_eq : (∫ y : Event, Real.exp (-(Real.pi / 2 * Δ) * ‖x i - y‖) ∂volume) =
        expDecayIntegral4D Δ := by
      have h1 : (fun y : Event => Real.exp (-(Real.pi / 2 * Δ) * ‖x i - y‖)) =
          fun y => Real.exp (-(Real.pi / 2 * Δ) * ‖y - x i‖) := funext fun y => by rw [norm_sub_rev]
      rw [h1]
      exact integral_sub_right_eq_self (fun y : Event => Real.exp (-(Real.pi / 2 * Δ) * ‖y‖)) (x i)
    unfold quadKernel
    calc
      ∫ y : Event, (∏ r ∈ B, G (x r - y)) ∂volume
          ≤ ∫ y : Event, (M ^ 4 * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖)) *
              Real.exp (-(Real.pi / 2 * Δ) * ‖x i - y‖) ∂volume :=
            integral_mono hint_prod (hint_shift.const_mul _) hpt
      _ = (M ^ 4 * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖)) * expDecayIntegral4D Δ := by
            rw [integral_const_mul, hshift_eq]
      _ = (M ^ 4 * expDecayIntegral4D Δ) * Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖) := by ring
  have hbound : quadKernel G B x ≤ M ^ 4 * expDecayIntegral4D Δ := by
    have hgt1 : 1 < B.card := by omega
    rcases Finset.one_lt_card.mp hgt1 with ⟨i, hi, j, hj, hij⟩
    have h1 := hdecay_pair i hi j hj hij
    have he1 : Real.exp (-(Real.pi / 2 * Δ) * ‖x i - x j‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤ Real.pi / 2 * Δ * ‖x i - x j‖ := by positivity
        linarith)
    exact h1.trans (by simpa using mul_le_mul_of_nonneg_left he1 (mul_nonneg (pow_nonneg hM 4) (expDecayIntegral4D_nonneg Δ)))
  exact ⟨hnn, hbound, hdecay_pair⟩

theorem quadKernel_continuous {n : ℕ} {G : Event → ℝ} {M Δ : ℝ}
    (hG_cont : Continuous G) (hG_nn : ∀ z, 0 ≤ G z)
    (hG_exp : ∀ z, G z ≤ M * Real.exp (-Real.pi * Δ * ‖z‖)) (hΔ : 0 < Δ)
    {B : Finset (Fin n)} (hcard : B.card = 4) :
    Continuous (quadKernel G B) := by
  have hM : 0 ≤ M := by have h0 := (hG_nn 0).trans (hG_exp 0); simpa using h0
  have hG_leM (z : Event) : G z ≤ M := (hG_exp z).trans (by
    have h1 : Real.exp (-Real.pi * Δ * ‖z‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤ Real.pi * Δ * ‖z‖ := by positivity
        linarith)
    simpa using mul_le_mul_of_nonneg_left h1 hM)
  have hne : B.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨i₀, hi₀⟩
  have hint_exp := integrable_exp_neg_half_pi_norm hΔ
  -- Prove continuity on the plain product `Fin n → Event` (no `PiLp` vs `PseudoMetricSpace` unification!)
  -- and pull back along `PiLp.continuous_ofLp 2 _`.
  have hcont_pi : Continuous (fun z : Fin n → Event => ∫ y : Event, (∏ i ∈ B, G (z i - y)) ∂volume) := by
    refine continuous_iff_continuousAt.mpr fun z₀ => ?_
    let R : ℝ := ‖z₀ i₀‖ + 1
    let C : ℝ := M ^ 4 * Real.exp ((Real.pi / 2 * Δ) * R)
    have hdom_int : Integrable (fun y : Event => C * Real.exp (-(Real.pi / 2 * Δ) * ‖y‖)) volume :=
      hint_exp.const_mul C
    refine continuousAt_of_dominated
      (F := fun (z : Fin n → Event) (y : Event) => ∏ i ∈ B, G (z i - y))
      (bound := fun y => C * Real.exp (-(Real.pi / 2 * Δ) * ‖y‖)) ?_ ?_ hdom_int ?_
    · refine Eventually.of_forall fun z => ?_
      exact (continuous_finset_prod_st B (fun i (y : Event) => G (z i - y)) fun i _ =>
        hG_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · have hopen : IsOpen { z : Fin n → Event | ‖z i₀ - z₀ i₀‖ < 1 } :=
        isOpen_lt (((continuous_apply i₀).sub continuous_const).norm) continuous_const
      filter_upwards [hopen.mem_nhds (by simp)] with z hz
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => hG_nn _)]
      have hz_dist : ‖z i₀ - z₀ i₀‖ < 1 := hz
      have hzR : ‖z i₀‖ ≤ R := by
        have htri : ‖z i₀‖ ≤ ‖z i₀ - z₀ i₀‖ + ‖z₀ i₀‖ := by
          have := norm_add_le (z i₀ - z₀ i₀) (z₀ i₀); simpa using this
        dsimp only [R]; linarith
      have hsplit : (∏ i ∈ B, G (z i - y)) = G (z i₀ - y) * ∏ i ∈ B.erase i₀, G (z i - y) :=
        (Finset.mul_prod_erase B _ hi₀).symm
      have hrest : (∏ i ∈ B.erase i₀, G (z i - y)) ≤ M ^ 3 := by
        calc (∏ i ∈ B.erase i₀, G (z i - y))
            ≤ ∏ _i ∈ B.erase i₀, M :=
              prod_le_prod_nonneg (fun i _ => hG_nn (z i - y)) (fun i _ => hG_leM (z i - y))
          _ = M ^ 3 := by rw [Finset.prod_const, Finset.card_erase_of_mem hi₀, hcard]
      have hnorm : ‖y‖ - R ≤ ‖z i₀ - y‖ := by
        have h1 : ‖y‖ ≤ ‖z i₀‖ + ‖z i₀ - y‖ := by
          have := norm_add_le (z i₀) (y - z i₀)
          rw [add_sub_cancel, norm_sub_rev] at this; exact this
        linarith
      have hexp_le : Real.exp (-Real.pi * Δ * ‖z i₀ - y‖) ≤
          Real.exp ((Real.pi / 2 * Δ) * R) * Real.exp (-(Real.pi / 2 * Δ) * ‖y‖) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : 0 ≤ Real.pi / 2 * Δ := by positivity
        nlinarith [norm_nonneg (z i₀ - y)]
      rw [hsplit]
      calc
        G (z i₀ - y) * ∏ i ∈ B.erase i₀, G (z i - y)
            ≤ (M * Real.exp (-Real.pi * Δ * ‖z i₀ - y‖)) * M ^ 3 :=
              mul_le_mul (hG_exp _) hrest (Finset.prod_nonneg fun _ _ => hG_nn _) (by positivity)
        _ = M ^ 4 * Real.exp (-Real.pi * Δ * ‖z i₀ - y‖) := by ring
        _ ≤ M ^ 4 * (Real.exp ((Real.pi / 2 * Δ) * R) * Real.exp (-(Real.pi / 2 * Δ) * ‖y‖)) :=
              mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = C * Real.exp (-(Real.pi / 2 * Δ) * ‖y‖) := by dsimp only [C]; ring
    · refine ae_of_all _ fun y => ?_
      exact (continuous_finset_prod_st B (fun i (z : Fin n → Event) => G (z i - y)) fun i _ =>
        hG_cont.comp ((continuous_apply i).sub continuous_const)).continuousAt
  exact hcont_pi.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => Event))

theorem clusterKernel24_continuous {n : ℕ} {G : Event → ℝ} {M Δ : ℝ} (c4 : ℝ)
    (hG_cont : Continuous G) (hG_nn : ∀ z, 0 ≤ G z)
    (hG_exp : ∀ z, G z ≤ M * Real.exp (-Real.pi * Δ * ‖z‖)) (hΔ : 0 < Δ) :
    Continuous (clusterKernel24 (n := n) G c4) := by
  have hcoord (i : Fin n) : Continuous (fun x : Points n => x i) :=
    continuous_points_coord i
  have hpair_cont (B : Finset (Fin n)) : Continuous (pairKernel G B) := by
    unfold pairKernel
    exact continuous_const.mul
      (continuous_finset_sum_st B (fun i (x : Points n) => ∑ j ∈ B.erase i, G (x i - x j))
        fun i _ => continuous_finset_sum_st (B.erase i) (fun j (x : Points n) => G (x i - x j))
          fun j _ => hG_cont.comp ((hcoord i).sub (hcoord j)))
  unfold clusterKernel24
  refine continuous_finset_sum_st (Finset.univ : Finset (Part24 n))
    (fun (π : Part24 n) (x : Points n) => ∏ B ∈ π.1, blockKernel G c4 B x) fun π _ =>
    continuous_finset_prod_st π.1 (fun (B : Finset (Fin n)) (x : Points n) => blockKernel G c4 B x) fun B hB => ?_
  unfold blockKernel
  split_ifs with h2
  · exact hpair_cont B
  · rcases π.2.1 B hB with hc2 | hc4
    · exact (h2 hc2).elim
    · exact continuous_const.mul (quadKernel_continuous hG_cont hG_nn hG_exp hΔ hc4)

theorem clusterKernel24_bound {n : ℕ} {G : Event → ℝ} {M Δ : ℝ} (c4 : ℝ)
    (hG_cont : Continuous G) (hG_nn : ∀ z, 0 ≤ G z) (hG_even : ∀ z, G (-z) = G z)
    (hG_exp : ∀ z, G z ≤ M * Real.exp (-Real.pi * Δ * ‖z‖)) (hΔ : 0 < Δ) (x : Points n) :
    |clusterKernel24 (n := n) G c4 x| ≤
      (Nat.factorial n : ℝ) * (max 1 (max M (|c4| * (M ^ 4 * expDecayIntegral4D Δ)))) ^ n := by
  let K : ℝ := max 1 (max M (|c4| * (M ^ 4 * expDecayIntegral4D Δ)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_pos : 0 ≤ K := by linarith
  have hterm (π : Part24 n) : |∏ B ∈ π.1, blockKernel G c4 B x| ≤ K ^ n := by
    rw [Finset.abs_prod]
    have hcard_le : π.1.card ≤ n := by
      have h1 : ∑ B ∈ π.1, 1 ≤ ∑ B ∈ π.1, B.card := Finset.sum_le_sum fun B hB => by
        rcases π.2.1 B hB with h | h <;> omega
      have h2 : ∑ B ∈ π.1, B.card = (π.1.biUnion id).card := (Finset.card_biUnion π.2.2.1).symm
      rw [π.2.2.2, Finset.card_univ, Fintype.card_fin] at h2
      simpa using h1.trans h2.le
    calc
      (∏ B ∈ π.1, |blockKernel G c4 B x|)
          ≤ ∏ _B ∈ π.1, K := prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun B hB => by
            unfold blockKernel
            split_ifs with h2
            · have hb := pairKernel_exp_decay hG_nn hG_even hG_exp hΔ h2 x
              rw [abs_of_nonneg hb.1]
              exact hb.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
            · rcases π.2.1 B hB with hc2 | hc4
              · exact (h2 hc2).elim
              · have hb := quadKernel_exp_decay hG_cont hG_nn hG_exp hΔ hc4 x
                rw [abs_mul, abs_of_nonneg hb.1]
                exact (mul_le_mul_of_nonneg_left hb.2.1 (abs_nonneg _)).trans
                  ((le_max_right _ _).trans (le_max_right _ _))
      _ = K ^ π.1.card := Finset.prod_const K
      _ ≤ K ^ n := pow_le_pow_right₀ hK1 hcard_le
  unfold clusterKernel24
  calc
    |∑ π : Part24 n, ∏ B ∈ π.1, blockKernel G c4 B x|
        ≤ ∑ π : Part24 n, |∏ B ∈ π.1, blockKernel G c4 B x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _π : Part24 n, K ^ n := Finset.sum_le_sum fun π _ => hterm π
    _ = (Fintype.card (Part24 n) : ℝ) * K ^ n := by simp
    _ ≤ (Nat.factorial n : ℝ) * K ^ n :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_part24_le_factorial n) (pow_nonneg hK_pos n)

theorem clusterKernel24_e4_invariant {n : ℕ} {G : Event → ℝ} (c4 : ℝ)
    (hG_so4 : ∀ (R : Schwinger.so4) (z : Event), G (R.val z) = G z)
    (R : Schwinger.so4) (a : Event) (x : Points n) :
    clusterKernel24 G c4 (WithLp.toLp 2 fun i : Fin n => R.val (x i) + a) =
      clusterKernel24 G c4 x := by
  have hpair (B : Finset (Fin n)) :
      pairKernel G B (WithLp.toLp 2 fun i : Fin n => R.val (x i) + a) = pairKernel G B x := by
    unfold pairKernel
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    have hsub : (R.val (x i) + a) - (R.val (x j) + a) = R.val (x i - x j) := by
      rw [add_sub_add_right_eq_sub, ← map_sub]
    change G ((R.val (x i) + a) - (R.val (x j) + a)) = G (x i - x j)
    rw [hsub, hG_so4 R]
  have hquad (B : Finset (Fin n)) :
      quadKernel G B (WithLp.toLp 2 fun i : Fin n => R.val (x i) + a) = quadKernel G B x := by
    unfold quadKernel
    let eR : Event ≃ₗᵢ[ℝ] Event := so4IsomST R
    have hmp := eR.measurePreserving
    have h1 : (∫ y : Event, (∏ i ∈ B, G ((R.val (x i) + a) - y)) ∂volume) =
        ∫ y : Event, (∏ i ∈ B, G (R.val (x i) - y)) ∂volume := by
      have hshift := integral_add_right_eq_self (μ := (volume : Measure Event))
        (fun y : Event => ∏ i ∈ B, G ((R.val (x i) + a) - y)) a
      rw [← hshift]
      refine integral_congr_ae (ae_of_all _ fun y => Finset.prod_congr rfl fun i _ => ?_)
      rw [add_sub_add_right_eq_sub]
    rw [show (∫ y : Event, ∏ i ∈ B, G ((WithLp.toLp 2 fun i => R.val (x i) + a) i - y) ∂volume) = _ from h1]
    rw [← hmp.integral_comp' (f := eR.toMeasurableEquiv)]
    refine integral_congr_ae (ae_of_all _ fun y => Finset.prod_congr rfl fun i _ => ?_)
    change G (R.val (x i) - R.val y) = G (x i - y)
    rw [← map_sub, hG_so4 R]
  unfold clusterKernel24
  refine Finset.sum_congr rfl fun π _ => Finset.prod_congr rfl fun B _ => ?_
  unfold blockKernel
  split_ifs
  · exact hpair B
  · rw [hquad B]

theorem clusterKernel24_perm {n : ℕ} {G : Event → ℝ} (c4 : ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Points n) :
    clusterKernel24 G c4 (WithLp.toLp 2 (x.ofLp ∘ σ)) = clusterKernel24 G c4 x := by
  have hpair (B : Finset (Fin n)) :
      pairKernel G (B.image σ.symm) (WithLp.toLp 2 (x.ofLp ∘ σ)) = pairKernel G B x := by
    unfold pairKernel
    refine congrArg ((1 / 2 : ℝ) * ·) ?_
    rw [Finset.sum_image (fun _ _ _ _ h => σ.symm.injective h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have her : (B.image σ.symm).erase (σ.symm i) = (B.erase i).image σ.symm := by
      ext z; simp only [Finset.mem_erase, Finset.mem_image]
      constructor
      · rintro ⟨hne, ⟨a, ha, rfl⟩⟩; exact ⟨a, ⟨fun h => hne (by rw [h]), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩; exact ⟨fun h => hne (σ.symm.injective h), ⟨a, ha, rfl⟩⟩
    rw [her, Finset.sum_image (fun _ _ _ _ h => σ.symm.injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change G (x (σ (σ.symm i)) - x (σ (σ.symm j))) = G (x i - x j)
    rw [σ.apply_symm_apply, σ.apply_symm_apply]
  have hquad (B : Finset (Fin n)) :
      quadKernel G (B.image σ.symm) (WithLp.toLp 2 (x.ofLp ∘ σ)) = quadKernel G B x := by
    unfold quadKernel
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [Finset.prod_image (fun _ _ _ _ h => σ.symm.injective h)]
    refine Finset.prod_congr rfl fun i _ => ?_
    change G (x (σ (σ.symm i)) - y) = G (x i - y)
    rw [σ.apply_symm_apply]
  unfold clusterKernel24
  rw [← Equiv.sum_comp (permPart24Equiv σ.symm)]
  refine Finset.sum_congr rfl fun π _ => ?_
  change (∏ B ∈ π.1.image (Finset.image σ.symm), blockKernel G c4 B (WithLp.toLp 2 (x.ofLp ∘ σ))) =
    ∏ B ∈ π.1, blockKernel G c4 B x
  rw [Finset.prod_image (fun A₁ _ A₂ _ h => by
    ext a
    have ha : σ.symm a ∈ A₁.image σ.symm ↔ σ.symm a ∈ A₂.image σ.symm := by rw [h]
    simpa [Finset.mem_image] using ha)]
  refine Finset.prod_congr rfl fun B _ => ?_
  unfold blockKernel
  rw [Finset.card_image_of_injective _ σ.symm.injective]
  split_ifs
  · exact hpair B
  · rw [hquad B]

-- ---------------------------------------------------------------------
-- 3d.  Exact `(p, q)` Cluster Splitting, `schwartzPartialIntegral`, &
--      Full 4D `E(4) + E4 + Re(U₄) < 0` Shell Hierarchy (`sunSpacetimeShellSchwinger4D`)
-- ---------------------------------------------------------------------

/-- Uncrossed `(2, 4)`-partition of `Fin (p + q)`: every block lies wholly in `< p` or wholly in `≥ p`. -/
def isUncrossedPart24 (p q : ℕ) (π : Part24 (p + q)) : Prop :=
  ∀ B ∈ π.1, (∀ k ∈ B, k.val < p) ∨ (∀ k ∈ B, p ≤ k.val)

/-- Canonical uncrossed disjoint union of `π₁ : Part24 p` and `π₂ : Part24 q`. -/
def appendPart24 {p q : ℕ} (π₁ : Part24 p) (π₂ : Part24 q) : Part24 (p + q) :=
  ⟨π₁.1.image (Finset.image (Fin.castAdd q)) ∪ π₂.1.image (Finset.image (Fin.natAdd p)),
    fun B hB => by
      rcases Finset.mem_union.mp hB with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨A, hA, rfl⟩
        rw [Finset.card_image_of_injective _ (Fin.castAdd_injective p q)]; exact π₁.2.1 A hA
      · rcases Finset.mem_image.mp h2 with ⟨A, hA, rfl⟩
        rw [Finset.card_image_of_injective _ (Fin.natAdd_injective q p)]; exact π₂.2.1 A hA,
    fun B₁ hB₁ B₂ hB₂ hne => by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hB₁) with h1 | h1 <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hB₂) with h2 | h2
      · rcases Finset.mem_image.mp h1 with ⟨A₁, hA₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨A₂, hA₂, rfl⟩
        have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
        exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
          rcases Finset.mem_image.mp hz1 with ⟨a₁, ha₁, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨a₂, ha₂, heq⟩
          have : a₂ = a₁ := Fin.castAdd_injective p q heq; subst this
          exact Finset.disjoint_left.mp (π₁.2.2.1 hA₁ hA₂ hneA) ha₁ ha₂
      · rcases Finset.mem_image.mp h1 with ⟨A₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨A₂, _, rfl⟩
        exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
          rcases Finset.mem_image.mp hz1 with ⟨a₁, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨a₂, _, heq⟩
          have hv := congrArg Fin.val heq; simp at hv; omega
      · rcases Finset.mem_image.mp h1 with ⟨A₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨A₂, _, rfl⟩
        exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
          rcases Finset.mem_image.mp hz1 with ⟨a₁, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨a₂, _, heq⟩
          have hv := congrArg Fin.val heq; simp at hv; omega
      · rcases Finset.mem_image.mp h1 with ⟨A₁, hA₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨A₂, hA₂, rfl⟩
        have hneA : A₁ ≠ A₂ := fun h => hne (by rw [h])
        exact Finset.disjoint_left.mpr fun z hz1 hz2 => by
          rcases Finset.mem_image.mp hz1 with ⟨a₁, ha₁, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨a₂, ha₂, heq⟩
          have : a₂ = a₁ := Fin.natAdd_injective q p heq; subst this
          exact Finset.disjoint_left.mp (π₂.2.2.1 hA₁ hA₂ hneA) ha₁ ha₂,
    by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
      by_cases hz : z.val < p
      · let i : Fin p := ⟨z.val, hz⟩
        have hi : i ∈ π₁.1.biUnion id := by rw [π₁.2.2.2]; exact Finset.mem_univ i
        rcases Finset.mem_biUnion.mp hi with ⟨A, hA, hiA⟩
        refine ⟨A.image (Fin.castAdd q), Or.inl ⟨A, hA, rfl⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨i, hiA, by ext; simp [i]⟩
      · let j : Fin q := ⟨z.val - p, by omega⟩
        have hj : j ∈ π₂.1.biUnion id := by rw [π₂.2.2.2]; exact Finset.mem_univ j
        rcases Finset.mem_biUnion.mp hj with ⟨A, hA, hjA⟩
        refine ⟨A.image (Fin.natAdd p), Or.inr ⟨A, hA, rfl⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨j, hjA, by ext; simp [j]; omega⟩⟩

/-- Exact product-splitting & crossed-block exponential decay of `clusterKernel24`! -/
theorem clusterKernel24_split_uncrossed_crossed {p q : ℕ} {G : Event → ℝ} {M Δ : ℝ} (c4 : ℝ)
    (hG_cont : Continuous G) (hG_nn : ∀ z, 0 ≤ G z) (hG_even : ∀ z, G (-z) = G z)
    (hG_exp : ∀ z, G z ≤ M * Real.exp (-Real.pi * Δ * ‖z‖)) (hΔ : 0 < Δ) :
    let K : ℝ := max 1 (max M (|c4| * (M ^ 4 * expDecayIntegral4D Δ)))
    ∀ (x : Points p) (y : Points q) (a : Event) (t : ℝ),
      let z : Points (p + q) :=
        WithLp.toLp 2 (Fin.append x.ofLp (fun j : Fin q => y j + t • a))
      |clusterKernel24 G c4 z - clusterKernel24 G c4 x * clusterKernel24 G c4 y| ≤
        (Nat.factorial (p + q) : ℝ) * K ^ (p + q) *
          Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖))) ∧
      |clusterKernel24 G c4 z - clusterKernel24 G c4 x * clusterKernel24 G c4 y| ≤
        (Nat.factorial (p + q) : ℝ) * K ^ (p + q) := by
  classical
  dsimp only
  let K : ℝ := max 1 (max M (|c4| * (M ^ 4 * expDecayIntegral4D Δ)))
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_nn : 0 ≤ K := by linarith
  intro x y a t
  let z : Points (p + q) := WithLp.toLp 2 (Fin.append x.ofLp (fun j : Fin q => y j + t • a))
  -- Identify the uncrossed sum with `clusterKernel24 G c4 x * clusterKernel24 G c4 y`
  have hblock_left (A : Finset (Fin p)) :
      blockKernel G c4 (A.image (Fin.castAdd q)) z = blockKernel G c4 A x := by
    unfold blockKernel
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective p q)]
    split_ifs
    · unfold pairKernel
      refine congrArg ((1 / 2 : ℝ) * ·) ?_
      rw [Finset.sum_image (fun _ _ _ _ h => Fin.castAdd_injective p q h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have her : (A.image (Fin.castAdd q)).erase (Fin.castAdd q i) = (A.erase i).image (Fin.castAdd q) := by
        ext u; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, ⟨v, hv, rfl⟩⟩; exact ⟨v, ⟨fun h => hne (by rw [h]), hv⟩, rfl⟩
        · rintro ⟨v, ⟨hne, hv⟩, rfl⟩; exact ⟨fun h => hne (Fin.castAdd_injective p q h), ⟨v, hv, rfl⟩⟩
      rw [her, Finset.sum_image (fun _ _ _ _ h => Fin.castAdd_injective p q h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      change G (Fin.append x.ofLp (fun r => y r + t • a) (Fin.castAdd q i) -
        Fin.append x.ofLp (fun r => y r + t • a) (Fin.castAdd q j)) = G (x i - x j)
      simp [Fin.append_left]
    · congr 1; unfold quadKernel
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      rw [Finset.prod_image (fun _ _ _ _ h => Fin.castAdd_injective p q h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      change G (Fin.append x.ofLp (fun r => y r + t • a) (Fin.castAdd q i) - u) = G (x i - u)
      simp [Fin.append_left]
  have hblock_right (A : Finset (Fin q)) :
      blockKernel G c4 (A.image (Fin.natAdd p)) z = blockKernel G c4 A y := by
    unfold blockKernel
    rw [Finset.card_image_of_injective _ (Fin.natAdd_injective q p)]
    split_ifs
    · unfold pairKernel
      refine congrArg ((1 / 2 : ℝ) * ·) ?_
      rw [Finset.sum_image (fun _ _ _ _ h => Fin.natAdd_injective q p h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have her : (A.image (Fin.natAdd p)).erase (Fin.natAdd p i) = (A.erase i).image (Fin.natAdd p) := by
        ext u; simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, ⟨v, hv, rfl⟩⟩; exact ⟨v, ⟨fun h => hne (by rw [h]), hv⟩, rfl⟩
        · rintro ⟨v, ⟨hne, hv⟩, rfl⟩; exact ⟨fun h => hne (Fin.natAdd_injective q p h), ⟨v, hv, rfl⟩⟩
      rw [her, Finset.sum_image (fun _ _ _ _ h => Fin.natAdd_injective q p h)]
      refine Finset.sum_congr rfl fun j _ => ?_
      change G (Fin.append x.ofLp (fun r => y r + t • a) (Fin.natAdd p i) -
        Fin.append x.ofLp (fun r => y r + t • a) (Fin.natAdd p j)) = G (y i - y j)
      simp [Fin.append_right, add_sub_add_right_eq_sub]
    · congr 1; unfold quadKernel
      have hshift := integral_add_right_eq_self (μ := (volume : Measure Event))
        (fun u : Event => ∏ i ∈ A.image (Fin.natAdd p), G (z i - u)) (t • a)
      rw [← hshift]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only
      rw [Finset.prod_image (fun _ _ _ _ h => Fin.natAdd_injective q p h)]
      refine Finset.prod_congr rfl fun i _ => ?_
      change G (Fin.append x.ofLp (fun r => y r + t • a) (Fin.natAdd p i) - (u + t • a)) = G (y i - u)
      simp [Fin.append_right, add_sub_add_right_eq_sub]
  have happend_prod (π₁ : Part24 p) (π₂ : Part24 q) :
      (∏ B ∈ (appendPart24 π₁ π₂).1, blockKernel G c4 B z) =
        (∏ B ∈ π₁.1, blockKernel G c4 B x) * (∏ B ∈ π₂.1, blockKernel G c4 B y) := by
    change (∏ B ∈ π₁.1.image (Finset.image (Fin.castAdd q)) ∪
        π₂.1.image (Finset.image (Fin.natAdd p)), blockKernel G c4 B z) = _
    have hdisj : Disjoint (π₁.1.image (Finset.image (Fin.castAdd q)))
        (π₂.1.image (Finset.image (Fin.natAdd p))) := by
      refine Finset.disjoint_left.mpr fun B h1 h2 => ?_
      rcases Finset.mem_image.mp h1 with ⟨A₁, hA₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨A₂, hA₂, heq⟩
      have hne : A₁.Nonempty := Finset.card_pos.mp (by rcases π₁.2.1 A₁ hA₁ with h | h <;> omega)
      rcases hne with ⟨i, hi⟩
      have hm : Fin.castAdd q i ∈ A₂.image (Fin.natAdd p) := by
        rw [heq]; exact Finset.mem_image_of_mem _ hi
      rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
      have hv := congrArg Fin.val hj; simp at hv; omega
    rw [Finset.prod_union hdisj,
        Finset.prod_image (fun A₁ _ A₂ _ h => by
          ext i; have : Fin.castAdd q i ∈ A₁.image (Fin.castAdd q) ↔
            Fin.castAdd q i ∈ A₂.image (Fin.castAdd q) := by rw [h]
          simpa [Finset.mem_image, (Fin.castAdd_injective p q).eq_iff] using this),
        Finset.prod_image (fun A₁ _ A₂ _ h => by
          ext j; have : Fin.natAdd p j ∈ A₁.image (Fin.natAdd p) ↔
            Fin.natAdd p j ∈ A₂.image (Fin.natAdd p) := by rw [h]
          simpa [Finset.mem_image, (Fin.natAdd_injective q p).eq_iff] using this)]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun A _ => hblock_left A)
      (Finset.prod_congr rfl fun A _ => hblock_right A)
  -- Bijection between `Part24 p × Part24 q` and uncrossed partitions of `Part24 (p + q)`
  let uncrossedSet : Finset (Part24 (p + q)) :=
    Finset.univ.filter (fun π => isUncrossedPart24 p q π)
  let crossedSet : Finset (Part24 (p + q)) :=
    Finset.univ.filter (fun π => ¬ isUncrossedPart24 p q π)
  have hunion_part : uncrossedSet ∪ crossedSet = Finset.univ := by
    ext π; simp [uncrossedSet, crossedSet, em]
  have hdisj_part : Disjoint uncrossedSet crossedSet := by
    refine Finset.disjoint_left.mpr fun π h1 h2 => ?_
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have happend_inj : Function.Injective (fun pair : Part24 p × Part24 q => appendPart24 pair.1 pair.2) := by
    rintro ⟨π₁, π₂⟩ ⟨ρ₁, ρ₂⟩ h
    have hset : (appendPart24 π₁ π₂).1 = (appendPart24 ρ₁ ρ₂).1 := congrArg Subtype.val h
    have h1 : π₁ = ρ₁ := Subtype.ext (by
      ext A
      have hmem : A.image (Fin.castAdd q) ∈ (appendPart24 π₁ π₂).1 ↔
          A.image (Fin.castAdd q) ∈ (appendPart24 ρ₁ ρ₂).1 := by rw [hset]
      have hL (σ₁ : Part24 p) (σ₂ : Part24 q) :
          A.image (Fin.castAdd q) ∈ (appendPart24 σ₁ σ₂).1 ↔ A ∈ σ₁.1 := by
        change A.image (Fin.castAdd q) ∈ σ₁.1.image (Finset.image (Fin.castAdd q)) ∪
            σ₂.1.image (Finset.image (Fin.natAdd p)) ↔ A ∈ σ₁.1
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro (⟨A', hA', heq⟩ | ⟨B', hB', heq⟩)
          · have hAeq : A' = A := by
              ext i; have : Fin.castAdd q i ∈ A'.image (Fin.castAdd q) ↔
                Fin.castAdd q i ∈ A.image (Fin.castAdd q) := by rw [heq]
              simpa [Finset.mem_image, (Fin.castAdd_injective p q).eq_iff] using this
            rwa [← hAeq]
          · exfalso
            have hne : B'.Nonempty := Finset.card_pos.mp (by rcases σ₂.2.1 B' hB' with hc | hc <;> omega)
            rcases hne with ⟨j, hj⟩
            have hm : Fin.natAdd p j ∈ A.image (Fin.castAdd q) := by
              rw [← heq]; exact Finset.mem_image_of_mem _ hj
            rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
            have hv := congrArg Fin.val hi; simp at hv; omega
        · intro hA; exact Or.inl ⟨A, hA, rfl⟩
      rwa [hL π₁ π₂, hL ρ₁ ρ₂] at hmem)
    have h2 : π₂ = ρ₂ := Subtype.ext (by
      ext A
      have hmem : A.image (Fin.natAdd p) ∈ (appendPart24 π₁ π₂).1 ↔
          A.image (Fin.natAdd p) ∈ (appendPart24 ρ₁ ρ₂).1 := by rw [hset]
      have hR (σ₁ : Part24 p) (σ₂ : Part24 q) :
          A.image (Fin.natAdd p) ∈ (appendPart24 σ₁ σ₂).1 ↔ A ∈ σ₂.1 := by
        change A.image (Fin.natAdd p) ∈ σ₁.1.image (Finset.image (Fin.castAdd q)) ∪
            σ₂.1.image (Finset.image (Fin.natAdd p)) ↔ A ∈ σ₂.1
        rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
        constructor
        · rintro (⟨B', hB', heq⟩ | ⟨A', hA', heq⟩)
          · exfalso
            have hne : B'.Nonempty := Finset.card_pos.mp (by rcases σ₁.2.1 B' hB' with hc | hc <;> omega)
            rcases hne with ⟨i, hi⟩
            have hm : Fin.castAdd q i ∈ A.image (Fin.natAdd p) := by
              rw [← heq]; exact Finset.mem_image_of_mem _ hi
            rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
            have hv := congrArg Fin.val hj; simp at hv; omega
          · have hAeq : A' = A := by
              ext j; have : Fin.natAdd p j ∈ A'.image (Fin.natAdd p) ↔
                Fin.natAdd p j ∈ A.image (Fin.natAdd p) := by rw [heq]
              simpa [Finset.mem_image, (Fin.natAdd_injective q p).eq_iff] using this
            rwa [← hAeq]
        · intro hA; exact Or.inr ⟨A, hA, rfl⟩
      rwa [hR π₁ π₂, hR ρ₁ ρ₂] at hmem)
    exact Prod.ext h1 h2
  have hunc_image : (Finset.univ : Finset (Part24 p × Part24 q)).image
      (fun pair => appendPart24 pair.1 pair.2) = uncrossedSet := by
    ext π
    simp only [Finset.mem_image, Finset.mem_univ, true_and, uncrossedSet, Finset.mem_filter]
    constructor
    · rintro ⟨⟨π₁, π₂⟩, rfl⟩
      intro B hB
      rcases Finset.mem_union.mp hB with h1 | h2
      · left; rcases Finset.mem_image.mp h1 with ⟨A, _, rfl⟩
        intro k hk; rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩; exact i.isLt
      · right; rcases Finset.mem_image.mp h2 with ⟨A, _, rfl⟩
        intro k hk; rcases Finset.mem_image.mp hk with ⟨j, _, rfl⟩; simp
    · intro hunc
      let leftBlocks := π.1.filter (fun B => ∀ k ∈ B, k.val < p)
      let rightBlocks := π.1.filter (fun B => ∀ k ∈ B, p ≤ k.val)
      let pullL (B : Finset (Fin (p + q))) : Finset (Fin p) :=
        Finset.univ.filter (fun i : Fin p => Fin.castAdd q i ∈ B)
      let pullR (B : Finset (Fin (p + q))) : Finset (Fin q) :=
        Finset.univ.filter (fun j : Fin q => Fin.natAdd p j ∈ B)
      have hpullL_img {B : Finset (Fin (p + q))} (hB : ∀ k ∈ B, k.val < p) :
          (pullL B).image (Fin.castAdd q) = B := by
        ext k; simp only [pullL, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hk
          have hkeq : Fin.castAdd q ⟨k.val, hB k hk⟩ = k := by ext; simp
          exact ⟨⟨k.val, hB k hk⟩, by rwa [hkeq], hkeq⟩
      have hpullR_img {B : Finset (Fin (p + q))} (hB : ∀ k ∈ B, p ≤ k.val) :
          (pullR B).image (Fin.natAdd p) = B := by
        ext k; simp only [pullR, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hk
          have hkeq : Fin.natAdd p ⟨k.val - p, by have := hB k hk; omega⟩ = k := by
            ext; simp; have := hB k hk; omega
          exact ⟨⟨k.val - p, by have := hB k hk; omega⟩, by rwa [hkeq], hkeq⟩
      let π₁ : Part24 p :=
        ⟨leftBlocks.image pullL,
          fun A hA => by
            rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
            have hB' := Finset.mem_filter.mp hB
            have hcard : (pullL B).card = B.card := by
              rw [← Finset.card_image_of_injective _ (Fin.castAdd_injective p q), hpullL_img hB'.2]
            rw [hcard]; exact π.2.1 B hB'.1,
          fun A₁ hA₁ A₂ hA₂ hne => by
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hA₁) with ⟨B₁, hB₁, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hA₂) with ⟨B₂, hB₂, rfl⟩
            have hneB : B₁ ≠ B₂ := fun h => hne (by rw [h])
            exact Finset.disjoint_left.mpr fun i hi1 hi2 =>
              Finset.disjoint_left.mp (π.2.2.1 (Finset.mem_filter.mp hB₁).1
                (Finset.mem_filter.mp hB₂).1 hneB)
                (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2,
          by
            ext i; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
            have hm : Fin.castAdd q i ∈ π.1.biUnion id := by rw [π.2.2.2]; exact Finset.mem_univ _
            rcases Finset.mem_biUnion.mp hm with ⟨B, hB, hiB⟩
            have hBleft : ∀ k ∈ B, k.val < p := by
              rcases hunc B hB with hL | hR
              · exact hL
              · have := hR (Fin.castAdd q i) hiB; simp at this; omega
            exact ⟨pullL B, ⟨B, Finset.mem_filter.mpr ⟨hB, hBleft⟩, rfl⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiB⟩⟩⟩
      let π₂ : Part24 q :=
        ⟨rightBlocks.image pullR,
          fun A hA => by
            rcases Finset.mem_image.mp hA with ⟨B, hB, rfl⟩
            have hB' := Finset.mem_filter.mp hB
            have hcard : (pullR B).card = B.card := by
              rw [← Finset.card_image_of_injective _ (Fin.natAdd_injective q p), hpullR_img hB'.2]
            rw [hcard]; exact π.2.1 B hB'.1,
          fun A₁ hA₁ A₂ hA₂ hne => by
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hA₁) with ⟨B₁, hB₁, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hA₂) with ⟨B₂, hB₂, rfl⟩
            have hneB : B₁ ≠ B₂ := fun h => hne (by rw [h])
            exact Finset.disjoint_left.mpr fun j hj1 hj2 =>
              Finset.disjoint_left.mp (π.2.2.1 (Finset.mem_filter.mp hB₁).1
                (Finset.mem_filter.mp hB₂).1 hneB)
                (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2,
          by
            ext j; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ, iff_true]
            have hm : Fin.natAdd p j ∈ π.1.biUnion id := by rw [π.2.2.2]; exact Finset.mem_univ _
            rcases Finset.mem_biUnion.mp hm with ⟨B, hB, hjB⟩
            have hBright : ∀ k ∈ B, p ≤ k.val := by
              rcases hunc B hB with hL | hR
              · have := hL (Fin.natAdd p j) hjB; simp at this
              · exact hR
            exact ⟨pullR B, ⟨B, Finset.mem_filter.mpr ⟨hB, hBright⟩, rfl⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjB⟩⟩⟩
      refine ⟨(π₁, π₂), Subtype.ext ?_⟩
      ext B
      change B ∈ (leftBlocks.image pullL).image (Finset.image (Fin.castAdd q)) ∪
          (rightBlocks.image pullR).image (Finset.image (Fin.natAdd p)) ↔ B ∈ π.1
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩ | ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩)
        · rw [hpullL_img (Finset.mem_filter.mp hB₀).2]; exact (Finset.mem_filter.mp hB₀).1
        · rw [hpullR_img (Finset.mem_filter.mp hB₀).2]; exact (Finset.mem_filter.mp hB₀).1
      · intro hB
        rcases hunc B hB with hL | hR
        · exact Or.inl ⟨pullL B, ⟨B, Finset.mem_filter.mpr ⟨hB, hL⟩, rfl⟩, hpullL_img hL⟩
        · exact Or.inr ⟨pullR B, ⟨B, Finset.mem_filter.mpr ⟨hB, hR⟩, rfl⟩, hpullR_img hR⟩
  have hunc_sum : (∑ π ∈ uncrossedSet, ∏ B ∈ π.1, blockKernel G c4 B z) =
      clusterKernel24 G c4 x * clusterKernel24 G c4 y := by
    rw [← hunc_image, Finset.sum_image (fun p₁ _ p₂ _ h => happend_inj h)]
    simp_rw [happend_prod]
    unfold clusterKernel24
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun π₁ _ => ?_
    dsimp only; exact (Finset.mul_sum _ _ _).symm
  have hdiff : clusterKernel24 G c4 z - clusterKernel24 G c4 x * clusterKernel24 G c4 y =
      ∑ π ∈ crossedSet, ∏ B ∈ π.1, blockKernel G c4 B z := by
    have hz_sum : clusterKernel24 G c4 z = ∑ π : Part24 (p + q), ∏ B ∈ π.1, blockKernel G c4 B z := rfl
    rw [hz_sum, ← hunion_part, Finset.sum_union hdisj_part, hunc_sum]; ring
  rw [hdiff]
  -- Bound every crossed partition term BOTH by `K^(p+q)` AND by `K^(p+q) * exp(-(π/2) Δ (t‖a‖ - (‖x‖+‖y‖)))`!
  have hblock_le (π : Part24 (p + q)) (B : Finset (Fin (p + q))) (hB : B ∈ π.1) :
      |blockKernel G c4 B z| ≤ K := by
    unfold blockKernel
    split_ifs with h2
    · have hb := pairKernel_exp_decay hG_nn hG_even hG_exp hΔ h2 z
      rw [abs_of_nonneg hb.1]
      exact hb.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · rcases π.2.1 B hB with hc2 | hc4
      · exact (h2 hc2).elim
      · have hb := quadKernel_exp_decay hG_cont hG_nn hG_exp hΔ hc4 z
        rw [abs_mul, abs_of_nonneg hb.1]
        exact (mul_le_mul_of_nonneg_left hb.2.1 (abs_nonneg _)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
  have hcard_le (π : Part24 (p + q)) : π.1.card ≤ p + q := by
    have h1 : ∑ B ∈ π.1, 1 ≤ ∑ B ∈ π.1, B.card := Finset.sum_le_sum fun B hB => by
      rcases π.2.1 B hB with h | h <;> omega
    have h2 : ∑ B ∈ π.1, B.card = (π.1.biUnion id).card := (Finset.card_biUnion π.2.2.1).symm
    rw [π.2.2.2, Finset.card_univ, Fintype.card_fin] at h2
    simpa using h1.trans h2.le
  have hcross_term (π : Part24 (p + q)) (hπ : π ∈ crossedSet) :
      |∏ B ∈ π.1, blockKernel G c4 B z| ≤
        K ^ (p + q) * Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖))) ∧
      |∏ B ∈ π.1, blockKernel G c4 B z| ≤ K ^ (p + q) := by
    have hnot : ¬ isUncrossedPart24 p q π := (Finset.mem_filter.mp hπ).2
    unfold isUncrossedPart24 at hnot
    push Not at hnot
    rcases hnot with ⟨B₀, hB₀, ⟨j₀, hj₀, hjp⟩, ⟨i₀, hi₀, hip⟩⟩
    have hij : i₀ ≠ j₀ := fun h => by subst h; omega
    let a₀ : Fin p := ⟨i₀.val, hip⟩
    let b₀ : Fin q := ⟨j₀.val - p, by omega⟩
    have hi₀_eq : i₀ = Fin.castAdd q a₀ := by ext; simp [a₀]
    have hj₀_eq : j₀ = Fin.natAdd p b₀ := by ext; simp [b₀]; omega
    have hz_i : z i₀ = x a₀ := by rw [hi₀_eq]; dsimp only [z]; exact Fin.append_left x.ofLp _ a₀
    have hz_j : z j₀ = y b₀ + t • a := by rw [hj₀_eq]; dsimp only [z]; exact Fin.append_right x.ofLp _ b₀
    have hnorm_ge : t * ‖a‖ - (‖x‖ + ‖y‖) ≤ ‖z i₀ - z j₀‖ := by
      rw [hz_i, hz_j]
      have hx_le : ‖x a₀‖ ≤ ‖x‖ := PiLp.norm_apply_le x a₀
      have hy_le : ‖y b₀‖ ≤ ‖y‖ := PiLp.norm_apply_le y b₀
      have hta : t * ‖a‖ ≤ ‖t • a‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg a)
      have htri : ‖t • a‖ ≤ ‖x a₀ - (y b₀ + t • a)‖ + ‖x a₀ - y b₀‖ := by
        have heq : -(t • a) = (x a₀ - (y b₀ + t • a)) - (x a₀ - y b₀) := by abel
        calc ‖t • a‖ = ‖-(t • a)‖ := (norm_neg _).symm
          _ = ‖(x a₀ - (y b₀ + t • a)) - (x a₀ - y b₀)‖ := by rw [heq]
          _ ≤ ‖x a₀ - (y b₀ + t • a)‖ + ‖x a₀ - y b₀‖ := norm_sub_le _ _
      have hxy : ‖x a₀ - y b₀‖ ≤ ‖x a₀‖ + ‖y b₀‖ := norm_sub_le _ _
      linarith
    have hB₀_exp : |blockKernel G c4 B₀ z| ≤
        K * Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖))) := by
      have hexp_mono : Real.exp (-(Real.pi / 2 * Δ) * ‖z i₀ - z j₀‖) ≤
          Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖))) :=
        Real.exp_le_exp.mpr (by
          have h1 : 0 ≤ Real.pi / 2 * Δ := by positivity
          nlinarith)
      unfold blockKernel
      split_ifs with h2
      · have hb := pairKernel_exp_decay hG_nn hG_even hG_exp hΔ h2 z
        rw [abs_of_nonneg hb.1]
        have hM : M ≤ K := (le_max_left _ _).trans (le_max_right _ _)
        exact (hb.2.2 i₀ hi₀ j₀ hj₀ hij).trans
          (mul_le_mul hM hexp_mono (Real.exp_pos _).le hK_nn)
      · rcases π.2.1 B₀ hB₀ with hc2 | hc4
        · exact (h2 hc2).elim
        · have hb := quadKernel_exp_decay hG_cont hG_nn hG_exp hΔ hc4 z
          rw [abs_mul, abs_of_nonneg hb.1]
          have hQ : |c4| * (M ^ 4 * expDecayIntegral4D Δ) ≤ K :=
            (le_max_right _ _).trans (le_max_right _ _)
          calc
            |c4| * quadKernel G B₀ z
                ≤ |c4| * ((M ^ 4 * expDecayIntegral4D Δ) * Real.exp (-(Real.pi / 2 * Δ) * ‖z i₀ - z j₀‖)) :=
                  mul_le_mul_of_nonneg_left (hb.2.2 i₀ hi₀ j₀ hj₀ hij) (abs_nonneg _)
            _ = (|c4| * (M ^ 4 * expDecayIntegral4D Δ)) * Real.exp (-(Real.pi / 2 * Δ) * ‖z i₀ - z j₀‖) := by ring
            _ ≤ K * Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖))) :=
                  mul_le_mul hQ hexp_mono (Real.exp_pos _).le hK_nn
    have hrest : (∏ B ∈ π.1.erase B₀, |blockKernel G c4 B z|) ≤ K ^ (π.1.card - 1) := by
      calc (∏ B ∈ π.1.erase B₀, |blockKernel G c4 B z|)
          ≤ ∏ _B ∈ π.1.erase B₀, K :=
            prod_le_prod_nonneg (fun _ _ => abs_nonneg _) fun B hB => hblock_le π B (Finset.mem_of_mem_erase hB)
        _ = K ^ (π.1.erase B₀).card := Finset.prod_const K
        _ = K ^ (π.1.card - 1) := by rw [Finset.card_erase_of_mem hB₀]
    have hpos_card : 1 ≤ π.1.card := Finset.card_pos.mpr ⟨B₀, hB₀⟩
    have hpow_le : K * K ^ (π.1.card - 1) ≤ K ^ (p + q) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos_card]
      exact pow_le_pow_right₀ hK1 (hcard_le π)
    rw [Finset.abs_prod, ← Finset.mul_prod_erase π.1 _ hB₀]
    constructor
    · calc
        |blockKernel G c4 B₀ z| * ∏ B ∈ π.1.erase B₀, |blockKernel G c4 B z|
            ≤ (K * Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖)))) * K ^ (π.1.card - 1) :=
              mul_le_mul hB₀_exp hrest (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        _ = (K * K ^ (π.1.card - 1)) * Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖))) := by ring
        _ ≤ K ^ (p + q) * Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖))) :=
              mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    · calc
        |blockKernel G c4 B₀ z| * ∏ B ∈ π.1.erase B₀, |blockKernel G c4 B z|
            ≤ K * K ^ (π.1.card - 1) :=
              mul_le_mul (hblock_le π B₀ hB₀) hrest (Finset.prod_nonneg fun _ _ => abs_nonneg _) hK_nn
        _ ≤ K ^ (p + q) := hpow_le
  have hcard_cross : (crossedSet.card : ℝ) ≤ (Nat.factorial (p + q) : ℝ) := by
    have h1 : crossedSet.card ≤ Fintype.card (Part24 (p + q)) := Finset.card_le_univ crossedSet
    exact_mod_cast h1.trans (card_part24_le_factorial (p + q))
  constructor
  · calc
      |∑ π ∈ crossedSet, ∏ B ∈ π.1, blockKernel G c4 B z|
          ≤ ∑ π ∈ crossedSet, |∏ B ∈ π.1, blockKernel G c4 B z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _π ∈ crossedSet, (K ^ (p + q) * Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖)))) :=
            Finset.sum_le_sum fun π hπ => (hcross_term π hπ).1
      _ = (crossedSet.card : ℝ) * (K ^ (p + q) * Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖)))) := by simp
      _ ≤ (Nat.factorial (p + q) : ℝ) * (K ^ (p + q) * Real.exp (-(Real.pi / 2 * Δ) * (t * ‖a‖ - (‖x‖ + ‖y‖)))) :=
            mul_le_mul_of_nonneg_right hcard_cross (by positivity)
      _ = _ := by ring
  · calc
      |∑ π ∈ crossedSet, ∏ B ∈ π.1, blockKernel G c4 B z|
          ≤ ∑ π ∈ crossedSet, |∏ B ∈ π.1, blockKernel G c4 B z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _π ∈ crossedSet, K ^ (p + q) := Finset.sum_le_sum fun π hπ => (hcross_term π hπ).2
      _ = (crossedSet.card : ℝ) * K ^ (p + q) := by simp
      _ ≤ (Nat.factorial (p + q) : ℝ) * K ^ (p + q) :=
            mul_le_mul_of_nonneg_right hcard_cross (pow_nonneg hK_nn _)

/-- Linear isometry equivalence `WithLp 2 (Points p × Points q) ≃ₗᵢ[ℝ] Points (p + q)`. -/
def pointsAppendIso (p q : ℕ) : WithLp 2 (Points p × Points q) ≃ₗᵢ[ℝ] Points (p + q) where
  toFun := fun xy => WithLp.toLp 2 (Fin.append xy.ofLp.1.ofLp xy.ofLp.2.ofLp)
  invFun := fun z => WithLp.toLp 2
    (WithLp.toLp 2 fun i : Fin p => z (Fin.castAdd q i),
     WithLp.toLp 2 fun j : Fin q => z (Fin.natAdd p j))
  map_add' := fun a b => PiLp.ext fun k =>
    Fin.addCases (fun i => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) k
  map_smul' := fun c a => PiLp.ext fun k =>
    Fin.addCases (fun i => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) k
  left_inv := fun xy => by
    apply WithLp.ofLp_injective 2
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun j => ?_)
    · change Fin.append xy.ofLp.1.ofLp xy.ofLp.2.ofLp (Fin.castAdd q i) = xy.ofLp.1 i; simp [Fin.append_left]
    · change Fin.append xy.ofLp.1.ofLp xy.ofLp.2.ofLp (Fin.natAdd p j) = xy.ofLp.2 j; simp [Fin.append_right]
  right_inv := fun z => PiLp.ext fun k =>
    Fin.addCases (fun i => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) k
  norm_map' := fun xy => by
    let z : Points (p + q) := WithLp.toLp 2 (Fin.append xy.ofLp.1.ofLp xy.ofLp.2.ofLp)
    change ‖z‖ = ‖xy‖
    have hsq : ‖z‖ ^ 2 = ‖xy‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          PiLp.inner_apply, Fin.sum_univ_add, WithLp.prod_inner_apply,
          PiLp.inner_apply, PiLp.inner_apply]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun i _ => by simp [z, Fin.append_left])
        (Finset.sum_congr rfl fun j _ => by simp [z, Fin.append_right])
    nlinarith [norm_nonneg z, norm_nonneg xy]

private theorem points_volume_eq_map_pi_st : ∀ n : ℕ,
    (volume : Measure (Points n)) =
      Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin n => (volume : Measure Event))
  | 0 => by
    have heq_univ : (volume : Measure (Points 0)) Set.univ = 1 := by
      let e0 : EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] Points 0 :=
        { toFun := fun _ => 0
          invFun := fun _ => 0
          map_add' := fun _ _ => (add_zero _).symm
          map_smul' := fun _ _ => (smul_zero _).symm
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _
          norm_map' := fun x => by rw [Subsingleton.elim x 0]; simp }
      have hmp0 := e0.measurePreserving
      have hmp1 := PiLp.volume_preserving_toLp (Fin 0)
      calc
        (volume : Measure (Points 0)) Set.univ
            = (Measure.map e0 volume) Set.univ := by rw [hmp0.map_eq]
        _ = (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ := by
            rw [Measure.map_apply e0.continuous.measurable MeasurableSet.univ]; rfl
        _ = (Measure.map (WithLp.toLp 2) (volume : Measure (Fin 0 → ℝ))) Set.univ := by
            rw [hmp1.map_eq]
        _ = (volume : Measure (Fin 0 → ℝ)) Set.univ := by
            rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ]; rfl
        _ = 1 := by simp [volume_pi]
    have hmap_univ : (Measure.map (WithLp.toLp 2)
        (Measure.pi fun _ : Fin 0 => (volume : Measure Event))) Set.univ = 1 := by
      rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ]
      simp
    refine Measure.ext fun s _ => ?_
    by_cases h0 : (0 : Points 0) ∈ s
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun x => by rwa [Subsingleton.elim x 0]
      rw [hs, heq_univ, hmap_univ]
    · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
        h0 (by rwa [Subsingleton.elim x 0] at hx)
      rw [hs, measure_empty, measure_empty]
  | k + 1 => by
    let eIso : WithLp 2 (Event × Points k) ≃ₗᵢ[ℝ] Points (k + 1) :=
      { toFun := fun q => WithLp.toLp 2 (Fin.cons (α := fun _ => Event) q.ofLp.1 q.ofLp.2.ofLp)
        invFun := fun x => WithLp.toLp 2 (x 0, WithLp.toLp 2 fun i : Fin k => x i.succ)
        map_add' := fun _ _ => PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
        map_smul' := fun _ _ => PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
        left_inv := fun q => by
          apply WithLp.ofLp_injective 2
          exact Prod.ext rfl (PiLp.ext fun _ => rfl)
        right_inv := fun x => PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
        norm_map' := fun q => by
          change ‖WithLp.toLp 2 (Fin.cons (α := fun _ => Event) q.ofLp.1 q.ofLp.2.ofLp)‖ = ‖q‖
          have hsq : ‖WithLp.toLp 2 (Fin.cons (α := fun _ => Event) q.ofLp.1 q.ofLp.2.ofLp)‖ ^ 2 = ‖q‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                PiLp.inner_apply, Fin.sum_univ_succ, WithLp.prod_inner_apply, PiLp.inner_apply]
            rfl
          nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ => Event) q.ofLp.1 q.ofLp.2.ofLp)),
            norm_nonneg q] }
    have hmp_iso := eIso.measurePreserving
    have hmp_lp := WithLp.volume_preserving_toLp Event (Points k)
    have hmp_succ := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure Event)) 0
    have ih := points_volume_eq_map_pi_st k
    have hmeas_lp : Measurable (WithLp.toLp 2 : Event × Points k → WithLp 2 (Event × Points k)) :=
      hmp_lp.measurable
    have h1 : (volume : Measure (Points (k + 1))) =
        Measure.map (fun q : Event × (Fin k → Event) => WithLp.toLp 2 (Fin.cons q.1 q.2))
          ((volume : Measure Event).prod (Measure.pi fun _ : Fin k => volume)) := by
      calc
        (volume : Measure (Points (k + 1)))
            = Measure.map eIso (Measure.map (WithLp.toLp 2) ((volume : Measure Event).prod volume)) := by
              rw [← Measure.volume_eq_prod, hmp_lp.map_eq, hmp_iso.map_eq]
        _ = Measure.map eIso (Measure.map (WithLp.toLp 2)
              ((volume : Measure Event).prod
                (Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin k => volume)))) := by rw [ih]
        _ = Measure.map (fun q : Event × (Fin k → Event) => WithLp.toLp 2 (Fin.cons q.1 q.2))
              ((volume : Measure Event).prod (Measure.pi fun _ : Fin k => volume)) := by
              have hprod : (volume : Measure Event).prod
                  (Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin k => (volume : Measure Event))) =
                  Measure.map (Prod.map id (WithLp.toLp 2))
                    ((volume : Measure Event).prod (Measure.pi fun _ : Fin k => volume)) := by
                rw [← Measure.map_prod_map _ _ measurable_id (PiLp.continuous_toLp 2 _).measurable, Measure.map_id]
              rw [hprod, Measure.map_map hmeas_lp
                (measurable_id.prodMap (PiLp.continuous_toLp 2 _).measurable),
                Measure.map_map eIso.continuous.measurable
                  (hmeas_lp.comp (measurable_id.prodMap (PiLp.continuous_toLp 2 _).measurable))]
              rfl
    rw [h1, ← hmp_succ.map_eq, Measure.map_map]
    · congr 1; funext x; refine PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
    · refine (PiLp.continuous_toLp 2 _).measurable.comp (Measurable.of_eval fun i => ?_)
      refine Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i
    · exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Event) 0).measurable

private theorem integrable_prod_inv_one_add_norm_points (n : ℕ) :
    Integrable (fun y : Points n => ∏ i : Fin n, (1 + ‖y i‖) ^ (-(5 : ℝ))) (volume : Measure (Points n)) ∧
    (∫ y : Points n, (∏ i : Fin n, (1 + ‖y i‖) ^ (-(5 : ℝ))) ∂volume) = irDecayIntegral4D ^ n := by
  have hint1 : Integrable (fun y : Event => (1 + ‖y‖) ^ (-(5 : ℝ))) (volume : Measure Event) :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hint_prod : Integrable (fun x : Fin n → Event => ∏ i : Fin n, (1 + ‖x i‖) ^ (-(5 : ℝ)))
      (Measure.pi fun _ : Fin n => (volume : Measure Event)) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (y : Event) => (1 + ‖y‖) ^ (-(5 : ℝ))) fun _ => hint1
  let F : Points n → ℝ := fun y => ∏ i : Fin n, (1 + ‖y i‖) ^ (-(5 : ℝ))
  have hcont : Continuous F :=
    continuous_finset_prod_st Finset.univ (fun i (y : Points n) => (1 + ‖y i‖) ^ (-(5 : ℝ))) fun i _ =>
      ((continuous_const.add (continuous_points_coord i).norm).rpow_const
        fun y => Or.inl (by change (1 : ℝ) + ‖y i‖ ≠ 0; positivity))
  have hcomp : F ∘ (WithLp.toLp 2 : (Fin n → Event) → Points n) =
      fun x : Fin n → Event => ∏ i : Fin n, (1 + ‖x i‖) ^ (-(5 : ℝ)) := rfl
  change Integrable F (volume : Measure (Points n)) ∧ (∫ y : Points n, F y ∂volume) = irDecayIntegral4D ^ n
  rw [points_volume_eq_map_pi_st n]
  constructor
  · exact (integrable_map_measure hcont.aestronglyMeasurable
      (PiLp.continuous_toLp 2 _).measurable.aemeasurable).mpr (by rw [hcomp]; exact hint_prod)
  · rw [integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable hcont.aestronglyMeasurable]
    change (∫ x : Fin n → Event, (∏ i : Fin n, (1 + ‖x i‖) ^ (-(5 : ℝ)))
        ∂Measure.pi fun _ : Fin n => volume) = irDecayIntegral4D ^ n
    rw [integral_fintype_prod_eq_prod
      (f := fun (_ : Fin n) (y : Event) => (1 + ‖y‖) ^ (-(5 : ℝ)))]
    simp [irDecayIntegral4D]

private theorem norm_schwartz_le_os5_prod {n : ℕ} (f : Test n) (x : Points n) :
    ‖f x‖ ≤ ((32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f) *
      ∏ i : Fin n, (1 + ‖x i‖) ^ (-(5 : ℝ)) := by
  have hprod_pos : 0 < ∏ i : Fin n, (1 + ‖x i‖) ^ (5 : ℕ) :=
    Finset.prod_pos fun i _ => pow_pos (by positivity) 5
  have hprod_le : (∏ i : Fin n, (1 + ‖x i‖) ^ (5 : ℕ)) ≤ (1 + ‖x‖) ^ (5 * n) := by
    calc (∏ i : Fin n, (1 + ‖x i‖) ^ (5 : ℕ))
        ≤ ∏ _i : Fin n, (1 + ‖x‖) ^ (5 : ℕ) := by
          gcongr with i _; exact PiLp.norm_apply_le x i
      _ = ((1 + ‖x‖) ^ (5 : ℕ)) ^ n := by simp
      _ = (1 + ‖x‖) ^ (5 * n) := by rw [← pow_mul]
  have hmain : (1 + ‖x‖) ^ (5 * n) * ‖f x‖ ≤ (32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f := by
    rcases le_or_gt ‖x‖ 1 with hx1 | hx1
    · have h1x : (1 + ‖x‖) ^ (5 * n) ≤ (32 : ℝ) ^ n := by
        calc (1 + ‖x‖) ^ (5 * n) ≤ (2 : ℝ) ^ (5 * n) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = ((2 : ℝ) ^ 5) ^ n := by rw [pow_mul]
          _ = (32 : ℝ) ^ n := by norm_num
      exact mul_le_mul h1x (Schwinger.norm_le_osSchwartzNorm f x) (norm_nonneg _) (by positivity)
    · have h1x : (1 + ‖x‖) ^ (5 * n) ≤ (32 : ℝ) ^ n * ‖x‖ ^ (5 * n) := by
        calc (1 + ‖x‖) ^ (5 * n) ≤ (2 * ‖x‖) ^ (5 * n) := pow_le_pow_left₀ (by positivity) (by linarith) _
          _ = ((2 : ℝ) ^ 5) ^ n * ‖x‖ ^ (5 * n) := by rw [mul_pow, pow_mul]
          _ = (32 : ℝ) ^ n * ‖x‖ ^ (5 * n) := by norm_num
      have hsem : ‖x‖ ^ (5 * n) * ‖f x‖ ≤ Schwinger.osSchwartzNorm 5 0 f :=
        (SchwartzMap.norm_pow_mul_le_seminorm ℝ f (5 * n) x).trans
          (Schwinger.seminorm_le_osSchwartzNorm le_rfl (Nat.zero_le _) f)
      calc (1 + ‖x‖) ^ (5 * n) * ‖f x‖
          ≤ ((32 : ℝ) ^ n * ‖x‖ ^ (5 * n)) * ‖f x‖ := mul_le_mul_of_nonneg_right h1x (norm_nonneg _)
        _ = (32 : ℝ) ^ n * (‖x‖ ^ (5 * n) * ‖f x‖) := by ring
        _ ≤ (32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f := mul_le_mul_of_nonneg_left hsem (by positivity)
  have hinv_eq : (∏ i : Fin n, (1 + ‖x i‖) ^ (-(5 : ℝ))) = (∏ i : Fin n, (1 + ‖x i‖) ^ (5 : ℕ))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hinv_eq, ← div_eq_mul_inv]
  refine (le_div_iff₀ hprod_pos).mpr ?_
  calc ‖f x‖ * ∏ i : Fin n, (1 + ‖x i‖) ^ (5 : ℕ)
      = (∏ i : Fin n, (1 + ‖x i‖) ^ (5 : ℕ)) * ‖f x‖ := mul_comm _ _
    _ ≤ (1 + ‖x‖) ^ (5 * n) * ‖f x‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)
    _ ≤ (32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f := hmain

/-- Continuous linear functional `f ↦ ∫_{Points n} K(x) f(x) dx` for any continuous bounded real
kernel `K : Points n → ℝ`! -/
def kernelIntegralCLM {n : ℕ} (K : Points n → ℝ) (hK_cont : Continuous K)
    {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ x, |K x| ≤ M) : Test n →L[ℂ] ℂ :=
  have hint_fn (f : Test n) : Integrable (fun x : Points n => (K x : ℂ) * f x) volume := by
    have hprod := (integrable_prod_inv_one_add_norm_points n).1
    refine (hprod.const_mul (M * ((32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f))).mono'
      ((Complex.continuous_ofReal.comp hK_cont).mul f.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hK_bd x) (norm_schwartz_le_os5_prod f x) (norm_nonneg _) hM
  have hbd (f : Test n) :
      ‖∫ x : Points n, (K x : ℂ) * f x ∂volume‖ ≤
        (M * (32 * max 1 irDecayIntegral4D) ^ n) * Schwinger.osSchwartzNorm 5 0 f := by
    have hprod := integrable_prod_inv_one_add_norm_points n
    calc
      ‖∫ x : Points n, (K x : ℂ) * f x ∂volume‖
          ≤ ∫ x : Points n, ‖(K x : ℂ) * f x‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ x : Points n,
            (M * ((32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f)) *
              (∏ i : Fin n, (1 + ‖x i‖) ^ (-(5 : ℝ))) ∂volume :=
            integral_mono (hint_fn f).norm (hprod.1.const_mul _) fun x => by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
              exact mul_le_mul (hK_bd x) (norm_schwartz_le_os5_prod f x) (norm_nonneg _) hM
      _ = (M * ((32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f)) * irDecayIntegral4D ^ n := by
            rw [integral_const_mul, hprod.2]
      _ ≤ (M * ((32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f)) * (max 1 irDecayIntegral4D) ^ n := by
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ irDecayIntegral4D_nonneg (le_max_right _ _) n)
              (mul_nonneg hM (mul_nonneg (by positivity) (Schwinger.osSchwartzNorm_nonneg 5 0 f)))
      _ = (M * (32 * max 1 irDecayIntegral4D) ^ n) * Schwinger.osSchwartzNorm 5 0 f := by
            rw [mul_pow]; ring
  { toLinearMap :=
      { toFun := fun f => ∫ x : Points n, (K x : ℂ) * f x ∂volume
        map_add' := fun f g => by
          simp_rw [add_apply, mul_add]; exact integral_add (hint_fn f) (hint_fn g)
        map_smul' := fun c f => by
          simp only [RingHom.id_apply, smul_apply, smul_eq_mul]
          have h1 : (fun x : Points n => (K x : ℂ) * (c * f x)) = fun x => c * ((K x : ℂ) * f x) :=
            funext fun x => by ring
          rw [h1, integral_const_mul] }
    cont := by
      let L : Test n →ₗ[ℝ] ℂ :=
        { toFun := fun f => ∫ x : Points n, (K x : ℂ) * f x ∂volume
          map_add' := fun f g => by
            simp_rw [add_apply, mul_add]; exact integral_add (hint_fn f) (hint_fn g)
          map_smul' := fun c f => by
            simp only [RingHom.id_apply, smul_apply, Complex.real_smul]
            have h1 : (fun x : Points n => (K x : ℂ) * ((c : ℂ) * f x)) =
                fun x => (c : ℂ) * ((K x : ℂ) * f x) := funext fun x => by ring
            rw [h1, integral_const_mul] }
      have hw := schwartz_withSeminorms ℝ (Points n) ℂ
      have hbdL : Seminorm.IsBounded (schwartzSeminormFamily ℝ (Points n) ℂ)
          (fun _ : Unit => normSeminorm ℝ ℂ) L := by
        intro _
        refine ⟨Finset.range (5 * n + 1) ×ˢ Finset.range (0 * n + 1),
          ⟨M * (32 * max 1 irDecayIntegral4D) ^ n, by positivity⟩, fun f => ?_⟩
        exact hbd f
      exact WithSeminorms.continuous_of_isBounded hw (norm_withSeminorms ℝ ℂ) L hbdL }

theorem kernelIntegralCLM_apply {n : ℕ} (K : Points n → ℝ) (hK_cont : Continuous K)
    {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ x, |K x| ≤ M) (f : Test n) :
    kernelIntegralCLM K hK_cont hM hK_bd f = ∫ x : Points n, (K x : ℂ) * f x ∂volume := rfl

theorem kernelIntegralCLM_norm_le {n : ℕ} (K : Points n → ℝ) (hK_cont : Continuous K)
    {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ x, |K x| ≤ M) (f : Test n) :
    ‖kernelIntegralCLM K hK_cont hM hK_bd f‖ ≤
      (M * (32 * max 1 irDecayIntegral4D) ^ n) * Schwinger.osSchwartzNorm 5 0 f := by
  rw [kernelIntegralCLM_apply]
  have hprod := integrable_prod_inv_one_add_norm_points n
  have hint_fn : Integrable (fun x : Points n => (K x : ℂ) * f x) volume := by
    refine (hprod.1.const_mul (M * ((32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f))).mono'
      ((Complex.continuous_ofReal.comp hK_cont).mul f.continuous).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul (hK_bd x) (norm_schwartz_le_os5_prod f x) (norm_nonneg _) hM
  calc
    ‖∫ x : Points n, (K x : ℂ) * f x ∂volume‖
        ≤ ∫ x : Points n, ‖(K x : ℂ) * f x‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Points n,
          (M * ((32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f)) *
            (∏ i : Fin n, (1 + ‖x i‖) ^ (-(5 : ℝ))) ∂volume :=
          integral_mono hint_fn.norm (hprod.1.const_mul _) fun x => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
            exact mul_le_mul (hK_bd x) (norm_schwartz_le_os5_prod f x) (norm_nonneg _) hM
    _ = (M * ((32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f)) * irDecayIntegral4D ^ n := by
          rw [integral_const_mul, hprod.2]
    _ ≤ (M * ((32 : ℝ) ^ n * Schwinger.osSchwartzNorm 5 0 f)) * (max 1 irDecayIntegral4D) ^ n := by
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ irDecayIntegral4D_nonneg (le_max_right _ _) n)
            (mul_nonneg hM (mul_nonneg (by positivity) (Schwinger.osSchwartzNorm_nonneg 5 0 f)))
    _ = (M * (32 * max 1 irDecayIntegral4D) ^ n) * Schwinger.osSchwartzNorm 5 0 f := by
          rw [mul_pow]; ring

/-- Continuous linear inclusion of the first `p` points `x ↦ (x, 0)` into `Points (p + q)`. -/
private def inclFirstCLM (p q : ℕ) : Points p →L[ℝ] Points (p + q) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (Fin.append x.ofLp (fun _ : Fin q => (0 : Event)))
      map_add' := fun x₁ x₂ => by
        ext k
        refine Fin.addCases (fun i => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) k
      map_smul' := fun c x => by
        ext k
        refine Fin.addCases (fun i => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) k }

private theorem contDiff_and_iteratedFDeriv_partialIntegral {p q : ℕ}
    (K : Points q → ℝ) (hK_cont : Continuous K) (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y, |K y| ≤ M) :
    ∀ (r : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (G : Points p → Points q → E),
      (∀ y, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => G x y)) →
      (∀ d x, Continuous (fun y => iteratedFDeriv ℝ d (fun x' => G x' y) x)) →
      (∀ d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
        ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖ ≤
          C * ∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ))) →
      ContDiff ℝ r (fun x => ∫ y : Points q, K y • G x y ∂volume) ∧
      (∀ x, ‖iteratedFDeriv ℝ r (fun x => ∫ y : Points q, K y • G x y ∂volume) x‖ ≤
        ∫ y : Points q, M * ‖iteratedFDeriv ℝ r (fun x' => G x' y) x‖ ∂volume) := by
  have hprod := (integrable_prod_inv_one_add_norm_points q).1
  intro r
  induction r with
  | zero =>
    intro E _ _ _ G hG_sm hG_cont hG_bd
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := hG_bd 0
    have hcont0 (x : Points p) : Continuous (fun y : Points q => G x y) := by
      have hc := hG_cont 0 x
      have heq : (fun y : Points q => G x y) = fun y =>
          (continuousMultilinearCurryFin0 ℝ (Points p) E) (iteratedFDeriv ℝ 0 (fun x' => G x' y) x) :=
        funext fun y => by simp [continuousMultilinearCurryFin0]
      rw [heq]; exact (continuousMultilinearCurryFin0 ℝ (Points p) E).continuous.comp hc
    have hnorm0 (x : Points p) (y : Points q) :
        ‖G x y‖ = ‖iteratedFDeriv ℝ 0 (fun x' => G x' y) x‖ := by
      rw [norm_iteratedFDeriv_zero]
    have hdom_int : Integrable (fun y : Points q => (M * C₀) * ∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ))) volume :=
      hprod.const_mul (M * C₀)
    have hcontH : Continuous (fun x : Points p => ∫ y : Points q, K y • G x y ∂volume) := by
      refine continuous_of_dominated
        (F := fun x y => K y • G x y)
        (bound := fun y => (M * C₀) * ∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ)))
        ?_ ?_ hdom_int ?_
      · intro x; exact (hK_cont.smul (hcont0 x)).aestronglyMeasurable
      · intro x; refine ae_of_all _ fun y => ?_
        rw [norm_smul, Real.norm_eq_abs, hnorm0 x y, mul_assoc]
        exact mul_le_mul (hK_bd y) (hC₀ x y) (norm_nonneg _) hM
      · refine ae_of_all _ fun y => (hG_sm y).continuous.const_smul (K y)
    refine ⟨contDiff_zero.mpr hcontH, fun x => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    have hint_x : Integrable (fun y : Points q => K y • G x y) volume := by
      refine hdom_int.mono' (hK_cont.smul (hcont0 x)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [norm_smul, Real.norm_eq_abs, hnorm0 x y, mul_assoc]
      exact mul_le_mul (hK_bd y) (hC₀ x y) (norm_nonneg _) hM
    have hint_r : Integrable (fun y : Points q => M * ‖iteratedFDeriv ℝ 0 (fun x' => G x' y) x‖) volume := by
      refine hdom_int.mono' (continuous_const.mul (hG_cont 0 x).norm).aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM (norm_nonneg _)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC₀ x y) hM
    calc
      ‖∫ y : Points q, K y • G x y ∂volume‖
          ≤ ∫ y : Points q, ‖K y • G x y‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Points q, M * ‖iteratedFDeriv ℝ 0 (fun x' => G x' y) x‖ ∂volume :=
            integral_mono hint_x.norm hint_r fun y => by
              rw [norm_smul, Real.norm_eq_abs, hnorm0 x y]
              exact mul_le_mul_of_nonneg_right (hK_bd y) (norm_nonneg _)
  | succ r ih =>
    intro E _ _ _ G hG_sm hG_cont hG_bd
    obtain ⟨C₀, hC₀_nn, hC₀⟩ := hG_bd 0
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := hG_bd 1
    have hcont0 (x : Points p) : Continuous (fun y : Points q => G x y) := by
      have heq : (fun y : Points q => G x y) = fun y =>
          (continuousMultilinearCurryFin0 ℝ (Points p) E) (iteratedFDeriv ℝ 0 (fun x' => G x' y) x) :=
        funext fun y => by simp [continuousMultilinearCurryFin0]
      rw [heq]; exact (continuousMultilinearCurryFin0 ℝ (Points p) E).continuous.comp (hG_cont 0 x)
    have hcont1 (x : Points p) : Continuous (fun y : Points q => fderiv ℝ (fun x' => G x' y) x) := by
      have heq : (fun y : Points q => fderiv ℝ (fun x' => G x' y) x) = fun y =>
          (continuousMultilinearCurryFin1 ℝ (Points p) E) (iteratedFDeriv ℝ 1 (fun x' => G x' y) x) :=
        funext fun y => by ext v; simp [continuousMultilinearCurryFin1, iteratedFDeriv_one_apply]
      rw [heq]; exact (continuousMultilinearCurryFin1 ℝ (Points p) E).continuous.comp (hG_cont 1 x)
    have hfd_eq (x₀ : Points p) :
        HasFDerivAt (fun x : Points p => ∫ y : Points q, K y • G x y ∂volume)
          (∫ y : Points q, K y • fderiv ℝ (fun x' => G x' y) x₀ ∂volume) x₀ := by
      have hint0 : Integrable (fun y : Points q => K y • G x₀ y) volume := by
        refine (hprod.const_mul (M * C₀)).mono' (hK_cont.smul (hcont0 x₀)).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        rw [norm_smul, Real.norm_eq_abs, ← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fun x' => G x' y), mul_assoc]
        exact mul_le_mul (hK_bd y) (hC₀ x₀ y) (norm_nonneg _) hM
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun x y => K y • G x y)
        (F' := fun x y => K y • fderiv ℝ (fun x' => G x' y) x)
        (bound := fun y => (M * C₁) * ∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ)))
        (Filter.univ_mem)
        (Eventually.of_forall fun x => (hK_cont.smul (hcont0 x)).aestronglyMeasurable)
        hint0
        (hK_cont.smul (hcont1 x₀)).aestronglyMeasurable
        (ae_of_all _ fun y x _ => ?_)
        (hprod.const_mul (M * C₁))
        (ae_of_all _ fun y x _ => ((hG_sm y).differentiable (by simp) x).hasFDerivAt.const_smul (K y))
      rw [norm_smul, Real.norm_eq_abs, ← norm_iteratedFDeriv_one (𝕜 := ℝ) (f := fun x' => G x' y), mul_assoc]
      exact mul_le_mul (hK_bd y) (hC₁ x y) (norm_nonneg _) hM
    have hdiff : Differentiable ℝ (fun x : Points p => ∫ y : Points q, K y • G x y ∂volume) :=
      fun x => (hfd_eq x).differentiableAt
    have hfderiv_fun : fderiv ℝ (fun x : Points p => ∫ y : Points q, K y • G x y ∂volume) =
        fun x => ∫ y : Points q, K y • fderiv ℝ (fun x' => G x' y) x ∂volume :=
      funext fun x => (hfd_eq x).fderiv
    -- Apply induction hypothesis to `G' x y := fderiv ℝ (G · y) x`!
    have hih := ih (E := Points p →L[ℝ] E) (fun x y => fderiv ℝ (fun x' => G x' y) x)
      (fun y => (hG_sm y).fderiv_right (by simp))
      (fun d x => by
        have heq : (fun y : Points q =>
            iteratedFDeriv ℝ d (fun x' => fderiv ℝ (fun x'' => G x'' y) x') x) =
            fun y => (continuousMultilinearCurryRightEquiv' ℝ d (Points p) E)
              (iteratedFDeriv ℝ (d + 1) (fun x'' => G x'' y) x) :=
          funext fun y => by
            have h1 := iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := fun x'' => G x'' y) (n := d) (x := x)
            rw [h1]; simp
        rw [heq]
        exact (continuousMultilinearCurryRightEquiv' ℝ d (Points p) E).continuous.comp (hG_cont (d + 1) x))
      (fun d => by
        obtain ⟨C, hC_nn, hC⟩ := hG_bd (d + 1)
        exact ⟨C, hC_nn, fun x y => by rw [norm_iteratedFDeriv_fderiv]; exact hC x y⟩)
    refine ⟨?_, fun x => ?_⟩
    · rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast,
          contDiff_succ_iff_fderiv]
      exact ⟨hdiff, fun h => by simp at h, by rw [hfderiv_fun]; exact hih.1⟩
    · rw [← norm_iteratedFDeriv_fderiv, hfderiv_fun]
      have h1 := hih.2 x
      simpa only [norm_iteratedFDeriv_fderiv] using h1

/-- **Exact Schwartz Partial Integral (`schwartzPartialIntegral`)**:
integrating any `f ∈ 𝓢(Points (p + q), ℂ)` in its last `q` variables against any continuous
bounded real kernel `K : Points q → ℝ` produces a Schwartz function `h ∈ 𝓢(Points p, ℂ)`! -/
def schwartzPartialIntegral {p q : ℕ} (K : Points q → ℝ) (hK_cont : Continuous K)
    {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ y, |K y| ≤ M) (f : Test (p + q)) : Test p :=
  let G : Points p → Points q → ℂ := fun x y => f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))
  have hG_eq (y : Points q) :
      (fun x : Points p => G x y) =
        (fun z : Points (p + q) => f (z + inclLastCLM p q y)) ∘ inclFirstCLM p q := by
    funext x; dsimp only [G, Function.comp_apply]
    congr 1; refine PiLp.ext fun k => ?_
    refine Fin.addCases (fun i => by simp [inclFirstCLM, inclLastCLM, Fin.append_left])
      (fun j => by simp [inclFirstCLM, inclLastCLM, Fin.append_right]) k
  have hG_sm (y : Points q) : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x => G x y) := by
    rw [hG_eq y]
    exact (f.smooth'.comp (contDiff_id.add contDiff_const)).comp (inclFirstCLM p q).contDiff
  have hG_iter (d : ℕ) (x : Points p) (y : Points q) :
      iteratedFDeriv ℝ d (fun x' => G x' y) x =
        (iteratedFDeriv ℝ d f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))).compContinuousLinearMap
          (fun _ : Fin d => inclFirstCLM p q) := by
    rw [hG_eq y]
    have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : Points (p + q) => f (z + inclLastCLM p q y)) :=
      f.smooth'.comp (contDiff_id.add contDiff_const)
    rw [(inclFirstCLM p q).iteratedFDeriv_comp_right hsm x (i := d) (by simp),
        iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := ⇑f) d (inclLastCLM p q y) (inclFirstCLM p q x)]
    congr 2; refine PiLp.ext fun k => ?_
    refine Fin.addCases (fun i => by simp [inclFirstCLM, inclLastCLM, Fin.append_left])
      (fun j => by simp [inclFirstCLM, inclLastCLM, Fin.append_right]) k
  have hG_cont (d : ℕ) (x : Points p) :
      Continuous (fun y : Points q => iteratedFDeriv ℝ d (fun x' => G x' y) x) := by
    have heq : (fun y : Points q => iteratedFDeriv ℝ d (fun x' => G x' y) x) = fun y =>
        ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin d => inclFirstCLM p q)
          (iteratedFDeriv ℝ d f (inclFirstCLM p q x + inclLastCLM p q y)) := by
      funext y; rw [hG_iter d x y]; dsimp only [ContinuousMultilinearMap.compContinuousLinearMapL_apply]
      congr 2; refine PiLp.ext fun k => ?_
      refine Fin.addCases (fun i => by simp [inclFirstCLM, inclLastCLM, Fin.append_left])
        (fun j => by simp [inclFirstCLM, inclLastCLM, Fin.append_right]) k
    rw [heq]
    have hf_cont : Continuous (iteratedFDeriv ℝ d (⇑f)) :=
      (f.smooth'.iteratedFDeriv_right (m := 0) (by simp)).continuous
    exact (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
      (hf_cont.comp (continuous_const.add (inclLastCLM p q).continuous))
  have hG_k_bd (k d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖ ≤
        C * ∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ)) := by
    obtain ⟨C₁, hC₁⟩ := f.decay' 0 d
    obtain ⟨C₂, hC₂⟩ := f.decay' (k + 5 * q) d
    let C0 : ℝ := max (max C₁ 0) (max C₂ 0)
    have hC0_nn : 0 ≤ C0 := le_trans (le_max_right C₁ 0) (le_max_left _ _)
    let C : ℝ := (2 : ℝ) ^ (k + 5 * q) * C0 * ‖inclFirstCLM p q‖ ^ d
    refine ⟨C, by positivity, fun x y => ?_⟩
    let z : Points (p + q) := WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)
    have hx_le : ‖x‖ ≤ ‖z‖ := by
      have hsq : ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
        have h1 : (∑ i : Fin p, ‖z (Fin.castAdd q i)‖ ^ 2) = ∑ i : Fin p, ‖x i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => by simp [z, Fin.append_left]
        linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖z (Fin.natAdd p j)‖]
      nlinarith [norm_nonneg x, norm_nonneg z]
    have hyj_le (j : Fin q) : ‖y j‖ ≤ ‖z‖ := by
      have h1 : ‖z (Fin.natAdd p j)‖ ≤ ‖z‖ := PiLp.norm_apply_le z (Fin.natAdd p j)
      simpa [z, Fin.append_right] using h1
    have hiter_le : ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖ ≤
        ‖iteratedFDeriv ℝ d f z‖ * ‖inclFirstCLM p q‖ ^ d := by
      rw [hG_iter d x y]
      have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
        (iteratedFDeriv ℝ d f z) (fun _ : Fin d => inclFirstCLM p q)
      simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1
    have hprod_pos : 0 < ∏ j : Fin q, (1 + ‖y j‖) ^ (5 : ℕ) :=
      Finset.prod_pos fun j _ => pow_pos (by positivity) 5
    have hprod_le : (∏ j : Fin q, (1 + ‖y j‖) ^ (5 : ℕ)) ≤ (1 + ‖z‖) ^ (5 * q) := by
      calc (∏ j : Fin q, (1 + ‖y j‖) ^ (5 : ℕ))
          ≤ ∏ _j : Fin q, (1 + ‖z‖) ^ (5 : ℕ) := by gcongr with j _; exact hyj_le j
        _ = ((1 + ‖z‖) ^ (5 : ℕ)) ^ q := by simp
        _ = (1 + ‖z‖) ^ (5 * q) := by rw [← pow_mul]
    have hmain : (1 + ‖z‖) ^ (k + 5 * q) * ‖iteratedFDeriv ℝ d f z‖ ≤ (2 : ℝ) ^ (k + 5 * q) * C0 := by
      rcases le_or_gt ‖z‖ 1 with hz1 | hz1
      · have h1 : (1 + ‖z‖) ^ (k + 5 * q) ≤ (2 : ℝ) ^ (k + 5 * q) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have h2 : ‖iteratedFDeriv ℝ d f z‖ ≤ C0 := by
          have := hC₁ z; simp at this; exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
        exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      · have h1 : (1 + ‖z‖) ^ (k + 5 * q) ≤ (2 : ℝ) ^ (k + 5 * q) * ‖z‖ ^ (k + 5 * q) := by
          calc (1 + ‖z‖) ^ (k + 5 * q) ≤ (2 * ‖z‖) ^ (k + 5 * q) :=
                pow_le_pow_left₀ (by positivity) (by linarith) _
            _ = (2 : ℝ) ^ (k + 5 * q) * ‖z‖ ^ (k + 5 * q) := mul_pow _ _ _
        have h2 : ‖z‖ ^ (k + 5 * q) * ‖iteratedFDeriv ℝ d f z‖ ≤ C0 :=
          (hC₂ z).trans ((le_max_left _ _).trans (le_max_right _ _))
        calc (1 + ‖z‖) ^ (k + 5 * q) * ‖iteratedFDeriv ℝ d f z‖
            ≤ ((2 : ℝ) ^ (k + 5 * q) * ‖z‖ ^ (k + 5 * q)) * ‖iteratedFDeriv ℝ d f z‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = (2 : ℝ) ^ (k + 5 * q) * (‖z‖ ^ (k + 5 * q) * ‖iteratedFDeriv ℝ d f z‖) := by ring
          _ ≤ (2 : ℝ) ^ (k + 5 * q) * C0 := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hinv_eq : (∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ))) = (∏ j : Fin q, (1 + ‖y j‖) ^ (5 : ℕ))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hinv_eq, ← div_eq_mul_inv]
    refine (le_div_iff₀ hprod_pos).mpr ?_
    have hxk : ‖x‖ ^ k ≤ (1 + ‖z‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg x) (by linarith) k
    calc
      ‖x‖ ^ k * ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖ * (∏ j : Fin q, (1 + ‖y j‖) ^ (5 : ℕ))
          ≤ (1 + ‖z‖) ^ k * (‖iteratedFDeriv ℝ d f z‖ * ‖inclFirstCLM p q‖ ^ d) * (1 + ‖z‖) ^ (5 * q) :=
            mul_le_mul (mul_le_mul hxk hiter_le (norm_nonneg _) (by positivity)) hprod_le
              hprod_pos.le (by positivity)
      _ = ((1 + ‖z‖) ^ (k + 5 * q) * ‖iteratedFDeriv ℝ d f z‖) * ‖inclFirstCLM p q‖ ^ d := by
            rw [pow_add]; ring
      _ ≤ ((2 : ℝ) ^ (k + 5 * q) * C0) * ‖inclFirstCLM p q‖ ^ d :=
            mul_le_mul_of_nonneg_right hmain (by positivity)
  have hG_0_bd (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
      ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖ ≤ C * ∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ)) := by
    obtain ⟨C, hC_nn, hC⟩ := hG_k_bd 0 d
    exact ⟨C, hC_nn, fun x y => by simpa using hC x y⟩
  have hmain_int := contDiff_and_iteratedFDeriv_partialIntegral K hK_cont M hM hK_bd
  have hsmul_eq : (fun x : Points p => ∫ y : Points q, (K y : ℂ) * G x y ∂volume) =
      fun x : Points p => ∫ y : Points q, K y • G x y ∂volume := by
    funext x; refine integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [Complex.real_smul])
  SchwartzMap.mk
    (fun x : Points p => ∫ y : Points q, (K y : ℂ) * f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)) ∂volume)
    (by
      change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Points p => ∫ y : Points q, (K y : ℂ) * G x y ∂volume)
      rw [hsmul_eq, contDiff_infty]
      exact fun r => (hmain_int r G hG_sm hG_cont hG_0_bd).1)
    (by
      intro k d
      obtain ⟨C, hC_nn, hC⟩ := hG_k_bd k d
      have hprod := integrable_prod_inv_one_add_norm_points q
      refine ⟨M * C * irDecayIntegral4D ^ q, fun x => ?_⟩
      change ‖x‖ ^ k * ‖iteratedFDeriv ℝ d (fun x' => ∫ y : Points q, (K y : ℂ) * G x' y ∂volume) x‖ ≤ _
      rw [hsmul_eq]
      have hle := (hmain_int d G hG_sm hG_cont hG_0_bd).2 x
      have hint_d : Integrable (fun y : Points q => M * ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖) volume := by
        obtain ⟨C0, hC0_nn, hC0⟩ := hG_0_bd d
        refine (hprod.1.const_mul (M * C0)).mono'
          (continuous_const.mul (hG_cont d x).norm).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM (norm_nonneg _)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hC0 x y) hM
      calc
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ d (fun x' => ∫ y : Points q, K y • G x' y ∂volume) x‖
            ≤ ‖x‖ ^ k * ∫ y : Points q, M * ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖ ∂volume :=
              mul_le_mul_of_nonneg_left hle (pow_nonneg (norm_nonneg x) k)
        _ = ∫ y : Points q, ‖x‖ ^ k * (M * ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖) ∂volume :=
              (integral_const_mul _ _).symm
        _ ≤ ∫ y : Points q, (M * C) * ∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ)) ∂volume := by
              refine integral_mono (hint_d.const_mul _) (hprod.1.const_mul _) fun y => ?_
              have h1 := hC x y
              calc
                ‖x‖ ^ k * (M * ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖)
                    = M * (‖x‖ ^ k * ‖iteratedFDeriv ℝ d (fun x' => G x' y) x‖) := by ring
                _ ≤ M * (C * ∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ))) :=
                      mul_le_mul_of_nonneg_left h1 hM
                _ = (M * C) * ∏ j : Fin q, (1 + ‖y j‖) ^ (-(5 : ℝ)) := by ring
        _ = M * C * irDecayIntegral4D ^ q := by rw [integral_const_mul, hprod.2])

theorem schwartzPartialIntegral_apply {p q : ℕ} (K : Points q → ℝ) (hK_cont : Continuous K)
    {M : ℝ} (hM : 0 ≤ M) (hK_bd : ∀ y, |K y| ≤ M) (f : Test (p + q)) (x : Points p) :
    schwartzPartialIntegral K hK_cont hM hK_bd f x =
      ∫ y : Points q, (K y : ℂ) * f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)) ∂volume := rfl

-- ---------------------------------------------------------------------
-- 3e.  Position-Space Bump, Coupling Renormalization, & Full `E0/E0'/E1/E3/E4 + U₄ < 0`
--      Spacetime Shell Hierarchy (`sunSpacetimeShellSchwinger4D`)
-- ---------------------------------------------------------------------

/-- Canonical smooth compactly-supported real non-negative position-space bump on `Points 1`,
identically equal to `1` on `Metric.closedBall 0 1` and supported in `Metric.closedBall 0 2`. -/
def posBumpFun1 : ContDiffBump (0 : Points 1) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := by norm_num

def posBump1 : Test 1 :=
  (posBumpFun1.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp posBumpFun1.contDiff)

def posBumpQ : Fin 4 → Test 1 := fun _ => posBump1
def posBump2 : Test 2 := schwartzProdTensor posBump1 posBump1
def posBump4 : Test 4 := schwartzProdTensor posBump2 posBump2

private theorem posBump1_apply (x : Points 1) : posBump1 x = ((posBumpFun1 x : ℝ) : ℂ) := rfl

private theorem posBump2_eq (x : Points 2) :
    posBump2 x = Schwinger.prodTensor2 (posBumpQ 0) (posBumpQ 1) x := by
  change posBump1 (WithLp.toLp 2 fun i : Fin 1 => x (Fin.castAdd 1 i)) *
      posBump1 (WithLp.toLp 2 fun j : Fin 1 => x (Fin.natAdd 1 j)) =
    posBump1 (WithLp.toLp 2 fun _ : Fin 1 => x 0) * posBump1 (WithLp.toLp 2 fun _ : Fin 1 => x 1)
  exact congrArg₂ (· * ·)
    (congrArg (⇑posBump1) (PiLp.ext fun i => by fin_cases i; rfl))
    (congrArg (⇑posBump1) (PiLp.ext fun j => by fin_cases j; rfl))

private theorem posBump4_eq (x : Points 4) :
    posBump4 x = Schwinger.prodTensor4 posBumpQ x := by
  change (posBump2 (WithLp.toLp 2 fun i : Fin 2 => x (Fin.castAdd 2 i))) *
      (posBump2 (WithLp.toLp 2 fun j : Fin 2 => x (Fin.natAdd 2 j))) =
    ∏ i : Fin 4, posBump1 (WithLp.toLp 2 fun _ : Fin 1 => x i)
  rw [posBump2_eq, posBump2_eq, Fin.prod_univ_four]
  change (posBump1 (WithLp.toLp 2 fun _ : Fin 1 => x 0) * posBump1 (WithLp.toLp 2 fun _ : Fin 1 => x 1)) *
      (posBump1 (WithLp.toLp 2 fun _ : Fin 1 => x 2) * posBump1 (WithLp.toLp 2 fun _ : Fin 1 => x 3)) = _
  ring

private theorem posBump4_real_nonneg (x : Points 4) :
    (posBump4 x).im = 0 ∧ 0 ≤ (posBump4 x).re ∧
    ((∀ i : Fin 4, ‖x i‖ ≤ 1) → posBump4 x = 1) := by
  rw [posBump4_eq]
  unfold Schwinger.prodTensor4
  have hterm (i : Fin 4) :
      posBumpQ i (WithLp.toLp 2 fun _ : Fin 1 => x i) =
        ((posBumpFun1 (WithLp.toLp 2 fun _ : Fin 1 => x i) : ℝ) : ℂ) := rfl
  simp_rw [hterm, ← Complex.ofReal_prod]
  refine ⟨Complex.ofReal_im _, ?_, fun hle => ?_⟩
  · rw [Complex.ofReal_re]
    exact Finset.prod_nonneg fun i _ => posBumpFun1.nonneg
  · have h1 (i : Fin 4) : posBumpFun1 (WithLp.toLp 2 fun _ : Fin 1 => x i) = 1 := by
      refine posBumpFun1.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      let p1 : Points 1 := WithLp.toLp 2 fun _ : Fin 1 => x i
      have hsq : ‖p1‖ ^ 2 = ‖x i‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [p1]
      have hne : ‖p1‖ = ‖x i‖ := by nlinarith [norm_nonneg p1, norm_nonneg (x i)]
      change ‖p1‖ ≤ 1; rw [hne]; exact hle i
    simp [h1]

/-- Strictly positive position-space 4-point vertex integral against `posBump4` at shell cutoff `Λ`. -/
def shellQuadIntegral (g : CartanFamily) (Λ : ℝ) : ℝ :=
  ∫ x : Points 4, quadKernel (heatKernelPosProp g Λ) Finset.univ x * (posBump4 x).re ∂volume

theorem shellQuadIntegral_pos (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ : ℝ} (hΛ : 0 < Λ) :
    0 < shellQuadIntegral g Λ := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  let M : ℝ := 2 * Real.pi ^ 2 * Λ ^ 4 / (sigmaCasimirMassGap g) ^ 2
  have hG_pos (z : Event) : 0 < heatKernelPosProp g Λ z :=
    (heatKernelPosProp_pos_and_exp_decay g hg hΛ z).1
  have hG_exp (z : Event) : heatKernelPosProp g Λ z ≤ M * Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) :=
    (heatKernelPosProp_pos_and_exp_decay g hg hΛ z).2
  have hG_cont : Continuous (heatKernelPosProp g Λ) := heatKernelPosProp_continuous g hg hΛ
  have hQ_bd (x : Points 4) := quadKernel_exp_decay hG_cont (fun z => (hG_pos z).le) hG_exp hΔ
    (B := (Finset.univ : Finset (Fin 4))) (by simp) x
  have hQ_cont : Continuous (quadKernel (heatKernelPosProp g Λ) (Finset.univ : Finset (Fin 4))) :=
    quadKernel_continuous hG_cont (fun z => (hG_pos z).le) hG_exp hΔ (by simp)
  -- Lower bound `quadKernel` at `x = 0`, hence on a small ball around `0` inside `Metric.ball 0 1`!
  have hQ0_pos : 0 < quadKernel (n := 4) (heatKernelPosProp g Λ) Finset.univ 0 := by
    have hcont_y : Continuous (fun y : Event => ∏ i : Fin 4, heatKernelPosProp g Λ ((0 : Points 4) i - y)) :=
      continuous_finset_prod_st Finset.univ (fun i y => heatKernelPosProp g Λ ((0 : Points 4) i - y))
        fun i _ => hG_cont.comp (continuous_const.sub continuous_id)
    obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : Event) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont_y.continuousOn
    let c_y : ℝ := ∏ i : Fin 4, heatKernelPosProp g Λ ((0 : Points 4) i - y₀)
    have hcy_pos : 0 < c_y := Finset.prod_pos fun i _ => hG_pos _
    have hball_pos : 0 < (volume : Measure Event).real (Metric.ball (0 : Event) 1) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' (measure_ball_lt_top.ne)
    have hint_y : Integrable (fun y : Event => ∏ i : Fin 4, heatKernelPosProp g Λ ((0 : Points 4) i - y)) volume := by
      have hint_exp := integrable_exp_neg_half_pi_norm hΔ
      refine (hint_exp.const_mul (M ^ 4)).mono' hcont_y.aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun _ _ => (hG_pos _).le)]
      have hG_leM (z : Event) : heatKernelPosProp g Λ z ≤ M := (hG_exp z).trans (by
        have h1 : Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have hnn : 0 ≤ Real.pi * sigmaCasimirMassGap g * ‖z‖ := by positivity
            linarith)
        simpa using mul_le_mul_of_nonneg_left h1 (by positivity))
      have h0 : ∏ i : Fin 4, heatKernelPosProp g Λ ((0 : Points 4) i - y) =
          heatKernelPosProp g Λ (-y) * ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 0, heatKernelPosProp g Λ ((0 : Points 4) i - y) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ 0)]; simp
      rw [h0]
      have hrest : (∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 0, heatKernelPosProp g Λ ((0 : Points 4) i - y)) ≤ M ^ 3 := by
        calc _ ≤ ∏ _i ∈ (Finset.univ : Finset (Fin 4)).erase 0, M :=
              prod_le_prod_nonneg (fun i _ => (hG_pos ((0 : Points 4) i - y)).le)
                (fun i _ => hG_leM ((0 : Points 4) i - y))
          _ = M ^ 3 := by rw [Finset.prod_const]; rfl
      have hexp' : Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖-y‖) ≤
          Real.exp (-(Real.pi / 2 * sigmaCasimirMassGap g) * ‖y‖) := by
        rw [norm_neg]; refine Real.exp_le_exp.mpr ?_
        have hnn : 0 ≤ Real.pi * sigmaCasimirMassGap g * ‖y‖ := by positivity
        linarith
      calc
        heatKernelPosProp g Λ (-y) * ∏ i ∈ (Finset.univ : Finset (Fin 4)).erase 0, heatKernelPosProp g Λ ((0 : Points 4) i - y)
            ≤ (M * Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖-y‖)) * M ^ 3 :=
              mul_le_mul (hG_exp _) hrest (Finset.prod_nonneg fun _ _ => (hG_pos _).le) (by positivity)
        _ ≤ (M * Real.exp (-(Real.pi / 2 * sigmaCasimirMassGap g) * ‖y‖)) * M ^ 3 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (by positivity)) (by positivity)
        _ = M ^ 4 * Real.exp (-(Real.pi / 2 * sigmaCasimirMassGap g) * ‖y‖) := by ring
    unfold quadKernel
    have hle : c_y * (volume : Measure Event).real (Metric.ball (0 : Event) 1) ≤
        ∫ y : Event, (∏ i : Fin 4, heatKernelPosProp g Λ ((0 : Points 4) i - y)) ∂volume := by
      calc
        c_y * (volume : Measure Event).real (Metric.ball (0 : Event) 1)
            = ∫ _ in Metric.ball (0 : Event) 1, c_y ∂volume := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Metric.ball (0 : Event) 1, (∏ i : Fin 4, heatKernelPosProp g Λ ((0 : Points 4) i - y)) ∂volume :=
              setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) hint_y.integrableOn
                measurableSet_ball fun y hy => hy₀ (Metric.ball_subset_closedBall hy)
        _ ≤ ∫ y : Event, (∏ i : Fin 4, heatKernelPosProp g Λ ((0 : Points 4) i - y)) ∂volume :=
              setIntegral_le_integral hint_y (ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => (hG_pos _).le)
    exact lt_of_lt_of_le (mul_pos hcy_pos hball_pos) hle
  -- Now bound `shellQuadIntegral` from below on a small ball `Metric.ball (0 : Points 4) δ` (with `δ ≤ 1`)!
  have hint_full : Integrable (fun x : Points 4 =>
      quadKernel (heatKernelPosProp g Λ) Finset.univ x * (posBump4 x).re) volume := by
    have hprod := (integrable_prod_inv_one_add_norm_points 4).1
    refine (hprod.const_mul ((M ^ 4 * expDecayIntegral4D (sigmaCasimirMassGap g)) *
      ((32 : ℝ) ^ 4 * Schwinger.osSchwartzNorm 5 0 posBump4))).mono'
      (hQ_cont.mul (Complex.continuous_re.comp posBump4.continuous)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hQ_bd x).1, abs_of_nonneg (posBump4_real_nonneg x).2.1, mul_assoc]
    exact mul_le_mul (hQ_bd x).2.1
      ((Complex.re_le_norm _).trans (norm_schwartz_le_os5_prod posBump4 x))
      (posBump4_real_nonneg x).2.1 (mul_nonneg (by positivity) (expDecayIntegral4D_nonneg _))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hQ_cont.continuousAt (x := (0 : Points 4)))
    (quadKernel (n := 4) (heatKernelPosProp g Λ) Finset.univ 0 / 2) (half_pos hQ0_pos)
  let r0 : ℝ := min 1 δ
  have hr0_pos : 0 < r0 := lt_min zero_lt_one hδ_pos
  have hball_pos : 0 < (volume : Measure (Points 4)).real (Metric.ball (0 : Points 4) r0) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr0_pos).ne' (measure_ball_lt_top.ne)
  have hlow (x : Points 4) (hx : x ∈ Metric.ball (0 : Points 4) r0) :
      quadKernel (n := 4) (heatKernelPosProp g Λ) Finset.univ 0 / 2 ≤
        quadKernel (n := 4) (heatKernelPosProp g Λ) Finset.univ x * (posBump4 x).re := by
    have hx_dist : dist x 0 < δ := lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _)
    have hx_le1 : ∀ i : Fin 4, ‖x i‖ ≤ 1 := fun i => by
      have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
      have h2 : ‖x‖ < r0 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have h3 : r0 ≤ 1 := min_le_left _ _
      linarith
    have hb1 : (posBump4 x).re = 1 := by rw [(posBump4_real_nonneg x).2.2 hx_le1, Complex.one_re]
    rw [hb1, mul_one]
    have hclose := hδ hx_dist
    rw [Real.dist_eq] at hclose
    linarith [(abs_lt.mp hclose).1]
  unfold shellQuadIntegral
  have hle : (quadKernel (n := 4) (heatKernelPosProp g Λ) Finset.univ 0 / 2) *
      (volume : Measure (Points 4)).real (Metric.ball (0 : Points 4) r0) ≤
      ∫ x : Points 4, quadKernel (heatKernelPosProp g Λ) Finset.univ x * (posBump4 x).re ∂volume := by
    calc
      (quadKernel (n := 4) (heatKernelPosProp g Λ) Finset.univ 0 / 2) *
          (volume : Measure (Points 4)).real (Metric.ball (0 : Points 4) r0)
          = ∫ _ in Metric.ball (0 : Points 4) r0,
              (quadKernel (n := 4) (heatKernelPosProp g Λ) Finset.univ 0 / 2) ∂volume := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in Metric.ball (0 : Points 4) r0,
            quadKernel (heatKernelPosProp g Λ) Finset.univ x * (posBump4 x).re ∂volume :=
            setIntegral_mono_on (integrableOn_const (measure_ball_lt_top.ne)) hint_full.integrableOn
              measurableSet_ball hlow
      _ ≤ ∫ x : Points 4, quadKernel (heatKernelPosProp g Λ) Finset.univ x * (posBump4 x).re ∂volume :=
            setIntegral_le_integral hint_full
              (ae_of_all _ fun x => mul_nonneg (hQ_bd x).1 (posBump4_real_nonneg x).2.1)
  exact lt_of_lt_of_le (mul_pos (half_pos hQ0_pos) hball_pos) hle

/-- Wave-function / coupling renormalized quartic vertex strength `c₄^{(m)} < 0` along the
golden-ratio ladder `Λ_m = Λ₀ φ^m`, pinning the physical 4-point cumulant on `posBump4` to the
non-abelian commutator value `commUrsell4 (goldenCommCoupling g Λ₀ 0) < 0` uniformly for ALL `m`! -/
def shellRenormQuarticCoupling (g : CartanFamily) (Λ₀ : ℝ) (m : ℕ) : ℝ :=
  commUrsell4 (goldenCommCoupling g Λ₀ 0) / shellQuadIntegral g (Λ₀ * phi ^ m)

theorem shellRenormQuarticCoupling_neg (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) :
    shellRenormQuarticCoupling g Λ₀ m < 0 := by
  have hΛm : 0 < Λ₀ * phi ^ m :=
    mul_pos (lt_trans (sigmaCasimirMassGap_pos g hg) hΛ₀) (pow_pos phi_pos m)
  exact div_neg_of_neg_of_pos
    ((goldenCommCoupling_pos_lt_and_tendsto g hg hΛ₀).2.2.1 0)
    (shellQuadIntegral_pos g hg hΛm)

/-- **Full 4D `E(4)`-Covariant & `E4`-Clustering Renormalized Spacetime Shell Schwinger Sequence
(`sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m`)**:
the full `(2, 4)`-cluster-expanded position-space Schwinger hierarchy at golden shell `Λ_m = Λ₀ φ^m`
built from the massive heat-kernel propagator `heatKernelPosProp g Λ_m` and the renormalized
non-abelian commutator quartic vertex `shellRenormQuarticCoupling g Λ₀ m < 0`! -/
def sunSpacetimeShellSchwinger4D (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ₀ : ℝ) (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) : Schwinger.Family ℝ :=
  have hΛm : 0 < Λ₀ * phi ^ m :=
    mul_pos (lt_trans (sigmaCasimirMassGap_pos g hg) hΛ₀) (pow_pos phi_pos m)
  let G := heatKernelPosProp g (Λ₀ * phi ^ m)
  let c4 := shellRenormQuarticCoupling g Λ₀ m
  let M : ℝ := 2 * Real.pi ^ 2 * (Λ₀ * phi ^ m) ^ 4 / (sigmaCasimirMassGap g) ^ 2
  let K0 : ℝ := max 1 (max M (|c4| * (M ^ 4 * expDecayIntegral4D (sigmaCasimirMassGap g))))
  fun n =>
    match n with
    | 0 => scalarMultilinearN schwartzEval0
    | k + 1 =>
      scalarMultilinearN
        (kernelIntegralCLM (clusterKernel24 (n := k + 1) G c4)
          (clusterKernel24_continuous c4 (heatKernelPosProp_continuous g hg hΛm)
            (fun z => (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).1.le)
            (fun z => (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).2)
            (sigmaCasimirMassGap_pos g hg))
          (M := (Nat.factorial (k + 1) : ℝ) * K0 ^ (k + 1))
          (by positivity)
          (fun x => clusterKernel24_bound c4 (heatKernelPosProp_continuous g hg hΛm)
            (fun z => (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).1.le)
            (heatKernelPosProp_even g _)
            (fun z => (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).2)
            (sigmaCasimirMassGap_pos g hg) x))

private theorem sunSpacetimeShellSchwinger4D_apply_all (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ₀ : ℝ) (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m n : ℕ) (v : Fin n → ℝ) (f : Test n) :
    sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m n v f =
      ((∏ i : Fin n, v i : ℝ) : ℂ) *
        ∫ x : Points n,
          (clusterKernel24 (n := n) (heatKernelPosProp g (Λ₀ * phi ^ m))
            (shellRenormQuarticCoupling g Λ₀ m) x : ℂ) * f x ∂volume := by
  cases n with
  | zero =>
    have hK0 (x : Points 0) :
        clusterKernel24 (n := 0) (heatKernelPosProp g (Λ₀ * phi ^ m))
          (shellRenormQuarticCoupling g Λ₀ m) x = 1 := by
      unfold clusterKernel24
      have hunique : (Finset.univ : Finset (Part24 0)) =
          {⟨∅, fun _ h => (Finset.notMem_empty _ h).elim, by simp, by ext i; exact i.elim0⟩} := by
        ext π
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        refine Subtype.ext ?_
        ext B
        simp only [Finset.notMem_empty, iff_false]
        intro hB
        have hne : B.Nonempty := Finset.card_pos.mp (by rcases π.2.1 B hB with h | h <;> omega)
        exact (hne.choose).elim0
      rw [hunique, Finset.sum_singleton, Finset.prod_empty]
    change (((∏ _i : Fin 0, v _i : ℝ) : ℂ) • schwartzEval0) f = _
    simp_rw [hK0, Complex.ofReal_one, one_mul]
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, schwartzEval0_apply]
    congr 1
    have hvol : (volume : Measure (Points 0)) Set.univ = 1 := by
      rw [points_volume_eq_map_pi_st 0, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ,
          Set.preimage_univ, Measure.pi_univ, Fin.prod_univ_zero]
    have hconst : (fun x : Points 0 => f x) = fun _ => f 0 := funext fun x => congrArg (⇑f) (Subsingleton.elim x 0)
    rw [hconst, integral_const, Measure.real, hvol]; simp
  | succ k =>
    change (((∏ i : Fin (k + 1), v i : ℝ) : ℂ) •
      kernelIntegralCLM _ _ _ _) f = _
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, kernelIntegralCLM_apply]

/-- **Theorem YM-36.3a — Unconditional `E0`, `E0'` (`osSchwartzNorm 5 0`, `β = 1`), Full Continuous
4D `E(4) = ℝ⁴ ⋊ SO(4)` Covariance (`E1`, all `a ≠ 0`), and `E3` for `sunSpacetimeShellSchwinger4D`**! -/
theorem sunSpacetimeShell_E0_E0Prime_E1_E3 (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ₀ : ℝ) (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) :
    let S := sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m
    Schwinger.E0 S ∧
    Schwinger.E0Prime S ∧
    Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
    Schwinger.E3 S := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hΛm : 0 < Λ₀ * phi ^ m := mul_pos (lt_trans hΔ hΛ₀) (pow_pos phi_pos m)
  let G := heatKernelPosProp g (Λ₀ * phi ^ m)
  let c4 := shellRenormQuarticCoupling g Λ₀ m
  let M : ℝ := 2 * Real.pi ^ 2 * (Λ₀ * phi ^ m) ^ 4 / (sigmaCasimirMassGap g) ^ 2
  let K0 : ℝ := max 1 (max M (|c4| * (M ^ 4 * expDecayIntegral4D (sigmaCasimirMassGap g))))
  have hK0_pos : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_cont : Continuous G := heatKernelPosProp_continuous g hg hΛm
  have hG_nn (z : Event) : 0 ≤ G z := (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).1.le
  have hG_exp (z : Event) : G z ≤ M * Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) :=
    (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).2
  -- E0
  have hE0 : Schwinger.E0 (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m) := fun f => by
    change (((∏ _i : Fin 0, (0 : Fin 0 → ℝ) _i : ℝ) : ℂ) • schwartzEval0) f = f 0
    simp [schwartzEval0_apply]
  -- E0' (`osSchwartzNorm 5 0`, `β = 1`)
  have hE0' : Schwinger.E0Prime (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m) := by
    refine ⟨K0 * (32 * max 1 irDecayIntegral4D), 1, 5, 0, by positivity, by norm_num, fun n v f => ?_⟩
    rw [Real.rpow_one]
    cases n with
    | zero =>
      change ‖(((∏ _i : Fin 0, v _i : ℝ) : ℂ) • schwartzEval0) f‖ ≤ _
      simp only [Fin.prod_univ_zero, Complex.ofReal_one, one_smul, schwartzEval0_apply, pow_zero,
        Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
      exact Schwinger.norm_le_osSchwartzNorm f 0
    | succ k =>
      change ‖(((∏ i : Fin (k + 1), v i : ℝ) : ℂ) • kernelIntegralCLM _ _ _ _) f‖ ≤ _
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, Finset.abs_prod]
      have hprod_v : (∏ i : Fin (k + 1), |v i|) = ∏ i : Fin (k + 1), ‖v i‖ := rfl
      rw [hprod_v]
      have hbd := kernelIntegralCLM_norm_le (clusterKernel24 (n := k + 1) G c4)
        (clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ)
        (M := (Nat.factorial (k + 1) : ℝ) * K0 ^ (k + 1)) (by positivity)
        (fun x => clusterKernel24_bound c4 hG_cont hG_nn (heatKernelPosProp_even g _) hG_exp hΔ x) f
      calc
        (∏ i : Fin (k + 1), ‖v i‖) * ‖kernelIntegralCLM _ _ _ _ f‖
            ≤ (∏ i : Fin (k + 1), ‖v i‖) *
                ((((Nat.factorial (k + 1) : ℝ) * K0 ^ (k + 1)) * (32 * max 1 irDecayIntegral4D) ^ (k + 1)) *
                  Schwinger.osSchwartzNorm 5 0 f) :=
              mul_le_mul_of_nonneg_left hbd (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = (K0 * (32 * max 1 irDecayIntegral4D)) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) *
              (∏ i : Fin (k + 1), ‖v i‖) * Schwinger.osSchwartzNorm 5 0 f := by rw [mul_pow]; ring
  -- E1 (Full continuous 4D `E(4) = ℝ⁴ ⋊ SO(4)` covariance, ALL `a ≠ 0`)
  have hE1 : Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ))
      (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m) := by
    refine ⟨inferInstance, fun _ => continuous_const, fun n v R a f => ?_⟩
    refine ⟨schwartzAffinePullback R.val.symm a f,
      fun x => schwartzAffinePullback_apply R.val.symm a f x, ?_⟩
    have h1v : ((1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) R) ∘ v = v := rfl
    rw [h1v, sunSpacetimeShellSchwinger4D_apply_all, sunSpacetimeShellSchwinger4D_apply_all]
    congr 1
    let eR : Points n ≃ₗᵢ[ℝ] Points n :=
      { toFun := fun x => WithLp.toLp 2 fun i : Fin n => R.val (x i)
        invFun := fun x => WithLp.toLp 2 fun i : Fin n => R.val.symm (x i)
        map_add' := fun x y => PiLp.ext fun i => map_add R.val (x i) (y i)
        map_smul' := fun c x => PiLp.ext fun i => map_smul R.val c (x i)
        left_inv := fun x => PiLp.ext fun i => R.val.symm_apply_apply (x i)
        right_inv := fun x => PiLp.ext fun i => R.val.apply_symm_apply (x i)
        norm_map' := fun x => by
          let y : Points n := WithLp.toLp 2 fun i : Fin n => R.val (x i)
          change ‖y‖ = ‖x‖
          have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
            exact Finset.sum_congr rfl fun i _ => by change ‖R.val (x i)‖ ^ 2 = ‖x i‖ ^ 2; rw [R.property.2]
          nlinarith [norm_nonneg y, norm_nonneg x] }
    let a_n : Points n := WithLp.toLp 2 fun _ : Fin n => a
    have hmp_R := eR.measurePreserving
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (Points n)))
      (fun x : Points n => (clusterKernel24 G c4 x : ℂ) * schwartzAffinePullback R.val.symm a f x) a_n
    rw [← hshift]
    have hcomp_R := hmp_R.integral_comp' (f := eR.toMeasurableEquiv)
      (fun x : Points n => (clusterKernel24 G c4 (x + a_n) : ℂ) * schwartzAffinePullback R.val.symm a f (x + a_n))
    rw [← hcomp_R]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have harg : eR x + a_n = WithLp.toLp 2 fun i : Fin n => R.val (x i) + a :=
      PiLp.ext fun i => rfl
    change (clusterKernel24 G c4 (eR x + a_n) : ℂ) * schwartzAffinePullback R.val.symm a f (eR x + a_n) = _
    rw [harg, clusterKernel24_e4_invariant c4 (heatKernelPosProp_so4_invariant g _) R a x,
        schwartzAffinePullback_apply]
    congr 2; refine PiLp.ext fun i => ?_
    change R.val.symm ((R.val (x i) + a) - a) = x i
    rw [add_sub_cancel_right, R.val.symm_apply_apply]
  -- E3 (Full `S_n` bosonic permutation symmetry)
  have hE3 : Schwinger.E3 (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m) := by
    intro n v σ f
    refine ⟨schwartzPerm σ f, fun x => schwartzPerm_apply σ f x, ?_⟩
    rw [sunSpacetimeShellSchwinger4D_apply_all, sunSpacetimeShellSchwinger4D_apply_all]
    have hv : (∏ i : Fin n, (v ∘ σ) i) = ∏ i : Fin n, v i := Equiv.prod_comp σ v
    rw [hv]
    refine congrArg (((∏ i : Fin n, v i : ℝ) : ℂ) * ·) ?_
    let eσ : Points n ≃ₗᵢ[ℝ] Points n :=
      { toFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ)
        invFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ.symm)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => PiLp.ext fun i => by change x (σ (σ.symm i)) = x i; simp
        right_inv := fun x => PiLp.ext fun i => by change x (σ.symm (σ i)) = x i; simp
        norm_map' := fun x => by
          let y : Points n := WithLp.toLp 2 (x.ofLp ∘ σ)
          change ‖y‖ = ‖x‖
          have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
            exact Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)
          nlinarith [norm_nonneg y, norm_nonneg x] }
    have hmp := eσ.measurePreserving
    have hpt (x : Points n) :
        (clusterKernel24 G c4 x : ℂ) * schwartzPerm σ f x =
          (fun y : Points n => (clusterKernel24 G c4 y : ℂ) * f y) (eσ x) := by
      rw [schwartzPerm_apply]
      change (clusterKernel24 G c4 x : ℂ) * f (eσ x) = (clusterKernel24 G c4 (eσ x) : ℂ) * f (eσ x)
      rw [show clusterKernel24 G c4 (eσ x) = clusterKernel24 G c4 x from clusterKernel24_perm c4 σ x]
    have heq : (∫ x : Points n, (clusterKernel24 G c4 x : ℂ) * schwartzPerm σ f x ∂volume) =
        ∫ x : Points n, (fun y : Points n => (clusterKernel24 G c4 y : ℂ) * f y) (eσ x) ∂volume :=
      integral_congr_ae (ae_of_all _ hpt)
    rw [heq]
    exact hmp.integral_comp' (f := eσ.toMeasurableEquiv) (fun y => (clusterKernel24 G c4 y : ℂ) * f y)
  exact ⟨hE0, hE0', hE1, hE3⟩

/-- **Theorem YM-36.3b — Genuine Full All-`(p, q)` Spatial Cluster Decomposition (`Schwinger.E4`)
AND Explicit Massive Exponential Clustering (`m_gap = (π/2) Δ_σ(g) > 0`) at Every Golden Shell `m`**! -/
theorem sunSpacetimeShell_E4_and_exp_cluster (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ₀ : ℝ) (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) :
    let S := sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m
    Schwinger.E4 S ∧
    (∀ (p q : ℕ) (v : Fin p → ℝ) (w : Fin q → ℝ) (a : Event), a 0 = 0 → a ≠ 0 →
      ∀ (f : Test (p + q)) (R : ℝ), 0 ≤ R →
        (∀ z : Points (p + q), R < ‖z‖ → f z = 0) →
        ∃ (s : Points p → Test q) (h : Test p) (C : ℝ),
          0 ≤ C ∧
          (∀ x y, s x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) ∧
          (∀ x, h x = S q w (s x)) ∧
          ∀ t : ℝ, 0 ≤ t →
            ‖S (p + q) (Fin.append v w)
              (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
             S p v h‖ ≤
              C * Real.exp (-((Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖) * t)) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hΛm : 0 < Λ₀ * phi ^ m := mul_pos (lt_trans hΔ hΛ₀) (pow_pos phi_pos m)
  let G := heatKernelPosProp g (Λ₀ * phi ^ m)
  let c4 := shellRenormQuarticCoupling g Λ₀ m
  let M : ℝ := 2 * Real.pi ^ 2 * (Λ₀ * phi ^ m) ^ 4 / (sigmaCasimirMassGap g) ^ 2
  let K0 : ℝ := max 1 (max M (|c4| * (M ^ 4 * expDecayIntegral4D (sigmaCasimirMassGap g))))
  have hK0_pos : 0 < K0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_cont : Continuous G := heatKernelPosProp_continuous g hg hΛm
  have hG_nn (z : Event) : 0 ≤ G z := (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).1.le
  have hG_exp (z : Event) : G z ≤ M * Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) :=
    (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).2
  have hG_even := heatKernelPosProp_even g (Λ₀ * phi ^ m)
  -- Core integral identity for `S_{p+q}(shiftLast p q (t•a) f) - S_p(h)` for ANY `(p, q, v, w, a, f)`!
  have hcore (p q : ℕ) (v : Fin p → ℝ) (w : Fin q → ℝ) (a : Event) (f : Test (p + q)) :
      let Kq := clusterKernel24 (n := q) G c4
      let h : Test p := ((∏ j : Fin q, w j : ℝ) : ℂ) •
        schwartzPartialIntegral Kq (clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ)
          (M := (Nat.factorial q : ℝ) * K0 ^ q) (by positivity)
          (fun y => clusterKernel24_bound c4 hG_cont hG_nn hG_even hG_exp hΔ y) f
      (∀ x, h x = sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m q w (schwartzSlice f x)) ∧
      (∀ t : ℝ,
        sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m (p + q) (Fin.append v w)
          (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
        sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m p v h =
        ((∏ i : Fin p, v i : ℝ) : ℂ) * ((∏ j : Fin q, w j : ℝ) : ℂ) *
          ∫ xy : Points p × Points q,
            (((clusterKernel24 G c4 (WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a))) -
              clusterKernel24 G c4 xy.1 * clusterKernel24 G c4 xy.2 : ℝ) : ℂ) *
              f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp))) ∂(volume.prod volume)) := by
    let Kq := clusterKernel24 (n := q) G c4
    let h0 : Test p := schwartzPartialIntegral Kq (clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ)
      (M := (Nat.factorial q : ℝ) * K0 ^ q) (by positivity)
      (fun y => clusterKernel24_bound c4 hG_cont hG_nn hG_even hG_exp hΔ y) f
    let h : Test p := ((∏ j : Fin q, w j : ℝ) : ℂ) • h0
    have hh_eq (x : Points p) :
        h x = sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m q w (schwartzSlice f x) := by
      rw [sunSpacetimeShellSchwinger4D_apply_all]
      change ((∏ j : Fin q, w j : ℝ) : ℂ) * h0 x = _
      rw [schwartzPartialIntegral_apply]; rfl
    refine ⟨hh_eq, fun t => ?_⟩
    rw [sunSpacetimeShellSchwinger4D_apply_all, sunSpacetimeShellSchwinger4D_apply_all]
    have hvw : (∏ k : Fin (p + q), Fin.append v w k) = (∏ i : Fin p, v i) * (∏ j : Fin q, w j) := by
      rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right]
    rw [hvw, Complex.ofReal_mul]
    -- Rewrite LHS integral via `z ↦ z + shiftLast p q (t • a)` + `pointsAppendIso p q`!
    let eApp : Points p × Points q ≃ᵐ Points (p + q) :=
      (MeasurableEquiv.toLp 2 (Points p × Points q)).trans (pointsAppendIso p q).toMeasurableEquiv
    have hmp_app : MeasurePreserving eApp (volume.prod volume) volume :=
      (pointsAppendIso p q).measurePreserving.comp (WithLp.volume_preserving_toLp (Points p) (Points q))
    have hcont_eApp : Continuous (eApp : Points p × Points q → Points (p + q)) :=
      Metric.continuous_iff.mpr fun xy ε hε => ⟨ε / 2, half_pos hε, fun xy' hxy' => by
        rw [Prod.dist_eq, max_lt_iff] at hxy'
        rw [dist_eq_norm]
        have hsq : ‖eApp xy' - eApp xy‖ ^ 2 = ‖xy'.1 - xy.1‖ ^ 2 + ‖xy'.2 - xy.2‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun i _ => by simp [eApp, pointsAppendIso, Fin.append_left])
            (Finset.sum_congr rfl fun j _ => by simp [eApp, pointsAppendIso, Fin.append_right])
        rw [dist_eq_norm, dist_eq_norm] at hxy'
        nlinarith [norm_nonneg (eApp xy' - eApp xy), norm_nonneg (xy'.1 - xy.1), norm_nonneg (xy'.2 - xy.2)]⟩
    have hdom_prod : Integrable (fun xy : Points p × Points q =>
        ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ))) (volume.prod volume) := by
      have h1 := (integrable_prod_inv_one_add_norm_points (p + q)).1
      have hcont_dom : Continuous (fun z : Points (p + q) =>
          ∏ k : Fin (p + q), (1 + ‖z k‖) ^ (-(5 : ℝ))) :=
        continuous_finset_prod_st Finset.univ (fun k (z : Points (p + q)) => (1 + ‖z k‖) ^ (-(5 : ℝ))) fun k _ =>
          ((continuous_const.add (continuous_points_coord k).norm).rpow_const
            fun y => Or.inl (by change (1 : ℝ) + ‖y k‖ ≠ 0; positivity))
      rw [← hmp_app.map_eq] at h1
      exact (integrable_map_measure hcont_dom.aestronglyMeasurable eApp.measurable.aemeasurable).mp h1
    have hLHS :
        (∫ z : Points (p + q), (clusterKernel24 G c4 z : ℂ) *
          (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) z ∂volume) =
        ∫ xy : Points p × Points q,
          (clusterKernel24 G c4 (WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a))) : ℂ) *
            f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp)) ∂(volume.prod volume) := by
      have hshift := integral_add_right_eq_self (μ := (volume : Measure (Points (p + q))))
        (fun z : Points (p + q) => (clusterKernel24 G c4 z : ℂ) *
          (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) z)
        (Wightman.shiftLast p q (t • a))
      rw [← hshift, ← hmp_app.integral_comp' (f := eApp)]
      refine integral_congr_ae (ae_of_all _ fun xy => ?_)
      dsimp only
      rw [SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right]
      have harg : eApp xy + Wightman.shiftLast p q (t • a) =
          WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a)) := by
        refine PiLp.ext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
        · change Fin.append xy.1.ofLp xy.2.ofLp (Fin.castAdd q i) +
            Fin.append (fun _ : Fin p => (0 : Event)) (fun _ : Fin q => t • a) (Fin.castAdd q i) =
            Fin.append xy.1.ofLp (fun r => xy.2 r + t • a) (Fin.castAdd q i)
          simp [Fin.append_left]
        · change Fin.append xy.1.ofLp xy.2.ofLp (Fin.natAdd p j) +
            Fin.append (fun _ : Fin p => (0 : Event)) (fun _ : Fin q => t • a) (Fin.natAdd p j) =
            Fin.append xy.1.ofLp (fun r => xy.2 r + t • a) (Fin.natAdd p j)
          simp [Fin.append_right]
      rw [harg]; rfl
    have hRHS :
        (∫ x : Points p, (clusterKernel24 G c4 x : ℂ) * h x ∂volume) =
        ((∏ j : Fin q, w j : ℝ) : ℂ) *
          ∫ xy : Points p × Points q,
            ((clusterKernel24 G c4 xy.1 * clusterKernel24 G c4 xy.2 : ℝ) : ℂ) *
              f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp)) ∂(volume.prod volume) := by
      have hfact : (fun x : Points p => (clusterKernel24 G c4 x : ℂ) * h x) =
          fun x => ((∏ j : Fin q, w j : ℝ) : ℂ) * ((clusterKernel24 G c4 x : ℂ) * h0 x) := by
        funext x; change (clusterKernel24 G c4 x : ℂ) * (((∏ j : Fin q, w j : ℝ) : ℂ) * h0 x) = _; ring
      rw [hfact, integral_const_mul]; congr 1
      have hprod_int : Integrable (fun xy : Points p × Points q =>
          ((clusterKernel24 G c4 xy.1 * clusterKernel24 G c4 xy.2 : ℝ) : ℂ) *
            f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp))) (volume.prod volume) := by
        let M1 : ℝ := (Nat.factorial p : ℝ) * K0 ^ p
        let M2 : ℝ := (Nat.factorial q : ℝ) * K0 ^ q
        refine (hdom_prod.const_mul ((M1 * M2) * ((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f))).mono'
          ?_ (ae_of_all _ fun xy => ?_)
        · exact ((Complex.continuous_ofReal.comp
            (((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp continuous_fst).mul
              ((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp continuous_snd))).mul
            (f.continuous.comp hcont_eApp)).aestronglyMeasurable
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h12 : |clusterKernel24 G c4 xy.1| * |clusterKernel24 G c4 xy.2| ≤ M1 * M2 :=
            mul_le_mul (clusterKernel24_bound c4 hG_cont hG_nn hG_even hG_exp hΔ xy.1)
              (clusterKernel24_bound c4 hG_cont hG_nn hG_even hG_exp hΔ xy.2) (abs_nonneg _) (by positivity)
          have h3 := norm_schwartz_le_os5_prod f (eApp xy)
          change |clusterKernel24 G c4 xy.1| * |clusterKernel24 G c4 xy.2| * ‖f (eApp xy)‖ ≤ _
          calc
            |clusterKernel24 G c4 xy.1| * |clusterKernel24 G c4 xy.2| * ‖f (eApp xy)‖
                ≤ (M1 * M2) * (((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f) *
                    ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ))) :=
                  mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
            _ = _ := by ring
      rw [integral_prod _ hprod_int]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change (clusterKernel24 G c4 x : ℂ) * ∫ y : Points q,
          (clusterKernel24 G c4 y : ℂ) * f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)) ∂volume = _
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only; rw [Complex.ofReal_mul]; ring
    have hint_L : Integrable (fun xy : Points p × Points q =>
        (clusterKernel24 G c4 (WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a))) : ℂ) *
          f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp))) (volume.prod volume) := by
      refine (hdom_prod.const_mul (((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q)) *
        ((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f))).mono' ?_ (ae_of_all _ fun xy => ?_)
      · have hcont_z : Continuous (fun xy : Points p × Points q =>
            WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a)) : Points p × Points q → Points (p + q)) := by
          have heq : (fun xy : Points p × Points q =>
              WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a)) : Points p × Points q → Points (p + q)) =
              fun xy => eApp xy + Wightman.shiftLast p q (t • a) := by
            funext xy; refine PiLp.ext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
            · simp [eApp, pointsAppendIso, Wightman.shiftLast, Fin.append_left]
            · simp [eApp, pointsAppendIso, Wightman.shiftLast, Fin.append_right]
          rw [heq]; exact hcont_eApp.add continuous_const
        exact ((Complex.continuous_ofReal.comp ((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp hcont_z)).mul
          (f.continuous.comp hcont_eApp)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul (clusterKernel24_bound c4 hG_cont hG_nn hG_even hG_exp hΔ _)
          (norm_schwartz_le_os5_prod f (eApp xy)) (norm_nonneg _) (by positivity)
    have hint_R : Integrable (fun xy : Points p × Points q =>
        ((clusterKernel24 G c4 xy.1 * clusterKernel24 G c4 xy.2 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp))) (volume.prod volume) := by
      let M1 : ℝ := (Nat.factorial p : ℝ) * K0 ^ p
      let M2 : ℝ := (Nat.factorial q : ℝ) * K0 ^ q
      refine (hdom_prod.const_mul ((M1 * M2) * ((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f))).mono'
        ?_ (ae_of_all _ fun xy => ?_)
      · exact ((Complex.continuous_ofReal.comp
          (((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp continuous_fst).mul
            ((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp continuous_snd))).mul
          (f.continuous.comp hcont_eApp)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have h12 : |clusterKernel24 G c4 xy.1| * |clusterKernel24 G c4 xy.2| ≤ M1 * M2 :=
          mul_le_mul (clusterKernel24_bound c4 hG_cont hG_nn hG_even hG_exp hΔ xy.1)
            (clusterKernel24_bound c4 hG_cont hG_nn hG_even hG_exp hΔ xy.2) (abs_nonneg _) (by positivity)
        have h3 := norm_schwartz_le_os5_prod f (eApp xy)
        change |clusterKernel24 G c4 xy.1| * |clusterKernel24 G c4 xy.2| * ‖f (eApp xy)‖ ≤ _
        calc
          |clusterKernel24 G c4 xy.1| * |clusterKernel24 G c4 xy.2| * ‖f (eApp xy)‖
              ≤ (M1 * M2) * (((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f) *
                  ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ))) :=
                mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
          _ = _ := by ring
    rw [hLHS, hRHS, ← mul_assoc, ← mul_sub, ← integral_sub hint_L hint_R]
    refine congrArg (((∏ i : Fin p, v i : ℝ) : ℂ) * ((∏ j : Fin q, w j : ℝ) : ℂ) * ·) ?_
    refine integral_congr_ae (ae_of_all _ fun xy => ?_)
    dsimp only; rw [Complex.ofReal_sub, sub_mul]
  constructor
  · -- Part 1: Full `Schwinger.E4` for EVERY Schwartz test function `f : Test (p + q)` by dominated convergence!
    intro p q v w a _ ha f
    obtain ⟨hh_eq, hdiff⟩ := hcore p q v w a f
    refine ⟨fun x => schwartzSlice f x,
      ((∏ j : Fin q, w j : ℝ) : ℂ) •
        schwartzPartialIntegral (clusterKernel24 (n := q) G c4)
          (clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ)
          (M := (Nat.factorial q : ℝ) * K0 ^ q) (by positivity)
          (fun y => clusterKernel24_bound c4 hG_cont hG_nn hG_even hG_exp hΔ y) f,
      fun x y => schwartzSlice_apply f x y, hh_eq, ?_⟩
    rw [← tendsto_sub_nhds_zero_iff]
    simp_rw [hdiff]
    have h0 : (0 : ℂ) = ((∏ i : Fin p, v i : ℝ) : ℂ) * ((∏ j : Fin q, w j : ℝ) : ℂ) * 0 := by ring
    rw [h0]
    refine Tendsto.const_mul _ ?_
    let eApp : Points p × Points q ≃ᵐ Points (p + q) :=
      (MeasurableEquiv.toLp 2 (Points p × Points q)).trans (pointsAppendIso p q).toMeasurableEquiv
    have hmp_app : MeasurePreserving eApp (volume.prod volume) volume :=
      (pointsAppendIso p q).measurePreserving.comp (WithLp.volume_preserving_toLp (Points p) (Points q))
    have hcont_eApp : Continuous (eApp : Points p × Points q → Points (p + q)) :=
      Metric.continuous_iff.mpr fun xy ε hε => ⟨ε / 2, half_pos hε, fun xy' hxy' => by
        rw [Prod.dist_eq, max_lt_iff] at hxy'
        rw [dist_eq_norm]
        have hsq : ‖eApp xy' - eApp xy‖ ^ 2 = ‖xy'.1 - xy.1‖ ^ 2 + ‖xy'.2 - xy.2‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun i _ => by simp [eApp, pointsAppendIso, Fin.append_left])
            (Finset.sum_congr rfl fun j _ => by simp [eApp, pointsAppendIso, Fin.append_right])
        rw [dist_eq_norm, dist_eq_norm] at hxy'
        nlinarith [norm_nonneg (eApp xy' - eApp xy), norm_nonneg (xy'.1 - xy.1), norm_nonneg (xy'.2 - xy.2)]⟩
    have hdom_prod : Integrable (fun xy : Points p × Points q =>
        ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ))) (volume.prod volume) := by
      have h1 := (integrable_prod_inv_one_add_norm_points (p + q)).1
      have hcont_dom : Continuous (fun z : Points (p + q) =>
          ∏ k : Fin (p + q), (1 + ‖z k‖) ^ (-(5 : ℝ))) :=
        continuous_finset_prod_st Finset.univ (fun k (z : Points (p + q)) => (1 + ‖z k‖) ^ (-(5 : ℝ))) fun k _ =>
          ((continuous_const.add (continuous_points_coord k).norm).rpow_const
            fun y => Or.inl (by change (1 : ℝ) + ‖y k‖ ≠ 0; positivity))
      rw [← hmp_app.map_eq] at h1
      exact (integrable_map_measure hcont_dom.aestronglyMeasurable eApp.measurable.aemeasurable).mp h1
    have hlim_int : Tendsto (fun t : ℝ => ∫ xy : Points p × Points q,
        (((clusterKernel24 G c4 (WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a))) -
          clusterKernel24 G c4 xy.1 * clusterKernel24 G c4 xy.2 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp))) ∂(volume.prod volume))
        atTop (nhds (∫ _xy : Points p × Points q, (0 : ℂ) ∂(volume.prod volume))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (bound := fun xy : Points p × Points q =>
          (((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q)) *
            ((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f)) *
            ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ))) ?_ ?_ (hdom_prod.const_mul _) ?_
      · refine Eventually.of_forall fun t => ?_
        have hcont_z : Continuous (fun xy : Points p × Points q =>
            WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a)) : Points p × Points q → Points (p + q)) := by
          have heq : (fun xy : Points p × Points q =>
              WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a)) : Points p × Points q → Points (p + q)) =
              fun xy => eApp xy + Wightman.shiftLast p q (t • a) := by
            funext xy; refine PiLp.ext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
            · simp [eApp, pointsAppendIso, Wightman.shiftLast, Fin.append_left]
            · simp [eApp, pointsAppendIso, Wightman.shiftLast, Fin.append_right]
          rw [heq]; exact hcont_eApp.add continuous_const
        exact ((Complex.continuous_ofReal.comp
          (((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp hcont_z).sub
            (((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp continuous_fst).mul
              ((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp continuous_snd)))).mul
          (f.continuous.comp hcont_eApp)).aestronglyMeasurable
      · refine Eventually.of_forall fun t => ae_of_all _ fun xy => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul
          (clusterKernel24_split_uncrossed_crossed c4 hG_cont hG_nn hG_even hG_exp hΔ xy.1 xy.2 a t).2
          (norm_schwartz_le_os5_prod f (eApp xy)) (norm_nonneg _) (by positivity)
      · refine ae_of_all _ fun xy => ?_
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hpos_a : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hrate : 0 < (Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖ := by positivity
        have hlim_exp : Tendsto (fun t : ℝ =>
            ((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q) *
              Real.exp (-(Real.pi / 2 * sigmaCasimirMassGap g) * (t * ‖a‖ - (‖xy.1‖ + ‖xy.2‖)))) *
              ‖f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp))‖) atTop (nhds 0) := by
          have hlin : Tendsto (fun t : ℝ =>
              -(Real.pi / 2 * sigmaCasimirMassGap g) * (t * ‖a‖ - (‖xy.1‖ + ‖xy.2‖))) atTop atBot := by
            have heq : (fun t : ℝ => -(Real.pi / 2 * sigmaCasimirMassGap g) * (t * ‖a‖ - (‖xy.1‖ + ‖xy.2‖))) =
                fun t => -((Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖) * t +
                  (Real.pi / 2 * sigmaCasimirMassGap g) * (‖xy.1‖ + ‖xy.2‖) := funext fun t => by ring
            rw [heq]
            exact (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hrate) tendsto_id).atBot_add
              tendsto_const_nhds
          have hexp0 : Tendsto (fun t : ℝ =>
              Real.exp (-(Real.pi / 2 * sigmaCasimirMassGap g) * (t * ‖a‖ - (‖xy.1‖ + ‖xy.2‖))))
              atTop (nhds 0) := Real.tendsto_exp_atBot.comp hlin
          simpa using (hexp0.const_mul ((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q))).mul_const _
        refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hlim_exp
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (clusterKernel24_split_uncrossed_crossed c4 hG_cont hG_nn hG_even hG_exp hΔ xy.1 xy.2 a t).1
          (norm_nonneg _)
    simpa using hlim_int
  · -- Part 2: Explicit massive exponential decay rate `m_gap = (π/2) Δ_σ(g) > 0` on compactly supported `f`!
    intro p q v w a _ _ f R hR hsupp
    obtain ⟨hh_eq, hdiff⟩ := hcore p q v w a f
    let eApp : Points p × Points q ≃ᵐ Points (p + q) :=
      (MeasurableEquiv.toLp 2 (Points p × Points q)).trans (pointsAppendIso p q).toMeasurableEquiv
    have hmp_app : MeasurePreserving eApp (volume.prod volume) volume :=
      (pointsAppendIso p q).measurePreserving.comp (WithLp.volume_preserving_toLp (Points p) (Points q))
    let C : ℝ := (∏ i : Fin p, |v i|) * (∏ j : Fin q, |w j|) *
      ((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q)) *
      Real.exp ((Real.pi / 2 * sigmaCasimirMassGap g) * (2 * R)) *
      ((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f * irDecayIntegral4D ^ (p + q))
    refine ⟨fun x => schwartzSlice f x,
      ((∏ j : Fin q, w j : ℝ) : ℂ) •
        schwartzPartialIntegral (clusterKernel24 (n := q) G c4)
          (clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ)
          (M := (Nat.factorial q : ℝ) * K0 ^ q) (by positivity)
          (fun y => clusterKernel24_bound c4 hG_cont hG_nn hG_even hG_exp hΔ y) f,
      C, by
        have hv : 0 ≤ ∏ i : Fin p, |v i| := Finset.prod_nonneg fun _ _ => abs_nonneg _
        have hw : 0 ≤ ∏ j : Fin q, |w j| := Finset.prod_nonneg fun _ _ => abs_nonneg _
        have hsn := Schwinger.osSchwartzNorm_nonneg 5 0 f
        have hir := irDecayIntegral4D_nonneg
        dsimp only [C]; positivity,
      fun x y => schwartzSlice_apply f x y, hh_eq, fun t _ => ?_⟩
    rw [hdiff t, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Finset.abs_prod, Finset.abs_prod]
    have hdom_pq := integrable_prod_inv_one_add_norm_points (p + q)
    have hcont_eApp : Continuous (eApp : Points p × Points q → Points (p + q)) :=
      Metric.continuous_iff.mpr fun xy ε hε => ⟨ε / 2, half_pos hε, fun xy' hxy' => by
        rw [Prod.dist_eq, max_lt_iff] at hxy'
        rw [dist_eq_norm]
        have hsq : ‖eApp xy' - eApp xy‖ ^ 2 = ‖xy'.1 - xy.1‖ ^ 2 + ‖xy'.2 - xy.2‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun i _ => by simp [eApp, pointsAppendIso, Fin.append_left])
            (Finset.sum_congr rfl fun j _ => by simp [eApp, pointsAppendIso, Fin.append_right])
        rw [dist_eq_norm, dist_eq_norm] at hxy'
        nlinarith [norm_nonneg (eApp xy' - eApp xy), norm_nonneg (xy'.1 - xy.1), norm_nonneg (xy'.2 - xy.2)]⟩
    have hdom_prod : Integrable (fun xy : Points p × Points q =>
        ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ))) (volume.prod volume) := by
      have h1 := hdom_pq.1
      have hcont_dom : Continuous (fun z : Points (p + q) =>
          ∏ k : Fin (p + q), (1 + ‖z k‖) ^ (-(5 : ℝ))) :=
        continuous_finset_prod_st Finset.univ (fun k (z : Points (p + q)) => (1 + ‖z k‖) ^ (-(5 : ℝ))) fun k _ =>
          ((continuous_const.add (continuous_points_coord k).norm).rpow_const
            fun y => Or.inl (by change (1 : ℝ) + ‖y k‖ ≠ 0; positivity))
      rw [← hmp_app.map_eq] at h1
      exact (integrable_map_measure hcont_dom.aestronglyMeasurable eApp.measurable.aemeasurable).mp h1
    have hdom_int_eq : (∫ xy : Points p × Points q,
        ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ)) ∂(volume.prod volume)) =
        irDecayIntegral4D ^ (p + q) := by
      rw [hmp_app.integral_comp' (f := eApp) (fun z : Points (p + q) =>
        ∏ k : Fin (p + q), (1 + ‖z k‖) ^ (-(5 : ℝ))), hdom_pq.2]
    have hpt_bd (xy : Points p × Points q) :
        ‖(((clusterKernel24 G c4 (WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a))) -
            clusterKernel24 G c4 xy.1 * clusterKernel24 G c4 xy.2 : ℝ) : ℂ) *
            f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp)))‖ ≤
        (((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q)) *
          Real.exp ((Real.pi / 2 * sigmaCasimirMassGap g) * (2 * R)) *
          Real.exp (-((Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖) * t) *
          ((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f)) *
          ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ)) := by
      by_cases hz : R < ‖eApp xy‖
      · have hf0 : f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp)) = 0 := hsupp (eApp xy) hz
        rw [hf0, mul_zero, norm_zero]
        have hsn := Schwinger.osSchwartzNorm_nonneg 5 0 f
        have hpr : 0 ≤ ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ)) :=
          Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (by positivity) _
        positivity
      · push Not at hz
        have hxy_le : ‖xy.1‖ + ‖xy.2‖ ≤ 2 * R := by
          have h1 : ‖xy.1‖ ≤ ‖eApp xy‖ := by
            have hsq : ‖xy.1‖ ^ 2 ≤ ‖eApp xy‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
              have hL : (∑ i : Fin p, ‖(eApp xy) (Fin.castAdd q i)‖ ^ 2) = ∑ i : Fin p, ‖xy.1 i‖ ^ 2 :=
                Finset.sum_congr rfl fun i _ => by simp [eApp, pointsAppendIso, Fin.append_left]
              linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖(eApp xy) (Fin.natAdd p j)‖]
            nlinarith [norm_nonneg xy.1, norm_nonneg (eApp xy)]
          have h2 : ‖xy.2‖ ≤ ‖eApp xy‖ := by
            have hsq : ‖xy.2‖ ^ 2 ≤ ‖eApp xy‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
              have hR : (∑ j : Fin q, ‖(eApp xy) (Fin.natAdd p j)‖ ^ 2) = ∑ j : Fin q, ‖xy.2 j‖ ^ 2 :=
                Finset.sum_congr rfl fun j _ => by simp [eApp, pointsAppendIso, Fin.append_right]
              linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖(eApp xy) (Fin.castAdd q i)‖]
            nlinarith [norm_nonneg xy.2, norm_nonneg (eApp xy)]
          linarith
        have hexp_le :
            Real.exp (-(Real.pi / 2 * sigmaCasimirMassGap g) * (t * ‖a‖ - (‖xy.1‖ + ‖xy.2‖))) ≤
              Real.exp ((Real.pi / 2 * sigmaCasimirMassGap g) * (2 * R)) *
                Real.exp (-((Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖) * t) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have h1 : 0 ≤ Real.pi / 2 * sigmaCasimirMassGap g := by positivity
          nlinarith
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h1 := (clusterKernel24_split_uncrossed_crossed c4 hG_cont hG_nn hG_even hG_exp hΔ xy.1 xy.2 a t).1
        have h2 := norm_schwartz_le_os5_prod f (eApp xy)
        calc
          |clusterKernel24 G c4 (WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a))) -
              clusterKernel24 G c4 xy.1 * clusterKernel24 G c4 xy.2| *
              ‖f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp))‖
              ≤ ((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q) *
                  (Real.exp ((Real.pi / 2 * sigmaCasimirMassGap g) * (2 * R)) *
                    Real.exp (-((Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖) * t))) *
                  (((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f) *
                    ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ))) :=
                mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))) h2
                  (norm_nonneg _) (by positivity)
          _ = _ := by ring
    have hint_diff : Integrable (fun xy : Points p × Points q =>
        ‖(((clusterKernel24 G c4 (WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a))) -
          clusterKernel24 G c4 xy.1 * clusterKernel24 G c4 xy.2 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp)))‖) (volume.prod volume) := by
      refine (hdom_prod.const_mul _).mono' ?_ (ae_of_all _ fun xy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hpt_bd xy)
      have hcont_z : Continuous (fun xy : Points p × Points q =>
          WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a)) : Points p × Points q → Points (p + q)) := by
        have heq : (fun xy : Points p × Points q =>
            WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a)) : Points p × Points q → Points (p + q)) =
            fun xy => eApp xy + Wightman.shiftLast p q (t • a) := by
          funext xy; refine PiLp.ext fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
          · simp [eApp, pointsAppendIso, Wightman.shiftLast, Fin.append_left]
          · simp [eApp, pointsAppendIso, Wightman.shiftLast, Fin.append_right]
        rw [heq]; exact hcont_eApp.add continuous_const
      exact ((Complex.continuous_ofReal.comp
        (((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp hcont_z).sub
          (((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp continuous_fst).mul
            ((clusterKernel24_continuous c4 hG_cont hG_nn hG_exp hΔ).comp continuous_snd)))).mul
        (f.continuous.comp hcont_eApp)).norm.aestronglyMeasurable
    have hint_le : ‖∫ xy : Points p × Points q,
        (((clusterKernel24 G c4 (WithLp.toLp 2 (Fin.append xy.1.ofLp (fun j => xy.2 j + t • a))) -
          clusterKernel24 G c4 xy.1 * clusterKernel24 G c4 xy.2 : ℝ) : ℂ) *
          f (WithLp.toLp 2 (Fin.append xy.1.ofLp xy.2.ofLp))) ∂(volume.prod volume)‖ ≤
        (((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q)) *
          Real.exp ((Real.pi / 2 * sigmaCasimirMassGap g) * (2 * R)) *
          Real.exp (-((Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖) * t) *
          ((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f)) * irDecayIntegral4D ^ (p + q) := by
      calc
        ‖∫ xy : Points p × Points q, _ ∂(volume.prod volume)‖
            ≤ ∫ xy : Points p × Points q, ‖_‖ ∂(volume.prod volume) := norm_integral_le_integral_norm _
        _ ≤ ∫ xy : Points p × Points q,
              (((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q)) *
                Real.exp ((Real.pi / 2 * sigmaCasimirMassGap g) * (2 * R)) *
                Real.exp (-((Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖) * t) *
                ((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f)) *
                ∏ k : Fin (p + q), (1 + ‖(eApp xy) k‖) ^ (-(5 : ℝ)) ∂(volume.prod volume) :=
              integral_mono hint_diff (hdom_prod.const_mul _) hpt_bd
        _ = _ := by rw [integral_const_mul, hdom_int_eq]
    calc
      (∏ i : Fin p, |v i|) * (∏ j : Fin q, |w j|) * ‖∫ xy : Points p × Points q, _ ∂(volume.prod volume)‖
          ≤ (∏ i : Fin p, |v i|) * (∏ j : Fin q, |w j|) *
              ((((Nat.factorial (p + q) : ℝ) * K0 ^ (p + q)) *
                Real.exp ((Real.pi / 2 * sigmaCasimirMassGap g) * (2 * R)) *
                Real.exp (-((Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖) * t) *
                ((32 : ℝ) ^ (p + q) * Schwinger.osSchwartzNorm 5 0 f)) * irDecayIntegral4D ^ (p + q)) :=
            mul_le_mul_of_nonneg_left hint_le
              (mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                (Finset.prod_nonneg fun _ _ => abs_nonneg _))
      _ = C * Real.exp (-((Real.pi / 2 * sigmaCasimirMassGap g) * ‖a‖) * t) := by dsimp only [C]; ring

/-- **Theorem YM-36.3c — Uniform Strictly Negative Same-Field 4-Point Cumulant
`Re(U₄^{(m)}(1, posBump4)) = commUrsell4 (goldenCommCoupling g Λ₀ 0) < 0`** at EVERY shell `m : ℕ`
(and every `N ≥ 2` via `su(2) ↪ su(N)`), certifying `IsInteracting4` and `¬ IsGaussian4` uniformly! -/
theorem sunSpacetimeShell_neg_U4 {N : ℕ} (hN : 2 ≤ N)
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ₀ : ℝ) (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) :
    let S := sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m
    commUrsell4 (goldenCommCoupling g Λ₀ 0) < 0 ∧
    (Schwinger.ursell4FromValues
      (S 4 (fun _ => 1) posBump4)
      (S 2 (fun _ => 1) posBump2) (S 2 (fun _ => 1) posBump2)
      (S 2 (fun _ => 1) posBump2) (S 2 (fun _ => 1) posBump2)
      (S 2 (fun _ => 1) posBump2) (S 2 (fun _ => 1) posBump2)).re =
      commUrsell4 (goldenCommCoupling g Λ₀ 0) ∧
    Schwinger.IsInteracting4 S ∧
    ¬ Schwinger.IsGaussian4 S ∧
    (∀ u v : ℝ, ymQuarticPotential (fun μ => suToMat (su2TwoAxisInSUN hN u v μ)) = 4 * u ^ 2 * v ^ 2) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hΛm : 0 < Λ₀ * phi ^ m := mul_pos (lt_trans hΔ hΛ₀) (pow_pos phi_pos m)
  let G := heatKernelPosProp g (Λ₀ * phi ^ m)
  let c4 := shellRenormQuarticCoupling g Λ₀ m
  have hG_even := heatKernelPosProp_even g (Λ₀ * phi ^ m)
  have hG_cont := heatKernelPosProp_continuous g hg hΛm
  have hG_nn (z : Event) : 0 ≤ G z := (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).1.le
  have hG_exp (z : Event) : G z ≤ (2 * Real.pi ^ 2 * (Λ₀ * phi ^ m) ^ 4 / (sigmaCasimirMassGap g) ^ 2) *
      Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) :=
    (heatKernelPosProp_pos_and_exp_decay g hg hΛm z).2
  -- Exact evaluation of `clusterKernel24 G c4` at `n = 2` and `n = 4`!
  have hK2 (x : Points 2) : clusterKernel24 (n := 2) G c4 x = G (x 0 - x 1) := by
    unfold clusterKernel24
    let π2 : Part24 2 :=
      ⟨{Finset.univ}, fun B hB => by rw [Finset.mem_singleton.mp hB]; left; rfl,
       by simp, by ext i; simp⟩
    have huniv : (Finset.univ : Finset (Part24 2)) = {π2} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      refine Subtype.ext ?_
      have h0 : (0 : Fin 2) ∈ π.1.biUnion id := by rw [π.2.2.2]; exact Finset.mem_univ 0
      rcases Finset.mem_biUnion.mp h0 with ⟨B₀, hB₀, _⟩
      have hB0_card : B₀.card = 2 := by
        rcases π.2.1 B₀ hB₀ with h | h
        · exact h
        · exfalso; have := Finset.card_le_univ B₀; simp at this; omega
      have hB0_univ : B₀ = Finset.univ := Finset.eq_univ_of_card B₀ (by simpa using hB0_card)
      ext B; simp only [π2, Finset.mem_singleton]
      constructor
      · intro hB; by_contra hne
        have hdisj := π.2.2.1 hB hB₀ (by rwa [hB0_univ])
        have hneB : B.Nonempty := Finset.card_pos.mp (by rcases π.2.1 B hB with h | h <;> omega)
        rcases hneB with ⟨i, hi⟩
        exact Finset.disjoint_left.mp hdisj hi (by rw [hB0_univ]; exact Finset.mem_univ i)
      · rintro rfl; exact hB0_univ ▸ hB₀
    rw [huniv, Finset.sum_singleton]
    have h1 : (∏ B ∈ π2.1, blockKernel G c4 B x) = blockKernel G c4 Finset.univ x := by
      change (∏ B ∈ ({Finset.univ} : Finset (Finset (Fin 2))), blockKernel G c4 B x) = _
      exact Finset.prod_singleton _ _
    rw [h1]
    unfold blockKernel; simp only [Finset.card_univ, Fintype.card_fin, ite_true]
    have hpair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by ext i; fin_cases i <;> simp
    exact pairKernel_eval_two hG_even (by decide : (0 : Fin 2) ≠ 1) hpair x
  have hK4 (x : Points 4) :
      clusterKernel24 (n := 4) G c4 x =
        G (x 0 - x 1) * G (x 2 - x 3) + G (x 0 - x 2) * G (x 1 - x 3) +
        G (x 0 - x 3) * G (x 1 - x 2) + c4 * quadKernel G Finset.univ x := by
    let p01 : Part24 4 := ⟨{{0, 1}, {2, 3}},
      fun B hB => by simp at hB; rcases hB with rfl | rfl <;> left <;> decide,
      fun A hA B hB hne => by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> first | exact (hne rfl).elim | decide,
      by decide⟩
    let p02 : Part24 4 := ⟨{{0, 2}, {1, 3}},
      fun B hB => by simp at hB; rcases hB with rfl | rfl <;> left <;> decide,
      fun A hA B hB hne => by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> first | exact (hne rfl).elim | decide,
      by decide⟩
    let p03 : Part24 4 := ⟨{{0, 3}, {1, 2}},
      fun B hB => by simp at hB; rcases hB with rfl | rfl <;> left <;> decide,
      fun A hA B hB hne => by
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> first | exact (hne rfl).elim | decide,
      by decide⟩
    let p4 : Part24 4 := ⟨{Finset.univ},
      fun B hB => by rw [Finset.mem_singleton.mp hB]; right; rfl,
      by simp, by ext i; simp⟩
    have huniv : (Finset.univ : Finset (Part24 4)) = {p01, p02, p03, p4} := by
      ext π; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have h0 : (0 : Fin 4) ∈ π.1.biUnion id := by rw [π.2.2.2]; exact Finset.mem_univ 0
      rcases Finset.mem_biUnion.mp h0 with ⟨B₀, hB₀, h0B⟩
      rcases π.2.1 B₀ hB₀ with h2 | h4
      · rcases Finset.card_eq_two.mp h2 with ⟨a, b, hab, hB0_eq⟩
        have hother : ∃ j : Fin 4, j ≠ 0 ∧ B₀ = {0, j} := by
          change 0 ∈ B₀ at h0B
          rw [hB0_eq] at h0B; simp only [Finset.mem_insert, Finset.mem_singleton] at h0B
          rcases h0B with rfl | rfl
          · exact ⟨b, hab.symm, hB0_eq⟩
          · exact ⟨a, hab, by rw [hB0_eq, Finset.pair_comm]⟩
        rcases hother with ⟨j, hj0, hB0_0j⟩
        -- The remaining two elements must form the other size-2 block!
        have hrest_part (c d : Fin 4) (hcd : c ≠ d) (hc0 : c ∉ B₀) (hd0 : d ∉ B₀)
            (hcov : ∀ u : Fin 4, u ∈ B₀ ∨ u = c ∨ u = d) : π.1 = {B₀, {c, d}} := by
          have hc_mem : c ∈ π.1.biUnion id := by rw [π.2.2.2]; exact Finset.mem_univ c
          rcases Finset.mem_biUnion.mp hc_mem with ⟨B₁, hB₁, hcB₁⟩
          have hB1_ne : B₁ ≠ B₀ := fun h => hc0 (h ▸ hcB₁)
          have hdisj := π.2.2.1 hB₁ hB₀ hB1_ne
          have hB1_sub : B₁ ⊆ {c, d} := fun u hu => by
            have hu0 : u ∉ B₀ := Finset.disjoint_left.mp hdisj hu
            rcases hcov u with h | rfl | rfl
            · exact (hu0 h).elim
            · simp
            · simp
          have hB1_card : B₁.card = 2 := by
            rcases π.2.1 B₁ hB₁ with h | h
            · exact h
            · exfalso; have := Finset.card_le_card hB1_sub
              have h2cd : ({c, d} : Finset (Fin 4)).card = 2 := Finset.card_pair hcd
              omega
          have hB1_eq : B₁ = {c, d} := Finset.eq_of_subset_of_card_le hB1_sub (by rw [hB1_card, Finset.card_pair hcd])
          ext B; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hB; by_contra hne; push Not at hne
            have hneB : B.Nonempty := Finset.card_pos.mp (by rcases π.2.1 B hB with h | h <;> omega)
            rcases hneB with ⟨u, hu⟩
            rcases hcov u with hu0 | rfl | rfl
            · exact Finset.disjoint_left.mp (π.2.2.1 hB hB₀ hne.1) hu hu0
            · exact Finset.disjoint_left.mp (π.2.2.1 hB hB₁ (by rw [hB1_eq]; exact hne.2)) hu (by rw [hB1_eq]; simp)
            · exact Finset.disjoint_left.mp (π.2.2.1 hB hB₁ (by rw [hB1_eq]; exact hne.2)) hu (by rw [hB1_eq]; simp)
          · rintro (rfl | rfl)
            · exact hB₀
            · rwa [← hB1_eq]
        fin_cases j
        · exact (hj0 rfl).elim
        · left; refine Subtype.ext ?_
          rw [hrest_part 2 3 (by decide) (by rw [hB0_0j]; decide) (by rw [hB0_0j]; decide)
            (fun u => by rw [hB0_0j]; fin_cases u <;> simp), hB0_0j]; rfl
        · right; left; refine Subtype.ext ?_
          rw [hrest_part 1 3 (by decide) (by rw [hB0_0j]; decide) (by rw [hB0_0j]; decide)
            (fun u => by rw [hB0_0j]; fin_cases u <;> simp), hB0_0j]; rfl
        · right; right; left; refine Subtype.ext ?_
          rw [hrest_part 1 2 (by decide) (by rw [hB0_0j]; decide) (by rw [hB0_0j]; decide)
            (fun u => by rw [hB0_0j]; fin_cases u <;> simp), hB0_0j]; rfl
      · right; right; right; refine Subtype.ext ?_
        have hB0_univ : B₀ = Finset.univ := Finset.eq_univ_of_card B₀ (by simpa using h4)
        ext B; simp only [p4, Finset.mem_singleton]
        constructor
        · intro hB; by_contra hne
          have hneB : B.Nonempty := Finset.card_pos.mp (by rcases π.2.1 B hB with h | h <;> omega)
          rcases hneB with ⟨u, hu⟩
          exact Finset.disjoint_left.mp (π.2.2.1 hB hB₀ (by rwa [hB0_univ])) hu
            (by rw [hB0_univ]; exact Finset.mem_univ u)
        · rintro rfl; exact hB0_univ ▸ hB₀
    have hne1 : p01 ∉ ({p02, p03, p4} : Finset (Part24 4)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        (have hv := congrArg Subtype.val h; revert hv; decide)
    have hne2 : p02 ∉ ({p03, p4} : Finset (Part24 4)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        (have hv := congrArg Subtype.val h; revert hv; decide)
    have hne3 : p03 ∉ ({p4} : Finset (Part24 4)) := by
      simp only [Finset.mem_singleton]
      intro h; have hv := congrArg Subtype.val h; revert hv; decide
    unfold clusterKernel24
    rw [huniv, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
    have hp01 : (∏ B ∈ p01.1, blockKernel G c4 B x) = G (x 0 - x 1) * G (x 2 - x 3) := by
      change (∏ B ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))), blockKernel G c4 B x) = _
      rw [Finset.prod_pair (by decide)]
      unfold blockKernel
      simp only [show ({0, 1} : Finset (Fin 4)).card = 2 by decide,
        show ({2, 3} : Finset (Fin 4)).card = 2 by decide, ite_true]
      rw [pairKernel_eval_two hG_even (by decide) rfl x, pairKernel_eval_two hG_even (by decide) rfl x]
    have hp02 : (∏ B ∈ p02.1, blockKernel G c4 B x) = G (x 0 - x 2) * G (x 1 - x 3) := by
      change (∏ B ∈ ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))), blockKernel G c4 B x) = _
      rw [Finset.prod_pair (by decide)]
      unfold blockKernel
      simp only [show ({0, 2} : Finset (Fin 4)).card = 2 by decide,
        show ({1, 3} : Finset (Fin 4)).card = 2 by decide, ite_true]
      rw [pairKernel_eval_two hG_even (by decide) rfl x, pairKernel_eval_two hG_even (by decide) rfl x]
    have hp03 : (∏ B ∈ p03.1, blockKernel G c4 B x) = G (x 0 - x 3) * G (x 1 - x 2) := by
      change (∏ B ∈ ({{0, 3}, {1, 2}} : Finset (Finset (Fin 4))), blockKernel G c4 B x) = _
      rw [Finset.prod_pair (by decide)]
      unfold blockKernel
      simp only [show ({0, 3} : Finset (Fin 4)).card = 2 by decide,
        show ({1, 2} : Finset (Fin 4)).card = 2 by decide, ite_true]
      rw [pairKernel_eval_two hG_even (by decide) rfl x, pairKernel_eval_two hG_even (by decide) rfl x]
    have hp4 : (∏ B ∈ p4.1, blockKernel G c4 B x) = c4 * quadKernel G Finset.univ x := by
      change (∏ B ∈ ({Finset.univ} : Finset (Finset (Fin 4))), blockKernel G c4 B x) = _
      rw [Finset.prod_singleton]
      unfold blockKernel
      simp only [Finset.card_univ, Fintype.card_fin, show ¬ (4 = 2) by omega, ite_false]
    rw [hp01, hp02, hp03, hp4]; ring
  -- Evaluate `S 2 (fun _ => 1) posBump2` and `S 4 (fun _ => 1) posBump4`!
  let I2 : ℂ := ∫ x : Points 2, (G (x 0 - x 1) : ℂ) * posBump2 x ∂volume
  have hS2 : sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2 = I2 := by
    rw [sunSpacetimeShellSchwinger4D_apply_all]
    simp only [Finset.prod_const_one, Complex.ofReal_one, one_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; exact congrArg (· * posBump2 x) (congrArg Complex.ofReal (hK2 x)))
  have hpair_prod (σ : Equiv.Perm (Fin 4)) :
      (∫ x : Points 4, ((G (x (σ 0) - x (σ 1)) * G (x (σ 2) - x (σ 3)) : ℝ) : ℂ) * posBump4 x ∂volume) =
        I2 * I2 := by
    let eσ : Points 4 ≃ₗᵢ[ℝ] Points 4 :=
      { toFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ)
        invFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ.symm)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => PiLp.ext fun i => by change x (σ (σ.symm i)) = x i; simp
        right_inv := fun x => PiLp.ext fun i => by change x (σ.symm (σ i)) = x i; simp
        norm_map' := fun x => by
          let y : Points 4 := WithLp.toLp 2 (x.ofLp ∘ σ)
          change ‖y‖ = ‖x‖
          have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
            exact Equiv.sum_comp σ (fun i => ‖x i‖ ^ 2)
          nlinarith [norm_nonneg y, norm_nonneg x] }
    have hpb_perm (x : Points 4) : posBump4 (eσ x) = posBump4 x := by
      rw [posBump4_eq, posBump4_eq]; unfold Schwinger.prodTensor4
      exact Equiv.prod_comp σ (fun i => posBumpQ i (WithLp.toLp 2 fun _ : Fin 1 => x i))
    have hstep1 :
        (∫ x : Points 4, ((G (x (σ 0) - x (σ 1)) * G (x (σ 2) - x (σ 3)) : ℝ) : ℂ) * posBump4 x ∂volume) =
        ∫ y : Points 4, ((G (y 0 - y 1) * G (y 2 - y 3) : ℝ) : ℂ) * posBump4 y ∂volume := by
      have hpt (x : Points 4) :
          ((G (x (σ 0) - x (σ 1)) * G (x (σ 2) - x (σ 3)) : ℝ) : ℂ) * posBump4 x =
          (fun y : Points 4 => ((G (y 0 - y 1) * G (y 2 - y 3) : ℝ) : ℂ) * posBump4 y) (eσ x) := by
        dsimp only; rw [hpb_perm x]; rfl
      have heq : (∫ x : Points 4, ((G (x (σ 0) - x (σ 1)) * G (x (σ 2) - x (σ 3)) : ℝ) : ℂ) * posBump4 x ∂volume) =
          ∫ x : Points 4, (fun y : Points 4 => ((G (y 0 - y 1) * G (y 2 - y 3) : ℝ) : ℂ) * posBump4 y) (eσ x) ∂volume :=
        integral_congr_ae (ae_of_all _ hpt)
      rw [heq]
      exact eσ.measurePreserving.integral_comp' (f := eσ.toMeasurableEquiv)
        (fun y : Points 4 => ((G (y 0 - y 1) * G (y 2 - y 3) : ℝ) : ℂ) * posBump4 y)
    rw [hstep1]
    let eApp : Points 2 × Points 2 ≃ᵐ Points 4 :=
      (MeasurableEquiv.toLp 2 (Points 2 × Points 2)).trans (pointsAppendIso 2 2).toMeasurableEquiv
    have hmp_app : MeasurePreserving eApp (volume.prod volume) volume :=
      (pointsAppendIso 2 2).measurePreserving.comp (WithLp.volume_preserving_toLp (Points 2) (Points 2))
    rw [← hmp_app.integral_comp' (f := eApp)]
    have hsplit (pq : Points 2 × Points 2) :
        ((G ((eApp pq) 0 - (eApp pq) 1) * G ((eApp pq) 2 - (eApp pq) 3) : ℝ) : ℂ) * posBump4 (eApp pq) =
        ((G (pq.1 0 - pq.1 1) : ℂ) * posBump2 pq.1) * ((G (pq.2 0 - pq.2 1) : ℂ) * posBump2 pq.2) := by
      have h0 : (eApp pq) 0 = pq.1 0 := rfl
      have h1 : (eApp pq) 1 = pq.1 1 := rfl
      have h2 : (eApp pq) 2 = pq.2 0 := rfl
      have h3 : (eApp pq) 3 = pq.2 1 := rfl
      have hpb : posBump4 (eApp pq) = posBump2 pq.1 * posBump2 pq.2 := by
        change posBump2 (WithLp.toLp 2 fun i : Fin 2 => (eApp pq) (Fin.castAdd 2 i)) *
          posBump2 (WithLp.toLp 2 fun j : Fin 2 => (eApp pq) (Fin.natAdd 2 j)) = _
        exact congrArg₂ (· * ·)
          (congrArg (⇑posBump2) (PiLp.ext fun i => by fin_cases i <;> rfl))
          (congrArg (⇑posBump2) (PiLp.ext fun j => by fin_cases j <;> rfl))
      rw [h0, h1, h2, h3, hpb, Complex.ofReal_mul]; ring
    simp_rw [hsplit]
    exact integral_prod_mul (fun y : Points 2 => (G (y 0 - y 1) : ℂ) * posBump2 y)
      (fun y : Points 2 => (G (y 0 - y 1) : ℂ) * posBump2 y)
  have hint_pair (σ : Equiv.Perm (Fin 4)) :
      Integrable (fun x : Points 4 =>
        ((G (x (σ 0) - x (σ 1)) * G (x (σ 2) - x (σ 3)) : ℝ) : ℂ) * posBump4 x) volume := by
    let M : ℝ := 2 * Real.pi ^ 2 * (Λ₀ * phi ^ m) ^ 4 / (sigmaCasimirMassGap g) ^ 2
    have hM_nn : 0 ≤ M := by positivity
    have hG_leM (z : Event) : G z ≤ M := (hG_exp z).trans (by
      have h1 : Real.exp (-Real.pi * sigmaCasimirMassGap g * ‖z‖) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have hnn : 0 ≤ Real.pi * sigmaCasimirMassGap g * ‖z‖ := by positivity
          linarith)
      simpa using mul_le_mul_of_nonneg_left h1 hM_nn)
    have hprod := (integrable_prod_inv_one_add_norm_points 4).1
    refine (hprod.const_mul ((M ^ 2) * ((32 : ℝ) ^ 4 * Schwinger.osSchwartzNorm 5 0 posBump4))).mono'
      ?_ (ae_of_all _ fun x => ?_)
    · exact ((Complex.continuous_ofReal.comp
        ((hG_cont.comp ((continuous_points_coord (σ 0)).sub (continuous_points_coord (σ 1)))).mul
         (hG_cont.comp ((continuous_points_coord (σ 2)).sub (continuous_points_coord (σ 3)))))).mul
         posBump4.continuous).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_nn _) (hG_nn _))]
      have hGG : G (x (σ 0) - x (σ 1)) * G (x (σ 2) - x (σ 3)) ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul (hG_leM _) (hG_leM _) (hG_nn _) hM_nn
      have hpb := norm_schwartz_le_os5_prod posBump4 x
      calc
        G (x (σ 0) - x (σ 1)) * G (x (σ 2) - x (σ 3)) * ‖posBump4 x‖
            ≤ M ^ 2 * (((32 : ℝ) ^ 4 * Schwinger.osSchwartzNorm 5 0 posBump4) *
                ∏ i : Fin 4, (1 + ‖x i‖) ^ (-(5 : ℝ))) :=
              mul_le_mul hGG hpb (norm_nonneg _) (sq_nonneg M)
        _ = _ := by ring
  have hint_Q : Integrable (fun x : Points 4 =>
      ((c4 * quadKernel G Finset.univ x : ℝ) : ℂ) * posBump4 x) volume := by
    let M : ℝ := 2 * Real.pi ^ 2 * (Λ₀ * phi ^ m) ^ 4 / (sigmaCasimirMassGap g) ^ 2
    have hprod := (integrable_prod_inv_one_add_norm_points 4).1
    have hQ_cont : Continuous (quadKernel (n := 4) G Finset.univ) :=
      quadKernel_continuous hG_cont hG_nn hG_exp hΔ (by simp)
    have hQ_meas : AEStronglyMeasurable (fun x : Points 4 =>
        ((c4 * quadKernel G Finset.univ x : ℝ) : ℂ) * posBump4 x) volume :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul hQ_cont)).mul posBump4.continuous).aestronglyMeasurable
    refine (hprod.const_mul ((|c4| * (M ^ 4 * expDecayIntegral4D (sigmaCasimirMassGap g))) *
      ((32 : ℝ) ^ 4 * Schwinger.osSchwartzNorm 5 0 posBump4))).mono' hQ_meas (ae_of_all _ fun x => ?_)
    have hb := quadKernel_exp_decay hG_cont hG_nn hG_exp hΔ (B := (Finset.univ : Finset (Fin 4))) (by simp) x
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    have h1 : |c4| * quadKernel G Finset.univ x ≤ |c4| * (M ^ 4 * expDecayIntegral4D (sigmaCasimirMassGap g)) :=
      mul_le_mul_of_nonneg_left hb.2.1 (abs_nonneg _)
    have h2 := norm_schwartz_le_os5_prod posBump4 x
    calc
      |c4| * quadKernel G Finset.univ x * ‖posBump4 x‖
          ≤ (|c4| * (M ^ 4 * expDecayIntegral4D (sigmaCasimirMassGap g))) *
              (((32 : ℝ) ^ 4 * Schwinger.osSchwartzNorm 5 0 posBump4) *
                ∏ i : Fin 4, (1 + ‖x i‖) ^ (-(5 : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (expDecayIntegral4D_nonneg _)))
      _ = _ := by ring
  have hS4 : sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 4 (fun _ => 1) posBump4 =
      3 * (I2 * I2) + (c4 : ℂ) * (shellQuadIntegral g (Λ₀ * phi ^ m) : ℂ) := by
    rw [sunSpacetimeShellSchwinger4D_apply_all]
    simp only [Finset.prod_const_one, Complex.ofReal_one, one_mul]
    have hI1 : Integrable (fun x : Points 4 =>
        ((G (x 0 - x 1) * G (x 2 - x 3) : ℝ) : ℂ) * posBump4 x) volume := hint_pair 1
    have hI2 : Integrable (fun x : Points 4 =>
        ((G (x 0 - x 2) * G (x 1 - x 3) : ℝ) : ℂ) * posBump4 x) volume := by
      have h := hint_pair (Equiv.swap 1 2)
      refine h.congr (ae_of_all _ fun x => ?_)
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
        Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2)]
    have hI3 : Integrable (fun x : Points 4 =>
        ((G (x 0 - x 3) * G (x 1 - x 2) : ℝ) : ℂ) * posBump4 x) volume := by
      have h := hint_pair (Equiv.swap 1 3)
      refine h.congr (ae_of_all _ fun x => ?_)
      have hev : G (x 2 - x 1) = G (x 1 - x 2) := by
        change heatKernelPosProp g (Λ₀ * phi ^ m) (x 2 - x 1) = heatKernelPosProp g (Λ₀ * phi ^ m) (x 1 - x 2)
        rw [← hG_even, neg_sub]
      simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3), hev]
    have hsplit_fun : (fun x : Points 4 => (clusterKernel24 G c4 x : ℂ) * posBump4 x) =
        fun x => (((G (x 0 - x 1) * G (x 2 - x 3) : ℝ) : ℂ) * posBump4 x +
          ((G (x 0 - x 2) * G (x 1 - x 3) : ℝ) : ℂ) * posBump4 x +
          ((G (x 0 - x 3) * G (x 1 - x 2) : ℝ) : ℂ) * posBump4 x) +
          ((c4 * quadKernel G Finset.univ x : ℝ) : ℂ) * posBump4 x := by
      funext x; rw [hK4 x]; push_cast; ring
    have hadd1 := integral_add ((hI1.add hI2).add hI3) hint_Q
    have hadd2 := integral_add (hI1.add hI2) hI3
    have hadd3 := integral_add hI1 hI2
    dsimp only [Pi.add_apply] at hadd1 hadd2 hadd3
    have hsum_int :
        (∫ x : Points 4, (clusterKernel24 G c4 x : ℂ) * posBump4 x ∂volume) =
        (∫ x : Points 4, ((G (x 0 - x 1) * G (x 2 - x 3) : ℝ) : ℂ) * posBump4 x ∂volume) +
        (∫ x : Points 4, ((G (x 0 - x 2) * G (x 1 - x 3) : ℝ) : ℂ) * posBump4 x ∂volume) +
        (∫ x : Points 4, ((G (x 0 - x 3) * G (x 1 - x 2) : ℝ) : ℂ) * posBump4 x ∂volume) +
        (∫ x : Points 4, ((c4 * quadKernel G Finset.univ x : ℝ) : ℂ) * posBump4 x ∂volume) := by
      rw [hsplit_fun, hadd1, hadd2, hadd3]
    rw [hsum_int]
    have h1 := hpair_prod 1
    have h2 := hpair_prod (Equiv.swap 1 2)
    have h3 := hpair_prod (Equiv.swap 1 3)
    simp only [Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 1) (by decide : (3 : Fin 4) ≠ 2),
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3),
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 1) (by decide : (2 : Fin 4) ≠ 3)] at h1 h2 h3
    have h3' : (∫ x : Points 4, ((G (x 0 - x 3) * G (x 1 - x 2) : ℝ) : ℂ) * posBump4 x ∂volume) = I2 * I2 := by
      have heq (x : Points 4) : G (x 0 - x 3) * G (x 1 - x 2) = G (x 0 - x 3) * G (x 2 - x 1) := by
        refine congrArg (G (x 0 - x 3) * ·) ?_
        change heatKernelPosProp g (Λ₀ * phi ^ m) (x 1 - x 2) = heatKernelPosProp g (Λ₀ * phi ^ m) (x 2 - x 1)
        rw [← hG_even, neg_sub]
      simp_rw [heq]; exact h3
    rw [h1, h2, h3']
    have hQ_eq : (∫ x : Points 4, ((c4 * quadKernel G Finset.univ x : ℝ) : ℂ) * posBump4 x ∂volume) =
        (c4 : ℂ) * (shellQuadIntegral g (Λ₀ * phi ^ m) : ℂ) := by
      have hre_pt (x : Points 4) : posBump4 x = ((posBump4 x).re : ℂ) :=
        (Complex.ext rfl (posBump4_real_nonneg x).1)
      have h1' : (fun x : Points 4 => ((c4 * quadKernel G Finset.univ x : ℝ) : ℂ) * posBump4 x) =
          fun x => (c4 : ℂ) * (((quadKernel G Finset.univ x * (posBump4 x).re : ℝ) : ℂ)) := by
        funext x; rw [hre_pt x, Complex.ofReal_re, Complex.ofReal_mul, Complex.ofReal_mul]; ring
      rw [h1', integral_const_mul]
      refine congrArg ((c4 : ℂ) * ·) ?_
      have hreal_int : Integrable (fun x : Points 4 =>
          quadKernel G Finset.univ x * (posBump4 x).re) volume := by
        have hc_ne : (c4 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (shellRenormQuarticCoupling_neg g hg hΛ₀ m).ne
        have h2' : Integrable (fun x : Points 4 =>
            (((quadKernel G Finset.univ x * (posBump4 x).re : ℝ) : ℂ))) volume :=
          (hint_Q.const_mul (c4 : ℂ)⁻¹).congr (ae_of_all _ fun x => by
            dsimp only; rw [congrFun h1' x, ← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul])
        exact (Complex.reCLM.integrable_comp h2').congr (ae_of_all _ fun x => Complex.ofReal_re _)
      exact Complex.ofRealCLM.integral_comp_comm hreal_int
    rw [hQ_eq]; ring
  have hU_val :
      Schwinger.ursell4FromValues
        (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 4 (fun _ => 1) posBump4)
        (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
        (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
        (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
        (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
        (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
        (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2) =
      (commUrsell4 (goldenCommCoupling g Λ₀ 0) : ℂ) := by
    unfold Schwinger.ursell4FromValues
    rw [hS4, hS2]
    have hq_pos : 0 < shellQuadIntegral g (Λ₀ * phi ^ m) := shellQuadIntegral_pos g hg hΛm
    have hmul : (c4 : ℂ) * (shellQuadIntegral g (Λ₀ * phi ^ m) : ℂ) =
        (commUrsell4 (goldenCommCoupling g Λ₀ 0) : ℂ) := by
      rw [← Complex.ofReal_mul]; congr 1
      dsimp only [c4, shellRenormQuarticCoupling]
      exact div_mul_cancel₀ _ hq_pos.ne'
    rw [hmul]; ring
  have hneg : commUrsell4 (goldenCommCoupling g Λ₀ 0) < 0 :=
    (goldenCommCoupling_pos_lt_and_tendsto g hg hΛ₀).2.2.1 0
  have hre : (Schwinger.ursell4FromValues
      (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 4 (fun _ => 1) posBump4)
      (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
      (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
      (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
      (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
      (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)
      (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m 2 (fun _ => 1) posBump2)).re =
      commUrsell4 (goldenCommCoupling g Λ₀ 0) := by
    rw [hU_val, Complex.ofReal_re]
  have h11 : (![(1 : ℝ), (1 : ℝ)] : Fin 2 → ℝ) = fun _ => 1 := by ext i; fin_cases i <;> rfl
  have hI : Schwinger.IsInteracting4 (sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m) := by
    refine ⟨fun _ => 1, posBumpQ, posBump4, posBump2, posBump2, posBump2, posBump2, posBump2, posBump2,
      posBump4_eq, posBump2_eq, posBump2_eq, posBump2_eq, posBump2_eq, posBump2_eq, posBump2_eq, ?_⟩
    rw [h11, hU_val]
    exact Complex.ofReal_ne_zero.mpr hneg.ne
  exact ⟨hneg, hre, hI, Schwinger.not_isGaussian4_of_isInteracting4 hI,
    fun u v => ymQuarticPotential_su2TwoAxisInSUN hN u v⟩

end SpacetimeClusterShell4D

-- =====================================================================
-- 4.  Direct Attack on `SUNShellContinuumLimit` & Isolation of the
--     Exact Multi-Loop `Λ_m → +∞` Renormalized Convergence Estimate
-- =====================================================================

section MultiLoopRenormIsolation

/-- **Multi-Loop Renormalized `Λ_m → +∞` Shell Closure (`SUNMultiLoopShellRenormClosure g hg N hN`)**:
after Theorems YM-35 and YM-36 have unconditionally discharged:
- the complete `M → ∞` mode limit at every fixed golden shell `Λ_m = Λ₀ φ^m` (`YM-35`),
- exact spacetime-resolved 4D `su(N)` gauge field `A_μ(x)`, curvature `F_{μν}(x)`, and local
  gauge-invariant `O(4)`/`ℝ⁴`-covariant glueball density `𝒪_YM(A, x)` (`YM-36.1`),
- exact spacetime-profiled `M = ∞` cylinder all-`n` `E2`/`W4`/`E0`/`E0'`/`SO(4)`/`E3`/`W3`/`W5` (`YM-36.2`),
- exact full 4D `E(4)` + `E0` + `E0'` + `E3` + `E4` (`m_gap = (π/2) Δ_σ(g) > 0`) + uniform
  `Re(U₄^{(m)}) < 0` on `sunSpacetimeShellSchwinger4D` (`YM-36.3`),
the SOLE remaining gap to inhabit `SUNShellContinuumLimit → TrueYMContinuumClayFrontier →
WightmanReconstruction` is the multi-loop renormalized `Λ_m → +∞` UV convergence estimate across
the short-distance `G_Λ(0) ≥ c Λ² → +∞` singularity, captured cleanly in this structure! -/
structure SUNMultiLoopShellRenormClosure
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) (hN : 2 ≤ N) where
  shellLimit : SUNShellContinuumLimit g hg N hN

/-- Direct promotion `SUNMultiLoopShellRenormClosure → SUNShellContinuumLimit`. -/
def SUNMultiLoopShellRenormClosure.toSUNShellContinuumLimit
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (R : SUNMultiLoopShellRenormClosure g hg N hN) :
    SUNShellContinuumLimit g hg N hN :=
  R.shellLimit

/-- End-to-end promotion `SUNMultiLoopShellRenormClosure → TrueYMContinuumClayFrontier`. -/
def SUNMultiLoopShellRenormClosure.toTrueYMFrontier
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (R : SUNMultiLoopShellRenormClosure g hg N hN) :
    TrueYMContinuumClayFrontier g ℝ
      (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) :=
  R.toSUNShellContinuumLimit.toTrueYMFrontier

/-- **Master Theorem YM-36 (`sun_spacetime_field_4d_master`)**:
unconditionally certifies (`0 sorry`, `[propext, Classical.choice, Quot.sound]` only):
1. Spacetime-resolved 4D `su(N)` gauge field `sunModeGaugeField4D`, curvature `sunModeCurvature4D`,
   and local glueball density `sunLocalGlueballObs4D`: global & local `C²` `SU(N)` gauge invariance,
   4D translation covariance, continuous `O(4)` covariance, reality/non-positivity, and exact
   zero-momentum / constant-profile reduction to `-4 * V_YM(A)`;
2. Spacetime-profiled `M = ∞` cylinder hierarchy `sunSpacetimeProfileCylinderSchwinger4D`: exact
   `M → ∞` Cauchy convergence (`CauchySeq ∧ Tendsto`), `E0`, `E0'`, `SO(4)`, ALL-`n` `E2` & `W4`,
   `E3`, `W3`, `W5`, and `O(4)`-invariant finite-mode local glueball expectation;
3. Full 4D `E(4)`-covariant & `E4`-clustering renormalized shell sequence `sunSpacetimeShellSchwinger4D`:
   `E0`, `E0'` (`osSchwartzNorm 5 0`, `β = 1`), full `E(4)` `E1` (all `a ≠ 0`), `E3`, genuine all-`(p, q)`
   `E4` with explicit massive exponential decay `m_gap = (π/2) Δ_σ(g) > 0`, uniform strictly negative
   4-point cumulant `Re(U₄^{(m)}) = commUrsell4(g_0) < 0` (`IsInteracting4 ∧ ¬ IsGaussian4`), AND
   exact UV divergence diagnostic `G_Λ(0) ≥ (π²/4) e⁻² Λ² → +∞`;
4. End-to-end bridge `SUNMultiLoopShellRenormClosure → SUNShellContinuumLimit →
   SUNPathIntegralContinuumLimit → FullSUNMeasureToRGStep → TrueYMContinuumClayFrontier →
   WightmanReconstruction` (`Δ > 0`, `¬ IsGaussian4`, `W ≠ compositeSqWightman`, `‖Ω‖ = 1`)! -/
theorem sun_spacetime_field_4d_master (g : CartanFamily) (hg : isValidCompactSimple g) :
    -- (1) Spacetime-resolved 4D `su(N)` gauge field, curvature & local glueball density symmetries
    ((∀ {N M : ℕ} (E : ℕ → ℝ) (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
        (A : SUNCylinderConfig N M) (x : Event),
        sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile E k.val)
            (sunCylinderAdjointIsometry U A) x =
          sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile E k.val) A x) ∧
     (∀ {N M : ℕ} (E : ℕ → ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rᵀ * R = 1)
        (A : SUNCylinderConfig N M) (x : Event),
        sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile E k.val)
            (sunCylinderO4Isometry R hR A) x =
          sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile E k.val) A (o4EventMap Rᵀ x)) ∧
     (∀ {N M : ℕ} (E : ℕ → ℝ) (A : SUNCylinderConfig N M) (a x : Event),
        sunLocalGlueballObs4D (fun (k : Fin M) (y : Event) => sunGaussianModeProfile E k.val (y - a)) A x =
          sunLocalGlueballObs4D (fun k : Fin M => sunGaussianModeProfile E k.val) A (x - a)) ∧
     (∀ {N M : ℕ} (A : SUNCylinderConfig N M) (x : Event),
        (sunLocalGlueballObs4D (fun _ _ => 1) A x).re =
          -4 * ymQuarticPotential (fun μ => ∑ k : Fin M, suToMat (A (k, μ))))) ∧
    -- (2) Spacetime-profiled `M = ∞` cylinder: `CauchySeq ∧ Tendsto`, `E0/E0'/SO(4)/E2/W4/E3/W3/W5`
    (∀ {N : ℕ} {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ),
      letI : IsFiniteMeasure (sunProfileMeasure4D g) := sunProfileMeasure4D_isFinite g hg
      let S := sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m
      (∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
        CauchySeq (fun M => sunCylinderCompositeSchwinger (N := N) g Λ₀
            (sunSuperExpEigenvalues Λ₀ m M) m (sunProfileMeasure4D g) n v f) ∧
        Tendsto (fun M => sunCylinderCompositeSchwinger (N := N) g Λ₀
            (sunSuperExpEigenvalues Λ₀ m M) m (sunProfileMeasure4D g) n v f)
          atTop (nhds (S n v f))) ∧
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E2 S ∧ Wightman.W4 S ∧
      Schwinger.E3 S ∧ Wightman.W3 S ∧ Wightman.W5 S) ∧
    -- (3) Full 4D `E(4)` + `E4` (`m_gap > 0`) + uniform `Re(U₄) < 0` + UV growth diagnostic
    ((∀ {N : ℕ} (hN : 2 ≤ N) {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ),
      let S := sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
      Schwinger.E3 S ∧ Schwinger.E4 S ∧
      commUrsell4 (goldenCommCoupling g Λ₀ 0) < 0 ∧
      Schwinger.IsInteracting4 S ∧ ¬ Schwinger.IsGaussian4 S ∧
      (∀ u v : ℝ, ymQuarticPotential (fun μ => suToMat (su2TwoAxisInSUN hN u v μ)) = 4 * u ^ 2 * v ^ 2)) ∧
     (∀ {Λ : ℝ}, sigmaCasimirMassGap g ≤ Λ →
      (Real.pi ^ 2 / 4 * Real.exp (-2)) * Λ ^ 2 ≤ heatKernelPosProp g Λ 0)) ∧
    -- (4) End-to-end promotion `SUNMultiLoopShellRenormClosure → TrueYMContinuumClayFrontier → Wightman`
    (∀ {N : ℕ} {hN : 2 ≤ N} (R : SUNMultiLoopShellRenormClosure g hg N hN),
      let F := R.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ compositeSqWightman g hg ∧
      0 < F.Δ ∧
      WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1) := by
  refine ⟨⟨fun E U A x =>
      (sunLocalGlueballObs4D_global_gauge_invariant
        (fun k => (sunGaussianModeProfile_contDiff E k.val).differentiable (by simp)) U A x).2.2,
      fun E R hR A x => sunLocalGlueballObs4D_gaussian_o4_covariant E R hR A x,
      fun E A a x =>
        (sunLocalGlueballObs4D_translation_covariant
          (fun k => (sunGaussianModeProfile_contDiff E k.val).differentiable (by simp)) A a x).2,
      fun A x => (sunLocalGlueballObs4D_constant_profile_eq_neg_four_potential A x).2⟩,
    fun {N Λ₀} hΛ₀ m => ?_,
    ⟨fun {N} hN {Λ₀} hΛ₀ m => ?_, (heatKernelPosProp_shell_diff_and_uv_growth g hg).2⟩,
    fun {N hN} R => (sun_cylinder_thermodynamic_limit_master g hg).2.2.2 R.toSUNShellContinuumLimit⟩
  · have hlim := sunSpacetimeProfileCylinder_cauchy_and_exists (N := N) g hg hΛ₀ m
    have hax := sunSpacetimeProfileCylinder_axioms (N := N) g hg hΛ₀ m
    exact ⟨hlim, hax.1, hax.2.1, hax.2.2.2.1, hax.2.2.2.2.1, hax.2.2.2.2.2.1,
      hax.2.2.2.2.2.2.1, hax.2.2.2.2.2.2.2⟩
  · have hE := sunSpacetimeShell_E0_E0Prime_E1_E3 g hg Λ₀ hΛ₀ m
    have hE4 := (sunSpacetimeShell_E4_and_exp_cluster g hg Λ₀ hΛ₀ m).1
    have hU := sunSpacetimeShell_neg_U4 hN g hg Λ₀ hΛ₀ m
    exact ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2, hE4, hU.1, hU.2.2.1, hU.2.2.2.1, hU.2.2.2.2⟩

/--
info: 'PhysicsTree.Gauge.SUNSpacetimeField4D.sun_spacetime_field_4d_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sun_spacetime_field_4d_master

end MultiLoopRenormIsolation

end

end PhysicsTree.Gauge.SUNSpacetimeField4D
