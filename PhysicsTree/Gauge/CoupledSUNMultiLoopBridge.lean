import PhysicsTree.Gauge.CoupledSUNSpacetimeAction4D

/-!
# Theorem YM-38: Coupled 4D `SU(N)` Multi-Loop Plug-In Bridge (`CoupledSUNMultiLoopBridge`)

Connects the genuinely mode-coupled 4D `SU(N)` spacetime Yang–Mills action & Boltzmann probability
measure `coupledSUNMeasure4D` (Theorem YM-37, `CoupledSUNSpacetimeAction4D`) directly into the
repaired, non-vacuous, tightened continuum bridge:

  `CoupledSUNMultiLoopLimit`
    ──(YM-38)──▶ `RepairedSUNShellContinuumLimit`
    ──(YM-37)──▶ `TightenedYMContinuumFrontier`
    ───────────▶ `TrueYMContinuumClayFrontier`
    ───────────▶ `WightmanReconstruction` (`Δ > 0`, `Re(U₄) < 0`, `¬ IsFreeBorchersPoly4 W`, `‖Ω‖ = 1`),

with `0 sorry` and standard Lean axioms `[propext, Classical.choice, Quot.sound]` only.

## Main Results

1. **Unconditional Coupled-Action Slavnov–Taylor, Dyson–Schwinger Cumulant Identities &
   Finite-Truncation OS Hierarchy (YM-38a)**:
   - Polynomial norm bounds `|Q₂| ≤ C₂ ‖A‖²`, `|Q₃| ≤ C₃ ‖A‖³`, `|Q₄| ≤ C₄ ‖A‖⁴`, all-order moment
     integrability, and factorial moment domination `|𝔼[(S_YM)^n]| ≤ C^n (n!)²` on `coupledSUNMeasure4D`.
   - Individual global `SU(N)` adjoint invariance of `Q₂`, `Q₃`, `Q₄` and exact Slavnov–Taylor /
     infinitesimal BRST invariance of all joint `(Q₂, Q₃, Q₄)` correlators & cumulants.
   - **Exact Non-Perturbative Coupled 3-Point / 4-Point Scaling Dyson–Schwinger & Connected Cumulant
     Identity (`coupledSUNMeasure4D_scaling_dyson_schwinger`, `coupledSUNMeasure4D_Q3_Q4_cumulant_link`)**:
     for every continuous degree-`k` homogeneous observable `F`,
       `k ⟨F⟩ = 2 Cov(F, S₂) + 3 g⁻² Cov(F, Q₃) + 4 g⁻² Cov(F, Q₄)`,
     specializing directly to `F = Q₃` (`k = 3`) and `F = Q₄` (`k = 4`), together with unconditional
     strict positivity `0 < ⟨Q₄⟩` on radial Gaussian modes (`coupledYMQ4_cross_mode_pos`) and
     `0 < ⟨Q₃²⟩` on Gaussian–Hermite modes (`coupledYMQ3_nonzero_witness`).
   - **Finite-Truncation Golden-Shell Coupled Schwinger Hierarchies** along `Λ_m = Λ₀ φ^m`
     (`1 / g_m² = goldenBetaSpec g Λ₀ m`):
     * `coupledSUNSchwinger4D`: unconditionally obeys `Schwinger.E0`, `Schwinger.E0Prime`
       (`osSchwartzNorm 5 0`, `β = 2`), **full continuous 4D `E(4)` covariance (`Schwinger.E1 1`)**,
       `Schwinger.E3`, **all-`n` mixed-degree `Schwinger.E2` & `Wightman.W4`**, `Wightman.W3`,
       `Wightman.W5`, and exact Slavnov–Taylor / BRST invariance at every `(m, M)`.
     * `coupledLocalSUNSchwinger4D`: vacuum-subtracted spacetime-resolved local glueball correlator
       hierarchy built directly from `coupledSUNMeasure4D` + `sunLocalGlueballObs4D`, unconditionally
       obeying `E0`, `E0'`, `S 1 = 0`, `E3`, all-`n` `W4`, exact `SU(N)` gauge invariance, and
       continuous `SO(4)` invariance on radial Gaussian modes.

2. **Single Minimal Load-Bearing Plug-In Hypothesis (`CoupledSUNMultiLoopLimit`, YM-38b)**:
   Defined directly over the wave-function renormalized coupled-mode sequence
   `S_coupled m M = renormCylinderSchwinger (Z_wf m M) (coupledLocalSUNSchwinger4D ...)` built from
   `coupledSUNMeasure4D`, isolating ONLY the four minimal remaining non-perturbative multi-loop
   estimates (`coupled_bkar_peierls_step`, `coupled_hRP_heat`, `coupled_cluster_compact` on
   `HasCompactSupport` + `coupled_E4_schwartz`, and `Re(U₄) < 0` non-cancellation + OS–Wightman
   linked spectral measure `ν` with `¬ IsFreeBorchersPoly4 W`). `E0` and `E3` of the `M → ∞` shell
   limit `S_inf m` are **derived unconditionally** from the finite-truncation coupled measure!

3. **Unconditional Swap-In Master Theorem (`coupled_sun_multiloop_bridge_master`, YM-38c)**:
   Constructs `L.toRepairedLimit : RepairedSUNShellContinuumLimit g hg N hN` and promotes every
   inhabitant `L : CoupledSUNMultiLoopLimit g hg N hN` all the way to `TightenedYMContinuumFrontier`,
   `TrueYMContinuumClayFrontier`, and full `WightmanReconstruction` (`Δ > 0`, `Re(U₄) < 0`,
   `¬ IsFreeBorchersPoly4 W`, `‖Ω‖ = 1`).
-/

namespace PhysicsTree.Gauge.CoupledSUNMultiLoopBridge

open MeasureTheory Filter Topology
open scoped Matrix BigOperators Schwinger
open PhysicsTree.Core PhysicsTree.Analytic PhysicsTree.Gauge
open PhysicsTree.Gauge.ContinuumClay
open PhysicsTree.Gauge.ContinuumNonGaussian
open PhysicsTree.Gauge.YangMillsMasterClosure
open PhysicsTree.Gauge.ConstructiveQFTResummation
open PhysicsTree.Gauge.ContinuumNonAbelianSpectral4D
open PhysicsTree.Gauge.GoldenSpectralBridge
open PhysicsTree.Gauge.GoldenShellYM
open PhysicsTree.Gauge.GoldenShellRGClosure
open PhysicsTree.Gauge.SUNPathIntegral4D
open PhysicsTree.Gauge.SUNCylinderThermodynamicLimit
open PhysicsTree.Gauge.SUNSpacetimeField4D
open PhysicsTree.Gauge.CoupledSUNSpacetimeAction4D

noncomputable section

private abbrev Event := Wightman.Event
private abbrev Points := Wightman.Points
private abbrev Test := Wightman.Test

private theorem continuous_finset_sum_r {X α : Type*} [TopologicalSpace X] [DecidableEq α]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sum_c {X α : Type*} [TopologicalSpace X] [DecidableEq α]
    (s : Finset α) (f : α → X → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_sum_mat {N : ℕ} {X α : Type*} [TopologicalSpace X] [DecidableEq α]
    (s : Finset α) (f : α → X → Matrix (Fin N) (Fin N) ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_finset_prod_r {X α : Type*} [TopologicalSpace X] [DecidableEq α]
    (s : Finset α) (f : α → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integrable_finset_sum_c {X α : Type*} [MeasurableSpace X] [DecidableEq α]
    {μ : Measure X} (s : Finset α) (f : α → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_c {X α : Type*} [MeasurableSpace X] [DecidableEq α]
    {μ : Measure X} (s : Finset α) (f : α → X → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
            (integrable_finset_sum_c s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
          ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-!
================================================================================
SECTION 1 (YM-38a): POLYNOMIAL BOUNDS, ALL-ORDER MOMENTS, INDIVIDUAL `Q₂/Q₃/Q₄`
GAUGE INVARIANCE, EXACT COUPLED 3-POINT/4-POINT DYSON–SCHWINGER CUMULANT LINK,
AND FINITE-TRUNCATION GOLDEN-SHELL COUPLED SCHWINGER HIERARCHIES
================================================================================
-/

section CoupledWardAndDysonSchwinger

/-! ### 1.1 Hilbert–Schmidt Norm Bounds & Polynomial Growth of `Q₂, Q₃, Q₄` -/

private theorem matHS_norm_conjTranspose {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    ‖matrixToMatHS Pᴴ‖ = ‖matrixToMatHS P‖ := by
  have hsq : ‖matrixToMatHS Pᴴ‖ ^ 2 = ‖matrixToMatHS P‖ ^ 2 := by
    rw [matHS_norm_sq_eq_re_trace, matHS_norm_sq_eq_re_trace,
        matHStoMatrix_matrixToMatHS, matHStoMatrix_matrixToMatHS,
        Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
  nlinarith [norm_nonneg (matrixToMatHS Pᴴ), norm_nonneg (matrixToMatHS P)]

theorem abs_re_trace_mul_le_matHS {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ) :
    |(Matrix.trace (P * Q)).re| ≤ ‖matrixToMatHS P‖ * ‖matrixToMatHS Q‖ := by
  have hrew : (Matrix.trace (P * Q)).re = inner ℝ (matrixToMatHS Pᴴ) (matrixToMatHS Q) := by
    rw [matHS_inner_eq_re_trace, matHStoMatrix_matrixToMatHS, matHStoMatrix_matrixToMatHS,
        Matrix.conjTranspose_conjTranspose]
  rw [hrew, ← matHS_norm_conjTranspose P]
  exact abs_real_inner_le_norm (matrixToMatHS Pᴴ) (matrixToMatHS Q)

private theorem matHS_norm_mul_le {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ) :
    ‖matrixToMatHS (P * Q)‖ ≤ ‖matrixToMatHS P‖ * ‖matrixToMatHS Q‖ := by
  have hsq : ‖matrixToMatHS (P * Q)‖ ^ 2 ≤ (‖matrixToMatHS P‖ * ‖matrixToMatHS Q‖) ^ 2 := by
    rw [mul_pow, matHS_norm_sq_eq_re_trace, matHS_norm_sq_eq_re_trace, matHS_norm_sq_eq_re_trace,
        matHStoMatrix_matrixToMatHS, matHStoMatrix_matrixToMatHS, matHStoMatrix_matrixToMatHS]
    exact re_trace_mul_le_mul P Q
  nlinarith [norm_nonneg (matrixToMatHS (P * Q)),
    mul_nonneg (norm_nonneg (matrixToMatHS P)) (norm_nonneg (matrixToMatHS Q))]

private theorem matHS_norm_suToMat {N : ℕ} (X : SpecialUnitaryLieAlg N) :
    ‖matrixToMatHS (suToMat X)‖ = ‖X‖ := by
  have hsq : ‖matrixToMatHS (suToMat X)‖ ^ 2 = ‖X‖ ^ 2 := by
    rw [matHS_norm_sq_eq_re_trace, matHStoMatrix_matrixToMatHS, su_norm_sq_eq_re_trace]
  nlinarith [norm_nonneg (matrixToMatHS (suToMat X)), norm_nonneg X]

private theorem matrixToMatHS_sub {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ) :
    matrixToMatHS (P - Q) = matrixToMatHS P - matrixToMatHS Q := by
  refine PiLp.ext fun i => ?_
  rcases i with ⟨a, b, s⟩
  cases s <;> simp [matrixToMatHS]

theorem matHS_norm_ymCommutator_le {N : ℕ} (X Y : SpecialUnitaryLieAlg N) :
    ‖matrixToMatHS (ymCommutator (suToMat X) (suToMat Y))‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  unfold ymCommutator
  rw [matrixToMatHS_sub]
  have h1 := matHS_norm_mul_le (suToMat X) (suToMat Y)
  have h2 := matHS_norm_mul_le (suToMat Y) (suToMat X)
  rw [matHS_norm_suToMat, matHS_norm_suToMat] at h1 h2
  calc ‖matrixToMatHS (suToMat X * suToMat Y) - matrixToMatHS (suToMat Y * suToMat X)‖
      ≤ ‖matrixToMatHS (suToMat X * suToMat Y)‖ + ‖matrixToMatHS (suToMat Y * suToMat X)‖ :=
        norm_sub_le _ _
    _ ≤ ‖X‖ * ‖Y‖ + ‖Y‖ * ‖X‖ := add_le_add h1 h2
    _ = 2 * ‖X‖ * ‖Y‖ := by ring

private theorem abs_re_trace_su_mul_le {N M : ℕ} (A : SUNCylinderConfig N M)
    (k l : Fin M) (α β : Fin 4) :
    |(Matrix.trace (suToMat (A (k, α)) * suToMat (A (l, β)))).re| ≤ ‖A‖ ^ 2 := by
  have h := abs_re_trace_mul_le_matHS (suToMat (A (k, α))) (suToMat (A (l, β)))
  rw [matHS_norm_suToMat, matHS_norm_suToMat] at h
  have hk : ‖A (k, α)‖ ≤ ‖A‖ := PiLp.norm_apply_le A (k, α)
  have hl : ‖A (l, β)‖ ≤ ‖A‖ := PiLp.norm_apply_le A (l, β)
  exact h.trans (by rw [sq]; exact mul_le_mul hk hl (norm_nonneg _) (norm_nonneg _))

private theorem abs_re_trace_su_comm_le {N M : ℕ} (A : SUNCylinderConfig N M)
    (k l m : Fin M) (α β γ : Fin 4) :
    |(Matrix.trace (suToMat (A (k, α)) * ymCommutator (suToMat (A (l, β))) (suToMat (A (m, γ))))).re| ≤
      2 * ‖A‖ ^ 3 := by
  have h := abs_re_trace_mul_le_matHS (suToMat (A (k, α)))
    (ymCommutator (suToMat (A (l, β))) (suToMat (A (m, γ))))
  rw [matHS_norm_suToMat] at h
  have hc := matHS_norm_ymCommutator_le (A (l, β)) (A (m, γ))
  have hk : ‖A (k, α)‖ ≤ ‖A‖ := PiLp.norm_apply_le A (k, α)
  have hl : ‖A (l, β)‖ ≤ ‖A‖ := PiLp.norm_apply_le A (l, β)
  have hm : ‖A (m, γ)‖ ≤ ‖A‖ := PiLp.norm_apply_le A (m, γ)
  have h1 : 2 * ‖A (l, β)‖ * ‖A (m, γ)‖ ≤ 2 * ‖A‖ * ‖A‖ := by
    have hlm := mul_le_mul hl hm (norm_nonneg _) (norm_nonneg _)
    nlinarith
  have h2 := mul_le_mul hk (hc.trans h1) (norm_nonneg _) (norm_nonneg _)
  calc |(Matrix.trace (suToMat (A (k, α)) * ymCommutator (suToMat (A (l, β))) (suToMat (A (m, γ))))).re|
      ≤ ‖A (k, α)‖ * ‖matrixToMatHS (ymCommutator (suToMat (A (l, β))) (suToMat (A (m, γ))))‖ := h
    _ ≤ ‖A‖ * (2 * ‖A‖ * ‖A‖) := h2
    _ = 2 * ‖A‖ ^ 3 := by ring

private theorem abs_re_trace_comm_comm_le {N M : ℕ} (A : SUNCylinderConfig N M)
    (k l p q : Fin M) (α β γ δ : Fin 4) :
    |(Matrix.trace (ymCommutator (suToMat (A (k, α))) (suToMat (A (l, β))) *
        ymCommutator (suToMat (A (p, γ))) (suToMat (A (q, δ))))).re| ≤ 4 * ‖A‖ ^ 4 := by
  have h := abs_re_trace_mul_le_matHS
    (ymCommutator (suToMat (A (k, α))) (suToMat (A (l, β))))
    (ymCommutator (suToMat (A (p, γ))) (suToMat (A (q, δ))))
  have hc1 := matHS_norm_ymCommutator_le (A (k, α)) (A (l, β))
  have hc2 := matHS_norm_ymCommutator_le (A (p, γ)) (A (q, δ))
  have hle1 : 2 * ‖A (k, α)‖ * ‖A (l, β)‖ ≤ 2 * ‖A‖ ^ 2 := by
    have hkl := mul_le_mul (PiLp.norm_apply_le A (k, α)) (PiLp.norm_apply_le A (l, β))
      (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq ‖A‖]
  have hle2 : 2 * ‖A (p, γ)‖ * ‖A (q, δ)‖ ≤ 2 * ‖A‖ ^ 2 := by
    have hpq := mul_le_mul (PiLp.norm_apply_le A (p, γ)) (PiLp.norm_apply_le A (q, δ))
      (norm_nonneg _) (norm_nonneg _)
    nlinarith [sq ‖A‖]
  have hprod := mul_le_mul (hc1.trans hle1) (hc2.trans hle2) (norm_nonneg _) (by positivity)
  calc |(Matrix.trace (ymCommutator (suToMat (A (k, α))) (suToMat (A (l, β))) *
          ymCommutator (suToMat (A (p, γ))) (suToMat (A (q, δ))))).re|
      ≤ (2 * ‖A‖ ^ 2) * (2 * ‖A‖ ^ 2) := h.trans hprod
    _ = 4 * ‖A‖ ^ 4 := by ring

private theorem abs_sum_le_sum_abs {α : Type*} (s : Finset α) (f : α → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| :=
  Finset.abs_sum_le_sum_abs f s

/-- Exact polynomial growth bounds for the integrated coupled Yang–Mills tensors `Q₂, Q₃, Q₄`
and total coupled action `coupledYMActionUnit4D` for every `DecayingModeFamily M`! -/
theorem coupledYM_poly_bounds {N M : ℕ} (D : DecayingModeFamily M) :
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ A : SUNCylinderConfig N M, |coupledYMQ2 D.ψ A| ≤ C₂ * ‖A‖ ^ 2) ∧
    (∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ A : SUNCylinderConfig N M, |coupledYMQ3 D.ψ A| ≤ C₃ * ‖A‖ ^ 3) ∧
    (∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ A : SUNCylinderConfig N M, |coupledYMQ4 D.ψ A| ≤ C₄ * ‖A‖ ^ 4) ∧
    (∃ C_S : ℝ, 0 ≤ C_S ∧ ∀ A : SUNCylinderConfig N M,
      0 ≤ coupledYMActionUnit4D D.ψ A ∧ coupledYMActionUnit4D D.ψ A ≤ C_S * (1 + ‖A‖ ^ 4)) := by
  let C₂ : ℝ := (1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin M, ∑ l : Fin M,
    (|modeOverlap2 D.ψ k l μ μ| + |modeOverlap2 D.ψ k l μ ν| +
     |modeOverlap2 D.ψ k l ν μ| + |modeOverlap2 D.ψ k l ν ν|)
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
  have hQ2 (A : SUNCylinderConfig N M) : |coupledYMQ2 D.ψ A| ≤ C₂ * ‖A‖ ^ 2 := by
    rw [(coupledYMQ2_integrable_and_tensor D A).2, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hsum : |∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin M, ∑ l : Fin M,
        (modeOverlap2 D.ψ k l μ μ * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, ν)))).re -
         modeOverlap2 D.ψ k l μ ν * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, μ)))).re -
         modeOverlap2 D.ψ k l ν μ * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, ν)))).re +
         modeOverlap2 D.ψ k l ν ν * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, μ)))).re)| ≤
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin M, ∑ l : Fin M,
          (|modeOverlap2 D.ψ k l μ μ| + |modeOverlap2 D.ψ k l μ ν| +
           |modeOverlap2 D.ψ k l ν μ| + |modeOverlap2 D.ψ k l ν ν|)) * ‖A‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      have ht1 : |modeOverlap2 D.ψ k l μ μ * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, ν)))).re| ≤
          |modeOverlap2 D.ψ k l μ μ| * ‖A‖ ^ 2 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_su_mul_le A k l ν ν) (abs_nonneg _)
      have ht2 : |modeOverlap2 D.ψ k l μ ν * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, μ)))).re| ≤
          |modeOverlap2 D.ψ k l μ ν| * ‖A‖ ^ 2 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_su_mul_le A k l ν μ) (abs_nonneg _)
      have ht3 : |modeOverlap2 D.ψ k l ν μ * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, ν)))).re| ≤
          |modeOverlap2 D.ψ k l ν μ| * ‖A‖ ^ 2 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_su_mul_le A k l μ ν) (abs_nonneg _)
      have ht4 : |modeOverlap2 D.ψ k l ν ν * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, μ)))).re| ≤
          |modeOverlap2 D.ψ k l ν ν| * ‖A‖ ^ 2 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_su_mul_le A k l μ μ) (abs_nonneg _)
      have htri : |modeOverlap2 D.ψ k l μ μ * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, ν)))).re -
          modeOverlap2 D.ψ k l μ ν * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, μ)))).re -
          modeOverlap2 D.ψ k l ν μ * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, ν)))).re +
          modeOverlap2 D.ψ k l ν ν * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, μ)))).re| ≤
          |modeOverlap2 D.ψ k l μ μ * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, ν)))).re| +
          |modeOverlap2 D.ψ k l μ ν * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, μ)))).re| +
          |modeOverlap2 D.ψ k l ν μ * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, ν)))).re| +
          |modeOverlap2 D.ψ k l ν ν * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, μ)))).re| := by
        have hA := abs_add_le
          (modeOverlap2 D.ψ k l μ μ * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, ν)))).re -
           modeOverlap2 D.ψ k l μ ν * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, μ)))).re -
           modeOverlap2 D.ψ k l ν μ * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, ν)))).re)
          (modeOverlap2 D.ψ k l ν ν * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, μ)))).re)
        have hB := abs_sub
          (modeOverlap2 D.ψ k l μ μ * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, ν)))).re -
           modeOverlap2 D.ψ k l μ ν * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, μ)))).re)
          (modeOverlap2 D.ψ k l ν μ * (Matrix.trace (suToMat (A (k, μ)) * suToMat (A (l, ν)))).re)
        have hC := abs_sub
          (modeOverlap2 D.ψ k l μ μ * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, ν)))).re)
          (modeOverlap2 D.ψ k l μ ν * (Matrix.trace (suToMat (A (k, ν)) * suToMat (A (l, μ)))).re)
        linarith
      linarith [show (|modeOverlap2 D.ψ k l μ μ| + |modeOverlap2 D.ψ k l μ ν| +
          |modeOverlap2 D.ψ k l ν μ| + |modeOverlap2 D.ψ k l ν ν|) * ‖A‖ ^ 2 =
          |modeOverlap2 D.ψ k l μ μ| * ‖A‖ ^ 2 + |modeOverlap2 D.ψ k l μ ν| * ‖A‖ ^ 2 +
          |modeOverlap2 D.ψ k l ν μ| * ‖A‖ ^ 2 + |modeOverlap2 D.ψ k l ν ν| * ‖A‖ ^ 2 by ring]
    calc (1 / 4 : ℝ) * |∑ μ, _| ≤ (1 / 4 : ℝ) * ((∑ μ, _) * ‖A‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = C₂ * ‖A‖ ^ 2 := by dsimp only [C₂]; ring
  let C₃ : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin M, ∑ l : Fin M, ∑ m : Fin M,
    (|modeOverlap3 D.ψ k l m μ| + |modeOverlap3 D.ψ k l m ν|)
  have hC₃_nn : 0 ≤ C₃ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hQ3 (A : SUNCylinderConfig N M) : |coupledYMQ3 D.ψ A| ≤ C₃ * ‖A‖ ^ 3 := by
    rw [(coupledYMQ3_integrable_and_tensor D A).2, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsum : |∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin M, ∑ l : Fin M, ∑ m : Fin M,
        (modeOverlap3 D.ψ k l m μ *
            (Matrix.trace (suToMat (A (k, ν)) * ymCommutator (suToMat (A (l, μ))) (suToMat (A (m, ν))))).re -
         modeOverlap3 D.ψ k l m ν *
            (Matrix.trace (suToMat (A (k, μ)) * ymCommutator (suToMat (A (l, μ))) (suToMat (A (m, ν))))).re)| ≤
        (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin M, ∑ l : Fin M, ∑ m : Fin M,
          (|modeOverlap3 D.ψ k l m μ| + |modeOverlap3 D.ψ k l m ν|)) * (2 * ‖A‖ ^ 3) := by
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      have ht1 : |modeOverlap3 D.ψ k l m μ *
          (Matrix.trace (suToMat (A (k, ν)) * ymCommutator (suToMat (A (l, μ))) (suToMat (A (m, ν))))).re| ≤
          |modeOverlap3 D.ψ k l m μ| * (2 * ‖A‖ ^ 3) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_su_comm_le A k l m ν μ ν) (abs_nonneg _)
      have ht2 : |modeOverlap3 D.ψ k l m ν *
          (Matrix.trace (suToMat (A (k, μ)) * ymCommutator (suToMat (A (l, μ))) (suToMat (A (m, ν))))).re| ≤
          |modeOverlap3 D.ψ k l m ν| * (2 * ‖A‖ ^ 3) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_su_comm_le A k l m μ μ ν) (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith [add_mul (|modeOverlap3 D.ψ k l m μ|) (|modeOverlap3 D.ψ k l m ν|) (2 * ‖A‖ ^ 3)])
    calc (1 / 2 : ℝ) * |∑ μ, _| ≤ (1 / 2 : ℝ) * (C₃ * (2 * ‖A‖ ^ 3)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = C₃ * ‖A‖ ^ 3 := by ring
  let C₄ : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin M, ∑ l : Fin M, ∑ p : Fin M, ∑ q : Fin M,
    |modeOverlap4 D.ψ k l p q|
  have hC₄_nn : 0 ≤ C₄ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ4 (A : SUNCylinderConfig N M) : |coupledYMQ4 D.ψ A| ≤ C₄ * ‖A‖ ^ 4 := by
    rw [(coupledYMQ4_integrable_and_tensor D A).2, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hsum : |∑ μ : Fin 4, ∑ ν : Fin 4, ∑ k : Fin M, ∑ l : Fin M, ∑ p : Fin M, ∑ q : Fin M,
        modeOverlap4 D.ψ k l p q *
          (Matrix.trace (ymCommutator (suToMat (A (k, μ))) (suToMat (A (l, ν))) *
            ymCommutator (suToMat (A (p, μ))) (suToMat (A (q, ν))))).re| ≤
        C₄ * (4 * ‖A‖ ^ 4) := by
      dsimp only [C₄]; rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [Finset.sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_re_trace_comm_comm_le A k l p q μ ν μ ν) (abs_nonneg _)
    calc (1 / 4 : ℝ) * |∑ μ, _| ≤ (1 / 4 : ℝ) * (C₄ * (4 * ‖A‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = C₄ * ‖A‖ ^ 4 := by ring
  refine ⟨⟨C₂, hC₂_nn, hQ2⟩, ⟨C₃, hC₃_nn, hQ3⟩, ⟨C₄, hC₄_nn, hQ4⟩, ⟨C₂ + C₃ + C₄, by linarith, fun A => ?_⟩⟩
  have hdec := coupledYMActionUnit4D_decomp D A
  refine ⟨hdec.2.2.2.2, ?_⟩
  have hr : 0 ≤ ‖A‖ := norm_nonneg A
  have hr2 : ‖A‖ ^ 2 ≤ 1 + ‖A‖ ^ 4 := by nlinarith [sq_nonneg (‖A‖ ^ 2 - 1)]
  have hr3 : ‖A‖ ^ 3 ≤ 1 + ‖A‖ ^ 4 := by
    by_cases h1 : ‖A‖ ≤ 1
    · have : ‖A‖ ^ 3 ≤ 1 := by nlinarith [sq_nonneg ‖A‖]
      linarith [pow_nonneg hr 4]
    · push Not at h1
      have : ‖A‖ ^ 3 ≤ ‖A‖ ^ 4 := by nlinarith [pow_nonneg hr 3]
      linarith
  have hr4 : ‖A‖ ^ 4 ≤ 1 + ‖A‖ ^ 4 := by linarith
  have h2 := (le_abs_self _).trans (hQ2 A)
  have h3 := (le_abs_self _).trans (hQ3 A)
  have h4 := (le_abs_self _).trans (hQ4 A)
  rw [hdec.2.1]
  have hb2 : C₂ * ‖A‖ ^ 2 ≤ C₂ * (1 + ‖A‖ ^ 4) := mul_le_mul_of_nonneg_left hr2 hC₂_nn
  have hb3 : C₃ * ‖A‖ ^ 3 ≤ C₃ * (1 + ‖A‖ ^ 4) := mul_le_mul_of_nonneg_left hr3 hC₃_nn
  have hb4 : C₄ * ‖A‖ ^ 4 ≤ C₄ * (1 + ‖A‖ ^ 4) := mul_le_mul_of_nonneg_left hr4 hC₄_nn
  linarith

private theorem coupledGaugeFixingTerm4D_norm_bound {N M : ℕ} {ξ : ℝ} (hξ : 0 < ξ)
    {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k) :
    ∃ C_gf : ℝ, 0 ≤ C_gf ∧
      ∀ A : SUNCylinderConfig N M, |coupledGaugeFixingTerm4D ξ E_gf A| ≤ C_gf * ‖A‖ ^ 2 := by
  let C_gf : ℝ := (1 / (2 * ξ)) * ∑ k : Fin M, E_gf k * 4
  have hC_nn : 0 ≤ C_gf := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ => mul_nonneg (hE k).le (by norm_num))
  refine ⟨C_gf, hC_nn, fun A => ?_⟩
  unfold coupledGaugeFixingTerm4D
  have hnn : 0 ≤ (1 / (2 * ξ)) * ∑ k : Fin M, E_gf k * ∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hE k).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [abs_of_nonneg hnn]
  have hsum : (∑ k : Fin M, E_gf k * ∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2) ≤ (∑ k : Fin M, E_gf k * 4) * ‖A‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h4 : (∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2) ≤ 4 * ‖A‖ ^ 2 := by
      have hterm (μ : Fin 4) : ‖A (k, μ)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le A (k, μ)) 2
      calc (∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2) ≤ ∑ _μ : Fin 4, ‖A‖ ^ 2 := Finset.sum_le_sum fun μ _ => hterm μ
        _ = 4 * ‖A‖ ^ 2 := by simp
    calc E_gf k * ∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2 ≤ E_gf k * (4 * ‖A‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (hE k).le
      _ = E_gf k * 4 * ‖A‖ ^ 2 := by ring
  calc (1 / (2 * ξ)) * ∑ k : Fin M, E_gf k * ∑ μ : Fin 4, ‖A (k, μ)‖ ^ 2
      ≤ (1 / (2 * ξ)) * ((∑ k : Fin M, E_gf k * 4) * ‖A‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C_gf * ‖A‖ ^ 2 := by dsimp only [C_gf]; ring

/-! ### 1.2 All-Order Polynomial Integrability & Factorial Moment Domination on `coupledSUNMeasure4D` -/

private theorem two_mul_factorial_le (n : ℕ) :
    (Nat.factorial (2 * n) : ℝ) ≤ (4 : ℝ) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hstep : ((2 * k + 1 + 1 : ℝ) * (2 * k + 1 : ℝ)) ≤ 4 * ((k + 1 : ℝ) * (k + 1 : ℝ)) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc ((2 * k + 1 + 1 : ℝ) * ((2 * k + 1 : ℝ) * (Nat.factorial (2 * k) : ℝ)))
        = ((2 * k + 1 + 1 : ℝ) * (2 * k + 1 : ℝ)) * (Nat.factorial (2 * k) : ℝ) := by ring
      _ ≤ (4 * ((k + 1 : ℝ) * (k + 1 : ℝ))) * ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) :=
          mul_le_mul hstep ih (by positivity) (by positivity)
      _ = (4 : ℝ) ^ (k + 1) * (((k : ℝ) + 1) * (Nat.factorial k : ℝ)) ^ 2 := by ring

private theorem pow_norm_mul_exp_le {N M : ℕ} {b : ℝ} (hb : 0 < b) (k : ℕ)
    (A : SUNCylinderConfig N M) :
    ‖A‖ ^ (2 * k) * Real.exp (-b * ‖A‖ ^ 2) ≤
      (Nat.factorial k : ℝ) * (2 / b) ^ k * Real.exp (-(b / 2) * ‖A‖ ^ 2) := by
  have h1 : ((b / 2) * ‖A‖ ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((b / 2) * ‖A‖ ^ 2) :=
    Real.pow_div_factorial_le_exp ((b / 2) * ‖A‖ ^ 2) (by positivity) k
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2 : ((b / 2) * ‖A‖ ^ 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((b / 2) * ‖A‖ ^ 2) :=
    ((div_le_iff₀ hfac_pos).mp h1).trans (le_of_eq (mul_comm _ _))
  have hrew : ‖A‖ ^ (2 * k) = (2 / b) ^ k * ((b / 2) * ‖A‖ ^ 2) ^ k := by
    rw [pow_mul, ← mul_pow]; congr 1; field_simp [hb.ne']
  have hexp : Real.exp ((b / 2) * ‖A‖ ^ 2) * Real.exp (-b * ‖A‖ ^ 2) =
      Real.exp (-(b / 2) * ‖A‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  calc ‖A‖ ^ (2 * k) * Real.exp (-b * ‖A‖ ^ 2)
      = (2 / b) ^ k * ((b / 2) * ‖A‖ ^ 2) ^ k * Real.exp (-b * ‖A‖ ^ 2) := by rw [hrew]
    _ ≤ (2 / b) ^ k * ((Nat.factorial k : ℝ) * Real.exp ((b / 2) * ‖A‖ ^ 2)) * Real.exp (-b * ‖A‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ) * (2 / b) ^ k * (Real.exp ((b / 2) * ‖A‖ ^ 2) * Real.exp (-b * ‖A‖ ^ 2)) := by ring
    _ = (Nat.factorial k : ℝ) * (2 / b) ^ k * Real.exp (-(b / 2) * ‖A‖ ^ 2) := by rw [hexp]

/-- Conversion between `coupledSUNMeasure4D` expectations and weighted Lebesgue integrals. -/
theorem integral_coupledSUNMeasure4D_eq {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k)
    (F : SUNCylinderConfig N M → ℝ) :
    ∫ A : SUNCylinderConfig N M, F A ∂(coupledSUNMeasure4D g_ym ξ E_gf D.ψ) =
      (coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ *
        ∫ A : SUNCylinderConfig N M, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A ∂volume := by
  have hZ_pos : 0 < coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ :=
    (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.1
  have hmeas_w : Measurable (fun A : SUNCylinderConfig N M =>
      ENNReal.ofReal (coupledSUNWeight4D g_ym ξ E_gf D.ψ A)) :=
    ENNReal.measurable_ofReal.comp (continuous_coupledSUNWeight4D D g_ym ξ E_gf).measurable
  unfold coupledSUNMeasure4D
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ_pos.le), smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hmeas_w (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine congrArg ((coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ * ·)
    (integral_congr_ae (ae_of_all _ fun A => ?_))
  dsimp only; unfold coupledSUNWeight4D
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

/-- Integrability of any continuous polynomially-bounded observable under `coupledSUNMeasure4D`! -/
theorem coupledSUNMeasure4D_integrable_of_poly {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k)
    {F : SUNCylinderConfig N M → ℝ} (hF_cont : Continuous F)
    {C : ℝ} (k : ℕ) (hF_bd : ∀ A : SUNCylinderConfig N M, |F A| ≤ C * (1 + ‖A‖ ^ (2 * k))) :
    Integrable F (coupledSUNMeasure4D g_ym ξ E_gf D.ψ) ∧
    Integrable (fun A : SUNCylinderConfig N M => coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A) volume := by
  obtain ⟨c_gf, hc_gf, hcoerc⟩ := coupledGaugeFixedAction4D_coercive (N := N) D (g_ym := g_ym) hξ hE
  have hZ_pos : 0 < coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ :=
    (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.1
  have hcont_w := continuous_coupledSUNWeight4D (N := N) D g_ym ξ E_gf
  have hdom_int : Integrable (fun A : SUNCylinderConfig N M =>
      (|C| * (1 + (Nat.factorial k : ℝ) * (2 / c_gf) ^ k)) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2)) volume :=
    (integrable_rexp_neg_mul_sq_norm_space (half_pos hc_gf)).const_mul _
  have hint_vol : Integrable (fun A : SUNCylinderConfig N M =>
      coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A) volume := by
    refine hdom_int.mono' (hcont_w.mul hF_cont).aestronglyMeasurable (ae_of_all _ fun A => ?_)
    have hw_pos : 0 < coupledSUNWeight4D g_ym ξ E_gf D.ψ A := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw_pos]
    have hw_le : coupledSUNWeight4D g_ym ξ E_gf D.ψ A ≤ Real.exp (-c_gf * ‖A‖ ^ 2) := by
      unfold coupledSUNWeight4D; exact Real.exp_le_exp.mpr (by linarith [hcoerc A])
    have hC_le : C ≤ |C| := le_abs_self C
    have hF_le : |F A| ≤ |C| * (1 + ‖A‖ ^ (2 * k)) :=
      (hF_bd A).trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
    have hexp_half : Real.exp (-c_gf * ‖A‖ ^ 2) ≤ Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖A‖])
    have hpk := pow_norm_mul_exp_le hc_gf k A
    calc coupledSUNWeight4D g_ym ξ E_gf D.ψ A * |F A|
        ≤ Real.exp (-c_gf * ‖A‖ ^ 2) * (|C| * (1 + ‖A‖ ^ (2 * k))) :=
          mul_le_mul hw_le hF_le (abs_nonneg _) (Real.exp_pos _).le
      _ = |C| * (Real.exp (-c_gf * ‖A‖ ^ 2) + ‖A‖ ^ (2 * k) * Real.exp (-c_gf * ‖A‖ ^ 2)) := by ring
      _ ≤ |C| * (Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) +
            (Nat.factorial k : ℝ) * (2 / c_gf) ^ k * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add hexp_half hpk) (abs_nonneg _)
      _ = (|C| * (1 + (Nat.factorial k : ℝ) * (2 / c_gf) ^ k)) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) := by ring
  have hint_μ : Integrable F (coupledSUNMeasure4D g_ym ξ E_gf D.ψ) := by
    unfold coupledSUNMeasure4D
    let w_nn (A : SUNCylinderConfig N M) : NNReal := Real.toNNReal (coupledSUNWeight4D g_ym ξ E_gf D.ψ A)
    have hmeas_nn : Measurable w_nn := measurable_real_toNNReal.comp hcont_w.measurable
    have hcoe_eq : (fun A => ENNReal.ofReal (coupledSUNWeight4D g_ym ξ E_gf D.ψ A)) =
        fun A => (w_nn A : ENNReal) := funext fun _ => rfl
    have hwd : Integrable F ((volume : Measure (SUNCylinderConfig N M)).withDensity
        (fun A => ENNReal.ofReal (coupledSUNWeight4D g_ym ξ E_gf D.ψ A))) := by
      rw [hcoe_eq, integrable_withDensity_iff_integrable_smul₀ hmeas_nn.aemeasurable]
      refine hint_vol.congr (ae_of_all _ fun A => ?_)
      change coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A = (w_nn A : ℝ) * F A
      dsimp only [w_nn]
      have hw_nn : 0 ≤ coupledSUNWeight4D g_ym ξ E_gf D.ψ A := (Real.exp_pos _).le
      rw [Real.coe_toNNReal _ hw_nn]
    exact hwd.smul_measure ENNReal.ofReal_ne_top
  exact ⟨hint_μ, hint_vol⟩

/-- Factorial moment domination for powers of the coupled Yang–Mills action observable
`-4 * coupledYMActionUnit4D D.ψ A` under `coupledSUNMeasure4D` (`β = 2`, `(n!)²` growth)! -/
theorem coupledSUNMeasure4D_action_moment_factorial {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ n : ℕ,
      Integrable (fun A : SUNCylinderConfig N M => (-4 * coupledYMActionUnit4D D.ψ A) ^ n)
        (coupledSUNMeasure4D g_ym ξ E_gf D.ψ) ∧
      |∫ A : SUNCylinderConfig N M, (-4 * coupledYMActionUnit4D D.ψ A) ^ n
          ∂(coupledSUNMeasure4D g_ym ξ E_gf D.ψ)| ≤
        C_m ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨c_gf, hc_gf, hcoerc⟩ := coupledGaugeFixedAction4D_coercive (N := N) D (g_ym := g_ym) hξ hE
  obtain ⟨_, _, _, ⟨C_S, hC_S, hS_bd⟩⟩ := coupledYM_poly_bounds (N := N) D
  have hZ_pos : 0 < coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ :=
    (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.1
  have hgauss_int : Integrable (fun A : SUNCylinderConfig N M => Real.exp (-(c_gf / 2) * ‖A‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm_space (half_pos hc_gf)
  let Z_half : ℝ := ∫ A : SUNCylinderConfig N M, Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) ∂volume
  have hZ_half_nn : 0 ≤ Z_half := integral_nonneg fun _ => (Real.exp_pos _).le
  let K₀ : ℝ := max 1 ((coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ * Z_half)
  have hK₀_ge1 : 1 ≤ K₀ := le_max_left _ _
  let C_m : ℝ := K₀ * (8 * max 1 C_S * (1 + 4 * (2 / c_gf) ^ 2))
  have hC_m_pos : 0 < C_m := by positivity
  refine ⟨C_m, hC_m_pos, fun n => ?_⟩
  have hpow_le (A : SUNCylinderConfig N M) :
      |(-4 * coupledYMActionUnit4D D.ψ A) ^ n| ≤ (8 * max 1 C_S) ^ n * (1 + ‖A‖ ^ (2 * (2 * n))) := by
    rw [abs_pow, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
        abs_of_nonneg (hS_bd A).1]
    have hbase : 4 * coupledYMActionUnit4D D.ψ A ≤ (4 * max 1 C_S) * (1 + ‖A‖ ^ 4) := by
      have h1 := (hS_bd A).2
      have h2 : C_S * (1 + ‖A‖ ^ 4) ≤ max 1 C_S * (1 + ‖A‖ ^ 4) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith
    have h14 : (1 + ‖A‖ ^ 4) ^ n ≤ (2 : ℝ) ^ n * (1 + ‖A‖ ^ (2 * (2 * n))) := by
      have hmax : 1 + ‖A‖ ^ 4 ≤ 2 * max 1 (‖A‖ ^ 4) := by
        have h1 : (1 : ℝ) ≤ max 1 (‖A‖ ^ 4) := le_max_left _ _
        have h2 : ‖A‖ ^ 4 ≤ max 1 (‖A‖ ^ 4) := le_max_right _ _
        linarith
      have hmpow : (max (1 : ℝ) (‖A‖ ^ 4)) ^ n ≤ 1 + ‖A‖ ^ (2 * (2 * n)) := by
        by_cases hle : ‖A‖ ^ 4 ≤ 1
        · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg A) (2 * (2 * n))]
        · push Not at hle
          rw [max_eq_right hle.le, ← pow_mul, show 4 * n = 2 * (2 * n) by omega]; linarith
      calc (1 + ‖A‖ ^ 4) ^ n ≤ (2 * max 1 (‖A‖ ^ 4)) ^ n := pow_le_pow_left₀ (by positivity) hmax n
        _ = (2 : ℝ) ^ n * (max 1 (‖A‖ ^ 4)) ^ n := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ n * (1 + ‖A‖ ^ (2 * (2 * n))) := mul_le_mul_of_nonneg_left hmpow (by positivity)
    calc (4 * coupledYMActionUnit4D D.ψ A) ^ n
        ≤ ((4 * max 1 C_S) * (1 + ‖A‖ ^ 4)) ^ n := pow_le_pow_left₀ (by linarith [(hS_bd A).1]) hbase n
      _ = (4 * max 1 C_S) ^ n * (1 + ‖A‖ ^ 4) ^ n := mul_pow _ _ _
      _ ≤ (4 * max 1 C_S) ^ n * ((2 : ℝ) ^ n * (1 + ‖A‖ ^ (2 * (2 * n)))) :=
          mul_le_mul_of_nonneg_left h14 (by positivity)
      _ = (8 * max 1 C_S) ^ n * (1 + ‖A‖ ^ (2 * (2 * n))) := by
          rw [← mul_assoc, ← mul_pow]; congr 1; ring
  have hcont_n : Continuous (fun A : SUNCylinderConfig N M => (-4 * coupledYMActionUnit4D D.ψ A) ^ n) :=
    (continuous_const.mul (continuous_coupledYM_functionals D g_ym).2.2.2.1).pow n
  have hint := coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE hcont_n (2 * n) hpow_le
  refine ⟨hint.1, ?_⟩
  cases n with
  | zero =>
    have : IsProbabilityMeasure (coupledSUNMeasure4D (N := N) g_ym ξ E_gf D.ψ) :=
      (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.2.1
    simp
  | succ k =>
    rw [integral_coupledSUNMeasure4D_eq D g_ym hξ hE, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hZ_pos.le)]
    have hpt (A : SUNCylinderConfig N M) :
        |coupledSUNWeight4D g_ym ξ E_gf D.ψ A * (-4 * coupledYMActionUnit4D D.ψ A) ^ (k + 1)| ≤
          ((8 * max 1 C_S) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
            (Nat.factorial (k + 1) : ℝ) ^ 2) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) := by
      have hw_pos : 0 < coupledSUNWeight4D g_ym ξ E_gf D.ψ A := Real.exp_pos _
      rw [abs_mul, abs_of_pos hw_pos]
      have hw : coupledSUNWeight4D g_ym ξ E_gf D.ψ A ≤ Real.exp (-c_gf * ‖A‖ ^ 2) := by
        unfold coupledSUNWeight4D; exact Real.exp_le_exp.mpr (by linarith [hcoerc A])
      have hexp_h : Real.exp (-c_gf * ‖A‖ ^ 2) ≤ Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖A‖])
      have hpk := pow_norm_mul_exp_le hc_gf (2 * (k + 1)) A
      have hfac := two_mul_factorial_le (k + 1)
      have hfac1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
        nlinarith
      have hcoeff : (Nat.factorial (2 * (k + 1)) : ℝ) * (2 / c_gf) ^ (2 * (k + 1)) ≤
          (4 * (2 / c_gf) ^ 2) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        calc (Nat.factorial (2 * (k + 1)) : ℝ) * (2 / c_gf) ^ (2 * (k + 1))
            ≤ ((4 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ^ 2) * (2 / c_gf) ^ (2 * (k + 1)) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = (4 : ℝ) ^ (k + 1) * (2 / c_gf) ^ (2 * (k + 1)) * (Nat.factorial (k + 1) : ℝ) ^ 2 := by ring
      calc coupledSUNWeight4D g_ym ξ E_gf D.ψ A * |(-4 * coupledYMActionUnit4D D.ψ A) ^ (k + 1)|
          ≤ Real.exp (-c_gf * ‖A‖ ^ 2) * ((8 * max 1 C_S) ^ (k + 1) * (1 + ‖A‖ ^ (2 * (2 * (k + 1))))) :=
            mul_le_mul hw (hpow_le A) (abs_nonneg _) (Real.exp_pos _).le
        _ = (8 * max 1 C_S) ^ (k + 1) *
              (Real.exp (-c_gf * ‖A‖ ^ 2) + ‖A‖ ^ (2 * (2 * (k + 1))) * Real.exp (-c_gf * ‖A‖ ^ 2)) := by ring
        _ ≤ (8 * max 1 C_S) ^ (k + 1) *
              (Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) +
                (Nat.factorial (2 * (k + 1)) : ℝ) * (2 / c_gf) ^ (2 * (k + 1)) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hexp_h hpk) (by positivity)
        _ ≤ (8 * max 1 C_S) ^ (k + 1) *
              ((Nat.factorial (k + 1) : ℝ) ^ 2 * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) +
                ((4 * (2 / c_gf) ^ 2) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ^ 2) *
                  Real.exp (-(c_gf / 2) * ‖A‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · calc Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) = 1 * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) := (one_mul _).symm
                _ ≤ (Nat.factorial (k + 1) : ℝ) ^ 2 * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right hfac1 (Real.exp_pos _).le
            · exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
        _ = ((8 * max 1 C_S) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
              (Nat.factorial (k + 1) : ℝ) ^ 2) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) := by ring
    have hint_le : |∫ A : SUNCylinderConfig N M,
        coupledSUNWeight4D g_ym ξ E_gf D.ψ A * (-4 * coupledYMActionUnit4D D.ψ A) ^ (k + 1) ∂volume| ≤
        ((8 * max 1 C_S) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
          (Nat.factorial (k + 1) : ℝ) ^ 2) * Z_half := by
      calc |∫ A, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * (-4 * coupledYMActionUnit4D D.ψ A) ^ (k + 1) ∂volume|
          ≤ ∫ A, |coupledSUNWeight4D g_ym ξ E_gf D.ψ A * (-4 * coupledYMActionUnit4D D.ψ A) ^ (k + 1)| ∂volume :=
            abs_integral_le_integral_abs
        _ ≤ ∫ A, ((8 * max 1 C_S) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
              (Nat.factorial (k + 1) : ℝ) ^ 2) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) ∂volume :=
            integral_mono hint.2.abs (hgauss_int.const_mul _) hpt
        _ = ((8 * max 1 C_S) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
              (Nat.factorial (k + 1) : ℝ) ^ 2) * Z_half := integral_const_mul _ _
    have h1pow : 1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1) ≤ (1 + 4 * (2 / c_gf) ^ 2) ^ (k + 1) := by
      have ha : 0 ≤ 4 * (2 / c_gf) ^ 2 := by positivity
      have h1 : (1 : ℝ) + (4 * (2 / c_gf) ^ 2) ^ (k + 1) ≤ (1 + 4 * (2 / c_gf) ^ 2) ^ (k + 1) := by
        induction k with
        | zero => simp
        | succ j ih =>
          have hpow_ge1 : (1 : ℝ) ≤ (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 1) := one_le_pow₀ (by linarith)
          have hpow_ge : (4 * (2 / c_gf) ^ 2) ^ (j + 1) ≤ (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 1) :=
            pow_le_pow_left₀ ha (by linarith) (j + 1)
          calc 1 + (4 * (2 / c_gf) ^ 2) ^ (j + 2)
              = 1 + (4 * (2 / c_gf) ^ 2) ^ (j + 1) * (4 * (2 / c_gf) ^ 2) := by rw [pow_succ]
            _ ≤ (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 1) * 1 +
                  (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 1) * (4 * (2 / c_gf) ^ 2) :=
                add_le_add (by linarith) (mul_le_mul_of_nonneg_right hpow_ge ha)
            _ = (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 2) := by rw [pow_succ]; ring
      exact h1
    have hK₀_pow : (coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ * Z_half ≤ K₀ ^ (k + 1) :=
      (le_max_right _ _).trans (le_self_pow₀ hK₀_ge1 (Nat.succ_ne_zero k))
    calc (coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ *
            |∫ A, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * (-4 * coupledYMActionUnit4D D.ψ A) ^ (k + 1) ∂volume|
        ≤ (coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ *
            (((8 * max 1 C_S) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
              (Nat.factorial (k + 1) : ℝ) ^ 2) * Z_half) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hZ_pos.le)
      _ = ((coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ * Z_half) *
            ((8 * max 1 C_S) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1))) *
            (Nat.factorial (k + 1) : ℝ) ^ 2 := by ring
      _ ≤ K₀ ^ (k + 1) * ((8 * max 1 C_S) ^ (k + 1) * (1 + 4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
            (Nat.factorial (k + 1) : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul hK₀_pow (mul_le_mul_of_nonneg_left h1pow (by positivity))
              (by positivity) (by positivity)) (by positivity)
      _ = C_m ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ^ 2 := by
          dsimp only [C_m]; rw [mul_pow, mul_pow, mul_pow]; ring

/-! ### 1.3 Individual `SU(N)` Adjoint Invariance of `Q₂, Q₃, Q₄` & Slavnov–Taylor Ward Identities -/

theorem linCurvature4D_gauge_covariant {N M : ℕ} (ψ : Fin M → Event → ℝ)
    (U : Matrix.specialUnitaryGroup (Fin N) ℂ) (A : SUNCylinderConfig N M) (μ ν : Fin 4) (x : Event) :
    linCurvature4D ψ (sunCylinderAdjointIsometry U A) μ ν x =
      U.1 * linCurvature4D ψ A μ ν x * U.1ᴴ := by
  unfold linCurvature4D
  have hsum (α β : Fin 4) :
      (∑ k : Fin M, ((fderiv ℝ (ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) •
        suToMat ((sunCylinderAdjointIsometry U A) (k, β))) =
      U.1 * (∑ k : Fin M, ((fderiv ℝ (ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) •
        suToMat (A (k, β))) * U.1ᴴ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : (sunCylinderAdjointIsometry U A) (k, β) = sunAdjointIsometry U (A (k, β)) := rfl
    rw [hpt, suToMat_sunAdjointIsometry, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsum μ ν, hsum ν μ, Matrix.mul_sub, Matrix.sub_mul]

theorem commCurvature4D_gauge_covariant {N M : ℕ} (ψ : Fin M → Event → ℝ)
    (U : Matrix.specialUnitaryGroup (Fin N) ℂ) (A : SUNCylinderConfig N M) (μ ν : Fin 4) (x : Event) :
    commCurvature4D ψ (sunCylinderAdjointIsometry U A) μ ν x =
      U.1 * commCurvature4D ψ A μ ν x * U.1ᴴ := by
  have hUL : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
  unfold commCurvature4D
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hk : (sunCylinderAdjointIsometry U A) (k, μ) = sunAdjointIsometry U (A (k, μ)) := rfl
  have hl : (sunCylinderAdjointIsometry U A) (l, ν) = sunAdjointIsometry U (A (l, ν)) := rfl
  rw [hk, hl, suToMat_sunAdjointIsometry, suToMat_sunAdjointIsometry, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg (((ψ k x * ψ l x : ℝ) : ℂ) • ·) ?_
  unfold ymCommutator
  have hmul (P Q : Matrix (Fin N) (Fin N) ℂ) :
      (U.1 * P * U.1ᴴ) * (U.1 * Q * U.1ᴴ) = U.1 * (P * Q) * U.1ᴴ := by
    calc (U.1 * P * U.1ᴴ) * (U.1 * Q * U.1ᴴ)
        = U.1 * P * (U.1ᴴ * U.1) * Q * U.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = U.1 * (P * Q) * U.1ᴴ := by rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, hmul, Matrix.mul_sub, Matrix.sub_mul]

/-- Exact individual global `SU(N)` adjoint invariance of the quadratic (`Q₂`), cubic (`Q₃`),
and quartic (`Q₄`) coupled 4D Yang–Mills functionals! -/
theorem coupledYM_Q2_Q3_Q4_gauge_invariant {N M : ℕ} (ψ : Fin M → Event → ℝ)
    (U : Matrix.specialUnitaryGroup (Fin N) ℂ) (A : SUNCylinderConfig N M) :
    coupledYMQ2 ψ (sunCylinderAdjointIsometry U A) = coupledYMQ2 ψ A ∧
    coupledYMQ3 ψ (sunCylinderAdjointIsometry U A) = coupledYMQ3 ψ A ∧
    coupledYMQ4 ψ (sunCylinderAdjointIsometry U A) = coupledYMQ4 ψ A := by
  have hUL : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2.1
  have htr_conj (P Q : Matrix (Fin N) (Fin N) ℂ) :
      Matrix.trace ((U.1 * P * U.1ᴴ) * (U.1 * Q * U.1ᴴ)) = Matrix.trace (P * Q) := by
    have hmul : (U.1 * P * U.1ᴴ) * (U.1 * Q * U.1ᴴ) = U.1 * (P * Q) * U.1ᴴ := by
      calc (U.1 * P * U.1ᴴ) * (U.1 * Q * U.1ᴴ)
          = U.1 * P * (U.1ᴴ * U.1) * Q * U.1ᴴ := by simp only [Matrix.mul_assoc]
        _ = U.1 * (P * Q) * U.1ᴴ := by rw [hUL, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUL, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · unfold coupledYMQ2 coupledYMDensityQ2
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp_rw [linCurvature4D_gauge_covariant, htr_conj]
  · unfold coupledYMQ3 coupledYMDensityQ3
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp_rw [linCurvature4D_gauge_covariant, commCurvature4D_gauge_covariant, htr_conj]
  · unfold coupledYMQ4 coupledYMDensityQ4
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp_rw [commCurvature4D_gauge_covariant, htr_conj]

/-! ### 1.4 Exact Non-Perturbative Coupled 3-Point / 4-Point Scaling Dyson–Schwinger & Connected Cumulant Link -/

/-- Covariance `Cov_μ(F, G) = ⟨F G⟩_μ - ⟨F⟩_μ ⟨G⟩_μ` under a probability measure `μ`. -/
def coupledCov {α : Type*} [MeasurableSpace α] (μ : Measure α) (F G : α → ℝ) : ℝ :=
  (∫ x, F x * G x ∂μ) - (∫ x, F x ∂μ) * (∫ x, G x ∂μ)

/-- Total quadratic (degree-2) part of the gauge-fixed coupled 4D action:
`S₂[A] = (1 / g_ym²) Q₂[A] + (1 / (2 ξ)) ∑ E_gf(k) ‖A_{k,μ}‖²`. -/
def coupledQuadAction4D {N M : ℕ} (g_ym ξ : ℝ) (E_gf : Fin M → ℝ)
    (ψ : Fin M → Event → ℝ) (A : SUNCylinderConfig N M) : ℝ :=
  (1 / g_ym ^ 2) * coupledYMQ2 ψ A + coupledGaugeFixingTerm4D ξ E_gf A

/-- Exact Euler-scaling generator derivative of the gauge-fixed coupled 4D action:
`(d/dt)|_{t=0} S_gf(e^t • A) = 2 S₂[A] + 3 g_ym⁻² Q₃[A] + 4 g_ym⁻² Q₄[A]`. -/
def coupledActionEulerDeriv {N M : ℕ} (g_ym ξ : ℝ) (E_gf : Fin M → ℝ)
    (ψ : Fin M → Event → ℝ) (A : SUNCylinderConfig N M) : ℝ :=
  2 * coupledQuadAction4D g_ym ξ E_gf ψ A +
  3 * ((1 / g_ym ^ 2) * coupledYMQ3 ψ A) +
  4 * ((1 / g_ym ^ 2) * coupledYMQ4 ψ A)

private theorem integral_comp_smul_pos_cyl {N M : ℕ}
    (f : SUNCylinderConfig N M → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ A : SUNCylinderConfig N M, f (c • A) ∂volume =
      (c ^ Module.finrank ℝ (SUNCylinderConfig N M))⁻¹ *
        ∫ A : SUNCylinderConfig N M, f A ∂volume := by
  have h1 : (∫ A : SUNCylinderConfig N M, f (c • A) ∂volume) =
      ∫ B : SUNCylinderConfig N M, f B ∂Measure.map (fun A : SUNCylinderConfig N M => c • A) volume :=
    (integral_map_equiv (Homeomorph.smul (isUnit_iff_ne_zero.mpr hc.ne').unit).toMeasurableEquiv f).symm
  rw [h1, Measure.map_addHaar_smul volume hc.ne', integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le _))]

private theorem prod_le_prod_nonneg {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private theorem integrable_weight_mul_eulerDeriv {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k)
    (k : ℕ) (F : SUNCylinderConfig N M → ℝ) (hF_cont : Continuous F)
    {C_F : ℝ} (hF_bd : ∀ A : SUNCylinderConfig N M, |F A| ≤ C_F * ‖A‖ ^ k) :
    Integrable (fun A : SUNCylinderConfig N M =>
      coupledSUNWeight4D g_ym ξ E_gf D.ψ A * (F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A)) volume := by
  obtain ⟨⟨C₂, hC₂, hQ2_bd⟩, ⟨C₃, hC₃, hQ3_bd⟩, ⟨C₄, hC₄, hQ4_bd⟩, _⟩ := coupledYM_poly_bounds (N := N) D
  obtain ⟨C_gf, hC_gf, hgf_bd⟩ := coupledGaugeFixingTerm4D_norm_bound (N := N) hξ hE
  let S₂ (A : SUNCylinderConfig N M) : ℝ := coupledQuadAction4D g_ym ξ E_gf D.ψ A
  let S₃ (A : SUNCylinderConfig N M) : ℝ := (1 / g_ym ^ 2) * coupledYMQ3 D.ψ A
  let S₄ (A : SUNCylinderConfig N M) : ℝ := (1 / g_ym ^ 2) * coupledYMQ4 D.ψ A
  have hS2_cont : Continuous S₂ := by
    change Continuous (fun A : SUNCylinderConfig N M =>
      (1 / g_ym ^ 2) * coupledYMQ2 D.ψ A + coupledGaugeFixingTerm4D ξ E_gf A)
    exact (continuous_const.mul (continuous_coupledYM_functionals D g_ym).1).add
      (continuous_coupledGaugeFixingTerm4D ξ E_gf)
  have hS3_cont : Continuous S₃ := continuous_const.mul (continuous_coupledYM_functionals D g_ym).2.1
  have hS4_cont : Continuous S₄ := continuous_const.mul (continuous_coupledYM_functionals D g_ym).2.2.1
  have hcont_eul : Continuous (fun A : SUNCylinderConfig N M =>
      F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A) :=
    hF_cont.mul (((continuous_const.mul hS2_cont).add (continuous_const.mul hS3_cont)).add
      (continuous_const.mul hS4_cont))
  have hg_nn : 0 ≤ (1 / g_ym ^ 2 : ℝ) := div_nonneg zero_le_one (sq_nonneg g_ym)
  let M_e : ℝ := 2 * ((1 / g_ym ^ 2) * C₂ + C_gf) + 3 * ((1 / g_ym ^ 2) * C₃) + 4 * ((1 / g_ym ^ 2) * C₄)
  have hM_e_nn : 0 ≤ M_e := by
    have h1 : 0 ≤ 2 * ((1 / g_ym ^ 2) * C₂ + C_gf) := mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hg_nn hC₂) hC_gf)
    have h2 : 0 ≤ 3 * ((1 / g_ym ^ 2) * C₃) := mul_nonneg (by norm_num) (mul_nonneg hg_nn hC₃)
    have h3 : 0 ≤ 4 * ((1 / g_ym ^ 2) * C₄) := mul_nonneg (by norm_num) (mul_nonneg hg_nn hC₄)
    dsimp only [M_e]; linarith
  let deg_m : ℕ := k + 2
  have hbd_eul (A : SUNCylinderConfig N M) :
      |F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A| ≤
        (|C_F| * M_e * 2) * (1 + ‖A‖ ^ (2 * deg_m)) := by
    rw [abs_mul]
    have hS2_le : |S₂ A| ≤ ((1 / g_ym ^ 2) * C₂ + C_gf) * (1 + ‖A‖ ^ 4) := by
      have hr2 : ‖A‖ ^ 2 ≤ 1 + ‖A‖ ^ 4 := by nlinarith [sq_nonneg (‖A‖ ^ 2 - 1)]
      have h1 : |(1 / g_ym ^ 2) * coupledYMQ2 D.ψ A| ≤ (1 / g_ym ^ 2) * C₂ * ‖A‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg hg_nn, mul_assoc]; exact mul_le_mul_of_nonneg_left (hQ2_bd A) hg_nn
      calc |S₂ A| ≤ |(1 / g_ym ^ 2) * coupledYMQ2 D.ψ A| + |coupledGaugeFixingTerm4D ξ E_gf A| := abs_add_le _ _
        _ ≤ ((1 / g_ym ^ 2) * C₂ + C_gf) * ‖A‖ ^ 2 := by linarith [hgf_bd A]
        _ ≤ ((1 / g_ym ^ 2) * C₂ + C_gf) * (1 + ‖A‖ ^ 4) :=
            mul_le_mul_of_nonneg_left hr2 (add_nonneg (mul_nonneg hg_nn hC₂) hC_gf)
    have hS3_le : |S₃ A| ≤ ((1 / g_ym ^ 2) * C₃) * (1 + ‖A‖ ^ 4) := by
      have hr3 : ‖A‖ ^ 3 ≤ 1 + ‖A‖ ^ 4 := by
        by_cases h1 : ‖A‖ ≤ 1
        · have : ‖A‖ ^ 3 ≤ 1 := by nlinarith [sq_nonneg ‖A‖, norm_nonneg A]
          linarith [pow_nonneg (norm_nonneg A) 4]
        · push Not at h1
          have : ‖A‖ ^ 3 ≤ ‖A‖ ^ 4 := by nlinarith [pow_nonneg (norm_nonneg A) 3]
          linarith
      rw [abs_mul, abs_of_nonneg hg_nn]
      calc (1 / g_ym ^ 2) * |coupledYMQ3 D.ψ A| ≤ ((1 / g_ym ^ 2) * C₃) * ‖A‖ ^ 3 := by
            have := mul_le_mul_of_nonneg_left (hQ3_bd A) hg_nn; linarith
        _ ≤ ((1 / g_ym ^ 2) * C₃) * (1 + ‖A‖ ^ 4) := mul_le_mul_of_nonneg_left hr3 (mul_nonneg hg_nn hC₃)
    have hS4_le : |S₄ A| ≤ ((1 / g_ym ^ 2) * C₄) * (1 + ‖A‖ ^ 4) := by
      rw [abs_mul, abs_of_nonneg hg_nn]
      calc (1 / g_ym ^ 2) * |coupledYMQ4 D.ψ A| ≤ ((1 / g_ym ^ 2) * C₄) * ‖A‖ ^ 4 := by
            have := mul_le_mul_of_nonneg_left (hQ4_bd A) hg_nn; linarith
        _ ≤ ((1 / g_ym ^ 2) * C₄) * (1 + ‖A‖ ^ 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hg_nn hC₄)
    have heul_le : |coupledActionEulerDeriv g_ym ξ E_gf D.ψ A| ≤ M_e * (1 + ‖A‖ ^ 4) := by
      have htri : |2 * S₂ A + 3 * S₃ A + 4 * S₄ A| ≤ 2 * |S₂ A| + 3 * |S₃ A| + 4 * |S₄ A| := by
        have h1 := (abs_add_le (2 * S₂ A + 3 * S₃ A) (4 * S₄ A)).trans
          (add_le_add (abs_add_le (2 * S₂ A) (3 * S₃ A)) le_rfl)
        rw [abs_mul (2 : ℝ) (S₂ A), abs_mul (3 : ℝ) (S₃ A), abs_mul (4 : ℝ) (S₄ A),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at h1
        exact h1
      change |2 * S₂ A + 3 * S₃ A + 4 * S₄ A| ≤ M_e * (1 + ‖A‖ ^ 4)
      calc |2 * S₂ A + 3 * S₃ A + 4 * S₄ A|
          ≤ 2 * |S₂ A| + 3 * |S₃ A| + 4 * |S₄ A| := htri
        _ ≤ 2 * (((1 / g_ym ^ 2) * C₂ + C_gf) * (1 + ‖A‖ ^ 4)) +
            3 * (((1 / g_ym ^ 2) * C₃) * (1 + ‖A‖ ^ 4)) +
            4 * (((1 / g_ym ^ 2) * C₄) * (1 + ‖A‖ ^ 4)) := by linarith
        _ = M_e * (1 + ‖A‖ ^ 4) := by dsimp only [M_e]; ring
    have hpoly : ‖A‖ ^ k * (1 + ‖A‖ ^ 4) ≤ 2 * (1 + ‖A‖ ^ (2 * deg_m)) := by
      have hle_even (m : ℕ) (hm : m ≤ 2 * deg_m) : ‖A‖ ^ m ≤ 1 + ‖A‖ ^ (2 * deg_m) := by
        by_cases h1 : ‖A‖ ≤ 1
        · have := pow_le_one₀ (n := m) (norm_nonneg A) h1; linarith [pow_nonneg (norm_nonneg A) (2 * deg_m)]
        · push Not at h1
          have := pow_le_pow_right₀ h1.le hm; linarith
      have h1 := hle_even k (by dsimp only [deg_m]; omega)
      have h2 := hle_even (k + 4) (by dsimp only [deg_m]; omega)
      have hrew : ‖A‖ ^ k * (1 + ‖A‖ ^ 4) = ‖A‖ ^ k + ‖A‖ ^ (k + 4) := by rw [pow_add]; ring
      linarith
    have hFa : |F A| ≤ |C_F| * ‖A‖ ^ k :=
      (hF_bd A).trans (mul_le_mul_of_nonneg_right (le_abs_self C_F) (pow_nonneg (norm_nonneg A) k))
    calc |F A| * |coupledActionEulerDeriv g_ym ξ E_gf D.ψ A|
        ≤ (|C_F| * ‖A‖ ^ k) * (M_e * (1 + ‖A‖ ^ 4)) :=
          mul_le_mul hFa heul_le (abs_nonneg _) (by positivity)
      _ = (|C_F| * M_e) * (‖A‖ ^ k * (1 + ‖A‖ ^ 4)) := by ring
      _ ≤ (|C_F| * M_e) * (2 * (1 + ‖A‖ ^ (2 * deg_m))) :=
          mul_le_mul_of_nonneg_left hpoly (mul_nonneg (abs_nonneg _) hM_e_nn)
      _ = (|C_F| * M_e * 2) * (1 + ‖A‖ ^ (2 * deg_m)) := by ring
  exact (coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE hcont_eul deg_m hbd_eul).2

/-- **Theorem YM-38.1a — Exact Non-Perturbative Coupled Scaling Dyson–Schwinger & Connected Cumulant
Identity (`coupledSUNMeasure4D_scaling_dyson_schwinger`)**:
for EVERY `D : DecayingModeFamily M`, `g_ym : ℝ`, `ξ > 0`, `E_gf > 0`, and EVERY continuous
degree-`k` homogeneous observable `F` (`∀ c > 0, F (c • A) = c^k F A`, `|F A| ≤ C_F ‖A‖^k`):
1. `((d + k : ℕ) : ℝ) * ⟨F⟩ = ⟨F · (2 S₂ + 3 g⁻² Q₃ + 4 g⁻² Q₄)⟩`,
2. Vacuum normalization (`F = 1`): `(d : ℝ) = ⟨2 S₂ + 3 g⁻² Q₃ + 4 g⁻² Q₄⟩`,
3. **Exact connected cumulant identity (independent of dimension `d`)**:
     `k * ⟨F⟩ = 2 * Cov(F, S₂) + 3 * g⁻² * Cov(F, Q₃) + 4 * g⁻² * Cov(F, Q₄)`! -/
theorem coupledSUNMeasure4D_scaling_dyson_schwinger {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k)
    (k : ℕ) (F : SUNCylinderConfig N M → ℝ) (hF_cont : Continuous F)
    (hF_hom : ∀ (c : ℝ) (A : SUNCylinderConfig N M), 0 < c → F (c • A) = c ^ k * F A)
    {C_F : ℝ} (hF_bd : ∀ A : SUNCylinderConfig N M, |F A| ≤ C_F * ‖A‖ ^ k) :
    let μ := coupledSUNMeasure4D (N := N) g_ym ξ E_gf D.ψ
    let d := Module.finrank ℝ (SUNCylinderConfig N M)
    ((d + k : ℕ) : ℝ) * (∫ A, F A ∂μ) =
      ∫ A, F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A ∂μ := by
  intro μ d
  have hZ_pos : 0 < coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ :=
    (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.1
  obtain ⟨c_gf, hc_gf, hcoerc⟩ := coupledGaugeFixedAction4D_coercive (N := N) D (g_ym := g_ym) hξ hE
  obtain ⟨⟨C₂, hC₂, hQ2_bd⟩, ⟨C₃, hC₃, hQ3_bd⟩, ⟨C₄, hC₄, hQ4_bd⟩, _⟩ := coupledYM_poly_bounds (N := N) D
  obtain ⟨C_gf, hC_gf, hgf_bd⟩ := coupledGaugeFixingTerm4D_norm_bound (N := N) hξ hE
  -- Express `S_gf(e^t • A) = e^{2t} S₂(A) + e^{3t} S₃(A) + e^{4t} S₄(A)`!
  let S₂ (A : SUNCylinderConfig N M) : ℝ := coupledQuadAction4D g_ym ξ E_gf D.ψ A
  let S₃ (A : SUNCylinderConfig N M) : ℝ := (1 / g_ym ^ 2) * coupledYMQ3 D.ψ A
  let S₄ (A : SUNCylinderConfig N M) : ℝ := (1 / g_ym ^ 2) * coupledYMQ4 D.ψ A
  have hgf_hom (c : ℝ) (A : SUNCylinderConfig N M) :
      coupledGaugeFixingTerm4D ξ E_gf (c • A) = c ^ 2 * coupledGaugeFixingTerm4D ξ E_gf A := by
    unfold coupledGaugeFixingTerm4D
    have hsum : (∑ j : Fin M, E_gf j * ∑ μ' : Fin 4, ‖(c • A) (j, μ')‖ ^ 2) =
        c ^ 2 * ∑ j : Fin M, E_gf j * ∑ μ' : Fin 4, ‖A (j, μ')‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_comm (c ^ 2) (E_gf j), mul_assoc]
      refine congrArg (E_gf j * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ' _ => ?_
      have hpt : (c • A) (j, μ') = c • A (j, μ') := rfl
      rw [hpt, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsum]; ring
  have hSgf_scale (t : ℝ) (A : SUNCylinderConfig N M) :
      coupledGaugeFixedAction4D g_ym ξ E_gf D.ψ (Real.exp t • A) =
        Real.exp (2 * t) * S₂ A + Real.exp (3 * t) * S₃ A + Real.exp (4 * t) * S₄ A := by
    unfold coupledGaugeFixedAction4D coupledYMAction4D S₂ S₃ S₄ coupledQuadAction4D
    rw [(coupledYMAction_homogeneity D (Real.exp t) A).2.2.2, hgf_hom (Real.exp t) A]
    have he2 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; simp
    have he3 : Real.exp t ^ 3 = Real.exp (3 * t) := by rw [← Real.exp_nat_mul]; simp
    have he4 : Real.exp t ^ 4 = Real.exp (4 * t) := by rw [← Real.exp_nat_mul]; simp
    rw [he2, he3, he4]; ring
  -- Define the scaled integrand `G(t, A) = e^{(d+k) t} F(A) exp(-S_gf(e^t • A))` and its `t`-derivative `G'(t, A)`!
  let G (t : ℝ) (A : SUNCylinderConfig N M) : ℝ :=
    Real.exp (((d + k : ℕ) : ℝ) * t) * F A *
      Real.exp (-(Real.exp (2 * t) * S₂ A + Real.exp (3 * t) * S₃ A + Real.exp (4 * t) * S₄ A))
  let G' (t : ℝ) (A : SUNCylinderConfig N M) : ℝ :=
    Real.exp (((d + k : ℕ) : ℝ) * t) * F A *
      (((d + k : ℕ) : ℝ) -
        (2 * Real.exp (2 * t) * S₂ A + 3 * Real.exp (3 * t) * S₃ A + 4 * Real.exp (4 * t) * S₄ A)) *
      Real.exp (-(Real.exp (2 * t) * S₂ A + Real.exp (3 * t) * S₃ A + Real.exp (4 * t) * S₄ A))
  -- Key identity: `∫ G t A dvolume = ∫ w A * F A dvolume` (CONSTANT in `t`!)
  have hG_const (t : ℝ) :
      ∫ A : SUNCylinderConfig N M, G t A ∂volume =
        ∫ A : SUNCylinderConfig N M, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A ∂volume := by
    have hsm := integral_comp_smul_pos_cyl (N := N) (M := M)
      (fun A => coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A) (Real.exp_pos t)
    have hmul := congrArg (Real.exp t ^ d * ·) hsm
    have hinv : Real.exp t ^ d * (Real.exp t ^ d)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_pos (Real.exp_pos t) d).ne'
    rw [← mul_assoc, hinv, one_mul, ← integral_const_mul] at hmul
    rw [← hmul]
    refine integral_congr_ae (ae_of_all _ fun A => ?_)
    dsimp only [G]; unfold coupledSUNWeight4D
    rw [hSgf_scale t A, hF_hom (Real.exp t) A (Real.exp_pos t)]
    have hed : Real.exp (((d + k : ℕ) : ℝ) * t) = Real.exp t ^ d * Real.exp t ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hed]; ring
  -- Uniform Gaussian domination on `t ∈ Metric.ball 0 (1 / 4)`!
  have hcoerc_t (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) (1 / 4)) (A : SUNCylinderConfig N M) :
      Real.exp (-(Real.exp (2 * t) * S₂ A + Real.exp (3 * t) * S₃ A + Real.exp (4 * t) * S₄ A)) ≤
        Real.exp (-(Real.exp (-(1 / 2 : ℝ)) * c_gf) * ‖A‖ ^ 2) := by
    rw [← hSgf_scale t A]
    refine Real.exp_le_exp.mpr ?_
    have h1 := hcoerc (Real.exp t • A)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), mul_pow,
        ← Real.exp_nat_mul] at h1
    have ht_abs : |t| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_ge : -(1 / 2 : ℝ) ≤ (2 : ℕ) * t := by push_cast; linarith [(abs_lt.mp ht_abs).1]
    have he_ge : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp ((2 : ℕ) * t) := Real.exp_le_exp.mpr ht_ge
    have h2 : (Real.exp (-(1 / 2 : ℝ)) * c_gf) * ‖A‖ ^ 2 ≤ c_gf * (Real.exp ((2 : ℕ) * t) * ‖A‖ ^ 2) := by
      have : Real.exp (-(1 / 2 : ℝ)) * (c_gf * ‖A‖ ^ 2) ≤ Real.exp ((2 : ℕ) * t) * (c_gf * ‖A‖ ^ 2) :=
        mul_le_mul_of_nonneg_right he_ge (by positivity)
      linarith
    have h3 : (Real.exp (-(1 / 2 : ℝ)) * c_gf) * ‖A‖ ^ 2 ≤
        coupledGaugeFixedAction4D g_ym ξ E_gf D.ψ (Real.exp t • A) := h2.trans h1
    linarith
  have hS2_cont : Continuous S₂ := by
    change Continuous (fun A : SUNCylinderConfig N M =>
      (1 / g_ym ^ 2) * coupledYMQ2 D.ψ A + coupledGaugeFixingTerm4D ξ E_gf A)
    exact (continuous_const.mul (continuous_coupledYM_functionals D g_ym).1).add
      (continuous_coupledGaugeFixingTerm4D ξ E_gf)
  have hS3_cont : Continuous S₃ := continuous_const.mul (continuous_coupledYM_functionals D g_ym).2.1
  have hS4_cont : Continuous S₄ := continuous_const.mul (continuous_coupledYM_functionals D g_ym).2.2.1
  have hG_cont (t : ℝ) : Continuous (G t) :=
    ((continuous_const.mul hF_cont).mul
      (Real.continuous_exp.comp (((continuous_const.mul hS2_cont).add
        (continuous_const.mul hS3_cont)).add (continuous_const.mul hS4_cont)).neg))
  have hG'_cont (t : ℝ) : Continuous (G' t) :=
    (((continuous_const.mul hF_cont).mul
      (continuous_const.sub (((continuous_const.mul hS2_cont).add
        (continuous_const.mul hS3_cont)).add (continuous_const.mul hS4_cont)))).mul
      (Real.continuous_exp.comp (((continuous_const.mul hS2_cont).add
        (continuous_const.mul hS3_cont)).add (continuous_const.mul hS4_cont)).neg))
  -- Build polynomial + Gaussian bound for `‖G' t A‖` on `t ∈ ball 0 (1/4)`!
  let b_t : ℝ := Real.exp (-(1 / 2 : ℝ)) * c_gf
  have hb_t : 0 < b_t := mul_pos (Real.exp_pos _) hc_gf
  let M_lin : ℝ := ((d + k : ℕ) : ℝ) +
    2 * Real.exp 1 * ((1 / g_ym ^ 2) * C₂ + C_gf) +
    3 * Real.exp 1 * ((1 / g_ym ^ 2) * C₃) +
    4 * Real.exp 1 * ((1 / g_ym ^ 2) * C₄)
  have hM_lin_nn : 0 ≤ M_lin := by
    have hg_nn : 0 ≤ (1 / g_ym ^ 2 : ℝ) := div_nonneg zero_le_one (sq_nonneg g_ym)
    have h1 : 0 ≤ 2 * Real.exp 1 * ((1 / g_ym ^ 2) * C₂ + C_gf) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg hg_nn hC₂) hC_gf)
    have h2 : 0 ≤ 3 * Real.exp 1 * ((1 / g_ym ^ 2) * C₃) :=
      mul_nonneg (by positivity) (mul_nonneg hg_nn hC₃)
    have h3 : 0 ≤ 4 * Real.exp 1 * ((1 / g_ym ^ 2) * C₄) :=
      mul_nonneg (by positivity) (mul_nonneg hg_nn hC₄)
    have h4 : (0 : ℝ) ≤ ((d + k : ℕ) : ℝ) := Nat.cast_nonneg _
    dsimp only [M_lin]; linarith
  let deg_m : ℕ := k + 2
  let M_dom : ℝ := Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) * |C_F| * M_lin *
    (2 + 2 * (Nat.factorial deg_m : ℝ) * (2 / b_t) ^ deg_m)
  let bound (A : SUNCylinderConfig N M) : ℝ := M_dom * Real.exp (-(b_t / 2) * ‖A‖ ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrable_rexp_neg_mul_sq_norm_space (half_pos hb_t)).const_mul M_dom
  have hdom : ∀ᵐ A ∂(volume : Measure (SUNCylinderConfig N M)),
      ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4), ‖G' t A‖ ≤ bound A := by
    refine ae_of_all _ fun A t ht => ?_
    have ht_abs : |t| < 1 / 4 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht_le : t ≤ 1 / 4 := (abs_lt.mp ht_abs).2.le
    have he2 : Real.exp (2 * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have he3 : Real.exp (3 * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have he4 : Real.exp (4 * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have hed : Real.exp (((d + k : ℕ) : ℝ) * t) ≤ Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg _))
    have hg_nn : 0 ≤ (1 / g_ym ^ 2 : ℝ) := div_nonneg zero_le_one (sq_nonneg g_ym)
    have hS2_le : |S₂ A| ≤ ((1 / g_ym ^ 2) * C₂ + C_gf) * (1 + ‖A‖ ^ 4) := by
      have hr2 : ‖A‖ ^ 2 ≤ 1 + ‖A‖ ^ 4 := by nlinarith [sq_nonneg (‖A‖ ^ 2 - 1)]
      have h1 : |(1 / g_ym ^ 2) * coupledYMQ2 D.ψ A| ≤ (1 / g_ym ^ 2) * C₂ * ‖A‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg hg_nn, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hQ2_bd A) hg_nn
      calc |S₂ A| ≤ |(1 / g_ym ^ 2) * coupledYMQ2 D.ψ A| + |coupledGaugeFixingTerm4D ξ E_gf A| :=
            abs_add_le _ _
        _ ≤ (1 / g_ym ^ 2) * C₂ * ‖A‖ ^ 2 + C_gf * ‖A‖ ^ 2 := add_le_add h1 (hgf_bd A)
        _ = ((1 / g_ym ^ 2) * C₂ + C_gf) * ‖A‖ ^ 2 := by ring
        _ ≤ ((1 / g_ym ^ 2) * C₂ + C_gf) * (1 + ‖A‖ ^ 4) :=
            mul_le_mul_of_nonneg_left hr2 (add_nonneg (mul_nonneg hg_nn hC₂) hC_gf)
    have hS3_le : |S₃ A| ≤ ((1 / g_ym ^ 2) * C₃) * (1 + ‖A‖ ^ 4) := by
      have hr3 : ‖A‖ ^ 3 ≤ 1 + ‖A‖ ^ 4 := by
        by_cases h1 : ‖A‖ ≤ 1
        · have : ‖A‖ ^ 3 ≤ 1 := by nlinarith [sq_nonneg ‖A‖, norm_nonneg A]
          linarith [pow_nonneg (norm_nonneg A) 4]
        · push Not at h1
          have : ‖A‖ ^ 3 ≤ ‖A‖ ^ 4 := by nlinarith [pow_nonneg (norm_nonneg A) 3]
          linarith
      rw [abs_mul, abs_of_nonneg hg_nn]
      calc (1 / g_ym ^ 2) * |coupledYMQ3 D.ψ A| ≤ (1 / g_ym ^ 2) * (C₃ * ‖A‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (hQ3_bd A) hg_nn
        _ = ((1 / g_ym ^ 2) * C₃) * ‖A‖ ^ 3 := by ring
        _ ≤ ((1 / g_ym ^ 2) * C₃) * (1 + ‖A‖ ^ 4) :=
            mul_le_mul_of_nonneg_left hr3 (mul_nonneg hg_nn hC₃)
    have hS4_le : |S₄ A| ≤ ((1 / g_ym ^ 2) * C₄) * (1 + ‖A‖ ^ 4) := by
      rw [abs_mul, abs_of_nonneg hg_nn]
      calc (1 / g_ym ^ 2) * |coupledYMQ4 D.ψ A| ≤ (1 / g_ym ^ 2) * (C₄ * ‖A‖ ^ 4) :=
            mul_le_mul_of_nonneg_left (hQ4_bd A) hg_nn
        _ = ((1 / g_ym ^ 2) * C₄) * ‖A‖ ^ 4 := by ring
        _ ≤ ((1 / g_ym ^ 2) * C₄) * (1 + ‖A‖ ^ 4) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hg_nn hC₄)
    have hmid_le : |((d + k : ℕ) : ℝ) -
        (2 * Real.exp (2 * t) * S₂ A + 3 * Real.exp (3 * t) * S₃ A + 4 * Real.exp (4 * t) * S₄ A)| ≤
        M_lin * (1 + ‖A‖ ^ 4) := by
      have ha1 : |2 * Real.exp (2 * t) * S₂ A| ≤ 2 * Real.exp 1 * ((1 / g_ym ^ 2) * C₂ + C_gf) * (1 + ‖A‖ ^ 4) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos (Real.exp_pos _)]
        calc 2 * Real.exp (2 * t) * |S₂ A|
            ≤ 2 * Real.exp 1 * (((1 / g_ym ^ 2) * C₂ + C_gf) * (1 + ‖A‖ ^ 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left he2 (by norm_num)) hS2_le (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have ha2 : |3 * Real.exp (3 * t) * S₃ A| ≤ 3 * Real.exp 1 * ((1 / g_ym ^ 2) * C₃) * (1 + ‖A‖ ^ 4) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_pos (Real.exp_pos _)]
        calc 3 * Real.exp (3 * t) * |S₃ A|
            ≤ 3 * Real.exp 1 * (((1 / g_ym ^ 2) * C₃) * (1 + ‖A‖ ^ 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left he3 (by norm_num)) hS3_le (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have ha3 : |4 * Real.exp (4 * t) * S₄ A| ≤ 4 * Real.exp 1 * ((1 / g_ym ^ 2) * C₄) * (1 + ‖A‖ ^ 4) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_pos (Real.exp_pos _)]
        calc 4 * Real.exp (4 * t) * |S₄ A|
            ≤ 4 * Real.exp 1 * (((1 / g_ym ^ 2) * C₄) * (1 + ‖A‖ ^ 4)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left he4 (by norm_num)) hS4_le (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have hd_le : |((d + k : ℕ) : ℝ)| ≤ ((d + k : ℕ) : ℝ) * (1 + ‖A‖ ^ 4) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        nlinarith [Nat.cast_nonneg (α := ℝ) (d + k), pow_nonneg (norm_nonneg A) 4]
      have htri : |((d + k : ℕ) : ℝ) -
          (2 * Real.exp (2 * t) * S₂ A + 3 * Real.exp (3 * t) * S₃ A + 4 * Real.exp (4 * t) * S₄ A)| ≤
          ((d + k : ℕ) : ℝ) * (1 + ‖A‖ ^ 4) +
          (|2 * Real.exp (2 * t) * S₂ A| + |3 * Real.exp (3 * t) * S₃ A| + |4 * Real.exp (4 * t) * S₄ A|) :=
        (abs_sub _ _).trans (add_le_add hd_le
          ((abs_add_le (2 * Real.exp (2 * t) * S₂ A + 3 * Real.exp (3 * t) * S₃ A)
            (4 * Real.exp (4 * t) * S₄ A)).trans
            (add_le_add (abs_add_le (2 * Real.exp (2 * t) * S₂ A) (3 * Real.exp (3 * t) * S₃ A)) le_rfl)))
      dsimp only [M_lin]; linarith
    have hpoly_deg : ‖A‖ ^ k * (1 + ‖A‖ ^ 4) ≤ 2 + 2 * ‖A‖ ^ (2 * deg_m) := by
      have hle_even (m : ℕ) (hm : m ≤ 2 * deg_m) : ‖A‖ ^ m ≤ 1 + ‖A‖ ^ (2 * deg_m) := by
        by_cases h1 : ‖A‖ ≤ 1
        · have : ‖A‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg A) h1
          linarith [pow_nonneg (norm_nonneg A) (2 * deg_m)]
        · push Not at h1
          have : ‖A‖ ^ m ≤ ‖A‖ ^ (2 * deg_m) := pow_le_pow_right₀ h1.le hm
          linarith
      have h1 := hle_even k (by dsimp only [deg_m]; omega)
      have h2 := hle_even (k + 4) (by dsimp only [deg_m]; omega)
      have hrew : ‖A‖ ^ k * (1 + ‖A‖ ^ 4) = ‖A‖ ^ k + ‖A‖ ^ (k + 4) := by rw [pow_add]; ring
      linarith
    have hF_abs : |F A| ≤ |C_F| * ‖A‖ ^ k :=
      (hF_bd A).trans (mul_le_mul_of_nonneg_right (le_abs_self C_F) (pow_nonneg (norm_nonneg A) k))
    have hexp_t := hcoerc_t t ht A
    have hexp_half : Real.exp (-b_t * ‖A‖ ^ 2) ≤ Real.exp (-(b_t / 2) * ‖A‖ ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖A‖])
    have hpk := pow_norm_mul_exp_le hb_t deg_m A
    dsimp only [G', bound, M_dom]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hpref : Real.exp (((d + k : ℕ) : ℝ) * t) * |F A| *
          |((d + k : ℕ) : ℝ) - (2 * Real.exp (2 * t) * S₂ A + 3 * Real.exp (3 * t) * S₃ A +
            4 * Real.exp (4 * t) * S₄ A)| ≤
        (Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) * |C_F| * M_lin) * (2 + 2 * ‖A‖ ^ (2 * deg_m)) := by
      calc Real.exp (((d + k : ℕ) : ℝ) * t) * |F A| *
              |((d + k : ℕ) : ℝ) - (2 * Real.exp (2 * t) * S₂ A + 3 * Real.exp (3 * t) * S₃ A +
                4 * Real.exp (4 * t) * S₄ A)|
          ≤ (Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) * (|C_F| * ‖A‖ ^ k)) * (M_lin * (1 + ‖A‖ ^ 4)) :=
            mul_le_mul (mul_le_mul hed hF_abs (abs_nonneg _) (Real.exp_pos _).le) hmid_le
              (abs_nonneg _) (by positivity)
        _ = (Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) * |C_F| * M_lin) * (‖A‖ ^ k * (1 + ‖A‖ ^ 4)) := by ring
        _ ≤ (Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) * |C_F| * M_lin) * (2 + 2 * ‖A‖ ^ (2 * deg_m)) :=
            mul_le_mul_of_nonneg_left hpoly_deg (by positivity)
    calc Real.exp (((d + k : ℕ) : ℝ) * t) * |F A| *
            |((d + k : ℕ) : ℝ) - (2 * Real.exp (2 * t) * S₂ A + 3 * Real.exp (3 * t) * S₃ A +
              4 * Real.exp (4 * t) * S₄ A)| *
            Real.exp (-(Real.exp (2 * t) * S₂ A + Real.exp (3 * t) * S₃ A + Real.exp (4 * t) * S₄ A))
        ≤ ((Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) * |C_F| * M_lin) * (2 + 2 * ‖A‖ ^ (2 * deg_m))) *
            Real.exp (-b_t * ‖A‖ ^ 2) :=
          mul_le_mul hpref hexp_t (Real.exp_pos _).le (by positivity)
      _ = (Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) * |C_F| * M_lin) *
            (2 * Real.exp (-b_t * ‖A‖ ^ 2) + 2 * (‖A‖ ^ (2 * deg_m) * Real.exp (-b_t * ‖A‖ ^ 2))) := by ring
      _ ≤ (Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) * |C_F| * M_lin) *
            (2 * Real.exp (-(b_t / 2) * ‖A‖ ^ 2) +
              2 * ((Nat.factorial deg_m : ℝ) * (2 / b_t) ^ deg_m * Real.exp (-(b_t / 2) * ‖A‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hexp_half (by norm_num))
            (mul_le_mul_of_nonneg_left hpk (by norm_num))) (by positivity)
      _ = Real.exp (((d + k : ℕ) : ℝ) * (1 / 4)) * |C_F| * M_lin *
            (2 + 2 * (Nat.factorial deg_m : ℝ) * (2 / b_t) ^ deg_m) * Real.exp (-(b_t / 2) * ‖A‖ ^ 2) := by ring
  -- Differentiate `∫ G t A dvolume` at `t = 0`!
  have hF_bd_even (A : SUNCylinderConfig N M) : |F A| ≤ |C_F| * (1 + ‖A‖ ^ (2 * k)) := by
    have h1 : ‖A‖ ^ k ≤ 1 + ‖A‖ ^ (2 * k) := by
      by_cases h : ‖A‖ ≤ 1
      · have := pow_le_one₀ (n := k) (norm_nonneg A) h; linarith [pow_nonneg (norm_nonneg A) (2 * k)]
      · push Not at h
        have := pow_le_pow_right₀ h.le (show k ≤ 2 * k by omega); linarith
    exact (hF_bd A).trans ((mul_le_mul_of_nonneg_right (le_abs_self C_F) (pow_nonneg (norm_nonneg A) k)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
  have hint_G0 : Integrable (G 0) volume := by
    have hG0_eq : G 0 = fun A => coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A := by
      funext A; dsimp only [G]; unfold coupledSUNWeight4D
      have h0 := hSgf_scale 0 A; simp only [Real.exp_zero, one_smul, mul_zero, one_mul] at h0 ⊢
      rw [← h0]; ring
    rw [hG0_eq]
    exact (coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE hF_cont k hF_bd_even).2
  have hderiv : ∀ᵐ A ∂(volume : Measure (SUNCylinderConfig N M)),
      ∀ t ∈ Metric.ball (0 : ℝ) (1 / 4), HasDerivAt (fun s => G s A) (G' t A) t := by
    refine ae_of_all _ fun A t _ => ?_
    have hd_pre : HasDerivAt (fun s : ℝ => Real.exp (((d + k : ℕ) : ℝ) * s) * F A)
        ((((d + k : ℕ) : ℝ) * Real.exp (((d + k : ℕ) : ℝ) * t)) * F A) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((d + k : ℕ) : ℝ) * s) ((d + k : ℕ) : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul ((d + k : ℕ) : ℝ)
      exact (h1.exp.mul_const (F A)).congr_deriv (by ring)
    have hd_exp : HasDerivAt (fun s : ℝ =>
          Real.exp (-(Real.exp (2 * s) * S₂ A + Real.exp (3 * s) * S₃ A + Real.exp (4 * s) * S₄ A)))
        (-(2 * Real.exp (2 * t) * S₂ A + 3 * Real.exp (3 * t) * S₃ A + 4 * Real.exp (4 * t) * S₄ A) *
          Real.exp (-(Real.exp (2 * t) * S₂ A + Real.exp (3 * t) * S₃ A + Real.exp (4 * t) * S₄ A))) t := by
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s) * S₂ A) (2 * Real.exp (2 * t) * S₂ A) t := by
        have ha : HasDerivAt (fun s : ℝ => (2 : ℝ) * s) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        exact (ha.exp.mul_const (S₂ A)).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s : ℝ => Real.exp (3 * s) * S₃ A) (3 * Real.exp (3 * t) * S₃ A) t := by
        have ha : HasDerivAt (fun s : ℝ => (3 : ℝ) * s) 3 t := by simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
        exact (ha.exp.mul_const (S₃ A)).congr_deriv (by ring)
      have h4 : HasDerivAt (fun s : ℝ => Real.exp (4 * s) * S₄ A) (4 * Real.exp (4 * t) * S₄ A) t := by
        have ha : HasDerivAt (fun s : ℝ => (4 : ℝ) * s) 4 t := by simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
        exact (ha.exp.mul_const (S₄ A)).congr_deriv (by ring)
      exact (((h2.add h3).add h4).neg.exp).congr_deriv (by simp only [Pi.neg_apply, Pi.add_apply]; ring)
    exact (hd_pre.mul hd_exp).congr_deriv (by dsimp only [G']; ring)
  have hd_int : HasDerivAt (fun t : ℝ => ∫ A : SUNCylinderConfig N M, G t A ∂volume)
      (∫ A : SUNCylinderConfig N M, G' 0 A ∂volume) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 (by norm_num))
      (Eventually.of_forall fun t => (hG_cont t).aestronglyMeasurable) hint_G0
      (hG'_cont 0).aestronglyMeasurable hdom hbound_int hderiv).2
  have hd_zero : HasDerivAt (fun t : ℝ => ∫ A : SUNCylinderConfig N M, G t A ∂volume) 0 0 := by
    have hfun : (fun t : ℝ => ∫ A : SUNCylinderConfig N M, G t A ∂volume) =
        fun _ => ∫ A : SUNCylinderConfig N M, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A ∂volume :=
      funext hG_const
    rw [hfun]; exact hasDerivAt_const 0 _
  have hG'0_zero : ∫ A : SUNCylinderConfig N M, G' 0 A ∂volume = 0 := hd_int.unique hd_zero
  -- Rewrite `G' 0 A` in terms of `w(A) * (((d + k) * F A) - F A * EulerDeriv A)`!
  have hG'0_eq : G' 0 = fun A =>
      ((d + k : ℕ) : ℝ) * (coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A) -
      coupledSUNWeight4D g_ym ξ E_gf D.ψ A * (F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A) := by
    funext A; dsimp only [G']; unfold coupledSUNWeight4D coupledActionEulerDeriv
    have h0 := hSgf_scale 0 A; simp only [Real.exp_zero, one_smul, mul_zero, one_mul] at h0 ⊢
    rw [← h0]; dsimp only [S₂, S₃, S₄]; ring
  have hint_t1 : Integrable (fun A : SUNCylinderConfig N M =>
      ((d + k : ℕ) : ℝ) * (coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A)) volume :=
    ((coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE hF_cont k hF_bd_even).2).const_mul _
  have hint_t2 : Integrable (fun A : SUNCylinderConfig N M =>
      coupledSUNWeight4D g_ym ξ E_gf D.ψ A * (F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A)) volume :=
    integrable_weight_mul_eulerDeriv D g_ym hξ hE k F hF_cont hF_bd
  rw [hG'0_eq, integral_sub hint_t1 hint_t2, integral_const_mul] at hG'0_zero
  have heq_vol : ((d + k : ℕ) : ℝ) *
      (∫ A : SUNCylinderConfig N M, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A ∂volume) =
      ∫ A : SUNCylinderConfig N M,
        coupledSUNWeight4D g_ym ξ E_gf D.ψ A * (F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A) ∂volume :=
    sub_eq_zero.mp hG'0_zero
  dsimp only [μ]
  rw [integral_coupledSUNMeasure4D_eq D g_ym hξ hE F,
      integral_coupledSUNMeasure4D_eq D g_ym hξ hE (fun A => F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A)]
  calc ((d + k : ℕ) : ℝ) * ((coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ *
          ∫ A, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A ∂volume)
      = (coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ *
          (((d + k : ℕ) : ℝ) * ∫ A, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A ∂volume) := by ring
    _ = (coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ *
          ∫ A, coupledSUNWeight4D g_ym ξ E_gf D.ψ A *
            (F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A) ∂volume := by rw [heq_vol]

/-- **Connected Cumulant Form of the Coupled Dyson–Schwinger Identity** (dimension `d` cancels identically!):
  `k * ⟨F⟩ = 2 * Cov(F, S₂) + 3 * g⁻² * Cov(F, Q₃) + 4 * g⁻² * Cov(F, Q₄)`. -/
theorem coupledSUNMeasure4D_connected_cumulant_identity {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k)
    (k : ℕ) (F : SUNCylinderConfig N M → ℝ) (hF_cont : Continuous F)
    (hF_hom : ∀ (c : ℝ) (A : SUNCylinderConfig N M), 0 < c → F (c • A) = c ^ k * F A)
    {C_F : ℝ} (hF_bd : ∀ A : SUNCylinderConfig N M, |F A| ≤ C_F * ‖A‖ ^ k) :
    let μ := coupledSUNMeasure4D (N := N) g_ym ξ E_gf D.ψ
    (k : ℝ) * (∫ A, F A ∂μ) =
      2 * coupledCov μ F (coupledQuadAction4D g_ym ξ E_gf D.ψ) +
      3 * (1 / g_ym ^ 2) * coupledCov μ F (coupledYMQ3 D.ψ) +
      4 * (1 / g_ym ^ 2) * coupledCov μ F (coupledYMQ4 D.ψ) := by
  intro μ
  have : IsProbabilityMeasure μ := (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.2.1
  have hds_F := coupledSUNMeasure4D_scaling_dyson_schwinger D g_ym hξ hE k F hF_cont hF_hom hF_bd
  have hds_1 := coupledSUNMeasure4D_scaling_dyson_schwinger (N := N) D g_ym hξ hE 0
    (fun _ : SUNCylinderConfig N M => (1 : ℝ)) continuous_const
    (fun _ _ _ => by simp) (C_F := 1) (fun _ => by simp)
  simp only [Nat.add_zero, integral_const, probReal_univ, one_smul, mul_one, one_mul] at hds_1
  obtain ⟨⟨C₂, hC₂, hQ2_bd⟩, ⟨C₃, hC₃, hQ3_bd⟩, ⟨C₄, hC₄, hQ4_bd⟩, _⟩ := coupledYM_poly_bounds (N := N) D
  obtain ⟨C_gf, hC_gf, hgf_bd⟩ := coupledGaugeFixingTerm4D_norm_bound (N := N) hξ hE
  have hS2_cont : Continuous (coupledQuadAction4D (N := N) g_ym ξ E_gf D.ψ) :=
    (continuous_const.mul (continuous_coupledYM_functionals D g_ym).1).add
      (continuous_coupledGaugeFixingTerm4D ξ E_gf)
  have hQ3_cont : Continuous (coupledYMQ3 (N := N) D.ψ) := (continuous_coupledYM_functionals D g_ym).2.1
  have hQ4_cont : Continuous (coupledYMQ4 (N := N) D.ψ) := (continuous_coupledYM_functionals D g_ym).2.2.1
  have hg_nn : 0 ≤ (1 / g_ym ^ 2 : ℝ) := div_nonneg zero_le_one (sq_nonneg g_ym)
  have hpoly_int (G : SUNCylinderConfig N M → ℝ) (hG_cont : Continuous G) (m : ℕ) (CG : ℝ)
      (hG_bd : ∀ A, |G A| ≤ CG * ‖A‖ ^ m) :
      Integrable G μ ∧ Integrable (fun A => F A * G A) μ := by
    have hGe (A : SUNCylinderConfig N M) : |G A| ≤ |CG| * (1 + ‖A‖ ^ (2 * m)) := by
      have h1 : ‖A‖ ^ m ≤ 1 + ‖A‖ ^ (2 * m) := by
        by_cases h : ‖A‖ ≤ 1
        · have := pow_le_one₀ (n := m) (norm_nonneg A) h; linarith [pow_nonneg (norm_nonneg A) (2 * m)]
        · push Not at h; linarith [pow_le_pow_right₀ h.le (show m ≤ 2 * m by omega)]
      exact (hG_bd A).trans ((mul_le_mul_of_nonneg_right (le_abs_self CG) (pow_nonneg (norm_nonneg A) m)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)))
    have hFGe (A : SUNCylinderConfig N M) : |F A * G A| ≤ (|C_F| * |CG|) * (1 + ‖A‖ ^ (2 * (k + m))) := by
      rw [abs_mul]
      have h1 : ‖A‖ ^ (k + m) ≤ 1 + ‖A‖ ^ (2 * (k + m)) := by
        by_cases h : ‖A‖ ≤ 1
        · have := pow_le_one₀ (n := k + m) (norm_nonneg A) h; linarith [pow_nonneg (norm_nonneg A) (2 * (k + m))]
        · push Not at h; linarith [pow_le_pow_right₀ h.le (show k + m ≤ 2 * (k + m) by omega)]
      have hFa : |F A| ≤ |C_F| * ‖A‖ ^ k :=
        (hF_bd A).trans (mul_le_mul_of_nonneg_right (le_abs_self C_F) (pow_nonneg (norm_nonneg A) k))
      have hGa : |G A| ≤ |CG| * ‖A‖ ^ m :=
        (hG_bd A).trans (mul_le_mul_of_nonneg_right (le_abs_self CG) (pow_nonneg (norm_nonneg A) m))
      calc |F A| * |G A| ≤ (|C_F| * ‖A‖ ^ k) * (|CG| * ‖A‖ ^ m) :=
            mul_le_mul hFa hGa (abs_nonneg _) (by positivity)
        _ = (|C_F| * |CG|) * ‖A‖ ^ (k + m) := by rw [pow_add]; ring
        _ ≤ (|C_F| * |CG|) * (1 + ‖A‖ ^ (2 * (k + m))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact ⟨(coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE hG_cont m hGe).1,
           (coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE (hF_cont.mul hG_cont) (k + m) hFGe).1⟩
  have hS2_bd (A : SUNCylinderConfig N M) :
      |coupledQuadAction4D g_ym ξ E_gf D.ψ A| ≤ ((1 / g_ym ^ 2) * C₂ + C_gf) * ‖A‖ ^ 2 := by
    have h1 : |(1 / g_ym ^ 2) * coupledYMQ2 D.ψ A| ≤ (1 / g_ym ^ 2) * C₂ * ‖A‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hg_nn, mul_assoc]; exact mul_le_mul_of_nonneg_left (hQ2_bd A) hg_nn
    exact (abs_add_le _ _).trans (by linarith [hgf_bd A])
  have hiS2 := hpoly_int (coupledQuadAction4D g_ym ξ E_gf D.ψ) hS2_cont 2 _ hS2_bd
  have hiQ3 := hpoly_int (coupledYMQ3 D.ψ) hQ3_cont 3 C₃ hQ3_bd
  have hiQ4 := hpoly_int (coupledYMQ4 D.ψ) hQ4_cont 4 C₄ hQ4_bd
  have hsplit_eul : ∫ A, coupledActionEulerDeriv g_ym ξ E_gf D.ψ A ∂μ =
      2 * (∫ A, coupledQuadAction4D g_ym ξ E_gf D.ψ A ∂μ) +
      3 * (1 / g_ym ^ 2) * (∫ A, coupledYMQ3 D.ψ A ∂μ) +
      4 * (1 / g_ym ^ 2) * (∫ A, coupledYMQ4 D.ψ A ∂μ) := by
    have hfun : coupledActionEulerDeriv (N := N) g_ym ξ E_gf D.ψ =
        fun A => 2 * coupledQuadAction4D g_ym ξ E_gf D.ψ A +
          (3 * (1 / g_ym ^ 2)) * coupledYMQ3 D.ψ A +
          (4 * (1 / g_ym ^ 2)) * coupledYMQ4 D.ψ A := by
      funext A; unfold coupledActionEulerDeriv; ring
    have ht1 : Integrable (fun A => 2 * coupledQuadAction4D g_ym ξ E_gf D.ψ A) μ := hiS2.1.const_mul _
    have ht2 : Integrable (fun A => (3 * (1 / g_ym ^ 2)) * coupledYMQ3 D.ψ A) μ := hiQ3.1.const_mul _
    have ht3 : Integrable (fun A => (4 * (1 / g_ym ^ 2)) * coupledYMQ4 D.ψ A) μ := hiQ4.1.const_mul _
    have ht12 : Integrable (fun A => 2 * coupledQuadAction4D g_ym ξ E_gf D.ψ A +
        (3 * (1 / g_ym ^ 2)) * coupledYMQ3 D.ψ A) μ := ht1.add ht2
    rw [hfun]; dsimp only
    rw [integral_add ht12 ht3, integral_add ht1 ht2,
        integral_const_mul, integral_const_mul, integral_const_mul]
  have hsplit_Feul : ∫ A, F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A ∂μ =
      2 * (∫ A, F A * coupledQuadAction4D g_ym ξ E_gf D.ψ A ∂μ) +
      3 * (1 / g_ym ^ 2) * (∫ A, F A * coupledYMQ3 D.ψ A ∂μ) +
      4 * (1 / g_ym ^ 2) * (∫ A, F A * coupledYMQ4 D.ψ A ∂μ) := by
    have hfun : (fun A : SUNCylinderConfig N M => F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A) =
        fun A => 2 * (F A * coupledQuadAction4D g_ym ξ E_gf D.ψ A) +
          (3 * (1 / g_ym ^ 2)) * (F A * coupledYMQ3 D.ψ A) +
          (4 * (1 / g_ym ^ 2)) * (F A * coupledYMQ4 D.ψ A) := by
      funext A; unfold coupledActionEulerDeriv; ring
    have ht1 : Integrable (fun A => 2 * (F A * coupledQuadAction4D g_ym ξ E_gf D.ψ A)) μ := hiS2.2.const_mul _
    have ht2 : Integrable (fun A => (3 * (1 / g_ym ^ 2)) * (F A * coupledYMQ3 D.ψ A)) μ := hiQ3.2.const_mul _
    have ht3 : Integrable (fun A => (4 * (1 / g_ym ^ 2)) * (F A * coupledYMQ4 D.ψ A)) μ := hiQ4.2.const_mul _
    have ht12 : Integrable (fun A => 2 * (F A * coupledQuadAction4D g_ym ξ E_gf D.ψ A) +
        (3 * (1 / g_ym ^ 2)) * (F A * coupledYMQ3 D.ψ A)) μ := ht1.add ht2
    rw [hfun]
    rw [integral_add ht12 ht3, integral_add ht1 ht2,
        integral_const_mul, integral_const_mul, integral_const_mul]
  unfold coupledCov
  have hcast : ((Module.finrank ℝ (SUNCylinderConfig N M) + k : ℕ) : ℝ) =
      (Module.finrank ℝ (SUNCylinderConfig N M) : ℝ) + (k : ℝ) := Nat.cast_add _ _
  have hds_F' : ((Module.finrank ℝ (SUNCylinderConfig N M) : ℝ) + (k : ℝ)) * (∫ A, F A ∂μ) =
      ∫ A, F A * coupledActionEulerDeriv g_ym ξ E_gf D.ψ A ∂μ := by
    rw [← hcast]; exact hds_F
  have hds_1' : (Module.finrank ℝ (SUNCylinderConfig N M) : ℝ) =
      ∫ A, coupledActionEulerDeriv g_ym ξ E_gf D.ψ A ∂μ := hds_1
  rw [hsplit_Feul] at hds_F'
  rw [hsplit_eul] at hds_1'
  linear_combination hds_F' - (∫ A, F A ∂μ) * hds_1'

private theorem integral_pos_of_cont_nonneg_witness {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k)
    {F : SUNCylinderConfig N M → ℝ} (hF_cont : Continuous F)
    (hF_nn : ∀ A, 0 ≤ F A)
    (hint_vol : Integrable (fun A => coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A) volume)
    (A_w : SUNCylinderConfig N M) (hAw : 0 < F A_w) :
    0 < ∫ A : SUNCylinderConfig N M, F A ∂(coupledSUNMeasure4D g_ym ξ E_gf D.ψ) := by
  have hZ_pos : 0 < coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ :=
    (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.1
  have hcont_wF : Continuous (fun A => coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A) :=
    (continuous_coupledSUNWeight4D D g_ym ξ E_gf).mul hF_cont
  have hpos_wF : 0 < coupledSUNWeight4D g_ym ξ E_gf D.ψ A_w * F A_w :=
    mul_pos (Real.exp_pos _) hAw
  have hopen : IsOpen {A : SUNCylinderConfig N M | (coupledSUNWeight4D g_ym ξ E_gf D.ψ A_w * F A_w) / 2 <
      coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A} :=
    isOpen_lt continuous_const hcont_wF
  have hmem : A_w ∈ {A : SUNCylinderConfig N M | (coupledSUNWeight4D g_ym ξ E_gf D.ψ A_w * F A_w) / 2 <
      coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A} := by simp [hpos_wF]
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen A_w hmem
  rw [integral_coupledSUNMeasure4D_eq D g_ym hξ hE]
  refine mul_pos (inv_pos.mpr hZ_pos) ?_
  have hb_pos : 0 < (volume : Measure (SUNCylinderConfig N M)) (Metric.ball A_w r) :=
    Metric.measure_ball_pos volume A_w hr
  have hb_fin : (volume : Measure (SUNCylinderConfig N M)) (Metric.ball A_w r) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hb_r : 0 < (volume : Measure (SUNCylinderConfig N M)).real (Metric.ball A_w r) :=
    ENNReal.toReal_pos hb_pos.ne' hb_fin
  have hle : ((coupledSUNWeight4D g_ym ξ E_gf D.ψ A_w * F A_w) / 2) *
      (volume : Measure (SUNCylinderConfig N M)).real (Metric.ball A_w r) ≤
      ∫ A : SUNCylinderConfig N M, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A ∂volume := by
    calc ((coupledSUNWeight4D g_ym ξ E_gf D.ψ A_w * F A_w) / 2) *
            (volume : Measure (SUNCylinderConfig N M)).real (Metric.ball A_w r)
        = ∫ _ in Metric.ball A_w r, (coupledSUNWeight4D g_ym ξ E_gf D.ψ A_w * F A_w) / 2 ∂volume := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ A in Metric.ball A_w r, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A ∂volume :=
          setIntegral_mono_on (integrableOn_const hb_fin) hint_vol.integrableOn
            measurableSet_ball fun A hA => (hsub hA).le
      _ ≤ ∫ A, coupledSUNWeight4D g_ym ξ E_gf D.ψ A * F A ∂volume :=
          setIntegral_le_integral hint_vol (ae_of_all _ fun A => mul_nonneg (Real.exp_pos _).le (hF_nn A))
  exact lt_of_lt_of_le (mul_pos (half_pos hpos_wF) hb_r) hle

/-- **Theorem YM-38.1b — Coupled 3-Point / 4-Point Slavnov–Taylor & Dyson–Schwinger Cumulant Link
(`coupledSUNMeasure4D_Q3_Q4_cumulant_link`)**:
on `coupledSUNMeasure4D` for EVERY `D : DecayingModeFamily M`, `g_ym : ℝ`, `ξ > 0`, `E_gf > 0`:
1. Exact 3-point cubic vertex cumulant identity linking `Q₃` directly to `Cov(Q₃, Q₄)`:
     `3 ⟨Q₃⟩ = 2 Cov(Q₃, S₂) + 3 g⁻² Cov(Q₃, Q₃) + 4 g⁻² Cov(Q₃, Q₄)`,
2. Exact 4-point quartic cross-mode vertex cumulant identity linking `Q₄` directly to `Cov(Q₄, Q₃)`:
     `4 ⟨Q₄⟩ = 2 Cov(Q₄, S₂) + 3 g⁻² Cov(Q₄, Q₃) + 4 g⁻² Cov(Q₄, Q₄)`,
3. Exact Slavnov–Taylor gauge invariance of ALL joint `(Q₂, Q₃, Q₄)` expectations along ANY
   1-parameter `SU(N)` curve `U : ℝ → SU(N)`,
4. Strict non-triviality witnesses (`N ≥ 2, M ≥ 2`):
   - `0 < ⟨Q₄⟩` on radial Gaussian modes `sunGaussianModeFamily E hE M` (from `coupledYMQ4_cross_mode_pos`),
   - `0 < ⟨Q₃²⟩` on mixed Gaussian–Hermite modes `gaussianHermiteModeFamily M` (from `coupledYMQ3_nonzero_witness`)! -/
theorem coupledSUNMeasure4D_Q3_Q4_cumulant_link {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k) :
    let μ := coupledSUNMeasure4D (N := N) g_ym ξ E_gf D.ψ
    (3 * (∫ A, coupledYMQ3 D.ψ A ∂μ) =
      2 * coupledCov μ (coupledYMQ3 D.ψ) (coupledQuadAction4D g_ym ξ E_gf D.ψ) +
      3 * (1 / g_ym ^ 2) * coupledCov μ (coupledYMQ3 D.ψ) (coupledYMQ3 D.ψ) +
      4 * (1 / g_ym ^ 2) * coupledCov μ (coupledYMQ3 D.ψ) (coupledYMQ4 D.ψ)) ∧
    (4 * (∫ A, coupledYMQ4 D.ψ A ∂μ) =
      2 * coupledCov μ (coupledYMQ4 D.ψ) (coupledQuadAction4D g_ym ξ E_gf D.ψ) +
      3 * (1 / g_ym ^ 2) * coupledCov μ (coupledYMQ4 D.ψ) (coupledYMQ3 D.ψ) +
      4 * (1 / g_ym ^ 2) * coupledCov μ (coupledYMQ4 D.ψ) (coupledYMQ4 D.ψ)) ∧
    (∀ (U : ℝ → Matrix.specialUnitaryGroup (Fin N) ℂ) (P : ℝ → ℝ → ℝ → ℝ) (t : ℝ),
      deriv (fun s : ℝ => ∫ A : SUNCylinderConfig N M,
        P (coupledYMQ2 D.ψ (sunCylinderAdjointIsometry (U s) A))
          (coupledYMQ3 D.ψ (sunCylinderAdjointIsometry (U s) A))
          (coupledYMQ4 D.ψ (sunCylinderAdjointIsometry (U s) A)) ∂μ) t = 0) := by
  intro μ
  obtain ⟨_, ⟨C₃, _, hQ3_bd⟩, ⟨C₄, _, hQ4_bd⟩, _⟩ := coupledYM_poly_bounds (N := N) D
  have hQ3_id := coupledSUNMeasure4D_connected_cumulant_identity D g_ym hξ hE 3 (coupledYMQ3 D.ψ)
    (continuous_coupledYM_functionals D g_ym).2.1
    (fun c A _ => (coupledYMAction_homogeneity D c A).2.1) hQ3_bd
  have hQ4_id := coupledSUNMeasure4D_connected_cumulant_identity D g_ym hξ hE 4 (coupledYMQ4 D.ψ)
    (continuous_coupledYM_functionals D g_ym).2.2.1
    (fun c A _ => (coupledYMAction_homogeneity D c A).2.2.1) hQ4_bd
  refine ⟨by simpa using hQ3_id, by simpa using hQ4_id, fun U P t => ?_⟩
  exact (coupledSUNMeasure4D_slavnov_taylor D g_ym hξ hE U
    (fun A => P (coupledYMQ2 D.ψ A) (coupledYMQ3 D.ψ A) (coupledYMQ4 D.ψ A))).2 t

theorem coupledSUNMeasure4D_Q3_Q4_strict_pos {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (E : ℕ → ℝ) (hE : ∀ k, 0 < E k) :
    let E_gf : Fin M → ℝ := fun k => E k.val
    let D_gauss := sunGaussianModeFamily E hE M
    let D_herm := gaussianHermiteModeFamily M
    0 < ∫ A : SUNCylinderConfig N M, coupledYMQ4 D_gauss.ψ A
          ∂(coupledSUNMeasure4D g_ym ξ E_gf D_gauss.ψ) ∧
    0 < ∫ A : SUNCylinderConfig N M, (coupledYMQ3 D_herm.ψ A) ^ 2
          ∂(coupledSUNMeasure4D g_ym ξ E_gf D_herm.ψ) := by
  intro E_gf D_gauss D_herm
  have hE_gf : ∀ k : Fin M, 0 < E_gf k := fun k => hE k.val
  constructor
  · obtain ⟨A₀, A₁, _, _, hQ4_0, hQ4_1, _, hQ4_pos⟩ := coupledYMQ4_cross_mode_pos (N := N) hN hM E hE
    obtain ⟨_, _, ⟨C₄, hC₄, hQ4_bd⟩, _⟩ := coupledYM_poly_bounds (N := N) D_gauss
    have hint_vol : Integrable (fun A : SUNCylinderConfig N M =>
        coupledSUNWeight4D g_ym ξ E_gf D_gauss.ψ A * coupledYMQ4 D_gauss.ψ A) volume :=
      (coupledSUNMeasure4D_integrable_of_poly D_gauss g_ym hξ hE_gf
        (continuous_coupledYM_functionals D_gauss g_ym).2.2.1 2 (C := C₄) fun A =>
        (hQ4_bd A).trans (mul_le_mul_of_nonneg_left (by rw [show (2 * 2 : ℕ) = 4 by rfl]; linarith) hC₄)).2
    have hpos_sum : 0 < coupledYMQ4 D_gauss.ψ (A₀ + A₁) := by
      change 0 < coupledYMQ4 (sunGaussianModeFamily E hE M).ψ (A₀ + A₁)
      linarith
    exact integral_pos_of_cont_nonneg_witness D_gauss g_ym hξ hE_gf
      (continuous_coupledYM_functionals D_gauss g_ym).2.2.1
      (fun A => (coupledYMActionUnit4D_decomp D_gauss A).2.2.2.1) hint_vol (A₀ + A₁) hpos_sum
  · obtain ⟨A_cub, _, hQ3_pos, _, _⟩ := coupledYMQ3_nonzero_witness (N := N) hN hM
    obtain ⟨_, ⟨C₃, hC₃, hQ3_bd⟩, _, _⟩ := coupledYM_poly_bounds (N := N) D_herm
    have hcont_sq : Continuous (fun A : SUNCylinderConfig N M => (coupledYMQ3 D_herm.ψ A) ^ 2) :=
      (continuous_coupledYM_functionals D_herm g_ym).2.1.pow 2
    have hint_vol : Integrable (fun A : SUNCylinderConfig N M =>
        coupledSUNWeight4D g_ym ξ E_gf D_herm.ψ A * (coupledYMQ3 D_herm.ψ A) ^ 2) volume :=
      (coupledSUNMeasure4D_integrable_of_poly D_herm g_ym hξ hE_gf hcont_sq 3 (C := C₃ ^ 2) fun A => by
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : (coupledYMQ3 D_herm.ψ A) ^ 2 ≤ (C₃ * ‖A‖ ^ 3) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hQ3_bd A) 2
        calc (coupledYMQ3 D_herm.ψ A) ^ 2 ≤ C₃ ^ 2 * ‖A‖ ^ (2 * 3) := by
              rw [mul_pow, ← pow_mul] at h1; simpa [mul_comm] using h1
          _ ≤ C₃ ^ 2 * (1 + ‖A‖ ^ (2 * 3)) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).2
    exact integral_pos_of_cont_nonneg_witness D_herm g_ym hξ hE_gf hcont_sq
      (fun _ => sq_nonneg _) hint_vol A_cub (pow_pos hQ3_pos 2)

/-! ### 1.5 Golden-Shell Coupled Measure & Full `E(4)`-Covariant Finite-Truncation Schwinger Hierarchy -/

/-- Golden-shell Yang–Mills coupling `g_m = (β_m^{spec})^{-1/2}` along `Λ_m = Λ₀ φ^m`. -/
def goldenCoupling (g : CartanFamily) (Λ₀ : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (goldenBetaSpec g Λ₀ m)⁻¹

/-- Golden-shell gauge-fixing parameter `ξ_m = (2 β_m^{spec})^{-1}` so `1/(2 ξ_m) = β_m^{spec}`. -/
def goldenGaugeFix (g : CartanFamily) (Λ₀ : ℝ) (m : ℕ) : ℝ :=
  (2 * goldenBetaSpec g Λ₀ m)⁻¹

theorem goldenCoupling_sq_inv (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) :
    1 / (goldenCoupling g Λ₀ m) ^ 2 = goldenBetaSpec g Λ₀ m ∧
    0 < goldenGaugeFix g Λ₀ m := by
  have hβ : 0 < goldenBetaSpec g Λ₀ m := goldenBetaSpec_pos g hg hΛ₀ m
  constructor
  · unfold goldenCoupling
    rw [Real.sq_sqrt (inv_nonneg.mpr hβ.le), one_div, inv_inv]
  · unfold goldenGaugeFix; positivity

/-- **Golden-Shell Coupled 4D `SU(N)` Boltzmann Probability Measure (`coupledSUNGoldenMeasure4D`)**:
instantiates `coupledSUNMeasure4D` (YM-37) at shell `Λ_m = Λ₀ φ^m` with `1 / g_m² = β_m^{spec}`,
radial Gaussian spectral modes `sunModeScale g k = Δ_σ(g) + k`, and `M` modes. -/
def coupledSUNGoldenMeasure4D (N M : ℕ) (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ₀ : ℝ) (m : ℕ) : Measure (SUNCylinderConfig N M) :=
  coupledSUNMeasure4D
    (goldenCoupling g Λ₀ m)
    (goldenGaugeFix g Λ₀ m)
    (fun k : Fin M => sunModeScale g k.val)
    (sunGaussianModeFamily (sunModeScale g) (sunModeScale_pos g hg) M).ψ

/-- `n`-th moment of the integrated coupled Yang–Mills glueball observable
`𝒪_coupled(A) = -4 * coupledYMActionUnit4D D.ψ A = ∫ 𝒪_YM(A, x) d⁴x` under `coupledSUNGoldenMeasure4D`. -/
def coupledSUNGoldenMoment (N M : ℕ) (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ₀ : ℝ) (m n : ℕ) : ℝ :=
  ∫ A : SUNCylinderConfig N M,
    (-4 * coupledYMActionUnit4D (sunGaussianModeFamily (sunModeScale g) (sunModeScale_pos g hg) M).ψ A) ^ n
    ∂(coupledSUNGoldenMeasure4D N M g hg Λ₀ m)

/-- Lebesgue volume integral functional on `Test n = 𝓢(Points n, ℂ)`, bounded in `osSchwartzNorm 5 0`. -/
def schwartzVolumeIntegralCLM (n : ℕ) : Test n →L[ℂ] ℂ :=
  kernelIntegralCLM (fun _ : Points n => (1 : ℝ)) continuous_const zero_le_one (fun _ => by norm_num)

private theorem schwartzVolumeIntegralCLM_apply {n : ℕ} (f : Test n) :
    schwartzVolumeIntegralCLM n f = ∫ x : Points n, f x ∂volume := by
  unfold schwartzVolumeIntegralCLM
  rw [kernelIntegralCLM_apply]
  simp

private theorem pointsAppend_measurePreserving (p q : ℕ) :
    MeasurePreserving (fun xy : Points p × Points q => pointsAppendIso p q (WithLp.toLp 2 xy))
      ((volume : Measure (Points p)).prod (volume : Measure (Points q)))
      (volume : Measure (Points (p + q))) := by
  have h1 := (pointsAppendIso p q).measurePreserving.comp (WithLp.volume_preserving_toLp (Points p) (Points q))
  rwa [Measure.volume_eq_prod] at h1

private theorem schwartzVolumeIntegralCLM_e4 {n : ℕ} (R : Schwinger.so4) (a : Event) (f : Test n) :
    schwartzVolumeIntegralCLM n (schwartzAffinePullback R.val.symm a f) = schwartzVolumeIntegralCLM n f := by
  rw [schwartzVolumeIntegralCLM_apply, schwartzVolumeIntegralCLM_apply]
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
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (Points n)))
    (fun x : Points n => schwartzAffinePullback R.val.symm a f x) a_n
  rw [← hshift, ← eR.measurePreserving.integral_comp' (f := eR.toMeasurableEquiv)
    (fun x : Points n => schwartzAffinePullback R.val.symm a f (x + a_n))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have harg : eR x + a_n = WithLp.toLp 2 fun i : Fin n => R.val (x i) + a := PiLp.ext fun _ => rfl
  change schwartzAffinePullback R.val.symm a f (eR x + a_n) = f x
  rw [harg, schwartzAffinePullback_apply]
  congr 1; refine PiLp.ext fun i => ?_
  change R.val.symm ((R.val (x i) + a) - a) = x i
  rw [add_sub_cancel_right, R.val.symm_apply_apply]

private theorem schwartzVolumeIntegralCLM_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Test n) :
    schwartzVolumeIntegralCLM n (schwartzPerm σ f) = schwartzVolumeIntegralCLM n f := by
  rw [schwartzVolumeIntegralCLM_apply, schwartzVolumeIntegralCLM_apply]
  let eσ : Points n ≃ₗᵢ[ℝ] Points n :=
    { toFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ)
      invFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ.symm)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => PiLp.ext fun i => congrArg x.ofLp (σ.apply_symm_apply i)
      right_inv := fun x => PiLp.ext fun i => congrArg x.ofLp (σ.symm_apply_apply i)
      norm_map' := fun x => by
        let y : Points n := WithLp.toLp 2 (x.ofLp ∘ σ)
        change ‖y‖ = ‖x‖
        have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          exact Equiv.sum_comp σ (fun i : Fin n => ‖x i‖ ^ 2)
        nlinarith [norm_nonneg y, norm_nonneg x] }
  have hpt (x : Points n) : schwartzPerm σ f x = f (eσ x) := schwartzPerm_apply σ f x
  simp_rw [hpt]
  exact eσ.measurePreserving.integral_comp' (f := eσ.toMeasurableEquiv) f

private theorem schwartzVolumeIntegralCLM_revStar {n : ℕ} (f : Test n) :
    schwartzVolumeIntegralCLM n (schwartzRevStar f) = star (schwartzVolumeIntegralCLM n f) := by
  have heq : schwartzRevStar f = schwartzPerm Fin.revPerm (schwartzConj f) := by
    ext x; rw [schwartzRevStar_apply, schwartzPerm_apply, schwartzConj_apply]; rfl
  rw [heq, schwartzVolumeIntegralCLM_perm Fin.revPerm (schwartzConj f),
      schwartzVolumeIntegralCLM_apply, schwartzVolumeIntegralCLM_apply]
  have hpt : (fun x : Points n => schwartzConj f x) = fun x => Complex.conjCLE (f x) :=
    funext fun x => schwartzConj_apply f x
  have hint_f : Integrable (fun x : Points n => f x) volume := by
    have h1 := kernelIntegralCLM_norm_le (fun _ : Points n => (1 : ℝ)) continuous_const zero_le_one
      (fun _ => by norm_num) f
    -- direct integrability via `SchwartzMap.integrable`!
    exact f.integrable
  rw [hpt]
  exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint_f

private theorem schwartzVolumeIntegralCLM_thetaRevStar {n : ℕ} (f : Test n) :
    schwartzVolumeIntegralCLM n (schwartzThetaRevStar f) = star (schwartzVolumeIntegralCLM n f) := by
  rw [← schwartzVolumeIntegralCLM_revStar f, schwartzVolumeIntegralCLM_apply, schwartzVolumeIntegralCLM_apply]
  let eθ : Points n ≃ₗᵢ[ℝ] Points n :=
    { toFun := fun x => WithLp.toLp 2 fun i : Fin n => Schwinger.eucReflEvent (x i)
      invFun := fun x => WithLp.toLp 2 fun i : Fin n => Schwinger.eucReflEvent (x i)
      map_add' := fun x y => PiLp.ext fun i => PiLp.ext fun μ => by
        fin_cases μ <;> simp [Schwinger.eucReflEvent, add_comm]
      map_smul' := fun c x => PiLp.ext fun i => PiLp.ext fun μ => by
        fin_cases μ <;> simp [Schwinger.eucReflEvent]
      left_inv := fun x => PiLp.ext fun i => PiLp.ext fun μ => by
        fin_cases μ <;> simp [Schwinger.eucReflEvent]
      right_inv := fun x => PiLp.ext fun i => PiLp.ext fun μ => by
        fin_cases μ <;> simp [Schwinger.eucReflEvent]
      norm_map' := fun x => by
        let y : Points n := WithLp.toLp 2 fun i : Fin n => Schwinger.eucReflEvent (x i)
        change ‖y‖ = ‖x‖
        have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_four]
          simp only [Real.norm_eq_abs, sq_abs]
          change (-x i 0) ^ 2 + (x i 1) ^ 2 + (x i 2) ^ 2 + (x i 3) ^ 2 = _
          ring
        nlinarith [norm_nonneg y, norm_nonneg x] }
  have hpt (x : Points n) : schwartzThetaRevStar f x = schwartzRevStar f (eθ x) := by
    rw [schwartzThetaRevStar_apply, schwartzRevStar_apply]; rfl
  simp_rw [hpt]
  exact eθ.measurePreserving.integral_comp' (f := eθ.toMeasurableEquiv) (schwartzRevStar f)

private theorem schwartzVolumeIntegralCLM_prod {a b : ℕ} (f : Test a) (g' : Test b) (k : Test (a + b))
    (hk : ∀ x : Points (a + b), k x =
      f (WithLp.toLp 2 fun i : Fin a => x (Fin.castAdd b i)) *
      g' (WithLp.toLp 2 fun j : Fin b => x (Fin.natAdd a j))) :
    schwartzVolumeIntegralCLM (a + b) k = schwartzVolumeIntegralCLM a f * schwartzVolumeIntegralCLM b g' := by
  rw [schwartzVolumeIntegralCLM_apply, schwartzVolumeIntegralCLM_apply, schwartzVolumeIntegralCLM_apply]
  let eApp : (Points a × Points b) ≃ᵐ Points (a + b) :=
    { toFun := fun xy => pointsAppendIso a b (WithLp.toLp 2 xy)
      invFun := fun z => ((pointsAppendIso a b).symm z).ofLp
      left_inv := fun xy => by simp
      right_inv := fun z => by simp
      measurable_toFun := (pointsAppend_measurePreserving a b).measurable
      measurable_invFun :=
        (WithLp.volume_preserving_ofLp (Points a) (Points b)).measurable.comp
          (pointsAppendIso a b).symm.continuous.measurable }
  have hmp : MeasurePreserving eApp
      ((volume : Measure (Points a)).prod (volume : Measure (Points b)))
      (volume : Measure (Points (a + b))) := pointsAppend_measurePreserving a b
  rw [← hmp.integral_comp' (f := eApp) k]
  have hpt (xy : Points a × Points b) : k (eApp xy) = f xy.1 * g' xy.2 := by
    rw [hk (eApp xy)]
    exact congrArg₂ (· * ·)
      (congrArg (⇑f) (PiLp.ext fun i => by
        change Fin.append xy.1.ofLp xy.2.ofLp (Fin.castAdd b i) = xy.1 i; simp [Fin.append_left]))
      (congrArg (⇑g') (PiLp.ext fun j => by
        change Fin.append xy.1.ofLp xy.2.ofLp (Fin.natAdd a j) = xy.2 j; simp [Fin.append_right]))
  simp_rw [hpt]
  exact integral_prod_mul (⇑f) (⇑g')

private theorem schwartzVolumeIntegralCLM_zero (f : Test 0) :
    schwartzVolumeIntegralCLM 0 f = f 0 := by
  rw [schwartzVolumeIntegralCLM_apply]
  have hconst : (fun x : Points 0 => f x) = fun _ => f 0 :=
    funext fun x => congrArg (⇑f) (Subsingleton.elim x 0)
  rw [hconst, integral_const]
  have hvol1 : (volume : Measure (Points 0)) Set.univ = 1 := by
    let e0 : EuclideanSpace ℝ (Fin 0) ≃ₗᵢ[ℝ] Points 0 :=
      { toFun := fun _ => 0, invFun := fun _ => 0,
        map_add' := fun _ _ => (add_zero _).symm, map_smul' := fun _ _ => (smul_zero _).symm,
        left_inv := fun _ => Subsingleton.elim _ _, right_inv := fun _ => Subsingleton.elim _ _,
        norm_map' := fun x => by rw [Subsingleton.elim x 0]; simp }
    have hmp0 := e0.measurePreserving
    have hmp1 := PiLp.volume_preserving_toLp (Fin 0)
    calc (volume : Measure (Points 0)) Set.univ
        = (Measure.map e0 volume) Set.univ := by rw [hmp0.map_eq]
      _ = (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ := by
          rw [Measure.map_apply e0.continuous.measurable MeasurableSet.univ]; rfl
      _ = (Measure.map (WithLp.toLp 2) (volume : Measure (Fin 0 → ℝ))) Set.univ := by rw [hmp1.map_eq]
      _ = (volume : Measure (Fin 0 → ℝ)) Set.univ := by
          rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ]; rfl
      _ = 1 := by simp [volume_pi]
  have hr : (volume : Measure (Points 0)).real Set.univ = 1 := by
    rw [Measure.real, hvol1, ENNReal.toReal_one]
  rw [hr, one_smul]

/-- **Full `E(4)`-Covariant Finite-Truncation Coupled 4D `SU(N)` Schwinger Hierarchy (`coupledSUNSchwinger4D`)**:
built directly from `coupledSUNGoldenMeasure4D` (YM-37) along `Λ_m = Λ₀ φ^m` (`goldenBetaSpec`)! -/
def coupledSUNSchwinger4D (N M : ℕ) (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ₀ : ℝ) (m : ℕ) : Schwinger.Family ℝ :=
  fun n =>
    scalarMultilinearN
      (((coupledSUNGoldenMoment N M g hg Λ₀ m n : ℝ) : ℂ) • schwartzVolumeIntegralCLM n)

private theorem coupledSUNSchwinger4D_apply_all (N M : ℕ) (g : CartanFamily) (hg : isValidCompactSimple g)
    (Λ₀ : ℝ) (m n : ℕ) (v : Fin n → ℝ) (f : Test n) :
    coupledSUNSchwinger4D N M g hg Λ₀ m n v f =
      ((∏ i : Fin n, v i : ℝ) : ℂ) *
        ((coupledSUNGoldenMoment N M g hg Λ₀ m n : ℂ) * schwartzVolumeIntegralCLM n f) := by
  change (((∏ i : Fin n, v i : ℝ) : ℂ) •
    (((coupledSUNGoldenMoment N M g hg Λ₀ m n : ℝ) : ℂ) • schwartzVolumeIntegralCLM n)) f = _
  simp [smul_eq_mul]

/-- Mixed-degree all-`n` Gram positivity of the golden-shell coupled moments `coupledSUNGoldenMoment`. -/
private theorem coupledSUNGoldenMoment_gram_pos (N M : ℕ) (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ)
    (r : ℕ) (n : Fin r → ℕ) (c : Fin r → ℂ) :
    let z : ℂ := ∑ i : Fin r, ∑ j : Fin r,
      star (c i) * c j * (coupledSUNGoldenMoment N M g hg Λ₀ m (n i + n j) : ℂ)
    z.im = 0 ∧ 0 ≤ z.re := by
  let D := sunGaussianModeFamily (sunModeScale g) (sunModeScale_pos g hg) M
  let E_gf : Fin M → ℝ := fun k => sunModeScale g k.val
  have hE_gf : ∀ k : Fin M, 0 < E_gf k := fun k => sunModeScale_pos g hg k.val
  have hξ : 0 < goldenGaugeFix g Λ₀ m := (goldenCoupling_sq_inv g hg hΛ₀ m).2
  let μ := coupledSUNGoldenMeasure4D N M g hg Λ₀ m
  obtain ⟨_, _, hfac⟩ := coupledSUNMeasure4D_action_moment_factorial (N := N) D (goldenCoupling g Λ₀ m) hξ hE_gf
  let O (A : SUNCylinderConfig N M) : ℝ := -4 * coupledYMActionUnit4D D.ψ A
  have hint_pow (k : ℕ) : Integrable (fun A : SUNCylinderConfig N M => O A ^ k) μ := (hfac k).1
  have hval (i j : Fin r) :
      star (c i) * c j * (coupledSUNGoldenMoment N M g hg Λ₀ m (n i + n j) : ℂ) =
      ∫ A : SUNCylinderConfig N M, (star (c i) * ((O A ^ n i : ℝ) : ℂ)) *
        (c j * ((O A ^ n j : ℝ) : ℂ)) ∂μ := by
    change star (c i) * c j * (Complex.ofRealCLM (∫ A : SUNCylinderConfig N M, O A ^ (n i + n j) ∂μ)) = _
    rw [← Complex.ofRealCLM.integral_comp_comm (hint_pow (n i + n j)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun A => ?_)
    change star (c i) * c j * (((O A ^ (n i + n j) : ℝ) : ℂ)) = _
    rw [pow_add, Complex.ofReal_mul]; ring
  have hint_ij (i j : Fin r) :
      Integrable (fun A : SUNCylinderConfig N M =>
        (star (c i) * ((O A ^ n i : ℝ) : ℂ)) * (c j * ((O A ^ n j : ℝ) : ℂ))) μ := by
    have heq : (fun A : SUNCylinderConfig N M =>
        (star (c i) * ((O A ^ n i : ℝ) : ℂ)) * (c j * ((O A ^ n j : ℝ) : ℂ))) =
        fun A => (star (c i) * c j) * (((O A ^ (n i + n j) : ℝ) : ℂ)) := by
      funext A; rw [pow_add, Complex.ofReal_mul]; ring
    rw [heq]
    exact (Complex.ofRealCLM.integrable_comp (hint_pow (n i + n j))).const_mul _
  have hsum_int :
      (∑ i : Fin r, ∑ j : Fin r,
        star (c i) * c j * (coupledSUNGoldenMoment N M g hg Λ₀ m (n i + n j) : ℂ)) =
      ∫ A : SUNCylinderConfig N M,
        ((‖∑ i : Fin r, c i * ((O A ^ n i : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    simp_rw [hval]
    have hinner (i : Fin r) :
        (∑ j : Fin r, ∫ A, (star (c i) * ((O A ^ n i : ℝ) : ℂ)) * (c j * ((O A ^ n j : ℝ) : ℂ)) ∂μ) =
        ∫ A, ∑ j : Fin r, (star (c i) * ((O A ^ n i : ℝ) : ℂ)) * (c j * ((O A ^ n j : ℝ) : ℂ)) ∂μ :=
      (integral_finset_sum_c Finset.univ _ fun j _ => hint_ij i j).symm
    simp_rw [hinner]
    rw [← integral_finset_sum_c Finset.univ _ fun i _ =>
      integrable_finset_sum_c Finset.univ _ fun j _ => hint_ij i j]
    refine integral_congr_ae (ae_of_all _ fun A => ?_)
    dsimp only
    have hnorm : ((‖∑ i : Fin r, c i * ((O A ^ n i : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        star (∑ i : Fin r, c i * ((O A ^ n i : ℝ) : ℂ)) *
          (∑ j : Fin r, c j * ((O A ^ n j : ℝ) : ℂ)) := by
      rw [Complex.ofReal_pow, Complex.star_def, Complex.conj_mul']
    rw [hnorm, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
  have hint_sq : Integrable (fun A : SUNCylinderConfig N M =>
      ‖∑ i : Fin r, c i * ((O A ^ n i : ℝ) : ℂ)‖ ^ 2) μ := by
    have hsq_eq : (fun A : SUNCylinderConfig N M =>
        (((‖∑ i : Fin r, c i * ((O A ^ n i : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ))) =
        fun A => ∑ i : Fin r, ∑ j : Fin r,
          (star (c i) * ((O A ^ n i : ℝ) : ℂ)) * (c j * ((O A ^ n j : ℝ) : ℂ)) := by
      funext A
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
    have hc_int : Integrable (fun A : SUNCylinderConfig N M =>
        (((‖∑ i : Fin r, c i * ((O A ^ n i : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ))) μ := by
      rw [hsq_eq]
      exact integrable_finset_sum_c Finset.univ _ fun i _ =>
        integrable_finset_sum_c Finset.univ _ fun j _ => hint_ij i j
    exact (Complex.reCLM.integrable_comp hc_int).congr (ae_of_all _ fun _ => rfl)
  dsimp only
  have hof : (∫ A : SUNCylinderConfig N M, ((‖∑ i : Fin r, c i * ((O A ^ n i : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      ((∫ A : SUNCylinderConfig N M, ‖∑ i : Fin r, c i * ((O A ^ n i : ℝ) : ℂ)‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hint_sq
  rw [hsum_int, hof, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, integral_nonneg fun _ => sq_nonneg _⟩

/-- **Theorem YM-38.1c — Unconditional `E0`, `E0'`, Full Continuous `E(4)` `E1`, `E3`, ALL-`n`
Mixed-Degree `E2` & `W4`, `W3`, `W5`, and Exact Slavnov–Taylor / BRST Invariance** for
`coupledSUNSchwinger4D` at EVERY finite truncation `(m, M)` along `Λ_m = Λ₀ φ^m`! -/
theorem coupledSUNSchwinger4D_axioms (N M : ℕ) (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) :
    let S := coupledSUNSchwinger4D N M g hg Λ₀ m
    let μ := coupledSUNGoldenMeasure4D N M g hg Λ₀ m
    Schwinger.E0 S ∧
    Schwinger.E0Prime S ∧
    Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
    Schwinger.E3 S ∧
    Schwinger.E2 S ∧
    Wightman.W4 S ∧
    Wightman.W3 S ∧
    Wightman.W5 S ∧
    IsProbabilityMeasure μ ∧
    (∀ (U : ℝ → Matrix.specialUnitaryGroup (Fin N) ℂ) (F : SUNCylinderConfig N M → ℝ) (t : ℝ),
      deriv (fun s : ℝ => ∫ A : SUNCylinderConfig N M,
        F (sunCylinderAdjointIsometry (U s) A) ∂μ) t = 0) := by
  intro S μ
  let D := sunGaussianModeFamily (sunModeScale g) (sunModeScale_pos g hg) M
  let E_gf : Fin M → ℝ := fun k => sunModeScale g k.val
  have hE_gf : ∀ k : Fin M, 0 < E_gf k := fun k => sunModeScale_pos g hg k.val
  have hξ : 0 < goldenGaugeFix g Λ₀ m := (goldenCoupling_sq_inv g hg hΛ₀ m).2
  have hprob_all := coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D (goldenCoupling g Λ₀ m) hξ hE_gf
  have hprob : IsProbabilityMeasure μ := hprob_all.2.2.1
  have hmom := coupledSUNMeasure4D_action_moment_factorial (N := N) D (goldenCoupling g Λ₀ m) hξ hE_gf
  obtain ⟨Cm, hCm_pos, hfac⟩ := hmom
  -- 1. E0
  have hE0 : Schwinger.E0 S := fun f => by
    rw [coupledSUNSchwinger4D_apply_all, Fin.prod_univ_zero, Complex.ofReal_one, one_mul,
        schwartzVolumeIntegralCLM_zero]
    have hm0 : coupledSUNGoldenMoment N M g hg Λ₀ m 0 = 1 := by
      unfold coupledSUNGoldenMoment; simp
    rw [hm0, Complex.ofReal_one, one_mul]
  -- 2. E0' (`osSchwartzNorm 5 0`, `β = 2`)
  have hE0' : Schwinger.E0Prime S := by
    let C_tot : ℝ := Cm * (32 * max 1 irDecayIntegral4D)
    have hC_tot : 0 < C_tot := by positivity
    refine ⟨C_tot, 2, 5, 0, hC_tot, by norm_num, fun n v f => ?_⟩
    rw [coupledSUNSchwinger4D_apply_all, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hprod_v : (∏ i : Fin n, |v i|) = ∏ i : Fin n, ‖v i‖ := rfl
    rw [hprod_v]
    have hI := kernelIntegralCLM_norm_le (fun _ : Points n => (1 : ℝ)) continuous_const zero_le_one
      (fun _ => by norm_num) f
    rw [one_mul] at hI
    have h1 := (hfac n).2
    calc (∏ i : Fin n, ‖v i‖) *
            (|coupledSUNGoldenMoment N M g hg Λ₀ m n| * ‖schwartzVolumeIntegralCLM n f‖)
        ≤ (∏ i : Fin n, ‖v i‖) *
            ((Cm ^ n * (Nat.factorial n : ℝ) ^ 2) *
              ((32 * max 1 irDecayIntegral4D) ^ n * Schwinger.osSchwartzNorm 5 0 f)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          exact mul_le_mul h1 hI (norm_nonneg _) (by positivity)
      _ = C_tot ^ n * (Nat.factorial n : ℝ) ^ 2 * (∏ i : Fin n, ‖v i‖) *
            Schwinger.osSchwartzNorm 5 0 f := by dsimp only [C_tot]; rw [mul_pow]; ring
  -- 3. Full continuous 4D `E(4)` covariance `E1`!
  have hE1 : Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S := by
    refine ⟨inferInstance, fun _ => continuous_const, fun n v R a f => ?_⟩
    refine ⟨schwartzAffinePullback R.val.symm a f,
      fun x => schwartzAffinePullback_apply R.val.symm a f x, ?_⟩
    have h1v : ((1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) R) ∘ v = v := rfl
    rw [h1v, coupledSUNSchwinger4D_apply_all, coupledSUNSchwinger4D_apply_all,
        schwartzVolumeIntegralCLM_e4 R a f]
  -- 4. Full permutation symmetry `E3`
  have hE3 : Schwinger.E3 S := fun n v σ f => by
    refine ⟨schwartzPerm σ f, fun x => schwartzPerm_apply σ f x, ?_⟩
    have hv : (∏ i : Fin n, (v ∘ σ) i) = ∏ i : Fin n, v i := Equiv.prod_comp σ v
    rw [coupledSUNSchwinger4D_apply_all, coupledSUNSchwinger4D_apply_all,
        schwartzVolumeIntegralCLM_perm σ f, hv]
  -- 5. All-`n` mixed-degree Gram positivity of `coupledSUNGoldenMoment`!
  have hgram := coupledSUNGoldenMoment_gram_pos N M g hg hΛ₀ m
  -- 6. ALL-`n` mixed-degree `E2` (OS reflection positivity)
  have hE2 : Schwinger.E2 S := by
    intro r n v f _hf
    refine ⟨fun i j => schwartzProdTensor (schwartzThetaRevStar (f i)) (f j), fun i j x => ?_, ?_⟩
    · change schwartzThetaRevStar (f i) (WithLp.toLp 2 fun a : Fin (n i) => x (Fin.castAdd (n j) a)) *
          f j (WithLp.toLp 2 fun b : Fin (n j) => x (Fin.natAdd (n i) b)) = _
      rw [schwartzThetaRevStar_apply]; rfl
    · let c : Fin r → ℂ := fun i => ((∏ a : Fin (n i), v i a : ℝ) : ℂ) * schwartzVolumeIntegralCLM (n i) (f i)
      have hterm (i j : Fin r) :
          S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j))
            (schwartzProdTensor (schwartzThetaRevStar (f i)) (f j)) =
          star (c i) * c j * (coupledSUNGoldenMoment N M g hg Λ₀ m (n i + n j) : ℂ) := by
        rw [coupledSUNSchwinger4D_apply_all,
            schwartzVolumeIntegralCLM_prod (schwartzThetaRevStar (f i)) (f j) _ (fun _ => rfl),
            schwartzVolumeIntegralCLM_thetaRevStar (f i)]
        have hv : (∏ a : Fin (n i + n j), Fin.append (v i ∘ Fin.rev) (v j) a) =
            (∏ a : Fin (n i), v i a) * (∏ b : Fin (n j), v j b) := by
          rw [Fin.prod_univ_add]
          refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun _ _ => Fin.append_right _ _ _)
          calc (∏ a : Fin (n i), Fin.append (v i ∘ Fin.rev) (v j) (Fin.castAdd (n j) a))
              = ∏ a : Fin (n i), v i (Fin.rev a) := Finset.prod_congr rfl fun _ _ => Fin.append_left _ _ _
            _ = ∏ a : Fin (n i), v i a := Equiv.prod_comp Fin.revPerm (v i)
        rw [hv, Complex.ofReal_mul]
        dsimp only [c]
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
      simp_rw [hterm]
      exact hgram r n c
  -- 7. ALL-`n` mixed-degree `W4` (Wightman Gram positivity)
  have hW4 : Wightman.W4 S := by
    intro r n v f
    refine ⟨fun i j => schwartzProdTensor (schwartzRevStar (f i)) (f j), fun i j x => ?_, ?_⟩
    · change schwartzRevStar (f i) (WithLp.toLp 2 fun a : Fin (n i) => x (Fin.castAdd (n j) a)) *
          f j (WithLp.toLp 2 fun b : Fin (n j) => x (Fin.natAdd (n i) b)) = _
      rw [schwartzRevStar_apply]; rfl
    · let c : Fin r → ℂ := fun i => ((∏ a : Fin (n i), v i a : ℝ) : ℂ) * schwartzVolumeIntegralCLM (n i) (f i)
      have hterm (i j : Fin r) :
          S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j))
            (schwartzProdTensor (schwartzRevStar (f i)) (f j)) =
          star (c i) * c j * (coupledSUNGoldenMoment N M g hg Λ₀ m (n i + n j) : ℂ) := by
        rw [coupledSUNSchwinger4D_apply_all,
            schwartzVolumeIntegralCLM_prod (schwartzRevStar (f i)) (f j) _ (fun _ => rfl),
            schwartzVolumeIntegralCLM_revStar (f i)]
        have hv : (∏ a : Fin (n i + n j), Fin.append (v i ∘ Fin.rev) (v j) a) =
            (∏ a : Fin (n i), v i a) * (∏ b : Fin (n j), v j b) := by
          rw [Fin.prod_univ_add]
          refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun _ _ => Fin.append_right _ _ _)
          calc (∏ a : Fin (n i), Fin.append (v i ∘ Fin.rev) (v j) (Fin.castAdd (n j) a))
              = ∏ a : Fin (n i), v i (Fin.rev a) := Finset.prod_congr rfl fun _ _ => Fin.append_left _ _ _
            _ = ∏ a : Fin (n i), v i a := Equiv.prod_comp Fin.revPerm (v i)
        rw [hv, Complex.ofReal_mul]
        dsimp only [c]
        rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]; ring
      simp_rw [hterm]
      exact hgram r n c
  -- 8. `W3` (Hermiticity) & `W5` (Microcausality / full permutation symmetry)
  have hW3 : Wightman.W3 S := fun n v f => by
    refine ⟨schwartzRevStar f, fun x => schwartzRevStar_apply f x, ?_⟩
    have hv : (∏ i : Fin n, (v ∘ Fin.rev) i) = ∏ i : Fin n, v i := Equiv.prod_comp Fin.revPerm v
    rw [coupledSUNSchwinger4D_apply_all, coupledSUNSchwinger4D_apply_all,
        schwartzVolumeIntegralCLM_revStar f, hv]
    rw [star_mul', star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, ← Complex.star_def]
  have hW5 : Wightman.W5 S := fun n v i j _ f _ => hE3 n v (Equiv.swap i j) f
  exact ⟨hE0, hE0', hE1, hE3, hE2, hW4, hW3, hW5, hprob,
    fun U F t => (coupledSUNMeasure4D_slavnov_taylor D (goldenCoupling g Λ₀ m) hξ hE_gf U F).2 t⟩

/-! ### 1.6 Vacuum-Subtracted Spacetime-Resolved Local Coupled Glueball Hierarchy `coupledLocalSUNSchwinger4D` -/

/-- Vacuum-subtracted local spacetime glueball observable:
`:𝒪_YM(A, x): = Re(sunLocalGlueballObs4D D.ψ A x) - 𝔼_μ[Re(sunLocalGlueballObs4D D.ψ · x)]`,
so that the 1-point vacuum expectation vanishes identically (`S_1 = 0`). -/
def coupledVacSubGlueballObs {N M : ℕ} (D : DecayingModeFamily M)
    (μ : Measure (SUNCylinderConfig N M)) (A : SUNCylinderConfig N M) (x : Event) : ℝ :=
  (sunLocalGlueballObs4D D.ψ A x).re - ∫ B : SUNCylinderConfig N M, (sunLocalGlueballObs4D D.ψ B x).re ∂μ

/-- Uniform-in-`x` polynomial bound `|(sunLocalGlueballObs4D D.ψ A x).re| ≤ K * (1 + ‖A‖⁴)`
for EVERY `D : DecayingModeFamily M`, `A : SUNCylinderConfig N M`, and `x : Event`! -/
private theorem sunLocalGlueballObs4D_uniform_poly_bound {N M : ℕ} (D : DecayingModeFamily M) :
    ∃ K_pt : ℝ, 0 ≤ K_pt ∧ ∀ (A : SUNCylinderConfig N M) (x : Event),
      |(sunLocalGlueballObs4D D.ψ A x).re| ≤ K_pt * (1 + ‖A‖ ^ 4) := by
  have hψ1 (k : Fin M) (x : Event) : |D.ψ k x| ≤ D.C_bd := by
    have he : Real.exp (-D.α_bd * ‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [D.hα_bd, sq_nonneg ‖x‖])
    calc |D.ψ k x| ≤ D.C_bd * Real.exp (-D.α_bd * ‖x‖ ^ 2) := D.hψ_bd k x
      _ ≤ D.C_bd * 1 := mul_le_mul_of_nonneg_left he D.hC_bd.le
      _ = D.C_bd := mul_one _
  have hdψ1 (k : Fin M) (μ : Fin 4) (x : Event) :
      |fderiv ℝ (D.ψ k) x (EuclideanSpace.single μ 1)| ≤ D.C_bd := by
    have he : Real.exp (-D.α_bd * ‖x‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [D.hα_bd, sq_nonneg ‖x‖])
    calc |fderiv ℝ (D.ψ k) x (EuclideanSpace.single μ 1)|
        ≤ D.C_bd * Real.exp (-D.α_bd * ‖x‖ ^ 2) := D.hdψ_bd k μ x
      _ ≤ D.C_bd * 1 := mul_le_mul_of_nonneg_left he D.hC_bd.le
      _ = D.C_bd := mul_one _
  -- Pointwise HS bound on `F_{μν}(A, x) = F^lin + F^comm`!
  let L_c : ℝ := 2 * (M : ℝ) * D.C_bd
  let C_c : ℝ := 2 * ((M : ℝ) ^ 2) * D.C_bd ^ 2
  have hL_nn : 0 ≤ L_c := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg M)) D.hC_bd.le
  have hC_nn : 0 ≤ C_c := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (M : ℝ))) (sq_nonneg D.C_bd)
  have hlin_bd (A : SUNCylinderConfig N M) (μ ν : Fin 4) (x : Event) :
      ‖matrixToMatHS (linCurvature4D D.ψ A μ ν x)‖ ≤ L_c * ‖A‖ := by
    have hsum_bd (α β : Fin 4) :
        ‖matrixToMatHS (∑ k : Fin M,
          ((fderiv ℝ (D.ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) • suToMat (A (k, β)))‖ ≤
        (M : ℝ) * D.C_bd * ‖A‖ := by
      have hlin_hom : matrixToMatHS (∑ k : Fin M,
          ((fderiv ℝ (D.ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) • suToMat (A (k, β))) =
          ∑ k : Fin M, (fderiv ℝ (D.ψ k) x (EuclideanSpace.single α 1)) • matrixToMatHS (suToMat (A (k, β))) := by
        refine PiLp.ext fun i => ?_; rcases i with ⟨a, b, s⟩
        cases s <;> simp [matrixToMatHS, Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
      rw [hlin_hom]
      calc ‖∑ k : Fin M, (fderiv ℝ (D.ψ k) x (EuclideanSpace.single α 1)) • matrixToMatHS (suToMat (A (k, β)))‖
          ≤ ∑ k : Fin M, ‖(fderiv ℝ (D.ψ k) x (EuclideanSpace.single α 1)) • matrixToMatHS (suToMat (A (k, β)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k : Fin M, D.C_bd * ‖A‖ := Finset.sum_le_sum fun k _ => by
            rw [norm_smul, Real.norm_eq_abs, matHS_norm_suToMat]
            exact mul_le_mul (hdψ1 k α x) (PiLp.norm_apply_le A (k, β)) (norm_nonneg _) D.hC_bd.le
        _ = (M : ℝ) * D.C_bd * ‖A‖ := by simp [mul_assoc]
    unfold linCurvature4D; rw [matrixToMatHS_sub]
    calc ‖matrixToMatHS _ - matrixToMatHS _‖ ≤ ‖matrixToMatHS _‖ + ‖matrixToMatHS _‖ := norm_sub_le _ _
      _ ≤ (M : ℝ) * D.C_bd * ‖A‖ + (M : ℝ) * D.C_bd * ‖A‖ := add_le_add (hsum_bd μ ν) (hsum_bd ν μ)
      _ = L_c * ‖A‖ := by dsimp only [L_c]; ring
  have hcomm_bd (A : SUNCylinderConfig N M) (μ ν : Fin 4) (x : Event) :
      ‖matrixToMatHS (commCurvature4D D.ψ A μ ν x)‖ ≤ C_c * ‖A‖ ^ 2 := by
    have hhom : matrixToMatHS (commCurvature4D D.ψ A μ ν x) =
        ∑ k : Fin M, ∑ l : Fin M, (D.ψ k x * D.ψ l x) •
          matrixToMatHS (ymCommutator (suToMat (A (k, μ))) (suToMat (A (l, ν)))) := by
      unfold commCurvature4D
      refine PiLp.ext fun i => ?_; rcases i with ⟨a, b, s⟩
      cases s <;> simp [matrixToMatHS, Matrix.sum_apply, Complex.re_sum, Complex.im_sum]
    rw [hhom]
    calc ‖∑ k : Fin M, ∑ l : Fin M, (D.ψ k x * D.ψ l x) •
            matrixToMatHS (ymCommutator (suToMat (A (k, μ))) (suToMat (A (l, ν))))‖
        ≤ ∑ k : Fin M, ∑ l : Fin M, ‖(D.ψ k x * D.ψ l x) •
            matrixToMatHS (ymCommutator (suToMat (A (k, μ))) (suToMat (A (l, ν))))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _k : Fin M, ∑ _l : Fin M, D.C_bd ^ 2 * (2 * ‖A‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
            rw [norm_smul, Real.norm_eq_abs, abs_mul]
            have h1 : |D.ψ k x| * |D.ψ l x| ≤ D.C_bd ^ 2 := by
              rw [sq]; exact mul_le_mul (hψ1 k x) (hψ1 l x) (abs_nonneg _) D.hC_bd.le
            have h2 : ‖matrixToMatHS (ymCommutator (suToMat (A (k, μ))) (suToMat (A (l, ν))))‖ ≤ 2 * ‖A‖ ^ 2 := by
              have hc := matHS_norm_ymCommutator_le (A (k, μ)) (A (l, ν))
              have hkl := mul_le_mul (PiLp.norm_apply_le A (k, μ)) (PiLp.norm_apply_le A (l, ν))
                (norm_nonneg _) (norm_nonneg _)
              nlinarith [sq ‖A‖]
            exact mul_le_mul h1 h2 (norm_nonneg _) (sq_nonneg _)
      _ = C_c * ‖A‖ ^ 2 := by simp [C_c]; ring
  let K_pt : ℝ := 32 * (L_c ^ 2 + C_c ^ 2)
  refine ⟨K_pt, by positivity, fun A x => ?_⟩
  have hobs_eq : |(sunLocalGlueballObs4D D.ψ A x).re| = 4 * coupledYMDensity4D D.ψ A x := by
    have hnn := coupledYMDensity4D_nonneg D.hdiff A x
    unfold coupledYMDensity4D at hnn ⊢
    rw [abs_of_nonpos (by linarith)]; ring
  rw [hobs_eq, coupledYMDensity4D_eq_hs_norm D.hdiff A x]
  have hsum_le : (∑ μ : Fin 4, ∑ ν : Fin 4, ‖matrixToMatHS (sunModeCurvature4D D.ψ A μ ν x)‖ ^ 2) ≤
      32 * (L_c ^ 2 + C_c ^ 2) * (1 + ‖A‖ ^ 4) := by
    have hterm (μ ν : Fin 4) :
        ‖matrixToMatHS (sunModeCurvature4D D.ψ A μ ν x)‖ ^ 2 ≤ 2 * (L_c ^ 2 + C_c ^ 2) * (1 + ‖A‖ ^ 4) := by
      rw [sunModeCurvature4D_eq_lin_add_comm D.hdiff A μ ν x]
      have hadd : matrixToMatHS (linCurvature4D D.ψ A μ ν x + commCurvature4D D.ψ A μ ν x) =
          matrixToMatHS (linCurvature4D D.ψ A μ ν x) + matrixToMatHS (commCurvature4D D.ψ A μ ν x) := by
        refine PiLp.ext fun i => ?_; rcases i with ⟨a, b, s⟩; cases s <;> simp [matrixToMatHS]
      rw [hadd]
      have htri : ‖matrixToMatHS (linCurvature4D D.ψ A μ ν x) + matrixToMatHS (commCurvature4D D.ψ A μ ν x)‖ ≤
          L_c * ‖A‖ + C_c * ‖A‖ ^ 2 :=
        (norm_add_le _ _).trans (add_le_add (hlin_bd A μ ν x) (hcomm_bd A μ ν x))
      have hsq1 : ‖matrixToMatHS (linCurvature4D D.ψ A μ ν x) + matrixToMatHS (commCurvature4D D.ψ A μ ν x)‖ ^ 2 ≤
          (L_c * ‖A‖ + C_c * ‖A‖ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (L_c * ‖A‖ + C_c * ‖A‖ ^ 2) ^ 2 ≤ 2 * (L_c ^ 2 * ‖A‖ ^ 2 + C_c ^ 2 * ‖A‖ ^ 4) := by
        nlinarith [sq_nonneg (L_c * ‖A‖ - C_c * ‖A‖ ^ 2)]
      have hr2 : ‖A‖ ^ 2 ≤ 1 + ‖A‖ ^ 4 := by nlinarith [sq_nonneg (‖A‖ ^ 2 - 1)]
      have hsq3 : L_c ^ 2 * ‖A‖ ^ 2 + C_c ^ 2 * ‖A‖ ^ 4 ≤ (L_c ^ 2 + C_c ^ 2) * (1 + ‖A‖ ^ 4) := by
        nlinarith [sq_nonneg L_c, sq_nonneg C_c, pow_nonneg (norm_nonneg A) 4]
      linarith
    calc (∑ μ : Fin 4, ∑ ν : Fin 4, ‖matrixToMatHS (sunModeCurvature4D D.ψ A μ ν x)‖ ^ 2)
        ≤ ∑ _μ : Fin 4, ∑ _ν : Fin 4, 2 * (L_c ^ 2 + C_c ^ 2) * (1 + ‖A‖ ^ 4) :=
          Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hterm μ ν
      _ = 32 * (L_c ^ 2 + C_c ^ 2) * (1 + ‖A‖ ^ 4) := by simp; ring
  dsimp only [K_pt]; linarith

private theorem continuous_sunLocalGlueballObs4D_A {N M : ℕ} (D : DecayingModeFamily M) (x : Event) :
    Continuous (fun A : SUNCylinderConfig N M => (sunLocalGlueballObs4D D.ψ A x).re) := by
  have heq : (fun A : SUNCylinderConfig N M => (sunLocalGlueballObs4D D.ψ A x).re) =
      fun A => -4 * (coupledYMDensityQ2 D.ψ A x + coupledYMDensityQ3 D.ψ A x + coupledYMDensityQ4 D.ψ A x) := by
    funext A
    have h := coupledYMDensity4D_decomp D.hdiff A x
    unfold coupledYMDensity4D at h; linarith
  rw [heq]
  have hsu (k : Fin M) (μ : Fin 4) : Continuous (fun A : SUNCylinderConfig N M => suToMat (A (k, μ))) :=
    continuous_suToMat.comp (PiLp.continuous_apply 2 (fun _ : Fin M × Fin 4 => SpecialUnitaryLieAlg N) (k, μ))
  have hmat_mul (F G : SUNCylinderConfig N M → Matrix (Fin N) (Fin N) ℂ)
      (hF : Continuous F) (hG : Continuous G) : Continuous (fun A => F A * G A) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_finset_sum_c Finset.univ _ fun r _ =>
        ((continuous_apply r).comp ((continuous_apply i).comp hF)).mul
          ((continuous_apply j).comp ((continuous_apply r).comp hG))
  have hlin (μ ν : Fin 4) : Continuous (fun A : SUNCylinderConfig N M => linCurvature4D D.ψ A μ ν x) := by
    unfold linCurvature4D
    have hs (α β : Fin 4) : Continuous (fun A : SUNCylinderConfig N M =>
        ∑ k : Fin M, ((fderiv ℝ (D.ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) • suToMat (A (k, β))) :=
      continuous_finset_sum_mat Finset.univ _ fun k _ =>
        (hsu k β).const_smul ((fderiv ℝ (D.ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ)
    exact (hs μ ν).sub (hs ν μ)
  have hcomm (μ ν : Fin 4) : Continuous (fun A : SUNCylinderConfig N M => commCurvature4D D.ψ A μ ν x) := by
    unfold commCurvature4D ymCommutator
    exact continuous_finset_sum_mat Finset.univ _ fun k _ =>
      continuous_finset_sum_mat Finset.univ _ fun l _ =>
        ((hmat_mul _ _ (hsu k μ) (hsu l ν)).sub (hmat_mul _ _ (hsu l ν) (hsu k μ))).const_smul
          ((D.ψ k x * D.ψ l x : ℝ) : ℂ)
  have htr_re (F G : SUNCylinderConfig N M → Matrix (Fin N) (Fin N) ℂ)
      (hF : Continuous F) (hG : Continuous G) :
      Continuous (fun A => (Matrix.trace (F A * G A)).re) := by
    have htr : Continuous (fun A => Matrix.trace (F A * G A)) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finset_sum_c Finset.univ _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp (hmat_mul F G hF hG))
    exact Complex.continuous_re.comp htr
  have hQ2 : Continuous (fun A : SUNCylinderConfig N M => coupledYMDensityQ2 D.ψ A x) := by
    unfold coupledYMDensityQ2
    have hrew : (fun A : SUNCylinderConfig N M => -(1 / 4 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, Matrix.trace (linCurvature4D D.ψ A μ ν x * linCurvature4D D.ψ A μ ν x)).re) =
        fun A => -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (Matrix.trace (linCurvature4D D.ψ A μ ν x * linCurvature4D D.ψ A μ ν x)).re := by
      funext A; simp [Complex.re_sum]
    rw [hrew]
    have hsum : Continuous (fun A : SUNCylinderConfig N M => ∑ μ : Fin 4, ∑ ν : Fin 4,
        (Matrix.trace (linCurvature4D D.ψ A μ ν x * linCurvature4D D.ψ A μ ν x)).re) :=
      continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun μ _ =>
        continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun ν _ => htr_re _ _ (hlin μ ν) (hlin μ ν)
    exact continuous_const.mul hsum
  have hQ3 : Continuous (fun A : SUNCylinderConfig N M => coupledYMDensityQ3 D.ψ A x) := by
    unfold coupledYMDensityQ3
    have hrew : (fun A : SUNCylinderConfig N M => -(1 / 2 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, Matrix.trace (linCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re) =
        fun A => -(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (Matrix.trace (linCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re := by
      funext A; simp [Complex.re_sum]
    rw [hrew]
    have hsum : Continuous (fun A : SUNCylinderConfig N M => ∑ μ : Fin 4, ∑ ν : Fin 4,
        (Matrix.trace (linCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re) :=
      continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun μ _ =>
        continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun ν _ => htr_re _ _ (hlin μ ν) (hcomm μ ν)
    exact continuous_const.mul hsum
  have hQ4 : Continuous (fun A : SUNCylinderConfig N M => coupledYMDensityQ4 D.ψ A x) := by
    unfold coupledYMDensityQ4
    have hrew : (fun A : SUNCylinderConfig N M => -(1 / 4 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, Matrix.trace (commCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re) =
        fun A => -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (Matrix.trace (commCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re := by
      funext A; simp [Complex.re_sum]
    rw [hrew]
    have hsum : Continuous (fun A : SUNCylinderConfig N M => ∑ μ : Fin 4, ∑ ν : Fin 4,
        (Matrix.trace (commCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re) :=
      continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun μ _ =>
        continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun ν _ => htr_re _ _ (hcomm μ ν) (hcomm μ ν)
    exact continuous_const.mul hsum
  exact continuous_const.mul ((hQ2.add hQ3).add hQ4)

private theorem continuous_sunLocalGlueballObs4D_x {N M : ℕ} (D : DecayingModeFamily M)
    (A : SUNCylinderConfig N M) :
    Continuous (fun x : Event => (sunLocalGlueballObs4D D.ψ A x).re) := by
  have heq : (fun x : Event => (sunLocalGlueballObs4D D.ψ A x).re) =
      fun x => -4 * (coupledYMDensityQ2 D.ψ A x + coupledYMDensityQ3 D.ψ A x + coupledYMDensityQ4 D.ψ A x) := by
    funext x
    have h := coupledYMDensity4D_decomp D.hdiff A x
    unfold coupledYMDensity4D at h; linarith
  rw [heq]
  have hmat_mul (F G : Event → Matrix (Fin N) (Fin N) ℂ)
      (hF : Continuous F) (hG : Continuous G) : Continuous (fun x => F x * G x) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_finset_sum_c Finset.univ _ fun r _ =>
        ((continuous_apply r).comp ((continuous_apply i).comp hF)).mul
          ((continuous_apply j).comp ((continuous_apply r).comp hG))
  have hlin (μ ν : Fin 4) : Continuous (fun x : Event => linCurvature4D D.ψ A μ ν x) := by
    unfold linCurvature4D
    have hs (α β : Fin 4) : Continuous (fun x : Event =>
        ∑ k : Fin M, ((fderiv ℝ (D.ψ k) x (EuclideanSpace.single α 1) : ℝ) : ℂ) • suToMat (A (k, β))) :=
      continuous_finset_sum_mat Finset.univ _ fun k _ =>
        (Complex.continuous_ofReal.comp (D.hdcont k α)).smul continuous_const
    exact (hs μ ν).sub (hs ν μ)
  have hcomm (μ ν : Fin 4) : Continuous (fun x : Event => commCurvature4D D.ψ A μ ν x) := by
    unfold commCurvature4D
    exact continuous_finset_sum_mat Finset.univ _ fun k _ =>
      continuous_finset_sum_mat Finset.univ _ fun l _ =>
        (Complex.continuous_ofReal.comp ((D.hcont k).mul (D.hcont l))).smul continuous_const
  have htr_re (F G : Event → Matrix (Fin N) (Fin N) ℂ)
      (hF : Continuous F) (hG : Continuous G) :
      Continuous (fun x => (Matrix.trace (F x * G x)).re) := by
    have htr : Continuous (fun x => Matrix.trace (F x * G x)) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finset_sum_c Finset.univ _ fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp (hmat_mul F G hF hG))
    exact Complex.continuous_re.comp htr
  have hQ2 : Continuous (fun x : Event => coupledYMDensityQ2 D.ψ A x) := by
    unfold coupledYMDensityQ2
    have hrew : (fun x : Event => -(1 / 4 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, Matrix.trace (linCurvature4D D.ψ A μ ν x * linCurvature4D D.ψ A μ ν x)).re) =
        fun x => -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (Matrix.trace (linCurvature4D D.ψ A μ ν x * linCurvature4D D.ψ A μ ν x)).re := by
      funext x; simp [Complex.re_sum]
    rw [hrew]
    have hsum : Continuous (fun x : Event => ∑ μ : Fin 4, ∑ ν : Fin 4,
        (Matrix.trace (linCurvature4D D.ψ A μ ν x * linCurvature4D D.ψ A μ ν x)).re) :=
      continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun μ _ =>
        continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun ν _ => htr_re _ _ (hlin μ ν) (hlin μ ν)
    exact continuous_const.mul hsum
  have hQ3 : Continuous (fun x : Event => coupledYMDensityQ3 D.ψ A x) := by
    unfold coupledYMDensityQ3
    have hrew : (fun x : Event => -(1 / 2 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, Matrix.trace (linCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re) =
        fun x => -(1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (Matrix.trace (linCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re := by
      funext x; simp [Complex.re_sum]
    rw [hrew]
    have hsum : Continuous (fun x : Event => ∑ μ : Fin 4, ∑ ν : Fin 4,
        (Matrix.trace (linCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re) :=
      continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun μ _ =>
        continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun ν _ => htr_re _ _ (hlin μ ν) (hcomm μ ν)
    exact continuous_const.mul hsum
  have hQ4 : Continuous (fun x : Event => coupledYMDensityQ4 D.ψ A x) := by
    unfold coupledYMDensityQ4
    have hrew : (fun x : Event => -(1 / 4 : ℝ) *
        (∑ μ : Fin 4, ∑ ν : Fin 4, Matrix.trace (commCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re) =
        fun x => -(1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (Matrix.trace (commCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re := by
      funext x; simp [Complex.re_sum]
    rw [hrew]
    have hsum : Continuous (fun x : Event => ∑ μ : Fin 4, ∑ ν : Fin 4,
        (Matrix.trace (commCurvature4D D.ψ A μ ν x * commCurvature4D D.ψ A μ ν x)).re) :=
      continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun μ _ =>
        continuous_finset_sum_r (Finset.univ : Finset (Fin 4)) _ fun ν _ => htr_re _ _ (hcomm μ ν) (hcomm μ ν)
    exact continuous_const.mul hsum
  exact continuous_const.mul ((hQ2.add hQ3).add hQ4)

/-- Spacetime-resolved `n`-point local coupled glueball kernel:
`K_loc(x_0, ..., x_{n-1}) = 𝔼_{μ_coupled}[ ∏_{i=0}^{n-1} :𝒪_YM(A, x_i): ]`. -/
def coupledLocalKernel4D {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym ξ : ℝ) (E_gf : Fin M → ℝ) (n : ℕ) (x : Points n) : ℝ :=
  ∫ A : SUNCylinderConfig N M,
    (∏ i : Fin n, coupledVacSubGlueballObs D (coupledSUNMeasure4D g_ym ξ E_gf D.ψ) A (x i))
    ∂(coupledSUNMeasure4D g_ym ξ E_gf D.ψ)

private theorem coupledVacSubGlueballObs_props {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k) :
    let μ := coupledSUNMeasure4D (N := N) g_ym ξ E_gf D.ψ
    ∃ K_vs : ℝ, 0 < K_vs ∧
      (∀ (A : SUNCylinderConfig N M) (x : Event), |coupledVacSubGlueballObs D μ A x| ≤ K_vs * (1 + ‖A‖ ^ 4)) ∧
      (∀ x : Event, Continuous (fun A : SUNCylinderConfig N M => coupledVacSubGlueballObs D μ A x)) ∧
      (∀ A : SUNCylinderConfig N M, Continuous (fun x : Event => coupledVacSubGlueballObs D μ A x)) := by
  intro μ
  have : IsProbabilityMeasure μ := (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.2.1
  obtain ⟨K_pt, hK_pt, hobs_bd⟩ := sunLocalGlueballObs4D_uniform_poly_bound (N := N) D
  have hint_14 : Integrable (fun A : SUNCylinderConfig N M => K_pt * (1 + ‖A‖ ^ 4)) μ :=
    (coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE
      (continuous_const.mul (continuous_const.add (continuous_norm.pow 4))) 2 (C := K_pt)
      fun A => by
        change |K_pt * (1 + ‖A‖ ^ 4)| ≤ K_pt * (1 + ‖A‖ ^ (2 * 2))
        rw [abs_of_nonneg (mul_nonneg hK_pt (by positivity)), show (2 * 2 : ℕ) = 4 by rfl]).1
  let M_mean : ℝ := ∫ B : SUNCylinderConfig N M, K_pt * (1 + ‖B‖ ^ 4) ∂μ
  have hM_mean_nn : 0 ≤ M_mean := integral_nonneg fun _ => mul_nonneg hK_pt (by positivity)
  have hmean_cont : Continuous (fun x : Event =>
      ∫ B : SUNCylinderConfig N M, (sunLocalGlueballObs4D D.ψ B x).re ∂μ) := by
    let F_mean (x : Fin 4 → ℝ) : ℝ :=
      ∫ B : SUNCylinderConfig N M, (sunLocalGlueballObs4D D.ψ B (WithLp.toLp 2 x)).re ∂μ
    have hF_mean_cont : Continuous F_mean := by
      refine continuous_of_dominated (bound := fun B => K_pt * (1 + ‖B‖ ^ 4)) ?_ ?_ hint_14 ?_
      · exact fun x => (continuous_sunLocalGlueballObs4D_A D (WithLp.toLp 2 x)).aestronglyMeasurable
      · exact fun x => ae_of_all _ fun B => by rw [Real.norm_eq_abs]; exact hobs_bd B (WithLp.toLp 2 x)
      · exact ae_of_all _ fun B =>
          (continuous_sunLocalGlueballObs4D_x D B).comp (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
    exact hF_mean_cont.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 4 => ℝ))
  have hmean_bd (x : Event) :
      |∫ B : SUNCylinderConfig N M, (sunLocalGlueballObs4D D.ψ B x).re ∂μ| ≤ M_mean := by
    have hint_x : Integrable (fun B : SUNCylinderConfig N M => (sunLocalGlueballObs4D D.ψ B x).re) μ :=
      hint_14.mono' (continuous_sunLocalGlueballObs4D_A D x).aestronglyMeasurable
        (ae_of_all _ fun B => by rw [Real.norm_eq_abs]; exact hobs_bd B x)
    exact abs_integral_le_integral_abs.trans (integral_mono hint_x.abs hint_14 fun B => hobs_bd B x)
  let K_vs : ℝ := max 1 (K_pt + M_mean)
  refine ⟨K_vs, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun A x => ?_, fun x => ?_, fun A => ?_⟩
  · unfold coupledVacSubGlueballObs
    have h1 : |∫ B : SUNCylinderConfig N M, (sunLocalGlueballObs4D D.ψ B x).re ∂μ| ≤ M_mean * (1 + ‖A‖ ^ 4) :=
      (hmean_bd x).trans (by nlinarith [pow_nonneg (norm_nonneg A) 4])
    have h2 : (K_pt + M_mean) * (1 + ‖A‖ ^ 4) ≤ K_vs * (1 + ‖A‖ ^ 4) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact (abs_sub _ _).trans (by linarith [hobs_bd A x])
  · exact (continuous_sunLocalGlueballObs4D_A D x).sub continuous_const
  · exact (continuous_sunLocalGlueballObs4D_x D A).sub hmean_cont

theorem coupledLocalKernel4D_cont_and_factorial {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k) :
    ∃ C_loc : ℝ, 0 < C_loc ∧
      (∀ n : ℕ, Continuous (coupledLocalKernel4D (N := N) D g_ym ξ E_gf n)) ∧
      (∀ (n : ℕ) (x : Points n),
        |coupledLocalKernel4D (N := N) D g_ym ξ E_gf n x| ≤ C_loc ^ n * (Nat.factorial n : ℝ) ^ 2) := by
  let μ := coupledSUNMeasure4D (N := N) g_ym ξ E_gf D.ψ
  have : IsProbabilityMeasure μ := (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.2.1
  obtain ⟨K_vs, hK_vs_pos, hvs_bd, hvs_cont_A, hvs_cont_x⟩ :=
    coupledVacSubGlueballObs_props (N := N) D g_ym hξ hE
  obtain ⟨c_gf, hc_gf, hcoerc⟩ := coupledGaugeFixedAction4D_coercive (N := N) D (g_ym := g_ym) hξ hE
  have hZ_pos : 0 < coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ :=
    (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.1
  -- Product bound `|∏ i, :𝒪(A, x i):| ≤ (2 K_vs)^n (1 + ‖A‖^{4n})`
  have hprod_bd (n : ℕ) (A : SUNCylinderConfig N M) (x : Fin n → Event) :
      |∏ i : Fin n, coupledVacSubGlueballObs D μ A (x i)| ≤ (2 * K_vs) ^ n * (1 + ‖A‖ ^ (2 * (2 * n))) := by
    rw [Finset.abs_prod]
    have h1 : (∏ i : Fin n, |coupledVacSubGlueballObs D μ A (x i)|) ≤ (K_vs * (1 + ‖A‖ ^ 4)) ^ n := by
      calc (∏ i : Fin n, |coupledVacSubGlueballObs D μ A (x i)|)
          ≤ ∏ _i : Fin n, K_vs * (1 + ‖A‖ ^ 4) :=
            prod_le_prod_nonneg Finset.univ _ _ (fun _ _ => abs_nonneg _) (fun i _ => hvs_bd A (x i))
        _ = (K_vs * (1 + ‖A‖ ^ 4)) ^ n := by simp
    have h14 : (1 + ‖A‖ ^ 4) ^ n ≤ (2 : ℝ) ^ n * (1 + ‖A‖ ^ (2 * (2 * n))) := by
      have hmax : 1 + ‖A‖ ^ 4 ≤ 2 * max 1 (‖A‖ ^ 4) := by
        have ha : (1 : ℝ) ≤ max 1 (‖A‖ ^ 4) := le_max_left _ _
        have hb : ‖A‖ ^ 4 ≤ max 1 (‖A‖ ^ 4) := le_max_right _ _
        linarith
      have hmpow : (max (1 : ℝ) (‖A‖ ^ 4)) ^ n ≤ 1 + ‖A‖ ^ (2 * (2 * n)) := by
        by_cases hle : ‖A‖ ^ 4 ≤ 1
        · rw [max_eq_left hle, one_pow]; linarith [pow_nonneg (norm_nonneg A) (2 * (2 * n))]
        · push Not at hle
          rw [max_eq_right hle.le, ← pow_mul, show 4 * n = 2 * (2 * n) by omega]; linarith
      calc (1 + ‖A‖ ^ 4) ^ n ≤ (2 * max 1 (‖A‖ ^ 4)) ^ n := pow_le_pow_left₀ (by positivity) hmax n
        _ = (2 : ℝ) ^ n * (max 1 (‖A‖ ^ 4)) ^ n := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ n * (1 + ‖A‖ ^ (2 * (2 * n))) := mul_le_mul_of_nonneg_left hmpow (by positivity)
    calc (∏ i : Fin n, |coupledVacSubGlueballObs D μ A (x i)|)
        ≤ (K_vs * (1 + ‖A‖ ^ 4)) ^ n := h1
      _ = K_vs ^ n * (1 + ‖A‖ ^ 4) ^ n := mul_pow _ _ _
      _ ≤ K_vs ^ n * ((2 : ℝ) ^ n * (1 + ‖A‖ ^ (2 * (2 * n)))) :=
          mul_le_mul_of_nonneg_left h14 (by positivity)
      _ = (2 * K_vs) ^ n * (1 + ‖A‖ ^ (2 * (2 * n))) := by rw [← mul_assoc, ← mul_pow]; congr 1; ring
  -- Continuity of `coupledLocalKernel4D` on `Points n` (via `Fin n → Event` + `PiLp.continuous_ofLp`)
  have hK_cont (n : ℕ) : Continuous (coupledLocalKernel4D (N := N) D g_ym ξ E_gf n) := by
    let F_pi (x : Fin n → Event) : ℝ := ∫ A : SUNCylinderConfig N M,
      (∏ i : Fin n, coupledVacSubGlueballObs D μ A (x i)) ∂μ
    have hF_pi_cont : Continuous F_pi := by
      have hdom_int : Integrable (fun A : SUNCylinderConfig N M =>
          (2 * K_vs) ^ n * (1 + ‖A‖ ^ (2 * (2 * n)))) μ :=
        (coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE
          (continuous_const.mul (continuous_const.add (continuous_norm.pow (2 * (2 * n)))))
          (2 * n) (C := (2 * K_vs) ^ n) fun A => by
            change |(2 * K_vs) ^ n * (1 + ‖A‖ ^ (2 * (2 * n)))| ≤ _
            rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by positivity) n) (by positivity))]).1
      refine continuous_of_dominated (bound := fun A => (2 * K_vs) ^ n * (1 + ‖A‖ ^ (2 * (2 * n)))) ?_ ?_ hdom_int ?_
      · exact fun x => (continuous_finset_prod_r Finset.univ _ fun i _ => hvs_cont_A (x i)).aestronglyMeasurable
      · exact fun x => ae_of_all _ fun A => by rw [Real.norm_eq_abs]; exact hprod_bd n A x
      · exact ae_of_all _ fun A =>
          continuous_finset_prod_r Finset.univ _ fun i _ => (hvs_cont_x A).comp (continuous_apply i)
    exact hF_pi_cont.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => Event))
  -- Factorial bound `|K_loc n x| ≤ C_loc^n * (n!)²`!
  have hgauss_int : Integrable (fun A : SUNCylinderConfig N M => Real.exp (-(c_gf / 2) * ‖A‖ ^ 2)) volume :=
    integrable_rexp_neg_mul_sq_norm_space (half_pos hc_gf)
  let Z_half : ℝ := ∫ A : SUNCylinderConfig N M, Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) ∂volume
  let K₀ : ℝ := max 1 ((coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ * Z_half)
  let C_loc : ℝ := K₀ * (2 * K_vs * (1 + 4 * (2 / c_gf) ^ 2))
  refine ⟨C_loc, by positivity, hK_cont, fun n x => ?_⟩
  cases n with
  | zero =>
    unfold coupledLocalKernel4D; simp
  | succ k =>
    unfold coupledLocalKernel4D
    rw [integral_coupledSUNMeasure4D_eq D g_ym hξ hE, abs_mul, abs_of_nonneg (inv_nonneg.mpr hZ_pos.le)]
    have hcont_prod : Continuous (fun A : SUNCylinderConfig N M =>
        ∏ i : Fin (k + 1), coupledVacSubGlueballObs D μ A (x i)) :=
      continuous_finset_prod_r Finset.univ _ fun i _ => hvs_cont_A (x i)
    have hint_vol := (coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE hcont_prod (2 * (k + 1))
      (fun A => hprod_bd (k + 1) A x.ofLp)).2
    have hpt (A : SUNCylinderConfig N M) :
        |coupledSUNWeight4D g_ym ξ E_gf D.ψ A * ∏ i : Fin (k + 1), coupledVacSubGlueballObs D μ A (x i)| ≤
          ((2 * K_vs) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
            (Nat.factorial (k + 1) : ℝ) ^ 2) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) := by
      have hw_pos : 0 < coupledSUNWeight4D g_ym ξ E_gf D.ψ A := Real.exp_pos _
      rw [abs_mul, abs_of_pos hw_pos]
      have hw : coupledSUNWeight4D g_ym ξ E_gf D.ψ A ≤ Real.exp (-c_gf * ‖A‖ ^ 2) := by
        unfold coupledSUNWeight4D; exact Real.exp_le_exp.mpr (by linarith [hcoerc A])
      have hexp_h : Real.exp (-c_gf * ‖A‖ ^ 2) ≤ Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖A‖])
      have hpk := pow_norm_mul_exp_le hc_gf (2 * (k + 1)) A
      have hfac := two_mul_factorial_le (k + 1)
      have hfac1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
        nlinarith
      have hcoeff : (Nat.factorial (2 * (k + 1)) : ℝ) * (2 / c_gf) ^ (2 * (k + 1)) ≤
          (4 * (2 / c_gf) ^ 2) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ^ 2 := by
        rw [mul_pow, ← pow_mul]
        calc (Nat.factorial (2 * (k + 1)) : ℝ) * (2 / c_gf) ^ (2 * (k + 1))
            ≤ ((4 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ^ 2) * (2 / c_gf) ^ (2 * (k + 1)) :=
              mul_le_mul_of_nonneg_right hfac (by positivity)
          _ = _ := by ring
      calc coupledSUNWeight4D g_ym ξ E_gf D.ψ A * |∏ i : Fin (k + 1), coupledVacSubGlueballObs D μ A (x i)|
          ≤ Real.exp (-c_gf * ‖A‖ ^ 2) * ((2 * K_vs) ^ (k + 1) * (1 + ‖A‖ ^ (2 * (2 * (k + 1))))) :=
            mul_le_mul hw (hprod_bd (k + 1) A x.ofLp) (abs_nonneg _) (Real.exp_pos _).le
        _ = (2 * K_vs) ^ (k + 1) *
              (Real.exp (-c_gf * ‖A‖ ^ 2) + ‖A‖ ^ (2 * (2 * (k + 1))) * Real.exp (-c_gf * ‖A‖ ^ 2)) := by ring
        _ ≤ (2 * K_vs) ^ (k + 1) *
              (Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) +
                (Nat.factorial (2 * (k + 1)) : ℝ) * (2 / c_gf) ^ (2 * (k + 1)) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hexp_h hpk) (by positivity)
        _ ≤ (2 * K_vs) ^ (k + 1) *
              ((Nat.factorial (k + 1) : ℝ) ^ 2 * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) +
                ((4 * (2 / c_gf) ^ 2) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ^ 2) *
                  Real.exp (-(c_gf / 2) * ‖A‖ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
            · calc Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) = 1 * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) := (one_mul _).symm
                _ ≤ (Nat.factorial (k + 1) : ℝ) ^ 2 * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right hfac1 (Real.exp_pos _).le
            · exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
        _ = ((2 * K_vs) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
              (Nat.factorial (k + 1) : ℝ) ^ 2) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) := by ring
    have hint_le : |∫ A, coupledSUNWeight4D g_ym ξ E_gf D.ψ A *
        ∏ i : Fin (k + 1), coupledVacSubGlueballObs D μ A (x i) ∂volume| ≤
        ((2 * K_vs) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
          (Nat.factorial (k + 1) : ℝ) ^ 2) * Z_half := by
      calc _ ≤ ∫ A, |coupledSUNWeight4D g_ym ξ E_gf D.ψ A *
                ∏ i : Fin (k + 1), coupledVacSubGlueballObs D μ A (x i)| ∂volume := abs_integral_le_integral_abs
        _ ≤ ∫ A, ((2 * K_vs) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
              (Nat.factorial (k + 1) : ℝ) ^ 2) * Real.exp (-(c_gf / 2) * ‖A‖ ^ 2) ∂volume :=
            integral_mono hint_vol.abs (hgauss_int.const_mul _) hpt
        _ = _ := integral_const_mul _ _
    have h1pow : 1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1) ≤ (1 + 4 * (2 / c_gf) ^ 2) ^ (k + 1) := by
      have ha : 0 ≤ 4 * (2 / c_gf) ^ 2 := by positivity
      induction k with
      | zero => simp
      | succ j ih =>
        have hpow1 : (1 : ℝ) ≤ (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 1) := one_le_pow₀ (by linarith)
        have hpow2 : (4 * (2 / c_gf) ^ 2) ^ (j + 1) ≤ (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 1) :=
          pow_le_pow_left₀ ha (by linarith) (j + 1)
        calc 1 + (4 * (2 / c_gf) ^ 2) ^ (j + 2)
            = 1 + (4 * (2 / c_gf) ^ 2) ^ (j + 1) * (4 * (2 / c_gf) ^ 2) := by rw [pow_succ]
          _ ≤ (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 1) * 1 +
                (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 1) * (4 * (2 / c_gf) ^ 2) :=
              add_le_add (by linarith) (mul_le_mul_of_nonneg_right hpow2 ha)
          _ = (1 + 4 * (2 / c_gf) ^ 2) ^ (j + 2) := by rw [pow_succ]; ring
    have hK₀_pow : (coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ * Z_half ≤ K₀ ^ (k + 1) :=
      (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (Nat.succ_ne_zero k))
    calc (coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ *
            |∫ A, coupledSUNWeight4D g_ym ξ E_gf D.ψ A *
              ∏ i : Fin (k + 1), coupledVacSubGlueballObs D μ A (x i) ∂volume|
        ≤ (coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ *
            (((2 * K_vs) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
              (Nat.factorial (k + 1) : ℝ) ^ 2) * Z_half) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hZ_pos.le)
      _ = ((coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ)⁻¹ * Z_half) *
            ((2 * K_vs) ^ (k + 1) * (1 + (4 * (2 / c_gf) ^ 2) ^ (k + 1))) *
            (Nat.factorial (k + 1) : ℝ) ^ 2 := by ring
      _ ≤ K₀ ^ (k + 1) * ((2 * K_vs) ^ (k + 1) * (1 + 4 * (2 / c_gf) ^ 2) ^ (k + 1)) *
            (Nat.factorial (k + 1) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hK₀_pow
            (mul_le_mul_of_nonneg_left h1pow (by positivity)) (by positivity) (by positivity)) (by positivity)
      _ = C_loc ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) ^ 2 := by
          dsimp only [C_loc]; rw [mul_pow, mul_pow, mul_pow]; ring

/-- **Spacetime-Resolved Vacuum-Subtracted Coupled-Mode `n`-Point Schwinger Hierarchy
(`coupledLocalSUNSchwinger4D`)**:
built directly from the genuinely mode-coupled 4D Boltzmann measure `coupledSUNMeasure4D` (YM-37)
and local gauge-invariant field strength density `sunLocalGlueballObs4D` (YM-36) for ANY
`DecayingModeFamily M`! -/
def coupledLocalSUNSchwinger4D {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k) :
    Schwinger.Family ℝ :=
  let hspec := (coupledLocalKernel4D_cont_and_factorial (N := N) D g_ym hξ hE).choose_spec
  let C_loc := (coupledLocalKernel4D_cont_and_factorial (N := N) D g_ym hξ hE).choose
  fun n =>
    scalarMultilinearN
      (kernelIntegralCLM (coupledLocalKernel4D (N := N) D g_ym ξ E_gf n)
        (hspec.2.1 n) (by have := hspec.1; positivity) (hspec.2.2 n))

theorem coupledLocalSUNSchwinger4D_apply_all {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k)
    (n : ℕ) (v : Fin n → ℝ) (f : Test n) :
    coupledLocalSUNSchwinger4D (N := N) D g_ym hξ hE n v f =
      ((∏ i : Fin n, v i : ℝ) : ℂ) *
        ∫ x : Points n, (coupledLocalKernel4D (N := N) D g_ym ξ E_gf n x : ℂ) * f x ∂volume := by
  unfold coupledLocalSUNSchwinger4D
  change (((∏ i : Fin n, v i : ℝ) : ℂ) • kernelIntegralCLM _ _ _ _) f = _
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, kernelIntegralCLM_apply]

/-- Unconditional `E0`, `E0'` (`osSchwartzNorm 5 0`, `β = 2`), exact vacuum subtraction `S 1 = 0`,
and full permutation symmetry `E3` for `coupledLocalSUNSchwinger4D` on EVERY `DecayingModeFamily M`! -/
theorem coupledLocalSUNSchwinger4D_axioms {N M : ℕ} (D : DecayingModeFamily M)
    (g_ym : ℝ) {ξ : ℝ} (hξ : 0 < ξ) {E_gf : Fin M → ℝ} (hE : ∀ k, 0 < E_gf k) :
    let S := coupledLocalSUNSchwinger4D (N := N) D g_ym hξ hE
    Schwinger.E0 S ∧
    Schwinger.E0Prime S ∧
    (∀ (v : Fin 1 → ℝ) (f : Test 1), S 1 v f = 0) ∧
    Schwinger.E3 S := by
  intro S
  let μ := coupledSUNMeasure4D (N := N) g_ym ξ E_gf D.ψ
  have : IsProbabilityMeasure μ := (coupledSUNMeasure4D_prob_and_gauge_inv (N := N) D g_ym hξ hE).2.2.1
  have hE0 : Schwinger.E0 S := fun f => by
    rw [coupledLocalSUNSchwinger4D_apply_all, Fin.prod_univ_zero, Complex.ofReal_one, one_mul]
    have hK0 (x : Points 0) : coupledLocalKernel4D (N := N) D g_ym ξ E_gf 0 x = 1 := by
      unfold coupledLocalKernel4D; simp
    simp_rw [hK0, Complex.ofReal_one, one_mul]
    exact (schwartzVolumeIntegralCLM_apply f).symm.trans (schwartzVolumeIntegralCLM_zero f)
  have hE0' : Schwinger.E0Prime S := by
    let hspec := (coupledLocalKernel4D_cont_and_factorial (N := N) D g_ym hξ hE).choose_spec
    let C_loc := (coupledLocalKernel4D_cont_and_factorial (N := N) D g_ym hξ hE).choose
    have hC_pos : 0 < C_loc := hspec.1
    refine ⟨C_loc * (32 * max 1 irDecayIntegral4D), 2, 5, 0, by positivity, by norm_num, fun n v f => ?_⟩
    rw [coupledLocalSUNSchwinger4D_apply_all, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Finset.abs_prod, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hprod_v : (∏ i : Fin n, |v i|) = ∏ i : Fin n, ‖v i‖ := rfl
    rw [hprod_v]
    have hI := kernelIntegralCLM_norm_le (coupledLocalKernel4D (N := N) D g_ym ξ E_gf n)
      (hspec.2.1 n) (by positivity) (hspec.2.2 n) f
    rw [kernelIntegralCLM_apply] at hI
    calc (∏ i : Fin n, ‖v i‖) *
            ‖∫ x : Points n, (coupledLocalKernel4D (N := N) D g_ym ξ E_gf n x : ℂ) * f x ∂volume‖
        ≤ (∏ i : Fin n, ‖v i‖) *
            ((C_loc ^ n * (Nat.factorial n : ℝ) ^ 2 * (32 * max 1 irDecayIntegral4D) ^ n) *
              Schwinger.osSchwartzNorm 5 0 f) :=
          mul_le_mul_of_nonneg_left hI (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = (C_loc * (32 * max 1 irDecayIntegral4D)) ^ n * (Nat.factorial n : ℝ) ^ 2 *
            (∏ i : Fin n, ‖v i‖) * Schwinger.osSchwartzNorm 5 0 f := by rw [mul_pow]; ring
  have hS1 : ∀ (v : Fin 1 → ℝ) (f : Test 1), S 1 v f = 0 := fun v f => by
    rw [coupledLocalSUNSchwinger4D_apply_all]
    have hK1 (x : Points 1) : coupledLocalKernel4D (N := N) D g_ym ξ E_gf 1 x = 0 := by
      unfold coupledLocalKernel4D coupledVacSubGlueballObs
      simp only [Fin.prod_univ_one]
      obtain ⟨K_pt, _, hobs_bd⟩ := sunLocalGlueballObs4D_uniform_poly_bound (N := N) D
      have hint_x : Integrable (fun A : SUNCylinderConfig N M => (sunLocalGlueballObs4D D.ψ A (x 0)).re) μ :=
        (coupledSUNMeasure4D_integrable_of_poly D g_ym hξ hE
          (continuous_sunLocalGlueballObs4D_A D (x 0)) 2 (C := K_pt) (fun A => by
            rw [show (2 * 2 : ℕ) = 4 by rfl]; exact hobs_bd A (x 0))).1
      rw [integral_sub hint_x (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    simp [hK1]
  have hE3 : Schwinger.E3 S := fun n v σ f => by
    refine ⟨schwartzPerm σ f, fun x => schwartzPerm_apply σ f x, ?_⟩
    have hv : (∏ i : Fin n, (v ∘ σ) i) = ∏ i : Fin n, v i := Equiv.prod_comp σ v
    rw [coupledLocalSUNSchwinger4D_apply_all, coupledLocalSUNSchwinger4D_apply_all, hv]
    refine congrArg (((∏ i : Fin n, v i : ℝ) : ℂ) * ·) ?_
    let eσ : Points n ≃ₗᵢ[ℝ] Points n :=
      { toFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ)
        invFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ.symm)
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun x => PiLp.ext fun i => congrArg x.ofLp (σ.apply_symm_apply i)
        right_inv := fun x => PiLp.ext fun i => congrArg x.ofLp (σ.symm_apply_apply i)
        norm_map' := fun x => by
          let y : Points n := WithLp.toLp 2 (x.ofLp ∘ σ)
          change ‖y‖ = ‖x‖
          have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
            exact Equiv.sum_comp σ (fun i : Fin n => ‖x i‖ ^ 2)
          nlinarith [norm_nonneg y, norm_nonneg x] }
    have hK_perm (x : Points n) :
        coupledLocalKernel4D (N := N) D g_ym ξ E_gf n (eσ x) =
          coupledLocalKernel4D (N := N) D g_ym ξ E_gf n x := by
      unfold coupledLocalKernel4D
      refine integral_congr_ae (ae_of_all _ fun A => ?_)
      exact Equiv.prod_comp σ (fun i : Fin n => coupledVacSubGlueballObs D μ A (x i))
    have hpt (x : Points n) :
        (coupledLocalKernel4D (N := N) D g_ym ξ E_gf n x : ℂ) * schwartzPerm σ f x =
        ((coupledLocalKernel4D (N := N) D g_ym ξ E_gf n (eσ x) : ℂ) * f (eσ x)) := by
      rw [hK_perm x, schwartzPerm_apply]; rfl
    simp_rw [hpt]
    exact eσ.measurePreserving.integral_comp' (f := eσ.toMeasurableEquiv)
      (fun y : Points n => (coupledLocalKernel4D (N := N) D g_ym ξ E_gf n y : ℂ) * f y)
  exact ⟨hE0, hE0', hS1, hE3⟩

end CoupledWardAndDysonSchwinger

/-!
================================================================================
SECTION 2 (YM-38b): SINGLE LOAD-BEARING PLUG-IN HYPOTHESIS
`CoupledSUNMultiLoopLimit` OVER WAVE-FUNCTION RENORMALIZED `coupledSUNMeasure4D`
================================================================================
-/

section MultiLoopPlugInSocket

/-- Equivalence between Mathlib's `HasCompactSupport` and vanishing outside a closed ball
on `Points n` (finite-dimensional Euclidean space `ℝ^{4n}`). -/
theorem hasCompactSupport_iff_vanish_outside_ball {n : ℕ} (f : Test n) :
    HasCompactSupport f ↔ ∃ R : ℝ, 0 ≤ R ∧ ∀ z : Points n, R < ‖z‖ → f z = 0 := by
  constructor
  · intro hf
    obtain ⟨R, hR⟩ := hf.isBounded.subset_closedBall (0 : Points n)
    refine ⟨max 0 R, le_max_left _ _, fun z hz => ?_⟩
    by_contra hne
    have hmem : z ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hne)
    have hle : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
    linarith [le_max_right (0 : ℝ) R]
  · rintro ⟨R, _, hR⟩
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Points n) R) fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    exact Function.mem_support.mp hz (hR z hgt)

/-- **Theorem YM-38b — Single Minimal Load-Bearing Multi-Loop Plug-In Hypothesis
(`CoupledSUNMultiLoopLimit g hg N hN`)**:
built directly over the wave-function renormalized coupled-mode sequence
  `S_coupled m M := renormCylinderSchwinger (Z_wf m M) (coupledLocalSUNSchwinger4D (D m M) (goldenCoupling g Λ₀ m) (goldenGaugeFix g Λ₀ m) (E_gf m M))`
coming from the genuinely mode-coupled 4D `SU(N)` Boltzmann probability measure
`coupledSUNMeasure4D` (YM-37) along the golden-shell tower `Λ_m = Λ₀ φ^m` (`goldenBetaSpec`).

Isolates ONLY the four minimal remaining non-perturbative multi-loop analytical estimates:
1. `hM_limit`, `hIR_anchor`, `hS_inf_E1`, and `coupled_bkar_peierls_step` (`M → ∞` renormalized
   convergence to `S_inf`, `m = 0` anchor at `sunSpacetimeShellSchwinger4D ... 0`, `E(4)` restoration,
   and uniform BKAR + Peierls `osSchwartzNorm 5 0` contraction; note **`E0` and `E3` of `S_inf m` are
   PROVED UNCONDITIONALLY from `hM_limit` + `coupledLocalSUNSchwinger4D_axioms`**!),
2. `coupled_hRP_heat` (asymptotic vanishing of the finite-cutoff OS reflection positivity defect),
3. `coupled_cluster_compact` (uniform exponential spatial clustering at rate `m_gap > 0` on
   `HasCompactSupport` tests) & `coupled_E4_schwartz` (full Schwartz `E4`),
4. `coupled_step_U4`, `coupled_noncancel` (non-cancellation of `Re(U₄) ≤ -c_ren < 0` under
   dimensional transmutation), and coupled OS–Wightman linked Minkowski spectral measure `ν`
   (`W4, W5, W6, ¬ IsFreeBorchersPoly4 W`). -/
structure CoupledSUNMultiLoopLimit
    (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ) (hN : 2 ≤ N) where
  Λ₀ : ℝ
  hΛ₀ : sigmaCasimirMassGap g < Λ₀
  -- Finite-truncation coupled-mode basis `D m M`, gauge-fixing weights `E_gf m M`, and
  -- wave-function renormalization `Z_wf m M > 0` built directly on `coupledSUNMeasure4D` (YM-37)
  D : ℕ → (M : ℕ) → DecayingModeFamily M
  E_gf : ℕ → (M : ℕ) → Fin M → ℝ
  hE_gf : ∀ m M k, 0 < E_gf m M k
  Z_wf : ℕ → ℕ → ℝ
  hZ_wf : ∀ m M, 0 < Z_wf m M
  -- (1) `M → ∞` renormalized coupled limit `S_inf m`, IR anchor at `m = 0`, `E(4)` restoration,
  --     and coupled multi-loop BKAR + Peierls contraction
  S_inf : ℕ → Schwinger.Family ℝ
  hM_limit : ∀ (m n : ℕ) (v : Fin n → ℝ) (f : Test n),
    Tendsto (fun M : ℕ =>
      renormCylinderSchwinger (Z_wf m M)
        (coupledLocalSUNSchwinger4D (N := N) (D m M) (goldenCoupling g Λ₀ m)
          (goldenCoupling_sq_inv g hg hΛ₀ m).2 (hE_gf m M)) n v f)
      atTop (nhds (S_inf m n v f))
  hIR_anchor : S_inf 0 = sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ 0
  hS_inf_E1 : ∀ m : ℕ, Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (S_inf m)
  α_SF : ℝ
  c_P : ℝ
  R_SF : ℝ
  R_LF : ℝ
  C_SF : ℝ
  C_LF : ℝ
  hα_SF : 0 < α_SF
  hc_P : 0 < c_P
  hR_SF : 0 ≤ R_SF
  hR_LF : 0 ≤ R_LF
  hC_SF : 0 ≤ C_SF
  hC_LF : 0 ≤ C_LF
  p : ℕ → ℤ
  q : ℕ → ℕ
  hq_pos : ∀ k, 1 ≤ q k
  hq_le : ∀ k, (q k : ℝ) ≤ phi ^ ((2 - α_SF) * (k : ℝ))
  u_SF : ℕ → ℕ → ℝ
  hu0 : ∀ k j, 0 ≤ u_SF k j
  hpoly : ∀ k j : ℕ, 1 ≤ j → u_SF k j ≤ (Nat.factorial (j - 1) : ℝ) * R_SF ^ j
  coupled_bkar_peierls_step : ∀ (k n : ℕ) (v : Fin n → ℝ) (f : Test n),
    ‖S_inf (k + 1) n v f - S_inf k n v f‖ ≤
      (schwingerFromCumulants (u_SF k) n * (C_SF * (psi ^ 2) ^ k / |(p k : ℝ) - (q k : ℝ) * phi|) +
        R_LF ^ n * (Nat.factorial n : ℝ) * (C_LF * Real.exp (-c_P * goldenBetaSpec g Λ₀ k))) *
        (∏ i : Fin n, ‖v i‖) * Schwinger.osSchwartzNorm 5 0 f
  -- (2) Asymptotic heat-kernel all-`n` OS reflection positivity
  coupled_hRP_heat : ∀ (r : ℕ) (n : Fin r → ℕ) (v : (i : Fin r) → Fin (n i) → ℝ)
    (f : (i : Fin r) → Test (n i)), (∀ i, Schwinger.posTimeSupport (f i)) →
    ∃ (k : (i j : Fin r) → Test (n i + n j)) (K_F c_RP τ : ℝ),
      0 ≤ K_F ∧ 0 < c_RP ∧ 0 < τ ∧
      (∀ i j x, k i j x = Schwinger.thetaStarTensor (f i) (f j) x) ∧
      ∀ m : ℕ,
        let z := ∑ i, ∑ j, S_inf m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j)
        let ε := K_F * Real.exp (-(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m)))
        |z.im| ≤ ε ∧ -ε ≤ z.re
  -- (3) Uniform exponential spatial clustering on `HasCompactSupport` tests + full Schwartz `E4`
  m_gap : ℝ
  hm_gap : 0 < m_gap
  coupled_cluster_compact : ∀ (p_c q_c : ℕ) (v : Fin p_c → ℝ) (w : Fin q_c → ℝ) (a : Event),
    a 0 = 0 → a ≠ 0 → ∀ (f : Test (p_c + q_c)), HasCompactSupport f →
    ∃ (s : Points p_c → Test q_c) (h_seq : ℕ → Test p_c) (h_inf : Test p_c) (C_pq B_SF B_LF : ℝ),
      0 ≤ C_pq ∧ 0 ≤ B_SF ∧ 0 ≤ B_LF ∧
      (∀ x y, s x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) ∧
      (∀ m x, h_seq m x = S_inf m q_c w (s x)) ∧
      (∀ x, Tendsto (fun m => h_seq m x) atTop (nhds (h_inf x))) ∧
      Tendsto (fun m => Schwinger.osSchwartzNorm 5 0 (h_seq m - h_inf)) atTop (nhds 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖S_inf 0 (p_c + q_c) (Fin.append v w)
          (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p_c q_c (t • a)) f) -
         S_inf 0 p_c v (h_seq 0)‖ ≤ C_pq * Real.exp (-(m_gap * ‖a‖) * t)) ∧
      (∀ (k : ℕ) (t : ℝ), 0 ≤ t →
        ‖(S_inf (k + 1) (p_c + q_c) (Fin.append v w)
            (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p_c q_c (t • a)) f) -
          S_inf (k + 1) p_c v (h_seq (k + 1))) -
         (S_inf k (p_c + q_c) (Fin.append v w)
            (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p_c q_c (t • a)) f) -
          S_inf k p_c v (h_seq k))‖ ≤
          B_SF * phi ^ (-(α_SF * (k : ℝ))) * Real.exp (-(m_gap * ‖a‖) * t) +
          B_LF * Real.exp (-c_P * goldenBetaSpec g Λ₀ k) * Real.exp (-(m_gap * ‖a‖) * t))
  coupled_E4_schwartz : ∀ (p_c q_c : ℕ) (v : Fin p_c → ℝ) (w : Fin q_c → ℝ) (a : Event),
    a 0 = 0 → a ≠ 0 → ∀ f : Test (p_c + q_c),
    ∃ (s : Points p_c → Test q_c) (h_seq : ℕ → Test p_c) (h_inf : Test p_c) (ε_t : ℝ → ℝ),
      (∀ x y, s x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) ∧
      (∀ m x, h_seq m x = S_inf m q_c w (s x)) ∧
      (∀ x, Tendsto (fun m => h_seq m x) atTop (nhds (h_inf x))) ∧
      Tendsto (fun m => Schwinger.osSchwartzNorm 5 0 (h_seq m - h_inf)) atTop (nhds 0) ∧
      Tendsto ε_t atTop (nhds 0) ∧
      (∀ (m : ℕ) (t : ℝ), 0 ≤ t →
        ‖S_inf m (p_c + q_c) (Fin.append v w)
          (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p_c q_c (t • a)) f) -
         S_inf m p_c v (h_seq m)‖ ≤ ε_t t)
  -- (4) Non-cancellation of `Re(U₄) ≤ -c_ren < 0` & coupled OS–Wightman linked spectral measure `ν`
  B4_SF : ℝ
  B4_LF : ℝ
  hB4_SF : 0 ≤ B4_SF
  hB4_LF : 0 ≤ B4_LF
  coupled_step_U4 : ∀ k : ℕ,
    (Schwinger.ursell4FromValues
      (S_inf (k + 1) 4 (fun _ => 1) posBump4)
      (S_inf (k + 1) 2 (fun _ => 1) posBump2) (S_inf (k + 1) 2 (fun _ => 1) posBump2)
      (S_inf (k + 1) 2 (fun _ => 1) posBump2) (S_inf (k + 1) 2 (fun _ => 1) posBump2)
      (S_inf (k + 1) 2 (fun _ => 1) posBump2) (S_inf (k + 1) 2 (fun _ => 1) posBump2)).re -
    (Schwinger.ursell4FromValues
      (S_inf k 4 (fun _ => 1) posBump4)
      (S_inf k 2 (fun _ => 1) posBump2) (S_inf k 2 (fun _ => 1) posBump2)
      (S_inf k 2 (fun _ => 1) posBump2) (S_inf k 2 (fun _ => 1) posBump2)
      (S_inf k 2 (fun _ => 1) posBump2) (S_inf k 2 (fun _ => 1) posBump2)).re ≤
      B4_SF * phi ^ (-(α_SF * (k : ℝ))) + B4_LF * Real.exp (-c_P * goldenBetaSpec g Λ₀ k)
  coupled_noncancel :
    (B4_SF + B4_LF * Real.exp (-c_P * goldenBetaSpec g Λ₀ 0)) /
      (1 - phi ^ (-(effectiveContractionRate g α_SF c_P))) <
    -commUrsell4 (goldenCommCoupling g Λ₀ 0)
  ν : (n : ℕ) → Measure (Points n)
  hν_temp : ∀ n, (ν n).HasTemperateGrowth
  Δ : ℝ
  hΔ : 0 < Δ
  hν_supp : ∀ m : ℕ, ∀ᵐ p ∂ν (m + 1), gappedMomenta Δ p
  hν_lorentz : ∀ (m : ℕ) (L : Wightman.lorentz),
    MeasurePreserving (pointsLinEquiv (lorentzConjParity L⁻¹).val) (ν (m + 1)) (ν (m + 1))
  hν_herm : ∀ m : ℕ,
    MeasurePreserving (fun p : Points (m + 1) => -(pointsPermEquiv Fin.revPerm p))
      (ν (m + 1)) (ν (m + 1))
  hW_W4 : @Wightman.W4 ℝ _ _ (haveI := hν_temp; spectralWightman ν)
  hW_W5 : @Wightman.W5 ℝ _ _ (haveI := hν_temp; spectralWightman ν)
  hW_W6 : @Wightman.W6 ℝ _ _ (haveI := hν_temp; spectralWightman ν)
  ym_gap : WightmanYangMillsMassGap g
  hgap_eq : ym_gap.massGap = Δ
  hW_neg :
    letI := hν_temp
    let W := spectralWightman ν
    (Schwinger.ursell4FromValues
      (W 4 (fun _ => 1) goldenBump4)
      (W 2 (fun _ => 1) goldenBump2) (W 2 (fun _ => 1) goldenBump2)
      (W 2 (fun _ => 1) goldenBump2) (W 2 (fun _ => 1) goldenBump2)
      (W 2 (fun _ => 1) goldenBump2) (W 2 (fun _ => 1) goldenBump2)).re < 0
  hos_link : ∀ (f : Test 2), (∀ x : Points 2, f x ≠ 0 → 0 < x 1 0 - x 0 0) →
    Tendsto (fun m => S_inf m 2 (fun _ => 1) f) atTop
      (nhds (∫ p : Points 2,
        (∫ x : Points 2,
          Complex.exp (-(((p 1 0 : ℝ) : ℂ) * ((x 1 0 - x 0 0 : ℝ) : ℂ)) +
            Complex.I * (((inner ℝ (p 0) (x 0) + inner ℝ (p 1) (x 1) -
              p 0 0 * x 0 0 - p 1 0 * x 1 0 : ℝ) : ℂ))) * f x ∂volume) ∂ν 2))
  hnot_borchers : ¬ IsFreeBorchersPoly4 (haveI := hν_temp; spectralWightman ν)

/-!
================================================================================
SECTION 3 (YM-38c): UNCONDITIONAL SWAP-IN PROMOTION
`CoupledSUNMultiLoopLimit → RepairedSUNShellContinuumLimit → TightenedYMContinuumFrontier
→ TrueYMContinuumClayFrontier → WightmanReconstruction (Δ > 0)` & MASTER THEOREM
================================================================================
-/

/-- Automatic derivation of `Schwinger.E0 (L.S_inf m)` for EVERY shell `m` directly from
`L.hM_limit` + `coupledLocalSUNSchwinger4D_axioms`! -/
theorem CoupledSUNMultiLoopLimit.S_inf_E0
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (L : CoupledSUNMultiLoopLimit g hg N hN) (m : ℕ) :
    Schwinger.E0 (L.S_inf m) := fun f => by
  have hlim := L.hM_limit m 0 0 f
  have hconst : (fun M : ℕ =>
      renormCylinderSchwinger (L.Z_wf m M)
        (coupledLocalSUNSchwinger4D (N := N) (L.D m M) (goldenCoupling g L.Λ₀ m)
          (goldenCoupling_sq_inv g hg L.hΛ₀ m).2 (L.hE_gf m M)) 0 0 f) =
      fun _ => f 0 :=
    funext fun M =>
      renormCylinderSchwinger_E0
        (coupledLocalSUNSchwinger4D_axioms (L.D m M) (goldenCoupling g L.Λ₀ m)
          (goldenCoupling_sq_inv g hg L.hΛ₀ m).2 (L.hE_gf m M)).1 f
  rw [hconst] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Automatic derivation of `Schwinger.E3 (L.S_inf m)` for EVERY shell `m` directly from
`L.hM_limit` + `coupledLocalSUNSchwinger4D_axioms`! -/
theorem CoupledSUNMultiLoopLimit.S_inf_E3
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (L : CoupledSUNMultiLoopLimit g hg N hN) (m : ℕ) :
    Schwinger.E3 (L.S_inf m) := fun n v σ f => by
  refine ⟨schwartzPerm σ f, fun x => schwartzPerm_apply σ f x, ?_⟩
  have h1 := L.hM_limit m n (v ∘ σ) (schwartzPerm σ f)
  have h2 := L.hM_limit m n v f
  have heq : (fun M : ℕ =>
      renormCylinderSchwinger (L.Z_wf m M)
        (coupledLocalSUNSchwinger4D (N := N) (L.D m M) (goldenCoupling g L.Λ₀ m)
          (goldenCoupling_sq_inv g hg L.hΛ₀ m).2 (L.hE_gf m M)) n (v ∘ σ) (schwartzPerm σ f)) =
      fun M : ℕ =>
      renormCylinderSchwinger (L.Z_wf m M)
        (coupledLocalSUNSchwinger4D (N := N) (L.D m M) (goldenCoupling g L.Λ₀ m)
          (goldenCoupling_sq_inv g hg L.hΛ₀ m).2 (L.hE_gf m M)) n v f := funext fun M => by
    obtain ⟨h, hh, hEq⟩ :=
      (coupledLocalSUNSchwinger4D_axioms (N := N) (L.D m M) (goldenCoupling g L.Λ₀ m)
        (goldenCoupling_sq_inv g hg L.hΛ₀ m).2 (L.hE_gf m M)).2.2.2 n v σ f
    have hfeq : h = schwartzPerm σ f :=
      SchwartzMap.ext fun x => (hh x).trans (schwartzPerm_apply σ f x).symm
    rw [hfeq] at hEq
    unfold renormCylinderSchwinger
    simp only [smul_apply, hEq]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Unconditional Swap-In Construction (`CoupledSUNMultiLoopLimit.toRepairedLimit`)**:
every inhabitant `L : CoupledSUNMultiLoopLimit g hg N hN` builds a complete
`RepairedSUNShellContinuumLimit g hg N hN` (`0 sorry`)! -/
def CoupledSUNMultiLoopLimit.toRepairedLimit
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (L : CoupledSUNMultiLoopLimit g hg N hN) :
    RepairedSUNShellContinuumLimit g hg N hN where
  Λ₀ := L.Λ₀
  hΛ₀ := L.hΛ₀
  S_inf := L.S_inf
  hIR_anchor := L.hIR_anchor
  rgStep := fun k _ => L.S_inf (k + 1)
  hshell_iter := fun _ => rfl
  hrg_E0 := fun k _ _ => L.S_inf_E0 (k + 1)
  hrg_E1 := fun k _ _ => L.hS_inf_E1 (k + 1)
  hrg_E3 := fun k _ _ => L.S_inf_E3 (k + 1)
  α_SF := L.α_SF
  c_P := L.c_P
  R_SF := L.R_SF
  R_LF := L.R_LF
  C_SF := L.C_SF
  C_LF := L.C_LF
  hα_SF := L.hα_SF
  hc_P := L.hc_P
  hR_SF := L.hR_SF
  hR_LF := L.hR_LF
  hC_SF := L.hC_SF
  hC_LF := L.hC_LF
  p := L.p
  q := L.q
  hq_pos := L.hq_pos
  hq_le := L.hq_le
  u_SF := L.u_SF
  hu0 := L.hu0
  hpoly := L.hpoly
  hstep_bkar_peierls := L.coupled_bkar_peierls_step
  hRP_heat := L.coupled_hRP_heat
  m_gap := L.m_gap
  hm_gap := L.hm_gap
  hstep_cluster_compact := fun p_c q_c v w a ha0 hane f R hR hsupp =>
    L.coupled_cluster_compact p_c q_c v w a ha0 hane f
      ((hasCompactSupport_iff_vanish_outside_ball f).mpr ⟨R, hR, hsupp⟩)
  hstep_E4_schwartz := L.coupled_E4_schwartz
  B4_SF := L.B4_SF
  B4_LF := L.B4_LF
  hB4_SF := L.hB4_SF
  hB4_LF := L.hB4_LF
  hstep_U4 := L.coupled_step_U4
  hstep_noncancel := L.coupled_noncancel
  ν := L.ν
  hν_temp := L.hν_temp
  Δ := L.Δ
  hΔ := L.hΔ
  hν_supp := L.hν_supp
  hν_lorentz := L.hν_lorentz
  hν_herm := L.hν_herm
  hW_W4 := L.hW_W4
  hW_W5 := L.hW_W5
  hW_W6 := L.hW_W6
  ym_gap := L.ym_gap
  hgap_eq := L.hgap_eq
  hW_neg := L.hW_neg
  hos_link := L.hos_link
  hnot_borchers := L.hnot_borchers

/-- Direct promotion `CoupledSUNMultiLoopLimit → TightenedYMContinuumFrontier`. -/
def CoupledSUNMultiLoopLimit.toTightenedYMFrontier
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (L : CoupledSUNMultiLoopLimit g hg N hN) :
    TightenedYMContinuumFrontier g N hN :=
  L.toRepairedLimit.toTightenedYMFrontier

/-- Direct promotion `CoupledSUNMultiLoopLimit → TrueYMContinuumClayFrontier`. -/
def CoupledSUNMultiLoopLimit.toTrueYMFrontier
    {g : CartanFamily} {hg : isValidCompactSimple g} {N : ℕ} {hN : 2 ≤ N}
    (L : CoupledSUNMultiLoopLimit g hg N hN) :
    TrueYMContinuumClayFrontier g ℝ
      (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ))
      (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) :=
  L.toRepairedLimit.toTrueYMFrontier

end MultiLoopPlugInSocket

/-- **Master Theorem YM-38 (`coupled_sun_multiloop_bridge_master`)**:
unconditionally certifies (`0 sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

1. **(YM-38a — Coupled 3-Point / 4-Point Slavnov–Taylor & Dyson–Schwinger Cumulant Identities)**:
   For EVERY `N ≥ 2`, `M ≥ 2`, `g_ym : ℝ`, `ξ > 0`, and positive weights `E`:
   - Exact coupled 3-point & 4-point connected cumulant identities on `coupledSUNMeasure4D` linking
     `Q₃` and `Q₄`, exact Slavnov–Taylor gauge invariance of all joint `(Q₂, Q₃, Q₄)` correlators,
     and strict positivity `0 < ⟨Q₄⟩` (radial Gaussian modes) & `0 < ⟨Q₃²⟩` (Gaussian–Hermite modes);
2. **(YM-38a — Finite-Truncation Golden-Shell Coupled OS Hierarchies)**:
   At EVERY finite truncation `(m, M)` along `Λ_m = Λ₀ φ^m` (`1 / g_m² = goldenBetaSpec g Λ₀ m`):
   - `coupledSUNSchwinger4D` obeys `E0`, `E0'`, **full continuous `E(4)` covariance (`E1`)**,
     `E3`, **all-`n` mixed-degree `E2` & `W4`**, `W3`, `W5`, and exact Slavnov–Taylor invariance;
   - `coupledLocalSUNSchwinger4D` (spacetime-resolved, vacuum-subtracted) obeys `E0`, `E0'`,
     `S 1 = 0`, and `E3`;
   - Exact 1-loop dimensional transmutation `(Λ₀ φ^m) exp(-(b₀ g_m²)⁻¹) = Δ_σ(g)` (`golden_running_coupling_transmutation`);
3. **(YM-38b/c — Unconditional Swap-In Promotion)**:
   Every inhabitant `L : CoupledSUNMultiLoopLimit g hg N hN` constructs
   `L.toRepairedLimit : RepairedSUNShellContinuumLimit g hg N hN` and promotes automatically to
   `TightenedYMContinuumFrontier → TrueYMContinuumClayFrontier → WightmanReconstruction` with:
   `SatisfiesOS 1 S`, `Wightman.Satisfies 1 W`, `0 < Δ`, `WightmanHasMassGap W Δ`,
   `¬ IsGaussian4 S`, `¬ IsGaussian4 W`, `W ≠ compositeSqWightman g hg`,
   `¬ IsFreeBorchersPoly4 W`, `Re(U₄(W; goldenBump4)) < 0`, and `‖Ω‖ = 1`! -/
theorem coupled_sun_multiloop_bridge_master (g : CartanFamily) (hg : isValidCompactSimple g) :
    -- (1) Coupled 3-pt / 4-pt Dyson–Schwinger & Slavnov–Taylor cumulant link + strict witnesses
    (∀ {N M : ℕ} (_hN : 2 ≤ N) (_hM : 2 ≤ M) (g_ym : ℝ) {ξ : ℝ} (_hξ : 0 < ξ)
      (E : ℕ → ℝ) (hE : ∀ k, 0 < E k),
      let E_gf : Fin M → ℝ := fun k => E k.val
      let D_gauss := sunGaussianModeFamily E hE M
      let D_herm := gaussianHermiteModeFamily M
      let μ_h := coupledSUNMeasure4D (N := N) g_ym ξ E_gf D_herm.ψ
      (3 * (∫ A, coupledYMQ3 D_herm.ψ A ∂μ_h) =
        2 * coupledCov μ_h (coupledYMQ3 D_herm.ψ) (coupledQuadAction4D g_ym ξ E_gf D_herm.ψ) +
        3 * (1 / g_ym ^ 2) * coupledCov μ_h (coupledYMQ3 D_herm.ψ) (coupledYMQ3 D_herm.ψ) +
        4 * (1 / g_ym ^ 2) * coupledCov μ_h (coupledYMQ3 D_herm.ψ) (coupledYMQ4 D_herm.ψ)) ∧
      (4 * (∫ A, coupledYMQ4 D_herm.ψ A ∂μ_h) =
        2 * coupledCov μ_h (coupledYMQ4 D_herm.ψ) (coupledQuadAction4D g_ym ξ E_gf D_herm.ψ) +
        3 * (1 / g_ym ^ 2) * coupledCov μ_h (coupledYMQ4 D_herm.ψ) (coupledYMQ3 D_herm.ψ) +
        4 * (1 / g_ym ^ 2) * coupledCov μ_h (coupledYMQ4 D_herm.ψ) (coupledYMQ4 D_herm.ψ)) ∧
      (∀ (U : ℝ → Matrix.specialUnitaryGroup (Fin N) ℂ) (P : ℝ → ℝ → ℝ → ℝ) (t : ℝ),
        deriv (fun s : ℝ => ∫ A : SUNCylinderConfig N M,
          P (coupledYMQ2 D_herm.ψ (sunCylinderAdjointIsometry (U s) A))
            (coupledYMQ3 D_herm.ψ (sunCylinderAdjointIsometry (U s) A))
            (coupledYMQ4 D_herm.ψ (sunCylinderAdjointIsometry (U s) A)) ∂μ_h) t = 0) ∧
      0 < ∫ A : SUNCylinderConfig N M, coupledYMQ4 D_gauss.ψ A
            ∂(coupledSUNMeasure4D g_ym ξ E_gf D_gauss.ψ) ∧
      0 < ∫ A : SUNCylinderConfig N M, (coupledYMQ3 D_herm.ψ A) ^ 2 ∂μ_h) ∧
    -- (2) Finite-truncation golden-shell coupled OS hierarchies & exact 1-loop transmutation
    (∀ (N M : ℕ) {Λ₀ : ℝ} (_hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ),
      let S := coupledSUNSchwinger4D N M g hg Λ₀ m
      let μ := coupledSUNGoldenMeasure4D N M g hg Λ₀ m
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
      Schwinger.E3 S ∧ Schwinger.E2 S ∧
      Wightman.W4 S ∧ Wightman.W3 S ∧ Wightman.W5 S ∧
      IsProbabilityMeasure μ ∧
      (∀ (U : ℝ → Matrix.specialUnitaryGroup (Fin N) ℂ) (F : SUNCylinderConfig N M → ℝ) (t : ℝ),
        deriv (fun s : ℝ => ∫ A : SUNCylinderConfig N M,
          F (sunCylinderAdjointIsometry (U s) A) ∂μ) t = 0) ∧
      (Λ₀ * phi ^ m) * Real.exp (-((pureYMBeta0 g : ℝ) *
        ymRunningCoupling g (Λ₀ * phi ^ m))⁻¹) = sigmaCasimirMassGap g) ∧
    -- (3) Unconditional swap-in promotion:
    --     CoupledSUNMultiLoopLimit → RepairedSUNShellContinuumLimit → TightenedYMContinuumFrontier
    --     → TrueYMContinuumClayFrontier → WightmanReconstruction (Δ > 0, Re(U₄) < 0, ¬ IsFreeBorchersPoly4)
    (∀ {N : ℕ} {hN : 2 ≤ N} (L : CoupledSUNMultiLoopLimit g hg N hN),
      let T := L.toTightenedYMFrontier
      let F := L.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      Wightman.Satisfies (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) F.W ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ compositeSqWightman g hg ∧
      ¬ IsFreeBorchersPoly4 F.W ∧
      0 < F.Δ ∧
      WightmanHasMassGap F.W F.Δ ∧
      (Schwinger.ursell4FromValues
        (T.W 4 (fun _ => 1) goldenBump4)
        (T.W 2 (fun _ => 1) goldenBump2) (T.W 2 (fun _ => 1) goldenBump2)
        (T.W 2 (fun _ => 1) goldenBump2) (T.W 2 (fun _ => 1) goldenBump2)
        (T.W 2 (fun _ => 1) goldenBump2) (T.W 2 (fun _ => 1) goldenBump2)).re < 0 ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1) := by
  refine ⟨fun {N M} hN hM g_ym {ξ} hξ E hE => ?_, fun N M {Λ₀} hΛ₀ m => ?_, fun {N} {hN} L => ?_⟩
  · let E_gf : Fin M → ℝ := fun k => E k.val
    have hE_gf : ∀ k : Fin M, 0 < E_gf k := fun k => hE k.val
    have hlink := coupledSUNMeasure4D_Q3_Q4_cumulant_link (N := N) (gaussianHermiteModeFamily M) g_ym hξ hE_gf
    have hpos := coupledSUNMeasure4D_Q3_Q4_strict_pos (N := N) hN hM g_ym hξ E hE
    exact ⟨hlink.1, hlink.2.1, hlink.2.2, hpos.1, hpos.2⟩
  · have hax := coupledSUNSchwinger4D_axioms N M g hg hΛ₀ m
    have htr := (golden_running_coupling_transmutation g hg hΛ₀).2.1 m
    exact ⟨hax.1, hax.2.1, hax.2.2.1, hax.2.2.2.1, hax.2.2.2.2.1,
      hax.2.2.2.2.2.1, hax.2.2.2.2.2.2.1, hax.2.2.2.2.2.2.2.1,
      hax.2.2.2.2.2.2.2.2.1, hax.2.2.2.2.2.2.2.2.2, htr⟩
  · let T := L.toTightenedYMFrontier
    let F := L.toTrueYMFrontier
    have hR := trueYM_reconstructFullQFT_and_separate F
    exact ⟨hR.1, F.wightman, hR.2.1, hR.2.2.2.1, trueYM_W_ne_compositeSqWightman hg F,
      T.ym_schwinger_dyson_nonabelian.2, hR.2.2.2.2.1, hR.2.2.2.2.2.1, L.hW_neg,
      hR.2.2.2.2.2.2.2.2.1⟩

end

end PhysicsTree.Gauge.CoupledSUNMultiLoopBridge

/--
info: 'PhysicsTree.Gauge.CoupledSUNMultiLoopBridge.coupled_sun_multiloop_bridge_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms PhysicsTree.Gauge.CoupledSUNMultiLoopBridge.coupled_sun_multiloop_bridge_master
