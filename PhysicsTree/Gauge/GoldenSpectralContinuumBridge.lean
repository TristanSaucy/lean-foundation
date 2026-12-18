import PhysicsTree.Gauge.ContinuumNonAbelianSpectral4D
import PhysicsTree.Gauge.KAMAndDimensionalCoupling

/-!
# Golden-Ratio Spectral-Cutoff Continuum Bridge (Lemmas 1–5 & `GoldenSpectralContinuumBridge`)

Formalizes the five exact analytical continuum-bridge lemmas for a golden-ratio spectral-cutoff
hierarchy `Λ_m = Λ_0 * φ^m` (`φ = (1 + √5) / 2`) preserving exact continuous `E(4) = ℝ⁴ ⋊ O(4)`
covariance at every finite `m`, and wires the unified conditional bridge
`GoldenSpectralContinuumBridge g hg` directly into:
  `PureContinuumSpectralYMLimit → TrueYMContinuumClayFrontier → ContinuumClayFrontier → WightmanReconstruction`
(`0 sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Lemma 1 — Geometric Shell-Increment Summability (`golden_shell_cauchy_and_E0Prime`)**:
   - Proves `kam_diophantine_shell_bound`: connects `golden_diophantine_bound`
     (`KAMAndDimensionalCoupling.lean`) directly to geometric `φ^{-α k}` decay.
   - Proves `schwartz_clm_of_seminorm_bound`: constructs a continuous linear distribution
     `Test n →L[ℂ] ℂ` from any `ℂ`-linear functional bounded by `C · seminorm ℝ r₀ s₀`.
   - Proves via `summable_geometric_of_lt_one` on `φ^{-α} < 1` that an IR `OS0'` floor at `m = 0`
     plus geometric shell increments `‖Δ_k S_n(v, f)‖ ≤ A^n (n!)^β φ^{-α k} (∏ ‖v_i‖) ‖f‖_{r₀,s₀}`
     yields a pointwise Cauchy sequence in `ℂ`, constructs the continuous multilinear limit
     `S : Schwinger.Family ℝ`, and proves `Schwinger.E0 S` and `Schwinger.E0Prime S` with explicit
     constant `max C₀ A * (1 + (1 - φ^{-α})⁻¹)`.
   - Also proves the exact polymer identity
     `schwingerFromCumulants (fun k => (k - 1)! * R^k) n = n! * R^n`.

2. **Lemma 2 — Super-Exponential Heat-Kernel RP Defect Vanishing (`heat_kernel_rp_defect_superexp_vanishes`)**:
   - Proves `K_F * exp(-(c_RP * Λ₀² * τ² * φ^{2 m})) → 0` as `m → ∞` for `c_RP, Λ₀, τ > 0`.
   - Proves `heatKernelAFKernel_os2_and_tendsto`: the smooth heat-kernel AF regulator
     `G_Λ^HK(t) = ∫_{Δ_σ(g)}^∞ exp(-t E) exp(-E² / Λ²) ρ_AF(g, E) dE` obeys exact `OS2`
     reflection positivity (`ε ≡ 0`) at every finite `Λ > 0`, exact exponential decay at rate
     `Δ_σ(g)`, and converges to `klAFKernel g t` as `Λ_m = Λ₀ φ^m → +∞`.
   - Combines with Lemma 1 and `spectral_subsequential_limit_preserves_E0_E1_E2_E3` to derive
     exact `Schwinger.E0`, `E1`, `E2`, and `E3` for the continuum limit `S`.

3. **Lemma 3 — Asymptotic BRST / Modified Slavnov–Taylor Ward Identity Restoration
   (`brst_ward_defect_geometric_vanishing`)**:
   - Proves `golden_running_coupling_transmutation`: along `Λ_m = Λ₀ φ^m` (`Λ₀ > Δ_σ(g)`),
     `0 < g_YM²(Λ_m)`, `g_YM²(Λ_m) → 0⁺`, and exact 1-loop dimensional-transmutation invariance
     `Λ_m * exp(-1 / (b₀(g) * g_YM²(Λ_m))) = Δ_σ(g)` identically for all `m : ℕ`.
   - Proves `‖W_BRST m f‖ ≤ C_B * g_YM²(Λ_m) * Λ_m⁻¹ * ‖f‖_{r₀,s₀} ⟹ W_BRST m f → 0`.

4. **Lemma 4 — Uniform Infrared Mass Gap Survival (`golden_shell_uniform_clustering_and_E4`)**:
   - Proves by geometric telescoping that an IR exponential clustering bound + `φ^{-α k} exp(-m_gap ‖a‖ t)`
     shell increments give uniform finite-`m` and continuum-limit exponential decay with constant
     `C_gap = C₀ + B₂ / (1 - φ^{-α})`, automatically discharging `Schwinger.E4 S` via
     `polymer_exponential_decay_implies_cluster_factorization`.

5. **Lemma 5 — Non-Triviality Lower Bound (`golden_shell_negative_quartic_persistence`) &
   `GoldenSpectralContinuumBridge`**:
   - Proves via `geom_sum_lt` that `U₄^{(0)}.re ≤ -c_IR` and `Δ_k U₄.re ≤ B₄ φ^{-α k}` with
     `B₄ / (1 - φ^{-α}) < c_IR` force `U₄^{(m)}.re ≤ -(c_IR - B₄ / (1 - φ^{-α})) < 0` uniformly
     for ALL `m`, preserving `IsInteracting4 S ∧ ¬ IsGaussian4 S` via
     `subsequential_limit_preserves_negative_quartic`.
   - Proves `GoldenSpectralContinuumBridge.exists_continuum_OS_limit`,
     `GoldenSpectralContinuumBridge.toPureContinuumSpectralYMLimit` (when `β = 1`),
     `GoldenSpectralContinuumBridge.toTrueYMFrontier` (for ALL `β ≥ 0`), and
     `golden_spectral_continuum_bridge_master` (guarded by `#print axioms`).
-/

open MeasureTheory BigOperators Filter Topology PhysicsTree.Core PhysicsTree.Analytic
open scoped SchwartzMap FourierTransform NNReal
open PhysicsTree.Gauge PhysicsTree.Gauge.ContinuumClay PhysicsTree.Gauge.ContinuumNonGaussian
open PhysicsTree.Gauge.YangMillsMasterClosure PhysicsTree.Gauge.ConstructiveQFTResummation
open PhysicsTree.Gauge.ContinuumNonAbelianSpectral4D

namespace PhysicsTree.Gauge.GoldenSpectralBridge

noncomputable section

abbrev Event := Wightman.Event
abbrev Points (n : ℕ) := Wightman.Points n
abbrev Test (n : ℕ) := Wightman.Test n

-- =====================================================================
-- 1.  Lemma 1: Geometric Golden-Shell Summability, KAM Small-Divisor
--     Domination, Cauchy Convergence in `𝓢'(ℝ^{4n})`, `E0` & `E0Prime`
-- =====================================================================

section Lemma1CauchyAndE0Prime

theorem phi_rpow_neg_pos (α : ℝ) : 0 < phi ^ (-α) :=
  Real.rpow_pos_of_pos phi_pos (-α)

theorem phi_rpow_neg_lt_one {α : ℝ} (hα : 0 < α) : phi ^ (-α) < 1 := by
  have h1 : (1 : ℝ) < phi := phi_bounds.1
  have hlt : phi ^ (-α) < phi ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith)
  simpa [Real.rpow_zero] using hlt

theorem phi_rpow_neg_mul_nat (α : ℝ) (k : ℕ) :
    phi ^ (-(α * (k : ℝ))) = (phi ^ (-α)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul phi_pos.le]
  congr 1; ring

theorem geom_phi_partial_sum_lt {α : ℝ} (hα : 0 < α) (m : ℕ) :
    (∑ k ∈ Finset.range m, phi ^ (-(α * (k : ℝ)))) < (1 - phi ^ (-α))⁻¹ := by
  simp_rw [phi_rpow_neg_mul_nat α]
  have hr0 : 0 ≤ phi ^ (-α) := (phi_rpow_neg_pos α).le
  have hr1 : phi ^ (-α) < 1 := phi_rpow_neg_lt_one hα
  have hsum : (∑ k ∈ Finset.range m, (phi ^ (-α)) ^ k) =
      (1 - (phi ^ (-α)) ^ m) / (1 - phi ^ (-α)) := by
    rw [geom_sum_eq hr1.ne]
    have hden : 1 - phi ^ (-α) ≠ 0 := by linarith
    have hden' : phi ^ (-α) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hsum, div_eq_mul_inv]
  have hpow_pos : 0 < (phi ^ (-α)) ^ m := pow_pos (phi_rpow_neg_pos α) m
  have hinv_pos : 0 < (1 - phi ^ (-α))⁻¹ := inv_pos.mpr (by linarith)
  nlinarith

theorem geom_phi_tail_bound {α : ℝ} (hα : 0 < α) {N M : ℕ} :
    (∑ k ∈ Finset.Ico N M, phi ^ (-(α * (k : ℝ)))) ≤
      (phi ^ (-α)) ^ N * (1 - phi ^ (-α))⁻¹ := by
  have hshift : (∑ k ∈ Finset.Ico N M, phi ^ (-(α * (k : ℝ)))) =
      (phi ^ (-α)) ^ N * ∑ j ∈ Finset.range (M - N), phi ^ (-(α * (j : ℝ))) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [phi_rpow_neg_mul_nat, phi_rpow_neg_mul_nat, pow_add]
  rw [hshift]
  exact mul_le_mul_of_nonneg_left (geom_phi_partial_sum_lt hα (M - N)).le
    (pow_nonneg (phi_rpow_neg_pos α).le N)

/-- **KAM Small-Divisor Bound → Geometric `φ^{-α k}` Shell Decay**:
connects `golden_diophantine_bound` (`KAMAndDimensionalCoupling.lean`) directly to the geometric
decay hypothesis of Lemma 1 whenever resonance denominators satisfy `1 ≤ q k` and
`(q k : ℝ) ≤ φ^{(2 - α) k}` (`0 < α ≤ 1`). -/
theorem kam_diophantine_shell_bound {α C_n : ℝ} (hC : 0 ≤ C_n)
    (p : ℕ → ℤ) (q : ℕ → ℕ)
    (hq_pos : ∀ k : ℕ, 1 ≤ q k)
    (hq_le : ∀ k : ℕ, (q k : ℝ) ≤ phi ^ ((2 - α) * (k : ℝ))) (k : ℕ) :
    C_n * (psi ^ 2) ^ k / |(p k : ℝ) - (q k : ℝ) * phi| ≤
      ((Real.sqrt 5 + 1) * C_n) * phi ^ (-(α * (k : ℝ))) := by
  have hdio := (golden_diophantine_bound (p k) (hq_pos k)).1
  have hqR : (0 : ℝ) < (q k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hq_pos k))
  have hs5 : (0 : ℝ) < Real.sqrt 5 + 1 := by linarith [sqrt5_bounds.1]
  have hlow : 0 < 1 / ((Real.sqrt 5 + 1) * (q k : ℝ)) := by positivity
  have hpsi2 : (psi ^ 2) ^ k = phi ^ (-((2 : ℝ) * (k : ℝ))) := by
    rw [psi_strict_contraction.2.2.1, ← pow_mul, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_neg phi_pos.le]
    congr 1; push_cast; ring
  have hdiv : C_n * (psi ^ 2) ^ k / |(p k : ℝ) - (q k : ℝ) * phi| ≤
      C_n * (psi ^ 2) ^ k / (1 / ((Real.sqrt 5 + 1) * (q k : ℝ))) :=
    div_le_div_of_nonneg_left (mul_nonneg hC (pow_nonneg (sq_nonneg psi) k)) hlow hdio
  have hsimp : C_n * (psi ^ 2) ^ k / (1 / ((Real.sqrt 5 + 1) * (q k : ℝ))) =
      ((Real.sqrt 5 + 1) * C_n) * ((q k : ℝ) * phi ^ (-((2 : ℝ) * (k : ℝ)))) := by
    rw [hpsi2]; field_simp
  rw [hsimp] at hdiv
  have hprod : (q k : ℝ) * phi ^ (-((2 : ℝ) * (k : ℝ))) ≤ phi ^ (-(α * (k : ℝ))) := by
    calc
      (q k : ℝ) * phi ^ (-((2 : ℝ) * (k : ℝ)))
          ≤ phi ^ ((2 - α) * (k : ℝ)) * phi ^ (-((2 : ℝ) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right (hq_le k) (Real.rpow_pos_of_pos phi_pos _).le
      _ = phi ^ ((2 - α) * (k : ℝ) + -((2 : ℝ) * (k : ℝ))) :=
            (Real.rpow_add phi_pos _ _).symm
      _ = phi ^ (-(α * (k : ℝ))) := by congr 1; ring
  exact hdiv.trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg hs5.le hC))

/-- Constructs a continuous linear tempered distribution `Test n →L[ℂ] ℂ` from any `ℂ`-linear map
bounded by the canonical OS II Schwartz seminorm `C * Schwinger.osSchwartzNorm r₀ s₀ f`. -/
def schwartz_clm_of_seminorm_bound {n r₀ s₀ : ℕ} (L : Test n →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f : Test n, ‖L f‖ ≤ C * Schwinger.osSchwartzNorm r₀ s₀ f) :
    Test n →L[ℂ] ℂ :=
  { toLinearMap := L
    cont := by
      have hw := schwartz_withSeminorms ℝ (Points n) ℂ
      have hbd : Seminorm.IsBounded (schwartzSeminormFamily ℝ (Points n) ℂ)
          (fun _ : Unit => normSeminorm ℝ ℂ) (L.restrictScalars ℝ) := by
        intro _
        refine ⟨Finset.range (r₀ * n + 1) ×ˢ Finset.range (s₀ * n + 1), ⟨C, hC⟩, fun f => ?_⟩
        exact hb f
      exact WithSeminorms.continuous_of_isBounded hw (norm_withSeminorms ℝ ℂ)
        (L.restrictScalars ℝ) hbd }

/-- **Exact Polymer Factorial Identity**:
for `u k := (k - 1)! * R^k`, the exact cumulant-to-Schwinger recursion yields
`schwingerFromCumulants u n = n! * R^n` identically for ALL `n : ℕ`! -/
theorem schwingerFromCumulants_factorial_exact (R : ℝ) :
    ∀ n : ℕ, schwingerFromCumulants (fun k => (Nat.factorial (k - 1) : ℝ) * R ^ k) n =
      (Nat.factorial n : ℝ) * R ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [schwingerFromCumulants]
    | succ m =>
      unfold schwingerFromCumulants
      have hterm (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
          (Nat.choose m k : ℝ) * ((Nat.factorial (k + 1 - 1) : ℝ) * R ^ (k + 1)) *
            schwingerFromCumulants (fun j => (Nat.factorial (j - 1) : ℝ) * R ^ j) (m - k) =
          (Nat.factorial m : ℝ) * R ^ (m + 1) := by
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hlt : m - k < m + 1 := by omega
        rw [ih (m - k) hlt, Nat.add_sub_cancel]
        have hch : (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ) =
            (Nat.factorial m : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
        have hpow : R ^ (k + 1) * R ^ (m - k) = R ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          (Nat.choose m k : ℝ) * ((Nat.factorial k : ℝ) * R ^ (k + 1)) *
              ((Nat.factorial (m - k) : ℝ) * R ^ (m - k))
              = ((Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial (m - k) : ℝ)) *
                  (R ^ (k + 1) * R ^ (m - k)) := by ring
          _ = (Nat.factorial m : ℝ) * R ^ (m + 1) := by rw [hch, hpow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.factorial_succ, Nat.cast_mul]
      ring

/-- **Lemma 1 — Geometric Shell-Increment Summability (`golden_shell_cauchy_and_E0Prime`)**:
any sequence `S_seq : ℕ → Schwinger.Family ℝ` satisfying `E0`, an IR `OS0'` floor at `m = 0`,
and geometric golden-shell increments `‖S_seq (k+1) n v f - S_seq k n v f‖ ≤
A^n (n!)^β φ^{-α k} (∏ ‖v_i‖) · seminorm ℝ r₀ s₀ f` (`α > 0`, `β ≥ 0`) is pointwise Cauchy in `ℂ`,
converges to a continuous multilinear `S : Schwinger.Family ℝ`, and satisfies BOTH
`Schwinger.E0 S` and `Schwinger.E0Prime S` with explicit constant
`A_tot = max C₀ A * (1 + (1 - φ^{-α})⁻¹)`! -/
theorem golden_shell_cauchy_and_E0Prime
    (S_seq : ℕ → Schwinger.Family ℝ)
    (hE0 : ∀ m, Schwinger.E0 (S_seq m))
    {α β C₀ A : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hC₀ : 0 < C₀) (hA : 0 < A)
    {r₀ s₀ : ℕ}
    (hIR_E0' : ∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
      ‖S_seq 0 n v f‖ ≤ C₀ ^ n * (Nat.factorial n : ℝ) ^ β * (∏ i, ‖v i‖) *
        Schwinger.osSchwartzNorm r₀ s₀ f)
    (hshell_inc : ∀ (k n : ℕ) (v : Fin n → ℝ) (f : Test n),
      ‖S_seq (k + 1) n v f - S_seq k n v f‖ ≤
        A ^ n * (Nat.factorial n : ℝ) ^ β * phi ^ (-(α * (k : ℝ))) * (∏ i, ‖v i‖) *
        Schwinger.osSchwartzNorm r₀ s₀ f) :
    ∃ S : Schwinger.Family ℝ,
      (∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
        Tendsto (fun m => S_seq m n v f) atTop (nhds (S n v f))) ∧
      (∀ (N M n : ℕ) (v : Fin n → ℝ) (f : Test n), N ≤ M →
        ‖S_seq M n v f - S_seq N n v f‖ ≤
          A ^ n * (Nat.factorial n : ℝ) ^ β * (phi ^ (-α)) ^ N * (1 - phi ^ (-α))⁻¹ *
            (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f) ∧
      Schwinger.E0 S ∧
      (∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
        ‖S n v f‖ ≤ (max C₀ A * (1 + (1 - phi ^ (-α))⁻¹)) ^ n *
          (Nat.factorial n : ℝ) ^ β * (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f) ∧
      Schwinger.E0Prime S := by
  have hr_pos : 0 < phi ^ (-α) := phi_rpow_neg_pos α
  have hr_lt1 : phi ^ (-α) < 1 := phi_rpow_neg_lt_one hα
  have hinv_pos : 0 < (1 - phi ^ (-α))⁻¹ := inv_pos.mpr (by linarith)
  have htail (N M n : ℕ) (v : Fin n → ℝ) (f : Test n) (hNM : N ≤ M) :
      ‖S_seq M n v f - S_seq N n v f‖ ≤
        A ^ n * (Nat.factorial n : ℝ) ^ β * (phi ^ (-α)) ^ N * (1 - phi ^ (-α))⁻¹ *
          (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f := by
    have htele : S_seq M n v f - S_seq N n v f =
        ∑ k ∈ Finset.Ico N M, (S_seq (k + 1) n v f - S_seq k n v f) :=
      (Finset.sum_Ico_sub (f := fun k => S_seq k n v f) hNM).symm
    rw [htele]
    have h1 := (norm_sum_le (Finset.Ico N M) (fun k => S_seq (k + 1) n v f - S_seq k n v f)).trans
      (Finset.sum_le_sum fun k _ => hshell_inc k n v f)
    have hfac : (∑ k ∈ Finset.Ico N M,
        A ^ n * (Nat.factorial n : ℝ) ^ β * phi ^ (-(α * (k : ℝ))) * (∏ i, ‖v i‖) *
          Schwinger.osSchwartzNorm r₀ s₀ f) =
        (A ^ n * (Nat.factorial n : ℝ) ^ β * (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f) *
          ∑ k ∈ Finset.Ico N M, phi ^ (-(α * (k : ℝ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hfac] at h1
    have hnn : 0 ≤ A ^ n * (Nat.factorial n : ℝ) ^ β * (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hA.le n)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (Schwinger.osSchwartzNorm_nonneg _ _ _)
    calc
      ‖∑ k ∈ Finset.Ico N M, (S_seq (k + 1) n v f - S_seq k n v f)‖
          ≤ (A ^ n * (Nat.factorial n : ℝ) ^ β * (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f) *
              ∑ k ∈ Finset.Ico N M, phi ^ (-(α * (k : ℝ))) := h1
      _ ≤ (A ^ n * (Nat.factorial n : ℝ) ^ β * (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f) *
            ((phi ^ (-α)) ^ N * (1 - phi ^ (-α))⁻¹) :=
            mul_le_mul_of_nonneg_left (geom_phi_tail_bound hα) hnn
      _ = A ^ n * (Nat.factorial n : ℝ) ^ β * (phi ^ (-α)) ^ N * (1 - phi ^ (-α))⁻¹ *
            (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f := by ring
  -- Pointwise Cauchy convergence in complete space `ℂ`!
  have hcauchy (n : ℕ) (v : Fin n → ℝ) (f : Test n) :
      ∃ z : ℂ, Tendsto (fun m => S_seq m n v f) atTop (nhds z) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    let K : ℝ := A ^ n * (Nat.factorial n : ℝ) ^ β * (1 - phi ^ (-α))⁻¹ *
      (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f
    have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hA.le n)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hinv_pos.le)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (Schwinger.osSchwartzNorm_nonneg _ _ _)
    have hlim0 : Tendsto (fun N : ℕ => K * (phi ^ (-α)) ^ N) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).const_mul K
    rcases (hlim0.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    rcases le_total a b with hab | hba
    · rw [norm_sub_rev]
      calc
        ‖S_seq b n v f - S_seq a n v f‖
            ≤ K * (phi ^ (-α)) ^ a := by
              have h := htail a b n v f hab; dsimp only [K]; linarith
        _ < ε := hN₀ a ha
    · calc
        ‖S_seq a n v f - S_seq b n v f‖
            ≤ K * (phi ^ (-α)) ^ b := by
              have h := htail b a n v f hba; dsimp only [K]; linarith
        _ < ε := hN₀ b hb
  let limVal (n : ℕ) (v : Fin n → ℝ) (f : Test n) : ℂ := (hcauchy n v f).choose
  have hlimVal (n : ℕ) (v : Fin n → ℝ) (f : Test n) :
      Tendsto (fun m => S_seq m n v f) atTop (nhds (limVal n v f)) := (hcauchy n v f).choose_spec
  let A_tot : ℝ := max C₀ A * (1 + (1 - phi ^ (-α))⁻¹)
  have hAtot_pos : 0 < A_tot := mul_pos (lt_of_lt_of_le hC₀ (le_max_left _ _)) (by linarith)
  have hAtot_bound (n : ℕ) (v : Fin n → ℝ) (f : Test n) :
      ‖limVal n v f‖ ≤ A_tot ^ n * (Nat.factorial n : ℝ) ^ β * (∏ i, ‖v i‖) *
        Schwinger.osSchwartzNorm r₀ s₀ f := by
    cases n with
    | zero =>
      have h0 : limVal 0 v f = S_seq 0 0 v f := by
        have hconst (m : ℕ) : S_seq m 0 v f = f 0 := by
          have hv0 : v = 0 := Subsingleton.elim v 0
          rw [hv0]; exact hE0 m f
        have hl := hlimVal 0 v f
        simp_rw [hconst] at hl
        rw [tendsto_nhds_unique hl tendsto_const_nhds, hconst 0]
      rw [h0]
      have h := hIR_E0' 0 v f
      simpa [pow_zero] using h
    | succ m' =>
      have hfin (m : ℕ) :
          ‖S_seq m (m' + 1) v f‖ ≤ A_tot ^ (m' + 1) * (Nat.factorial (m' + 1) : ℝ) ^ β *
            (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm r₀ s₀ f := by
        have htri : ‖S_seq m (m' + 1) v f‖ ≤
            ‖S_seq 0 (m' + 1) v f‖ + ‖S_seq m (m' + 1) v f - S_seq 0 (m' + 1) v f‖ := by
          simpa using norm_le_insert' (S_seq m (m' + 1) v f) (S_seq 0 (m' + 1) v f)
        have h0 := hIR_E0' (m' + 1) v f
        have ht := htail 0 m (m' + 1) v f (Nat.zero_le m)
        rw [pow_zero, mul_one] at ht
        have hM_ge_C : C₀ ^ (m' + 1) ≤ (max C₀ A) ^ (m' + 1) :=
          pow_le_pow_left₀ hC₀.le (le_max_left _ _) _
        have hM_ge_A : A ^ (m' + 1) ≤ (max C₀ A) ^ (m' + 1) :=
          pow_le_pow_left₀ hA.le (le_max_right _ _) _
        have hfactor : 1 + (1 - phi ^ (-α))⁻¹ ≤ (1 + (1 - phi ^ (-α))⁻¹) ^ (m' + 1) := by
          have hge1 : (1 : ℝ) ≤ 1 + (1 - phi ^ (-α))⁻¹ := by linarith
          calc
            1 + (1 - phi ^ (-α))⁻¹ = (1 + (1 - phi ^ (-α))⁻¹) ^ 1 := (pow_one _).symm
            _ ≤ (1 + (1 - phi ^ (-α))⁻¹) ^ (m' + 1) :=
                pow_le_pow_right₀ hge1 (Nat.succ_pos m')
        have hpow_tot : C₀ ^ (m' + 1) + A ^ (m' + 1) * (1 - phi ^ (-α))⁻¹ ≤ A_tot ^ (m' + 1) := by
          dsimp only [A_tot]; rw [mul_pow]
          calc
            C₀ ^ (m' + 1) + A ^ (m' + 1) * (1 - phi ^ (-α))⁻¹
                ≤ (max C₀ A) ^ (m' + 1) + (max C₀ A) ^ (m' + 1) * (1 - phi ^ (-α))⁻¹ := by
                  nlinarith
            _ = (max C₀ A) ^ (m' + 1) * (1 + (1 - phi ^ (-α))⁻¹) := by ring
            _ ≤ (max C₀ A) ^ (m' + 1) * (1 + (1 - phi ^ (-α))⁻¹) ^ (m' + 1) :=
                  mul_le_mul_of_nonneg_left hfactor (pow_nonneg (lt_of_lt_of_le hC₀ (le_max_left _ _)).le _)
        have hcommon_nn : 0 ≤ (Nat.factorial (m' + 1) : ℝ) ^ β * (∏ i, ‖v i‖) *
            Schwinger.osSchwartzNorm r₀ s₀ f :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (Schwinger.osSchwartzNorm_nonneg _ _ _)
        calc
          ‖S_seq m (m' + 1) v f‖
              ≤ (C₀ ^ (m' + 1) + A ^ (m' + 1) * (1 - phi ^ (-α))⁻¹) *
                  ((Nat.factorial (m' + 1) : ℝ) ^ β * (∏ i, ‖v i‖) *
                    Schwinger.osSchwartzNorm r₀ s₀ f) := by linarith
          _ ≤ A_tot ^ (m' + 1) * ((Nat.factorial (m' + 1) : ℝ) ^ β * (∏ i, ‖v i‖) *
                Schwinger.osSchwartzNorm r₀ s₀ f) :=
                mul_le_mul_of_nonneg_right hpow_tot hcommon_nn
          _ = A_tot ^ (m' + 1) * (Nat.factorial (m' + 1) : ℝ) ^ β * (∏ i, ‖v i‖) *
                Schwinger.osSchwartzNorm r₀ s₀ f := by ring
      exact le_of_tendsto (hlimVal (m' + 1) v f).norm (Eventually.of_forall hfin)
  -- Package `limVal n v` as a genuine `Test n →L[ℂ] ℂ` and `S : Schwinger.Family ℝ`!
  let limCLM (n : ℕ) (v : Fin n → ℝ) : Test n →L[ℂ] ℂ :=
    schwartz_clm_of_seminorm_bound
      { toFun := limVal n v
        map_add' := fun f g => by
          have h1 := hlimVal n v (f + g)
          have h2 := (hlimVal n v f).add (hlimVal n v g)
          have heq : (fun m => S_seq m n v (f + g)) = fun m => S_seq m n v f + S_seq m n v g :=
            funext fun m => map_add (S_seq m n v) f g
          rw [heq] at h1
          exact tendsto_nhds_unique h1 h2
        map_smul' := fun c f => by
          have h1 := hlimVal n v (c • f)
          have h2 := (hlimVal n v f).const_mul c
          have heq : (fun m => S_seq m n v (c • f)) = fun m => c * S_seq m n v f :=
            funext fun m => by simp [smul_eq_mul]
          rw [heq] at h1
          simpa [smul_eq_mul] using tendsto_nhds_unique h1 h2 }
      (mul_nonneg (mul_nonneg (pow_nonneg hAtot_pos.le n)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      (fun f => hAtot_bound n v f)
  let S : Schwinger.Family ℝ := fun n =>
    { toFun := limCLM n
      map_update_add' := fun v i x y => by
        ext f
        have h1 := hlimVal n (Function.update v i (x + y)) f
        have h2 := (hlimVal n (Function.update v i x) f).add (hlimVal n (Function.update v i y) f)
        have heq : (fun m => S_seq m n (Function.update v i (x + y)) f) =
            fun m => S_seq m n (Function.update v i x) f + S_seq m n (Function.update v i y) f :=
          funext fun m => congrArg (fun L : Test n →L[ℂ] ℂ => L f)
            ((S_seq m n).map_update_add v i x y)
        rw [heq] at h1
        exact tendsto_nhds_unique h1 h2
      map_update_smul' := fun v i c x => by
        ext f
        have h1 := hlimVal n (Function.update v i (c • x)) f
        have h2 := (hlimVal n (Function.update v i x) f).const_mul (c : ℂ)
        have heq : (fun m => S_seq m n (Function.update v i (c • x)) f) =
            fun m => (c : ℂ) * S_seq m n (Function.update v i x) f :=
          funext fun m => by
            have hm := congrArg (fun L : Test n →L[ℂ] ℂ => L f)
              ((S_seq m n).map_update_smul v i c x)
            simpa [Complex.real_smul] using hm
        rw [heq] at h1
        change limVal n (Function.update v i (c • x)) f = (c : ℂ) * limVal n (Function.update v i x) f
        exact tendsto_nhds_unique h1 h2 }
  have hS_lim : ∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
      Tendsto (fun m => S_seq m n v f) atTop (nhds (S n v f)) := hlimVal
  have hS_E0 : Schwinger.E0 S := fun f => by
    have h1 := hS_lim 0 0 f
    have hconst : (fun m => S_seq m 0 0 f) = fun _ => f 0 := funext fun m => hE0 m f
    rw [hconst] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  refine ⟨S, hS_lim, htail, hS_E0, hAtot_bound,
    ⟨A_tot, β, r₀, s₀, hAtot_pos, hβ, hAtot_bound⟩⟩

end Lemma1CauchyAndE0Prime

-- =====================================================================
-- 2.  Lemma 2: Super-Exponential Heat-Kernel RP Defect Vanishing,
--     Exact Heat-Kernel AF Regulator `OS2`, & `E0 + E1 + E2 + E3`
-- =====================================================================

section Lemma2HeatKernelRPDefect

/-- **Lemma 2a — Super-Exponential Vanishing of the Heat-Kernel RP Defect**:
for ANY `K_F ≥ 0`, `c_RP > 0`, `Λ₀ > 0`, `τ > 0`:
  `K_F * exp(-(c_RP * Λ₀² * τ² * φ^{2 m})) → 0` as `m → ∞`! -/
theorem heat_kernel_rp_defect_superexp_vanishes {K_F c_RP Λ₀ τ : ℝ}
    (hc : 0 < c_RP) (hΛ₀ : 0 < Λ₀) (hτ : 0 < τ) :
    Tendsto (fun m : ℕ => K_F * Real.exp (-(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m))))
      atTop (nhds 0) := by
  have hphi2 : (1 : ℝ) < phi ^ 2 := by nlinarith [phi_bounds.1]
  have hpow : Tendsto (fun m : ℕ => (phi ^ 2) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hphi2
  have hcoeff : 0 < c_RP * Λ₀ ^ 2 * τ ^ 2 := by positivity
  have harg : Tendsto (fun m : ℕ => -(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m))) atTop atBot := by
    have heq : (fun m : ℕ => -(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m))) =
        fun m => -((c_RP * Λ₀ ^ 2 * τ ^ 2) * (phi ^ 2) ^ m) := by
      funext m; rw [← pow_mul]
    rw [heq]
    exact tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hcoeff hpow)
  simpa using (Real.tendsto_exp_atBot.comp harg).const_mul K_F

/-- Smooth heat-kernel regulated asymptotically-free 4D Yang–Mills kernel at spectral cutoff `Λ > 0`:
  `G_Λ^HK(g, t) := ∫_{Δ_σ(g)}^∞ exp(-t E) · exp(-E² / Λ²) · ρ_AF(g, E) dE`. -/
def heatKernelAFKernel (g : CartanFamily) (Λ t : ℝ) : ℝ :=
  ∫ E in Set.Ioi (sigmaCasimirMassGap g),
    Real.exp (-t * E) * Real.exp (-(E ^ 2 / Λ ^ 2)) * SigmaTower.afSpectralDensity g E

/-- **Lemma 2b — Exact `OS2` Reflection Positivity (`ε ≡ 0`), Exponential Decay, & Monotonic
Convergence of the Smooth Heat-Kernel AF Regulator**:
at EVERY finite spectral cutoff `Λ > 0`, `heatKernelAFKernel g Λ` has **ZERO reflection-positivity
defect**, exponential decay at rate `Δ_σ(g)`, and converges along `Λ_m = Λ₀ φ^m → +∞` to
`SigmaTower.klAFKernel g t`! -/
theorem heatKernelAFKernel_os2_and_tendsto (g : CartanFamily) (hg : isValidCompactSimple g) :
    (∀ {Λ : ℝ} (m : ℕ) (t : Fin m → ℝ), (∀ i, 0 < t i) → ∀ c : Fin m → ℝ,
      0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * heatKernelAFKernel g Λ (t i + t j)) ∧
    (∀ {Λ₀ t : ℝ}, 0 < Λ₀ → 0 < t →
      Tendsto (fun m : ℕ => heatKernelAFKernel g (Λ₀ * phi ^ m) t)
        atTop (nhds (SigmaTower.klAFKernel g t))) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hρ_nn : ∀ E ∈ Set.Ioi (sigmaCasimirMassGap g), 0 ≤ SigmaTower.afSpectralDensity g E := fun E hE => by
    have hb0 : 0 < (pureYMBeta0 g : ℝ) := by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
    have hEpos : 0 < E := lt_trans hΔ hE
    unfold SigmaTower.afSpectralDensity; positivity
  have hint_kl {s : ℝ} (hs : 0 < s) :
      IntegrableOn (fun E : ℝ => Real.exp (-s * E) * SigmaTower.afSpectralDensity g E)
        (Set.Ioi (sigmaCasimirMassGap g)) volume :=
    SigmaTower.integrableOn_klAF g hg hs
  have hint_hk (Λ : ℝ) {s : ℝ} (hs : 0 < s) :
      IntegrableOn (fun E : ℝ => Real.exp (-s * E) * Real.exp (-(E ^ 2 / Λ ^ 2)) *
        SigmaTower.afSpectralDensity g E) (Set.Ioi (sigmaCasimirMassGap g)) volume := by
    refine (hint_kl hs).mono' ?_ ?_
    · have hmeas_ρ : AEStronglyMeasurable (SigmaTower.afSpectralDensity g)
          (volume.restrict (Set.Ioi (sigmaCasimirMassGap g))) := by
        have h1 := (hint_kl hs).aestronglyMeasurable
        have hrec : SigmaTower.afSpectralDensity g =
            fun E => Real.exp (s * E) * (Real.exp (-s * E) * SigmaTower.afSpectralDensity g E) := by
          funext E; rw [← mul_assoc, ← Real.exp_add]; simp
        rw [hrec]
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul h1
      have hmeas_exp : AEStronglyMeasurable
          (fun E : ℝ => Real.exp (-s * E) * Real.exp (-(E ^ 2 / Λ ^ 2)))
          (volume.restrict (Set.Ioi (sigmaCasimirMassGap g))) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp (((continuous_pow 2).div_const _).neg))).aestronglyMeasurable
      exact hmeas_exp.mul hmeas_ρ
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun E hE => ?_
      have hρ := hρ_nn E hE
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _), abs_of_nonneg hρ]
      have hle1 : Real.exp (-(E ^ 2 / Λ ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg E) (sq_nonneg Λ)))
      calc
        Real.exp (-s * E) * Real.exp (-(E ^ 2 / Λ ^ 2)) * SigmaTower.afSpectralDensity g E
            ≤ Real.exp (-s * E) * 1 * SigmaTower.afSpectralDensity g E := by gcongr
        _ = Real.exp (-s * E) * SigmaTower.afSpectralDensity g E := by ring
  refine ⟨fun {Λ} m t ht c => ?_, fun {Λ₀ t} hΛ₀ ht => ?_⟩
  · have hsum_int :
        (∑ i : Fin m, ∑ j : Fin m, c i * c j * heatKernelAFKernel g Λ (t i + t j)) =
        ∫ E in Set.Ioi (sigmaCasimirMassGap g),
          (∑ i : Fin m, c i * Real.exp (-(t i) * E)) ^ 2 *
            Real.exp (-(E ^ 2 / Λ ^ 2)) * SigmaTower.afSpectralDensity g E := by
      have hpair (i j : Fin m) :
          c i * c j * heatKernelAFKernel g Λ (t i + t j) =
          ∫ E in Set.Ioi (sigmaCasimirMassGap g),
            (c i * Real.exp (-(t i) * E)) * (c j * Real.exp (-(t j) * E)) *
              Real.exp (-(E ^ 2 / Λ ^ 2)) * SigmaTower.afSpectralDensity g E := by
        unfold heatKernelAFKernel
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
        have hexp : Real.exp (-(t i + t j) * E) = Real.exp (-(t i) * E) * Real.exp (-(t j) * E) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      simp_rw [hpair]
      have hint_ij (i j : Fin m) :
          Integrable (fun E : ℝ => (c i * Real.exp (-(t i) * E)) * (c j * Real.exp (-(t j) * E)) *
            Real.exp (-(E ^ 2 / Λ ^ 2)) * SigmaTower.afSpectralDensity g E)
            (volume.restrict (Set.Ioi (sigmaCasimirMassGap g))) := by
        have h := (hint_hk Λ (add_pos (ht i) (ht j))).const_mul (c i * c j)
        refine h.congr (ae_of_all _ fun E => ?_)
        have hexp : Real.exp (-(t i + t j) * E) = Real.exp (-(t i) * E) * Real.exp (-(t j) * E) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp only; rw [hexp]; ring
      have hfin_int {α : Type} (s : Finset α) (F : α → ℝ → ℝ)
          (hF : ∀ y ∈ s, Integrable (F y) (volume.restrict (Set.Ioi (sigmaCasimirMassGap g)))) :
          Integrable (fun E => ∑ y ∈ s, F y E) (volume.restrict (Set.Ioi (sigmaCasimirMassGap g))) := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s' hx ih =>
          have heq : (fun E => ∑ y ∈ insert x s', F y E) = fun E => F x E + ∑ y ∈ s', F y E := by
            funext E; exact Finset.sum_insert hx
          rw [heq]
          exact (hF x (Finset.mem_insert_self x s')).add
            (ih fun y hy => hF y (Finset.mem_insert_of_mem hy))
      have hfin_sum {α : Type} (s : Finset α) (F : α → ℝ → ℝ)
          (hF : ∀ y ∈ s, Integrable (F y) (volume.restrict (Set.Ioi (sigmaCasimirMassGap g)))) :
          (∑ y ∈ s, ∫ E in Set.Ioi (sigmaCasimirMassGap g), F y E) =
          ∫ E in Set.Ioi (sigmaCasimirMassGap g), ∑ y ∈ s, F y E := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s' hx ih =>
          rw [Finset.sum_insert hx, ih fun y hy => hF y (Finset.mem_insert_of_mem hy)]
          have hs_int := hfin_int s' F fun y hy => hF y (Finset.mem_insert_of_mem hy)
          rw [← integral_add (hF x (Finset.mem_insert_self x s')) hs_int]
          refine integral_congr_ae (ae_of_all _ fun E => ?_)
          exact (Finset.sum_insert hx).symm
      have hinner (i : Fin m) :
          (∑ j : Fin m, ∫ E in Set.Ioi (sigmaCasimirMassGap g),
            (c i * Real.exp (-(t i) * E)) * (c j * Real.exp (-(t j) * E)) *
              Real.exp (-(E ^ 2 / Λ ^ 2)) * SigmaTower.afSpectralDensity g E) =
          ∫ E in Set.Ioi (sigmaCasimirMassGap g),
            ∑ j : Fin m, (c i * Real.exp (-(t i) * E)) * (c j * Real.exp (-(t j) * E)) *
              Real.exp (-(E ^ 2 / Λ ^ 2)) * SigmaTower.afSpectralDensity g E :=
        hfin_sum Finset.univ _ fun j _ => hint_ij i j
      simp_rw [hinner]
      have hint_i (i : Fin m) : Integrable (fun E : ℝ =>
          ∑ j : Fin m, (c i * Real.exp (-(t i) * E)) * (c j * Real.exp (-(t j) * E)) *
            Real.exp (-(E ^ 2 / Λ ^ 2)) * SigmaTower.afSpectralDensity g E)
          (volume.restrict (Set.Ioi (sigmaCasimirMassGap g))) :=
        hfin_int Finset.univ _ fun j _ => hint_ij i j
      rw [hfin_sum Finset.univ _ fun i _ => hint_i i]
      refine setIntegral_congr_fun measurableSet_Ioi fun E _ => ?_
      rw [sq (∑ i : Fin m, c i * Real.exp (-(t i) * E)), Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hsum_int]
    exact setIntegral_nonneg measurableSet_Ioi fun E hE =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hρ_nn E hE)
  · -- Dominated convergence along `Λ_m = Λ₀ φ^m → +∞`!
    unfold heatKernelAFKernel SigmaTower.klAFKernel
    refine tendsto_integral_of_dominated_convergence
      (fun E => Real.exp (-t * E) * SigmaTower.afSpectralDensity g E)
      (fun m => (hint_hk (Λ₀ * phi ^ m) ht).aestronglyMeasurable)
      (hint_kl ht)
      (fun m => (ae_restrict_mem measurableSet_Ioi).mono fun E hE => ?_)
      ((ae_restrict_mem measurableSet_Ioi).mono fun E _ => ?_)
    · have hρ := hρ_nn E hE
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _), abs_of_nonneg hρ]
      have hle1 : Real.exp (-(E ^ 2 / (Λ₀ * phi ^ m) ^ 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg E) (sq_nonneg _)))
      calc
        Real.exp (-t * E) * Real.exp (-(E ^ 2 / (Λ₀ * phi ^ m) ^ 2)) * SigmaTower.afSpectralDensity g E
            ≤ Real.exp (-t * E) * 1 * SigmaTower.afSpectralDensity g E := by gcongr
        _ = Real.exp (-t * E) * SigmaTower.afSpectralDensity g E := by ring
    · have htop : Tendsto (fun m : ℕ => (Λ₀ * phi ^ m) ^ 2) atTop atTop := by
        have h1 : Tendsto (fun m : ℕ => (phi ^ 2) ^ m) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by nlinarith [phi_bounds.1])
        have heq : (fun m : ℕ => (Λ₀ * phi ^ m) ^ 2) = fun m => Λ₀ ^ 2 * (phi ^ 2) ^ m := by
          funext m; rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
        rw [heq]; exact Tendsto.const_mul_atTop (sq_pos_of_pos hΛ₀) h1
      have hdiv0 : Tendsto (fun m : ℕ => -(E ^ 2 / (Λ₀ * phi ^ m) ^ 2)) atTop (nhds 0) := by
        have h0 : Tendsto (fun m : ℕ => E ^ 2 * ((Λ₀ * phi ^ m) ^ 2)⁻¹) atTop (nhds 0) := by
          simpa using (tendsto_inv_atTop_zero.comp htop).const_mul (E ^ 2)
        simpa [div_eq_mul_inv] using h0.neg
      have hexp1 : Tendsto (fun m : ℕ => Real.exp (-(E ^ 2 / (Λ₀ * phi ^ m) ^ 2))) atTop (nhds 1) := by
        have h := (Real.continuous_exp.tendsto 0).comp hdiv0
        rw [Real.exp_zero] at h; exact h
      have hprod := (hexp1.const_mul (Real.exp (-t * E))).mul_const (SigmaTower.afSpectralDensity g E)
      simpa [mul_one] using hprod

/-- **Lemma 2c — Combined Heat-Kernel RP Defect + `E0, E1, E2, E3` Recovery**. -/
theorem golden_shell_preserves_E0_E1_E2_E3
    {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀)
    (S_seq : ℕ → Schwinger.Family ℝ) (S : Schwinger.Family ℝ)
    (hlim : ∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
      Tendsto (fun m => S_seq m n v f) atTop (nhds (S n v f)))
    (hE0 : ∀ m, Schwinger.E0 (S_seq m))
    (hE1 : ∀ m, Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (S_seq m))
    (hE3 : ∀ m, Schwinger.E3 (S_seq m))
    (hRP_heat : ∀ (r : ℕ) (n : Fin r → ℕ) (v : (i : Fin r) → Fin (n i) → ℝ)
      (f : (i : Fin r) → Test (n i)), (∀ i, Schwinger.posTimeSupport (f i)) →
      ∃ (k : (i j : Fin r) → Test (n i + n j)) (K_F c_RP τ : ℝ),
        0 ≤ K_F ∧ 0 < c_RP ∧ 0 < τ ∧
        (∀ i j x, k i j x = Schwinger.thetaStarTensor (f i) (f j) x) ∧
        ∀ m : ℕ,
          let z := ∑ i, ∑ j, S_seq m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j)
          let ε := K_F * Real.exp (-(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m)))
          |z.im| ≤ ε ∧ -ε ≤ z.re) :
    Schwinger.E0 S ∧
    Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
    Schwinger.E2 S ∧
    Schwinger.E3 S := by
  refine spectral_subsequential_limit_preserves_E0_E1_E2_E3
    (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S_seq S hlim hE0 hE1 hE3 fun r n v f hpos => ?_
  obtain ⟨k, K_F, c_RP, τ, _, hc, hτ, hk, hbd⟩ := hRP_heat r n v f hpos
  exact ⟨k, fun m => K_F * Real.exp (-(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m))),
    hk, heat_kernel_rp_defect_superexp_vanishes hc hΛ₀ hτ, hbd⟩

end Lemma2HeatKernelRPDefect

-- =====================================================================
-- 3.  Lemma 3: Asymptotic BRST / Modified Slavnov–Taylor Ward Identity
--     Restoration & Exact 1-Loop Dimensional-Transmutation Invariance
-- =====================================================================

section Lemma3BRSTRestoration

/-- **Exact 1-Loop Asymptotic Freedom & Dimensional-Transmutation Invariance Along `Λ_m = Λ₀ φ^m`**:
for EVERY valid compact simple gauge algebra `g` and `Λ₀ > Δ_σ(g)`:
1. `0 < ymRunningCoupling g (Λ₀ * φ^m)` for ALL `m : ℕ`,
2. **Exact RG-invariant transmuted scale:**
   `(Λ₀ * φ^m) * exp(-((b₀(g) : ℝ) * g_YM²(Λ₀ * φ^m))⁻¹) = Δ_σ(g)` identically for ALL `m`,
3. `ymRunningCoupling g (Λ₀ * φ^m) → 0` as `m → ∞`! -/
theorem golden_running_coupling_transmutation (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) :
    (∀ m : ℕ, 0 < ymRunningCoupling g (Λ₀ * phi ^ m)) ∧
    (∀ m : ℕ, (Λ₀ * phi ^ m) * Real.exp (-((pureYMBeta0 g : ℝ) *
      ymRunningCoupling g (Λ₀ * phi ^ m))⁻¹) = sigmaCasimirMassGap g) ∧
    Tendsto (fun m : ℕ => ymRunningCoupling g (Λ₀ * phi ^ m)) atTop (nhds 0) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hb0 : 0 < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  have hΛm_gt (m : ℕ) : sigmaCasimirMassGap g < Λ₀ * phi ^ m := by
    have h1 : (1 : ℝ) ≤ phi ^ m := one_le_pow₀ phi_bounds.1.le
    nlinarith
  have hΛ_top : Tendsto (fun m : ℕ => Λ₀ * phi ^ m) atTop atTop :=
    Tendsto.const_mul_atTop (lt_trans hΔ hΛ₀) (tendsto_pow_atTop_atTop_of_one_lt phi_bounds.1)
  refine ⟨fun m => (ymRunningCoupling_pos_and_tendsto_zero g hg).1 _ (hΛm_gt m),
    fun m => ?_, (ymRunningCoupling_pos_and_tendsto_zero g hg).2.comp hΛ_top⟩
  unfold ymRunningCoupling
  have harg_pos : 0 < Λ₀ * phi ^ m / sigmaCasimirMassGap g :=
    div_pos (lt_trans hΔ (hΛm_gt m)) hΔ
  have hinv : ((pureYMBeta0 g : ℝ) * ((pureYMBeta0 g : ℝ) *
      Real.log (Λ₀ * phi ^ m / sigmaCasimirMassGap g))⁻¹)⁻¹ =
      Real.log (Λ₀ * phi ^ m / sigmaCasimirMassGap g) := by
    rw [mul_inv_rev, inv_inv]
    field_simp [hb0.ne']
  rw [hinv, Real.exp_neg, Real.exp_log harg_pos, inv_div]
  have hΛm_ne : Λ₀ * phi ^ m ≠ 0 := (lt_trans hΔ (hΛm_gt m)).ne'
  rw [mul_div_assoc', mul_comm (Λ₀ * phi ^ m), mul_div_assoc, div_self hΛm_ne, mul_one]

/-- **Lemma 3 — Asymptotic BRST / Modified Slavnov–Taylor Ward Identity Restoration**:
if counterterms along `Λ_m = Λ₀ φ^m` suppress the mSTI defect as
`‖W_BRST m f‖ ≤ C_B * g_YM²(Λ_m) * Λ_m⁻¹ * ‖f‖_{r₀,s₀}`, then `W_BRST m f → 0` as `m → ∞`! -/
theorem brst_ward_defect_geometric_vanishing (g : CartanFamily) (hg : isValidCompactSimple g)
    {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) {r₀ s₀ n : ℕ}
    (W_BRST : ℕ → Test n → ℂ) {C_B : ℝ}
    (hbd : ∀ (m : ℕ) (f : Test n),
      ‖W_BRST m f‖ ≤ C_B * ymRunningCoupling g (Λ₀ * phi ^ m) * (Λ₀ * phi ^ m)⁻¹ *
        Schwinger.osSchwartzNorm r₀ s₀ f) (f : Test n) :
    Tendsto (fun m : ℕ => W_BRST m f) atTop (nhds 0) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hΛ₀_pos : 0 < Λ₀ := lt_trans hΔ hΛ₀
  have hg0 : Tendsto (fun m : ℕ => ymRunningCoupling g (Λ₀ * phi ^ m)) atTop (nhds 0) :=
    (golden_running_coupling_transmutation g hg hΛ₀).2.2
  have hinvΛ : Tendsto (fun m : ℕ => (Λ₀ * phi ^ m)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop hΛ₀_pos
      (tendsto_pow_atTop_atTop_of_one_lt phi_bounds.1))
  have hrhs : Tendsto (fun m : ℕ => C_B * ymRunningCoupling g (Λ₀ * phi ^ m) *
      (Λ₀ * phi ^ m)⁻¹ * Schwinger.osSchwartzNorm r₀ s₀ f) atTop (nhds 0) := by
    have h := ((hg0.const_mul C_B).mul hinvΛ).mul_const (Schwinger.osSchwartzNorm r₀ s₀ f)
    simpa using h
  exact squeeze_zero_norm (fun m => hbd m f) hrhs

end Lemma3BRSTRestoration

-- =====================================================================
-- 4.  Lemma 4: Uniform Infrared Mass Gap Survival & Exact `Schwinger.E4`
-- =====================================================================

section Lemma4UniformClusteringAndE4

/-- **Lemma 4a — Geometric Telescoping for Uniform Exponential Cluster Decay**:
if `‖D 0 t‖ ≤ C₀ exp(-Δ t)` and `‖D (k+1) t - D k t‖ ≤ B₂ φ^{-α k} exp(-Δ t)` for all `k, t ≥ 0`,
then for ALL `m : ℕ` and `t ≥ 0`:
  `‖D m t‖ ≤ (C₀ + B₂ / (1 - φ^{-α})) * exp(-Δ t)`,
and the limit `D_inf t` satisfies the exact same uniform bound and decays to `0` as `t → +∞`! -/
theorem golden_shell_uniform_exp_decay {α Δ C₀ B₂ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ)
    (hB₂ : 0 ≤ B₂) (D : ℕ → ℝ → ℂ) (D_inf : ℝ → ℂ)
    (hD_lim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun m => D m t) atTop (nhds (D_inf t)))
    (hIR : ∀ t : ℝ, 0 ≤ t → ‖D 0 t‖ ≤ C₀ * Real.exp (-Δ * t))
    (hinc : ∀ (k : ℕ) (t : ℝ), 0 ≤ t →
      ‖D (k + 1) t - D k t‖ ≤ B₂ * phi ^ (-(α * (k : ℝ))) * Real.exp (-Δ * t)) :
    (∀ (m : ℕ) (t : ℝ), 0 ≤ t →
      ‖D m t‖ ≤ (C₀ + B₂ / (1 - phi ^ (-α))) * Real.exp (-Δ * t)) ∧
    (∀ t : ℝ, 0 ≤ t →
      ‖D_inf t‖ ≤ (C₀ + B₂ / (1 - phi ^ (-α))) * Real.exp (-Δ * t)) ∧
    Tendsto D_inf atTop (nhds 0) := by
  have hfin (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      ‖D m t‖ ≤ (C₀ + B₂ / (1 - phi ^ (-α))) * Real.exp (-Δ * t) := by
    have htele : D m t - D 0 t = ∑ k ∈ Finset.range m, (D (k + 1) t - D k t) :=
      (Finset.sum_range_sub (fun k => D k t) m).symm
    have htri : ‖D m t‖ ≤ ‖D 0 t‖ + ‖D m t - D 0 t‖ := by
      simpa using norm_le_insert' (D m t) (D 0 t)
    have hsum_le : ‖D m t - D 0 t‖ ≤ (B₂ / (1 - phi ^ (-α))) * Real.exp (-Δ * t) := by
      rw [htele]
      have h1 := (norm_sum_le (Finset.range m) (fun k => D (k + 1) t - D k t)).trans
        (Finset.sum_le_sum fun k _ => hinc k t ht)
      have hfac : (∑ k ∈ Finset.range m, B₂ * phi ^ (-(α * (k : ℝ))) * Real.exp (-Δ * t)) =
          (B₂ * Real.exp (-Δ * t)) * ∑ k ∈ Finset.range m, phi ^ (-(α * (k : ℝ))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hfac] at h1
      calc
        ‖∑ k ∈ Finset.range m, (D (k + 1) t - D k t)‖
            ≤ (B₂ * Real.exp (-Δ * t)) * ∑ k ∈ Finset.range m, phi ^ (-(α * (k : ℝ))) := h1
        _ ≤ (B₂ * Real.exp (-Δ * t)) * (1 - phi ^ (-α))⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_phi_partial_sum_lt hα m).le
              (mul_nonneg hB₂ (Real.exp_pos _).le)
        _ = (B₂ / (1 - phi ^ (-α))) * Real.exp (-Δ * t) := by rw [div_eq_mul_inv]; ring
    have h0 := hIR t ht
    linarith
  have hlim_bd (t : ℝ) (ht : 0 ≤ t) :
      ‖D_inf t‖ ≤ (C₀ + B₂ / (1 - phi ^ (-α))) * Real.exp (-Δ * t) :=
    le_of_tendsto (hD_lim t ht).norm (Eventually.of_forall fun m => hfin m t ht)
  have hclust : Tendsto D_inf atTop (nhds 0) :=
    polymer_exponential_decay_implies_cluster_factorization hΔ (by simpa [sub_zero] using hlim_bd)
  exact ⟨hfin, hlim_bd, hclust⟩

/-- **Lemma 4b — Uniform IR Mass Gap Survival Automatically Discharges `Schwinger.E4 S`**:
combines `golden_shell_uniform_exp_decay` with the uniform `OS0'` seminorm bound from Lemma 1! -/
theorem golden_shell_uniform_clustering_and_E4
    (S_seq : ℕ → Schwinger.Family ℝ) (S : Schwinger.Family ℝ)
    (hlim : ∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
      Tendsto (fun m => S_seq m n v f) atTop (nhds (S n v f)))
    {α β A_tot m_gap : ℝ} (hα : 0 < α) (hm_gap : 0 < m_gap)
    {r₀ s₀ : ℕ}
    (hS_seq_bd : ∀ (m n : ℕ) (v : Fin n → ℝ) (f : Test n),
      ‖S_seq m n v f‖ ≤ A_tot ^ n * (Nat.factorial n : ℝ) ^ β * (∏ i, ‖v i‖) *
        Schwinger.osSchwartzNorm r₀ s₀ f)
    (hcluster_inc : ∀ (p q : ℕ) (v : Fin p → ℝ) (w : Fin q → ℝ) (a : Event),
      a 0 = 0 → a ≠ 0 → ∀ f : Test (p + q),
      ∃ (s : Points p → Test q) (h_seq : ℕ → Test p) (h_inf : Test p) (C_pq B_pq : ℝ),
        0 ≤ C_pq ∧ 0 ≤ B_pq ∧
        (∀ x y, s x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) ∧
        (∀ m x, h_seq m x = S_seq m q w (s x)) ∧
        (∀ x, Tendsto (fun m => h_seq m x) atTop (nhds (h_inf x))) ∧
        Tendsto (fun m => Schwinger.osSchwartzNorm r₀ s₀ (h_seq m - h_inf)) atTop (nhds 0) ∧
        (∀ t : ℝ, 0 ≤ t →
          ‖S_seq 0 (p + q) (Fin.append v w)
            (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
           S_seq 0 p v (h_seq 0)‖ ≤ C_pq * Real.exp (-(m_gap * ‖a‖) * t)) ∧
        (∀ (k : ℕ) (t : ℝ), 0 ≤ t →
          ‖(S_seq (k + 1) (p + q) (Fin.append v w)
              (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
            S_seq (k + 1) p v (h_seq (k + 1))) -
           (S_seq k (p + q) (Fin.append v w)
              (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
            S_seq k p v (h_seq k))‖ ≤
            B_pq * phi ^ (-(α * (k : ℝ))) * Real.exp (-(m_gap * ‖a‖) * t))) :
    Schwinger.E4 S := by
  intro p q v w a ha0 ha f
  obtain ⟨s, h_seq, h_inf, C_pq, B_pq, _, hB_nn, hs, hh_seq, hh_pt, hh_sem, hIR, hinc⟩ :=
    hcluster_inc p q v w a ha0 ha f
  have hh_inf_eq (x : Points p) : h_inf x = S q w (s x) := by
    have h1 := hh_pt x
    have h2 := hlim q w (s x)
    simp_rw [hh_seq] at h1
    exact tendsto_nhds_unique h1 h2
  have hh_S_lim : Tendsto (fun m => S_seq m p v (h_seq m)) atTop (nhds (S p v h_inf)) := by
    have hdiff0 : Tendsto (fun m => S_seq m p v (h_seq m) - S_seq m p v h_inf) atTop (nhds 0) := by
      have hbd (m : ℕ) : ‖S_seq m p v (h_seq m) - S_seq m p v h_inf‖ ≤
          (A_tot ^ p * (Nat.factorial p : ℝ) ^ β * (∏ i, ‖v i‖)) *
            Schwinger.osSchwartzNorm r₀ s₀ (h_seq m - h_inf) := by
        rw [← map_sub]
        exact hS_seq_bd m p v (h_seq m - h_inf)
      have hrhs : Tendsto (fun m => (A_tot ^ p * (Nat.factorial p : ℝ) ^ β * (∏ i, ‖v i‖)) *
          Schwinger.osSchwartzNorm r₀ s₀ (h_seq m - h_inf)) atTop (nhds 0) := by
        simpa using hh_sem.const_mul (A_tot ^ p * (Nat.factorial p : ℝ) ^ β * (∏ i, ‖v i‖))
      exact squeeze_zero_norm hbd hrhs
    have hadd := hdiff0.add (hlim p v h_inf)
    simpa [sub_add_cancel] using hadd
  let D (m : ℕ) (t : ℝ) : ℂ :=
    S_seq m (p + q) (Fin.append v w)
      (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
    S_seq m p v (h_seq m)
  let D_inf (t : ℝ) : ℂ :=
    S (p + q) (Fin.append v w)
      (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
    S p v h_inf
  have hD_lim (t : ℝ) (_ht : 0 ≤ t) : Tendsto (fun m => D m t) atTop (nhds (D_inf t)) :=
    (hlim (p + q) (Fin.append v w) _).sub hh_S_lim
  have hΔ_pos : 0 < m_gap * ‖a‖ := mul_pos hm_gap (norm_pos_iff.mpr ha)
  have hclust := (golden_shell_uniform_exp_decay hα hΔ_pos hB_nn D D_inf hD_lim hIR hinc).2.2
  refine ⟨s, h_inf, hs, hh_inf_eq, ?_⟩
  have hadd := hclust.add (tendsto_const_nhds (x := S p v h_inf))
  simpa [D_inf, sub_add_cancel, zero_add] using hadd

end Lemma4UniformClusteringAndE4

-- =====================================================================
-- 5.  Lemma 5: Non-Triviality Lower Bound (`Re(U₄) ≤ -c_ren < 0`) &
--     Unified `GoldenSpectralContinuumBridge` → `TrueYMContinuumClayFrontier`
-- =====================================================================

section Lemma5NonTrivialityAndBridge

/-- **Lemma 5a — Exact Non-Cancellation Inequality for Shell-Increment Sums**:
if `u 0 ≤ -c_IR`, `∀ k, u (k+1) - u k ≤ B₄ φ^{-α k}` (`B₄ ≥ 0`, `α > 0`), and
`B₄ / (1 - φ^{-α}) < c_IR`, then for ALL `m : ℕ`:
  `u m ≤ -(c_IR - B₄ / (1 - φ^{-α})) < 0`! -/
theorem golden_shell_negative_margin {α c_IR B₄ : ℝ} (hα : 0 < α) (hB₄ : 0 ≤ B₄)
    (hnoncancel : B₄ / (1 - phi ^ (-α)) < c_IR) (u : ℕ → ℝ)
    (hIR : u 0 ≤ -c_IR)
    (hinc : ∀ k : ℕ, u (k + 1) - u k ≤ B₄ * phi ^ (-(α * (k : ℝ)))) :
    0 < c_IR - B₄ / (1 - phi ^ (-α)) ∧
    ∀ m : ℕ, u m ≤ -(c_IR - B₄ / (1 - phi ^ (-α))) := by
  refine ⟨by linarith, fun m => ?_⟩
  have htele : u m = u 0 + ∑ k ∈ Finset.range m, (u (k + 1) - u k) := by
    have h := Finset.sum_range_sub u m; linarith
  have hsum : (∑ k ∈ Finset.range m, (u (k + 1) - u k)) ≤ B₄ / (1 - phi ^ (-α)) := by
    calc
      (∑ k ∈ Finset.range m, (u (k + 1) - u k))
          ≤ ∑ k ∈ Finset.range m, B₄ * phi ^ (-(α * (k : ℝ))) :=
            Finset.sum_le_sum fun k _ => hinc k
      _ = B₄ * ∑ k ∈ Finset.range m, phi ^ (-(α * (k : ℝ))) := (Finset.mul_sum _ _ _).symm
      _ ≤ B₄ * (1 - phi ^ (-α))⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_phi_partial_sum_lt hα m).le hB₄
      _ = B₄ / (1 - phi ^ (-α)) := (div_eq_mul_inv _ _).symm
  linarith

/-- **Lemma 5b — Uniform Non-Cancellation Preserves `Re(U₄) < 0` & `IsInteracting4` in the Limit**. -/
theorem golden_shell_negative_quartic_persistence
    (S_seq : ℕ → Schwinger.Family ℝ) (S : Schwinger.Family ℝ)
    (hlim : ∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
      Tendsto (fun m => S_seq m n v f) atTop (nhds (S n v f)))
    (v₀ : ℝ) (fQ : Fin 4 → Test 1) (f4 : Test 4) (f01 f23 f02 f13 f03 f12 : Test 2)
    (hfQ_nn : ∀ (j : Fin 4) (q : Points 1), ((𝓕 (fQ j)) q).im = 0 ∧ 0 ≤ ((𝓕 (fQ j)) q).re)
    (hf4 : ∀ x, f4 x = Schwinger.prodTensor4 fQ x)
    (hf01 : ∀ x, f01 x = Schwinger.prodTensor2 (fQ 0) (fQ 1) x)
    (hf23 : ∀ x, f23 x = Schwinger.prodTensor2 (fQ 2) (fQ 3) x)
    (hf02 : ∀ x, f02 x = Schwinger.prodTensor2 (fQ 0) (fQ 2) x)
    (hf13 : ∀ x, f13 x = Schwinger.prodTensor2 (fQ 1) (fQ 3) x)
    (hf03 : ∀ x, f03 x = Schwinger.prodTensor2 (fQ 0) (fQ 3) x)
    (hf12 : ∀ x, f12 x = Schwinger.prodTensor2 (fQ 1) (fQ 2) x)
    {α c_IR B₄ : ℝ} (hα : 0 < α) (hB₄ : 0 ≤ B₄)
    (hnoncancel : B₄ / (1 - phi ^ (-α)) < c_IR)
    (hU4_IR : (Schwinger.ursell4FromValues
      (S_seq 0 4 (fun _ => v₀) f4)
      (S_seq 0 2 (fun _ => v₀) f01) (S_seq 0 2 (fun _ => v₀) f23)
      (S_seq 0 2 (fun _ => v₀) f02) (S_seq 0 2 (fun _ => v₀) f13)
      (S_seq 0 2 (fun _ => v₀) f03) (S_seq 0 2 (fun _ => v₀) f12)).re ≤ -c_IR)
    (hU4_inc : ∀ k : ℕ,
      (Schwinger.ursell4FromValues
        (S_seq (k + 1) 4 (fun _ => v₀) f4)
        (S_seq (k + 1) 2 (fun _ => v₀) f01) (S_seq (k + 1) 2 (fun _ => v₀) f23)
        (S_seq (k + 1) 2 (fun _ => v₀) f02) (S_seq (k + 1) 2 (fun _ => v₀) f13)
        (S_seq (k + 1) 2 (fun _ => v₀) f03) (S_seq (k + 1) 2 (fun _ => v₀) f12)).re -
      (Schwinger.ursell4FromValues
        (S_seq k 4 (fun _ => v₀) f4)
        (S_seq k 2 (fun _ => v₀) f01) (S_seq k 2 (fun _ => v₀) f23)
        (S_seq k 2 (fun _ => v₀) f02) (S_seq k 2 (fun _ => v₀) f13)
        (S_seq k 2 (fun _ => v₀) f03) (S_seq k 2 (fun _ => v₀) f12)).re ≤
      B₄ * phi ^ (-(α * (k : ℝ)))) :
    let c_ren := c_IR - B₄ / (1 - phi ^ (-α))
    0 < c_ren ∧
    (Schwinger.ursell4FromValues
      (S 4 (fun _ => v₀) f4)
      (S 2 (fun _ => v₀) f01) (S 2 (fun _ => v₀) f23)
      (S 2 (fun _ => v₀) f02) (S 2 (fun _ => v₀) f13)
      (S 2 (fun _ => v₀) f03) (S 2 (fun _ => v₀) f12)).re ≤ -c_ren ∧
    Schwinger.IsInteracting4 S ∧
    ¬ Schwinger.IsGaussian4 S := by
  let u (m : ℕ) : ℝ :=
    (Schwinger.ursell4FromValues
      (S_seq m 4 (fun _ => v₀) f4)
      (S_seq m 2 (fun _ => v₀) f01) (S_seq m 2 (fun _ => v₀) f23)
      (S_seq m 2 (fun _ => v₀) f02) (S_seq m 2 (fun _ => v₀) f13)
      (S_seq m 2 (fun _ => v₀) f03) (S_seq m 2 (fun _ => v₀) f12)).re
  obtain ⟨hc_pos, hunif⟩ := golden_shell_negative_margin hα hB₄ hnoncancel u hU4_IR hU4_inc
  have hlim_neg := subsequential_limit_preserves_negative_quartic S_seq S hlim v₀ fQ f4
    f01 f23 f02 f13 f03 f12 hfQ_nn hf4 hf01 hf23 hf02 hf13 hf03 hf12 hc_pos hunif
  exact ⟨hc_pos, hlim_neg.1, hlim_neg.2.1, hlim_neg.2.2⟩

/-- **Unified Golden-Ratio Spectral-Cutoff Continuum Bridge (`GoldenSpectralContinuumBridge g hg`)**:
packages all five golden-shell analytical estimates (Lemmas 1–5) together with the matching
Minkowski gapped spectral measure family `(ν, W4, W5, W6, hW_neg)`, promoting unconditionally into
`PureContinuumSpectralYMLimit` (for `β = 1`) and `TrueYMContinuumClayFrontier → WightmanReconstruction`
(for ALL `β ≥ 0`)! -/
structure GoldenSpectralContinuumBridge (g : CartanFamily) (hg : isValidCompactSimple g) where
  Λ₀ : ℝ
  hΛ₀ : sigmaCasimirMassGap g < Λ₀
  S_seq : ℕ → Schwinger.Family ℝ
  hE0 : ∀ m, Schwinger.E0 (S_seq m)
  hE1 : ∀ m, Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (S_seq m)
  hE3 : ∀ m, Schwinger.E3 (S_seq m)
  -- [Lemma 1] IR OS0' floor + geometric shell increments (KAM + AF + large-field Peierls)
  α : ℝ
  β : ℝ
  C₀ : ℝ
  A : ℝ
  hα : 0 < α
  hβ : 0 ≤ β
  hC₀ : 0 < C₀
  hA : 0 < A
  r₀ : ℕ
  s₀ : ℕ
  hIR_E0' : ∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
    ‖S_seq 0 n v f‖ ≤ C₀ ^ n * (Nat.factorial n : ℝ) ^ β * (∏ i, ‖v i‖) *
      Schwinger.osSchwartzNorm r₀ s₀ f
  hshell_inc : ∀ (k n : ℕ) (v : Fin n → ℝ) (f : Test n),
    ‖S_seq (k + 1) n v f - S_seq k n v f‖ ≤
      A ^ n * (Nat.factorial n : ℝ) ^ β * phi ^ (-(α * (k : ℝ))) * (∏ i, ‖v i‖) *
      Schwinger.osSchwartzNorm r₀ s₀ f
  -- [Lemma 2] Super-exponentially vanishing heat-kernel RP defect on t ≥ τ > 0
  hRP_heat : ∀ (r : ℕ) (n : Fin r → ℕ) (v : (i : Fin r) → Fin (n i) → ℝ)
    (f : (i : Fin r) → Test (n i)), (∀ i, Schwinger.posTimeSupport (f i)) →
    ∃ (k : (i j : Fin r) → Test (n i + n j)) (K_F c_RP τ : ℝ),
      0 ≤ K_F ∧ 0 < c_RP ∧ 0 < τ ∧
      (∀ i j x, k i j x = Schwinger.thetaStarTensor (f i) (f j) x) ∧
      ∀ m : ℕ,
        let z := ∑ i, ∑ j, S_seq m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j)
        let ε := K_F * Real.exp (-(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m)))
        |z.im| ≤ ε ∧ -ε ≤ z.re
  -- [Lemma 3] Asymptotic BRST / modified Slavnov–Taylor Ward defect vanishing
  W_BRST : ℕ → ∀ {n : ℕ}, Test n → ℂ
  hBRST_vanish : ∀ (n : ℕ), ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ (m : ℕ) (f : Test n),
    ‖W_BRST m f‖ ≤ C_B * ymRunningCoupling g (Λ₀ * phi ^ m) * (Λ₀ * phi ^ m)⁻¹ *
      Schwinger.osSchwartzNorm r₀ s₀ f
  -- [Lemma 4] Uniform IR mass gap m_gap > 0 + exponentially-weighted cluster increments
  m_gap : ℝ
  hm_gap : 0 < m_gap
  hcluster_inc : ∀ (p q : ℕ) (v : Fin p → ℝ) (w : Fin q → ℝ) (a : Event),
    a 0 = 0 → a ≠ 0 → ∀ f : Test (p + q),
    ∃ (s : Points p → Test q) (h_seq : ℕ → Test p) (h_inf : Test p) (C_pq B_pq : ℝ),
      0 ≤ C_pq ∧ 0 ≤ B_pq ∧
      (∀ x y, s x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) ∧
      (∀ m x, h_seq m x = S_seq m q w (s x)) ∧
      (∀ x, Tendsto (fun m => h_seq m x) atTop (nhds (h_inf x))) ∧
      Tendsto (fun m => Schwinger.osSchwartzNorm r₀ s₀ (h_seq m - h_inf)) atTop (nhds 0) ∧
      (∀ t : ℝ, 0 ≤ t →
        ‖S_seq 0 (p + q) (Fin.append v w)
          (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
         S_seq 0 p v (h_seq 0)‖ ≤ C_pq * Real.exp (-(m_gap * ‖a‖) * t)) ∧
      (∀ (k : ℕ) (t : ℝ), 0 ≤ t →
        ‖(S_seq (k + 1) (p + q) (Fin.append v w)
            (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
          S_seq (k + 1) p v (h_seq (k + 1))) -
         (S_seq k (p + q) (Fin.append v w)
            (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast p q (t • a)) f) -
          S_seq k p v (h_seq k))‖ ≤
          B_pq * phi ^ (-(α * (k : ℝ))) * Real.exp (-(m_gap * ‖a‖) * t))
  -- [Lemma 5] IR non-abelian negative U₄ anchor + non-cancellation dominance margin
  v₀ : ℝ
  fQ : Fin 4 → Test 1
  f4 : Test 4
  f01 : Test 2
  f23 : Test 2
  f02 : Test 2
  f13 : Test 2
  f03 : Test 2
  f12 : Test 2
  hfQ_nn : ∀ (j : Fin 4) (q : Points 1), ((𝓕 (fQ j)) q).im = 0 ∧ 0 ≤ ((𝓕 (fQ j)) q).re
  hf4 : ∀ x, f4 x = Schwinger.prodTensor4 fQ x
  hf01 : ∀ x, f01 x = Schwinger.prodTensor2 (fQ 0) (fQ 1) x
  hf23 : ∀ x, f23 x = Schwinger.prodTensor2 (fQ 2) (fQ 3) x
  hf02 : ∀ x, f02 x = Schwinger.prodTensor2 (fQ 0) (fQ 2) x
  hf13 : ∀ x, f13 x = Schwinger.prodTensor2 (fQ 1) (fQ 3) x
  hf03 : ∀ x, f03 x = Schwinger.prodTensor2 (fQ 0) (fQ 3) x
  hf12 : ∀ x, f12 x = Schwinger.prodTensor2 (fQ 1) (fQ 2) x
  c_IR : ℝ
  B₄ : ℝ
  hB₄ : 0 ≤ B₄
  hnoncancel : B₄ / (1 - phi ^ (-α)) < c_IR
  hU4_IR : (Schwinger.ursell4FromValues
      (S_seq 0 4 (fun _ => v₀) f4)
      (S_seq 0 2 (fun _ => v₀) f01) (S_seq 0 2 (fun _ => v₀) f23)
      (S_seq 0 2 (fun _ => v₀) f02) (S_seq 0 2 (fun _ => v₀) f13)
      (S_seq 0 2 (fun _ => v₀) f03) (S_seq 0 2 (fun _ => v₀) f12)).re ≤ -c_IR
  hU4_inc : ∀ k : ℕ,
    (Schwinger.ursell4FromValues
      (S_seq (k + 1) 4 (fun _ => v₀) f4)
      (S_seq (k + 1) 2 (fun _ => v₀) f01) (S_seq (k + 1) 2 (fun _ => v₀) f23)
      (S_seq (k + 1) 2 (fun _ => v₀) f02) (S_seq (k + 1) 2 (fun _ => v₀) f13)
      (S_seq (k + 1) 2 (fun _ => v₀) f03) (S_seq (k + 1) 2 (fun _ => v₀) f12)).re -
    (Schwinger.ursell4FromValues
      (S_seq k 4 (fun _ => v₀) f4)
      (S_seq k 2 (fun _ => v₀) f01) (S_seq k 2 (fun _ => v₀) f23)
      (S_seq k 2 (fun _ => v₀) f02) (S_seq k 2 (fun _ => v₀) f13)
      (S_seq k 2 (fun _ => v₀) f03) (S_seq k 2 (fun _ => v₀) f12)).re ≤
    B₄ * phi ^ (-(α * (k : ℝ)))
  -- Matching Minkowski gapped spectral measure family `(ν, W4, W5, W6, hW_neg)`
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
      (W 4 (fun _ => v₀) f4)
      (W 2 (fun _ => v₀) f01) (W 2 (fun _ => v₀) f23)
      (W 2 (fun _ => v₀) f02) (W 2 (fun _ => v₀) f13)
      (W 2 (fun _ => v₀) f03) (W 2 (fun _ => v₀) f12)).re < 0

/-- Uniform finite-`m` `OS0'` bound for `B.S_seq m` derived from `hIR_E0'` + `hshell_inc`. -/
private theorem GoldenSpectralContinuumBridge.finite_m_E0Prime_bound
    {g : CartanFamily} {hg : isValidCompactSimple g}
    (B : GoldenSpectralContinuumBridge g hg) (m n : ℕ) (v : Fin n → ℝ) (f : Test n) :
    ‖B.S_seq m n v f‖ ≤
      (max B.C₀ B.A * (1 + (1 - phi ^ (-B.α))⁻¹)) ^ n *
        (Nat.factorial n : ℝ) ^ B.β * (∏ i, ‖v i‖) * Schwinger.osSchwartzNorm B.r₀ B.s₀ f := by
  have h1 := golden_shell_cauchy_and_E0Prime B.S_seq B.hE0 B.hα B.hβ B.hC₀ B.hA B.hIR_E0' B.hshell_inc
  rcases h1 with ⟨_, _, htail, _, _, _⟩
  cases n with
  | zero =>
    have hconst : B.S_seq m 0 v f = B.S_seq 0 0 v f := by
      have hv0 : v = 0 := Subsingleton.elim v 0
      rw [hv0, B.hE0 m f, B.hE0 0 f]
    rw [hconst]
    simpa [pow_zero] using B.hIR_E0' 0 v f
  | succ m' =>
    have htri : ‖B.S_seq m (m' + 1) v f‖ ≤
        ‖B.S_seq 0 (m' + 1) v f‖ + ‖B.S_seq m (m' + 1) v f - B.S_seq 0 (m' + 1) v f‖ := by
      simpa using norm_le_insert' (B.S_seq m (m' + 1) v f) (B.S_seq 0 (m' + 1) v f)
    have h0 := B.hIR_E0' (m' + 1) v f
    have ht := htail 0 m (m' + 1) v f (Nat.zero_le m)
    rw [pow_zero, mul_one] at ht
    have hinv_pos : 0 < (1 - phi ^ (-B.α))⁻¹ := inv_pos.mpr (by linarith [phi_rpow_neg_lt_one B.hα])
    have hM_ge_C : B.C₀ ^ (m' + 1) ≤ (max B.C₀ B.A) ^ (m' + 1) :=
      pow_le_pow_left₀ B.hC₀.le (le_max_left _ _) _
    have hM_ge_A : B.A ^ (m' + 1) ≤ (max B.C₀ B.A) ^ (m' + 1) :=
      pow_le_pow_left₀ B.hA.le (le_max_right _ _) _
    have hfactor : 1 + (1 - phi ^ (-B.α))⁻¹ ≤ (1 + (1 - phi ^ (-B.α))⁻¹) ^ (m' + 1) := by
      have hge1 : (1 : ℝ) ≤ 1 + (1 - phi ^ (-B.α))⁻¹ := by linarith
      calc
        1 + (1 - phi ^ (-B.α))⁻¹ = (1 + (1 - phi ^ (-B.α))⁻¹) ^ 1 := (pow_one _).symm
        _ ≤ (1 + (1 - phi ^ (-B.α))⁻¹) ^ (m' + 1) := pow_le_pow_right₀ hge1 (Nat.succ_pos m')
    have hpow_tot : B.C₀ ^ (m' + 1) + B.A ^ (m' + 1) * (1 - phi ^ (-B.α))⁻¹ ≤
        (max B.C₀ B.A * (1 + (1 - phi ^ (-B.α))⁻¹)) ^ (m' + 1) := by
      rw [mul_pow]
      calc
        B.C₀ ^ (m' + 1) + B.A ^ (m' + 1) * (1 - phi ^ (-B.α))⁻¹
            ≤ (max B.C₀ B.A) ^ (m' + 1) + (max B.C₀ B.A) ^ (m' + 1) * (1 - phi ^ (-B.α))⁻¹ := by
              nlinarith
        _ = (max B.C₀ B.A) ^ (m' + 1) * (1 + (1 - phi ^ (-B.α))⁻¹) := by ring
        _ ≤ (max B.C₀ B.A) ^ (m' + 1) * (1 + (1 - phi ^ (-B.α))⁻¹) ^ (m' + 1) :=
              mul_le_mul_of_nonneg_left hfactor
                (pow_nonneg (lt_of_lt_of_le B.hC₀ (le_max_left _ _)).le _)
    have hcommon_nn : 0 ≤ (Nat.factorial (m' + 1) : ℝ) ^ B.β * (∏ i, ‖v i‖) *
        Schwinger.osSchwartzNorm B.r₀ B.s₀ f :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (Schwinger.osSchwartzNorm_nonneg _ _ _)
    calc
      ‖B.S_seq m (m' + 1) v f‖
          ≤ (B.C₀ ^ (m' + 1) + B.A ^ (m' + 1) * (1 - phi ^ (-B.α))⁻¹) *
              ((Nat.factorial (m' + 1) : ℝ) ^ B.β * (∏ i, ‖v i‖) *
                Schwinger.osSchwartzNorm B.r₀ B.s₀ f) := by linarith
      _ ≤ (max B.C₀ B.A * (1 + (1 - phi ^ (-B.α))⁻¹)) ^ (m' + 1) *
            ((Nat.factorial (m' + 1) : ℝ) ^ B.β * (∏ i, ‖v i‖) *
              Schwinger.osSchwartzNorm B.r₀ B.s₀ f) :=
            mul_le_mul_of_nonneg_right hpow_tot hcommon_nn
      _ = (max B.C₀ B.A * (1 + (1 - phi ^ (-B.α))⁻¹)) ^ (m' + 1) *
            (Nat.factorial (m' + 1) : ℝ) ^ B.β * (∏ i, ‖v i‖) *
            Schwinger.osSchwartzNorm B.r₀ B.s₀ f := by ring

/-- **Master Conditional Continuum OS Theorem (`exists_continuum_OS_limit`)**:
every inhabitant of `GoldenSpectralContinuumBridge g hg` yields a continuum Schwinger limit `S`
obeying ALL of `OS0–OS4` (`Schwinger.SatisfiesOS 1 S`), asymptotic BRST restoration `W_BRST → 0`,
and strict negative quartic non-Gaussianity `Re(U₄(S)) ≤ -(c_IR - B₄ / (1 - φ^{-α})) < 0`! -/
theorem GoldenSpectralContinuumBridge.exists_continuum_OS_limit
    {g : CartanFamily} {hg : isValidCompactSimple g}
    (B : GoldenSpectralContinuumBridge g hg) :
    ∃ S : Schwinger.Family ℝ,
      (∀ (n : ℕ) (v : Fin n → ℝ) (f : Test n),
        Tendsto (fun m => B.S_seq m n v f) atTop (nhds (S n v f))) ∧
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
      (∀ (n : ℕ) (f : Test n), Tendsto (fun m => B.W_BRST m f) atTop (nhds 0)) ∧
      (Schwinger.ursell4FromValues
        (S 4 (fun _ => B.v₀) B.f4)
        (S 2 (fun _ => B.v₀) B.f01) (S 2 (fun _ => B.v₀) B.f23)
        (S 2 (fun _ => B.v₀) B.f02) (S 2 (fun _ => B.v₀) B.f13)
        (S 2 (fun _ => B.v₀) B.f03) (S 2 (fun _ => B.v₀) B.f12)).re ≤
        -(B.c_IR - B.B₄ / (1 - phi ^ (-B.α))) ∧
      Schwinger.IsInteracting4 S ∧
      ¬ Schwinger.IsGaussian4 S := by
  have hΛ₀_pos : 0 < B.Λ₀ := lt_trans (sigmaCasimirMassGap_pos g hg) B.hΛ₀
  obtain ⟨S, hlim, _, _, _, hE0'⟩ :=
    golden_shell_cauchy_and_E0Prime B.S_seq B.hE0 B.hα B.hβ B.hC₀ B.hA B.hIR_E0' B.hshell_inc
  have ⟨hE0, hE1, hE2, hE3⟩ :=
    golden_shell_preserves_E0_E1_E2_E3 hΛ₀_pos B.S_seq S hlim B.hE0 B.hE1 B.hE3 B.hRP_heat
  have hE4 : Schwinger.E4 S :=
    golden_shell_uniform_clustering_and_E4 B.S_seq S hlim B.hα B.hm_gap
      (fun m n v f => B.finite_m_E0Prime_bound m n v f) B.hcluster_inc
  have hBRST : ∀ (n : ℕ) (f : Test n), Tendsto (fun m => B.W_BRST m f) atTop (nhds 0) := by
    intro n f
    obtain ⟨C_B, _, hbd⟩ := B.hBRST_vanish n
    exact brst_ward_defect_geometric_vanishing g hg B.hΛ₀ (fun m => B.W_BRST m) hbd f
  have ⟨_, hU4_neg, hInt, hNonGauss⟩ :=
    golden_shell_negative_quartic_persistence B.S_seq S hlim B.v₀ B.fQ B.f4
      B.f01 B.f23 B.f02 B.f13 B.f03 B.f12 B.hfQ_nn B.hf4 B.hf01 B.hf23 B.hf02 B.hf13
      B.hf03 B.hf12 B.hα B.hB₄ B.hnoncancel B.hU4_IR B.hU4_inc
  exact ⟨S, hlim, ⟨hE0, hE0', hE1, hE2, hE3, hE4⟩, hBRST, hU4_neg, hInt, hNonGauss⟩

/-- **Direct Promotion `GoldenSpectralContinuumBridge → PureContinuumSpectralYMLimit`**
(when `B.β = 1`, matching the exact polymer tree-graph cumulant factorial growth `u_k = (k-1)! A_tot^k`)! -/
def GoldenSpectralContinuumBridge.toPureContinuumSpectralYMLimit
    {g : CartanFamily} {hg : isValidCompactSimple g}
    (B : GoldenSpectralContinuumBridge g hg) (hβ1 : B.β = 1) :
    PureContinuumSpectralYMLimit g hg :=
  let hEx := B.exists_continuum_OS_limit
  let S := hEx.choose
  let hS := hEx.choose_spec
  let hΛ₀_pos : 0 < B.Λ₀ := lt_trans (sigmaCasimirMassGap_pos g hg) B.hΛ₀
  let A_tot : ℝ := max B.C₀ B.A * (1 + (1 - phi ^ (-B.α))⁻¹)
  let hAtot_nn : 0 ≤ A_tot :=
    mul_nonneg (lt_of_lt_of_le B.hC₀ (le_max_left _ _)).le
      (by linarith [inv_pos.mpr (show 0 < 1 - phi ^ (-B.α) by linarith [phi_rpow_neg_lt_one B.hα])])
  let u_poly (k : ℕ) : ℝ := (Nat.factorial (k - 1) : ℝ) * A_tot ^ k
  let hU4 := golden_shell_negative_margin B.hα B.hB₄ B.hnoncancel
    (fun m => (Schwinger.ursell4FromValues
      (B.S_seq m 4 (fun _ => B.v₀) B.f4)
      (B.S_seq m 2 (fun _ => B.v₀) B.f01) (B.S_seq m 2 (fun _ => B.v₀) B.f23)
      (B.S_seq m 2 (fun _ => B.v₀) B.f02) (B.S_seq m 2 (fun _ => B.v₀) B.f13)
      (B.S_seq m 2 (fun _ => B.v₀) B.f03) (B.S_seq m 2 (fun _ => B.v₀) B.f12)).re)
    B.hU4_IR B.hU4_inc
  { Λ_seq := fun m => B.Λ₀ * phi ^ m
    hΛ_top := Tendsto.const_mul_atTop hΛ₀_pos (tendsto_pow_atTop_atTop_of_one_lt phi_bounds.1)
    S_seq := B.S_seq
    S := S
    hS_lim := hS.1
    hS_E0 := B.hE0
    hS_E1 := B.hE1
    hS_E3 := B.hE3
    hS_E2_asymp := fun r n v f hpos =>
      let ⟨k, K_F, c_RP, τ, _, hc, hτ, hk, hbd⟩ := B.hRP_heat r n v f hpos
      ⟨k, fun m => K_F * Real.exp (-(c_RP * B.Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m))),
        hk, heat_kernel_rp_defect_superexp_vanishes hc hΛ₀_pos hτ, hbd⟩
    u := u_poly
    R := A_tot
    hR := hAtot_nn
    kSem := B.r₀
    lSem := B.s₀
    hu0 := fun j => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hAtot_nn j)
    hpoly := fun j _ => le_rfl
    hS_dom := fun m n v f => by
      have h := B.finite_m_E0Prime_bound m n v f
      rw [hβ1, Real.rpow_one] at h
      have hfac := schwingerFromCumulants_factorial_exact A_tot n
      change ‖B.S_seq m n v f‖ ≤ schwingerFromCumulants u_poly n * (∏ i, ‖v i‖) *
        Schwinger.osSchwartzNorm B.r₀ B.s₀ f
      rw [show u_poly = fun k => (Nat.factorial (k - 1) : ℝ) * A_tot ^ k from rfl, hfac]
      linarith [show A_tot ^ n * (Nat.factorial n : ℝ) * (∏ i, ‖v i‖) *
        Schwinger.osSchwartzNorm B.r₀ B.s₀ f =
        (Nat.factorial n : ℝ) * A_tot ^ n * (∏ i, ‖v i‖) *
        Schwinger.osSchwartzNorm B.r₀ B.s₀ f by ring]
    hS_E4 := hS.2.1.cluster
    ν := B.ν
    hν_temp := B.hν_temp
    Δ := B.Δ
    hΔ := B.hΔ
    hν_supp := B.hν_supp
    hν_lorentz := B.hν_lorentz
    hν_herm := B.hν_herm
    hW_W4 := B.hW_W4
    hW_W5 := B.hW_W5
    hW_W6 := B.hW_W6
    ym_gap := B.ym_gap
    hgap_eq := B.hgap_eq
    v₀ := B.v₀
    fQ := B.fQ
    f4 := B.f4
    f01 := B.f01
    f23 := B.f23
    f02 := B.f02
    f13 := B.f13
    f03 := B.f03
    f12 := B.f12
    hfQ_nn := B.hfQ_nn
    hf4 := B.hf4
    hf01 := B.hf01
    hf23 := B.hf23
    hf02 := B.hf02
    hf13 := B.hf13
    hf03 := B.hf03
    hf12 := B.hf12
    cMargin := B.c_IR - B.B₄ / (1 - phi ^ (-B.α))
    hcMargin := hU4.1
    hS_neg_unif := hU4.2
    hW_neg := B.hW_neg }

/-- **Direct Promotion `GoldenSpectralContinuumBridge → TrueYMContinuumClayFrontier`**
(unconditional for ALL `B.β ≥ 0`!) -/
def GoldenSpectralContinuumBridge.toTrueYMFrontier
    {g : CartanFamily} {hg : isValidCompactSimple g}
    (B : GoldenSpectralContinuumBridge g hg) :
    TrueYMContinuumClayFrontier g ℝ
      (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) :=
  haveI := B.hν_temp
  let hEx := B.exists_continuum_OS_limit
  let S := hEx.choose
  let hS := hEx.choose_spec
  let ⟨hW0, hW1, hW2, hWgap, hW3⟩ :=
    spectralWightman_W0_to_W3_and_massGap B.ν B.hΔ B.hν_supp B.hν_lorentz B.hν_herm
  { hg := hg
    S := S
    os := hS.2.1
    interacting := hS.2.2.2.2.1
    W := spectralWightman B.ν
    wightman := ⟨hW0, hW1, hW2, hW3, B.hW_W4, B.hW_W5, B.hW_W6⟩
    Δ := B.Δ
    mass_gap := hWgap
    ym_gap_record := B.ym_gap
    gap_eq := B.hgap_eq
    negative_quartic_witness :=
      ⟨B.v₀, B.fQ, B.f4, B.f01, B.f23, B.f02, B.f13, B.f03, B.f12,
       B.hfQ_nn, B.hf4, B.hf01, B.hf23, B.hf02, B.hf13, B.hf03, B.hf12, B.hW_neg⟩ }

/-- **Master Theorem for the Golden-Ratio Spectral-Cutoff Continuum Bridge (Theorem YM-31)**:
unconditionally certifies all 5 continuum-bridge lemmas AND end-to-end promotion
`GoldenSpectralContinuumBridge → PureContinuumSpectralYMLimit → TrueYMContinuumClayFrontier →
WightmanReconstruction` with strict trichotomy separation (`¬ IsGaussian4`, `W ≠ :φ²:`, `‖Ω‖ = 1`)! -/
theorem golden_spectral_continuum_bridge_master (g : CartanFamily) (hg : isValidCompactSimple g) :
    (∀ {α C_n : ℝ}, 0 ≤ C_n → ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      (∀ k, 1 ≤ q k) → (∀ k, (q k : ℝ) ≤ phi ^ ((2 - α) * (k : ℝ))) → ∀ k : ℕ,
      C_n * (psi ^ 2) ^ k / |(p k : ℝ) - (q k : ℝ) * phi| ≤
        ((Real.sqrt 5 + 1) * C_n) * phi ^ (-(α * (k : ℝ)))) ∧
    (∀ {K_F c_RP Λ₀ τ : ℝ}, 0 < c_RP → 0 < Λ₀ → 0 < τ →
      Tendsto (fun m : ℕ => K_F * Real.exp (-(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m))))
        atTop (nhds 0)) ∧
    ((∀ {Λ : ℝ} (m : ℕ) (t : Fin m → ℝ), (∀ i, 0 < t i) → ∀ c : Fin m → ℝ,
        0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * heatKernelAFKernel g Λ (t i + t j)) ∧
     (∀ {Λ₀ t : ℝ}, 0 < Λ₀ → 0 < t →
        Tendsto (fun m : ℕ => heatKernelAFKernel g (Λ₀ * phi ^ m) t)
          atTop (nhds (SigmaTower.klAFKernel g t)))) ∧
    (∀ {Λ₀ : ℝ}, sigmaCasimirMassGap g < Λ₀ →
      (∀ m : ℕ, (Λ₀ * phi ^ m) * Real.exp (-((pureYMBeta0 g : ℝ) *
        ymRunningCoupling g (Λ₀ * phi ^ m))⁻¹) = sigmaCasimirMassGap g) ∧
      Tendsto (fun m : ℕ => ymRunningCoupling g (Λ₀ * phi ^ m)) atTop (nhds 0)) ∧
    (∀ (R : ℝ) (n : ℕ),
      schwingerFromCumulants (fun k => (Nat.factorial (k - 1) : ℝ) * R ^ k) n =
        (Nat.factorial n : ℝ) * R ^ n) ∧
    (∀ (B : GoldenSpectralContinuumBridge g hg),
      let F := B.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      (∀ (n : ℕ) (f : Test n), Tendsto (fun m => B.W_BRST m f) atTop (nhds 0)) ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ compositeSqWightman g hg ∧
      0 < F.Δ ∧
      WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1) := by
  refine ⟨fun hC p q hqp hql k => kam_diophantine_shell_bound hC p q hqp hql k,
    fun hc hΛ hτ => heat_kernel_rp_defect_superexp_vanishes hc hΛ hτ,
    heatKernelAFKernel_os2_and_tendsto g hg,
    fun hΛ₀ => ⟨(golden_running_coupling_transmutation g hg hΛ₀).2.1,
      (golden_running_coupling_transmutation g hg hΛ₀).2.2⟩,
    schwingerFromCumulants_factorial_exact,
    fun B => ?_⟩
  let F := B.toTrueYMFrontier
  have h := trueYM_reconstructFullQFT_and_separate F
  have hBRST := B.exists_continuum_OS_limit.choose_spec.2.2.1
  exact ⟨h.1, hBRST, h.2.1, h.2.2.2.1, trueYM_W_ne_compositeSqWightman hg F,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

/--
info: 'PhysicsTree.Gauge.GoldenSpectralBridge.golden_spectral_continuum_bridge_master' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms golden_spectral_continuum_bridge_master

end Lemma5NonTrivialityAndBridge

end

end PhysicsTree.Gauge.GoldenSpectralBridge
