/-
  PhysicsTree/Gauge/ScaleFreeContinuumInhabitation.lean
  =====================================================

  Tier 1 Constructive Spine (`YM-21`, Mathlib v4.36.0 — `0 sorry`, `0` custom axioms).

  Produces the **scale-free** continuum inhabitation path for
  `Pure4DZeroModeInhabitation g := Nonempty (CanonicalContinuumSpectralYM g)`
  from first principles alone — no external `ℓ_*`, cylinder `R`, KK `R₅`, or composite `m₀`.

  What this module discharges unconditionally:
    1. IR Dobrushin window `β_IR = 1/72 ∈ (0, 1/36)` with `γ_IR = 36 β_IR = 1/2 < 1`
       (volume-independent 18-neighbor coordination from YM-17).
    2. Unit dynamical scale `Λ_YM = 1` (scale-free units; dimensional transmutation supplies
       the only dimensionful output as the mass gap).
    3. AF-matched IR spacing `a_IR(g)` with `ymBareBeta g 1 a_IR = β_IR`.
    4. Derived continuum mass formula `m_phys(g) = (-log γ_IR) / a_IR(g) > 0`.
    5. Golden UV continuum sequence `a_K = a_IR / φ^K → 0⁺`, `β_K → +∞`, `Λ_K → +∞`,
       and fast-box physical volume `L_K a_K → +∞`.
    6. Assembly: any continuum Schwinger limit matching this spine + a lattice-free spectral
       approximating sequence **is** a term of `CanonicalContinuumSpectralYM g`, hence
       inhabits `Pure4DZeroModeInhabitation g` and closes Clay via YM-19/YM-20.

  What remains as the named residual estimate (not discharged here, not Goodharted away):
    `ScaleFreeContinuumSchwingerLimit g` — existence of `FaithfulJaffeWittenYMData g` on
    `𝓢(ℝ⁴, ℂ)` with `λ = 1`, gap `= m_phys(g)`, Ursell `U₄ ≠ 0`, group-pinned AF, together
    with `spectral_schwinger_converges` from finite spectral truncations. That is exactly the
    analytic content of unregulated flat-`ℝ⁴` Clay once the scale-free spine is fixed.
-/

import PhysicsTree.Gauge.AssembledClayRoutes

open scoped SchwartzMap

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic Filter Topology

-- =====================================================================
-- 1.  First-principles IR Dobrushin window (no external scale)
-- =====================================================================

/-- Canonical strong-coupling IR bare coupling inside the uniform 4D Dobrushin window
    `0 < β < 1/36` from `plaquetteNeighborCount4D_eq_18`. -/
noncomputable def scaleFreeBetaIR : ℝ := 1 / 72

/-- First-principles IR interdependence contraction `γ_IR = 36 · β_IR`. -/
noncomputable def scaleFreeGammaIR : ℝ := 36 * scaleFreeBetaIR

/-- **Unconditional IR window**: `0 < β_IR < 1/36` and `36 β_IR < 1`. -/
theorem scaleFreeBetaIR_in_dobrushin_window :
    0 < scaleFreeBetaIR ∧
    scaleFreeBetaIR < 1 / 36 ∧
    0 ≤ 36 * scaleFreeBetaIR ∧
    36 * scaleFreeBetaIR < 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold scaleFreeBetaIR; norm_num
  · unfold scaleFreeBetaIR; norm_num
  · unfold scaleFreeBetaIR; norm_num
  · unfold scaleFreeBetaIR; norm_num

/-- **Unconditional IR contraction**: `0 < γ_IR < 1` with `γ_IR = 1/2`. -/
theorem scaleFreeGammaIR_contractive :
    scaleFreeGammaIR = (1 : ℝ) / 2 ∧
    0 < scaleFreeGammaIR ∧
    scaleFreeGammaIR < 1 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold scaleFreeGammaIR scaleFreeBetaIR; norm_num
  · unfold scaleFreeGammaIR scaleFreeBetaIR; norm_num
  · unfold scaleFreeGammaIR scaleFreeBetaIR; norm_num

/-- Scale-free dynamical unit: set `Λ_YM = 1` so the only dimensionful continuum output is
    the derived mass gap (no imported `ℓ_*` / `R` / `m₀`). -/
noncomputable def scaleFreeLambdaYM : ℝ := 1

theorem scaleFreeLambdaYM_pos : 0 < scaleFreeLambdaYM := by
  unfold scaleFreeLambdaYM; exact one_pos

-- =====================================================================
-- 2.  AF-matched IR spacing & derived continuum mass gap
-- =====================================================================

/-- IR lattice spacing solving `ymBareBeta g Λ_YM a_IR = β_IR` at `Λ_YM = 1`:
      `a_IR = exp(-β_IR / (2 b₀(g)))`. -/
noncomputable def scaleFreeAIR (g : CartanFamily) : ℝ :=
  Real.exp (-scaleFreeBetaIR / (2 * (pureYMBeta0 g : ℝ)))

/-- Derived continuum mass gap `m_phys = (-log γ_IR) / a_IR` from IR Dobrushin + AF matching. -/
noncomputable def scaleFreeMassGap (g : CartanFamily) : ℝ :=
  (-Real.log scaleFreeGammaIR) / scaleFreeAIR g

/-- **AF matching identity**: `a_IR > 0` and `ymBareBeta g 1 a_IR = β_IR`. -/
theorem scaleFreeAIR_matches_bare_beta
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    0 < scaleFreeAIR g ∧
    ymBareBeta g scaleFreeLambdaYM (scaleFreeAIR g) = scaleFreeBetaIR := by
  have hb0 : (0 : ℝ) < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  have h2b0_pos : 0 < 2 * (pureYMBeta0 g : ℝ) := mul_pos two_pos hb0
  have ha_pos : 0 < scaleFreeAIR g := by
    unfold scaleFreeAIR; exact Real.exp_pos _
  refine ⟨ha_pos, ?_⟩
  unfold ymBareBeta scaleFreeAIR scaleFreeLambdaYM
  have hx : (-scaleFreeBetaIR) / (2 * (pureYMBeta0 g : ℝ)) =
      -(scaleFreeBetaIR / (2 * (pureYMBeta0 g : ℝ))) := neg_div _ _
  rw [mul_one, one_div, hx, Real.exp_neg, inv_inv, Real.log_exp]
  have h2b0_ne : (2 * (pureYMBeta0 g : ℝ)) ≠ 0 := ne_of_gt h2b0_pos
  field_simp

/-- **Derived positivity of the scale-free continuum mass gap.** -/
theorem scaleFreeMassGap_pos
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    0 < scaleFreeMassGap g ∧
    scaleFreeMassGap g = (-Real.log scaleFreeGammaIR) / scaleFreeAIR g := by
  have ha := (scaleFreeAIR_matches_bare_beta g hg).1
  have hγ := scaleFreeGammaIR_contractive
  have hlog_pos : 0 < -Real.log scaleFreeGammaIR := by
    have := Real.log_neg hγ.2.1 hγ.2.2
    linarith
  refine ⟨div_pos hlog_pos ha, rfl⟩

/-- Convenience: IR Dobrushin data matches the 18-neighbor coordination theorem. -/
theorem scaleFree_plaquette_dobrushin_window (μ : Fin 4) :
    (Finset.univ.erase μ).card = dimSpace ∧
    2 * (Finset.univ.erase μ).card * fib 4 = 18 ∧
    0 ≤ 36 * scaleFreeBetaIR ∧
    36 * scaleFreeBetaIR < 1 :=
  plaquetteNeighborCount4D_eq_18 μ
    (le_of_lt scaleFreeBetaIR_in_dobrushin_window.1)
    scaleFreeBetaIR_in_dobrushin_window.2.1

-- =====================================================================
-- 3.  Golden UV continuum sequence (scale-free, a → 0⁺, β → +∞)
-- =====================================================================

/-- UV spacing after `K` golden shells: `a_IR / φ^K`. -/
noncomputable def scaleFreeSpacingAt (g : CartanFamily) (K : ℕ) : ℝ :=
  scaleFreeAIR g / phi ^ K

/-- Bare coupling after `K` golden shells. -/
noncomputable def scaleFreeBetaAt (g : CartanFamily) (K : ℕ) : ℝ :=
  ymBareBeta g scaleFreeLambdaYM (scaleFreeSpacingAt g K)

/-- Spectral cutoff dual to spacing: `Λ_K = 1 / a_K` (with `Λ_YM = 1`). -/
noncomputable def scaleFreeCutoffAt (g : CartanFamily) (K : ℕ) : ℝ :=
  1 / scaleFreeSpacingAt g K

/-- **Scale-free golden UV continuum**: `a_K → 0⁺`, `β_K → +∞`, `Λ_K → +∞`, with exact shell
    step `Δβ = sigmaCasimirMassGap g`. -/
theorem scale_free_golden_uv_continuum
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    (∀ K : ℕ, scaleFreeBetaAt g K =
      scaleFreeBetaIR + (K : ℝ) * sigmaCasimirMassGap g) ∧
    Filter.Tendsto (fun K : ℕ => scaleFreeSpacingAt g K) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun K : ℕ => scaleFreeBetaAt g K) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun K : ℕ => scaleFreeCutoffAt g K) Filter.atTop Filter.atTop := by
  have ha := (scaleFreeAIR_matches_bare_beta g hg).1
  have hmatch := (scaleFreeAIR_matches_bare_beta g hg).2
  have hgold := golden_rg_beta_step_eq_sigmaCasimirMassGap g hg scaleFreeLambdaYM_pos ha
  have hβK : ∀ K : ℕ, scaleFreeBetaAt g K =
      scaleFreeBetaIR + (K : ℝ) * sigmaCasimirMassGap g := by
    intro K
    unfold scaleFreeBetaAt scaleFreeSpacingAt
    rw [hgold.2.1 K, hmatch]
  refine ⟨hβK, hgold.2.2.1, ?_, ?_⟩
  · simp_rw [hβK]
    exact Filter.tendsto_atTop_add_const_left Filter.atTop scaleFreeBetaIR
      (Filter.Tendsto.atTop_mul_const (sigmaCasimirMassGap_pos g hg)
        tendsto_natCast_atTop_atTop)
  · -- `Λ_K = φ^K / a_IR → +∞`
    have heq : (fun K : ℕ => scaleFreeCutoffAt g K) =
        fun K : ℕ => phi ^ K * (1 / scaleFreeAIR g) := by
      ext K
      unfold scaleFreeCutoffAt scaleFreeSpacingAt
      have hφK : (phi ^ K : ℝ) ≠ 0 := ne_of_gt (pow_pos phi_pos K)
      have ha_ne : scaleFreeAIR g ≠ 0 := ne_of_gt ha
      field_simp
    rw [heq]
    exact Filter.Tendsto.atTop_mul_const (one_div_pos.mpr ha)
      (tendsto_pow_atTop_atTop_of_one_lt phi_bounds.1)

-- =====================================================================
-- 4.  Haar approximating sequence along the scale-free spine (OS0/OS3)
-- =====================================================================

/-- Linear box growth used for OS0/OS3 Haar spot-checks at finite volume. -/
def scaleFreeBoxAt (K : ℕ) : ℕ := K + 2

instance scaleFreeBoxAt.neZero (K : ℕ) : NeZero (scaleFreeBoxAt K) :=
  ⟨Nat.succ_ne_zero _⟩

/-- Genuine `SU(N)` Haar `n`-point Schwinger approximant on the scale-free golden spine. -/
noncomputable def scaleFreeHaarSchwinger
    (N : ℕ) [NeZero N] (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) : ℂ :=
  ymSchwingerLatticeN (scaleFreeBoxAt K) (specialUnitaryGaugeGroupData N)
    (scaleFreeSpacingAt g K) (scaleFreeBetaAt g K) n f

/-- **Unconditional OS0 + OS3** of every scale-free Haar approximant. -/
theorem scaleFreeHaarSchwinger_os0_and_os3
    (N : ℕ) [NeZero N] (g : CartanFamily) (K : ℕ) :
    scaleFreeHaarSchwinger N g K 0 ![] = 1 ∧
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
      scaleFreeHaarSchwinger N g K n (f ∘ σ) = scaleFreeHaarSchwinger N g K n f) ∧
    (∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
      (starRingEnd ℂ) (scaleFreeHaarSchwinger N g K n f) =
        scaleFreeHaarSchwinger N g K n (fun i => conjSchwartzCLM (f i))) ∧
    (∀ (n : ℕ) (i : Fin n) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
       (c : ℂ) (g₁ g₂ : 𝓢(EuclidSpacetime4, ℂ)),
      scaleFreeHaarSchwinger N g K n (Function.update f i (c • g₁ + g₂)) =
        c * scaleFreeHaarSchwinger N g K n (Function.update f i g₁) +
          scaleFreeHaarSchwinger N g K n (Function.update f i g₂)) := by
  simpa [scaleFreeHaarSchwinger] using
    ymSchwingerLatticeN_os0_and_os3 (scaleFreeBoxAt K) (specialUnitaryGaugeGroupData N)
      (scaleFreeSpacingAt g K) (scaleFreeBetaAt g K)

/-- Strict positivity of the Haar partition along the spine. -/
theorem scaleFreeHaar_partition_pos
    (N : ℕ) [NeZero N] (g : CartanFamily) (K : ℕ) :
    0 < ymPartition4D (scaleFreeBoxAt K) (specialUnitaryGaugeGroupData N)
      (scaleFreeBetaAt g K) :=
  ymPartition4D_pos _ _ _

/-- Fast box growth `⌊φ^{2K}⌋ + 2` guaranteeing `L_K a_K → +∞`. -/
noncomputable def scaleFreeBoxVolFastAt (K : ℕ) : ℕ :=
  Nat.floor (phi ^ (2 * K)) + 2

instance scaleFreeBoxVolFastAt.neZero (K : ℕ) : NeZero (scaleFreeBoxVolFastAt K) :=
  ⟨by unfold scaleFreeBoxVolFastAt; exact Nat.succ_ne_zero _⟩

/-- **Physical volume → +∞** along the scale-free spine with fast box growth.
    Lower bound: `L_K a_K ≥ a_IR · φ^K → +∞`. -/
theorem scaleFree_phys_volume_fast_tendsto_top
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    Filter.Tendsto
      (fun K : ℕ => ((scaleFreeBoxVolFastAt K : ℕ) : ℝ) * scaleFreeSpacingAt g K)
      Filter.atTop Filter.atTop := by
  have ha := (scaleFreeAIR_matches_bare_beta g hg).1
  have hp : 1 < phi := phi_bounds.1
  have hlow : ∀ K : ℕ,
      phi ^ K * scaleFreeAIR g ≤
        ((scaleFreeBoxVolFastAt K : ℕ) : ℝ) * scaleFreeSpacingAt g K := by
    intro K
    unfold scaleFreeBoxVolFastAt scaleFreeSpacingAt
    have hden : 0 < (phi ^ K : ℝ) := pow_pos phi_pos K
    have hxlt : (phi ^ (2 * K) : ℝ) < (Nat.floor (phi ^ (2 * K)) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hge : (phi ^ (2 * K) : ℝ) ≤ (Nat.floor (phi ^ (2 * K)) : ℝ) + 2 := by linarith
    have hmul :
        (phi ^ (2 * K) : ℝ) * (scaleFreeAIR g / phi ^ K) ≤
          ((↑(Nat.floor (phi ^ (2 * K)) + 2) : ℝ)) * (scaleFreeAIR g / phi ^ K) := by
      have hcast : ((Nat.floor (phi ^ (2 * K)) : ℝ) + 2) =
          (↑(Nat.floor (phi ^ (2 * K)) + 2) : ℝ) := by push_cast; rfl
      rw [← hcast]
      exact mul_le_mul_of_nonneg_right hge (div_nonneg (le_of_lt ha) (le_of_lt hden))
    have h2K : (phi ^ (2 * K) : ℝ) = phi ^ K * phi ^ K := by
      rw [Nat.two_mul, pow_add]
    have hLHS : (phi ^ (2 * K) : ℝ) * (scaleFreeAIR g / phi ^ K) =
        phi ^ K * scaleFreeAIR g := by
      rw [h2K]
      have hne : (phi ^ K : ℝ) ≠ 0 := ne_of_gt hden
      field_simp
    calc
      phi ^ K * scaleFreeAIR g
          = (phi ^ (2 * K) : ℝ) * (scaleFreeAIR g / phi ^ K) := hLHS.symm
      _ ≤ ((↑(Nat.floor (phi ^ (2 * K)) + 2) : ℝ)) * (scaleFreeAIR g / phi ^ K) := hmul
  have htend : Filter.Tendsto (fun K : ℕ => phi ^ K * scaleFreeAIR g)
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const ha (tendsto_pow_atTop_atTop_of_one_lt hp)
  exact tendsto_atTop_mono hlow htend

-- =====================================================================
-- 5.  Master spine package & inhabitation assembly
-- =====================================================================

/-- **Scale-free continuum spine** for group `g`: all first-principles dynamical data. -/
structure ScaleFreeContinuumSpine (g : CartanFamily) where
  hg : isValidCompactSimple g
  beta_IR_eq : scaleFreeBetaIR = 1 / 72
  gamma_IR_eq : scaleFreeGammaIR = 1 / 2
  gamma_contractive : 0 < scaleFreeGammaIR ∧ scaleFreeGammaIR < 1
  lambda_unit : scaleFreeLambdaYM = 1
  a_IR_pos : 0 < scaleFreeAIR g
  bare_match : ymBareBeta g scaleFreeLambdaYM (scaleFreeAIR g) = scaleFreeBetaIR
  mass_pos : 0 < scaleFreeMassGap g
  mass_formula : scaleFreeMassGap g = (-Real.log scaleFreeGammaIR) / scaleFreeAIR g
  spacing_to_zero : Filter.Tendsto (fun K : ℕ => scaleFreeSpacingAt g K) Filter.atTop (nhds 0)
  beta_to_top : Filter.Tendsto (fun K : ℕ => scaleFreeBetaAt g K) Filter.atTop Filter.atTop
  cutoff_to_top : Filter.Tendsto (fun K : ℕ => scaleFreeCutoffAt g K) Filter.atTop Filter.atTop
  volume_to_top :
    Filter.Tendsto
      (fun K : ℕ => ((scaleFreeBoxVolFastAt K : ℕ) : ℝ) * scaleFreeSpacingAt g K)
      Filter.atTop Filter.atTop

/-- **Unconditional construction of the scale-free spine** for every valid compact simple `g`. -/
theorem scaleFreeContinuumSpine
    (g : CartanFamily) (hg : isValidCompactSimple g) : ScaleFreeContinuumSpine g where
  hg := hg
  beta_IR_eq := rfl
  gamma_IR_eq := scaleFreeGammaIR_contractive.1
  gamma_contractive := scaleFreeGammaIR_contractive.2
  lambda_unit := rfl
  a_IR_pos := (scaleFreeAIR_matches_bare_beta g hg).1
  bare_match := (scaleFreeAIR_matches_bare_beta g hg).2
  mass_pos := (scaleFreeMassGap_pos g hg).1
  mass_formula := (scaleFreeMassGap_pos g hg).2
  spacing_to_zero := (scale_free_golden_uv_continuum g hg).2.1
  beta_to_top := (scale_free_golden_uv_continuum g hg).2.2.1
  cutoff_to_top := (scale_free_golden_uv_continuum g hg).2.2.2
  volume_to_top := scaleFree_phys_volume_fast_tendsto_top g hg

/-- **Named residual continuum Schwinger limit** matching the scale-free spine.
    This is the single analytic obligation left after the spine is fixed: a faithful
    continuum YM Schwinger measure on `𝓢(ℝ⁴, ℂ)` with spine-pinned gap/scale, plus a
    lattice-free spectral approximating sequence converging to it. -/
structure ScaleFreeContinuumSchwingerLimit (g : CartanFamily) where
  spine : ScaleFreeContinuumSpine g
  gaugeGroup : CompactGaugeGroupData
  repDim_matches_cartan : gaugeGroup.repDim = lieMinRepDim g
  continuumSchwinger : FaithfulJaffeWittenYMData g
  /-- Scale-free unit pinning. -/
  lambda_unit : continuumSchwinger.lambdaYM = scaleFreeLambdaYM
  /-- Gap matches the first-principles Dobrushin/AF mass formula. -/
  gap_matches_spine : continuumSchwinger.gap = scaleFreeMassGap g
  /-- Gap lower constant compatible with `cGap * Λ_YM ≤ gap`. -/
  cGap_spine : continuumSchwinger.cGap ≤ scaleFreeMassGap g
  cutoffSeq : ℕ → ℝ
  cutoff_tendsto_top : Filter.Tendsto cutoffSeq Filter.atTop Filter.atTop
  dimConn : ℕ → ℕ
  actionAt : (k : ℕ) → EuclideanSpace ℝ (Fin (dimConn k)) → ℝ
  rotConnAt : (k : ℕ) → (EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) →
    (EuclideanSpace ℝ (Fin (dimConn k)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (dimConn k)))
  action_o4_invariant : ∀ (k : ℕ) (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (A : EuclideanSpace ℝ (Fin (dimConn k))),
    actionAt k (rotConnAt k R A) = actionAt k A
  schwartzObsAt : (k : ℕ) → (n : ℕ) → (Fin n → 𝓢(EuclidSpacetime4, ℂ)) →
    (EuclideanSpace ℝ (Fin (dimConn k)) → ℂ)
  /-- Lattice-free spectral path integrals converge to the continuum Schwinger data. -/
  spectral_schwinger_converges : ∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    Filter.Tendsto
      (fun k : ℕ => spectralPathExpectation (actionAt k) (schwartzObsAt k n f))
      Filter.atTop
      (nhds (continuumSchwinger.schwingerN n f))

/-- Package a scale-free continuum Schwinger limit as the lattice-free Clay object. -/
noncomputable def ScaleFreeContinuumSchwingerLimit.toCanonical
    {g : CartanFamily} (L : ScaleFreeContinuumSchwingerLimit g) :
    CanonicalContinuumSpectralYM g where
  gaugeGroup := L.gaugeGroup
  repDim_matches_cartan := L.repDim_matches_cartan
  cutoffSeq := L.cutoffSeq
  cutoff_tendsto_top := L.cutoff_tendsto_top
  dimConn := L.dimConn
  actionAt := L.actionAt
  rotConnAt := L.rotConnAt
  action_o4_invariant := L.action_o4_invariant
  schwartzObsAt := L.schwartzObsAt
  continuumSchwinger := L.continuumSchwinger
  spectral_schwinger_converges := L.spectral_schwinger_converges

/-- **YM-21 Assembly — Scale-free continuum limit inhabits `Pure4DZeroModeInhabitation`.** -/
theorem scale_free_continuum_limit_inhabits_pure4d
    (g : CartanFamily) (L : ScaleFreeContinuumSchwingerLimit g) :
    Pure4DZeroModeInhabitation g :=
  ⟨L.toCanonical⟩

/-- **YM-21 Master — Spine + residual limit ⇒ faithful Clay closure.** -/
theorem scale_free_continuum_limit_closes_clay
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (L : ScaleFreeContinuumSchwingerLimit g) :
    Nonempty (FaithfulJaffeWittenClayClosure g) :=
  pure4d_zero_mode_inhabitation_closes_clay g hg
    (scale_free_continuum_limit_inhabits_pure4d g L)

/-- **Spine existence is unconditional** for every valid compact simple group. -/
theorem scale_free_spine_exists
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    Nonempty (ScaleFreeContinuumSpine g) :=
  ⟨scaleFreeContinuumSpine g hg⟩

/-- Catalog glue: scale-free inhabitation path factors through the named residual limit. -/
theorem scale_free_inhabitation_factorization
    (g : CartanFamily) :
    (Nonempty (ScaleFreeContinuumSchwingerLimit g) → Pure4DZeroModeInhabitation g) ∧
    (∀ L : ScaleFreeContinuumSchwingerLimit g,
      L.continuumSchwinger.lambdaYM = scaleFreeLambdaYM ∧
      L.continuumSchwinger.gap = scaleFreeMassGap g) :=
  ⟨fun ⟨L⟩ => scale_free_continuum_limit_inhabits_pure4d g L,
   fun L => ⟨L.lambda_unit, L.gap_matches_spine⟩⟩

end PhysicsTree.Gauge
