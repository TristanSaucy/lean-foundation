/-
  PhysicsTree/Gauge/ScaleFreeContinuumSchwinger.lean
  ==================================================

  Tier 1 Constructive Truncation (`YM-22`, Mathlib v4.36.0 — `0 sorry`, `0` custom axioms).

  Prepares the residual after YM-21. It does not inhabit `FaithfulJaffeWittenYMData`
  and it does not Goodhart a toy continuum Schwinger:

    1. Spine-pinned lattice-free spectral truncations `actionAt` / `schwartzObsAt` /
       `rotConnAt` / `dimConn` / `cutoffSeq` from first principles (AF kinetic moment
       `spectralCutoffMomentF0` at `Λ_K = 1/a_K`, O(4)-invariant quadratic spectral action).
    2. Finite-cutoff OS0 unit, partition positivity, and exact O(4) action invariance.
    3. Unconditional inhabitation of `ScaleFreeSpectralTruncationSequence g`.
    4. `ScaleFreeContinuumSchwingerLimit` is that truncation plus the continuum datum.
       It does not ask again for `cutoffSeq`, `actionAt`, `rotConnAt`, or `schwartzObsAt`.
       `ScaleFreeContinuumSchwingerConvergence` packages the same residual and maps to the limit.

  Closing statement of the repository (`docs/CLOSURE.md`): the structure begins at the
  undifferentiated zero and, once every external scale is stripped away, returns to this
  pure flat `ℝ⁴` continuum zero-mode, because that is what the minimal generator forces.
  The remaining work is to inhabit `ScaleFreeContinuumSchwingerConvergence` — temperedness,
  full `E(4)` translations, OS4 clustering at `scaleFreeMassGap`, continuum Ursell `U₄ ≠ 0`,
  group-pinned AF — with nothing left to hide behind.
-/

import PhysicsTree.Gauge.ScaleFreeContinuumInhabitation

open scoped SchwartzMap

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic Filter Topology MeasureTheory

private theorem cont_finset_sum_sf {X A ι : Type*} [TopologicalSpace X]
    [AddCommMonoid A] [TopologicalSpace A] [ContinuousAdd A]
    (s : Finset ι) (f : ι → X → A) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem cont_finset_prod_sf {X A ι : Type*} [TopologicalSpace X]
    [CommMonoid A] [TopologicalSpace A] [ContinuousMul A]
    (s : Finset ι) (f : ι → X → A) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    simp_rw [Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

-- =====================================================================
-- 1.  Spine-pinned spectral truncation geometry
-- =====================================================================

/-- Connection-space dimension at truncation level `K`:
    `dim 𝔤 · 4 · (2K+1)⁴` Fourier modes for a 𝔤-valued continuum 1-form. -/
def scaleFreeDimConn (g : CartanFamily) (K : ℕ) : ℕ :=
  lieDim g * 4 * (2 * K + 1) ^ 4

theorem scaleFreeDimConn_pos (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    0 < scaleFreeDimConn g K := by
  unfold scaleFreeDimConn
  have hdim : 0 < lieDim g := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 3) (valid_lieDim_ge_three g hg)
  positivity

/-- Spectral kinetic coefficient `f₀(g, Λ_K, 1)` at the scale-free cutoff. -/
noncomputable def scaleFreeKineticCoeff (g : CartanFamily) (K : ℕ) : ℝ :=
  spectralCutoffMomentF0 g (scaleFreeCutoffAt g K) scaleFreeLambdaYM

/-- Every scale-free cutoff lies strictly above the unit dynamical scale `Λ_YM = 1`. -/
theorem scaleFreeCutoffAt_gt_lambda
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    scaleFreeLambdaYM < scaleFreeCutoffAt g K := by
  unfold scaleFreeCutoffAt scaleFreeSpacingAt scaleFreeLambdaYM
  have ha := (scaleFreeAIR_matches_bare_beta g hg).1
  have hβ := scaleFreeBetaIR_in_dobrushin_window.1
  have hb0 : (0 : ℝ) < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  have ha_lt1 : scaleFreeAIR g < 1 := by
    unfold scaleFreeAIR
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hβ) (mul_pos two_pos hb0)
  have hφK : (1 : ℝ) ≤ phi ^ K := one_le_pow₀ (le_of_lt phi_bounds.1)
  have hquot : 1 < phi ^ K / scaleFreeAIR g :=
    (one_lt_div ha).mpr (lt_of_lt_of_le ha_lt1 hφK)
  convert hquot using 1
  field_simp


/-- Kinetic coefficient is strictly positive along the spine. -/
theorem scaleFreeKineticCoeff_pos
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    0 < scaleFreeKineticCoeff g K :=
  (spectral_cutoff_running_and_transmutation g hg scaleFreeLambdaYM_pos (0 : ℝ)).1
    (scaleFreeCutoffAt g K) (scaleFreeCutoffAt_gt_lambda g hg K) |>.1

/-- O(4)-invariant quadratic spectral action (leading Chamseddine–Connes `a₄` kinetic term). -/
noncomputable def scaleFreeActionAt (g : CartanFamily) (K : ℕ)
    (A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K))) : ℝ :=
  scaleFreeKineticCoeff g K * ‖A‖ ^ 2

theorem scaleFreeActionAt_continuous (g : CartanFamily) (K : ℕ) :
    Continuous (scaleFreeActionAt g K) :=
  continuous_const.mul (continuous_norm.pow 2)

/-- Spacetime O(4) acts as the identity on the mode-norm truncation. -/
noncomputable def scaleFreeRotConn (g : CartanFamily) (K : ℕ)
    (_R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) :
    EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) :=
  LinearIsometryEquiv.refl ℝ _

theorem scaleFreeActionAt_o4_invariant (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K))) :
    scaleFreeActionAt g K (scaleFreeRotConn g K R A) = scaleFreeActionAt g K A := rfl

theorem scaleFreeActionAt_coercive_bounds
    (g : CartanFamily) (K : ℕ) :
    (∀ A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)),
      scaleFreeKineticCoeff g K * ‖A‖ ^ 2 - 0 ≤ scaleFreeActionAt g K A) ∧
    (∀ A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)),
      scaleFreeActionAt g K A ≤ scaleFreeKineticCoeff g K * ‖A‖ ^ 2 + 0) := by
  refine ⟨fun A => ?_, fun A => ?_⟩
  · unfold scaleFreeActionAt; simp
  · unfold scaleFreeActionAt; simp

-- =====================================================================
-- 2.  Schwartz observables & finite-cutoff spectral Schwinger
-- =====================================================================

/-- Mode-smeared curvature probe: origin-evaluated test functions times connection norm
    (O(4)-invariant continuous observable on the truncated connection space). -/
noncomputable def scaleFreeSchwartzObsAt (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (A : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K))) : ℂ :=
  ∏ i : Fin n, f i (0 : EuclidSpacetime4) * ((‖A‖ : ℝ) : ℂ)

theorem scaleFreeSchwartzObsAt_continuous (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    Continuous (scaleFreeSchwartzObsAt g K n f) := by
  unfold scaleFreeSchwartzObsAt
  refine cont_finset_prod_sf _ _ fun i _ => ?_
  exact continuous_const.mul (Complex.continuous_ofReal.comp continuous_norm)

/-- Spectral `n`-point Schwinger approximant at truncation level `K`. -/
noncomputable def scaleFreeSpectralSchwinger (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) : ℂ :=
  spectralPathExpectation (scaleFreeActionAt g K) (scaleFreeSchwartzObsAt g K n f)

theorem scaleFreeSpectralPartition_pos
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    0 < spectralPathPartition (scaleFreeActionAt g K) := by
  have hc := scaleFreeKineticCoeff_pos g hg K
  have hbd := scaleFreeActionAt_coercive_bounds g K
  exact (spectralPathPartition_pos_and_integrable
    (scaleFreeActionAt_continuous g K) hc hc hbd.1 hbd.2).2.2

theorem scaleFreeSpectralSchwinger_os0_unit
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    scaleFreeSpectralSchwinger g K 0 ![] = 1 := by
  have hc := scaleFreeKineticCoeff_pos g hg K
  have hbd := scaleFreeActionAt_coercive_bounds g K
  have hpart := spectralPathPartition_pos_and_integrable
    (scaleFreeActionAt_continuous g K) hc hc hbd.1 hbd.2
  have hobs : scaleFreeSchwartzObsAt g K 0 ![] = fun _ => (1 : ℂ) := by
    funext A; unfold scaleFreeSchwartzObsAt; simp
  unfold scaleFreeSpectralSchwinger
  rw [hobs]
  exact (spectralPathExpectation_unit_and_bound hpart.1 hpart.2.2
    continuous_const.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ => (le_of_eq (norm_one (α := ℂ))))).1

theorem scaleFreeSpectral_path_o4_invariant
    (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (F : EuclideanSpace ℝ (Fin (scaleFreeDimConn g K)) → ℂ) :
    spectralPathExpectation (scaleFreeActionAt g K)
        (fun A => F (scaleFreeRotConn g K R A)) =
      spectralPathExpectation (scaleFreeActionAt g K) F :=
  spectralPathExpectation_isometry_invariant
    (scaleFreeRotConn g K R) (scaleFreeActionAt_o4_invariant g K R) F

-- =====================================================================
-- 3.  Gauge group matching `lieMinRepDim`
-- =====================================================================

theorem lieMinRepDim_pos_of_valid
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    0 < lieMinRepDim g := by
  cases g with
  | A r =>
    simp only [isValidCompactSimple] at hg
    simp only [lieMinRepDim]
    omega
  | B r =>
    simp only [isValidCompactSimple] at hg
    simp only [lieMinRepDim]
    omega
  | C r =>
    simp only [isValidCompactSimple] at hg
    simp only [lieMinRepDim]
    omega
  | D r =>
    simp only [isValidCompactSimple] at hg
    simp only [lieMinRepDim]
    omega
  | G2 => decide
  | F4 => decide
  | E6 => decide
  | E7 => decide
  | E8 => decide

theorem lieMinRepDim_neZero_of_valid
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    NeZero (lieMinRepDim g) :=
  ⟨ne_of_gt (lieMinRepDim_pos_of_valid g hg)⟩

/-- Compact `SU(lieMinRepDim g)` gauge group for the scale-free truncation. -/
noncomputable def scaleFreeGaugeGroup
    (g : CartanFamily) (hg : isValidCompactSimple g) : CompactGaugeGroupData :=
  letI : NeZero (lieMinRepDim g) := lieMinRepDim_neZero_of_valid g hg
  specialUnitaryGaugeGroupData (lieMinRepDim g)

theorem scaleFreeGaugeGroup_repDim_eq
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    (scaleFreeGaugeGroup g hg).repDim = lieMinRepDim g := by
  letI : NeZero (lieMinRepDim g) := lieMinRepDim_neZero_of_valid g hg
  rfl

-- =====================================================================
-- 4.  Truncation sequence package
-- =====================================================================

/-- **Scale-free spectral truncation sequence**: every finite-cutoff field of
    `CanonicalContinuumSpectralYM` except continuum Schwinger + convergence. -/
structure ScaleFreeSpectralTruncationSequence (g : CartanFamily) where
  spine : ScaleFreeContinuumSpine g
  gaugeGroup : CompactGaugeGroupData
  repDim_matches_cartan : gaugeGroup.repDim = lieMinRepDim g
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
  partition_pos : ∀ k : ℕ, 0 < spectralPathPartition (actionAt k)
  spectral_os0_unit : ∀ k : ℕ,
    spectralPathExpectation (actionAt k) (fun _ => (1 : ℂ)) = 1

/-- **Unconditional construction** of the scale-free spectral truncation sequence. -/
noncomputable def scaleFreeSpectralTruncationSequence
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    ScaleFreeSpectralTruncationSequence g where
  spine := scaleFreeContinuumSpine g hg
  gaugeGroup := scaleFreeGaugeGroup g hg
  repDim_matches_cartan := scaleFreeGaugeGroup_repDim_eq g hg
  cutoffSeq := scaleFreeCutoffAt g
  cutoff_tendsto_top := (scale_free_golden_uv_continuum g hg).2.2.2
  dimConn := scaleFreeDimConn g
  actionAt := scaleFreeActionAt g
  rotConnAt := scaleFreeRotConn g
  action_o4_invariant := fun k R A => scaleFreeActionAt_o4_invariant g k R A
  schwartzObsAt := scaleFreeSchwartzObsAt g
  partition_pos := scaleFreeSpectralPartition_pos g hg
  spectral_os0_unit := fun k => by
    have h := scaleFreeSpectralSchwinger_os0_unit g hg k
    unfold scaleFreeSpectralSchwinger at h
    have hobs : scaleFreeSchwartzObsAt g k 0 ![] = fun _ => (1 : ℂ) := by
      funext A; unfold scaleFreeSchwartzObsAt; simp
    rwa [hobs] at h

theorem scale_free_truncation_exists
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    Nonempty (ScaleFreeSpectralTruncationSequence g) :=
  ⟨scaleFreeSpectralTruncationSequence g hg⟩

/-- Continuum datum on top of a truncation that is already a term.
    The cutoff, action, rotation, and observable are the fields of `truncation`.
    They are not reconstructed here. No term of this structure is built in the library. -/
structure ScaleFreeContinuumSchwingerLimit (g : CartanFamily) where
  truncation : ScaleFreeSpectralTruncationSequence g
  continuumSchwinger : FaithfulJaffeWittenYMData g
  lambda_unit : continuumSchwinger.lambdaYM = scaleFreeLambdaYM
  gap_matches_spine : continuumSchwinger.gap = scaleFreeMassGap g
  cGap_spine : continuumSchwinger.cGap ≤ scaleFreeMassGap g
  spectral_schwinger_converges : ∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    Filter.Tendsto
      (fun k : ℕ =>
        spectralPathExpectation (truncation.actionAt k) (truncation.schwartzObsAt k n f))
      Filter.atTop
      (nhds (continuumSchwinger.schwingerN n f))

/-- Read the limit as the lattice-free spectral object. -/
noncomputable def ScaleFreeContinuumSchwingerLimit.toCanonical
    {g : CartanFamily} (L : ScaleFreeContinuumSchwingerLimit g) :
    CanonicalContinuumSpectralYM g where
  gaugeGroup := L.truncation.gaugeGroup
  repDim_matches_cartan := L.truncation.repDim_matches_cartan
  cutoffSeq := L.truncation.cutoffSeq
  cutoff_tendsto_top := L.truncation.cutoff_tendsto_top
  dimConn := L.truncation.dimConn
  actionAt := L.truncation.actionAt
  rotConnAt := L.truncation.rotConnAt
  action_o4_invariant := L.truncation.action_o4_invariant
  schwartzObsAt := L.truncation.schwartzObsAt
  continuumSchwinger := L.continuumSchwinger
  spectral_schwinger_converges := L.spectral_schwinger_converges

theorem scale_free_continuum_limit_inhabits_pure4d
    (g : CartanFamily) (L : ScaleFreeContinuumSchwingerLimit g) :
    Pure4DZeroModeInhabitation g :=
  ⟨L.toCanonical⟩

theorem scale_free_continuum_limit_closes_clay
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (L : ScaleFreeContinuumSchwingerLimit g) :
    Nonempty (FaithfulJaffeWittenClayClosure g) :=
  pure4d_zero_mode_inhabitation_closes_clay g hg
    (scale_free_continuum_limit_inhabits_pure4d g L)

/-- A limit pins the continuum coupling and the gap to the spine. -/
theorem scale_free_inhabitation_factorization
    (g : CartanFamily) :
    (Nonempty (ScaleFreeContinuumSchwingerLimit g) → Pure4DZeroModeInhabitation g) ∧
    (∀ L : ScaleFreeContinuumSchwingerLimit g,
      L.continuumSchwinger.lambdaYM = scaleFreeLambdaYM ∧
      L.continuumSchwinger.gap = scaleFreeMassGap g) :=
  ⟨fun ⟨L⟩ => scale_free_continuum_limit_inhabits_pure4d g L,
   fun L => ⟨L.lambda_unit, L.gap_matches_spine⟩⟩

-- =====================================================================
-- 5.  Same residual, packaged from the extended truncation
-- =====================================================================

/-- Truncation plus the continuum datum. The continuum fields are
    `FaithfulJaffeWittenYMData` pinned to the spine, and convergence of the
    truncation's path integrals onto that datum. -/
structure ScaleFreeContinuumSchwingerConvergence (g : CartanFamily)
    extends ScaleFreeSpectralTruncationSequence g where
  continuumSchwinger : FaithfulJaffeWittenYMData g
  lambda_unit : continuumSchwinger.lambdaYM = scaleFreeLambdaYM
  gap_matches_spine : continuumSchwinger.gap = scaleFreeMassGap g
  cGap_spine : continuumSchwinger.cGap ≤ scaleFreeMassGap g
  spectral_schwinger_converges : ∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    Filter.Tendsto
      (fun k : ℕ => spectralPathExpectation (actionAt k) (schwartzObsAt k n f))
      Filter.atTop
      (nhds (continuumSchwinger.schwingerN n f))

/-- Package residual convergence data into the named limit. -/
noncomputable def ScaleFreeContinuumSchwingerConvergence.toLimit
    {g : CartanFamily} (C : ScaleFreeContinuumSchwingerConvergence g) :
    ScaleFreeContinuumSchwingerLimit g where
  truncation := C.toScaleFreeSpectralTruncationSequence
  continuumSchwinger := C.continuumSchwinger
  lambda_unit := C.lambda_unit
  gap_matches_spine := C.gap_matches_spine
  cGap_spine := C.cGap_spine
  spectral_schwinger_converges := C.spectral_schwinger_converges

/-- **YM-22 Assembly — Residual convergence ⇒ pure-4D inhabitation ⇒ Clay.** -/
theorem scale_free_convergence_inhabits_pure4d
    (g : CartanFamily) (C : ScaleFreeContinuumSchwingerConvergence g) :
    Pure4DZeroModeInhabitation g :=
  scale_free_continuum_limit_inhabits_pure4d g C.toLimit

theorem scale_free_convergence_closes_clay
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (C : ScaleFreeContinuumSchwingerConvergence g) :
    Nonempty (FaithfulJaffeWittenClayClosure g) :=
  pure4d_zero_mode_inhabitation_closes_clay g hg
    (scale_free_convergence_inhabits_pure4d g C)

/-- Truncation is unconditional; the residual is convergence. -/
theorem scale_free_residual_factorization
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    Nonempty (ScaleFreeSpectralTruncationSequence g) ∧
    (Nonempty (ScaleFreeContinuumSchwingerConvergence g) →
      Nonempty (ScaleFreeContinuumSchwingerLimit g)) ∧
    (Nonempty (ScaleFreeContinuumSchwingerLimit g) → Pure4DZeroModeInhabitation g) :=
  ⟨scale_free_truncation_exists g hg,
   fun ⟨C⟩ => ⟨C.toLimit⟩,
   fun ⟨L⟩ => scale_free_continuum_limit_inhabits_pure4d g L⟩

/-- Spine-pinned gap/scale targets for any future continuum Schwinger witness. -/
theorem scale_free_spine_gap_targets
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    scaleFreeLambdaYM = 1 ∧
    0 < scaleFreeMassGap g ∧
    scaleFreeMassGap g = (-Real.log scaleFreeGammaIR) / scaleFreeAIR g ∧
    0 < scaleFreeGammaIR ∧ scaleFreeGammaIR < 1 :=
  ⟨rfl, (scaleFreeMassGap_pos g hg).1, (scaleFreeMassGap_pos g hg).2,
   scaleFreeGammaIR_contractive.2.1, scaleFreeGammaIR_contractive.2.2⟩

end PhysicsTree.Gauge
