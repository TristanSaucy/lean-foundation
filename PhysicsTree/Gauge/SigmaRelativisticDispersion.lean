import PhysicsTree.Gauge.SigmaTowerHamiltonian
import PhysicsTree.Spacetime.Lorentz

/-!
# Relativistic momentum-continuum dispersion for homogenized σ-towers

`SigmaTower.no_opposite_boosts` proves that a single finite tower of dimension
`N + 2` cannot carry invertible boost operators satisfying
`B H B⁻¹ + C H C⁻¹ = (2 γ) H`, because `Tr H > 0`.

Homogenizing the radial σ ladder over spatial momentum `p ∈ ℝ³` replaces each
discrete rest mass `M_k = φ^k Δ_σ(g)` by the positive-energy mass hyperboloid
`ω_k(p) = √(‖p‖² + M_k²)`. Here we prove:
1. Every subluminal boost `γ² (1 - β²) = 1` (`γ > 0`) preserves positivity of
   energy and maps the `M_k`-hyperboloid bijectively onto itself, with exact
   measure-invariance Jacobian `d(Λ_β p)_3 / dp_3 = ω_k(Λ_β p) / ω_k(p)`.
2. On the continuum mode space `Fin (N + 1) → (Fin 3 → ℝ) → ℂ`, the pullback
   boosts `B_β` satisfy exact boost covariance `B_β H B_β⁻¹ = γ (H + β P_3)`
   and the exact opposite-boost identity `B_β H B_β⁻¹ + B_{-β} H B_{-β}⁻¹ = (2 γ) H`,
   directly escaping `no_opposite_boosts`.
3. Spatial kinetic energy preserves the lower edge `Δ_σ(g)` while turning the
   discrete rest masses into the continuous ray `[Δ_σ(g), ∞)` (`spectrum_ray_attained`).
4. The relativistic mixed time-momentum propagator `∑ w_k exp(-t ω_k(p)) / (2 ω_k(p))`
   satisfies exact OS2 time-reflection positivity and uniform `Δ_σ(g)` decay.

Scope: this establishes relativistic one-particle / Källén–Lehmann kinematics on
the homogenized σ ladder. It does not construct interacting multi-particle
Yang–Mills fields or derive the spectral weights from gauge dynamics.
-/

namespace PhysicsTree.Gauge.SigmaTower

open PhysicsTree.Core PhysicsTree.Analytic PhysicsTree.Spacetime

noncomputable section

/-- Spatial 3-momentum `p = (p₁, p₂, p₃) ∈ ℝ³`. -/
abbrev SpatialMom := Fin 3 → ℝ

def spatialNormSq (p : SpatialMom) : ℝ :=
  p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

theorem spatialNormSq_nonneg (p : SpatialMom) : 0 ≤ spatialNormSq p := by
  unfold spatialNormSq
  positivity

/-- Positive-energy relativistic dispersion `ω_m(p) = √(‖p‖² + m²)`. -/
def dispersion (m : ℝ) (p : SpatialMom) : ℝ :=
  Real.sqrt (spatialNormSq p + m ^ 2)

theorem dispersion_pos {m : ℝ} (hm : 0 < m) (p : SpatialMom) : 0 < dispersion m p := by
  unfold dispersion
  exact Real.sqrt_pos.mpr (by linarith [spatialNormSq_nonneg p, sq_pos_of_pos hm])

theorem dispersion_sq (m : ℝ) (p : SpatialMom) :
    dispersion m p ^ 2 = spatialNormSq p + m ^ 2 := by
  unfold dispersion
  exact Real.sq_sqrt (by linarith [spatialNormSq_nonneg p, sq_nonneg m])

theorem mass_le_dispersion {m : ℝ} (hm : 0 ≤ m) (p : SpatialMom) :
    m ≤ dispersion m p := by
  unfold dispersion
  calc
    m = Real.sqrt (m ^ 2) := (Real.sqrt_sq hm).symm
    _ ≤ Real.sqrt (spatialNormSq p + m ^ 2) := Real.sqrt_le_sqrt (by linarith [spatialNormSq_nonneg p])

theorem abs_coord2_lt_dispersion {m : ℝ} (hm : 0 < m) (p : SpatialMom) :
    |p 2| < dispersion m p := by
  have hsq : |p 2| ^ 2 < dispersion m p ^ 2 := by
    rw [sq_abs, dispersion_sq, spatialNormSq]
    nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_pos_of_pos hm]
  have hnonneg : 0 ≤ dispersion m p := (dispersion_pos hm p).le
  nlinarith [abs_nonneg (p 2)]

/-- Boosted energy `γ (ω_m(p) - β p₃)` along the third spatial axis. -/
def boostEnergy (m γ β : ℝ) (p : SpatialMom) : ℝ :=
  γ * (dispersion m p - β * p 2)

/-- Boosted 3-momentum `(p₁, p₂, γ (p₃ - β ω_m(p)))` along the third spatial axis. -/
def boostMom (m γ β : ℝ) (p : SpatialMom) : SpatialMom :=
  ![p 0, p 1, γ * (p 2 - β * dispersion m p)]

theorem abs_beta_lt_one {γ β : ℝ} (hγ : γ ^ 2 * (1 - β ^ 2) = 1) : |β| < 1 := by
  have hpos : 0 < 1 - β ^ 2 := by
    by_contra hle
    have hle' : 1 - β ^ 2 ≤ 0 := le_of_not_gt hle
    have hnonpos : γ ^ 2 * (1 - β ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ) hle'
    linarith
  have hsq : |β| ^ 2 < 1 := by
    rw [sq_abs]
    linarith
  nlinarith [abs_nonneg β]

/-- Subluminal boosts preserve strict positivity of energy on the mass hyperboloid. -/
theorem boostEnergy_pos {m γ β : ℝ} (hm : 0 < m) (hγ : γ ^ 2 * (1 - β ^ 2) = 1)
    (hγpos : 0 < γ) (p : SpatialMom) :
    0 < boostEnergy m γ β p := by
  have hβ : |β| < 1 := abs_beta_lt_one hγ
  have hp : |p 2| < dispersion m p := abs_coord2_lt_dispersion hm p
  have hprod : β * p 2 ≤ |β| * |p 2| := by
    rw [← abs_mul]
    exact le_abs_self _
  have hlt : |β| * |p 2| < dispersion m p := by
    calc
      |β| * |p 2| ≤ 1 * |p 2| := mul_le_mul_of_nonneg_right hβ.le (abs_nonneg _)
      _ = |p 2| := one_mul _
      _ < dispersion m p := hp
  unfold boostEnergy
  exact mul_pos hγpos (by linarith)

/-- Exact mass-hyperboloid invariance: `γ (ω_m(p) - β p₃) = ω_m(Λ_β p)`. -/
theorem boostEnergy_eq_dispersion {m γ β : ℝ} (hm : 0 < m) (hγ : γ ^ 2 * (1 - β ^ 2) = 1)
    (hγpos : 0 < γ) (p : SpatialMom) :
    boostEnergy m γ β p = dispersion m (boostMom m γ β p) := by
  have hmink := minkowski_boost_invariance (dispersion m p) (p 0) (p 1) (p 2) γ β hγ
  have hsq_eq : boostEnergy m γ β p ^ 2 = dispersion m (boostMom m γ β p) ^ 2 := by
    rw [dispersion_sq]
    unfold boostEnergy boostMom spatialNormSq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hdisp := dispersion_sq m p
    unfold spatialNormSq at hdisp
    unfold minkowskiSq at hmink
    linarith
  have hpos1 : 0 ≤ boostEnergy m γ β p := (boostEnergy_pos hm hγ hγpos p).le
  have hpos2 : 0 ≤ dispersion m (boostMom m γ β p) := (dispersion_pos hm _).le
  nlinarith

/-- Opposite boost `Λ_{-β}` is the exact two-sided inverse of `Λ_β` on `ℝ³`. -/
theorem boostMom_inv {m γ β : ℝ} (hm : 0 < m) (hγ : γ ^ 2 * (1 - β ^ 2) = 1)
    (hγpos : 0 < γ) (p : SpatialMom) :
    boostMom m γ (-β) (boostMom m γ β p) = p := by
  have hE := (boostEnergy_eq_dispersion hm hγ hγpos p).symm
  ext i
  fin_cases i
  · simp [boostMom]
  · simp [boostMom]
  · change γ * (γ * (p 2 - β * dispersion m p) - -β * dispersion m (boostMom m γ β p)) = p 2
    rw [hE]
    unfold boostEnergy
    calc
      γ * (γ * (p 2 - β * dispersion m p) - -β * (γ * (dispersion m p - β * p 2)))
          = (γ ^ 2 * (1 - β ^ 2)) * p 2 := by ring
      _ = 1 * p 2 := by rw [hγ]
      _ = p 2 := one_mul _

/-- Exact Lorentz-invariant measure Jacobian:
`d/dp₃ [γ (p₃ - β ω_m(p₁, p₂, p₃))] = ω_m(Λ_β p) / ω_m(p) > 0`,
i.e. `dp'₃ / ω_m(p') = dp₃ / ω_m(p)`. -/
theorem boostMom_jacobian {m γ β : ℝ} (hm : 0 < m) (hγ : γ ^ 2 * (1 - β ^ 2) = 1)
    (hγpos : 0 < γ) (p : SpatialMom) :
    HasDerivAt
      (fun x : ℝ => γ * (x - β * dispersion m ![p 0, p 1, x]))
      (dispersion m (boostMom m γ β p) / dispersion m p)
      (p 2) := by
  let c : ℝ := p 0 ^ 2 + p 1 ^ 2 + m ^ 2
  have hc_pos : 0 < c := by positivity
  have hf_arg : HasDerivAt (fun x : ℝ => c + x ^ 2) (2 * p 2) (p 2) := by
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * p 2) (p 2) := by
      simpa using hasDerivAt_pow 2 (p 2)
    exact h2.const_add c
  have hne : c + p 2 ^ 2 ≠ 0 := by positivity
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (c + x ^ 2))
      ((2 * p 2) / (2 * Real.sqrt (c + p 2 ^ 2))) (p 2) := hf_arg.sqrt hne
  have hdisp_pt (x : ℝ) : dispersion m ![p 0, p 1, x] = Real.sqrt (c + x ^ 2) := by
    unfold dispersion spatialNormSq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, c]
    congr 1
    ring
  have hsqrt_at : Real.sqrt (c + p 2 ^ 2) = dispersion m p := by
    unfold dispersion spatialNormSq
    dsimp only [c]
    congr 1
    ring
  have hcomb : HasDerivAt (fun x : ℝ => γ * (x - β * Real.sqrt (c + x ^ 2)))
      (γ * (1 - β * ((2 * p 2) / (2 * Real.sqrt (c + p 2 ^ 2))))) (p 2) :=
    ((hasDerivAt_id' (p 2)).sub (hsqrt.const_mul β)).const_mul γ
  simp_rw [hdisp_pt]
  convert hcomb using 1
  rw [hsqrt_at, ← boostEnergy_eq_dispersion hm hγ hγpos p]
  unfold boostEnergy
  have hdp : dispersion m p ≠ 0 := (dispersion_pos hm p).ne'
  field_simp [hdp]

-- =====================================================================
-- Continuum momentum-space shell carrier & resolution of `no_opposite_boosts`
-- =====================================================================

/-- Continuum momentum-space wavefunctions on the `N + 1` radial σ shells. -/
abbrev ContinuumModeSpace (N : ℕ) : Type :=
  Fin (N + 1) → SpatialMom → ℂ

/-- Relativistic continuum Hamiltonian `(H ψ)_k(p) = ω_{M_k}(p) ψ_k(p)`. -/
def continuumHam (g : CartanFamily) (N : ℕ) :
    ContinuumModeSpace N →ₗ[ℂ] ContinuumModeSpace N where
  toFun ψ k p := ((dispersion (sigmaModeMass g k.val) p : ℝ) : ℂ) * ψ k p
  map_add' ψ φ := by ext k p; simp [mul_add]
  map_smul' c ψ := by ext k p; simp [mul_left_comm]

/-- Spatial momentum generator `(P_3 ψ)_k(p) = p_3 ψ_k(p)`. -/
def continuumMom3 (N : ℕ) :
    ContinuumModeSpace N →ₗ[ℂ] ContinuumModeSpace N where
  toFun ψ k p := ((p 2 : ℝ) : ℂ) * ψ k p
  map_add' ψ φ := by ext k p; simp [mul_add]
  map_smul' c ψ := by ext k p; simp [mul_left_comm]

/-- Invertible Lorentz boost `(B_β ψ)_k(p) = ψ_k(Λ_{-β} p)` on the continuum carrier. -/
def continuumBoost (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)
    (γ β : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) (hγpos : 0 < γ) :
    ContinuumModeSpace N ≃ₗ[ℂ] ContinuumModeSpace N where
  toFun ψ k p := ψ k (boostMom (sigmaModeMass g k.val) γ (-β) p)
  invFun ψ k p := ψ k (boostMom (sigmaModeMass g k.val) γ β p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ψ := by
    ext k p
    have hm : 0 < sigmaModeMass g k.val :=
      lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k.val)
    exact congrArg (ψ k) (boostMom_inv hm hγ hγpos p)
  right_inv ψ := by
    ext k p
    have hm : 0 < sigmaModeMass g k.val :=
      lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k.val)
    have hγ' : γ ^ 2 * (1 - (-β) ^ 2) = 1 := by simpa using hγ
    have h := boostMom_inv hm hγ' hγpos p
    simpa only [neg_neg] using congrArg (ψ k) h

/-- **Exact relativistic boost covariance on the homogenized continuum**:
`B_β H B_β⁻¹ = γ (H + β P_3)`. -/
theorem continuum_boost_covariance (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)
    (γ β : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) (hγpos : 0 < γ) :
    (continuumBoost g hg N γ β hγ hγpos).conj (continuumHam g N) =
      ((γ : ℝ) : ℂ) • (continuumHam g N + ((β : ℝ) : ℂ) • continuumMom3 N) := by
  apply LinearMap.ext
  intro ψ
  ext k p
  have hm : 0 < sigmaModeMass g k.val :=
    lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k.val)
  have hγ' : γ ^ 2 * (1 - (-β) ^ 2) = 1 := by simpa using hγ
  have hdisp := (boostEnergy_eq_dispersion hm hγ' hγpos p).symm
  have hinv := boostMom_inv hm hγ' hγpos p
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.smul_apply, LinearMap.add_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    continuumBoost, continuumHam, continuumMom3, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.coe_symm_mk]
  have hinv' : boostMom (sigmaModeMass g k.val) γ β
      (boostMom (sigmaModeMass g k.val) γ (-β) p) = p := by
    simpa only [neg_neg] using hinv
  rw [hinv', hdisp]
  unfold boostEnergy
  push_cast
  ring

/-- **Exact resolution of `SigmaTower.no_opposite_boosts`**: on the homogenized
momentum continuum, opposite boosts satisfy `B_β H B_β⁻¹ + B_{-β} H B_{-β}⁻¹ = (2 γ) H`. -/
theorem continuum_opposite_boosts (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)
    (γ β : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) (hγpos : 0 < γ) :
    let hγ' : γ ^ 2 * (1 - (-β) ^ 2) = 1 := by simpa using hγ
    (continuumBoost g hg N γ β hγ hγpos).conj (continuumHam g N) +
      (continuumBoost g hg N γ (-β) hγ' hγpos).conj (continuumHam g N) =
      ((2 * γ : ℝ) : ℂ) • continuumHam g N := by
  intro hγ'
  rw [continuum_boost_covariance g hg N γ β hγ hγpos,
    continuum_boost_covariance g hg N γ (-β) hγ' hγpos]
  apply LinearMap.ext
  intro ψ
  ext k p
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

-- =====================================================================
-- Continuous spectral ray `[Δ_σ(g), ∞)` & relativistic mixed OS2 propagator
-- =====================================================================

/-- Spatial kinetic energy preserves the lower edge `Δ_σ(g)` and dominates local decay. -/
theorem continuum_dispersion_ge_gap (g : CartanFamily) (hg : isValidCompactSimple g)
    (k : ℕ) (p : SpatialMom) :
    sigmaCasimirMassGap g ≤ sigmaModeMass g k ∧
    sigmaModeMass g k ≤ dispersion (sigmaModeMass g k) p := by
  have hm := sigmaModeMass_ge_gap g hg k
  have hm_nonneg : 0 ≤ sigmaModeMass g k := le_trans (sigmaCasimirMassGap_pos g hg).le hm
  exact ⟨hm, mass_le_dispersion hm_nonneg p⟩

theorem continuum_decay_le_local (g : CartanFamily) (hg : isValidCompactSimple g)
    (k : ℕ) (p : SpatialMom) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t * dispersion (sigmaModeMass g k) p) ≤ Real.exp (-t * sigmaModeMass g k) ∧
    Real.exp (-t * sigmaModeMass g k) ≤ Real.exp (-t * sigmaCasimirMassGap g) := by
  have ⟨h1, h2⟩ := continuum_dispersion_ge_gap g hg k p
  exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_exp.mpr (by nlinarith)⟩

/-- Every energy `E ≥ Δ_σ(g)` is realized on the first mass shell (`k = 0`),
filling the entire continuous ray `[Δ_σ(g), ∞)`. -/
theorem spectrum_ray_attained (g : CartanFamily) (hg : isValidCompactSimple g)
    {E : ℝ} (hE : sigmaCasimirMassGap g ≤ E) :
    ∃ p : SpatialMom, dispersion (sigmaModeMass g 0) p = E := by
  have hΔ_pos : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hE_nonneg : 0 ≤ E := le_trans hΔ_pos.le hE
  have hdiff : 0 ≤ E ^ 2 - sigmaCasimirMassGap g ^ 2 := by nlinarith
  refine ⟨![0, 0, Real.sqrt (E ^ 2 - sigmaCasimirMassGap g ^ 2)], ?_⟩
  unfold dispersion spatialNormSq
  simp only [sigmaModeMass_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.sq_sqrt hdiff]
  rw [sub_add_cancel, Real.sqrt_sq hE_nonneg]

/-- Relativistic mixed time-momentum Källén–Lehmann propagator for `N + 1` σ-shells. -/
def mixedRelPropagator (g : CartanFamily) {N : ℕ} (w : Fin (N + 1) → ℝ)
    (t : ℝ) (p : SpatialMom) : ℝ :=
  ∑ k : Fin (N + 1),
    w k * Real.exp (-t * dispersion (sigmaModeMass g k.val) p) /
      (2 * dispersion (sigmaModeMass g k.val) p)

/-- Exact OS2 time-reflection positivity and uniform `Δ_σ(g)` exponential decay of
the relativistic mixed time-momentum propagator, for all spatial momenta `p ∈ ℝ³`. -/
theorem mixedRelPropagator_os2_and_decay (g : CartanFamily) (hg : isValidCompactSimple g)
    {N : ℕ} (w : Fin (N + 1) → ℝ) (hw : ∀ k, 0 ≤ w k) (p : SpatialMom) :
    (∀ (m : ℕ) (t : Fin m → ℝ) (c : Fin m → ℂ),
      (∑ i : Fin m, ∑ j : Fin m,
          (starRingEnd ℂ) (c i) * c j *
            ((mixedRelPropagator g w (t i + t j) p : ℝ) : ℂ)).im = 0 ∧
      0 ≤ (∑ i : Fin m, ∑ j : Fin m,
          (starRingEnd ℂ) (c i) * c j *
            ((mixedRelPropagator g w (t i + t j) p : ℝ) : ℂ)).re) ∧
    (∀ t : ℝ, 0 ≤ t →
      mixedRelPropagator g w t p ≤ Real.exp (-t * sigmaCasimirMassGap g) * mixedRelPropagator g w 0 p) := by
  constructor
  · intro m t c
    have hgram :
        (∑ i : Fin m, ∑ j : Fin m,
            (starRingEnd ℂ) (c i) * c j *
              ((mixedRelPropagator g w (t i + t j) p : ℝ) : ℂ)) =
        ((∑ k : Fin (N + 1),
            (w k / (2 * dispersion (sigmaModeMass g k.val) p)) *
              ‖∑ i : Fin m, c i * ((Real.exp (-t i * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ)‖ ^ 2
            : ℝ) : ℂ) := by
      have hterm (i j : Fin m) :
          (starRingEnd ℂ) (c i) * c j * ((mixedRelPropagator g w (t i + t j) p : ℝ) : ℂ) =
          ∑ k : Fin (N + 1),
            ((w k / (2 * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ) *
              ((starRingEnd ℂ) (c i * ((Real.exp (-t i * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ)) *
                (c j * ((Real.exp (-t j * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ))) := by
        unfold mixedRelPropagator
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hexp : Real.exp (-(t i + t j) * dispersion (sigmaModeMass g k.val) p) =
            Real.exp (-t i * dispersion (sigmaModeMass g k.val) p) *
              Real.exp (-t j * dispersion (sigmaModeMass g k.val) p) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp, map_mul, Complex.conj_ofReal]
        push_cast
        ring
      simp_rw [hterm]
      calc
        (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin (N + 1),
            ((w k / (2 * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ) *
              ((starRingEnd ℂ) (c i * ((Real.exp (-t i * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ)) *
                (c j * ((Real.exp (-t j * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ))))
            = ∑ i : Fin m, ∑ k : Fin (N + 1), ∑ j : Fin m,
                ((w k / (2 * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ) *
                  ((starRingEnd ℂ) (c i * ((Real.exp (-t i * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ)) *
                    (c j * ((Real.exp (-t j * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ))) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Fin (N + 1), ∑ i : Fin m, ∑ j : Fin m,
              ((w k / (2 * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ) *
                ((starRingEnd ℂ) (c i * ((Real.exp (-t i * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ)) *
                  (c j * ((Real.exp (-t j * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ))) :=
              Finset.sum_comm
        _ = ∑ k : Fin (N + 1),
              ((w k / (2 * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ) *
                (((‖∑ i : Fin m, c i * ((Real.exp (-t i * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp_rw [← Finset.mul_sum]
              congr 1
              have hsq :
                  (starRingEnd ℂ) (∑ i : Fin m, c i * ((Real.exp (-t i * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ)) *
                    (∑ j : Fin m, c j * ((Real.exp (-t j * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ)) =
                  ((‖∑ i : Fin m, c i * ((Real.exp (-t i * dispersion (sigmaModeMass g k.val) p) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
                rw [RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
              rw [← hsq, map_sum, Finset.sum_mul]
        _ = _ := by
              rw [Complex.ofReal_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Complex.ofReal_mul]
    rw [hgram, Complex.ofReal_im, Complex.ofReal_re]
    refine ⟨rfl, Finset.sum_nonneg fun k _ => ?_⟩
    have hm : 0 < sigmaModeMass g k.val :=
      lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k.val)
    have hdp : 0 < dispersion (sigmaModeMass g k.val) p := dispersion_pos hm p
    exact mul_nonneg (div_nonneg (hw k) (by positivity)) (sq_nonneg _)
  · intro t ht
    unfold mixedRelPropagator
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hm : 0 < sigmaModeMass g k.val :=
      lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k.val)
    have hdp : 0 < dispersion (sigmaModeMass g k.val) p := dispersion_pos hm p
    have hdec := (continuum_decay_le_local g hg k.val p ht).1.trans
      (continuum_decay_le_local g hg k.val p ht).2
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    have hpref : 0 ≤ w k / (2 * dispersion (sigmaModeMass g k.val) p) :=
      div_nonneg (hw k) (by positivity)
    calc
      w k * Real.exp (-t * dispersion (sigmaModeMass g k.val) p) /
          (2 * dispersion (sigmaModeMass g k.val) p)
          = (w k / (2 * dispersion (sigmaModeMass g k.val) p)) *
              Real.exp (-t * dispersion (sigmaModeMass g k.val) p) := by ring
      _ ≤ (w k / (2 * dispersion (sigmaModeMass g k.val) p)) *
            Real.exp (-t * sigmaCasimirMassGap g) :=
          mul_le_mul_of_nonneg_left hdec hpref
      _ = Real.exp (-t * sigmaCasimirMassGap g) *
            (w k / (2 * dispersion (sigmaModeMass g k.val) p)) := by ring

end

end PhysicsTree.Gauge.SigmaTower
