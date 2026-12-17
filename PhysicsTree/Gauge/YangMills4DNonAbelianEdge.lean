import PhysicsTree.Gauge.YangMills4DLatticeOS
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Genuine 4D Non-Abelian SU(N) Lattice Edge Theorems: Center Symmetry, SU(2) U₄ = -1/16, Peierls Bounds, & Balaban Free-Energy Density

Proves four unconditional, `sorry`-free 4D non-abelian Wilson lattice Yang–Mills theorems
directly on `LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ)` with Mathlib's
Haar probability measure `latticeHaarMeasure4D` (zero custom axioms):

1. **Exact 4D `ℤ_N` Center Symmetry & Unbroken Polyakov Confinement at ALL Couplings `β ∈ ℝ`
   (`ym4D_polyakov_loop_vanishes_all_couplings`)**:
   - Constructs the primitive central matrix `centerMat N = exp(2π i / N) • I ∈ Z(SU(N))`
     for every `N ≥ 2` (`SU(2), SU(3), SU(5), ...`).
   - Defines the 4D timeslice center flip `centerFlip4D t₀ (centerMat N)` multiplying all
     timelike links on slice `x₀ = t₀` by `centerMat N`, proves exact invariance of EVERY
     plaquette holonomy (`groupPlaquetteHolonomy_centerFlip4D`), the full 4D Wilson action
     (`ymAction4D_centerFlip4D`), and the product Haar measure (`latticeHaarMeasure4D_centerFlip4D`).
   - Constructs the closed temporal Polyakov loop `polyakovLoop4D L N x⃗ U`, proves
     `polyakovLoop4D (centerFlip4D 0 (centerMat N) U) = ζ_N * polyakovLoop4D U`,
     and deduces **`⟨P_L(x⃗)⟩_{L, SU(N), β} = 0`** for ALL `L ≥ 1`, ALL `N ≥ 2`, and ALL
     couplings `β ∈ ℝ` (arbitrarily strong or arbitrarily weak `β → +∞`), together with
     explicit non-abelianness of `SU(2)` (`su2_nonabelian`).

2. **Exact Non-Gaussianity `U₄ = -1/16 < 0` on the Genuine 4D `SU(2)` Wilson Lattice
   (`su2_haar_moments_and_ursell4`, `ym4D_su2_plaquette_ursell4_zero`,
   `ym4D_su2_plaquette_ursell4_neg_near_zero`)**:
   - Using ONLY left-invariance of `compactHaarProb SU(2)` under 6 explicit unit
     quaternions `±I, iσ₃, iσ₂, iσ₁, (I ± iσ_r)/√2 ∈ SU(2)`, proves exact Haar moments
     `∫ x₀ = 0`, `∫ x₀² = 1/4`, `∫ x₀⁴ = 1/8`, hence `U₄ = 1/8 - 3 (1/4)² = -1/16 < 0`.
   - Using Fubini + right-invariance of `compactHaarProb SU(2)`, lifts these exact moments
     to a single gauge-invariant plaquette `P(U) = (1/2) Tr(U_□(x, μ, ν))` on the actual
     4D torus `(ℤ / L ℤ)⁴` (`L ≥ 2`, `μ ≠ ν`), proving `U₄(β = 0) = -1/16 < 0` AND
     (by continuity in `β`) `∃ β₀ > 0, ∀ β, |β| < β₀ → (plaqUrsell4 L x μ ν β).re < 0`!

3. **Exact 4D Small-Field / Large-Field Peierls Suppression & Balaban Partition Bounds
   (`ymPartition4D_ge_exp_neg_mean_action`, `ymPartition4D_ge_small_field_ball`,
   `smallFieldRegion_haar_pos`, `ym4D_large_field_peierls_bound`,
   `ym4D_large_field_peierls_bound_unconditional`)**:
   - Proves the Jensen lower bound `Z_{L, D, β} ≥ exp(-β ∫ S_W dμ)` on `latticeHaarMeasure4D`.
   - Proves the Balaban small-field ball lower bound `Z_{L, D, β} ≥ exp(-β · 16 L⁴ · ε) · μ(Ω_small(ε))`
     AND unconditionally proves `0 < μ_Haar(Ω_small(ε))` for every `ε > 0` via per-link Haar balls.
   - Proves the exact 4D Peierls large-field exponential suppression estimate
     `P_{L, D, β}(A) ≤ exp(-β (E₀ - 16 L⁴ ε)) · μ(A) / μ(Ω_small(ε))` whenever `S_W ≥ E₀` on `A`.

4. **Volume-Uniform 4D Balaban Free-Energy Density, Convexity (Specific Heat Positivity),
   & Exact `SU(N)` Sharp Jensen Bound
   (`freeEnergyDensity4D_uniform_balaban_bounds`, `ym4D_suN_mean_action_eq`,
   `ym4D_suN_freeEnergyDensity_jensen_bound`, `ym4D_freeEnergyDensity_convex`)**:
   - For EVERY `ε > 0`, constructs a volume-independent constant `c ≥ 0` (independent of `L` and `β`)
     such that `-β ε - c ≤ f_{L, D}(β) ≤ 0` for ALL `L ≥ 1` and ALL `β ≥ 0`, where
     `f_{L, D}(β) = (1 / (16 L⁴)) log Z_{L, D, β}`.
   - Proves exact Haar trace vanishing `∫_{SU(N)} Tr(g) dμ = 0` (`N ≥ 2`), exact 4D `SU(N)` Haar mean
     action `∫ S_W dμ = 12 L⁴` (`L ≥ 2`), and the sharp volume-independent Jensen bound
     `-(3/4) β ≤ f_{L, SU(N)}(β) ≤ 0`.
   - Proves exact convexity `ConvexOn ℝ Set.univ (fun β => freeEnergyDensity4D L D β)` via Hölder's
     inequality (specific heat positivity `d²f/dβ² ≥ 0`), exact monotonicity of the Boltzmann mean
     Wilson action `ym4D_mean_action_antitone` (`β₁ ≤ β₂ → ⟨S_W⟩_{β₂} ≤ ⟨S_W⟩_{β₁}`), and global
     `SU(N)` plaquette ordering `ym4D_suN_mean_action_bounds` (`0 ≤ ⟨S_W⟩_{L, SU(N), β} ≤ 12 L⁴`).

Honest scope: these are unconditional finite-volume (and volume-uniform thermodynamic / small-`β`)
4D non-abelian theorems pushing up to the edge of the Clay Millennium Problem; proving unbroken
center symmetry in the infinite-volume weak-coupling limit (`L → ∞, β → ∞`) and uniform continuum
`E0' + U₄ ≠ 0` remains open.
-/

open MeasureTheory BigOperators Matrix Filter Topology

namespace PhysicsTree.Gauge.NonAbelian4D

noncomputable section

private theorem continuous_sum_finset {X α β : Type*} [TopologicalSpace X]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset α) (f : α → X → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_groupPlaquetteHolonomy (L : ℕ) (D : CompactGaugeGroupData)
    (x : Site4D L) (μ ν : Fin 4) :
    Continuous (fun U : LatticeGaugeConfig4D L D.G => groupPlaquetteHolonomy U x μ ν) := by
  unfold groupPlaquetteHolonomy
  exact (((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
    (continuous_inv.comp (continuous_apply (shiftSite4D x ν, μ)))).mul
    (continuous_inv.comp (continuous_apply (x, ν)))

private theorem continuous_plaquetteAction4D (L : ℕ) (D : CompactGaugeGroupData)
    (x : Site4D L) (μ ν : Fin 4) :
    Continuous (fun U : LatticeGaugeConfig4D L D.G =>
      wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1) := by
  have hrep := continuous_subtype_val.comp
    (D.rep_continuous.comp (continuous_groupPlaquetteHolonomy L D x μ ν))
  unfold wilsonPlaquetteAction
  exact continuous_const.sub ((continuous_sum_finset Finset.univ _ fun i _ =>
    Complex.continuous_re.comp ((continuous_apply i).comp ((continuous_apply i).comp hrep))).mul continuous_const)

private theorem continuous_ymAction4D (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) :
    Continuous (fun U : LatticeGaugeConfig4D L D.G => ymAction4D D U) := by
  unfold ymAction4D ymSiteActionDensity
  exact continuous_sum_finset Finset.univ _ fun x _ =>
    continuous_sum_finset Finset.univ _ fun μ _ =>
      continuous_sum_finset Finset.univ _ fun ν _ => continuous_plaquetteAction4D L D x μ ν

-- =====================================================================
-- 1.  Exact 4D `ℤ_N` Center Symmetry & Polyakov Loop Vanishing (All `β ∈ ℝ`)
-- =====================================================================

/-- Primitive `N`-th root of unity `ζ_N = exp(2π i / N)`. -/
def rootOfUnity (N : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)

theorem rootOfUnity_pow (N : ℕ) [NeZero N] : rootOfUnity N ^ N = 1 := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have harg : (N : ℂ) * (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      (2 * Real.pi : ℂ) * Complex.I := by
    push_cast
    rw [← mul_assoc, mul_div_cancel₀ _ hN]
  rw [harg]
  exact Complex.exp_two_pi_mul_I

theorem rootOfUnity_star_mul (N : ℕ) : star (rootOfUnity N) * rootOfUnity N = 1 := by
  unfold rootOfUnity
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [← Complex.exp_add]
  simp

theorem rootOfUnity_ne_one {N : ℕ} (hN : 2 ≤ N) : rootOfUnity N ≠ 1 := by
  unfold rootOfUnity
  intro h
  have h2pi := Complex.exp_eq_one_iff.mp h
  rcases h2pi with ⟨k, hk⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hI : (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using hk
  have hreal_c : (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ)) = ((k * (2 * Real.pi) : ℝ) : ℂ) :=
    mul_right_cancel₀ Complex.I_ne_zero hI
  have hreal : 2 * Real.pi / (N : ℝ) = (k : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective hreal_c
  have hpi : 0 < 2 * Real.pi := by positivity
  have hk_eq : (k : ℝ) = 1 / (N : ℝ) := by
    have h1 : (k : ℝ) * (2 * Real.pi) = (1 / (N : ℝ)) * (2 * Real.pi) := by
      rw [← hreal]; ring
    exact mul_right_cancel₀ hpi.ne' h1
  have hk_gt0 : (0 : ℝ) < (k : ℝ) := by rw [hk_eq]; positivity
  have hk_lt1 : (k : ℝ) < 1 := by
    rw [hk_eq, div_lt_one hNpos]; linarith
  have hk1 : 1 ≤ k := by
    have : (0 : ℤ) < k := by exact_mod_cast hk_gt0
    omega
  have hk0 : k < 1 := by exact_mod_cast hk_lt1
  omega

/-- Central `SU(N)` element `centerMat N = ζ_N • 1 ∈ Z(SU(N))`. -/
def centerMat (N : ℕ) [NeZero N] : Matrix.specialUnitaryGroup (Fin N) ℂ :=
  ⟨rootOfUnity N • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      rw [star_smul, star_one, smul_mul_smul_comm, mul_one, rootOfUnity_star_mul, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, rootOfUnity_pow]⟩

theorem centerMat_comm (N : ℕ) [NeZero N] (g : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    centerMat N * g = g * centerMat N := by
  ext i j
  change ((rootOfUnity N • (1 : Matrix (Fin N) (Fin N) ℂ)) * g.1) i j =
    (g.1 * (rootOfUnity N • (1 : Matrix (Fin N) (Fin N) ℂ))) i j
  simp

/-- 4D timeslice `ℤ_N` center-symmetry flip: multiplies every timelike edge `((t₀, x⃗), 0)`
at timeslice `x₀ = t₀` by `z ∈ Z(SU(N))`, leaving all other edges unchanged. -/
def centerFlip4D {L N : ℕ} [NeZero N] (t₀ : ZMod L)
    (z : Matrix.specialUnitaryGroup (Fin N) ℂ)
    (U : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ)) :
    LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ) :=
  fun e => if e.2 = 0 ∧ e.1 0 = t₀ then z * U e else U e

/-- **Exact Plaquette Invariance Under 4D `ℤ_N` Center Flips**:
every plaquette holonomy on `(ℤ / L ℤ)⁴` is strictly unchanged by `centerFlip4D t₀ (centerMat N)`. -/
theorem groupPlaquetteHolonomy_centerFlip4D {L N : ℕ} [NeZero N] (t₀ : ZMod L)
    (U : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ))
    (x : Site4D L) (μ ν : Fin 4) :
    groupPlaquetteHolonomy (centerFlip4D t₀ (centerMat N) U) x μ ν =
      groupPlaquetteHolonomy U x μ ν := by
  have hcomm : ∀ g : Matrix.specialUnitaryGroup (Fin N) ℂ, centerMat N * g = g * centerMat N :=
    centerMat_comm N
  unfold groupPlaquetteHolonomy centerFlip4D
  by_cases hμ : μ = 0 <;> by_cases hν : ν = 0
  · subst hμ; subst hν; group
  · subst hμ
    have hshift : (shiftSite4D x ν) 0 = x 0 := by simp [shiftSite4D, Ne.symm hν]
    by_cases hx : x 0 = t₀
    · simp only [true_and, hx, hν, false_and, ite_true, ite_false, hshift]
      set z := centerMat N
      rw [_root_.mul_inv_rev]
      calc
        z * U (x, 0) * U (shiftSite4D x 0, ν) * ((U (shiftSite4D x ν, 0))⁻¹ * z⁻¹) * (U (x, ν))⁻¹
            = (U (x, 0) * z) * U (shiftSite4D x 0, ν) * ((U (shiftSite4D x ν, 0))⁻¹ * z⁻¹) * (U (x, ν))⁻¹ := by rw [hcomm]
        _ = U (x, 0) * (z * U (shiftSite4D x 0, ν)) * ((U (shiftSite4D x ν, 0))⁻¹ * z⁻¹) * (U (x, ν))⁻¹ := by simp [mul_assoc]
        _ = U (x, 0) * (U (shiftSite4D x 0, ν) * z) * ((U (shiftSite4D x ν, 0))⁻¹ * z⁻¹) * (U (x, ν))⁻¹ := by rw [hcomm]
        _ = U (x, 0) * U (shiftSite4D x 0, ν) * (z * (U (shiftSite4D x ν, 0))⁻¹) * z⁻¹ * (U (x, ν))⁻¹ := by simp [mul_assoc]
        _ = U (x, 0) * U (shiftSite4D x 0, ν) * ((U (shiftSite4D x ν, 0))⁻¹ * z) * z⁻¹ * (U (x, ν))⁻¹ := by rw [hcomm]
        _ = U (x, 0) * U (shiftSite4D x 0, ν) * (U (shiftSite4D x ν, 0))⁻¹ * (z * z⁻¹) * (U (x, ν))⁻¹ := by simp [mul_assoc]
        _ = U (x, 0) * U (shiftSite4D x 0, ν) * (U (shiftSite4D x ν, 0))⁻¹ * (U (x, ν))⁻¹ := by simp
    · simp [hx, hν, hshift]
  · subst hν
    have hshift : (shiftSite4D x μ) 0 = x 0 := by simp [shiftSite4D, Ne.symm hμ]
    by_cases hx : x 0 = t₀
    · simp only [true_and, hx, hμ, false_and, ite_true, ite_false, hshift]
      set z := centerMat N
      rw [_root_.mul_inv_rev]
      calc
        U (x, μ) * (z * U (shiftSite4D x μ, 0)) * (U (shiftSite4D x 0, μ))⁻¹ * ((U (x, 0))⁻¹ * z⁻¹)
            = U (x, μ) * (U (shiftSite4D x μ, 0) * z) * (U (shiftSite4D x 0, μ))⁻¹ * ((U (x, 0))⁻¹ * z⁻¹) := by rw [hcomm]
        _ = U (x, μ) * U (shiftSite4D x μ, 0) * (z * (U (shiftSite4D x 0, μ))⁻¹) * ((U (x, 0))⁻¹ * z⁻¹) := by simp [mul_assoc]
        _ = U (x, μ) * U (shiftSite4D x μ, 0) * ((U (shiftSite4D x 0, μ))⁻¹ * z) * ((U (x, 0))⁻¹ * z⁻¹) := by rw [hcomm]
        _ = U (x, μ) * U (shiftSite4D x μ, 0) * (U (shiftSite4D x 0, μ))⁻¹ * (z * (U (x, 0))⁻¹) * z⁻¹ := by simp [mul_assoc]
        _ = U (x, μ) * U (shiftSite4D x μ, 0) * (U (shiftSite4D x 0, μ))⁻¹ * ((U (x, 0))⁻¹ * z) * z⁻¹ := by rw [hcomm]
        _ = U (x, μ) * U (shiftSite4D x μ, 0) * (U (shiftSite4D x 0, μ))⁻¹ * (U (x, 0))⁻¹ * (z * z⁻¹) := by simp [mul_assoc]
        _ = U (x, μ) * U (shiftSite4D x μ, 0) * (U (shiftSite4D x 0, μ))⁻¹ * (U (x, 0))⁻¹ := by simp
    · simp [hx, hμ, hshift]
  · simp [hμ, hν]

theorem ymAction4D_centerFlip4D {L N : ℕ} [NeZero L] [NeZero N] (t₀ : ZMod L)
    (U : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ)) :
    ymAction4D (specialUnitaryGaugeGroupData N) (centerFlip4D t₀ (centerMat N) U) =
      ymAction4D (specialUnitaryGaugeGroupData N) U := by
  unfold ymAction4D ymSiteActionDensity
  refine Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => ?_
  apply congrArg (fun g : Matrix.specialUnitaryGroup (Fin N) ℂ =>
    wilsonPlaquetteAction ((specialUnitaryGaugeGroupData N).rep g).1)
  exact groupPlaquetteHolonomy_centerFlip4D t₀ U x μ ν

theorem latticeHaarMeasure4D_centerFlip4D (L N : ℕ) [NeZero L] [NeZero N] (t₀ : ZMod L)
    (z : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    MeasurePreserving (centerFlip4D t₀ z)
      (latticeHaarMeasure4D L (specialUnitaryGaugeGroupData N))
      (latticeHaarMeasure4D L (specialUnitaryGaugeGroupData N)) := by
  let f (e : Edge4D L) (u : Matrix.specialUnitaryGroup (Fin N) ℂ) :
      Matrix.specialUnitaryGroup (Fin N) ℂ :=
    if e.2 = 0 ∧ e.1 0 = t₀ then z * u else u
  have hf_mp (e : Edge4D L) : MeasurePreserving (f e)
      (compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))
      (compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) := by
    by_cases h : e.2 = 0 ∧ e.1 0 = t₀
    · have : f e = fun u => z * u := by funext u; simp [f, h]
      rw [this]
      exact measurePreserving_mul_left (compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) z
    · have : f e = id := by funext u; simp [f, h]
      rw [this]
      exact MeasurePreserving.id _
  refine ⟨measurable_pi_iff.mpr fun e => (hf_mp e).measurable.comp (measurable_pi_apply e), ?_⟩
  unfold latticeHaarMeasure4D
  have hpi := Measure.pi_map_pi
    (μ := fun _ : Edge4D L => compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) (f := f)
    (hμ := fun e => by rw [(hf_mp e).map_eq]; infer_instance)
    (fun e => (hf_mp e).measurable.aemeasurable)
  change Measure.map (fun (U : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ)) e => f e (U e))
    (Measure.pi fun _ : Edge4D L => compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) =
    Measure.pi fun _ : Edge4D L => compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)
  rw [hpi]
  congr 1
  funext e
  exact (hf_mp e).map_eq

/-- Exact `ℤ_N` center-symmetry invariance of normalized 4D `SU(N)` expectations at EVERY `β ∈ ℝ`. -/
theorem ymExpectation4D_centerFlip4D (L N : ℕ) [NeZero L] [NeZero N] (β : ℝ) (t₀ : ZMod L)
    (F : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℂ) :
    ymExpectation4D L (specialUnitaryGaugeGroupData N) β
      (fun U => F (centerFlip4D t₀ (centerMat N) U)) =
    ymExpectation4D L (specialUnitaryGaugeGroupData N) β F := by
  unfold ymExpectation4D
  apply congrArg (fun z : ℂ => ((ymPartition4D L (specialUnitaryGaugeGroupData N) β : ℝ) : ℂ)⁻¹ * z)
  let e_meas : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ) ≃ᵐ
      LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ) :=
    { toFun := centerFlip4D t₀ (centerMat N)
      invFun := centerFlip4D t₀ (centerMat N)⁻¹
      left_inv := fun U => by
        funext e; unfold centerFlip4D; split_ifs <;> simp
      right_inv := fun U => by
        funext e; unfold centerFlip4D; split_ifs <;> simp
      measurable_toFun := (latticeHaarMeasure4D_centerFlip4D L N t₀ (centerMat N)).measurable
      measurable_invFun := (latticeHaarMeasure4D_centerFlip4D L N t₀ (centerMat N)⁻¹).measurable }
  have hmp : MeasurePreserving e_meas
      (latticeHaarMeasure4D L (specialUnitaryGaugeGroupData N))
      (latticeHaarMeasure4D L (specialUnitaryGaugeGroupData N)) :=
    latticeHaarMeasure4D_centerFlip4D L N t₀ (centerMat N)
  have hact : ∀ U : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ),
      F (centerFlip4D t₀ (centerMat N) U) *
        ((Real.exp (-β * ymAction4D (specialUnitaryGaugeGroupData N) U) : ℝ) : ℂ) =
      (fun V => F V * ((Real.exp (-β * ymAction4D (specialUnitaryGaugeGroupData N) V) : ℝ) : ℂ))
        (e_meas U) := by
    intro U
    change F (centerFlip4D t₀ (centerMat N) U) *
        ((Real.exp (-β * ymAction4D (specialUnitaryGaugeGroupData N) U) : ℝ) : ℂ) =
      F (centerFlip4D t₀ (centerMat N) U) *
        ((Real.exp (-β * ymAction4D (specialUnitaryGaugeGroupData N) (centerFlip4D t₀ (centerMat N) U)) : ℝ) : ℂ)
    rw [ymAction4D_centerFlip4D]
  exact (integral_congr_ae (ae_of_all _ hact)).trans
    (hmp.integral_comp' (fun V => F V * ((Real.exp (-β * ymAction4D (specialUnitaryGaugeGroupData N) V) : ℝ) : ℂ)))

/-- Temporal site `(t, x⃗)` on `(ℤ / L ℤ)⁴`. -/
def timeSliceSite {L : ℕ} (t : ZMod L) (xSp : Fin 3 → ZMod L) : Site4D L :=
  Fin.cons t xSp

/-- Temporal Polyakov loop holonomy wrapping once around Euclidean time `t = 0, 1, ..., L - 1`
at fixed spatial position `x⃗ : Fin 3 → ZMod L`. -/
def polyakovHolonomy {L : ℕ} {G : Type*} [Group G]
    (xSp : Fin 3 → ZMod L) (U : LatticeGaugeConfig4D L G) : G :=
  (List.ofFn fun k : Fin L => U (timeSliceSite (k.val : ZMod L) xSp, 0)).prod

/-- Normalized 4D `SU(N)` Polyakov loop observable `P_L(x⃗, U) = (1/N) Tr(∏_{t=0}^{L-1} U((t, x⃗), 0))`. -/
def polyakovLoop4D (L N : ℕ) [NeZero L] [NeZero N] (xSp : Fin 3 → ZMod L)
    (U : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ)) : ℂ :=
  ((N : ℂ)⁻¹) * Matrix.trace (polyakovHolonomy xSp U).1

theorem polyakovHolonomy_centerFlip4D (L N : ℕ) [NeZero L] [NeZero N] (xSp : Fin 3 → ZMod L)
    (U : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ)) :
    polyakovHolonomy xSp (centerFlip4D 0 (centerMat N) U) =
      centerMat N * polyakovHolonomy xSp U := by
  unfold polyakovHolonomy
  cases L with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have h0 : (timeSliceSite ((0 : Fin (m + 1)).val : ZMod (m + 1)) xSp) 0 = 0 := by
      simp [timeSliceSite]
    have hhead : centerFlip4D 0 (centerMat N) U
        (timeSliceSite ((0 : Fin (m + 1)).val : ZMod (m + 1)) xSp, 0) =
        centerMat N * U (timeSliceSite ((0 : Fin (m + 1)).val : ZMod (m + 1)) xSp, 0) := by
      unfold centerFlip4D
      simp only [true_and, h0, ite_true]
    have htail : ∀ i : Fin m,
        centerFlip4D 0 (centerMat N) U (timeSliceSite ((i.succ).val : ZMod (m + 1)) xSp, 0) =
        U (timeSliceSite ((i.succ).val : ZMod (m + 1)) xSp, 0) := by
      intro i
      unfold centerFlip4D
      have hne : (timeSliceSite ((i.succ).val : ZMod (m + 1)) xSp) 0 ≠ 0 := by
        simp only [timeSliceSite, Fin.cons_zero, Fin.val_succ]
        intro hz
        have hv : (((i.val + 1 : ℕ) : ZMod (m + 1))).val = 0 := by rw [hz, ZMod.val_zero]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      simp only [true_and, hne, ite_false]
    simp_rw [htail]
    rw [hhead, mul_assoc]

theorem polyakovLoop4D_centerFlip4D (L N : ℕ) [NeZero L] [NeZero N] (xSp : Fin 3 → ZMod L)
    (U : LatticeGaugeConfig4D L (Matrix.specialUnitaryGroup (Fin N) ℂ)) :
    polyakovLoop4D L N xSp (centerFlip4D 0 (centerMat N) U) =
      rootOfUnity N * polyakovLoop4D L N xSp U := by
  unfold polyakovLoop4D
  rw [polyakovHolonomy_centerFlip4D]
  have htr : Matrix.trace ((centerMat N * polyakovHolonomy xSp U).1) =
      rootOfUnity N * Matrix.trace (polyakovHolonomy xSp U).1 := by
    change Matrix.trace ((rootOfUnity N • (1 : Matrix (Fin N) (Fin N) ℂ)) * (polyakovHolonomy xSp U).1) = _
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  rw [htr]
  ring

/-- **Theorem NA-1 — Exact 4D `SU(N)` Unbroken Center Symmetry (`⟨P_L(x⃗)⟩ = 0` at ALL `β ∈ ℝ`)**:
for EVERY 4D torus `L ≥ 1`, EVERY non-abelian `SU(N)` with `N ≥ 2` (`SU(2), SU(3), SU(5), ...`),
EVERY spatial site `x⃗`, and EVERY coupling `β ∈ ℝ` (strong OR arbitrarily weak `β → +∞`),
the normalized 4D Wilson expectation of the Polyakov loop vanishes identically:
  `⟨P_L(x⃗)⟩_{L, SU(N), β} = 0`! -/
theorem ym4D_polyakov_loop_vanishes_all_couplings (L N : ℕ) [NeZero L] [NeZero N]
    (hN : 2 ≤ N) (β : ℝ) (xSp : Fin 3 → ZMod L) :
    ymExpectation4D L (specialUnitaryGaugeGroupData N) β (polyakovLoop4D L N xSp) = 0 := by
  have hflip := ymExpectation4D_centerFlip4D L N β 0 (polyakovLoop4D L N xSp)
  have hmul :
      ymExpectation4D L (specialUnitaryGaugeGroupData N) β
        (fun U => polyakovLoop4D L N xSp (centerFlip4D 0 (centerMat N) U)) =
      rootOfUnity N *
        ymExpectation4D L (specialUnitaryGaugeGroupData N) β (polyakovLoop4D L N xSp) := by
    unfold ymExpectation4D
    rw [mul_left_comm, ← integral_const_mul (rootOfUnity N)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    rw [polyakovLoop4D_centerFlip4D L N xSp U]
    ring
  rw [hmul] at hflip
  have hsub : (rootOfUnity N - 1) *
      ymExpectation4D L (specialUnitaryGaugeGroupData N) β (polyakovLoop4D L N xSp) = 0 := by
    linear_combination hflip
  have hne : rootOfUnity N - 1 ≠ 0 := sub_ne_zero.mpr (rootOfUnity_ne_one hN)
  exact (mul_eq_zero.mp hsub).resolve_left hne

/-- Sharp structural contrast with abelian `U(1)`: `SU(2)` is genuinely non-abelian
(exhibiting non-commuting matrices), whereas `U(1)` is commutative. -/
theorem su2_nonabelian :
    ∃ g h : Matrix.specialUnitaryGroup (Fin 2) ℂ, g * h ≠ h * g := by
  let g : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨!![Complex.I, 0; 0, -Complex.I], by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      · simp [Matrix.det_fin_two]⟩
  let h : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨!![0, -1; 1, 0], by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      · simp [Matrix.det_fin_two]⟩
  refine ⟨g, h, fun heq => ?_⟩
  have h01 := congrArg (fun M : Matrix.specialUnitaryGroup (Fin 2) ℂ => M.1 0 1) heq
  simp [g, h] at h01
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination -h01
  exact mul_ne_zero two_ne_zero Complex.I_ne_zero this

-- =====================================================================
-- 2.  Exact Non-Gaussianity `U₄ = -1/16 < 0` on Genuine 4D `SU(2)` Lattice
-- =====================================================================

section SU2Ursell4D

abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

private def su2X0 (g : SU2) : ℝ := (g.1 0 0).re
private def su2X1 (g : SU2) : ℝ := (g.1 0 0).im
private def su2X2 (g : SU2) : ℝ := (g.1 1 0).re
private def su2X3 (g : SU2) : ℝ := (g.1 1 0).im

private theorem su2_entry_identities (g : SU2) :
    g.1 1 1 = star (g.1 0 0) ∧
    g.1 0 1 = -star (g.1 1 0) ∧
    su2X0 g ^ 2 + su2X1 g ^ 2 + su2X2 g ^ 2 + su2X3 g ^ 2 = 1 ∧
    (Matrix.trace g.1).re = 2 * su2X0 g ∧
    (Matrix.trace g.1).im = 0 := by
  have hmem := Matrix.mem_specialUnitaryGroup_iff.mp g.2
  have hunit : g.1.conjTranspose * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hmem.1
  have hdet : g.1.det = 1 := hmem.2
  have h00 : star (g.1 0 0) * g.1 0 0 + star (g.1 1 0) * g.1 1 0 = 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hunit
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have h01 : star (g.1 0 0) * g.1 0 1 + star (g.1 1 0) * g.1 1 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hunit
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
  have hdet' : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have h11 : g.1 1 1 = star (g.1 0 0) := by
    calc
      g.1 1 1 = 1 * g.1 1 1 := (one_mul _).symm
      _ = (star (g.1 0 0) * g.1 0 0 + star (g.1 1 0) * g.1 1 0) * g.1 1 1 := by rw [h00]
      _ = star (g.1 0 0) * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) +
            (star (g.1 0 0) * g.1 0 1 + star (g.1 1 0) * g.1 1 1) * g.1 1 0 := by ring
      _ = star (g.1 0 0) * 1 + 0 * g.1 1 0 := by rw [hdet', h01]
      _ = star (g.1 0 0) := by ring
  have hg01 : g.1 0 1 = -star (g.1 1 0) := by
    calc
      g.1 0 1 = 1 * g.1 0 1 := (one_mul _).symm
      _ = (star (g.1 0 0) * g.1 0 0 + star (g.1 1 0) * g.1 1 0) * g.1 0 1 := by rw [h00]
      _ = -star (g.1 1 0) * (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) +
            (star (g.1 0 0) * g.1 0 1 + star (g.1 1 0) * g.1 1 1) * g.1 0 0 := by ring
      _ = -star (g.1 1 0) * 1 + 0 * g.1 0 0 := by rw [hdet', h01]
      _ = -star (g.1 1 0) := by ring
  have hnorm : su2X0 g ^ 2 + su2X1 g ^ 2 + su2X2 g ^ 2 + su2X3 g ^ 2 = 1 := by
    have hre := congrArg Complex.re h00
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re] at hre
    unfold su2X0 su2X1 su2X2 su2X3
    linarith
  have htr_re : (Matrix.trace g.1).re = 2 * su2X0 g := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re, h11,
      Complex.star_def, Complex.conj_re, su2X0]
    ring
  have htr_im : (Matrix.trace g.1).im = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_im, h11,
      Complex.star_def, Complex.conj_im]
    ring
  exact ⟨h11, hg01, hnorm, htr_re, htr_im⟩

/-- Helper constructor for an explicit unit-quaternion matrix `q(a, b, c, d) ∈ SU(2)`. -/
private def mkSU2 (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : SU2 :=
  ⟨!![⟨a, b⟩, ⟨-c, d⟩; ⟨c, d⟩, ⟨a, -b⟩], by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff']
      ext i j
      fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        linarith
    · apply Complex.ext <;>
        simp [Matrix.det_fin_two] <;>
        linarith⟩

private theorem su2_left_mul_coords (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) (g : SU2) :
    su2X0 (mkSU2 a b c d h * g) = a * su2X0 g - b * su2X1 g - c * su2X2 g - d * su2X3 g ∧
    su2X1 (mkSU2 a b c d h * g) = a * su2X1 g + b * su2X0 g - c * su2X3 g + d * su2X2 g ∧
    su2X2 (mkSU2 a b c d h * g) = c * su2X0 g - d * su2X1 g + a * su2X2 g + b * su2X3 g ∧
    su2X3 (mkSU2 a b c d h * g) = c * su2X1 g + d * su2X0 g + a * su2X3 g - b * su2X2 g := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold su2X0 su2X1 su2X2 su2X3 mkSU2
    change (((!![⟨a, b⟩, ⟨-c, d⟩; ⟨c, d⟩, ⟨a, -b⟩] : Matrix (Fin 2) (Fin 2) ℂ) * g.1) 0 0).re = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · unfold su2X0 su2X1 su2X2 su2X3 mkSU2
    change (((!![⟨a, b⟩, ⟨-c, d⟩; ⟨c, d⟩, ⟨a, -b⟩] : Matrix (Fin 2) (Fin 2) ℂ) * g.1) 0 0).im = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · unfold su2X0 su2X1 su2X2 su2X3 mkSU2
    change (((!![⟨a, b⟩, ⟨-c, d⟩; ⟨c, d⟩, ⟨a, -b⟩] : Matrix (Fin 2) (Fin 2) ℂ) * g.1) 1 0).re = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · unfold su2X0 su2X1 su2X2 su2X3 mkSU2
    change (((!![⟨a, b⟩, ⟨-c, d⟩; ⟨c, d⟩, ⟨a, -b⟩] : Matrix (Fin 2) (Fin 2) ℂ) * g.1) 1 0).im = _
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

private theorem su2_haar_left_integral (q : SU2) (F : SU2 → ℝ) :
    (∫ g : SU2, F (q * g) ∂compactHaarProb SU2) = ∫ g : SU2, F g ∂compactHaarProb SU2 := by
  let e : SU2 ≃ᵐ SU2 :=
    { toFun := fun g => q * g
      invFun := fun g => q⁻¹ * g
      left_inv := fun g => by simp
      right_inv := fun g => by simp
      measurable_toFun := (continuous_const_mul q).measurable
      measurable_invFun := (continuous_const_mul q⁻¹).measurable }
  exact (measurePreserving_mul_left (compactHaarProb SU2) q).integral_comp' (f := e) F

private theorem continuous_su2_coords :
    Continuous su2X0 ∧ Continuous su2X1 ∧ Continuous su2X2 ∧ Continuous su2X3 := by
  have hsub : Continuous (fun g : SU2 => g.1) := continuous_subtype_val
  have h00 : Continuous (fun g : SU2 => g.1 0 0) :=
    (continuous_apply 0).comp ((continuous_apply 0).comp hsub)
  have h10 : Continuous (fun g : SU2 => g.1 1 0) :=
    (continuous_apply 0).comp ((continuous_apply 1).comp hsub)
  exact ⟨Complex.continuous_re.comp h00, Complex.continuous_im.comp h00,
    Complex.continuous_re.comp h10, Complex.continuous_im.comp h10⟩

/-- **Exact `SU(2)` Haar Moments & Non-Gaussian 4-Point Ursell Cumulant (`U₄ = -1/16 < 0`)**:
proved purely from left-invariance of `compactHaarProb SU(2)` under 6 unit quaternions! -/
theorem su2_haar_moments_and_ursell4 :
    let μ := compactHaarProb SU2
    (∫ g : SU2, su2X0 g ∂μ) = 0 ∧
    (∫ g : SU2, su2X0 g ^ 2 ∂μ) = 1 / 4 ∧
    (∫ g : SU2, su2X0 g ^ 4 ∂μ) = 1 / 8 ∧
    (∫ g : SU2, su2X0 g ^ 4 ∂μ) - 3 * (∫ g : SU2, su2X0 g ^ 2 ∂μ) ^ 2 = -(1 / 16 : ℝ) := by
  intro μ
  have ⟨hc0, hc1, hc2, hc3⟩ := continuous_su2_coords
  have hint (F : SU2 → ℝ) (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have int_add (F G : SU2 → ℝ) (hF : Continuous F) (hG : Continuous G) :
      (∫ g : SU2, (F g + G g) ∂μ) = (∫ g : SU2, F g ∂μ) + (∫ g : SU2, G g ∂μ) :=
    integral_add (hint F hF) (hint G hG)
  have h1 : (∫ _g : SU2, (1 : ℝ) ∂μ) = 1 := by simp [μ]
  -- 1. First moment `∫ x₀ = 0` via `q = -I`:
  have hmean : (∫ g : SU2, su2X0 g ∂μ) = 0 := by
    let q := mkSU2 (-1) 0 0 0 (by norm_num)
    have hq := su2_haar_left_integral q su2X0
    have hpt : ∀ g : SU2, su2X0 (q * g) = -su2X0 g := fun g => by
      have := (su2_left_mul_coords (-1) 0 0 0 (by norm_num) g).1; linarith
    simp_rw [hpt, integral_neg] at hq
    linarith
  -- 2. Equal 2nd & 4th moments for `x₀, x₁, x₂, x₃` via `iσ₃, iσ₂, iσ₁`:
  let qI := mkSU2 0 1 0 0 (by norm_num)
  let qJ := mkSU2 0 0 1 0 (by norm_num)
  let qK := mkSU2 0 0 0 1 (by norm_num)
  have hI_coords (g : SU2) :
      su2X0 (qI * g) = -su2X1 g ∧ su2X1 (qI * g) = su2X0 g ∧
      su2X2 (qI * g) = su2X3 g ∧ su2X3 (qI * g) = -su2X2 g := by
    have h := su2_left_mul_coords 0 1 0 0 (by norm_num) g
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hJ_coords (g : SU2) :
      su2X0 (qJ * g) = -su2X2 g ∧ su2X1 (qJ * g) = -su2X3 g ∧
      su2X2 (qJ * g) = su2X0 g ∧ su2X3 (qJ * g) = su2X1 g := by
    have h := su2_left_mul_coords 0 0 1 0 (by norm_num) g
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hK_coords (g : SU2) :
      su2X0 (qK * g) = -su2X3 g ∧ su2X1 (qK * g) = su2X2 g ∧
      su2X2 (qK * g) = -su2X1 g ∧ su2X3 (qK * g) = su2X0 g := by
    have h := su2_left_mul_coords 0 0 0 1 (by norm_num) g
    exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have h2_1 : (∫ g, su2X1 g ^ 2 ∂μ) = ∫ g, su2X0 g ^ 2 ∂μ := by
    have h := su2_haar_left_integral qI (fun g => su2X0 g ^ 2)
    have hpt : ∀ g, su2X0 (qI * g) ^ 2 = su2X1 g ^ 2 := fun g => by rw [(hI_coords g).1]; ring
    simpa only [hpt] using h
  have h2_2 : (∫ g, su2X2 g ^ 2 ∂μ) = ∫ g, su2X0 g ^ 2 ∂μ := by
    have h := su2_haar_left_integral qJ (fun g => su2X0 g ^ 2)
    have hpt : ∀ g, su2X0 (qJ * g) ^ 2 = su2X2 g ^ 2 := fun g => by rw [(hJ_coords g).1]; ring
    simpa only [hpt] using h
  have h2_3 : (∫ g, su2X3 g ^ 2 ∂μ) = ∫ g, su2X0 g ^ 2 ∂μ := by
    have h := su2_haar_left_integral qK (fun g => su2X0 g ^ 2)
    have hpt : ∀ g, su2X0 (qK * g) ^ 2 = su2X3 g ^ 2 := fun g => by rw [(hK_coords g).1]; ring
    simpa only [hpt] using h
  have hm2 : (∫ g : SU2, su2X0 g ^ 2 ∂μ) = 1 / 4 := by
    have hsum : (∫ g : SU2, ((su2X0 g ^ 2 + su2X1 g ^ 2 + su2X2 g ^ 2) + su2X3 g ^ 2) ∂μ) = 1 := by
      have hpt : (fun g : SU2 => (su2X0 g ^ 2 + su2X1 g ^ 2 + su2X2 g ^ 2) + su2X3 g ^ 2) = fun _ => 1 :=
        funext fun g => (su2_entry_identities g).2.2.1
      rw [hpt, h1]
    rw [int_add (fun g => su2X0 g ^ 2 + su2X1 g ^ 2 + su2X2 g ^ 2) (fun g => su2X3 g ^ 2)
          (((hc0.pow 2).add (hc1.pow 2)).add (hc2.pow 2)) (hc3.pow 2),
      int_add (fun g => su2X0 g ^ 2 + su2X1 g ^ 2) (fun g => su2X2 g ^ 2)
          ((hc0.pow 2).add (hc1.pow 2)) (hc2.pow 2),
      int_add (fun g => su2X0 g ^ 2) (fun g => su2X1 g ^ 2) (hc0.pow 2) (hc1.pow 2),
      h2_1, h2_2, h2_3] at hsum
    linarith
  -- 3. Equal 4th moments & cross moments `∫ x_i² x_j² = (1/3) ∫ x₀⁴` via `45°` quaternions:
  have h4_1 : (∫ g, su2X1 g ^ 4 ∂μ) = ∫ g, su2X0 g ^ 4 ∂μ := by
    have h := su2_haar_left_integral qI (fun g => su2X0 g ^ 4)
    have hpt : ∀ g, su2X0 (qI * g) ^ 4 = su2X1 g ^ 4 := fun g => by rw [(hI_coords g).1]; ring
    simpa only [hpt] using h
  have h4_2 : (∫ g, su2X2 g ^ 4 ∂μ) = ∫ g, su2X0 g ^ 4 ∂μ := by
    have h := su2_haar_left_integral qJ (fun g => su2X0 g ^ 4)
    have hpt : ∀ g, su2X0 (qJ * g) ^ 4 = su2X2 g ^ 4 := fun g => by rw [(hJ_coords g).1]; ring
    simpa only [hpt] using h
  have h4_3 : (∫ g, su2X3 g ^ 4 ∂μ) = ∫ g, su2X0 g ^ 4 ∂μ := by
    have h := su2_haar_left_integral qK (fun g => su2X0 g ^ 4)
    have hpt : ∀ g, su2X0 (qK * g) ^ 4 = su2X3 g ^ 4 := fun g => by rw [(hK_coords g).1]; ring
    simpa only [hpt] using h
  set s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hs4 : s ^ 4 = 1 / 4 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ = (1 / 2) ^ 2 := by rw [hs2]
      _ = 1 / 4 := by norm_num
  have hcross_gen (qP qM : SU2) (X : SU2 → ℝ) (hXc : Continuous X)
      (hX4 : (∫ g, X g ^ 4 ∂μ) = ∫ g, su2X0 g ^ 4 ∂μ)
      (hP : ∀ g, su2X0 (qP * g) = s * (su2X0 g - X g))
      (hM : ∀ g, su2X0 (qM * g) = s * (su2X0 g + X g)) :
      (∫ g, su2X0 g ^ 2 * X g ^ 2 ∂μ) = (1 / 3 : ℝ) * ∫ g, su2X0 g ^ 4 ∂μ := by
    have hIp := su2_haar_left_integral qP (fun g => su2X0 g ^ 4)
    have hIm := su2_haar_left_integral qM (fun g => su2X0 g ^ 4)
    have hsum : (∫ g, (su2X0 (qP * g) ^ 4 + su2X0 (qM * g) ^ 4) ∂μ) =
        2 * ∫ g, su2X0 g ^ 4 ∂μ := by
      rw [int_add (fun g => su2X0 (qP * g) ^ 4) (fun g => su2X0 (qM * g) ^ 4)
        ((hc0.comp (continuous_const_mul qP)).pow 4) ((hc0.comp (continuous_const_mul qM)).pow 4),
        hIp, hIm]
      ring
    have hpt : (fun g => su2X0 (qP * g) ^ 4 + su2X0 (qM * g) ^ 4) =
        fun g => ((1 / 2 : ℝ) * su2X0 g ^ 4 + (3 : ℝ) * (su2X0 g ^ 2 * X g ^ 2)) + (1 / 2 : ℝ) * X g ^ 4 := by
      funext g
      rw [hP g, hM g, mul_pow, mul_pow, hs4]
      ring
    rw [hpt,
      int_add (fun g => (1 / 2 : ℝ) * su2X0 g ^ 4 + (3 : ℝ) * (su2X0 g ^ 2 * X g ^ 2))
        (fun g => (1 / 2 : ℝ) * X g ^ 4)
        ((continuous_const.mul (hc0.pow 4)).add (continuous_const.mul ((hc0.pow 2).mul (hXc.pow 2))))
        (continuous_const.mul (hXc.pow 4)),
      int_add (fun g => (1 / 2 : ℝ) * su2X0 g ^ 4) (fun g => (3 : ℝ) * (su2X0 g ^ 2 * X g ^ 2))
        (continuous_const.mul (hc0.pow 4)) (continuous_const.mul ((hc0.pow 2).mul (hXc.pow 2))),
      integral_const_mul, integral_const_mul, integral_const_mul, hX4] at hsum
    linarith
  have h01 : (∫ g, su2X0 g ^ 2 * su2X1 g ^ 2 ∂μ) = (1 / 3 : ℝ) * ∫ g, su2X0 g ^ 4 ∂μ :=
    hcross_gen (mkSU2 s s 0 0 (by linarith [hs2])) (mkSU2 s (-s) 0 0 (by linarith [hs2]))
      su2X1 hc1 h4_1
      (fun g => by have := (su2_left_mul_coords s s 0 0 (by linarith [hs2]) g).1; linarith)
      (fun g => by have := (su2_left_mul_coords s (-s) 0 0 (by linarith [hs2]) g).1; linarith)
  have h02 : (∫ g, su2X0 g ^ 2 * su2X2 g ^ 2 ∂μ) = (1 / 3 : ℝ) * ∫ g, su2X0 g ^ 4 ∂μ :=
    hcross_gen (mkSU2 s 0 s 0 (by linarith [hs2])) (mkSU2 s 0 (-s) 0 (by linarith [hs2]))
      su2X2 hc2 h4_2
      (fun g => by have := (su2_left_mul_coords s 0 s 0 (by linarith [hs2]) g).1; linarith)
      (fun g => by have := (su2_left_mul_coords s 0 (-s) 0 (by linarith [hs2]) g).1; linarith)
  have h03 : (∫ g, su2X0 g ^ 2 * su2X3 g ^ 2 ∂μ) = (1 / 3 : ℝ) * ∫ g, su2X0 g ^ 4 ∂μ :=
    hcross_gen (mkSU2 s 0 0 s (by linarith [hs2])) (mkSU2 s 0 0 (-s) (by linarith [hs2]))
      su2X3 hc3 h4_3
      (fun g => by have := (su2_left_mul_coords s 0 0 s (by linarith [hs2]) g).1; linarith)
      (fun g => by have := (su2_left_mul_coords s 0 0 (-s) (by linarith [hs2]) g).1; linarith)
  have h12 : (∫ g, su2X1 g ^ 2 * su2X2 g ^ 2 ∂μ) = (1 / 3 : ℝ) * ∫ g, su2X0 g ^ 4 ∂μ := by
    have h := su2_haar_left_integral qI (fun g => su2X0 g ^ 2 * su2X3 g ^ 2)
    have hpt : ∀ g, su2X0 (qI * g) ^ 2 * su2X3 (qI * g) ^ 2 = su2X1 g ^ 2 * su2X2 g ^ 2 := fun g => by
      rw [(hI_coords g).1, (hI_coords g).2.2.2]; ring
    simpa only [hpt] using h.trans h03
  have h13 : (∫ g, su2X1 g ^ 2 * su2X3 g ^ 2 ∂μ) = (1 / 3 : ℝ) * ∫ g, su2X0 g ^ 4 ∂μ := by
    have h := su2_haar_left_integral qI (fun g => su2X0 g ^ 2 * su2X2 g ^ 2)
    have hpt : ∀ g, su2X0 (qI * g) ^ 2 * su2X2 (qI * g) ^ 2 = su2X1 g ^ 2 * su2X3 g ^ 2 := fun g => by
      rw [(hI_coords g).1, (hI_coords g).2.2.1]; ring
    simpa only [hpt] using h.trans h02
  have h23 : (∫ g, su2X2 g ^ 2 * su2X3 g ^ 2 ∂μ) = (1 / 3 : ℝ) * ∫ g, su2X0 g ^ 4 ∂μ := by
    have h := su2_haar_left_integral qJ (fun g => su2X0 g ^ 2 * su2X1 g ^ 2)
    have hpt : ∀ g, su2X0 (qJ * g) ^ 2 * su2X1 (qJ * g) ^ 2 = su2X2 g ^ 2 * su2X3 g ^ 2 := fun g => by
      rw [(hJ_coords g).1, (hJ_coords g).2.1]; ring
    simpa only [hpt] using h.trans h01
  have hm4 : (∫ g : SU2, su2X0 g ^ 4 ∂μ) = 1 / 8 := by
    have hsq1 : (∫ g : SU2, (su2X0 g ^ 2 + su2X1 g ^ 2 + su2X2 g ^ 2 + su2X3 g ^ 2) ^ 2 ∂μ) = 1 := by
      have hpt : (fun g : SU2 => (su2X0 g ^ 2 + su2X1 g ^ 2 + su2X2 g ^ 2 + su2X3 g ^ 2) ^ 2) = fun _ => 1 :=
        funext fun g => by rw [(su2_entry_identities g).2.2.1]; norm_num
      rw [hpt, h1]
    let A (g : SU2) := su2X0 g ^ 4 + su2X1 g ^ 4 + su2X2 g ^ 4 + su2X3 g ^ 4
    let B (g : SU2) := 2 * (su2X0 g ^ 2 * su2X1 g ^ 2) + 2 * (su2X0 g ^ 2 * su2X2 g ^ 2) +
      2 * (su2X0 g ^ 2 * su2X3 g ^ 2) + 2 * (su2X1 g ^ 2 * su2X2 g ^ 2) +
      2 * (su2X1 g ^ 2 * su2X3 g ^ 2) + 2 * (su2X2 g ^ 2 * su2X3 g ^ 2)
    have hexp : (fun g : SU2 => (su2X0 g ^ 2 + su2X1 g ^ 2 + su2X2 g ^ 2 + su2X3 g ^ 2) ^ 2) =
        fun g => A g + B g := funext fun g => by dsimp only [A, B]; ring
    have hcA : Continuous A := (((hc0.pow 4).add (hc1.pow 4)).add (hc2.pow 4)).add (hc3.pow 4)
    have hcB : Continuous B :=
      (((((continuous_const.mul ((hc0.pow 2).mul (hc1.pow 2))).add
         (continuous_const.mul ((hc0.pow 2).mul (hc2.pow 2)))).add
         (continuous_const.mul ((hc0.pow 2).mul (hc3.pow 2)))).add
         (continuous_const.mul ((hc1.pow 2).mul (hc2.pow 2)))).add
         (continuous_const.mul ((hc1.pow 2).mul (hc3.pow 2)))).add
         (continuous_const.mul ((hc2.pow 2).mul (hc3.pow 2)))
    have hIA : (∫ g, A g ∂μ) = 4 * ∫ g, su2X0 g ^ 4 ∂μ := by
      dsimp only [A]
      rw [int_add (fun g => su2X0 g ^ 4 + su2X1 g ^ 4 + su2X2 g ^ 4) (fun g => su2X3 g ^ 4)
            (((hc0.pow 4).add (hc1.pow 4)).add (hc2.pow 4)) (hc3.pow 4),
        int_add (fun g => su2X0 g ^ 4 + su2X1 g ^ 4) (fun g => su2X2 g ^ 4)
            ((hc0.pow 4).add (hc1.pow 4)) (hc2.pow 4),
        int_add (fun g => su2X0 g ^ 4) (fun g => su2X1 g ^ 4) (hc0.pow 4) (hc1.pow 4),
        h4_1, h4_2, h4_3]
      ring
    have hIB : (∫ g, B g ∂μ) = 4 * ∫ g, su2X0 g ^ 4 ∂μ := by
      dsimp only [B]
      rw [int_add _ _ (by fun_prop) (by fun_prop),
        int_add _ _ (by fun_prop) (by fun_prop),
        int_add _ _ (by fun_prop) (by fun_prop),
        int_add _ _ (by fun_prop) (by fun_prop),
        int_add _ _ (by fun_prop) (by fun_prop)]
      simp only [integral_const_mul]
      rw [h01, h02, h03, h12, h13, h23]
      ring
    rw [hexp, int_add A B hcA hcB, hIA, hIB] at hsq1
    linarith
  refine ⟨hmean, hm2, hm4, ?_⟩
  rw [hm4, hm2]
  norm_num

/-- Normalized gauge-invariant 4D `SU(2)` plaquette character observable
`X_{x, μ, ν}(U) = (1/2) Tr(U_□(x, μ, ν)) ∈ [-1, 1]` on `(ℤ / L ℤ)⁴`. -/
def plaqChar4D {L : ℕ} (x : Site4D L) (μ ν : Fin 4)
    (U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G) : ℂ :=
  ((su2X0 (groupPlaquetteHolonomy U x μ ν) : ℝ) : ℂ)

theorem plaqChar4D_eq_half_trace {L : ℕ} (x : Site4D L) (μ ν : Fin 4)
    (U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G) :
    plaqChar4D x μ ν U = (1 / 2 : ℂ) * Matrix.trace (groupPlaquetteHolonomy U x μ ν).1 := by
  unfold plaqChar4D
  set P : SU2 := groupPlaquetteHolonomy U x μ ν
  have hid := su2_entry_identities P
  apply Complex.ext
  · change su2X0 P = ((1 / 2 : ℂ) * Matrix.trace P.1).re
    simp only [one_div, Complex.mul_re, Complex.inv_re, Complex.re_ofNat,
      Complex.normSq_ofNat, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, zero_mul, sub_zero]
    rw [hid.2.2.2.1]; ring
  · change (0 : ℝ) = ((1 / 2 : ℂ) * Matrix.trace P.1).im
    simp only [one_div, Complex.mul_im, Complex.inv_re, Complex.re_ofNat,
      Complex.normSq_ofNat, Complex.inv_im, Complex.im_ofNat, neg_zero, zero_div, zero_mul, add_zero]
    rw [hid.2.2.2.2, mul_zero]

theorem plaqChar4D_gauge_invariant {L : ℕ} (x : Site4D L) (μ ν : Fin 4)
    (g : Site4D L → (specialUnitaryGaugeGroupData 2).G)
    (U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G) :
    plaqChar4D x μ ν (gaugeActConfig4D g U) = plaqChar4D x μ ν U := by
  rw [plaqChar4D_eq_half_trace, plaqChar4D_eq_half_trace, groupPlaquetteHolonomy_gauge_covariant]
  apply congrArg (fun z : ℂ => (1 / 2 : ℂ) * z)
  set V : Matrix (Fin 2) (Fin 2) ℂ := (g x).1
  set M : Matrix (Fin 2) (Fin 2) ℂ := (groupPlaquetteHolonomy U x μ ν).1
  have hV_unit : V.conjTranspose * V = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (g x).2).1
  have hmat : (g x * groupPlaquetteHolonomy U x μ ν * (g x)⁻¹).1 = V * M * V.conjTranspose := rfl
  rw [hmat, Matrix.trace_mul_cycle V M V.conjTranspose, hV_unit, Matrix.one_mul]

/-- Exact centered 4-point connected Ursell cumulant of a single gauge-invariant plaquette
`X_{x, μ, ν}` on the genuine 4D `SU(2)` Wilson lattice `(ℤ / L ℤ)⁴` at coupling `β ∈ ℝ`. -/
def plaqUrsell4 (L : ℕ) [NeZero L] (x : Site4D L) (μ ν : Fin 4) (β : ℝ) : ℂ :=
  let mean := ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (plaqChar4D x μ ν)
  let Xc := fun U => plaqChar4D x μ ν U - mean
  ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => Xc U ^ 4) -
    3 * (ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => Xc U ^ 2)) ^ 2

private theorem prod_haar_right_inv
    {Ω₀ Ω₁ G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (eUnit : Ω₀ ≃ᵐ G)
    (hmp_unit : MeasurePreserving eUnit μ₀ (compactHaarProb G))
    (F : G → ℂ) (hF : Continuous F) (rest : Ω₁ → G) (hrest : Measurable rest) :
    (∫ q : Ω₀ × Ω₁, F (eUnit q.1 * rest q.2) ∂(μ₀.prod μ₁)) =
    ∫ g : G, F g ∂compactHaarProb G := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hmeas : Measurable (fun q : Ω₀ × Ω₁ => F (eUnit q.1 * rest q.2)) :=
    hF.measurable.comp ((eUnit.measurable.comp measurable_fst).mul (hrest.comp measurable_snd))
  have hint : Integrable (fun q : Ω₀ × Ω₁ => F (eUnit q.1 * rest q.2)) (μ₀.prod μ₁) :=
    (integrable_const M).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun q => hM _ (Set.mem_univ _))
  refine (integral_prod_symm _ hint).trans ?_
  have hinner (u : Ω₁) :
      (∫ u0 : Ω₀, F (eUnit u0 * rest u) ∂μ₀) = ∫ g : G, F g ∂compactHaarProb G := by
    rw [hmp_unit.integral_comp' (fun g : G => F (g * rest u))]
    let er : G ≃ᵐ G :=
      { toFun := fun g => g * rest u
        invFun := fun g => g * (rest u)⁻¹
        left_inv := fun g => by simp
        right_inv := fun g => by simp
        measurable_toFun := (continuous_mul_const _).measurable
        measurable_invFun := (continuous_mul_const _).measurable }
    exact (measurePreserving_mul_right (compactHaarProb G) (rest u)).integral_comp' (f := er) F
  simp_rw [hinner]
  simp

/-- Polymorphic finite-product Haar single-coordinate right-invariance lemma
(polymorphic over `ι` to avoid `whnf` unfolding of `Edge4D L`). -/
private theorem pi_haar_right_inv_coord {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (e0 : ι) (F : G → ℂ) (hF : Continuous F)
    (rest : ({ i : ι // ¬ (fun e : ι => e = e0) i } → G) → G) (hrest : Measurable rest) :
    (∫ U : ι → G, F (U e0 * rest (fun e => U e.1)) ∂Measure.pi fun _ : ι => compactHaarProb G) =
    ∫ g : G, F g ∂compactHaarProb G := by
  let p : ι → Prop := fun e => e = e0
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => G) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => compactHaarProb G) p
  let eUnit : (Subtype p → G) ≃ᵐ G :=
    { toFun := fun u => u ⟨e0, rfl⟩
      invFun := fun g _ => g
      left_inv := fun u => funext fun e => congrArg u (Subtype.ext e.2.symm)
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_apply (⟨e0, rfl⟩ : Subtype p)
      measurable_invFun := measurable_pi_iff.mpr fun _ => measurable_id }
  have hmp_unit : MeasurePreserving eUnit
      (@Measure.pi (Subtype p) (fun _ => G) (Subtype.fintype p) _ fun _ => compactHaarProb G)
      (compactHaarProb G) :=
    @MeasureTheory.measurePreserving_eval (Subtype p) (fun _ => G) (Subtype.fintype p) _
      (fun _ => compactHaarProb G) _ ⟨e0, rfl⟩
  have hcomp : ∀ U : ι → G,
      F (U e0 * rest (fun e => U e.1)) =
      (fun q : (Subtype p → G) × ({ i : ι // ¬ p i } → G) =>
        F (eUnit q.1 * rest q.2)) (split U) := fun _ => rfl
  simp_rw [hcomp]
  rw [hmp.integral_comp' (fun q : (Subtype p → G) × ({ i : ι // ¬ p i } → G) =>
      F (eUnit q.1 * rest q.2))]
  exact prod_haar_right_inv _ _ eUnit hmp_unit F hF rest hrest

/-- Single-plaquette pushforward lemma: for `L ≥ 2` and `μ ≠ ν`, the 4D product Haar integral
of ANY continuous function `F` of a single plaquette holonomy `groupPlaquetteHolonomy U x μ ν`
equals the single-group Haar integral `∫ g, F g ∂(compactHaarProb D.G)`! -/
theorem latticeHaarMeasure4D_single_plaquette_integral (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (D : CompactGaugeGroupData) (x : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν)
    (F : D.G → ℂ) (hF : Continuous F) :
    (∫ U : LatticeGaugeConfig4D L D.G, F (groupPlaquetteHolonomy U x μ ν)
      ∂latticeHaarMeasure4D L D) =
    ∫ g : D.G, F g ∂compactHaarProb D.G := by
  let e0 : Edge4D L := (x, μ)
  have hne1 : ¬ (shiftSite4D x μ, ν) = e0 := fun h => hμν (congrArg Prod.snd h).symm
  have hne2 : ¬ (shiftSite4D x ν, μ) = e0 := by
    intro h
    have hx := congrArg (fun p : Edge4D L => p.1 ν) h
    simp only [e0, shiftSite4D, Function.update_self] at hx
    have h10 : (1 : ZMod L) = 0 := by linear_combination hx
    have : Fact (1 < L) := ⟨by omega⟩
    have hv := congrArg ZMod.val h10
    rw [ZMod.val_one, ZMod.val_zero] at hv
    exact Nat.one_ne_zero hv
  have hne3 : ¬ (x, ν) = e0 := fun h => hμν (congrArg Prod.snd h).symm
  let rest (u : { i : Edge4D L // ¬ (fun e : Edge4D L => e = e0) i } → D.G) : D.G :=
    u ⟨(shiftSite4D x μ, ν), hne1⟩ * (u ⟨(shiftSite4D x ν, μ), hne2⟩)⁻¹ * (u ⟨(x, ν), hne3⟩)⁻¹
  have hrest : Measurable rest :=
    ((measurable_pi_apply (⟨(shiftSite4D x μ, ν), hne1⟩ : { i : Edge4D L // ¬ (fun e : Edge4D L => e = e0) i })).mul
      (continuous_inv.measurable.comp
        (measurable_pi_apply (⟨(shiftSite4D x ν, μ), hne2⟩ : { i : Edge4D L // ¬ (fun e : Edge4D L => e = e0) i })))).mul
      (continuous_inv.measurable.comp
        (measurable_pi_apply (⟨(x, ν), hne3⟩ : { i : Edge4D L // ¬ (fun e : Edge4D L => e = e0) i })))
  have hrew : ∀ U : LatticeGaugeConfig4D L D.G,
      F (groupPlaquetteHolonomy U x μ ν) = F (U e0 * rest (fun e => U e.1)) := by
    intro U; unfold groupPlaquetteHolonomy rest; simp only [e0, mul_assoc]
  simp_rw [hrew]
  exact pi_haar_right_inv_coord e0 F hF rest hrest

private theorem ymExpectation4D_zero_eq (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (F : LatticeGaugeConfig4D L D.G → ℂ) :
    ymExpectation4D L D 0 F = ∫ U : LatticeGaugeConfig4D L D.G, F U ∂latticeHaarMeasure4D L D := by
  unfold ymExpectation4D ymPartition4D
  simp

private theorem ymExpectation4D_add (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ)
    (F G : LatticeGaugeConfig4D L D.G → ℂ) (hF : Continuous F) (hG : Continuous G) :
    ymExpectation4D L D β (fun U => F U + G U) =
      ymExpectation4D L D β F + ymExpectation4D L D β G := by
  unfold ymExpectation4D
  rw [← mul_add]
  congr 1
  have hexp_cont : Continuous (fun U : LatticeGaugeConfig4D L D.G => Real.exp (-β * ymAction4D D U)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_ymAction4D L D))
  have hiF : Integrable (fun U => F U * ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ))
      (latticeHaarMeasure4D L D) :=
    (hF.mul (Complex.continuous_ofReal.comp hexp_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiG : Integrable (fun U => G U * ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ))
      (latticeHaarMeasure4D L D) :=
    (hG.mul (Complex.continuous_ofReal.comp hexp_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_add hiF hiG]
  refine integral_congr_ae (ae_of_all _ fun U => by ring)

private theorem ymExpectation4D_const_mul (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ)
    (c : ℂ) (F : LatticeGaugeConfig4D L D.G → ℂ) :
    ymExpectation4D L D β (fun U => c * F U) = c * ymExpectation4D L D β F := by
  unfold ymExpectation4D
  rw [mul_left_comm, ← integral_const_mul c]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun U => by ring)

private theorem ymExpectation4D_const (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ) (c : ℂ) :
    ymExpectation4D L D β (fun _ => c) = c := by
  have h := ymExpectation4D_const_mul L D β c (fun _ => (1 : ℂ))
  simpa [ymExpectation4D_one] using h

/-- **Theorem NA-2a — Exact Non-Gaussianity `U₄ = -1/16 < 0` on the Genuine 4D `SU(2)` Lattice (`β = 0`)**:
on EVERY 4D periodic torus `(ℤ / L ℤ)⁴` with `L ≥ 2`, the 4-point connected Ursell cumulant of
any gauge-invariant `SU(2)` plaquette character `X_{x, μ, ν} = (1/2) Tr(U_□)` at `β = 0` equals
**EXACTLY `-1/16 < 0`**! -/
theorem ym4D_su2_plaquette_ursell4_zero (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (x : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    plaqUrsell4 L x μ ν 0 = ((-(1 / 16 : ℝ) : ℝ) : ℂ) := by
  have hc0 := continuous_su2_coords.1
  have hm := su2_haar_moments_and_ursell4
  have hmean : ymExpectation4D L (specialUnitaryGaugeGroupData 2) 0 (plaqChar4D x μ ν) = 0 := by
    rw [ymExpectation4D_zero_eq]
    have hsp := latticeHaarMeasure4D_single_plaquette_integral L hL (specialUnitaryGaugeGroupData 2)
      x hμν (fun g : (specialUnitaryGaugeGroupData 2).G => ((su2X0 g : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp hc0)
    refine hsp.trans ?_
    change (∫ g : SU2, ((su2X0 g : ℝ) : ℂ) ∂compactHaarProb SU2) = 0
    exact (integral_ofReal (𝕜 := ℂ) (f := su2X0)).trans (by rw [hm.1]; simp)
  have hm2 : ymExpectation4D L (specialUnitaryGaugeGroupData 2) 0
      (fun U => (plaqChar4D x μ ν U) ^ 2) = (((1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [ymExpectation4D_zero_eq]
    have hpt : (fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G => (plaqChar4D x μ ν U) ^ 2) =
        fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G =>
          ((su2X0 (groupPlaquetteHolonomy U x μ ν) ^ 2 : ℝ) : ℂ) := by
      funext U; unfold plaqChar4D; push_cast; rfl
    have hc2 : Continuous (fun g : (specialUnitaryGaugeGroupData 2).G => ((su2X0 g ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Continuous.pow hc0 2)
    have hsp := latticeHaarMeasure4D_single_plaquette_integral L hL (specialUnitaryGaugeGroupData 2)
      x hμν (fun g : (specialUnitaryGaugeGroupData 2).G => ((su2X0 g ^ 2 : ℝ) : ℂ)) hc2
    rw [hpt]
    refine hsp.trans ?_
    change (∫ g : SU2, ((su2X0 g ^ 2 : ℝ) : ℂ) ∂compactHaarProb SU2) = (((1 / 4 : ℝ) : ℝ) : ℂ)
    exact (integral_ofReal (𝕜 := ℂ) (f := fun g : SU2 => su2X0 g ^ 2)).trans (by rw [hm.2.1])
  have hm4 : ymExpectation4D L (specialUnitaryGaugeGroupData 2) 0
      (fun U => (plaqChar4D x μ ν U) ^ 4) = (((1 / 8 : ℝ) : ℝ) : ℂ) := by
    rw [ymExpectation4D_zero_eq]
    have hpt : (fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G => (plaqChar4D x μ ν U) ^ 4) =
        fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G =>
          ((su2X0 (groupPlaquetteHolonomy U x μ ν) ^ 4 : ℝ) : ℂ) := by
      funext U; unfold plaqChar4D; push_cast; rfl
    have hc4 : Continuous (fun g : (specialUnitaryGaugeGroupData 2).G => ((su2X0 g ^ 4 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Continuous.pow hc0 4)
    have hsp := latticeHaarMeasure4D_single_plaquette_integral L hL (specialUnitaryGaugeGroupData 2)
      x hμν (fun g : (specialUnitaryGaugeGroupData 2).G => ((su2X0 g ^ 4 : ℝ) : ℂ)) hc4
    rw [hpt]
    refine hsp.trans ?_
    change (∫ g : SU2, ((su2X0 g ^ 4 : ℝ) : ℂ) ∂compactHaarProb SU2) = (((1 / 8 : ℝ) : ℝ) : ℂ)
    exact (integral_ofReal (𝕜 := ℂ) (f := fun g : SU2 => su2X0 g ^ 4)).trans (by rw [hm.2.2.1])
  unfold plaqUrsell4
  dsimp only
  rw [hmean]
  simp only [sub_zero]
  rw [hm4, hm2]
  norm_num

/-- Continuity of `β ↦ ymExpectation4D L D β F` for any continuous observable `F` on the
compact 4D gauge configuration space. -/
private theorem continuous_ymExpectation4D_beta (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (F : LatticeGaugeConfig4D L D.G → ℂ) (hF : Continuous F) :
    Continuous (fun β : ℝ => ymExpectation4D L D β F) := by
  have hact_cont := continuous_ymAction4D L D
  obtain ⟨M_S, hM_S⟩ := isCompact_univ.exists_bound_of_continuousOn hact_cont.continuousOn
  obtain ⟨M_F, hM_F⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hZ_cont : Continuous (fun β : ℝ => ymPartition4D L D β) := by
    rw [continuous_iff_continuousAt]
    intro β₀
    unfold ymPartition4D
    refine continuousAt_of_dominated
      (bound := fun _ => Real.exp ((|β₀| + 1) * M_S)) ?_ ?_ (integrable_const _) ?_
    · refine Filter.Eventually.of_forall fun β =>
        (Real.continuous_exp.comp (continuous_const.mul hact_cont)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds β₀ zero_lt_one] with β hβ
      refine ae_of_all _ fun U => ?_
      have hβ_le : |β| ≤ |β₀| + 1 := by
        have hd : |β - β₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hβ
        linarith [abs_sub_abs_le_abs_sub β β₀]
      have hSU : |ymAction4D D U| ≤ M_S := by simpa [Real.norm_eq_abs] using hM_S U (Set.mem_univ U)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -β * ymAction4D D U ≤ |β| * |ymAction4D D U| := by
        have := le_abs_self (-β * ymAction4D D U)
        rwa [abs_mul, abs_neg] at this
      have hM0 : 0 ≤ M_S := (abs_nonneg _).trans hSU
      nlinarith [abs_nonneg β]
    · refine ae_of_all _ fun U => ?_
      exact (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousAt
  have hNum_cont : Continuous (fun β : ℝ =>
      ∫ U : LatticeGaugeConfig4D L D.G,
        F U * ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂latticeHaarMeasure4D L D) := by
    rw [continuous_iff_continuousAt]
    intro β₀
    refine continuousAt_of_dominated
      (bound := fun _ => M_F * Real.exp ((|β₀| + 1) * M_S)) ?_ ?_ (integrable_const _) ?_
    · refine Filter.Eventually.of_forall fun β =>
        (hF.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hact_cont)))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds β₀ zero_lt_one] with β hβ
      refine ae_of_all _ fun U => ?_
      have hβ_le : |β| ≤ |β₀| + 1 := by
        have hd : |β - β₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hβ
        linarith [abs_sub_abs_le_abs_sub β β₀]
      have hSU : |ymAction4D D U| ≤ M_S := by simpa [Real.norm_eq_abs] using hM_S U (Set.mem_univ U)
      have hFU : ‖F U‖ ≤ M_F := hM_F U (Set.mem_univ U)
      have hM0 : 0 ≤ M_S := (abs_nonneg _).trans hSU
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp : Real.exp (-β * ymAction4D D U) ≤ Real.exp ((|β₀| + 1) * M_S) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -β * ymAction4D D U ≤ |β| * |ymAction4D D U| := by
          have := le_abs_self (-β * ymAction4D D U); rwa [abs_mul, abs_neg] at this
        nlinarith [abs_nonneg β]
      exact mul_le_mul hFU hexp (Real.exp_pos _).le (le_trans (norm_nonneg _) hFU)
    · refine ae_of_all _ fun U => ?_
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)))).continuousAt
  unfold ymExpectation4D
  exact ((Complex.continuous_ofReal.comp hZ_cont).inv₀ fun β =>
    Complex.ofReal_ne_zero.mpr (ymPartition4D_pos L D β).ne').mul hNum_cont

/-- **Theorem NA-2b — Genuine Interacting 4D `SU(2)` Lattice Non-Gaussianity on an Open Coupling
Interval (`∃ β₀ > 0, ∀ β, |β| < β₀ → Re(U₄(β)) < 0 ∧ U₄(β) ≠ 0`)**:
proves that genuine 4-point non-Gaussian interaction persists away from `β = 0` into the
interacting 4D `SU(2)` Wilson Boltzmann theory (`β > 0`) on EVERY 4D torus `L ≥ 2`! -/
theorem ym4D_su2_plaquette_ursell4_neg_near_zero (L : ℕ) [NeZero L] (hL : 2 ≤ L)
    (x : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, |β| < β₀ →
      (plaqUrsell4 L x μ ν β).re < 0 ∧ plaqUrsell4 L x μ ν β ≠ 0 := by
  have hc_plaq : Continuous (plaqChar4D x μ ν) := by
    unfold plaqChar4D
    have hhol := continuous_groupPlaquetteHolonomy L (specialUnitaryGaugeGroupData 2) x μ ν
    exact Complex.continuous_ofReal.comp (continuous_su2_coords.1.comp hhol)
  have hcont_m (k : ℕ) : Continuous (fun β : ℝ =>
      ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => (plaqChar4D x μ ν U) ^ k)) :=
    continuous_ymExpectation4D_beta L (specialUnitaryGaugeGroupData 2) _ (hc_plaq.pow k)
  have hU_eq (β : ℝ) :
      plaqUrsell4 L x μ ν β =
      let m1 := ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (plaqChar4D x μ ν)
      let m2 := ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => (plaqChar4D x μ ν U) ^ 2)
      let m3 := ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => (plaqChar4D x μ ν U) ^ 3)
      let m4 := ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => (plaqChar4D x μ ν U) ^ 4)
      (m4 - 4 * m1 * m3 + 6 * m1 ^ 2 * m2 - 3 * m1 ^ 4) - 3 * (m2 - m1 ^ 2) ^ 2 := by
    unfold plaqUrsell4
    dsimp only
    set m1 := ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (plaqChar4D x μ ν)
    have hlin := ymExpectation4D_add L (specialUnitaryGaugeGroupData 2) β
    have hsmul := ymExpectation4D_const_mul L (specialUnitaryGaugeGroupData 2) β
    have hconst := ymExpectation4D_const L (specialUnitaryGaugeGroupData 2) β
    have hexp2 : (fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G =>
        (plaqChar4D x μ ν U - m1) ^ 2) =
        fun U => (plaqChar4D x μ ν U) ^ 2 + ((-2 * m1) * plaqChar4D x μ ν U + m1 ^ 2) := by
      funext U; ring
    have hexp4 : (fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G =>
        (plaqChar4D x μ ν U - m1) ^ 4) =
        fun U => (plaqChar4D x μ ν U) ^ 4 +
          ((-4 * m1) * (plaqChar4D x μ ν U) ^ 3 +
          ((6 * m1 ^ 2) * (plaqChar4D x μ ν U) ^ 2 +
          ((-4 * m1 ^ 3) * plaqChar4D x μ ν U + m1 ^ 4))) := by
      funext U; ring
    have hc1 : Continuous (fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G =>
        (-2 * m1) * plaqChar4D x μ ν U + m1 ^ 2) :=
      (continuous_const.mul hc_plaq).add continuous_const
    have hc1b : Continuous (fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G =>
        (-4 * m1 ^ 3) * plaqChar4D x μ ν U + m1 ^ 4) :=
      (continuous_const.mul hc_plaq).add continuous_const
    have hc2 : Continuous (fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G =>
        (6 * m1 ^ 2) * (plaqChar4D x μ ν U) ^ 2 + ((-4 * m1 ^ 3) * plaqChar4D x μ ν U + m1 ^ 4)) :=
      (continuous_const.mul (hc_plaq.pow 2)).add hc1b
    have hc3 : Continuous (fun U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData 2).G =>
        (-4 * m1) * (plaqChar4D x μ ν U) ^ 3 +
          ((6 * m1 ^ 2) * (plaqChar4D x μ ν U) ^ 2 + ((-4 * m1 ^ 3) * plaqChar4D x μ ν U + m1 ^ 4))) :=
      (continuous_const.mul (hc_plaq.pow 3)).add hc2
    have hE2 : ymExpectation4D L (specialUnitaryGaugeGroupData 2) β
        (fun U => (plaqChar4D x μ ν U - m1) ^ 2) =
        ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => (plaqChar4D x μ ν U) ^ 2) - m1 ^ 2 := by
      rw [hexp2, hlin (fun U => (plaqChar4D x μ ν U) ^ 2) _ (hc_plaq.pow 2) hc1,
        hlin (fun U => (-2 * m1) * plaqChar4D x μ ν U) _ (continuous_const.mul hc_plaq) continuous_const,
        hsmul, hconst]
      ring
    have hE4 : ymExpectation4D L (specialUnitaryGaugeGroupData 2) β
        (fun U => (plaqChar4D x μ ν U - m1) ^ 4) =
        ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => (plaqChar4D x μ ν U) ^ 4) -
        4 * m1 * ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => (plaqChar4D x μ ν U) ^ 3) +
        6 * m1 ^ 2 * ymExpectation4D L (specialUnitaryGaugeGroupData 2) β (fun U => (plaqChar4D x μ ν U) ^ 2) -
        3 * m1 ^ 4 := by
      rw [hexp4, hlin (fun U => (plaqChar4D x μ ν U) ^ 4) _ (hc_plaq.pow 4) hc3,
        hlin (fun U => (-4 * m1) * (plaqChar4D x μ ν U) ^ 3) _ (continuous_const.mul (hc_plaq.pow 3)) hc2,
        hlin (fun U => (6 * m1 ^ 2) * (plaqChar4D x μ ν U) ^ 2) _ (continuous_const.mul (hc_plaq.pow 2)) hc1b,
        hlin (fun U => (-4 * m1 ^ 3) * plaqChar4D x μ ν U) _ (continuous_const.mul hc_plaq) continuous_const,
        hsmul, hsmul, hsmul, hconst]
      ring
    rw [hE2, hE4]
  have hcont_U : Continuous (fun β : ℝ => (plaqUrsell4 L x μ ν β).re) := by
    have h1 := continuous_ymExpectation4D_beta L (specialUnitaryGaugeGroupData 2) _ hc_plaq
    have h2 := hcont_m 2
    have h3 := hcont_m 3
    have h4 := hcont_m 4
    have hC : Continuous (fun β : ℝ => plaqUrsell4 L x μ ν β) := by
      simp_rw [hU_eq]
      exact (((h4.sub ((continuous_const.mul h1).mul h3)).add
        ((continuous_const.mul (h1.pow 2)).mul h2)).sub
        (continuous_const.mul (h1.pow 4))).sub
        (continuous_const.mul ((h2.sub (h1.pow 2)).pow 2))
    exact Complex.continuous_re.comp hC
  have hval0 : (plaqUrsell4 L x μ ν 0).re < 0 := by
    rw [ym4D_su2_plaquette_ursell4_zero L hL x hμν]
    norm_num
  have hopen : IsOpen { β : ℝ | (plaqUrsell4 L x μ ν β).re < 0 } :=
    isOpen_lt hcont_U continuous_const
  obtain ⟨β₀, hβ₀, hball⟩ := Metric.isOpen_iff.mp hopen 0 hval0
  refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
  have hmem : β ∈ Metric.ball 0 β₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hβ
  have hneg : (plaqUrsell4 L x μ ν β).re < 0 := hball hmem
  exact ⟨hneg, fun h0 => by rw [h0, Complex.zero_re] at hneg; linarith⟩

end SU2Ursell4D

-- =====================================================================
-- 3.  4D Small-Field / Large-Field Peierls Bounds & Balaban Partition Lower Bound
-- =====================================================================

section PeierlsBalaban4D

/-- 4D small-field region `Ω_small(ε)`: all gauge configurations whose every plaquette action
satisfies `s_□(x, μ, ν, U) ≤ ε`. -/
def smallFieldRegion (L : ℕ) (D : CompactGaugeGroupData) (ε : ℝ) :
    Set (LatticeGaugeConfig4D L D.G) :=
  { U | ∀ (x : Site4D L) (μ ν : Fin 4),
    wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1 ≤ ε }

/-- Total number of oriented `(x, μ, ν)` plaquette slots on `(ℤ / L ℤ)⁴`: `16 L⁴`. -/
def numPlaquetteSlots4D (L : ℕ) [NeZero L] : ℕ :=
  Fintype.card (Site4D L) * 16

theorem numPlaquetteSlots4D_eq (L : ℕ) [NeZero L] : numPlaquetteSlots4D L = 16 * L ^ 4 := by
  unfold numPlaquetteSlots4D
  have hcard : Fintype.card (Site4D L) = L ^ 4 := by
    simp [Site4D, ZMod.card]
  rw [hcard]
  ring

theorem ymAction4D_le_on_smallFieldRegion {L : ℕ} [NeZero L] (D : CompactGaugeGroupData)
    {ε : ℝ} {U : LatticeGaugeConfig4D L D.G} (hU : U ∈ smallFieldRegion L D ε) :
    ymAction4D D U ≤ (numPlaquetteSlots4D L : ℝ) * ε := by
  unfold ymAction4D ymSiteActionDensity numPlaquetteSlots4D
  calc
    (∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
        wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1)
        ≤ ∑ _x : Site4D L, ∑ _μ : Fin 4, ∑ _ν : Fin 4, ε :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
            Finset.sum_le_sum fun ν _ => hU x μ ν
    _ = ((Fintype.card (Site4D L) * 16 : ℕ) : ℝ) * ε := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring

/-- **Theorem NA-3a — Exact Jensen Lower Bound on the 4D Partition Function (`ymPartition4D`)**:
for EVERY compact Lie gauge group `D`, EVERY 4D torus `L ≥ 1`, and EVERY `β ∈ ℝ`,
  `exp(-β ∫ S_W dμ) ≤ Z_{L, D, β}`! -/
theorem ymPartition4D_ge_exp_neg_mean_action (L : ℕ) [NeZero L]
    (D : CompactGaugeGroupData) (β : ℝ) :
    Real.exp (-β * ∫ U : LatticeGaugeConfig4D L D.G, ymAction4D D U ∂latticeHaarMeasure4D L D) ≤
      ymPartition4D L D β := by
  have hact_cont := continuous_ymAction4D L D
  have hint_f : Integrable (fun U : LatticeGaugeConfig4D L D.G => -β * ymAction4D D U)
      (latticeHaarMeasure4D L D) :=
    (continuous_const.mul hact_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_ef : Integrable (Real.exp ∘ fun U : LatticeGaugeConfig4D L D.G => -β * ymAction4D D U)
      (latticeHaarMeasure4D L D) :=
    (Real.continuous_exp.comp (continuous_const.mul hact_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hj := ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hint_f hint_ef
  rw [integral_const_mul] at hj
  exact hj

/-- **Theorem NA-3b — Balaban Small-Field Lower Bound on `ymPartition4D`**:
for EVERY `β ≥ 0` and EVERY small-field threshold `ε : ℝ`,
  `exp(-β · 16 L⁴ · ε) · μ_Haar(Ω_small(ε)) ≤ Z_{L, D, β}`! -/
theorem ymPartition4D_ge_small_field_ball (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    {β ε : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) *
      (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε) ≤
    ymPartition4D L D β := by
  have hact_cont := continuous_ymAction4D L D
  have hint_exp : Integrable (fun U : LatticeGaugeConfig4D L D.G => Real.exp (-β * ymAction4D D U))
      (latticeHaarMeasure4D L D) :=
    (Real.continuous_exp.comp (continuous_const.mul hact_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hclosed : IsClosed (smallFieldRegion L D ε) := by
    have hrew : smallFieldRegion L D ε =
        ⋂ (x : Site4D L) (μ : Fin 4) (ν : Fin 4),
          { U | wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1 ≤ ε } := by
      ext U; simp [smallFieldRegion]
    rw [hrew]
    refine isClosed_iInter fun x => isClosed_iInter fun μ => isClosed_iInter fun ν =>
      isClosed_le (continuous_plaquetteAction4D L D x μ ν) continuous_const
  have h1 : (∫ _U in smallFieldRegion L D ε, Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε)
      ∂latticeHaarMeasure4D L D) ≤
      ∫ U in smallFieldRegion L D ε, Real.exp (-β * ymAction4D D U) ∂latticeHaarMeasure4D L D := by
    refine setIntegral_mono_on
      (integrableOn_const (C := Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε)) (hs := measure_ne_top _ _))
      hint_exp.integrableOn hclosed.measurableSet fun U hU => ?_
    refine Real.exp_le_exp.mpr ?_
    have hle := ymAction4D_le_on_smallFieldRegion D hU
    rw [numPlaquetteSlots4D_eq] at hle
    nlinarith
  have h2 : (∫ U in smallFieldRegion L D ε, Real.exp (-β * ymAction4D D U) ∂latticeHaarMeasure4D L D) ≤
      ymPartition4D L D β :=
    setIntegral_le_integral hint_exp (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have hconst : (∫ _U in smallFieldRegion L D ε, Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε)
      ∂latticeHaarMeasure4D L D) =
      Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) *
        (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  linarith

/-- Normalized 4D Wilson Boltzmann probability of a measurable event `A ⊆ LatticeGaugeConfig4D L D.G`. -/
def ymProb4D (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ)
    (A : Set (LatticeGaugeConfig4D L D.G)) : ℝ :=
  (ymPartition4D L D β)⁻¹ *
    ∫ U in A, Real.exp (-β * ymAction4D D U) ∂latticeHaarMeasure4D L D

/-- **Theorem NA-3c — Exact 4D Peierls Large-Field Exponential Suppression**:
for EVERY compact Lie gauge group `D` (`SU(N), ...`), EVERY 4D torus `L ≥ 1`, EVERY `β ≥ 0`,
and EVERY measurable large-field event `A` on which `E₀ ≤ ymAction4D D U` (for example,
at least `k` excited plaquettes each with `s_□ ≥ δ`, giving `E₀ = k · δ`):
  1. `ymProb4D L D β A ≤ (exp(-β E₀) / Z_{L, D, β}) · μ_Haar(A)`, AND
  2. For ANY small-field ball `Ω_small(ε)` of positive Haar measure,
     `ymProb4D L D β A ≤ exp(-β (E₀ - 16 L⁴ ε)) · μ_Haar(A) / μ_Haar(Ω_small(ε))`! -/
theorem ym4D_large_field_peierls_bound (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    {β E₀ : ℝ} (hβ : 0 ≤ β) {A : Set (LatticeGaugeConfig4D L D.G)} (hA : MeasurableSet A)
    (hE₀ : ∀ U ∈ A, E₀ ≤ ymAction4D D U) :
    ymProb4D L D β A ≤
      (Real.exp (-β * E₀) / ymPartition4D L D β) * (latticeHaarMeasure4D L D).real A ∧
    ∀ ε : ℝ, 0 < (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε) →
      ymProb4D L D β A ≤
        Real.exp (-β * (E₀ - ((16 * L ^ 4 : ℕ) : ℝ) * ε)) *
          ((latticeHaarMeasure4D L D).real A /
            (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε)) := by
  have hZpos : 0 < ymPartition4D L D β := ymPartition4D_pos L D β
  have hact_cont := continuous_ymAction4D L D
  have hint_exp : Integrable (fun U : LatticeGaugeConfig4D L D.G => Real.exp (-β * ymAction4D D U))
      (latticeHaarMeasure4D L D) :=
    (Real.continuous_exp.comp (continuous_const.mul hact_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_A :
      (∫ U in A, Real.exp (-β * ymAction4D D U) ∂latticeHaarMeasure4D L D) ≤
      Real.exp (-β * E₀) * (latticeHaarMeasure4D L D).real A := by
    have h1 := setIntegral_mono_on hint_exp.integrableOn
      (integrableOn_const (C := Real.exp (-β * E₀)) (hs := measure_ne_top _ _)) hA
      fun U hU => Real.exp_le_exp.mpr (by nlinarith [hE₀ U hU])
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
    exact h1
  have hfirst : ymProb4D L D β A ≤
      (Real.exp (-β * E₀) / ymPartition4D L D β) * (latticeHaarMeasure4D L D).real A := by
    unfold ymProb4D
    have hmul := mul_le_mul_of_nonneg_left hint_A (inv_nonneg.mpr hZpos.le)
    calc
      (ymPartition4D L D β)⁻¹ * ∫ U in A, Real.exp (-β * ymAction4D D U) ∂latticeHaarMeasure4D L D
          ≤ (ymPartition4D L D β)⁻¹ * (Real.exp (-β * E₀) * (latticeHaarMeasure4D L D).real A) := hmul
      _ = (Real.exp (-β * E₀) / ymPartition4D L D β) * (latticeHaarMeasure4D L D).real A := by
            rw [div_eq_inv_mul]; ring
  refine ⟨hfirst, fun ε hμ_pos => ?_⟩
  have hZlow := ymPartition4D_ge_small_field_ball L D (ε := ε) hβ
  have hlow_pos : 0 < Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) *
      (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε) :=
    mul_pos (Real.exp_pos _) hμ_pos
  have hdiv_le : Real.exp (-β * E₀) / ymPartition4D L D β ≤
      Real.exp (-β * E₀) /
        (Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) *
          (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε)) :=
    div_le_div_of_nonneg_left (Real.exp_pos _).le hlow_pos hZlow
  have hμA_nonneg : 0 ≤ (latticeHaarMeasure4D L D).real A := ENNReal.toReal_nonneg
  calc
    ymProb4D L D β A
        ≤ (Real.exp (-β * E₀) / ymPartition4D L D β) * (latticeHaarMeasure4D L D).real A := hfirst
    _ ≤ (Real.exp (-β * E₀) /
          (Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) *
            (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε))) *
          (latticeHaarMeasure4D L D).real A := mul_le_mul_of_nonneg_right hdiv_le hμA_nonneg
    _ = Real.exp (-β * (E₀ - ((16 * L ^ 4 : ℕ) : ℝ) * ε)) *
          ((latticeHaarMeasure4D L D).real A /
            (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε)) := by
          have hexp_div : Real.exp (-β * E₀) / Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) =
              Real.exp (-β * (E₀ - ((16 * L ^ 4 : ℕ) : ℝ) * ε)) := by
            rw [← Real.exp_sub]; congr 1; ring
          rw [← hexp_div]
          ring

end PeierlsBalaban4D

-- =====================================================================
-- 4.  Volume-Uniform 4D Balaban Free-Energy Density, Convexity,
--     & Exact SU(N) Mean Action / Sharp Jensen Bounds
-- =====================================================================

section FreeEnergyBalaban4D

/-- Every compact gauge group admits a per-link open neighborhood `V ∋ 1` of strictly positive
Haar measure such that any 4 links in `V` yield plaquette action `≤ ε`. -/
theorem exists_link_ball_smallField (D : CompactGaugeGroupData) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set D.G, IsOpen V ∧ (1 : D.G) ∈ V ∧ 0 < (compactHaarProb D.G).real V ∧
      ∀ g₁ ∈ V, ∀ g₂ ∈ V, ∀ g₃ ∈ V, ∀ g₄ ∈ V,
        wilsonPlaquetteAction (D.rep (g₁ * g₂ * g₃⁻¹ * g₄⁻¹)).1 ≤ ε := by
  have hmul : Continuous (fun q : D.G × (D.G × (D.G × D.G)) =>
      q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹) :=
    (((continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
      (continuous_inv.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))).mul
      (continuous_inv.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hrep : Continuous (fun g : D.G => (D.rep g).1) :=
    continuous_subtype_val.comp D.rep_continuous
  have hcont4 : Continuous (fun q : D.G × (D.G × (D.G × D.G)) =>
      wilsonPlaquetteAction (D.rep (q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹)).1) := by
    unfold wilsonPlaquetteAction
    exact continuous_const.sub ((continuous_sum_finset Finset.univ _ fun i _ =>
      Complex.continuous_re.comp
        (((continuous_apply i).comp ((continuous_apply i).comp hrep)).comp hmul)).div_const _)
  let W : Set (D.G × (D.G × (D.G × D.G))) :=
    { q | wilsonPlaquetteAction (D.rep (q.1 * q.2.1 * q.2.2.1⁻¹ * q.2.2.2⁻¹)).1 < ε }
  have hWopen : IsOpen W := isOpen_lt hcont4 continuous_const
  have h1W : ((1 : D.G), ((1 : D.G), ((1 : D.G), (1 : D.G)))) ∈ W := by
    show wilsonPlaquetteAction (D.rep ((1 : D.G) * 1 * 1⁻¹ * 1⁻¹)).1 < ε
    have h1 : ((1 : D.G) * 1 * 1⁻¹ * 1⁻¹) = 1 := by group
    rw [h1, map_one]
    have h0 : wilsonPlaquetteAction (1 : Matrix (Fin D.repDim) (Fin D.repDim) ℂ) = 0 :=
      wilsonPlaquetteAction_one
    change wilsonPlaquetteAction (1 : Matrix (Fin D.repDim) (Fin D.repDim) ℂ) < ε
    rw [h0]
    exact hε
  have hWnhds : W ∈ nhds ((1 : D.G), ((1 : D.G), ((1 : D.G), (1 : D.G)))) :=
    hWopen.mem_nhds h1W
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hWnhds
  rcases hWnhds with ⟨A₁, hA₁, B₁, hB₁, hsub₁⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hB₁
  rcases hB₁ with ⟨A₂, hA₂, B₂, hB₂, hsub₂⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hB₂
  rcases hB₂ with ⟨A₃, hA₃, A₄, hA₄, hsub₃⟩
  rcases mem_nhds_iff.mp hA₁ with ⟨U₁, hU₁sub, hU₁open, h1U₁⟩
  rcases mem_nhds_iff.mp hA₂ with ⟨U₂, hU₂sub, hU₂open, h1U₂⟩
  rcases mem_nhds_iff.mp hA₃ with ⟨U₃, hU₃sub, hU₃open, h1U₃⟩
  rcases mem_nhds_iff.mp hA₄ with ⟨U₄, hU₄sub, hU₄open, h1U₄⟩
  let V : Set D.G := U₁ ∩ (U₂ ∩ (U₃ ∩ U₄))
  have hVopen : IsOpen V := hU₁open.inter (hU₂open.inter (hU₃open.inter hU₄open))
  have h1V : (1 : D.G) ∈ V := ⟨h1U₁, h1U₂, h1U₃, h1U₄⟩
  have hμpos_enn : 0 < (compactHaarProb D.G) V := hVopen.measure_pos (compactHaarProb D.G) ⟨1, h1V⟩
  have hμpos : 0 < (compactHaarProb D.G).real V :=
    ENNReal.toReal_pos hμpos_enn.ne' (measure_ne_top _ _)
  refine ⟨V, hVopen, h1V, hμpos, fun g₁ hg₁ g₂ hg₂ g₃ hg₃ g₄ hg₄ => ?_⟩
  have hmem : (g₁, (g₂, (g₃, g₄))) ∈ W := by
    refine hsub₁ ⟨hU₁sub hg₁.1, hsub₂ ⟨hU₂sub hg₂.2.1, hsub₃ ⟨hU₃sub hg₃.2.2.1, hU₄sub hg₄.2.2.2⟩⟩⟩
  exact le_of_lt hmem

/-- **Unconditional Small-Field Haar Positivity**: for EVERY compact Lie gauge group `D`,
EVERY 4D torus `L ≥ 1`, and EVERY `ε > 0`, the small-field region `Ω_small(ε)` has strictly
positive 4D product Haar measure (bounded below by `μ_G(V)^{4 L⁴}`). -/
theorem smallFieldRegion_haar_pos (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    {ε : ℝ} (hε : 0 < ε) :
    0 < (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε) := by
  obtain ⟨V, _, _, hVpos, hVsmall⟩ := exists_link_ball_smallField D hε
  let B : Set (LatticeGaugeConfig4D L D.G) := Set.univ.pi fun _ : Edge4D L => V
  have hBsub : B ⊆ smallFieldRegion L D ε := by
    intro U hU x μ ν
    exact hVsmall (U (x, μ)) (hU (x, μ) trivial)
      (U (shiftSite4D x μ, ν)) (hU (shiftSite4D x μ, ν) trivial)
      (U (shiftSite4D x ν, μ)) (hU (shiftSite4D x ν, μ) trivial)
      (U (x, ν)) (hU (x, ν) trivial)
  have hBmeas : (latticeHaarMeasure4D L D) B = ((compactHaarProb D.G) V) ^ (4 * L ^ 4) := by
    unfold latticeHaarMeasure4D B
    rw [Measure.pi_pi]
    have hcard : Fintype.card (Edge4D L) = 4 * L ^ 4 := by
      simp [Edge4D, Site4D, ZMod.card]; ring
    rw [Finset.prod_const, Finset.card_univ, hcard]
  have hBreal : (latticeHaarMeasure4D L D).real B = ((compactHaarProb D.G).real V) ^ (4 * L ^ 4) := by
    change ((latticeHaarMeasure4D L D) B).toReal = (((compactHaarProb D.G) V).toReal) ^ (4 * L ^ 4)
    rw [hBmeas, ENNReal.toReal_pow]
  have hle : (latticeHaarMeasure4D L D).real B ≤
      (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hBsub)
  calc
    0 < ((compactHaarProb D.G).real V) ^ (4 * L ^ 4) := pow_pos hVpos _
    _ = (latticeHaarMeasure4D L D).real B := hBreal.symm
    _ ≤ (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε) := hle

/-- **Theorem NA-3d — Completely Unconditional 4D Large-Field Peierls Suppression**:
removes the positive-measure assumption from `ym4D_large_field_peierls_bound` — holds for EVERY
small-field threshold `ε > 0`, EVERY `β ≥ 0`, EVERY `L ≥ 1`, and EVERY compact Lie group `D`. -/
theorem ym4D_large_field_peierls_bound_unconditional (L : ℕ) [NeZero L]
    (D : CompactGaugeGroupData) {β E₀ ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    {A : Set (LatticeGaugeConfig4D L D.G)} (hA : MeasurableSet A)
    (hE₀ : ∀ U ∈ A, E₀ ≤ ymAction4D D U) :
    ymProb4D L D β A ≤
      Real.exp (-β * (E₀ - ((16 * L ^ 4 : ℕ) : ℝ) * ε)) *
        ((latticeHaarMeasure4D L D).real A /
          (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε)) :=
  (ym4D_large_field_peierls_bound L D hβ hA hE₀).2 ε (smallFieldRegion_haar_pos L D hε)

/-- Non-negativity of the full 4D Wilson lattice action `ymAction4D D U ≥ 0`. -/
theorem ymAction4D_nonneg (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (U : LatticeGaugeConfig4D L D.G) :
    0 ≤ ymAction4D D U := by
  unfold ymAction4D ymSiteActionDensity
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_
  exact wilsonPlaquetteAction_nonneg _
    (Matrix.mem_unitaryGroup_iff'.mp (D.rep (groupPlaquetteHolonomy U x μ ν)).2)

/-- Upper bound `ymPartition4D L D β ≤ 1` for all `β ≥ 0`. -/
theorem ymPartition4D_le_one (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    {β : ℝ} (hβ : 0 ≤ β) :
    ymPartition4D L D β ≤ 1 := by
  unfold ymPartition4D
  have hact_cont := continuous_ymAction4D L D
  have hint : Integrable (fun U : LatticeGaugeConfig4D L D.G => Real.exp (-β * ymAction4D D U))
      (latticeHaarMeasure4D L D) :=
    (Real.continuous_exp.comp (continuous_const.mul hact_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hle : (∫ U : LatticeGaugeConfig4D L D.G, Real.exp (-β * ymAction4D D U)
      ∂latticeHaarMeasure4D L D) ≤
      ∫ _U : LatticeGaugeConfig4D L D.G, (1 : ℝ) ∂latticeHaarMeasure4D L D := by
    refine integral_mono hint (integrable_const (1 : ℝ)) fun U => ?_
    exact Real.exp_le_one_iff.mpr (by nlinarith [ymAction4D_nonneg L D U])
  simpa using hle

/-- 4D Yang–Mills free-energy density per plaquette slot:
`f_{L, D}(β) = (1 / (16 L⁴)) log Z_{L, D, β}`. -/
def freeEnergyDensity4D (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ) : ℝ :=
  Real.log (ymPartition4D L D β) / ((16 * L ^ 4 : ℕ) : ℝ)

/-- **Theorem NA-4a — Volume-Uniform 4D Balaban Small-Field Free-Energy Bounds**:
for EVERY compact Lie gauge group `D` and EVERY `ε > 0`, there exists a constant `c ≥ 0`
**completely independent of the 4D volume `L` and coupling `β`** such that for ALL `L ≥ 1`
and ALL `β ≥ 0`,
  `-β · ε - c ≤ freeEnergyDensity4D L D β ≤ 0`! -/
theorem freeEnergyDensity4D_uniform_balaban_bounds (D : CompactGaugeGroupData)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (L : ℕ) [NeZero L] {β : ℝ}, 0 ≤ β →
      -β * ε - c ≤ freeEnergyDensity4D L D β ∧ freeEnergyDensity4D L D β ≤ 0 := by
  obtain ⟨V, _, _, hVpos, hVsmall⟩ := exists_link_ball_smallField D hε
  have hVle1 : (compactHaarProb D.G).real V ≤ 1 := by
    change ((compactHaarProb D.G) V).toReal ≤ 1
    have h1 : (compactHaarProb D.G) V ≤ 1 := by
      calc (compactHaarProb D.G) V ≤ (compactHaarProb D.G) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr h1
  let c : ℝ := -(1 / 4 : ℝ) * Real.log ((compactHaarProb D.G).real V)
  have hc_nonneg : 0 ≤ c := by
    have hlog_le : Real.log ((compactHaarProb D.G).real V) ≤ 0 := Real.log_nonpos hVpos.le hVle1
    dsimp only [c]; linarith
  refine ⟨c, hc_nonneg, fun L _ β hβ => ?_⟩
  have hLpos : (0 : ℝ) < ((16 * L ^ 4 : ℕ) : ℝ) := by
    have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hZpos : 0 < ymPartition4D L D β := ymPartition4D_pos L D β
  have hupper : freeEnergyDensity4D L D β ≤ 0 := by
    unfold freeEnergyDensity4D
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hZpos.le (ymPartition4D_le_one L D hβ)) hLpos.le
  let B : Set (LatticeGaugeConfig4D L D.G) := Set.univ.pi fun _ : Edge4D L => V
  have hBsub : B ⊆ smallFieldRegion L D ε := by
    intro U hU x μ ν
    exact hVsmall (U (x, μ)) (hU (x, μ) trivial)
      (U (shiftSite4D x μ, ν)) (hU (shiftSite4D x μ, ν) trivial)
      (U (shiftSite4D x ν, μ)) (hU (shiftSite4D x ν, μ) trivial)
      (U (x, ν)) (hU (x, ν) trivial)
  have hBmeas : (latticeHaarMeasure4D L D) B = ((compactHaarProb D.G) V) ^ (4 * L ^ 4) := by
    unfold latticeHaarMeasure4D B
    rw [Measure.pi_pi]
    have hcard : Fintype.card (Edge4D L) = 4 * L ^ 4 := by
      simp [Edge4D, Site4D, ZMod.card]; ring
    rw [Finset.prod_const, Finset.card_univ, hcard]
  have hBreal : (latticeHaarMeasure4D L D).real B = ((compactHaarProb D.G).real V) ^ (4 * L ^ 4) := by
    change ((latticeHaarMeasure4D L D) B).toReal = (((compactHaarProb D.G) V).toReal) ^ (4 * L ^ 4)
    rw [hBmeas, ENNReal.toReal_pow]
  have hsmall_ge : ((compactHaarProb D.G).real V) ^ (4 * L ^ 4) ≤
      (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε) := by
    rw [← hBreal]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hBsub)
  have hZlow : Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) *
      ((compactHaarProb D.G).real V) ^ (4 * L ^ 4) ≤ ymPartition4D L D β := by
    calc
      Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) * ((compactHaarProb D.G).real V) ^ (4 * L ^ 4)
          ≤ Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) *
              (latticeHaarMeasure4D L D).real (smallFieldRegion L D ε) :=
            mul_le_mul_of_nonneg_left hsmall_ge (Real.exp_pos _).le
      _ ≤ ymPartition4D L D β := ymPartition4D_ge_small_field_ball L D hβ
  have hprod_pos : 0 < Real.exp (-β * ((16 * L ^ 4 : ℕ) : ℝ) * ε) *
      ((compactHaarProb D.G).real V) ^ (4 * L ^ 4) :=
    mul_pos (Real.exp_pos _) (pow_pos hVpos _)
  have hlog_ge : -β * ((16 * L ^ 4 : ℕ) : ℝ) * ε +
      ((4 * L ^ 4 : ℕ) : ℝ) * Real.log ((compactHaarProb D.G).real V) ≤
      Real.log (ymPartition4D L D β) := by
    have h1 := Real.log_le_log hprod_pos hZlow
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hVpos _).ne', Real.log_exp, Real.log_pow] at h1
    exact h1
  have hlower : -β * ε - c ≤ freeEnergyDensity4D L D β := by
    unfold freeEnergyDensity4D
    rw [le_div_iff₀ hLpos]
    have hratio : ((4 * L ^ 4 : ℕ) : ℝ) = (1 / 4 : ℝ) * ((16 * L ^ 4 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hratio] at hlog_ge
    dsimp only [c]
    linarith
  exact ⟨hlower, hupper⟩

private theorem integrable_sum_finset {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x : α, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x : α, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hint_s : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_sum_finset s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hint_s,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Exact Haar trace vanishing on `SU(N)` (`N ≥ 2`): `∫_{SU(N)} Tr(g) dμ = 0` by `ℤ_N` center
left-invariance (`centerMat N`). -/
theorem suN_haar_trace_zero {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    (∫ g : Matrix.specialUnitaryGroup (Fin N) ℂ, Matrix.trace g.1
      ∂compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) = 0 := by
  let z := centerMat N
  let el : Matrix.specialUnitaryGroup (Fin N) ℂ ≃ᵐ Matrix.specialUnitaryGroup (Fin N) ℂ :=
    { toFun := fun g => z * g
      invFun := fun g => z⁻¹ * g
      left_inv := fun g => by simp
      right_inv := fun g => by simp
      measurable_toFun := (continuous_const_mul z).measurable
      measurable_invFun := (continuous_const_mul z⁻¹).measurable }
  have hmp : MeasurePreserving el
      (compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))
      (compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) :=
    MeasureTheory.measurePreserving_mul_left (compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) z
  have htr : ∀ g : Matrix.specialUnitaryGroup (Fin N) ℂ,
      Matrix.trace (el g).1 = rootOfUnity N * Matrix.trace g.1 := by
    intro g
    have hmat : (el g).1 = rootOfUnity N • g.1 := by
      change (rootOfUnity N • (1 : Matrix (Fin N) (Fin N) ℂ)) * g.1 = rootOfUnity N • g.1
      simp
    rw [hmat, Matrix.trace_smul, smul_eq_mul]
  have hinv := hmp.integral_comp' (f := el) (fun g : Matrix.specialUnitaryGroup (Fin N) ℂ => Matrix.trace g.1)
  have h1 : (∫ g : Matrix.specialUnitaryGroup (Fin N) ℂ, Matrix.trace g.1
      ∂compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) =
      rootOfUnity N * ∫ g : Matrix.specialUnitaryGroup (Fin N) ℂ, Matrix.trace g.1
        ∂compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) := by
    calc
      (∫ g : Matrix.specialUnitaryGroup (Fin N) ℂ, Matrix.trace g.1
          ∂compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ))
          = ∫ g : Matrix.specialUnitaryGroup (Fin N) ℂ, Matrix.trace (el g).1
              ∂compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) := hinv.symm
      _ = ∫ g : Matrix.specialUnitaryGroup (Fin N) ℂ, rootOfUnity N * Matrix.trace g.1
              ∂compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) := by
            simp_rw [htr]
      _ = rootOfUnity N * ∫ g : Matrix.specialUnitaryGroup (Fin N) ℂ, Matrix.trace g.1
              ∂compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ) := integral_const_mul _ _
  have hfac : (1 - rootOfUnity N) *
      (∫ g : Matrix.specialUnitaryGroup (Fin N) ℂ, Matrix.trace g.1
        ∂compactHaarProb (Matrix.specialUnitaryGroup (Fin N) ℂ)) = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (rootOfUnity_ne_one hN).symm)

/-- **Theorem NA-4b — Exact 4D `SU(N)` Haar Mean Action (`∫ S_W dμ = 12 L⁴`)**:
for EVERY `L ≥ 2` and EVERY `N ≥ 2`, the 4D Haar average of the full Wilson action equals
EXACTLY `12 L⁴` (0 on the 4 diagonal pairs `μ = ν`, 1 on each of the 12 off-diagonal pairs `μ ≠ ν`). -/
theorem ym4D_suN_mean_action_eq (L N : ℕ) [NeZero L] [NeZero N] (hL : 2 ≤ L) (hN : 2 ≤ N) :
    (∫ U : LatticeGaugeConfig4D L (specialUnitaryGaugeGroupData N).G,
      ymAction4D (specialUnitaryGaugeGroupData N) U
      ∂latticeHaarMeasure4D L (specialUnitaryGaugeGroupData N)) =
    12 * (L ^ 4 : ℝ) := by
  let D := specialUnitaryGaugeGroupData N
  have hcont_p (x : Site4D L) (μ ν : Fin 4) :
      Continuous (fun U : LatticeGaugeConfig4D L D.G =>
        wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1) :=
    continuous_plaquetteAction4D L D x μ ν
  have hint_p (x : Site4D L) (μ ν : Fin 4) :
      Integrable (fun U : LatticeGaugeConfig4D L D.G =>
        wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1)
        (latticeHaarMeasure4D L D) :=
    (hcont_p x μ ν).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hoff (x : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) :
      (∫ U : LatticeGaugeConfig4D L D.G,
        wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1
        ∂latticeHaarMeasure4D L D) = 1 := by
    have htr_cont : Continuous (fun g : D.G => Matrix.trace g.1) := by
      unfold Matrix.trace Matrix.diag
      refine continuous_sum_finset (Finset.univ : Finset (Fin N)) _ fun i _ => ?_
      exact (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)
    have htr_int : (∫ U : LatticeGaugeConfig4D L D.G,
        Matrix.trace (groupPlaquetteHolonomy U x μ ν).1 ∂latticeHaarMeasure4D L D) = 0 := by
      refine (latticeHaarMeasure4D_single_plaquette_integral L hL D x hμν
        (fun g : D.G => Matrix.trace g.1) htr_cont).trans ?_
      exact suN_haar_trace_zero hN
    have htr_int_integrable : Integrable (fun U : LatticeGaugeConfig4D L D.G =>
        Matrix.trace (groupPlaquetteHolonomy U x μ ν).1) (latticeHaarMeasure4D L D) :=
      (htr_cont.comp (continuous_groupPlaquetteHolonomy L D x μ ν)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hre_zero : (∫ U : LatticeGaugeConfig4D L D.G,
        (Matrix.trace (groupPlaquetteHolonomy U x μ ν).1).re ∂latticeHaarMeasure4D L D) = 0 := by
      have hcomm := Complex.reCLM.integral_comp_comm htr_int_integrable
      change (∫ U : LatticeGaugeConfig4D L D.G,
        Complex.reCLM (Matrix.trace (groupPlaquetteHolonomy U x μ ν).1)
        ∂latticeHaarMeasure4D L D) = 0
      rw [hcomm, htr_int, map_zero]
    have hpt : ∀ U : LatticeGaugeConfig4D L D.G,
        wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1 =
        (1 : ℝ) - (Matrix.trace (groupPlaquetteHolonomy U x μ ν).1).re / (N : ℝ) := by
      intro U
      change 1 - (∑ i : Fin N, ((groupPlaquetteHolonomy U x μ ν).1 i i).re) / (N : ℝ) =
        1 - (Matrix.trace (groupPlaquetteHolonomy U x μ ν).1).re / (N : ℝ)
      unfold Matrix.trace Matrix.diag
      rw [Complex.re_sum]
    simp_rw [hpt]
    have hint_re : Integrable (fun U : LatticeGaugeConfig4D L D.G =>
        (Matrix.trace (groupPlaquetteHolonomy U x μ ν).1).re / (N : ℝ))
        (latticeHaarMeasure4D L D) :=
      ((Complex.continuous_re.comp (htr_cont.comp
        (continuous_groupPlaquetteHolonomy L D x μ ν))).div_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const (1 : ℝ)) hint_re, integral_div, hre_zero]
    simp
  have hdiag (x : Site4D L) (μ : Fin 4) :
      (∫ U : LatticeGaugeConfig4D L D.G,
        wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ μ)).1
        ∂latticeHaarMeasure4D L D) = 0 := by
    have h0 : ∀ U : LatticeGaugeConfig4D L D.G,
        wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ μ)).1 = 0 := by
      intro U
      have h1 : groupPlaquetteHolonomy U x μ μ = 1 := by unfold groupPlaquetteHolonomy; group
      rw [h1, map_one]
      exact wilsonPlaquetteAction_one
    simp [h0]
  have hsite (x : Site4D L) :
      (∫ U : LatticeGaugeConfig4D L D.G, ymSiteActionDensity D x U ∂latticeHaarMeasure4D L D) = 12 := by
    unfold ymSiteActionDensity
    rw [integral_sum_finset Finset.univ _ fun μ _ =>
      integrable_sum_finset Finset.univ _ fun ν _ => hint_p x μ ν]
    have hinner (μ : Fin 4) :
        (∫ U : LatticeGaugeConfig4D L D.G,
          ∑ ν : Fin 4, wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1
          ∂latticeHaarMeasure4D L D) = 3 := by
      rw [integral_sum_finset Finset.univ _ fun ν _ => hint_p x μ ν]
      have hterm (ν : Fin 4) :
          (∫ U : LatticeGaugeConfig4D L D.G,
            wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1
            ∂latticeHaarMeasure4D L D) = if μ = ν then 0 else 1 := by
        by_cases h : μ = ν
        · subst h; simp [hdiag]
        · simp [h, hoff x h]
      simp_rw [hterm]
      fin_cases μ <;> norm_num [Fin.sum_univ_four]
    simp_rw [hinner]
    norm_num [Fin.sum_univ_four]
  unfold ymAction4D
  have hint_site (x : Site4D L) :
      Integrable (fun U : LatticeGaugeConfig4D L D.G => ymSiteActionDensity D x U)
        (latticeHaarMeasure4D L D) :=
    integrable_sum_finset Finset.univ _ fun μ _ =>
      integrable_sum_finset Finset.univ _ fun ν _ => hint_p x μ ν
  rw [integral_sum_finset Finset.univ (fun x U => ymSiteActionDensity D x U) fun x _ => hint_site x]
  simp_rw [hsite]
  have hcard : Fintype.card (Site4D L) = L ^ 4 := by simp [Site4D, ZMod.card]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  push_cast
  ring

/-- **Theorem NA-4c — Sharp Volume-Independent `SU(N)` Jensen Free-Energy Bound**:
for EVERY `L ≥ 2`, EVERY `N ≥ 2`, and EVERY `β ≥ 0`:
  `-(3 / 4) * β ≤ freeEnergyDensity4D L (specialUnitaryGaugeGroupData N) β ≤ 0`! -/
theorem ym4D_suN_freeEnergyDensity_jensen_bound (L N : ℕ) [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    -(3 / 4 : ℝ) * β ≤ freeEnergyDensity4D L (specialUnitaryGaugeGroupData N) β ∧
      freeEnergyDensity4D L (specialUnitaryGaugeGroupData N) β ≤ 0 := by
  have hLpos : (0 : ℝ) < ((16 * L ^ 4 : ℕ) : ℝ) := by
    have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hZpos : 0 < ymPartition4D L (specialUnitaryGaugeGroupData N) β :=
    ymPartition4D_pos L (specialUnitaryGaugeGroupData N) β
  have hj := ymPartition4D_ge_exp_neg_mean_action L (specialUnitaryGaugeGroupData N) β
  rw [ym4D_suN_mean_action_eq L N hL hN] at hj
  have hlog : -β * (12 * (L ^ 4 : ℝ)) ≤
      Real.log (ymPartition4D L (specialUnitaryGaugeGroupData N) β) := by
    have h1 := Real.log_le_log (Real.exp_pos _) hj
    rwa [Real.log_exp] at h1
  refine ⟨?_, ?_⟩
  · unfold freeEnergyDensity4D
    rw [le_div_iff₀ hLpos]
    push_cast
    linarith
  · unfold freeEnergyDensity4D
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos hZpos.le (ymPartition4D_le_one L _ hβ)) hLpos.le

/-- **Theorem NA-4d — Exact Convexity of the 4D Yang–Mills Free Energy (Specific Heat Positivity)**:
for EVERY compact Lie gauge group `D` and EVERY 4D torus `L ≥ 1`, the free-energy density
`β ↦ freeEnergyDensity4D L D β` is convex on all of `ℝ` (proved via Hölder's inequality). -/
theorem ym4D_freeEnergyDensity_convex (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) :
    ConvexOn ℝ Set.univ (fun β : ℝ => freeEnergyDensity4D L D β) := by
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab => ?_⟩
  have hLpos : (0 : ℝ) < ((16 * L ^ 4 : ℕ) : ℝ) := by
    have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hlog_conv : Real.log (ymPartition4D L D (a * β₁ + b * β₂)) ≤
      a * Real.log (ymPartition4D L D β₁) + b * Real.log (ymPartition4D L D β₂) := by
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simp
    · by_cases hb0 : b = 0
      · subst hb0
        have ha1 : a = 1 := by linarith
        subst ha1
        simp
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have ha_lt1 : a < 1 := by linarith
        set p : ℝ := a⁻¹
        set q : ℝ := b⁻¹
        have hp1 : 1 < p := (one_lt_inv₀ ha_pos).mpr ha_lt1
        have hpq : p.HolderConjugate q := by
          rw [Real.holderConjugate_iff]
          exact ⟨hp1, by simp [p, q, hab]⟩
        have hact_cont := continuous_ymAction4D L D
        let f : LatticeGaugeConfig4D L D.G → ℝ := fun U => Real.exp (-a * β₁ * ymAction4D D U)
        let g : LatticeGaugeConfig4D L D.G → ℝ := fun U => Real.exp (-b * β₂ * ymAction4D D U)
        have hf_cont : Continuous f :=
          Real.continuous_exp.comp (continuous_const.mul hact_cont)
        have hg_cont : Continuous g :=
          Real.continuous_exp.comp (continuous_const.mul hact_cont)
        obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
        obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
        have hf_lp : MemLp f (ENNReal.ofReal p) (latticeHaarMeasure4D L D) :=
          MemLp.of_bound hf_cont.aestronglyMeasurable Mf (ae_of_all _ fun U => hMf U (Set.mem_univ U))
        have hg_lp : MemLp g (ENNReal.ofReal q) (latticeHaarMeasure4D L D) :=
          MemLp.of_bound hg_cont.aestronglyMeasurable Mg (ae_of_all _ fun U => hMg U (Set.mem_univ U))
        have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (ae_of_all _ fun U => (Real.exp_pos _).le)
          (ae_of_all _ fun U => (Real.exp_pos _).le) hf_lp hg_lp
        have hfg : (fun U => f U * g U) =
            fun U => Real.exp (-(a * β₁ + b * β₂) * ymAction4D D U) := by
          funext U; dsimp only [f, g]; rw [← Real.exp_add]; congr 1; ring
        have hfp : (fun U => f U ^ p) = fun U => Real.exp (-β₁ * ymAction4D D U) := by
          funext U; dsimp only [f]; rw [← Real.exp_mul]
          congr 1; dsimp only [p]; field_simp [ha_pos.ne']
        have hgq : (fun U => g U ^ q) = fun U => Real.exp (-β₂ * ymAction4D D U) := by
          funext U; dsimp only [g]; rw [← Real.exp_mul]
          congr 1; dsimp only [q]; field_simp [hb_pos.ne']
        rw [hfg, hfp, hgq] at hhol
        have h1p : 1 / p = a := by simp [p]
        have h1q : 1 / q = b := by simp [q]
        rw [h1p, h1q] at hhol
        have hhol' : ymPartition4D L D (a * β₁ + b * β₂) ≤
            ymPartition4D L D β₁ ^ a * ymPartition4D L D β₂ ^ b := hhol
        have hZ1 : 0 < ymPartition4D L D β₁ := ymPartition4D_pos L D β₁
        have hZ2 : 0 < ymPartition4D L D β₂ := ymPartition4D_pos L D β₂
        have hZ12 : 0 < ymPartition4D L D (a * β₁ + b * β₂) := ymPartition4D_pos L D _
        have hle := Real.log_le_log hZ12 hhol'
        rw [Real.log_mul (Real.rpow_pos_of_pos hZ1 a).ne' (Real.rpow_pos_of_pos hZ2 b).ne',
          Real.log_rpow hZ1, Real.log_rpow hZ2] at hle
        exact hle
  show freeEnergyDensity4D L D (a * β₁ + b * β₂) ≤
    a * freeEnergyDensity4D L D β₁ + b * freeEnergyDensity4D L D β₂
  unfold freeEnergyDensity4D
  have hrew : a * (Real.log (ymPartition4D L D β₁) / ((16 * L ^ 4 : ℕ) : ℝ)) +
      b * (Real.log (ymPartition4D L D β₂) / ((16 * L ^ 4 : ℕ) : ℝ)) =
      (a * Real.log (ymPartition4D L D β₁) + b * Real.log (ymPartition4D L D β₂)) /
        ((16 * L ^ 4 : ℕ) : ℝ) := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right hlog_conv hLpos.le

/-- Real-valued Boltzmann expectation of the full 4D Wilson action `⟨S_W⟩_{L, D, β}`. -/
def ymMeanAction4D (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ) : ℝ :=
  (ymPartition4D L D β)⁻¹ *
    ∫ U : LatticeGaugeConfig4D L D.G,
      ymAction4D D U * Real.exp (-β * ymAction4D D U) ∂latticeHaarMeasure4D L D

/-- **Theorem NA-4e — Exact Monotonicity of the 4D Mean Wilson Action (`β₁ ≤ β₂ → ⟨S_W⟩_{β₂} ≤ ⟨S_W⟩_{β₁}`)**:
for EVERY compact Lie gauge group `D`, EVERY 4D torus `L ≥ 1`, and ALL `β₁ ≤ β₂`, increasing the
inverse coupling `β` monotonically lowers the mean Wilson action (equivalent to non-negative
specific heat `d⟨S_W⟩/dβ = -Var_β(S_W) ≤ 0`). -/
theorem ym4D_mean_action_antitone (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    ymMeanAction4D L D β₂ ≤ ymMeanAction4D L D β₁ := by
  have hact_cont := continuous_ymAction4D L D
  have hZ1 : 0 < ymPartition4D L D β₁ := ymPartition4D_pos L D β₁
  have hZ2 : 0 < ymPartition4D L D β₂ := ymPartition4D_pos L D β₂
  set c : ℝ := ymMeanAction4D L D β₂
  set Δ : ℝ := β₂ - β₁
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr hβ
  have hw1_int : Integrable (fun U : LatticeGaugeConfig4D L D.G => Real.exp (-β₁ * ymAction4D D U))
      (latticeHaarMeasure4D L D) :=
    (Real.continuous_exp.comp (continuous_const.mul hact_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hw2_int : Integrable (fun U : LatticeGaugeConfig4D L D.G => Real.exp (-β₂ * ymAction4D D U))
      (latticeHaarMeasure4D L D) :=
    (Real.continuous_exp.comp (continuous_const.mul hact_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSw1_int : Integrable (fun U : LatticeGaugeConfig4D L D.G =>
      ymAction4D D U * Real.exp (-β₁ * ymAction4D D U)) (latticeHaarMeasure4D L D) :=
    (hact_cont.mul (Real.continuous_exp.comp (continuous_const.mul hact_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hSw2_int : Integrable (fun U : LatticeGaugeConfig4D L D.G =>
      ymAction4D D U * Real.exp (-β₂ * ymAction4D D U)) (latticeHaarMeasure4D L D) :=
    (hact_cont.mul (Real.continuous_exp.comp (continuous_const.mul hact_cont))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : LatticeGaugeConfig4D L D.G,
      (ymAction4D D U - c) * Real.exp (-β₂ * ymAction4D D U) ≤
      Real.exp (-Δ * c) * ((ymAction4D D U - c) * Real.exp (-β₁ * ymAction4D D U)) := by
    intro U
    set s := ymAction4D D U
    have hexp_eq : Real.exp (-Δ * c) * Real.exp (-β₁ * s) =
        Real.exp (-β₂ * s) * Real.exp (Δ * (s - c)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp only [Δ]; ring
    have hnonneg : 0 ≤ (s - c) * (Real.exp (Δ * (s - c)) - 1) := by
      rcases le_total c s with hcs | hsc
      · exact mul_nonneg (sub_nonneg.mpr hcs)
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hΔ (sub_nonneg.mpr hcs))))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hsc)
          (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hΔ (sub_nonpos.mpr hsc))))
    have hmul := mul_nonneg (Real.exp_pos (-β₂ * s)).le hnonneg
    have hident : Real.exp (-β₂ * s) * ((s - c) * (Real.exp (Δ * (s - c)) - 1)) =
        Real.exp (-Δ * c) * ((s - c) * Real.exp (-β₁ * s)) - (s - c) * Real.exp (-β₂ * s) := by
      calc
        Real.exp (-β₂ * s) * ((s - c) * (Real.exp (Δ * (s - c)) - 1))
            = (s - c) * (Real.exp (-β₂ * s) * Real.exp (Δ * (s - c))) - (s - c) * Real.exp (-β₂ * s) := by ring
        _ = (s - c) * (Real.exp (-Δ * c) * Real.exp (-β₁ * s)) - (s - c) * Real.exp (-β₂ * s) := by rw [hexp_eq]
        _ = Real.exp (-Δ * c) * ((s - c) * Real.exp (-β₁ * s)) - (s - c) * Real.exp (-β₂ * s) := by ring
    linarith
  have hiL : Integrable (fun U : LatticeGaugeConfig4D L D.G =>
      (ymAction4D D U - c) * Real.exp (-β₂ * ymAction4D D U)) (latticeHaarMeasure4D L D) := by
    have hrew : (fun U : LatticeGaugeConfig4D L D.G =>
        (ymAction4D D U - c) * Real.exp (-β₂ * ymAction4D D U)) =
        fun U => ymAction4D D U * Real.exp (-β₂ * ymAction4D D U) -
          c * Real.exp (-β₂ * ymAction4D D U) := by funext U; ring
    rw [hrew]; exact hSw2_int.sub (hw2_int.const_mul c)
  have hiR : Integrable (fun U : LatticeGaugeConfig4D L D.G =>
      Real.exp (-Δ * c) * ((ymAction4D D U - c) * Real.exp (-β₁ * ymAction4D D U)))
      (latticeHaarMeasure4D L D) := by
    have hrew : (fun U : LatticeGaugeConfig4D L D.G =>
        (ymAction4D D U - c) * Real.exp (-β₁ * ymAction4D D U)) =
        fun U => ymAction4D D U * Real.exp (-β₁ * ymAction4D D U) -
          c * Real.exp (-β₁ * ymAction4D D U) := by funext U; ring
    have hiR0 : Integrable (fun U : LatticeGaugeConfig4D L D.G =>
        (ymAction4D D U - c) * Real.exp (-β₁ * ymAction4D D U)) (latticeHaarMeasure4D L D) := by
      rw [hrew]; exact hSw1_int.sub (hw1_int.const_mul c)
    exact hiR0.const_mul _
  have hint := integral_mono hiL hiR hpt
  have hLHS : (∫ U : LatticeGaugeConfig4D L D.G,
      (ymAction4D D U - c) * Real.exp (-β₂ * ymAction4D D U) ∂latticeHaarMeasure4D L D) = 0 := by
    have hrew : (fun U : LatticeGaugeConfig4D L D.G =>
        (ymAction4D D U - c) * Real.exp (-β₂ * ymAction4D D U)) =
        fun U => ymAction4D D U * Real.exp (-β₂ * ymAction4D D U) -
          c * Real.exp (-β₂ * ymAction4D D U) := by funext U; ring
    rw [hrew, integral_sub hSw2_int (hw2_int.const_mul c), integral_const_mul]
    have hcZ2 : c * (∫ U : LatticeGaugeConfig4D L D.G,
        Real.exp (-β₂ * ymAction4D D U) ∂latticeHaarMeasure4D L D) =
        ∫ U : LatticeGaugeConfig4D L D.G,
          ymAction4D D U * Real.exp (-β₂ * ymAction4D D U) ∂latticeHaarMeasure4D L D := by
      change ymMeanAction4D L D β₂ * ymPartition4D L D β₂ = _
      unfold ymMeanAction4D
      rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hZ2.ne', one_mul]
    rw [hcZ2, sub_self]
  have hRHS : (∫ U : LatticeGaugeConfig4D L D.G,
      Real.exp (-Δ * c) * ((ymAction4D D U - c) * Real.exp (-β₁ * ymAction4D D U))
      ∂latticeHaarMeasure4D L D) =
      Real.exp (-Δ * c) *
        ((∫ U : LatticeGaugeConfig4D L D.G,
          ymAction4D D U * Real.exp (-β₁ * ymAction4D D U) ∂latticeHaarMeasure4D L D) -
          c * ymPartition4D L D β₁) := by
    rw [integral_const_mul]
    refine congrArg (Real.exp (-Δ * c) * ·) ?_
    have hrew : (fun U : LatticeGaugeConfig4D L D.G =>
        (ymAction4D D U - c) * Real.exp (-β₁ * ymAction4D D U)) =
        fun U => ymAction4D D U * Real.exp (-β₁ * ymAction4D D U) -
          c * Real.exp (-β₁ * ymAction4D D U) := by funext U; ring
    rw [hrew, integral_sub hSw1_int (hw1_int.const_mul c), integral_const_mul]
    rfl
  rw [hLHS, hRHS] at hint
  have hdiff : 0 ≤ (∫ U : LatticeGaugeConfig4D L D.G,
      ymAction4D D U * Real.exp (-β₁ * ymAction4D D U) ∂latticeHaarMeasure4D L D) -
      c * ymPartition4D L D β₁ :=
    nonneg_of_mul_nonneg_right hint (Real.exp_pos _)
  have hce : c * ymPartition4D L D β₁ ≤ ∫ U : LatticeGaugeConfig4D L D.G,
      ymAction4D D U * Real.exp (-β₁ * ymAction4D D U) ∂latticeHaarMeasure4D L D := by linarith
  have hdiv : c ≤ (ymPartition4D L D β₁)⁻¹ * ∫ U : LatticeGaugeConfig4D L D.G,
      ymAction4D D U * Real.exp (-β₁ * ymAction4D D U) ∂latticeHaarMeasure4D L D := by
    have hmul := mul_le_mul_of_nonneg_left hce (inv_nonneg.mpr hZ1.le)
    have hlhs : (ymPartition4D L D β₁)⁻¹ * (c * ymPartition4D L D β₁) = c := by
      rw [mul_left_comm, inv_mul_cancel₀ hZ1.ne', mul_one]
    rwa [hlhs] at hmul
  exact hdiv

/-- **Corollary NA-4f — Global Plaquette Ordering on 4D `SU(N)` (`0 ≤ ⟨S_W⟩_{L, SU(N), β} ≤ 12 L⁴`)**:
for EVERY `L ≥ 2`, `N ≥ 2`, and `β ≥ 0`, the Boltzmann mean action lies in `[0, 12 L⁴]` (equivalently,
the average real plaquette trace is non-negative at all physical couplings `β ≥ 0`). -/
theorem ym4D_suN_mean_action_bounds (L N : ℕ) [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ ymMeanAction4D L (specialUnitaryGaugeGroupData N) β ∧
      ymMeanAction4D L (specialUnitaryGaugeGroupData N) β ≤ 12 * (L ^ 4 : ℝ) := by
  refine ⟨?_, ?_⟩
  · unfold ymMeanAction4D
    refine mul_nonneg (inv_nonneg.mpr (ymPartition4D_pos L _ β).le) ?_
    exact integral_nonneg fun U => mul_nonneg (ymAction4D_nonneg L _ U) (Real.exp_pos _).le
  · have hmono := ym4D_mean_action_antitone L (specialUnitaryGaugeGroupData N) hβ
    have h0 : ymMeanAction4D L (specialUnitaryGaugeGroupData N) 0 = 12 * (L ^ 4 : ℝ) := by
      unfold ymMeanAction4D ymPartition4D
      simpa using ym4D_suN_mean_action_eq L N hL hN
    linarith

end FreeEnergyBalaban4D

end

end PhysicsTree.Gauge.NonAbelian4D
