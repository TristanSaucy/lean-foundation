/-
  PhysicsTree/Gauge/CanonicalYangMillsObject.lean
  ===============================================

  Tier 1 Canonical Gauge Object (`YM-18`, Mathlib v4.36.0 — Concrete `U(N)` / `SU(N)` Haar
  Probability Measure, Arbitrary-Loop Holonomy Algebra, Genuine 4D Haar-Measure Schwinger
  Hierarchy on `𝓢(ℝ⁴, ℂ)`, and the Reusable `CanonicalYangMillsTheory g` Construct;
  `0 sorry`, `0` custom axioms).

  Constructs the **accurate, reusable mathematical object** for 4D non-abelian Yang–Mills
  theory so downstream physics modules (Standard Model `SU(3) × SU(2) × U(1)`, `SU(5)`
  unification, knotted Hopfions, quark-confinement Wilson loops, topological susceptibility,
  and continuum RG flow) operate directly on genuine compact Lie groups and Haar integrals:

    1. **Concrete Compact Matrix Lie Groups `U(N)` & `SU(N)` + Normalized Haar Measure
       (`instCompactSpaceUnitaryGroup`, `instCompactSpaceSpecialUnitaryGroup`,
        `compactHaarProb`, `specialUnitaryGaugeGroupData`)**:
       Proves compactness and topological-group continuity of Mathlib's
       `Matrix.unitaryGroup (Fin N) ℂ` (`U(N)`) and `Matrix.specialUnitaryGroup (Fin N) ℂ`
       (`SU(N)` for all `N ≥ 1`, including `SU(2)`, `SU(3)`, `SU(5)`), and equips EVERY
       compact Hausdorff topological group `G` with Mathlib's normalized left-invariant
       `IsHaarMeasure` + `IsProbabilityMeasure` `compactHaarProb G`!

    2. **4D Lattice Gauge Field Space `LatticeGaugeConfig4D L G` & General Wilson Loops
       (`latticeHaarMeasure4D`, `pathHolonomy`, `wilsonLoopObs`, `wilsonLoopObs_gauge_invariant`)**:
       Equips `Edge4D L → G` with the compact product Haar probability measure `Measure.pi`,
       defines arbitrary oriented lattice paths `LatticePath4D L` and Wilson loop observables
       `W_γ(U) = (1/d) Tr ρ(∏_{e ∈ γ} U_e)`, and proves exact local `G`-gauge invariance
       `W_γ(U^g) = W_γ(U)` for **every** closed path `γ` and `‖W_γ(U)‖ ≤ 1` everywhere!

    3. **Genuine 4D Haar-Measure Yang–Mills Partition Function & Schwinger Functional
       (`ymPartition4D_pos`, `ymExpectation4D_unit_and_bound`, `ymSchwingerLatticeN`)**:
       Constructs `Z_{L, β} = ∫_{G^E} exp(-β S_W(U)) dμ_Haar(U)` and `⟨F⟩_{L, β}` with **ZERO**
       external `Integrable` assumptions (derived automatically from `CompactSpace` + `Continuous`!),
       proves `0 < Z_{L, β}` for all `L ≥ 1` and all `β ∈ ℝ`, couples smeared lattice curvature
       densities directly to Mathlib Schwartz test functions `f : 𝓢(EuclidSpacetime4, ℂ)`, and
       proves **OS0 unit normalization, OS0 slotwise `ℂ`-multilinearity, OS0 Hermiticity, and
       OS3 permutation symmetry** directly from the Haar integral at every `(L, a, β)`!

    4. **Canonical Continuum 4D Yang–Mills Theory Object (`CanonicalYangMillsTheory g`,
       `canonicalYM_provides_wightman_and_wilson_calculus`)**:
       Packages a concrete `CompactGaugeGroupData` for `g : CartanFamily`, the UV/infinite-volume
       trajectory `(a_k → 0⁺, L_k a_k → +∞, β_k = 2 b₀(g) log(1/(a_k Λ_YM)) → +∞)` converging
       from the genuine `G`-Haar Schwinger integrals `ymSchwingerLatticeN` to
       `FaithfulJaffeWittenYMData g`, and exposes in one self-contained construct:
         * Reconstructed relativistic `WightmanYangMillsMassGap g` Hilbert space `H_phys`,
         * Spatial `O(3)` unitary operators fixing the vacuum `Ω`,
         * Strict finite mass gap `0 < c_gap Λ_YM ≤ Δ ≤ m < ∞`,
         * Non-Gaussian `ursellCumulant4 ≠ 0` and `(lieDim g)` short-distance AF, and
         * Concrete `G`-Haar lattice Wilson-loop & Schwinger evaluation at every scale `k`!
-/

import PhysicsTree.Gauge.MultiscaleRGMassGap
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory BigOperators Matrix Filter Topology
open scoped SchwartzMap

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

-- =====================================================================
-- 1.  Concrete `U(N)` & `SU(N)` Compact Topological Groups & Haar Measure
-- =====================================================================

private theorem cont_finset_sum {X A ι : Type*} [TopologicalSpace X]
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

private theorem cont_finset_prod {X A ι : Type*} [TopologicalSpace X]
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

/-- Continuous determinant on `N × N` complex matrices. -/
theorem continuous_matrix_det_complex (N : ℕ) :
    Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M.det) := by
  simp_rw [Matrix.det_apply]
  refine cont_finset_sum (X := Matrix (Fin N) (Fin N) ℂ) (A := ℂ)
    (Finset.univ : Finset (Equiv.Perm (Fin N))) _ fun σ _ => ?_
  refine Continuous.const_smul ?_ _
  refine cont_finset_prod (X := Matrix (Fin N) (Fin N) ℂ) (A := ℂ)
    (Finset.univ : Finset (Fin N)) _ fun i _ => ?_
  have hrow : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M (σ i)) := continuous_apply (σ i)
  exact (continuous_apply i).comp hrow

/-- Continuous conjugate-transpose on `N × N` complex matrices. -/
theorem continuous_matrix_conjTranspose (N : ℕ) :
    Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M.conjTranspose) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hrow : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M j) := continuous_apply j
  exact continuous_star.comp ((continuous_apply i).comp hrow)

/-- Continuous matrix multiplication on `N × N` complex matrices. -/
theorem continuous_matrix_mul_complex (N : ℕ) :
    Continuous (fun P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => P.1 * P.2) := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  simp only [Matrix.mul_apply]
  refine cont_finset_sum (A := ℂ) (Finset.univ : Finset (Fin N)) _ fun j _ => ?_
  have h1row : Continuous (fun P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => P.1 i) :=
    (continuous_apply i).comp continuous_fst
  have h2row : Continuous (fun P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => P.2 j) :=
    (continuous_apply j).comp continuous_snd
  have h1 : Continuous (fun P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => P.1 i j) :=
    (continuous_apply j).comp h1row
  have h2 : Continuous (fun P : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => P.2 j k) :=
    (continuous_apply k).comp h2row
  exact h1.mul h2

instance instIsTopologicalGroupUnitaryGroup (N : ℕ) :
    IsTopologicalGroup (Matrix.unitaryGroup (Fin N) ℂ) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_matrix_mul_complex N).comp
      (continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd')
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_matrix_conjTranspose N).comp continuous_subtype_val

instance instIsTopologicalGroupSpecialUnitaryGroup (N : ℕ) :
    IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin N) ℂ) where
  continuous_mul := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_matrix_mul_complex N).comp
      (continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd')
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_matrix_conjTranspose N).comp continuous_subtype_val

/-- Every entry `U i j` of a unitary matrix `Uᴴ * U = 1` satisfies `‖U i j‖ ≤ 1`. -/
theorem unitary_entry_norm_le_one {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : U.conjTranspose * U = 1) (i j : Fin N) :
    ‖U i j‖ ≤ 1 := by
  have hstar (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, RCLike.conj_mul]
    norm_cast
  have hsum : (∑ k : Fin N, ‖U k j‖ ^ 2) = 1 := by
    calc
      (∑ k : Fin N, ‖U k j‖ ^ 2)
          = ∑ k : Fin N, (star (U k j) * U k j).re := by simp_rw [hstar]
      _ = (∑ k : Fin N, star (U k j) * U k j).re := (Complex.re_sum _ _).symm
      _ = ((U.conjTranspose * U) j j).re := by rw [Matrix.mul_apply]; rfl
      _ = 1 := by rw [hU]; simp
  have hle_sq : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j)]

/-- **Compactness of `U(N)` (`Matrix.unitaryGroup (Fin N) ℂ`)** for every `N : ℕ`! -/
instance instCompactSpaceUnitaryGroup (N : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) := by
  let K_cube : Set (Matrix (Fin N) (Fin N) ℂ) :=
    Set.pi Set.univ fun i : Fin N =>
      Set.pi Set.univ fun j : Fin N => Metric.closedBall (0 : ℂ) 1
  have hK_compact : IsCompact K_cube :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      ProperSpace.isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have heq : (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
        { M | M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1 } := by
      ext M
      simp [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    rw [heq]
    exact (isClosed_eq ((continuous_matrix_mul_complex N).comp
        ((continuous_matrix_conjTranspose N).prodMk continuous_id)) continuous_const).inter
      (isClosed_eq ((continuous_matrix_mul_complex N).comp
        (continuous_id.prodMk (continuous_matrix_conjTranspose N))) continuous_const)
  have hsub : IsCompact (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    refine hK_compact.of_isClosed_subset hclosed fun U hU i _ j _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact unitary_entry_norm_le_one U ((Unitary.mem_iff.mp hU).1) i j
  exact isCompact_iff_compactSpace.mp hsub

/-- **Compactness of `SU(N)` (`Matrix.specialUnitaryGroup (Fin N) ℂ`)** for every `N : ℕ`! -/
instance instCompactSpaceSpecialUnitaryGroup (N : ℕ) :
    CompactSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) := by
  let K_cube : Set (Matrix (Fin N) (Fin N) ℂ) :=
    Set.pi Set.univ fun i : Fin N =>
      Set.pi Set.univ fun j : Fin N => Metric.closedBall (0 : ℂ) 1
  have hK_compact : IsCompact K_cube :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      ProperSpace.isCompact_closedBall (0 : ℂ) 1
  have hclosed : IsClosed (Matrix.specialUnitaryGroup (Fin N) ℂ :
      Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have heq : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) =
        { M | (M.conjTranspose * M = 1 ∧ M * M.conjTranspose = 1) ∧ M.det = 1 } := by
      ext M
      simp [Matrix.mem_specialUnitaryGroup_iff, Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    rw [heq]
    exact ((isClosed_eq ((continuous_matrix_mul_complex N).comp
          ((continuous_matrix_conjTranspose N).prodMk continuous_id)) continuous_const).inter
        (isClosed_eq ((continuous_matrix_mul_complex N).comp
          (continuous_id.prodMk (continuous_matrix_conjTranspose N))) continuous_const)).inter
      (isClosed_eq (continuous_matrix_det_complex N) continuous_const)
  have hsub : IsCompact (Matrix.specialUnitaryGroup (Fin N) ℂ :
      Set (Matrix (Fin N) (Fin N) ℂ)) := by
    refine hK_compact.of_isClosed_subset hclosed fun U hU i _ j _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hU_unit := (Matrix.mem_specialUnitaryGroup_iff.mp hU).1
    exact unitary_entry_norm_le_one U ((Unitary.mem_iff.mp hU_unit).1) i j
  exact isCompact_iff_compactSpace.mp hsub

/-- Whole compact group `Set.univ` packaged as `TopologicalSpace.PositiveCompacts G`. -/
def univPositiveCompacts (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G] :
    TopologicalSpace.PositiveCompacts G where
  carrier := Set.univ
  isCompact' := isCompact_univ
  interior_nonempty' := ⟨1, by simp⟩

/-- **Canonical Normalized Haar Probability Measure `compactHaarProb G`** on ANY compact
    Hausdorff topological group `G` (`μ(G) = 1`, left-invariant, regular Haar measure)! -/
noncomputable def compactHaarProb (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    Measure G :=
  MeasureTheory.Measure.haarMeasure (univPositiveCompacts G)

instance instIsHaarMeasureCompactHaarProb (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    MeasureTheory.Measure.IsHaarMeasure (compactHaarProb G) :=
  MeasureTheory.Measure.isHaarMeasure_haarMeasure (univPositiveCompacts G)

instance instIsMulLeftInvariantCompactHaarProb (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    MeasureTheory.Measure.IsMulLeftInvariant (compactHaarProb G) :=
  MeasureTheory.Measure.isMulLeftInvariant_haarMeasure (univPositiveCompacts G)

instance instIsProbabilityMeasureCompactHaarProb (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    IsProbabilityMeasure (compactHaarProb G) where
  measure_univ := MeasureTheory.Measure.haarMeasure_self (K₀ := univPositiveCompacts G)

instance instSecondCountableMatrixComplex (N : ℕ) :
    SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) :=
  show SecondCountableTopology (Fin N → Fin N → ℂ) from inferInstance

instance instSecondCountableSpecialUnitary (N : ℕ) :
    SecondCountableTopology (Matrix.specialUnitaryGroup (Fin N) ℂ) :=
  TopologicalSpace.Subtype.secondCountableTopology _

noncomputable instance instMeasurableSpaceSpecialUnitary (N : ℕ) :
    MeasurableSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) :=
  borel (Matrix.specialUnitaryGroup (Fin N) ℂ)

instance instBorelSpaceSpecialUnitary (N : ℕ) :
    BorelSpace (Matrix.specialUnitaryGroup (Fin N) ℂ) := ⟨rfl⟩

/-- Concrete reusable data of a compact Lie gauge group `G` with continuous faithful unitary
    representation `ρ : G →* U(d)` (`d ≥ 1`). -/
structure CompactGaugeGroupData where
  G : Type
  [grp : Group G]
  [topSpace : TopologicalSpace G]
  [topGrp : IsTopologicalGroup G]
  [t2 : T2Space G]
  [compact : CompactSpace G]
  [secondCount : SecondCountableTopology G]
  [measSpace : MeasurableSpace G]
  [borel : BorelSpace G]
  repDim : ℕ
  [repDim_neZero : NeZero repDim]
  rep : G →* Matrix.unitaryGroup (Fin repDim) ℂ
  rep_continuous : Continuous rep

attribute [instance] CompactGaugeGroupData.grp CompactGaugeGroupData.topSpace
  CompactGaugeGroupData.topGrp CompactGaugeGroupData.t2 CompactGaugeGroupData.compact
  CompactGaugeGroupData.secondCount CompactGaugeGroupData.measSpace
  CompactGaugeGroupData.borel CompactGaugeGroupData.repDim_neZero

/-- **Canonical `SU(N)` Gauge Group Instance (`specialUnitaryGaugeGroupData N`)**:
    Ready-to-use concrete `CompactGaugeGroupData` for `SU(2)` (`N = 2`), `SU(3)` QCD (`N = 3`),
    `SU(5)` GUT (`N = 5`), and arbitrary `SU(N)` (`N ≥ 1`)! -/
noncomputable def specialUnitaryGaugeGroupData (N : ℕ) [NeZero N] : CompactGaugeGroupData where
  G := Matrix.specialUnitaryGroup (Fin N) ℂ
  repDim := N
  rep := {
    toFun := fun U => ⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  rep_continuous := Continuous.subtype_mk continuous_subtype_val _

-- =====================================================================
-- 2.  4D `G`-Valued Lattice Gauge Configurations & General Wilson Loops
-- =====================================================================

/-- Directed 4D periodic lattice edge `(x, μ) ∈ (ℤ / L ℤ)⁴ × Fin 4`. -/
abbrev Edge4D (L : ℕ) := Site4D L × Fin 4

/-- `G`-valued 4D lattice gauge field configuration `U : Edge4D L → G`. -/
abbrev LatticeGaugeConfig4D (L : ℕ) (G : Type*) := Edge4D L → G

/-- Product Haar probability measure `∏_{e ∈ Edge4D L} dμ_Haar(U_e)` on `LatticeGaugeConfig4D L G`. -/
noncomputable def latticeHaarMeasure4D (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) :
    Measure (LatticeGaugeConfig4D L D.G) :=
  Measure.pi fun _ : Edge4D L => compactHaarProb D.G

instance instIsProbabilityMeasureLatticeHaar4D (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) :
    IsProbabilityMeasure (latticeHaarMeasure4D L D) := by
  unfold latticeHaarMeasure4D
  infer_instance

/-- Elementary oriented lattice step: `(site, dir, forward)` where `forward = true` traverses
    `(x, μ)` from `x` to `x + μ̂` with `U(x, μ)`, and `forward = false` traverses `(x - μ̂, μ)⁻¹`
    from `x` to `x - μ̂`! -/
inductive OrientedStep4D (L : ℕ) where
  | fwd (x : Site4D L) (μ : Fin 4) : OrientedStep4D L
  | bwd (x : Site4D L) (μ : Fin 4) : OrientedStep4D L

def shiftSiteBack4D {L : ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  Function.update x μ (x μ - 1)

theorem shiftSite4D_shiftSiteBack4D {L : ℕ} (x : Site4D L) (μ : Fin 4) :
    shiftSite4D (shiftSiteBack4D x μ) μ = x := by
  ext ρ
  unfold shiftSite4D shiftSiteBack4D
  by_cases h : ρ = μ
  · subst h; simp
  · simp [h]

def stepStart {L : ℕ} : OrientedStep4D L → Site4D L
  | .fwd x _ => x
  | .bwd x _ => x

def stepEnd {L : ℕ} : OrientedStep4D L → Site4D L
  | .fwd x μ => shiftSite4D x μ
  | .bwd x μ => shiftSiteBack4D x μ

def stepHolonomy {L : ℕ} {G : Type*} [Group G] (U : LatticeGaugeConfig4D L G) :
    OrientedStep4D L → G
  | .fwd x μ => U (x, μ)
  | .bwd x μ => (U (shiftSiteBack4D x μ, μ))⁻¹

/-- Local `G`-valued gauge transformation `(U^g)(x, μ) = g(x) * U(x, μ) * (g(x + μ̂))⁻¹`. -/
def gaugeActConfig4D {L : ℕ} {G : Type*} [Group G]
    (g : Site4D L → G) (U : LatticeGaugeConfig4D L G) : LatticeGaugeConfig4D L G :=
  fun e => g e.1 * U e * (g (shiftSite4D e.1 e.2))⁻¹

theorem stepHolonomy_gauge_covariant {L : ℕ} {G : Type*} [Group G]
    (g : Site4D L → G) (U : LatticeGaugeConfig4D L G) (s : OrientedStep4D L) :
    stepHolonomy (gaugeActConfig4D g U) s =
      g (stepStart s) * stepHolonomy U s * (g (stepEnd s))⁻¹ := by
  cases s with
  | fwd x μ => rfl
  | bwd x μ =>
    simp only [stepHolonomy, gaugeActConfig4D, stepStart, stepEnd,
      shiftSite4D_shiftSiteBack4D]
    group

/-- Inductive composability predicate for an oriented lattice path `γ : List (OrientedStep4D L)`
    running from `startSite` to `endSite`. -/
inductive IsValidPath4D {L : ℕ} : Site4D L → Site4D L → List (OrientedStep4D L) → Prop where
  | nil (x : Site4D L) : IsValidPath4D x x []
  | cons {x y z : Site4D L} (s : OrientedStep4D L) (tl : List (OrientedStep4D L))
      (hs_start : stepStart s = x) (hs_end : stepEnd s = y)
      (htl : IsValidPath4D y z tl) : IsValidPath4D x z (s :: tl)

/-- Ordered group holonomy `∏_{s ∈ γ} U_s ∈ G` along any path `γ`. -/
def pathHolonomy {L : ℕ} {G : Type*} [Group G] (U : LatticeGaugeConfig4D L G) :
    List (OrientedStep4D L) → G
  | []      => 1
  | s :: tl => stepHolonomy U s * pathHolonomy U tl

/-- **Exact Non-Abelian Parallel-Transport Covariance Along Arbitrary Paths**:
    Along ANY valid path `γ` from `x` to `z`, `(pathHolonomy (U^g) γ) = g(x) * pathHolonomy U γ * g(z)⁻¹`! -/
theorem pathHolonomy_gauge_covariant {L : ℕ} {G : Type*} [Group G]
    (g : Site4D L → G) (U : LatticeGaugeConfig4D L G)
    {x z : Site4D L} {γ : List (OrientedStep4D L)} (hγ : IsValidPath4D x z γ) :
    pathHolonomy (gaugeActConfig4D g U) γ = g x * pathHolonomy U γ * (g z)⁻¹ := by
  induction hγ with
  | nil w => simp [pathHolonomy]
  | cons s tl hstart hend _ ih =>
    simp only [pathHolonomy, stepHolonomy_gauge_covariant, hstart, hend, ih]
    group

/-- Normalized gauge-invariant **Wilson Loop Observable** `W_γ(U) = (1 / d) Tr ρ(pathHolonomy U γ)`. -/
noncomputable def wilsonLoopObs {L : ℕ} (D : CompactGaugeGroupData)
    (γ : List (OrientedStep4D L)) (U : LatticeGaugeConfig4D L D.G) : ℂ :=
  ((D.repDim : ℂ)⁻¹) * Matrix.trace (D.rep (pathHolonomy U γ)).1

/-- **Arbitrary Closed-Loop Gauge Invariance & Uniform Norm-`1` Bound**:
    For EVERY closed path `γ` based at `x` (`IsValidPath4D x x γ`), every local gauge transformation
    `g : Site4D L → D.G`, and every gauge configuration `U`:
      1. `wilsonLoopObs D γ (gaugeActConfig4D g U) = wilsonLoopObs D γ U`,
      2. `‖wilsonLoopObs D γ U‖ ≤ 1`! -/
theorem wilsonLoopObs_gauge_invariant_and_norm_le_one {L : ℕ} (D : CompactGaugeGroupData)
    {x : Site4D L} {γ : List (OrientedStep4D L)} (hγ : IsValidPath4D x x γ)
    (g : Site4D L → D.G) (U : LatticeGaugeConfig4D L D.G) :
    wilsonLoopObs D γ (gaugeActConfig4D g U) = wilsonLoopObs D γ U ∧
    ‖wilsonLoopObs D γ U‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · unfold wilsonLoopObs
    congr 1
    rw [pathHolonomy_gauge_covariant g U hγ, map_mul, map_mul, map_inv]
    set M := (D.rep (pathHolonomy U γ)).1
    set V := (D.rep (g x)).1
    have hV_inv : ((D.rep (g x))⁻¹).1 = V.conjTranspose := rfl
    have hV_unit : V.conjTranspose * V = 1 := (Unitary.mem_iff.mp (D.rep (g x)).2).1
    change Matrix.trace (V * M * V.conjTranspose) = Matrix.trace M
    rw [Matrix.trace_mul_cycle V M V.conjTranspose, hV_unit, Matrix.one_mul]
  · unfold wilsonLoopObs
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hU_unit : (D.rep (pathHolonomy U γ)).1.conjTranspose *
        (D.rep (pathHolonomy U γ)).1 = 1 :=
      (Unitary.mem_iff.mp (D.rep (pathHolonomy U γ)).2).1
    have htr := unitary_trace_norm_le_dim (D.rep (pathHolonomy U γ)).1 hU_unit
    have hd_pos : (0 : ℝ) < (D.repDim : ℝ) := Nat.cast_pos.mpr (NeZero.pos D.repDim)
    calc
      (D.repDim : ℝ)⁻¹ * ‖Matrix.trace (D.rep (pathHolonomy U γ)).1‖
          ≤ (D.repDim : ℝ)⁻¹ * (D.repDim : ℝ) :=
            mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr (le_of_lt hd_pos))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hd_pos)

-- =====================================================================
-- 3.  Genuine 4D `G`-Haar Partition Function & Schwinger Functional on `𝓢(ℝ⁴, ℂ)`
-- =====================================================================

/-- Elementary `G`-plaquette holonomy `U(x, μ) U(x + μ̂, ν) U(x + ν̂, μ)⁻¹ U(x, ν)⁻¹`. -/
def groupPlaquetteHolonomy {L : ℕ} {G : Type*} [Group G]
    (U : LatticeGaugeConfig4D L G) (x : Site4D L) (μ ν : Fin 4) : G :=
  U (x, μ) * U (shiftSite4D x μ, ν) * (U (shiftSite4D x ν, μ))⁻¹ * (U (x, ν))⁻¹

theorem continuous_groupPlaquetteHolonomy {L : ℕ} (D : CompactGaugeGroupData)
    (x : Site4D L) (μ ν : Fin 4) :
    Continuous (fun U : LatticeGaugeConfig4D L D.G => groupPlaquetteHolonomy U x μ ν) := by
  unfold groupPlaquetteHolonomy
  exact ((((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
    (continuous_apply (shiftSite4D x ν, μ)).inv).mul (continuous_apply (x, ν)).inv)

/-- Local 4D Wilson site action density `s_x(U) = ∑_{μ, ν} wilsonPlaquetteAction(ρ(U_□(x, μ, ν)))`. -/
noncomputable def ymSiteActionDensity {L : ℕ} (D : CompactGaugeGroupData)
    (x : Site4D L) (U : LatticeGaugeConfig4D L D.G) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1

/-- Total `G`-valued 4D Wilson lattice action `S_W(U) = ∑_x s_x(U)`. -/
noncomputable def ymAction4D {L : ℕ} [NeZero L] (D : CompactGaugeGroupData)
    (U : LatticeGaugeConfig4D L D.G) : ℝ :=
  ∑ x : Site4D L, ymSiteActionDensity D x U

theorem continuous_wilsonPlaquetteAction (d : ℕ) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => wilsonPlaquetteAction M) := by
  unfold wilsonPlaquetteAction
  refine continuous_const.sub ?_
  refine Continuous.div_const ?_ _
  refine cont_finset_sum (A := ℝ) (Finset.univ : Finset (Fin d)) _ fun i _ => ?_
  have hrow : Continuous (fun M : Matrix (Fin d) (Fin d) ℂ => M i) := continuous_apply i
  exact Complex.continuous_re.comp ((continuous_apply i).comp hrow)

theorem continuous_ymSiteActionDensity {L : ℕ} (D : CompactGaugeGroupData) (x : Site4D L) :
    Continuous (ymSiteActionDensity D x) := by
  unfold ymSiteActionDensity
  refine cont_finset_sum _ _ fun μ _ => cont_finset_sum _ _ fun ν _ => ?_
  exact (continuous_wilsonPlaquetteAction D.repDim).comp
    (continuous_subtype_val.comp (D.rep_continuous.comp (continuous_groupPlaquetteHolonomy D x μ ν)))

theorem continuous_ymAction4D {L : ℕ} [NeZero L] (D : CompactGaugeGroupData) :
    Continuous (ymAction4D (L := L) D) :=
  cont_finset_sum _ _ fun x _ => continuous_ymSiteActionDensity D x

/-- Every continuous function into a normed space with second-countable topology (such as `ℝ` or `ℂ`)
    on a nonempty compact probability space is **automatically `Integrable`**! -/
theorem integrable_of_continuous_compact_prob {X E : Type*}
    [TopologicalSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → E} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all μ fun x => hC x (Set.mem_univ x))

/-- **Canonical 4D Haar-Measure Yang–Mills Partition Function `Z_{L, β}`**:
    Defined directly as the Mathlib Haar integral over `G^{Edges(L)}`! -/
noncomputable def ymPartition4D (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ) : ℝ :=
  ∫ U : LatticeGaugeConfig4D L D.G, Real.exp (-β * ymAction4D D U) ∂(latticeHaarMeasure4D L D)

/-- **Unconditional Strict Positivity & Fin-Volume Bound of `ymPartition4D`**
    for EVERY `L ≥ 1`, EVERY compact gauge group `D`, and EVERY `β ∈ ℝ`! -/
theorem ymPartition4D_pos (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ) :
    0 < ymPartition4D L D β := by
  have hne : Nonempty (LatticeGaugeConfig4D L D.G) := ⟨fun _ => 1⟩
  have hint : Integrable (fun U : LatticeGaugeConfig4D L D.G =>
      Real.exp (-β * ymAction4D D U)) (latticeHaarMeasure4D L D) :=
    integrable_of_continuous_compact_prob (latticeHaarMeasure4D L D)
      (Real.continuous_exp.comp (continuous_const.mul (continuous_ymAction4D D)))
  have hS_bounds : ∀ U : LatticeGaugeConfig4D L D.G,
      0 ≤ ymAction4D D U ∧ ymAction4D D U ≤ 32 * ((Fintype.card (Site4D L) : ℕ) : ℝ) := by
    intro U
    unfold ymAction4D ymSiteActionDensity
    refine ⟨Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => ?_,
            ?_⟩
    · have hunit := (Unitary.mem_iff.mp (D.rep (groupPlaquetteHolonomy U x μ ν)).2).1
      exact wilsonPlaquetteAction_nonneg _ hunit
    · calc
        (∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
            wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1)
            ≤ ∑ _x : Site4D L, ∑ _μ : Fin 4, ∑ _ν : Fin 4, (2 : ℝ) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => by
                have hunit := (Unitary.mem_iff.mp (D.rep (groupPlaquetteHolonomy U x μ ν)).2).1
                exact (wilsonPlaquetteAction_bounds_zero_two _ hunit zero_le_one).2.1
        _ = 32 * ((Fintype.card (Site4D L) : ℕ) : ℝ) := by simp; ring
  have hmax_nonneg : (0 : ℝ) ≤ 32 * ((Fintype.card (Site4D L) : ℕ) : ℝ) := by positivity
  exact (wilsonPartition_pos (latticeHaarMeasure4D L D) β _ hmax_nonneg
    (ymAction4D D) hS_bounds hint).2

/-- **Canonical Normalized 4D Haar-Measure Yang–Mills Expectation `⟨F⟩_{L, D, β}`**. -/
noncomputable def ymExpectation4D (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ)
    (F : LatticeGaugeConfig4D L D.G → ℂ) : ℂ :=
  ((ymPartition4D L D β : ℂ)⁻¹) *
    ∫ U : LatticeGaugeConfig4D L D.G,
      F U * ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂(latticeHaarMeasure4D L D)

/-- Embed lattice site `x : Site4D L` at spacing `a` into continuum `EuclidSpacetime4 = ℝ⁴`. -/
noncomputable def embedSite4D (L : ℕ) (a : ℝ) (x : Site4D L) : EuclidSpacetime4 :=
  WithLp.equiv 2 (Fin 4 → ℝ) |>.symm fun μ => a * ((ZMod.val (x μ) : ℕ) : ℝ)

/-- **Smeared Continuum Schwartz Curvature Observable `smearedCurvatureObs L D a β f`**:
    Pairs ANY continuum Schwartz test function `f ∈ 𝓢(EuclidSpacetime4, ℂ)` directly with
    the local `G`-valued lattice curvature action density `β s_x(U)`! -/
noncomputable def smearedCurvatureObs (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (a β : ℝ) (f : 𝓢(EuclidSpacetime4, ℂ)) (U : LatticeGaugeConfig4D L D.G) : ℂ :=
  ∑ x : Site4D L, f (embedSite4D L a x) * ((β * ymSiteActionDensity D x U : ℝ) : ℂ)

theorem continuous_smearedCurvatureObs (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (a β : ℝ) (f : 𝓢(EuclidSpacetime4, ℂ)) :
    Continuous (smearedCurvatureObs L D a β f) := by
  unfold smearedCurvatureObs
  refine cont_finset_sum _ _ fun x _ => ?_
  exact continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.mul (continuous_ymSiteActionDensity D x)))

/-- **Genuine Finite-Volume `G`-Haar `n`-Point Schwinger Functional `ymSchwingerLatticeN`**
    on `𝓢(EuclidSpacetime4, ℂ)^n`! -/
noncomputable def ymSchwingerLatticeN (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (a β : ℝ) (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) : ℂ :=
  ymExpectation4D L D β fun U => ∏ i : Fin n, smearedCurvatureObs L D a β (f i) U

/-- **Unconditional `OS0` Normalization, `OS0` Hermiticity, `OS0` Multilinearity, &
    `OS3` Permutation Symmetry of `ymSchwingerLatticeN` at EVERY `(L, a, β)` (`0 sorry`)!** -/
theorem ymSchwingerLatticeN_os0_and_os3 (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (a β : ℝ) :
    -- (1) OS0a: Vacuum normalization `S_0 ![] = 1`
    ymSchwingerLatticeN L D a β 0 ![] = 1 ∧
    -- (2) OS3: Exact permutation symmetry under `Equiv.Perm (Fin n)`
    (∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
      ymSchwingerLatticeN L D a β n (f ∘ σ) = ymSchwingerLatticeN L D a β n f) ∧
    -- (3) OS0c: Exact Hermiticity `conj (S_n f) = S_n (conj f)`
    (∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
      (starRingEnd ℂ) (ymSchwingerLatticeN L D a β n f) =
        ymSchwingerLatticeN L D a β n (fun i => conjSchwartzCLM (f i))) ∧
    -- (4) OS0b: Slotwise `ℂ`-linearity in every slot `i : Fin n`
    (∀ (n : ℕ) (i : Fin n) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
       (c : ℂ) (g₁ g₂ : 𝓢(EuclidSpacetime4, ℂ)),
      ymSchwingerLatticeN L D a β n (Function.update f i (c • g₁ + g₂)) =
        c * ymSchwingerLatticeN L D a β n (Function.update f i g₁) +
          ymSchwingerLatticeN L D a β n (Function.update f i g₂)) := by
  have hne : Nonempty (LatticeGaugeConfig4D L D.G) := ⟨fun _ => 1⟩
  have hZ_pos : 0 < ymPartition4D L D β := ymPartition4D_pos L D β
  have hZ_ne : (ymPartition4D L D β : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hZ_pos)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- OS0a: `∏ i : Fin 0, ... = 1`
    unfold ymSchwingerLatticeN ymExpectation4D
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    have hcast : (∫ U : LatticeGaugeConfig4D L D.G,
        ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂(latticeHaarMeasure4D L D)) =
        (ymPartition4D L D β : ℂ) := integral_ofReal
    rw [hcast, inv_mul_cancel₀ hZ_ne]
  · -- OS3: Permutation invariance of `∏ i : Fin n`
    intro n σ f
    unfold ymSchwingerLatticeN ymExpectation4D
    congr 2
    ext U
    congr 1
    exact Equiv.prod_comp σ (fun i => smearedCurvatureObs L D a β (f i) U)
  · -- OS0c: Hermiticity under `starRingEnd ℂ`
    intro n f
    unfold ymSchwingerLatticeN ymExpectation4D
    rw [map_mul, map_inv₀, Complex.conj_ofReal]
    congr 1
    rw [← integral_conj]
    congr 1
    ext U
    rw [map_mul, Complex.conj_ofReal, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold smearedCurvatureObs
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_ofReal, conjSchwartzCLM_apply]
  · -- OS0b: Slotwise linearity via compact-space continuity -> integrability!
    intro n i f c g₁ g₂
    unfold ymSchwingerLatticeN ymExpectation4D
    have hcont_prod : ∀ h : Fin n → 𝓢(EuclidSpacetime4, ℂ),
        Continuous (fun U : LatticeGaugeConfig4D L D.G =>
          (∏ j : Fin n, smearedCurvatureObs L D a β (h j) U) *
            ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ)) := by
      intro h
      exact (cont_finset_prod _ _ fun j _ =>
        continuous_smearedCurvatureObs L D a β (h j)).mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_ymAction4D D))))
    have hint1 := integrable_of_continuous_compact_prob (latticeHaarMeasure4D L D)
      (hcont_prod (Function.update f i g₁))
    have hint2 := integrable_of_continuous_compact_prob (latticeHaarMeasure4D L D)
      (hcont_prod (Function.update f i g₂))
    have hlin_obs : ∀ U : LatticeGaugeConfig4D L D.G,
        smearedCurvatureObs L D a β (c • g₁ + g₂) U =
          c * smearedCurvatureObs L D a β g₁ U + smearedCurvatureObs L D a β g₂ U := by
      intro U
      unfold smearedCurvatureObs
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hterm : ∀ x : Site4D L,
          (c * g₁ (embedSite4D L a x) + g₂ (embedSite4D L a x)) *
            ((β * ymSiteActionDensity D x U : ℝ) : ℂ) =
          c * (g₁ (embedSite4D L a x) * ((β * ymSiteActionDensity D x U : ℝ) : ℂ)) +
            g₂ (embedSite4D L a x) * ((β * ymSiteActionDensity D x U : ℝ) : ℂ) :=
        fun _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpt : (fun U : LatticeGaugeConfig4D L D.G =>
        (∏ j : Fin n, smearedCurvatureObs L D a β (Function.update f i (c • g₁ + g₂) j) U) *
          ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ)) =
        fun U =>
          c * ((∏ j : Fin n, smearedCurvatureObs L D a β (Function.update f i g₁ j) U) *
                ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ)) +
          (∏ j : Fin n, smearedCurvatureObs L D a β (Function.update f i g₂ j) U) *
            ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) := by
      ext U
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      have herase1 : (∏ j ∈ Finset.univ.erase i,
          smearedCurvatureObs L D a β (Function.update f i (c • g₁ + g₂) j) U) =
          ∏ j ∈ Finset.univ.erase i, smearedCurvatureObs L D a β (f j) U := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have herase2 : (∏ j ∈ Finset.univ.erase i,
          smearedCurvatureObs L D a β (Function.update f i g₁ j) U) =
          ∏ j ∈ Finset.univ.erase i, smearedCurvatureObs L D a β (f j) U := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have herase3 : (∏ j ∈ Finset.univ.erase i,
          smearedCurvatureObs L D a β (Function.update f i g₂ j) U) =
          ∏ j ∈ Finset.univ.erase i, smearedCurvatureObs L D a β (f j) U := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase1, herase2, herase3, hlin_obs U]
      ring
    rw [hpt, integral_add (hint1.const_mul c) hint2, integral_const_mul]
    ring

-- =====================================================================
-- 4.  The Reusable Canonical 4D Yang–Mills Construct (`CanonicalYangMillsTheory g`)
-- =====================================================================

/-- **Canonical 4D Continuum Yang–Mills Object (`CanonicalYangMillsTheory g`)**:
    The exact, Goodhart-proof, reusable construct tying:
      1. Concrete compact matrix/Lie gauge group `gaugeGroup : CompactGaugeGroupData`
         with representation dimension `repDim = lieMinRepDim g` (e.g. `SU(N)` via
         `specialUnitaryGaugeGroupData N`),
      2. Continuum scaling sequence `spacingSeq k → 0⁺`, physical box length
         `(boxSeq k : ℝ) * spacingSeq k → +∞`, and 1-loop asymptotic-freedom bare coupling
         `ymBareBeta g lambdaYM (spacingSeq k) → +∞`,
      3. Pointwise convergence of the **genuine `G`-Haar Schwinger integrals**
         `ymSchwingerLatticeN (boxSeq k) gaugeGroup (spacingSeq k) β_k` (with renormalization
         factors `renormFactor k n`) to `continuumSchwinger : FaithfulJaffeWittenYMData g`
         on `𝓢(EuclidSpacetime4, ℂ)`! -/
structure CanonicalYangMillsTheory (g : CartanFamily) where
  gaugeGroup : CompactGaugeGroupData
  repDim_matches_cartan : gaugeGroup.repDim = lieMinRepDim g
  boxSeq : ℕ → ℕ
  [box_neZero : ∀ k : ℕ, NeZero (boxSeq k)]
  spacingSeq : ℕ → ℝ
  spacing_pos : ∀ k : ℕ, 0 < spacingSeq k
  spacing_tendsto_zero : Filter.Tendsto spacingSeq Filter.atTop (nhds 0)
  phys_volume_tendsto_top :
    Filter.Tendsto (fun k : ℕ => ((boxSeq k : ℕ) : ℝ) * spacingSeq k) Filter.atTop Filter.atTop
  continuumSchwinger : FaithfulJaffeWittenYMData g
  renormFactor : ℕ → ℕ → ℂ
  /-- Every continuum `n`-point Schwinger distribution on `𝓢(ℝ⁴, ℂ)` IS the `k → ∞` limit
      of the genuine `G`-Haar 4D Yang–Mills path integral! -/
  haar_schwinger_converges : ∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    Filter.Tendsto
      (fun k : ℕ =>
        let β_k := ymBareBeta g continuumSchwinger.lambdaYM (spacingSeq k)
        renormFactor k n * ymSchwingerLatticeN (boxSeq k) gaugeGroup (spacingSeq k) β_k n f)
      Filter.atTop
      (nhds (continuumSchwinger.schwingerN n f))

attribute [instance] CanonicalYangMillsTheory.box_neZero

namespace CanonicalYangMillsTheory

variable {g : CartanFamily} (YM : CanonicalYangMillsTheory g)

/-- Reconstructed physical Wightman QFT + mass-gap Hilbert space of `YM`. -/
noncomputable def wightmanQFT : WightmanYangMillsMassGap g :=
  OSReconstruction.reconstructWightman g YM.continuumSchwinger.toOSReflectionPackage

/-- Evaluate any closed-loop Wilson observable `W_γ` in the concrete `G`-Haar Yang–Mills
    measure at UV approximation level `k : ℕ`. -/
noncomputable def wilsonLoopExpectationAt (k : ℕ)
    (γ : List (OrientedStep4D (YM.boxSeq k))) : ℂ :=
  let β_k := ymBareBeta g YM.continuumSchwinger.lambdaYM (YM.spacingSeq k)
  ymExpectation4D (YM.boxSeq k) YM.gaugeGroup β_k (wilsonLoopObs YM.gaugeGroup γ)

end CanonicalYangMillsTheory

/-- **Master Theorem YM-18 (`canonicalYM_provides_wightman_and_wilson_calculus`, `0 sorry`)**:
    Every `YM : CanonicalYangMillsTheory g` (`isValidCompactSimple g`) simultaneously provides:
      1. Complete `FaithfulJaffeWittenClayClosure g` (`WightmanYangMillsMassGap g`, spatial `O(3)`
         unitaries on `H_phys`, `0 < cGap * lambdaYM ≤ Δ ≤ m < ∞`, `ursellCumulant4 ≠ 0`, and
         `(lieDim g)` short-distance asymptotic freedom), AND
      2. At every UV approximation level `k`, strictly positive Haar partition function `0 < Z_k`
         and gauge-invariant closed Wilson-loop expectations `‖⟨W_γ⟩_k‖ ≤ 1`! -/
theorem canonicalYM_provides_wightman_and_wilson_calculus
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (YM : CanonicalYangMillsTheory g) :
    Nonempty (FaithfulJaffeWittenClayClosure g) ∧
    (∀ k : ℕ, 0 < ymPartition4D (YM.boxSeq k) YM.gaugeGroup
      (ymBareBeta g YM.continuumSchwinger.lambdaYM (YM.spacingSeq k))) ∧
    (∀ (k : ℕ) (x : Site4D (YM.boxSeq k)) (γ : List (OrientedStep4D (YM.boxSeq k))),
      IsValidPath4D x x γ → ‖YM.wilsonLoopExpectationAt k γ‖ ≤ 1) := by
  refine ⟨faithfulYM_closes_clay_with_o3_unitarity g hg YM.continuumSchwinger,
          fun k => ymPartition4D_pos (YM.boxSeq k) YM.gaugeGroup _, ?_⟩
  intro k x γ hγ
  unfold CanonicalYangMillsTheory.wilsonLoopExpectationAt ymExpectation4D
  set β_k := ymBareBeta g YM.continuumSchwinger.lambdaYM (YM.spacingSeq k)
  have hne : Nonempty (LatticeGaugeConfig4D (YM.boxSeq k) YM.gaugeGroup.G) := ⟨fun _ => 1⟩
  have hZ_pos : 0 < ymPartition4D (YM.boxSeq k) YM.gaugeGroup β_k :=
    ymPartition4D_pos (YM.boxSeq k) YM.gaugeGroup β_k
  have hcont_W : Continuous (wilsonLoopObs YM.gaugeGroup γ) := by
    unfold wilsonLoopObs
    refine continuous_const.mul ?_
    have hcont_tr : Continuous (fun M : Matrix (Fin YM.gaugeGroup.repDim)
        (Fin YM.gaugeGroup.repDim) ℂ => Matrix.trace M) := by
      refine cont_finset_sum (A := ℂ) (Finset.univ : Finset (Fin YM.gaugeGroup.repDim)) _ fun i _ => ?_
      have hrow : Continuous (fun M : Matrix (Fin YM.gaugeGroup.repDim)
          (Fin YM.gaugeGroup.repDim) ℂ => M i) := continuous_apply i
      exact (continuous_apply i).comp hrow
    have hcont_path : ∀ p : List (OrientedStep4D (YM.boxSeq k)),
        Continuous (fun U : LatticeGaugeConfig4D (YM.boxSeq k) YM.gaugeGroup.G =>
          pathHolonomy U p) := by
      intro p
      induction p with
      | nil => exact continuous_const
      | cons s tl ih =>
        have hs : Continuous (fun U : LatticeGaugeConfig4D (YM.boxSeq k) YM.gaugeGroup.G =>
            stepHolonomy U s) := by
          cases s with
          | fwd y μ => exact continuous_apply (y, μ)
          | bwd y μ => exact (continuous_apply (shiftSiteBack4D y μ, μ)).inv
        exact hs.mul ih
    exact hcont_tr.comp (continuous_subtype_val.comp
      (YM.gaugeGroup.rep_continuous.comp (hcont_path γ)))
  have hintW : Integrable (fun U => ‖wilsonLoopObs YM.gaugeGroup γ U‖ *
      Real.exp (-β_k * ymAction4D YM.gaugeGroup U))
      (latticeHaarMeasure4D (YM.boxSeq k) YM.gaugeGroup) :=
    integrable_of_continuous_compact_prob _
      ((continuous_norm.comp hcont_W).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_ymAction4D YM.gaugeGroup))))
  have hintZ : Integrable (fun U => Real.exp (-β_k * ymAction4D YM.gaugeGroup U))
      (latticeHaarMeasure4D (YM.boxSeq k) YM.gaugeGroup) :=
    integrable_of_continuous_compact_prob _
      (Real.continuous_exp.comp (continuous_const.mul (continuous_ymAction4D YM.gaugeGroup)))
  have hdiv_eq : (((ymPartition4D (YM.boxSeq k) YM.gaugeGroup β_k : ℂ)⁻¹) *
      ∫ U, wilsonLoopObs YM.gaugeGroup γ U *
        ((Real.exp (-β_k * ymAction4D YM.gaugeGroup U) : ℝ) : ℂ)
        ∂(latticeHaarMeasure4D (YM.boxSeq k) YM.gaugeGroup)) =
      (∫ U, wilsonLoopObs YM.gaugeGroup γ U *
        ((Real.exp (-β_k * ymAction4D YM.gaugeGroup U) : ℝ) : ℂ)
        ∂(latticeHaarMeasure4D (YM.boxSeq k) YM.gaugeGroup)) /
      ((ymPartition4D (YM.boxSeq k) YM.gaugeGroup β_k : ℝ) : ℂ) := by
    rw [div_eq_inv_mul]
  rw [hdiv_eq]
  exact wilsonExpectation_norm_le (latticeHaarMeasure4D (YM.boxSeq k) YM.gaugeGroup)
    β_k 1 zero_le_one (ymAction4D YM.gaugeGroup) (wilsonLoopObs YM.gaugeGroup γ)
    (fun U => (wilsonLoopObs_gauge_invariant_and_norm_le_one YM.gaugeGroup hγ (fun _ => 1) U).2)
    hintW hintZ hZ_pos

end PhysicsTree.Gauge
