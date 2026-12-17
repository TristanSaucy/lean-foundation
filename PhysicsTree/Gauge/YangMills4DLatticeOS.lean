import PhysicsTree.Gauge.CanonicalYangMillsObject
import PhysicsTree.Gauge.OSReconstruction
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Full 4D non-abelian Wilson lattice Yang–Mills: gauge invariance, OS1, OS2, and GNS Hilbert space

Builds directly on the genuine 4D `G`-Haar Wilson lattice gauge theory in
`CanonicalYangMillsObject.lean` (`CompactGaugeGroupData`, `specialUnitaryGaugeGroupData`,
`latticeHaarMeasure4D`, `ymAction4D`, `ymExpectation4D`, `ymSchwingerLatticeN`).

Proves unconditionally (`0 sorry`, standard Lean axioms only) for EVERY compact Lie
gauge group `D : CompactGaugeGroupData` (including `SU(2), SU(3), SU(5), SU(N)`),
EVERY coupling `β ∈ ℝ`, and EVERY 4D periodic torus of even time extent `2 * M ≥ 2`:

1. **Compact non-abelian unimodularity (`instIsMulRightInvariantCompactHaarProb`,
   `instIsInvInvariantCompactHaarProb`)**: the normalized Haar probability measure on any
   compact second-countable Hausdorff group is right-invariant and inversion-invariant.
2. **Exact 4D local gauge invariance (`ymSiteActionDensity_gauge_invariant`,
   `ymAction4D_gauge_invariant`, `smearedCurvatureObs_gauge_invariant`,
   `latticeHaarMeasure4D_gauge_invariant`, `ymExpectation4D_gauge_invariant`)**:
   both the action and the product Haar measure are invariant under local `G`-valued
   gauge transformations `U(x, μ) ↦ g(x) U(x, μ) g(x + μ̂)⁻¹`.
3. **Exact 4D lattice translation invariance (`OS1_lat`)**:
   `ymAction4D_translate`, `ymExpectation4D_translate`, and
   `ymLatticeSiteCorr_translate_invariant` for all `n`-point Schwinger functions.
4. **Exact 4D Osterwalder–Seiler Site-Reflection Positivity (`OS2_4D`)**:
   for `L = 2 * M ≥ 2`, partitions `Edge4D (2 * M)` into hyperplane edges `E₀`,
   positive-time edges `E₊`, and reflected negative-time edges `E₋`, proves exact action
   splitting `S_W(U) = S_+(U_+, U_0) + S_+(Θ U_-, U_0) + S_0(U_0)` (zero plaquettes
   cross `t = 0` or `t = M`), factors `latticeHaarMeasure4D` onto `(μ₊ × μ₊) × μ₀`,
   and proves via `wilson_reflection_positivity_all_couplings` that EVERY finite
   linear combination of arbitrary-degree positive-time gauge-invariant observables
   obeys `Im ⟨(Θ F)* F⟩ = 0` and `0 ≤ Re ⟨(Θ F)* F⟩` (`ym4D_os2_reflection_positive`,
   `ym4D_mixed_degree_curvature_os2`).
5. **Genuine finite-volume 4D non-abelian Yang–Mills OS Hilbert space**:
   constructs `LatticeYMHilbert M D β` via `PreInnerProductSpace.Core` +
   `UniformSpace.Completion` directly on the algebra of positive-time 4D Yang–Mills
   observables, with unit vacuum `latticeYMVacuum M D β`.

Scope: this establishes the exact finite-volume 4D non-abelian lattice OS0–OS3
structure and physical Hilbert space. Taking the continuum/infinite-volume limit
`(a, L, β) → (0⁺, ∞, ∞)` with uniform renormalization bounds, continuous `O(4)`
restoration, uniform mass gap, and non-triviality remains the open analytical frontier.
-/

open MeasureTheory BigOperators Matrix Filter Topology

namespace PhysicsTree.Gauge

-- =====================================================================
-- 1.  Unimodularity of Every Compact Non-Abelian Lie Gauge Group `G`
-- =====================================================================

section CompactUnimodular

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Right multiplication on a compact second-countable Hausdorff group preserves
normalized Haar measure (`IsMulRightInvariant (compactHaarProb G)`). -/
instance instIsMulRightInvariantCompactHaarProb :
    Measure.IsMulRightInvariant (compactHaarProb G) := by
  constructor
  intro g
  let μ := compactHaarProb G
  let ν := Measure.map (fun x : G => x * g) μ
  have hmeas_r : Measurable (fun x : G => x * g) := (continuous_mul_const g).measurable
  have hleft : Measure.IsMulLeftInvariant ν := by
    constructor
    intro h
    have hmeas_l : Measurable (fun x : G => h * x) := (continuous_const_mul h).measurable
    change Measure.map (fun x : G => h * x) (Measure.map (fun x : G => x * g) μ) =
      Measure.map (fun x : G => x * g) μ
    rw [Measure.map_map hmeas_l hmeas_r]
    have hcomm : (fun x : G => h * x) ∘ (fun x : G => x * g) =
        (fun x : G => x * g) ∘ (fun x : G => h * x) := by
      funext x
      simp [mul_assoc]
    rw [hcomm, ← Measure.map_map hmeas_r hmeas_l, (measurePreserving_mul_left μ h).map_eq]
  have hfin : IsFiniteMeasure ν := by
    constructor
    rw [Measure.map_apply hmeas_r MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μ Set.univ
  have hsmul : ν = Measure.haarScalarFactor ν μ • μ :=
    Measure.isMulLeftInvariant_eq_smul ν μ
  have huniv_ν : ν Set.univ = 1 := by
    rw [Measure.map_apply hmeas_r MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hC : Measure.haarScalarFactor ν μ = 1 := by
    have h1 := congrArg (fun m : Measure G => m Set.univ) hsmul
    rw [huniv_ν, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact ENNReal.coe_eq_one.mp h1.symm
  show ν = μ
  rw [hsmul, hC, one_smul]

/-- Inversion `x ↦ x⁻¹` preserves normalized Haar measure on EVERY compact
non-abelian second-countable Hausdorff group (`IsInvInvariant (compactHaarProb G)`). -/
instance instIsInvInvariantCompactHaarProb :
    Measure.IsInvInvariant (compactHaarProb G) := by
  constructor
  let μ := compactHaarProb G
  let ν := Measure.map Inv.inv μ
  have hmeas_inv : Measurable (Inv.inv : G → G) := continuous_inv.measurable
  have hleft : Measure.IsMulLeftInvariant ν := by
    constructor
    intro g
    have hmeas_l : Measurable (fun x : G => g * x) := (continuous_const_mul g).measurable
    have hmeas_r : Measurable (fun x : G => x * g⁻¹) := (continuous_mul_const g⁻¹).measurable
    change Measure.map (fun x : G => g * x) (Measure.map Inv.inv μ) = Measure.map Inv.inv μ
    rw [Measure.map_map hmeas_l hmeas_inv]
    have hcomm : (fun x : G => g * x) ∘ Inv.inv = Inv.inv ∘ (fun x : G => x * g⁻¹) := by
      funext x
      simp
    rw [hcomm, ← Measure.map_map hmeas_inv hmeas_r, (measurePreserving_mul_right μ g⁻¹).map_eq]
  have hfin : IsFiniteMeasure ν := by
    constructor
    rw [Measure.map_apply hmeas_inv MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top μ Set.univ
  have hsmul : ν = Measure.haarScalarFactor ν μ • μ :=
    Measure.isMulLeftInvariant_eq_smul ν μ
  have huniv_ν : ν Set.univ = 1 := by
    rw [Measure.map_apply hmeas_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hC : Measure.haarScalarFactor ν μ = 1 := by
    have h1 := congrArg (fun m : Measure G => m Set.univ) hsmul
    rw [huniv_ν, smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact ENNReal.coe_eq_one.mp h1.symm
  show ν = μ
  rw [hsmul, hC, one_smul]

end CompactUnimodular

-- =====================================================================
-- 2.  Exact 4D Local Non-Abelian Gauge Invariance of Action & Measure
-- =====================================================================

theorem ymExpectation4D_one (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ) :
    ymExpectation4D L D β (fun _ => (1 : ℂ)) = 1 := by
  unfold ymExpectation4D ymPartition4D
  have hpos : 0 < ∫ U : LatticeGaugeConfig4D L D.G,
      Real.exp (-β * ymAction4D D U) ∂latticeHaarMeasure4D L D :=
    ymPartition4D_pos L D β
  have hne : ((∫ U : LatticeGaugeConfig4D L D.G,
      Real.exp (-β * ymAction4D D U) ∂latticeHaarMeasure4D L D : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hint :
      (∫ U : LatticeGaugeConfig4D L D.G,
        (1 : ℂ) * ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂latticeHaarMeasure4D L D) =
      ((∫ U : LatticeGaugeConfig4D L D.G,
        Real.exp (-β * ymAction4D D U) ∂latticeHaarMeasure4D L D : ℝ) : ℂ) := by
    simp only [one_mul]
    exact integral_ofReal
  rw [hint, inv_mul_cancel₀ hne]

theorem groupPlaquetteHolonomy_gauge_covariant {L : ℕ} {G : Type*} [Group G]
    (g : Site4D L → G) (U : LatticeGaugeConfig4D L G) (x : Site4D L) (μ ν : Fin 4) :
    groupPlaquetteHolonomy (gaugeActConfig4D g U) x μ ν =
      g x * groupPlaquetteHolonomy U x μ ν * (g x)⁻¹ := by
  unfold groupPlaquetteHolonomy gaugeActConfig4D
  rw [shiftSite4D_comm x ν μ]
  group

private theorem wilsonPlaquetteAction_conj_rep (D : CompactGaugeGroupData) (h u : D.G) :
    wilsonPlaquetteAction (D.rep (h * u * h⁻¹)).1 = wilsonPlaquetteAction (D.rep u).1 := by
  unfold wilsonPlaquetteAction
  have htr : Matrix.trace (D.rep (h * u * h⁻¹)).1 = Matrix.trace (D.rep u).1 := by
    rw [map_mul, map_mul, map_inv]
    set V := (D.rep h).1
    set M := (D.rep u).1
    have hV_unit : V.conjTranspose * V = 1 := (Unitary.mem_iff.mp (D.rep h).2).1
    change Matrix.trace (V * M * V.conjTranspose) = Matrix.trace M
    rw [Matrix.trace_mul_cycle V M V.conjTranspose, hV_unit, Matrix.one_mul]
  have hre := congrArg Complex.re htr
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] at hre
  rw [hre]

private theorem wilsonPlaquetteAction_inv_rep (D : CompactGaugeGroupData) (u : D.G) :
    wilsonPlaquetteAction (D.rep u⁻¹).1 = wilsonPlaquetteAction (D.rep u).1 := by
  unfold wilsonPlaquetteAction
  have htr : (Matrix.trace (D.rep u⁻¹).1).re = (Matrix.trace (D.rep u).1).re := by
    rw [map_inv]
    change (Matrix.trace (D.rep u).1.conjTranspose).re = (Matrix.trace (D.rep u).1).re
    simp [Matrix.trace, Matrix.diag_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] at htr
  rw [htr]

/-- Exact local `G`-gauge invariance of `ymSiteActionDensity` for EVERY compact Lie group `D`. -/
theorem ymSiteActionDensity_gauge_invariant {L : ℕ} (D : CompactGaugeGroupData)
    (g : Site4D L → D.G) (x : Site4D L) (U : LatticeGaugeConfig4D L D.G) :
    ymSiteActionDensity D x (gaugeActConfig4D g U) = ymSiteActionDensity D x U := by
  unfold ymSiteActionDensity
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [groupPlaquetteHolonomy_gauge_covariant, wilsonPlaquetteAction_conj_rep]

/-- Exact local `G`-gauge invariance of the 4D Wilson action `ymAction4D`. -/
theorem ymAction4D_gauge_invariant {L : ℕ} [NeZero L] (D : CompactGaugeGroupData)
    (g : Site4D L → D.G) (U : LatticeGaugeConfig4D L D.G) :
    ymAction4D D (gaugeActConfig4D g U) = ymAction4D D U := by
  unfold ymAction4D
  refine Finset.sum_congr rfl fun x _ => ymSiteActionDensity_gauge_invariant D g x U

/-- Exact local `G`-gauge invariance of `smearedCurvatureObs`. -/
theorem smearedCurvatureObs_gauge_invariant (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (a β : ℝ) (f : SchwartzMap EuclidSpacetime4 ℂ) (g : Site4D L → D.G)
    (U : LatticeGaugeConfig4D L D.G) :
    smearedCurvatureObs L D a β f (gaugeActConfig4D g U) =
      smearedCurvatureObs L D a β f U := by
  unfold smearedCurvatureObs
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ymSiteActionDensity_gauge_invariant]

/-- Product Haar measure `latticeHaarMeasure4D` is invariant under EVERY local `G`-gauge transformation. -/
theorem latticeHaarMeasure4D_gauge_invariant (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (g : Site4D L → D.G) :
    MeasurePreserving (gaugeActConfig4D g)
      (latticeHaarMeasure4D L D) (latticeHaarMeasure4D L D) := by
  let f (e : Edge4D L) (u : D.G) : D.G := g e.1 * u * (g (shiftSite4D e.1 e.2))⁻¹
  have hf_cont (e : Edge4D L) : Continuous (f e) :=
    (continuous_mul_const _).comp (continuous_const_mul _)
  have hf_mp (e : Edge4D L) : MeasurePreserving (f e) (compactHaarProb D.G) (compactHaarProb D.G) := by
    have h1 := measurePreserving_mul_left (compactHaarProb D.G) (g e.1)
    have h2 := measurePreserving_mul_right (compactHaarProb D.G) (g (shiftSite4D e.1 e.2))⁻¹
    exact h2.comp h1
  have hmeas_all : Measurable (gaugeActConfig4D g) :=
    measurable_pi_iff.mpr fun e => (hf_cont e).measurable.comp (measurable_pi_apply e)
  refine ⟨hmeas_all, ?_⟩
  unfold latticeHaarMeasure4D
  have hpi := Measure.pi_map_pi (μ := fun _ : Edge4D L => compactHaarProb D.G) (f := f)
    (hμ := fun e => by rw [(hf_mp e).map_eq]; infer_instance)
    (fun e => (hf_cont e).measurable.aemeasurable)
  change Measure.map (fun (U : LatticeGaugeConfig4D L D.G) e => f e (U e)) _ = _
  rw [hpi]
  congr 1
  funext e
  exact (hf_mp e).map_eq

/-- Local `G`-gauge invariance of normalized 4D Yang–Mills expectations. -/
theorem ymExpectation4D_gauge_invariant (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (β : ℝ) (g : Site4D L → D.G) (F : LatticeGaugeConfig4D L D.G → ℂ) :
    ymExpectation4D L D β (fun U => F (gaugeActConfig4D g U)) =
      ymExpectation4D L D β F := by
  unfold ymExpectation4D
  congr 1
  let e_meas : LatticeGaugeConfig4D L D.G ≃ᵐ LatticeGaugeConfig4D L D.G :=
    { toFun := gaugeActConfig4D g
      invFun := gaugeActConfig4D (fun x => (g x)⁻¹)
      left_inv := fun U => by
        funext e; unfold gaugeActConfig4D; group
      right_inv := fun U => by
        funext e; unfold gaugeActConfig4D; group
      measurable_toFun := (latticeHaarMeasure4D_gauge_invariant L D g).measurable
      measurable_invFun :=
        (latticeHaarMeasure4D_gauge_invariant L D (fun x => (g x)⁻¹)).measurable }
  have hmp : MeasurePreserving e_meas (latticeHaarMeasure4D L D) (latticeHaarMeasure4D L D) :=
    latticeHaarMeasure4D_gauge_invariant L D g
  have hact : ∀ U : LatticeGaugeConfig4D L D.G,
      F (gaugeActConfig4D g U) * ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) =
      (fun V => F V * ((Real.exp (-β * ymAction4D D V) : ℝ) : ℂ)) (e_meas U) := by
    intro U
    dsimp only [e_meas, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [ymAction4D_gauge_invariant]
  exact (integral_congr_ae (ae_of_all _ hact)).trans
    (hmp.integral_comp' (fun V => F V * ((Real.exp (-β * ymAction4D D V) : ℝ) : ℂ)))

-- =====================================================================
-- 3.  Exact 4D Lattice Translation Invariance (`OS1_lat`)
-- =====================================================================

/-- 4D periodic torus site translation `x ↦ x + b`. -/
def translateSite4D {L : ℕ} (b : Site4D L) (x : Site4D L) : Site4D L :=
  fun μ => x μ + b μ

private theorem translateSite4D_neg_add {L : ℕ} (b x : Site4D L) :
    translateSite4D (-b) (translateSite4D b x) = x := by
  ext μ; simp [translateSite4D]

private theorem translateSite4D_add_neg {L : ℕ} (b x : Site4D L) :
    translateSite4D b (translateSite4D (-b) x) = x := by
  ext μ; simp [translateSite4D]

def translateEdgeEquiv {L : ℕ} (b : Site4D L) : Edge4D L ≃ Edge4D L where
  toFun e := (translateSite4D b e.1, e.2)
  invFun e := (translateSite4D (-b) e.1, e.2)
  left_inv e := Prod.ext (translateSite4D_neg_add b e.1) rfl
  right_inv e := Prod.ext (translateSite4D_add_neg b e.1) rfl

/-- Translated 4D gauge configuration `(T_b U)(x, μ) = U(x + b, μ)`. -/
def translateConfig4D {L : ℕ} {G : Type*} (b : Site4D L)
    (U : LatticeGaugeConfig4D L G) : LatticeGaugeConfig4D L G :=
  fun e => U (translateEdgeEquiv b e)

theorem shiftSite4D_translate {L : ℕ} (b x : Site4D L) (μ : Fin 4) :
    translateSite4D b (shiftSite4D x μ) = shiftSite4D (translateSite4D b x) μ := by
  ext ρ
  unfold translateSite4D shiftSite4D
  by_cases h : ρ = μ
  · subst h; simp [add_right_comm]
  · simp [h]

theorem ymSiteActionDensity_translate {L : ℕ} (D : CompactGaugeGroupData)
    (b x : Site4D L) (U : LatticeGaugeConfig4D L D.G) :
    ymSiteActionDensity D x (translateConfig4D b U) =
      ymSiteActionDensity D (translateSite4D b x) U := by
  unfold ymSiteActionDensity groupPlaquetteHolonomy translateConfig4D translateEdgeEquiv
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [Equiv.coe_fn_mk, shiftSite4D_translate]

theorem ymAction4D_translate {L : ℕ} [NeZero L] (D : CompactGaugeGroupData)
    (b : Site4D L) (U : LatticeGaugeConfig4D L D.G) :
    ymAction4D D (translateConfig4D b U) = ymAction4D D U := by
  unfold ymAction4D
  simp_rw [ymSiteActionDensity_translate]
  let eSite : Site4D L ≃ Site4D L :=
    { toFun := translateSite4D b
      invFun := translateSite4D (-b)
      left_inv := translateSite4D_neg_add b
      right_inv := translateSite4D_add_neg b }
  exact Equiv.sum_comp eSite (fun x => ymSiteActionDensity D x U)

theorem latticeHaarMeasure4D_translate (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (b : Site4D L) :
    MeasurePreserving (translateConfig4D b)
      (latticeHaarMeasure4D L D) (latticeHaarMeasure4D L D) := by
  have h := measurePreserving_piCongrLeft (fun _ : Edge4D L => compactHaarProb D.G)
    (translateEdgeEquiv b).symm
  have heq : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Edge4D L => D.G) (translateEdgeEquiv b).symm)) =
      (translateConfig4D b : LatticeGaugeConfig4D L D.G → LatticeGaugeConfig4D L D.G) := by
    funext U e
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, translateConfig4D]
  rw [heq] at h
  exact h

/-- **Exact 4D Lattice Translation Invariance (`OS1_lat`) of `ymExpectation4D`**:
for every 4D shift `b ∈ (ℤ / L ℤ)⁴`, `⟨F ∘ T_b⟩ = ⟨F⟩`. -/
theorem ymExpectation4D_translate (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (β : ℝ) (b : Site4D L) (F : LatticeGaugeConfig4D L D.G → ℂ) :
    ymExpectation4D L D β (fun U => F (translateConfig4D b U)) =
      ymExpectation4D L D β F := by
  unfold ymExpectation4D
  congr 1
  let e_meas : LatticeGaugeConfig4D L D.G ≃ᵐ LatticeGaugeConfig4D L D.G :=
    { toFun := translateConfig4D b
      invFun := translateConfig4D (-b)
      left_inv := fun U => by
        funext ⟨x, μ⟩
        change U (translateSite4D b (translateSite4D (-b) x), μ) = U (x, μ)
        rw [translateSite4D_add_neg]
      right_inv := fun U => by
        funext ⟨x, μ⟩
        change U (translateSite4D (-b) (translateSite4D b x), μ) = U (x, μ)
        rw [translateSite4D_neg_add]
      measurable_toFun := (latticeHaarMeasure4D_translate L D b).measurable
      measurable_invFun := (latticeHaarMeasure4D_translate L D (-b)).measurable }
  have hmp : MeasurePreserving e_meas (latticeHaarMeasure4D L D) (latticeHaarMeasure4D L D) :=
    latticeHaarMeasure4D_translate L D b
  have hact : ∀ U : LatticeGaugeConfig4D L D.G,
      F (translateConfig4D b U) * ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) =
      (fun V => F V * ((Real.exp (-β * ymAction4D D V) : ℝ) : ℂ)) (e_meas U) := by
    intro U
    dsimp only [e_meas, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [ymAction4D_translate]
  exact (integral_congr_ae (ae_of_all _ hact)).trans
    (hmp.integral_comp' (fun V => F V * ((Real.exp (-β * ymAction4D D V) : ℝ) : ℂ)))

/-- **Exact 4D Lattice Translation Invariance (`OS1_lat`) for ALL `n`-Point Functions**:
shifting every site weight `w_i : Site4D L → ℂ` simultaneously by `b ∈ (ℤ / L ℤ)⁴`
leaves every `n`-point curvature correlation invariant. -/
theorem ymLatticeSiteCorr_translate_invariant (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (β : ℝ) (n : ℕ) (b : Site4D L) (w : Fin n → Site4D L → ℂ) :
    ymExpectation4D L D β (fun U => ∏ i : Fin n,
        ∑ x : Site4D L, w i (translateSite4D b x) * ((β * ymSiteActionDensity D x U : ℝ) : ℂ)) =
    ymExpectation4D L D β (fun U => ∏ i : Fin n,
        ∑ x : Site4D L, w i x * ((β * ymSiteActionDensity D x U : ℝ) : ℂ)) := by
  let G (V : LatticeGaugeConfig4D L D.G) : ℂ :=
    ∏ i : Fin n, ∑ x : Site4D L, w i x * ((β * ymSiteActionDensity D x V : ℝ) : ℂ)
  have hrew : (fun U : LatticeGaugeConfig4D L D.G => ∏ i : Fin n,
        ∑ x : Site4D L, w i (translateSite4D b x) * ((β * ymSiteActionDensity D x U : ℝ) : ℂ)) =
      fun U => G (translateConfig4D (-b) U) := by
    funext U
    refine Finset.prod_congr rfl fun i _ => ?_
    let eSite : Site4D L ≃ Site4D L :=
      { toFun := translateSite4D b
        invFun := translateSite4D (-b)
        left_inv := translateSite4D_neg_add b
        right_inv := translateSite4D_add_neg b }
    rw [← Equiv.sum_comp eSite (fun y => w i y * ((β * ymSiteActionDensity D y (translateConfig4D (-b) U) : ℝ) : ℂ))]
    refine Finset.sum_congr rfl fun x _ => ?_
    change w i (translateSite4D b x) * ((β * ymSiteActionDensity D x U : ℝ) : ℂ) =
      w i (translateSite4D b x) * ((β * ymSiteActionDensity D (translateSite4D b x) (translateConfig4D (-b) U) : ℝ) : ℂ)
    rw [ymSiteActionDensity_translate, translateSite4D_neg_add]
  rw [hrew]
  exact ymExpectation4D_translate L D β (-b) G

-- =====================================================================
-- 4.  Exact 4D Osterwalder–Seiler Site-Reflection Positivity (`OS2_4D`)
-- =====================================================================

section SiteReflection4D

variable (M : ℕ) [NeZero M]

instance instNeZeroTwoMul : NeZero (2 * M) := ⟨by have := NeZero.ne M; omega⟩

private theorem zmod_val_neg_of_pos (t : ZMod (2 * M)) (ht : 0 < t.val) :
    (-t).val = 2 * M - t.val := by
  have hlt1 : t.val < 2 * M := ZMod.val_lt t
  have hlt2 : (-t).val < 2 * M := ZMod.val_lt (-t)
  have hadd : (t.val + (-t).val) % (2 * M) = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  have hpos2 : 0 < (-t).val := by
    by_contra h0
    have hz : (-t).val = 0 := by omega
    have hneg0 : -t = 0 := (ZMod.val_eq_zero _).mp hz
    have ht0 : t = 0 := neg_eq_zero.mp hneg0
    rw [ht0, ZMod.val_zero] at ht
    omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hadd
  have hk1 : k = 1 := by
    have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
    nlinarith
  have hsum : t.val + (-t).val = 2 * M := by nlinarith
  omega

private theorem zmod_val_add_one (t : ZMod (2 * M)) :
    (t + 1).val = if t.val + 1 < 2 * M then t.val + 1 else 0 := by
  have hlt : t.val < 2 * M := ZMod.val_lt t
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have h1 : (1 : ZMod (2 * M)).val = 1 := by
    have : Fact (1 < 2 * M) := ⟨by omega⟩
    exact ZMod.val_one (2 * M)
  rw [ZMod.val_add, h1]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have heq : t.val + 1 = 2 * M := by omega
    rw [heq, Nat.mod_self]

/-- Site reflection across the hyperplanes `{x₀ = 0}` and `{x₀ = M}` on `(ℤ / 2M ℤ)⁴`. -/
def siteRefl4D (x : Site4D (2 * M)) : Site4D (2 * M) :=
  Function.update x 0 (-(x 0))

omit [NeZero M] in
theorem siteRefl4D_involutive (x : Site4D (2 * M)) :
    siteRefl4D M (siteRefl4D M x) = x := by
  ext μ
  unfold siteRefl4D
  by_cases h : μ = 0
  · subst h; simp
  · simp [h]

/-- Edge reflection: reflects spatial edges at `x ↦ Θ(x)` and reflects timelike
edges `(x, 0)` (joining `x₀` to `x₀ + 1`) to `(Θ(x + 0̂), 0)` (joining `-(x₀ + 1)` to `-x₀`). -/
def edgeRefl4D (e : Edge4D (2 * M)) : Edge4D (2 * M) :=
  if e.2 = 0 then
    (Function.update e.1 0 (-(e.1 0 + 1)), 0)
  else
    (siteRefl4D M e.1, e.2)

omit [NeZero M] in
theorem edgeRefl4D_involutive (e : Edge4D (2 * M)) :
    edgeRefl4D M (edgeRefl4D M e) = e := by
  rcases e with ⟨x, μ⟩
  unfold edgeRefl4D
  by_cases h : μ = 0
  · subst h
    simp only [ite_true, Prod.mk.injEq, and_true]
    ext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp
    · simp [hρ]
  · simp only [h, ite_false, Prod.mk.injEq, and_true]
    exact siteRefl4D_involutive M x

/-- Edge classification: hyperplane edges (`E₀`), positive-half edges (`E₊`),
and reflected negative-half edges (`E₋`). -/
def isZeroEdge (e : Edge4D (2 * M)) : Prop :=
  e.2 ≠ 0 ∧ (e.1 0 = 0 ∨ e.1 0 = (M : ZMod (2 * M)))

def isPosEdge (e : Edge4D (2 * M)) : Prop :=
  if e.2 = 0 then (e.1 0).val < M else 0 < (e.1 0).val ∧ (e.1 0).val < M

def isNegEdge (e : Edge4D (2 * M)) : Prop :=
  if e.2 = 0 then M ≤ (e.1 0).val else M < (e.1 0).val

instance instDecidableIsZeroEdge (e : Edge4D (2 * M)) : Decidable (isZeroEdge M e) := by
  unfold isZeroEdge; infer_instance

instance instDecidableIsPosEdge (e : Edge4D (2 * M)) : Decidable (isPosEdge M e) := by
  unfold isPosEdge; infer_instance

instance instDecidableIsNegEdge (e : Edge4D (2 * M)) : Decidable (isNegEdge M e) := by
  unfold isNegEdge; infer_instance

private theorem zmod_val_M : ((M : ZMod (2 * M))).val = M := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem isPosEdge_iff_not_neg_of_not_zero (e : Edge4D (2 * M))
    (h0 : ¬ isZeroEdge M e) : isPosEdge M e ↔ ¬ isNegEdge M e := by
  rcases e with ⟨x, μ⟩
  unfold isZeroEdge at h0
  unfold isPosEdge isNegEdge
  by_cases hμ : μ = 0
  · simp [hμ]
  · simp only [hμ, ne_eq, not_false_eq_true, true_and, not_or, ite_false] at h0 ⊢
    have hlt := ZMod.val_lt (x 0)
    have hne0 : (x 0).val ≠ 0 := fun hv => h0.1 ((ZMod.val_eq_zero _).mp hv)
    have hneM : (x 0).val ≠ M := by
      intro hv
      apply h0.2
      apply ZMod.val_injective
      rw [hv, zmod_val_M]
    omega

theorem isPosEdge_disjoint_isZeroEdge (e : Edge4D (2 * M)) :
    isPosEdge M e → ¬ isZeroEdge M e := by
  rcases e with ⟨x, μ⟩
  unfold isPosEdge isZeroEdge
  by_cases hμ : μ = 0
  · simp [hμ]
  · simp only [hμ, ne_eq, not_false_eq_true, true_and, ite_false]
    rintro ⟨h1, h2⟩ (h0 | hM)
    · rw [h0, ZMod.val_zero] at h1; omega
    · rw [hM, zmod_val_M] at h2; omega

theorem isNegEdge_disjoint_isZeroEdge (e : Edge4D (2 * M)) :
    isNegEdge M e → ¬ isZeroEdge M e := by
  rcases e with ⟨x, μ⟩
  unfold isNegEdge isZeroEdge
  by_cases hμ : μ = 0
  · simp [hμ]
  · simp only [hμ, ne_eq, not_false_eq_true, true_and, ite_false]
    rintro h1 (h0 | hM)
    · rw [h0, ZMod.val_zero] at h1; omega
    · rw [hM, zmod_val_M] at h1; omega

theorem edgeRefl4D_pos_iff_neg (e : Edge4D (2 * M)) :
    isPosEdge M e ↔ isNegEdge M (edgeRefl4D M e) := by
  rcases e with ⟨x, μ⟩
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hlt := ZMod.val_lt (x 0)
  unfold isPosEdge isNegEdge edgeRefl4D
  by_cases hμ : μ = 0
  · subst hμ
    simp only [ite_true, Function.update_self]
    have hadd := zmod_val_add_one M (x 0)
    by_cases hlt1 : (x 0).val + 1 < 2 * M
    · simp only [hlt1, ite_true] at hadd
      have hpos1 : 0 < (x 0 + 1).val := by omega
      rw [zmod_val_neg_of_pos M (x 0 + 1) hpos1, hadd]
      omega
    · simp only [hlt1, ite_false] at hadd
      have hz : x 0 + 1 = 0 := (ZMod.val_eq_zero _).mp hadd
      rw [hz, neg_zero, ZMod.val_zero]
      omega
  · simp only [hμ, ite_false, siteRefl4D, Function.update_self]
    by_cases hx0 : (x 0).val = 0
    · have hz : x 0 = 0 := (ZMod.val_eq_zero _).mp hx0
      rw [hz, neg_zero, ZMod.val_zero]
      omega
    · have hpos : 0 < (x 0).val := by omega
      rw [zmod_val_neg_of_pos M (x 0) hpos]
      omega

omit [NeZero M] in
theorem edgeRefl4D_zero_fix (e : Edge4D (2 * M)) (he : isZeroEdge M e) :
    edgeRefl4D M e = e := by
  rcases e with ⟨x, μ⟩
  rcases he with ⟨hμ, hx0 | hxM⟩
  · dsimp only at hμ hx0
    unfold edgeRefl4D siteRefl4D
    simp only [hμ, ite_false, Prod.mk.injEq, and_true]
    ext ρ
    by_cases hρ : ρ = 0
    · subst hρ; simp [hx0]
    · simp [hρ]
  · dsimp only at hμ hxM
    unfold edgeRefl4D siteRefl4D
    simp only [hμ, ite_false, Prod.mk.injEq, and_true]
    ext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      have hnegM : -((M : ZMod (2 * M))) = (M : ZMod (2 * M)) := by
        rw [neg_eq_iff_add_eq_zero]
        have h : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = ((2 * M : ℕ) : ZMod (2 * M)) := by
          push_cast; ring
        rw [h, ZMod.natCast_self]
      simp [hxM, hnegM]
    · simp [hρ]

/-- Full 4D gauge-configuration site reflection `Θ(U)`:
spatial links move by `edgeRefl4D`, timelike links move by `edgeRefl4D` and invert. -/
def thetaConfig4D {G : Type*} [Inv G] (U : LatticeGaugeConfig4D (2 * M) G) :
    LatticeGaugeConfig4D (2 * M) G :=
  fun e => if e.2 = 0 then (U (edgeRefl4D M e))⁻¹ else U (edgeRefl4D M e)

omit [NeZero M] in
theorem thetaConfig4D_involutive {G : Type*} [InvolutiveInv G]
    (U : LatticeGaugeConfig4D (2 * M) G) :
    thetaConfig4D M (thetaConfig4D M U) = U := by
  funext ⟨x, μ⟩
  unfold thetaConfig4D
  by_cases h : μ = 0
  · subst h
    have hdir : (edgeRefl4D M (x, 0)).2 = 0 := by simp [edgeRefl4D]
    simp [hdir, edgeRefl4D_involutive]
  · have hdir : (edgeRefl4D M (x, μ)).2 ≠ 0 := by simp [edgeRefl4D, h]
    simp [h, hdir, edgeRefl4D_involutive]

omit [NeZero M] in
private theorem plaquette_theta_spatial (D : CompactGaugeGroupData)
    (U : LatticeGaugeConfig4D (2 * M) D.G) (x : Site4D (2 * M)) {μ ν : Fin 4}
    (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    groupPlaquetteHolonomy (thetaConfig4D M U) x μ ν =
      groupPlaquetteHolonomy U (siteRefl4D M x) μ ν := by
  have hshift (ρ : Fin 4) (hρ : ρ ≠ 0) :
      siteRefl4D M (shiftSite4D x ρ) = shiftSite4D (siteRefl4D M x) ρ := by
    ext α
    unfold siteRefl4D shiftSite4D
    by_cases hα0 : α = 0
    · subst hα0; simp [hρ.symm]
    · by_cases hαρ : α = ρ
      · subst hαρ; simp [hα0]
      · simp [hα0, hαρ]
  unfold groupPlaquetteHolonomy thetaConfig4D edgeRefl4D
  simp only [hμ, hν, ite_false, hshift μ hμ, hshift ν hν]

omit [NeZero M] in
private theorem plaquette_theta_timelike_action (D : CompactGaugeGroupData)
    (U : LatticeGaugeConfig4D (2 * M) D.G) (x : Site4D (2 * M)) {ν : Fin 4} (hν : ν ≠ 0) :
    let x' := Function.update x 0 (-(x 0 + 1))
    wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy (thetaConfig4D M U) x 0 ν)).1 =
      wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x' 0 ν)).1 := by
  intro x'
  have h1 : siteRefl4D M (shiftSite4D x 0) = x' := by
    ext α
    unfold siteRefl4D shiftSite4D x'
    by_cases hα : α = 0
    · subst hα; simp
    · simp [hα]
  have h2 : siteRefl4D M x = shiftSite4D x' 0 := by
    ext α
    unfold siteRefl4D shiftSite4D x'
    by_cases hα : α = 0
    · subst hα; simp
    · simp [hα]
  have h3 : Function.update (shiftSite4D x ν) 0 (-((shiftSite4D x ν) 0 + 1)) =
      shiftSite4D x' ν := by
    ext α
    unfold shiftSite4D x'
    by_cases hα0 : α = 0
    · subst hα0; simp [hν.symm]
    · by_cases hαν : α = ν
      · subst hαν; simp [hα0]
      · simp [hα0, hαν]
  have hhol : groupPlaquetteHolonomy (thetaConfig4D M U) x 0 ν =
      (U (x', 0))⁻¹ * (groupPlaquetteHolonomy U x' 0 ν)⁻¹ * ((U (x', 0))⁻¹)⁻¹ := by
    unfold groupPlaquetteHolonomy thetaConfig4D edgeRefl4D
    simp only [ite_true, hν, ite_false, h1, h2, h3]
    change (U (x', 0))⁻¹ * U (x', ν) * ((U (shiftSite4D x' ν, 0))⁻¹)⁻¹ * (U (shiftSite4D x' 0, ν))⁻¹ =
      (U (x', 0))⁻¹ * (U (x', 0) * U (shiftSite4D x' 0, ν) * (U (shiftSite4D x' ν, 0))⁻¹ * (U (x', ν))⁻¹)⁻¹ *
        ((U (x', 0))⁻¹)⁻¹
    group
  rw [hhol, wilsonPlaquetteAction_conj_rep, wilsonPlaquetteAction_inv_rep]

omit [NeZero M] in
private theorem plaquette_swap_action (D : CompactGaugeGroupData)
    (U : LatticeGaugeConfig4D (2 * M) D.G) (x : Site4D (2 * M)) (μ ν : Fin 4) :
    wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1 =
      wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x ν μ)).1 := by
  have hinv : groupPlaquetteHolonomy U x μ ν = (groupPlaquetteHolonomy U x ν μ)⁻¹ := by
    unfold groupPlaquetteHolonomy
    group
  rw [hinv, wilsonPlaquetteAction_inv_rep]

-- =====================================================================
-- 5.  Exact Half-Space Decomposition of `LatticeGaugeConfig4D (2 * M) G`
-- =====================================================================

abbrev ZeroEdge (M : ℕ) := { e : Edge4D (2 * M) // isZeroEdge M e }
abbrev PosEdge (M : ℕ) := { e : Edge4D (2 * M) // isPosEdge M e }
abbrev NegEdge (M : ℕ) := { e : Edge4D (2 * M) // isNegEdge M e }

/-- Bijection between positive-half edges and negative-half edges given by `edgeRefl4D`. -/
def posNegEquiv : PosEdge M ≃ NegEdge M where
  toFun e := ⟨edgeRefl4D M e.1, (edgeRefl4D_pos_iff_neg M e.1).mp e.2⟩
  invFun e := ⟨edgeRefl4D M e.1, by
    rw [edgeRefl4D_pos_iff_neg, edgeRefl4D_involutive]
    exact e.2⟩
  left_inv e := Subtype.ext (edgeRefl4D_involutive M e.1)
  right_inv e := Subtype.ext (edgeRefl4D_involutive M e.1)

/-- Reassemble a full 4D gauge configuration from `(u₊, u₋', u₀)` where `u₋'` is
the already-reflected negative-half configuration on `PosEdge M`. -/
def joinConfig {G : Type*} [Inv G]
    (uPos uNegRefl : PosEdge M → G) (uZero : ZeroEdge M → G) :
    LatticeGaugeConfig4D (2 * M) G :=
  fun e =>
    if h0 : isZeroEdge M e then
      uZero ⟨e, h0⟩
    else if hp : isPosEdge M e then
      uPos ⟨e, hp⟩
    else
      let ePos : PosEdge M := (posNegEquiv M).symm ⟨e,
        by
          have h := (isPosEdge_iff_not_neg_of_not_zero M e h0).not.mp hp
          exact not_not.mp h⟩
      if e.2 = 0 then (uNegRefl ePos)⁻¹ else uNegRefl ePos

theorem thetaConfig4D_joinConfig {G : Type*} [InvolutiveInv G]
    (uPos uNegRefl : PosEdge M → G) (uZero : ZeroEdge M → G) :
    thetaConfig4D M (joinConfig M uPos uNegRefl uZero) =
      joinConfig M uNegRefl uPos uZero := by
  funext e
  unfold thetaConfig4D joinConfig
  by_cases h0 : isZeroEdge M e
  · have hfix := edgeRefl4D_zero_fix M e h0
    have hμ : e.2 ≠ 0 := h0.1
    simp [h0, hfix, hμ]
  · by_cases hp : isPosEdge M e
    · have hne0 : ¬ isZeroEdge M (edgeRefl4D M e) :=
        isNegEdge_disjoint_isZeroEdge M _ ((edgeRefl4D_pos_iff_neg M e).mp hp)
      have hnp : ¬ isPosEdge M (edgeRefl4D M e) := by
        rw [isPosEdge_iff_not_neg_of_not_zero M _ hne0, not_not]
        exact (edgeRefl4D_pos_iff_neg M e).mp hp
      have hsub : (posNegEquiv M).symm ⟨edgeRefl4D M e, (edgeRefl4D_pos_iff_neg M e).mp hp⟩ = ⟨e, hp⟩ := by
        apply Subtype.ext
        exact edgeRefl4D_involutive M e
      by_cases hμ : e.2 = 0
      · have hμ' : (edgeRefl4D M e).2 = 0 := by simp [edgeRefl4D, hμ]
        simp only [h0, hp, hne0, hnp, hμ, hμ', dite_false, dite_true, ite_true, hsub, inv_inv]
      · have hμ' : (edgeRefl4D M e).2 ≠ 0 := by simp [edgeRefl4D, hμ]
        simp only [h0, hp, hne0, hnp, hμ, hμ', dite_false, dite_true, ite_false, hsub]
    · have hn : isNegEdge M e := not_not.mp ((isPosEdge_iff_not_neg_of_not_zero M e h0).not.mp hp)
      have hp' : isPosEdge M (edgeRefl4D M e) := by
        rw [edgeRefl4D_pos_iff_neg, edgeRefl4D_involutive]; exact hn
      have hne0 : ¬ isZeroEdge M (edgeRefl4D M e) := isPosEdge_disjoint_isZeroEdge M _ hp'
      have hsub : (posNegEquiv M).symm ⟨e, hn⟩ = ⟨edgeRefl4D M e, hp'⟩ := rfl
      by_cases hμ : e.2 = 0
      · simp only [h0, hp, hne0, hp', hμ, dite_false, dite_true, ite_true, hsub]
      · simp only [h0, hp, hne0, hp', hμ, dite_false, dite_true, ite_false, hsub]

/-- Split a 4D gauge configuration into `(u₊, u₋', u₀)`. -/
def splitConfig {G : Type*} [Inv G] (U : LatticeGaugeConfig4D (2 * M) G) :
    ((PosEdge M → G) × (PosEdge M → G)) × (ZeroEdge M → G) :=
  ((fun e => U e.1,
    fun e => if e.1.2 = 0 then (U (edgeRefl4D M e.1))⁻¹ else U (edgeRefl4D M e.1)),
   fun e => U e.1)

theorem joinConfig_splitConfig {G : Type*} [InvolutiveInv G]
    (U : LatticeGaugeConfig4D (2 * M) G) :
    joinConfig M (splitConfig M U).1.1 (splitConfig M U).1.2 (splitConfig M U).2 = U := by
  funext e
  unfold joinConfig splitConfig
  by_cases h0 : isZeroEdge M e
  · simp [h0]
  · by_cases hp : isPosEdge M e
    · simp [h0, hp]
    · by_cases hμ : e.2 = 0
      · have hμ' : (edgeRefl4D M e).2 = 0 := by simp [edgeRefl4D, hμ]
        simp only [h0, hp, hμ, dite_false, ite_true]
        change ((if (edgeRefl4D M e).2 = 0 then (U (edgeRefl4D M (edgeRefl4D M e)))⁻¹
          else U (edgeRefl4D M (edgeRefl4D M e))))⁻¹ = U e
        simp [hμ', edgeRefl4D_involutive]
      · have hμ' : (edgeRefl4D M e).2 ≠ 0 := by simp [edgeRefl4D, hμ]
        simp only [h0, hp, hμ, dite_false, ite_false]
        change (if (edgeRefl4D M e).2 = 0 then (U (edgeRefl4D M (edgeRefl4D M e)))⁻¹
          else U (edgeRefl4D M (edgeRefl4D M e))) = U e
        simp [hμ', edgeRefl4D_involutive]

theorem splitConfig_joinConfig {G : Type*} [InvolutiveInv G]
    (uPos uNegRefl : PosEdge M → G) (uZero : ZeroEdge M → G) :
    splitConfig M (joinConfig M uPos uNegRefl uZero) = ((uPos, uNegRefl), uZero) := by
  apply Prod.ext
  · apply Prod.ext
    · funext e
      unfold splitConfig joinConfig
      have h0 := isPosEdge_disjoint_isZeroEdge M e.1 e.2
      simp [h0, e.2]
    · funext e
      unfold splitConfig joinConfig
      have hn : isNegEdge M (edgeRefl4D M e.1) := (edgeRefl4D_pos_iff_neg M e.1).mp e.2
      have h0 : ¬ isZeroEdge M (edgeRefl4D M e.1) := isNegEdge_disjoint_isZeroEdge M _ hn
      have hnp : ¬ isPosEdge M (edgeRefl4D M e.1) := by
        rw [isPosEdge_iff_not_neg_of_not_zero M _ h0, not_not]; exact hn
      have hsub : (posNegEquiv M).symm ⟨edgeRefl4D M e.1, hn⟩ = e := by
        apply Subtype.ext; exact edgeRefl4D_involutive M e.1
      by_cases hμ : e.1.2 = 0
      · have hμ' : (edgeRefl4D M e.1).2 = 0 := by simp [edgeRefl4D, hμ]
        simp only [h0, hnp, hμ, hμ', dite_false, ite_true, hsub, inv_inv]
      · have hμ' : (edgeRefl4D M e.1).2 ≠ 0 := by simp [edgeRefl4D, hμ]
        simp only [h0, hnp, hμ, hμ', dite_false, ite_false, hsub]
  · funext e
    unfold splitConfig joinConfig
    simp [e.2]

/-- Product Haar measures on `PosEdge M → G` and `ZeroEdge M → G`. -/
noncomputable def posHaarMeasure4D (D : CompactGaugeGroupData) :
    Measure (PosEdge M → D.G) :=
  Measure.pi fun _ : PosEdge M => compactHaarProb D.G

noncomputable def zeroHaarMeasure4D (D : CompactGaugeGroupData) :
    Measure (ZeroEdge M → D.G) :=
  Measure.pi fun _ : ZeroEdge M => compactHaarProb D.G

instance instProbPosHaar (D : CompactGaugeGroupData) :
    IsProbabilityMeasure (posHaarMeasure4D M D) := by
  unfold posHaarMeasure4D; infer_instance

instance instProbZeroHaar (D : CompactGaugeGroupData) :
    IsProbabilityMeasure (zeroHaarMeasure4D M D) := by
  unfold zeroHaarMeasure4D; infer_instance

/-- `splitConfig` is an exact measure-preserving measurable equivalence from
`latticeHaarMeasure4D (2 * M) D` onto `(μ₊ × μ₊) × μ₀`. -/
noncomputable def splitConfigMeasEquiv (D : CompactGaugeGroupData) :
    LatticeGaugeConfig4D (2 * M) D.G ≃ᵐ
      ((PosEdge M → D.G) × (PosEdge M → D.G)) × (ZeroEdge M → D.G) where
  toFun := splitConfig M
  invFun p := joinConfig M p.1.1 p.1.2 p.2
  left_inv := joinConfig_splitConfig M
  right_inv p := splitConfig_joinConfig M p.1.1 p.1.2 p.2
  measurable_toFun := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) ?_
    · exact measurable_pi_iff.mpr fun e => measurable_pi_apply e.1
    · refine measurable_pi_iff.mpr fun e => ?_
      by_cases hμ : e.1.2 = 0
      · simp only [hμ, ite_true]
        exact continuous_inv.measurable.comp (measurable_pi_apply (edgeRefl4D M e.1))
      · simp only [hμ, ite_false]
        exact measurable_pi_apply (edgeRefl4D M e.1)
    · exact measurable_pi_iff.mpr fun e => measurable_pi_apply e.1
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun e => ?_
    change Measurable (fun p : ((PosEdge M → D.G) × (PosEdge M → D.G)) × (ZeroEdge M → D.G) =>
      joinConfig M p.1.1 p.1.2 p.2 e)
    unfold joinConfig
    by_cases h0 : isZeroEdge M e
    · simp only [h0, dite_true]
      exact (measurable_pi_apply (⟨e, h0⟩ : ZeroEdge M)).comp measurable_snd
    · by_cases hp : isPosEdge M e
      · simp only [h0, hp, dite_false, dite_true]
        exact (measurable_pi_apply (⟨e, hp⟩ : PosEdge M)).comp (measurable_fst.comp measurable_fst)
      · simp only [h0, hp, dite_false]
        by_cases hμ : e.2 = 0
        · simp only [hμ, ite_true]
          exact continuous_inv.measurable.comp
            ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst))
        · simp only [hμ, ite_false]
          exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)

theorem splitConfig_measurePreserving (D : CompactGaugeGroupData) :
    MeasurePreserving (splitConfigMeasEquiv M D)
      (latticeHaarMeasure4D (2 * M) D)
      (((posHaarMeasure4D M D).prod (posHaarMeasure4D M D)).prod (zeroHaarMeasure4D M D)) := by
  let μ0 := zeroHaarMeasure4D M D
  let μp := posHaarMeasure4D M D
  let μnz : Measure ({ e : Edge4D (2 * M) // ¬ isZeroEdge M e } → D.G) :=
    Measure.pi fun _ => compactHaarProb D.G
  let μn : Measure (NegEdge M → D.G) := Measure.pi fun _ => compactHaarProb D.G
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge4D (2 * M) => D.G) (isZeroEdge M)
  have h1 : MeasurePreserving e1 (latticeHaarMeasure4D (2 * M) D) (μ0.prod μnz) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => compactHaarProb D.G) (isZeroEdge M)
  let pPosSub (e : { e : Edge4D (2 * M) // ¬ isZeroEdge M e }) : Prop := isPosEdge M e.1
  let e2a := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : { e : Edge4D (2 * M) // ¬ isZeroEdge M e } => D.G) pPosSub
  have h2a := measurePreserving_piEquivPiSubtypeProd
    (fun _ : { e : Edge4D (2 * M) // ¬ isZeroEdge M e } => compactHaarProb D.G) pPosSub
  let eqPos : { e : { e : Edge4D (2 * M) // ¬ isZeroEdge M e } // pPosSub e } ≃ PosEdge M :=
    { toFun := fun e => ⟨e.1.1, e.2⟩
      invFun := fun e => ⟨⟨e.1, isPosEdge_disjoint_isZeroEdge M e.1 e.2⟩, e.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eqNeg : { e : { e : Edge4D (2 * M) // ¬ isZeroEdge M e } // ¬ pPosSub e } ≃ NegEdge M :=
    { toFun := fun e => ⟨e.1.1, not_not.mp ((isPosEdge_iff_not_neg_of_not_zero M e.1.1 e.1.2).not.mp e.2)⟩
      invFun := fun e => ⟨⟨e.1, isNegEdge_disjoint_isZeroEdge M e.1 e.2⟩,
        fun hp => ((isPosEdge_iff_not_neg_of_not_zero M e.1 (isNegEdge_disjoint_isZeroEdge M e.1 e.2)).mp hp) e.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e2b := MeasurableEquiv.piCongrLeft (fun _ : PosEdge M => D.G) eqPos
  let e2c := MeasurableEquiv.piCongrLeft (fun _ : NegEdge M => D.G) eqNeg
  have h2b : MeasurePreserving e2b (Measure.pi fun _ => compactHaarProb D.G) μp :=
    measurePreserving_piCongrLeft (fun _ => compactHaarProb D.G) eqPos
  have h2c : MeasurePreserving e2c (Measure.pi fun _ => compactHaarProb D.G) μn :=
    measurePreserving_piCongrLeft (fun _ => compactHaarProb D.G) eqNeg
  let reflInv (e : PosEdge M) (g : D.G) : D.G := if e.1.2 = 0 then g⁻¹ else g
  have hreflInv_mp (e : PosEdge M) :
      MeasurePreserving (reflInv e) (compactHaarProb D.G) (compactHaarProb D.G) := by
    by_cases hμ : e.1.2 = 0
    · have : reflInv e = Inv.inv := by funext g; simp [reflInv, hμ]
      rw [this]
      exact Measure.measurePreserving_inv (compactHaarProb D.G)
    · have : reflInv e = id := by funext g; simp [reflInv, hμ]
      rw [this]
      exact MeasurePreserving.id _
  let e3a := MeasurableEquiv.piCongrLeft (fun _ : PosEdge M => D.G) (posNegEquiv M).symm
  have h3a : MeasurePreserving e3a μn μp :=
    measurePreserving_piCongrLeft (fun _ => compactHaarProb D.G) (posNegEquiv M).symm
  have h3b : MeasurePreserving (fun (u : PosEdge M → D.G) (e : PosEdge M) => reflInv e (u e)) μp μp := by
    refine ⟨measurable_pi_iff.mpr fun e => (hreflInv_mp e).measurable.comp (measurable_pi_apply e), ?_⟩
    unfold μp posHaarMeasure4D
    have hpi := Measure.pi_map_pi (μ := fun _ : PosEdge M => compactHaarProb D.G) (f := reflInv)
      (hμ := fun e => by rw [(hreflInv_mp e).map_eq]; infer_instance)
      (fun e => (hreflInv_mp e).measurable.aemeasurable)
    rw [hpi]
    congr 1
    funext e
    exact (hreflInv_mp e).map_eq
  have h3 : MeasurePreserving (fun (u : NegEdge M → D.G) (e : PosEdge M) =>
      reflInv e (e3a u e)) μn μp := h3b.comp h3a
  have hstep2 : MeasurePreserving (fun u => (e2b (e2a u).1, fun e => reflInv e (e3a (e2c (e2a u).2) e)))
      μnz (μp.prod μp) :=
    (h2b.prod (h3.comp h2c)).comp h2a
  have hswap : MeasurePreserving Prod.swap (μ0.prod (μp.prod μp)) ((μp.prod μp).prod μ0) :=
    Measure.measurePreserving_swap
  have hcomb := (hswap.comp ((MeasurePreserving.id μ0).prod hstep2)).comp h1
  have heq : (⇑(splitConfigMeasEquiv M D)) =
      (Prod.swap ∘ (Prod.map id (fun u => (e2b (e2a u).1, fun e => reflInv e (e3a (e2c (e2a u).2) e)))) ∘ e1) := by
    funext U
    apply Prod.ext
    · apply Prod.ext
      · funext e; rfl
      · funext e
        change (if e.1.2 = 0 then (U (edgeRefl4D M e.1))⁻¹ else U (edgeRefl4D M e.1)) =
          reflInv e (e3a (e2c (e2a (e1 U).2).2) e)
        have hval : e3a (e2c (e2a (e1 U).2).2) e = U (edgeRefl4D M e.1) := by
          simp [e3a, e2c, e2a, e1, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
            MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
            posNegEquiv, eqNeg]
        rw [hval]
    · funext e; rfl
  rw [heq]
  exact hcomb

-- =====================================================================
-- 6.  Exact Action Splitting: `S_W(U) = S_+(u₊, u₀) + S_+(u₋', u₀) + S_0(u₀)`
-- =====================================================================

/-- Hyperplane spatial plaquette action `S₀(u₀)` on `{x₀ = 0, M}`. -/
noncomputable def ymActionZero (D : CompactGaugeGroupData) (uZero : ZeroEdge M → D.G) : ℝ :=
  ∑ x : Site4D (2 * M),
    if x 0 = 0 ∨ x 0 = (M : ZMod (2 * M)) then
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ ≠ 0 ∧ ν ≠ 0 then
          wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy
            (joinConfig M (fun _ => 1) (fun _ => 1) uZero) x μ ν)).1
        else 0
    else 0

/-- Positive-half plaquette action `S₊(u₊, u₀)` (all plaquettes inside `{0, ..., M}` not in `S₀`). -/
noncomputable def ymActionPlus (D : CompactGaugeGroupData)
    (uPos : PosEdge M → D.G) (uZero : ZeroEdge M → D.G) : ℝ :=
  ∑ x : Site4D (2 * M),
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      if (μ ≠ 0 ∧ ν ≠ 0 ∧ 0 < (x 0).val ∧ (x 0).val < M) ∨
         ((μ = 0 ∧ ν ≠ 0 ∨ μ ≠ 0 ∧ ν = 0) ∧ (x 0).val < M) then
        wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy
          (joinConfig M uPos (fun _ => 1) uZero) x μ ν)).1
      else 0

private theorem joinConfig_eq_on_pos_or_zero {G : Type*} [Inv G]
    (uPos uNeg₁ uNeg₂ : PosEdge M → G) (uZero : ZeroEdge M → G)
    (e : Edge4D (2 * M)) (he : isZeroEdge M e ∨ isPosEdge M e) :
    joinConfig M uPos uNeg₁ uZero e = joinConfig M uPos uNeg₂ uZero e := by
  unfold joinConfig
  rcases he with h0 | hp
  · simp [h0]
  · have h0 := isPosEdge_disjoint_isZeroEdge M e hp
    simp [h0, hp]

private theorem plaquette_pos_indep_neg (D : CompactGaugeGroupData)
    (uPos uNeg₁ uNeg₂ : PosEdge M → D.G) (uZero : ZeroEdge M → D.G)
    (x : Site4D (2 * M)) (μ ν : Fin 4)
    (hcond : (μ ≠ 0 ∧ ν ≠ 0 ∧ 0 < (x 0).val ∧ (x 0).val < M) ∨
             ((μ = 0 ∧ ν ≠ 0 ∨ μ ≠ 0 ∧ ν = 0) ∧ (x 0).val < M)) :
    groupPlaquetteHolonomy (joinConfig M uPos uNeg₁ uZero) x μ ν =
      groupPlaquetteHolonomy (joinConfig M uPos uNeg₂ uZero) x μ ν := by
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hedge_ok : ∀ e : Edge4D (2 * M),
      (e.2 = 0 ∧ (e.1 0).val < M) ∨ (e.2 ≠ 0 ∧ (e.1 0).val ≤ M) →
      isZeroEdge M e ∨ isPosEdge M e := by
    rintro ⟨y, ρ⟩ (⟨hρ, hy⟩ | ⟨hρ, hy⟩)
    · dsimp only at hρ hy
      right; unfold isPosEdge; simp [hρ, hy]
    · dsimp only at hρ hy
      by_cases hy0 : (y 0).val = 0
      · left; exact ⟨hρ, Or.inl ((ZMod.val_eq_zero _).mp hy0)⟩
      · by_cases hyM : (y 0).val = M
        · left; refine ⟨hρ, Or.inr ?_⟩
          apply ZMod.val_injective; rw [hyM, zmod_val_M]
        · right; unfold isPosEdge; simp only [hρ, ite_false]; exact ⟨by omega, by omega⟩
  unfold groupPlaquetteHolonomy
  rcases hcond with ⟨hμ, hν, hx0, hxM⟩ | ⟨(⟨rfl, hν⟩ | ⟨hμ, rfl⟩), hxM⟩
  · have h1 : isZeroEdge M (x, μ) ∨ isPosEdge M (x, μ) := hedge_ok _ (Or.inr ⟨hμ, hxM.le⟩)
    have h2 : isZeroEdge M (shiftSite4D x μ, ν) ∨ isPosEdge M (shiftSite4D x μ, ν) :=
      hedge_ok _ (Or.inr ⟨hν, by simp [shiftSite4D, hμ.symm]; omega⟩)
    have h3 : isZeroEdge M (shiftSite4D x ν, μ) ∨ isPosEdge M (shiftSite4D x ν, μ) :=
      hedge_ok _ (Or.inr ⟨hμ, by simp [shiftSite4D, hν.symm]; omega⟩)
    have h4 : isZeroEdge M (x, ν) ∨ isPosEdge M (x, ν) := hedge_ok _ (Or.inr ⟨hν, hxM.le⟩)
    rw [joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h1,
      joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h2,
      joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h3,
      joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h4]
  · have hadd : (x 0 + 1).val ≤ M := by
      rw [zmod_val_add_one]
      split_ifs <;> omega
    have h1 : isZeroEdge M (x, 0) ∨ isPosEdge M (x, 0) := hedge_ok _ (Or.inl ⟨rfl, hxM⟩)
    have h2 : isZeroEdge M (shiftSite4D x 0, ν) ∨ isPosEdge M (shiftSite4D x 0, ν) :=
      hedge_ok _ (Or.inr ⟨hν, by simpa [shiftSite4D] using hadd⟩)
    have h3 : isZeroEdge M (shiftSite4D x ν, 0) ∨ isPosEdge M (shiftSite4D x ν, 0) :=
      hedge_ok _ (Or.inl ⟨rfl, by simpa [shiftSite4D, hν.symm] using hxM⟩)
    have h4 : isZeroEdge M (x, ν) ∨ isPosEdge M (x, ν) := hedge_ok _ (Or.inr ⟨hν, hxM.le⟩)
    rw [joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h1,
      joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h2,
      joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h3,
      joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h4]
  · have hadd : (x 0 + 1).val ≤ M := by
      rw [zmod_val_add_one]
      split_ifs <;> omega
    have h1 : isZeroEdge M (x, μ) ∨ isPosEdge M (x, μ) := hedge_ok _ (Or.inr ⟨hμ, hxM.le⟩)
    have h2 : isZeroEdge M (shiftSite4D x μ, 0) ∨ isPosEdge M (shiftSite4D x μ, 0) :=
      hedge_ok _ (Or.inl ⟨rfl, by simpa [shiftSite4D, hμ.symm] using hxM⟩)
    have h3 : isZeroEdge M (shiftSite4D x 0, μ) ∨ isPosEdge M (shiftSite4D x 0, μ) :=
      hedge_ok _ (Or.inr ⟨hμ, by simpa [shiftSite4D] using hadd⟩)
    have h4 : isZeroEdge M (x, 0) ∨ isPosEdge M (x, 0) := hedge_ok _ (Or.inl ⟨rfl, hxM⟩)
    rw [joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h1,
      joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h2,
      joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h3,
      joinConfig_eq_on_pos_or_zero M uPos uNeg₁ uNeg₂ uZero _ h4]

private theorem plaquette_zero_indep_halves (D : CompactGaugeGroupData)
    (uPos₁ uNeg₁ uPos₂ uNeg₂ : PosEdge M → D.G) (uZero : ZeroEdge M → D.G)
    (x : Site4D (2 * M)) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hx : x 0 = 0 ∨ x 0 = (M : ZMod (2 * M))) :
    groupPlaquetteHolonomy (joinConfig M uPos₁ uNeg₁ uZero) x μ ν =
      groupPlaquetteHolonomy (joinConfig M uPos₂ uNeg₂ uZero) x μ ν := by
  have h0 (e : Edge4D (2 * M)) (he : isZeroEdge M e) :
      joinConfig M uPos₁ uNeg₁ uZero e = joinConfig M uPos₂ uNeg₂ uZero e := by
    unfold joinConfig; simp [he]
  unfold groupPlaquetteHolonomy
  rw [h0 (x, μ) ⟨hμ, hx⟩,
    h0 (shiftSite4D x μ, ν) ⟨hν, by simpa [shiftSite4D, hμ.symm] using hx⟩,
    h0 (shiftSite4D x ν, μ) ⟨hμ, by simpa [shiftSite4D, hν.symm] using hx⟩,
    h0 (x, ν) ⟨hν, hx⟩]

/-- **Exact 4D Wilson Action Reflection Decomposition**:
`S_W(joinConfig u₊ u₋' u₀) = S_+(u₊, u₀) + S_+(u₋', u₀) + S_0(u₀)`. -/
theorem ymAction4D_split (D : CompactGaugeGroupData)
    (uPos uNegRefl : PosEdge M → D.G) (uZero : ZeroEdge M → D.G) :
    ymAction4D D (joinConfig M uPos uNegRefl uZero) =
      ymActionPlus M D uPos uZero +
      ymActionPlus M D uNegRefl uZero +
      ymActionZero M D uZero := by
  let U := joinConfig M uPos uNegRefl uZero
  let Uθ := joinConfig M uNegRefl uPos uZero
  have hθ : thetaConfig4D M U = Uθ := thetaConfig4D_joinConfig M uPos uNegRefl uZero
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  let term (V : LatticeGaugeConfig4D (2 * M) D.G) (x : Site4D (2 * M)) (μ ν : Fin 4) : ℝ :=
    wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy V x μ ν)).1
  have hdiag (V : LatticeGaugeConfig4D (2 * M) D.G) (x : Site4D (2 * M)) (μ : Fin 4) :
      term V x μ μ = 0 := by
    unfold term groupPlaquetteHolonomy
    have h1 : V (x, μ) * V (shiftSite4D x μ, μ) * (V (shiftSite4D x μ, μ))⁻¹ * (V (x, μ))⁻¹ = 1 := by group
    rw [h1, map_one]
    exact wilsonPlaquetteAction_one
  have hspat_neg (μ ν : Fin 4) (hμ : μ ≠ 0) (hν : ν ≠ 0) :
      (∑ x : Site4D (2 * M), if M < (x 0).val then term U x μ ν else 0) =
      ∑ x : Site4D (2 * M), if 0 < (x 0).val ∧ (x 0).val < M then term Uθ x μ ν else 0 := by
    let eRefl : Site4D (2 * M) ≃ Site4D (2 * M) :=
      { toFun := siteRefl4D M
        invFun := siteRefl4D M
        left_inv := siteRefl4D_involutive M
        right_inv := siteRefl4D_involutive M }
    rw [← Equiv.sum_comp eRefl]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hlt := ZMod.val_lt (x 0)
    have hcond : M < (siteRefl4D M x 0).val ↔ 0 < (x 0).val ∧ (x 0).val < M := by
      unfold siteRefl4D
      simp only [Function.update_self]
      by_cases hx0 : (x 0).val = 0
      · have hz : x 0 = 0 := (ZMod.val_eq_zero _).mp hx0
        rw [hz, neg_zero, ZMod.val_zero]; omega
      · rw [zmod_val_neg_of_pos M (x 0) (by omega)]; omega
    by_cases h1 : M < (eRefl x 0).val
    · have h2 : 0 < (x 0).val ∧ (x 0).val < M := hcond.mp h1
      simp only [h1, h2, ite_true]
      change term U (siteRefl4D M x) μ ν = term Uθ x μ ν
      unfold term
      rw [← hθ, plaquette_theta_spatial M D U x hμ hν]
    · have h2 : ¬ (0 < (x 0).val ∧ (x 0).val < M) := fun hc => h1 (hcond.mpr hc)
      simp only [h1, h2, ite_false]
  let timeRefl (x : Site4D (2 * M)) : Site4D (2 * M) := Function.update x 0 (-(x 0 + 1))
  have htimeRefl_inv (x : Site4D (2 * M)) : timeRefl (timeRefl x) = x := by
    ext α
    unfold timeRefl
    by_cases hα : α = 0
    · subst hα; simp
    · simp [hα]
  have htime_neg_0 (ν : Fin 4) (hν : ν ≠ 0) :
      (∑ x : Site4D (2 * M), if M ≤ (x 0).val then term U x 0 ν else 0) =
      ∑ x : Site4D (2 * M), if (x 0).val < M then term Uθ x 0 ν else 0 := by
    let eT : Site4D (2 * M) ≃ Site4D (2 * M) :=
      { toFun := timeRefl, invFun := timeRefl, left_inv := htimeRefl_inv, right_inv := htimeRefl_inv }
    rw [← Equiv.sum_comp eT]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hcond : M ≤ (timeRefl x 0).val ↔ (x 0).val < M := by
      have h := edgeRefl4D_pos_iff_neg M (x, 0)
      simpa [isPosEdge, isNegEdge, edgeRefl4D, timeRefl] using h.symm
    by_cases h1 : M ≤ (eT x 0).val
    · have h2 : (x 0).val < M := hcond.mp h1
      simp only [h1, h2, ite_true]
      change term U (timeRefl x) 0 ν = term Uθ x 0 ν
      unfold term
      rw [← hθ, plaquette_theta_timelike_action M D U x hν]
    · have h2 : ¬ (x 0).val < M := fun hc => h1 (hcond.mpr hc)
      simp only [h1, h2, ite_false]
  have htime_neg_1 (μ : Fin 4) (hμ : μ ≠ 0) :
      (∑ x : Site4D (2 * M), if M ≤ (x 0).val then term U x μ 0 else 0) =
      ∑ x : Site4D (2 * M), if (x 0).val < M then term Uθ x μ 0 else 0 := by
    have hsw (V : LatticeGaugeConfig4D (2 * M) D.G) (x : Site4D (2 * M)) :
        term V x μ 0 = term V x 0 μ := plaquette_swap_action M D V x μ 0
    simp_rw [hsw]
    exact htime_neg_0 μ hμ
  have hP1 : ymActionPlus M D uPos uZero =
      ∑ x : Site4D (2 * M), ∑ μ : Fin 4, ∑ ν : Fin 4,
        if (μ ≠ 0 ∧ ν ≠ 0 ∧ 0 < (x 0).val ∧ (x 0).val < M) ∨
           ((μ = 0 ∧ ν ≠ 0 ∨ μ ≠ 0 ∧ ν = 0) ∧ (x 0).val < M) then term U x μ ν else 0 := by
    unfold ymActionPlus term
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hc
    · rw [plaquette_pos_indep_neg M D uPos (fun _ => 1) uNegRefl uZero x μ ν hc]
    · rfl
  have hP2 : ymActionPlus M D uNegRefl uZero =
      ∑ x : Site4D (2 * M), ∑ μ : Fin 4, ∑ ν : Fin 4,
        if (μ ≠ 0 ∧ ν ≠ 0 ∧ 0 < (x 0).val ∧ (x 0).val < M) ∨
           ((μ = 0 ∧ ν ≠ 0 ∨ μ ≠ 0 ∧ ν = 0) ∧ (x 0).val < M) then term Uθ x μ ν else 0 := by
    unfold ymActionPlus term
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hc
    · rw [plaquette_pos_indep_neg M D uNegRefl (fun _ => 1) uPos uZero x μ ν hc]
    · rfl
  have hZ0 : ymActionZero M D uZero =
      ∑ x : Site4D (2 * M), ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ ≠ 0 ∧ ν ≠ 0 ∧ (x 0 = 0 ∨ x 0 = (M : ZMod (2 * M))) then term U x μ ν else 0 := by
    unfold ymActionZero term
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x 0 = 0 ∨ x 0 = (M : ZMod (2 * M))
    · simp only [hx, ite_true, and_true]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      split_ifs with hμν
      · rw [plaquette_zero_indep_halves M D (fun _ => 1) (fun _ => 1) uPos uNegRefl uZero x hμν.1 hμν.2 hx]
      · rfl
    · simp [hx]
  rw [hP1, hP2, hZ0]
  unfold ymAction4D ymSiteActionDensity
  change (∑ x : Site4D (2 * M), ∑ μ : Fin 4, ∑ ν : Fin 4, term U x μ ν) = _
  have swap3 (f : Site4D (2 * M) → Fin 4 → Fin 4 → ℝ) :
      (∑ x, ∑ μ, ∑ ν, f x μ ν) = ∑ μ, ∑ ν, ∑ x, f x μ ν := by
    calc
      (∑ x, ∑ μ, ∑ ν, f x μ ν) = ∑ μ, ∑ x, ∑ ν, f x μ ν := Finset.sum_comm
      _ = ∑ μ, ∑ ν, ∑ x, f x μ ν := Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  rw [swap3, swap3, swap3, swap3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hμ : μ = 0 <;> by_cases hν : ν = 0
  · subst hμ; subst hν
    simp [hdiag]
  · subst hμ
    simp only [ne_eq, not_true_eq_false, false_and, true_and, hν, not_false_eq_true, or_false,
      false_or, ite_false, Finset.sum_const_zero, add_zero]
    rw [← htime_neg_0 ν hν, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (x 0).val < M
    · have hn : ¬ M ≤ (x 0).val := by omega
      simp [h, hn]
    · have hn : M ≤ (x 0).val := by omega
      simp [h, hn]
  · subst hν
    simp only [ne_eq, not_true_eq_false, and_false, false_and, hμ, not_false_eq_true, and_true,
      true_and, false_or, ite_false, Finset.sum_const_zero, add_zero]
    rw [← htime_neg_1 μ hμ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : (x 0).val < M
    · have hn : ¬ M ≤ (x 0).val := by omega
      simp [h, hn]
    · have hn : M ≤ (x 0).val := by omega
      simp [h, hn]
  · simp only [hμ, hν, ne_eq, not_false_eq_true, true_and, false_and, or_self, or_false]
    rw [← hspat_neg μ ν hμ hν, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hlt := ZMod.val_lt (x 0)
    by_cases h0 : x 0 = 0
    · have h0v : (x 0).val = 0 := by rw [h0, ZMod.val_zero]
      rw [h0v]
      simp [h0]
    · by_cases hMx : x 0 = (M : ZMod (2 * M))
      · have hMv : (x 0).val = M := by rw [hMx, zmod_val_M]
        rw [hMv]
        simp [hMx]
      · have hne0 : 0 < (x 0).val := by
          have : (x 0).val ≠ 0 := fun hv => h0 ((ZMod.val_eq_zero _).mp hv)
          omega
        have hneM : (x 0).val ≠ M := fun hv => hMx (ZMod.val_injective _ (by rw [hv, zmod_val_M]))
        by_cases hltM : (x 0).val < M
        · have hnM : ¬ M < (x 0).val := by omega
          simp [h0, hMx, hne0, hltM, hnM]
        · have hgtM : M < (x 0).val := by omega
          simp [h0, hMx, hltM, hgtM]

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

/-- Abstract compact-space Fubini factorization for reflection positivity,
kept polymorphic over `Ωp, Ω0` to avoid deep `whnf` unfolding of lattice edge types. -/
private theorem abstract_fubini_reflection_factor
    {Ωp Ω0 : Type*} [TopologicalSpace Ωp] [TopologicalSpace Ω0]
    [CompactSpace Ωp] [CompactSpace Ω0]
    [SecondCountableTopology Ωp] [SecondCountableTopology Ω0]
    [MeasurableSpace Ωp] [MeasurableSpace Ω0]
    [BorelSpace Ωp] [BorelSpace Ω0]
    (μp : Measure Ωp) (μ0 : Measure Ω0) [IsFiniteMeasure μp] [IsFiniteMeasure μ0]
    (β : ℝ) (Sp : Ωp → Ω0 → ℝ) (S0 : Ω0 → ℝ) (Fp Gp : Ωp → Ω0 → ℂ)
    (hSp : Continuous (fun q : Ωp × Ω0 => Sp q.1 q.2))
    (hS0 : Continuous S0)
    (hFp : Continuous (fun q : Ωp × Ω0 => Fp q.1 q.2))
    (hGp : Continuous (fun q : Ωp × Ω0 => Gp q.1 q.2)) :
    (∫ p : (Ωp × Ωp) × Ω0,
      ((starRingEnd ℂ) (Fp p.1.2 p.2) * Gp p.1.1 p.2) *
        ((Real.exp (-β * (Sp p.1.1 p.2 + Sp p.1.2 p.2 + S0 p.2)) : ℝ) : ℂ)
      ∂((μp.prod μp).prod μ0)) =
    ∫ u0 : Ω0,
      (((Real.exp (-β * S0 u0) : ℝ) : ℂ) *
        (starRingEnd ℂ) (wilsonHalfSpaceIntegral μp β Sp Fp u0) *
        wilsonHalfSpaceIntegral μp β Sp Gp u0) ∂μ0 := by
  let H (p : (Ωp × Ωp) × Ω0) : ℂ :=
    ((starRingEnd ℂ) (Fp p.1.2 p.2) * Gp p.1.1 p.2) *
      ((Real.exp (-β * (Sp p.1.1 p.2 + Sp p.1.2 p.2 + S0 p.2)) : ℝ) : ℂ)
  have hH_cont : Continuous H := by
    have hF_c : Continuous (fun p : (Ωp × Ωp) × Ω0 => (starRingEnd ℂ) (Fp p.1.2 p.2)) :=
      Complex.continuous_conj.comp
        (hFp.comp (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd))
    have hG_c : Continuous (fun p : (Ωp × Ωp) × Ω0 => Gp p.1.1 p.2) :=
      hGp.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd)
    have hS1 : Continuous (fun p : (Ωp × Ωp) × Ω0 => Sp p.1.1 p.2) :=
      hSp.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd)
    have hS2 : Continuous (fun p : (Ωp × Ωp) × Ω0 => Sp p.1.2 p.2) :=
      hSp.comp (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd)
    have hS0' : Continuous (fun p : (Ωp × Ωp) × Ω0 => S0 p.2) :=
      hS0.comp continuous_snd
    exact (hF_c.mul hG_c).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul ((hS1.add hS2).add hS0'))))
  have hH_int : Integrable H ((μp.prod μp).prod μ0) :=
    hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace H)
  change (∫ p, H p ∂((μp.prod μp).prod μ0)) = _
  rw [integral_prod_symm H hH_int]
  refine integral_congr_ae (ae_of_all μ0 fun u0 => ?_)
  dsimp only
  have hinner_cont : Continuous (fun q : Ωp × Ωp => H (q, u0)) :=
    hH_cont.comp (Continuous.prodMk continuous_id continuous_const)
  have hinner_int : Integrable (fun q : Ωp × Ωp => H (q, u0)) (μp.prod μp) :=
    hinner_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod (fun q => H (q, u0)) hinner_int]
  have hpt (u1 u2 : Ωp) :
      H ((u1, u2), u0) =
      (((Real.exp (-β * S0 u0) : ℝ) : ℂ) *
        (Gp u1 u0 * ((Real.exp (-β * Sp u1 u0) : ℝ) : ℂ))) *
        ((starRingEnd ℂ) (Fp u2 u0 * ((Real.exp (-β * Sp u2 u0) : ℝ) : ℂ))) := by
    dsimp only [H]
    have hexp : Real.exp (-β * (Sp u1 u0 + Sp u2 u0 + S0 u0)) =
        Real.exp (-β * S0 u0) * Real.exp (-β * Sp u1 u0) * Real.exp (-β * Sp u2 u0) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  simp_rw [hpt, integral_const_mul, integral_mul_const, integral_conj]
  unfold wilsonHalfSpaceIntegral
  simp_rw [mul_assoc, integral_const_mul]
  ring

private theorem continuous_joinConfig (D : CompactGaugeGroupData) :
    Continuous (fun p : ((PosEdge M → D.G) × (PosEdge M → D.G)) × (ZeroEdge M → D.G) =>
      joinConfig M p.1.1 p.1.2 p.2) := by
  refine continuous_pi fun e => ?_
  unfold joinConfig
  by_cases h0 : isZeroEdge M e
  · simp only [h0, dite_true]
    exact (continuous_apply (⟨e, h0⟩ : ZeroEdge M)).comp continuous_snd
  · by_cases hp : isPosEdge M e
    · simp only [h0, hp, dite_false, dite_true]
      exact (continuous_apply (⟨e, hp⟩ : PosEdge M)).comp (continuous_fst.comp continuous_fst)
    · simp only [h0, hp, dite_false]
      by_cases hμ : e.2 = 0
      · simp only [hμ, ite_true]
        exact continuous_inv.comp ((continuous_apply _).comp (continuous_snd.comp continuous_fst))
      · simp only [hμ, ite_false]
        exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)

omit [NeZero M] in
private theorem continuous_wilsonPlaquette_site (D : CompactGaugeGroupData)
    (x : Site4D (2 * M)) (μ ν : Fin 4) :
    Continuous (fun U : LatticeGaugeConfig4D (2 * M) D.G =>
      wilsonPlaquetteAction (D.rep (groupPlaquetteHolonomy U x μ ν)).1) := by
  have hhol : Continuous (fun U : LatticeGaugeConfig4D (2 * M) D.G =>
      groupPlaquetteHolonomy U x μ ν) := by
    unfold groupPlaquetteHolonomy
    exact (((continuous_apply (x, μ)).mul (continuous_apply (shiftSite4D x μ, ν))).mul
      (continuous_inv.comp (continuous_apply (shiftSite4D x ν, μ)))).mul
      (continuous_inv.comp (continuous_apply (x, ν)))
  have hrep : Continuous (fun U : LatticeGaugeConfig4D (2 * M) D.G =>
      (D.rep (groupPlaquetteHolonomy U x μ ν)).1) :=
    continuous_subtype_val.comp (D.rep_continuous.comp hhol)
  unfold wilsonPlaquetteAction
  have hsum : Continuous (fun U : LatticeGaugeConfig4D (2 * M) D.G =>
      ∑ i : Fin D.repDim, ((D.rep (groupPlaquetteHolonomy U x μ ν)).1 i i).re) := by
    refine continuous_sum_finset Finset.univ _ fun i _ => ?_
    exact Complex.continuous_re.comp ((continuous_apply i).comp ((continuous_apply i).comp hrep))
  exact continuous_const.sub (hsum.mul continuous_const)

theorem continuous_ymActionPlus (D : CompactGaugeGroupData) :
    Continuous (fun p : (PosEdge M → D.G) × (ZeroEdge M → D.G) =>
      ymActionPlus M D p.1 p.2) := by
  have hjoin : Continuous (fun p : (PosEdge M → D.G) × (ZeroEdge M → D.G) =>
      joinConfig M p.1 (fun _ => 1) p.2) :=
    (continuous_joinConfig M D).comp
      (Continuous.prodMk (Continuous.prodMk continuous_fst (continuous_const (y := fun _ : PosEdge M => (1 : D.G))))
        continuous_snd)
  unfold ymActionPlus
  refine continuous_sum_finset Finset.univ _ fun x _ =>
    continuous_sum_finset Finset.univ _ fun μ _ =>
      continuous_sum_finset Finset.univ _ fun ν _ => ?_
  split_ifs
  · exact (continuous_wilsonPlaquette_site M D x μ ν).comp hjoin
  · exact continuous_const

theorem continuous_ymActionZero (D : CompactGaugeGroupData) :
    Continuous (fun u0 : ZeroEdge M → D.G => ymActionZero M D u0) := by
  have hjoin : Continuous (fun u0 : ZeroEdge M → D.G =>
      joinConfig M (fun _ => 1) (fun _ => 1) u0) :=
    (continuous_joinConfig M D).comp
      (Continuous.prodMk
        (Continuous.prodMk (continuous_const (y := fun _ : PosEdge M => (1 : D.G)))
          (continuous_const (y := fun _ : PosEdge M => (1 : D.G))))
        continuous_id)
  unfold ymActionZero
  refine continuous_sum_finset Finset.univ _ fun x _ => ?_
  split_ifs
  · refine continuous_sum_finset Finset.univ _ fun μ _ =>
      continuous_sum_finset Finset.univ _ fun ν _ => ?_
    split_ifs
    · exact (continuous_wilsonPlaquette_site M D x μ ν).comp hjoin
    · exact continuous_const
  · exact continuous_const

/-- **Exact 4D Osterwalder–Seiler Sesquilinear Factorization**:
for ANY two continuous positive-time observables `F_plus, G_plus : (E₊ → G) × (E₀ → G) → ℂ`,
the unnormalized 4D Yang–Mills reflected pairing factors into the boundary integral
`∫ u₀, exp(-β S₀(u₀)) · conj(I_+(F)(u₀)) · I_+(G)(u₀) dμ₀`. -/
theorem ym4D_reflected_sesquilinear_factor (D : CompactGaugeGroupData) (β : ℝ)
    (F_plus G_plus : (PosEdge M → D.G) → (ZeroEdge M → D.G) → ℂ)
    (hF : Continuous (fun p : (PosEdge M → D.G) × (ZeroEdge M → D.G) => F_plus p.1 p.2))
    (hG : Continuous (fun p : (PosEdge M → D.G) × (ZeroEdge M → D.G) => G_plus p.1 p.2)) :
    let F : LatticeGaugeConfig4D (2 * M) D.G → ℂ :=
      fun U => F_plus (splitConfig M U).1.1 (splitConfig M U).2
    let G : LatticeGaugeConfig4D (2 * M) D.G → ℂ :=
      fun U => G_plus (splitConfig M U).1.1 (splitConfig M U).2
    (∫ U : LatticeGaugeConfig4D (2 * M) D.G,
        ((starRingEnd ℂ) (F (thetaConfig4D M U)) * G U) *
          ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂(latticeHaarMeasure4D (2 * M) D)) =
    ∫ u0 : ZeroEdge M → D.G,
      (((Real.exp (-β * ymActionZero M D u0) : ℝ) : ℂ) *
        (starRingEnd ℂ) (wilsonHalfSpaceIntegral (posHaarMeasure4D M D) β (ymActionPlus M D) F_plus u0) *
        wilsonHalfSpaceIntegral (posHaarMeasure4D M D) β (ymActionPlus M D) G_plus u0)
      ∂(zeroHaarMeasure4D M D) := by
  intro F G
  have hmp := splitConfig_measurePreserving M D
  let H (p : ((PosEdge M → D.G) × (PosEdge M → D.G)) × (ZeroEdge M → D.G)) : ℂ :=
    ((starRingEnd ℂ) (F_plus p.1.2 p.2) * G_plus p.1.1 p.2) *
      ((Real.exp (-β * (ymActionPlus M D p.1.1 p.2 + ymActionPlus M D p.1.2 p.2 + ymActionZero M D p.2)) : ℝ) : ℂ)
  have hcomp : ∀ U : LatticeGaugeConfig4D (2 * M) D.G,
      ((starRingEnd ℂ) (F (thetaConfig4D M U)) * G U) *
        ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) = H (splitConfigMeasEquiv M D U) := by
    intro U
    have hjoin : joinConfig M (splitConfig M U).1.1 (splitConfig M U).1.2 (splitConfig M U).2 = U :=
      joinConfig_splitConfig M U
    have hFθ : F (thetaConfig4D M U) = F_plus (splitConfig M U).1.2 (splitConfig M U).2 := by
      dsimp only [F]
      conv_lhs => rw [← hjoin]
      rw [thetaConfig4D_joinConfig, splitConfig_joinConfig]
    have hact : ymAction4D D U =
        ymActionPlus M D (splitConfig M U).1.1 (splitConfig M U).2 +
        ymActionPlus M D (splitConfig M U).1.2 (splitConfig M U).2 +
        ymActionZero M D (splitConfig M U).2 := by
      conv_lhs => rw [← hjoin]
      exact ymAction4D_split M D _ _ _
    rw [hFθ, hact]
    rfl
  simp_rw [hcomp]
  rw [hmp.integral_comp' H]
  exact abstract_fubini_reflection_factor (posHaarMeasure4D M D) (zeroHaarMeasure4D M D) β
    (ymActionPlus M D) (ymActionZero M D) F_plus G_plus
    (continuous_ymActionPlus M D) (continuous_ymActionZero M D) hF hG

/-- **Theorem OS2-4D — Exact 4D Non-Abelian Osterwalder–Seiler Site-Reflection Positivity**:
For EVERY compact Lie gauge group `D` (`SU(2), SU(3), SU(5), ...`), EVERY even time
extent `2 * M ≥ 2`, EVERY real coupling `β ∈ ℝ`, and EVERY continuous positive-time
observable `F(U) = F_plus(U|_{E₊}, U|_{E₀})` (including arbitrary finite linear
combinations of arbitrary-degree products of positive-time Wilson loops and smeared
curvature densities):
  `Im ⟨(Θ F)* · F⟩_{2M, D, β} = 0`   and   `0 ≤ Re ⟨(Θ F)* · F⟩_{2M, D, β}`! -/
theorem ym4D_os2_reflection_positive (D : CompactGaugeGroupData) (β : ℝ)
    (F_plus : (PosEdge M → D.G) → (ZeroEdge M → D.G) → ℂ)
    (hF : Continuous (fun p : (PosEdge M → D.G) × (ZeroEdge M → D.G) => F_plus p.1 p.2)) :
    let F : LatticeGaugeConfig4D (2 * M) D.G → ℂ :=
      fun U => F_plus (splitConfig M U).1.1 (splitConfig M U).2
    (ymExpectation4D (2 * M) D β (fun U => (starRingEnd ℂ) (F (thetaConfig4D M U)) * F U)).im = 0 ∧
    0 ≤ (ymExpectation4D (2 * M) D β (fun U => (starRingEnd ℂ) (F (thetaConfig4D M U)) * F U)).re := by
  intro F
  let μp := posHaarMeasure4D M D
  let μ0 := zeroHaarMeasure4D M D
  have hZ_pos : 0 < ymPartition4D (2 * M) D β := ymPartition4D_pos (2 * M) D β
  have hnum := ym4D_reflected_sesquilinear_factor M D β F_plus F_plus hF hF
  have heq_wilson :
      (∫ u0 : ZeroEdge M → D.G,
        (((Real.exp (-β * ymActionZero M D u0) : ℝ) : ℂ) *
          (starRingEnd ℂ) (wilsonHalfSpaceIntegral μp β (ymActionPlus M D) F_plus u0) *
          wilsonHalfSpaceIntegral μp β (ymActionPlus M D) F_plus u0) ∂μ0) =
      wilsonReflectedPairing μp μ0 β (ymActionPlus M D) (ymActionZero M D) F_plus := by
    unfold wilsonReflectedPairing wilsonHalfSpaceIntegral
    refine integral_congr_ae (ae_of_all μ0 fun u0 => ?_)
    dsimp only
    have hconj :
        (starRingEnd ℂ) (∫ u_plus, F_plus u_plus u0 *
          ((Real.exp (-β * ymActionPlus M D u_plus u0) : ℝ) : ℂ) ∂μp) =
        ∫ u_minus, (starRingEnd ℂ) (F_plus u_minus u0) *
          ((Real.exp (-β * ymActionPlus M D u_minus u0) : ℝ) : ℂ) ∂μp := by
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all μp fun u => ?_)
      dsimp only
      rw [map_mul, Complex.conj_ofReal]
    rw [hconj]
  have hW := wilson_reflection_positivity_all_couplings μp μ0 β
    (ymActionPlus M D) (ymActionZero M D) F_plus hZ_pos
  unfold ymExpectation4D
  rw [hnum, heq_wilson]
  have hinv_div :
      ((ymPartition4D (2 * M) D β : ℝ) : ℂ)⁻¹ *
        wilsonReflectedPairing μp μ0 β (ymActionPlus M D) (ymActionZero M D) F_plus =
      wilsonReflectedPairing μp μ0 β (ymActionPlus M D) (ymActionZero M D) F_plus /
        ((ymPartition4D (2 * M) D β : ℝ) : ℂ) := by
    rw [div_eq_inv_mul]
  rw [hinv_div]
  refine ⟨?_, hW.2.2⟩
  rw [Complex.div_ofReal_im, hW.1, zero_div]

-- =====================================================================
-- 7.  Positive-Time Observable Algebra & Genuine 4D Non-Abelian GNS Hilbert Space
-- =====================================================================

/-- A continuous positive-time gauge observable on `(ℤ / 2M ℤ)⁴`, depending only on
links in the positive half-space `E₊ ∪ E₀`. Includes the vacuum `1`, every local
plaquette curvature density at `0 ≤ x₀ < M`, every positive-time Wilson loop, and
arbitrary finite linear combinations of arbitrary-degree products thereof. -/
structure PosTimeObs4D (D : CompactGaugeGroupData) where
  fn : (PosEdge M → D.G) → (ZeroEdge M → D.G) → ℂ
  continuous_fn : Continuous (fun p : (PosEdge M → D.G) × (ZeroEdge M → D.G) => fn p.1 p.2)

namespace PosTimeObs4D

variable {M} {D : CompactGaugeGroupData}

/-- Evaluate a positive-time observable on a full 4D gauge configuration `U`. -/
def eval (F : PosTimeObs4D M D) (U : LatticeGaugeConfig4D (2 * M) D.G) : ℂ :=
  F.fn (splitConfig M U).1.1 (splitConfig M U).2

omit [NeZero M] in
@[ext]
theorem ext {F G : PosTimeObs4D M D} (h : ∀ u v, F.fn u v = G.fn u v) : F = G := by
  cases F; cases G; congr; funext u v; exact h u v

instance : Zero (PosTimeObs4D M D) := ⟨⟨fun _ _ => 0, continuous_const⟩⟩
instance : One (PosTimeObs4D M D) := ⟨⟨fun _ _ => 1, continuous_const⟩⟩
instance : Add (PosTimeObs4D M D) :=
  ⟨fun F G => ⟨fun u v => F.fn u v + G.fn u v, F.continuous_fn.add G.continuous_fn⟩⟩
instance : Neg (PosTimeObs4D M D) :=
  ⟨fun F => ⟨fun u v => -F.fn u v, F.continuous_fn.neg⟩⟩
instance : Sub (PosTimeObs4D M D) :=
  ⟨fun F G => ⟨fun u v => F.fn u v - G.fn u v, F.continuous_fn.sub G.continuous_fn⟩⟩
instance : Mul (PosTimeObs4D M D) :=
  ⟨fun F G => ⟨fun u v => F.fn u v * G.fn u v, F.continuous_fn.mul G.continuous_fn⟩⟩
instance : SMul ℂ (PosTimeObs4D M D) :=
  ⟨fun c F => ⟨fun u v => c * F.fn u v, continuous_const.mul F.continuous_fn⟩⟩

instance : AddCommGroup (PosTimeObs4D M D) where
  add_assoc a b c := by ext u v; exact add_assoc _ _ _
  zero_add a := by ext u v; exact zero_add _
  add_zero a := by ext u v; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext u v; exact neg_add_cancel _
  add_comm a b := by ext u v; exact add_comm _ _
  sub_eq_add_neg a b := by ext u v; exact sub_eq_add_neg _ _

instance : Module ℂ (PosTimeObs4D M D) where
  one_smul a := by ext u v; exact one_mul _
  mul_smul c d a := by ext u v; exact mul_assoc _ _ _
  smul_zero c := by ext u v; exact mul_zero _
  smul_add c a b := by ext u v; exact mul_add _ _ _
  add_smul c d a := by ext u v; exact add_mul _ _ _
  zero_smul a := by ext u v; exact zero_mul _

/-- Every site curvature density `ymSiteActionDensity D x U` at a positive-half site
`(x 0).val < M` belongs to `PosTimeObs4D M D` and matches `ymSiteActionDensity D x` identically! -/
noncomputable def siteCurvature (M : ℕ) [NeZero M] (D : CompactGaugeGroupData)
    (x : Site4D (2 * M)) : PosTimeObs4D M D where
  fn uPos uZero := ((ymSiteActionDensity D x (joinConfig M uPos (fun _ => 1) uZero) : ℝ) : ℂ)
  continuous_fn := by
    have hjoin : Continuous (fun p : (PosEdge M → D.G) × (ZeroEdge M → D.G) =>
        joinConfig M p.1 (fun _ => 1) p.2) :=
      (continuous_joinConfig M D).comp
        (Continuous.prodMk
          (Continuous.prodMk continuous_fst (continuous_const (y := fun _ : PosEdge M => (1 : D.G))))
          continuous_snd)
    refine Complex.continuous_ofReal.comp ?_
    unfold ymSiteActionDensity
    exact continuous_sum_finset Finset.univ _ fun μ _ =>
      continuous_sum_finset Finset.univ _ fun ν _ =>
        (continuous_wilsonPlaquette_site M D x μ ν).comp hjoin

theorem siteCurvature_eval_eq (M : ℕ) [NeZero M] (D : CompactGaugeGroupData)
    (x : Site4D (2 * M)) (hx : (x 0).val < M) (U : LatticeGaugeConfig4D (2 * M) D.G) :
    (siteCurvature M D x).eval U = ((ymSiteActionDensity D x U : ℝ) : ℂ) := by
  unfold siteCurvature eval
  dsimp only
  congr 1
  have hjoin : joinConfig M (splitConfig M U).1.1 (splitConfig M U).1.2 (splitConfig M U).2 = U :=
    joinConfig_splitConfig M U
  conv_rhs => rw [← hjoin]
  unfold ymSiteActionDensity
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  by_cases hμ : μ = 0 <;> by_cases hν : ν = 0
  · subst hμ; subst hν
    have h1 (V : LatticeGaugeConfig4D (2 * M) D.G) : groupPlaquetteHolonomy V x 0 0 = 1 := by
      unfold groupPlaquetteHolonomy; group
    rw [h1, h1]
  · subst hμ
    rw [plaquette_pos_indep_neg M D _ _ _ _ x 0 ν (Or.inr ⟨Or.inl ⟨rfl, hν⟩, hx⟩)]
  · subst hν
    rw [plaquette_pos_indep_neg M D _ _ _ _ x μ 0 (Or.inr ⟨Or.inr ⟨hμ, rfl⟩, hx⟩)]
  · by_cases hx0 : x 0 = 0
    · rw [plaquette_zero_indep_halves M D _ _ _ _ _ x hμ hν (Or.inl hx0)]
    · have hpos : 0 < (x 0).val := by
        have : (x 0).val ≠ 0 := fun hv => hx0 ((ZMod.val_eq_zero _).mp hv)
        omega
      rw [plaquette_pos_indep_neg M D _ _ _ _ x μ ν (Or.inl ⟨hμ, hν, hpos, hx⟩)]

/-- Positive-time smeared curvature observable `∑ x, (if (x 0).val < M then w(x) · β · s(x, U) else 0)`. -/
noncomputable def smearedCurvature (M : ℕ) [NeZero M] (D : CompactGaugeGroupData)
    (β : ℝ) (w : Site4D (2 * M) → ℂ) : PosTimeObs4D M D :=
  ∑ x : Site4D (2 * M),
    if (x 0).val < M then (w x * (β : ℂ)) • siteCurvature M D x else 0

/-- Reflected 4D Yang–Mills inner product `⟨F, G⟩_OS := ⟨(Θ F)* · G⟩_{2M, D, β}`
(conjugate-linear in the first argument, linear in the second — Mathlib convention). -/
noncomputable def osInner (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ)
    (F G : PosTimeObs4D M D) : ℂ :=
  ymExpectation4D (2 * M) D β (fun U => (starRingEnd ℂ) (F.eval (thetaConfig4D M U)) * G.eval U)

theorem osInner_conj_symm (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ)
    (F G : PosTimeObs4D M D) :
    (starRingEnd ℂ) (osInner M D β G F) = osInner M D β F G := by
  unfold osInner ymExpectation4D
  rw [map_mul, map_inv₀, Complex.conj_ofReal]
  congr 1
  change (starRingEnd ℂ) (∫ U, ((starRingEnd ℂ) (G.fn (splitConfig M (thetaConfig4D M U)).1.1 (splitConfig M (thetaConfig4D M U)).2) *
        F.fn (splitConfig M U).1.1 (splitConfig M U).2) *
      ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂latticeHaarMeasure4D (2 * M) D) =
    ∫ U, ((starRingEnd ℂ) (F.fn (splitConfig M (thetaConfig4D M U)).1.1 (splitConfig M (thetaConfig4D M U)).2) *
        G.fn (splitConfig M U).1.1 (splitConfig M U).2) *
      ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂latticeHaarMeasure4D (2 * M) D
  rw [ym4D_reflected_sesquilinear_factor M D β G.fn F.fn G.continuous_fn F.continuous_fn,
    ym4D_reflected_sesquilinear_factor M D β F.fn G.fn F.continuous_fn G.continuous_fn,
    ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun u0 => ?_)
  dsimp only
  rw [map_mul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  ring

theorem osInner_re_nonneg (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ)
    (F : PosTimeObs4D M D) :
    0 ≤ (osInner M D β F F).re :=
  (ym4D_os2_reflection_positive M D β F.fn F.continuous_fn).2

theorem osInner_add_left (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ)
    (F₁ F₂ G : PosTimeObs4D M D) :
    osInner M D β (F₁ + F₂) G = osInner M D β F₁ G + osInner M D β F₂ G := by
  unfold osInner ymExpectation4D
  rw [← mul_add]
  congr 1
  have hcont (H : PosTimeObs4D M D) :
      Integrable (fun U : LatticeGaugeConfig4D (2 * M) D.G =>
        ((starRingEnd ℂ) (H.eval (thetaConfig4D M U)) * G.eval U) *
          ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ)) (latticeHaarMeasure4D (2 * M) D) := by
    have hsplit_cont : Continuous (splitConfig M : LatticeGaugeConfig4D (2 * M) D.G → _) := by
      refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
      · exact continuous_pi fun e => continuous_apply e.1
      · refine continuous_pi fun e => ?_
        by_cases hμ : e.1.2 = 0
        · simp only [hμ, ite_true]; exact continuous_inv.comp (continuous_apply _)
        · simp only [hμ, ite_false]; exact continuous_apply _
      · exact continuous_pi fun e => continuous_apply e.1
    have htheta_cont : Continuous (thetaConfig4D M : LatticeGaugeConfig4D (2 * M) D.G → _) := by
      refine continuous_pi fun e => ?_
      unfold thetaConfig4D
      by_cases hμ : e.2 = 0
      · simp only [hμ, ite_true]; exact continuous_inv.comp (continuous_apply _)
      · simp only [hμ, ite_false]; exact continuous_apply _
    have hH_ev : Continuous (fun U => H.eval U) :=
      H.continuous_fn.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd) |>.comp hsplit_cont
    have hG_ev : Continuous (fun U => G.eval U) :=
      G.continuous_fn.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd) |>.comp hsplit_cont
    have hact : Continuous (fun U : LatticeGaugeConfig4D (2 * M) D.G => ymAction4D D U) := by
      unfold ymAction4D ymSiteActionDensity
      exact continuous_sum_finset Finset.univ _ fun x _ =>
        continuous_sum_finset Finset.univ _ fun μ _ =>
          continuous_sum_finset Finset.univ _ fun ν _ => continuous_wilsonPlaquette_site M D x μ ν
    exact ((Complex.continuous_conj.comp (hH_ev.comp htheta_cont)).mul hG_ev |>.mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hact)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ U, ((starRingEnd ℂ) ((F₁ + F₂).eval (thetaConfig4D M U)) * G.eval U) *
      ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂latticeHaarMeasure4D (2 * M) D) =
    (∫ U, ((starRingEnd ℂ) (F₁.eval (thetaConfig4D M U)) * G.eval U) *
      ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂latticeHaarMeasure4D (2 * M) D) +
    (∫ U, ((starRingEnd ℂ) (F₂.eval (thetaConfig4D M U)) * G.eval U) *
      ((Real.exp (-β * ymAction4D D U) : ℝ) : ℂ) ∂latticeHaarMeasure4D (2 * M) D)
  rw [← integral_add (hcont F₁) (hcont F₂)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change ((starRingEnd ℂ) (F₁.eval (thetaConfig4D M U) + F₂.eval (thetaConfig4D M U)) * G.eval U) * _ = _
  rw [map_add]
  ring

theorem osInner_smul_left (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ)
    (F G : PosTimeObs4D M D) (c : ℂ) :
    osInner M D β (c • F) G = (starRingEnd ℂ) c * osInner M D β F G := by
  unfold osInner ymExpectation4D
  rw [mul_left_comm]
  congr 1
  rw [← integral_const_mul ((starRingEnd ℂ) c)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  change ((starRingEnd ℂ) (c * F.eval (thetaConfig4D M U)) * G.eval U) * _ = _
  rw [map_mul]
  ring

theorem osInner_one_one (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ) :
    osInner M D β 1 1 = 1 := by
  unfold osInner
  have h1 : (fun U : LatticeGaugeConfig4D (2 * M) D.G =>
      (starRingEnd ℂ) ((1 : PosTimeObs4D M D).eval (thetaConfig4D M U)) *
        (1 : PosTimeObs4D M D).eval U) = fun _ => (1 : ℂ) := by
    funext U; change (starRingEnd ℂ) 1 * 1 = 1; simp
  rw [h1]
  exact ymExpectation4D_one (2 * M) D β

/-- Wrapper indexing the genuine 4D non-abelian Wilson lattice OS pre-Hilbert space
by `(M, D, β)`. -/
structure PseudoState (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ) where
  obs : PosTimeObs4D M D

namespace PseudoState

variable {M : ℕ} [NeZero M] {D : CompactGaugeGroupData} {β : ℝ}

@[ext] theorem ext {x y : PseudoState M D β} (h : x.obs = y.obs) : x = y := by
  cases x; cases y; congr

instance : Zero (PseudoState M D β) := ⟨⟨0⟩⟩
instance : Add (PseudoState M D β) := ⟨fun a b => ⟨a.obs + b.obs⟩⟩
instance : Neg (PseudoState M D β) := ⟨fun a => ⟨-a.obs⟩⟩
instance : Sub (PseudoState M D β) := ⟨fun a b => ⟨a.obs - b.obs⟩⟩

instance : AddCommGroup (PseudoState M D β) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

instance : Module ℂ (PseudoState M D β) where
  smul c a := ⟨c • a.obs⟩
  one_smul a := by ext; exact one_mul _
  mul_smul c d a := by ext; exact mul_assoc _ _ _
  smul_zero c := by ext; exact mul_zero _
  smul_add c a b := by ext; exact mul_add _ _ _
  add_smul c d a := by ext; exact add_mul _ _ _
  zero_smul a := by ext; exact zero_mul _

@[instance_reducible]
noncomputable def preInnerCore (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ) :
    PreInnerProductSpace.Core ℂ (PseudoState M D β) where
  inner x y := PosTimeObs4D.osInner M D β x.obs y.obs
  conj_inner_symm x y := PosTimeObs4D.osInner_conj_symm M D β x.obs y.obs
  re_inner_nonneg x := PosTimeObs4D.osInner_re_nonneg M D β x.obs
  add_left x y z := PosTimeObs4D.osInner_add_left M D β x.obs y.obs z.obs
  smul_left x y c := PosTimeObs4D.osInner_smul_left M D β x.obs y.obs c

@[instance_reducible]
noncomputable instance instSeminormed : SeminormedAddCommGroup (PseudoState M D β) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (PseudoState M D β) _ _ _
    (preInnerCore M D β)

@[instance_reducible]
noncomputable instance instInner : InnerProductSpace ℂ (PseudoState M D β) :=
  InnerProductSpace.ofCore (preInnerCore M D β)

end PseudoState

end PosTimeObs4D

/-- **Genuine Finite-Volume 4D Non-Abelian Yang–Mills OS Hilbert Space (`H_{2M, D, β}`)**:
the Hausdorff uniform completion of the positive-time observable algebra `PosTimeObs4D M D`
under the exact Osterwalder–Seiler reflected inner product `⟨(Θ F)* · G⟩_{2M, D, β}`
for ANY compact Lie gauge group `D` (`SU(N), ...`) and ANY coupling `β ∈ ℝ`! -/
abbrev LatticeYMHilbert (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ) : Type :=
  UniformSpace.Completion (PosTimeObs4D.PseudoState M D β)

/-- Normalized vacuum vector `Ω_{2M, D, β} ∈ LatticeYMHilbert M D β` (class of `1`). -/
noncomputable def latticeYMVacuum (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ) :
    LatticeYMHilbert M D β :=
  ((⟨1⟩ : PosTimeObs4D.PseudoState M D β) : LatticeYMHilbert M D β)

theorem latticeYMVacuum_norm_one (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ) :
    ‖latticeYMVacuum M D β‖ = 1 := by
  unfold latticeYMVacuum
  rw [UniformSpace.Completion.norm_coe]
  have hsq : ‖(⟨1⟩ : PosTimeObs4D.PseudoState M D β)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (PosTimeObs4D.osInner M D β 1 1).re = 1
    rw [PosTimeObs4D.osInner_one_one, Complex.one_re]
  nlinarith [norm_nonneg (⟨1⟩ : PosTimeObs4D.PseudoState M D β)]

/-- **All-Degree Positive-Time Curvature OS2 Positivity**:
for EVERY finite family `k : Fin m → ℕ`, coefficients `c : Fin m → ℂ`, and
positive-time site weights `w i j : Site4D (2 * M) → ℂ`, the mixed-degree
polynomial `F(U) = ∑ i, c i · ∏ j : Fin (k i), O(w i j, U)` satisfies
`Im ⟨(Θ F)* F⟩_{2M, D, β} = 0` and `0 ≤ Re ⟨(Θ F)* F⟩_{2M, D, β}`! -/
theorem ym4D_mixed_degree_curvature_os2 (D : CompactGaugeGroupData) (β : ℝ)
    {m : ℕ} (k : Fin m → ℕ) (c : Fin m → ℂ)
    (w : (i : Fin m) → Fin (k i) → Site4D (2 * M) → ℂ) :
    let F : PosTimeObs4D M D :=
      ∑ i : Fin m, c i • (List.ofFn fun j : Fin (k i) =>
        PosTimeObs4D.smearedCurvature M D β (w i j)).prod
    (PosTimeObs4D.osInner M D β F F).im = 0 ∧
    0 ≤ (PosTimeObs4D.osInner M D β F F).re := by
  intro F
  exact ym4D_os2_reflection_positive M D β F.fn F.continuous_fn

end SiteReflection4D

end PhysicsTree.Gauge
