import PhysicsTree.Gauge.SigmaComplexAmplitudeTower
import PhysicsTree.Gauge.SigmaHomogenization
import PhysicsTree.Gauge.SigmaHomogenizedDynamics
import PhysicsTree.Gauge.SigmaKallenLehmannAF
import PhysicsTree.Gauge.SigmaMcKaySpectralGap
import PhysicsTree.Gauge.SigmaRelativisticDispersion
import PhysicsTree.Gauge.SigmaTowerHamiltonian
import PhysicsTree.Gauge.WightmanDistributions
import PhysicsTree.Gauge.YangMills4DLatticeOS
import PhysicsTree.Gauge.YangMillsEuclideanHierarchy
import PhysicsTree.Gauge.WightmanReconstruction
import PhysicsTree.Gauge.YangMills4DUVIRBridge
import PhysicsTree.Gauge.OSAnalyticContinuation
import PhysicsTree.Gauge.YangMills4DNonAbelianEdge
import PhysicsTree.Gauge.RouteAgnosticClayFrontier
import PhysicsTree.Gauge.ContinuumCompositeNonGaussian4D
import PhysicsTree.Gauge.YangMillsMasterClosure
import PhysicsTree.Gauge.ConstructiveQFTResummation
import PhysicsTree.Gauge.CellCoupledPolymer4D
import PhysicsTree.Gauge.ContinuumNonAbelianSpectral4D
import PhysicsTree.Gauge.GoldenSpectralContinuumBridge
import PhysicsTree.Gauge.GoldenShellYMSequence4D
import PhysicsTree.Gauge.GoldenShellRGClosure
import PhysicsTree.Gauge.SUNPathIntegral4D
import PhysicsTree.Gauge.SUNCylinderThermodynamicLimit
import PhysicsTree.Gauge.SUNSpacetimeField4D
import PhysicsTree.Gauge.CoupledSUNSpacetimeAction4D
import PhysicsTree.Gauge.CoupledSUNMultiLoopBridge
import PhysicsTree.Gauge.CoupledSUNMultiLoopDischarge

/-!
# σ continuum, Yang–Mills and Wightman: proof entry point

`sigma_continuum_wightman_facts` concerns a local tower, a proposed averaging
rule, and necessary tests of proposed identifications. The global gap theorem
is conditional. `Wightman.Satisfies` is a separate goal on distributions.
See `docs/SIGMA_CONTINUUM_WIGHTMAN.md` for the statement and proof guide.
-/

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic OSReconstruction SigmaTower

variable (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)

namespace SigmaTower

theorem shift_symmetric (t : ℝ) (x y : SigmaObsSpace N) :
    sigmaOSInner x (sigmaShiftLM g N t y) = sigmaOSInner (sigmaShiftLM g N t x) y := by
  unfold sigmaOSInner
  refine congrArg (fun z : ℂ => (starRingEnd ℂ) x.1 * y.1 + z) ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  let a := Real.exp (-t * sigmaModeMass g k.val)
  change (starRingEnd ℂ) (x.2 k) * ((a : ℂ) * y.2 k) =
    (starRingEnd ℂ) ((a : ℂ) * x.2 k) * y.2 k
  rw [map_mul, Complex.conj_ofReal, mul_assoc, mul_left_comm]

/-- The reflected *shift* really does give a Gram matrix. Coefficients can
be absorbed into the `x i`. Contrast this with `no_reflected_gram`. -/
theorem time_gram (m : ℕ) (t : Fin m → ℝ) (x : Fin m → SigmaObsSpace N) :
    (∑ i, ∑ j, sigmaOSInner (x i) (sigmaShiftLM g N (t i + t j) (x j))) =
      ((‖∑ i, toPhysical g hg N (sigmaShiftLM g N (t i) (x i))‖ ^ 2 : ℝ) : ℂ) := by
  let v i := toPhysical g hg N (sigmaShiftLM g N (t i) (x i))
  have pair (i j : Fin m) :
      sigmaOSInner (x i) (sigmaShiftLM g N (t i + t j) (x j)) = inner ℂ (v i) (v j) := by
    unfold v
    rw [inner_toPhysical, sigmaShiftLM_add, Module.End.mul_eq_comp, LinearMap.comp_apply]
    exact shift_symmetric g N _ _ _
  simpa only [pair] using Wightman.gram_sum v

/-- Keep both projections fixed, unlike a bare `Nonempty` witness. In particular
the repository's record is compatible with a negative reflected profile test. -/
theorem same_witness :
    ∃ A : OfficialJaffeWittenClayAt g,
      A.continuumOS = sigmaTowerContinuumOSData g hg N ∧
      A.wightman = sigmaContinuumWightmanClosure g hg N ∧
      reflectedDifference A.continuumOS.curvatureTwoPoint (1 / 4) (23 / 32) < 0 := by
  let P := sigmaContinuumOSPackage g hg N
  obtain ⟨hmem, _⟩ := form_eq g hg N (physExcited P)
  exact ⟨{
    continuumOS := sigmaTowerContinuumOSData g hg N
    wightman := sigmaContinuumWightmanClosure g hg N
    gap_matches_scale := (sigmaTowerContinuumOSData g hg N).gap_lower_bound
    finite_mass_witness := ⟨⟨physExcited P, hmem⟩, physExcited_orthog_and_nonzero P⟩
  }, rfl, rfl, reflected_difference_neg g hg⟩

/-- A proposed direct realization of the assigned finite pairings as squares
of smeared fields. No identification of point samples with Schwartz tests is assumed. -/
def RealizesSampleSquares {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Wightman.Family V) : Prop :=
  ∀ s : FiniteSmear N 2, ∃ (v : Fin 1 → V) (f : Wightman.Test 1) (k : Wightman.Test 2),
    (∀ x, k x = Wightman.starTensor f f x) ∧
      W 2 (Fin.append (v ∘ Fin.rev) v) k = smearTwoPoint g s s

include hg in
theorem no_W4_sample_squares {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Wightman.Family V) (h : Wightman.W4 W) : ¬ RealizesSampleSquares g N W := by
  intro hmatch
  obtain ⟨s, _, hneg⟩ := negative_smear g hg N
  obtain ⟨v, f, k, hk, he⟩ := hmatch s
  have hp := h.square v f k hk
  rw [he] at hp
  exact hneg.not_ge hp

end SigmaTower

/-- The W labels index relevant results and obstructions, *not* proofs
of the corresponding axioms for the homogenized whole. -/
structure SigmaContinuumFacts : Prop where
  core : SigmaShellBinding
  tower : sigmaAmplitudeTowerMaster g hg N
  witness : ∃ A : OfficialJaffeWittenClayAt g,
    A.continuumOS = sigmaTowerContinuumOSData g hg N ∧
    A.wightman = sigmaContinuumWightmanClosure g hg N ∧
    reflectedDifference A.continuumOS.curvatureTwoPoint (1 / 4) (23 / 32) < 0
  scales : ∀ k, sigmaModeMass g (k + N_hier) = hierarchyScaleReal * sigmaModeMass g k ∧
    cosmoConstantScaleReal * sigmaModeMass g (k + N_CC) = sigmaModeMass g k
  cycle : ∀ n [NeZero n], 4 ≤ n → ∀ V : ZMod n → ℤ, (∀ i, V i ^ 3 = V i) →
    let T := Matrix.trace (fibHamiltonianZ n V ^ 3)
    T * massRung = (N_hier : ℤ) * ∑ i, V i ∧
      T ^ 2 * icosVertices.length = (N_CC : ℤ) * (∑ i, V i) ^ 2
  hopf : Spectral.hopfMixedInvariant energyRung massRung = (N_hier : ℝ) ∧
    Spectral.hopfMixedInvariant ((energyRung ^ 2 : ℕ) : ℝ) dimGSM = (N_CC : ℝ)
  e8 : dualCoxeter .E8 = listSum irrepDims2I ∧ pureYMBeta0 .E8 = 110 ∧
    sigmaCasimirMassGap .E8 = 220 * Real.log phi
  weights : (∑ i, McKay.weight i) = 1 ∧
    ∀ j, ∑ i, McKay.weight i * McKay.transition i j = McKay.weight j
  redistribution : ∀ (f : McKay.Node → ℝ) n,
    ∑ i, McKay.weight i * (McKay.step^[n] f) i = ∑ i, McKay.weight i * f i
  balance : cosmoConstantScaleReal * hierarchyScaleReal ^ energyRung = phi ^ (energyRung * energyRung)
  transfer : cosmoConstantScaleReal = (psi ^ 2) ^ 294 ∧
    cosmoConstantScaleReal = Real.exp (-294 * sigmaLatticeMassGap)
  cc : ∀ s, response g s 0 firstChannel (294 / (pureYMBeta0 g : ℝ)) = cosmoConstantScaleReal
  stress : ∀ s : StressSample N,
    (sigmaOSInner ((1 : ℂ), 0) (stressAt g N s 0 0 (1, 0))).re ≠ cosmoConstantScaleReal
  zeroMode : ∀ t R, fiberModeEnd (N := N) t R 0 = curvatureEnd
  w0_local : Module.finrank ℂ (Physical g hg N) = N + 2 ∧
    ∀ u : Physical g hg N, (∀ t ht, physShift (sigmaContinuumOSPackage g hg N) t ht u = u) ↔
      ∃ c : ℂ, u = c • physVacuum (sigmaContinuumOSPackage g hg N)
  w1_local : ∀ γ : ℝ, 1 < γ → ∀ B C : Physical g hg N ≃ₗ[ℂ] Physical g hg N,
    B.conj (hamiltonian g hg N) + C.conj (hamiltonian g hg N) ≠
      ((2 * γ : ℝ) : ℂ) • hamiltonian g hg N
  w2_operator :
    letI := (toPhysical g hg N).finiteDimensional
    IsSelfAdjoint (hamiltonian g hg N) ∧
    ∀ u : Physical g hg N, let P := sigmaContinuumOSPackage g hg N;
      ∃ hu : u ∈ dirichletDom P,
        dirichletEnergy P ⟨u, hu⟩ = (inner ℂ u (hamiltonian g hg N u)).re
  w2_spectrum : ∀ z : ℂ, z ∈ spectrum ℂ (hamiltonian g hg N) ↔
    z = 0 ∨ ∃ k : Fin (N + 1), z = (sigmaModeMass g k.val : ℂ)
  localGap : IsGreatest {d : ℝ | 0 < d ∧ ∀ r ∈ Set.Ioo (0 : ℝ) d,
    (r : ℂ) ∉ spectrum ℂ (hamiltonian g hg N)} (sigmaCasimirMassGap g)
  w3_local : ¬ ∀ x y : SigmaObsSpace N,
    sigmaOSInner (curvatureEnd x) y = sigmaOSInner x (curvatureEnd y)
  os_time : ∀ (m : ℕ) (t : Fin m → ℝ) (x : Fin m → SigmaObsSpace N),
    (∑ i, ∑ j, sigmaOSInner (x i) (sigmaShiftLM g N (t i + t j) (x j))) =
      ((‖∑ i, toPhysical g hg N (sigmaShiftLM g N (t i) (x i))‖ ^ 2 : ℝ) : ℂ)
  os_profile : ∀ (K : ℕ → ℝ → ℝ → ℝ) (c : ℝ),
    (∀ n s t, 0 < s → 0 < t → 0 ≤ K n s s - 2 * K n s t + K n t t) →
    ¬ ∀ s t : ℝ, 0 < s → 0 < t → Filter.Tendsto (fun n => K n s t) Filter.atTop
      (nhds (sigmaTowerCurvatureTwoPoint g (s + t) - c))
  w4_samples : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Wightman.Family V), Wightman.W4 W → ¬ RealizesSampleSquares g N W
  w5_mixed : Wightman.q (spatialShiftVec 1 - 0) < 0 ∧
    ¬ Commute (stressAt g N ⟨spatialShiftVec 1, 1⟩ 0 0) (flatOp ⟨0⟩)
  w6_time : ∀ s a t, 0 < t →
    response g s 0 a t ≤ Real.exp (-t * sigmaCasimirMassGap g) * response g s 0 a 0
  w6_space : Filter.Tendsto (fun r : ℝ => curvatureCorrelator g (spatialShiftVec r) 0)
    Filter.atTop (nhds (pureYMBeta0 g : ℝ))
  fourPoint : ¬ ∃ A : (Fin 4 → SigmaObsSpace N) →ₘₗ[ℂ] ℂ,
    ∀ x : SigmaObsSpace N, (sigmaTowerContinuumOSData g hg N).connectedFourPoint x = A (fun _ => x)
  globalGap : ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω : H} {μ : H → MeasureTheory.Measure ℝ}, Homogenization g Ω μ →
    ∃ m : ℝ, sigmaCasimirMassGap g ≤ m ∧ IsGreatest (admissibleGaps Ω μ) m
  mckayGap :
    (∀ f : McKay.Node → ℝ, (psi ^ 2 / 2) * McKay.piVar f ≤ McKay.dirichletForm f) ∧
    (0 < McKay.piVar (McKay.eigenVec 1) ∧
      McKay.dirichletForm (McKay.eigenVec 1) = (psi ^ 2 / 2) * McKay.piVar (McKay.eigenVec 1)) ∧
    (∀ n : ℕ, McKay.step^[n] (McKay.eigenVec 8) = ((-1 : ℝ) ^ n) • McKay.eigenVec 8) ∧
    (∀ f : McKay.Node → ℝ, Filter.Tendsto (fun n : ℕ => McKay.piVar (McKay.lazyStep^[n] f))
      Filter.atTop (nhds 0))
  coupledGauge :
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ} [NeZero d]
      (E : GaugeEnsemble V d) (x : HomState V d N),
      homInner ((1 : ℂ), 0) x = 0 →
      sigmaCasimirMassGap g * (homInner x x).re ≤ (homInner x (homHam g E N x)).re) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ} [NeZero d]
      (E : GaugeEnsemble V d) (x : HomState V d N), x.1 = 0 → ∀ t : ℝ, 0 ≤ t →
      (homInner x (homShift g E N t x)).re ≤
        ∑ k : Fin (N + 1), Real.exp (-t * sigmaModeMass g k.val) * ‖x.2 k‖ ^ 2) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ} [NeZero d]
      (_E : GaugeEnsemble V d),
      ∃ W : WightmanYangMillsMassGap g, W.massGap = sigmaCasimirMassGap g ∧ 0 < W.massGap) ∧
    (∀ φ : FiberSpace (Fin 4) 1,
      (1 / 4 : ℝ) * ‖φ‖ ^ 2 ≤ (inner ℂ φ (covariantLaplacian frustratedPlaquette φ)).re)
  relativisticBoosts :
    (∀ (γ β : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) (hγpos : 0 < γ),
      let hγ' : γ ^ 2 * (1 - (-β) ^ 2) = 1 := by simpa using hγ
      (continuumBoost g hg N γ β hγ hγpos).conj (continuumHam g N) +
        (continuumBoost g hg N γ (-β) hγ' hγpos).conj (continuumHam g N) =
        ((2 * γ : ℝ) : ℂ) • continuumHam g N) ∧
    (∀ E : ℝ, sigmaCasimirMassGap g ≤ E → ∃ p : SpatialMom, dispersion (sigmaModeMass g 0) p = E) ∧
    (∀ (w : Fin (N + 1) → ℝ), (∀ k, 0 ≤ w k) → ∀ (p : SpatialMom) (t : ℝ), 0 ≤ t →
      mixedRelPropagator g w t p ≤
        Real.exp (-t * sigmaCasimirMassGap g) * mixedRelPropagator g w 0 p)
  klAF :
    (∀ r : ℝ, 0 < r → 0 < klAFKernel g r) ∧
    (∀ (m : ℕ) (t : Fin m → ℝ), (∀ i, 0 < t i) → ∀ c : Fin m → ℂ,
      (∑ i : Fin m, ∑ j : Fin m,
          (starRingEnd ℂ) (c i) * c j * ((klAFKernel g (t i + t j) : ℝ) : ℂ)).im = 0 ∧
      0 ≤ (∑ i : Fin m, ∑ j : Fin m,
          (starRingEnd ℂ) (c i) * c j * ((klAFKernel g (t i + t j) : ℝ) : ℂ)).re) ∧
    (∀ r : ℝ, 1 ≤ r →
      klAFKernel g r ≤ Real.exp (-(r - 1) * sigmaCasimirMassGap g) * klAFKernel g 1) ∧
    Filter.Tendsto (fun r : ℝ => klAFKernel g r) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun r : ℝ => r ^ 8 * (Real.log (1 / r)) ^ 2 * klAFKernel g r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pureYMBeta0 g : ℝ))
  globalWightman :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      {Ω : H} {μ : H → MeasureTheory.Measure ℝ} (_A : Homogenization g Ω μ)
      (T : ℝ → (H →ₗ[ℂ] H)),
      (∀ t > 0, T t Ω = Ω) →
      (∀ t > 0, ∀ x : H, ‖T t x‖ ≤ ‖x‖) →
      (∀ u : H, inner ℂ Ω u = 0 → ∀ t > 0,
        (inner ℂ u (T t u)).re = ∫ E, Real.exp (-t * E) ∂(μ u)) →
      ∃ W : WightmanYangMillsMassGap g, W.massGap = sigmaCasimirMassGap g ∧ 0 < W.massGap
  ym4D_lattice_os :
    (∀ (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ) (h : Site4D L → D.G)
      (F : LatticeGaugeConfig4D L D.G → ℂ),
      ymExpectation4D L D β (fun U => F (gaugeActConfig4D h U)) = ymExpectation4D L D β F) ∧
    (∀ (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ) (n : ℕ) (b : Site4D L)
      (w : Fin n → Site4D L → ℂ),
      ymExpectation4D L D β (fun U => ∏ i : Fin n,
          ∑ x : Site4D L, w i (translateSite4D b x) * ((β * ymSiteActionDensity D x U : ℝ) : ℂ)) =
      ymExpectation4D L D β (fun U => ∏ i : Fin n,
          ∑ x : Site4D L, w i x * ((β * ymSiteActionDensity D x U : ℝ) : ℂ))) ∧
    (∀ (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ) (F : PosTimeObs4D M D),
      (PosTimeObs4D.osInner M D β F F).im = 0 ∧ 0 ≤ (PosTimeObs4D.osInner M D β F F).re) ∧
    (∀ (M : ℕ) [NeZero M] (D : CompactGaugeGroupData) (β : ℝ),
      ‖latticeYMVacuum M D β‖ = 1)
  os_hierarchy_bridge :
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Schwinger.Family V),
      Schwinger.IsInteracting4 S → ¬ Schwinger.IsGaussian4 S) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (S_seq : ℕ → Schwinger.Family V) (S : Schwinger.Family V),
      (∀ (n : ℕ) (v : Fin n → V) (f : Schwinger.Test n),
        Filter.Tendsto (fun k => S_seq k n v f) Filter.atTop (nhds (S n v f))) →
      (∀ k, Schwinger.E0 (S_seq k)) → (∀ k, Schwinger.E2 (S_seq k)) →
      (∀ k, Schwinger.E3 (S_seq k)) →
      Schwinger.E0 S ∧ Schwinger.E2 S ∧ Schwinger.E3 S) ∧
    (∀ {D : CompactGaugeGroupData} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
      (F : Schwinger.YM4DContinuumFrontier D V R_rep L_rep),
      Schwinger.SatisfiesOS R_rep F.S ∧ ¬ Schwinger.IsGaussian4 F.S)
  wightman_reconstruction :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)} {W : Wightman.Family V}
      (hW : Wightman.Satisfies L_rep W),
      Wightman.WordGram W (Wightman.Reconstruction.wightmanWord hW) ∧
      ‖Wightman.Reconstruction.wightmanVacuum hW‖ = 1 ∧
      Dense (Wightman.Reconstruction.wightmanDomain hW : Set (Wightman.Reconstruction.WightmanHilbert hW)) ∧
      (∀ (a : Wightman.Event) (L : Wightman.lorentz),
        Wightman.Reconstruction.poincareRep hW a L (Wightman.Reconstruction.wightmanVacuum hW) =
          Wightman.Reconstruction.wightmanVacuum hW) ∧
      (∀ (n : ℕ) (v : Fin n → V) (f : Fin n → Wightman.Test 1),
        inner ℂ (Wightman.Reconstruction.wightmanVacuum hW)
          (Wightman.Reconstruction.iterFieldVac hW v f : Wightman.Reconstruction.WightmanHilbert hW) =
          W n v (Wightman.Reconstruction.iterTensorTest hW f)) ∧
      (∀ (v w : V) (f g : Wightman.Test 1),
        (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Wightman.q (x 0 - y 0) < 0) →
        ∀ ψ : Wightman.Reconstruction.wightmanDomain hW,
          Wightman.Reconstruction.fieldOp hW v f (Wightman.Reconstruction.fieldOp hW w g ψ) =
          Wightman.Reconstruction.fieldOp hW w g (Wightman.Reconstruction.fieldOp hW v f ψ)) ∧
      (∀ ψ : Wightman.Reconstruction.WightmanHilbert hW,
        (∀ a : Wightman.Event, Wightman.Reconstruction.poincareRep hW a 1 ψ = ψ) →
        ψ = inner ℂ (Wightman.Reconstruction.wightmanVacuum hW) ψ •
          Wightman.Reconstruction.wightmanVacuum hW)
  uv_ir_so4_bridge :
    (∀ (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (β : ℝ) (n : ℕ)
      (x0 : Fin n → Site4D L) (γ : Fin n → List (OrientedStep4D L)),
      (∀ i : Fin n, IsValidPath4D (x0 i) (x0 i) (γ i)) →
      ‖ymExpectation4D L D β (fun U => ∏ i : Fin n, wilsonLoopObs D (γ i) U)‖ ≤ 1) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V))
      (S_seq : ℕ → Schwinger.Family V) (S : Schwinger.Family V),
      (∀ (n : ℕ) (v : Fin n → V) (f : Schwinger.Test n),
        Filter.Tendsto (fun m => S_seq m n v f) Filter.atTop (nhds (S n v f))) →
      (∀ m, Schwinger.E1 R_rep (S_seq m)) → Schwinger.E1 R_rep S) ∧
    (∀ {Λ : Type} (nbrs : Λ → Finset Λ) (C : Λ → Λ → ℝ),
      (∀ x y : Λ, 0 ≤ C x y) → ∀ {β : ℝ}, 0 < β → β < 1 / 36 →
      (∀ x : Λ, (nbrs x).card ≤ 18) → (∀ x y : Λ, y ∈ nbrs x → C x y ≤ 2 * β) →
      ∀ (distToB : Λ → ℕ), (∀ x y : Λ, y ∈ nbrs x → distToB x ≤ distToB y + 1) →
      ∀ (v : Λ → ℝ) {M : ℝ}, 0 ≤ M → (∀ y : Λ, 0 ≤ v y ∧ v y ≤ M) →
      (∀ w : Λ, 0 < distToB w → v w = 0) → ∀ x : Λ,
      0 < -Real.log (36 * β) ∧
      (∑' n : ℕ, dobrushinIter nbrs C n v x) ≤
        (M / (1 - 36 * β)) * Real.exp (-(-Real.log (36 * β)) * (distToB x : ℝ))) ∧
    (∀ {lam : ℝ}, 0 < lam → quarticYMUrsell4 lam < 0)
  os_analytic_continuation :
    DifferentiableOn ℂ (OSAnalytic.klAFWick g) OSAnalytic.rightHalfPlane ∧
    (∀ r : ℝ, OSAnalytic.klAFWick g (r : ℂ) = (klAFKernel g r : ℂ)) ∧
    (∀ f : SchwartzMap ℝ ℂ, Disjoint (tsupport f) (Set.Ici (sigmaCasimirMassGap g)) →
      OSAnalytic.klAFWightmanDist g hg (FourierTransformInv.fourierInv f) = 0) ∧
    (∀ {n : ℕ} (ν : MeasureTheory.Measure (Wightman.Points n)) [ν.HasTemperateGrowth],
      (∀ᵐ p ∂ν, Wightman.allowedMomenta p) →
      ∀ f : Wightman.Test n,
        Disjoint (tsupport f) { p : Wightman.Points n | Wightman.allowedMomenta p } →
        OSAnalytic.temperedSpectralDist ν (FourierTransformInv.fourierInv f) = 0) ∧
    (∀ {n : ℕ} (ν : MeasureTheory.Measure (Wightman.Points n)) [MeasureTheory.IsFiniteMeasure ν],
      (∀ᵐ p ∂ν, Wightman.allowedMomenta p) →
      ∀ (z : Fin n → ℂ), (∀ i, 0 ≤ (z i).re) → ∀ (x : Wightman.Points n) (j₀ : Fin n),
      DifferentiableOn ℂ (fun w : ℂ => OSAnalytic.tubeWickMulti ν (Function.update z j₀ w) x)
        OSAnalytic.rightHalfPlane)
  ym4D_nonabelian_edge :
    (∃ g₁ g₂ : Matrix.specialUnitaryGroup (Fin 2) ℂ, g₁ * g₂ ≠ g₂ * g₁) ∧
    (∀ (L N : ℕ) [NeZero L] [NeZero N], 2 ≤ N → ∀ (β : ℝ) (xSpatial : Fin 3 → ZMod L),
      ymExpectation4D L (specialUnitaryGaugeGroupData N) β
        (NonAbelian4D.polyakovLoop4D L N xSpatial) = 0) ∧
    (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (x : Site4D L) {μ ν : Fin 4}, μ ≠ ν →
      NonAbelian4D.plaqUrsell4 L x μ ν 0 = ((-(1 / 16 : ℝ) : ℝ) : ℂ) ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, |β| < β₀ →
        (NonAbelian4D.plaqUrsell4 L x μ ν β).re < 0 ∧ NonAbelian4D.plaqUrsell4 L x μ ν β ≠ 0) ∧
    (∀ (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) {β E₀ ε : ℝ}, 0 ≤ β → 0 < ε →
      ∀ {A : Set (LatticeGaugeConfig4D L D.G)}, MeasurableSet A →
      (∀ U ∈ A, E₀ ≤ ymAction4D D U) →
      NonAbelian4D.ymProb4D L D β A ≤
        Real.exp (-β * (E₀ - ((16 * L ^ 4 : ℕ) : ℝ) * ε)) *
          ((latticeHaarMeasure4D L D).real A /
            (latticeHaarMeasure4D L D).real (NonAbelian4D.smallFieldRegion L D ε))) ∧
    (∀ (D : CompactGaugeGroupData) {ε : ℝ}, 0 < ε →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ (L : ℕ) [NeZero L] {β : ℝ}, 0 ≤ β →
        -β * ε - c ≤ NonAbelian4D.freeEnergyDensity4D L D β ∧
          NonAbelian4D.freeEnergyDensity4D L D β ≤ 0) ∧
    (∀ (L N : ℕ) [NeZero L] [NeZero N], 2 ≤ L → 2 ≤ N → ∀ {β : ℝ}, 0 ≤ β →
      -(3 / 4 : ℝ) * β ≤ NonAbelian4D.freeEnergyDensity4D L (specialUnitaryGaugeGroupData N) β ∧
      NonAbelian4D.freeEnergyDensity4D L (specialUnitaryGaugeGroupData N) β ≤ 0 ∧
      0 ≤ NonAbelian4D.ymMeanAction4D L (specialUnitaryGaugeGroupData N) β ∧
      NonAbelian4D.ymMeanAction4D L (specialUnitaryGaugeGroupData N) β ≤ 12 * (L ^ 4 : ℝ)) ∧
    (∀ (L : ℕ) [NeZero L] (D : CompactGaugeGroupData),
      ConvexOn ℝ Set.univ (fun β : ℝ => NonAbelian4D.freeEnergyDensity4D L D β) ∧
      ∀ {β₁ β₂ : ℝ}, β₁ ≤ β₂ →
        NonAbelian4D.ymMeanAction4D L D β₂ ≤ NonAbelian4D.ymMeanAction4D L D β₁)
  route_agnostic_frontier :
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
      (F : ContinuumClay.ContinuumClayFrontier g V R_rep L_rep),
      ¬ Schwinger.IsGaussian4 F.S ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1) ∧
    (Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) ContinuumClay.vacFamily ∧
     Wightman.Satisfies (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) ContinuumClay.vacFamily ∧
     (∀ Δ : ℝ, 0 < Δ → ContinuumClay.WightmanHasMassGap ContinuumClay.vacFamily Δ) ∧
     Schwinger.IsGaussian4 ContinuumClay.vacFamily) ∧
    (let S := ContinuumClay.gaussian4DMassiveSchwinger (sigmaCasimirMassGap g) (sigmaCasimirMassGap_pos g hg)
     Schwinger.E0 S ∧ Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧ Schwinger.E3 S ∧
     (∃ f : Wightman.Test 1, 0 < (S 2 (fun _ => 1) (ContinuumClay.schwartzStarTensor f f)).re) ∧
     Schwinger.IsGaussian4 S ∧ ¬ Schwinger.IsInteracting4 S) ∧
    (let W := ContinuumClay.klAFGaussianWightman g hg
     Wightman.W0 W ∧ Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W ∧
     Wightman.W2 W ∧ ContinuumClay.WightmanHasMassGap W (sigmaCasimirMassGap g) ∧ Wightman.W3 W ∧
     (∃ f : Wightman.Test 1, 0 < (W 2 (fun _ => 1) (ContinuumClay.schwartzStarTensor f f)).re) ∧
     Schwinger.IsGaussian4 W ∧ ¬ Schwinger.IsInteracting4 W)
  continuum_nongaussian_and_ym_geometry :
    (let W := ContinuumNonGaussian.compositeSqWightman g hg
     Wightman.W0 W ∧
     Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W ∧
     Wightman.W2 W ∧
     ContinuumClay.WightmanHasMassGap W (2 * sigmaCasimirMassGap g) ∧
     Wightman.W3 W ∧
     (∀ v f, W 1 v f = 0) ∧
     (∃ f : Wightman.Test 1, 0 < (W 2 (fun _ => 1) (ContinuumClay.schwartzStarTensor f f)).re) ∧
     Schwinger.IsInteracting4 W ∧
     ¬ Schwinger.IsGaussian4 W) ∧
    (∀ (f : Fin 4 → Wightman.Test 1) (f4 : Wightman.Test 4)
      (f01 f23 f02 f13 f03 f12 : Wightman.Test 2),
      (∀ x, f4 x = Schwinger.prodTensor4 f x) →
      (∀ x, f01 x = Schwinger.prodTensor2 (f 0) (f 1) x) →
      (∀ x, f23 x = Schwinger.prodTensor2 (f 2) (f 3) x) →
      (∀ x, f02 x = Schwinger.prodTensor2 (f 0) (f 2) x) →
      (∀ x, f13 x = Schwinger.prodTensor2 (f 1) (f 3) x) →
      (∀ x, f03 x = Schwinger.prodTensor2 (f 0) (f 3) x) →
      (∀ x, f12 x = Schwinger.prodTensor2 (f 1) (f 2) x) →
      (∀ (j : Fin 4) (q : Wightman.Points 1),
        ((FourierTransform.fourier (f j)) q).im = 0 ∧
        0 ≤ ((FourierTransform.fourier (f j)) q).re) →
      0 ≤ (Schwinger.ursell4FromValues
        (ContinuumNonGaussian.compositeSqWightman g hg 4 (fun _ => 1) f4)
        (ContinuumNonGaussian.compositeSqWightman g hg 2 (fun _ => 1) f01)
        (ContinuumNonGaussian.compositeSqWightman g hg 2 (fun _ => 1) f23)
        (ContinuumNonGaussian.compositeSqWightman g hg 2 (fun _ => 1) f02)
        (ContinuumNonGaussian.compositeSqWightman g hg 2 (fun _ => 1) f13)
        (ContinuumNonGaussian.compositeSqWightman g hg 2 (fun _ => 1) f03)
        (ContinuumNonGaussian.compositeSqWightman g hg 2 (fun _ => 1) f12)).re) ∧
    (∀ {M : ℕ} (gMap gInv : Wightman.Event → Matrix (Fin M) (Fin M) ℂ),
      ContinuumNonGaussian.MatrixContDiff2 gMap →
      (∀ x, ContinuumNonGaussian.MatrixDiffAt gInv x) →
      (∀ x, gInv x * gMap x = 1) →
      (∀ x, gMap x * gInv x = 1) →
      ∀ (A : ContinuumNonGaussian.Conn4D M),
      (∀ μ x, ContinuumNonGaussian.MatrixDiffAt (A μ) x) →
      ∀ (μ ν : Fin 4) (x : Wightman.Event),
        ContinuumNonGaussian.ymCurvature
          (ContinuumNonGaussian.gaugeTransformConn gMap gInv A) μ ν x =
          gMap x * ContinuumNonGaussian.ymCurvature A μ ν x * gInv x ∧
        Matrix.trace (ContinuumNonGaussian.ymCurvature
          (ContinuumNonGaussian.gaugeTransformConn gMap gInv A) μ ν x *
          ContinuumNonGaussian.ymCurvature
            (ContinuumNonGaussian.gaugeTransformConn gMap gInv A) μ ν x) =
        Matrix.trace (ContinuumNonGaussian.ymCurvature A μ ν x *
          ContinuumNonGaussian.ymCurvature A μ ν x)) ∧
    (∀ {M : ℕ} (A : ContinuumNonGaussian.Conn4D M),
      (∀ μ, ContinuumNonGaussian.MatrixContDiff2 (A μ)) →
      ∀ (lam μ ν : Fin 4) (x : Wightman.Event),
        ContinuumNonGaussian.covDeriv A lam (ContinuumNonGaussian.ymCurvature A μ ν) x +
        ContinuumNonGaussian.covDeriv A μ (ContinuumNonGaussian.ymCurvature A ν lam) x +
        ContinuumNonGaussian.covDeriv A ν (ContinuumNonGaussian.ymCurvature A lam μ) x = 0)
  master_ym_closure : YangMillsMasterClosure.UnifiedSigmaYMArchitecture g hg
  constructive_qft_resummation :
    (∀ {lam : ℝ}, 0 < lam →
      ∃ (r : ℝ) (_hr : 0 < r),
        letI : MeasureTheory.IsFiniteMeasure (ConstructiveQFTResummation.ballMeasure4D r) :=
          ConstructiveQFTResummation.ballMeasure4D_isFinite r
        let S := ConstructiveQFTResummation.nonPerturbativeQuarticField4D lam
          (ConstructiveQFTResummation.ballMeasure4D r)
        Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
        Schwinger.E2 S ∧ Wightman.W4 S ∧
        Schwinger.E3 S ∧ Wightman.W3 S ∧ Wightman.W5 S ∧
        Schwinger.IsInteracting4 S ∧ ¬ Schwinger.IsGaussian4 S) ∧
    (∀ (u : ℕ → ℝ) {R : ℝ}, 0 ≤ R → (∀ k, 0 ≤ u k) →
      (∀ k : ℕ, 1 ≤ k → u k ≤ (Nat.factorial (k - 1) : ℝ) * R ^ k) →
      ∀ n : ℕ, ConstructiveQFTResummation.schwingerFromCumulants u n ≤
        (Nat.factorial n : ℝ) * (2 * R) ^ n) ∧
    (∀ {lamMin lamMax : ℝ}, 0 < lamMin → lamMin ≤ lamMax →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ lam ∈ Set.Icc lamMin lamMax, quarticYMUrsell4 lam ≤ -c₀) ∧
    (∀ (B : ConstructiveQFTResummation.PolymerResummedFrontierBridge g hg),
      let F := B.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1)
  cell_coupled_polymer_4d :
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → Wightman.Event) {κ lam : ℝ},
      0 ≤ κ → 0 ≤ lam →
      (∀ a : ι, κ * ∑ b ∈ Finset.univ.erase a,
        Real.exp (-(sigmaCasimirMassGap g) * ‖z a - z b‖) ≤ 1 / 2) →
      ∀ (μs : ι → MeasureTheory.Measure Wightman.Event) [∀ a, MeasureTheory.IsFiniteMeasure (μs a)],
      (∀ a, MeasureTheory.MeasurePreserving Schwinger.eucReflEvent (μs a) (μs a)) →
      let S := CellCoupledPolymer4D.cellCoupledSchwinger4D
        (CellCoupledPolymer4D.massiveCellMatrix g z κ) lam μs
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E2 S ∧ Wightman.W4 S ∧
      Schwinger.E3 S ∧ Wightman.W3 S ∧ Wightman.W5 S) ∧
    (∀ b : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * ∫ s : ℝ, Real.exp (-(1 / 2 : ℝ) * s ^ 2 + b * s) =
      Real.exp ((1 / 2 : ℝ) * b ^ 2)) ∧
    (∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (z : ι → Wightman.Event) {lam : ℝ}, 0 < lam →
      ∀ (μs : ι → MeasureTheory.Measure Wightman.Event) [∀ a, MeasureTheory.IsFiniteMeasure (μs a)],
      (∀ a : ι, (CellCoupledPolymer4D.piIndexedIntegralCLM μs (fun _ : Fin 1 => a)
        ConstructiveQFTResummation.evenBumpTest).im = 0) →
      (∃ a₀ : ι, (CellCoupledPolymer4D.piIndexedIntegralCLM μs (fun _ : Fin 1 => a₀)
        ConstructiveQFTResummation.evenBumpTest).re ≠ 0) →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 ≤ κ → κ < κ₀ →
        Schwinger.IsInteracting4 (CellCoupledPolymer4D.cellCoupledSchwinger4D
          (CellCoupledPolymer4D.massiveCellMatrix g z κ) lam μs) ∧
        ¬ Schwinger.IsGaussian4 (CellCoupledPolymer4D.cellCoupledSchwinger4D
          (CellCoupledPolymer4D.massiveCellMatrix g z κ) lam μs)) ∧
    (∀ {lam : ℝ}, 0 < lam →
      ∃ C : ℝ, 0 < C ∧ ∀ (z₀ z₁ : Wightman.Event) {κ : ℝ}, 0 ≤ κ → κ ≤ 1 / 2 →
        0 ≤ CellCoupledPolymer4D.cellQuarticExpectation
          (CellCoupledPolymer4D.massiveCellMatrix g ![z₀, z₁] κ) lam (fun x => x 0 * x 1) ∧
        CellCoupledPolymer4D.cellQuarticExpectation
          (CellCoupledPolymer4D.massiveCellMatrix g ![z₀, z₁] κ) lam (fun x => x 0 * x 1) ≤
          C * κ * Real.exp (-(sigmaCasimirMassGap g) * ‖z₀ - z₁‖)) ∧
    (∀ {lam : ℝ}, 0 < lam → ∀ (z₀ z₁ a : Wightman.Event), a ≠ 0 → ∀ {κ : ℝ}, 0 ≤ κ → κ ≤ 1 / 2 →
      Filter.Tendsto (fun t : ℝ =>
        (CellCoupledPolymer4D.cellQuarticExpectation
          (CellCoupledPolymer4D.massiveCellMatrix g ![z₀, z₁ + t • a] κ) lam
          (fun x => x 0 * x 1) : ℂ)) Filter.atTop (nhds 0)) ∧
    (∀ (L : CellCoupledPolymer4D.CellRefinementContinuumLimit g hg),
      let F := L.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1)
  continuum_nonabelian_spectral_4d :
    ((∀ {N : ℕ} (U : Matrix.specialUnitaryGroup (Fin N) ℂ) (A : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
        0 ≤ ContinuumNonAbelianSpectral4D.ymQuarticPotential A ∧
        ContinuumNonAbelianSpectral4D.ymQuarticPotential (fun μ => U.1 * A μ * U.1.conjTranspose) =
          ContinuumNonAbelianSpectral4D.ymQuarticPotential A) ∧
     (∀ {N : ℕ} (R : Matrix (Fin 4) (Fin 4) ℝ), R.transpose * R = 1 →
        ∀ A : Fin 4 → Matrix (Fin N) (Fin N) ℂ,
          ContinuumNonAbelianSpectral4D.ymQuarticPotential
            (ContinuumNonAbelianSpectral4D.o4RotateGauge R A) =
          ContinuumNonAbelianSpectral4D.ymQuarticPotential A) ∧
     (∀ A : Fin 4 → Matrix (Fin 1) (Fin 1) ℂ,
        ContinuumNonAbelianSpectral4D.ymQuarticPotential A = 0) ∧
     (∀ {N : ℕ}, 2 ≤ N → ∃ A : Fin 4 → Matrix (Fin N) (Fin N) ℂ,
        (∀ μ, (A μ).conjTranspose = -A μ ∧ Matrix.trace (A μ) = 0) ∧
        0 < ContinuumNonAbelianSpectral4D.ymQuarticPotential A) ∧
     (∀ A : Fin 4 → Fin 3 → ℝ,
        ContinuumNonAbelianSpectral4D.ymQuarticPotential
          (fun μ => ContinuumNonAbelianSpectral4D.pauliEmbed (A μ)) =
          (1 / 8 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ c : Fin 3,
            (ContinuumNonAbelianSpectral4D.cross3 (A μ) (A ν) c) ^ 2)) ∧
    (ContinuumNonAbelianSpectral4D.commUrsell4 0 = 0 ∧
     Filter.Tendsto (fun lam : ℝ => ContinuumNonAbelianSpectral4D.commUrsell4 lam / lam)
       (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(3 / 2 : ℝ))) ∧
     ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam < lam₀ →
       ContinuumNonAbelianSpectral4D.commUrsell4 lam < 0) ∧
    ((∀ Λ : ℝ, sigmaCasimirMassGap g < Λ →
        0 < ContinuumNonAbelianSpectral4D.ymRunningCoupling g Λ) ∧
     Filter.Tendsto (ContinuumNonAbelianSpectral4D.ymRunningCoupling g) Filter.atTop (nhds 0)) ∧
    (∃ (r : ℝ) (_hr : 0 < r) (lam₀ : ℝ) (_hlam₀ : 0 < lam₀), ∀ lam : ℝ, 0 < lam → lam < lam₀ →
      letI : MeasureTheory.IsFiniteMeasure (ConstructiveQFTResummation.ballMeasure4D r) :=
        ConstructiveQFTResummation.ballMeasure4D_isFinite r
      let S := ContinuumNonAbelianSpectral4D.continuumCommutatorField4D lam
        (ConstructiveQFTResummation.ballMeasure4D r)
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E2 S ∧ Wightman.W4 S ∧
      Schwinger.E3 S ∧ Wightman.W3 S ∧ Wightman.W5 S ∧
      Schwinger.IsInteracting4 S ∧ ¬ Schwinger.IsGaussian4 S) ∧
    (∀ (L : ContinuumNonAbelianSpectral4D.PureContinuumSpectralYMLimit g hg),
      let F := L.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1)
  golden_spectral_continuum_bridge :
    (∀ {α C_n : ℝ}, 0 ≤ C_n → ∀ (p : ℕ → ℤ) (q : ℕ → ℕ),
      (∀ k, 1 ≤ q k) → (∀ k, (q k : ℝ) ≤ phi ^ ((2 - α) * (k : ℝ))) → ∀ k : ℕ,
      C_n * (psi ^ 2) ^ k / |(p k : ℝ) - (q k : ℝ) * phi| ≤
        ((Real.sqrt 5 + 1) * C_n) * phi ^ (-(α * (k : ℝ)))) ∧
    (∀ {K_F c_RP Λ₀ τ : ℝ}, 0 < c_RP → 0 < Λ₀ → 0 < τ →
      Filter.Tendsto (fun m : ℕ => K_F * Real.exp (-(c_RP * Λ₀ ^ 2 * τ ^ 2 * phi ^ (2 * m))))
        Filter.atTop (nhds 0)) ∧
    ((∀ {Λ : ℝ} (m : ℕ) (t : Fin m → ℝ), (∀ i, 0 < t i) → ∀ c : Fin m → ℝ,
        0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j *
          GoldenSpectralBridge.heatKernelAFKernel g Λ (t i + t j)) ∧
     (∀ {Λ₀ t : ℝ}, 0 < Λ₀ → 0 < t →
        Filter.Tendsto (fun m : ℕ => GoldenSpectralBridge.heatKernelAFKernel g (Λ₀ * phi ^ m) t)
          Filter.atTop (nhds (SigmaTower.klAFKernel g t)))) ∧
    (∀ {Λ₀ : ℝ}, sigmaCasimirMassGap g < Λ₀ →
      (∀ m : ℕ, (Λ₀ * phi ^ m) * Real.exp (-((pureYMBeta0 g : ℝ) *
        ContinuumNonAbelianSpectral4D.ymRunningCoupling g (Λ₀ * phi ^ m))⁻¹) =
        sigmaCasimirMassGap g) ∧
      Filter.Tendsto (fun m : ℕ => ContinuumNonAbelianSpectral4D.ymRunningCoupling g (Λ₀ * phi ^ m))
        Filter.atTop (nhds 0)) ∧
    (∀ (R : ℝ) (n : ℕ),
      ConstructiveQFTResummation.schwingerFromCumulants
        (fun k => (Nat.factorial (k - 1) : ℝ) * R ^ k) n =
        (Nat.factorial n : ℝ) * R ^ n) ∧
    (∀ (B : GoldenSpectralBridge.GoldenSpectralContinuumBridge g hg),
      let F := B.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      (∀ (n : ℕ) (f : Wightman.Test n), Filter.Tendsto (fun m => B.W_BRST m f) Filter.atTop (nhds 0)) ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1)
  golden_shell_ym_sequence_4d :
    ((∀ {K : ℕ} (Λ₀ : ℝ) (M m : ℕ) (U H : Matrix (Fin K) (Fin K) ℂ),
        U.conjTranspose * U = 1 →
        GoldenShellYM.heatKernelSpectralPoly (Λ₀ * phi ^ m) M (U * H * U.conjTranspose) =
          GoldenShellYM.heatKernelSpectralPoly (Λ₀ * phi ^ m) M H) ∧
     (∀ {N : ℕ} (A : Fin 4 → Matrix (Fin N) (Fin N) ℂ), (∀ μ, (A μ).conjTranspose = -A μ) →
        ∀ x : Wightman.Event,
          (GoldenShellYM.ymCompositeObs (fun μ _ => A μ) x).re =
            -4 * ContinuumNonAbelianSpectral4D.ymQuarticPotential A) ∧
     (∀ (Λ₀ : ℝ) (r₀ s₀ n : ℕ),
        ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ (m : ℕ) (f : Wightman.Test n),
          ‖GoldenShellYM.goldenW_BRST m f‖ ≤
            C_B * ContinuumNonAbelianSpectral4D.ymRunningCoupling g (Λ₀ * phi ^ m) *
              (Λ₀ * phi ^ m)⁻¹ * Schwinger.osSchwartzNorm r₀ s₀ f)) ∧
    (∀ {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ),
      let S := GoldenShellYM.goldenSpectralYMSequence g hg Λ₀ hΛ₀ m
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧ Schwinger.E3 S ∧
      0 < GoldenShellYM.goldenShellMargin g hg Λ₀ hΛ₀ m ∧
      (Schwinger.ursell4FromValues
        (S 4 (fun _ => 1) GoldenShellYM.goldenBump4)
        (S 2 (fun _ => 1) GoldenShellYM.goldenBump2) (S 2 (fun _ => 1) GoldenShellYM.goldenBump2)
        (S 2 (fun _ => 1) GoldenShellYM.goldenBump2) (S 2 (fun _ => 1) GoldenShellYM.goldenBump2)
        (S 2 (fun _ => 1) GoldenShellYM.goldenBump2) (S 2 (fun _ => 1) GoldenShellYM.goldenBump2)).re =
        -(GoldenShellYM.goldenShellMargin g hg Λ₀ hΛ₀ m) ∧
      Schwinger.IsInteracting4 S ∧ ¬ Schwinger.IsGaussian4 S) ∧
    (∀ {Λ₀ c_P : ℝ} (_hΛ₀ : sigmaCasimirMassGap g < Λ₀) (k : ℕ),
      GoldenShellYM.goldenBetaSpec g Λ₀ (k + 1) =
        GoldenShellYM.goldenBetaSpec g Λ₀ k + sigmaCasimirMassGap g ∧
      Real.exp (-c_P * GoldenShellYM.goldenBetaSpec g Λ₀ k) =
        Real.exp (-c_P * GoldenShellYM.goldenBetaSpec g Λ₀ 0) *
          phi ^ (-(2 * c_P * (pureYMBeta0 g : ℝ) * (k : ℝ))) ∧
      ∀ {N : ℕ} (A : Fin 4 → Matrix (Fin N) (Fin N) ℂ),
        c_P ≤ ContinuumNonAbelianSpectral4D.ymQuarticPotential A →
        Real.exp (-GoldenShellYM.goldenBetaSpec g Λ₀ k *
            ContinuumNonAbelianSpectral4D.ymQuarticPotential A) ≤
          Real.exp (-c_P * GoldenShellYM.goldenBetaSpec g Λ₀ 0) *
            phi ^ (-(2 * c_P * (pureYMBeta0 g : ℝ) * (k : ℝ)))) ∧
    (∀ (R : GoldenShellYM.GoldenShellRGContractionStep g hg),
      let B := R.toGoldenSpectralContinuumBridge
      let F := R.toTrueYMFrontier
      B.β = 1 ∧
      (∀ (n : ℕ) (m : ℕ) (f : Wightman.Test n), B.W_BRST m f = 0) ∧
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1)
  golden_shell_rg_closure :
    ((∀ {Λ : ℝ} (m : ℕ) (t : Fin m → ℝ), (∀ i, 0 < t i) → ∀ c : Fin m → ℝ,
        0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j *
          GoldenSpectralBridge.heatKernelAFKernel g Λ (t i + t j)) ∧
     (∀ {Λ₀ t : ℝ}, 0 < Λ₀ → 0 < t → ∀ k : ℕ,
        0 ≤ GoldenSpectralBridge.heatKernelAFKernel g (Λ₀ * phi ^ (k + 1)) t -
          GoldenSpectralBridge.heatKernelAFKernel g (Λ₀ * phi ^ k) t ∧
        GoldenSpectralBridge.heatKernelAFKernel g (Λ₀ * phi ^ (k + 1)) t -
          GoldenSpectralBridge.heatKernelAFKernel g (Λ₀ * phi ^ k) t ≤
          ((1 - phi ^ (-(2 : ℝ))) / Λ₀ ^ 2) * ((8 / t ^ 2) * SigmaTower.klAFKernel g (t / 2)) *
            phi ^ (-((2 : ℝ) * (k : ℝ))))) ∧
    ((∀ {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (k : ℕ) (v : Fin 2 → ℝ) (f : Wightman.Test 2),
        ‖GoldenShellYM.goldenSpectralYMSequence g hg Λ₀ hΛ₀ (k + 1) 2 v f -
          GoldenShellYM.goldenSpectralYMSequence g hg Λ₀ hΛ₀ k 2 v f‖ ≤
          ‖v 0‖ * ‖v 1‖ * ((1 - phi ^ (-(2 : ℝ))) / Λ₀ ^ 2) *
            (∫ p : Wightman.Event,
              ‖(FourierTransform.fourier f : Wightman.Test 2) (WithLp.toLp 2 ![p, -p])‖
                ∂MeasureTheory.volume) *
            phi ^ (-((2 : ℝ) * (k : ℝ)))) ∧
     (∀ {Λ₀ : ℝ}, sigmaCasimirMassGap g < Λ₀ → ∀ k : ℕ,
        ContinuumNonAbelianSpectral4D.ymRunningCoupling g (Λ₀ * phi ^ k) -
          ContinuumNonAbelianSpectral4D.ymRunningCoupling g (Λ₀ * phi ^ (k + 1)) =
          Real.log phi /
            ((pureYMBeta0 g : ℝ) * Real.log (Λ₀ * phi ^ k / sigmaCasimirMassGap g) *
              Real.log (Λ₀ * phi ^ (k + 1) / sigmaCasimirMassGap g)) ∧
        0 < ContinuumNonAbelianSpectral4D.ymRunningCoupling g (Λ₀ * phi ^ k) -
          ContinuumNonAbelianSpectral4D.ymRunningCoupling g (Λ₀ * phi ^ (k + 1)))) ∧
    ((∀ {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀),
        Filter.Tendsto (fun m : ℕ => GoldenShellYM.goldenShellMargin g hg Λ₀ hΛ₀ m)
          Filter.atTop (nhds 0)) ∧
     (∀ {Λ₀ α : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀), 0 < α →
        let S := GoldenShellRGClosure.goldenTransmutedYMSequence g hg Λ₀ hΛ₀ α
        let c_IR := GoldenShellYM.goldenShellMargin g hg Λ₀ hΛ₀ 0
        0 < c_IR ∧
        (∀ m, (Schwinger.ursell4FromValues
          (S m 4 (fun _ => 1) GoldenShellYM.goldenBump4)
          (S m 2 (fun _ => 1) GoldenShellYM.goldenBump2) (S m 2 (fun _ => 1) GoldenShellYM.goldenBump2)
          (S m 2 (fun _ => 1) GoldenShellYM.goldenBump2) (S m 2 (fun _ => 1) GoldenShellYM.goldenBump2)
          (S m 2 (fun _ => 1) GoldenShellYM.goldenBump2) (S m 2 (fun _ => 1) GoldenShellYM.goldenBump2)).re ≤
          -(3 / 4 : ℝ) * c_IR) ∧
        (∃ B₄ : ℝ, 0 ≤ B₄ ∧ B₄ / (1 - phi ^ (-α)) < c_IR ∧
          ∀ k : ℕ,
            (Schwinger.ursell4FromValues
              (S (k + 1) 4 (fun _ => 1) GoldenShellYM.goldenBump4)
              (S (k + 1) 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S (k + 1) 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S (k + 1) 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S (k + 1) 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S (k + 1) 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S (k + 1) 2 (fun _ => 1) GoldenShellYM.goldenBump2)).re -
            (Schwinger.ursell4FromValues
              (S k 4 (fun _ => 1) GoldenShellYM.goldenBump4)
              (S k 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S k 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S k 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S k 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S k 2 (fun _ => 1) GoldenShellYM.goldenBump2)
              (S k 2 (fun _ => 1) GoldenShellYM.goldenBump2)).re ≤
              B₄ * phi ^ (-(α * (k : ℝ)))))) ∧
    ((∀ R : GoldenShellYM.GoldenShellRGContractionStep g hg,
        let F := R.toTrueYMFrontier
        ¬ Schwinger.IsGaussian4 F.S ∧ ¬ Schwinger.IsGaussian4 F.W ∧
        F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
        F.W ≠ ContinuumClay.vacFamily ∧
        F.W ≠ ContinuumClay.klAFGaussianWightman g hg) ∧
     (∀ D : GoldenShellRGClosure.FullSUNMeasureToRGStep g hg,
        let B := D.rgContraction.toGoldenSpectralContinuumBridge
        let F := D.rgContraction.toTrueYMFrontier
        B.β = 1 ∧ (∀ (n m : ℕ) (f : Wightman.Test n), B.W_BRST m f = 0) ∧
        Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
        0 < F.Δ ∧ ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
        ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1))
  sun_path_integral_4d :
    (∀ {N M : ℕ} {Λ₀ : ℝ}, sigmaCasimirMassGap g < Λ₀ →
      ∀ {E : Fin M → ℝ}, (∀ k, 0 < E k) → ∀ m : ℕ,
        MeasureTheory.Integrable (SUNPathIntegral4D.sunCylinderWeight (N := N) g Λ₀ E m)
          MeasureTheory.volume ∧
        0 < SUNPathIntegral4D.sunCylinderPartition (N := N) g Λ₀ E m ∧
        MeasureTheory.IsProbabilityMeasure
          (SUNPathIntegral4D.sunSpectralCylinderMeasure (N := N) g Λ₀ E m)) ∧
    (∀ {N M : ℕ} (Λ₀ : ℝ) (E : Fin M → ℝ) (m : ℕ),
      (∀ U : Matrix.specialUnitaryGroup (Fin N) ℂ,
        MeasureTheory.MeasurePreserving (SUNPathIntegral4D.sunCylinderAdjointIsometry (M := M) U)
          (SUNPathIntegral4D.sunSpectralCylinderMeasure g Λ₀ E m)
          (SUNPathIntegral4D.sunSpectralCylinderMeasure g Λ₀ E m)) ∧
      (∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.transpose * R = 1),
        MeasureTheory.MeasurePreserving
          (SUNPathIntegral4D.sunCylinderO4Isometry (N := N) (M := M) R hR)
          (SUNPathIntegral4D.sunSpectralCylinderMeasure g Λ₀ E m)
          (SUNPathIntegral4D.sunSpectralCylinderMeasure g Λ₀ E m))) ∧
    (∀ {N M : ℕ} (hN : 2 ≤ N) {Λ₀ : ℝ} (_hΛ₀ : sigmaCasimirMassGap g < Λ₀)
      {E : Fin M → ℝ} (_hE : ∀ k, 0 < E k) (m : ℕ) (r : ℝ),
      letI : MeasureTheory.IsFiniteMeasure (ConstructiveQFTResummation.ballMeasure4D r) :=
        ConstructiveQFTResummation.ballMeasure4D_isFinite r
      let S := SUNPathIntegral4D.sunCylinderCompositeSchwinger (N := N) g Λ₀ E m
        (ConstructiveQFTResummation.ballMeasure4D r)
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧ Schwinger.E3 S ∧
      (∀ (r' : ℕ) (n : Fin r' → ℕ) (c : Fin r' → ℂ),
        let z : ℂ := ∑ i : Fin r', ∑ j : Fin r',
          star (c i) * c j *
            (SUNPathIntegral4D.sunCylinderCompositeMoment (N := N) g Λ₀ E m (n i + n j) : ℂ)
        z.im = 0 ∧ 0 ≤ z.re) ∧
      (∀ u v : ℝ,
        ContinuumNonAbelianSpectral4D.ymQuarticPotential
          (fun μ => SUNPathIntegral4D.suToMat (SUNPathIntegral4D.su2TwoAxisInSUN hN u v μ)) =
          4 * u ^ 2 * v ^ 2) ∧
      (∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam < lam₀ →
        ContinuumNonAbelianSpectral4D.commUrsell4 lam < 0)) ∧
    (∀ {N : ℕ} {hN : 2 ≤ N} (P : SUNPathIntegral4D.SUNPathIntegralContinuumLimit g hg N hN),
      let D := P.toFullSUNMeasureToRGStep
      let B := D.rgContraction.toGoldenSpectralContinuumBridge
      let F := P.toTrueYMFrontier
      B.β = 1 ∧ (∀ (n m : ℕ) (f : Wightman.Test n), B.W_BRST m f = 0) ∧
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1)
  sun_cylinder_thermodynamic_limit :
    ((∀ {N : ℕ} (B : SUNPathIntegral4D.SUNMode4 N),
        ContinuumNonAbelianSpectral4D.ymQuarticPotential
          (fun μ => SUNPathIntegral4D.suToMat (B μ)) ≤ ‖B‖ ^ 4) ∧
     (∀ {N : ℕ} (c : ℝ) (B : SUNPathIntegral4D.SUNMode4 N),
        ContinuumNonAbelianSpectral4D.ymQuarticPotential
          (fun μ => SUNPathIntegral4D.suToMat ((c • B) μ)) =
          c ^ 4 * ContinuumNonAbelianSpectral4D.ymQuarticPotential
            (fun μ => SUNPathIntegral4D.suToMat (B μ)))) ∧
    (∀ {N : ℕ} (_hN : 2 ≤ N) {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ) (r : ℝ),
      letI : MeasureTheory.IsFiniteMeasure (ConstructiveQFTResummation.ballMeasure4D r) :=
        ConstructiveQFTResummation.ballMeasure4D_isFinite r
      let S_cyl_inf :=
        SUNCylinderThermodynamicLimit.sunModeLimitCylinderSchwinger4D (N := N) g hg hΛ₀ m r
      (∀ (n : ℕ) (v : Fin n → ℝ) (f : Wightman.Test n),
        CauchySeq (fun M => SUNPathIntegral4D.sunCylinderCompositeSchwinger (N := N) g Λ₀
            (SUNCylinderThermodynamicLimit.sunSuperExpEigenvalues Λ₀ m M) m
            (ConstructiveQFTResummation.ballMeasure4D r) n v f) ∧
        Filter.Tendsto (fun M => SUNPathIntegral4D.sunCylinderCompositeSchwinger (N := N) g Λ₀
            (SUNCylinderThermodynamicLimit.sunSuperExpEigenvalues Λ₀ m M) m
            (ConstructiveQFTResummation.ballMeasure4D r) n v f)
          Filter.atTop (nhds (S_cyl_inf n v f))) ∧
      Schwinger.E0 S_cyl_inf ∧ Schwinger.E0Prime S_cyl_inf ∧
      Schwinger.E2 S_cyl_inf ∧ Wightman.W4 S_cyl_inf ∧
      Schwinger.E3 S_cyl_inf ∧ Wightman.W3 S_cyl_inf ∧ Wightman.W5 S_cyl_inf) ∧
    (∀ {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ),
      let S_e4 := SUNCylinderThermodynamicLimit.sunModeLimitSchwinger4D g hg Λ₀ hΛ₀ m
      Schwinger.E0 S_e4 ∧ Schwinger.E0Prime S_e4 ∧
      Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S_e4 ∧ Schwinger.E3 S_e4 ∧
      0 < GoldenShellYM.goldenShellMargin g hg Λ₀ hΛ₀ m ∧
      Schwinger.IsInteracting4 S_e4 ∧ ¬ Schwinger.IsGaussian4 S_e4) ∧
    (∀ {N : ℕ} {hN : 2 ≤ N}
      (L : SUNCylinderThermodynamicLimit.SUNShellContinuumLimit g hg N hN),
      let F := L.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1)
  sun_spacetime_field_4d :
    ((∀ {N M : ℕ} (E : ℕ → ℝ) (U : Matrix.specialUnitaryGroup (Fin N) ℂ)
        (A : SUNPathIntegral4D.SUNCylinderConfig N M) (x : Wightman.Event),
        SUNSpacetimeField4D.sunLocalGlueballObs4D
            (fun k : Fin M => SUNSpacetimeField4D.sunGaussianModeProfile E k.val)
            (SUNPathIntegral4D.sunCylinderAdjointIsometry U A) x =
          SUNSpacetimeField4D.sunLocalGlueballObs4D
            (fun k : Fin M => SUNSpacetimeField4D.sunGaussianModeProfile E k.val) A x) ∧
     (∀ {N M : ℕ} (E : ℕ → ℝ) (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.transpose * R = 1)
        (A : SUNPathIntegral4D.SUNCylinderConfig N M) (x : Wightman.Event),
        SUNSpacetimeField4D.sunLocalGlueballObs4D
            (fun k : Fin M => SUNSpacetimeField4D.sunGaussianModeProfile E k.val)
            (SUNPathIntegral4D.sunCylinderO4Isometry R hR A) x =
          SUNSpacetimeField4D.sunLocalGlueballObs4D
            (fun k : Fin M => SUNSpacetimeField4D.sunGaussianModeProfile E k.val) A
            (SUNSpacetimeField4D.o4EventMap R.transpose x)) ∧
     (∀ {N M : ℕ} (E : ℕ → ℝ) (A : SUNPathIntegral4D.SUNCylinderConfig N M) (a x : Wightman.Event),
        SUNSpacetimeField4D.sunLocalGlueballObs4D
            (fun (k : Fin M) (y : Wightman.Event) =>
              SUNSpacetimeField4D.sunGaussianModeProfile E k.val (y - a)) A x =
          SUNSpacetimeField4D.sunLocalGlueballObs4D
            (fun k : Fin M => SUNSpacetimeField4D.sunGaussianModeProfile E k.val) A (x - a)) ∧
     (∀ {N M : ℕ} (A : SUNPathIntegral4D.SUNCylinderConfig N M) (x : Wightman.Event),
        (SUNSpacetimeField4D.sunLocalGlueballObs4D (fun _ _ => 1) A x).re =
          -4 * ContinuumNonAbelianSpectral4D.ymQuarticPotential
            (fun μ => ∑ k : Fin M, SUNPathIntegral4D.suToMat (A (k, μ))))) ∧
    (∀ {N : ℕ} {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ),
      letI : MeasureTheory.IsFiniteMeasure (SUNSpacetimeField4D.sunProfileMeasure4D g) :=
        SUNSpacetimeField4D.sunProfileMeasure4D_isFinite g hg
      let S := SUNSpacetimeField4D.sunSpacetimeProfileCylinderSchwinger4D (N := N) g hg hΛ₀ m
      (∀ (n : ℕ) (v : Fin n → ℝ) (f : Wightman.Test n),
        CauchySeq (fun M => SUNPathIntegral4D.sunCylinderCompositeSchwinger (N := N) g Λ₀
            (SUNCylinderThermodynamicLimit.sunSuperExpEigenvalues Λ₀ m M) m
            (SUNSpacetimeField4D.sunProfileMeasure4D g) n v f) ∧
        Filter.Tendsto (fun M => SUNPathIntegral4D.sunCylinderCompositeSchwinger (N := N) g Λ₀
            (SUNCylinderThermodynamicLimit.sunSuperExpEigenvalues Λ₀ m M) m
            (SUNSpacetimeField4D.sunProfileMeasure4D g) n v f)
          Filter.atTop (nhds (S n v f))) ∧
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E2 S ∧ Wightman.W4 S ∧
      Schwinger.E3 S ∧ Wightman.W3 S ∧ Wightman.W5 S) ∧
    ((∀ {N : ℕ} (hN : 2 ≤ N) {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ),
      let S := SUNSpacetimeField4D.sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ m
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
      Schwinger.E3 S ∧ Schwinger.E4 S ∧
      ContinuumNonAbelianSpectral4D.commUrsell4 (GoldenShellYM.goldenCommCoupling g Λ₀ 0) < 0 ∧
      Schwinger.IsInteracting4 S ∧ ¬ Schwinger.IsGaussian4 S ∧
      (∀ u v : ℝ, ContinuumNonAbelianSpectral4D.ymQuarticPotential
        (fun μ => SUNPathIntegral4D.suToMat (SUNPathIntegral4D.su2TwoAxisInSUN hN u v μ)) =
        4 * u ^ 2 * v ^ 2)) ∧
     (∀ {Λ : ℝ}, sigmaCasimirMassGap g ≤ Λ →
      (Real.pi ^ 2 / 4 * Real.exp (-2)) * Λ ^ 2 ≤
        SUNSpacetimeField4D.heatKernelPosProp g Λ 0)) ∧
    (∀ {N : ℕ} {hN : 2 ≤ N}
      (R : SUNSpacetimeField4D.SUNMultiLoopShellRenormClosure g hg N hN),
      let F := R.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1)
  coupled_sun_spacetime_action_4d :
    (∀ (N : ℕ) (hN : 2 ≤ N),
      IsEmpty (SUNCylinderThermodynamicLimit.SUNShellContinuumLimit g hg N hN) ∧
      IsEmpty (SUNSpacetimeField4D.SUNMultiLoopShellRenormClosure g hg N hN)) ∧
    (∀ {N : ℕ} (_hN : 2 ≤ N) {Λ₀ : ℝ} (hΛ₀ : sigmaCasimirMassGap g < Λ₀),
      let S₀ := SUNSpacetimeField4D.sunSpacetimeShellSchwinger4D g hg Λ₀ hΛ₀ 0
      Schwinger.E0 S₀ ∧ Schwinger.E0Prime S₀ ∧
      Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S₀ ∧
      Schwinger.E3 S₀ ∧ Schwinger.E4 S₀ ∧
      (Schwinger.ursell4FromValues
        (S₀ 4 (fun _ => 1) SUNSpacetimeField4D.posBump4)
        (S₀ 2 (fun _ => 1) SUNSpacetimeField4D.posBump2)
        (S₀ 2 (fun _ => 1) SUNSpacetimeField4D.posBump2)
        (S₀ 2 (fun _ => 1) SUNSpacetimeField4D.posBump2)
        (S₀ 2 (fun _ => 1) SUNSpacetimeField4D.posBump2)
        (S₀ 2 (fun _ => 1) SUNSpacetimeField4D.posBump2)
        (S₀ 2 (fun _ => 1) SUNSpacetimeField4D.posBump2)).re < 0) ∧
    (∀ {N : ℕ} {hN : 2 ≤ N}
      (L : CoupledSUNSpacetimeAction4D.RepairedSUNShellContinuumLimit g hg N hN),
      let F := L.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1) ∧
    (∀ {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (g_ym : ℝ) {ξ : ℝ} (_hξ : 0 < ξ)
      (E : ℕ → ℝ) (hE : ∀ k, 0 < E k),
      let D := CoupledSUNSpacetimeAction4D.sunGaussianModeFamily E hE M
      let E_gf : Fin M → ℝ := fun k => E k.val
      (∀ c : ℝ, ∀ A : SUNPathIntegral4D.SUNCylinderConfig N M,
        CoupledSUNSpacetimeAction4D.coupledYMActionUnit4D D.ψ (c • A) =
          c ^ 2 * CoupledSUNSpacetimeAction4D.coupledYMQ2 D.ψ A +
          c ^ 3 * CoupledSUNSpacetimeAction4D.coupledYMQ3 D.ψ A +
          c ^ 4 * CoupledSUNSpacetimeAction4D.coupledYMQ4 D.ψ A ∧
        0 ≤ CoupledSUNSpacetimeAction4D.coupledYMActionUnit4D D.ψ A) ∧
      Continuous (CoupledSUNSpacetimeAction4D.coupledYMAction4D (N := N) g_ym D.ψ) ∧
      (∃ A₀ A₁ : SUNPathIntegral4D.SUNCylinderConfig N M,
        CoupledSUNSpacetimeAction4D.coupledYMQ4 D.ψ A₀ = 0 ∧
        CoupledSUNSpacetimeAction4D.coupledYMQ4 D.ψ A₁ = 0 ∧
        0 < CoupledSUNSpacetimeAction4D.coupledYMQ4 D.ψ (A₀ + A₁)) ∧
      (∃ A_cub : SUNPathIntegral4D.SUNCylinderConfig N M,
        CoupledSUNSpacetimeAction4D.coupledYMQ3
          (CoupledSUNSpacetimeAction4D.gaussianHermiteModeFamily M).ψ A_cub ≠ 0 ∧
        0 < CoupledSUNSpacetimeAction4D.coupledYMQ3
          (CoupledSUNSpacetimeAction4D.gaussianHermiteModeFamily M).ψ A_cub) ∧
      (0 < CoupledSUNSpacetimeAction4D.coupledSUNPartition4D (N := N) g_ym ξ E_gf D.ψ ∧
       MeasureTheory.IsProbabilityMeasure
         (CoupledSUNSpacetimeAction4D.coupledSUNMeasure4D (N := N) g_ym ξ E_gf D.ψ) ∧
       (∀ U : Matrix.specialUnitaryGroup (Fin N) ℂ,
         MeasureTheory.MeasurePreserving
           (SUNPathIntegral4D.sunCylinderAdjointIsometry (M := M) U)
           (CoupledSUNSpacetimeAction4D.coupledSUNMeasure4D g_ym ξ E_gf D.ψ)
           (CoupledSUNSpacetimeAction4D.coupledSUNMeasure4D g_ym ξ E_gf D.ψ)) ∧
       (∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.transpose * R = 1),
         MeasureTheory.MeasurePreserving
           (SUNPathIntegral4D.sunCylinderO4Isometry (N := N) (M := M) R hR)
           (CoupledSUNSpacetimeAction4D.coupledSUNMeasure4D g_ym ξ E_gf D.ψ)
           (CoupledSUNSpacetimeAction4D.coupledSUNMeasure4D g_ym ξ E_gf D.ψ))) ∧
      (∀ (U : ℝ → Matrix.specialUnitaryGroup (Fin N) ℂ)
         (F : SUNPathIntegral4D.SUNCylinderConfig N M → ℝ) (t : ℝ),
        deriv (fun s : ℝ => ∫ A : SUNPathIntegral4D.SUNCylinderConfig N M,
          F (SUNPathIntegral4D.sunCylinderAdjointIsometry (U s) A)
          ∂(CoupledSUNSpacetimeAction4D.coupledSUNMeasure4D g_ym ξ E_gf D.ψ)) t = 0) ∧
      (let i0 : Fin N := ⟨0, by omega⟩
       let i1 : Fin N := ⟨1, by omega⟩
       let k0 : Fin M := ⟨0, by omega⟩
       let δF : SUNPathIntegral4D.SUNCylinderConfig N M → ℝ := fun A =>
         -2 * Real.exp (-‖A‖ ^ 2) * (SUNPathIntegral4D.suToMat (A (k0, 0)) i0 i1).im
       (∃ A_w : SUNPathIntegral4D.SUNCylinderConfig N M, δF A_w ≠ 0) ∧
       ∫ A : SUNPathIntegral4D.SUNCylinderConfig N M, δF A
         ∂(CoupledSUNSpacetimeAction4D.coupledSUNMeasure4D g_ym ξ E_gf D.ψ) = 0))
  coupled_sun_multiloop_bridge :
    (∀ {N M : ℕ} (_hN : 2 ≤ N) (_hM : 2 ≤ M) (g_ym : ℝ) {ξ : ℝ} (_hξ : 0 < ξ)
      (E : ℕ → ℝ) (hE : ∀ k, 0 < E k),
      let E_gf : Fin M → ℝ := fun k => E k.val
      let D_gauss := CoupledSUNSpacetimeAction4D.sunGaussianModeFamily E hE M
      let D_herm := CoupledSUNSpacetimeAction4D.gaussianHermiteModeFamily M
      let μ_h := CoupledSUNSpacetimeAction4D.coupledSUNMeasure4D (N := N) g_ym ξ E_gf D_herm.ψ
      (3 * (∫ A, CoupledSUNSpacetimeAction4D.coupledYMQ3 D_herm.ψ A ∂μ_h) =
        2 * CoupledSUNMultiLoopBridge.coupledCov μ_h
              (CoupledSUNSpacetimeAction4D.coupledYMQ3 D_herm.ψ)
              (CoupledSUNMultiLoopBridge.coupledQuadAction4D g_ym ξ E_gf D_herm.ψ) +
        3 * (1 / g_ym ^ 2) * CoupledSUNMultiLoopBridge.coupledCov μ_h
              (CoupledSUNSpacetimeAction4D.coupledYMQ3 D_herm.ψ)
              (CoupledSUNSpacetimeAction4D.coupledYMQ3 D_herm.ψ) +
        4 * (1 / g_ym ^ 2) * CoupledSUNMultiLoopBridge.coupledCov μ_h
              (CoupledSUNSpacetimeAction4D.coupledYMQ3 D_herm.ψ)
              (CoupledSUNSpacetimeAction4D.coupledYMQ4 D_herm.ψ)) ∧
      (4 * (∫ A, CoupledSUNSpacetimeAction4D.coupledYMQ4 D_herm.ψ A ∂μ_h) =
        2 * CoupledSUNMultiLoopBridge.coupledCov μ_h
              (CoupledSUNSpacetimeAction4D.coupledYMQ4 D_herm.ψ)
              (CoupledSUNMultiLoopBridge.coupledQuadAction4D g_ym ξ E_gf D_herm.ψ) +
        3 * (1 / g_ym ^ 2) * CoupledSUNMultiLoopBridge.coupledCov μ_h
              (CoupledSUNSpacetimeAction4D.coupledYMQ4 D_herm.ψ)
              (CoupledSUNSpacetimeAction4D.coupledYMQ3 D_herm.ψ) +
        4 * (1 / g_ym ^ 2) * CoupledSUNMultiLoopBridge.coupledCov μ_h
              (CoupledSUNSpacetimeAction4D.coupledYMQ4 D_herm.ψ)
              (CoupledSUNSpacetimeAction4D.coupledYMQ4 D_herm.ψ)) ∧
      (∀ (U : ℝ → Matrix.specialUnitaryGroup (Fin N) ℂ) (P : ℝ → ℝ → ℝ → ℝ) (t : ℝ),
        deriv (fun s : ℝ => ∫ A : SUNPathIntegral4D.SUNCylinderConfig N M,
          P (CoupledSUNSpacetimeAction4D.coupledYMQ2 D_herm.ψ
              (SUNPathIntegral4D.sunCylinderAdjointIsometry (U s) A))
            (CoupledSUNSpacetimeAction4D.coupledYMQ3 D_herm.ψ
              (SUNPathIntegral4D.sunCylinderAdjointIsometry (U s) A))
            (CoupledSUNSpacetimeAction4D.coupledYMQ4 D_herm.ψ
              (SUNPathIntegral4D.sunCylinderAdjointIsometry (U s) A)) ∂μ_h) t = 0) ∧
      0 < ∫ A : SUNPathIntegral4D.SUNCylinderConfig N M,
            CoupledSUNSpacetimeAction4D.coupledYMQ4 D_gauss.ψ A
            ∂(CoupledSUNSpacetimeAction4D.coupledSUNMeasure4D g_ym ξ E_gf D_gauss.ψ) ∧
      0 < ∫ A : SUNPathIntegral4D.SUNCylinderConfig N M,
            (CoupledSUNSpacetimeAction4D.coupledYMQ3 D_herm.ψ A) ^ 2 ∂μ_h) ∧
    (∀ (N M : ℕ) {Λ₀ : ℝ} (_hΛ₀ : sigmaCasimirMassGap g < Λ₀) (m : ℕ),
      let S := CoupledSUNMultiLoopBridge.coupledSUNSchwinger4D N M g hg Λ₀ m
      let μ := CoupledSUNMultiLoopBridge.coupledSUNGoldenMeasure4D N M g hg Λ₀ m
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
      Schwinger.E3 S ∧ Schwinger.E2 S ∧
      Wightman.W4 S ∧ Wightman.W3 S ∧ Wightman.W5 S ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ (U : ℝ → Matrix.specialUnitaryGroup (Fin N) ℂ)
         (F : SUNPathIntegral4D.SUNCylinderConfig N M → ℝ) (t : ℝ),
        deriv (fun s : ℝ => ∫ A : SUNPathIntegral4D.SUNCylinderConfig N M,
          F (SUNPathIntegral4D.sunCylinderAdjointIsometry (U s) A) ∂μ) t = 0) ∧
      (Λ₀ * phi ^ m) * Real.exp (-((pureYMBeta0 g : ℝ) *
        ContinuumNonAbelianSpectral4D.ymRunningCoupling g (Λ₀ * phi ^ m))⁻¹) =
        sigmaCasimirMassGap g) ∧
    (∀ {N : ℕ} {hN : 2 ≤ N}
      (L : CoupledSUNMultiLoopBridge.CoupledSUNMultiLoopLimit g hg N hN),
      let T := L.toTightenedYMFrontier
      let F := L.toTrueYMFrontier
      Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) F.S ∧
      Wightman.Satisfies (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) F.W ∧
      ¬ Schwinger.IsGaussian4 F.S ∧
      ¬ Schwinger.IsGaussian4 F.W ∧
      F.W ≠ ContinuumNonGaussian.compositeSqWightman g hg ∧
      ¬ CoupledSUNSpacetimeAction4D.IsFreeBorchersPoly4 F.W ∧
      0 < F.Δ ∧
      ContinuumClay.WightmanHasMassGap F.W F.Δ ∧
      (Schwinger.ursell4FromValues
        (T.W 4 (fun _ => 1) GoldenShellYM.goldenBump4)
        (T.W 2 (fun _ => 1) GoldenShellYM.goldenBump2)
        (T.W 2 (fun _ => 1) GoldenShellYM.goldenBump2)
        (T.W 2 (fun _ => 1) GoldenShellYM.goldenBump2)
        (T.W 2 (fun _ => 1) GoldenShellYM.goldenBump2)
        (T.W 2 (fun _ => 1) GoldenShellYM.goldenBump2)
        (T.W 2 (fun _ => 1) GoldenShellYM.goldenBump2)).re < 0 ∧
      ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1)
  coupled_sun_multiloop_discharge :
    (sigmaCasimirMassGap g < CoupledSUNMultiLoopDischarge.canonicalIRCutoff g ∧
     0 < CoupledSUNMultiLoopDischarge.canonicalClusterGapRate g ∧
     GoldenShellYM.effectiveContractionRate g 2 1 = 2 ∧
     0 < CoupledSUNMultiLoopDischarge.canonicalU4MarginSF g ∧
     0 < CoupledSUNMultiLoopDischarge.canonicalU4MarginLF g ∧
     (CoupledSUNMultiLoopDischarge.canonicalU4MarginSF g +
        CoupledSUNMultiLoopDischarge.canonicalU4MarginLF g *
          Real.exp (-1 * GoldenShellYM.goldenBetaSpec g
            (CoupledSUNMultiLoopDischarge.canonicalIRCutoff g) 0)) /
        (1 - phi ^ (-(GoldenShellYM.effectiveContractionRate g 2 1))) <
      -ContinuumNonAbelianSpectral4D.commUrsell4
        (GoldenShellYM.goldenCommCoupling g
          (CoupledSUNMultiLoopDischarge.canonicalIRCutoff g) 0) ∧
     (∀ m : ℕ, CoupledSUNMultiLoopDischarge.canonicalGoldenLadder g m *
       Real.exp (-((pureYMBeta0 g : ℝ) *
         ContinuumNonAbelianSpectral4D.ymRunningCoupling g
           (CoupledSUNMultiLoopDischarge.canonicalGoldenLadder g m))⁻¹) =
       sigmaCasimirMassGap g)) ∧
    (∀ {N M : ℕ} (_hN : 2 ≤ N) (_hM : 2 ≤ M) (m : ℕ),
      let μ := CoupledSUNMultiLoopDischarge.canonicalCoupledShellMeasure N M g hg m
      let S := CoupledSUNMultiLoopDischarge.canonicalCoupledShellSchwinger N M g hg m
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ U : Matrix.specialUnitaryGroup (Fin N) ℂ,
        MeasureTheory.MeasurePreserving
          (SUNPathIntegral4D.sunCylinderAdjointIsometry (M := M) U) μ μ) ∧
      (∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (hR : R.transpose * R = 1),
        MeasureTheory.MeasurePreserving
          (SUNPathIntegral4D.sunCylinderO4Isometry (N := N) (M := M) R hR) μ μ) ∧
      Schwinger.E0 S ∧ Schwinger.E0Prime S ∧
      Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
      Schwinger.E3 S ∧ Schwinger.E2 S ∧
      Wightman.W4 S ∧ Wightman.W3 S ∧ Wightman.W5 S ∧
      0 < ∫ A : SUNPathIntegral4D.SUNCylinderConfig N M,
        CoupledSUNSpacetimeAction4D.coupledYMQ4
          (CoupledSUNSpacetimeAction4D.sunGaussianModeFamily
            (SUNSpacetimeField4D.sunModeScale g)
            (SUNSpacetimeField4D.sunModeScale_pos g hg) M).ψ A ∂μ) ∧
    (∀ (N : ℕ) (ν : (n : ℕ) → MeasureTheory.Measure (Wightman.Points n))
      (hν_temp : ∀ n, (ν n).HasTemperateGrowth),
      (∀ m : ℕ, ∀ᵐ p ∂ν (m + 1),
        ContinuumClay.gappedMomenta (sigmaCasimirMassGap g) p) →
      (∀ (m : ℕ) (L : Wightman.lorentz),
        MeasureTheory.MeasurePreserving
          (ContinuumClay.pointsLinEquiv
            (ContinuumClay.lorentzConjParity L⁻¹).val)
          (ν (m + 1)) (ν (m + 1))) →
      (∀ m : ℕ, MeasureTheory.MeasurePreserving
        (fun p : Wightman.Points (m + 1) =>
          -(ContinuumClay.pointsPermEquiv Fin.revPerm p))
        (ν (m + 1)) (ν (m + 1))) →
      letI := hν_temp
      let W := ContinuumNonAbelianSpectral4D.spectralWightman ν
      Wightman.W0 W ∧
      Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W ∧
      Wightman.W2 W ∧ Wightman.W3 W ∧
      ContinuumClay.WightmanHasMassGap W (sigmaCasimirMassGap g) ∧
      (sigmaContinuumWightmanClosure g hg N).massGap = sigmaCasimirMassGap g ∧
      0 < (sigmaContinuumWightmanClosure g hg N).massGap)

theorem sigma_continuum_wightman_facts : SigmaContinuumFacts g hg N where
  core := sigma_shell_binding
  tower := sigma_amplitude_tower_master g hg N
  witness := same_witness g hg N
  scales := anchor_shifts g
  cycle := trace_bindings
  hopf := Spectral.hopf_hierarchy_and_cc_invariants
  e8 := e8_gap
  weights := ⟨McKay.normalized, McKay.stationary⟩
  redistribution := McKay.mean_preserved
  balance := anchor_balance
  transfer := cc_transfer
  cc := cc_all_resolutions g hg
  stress := stress_not_cc g N
  zeroMode := fun t R => fiberModeEnd_zero t R
  w0_local := ⟨physical_finrank g hg N, fixed_iff g hg N⟩
  w1_local := no_opposite_boosts g hg N
  w2_operator := ⟨SigmaTower.selfAdjoint g hg N, form_eq g hg N⟩
  w2_spectrum := spectrum_iff g hg N
  localGap := greatest_gap g hg N
  w3_local := insertion_not_symmetric N
  os_time := time_gram g hg N
  os_profile := no_reflected_limit g hg
  w4_samples := no_W4_sample_squares g hg N
  w5_mixed := ⟨by norm_num [Wightman.q, spatialShiftVec_apply, Spacetime.minkowskiSq],
    mixed_noncommutation g hg N _ _⟩
  w6_time := response_bound g hg
  w6_space := spatial_tail g
  fourPoint := not_diagonal_four_linear g hg N
  globalGap := fun A => A.finite_gap hg
  mckayGap := ⟨McKay.dirichlet_spectral_gap, McKay.dirichlet_gap_sharp,
    fun n => (McKay.raw_bipartite_oscillation n).1, McKay.lazy_variance_tendsto_zero⟩
  coupledGauge :=
    ⟨fun E x hx => homHam_gap g hg E N x hx,
     fun E x hx t ht => homShift_le_local g E N x hx t ht,
     fun E => ⟨homWightman g hg E N, rfl, (homWightman g hg E N).massGap_pos⟩,
     frustrated_plaquette_kinetic_pos⟩
  relativisticBoosts :=
    ⟨fun γ β hγ hγpos => continuum_opposite_boosts g hg N γ β hγ hγpos,
     fun _ hE => spectrum_ray_attained g hg hE,
     fun w hw p t ht => (mixedRelPropagator_os2_and_decay g hg w hw p).2 t ht⟩
  klAF :=
    ⟨fun _ hr => klAFKernel_pos g hg hr,
     fun m t ht c => klAFKernel_os2 g hg m t ht c,
     fun _ hr => klAFKernel_exp_decay g hg hr,
     klAFKernel_tendsto_zero g hg,
     klAFKernel_short_distance_af g hg⟩
  globalWightman := fun A T hvac hcon hrep =>
    ⟨A.toWightman hg T hvac hcon hrep, rfl, (A.toWightman hg T hvac hcon hrep).massGap_pos⟩
  ym4D_lattice_os :=
    ⟨fun L _ D β h F => ymExpectation4D_gauge_invariant L D β h F,
     fun L _ D β n b w => ymLatticeSiteCorr_translate_invariant L D β n b w,
     fun M _ D β F => ym4D_os2_reflection_positive M D β F.fn F.continuous_fn,
     fun M _ D β => latticeYMVacuum_norm_one M D β⟩
  os_hierarchy_bridge :=
    ⟨fun _ hI => Schwinger.not_isGaussian4_of_isInteracting4 hI,
     fun S_seq S hlim hE0 hE2 hE3 =>
       Schwinger.subsequential_limit_preserves_os S_seq S hlim hE0 hE2 hE3,
     fun F => F.satisfiesOS⟩
  wightman_reconstruction := fun hW =>
    ⟨Wightman.Reconstruction.wightman_wordGram hW,
     Wightman.Reconstruction.wightmanVacuum_norm_one hW,
     Wightman.Reconstruction.wightmanDomain_dense hW,
     Wightman.Reconstruction.poincareRep_vacuum hW,
     Wightman.Reconstruction.fieldOp_vacuum_expectation hW,
     Wightman.Reconstruction.fieldOp_microcausal hW,
     fun _ hinv => Wightman.Reconstruction.wightmanVacuum_unique hW hinv⟩
  uv_ir_so4_bridge :=
    ⟨fun L _ D β n x0 γ hcl => wilsonLoop_npoint_uniform_bound L D β n x0 γ hcl,
     fun R_rep S_seq S hlim hE1 => subsequential_limit_preserves_E1 R_rep S_seq S hlim hE1,
     fun nbrs C hC _ hβ0 hβ1 h18 hM distToB hlip v _ hM0 hv hsupp x =>
       let h := ym4D_strong_coupling_dobrushin_gap nbrs C hC hβ0 hβ1 h18 hM distToB hlip v hM0 hv hsupp x
       ⟨h.2.1, h.2.2⟩,
     fun hlam => (quartic_ym_ursell_cumulant_neg hlam).2.2.2.1⟩
  os_analytic_continuation :=
    ⟨OSAnalytic.klAFWick_differentiableOn g hg,
     OSAnalytic.klAFWick_euclidean_eq g,
     OSAnalytic.klAFWightmanDist_W2 g hg,
     fun ν _ hsupp f hdisj => OSAnalytic.temperedSpectralDist_W2 ν hsupp f hdisj,
     fun ν _ hsupp z hz x j₀ => OSAnalytic.tubeWickMulti_differentiableOn_coord ν hsupp z hz x j₀⟩
  ym4D_nonabelian_edge :=
    ⟨NonAbelian4D.su2_nonabelian,
     fun L N _ _ hN β xSp => NonAbelian4D.ym4D_polyakov_loop_vanishes_all_couplings L N hN β xSp,
     fun L _ hL x _ _ hμν =>
       ⟨NonAbelian4D.ym4D_su2_plaquette_ursell4_zero L hL x hμν,
        NonAbelian4D.ym4D_su2_plaquette_ursell4_neg_near_zero L hL x hμν⟩,
     fun L _ D _ _ _ hβ hε _ hA hE₀ =>
       NonAbelian4D.ym4D_large_field_peierls_bound_unconditional L D hβ hε hA hE₀,
     fun D _ hε => NonAbelian4D.freeEnergyDensity4D_uniform_balaban_bounds D hε,
     fun L N _ _ hL hN _ hβ =>
       let hf := NonAbelian4D.ym4D_suN_freeEnergyDensity_jensen_bound L N hL hN hβ
       let hm := NonAbelian4D.ym4D_suN_mean_action_bounds L N hL hN hβ
       ⟨hf.1, hf.2, hm.1, hm.2⟩,
     fun L _ D =>
       ⟨NonAbelian4D.ym4D_freeEnergyDensity_convex L D,
        fun hβ => NonAbelian4D.ym4D_mean_action_antitone L D hβ⟩⟩
  route_agnostic_frontier :=
    ⟨fun F =>
       let h := F.reconstructFullQFT
       ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩,
     ⟨ContinuumClay.vacFamily_satisfiesOS,
      ContinuumClay.vacFamily_wightman_and_gap.1,
      ContinuumClay.vacFamily_wightman_and_gap.2,
      ContinuumClay.vacFamily_isGaussian4.1⟩,
     ContinuumClay.gaussian4DMassiveSchwinger_benchmark (sigmaCasimirMassGap_pos g hg),
     ContinuumClay.klAFGaussianWightman_benchmark g hg⟩
  continuum_nongaussian_and_ym_geometry :=
    ⟨ContinuumNonGaussian.compositeSqWightman_master g hg,
     ContinuumNonGaussian.compositeSqWightman_obstructs_negative_quartic g hg,
     fun gMap gInv hg2 hgInv hinvL hinvR A hA μ ν x =>
       ⟨ContinuumNonGaussian.ymCurvature_gauge_covariant gMap gInv hg2 hgInv hinvL hinvR A hA μ ν x,
        ContinuumNonGaussian.ymActionDensity_gauge_invariant gMap gInv hg2 hgInv hinvL hinvR A hA μ ν x⟩,
     fun A hA2 lam μ ν x => ContinuumNonGaussian.ymBianchi_identity A hA2 lam μ ν x⟩
  master_ym_closure := YangMillsMasterClosure.yang_mills_master_closure g hg
  constructive_qft_resummation :=
    ConstructiveQFTResummation.constructive_qft_resummation_master g hg
  cell_coupled_polymer_4d :=
    CellCoupledPolymer4D.cell_coupled_polymer_4d_master g hg
  continuum_nonabelian_spectral_4d :=
    ContinuumNonAbelianSpectral4D.continuum_nonabelian_spectral_4d_master g hg
  golden_spectral_continuum_bridge :=
    GoldenSpectralBridge.golden_spectral_continuum_bridge_master g hg
  golden_shell_ym_sequence_4d :=
    GoldenShellYM.golden_shell_ym_sequence_4d_master g hg
  golden_shell_rg_closure :=
    GoldenShellRGClosure.golden_shell_rg_closure_master g hg
  sun_path_integral_4d :=
    SUNPathIntegral4D.sun_path_integral_4d_master g hg
  sun_cylinder_thermodynamic_limit :=
    SUNCylinderThermodynamicLimit.sun_cylinder_thermodynamic_limit_master g hg
  sun_spacetime_field_4d :=
    SUNSpacetimeField4D.sun_spacetime_field_4d_master g hg
  coupled_sun_spacetime_action_4d :=
    CoupledSUNSpacetimeAction4D.coupled_sun_spacetime_action_4d_master g hg
  coupled_sun_multiloop_bridge :=
    CoupledSUNMultiLoopBridge.coupled_sun_multiloop_bridge_master g hg
  coupled_sun_multiloop_discharge :=
    let h := CoupledSUNMultiLoopDischarge.coupled_sun_multiloop_discharge_master g hg
    ⟨h.1, h.2.1, h.2.2.1⟩

/-- info: 'PhysicsTree.Gauge.sigma_continuum_wightman_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sigma_continuum_wightman_facts

end PhysicsTree.Gauge
