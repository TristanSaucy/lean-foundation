import PhysicsTree.Gauge.YangMills4DNonAbelianEdge
import PhysicsTree.Gauge.YangMills4DUVIRBridge
import PhysicsTree.Gauge.OSAnalyticContinuation
import PhysicsTree.Gauge.WightmanReconstruction
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Route-Agnostic Clay Continuum Frontier & 4D Massive Källén–Lehmann / Gaussian Benchmarks

Separates the **target** of the Jaffe–Witten Clay Millennium Problem (§4: continuum 4D
non-abelian Yang–Mills existence and mass gap) from any single constructive **route**
(bottom-up Wilson lattice `a → 0` vs. top-down continuum / spectral-action construction),
and supplies explicit, non-vacuous 4D continuum benchmarks proving with machine-checked
precision what the top-down route already achieves and what exact analytical piece remains open.

Proves unconditionally (`0 sorry`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Route-Agnostic Clay Continuum Frontier (`ContinuumClayFrontier`) & Exact Minkowski
   Wightman Mass Gap (`WightmanHasMassGap`)**:
   - Defines `futureMass Δ p := Δ ≤ p 0 ∧ Δ² ≤ q p` and `gappedMomenta Δ p`, proving exact
     `SO⁺(1,3)` Lorentz invariance (`futureMass_lorentz_iff`), forward-cone additivity
     (`futureMass_add`), and `WightmanHasMassGap W Δ → W2 W`.
   - Defines the route-agnostic target `ContinuumClayFrontier g V R_rep L_rep` requiring NO
     lattice sequence `S_seq`, proves **both** routes map directly into it (`ofLatticeFrontier`
     for Route A, `ofTopDownSpectralLimit` for Route B), and proves `reconstructFullQFT`
     and `no_gaussian_in_clay_frontier`.

2. **General `SchwartzMap` Closure Machinery & Benchmark 1 — Exact 4D Vacuum Witness
   (`vacSchwinger_satisfiesOS`, `vacWightman_satisfies`, `vacWightman_hasMassGap`,
   `wightman_axioms_nonvacuous_and_reconstructs`)**:
   - Proves closure of `Test n = 𝓢(Points n, ℂ)` under evaluation at `0`, affine pullbacks,
     reversal+conjugation, permutations, tensor products, and slicing.
   - Proves unconditionally that `vacSchwinger` satisfies ALL 6 OS axioms `SatisfiesOS`
     and `vacWightman` satisfies ALL 7 Wightman axioms `Wightman.Satisfies` plus
     `WightmanHasMassGap` for every `Δ > 0`, while `IsGaussian4 vacSchwinger` (`¬ IsInteracting4`).

3. **Benchmark 2a — Nontrivial 4D Euclidean Massive Gaussian Wick Hierarchy
   (`gaussian4DMassiveSchwinger`, instantiated at `m = Δ_σ(g)`)**:
   - Proves `E0`, continuous `E(4) = ℝ⁴ ⋊ SO(4)` covariance `E1`, full `S_n` symmetry `E3`,
     strict 2-point positivity/non-triviality, AND exact `IsGaussian4` (`¬ IsInteracting4`).

4. **Benchmark 2b — Nontrivial 4D Minkowski Relativistic Källén–Lehmann Asymptotically-Free
   Gaussian Hierarchy (`klAFMeasure4D`, `klAFGaussianWightman g hg`) & Top-Down Missing-Piece Theorem**:
   - Lifts `afSpectralDensity g` to the 4D massive forward hyperboloid, proving exact `SO⁺(1,3)`
     invariance, massive support, `HasTemperateGrowth`, and strict positivity.
   - Proves `W0`, full 4D Poincaré covariance `W1`, exact `W2` and `WightmanHasMassGap` at
     `Δ = sigmaCasimirMassGap g` for ALL `n : ℕ`, exact Hermiticity `W3`, strict 2-point
     positivity, and exact vanishing of all 4-point Ursell cumulants (`U₄ = 0`).
   - Bundles the sharp contrast against 4D non-abelian `SU(2)` lattice `U₄(β) < 0` in
     `topDown_missing_piece_theorem`.
-/

open MeasureTheory BigOperators Filter Topology PhysicsTree.Core
open scoped SchwartzMap FourierTransform PhysicsTree.Gauge.Schwinger PhysicsTree.Gauge.Wightman

namespace PhysicsTree.Gauge.ContinuumClay

noncomputable section

abbrev Event := Wightman.Event
abbrev Points (n : ℕ) := Wightman.Points n
abbrev Test (n : ℕ) := Wightman.Test n

-- =====================================================================
-- 1.  Route-Agnostic Clay Continuum Frontier & Exact Wightman Mass Gap
-- =====================================================================

section RouteAgnosticFrontier

/-- Massive forward hyperboloid `{p ∈ ℝ⁴ | p⁰ ≥ Δ ∧ q(p) ≥ Δ²}` for mass gap `Δ`. -/
def futureMass (Δ : ℝ) (p : Event) : Prop :=
  Δ ≤ p 0 ∧ Δ ^ 2 ≤ Wightman.q p

/-- Exact `SO⁺(1,3)` Lorentz invariance of `futureMass Δ` for `0 < Δ`. -/
theorem futureMass_lorentz_iff {Δ : ℝ} (hΔ : 0 < Δ) (L : Wightman.lorentz) (p : Event) :
    futureMass Δ (L.val p) ↔ futureMass Δ p := by
  have hmem := L.property
  have hq : Wightman.q (L.val p) = Wightman.q p := hmem.2.1 p
  have hf : Wightman.future (L.val p) ↔ Wightman.future p := hmem.2.2 p
  constructor
  · rintro ⟨h0, hqL⟩
    have hqp : Δ ^ 2 ≤ Wightman.q p := by rwa [hq] at hqL
    have hfutL : Wightman.future (L.val p) := ⟨le_trans hΔ.le h0, le_trans (sq_nonneg Δ) hqL⟩
    have hfutp : Wightman.future p := hf.mp hfutL
    have hp0sq : Δ ^ 2 ≤ (p 0) ^ 2 := by
      unfold Wightman.q Spacetime.minkowskiSq at hqp
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    have hp0 : Δ ≤ p 0 := by nlinarith [hfutp.1, hΔ]
    exact ⟨hp0, hqp⟩
  · rintro ⟨h0, hqp⟩
    have hqL : Δ ^ 2 ≤ Wightman.q (L.val p) := by rwa [hq]
    have hfutp : Wightman.future p := ⟨le_trans hΔ.le h0, le_trans (sq_nonneg Δ) hqp⟩
    have hfutL : Wightman.future (L.val p) := hf.mpr hfutp
    have hL0sq : Δ ^ 2 ≤ ((L.val p) 0) ^ 2 := by
      unfold Wightman.q Spacetime.minkowskiSq at hqL
      nlinarith [sq_nonneg ((L.val p) 1), sq_nonneg ((L.val p) 2), sq_nonneg ((L.val p) 3)]
    have hL0 : Δ ≤ (L.val p) 0 := by nlinarith [hfutL.1, hΔ]
    exact ⟨hL0, hqL⟩

/-- Forward-cone Minkowski additivity: the sum of two vectors in `futureMass Δ` (`Δ > 0`)
again lies in `futureMass Δ` (in fact in `futureMass (2 Δ)`). -/
theorem futureMass_add {Δ : ℝ} (hΔ : 0 < Δ) {u v : Event}
    (hu : futureMass Δ u) (hv : futureMass Δ v) :
    futureMass Δ (u + v) := by
  have hu0 : 0 ≤ u 0 := le_trans hΔ.le hu.1
  have hv0 : 0 ≤ v 0 := le_trans hΔ.le hv.1
  have huq : Δ ^ 2 ≤ (u 0) ^ 2 - (u 1) ^ 2 - (u 2) ^ 2 - (u 3) ^ 2 := hu.2
  have hvq : Δ ^ 2 ≤ (v 0) ^ 2 - (v 1) ^ 2 - (v 2) ^ 2 - (v 3) ^ 2 := hv.2
  have hsu : (u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2 ≤ (u 0) ^ 2 := by nlinarith [sq_nonneg Δ]
  have hsv : (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 ≤ (v 0) ^ 2 := by nlinarith [sq_nonneg Δ]
  have hcs : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤
      ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by
    nlinarith [sq_nonneg (u 1 * v 2 - u 2 * v 1),
      sq_nonneg (u 1 * v 3 - u 3 * v 1), sq_nonneg (u 2 * v 3 - u 3 * v 2)]
  have hdot_sq : (u 1 * v 1 + u 2 * v 2 + u 3 * v 3) ^ 2 ≤ (u 0 * v 0) ^ 2 := by
    have hmul : ((u 1) ^ 2 + (u 2) ^ 2 + (u 3) ^ 2) * ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) ≤
        (u 0) ^ 2 * (v 0) ^ 2 :=
      mul_le_mul hsu hsv (by positivity) (by positivity)
    linarith [show (u 0) ^ 2 * (v 0) ^ 2 = (u 0 * v 0) ^ 2 by ring]
  have hdot : u 1 * v 1 + u 2 * v 2 + u 3 * v 3 ≤ u 0 * v 0 := by
    nlinarith [mul_nonneg hu0 hv0]
  refine ⟨?_, ?_⟩
  · change Δ ≤ u 0 + v 0
    linarith [hu.1, hv.1]
  · change Δ ^ 2 ≤ (u 0 + v 0) ^ 2 - (u 1 + v 1) ^ 2 - (u 2 + v 2) ^ 2 - (u 3 + v 3) ^ 2
    nlinarith [sq_nonneg Δ]

/-- Momentum support region for a relativistic Wightman theory with strict mass gap `Δ > 0`:
total momentum vanishes and every ordered partial sum lies in `{0} ∪ futureMass Δ`. -/
def gappedMomenta (Δ : ℝ) {n : ℕ} (p : Points n) : Prop :=
  (∑ i, p i) = 0 ∧ ∀ j : Fin n,
    (∑ i ∈ Finset.Iic j, p i) = 0 ∨ futureMass Δ (∑ i ∈ Finset.Iic j, p i)

theorem gappedMomenta_zero {Δ : ℝ} {n : ℕ} : gappedMomenta Δ (0 : Points n) :=
  ⟨by simp, fun _ => Or.inl (by simp)⟩

theorem gappedMomenta_subset_allowedMomenta {Δ : ℝ} (hΔ : 0 < Δ) {n : ℕ} {p : Points n}
    (hp : gappedMomenta Δ p) : Wightman.allowedMomenta p := by
  refine ⟨hp.1, fun j => ?_⟩
  rcases hp.2 j with h0 | hm
  · rw [h0]
    refine ⟨le_rfl, ?_⟩
    simp [Wightman.q, Spacetime.minkowskiSq]
  · exact ⟨le_trans hΔ.le hm.1, le_trans (sq_nonneg Δ) hm.2⟩

/-- **Exact Minkowski Wightman Mass Gap (`WightmanHasMassGap W Δ`)**:
`Δ > 0` and every `n`-point Wightman distribution vanishes on Fourier tests supported
outside `{0} ∪ {p | p⁰ ≥ Δ ∧ q(p) ≥ Δ²}` in ordered partial-sum momentum variables. -/
def WightmanHasMassGap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (W : Wightman.Family V) (Δ : ℝ) : Prop :=
  0 < Δ ∧ ∀ (n : ℕ) (v : Fin n → V) (f : Test n),
    Disjoint (tsupport f) { p : Points n | gappedMomenta Δ p } → W n v (𝓕⁻ f) = 0

/-- Every Wightman family obeying `WightmanHasMassGap W Δ` automatically obeys `Wightman.W2 W`. -/
theorem WightmanHasMassGap.toW2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Wightman.Family V} {Δ : ℝ} (hgap : WightmanHasMassGap W Δ) :
    Wightman.W2 W := by
  intro n v f hdisj
  refine hgap.2 n v f ?_
  exact hdisj.mono_right fun p hp => gappedMomenta_subset_allowedMomenta hgap.1 hp

/-- **Route-Agnostic Clay Continuum Frontier (`ContinuumClayFrontier`)**:
pure continuum statement of the Jaffe–Witten Clay target for a compact simple Lie algebra `g`,
completely decoupled from ANY particular constructive route (neither requiring a Wilson lattice
sequence `S_seq` nor restricting to a specific cutoff scheme).

Both the bottom-up Wilson lattice route (`ofLatticeFrontier`) and the top-down continuum /
spectral-action route (`ofTopDownSpectralLimit`) reduce directly to inhabiting this structure. -/
structure ContinuumClayFrontier (g : CartanFamily)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V))
    (L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)) where
  hg : isValidCompactSimple g
  S : Schwinger.Family V
  os : Schwinger.SatisfiesOS R_rep S
  interacting : Schwinger.IsInteracting4 S
  W : Wightman.Family V
  wightman : Wightman.Satisfies L_rep W
  Δ : ℝ
  mass_gap : WightmanHasMassGap W Δ
  ym_gap_record : WightmanYangMillsMassGap g
  gap_eq : ym_gap_record.massGap = Δ

/-- **Route A Reduction (Bottom-Up Wilson Lattice / Seiler Limit → Route-Agnostic Frontier)**. -/
def ContinuumClayFrontier.ofLatticeFrontier {g : CartanFamily} (hg : isValidCompactSimple g)
    {D : CompactGaugeGroupData} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
    (F : Schwinger.YM4DContinuumFrontier D V R_rep L_rep)
    {Δ : ℝ} (hgap : WightmanHasMassGap F.W Δ)
    (ymGap : WightmanYangMillsMassGap g) (hym : ymGap.massGap = Δ) :
    ContinuumClayFrontier g V R_rep L_rep where
  hg := hg
  S := F.S
  os := F.satisfiesOS.1
  interacting := F.cont_interacting
  W := F.W
  wightman := F.cont_wightman
  Δ := Δ
  mass_gap := hgap
  ym_gap_record := ymGap
  gap_eq := hym

/-- **Route B Reduction (Top-Down Continuum / Spectral-Action Limit → Route-Agnostic Frontier)**:
any continuous `E(4)`-covariant continuum family `S_seq` (with NO lattice `lat_E2`, only
asymptotically vanishing reflection-positivity defect `ε_m → 0`) converging to a non-Gaussian
limit with `E0'`, `E4`, Wightman continuation `W0–W6`, and `WightmanHasMassGap` directly
inhabits `ContinuumClayFrontier`. -/
def ContinuumClayFrontier.ofTopDownSpectralLimit {g : CartanFamily} (hg : isValidCompactSimple g)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
    (S_seq : ℕ → Schwinger.Family V) (S : Schwinger.Family V)
    (hlim : ∀ (n : ℕ) (v : Fin n → V) (f : Test n),
      Tendsto (fun m => S_seq m n v f) atTop (nhds (S n v f)))
    (hE0 : ∀ m, Schwinger.E0 (S_seq m))
    (hE1 : ∀ m, Schwinger.E1 R_rep (S_seq m))
    (hE3 : ∀ m, Schwinger.E3 (S_seq m))
    (hRP_asymp : ∀ (r : ℕ) (n : Fin r → ℕ) (v : (i : Fin r) → Fin (n i) → V)
      (f : (i : Fin r) → Test (n i)),
      (∀ i, Schwinger.posTimeSupport (f i)) →
      ∃ (k : (i j : Fin r) → Test (n i + n j)) (ε : ℕ → ℝ),
        (∀ i j x, k i j x = Schwinger.thetaStarTensor (f i) (f j) x) ∧
        Tendsto ε atTop (nhds 0) ∧
        ∀ m,
          let z := ∑ i, ∑ j, S_seq m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j)
          |z.im| ≤ ε m ∧ -ε m ≤ z.re)
    (hE0' : Schwinger.E0Prime S)
    (hE4 : Schwinger.E4 S)
    (hInt : Schwinger.IsInteracting4 S)
    (W : Wightman.Family V) (hW : Wightman.Satisfies L_rep W)
    {Δ : ℝ} (hgap : WightmanHasMassGap W Δ)
    (ymGap : WightmanYangMillsMassGap g) (hym : ymGap.massGap = Δ) :
    ContinuumClayFrontier g V R_rep L_rep :=
  let ⟨hS0, hS1, hS2, hS3⟩ :=
    spectral_subsequential_limit_preserves_E0_E1_E2_E3 R_rep S_seq S hlim hE0 hE1 hE3 hRP_asymp
  { hg := hg
    S := S
    os := ⟨hS0, hE0', hS1, hS2, hS3, hE4⟩
    interacting := hInt
    W := W
    wightman := hW
    Δ := Δ
    mass_gap := hgap
    ym_gap_record := ymGap
    gap_eq := hym }

/-- **Unified QFT Reconstruction from `ContinuumClayFrontier`**. -/
theorem ContinuumClayFrontier.reconstructFullQFT {g : CartanFamily}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
    (F : ContinuumClayFrontier g V R_rep L_rep) :
    Schwinger.SatisfiesOS R_rep F.S ∧
    ¬ Schwinger.IsGaussian4 F.S ∧
    WightmanHasMassGap F.W F.Δ ∧
    Wightman.WordGram F.W (Wightman.Reconstruction.wightmanWord F.wightman) ∧
    ‖Wightman.Reconstruction.wightmanVacuum F.wightman‖ = 1 ∧
    Dense (Wightman.Reconstruction.wightmanDomain F.wightman :
      Set (Wightman.Reconstruction.WightmanHilbert F.wightman)) ∧
    (∀ (a : Event) (L : Wightman.lorentz),
      Wightman.Reconstruction.poincareRep F.wightman a L
        (Wightman.Reconstruction.wightmanVacuum F.wightman) =
      Wightman.Reconstruction.wightmanVacuum F.wightman) ∧
    (∀ (v w : V) (f₁ f₂ : Test 1),
      (∀ x ∈ tsupport f₁, ∀ y ∈ tsupport f₂, Wightman.q (x 0 - y 0) < 0) →
      ∀ ψ : Wightman.Reconstruction.wightmanDomain F.wightman,
        Wightman.Reconstruction.fieldOp F.wightman v f₁
          (Wightman.Reconstruction.fieldOp F.wightman w f₂ ψ) =
        Wightman.Reconstruction.fieldOp F.wightman w f₂
          (Wightman.Reconstruction.fieldOp F.wightman v f₁ ψ)) ∧
    (∀ ψ : Wightman.Reconstruction.WightmanHilbert F.wightman,
      (∀ a : Event, Wightman.Reconstruction.poincareRep F.wightman a 1 ψ = ψ) →
      ψ = inner ℂ (Wightman.Reconstruction.wightmanVacuum F.wightman) ψ •
        Wightman.Reconstruction.wightmanVacuum F.wightman) :=
  ⟨F.os,
   Schwinger.not_isGaussian4_of_isInteracting4 F.interacting,
   F.mass_gap,
   Wightman.Reconstruction.wightman_wordGram F.wightman,
   Wightman.Reconstruction.wightmanVacuum_norm_one F.wightman,
   Wightman.Reconstruction.wightmanDomain_dense F.wightman,
   Wightman.Reconstruction.poincareRep_vacuum F.wightman,
   Wightman.Reconstruction.fieldOp_microcausal F.wightman,
   fun _ hinv => Wightman.Reconstruction.wightmanVacuum_unique F.wightman hinv⟩

/-- **Exact Gaussian Obstruction**: NO Gaussian/Wick-factorized hierarchy (`IsGaussian4`) can ever
inhabit `ContinuumClayFrontier`. -/
theorem no_gaussian_in_clay_frontier {g : CartanFamily}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
    (F : ContinuumClayFrontier g V R_rep L_rep) :
    ¬ Schwinger.IsGaussian4 F.S :=
  Schwinger.not_isGaussian4_of_isInteracting4 F.interacting

end RouteAgnosticFrontier

-- =====================================================================
-- 2.  General `SchwartzMap` Closure Machinery & Benchmark 1 (4D Vacuum Witness)
-- =====================================================================

section SchwartzClosureAndVacuum

/-- Continuous linear evaluation `f ↦ f 0` on `Test 0`. -/
def schwartzEval0 : Test 0 →L[ℂ] ℂ :=
  SchwartzMap.integralCLM ℂ (Measure.dirac (0 : Points 0))

theorem schwartzEval0_apply (f : Test 0) : schwartzEval0 f = f 0 := by
  unfold schwartzEval0
  rw [SchwartzMap.integralCLM_apply]
  exact integral_dirac (a := (0 : Points 0)) (f := ⇑f)

/-- Coordinatewise linear equivalence on `Points n` induced by `A : Event ≃ₗ[ℝ] Event`. -/
def pointsLinEquiv {n : ℕ} (A : Event ≃ₗ[ℝ] Event) : Points n ≃ₗ[ℝ] Points n where
  toFun := fun x => WithLp.toLp 2 (fun i => A (x i))
  invFun := fun x => WithLp.toLp 2 (fun i => A.symm (x i))
  map_add' := fun x y => PiLp.ext fun i => A.map_add (x i) (y i)
  map_smul' := fun c x => PiLp.ext fun i => A.map_smul c (x i)
  left_inv := fun x => PiLp.ext fun i => A.symm_apply_apply (x i)
  right_inv := fun x => PiLp.ext fun i => A.apply_symm_apply (x i)

/-- Coordinate permutation linear equivalence on `Points n` induced by `σ : Equiv.Perm (Fin n)`. -/
def pointsPermEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Points n ≃ₗ[ℝ] Points n where
  toFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ)
  invFun := fun x => WithLp.toLp 2 (x.ofLp ∘ σ.symm)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  left_inv := fun x => PiLp.ext fun i => by change x (σ (σ.symm i)) = x i; simp
  right_inv := fun x => PiLp.ext fun i => by change x (σ.symm (σ i)) = x i; simp

/-- Euclidean time reflection linear equivalence on `Event`. -/
def eucReflLinEquiv : Event ≃ₗ[ℝ] Event where
  toFun := Schwinger.eucReflEvent
  invFun := Schwinger.eucReflEvent
  map_add' := fun x y => by
    ext μ; unfold Schwinger.eucReflEvent
    by_cases h : μ = 0
    · subst h; simp; ring
    · simp [h]
  map_smul' := fun c x => by
    ext μ; unfold Schwinger.eucReflEvent
    by_cases h : μ = 0
    · subst h; simp
    · simp [h]
  left_inv := Schwinger.eucReflEvent_involutive
  right_inv := Schwinger.eucReflEvent_involutive

/-- Affine pullback `x ↦ f (toLp 2 (fun i => A (x i - a)))` on `Test n`. -/
def schwartzAffinePullback {n : ℕ} (A : Event ≃ₗ[ℝ] Event) (a : Event) (f : Test n) : Test n :=
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (pointsLinEquiv A).toContinuousLinearEquiv f
  SchwartzMap.compSubConstCLM ℂ (WithLp.toLp 2 (fun _ : Fin n => a)) g

theorem schwartzAffinePullback_apply {n : ℕ} (A : Event ≃ₗ[ℝ] Event) (a : Event)
    (f : Test n) (x : Points n) :
    schwartzAffinePullback A a f x = f (WithLp.toLp 2 (fun i => A (x i - a))) := by
  unfold schwartzAffinePullback
  simp only [SchwartzMap.compSubConstCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  exact congrArg (⇑f) (PiLp.ext fun _ => rfl)

/-- Permutation pullback `x ↦ f (toLp 2 (x.ofLp ∘ σ))` on `Test n`. -/
def schwartzPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Test n) : Test n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (pointsPermEquiv σ).toContinuousLinearEquiv f

theorem schwartzPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Test n) (x : Points n) :
    schwartzPerm σ f x = f (WithLp.toLp 2 (x.ofLp ∘ σ)) := rfl

/-- Complex conjugation `x ↦ star (f x)` on `Test n`. -/
def schwartzConj {n : ℕ} (f : Test n) : Test n :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap f

theorem schwartzConj_apply {n : ℕ} (f : Test n) (x : Points n) :
    schwartzConj f x = star (f x) := rfl

/-- Reversal + complex conjugation `x ↦ star (f (toLp 2 (x.ofLp ∘ Fin.rev)))` on `Test n`. -/
def schwartzRevStar {n : ℕ} (f : Test n) : Test n :=
  schwartzConj (schwartzPerm Fin.revPerm f)

theorem schwartzRevStar_apply {n : ℕ} (f : Test n) (x : Points n) :
    schwartzRevStar f x = star (f (WithLp.toLp 2 (x.ofLp ∘ Fin.rev))) := rfl

/-- Euclidean time-reflection + reversal + conjugation `x ↦ star (f (toLp 2 (fun i => θ (x (rev i)))))`. -/
def schwartzThetaRevStar {n : ℕ} (f : Test n) : Test n :=
  schwartzConj (schwartzPerm Fin.revPerm
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (pointsLinEquiv eucReflLinEquiv).toContinuousLinearEquiv f))

theorem schwartzThetaRevStar_apply {n : ℕ} (f : Test n) (x : Points n) :
    schwartzThetaRevStar f x =
      star (f (WithLp.toLp 2 (fun i => Schwinger.eucReflEvent (x (Fin.rev i))))) := rfl

/-- Continuous linear projection onto the first `m` points of `Points (m + n)`. -/
def projFirstCLM (m n : ℕ) : Points (m + n) →L[ℝ] Points m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => x (Fin.castAdd n i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Continuous linear projection onto the last `n` points of `Points (m + n)`. -/
def projLastCLM (m n : ℕ) : Points (m + n) →L[ℝ] Points n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun j => x (Fin.natAdd m j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem norm_le_projFirst_add_projLast (m n : ℕ) (x : Points (m + n)) :
    ‖x‖ ≤ ‖projFirstCLM m n x‖ + ‖projLastCLM m n x‖ := by
  have hsq : ‖x‖ ^ 2 = ‖projFirstCLM m n x‖ ^ 2 + ‖projLastCLM m n x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Fin.sum_univ_add fun k : Fin (m + n) => ‖x k‖ ^ 2
  nlinarith [norm_nonneg x, norm_nonneg (projFirstCLM m n x), norm_nonneg (projLastCLM m n x)]

/-- Tensor product `f ⊗ g : Test (m + n)` of two Schwartz tests `f : Test m`, `g : Test n`. -/
def schwartzProdTensor {m n : ℕ} (f : Test m) (g : Test n) : Test (m + n) :=
  SchwartzMap.mk
    (fun x : Points (m + n) => f (projFirstCLM m n x) * g (projLastCLM m n x))
    ((f.smooth'.comp (projFirstCLM m n).contDiff).mul
      (g.smooth'.comp (projLastCLM m n).contDiff))
    (by
      intro k d
      let F : Points (m + n) → ℂ := fun x => f (projFirstCLM m n x)
      let G : Points (m + n) → ℂ := fun x => g (projLastCLM m n x)
      have hFsm : ContDiff ℝ (↑(⊤ : ℕ∞)) F := f.smooth'.comp (projFirstCLM m n).contDiff
      have hGsm : ContDiff ℝ (↑(⊤ : ℕ∞)) G := g.smooth'.comp (projLastCLM m n).contDiff
      have hF_bd (a b : ℕ) : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ x : Points (m + n),
          ‖projFirstCLM m n x‖ ^ a * ‖iteratedFDeriv ℝ b F x‖ ≤ Cf := by
        obtain ⟨C₀, hC₀⟩ := f.decay' a b
        refine ⟨max C₀ 0 * ‖projFirstCLM m n‖ ^ b, by positivity, fun x => ?_⟩
        have hcomp := (projFirstCLM m n).iteratedFDeriv_comp_right f.smooth' x (i := b) (by simp)
        have hnorm : ‖iteratedFDeriv ℝ b F x‖ ≤
            ‖iteratedFDeriv ℝ b f.toFun (projFirstCLM m n x)‖ * ‖projFirstCLM m n‖ ^ b := by
          change ‖iteratedFDeriv ℝ b (f.toFun ∘ ⇑(projFirstCLM m n)) x‖ ≤ _
          rw [hcomp]
          have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
            (iteratedFDeriv ℝ b f.toFun (projFirstCLM m n x)) (fun _ : Fin b => projFirstCLM m n)
          simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle
        calc
          ‖projFirstCLM m n x‖ ^ a * ‖iteratedFDeriv ℝ b F x‖
              ≤ ‖projFirstCLM m n x‖ ^ a *
                  (‖iteratedFDeriv ℝ b f.toFun (projFirstCLM m n x)‖ * ‖projFirstCLM m n‖ ^ b) :=
                mul_le_mul_of_nonneg_left hnorm (pow_nonneg (norm_nonneg _) _)
          _ = (‖projFirstCLM m n x‖ ^ a * ‖iteratedFDeriv ℝ b f.toFun (projFirstCLM m n x)‖) *
                ‖projFirstCLM m n‖ ^ b := by ring
          _ ≤ max C₀ 0 * ‖projFirstCLM m n‖ ^ b :=
                mul_le_mul_of_nonneg_right ((hC₀ _).trans (le_max_left _ _))
                  (pow_nonneg (norm_nonneg _) _)
      have hG_bd (a b : ℕ) : ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ x : Points (m + n),
          ‖projLastCLM m n x‖ ^ a * ‖iteratedFDeriv ℝ b G x‖ ≤ Cg := by
        obtain ⟨C₀, hC₀⟩ := g.decay' a b
        refine ⟨max C₀ 0 * ‖projLastCLM m n‖ ^ b, by positivity, fun x => ?_⟩
        have hcomp := (projLastCLM m n).iteratedFDeriv_comp_right g.smooth' x (i := b) (by simp)
        have hnorm : ‖iteratedFDeriv ℝ b G x‖ ≤
            ‖iteratedFDeriv ℝ b g.toFun (projLastCLM m n x)‖ * ‖projLastCLM m n‖ ^ b := by
          change ‖iteratedFDeriv ℝ b (g.toFun ∘ ⇑(projLastCLM m n)) x‖ ≤ _
          rw [hcomp]
          have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
            (iteratedFDeriv ℝ b g.toFun (projLastCLM m n x)) (fun _ : Fin b => projLastCLM m n)
          simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle
        calc
          ‖projLastCLM m n x‖ ^ a * ‖iteratedFDeriv ℝ b G x‖
              ≤ ‖projLastCLM m n x‖ ^ a *
                  (‖iteratedFDeriv ℝ b g.toFun (projLastCLM m n x)‖ * ‖projLastCLM m n‖ ^ b) :=
                mul_le_mul_of_nonneg_left hnorm (pow_nonneg (norm_nonneg _) _)
          _ = (‖projLastCLM m n x‖ ^ a * ‖iteratedFDeriv ℝ b g.toFun (projLastCLM m n x)‖) *
                ‖projLastCLM m n‖ ^ b := by ring
          _ ≤ max C₀ 0 * ‖projLastCLM m n‖ ^ b :=
                mul_le_mul_of_nonneg_right ((hC₀ _).trans (le_max_left _ _))
                  (pow_nonneg (norm_nonneg _) _)
      choose Cf hCf0 hCf using hF_bd
      choose Cg hCg0 hCg using hG_bd
      refine ⟨∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (d + 1),
          (k.choose j : ℝ) * (d.choose i : ℝ) * Cf j i * Cg (k - j) (d - i), fun x => ?_⟩
      have hpow : ‖x‖ ^ k ≤
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * ‖projFirstCLM m n x‖ ^ j * ‖projLastCLM m n x‖ ^ (k - j) := by
        calc
          ‖x‖ ^ k ≤ (‖projFirstCLM m n x‖ + ‖projLastCLM m n x‖) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_le_projFirst_add_projLast m n x) k
          _ = ∑ j ∈ Finset.range (k + 1),
                ‖projFirstCLM m n x‖ ^ j * ‖projLastCLM m n x‖ ^ (k - j) * (k.choose j : ℝ) :=
              add_pow _ _ _
          _ = ∑ j ∈ Finset.range (k + 1),
                (k.choose j : ℝ) * ‖projFirstCLM m n x‖ ^ j * ‖projLastCLM m n x‖ ^ (k - j) :=
              Finset.sum_congr rfl fun j _ => by ring
      have hleib : ‖iteratedFDeriv ℝ d (fun y => F y * G y) x‖ ≤
          ∑ i ∈ Finset.range (d + 1),
            (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i F x‖ * ‖iteratedFDeriv ℝ (d - i) G x‖ :=
        norm_iteratedFDeriv_mul_le hFsm hGsm x (by simp)
      have hmul : ‖x‖ ^ k * ‖iteratedFDeriv ℝ d (fun y => F y * G y) x‖ ≤
          (∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * ‖projFirstCLM m n x‖ ^ j * ‖projLastCLM m n x‖ ^ (k - j)) *
          (∑ i ∈ Finset.range (d + 1),
            (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i F x‖ * ‖iteratedFDeriv ℝ (d - i) G x‖) :=
        mul_le_mul hpow hleib (norm_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity)
      rw [Finset.sum_mul] at hmul
      refine hmul.trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hprod :
          ((k.choose j : ℝ) * ‖projFirstCLM m n x‖ ^ j * ‖projLastCLM m n x‖ ^ (k - j)) *
          ((d.choose i : ℝ) * ‖iteratedFDeriv ℝ i F x‖ * ‖iteratedFDeriv ℝ (d - i) G x‖) =
          ((k.choose j : ℝ) * (d.choose i : ℝ)) *
          ((‖projFirstCLM m n x‖ ^ j * ‖iteratedFDeriv ℝ i F x‖) *
           (‖projLastCLM m n x‖ ^ (k - j) * ‖iteratedFDeriv ℝ (d - i) G x‖)) := by ring
      rw [hprod]
      have h1 : (‖projFirstCLM m n x‖ ^ j * ‖iteratedFDeriv ℝ i F x‖) *
          (‖projLastCLM m n x‖ ^ (k - j) * ‖iteratedFDeriv ℝ (d - i) G x‖) ≤
          Cf j i * Cg (k - j) (d - i) :=
        mul_le_mul (hCf j i x) (hCg (k - j) (d - i) x) (by positivity) (hCf0 j i)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (k.choose j : ℝ) * (d.choose i : ℝ))
      linarith)

theorem schwartzProdTensor_apply {m n : ℕ} (f : Test m) (g : Test n) (x : Points (m + n)) :
    schwartzProdTensor f g x = Schwinger.prodTensor f g x := rfl

/-- Minkowski reflected tensor `starTensor f g` as a `Test (m + n)`. -/
def schwartzStarTensor {m n : ℕ} (f : Test m) (g : Test n) : Test (m + n) :=
  schwartzProdTensor (schwartzRevStar f) g

theorem schwartzStarTensor_apply {m n : ℕ} (f : Test m) (g : Test n) (x : Points (m + n)) :
    schwartzStarTensor f g x = Wightman.starTensor f g x := rfl

/-- Euclidean reflected tensor `thetaStarTensor f g` as a `Test (m + n)`. -/
def schwartzThetaStarTensor {m n : ℕ} (f : Test m) (g : Test n) : Test (m + n) :=
  schwartzProdTensor (schwartzThetaRevStar f) g

theorem schwartzThetaStarTensor_apply {m n : ℕ} (f : Test m) (g : Test n) (x : Points (m + n)) :
    schwartzThetaStarTensor f g x = Schwinger.thetaStarTensor f g x := rfl

/-- Continuous linear inclusion of the last `n` points `y ↦ (0, y)` into `Points (m + n)`. -/
def inclLastCLM (m n : ℕ) : Points n →L[ℝ] Points (m + n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (Fin.append (fun _ : Fin m => (0 : Event)) y.ofLp)
      map_add' := fun y₁ y₂ => by
        ext k
        refine Fin.addCases (fun i => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) k
      map_smul' := fun c y => by
        ext k
        refine Fin.addCases (fun i => by simp [Fin.append_left]) (fun j => by simp [Fin.append_right]) k }

/-- Coordinate slice `y ↦ f (append x y)` as a `Test n` for every fixed `x : Points m`. -/
def schwartzSlice {m n : ℕ} (f : Test (m + n)) (x : Points m) : Test n :=
  let x0 : Points (m + n) := WithLp.toLp 2 (Fin.append x.ofLp (fun _ : Fin n => (0 : Event)))
  have hcomp_eq : (fun y : Points n => f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) =
      fun y => (fun z : Points (m + n) => f (x0 + z)) (inclLastCLM m n y) := by
    funext y; congr 1; ext k
    refine Fin.addCases (fun i => by simp [x0, inclLastCLM, Fin.append_left])
      (fun j => by simp [x0, inclLastCLM, Fin.append_right]) k
  SchwartzMap.mk
    (fun y : Points n => f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)))
    (by
      rw [hcomp_eq]
      exact (f.smooth'.comp (contDiff_const.add contDiff_id)).comp (inclLastCLM m n).contDiff)
    (by
      intro k d
      obtain ⟨C₀, hC₀⟩ := f.decay' k d
      refine ⟨max C₀ 0 * ‖inclLastCLM m n‖ ^ d, fun y => ?_⟩
      rw [hcomp_eq]
      have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : Points (m + n) => f (x0 + z)) :=
        f.smooth'.comp (contDiff_const.add contDiff_id)
      have hcomp := (inclLastCLM m n).iteratedFDeriv_comp_right hsm y (i := d) (by simp)
      have hadd := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := ⇑f) d x0 (inclLastCLM m n y)
      have hnorm : ‖iteratedFDeriv ℝ d (fun y => f (x0 + inclLastCLM m n y)) y‖ ≤
          ‖iteratedFDeriv ℝ d f (x0 + inclLastCLM m n y)‖ * ‖inclLastCLM m n‖ ^ d := by
        change ‖iteratedFDeriv ℝ d ((fun z => f (x0 + z)) ∘ ⇑(inclLastCLM m n)) y‖ ≤ _
        rw [hcomp, hadd]
        have hle := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ d f (x0 + inclLastCLM m n y)) (fun _ : Fin d => inclLastCLM m n)
        simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle
      have hy_le : ‖y‖ ≤ ‖x0 + inclLastCLM m n y‖ := by
        have hsq : ‖y‖ ^ 2 ≤ ‖x0 + inclLastCLM m n y‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          rw [Fin.sum_univ_add]
          have h1 : 0 ≤ ∑ i : Fin m, ‖(x0 + inclLastCLM m n y) (Fin.castAdd n i)‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have h2 : (∑ j : Fin n, ‖(x0 + inclLastCLM m n y) (Fin.natAdd m j)‖ ^ 2) =
              ∑ j : Fin n, ‖y j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hpt : (x0 + inclLastCLM m n y) (Fin.natAdd m j) = y j := by
              change x0 (Fin.natAdd m j) + (inclLastCLM m n y) (Fin.natAdd m j) = y j
              simp [x0, inclLastCLM, Fin.append_right]
            rw [hpt]
          linarith
        nlinarith [norm_nonneg y, norm_nonneg (x0 + inclLastCLM m n y)]
      calc
        ‖y‖ ^ k * ‖iteratedFDeriv ℝ d (fun y => f (x0 + inclLastCLM m n y)) y‖
            ≤ ‖x0 + inclLastCLM m n y‖ ^ k *
                (‖iteratedFDeriv ℝ d f (x0 + inclLastCLM m n y)‖ * ‖inclLastCLM m n‖ ^ d) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy_le k) hnorm (norm_nonneg _)
                (pow_nonneg (norm_nonneg _) _)
        _ = (‖x0 + inclLastCLM m n y‖ ^ k * ‖iteratedFDeriv ℝ d f (x0 + inclLastCLM m n y)‖) *
              ‖inclLastCLM m n‖ ^ d := by ring
        _ ≤ max C₀ 0 * ‖inclLastCLM m n‖ ^ d :=
              mul_le_mul_of_nonneg_right ((hC₀ _).trans (le_max_left _ _))
                (pow_nonneg (norm_nonneg _) _))

theorem schwartzSlice_apply {m n : ℕ} (f : Test (m + n)) (x : Points m) (y : Points n) :
    schwartzSlice f x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)) := rfl

-- ---------------------------------------------------------------------
-- Benchmark 1: Complete 4D Vacuum-Sector Hierarchy (`W0–W6` & `E0–E4, E0'`)
-- ---------------------------------------------------------------------

/-- Pure vacuum distribution family (`S_0(f) = f(0)`, `S_{n+1} = 0`) on `V = ℝ`. -/
def vacFamily : Schwinger.Family ℝ := fun n =>
  match n with
  | 0 =>
    { toFun := fun _ => schwartzEval0
      map_update_add' := fun _ i => Fin.elim0 i
      map_update_smul' := fun _ i => Fin.elim0 i }
  | _ + 1 => 0

private theorem vacFamily_apply_zero {k : ℕ} (hk : k = 0) (v : Fin k → ℝ) (f : Test k) :
    vacFamily k v f = f 0 := by
  subst hk
  exact schwartzEval0_apply f

private theorem vacFamily_apply_ne_zero {k : ℕ} (hk : k ≠ 0) (v : Fin k → ℝ) (f : Test k) :
    vacFamily k v f = 0 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ m => rfl

private theorem vacFamily_cluster_aux (m n : ℕ) (v : Fin m → ℝ) (w : Fin n → ℝ)
    (a : Event) (f : Test (m + n)) :
    ∃ (s : Points m → Test n) (h : Test m),
      (∀ x y, s x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) ∧
      (∀ x, h x = vacFamily n w (s x)) ∧
      Tendsto (fun t : ℝ => vacFamily (m + n) (Fin.append v w)
        (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast m n (t • a)) f))
        atTop (nhds (vacFamily m v h)) := by
  by_cases hn : n = 0
  · subst hn
    let e0 : Points m ≃ₗ[ℝ] Points (m + 0) :=
      { toFun := fun x => WithLp.toLp 2 (Fin.append x.ofLp (fun _ : Fin 0 => (0 : Event)))
        invFun := fun z => WithLp.toLp 2 (fun i : Fin m => z (Fin.castAdd 0 i))
        map_add' := fun x₁ x₂ => PiLp.ext fun k =>
          Fin.addCases (fun i => by
            change Fin.append (x₁.ofLp + x₂.ofLp) (fun _ : Fin 0 => (0 : Event)) (Fin.castAdd 0 i) =
              Fin.append x₁.ofLp (fun _ : Fin 0 => (0 : Event)) (Fin.castAdd 0 i) +
              Fin.append x₂.ofLp (fun _ : Fin 0 => (0 : Event)) (Fin.castAdd 0 i)
            rw [Fin.append_left, Fin.append_left, Fin.append_left]; rfl)
            (fun j => Fin.elim0 j) k
        map_smul' := fun c x => PiLp.ext fun k =>
          Fin.addCases (fun i => by
            change Fin.append (c • x.ofLp) (fun _ : Fin 0 => (0 : Event)) (Fin.castAdd 0 i) =
              c • Fin.append x.ofLp (fun _ : Fin 0 => (0 : Event)) (Fin.castAdd 0 i)
            rw [Fin.append_left, Fin.append_left]; rfl)
            (fun j => Fin.elim0 j) k
        left_inv := fun x => PiLp.ext fun i => by
          change Fin.append x.ofLp (fun _ : Fin 0 => (0 : Event)) (Fin.castAdd 0 i) = x i
          rw [Fin.append_left]
        right_inv := fun z => PiLp.ext fun k =>
          Fin.addCases (fun i => by
            change Fin.append (fun j : Fin m => z (Fin.castAdd 0 j)) (fun _ : Fin 0 => (0 : Event))
              (Fin.castAdd 0 i) = z (Fin.castAdd 0 i)
            rw [Fin.append_left]) (fun j => Fin.elim0 j) k }
    let h : Test m := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e0.toContinuousLinearEquiv f
    refine ⟨fun x => schwartzSlice f x, h, fun x y => schwartzSlice_apply f x y, ?_, ?_⟩
    · intro x
      rw [vacFamily_apply_zero rfl, schwartzSlice_apply]
      change f (e0 x) = _
      exact congrArg (⇑f) (PiLp.ext fun k =>
        Fin.addCases (fun i => by
          change Fin.append x.ofLp (fun _ : Fin 0 => (0 : Event)) (Fin.castAdd 0 i) =
            Fin.append x.ofLp (0 : Points 0).ofLp (Fin.castAdd 0 i)
          rw [Fin.append_left, Fin.append_left]) (fun j => Fin.elim0 j) k)
    · by_cases hm : m = 0
      · subst hm
        have hconst : (fun t : ℝ => vacFamily (0 + 0) (Fin.append v w)
            (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast 0 0 (t • a)) f)) =
            fun _ => f 0 := by
          funext t
          rw [vacFamily_apply_zero rfl, SchwartzMap.compSubConstCLM_apply]
          congr 1; ext k; exact k.elim0
        have hrhs : vacFamily 0 v h = f 0 := by
          rw [vacFamily_apply_zero rfl]
          change f (e0 0) = f 0
          congr 1; ext k; exact k.elim0
        rw [hconst, hrhs]
        exact tendsto_const_nhds
      · have hzero : (fun t : ℝ => vacFamily (m + 0) (Fin.append v w)
            (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast m 0 (t • a)) f)) = fun _ => 0 := by
          funext t; exact vacFamily_apply_ne_zero (by omega) _ _
        have hrhs : vacFamily m v h = 0 := vacFamily_apply_ne_zero hm _ _
        rw [hzero, hrhs]
        exact tendsto_const_nhds
  · refine ⟨fun x => schwartzSlice f x, 0, fun x y => schwartzSlice_apply f x y,
      fun x => (vacFamily_apply_ne_zero hn w (schwartzSlice f x)).symm, ?_⟩
    have hzero : (fun t : ℝ => vacFamily (m + n) (Fin.append v w)
        (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast m n (t • a)) f)) = fun _ => 0 := by
      funext t; exact vacFamily_apply_ne_zero (by omega) _ _
    rw [hzero, map_zero]
    exact tendsto_const_nhds

/-- **Benchmark 1a — Exact Complete Osterwalder–Schrader Axioms (`SatisfiesOS`) for `vacFamily`**. -/
theorem vacFamily_satisfiesOS :
    Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) vacFamily where
  normalized := fun f => schwartzEval0_apply f
  linear_growth := by
    refine ⟨1, 0, 0, 0, zero_lt_one, le_rfl, fun n v f => ?_⟩
    by_cases hn : n = 0
    · rw [vacFamily_apply_zero hn]
      subst hn
      simpa using SchwartzMap.norm_le_seminorm ℝ f 0
    · rw [vacFamily_apply_ne_zero hn, norm_zero]
      positivity
  euclidean_covariant := by
    refine ⟨inferInstance, fun _ => continuous_const, fun n v R a f => ?_⟩
    refine ⟨schwartzAffinePullback R.val.symm a f, fun x => schwartzAffinePullback_apply _ _ _ _, ?_⟩
    by_cases hn : n = 0
    · rw [vacFamily_apply_zero hn, vacFamily_apply_zero hn, schwartzAffinePullback_apply]
      subst hn; congr 1; exact Subsingleton.elim _ _
    · rw [vacFamily_apply_ne_zero hn, vacFamily_apply_ne_zero hn]
  reflection_positive := by
    intro r n v f _
    refine ⟨fun i j => schwartzThetaStarTensor (f i) (f j),
      fun i j x => schwartzThetaStarTensor_apply _ _ _, ?_⟩
    let c (i : Fin r) : ℂ := if n i = 0 then f i (0 : Points (n i)) else 0
    have hterm (i j : Fin r) :
        vacFamily (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j))
          (schwartzThetaStarTensor (f i) (f j)) = star (c i) * c j := by
      by_cases hi : n i = 0
      · by_cases hj : n j = 0
        · rw [vacFamily_apply_zero (by omega), schwartzThetaStarTensor_apply]
          unfold Schwinger.thetaStarTensor
          dsimp only [c]
          simp only [hi, hj, ↓reduceIte]
          have h1 : (WithLp.toLp 2 fun k : Fin (n i) =>
              Schwinger.eucReflEvent ((0 : Points (n i + n j)) (Fin.castAdd (n j) (Fin.rev k)))) = 0 := by
            ext k; exact (hi ▸ k).elim0
          have h2 : (WithLp.toLp 2 fun k : Fin (n j) =>
              (0 : Points (n i + n j)) (Fin.natAdd (n i) k)) = 0 := by
            ext k; exact (hj ▸ k).elim0
          rw [h1, h2]
        · rw [vacFamily_apply_ne_zero (by omega)]
          dsimp only [c]; simp only [hj, ↓reduceIte, mul_zero]
      · rw [vacFamily_apply_ne_zero (by omega)]
        dsimp only [c]; simp only [hi, ↓reduceIte, star_zero, zero_mul]
    have hsum : (∑ i : Fin r, ∑ j : Fin r,
        vacFamily (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j))
          (schwartzThetaStarTensor (f i) (f j))) =
        star (∑ i : Fin r, c i) * (∑ j : Fin r, c j) := by
      simp_rw [hterm]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    dsimp only
    rw [hsum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    exact ⟨Complex.ofReal_im _, Complex.normSq_nonneg _⟩
  symmetric := by
    intro n v σ f
    refine ⟨schwartzPerm σ f, fun x => schwartzPerm_apply σ f x, ?_⟩
    by_cases hn : n = 0
    · rw [vacFamily_apply_zero hn, vacFamily_apply_zero hn, schwartzPerm_apply]
      subst hn; congr 1
    · rw [vacFamily_apply_ne_zero hn, vacFamily_apply_ne_zero hn]
  cluster := fun m n v w a _ _ f => vacFamily_cluster_aux m n v w a f

/-- **Benchmark 1b — Exact Complete Minkowski Wightman Axioms (`W0–W6`) & Arbitrary Mass Gap for `vacFamily`**. -/
theorem vacFamily_wightman_and_gap :
    Wightman.Satisfies (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) vacFamily ∧
    ∀ Δ : ℝ, 0 < Δ → WightmanHasMassGap vacFamily Δ := by
  have hgap : ∀ Δ : ℝ, 0 < Δ → WightmanHasMassGap vacFamily Δ := by
    intro Δ hΔ
    refine ⟨hΔ, fun n v f hdisj => ?_⟩
    by_cases hn : n = 0
    · subst hn
      have hmem : (0 : Points 0) ∈ { p : Points 0 | gappedMomenta Δ p } := gappedMomenta_zero
      have hnot : (0 : Points 0) ∉ tsupport f := Set.disjoint_right.mp hdisj hmem
      have hf0 : f 0 = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hfeq : f = 0 := by ext x; rw [Subsingleton.elim x 0]; exact hf0
      have hfinv : (𝓕⁻ (0 : Test 0)) = 0 := by
        ext x
        change (𝓕⁻ (0 : Test 0)) x = 0
        rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
        simp
      rw [hfeq, hfinv, vacFamily_apply_zero rfl]
      rfl
    · exact vacFamily_apply_ne_zero hn _ _
  refine ⟨⟨?_, ?_, (hgap 1 zero_lt_one).toW2, ?_, ?_, ?_, ?_⟩, hgap⟩
  · exact fun f => schwartzEval0_apply f
  · refine ⟨inferInstance, fun _ => continuous_const, fun n v L a f => ?_⟩
    refine ⟨schwartzAffinePullback L.val.symm a f, fun x => schwartzAffinePullback_apply _ _ _ _, ?_⟩
    by_cases hn : n = 0
    · rw [vacFamily_apply_zero hn, vacFamily_apply_zero hn, schwartzAffinePullback_apply]
      subst hn; congr 1; exact Subsingleton.elim _ _
    · rw [vacFamily_apply_ne_zero hn, vacFamily_apply_ne_zero hn]
  · intro n v f
    refine ⟨schwartzRevStar f, fun x => schwartzRevStar_apply f x, ?_⟩
    by_cases hn : n = 0
    · rw [vacFamily_apply_zero hn, vacFamily_apply_zero hn, schwartzRevStar_apply]
      subst hn; congr 2
    · rw [vacFamily_apply_ne_zero hn, vacFamily_apply_ne_zero hn, star_zero]
  · intro r n v f
    refine ⟨fun i j => schwartzStarTensor (f i) (f j),
      fun i j x => schwartzStarTensor_apply _ _ _, ?_⟩
    let c (i : Fin r) : ℂ := if n i = 0 then f i (0 : Points (n i)) else 0
    have hterm (i j : Fin r) :
        vacFamily (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j))
          (schwartzStarTensor (f i) (f j)) = star (c i) * c j := by
      by_cases hi : n i = 0
      · by_cases hj : n j = 0
        · rw [vacFamily_apply_zero (by omega), schwartzStarTensor_apply]
          unfold Wightman.starTensor
          dsimp only [c]
          simp only [hi, hj, ↓reduceIte]
          have h1 : (WithLp.toLp 2 fun k : Fin (n i) =>
              (0 : Points (n i + n j)) (Fin.castAdd (n j) (Fin.rev k))) = 0 := by
            ext k; exact (hi ▸ k).elim0
          have h2 : (WithLp.toLp 2 fun k : Fin (n j) =>
              (0 : Points (n i + n j)) (Fin.natAdd (n i) k)) = 0 := by
            ext k; exact (hj ▸ k).elim0
          rw [h1, h2]
        · rw [vacFamily_apply_ne_zero (by omega)]
          dsimp only [c]; simp only [hj, ↓reduceIte, mul_zero]
      · rw [vacFamily_apply_ne_zero (by omega)]
        dsimp only [c]; simp only [hi, ↓reduceIte, star_zero, zero_mul]
    have hsum : (∑ i : Fin r, ∑ j : Fin r,
        vacFamily (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j))
          (schwartzStarTensor (f i) (f j))) =
        star (∑ i : Fin r, c i) * (∑ j : Fin r, c j) := by
      simp_rw [hterm]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
    dsimp only
    rw [hsum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    exact ⟨Complex.ofReal_im _, Complex.normSq_nonneg _⟩
  · intro n v i j _ f _
    refine ⟨schwartzPerm (Equiv.swap i j) f, fun x => schwartzPerm_apply _ _ _, ?_⟩
    by_cases hn : n = 0
    · exact (hn ▸ i).elim0
    · rw [vacFamily_apply_ne_zero hn, vacFamily_apply_ne_zero hn]
  · intro m n v w a _ f
    exact vacFamily_cluster_aux m n v w a f

/-- `vacFamily` is Gaussian (`U₄ = 0`), hence CANNOT satisfy `IsInteracting4`! -/
theorem vacFamily_isGaussian4 :
    Schwinger.IsGaussian4 vacFamily ∧ ¬ Schwinger.IsInteracting4 vacFamily := by
  have hg : Schwinger.IsGaussian4 vacFamily := by
    intro v f f4 f01 f23 f02 f13 f03 f12 _ _ _ _ _ _ _
    change (0 : ℂ) = 0 * 0 + 0 * 0 + 0 * 0
    ring
  exact ⟨hg, fun hi => Schwinger.not_isGaussian4_of_isInteracting4 hi hg⟩

/-- **Consistency & Non-Vacuity Corollary**: exercises the full `WightmanReconstruction`
pipeline on `vacFamily`, proving `SatisfiesOS`, `Wightman.Satisfies`, `WightmanHasMassGap`,
and the complete reconstructed QFT are jointly consistent. -/
theorem wightman_axioms_nonvacuous_and_reconstructs :
    let hW := vacFamily_wightman_and_gap.1
    Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) vacFamily ∧
    Wightman.Satisfies (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) vacFamily ∧
    ‖Wightman.Reconstruction.wightmanVacuum hW‖ = 1 ∧
    Dense (Wightman.Reconstruction.wightmanDomain hW :
      Set (Wightman.Reconstruction.WightmanHilbert hW)) :=
  ⟨vacFamily_satisfiesOS, vacFamily_wightman_and_gap.1,
   Wightman.Reconstruction.wightmanVacuum_norm_one _,
   Wightman.Reconstruction.wightmanDomain_dense _⟩

end SchwartzClosureAndVacuum

-- =====================================================================
-- 3.  Polymorphic 4D Wick-Gaussian Engine & Benchmark 2a (4D Euclidean Massive Field)
-- =====================================================================

section WickGaussianEngine

/-- A perfect matching of `Fin n`, represented cleanly as a fixed-point-free involution. -/
abbrev PerfectMatching (n : ℕ) :=
  { π : Equiv.Perm (Fin n) // π * π = 1 ∧ ∀ i : Fin n, π i ≠ i }

theorem PerfectMatching.invol {n : ℕ} (π : PerfectMatching n) (i : Fin n) :
    π.1 (π.1 i) = i := by
  have h := Equiv.Perm.mul_apply π.1 π.1 i
  rw [π.2.1] at h
  simpa using h.symm

/-- Canonical representative set of unordered pairs `{i, π i}`: the smaller endpoint `i < π i`. -/
abbrev MatchingPairs {n : ℕ} (π : PerfectMatching n) :=
  { i : Fin n // i < π.1 i }

/-- Pair-momentum embedding `pairEmbed π : (MatchingPairs π → Event) → Points n`:
assigns `+p ⟨j, _⟩` to the smaller index `j < π j` and `-p ⟨π j, _⟩` to the larger index `π j < j`. -/
def pairEmbed {n : ℕ} (π : PerfectMatching n) (p : MatchingPairs π → Event) : Points n :=
  WithLp.toLp 2 fun j : Fin n =>
    if h : j < π.1 j then p ⟨j, h⟩
    else -(p ⟨π.1 j, by
      have hle : π.1 j ≤ j := not_lt.mp h
      have hne : π.1 j ≠ j := π.2.2 j
      have hlt : π.1 j < j := lt_of_le_of_ne hle hne
      simpa [π.invol j] using hlt⟩)

theorem continuous_pairEmbed {n : ℕ} (π : PerfectMatching n) :
    Continuous (pairEmbed π) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  by_cases h : j < π.1 j
  · simp only [h, ↓reduceDIte]
    exact continuous_apply _
  · simp only [h, ↓reduceDIte]
    exact (continuous_apply _).neg

theorem measurable_pairEmbed {n : ℕ} (π : PerfectMatching n) :
    Measurable (pairEmbed π) :=
  (continuous_pairEmbed π).measurable

/-- Total momentum vanishes identically on every Wick matching: `∑ j, pairEmbed π p j = 0`. -/
theorem pairEmbed_sum_zero {n : ℕ} (π : PerfectMatching n) (p : MatchingPairs π → Event) :
    (∑ j : Fin n, pairEmbed π p j) = 0 := by
  have hneg : ∀ j : Fin n, pairEmbed π p (π.1 j) = -(pairEmbed π p j) := by
    intro j
    unfold pairEmbed
    by_cases h : j < π.1 j
    · have h' : ¬ π.1 j < π.1 (π.1 j) := by rw [π.invol j]; exact not_lt.mpr h.le
      simp only [h, h', ↓reduceDIte]
      congr 1; exact congrArg p (Subtype.ext (π.invol j))
    · have hlt : π.1 j < j := lt_of_le_of_ne (not_lt.mp h) (π.2.2 j)
      have h' : π.1 j < π.1 (π.1 j) := by rw [π.invol j]; exact hlt
      simp only [h, h', ↓reduceDIte, neg_neg]
  have hinv : (∑ j : Fin n, pairEmbed π p (π.1 j)) = ∑ j : Fin n, pairEmbed π p j :=
    Equiv.sum_comp π.1 (fun j => pairEmbed π p j)
  have hsum : (∑ j : Fin n, pairEmbed π p j) = -(∑ j : Fin n, pairEmbed π p j) := by
    calc
      (∑ j : Fin n, pairEmbed π p j) = ∑ j : Fin n, pairEmbed π p (π.1 j) := hinv.symm
      _ = ∑ j : Fin n, -(pairEmbed π p j) := Finset.sum_congr rfl fun j _ => hneg j
      _ = -(∑ j : Fin n, pairEmbed π p j) := by rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℝ) • (∑ j : Fin n, pairEmbed π p j) = 0 := by
    rw [two_smul]
    calc
      (∑ j : Fin n, pairEmbed π p j) + (∑ j : Fin n, pairEmbed π p j)
          = (∑ j : Fin n, pairEmbed π p j) + -(∑ j : Fin n, pairEmbed π p j) := by rw [← hsum]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Coordinate norm lower bound `‖p a‖ ≤ ‖pairEmbed π p‖` for every pair `a`. -/
theorem norm_le_pairEmbed {n : ℕ} (π : PerfectMatching n) (p : MatchingPairs π → Event)
    (a : MatchingPairs π) :
    ‖p a‖ ≤ ‖pairEmbed π p‖ := by
  have hval : pairEmbed π p a.1 = p a := by
    unfold pairEmbed; simp [a.2]
  have hle : ‖pairEmbed π p a.1‖ ≤ ‖pairEmbed π p‖ := PiLp.norm_apply_le (pairEmbed π p) a.1
  rwa [hval] at hle

/-- Product `lintegral` Fubini identity on `Fin k → Event`. -/
private theorem lintegral_pi_fin_prod (μ : Measure Event) [SigmaFinite μ] :
    ∀ (k : ℕ) (g : Event → ENNReal), Measurable g →
      (∫⁻ p : Fin k → Event, ∏ i : Fin k, g (p i) ∂Measure.pi fun _ : Fin k => μ) =
      (∫⁻ x : Event, g x ∂μ) ^ k
  | 0, g, _ => by
    have h1 : (Measure.pi fun _ : Fin 0 => μ) Set.univ = 1 := by
      have := Measure.pi_pi (fun _ : Fin 0 => μ) (fun _ : Fin 0 => (Set.univ : Set Event))
      simp
    simp [h1]
  | k + 1, g, hg => by
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) (0 : Fin (k + 1))
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Event) (0 : Fin (k + 1))
    have hcomp : ∀ p : Fin (k + 1) → Event,
        (∏ i : Fin (k + 1), g (p i)) =
        (fun q : Event × (Fin k → Event) => g q.1 * ∏ j : Fin k, g (q.2 j)) (e p) := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [hcomp]
    rw [hmp.lintegral_comp_emb e.measurableEmbedding (fun q => g q.1 * ∏ j : Fin k, g (q.2 j))]
    rw [lintegral_prod_mul (f := g) (g := fun u : Fin k → Event => ∏ j : Fin k, g (u j))
      hg.aemeasurable
      (Finset.measurable_prod Finset.univ fun j _ => hg.comp (measurable_pi_apply j)).aemeasurable]
    rw [lintegral_pi_fin_prod μ k g hg, pow_succ']

/-- Product `lintegral` Fubini identity on any `Fintype ι → Event`. -/
private theorem lintegral_pi_fintype_prod {ι : Type*} [Fintype ι]
    (μ : Measure Event) [SigmaFinite μ] (g : Event → ENNReal) (hg : Measurable g) :
    (∫⁻ p : ι → Event, ∏ i : ι, g (p i) ∂Measure.pi fun _ : ι => μ) =
    (∫⁻ x : Event, g x ∂μ) ^ Fintype.card ι := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  let me := MeasurableEquiv.piCongrLeft (fun _ : ι => Event) e
  have hcomp : ∀ p : Fin (Fintype.card ι) → Event,
      (∏ j : Fin (Fintype.card ι), g (p j)) =
      (fun q : ι → Event => ∏ i : ι, g (q i)) (me p) := by
    intro p
    dsimp only
    rw [← Equiv.prod_comp e (fun i : ι => g ((me p) i))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [me, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have h1 := hmp.lintegral_comp_emb me.measurableEmbedding (fun q : ι → Event => ∏ i : ι, g (q i))
  rw [← h1]
  have h2 : (∫⁻ p : Fin (Fintype.card ι) → Event, (∏ i : ι, g ((me p) i))
      ∂Measure.pi fun _ : Fin (Fintype.card ι) => μ) =
      ∫⁻ p : Fin (Fintype.card ι) → Event, (∏ j : Fin (Fintype.card ι), g (p j))
      ∂Measure.pi fun _ : Fin (Fintype.card ι) => μ :=
    lintegral_congr fun p => (hcomp p).symm
  rw [h2]
  exact lintegral_pi_fin_prod μ (Fintype.card ι) g hg

/-- Pushforward momentum measure `matchingMeasure μ π` on `Points n` associated with a single
perfect matching `π`. -/
def matchingMeasure {n : ℕ} (μ : Measure Event) (π : PerfectMatching n) : Measure (Points n) :=
  Measure.map (pairEmbed π) (Measure.pi fun _ : MatchingPairs π => μ)

/-- Every matching pushforward of ANY temperate sigma-finite measure `μ` on `Event` has
`Measure.HasTemperateGrowth` on `Points n`! -/
theorem matchingMeasure_hasTemperateGrowth {n : ℕ} (μ : Measure Event)
    [hμ : μ.HasTemperateGrowth] [SigmaFinite μ] (π : PerfectMatching n) :
    (matchingMeasure μ π).HasTemperateGrowth := by
  obtain ⟨k, hk⟩ := hμ.exists_integrable
  let K : ℕ := Fintype.card (MatchingPairs π) * k
  refine ⟨⟨K, ?_⟩⟩
  refine ⟨(by fun_prop : Measurable fun q : Points n => (1 + ‖q‖) ^ (-(K : ℝ))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hmeas_q : Measurable (fun q : Points n => ‖(1 + ‖q‖) ^ (-(K : ℝ))‖ₑ) := by fun_prop
  unfold matchingMeasure
  rw [lintegral_map hmeas_q (measurable_pairEmbed π)]
  have hbound : ∀ p : MatchingPairs π → Event,
      ‖(1 + ‖pairEmbed π p‖) ^ (-(K : ℝ))‖ₑ ≤
        ∏ a : MatchingPairs π, ‖(1 + ‖p a‖) ^ (-(k : ℝ))‖ₑ := by
    intro p
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)]
    have hprod_eq : (∏ a : MatchingPairs π, ‖(1 + ‖p a‖) ^ (-(k : ℝ))‖ₑ) =
        ENNReal.ofReal (∏ a : MatchingPairs π, (1 + ‖p a‖) ^ (-(k : ℝ))) := by
      have h1 : ∀ a : MatchingPairs π, ‖(1 + ‖p a‖) ^ (-(k : ℝ))‖ₑ =
          ENNReal.ofReal ((1 + ‖p a‖) ^ (-(k : ℝ))) := fun a =>
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)
      simp_rw [h1]
      exact (ENNReal.ofReal_prod_of_nonneg fun a _ => Real.rpow_nonneg (by positivity) _).symm
    rw [hprod_eq]
    have hK_eq : (1 + ‖pairEmbed π p‖) ^ (-(K : ℝ)) =
        ∏ _a : MatchingPairs π, (1 + ‖pairEmbed π p‖) ^ (-(k : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1; dsimp only [K]; push_cast; ring
    rw [hK_eq, ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _,
      ← hprod_eq]
    refine Finset.prod_le_prod fun a _ => ?_
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _))
        (by linarith [norm_le_pairEmbed π p a]) (neg_nonpos.mpr (Nat.cast_nonneg k)))
  have hle : (∫⁻ p : MatchingPairs π → Event, ‖(1 + ‖pairEmbed π p‖) ^ (-(K : ℝ))‖ₑ
      ∂Measure.pi fun _ : MatchingPairs π => μ) ≤
      (∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ) ^ Fintype.card (MatchingPairs π) := by
    calc
      (∫⁻ p : MatchingPairs π → Event, ‖(1 + ‖pairEmbed π p‖) ^ (-(K : ℝ))‖ₑ
          ∂Measure.pi fun _ : MatchingPairs π => μ)
          ≤ ∫⁻ p : MatchingPairs π → Event, ∏ a : MatchingPairs π, ‖(1 + ‖p a‖) ^ (-(k : ℝ))‖ₑ
              ∂Measure.pi fun _ : MatchingPairs π => μ := lintegral_mono hbound
      _ = (∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ) ^ Fintype.card (MatchingPairs π) :=
          lintegral_pi_fintype_prod μ (fun x => ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ) (by fun_prop)
  have hfin : (∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ) < ⊤ :=
    (hasFiniteIntegral_iff_eNorm.mp hk.hasFiniteIntegral)
  exact lt_of_le_of_lt hle (ENNReal.pow_lt_top hfin)

/-- Total Wick-Gaussian momentum measure `wickTotalMeasure μ n = ∑ π, matchingMeasure μ π`
for `n ≥ 1`. -/
def wickSumCLM (n : ℕ) (μ : Measure Event) [μ.HasTemperateGrowth] [SigmaFinite μ] :
    Test n →L[ℂ] ℂ :=
  ∑ π : PerfectMatching n,
    haveI : (matchingMeasure μ π).HasTemperateGrowth := matchingMeasure_hasTemperateGrowth μ π
    OSAnalytic.temperedSpectralDist (matchingMeasure μ π)

/-- **Polymorphic 4D Wick-Gaussian Distribution Hierarchy (`wickGaussianFamily μ`)**:
for ANY temperate sigma-finite measure `μ` on `Event = ℝ⁴`, builds the complete `n`-point
Wick-factorized tempered distribution family `Schwinger.Family ℝ` (`= Wightman.Family ℝ`):
- `n = 0`: `f ↦ f 0` (`E0` / `W0`)
- `n ≥ 1`: `(v, f) ↦ (∏ i, v i) * ∑_{π ∈ PM(n)} ∫ (𝓕 f)(pairEmbed π p) dμ^{⊗ n/2}(p)`. -/
def wickGaussianFamily (μ : Measure Event) [μ.HasTemperateGrowth] [SigmaFinite μ] :
    Schwinger.Family ℝ := fun n =>
  match n with
  | 0 =>
    { toFun := fun _ => schwartzEval0
      map_update_add' := fun _ i => Fin.elim0 i
      map_update_smul' := fun _ i => Fin.elim0 i }
  | m + 1 =>
    { toFun := fun v => (∏ i : Fin (m + 1), v i) • wickSumCLM (m + 1) μ
      map_update_add' := fun v i x y => by
        classical
        have h1 : (∏ j : Fin (m + 1), Function.update v i (x + y) j) =
            (∏ j : Fin (m + 1), Function.update v i x j) +
            (∏ j : Fin (m + 1), Function.update v i y j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [Function.update_self]
          have heq (a : ℝ) : (∏ j ∈ Finset.univ.erase i, Function.update v i a j) =
              ∏ j ∈ Finset.univ.erase i, v j :=
            Finset.prod_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) a v
          rw [heq (x + y), heq x, heq y, add_mul]
        rw [h1]
        exact add_smul (∏ j, Function.update v i x j) (∏ j, Function.update v i y j)
          (wickSumCLM (m + 1) μ)
      map_update_smul' := fun v i c x => by
        classical
        have h1 : (∏ j : Fin (m + 1), Function.update v i (c • x) j) =
            c * (∏ j : Fin (m + 1), Function.update v i x j) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [Function.update_self, smul_eq_mul, mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
            Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [h1, mul_smul]; rfl }

theorem wickGaussianFamily_E0 (μ : Measure Event) [μ.HasTemperateGrowth] [SigmaFinite μ] :
    Schwinger.E0 (wickGaussianFamily μ) :=
  fun f => schwartzEval0_apply f

theorem wickGaussianFamily_apply_succ {m : ℕ} (μ : Measure Event)
    [μ.HasTemperateGrowth] [SigmaFinite μ] (v : Fin (m + 1) → ℝ) (f : Test (m + 1)) :
    wickGaussianFamily μ (m + 1) v f =
      ((∏ i : Fin (m + 1), v i : ℝ) : ℂ) *
        ∑ π : PerfectMatching (m + 1),
          ∫ p : MatchingPairs π → Event, (𝓕 f) (pairEmbed π p) ∂Measure.pi fun _ => μ := by
  change ((∏ i : Fin (m + 1), v i) • wickSumCLM (m + 1) μ) f = _
  rw [FunLike.coe_smul, Pi.smul_apply, Complex.real_smul]
  refine congrArg (((∏ i : Fin (m + 1), v i : ℝ) : ℂ) * ·) ?_
  unfold wickSumCLM
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun π _ => ?_
  have : (matchingMeasure μ π).HasTemperateGrowth := matchingMeasure_hasTemperateGrowth μ π
  unfold OSAnalytic.temperedSpectralDist matchingMeasure
  simp only [ContinuousLinearMap.comp_apply, SchwartzMap.fourierTransformCLM_apply]
  exact integral_map (measurable_pairEmbed π).aemeasurable
    (𝓕 f).continuous.aestronglyMeasurable

-- ---------------------------------------------------------------------
-- Fourier-transform transformation identities on `Test n`
-- ---------------------------------------------------------------------

/-- `pointsLinEquiv A` preserves Lebesgue `volume` on `Points n` whenever `det A = 1`. -/
private theorem measurePreserving_pointsLinEquiv {n : ℕ} (A : Event ≃ₗ[ℝ] Event)
    (hdet : LinearEquiv.det A = 1) :
    MeasurePreserving (pointsLinEquiv A) (volume : Measure (Points n)) volume := by
  have hdet_n : LinearMap.det ((pointsLinEquiv (n := n) A).symm.toLinearMap) = 1 := by
    have hdet_symm : LinearMap.det (A.symm : Event →ₗ[ℝ] Event) = 1 := by
      have h1 : LinearEquiv.det A.symm = 1 := by
        change LinearEquiv.det A⁻¹ = 1
        rw [map_inv, hdet, inv_one]
      rw [← LinearEquiv.coe_det A.symm, h1]
      rfl
    have hind : ∀ k : ℕ,
        LinearMap.det ((pointsLinEquiv (n := k) A).symm.toLinearMap) = 1 := by
      intro k
      induction k with
      | zero =>
        have heq : (pointsLinEquiv (n := 0) A).symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun _ => Subsingleton.elim _ _
        rw [heq, LinearMap.det_id]
      | succ k ih =>
        let e : Points (k + 1) ≃ₗ[ℝ] Event × Points k :=
          { toFun := fun x => (x 0, WithLp.toLp 2 fun i : Fin k => x i.succ)
            invFun := fun q => WithLp.toLp 2 (Fin.cons q.1 q.2.ofLp)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            left_inv := fun x => PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
            right_inv := fun _ => Prod.ext rfl (PiLp.ext fun _ => rfl) }
        have hconj : (pointsLinEquiv (n := k + 1) A).symm.toLinearMap =
            e.symm.toLinearMap.comp
              ((LinearMap.prodMap (A.symm : Event →ₗ[ℝ] Event)
                (pointsLinEquiv (n := k) A).symm.toLinearMap).comp e.toLinearMap) :=
          LinearMap.ext fun _ => PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i
        rw [hconj]
        have hdet_eq : LinearMap.det (e.symm.toLinearMap ∘ₗ
            ((A.symm : Event →ₗ[ℝ] Event).prodMap (pointsLinEquiv (n := k) A).symm.toLinearMap) ∘ₗ
            e.toLinearMap) =
            LinearMap.det ((A.symm : Event →ₗ[ℝ] Event).prodMap
              (pointsLinEquiv (n := k) A).symm.toLinearMap) :=
          LinearMap.det_conj _ e.symm
        rw [hdet_eq, LinearMap.det_prodMap, hdet_symm, ih, one_mul]
    exact hind n
  have hmeas : Measurable (pointsLinEquiv (n := n) A) :=
    (pointsLinEquiv A).toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  rw [Measure.addHaar_preimage_linearEquiv volume (pointsLinEquiv A) s, hdet_n]
  simp

/-- Exact Fourier transform of an affine pullback `x ↦ f (A⁻¹(x - a))` when `det A = 1` and
`∀ x y, inner ℝ (A x) y = inner ℝ x (B y)` (e.g. `B = A⁻¹` for `SO(4)`, `B = η A⁻¹ η` for `SO⁺(1,3)`). -/
private theorem fourier_schwartzAffinePullback {n : ℕ}
    (A B : Event ≃ₗ[ℝ] Event) (hdet : LinearEquiv.det A = 1)
    (hadj : ∀ x y : Event, inner ℝ (A x) y = inner ℝ x (B y))
    (a : Event) (f : Test n) (q : Points n) (hsum : (∑ i : Fin n, q i) = 0) :
    (𝓕 (schwartzAffinePullback A.symm a f)) q = (𝓕 f) (pointsLinEquiv B q) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have h1 : ∀ x : Points n,
      (schwartzAffinePullback A.symm a f) x = f (pointsLinEquiv A.symm (x - WithLp.toLp 2 fun _ => a)) :=
    fun x => schwartzAffinePullback_apply A.symm a f x
  simp_rw [h1]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (Points n)))
    (fun x : Points n => Real.fourierChar (-inner ℝ x q) • f (pointsLinEquiv A.symm (x - WithLp.toLp 2 fun _ => a)))
    (WithLp.toLp 2 fun _ : Fin n => a)
  rw [← hshift]
  have hzero_inner : inner ℝ (WithLp.toLp 2 fun _ : Fin n => a) q = 0 := by
    rw [PiLp.inner_apply, ← inner_sum, hsum, inner_zero_right]
  have hsub : ∀ x : Points n,
      Real.fourierChar (-inner ℝ (x + WithLp.toLp 2 fun _ => a) q) •
        f (pointsLinEquiv A.symm (x + (WithLp.toLp 2 fun _ => a) - WithLp.toLp 2 fun _ => a)) =
      Real.fourierChar (-inner ℝ x q) • f (pointsLinEquiv A.symm x) := by
    intro x
    rw [add_sub_cancel_right, inner_add_left, hzero_inner, add_zero]
  simp_rw [hsub]
  have hmp := measurePreserving_pointsLinEquiv (n := n) A hdet
  let eA : Points n ≃ᵐ Points n := (pointsLinEquiv A).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hcomp := hmp.integral_comp' (f := eA)
    (fun x : Points n => Real.fourierChar (-inner ℝ x q) • f (pointsLinEquiv A.symm x))
  rw [← hcomp]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have hAinv : pointsLinEquiv A.symm (eA y) = y := (pointsLinEquiv A).left_inv y
  have hinner : inner ℝ (eA y) q = inner ℝ y (pointsLinEquiv B q) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hadj (y i) (q i)
  rw [hAinv, hinner]

/-- Universal covariance theorem for `wickGaussianFamily μ`: holds for BOTH `SO(4)` (`B = R.val.symm`)
and `SO⁺(1,3)` (`B = η ∘ L⁻¹ ∘ η`)! -/
theorem wickGaussianFamily_covariant (μ : Measure Event) [μ.HasTemperateGrowth] [SigmaFinite μ]
    (A B : Event ≃ₗ[ℝ] Event) (hdet : LinearEquiv.det A = 1)
    (hadj : ∀ x y : Event, inner ℝ (A x) y = inner ℝ x (B y))
    (hB_mp : MeasurePreserving B μ μ)
    (n : ℕ) (v : Fin n → ℝ) (a : Event) (f : Test n) :
    wickGaussianFamily μ n v (schwartzAffinePullback A.symm a f) = wickGaussianFamily μ n v f := by
  cases n with
  | zero =>
    change schwartzEval0 (schwartzAffinePullback A.symm a f) = schwartzEval0 f
    rw [schwartzEval0_apply, schwartzEval0_apply, schwartzAffinePullback_apply]
    exact congrArg (⇑f) (Subsingleton.elim _ _)
  | succ m =>
    rw [wickGaussianFamily_apply_succ, wickGaussianFamily_apply_succ]
    refine congrArg (((∏ i : Fin (m + 1), v i : ℝ) : ℂ) * ·) ?_
    refine Finset.sum_congr rfl fun π _ => ?_
    have hpt : ∀ p : MatchingPairs π → Event,
        (𝓕 (schwartzAffinePullback A.symm a f)) (pairEmbed π p) =
        (𝓕 f) (pairEmbed π (fun idx => B (p idx))) := by
      intro p
      rw [fourier_schwartzAffinePullback A B hdet hadj a f (pairEmbed π p) (pairEmbed_sum_zero π p)]
      congr 1
      refine PiLp.ext fun j => ?_
      unfold pointsLinEquiv pairEmbed
      by_cases h : j < π.1 j
      · simp [h]
      · simp [h, map_neg]
    simp_rw [hpt]
    let eB : (MatchingPairs π → Event) ≃ᵐ (MatchingPairs π → Event) :=
      MeasurableEquiv.piCongrRight fun _ => B.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have hmap : Measure.map eB (Measure.pi fun _ : MatchingPairs π => μ) =
        Measure.pi fun _ : MatchingPairs π => μ := by
      have h1 := Measure.pi_map_pi (μ := fun _ : MatchingPairs π => μ)
        (f := fun _ : MatchingPairs π => (B : Event → Event))
        (hμ := fun _ => by rw [hB_mp.map_eq]; infer_instance)
        (fun _ => B.toContinuousLinearEquiv.continuous.measurable.aemeasurable)
      have hcoe : (eB : (MatchingPairs π → Event) → (MatchingPairs π → Event)) =
          fun p i => B (p i) := rfl
      rw [hcoe, h1]
      simp [hB_mp.map_eq]
    have hmp_pi : MeasurePreserving eB (Measure.pi fun _ : MatchingPairs π => μ)
        (Measure.pi fun _ : MatchingPairs π => μ) :=
      ⟨eB.measurable, hmap⟩
    exact hmp_pi.integral_comp' (f := eB) (fun p => (𝓕 f) (pairEmbed π p))

/-- Permutation `pointsPermEquiv σ` is a linear isometry equivalence of `Points n`, hence preserves
Lebesgue `volume`! -/
private def pointsPermIsometry {n : ℕ} (σ : Equiv.Perm (Fin n)) : Points n ≃ₗᵢ[ℝ] Points n where
  toLinearEquiv := pointsPermEquiv σ
  norm_map' := fun x => by
    have hsq : ‖pointsPermEquiv σ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Equiv.sum_comp σ fun i => ‖x i‖ ^ 2
    nlinarith [norm_nonneg (pointsPermEquiv σ x), norm_nonneg x]

private theorem fourier_schwartzPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Test n) (q : Points n) :
    (𝓕 (schwartzPerm σ f)) q = (𝓕 f) (pointsPermEquiv σ q) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have h1 : ∀ x : Points n, (schwartzPerm σ f) x = f (pointsPermEquiv σ x) := fun _ => rfl
  simp_rw [h1]
  have hmp := (pointsPermIsometry σ.symm).measurePreserving
  let eσ : Points n ≃ᵐ Points n :=
    (pointsPermIsometry σ.symm).toHomeomorph.toMeasurableEquiv
  have hcomp := hmp.integral_comp' (f := eσ) (fun x : Points n => Real.fourierChar (-inner ℝ x q) • f (pointsPermEquiv σ x))
  rw [← hcomp]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have h1' : pointsPermEquiv σ (eσ y) = y := (pointsPermEquiv σ).right_inv y
  have hinner : inner ℝ (eσ y) q = inner ℝ y (pointsPermEquiv σ q) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    change (∑ i : Fin n, inner ℝ (y (σ.symm i)) (q i)) = ∑ i : Fin n, inner ℝ (y i) (q (σ i))
    rw [← Equiv.sum_comp σ (fun i => inner ℝ (y (σ.symm i)) (q i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [h1', hinner]

/-- Universal `E3` permutation symmetry for `wickGaussianFamily μ` whenever `μ` is even
(`MeasurePreserving Neg.neg μ μ`). -/
theorem wickGaussianFamily_E3 (μ : Measure Event) [μ.HasTemperateGrowth] [SigmaFinite μ]
    (heven : MeasurePreserving (fun p : Event => -p) μ μ) :
    Schwinger.E3 (wickGaussianFamily μ) := by
  intro n v σ f
  refine ⟨schwartzPerm σ f, fun x => schwartzPerm_apply σ f x, ?_⟩
  cases n with
  | zero =>
    change schwartzEval0 (schwartzPerm σ f) = schwartzEval0 f
    rw [schwartzEval0_apply, schwartzEval0_apply, schwartzPerm_apply]
    exact congrArg (⇑f) (Subsingleton.elim _ _)
  | succ m =>
    rw [wickGaussianFamily_apply_succ, wickGaussianFamily_apply_succ]
    have hv : (∏ i : Fin (m + 1), (v ∘ σ) i) = ∏ i : Fin (m + 1), v i :=
      Equiv.prod_comp σ v
    rw [hv]
    refine congrArg (((∏ i : Fin (m + 1), v i : ℝ) : ℂ) * ·) ?_
    let conjPM (τ : Equiv.Perm (Fin (m + 1))) (π : PerfectMatching (m + 1)) : PerfectMatching (m + 1) :=
      ⟨τ * π.1 * τ⁻¹,
       by
         calc
           (τ * π.1 * τ⁻¹) * (τ * π.1 * τ⁻¹) = τ * (π.1 * π.1) * τ⁻¹ := by group
           _ = τ * 1 * τ⁻¹ := by rw [π.2.1]
           _ = 1 := by group,
       fun i h => by
         have h1 : π.1 (τ⁻¹ i) = τ⁻¹ i := by
           have := congrArg (τ⁻¹ : Equiv.Perm (Fin (m + 1))) h
           simpa using this
         exact π.2.2 (τ⁻¹ i) h1⟩
    let eConj : PerfectMatching (m + 1) ≃ PerfectMatching (m + 1) :=
      { toFun := conjPM σ
        invFun := conjPM σ⁻¹
        left_inv := fun π => Subtype.ext (by dsimp [conjPM]; group)
        right_inv := fun π => Subtype.ext (by dsimp [conjPM]; group) }
    rw [← Equiv.sum_comp eConj]
    refine Finset.sum_congr rfl fun π _ => ?_
    set π' := eConj π
    have hπ'_apply : ∀ i : Fin (m + 1), π'.1 (σ i) = σ (π.1 i) := fun i => by
      change (σ * π.1 * σ⁻¹) (σ i) = σ (π.1 i)
      simp
    have hπ'_symm : ∀ i : Fin (m + 1), σ⁻¹ (π'.1 i) = π.1 (σ⁻¹ i) := fun i => by
      change σ⁻¹ ((σ * π.1 * σ⁻¹) i) = π.1 (σ⁻¹ i)
      simp
    have hpt : ∀ p : MatchingPairs π' → Event,
        (𝓕 (schwartzPerm σ f)) (pairEmbed π' p) = (𝓕 f) (pointsPermEquiv σ (pairEmbed π' p)) :=
      fun p => fourier_schwartzPerm σ f (pairEmbed π' p)
    simp_rw [hpt]
    let minPair (π0 : PerfectMatching (m + 1)) (i : Fin (m + 1)) : MatchingPairs π0 :=
      if h : i < π0.1 i then ⟨i, h⟩
      else ⟨π0.1 i, by
        have hlt : π0.1 i < i := lt_of_le_of_ne (not_lt.mp h) (π0.2.2 i)
        simpa [π0.invol i] using hlt⟩
    let idxEquiv : MatchingPairs π' ≃ MatchingPairs π :=
      { toFun := fun a => minPair π (σ⁻¹ a.1)
        invFun := fun b => minPair π' (σ b.1)
        left_inv := fun a => by
          apply Subtype.ext
          dsimp only [minPair]
          by_cases h1 : σ⁻¹ a.1 < π.1 (σ⁻¹ a.1)
          · simp only [h1, ↓reduceDIte]
            split_ifs with hlt
            · change σ (σ⁻¹ a.1) = a.1; simp
            · exact absurd (by simpa using a.2) hlt
          · simp only [h1, ↓reduceDIte]
            have heq : σ (π.1 (σ⁻¹ a.1)) = π'.1 a.1 := by
              have := hπ'_symm a.1; rw [← this]; simp
            have h2 : ¬ π'.1 a.1 < π'.1 (π'.1 a.1) := by
              rw [π'.invol a.1]; exact not_lt.mpr a.2.le
            split_ifs with hlt
            · exact absurd (heq ▸ hlt) h2
            · change π'.1 (σ (π.1 (σ⁻¹ a.1))) = a.1
              rw [heq]; exact π'.invol a.1
        right_inv := fun b => by
          apply Subtype.ext
          dsimp only [minPair]
          by_cases h1 : σ b.1 < π'.1 (σ b.1)
          · simp only [h1, ↓reduceDIte]
            split_ifs with hlt
            · change σ⁻¹ (σ b.1) = b.1; simp
            · exact absurd (by simpa using b.2) hlt
          · simp only [h1, ↓reduceDIte]
            have heq : σ⁻¹ (π'.1 (σ b.1)) = π.1 b.1 := by rw [hπ'_apply]; simp
            have h2 : ¬ π.1 b.1 < π.1 (π.1 b.1) := by
              rw [π.invol b.1]; exact not_lt.mpr b.2.le
            split_ifs with hlt
            · exact absurd (heq ▸ hlt) h2
            · change π.1 (σ⁻¹ (π'.1 (σ b.1))) = b.1
              rw [heq]; exact π.invol b.1 }
    let signFlip (b : MatchingPairs π) : Event ≃ᵐ Event :=
      if σ b.1 < π'.1 (σ b.1) then MeasurableEquiv.refl Event
      else
        { toFun := fun x => -x
          invFun := fun x => -x
          left_inv := neg_neg
          right_inv := neg_neg
          measurable_toFun := measurable_neg
          measurable_invFun := measurable_neg }
    let eMom : (MatchingPairs π' → Event) ≃ᵐ (MatchingPairs π → Event) :=
      (MeasurableEquiv.piCongrLeft (fun _ : MatchingPairs π => Event) idxEquiv).trans
        (MeasurableEquiv.piCongrRight signFlip)
    have hmp1 := measurePreserving_piCongrLeft (fun _ : MatchingPairs π => μ) idxEquiv
    have hmp2_each (b : MatchingPairs π) : MeasurePreserving (signFlip b) μ μ := by
      dsimp only [signFlip]
      split_ifs
      · exact MeasurePreserving.id μ
      · exact heven
    have hmp2 : MeasurePreserving (MeasurableEquiv.piCongrRight signFlip)
        (Measure.pi fun _ : MatchingPairs π => μ) (Measure.pi fun _ : MatchingPairs π => μ) := by
      refine ⟨(MeasurableEquiv.piCongrRight signFlip).measurable, ?_⟩
      have h1 := Measure.pi_map_pi (μ := fun _ : MatchingPairs π => μ)
        (f := fun b : MatchingPairs π => (signFlip b : Event → Event))
        (hμ := fun b => by rw [(hmp2_each b).map_eq]; infer_instance)
        (fun b => (signFlip b).measurable.aemeasurable)
      have hcoe : (MeasurableEquiv.piCongrRight signFlip : (MatchingPairs π → Event) → (MatchingPairs π → Event)) =
          fun p b => signFlip b (p b) := rfl
      rw [hcoe, h1]
      simp [fun b => (hmp2_each b).map_eq]
    have hmp_eMom : MeasurePreserving eMom
        (Measure.pi fun _ : MatchingPairs π' => μ) (Measure.pi fun _ : MatchingPairs π => μ) :=
      hmp2.comp hmp1
    have heMom_apply (p : MatchingPairs π' → Event) (b : MatchingPairs π) :
        eMom p b = signFlip b (p (idxEquiv.symm b)) := by
      change signFlip b ((MeasurableEquiv.piCongrLeft (fun _ : MatchingPairs π => Event) idxEquiv p) b) = _
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    have heq_embed : ∀ p : MatchingPairs π' → Event,
        pointsPermEquiv σ (pairEmbed π' p) = pairEmbed π (eMom p) := by
      intro p
      refine PiLp.ext fun j => ?_
      change pairEmbed π' p (σ j) = pairEmbed π (eMom p) j
      unfold pairEmbed
      by_cases hj : j < π.1 j
      · simp only [hj, ↓reduceDIte]
        rw [heMom_apply]
        by_cases hs : σ j < π'.1 (σ j)
        · simp only [hs, ↓reduceDIte, signFlip]
          congr 1; apply Subtype.ext; simp [idxEquiv, minPair, hs]
        · simp only [hs, ↓reduceDIte, signFlip]
          change -(p _) = -(p _)
          congr 1; congr 1; apply Subtype.ext; simp [idxEquiv, minPair, hs]
      · simp only [hj, ↓reduceDIte]
        rw [heMom_apply]
        have hlt_j : π.1 j < j := lt_of_le_of_ne (not_lt.mp hj) (π.2.2 j)
        have hσ_rel : π'.1 (σ (π.1 j)) = σ j := by rw [hπ'_apply, π.invol j]
        by_cases hs : σ (π.1 j) < π'.1 (σ (π.1 j))
        · have hnot : ¬ σ j < π'.1 (σ j) := by
            rw [hπ'_apply, ← hσ_rel]; exact not_lt.mpr hs.le
          simp only [hnot, ↓reduceDIte, signFlip, hs]
          congr 1; congr 1; apply Subtype.ext
          change π'.1 (σ j) = (minPair π' (σ (π.1 j))).1
          simp only [minPair, hs, ↓reduceDIte]
          exact hπ'_apply j
        · have hlt_s : σ j < π'.1 (σ j) := by
            have h1 : π'.1 (σ (π.1 j)) < σ (π.1 j) :=
              lt_of_le_of_ne (not_lt.mp hs) (π'.2.2 (σ (π.1 j)))
            rw [hσ_rel] at h1
            rwa [hπ'_apply]
          simp only [hlt_s, ↓reduceDIte, signFlip, hs]
          change p _ = -(-(p _))
          rw [neg_neg]
          congr 1; apply Subtype.ext
          change σ j = (minPair π' (σ (π.1 j))).1
          simp only [minPair, hs, ↓reduceDIte]
          exact hσ_rel.symm
    simp_rw [heq_embed]
    exact hmp_eMom.integral_comp' (f := eMom) (fun p => (𝓕 f) (pairEmbed π p))

/-- Fourier transform of reversal + conjugation `schwartzRevStar f`:
`(𝓕 (schwartzRevStar f)) q = star ((𝓕 f) (-(pointsPermEquiv Fin.revPerm q)))`. -/
private theorem fourier_schwartzRevStar {n : ℕ} (f : Test n) (q : Points n) :
    (𝓕 (schwartzRevStar f)) q = star ((𝓕 f) (-(pointsPermEquiv Fin.revPerm q))) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  have h1 : ∀ x : Points n, (schwartzRevStar f) x = star (f (pointsPermEquiv Fin.revPerm x)) :=
    fun _ => rfl
  simp_rw [h1]
  have hmp := (pointsPermIsometry (n := n) Fin.revPerm).measurePreserving
  let eR : Points n ≃ᵐ Points n :=
    (pointsPermIsometry (n := n) Fin.revPerm).toHomeomorph.toMeasurableEquiv
  have hcomp := hmp.integral_comp' (f := eR)
    (fun x : Points n => Real.fourierChar (-inner ℝ x q) • star (f (pointsPermEquiv Fin.revPerm x)))
  rw [← hcomp]
  have hstep : (∫ y : Points n,
      Real.fourierChar (-inner ℝ (eR y) q) • star (f (pointsPermEquiv Fin.revPerm (eR y))) ∂volume) =
      ∫ y : Points n,
        star (Real.fourierChar (-inner ℝ y (-(pointsPermEquiv Fin.revPerm q))) • f y) ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hrev : pointsPermEquiv Fin.revPerm (eR y) = y := by
      refine PiLp.ext fun i => ?_
      change y i.rev.rev = y i
      simp
    have hinner : inner ℝ (eR y) q = inner ℝ y (pointsPermEquiv Fin.revPerm q) := by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      change (∑ i : Fin n, inner ℝ (y i.rev) (q i)) = ∑ i : Fin n, inner ℝ (y i) (q i.rev)
      rw [← Equiv.sum_comp Fin.revPerm (fun i => inner ℝ (y i.rev) (q i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.revPerm_apply]
    rw [hrev, hinner, inner_neg_right, neg_neg]
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, star_mul, mul_comm (star (f y))]
    congr 1
    change (Real.fourierChar (-inner ℝ y (pointsPermEquiv Fin.revPerm q)) : ℂ) =
      star (Real.fourierChar (inner ℝ y (pointsPermEquiv Fin.revPerm q)) : ℂ)
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  rw [hstep]
  have hint : Integrable (fun y : Points n =>
      Real.fourierChar (-inner ℝ y (-(pointsPermEquiv Fin.revPerm q))) • f y) volume := by
    refine (f.integrable (μ := volume)).norm.mono' ?_ (ae_of_all _ fun y => ?_)
    · have hc : Continuous (fun y : Points n =>
          Real.fourierChar (-inner ℝ y (-(pointsPermEquiv Fin.revPerm q))) • f y) :=
        ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg).smul f.continuous)
      exact hc.aestronglyMeasurable
    · rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
  simpa [Complex.star_def] using hcomm

/-- Universal `W3` Hermiticity for `wickGaussianFamily μ`: holds for EVERY temperate measure `μ`
on `Event` (no evenness required, including one-sided forward-hyperboloid measures!). -/
theorem wickGaussianFamily_W3 (μ : Measure Event) [μ.HasTemperateGrowth] [SigmaFinite μ] :
    Wightman.W3 (wickGaussianFamily μ) := by
  intro n v f
  refine ⟨schwartzRevStar f, fun x => schwartzRevStar_apply f x, ?_⟩
  cases n with
  | zero =>
    change schwartzEval0 (schwartzRevStar f) = star (schwartzEval0 f)
    rw [schwartzEval0_apply, schwartzEval0_apply, schwartzRevStar_apply]
    exact congrArg (fun x => star (f x)) (Subsingleton.elim _ _)
  | succ m =>
    rw [wickGaussianFamily_apply_succ, wickGaussianFamily_apply_succ]
    have hv : (∏ i : Fin (m + 1), (v ∘ Fin.rev) i) = ∏ i : Fin (m + 1), v i :=
      Equiv.prod_comp Fin.revPerm v
    rw [hv, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm _ (((∏ i, v i : ℝ) : ℂ))]
    refine congrArg (((∏ i : Fin (m + 1), v i : ℝ) : ℂ) * ·) ?_
    rw [map_sum]
    let revPM (π : PerfectMatching (m + 1)) : PerfectMatching (m + 1) :=
      ⟨Fin.revPerm * π.1 * Fin.revPerm,
       by
         have hrev2 : (Fin.revPerm : Equiv.Perm (Fin (m + 1))) * Fin.revPerm = 1 := by
           ext i; simp [Fin.revPerm_apply]
         calc
           (Fin.revPerm * π.1 * Fin.revPerm) * (Fin.revPerm * π.1 * Fin.revPerm)
               = Fin.revPerm * π.1 * (Fin.revPerm * Fin.revPerm) * π.1 * Fin.revPerm := by group
           _ = Fin.revPerm * (π.1 * π.1) * Fin.revPerm := by rw [hrev2]; group
           _ = Fin.revPerm * Fin.revPerm := by rw [π.2.1]; group
           _ = 1 := hrev2,
       fun i h => by
         have h1 : π.1 i.rev = i.rev := by
           have := congrArg Fin.rev h
           simpa [Fin.revPerm_apply] using this
         exact π.2.2 i.rev h1⟩
    let eRev : PerfectMatching (m + 1) ≃ PerfectMatching (m + 1) :=
      { toFun := revPM
        invFun := revPM
        left_inv := fun π => Subtype.ext (by ext i; simp [revPM, Fin.revPerm_apply])
        right_inv := fun π => Subtype.ext (by ext i; simp [revPM, Fin.revPerm_apply]) }
    rw [← Equiv.sum_comp eRev]
    refine Finset.sum_congr rfl fun π _ => ?_
    set π' := eRev π
    have hπ'_apply (i : Fin (m + 1)) : π'.1 i = (π.1 i.rev).rev := rfl
    have hrev_lt {a b : Fin (m + 1)} : a < b ↔ b.rev < a.rev := by
      rw [Fin.lt_def, Fin.lt_def, Fin.val_rev, Fin.val_rev]; omega
    let idxRev : MatchingPairs π' ≃ MatchingPairs π :=
      { toFun := fun a => ⟨(π'.1 a.1).rev, by
          have h1 : π.1 (π'.1 a.1).rev = a.1.rev := by rw [hπ'_apply, Fin.rev_rev, π.invol]
          rw [h1]; exact hrev_lt.mp a.2⟩
        invFun := fun b => ⟨(π.1 b.1).rev, by
          have h1 : π'.1 (π.1 b.1).rev = b.1.rev := by rw [hπ'_apply, Fin.rev_rev, π.invol]
          rw [h1]; exact hrev_lt.mp b.2⟩
        left_inv := fun a => Subtype.ext (by
          change (π.1 (π'.1 a.1).rev).rev = a.1
          rw [hπ'_apply, Fin.rev_rev, π.invol, Fin.rev_rev])
        right_inv := fun b => Subtype.ext (by
          change (π'.1 (π.1 b.1).rev).rev = b.1
          rw [hπ'_apply, Fin.rev_rev, Fin.rev_rev, π.invol]) }
    let eMom : (MatchingPairs π' → Event) ≃ᵐ (MatchingPairs π → Event) :=
      MeasurableEquiv.piCongrLeft (fun _ : MatchingPairs π => Event) idxRev
    have hmp := measurePreserving_piCongrLeft (fun _ : MatchingPairs π => μ) idxRev
    have heq_embed : ∀ p : MatchingPairs π' → Event,
        -(pointsPermEquiv Fin.revPerm (pairEmbed π' p)) = pairEmbed π (eMom p) := by
      intro p
      refine PiLp.ext fun j => ?_
      change -(pairEmbed π' p j.rev) = pairEmbed π (eMom p) j
      have heMom_apply (b : MatchingPairs π) : eMom p b = p (idxRev.symm b) := by
        simp [eMom, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
      unfold pairEmbed
      by_cases hj : j < π.1 j
      · have hnot : ¬ j.rev < π'.1 j.rev := by
          rw [hπ'_apply, Fin.rev_rev]
          exact not_lt.mpr (hrev_lt.mp hj).le
        simp only [hj, hnot, ↓reduceDIte, neg_neg]
        rw [heMom_apply]
        congr 1; apply Subtype.ext
        change π'.1 j.rev = (π.1 j).rev
        rw [hπ'_apply, Fin.rev_rev]
      · have hlt_j : π.1 j < j := lt_of_le_of_ne (not_lt.mp hj) (π.2.2 j)
        have hlt_rev : j.rev < π'.1 j.rev := by
          rw [hπ'_apply, Fin.rev_rev]
          exact hrev_lt.mp hlt_j
        simp only [hj, hlt_rev, ↓reduceDIte]
        rw [heMom_apply]
        congr 1; congr 1; apply Subtype.ext
        change j.rev = (π.1 (π.1 j)).rev
        rw [π.invol]
    have hpt : ∀ p : MatchingPairs π' → Event,
        (𝓕 (schwartzRevStar f)) (pairEmbed π' p) = star ((𝓕 f) (pairEmbed π (eMom p))) := by
      intro p
      rw [fourier_schwartzRevStar, heq_embed]
    simp_rw [hpt]
    have hmp_int := hmp.integral_comp' (f := eMom) (fun p => star ((𝓕 f) (pairEmbed π p)))
    rw [hmp_int]
    have : (matchingMeasure μ π).HasTemperateGrowth := matchingMeasure_hasTemperateGrowth μ π
    have hint_map : Integrable (⇑(𝓕 f : Test (m + 1))) (matchingMeasure μ π) :=
      SchwartzMap.integrable (μ := matchingMeasure μ π) (𝓕 f)
    have hint : Integrable (fun p : MatchingPairs π → Event => (𝓕 f) (pairEmbed π p))
        (Measure.pi fun _ : MatchingPairs π => μ) :=
      hint_map.comp_measurable (measurable_pairEmbed π)
    have hcomm := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hint
    simpa [Complex.star_def] using hcomm

/-- Exact partial-sum identity for `pairEmbed π p`: summing `pairEmbed π p r` over `r ≤ j`
cancels all internal pairs `r, π r ≤ j`, leaving ONLY the open cross-pairs `a.1 ≤ j < π a.1`! -/
private theorem pairEmbed_partial_sum {n : ℕ} (π : PerfectMatching n)
    (p : MatchingPairs π → Event) (j : Fin n) :
    (∑ r ∈ Finset.Iic j, pairEmbed π p r) =
      ∑ a ∈ Finset.univ.filter (fun a : MatchingPairs π => a.1 ≤ j ∧ j < π.1 a.1), p a := by
  classical
  have hsplit : (∑ r ∈ Finset.Iic j, pairEmbed π p r) =
      (∑ r ∈ (Finset.Iic j).filter (fun r => j < π.1 r), pairEmbed π p r) +
      (∑ r ∈ (Finset.Iic j).filter (fun r => ¬ j < π.1 r), pairEmbed π p r) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Iic j) (fun r => j < π.1 r) _).symm
  rw [hsplit]
  have hclosed : (∑ r ∈ (Finset.Iic j).filter (fun r => ¬ j < π.1 r), pairEmbed π p r) = 0 := by
    let S := (Finset.Iic j).filter (fun r => ¬ j < π.1 r)
    have hmem : ∀ r ∈ S, π.1 r ∈ S := by
      intro r hr
      simp only [S, Finset.mem_filter, Finset.mem_Iic, not_lt] at hr ⊢
      exact ⟨hr.2, by rw [π.invol r]; exact hr.1⟩
    have hneg : ∀ r : Fin n, pairEmbed π p (π.1 r) = -(pairEmbed π p r) := by
      intro r
      unfold pairEmbed
      by_cases h : r < π.1 r
      · have h' : ¬ π.1 r < π.1 (π.1 r) := by rw [π.invol r]; exact not_lt.mpr h.le
        simp only [h, h', ↓reduceDIte]
        congr 1; exact congrArg p (Subtype.ext (π.invol r))
      · have hlt : π.1 r < r := lt_of_le_of_ne (not_lt.mp h) (π.2.2 r)
        have h' : π.1 r < π.1 (π.1 r) := by rw [π.invol r]; exact hlt
        simp only [h, h', ↓reduceDIte, neg_neg]
    have hbij : (∑ r ∈ S, pairEmbed π p (π.1 r)) = ∑ r ∈ S, pairEmbed π p r := by
      refine Finset.sum_bij (fun r _ => π.1 r) hmem (fun r₁ _ r₂ _ h => π.1.injective h)
        (fun r hr => ⟨π.1 r, hmem r hr, π.invol r⟩) (fun _ _ => rfl)
    have hsum : (∑ r ∈ S, pairEmbed π p r) = -(∑ r ∈ S, pairEmbed π p r) := by
      calc
        (∑ r ∈ S, pairEmbed π p r) = ∑ r ∈ S, pairEmbed π p (π.1 r) := hbij.symm
        _ = ∑ r ∈ S, -(pairEmbed π p r) := Finset.sum_congr rfl fun r _ => hneg r
        _ = -(∑ r ∈ S, pairEmbed π p r) := by rw [Finset.sum_neg_distrib]
    have h2 : (2 : ℝ) • (∑ r ∈ S, pairEmbed π p r) = 0 := by
      rw [two_smul]
      calc
        (∑ r ∈ S, pairEmbed π p r) + (∑ r ∈ S, pairEmbed π p r)
            = (∑ r ∈ S, pairEmbed π p r) + -(∑ r ∈ S, pairEmbed π p r) := by rw [← hsum]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hclosed, add_zero]
  refine Finset.sum_bij
    (fun r hr => ⟨r, lt_of_le_of_lt (Finset.mem_Iic.mp (Finset.mem_filter.mp hr).1)
      (Finset.mem_filter.mp hr).2⟩)
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_univ, true_and] at hr ⊢
      exact hr)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ha.1, ha.2⟩, Subtype.ext rfl⟩)
    (fun r hr => by
      have hlt : r < π.1 r :=
        lt_of_le_of_lt (Finset.mem_Iic.mp (Finset.mem_filter.mp hr).1) (Finset.mem_filter.mp hr).2
      unfold pairEmbed
      simp only [hlt, ↓reduceDIte])

/-- **Universal Full `n`-Point Mass-Gap Spectrum Theorem (`wickGaussianFamily_hasMassGap`)**:
whenever `0 < Δ` and `μ` is supported on `futureMass Δ`, `wickGaussianFamily μ` satisfies
`WightmanHasMassGap` at `Δ` (and therefore `Wightman.W2`) for **ALL `n : ℕ`**! -/
theorem wickGaussianFamily_hasMassGap (μ : Measure Event) [μ.HasTemperateGrowth] [SigmaFinite μ]
    {Δ : ℝ} (hΔ : 0 < Δ) (hsupp : ∀ᵐ p ∂μ, futureMass Δ p) :
    WightmanHasMassGap (wickGaussianFamily μ) Δ := by
  refine ⟨hΔ, fun n v f hdisj => ?_⟩
  cases n with
  | zero =>
    have hmem : (0 : Points 0) ∈ { p : Points 0 | gappedMomenta Δ p } := gappedMomenta_zero
    have hnot : (0 : Points 0) ∉ tsupport f := Set.disjoint_right.mp hdisj hmem
    have hf0 : f 0 = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hfeq : f = 0 := by ext x; rw [Subsingleton.elim x 0]; exact hf0
    have hfinv : (𝓕⁻ (0 : Test 0)) = 0 := by
      ext x; change (𝓕⁻ (0 : Test 0)) x = 0; rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; simp
    rw [hfeq, hfinv]
    exact schwartzEval0_apply 0
  | succ m =>
    rw [wickGaussianFamily_apply_succ]
    have hsum0 : (∑ π : PerfectMatching (m + 1),
        ∫ p : MatchingPairs π → Event, (𝓕 (𝓕⁻ f)) (pairEmbed π p) ∂Measure.pi fun _ => μ) = 0 := by
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [FourierInvPair.fourier_fourierInv_eq f]
      have hae_each : ∀ a : MatchingPairs π,
          ∀ᵐ p ∂(Measure.pi fun _ : MatchingPairs π => μ), futureMass Δ (p a) := by
        intro a
        rw [ae_iff]
        have hzero : μ { x : Event | ¬ futureMass Δ x } = 0 := ae_iff.mp hsupp
        let s : MatchingPairs π → Set Event :=
          Function.update (fun _ => Set.univ) a { x : Event | ¬ futureMass Δ x }
        have hsub : { p : MatchingPairs π → Event | ¬ futureMass Δ (p a) } ⊆ Set.univ.pi s := by
          intro p hp b _
          by_cases hba : b = a
          · subst hba; simpa [s] using hp
          · simp [s, hba]
        have hmeas0 : (Measure.pi fun _ : MatchingPairs π => μ) (Set.univ.pi s) = 0 := by
          rw [Measure.pi_pi]
          refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
          simpa [s] using hzero
        exact measure_mono_null hsub hmeas0
      have hae_all : ∀ᵐ p ∂(Measure.pi fun _ : MatchingPairs π => μ),
          ∀ a : MatchingPairs π, futureMass Δ (p a) := ae_all_iff.mpr hae_each
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae_all] with p hp
      have hgapped : gappedMomenta Δ (pairEmbed π p) := by
        refine ⟨pairEmbed_sum_zero π p, fun j => ?_⟩
        rw [pairEmbed_partial_sum π p j]
        let S := Finset.univ.filter (fun a : MatchingPairs π => a.1 ≤ j ∧ j < π.1 a.1)
        have hsum_fm : ∀ T : Finset (MatchingPairs π), T.Nonempty → futureMass Δ (∑ a ∈ T, p a) := by
          intro T
          classical
          induction T using Finset.induction_on with
          | empty => intro h; exact absurd h Finset.not_nonempty_empty
          | insert a T ha ih =>
            intro _
            rw [Finset.sum_insert ha]
            by_cases hTe : T = ∅
            · subst hTe; simpa using hp a
            · exact futureMass_add hΔ (hp a) (ih (Finset.nonempty_iff_ne_empty.mpr hTe))
        by_cases hS : S = ∅
        · left; simp [S, hS]
        · right; exact hsum_fm S (Finset.nonempty_iff_ne_empty.mpr hS)
      exact image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj hgapped)
    rw [hsum0, mul_zero]

-- ---------------------------------------------------------------------
-- Universal Tensor Fourier Factorization & `IsGaussian4` (`U₄ = 0`)
-- ---------------------------------------------------------------------

private theorem points_volume_eq_map_pi : ∀ n : ℕ,
    (volume : Measure (Points n)) = Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin n => volume)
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
    have hmap_univ : (Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin 0 => (volume : Measure Event))) Set.univ = 1 := by
      rw [Measure.map_apply (PiLp.continuous_toLp 2 _).measurable MeasurableSet.univ]
      simp
    ext s hs
    by_cases h0 : (0 : Points 0) ∈ s
    · have hs_univ : s = Set.univ := by ext x; simp [Subsingleton.elim x 0, h0]
      rw [hs_univ, heq_univ, hmap_univ]
    · have hs_emp : s = ∅ := by ext x; simp [Subsingleton.elim x 0, h0]
      rw [hs_emp, measure_empty, measure_empty]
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
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
            rw [PiLp.inner_apply, Fin.sum_univ_succ, WithLp.prod_inner_apply, PiLp.inner_apply]
            rfl
          nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ => Event) q.ofLp.1 q.ofLp.2.ofLp)),
            norm_nonneg q] }
    have hmp_iso := eIso.measurePreserving
    have hmp_lp := WithLp.volume_preserving_toLp Event (Points k)
    have hmp_succ := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure Event)) 0
    have ih := points_volume_eq_map_pi k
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
              ((volume : Measure Event).prod (Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin k => volume)))) := by
              rw [ih]
        _ = Measure.map (fun q : Event × (Fin k → Event) => eIso (WithLp.toLp 2 (q.1, WithLp.toLp 2 q.2)))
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
        _ = Measure.map (fun q : Event × (Fin k → Event) => WithLp.toLp 2 (Fin.cons q.1 q.2))
              ((volume : Measure Event).prod (Measure.pi fun _ : Fin k => volume)) := rfl
    rw [h1, ← hmp_succ.map_eq, Measure.map_map]
    · congr 1
      funext x
      refine PiLp.ext fun i => ?_
      refine Fin.cases rfl (fun _ => rfl) i
    · refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
      refine Measurable.of_eval fun i => ?_
      refine Fin.cases measurable_fst (fun j => (measurable_pi_apply j).comp measurable_snd) i
    · exact (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Event) 0).measurable

/-- Exact Fourier factorization of an `n`-fold product test `∏ i, f i (x i)` on `Points n`! -/
private theorem fourier_prod_fin {n : ℕ} (f : Fin n → Test 1) (F : Test n)
    (hF : ∀ x : Points n, F x = ∏ i : Fin n, f i (WithLp.toLp 2 fun _ : Fin 1 => x i))
    (q : Points n) :
    (𝓕 F) q = ∏ i : Fin n, (𝓕 (f i)) (WithLp.toLp 2 fun _ : Fin 1 => q i) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq']
  rw [points_volume_eq_map_pi n, integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
  · have hpt : ∀ x : Fin n → Event,
        Complex.exp (((-2 * Real.pi * inner ℝ (WithLp.toLp 2 x) q : ℝ) : ℂ) * Complex.I) •
          F (WithLp.toLp 2 x) =
        ∏ i : Fin n,
          (Complex.exp (((-2 * Real.pi * inner ℝ (x i) (q i) : ℝ) : ℂ) * Complex.I) •
            f i (WithLp.toLp 2 fun _ : Fin 1 => x i)) := by
      intro x
      rw [hF, PiLp.inner_apply, Finset.mul_sum]
      simp only [smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum,
        Finset.prod_mul_distrib]
    simp_rw [hpt]
    rw [integral_fintype_prod_eq_prod
      (f := fun i (y : Event) =>
        Complex.exp (((-2 * Real.pi * inner ℝ y (q i) : ℝ) : ℂ) * Complex.I) •
          f i (WithLp.toLp 2 fun _ : Fin 1 => y))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', points_volume_eq_map_pi 1,
      integral_map (PiLp.continuous_toLp 2 _).measurable.aemeasurable]
    · let e1 : Event ≃ᵐ (Fin 1 → Event) :=
        { toFun := fun y _ => y
          invFun := fun z => z 0
          left_inv := fun _ => rfl
          right_inv := fun z => funext fun j => congrArg z (Subsingleton.elim j 0).symm
          measurable_toFun := Measurable.of_eval fun _ => measurable_id
          measurable_invFun := measurable_pi_apply 0 }
      have hmp1 : MeasurePreserving e1 (volume : Measure Event) (Measure.pi fun _ : Fin 1 => volume) := by
        refine ⟨e1.measurable, ?_⟩
        symm
        refine Measure.pi_eq fun s hs => ?_
        rw [Measure.map_apply e1.measurable (MeasurableSet.univ_pi hs)]
        have hpre : e1 ⁻¹' Set.univ.pi s = s 0 := by
          ext y
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, e1]
          exact ⟨fun h => h 0, fun h j => by rw [Subsingleton.elim j 0]; exact h⟩
        rw [hpre, Fin.prod_univ_one]
      rw [← hmp1.integral_comp' (f := e1)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [e1, PiLp.inner_apply]
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner continuous_const))).mul
          continuous_const)).smul (f i).continuous).aestronglyMeasurable
  · exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)).smul F.continuous).aestronglyMeasurable

/-- Unique perfect matching of `Fin 2`: `Equiv.swap 0 1`. -/
def pm2 : PerfectMatching 2 :=
  ⟨Equiv.swap (0 : Fin 2) 1, by decide, by decide⟩

theorem perfectMatching_two_eq (π : PerfectMatching 2) : π = pm2 := by
  apply Subtype.ext
  have h0 : π.1 0 ≠ 0 := π.2.2 0
  have h1 : π.1 1 ≠ 1 := π.2.2 1
  have hπ0 : π.1 0 = 1 := by generalize hk : π.1 0 = k; fin_cases k <;> simp_all
  have hπ1 : π.1 1 = 0 := by rw [← hπ0]; exact π.invol 0
  ext i; fin_cases i <;> simp [pm2, hπ0, hπ1]

/-- The three exact perfect matchings of `Fin 4`: `(0 1)(2 3)`, `(0 2)(1 3)`, `(0 3)(1 2)`. -/
def pm4_01 : PerfectMatching 4 :=
  ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3, by decide, by decide⟩

def pm4_02 : PerfectMatching 4 :=
  ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3, by decide, by decide⟩

def pm4_03 : PerfectMatching 4 :=
  ⟨Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2, by decide, by decide⟩

private theorem pm4_01_val : pm4_01.1 0 = 1 ∧ pm4_01.1 1 = 0 ∧ pm4_01.1 2 = 3 ∧ pm4_01.1 3 = 2 := by
  decide

private theorem pm4_02_val : pm4_02.1 0 = 2 ∧ pm4_02.1 1 = 3 ∧ pm4_02.1 2 = 0 ∧ pm4_02.1 3 = 1 := by
  decide

private theorem pm4_03_val : pm4_03.1 0 = 3 ∧ pm4_03.1 1 = 2 ∧ pm4_03.1 2 = 1 ∧ pm4_03.1 3 = 0 := by
  decide

theorem perfectMatching_four_univ :
    (Finset.univ : Finset (PerfectMatching 4)) = {pm4_01, pm4_02, pm4_03} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have h0 : π.1 0 ≠ 0 := π.2.2 0
  have hinv := π.invol
  have hne := π.2.2
  generalize hπ0 : π.1 0 = k0
  fin_cases k0
  · exact absurd hπ0 h0
  · left; apply Subtype.ext
    have hπ0' : π.1 0 = 1 := hπ0
    have h1 : π.1 1 = 0 := by rw [← hπ0']; exact hinv 0
    have h2 : π.1 2 = 3 := by
      generalize hk2 : π.1 2 = k2; fin_cases k2
      · exact absurd (π.1.injective (hk2.trans h1.symm)) (by decide)
      · exact absurd (π.1.injective (hk2.trans hπ0'.symm)) (by decide)
      · exact absurd hk2 (hne 2)
      · rfl
    have h3 : π.1 3 = 2 := by rw [← h2]; exact hinv 2
    ext i; fin_cases i <;> simp [pm4_01_val, hπ0', h1, h2, h3]
  · right; left; apply Subtype.ext
    have hπ0' : π.1 0 = 2 := hπ0
    have h2 : π.1 2 = 0 := by rw [← hπ0']; exact hinv 0
    have h1 : π.1 1 = 3 := by
      generalize hk1 : π.1 1 = k1; fin_cases k1
      · exact absurd (π.1.injective (hk1.trans h2.symm)) (by decide)
      · exact absurd hk1 (hne 1)
      · exact absurd (π.1.injective (hk1.trans hπ0'.symm)) (by decide)
      · rfl
    have h3 : π.1 3 = 1 := by rw [← h1]; exact hinv 1
    ext i; fin_cases i <;> simp [pm4_02_val, hπ0', h1, h2, h3]
  · right; right; apply Subtype.ext
    have hπ0' : π.1 0 = 3 := hπ0
    have h3 : π.1 3 = 0 := by rw [← hπ0']; exact hinv 0
    have h1 : π.1 1 = 2 := by
      generalize hk1 : π.1 1 = k1; fin_cases k1
      · exact absurd (π.1.injective (hk1.trans h3.symm)) (by decide)
      · exact absurd hk1 (hne 1)
      · rfl
      · exact absurd (π.1.injective (hk1.trans hπ0'.symm)) (by decide)
    have h2 : π.1 2 = 1 := by rw [← h1]; exact hinv 1
    ext i; fin_cases i <;> simp [pm4_03_val, hπ0', h1, h2, h3]

/-- Exact 2-point single-integral formula for `wickGaussianFamily μ` on a product test `f₀ ⊗ f₁`. -/
private theorem wickGaussianFamily_two_prod (μ : Measure Event)
    [μ.HasTemperateGrowth] [SigmaFinite μ] (v : Fin 2 → ℝ) (f₀ f₁ : Test 1) (f2 : Test 2)
    (hf2 : ∀ x, f2 x = Schwinger.prodTensor2 f₀ f₁ x) :
    wickGaussianFamily μ 2 v f2 =
      ((v 0 * v 1 : ℝ) : ℂ) *
        ∫ p : Event, (𝓕 f₀) (WithLp.toLp 2 fun _ : Fin 1 => p) *
          (𝓕 f₁) (WithLp.toLp 2 fun _ : Fin 1 => -p) ∂μ := by
  rw [wickGaussianFamily_apply_succ]
  have hv : (∏ i : Fin 2, v i) = v 0 * v 1 := Fin.prod_univ_two v
  rw [hv]
  refine congrArg (((v 0 * v 1 : ℝ) : ℂ) * ·) ?_
  have huniv : (Finset.univ : Finset (PerfectMatching 2)) = {pm2} := by
    ext π; simp [perfectMatching_two_eq π]
  rw [huniv, Finset.sum_singleton]
  have hf_prod : ∀ q : Points 2,
      (𝓕 f2) q = (𝓕 f₀) (WithLp.toLp 2 fun _ : Fin 1 => q 0) *
        (𝓕 f₁) (WithLp.toLp 2 fun _ : Fin 1 => q 1) := by
    intro q
    have h := fourier_prod_fin ![f₀, f₁] f2 (fun x => by
      rw [hf2 x, Fin.prod_univ_two]; rfl) q
    simpa [Fin.prod_univ_two] using h
  simp_rw [hf_prod]
  let idx0 : MatchingPairs pm2 := ⟨0, by decide⟩
  have huniq : ∀ a : MatchingPairs pm2, a = idx0 := by
    intro ⟨i, hi⟩; fin_cases i
    · rfl
    · exact absurd hi (by decide)
  let e1 : Event ≃ᵐ (MatchingPairs pm2 → Event) :=
    { toFun := fun y _ => y
      invFun := fun z => z idx0
      left_inv := fun _ => rfl
      right_inv := fun z => funext fun a => congrArg z (huniq a).symm
      measurable_toFun := Measurable.of_eval fun _ => measurable_id
      measurable_invFun := measurable_pi_apply idx0 }
  have hmp : MeasurePreserving e1 μ (Measure.pi fun _ : MatchingPairs pm2 => μ) := by
    refine ⟨e1.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply e1.measurable (MeasurableSet.univ_pi hs)]
    have hpre : e1 ⁻¹' Set.univ.pi s = s idx0 := by
      ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, e1]
      exact ⟨fun h => h idx0, fun h a => by rw [huniq a]; exact h⟩
    have hcard : (Finset.univ : Finset (MatchingPairs pm2)) = {idx0} := by
      ext a; simp [huniq a]
    rw [hpre, hcard, Finset.prod_singleton]
  rw [← hmp.integral_comp' (f := e1)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  have h0 : pairEmbed pm2 (e1 p) 0 = p := by
    unfold pairEmbed
    have hlt : (0 : Fin 2) < pm2.1 0 := by decide
    simp only [hlt, ↓reduceDIte]; rfl
  have h1 : pairEmbed pm2 (e1 p) 1 = -p := by
    unfold pairEmbed
    have hlt : ¬ (1 : Fin 2) < pm2.1 1 := by decide
    simp only [hlt, ↓reduceDIte]; rfl
  rw [h0, h1]

/-- Helper splitting a 2-pair matching integral over `MatchingPairs π` (`{a₀, a₁}`) into a product
of two 1-pair `Event` integrals! -/
private theorem wickGaussian_pair4_split (μ : Measure Event) [SigmaFinite μ]
    (π : PerfectMatching 4) (a₀ a₁ : MatchingPairs π) (hne : a₀ ≠ a₁)
    (huniv : (Finset.univ : Finset (MatchingPairs π)) = {a₀, a₁})
    (G₀ G₁ : Event → ℂ) :
    (∫ p : MatchingPairs π → Event, G₀ (p a₀) * G₁ (p a₁) ∂Measure.pi fun _ => μ) =
      (∫ p : Event, G₀ p ∂μ) * (∫ p : Event, G₁ p ∂μ) := by
  let fpair (a : MatchingPairs π) (x : Event) : ℂ := if a = a₀ then G₀ x else G₁ x
  have hpt : ∀ p : MatchingPairs π → Event,
      G₀ (p a₀) * G₁ (p a₁) = ∏ a : MatchingPairs π, fpair a (p a) := by
    intro p
    rw [huniv, Finset.prod_pair hne]
    simp [fpair, Ne.symm hne]
  simp_rw [hpt]
  rw [integral_fintype_prod_eq_prod]
  rw [huniv, Finset.prod_pair hne]
  simp [fpair, Ne.symm hne]

/-- **Universal Exact Gaussianity (`wickGaussianFamily_isGaussian4`)**:
for EVERY temperate sigma-finite measure `μ` on `Event = ℝ⁴` (Euclidean OR Minkowski),
`wickGaussianFamily μ` satisfies `Schwinger.IsGaussian4`, hence `¬ Schwinger.IsInteracting4`
(ALL 4-point Ursell cumulants vanish identically: `U₄ = 0`)! -/
theorem wickGaussianFamily_isGaussian4 (μ : Measure Event) [μ.HasTemperateGrowth] [SigmaFinite μ] :
    Schwinger.IsGaussian4 (wickGaussianFamily μ) ∧
      ¬ Schwinger.IsInteracting4 (wickGaussianFamily μ) := by
  have hg : Schwinger.IsGaussian4 (wickGaussianFamily μ) := by
    intro v f f4 f01 f23 f02 f13 f03 f12 hf4 hf01 hf23 hf02 hf13 hf03 hf12
    rw [wickGaussianFamily_apply_succ, perfectMatching_four_univ]
    have hdisj01 : pm4_01 ≠ pm4_02 := by intro h; exact absurd (congrArg (fun x => x.1 0) h) (by decide)
    have hdisj02 : pm4_01 ≠ pm4_03 := by intro h; exact absurd (congrArg (fun x => x.1 0) h) (by decide)
    have hdisj12 : pm4_02 ≠ pm4_03 := by intro h; exact absurd (congrArg (fun x => x.1 0) h) (by decide)
    rw [Finset.sum_insert (by simp [hdisj01, hdisj02]), Finset.sum_insert (by simp [hdisj12]),
      Finset.sum_singleton]
    have hf4_four : ∀ q : Points 4,
        (𝓕 f4) q =
          (𝓕 (f 0)) (WithLp.toLp 2 fun _ : Fin 1 => q 0) *
          (𝓕 (f 1)) (WithLp.toLp 2 fun _ : Fin 1 => q 1) *
          (𝓕 (f 2)) (WithLp.toLp 2 fun _ : Fin 1 => q 2) *
          (𝓕 (f 3)) (WithLp.toLp 2 fun _ : Fin 1 => q 3) := by
      intro q
      rw [fourier_prod_fin f f4 hf4 q, Fin.prod_univ_four]
    let G (a b : Fin 4) (p : Event) : ℂ :=
      (𝓕 (f a)) (WithLp.toLp 2 fun _ : Fin 1 => p) *
        (𝓕 (f b)) (WithLp.toLp 2 fun _ : Fin 1 => -p)
    let I (a b : Fin 4) : ℂ := ∫ p : Event, G a b p ∂μ
    have hT01 : (∫ p : MatchingPairs pm4_01 → Event, (𝓕 f4) (pairEmbed pm4_01 p) ∂Measure.pi fun _ => μ) =
        I 0 1 * I 2 3 := by
      let a₀ : MatchingPairs pm4_01 := ⟨0, by decide⟩
      let a₁ : MatchingPairs pm4_01 := ⟨2, by decide⟩
      have hu : (Finset.univ : Finset (MatchingPairs pm4_01)) = {a₀, a₁} := by
        ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        fin_cases i
        · left; rfl
        · exact absurd hi (by decide)
        · right; rfl
        · exact absurd hi (by decide)
      have hpt : ∀ p : MatchingPairs pm4_01 → Event,
          (𝓕 f4) (pairEmbed pm4_01 p) = G 0 1 (p a₀) * G 2 3 (p a₁) := by
        intro p
        rw [hf4_four]
        have h0 : pairEmbed pm4_01 p 0 = p a₀ := by
          unfold pairEmbed; have h : (0 : Fin 4) < pm4_01.1 0 := by decide
          simp only [h, ↓reduceDIte]; rfl
        have h1 : pairEmbed pm4_01 p 1 = -(p a₀) := by
          unfold pairEmbed; have h : ¬ (1 : Fin 4) < pm4_01.1 1 := by decide
          simp only [h, ↓reduceDIte]
          exact congrArg (fun x => -(p x)) (Subtype.ext pm4_01_val.2.1)
        have h2 : pairEmbed pm4_01 p 2 = p a₁ := by
          unfold pairEmbed; have h : (2 : Fin 4) < pm4_01.1 2 := by decide
          simp only [h, ↓reduceDIte]; rfl
        have h3 : pairEmbed pm4_01 p 3 = -(p a₁) := by
          unfold pairEmbed; have h : ¬ (3 : Fin 4) < pm4_01.1 3 := by decide
          simp only [h, ↓reduceDIte]
          exact congrArg (fun x => -(p x)) (Subtype.ext pm4_01_val.2.2.2)
        rw [h0, h1, h2, h3]; dsimp only [G]; ring
      simp_rw [hpt]
      exact wickGaussian_pair4_split μ pm4_01 a₀ a₁ (by decide) hu (G 0 1) (G 2 3)
    have hT02 : (∫ p : MatchingPairs pm4_02 → Event, (𝓕 f4) (pairEmbed pm4_02 p) ∂Measure.pi fun _ => μ) =
        I 0 2 * I 1 3 := by
      let a₀ : MatchingPairs pm4_02 := ⟨0, by decide⟩
      let a₁ : MatchingPairs pm4_02 := ⟨1, by decide⟩
      have hu : (Finset.univ : Finset (MatchingPairs pm4_02)) = {a₀, a₁} := by
        ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        fin_cases i
        · left; rfl
        · right; rfl
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
      have hpt : ∀ p : MatchingPairs pm4_02 → Event,
          (𝓕 f4) (pairEmbed pm4_02 p) = G 0 2 (p a₀) * G 1 3 (p a₁) := by
        intro p
        rw [hf4_four]
        have h0 : pairEmbed pm4_02 p 0 = p a₀ := by
          unfold pairEmbed; have h : (0 : Fin 4) < pm4_02.1 0 := by decide
          simp only [h, ↓reduceDIte]; rfl
        have h1 : pairEmbed pm4_02 p 1 = p a₁ := by
          unfold pairEmbed; have h : (1 : Fin 4) < pm4_02.1 1 := by decide
          simp only [h, ↓reduceDIte]; rfl
        have h2 : pairEmbed pm4_02 p 2 = -(p a₀) := by
          unfold pairEmbed; have h : ¬ (2 : Fin 4) < pm4_02.1 2 := by decide
          simp only [h, ↓reduceDIte]
          exact congrArg (fun x => -(p x)) (Subtype.ext pm4_02_val.2.2.1)
        have h3 : pairEmbed pm4_02 p 3 = -(p a₁) := by
          unfold pairEmbed; have h : ¬ (3 : Fin 4) < pm4_02.1 3 := by decide
          simp only [h, ↓reduceDIte]
          exact congrArg (fun x => -(p x)) (Subtype.ext pm4_02_val.2.2.2)
        rw [h0, h1, h2, h3]; dsimp only [G]; ring
      simp_rw [hpt]
      exact wickGaussian_pair4_split μ pm4_02 a₀ a₁ (by decide) hu (G 0 2) (G 1 3)
    have hT03 : (∫ p : MatchingPairs pm4_03 → Event, (𝓕 f4) (pairEmbed pm4_03 p) ∂Measure.pi fun _ => μ) =
        I 0 3 * I 1 2 := by
      let a₀ : MatchingPairs pm4_03 := ⟨0, by decide⟩
      let a₁ : MatchingPairs pm4_03 := ⟨1, by decide⟩
      have hu : (Finset.univ : Finset (MatchingPairs pm4_03)) = {a₀, a₁} := by
        ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        fin_cases i
        · left; rfl
        · right; rfl
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
      have hpt : ∀ p : MatchingPairs pm4_03 → Event,
          (𝓕 f4) (pairEmbed pm4_03 p) = G 0 3 (p a₀) * G 1 2 (p a₁) := by
        intro p
        rw [hf4_four]
        have h0 : pairEmbed pm4_03 p 0 = p a₀ := by
          unfold pairEmbed; have h : (0 : Fin 4) < pm4_03.1 0 := by decide
          simp only [h, ↓reduceDIte]; rfl
        have h1 : pairEmbed pm4_03 p 1 = p a₁ := by
          unfold pairEmbed; have h : (1 : Fin 4) < pm4_03.1 1 := by decide
          simp only [h, ↓reduceDIte]; rfl
        have h2 : pairEmbed pm4_03 p 2 = -(p a₁) := by
          unfold pairEmbed; have h : ¬ (2 : Fin 4) < pm4_03.1 2 := by decide
          simp only [h, ↓reduceDIte]
          exact congrArg (fun x => -(p x)) (Subtype.ext pm4_03_val.2.2.1)
        have h3 : pairEmbed pm4_03 p 3 = -(p a₀) := by
          unfold pairEmbed; have h : ¬ (3 : Fin 4) < pm4_03.1 3 := by decide
          simp only [h, ↓reduceDIte]
          exact congrArg (fun x => -(p x)) (Subtype.ext pm4_03_val.2.2.2)
        rw [h0, h1, h2, h3]; dsimp only [G]; ring
      simp_rw [hpt]
      exact wickGaussian_pair4_split μ pm4_03 a₀ a₁ (by decide) hu (G 0 3) (G 1 2)
    rw [hT01, hT02, hT03,
      wickGaussianFamily_two_prod μ ![v 0, v 1] (f 0) (f 1) f01 hf01,
      wickGaussianFamily_two_prod μ ![v 2, v 3] (f 2) (f 3) f23 hf23,
      wickGaussianFamily_two_prod μ ![v 0, v 2] (f 0) (f 2) f02 hf02,
      wickGaussianFamily_two_prod μ ![v 1, v 3] (f 1) (f 3) f13 hf13,
      wickGaussianFamily_two_prod μ ![v 0, v 3] (f 0) (f 3) f03 hf03,
      wickGaussianFamily_two_prod μ ![v 1, v 2] (f 1) (f 2) f12 hf12]
    have hv4 : (∏ i : Fin 4, v i) = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four v
    rw [hv4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    ring
  exact ⟨hg, fun hi => Schwinger.not_isGaussian4_of_isInteracting4 hi hg⟩

/-- **Universal Strict 2-Point Positivity / Non-Triviality (`wickGaussianFamily_nontrivial`)**:
whenever `μ` assigns strictly positive finite measure to some open ball `Metric.ball p₀ r`,
there exists a Schwartz test `f : Test 1` with `0 < (wickGaussianFamily μ 2 1 (schwartzStarTensor f f)).re`! -/
theorem wickGaussianFamily_nontrivial (μ : Measure Event) [hμ : μ.HasTemperateGrowth] [SigmaFinite μ]
    (p₀ : Event) {r : ℝ} (hr : 0 < r)
    (hball_pos : 0 < μ (Metric.ball p₀ r)) (hball_fin : μ (Metric.ball p₀ r) ≠ ⊤) :
    ∃ f : Test 1, 0 < (wickGaussianFamily μ 2 (fun _ => 1) (schwartzStarTensor f f)).re := by
  let c₀ : Points 1 := WithLp.toLp 2 fun _ : Fin 1 => -p₀
  let b : ContDiffBump c₀ :=
    { rIn := r
      rOut := 2 * r
      rIn_pos := hr
      rIn_lt_rOut := by linarith }
  have hcomp : HasCompactSupport (fun x : Points 1 => ((b x : ℝ) : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hsm : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x : Points 1 => ((b x : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let φ : Test 1 := hcomp.toSchwartzMap hsm
  let f : Test 1 := 𝓕⁻ φ
  refine ⟨f, ?_⟩
  have hstar_prod : ∀ x : Points 2,
      schwartzStarTensor f f x = Schwinger.prodTensor2 (schwartzRevStar f) f x := by
    intro x
    change Wightman.starTensor f f x = _
    unfold Wightman.starTensor Schwinger.prodTensor2 schwartzRevStar schwartzConj schwartzPerm
    simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    rfl
  rw [wickGaussianFamily_two_prod μ (fun _ => 1) (schwartzRevStar f) f (schwartzStarTensor f f) hstar_prod]
  simp only [mul_one, Complex.ofReal_one, one_mul]
  have hFf : 𝓕 f = φ := FourierInvPair.fourier_fourierInv_eq φ
  have hpt : ∀ p : Event,
      (𝓕 (schwartzRevStar f)) (WithLp.toLp 2 fun _ : Fin 1 => p) *
        (𝓕 f) (WithLp.toLp 2 fun _ : Fin 1 => -p) =
      ((b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [fourier_schwartzRevStar, hFf]
    have hq : -(pointsPermEquiv Fin.revPerm (WithLp.toLp 2 fun _ : Fin 1 => p)) =
        WithLp.toLp 2 fun _ : Fin 1 => -p := by
      refine PiLp.ext fun i => ?_
      change -(p) = -p
      rfl
    rw [hq]
    change star ((b (WithLp.toLp 2 fun _ : Fin 1 => -p) : ℝ) : ℂ) *
      ((b (WithLp.toLp 2 fun _ : Fin 1 => -p) : ℝ) : ℂ) = _
    rw [Complex.star_def, Complex.conj_ofReal]
    push_cast; ring
  simp_rw [hpt]
  have hof : (∫ p : Event, ((b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2 : ℝ) : ℂ) ∂μ) =
      ((∫ p : Event, b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2 ∂μ : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ) (f := fun p : Event => b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2)
  rw [hof, Complex.ofReal_re]
  have hcont_b : Continuous (fun p : Event => b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2) :=
    (b.continuous.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_neg))).pow 2
  have hsupp_b : HasCompactSupport (fun p : Event => b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p₀ (2 * r)) ?_
    intro p hp
    simp only [Function.mem_support, ne_eq, sq_eq_zero_iff] at hp
    have hmem : (WithLp.toLp 2 fun _ : Fin 1 => -p) ∈ Metric.closedBall c₀ (2 * r) := by
      by_contra hnot
      have h0 : b (WithLp.toLp 2 fun _ : Fin 1 => -p) = 0 :=
        b.zero_of_le_dist (le_of_lt (not_le.mp (by simpa [Metric.mem_closedBall] using hnot)))
      exact hp h0
    have hdist : dist (WithLp.toLp 2 fun _ : Fin 1 => -p) c₀ = dist p p₀ := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 => -p) - c₀‖ ^ 2 = ‖p - p₀‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        change ‖-p - -p₀‖ ^ 2 = ‖p - p₀‖ ^ 2
        rw [show -p - -p₀ = -(p - p₀) by abel, norm_neg]
      nlinarith [norm_nonneg ((WithLp.toLp 2 fun _ : Fin 1 => -p) - c₀), norm_nonneg (p - p₀)]
    simpa [Metric.mem_closedBall, hdist] using hmem
  have hint_b : Integrable (fun p : Event => b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2) μ := by
    -- Bounded by `1` on compact `closedBall p₀ (2 * r)` which has finite `μ`-measure (by `HasTemperateGrowth`)
    obtain ⟨k, hk⟩ := hμ.exists_integrable
    have hfin_ball : μ (Metric.closedBall p₀ (2 * r)) < ⊤ := by
      let M : ℝ := (1 + ‖p₀‖ + 2 * r) ^ (-(k : ℝ))
      have hMpos : 0 < M := Real.rpow_pos_of_pos (by linarith [norm_nonneg p₀]) _
      have hle : ENNReal.ofReal M * μ (Metric.closedBall p₀ (2 * r)) ≤
          ∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ := by
        calc
          ENNReal.ofReal M * μ (Metric.closedBall p₀ (2 * r))
              = ∫⁻ _x in Metric.closedBall p₀ (2 * r), ENNReal.ofReal M ∂μ := by
                rw [setLIntegral_const]
          _ ≤ ∫⁻ x in Metric.closedBall p₀ (2 * r), ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ := by
                refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
                rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hx_norm : ‖x‖ ≤ ‖p₀‖ + 2 * r := by
                  have hd : ‖x - p₀‖ ≤ 2 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
                  have := norm_sub_norm_le x p₀
                  linarith
                exact Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _))
                  (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg k))
          _ ≤ ∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ := setLIntegral_le_lintegral _ _
      have htop := (hasFiniteIntegral_iff_eNorm.mp hk.hasFiniteIntegral)
      by_contra hinf
      have hinf' : μ (Metric.closedBall p₀ (2 * r)) = ⊤ := top_unique (not_lt.mp hinf)
      rw [hinf', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hMpos).ne'] at hle
      exact not_lt_of_ge hle htop
    have : IsFiniteMeasure (μ.restrict (Metric.closedBall p₀ (2 * r))) := ⟨by simpa using hfin_ball⟩
    have hle1 : ∀ p : Event, ‖b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2‖ ≤
        (Metric.closedBall p₀ (2 * r)).indicator (fun _ => (1 : ℝ)) p := by
      intro p
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hp : p ∈ Metric.closedBall p₀ (2 * r)
      · rw [Set.indicator_of_mem hp]
        have hb1 : b (WithLp.toLp 2 fun _ : Fin 1 => -p) ≤ 1 := b.le_one
        have hb0 : 0 ≤ b (WithLp.toLp 2 fun _ : Fin 1 => -p) := b.nonneg
        nlinarith
      · rw [Set.indicator_of_notMem hp]
        have hnot_c : (WithLp.toLp 2 fun _ : Fin 1 => -p) ∉ Metric.closedBall c₀ (2 * r) := by
          intro hm
          have hdist : dist (WithLp.toLp 2 fun _ : Fin 1 => -p) c₀ = dist p p₀ := by
            rw [dist_eq_norm, dist_eq_norm]
            have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 => -p) - c₀‖ ^ 2 = ‖p - p₀‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
              change ‖-p - -p₀‖ ^ 2 = ‖p - p₀‖ ^ 2
              rw [show -p - -p₀ = -(p - p₀) by abel, norm_neg]
            nlinarith [norm_nonneg ((WithLp.toLp 2 fun _ : Fin 1 => -p) - c₀), norm_nonneg (p - p₀)]
          exact hp (by simpa [Metric.mem_closedBall, hdist] using hm)
        have h0 : b (WithLp.toLp 2 fun _ : Fin 1 => -p) = 0 :=
          b.zero_of_le_dist (le_of_lt (not_le.mp (by simpa [Metric.mem_closedBall] using hnot_c)))
        simp [h0]
    exact ((integrableOn_const (C := (1 : ℝ)) (hs := hfin_ball.ne)).integrable_indicator
      measurableSet_closedBall).mono' hcont_b.aestronglyMeasurable (ae_of_all _ hle1)
  have h1 : (∫ p in Metric.ball p₀ r, (1 : ℝ) ∂μ) ≤
      ∫ p in Metric.ball p₀ r, b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2 ∂μ := by
    refine setIntegral_mono_on (integrableOn_const (C := (1 : ℝ)) (hs := hball_fin))
      hint_b.integrableOn measurableSet_ball fun p hp => ?_
    have hdist : dist (WithLp.toLp 2 fun _ : Fin 1 => -p) c₀ = dist p p₀ := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖(WithLp.toLp 2 fun _ : Fin 1 => -p) - c₀‖ ^ 2 = ‖p - p₀‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        change ‖-p - -p₀‖ ^ 2 = ‖p - p₀‖ ^ 2
        rw [show -p - -p₀ = -(p - p₀) by abel, norm_neg]
      nlinarith [norm_nonneg ((WithLp.toLp 2 fun _ : Fin 1 => -p) - c₀), norm_nonneg (p - p₀)]
    have hmem : (WithLp.toLp 2 fun _ : Fin 1 => -p) ∈ Metric.closedBall c₀ b.rIn := by
      simp only [Metric.mem_closedBall, hdist, b]
      exact le_of_lt (Metric.mem_ball.mp hp)
    rw [b.one_of_mem_closedBall hmem, one_pow]
  have h2 : (∫ p in Metric.ball p₀ r, b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2 ∂μ) ≤
      ∫ p : Event, b (WithLp.toLp 2 fun _ : Fin 1 => -p) ^ 2 ∂μ :=
    setIntegral_le_integral hint_b (ae_of_all _ fun _ => sq_nonneg _)
  have hball_real : 0 < μ.real (Metric.ball p₀ r) := ENNReal.toReal_pos hball_pos.ne' hball_fin
  have hconst : (∫ _p in Metric.ball p₀ r, (1 : ℝ) ∂μ) = μ.real (Metric.ball p₀ r) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  linarith

end WickGaussianEngine

-- =====================================================================
-- 4.  Benchmark 2a (4D Euclidean Massive Gaussian Field),
--     Benchmark 2b (4D Minkowski Källén–Lehmann AF Gaussian Field),
--     & Exact Top-Down Missing-Piece Theorem
-- =====================================================================

section BenchmarksAndTopDownSeparation

/-- Any measure `μ` on `Event` with `HasTemperateGrowth` is finite on every bounded ball, hence
automatically `SigmaFinite`! -/
private theorem sigmaFinite_of_hasTemperateGrowth (μ : Measure Event) [hμ : μ.HasTemperateGrowth] :
    SigmaFinite μ := by
  obtain ⟨k, hk⟩ := hμ.exists_integrable
  have hfin_ball (R : ℝ) (hR : 0 ≤ R) : μ (Metric.closedBall (0 : Event) R) < ⊤ := by
    let M : ℝ := (1 + R) ^ (-(k : ℝ))
    have hMpos : 0 < M := Real.rpow_pos_of_pos (by linarith) _
    have hle : ENNReal.ofReal M * μ (Metric.closedBall (0 : Event) R) ≤
        ∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ := by
      calc
        ENNReal.ofReal M * μ (Metric.closedBall (0 : Event) R)
            = ∫⁻ _x in Metric.closedBall (0 : Event) R, ENNReal.ofReal M ∂μ := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Metric.closedBall (0 : Event) R, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ := by
              refine setLIntegral_mono' measurableSet_closedBall fun x hx => ?_
              rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hxn : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
              exact Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _))
                (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg k))
        _ ≤ ∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ := setLIntegral_le_lintegral _ _
    have htop := (hasFiniteIntegral_iff_eNorm.mp hk.hasFiniteIntegral)
    by_contra hinf
    have hinf' : μ (Metric.closedBall (0 : Event) R) = ⊤ := top_unique (not_lt.mp hinf)
    rw [hinf', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hMpos).ne'] at hle
    exact not_lt_of_ge hle htop
  refine ⟨⟨{
    set := fun n : ℕ => Metric.closedBall (0 : Event) (n : ℝ)
    set_mem := fun _ => trivial
    finite := fun n => hfin_ball (n : ℝ) (Nat.cast_nonneg n)
    spanning := by
      ext x
      simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      exact ⟨n, hn⟩
  }⟩⟩

private theorem measure_ball_lt_top_of_hasTemperateGrowth (μ : Measure Event)
    [hμ : μ.HasTemperateGrowth] (p₀ : Event) {r : ℝ} (hr : 0 < r) :
    μ (Metric.ball p₀ r) < ⊤ := by
  have : SigmaFinite μ := sigmaFinite_of_hasTemperateGrowth μ
  obtain ⟨k, hk⟩ := hμ.exists_integrable
  let R : ℝ := ‖p₀‖ + r
  let M : ℝ := (1 + R) ^ (-(k : ℝ))
  have hMpos : 0 < M := Real.rpow_pos_of_pos (by linarith [norm_nonneg p₀]) _
  have hle : ENNReal.ofReal M * μ (Metric.ball p₀ r) ≤
      ∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ := by
    calc
      ENNReal.ofReal M * μ (Metric.ball p₀ r)
          = ∫⁻ _x in Metric.ball p₀ r, ENNReal.ofReal M ∂μ := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in Metric.ball p₀ r, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ := by
            refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
            rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hd : ‖x - p₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
            have hxn : ‖x‖ ≤ R := by linarith [norm_sub_norm_le x p₀]
            exact Real.rpow_le_rpow_of_nonpos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _))
              (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg k))
      _ ≤ ∫⁻ x : Event, ‖(1 + ‖x‖) ^ (-(k : ℝ))‖ₑ ∂μ := setLIntegral_le_lintegral _ _
  have htop := (hasFiniteIntegral_iff_eNorm.mp hk.hasFiniteIntegral)
  by_contra hinf
  have hinf' : μ (Metric.ball p₀ r) = ⊤ := top_unique (not_lt.mp hinf)
  rw [hinf', ENNReal.mul_top (ENNReal.ofReal_pos.mpr hMpos).ne'] at hle
  exact not_lt_of_ge hle htop

private theorem finrank_event : Module.finrank ℝ Event = 4 := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4
  rw [finrank_euclideanSpace_fin]

private theorem measurePreserving_volume_of_det_one (A : Event ≃ₗ[ℝ] Event)
    (hdet : LinearEquiv.det A = 1) :
    MeasurePreserving A (volume : Measure Event) volume := by
  have hdet_symm : LinearMap.det (A.symm : Event →ₗ[ℝ] Event) = 1 := by
    have h1 : LinearEquiv.det A.symm = 1 := by
      change LinearEquiv.det A⁻¹ = 1; rw [map_inv, hdet, inv_one]
    rw [← LinearEquiv.coe_det A.symm, h1]; rfl
  have hmeas : Measurable A := A.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.addHaar_preimage_linearEquiv volume A s, hdet_symm]
  simp

private theorem measurePreserving_withDensity_of_inv (A : Event ≃ₗ[ℝ] Event)
    (hdet : LinearEquiv.det A = 1) (w : Event → ENNReal) (_hw_meas : Measurable w)
    (hw_inv : ∀ p : Event, w (A p) = w p) :
    MeasurePreserving A ((volume : Measure Event).withDensity w)
      ((volume : Measure Event).withDensity w) := by
  have hmp := measurePreserving_volume_of_det_one A hdet
  have hmeas : Measurable A := A.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hmp_symm := measurePreserving_volume_of_det_one A.symm (by
    change LinearEquiv.det A⁻¹ = 1; rw [map_inv, hdet, inv_one])
  let eA : Event ≃ᵐ Event := A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  calc
    (∫⁻ p in A ⁻¹' s, w p ∂volume)
        = ∫⁻ p : Event, (A ⁻¹' s).indicator w p ∂volume := (lintegral_indicator (hmeas hs) w).symm
    _ = ∫⁻ q : Event, ((A ⁻¹' s).indicator w) (eA.symm q) ∂volume :=
          (hmp_symm.lintegral_comp_emb eA.symm.measurableEmbedding _).symm
    _ = ∫⁻ q : Event, s.indicator w q ∂volume := by
          refine lintegral_congr fun q => ?_
          by_cases hq : q ∈ s
          · have hpre : eA.symm q ∈ A ⁻¹' s := by
              change A (A.symm q) ∈ s; simpa using hq
            rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hq]
            have := hw_inv (A.symm q)
            simpa [eA] using this.symm
          · have hpre : eA.symm q ∉ A ⁻¹' s := by
              change A (A.symm q) ∉ s; simpa using hq
            rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hq]
    _ = ∫⁻ q in s, w q ∂volume := lintegral_indicator hs w

-- ---------------------------------------------------------------------
-- Benchmark 2a: Nontrivial 4D Euclidean Massive Gaussian Wick Field
-- ---------------------------------------------------------------------

/-- 4D Euclidean massive free propagator measure `(‖p‖² + m²)⁻¹ d⁴p` on `Event = ℝ⁴`. -/
def propMeasure (m : ℝ) : Measure Event :=
  (volume : Measure Event).withDensity fun p => ENNReal.ofReal (1 / (‖p‖ ^ 2 + m ^ 2))

theorem propMeasure_hasTemperateGrowth {m : ℝ} (hm : 0 < m) :
    (propMeasure m).HasTemperateGrowth := by
  refine ⟨⟨5, ?_⟩⟩
  refine ⟨(by fun_prop : Measurable fun p : Event => (1 + ‖p‖) ^ (-((5 : ℕ) : ℝ))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  unfold propMeasure
  have hw_meas : Measurable (fun p : Event => ENNReal.ofReal (1 / (‖p‖ ^ 2 + m ^ 2))) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas (by fun_prop)]
  have hle : (∫⁻ p : Event, ENNReal.ofReal (1 / (‖p‖ ^ 2 + m ^ 2)) *
      ‖(1 + ‖p‖) ^ (-((5 : ℕ) : ℝ))‖ₑ ∂volume) ≤
      ENNReal.ofReal (1 / m ^ 2) * ∫⁻ p : Event, ‖(1 + ‖p‖) ^ (-(5 : ℝ))‖ₑ ∂volume := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun p => ?_
    have hnorm_eq : ‖(1 + ‖p‖) ^ (-((5 : ℕ) : ℝ))‖ₑ = ‖(1 + ‖p‖) ^ (-(5 : ℝ))‖ₑ := by norm_num
    rw [hnorm_eq]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    exact one_div_le_one_div_of_le (sq_pos_of_pos hm) (by linarith [sq_nonneg ‖p‖])
  have hint5 : Integrable (fun p : Event => (1 + ‖p‖) ^ (-(5 : ℝ))) (volume : Measure Event) :=
    integrable_one_add_norm (by rw [finrank_event]; norm_num)
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hasFiniteIntegral_iff_eNorm.mp hint5.hasFiniteIntegral))

theorem propMeasure_sigmaFinite {m : ℝ} (hm : 0 < m) : SigmaFinite (propMeasure m) :=
  have : (propMeasure m).HasTemperateGrowth := propMeasure_hasTemperateGrowth hm
  sigmaFinite_of_hasTemperateGrowth (propMeasure m)

theorem propMeasure_so4_invariant {m : ℝ} (R : Schwinger.so4) :
    MeasurePreserving R.val (propMeasure m) (propMeasure m) :=
  measurePreserving_withDensity_of_inv R.val R.property.1 _ (by fun_prop) fun p => by
    rw [R.property.2 p]

theorem propMeasure_even (m : ℝ) :
    MeasurePreserving (fun p : Event => -p) (propMeasure m) (propMeasure m) := by
  let negE : Event ≃ₗ[ℝ] Event := LinearEquiv.neg ℝ
  have hdet : LinearEquiv.det negE = 1 := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    change LinearMap.det (-LinearMap.id : Event →ₗ[ℝ] Event) = 1
    rw [show (-LinearMap.id : Event →ₗ[ℝ] Event) = (-1 : ℝ) • LinearMap.id by ext; simp,
      LinearMap.det_smul, finrank_event, LinearMap.det_id]
    norm_num
  exact measurePreserving_withDensity_of_inv negE hdet _ (by fun_prop) fun p => by
    simp [negE]

/-- **Benchmark 2a — Full `n`-Point 4D Euclidean Massive Gaussian Schwinger Hierarchy**
(`1 / (‖p‖² + m²)` Wick hierarchy on `ℝ⁴`, instantiated at `m = sigmaCasimirMassGap g`). -/
def gaussian4DMassiveSchwinger (m : ℝ) (hm : 0 < m) : Schwinger.Family ℝ :=
  haveI : (propMeasure m).HasTemperateGrowth := propMeasure_hasTemperateGrowth hm
  haveI : SigmaFinite (propMeasure m) := propMeasure_sigmaFinite hm
  wickGaussianFamily (propMeasure m)

/-- **Benchmark 2a Theorem**: for EVERY `m > 0` (in particular `m = Δ_σ(g)`),
`gaussian4DMassiveSchwinger m hm` is a **genuine nontrivial 4D massive relativistic Euclidean field**
satisfying `E0`, full continuous `E(4) = ℝ⁴ ⋊ SO(4)` covariance `E1`, full `S_n` symmetry `E3`,
and strict 2-point positivity — YET satisfies `IsGaussian4` (`¬ IsInteracting4`, ALL `U₄ = 0`)! -/
theorem gaussian4DMassiveSchwinger_benchmark {m : ℝ} (hm : 0 < m) :
    let S := gaussian4DMassiveSchwinger m hm
    Schwinger.E0 S ∧
    Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧
    Schwinger.E3 S ∧
    (∃ f : Test 1, 0 < (S 2 (fun _ => 1) (schwartzStarTensor f f)).re) ∧
    Schwinger.IsGaussian4 S ∧
    ¬ Schwinger.IsInteracting4 S := by
  have : (propMeasure m).HasTemperateGrowth := propMeasure_hasTemperateGrowth hm
  have : SigmaFinite (propMeasure m) := propMeasure_sigmaFinite hm
  have hE1 : Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) (gaussian4DMassiveSchwinger m hm) := by
    refine ⟨inferInstance, fun _ => continuous_const, fun n v R a f => ?_⟩
    refine ⟨schwartzAffinePullback R.val.symm a f, fun x => schwartzAffinePullback_apply _ _ _ _, ?_⟩
    have hadj : ∀ x y : Event, inner ℝ (R.val x) y = inner ℝ x (R.val.symm y) := by
      intro x y
      have hiso : ∀ u v : Event, inner ℝ (R.val u) (R.val v) = inner ℝ u v := by
        intro u v
        have h := R.property.2 (u + v)
        have hu := R.property.2 u
        have hv := R.property.2 v
        have hsq : ‖R.val u + R.val v‖ ^ 2 = ‖u + v‖ ^ 2 := by rw [← map_add, h]
        rw [norm_add_sq_real, norm_add_sq_real, hu, hv] at hsq
        linarith
      simpa using hiso x (R.val.symm y)
    have hRinv : MeasurePreserving R.val.symm (propMeasure m) (propMeasure m) :=
      propMeasure_so4_invariant R⁻¹
    exact wickGaussianFamily_covariant (propMeasure m) R.val R.val.symm R.property.1 hadj hRinv n v a f
  have hball_pos : 0 < propMeasure m (Metric.ball (0 : Event) 1) := by
    unfold propMeasure
    rw [withDensity_apply _ measurableSet_ball]
    have hlow : ENNReal.ofReal (1 / (1 + m ^ 2)) * (volume : Measure Event) (Metric.ball (0 : Event) 1) ≤
        ∫⁻ p in Metric.ball (0 : Event) 1, ENNReal.ofReal (1 / (‖p‖ ^ 2 + m ^ 2)) ∂volume := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball fun p hp => ?_
      refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
      have hpn : ‖p‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp
      nlinarith [norm_nonneg p]
    have hvpos : 0 < (volume : Measure Event) (Metric.ball (0 : Event) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hcpos : 0 < ENNReal.ofReal (1 / (1 + m ^ 2)) := ENNReal.ofReal_pos.mpr (by positivity)
    exact lt_of_lt_of_le (ENNReal.mul_pos hcpos.ne' hvpos.ne') hlow
  have hball_fin : propMeasure m (Metric.ball (0 : Event) 1) ≠ ⊤ :=
    (measure_ball_lt_top_of_hasTemperateGrowth (propMeasure m) 0 zero_lt_one).ne
  have hg := wickGaussianFamily_isGaussian4 (propMeasure m)
  exact ⟨wickGaussianFamily_E0 (propMeasure m), hE1,
    wickGaussianFamily_E3 (propMeasure m) (propMeasure_even m),
    wickGaussianFamily_nontrivial (propMeasure m) 0 zero_lt_one hball_pos hball_fin,
    hg.1, hg.2⟩

-- ---------------------------------------------------------------------
-- Benchmark 2b: Nontrivial 4D Minkowski Källén–Lehmann Asymptotically-Free
-- Gaussian Field (`klAFMeasure4D`, `klAFGaussianWightman`)
-- ---------------------------------------------------------------------

/-- Open 4D massive forward hyperboloid `{p ∈ ℝ⁴ | p⁰ > 0 ∧ q(p) > Δ²}`. -/
def massHyperboloid (Δ : ℝ) : Set Event :=
  { p : Event | 0 < p 0 ∧ Δ ^ 2 < Wightman.q p }

theorem isOpen_massHyperboloid (Δ : ℝ) : IsOpen (massHyperboloid Δ) := by
  have h0 : Continuous (fun p : Event => p 0) := (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hq : Continuous Wightman.q := by
    unfold Wightman.q Spacetime.minkowskiSq
    have hc (i : Fin 4) : Continuous (fun p : Event => p i) :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    exact ((((hc 0).pow 2).sub ((hc 1).pow 2)).sub ((hc 2).pow 2)).sub ((hc 3).pow 2)
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) h0).inter
    (isOpen_lt (continuous_const (y := Δ ^ 2)) hq)

theorem massHyperboloid_lorentz_preimage {Δ : ℝ} (hΔ : 0 < Δ) (L : Wightman.lorentz) :
    L.val ⁻¹' massHyperboloid Δ = massHyperboloid Δ := by
  ext p
  simp only [Set.mem_preimage, massHyperboloid, Set.mem_ofPred_eq]
  have hq : Wightman.q (L.val p) = Wightman.q p := L.property.2.1 p
  have hf : Wightman.future (L.val p) ↔ Wightman.future p := L.property.2.2 p
  constructor
  · rintro ⟨hL0, hLq⟩
    have hqp : Δ ^ 2 < Wightman.q p := by rwa [hq] at hLq
    have hfutp : Wightman.future p := hf.mp ⟨hL0.le, le_trans (sq_nonneg Δ) hLq.le⟩
    have hp0sq : Δ ^ 2 < (p 0) ^ 2 := by
      unfold Wightman.q Spacetime.minkowskiSq at hqp
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    exact ⟨by nlinarith [hfutp.1, hΔ], hqp⟩
  · rintro ⟨hp0, hqp⟩
    have hLq : Δ ^ 2 < Wightman.q (L.val p) := by rwa [hq]
    have hfutL : Wightman.future (L.val p) := hf.mpr ⟨hp0.le, le_trans (sq_nonneg Δ) hqp.le⟩
    have hL0sq : Δ ^ 2 < ((L.val p) 0) ^ 2 := by
      unfold Wightman.q Spacetime.minkowskiSq at hLq
      nlinarith [sq_nonneg ((L.val p) 1), sq_nonneg ((L.val p) 2), sq_nonneg ((L.val p) 3)]
    exact ⟨by nlinarith [hfutL.1, hΔ], hLq⟩

/-- **4D Lorentz-Invariant Asymptotically-Free Källén–Lehmann Spectral Measure (`klAFMeasure4D`)**:
lifts `SigmaTower.afSpectralDensity g` from `SigmaKallenLehmannAF.lean` directly to the 4D massive
forward hyperboloid `{p ∈ ℝ⁴ | p⁰ > 0 ∧ q(p) > Δ_σ(g)²}`:
  `dν_{4D}^{AF}(g)(p) = 1_{H_+^{Δ_σ(g)}}(p) · ρ_AF(g, √(q(p))) d⁴p`. -/
def klAFMeasure4D (g : CartanFamily) : Measure Event :=
  ((volume : Measure Event).restrict (massHyperboloid (sigmaCasimirMassGap g))).withDensity
    fun p => ENNReal.ofReal (SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p)))

private theorem measurable_klAFDensity4D (g : CartanFamily) :
    Measurable (fun p : Event => ENNReal.ofReal (SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p)))) := by
  have hc (i : Fin 4) : Continuous (fun p : Event => p i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hq : Continuous Wightman.q := by
    unfold Wightman.q Spacetime.minkowskiSq
    exact ((((hc 0).pow 2).sub ((hc 1).pow 2)).sub ((hc 2).pow 2)).sub ((hc 3).pow 2)
  have hsq : Measurable (fun p : Event => Real.sqrt (Wightman.q p)) :=
    (Real.continuous_sqrt.comp hq).measurable
  have hd : Measurable (SigmaTower.afSpectralDensity g) := by
    unfold SigmaTower.afSpectralDensity; fun_prop
  exact ENNReal.measurable_ofReal.comp (hd.comp hsq)

/-- Exact massive forward-hyperboloid support of `klAFMeasure4D g`:
`∀ᵐ p ∂klAFMeasure4D g, futureMass (sigmaCasimirMassGap g) p`. -/
theorem klAFMeasure4D_support_futureMass (g : CartanFamily) (hg : isValidCompactSimple g) :
    ∀ᵐ p ∂klAFMeasure4D g, futureMass (sigmaCasimirMassGap g) p := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  unfold klAFMeasure4D
  refine (ae_withDensity_iff (measurable_klAFDensity4D g)).mpr ?_
  filter_upwards [ae_restrict_mem (isOpen_massHyperboloid _).measurableSet] with p hp _
  have hp0sq : (sigmaCasimirMassGap g) ^ 2 < (p 0) ^ 2 := by
    have hq := hp.2
    unfold Wightman.q Spacetime.minkowskiSq at hq
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  exact ⟨by nlinarith [hp.1, hΔ], le_of_lt hp.2⟩

/-- `klAFMeasure4D g` has `Measure.HasTemperateGrowth` on `Event = ℝ⁴` (since `ρ_AF(√q(p)) ≤ C ‖p‖⁷`
and `(1 + ‖p‖)^{-12}` yields `(1 + ‖p‖)^{-5}`, integrable on `ℝ⁴`). -/
theorem klAFMeasure4D_hasTemperateGrowth (g : CartanFamily) (hg : isValidCompactSimple g) :
    (klAFMeasure4D g).HasTemperateGrowth := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have he : Real.exp 1 < sigmaCasimirMassGap g := SigmaTower.exp_one_lt_casimir_gap g hg
  have hb0 : 0 < (pureYMBeta0 g : ℝ) := by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  set C : ℝ := (pureYMBeta0 g : ℝ) / 5040
  have hCpos : 0 < C := by positivity
  refine ⟨⟨12, ?_⟩⟩
  refine ⟨(by fun_prop : Measurable fun p : Event => (1 + ‖p‖) ^ (-((12 : ℕ) : ℝ))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  unfold klAFMeasure4D
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_klAFDensity4D g) (by fun_prop)]
  have hle : (∫⁻ p : Event, ENNReal.ofReal (SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p))) *
      ‖(1 + ‖p‖) ^ (-((12 : ℕ) : ℝ))‖ₑ ∂volume.restrict (massHyperboloid (sigmaCasimirMassGap g))) ≤
      ENNReal.ofReal C * ∫⁻ p : Event, ‖(1 + ‖p‖) ^ (-(5 : ℝ))‖ₑ ∂volume := by
    calc
      (∫⁻ p : Event, ENNReal.ofReal (SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p))) *
          ‖(1 + ‖p‖) ^ (-((12 : ℕ) : ℝ))‖ₑ ∂volume.restrict (massHyperboloid (sigmaCasimirMassGap g)))
          ≤ ∫⁻ p : Event, ENNReal.ofReal C * ‖(1 + ‖p‖) ^ (-(5 : ℝ))‖ₑ
              ∂volume.restrict (massHyperboloid (sigmaCasimirMassGap g)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem (isOpen_massHyperboloid _).measurableSet] with p hp
            have hsqrt_gt : sigmaCasimirMassGap g < Real.sqrt (Wightman.q p) := by
              rw [← Real.sqrt_sq hΔ.le]
              exact Real.sqrt_lt_sqrt (sq_nonneg _) hp.2
            have hlog_gt1 : 1 < Real.log (Real.sqrt (Wightman.q p)) := by
              have h1 : Real.exp 1 < Real.sqrt (Wightman.q p) := lt_trans he hsqrt_gt
              have h2 := Real.log_lt_log (Real.exp_pos 1) h1
              rwa [Real.log_exp] at h2
            have hdens_nonneg : 0 ≤ SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p)) := by
              unfold SigmaTower.afSpectralDensity
              have hpos_s : 0 < Real.sqrt (Wightman.q p) := lt_trans hΔ hsqrt_gt
              positivity
            have hdens_le : SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p)) ≤
                C * (Real.sqrt (Wightman.q p)) ^ 7 := by
              unfold SigmaTower.afSpectralDensity
              have hpos_s : 0 < Real.sqrt (Wightman.q p) := lt_trans hΔ hsqrt_gt
              have hlogsq : 1 ≤ (Real.log (Real.sqrt (Wightman.q p))) ^ 2 := by nlinarith
              have hdiv : (Real.sqrt (Wightman.q p)) ^ 7 / (Real.log (Real.sqrt (Wightman.q p))) ^ 2 ≤
                  (Real.sqrt (Wightman.q p)) ^ 7 :=
                div_le_self (pow_nonneg hpos_s.le 7) hlogsq
              exact mul_le_mul_of_nonneg_left hdiv hCpos.le
            have hsqrt_le : Real.sqrt (Wightman.q p) ≤ ‖p‖ := by
              have hq_le : Wightman.q p ≤ ‖p‖ ^ 2 := by
                have h0le : |p 0| ≤ ‖p‖ := by
                  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 0
                have h0sq : (p 0) ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [abs_nonneg (p 0), sq_abs (p 0)]
                unfold Wightman.q Spacetime.minkowskiSq
                nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
              calc
                Real.sqrt (Wightman.q p) ≤ Real.sqrt (‖p‖ ^ 2) := Real.sqrt_le_sqrt hq_le
                _ = ‖p‖ := Real.sqrt_sq (norm_nonneg p)
            have hpow7 : (Real.sqrt (Wightman.q p)) ^ 7 ≤ (1 + ‖p‖) ^ (7 : ℝ) := by
              rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 7
            have h12_eq : ‖(1 + ‖p‖) ^ (-((12 : ℕ) : ℝ))‖ₑ = ENNReal.ofReal ((1 + ‖p‖) ^ (-(12 : ℝ))) := by
              rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)]; norm_num
            have h5_eq : ‖(1 + ‖p‖) ^ (-(5 : ℝ))‖ₑ = ENNReal.ofReal ((1 + ‖p‖) ^ (-(5 : ℝ))) :=
              Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)
            rw [h12_eq, h5_eq, ← ENNReal.ofReal_mul hdens_nonneg, ← ENNReal.ofReal_mul hCpos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hprod : C * (1 + ‖p‖) ^ (7 : ℝ) * (1 + ‖p‖) ^ (-(12 : ℝ)) =
                C * (1 + ‖p‖) ^ (-(5 : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg p))]
              norm_num
            calc
              SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p)) * (1 + ‖p‖) ^ (-(12 : ℝ))
                  ≤ (C * (1 + ‖p‖) ^ (7 : ℝ)) * (1 + ‖p‖) ^ (-(12 : ℝ)) := by
                    refine mul_le_mul_of_nonneg_right
                      (hdens_le.trans (mul_le_mul_of_nonneg_left hpow7 hCpos.le))
                      (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg p)) _)
              _ = C * (1 + ‖p‖) ^ (-(5 : ℝ)) := hprod
      _ = ENNReal.ofReal C * ∫⁻ p : Event, ‖(1 + ‖p‖) ^ (-(5 : ℝ))‖ₑ
            ∂volume.restrict (massHyperboloid (sigmaCasimirMassGap g)) :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal C * ∫⁻ p : Event, ‖(1 + ‖p‖) ^ (-(5 : ℝ))‖ₑ ∂volume := by
          gcongr
          exact Measure.restrict_le_self
  have hint5 : Integrable (fun p : Event => (1 + ‖p‖) ^ (-(5 : ℝ))) (volume : Measure Event) :=
    integrable_one_add_norm (by rw [finrank_event]; norm_num)
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (hasFiniteIntegral_iff_eNorm.mp hint5.hasFiniteIntegral))

theorem klAFMeasure4D_sigmaFinite (g : CartanFamily) (hg : isValidCompactSimple g) :
    SigmaFinite (klAFMeasure4D g) :=
  have : (klAFMeasure4D g).HasTemperateGrowth := klAFMeasure4D_hasTemperateGrowth g hg
  sigmaFinite_of_hasTemperateGrowth (klAFMeasure4D g)

/-- **Exact 4D `SO⁺(1,3)` Lorentz Invariance of `klAFMeasure4D g`**. -/
theorem klAFMeasure4D_lorentz_invariant (g : CartanFamily) (hg : isValidCompactSimple g)
    (L : Wightman.lorentz) :
    MeasurePreserving L.val (klAFMeasure4D g) (klAFMeasure4D g) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hmp_vol := measurePreserving_volume_of_det_one L.val L.property.1
  have hmp_symm := measurePreserving_volume_of_det_one L.val.symm (by
    change LinearEquiv.det L.val⁻¹ = 1; rw [map_inv, L.property.1, inv_one])
  have hmeas : Measurable L.val := L.val.toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  unfold klAFMeasure4D
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  let H := massHyperboloid (sigmaCasimirMassGap g)
  let w : Event → ENNReal := fun p =>
    ENNReal.ofReal (SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p)))
  have hH_meas : MeasurableSet H := (isOpen_massHyperboloid _).measurableSet
  have hpreH : L.val ⁻¹' H = H := massHyperboloid_lorentz_preimage hΔ L
  rw [Measure.restrict_restrict (hmeas hs), Measure.restrict_restrict hs]
  have hinter : L.val ⁻¹' s ∩ H = L.val ⁻¹' (s ∩ H) := by rw [Set.preimage_inter, hpreH]
  rw [hinter]
  let eL : Event ≃ᵐ Event := L.val.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  calc
    (∫⁻ p in L.val ⁻¹' (s ∩ H), w p ∂volume)
        = ∫⁻ p : Event, (L.val ⁻¹' (s ∩ H)).indicator w p ∂volume :=
          (lintegral_indicator (hmeas (hs.inter hH_meas)) w).symm
    _ = ∫⁻ q : Event, ((L.val ⁻¹' (s ∩ H)).indicator w) (eL.symm q) ∂volume :=
          (hmp_symm.lintegral_comp_emb eL.symm.measurableEmbedding _).symm
    _ = ∫⁻ q : Event, (s ∩ H).indicator w q ∂volume := by
          refine lintegral_congr fun q => ?_
          by_cases hq : q ∈ s ∩ H
          · have hpre : eL.symm q ∈ L.val ⁻¹' (s ∩ H) := by
              change L.val (L.val.symm q) ∈ s ∩ H; simpa using hq
            rw [Set.indicator_of_mem hpre, Set.indicator_of_mem hq]
            dsimp only [w, eL]
            have hq_eq : Wightman.q (L.val (L.val.symm q)) = Wightman.q (L.val.symm q) :=
              L.property.2.1 (L.val.symm q)
            simp only [LinearEquiv.apply_symm_apply] at hq_eq
            change ENNReal.ofReal (SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q (L.val.symm q)))) =
              ENNReal.ofReal (SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q q)))
            rw [← hq_eq]
          · have hpre : eL.symm q ∉ L.val ⁻¹' (s ∩ H) := by
              change L.val (L.val.symm q) ∉ s ∩ H; simpa using hq
            rw [Set.indicator_of_notMem hpre, Set.indicator_of_notMem hq]
    _ = ∫⁻ q in s ∩ H, w q ∂volume := lintegral_indicator (hs.inter hH_meas) w

/-- Spatial parity involution `η(x₀, x₁, x₂, x₃) = (x₀, -x₁, -x₂, -x₃)` converting the Minkowski
bilinear form into the Euclidean inner product (`q(x) = inner ℝ x (η x)`). -/
private def spatialParity : Event ≃ₗ[ℝ] Event where
  toFun := fun x => WithLp.toLp 2 fun μ : Fin 4 => if μ = 0 then x 0 else -(x μ)
  invFun := fun x => WithLp.toLp 2 fun μ : Fin 4 => if μ = 0 then x 0 else -(x μ)
  map_add' := fun x y => by
    ext μ; by_cases h : μ = 0 <;> simp [h]; ring
  map_smul' := fun c x => by
    ext μ; by_cases h : μ = 0 <;> simp [h]
  left_inv := fun x => by
    ext μ; by_cases h : μ = 0 <;> simp [h]
  right_inv := fun x => by
    ext μ; by_cases h : μ = 0 <;> simp [h]

private theorem inner_spatialParity_self (x : Event) :
    inner ℝ x (spatialParity x) = Wightman.q x := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  unfold Wightman.q Spacetime.minkowskiSq
  have h0 : (spatialParity x) 0 = x 0 := by simp [spatialParity]
  have h1 : (spatialParity x) 1 = -(x 1) := by simp [spatialParity]
  have h2 : (spatialParity x) 2 = -(x 2) := by simp [spatialParity]
  have h3 : (spatialParity x) 3 = -(x 3) := by simp [spatialParity]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h0, h1, h2, h3]
  ring

private theorem spatialParity_det : LinearMap.det (spatialParity : Event →ₗ[ℝ] Event) = -1 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (spatialParity : Event →ₗ[ℝ] Event) =
      Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (1 : ℝ) else -1) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change (spatialParity (EuclideanSpace.single j 1)) i =
      Matrix.diagonal (fun μ : Fin 4 => if μ = 0 then (1 : ℝ) else -1) i j
    simp only [spatialParity, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, EuclideanSpace.single, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- Conjugating any `L ∈ lorentz` by spatial parity `η` stays inside `Wightman.lorentz`! -/
private def lorentzConjParity (L : Wightman.lorentz) : Wightman.lorentz :=
  ⟨spatialParity.trans (L.val.trans spatialParity), by
    have hq_eta (x : Event) : Wightman.q (spatialParity x) = Wightman.q x := by
      unfold Wightman.q Spacetime.minkowskiSq spatialParity
      simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        ↓reduceIte, Fin.isValue, Fin.reduceEq]
      ring
    have hf_eta (x : Event) : Wightman.future (spatialParity x) ↔ Wightman.future x := by
      unfold Wightman.future
      rw [hq_eta x]
      have h0 : (spatialParity x) 0 = x 0 := by simp [spatialParity]
      rw [h0]
    refine ⟨?_, ?_, ?_⟩
    · apply Units.ext
      rw [LinearEquiv.coe_det]
      change LinearMap.det ((spatialParity : Event →ₗ[ℝ] Event) ∘ₗ (L.val : Event →ₗ[ℝ] Event) ∘ₗ
        (spatialParity : Event →ₗ[ℝ] Event)) = 1
      rw [LinearMap.det_comp, LinearMap.det_comp, spatialParity_det]
      have hLdet : LinearMap.det (L.val : Event →ₗ[ℝ] Event) = 1 := by
        rw [← LinearEquiv.coe_det L.val, L.property.1]; rfl
      rw [hLdet]; norm_num
    · intro x
      change Wightman.q (spatialParity (L.val (spatialParity x))) = Wightman.q x
      rw [hq_eta, L.property.2.1, hq_eta]
    · intro x
      change Wightman.future (spatialParity (L.val (spatialParity x))) ↔ Wightman.future x
      rw [hf_eta, L.property.2.2, hf_eta]⟩

private theorem lorentz_euclidean_adjoint (L : Wightman.lorentz) (x y : Event) :
    inner ℝ (L.val x) y = inner ℝ x ((lorentzConjParity L⁻¹).val y) := by
  have hpol (u v : Event) : inner ℝ (L.val u) (spatialParity (L.val v)) = inner ℝ u (spatialParity v) := by
    have hq_add : Wightman.q (L.val (u + v)) = Wightman.q (u + v) := L.property.2.1 (u + v)
    have hq_u : Wightman.q (L.val u) = Wightman.q u := L.property.2.1 u
    have hq_v : Wightman.q (L.val v) = Wightman.q v := L.property.2.1 v
    rw [← inner_spatialParity_self, ← inner_spatialParity_self, map_add, map_add,
      map_add spatialParity u v,
      inner_add_left, inner_add_right, inner_add_right,
      inner_add_left, inner_add_right, inner_add_right,
      inner_spatialParity_self, inner_spatialParity_self,
      inner_spatialParity_self, inner_spatialParity_self, hq_u, hq_v] at hq_add
    have hsym (a b : Event) : inner ℝ a (spatialParity b) = inner ℝ b (spatialParity a) := by
      rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_four]
      have ha0 : (spatialParity a) 0 = a 0 := by simp [spatialParity]
      have ha1 : (spatialParity a) 1 = -(a 1) := by simp [spatialParity]
      have ha2 : (spatialParity a) 2 = -(a 2) := by simp [spatialParity]
      have ha3 : (spatialParity a) 3 = -(a 3) := by simp [spatialParity]
      have hb0 : (spatialParity b) 0 = b 0 := by simp [spatialParity]
      have hb1 : (spatialParity b) 1 = -(b 1) := by simp [spatialParity]
      have hb2 : (spatialParity b) 2 = -(b 2) := by simp [spatialParity]
      have hb3 : (spatialParity b) 3 = -(b 3) := by simp [spatialParity]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
      ring
    rw [hsym (L.val v) (L.val u), hsym v u] at hq_add
    linarith
  have h := hpol x (L.val.symm (spatialParity y))
  have h1 : spatialParity (L.val (L.val.symm (spatialParity y))) = y := by
    rw [LinearEquiv.apply_symm_apply]; exact spatialParity.left_inv y
  rw [h1] at h
  exact h

/-- **Benchmark 2b — Full `n`-Point 4D Minkowski Relativistic Asymptotically-Free Källén–Lehmann
Gaussian Hierarchy (`klAFGaussianWightman g hg`)**:
lifts `SigmaTower.afSpectralDensity g` to a genuine nontrivial 4D Poincaré-covariant, Hermitian,
gapped (`Δ = Δ_σ(g)`) Minkowski Wick field hierarchy for ALL `n : ℕ`. -/
def klAFGaussianWightman (g : CartanFamily) (hg : isValidCompactSimple g) : Wightman.Family ℝ :=
  haveI : (klAFMeasure4D g).HasTemperateGrowth := klAFMeasure4D_hasTemperateGrowth g hg
  haveI : SigmaFinite (klAFMeasure4D g) := klAFMeasure4D_sigmaFinite g hg
  wickGaussianFamily (klAFMeasure4D g)

/-- **Benchmark 2b Theorem**: for EVERY valid compact simple gauge algebra `g`,
`klAFGaussianWightman g hg` satisfies:
1. `W0` (normalization & temperedness `Test n →L[ℂ] ℂ` for ALL `n : ℕ`),
2. `W1` (full 4D Poincaré covariance `ℝ⁴ ⋊ SO⁺(1,3)` for ALL `n : ℕ`),
3. **`WightmanHasMassGap` at `Δ = sigmaCasimirMassGap g`** AND `W2` for ALL `n : ℕ`,
4. `W3` (exact Hermiticity for ALL `n : ℕ`),
5. Strict 2-point positivity / non-triviality (`∃ f : Test 1, 0 < (W 2 1 (f* ⊗ f)).re`),
YET satisfies **`IsGaussian4` (`¬ IsInteracting4`, ALL 4-point Ursell cumulants `U₄ = 0`)**! -/
theorem klAFGaussianWightman_benchmark (g : CartanFamily) (hg : isValidCompactSimple g) :
    let W := klAFGaussianWightman g hg
    Wightman.W0 W ∧
    Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W ∧
    Wightman.W2 W ∧
    WightmanHasMassGap W (sigmaCasimirMassGap g) ∧
    Wightman.W3 W ∧
    (∃ f : Test 1, 0 < (W 2 (fun _ => 1) (schwartzStarTensor f f)).re) ∧
    Schwinger.IsGaussian4 W ∧
    ¬ Schwinger.IsInteracting4 W := by
  have : (klAFMeasure4D g).HasTemperateGrowth := klAFMeasure4D_hasTemperateGrowth g hg
  have : SigmaFinite (klAFMeasure4D g) := klAFMeasure4D_sigmaFinite g hg
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hW1 : Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) (klAFGaussianWightman g hg) := by
    refine ⟨inferInstance, fun _ => continuous_const, fun n v L a f => ?_⟩
    refine ⟨schwartzAffinePullback L.val.symm a f, fun x => schwartzAffinePullback_apply _ _ _ _, ?_⟩
    exact wickGaussianFamily_covariant (klAFMeasure4D g) L.val (lorentzConjParity L⁻¹).val
      L.property.1 (lorentz_euclidean_adjoint L)
      (klAFMeasure4D_lorentz_invariant g hg (lorentzConjParity L⁻¹)) n v a f
  have hgap : WightmanHasMassGap (klAFGaussianWightman g hg) (sigmaCasimirMassGap g) :=
    wickGaussianFamily_hasMassGap (klAFMeasure4D g) hΔ (klAFMeasure4D_support_futureMass g hg)
  let p₀ : Event := WithLp.toLp 2 ![sigmaCasimirMassGap g + 2, 0, 0, 0]
  have hball_sub : Metric.ball p₀ (1 / 4) ⊆ massHyperboloid (sigmaCasimirMassGap g) := by
    intro p hp
    have hd : ‖p - p₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have hcoord (i : Fin 4) : |p i - p₀ i| < 1 / 4 :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) i) hd
    have h0 : sigmaCasimirMassGap g + 7 / 4 < p 0 := by
      have hc := (abs_lt.mp (hcoord 0)).1
      have hp00 : p₀ 0 = sigmaCasimirMassGap g + 2 := rfl
      linarith
    have h1 : |p 1| < 1 / 4 := by simpa [p₀] using hcoord 1
    have h2 : |p 2| < 1 / 4 := by simpa [p₀] using hcoord 2
    have h3 : |p 3| < 1 / 4 := by simpa [p₀] using hcoord 3
    have hs1 : (p 1) ^ 2 < 1 / 16 := by nlinarith [abs_nonneg (p 1), sq_abs (p 1)]
    have hs2 : (p 2) ^ 2 < 1 / 16 := by nlinarith [abs_nonneg (p 2), sq_abs (p 2)]
    have hs3 : (p 3) ^ 2 < 1 / 16 := by nlinarith [abs_nonneg (p 3), sq_abs (p 3)]
    refine ⟨by linarith, ?_⟩
    unfold Wightman.q Spacetime.minkowskiSq
    nlinarith
  have hball_pos : 0 < klAFMeasure4D g (Metric.ball p₀ (1 / 4)) := by
    have hb0 : 0 < (pureYMBeta0 g : ℝ) := by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
    have he : Real.exp 1 < sigmaCasimirMassGap g := SigmaTower.exp_one_lt_casimir_gap g hg
    unfold klAFMeasure4D
    rw [withDensity_apply _ measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.mpr hball_sub]
    -- On `ball p₀ (1/4)`, `Δ < √(q p) ≤ Δ + 3`, so `ρ_AF(√(q p)) ≥ (b₀ / 5040) * Δ^7 / (log (Δ + 3))^2 > 0`
    let c₀ : ℝ := ((pureYMBeta0 g : ℝ) / 5040) * ((sigmaCasimirMassGap g) ^ 7 / (Real.log (sigmaCasimirMassGap g + 3)) ^ 2)
    have hlog_pos : 0 < Real.log (sigmaCasimirMassGap g + 3) :=
      Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hc₀_pos : 0 < c₀ := by positivity
    have hlow : ENNReal.ofReal c₀ * (volume : Measure Event) (Metric.ball p₀ (1 / 4)) ≤
        ∫⁻ p in Metric.ball p₀ (1 / 4),
          ENNReal.ofReal (SigmaTower.afSpectralDensity g (Real.sqrt (Wightman.q p))) ∂volume := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball fun p hp => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hmem := hball_sub hp
      have hsqrt_gt : sigmaCasimirMassGap g < Real.sqrt (Wightman.q p) := by
        rw [← Real.sqrt_sq hΔ.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hmem.2
      have hd : ‖p - p₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      have hp0_lt : p 0 < sigmaCasimirMassGap g + 3 := by
        have hc := (abs_lt.mp (lt_of_le_of_lt
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - p₀) 0) hd)).2
        have hp00 : p₀ 0 = sigmaCasimirMassGap g + 2 := rfl
        linarith
      have hsqrt_lt : Real.sqrt (Wightman.q p) < sigmaCasimirMassGap g + 3 := by
        have hq_le : Wightman.q p ≤ (p 0) ^ 2 := by
          unfold Wightman.q Spacetime.minkowskiSq
          nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
        calc
          Real.sqrt (Wightman.q p) ≤ Real.sqrt ((p 0) ^ 2) := Real.sqrt_le_sqrt hq_le
          _ = p 0 := Real.sqrt_sq hmem.1.le
          _ < sigmaCasimirMassGap g + 3 := hp0_lt
      have hlog_pos_s : 0 < Real.log (Real.sqrt (Wightman.q p)) := by
        have h1 : Real.exp 1 < Real.sqrt (Wightman.q p) := lt_trans he hsqrt_gt
        have h2 := Real.log_lt_log (Real.exp_pos 1) h1
        rw [Real.log_exp] at h2; linarith
      have hlog_le : Real.log (Real.sqrt (Wightman.q p)) ≤ Real.log (sigmaCasimirMassGap g + 3) :=
        Real.log_le_log (lt_trans hΔ hsqrt_gt) hsqrt_lt.le
      unfold SigmaTower.afSpectralDensity
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact div_le_div₀ (pow_nonneg (lt_trans hΔ hsqrt_gt).le 7)
        (pow_le_pow_left₀ hΔ.le hsqrt_gt.le 7) (sq_pos_of_pos hlog_pos_s)
        (pow_le_pow_left₀ hlog_pos_s.le hlog_le 2)
    have hvpos : 0 < (volume : Measure Event) (Metric.ball p₀ (1 / 4)) :=
      Metric.measure_ball_pos volume p₀ (by norm_num)
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne' hvpos.ne') hlow
  have hball_fin : klAFMeasure4D g (Metric.ball p₀ (1 / 4)) ≠ ⊤ :=
    (measure_ball_lt_top_of_hasTemperateGrowth (klAFMeasure4D g) p₀ (by norm_num)).ne
  have hg := wickGaussianFamily_isGaussian4 (klAFMeasure4D g)
  exact ⟨wickGaussianFamily_E0 (klAFMeasure4D g), hW1, hgap.toW2, hgap,
    wickGaussianFamily_W3 (klAFMeasure4D g),
    wickGaussianFamily_nontrivial (klAFMeasure4D g) p₀ (by norm_num) hball_pos hball_fin,
    hg.1, hg.2⟩

-- ---------------------------------------------------------------------
-- Exact Top-Down Missing-Piece Separation Theorem
-- ---------------------------------------------------------------------

/-- **Master Route-Agnostic & Top-Down Missing-Piece Theorem (`topDown_missing_piece_theorem`)**:
bundles the exact machine-checked separation between what is already proved unconditionally on
both the top-down continuum side and the bottom-up 4D lattice side vs. the exact remaining
Clay Millennium analytical gap:

1. **No Gaussian/Wick field can inhabit `ContinuumClayFrontier`** (even with `SatisfiesOS`,
   `W0–W6`, and `WightmanHasMassGap` at `Δ > 0`).
2. **Non-vacuity benchmark (`vacFamily`)**: `SatisfiesOS ∧ Wightman.Satisfies ∧ ∀ Δ > 0, WightmanHasMassGap`
   is consistent and feeds into `WightmanReconstruction`, yet is Gaussian (`¬ IsInteracting4`).
3. **4D Euclidean massive benchmark (`gaussian4DMassiveSchwinger (Δ_σ g)`)**: nontrivial 4D massive
   `E0 + E1 + E3` field at the exact `σ`-Casimir mass `Δ_σ(g)`, yet `IsGaussian4` (`¬ IsInteracting4`).
4. **4D Minkowski Källén–Lehmann AF benchmark (`klAFGaussianWightman g hg`)**: nontrivial 4D
   `W0 + W1 + W2 + W3 + WightmanHasMassGap (Δ_σ g)` field built directly from `afSpectralDensity g`,
   yet `IsGaussian4` (`¬ IsInteracting4`: ALL 4-point Ursell cumulants vanish identically).
5. **Contrast with 4D non-abelian `SU(2)` Wilson lattice (`YangMills4DNonAbelianEdge.lean`)**:
   genuine 4-point non-Gaussian interaction `Re(U₄(β)) < 0 ∧ U₄(β) ≠ 0` ALREADY holds unconditionally
   on `|β| < β₀` for every 4D torus `L ≥ 2`.

Exact missing piece for the top-down continuum route: constructing an **interacting (`IsInteracting4`,
`U₄ ≠ 0`)** 4D continuum `n`-point gauge hierarchy satisfying full multi-degree `E2`/`W4`, `E0'`,
`E1`/`W1`, `WightmanHasMassGap`, and nonlinear Yang–Mills gauge dynamics. -/
theorem topDown_missing_piece_theorem (g : CartanFamily) (hg : isValidCompactSimple g) :
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {R_rep : Schwinger.so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
      (F : ContinuumClayFrontier g V R_rep L_rep), ¬ Schwinger.IsGaussian4 F.S) ∧
    (Schwinger.SatisfiesOS (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) vacFamily ∧
     Wightman.Satisfies (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) vacFamily ∧
     Schwinger.IsGaussian4 vacFamily) ∧
    (let S := gaussian4DMassiveSchwinger (sigmaCasimirMassGap g) (sigmaCasimirMassGap_pos g hg)
     Schwinger.E0 S ∧ Schwinger.E1 (1 : Schwinger.so4 →* (ℝ ≃ₗ[ℝ] ℝ)) S ∧ Schwinger.E3 S ∧
     (∃ f : Test 1, 0 < (S 2 (fun _ => 1) (schwartzStarTensor f f)).re) ∧
     Schwinger.IsGaussian4 S ∧ ¬ Schwinger.IsInteracting4 S) ∧
    (let W := klAFGaussianWightman g hg
     Wightman.W0 W ∧ Wightman.W1 (1 : Wightman.lorentz →* (ℝ ≃ₗ[ℝ] ℝ)) W ∧
     Wightman.W2 W ∧ WightmanHasMassGap W (sigmaCasimirMassGap g) ∧ Wightman.W3 W ∧
     (∃ f : Test 1, 0 < (W 2 (fun _ => 1) (schwartzStarTensor f f)).re) ∧
     Schwinger.IsGaussian4 W ∧ ¬ Schwinger.IsInteracting4 W) ∧
    (∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ (x : Site4D L) {μ ν : Fin 4}, μ ≠ ν →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, |β| < β₀ →
        (NonAbelian4D.plaqUrsell4 L x μ ν β).re < 0 ∧ NonAbelian4D.plaqUrsell4 L x μ ν β ≠ 0) :=
  ⟨fun F => no_gaussian_in_clay_frontier F,
   ⟨vacFamily_satisfiesOS, vacFamily_wightman_and_gap.1, vacFamily_isGaussian4.1⟩,
   gaussian4DMassiveSchwinger_benchmark (sigmaCasimirMassGap_pos g hg),
   klAFGaussianWightman_benchmark g hg,
   fun L _ hL x _ _ hμν => NonAbelian4D.ym4D_su2_plaquette_ursell4_neg_near_zero L hL x hμν⟩

end BenchmarksAndTopDownSeparation

end

end PhysicsTree.Gauge.ContinuumClay

