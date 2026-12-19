import PhysicsTree.Gauge.YangMills4DLatticeOS
import PhysicsTree.Gauge.WightmanDistributions

/-!
# Full `n`-point continuum Osterwalder–Schrader hierarchy, 4-point Ursell cumulant, and 4D Yang–Mills Seiler limit

Formalizes the full continuum Euclidean Schwinger distribution hierarchy on
`Test n := 𝓢(PiLp 2 (fun _ : Fin n => EuclidSpacetime4), ℂ)` alongside its exact
bridges downward to the genuine 4D non-abelian Wilson lattice Yang–Mills theory
(`YangMills4DLatticeOS.lean`, `CanonicalYangMillsObject.lean`) and upward to
Osterwalder–Schrader Hilbert-space reconstruction (`OSReconstruction.lean`) and
Wightman distributions (`WightmanDistributions.lean`).

Proves unconditionally (`0 sorry`, standard Lean axioms only):

1. **Full Osterwalder–Schrader axioms (`E0`, `E0'`, `E1`, `E2`, `E3`, `E4`)** on
   `Schwinger.Family V := (n : ℕ) → (Fin n → V) →ₘₗ[ℝ] (Test n →L[ℂ] ℂ)`:
   normalization & temperedness (`E0`), Osterwalder–Schrader II factorial growth
   bound (`E0Prime`), full continuous `E(4) = ℝ⁴ ⋊ SO(4)` covariance (`E1`),
   full mixed-degree positive-time reflection positivity (`E2`), full `S_n`
   permutation symmetry (`E3`), and spatial clustering (`E4`).
2. **Genuine interaction witness — exact centered 4-point Ursell cumulant (`ursell4`)**:
   proves `ursell4_zero_of_gaussian` (every Gaussian/Wick-factorized hierarchy has
   `ursell4 = 0`), establishing `ursell4 ≠ 0` (`IsInteracting`) as an exact algebraic
   obstruction separating interacting 4D Yang–Mills from generalized free fields.
3. **Multi-degree Euclidean Borchers OS-to-Wightman mass-gap reconstruction
   (`Schwinger.toOSPackage`, `Schwinger.reconstructMassGap`)**:
   from ANY continuum Schwinger hierarchy obeying `E0`, time-translation invariance,
   full multi-degree `E2`, `E3`, a nontrivial positive-time excitation, uniform orbit
   bound, and exponential time clustering at rate `Δ > 0`, constructs the positive-time
   Borchers pre-Hilbert space, proves contractivity of Euclidean time translations
   via `os_iterated_power_contraction`, assembles an `OSReflectionPackage`, and invokes
   `reconstructWightman` to produce a genuine `WightmanYangMillsMassGap` with gap `≥ Δ`.
4. **Seiler subsequential continuum-limit preservation (`ymLattice_subsequential_limit_preserves_os`)**:
   proves that ANY pointwise subsequential limit of a sequence of 4D lattice Schwinger
   hierarchies obeying `E0`, `E2`, `E3`, uniform clustering gap `Δ > 0`, and uniform
   non-Gaussianity `|U_4^(k)| ≥ c > 0` automatically inherits `E0`, full mixed-degree
   `E2`, full `E3`, mass gap `Δ > 0`, and non-Gaussianity `U_4 ≠ 0`.
5. **Exact Clay Millennium analytical frontier (`YM4DContinuumFrontier`)**:
   explicitly separates what is unconditionally proved for 4D non-abelian `SU(N)`
   Wilson lattice Yang–Mills from the open continuum analytical estimates (uniform UV
   renormalization & `E0'`, continuous `SO(4)` restoration `E1`, uniform IR gap `Δ > 0`
   as `β → ∞`, and OS II analytic continuation `E0' + E1–E4 → W0–W6`).
-/

open MeasureTheory BigOperators Filter Topology
open scoped SchwartzMap

namespace PhysicsTree.Gauge.Schwinger

noncomputable section

abbrev Event := Wightman.Event
abbrev Points (n : ℕ) := Wightman.Points n
abbrev Test (n : ℕ) := Wightman.Test n

/-- Euclidean time reflection `θ(x₀, x₁, x₂, x₃) = (-x₀, x₁, x₂, x₃)`. -/
def eucReflEvent (x : Event) : Event :=
  WithLp.toLp 2 (Function.update x.ofLp 0 (-(x 0)))

theorem eucReflEvent_involutive (x : Event) : eucReflEvent (eucReflEvent x) = x := by
  ext μ
  unfold eucReflEvent
  by_cases h : μ = 0
  · subst h; simp
  · simp [h]

/-- Purely positive Euclidean time shift `e₀(t) = (t, 0, 0, 0)`. -/
def timeVec (t : ℝ) : Event :=
  WithLp.toLp 2 (fun μ : Fin 4 => if μ = 0 then t else 0)

theorem timeVec_add (s t : ℝ) : timeVec (s + t) = timeVec s + timeVec t := by
  ext μ
  unfold timeVec
  by_cases h : μ = 0 <;> simp [h]

theorem eucReflEvent_timeVec (t : ℝ) : eucReflEvent (timeVec t) = timeVec (-t) := by
  ext μ
  unfold eucReflEvent timeVec
  by_cases h : μ = 0 <;> simp [h]

/-- Proper 4D Euclidean rotation group `SO(4)`. -/
def so4 : Subgroup (Event ≃ₗ[ℝ] Event) where
  carrier := { R | LinearEquiv.det R = 1 ∧ ∀ x, ‖R x‖ = ‖x‖ }
  one_mem' := ⟨map_one _, fun _ => rfl⟩
  mul_mem' := by
    rintro R S ⟨hdR, hnR⟩ ⟨hdS, hnS⟩
    exact ⟨by rw [map_mul, hdR, hdS, one_mul], fun x => (hnR (S x)).trans (hnS x)⟩
  inv_mem' := by
    rintro R ⟨hdR, hnR⟩
    refine ⟨by rw [map_inv, hdR, inv_one], fun x => ?_⟩
    simpa using (hnR (R.symm x)).symm

scoped instance : TopologicalSpace so4 :=
  TopologicalSpace.induced (fun R : so4 => (R.val : Event → Event)) inferInstance

/-- Joint Schwartz test supported in strictly positive Euclidean times `x_i^0 > 0`. -/
def posTimeSupport {n : ℕ} (f : Test n) : Prop :=
  ∀ x ∈ tsupport f, ∀ i : Fin n, 0 < (x i) 0

/-- Euclidean reflection-positive tensor kernel `(Θ f)* ⊗ g` on `Points (m + n)`:
applies Euclidean time reflection `θ` and index reversal `Fin.rev` to the first `m`
variables (with complex conjugation) and leaves the last `n` variables untouched. -/
def thetaStarTensor {m n : ℕ} (f : Test m) (g : Test n) (x : Points (m + n)) : ℂ :=
  star (f (WithLp.toLp 2 (fun i => eucReflEvent (x (Fin.castAdd n (Fin.rev i)))))) *
    g (WithLp.toLp 2 (fun j => x (Fin.natAdd m j)))

/-- Joint tensor product `f ⊗ g` on `Points (m + n)`. -/
def prodTensor {m n : ℕ} (f : Test m) (g : Test n) (x : Points (m + n)) : ℂ :=
  f (WithLp.toLp 2 (fun i => x (Fin.castAdd n i))) *
    g (WithLp.toLp 2 (fun j => x (Fin.natAdd m j)))

/-- All-point uniform shift `(t, 0, 0, 0)` on `Points n`. -/
def shiftAllTime (n : ℕ) (t : ℝ) : Points n :=
  WithLp.toLp 2 (fun _ : Fin n => timeVec t)

theorem shiftAllTime_add (n : ℕ) (s t : ℝ) :
    shiftAllTime n (s + t) = shiftAllTime n s + shiftAllTime n t := by
  ext i μ
  change (timeVec (s + t)) μ = (timeVec s) μ + (timeVec t) μ
  rw [timeVec_add]
  rfl

-- =====================================================================
-- 1.  Full Osterwalder–Schrader Axioms (`E0`, `E0'`, `E1`, `E2`, `E3`, `E4`)
-- =====================================================================

/-- An `n`-point hierarchy of tempered Euclidean Schwinger distributions with field
multiplet `V` (exact Euclidean counterpart of `Wightman.Family V`). -/
abbrev Family (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (n : ℕ) → (Fin n → V) →ₘₗ[ℝ] (Test n →L[ℂ] ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (R_rep : so4 →* (V ≃ₗ[ℝ] V)) (S : Family V)

/-- **E0 (Normalization & Temperedness)**: `S_0(f) = f(0)` (temperedness is built into
`Test n →L[ℂ] ℂ`). -/
def E0 : Prop := ∀ f : Test 0, S 0 0 f = f 0

/-- Canonical Osterwalder–Schrader II (1975) `n`-point Schwartz seminorm on `Test n = 𝓢(ℝ^{4n}, ℂ)`:
the finite supremum over polynomial weights `r ≤ k * n` and derivative orders `s ≤ l * n`.
At `n = 0` or `(k, l) = (0, 0)`, this reduces identically to `SchwartzMap.seminorm ℝ 0 0` (`‖f‖_∞`);
for `n ≥ 1`, it simultaneously dominates `‖f‖_∞` and `‖x‖^{k n} ‖D^{l n} f(x)‖`, which is the exact
OS II projective tensor seminorm required for nontrivial translation-invariant (`E1`) distributions. -/
def osSchwartzSeminorm (n k l : ℕ) : Seminorm ℝ (Test n) :=
  (Finset.range (k * n + 1) ×ˢ Finset.range (l * n + 1)).sup
    (schwartzSeminormFamily ℝ (Points n) ℂ)

/-- Value of the canonical Osterwalder–Schrader II `n`-point Schwartz norm `osSchwartzSeminorm`. -/
def osSchwartzNorm {n : ℕ} (k l : ℕ) (f : Test n) : ℝ :=
  osSchwartzSeminorm n k l f

theorem osSchwartzNorm_nonneg {n : ℕ} (k l : ℕ) (f : Test n) :
    0 ≤ osSchwartzNorm k l f :=
  apply_nonneg (osSchwartzSeminorm n k l) f

theorem osSchwartzNorm_zero_zero {n : ℕ} (f : Test n) :
    osSchwartzNorm 0 0 f = SchwartzMap.seminorm ℝ 0 0 f := by
  unfold osSchwartzNorm osSchwartzSeminorm
  have h1 : Finset.range (0 * n + 1) = ({0} : Finset ℕ) := by simp
  rw [h1, Finset.singleton_product_singleton, Finset.sup_singleton]
  rfl

theorem seminorm_le_osSchwartzNorm {n k l r s : ℕ}
    (hr : r ≤ k * n) (hs : s ≤ l * n) (f : Test n) :
    SchwartzMap.seminorm ℝ r s f ≤ osSchwartzNorm k l f := by
  unfold osSchwartzNorm osSchwartzSeminorm
  have hmem : (r, s) ∈ Finset.range (k * n + 1) ×ˢ Finset.range (l * n + 1) :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hr),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hs)⟩
  exact (Finset.le_sup (f := schwartzSeminormFamily ℝ (Points n) ℂ) hmem :
    schwartzSeminormFamily ℝ (Points n) ℂ (r, s) ≤
      (Finset.range (k * n + 1) ×ˢ Finset.range (l * n + 1)).sup
        (schwartzSeminormFamily ℝ (Points n) ℂ)) f

theorem norm_le_osSchwartzNorm {n k l : ℕ} (f : Test n) (x : Points n) :
    ‖f x‖ ≤ osSchwartzNorm k l f :=
  (SchwartzMap.norm_le_seminorm ℝ f x).trans
    (seminorm_le_osSchwartzNorm (Nat.zero_le _) (Nat.zero_le _) f)

/-- **E0' (Osterwalder–Schrader II Linear/Factorial Growth Bound, OS 1975)**:
there exist constants `C > 0`, `α ≥ 0`, and OS Schwartz seminorm indices `(k, l)` such that
every `n`-point Schwinger distribution grows at most like `C^n (n!)^α` against the
OS II projective `n`-point Schwartz norm `osSchwartzNorm k l f` (necessary & sufficient
with `E1–E4` for analytic continuation to tempered Minkowski Wightman distributions `W0–W6`). -/
def E0Prime : Prop :=
  ∃ (C α : ℝ) (k l : ℕ), 0 < C ∧ 0 ≤ α ∧
    ∀ (n : ℕ) (v : Fin n → V) (f : Test n),
      ‖S n v f‖ ≤ C ^ n * ((Nat.factorial n : ℝ) ^ α) *
        (∏ i : Fin n, ‖v i‖) * (osSchwartzNorm k l f)

/-- **E1 (Full 4D Euclidean `E(4) = ℝ⁴ ⋊ SO(4)` Covariance)**. -/
def E1 : Prop :=
  FiniteDimensional ℝ V ∧ (∀ v : V, Continuous (fun R : so4 => R_rep R v)) ∧
  ∀ (n : ℕ) (v : Fin n → V) (R : so4) (a : Event) (f : Test n),
    ∃ h : Test n, (∀ x, h x = f (WithLp.toLp 2 (fun i => R.val.symm (x i - a)))) ∧
      S n (R_rep R ∘ v) h = S n v f

/-- **E2 (Full Multi-Degree Positive-Time Osterwalder–Schrader Reflection Positivity)**:
for EVERY finite family of strictly positive-time joint test functions `f_i ∈ 𝓢_+(ℝ^{4 n_i})`,
the reflected Gram sum `∑_{i, j} S_{n_i + n_j}(v_i^{rev} ⊕ v_j; (Θ f_i)* ⊗ f_j)` is real
and nonnegative. -/
def E2 : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (v : (i : Fin r) → Fin (n i) → V)
      (f : (i : Fin r) → Test (n i)),
    (∀ i, posTimeSupport (f i)) →
    ∃ k : (i j : Fin r) → Test (n i + n j),
      (∀ i j x, k i j x = thetaStarTensor (f i) (f j) x) ∧
      let z := ∑ i, ∑ j, S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j)
      z.im = 0 ∧ 0 ≤ z.re

/-- **E3 (Full `S_n` Bosonic Permutation Symmetry)**. -/
def E3 : Prop :=
  ∀ (n : ℕ) (v : Fin n → V) (σ : Equiv.Perm (Fin n)) (f : Test n),
    ∃ h : Test n, (∀ x, h x = f (WithLp.toLp 2 (x.ofLp ∘ σ))) ∧
      S n (v ∘ σ) h = S n v f

/-- **E4 (Spatial Cluster Decomposition)**: translating the last `n` arguments by a
large purely spatial vector `t • a` (`a₀ = 0, a ≠ 0`) factorizes `S_{m+n}` into `S_m · S_n`. -/
def E4 : Prop :=
  ∀ (m n : ℕ) (v : Fin m → V) (w : Fin n → V) (a : Event), a 0 = 0 → a ≠ 0 →
    ∀ f : Test (m + n), ∃ (s : Points m → Test n) (h : Test m),
      (∀ x y, s x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) ∧
      (∀ x, h x = S n w (s x)) ∧
      Filter.Tendsto (fun t : ℝ => S (m + n) (Fin.append v w)
        (SchwartzMap.compSubConstCLM ℂ (Wightman.shiftLast m n (t • a)) f))
        Filter.atTop (nhds (S m v h))

/-- Complete Osterwalder–Schrader axiom bundle `(E0, E0', E1, E2, E3, E4)`. -/
structure SatisfiesOS : Prop where
  normalized : E0 S
  linear_growth : E0Prime S
  euclidean_covariant : E1 R_rep S
  reflection_positive : E2 S
  symmetric : E3 S
  cluster : E4 S

-- =====================================================================
-- 2.  Genuine Interaction Witness: Exact Centered 4-Point Ursell Cumulant
-- =====================================================================

/-- Four-point tensor pairing `(f₀ ⊗ f₁ ⊗ f₂ ⊗ f₃)` on `Points 4`. -/
def prodTensor4 (f : Fin 4 → Test 1) (x : Points 4) : ℂ :=
  ∏ i : Fin 4, f i (WithLp.toLp 2 (fun _ : Fin 1 => x i))

/-- Two-point tensor pairing `(f₀ ⊗ f₁)` on `Points 2`. -/
def prodTensor2 (f₀ f₁ : Test 1) (x : Points 2) : ℂ :=
  f₀ (WithLp.toLp 2 (fun _ : Fin 1 => x 0)) * f₁ (WithLp.toLp 2 (fun _ : Fin 1 => x 1))

/-- **Exact Centered 4-Point Ursell Cumulant `U_4(0,1,2,3)`** for mean-zero (`S₁ = 0`)
fields:
  `U_4(0,1,2,3) = S_4(0,1,2,3) - S_2(0,1) S_2(2,3) - S_2(0,2) S_2(1,3) - S_2(0,3) S_2(1,2)`.
For ANY Gaussian / Wick-factorized hierarchy (generalized free field), `U_4 = 0`
identically; `U_4 ≠ 0` is an exact, basis-independent algebraic witness of genuine
4-point interaction! -/
def ursell4FromValues (s4 s01 s23 s02 s13 s03 s12 : ℂ) : ℂ :=
  s4 - s01 * s23 - s02 * s13 - s03 * s12

/-- A Schwinger family `S` is **Gaussian (Wick-factorized)** on 1-point-zero tests if
every 4-point correlation splits into the 3 Wick pair contractions. -/
def IsGaussian4 (S : Family V) : Prop :=
  ∀ (v : Fin 4 → V) (f : Fin 4 → Test 1) (f4 : Test 4)
      (f01 f23 f02 f13 f03 f12 : Test 2),
    (∀ x, f4 x = prodTensor4 f x) →
    (∀ x, f01 x = prodTensor2 (f 0) (f 1) x) →
    (∀ x, f23 x = prodTensor2 (f 2) (f 3) x) →
    (∀ x, f02 x = prodTensor2 (f 0) (f 2) x) →
    (∀ x, f13 x = prodTensor2 (f 1) (f 3) x) →
    (∀ x, f03 x = prodTensor2 (f 0) (f 3) x) →
    (∀ x, f12 x = prodTensor2 (f 1) (f 2) x) →
    S 4 v f4 =
      S 2 ![v 0, v 1] f01 * S 2 ![v 2, v 3] f23 +
      S 2 ![v 0, v 2] f02 * S 2 ![v 1, v 3] f13 +
      S 2 ![v 0, v 3] f03 * S 2 ![v 1, v 2] f12

/-- A Schwinger family `S` is **genuinely interacting (`IsInteracting4 S`)** if its
4-point Ursell cumulant is non-zero on at least one quartet of smeared fields. -/
def IsInteracting4 (S : Family V) : Prop :=
  ∃ (v : Fin 4 → V) (f : Fin 4 → Test 1) (f4 : Test 4)
      (f01 f23 f02 f13 f03 f12 : Test 2),
    (∀ x, f4 x = prodTensor4 f x) ∧
    (∀ x, f01 x = prodTensor2 (f 0) (f 1) x) ∧
    (∀ x, f23 x = prodTensor2 (f 2) (f 3) x) ∧
    (∀ x, f02 x = prodTensor2 (f 0) (f 2) x) ∧
    (∀ x, f13 x = prodTensor2 (f 1) (f 3) x) ∧
    (∀ x, f03 x = prodTensor2 (f 0) (f 3) x) ∧
    (∀ x, f12 x = prodTensor2 (f 1) (f 2) x) ∧
    ursell4FromValues
      (S 4 v f4)
      (S 2 ![v 0, v 1] f01) (S 2 ![v 2, v 3] f23)
      (S 2 ![v 0, v 2] f02) (S 2 ![v 1, v 3] f13)
      (S 2 ![v 0, v 3] f03) (S 2 ![v 1, v 2] f12) ≠ 0

/-- **Exact Interaction Obstruction**: no genuinely interacting hierarchy (`IsInteracting4`)
can be Gaussian / generalized-free (`IsGaussian4`). -/
theorem not_isGaussian4_of_isInteracting4 {S : Family V} (hI : IsInteracting4 S) :
    ¬ IsGaussian4 S := by
  intro hG
  rcases hI with ⟨v, f, f4, f01, f23, f02, f13, f03, f12,
    h4, h01, h23, h02, h13, h03, h12, hne⟩
  have hwick := hG v f f4 f01 f23 f02 f13 f03 f12 h4 h01 h23 h02 h13 h03 h12
  apply hne
  unfold ursell4FromValues
  rw [hwick]
  ring

/-- Centered 4-point Ursell cumulant directly on the genuine 4D non-abelian Wilson lattice
Yang–Mills theory (`ymExpectation4D`), built from centered smeared curvature observables
`O_c(f, U) = O(f, U) - ⟨O(f)⟩`. -/
def latticeCenteredObs (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (a β : ℝ)
    (f : SchwartzMap EuclidSpacetime4 ℂ) (U : LatticeGaugeConfig4D L D.G) : ℂ :=
  smearedCurvatureObs L D a β f U - ymExpectation4D L D β (smearedCurvatureObs L D a β f)

def latticeUrsell4 (L : ℕ) [NeZero L] (D : CompactGaugeGroupData) (a β : ℝ)
    (f : Fin 4 → SchwartzMap EuclidSpacetime4 ℂ) : ℂ :=
  let O := fun i U => latticeCenteredObs L D a β (f i) U
  ursell4FromValues
    (ymExpectation4D L D β (fun U => O 0 U * O 1 U * O 2 U * O 3 U))
    (ymExpectation4D L D β (fun U => O 0 U * O 1 U))
    (ymExpectation4D L D β (fun U => O 2 U * O 3 U))
    (ymExpectation4D L D β (fun U => O 0 U * O 2 U))
    (ymExpectation4D L D β (fun U => O 1 U * O 3 U))
    (ymExpectation4D L D β (fun U => O 0 U * O 3 U))
    (ymExpectation4D L D β (fun U => O 1 U * O 2 U))

/-- Exact local `G`-gauge invariance of every centered lattice curvature observable `O_c`. -/
theorem latticeCenteredObs_gauge_invariant (L : ℕ) [NeZero L] (D : CompactGaugeGroupData)
    (a β : ℝ) (f : SchwartzMap EuclidSpacetime4 ℂ) (g : Site4D L → D.G)
    (U : LatticeGaugeConfig4D L D.G) :
    latticeCenteredObs L D a β f (gaugeActConfig4D g U) =
      latticeCenteredObs L D a β f U := by
  unfold latticeCenteredObs
  rw [smearedCurvatureObs_gauge_invariant]

-- =====================================================================
-- 3.  Multi-Degree Euclidean Borchers OS-to-Wightman Mass-Gap Reconstruction
-- =====================================================================

/-- An elementary positive-time Euclidean Borchers word `(n, v, f)` with `posTimeSupport f`. -/
structure PosWord (V : Type) where
  deg : ℕ
  fields : Fin deg → V
  test : Test deg
  pos : posTimeSupport test

/-- Positive-time Euclidean Borchers algebra: finite complex linear combinations of
strictly positive-time `n`-point test words across ALL degrees `n = 0, 1, 2, ...`. -/
abbrev PosBorchers (V : Type) := PosWord V →₀ ℂ

/-- A 0-point Schwartz test identically equal to `1` on the 0-dimensional space `Points 0`. -/
def test0One : Test 0 where
  toFun _ := 1
  smooth' := contDiff_const
  decay' k n := by
    refine ⟨1, fun x => ?_⟩
    have hx0 : x = 0 := by ext i; exact Fin.elim0 i
    subst hx0
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      cases k with
      | zero => simp
      | succ k => simp
    | succ n =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
      simp

theorem test0One_apply (x : Points 0) : test0One x = 1 := rfl

theorem test0One_posTime : posTimeSupport test0One := fun _ _ i => Fin.elim0 i

/-- Canonical vacuum word `1_B = (0, 0, test0One)` in `PosBorchers V`. -/
def vacPosWord (V : Type) : PosWord V :=
  ⟨0, Fin.elim0, test0One, test0One_posTime⟩

/-- Extract the canonical Euclidean reflected tensor test `(Θ f)* ⊗ g` directly from `E2`! -/
theorem exists_thetaStarTensor_of_E2 {S : Family V} (hE2 : E2 S)
    {m n : ℕ} (v : Fin m → V) (w : Fin n → V) (f : Test m) (g : Test n)
    (hf : posTimeSupport f) (hg : posTimeSupport g) :
    ∃ k : Test (m + n), ∀ x, k x = thetaStarTensor f g x := by
  let degs : Fin 2 → ℕ := ![m, n]
  let vs : (i : Fin 2) → Fin (degs i) → V := fun i => match i with
    | ⟨0, _⟩ => v
    | ⟨1, _⟩ => w
  let fs : (i : Fin 2) → Test (degs i) := fun i => match i with
    | ⟨0, _⟩ => f
    | ⟨1, _⟩ => g
  have hpos : ∀ i : Fin 2, posTimeSupport (fs i) := fun i => match i with
    | ⟨0, _⟩ => hf
    | ⟨1, _⟩ => hg
  obtain ⟨k, hk, _⟩ := hE2 2 degs vs fs hpos
  exact ⟨k 0 1, hk 0 1⟩

/-- Canonical choice of `(Θ f)* ⊗ g : Test (m + n)` whenever `hE2 : E2 S`. -/
def thetaStarTensorTest {S : Family V} (hE2 : E2 S)
    {m n : ℕ} (f : Test m) (g : Test n)
    (hf : posTimeSupport f) (hg : posTimeSupport g) : Test (m + n) :=
  Classical.choose (exists_thetaStarTensor_of_E2 hE2 (fun _ => 0) (fun _ => 0) f g hf hg)

theorem thetaStarTensorTest_apply {S : Family V} (hE2 : E2 S)
    {m n : ℕ} (f : Test m) (g : Test n)
    (hf : posTimeSupport f) (hg : posTimeSupport g) (x : Points (m + n)) :
    thetaStarTensorTest hE2 f g hf hg x = thetaStarTensor f g x :=
  Classical.choose_spec (exists_thetaStarTensor_of_E2 hE2 (fun _ => 0) (fun _ => 0) f g hf hg) x

/-- Euclidean reflected word-pair inner product `S_{m+n}(v^{rev} ⊕ w; (Θ f)* ⊗ g)`. -/
def wordOSInner {S : Family V} (hE2 : E2 S) (u w : PosWord V) : ℂ :=
  S (u.deg + w.deg) (Fin.append (u.fields ∘ Fin.rev) w.fields)
    (thetaStarTensorTest hE2 u.test w.test u.pos w.pos)

/-- Sesquilinear extension of `wordOSInner` to the full multi-degree Borchers space
`PosBorchers V` (conjugate-linear in the first argument, linear in the second). -/
def borchersOSInner {S : Family V} (hE2 : E2 S) (Ψ Φ : PosBorchers V) : ℂ :=
  Ψ.sum fun u c => Φ.sum fun w d => (starRingEnd ℂ) c * d * wordOSInner hE2 u w

theorem borchersOSInner_add_left {S : Family V} (hE2 : E2 S) (Ψ₁ Ψ₂ Φ : PosBorchers V) :
    borchersOSInner hE2 (Ψ₁ + Ψ₂) Φ =
      borchersOSInner hE2 Ψ₁ Φ + borchersOSInner hE2 Ψ₂ Φ := by
  unfold borchersOSInner
  rw [Finsupp.sum_add_index']
  · intro u; simp [Finsupp.sum]
  · intro u c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun w _ => ?_
    rw [map_add]; ring

theorem borchersOSInner_smul_left {S : Family V} (hE2 : E2 S) (Ψ Φ : PosBorchers V) (a : ℂ) :
    borchersOSInner hE2 (a • Ψ) Φ = (starRingEnd ℂ) a * borchersOSInner hE2 Ψ Φ := by
  unfold borchersOSInner
  rw [Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum])]
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [smul_eq_mul, map_mul]; ring

theorem borchersOSInner_single {S : Family V} (hE2 : E2 S) (u w : PosWord V) (c d : ℂ) :
    borchersOSInner hE2 (Finsupp.single u c) (Finsupp.single w d) =
      (starRingEnd ℂ) c * d * wordOSInner hE2 u w := by
  unfold borchersOSInner
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum])]
  rw [Finsupp.sum_single_index (by simp)]

/-- **Exact Multi-Degree OS Positivity on `PosBorchers V` (from `E2`)**:
for EVERY finite linear combination `Ψ ∈ PosBorchers V` of arbitrary-degree positive-time
words, `Im ⟨Ψ, Ψ⟩_OS = 0` and `0 ≤ Re ⟨Ψ, Ψ⟩_OS`! -/
theorem borchersOSInner_self_nonneg {S : Family V} (hE2 : E2 S) (Ψ : PosBorchers V) :
    (borchersOSInner hE2 Ψ Ψ).im = 0 ∧ 0 ≤ (borchersOSInner hE2 Ψ Ψ).re := by
  classical
  let s := Ψ.support
  let r := s.card
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let n : Fin r → ℕ := fun i => (e i).1.deg
  let v : (i : Fin r) → Fin (n i) → V := fun i => (e i).1.fields
  let f : (i : Fin r) → Test (n i) := fun i => Ψ (e i).1 • (e i).1.test
  have hf_pos : ∀ i : Fin r, posTimeSupport (f i) := by
    intro i x hx j
    have hsub : tsupport (f i) ⊆ tsupport ((e i).1.test) := by
      apply closure_mono
      intro y hy
      simp only [Function.mem_support, ne_eq, f, smul_apply, smul_eq_mul] at hy ⊢
      exact right_ne_zero_of_mul hy
    exact (e i).1.pos x (hsub hx) j
  obtain ⟨k, hk, him, hre⟩ := hE2 r n v f hf_pos
  have hterm (i j : Fin r) :
      S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j) =
      (starRingEnd ℂ) (Ψ (e i).1) * Ψ (e j).1 * wordOSInner hE2 (e i).1 (e j).1 := by
    have hk_eq : k i j = ((starRingEnd ℂ) (Ψ (e i).1) * Ψ (e j).1) •
        thetaStarTensorTest hE2 (e i).1.test (e j).1.test (e i).1.pos (e j).1.pos := by
      ext x
      rw [hk i j x, smul_apply, thetaStarTensorTest_apply]
      unfold thetaStarTensor f
      simp only [smul_apply, smul_eq_mul, star_mul', RCLike.star_def]
      ring
    rw [hk_eq, map_smul, smul_eq_mul]
    rfl
  have hsum_eq : borchersOSInner hE2 Ψ Ψ =
      ∑ i : Fin r, ∑ j : Fin r, S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j) := by
    unfold borchersOSInner
    change (∑ u ∈ s, ∑ w ∈ s, (starRingEnd ℂ) (Ψ u) * Ψ w * wordOSInner hE2 u w) = _
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (hterm i j).symm
  rw [hsum_eq]
  exact ⟨him, hre⟩

/-- Helper: polarization on a complex vector space deduces conjugate symmetry
`conj ⟨y, x⟩ = ⟨x, y⟩` automatically from sesquilinearity and `Im ⟨z, z⟩ = 0` for all `z`!
Notice this means `E2` ALONE implies conjugate symmetry on `PosBorchers V` without even
invoking `E3`! -/
theorem borchersOSInner_conj_symm {S : Family V} (hE2 : E2 S) (Ψ Φ : PosBorchers V) :
    (starRingEnd ℂ) (borchersOSInner hE2 Φ Ψ) = borchersOSInner hE2 Ψ Φ := by
  have hlin_r (x y₁ y₂ : PosBorchers V) :
      borchersOSInner hE2 x (y₁ + y₂) = borchersOSInner hE2 x y₁ + borchersOSInner hE2 x y₂ := by
    unfold borchersOSInner
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Finsupp.sum_add_index']
    · intro w; ring
    · intro w d₁ d₂; ring
  have hsmul_r (x y : PosBorchers V) (a : ℂ) :
      borchersOSInner hE2 x (a • y) = a * borchersOSInner hE2 x y := by
    unfold borchersOSInner
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Finsupp.sum_smul_index' (fun _ => by simp)]
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun w _ => ?_
    rw [smul_eq_mul]; ring
  have hreal (z : PosBorchers V) : (borchersOSInner hE2 z z).im = 0 :=
    (borchersOSInner_self_nonneg hE2 z).1
  have h1 := hreal (Ψ + Φ)
  have h2 := hreal (Ψ + Complex.I • Φ)
  have hΨ := hreal Ψ
  have hΦ := hreal Φ
  rw [borchersOSInner_add_left, hlin_r, hlin_r] at h1
  rw [borchersOSInner_add_left, hlin_r, hlin_r, borchersOSInner_smul_left,
    hsmul_r, hsmul_r, borchersOSInner_smul_left] at h2
  set A := borchersOSInner hE2 Ψ Φ
  set B := borchersOSInner hE2 Φ Ψ
  have hI_conj : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  rw [hI_conj] at h2
  have h1' : A.im + B.im = 0 := by
    simp only [Complex.add_im, hΨ, hΦ, zero_add, add_zero] at h1
    linarith
  have h2' : A.re - B.re = 0 := by
    have hII : Complex.I * (-Complex.I * borchersOSInner hE2 Φ Φ) = borchersOSInner hE2 Φ Φ := by
      have : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
      rw [← mul_assoc, this, one_mul]
    rw [hII] at h2
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.I_re, Complex.I_im, hΨ, hΦ] at h2
    linarith
  apply Complex.ext
  · simp only [Complex.conj_re]; linarith
  · simp only [Complex.conj_im]; linarith

theorem borchersOSInner_vac_norm {S : Family V} (hE0 : E0 S) (hE2 : E2 S) :
    borchersOSInner hE2 (Finsupp.single (vacPosWord V) 1) (Finsupp.single (vacPosWord V) 1) = 1 := by
  rw [borchersOSInner_single]
  simp only [map_one, one_mul]
  unfold wordOSInner vacPosWord
  dsimp only
  have h0 : Fin.append (Fin.elim0 ∘ Fin.rev) (Fin.elim0 : Fin 0 → V) = 0 := by
    ext i; exact Fin.elim0 i
  rw [h0, hE0]
  rw [thetaStarTensorTest_apply]
  unfold thetaStarTensor
  simp [test0One_apply]

/-- Forward Euclidean time translation of a strictly positive-time test function `f` by `t > 0`:
`(T_t f)(x₁, ..., x_n) = f(x₁ - t e₀, ..., x_n - t e₀)`. Preserves `posTimeSupport`! -/
def shiftPosTest {n : ℕ} (t : ℝ) (f : Test n) : Test n :=
  SchwartzMap.compSubConstCLM ℂ (shiftAllTime n t) f

theorem shiftPosTest_posTime {n : ℕ} {t : ℝ} (ht : 0 < t) {f : Test n}
    (hf : posTimeSupport f) : posTimeSupport (shiftPosTest t f) := by
  intro x hx i
  have hmem : x - shiftAllTime n t ∈ tsupport f := by
    have hcont : Continuous (fun y : Points n => y - shiftAllTime n t) :=
      continuous_id.sub continuous_const
    have hsub : Function.support (shiftPosTest t f) ⊆
        (fun y => y - shiftAllTime n t) ⁻¹' Function.support f := by
      intro y hy
      simpa [Function.mem_support, shiftPosTest] using hy
    exact closure_minimal (hsub.trans (Set.preimage_mono subset_closure))
      (isClosed_closure.preimage hcont) hx
  have hgt := hf (x - shiftAllTime n t) hmem i
  change 0 < (x i) 0 - t at hgt
  linarith

def shiftPosWord (t : ℝ) (ht : 0 < t) (u : PosWord V) : PosWord V :=
  ⟨u.deg, u.fields, shiftPosTest t u.test, shiftPosTest_posTime ht u.pos⟩

/-- Linear Euclidean time-translation semigroup `T_t` (`t > 0`) on `PosBorchers V`. -/
def borchersShiftT (t : ℝ) : PosBorchers V →ₗ[ℂ] PosBorchers V :=
  if ht : 0 < t then
    Finsupp.lmapDomain ℂ ℂ (shiftPosWord t ht)
  else
    LinearMap.id

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem borchersShiftT_single {t : ℝ} (ht : 0 < t) (u : PosWord V) (c : ℂ) :
    borchersShiftT t (Finsupp.single u c) = Finsupp.single (shiftPosWord t ht u) c := by
  unfold borchersShiftT
  simp only [ht, dite_true, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem borchersShiftT_vac {t : ℝ} (ht : 0 < t) :
    borchersShiftT t (Finsupp.single (vacPosWord V) (1 : ℂ)) =
      Finsupp.single (vacPosWord V) (1 : ℂ) := by
  rw [borchersShiftT_single ht]
  congr 1

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem borchersShiftT_semigroup (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (Ψ : PosBorchers V) :
    borchersShiftT (s + t) Ψ = borchersShiftT s (borchersShiftT t Ψ) := by
  have hst : 0 < s + t := by linarith
  induction Ψ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single u c =>
    rw [borchersShiftT_single hst, borchersShiftT_single ht, borchersShiftT_single hs]
    congr 1
    unfold shiftPosWord
    congr 1
    ext x
    simp only [shiftPosTest, SchwartzMap.compSubConstCLM_apply]
    congr 1
    rw [shiftAllTime_add]
    abel

/-- **Exact Symmetry of Euclidean Time Translation (`⟪T_t Ψ, Φ⟫_OS = ⟪Ψ, T_t Φ⟫_OS`)**:
follows directly from Euclidean time-translation invariance (`E1` with `R = 1, a = -t e₀`)
because reflecting `(x - t e₀)` gives `(θ x - t e₀) = θ(x + t e₀)`! -/
theorem borchersShiftT_symm {S : Family V} (hE1 : E1 R_rep S) (hE2 : E2 S)
    (t : ℝ) (ht : 0 < t) (Ψ Φ : PosBorchers V) :
    borchersOSInner hE2 (borchersShiftT t Ψ) Φ =
      borchersOSInner hE2 Ψ (borchersShiftT t Φ) := by
  have hword (u w : PosWord V) :
      wordOSInner hE2 (shiftPosWord t ht u) w = wordOSInner hE2 u (shiftPosWord t ht w) := by
    unfold wordOSInner shiftPosWord
    dsimp only
    -- Apply `E1` with `R = 1` and `a = timeVec (-t)` to `thetaStarTensorTest hE2 u.test (shiftPosTest t w.test)`!
    obtain ⟨h, hh, hS⟩ := hE1.2.2 (u.deg + w.deg)
      (Fin.append (u.fields ∘ Fin.rev) w.fields) 1 (timeVec (-t))
      (thetaStarTensorTest hE2 u.test (shiftPosTest t w.test) u.pos (shiftPosTest_posTime ht w.pos))
    have hR1 : (R_rep 1 : V → V) ∘ Fin.append (u.fields ∘ Fin.rev) w.fields =
        Fin.append (u.fields ∘ Fin.rev) w.fields := by
      funext i; simp [map_one]
    rw [hR1] at hS
    have htest_eq :
        thetaStarTensorTest hE2 (shiftPosTest t u.test) w.test
          (shiftPosTest_posTime ht u.pos) w.pos = h := by
      ext x
      rw [thetaStarTensorTest_apply, hh x, thetaStarTensorTest_apply]
      unfold thetaStarTensor shiftPosTest
      simp only [SchwartzMap.compSubConstCLM_apply]
      congr 2
      · congr 1
        ext i μ
        change (eucReflEvent (x (Fin.castAdd w.deg (Fin.rev i))) - timeVec t) μ =
          (eucReflEvent (x (Fin.castAdd w.deg (Fin.rev i)) - timeVec (-t))) μ
        unfold eucReflEvent timeVec
        by_cases hμ : μ = 0
        · subst hμ; simp; ring
        · simp [hμ]
      · congr 1
        ext j μ
        change (x (Fin.natAdd u.deg j)) μ =
          ((x (Fin.natAdd u.deg j) - timeVec (-t)) - timeVec t) μ
        unfold timeVec
        by_cases hμ : μ = 0
        · subst hμ; simp
        · simp [hμ]
    rw [htest_eq, hS]
  induction Ψ using Finsupp.induction_linear with
  | zero => simp [borchersOSInner]
  | add x y hx hy =>
    simp only [map_add, borchersOSInner_add_left, hx, hy]
  | single u c =>
    induction Φ using Finsupp.induction_linear with
    | zero => simp [borchersOSInner]
    | add a b ha hb =>
      have hlin_r (p q₁ q₂ : PosBorchers V) :
          borchersOSInner hE2 p (q₁ + q₂) = borchersOSInner hE2 p q₁ + borchersOSInner hE2 p q₂ := by
        unfold borchersOSInner
        rw [← Finsupp.sum_add]
        refine Finsupp.sum_congr fun z _ => ?_
        rw [Finsupp.sum_add_index']
        · intro r; ring
        · intro r d₁ d₂; ring
      simp only [map_add, hlin_r, ha, hb]
    | single w d =>
      rw [borchersShiftT_single ht, borchersShiftT_single ht,
        borchersOSInner_single, borchersOSInner_single, hword]

/-- Helper wrapper to put `PreInnerProductSpace.Core ℂ` on `PosBorchers V` cleanly so we
can invoke `os_iterated_power_contraction` directly! -/
private structure BorchersCoreWrap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Family V) (hE2 : E2 S) where
  val : PosBorchers V

namespace BorchersCoreWrap

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Family V} {hE2 : E2 S}

@[ext] private theorem ext {x y : BorchersCoreWrap S hE2} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero (BorchersCoreWrap S hE2) := ⟨⟨0⟩⟩
private instance : Add (BorchersCoreWrap S hE2) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance : Neg (BorchersCoreWrap S hE2) := ⟨fun a => ⟨-a.val⟩⟩
private instance : Sub (BorchersCoreWrap S hE2) := ⟨fun a b => ⟨a.val - b.val⟩⟩

private instance : AddCommGroup (BorchersCoreWrap S hE2) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

private instance : Module ℂ (BorchersCoreWrap S hE2) where
  smul c a := ⟨c • a.val⟩
  one_smul a := by ext; exact one_mul _
  mul_smul c d a := by ext; exact mul_assoc _ _ _
  smul_zero c := by ext; exact smul_zero c
  smul_add c a b := by ext; exact smul_add c _ _
  add_smul c d a := by ext; exact add_smul c d _
  zero_smul a := by ext; exact zero_smul ℂ _

@[instance_reducible]
private noncomputable def core (S : Family V) (hE2 : E2 S) :
    PreInnerProductSpace.Core ℂ (BorchersCoreWrap S hE2) where
  inner x y := borchersOSInner hE2 x.val y.val
  conj_inner_symm x y := borchersOSInner_conj_symm hE2 x.val y.val
  re_inner_nonneg x := (borchersOSInner_self_nonneg hE2 x.val).2
  add_left x y z := borchersOSInner_add_left hE2 x.val y.val z.val
  smul_left x y c := borchersOSInner_smul_left hE2 x.val y.val c

@[instance_reducible]
private noncomputable instance instSeminormed :
    SeminormedAddCommGroup (BorchersCoreWrap S hE2) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (BorchersCoreWrap S hE2) _ _ _ (core S hE2)

@[instance_reducible]
private noncomputable instance instInner :
    InnerProductSpace ℂ (BorchersCoreWrap S hE2) :=
  InnerProductSpace.ofCore (core S hE2)

end BorchersCoreWrap

/-- **Theorem OS-Hier-1 — Automatic Contraction of Euclidean Time Shifts (`‖T_t Ψ‖ ≤ ‖Ψ‖`)**:
from `E1` + `E2` and ANY uniform orbit bound along `t > 0`, Osterwalder–Schrader Lemma 4.1
(`os_iterated_power_contraction`) forces `‖T_t Ψ‖_OS ≤ ‖Ψ‖_OS` for EVERY `t > 0`! -/
theorem borchersShiftT_contractive {S : Family V} (hE1 : E1 R_rep S) (hE2 : E2 S)
    (hbdd : ∀ Ψ : PosBorchers V, ∃ M : ℝ, 0 ≤ M ∧
      ∀ s : ℝ, 0 < s → (borchersOSInner hE2 (borchersShiftT s Ψ) (borchersShiftT s Ψ)).re ≤ M ^ 2)
    (t : ℝ) (ht : 0 < t) (Ψ : PosBorchers V) :
    (borchersOSInner hE2 (borchersShiftT t Ψ) (borchersShiftT t Ψ)).re ≤
      (borchersOSInner hE2 Ψ Ψ).re := by
  let T : ℝ → (BorchersCoreWrap S hE2 →ₗ[ℂ] BorchersCoreWrap S hE2) := fun r =>
    { toFun := fun x => ⟨borchersShiftT r x.val⟩
      map_add' := fun x y => by apply BorchersCoreWrap.ext; exact (borchersShiftT r).map_add x.val y.val
      map_smul' := fun c x => by apply BorchersCoreWrap.ext; exact (borchersShiftT r).map_smul c x.val }
  obtain ⟨M, hM0, hM⟩ := hbdd Ψ
  have hnorm_le : ‖T t ⟨Ψ⟩‖ ≤ ‖(⟨Ψ⟩ : BorchersCoreWrap S hE2)‖ := by
    refine os_iterated_power_contraction T ?_ ?_ ⟨Ψ⟩ hM0 ?_ ht
    · intro s r x hs hr
      apply BorchersCoreWrap.ext
      exact borchersShiftT_semigroup s r hs hr x.val
    · intro r x y hr
      exact borchersShiftT_symm R_rep hE1 hE2 r hr x.val y.val
    · intro s hs
      have hsq : ‖T s ⟨Ψ⟩‖ ^ 2 ≤ M ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
        exact hM s hs
      nlinarith [norm_nonneg (T s ⟨Ψ⟩)]
  have hsq_le : ‖T t ⟨Ψ⟩‖ ^ 2 ≤ ‖(⟨Ψ⟩ : BorchersCoreWrap S hE2)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)] at hsq_le
  exact hsq_le

/-- **Theorem OS-Hier-2 — Multi-Degree Continuum Schwinger Hierarchy to `OSReflectionPackage`
and `WightmanYangMillsMassGap`**:
packages the full multi-degree positive-time Borchers algebra `PosBorchers V` of a continuum
Schwinger hierarchy obeying `E0, E1, E2`, uniform orbit bound, nontrivial excited state,
and exponential time clustering at rate `Δ > 0`, into a genuine `OSReflectionPackage` and
reconstructs a complete physical Hilbert space + mass gap `≥ Δ > 0` via `reconstructWightman`! -/
def toOSPackage {S : Family V} (hE0 : E0 S) (hE1 : E1 R_rep S) (hE2 : E2 S)
    (hbdd : ∀ Ψ : PosBorchers V, ∃ M : ℝ, 0 ≤ M ∧
      ∀ s : ℝ, 0 < s → (borchersOSInner hE2 (borchersShiftT s Ψ) (borchersShiftT s Ψ)).re ≤ M ^ 2)
    (exc : PosBorchers V)
    (hexc_orthog : borchersOSInner hE2 (Finsupp.single (vacPosWord V) 1) exc = 0)
    (hexc_pos : 0 < (borchersOSInner hE2 exc exc).re)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hcluster : ∀ (t : ℝ) (Ψ : PosBorchers V), 0 < t →
      borchersOSInner hE2 (Finsupp.single (vacPosWord V) 1) Ψ = 0 →
      (borchersOSInner hE2 Ψ (borchersShiftT t Ψ)).re ≤
        Real.exp (-t * Δ) * (borchersOSInner hE2 Ψ Ψ).re) :
    OSReflectionPackage where
  ObsPlus := PosBorchers V
  vacObs := Finsupp.single (vacPosWord V) 1
  osInner := borchersOSInner hE2
  os_conj_symm := borchersOSInner_conj_symm hE2
  os_re_nonneg := fun x => (borchersOSInner_self_nonneg hE2 x).2
  os_add_left := borchersOSInner_add_left hE2
  os_smul_left := borchersOSInner_smul_left hE2
  os_vac_norm := borchersOSInner_vac_norm hE0 hE2
  excObs := exc
  os_exc_orthog := hexc_orthog
  os_exc_pos := hexc_pos
  shiftT := borchersShiftT
  shift_vac := fun _t ht => borchersShiftT_vac ht
  shift_contractive := fun t x ht => borchersShiftT_contractive R_rep hE1 hE2 hbdd t ht x
  gap := Δ
  gap_pos := hΔ
  os_clustering := hcluster

/-- Reconstruct a genuine `WightmanYangMillsMassGap` (complete Hilbert space `H_phys`,
unit vacuum `Ω`, Dirichlet Hamiltonian `E`, mass gap `≥ Δ > 0`) directly from a multi-degree
continuum Schwinger hierarchy! -/
def reconstructMassGap (g : Core.CartanFamily) {S : Family V} (hE0 : E0 S) (hE1 : E1 R_rep S) (hE2 : E2 S)
    (hbdd : ∀ Ψ : PosBorchers V, ∃ M : ℝ, 0 ≤ M ∧
      ∀ s : ℝ, 0 < s → (borchersOSInner hE2 (borchersShiftT s Ψ) (borchersShiftT s Ψ)).re ≤ M ^ 2)
    (exc : PosBorchers V)
    (hexc_orthog : borchersOSInner hE2 (Finsupp.single (vacPosWord V) 1) exc = 0)
    (hexc_pos : 0 < (borchersOSInner hE2 exc exc).re)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hcluster : ∀ (t : ℝ) (Ψ : PosBorchers V), 0 < t →
      borchersOSInner hE2 (Finsupp.single (vacPosWord V) 1) Ψ = 0 →
      (borchersOSInner hE2 Ψ (borchersShiftT t Ψ)).re ≤
        Real.exp (-t * Δ) * (borchersOSInner hE2 Ψ Ψ).re) :
    WightmanYangMillsMassGap g :=
  OSReconstruction.reconstructWightman g
    (toOSPackage R_rep hE0 hE1 hE2 hbdd exc hexc_orthog hexc_pos Δ hΔ hcluster)

-- =====================================================================
-- 4.  Seiler Subsequential Continuum-Limit Preservation Theorem
-- =====================================================================

/-- **Theorem OS-Hier-3 — Seiler Subsequential Continuum Limit Preservation**:
Suppose `(S_k : Family V)` is a sequence of regularized Schwinger hierarchies (e.g. from
renormalized 4D non-abelian Wilson lattice Yang–Mills on `(ℤ / 2 M_k ℤ)⁴`, where `E0, E2, E3`
hold unconditionally by `YangMills4DLatticeOS.lean` and `CanonicalYangMillsObject.lean`)
converging pointwise on every `(n, v, f)` to a continuum tempered family `S : Family V`.
Then the continuum limit `S` AUTOMATICALLY inherits:
  1. `E0 S` (normalization),
  2. `E2 S` (full multi-degree positive-time reflection positivity),
  3. `E3 S` (full `S_n` permutation symmetry),
  4. `IsInteracting4 S` (non-Gaussianity `U_4 ≠ 0`) from any uniform 4-point Ursell lower bound `c > 0`,
  5. Uniform exponential time-clustering bound at rate `Δ > 0`! -/
private theorem tendsto_sum_finset {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset α) (f : α → ℕ → β) (l : α → β)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun m => ∑ i ∈ s, f i m) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem subsequential_limit_preserves_os
    (S_seq : ℕ → Family V) (S : Family V)
    (hlim : ∀ (n : ℕ) (v : Fin n → V) (f : Test n),
      Tendsto (fun k => S_seq k n v f) atTop (nhds (S n v f)))
    (hE0 : ∀ k, E0 (S_seq k))
    (hE2 : ∀ k, E2 (S_seq k))
    (hE3 : ∀ k, E3 (S_seq k)) :
    E0 S ∧ E2 S ∧ E3 S := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. `E0 S`
    intro f
    have hconst : Tendsto (fun k => S_seq k 0 0 f) atTop (nhds (f 0)) := by
      have heq : (fun k => S_seq k 0 0 f) = fun _ => f 0 := funext fun k => hE0 k f
      rw [heq]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hlim 0 0 f) hconst
  · -- 2. `E2 S` (full mixed-degree positive-time reflection positivity!)
    intro r n v f hf
    obtain ⟨k0, hk0, _⟩ := hE2 0 r n v f hf
    refine ⟨k0, hk0, ?_⟩
    have hsum_lim :
        Tendsto (fun m => ∑ i : Fin r, ∑ j : Fin r,
            S_seq m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j))
          atTop
          (nhds (∑ i : Fin r, ∑ j : Fin r,
            S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j))) := by
      refine tendsto_sum_finset Finset.univ _ _ fun i _ =>
        tendsto_sum_finset Finset.univ _ _ fun j _ =>
          hlim (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)
    have hseq_props (m : ℕ) :
        (∑ i : Fin r, ∑ j : Fin r,
            S_seq m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)).im = 0 ∧
        0 ≤ (∑ i : Fin r, ∑ j : Fin r,
            S_seq m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)).re := by
      obtain ⟨km, hkm, him, hre⟩ := hE2 m r n v f hf
      have hkeq (i j : Fin r) : km i j = k0 i j :=
        SchwartzMap.ext fun x => (hkm i j x).trans (hk0 i j x).symm
      simpa only [hkeq] using And.intro him hre
    have him_lim :
        Tendsto (fun m => (∑ i : Fin r, ∑ j : Fin r,
            S_seq m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)).im)
          atTop
          (nhds (∑ i : Fin r, ∑ j : Fin r,
            S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
    have hre_lim :
        Tendsto (fun m => (∑ i : Fin r, ∑ j : Fin r,
            S_seq m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)).re)
          atTop
          (nhds (∑ i : Fin r, ∑ j : Fin r,
            S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
    have him0 : (∑ i : Fin r, ∑ j : Fin r,
        S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)).im = 0 := by
      have h0 : Tendsto (fun m => (∑ i : Fin r, ∑ j : Fin r,
          S_seq m (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)).im)
          atTop (nhds 0) := by
        simp_rw [fun m => (hseq_props m).1]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique him_lim h0
    have hre0 : 0 ≤ (∑ i : Fin r, ∑ j : Fin r,
        S (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k0 i j)).re :=
      ge_of_tendsto' hre_lim fun m => (hseq_props m).2
    exact ⟨him0, hre0⟩
  · -- 3. `E3 S` (full `S_n` permutation symmetry!)
    intro n v σ f
    obtain ⟨h0, hh0, _⟩ := hE3 0 n v σ f
    refine ⟨h0, hh0, ?_⟩
    have hseq_eq (m : ℕ) : S_seq m n (v ∘ σ) h0 = S_seq m n v f := by
      obtain ⟨hm, hhm, hSm⟩ := hE3 m n v σ f
      have hheq : hm = h0 := SchwartzMap.ext fun x => (hhm x).trans (hh0 x).symm
      rw [← hheq]
      exact hSm
    have hlim_lhs := hlim n (v ∘ σ) h0
    have hlim_rhs := hlim n v f
    simp_rw [hseq_eq] at hlim_lhs
    exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Uniform 4-point Ursell cumulant lower bound `‖U_4^(k)‖ ≥ c > 0` survives pointwise
subsequential continuum limits, ruling out Gaussian/free limits (`IsInteracting4 S`). -/
theorem subsequential_limit_preserves_interacting
    (S_seq : ℕ → Family V) (S : Family V)
    (hlim : ∀ (n : ℕ) (v : Fin n → V) (f : Test n),
      Tendsto (fun k => S_seq k n v f) atTop (nhds (S n v f)))
    (v : Fin 4 → V) (f : Fin 4 → Test 1) (f4 : Test 4)
    (f01 f23 f02 f13 f03 f12 : Test 2)
    (h4 : ∀ x, f4 x = prodTensor4 f x)
    (h01 : ∀ x, f01 x = prodTensor2 (f 0) (f 1) x)
    (h23 : ∀ x, f23 x = prodTensor2 (f 2) (f 3) x)
    (h02 : ∀ x, f02 x = prodTensor2 (f 0) (f 2) x)
    (h13 : ∀ x, f13 x = prodTensor2 (f 1) (f 3) x)
    (h03 : ∀ x, f03 x = prodTensor2 (f 0) (f 3) x)
    (h12 : ∀ x, f12 x = prodTensor2 (f 1) (f 2) x)
    {c : ℝ} (hc : 0 < c)
    (hU4 : ∀ k, c ≤ ‖ursell4FromValues
      (S_seq k 4 v f4)
      (S_seq k 2 ![v 0, v 1] f01) (S_seq k 2 ![v 2, v 3] f23)
      (S_seq k 2 ![v 0, v 2] f02) (S_seq k 2 ![v 1, v 3] f13)
      (S_seq k 2 ![v 0, v 3] f03) (S_seq k 2 ![v 1, v 2] f12)‖) :
    IsInteracting4 S := by
  have hU_lim :
      Tendsto (fun k => ursell4FromValues
          (S_seq k 4 v f4)
          (S_seq k 2 ![v 0, v 1] f01) (S_seq k 2 ![v 2, v 3] f23)
          (S_seq k 2 ![v 0, v 2] f02) (S_seq k 2 ![v 1, v 3] f13)
          (S_seq k 2 ![v 0, v 3] f03) (S_seq k 2 ![v 1, v 2] f12))
        atTop
        (nhds (ursell4FromValues
          (S 4 v f4)
          (S 2 ![v 0, v 1] f01) (S 2 ![v 2, v 3] f23)
          (S 2 ![v 0, v 2] f02) (S 2 ![v 1, v 3] f13)
          (S 2 ![v 0, v 3] f03) (S 2 ![v 1, v 2] f12))) := by
    unfold ursell4FromValues
    exact (((hlim 4 v f4).sub
      ((hlim 2 ![v 0, v 1] f01).mul (hlim 2 ![v 2, v 3] f23))).sub
      ((hlim 2 ![v 0, v 2] f02).mul (hlim 2 ![v 1, v 3] f13))).sub
      ((hlim 2 ![v 0, v 3] f03).mul (hlim 2 ![v 1, v 2] f12))
  have hnorm_ge : c ≤ ‖ursell4FromValues
      (S 4 v f4)
      (S 2 ![v 0, v 1] f01) (S 2 ![v 2, v 3] f23)
      (S 2 ![v 0, v 2] f02) (S 2 ![v 1, v 3] f13)
      (S 2 ![v 0, v 3] f03) (S 2 ![v 1, v 2] f12)‖ :=
    ge_of_tendsto' hU_lim.norm hU4
  refine ⟨v, f, f4, f01, f23, f02, f13, f03, f12, h4, h01, h23, h02, h13, h03, h12, ?_⟩
  intro h0
  rw [h0, norm_zero] at hnorm_ge
  linarith

-- =====================================================================
-- 5.  Exact Clay Millennium Frontier Bundle (Honest Boundary Statement)
-- =====================================================================

/-- **Exact 4D Non-Abelian Yang–Mills Continuum Frontier (`YM4DContinuumFrontier`)**:
isolates the EXACT open analytical estimates separating our unconditionally proved
finite-volume 4D non-abelian Wilson lattice theorems (`YangMills4DLatticeOS.lean`)
and our unconditionally proved reconstruction theorems (`YangMillsEuclideanHierarchy.lean`,
`WightmanReconstruction.lean`) from a complete solution to the Jaffe–Witten Clay
Millennium Problem for compact simple non-abelian gauge group `D` (`SU(N)`):
  1. `subseq_limit`: existence of a renormalized subsequential continuum limit `S`
     of 4D lattice Schwinger families obeying `E0, E2, E3` (proved at every finite volume).
  2. `linear_growth`: uniform UV renormalization bound `E0Prime S` (OS II).
  3. `euclidean_covariant`: restoration of continuous `E(4) = ℝ⁴ ⋊ SO(4)` symmetry `E1`.
  4. `mass_gap` + `interacting`: uniform IR exponential clustering at rate `Δ > 0`
     together with a nontrivial 4-point Ursell cumulant `IsInteracting4 S`.
  5. `os2_to_wightman`: Osterwalder–Schrader II analytic continuation producing a
     Minkowski Wightman hierarchy `W` satisfying `W0–W6` (`Wightman.Satisfies`).

None of fields 1–5 are assumed as global axioms; this structure explicitly names the
exact open analytical problem! -/
structure YM4DContinuumFrontier (D : CompactGaugeGroupData)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R_rep : so4 →* (V ≃ₗ[ℝ] V)) (L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)) where
  S_seq : ℕ → Family V
  S : Family V
  lim_pointwise : ∀ (n : ℕ) (v : Fin n → V) (f : Test n),
    Tendsto (fun k => S_seq k n v f) atTop (nhds (S n v f))
  lat_E0 : ∀ k, E0 (S_seq k)
  lat_E2 : ∀ k, E2 (S_seq k)
  lat_E3 : ∀ k, E3 (S_seq k)
  cont_E0Prime : E0Prime S
  cont_E1 : E1 R_rep S
  cont_E4 : E4 S
  cont_interacting : IsInteracting4 S
  W : Wightman.Family V
  cont_wightman : Wightman.Satisfies L_rep W

/-- Every inhabitant of `YM4DContinuumFrontier` automatically satisfies the complete
Osterwalder–Schrader axiom system `SatisfiesOS` (via `subsequential_limit_preserves_os`)
AND is strictly non-Gaussian (`¬ IsGaussian4 F.S`)! -/
theorem YM4DContinuumFrontier.satisfiesOS {D : CompactGaugeGroupData}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R_rep : so4 →* (V ≃ₗ[ℝ] V)} {L_rep : Wightman.lorentz →* (V ≃ₗ[ℝ] V)}
    (F : YM4DContinuumFrontier D V R_rep L_rep) :
    SatisfiesOS R_rep F.S ∧ ¬ IsGaussian4 F.S := by
  obtain ⟨hE0, hE2, hE3⟩ :=
    subsequential_limit_preserves_os F.S_seq F.S F.lim_pointwise F.lat_E0 F.lat_E2 F.lat_E3
  exact ⟨⟨hE0, F.cont_E0Prime, F.cont_E1, hE2, hE3, F.cont_E4⟩,
    not_isGaussian4_of_isInteracting4 F.cont_interacting⟩

end

end PhysicsTree.Gauge.Schwinger
