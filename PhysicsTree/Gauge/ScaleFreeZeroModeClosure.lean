/-
  PhysicsTree/Gauge/ScaleFreeZeroModeClosure.lean
  ===============================================

  In the library. No `sorry`. The analytic residuals are uninhabited.

  Finite-shell `𝔰𝔲(N)` truncation on flat `ℝ⁴`: curvature, transverse modes,
  `O(4)`, finite-`K` OS0/OS3, and the `n ≤ 1` Cauchy and translation statements.
  Those are terms.

  `YMFlatAnalyticResidual` is the curvature-shell residual: the `n ≥ 2` Cauchy
  tail and translation defect, the reflection-positivity defect, a positive
  decay rate, positive variance, a bounded excited-energy quotient, and a
  nonzero Ursell cumulant. `ContinuumPackages` pairs that residual with the
  scale-free truncation and its uninhabited Schwinger datum. `ContinuumPackages.read`
  projects the pair to the lattice-free spectral object, the pure `n = 0`
  inhabitation, and the `ℝ⁴` zero-mode record.
-/

import PhysicsTree.Gauge.ScaleFreeContinuumSchwinger
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.Polynomial.Eval.Defs

open MeasureTheory BigOperators Matrix Filter Topology
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

private theorem cont_finset_sum_zm {X A ι : Type*} [TopologicalSpace X]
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

private theorem cont_finset_prod_zm {X A ι : Type*} [TopologicalSpace X]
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

private theorem integrable_finset_sum_zm {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_zm {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_zm t f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem tendsto_finset_sum_nhds_zero {ι α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] [ContinuousAdd α] (s : Finset ι) (f : ι → ℝ → α)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun t => ∑ i ∈ s, f i t) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem sq_sum_fin_le {N : ℕ} (g : Fin N → ℝ) :
    (∑ k : Fin N, g k) ^ 2 ≤ (N : ℝ) * ∑ k : Fin N, (g k) ^ 2 := by
  have hdiff : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i : Fin N, ∑ j : Fin N, (g i - g j) ^ 2) =
      2 * (N : ℝ) * (∑ k : Fin N, (g k) ^ 2) - 2 * (∑ k : Fin N, g k) ^ 2 := by
    have hpt : ∀ i j : Fin N, (g i - g j) ^ 2 = (g i) ^ 2 - 2 * (g i * g j) + (g j) ^ 2 :=
      fun i j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ i : Fin N, ∑ _j : Fin N, (g i) ^ 2) = (N : ℝ) * ∑ i : Fin N, (g i) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : (∑ _i : Fin N, ∑ j : Fin N, (g j) ^ 2) = (N : ℝ) * ∑ j : Fin N, (g j) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, ← Finset.sum_mul]
    ring
  linarith

-- =====================================================================
-- 1.  Concrete `𝔰𝔲(N)` Matrix Lie Algebra (`N = lieMinRepDim g ≥ 2`)
-- =====================================================================

/-- Every valid compact simple Cartan–Killing group has minimal representation dimension `≥ 2`. -/
theorem lieMinRepDim_ge_two_of_valid
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    2 ≤ lieMinRepDim g := by
  cases g with
  | A r => simp only [isValidCompactSimple] at hg; simp only [lieMinRepDim]; omega
  | B r => simp only [isValidCompactSimple] at hg; simp only [lieMinRepDim]; omega
  | C r => simp only [isValidCompactSimple] at hg; simp only [lieMinRepDim]; omega
  | D r => simp only [isValidCompactSimple] at hg; simp only [lieMinRepDim]; omega
  | G2 | F4 | E6 | E7 | E8 => decide

/-- Matrix commutator `[X, Y] = X * Y - Y * X` on `N × N` complex matrices. -/
def suLieBracket {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  X * Y - Y * X

theorem suLieBracket_skew {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    suLieBracket X Y = -suLieBracket Y X := by
  unfold suLieBracket; abel

theorem suLieBracket_add_left {N : ℕ} (X₁ X₂ Y : Matrix (Fin N) (Fin N) ℂ) :
    suLieBracket (X₁ + X₂) Y = suLieBracket X₁ Y + suLieBracket X₂ Y := by
  unfold suLieBracket; noncomm_ring

theorem suLieBracket_add_right {N : ℕ} (X Y₁ Y₂ : Matrix (Fin N) (Fin N) ℂ) :
    suLieBracket X (Y₁ + Y₂) = suLieBracket X Y₁ + suLieBracket X Y₂ := by
  unfold suLieBracket; noncomm_ring

theorem suLieBracket_smul_left {N : ℕ} (c : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    suLieBracket (c • X) Y = c • suLieBracket X Y := by
  ext a b
  simp only [suLieBracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.smul_sum, smul_sub]

theorem suLieBracket_smul_right {N : ℕ} (c : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    suLieBracket X (c • Y) = c • suLieBracket X Y := by
  ext a b
  simp only [suLieBracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Finset.smul_sum, smul_sub]

/-- Real Lie algebra `𝔰𝔲(N)` of traceless skew-Hermitian `N × N` complex matrices. -/
def suMatrixSubspace (N : ℕ) : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ) where
  carrier := { X | X.conjTranspose = -X ∧ Matrix.trace X = 0 }
  zero_mem' := by simp
  add_mem' {X Y} hX hY := ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
    by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  smul_mem' c {X} hX := by
    refine ⟨?_, by rw [Matrix.trace_smul, hX.2, smul_zero]⟩
    ext a b
    have hab : X.conjTranspose a b = (-X) a b := congrArg (fun M => M a b) hX.1
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply] at hab
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
      Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, hab]
    ring

instance suMatrixSubspace_finiteDimensional (N : ℕ) :
    FiniteDimensional ℝ (suMatrixSubspace N) :=
  inferInstance

/-- `𝔰𝔲(N)` is closed under the matrix Lie bracket `[X, Y] = X * Y - Y * X`. -/
theorem suLieBracket_mem {N : ℕ} {X Y : Matrix (Fin N) (Fin N) ℂ}
    (hX : X ∈ suMatrixSubspace N) (hY : Y ∈ suMatrixSubspace N) :
    suLieBracket X Y ∈ suMatrixSubspace N := by
  refine ⟨?_, ?_⟩
  · unfold suLieBracket
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hX.1, hY.1, neg_mul_neg, neg_mul_neg]
    abel
  · unfold suLieBracket
    rw [Matrix.trace_sub, Matrix.trace_mul_comm X Y, sub_self]

/-- For any skew-Hermitian matrix `Mᴴ = -M`, `tr(M²) = -‖M‖_HS²` (real and non-positive). -/
theorem su_trace_sq_eq_neg_hsNormSq {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.conjTranspose = -M) :
    Matrix.trace (M * M) = -(hsNormSq M : ℂ) := by
  have hsq : M * M = -(M * M.conjTranspose) := by rw [hM, mul_neg, neg_neg]
  rw [hsq, Matrix.trace_neg, neg_inj]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hsNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

theorem su_trace_sq_conj {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.conjTranspose = -M) :
    (starRingEnd ℂ) (Matrix.trace (M * M)) = Matrix.trace (M * M) := by
  rw [su_trace_sq_eq_neg_hsNormSq hM, map_neg, Complex.conj_ofReal]

/-- Real Hilbert–Schmidt inner product on `N × N` complex matrices. -/
noncomputable def hsMatInner {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ∑ a : Fin N, ∑ b : Fin N, ((starRingEnd ℂ) (X a b) * Y a b).re

theorem hsMatInner_self {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    hsMatInner X X = hsNormSq X := by
  unfold hsMatInner hsNormSq
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem hsNormSq_add_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    hsNormSq (X + Y) ≤ 2 * hsNormSq X + 2 * hsNormSq Y := by
  unfold hsNormSq
  calc
    ∑ a : Fin N, ∑ b : Fin N, ‖(X + Y) a b‖ ^ 2
        ≤ ∑ a : Fin N, ∑ b : Fin N, (2 * ‖X a b‖ ^ 2 + 2 * ‖Y a b‖ ^ 2) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have htri : ‖(X + Y) a b‖ ≤ ‖X a b‖ + ‖Y a b‖ := norm_add_le (X a b) (Y a b)
          nlinarith [norm_nonneg ((X + Y) a b), sq_nonneg (‖X a b‖ - ‖Y a b‖)]
    _ = 2 * (∑ a, ∑ b, ‖X a b‖ ^ 2) + 2 * (∑ a, ∑ b, ‖Y a b‖ ^ 2) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib]

theorem hsNormSq_mul_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    hsNormSq (X * Y) ≤ (N : ℝ) * hsNormSq X * hsNormSq Y := by
  unfold hsNormSq
  calc
    ∑ a : Fin N, ∑ b : Fin N, ‖(X * Y) a b‖ ^ 2
        ≤ ∑ a : Fin N, ∑ b : Fin N,
            (N : ℝ) * ∑ k : Fin N, ‖X a k‖ ^ 2 * ‖Y k b‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          rw [Matrix.mul_apply]
          have h1 : ‖∑ k : Fin N, X a k * Y k b‖ ≤ ∑ k : Fin N, ‖X a k‖ * ‖Y k b‖ := by
            simpa [norm_mul] using norm_sum_le (Finset.univ : Finset (Fin N))
              (fun k => X a k * Y k b)
          have hsq : ‖∑ k : Fin N, X a k * Y k b‖ ^ 2 ≤
              (∑ k : Fin N, ‖X a k‖ * ‖Y k b‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          have h2 : (∑ k : Fin N, ‖X a k‖ * ‖Y k b‖) ^ 2 ≤
              (N : ℝ) * ∑ k : Fin N, (‖X a k‖ * ‖Y k b‖) ^ 2 :=
            sq_sum_fin_le (fun k => ‖X a k‖ * ‖Y k b‖)
          simpa [mul_pow] using le_trans hsq h2
    _ = (N : ℝ) * ∑ a : Fin N, ∑ k : Fin N, ∑ b : Fin N, ‖X a k‖ ^ 2 * ‖Y k b‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (N : ℝ) * (∑ a : Fin N, ∑ k : Fin N, ‖X a k‖ ^ 2) *
          (∑ j : Fin N, ∑ b : Fin N, ‖Y j b‖ ^ 2) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [Finset.sum_comm (f := fun j b => ‖Y j b‖ ^ 2)]
          exact Finset.sum_le_sum fun b _ =>
            Finset.single_le_sum (f := fun j => ‖Y j b‖ ^ 2)
              (fun j _ => sq_nonneg _) (Finset.mem_univ k)

-- =====================================================================
-- 2.  `O(4)`-Invariant Polynomial Spaces & Gaussian Decay Disjointness
-- =====================================================================

/-- Linear multiplication by coordinate `x_μ` on `ℝ⁴ → ℝ`. -/
def mulCoordLM (μ : Fin 4) : (EuclidSpacetime4 → ℝ) →ₗ[ℝ] (EuclidSpacetime4 → ℝ) where
  toFun p x := x μ * p x
  map_add' p q := by ext x; simp only [Pi.add_apply]; ring
  map_smul' c p := by ext x; simp [mul_left_comm]

/-- Polynomials on `ℝ⁴` of total degree `≤ D`, defined inductively so `O(4)` invariance,
    smoothness, partial-derivative closure, and finite dimensionality are immediate. -/
def polySpace : ℕ → Submodule ℝ (EuclidSpacetime4 → ℝ)
  | 0 => Submodule.span ℝ { fun _ => (1 : ℝ) }
  | D + 1 => polySpace D ⊔ (⨆ μ : Fin 4, (polySpace D).map (mulCoordLM μ))

theorem polySpace_le_succ (D : ℕ) : polySpace D ≤ polySpace (D + 1) :=
  le_sup_left

theorem polySpace_mono : Monotone polySpace :=
  monotone_nat_of_le_succ polySpace_le_succ

theorem one_mem_polySpace (D : ℕ) : (fun _ : EuclidSpacetime4 => (1 : ℝ)) ∈ polySpace D :=
  polySpace_mono (Nat.zero_le D) (Submodule.subset_span (Set.mem_singleton _))

theorem mulCoord_mem_polySpace_succ {D : ℕ} (μ : Fin 4) {p : EuclidSpacetime4 → ℝ}
    (hp : p ∈ polySpace D) : (fun x => x μ * p x) ∈ polySpace (D + 1) := by
  have hm : mulCoordLM μ p ∈ (polySpace D).map (mulCoordLM μ) :=
    Submodule.mem_map_of_mem hp
  have hi : mulCoordLM μ p ∈ (⨆ ν : Fin 4, (polySpace D).map (mulCoordLM ν)) :=
    (le_iSup (fun ν : Fin 4 => (polySpace D).map (mulCoordLM ν)) μ) hm
  exact Submodule.mem_sup_right hi

instance polySpace_finiteDimensional : ∀ D : ℕ, FiniteDimensional ℝ (polySpace D)
  | 0 => by
    change FiniteDimensional ℝ ↥(Submodule.span ℝ { fun _ : EuclidSpacetime4 => (1 : ℝ) })
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  | D + 1 => by
    have : FiniteDimensional ℝ (polySpace D) := polySpace_finiteDimensional D
    change FiniteDimensional ℝ ↥(polySpace D ⊔ (⨆ μ : Fin 4, (polySpace D).map (mulCoordLM μ)))
    infer_instance

/-- Every `p ∈ polySpace D` is smooth (`ContDiff ℝ ⊤`). -/
theorem polySpace_contDiff : ∀ {D : ℕ} {p : EuclidSpacetime4 → ℝ},
    p ∈ polySpace D → ContDiff ℝ (⊤ : ℕ∞) p
  | 0, p, hp => by
    unfold polySpace at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ rfl; exact contDiff_const
    · exact contDiff_const
    · intro f g _ _ hf hg; exact hf.add hg
    · intro c f _ hf; exact contDiff_const.mul hf
  | D + 1, p, hp => by
    unfold polySpace at hp
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, v, hv, rfl⟩
    refine (polySpace_contDiff hu).add ?_
    refine Submodule.iSup_induction (fun μ => (polySpace D).map (mulCoordLM μ))
      (motive := fun g => ContDiff ℝ (⊤ : ℕ∞) g) hv ?_ contDiff_const (fun _ _ hg hh => hg.add hh)
    rintro μ _ ⟨q, hq, rfl⟩
    have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclidSpacetime4 => x μ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff
    exact hproj.mul (polySpace_contDiff hq)

/-- Polynomial growth bound `|p(x)| ≤ C * (1 + ‖x‖²)^D` for every `p ∈ polySpace D`. -/
theorem polySpace_bound : ∀ {D : ℕ} {p : EuclidSpacetime4 → ℝ},
    p ∈ polySpace D → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclidSpacetime4, |p x| ≤ C * (1 + ‖x‖ ^ 2) ^ D
  | 0, p, hp => by
    unfold polySpace at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ rfl; exact ⟨1, zero_le_one, fun _ => by simp⟩
    · exact ⟨0, le_rfl, fun _ => by simp⟩
    · rintro f g _ _ ⟨Cf, hCf, hbf⟩ ⟨Cg, hCg, hbg⟩
      refine ⟨Cf + Cg, add_nonneg hCf hCg, fun x => ?_⟩
      calc |(f + g) x| ≤ |f x| + |g x| := abs_add_le _ _
        _ ≤ Cf * (1 + ‖x‖ ^ 2) ^ 0 + Cg * (1 + ‖x‖ ^ 2) ^ 0 := add_le_add (hbf x) (hbg x)
        _ = (Cf + Cg) * (1 + ‖x‖ ^ 2) ^ 0 := by ring
    · rintro c f _ ⟨Cf, hCf, hbf⟩
      refine ⟨|c| * Cf, mul_nonneg (abs_nonneg c) hCf, fun x => ?_⟩
      calc |(c • f) x| = |c| * |f x| := abs_mul c (f x)
        _ ≤ |c| * (Cf * (1 + ‖x‖ ^ 2) ^ 0) := mul_le_mul_of_nonneg_left (hbf x) (abs_nonneg c)
        _ = (|c| * Cf) * (1 + ‖x‖ ^ 2) ^ 0 := by ring
  | D + 1, p, hp => by
    unfold polySpace at hp
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, v, hv, rfl⟩
    obtain ⟨Cu, hCu, hbu⟩ := polySpace_bound hu
    have hv_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclidSpacetime4,
        |v x| ≤ C * (1 + ‖x‖ ^ 2) ^ (D + 1) := by
      refine Submodule.iSup_induction (fun μ => (polySpace D).map (mulCoordLM μ))
        (motive := fun g => ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclidSpacetime4,
          |g x| ≤ C * (1 + ‖x‖ ^ 2) ^ (D + 1))
        hv ?_ ⟨0, le_rfl, fun _ => by simp⟩
        (fun g h ⟨Cg, hCg, hbg⟩ ⟨Ch, hCh, hbh⟩ => ⟨Cg + Ch, add_nonneg hCg hCh, fun x => by
          calc |(g + h) x| ≤ |g x| + |h x| := abs_add_le _ _
            _ ≤ Cg * (1 + ‖x‖ ^ 2) ^ (D + 1) + Ch * (1 + ‖x‖ ^ 2) ^ (D + 1) :=
                  add_le_add (hbg x) (hbh x)
            _ = (Cg + Ch) * (1 + ‖x‖ ^ 2) ^ (D + 1) := by ring⟩)
      rintro μ _ ⟨q, hq, rfl⟩
      obtain ⟨Cq, hCq, hbq⟩ := polySpace_bound hq
      refine ⟨Cq, hCq, fun x => ?_⟩
      change |x μ * q x| ≤ Cq * (1 + ‖x‖ ^ 2) ^ (D + 1)
      rw [abs_mul, pow_succ]
      have hxμ_sq : (x μ) ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun ν _ => sq_nonneg (x ν)) (Finset.mem_univ μ)
      have hxμ : |x μ| ≤ 1 + ‖x‖ ^ 2 := by
        have hsq : |x μ| ^ 2 ≤ ‖x‖ ^ 2 := by rwa [sq_abs]
        nlinarith [sq_nonneg (|x μ| - 1 / 2)]
      calc |x μ| * |q x|
          ≤ (1 + ‖x‖ ^ 2) * (Cq * (1 + ‖x‖ ^ 2) ^ D) :=
            mul_le_mul hxμ (hbq x) (abs_nonneg _) (by positivity)
        _ = Cq * ((1 + ‖x‖ ^ 2) ^ D * (1 + ‖x‖ ^ 2)) := by ring
    obtain ⟨Cv, hCv, hbv⟩ := hv_bd
    refine ⟨Cu + Cv, add_nonneg hCu hCv, fun x => ?_⟩
    have hu_up : |u x| ≤ Cu * (1 + ‖x‖ ^ 2) ^ (D + 1) :=
      le_trans (hbu x) (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [sq_nonneg ‖x‖] : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2) (Nat.le_succ D)) hCu)
    calc |(u + v) x| ≤ |u x| + |v x| := abs_add_le _ _
      _ ≤ Cu * (1 + ‖x‖ ^ 2) ^ (D + 1) + Cv * (1 + ‖x‖ ^ 2) ^ (D + 1) :=
            add_le_add hu_up (hbv x)
      _ = (Cu + Cv) * (1 + ‖x‖ ^ 2) ^ (D + 1) := by ring

/-- `polySpace D` is closed under precomposition with ANY linear map `L : ℝ⁴ →ₗ[ℝ] ℝ⁴`
    (in particular every `R.symm` for `R ∈ O(4)`). -/
theorem polySpace_comp_linear (L : EuclidSpacetime4 →ₗ[ℝ] EuclidSpacetime4) :
    ∀ {D : ℕ} {p : EuclidSpacetime4 → ℝ}, p ∈ polySpace D → (fun x => p (L x)) ∈ polySpace D
  | 0, p, hp => by
    unfold polySpace at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ rfl; exact one_mem_polySpace 0
    · exact (polySpace 0).zero_mem
    · intro f g _ _ hf hg; exact (polySpace 0).add_mem hf hg
    · intro c f _ hf; exact (polySpace 0).smul_mem c hf
  | D + 1, p, hp => by
    unfold polySpace at hp
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, v, hv, rfl⟩
    have huL : (fun x => u (L x)) ∈ polySpace (D + 1) :=
      polySpace_le_succ D (polySpace_comp_linear L hu)
    have hvL : (fun x => v (L x)) ∈ polySpace (D + 1) := by
      refine Submodule.iSup_induction (fun μ => (polySpace D).map (mulCoordLM μ))
        (motive := fun g => (fun x => g (L x)) ∈ polySpace (D + 1)) hv ?_
        (polySpace (D + 1)).zero_mem (fun _ _ hg hh => (polySpace (D + 1)).add_mem hg hh)
      rintro μ _ ⟨q, hq, rfl⟩
      have hqL : (fun x => q (L x)) ∈ polySpace D := polySpace_comp_linear L hq
      have hdecomp : (fun x : EuclidSpacetime4 => L x μ * q (L x)) =
          ∑ ν : Fin 4, (L (EuclideanSpace.single ν 1) μ) •
            (fun x : EuclidSpacetime4 => x ν * q (L x)) := by
        ext x
        have hx : x = ∑ ν : Fin 4, (x ν) • EuclideanSpace.single ν 1 := by
          ext ρ
          simp [Pi.single_apply]
        have hLx : L x μ = ∑ ν : Fin 4, x ν * L (EuclideanSpace.single ν 1) μ := by
          conv_lhs => rw [hx, map_sum]
          simp [Finset.sum_apply]
        rw [hLx, Finset.sum_mul]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun ν _ => by ring
      change (fun x : EuclidSpacetime4 => L x μ * q (L x)) ∈ polySpace (D + 1)
      rw [hdecomp]
      refine Submodule.sum_mem (polySpace (D + 1)) fun ν _ => ?_
      exact (polySpace (D + 1)).smul_mem _ (mulCoord_mem_polySpace_succ ν hqL)
    exact (polySpace (D + 1)).add_mem huL hvL

/-- `polySpace` is closed under multiplication: `polySpace D₁ * polySpace D₂ ⊆ polySpace (D₁ + D₂)`. -/
theorem polySpace_mul_mem : ∀ {D₁ D₂ : ℕ} {p q : EuclidSpacetime4 → ℝ},
    p ∈ polySpace D₁ → q ∈ polySpace D₂ → (fun x => p x * q x) ∈ polySpace (D₁ + D₂)
  | 0, D₂, p, q, hp, hq => by
    rw [Nat.zero_add]
    unfold polySpace at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ rfl; simpa using hq
    · have hz : (fun x : EuclidSpacetime4 => (0 : EuclidSpacetime4 → ℝ) x * q x) = 0 := by
        ext x; simp
      rw [hz]; exact (polySpace D₂).zero_mem
    · intro f g _ _ hf hg
      have heq : (fun x => (f + g) x * q x) =
          (fun x => f x * q x) + (fun x => g x * q x) := by
        ext x; simp [Pi.add_apply, add_mul]
      rw [heq]; exact (polySpace D₂).add_mem hf hg
    · intro c f _ hf
      have heq : (fun x => (c • f) x * q x) = c • (fun x => f x * q x) := by
        ext x; simp [Pi.smul_apply, mul_assoc]
      rw [heq]; exact (polySpace D₂).smul_mem c hf
  | D₁ + 1, D₂, p, q, hp, hq => by
    rw [Nat.succ_add]
    unfold polySpace at hp
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, v, hv, rfl⟩
    have huq : (fun x => u x * q x) ∈ polySpace (D₁ + D₂ + 1) :=
      polySpace_le_succ (D₁ + D₂) (polySpace_mul_mem hu hq)
    have hvq : (fun x => v x * q x) ∈ polySpace (D₁ + D₂ + 1) := by
      refine Submodule.iSup_induction (fun μ => (polySpace D₁).map (mulCoordLM μ))
        (motive := fun g => (fun x => g x * q x) ∈ polySpace (D₁ + D₂ + 1)) hv ?_
        (by
          have hz : (fun x : EuclidSpacetime4 => (0 : EuclidSpacetime4 → ℝ) x * q x) = 0 := by
            ext x; simp
          rw [hz]; exact (polySpace (D₁ + D₂ + 1)).zero_mem)
        (fun g h hg hh => by
          have heq : (fun x => (g + h) x * q x) =
              (fun x => g x * q x) + (fun x => h x * q x) := by
            ext x; simp [Pi.add_apply, add_mul]
          rw [heq]; exact (polySpace (D₁ + D₂ + 1)).add_mem hg hh)
      rintro μ _ ⟨r, hr, rfl⟩
      have hrq : (fun x => r x * q x) ∈ polySpace (D₁ + D₂) := polySpace_mul_mem hr hq
      have heq : (fun x => mulCoordLM μ r x * q x) = fun x => x μ * (r x * q x) := by
        ext x; simp [mulCoordLM, mul_assoc]
      rw [heq]
      exact mulCoord_mem_polySpace_succ μ hrq
    have hsum_eq : (fun x => (u + v) x * q x) =
        (fun x => u x * q x) + (fun x => v x * q x) := by
      ext x; simp [Pi.add_apply, add_mul]
    rw [hsum_eq]
    exact (polySpace (D₁ + D₂ + 1)).add_mem huq hvq

/-- `polySpace D` is closed under partial differentiation `∂_μ`. -/
theorem polySpace_pderiv_mem (μ : Fin 4) : ∀ {D : ℕ} {p : EuclidSpacetime4 → ℝ},
    p ∈ polySpace D → (fun x => fderiv ℝ p x (EuclideanSpace.single μ 1)) ∈ polySpace D
  | 0, p, hp => by
    unfold polySpace at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ rfl
      have hz : (fun x : EuclidSpacetime4 =>
          fderiv ℝ (fun _ : EuclidSpacetime4 => (1 : ℝ)) x (EuclideanSpace.single μ 1)) = 0 := by
        ext x; simp
      rw [hz]; exact (polySpace 0).zero_mem
    · have hz : (fun x : EuclidSpacetime4 =>
          fderiv ℝ (0 : EuclidSpacetime4 → ℝ) x (EuclideanSpace.single μ 1)) = 0 := by
        ext x; simp
      rw [hz]; exact (polySpace 0).zero_mem
    · intro f g hf0 hg0 hf hg
      have hdf : Differentiable ℝ f :=
        (polySpace_contDiff (D := 0) hf0).differentiable (by decide)
      have hdg : Differentiable ℝ g :=
        (polySpace_contDiff (D := 0) hg0).differentiable (by decide)
      have heq : (fun x => fderiv ℝ (f + g) x (EuclideanSpace.single μ 1)) =
          (fun x => fderiv ℝ f x (EuclideanSpace.single μ 1)) +
            (fun x => fderiv ℝ g x (EuclideanSpace.single μ 1)) := by
        ext x; simp [fderiv_add (hdf x) (hdg x)]
      rw [heq]; exact (polySpace 0).add_mem hf hg
    · intro c f hf0 hf
      have hdf : Differentiable ℝ f :=
        (polySpace_contDiff (D := 0) hf0).differentiable (by decide)
      have heq : (fun x => fderiv ℝ (c • f) x (EuclideanSpace.single μ 1)) =
          c • (fun x => fderiv ℝ f x (EuclideanSpace.single μ 1)) := by
        ext x; simp [fderiv_const_smul (hdf x) c]
      rw [heq]; exact (polySpace 0).smul_mem c hf
  | D + 1, p, hp => by
    unfold polySpace at hp
    have hleft : ∀ f ∈ polySpace D,
        (fun x => fderiv ℝ f x (EuclideanSpace.single μ 1)) ∈ polySpace (D + 1) :=
      fun f hf => polySpace_le_succ D (polySpace_pderiv_mem μ hf)
    have hright : ∀ f ∈ (⨆ ν : Fin 4, (polySpace D).map (mulCoordLM ν)),
        (fun x => fderiv ℝ f x (EuclideanSpace.single μ 1)) ∈ polySpace (D + 1) := by
      intro f hf
      let S : Submodule ℝ (EuclidSpacetime4 → ℝ) :=
        { carrier := { g | g ∈ polySpace (D + 1) ∧
            (fun x => fderiv ℝ g x (EuclideanSpace.single μ 1)) ∈ polySpace (D + 1) }
          zero_mem' := ⟨(polySpace (D + 1)).zero_mem, by
            have hz : (fun x : EuclidSpacetime4 =>
                fderiv ℝ (0 : EuclidSpacetime4 → ℝ) x (EuclideanSpace.single μ 1)) = 0 := by
              ext x; simp
            rw [hz]; exact (polySpace (D + 1)).zero_mem⟩
          add_mem' := fun {g h} hg hh => by
            refine ⟨(polySpace (D + 1)).add_mem hg.1 hh.1, ?_⟩
            have hdg := (polySpace_contDiff hg.1).differentiable (by decide)
            have hdh := (polySpace_contDiff hh.1).differentiable (by decide)
            have heq : (fun x => fderiv ℝ (g + h) x (EuclideanSpace.single μ 1)) =
                (fun x => fderiv ℝ g x (EuclideanSpace.single μ 1)) +
                  (fun x => fderiv ℝ h x (EuclideanSpace.single μ 1)) := by
              ext x; simp [fderiv_add (hdg x) (hdh x)]
            rw [heq]; exact (polySpace (D + 1)).add_mem hg.2 hh.2
          smul_mem' := fun c {g} hg => by
            refine ⟨(polySpace (D + 1)).smul_mem c hg.1, ?_⟩
            have hdg := (polySpace_contDiff hg.1).differentiable (by decide)
            have heq : (fun x => fderiv ℝ (c • g) x (EuclideanSpace.single μ 1)) =
                c • (fun x => fderiv ℝ g x (EuclideanSpace.single μ 1)) := by
              ext x; simp [fderiv_const_smul (hdg x) c]
            rw [heq]; exact (polySpace (D + 1)).smul_mem c hg.2 }
      have hiSup_le : (⨆ ν : Fin 4, (polySpace D).map (mulCoordLM ν)) ≤ S := by
        refine iSup_le fun ν => ?_
        rintro _ ⟨q, hq, rfl⟩
        refine ⟨mulCoord_mem_polySpace_succ ν hq, ?_⟩
        have hdq := (polySpace_contDiff hq).differentiable (by decide)
        have hdproj : Differentiable ℝ (EuclideanSpace.proj (𝕜 := ℝ) ν) :=
          (EuclideanSpace.proj (𝕜 := ℝ) ν).differentiable
        have heq : (fun x => fderiv ℝ (mulCoordLM ν q) x (EuclideanSpace.single μ 1)) =
            ((EuclideanSpace.single μ (1 : ℝ) ν) • q) +
              (fun x => x ν * fderiv ℝ q x (EuclideanSpace.single μ 1)) := by
          ext x
          change fderiv ℝ (fun y : EuclidSpacetime4 =>
            (EuclideanSpace.proj (𝕜 := ℝ) ν y) * q y) x (EuclideanSpace.single μ 1) = _
          have hfp : fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) ν) x =
              EuclideanSpace.proj (𝕜 := ℝ) ν :=
            ContinuousLinearMap.fderiv _
          rw [fderiv_fun_mul (hdproj x) (hdq x), hfp]
          simp only [add_apply, smul_apply,
            EuclideanSpace.coe_proj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [heq]
        exact (polySpace (D + 1)).add_mem
          ((polySpace (D + 1)).smul_mem _ (polySpace_le_succ D hq))
          (mulCoord_mem_polySpace_succ ν (polySpace_pderiv_mem μ hq))
      exact (hiSup_le hf).2
    rcases Submodule.mem_sup.mp hp with ⟨u, hu, v, hv, rfl⟩
    have hdu := (polySpace_contDiff (polySpace_le_succ D hu)).differentiable (by decide)
    have hdv_mem : v ∈ polySpace (D + 1) := Submodule.mem_sup_right hv
    have hdv := (polySpace_contDiff hdv_mem).differentiable (by decide)
    have heq : (fun x => fderiv ℝ (u + v) x (EuclideanSpace.single μ 1)) =
        (fun x => fderiv ℝ u x (EuclideanSpace.single μ 1)) +
          (fun x => fderiv ℝ v x (EuclideanSpace.single μ 1)) := by
      ext x; simp [fderiv_add (hdu x) (hdv x)]
    rw [heq]
    exact (polySpace (D + 1)).add_mem (hleft u hu) (hright v hv)

/-- Restricting any `q ∈ polySpace D` to a ray `t ↦ t • v` gives a univariate `Polynomial ℝ`. -/
theorem polySpace_ray_polynomial (v : EuclidSpacetime4) :
    ∀ {D : ℕ} {q : EuclidSpacetime4 → ℝ}, q ∈ polySpace D →
      ∃ P : Polynomial ℝ, ∀ t : ℝ, q (t • v) = P.eval t
  | 0, q, hq => by
    unfold polySpace at hq
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ rfl; exact ⟨1, fun _ => by simp⟩
    · exact ⟨0, fun _ => by simp⟩
    · rintro f g _ _ ⟨Pf, hPf⟩ ⟨Pg, hPg⟩
      exact ⟨Pf + Pg, fun t => by rw [Pi.add_apply, hPf t, hPg t, Polynomial.eval_add]⟩
    · rintro c f _ ⟨Pf, hPf⟩
      exact ⟨Polynomial.C c * Pf, fun t => by
        rw [Pi.smul_apply, smul_eq_mul, hPf t, Polynomial.eval_mul, Polynomial.eval_C]⟩
  | D + 1, q, hq => by
    unfold polySpace at hq
    rcases Submodule.mem_sup.mp hq with ⟨u, hu, w, hw, rfl⟩
    obtain ⟨Pu, hPu⟩ := polySpace_ray_polynomial v hu
    have hw_poly : ∃ Pw : Polynomial ℝ, ∀ t : ℝ, w (t • v) = Pw.eval t := by
      refine Submodule.iSup_induction (fun μ => (polySpace D).map (mulCoordLM μ))
        (motive := fun g => ∃ P : Polynomial ℝ, ∀ t : ℝ, g (t • v) = P.eval t) hw ?_
        ⟨0, fun _ => by simp⟩
        (fun f g ⟨Pf, hPf⟩ ⟨Pg, hPg⟩ => ⟨Pf + Pg, fun t => by
          rw [Pi.add_apply, hPf t, hPg t, Polynomial.eval_add]⟩)
      rintro μ _ ⟨r, hr, rfl⟩
      obtain ⟨Pr, hPr⟩ := polySpace_ray_polynomial v hr
      refine ⟨Polynomial.C (v μ) * Polynomial.X * Pr, fun t => ?_⟩
      change (t • v) μ * r (t • v) = _
      rw [PiLp.smul_apply, smul_eq_mul, hPr t, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      ring
    obtain ⟨Pw, hPw⟩ := hw_poly
    exact ⟨Pu + Pw, fun t => by rw [Pi.add_apply, hPu t, hPw t, Polynomial.eval_add]⟩

/-- A univariate polynomial `P : Polynomial ℝ` tending to `0` at `+∞` must be `0`. -/
theorem polynomial_eq_zero_of_tendsto_zero {P : Polynomial ℝ}
    (h0 : Filter.Tendsto (fun t : ℝ => P.eval t) Filter.atTop (nhds 0)) :
    P = 0 := by
  set d := P.natDegree
  have hdiv0 : Filter.Tendsto (fun t : ℝ => P.eval t / t ^ d) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ h0.norm
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have hpow : (1 : ℝ) ≤ t ^ d := one_le_pow₀ ht
    have hpos : (0 : ℝ) < t ^ d := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos, Real.norm_eq_abs]
    exact div_le_self (abs_nonneg _) hpow
  have hdiv_lead : Filter.Tendsto (fun t : ℝ => P.eval t / t ^ d)
      Filter.atTop (nhds (P.coeff d)) := by
    have hev : (fun t : ℝ => P.eval t / t ^ d) =ᶠ[Filter.atTop]
        fun t : ℝ => P.coeff d +
          ∑ i ∈ Finset.range d, P.coeff i * (t⁻¹) ^ (d - i) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
      have ht_ne : t ≠ 0 := ne_of_gt ht
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm, add_div,
        mul_div_cancel_right₀ _ (pow_ne_zero d ht_ne), Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hid : i ≤ d := Nat.le_of_lt (Finset.mem_range.mp hi)
      rw [mul_div_assoc]
      congr 1
      have hsplit : t ^ d = t ^ i * t ^ (d - i) := by rw [← pow_add, Nat.add_sub_cancel' hid]
      rw [hsplit, inv_pow]
      field_simp [pow_ne_zero i ht_ne, pow_ne_zero (d - i) ht_ne]
    rw [Filter.tendsto_congr' hev]
    have hsum0 : Filter.Tendsto
        (fun t : ℝ => ∑ i ∈ Finset.range d, P.coeff i * (t⁻¹) ^ (d - i))
        Filter.atTop (nhds 0) := by
      refine tendsto_finset_sum_nhds_zero (Finset.range d) _ fun i hi => ?_
      have hpos_exp : d - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
      have hinv0 : Filter.Tendsto (fun t : ℝ => (t⁻¹) ^ (d - i)) Filter.atTop (nhds (0 : ℝ)) := by
        simpa [zero_pow hpos_exp] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (d - i))
      simpa using hinv0.const_mul (P.coeff i)
    simpa using hsum0.const_add (P.coeff d)
  have hlead0 : P.leadingCoeff = 0 := tendsto_nhds_unique hdiv_lead hdiv0
  exact Polynomial.leadingCoeff_eq_zero.mp hlead0

/-- Exponential decay dominates every polynomial power: `(1 + ‖x‖²)^D * exp(-c ‖x‖²) ≤ M * exp(-(c/2) ‖x‖²)`. -/
theorem poly_pow_mul_exp_le (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : EuclidSpacetime4,
      (1 + ‖x‖ ^ 2) ^ D * Real.exp (-c * ‖x‖ ^ 2) ≤ M * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
  set δ : ℝ := c / (2 * ((D : ℝ) + 1))
  have hδ : 0 < δ := div_pos hc (by positivity)
  set K₀ : ℝ := max 1 (1 / δ)
  have hK₀ : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨K₀ ^ D, pow_pos hK₀ D, fun x => ?_⟩
  have h1 : 1 + ‖x‖ ^ 2 ≤ K₀ * (1 + δ * ‖x‖ ^ 2) := by
    have hK1 : 1 ≤ K₀ := le_max_left _ _
    have hKδ : 1 ≤ K₀ * δ := by
      have hle : 1 / δ ≤ K₀ := le_max_right _ _
      exact (div_le_iff₀ hδ).mp hle
    nlinarith [sq_nonneg ‖x‖]
  have h2 : 1 + δ * ‖x‖ ^ 2 ≤ Real.exp (δ * ‖x‖ ^ 2) := by
    linarith [Real.add_one_le_exp (δ * ‖x‖ ^ 2)]
  have h3 : (1 + ‖x‖ ^ 2) ^ D ≤ K₀ ^ D * Real.exp ((D : ℝ) * δ * ‖x‖ ^ 2) := by
    calc (1 + ‖x‖ ^ 2) ^ D
        ≤ (K₀ * Real.exp (δ * ‖x‖ ^ 2)) ^ D :=
          pow_le_pow_left₀ (by positivity)
            (le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hK₀))) D
      _ = K₀ ^ D * (Real.exp (δ * ‖x‖ ^ 2)) ^ D := mul_pow _ _ _
      _ = K₀ ^ D * Real.exp ((D : ℝ) * (δ * ‖x‖ ^ 2)) := by rw [← Real.exp_nat_mul]
      _ = K₀ ^ D * Real.exp ((D : ℝ) * δ * ‖x‖ ^ 2) := by ring_nf
  have hDδ : (D : ℝ) * δ ≤ c / 2 := by
    dsimp only [δ]
    have hle : (D : ℝ) ≤ (D : ℝ) + 1 := by linarith
    have hrew : (D : ℝ) * (c / (2 * ((D : ℝ) + 1))) =
        (c / 2) * ((D : ℝ) / ((D : ℝ) + 1)) := by
      have hne : ((D : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    calc (D : ℝ) * (c / (2 * ((D : ℝ) + 1)))
        = (c / 2) * ((D : ℝ) / ((D : ℝ) + 1)) := hrew
      _ ≤ (c / 2) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr hle) (by positivity)
      _ = c / 2 := mul_one _
  calc (1 + ‖x‖ ^ 2) ^ D * Real.exp (-c * ‖x‖ ^ 2)
      ≤ K₀ ^ D * Real.exp ((D : ℝ) * δ * ‖x‖ ^ 2) * Real.exp (-c * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = K₀ ^ D * Real.exp (((D : ℝ) * δ - c) * ‖x‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ K₀ ^ D * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hK₀.le D)
        nlinarith [sq_nonneg ‖x‖]

/-- **Key Non-Abelian vs. Abelian Gaussian-Rate Disjointness Lemma (`𝒢_D ∩ ℬ_D = {0}`)**:
    If `q ∈ polySpace D₁` and `r ∈ polySpace D₂` satisfy
    `q(x) exp(-c ‖x‖²) + r(x) exp(-2 c ‖x‖²) = 0` for all `x ∈ ℝ⁴` (`c > 0`),
    then `q = 0` and `r = 0` identically! -/
theorem poly_gauss_sum_eq_zero_imp {D₁ D₂ : ℕ} {c : ℝ} (hc : 0 < c)
    {q r : EuclidSpacetime4 → ℝ} (hq : q ∈ polySpace D₁) (hr : r ∈ polySpace D₂)
    (hsum : ∀ x : EuclidSpacetime4,
      q x * Real.exp (-c * ‖x‖ ^ 2) + r x * Real.exp (-2 * c * ‖x‖ ^ 2) = 0) :
    q = 0 ∧ r = 0 := by
  have hrel : ∀ x : EuclidSpacetime4, q x = -r x * Real.exp (-c * ‖x‖ ^ 2) := by
    intro x
    have h := hsum x
    have hexp2 : Real.exp (-2 * c * ‖x‖ ^ 2) =
        Real.exp (-c * ‖x‖ ^ 2) * Real.exp (-c * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp2] at h
    have hfac : (q x + r x * Real.exp (-c * ‖x‖ ^ 2)) * Real.exp (-c * ‖x‖ ^ 2) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h0 | hexp0
    · linarith
    · exact absurd hexp0 (Real.exp_ne_zero _)
  obtain ⟨Cr, hCr, hbr⟩ := polySpace_bound hr
  obtain ⟨M, hM, hexp_dom⟩ := poly_pow_mul_exp_le D₂ hc
  have hq0_nonzero : ∀ v : EuclidSpacetime4, v ≠ 0 → q v = 0 := by
    intro v hv
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    obtain ⟨P, hP⟩ := polySpace_ray_polynomial v hq
    have hqt0 : Filter.Tendsto (fun t : ℝ => q (t • v)) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun t : ℝ => Cr * M * Real.exp (-(c / 2 * ‖v‖ ^ 2) * t ^ 2))
        (fun t => ?_) ?_
      · rw [Real.norm_eq_abs, hrel (t • v), abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
        calc |r (t • v)| * Real.exp (-c * ‖t • v‖ ^ 2)
            ≤ Cr * (1 + ‖t • v‖ ^ 2) ^ D₂ * Real.exp (-c * ‖t • v‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (hbr (t • v)) (Real.exp_pos _).le
          _ ≤ Cr * (M * Real.exp (-(c / 2) * ‖t • v‖ ^ 2)) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (hexp_dom (t • v)) hCr
          _ = Cr * M * Real.exp (-(c / 2 * ‖v‖ ^ 2) * t ^ 2) := by
              rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring_nf
      · have hquad_top : Filter.Tendsto (fun t : ℝ => (c / 2 * ‖v‖ ^ 2) * t ^ 2)
            Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity)
            (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
        have hexp0 : Filter.Tendsto
            (fun t : ℝ => Real.exp (-(c / 2 * ‖v‖ ^ 2) * t ^ 2))
            Filter.atTop (nhds 0) := by
          have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hquad_top
          refine h1.congr fun t => ?_
          dsimp only [Function.comp_apply]
          congr 1
          ring
        simpa using hexp0.const_mul (Cr * M)
    have hP0 : P = 0 := polynomial_eq_zero_of_tendsto_zero (by simpa [hP] using hqt0)
    have h1 := hP 1
    simpa [hP0] using h1
  have hq_zero : q = 0 := by
    ext x
    by_cases hx : x = 0
    · subst hx
      let e₀ : EuclidSpacetime4 := EuclideanSpace.single 0 1
      have he₀ : e₀ ≠ 0 := by
        intro h0
        have hval : e₀ 0 = (0 : EuclidSpacetime4) 0 := congrArg (fun u : EuclidSpacetime4 => u 0) h0
        simp [e₀] at hval
      have hcont : Continuous (fun t : ℝ => q (t • e₀)) :=
        (polySpace_contDiff hq).continuous.comp (continuous_id.smul continuous_const)
      have ht0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
      have hlim1 : Filter.Tendsto (fun n : ℕ => q (((n : ℝ) + 1)⁻¹ • e₀))
          Filter.atTop (nhds (q 0)) := by
        have hcomp := (hcont.tendsto 0).comp ht0
        rw [zero_smul] at hcomp
        exact hcomp
      have hconst0 : ∀ n : ℕ, q (((n : ℝ) + 1)⁻¹ • e₀) = 0 := fun n =>
        hq0_nonzero _ (smul_ne_zero (inv_ne_zero (by positivity)) he₀)
      have hlim0 : Filter.Tendsto (fun n : ℕ => q (((n : ℝ) + 1)⁻¹ • e₀))
          Filter.atTop (nhds 0) := by
        simp_rw [hconst0]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hlim1 hlim0
    · exact hq0_nonzero x hx
  refine ⟨hq_zero, ?_⟩
  ext x
  have h := hsum x
  rw [hq_zero] at h
  simp only [Pi.zero_apply, zero_mul, zero_add] at h
  rcases mul_eq_zero.mp h with hr0 | hexp0
  · exact hr0
  · exact absurd hexp0 (Real.exp_ne_zero _)

-- =====================================================================
-- 3.  Continuum Gaussian Calculus, Integration by Parts & `V_K^⊥` Slice
-- =====================================================================

/-- Isotropic Gaussian envelope `exp(-c ‖x‖²)` on `ℝ⁴`. -/
noncomputable def gaussExp (c : ℝ) (x : EuclidSpacetime4) : ℝ :=
  Real.exp (-c * ‖x‖ ^ 2)

/-- Standard unit-scale Gaussian half-weight `exp(-‖x‖² / 2)` on `ℝ⁴`. -/
noncomputable abbrev gaussHalf (x : EuclidSpacetime4) : ℝ :=
  gaussExp (1 / 2) x

theorem gaussHalf_mul_self (x : EuclidSpacetime4) :
    gaussHalf x * gaussHalf x = gaussExp 1 x := by
  unfold gaussHalf gaussExp
  rw [← Real.exp_add]
  congr 1
  ring

theorem gaussExp_norm_preserved (c : ℝ) (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (x : EuclidSpacetime4) :
    gaussExp c (R x) = gaussExp c x := by
  unfold gaussExp
  rw [R.norm_map]

theorem hasFDerivAt_norm_sq4 (x : EuclidSpacetime4) :
    HasFDerivAt (fun y : EuclidSpacetime4 => ‖y‖ ^ 2)
      (∑ ν : Fin 4, (2 * x ν) • EuclideanSpace.proj (𝕜 := ℝ) ν) x := by
  have heq : (fun y : EuclidSpacetime4 => ‖y‖ ^ 2) =
      fun y : EuclidSpacetime4 => ∑ ν : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) ν y) ^ 2 := by
    ext y
    simpa [EuclideanSpace.coe_proj] using EuclideanSpace.real_norm_sq_eq y
  rw [heq]
  have hsum : HasFDerivAt
      (fun y : EuclidSpacetime4 => ∑ ν : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) ν y) ^ 2)
      (∑ ν : Fin 4, (2 • (EuclideanSpace.proj (𝕜 := ℝ) ν x) ^ (2 - 1)) •
        EuclideanSpace.proj (𝕜 := ℝ) ν) x :=
    HasFDerivAt.fun_sum fun ν _ => ((EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt).pow 2
  convert hsum using 1
  ext v
  simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, two_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun _ _ => by ring

theorem hasFDerivAt_gaussExp (c : ℝ) (x : EuclidSpacetime4) :
    HasFDerivAt (gaussExp c)
      ((-2 * c * gaussExp c x) • ∑ ν : Fin 4, (x ν) • EuclideanSpace.proj (𝕜 := ℝ) ν) x := by
  unfold gaussExp
  have hquad : HasFDerivAt (fun y : EuclidSpacetime4 => -c * ‖y‖ ^ 2)
      ((-c) • ∑ ν : Fin 4, (2 * x ν) • EuclideanSpace.proj (𝕜 := ℝ) ν) x :=
    (hasFDerivAt_norm_sq4 x).const_mul (-c)
  have hexp : HasFDerivAt (Real.exp ∘ fun y : EuclidSpacetime4 => -c * ‖y‖ ^ 2)
      (Real.exp (-c * ‖x‖ ^ 2) •
        ((-c) • ∑ ν : Fin 4, (2 * x ν) • EuclideanSpace.proj (𝕜 := ℝ) ν)) x :=
    (Real.hasDerivAt_exp (-c * ‖x‖ ^ 2)).comp_hasFDerivAt x hquad
  change HasFDerivAt (Real.exp ∘ fun y : EuclidSpacetime4 => -c * ‖y‖ ^ 2) _ x
  convert hexp using 1
  ext v
  simp only [smul_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

theorem gaussExp_contDiff (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (gaussExp c) := by
  have heq : gaussExp c = fun y : EuclidSpacetime4 =>
      Real.exp (-c * ∑ ν : Fin 4, (EuclideanSpace.proj (𝕜 := ℝ) ν y) ^ 2) := by
    ext y
    unfold gaussExp
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  refine Real.contDiff_exp.comp (contDiff_const.mul ?_)
  exact ContDiff.sum fun ν _ => ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff).pow 2

theorem fderiv_gaussExp_single (c : ℝ) (μ : Fin 4) (x : EuclidSpacetime4) :
    fderiv ℝ (gaussExp c) x (EuclideanSpace.single μ 1) =
      (-2 * c * x μ) * gaussExp c x := by
  rw [(hasFDerivAt_gaussExp c x).fderiv]
  simp only [smul_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  have hsum_single : (∑ ν : Fin 4, x ν * (EuclideanSpace.single μ (1 : ℝ)) ν) = x μ := by
    rw [Fin.sum_univ_four]
    fin_cases μ <;> simp
  rw [hsum_single]
  ring

theorem fderiv_poly_mul_gaussExp {D : ℕ} {p : EuclidSpacetime4 → ℝ} (hp : p ∈ polySpace D)
    (c : ℝ) (μ : Fin 4) (x : EuclidSpacetime4) :
    fderiv ℝ (fun y => p y * gaussExp c y) x (EuclideanSpace.single μ 1) =
      (fderiv ℝ p x (EuclideanSpace.single μ 1) - 2 * c * x μ * p x) * gaussExp c x := by
  have hdp : DifferentiableAt ℝ p x :=
    ((polySpace_contDiff hp).differentiable (by decide)) x
  have hdg : DifferentiableAt ℝ (gaussExp c) x :=
    (hasFDerivAt_gaussExp c x).differentiableAt
  rw [fderiv_fun_mul hdp hdg]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_gaussExp_single]
  ring

/-- Every `p(x) * exp(-c ‖x‖²)` (`p ∈ polySpace D`, `c > 0`) is Lebesgue integrable on `ℝ⁴`. -/
theorem integrable_poly_mul_gaussExp {D : ℕ} {p : EuclidSpacetime4 → ℝ} (hp : p ∈ polySpace D)
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclidSpacetime4 => p x * gaussExp c x) := by
  obtain ⟨Cp, hCp, hbp⟩ := polySpace_bound hp
  obtain ⟨M, hM, hexp⟩ := poly_pow_mul_exp_le D hc
  have hdom : Integrable (fun x : EuclidSpacetime4 =>
      (Cp * M) * Real.exp (-(c / 2) * ‖x‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm_space (V := EuclidSpacetime4) (half_pos hc)).const_mul (Cp * M)
  have hcont : Continuous (fun x : EuclidSpacetime4 => p x * gaussExp c x) :=
    (polySpace_contDiff hp).continuous.mul (gaussExp_contDiff c).continuous
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  unfold gaussExp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |p x| * Real.exp (-c * ‖x‖ ^ 2)
      ≤ Cp * (1 + ‖x‖ ^ 2) ^ D * Real.exp (-c * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hbp x) (Real.exp_pos _).le
    _ ≤ Cp * (M * Real.exp (-(c / 2) * ‖x‖ ^ 2)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hexp x) hCp
    _ = (Cp * M) * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by ring

/-- **Divergence Theorem on Infinite Flat `ℝ⁴` for Rapidly Decaying Modes**:
    `∫_{ℝ⁴} ∂_μ (p(x) exp(-c ‖x‖²)) d⁴x = 0` (`c > 0`), proved directly from translation
    invariance of Lebesgue measure + differentiation under the integral sign. -/
theorem integral_pderiv_polyGauss_eq_zero {D : ℕ} {p : EuclidSpacetime4 → ℝ}
    (hp : p ∈ polySpace D) {c : ℝ} (hc : 0 < c) (μ : Fin 4) :
    (∫ x : EuclidSpacetime4,
      fderiv ℝ (fun y => p y * gaussExp c y) x (EuclideanSpace.single μ 1)) = 0 := by
  let h : EuclidSpacetime4 → ℝ := fun y => p y * gaussExp c y
  let eμ : EuclidSpacetime4 := EuclideanSpace.single μ 1
  have heμ_norm : ‖eμ‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).norm_eq_one μ
  let q : EuclidSpacetime4 → ℝ :=
    fun y => fderiv ℝ p y eμ - 2 * c * y μ * p y
  have hq_mem : q ∈ polySpace (D + 1) := by
    have h1 : (fun y => fderiv ℝ p y eμ) ∈ polySpace (D + 1) :=
      polySpace_le_succ D (polySpace_pderiv_mem μ hp)
    have h2 : (fun y => (-2 * c) * (y μ * p y)) ∈ polySpace (D + 1) :=
      (polySpace (D + 1)).smul_mem (-2 * c) (mulCoord_mem_polySpace_succ μ hp)
    convert (polySpace (D + 1)).add_mem h1 h2 using 1
    ext y; dsimp [q]; ring
  obtain ⟨Cq, hCq, hbq⟩ := polySpace_bound hq_mem
  obtain ⟨Mq, hMq, hexpq⟩ := poly_pow_mul_exp_le (D + 1) (half_pos hc)
  -- Uniform global bound `|q y * exp(-(c/2) ‖y‖²)| ≤ Cq * Mq`
  have hq_half_bdd : ∀ y : EuclidSpacetime4,
      |q y| * Real.exp (-(c / 2) * ‖y‖ ^ 2) ≤ Cq * Mq := by
    intro y
    have hexp_le1 : Real.exp (-(c / 2 / 2) * ‖y‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
    calc |q y| * Real.exp (-(c / 2) * ‖y‖ ^ 2)
        ≤ Cq * (1 + ‖y‖ ^ 2) ^ (D + 1) * Real.exp (-(c / 2) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (hbq y) (Real.exp_pos _).le
      _ ≤ Cq * (Mq * Real.exp (-(c / 2 / 2) * ‖y‖ ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hexpq y) hCq
      _ ≤ Cq * (Mq * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le1 hMq.le) hCq
      _ = Cq * Mq := by ring
  let bound : EuclidSpacetime4 → ℝ := fun x =>
    (Cq * Mq * Real.exp (c / 2)) * Real.exp (-(c / 4) * ‖x‖ ^ 2)
  have hbound_int : Integrable bound :=
    (integrable_rexp_neg_mul_sq_norm_space (V := EuclidSpacetime4) (by linarith)).const_mul _
  let F : ℝ → EuclidSpacetime4 → ℝ := fun s x => h (x + s • eμ)
  let F' : ℝ → EuclidSpacetime4 → ℝ := fun s x => fderiv ℝ h (x + s • eμ) eμ
  have hF_meas : ∀ᶠ s in nhds (0 : ℝ), AEStronglyMeasurable (F s) volume := by
    refine Filter.Eventually.of_forall fun s => ?_
    have hcont : Continuous (F s) :=
      ((polySpace_contDiff hp).continuous.mul (gaussExp_contDiff c).continuous).comp
        (continuous_id.add continuous_const)
    exact hcont.aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    simpa [F, h] using integrable_poly_mul_gaussExp hp hc
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    have heq : F' 0 = fun x => q x * gaussExp c x := by
      ext x
      dsimp only [F', h, q, eμ]
      rw [zero_smul, add_zero]
      exact fderiv_poly_mul_gaussExp hp c μ x
    rw [heq]
    exact ((polySpace_contDiff hq_mem).continuous.mul
      (gaussExp_contDiff c).continuous).aestronglyMeasurable
  have hdom_loc : ∀ᵐ x : EuclidSpacetime4 ∂volume,
      ∀ s ∈ Metric.ball (0 : ℝ) 1, ‖F' s x‖ ≤ bound x := by
    refine ae_of_all _ fun x s hs => ?_
    have hs_lt1 : |s| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have htri : ‖x‖ ≤ ‖x + s • eμ‖ + 1 := by
      calc ‖x‖ = ‖(x + s • eμ) - s • eμ‖ := by simp
        _ ≤ ‖x + s • eμ‖ + ‖s • eμ‖ := norm_sub_le _ _
        _ = ‖x + s • eμ‖ + |s| := by rw [norm_smul, Real.norm_eq_abs, heμ_norm, mul_one]
        _ ≤ ‖x + s • eμ‖ + 1 := by linarith
    have hsq_tri : ‖x‖ ^ 2 ≤ (‖x + s • eμ‖ + 1) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg x) htri 2
    have hnorm_low : ‖x‖ ^ 2 / 2 - 1 ≤ ‖x + s • eμ‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x + s • eμ‖ - 1)]
    have hexp_shift : Real.exp (-(c / 2) * ‖x + s • eμ‖ ^ 2) ≤
        Real.exp (c / 2) * Real.exp (-(c / 4) * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hF'_eq : F' s x = q (x + s • eμ) * gaussExp c (x + s • eμ) :=
      fderiv_poly_mul_gaussExp hp c μ (x + s • eμ)
    rw [hF'_eq, Real.norm_eq_abs, abs_mul]
    unfold gaussExp
    rw [abs_of_pos (Real.exp_pos _)]
    have hsplit : Real.exp (-c * ‖x + s • eμ‖ ^ 2) =
        Real.exp (-(c / 2) * ‖x + s • eμ‖ ^ 2) *
          Real.exp (-(c / 2) * ‖x + s • eμ‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    calc |q (x + s • eμ)| * Real.exp (-(c / 2) * ‖x + s • eμ‖ ^ 2) *
          Real.exp (-(c / 2) * ‖x + s • eμ‖ ^ 2)
        ≤ (Cq * Mq) * (Real.exp (c / 2) * Real.exp (-(c / 4) * ‖x‖ ^ 2)) :=
          mul_le_mul (hq_half_bdd (x + s • eμ)) hexp_shift
            (Real.exp_pos _).le (mul_nonneg hCq hMq.le)
      _ = bound x := by dsimp [bound]; ring
  have hderiv_pt : ∀ᵐ x : EuclidSpacetime4 ∂volume,
      ∀ s ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun t => F t x) (F' s x) s := by
    refine ae_of_all _ fun x s _ => ?_
    have hdiff_h : DifferentiableAt ℝ h (x + s • eμ) :=
      (((polySpace_contDiff hp).mul (gaussExp_contDiff c)).differentiable (by decide))
        (x + s • eμ)
    have hline : HasDerivAt (fun t : ℝ => x + t • eμ) eμ s := by
      simpa using ((hasDerivAt_id s).smul_const eμ).const_add x
    exact hdiff_h.hasFDerivAt.comp_hasDerivAt s hline
  have hderiv_int : HasDerivAt (fun s => ∫ x : EuclidSpacetime4, F s x)
      (∫ x : EuclidSpacetime4, F' 0 x) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds 0 zero_lt_one) hF_meas hF0_int hF'_meas
      hdom_loc hbound_int hderiv_pt).2
  have htrans_const : (fun s : ℝ => ∫ x : EuclidSpacetime4, F s x) =
      fun _ => ∫ x : EuclidSpacetime4, h x := by
    ext s
    exact integral_add_right_eq_self h (s • eμ)
  have hderiv_zero : HasDerivAt (fun s => ∫ x : EuclidSpacetime4, F s x) 0 0 := by
    rw [htrans_const]
    exact hasDerivAt_const 0 _
  have heq0 : (∫ x : EuclidSpacetime4, F' 0 x) = 0 := hderiv_int.unique hderiv_zero
  simpa [F', h, eμ] using heq0

/-- **Integration by Parts on `ℝ⁴`** for polynomial × `gaussHalf` modes (`f, g`):
    `∫ (∂_μ f) g = - ∫ f (∂_μ g)`. -/
theorem integral_pderiv_mul_polyGauss {D₁ D₂ : ℕ}
    {p₁ p₂ : EuclidSpacetime4 → ℝ} (hp₁ : p₁ ∈ polySpace D₁) (hp₂ : p₂ ∈ polySpace D₂)
    (μ : Fin 4) :
    (∫ x : EuclidSpacetime4,
      fderiv ℝ (fun y => p₁ y * gaussHalf y) x (EuclideanSpace.single μ 1) *
        (p₂ x * gaussHalf x)) =
    -(∫ x : EuclidSpacetime4,
      (p₁ x * gaussHalf x) *
        fderiv ℝ (fun y => p₂ y * gaussHalf y) x (EuclideanSpace.single μ 1)) := by
  let f : EuclidSpacetime4 → ℝ := fun y => p₁ y * gaussHalf y
  let g : EuclidSpacetime4 → ℝ := fun y => p₂ y * gaussHalf y
  let eμ := EuclideanSpace.single μ (1 : ℝ)
  have hprod_eq : (fun y : EuclidSpacetime4 => f y * g y) =
      fun y => (p₁ y * p₂ y) * gaussExp 1 y := by
    ext y; dsimp [f, g]; rw [← gaussHalf_mul_self]; ring
  have htot0 : (∫ x : EuclidSpacetime4, fderiv ℝ (fun y => f y * g y) x eμ) = 0 := by
    rw [hprod_eq]
    exact integral_pderiv_polyGauss_eq_zero (polySpace_mul_mem hp₁ hp₂) one_pos μ
  have hleib : (fun x : EuclidSpacetime4 => fderiv ℝ (fun y => f y * g y) x eμ) =
      fun x => fderiv ℝ f x eμ * g x + f x * fderiv ℝ g x eμ := by
    ext x
    have hdf : DifferentiableAt ℝ f x :=
      (((polySpace_contDiff hp₁).mul (gaussExp_contDiff (1 / 2))).differentiable (by decide)) x
    have hdg : DifferentiableAt ℝ g x :=
      (((polySpace_contDiff hp₂).mul (gaussExp_contDiff (1 / 2))).differentiable (by decide)) x
    rw [fderiv_fun_mul hdf hdg]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  let q₁ : EuclidSpacetime4 → ℝ := fun x => fderiv ℝ p₁ x eμ - x μ * p₁ x
  let q₂ : EuclidSpacetime4 → ℝ := fun x => fderiv ℝ p₂ x eμ - x μ * p₂ x
  have hq₁ : q₁ ∈ polySpace (D₁ + 1) := by
    have h1 := polySpace_le_succ D₁ (polySpace_pderiv_mem μ hp₁)
    have h2 := (polySpace (D₁ + 1)).neg_mem (mulCoord_mem_polySpace_succ μ hp₁)
    have heq : q₁ = (fun x => fderiv ℝ p₁ x eμ) + -(fun x => x μ * p₁ x) := by
      ext x; dsimp [q₁]; ring
    rw [heq]
    exact (polySpace (D₁ + 1)).add_mem h1 h2
  have hq₂ : q₂ ∈ polySpace (D₂ + 1) := by
    have h1 := polySpace_le_succ D₂ (polySpace_pderiv_mem μ hp₂)
    have h2 := (polySpace (D₂ + 1)).neg_mem (mulCoord_mem_polySpace_succ μ hp₂)
    have heq : q₂ = (fun x => fderiv ℝ p₂ x eμ) + -(fun x => x μ * p₂ x) := by
      ext x; dsimp [q₂]; ring
    rw [heq]
    exact (polySpace (D₂ + 1)).add_mem h1 h2
  have hint1 : Integrable (fun x : EuclidSpacetime4 => fderiv ℝ f x eμ * g x) := by
    have heq : (fun x : EuclidSpacetime4 => fderiv ℝ f x eμ * g x) =
        fun x => (q₁ x * p₂ x) * gaussExp 1 x := by
      ext x
      dsimp [f, g, q₁]
      have hf' := fderiv_poly_mul_gaussExp hp₁ (1 / 2) μ x
      rw [hf', ← gaussHalf_mul_self x]
      ring
    rw [heq]
    exact integrable_poly_mul_gaussExp (polySpace_mul_mem hq₁ hp₂) one_pos
  have hint2 : Integrable (fun x : EuclidSpacetime4 => f x * fderiv ℝ g x eμ) := by
    have heq : (fun x : EuclidSpacetime4 => f x * fderiv ℝ g x eμ) =
        fun x => (p₁ x * q₂ x) * gaussExp 1 x := by
      ext x
      dsimp [f, g, q₂]
      have hg' := fderiv_poly_mul_gaussExp hp₂ (1 / 2) μ x
      rw [hg', ← gaussHalf_mul_self x]
      ring
    rw [heq]
    exact integrable_poly_mul_gaussExp (polySpace_mul_mem hp₁ hq₂) one_pos
  rw [hleib, integral_add hint1 hint2] at htot0
  linarith

/-- Mixed partial derivatives commute on `polySpace D` (`∂_μ ∂_ν p = ∂_ν ∂_μ p`). -/
theorem polySpace_pderiv_comm (μ ν : Fin 4) :
    ∀ {D : ℕ} {p : EuclidSpacetime4 → ℝ}, p ∈ polySpace D →
      ∀ x : EuclidSpacetime4,
        fderiv ℝ (fun y => fderiv ℝ p y (EuclideanSpace.single ν 1)) x
          (EuclideanSpace.single μ 1) =
        fderiv ℝ (fun y => fderiv ℝ p y (EuclideanSpace.single μ 1)) x
          (EuclideanSpace.single ν 1)
  | 0, p, hp => by
    unfold polySpace at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ rfl x; simp
    · intro x; simp
    · intro f g hf0 hg0 ihf ihg x
      have hdf := (polySpace_contDiff (D := 0) hf0).differentiable (by decide)
      have hdg := (polySpace_contDiff (D := 0) hg0).differentiable (by decide)
      have hdf_ν := (polySpace_contDiff (polySpace_pderiv_mem ν (D := 0) hf0)).differentiable (by decide)
      have hdg_ν := (polySpace_contDiff (polySpace_pderiv_mem ν (D := 0) hg0)).differentiable (by decide)
      have hdf_μ := (polySpace_contDiff (polySpace_pderiv_mem μ (D := 0) hf0)).differentiable (by decide)
      have hdg_μ := (polySpace_contDiff (polySpace_pderiv_mem μ (D := 0) hg0)).differentiable (by decide)
      have h1 : (fun y => fderiv ℝ (f + g) y (EuclideanSpace.single ν 1)) =
          (fun y => fderiv ℝ f y (EuclideanSpace.single ν 1)) +
            (fun y => fderiv ℝ g y (EuclideanSpace.single ν 1)) := by
        ext y; simp [fderiv_add (hdf y) (hdg y)]
      have h2 : (fun y => fderiv ℝ (f + g) y (EuclideanSpace.single μ 1)) =
          (fun y => fderiv ℝ f y (EuclideanSpace.single μ 1)) +
            (fun y => fderiv ℝ g y (EuclideanSpace.single μ 1)) := by
        ext y; simp [fderiv_add (hdf y) (hdg y)]
      rw [h1, h2, fderiv_add (hdf_ν x) (hdg_ν x), fderiv_add (hdf_μ x) (hdg_μ x)]
      simp [add_apply, ihf x, ihg x]
    · intro c f hf0 ihf x
      have hdf := (polySpace_contDiff (D := 0) hf0).differentiable (by decide)
      have hdf_ν := (polySpace_contDiff (polySpace_pderiv_mem ν (D := 0) hf0)).differentiable (by decide)
      have hdf_μ := (polySpace_contDiff (polySpace_pderiv_mem μ (D := 0) hf0)).differentiable (by decide)
      have h1 : (fun y => fderiv ℝ (c • f) y (EuclideanSpace.single ν 1)) =
          c • (fun y => fderiv ℝ f y (EuclideanSpace.single ν 1)) := by
        ext y; simp [fderiv_const_smul (hdf y) c]
      have h2 : (fun y => fderiv ℝ (c • f) y (EuclideanSpace.single μ 1)) =
          c • (fun y => fderiv ℝ f y (EuclideanSpace.single μ 1)) := by
        ext y; simp [fderiv_const_smul (hdf y) c]
      rw [h1, h2, fderiv_const_smul (hdf_ν x) c, fderiv_const_smul (hdf_μ x) c]
      simp [smul_apply, ihf x]
  | D + 1, p, hp => by
    let S : Submodule ℝ (EuclidSpacetime4 → ℝ) :=
      { carrier := { g | g ∈ polySpace (D + 1) ∧ ∀ x : EuclidSpacetime4,
          fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single ν 1)) x
            (EuclideanSpace.single μ 1) =
          fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single μ 1)) x
            (EuclideanSpace.single ν 1) }
        zero_mem' := ⟨(polySpace (D + 1)).zero_mem, fun _ => by simp⟩
        add_mem' := fun {f g} hf hg => by
          refine ⟨(polySpace (D + 1)).add_mem hf.1 hg.1, fun x => ?_⟩
          have hdf := (polySpace_contDiff hf.1).differentiable (by decide)
          have hdg := (polySpace_contDiff hg.1).differentiable (by decide)
          have hdf_ν := (polySpace_contDiff (polySpace_pderiv_mem ν hf.1)).differentiable (by decide)
          have hdg_ν := (polySpace_contDiff (polySpace_pderiv_mem ν hg.1)).differentiable (by decide)
          have hdf_μ := (polySpace_contDiff (polySpace_pderiv_mem μ hf.1)).differentiable (by decide)
          have hdg_μ := (polySpace_contDiff (polySpace_pderiv_mem μ hg.1)).differentiable (by decide)
          have h1 : (fun y => fderiv ℝ (f + g) y (EuclideanSpace.single ν 1)) =
              (fun y => fderiv ℝ f y (EuclideanSpace.single ν 1)) +
                (fun y => fderiv ℝ g y (EuclideanSpace.single ν 1)) := by
            ext y; simp [fderiv_add (hdf y) (hdg y)]
          have h2 : (fun y => fderiv ℝ (f + g) y (EuclideanSpace.single μ 1)) =
              (fun y => fderiv ℝ f y (EuclideanSpace.single μ 1)) +
                (fun y => fderiv ℝ g y (EuclideanSpace.single μ 1)) := by
            ext y; simp [fderiv_add (hdf y) (hdg y)]
          rw [h1, h2, fderiv_add (hdf_ν x) (hdg_ν x), fderiv_add (hdf_μ x) (hdg_μ x)]
          simp [add_apply, hf.2 x, hg.2 x]
        smul_mem' := fun c {f} hf => by
          refine ⟨(polySpace (D + 1)).smul_mem c hf.1, fun x => ?_⟩
          have hdf := (polySpace_contDiff hf.1).differentiable (by decide)
          have hdf_ν := (polySpace_contDiff (polySpace_pderiv_mem ν hf.1)).differentiable (by decide)
          have hdf_μ := (polySpace_contDiff (polySpace_pderiv_mem μ hf.1)).differentiable (by decide)
          have h1 : (fun y => fderiv ℝ (c • f) y (EuclideanSpace.single ν 1)) =
              c • (fun y => fderiv ℝ f y (EuclideanSpace.single ν 1)) := by
            ext y; simp [fderiv_const_smul (hdf y) c]
          have h2 : (fun y => fderiv ℝ (c • f) y (EuclideanSpace.single μ 1)) =
              c • (fun y => fderiv ℝ f y (EuclideanSpace.single μ 1)) := by
            ext y; simp [fderiv_const_smul (hdf y) c]
          rw [h1, h2, fderiv_const_smul (hdf_ν x) c, fderiv_const_smul (hdf_μ x) c]
          simp [smul_apply, hf.2 x] }
    have hle : polySpace (D + 1) ≤ S := by
      unfold polySpace
      refine sup_le (fun f hf => ⟨polySpace_le_succ D hf, polySpace_pderiv_comm μ ν hf⟩) ?_
      refine iSup_le fun ρ => ?_
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨mulCoord_mem_polySpace_succ ρ hq, fun x => ?_⟩
      have hdq := (polySpace_contDiff hq).differentiable (by decide)
      have hdproj : Differentiable ℝ (EuclideanSpace.proj (𝕜 := ℝ) ρ) :=
        (EuclideanSpace.proj (𝕜 := ℝ) ρ).differentiable
      have hpderiv_prod : ∀ τ : Fin 4,
          (fun y => fderiv ℝ (mulCoordLM ρ q) y (EuclideanSpace.single τ 1)) =
          ((EuclideanSpace.single τ (1 : ℝ) ρ) • q) +
            mulCoordLM ρ (fun y => fderiv ℝ q y (EuclideanSpace.single τ 1)) := by
        intro τ
        ext y
        have hfp : fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) ρ) y =
            EuclideanSpace.proj (𝕜 := ℝ) ρ :=
          ContinuousLinearMap.fderiv _
        change fderiv ℝ (fun z => (EuclideanSpace.proj (𝕜 := ℝ) ρ z) * q z) y
          (EuclideanSpace.single τ 1) = _
        rw [fderiv_fun_mul (hdproj y) (hdq y), hfp]
        simp only [add_apply, smul_apply, EuclideanSpace.coe_proj,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulCoordLM, LinearMap.coe_mk, AddHom.coe_mk]
        ring
      have hdq_ν := (polySpace_contDiff (polySpace_pderiv_mem ν hq)).differentiable (by decide)
      have hdq_μ := (polySpace_contDiff (polySpace_pderiv_mem μ hq)).differentiable (by decide)
      have hsub : ∀ (τ₁ τ₂ : Fin 4)
          (hdτ₁ : Differentiable ℝ (fun y => fderiv ℝ q y (EuclideanSpace.single τ₁ 1))),
          fderiv ℝ (((EuclideanSpace.single τ₁ (1 : ℝ) ρ) • q) +
            mulCoordLM ρ (fun y => fderiv ℝ q y (EuclideanSpace.single τ₁ 1))) x
            (EuclideanSpace.single τ₂ 1) =
          (EuclideanSpace.single τ₁ (1 : ℝ) ρ) * fderiv ℝ q x (EuclideanSpace.single τ₂ 1) +
            (EuclideanSpace.single τ₂ (1 : ℝ) ρ) * fderiv ℝ q x (EuclideanSpace.single τ₁ 1) +
            x ρ * fderiv ℝ (fun y => fderiv ℝ q y (EuclideanSpace.single τ₁ 1)) x
              (EuclideanSpace.single τ₂ 1) := by
        intro τ₁ τ₂ hdτ₁
        have h1 : DifferentiableAt ℝ ((EuclideanSpace.single τ₁ (1 : ℝ) ρ) • q) x :=
          (hdq x).const_smul _
        have h2 : DifferentiableAt ℝ
            (mulCoordLM ρ (fun y => fderiv ℝ q y (EuclideanSpace.single τ₁ 1))) x :=
          (hdproj x).mul (hdτ₁ x)
        rw [fderiv_add h1 h2, fderiv_const_smul (hdq x)]
        have hmul_eq : mulCoordLM ρ (fun y => fderiv ℝ q y (EuclideanSpace.single τ₁ 1)) =
            fun z => (EuclideanSpace.proj (𝕜 := ℝ) ρ z) *
              fderiv ℝ q z (EuclideanSpace.single τ₁ 1) := rfl
        have hfp : fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) ρ) x =
            EuclideanSpace.proj (𝕜 := ℝ) ρ :=
          ContinuousLinearMap.fderiv _
        rw [hmul_eq, fderiv_fun_mul (hdproj x) (hdτ₁ x), hfp]
        simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
        ring
      rw [hpderiv_prod ν, hpderiv_prod μ, hsub ν μ hdq_ν, hsub μ ν hdq_μ,
        polySpace_pderiv_comm μ ν hq x]
      ring
    exact (hle hp).2

/-- Mixed partial derivatives commute on `p(x) * gaussHalf(x)` (`p ∈ polySpace D`). -/
theorem polyGauss_pderiv_comm {D : ℕ} {p : EuclidSpacetime4 → ℝ} (hp : p ∈ polySpace D)
    (μ ν : Fin 4) (x : EuclidSpacetime4) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => p z * gaussHalf z) y (EuclideanSpace.single ν 1)) x
      (EuclideanSpace.single μ 1) =
    fderiv ℝ (fun y => fderiv ℝ (fun z => p z * gaussHalf z) y (EuclideanSpace.single μ 1)) x
      (EuclideanSpace.single ν 1) := by
  have hexp_deriv : ∀ τ : Fin 4,
      (fun y => fderiv ℝ (fun z => p z * gaussHalf z) y (EuclideanSpace.single τ 1)) =
      fun y => (fderiv ℝ p y (EuclideanSpace.single τ 1) - y τ * p y) * gaussHalf y := by
    intro τ; ext y
    have h := fderiv_poly_mul_gaussExp hp (1 / 2) τ y
    convert h using 2
    ring
  have hq_mem : ∀ τ : Fin 4,
      (fun y => fderiv ℝ p y (EuclideanSpace.single τ 1) - y τ * p y) ∈ polySpace (D + 1) := by
    intro τ
    have h1 := polySpace_le_succ D (polySpace_pderiv_mem τ hp)
    have h2 := (polySpace (D + 1)).neg_mem (mulCoord_mem_polySpace_succ τ hp)
    have heq : (fun y => fderiv ℝ p y (EuclideanSpace.single τ 1) - y τ * p y) =
        (fun y => fderiv ℝ p y (EuclideanSpace.single τ 1)) + -(fun y => y τ * p y) := by
      ext y; simp [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    rw [heq]
    exact (polySpace (D + 1)).add_mem h1 h2
  rw [hexp_deriv ν, hexp_deriv μ,
    fderiv_poly_mul_gaussExp (hq_mem ν) (1 / 2) μ x,
    fderiv_poly_mul_gaussExp (hq_mem μ) (1 / 2) ν x]
  have hd_p := (polySpace_contDiff hp).differentiable (by decide)
  have hd_pν := (polySpace_contDiff (polySpace_pderiv_mem ν hp)).differentiable (by decide)
  have hd_pμ := (polySpace_contDiff (polySpace_pderiv_mem μ hp)).differentiable (by decide)
  have hsub_deriv : ∀ (τ₁ τ₂ : Fin 4)
      (hdτ₁ : Differentiable ℝ (fun y => fderiv ℝ p y (EuclideanSpace.single τ₁ 1))),
      fderiv ℝ (fun y => fderiv ℝ p y (EuclideanSpace.single τ₁ 1) - y τ₁ * p y) x
        (EuclideanSpace.single τ₂ 1) =
      fderiv ℝ (fun y => fderiv ℝ p y (EuclideanSpace.single τ₁ 1)) x
        (EuclideanSpace.single τ₂ 1) -
        ((EuclideanSpace.single τ₂ (1 : ℝ) τ₁) * p x +
          x τ₁ * fderiv ℝ p x (EuclideanSpace.single τ₂ 1)) := by
    intro τ₁ τ₂ hdτ₁
    have hdproj : Differentiable ℝ (EuclideanSpace.proj (𝕜 := ℝ) τ₁) :=
      (EuclideanSpace.proj (𝕜 := ℝ) τ₁).differentiable
    have hfp : fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) τ₁) x =
        EuclideanSpace.proj (𝕜 := ℝ) τ₁ :=
      ContinuousLinearMap.fderiv _
    have hmul : fderiv ℝ (fun y : EuclidSpacetime4 => y τ₁ * p y) x
        (EuclideanSpace.single τ₂ 1) =
        (EuclideanSpace.single τ₂ (1 : ℝ) τ₁) * p x +
          x τ₁ * fderiv ℝ p x (EuclideanSpace.single τ₂ 1) := by
      change fderiv ℝ (fun y => (EuclideanSpace.proj (𝕜 := ℝ) τ₁ y) * p y) x
        (EuclideanSpace.single τ₂ 1) = _
      rw [fderiv_fun_mul (hdproj x) (hd_p x), hfp]
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
      ring
    have hmul_diff : DifferentiableAt ℝ (fun y : EuclidSpacetime4 => y τ₁ * p y) x :=
      (hdproj x).mul (hd_p x)
    rw [fderiv_fun_sub (hdτ₁ x) hmul_diff, sub_apply, hmul]
  rw [hsub_deriv ν μ hd_pν, hsub_deriv μ ν hd_pμ, polySpace_pderiv_comm μ ν hp x]
  have hdelta_symm : (EuclideanSpace.single μ (1 : ℝ) ν) =
      (EuclideanSpace.single ν (1 : ℝ) μ) := by
    fin_cases μ <;> fin_cases ν <;> simp
  rw [hdelta_symm]
  ring

/-- Zero-mode absence for rapidly decaying scalar fields on infinite flat `ℝ⁴`:
    if `∇(p(x) gaussHalf(x)) = 0` everywhere on `ℝ⁴`, then `p = 0`! -/
theorem polyGauss_eq_zero_of_grad_eq_zero {D : ℕ} {p : EuclidSpacetime4 → ℝ}
    (hp : p ∈ polySpace D)
    (hgrad : ∀ (μ : Fin 4) (x : EuclidSpacetime4),
      fderiv ℝ (fun y => p y * gaussHalf y) x (EuclideanSpace.single μ 1) = 0) :
    p = 0 := by
  let f : EuclidSpacetime4 → ℝ := fun y => p y * gaussHalf y
  have hdf : Differentiable ℝ f :=
    ((polySpace_contDiff hp).mul (gaussExp_contDiff (1 / 2))).differentiable (by decide)
  have hfderiv0 : ∀ x : EuclidSpacetime4, fderiv ℝ f x = 0 := by
    intro x
    ext v
    have hv : v = ∑ μ : Fin 4, (v μ) • EuclideanSpace.single μ 1 := by
      ext ρ; simp [Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [ContinuousLinearMap.map_smul, smul_eq_mul, zero_apply]
    have hf0 : ∀ μ : Fin 4, fderiv ℝ f x (EuclideanSpace.single μ 1) = 0 :=
      fun μ => hgrad μ x
    simp [hf0]
  have hconst : ∀ x y : EuclidSpacetime4, f x = f y :=
    is_const_of_fderiv_eq_zero hdf hfderiv0
  let e₀ : EuclidSpacetime4 := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 4)).norm_eq_one 0
  obtain ⟨Cp, hCp, hbp⟩ := polySpace_bound hp
  obtain ⟨Mp, hMp, hexpp⟩ := poly_pow_mul_exp_le D (by norm_num : (0 : ℝ) < 1 / 2)
  have hft0 : Filter.Tendsto (fun t : ℝ => f (t • e₀)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm
      (a := fun t : ℝ => Cp * Mp * Real.exp (-(1 / 4 : ℝ) * t ^ 2))
      (fun t => ?_) ?_
    · rw [Real.norm_eq_abs]
      dsimp only [f, gaussHalf, gaussExp]
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |p (t • e₀)| * Real.exp (-(1 / 2) * ‖t • e₀‖ ^ 2)
          ≤ Cp * (1 + ‖t • e₀‖ ^ 2) ^ D * Real.exp (-(1 / 2) * ‖t • e₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hbp _) (Real.exp_pos _).le
        _ ≤ Cp * (Mp * Real.exp (-(1 / 2 / 2) * ‖t • e₀‖ ^ 2)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hexpp _) hCp
        _ = Cp * Mp * Real.exp (-(1 / 4 : ℝ) * t ^ 2) := by
            rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one, sq_abs]; ring_nf
    · have hq : Filter.Tendsto (fun t : ℝ => (1 / 4 : ℝ) * t ^ 2)
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity)
          (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
      have hexp0 : Filter.Tendsto (fun t : ℝ => Real.exp (-(1 / 4 : ℝ) * t ^ 2))
          Filter.atTop (nhds 0) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hq).congr fun t => by
          dsimp only [Function.comp_apply]; congr 1; ring
      simpa using hexp0.const_mul (Cp * Mp)
  ext x
  have hconst_x : (fun t : ℝ => f (t • e₀)) = fun _ => f x := by
    ext t; exact hconst (t • e₀) x
  have hft0' : Filter.Tendsto (fun _ : ℝ => f x) Filter.atTop (nhds 0) := by
    rwa [hconst_x] at hft0
  have hfx0 : f x = 0 := tendsto_nhds_unique tendsto_const_nhds hft0'
  dsimp only [f, gaussHalf, gaussExp] at hfx0
  rcases mul_eq_zero.mp hfx0 with hp0 | hexp0
  · exact hp0
  · exact absurd hexp0 (Real.exp_ne_zero _)

-- =====================================================================
-- 4.  `O(4)`-Covariant Transverse `𝔰𝔲(N)` Continuum 1-Forms `V_D^⊥`
-- =====================================================================

/-- Continuum `N × N` matrix-valued 1-form `A : ℝ⁴ → Fin 4 → Mat_N(ℂ)` on flat `ℝ⁴`. -/
abbrev Field1Form (N : ℕ) := EuclidSpacetime4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ

/-- Elementary polynomial × `gaussHalf` continuum 1-form mode along Lorentz slot `μ` and `X ∈ 𝔰𝔲(N)`. -/
noncomputable def mkMode1Form {N : ℕ} (p : EuclidSpacetime4 → ℝ) (μ : Fin 4)
    (X : Matrix (Fin N) (Fin N) ℂ) : Field1Form N :=
  fun x ν => if ν = μ then (p x * gaussHalf x) • X else 0

theorem mkMode1Form_add_p {N : ℕ} (p₁ p₂ : EuclidSpacetime4 → ℝ) (μ : Fin 4)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    mkMode1Form (p₁ + p₂) μ X = mkMode1Form p₁ μ X + mkMode1Form p₂ μ X := by
  ext x ν a b
  simp only [Pi.add_apply, Matrix.add_apply, mkMode1Form]
  split_ifs <;> simp [add_mul, add_smul]

theorem mkMode1Form_smul_p {N : ℕ} (c : ℝ) (p : EuclidSpacetime4 → ℝ) (μ : Fin 4)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    mkMode1Form (c • p) μ X = c • mkMode1Form p μ X := by
  ext x ν a b
  simp only [Pi.smul_apply, Matrix.smul_apply, mkMode1Form]
  split_ifs
  · simp [Complex.real_smul]; ring
  · simp

theorem mkMode1Form_add_X {N : ℕ} (p : EuclidSpacetime4 → ℝ) (μ : Fin 4)
    (X₁ X₂ : Matrix (Fin N) (Fin N) ℂ) :
    mkMode1Form p μ (X₁ + X₂) = mkMode1Form p μ X₁ + mkMode1Form p μ X₂ := by
  ext x ν a b
  simp only [Pi.add_apply, Matrix.add_apply, mkMode1Form]
  split_ifs <;> simp [smul_add]

theorem mkMode1Form_smul_X {N : ℕ} (c : ℝ) (p : EuclidSpacetime4 → ℝ) (μ : Fin 4)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    mkMode1Form p μ (c • X) = c • mkMode1Form p μ X := by
  ext x ν a b
  simp only [Pi.smul_apply, Matrix.smul_apply, mkMode1Form]
  split_ifs
  · simp [Complex.real_smul]; ring
  · simp

/-- `O(4)`-invariant finite-dimensional space `V_D` of smooth rapidly decreasing `𝔰𝔲(N)`-valued
    continuum 1-forms of polynomial degree `≤ D` on `ℝ⁴`. -/
noncomputable def ymModeSpace (N D : ℕ) : Submodule ℝ (Field1Form N) :=
  Submodule.span ℝ { A | ∃ (p : polySpace D) (μ : Fin 4) (X : suMatrixSubspace N),
    A = mkMode1Form p.1 μ X.1 }

theorem mkMode1Form_mem_ymModeSpace {N D : ℕ} {p : EuclidSpacetime4 → ℝ} (hp : p ∈ polySpace D)
    (μ : Fin 4) {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ suMatrixSubspace N) :
    mkMode1Form p μ X ∈ ymModeSpace N D :=
  Submodule.subset_span ⟨⟨p, hp⟩, μ, ⟨X, hX⟩, rfl⟩

instance ymModeSpace_finiteDimensional (N D : ℕ) :
    FiniteDimensional ℝ (ymModeSpace N D) := by
  let bP := Module.finBasis ℝ (polySpace D)
  let bSU := Module.finBasis ℝ (suMatrixSubspace N)
  let gen : (Fin (Module.finrank ℝ (polySpace D)) × Fin 4 ×
      Fin (Module.finrank ℝ (suMatrixSubspace N))) → Field1Form N :=
    fun idx => mkMode1Form (bP idx.1).1 idx.2.1 (bSU idx.2.2).1
  let W : Submodule ℝ (Field1Form N) := Submodule.span ℝ (Set.range gen)
  have hW_fin : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range gen)
  have hle : ymModeSpace N D ≤ W := by
    unfold ymModeSpace
    rw [Submodule.span_le]
    rintro _ ⟨p, μ, X, rfl⟩
    have hp_sum : p.1 = ∑ i, (bP.repr p i) • (bP i).1 := by
      have h := congrArg Subtype.val (bP.sum_repr p).symm
      rw [Submodule.coe_sum] at h
      exact h
    have hX_sum : X.1 = ∑ a, (bSU.repr X a) • (bSU a).1 := by
      have h := congrArg Subtype.val (bSU.sum_repr X).symm
      rw [Submodule.coe_sum] at h
      exact h
    have hexp : mkMode1Form p.1 μ X.1 =
        ∑ i, ∑ a, (bP.repr p i * bSU.repr X a) • mkMode1Form (bP i).1 μ (bSU a).1 := by
      ext x ν r s
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
      rw [hp_sum, hX_sum]
      unfold mkMode1Form
      by_cases hν : ν = μ
      · simp only [hν, ↓reduceIte, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
      · simp [hν]
    rw [hexp]
    refine Submodule.sum_mem W fun i _ => Submodule.sum_mem W fun a _ => ?_
    exact W.smul_mem _ (Submodule.subset_span ⟨(i, μ, a), rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

/-- Every `A ∈ ymModeSpace N D` takes values in `𝔰𝔲(N)` and has `polySpace D * gaussHalf` entries. -/
theorem mem_ymModeSpace_struct {N D : ℕ} {A : Field1Form N} (hA : A ∈ ymModeSpace N D) :
    (∀ (x : EuclidSpacetime4) (μ : Fin 4), A x μ ∈ suMatrixSubspace N) ∧
    (∀ (μ : Fin 4) (a b : Fin N),
      (∃ p_re ∈ polySpace D, ∀ x, (A x μ a b).re = p_re x * gaussHalf x) ∧
      (∃ p_im ∈ polySpace D, ∀ x, (A x μ a b).im = p_im x * gaussHalf x)) := by
  unfold ymModeSpace at hA
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨p, μ₀, X, rfl⟩
    refine ⟨fun x ν => ?_, fun ν a b => ?_⟩
    · unfold mkMode1Form
      split_ifs
      · exact (suMatrixSubspace N).smul_mem _ X.2
      · exact (suMatrixSubspace N).zero_mem
    · by_cases hν : ν = μ₀
      · subst hν
        refine ⟨⟨(X.1 a b).re • p.1, (polySpace D).smul_mem _ p.2, fun x => ?_⟩,
          ⟨(X.1 a b).im • p.1, (polySpace D).smul_mem _ p.2, fun x => ?_⟩⟩
        · simp [mkMode1Form, Complex.real_smul]; ring
        · simp [mkMode1Form, Complex.real_smul]; ring
      · refine ⟨⟨0, (polySpace D).zero_mem, fun x => by simp [mkMode1Form, hν]⟩,
          ⟨0, (polySpace D).zero_mem, fun x => by simp [mkMode1Form, hν]⟩⟩
  · refine ⟨fun _ _ => (suMatrixSubspace N).zero_mem, fun _ _ _ =>
      ⟨⟨0, (polySpace D).zero_mem, fun _ => by simp⟩,
       ⟨0, (polySpace D).zero_mem, fun _ => by simp⟩⟩⟩
  · rintro B C _ _ ⟨hB_su, hB_p⟩ ⟨hC_su, hC_p⟩
    refine ⟨fun x μ => (suMatrixSubspace N).add_mem (hB_su x μ) (hC_su x μ), fun μ a b => ?_⟩
    obtain ⟨⟨pB_r, hpB_r, hBr⟩, ⟨pB_i, hpB_i, hBi⟩⟩ := hB_p μ a b
    obtain ⟨⟨pC_r, hpC_r, hCr⟩, ⟨pC_i, hpC_i, hCi⟩⟩ := hC_p μ a b
    refine ⟨⟨pB_r + pC_r, (polySpace D).add_mem hpB_r hpC_r, fun x => ?_⟩,
      ⟨pB_i + pC_i, (polySpace D).add_mem hpB_i hpC_i, fun x => ?_⟩⟩
    · simp only [Pi.add_apply, Matrix.add_apply, Complex.add_re, hBr x, hCr x]; ring
    · simp only [Pi.add_apply, Matrix.add_apply, Complex.add_im, hBi x, hCi x]; ring
  · rintro c B _ ⟨hB_su, hB_p⟩
    refine ⟨fun x μ => (suMatrixSubspace N).smul_mem c (hB_su x μ), fun μ a b => ?_⟩
    obtain ⟨⟨pB_r, hpB_r, hBr⟩, ⟨pB_i, hpB_i, hBi⟩⟩ := hB_p μ a b
    refine ⟨⟨c • pB_r, (polySpace D).smul_mem c hpB_r, fun x => ?_⟩,
      ⟨c • pB_i, (polySpace D).smul_mem c hpB_i, fun x => ?_⟩⟩
    · simp only [Pi.smul_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        smul_eq_mul, hBr x]; ring
    · simp only [Pi.smul_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        smul_eq_mul, hBi x]; ring

/-- Fréchet derivative of a `ℂ`-valued function decomposed into differentiable real and imaginary parts. -/
theorem fderiv_complex_of_re_im {z : EuclidSpacetime4 → ℂ} {u w : EuclidSpacetime4 → ℝ}
    (hu : Differentiable ℝ u) (hw : Differentiable ℝ w)
    (hz : ∀ x, z x = (u x : ℂ) + (w x : ℂ) * Complex.I)
    (x v : EuclidSpacetime4) :
    fderiv ℝ z x v =
      ((fderiv ℝ u x v : ℝ) : ℂ) + ((fderiv ℝ w x v : ℝ) : ℂ) * Complex.I := by
  have h1 : HasFDerivAt (fun y => Complex.ofRealCLM (u y))
      (Complex.ofRealCLM.comp (fderiv ℝ u x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hu x).hasFDerivAt
  have h2' : HasFDerivAt (fun y => Complex.I • Complex.ofRealCLM (w y))
      (Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ w x))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (hw x).hasFDerivAt).const_smul Complex.I
  have hsum : HasFDerivAt (fun y => Complex.ofRealCLM (u y) + Complex.I • Complex.ofRealCLM (w y))
      ((Complex.ofRealCLM.comp (fderiv ℝ u x)) +
        Complex.I • (Complex.ofRealCLM.comp (fderiv ℝ w x))) x :=
    h1.add h2'
  have hzeq' : z = fun y => Complex.ofRealCLM (u y) + Complex.I • Complex.ofRealCLM (w y) := by
    ext y; rw [hz y, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, smul_eq_mul, mul_comm]
  rw [hzeq', hsum.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  ring

theorem mem_ymModeSpace_differentiable {N D : ℕ} {A : Field1Form N}
    (hA : A ∈ ymModeSpace N D) (μ : Fin 4) (a b : Fin N) :
    Differentiable ℝ (fun y : EuclidSpacetime4 => A y μ a b) := by
  obtain ⟨_, hp⟩ := mem_ymModeSpace_struct hA
  obtain ⟨⟨pr, hpr, hr⟩, ⟨pi, hpi, hi⟩⟩ := hp μ a b
  have hur : Differentiable ℝ (fun y => pr y * gaussHalf y) :=
    ((polySpace_contDiff hpr).mul (gaussExp_contDiff (1 / 2))).differentiable (by decide)
  have hui : Differentiable ℝ (fun y => pi y * gaussHalf y) :=
    ((polySpace_contDiff hpi).mul (gaussExp_contDiff (1 / 2))).differentiable (by decide)
  have heq : (fun y : EuclidSpacetime4 => A y μ a b) =
      fun y => Complex.ofRealCLM (pr y * gaussHalf y) +
        Complex.I • Complex.ofRealCLM (pi y * gaussHalf y) := by
    ext y
    have hre_im := (Complex.re_add_im (A y μ a b)).symm
    rw [hr y, hi y] at hre_im
    simpa [smul_eq_mul, mul_comm] using hre_im
  rw [heq]
  exact (Complex.ofRealCLM.differentiable.comp hur).add
    ((Complex.ofRealCLM.differentiable.comp hui).const_smul Complex.I)

/-- Entrywise continuum partial derivative `∂_μ F(x)` of a matrix field on `ℝ⁴`. -/
noncomputable def matPartialDeriv {N : ℕ} (μ : Fin 4)
    (F : EuclidSpacetime4 → Matrix (Fin N) (Fin N) ℂ)
    (x : EuclidSpacetime4) : Matrix (Fin N) (Fin N) ℂ :=
  fun a b => fderiv ℝ (fun y => F y a b) x (EuclideanSpace.single μ 1)

theorem matPartialDeriv_re_im {N D : ℕ} {A : Field1Form N} (hA : A ∈ ymModeSpace N D)
    (μ ν : Fin 4) (a b : Fin N) :
    ∃ (q_re q_im : EuclidSpacetime4 → ℝ),
      q_re ∈ polySpace (D + 1) ∧ q_im ∈ polySpace (D + 1) ∧
      ∀ x : EuclidSpacetime4,
        (matPartialDeriv μ (fun y => A y ν) x a b).re = q_re x * gaussHalf x ∧
        (matPartialDeriv μ (fun y => A y ν) x a b).im = q_im x * gaussHalf x := by
  obtain ⟨_, hp⟩ := mem_ymModeSpace_struct hA
  obtain ⟨⟨pr, hpr, hr⟩, ⟨pi, hpi, hi⟩⟩ := hp ν a b
  let eμ := EuclideanSpace.single μ (1 : ℝ)
  let qr : EuclidSpacetime4 → ℝ := fun x => fderiv ℝ pr x eμ - x μ * pr x
  let qi : EuclidSpacetime4 → ℝ := fun x => fderiv ℝ pi x eμ - x μ * pi x
  have hqr : qr ∈ polySpace (D + 1) := by
    have h1 := polySpace_le_succ D (polySpace_pderiv_mem μ hpr)
    have h2 := (polySpace (D + 1)).neg_mem (mulCoord_mem_polySpace_succ μ hpr)
    have heq : qr = (fun x => fderiv ℝ pr x eμ) + -(fun x => x μ * pr x) := by
      ext x; simp [qr, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    rw [heq]; exact (polySpace (D + 1)).add_mem h1 h2
  have hqi : qi ∈ polySpace (D + 1) := by
    have h1 := polySpace_le_succ D (polySpace_pderiv_mem μ hpi)
    have h2 := (polySpace (D + 1)).neg_mem (mulCoord_mem_polySpace_succ μ hpi)
    have heq : qi = (fun x => fderiv ℝ pi x eμ) + -(fun x => x μ * pi x) := by
      ext x; simp [qi, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
    rw [heq]; exact (polySpace (D + 1)).add_mem h1 h2
  refine ⟨qr, qi, hqr, hqi, fun x => ?_⟩
  have hur : Differentiable ℝ (fun y => pr y * gaussHalf y) :=
    ((polySpace_contDiff hpr).mul (gaussExp_contDiff (1 / 2))).differentiable (by decide)
  have hui : Differentiable ℝ (fun y => pi y * gaussHalf y) :=
    ((polySpace_contDiff hpi).mul (gaussExp_contDiff (1 / 2))).differentiable (by decide)
  have hz : ∀ y, A y ν a b = ((pr y * gaussHalf y : ℝ) : ℂ) +
      ((pi y * gaussHalf y : ℝ) : ℂ) * Complex.I := by
    intro y; rw [← hr y, ← hi y]; exact (Complex.re_add_im _).symm
  have hfd := fderiv_complex_of_re_im hur hui hz x eμ
  have hfr : fderiv ℝ (fun y => pr y * gaussHalf y) x eμ = qr x * gaussHalf x := by
    have h := fderiv_poly_mul_gaussExp hpr (1 / 2) μ x
    dsimp [qr, eμ]; linarith
  have hfi : fderiv ℝ (fun y => pi y * gaussHalf y) x eμ = qi x * gaussHalf x := by
    have h := fderiv_poly_mul_gaussExp hpi (1 / 2) μ x
    dsimp [qi, eμ]; linarith
  unfold matPartialDeriv
  change (fderiv ℝ (fun y => A y ν a b) x eμ).re = _ ∧
    (fderiv ℝ (fun y => A y ν a b) x eμ).im = _
  rw [hfd, hfr, hfi]
  simp

theorem matPartialDeriv_mem_su {N D : ℕ} {A : Field1Form N} (hA : A ∈ ymModeSpace N D)
    (μ ν : Fin 4) (x : EuclidSpacetime4) :
    matPartialDeriv μ (fun y => A y ν) x ∈ suMatrixSubspace N := by
  obtain ⟨hsu, _⟩ := mem_ymModeSpace_struct hA
  let eμ := EuclideanSpace.single μ (1 : ℝ)
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, matPartialDeriv]
    let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap
    have hdiff_ba : DifferentiableAt ℝ (fun y => A y ν b a) x :=
      mem_ymModeSpace_differentiable hA ν b a x
    have hstar_eq : star (fderiv ℝ (fun y => A y ν b a) x eμ) =
        fderiv ℝ (⇑conjCLM ∘ fun y => A y ν b a) x eμ := by
      have hc := (conjCLM.hasFDerivAt.comp x hdiff_ba.hasFDerivAt).fderiv
      have happ := congrArg (fun L => L eμ) hc
      exact happ.symm
    have hskew_fn : (⇑conjCLM ∘ fun y : EuclidSpacetime4 => A y ν b a) =
        -(fun y => A y ν a b) := by
      ext y
      have hy := congrArg (fun M => M a b) (hsu y ν).1
      simpa [conjCLM, Matrix.conjTranspose_apply] using hy
    change star (fderiv ℝ (fun y => A y ν b a) x eμ) =
      -(fderiv ℝ (fun y => A y ν a b) x eμ)
    rw [hstar_eq, hskew_fn, fderiv_neg, neg_apply]
  · simp only [Matrix.trace, Matrix.diag, matPartialDeriv]
    have hsum_fn : (∑ a : Fin N, fderiv ℝ (fun y => A y ν a a) x eμ) =
        fderiv ℝ (fun y => ∑ a : Fin N, A y ν a a) x eμ := by
      have hd : ∀ a ∈ (Finset.univ : Finset (Fin N)),
          DifferentiableAt ℝ (fun y => A y ν a a) x :=
        fun a _ => mem_ymModeSpace_differentiable hA ν a a x
      rw [fderiv_fun_sum hd]
      simp [sum_apply]
    have htr0 : (fun y : EuclidSpacetime4 => ∑ a : Fin N, A y ν a a) = 0 := by
      ext y; exact (hsu y ν).2
    rw [hsum_fn, htr0]
    simp

/-- Continuum divergence `∂^μ A_μ(x)` of a 1-form on `ℝ⁴`. -/
noncomputable def field1FormDiv {N : ℕ} (A : Field1Form N) (x : EuclidSpacetime4) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ μ : Fin 4, matPartialDeriv μ (fun y => A y μ) x

/-- Abelian curl part `∂_μ A_ν(x) - ∂_ν A_μ(x)` of the field strength. -/
noncomputable def ymLinearCurl {N : ℕ} (A : Field1Form N) (μ ν : Fin 4)
    (x : EuclidSpacetime4) : Matrix (Fin N) (Fin N) ℂ :=
  matPartialDeriv μ (fun y => A y ν) x - matPartialDeriv ν (fun y => A y μ) x

/-- Non-abelian commutator part `[A_μ(x), A_ν(x)] = A_μ(x) A_ν(x) - A_ν(x) A_μ(x)`. -/
def ymBracketTerm {N : ℕ} (A : Field1Form N) (μ ν : Fin 4)
    (x : EuclidSpacetime4) : Matrix (Fin N) (Fin N) ℂ :=
  suLieBracket (A x μ) (A x ν)

/-- **Full Non-Abelian Continuum Yang–Mills Curvature 2-Form**:
    `F_{μν}(A)(x) = ∂_μ A_ν(x) - ∂_ν A_μ(x) + [A_μ(x), A_ν(x)]`. -/
noncomputable def ymCurvature {N : ℕ} (A : Field1Form N) (μ ν : Fin 4)
    (x : EuclidSpacetime4) : Matrix (Fin N) (Fin N) ℂ :=
  ymLinearCurl A μ ν x + ymBracketTerm A μ ν x

theorem ymCurvature_mem_su {N D : ℕ} {A : Field1Form N} (hA : A ∈ ymModeSpace N D)
    (μ ν : Fin 4) (x : EuclidSpacetime4) :
    ymCurvature A μ ν x ∈ suMatrixSubspace N := by
  obtain ⟨hsu, _⟩ := mem_ymModeSpace_struct hA
  exact (suMatrixSubspace N).add_mem
    ((suMatrixSubspace N).sub_mem (matPartialDeriv_mem_su hA μ ν x)
      (matPartialDeriv_mem_su hA ν μ x))
    (suLieBracket_mem (hsu x μ) (hsu x ν))

theorem matPartialDeriv_add_mode {N D : ℕ} {A B : Field1Form N}
    (hA : A ∈ ymModeSpace N D) (hB : B ∈ ymModeSpace N D)
    (μ ν : Fin 4) (x : EuclidSpacetime4) :
    matPartialDeriv μ (fun y => (A + B) y ν) x =
      matPartialDeriv μ (fun y => A y ν) x + matPartialDeriv μ (fun y => B y ν) x := by
  ext a b
  simp only [Matrix.add_apply, matPartialDeriv]
  have hdA := mem_ymModeSpace_differentiable hA ν a b x
  have hdB := mem_ymModeSpace_differentiable hB ν a b x
  change fderiv ℝ ((fun y => A y ν a b) + (fun y => B y ν a b)) x (EuclideanSpace.single μ 1) = _
  rw [fderiv_add hdA hdB]
  simp [add_apply]

theorem matPartialDeriv_smul_mode {N D : ℕ} (c : ℝ) {A : Field1Form N}
    (hA : A ∈ ymModeSpace N D) (μ ν : Fin 4) (x : EuclidSpacetime4) :
    matPartialDeriv μ (fun y => (c • A) y ν) x =
      c • matPartialDeriv μ (fun y => A y ν) x := by
  ext a b
  simp only [Matrix.smul_apply, matPartialDeriv]
  have hdA := mem_ymModeSpace_differentiable hA ν a b x
  change fderiv ℝ (c • fun y => A y ν a b) x (EuclideanSpace.single μ 1) = _
  rw [fderiv_const_smul hdA c]
  simp [smul_apply, Complex.real_smul]

/-- Divergence-free (`∂^μ A_μ = 0`) transverse submodule `V_D^⊥ ⊆ V_D`. -/
noncomputable def ymTransverseSubmodule (N D : ℕ) : Submodule ℝ (Field1Form N) where
  carrier := { A | A ∈ ymModeSpace N D ∧ ∀ x : EuclidSpacetime4, field1FormDiv A x = 0 }
  zero_mem' := ⟨(ymModeSpace N D).zero_mem, fun x => by
    ext a b
    simp [field1FormDiv, matPartialDeriv, Matrix.sum_apply]⟩
  add_mem' {A B} hA hB := ⟨(ymModeSpace N D).add_mem hA.1 hB.1, fun x => by
    unfold field1FormDiv
    simp_rw [matPartialDeriv_add_mode hA.1 hB.1 _ _ x, Finset.sum_add_distrib]
    have h1 := hA.2 x; have h2 := hB.2 x
    unfold field1FormDiv at h1 h2
    rw [h1, h2, add_zero]⟩
  smul_mem' c {A} hA := ⟨(ymModeSpace N D).smul_mem c hA.1, fun x => by
    unfold field1FormDiv
    simp_rw [matPartialDeriv_smul_mode c hA.1 _ _ x, ← Finset.smul_sum]
    have h1 := hA.2 x
    unfold field1FormDiv at h1
    rw [h1, smul_zero]⟩

instance ymTransverseSubmodule_finiteDimensional (N D : ℕ) :
    FiniteDimensional ℝ (ymTransverseSubmodule N D) :=
  Submodule.finiteDimensional_of_le (fun _ hA => hA.1)

/-- Continuum `L²(ℝ⁴)` real inner product of matrix 1-forms. -/
noncomputable def field1FormL2Inner {N : ℕ} (A B : Field1Form N) : ℝ :=
  ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, hsMatInner (A x μ) (B x μ)

theorem field1FormL2Integrand_integrable {N D : ℕ} {A B : Field1Form N}
    (hA : A ∈ ymModeSpace N D) (hB : B ∈ ymModeSpace N D) :
    Integrable (fun x : EuclidSpacetime4 => ∑ μ : Fin 4, hsMatInner (A x μ) (B x μ)) := by
  obtain ⟨_, hpA⟩ := mem_ymModeSpace_struct hA
  obtain ⟨_, hpB⟩ := mem_ymModeSpace_struct hB
  refine integrable_finset_sum_zm Finset.univ _ fun μ _ => ?_
  unfold hsMatInner
  refine integrable_finset_sum_zm Finset.univ _ fun a _ => ?_
  refine integrable_finset_sum_zm Finset.univ _ fun b _ => ?_
  obtain ⟨⟨pAr, hpAr, hAr⟩, ⟨pAi, hpAi, hAi⟩⟩ := hpA μ a b
  obtain ⟨⟨pBr, hpBr, hBr⟩, ⟨pBi, hpBi, hBi⟩⟩ := hpB μ a b
  have heq : (fun x : EuclidSpacetime4 => ((starRingEnd ℂ) (A x μ a b) * B x μ a b).re) =
      fun x => (pAr x * pBr x + pAi x * pBi x) * gaussExp 1 x := by
    ext x
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hAr x, hAi x, hBr x, hBi x]
    rw [← gaussHalf_mul_self x]
    ring
  rw [heq]
  exact integrable_poly_mul_gaussExp
    ((polySpace (D + D)).add_mem (polySpace_mul_mem hpAr hpBr) (polySpace_mul_mem hpAi hpBi))
    one_pos

theorem field1FormL2Inner_self_eq_zero_imp {N D : ℕ} {A : Field1Form N}
    (hA : A ∈ ymModeSpace N D) (h0 : field1FormL2Inner A A = 0) :
    A = 0 := by
  by_contra hne
  have hex : ∃ (x₀ : EuclidSpacetime4) (μ₀ : Fin 4) (a₀ b₀ : Fin N), A x₀ μ₀ a₀ b₀ ≠ 0 := by
    by_contra hall
    apply hne
    ext x μ a b
    by_contra hpt
    exact hall ⟨x, μ, a, b, hpt⟩
  obtain ⟨x₀, μ₀, a₀, b₀, hval_ne⟩ := hex
  let g : EuclidSpacetime4 → ℝ := fun x => ∑ μ : Fin 4, hsMatInner (A x μ) (A x μ)
  have hg_int : Integrable g := field1FormL2Integrand_integrable hA hA
  have hg_nn : 0 ≤ g := fun x => Finset.sum_nonneg fun μ _ => by
    rw [hsMatInner_self]; exact hsNormSq_nonneg _
  have hg_cont : Continuous g := by
    refine cont_finset_sum_zm Finset.univ _ fun μ _ => ?_
    unfold hsMatInner
    refine cont_finset_sum_zm Finset.univ _ fun a _ =>
      cont_finset_sum_zm Finset.univ _ fun b _ => ?_
    have hdA := (mem_ymModeSpace_differentiable hA μ a b).continuous
    exact Complex.continuous_re.comp ((Complex.continuous_conj.comp hdA).mul hdA)
  have hg_ne0 : g x₀ ≠ 0 := by
    have hpos : 0 < ‖A x₀ μ₀ a₀ b₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hval_ne)
    have hle1 : ‖A x₀ μ₀ a₀ b₀‖ ^ 2 ≤ hsNormSq (A x₀ μ₀) := by
      unfold hsNormSq
      refine le_trans
        (Finset.single_le_sum (f := fun b => ‖A x₀ μ₀ a₀ b‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ b₀))
        (Finset.single_le_sum (f := fun a => ∑ b, ‖A x₀ μ₀ a b‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a₀))
    have hle2 : hsNormSq (A x₀ μ₀) ≤ g x₀ := by
      dsimp [g]
      simp_rw [hsMatInner_self]
      exact Finset.single_le_sum (fun _ _ => hsNormSq_nonneg _) (Finset.mem_univ μ₀)
    exact ne_of_gt (lt_of_lt_of_le hpos (le_trans hle1 hle2))
  have hint_pos : 0 < ∫ x : EuclidSpacetime4, g x :=
    integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int hg_nn hg_ne0
  exact (ne_of_gt hint_pos) h0

/-- 1-field wrapper equipping the continuum transverse subspace `V_D^⊥` with its exact
    `L²(ℝ⁴)` `InnerProductSpace ℝ` structure. -/
@[ext]
structure YMTransverseSpace (N D : ℕ) where
  val : ymTransverseSubmodule N D

namespace YMTransverseSpace

variable {N D : ℕ}

noncomputable instance instZero : Zero (YMTransverseSpace N D) := ⟨⟨0⟩⟩
noncomputable instance instAdd : Add (YMTransverseSpace N D) := ⟨fun x y => ⟨x.val + y.val⟩⟩
noncomputable instance instNeg : Neg (YMTransverseSpace N D) := ⟨fun x => ⟨-x.val⟩⟩
noncomputable instance instSub : Sub (YMTransverseSpace N D) := ⟨fun x y => ⟨x.val - y.val⟩⟩
noncomputable instance instSMulNat : SMul ℕ (YMTransverseSpace N D) := ⟨fun n x => ⟨n • x.val⟩⟩
noncomputable instance instSMulInt : SMul ℤ (YMTransverseSpace N D) := ⟨fun n x => ⟨n • x.val⟩⟩
noncomputable instance instSMulReal : SMul ℝ (YMTransverseSpace N D) := ⟨fun c x => ⟨c • x.val⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup (YMTransverseSpace N D) where
  add_assoc a b c := YMTransverseSpace.ext (add_assoc a.val b.val c.val)
  zero_add a := YMTransverseSpace.ext (zero_add a.val)
  add_zero a := YMTransverseSpace.ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := YMTransverseSpace.ext (zero_nsmul a.val)
  nsmul_succ n a := YMTransverseSpace.ext (succ_nsmul a.val n)
  zsmul n a := n • a
  zsmul_zero' a := YMTransverseSpace.ext (zero_zsmul a.val)
  zsmul_succ' n a := YMTransverseSpace.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := YMTransverseSpace.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := YMTransverseSpace.ext (neg_add_cancel a.val)
  add_comm a b := YMTransverseSpace.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := YMTransverseSpace.ext (sub_eq_add_neg a.val b.val)

noncomputable instance instModule : Module ℝ (YMTransverseSpace N D) where
  one_smul a := YMTransverseSpace.ext (one_smul ℝ a.val)
  mul_smul c d a := YMTransverseSpace.ext (mul_smul c d a.val)
  smul_zero c := YMTransverseSpace.ext (smul_zero c)
  smul_add c a b := YMTransverseSpace.ext (smul_add c a.val b.val)
  add_smul c d a := YMTransverseSpace.ext (add_smul c d a.val)
  zero_smul a := YMTransverseSpace.ext (zero_smul ℝ a.val)

noncomputable def linearEquivSubmodule (N D : ℕ) :
    YMTransverseSpace N D ≃ₗ[ℝ] ymTransverseSubmodule N D where
  toFun x := x.val
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[instance_reducible]
noncomputable def preInnerCore (N D : ℕ) : PreInnerProductSpace.Core ℝ (YMTransverseSpace N D) where
  inner x y := field1FormL2Inner x.val.1 y.val.1
  conj_inner_symm x y := by
    change field1FormL2Inner y.val.1 x.val.1 = field1FormL2Inner x.val.1 y.val.1
    unfold field1FormL2Inner hsMatInner
    congr 1; ext z
    refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hconj : ((starRingEnd ℂ) (x.val.1 z μ a b) * y.val.1 z μ a b).re =
        ((starRingEnd ℂ) ((starRingEnd ℂ) (x.val.1 z μ a b) * y.val.1 z μ a b)).re :=
      (Complex.conj_re _).symm
    rw [hconj, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  re_inner_nonneg x := by
    change 0 ≤ field1FormL2Inner x.val.1 x.val.1
    unfold field1FormL2Inner
    refine integral_nonneg fun z => Finset.sum_nonneg fun μ _ => ?_
    rw [hsMatInner_self]; exact hsNormSq_nonneg _
  add_left x y z := by
    change field1FormL2Inner (x.val.1 + y.val.1) z.val.1 =
      field1FormL2Inner x.val.1 z.val.1 + field1FormL2Inner y.val.1 z.val.1
    unfold field1FormL2Inner
    have heq : (fun w : EuclidSpacetime4 => ∑ μ : Fin 4, hsMatInner ((x.val.1 + y.val.1) w μ) (z.val.1 w μ)) =
        (fun w => ∑ μ, hsMatInner (x.val.1 w μ) (z.val.1 w μ)) +
          (fun w => ∑ μ, hsMatInner (y.val.1 w μ) (z.val.1 w μ)) := by
      ext w; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      unfold hsMatInner
      simp only [Matrix.add_apply, map_add, add_mul, Complex.add_re, Finset.sum_add_distrib]
    rw [heq]
    exact integral_add (field1FormL2Integrand_integrable x.val.2.1 z.val.2.1)
      (field1FormL2Integrand_integrable y.val.2.1 z.val.2.1)
  smul_left x y c := by
    change field1FormL2Inner (c • x.val.1) y.val.1 = c * field1FormL2Inner x.val.1 y.val.1
    unfold field1FormL2Inner
    have heq : (fun w : EuclidSpacetime4 => ∑ μ : Fin 4, hsMatInner ((c • x.val.1) w μ) (y.val.1 w μ)) =
        fun w => c * ∑ μ : Fin 4, hsMatInner (x.val.1 w μ) (y.val.1 w μ) := by
      ext w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      unfold hsMatInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, mul_assoc]
    rw [heq, integral_const_mul]

@[instance_reducible]
noncomputable def innerCore (N D : ℕ) : InnerProductSpace.Core ℝ (YMTransverseSpace N D) :=
  { preInnerCore N D with
    definite := fun x hx =>
      YMTransverseSpace.ext (Subtype.ext (field1FormL2Inner_self_eq_zero_imp x.val.2.1 hx)) }

@[instance_reducible]
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (YMTransverseSpace N D) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (YMTransverseSpace N D) _ _ _ (innerCore N D)

@[instance_reducible]
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (YMTransverseSpace N D) :=
  InnerProductSpace.ofCore (preInnerCore N D)

instance instFiniteDimensional : FiniteDimensional ℝ (YMTransverseSpace N D) :=
  LinearEquiv.finiteDimensional (linearEquivSubmodule N D).symm

theorem norm_sq_eq (x : YMTransverseSpace N D) :
    ‖x‖ ^ 2 = field1FormL2Inner x.val.1 x.val.1 :=
  norm_sq_eq_re_inner (𝕜 := ℝ) x

theorem inner_eq_l2Inner (x y : YMTransverseSpace N D) :
    inner ℝ x y = field1FormL2Inner x.val.1 y.val.1 :=
  rfl

end YMTransverseSpace

/-- Polynomial×Gaussian modes of degree `D` sit inside those of degree `D'` once `D ≤ D'`,
by `polySpace_mono`. -/
theorem ymModeSpace_mono (N : ℕ) : Monotone (ymModeSpace N) := by
  intro D D' hDD'
  unfold ymModeSpace
  rw [Submodule.span_le]
  rintro _ ⟨p, μ, X, rfl⟩
  exact Submodule.subset_span ⟨⟨p.1, polySpace_mono hDD' p.2⟩, μ, X, rfl⟩

/-- The transverse condition is the same divergence on `ℝ⁴`, so it is inherited by the
larger polynomial degree. -/
theorem ymTransverseSubmodule_mono (N : ℕ) : Monotone (ymTransverseSubmodule N) := by
  intro D D' hDD' A hA
  exact ⟨ymModeSpace_mono N hDD' hA.1, hA.2⟩

/-- Underlying map of `ymTransverseIncl`. Reducible so the `L²` identities stay
definitional at the transparency used to check the linear-isometry proofs. -/
@[reducible]
noncomputable def ymTransverseInclToFun {N D D' : ℕ} (hDD' : D ≤ D')
    (A : YMTransverseSpace N D) : YMTransverseSpace N D' :=
  ⟨⟨A.val.1, ymTransverseSubmodule_mono N hDD' A.val.2⟩⟩

@[simp] theorem ymTransverseInclToFun_val {N D D' : ℕ} (hDD' : D ≤ D')
    (A : YMTransverseSpace N D) :
    (ymTransverseInclToFun hDD' A).val.1 = A.val.1 :=
  rfl

/-- Inclusion of transverse shells on a fixed `ℝ⁴`. It is a linear isometry for the
`L²(ℝ⁴)` inner product, and it does not change the underlying 1-form. -/
noncomputable def ymTransverseIncl {N D D' : ℕ} (hDD' : D ≤ D') :
    YMTransverseSpace N D →ₗᵢ[ℝ] YMTransverseSpace N D' where
  toFun := ymTransverseInclToFun hDD'
  map_add' A B := by
    refine YMTransverseSpace.ext (Subtype.ext ?_)
    change (A.val + B.val).1 =
      ((ymTransverseInclToFun hDD' A).val + (ymTransverseInclToFun hDD' B).val).1
    rw [AddSubmonoid.coe_add, AddSubmonoid.coe_add]
  map_smul' c A := by
    refine YMTransverseSpace.ext (Subtype.ext ?_)
    change (c • A.val).1 = (c • (ymTransverseInclToFun hDD' A).val).1
    rw [Submodule.coe_smul, Submodule.coe_smul]
  norm_map' A := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [YMTransverseSpace.norm_sq_eq, YMTransverseSpace.norm_sq_eq]
    rfl

@[simp] theorem ymTransverseIncl_val {N D D' : ℕ} (hDD' : D ≤ D')
    (A : YMTransverseSpace N D) :
    (ymTransverseIncl hDD' A).val.1 = A.val.1 :=
  rfl

theorem ymTransverseIncl_l2Inner {N D D' : ℕ} (hDD' : D ≤ D')
    (A B : YMTransverseSpace N D) :
    field1FormL2Inner (ymTransverseIncl hDD' A).val.1 (ymTransverseIncl hDD' B).val.1 =
      field1FormL2Inner A.val.1 B.val.1 :=
  rfl

theorem ymTransverseIncl_inner {N D D' : ℕ} (hDD' : D ≤ D')
    (A B : YMTransverseSpace N D) :
    inner ℝ (ymTransverseIncl hDD' A) (ymTransverseIncl hDD' B) = inner ℝ A B :=
  (ymTransverseIncl hDD').inner_map_map A B

/-- Curvature is computed from the 1-form, so the inclusion leaves `ymCurvature` unchanged. -/
theorem ymCurvature_ymTransverseIncl {N D D' : ℕ} (hDD' : D ≤ D')
    (A : YMTransverseSpace N D) (μ ν : Fin 4) (x : EuclidSpacetime4) :
    ymCurvature (ymTransverseIncl hDD' A).val.1 μ ν x = ymCurvature A.val.1 μ ν x :=
  rfl

-- =====================================================================
-- 5.  Exact `O(4)` Covariant Action & Transverse Gradient Coercivity
-- =====================================================================

/-- Orthogonal matrix entries `R_{μν} = (R e_ν)_μ` of `R ∈ O(4)` on `ℝ⁴`. -/
noncomputable def o4Entry (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (μ ν : Fin 4) : ℝ :=
  R (EuclideanSpace.single ν 1) μ

theorem inner_single_right4 (v : EuclidSpacetime4) (μ : Fin 4) :
    ⟪v, EuclideanSpace.single μ (1 : ℝ)⟫ = v μ := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases μ <;> simp

theorem o4Entry_symm (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) (μ ν : Fin 4) :
    o4Entry R.symm ν μ = o4Entry R μ ν := by
  unfold o4Entry
  rw [← inner_single_right4 (R.symm _) ν, ← R.inner_map_map, R.apply_symm_apply,
    real_inner_comm, inner_single_right4]

theorem o4Entry_col_orthog (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) (ν ρ : Fin 4) :
    (∑ μ : Fin 4, o4Entry R μ ν * o4Entry R μ ρ) = if ν = ρ then 1 else 0 := by
  unfold o4Entry
  have hin : (∑ μ : Fin 4, R (EuclideanSpace.single ν 1) μ *
      R (EuclideanSpace.single ρ 1) μ) =
      ⟪R (EuclideanSpace.single ρ 1), R (EuclideanSpace.single ν 1)⟫ := by
    rw [PiLp.inner_apply]
    simp
  rw [hin, R.inner_map_map, PiLp.inner_apply, Fin.sum_univ_four]
  fin_cases ν <;> fin_cases ρ <;> simp

theorem o4Entry_row_orthog (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) (μ τ : Fin 4) :
    (∑ ν : Fin 4, o4Entry R μ ν * o4Entry R τ ν) = if μ = τ then 1 else 0 := by
  simp_rw [← o4Entry_symm R]
  exact o4Entry_col_orthog R.symm μ τ

/-- Simultaneous spacetime + Lorentz `O(4)` action `(R · A)_μ(x) = ∑_ν R_{μν} A_ν(R⁻¹ x)`. -/
noncomputable def rotField1Form {N : ℕ} (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (A : Field1Form N) : Field1Form N :=
  fun x μ => ∑ ν : Fin 4, (o4Entry R μ ν) • A (R.symm x) ν

theorem rotField1Form_add {N : ℕ} (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (A B : Field1Form N) :
    rotField1Form R (A + B) = rotField1Form R A + rotField1Form R B := by
  ext x μ a b
  simp [rotField1Form, Matrix.sum_apply, smul_add, Finset.sum_add_distrib]

theorem rotField1Form_smul {N : ℕ} (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (c : ℝ) (A : Field1Form N) :
    rotField1Form R (c • A) = c • rotField1Form R A := by
  ext x μ a b
  simp only [rotField1Form, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => by ring

theorem rotField1Form_symm_self {N : ℕ} (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (A : Field1Form N) :
    rotField1Form R.symm (rotField1Form R A) = A := by
  ext x μ a b
  simp only [rotField1Form, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
    Finset.mul_sum, R.symm_symm, R.symm_apply_apply]
  rw [Finset.sum_comm]
  have hrow : ∀ τ : Fin 4,
      (∑ ν : Fin 4, (o4Entry R.symm μ ν : ℂ) * ((o4Entry R ν τ : ℂ) * A x τ a b)) =
      if μ = τ then A x τ a b else 0 := by
    intro τ
    have hfac : (∑ ν : Fin 4, (o4Entry R.symm μ ν : ℂ) * ((o4Entry R ν τ : ℂ) * A x τ a b)) =
        ((∑ ν : Fin 4, o4Entry R ν μ * o4Entry R ν τ : ℝ) : ℂ) * A x τ a b := by
      simp_rw [o4Entry_symm R, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
    rw [hfac, o4Entry_col_orthog R μ τ]
    split_ifs <;> simp
  simp_rw [hrow]
  simp

theorem rotField1Form_self_symm {N : ℕ} (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (A : Field1Form N) :
    rotField1Form R (rotField1Form R.symm A) = A :=
  rotField1Form_symm_self R.symm A

/-- `ymModeSpace N D` is invariant under every `R ∈ O(4)`. -/
theorem rotField1Form_mem_ymModeSpace {N D : ℕ}
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    {A : Field1Form N} (hA : A ∈ ymModeSpace N D) :
    rotField1Form R A ∈ ymModeSpace N D := by
  unfold ymModeSpace at hA
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
  · rintro _ ⟨p, μ₀, X, rfl⟩
    have hpR : (fun x => p.1 (R.symm x)) ∈ polySpace D :=
      polySpace_comp_linear R.symm.toLinearMap p.2
    have hrew : rotField1Form R (mkMode1Form p.1 μ₀ X.1) =
        ∑ ν : Fin 4, (o4Entry R ν μ₀) •
          mkMode1Form (fun y => p.1 (R.symm y)) ν X.1 := by
      ext x μ a b
      simp only [rotField1Form, mkMode1Form, gaussExp_norm_preserved (1 / 2) R.symm x,
        Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply,
        Complex.real_smul]
      have hlhs : (∑ τ : Fin 4, (o4Entry R μ τ : ℂ) *
          (if τ = μ₀ then (p.1 (R.symm x) * gaussExp (1 / 2) x) • X.1 else 0) a b) =
          (o4Entry R μ μ₀ : ℂ) * ((p.1 (R.symm x) * gaussHalf x) • X.1) a b := by
        have hpt : ∀ τ : Fin 4, (o4Entry R μ τ : ℂ) *
            (if τ = μ₀ then (p.1 (R.symm x) * gaussExp (1 / 2) x) • X.1 else 0) a b =
            if τ = μ₀ then (o4Entry R μ μ₀ : ℂ) *
              ((p.1 (R.symm x) * gaussHalf x) • X.1) a b else 0 := by
          intro τ
          by_cases h : τ = μ₀
          · subst h; simp [gaussHalf]
          · simp [h]
        simp_rw [hpt]
        simp
      have hrhs : (∑ ν : Fin 4, (o4Entry R ν μ₀ : ℂ) *
          (if μ = ν then (p.1 (R.symm x) * gaussHalf x : ℝ) • X.1 else 0) a b) =
          (o4Entry R μ μ₀ : ℂ) * ((p.1 (R.symm x) * gaussHalf x) • X.1) a b := by
        have hpt : ∀ ν : Fin 4, (o4Entry R ν μ₀ : ℂ) *
            (if μ = ν then (p.1 (R.symm x) * gaussHalf x : ℝ) • X.1 else 0) a b =
            if ν = μ then (o4Entry R μ μ₀ : ℂ) *
              ((p.1 (R.symm x) * gaussHalf x) • X.1) a b else 0 := by
          intro ν
          by_cases h : μ = ν
          · subst h; simp
          · have h' : ¬ ν = μ := Ne.symm h
            simp [h, h']
        simp_rw [hpt]
        simp
      rw [hlhs, hrhs]
    rw [hrew]
    refine Submodule.sum_mem (ymModeSpace N D) fun ν _ => ?_
    exact (ymModeSpace N D).smul_mem _ (mkMode1Form_mem_ymModeSpace hpR ν X.2)
  · have hz : rotField1Form R (0 : Field1Form N) = 0 := by
      ext x μ a b; simp [rotField1Form, Matrix.sum_apply]
    rw [hz]; exact (ymModeSpace N D).zero_mem
  · intro B C _ _ hB hC
    rw [rotField1Form_add]; exact (ymModeSpace N D).add_mem hB hC
  · intro c B _ hB
    rw [rotField1Form_smul]; exact (ymModeSpace N D).smul_mem c hB

/-- `O(4)` chain rule for `matPartialDeriv`: `∂_μ(F ∘ R⁻¹)(x) = ∑_ρ R_{μρ} (∂_ρ F)(R⁻¹ x)`. -/
theorem matPartialDeriv_comp_symm {N D : ℕ}
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    {A : Field1Form N} (hA : A ∈ ymModeSpace N D) (μ σ : Fin 4) (x : EuclidSpacetime4) :
    matPartialDeriv μ (fun y => A (R.symm y) σ) x =
      ∑ ρ : Fin 4, (o4Entry R μ ρ) • matPartialDeriv ρ (fun z => A z σ) (R.symm x) := by
  ext a b
  simp only [matPartialDeriv, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
  have hdiff : DifferentiableAt ℝ (fun z => A z σ a b) (R.symm x) :=
    mem_ymModeSpace_differentiable hA σ a b (R.symm x)
  let L : EuclidSpacetime4 →L[ℝ] EuclidSpacetime4 := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt (fun y => A (L y) σ a b)
      ((fderiv ℝ (fun z => A z σ a b) (L x)).comp L) x :=
    hdiff.hasFDerivAt.comp x L.hasFDerivAt
  have hf := congrArg (fun M => M (EuclideanSpace.single μ 1)) hcomp.fderiv
  dsimp only [L] at hf
  change fderiv ℝ (fun y => A (R.symm.toContinuousLinearEquiv.toContinuousLinearMap y) σ a b) x
    (EuclideanSpace.single μ 1) = _
  rw [hf, ContinuousLinearMap.comp_apply]
  have hv : R.symm.toContinuousLinearEquiv.toContinuousLinearMap (EuclideanSpace.single μ 1) =
      ∑ ρ : Fin 4, (o4Entry R μ ρ) • EuclideanSpace.single ρ 1 := by
    change R.symm (EuclideanSpace.single μ 1) = _
    ext τ
    have hrhs : (∑ ρ : Fin 4, (o4Entry R μ ρ) • EuclideanSpace.single ρ (1 : ℝ)) τ =
        o4Entry R μ τ := by
      rw [Fin.sum_univ_four]
      fin_cases τ <;> simp
    rw [hrhs, ← o4Entry_symm R μ τ]
    rfl
  rw [hv, map_sum]
  simp [Complex.real_smul]

/-- Continuum divergence is `O(4)`-scalar: `div(R · A)(x) = div(A)(R⁻¹ x)`. -/
theorem field1FormDiv_rotField1Form {N D : ℕ}
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    {A : Field1Form N} (hA : A ∈ ymModeSpace N D) (x : EuclidSpacetime4) :
    field1FormDiv (rotField1Form R A) x = field1FormDiv A (R.symm x) := by
  unfold field1FormDiv
  have hterm : ∀ μ : Fin 4,
      matPartialDeriv μ (fun y => rotField1Form R A y μ) x =
        ∑ ν : Fin 4, ∑ ρ : Fin 4, (o4Entry R μ ν * o4Entry R μ ρ) •
          matPartialDeriv ρ (fun z => A z ν) (R.symm x) := by
    intro μ
    ext a b
    unfold matPartialDeriv rotField1Form
    have hd : ∀ ν ∈ (Finset.univ : Finset (Fin 4)),
        DifferentiableAt ℝ (fun y => (o4Entry R μ ν) • A (R.symm y) ν a b) x := by
      intro ν _
      have hd0 : DifferentiableAt ℝ (fun y => A (R.symm y) ν a b) x :=
        (mem_ymModeSpace_differentiable hA ν a b (R.symm x)).comp x
          R.symm.toContinuousLinearEquiv.differentiableAt
      exact hd0.const_smul (o4Entry R μ ν)
    have hfn : (fun y => (∑ ν : Fin 4, (o4Entry R μ ν) • A (R.symm y) ν) a b) =
        fun y => ∑ ν : Fin 4, (o4Entry R μ ν) • A (R.symm y) ν a b := by
      ext y; simp [Matrix.sum_apply, Matrix.smul_apply]
    rw [hfn, fderiv_fun_sum hd]
    simp only [FunLike.coe_sum, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hd0 : DifferentiableAt ℝ (fun y => A (R.symm y) ν a b) x :=
      (mem_ymModeSpace_differentiable hA ν a b (R.symm x)).comp x
        R.symm.toContinuousLinearEquiv.differentiableAt
    rw [fderiv_fun_const_smul hd0 (o4Entry R μ ν), smul_apply]
    have hch := congrArg (fun M => M a b) (matPartialDeriv_comp_symm R hA μ ν x)
    simp only [matPartialDeriv, Matrix.sum_apply, Matrix.smul_apply] at hch
    rw [hch]
    simp only [Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    change (o4Entry R μ ν : ℂ) *
        ((o4Entry R μ ρ : ℂ) * fderiv ℝ (fun y => A y ν a b) (R.symm x) (EuclideanSpace.single ρ 1)) =
      ((o4Entry R μ ν * o4Entry R μ ρ) • matPartialDeriv ρ (fun z => A z ν) (R.symm x)) a b
    rw [Matrix.smul_apply, matPartialDeriv, Complex.real_smul, Complex.ofReal_mul]
    ring
  simp_rw [hterm]
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  have hcol : ∀ ρ : Fin 4,
      (∑ μ : Fin 4, (o4Entry R μ ν : ℂ) * (o4Entry R μ ρ : ℂ) *
        matPartialDeriv ρ (fun z => A z ν) (R.symm x) a b) =
      if ν = ρ then matPartialDeriv ρ (fun z => A z ν) (R.symm x) a b else 0 := by
    intro ρ
    rw [← Finset.sum_mul]
    have hfac : (∑ μ : Fin 4, o4Entry R μ ν * o4Entry R μ ρ : ℝ) = if ν = ρ then 1 else 0 :=
      o4Entry_col_orthog R ν ρ
    have hc : (((∑ μ : Fin 4, o4Entry R μ ν * o4Entry R μ ρ : ℝ) : ℂ)) *
        matPartialDeriv ρ (fun z => A z ν) (R.symm x) a b =
        if ν = ρ then matPartialDeriv ρ (fun z => A z ν) (R.symm x) a b else 0 := by
      rw [hfac]; split_ifs <;> simp
    have hsum_cast : (∑ μ : Fin 4, (o4Entry R μ ν : ℂ) * (o4Entry R μ ρ : ℂ)) =
        ((∑ μ : Fin 4, o4Entry R μ ν * o4Entry R μ ρ : ℝ) : ℂ) := by
      simp [Complex.ofReal_sum]
    rw [hsum_cast]
    exact hc
  simp_rw [hcol]
  simp

theorem rotField1Form_mem_transverse {N D : ℕ}
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    {A : Field1Form N} (hA : A ∈ ymTransverseSubmodule N D) :
    rotField1Form R A ∈ ymTransverseSubmodule N D :=
  ⟨rotField1Form_mem_ymModeSpace R hA.1, fun x => by
    rw [field1FormDiv_rotField1Form R hA.1 x, hA.2 (R.symm x)]⟩

/-- Pointwise `O(4)` orthogonal invariance of `∑_μ hsNormSq (∑_ν R_{μν} V_ν)`. -/
theorem sum_hsNormSq_o4_vec {N : ℕ} (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (V : Fin 4 → Matrix (Fin N) (Fin N) ℂ) :
    (∑ μ : Fin 4, hsNormSq (∑ ν : Fin 4, (o4Entry R μ ν) • V ν)) =
      ∑ ν : Fin 4, hsNormSq (V ν) := by
  simp_rw [← hsMatInner_self]
  unfold hsMatInner
  calc
    (∑ μ : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
        ((starRingEnd ℂ) ((∑ ν : Fin 4, (o4Entry R μ ν) • V ν) a b) *
          (∑ ρ : Fin 4, (o4Entry R μ ρ) • V ρ) a b).re)
      = ∑ a : Fin N, ∑ b : Fin N, ∑ ν : Fin 4, ∑ ρ : Fin 4,
          (∑ μ : Fin 4, o4Entry R μ ν * o4Entry R μ ρ) *
            ((starRingEnd ℂ) (V ν a b) * V ρ a b).re := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hpt : ∀ μ : Fin 4,
              ((starRingEnd ℂ) ((∑ ν : Fin 4, (o4Entry R μ ν) • V ν) a b) *
                (∑ ρ : Fin 4, (o4Entry R μ ρ) • V ρ) a b).re =
              ∑ ν : Fin 4, ∑ ρ : Fin 4, (o4Entry R μ ν * o4Entry R μ ρ) *
                ((starRingEnd ℂ) (V ν a b) * V ρ a b).re := by
            intro μ
            simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, map_sum,
              map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => ?_
            have hmul : (o4Entry R μ ν : ℂ) * (starRingEnd ℂ) (V ν a b) *
                ((o4Entry R μ ρ : ℂ) * V ρ a b) =
                ((o4Entry R μ ν * o4Entry R μ ρ : ℝ) : ℂ) *
                  ((starRingEnd ℂ) (V ν a b) * V ρ a b) := by push_cast; ring
            rw [hmul, Complex.re_ofReal_mul]
          simp_rw [hpt]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ a : Fin N, ∑ b : Fin N, ∑ ν : Fin 4, ((starRingEnd ℂ) (V ν a b) * V ν a b).re := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          refine Finset.sum_congr rfl fun ν _ => ?_
          simp_rw [o4Entry_col_orthog R, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
          simp
    _ = ∑ ν : Fin 4, ∑ a : Fin N, ∑ b : Fin N, ((starRingEnd ℂ) (V ν a b) * V ν a b).re := by
          conv_lhs =>
            arg 2; ext a
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]

/-- Exact `O(4)` linear isometry equivalence on the continuum transverse mode space `V_D^⊥`. -/
noncomputable def rotTransverse (N D : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) :
    YMTransverseSpace N D ≃ₗᵢ[ℝ] YMTransverseSpace N D where
  toFun x := ⟨⟨rotField1Form R x.val.1, rotField1Form_mem_transverse R x.val.2⟩⟩
  invFun x := ⟨⟨rotField1Form R.symm x.val.1, rotField1Form_mem_transverse R.symm x.val.2⟩⟩
  left_inv x := YMTransverseSpace.ext (Subtype.ext (rotField1Form_symm_self R x.val.1))
  right_inv x := YMTransverseSpace.ext (Subtype.ext (rotField1Form_self_symm R x.val.1))
  map_add' x y := YMTransverseSpace.ext (Subtype.ext (rotField1Form_add R x.val.1 y.val.1))
  map_smul' c x := YMTransverseSpace.ext (Subtype.ext (rotField1Form_smul R c x.val.1))
  norm_map' x := by
    let rx : YMTransverseSpace N D :=
      ⟨⟨rotField1Form R x.val.1, rotField1Form_mem_transverse R x.val.2⟩⟩
    change ‖rx‖ = ‖x‖
    have hsq : ‖rx‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [YMTransverseSpace.norm_sq_eq, YMTransverseSpace.norm_sq_eq]
      unfold field1FormL2Inner
      simp_rw [hsMatInner_self]
      dsimp only [rx]
      have hpt : (fun z : EuclidSpacetime4 =>
          ∑ μ : Fin 4, hsNormSq (rotField1Form R x.val.1 z μ)) =
          fun z => ∑ ν : Fin 4, hsNormSq (x.val.1 (R.symm z) ν) :=
        funext fun z => sum_hsNormSq_o4_vec R (fun ν => x.val.1 (R.symm z) ν)
      rw [hpt]
      exact R.symm.measurePreserving.integral_comp
        R.symm.toHomeomorph.measurableEmbedding
        (fun y => ∑ ν : Fin 4, hsNormSq (x.val.1 y ν))
    nlinarith [norm_nonneg rx, norm_nonneg x]

private theorem suLieBracket_finset_sum {N : ℕ} {ι₁ ι₂ : Type*}
    (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (c₁ : ι₁ → ℝ) (c₂ : ι₂ → ℝ)
    (X : ι₁ → Matrix (Fin N) (Fin N) ℂ) (Y : ι₂ → Matrix (Fin N) (Fin N) ℂ) :
    suLieBracket (∑ i ∈ s₁, c₁ i • X i) (∑ j ∈ s₂, c₂ j • Y j) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, (c₁ i * c₂ j) • suLieBracket (X i) (Y j) := by
  classical
  induction s₁ using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    unfold suLieBracket
    rw [zero_mul, mul_zero, sub_self]
  | insert a t₁ hat₁ ih₁ =>
    rw [Finset.sum_insert hat₁, Finset.sum_insert hat₁, suLieBracket_add_left, ih₁]
    congr 1
    clear ih₁ hat₁ t₁
    induction s₂ using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      unfold suLieBracket
      rw [zero_mul, mul_zero, sub_self]
    | insert b t₂ hbt₂ ih₂ =>
      rw [Finset.sum_insert hbt₂, Finset.sum_insert hbt₂, suLieBracket_add_right, ih₂,
        suLieBracket_smul_left, suLieBracket_smul_right, smul_smul]

/-- **Tensorial `O(4)` Covariance of Non-Abelian `ymCurvature`**:
    `F_{μν}(R · A)(x) = ∑_{ρ,σ} R_{μρ} R_{νσ} F_{ρσ}(A)(R⁻¹ x)`. -/
theorem ymCurvature_rotField1Form {N D : ℕ}
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    {A : Field1Form N} (hA : A ∈ ymModeSpace N D) (μ ν : Fin 4) (x : EuclidSpacetime4) :
    ymCurvature (rotField1Form R A) μ ν x =
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (o4Entry R μ ρ * o4Entry R ν σ) • ymCurvature A ρ σ (R.symm x) := by
  have hderiv : ∀ τ₁ τ₂ : Fin 4,
      matPartialDeriv τ₁ (fun y => rotField1Form R A y τ₂) x =
        ∑ ρ : Fin 4, ∑ σ : Fin 4,
          (o4Entry R τ₁ ρ * o4Entry R τ₂ σ) •
            matPartialDeriv ρ (fun z => A z σ) (R.symm x) := by
    intro τ₁ τ₂
    ext a b
    unfold matPartialDeriv rotField1Form
    have hd : ∀ σ ∈ (Finset.univ : Finset (Fin 4)),
        DifferentiableAt ℝ (fun y => (o4Entry R τ₂ σ) • A (R.symm y) σ a b) x := by
      intro σ _
      have hd0 : DifferentiableAt ℝ (fun y => A (R.symm y) σ a b) x :=
        (mem_ymModeSpace_differentiable hA σ a b (R.symm x)).comp x
          R.symm.toContinuousLinearEquiv.differentiableAt
      exact hd0.const_smul (o4Entry R τ₂ σ)
    have hfn : (fun y => (∑ σ : Fin 4, (o4Entry R τ₂ σ) • A (R.symm y) σ) a b) =
        fun y => ∑ σ : Fin 4, (o4Entry R τ₂ σ) • A (R.symm y) σ a b := by
      ext y; simp [Matrix.sum_apply, Matrix.smul_apply]
    rw [hfn, fderiv_fun_sum hd]
    simp only [FunLike.coe_sum, Finset.sum_apply, Matrix.sum_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hd0 : DifferentiableAt ℝ (fun y => A (R.symm y) σ a b) x :=
      (mem_ymModeSpace_differentiable hA σ a b (R.symm x)).comp x
        R.symm.toContinuousLinearEquiv.differentiableAt
    rw [fderiv_fun_const_smul hd0 (o4Entry R τ₂ σ), smul_apply]
    have hch := congrArg (fun M => M a b) (matPartialDeriv_comp_symm R hA τ₁ σ x)
    simp only [matPartialDeriv, Matrix.sum_apply, Matrix.smul_apply] at hch
    rw [hch]
    simp only [Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    change (o4Entry R τ₂ σ : ℂ) *
        ((o4Entry R τ₁ ρ : ℂ) * fderiv ℝ (fun y => A y σ a b) (R.symm x) (EuclideanSpace.single ρ 1)) =
      ((o4Entry R τ₁ ρ * o4Entry R τ₂ σ) • matPartialDeriv ρ (fun z => A z σ) (R.symm x)) a b
    rw [Matrix.smul_apply, matPartialDeriv, Complex.real_smul, Complex.ofReal_mul]
    ring
  have hbrack : ymBracketTerm (rotField1Form R A) μ ν x =
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (o4Entry R μ ρ * o4Entry R ν σ) • ymBracketTerm A ρ σ (R.symm x) := by
    unfold ymBracketTerm rotField1Form
    exact suLieBracket_finset_sum Finset.univ Finset.univ
      (o4Entry R μ) (o4Entry R ν) (fun ρ => A (R.symm x) ρ) (fun σ => A (R.symm x) σ)
  unfold ymCurvature ymLinearCurl
  rw [hderiv μ ν, hderiv ν μ, hbrack]
  have hswap : (∑ ρ : Fin 4, ∑ σ : Fin 4,
      (o4Entry R ν ρ * o4Entry R μ σ) • matPartialDeriv ρ (fun z => A z σ) (R.symm x)) =
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
        (o4Entry R μ ρ * o4Entry R ν σ) • matPartialDeriv σ (fun z => A z ρ) (R.symm x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by
      rw [mul_comm]
  rw [hswap, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← smul_sub, ← smul_add]

/-- Pointwise `O(4)` invariance of `∑_{μ,ν} ‖F_{μν}(R · A)(x)‖_HS²` and `∑_{μ,ν} tr(F_{μν}²)`. -/
theorem ymCurvature_hsNormSq_and_trace_o4 {N D : ℕ}
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    {A : Field1Form N} (hA : A ∈ ymModeSpace N D) (x : EuclidSpacetime4) :
    ((∑ μ : Fin 4, ∑ ν : Fin 4, hsNormSq (ymCurvature (rotField1Form R A) μ ν x)) =
      ∑ ρ : Fin 4, ∑ σ : Fin 4, hsNormSq (ymCurvature A ρ σ (R.symm x))) ∧
    ((∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvature (rotField1Form R A) μ ν x *
          ymCurvature (rotField1Form R A) μ ν x)) =
      ∑ ρ : Fin 4, ∑ σ : Fin 4,
        Matrix.trace (ymCurvature A ρ σ (R.symm x) * ymCurvature A ρ σ (R.symm x))) := by
  have hrot := rotField1Form_mem_ymModeSpace R hA
  have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4, hsNormSq (ymCurvature (rotField1Form R A) μ ν x)) =
      ∑ ρ : Fin 4, ∑ σ : Fin 4, hsNormSq (ymCurvature A ρ σ (R.symm x)) := by
    simp_rw [ymCurvature_rotField1Form R hA]
    have hinner_step : ∀ μ : Fin 4,
        (∑ ν : Fin 4, hsNormSq (∑ ρ : Fin 4, ∑ σ : Fin 4,
          (o4Entry R μ ρ * o4Entry R ν σ) • ymCurvature A ρ σ (R.symm x))) =
        ∑ σ : Fin 4, hsNormSq (∑ ρ : Fin 4, (o4Entry R μ ρ) • ymCurvature A ρ σ (R.symm x)) := by
      intro μ
      have hswap : ∀ ν : Fin 4,
          (∑ ρ : Fin 4, ∑ σ : Fin 4,
            (o4Entry R μ ρ * o4Entry R ν σ) • ymCurvature A ρ σ (R.symm x)) =
          ∑ σ : Fin 4, (o4Entry R ν σ) •
            (∑ ρ : Fin 4, (o4Entry R μ ρ) • ymCurvature A ρ σ (R.symm x)) := by
        intro ν
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ρ _ => by rw [smul_smul, mul_comm]
      simp_rw [hswap]
      exact sum_hsNormSq_o4_vec R _
    simp_rw [hinner_step]
    rw [Finset.sum_comm]
    calc
      (∑ σ : Fin 4, ∑ μ : Fin 4, hsNormSq (∑ ρ : Fin 4, (o4Entry R μ ρ) • ymCurvature A ρ σ (R.symm x)))
          = ∑ σ : Fin 4, ∑ ρ : Fin 4, hsNormSq (ymCurvature A ρ σ (R.symm x)) :=
            Finset.sum_congr rfl fun σ _ => sum_hsNormSq_o4_vec R _
      _ = ∑ ρ : Fin 4, ∑ σ : Fin 4, hsNormSq (ymCurvature A ρ σ (R.symm x)) :=
            Finset.sum_comm
  refine ⟨h1, ?_⟩
  have htr1 : ∀ μ ν : Fin 4,
      Matrix.trace (ymCurvature (rotField1Form R A) μ ν x *
        ymCurvature (rotField1Form R A) μ ν x) =
      -(hsNormSq (ymCurvature (rotField1Form R A) μ ν x) : ℂ) :=
    fun μ ν => su_trace_sq_eq_neg_hsNormSq (ymCurvature_mem_su hrot μ ν x).1
  have htr2 : ∀ ρ σ : Fin 4,
      Matrix.trace (ymCurvature A ρ σ (R.symm x) * ymCurvature A ρ σ (R.symm x)) =
      -(hsNormSq (ymCurvature A ρ σ (R.symm x)) : ℂ) :=
    fun ρ σ => su_trace_sq_eq_neg_hsNormSq (ymCurvature_mem_su hA ρ σ (R.symm x)).1
  simp_rw [htr1, htr2, Finset.sum_neg_distrib, ← Complex.ofReal_sum, h1]

-- =====================================================================
-- 6.  Strict Non-Abelian Coercivity & Scale-Free Truncation Sequence
-- =====================================================================

/-- Scalar divergence-free curl-gradient identity on `ℝ⁴`:
    `∫ ∑_{μ,ν} (∂_μ f_ν - ∂_ν f_μ)² = 2 ∫ ∑_{μ,ν} (∂_μ f_ν)²` whenever `∑_μ ∂_μ f_μ = 0`. -/
theorem scalar_curl_energy_eq_two_grad {D : ℕ} (p : Fin 4 → EuclidSpacetime4 → ℝ)
    (hp : ∀ ν : Fin 4, p ν ∈ polySpace D)
    (hdiv : ∀ x : EuclidSpacetime4,
      (∑ μ : Fin 4, fderiv ℝ (fun y => p μ y * gaussHalf y) x (EuclideanSpace.single μ 1)) = 0) :
    (∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (fderiv ℝ (fun y => p ν y * gaussHalf y) x (EuclideanSpace.single μ 1) -
        fderiv ℝ (fun y => p μ y * gaussHalf y) x (EuclideanSpace.single ν 1)) ^ 2) =
    2 * ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      (fderiv ℝ (fun y => p ν y * gaussHalf y) x (EuclideanSpace.single μ 1)) ^ 2 := by
  let f : Fin 4 → EuclidSpacetime4 → ℝ := fun ν y => p ν y * gaussHalf y
  let pd : Fin 4 → Fin 4 → EuclidSpacetime4 → ℝ :=
    fun μ ν x => fderiv ℝ (f ν) x (EuclideanSpace.single μ 1)
  have hq : ∀ μ ν : Fin 4, ∃ q ∈ polySpace (D + 1),
      ∀ x : EuclidSpacetime4, pd μ ν x = q x * gaussHalf x := by
    intro μ ν
    let q : EuclidSpacetime4 → ℝ :=
      fun x => fderiv ℝ (p ν) x (EuclideanSpace.single μ 1) - x μ * p ν x
    have hqm : q ∈ polySpace (D + 1) := by
      have h1 := polySpace_le_succ D (polySpace_pderiv_mem μ (hp ν))
      have h2 := (polySpace (D + 1)).neg_mem (mulCoord_mem_polySpace_succ μ (hp ν))
      have heq : q = (fun x => fderiv ℝ (p ν) x (EuclideanSpace.single μ 1)) +
          -(fun x => x μ * p ν x) := by
        ext x; simp [q, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
      rw [heq]; exact (polySpace (D + 1)).add_mem h1 h2
    refine ⟨q, hqm, fun x => ?_⟩
    have h := fderiv_poly_mul_gaussExp (hp ν) (1 / 2) μ x
    dsimp [pd, f, q]; linarith
  have hint_prod : ∀ μ₁ ν₁ μ₂ ν₂ : Fin 4,
      Integrable (fun x : EuclidSpacetime4 => pd μ₁ ν₁ x * pd μ₂ ν₂ x) := by
    intro μ₁ ν₁ μ₂ ν₂
    obtain ⟨q₁, hq₁, heq₁⟩ := hq μ₁ ν₁
    obtain ⟨q₂, hq₂, heq₂⟩ := hq μ₂ ν₂
    have heq : (fun x : EuclidSpacetime4 => pd μ₁ ν₁ x * pd μ₂ ν₂ x) =
        fun x => (q₁ x * q₂ x) * gaussExp 1 x := by
      ext x; rw [heq₁ x, heq₂ x, ← gaussHalf_mul_self x]; ring
    rw [heq]
    exact integrable_poly_mul_gaussExp (polySpace_mul_mem hq₁ hq₂) one_pos
  have hcross_swap : ∀ μ ν : Fin 4,
      (∫ x : EuclidSpacetime4, pd μ ν x * pd ν μ x) =
      ∫ x : EuclidSpacetime4, pd ν ν x * pd μ μ x := by
    intro μ ν
    obtain ⟨qμ, hqμ, heqμ⟩ := hq ν μ
    obtain ⟨qν, hqν, heqν⟩ := hq ν ν
    have hstep1 : (∫ x : EuclidSpacetime4, pd μ ν x * pd ν μ x) =
        -(∫ x : EuclidSpacetime4, f ν x *
          fderiv ℝ (pd ν μ) x (EuclideanSpace.single μ 1)) := by
      have heq_pd : pd ν μ = fun y => qμ y * gaussHalf y := by ext y; exact heqμ y
      have hlhs : (fun x : EuclidSpacetime4 => pd μ ν x * pd ν μ x) =
          fun x => fderiv ℝ (f ν) x (EuclideanSpace.single μ 1) * (qμ x * gaussHalf x) := by
        ext x; rw [heqμ x]
      rw [hlhs, integral_pderiv_mul_polyGauss (hp ν) hqμ μ, ← heq_pd]
    have hcomm : ∀ x : EuclidSpacetime4,
        fderiv ℝ (pd ν μ) x (EuclideanSpace.single μ 1) =
        fderiv ℝ (pd μ μ) x (EuclideanSpace.single ν 1) :=
      fun x => polyGauss_pderiv_comm (hp μ) μ ν x
    obtain ⟨qμμ, hqμμ, heqμμ⟩ := hq μ μ
    have hstep2 : (∫ x : EuclidSpacetime4, pd ν ν x * pd μ μ x) =
        -(∫ x : EuclidSpacetime4, f ν x *
          fderiv ℝ (pd μ μ) x (EuclideanSpace.single ν 1)) := by
      have heq_pd : pd μ μ = fun y => qμμ y * gaussHalf y := by ext y; exact heqμμ y
      have hlhs : (fun x : EuclidSpacetime4 => pd ν ν x * pd μ μ x) =
          fun x => fderiv ℝ (f ν) x (EuclideanSpace.single ν 1) * (qμμ x * gaussHalf x) := by
        ext x; rw [heqμμ x]
      rw [hlhs, integral_pderiv_mul_polyGauss (hp ν) hqμμ ν, ← heq_pd]
    rw [hstep1, hstep2]
    simp_rw [hcomm]
  have hcross_zero : (∑ μ : Fin 4, ∑ ν : Fin 4, ∫ x : EuclidSpacetime4, pd μ ν x * pd ν μ x) = 0 := by
    have hsw : (∑ μ : Fin 4, ∑ ν : Fin 4, ∫ x : EuclidSpacetime4, pd μ ν x * pd ν μ x) =
        ∑ μ : Fin 4, ∑ ν : Fin 4, ∫ x : EuclidSpacetime4, pd ν ν x * pd μ μ x :=
      Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => hcross_swap μ ν
    rw [hsw]
    have hpull1 : (∑ μ : Fin 4, ∑ ν : Fin 4, ∫ x : EuclidSpacetime4, pd ν ν x * pd μ μ x) =
        ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4, pd ν ν x * pd μ μ x := by
      rw [integral_finset_sum_zm Finset.univ _ fun μ _ =>
        integrable_finset_sum_zm Finset.univ _ fun ν _ => hint_prod ν ν μ μ]
      refine Finset.sum_congr rfl fun μ _ => ?_
      exact (integral_finset_sum_zm Finset.univ _ fun ν _ => hint_prod ν ν μ μ).symm
    rw [hpull1]
    have hsq_zero : (fun x : EuclidSpacetime4 => ∑ μ : Fin 4, ∑ ν : Fin 4, pd ν ν x * pd μ μ x) = 0 := by
      ext x
      have hfac : (∑ μ : Fin 4, ∑ ν : Fin 4, pd ν ν x * pd μ μ x) =
          (∑ ν : Fin 4, pd ν ν x) * (∑ μ : Fin 4, pd μ μ x) := by
        rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => (Finset.mul_sum _ _ _).symm
      rw [hfac, hdiv x]
      simp
    rw [hsq_zero]
    simp
  have hpt : (fun x : EuclidSpacetime4 => ∑ μ : Fin 4, ∑ ν : Fin 4, (pd μ ν x - pd ν μ x) ^ 2) =
      fun x => 2 * (∑ μ : Fin 4, ∑ ν : Fin 4, (pd μ ν x) ^ 2) -
        2 * (∑ μ : Fin 4, ∑ ν : Fin 4, pd μ ν x * pd ν μ x) := by
    ext x
    simp only [Fin.sum_univ_four]
    ring
  change (∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4, (pd μ ν x - pd ν μ x) ^ 2) =
    2 * ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4, (pd μ ν x) ^ 2
  have hint_sq : Integrable (fun x : EuclidSpacetime4 =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, (pd μ ν x) ^ 2) := by
    refine integrable_finset_sum_zm Finset.univ _ fun μ _ =>
      integrable_finset_sum_zm Finset.univ _ fun ν _ => ?_
    simpa [sq] using hint_prod μ ν μ ν
  have hint_cr : Integrable (fun x : EuclidSpacetime4 =>
      ∑ μ : Fin 4, ∑ ν : Fin 4, pd μ ν x * pd ν μ x) :=
    integrable_finset_sum_zm Finset.univ _ fun μ _ =>
      integrable_finset_sum_zm Finset.univ _ fun ν _ => hint_prod μ ν ν μ
  have hint_cr_val : (∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4, pd μ ν x * pd ν μ x) = 0 := by
    rw [integral_finset_sum_zm Finset.univ _ fun μ _ =>
      integrable_finset_sum_zm Finset.univ _ fun ν _ => hint_prod μ ν ν μ]
    have hin : ∀ μ : Fin 4,
        (∫ x : EuclidSpacetime4, ∑ ν : Fin 4, pd μ ν x * pd ν μ x) =
        ∑ ν : Fin 4, ∫ x : EuclidSpacetime4, pd μ ν x * pd ν μ x :=
      fun μ => integral_finset_sum_zm Finset.univ _ fun ν _ => hint_prod μ ν ν μ
    simp_rw [hin]
    exact hcross_zero
  rw [hpt, integral_sub (hint_sq.const_mul 2) (hint_cr.const_mul 2),
    integral_const_mul, integral_const_mul, hint_cr_val]
  ring

/-- **Exact Continuum Curl-Gradient Identity & Zero-Mode Absence on `YMTransverseSpace N D`**:
    On `V_D^⊥` (`∂^μ A_μ = 0`), `∫ ∑_{μ,ν} ‖∂_μ A_ν - ∂_ν A_μ‖_HS² = 2 ∫ ∑_{μ,ν} ‖∂_μ A_ν‖_HS²`,
    and `ymLinearCurl A = 0 ⇒ A = 0`! -/
theorem ymLinearCurl_eq_zero_imp {N D : ℕ} {A : YMTransverseSpace N D}
    (hcurl : ∀ (x : EuclidSpacetime4) (μ ν : Fin 4), ymLinearCurl A.val.1 μ ν x = 0) :
    A = 0 := by
  obtain ⟨_, hp⟩ := mem_ymModeSpace_struct A.val.2.1
  have hdiv := A.val.2.2
  have hentry0 : ∀ (ν : Fin 4) (a b : Fin N) (x : EuclidSpacetime4), A.val.1 x ν a b = 0 := by
    intro ν₀ a b
    -- Extract real & imaginary polynomial components across all 4 Lorentz indices
    let pr : Fin 4 → EuclidSpacetime4 → ℝ := fun τ => (hp τ a b).1.choose
    let pi : Fin 4 → EuclidSpacetime4 → ℝ := fun τ => (hp τ a b).2.choose
    have hpr : ∀ τ : Fin 4, pr τ ∈ polySpace D := fun τ => (hp τ a b).1.choose_spec.1
    have hpi : ∀ τ : Fin 4, pi τ ∈ polySpace D := fun τ => (hp τ a b).2.choose_spec.1
    have hr_eq : ∀ (τ : Fin 4) (x : EuclidSpacetime4),
        (A.val.1 x τ a b).re = pr τ x * gaussHalf x := fun τ => (hp τ a b).1.choose_spec.2
    have hi_eq : ∀ (τ : Fin 4) (x : EuclidSpacetime4),
        (A.val.1 x τ a b).im = pi τ x * gaussHalf x := fun τ => (hp τ a b).2.choose_spec.2
    have hpderiv_re_im : ∀ (μ τ : Fin 4) (x : EuclidSpacetime4),
        (matPartialDeriv μ (fun y => A.val.1 y τ) x a b).re =
          fderiv ℝ (fun y => pr τ y * gaussHalf y) x (EuclideanSpace.single μ 1) ∧
        (matPartialDeriv μ (fun y => A.val.1 y τ) x a b).im =
          fderiv ℝ (fun y => pi τ y * gaussHalf y) x (EuclideanSpace.single μ 1) := by
      intro μ τ x
      have hur : Differentiable ℝ (fun y => pr τ y * gaussHalf y) :=
        ((polySpace_contDiff (hpr τ)).mul (gaussExp_contDiff (1 / 2))).differentiable (by decide)
      have hui : Differentiable ℝ (fun y => pi τ y * gaussHalf y) :=
        ((polySpace_contDiff (hpi τ)).mul (gaussExp_contDiff (1 / 2))).differentiable (by decide)
      have hz : ∀ y, A.val.1 y τ a b = ((pr τ y * gaussHalf y : ℝ) : ℂ) +
          ((pi τ y * gaussHalf y : ℝ) : ℂ) * Complex.I := by
        intro y; rw [← hr_eq τ y, ← hi_eq τ y]; exact (Complex.re_add_im _).symm
      have hfd := fderiv_complex_of_re_im hur hui hz x (EuclideanSpace.single μ 1)
      unfold matPartialDeriv
      rw [hfd]
      simp
    have hdiv_r : ∀ x : EuclidSpacetime4,
        (∑ μ : Fin 4, fderiv ℝ (fun y => pr μ y * gaussHalf y) x (EuclideanSpace.single μ 1)) = 0 := by
      intro x
      have hd0 := congrArg (fun M => (M a b).re) (hdiv x)
      simp only [field1FormDiv, Matrix.sum_apply, Complex.re_sum, Matrix.zero_apply,
        Complex.zero_re] at hd0
      have hrew : (∑ μ : Fin 4,
          fderiv ℝ (fun y => pr μ y * gaussHalf y) x (EuclideanSpace.single μ 1)) =
          ∑ μ : Fin 4, (matPartialDeriv μ (fun y => A.val.1 y μ) x a b).re :=
        Finset.sum_congr rfl fun μ _ => ((hpderiv_re_im μ μ x).1).symm
      rw [hrew, hd0]
    have hdiv_i : ∀ x : EuclidSpacetime4,
        (∑ μ : Fin 4, fderiv ℝ (fun y => pi μ y * gaussHalf y) x (EuclideanSpace.single μ 1)) = 0 := by
      intro x
      have hd0 := congrArg (fun M => (M a b).im) (hdiv x)
      simp only [field1FormDiv, Matrix.sum_apply, Complex.im_sum, Matrix.zero_apply,
        Complex.zero_im] at hd0
      have hrew : (∑ μ : Fin 4,
          fderiv ℝ (fun y => pi μ y * gaussHalf y) x (EuclideanSpace.single μ 1)) =
          ∑ μ : Fin 4, (matPartialDeriv μ (fun y => A.val.1 y μ) x a b).im :=
        Finset.sum_congr rfl fun μ _ => ((hpderiv_re_im μ μ x).2).symm
      rw [hrew, hd0]
    have hcurl_r0 : ∀ (x : EuclidSpacetime4) (μ ν : Fin 4),
        fderiv ℝ (fun y => pr ν y * gaussHalf y) x (EuclideanSpace.single μ 1) -
          fderiv ℝ (fun y => pr μ y * gaussHalf y) x (EuclideanSpace.single ν 1) = 0 := by
      intro x μ ν
      have hc0 := congrArg (fun M => (M a b).re) (hcurl x μ ν)
      simp only [ymLinearCurl, Matrix.sub_apply, Complex.sub_re, Matrix.zero_apply,
        Complex.zero_re, (hpderiv_re_im μ ν x).1, (hpderiv_re_im ν μ x).1] at hc0
      exact hc0
    have hcurl_i0 : ∀ (x : EuclidSpacetime4) (μ ν : Fin 4),
        fderiv ℝ (fun y => pi ν y * gaussHalf y) x (EuclideanSpace.single μ 1) -
          fderiv ℝ (fun y => pi μ y * gaussHalf y) x (EuclideanSpace.single ν 1) = 0 := by
      intro x μ ν
      have hc0 := congrArg (fun M => (M a b).im) (hcurl x μ ν)
      simp only [ymLinearCurl, Matrix.sub_apply, Complex.sub_im, Matrix.zero_apply,
        Complex.zero_im, (hpderiv_re_im μ ν x).2, (hpderiv_re_im ν μ x).2] at hc0
      exact hc0
    have hgrad_zero_of_curl : ∀ (p : Fin 4 → EuclidSpacetime4 → ℝ)
        (hp_m : ∀ τ : Fin 4, p τ ∈ polySpace D)
        (hd_0 : ∀ x, (∑ μ : Fin 4,
          fderiv ℝ (fun y => p μ y * gaussHalf y) x (EuclideanSpace.single μ 1)) = 0)
        (hc_0 : ∀ x μ ν,
          fderiv ℝ (fun y => p ν y * gaussHalf y) x (EuclideanSpace.single μ 1) -
            fderiv ℝ (fun y => p μ y * gaussHalf y) x (EuclideanSpace.single ν 1) = 0),
        p ν₀ = 0 := by
      intro p hp_m hd_0 hc_0
      have hid := scalar_curl_energy_eq_two_grad p hp_m hd_0
      simp_rw [hc_0, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, integral_zero] at hid
      have hint_zero : (∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (fderiv ℝ (fun y => p ν y * gaussHalf y) x (EuclideanSpace.single μ 1)) ^ 2) = 0 := by
        linarith
      apply polyGauss_eq_zero_of_grad_eq_zero (hp_m ν₀)
      intro μ₀ x₀
      by_contra hne0
      let G : EuclidSpacetime4 → ℝ := fun x => ∑ μ : Fin 4, ∑ ν : Fin 4,
        (fderiv ℝ (fun y => p ν y * gaussHalf y) x (EuclideanSpace.single μ 1)) ^ 2
      have hG_cont : Continuous G := by
        refine cont_finset_sum_zm Finset.univ _ fun μ _ =>
          cont_finset_sum_zm Finset.univ _ fun ν _ => ?_
        refine (?_ : Continuous (fun x : EuclidSpacetime4 =>
          fderiv ℝ (fun y => p ν y * gaussHalf y) x (EuclideanSpace.single μ 1))).pow 2
        have hfeq : (fun x : EuclidSpacetime4 =>
            fderiv ℝ (fun y => p ν y * gaussHalf y) x (EuclideanSpace.single μ 1)) =
            fun x => (fderiv ℝ (p ν) x (EuclideanSpace.single μ 1) - x μ * p ν x) * gaussHalf x := by
          ext x; have h := fderiv_poly_mul_gaussExp (hp_m ν) (1 / 2) μ x; linarith
        rw [hfeq]
        have hcd1 := (polySpace_contDiff (polySpace_pderiv_mem μ (hp_m ν))).continuous
        have hcd2 := ((EuclideanSpace.proj (𝕜 := ℝ) μ).continuous.mul
          (polySpace_contDiff (hp_m ν)).continuous)
        exact (hcd1.sub hcd2).mul (gaussExp_contDiff (1 / 2)).continuous
      have hG_int : Integrable G := by
        refine integrable_finset_sum_zm Finset.univ _ fun μ _ =>
          integrable_finset_sum_zm Finset.univ _ fun ν _ => ?_
        let q : EuclidSpacetime4 → ℝ :=
          fun x => fderiv ℝ (p ν) x (EuclideanSpace.single μ 1) - x μ * p ν x
        have hqm : q ∈ polySpace (D + 1) := by
          have h1 := polySpace_le_succ D (polySpace_pderiv_mem μ (hp_m ν))
          have h2 := (polySpace (D + 1)).neg_mem (mulCoord_mem_polySpace_succ μ (hp_m ν))
          have heq : q = (fun x => fderiv ℝ (p ν) x (EuclideanSpace.single μ 1)) +
              -(fun x => x μ * p ν x) := by
            ext x; simp [q, Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]
          rw [heq]; exact (polySpace (D + 1)).add_mem h1 h2
        have hfeq : (fun x : EuclidSpacetime4 =>
            (fderiv ℝ (fun y => p ν y * gaussHalf y) x (EuclideanSpace.single μ 1)) ^ 2) =
            fun x => (q x * q x) * gaussExp 1 x := by
          ext x
          have h := fderiv_poly_mul_gaussExp (hp_m ν) (1 / 2) μ x
          have h1 : fderiv ℝ (fun y => p ν y * gaussHalf y) x (EuclideanSpace.single μ 1) =
              q x * gaussHalf x := by dsimp [q]; linarith
          rw [h1, ← gaussHalf_mul_self x]; ring
        rw [hfeq]
        exact integrable_poly_mul_gaussExp (polySpace_mul_mem hqm hqm) one_pos
      have hG_nn : 0 ≤ G := fun x =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hG_ne : G x₀ ≠ 0 := by
        have hpos : 0 < (fderiv ℝ (fun y => p ν₀ y * gaussHalf y) x₀ (EuclideanSpace.single μ₀ 1)) ^ 2 :=
          sq_pos_of_ne_zero hne0
        have hle1 : (fderiv ℝ (fun y => p ν₀ y * gaussHalf y) x₀ (EuclideanSpace.single μ₀ 1)) ^ 2 ≤
            ∑ ν : Fin 4, (fderiv ℝ (fun y => p ν y * gaussHalf y) x₀ (EuclideanSpace.single μ₀ 1)) ^ 2 :=
          Finset.single_le_sum
            (f := fun ν : Fin 4 =>
              (fderiv ℝ (fun y => p ν y * gaussHalf y) x₀ (EuclideanSpace.single μ₀ 1)) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ ν₀)
        have hle2 : (∑ ν : Fin 4,
            (fderiv ℝ (fun y => p ν y * gaussHalf y) x₀ (EuclideanSpace.single μ₀ 1)) ^ 2) ≤ G x₀ :=
          Finset.single_le_sum
            (f := fun μ : Fin 4 => ∑ ν : Fin 4,
              (fderiv ℝ (fun y => p ν y * gaussHalf y) x₀ (EuclideanSpace.single μ 1)) ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ μ₀)
        exact ne_of_gt (lt_of_lt_of_le hpos (le_trans hle1 hle2))
      have hint_pos := integral_pos_of_integrable_nonneg_ne_zero hG_cont hG_int hG_nn hG_ne
      exact (ne_of_gt hint_pos) hint_zero
    have hpr0 := hgrad_zero_of_curl pr hpr hdiv_r hcurl_r0
    have hpi0 := hgrad_zero_of_curl pi hpi hdiv_i hcurl_i0
    intro x
    apply Complex.ext
    · rw [hr_eq ν₀ x, hpr0]; simp
    · rw [hi_eq ν₀ x, hpi0]; simp
  apply YMTransverseSpace.ext
  apply Subtype.ext
  ext x ν a b
  exact hentry0 ν a b x

/-- Compact unit-sphere coercivity for any continuous homogeneous degree-2 positive functional
    on a finite-dimensional coordinate space `EuclideanSpace ℝ ι`. -/
theorem exists_pos_homogeneous_coercive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : EuclideanSpace ℝ ι → ℝ) (hcont : Continuous Q)
    (hhom : ∀ (t : ℝ) (w : EuclideanSpace ℝ ι), Q (t • w) = t ^ 2 * Q w)
    (hpos : ∀ w : EuclideanSpace ℝ ι, w ≠ 0 → 0 < Q w) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : EuclideanSpace ℝ ι, c * ‖w‖ ^ 2 ≤ Q w := by
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    let u₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
    have hu₀ : u₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
      simp [u₀, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := ι)).norm_eq_one i₀]
    obtain ⟨u_min, hu_mem, hu_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn ⟨u₀, hu₀⟩ hcont.continuousOn
    have hu_norm : ‖u_min‖ = 1 := by simpa using hu_mem
    have hu_ne : u_min ≠ 0 := fun h0 => by simp [h0] at hu_norm
    refine ⟨Q u_min, hpos u_min hu_ne, fun w => ?_⟩
    by_cases hw : w = 0
    · subst hw
      have hQ0 : Q 0 = 0 := by simpa using hhom 0 0
      simp [hQ0]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hw_ne : ‖w‖ ≠ 0 := ne_of_gt hw_pos
      let uw : EuclideanSpace ℝ ι := (‖w‖⁻¹) • w
      have huw_mem : uw ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := by
        simp [uw, norm_smul, inv_mul_cancel₀ hw_ne]
      have hle : Q u_min ≤ Q uw := isMinOn_iff.mp hu_min uw huw_mem
      dsimp only [uw] at hle
      rw [hhom (‖w‖⁻¹) w, inv_pow] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖w‖)
      have hcancel : ‖w‖ ^ 2 * ((‖w‖ ^ 2)⁻¹ * Q w) = Q w := by
        field_simp [hw_ne]
      linarith
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨1, one_pos, fun w => ?_⟩
    have hw0 : w = 0 := by ext i; exact IsEmpty.elim this i
    subst hw0
    have hQ0 : Q 0 = 0 := by simpa using hhom 0 0
    simp [hQ0]

/-- Continuum `N × N` matrix-valued 2-form `F : ℝ⁴ → Fin 4 → Fin 4 → Mat_N(ℂ)`. -/
abbrev Field2Form (N : ℕ) := EuclidSpacetime4 → Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ

/-- Space of quadratic commutator 2-forms `[A_μ, B_ν]` (`gaussExp 1` decay). -/
noncomputable def bQuad2FormSubmodule (N D : ℕ) : Submodule ℝ (Field2Form N) :=
  let b := stdOrthonormalBasis ℝ (YMTransverseSpace N D)
  Submodule.span ℝ (Set.range fun p : Fin (Module.finrank ℝ (YMTransverseSpace N D)) ×
      Fin (Module.finrank ℝ (YMTransverseSpace N D)) =>
    (fun x μ ν => suLieBracket ((b p.1).val.1 x μ) ((b p.2).val.1 x ν) : Field2Form N))

instance bQuad2FormSubmodule_finiteDimensional (N D : ℕ) :
    FiniteDimensional ℝ (bQuad2FormSubmodule N D) := by
  unfold bQuad2FormSubmodule
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem bQuad2FormSubmodule_re_im {N D : ℕ} {B : Field2Form N}
    (hB : B ∈ bQuad2FormSubmodule N D) (μ ν : Fin 4) (a b : Fin N) :
    (∃ r_re ∈ polySpace (D + D), ∀ x, (B x μ ν a b).re = r_re x * gaussExp 1 x) ∧
    (∃ r_im ∈ polySpace (D + D), ∀ x, (B x μ ν a b).im = r_im x * gaussExp 1 x) := by
  unfold bQuad2FormSubmodule at hB
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hB
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    let eT := stdOrthonormalBasis ℝ (YMTransverseSpace N D)
    have hi := (eT i).val.2.1
    have hj := (eT j).val.2.1
    obtain ⟨_, hpi⟩ := mem_ymModeSpace_struct hi
    obtain ⟨_, hpj⟩ := mem_ymModeSpace_struct hj
    -- Each entry of `X * Y - Y * X` is a finite sum over `k : Fin N` of products of `gaussHalf` modes!
    let r_re : EuclidSpacetime4 → ℝ := fun x => ∑ k : Fin N,
      (((hpi μ a k).1.choose x * (hpj ν k b).1.choose x -
        (hpi μ a k).2.choose x * (hpj ν k b).2.choose x) -
       ((hpj ν a k).1.choose x * (hpi μ k b).1.choose x -
        (hpj ν a k).2.choose x * (hpi μ k b).2.choose x))
    let r_im : EuclidSpacetime4 → ℝ := fun x => ∑ k : Fin N,
      (((hpi μ a k).1.choose x * (hpj ν k b).2.choose x +
        (hpi μ a k).2.choose x * (hpj ν k b).1.choose x) -
       ((hpj ν a k).1.choose x * (hpi μ k b).2.choose x +
        (hpj ν a k).2.choose x * (hpi μ k b).1.choose x))
    have hr_mem : r_re ∈ polySpace (D + D) := by
      have hfn : r_re = ∑ k : Fin N,
          (((fun x => (hpi μ a k).1.choose x * (hpj ν k b).1.choose x) -
            (fun x => (hpi μ a k).2.choose x * (hpj ν k b).2.choose x)) -
           ((fun x => (hpj ν a k).1.choose x * (hpi μ k b).1.choose x) -
            (fun x => (hpj ν a k).2.choose x * (hpi μ k b).2.choose x))) := by
        ext x; simp [r_re, Finset.sum_apply]
      rw [hfn]
      refine Submodule.sum_mem (polySpace (D + D)) fun k _ => ?_
      exact (polySpace (D + D)).sub_mem
        ((polySpace (D + D)).sub_mem
          (polySpace_mul_mem (hpi μ a k).1.choose_spec.1 (hpj ν k b).1.choose_spec.1)
          (polySpace_mul_mem (hpi μ a k).2.choose_spec.1 (hpj ν k b).2.choose_spec.1))
        ((polySpace (D + D)).sub_mem
          (polySpace_mul_mem (hpj ν a k).1.choose_spec.1 (hpi μ k b).1.choose_spec.1)
          (polySpace_mul_mem (hpj ν a k).2.choose_spec.1 (hpi μ k b).2.choose_spec.1))
    have hi_mem : r_im ∈ polySpace (D + D) := by
      have hfn : r_im = ∑ k : Fin N,
          (((fun x => (hpi μ a k).1.choose x * (hpj ν k b).2.choose x) +
            (fun x => (hpi μ a k).2.choose x * (hpj ν k b).1.choose x)) -
           ((fun x => (hpj ν a k).1.choose x * (hpi μ k b).2.choose x) +
            (fun x => (hpj ν a k).2.choose x * (hpi μ k b).1.choose x))) := by
        ext x; simp [r_im, Finset.sum_apply]
      rw [hfn]
      refine Submodule.sum_mem (polySpace (D + D)) fun k _ => ?_
      exact (polySpace (D + D)).sub_mem
        ((polySpace (D + D)).add_mem
          (polySpace_mul_mem (hpi μ a k).1.choose_spec.1 (hpj ν k b).2.choose_spec.1)
          (polySpace_mul_mem (hpi μ a k).2.choose_spec.1 (hpj ν k b).1.choose_spec.1))
        ((polySpace (D + D)).add_mem
          (polySpace_mul_mem (hpj ν a k).1.choose_spec.1 (hpi μ k b).2.choose_spec.1)
          (polySpace_mul_mem (hpj ν a k).2.choose_spec.1 (hpi μ k b).1.choose_spec.1))
    refine ⟨⟨r_re, hr_mem, fun x => ?_⟩, ⟨r_im, hi_mem, fun x => ?_⟩⟩
    · simp only [suLieBracket, Matrix.sub_apply, Matrix.mul_apply, Complex.sub_re,
        Complex.re_sum, Complex.mul_re, r_re, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hpi μ a k).1.choose_spec.2 x, (hpi μ a k).2.choose_spec.2 x,
        (hpj ν k b).1.choose_spec.2 x, (hpj ν k b).2.choose_spec.2 x,
        (hpj ν a k).1.choose_spec.2 x, (hpj ν a k).2.choose_spec.2 x,
        (hpi μ k b).1.choose_spec.2 x, (hpi μ k b).2.choose_spec.2 x,
        ← gaussHalf_mul_self x]
      ring
    · simp only [suLieBracket, Matrix.sub_apply, Matrix.mul_apply, Complex.sub_im,
        Complex.im_sum, Complex.mul_im, r_im, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hpi μ a k).1.choose_spec.2 x, (hpi μ a k).2.choose_spec.2 x,
        (hpj ν k b).1.choose_spec.2 x, (hpj ν k b).2.choose_spec.2 x,
        (hpj ν a k).1.choose_spec.2 x, (hpj ν a k).2.choose_spec.2 x,
        (hpi μ k b).1.choose_spec.2 x, (hpi μ k b).2.choose_spec.2 x,
        ← gaussHalf_mul_self x]
      ring
  · refine ⟨⟨0, (polySpace (D + D)).zero_mem, fun _ => by simp⟩,
      ⟨0, (polySpace (D + D)).zero_mem, fun _ => by simp⟩⟩
  · rintro B₁ B₂ _ _ ⟨⟨r1, hr1, h1r⟩, ⟨i1, hi1, h1i⟩⟩ ⟨⟨r2, hr2, h2r⟩, ⟨i2, hi2, h2i⟩⟩
    refine ⟨⟨r1 + r2, (polySpace (D + D)).add_mem hr1 hr2, fun x => ?_⟩,
      ⟨i1 + i2, (polySpace (D + D)).add_mem hi1 hi2, fun x => ?_⟩⟩
    · simp only [Pi.add_apply, Matrix.add_apply, Complex.add_re, h1r x, h2r x]; ring
    · simp only [Pi.add_apply, Matrix.add_apply, Complex.add_im, h1i x, h2i x]; ring
  · rintro c B₁ _ ⟨⟨r1, hr1, h1r⟩, ⟨i1, hi1, h1i⟩⟩
    refine ⟨⟨c • r1, (polySpace (D + D)).smul_mem c hr1, fun x => ?_⟩,
      ⟨c • i1, (polySpace (D + D)).smul_mem c hi1, fun x => ?_⟩⟩
    · simp only [Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul, h1r x]; ring
    · simp only [Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, smul_eq_mul, h1i x]; ring

private theorem hsMatInner_add_left {N : ℕ} (X₁ X₂ Y : Matrix (Fin N) (Fin N) ℂ) :
    hsMatInner (X₁ + X₂) Y = hsMatInner X₁ Y + hsMatInner X₂ Y := by
  unfold hsMatInner
  simp only [Matrix.add_apply, map_add, add_mul, Complex.add_re, Finset.sum_add_distrib]

private theorem hsMatInner_add_right {N : ℕ} (X Y₁ Y₂ : Matrix (Fin N) (Fin N) ℂ) :
    hsMatInner X (Y₁ + Y₂) = hsMatInner X Y₁ + hsMatInner X Y₂ := by
  unfold hsMatInner
  simp only [Matrix.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]

private theorem hsMatInner_smul_left {N : ℕ} (c : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    hsMatInner (c • X) Y = c * hsMatInner X Y := by
  unfold hsMatInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Matrix.smul_apply, Complex.real_smul, mul_assoc]

private theorem hsMatInner_smul_right {N : ℕ} (c : ℝ) (X Y : Matrix (Fin N) (Fin N) ℂ) :
    hsMatInner X (c • Y) = c * hsMatInner X Y := by
  unfold hsMatInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hm : (starRingEnd ℂ) (X r s) * ((c : ℂ) * Y r s) =
      (c : ℂ) * ((starRingEnd ℂ) (X r s) * Y r s) := by ring
  simp only [Matrix.smul_apply, Complex.real_smul, hm, Complex.re_ofReal_mul]

private theorem hsMatInner_finset_sum_bilin {N : ℕ} {ι : Type*}
    (s₁ s₂ : Finset ι) (w₁ w₂ : ι → ℝ) (M₁ M₂ : ι → Matrix (Fin N) (Fin N) ℂ) :
    hsMatInner (∑ α ∈ s₁, w₁ α • M₁ α) (∑ β ∈ s₂, w₂ β • M₂ β) =
      ∑ α ∈ s₁, ∑ β ∈ s₂, (w₁ α * w₂ α |> fun _ => w₁ α * w₂ β) * hsMatInner (M₁ α) (M₂ β) := by
  classical
  dsimp only
  induction s₁ using Finset.induction_on with
  | empty => simp [hsMatInner]
  | insert a t₁ hat₁ ih₁ =>
    rw [Finset.sum_insert hat₁, Finset.sum_insert hat₁, hsMatInner_add_left, ih₁]
    congr 1
    clear ih₁ hat₁ t₁
    induction s₂ using Finset.induction_on with
    | empty => simp [hsMatInner]
    | insert b t₂ hbt₂ ih₂ =>
      rw [Finset.sum_insert hbt₂, Finset.sum_insert hbt₂, hsMatInner_add_right, ih₂,
        hsMatInner_smul_left, hsMatInner_smul_right, mul_assoc]

private theorem ymTransverse_coe_finset_sum {N D : ℕ} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (v : ι → YMTransverseSpace N D) :
    (∑ i ∈ s, c i • v i).val.1 = ∑ i ∈ s, c i • (v i).val.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i₀ t hi₀ ih =>
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, ← ih]
    rfl

private theorem ymLinearCurl_finset_sum {N D : ℕ} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (v : ι → Field1Form N)
    (hv : ∀ i ∈ s, v i ∈ ymModeSpace N D)
    (x : EuclidSpacetime4) (μ ν : Fin 4) :
    ymLinearCurl (∑ i ∈ s, c i • v i) μ ν x =
      ∑ i ∈ s, c i • ymLinearCurl (v i) μ ν x ∧
    (∑ i ∈ s, c i • v i) ∈ ymModeSpace N D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, (ymModeSpace N D).zero_mem⟩
    ext r₀ s₀; simp [ymLinearCurl, matPartialDeriv]
  | insert i₀ t hi₀ iht =>
    have hv₀ : v i₀ ∈ ymModeSpace N D := hv i₀ (Finset.mem_insert_self i₀ t)
    have ih := iht (fun i hi => hv i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀]
    have hm1 : c i₀ • v i₀ ∈ ymModeSpace N D := (ymModeSpace N D).smul_mem _ hv₀
    refine ⟨?_, (ymModeSpace N D).add_mem hm1 ih.2⟩
    have hcurl_add : ymLinearCurl (c i₀ • v i₀ + ∑ i ∈ t, c i • v i) μ ν x =
        c i₀ • ymLinearCurl (v i₀) μ ν x + ymLinearCurl (∑ i ∈ t, c i • v i) μ ν x := by
      unfold ymLinearCurl
      rw [matPartialDeriv_add_mode hm1 ih.2, matPartialDeriv_add_mode hm1 ih.2,
        matPartialDeriv_smul_mode _ hv₀, matPartialDeriv_smul_mode _ hv₀, smul_sub]
      abel
    rw [hcurl_add, ih.1]

private theorem orthonormalBasis_repr_sum_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (c : Fin d → ℝ) (i : Fin d) :
    b.repr (∑ j : Fin d, c j • b j) i = c i := by
  rw [map_sum]
  have hfn : ∀ s : Finset (Fin d),
      (∑ j ∈ s, b.repr (c j • b j)) i = ∑ j ∈ s, (b.repr (c j • b j)) i := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, PiLp.add_apply, ih]
  rw [hfn Finset.univ]
  have hpt : ∀ j : Fin d, (b.repr (c j • b j)) i = if i = j then c j else 0 := by
    intro j
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, OrthonormalBasis.repr_self]
    change c j * (Pi.single (M := fun _ : Fin d => ℝ) j (1 : ℝ) i) =
      if i = j then c j else 0
    rw [Pi.single_apply]
    split_ifs <;> ring
  simp_rw [hpt]
  simp

private theorem orthonormalBasis_repr_symm_eq_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ E)
    (c : EuclideanSpace ℝ (Fin d)) :
    b.repr.symm c = ∑ j : Fin d, (c j) • b j := by
  apply b.repr.injective
  rw [b.repr.apply_symm_apply]
  ext i
  exact (orthonormalBasis_repr_sum_apply b (fun j => c j) i).symm

private theorem basis_repr_sum_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (e : Module.Basis (Fin m) ℝ E) (c : Fin m → ℝ) (k : Fin m) :
    e.repr (∑ j : Fin m, c j • e j) k = c k := by
  rw [map_sum]
  have hfn : ∀ s : Finset (Fin m),
      (∑ j ∈ s, e.repr (c j • e j)) k = ∑ j ∈ s, (e.repr (c j • e j)) k := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, Finsupp.add_apply, ih]
  rw [hfn Finset.univ]
  have hpt : ∀ j : Fin m, (e.repr (c j • e j)) k = if j = k then c k else 0 := by
    intro j
    rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring
  simp_rw [hpt]
  simp

private abbrev ymCoercIdx (N D : ℕ) : Type :=
  Fin (Module.finrank ℝ (YMTransverseSpace N D)) ⊕
    Fin (Module.finrank ℝ (bQuad2FormSubmodule N D))

private noncomputable def ymCoercBasis (N D : ℕ) : ymCoercIdx N D → Field2Form N :=
  let b := stdOrthonormalBasis ℝ (YMTransverseSpace N D)
  let eB := Module.finBasis ℝ (bQuad2FormSubmodule N D)
  fun α => match α with
    | Sum.inl i => fun x μ ν => ymLinearCurl (b i).val.1 μ ν x
    | Sum.inr k => (eB k).1

private theorem ymCoercBasis_re_im (N D : ℕ) (α : ymCoercIdx N D)
    (μ ν : Fin 4) (r s : Fin N) :
    ∃ (Dα : ℕ) (cα : ℝ), 0 < cα ∧
      (∃ p_r ∈ polySpace Dα, ∀ x, (ymCoercBasis N D α x μ ν r s).re = p_r x * gaussExp cα x) ∧
      (∃ p_i ∈ polySpace Dα, ∀ x, (ymCoercBasis N D α x μ ν r s).im = p_i x * gaussExp cα x) := by
  cases α with
  | inl i =>
    let b := stdOrthonormalBasis ℝ (YMTransverseSpace N D)
    obtain ⟨qr1, qi1, hqr1, hqi1, heq1⟩ := matPartialDeriv_re_im (b i).val.2.1 μ ν r s
    obtain ⟨qr2, qi2, hqr2, hqi2, heq2⟩ := matPartialDeriv_re_im (b i).val.2.1 ν μ r s
    refine ⟨D + 1, 1 / 2, by norm_num,
      ⟨qr1 - qr2, (polySpace (D + 1)).sub_mem hqr1 hqr2, fun x => ?_⟩,
      ⟨qi1 - qi2, (polySpace (D + 1)).sub_mem hqi1 hqi2, fun x => ?_⟩⟩
    · change ((matPartialDeriv μ (fun y => (b i).val.1 y ν) x -
          matPartialDeriv ν (fun y => (b i).val.1 y μ) x) r s).re = _
      rw [Matrix.sub_apply, Complex.sub_re, (heq1 x).1, (heq2 x).1]
      simp [gaussHalf, sub_mul]
    · change ((matPartialDeriv μ (fun y => (b i).val.1 y ν) x -
          matPartialDeriv ν (fun y => (b i).val.1 y μ) x) r s).im = _
      rw [Matrix.sub_apply, Complex.sub_im, (heq1 x).2, (heq2 x).2]
      simp [gaussHalf, sub_mul]
  | inr k =>
    let eB := Module.finBasis ℝ (bQuad2FormSubmodule N D)
    obtain ⟨hr, hi⟩ := bQuad2FormSubmodule_re_im (eB k).2 μ ν r s
    exact ⟨D + D, 1, one_pos, hr, hi⟩

private theorem ymCoercBasis_pair_int (N D : ℕ) (α β : ymCoercIdx N D) (μ ν : Fin 4) :
    Integrable (fun x : EuclidSpacetime4 =>
      hsMatInner (ymCoercBasis N D α x μ ν) (ymCoercBasis N D β x μ ν)) := by
  unfold hsMatInner
  refine integrable_finset_sum_zm Finset.univ _ fun r _ =>
    integrable_finset_sum_zm Finset.univ _ fun s _ => ?_
  obtain ⟨Dα, cα, hcα, ⟨prα, hprα, hrα⟩, ⟨piα, hpiα, hiα⟩⟩ := ymCoercBasis_re_im N D α μ ν r s
  obtain ⟨Dβ, cβ, hcβ, ⟨prβ, hprβ, hrβ⟩, ⟨piβ, hpiβ, hiβ⟩⟩ := ymCoercBasis_re_im N D β μ ν r s
  have heq : (fun x : EuclidSpacetime4 =>
      ((starRingEnd ℂ) (ymCoercBasis N D α x μ ν r s) *
        ymCoercBasis N D β x μ ν r s).re) =
      fun x => (prα x * prβ x + piα x * piβ x) * gaussExp (cα + cβ) x := by
    ext x
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      hrα x, hiα x, hrβ x, hiβ x, gaussExp]
    have hexp : Real.exp (-(cα + cβ) * ‖x‖ ^ 2) =
        Real.exp (-cα * ‖x‖ ^ 2) * Real.exp (-cβ * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq]
  exact integrable_poly_mul_gaussExp
    ((polySpace (Dα + Dβ)).add_mem (polySpace_mul_mem hprα hprβ)
      (polySpace_mul_mem hpiα hpiβ))
    (add_pos hcα hcβ)

private theorem ymCoercBasis_pointwise_quad (N D : ℕ)
    (w : EuclideanSpace ℝ (ymCoercIdx N D)) (x : EuclidSpacetime4) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      hsNormSq (∑ α : ymCoercIdx N D, (w α) • ymCoercBasis N D α x μ ν)) =
    ∑ α : ymCoercIdx N D, ∑ β : ymCoercIdx N D, w α * w β *
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        hsMatInner (ymCoercBasis N D α x μ ν) (ymCoercBasis N D β x μ ν)) := by
  simp_rw [← hsMatInner_self, hsMatInner_finset_sum_bilin]
  conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext α; arg 2; ext μ; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm

private noncomputable def ymCoercQ (N D : ℕ) (w : EuclideanSpace ℝ (ymCoercIdx N D)) : ℝ :=
  ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    hsNormSq (∑ α : ymCoercIdx N D, (w α) • ymCoercBasis N D α x μ ν)

private theorem ymCoercQ_expand (N D : ℕ) (w : EuclideanSpace ℝ (ymCoercIdx N D)) :
    ymCoercQ N D w = ∑ α : ymCoercIdx N D, ∑ β : ymCoercIdx N D, w α * w β *
      (∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        hsMatInner (ymCoercBasis N D α x μ ν) (ymCoercBasis N D β x μ ν)) := by
  unfold ymCoercQ
  have hquad : (fun x : EuclidSpacetime4 => ∑ μ : Fin 4, ∑ ν : Fin 4,
      hsNormSq (∑ α : ymCoercIdx N D, (w α) • ymCoercBasis N D α x μ ν)) =
      fun x => ∑ α : ymCoercIdx N D, ∑ β : ymCoercIdx N D, w α * w β *
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          hsMatInner (ymCoercBasis N D α x μ ν) (ymCoercBasis N D β x μ ν)) :=
    funext (ymCoercBasis_pointwise_quad N D w)
  rw [hquad, integral_finset_sum_zm Finset.univ _ fun α _ =>
    integrable_finset_sum_zm Finset.univ _ fun β _ =>
      (integrable_finset_sum_zm Finset.univ _ fun μ _ =>
        integrable_finset_sum_zm Finset.univ _ fun ν _ =>
          ymCoercBasis_pair_int N D α β μ ν).const_mul _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finset_sum_zm Finset.univ _ fun β _ =>
    (integrable_finset_sum_zm Finset.univ _ fun μ _ =>
      integrable_finset_sum_zm Finset.univ _ fun ν _ =>
        ymCoercBasis_pair_int N D α β μ ν).const_mul _]
  refine Finset.sum_congr rfl fun β _ => integral_const_mul _ _

private theorem ymCoercQ_pos (N D : ℕ) (w : EuclideanSpace ℝ (ymCoercIdx N D))
    (hw_ne : w ≠ 0) : 0 < ymCoercQ N D w := by
  let Idx := ymCoercIdx N D
  by_contra hnot_pos
  have hQ0 : ymCoercQ N D w = 0 := le_antisymm (not_lt.mp hnot_pos)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _)
  have hpt0 : ∀ (x : EuclidSpacetime4) (μ ν : Fin 4),
      (∑ α : Idx, (w α) • ymCoercBasis N D α x μ ν) = 0 := by
    by_contra hex
    have hex' : ∃ (x₀ : EuclidSpacetime4) (μ₀ ν₀ : Fin 4) (r₀ s₀ : Fin N),
        (∑ α : Idx, (w α) • ymCoercBasis N D α x₀ μ₀ ν₀) r₀ s₀ ≠ 0 := by
      by_contra hall; apply hex; intro x μ ν; ext r s; by_contra hrs
      exact hall ⟨x, μ, ν, r, s, hrs⟩
    obtain ⟨x₀, μ₀, ν₀, r₀, s₀, hne_val⟩ := hex'
    let g : EuclidSpacetime4 → ℝ := fun x => ∑ μ : Fin 4, ∑ ν : Fin 4,
      hsNormSq (∑ α : Idx, (w α) • ymCoercBasis N D α x μ ν)
    have hg_cont : Continuous g := by
      refine cont_finset_sum_zm Finset.univ _ fun μ _ =>
        cont_finset_sum_zm Finset.univ _ fun ν _ => ?_
      unfold hsNormSq
      refine cont_finset_sum_zm Finset.univ _ fun r _ =>
        cont_finset_sum_zm Finset.univ _ fun s _ => (continuous_norm.comp ?_).pow 2
      simp_rw [Matrix.sum_apply, Matrix.smul_apply]
      refine cont_finset_sum_zm Finset.univ _ fun α _ => ?_
      obtain ⟨Dα, cα, _, ⟨prα, hprα, hrα⟩, ⟨piα, hpiα, hiα⟩⟩ :=
        ymCoercBasis_re_im N D α μ ν r s
      have hcM : Continuous (fun x => ymCoercBasis N D α x μ ν r s) := by
        have hz : (fun x => ymCoercBasis N D α x μ ν r s) =
            fun x => ((prα x * gaussExp cα x : ℝ) : ℂ) +
              ((piα x * gaussExp cα x : ℝ) : ℂ) * Complex.I := by
          ext x; rw [← hrα x, ← hiα x]; exact (Complex.re_add_im _).symm
        rw [hz]
        exact (Complex.continuous_ofReal.comp
            ((polySpace_contDiff hprα).continuous.mul (gaussExp_contDiff cα).continuous)).add
          ((Complex.continuous_ofReal.comp
            ((polySpace_contDiff hpiα).continuous.mul (gaussExp_contDiff cα).continuous)).mul
            continuous_const)
      exact hcM.const_smul (w α)
    have hg_int : Integrable g := by
      have heq : g = fun x => ∑ α : Idx, ∑ β : Idx, w α * w β *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            hsMatInner (ymCoercBasis N D α x μ ν) (ymCoercBasis N D β x μ ν)) :=
        funext (ymCoercBasis_pointwise_quad N D w)
      rw [heq]
      exact integrable_finset_sum_zm Finset.univ _ fun α _ =>
        integrable_finset_sum_zm Finset.univ _ fun β _ =>
          (integrable_finset_sum_zm Finset.univ _ fun μ _ =>
            integrable_finset_sum_zm Finset.univ _ fun ν _ =>
              ymCoercBasis_pair_int N D α β μ ν).const_mul _
    have hg_nn : 0 ≤ g := fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _
    have hg_ne0 : g x₀ ≠ 0 := by
      have hp : 0 < ‖(∑ α : Idx, (w α) • ymCoercBasis N D α x₀ μ₀ ν₀) r₀ s₀‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hne_val)
      have h1 : ‖(∑ α : Idx, (w α) • ymCoercBasis N D α x₀ μ₀ ν₀) r₀ s₀‖ ^ 2 ≤
          hsNormSq (∑ α : Idx, (w α) • ymCoercBasis N D α x₀ μ₀ ν₀) :=
        le_trans
          (Finset.single_le_sum (f := fun s => ‖(∑ α : Idx, (w α) • ymCoercBasis N D α x₀ μ₀ ν₀) r₀ s‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ s₀))
          (Finset.single_le_sum (f := fun r => ∑ s, ‖(∑ α : Idx, (w α) • ymCoercBasis N D α x₀ μ₀ ν₀) r s‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r₀))
      have h2 : hsNormSq (∑ α : Idx, (w α) • ymCoercBasis N D α x₀ μ₀ ν₀) ≤ g x₀ :=
        le_trans
          (Finset.single_le_sum
            (f := fun ν : Fin 4 => hsNormSq (∑ α : Idx, (w α) • ymCoercBasis N D α x₀ μ₀ ν))
            (fun _ _ => hsNormSq_nonneg _) (Finset.mem_univ ν₀))
          (Finset.single_le_sum
            (f := fun μ : Fin 4 => ∑ ν : Fin 4,
              hsNormSq (∑ α : Idx, (w α) • ymCoercBasis N D α x₀ μ ν))
            (fun _ _ => Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _)
            (Finset.mem_univ μ₀))
      exact ne_of_gt (lt_of_lt_of_le hp (le_trans h1 h2))
    exact (ne_of_gt (integral_pos_of_integrable_nonneg_ne_zero hg_cont hg_int hg_nn hg_ne0)) hQ0
  let b := stdOrthonormalBasis ℝ (YMTransverseSpace N D)
  let eB := Module.finBasis ℝ (bQuad2FormSubmodule N D)
  let Aw : YMTransverseSpace N D := ∑ i, w (Sum.inl i) • b i
  let Bw : bQuad2FormSubmodule N D := ∑ k, w (Sum.inr k) • eB k
  have hGB_sum0 : ∀ (x : EuclidSpacetime4) (μ ν : Fin 4),
      ymLinearCurl Aw.val.1 μ ν x + Bw.1 x μ ν = 0 := by
    intro x μ ν
    have h := hpt0 x μ ν
    rw [Fintype.sum_sum_type] at h
    have hAw_curl : ymLinearCurl Aw.val.1 μ ν x =
        ∑ i, w (Sum.inl i) • ymLinearCurl (b i).val.1 μ ν x := by
      rw [ymTransverse_coe_finset_sum]
      exact (ymLinearCurl_finset_sum Finset.univ (fun i => w (Sum.inl i))
        (fun i => (b i).val.1) (fun i _ => (b i).val.2.1) x μ ν).1
    have hBw_val : Bw.1 x μ ν = ∑ k, w (Sum.inr k) • (eB k).1 x μ ν := by
      dsimp [Bw]; rw [Submodule.coe_sum]; simp [Finset.sum_apply]
    dsimp only [ymCoercBasis] at h
    rwa [← hAw_curl, ← hBw_val] at h
  have hAw_curl0 : ∀ (x : EuclidSpacetime4) (μ ν : Fin 4),
      ymLinearCurl Aw.val.1 μ ν x = 0 ∧ Bw.1 x μ ν = 0 := by
    have hpair : ∀ (μ ν : Fin 4) (r s : Fin N),
        (∀ x, ymLinearCurl Aw.val.1 μ ν x r s = 0) ∧ (∀ x, Bw.1 x μ ν r s = 0) := by
      intro μ ν r s
      obtain ⟨qr1, qi1, hqr1, hqi1, heq1⟩ := matPartialDeriv_re_im Aw.val.2.1 μ ν r s
      obtain ⟨qr2, qi2, hqr2, hqi2, heq2⟩ := matPartialDeriv_re_im Aw.val.2.1 ν μ r s
      obtain ⟨⟨br, hbr, hbreq⟩, ⟨bi, hbi, hbieq⟩⟩ := bQuad2FormSubmodule_re_im Bw.2 μ ν r s
      have hsum_r : ∀ x : EuclidSpacetime4,
          (qr1 - qr2) x * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) +
            br x * Real.exp (-2 * (1 / 2 : ℝ) * ‖x‖ ^ 2) = 0 := by
        intro x
        have h0 := congrArg (fun M => (M r s).re) (hGB_sum0 x μ ν)
        simp only [Matrix.add_apply, Complex.add_re, Matrix.zero_apply, Complex.zero_re,
          ymLinearCurl, Matrix.sub_apply, Complex.sub_re,
          (heq1 x).1, (heq2 x).1, hbreq x, gaussHalf, gaussExp] at h0
        have hexp1 : Real.exp (-2 * (1 / 2 : ℝ) * ‖x‖ ^ 2) = Real.exp (-1 * ‖x‖ ^ 2) := by
          congr 1; ring
        rw [hexp1, Pi.sub_apply]
        linarith
      have hsum_i : ∀ x : EuclidSpacetime4,
          (qi1 - qi2) x * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) +
            bi x * Real.exp (-2 * (1 / 2 : ℝ) * ‖x‖ ^ 2) = 0 := by
        intro x
        have h0 := congrArg (fun M => (M r s).im) (hGB_sum0 x μ ν)
        simp only [Matrix.add_apply, Complex.add_im, Matrix.zero_apply, Complex.zero_im,
          ymLinearCurl, Matrix.sub_apply, Complex.sub_im,
          (heq1 x).2, (heq2 x).2, hbieq x, gaussHalf, gaussExp] at h0
        have hexp1 : Real.exp (-2 * (1 / 2 : ℝ) * ‖x‖ ^ 2) = Real.exp (-1 * ‖x‖ ^ 2) := by
          congr 1; ring
        rw [hexp1, Pi.sub_apply]
        linarith
      have hr0 := poly_gauss_sum_eq_zero_imp (by norm_num : (0 : ℝ) < 1 / 2)
        ((polySpace (D + 1)).sub_mem hqr1 hqr2) hbr hsum_r
      have hi0 := poly_gauss_sum_eq_zero_imp (by norm_num : (0 : ℝ) < 1 / 2)
        ((polySpace (D + 1)).sub_mem hqi1 hqi2) hbi hsum_i
      refine ⟨fun x => ?_, fun x => ?_⟩
      · apply Complex.ext
        · simp only [ymLinearCurl, Matrix.sub_apply, Complex.sub_re,
            (heq1 x).1, (heq2 x).1, Complex.zero_re]
          have hzr : qr1 x - qr2 x = 0 := congr_fun hr0.1 x
          rw [← sub_mul, hzr, zero_mul]
        · simp only [ymLinearCurl, Matrix.sub_apply, Complex.sub_im,
            (heq1 x).2, (heq2 x).2, Complex.zero_im]
          have hzi : qi1 x - qi2 x = 0 := congr_fun hi0.1 x
          rw [← sub_mul, hzi, zero_mul]
      · apply Complex.ext
        · rw [hbreq x, congr_fun hr0.2 x]; simp
        · rw [hbieq x, congr_fun hi0.2 x]; simp
    intro x μ ν
    exact ⟨Matrix.ext fun r s => (hpair μ ν r s).1 x,
      Matrix.ext fun r s => (hpair μ ν r s).2 x⟩
  have hAw0 : Aw = 0 := ymLinearCurl_eq_zero_imp fun x μ ν => (hAw_curl0 x μ ν).1
  have hBw0 : Bw = 0 := Subtype.ext (funext fun x => funext fun μ => funext fun ν =>
    (hAw_curl0 x μ ν).2)
  have hwinl : ∀ i, w (Sum.inl i) = 0 := by
    intro i
    have hrepr : (b.repr Aw) i = 0 := by rw [hAw0, map_zero]; rfl
    have hlhs : (b.repr Aw) i = w (Sum.inl i) :=
      orthonormalBasis_repr_sum_apply b (fun j => w (Sum.inl j)) i
    exact hlhs.symm.trans hrepr
  have hwinr : ∀ k, w (Sum.inr k) = 0 := by
    intro k
    have hrepr : (eB.repr Bw) k = 0 := by rw [hBw0, map_zero]; rfl
    have hlhs : (eB.repr Bw) k = w (Sum.inr k) :=
      basis_repr_sum_apply eB (fun j => w (Sum.inr j)) k
    exact hlhs.symm.trans hrepr
  apply hw_ne; ext α; cases α with | inl i => exact hwinl i | inr k => exact hwinr k

/-- **Strict Non-Abelian Continuum Curvature Coercivity on `V_D^⊥` (Zero Mass Crutch!)**:
    There exists `c_coerc > 0` such that for ALL `A : YMTransverseSpace N D`,
    `c_coerc * ‖A‖ ^ 2 ≤ ∫_{ℝ⁴} ∑_{μ,ν} ‖F_{μν}(A)(x)‖_HS² d⁴x`. -/
theorem ymCurvature_coercive_on_transverse (N D : ℕ) :
    ∃ c_coerc : ℝ, 0 < c_coerc ∧
      ∀ A : YMTransverseSpace N D,
        c_coerc * ‖A‖ ^ 2 ≤
          ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            hsNormSq (ymCurvature A.val.1 μ ν x) := by
  let Idx := ymCoercIdx N D
  have hQ_cont : Continuous (ymCoercQ N D) := by
    rw [funext (ymCoercQ_expand N D)]
    refine cont_finset_sum_zm Finset.univ _ fun α _ =>
      cont_finset_sum_zm Finset.univ _ fun β _ => ?_
    exact (((EuclideanSpace.proj (𝕜 := ℝ) α).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) β).continuous).mul continuous_const)
  have hQ_hom : ∀ (t : ℝ) (w : EuclideanSpace ℝ Idx), ymCoercQ N D (t • w) = t ^ 2 * ymCoercQ N D w := by
    intro t w
    rw [ymCoercQ_expand N D (t • w), ymCoercQ_expand N D w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨c_coerc, hc_pos, hQ_coerc⟩ :=
    exists_pos_homogeneous_coercive (ymCoercQ N D) hQ_cont hQ_hom (ymCoercQ_pos N D)
  refine ⟨c_coerc, hc_pos, fun A => ?_⟩
  let b := stdOrthonormalBasis ℝ (YMTransverseSpace N D)
  let eB := Module.finBasis ℝ (bQuad2FormSubmodule N D)
  have hA_eq : A = ∑ i, (b.repr A i) • b i :=
    (b.repr.symm_apply_apply A).symm.trans (orthonormalBasis_repr_symm_eq_sum b (b.repr A))
  have hA_val : A.val.1 = ∑ i, (b.repr A i) • (b i).val.1 :=
    (congrArg (fun z : YMTransverseSpace N D => z.val.1) hA_eq).trans
      (ymTransverse_coe_finset_sum Finset.univ (fun i => b.repr A i) b)
  have hB_mem : (fun x μ ν => ymBracketTerm A.val.1 μ ν x : Field2Form N) ∈
      bQuad2FormSubmodule N D := by
    have hexp : (fun x μ ν => ymBracketTerm A.val.1 μ ν x : Field2Form N) =
        ∑ i, ∑ j, (b.repr A i * b.repr A j) •
          (fun x μ ν => suLieBracket ((b i).val.1 x μ) ((b j).val.1 x ν) : Field2Form N) := by
      funext x μ ν
      simp only [Finset.sum_apply, Pi.smul_apply]
      unfold ymBracketTerm; rw [hA_val]
      simp only [Finset.sum_apply, Pi.smul_apply]
      exact suLieBracket_finset_sum Finset.univ Finset.univ
        (fun i => b.repr A i) (fun j => b.repr A j)
        (fun i => (b i).val.1 x μ) (fun j => (b j).val.1 x ν)
    rw [hexp]
    refine Submodule.sum_mem (bQuad2FormSubmodule N D) fun i _ =>
      Submodule.sum_mem (bQuad2FormSubmodule N D) fun j _ =>
        (bQuad2FormSubmodule N D).smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  let B_A : bQuad2FormSubmodule N D := ⟨fun x μ ν => ymBracketTerm A.val.1 μ ν x, hB_mem⟩
  let wA : EuclideanSpace ℝ Idx := WithLp.toLp 2 fun α =>
    match α with
    | Sum.inl i => b.repr A i
    | Sum.inr k => eB.repr B_A k
  have hwA_curv : ∀ (x : EuclidSpacetime4) (μ ν : Fin 4),
      ymCurvature A.val.1 μ ν x = ∑ α : Idx, (wA α) • ymCoercBasis N D α x μ ν := by
    intro x μ ν
    rw [Fintype.sum_sum_type]
    dsimp only [wA, ymCoercBasis]
    have hcurl_sum : ymLinearCurl A.val.1 μ ν x =
        ∑ i, (b.repr A i) • ymLinearCurl (b i).val.1 μ ν x := by
      rw [hA_val]
      exact (ymLinearCurl_finset_sum Finset.univ (fun i => b.repr A i)
        (fun i => (b i).val.1) (fun i _ => (b i).val.2.1) x μ ν).1
    have hB_sum : ymBracketTerm A.val.1 μ ν x =
        ∑ k, (eB.repr B_A k) • (eB k).1 x μ ν := by
      have h := congrArg (fun z : bQuad2FormSubmodule N D => z.1 x μ ν) (eB.sum_repr B_A).symm
      rw [Submodule.coe_sum] at h
      simpa [Finset.sum_apply] using h
    unfold ymCurvature
    rw [hcurl_sum, hB_sum]
  have hnorm_le : ‖A‖ ^ 2 ≤ ‖wA‖ ^ 2 := by
    have hrepr_norm : ‖A‖ ^ 2 = ∑ i, (b.repr A i) ^ 2 := by
      rw [← b.repr.norm_map A, EuclideanSpace.real_norm_sq_eq]
    rw [hrepr_norm, EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (b.repr A i) ^ 2) ≤ ∑ α : Fin _ ⊕ Fin _, (wA α) ^ 2
    rw [Fintype.sum_sum_type]
    dsimp only [wA]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => sq_nonneg (eB.repr B_A k)]
  calc c_coerc * ‖A‖ ^ 2
      ≤ c_coerc * ‖wA‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_le hc_pos.le
    _ ≤ ymCoercQ N D wA := hQ_coerc wA
    _ = ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          hsNormSq (ymCurvature A.val.1 μ ν x) := by
        unfold ymCoercQ
        apply congrArg (MeasureTheory.integral volume)
        funext x
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [← hwA_curv x μ ν]

-- =====================================================================
-- 7.  Stage 1 Truncation Inhabitation (`ymActionAt`, `ymRotConnAt`,
--     `ymSchwartzObsAt`, `ymSpectralTruncationSequence` — `0 sorry`)
-- =====================================================================

/-- Spine-pinned polynomial degree cutoff `⌊Λ_K²⌋ + K + 1 ≥ 1` matching both UV momentum
    `Λ_K = φ^K / a_IR` and IR box growth `φ^K → +∞`. -/
noncomputable def ymShellDegree (g : CartanFamily) (K : ℕ) : ℕ :=
  Nat.floor (scaleFreeCutoffAt g K ^ 2) + K + 1

theorem ymShellDegree_pos (g : CartanFamily) (K : ℕ) : 0 < ymShellDegree g K := by
  unfold ymShellDegree; omega

theorem scaleFreeCutoffAt_eq_pow_div (g : CartanFamily) (K : ℕ) :
    scaleFreeCutoffAt g K = phi ^ K / scaleFreeAIR g := by
  unfold scaleFreeCutoffAt scaleFreeSpacingAt
  have hφ : (phi ^ K : ℝ) ≠ 0 := ne_of_gt (pow_pos phi_pos K)
  have ha : scaleFreeAIR g ≠ 0 := by
    unfold scaleFreeAIR
    exact (Real.exp_pos _).ne'
  field_simp

theorem scaleFreeCutoffAt_nonneg (g : CartanFamily) (K : ℕ) : 0 ≤ scaleFreeCutoffAt g K := by
  rw [scaleFreeCutoffAt_eq_pow_div]
  exact div_nonneg (pow_nonneg phi_pos.le K) (by
    unfold scaleFreeAIR
    exact (Real.exp_pos _).le)

/-- `Λ_K = φ^K / a_IR` is nondecreasing, so `Nat.floor (Λ_K^2)` is nondecreasing. -/
theorem scaleFreeCutoffAt_le_succ (g : CartanFamily) (K : ℕ) :
    scaleFreeCutoffAt g K ≤ scaleFreeCutoffAt g (K + 1) := by
  rw [scaleFreeCutoffAt_eq_pow_div, scaleFreeCutoffAt_eq_pow_div]
  have ha : 0 < scaleFreeAIR g := by
    unfold scaleFreeAIR
    exact Real.exp_pos _
  have hpow : phi ^ K ≤ phi ^ (K + 1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right (pow_nonneg phi_pos.le K) (le_of_lt phi_bounds.1)
  exact div_le_div_of_nonneg_right hpow ha.le

theorem ymShellDegree_le_succ (g : CartanFamily) (K : ℕ) :
    ymShellDegree g K ≤ ymShellDegree g (K + 1) := by
  unfold ymShellDegree
  have hsq : scaleFreeCutoffAt g K ^ 2 ≤ scaleFreeCutoffAt g (K + 1) ^ 2 :=
    pow_le_pow_left₀ (scaleFreeCutoffAt_nonneg g K) (scaleFreeCutoffAt_le_succ g K) 2
  have hfl : Nat.floor (scaleFreeCutoffAt g K ^ 2) ≤
      Nat.floor (scaleFreeCutoffAt g (K + 1) ^ 2) := Nat.floor_mono hsq
  omega

theorem ymShellDegree_mono (g : CartanFamily) : Monotone (ymShellDegree g) :=
  monotone_nat_of_le_succ (ymShellDegree_le_succ g)

/-- The shell inclusion on `ℝ⁴`: degree `ymShellDegree g K` into degree `ymShellDegree g L`. -/
noncomputable def ymShellIncl (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K) →ₗᵢ[ℝ]
      YMTransverseSpace (lieMinRepDim g) (ymShellDegree g L) :=
  ymTransverseIncl (ymShellDegree_mono g hKL)

theorem ymCurvature_ymShellIncl (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L)
    (A : YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K))
    (μ ν : Fin 4) (x : EuclidSpacetime4) :
    ymCurvature (ymShellIncl g hKL A).val.1 μ ν x = ymCurvature A.val.1 μ ν x :=
  ymCurvature_ymTransverseIncl _ A μ ν x

/-- Image of the lower shell inside the higher shell. -/
noncomputable def ymShellLow (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    Submodule ℝ (YMTransverseSpace (lieMinRepDim g) (ymShellDegree g L)) :=
  LinearMap.range (ymShellIncl g hKL).toLinearMap

instance ymShellLow_finiteDimensional (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    FiniteDimensional ℝ (ymShellLow g hKL) :=
  LinearMap.finiteDimensional_range (ymShellIncl g hKL).toLinearMap

instance ymShellLow_hasOrthogonalProjection (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    (ymShellLow g hKL).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (K := ymShellLow g hKL)

/-- Modes of shell `L` orthogonal in `L²(ℝ⁴)` to every connection of degree
`≤ ymShellDegree g K`. These are the modes of degree above `ymShellDegree g K`. -/
noncomputable def ymShellHigh (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    Submodule ℝ (YMTransverseSpace (lieMinRepDim g) (ymShellDegree g L)) :=
  (ymShellLow g hKL).orthogonal

theorem ymShellHigh_inner_incl (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L)
    (H : ymShellHigh g hKL)
    (A : YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K)) :
    inner ℝ (H : YMTransverseSpace (lieMinRepDim g) (ymShellDegree g L))
        (ymShellIncl g hKL A) = 0 := by
  have hmem : ymShellIncl g hKL A ∈ ymShellLow g hKL := LinearMap.mem_range_self _ A
  have horth : inner ℝ (ymShellIncl g hKL A)
      (H : YMTransverseSpace (lieMinRepDim g) (ymShellDegree g L)) = 0 :=
    ((Submodule.mem_orthogonal (K := ymShellLow g hKL)
      (H : YMTransverseSpace (lieMinRepDim g) (ymShellDegree g L))).1 H.2) _ hmem
  rwa [real_inner_comm] at horth

theorem exists_ymShell_low_add_high (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L)
    (A : YMTransverseSpace (lieMinRepDim g) (ymShellDegree g L)) :
    ∃ (B : YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K))
      (H : ymShellHigh g hKL),
      A = ymShellIncl g hKL B + (H : _) := by
  obtain ⟨w, hw, horth⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := ymShellLow g hKL) A
  obtain ⟨B, rfl⟩ := hw
  refine ⟨B, ⟨A - ymShellIncl g hKL B, horth⟩, ?_⟩
  simp

/-- Explicit `O(4)`-covariant divergence-free continuum vortex 1-form
    `A(x) = x_{ν₀} e^{-‖x‖²/2} dx^{μ₀} ⊗ X - x_{μ₀} e^{-‖x‖²/2} dx^{ν₀} ⊗ X` (`μ₀ ≠ ν₀`). -/
noncomputable def ymVortex1Form {N : ℕ} (μ₀ ν₀ : Fin 4)
    (X : Matrix (Fin N) (Fin N) ℂ) : Field1Form N :=
  mkMode1Form (fun x => x ν₀) μ₀ X - mkMode1Form (fun x => x μ₀) ν₀ X

theorem ymVortex1Form_mem_transverse {N D : ℕ} (hD : 1 ≤ D)
    {μ₀ ν₀ : Fin 4} (hne : μ₀ ≠ ν₀)
    {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ∈ suMatrixSubspace N) :
    ymVortex1Form μ₀ ν₀ X ∈ ymTransverseSubmodule N D := by
  have hcoord : ∀ τ : Fin 4, (fun x : EuclidSpacetime4 => x τ) ∈ polySpace D := by
    intro τ
    have h1 : (fun x : EuclidSpacetime4 => x τ * 1) ∈ polySpace 1 :=
      mulCoord_mem_polySpace_succ τ (one_mem_polySpace 0)
    simpa using polySpace_mono hD h1
  have hm1 : mkMode1Form (fun x => x ν₀) μ₀ X ∈ ymModeSpace N D :=
    mkMode1Form_mem_ymModeSpace (hcoord ν₀) μ₀ hX
  have hm2 : mkMode1Form (fun x => x μ₀) ν₀ X ∈ ymModeSpace N D :=
    mkMode1Form_mem_ymModeSpace (hcoord μ₀) ν₀ hX
  refine ⟨(ymModeSpace N D).sub_mem hm1 hm2, fun x => ?_⟩
  have hsub_mode : ymVortex1Form μ₀ ν₀ X =
      mkMode1Form (fun y => y ν₀) μ₀ X + (-1 : ℝ) • mkMode1Form (fun y => y μ₀) ν₀ X := by
    ext y τ r s; simp [ymVortex1Form, sub_eq_add_neg]
  have hm2_neg : (-1 : ℝ) • mkMode1Form (fun y => y μ₀) ν₀ X ∈ ymModeSpace N D :=
    (ymModeSpace N D).smul_mem (-1) hm2
  -- Compute `matPartialDeriv μ (fun y => mkMode1Form (fun z => z τ) σ X y μ) x`
  have hslot : ∀ (τ σ μ : Fin 4) (hτσ : τ ≠ σ),
      matPartialDeriv μ (fun y => mkMode1Form (fun z => z τ) σ X y μ) x =
        if μ = σ then (-x σ * x τ * gaussHalf x) • X else 0 := by
    intro τ σ μ hτσ
    by_cases hμ : μ = σ
    · subst hμ
      ext r s
      simp only [matPartialDeriv, mkMode1Form, ↓reduceIte, Matrix.smul_apply, Complex.real_smul]
      have hd_lin : Differentiable ℝ (fun y : EuclidSpacetime4 => y τ * gaussHalf y) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) τ).contDiff.mul
          (gaussExp_contDiff (1 / 2))).differentiable (by decide)
      let mulX : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (X r s)
      have hfn : (fun y : EuclidSpacetime4 => ((y τ * gaussHalf y : ℝ) : ℂ) * X r s) =
          fun y => mulX (y τ * gaussHalf y) := by
        ext y; simp [mulX, Complex.real_smul]
      have hfd := (mulX.hasFDerivAt.comp x (hd_lin x).hasFDerivAt).fderiv
      rw [hfn, show (fun y => mulX (y τ * gaussHalf y)) = ⇑mulX ∘ fun y => y τ * gaussHalf y from rfl,
        hfd, ContinuousLinearMap.comp_apply]
      have hp_τ : (fun z : EuclidSpacetime4 => z τ) ∈ polySpace 1 := by
        simpa using mulCoord_mem_polySpace_succ τ (one_mem_polySpace 0)
      have hfg := fderiv_poly_mul_gaussExp hp_τ (1 / 2) μ x
      have hproj_fd : fderiv ℝ (fun z : EuclidSpacetime4 => z τ) x (EuclideanSpace.single μ 1) = 0 := by
        have hfp : fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) τ) x =
            EuclideanSpace.proj (𝕜 := ℝ) τ := ContinuousLinearMap.fderiv _
        change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) τ) x (EuclideanSpace.single μ 1) = 0
        rw [hfp, EuclideanSpace.coe_proj]
        have hne' : μ ≠ τ := Ne.symm hτσ
        fin_cases μ <;> fin_cases τ <;> simp at hne' ⊢
      rw [hproj_fd] at hfg
      have hfg' : fderiv ℝ (fun y => y τ * gaussHalf y) x (EuclideanSpace.single μ 1) =
          -x μ * x τ * gaussHalf x := by
        dsimp [gaussHalf] at hfg ⊢; linarith
      rw [hfg']
      simp [mulX, Complex.real_smul]
    · ext r s
      simp [matPartialDeriv, mkMode1Form, hμ]
  unfold field1FormDiv
  rw [hsub_mode]
  have hsum_split : (∑ μ : Fin 4, matPartialDeriv μ
      (fun y => (mkMode1Form (fun z => z ν₀) μ₀ X +
        (-1 : ℝ) • mkMode1Form (fun z => z μ₀) ν₀ X) y μ) x) =
      (∑ μ : Fin 4, matPartialDeriv μ (fun y => mkMode1Form (fun z => z ν₀) μ₀ X y μ) x) +
        (-1 : ℝ) • ∑ μ : Fin 4, matPartialDeriv μ
          (fun y => mkMode1Form (fun z => z μ₀) ν₀ X y μ) x := by
    simp_rw [matPartialDeriv_add_mode hm1 hm2_neg _ _ x,
      matPartialDeriv_smul_mode (-1) hm2 _ _ x, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hsum_split]
  simp_rw [hslot ν₀ μ₀ _ (Ne.symm hne), hslot μ₀ ν₀ _ hne, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [smul_smul]
  have hsc : (-x μ₀ * x ν₀ * gaussHalf x) + (-1 : ℝ) * (-x ν₀ * x μ₀ * gaussHalf x) = 0 := by ring
  rw [← add_smul, hsc, zero_smul]

/-- **Strict Non-Abelian Witness & Positive Dimension on `YMTransverseSpace` (`0 sorry`)**:
    For every `N ≥ 2` and `D ≥ 1`, `YMTransverseSpace N D` contains an explicit divergence-free
    connection `A` whose non-abelian bracket `[A_0(x), A_2(x)] ≠ 0`, proving `0 < finrank`! -/
theorem ymTransverse_nonabelian_witness {N D : ℕ} (hN : 2 ≤ N) (hD : 1 ≤ D) :
    (∃ A : YMTransverseSpace N D, ∃ (x : EuclidSpacetime4) (μ ν : Fin 4),
      ymBracketTerm A.val.1 μ ν x ≠ 0) ∧
    0 < Module.finrank ℝ (YMTransverseSpace N D) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hv : i0.val = i1.val := congrArg Fin.val h
    dsimp [i0, i1] at hv
    omega
  let X₁ : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b =>
    if a = i0 ∧ b = i1 then 1 else if a = i1 ∧ b = i0 then -1 else 0
  let X₂ : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b =>
    if a = i0 ∧ b = i1 then Complex.I else if a = i1 ∧ b = i0 then Complex.I else 0
  have hX₁ : X₁ ∈ suMatrixSubspace N := by
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, X₁, Matrix.of_apply]
      by_cases h1 : b = i0 ∧ a = i1
      · rcases h1 with ⟨rfl, rfl⟩; simp [hi01.symm]
      · by_cases h2 : b = i1 ∧ a = i0
        · rcases h2 with ⟨rfl, rfl⟩; simp [hi01]
        · have h1' : ¬ (a = i0 ∧ b = i1) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
          have h2' : ¬ (a = i1 ∧ b = i0) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
          simp [h1, h2, h1', h2']
    · simp only [Matrix.trace, Matrix.diag, X₁, Matrix.of_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      have h1 : ¬ (a = i0 ∧ a = i1) := fun ⟨h0, h1⟩ => hi01 (h0.symm.trans h1)
      have h2 : ¬ (a = i1 ∧ a = i0) := fun ⟨h1, h0⟩ => hi01 (h0.symm.trans h1)
      simp [h1, h2]
  have hX₂ : X₂ ∈ suMatrixSubspace N := by
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, X₂, Matrix.of_apply]
      by_cases h1 : b = i0 ∧ a = i1
      · rcases h1 with ⟨rfl, rfl⟩; simp [hi01.symm]
      · by_cases h2 : b = i1 ∧ a = i0
        · rcases h2 with ⟨rfl, rfl⟩; simp [hi01]
        · have h1' : ¬ (a = i0 ∧ b = i1) := fun ⟨ha, hb⟩ => h2 ⟨hb, ha⟩
          have h2' : ¬ (a = i1 ∧ b = i0) := fun ⟨ha, hb⟩ => h1 ⟨hb, ha⟩
          simp [h1, h2, h1', h2']
    · simp only [Matrix.trace, Matrix.diag, X₂, Matrix.of_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      have h1 : ¬ (a = i0 ∧ a = i1) := fun ⟨h0, h1⟩ => hi01 (h0.symm.trans h1)
      have h2 : ¬ (a = i1 ∧ a = i0) := fun ⟨h1, h0⟩ => hi01 (h0.symm.trans h1)
      simp [h1, h2]
  have hbr_00 : suLieBracket X₁ X₂ i0 i0 = 2 * Complex.I := by
    unfold suLieBracket
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i1
        (fun k _ hk => by simp [X₁, X₂, Matrix.of_apply, hk, hi01])
        (fun hi1 => absurd (Finset.mem_univ i1) hi1),
      Finset.sum_eq_single i1
        (fun k _ hk => by simp [X₁, X₂, Matrix.of_apply, hk, hi01])
        (fun hi1 => absurd (Finset.mem_univ i1) hi1)]
    simp [X₁, X₂, Matrix.of_apply, hi01, hi01.symm]
    ring
  have hv1 := ymVortex1Form_mem_transverse hD (by decide : (0 : Fin 4) ≠ 1) hX₁
  have hv2 := ymVortex1Form_mem_transverse hD (by decide : (2 : Fin 4) ≠ 1) hX₂
  let A : YMTransverseSpace N D :=
    ⟨⟨ymVortex1Form 0 1 X₁ + ymVortex1Form 2 1 X₂,
      (ymTransverseSubmodule N D).add_mem hv1 hv2⟩⟩
  let x₀ : EuclidSpacetime4 := EuclideanSpace.single 1 1
  have hx₀_1 : x₀ 1 = 1 := by simp [x₀]
  have hA0 : A.val.1 x₀ 0 = (gaussHalf x₀) • X₁ := by
    ext r s
    dsimp [A, ymVortex1Form, mkMode1Form]
    simp [hx₀_1]
  have hA2 : A.val.1 x₀ 2 = (gaussHalf x₀) • X₂ := by
    ext r s
    dsimp [A, ymVortex1Form, mkMode1Form]
    simp [hx₀_1]
  have hbr_ne : ymBracketTerm A.val.1 0 2 x₀ ≠ 0 := by
    intro hzero
    have hval := congrArg (fun M => M i0 i0) hzero
    unfold ymBracketTerm at hval
    rw [hA0, hA2, suLieBracket_smul_left, suLieBracket_smul_right] at hval
    simp only [Matrix.smul_apply, Matrix.zero_apply, hbr_00, Complex.real_smul] at hval
    have hg_ne : (gaussHalf x₀ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have h2I_ne : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    exact mul_ne_zero hg_ne (mul_ne_zero hg_ne h2I_ne) hval
  have hA_ne : A ≠ 0 := by
    intro h0
    apply hbr_ne
    rw [h0]
    change suLieBracket 0 0 = 0
    unfold suLieBracket
    rw [zero_mul, sub_self]
  have hpos_rank : 0 < Module.finrank ℝ (YMTransverseSpace N D) := by
    by_contra h0
    have hr0 : Module.finrank ℝ (YMTransverseSpace N D) = 0 := Nat.eq_zero_of_not_pos h0
    let b := stdOrthonormalBasis ℝ (YMTransverseSpace N D)
    have hrepr0 : b.repr A = 0 := by
      ext j
      have hj := j.isLt
      omega
    exact hA_ne (b.repr.injective (by rw [hrepr0, map_zero]))
  exact ⟨⟨A, x₀, 0, 2, hbr_ne⟩, hpos_rank⟩

/-- Dimension of the `O(4)`-invariant transverse `𝔰𝔲(N)` continuum mode space at shell `K`. -/
noncomputable def ymDimConn (g : CartanFamily) (K : ℕ) : ℕ :=
  Module.finrank ℝ (YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K))

/-- Every shell `K` has strictly positive transverse connection dimension `0 < ymDimConn g K` (`0 sorry`). -/
theorem ymDimConn_pos (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    0 < ymDimConn g K :=
  (ymTransverse_nonabelian_witness (lieMinRepDim_ge_two_of_valid g hg)
    (Nat.succ_le_of_lt (ymShellDegree_pos g K))).2

/-- Canonical `L²(ℝ⁴)` orthonormal coordinate equivalence `V_K^⊥ ≃ₗᵢ[ℝ] ℝ^{dimConn K}`. -/
noncomputable def ymConnEquiv (g : CartanFamily) (K : ℕ) :
    YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (ymDimConn g K)) :=
  (stdOrthonormalBasis ℝ (YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K))).repr

/-- **Non-Abelian Continuum Yang–Mills Cutoff Action on `V_K^⊥` (Zero Artificial Mass)**:
    `S_K(A) = (f₀(g, Λ_K, 1) / 2) * ∫_{ℝ⁴} ∑_{μ,ν} ‖F_{μν}(A)(x)‖_HS² d⁴x`. -/
noncomputable def ymActionAt (g : CartanFamily) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) : ℝ :=
  (scaleFreeKineticCoeff g K / 2) *
    ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      hsNormSq (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)

/-- Exact spacetime + Lorentz `O(4)` linear isometry representation on `ℝ^{ymDimConn g K}`. -/
noncomputable def ymRotConnAt (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4) :
    EuclideanSpace ℝ (Fin (ymDimConn g K)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (ymDimConn g K)) :=
  (ymConnEquiv g K).symm.trans
    ((rotTransverse (lieMinRepDim g) (ymShellDegree g K) R).trans (ymConnEquiv g K))

/-- Unsubtracted (raw) single-insertion non-abelian Schwartz curvature smear
    `∫_{ℝ⁴} f(x) ∑_{μ,ν} tr(F_{μν}(A)(x) F^{μν}(A)(x)) d⁴x`. -/
noncomputable def ymRawSmearCurvature (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) : ℂ :=
  ∫ x : EuclidSpacetime4,
    f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
      Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
        ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)

/-- Finite-`K` UV tadpole expectation `⟨ymRawSmearCurvature g K f⟩_{S_K}`. -/
noncomputable def ymSmearTadpole (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) : ℂ :=
  spectralPathExpectation (ymActionAt g K) (ymRawSmearCurvature g K f)

/-- Normal-ordered / tadpole-centered single-insertion non-abelian Schwartz curvature smear
    `ymRawSmearCurvature g K f c - ymSmearTadpole g K f`. -/
noncomputable def ymSmearCurvature (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) : ℂ :=
  ymRawSmearCurvature g K f c - ymSmearTadpole g K f

/-- `n`-point non-abelian Schwartz curvature observable on `V_K^⊥`. -/
noncomputable def ymSchwartzObsAt (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) : ℂ :=
  ∏ i : Fin n, ymSmearCurvature g K (f i) c

/-- Spectral path-integral `n`-point Schwinger approximant at cutoff shell `K`. -/
noncomputable def ymSpectralSchwinger (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) : ℂ :=
  spectralPathExpectation (ymActionAt g K) (ymSchwartzObsAt g K n f)

/-- Exact `O(4)` invariance of `ymActionAt` at every finite shell `K`. -/
theorem ymActionAt_o4_invariant (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymActionAt g K (ymRotConnAt g K R c) = ymActionAt g K c := by
  have hsymm : (ymConnEquiv g K).symm (ymRotConnAt g K R c) =
      rotTransverse (lieMinRepDim g) (ymShellDegree g K) R
        ((ymConnEquiv g K).symm c) := by
    unfold ymRotConnAt
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  unfold ymActionAt
  rw [hsymm]
  apply congrArg ((scaleFreeKineticCoeff g K / 2) * ·)
  set A := (ymConnEquiv g K).symm c
  have hpt : ∀ x : EuclidSpacetime4,
      (∑ μ : Fin 4, ∑ ν : Fin 4, hsNormSq (ymCurvature (rotField1Form R A.val.1) μ ν x)) =
      ∑ ρ : Fin 4, ∑ σ : Fin 4, hsNormSq (ymCurvature A.val.1 ρ σ (R.symm x)) :=
    fun x => (ymCurvature_hsNormSq_and_trace_o4 R A.val.2.1 x).1
  change (∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      hsNormSq (ymCurvature (rotField1Form R A.val.1) μ ν x)) =
    ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4, hsNormSq (ymCurvature A.val.1 μ ν x)
  simp_rw [hpt]
  exact R.symm.measurePreserving.integral_comp
    R.symm.toHomeomorph.measurableEmbedding
    (fun y => ∑ ρ : Fin 4, ∑ σ : Fin 4, hsNormSq (ymCurvature A.val.1 ρ σ y))

/-- Strict quadratic coercivity `c_IR * ‖c‖² ≤ ymActionAt g K c` (`c_IR > 0`, `B₀ = 0`). -/
theorem ymActionAt_coercive_lower (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    ∃ c_IR : ℝ, 0 < c_IR ∧
      ∀ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
        c_IR * ‖c‖ ^ 2 ≤ ymActionAt g K c := by
  have hf0 : 0 < scaleFreeKineticCoeff g K := scaleFreeKineticCoeff_pos g hg K
  obtain ⟨c_coerc, hc_pos, hcoerc⟩ :=
    ymCurvature_coercive_on_transverse (lieMinRepDim g) (ymShellDegree g K)
  refine ⟨(scaleFreeKineticCoeff g K / 2) * c_coerc, by positivity, fun c => ?_⟩
  unfold ymActionAt
  have hnorm : ‖(ymConnEquiv g K).symm c‖ = ‖c‖ := (ymConnEquiv g K).symm.norm_map c
  have h1 := hcoerc ((ymConnEquiv g K).symm c)
  rw [hnorm] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ scaleFreeKineticCoeff g K / 2)
  linarith

-- Finite basis expansion of `ymCurvature ((ymConnEquiv g K).symm c)` for continuity & moment bounds
private abbrev ymPolyIdx (d : ℕ) : Type := Fin d ⊕ (Fin d × Fin d)

private def ymCoordPoly {d : ℕ} (α : ymPolyIdx d) (c : EuclideanSpace ℝ (Fin d)) : ℝ :=
  match α with
  | Sum.inl i => c i
  | Sum.inr p => c p.1 * c p.2

private theorem ymCoordPoly_continuous {d : ℕ} (α : ymPolyIdx d) :
    Continuous (ymCoordPoly α) := by
  cases α with
  | inl i => exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  | inr p =>
    exact (EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous

private theorem ymCoordPoly_abs_le {d : ℕ} (α : ymPolyIdx d)
    (c : EuclideanSpace ℝ (Fin d)) :
    |ymCoordPoly α c| ≤ 1 + ‖c‖ ^ 2 := by
  cases α with
  | inl i =>
    have hi_sq : (c i) ^ 2 ≤ ‖c‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have habs_sq : |c i| ^ 2 ≤ ‖c‖ ^ 2 := by rwa [sq_abs]
    dsimp [ymCoordPoly]
    nlinarith [sq_nonneg (|c i| - 1 / 2)]
  | inr p =>
    have h1 : (c p.1) ^ 2 ≤ ‖c‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ p.1)
    have h2 : (c p.2) ^ 2 ≤ ‖c‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ p.2)
    dsimp [ymCoordPoly]
    rw [abs_mul]
    have ha1 : |c p.1| ^ 2 ≤ ‖c‖ ^ 2 := by rwa [sq_abs]
    have ha2 : |c p.2| ^ 2 ≤ ‖c‖ ^ 2 := by rwa [sq_abs]
    nlinarith [sq_nonneg (|c p.1| - |c p.2|), abs_nonneg (c p.1), abs_nonneg (c p.2)]

private noncomputable def ymCurvPolyBasis (g : CartanFamily) (K : ℕ)
    (α : ymPolyIdx (ymDimConn g K)) : Field2Form (lieMinRepDim g) :=
  let b := stdOrthonormalBasis ℝ (YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K))
  match α with
  | Sum.inl i => fun x μ ν => ymLinearCurl (b i).val.1 μ ν x
  | Sum.inr p => fun x μ ν => suLieBracket ((b p.1).val.1 x μ) ((b p.2).val.1 x ν)

private theorem ymCurvPolyBasis_re_im (g : CartanFamily) (K : ℕ)
    (α : ymPolyIdx (ymDimConn g K)) (μ ν : Fin 4) (r s : Fin (lieMinRepDim g)) :
    ∃ (Dα : ℕ) (cα : ℝ), 0 < cα ∧
      (∃ p_r ∈ polySpace Dα, ∀ x, (ymCurvPolyBasis g K α x μ ν r s).re = p_r x * gaussExp cα x) ∧
      (∃ p_i ∈ polySpace Dα, ∀ x, (ymCurvPolyBasis g K α x μ ν r s).im = p_i x * gaussExp cα x) := by
  let D := ymShellDegree g K
  let N := lieMinRepDim g
  let b := stdOrthonormalBasis ℝ (YMTransverseSpace N D)
  cases α with
  | inl i =>
    obtain ⟨qr1, qi1, hqr1, hqi1, heq1⟩ := matPartialDeriv_re_im (b i).val.2.1 μ ν r s
    obtain ⟨qr2, qi2, hqr2, hqi2, heq2⟩ := matPartialDeriv_re_im (b i).val.2.1 ν μ r s
    refine ⟨D + 1, 1 / 2, by norm_num,
      ⟨qr1 - qr2, (polySpace (D + 1)).sub_mem hqr1 hqr2, fun x => ?_⟩,
      ⟨qi1 - qi2, (polySpace (D + 1)).sub_mem hqi1 hqi2, fun x => ?_⟩⟩
    · change ((matPartialDeriv μ (fun y => (b i).val.1 y ν) x -
          matPartialDeriv ν (fun y => (b i).val.1 y μ) x) r s).re = _
      rw [Matrix.sub_apply, Complex.sub_re, (heq1 x).1, (heq2 x).1]; simp [gaussHalf, sub_mul]
    · change ((matPartialDeriv μ (fun y => (b i).val.1 y ν) x -
          matPartialDeriv ν (fun y => (b i).val.1 y μ) x) r s).im = _
      rw [Matrix.sub_apply, Complex.sub_im, (heq1 x).2, (heq2 x).2]; simp [gaussHalf, sub_mul]
  | inr p =>
    have hmem : (ymCurvPolyBasis g K (Sum.inr p)) ∈ bQuad2FormSubmodule N D :=
      Submodule.subset_span ⟨p, rfl⟩
    obtain ⟨hr, hi⟩ := bQuad2FormSubmodule_re_im hmem μ ν r s
    exact ⟨D + D, 1, one_pos, hr, hi⟩

private theorem ymCurvPolyBasis_pair_int (g : CartanFamily) (K : ℕ)
    (α β : ymPolyIdx (ymDimConn g K)) (μ ν : Fin 4) :
    Integrable (fun x : EuclidSpacetime4 =>
      hsMatInner (ymCurvPolyBasis g K α x μ ν) (ymCurvPolyBasis g K β x μ ν)) := by
  unfold hsMatInner
  refine integrable_finset_sum_zm Finset.univ _ fun r _ =>
    integrable_finset_sum_zm Finset.univ _ fun s _ => ?_
  obtain ⟨Dα, cα, hcα, ⟨prα, hprα, hrα⟩, ⟨piα, hpiα, hiα⟩⟩ := ymCurvPolyBasis_re_im g K α μ ν r s
  obtain ⟨Dβ, cβ, hcβ, ⟨prβ, hprβ, hrβ⟩, ⟨piβ, hpiβ, hiβ⟩⟩ := ymCurvPolyBasis_re_im g K β μ ν r s
  have heq : (fun x : EuclidSpacetime4 =>
      ((starRingEnd ℂ) (ymCurvPolyBasis g K α x μ ν r s) *
        ymCurvPolyBasis g K β x μ ν r s).re) =
      fun x => (prα x * prβ x + piα x * piβ x) * gaussExp (cα + cβ) x := by
    ext x
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      hrα x, hiα x, hrβ x, hiβ x, gaussExp]
    have hexp : Real.exp (-(cα + cβ) * ‖x‖ ^ 2) =
        Real.exp (-cα * ‖x‖ ^ 2) * Real.exp (-cβ * ‖x‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; ring
  rw [heq]
  exact integrable_poly_mul_gaussExp
    ((polySpace (Dα + Dβ)).add_mem (polySpace_mul_mem hprα hprβ)
      (polySpace_mul_mem hpiα hpiβ))
    (add_pos hcα hcβ)

private theorem ymCurvature_coord_decomp (g : CartanFamily) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) (x : EuclidSpacetime4) (μ ν : Fin 4) :
    ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x =
      ∑ α : ymPolyIdx (ymDimConn g K), (ymCoordPoly α c) • ymCurvPolyBasis g K α x μ ν := by
  let b := stdOrthonormalBasis ℝ (YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K))
  have hc_symm : (ymConnEquiv g K).symm c = ∑ i, (c i) • b i :=
    orthonormalBasis_repr_symm_eq_sum b c
  have hc_val : ((ymConnEquiv g K).symm c).val.1 = ∑ i, (c i) • (b i).val.1 := by
    rw [hc_symm]
    exact ymTransverse_coe_finset_sum Finset.univ (fun i => c i) b
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  dsimp only [ymCoordPoly, ymCurvPolyBasis]
  unfold ymCurvature ymBracketTerm
  rw [hc_val]
  congr 1
  · exact (ymLinearCurl_finset_sum Finset.univ (fun i => c i)
      (fun i => (b i).val.1) (fun i _ => (b i).val.2.1) x μ ν).1
  · simp only [Finset.sum_apply, Pi.smul_apply]
    exact suLieBracket_finset_sum Finset.univ Finset.univ
      (fun i => c i) (fun j => c j) (fun i => (b i).val.1 x μ) (fun j => (b j).val.1 x ν)

theorem ymActionAt_expand (g : CartanFamily) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymActionAt g K c = (scaleFreeKineticCoeff g K / 2) *
      ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K),
        (ymCoordPoly α c * ymCoordPoly β c) *
          (∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            hsMatInner (ymCurvPolyBasis g K α x μ ν) (ymCurvPolyBasis g K β x μ ν)) := by
  unfold ymActionAt
  congr 1
  have hpt : (fun x : EuclidSpacetime4 => ∑ μ : Fin 4, ∑ ν : Fin 4,
      hsNormSq (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) =
      fun x => ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K),
        (ymCoordPoly α c * ymCoordPoly β c) *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            hsMatInner (ymCurvPolyBasis g K α x μ ν) (ymCurvPolyBasis g K β x μ ν)) := by
    ext x
    simp_rw [ymCurvature_coord_decomp, ← hsMatInner_self, hsMatInner_finset_sum_bilin]
    conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext α; arg 2; ext μ; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
  rw [hpt, integral_finset_sum_zm Finset.univ _ fun α _ =>
    integrable_finset_sum_zm Finset.univ _ fun β _ =>
      (integrable_finset_sum_zm Finset.univ _ fun μ _ =>
        integrable_finset_sum_zm Finset.univ _ fun ν _ =>
          ymCurvPolyBasis_pair_int g K α β μ ν).const_mul _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finset_sum_zm Finset.univ _ fun β _ =>
    (integrable_finset_sum_zm Finset.univ _ fun μ _ =>
      integrable_finset_sum_zm Finset.univ _ fun ν _ =>
        ymCurvPolyBasis_pair_int g K α β μ ν).const_mul _]
  refine Finset.sum_congr rfl fun β _ => integral_const_mul _ _

/-- Continuity of the non-abelian Yang–Mills cutoff action `ymActionAt g K`. -/
theorem ymActionAt_continuous (g : CartanFamily) (K : ℕ) :
    Continuous (ymActionAt g K) := by
  rw [funext (ymActionAt_expand g K)]
  refine continuous_const.mul ?_
  refine cont_finset_sum_zm Finset.univ _ fun α _ =>
    cont_finset_sum_zm Finset.univ _ fun β _ => ?_
  exact ((ymCoordPoly_continuous α).mul (ymCoordPoly_continuous β)).mul continuous_const

/-- Integrability of the interacting Boltzmann weight and strict partition positivity `0 < Z_K`. -/
theorem ymActionWeight_integrable_and_partition_pos
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      Real.exp (-ymActionAt g K c)) ∧
    0 < spectralPathPartition (ymActionAt g K) := by
  obtain ⟨c_IR, hc_IR, hlow⟩ := ymActionAt_coercive_lower g hg K
  have hdom : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      Real.exp (-c_IR * ‖c‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_norm_space hc_IR
  have hcont : Continuous (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      Real.exp (-ymActionAt g K c)) :=
    Real.continuous_exp.comp (ymActionAt_continuous g K).neg
  have hint : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      Real.exp (-ymActionAt g K c)) := by
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun c => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (by linarith [hlow c])
  have hpos : 0 < ∫ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
      Real.exp (-ymActionAt g K c) :=
    integral_pos_of_integrable_nonneg_ne_zero (x := 0) hcont hint
      (fun _ => (Real.exp_pos _).le) (Real.exp_ne_zero _)
  exact ⟨hint, by simpa [spectralPathPartition] using hpos⟩

theorem ymSpectralPartition_pos (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    0 < spectralPathPartition (ymActionAt g K) :=
  (ymActionWeight_integrable_and_partition_pos g hg K).2

theorem ymSpectral_os0_unit (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    spectralPathExpectation (ymActionAt g K) (fun _ => (1 : ℂ)) = 1 := by
  have hp := ymActionWeight_integrable_and_partition_pos g hg K
  exact (spectralPathExpectation_unit_and_bound hp.1 hp.2
    continuous_const.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ => le_of_eq (norm_one (α := ℂ)))).1

/-- **Unconditional Stage 1 Construction** of the genuine `O(4)`-covariant transverse `𝔰𝔲(N)`
    continuum Yang–Mills truncation sequence on infinite flat `ℝ⁴` (`0 sorry`). -/
noncomputable def ymSpectralTruncationSequence
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    ScaleFreeSpectralTruncationSequence g where
  spine := scaleFreeContinuumSpine g hg
  gaugeGroup := scaleFreeGaugeGroup g hg
  repDim_matches_cartan := scaleFreeGaugeGroup_repDim_eq g hg
  cutoffSeq := scaleFreeCutoffAt g
  cutoff_tendsto_top := (scale_free_golden_uv_continuum g hg).2.2.2
  dimConn := ymDimConn g
  actionAt := ymActionAt g
  rotConnAt := ymRotConnAt g
  action_o4_invariant := ymActionAt_o4_invariant g
  schwartzObsAt := ymSchwartzObsAt g
  partition_pos := ymSpectralPartition_pos g hg
  spectral_os0_unit := ymSpectral_os0_unit g hg

-- =====================================================================
-- 8.  Stage 3: Finite-`K` Observable Integrability, `OS0`, `OS3`, & `O(4)` (`0 sorry`)
-- =====================================================================

/-- Polymorphic Gaussian domination `(1 + ‖v‖²)^m * exp(-c ‖v‖²) ≤ M * exp(-(c/2) ‖v‖²)` (`c > 0`). -/
theorem norm_pow_mul_exp_le_general {V : Type*} [SeminormedAddCommGroup V]
    (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ v : V,
      (1 + ‖v‖ ^ 2) ^ m * Real.exp (-c * ‖v‖ ^ 2) ≤ M * Real.exp (-(c / 2) * ‖v‖ ^ 2) := by
  set δ : ℝ := c / (2 * ((m : ℝ) + 1))
  have hδ : 0 < δ := div_pos hc (by positivity)
  set K₀ : ℝ := max 1 (1 / δ)
  have hK₀ : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨K₀ ^ m, pow_pos hK₀ m, fun v => ?_⟩
  have h1 : 1 + ‖v‖ ^ 2 ≤ K₀ * (1 + δ * ‖v‖ ^ 2) := by
    have hK1 : 1 ≤ K₀ := le_max_left _ _
    have hKδ : 1 ≤ K₀ * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
    nlinarith [sq_nonneg ‖v‖]
  have h2 : 1 + δ * ‖v‖ ^ 2 ≤ Real.exp (δ * ‖v‖ ^ 2) := by
    linarith [Real.add_one_le_exp (δ * ‖v‖ ^ 2)]
  have h3 : (1 + ‖v‖ ^ 2) ^ m ≤ K₀ ^ m * Real.exp ((m : ℝ) * δ * ‖v‖ ^ 2) := by
    calc (1 + ‖v‖ ^ 2) ^ m
        ≤ (K₀ * Real.exp (δ * ‖v‖ ^ 2)) ^ m :=
          pow_le_pow_left₀ (by positivity)
            (le_trans h1 (mul_le_mul_of_nonneg_left h2 hK₀.le)) m
      _ = K₀ ^ m * Real.exp ((m : ℝ) * (δ * ‖v‖ ^ 2)) := by rw [mul_pow, ← Real.exp_nat_mul]
      _ = K₀ ^ m * Real.exp ((m : ℝ) * δ * ‖v‖ ^ 2) := by ring_nf
  have hmδ : (m : ℝ) * δ ≤ c / 2 := by
    dsimp only [δ]
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hrew : (m : ℝ) * (c / (2 * ((m : ℝ) + 1))) =
        (c / 2) * ((m : ℝ) / ((m : ℝ) + 1)) := by field_simp [hne]
    rw [hrew]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((div_le_one (by positivity)).mpr (by linarith)) (by positivity))
      (le_of_eq (mul_one _))
  calc (1 + ‖v‖ ^ 2) ^ m * Real.exp (-c * ‖v‖ ^ 2)
      ≤ K₀ ^ m * Real.exp ((m : ℝ) * δ * ‖v‖ ^ 2) * Real.exp (-c * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = K₀ ^ m * Real.exp (((m : ℝ) * δ - c) * ‖v‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ K₀ ^ m * Real.exp (-(c / 2) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖]))
          (pow_nonneg hK₀.le m)

private theorem ymCurvPolyBasis_trace_integrable (g : CartanFamily) (K : ℕ)
    (α β : ymPolyIdx (ymDimConn g K)) (μ ν : Fin 4) :
    Integrable (fun x : EuclidSpacetime4 =>
      ‖Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)‖) ∧
    Continuous (fun x : EuclidSpacetime4 =>
      Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)) := by
  have hcont_entry : ∀ (γ : ymPolyIdx (ymDimConn g K)) (r s : Fin (lieMinRepDim g)),
      Continuous (fun x : EuclidSpacetime4 => ymCurvPolyBasis g K γ x μ ν r s) := by
    intro γ r s
    obtain ⟨Dγ, cγ, _, ⟨pr, hpr, hr⟩, ⟨pi, hpi, hi⟩⟩ := ymCurvPolyBasis_re_im g K γ μ ν r s
    have hz : (fun x => ymCurvPolyBasis g K γ x μ ν r s) =
        fun x => ((pr x * gaussExp cγ x : ℝ) : ℂ) +
          ((pi x * gaussExp cγ x : ℝ) : ℂ) * Complex.I := by
      ext x; rw [← hr x, ← hi x]; exact (Complex.re_add_im _).symm
    rw [hz]
    exact (Complex.continuous_ofReal.comp
        ((polySpace_contDiff hpr).continuous.mul (gaussExp_contDiff cγ).continuous)).add
      ((Complex.continuous_ofReal.comp
        ((polySpace_contDiff hpi).continuous.mul (gaussExp_contDiff cγ).continuous)).mul
        continuous_const)
  have hcont_tr : Continuous (fun x : EuclidSpacetime4 =>
      Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact cont_finset_sum_zm Finset.univ _ fun r _ =>
      cont_finset_sum_zm Finset.univ _ fun s _ =>
        (hcont_entry α r s).mul (hcont_entry β s r)
  refine ⟨?_, hcont_tr⟩
  -- Bound `‖tr(M * N)‖ ≤ ∑ r, ∑ s, ‖M r s‖ * ‖N s r‖ ≤ (1/2) hsNormSq M + (1/2) hsNormSq N`
  have hdom : Integrable (fun x : EuclidSpacetime4 =>
      hsMatInner (ymCurvPolyBasis g K α x μ ν) (ymCurvPolyBasis g K α x μ ν) +
        hsMatInner (ymCurvPolyBasis g K β x μ ν) (ymCurvPolyBasis g K β x μ ν)) :=
    (ymCurvPolyBasis_pair_int g K α α μ ν).add (ymCurvPolyBasis_pair_int g K β β μ ν)
  refine hdom.mono' (continuous_norm.comp hcont_tr).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), hsMatInner_self, hsMatInner_self]
  calc
    ‖Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)‖
        ≤ ∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
            ‖ymCurvPolyBasis g K α x μ ν r s‖ * ‖ymCurvPolyBasis g K β x μ ν s r‖ := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
          simpa [norm_mul] using norm_sum_le Finset.univ
            (fun s => ymCurvPolyBasis g K α x μ ν r s * ymCurvPolyBasis g K β x μ ν s r)
    _ ≤ ∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
          (‖ymCurvPolyBasis g K α x μ ν r s‖ ^ 2 +
            ‖ymCurvPolyBasis g K β x μ ν s r‖ ^ 2) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
          nlinarith [sq_nonneg (‖ymCurvPolyBasis g K α x μ ν r s‖ -
            ‖ymCurvPolyBasis g K β x μ ν s r‖)]
    _ = hsNormSq (ymCurvPolyBasis g K α x μ ν) +
          hsNormSq (ymCurvPolyBasis g K β x μ ν) := by
          simp only [Finset.sum_add_distrib, hsNormSq]
          congr 1
          exact Finset.sum_comm

private theorem ymSmearBasisPair_integrable (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) (α β : ymPolyIdx (ymDimConn g K)) :
    Integrable (fun x : EuclidSpacetime4 =>
      f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)) := by
  have hsum_eq : (fun x : EuclidSpacetime4 =>
      f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)) =
      fun x => ∑ μ : Fin 4, ∑ ν : Fin 4,
        f x * Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν) := by
    ext x; simp [Finset.mul_sum]
  rw [hsum_eq]
  refine integrable_finset_sum_zm Finset.univ _ fun μ _ =>
    integrable_finset_sum_zm Finset.univ _ fun ν _ => ?_
  obtain ⟨hint_n, hcont_tr⟩ := ymCurvPolyBasis_trace_integrable g K α β μ ν
  have hdom := hint_n.const_mul (SchwartzMap.seminorm ℂ 0 0 f)
  refine hdom.mono' (f.continuous.mul hcont_tr).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ f x) (norm_nonneg _)

/-- Exact finite basis expansion of `ymRawSmearCurvature g K f c`. -/
theorem ymRawSmearCurvature_expand (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymRawSmearCurvature g K f c =
      ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K),
        ((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
          (∫ x : EuclidSpacetime4,
            f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
              Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)) := by
  unfold ymRawSmearCurvature
  have hpt : (fun x : EuclidSpacetime4 =>
      f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
          ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) =
      fun x => ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K),
        ((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
          (f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
            Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)) := by
    ext x
    simp_rw [ymCurvature_coord_decomp]
    have htr : ∀ μ ν : Fin 4,
        Matrix.trace ((∑ α, (ymCoordPoly α c) • ymCurvPolyBasis g K α x μ ν) *
          (∑ β, (ymCoordPoly β c) • ymCurvPolyBasis g K β x μ ν)) =
        ∑ α, ∑ β, ((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
          Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν) := by
      intro μ ν
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      have hsm : ((ymCoordPoly α c) • ymCurvPolyBasis g K α x μ ν) *
          ((ymCoordPoly β c) • ymCurvPolyBasis g K β x μ ν) =
          (ymCoordPoly α c * ymCoordPoly β c) •
            (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν) := by
        ext r s
        simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul,
          Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsm, Matrix.trace_smul, Complex.real_smul]
    simp_rw [htr]
    conv_lhs => arg 2; arg 2; ext μ; rw [Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext α; arg 2; ext μ; rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext α; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [← Finset.mul_sum]
    ring
  rw [hpt, integral_finset_sum_zm Finset.univ _ fun α _ =>
    integrable_finset_sum_zm Finset.univ _ fun β _ =>
      (ymSmearBasisPair_integrable g K f α β).const_mul _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finset_sum_zm Finset.univ _ fun β _ =>
    (ymSmearBasisPair_integrable g K f α β).const_mul _]
  refine Finset.sum_congr rfl fun β _ => integral_const_mul _ _

/-- Continuity of `ymRawSmearCurvature g K f` (`0 sorry`). -/
theorem ymRawSmearCurvature_continuous (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    Continuous (ymRawSmearCurvature g K f) := by
  rw [funext (ymRawSmearCurvature_expand g K f)]
  refine cont_finset_sum_zm Finset.univ _ fun α _ =>
    cont_finset_sum_zm Finset.univ _ fun β _ => ?_
  exact (Complex.continuous_ofReal.comp
    ((ymCoordPoly_continuous α).mul (ymCoordPoly_continuous β))).mul continuous_const

/-- Continuity of tadpole-centered `ymSmearCurvature g K f` (`0 sorry`). -/
theorem ymSmearCurvature_continuous (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    Continuous (ymSmearCurvature g K f) := by
  unfold ymSmearCurvature
  exact (ymRawSmearCurvature_continuous g K f).sub continuous_const

/-- Continuity of `ymSchwartzObsAt g K n f` (`0 sorry`). -/
theorem ymSchwartzObsAt_continuous (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    Continuous (ymSchwartzObsAt g K n f) := by
  unfold ymSchwartzObsAt
  exact cont_finset_prod_zm Finset.univ _ fun i _ => ymSmearCurvature_continuous g K (f i)

/-- Pointwise integrability of the `ℝ⁴` smear integrand for any fixed connection `c`. -/
theorem ymSmearIntegrand_integrable (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    Integrable (fun x : EuclidSpacetime4 =>
      f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
          ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) := by
  have hpt : (fun x : EuclidSpacetime4 =>
      f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
          ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) =
      fun x => ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K),
        ((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
          (f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
            Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)) := by
    ext x
    simp_rw [ymCurvature_coord_decomp]
    have htr : ∀ μ ν : Fin 4,
        Matrix.trace ((∑ α, (ymCoordPoly α c) • ymCurvPolyBasis g K α x μ ν) *
          (∑ β, (ymCoordPoly β c) • ymCurvPolyBasis g K β x μ ν)) =
        ∑ α, ∑ β, ((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
          Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν) := by
      intro μ ν
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      have hsm : ((ymCoordPoly α c) • ymCurvPolyBasis g K α x μ ν) *
          ((ymCoordPoly β c) • ymCurvPolyBasis g K β x μ ν) =
          (ymCoordPoly α c * ymCoordPoly β c) •
            (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν) := by
        ext r s
        simp only [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul,
          Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by ring
      rw [hsm, Matrix.trace_smul, Complex.real_smul]
    simp_rw [htr]
    conv_lhs => arg 2; arg 2; ext μ; rw [Finset.sum_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext α; arg 2; ext μ; rw [Finset.sum_comm]
    conv_lhs => arg 2; arg 2; ext α; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [← Finset.mul_sum]
    ring
  rw [hpt]
  exact integrable_finset_sum_zm Finset.univ _ fun α _ =>
    integrable_finset_sum_zm Finset.univ _ fun β _ =>
      (ymSmearBasisPair_integrable g K f α β).const_mul _

/-- Polynomial growth bound `‖ymRawSmearCurvature g K f c‖ ≤ C_{K,f} * (1 + ‖c‖²)²` (`0 sorry`). -/
theorem ymRawSmearCurvature_poly_bound (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
        ‖ymRawSmearCurvature g K f c‖ ≤ C * (1 + ‖c‖ ^ 2) ^ 2 := by
  let coeff : ymPolyIdx (ymDimConn g K) → ymPolyIdx (ymDimConn g K) → ℂ :=
    fun α β => ∫ x : EuclidSpacetime4,
      f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)
  refine ⟨∑ α, ∑ β, ‖coeff α β‖,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _, fun c => ?_⟩
  rw [ymRawSmearCurvature_expand g K f c, Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun α _ => ?_)
  rw [Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun β _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm ‖coeff α β‖, sq]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact mul_le_mul (ymCoordPoly_abs_le α c) (ymCoordPoly_abs_le β c)
    (abs_nonneg _) (by positivity)

/-- Integrability of `ymRawSmearCurvature g K f` against the Boltzmann weight (`0 sorry`). -/
theorem ymRawSmearCurvature_integrable (g : CartanFamily) (hg : isValidCompactSimple g)
    (K : ℕ) (f : 𝓢(EuclidSpacetime4, ℂ)) :
    Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ)) := by
  obtain ⟨c_IR, hc_IR, hcoerc⟩ := ymActionAt_coercive_lower g hg K
  obtain ⟨C, hC_nn, hpoly⟩ := ymRawSmearCurvature_poly_bound g K f
  obtain ⟨M, _, hexp_dom⟩ :=
    norm_pow_mul_exp_le_general (V := EuclideanSpace ℝ (Fin (ymDimConn g K))) 2 hc_IR
  have hdom : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      (C * M) * Real.exp (-(c_IR / 2) * ‖c‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm_space (half_pos hc_IR)).const_mul (C * M)
  have hcont : Continuous (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ)) :=
    (ymRawSmearCurvature_continuous g K f).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (ymActionAt_continuous g K).neg))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun c => ?_)
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hw_le : Real.exp (-ymActionAt g K c) ≤ Real.exp (-c_IR * ‖c‖ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith [hcoerc c])
  calc ‖ymRawSmearCurvature g K f c‖ * Real.exp (-ymActionAt g K c)
      ≤ (C * (1 + ‖c‖ ^ 2) ^ 2) * Real.exp (-c_IR * ‖c‖ ^ 2) :=
        mul_le_mul (hpoly c) hw_le (Real.exp_pos _).le (by positivity)
    _ ≤ C * (M * Real.exp (-(c_IR / 2) * ‖c‖ ^ 2)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hexp_dom c) hC_nn
    _ = (C * M) * Real.exp (-(c_IR / 2) * ‖c‖ ^ 2) := by ring

/-- Polynomial growth bound `‖ymSmearCurvature g K f c‖ ≤ C_{K,f} * (1 + ‖c‖²)²` (`0 sorry`). -/
theorem ymSmearCurvature_poly_bound (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
        ‖ymSmearCurvature g K f c‖ ≤ C * (1 + ‖c‖ ^ 2) ^ 2 := by
  obtain ⟨Craw, hCraw_nn, hraw⟩ := ymRawSmearCurvature_poly_bound g K f
  refine ⟨Craw + ‖ymSmearTadpole g K f‖,
    add_nonneg hCraw_nn (norm_nonneg _), fun c => ?_⟩
  unfold ymSmearCurvature
  have h1 : (1 : ℝ) ≤ (1 + ‖c‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖c‖]
  calc ‖ymRawSmearCurvature g K f c - ymSmearTadpole g K f‖
      ≤ ‖ymRawSmearCurvature g K f c‖ + ‖ymSmearTadpole g K f‖ := norm_sub_le _ _
    _ ≤ Craw * (1 + ‖c‖ ^ 2) ^ 2 + ‖ymSmearTadpole g K f‖ * (1 + ‖c‖ ^ 2) ^ 2 :=
        add_le_add (hraw c) (le_mul_of_one_le_right (norm_nonneg _) h1)
    _ = (Craw + ‖ymSmearTadpole g K f‖) * (1 + ‖c‖ ^ 2) ^ 2 := by ring

/-- Polynomial growth bound `‖ymSchwartzObsAt g K n f c‖ ≤ C * (1 + ‖c‖²)^{2n}` (`0 sorry`). -/
theorem ymSchwartzObsAt_poly_bound (g : CartanFamily) (K : ℕ) :
    ∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
          ‖ymSchwartzObsAt g K n f c‖ ≤ C * (1 + ‖c‖ ^ 2) ^ (2 * n) := by
  intro n f
  choose C hC_nn hC_bd using fun i : Fin n => ymSmearCurvature_poly_bound g K (f i)
  refine ⟨∏ i : Fin n, C i, Finset.prod_nonneg fun i _ => hC_nn i, fun c => ?_⟩
  unfold ymSchwartzObsAt
  rw [norm_prod]
  have hprod : (∏ i : Fin n, ‖ymSmearCurvature g K (f i) c‖) ≤
      ∏ i : Fin n, (C i * (1 + ‖c‖ ^ 2) ^ 2) := by
    gcongr with i _
    exact hC_bd i c
  refine le_trans hprod (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- **Moment Integrability of Non-Abelian `ymSchwartzObsAt` against `exp(-ymActionAt)` (`0 sorry`)**:
    Every `n`-point smeared curvature observable is Lebesgue-integrable against the non-abelian
    Boltzmann weight `exp(-ymActionAt g K c)` on `V_K^⊥`! -/
theorem ymSchwartzObsAt_integrable (g : CartanFamily) (hg : isValidCompactSimple g)
    (K : ℕ) (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      ymSchwartzObsAt g K n f c * (Real.exp (-ymActionAt g K c) : ℂ)) := by
  obtain ⟨c_IR, hc_IR, hcoerc⟩ := ymActionAt_coercive_lower g hg K
  obtain ⟨C, hC_nn, hpoly⟩ := ymSchwartzObsAt_poly_bound g K n f
  obtain ⟨M, hM, hexp_dom⟩ :=
    norm_pow_mul_exp_le_general (V := EuclideanSpace ℝ (Fin (ymDimConn g K))) (2 * n) hc_IR
  have hdom : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      (C * M) * Real.exp (-(c_IR / 2) * ‖c‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm_space (half_pos hc_IR)).const_mul (C * M)
  have hcont : Continuous (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      ymSchwartzObsAt g K n f c * (Real.exp (-ymActionAt g K c) : ℂ)) :=
    (ymSchwartzObsAt_continuous g K n f).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (ymActionAt_continuous g K).neg))
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun c => ?_)
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hw_le : Real.exp (-ymActionAt g K c) ≤ Real.exp (-c_IR * ‖c‖ ^ 2) :=
    Real.exp_le_exp.mpr (by linarith [hcoerc c])
  calc ‖ymSchwartzObsAt g K n f c‖ * Real.exp (-ymActionAt g K c)
      ≤ (C * (1 + ‖c‖ ^ 2) ^ (2 * n)) * Real.exp (-c_IR * ‖c‖ ^ 2) :=
        mul_le_mul (hpoly c) hw_le (Real.exp_pos _).le (by positivity)
    _ ≤ C * (M * Real.exp (-(c_IR / 2) * ‖c‖ ^ 2)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hexp_dom c) hC_nn
    _ = (C * M) * Real.exp (-(c_IR / 2) * ‖c‖ ^ 2) := by ring

/-- **Finite-`K` OS0a**: Vacuum normalization `ymSpectralSchwinger g K 0 ![] = 1` (`0 sorry`). -/
theorem ymSpectralSchwinger_os0_unit
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    ymSpectralSchwinger g K 0 ![] = 1 := by
  unfold ymSpectralSchwinger
  have hobs : ymSchwartzObsAt g K 0 ![] = fun _ => (1 : ℂ) := by
    ext c; unfold ymSchwartzObsAt; simp
  rw [hobs]
  exact ymSpectral_os0_unit g hg K

theorem ymRawSmearCurvature_add (g : CartanFamily) (K : ℕ)
    (g₁ g₂ : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymRawSmearCurvature g K (g₁ + g₂) c =
      ymRawSmearCurvature g K g₁ c + ymRawSmearCurvature g K g₂ c := by
  unfold ymRawSmearCurvature
  have heq : (fun x : EuclidSpacetime4 =>
      (g₁ + g₂) x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
          ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) =
      (fun x => g₁ x * ∑ μ, ∑ ν,
        Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
          ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) +
      (fun x => g₂ x * ∑ μ, ∑ ν,
        Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
          ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) := by
    ext x; simp [add_mul]
  rw [heq]
  exact integral_add (ymSmearIntegrand_integrable g K g₁ c)
    (ymSmearIntegrand_integrable g K g₂ c)

theorem ymSmearTadpole_add (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (g₁ g₂ : 𝓢(EuclidSpacetime4, ℂ)) :
    ymSmearTadpole g K (g₁ + g₂) = ymSmearTadpole g K g₁ + ymSmearTadpole g K g₂ := by
  unfold ymSmearTadpole spectralPathExpectation
  have heq : (fun c => ymRawSmearCurvature g K (g₁ + g₂) c *
      (Real.exp (-ymActionAt g K c) : ℂ)) =
      fun c => ymRawSmearCurvature g K g₁ c * (Real.exp (-ymActionAt g K c) : ℂ) +
        ymRawSmearCurvature g K g₂ c * (Real.exp (-ymActionAt g K c) : ℂ) := by
    ext c; rw [ymRawSmearCurvature_add, add_mul]
  rw [heq, integral_add (ymRawSmearCurvature_integrable g hg K g₁)
    (ymRawSmearCurvature_integrable g hg K g₂), mul_add]

theorem ymSmearCurvature_add (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (g₁ g₂ : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymSmearCurvature g K (g₁ + g₂) c =
      ymSmearCurvature g K g₁ c + ymSmearCurvature g K g₂ c := by
  unfold ymSmearCurvature
  rw [ymRawSmearCurvature_add, ymSmearTadpole_add g hg]
  ring

theorem ymRawSmearCurvature_smul (g : CartanFamily) (K : ℕ)
    (a : ℂ) (g₁ : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymRawSmearCurvature g K (a • g₁) c = a * ymRawSmearCurvature g K g₁ c := by
  unfold ymRawSmearCurvature
  have heq : (fun x : EuclidSpacetime4 =>
      (a • g₁) x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
          ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) =
      fun x => a * (g₁ x * ∑ μ, ∑ ν,
        Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
          ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) := by
    ext x; simp [mul_assoc]
  rw [heq, integral_const_mul]

theorem ymSmearTadpole_smul (g : CartanFamily) (K : ℕ)
    (a : ℂ) (g₁ : 𝓢(EuclidSpacetime4, ℂ)) :
    ymSmearTadpole g K (a • g₁) = a * ymSmearTadpole g K g₁ := by
  unfold ymSmearTadpole spectralPathExpectation
  have heq : (fun c => ymRawSmearCurvature g K (a • g₁) c *
      (Real.exp (-ymActionAt g K c) : ℂ)) =
      fun c => a * (ymRawSmearCurvature g K g₁ c *
        (Real.exp (-ymActionAt g K c) : ℂ)) := by
    ext c; rw [ymRawSmearCurvature_smul, mul_assoc]
  rw [heq, integral_const_mul, mul_left_comm]

theorem ymSmearCurvature_smul (g : CartanFamily) (K : ℕ)
    (a : ℂ) (g₁ : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymSmearCurvature g K (a • g₁) c = a * ymSmearCurvature g K g₁ c := by
  unfold ymSmearCurvature
  rw [ymRawSmearCurvature_smul, ymSmearTadpole_smul, mul_sub]

/-- **Exact Finite-`K` 1-Point UV Tadpole Centering (`0 sorry`)**:
    `ymSpectralSchwinger g K 1 ![f] = 0` at every shell `K`! -/
theorem ymSpectralSchwinger_one_eq_zero
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    ymSpectralSchwinger g K 1 ![f] = 0 := by
  have hw_int : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      (Real.exp (-ymActionAt g K c) : ℂ)) :=
    (ymActionWeight_integrable_and_partition_pos g hg K).1.ofReal
  have hobs : ∀ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
      ymSchwartzObsAt g K 1 ![f] c * (Real.exp (-ymActionAt g K c) : ℂ) =
        ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ) -
          ymSmearTadpole g K f * ((1 : ℂ) * (Real.exp (-ymActionAt g K c) : ℂ)) := by
    intro c
    unfold ymSchwartzObsAt ymSmearCurvature
    rw [Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero]
    ring
  have hunit := ymSpectral_os0_unit g hg K
  unfold ymSpectralSchwinger spectralPathExpectation at hunit ⊢
  simp_rw [hobs]
  have hw_int1 : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      (1 : ℂ) * (Real.exp (-ymActionAt g K c) : ℂ)) := by
    simpa only [one_mul] using hw_int
  rw [integral_sub (ymRawSmearCurvature_integrable g hg K f)
      (hw_int1.const_mul (ymSmearTadpole g K f)),
    integral_const_mul, mul_sub, ← mul_assoc ( _ : ℂ) (ymSmearTadpole g K f),
    mul_comm ((spectralPathPartition (ymActionAt g K) : ℂ)⁻¹) (ymSmearTadpole g K f),
    mul_assoc (ymSmearTadpole g K f), hunit, mul_one]
  unfold ymSmearTadpole spectralPathExpectation
  exact sub_self _

theorem ymSpectralSchwinger_fin0_eq_one
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : Fin 0 → 𝓢(EuclidSpacetime4, ℂ)) :
    ymSpectralSchwinger g K 0 f = 1 := by
  have hf : f = ![] := Subsingleton.elim f ![]
  rw [hf]
  exact ymSpectralSchwinger_os0_unit g hg K

theorem ymSpectralSchwinger_fin1_eq_zero
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : Fin 1 → 𝓢(EuclidSpacetime4, ℂ)) :
    ymSpectralSchwinger g K 1 f = 0 := by
  have hf : f = ![f 0] := by ext i; fin_cases i; rfl
  rw [hf]
  exact ymSpectralSchwinger_one_eq_zero g hg K (f 0)

/-- **Finite-`K` OS0b (Additivity)**: Slotwise additivity of `ymSpectralSchwinger` (`0 sorry`). -/
theorem ymSpectralSchwinger_os0_add_slot
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (n : ℕ) (i : Fin n) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (g₁ g₂ : 𝓢(EuclidSpacetime4, ℂ)) :
    ymSpectralSchwinger g K n (Function.update f i (g₁ + g₂)) =
      ymSpectralSchwinger g K n (Function.update f i g₁) +
        ymSpectralSchwinger g K n (Function.update f i g₂) := by
  unfold ymSpectralSchwinger spectralPathExpectation
  have hobs : ∀ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
      ymSchwartzObsAt g K n (Function.update f i (g₁ + g₂)) c =
        ymSchwartzObsAt g K n (Function.update f i g₁) c +
          ymSchwartzObsAt g K n (Function.update f i g₂) c := by
    intro c
    unfold ymSchwartzObsAt
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest1 : (∏ j ∈ Finset.univ.erase i,
        ymSmearCurvature g K (Function.update f i (g₁ + g₂) j) c) =
        ∏ j ∈ Finset.univ.erase i, ymSmearCurvature g K (f j) c :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hrest2 : (∏ j ∈ Finset.univ.erase i,
        ymSmearCurvature g K (Function.update f i g₁ j) c) =
        ∏ j ∈ Finset.univ.erase i, ymSmearCurvature g K (f j) c :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hrest3 : (∏ j ∈ Finset.univ.erase i,
        ymSmearCurvature g K (Function.update f i g₂ j) c) =
        ∏ j ∈ Finset.univ.erase i, ymSmearCurvature g K (f j) c :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_self, Function.update_self, Function.update_self,
      hrest1, hrest2, hrest3, ymSmearCurvature_add g hg, add_mul]
  have hint_eq : (fun c => ymSchwartzObsAt g K n (Function.update f i (g₁ + g₂)) c *
      (Real.exp (-ymActionAt g K c) : ℂ)) =
      fun c => ymSchwartzObsAt g K n (Function.update f i g₁) c *
        (Real.exp (-ymActionAt g K c) : ℂ) +
      ymSchwartzObsAt g K n (Function.update f i g₂) c *
        (Real.exp (-ymActionAt g K c) : ℂ) := by
    ext c; rw [hobs c, add_mul]
  rw [hint_eq, integral_add (ymSchwartzObsAt_integrable g hg K n _)
    (ymSchwartzObsAt_integrable g hg K n _), mul_add]

/-- **Finite-`K` OS0b (Scalar Multiplication)**: Slotwise `ℂ`-linearity (`0 sorry`). -/
theorem ymSpectralSchwinger_os0_smul_slot
    (g : CartanFamily) (K : ℕ)
    (n : ℕ) (i : Fin n) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (a : ℂ) (g₁ : 𝓢(EuclidSpacetime4, ℂ)) :
    ymSpectralSchwinger g K n (Function.update f i (a • g₁)) =
      a * ymSpectralSchwinger g K n (Function.update f i g₁) := by
  unfold ymSpectralSchwinger spectralPathExpectation
  have hobs : ∀ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
      ymSchwartzObsAt g K n (Function.update f i (a • g₁)) c =
        a * ymSchwartzObsAt g K n (Function.update f i g₁) c := by
    intro c
    unfold ymSchwartzObsAt
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        ymSmearCurvature g K (Function.update f i (a • g₁) j) c) =
        ∏ j ∈ Finset.univ.erase i,
          ymSmearCurvature g K (Function.update f i g₁ j) c :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
          Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Function.update_self, Function.update_self, hrest, ymSmearCurvature_smul, mul_assoc]
  have hint_eq : (fun c => ymSchwartzObsAt g K n (Function.update f i (a • g₁)) c *
      (Real.exp (-ymActionAt g K c) : ℂ)) =
      fun c => a * (ymSchwartzObsAt g K n (Function.update f i g₁) c *
        (Real.exp (-ymActionAt g K c) : ℂ)) := by
    ext c; rw [hobs c, mul_assoc]
  rw [hint_eq, integral_const_mul, mul_left_comm]

theorem ymRawSmearCurvature_conj (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    (starRingEnd ℂ) (ymRawSmearCurvature g K f c) =
      ymRawSmearCurvature g K (conjSchwartzCLM f) c := by
  unfold ymRawSmearCurvature
  rw [← integral_conj]
  apply congrArg (MeasureTheory.integral volume)
  funext x
  rw [map_mul, conjSchwartzCLM_apply]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact su_trace_sq_conj
    (ymCurvature_mem_su ((ymConnEquiv g K).symm c).val.2.1 μ ν x).1

theorem ymSmearTadpole_conj (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    (starRingEnd ℂ) (ymSmearTadpole g K f) =
      ymSmearTadpole g K (conjSchwartzCLM f) := by
  unfold ymSmearTadpole spectralPathExpectation
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  apply congrArg (((spectralPathPartition (ymActionAt g K) : ℂ)⁻¹) * ·)
  apply congrArg (MeasureTheory.integral volume)
  funext c
  rw [map_mul, Complex.conj_ofReal, ymRawSmearCurvature_conj]

theorem ymSmearCurvature_conj (g : CartanFamily) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    (starRingEnd ℂ) (ymSmearCurvature g K f c) =
      ymSmearCurvature g K (conjSchwartzCLM f) c := by
  unfold ymSmearCurvature
  rw [map_sub, ymRawSmearCurvature_conj, ymSmearTadpole_conj]

/-- **Finite-`K` OS0c (Hermiticity)**: `(starRingEnd ℂ) (S_K n f) = S_K n (conj f)` (`0 sorry`). -/
theorem ymSpectralSchwinger_os0_hermitian
    (g : CartanFamily) (K : ℕ)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    (starRingEnd ℂ) (ymSpectralSchwinger g K n f) =
      ymSpectralSchwinger g K n (fun i => conjSchwartzCLM (f i)) := by
  unfold ymSpectralSchwinger spectralPathExpectation
  rw [map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  apply congrArg (((spectralPathPartition (ymActionAt g K) : ℂ)⁻¹) * ·)
  apply congrArg (MeasureTheory.integral volume)
  funext c
  rw [map_mul, Complex.conj_ofReal]
  apply congrArg (· * (Real.exp (-ymActionAt g K c) : ℂ))
  unfold ymSchwartzObsAt
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => ymSmearCurvature_conj g K (f i) c

/-- **Finite-`K` OS3 (Permutation Symmetry)**: `S_K n (f ∘ σ) = S_K n f` (`0 sorry`). -/
theorem ymSpectralSchwinger_os3_symmetric
    (g : CartanFamily) (K : ℕ)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ymSpectralSchwinger g K n (f ∘ σ) = ymSpectralSchwinger g K n f := by
  have hobs : ymSchwartzObsAt g K n (f ∘ σ) = ymSchwartzObsAt g K n f := by
    funext c
    unfold ymSchwartzObsAt
    exact Equiv.prod_comp σ (fun i => ymSmearCurvature g K (f i) c)
  unfold ymSpectralSchwinger
  rw [hobs]

/-- Exact finite-`K` `O(4)` covariance of `ymRawSmearCurvature` (`0 sorry`). -/
theorem ymRawSmearCurvature_o4_covariant (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymRawSmearCurvature g K (euclidSchwartzCLM R 0 f) (ymRotConnAt g K R c) =
      ymRawSmearCurvature g K f c := by
  have hsymm : (ymConnEquiv g K).symm (ymRotConnAt g K R c) =
      rotTransverse (lieMinRepDim g) (ymShellDegree g K) R
        ((ymConnEquiv g K).symm c) := by
    unfold ymRotConnAt
    rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  unfold ymRawSmearCurvature
  rw [hsymm]
  set A := (ymConnEquiv g K).symm c
  have hpt : (fun x : EuclidSpacetime4 =>
      euclidSchwartzCLM R 0 f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvature (rotField1Form R A.val.1) μ ν x *
          ymCurvature (rotField1Form R A.val.1) μ ν x)) =
      fun x => f (R.symm x) * ∑ ρ : Fin 4, ∑ σ : Fin 4,
        Matrix.trace (ymCurvature A.val.1 ρ σ (R.symm x) *
          ymCurvature A.val.1 ρ σ (R.symm x)) := by
    ext x
    rw [euclidSchwartzCLM_apply, sub_zero,
      (ymCurvature_hsNormSq_and_trace_o4 R A.val.2.1 x).2]
  change (∫ x : EuclidSpacetime4,
      euclidSchwartzCLM R 0 f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
        Matrix.trace (ymCurvature (rotField1Form R A.val.1) μ ν x *
          ymCurvature (rotField1Form R A.val.1) μ ν x)) = _
  rw [hpt]
  exact R.symm.measurePreserving.integral_comp
    R.symm.toHomeomorph.measurableEmbedding
    (fun y => f y * ∑ ρ : Fin 4, ∑ σ : Fin 4,
      Matrix.trace (ymCurvature A.val.1 ρ σ y * ymCurvature A.val.1 ρ σ y))

/-- Exact `O(4)` invariance of the UV tadpole `ymSmearTadpole` (`0 sorry`). -/
theorem ymSmearTadpole_o4_invariant (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    ymSmearTadpole g K (euclidSchwartzCLM R 0 f) = ymSmearTadpole g K f := by
  have hfn : (fun c => ymRawSmearCurvature g K (euclidSchwartzCLM R 0 f)
      (ymRotConnAt g K R c)) = ymRawSmearCurvature g K f :=
    funext (ymRawSmearCurvature_o4_covariant g K R f)
  unfold ymSmearTadpole
  rw [← hfn]
  exact (spectralPathExpectation_isometry_invariant (ymRotConnAt g K R)
    (ymActionAt_o4_invariant g K R)
    (ymRawSmearCurvature g K (euclidSchwartzCLM R 0 f))).symm

/-- **Exact Finite-`K` `O(4)` Covariance of Tadpole-Centered `ymSmearCurvature` (`0 sorry`)**:
    Rotating the Schwartz test function by `R ∈ O(4)` equals rotating the connection by `R⁻¹`! -/
theorem ymSmearCurvature_o4_covariant (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymSmearCurvature g K (euclidSchwartzCLM R 0 f) (ymRotConnAt g K R c) =
      ymSmearCurvature g K f c := by
  unfold ymSmearCurvature
  rw [ymRawSmearCurvature_o4_covariant, ymSmearTadpole_o4_invariant]

theorem ymSchwartzObsAt_o4_covariant (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymSchwartzObsAt g K n (fun i => euclidSchwartzCLM R 0 (f i)) (ymRotConnAt g K R c) =
      ymSchwartzObsAt g K n f c := by
  unfold ymSchwartzObsAt
  exact Finset.prod_congr rfl fun i _ => ymSmearCurvature_o4_covariant g K R (f i) c

/-- **Exact Finite-`K` `O(4)` Invariance of `ymSpectralSchwinger` (`0 sorry`)**:
    `ymSpectralSchwinger g K n (R • f) = ymSpectralSchwinger g K n f` at EVERY finite shell `K`! -/
theorem ymSpectralSchwinger_o4_invariant (g : CartanFamily) (K : ℕ)
    (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ymSpectralSchwinger g K n (fun i => euclidSchwartzCLM R 0 (f i)) =
      ymSpectralSchwinger g K n f := by
  have hfn : (fun c => ymSchwartzObsAt g K n
      (fun i => euclidSchwartzCLM R 0 (f i)) (ymRotConnAt g K R c)) =
      ymSchwartzObsAt g K n f :=
    funext (ymSchwartzObsAt_o4_covariant g K R n f)
  unfold ymSpectralSchwinger
  rw [← hfn]
  exact (spectralPathExpectation_isometry_invariant (ymRotConnAt g K R)
    (ymActionAt_o4_invariant g K R)
    (ymSchwartzObsAt g K n (fun i => euclidSchwartzCLM R 0 (f i)))).symm

-- =====================================================================
-- 9.  Stage 2 & 3: Positive-Time Probe, Mollifier, AF Constant, &
--     Continuum Limit Architecture (`0 sorry` Definitions & Transfers)
-- =====================================================================

/-- Smooth positive-time bump centered at `(2, 0, 0, 0) ∈ ℝ⁴₊` with support `ball (2,0,0,0) 1 ⊂ {x₀ > 1}`. -/
noncomputable def ymExcBump : ContDiffBump (timeShiftVec 2) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Positive-time glueball probe `ymExcSchwartz ∈ 𝓢(ℝ⁴, ℂ)`. -/
noncomputable def ymExcSchwartz : 𝓢(EuclidSpacetime4, ℂ) :=
  (ymExcBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp ymExcBump.contDiff)

/-- Certified positive-time Schwartz probe `ymExcTest ∈ PosTimeSchwartz4` (`0 sorry`). -/
noncomputable def ymExcTest : PosTimeSchwartz4 :=
  ⟨ymExcSchwartz, fun x hx => by
    change ((ymExcBump x : ℝ) : ℂ) = 0
    suffices ymExcBump x = 0 by simp [this]
    apply ymExcBump.zero_of_le_dist
    change (1 : ℝ) ≤ dist x (timeShiftVec 2)
    rw [dist_eq_norm]
    have h0 : (x - timeShiftVec 2) 0 = x 0 - 2 := by simp [timeShiftVec_apply]
    have hsq0 : (4 : ℝ) ≤ ((x - timeShiftVec 2) 0) ^ 2 := by
      rw [h0]; nlinarith
    have hsq_norm : ((x - timeShiftVec 2) 0) ^ 2 ≤ ‖x - timeShiftVec 2‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
    nlinarith [norm_nonneg (x - timeShiftVec 2)]⟩

theorem ymExcTest_at_two_eq_one : ymExcTest.1 (timeShiftVec 2) = 1 := by
  change ((ymExcBump (timeShiftVec 2) : ℝ) : ℂ) = 1
  rw [ymExcBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 2))]
  simp

/-- **Continuum `n`-Point Schwinger Hierarchy (`ymContinuumSchwingerN`)**:
    Defined directly as the `K → ∞` limit of `spectralPathExpectation (ymActionAt g K) (ymSchwartzObsAt g K n f)`. -/
noncomputable def ymContinuumSchwingerN (g : CartanFamily) (n : ℕ)
    (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) : ℂ :=
  limUnder Filter.atTop (fun K : ℕ => ymSpectralSchwinger g K n f)

/-- Vacuum-subtracted positive-time excited glueball test vector `(-S₁(excTest), excTest)`. -/
noncomputable def ymExcState (g : CartanFamily) : ℂ × PosTimeSchwartz4 :=
  (-ymContinuumSchwingerN g 1 ![ymExcTest.1], ymExcTest)

/-- Set of short-time OS Dirichlet difference quotients of `ymExcState g`. -/
def ymExcQuotSet (g : CartanFamily) : Set ℝ :=
  { q : ℝ | ∃ (t : ℝ) (ht : 0 < t),
    q = ((schwingerOSPairing (ymContinuumSchwingerN g) (ymExcState g) (ymExcState g)).re -
      (schwingerOSPairing (ymContinuumSchwingerN g) (ymExcState g)
        ((ymExcState g).1, posTimeShiftLM t (le_of_lt ht) (ymExcState g).2)).re) / t }

noncomputable def ymExcitedEnergyUpper (g : CartanFamily) : ℝ :=
  sSup (ymExcQuotSet g)

/-- **Exact Continuum 1-Point Centering (`0 sorry`)**:
    `ymContinuumSchwingerN g 1 ![f] = 0` unconditionally (zero `sorry` dependency!). -/
theorem ymContinuumSchwingerN_one_eq_zero
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    ymContinuumSchwingerN g 1 ![f] = 0 := by
  unfold ymContinuumSchwingerN
  have hconst : (fun K : ℕ => ymSpectralSchwinger g K 1 ![f]) = fun _ => (0 : ℂ) :=
    funext fun K => ymSpectralSchwinger_one_eq_zero g hg K f
  rw [hconst]
  exact (tendsto_const_nhds (x := (0 : ℂ))).limUnder_eq

-- =====================================================================
-- 10. Shell comparison on one `ℝ⁴` and the high-degree mode integral
-- =====================================================================

/-- Coordinate form of `ymShellIncl`: the lower shell sits inside the higher shell
through the `L²(ℝ⁴)` orthonormal charts. -/
noncomputable def ymCoordShellIncl (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    EuclideanSpace ℝ (Fin (ymDimConn g K)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (ymDimConn g L)) :=
  (ymConnEquiv g L).toLinearIsometry.comp
    ((ymShellIncl g hKL).comp (ymConnEquiv g K).symm.toLinearIsometry)

theorem ymConnEquiv_symm_coordShellIncl (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    (ymConnEquiv g L).symm (ymCoordShellIncl g hKL c) =
      ymShellIncl g hKL ((ymConnEquiv g K).symm c) := by
  unfold ymCoordShellIncl
  simp [LinearIsometry.coe_comp, LinearIsometryEquiv.coe_toLinearIsometry,
    LinearIsometryEquiv.symm_apply_apply]

/-- On the included lower shell the curvature energy is unchanged, so the actions differ
only by the ratio of kinetic coefficients. -/
theorem ymActionAt_coordShellIncl
    (g : CartanFamily) (hg : isValidCompactSimple g) {K L : ℕ} (hKL : K ≤ L)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymActionAt g L (ymCoordShellIncl g hKL c) =
      (scaleFreeKineticCoeff g L / scaleFreeKineticCoeff g K) * ymActionAt g K c := by
  have hκ : scaleFreeKineticCoeff g K ≠ 0 :=
    ne_of_gt (scaleFreeKineticCoeff_pos g hg K)
  have hsymm := ymConnEquiv_symm_coordShellIncl g hKL c
  unfold ymActionAt
  rw [hsymm]
  simp_rw [ymCurvature_ymShellIncl]
  field_simp

/-- Coordinates in shell `L` that come from shell `K`. -/
noncomputable def ymCoordShellLow (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (ymDimConn g L))) :=
  LinearMap.range (ymCoordShellIncl g hKL).toLinearMap

instance ymCoordShellLow_finiteDimensional (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    FiniteDimensional ℝ (ymCoordShellLow g hKL) :=
  LinearMap.finiteDimensional_range (ymCoordShellIncl g hKL).toLinearMap

instance ymCoordShellLow_hasOrthogonalProjection (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    (ymCoordShellLow g hKL).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (K := ymCoordShellLow g hKL)

/-- Coordinates of shell `L` orthogonal to the included shell `K`.
These are the modes of degree above `ymShellDegree g K`. -/
noncomputable def ymCoordShellHigh (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (ymDimConn g L))) :=
  (ymCoordShellLow g hKL).orthogonal

/-- Orthogonal splitting of shell `L` into the included shell `K` and the higher modes. -/
noncomputable def ymLowHighEmbed (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L)
    (p : ymCoordShellLow g hKL × ymCoordShellHigh g hKL) :
    EuclideanSpace ℝ (Fin (ymDimConn g L)) :=
  (ymCoordShellLow g hKL).orthogonalDecomposition.symm (WithLp.toLp 2 p)

theorem ymLowHighEmbed_measurePreserving (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    MeasurePreserving (ymLowHighEmbed g hKL) := by
  unfold ymLowHighEmbed
  exact ((ymCoordShellLow g hKL).orthogonalDecomposition.symm.measurePreserving).comp
    (WithLp.volume_preserving_toLp (ymCoordShellLow g hKL) (ymCoordShellHigh g hKL))

theorem ymLowHighEmbed_measurableEmbedding (g : CartanFamily) {K L : ℕ} (hKL : K ≤ L) :
    MeasurableEmbedding (ymLowHighEmbed g hKL) := by
  unfold ymLowHighEmbed
  exact (ymCoordShellLow g hKL).orthogonalDecomposition.symm.toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (ymCoordShellLow g hKL × ymCoordShellHigh g hKL)).measurableEmbedding

/-- The shell-`L` Boltzmann numerator is the integral over the included shell `K`
and the modes of degree above `ymShellDegree g K`. -/
theorem ymLowHigh_numerator_eq
    (g : CartanFamily) (hg : isValidCompactSimple g) {K L : ℕ} (hKL : K ≤ L)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ∫ c : EuclideanSpace ℝ (Fin (ymDimConn g L)),
        ymSchwartzObsAt g L n f c * (Real.exp (-ymActionAt g L c) : ℂ) =
      ∫ high : ymCoordShellHigh g hKL,
        ∫ low : ymCoordShellLow g hKL,
          ymSchwartzObsAt g L n f (ymLowHighEmbed g hKL (low, high)) *
            (Real.exp (-ymActionAt g L (ymLowHighEmbed g hKL (low, high))) : ℂ) := by
  let Low := ymCoordShellLow g hKL
  let High := ymCoordShellHigh g hKL
  let F : EuclideanSpace ℝ (Fin (ymDimConn g L)) → ℂ :=
    fun c => ymSchwartzObsAt g L n f c * (Real.exp (-ymActionAt g L c) : ℂ)
  have hintE : Integrable F := ymSchwartzObsAt_integrable g hg L n f
  have hmp := ymLowHighEmbed_measurePreserving g hKL
  have hemb := ymLowHighEmbed_measurableEmbedding g hKL
  have hintP : Integrable (fun p : Low × High => F (ymLowHighEmbed g hKL p)) :=
    (hmp.integrable_comp_emb hemb).2 hintE
  have hcomp := (hmp.integral_comp hemb F).symm
  have hprod := integral_prod_symm (fun p : Low × High => F (ymLowHighEmbed g hKL p)) hintP
  exact hcomp.trans hprod

/-- The `n ≥ 2` shell comparison that implies Cauchy convergence.
    Proved below: this tail yields `CauchySeq`. The tail itself is a field of
    `YMFlatAnalyticResidual`. -/
def ymShellCauchyTail
    (g : CartanFamily) (_hg : isValidCompactSimple g)
    (m : ℕ) (f : Fin (m + 2) → 𝓢(EuclidSpacetime4, ℂ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K0 : ℕ, ∀ K L : ℕ, ∀ hKL : K ≤ L, K0 ≤ K →
    ‖(((spectralPathPartition (ymActionAt g L) : ℂ)⁻¹) *
          ∫ high : ymCoordShellHigh g hKL,
            ∫ low : ymCoordShellLow g hKL,
              ymSchwartzObsAt g L (m + 2) f (ymLowHighEmbed g hKL (low, high)) *
                (Real.exp (-ymActionAt g L (ymLowHighEmbed g hKL (low, high))) : ℂ)) -
        (((spectralPathPartition (ymActionAt g K) : ℂ)⁻¹) *
          ∫ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
            ymSchwartzObsAt g K (m + 2) f c *
              (Real.exp (-ymActionAt g K c) : ℂ))‖ < ε

/-- A shell tail gives Cauchy convergence of the `n ≥ 2` spectral integrals. -/
theorem ymSpectralSchwinger_cauchySeq_ge_two_of_tail
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (m : ℕ) (f : Fin (m + 2) → 𝓢(EuclidSpacetime4, ℂ))
    (h : ymShellCauchyTail g hg m f) :
    CauchySeq (fun K : ℕ => ymSpectralSchwinger g K (m + 2) f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K0, hK0⟩ := h ε hε
  refine ⟨K0, fun a ha b hb => ?_⟩
  rcases le_total a b with hab | hba
  · rw [dist_eq_norm, norm_sub_rev]
    have hnum := ymLowHigh_numerator_eq g hg hab (m + 2) f
    unfold ymSpectralSchwinger spectralPathExpectation
    rw [hnum]
    exact hK0 a b hab ha
  · rw [dist_eq_norm]
    have hnum := ymLowHigh_numerator_eq g hg hba (m + 2) f
    unfold ymSpectralSchwinger spectralPathExpectation
    rw [hnum]
    exact hK0 b a hba hb

/-- Cauchy convergence at `n = 0` and `n = 1`. Both sequences are constant. -/
theorem ymSpectralSchwinger_cauchySeq_atMostOne
    (g : CartanFamily) (hg : isValidCompactSimple g) :
    (∀ f : Fin 0 → 𝓢(EuclidSpacetime4, ℂ),
        CauchySeq (fun K : ℕ => ymSpectralSchwinger g K 0 f)) ∧
      (∀ f : Fin 1 → 𝓢(EuclidSpacetime4, ℂ),
        CauchySeq (fun K : ℕ => ymSpectralSchwinger g K 1 f)) := by
  refine ⟨fun f => ?_, fun f => ?_⟩
  · simp_rw [ymSpectralSchwinger_fin0_eq_one g hg _ f]
    exact cauchySeq_const 1
  · simp_rw [ymSpectralSchwinger_fin1_eq_zero g hg _ f]
    exact cauchySeq_const 0

/-- Every Schwartz seminorm on `ℝ⁴` is nonnegative (`0 sorry`). -/
theorem euclidSchwartz_seminorm_nonneg (k m : ℕ) (f : 𝓢(EuclidSpacetime4, ℂ)) :
    0 ≤ SchwartzMap.seminorm ℂ k m f :=
  le_trans
    (mul_nonneg (pow_nonneg (norm_nonneg (0 : EuclidSpacetime4)) k) (norm_nonneg _))
    (SchwartzMap.le_seminorm ℂ k m f 0)

/-- Schwartz functions on `ℝ⁴` are Lebesgue integrable (`0 sorry`). -/
theorem euclidSchwartz_integrable (f : 𝓢(EuclidSpacetime4, ℂ)) :
    Integrable f :=
  f.integrable (μ := (volume : Measure EuclidSpacetime4))

/-- `L¹` norm of a Schwartz function on `ℝ⁴` is integrable (`0 sorry`). -/
theorem euclidSchwartz_norm_integrable (f : 𝓢(EuclidSpacetime4, ℂ)) :
    Integrable (fun x : EuclidSpacetime4 => ‖f x‖) :=
  (euclidSchwartz_integrable f).norm

/-- **Schwartz `L¹` domination on `ℝ⁴` (`0 sorry`)**:
    `∫ ‖f‖ ≤ C * (seminorm 0 0 f + seminorm k 0 f)` with
    `k = volume.integrablePower` and
    `C = 2^k * ∫ (1 + ‖x‖)^(-k)`.
    A single Schwartz seminorm does not dominate `L¹` uniformly on `𝓢(ℝ⁴)`. -/
theorem euclidSchwartz_integral_norm_le (f : 𝓢(EuclidSpacetime4, ℂ)) :
    ∫ x : EuclidSpacetime4, ‖f x‖ ≤
      2 ^ (volume : Measure EuclidSpacetime4).integrablePower *
        (∫ x : EuclidSpacetime4,
          (1 + ‖x‖) ^ (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ))) *
          (SchwartzMap.seminorm ℂ 0 0 f +
            SchwartzMap.seminorm ℂ (volume : Measure EuclidSpacetime4).integrablePower 0 f) := by
  simpa only [pow_zero, one_mul, zero_add, norm_iteratedFDeriv_zero] using
    SchwartzMap.integral_pow_mul_iteratedFDeriv_le (𝕜 := ℂ)
      (μ := (volume : Measure EuclidSpacetime4)) f 0 0

/-- Pointwise curvature-basis trace density summed over Lorentz indices. -/
private noncomputable def ymSmearCurvPairTrace (g : CartanFamily) (K : ℕ)
    (α β : ymPolyIdx (ymDimConn g K)) (x : EuclidSpacetime4) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)

private theorem ymSmearCurvSumTrace_continuous
    (g : CartanFamily) (K : ℕ) (α β : ymPolyIdx (ymDimConn g K)) :
    Continuous (ymSmearCurvPairTrace g K α β) := by
  unfold ymSmearCurvPairTrace
  exact cont_finset_sum_zm Finset.univ _ fun μ _ =>
    cont_finset_sum_zm Finset.univ _ fun ν _ =>
      (ymCurvPolyBasis_trace_integrable g K α β μ ν).2

private theorem ymSmearCurvSumTrace_norm_integrable
    (g : CartanFamily) (K : ℕ) (α β : ymPolyIdx (ymDimConn g K)) :
    Integrable (fun x : EuclidSpacetime4 => ‖ymSmearCurvPairTrace g K α β x‖) := by
  have hdom : Integrable (fun x : EuclidSpacetime4 =>
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        ‖Matrix.trace (ymCurvPolyBasis g K α x μ ν *
          ymCurvPolyBasis g K β x μ ν)‖) :=
    integrable_finset_sum_zm Finset.univ _ fun μ _ =>
      integrable_finset_sum_zm Finset.univ _ fun ν _ =>
        (ymCurvPolyBasis_trace_integrable g K α β μ ν).1
  refine hdom.mono'
    (continuous_norm.comp (ymSmearCurvSumTrace_continuous g K α β)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  unfold ymSmearCurvPairTrace
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun μ _ => ?_
  exact norm_sum_le _ _

/-- Total `L¹` mass of the curvature-basis pair traces at shell `K`. -/
noncomputable def ymSmearCurvKernelMass (g : CartanFamily) (K : ℕ) : ℝ :=
  ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K),
    ∫ x : EuclidSpacetime4, ‖ymSmearCurvPairTrace g K α β x‖

theorem ymSmearCurvKernelMass_nonneg (g : CartanFamily) (K : ℕ) :
    0 ≤ ymSmearCurvKernelMass g K := by
  unfold ymSmearCurvKernelMass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => norm_nonneg _

private theorem ymSmearBasisPair_integral_norm_le
    (g : CartanFamily) (K : ℕ) (f : 𝓢(EuclidSpacetime4, ℂ))
    (α β : ymPolyIdx (ymDimConn g K)) :
    ‖∫ x : EuclidSpacetime4, f x * ymSmearCurvPairTrace g K α β x‖ ≤
      SchwartzMap.seminorm ℂ 0 0 f *
        ∫ x : EuclidSpacetime4, ‖ymSmearCurvPairTrace g K α β x‖ := by
  have hdom := (ymSmearCurvSumTrace_norm_integrable g K α β).const_mul
    (SchwartzMap.seminorm ℂ 0 0 f)
  have hpt : ∀ x, ‖f x * ymSmearCurvPairTrace g K α β x‖ ≤
      SchwartzMap.seminorm ℂ 0 0 f * ‖ymSmearCurvPairTrace g K α β x‖ := by
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ f x) (norm_nonneg _)
  have hle := norm_integral_le_of_norm_le hdom (ae_of_all _ hpt)
  rwa [integral_const_mul] at hle

/-- Seminorm form of the raw-smear polynomial bound (`0 sorry`):
    `‖ymRawSmearCurvature g K f c‖ ≤ mass(K) * seminorm 0 0 f * (1 + ‖c‖²)²`. -/
theorem ymRawSmearCurvature_seminorm_poly_bound
    (g : CartanFamily) (K : ℕ) (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymRawSmearCurvature g K f c‖ ≤
      ymSmearCurvKernelMass g K * SchwartzMap.seminorm ℂ 0 0 f * (1 + ‖c‖ ^ 2) ^ 2 := by
  rw [ymRawSmearCurvature_expand g K f c]
  have hterm : ∀ α β,
      ‖((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
        (∫ x : EuclidSpacetime4, f x * ymSmearCurvPairTrace g K α β x)‖ ≤
      (∫ x : EuclidSpacetime4, ‖ymSmearCurvPairTrace g K α β x‖) *
        SchwartzMap.seminorm ℂ 0 0 f * (1 + ‖c‖ ^ 2) ^ 2 := by
    intro α β
    have hcoeff := ymSmearBasisPair_integral_norm_le g K f α β
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have habs : |ymCoordPoly α c| * |ymCoordPoly β c| ≤ (1 + ‖c‖ ^ 2) ^ 2 := by
      rw [sq]
      exact mul_le_mul (ymCoordPoly_abs_le α c) (ymCoordPoly_abs_le β c)
        (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 1 + ‖c‖ ^ 2)
    calc |ymCoordPoly α c| * |ymCoordPoly β c| *
          ‖∫ x : EuclidSpacetime4, f x * ymSmearCurvPairTrace g K α β x‖
        ≤ (1 + ‖c‖ ^ 2) ^ 2 *
            (SchwartzMap.seminorm ℂ 0 0 f *
              ∫ x : EuclidSpacetime4, ‖ymSmearCurvPairTrace g K α β x‖) :=
          mul_le_mul habs hcoeff (norm_nonneg _) (by positivity)
      _ = (∫ x : EuclidSpacetime4, ‖ymSmearCurvPairTrace g K α β x‖) *
            SchwartzMap.seminorm ℂ 0 0 f * (1 + ‖c‖ ^ 2) ^ 2 := by ring
  let bound : ymPolyIdx (ymDimConn g K) → ymPolyIdx (ymDimConn g K) → ℝ :=
    fun α β =>
      (∫ x : EuclidSpacetime4, ‖ymSmearCurvPairTrace g K α β x‖) *
        SchwartzMap.seminorm ℂ 0 0 f * (1 + ‖c‖ ^ 2) ^ 2
  have hterm' : ∀ α β,
      ‖((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
        (∫ x : EuclidSpacetime4,
          f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
            Matrix.trace (ymCurvPolyBasis g K α x μ ν *
              ymCurvPolyBasis g K β x μ ν))‖ ≤ bound α β := by
    intro α β
    simpa only [bound, ymSmearCurvPairTrace] using hterm α β
  have hsum_le : (∑ α, ∑ β,
      ‖((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
        (∫ x : EuclidSpacetime4,
          f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
            Matrix.trace (ymCurvPolyBasis g K α x μ ν *
              ymCurvPolyBasis g K β x μ ν))‖) ≤ ∑ α, ∑ β, bound α β :=
    Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hterm' α β
  have hsum_eq : (∑ α, ∑ β, bound α β) =
      ymSmearCurvKernelMass g K * SchwartzMap.seminorm ℂ 0 0 f * (1 + ‖c‖ ^ 2) ^ 2 := by
    unfold bound ymSmearCurvKernelMass
    set s : ℝ := SchwartzMap.seminorm ℂ 0 0 f * (1 + ‖c‖ ^ 2) ^ 2
    have hfac : ∀ α β,
        (∫ x : EuclidSpacetime4, ‖ymSmearCurvPairTrace g K α β x‖) *
          SchwartzMap.seminorm ℂ 0 0 f * (1 + ‖c‖ ^ 2) ^ 2 =
        (∫ x : EuclidSpacetime4, ‖ymSmearCurvPairTrace g K α β x‖) * s :=
      fun _ _ => by dsimp only [s]; ring
    simp_rw [hfac, ← Finset.sum_mul]
    dsimp only [s]
    rw [mul_assoc]
  exact le_trans (norm_sum_le _ _)
    (le_trans (Finset.sum_le_sum fun α _ => norm_sum_le _ _)
      (le_trans hsum_le (le_of_eq hsum_eq)))

/-- Polynomial Boltzmann moments are integrable by coercivity (`0 sorry`). -/
theorem ymBoltzmannWeight_pow_integrable
    (g : CartanFamily) (hg : isValidCompactSimple g) (K p : ℕ) :
    Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      (1 + ‖c‖ ^ 2) ^ p * Real.exp (-ymActionAt g K c)) := by
  obtain ⟨c_IR, hc_IR, hcoerc⟩ := ymActionAt_coercive_lower g hg K
  obtain ⟨M, _, hexp_dom⟩ :=
    norm_pow_mul_exp_le_general (V := EuclideanSpace ℝ (Fin (ymDimConn g K))) p hc_IR
  have hG : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      M * Real.exp (-(c_IR / 2) * ‖c‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm_space (half_pos hc_IR)).const_mul M
  have hcont : Continuous (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      (1 + ‖c‖ ^ 2) ^ p * Real.exp (-ymActionAt g K c)) :=
    ((continuous_const.add (continuous_norm.pow 2)).pow p).mul
      (Real.continuous_exp.comp (ymActionAt_continuous g K).neg)
  refine hG.mono' hcont.aestronglyMeasurable (ae_of_all _ fun c => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  calc (1 + ‖c‖ ^ 2) ^ p * Real.exp (-ymActionAt g K c)
      ≤ (1 + ‖c‖ ^ 2) ^ p * Real.exp (-c_IR * ‖c‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by linarith [hcoerc c])) (by positivity)
    _ ≤ M * Real.exp (-(c_IR / 2) * ‖c‖ ^ 2) := hexp_dom c

/-- Normalized moment `Z_K⁻¹ ∫ (1 + ‖c‖²)^p exp(-ymActionAt g K c)`. -/
noncomputable def ymBoltzmannMoment (g : CartanFamily) (K p : ℕ) : ℝ :=
  (spectralPathPartition (ymActionAt g K))⁻¹ *
    ∫ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
      (1 + ‖c‖ ^ 2) ^ p * Real.exp (-ymActionAt g K c)

theorem ymBoltzmannMoment_nonneg
    (g : CartanFamily) (hg : isValidCompactSimple g) (K p : ℕ) :
    0 ≤ ymBoltzmannMoment g K p := by
  unfold ymBoltzmannMoment
  exact mul_nonneg (inv_nonneg.mpr (ymSpectralPartition_pos g hg K).le)
    (integral_nonneg fun _ => mul_nonneg (by positivity) (Real.exp_pos _).le)

/-- Tadpole bound by the shell kernel mass, the `L^∞` seminorm, and the degree-2 moment (`0 sorry`). -/
theorem ymSmearTadpole_seminorm_bound
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    ‖ymSmearTadpole g K f‖ ≤
      ymSmearCurvKernelMass g K * SchwartzMap.seminorm ℂ 0 0 f *
        ymBoltzmannMoment g K 2 := by
  have hZ : 0 < spectralPathPartition (ymActionAt g K) := ymSpectralPartition_pos g hg K
  set mass : ℝ := ymSmearCurvKernelMass g K
  set semi : ℝ := SchwartzMap.seminorm ℂ 0 0 f
  have hint_poly : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      mass * semi * ((1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c))) :=
    (ymBoltzmannWeight_pow_integrable g hg K 2).const_mul (mass * semi)
  unfold ymSmearTadpole spectralPathExpectation
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg hZ.le]
  have hInt : ‖∫ c, ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
      mass * semi * ∫ c, (1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c) := by
    have hpt : ∀ c, ‖ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
        mass * semi * ((1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c)) := by
      intro c
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖ymRawSmearCurvature g K f c‖ * Real.exp (-ymActionAt g K c)
          ≤ (mass * semi * (1 + ‖c‖ ^ 2) ^ 2) * Real.exp (-ymActionAt g K c) :=
            mul_le_mul_of_nonneg_right (ymRawSmearCurvature_seminorm_poly_bound g K f c)
              (Real.exp_pos _).le
        _ = mass * semi * ((1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c)) := by ring
    have hle := norm_integral_le_of_norm_le hint_poly (ae_of_all _ hpt)
    rwa [integral_const_mul] at hle
  calc (spectralPathPartition (ymActionAt g K))⁻¹ *
        ‖∫ c, ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ)‖
      ≤ (spectralPathPartition (ymActionAt g K))⁻¹ *
          (mass * semi * ∫ c, (1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c)) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hZ.le)
    _ = ymSmearCurvKernelMass g K * SchwartzMap.seminorm ℂ 0 0 f *
          ymBoltzmannMoment g K 2 := by
        unfold ymBoltzmannMoment
        dsimp only [mass, semi]
        ring

/-- Centered smear bound (`0 sorry`):
    `‖ymSmearCurvature g K f c‖ ≤ mass(K) * (1 + moment₂(K)) * seminorm 0 0 f * (1 + ‖c‖²)²`. -/
theorem ymSmearCurvature_seminorm_poly_bound
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymSmearCurvature g K f c‖ ≤
      (ymSmearCurvKernelMass g K * (1 + ymBoltzmannMoment g K 2)) *
        SchwartzMap.seminorm ℂ 0 0 f * (1 + ‖c‖ ^ 2) ^ 2 := by
  set mass : ℝ := ymSmearCurvKernelMass g K
  set semi : ℝ := SchwartzMap.seminorm ℂ 0 0 f
  set moment : ℝ := ymBoltzmannMoment g K 2
  set poly : ℝ := (1 + ‖c‖ ^ 2) ^ 2
  have hraw := ymRawSmearCurvature_seminorm_poly_bound g K f c
  have htad := ymSmearTadpole_seminorm_bound g hg K f
  have hmass : 0 ≤ mass := ymSmearCurvKernelMass_nonneg g K
  have hsemi : 0 ≤ semi := euclidSchwartz_seminorm_nonneg 0 0 f
  have hmoment : 0 ≤ moment := ymBoltzmannMoment_nonneg g hg K 2
  have h1 : (1 : ℝ) ≤ poly := by
    dsimp only [poly]
    nlinarith [sq_nonneg ‖c‖]
  unfold ymSmearCurvature
  calc ‖ymRawSmearCurvature g K f c - ymSmearTadpole g K f‖
      ≤ ‖ymRawSmearCurvature g K f c‖ + ‖ymSmearTadpole g K f‖ := norm_sub_le _ _
    _ ≤ mass * semi * poly + mass * semi * moment := by
        dsimp only [mass, semi, moment, poly] at hraw htad ⊢
        exact add_le_add hraw htad
    _ = mass * semi * (poly + moment) := by ring
    _ ≤ mass * semi * (poly + moment * poly) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (le_mul_of_one_le_right hmoment h1))
          (mul_nonneg hmass hsemi)
    _ = (mass * (1 + moment)) * semi * poly := by ring

/-- Product of centered smears, with the constant allowed to depend on `g, K, n` (`0 sorry`). -/
theorem ymSchwartzObsAt_seminorm_poly_bound
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (K n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymSchwartzObsAt g K n f c‖ ≤
      (ymSmearCurvKernelMass g K * (1 + ymBoltzmannMoment g K 2)) ^ n *
        (∏ i : Fin n, SchwartzMap.seminorm ℂ 0 0 (f i)) *
        (1 + ‖c‖ ^ 2) ^ (2 * n) := by
  unfold ymSchwartzObsAt
  rw [norm_prod]
  set A : ℝ := ymSmearCurvKernelMass g K * (1 + ymBoltzmannMoment g K 2)
  have hprod : (∏ i : Fin n, ‖ymSmearCurvature g K (f i) c‖) ≤
      ∏ i : Fin n, ((A * SchwartzMap.seminorm ℂ 0 0 (f i)) * (1 + ‖c‖ ^ 2) ^ 2) := by
    gcongr with i _
    simpa only [A, mul_assoc] using ymSmearCurvature_seminorm_poly_bound g hg K (f i) c
  refine le_trans hprod (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_assoc]

/-- Shellwise seminorm prefactor
    `moment_{2n}(K) * (kernelMass(K) * (1 + moment₂(K)))^n`. -/
noncomputable def ymSchwingerSeminormPrefactor (g : CartanFamily) (K n : ℕ) : ℝ :=
  ymBoltzmannMoment g K (2 * n) *
    (ymSmearCurvKernelMass g K * (1 + ymBoltzmannMoment g K 2)) ^ n

/-- **Shellwise seminorm bound (`0 sorry`)**: for each fixed `K`,
    `‖ymSpectralSchwinger g K n f‖ ≤ ymSchwingerSeminormPrefactor g K n *
      ∏ i, seminorm 0 0 (f i)`.
    The prefactor may depend on `g, K, n`. -/
theorem ymSpectralSchwinger_seminorm_moment_bound
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (K n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ‖ymSpectralSchwinger g K n f‖ ≤
      ymSchwingerSeminormPrefactor g K n *
        ∏ i : Fin n, SchwartzMap.seminorm ℂ 0 0 (f i) := by
  set semiProd : ℝ := ∏ i : Fin n, SchwartzMap.seminorm ℂ 0 0 (f i)
  set pref : ℝ :=
    (ymSmearCurvKernelMass g K * (1 + ymBoltzmannMoment g K 2)) ^ n
  have hZ : 0 < spectralPathPartition (ymActionAt g K) := ymSpectralPartition_pos g hg K
  have hpoint : ∀ c, ‖ymSchwartzObsAt g K n f c‖ ≤
      pref * semiProd * (1 + ‖c‖ ^ 2) ^ (2 * n) := by
    intro c
    simpa only [pref, semiProd, mul_assoc] using
      ymSchwartzObsAt_seminorm_poly_bound g hg K n f c
  have hint_poly : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      pref * semiProd *
        ((1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c))) :=
    (ymBoltzmannWeight_pow_integrable g hg K (2 * n)).const_mul (pref * semiProd)
  unfold ymSpectralSchwinger spectralPathExpectation
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg hZ.le]
  have hInt : ‖∫ c, ymSchwartzObsAt g K n f c * (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
      pref * semiProd *
        ∫ c, (1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c) := by
    have hpt : ∀ c, ‖ymSchwartzObsAt g K n f c * (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
        pref * semiProd *
          ((1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c)) := by
      intro c
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖ymSchwartzObsAt g K n f c‖ * Real.exp (-ymActionAt g K c)
          ≤ (pref * semiProd * (1 + ‖c‖ ^ 2) ^ (2 * n)) *
              Real.exp (-ymActionAt g K c) :=
            mul_le_mul_of_nonneg_right (hpoint c) (Real.exp_pos _).le
        _ = pref * semiProd *
              ((1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c)) := by ring
    have hle := norm_integral_le_of_norm_le hint_poly (ae_of_all _ hpt)
    rwa [integral_const_mul] at hle
  calc (spectralPathPartition (ymActionAt g K))⁻¹ *
        ‖∫ c, ymSchwartzObsAt g K n f c * (Real.exp (-ymActionAt g K c) : ℂ)‖
      ≤ (spectralPathPartition (ymActionAt g K))⁻¹ *
          (pref * semiProd *
            ∫ c, (1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c)) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hZ.le)
    _ = ymSchwingerSeminormPrefactor g K n * semiProd := by
        have hmom : ymBoltzmannMoment g K (2 * n) =
            (spectralPathPartition (ymActionAt g K))⁻¹ *
              ∫ c, (1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c) := rfl
        unfold ymSchwingerSeminormPrefactor
        rw [hmom]
        dsimp only [pref, semiProd]
        ring

/-- Coercive constant picked by `ymCurvature_coercive_on_transverse`:
    `ymCurvatureCoercConst N D * ‖A‖² ≤ ∫ ∑_{μ,ν} ‖F_{μν}(A)‖²_HS`. -/
noncomputable def ymCurvatureCoercConst (N D : ℕ) : ℝ :=
  Classical.choose (ymCurvature_coercive_on_transverse N D)

theorem ymCurvatureCoercConst_pos (N D : ℕ) : 0 < ymCurvatureCoercConst N D :=
  (Classical.choose_spec (ymCurvature_coercive_on_transverse N D)).1

theorem ymCurvatureCoercConst_le (N D : ℕ) (A : YMTransverseSpace N D) :
    ymCurvatureCoercConst N D * ‖A‖ ^ 2 ≤
      ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        hsNormSq (ymCurvature A.val.1 μ ν x) :=
  (Classical.choose_spec (ymCurvature_coercive_on_transverse N D)).2 A

/-- Shell scale `a(K) = (f₀(g, Λ_K) / 2) * ymCurvatureCoercConst(N, D_K)`.
    This is the Gaussian rate in `ymActionAt_coercive_lower`. -/
noncomputable def ymBoltzmannCoercScale (g : CartanFamily) (K : ℕ) : ℝ :=
  (scaleFreeKineticCoeff g K / 2) *
    ymCurvatureCoercConst (lieMinRepDim g) (ymShellDegree g K)

theorem ymBoltzmannCoercScale_pos
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    0 < ymBoltzmannCoercScale g K := by
  unfold ymBoltzmannCoercScale
  exact mul_pos (half_pos (scaleFreeKineticCoeff_pos g hg K))
    (ymCurvatureCoercConst_pos _ _)

theorem ymActionAt_ge_boltzmannCoercScale
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymBoltzmannCoercScale g K * ‖c‖ ^ 2 ≤ ymActionAt g K c := by
  unfold ymBoltzmannCoercScale ymActionAt
  have hA := ymCurvatureCoercConst_le (lieMinRepDim g) (ymShellDegree g K)
    ((ymConnEquiv g K).symm c)
  have hnorm : ‖(ymConnEquiv g K).symm c‖ = ‖c‖ := (ymConnEquiv g K).symm.norm_map c
  rw [hnorm] at hA
  have hmul := mul_le_mul_of_nonneg_left hA
    (half_pos (scaleFreeKineticCoeff_pos g hg K)).le
  rwa [← mul_assoc] at hmul

/-- **Named Gaussian comparison integral** on `ℝ^d`:
    `∫ (1 + ‖c‖²)^p exp(-a ‖c‖²) dc`. -/
noncomputable def ymGaussianComparisonIntegral (d p : ℕ) (a : ℝ) : ℝ :=
  ∫ c : EuclideanSpace ℝ (Fin d), (1 + ‖c‖ ^ 2) ^ p * Real.exp (-a * ‖c‖ ^ 2)

/-- Explicit domination constant from `norm_pow_mul_exp_le_general`. -/
theorem ymGaussianPolyExp_le {V : Type*} [SeminormedAddCommGroup V]
    (m : ℕ) {c : ℝ} (hc : 0 < c) (v : V) :
    (1 + ‖v‖ ^ 2) ^ m * Real.exp (-c * ‖v‖ ^ 2) ≤
      (max (1 : ℝ) (2 * ((m : ℝ) + 1) / c)) ^ m *
        Real.exp (-(c / 2) * ‖v‖ ^ 2) := by
  set δ : ℝ := c / (2 * ((m : ℝ) + 1))
  have hδ : 0 < δ := div_pos hc (by positivity)
  set K₀ : ℝ := max 1 (1 / δ)
  have hK₀ : 0 < K₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hKeq : K₀ = max 1 (2 * ((m : ℝ) + 1) / c) := by
    have hδne : δ ≠ 0 := ne_of_gt hδ
    apply congrArg (max 1)
    dsimp only [δ]
    field_simp
  rw [← hKeq]
  have h1 : 1 + ‖v‖ ^ 2 ≤ K₀ * (1 + δ * ‖v‖ ^ 2) := by
    have hK1 : 1 ≤ K₀ := le_max_left _ _
    have hKδ : 1 ≤ K₀ * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
    nlinarith [sq_nonneg ‖v‖]
  have h2 : 1 + δ * ‖v‖ ^ 2 ≤ Real.exp (δ * ‖v‖ ^ 2) := by
    linarith [Real.add_one_le_exp (δ * ‖v‖ ^ 2)]
  have h3 : (1 + ‖v‖ ^ 2) ^ m ≤ K₀ ^ m * Real.exp ((m : ℝ) * δ * ‖v‖ ^ 2) := by
    calc (1 + ‖v‖ ^ 2) ^ m
        ≤ (K₀ * Real.exp (δ * ‖v‖ ^ 2)) ^ m :=
          pow_le_pow_left₀ (by positivity)
            (le_trans h1 (mul_le_mul_of_nonneg_left h2 hK₀.le)) m
      _ = K₀ ^ m * Real.exp ((m : ℝ) * (δ * ‖v‖ ^ 2)) := by rw [mul_pow, ← Real.exp_nat_mul]
      _ = K₀ ^ m * Real.exp ((m : ℝ) * δ * ‖v‖ ^ 2) := by ring_nf
  have hmδ : (m : ℝ) * δ ≤ c / 2 := by
    dsimp only [δ]
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hrew : (m : ℝ) * (c / (2 * ((m : ℝ) + 1))) =
        (c / 2) * ((m : ℝ) / ((m : ℝ) + 1)) := by field_simp [hne]
    rw [hrew]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((div_le_one (by positivity)).mpr (by linarith)) (by positivity))
      (le_of_eq (mul_one _))
  calc (1 + ‖v‖ ^ 2) ^ m * Real.exp (-c * ‖v‖ ^ 2)
      ≤ K₀ ^ m * Real.exp ((m : ℝ) * δ * ‖v‖ ^ 2) * Real.exp (-c * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = K₀ ^ m * Real.exp (((m : ℝ) * δ - c) * ‖v‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ K₀ ^ m * Real.exp (-(c / 2) * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖]))
          (pow_nonneg hK₀.le m)

theorem ymGaussianComparison_integrable (d p : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun c : EuclideanSpace ℝ (Fin d) =>
      (1 + ‖c‖ ^ 2) ^ p * Real.exp (-a * ‖c‖ ^ 2)) := by
  have hdom : Integrable (fun c : EuclideanSpace ℝ (Fin d) =>
      (max (1 : ℝ) (2 * ((p : ℝ) + 1) / a)) ^ p *
        Real.exp (-(a / 2) * ‖c‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm_space (half_pos ha)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun c => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
  exact ymGaussianPolyExp_le p ha c

/-- **Gaussian comparison from `ymActionAt_coercive_lower` (`0 sorry`)**:
    `∫ (1+‖c‖²)^p exp(-ymActionAt g K c) dc
      ≤ ymGaussianComparisonIntegral (ymDimConn g K) p (ymBoltzmannCoercScale g K)`. -/
theorem ymBoltzmannWeight_poly_le_gaussianComparison
    (g : CartanFamily) (hg : isValidCompactSimple g) (K p : ℕ) :
    ∫ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
        (1 + ‖c‖ ^ 2) ^ p * Real.exp (-ymActionAt g K c) ≤
      ymGaussianComparisonIntegral (ymDimConn g K) p (ymBoltzmannCoercScale g K) := by
  have ha := ymBoltzmannCoercScale_pos g hg K
  have hint := ymGaussianComparison_integrable (ymDimConn g K) p ha
  have hweight : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      (1 + ‖c‖ ^ 2) ^ p * Real.exp (-ymActionAt g K c)) :=
    ymBoltzmannWeight_pow_integrable g hg K p
  refine integral_mono hweight hint fun c => ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith [ymActionAt_ge_boltzmannCoercScale g hg K c]))
    (by positivity)

/-- Explicit majorant of the named Gaussian comparison integral:
    `(max 1 (2(p+1)/a))^p * (2π/a)^{d/2}`. -/
noncomputable def ymGaussianComparisonMajorant (d p : ℕ) (a : ℝ) : ℝ :=
  (max (1 : ℝ) (2 * ((p : ℝ) + 1) / a)) ^ p *
    (2 * Real.pi / a) ^ ((d : ℝ) / 2)

theorem ymGaussianComparisonIntegral_le_majorant
    (d p : ℕ) {a : ℝ} (ha : 0 < a) :
    ymGaussianComparisonIntegral d p a ≤ ymGaussianComparisonMajorant d p a := by
  have hpt : ∀ c : EuclideanSpace ℝ (Fin d),
      (1 + ‖c‖ ^ 2) ^ p * Real.exp (-a * ‖c‖ ^ 2) ≤
        (max (1 : ℝ) (2 * ((p : ℝ) + 1) / a)) ^ p *
          Real.exp (-(a / 2) * ‖c‖ ^ 2) :=
    fun c => ymGaussianPolyExp_le p ha c
  have hintL := ymGaussianComparison_integrable d p ha
  have hintR : Integrable (fun c : EuclideanSpace ℝ (Fin d) =>
      (max (1 : ℝ) (2 * ((p : ℝ) + 1) / a)) ^ p *
        Real.exp (-(a / 2) * ‖c‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm_space (half_pos ha)).const_mul _
  have hle := integral_mono hintL hintR hpt
  rw [integral_const_mul] at hle
  have hgauss : ∫ c : EuclideanSpace ℝ (Fin d), Real.exp (-(a / 2) * ‖c‖ ^ 2) =
      (Real.pi / (a / 2)) ^ ((d : ℝ) / 2) := by
    have hraw := GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := EuclideanSpace ℝ (Fin d)) (half_pos ha)
    simpa [finrank_euclideanSpace_fin] using hraw
  have hrewrite : Real.pi / (a / 2) = 2 * Real.pi / a := by field_simp
  have hexp : (Real.pi / (a / 2)) ^ ((d : ℝ) / 2) =
      (2 * Real.pi / a) ^ ((d : ℝ) / 2) := by rw [hrewrite]
  unfold ymGaussianComparisonIntegral ymGaussianComparisonMajorant
  calc ∫ c : EuclideanSpace ℝ (Fin d), (1 + ‖c‖ ^ 2) ^ p * Real.exp (-a * ‖c‖ ^ 2)
      ≤ (max (1 : ℝ) (2 * ((p : ℝ) + 1) / a)) ^ p *
          ∫ c : EuclideanSpace ℝ (Fin d), Real.exp (-(a / 2) * ‖c‖ ^ 2) := hle
    _ = (max (1 : ℝ) (2 * ((p : ℝ) + 1) / a)) ^ p *
          (Real.pi / (a / 2)) ^ ((d : ℝ) / 2) := by rw [hgauss]
    _ = (max (1 : ℝ) (2 * ((p : ℝ) + 1) / a)) ^ p *
          (2 * Real.pi / a) ^ ((d : ℝ) / 2) := by rw [hexp]

/-- Normalized moment versus the named Gaussian comparison integral (`0 sorry`). -/
theorem ymBoltzmannMoment_le_gaussianComparison
    (g : CartanFamily) (hg : isValidCompactSimple g) (K p : ℕ) :
    ymBoltzmannMoment g K p ≤
      (spectralPathPartition (ymActionAt g K))⁻¹ *
        ymGaussianComparisonIntegral (ymDimConn g K) p (ymBoltzmannCoercScale g K) := by
  unfold ymBoltzmannMoment
  exact mul_le_mul_of_nonneg_left
    (ymBoltzmannWeight_poly_le_gaussianComparison g hg K p)
    (inv_nonneg.mpr (ymSpectralPartition_pos g hg K).le)

theorem ymCoordPoly_abs_le_norm_on_unitBall {d : ℕ} (α : ymPolyIdx d)
    (c : EuclideanSpace ℝ (Fin d)) (hc : ‖c‖ ≤ 1) :
    |ymCoordPoly α c| ≤ ‖c‖ := by
  cases α with
  | inl i =>
    have hsq : (c i) ^ 2 ≤ ‖c‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    simpa [ymCoordPoly] using abs_le_of_sq_le_sq hsq (norm_nonneg _)
  | inr p =>
    have h1 : |c p.1| ≤ ‖c‖ := by
      have hsq : (c p.1) ^ 2 ≤ ‖c‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ p.1)
      exact abs_le_of_sq_le_sq hsq (norm_nonneg _)
    have h2 : |c p.2| ≤ ‖c‖ := by
      have hsq : (c p.2) ^ 2 ≤ ‖c‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ p.2)
      exact abs_le_of_sq_le_sq hsq (norm_nonneg _)
    dsimp [ymCoordPoly]
    rw [abs_mul]
    have hprod : |c p.1| * |c p.2| ≤ ‖c‖ ^ 2 := by
      nlinarith [h1, h2, abs_nonneg (c p.1), abs_nonneg (c p.2), norm_nonneg c]
    have hsq_le : ‖c‖ ^ 2 ≤ ‖c‖ := by nlinarith [hc, norm_nonneg c]
    exact le_trans hprod hsq_le

/-- Curvature-basis Gram coefficient `∫ ∑_{μ,ν} ⟨B_α, B_β⟩_HS`. -/
noncomputable def ymCurvGramCoeff (g : CartanFamily) (K : ℕ)
    (α β : ymPolyIdx (ymDimConn g K)) : ℝ :=
  ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    hsMatInner (ymCurvPolyBasis g K α x μ ν) (ymCurvPolyBasis g K β x μ ν)

/-- Absolute Gram mass `∑_{α,β} |∫ ∑_{μ,ν} ⟨B_α, B_β⟩_HS|`. -/
noncomputable def ymCurvGramAbsMass (g : CartanFamily) (K : ℕ) : ℝ :=
  ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K),
    |ymCurvGramCoeff g K α β|

theorem ymCurvGramAbsMass_nonneg (g : CartanFamily) (K : ℕ) : 0 ≤ ymCurvGramAbsMass g K := by
  unfold ymCurvGramAbsMass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Quadratic upper scale `(f₀ / 2) * ymCurvGramAbsMass` on the unit ball of connection space. -/
noncomputable def ymCurvGramScale (g : CartanFamily) (K : ℕ) : ℝ :=
  (scaleFreeKineticCoeff g K / 2) * ymCurvGramAbsMass g K

theorem ymActionAt_nonneg
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    0 ≤ ymActionAt g K c := by
  unfold ymActionAt
  exact mul_nonneg (half_pos (scaleFreeKineticCoeff_pos g hg K)).le
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _)

/-- On `‖c‖ ≤ 1`, `ymActionAt g K c ≤ ymCurvGramScale g K * ‖c‖²` (`0 sorry`). -/
theorem ymActionAt_le_gramScale_on_unitBall
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) (hc : ‖c‖ ≤ 1) :
    ymActionAt g K c ≤ ymCurvGramScale g K * ‖c‖ ^ 2 := by
  have hf0 : 0 ≤ scaleFreeKineticCoeff g K / 2 :=
    (half_pos (scaleFreeKineticCoeff_pos g hg K)).le
  rw [ymActionAt_expand]
  have hterm : ∀ α β,
      (ymCoordPoly α c * ymCoordPoly β c) * ymCurvGramCoeff g K α β ≤
        ‖c‖ ^ 2 * |ymCurvGramCoeff g K α β| := by
    intro α β
    have habs : |ymCoordPoly α c * ymCoordPoly β c| ≤ ‖c‖ ^ 2 := by
      rw [abs_mul]
      have hα := ymCoordPoly_abs_le_norm_on_unitBall α c hc
      have hβ := ymCoordPoly_abs_le_norm_on_unitBall β c hc
      nlinarith [abs_nonneg (ymCoordPoly α c), abs_nonneg (ymCoordPoly β c),
        norm_nonneg c]
    calc (ymCoordPoly α c * ymCoordPoly β c) * ymCurvGramCoeff g K α β
        ≤ |ymCoordPoly α c * ymCoordPoly β c * ymCurvGramCoeff g K α β| := le_abs_self _
      _ = |ymCoordPoly α c * ymCoordPoly β c| * |ymCurvGramCoeff g K α β| := abs_mul _ _
      _ ≤ ‖c‖ ^ 2 * |ymCurvGramCoeff g K α β| :=
          mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hsum : (∑ α, ∑ β,
      (ymCoordPoly α c * ymCoordPoly β c) * ymCurvGramCoeff g K α β) ≤
      ‖c‖ ^ 2 * ymCurvGramAbsMass g K := by
    refine le_trans (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hterm α β) ?_
    unfold ymCurvGramAbsMass
    simp_rw [← Finset.mul_sum]
    exact le_rfl
  have hmul := mul_le_mul_of_nonneg_left hsum hf0
  unfold ymCurvGramCoeff at hmul
  unfold ymCurvGramScale
  have hassoc : (scaleFreeKineticCoeff g K / 2) *
      (‖c‖ ^ 2 * ymCurvGramAbsMass g K) =
      ((scaleFreeKineticCoeff g K / 2) * ymCurvGramAbsMass g K) * ‖c‖ ^ 2 := by ring
  exact hmul.trans_eq hassoc

theorem ymCurvGramScale_pos
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    0 < ymCurvGramScale g K := by
  let d := ymDimConn g K
  have hd : 0 < d := ymDimConn_pos g hg K
  let i : Fin d := ⟨0, hd⟩
  let c : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hn : ‖c‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one i
  have hsq : ‖c‖ ^ 2 = 1 := by rw [hn]; ring
  have hS : 0 < ymActionAt g K c := by
    have hlow := ymActionAt_ge_boltzmannCoercScale g hg K c
    have ha := ymBoltzmannCoercScale_pos g hg K
    rw [hsq, mul_one] at hlow
    exact lt_of_lt_of_le ha hlow
  have hball := ymActionAt_le_gramScale_on_unitBall g hg K c hn.le
  rw [hsq, mul_one] at hball
  exact lt_of_lt_of_le hS hball

/-- Lower bound for `∫_{‖c‖ ≤ 1} exp(-b ‖c‖²)`, as the maximum of the constant bound
    `exp(-b) vol(closedBall)` and the Gaussian tail subtraction
    `(π/b)^{d/2} - exp(-b/2) (π/(b/2))^{d/2}`. -/
noncomputable def ymPartitionShapeLower (d : ℕ) (b : ℝ) : ℝ :=
  max
    (Real.exp (-b) *
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)))
    (max 0 ((Real.pi / b) ^ ((d : ℝ) / 2) -
      Real.exp (-b / 2) * (Real.pi / (b / 2)) ^ ((d : ℝ) / 2)))

theorem ymPartitionShapeLower_pos (d : ℕ) {b : ℝ} (_hb : 0 ≤ b) :
    0 < ymPartitionShapeLower d b := by
  have hvol : 0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hpos := Metric.measure_closedBall_pos
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (0 : EuclideanSpace ℝ (Fin d)) (by norm_num : (0 : ℝ) < 1)
    have hlt := measure_closedBall_lt_top
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)
    rw [Measure.real_def]
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have hterm : 0 < Real.exp (-b) *
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    mul_pos (Real.exp_pos _) hvol
  unfold ymPartitionShapeLower
  exact lt_max_of_lt_left hterm

theorem ymGaussian_closedBall_integral_ge (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ymPartitionShapeLower d b ≤
      ∫ c in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        Real.exp (-b * ‖c‖ ^ 2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let s : Set E := Metric.closedBall (0 : E) 1
  have hs : MeasurableSet s := measurableSet_closedBall
  have hf : Integrable (fun c : E => Real.exp (-b * ‖c‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_norm_space hb
  have hconst : IntegrableOn (fun _ : E => Real.exp (-b)) s :=
    integrableOn_const (hs := (measure_closedBall_lt_top
      (μ := (volume : Measure E)) (x := (0 : E)) (r := 1)).ne)
  have hfs : IntegrableOn (fun c : E => Real.exp (-b * ‖c‖ ^ 2)) s := hf.integrableOn
  have hpt : ∀ c ∈ s, Real.exp (-b) ≤ Real.exp (-b * ‖c‖ ^ 2) := by
    intro c hc
    have hn : ‖c‖ ≤ 1 := by simpa [s, Metric.mem_closedBall] using hc
    have hsq : ‖c‖ ^ 2 ≤ 1 := by nlinarith [hn, norm_nonneg c]
    set r : ℝ := ‖c‖ ^ 2
    have hmul : b * r ≤ b := by
      calc b * r ≤ b * 1 := mul_le_mul_of_nonneg_left hsq hb.le
        _ = b := mul_one _
    have hgoal : -b ≤ -b * r := by nlinarith [hmul]
    exact Real.exp_le_exp.mpr hgoal
  have hvol_int := setIntegral_mono_on hconst hfs hs hpt
  rw [setIntegral_const] at hvol_int
  have hvol : Real.exp (-b) * (volume.real s) ≤
      ∫ c in s, Real.exp (-b * ‖c‖ ^ 2) := by
    simpa [mul_comm] using hvol_int
  have htail : ∀ c, c ∉ s → Real.exp (-b * ‖c‖ ^ 2) ≤
      Real.exp (-b / 2) * Real.exp (-(b / 2) * ‖c‖ ^ 2) := by
    intro c hc
    have hn : 1 < ‖c‖ := by
      have hnot : ¬ ‖c‖ ≤ 1 := by simpa [s, Metric.mem_closedBall] using hc
      exact lt_of_not_ge hnot
    have hsq : (1 : ℝ) ≤ ‖c‖ ^ 2 := by nlinarith
    set r : ℝ := ‖c‖ ^ 2
    have hr : b / 2 ≤ (b / 2) * r := by nlinarith [hsq, hb.le]
    have hexp_le : Real.exp (-(b / 2) * r) ≤ Real.exp (-(b / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [hr])
    have hadd : -b * r = -(b / 2) * r + -(b / 2) * r := by ring
    have hdiv : -(b / 2) = -b / 2 := by ring
    calc Real.exp (-b * r)
        = Real.exp (-(b / 2) * r + -(b / 2) * r) := by rw [hadd]
      _ = Real.exp (-(b / 2) * r) * Real.exp (-(b / 2) * r) := by rw [Real.exp_add]
      _ ≤ Real.exp (-(b / 2) * r) * Real.exp (-(b / 2)) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = Real.exp (-b / 2) * Real.exp (-(b / 2) * r) := by
          rw [← hdiv, mul_comm]
  have hint_half : Integrable (fun c : E => Real.exp (-(b / 2) * ‖c‖ ^ 2)) :=
    integrable_rexp_neg_mul_sq_norm_space (half_pos hb)
  have hind : Integrable (sᶜ.indicator (fun c : E => Real.exp (-b * ‖c‖ ^ 2))) :=
    hf.integrableOn.integrable_indicator hs.compl
  have hdom : Integrable (fun c : E =>
      Real.exp (-b / 2) * Real.exp (-(b / 2) * ‖c‖ ^ 2)) :=
    hint_half.const_mul _
  have hpt_ind : ∀ c : E,
      sᶜ.indicator (fun c => Real.exp (-b * ‖c‖ ^ 2)) c ≤
        Real.exp (-b / 2) * Real.exp (-(b / 2) * ‖c‖ ^ 2) := by
    intro c
    by_cases hc : c ∈ sᶜ
    · rw [Set.indicator_of_mem hc]
      exact htail c hc
    · rw [Set.indicator_of_notMem hc]
      positivity
  have hcompl_le := integral_mono hind hdom hpt_ind
  rw [integral_indicator hs.compl, integral_const_mul] at hcompl_le
  have hfull : ∫ c : E, Real.exp (-b * ‖c‖ ^ 2) =
      (Real.pi / b) ^ ((d : ℝ) / 2) := by
    have hraw := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb
    simpa [E, finrank_euclideanSpace_fin] using hraw
  have hhalf : ∫ c : E, Real.exp (-(b / 2) * ‖c‖ ^ 2) =
      (Real.pi / (b / 2)) ^ ((d : ℝ) / 2) := by
    have hraw := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (half_pos hb)
    simpa [E, finrank_euclideanSpace_fin] using hraw
  have hsplit := integral_add_compl hs hf
  have hgap : (Real.pi / b) ^ ((d : ℝ) / 2) -
      Real.exp (-b / 2) * (Real.pi / (b / 2)) ^ ((d : ℝ) / 2) ≤
      ∫ c in s, Real.exp (-b * ‖c‖ ^ 2) := by
    have hsub : ∫ c in s, Real.exp (-b * ‖c‖ ^ 2) =
        (∫ c : E, Real.exp (-b * ‖c‖ ^ 2)) -
          ∫ c in sᶜ, Real.exp (-b * ‖c‖ ^ 2) := by
      linarith
    rw [hsub, hfull]
    have htail' : ∫ c in sᶜ, Real.exp (-b * ‖c‖ ^ 2) ≤
        Real.exp (-b / 2) * (Real.pi / (b / 2)) ^ ((d : ℝ) / 2) := by
      rw [hhalf] at hcompl_le
      exact hcompl_le
    linarith
  have hnn : 0 ≤ ∫ c in s, Real.exp (-b * ‖c‖ ^ 2) :=
    setIntegral_nonneg hs fun _ _ => (Real.exp_pos _).le
  have hgap0 : max 0 ((Real.pi / b) ^ ((d : ℝ) / 2) -
      Real.exp (-b / 2) * (Real.pi / (b / 2)) ^ ((d : ℝ) / 2)) ≤
      ∫ c in s, Real.exp (-b * ‖c‖ ^ 2) :=
    max_le hnn hgap
  unfold ymPartitionShapeLower
  exact max_le (by simpa [s] using hvol) (by simpa [s] using hgap0)

/-- `Z(ymActionAt g K) ≥ ymPartitionShapeLower (dim K) (ymCurvGramScale g K)` (`0 sorry`). -/
theorem ymSpectralPartition_ge_shapeLower
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    ymPartitionShapeLower (ymDimConn g K) (ymCurvGramScale g K) ≤
      spectralPathPartition (ymActionAt g K) := by
  let d := ymDimConn g K
  let E := EuclideanSpace ℝ (Fin d)
  let b := ymCurvGramScale g K
  let s : Set E := Metric.closedBall (0 : E) 1
  have hb : 0 < b := ymCurvGramScale_pos g hg K
  have hs : MeasurableSet s := measurableSet_closedBall
  have hweight : Integrable (fun c : E => Real.exp (-ymActionAt g K c)) :=
    (ymActionWeight_integrable_and_partition_pos g hg K).1
  have hfs : IntegrableOn (fun c : E => Real.exp (-ymActionAt g K c)) s := hweight.integrableOn
  have hgauss : IntegrableOn (fun c : E => Real.exp (-b * ‖c‖ ^ 2)) s :=
    (integrable_rexp_neg_mul_sq_norm_space hb).integrableOn
  have hpt : ∀ c ∈ s, Real.exp (-b * ‖c‖ ^ 2) ≤ Real.exp (-ymActionAt g K c) := by
    intro c hc
    have hn : ‖c‖ ≤ 1 := by simpa [s, Metric.mem_closedBall] using hc
    exact Real.exp_le_exp.mpr (by linarith [ymActionAt_le_gramScale_on_unitBall g hg K c hn])
  have hset := setIntegral_mono_on hgauss hfs hs hpt
  have hball := ymGaussian_closedBall_integral_ge d hb
  have hset_le : ∫ c in s, Real.exp (-ymActionAt g K c) ≤
      ∫ c : E, Real.exp (-ymActionAt g K c) := by
    have hind : Integrable (s.indicator (fun c : E => Real.exp (-ymActionAt g K c))) :=
      hweight.integrableOn.integrable_indicator hs
    have hle := integral_mono hind hweight fun c => ?_
    · rwa [integral_indicator hs] at hle
    · by_cases hc : c ∈ s
      · rw [Set.indicator_of_mem hc]
      · rw [Set.indicator_of_notMem hc]
        exact (Real.exp_pos _).le
  unfold spectralPathPartition
  exact le_trans (le_trans (by simpa [d, b, s] using hball) hset) hset_le

/-- Shell majorant of `ymBoltzmannMoment`, using the coercive Gaussian comparison in the
    numerator and `ymPartitionShapeLower` in the denominator. -/
noncomputable def ymBoltzmannMomentShellMajorant (g : CartanFamily) (K p : ℕ) : ℝ :=
  (ymPartitionShapeLower (ymDimConn g K) (ymCurvGramScale g K))⁻¹ *
    ymGaussianComparisonMajorant (ymDimConn g K) p (ymBoltzmannCoercScale g K)

theorem ymBoltzmannMoment_le_shellMajorant
    (g : CartanFamily) (hg : isValidCompactSimple g) (K p : ℕ) :
    ymBoltzmannMoment g K p ≤ ymBoltzmannMomentShellMajorant g K p := by
  have hZpos : 0 < spectralPathPartition (ymActionAt g K) := ymSpectralPartition_pos g hg K
  have hLpos : 0 < ymPartitionShapeLower (ymDimConn g K) (ymCurvGramScale g K) :=
    ymPartitionShapeLower_pos _ (ymCurvGramScale_pos g hg K).le
  have hL : ymPartitionShapeLower (ymDimConn g K) (ymCurvGramScale g K) ≤
      spectralPathPartition (ymActionAt g K) :=
    ymSpectralPartition_ge_shapeLower g hg K
  have hnum : ∫ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
      (1 + ‖c‖ ^ 2) ^ p * Real.exp (-ymActionAt g K c) ≤
      ymGaussianComparisonMajorant (ymDimConn g K) p (ymBoltzmannCoercScale g K) :=
    le_trans (ymBoltzmannWeight_poly_le_gaussianComparison g hg K p)
      (ymGaussianComparisonIntegral_le_majorant _ _ (ymBoltzmannCoercScale_pos g hg K))
  unfold ymBoltzmannMoment ymBoltzmannMomentShellMajorant
  have hinv : (spectralPathPartition (ymActionAt g K))⁻¹ ≤
      (ymPartitionShapeLower (ymDimConn g K) (ymCurvGramScale g K))⁻¹ :=
    (inv_le_inv₀ hZpos hLpos).mpr hL
  calc (spectralPathPartition (ymActionAt g K))⁻¹ *
        ∫ c, (1 + ‖c‖ ^ 2) ^ p * Real.exp (-ymActionAt g K c)
      ≤ (spectralPathPartition (ymActionAt g K))⁻¹ *
          ymGaussianComparisonMajorant (ymDimConn g K) p (ymBoltzmannCoercScale g K) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hZpos.le)
    _ ≤ (ymPartitionShapeLower (ymDimConn g K) (ymCurvGramScale g K))⁻¹ *
          ymGaussianComparisonMajorant (ymDimConn g K) p (ymBoltzmannCoercScale g K) :=
        mul_le_mul_of_nonneg_right hinv (by
          unfold ymGaussianComparisonMajorant
          exact mul_nonneg (pow_nonneg (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left (1 : ℝ) _)) _)
            (Real.rpow_nonneg (div_nonneg (by positivity) (ymBoltzmannCoercScale_pos g hg K).le) _))

/-- Integrated Hilbert–Schmidt energy of one curvature-basis section. -/
noncomputable def ymCurvBasisEnergy (g : CartanFamily) (K : ℕ)
    (α : ymPolyIdx (ymDimConn g K)) : ℝ :=
  ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
    hsNormSq (ymCurvPolyBasis g K α x μ ν)

theorem ymSmearCurvPairTrace_norm_le_hs (g : CartanFamily) (K : ℕ)
    (α β : ymPolyIdx (ymDimConn g K)) (x : EuclidSpacetime4) :
    ‖ymSmearCurvPairTrace g K α β x‖ ≤
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (hsNormSq (ymCurvPolyBasis g K α x μ ν) +
          hsNormSq (ymCurvPolyBasis g K β x μ ν)) := by
  unfold ymSmearCurvPairTrace
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun μ _ => le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun ν _ => ?_
  calc ‖Matrix.trace (ymCurvPolyBasis g K α x μ ν * ymCurvPolyBasis g K β x μ ν)‖
      ≤ ∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
          ‖ymCurvPolyBasis g K α x μ ν r s‖ * ‖ymCurvPolyBasis g K β x μ ν s r‖ := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun r _ => ?_)
        simpa [norm_mul] using norm_sum_le Finset.univ
          (fun s => ymCurvPolyBasis g K α x μ ν r s * ymCurvPolyBasis g K β x μ ν s r)
    _ ≤ ∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
          (‖ymCurvPolyBasis g K α x μ ν r s‖ ^ 2 +
            ‖ymCurvPolyBasis g K β x μ ν s r‖ ^ 2) := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
        nlinarith [sq_nonneg (‖ymCurvPolyBasis g K α x μ ν r s‖ -
          ‖ymCurvPolyBasis g K β x μ ν s r‖)]
    _ = hsNormSq (ymCurvPolyBasis g K α x μ ν) +
          hsNormSq (ymCurvPolyBasis g K β x μ ν) := by
        simp only [Finset.sum_add_distrib, hsNormSq]
        congr 1
        exact Finset.sum_comm

theorem ymPolyIdx_card (d : ℕ) : Fintype.card (ymPolyIdx d) = d + d * d := by
  simp [ymPolyIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]

/-- **Curvature-kernel mass bound (`0 sorry`)**:
    `ymSmearCurvKernelMass g K ≤ 2 * #ymPolyIdx(dimConn K) * ∑_α ∫ ∑_{μ,ν} ‖B_α‖²_HS`.
    Each `B_α` is a `polySpace` section of degree at most `2 * ymShellDegree g K`
    times a Gaussian of rate at least `1/2` (`ymCurvPolyBasis_re_im`). -/
theorem ymSmearCurvKernelMass_le_basisEnergy (g : CartanFamily) (K : ℕ) :
    ymSmearCurvKernelMass g K ≤
      2 * (Fintype.card (ymPolyIdx (ymDimConn g K)) : ℝ) *
        ∑ α : ymPolyIdx (ymDimConn g K), ymCurvBasisEnergy g K α := by
  have hhs : ∀ (γ : ymPolyIdx (ymDimConn g K)) (μ ν : Fin 4),
      Integrable (fun x : EuclidSpacetime4 => hsNormSq (ymCurvPolyBasis g K γ x μ ν)) := by
    intro γ μ ν
    exact (ymCurvPolyBasis_pair_int g K γ γ μ ν).congr
      (ae_of_all _ fun _ => hsMatInner_self _)
  have hpair : ∀ α β,
      ∫ x : EuclidSpacetime4, ‖ymSmearCurvPairTrace g K α β x‖ ≤
        ymCurvBasisEnergy g K α + ymCurvBasisEnergy g K β := by
    intro α β
    have hint_tr := ymSmearCurvSumTrace_norm_integrable g K α β
    have hint_hs : Integrable (fun x : EuclidSpacetime4 =>
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (hsNormSq (ymCurvPolyBasis g K α x μ ν) +
            hsNormSq (ymCurvPolyBasis g K β x μ ν))) :=
      integrable_finset_sum_zm Finset.univ _ fun μ _ =>
        integrable_finset_sum_zm Finset.univ _ fun ν _ => (hhs α μ ν).add (hhs β μ ν)
    have hle := integral_mono hint_tr hint_hs fun x => ymSmearCurvPairTrace_norm_le_hs g K α β x
    have hsumOuter := integral_finset_sum_zm Finset.univ
      (fun μ x => ∑ ν : Fin 4,
        (hsNormSq (ymCurvPolyBasis g K α x μ ν) + hsNormSq (ymCurvPolyBasis g K β x μ ν)))
      (fun μ _ => integrable_finset_sum_zm Finset.univ _
        (fun ν _ => (hhs α μ ν).add (hhs β μ ν)))
    have hsumInner : ∀ μ,
        (∫ x, ∑ ν : Fin 4,
          (hsNormSq (ymCurvPolyBasis g K α x μ ν) + hsNormSq (ymCurvPolyBasis g K β x μ ν))) =
        ∑ ν : Fin 4, ∫ x,
          (hsNormSq (ymCurvPolyBasis g K α x μ ν) + hsNormSq (ymCurvPolyBasis g K β x μ ν)) :=
      fun μ => integral_finset_sum_zm Finset.univ _
        (fun ν _ => (hhs α μ ν).add (hhs β μ ν))
    have hsum : (∫ x, ∑ μ, ∑ ν,
        (hsNormSq (ymCurvPolyBasis g K α x μ ν) +
          hsNormSq (ymCurvPolyBasis g K β x μ ν))) =
        ∑ μ, ∑ ν, ∫ x,
          (hsNormSq (ymCurvPolyBasis g K α x μ ν) +
            hsNormSq (ymCurvPolyBasis g K β x μ ν)) := by
      rw [hsumOuter]
      exact Finset.sum_congr rfl fun μ _ => hsumInner μ
    rw [hsum] at hle
    have hsplit : (∑ μ, ∑ ν, ∫ x,
        (hsNormSq (ymCurvPolyBasis g K α x μ ν) +
          hsNormSq (ymCurvPolyBasis g K β x μ ν))) =
        (∑ μ, ∑ ν, ∫ x, hsNormSq (ymCurvPolyBasis g K α x μ ν)) +
          (∑ μ, ∑ ν, ∫ x, hsNormSq (ymCurvPolyBasis g K β x μ ν)) := by
      simp_rw [integral_add (hhs α _ _) (hhs β _ _), Finset.sum_add_distrib]
    rw [hsplit] at hle
    have hEnergy (γ : ymPolyIdx (ymDimConn g K)) :
        ymCurvBasisEnergy g K γ =
          ∑ μ, ∑ ν, ∫ x, hsNormSq (ymCurvPolyBasis g K γ x μ ν) := by
      unfold ymCurvBasisEnergy
      rw [integral_finset_sum_zm Finset.univ _
        (fun μ _ => integrable_finset_sum_zm Finset.univ _ (fun ν _ => hhs γ μ ν))]
      refine Finset.sum_congr rfl fun μ _ => ?_
      exact integral_finset_sum_zm Finset.univ _ (fun ν _ => hhs γ μ ν)
    rw [← hEnergy α, ← hEnergy β] at hle
    exact hle
  have hmass : ymSmearCurvKernelMass g K ≤
      ∑ α, ∑ β, (ymCurvBasisEnergy g K α + ymCurvBasisEnergy g K β) := by
    unfold ymSmearCurvKernelMass
    exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hpair α β
  set E : ymPolyIdx (ymDimConn g K) → ℝ := ymCurvBasisEnergy g K
  have hsplit : (∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), (E α + E β)) =
      (∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), E α) +
        (∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), E β) := by
    simp only [Finset.sum_add_distrib]
  have hcard : (Fintype.card (ymPolyIdx (ymDimConn g K)) : ℝ) * ∑ α, E α =
      ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), E α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    symm
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard' : (Fintype.card (ymPolyIdx (ymDimConn g K)) : ℝ) * ∑ β, E β =
      ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), E β := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    symm
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsum : ∑ α, ∑ β, (E α + E β) =
      2 * (Fintype.card (ymPolyIdx (ymDimConn g K)) : ℝ) * ∑ α, E α := by
    rw [hsplit, ← hcard, ← hcard']
    ring
  simpa [E] using hmass.trans (le_of_eq hsum)

/-- Explicit majorant `2 * (d + d²) * ∑_α ∫ ∑_{μ,ν} ‖B_α‖²_HS`. -/
noncomputable def ymSmearCurvKernelMassMajorant (g : CartanFamily) (K : ℕ) : ℝ :=
  2 * ((ymDimConn g K + ymDimConn g K * ymDimConn g K : ℕ) : ℝ) *
    ∑ α : ymPolyIdx (ymDimConn g K), ymCurvBasisEnergy g K α

theorem ymSmearCurvKernelMass_le_majorant (g : CartanFamily) (K : ℕ) :
    ymSmearCurvKernelMass g K ≤ ymSmearCurvKernelMassMajorant g K := by
  have h := ymSmearCurvKernelMass_le_basisEnergy g K
  have hcard := ymPolyIdx_card (ymDimConn g K)
  unfold ymSmearCurvKernelMassMajorant
  simpa [hcard] using h

/-- Explicit shell majorant of `ymSchwingerSeminormPrefactor`. -/
noncomputable def ymSchwingerSeminormShellMajorant (g : CartanFamily) (K n : ℕ) : ℝ :=
  ymBoltzmannMomentShellMajorant g K (2 * n) *
    (ymSmearCurvKernelMassMajorant g K *
      (1 + ymBoltzmannMomentShellMajorant g K 2)) ^ n

theorem ymSchwingerSeminormShellMajorant_nonneg
    (g : CartanFamily) (hg : isValidCompactSimple g) (K n : ℕ) :
    0 ≤ ymSchwingerSeminormShellMajorant g K n := by
  have hL : 0 ≤ ymPartitionShapeLower (ymDimConn g K) (ymCurvGramScale g K) :=
    (ymPartitionShapeLower_pos _ (ymCurvGramScale_pos g hg K).le).le
  have hM : 0 ≤ ymGaussianComparisonMajorant (ymDimConn g K) (2 * n)
      (ymBoltzmannCoercScale g K) := by
    unfold ymGaussianComparisonMajorant
    exact mul_nonneg (pow_nonneg (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left (1 : ℝ) _)) _)
      (Real.rpow_nonneg (div_nonneg (by positivity) (ymBoltzmannCoercScale_pos g hg K).le) _)
  have hE : 0 ≤ ymSmearCurvKernelMassMajorant g K := by
    unfold ymSmearCurvKernelMassMajorant
    refine mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) ?_
    exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _
  unfold ymSchwingerSeminormShellMajorant ymBoltzmannMomentShellMajorant
  refine mul_nonneg (mul_nonneg (inv_nonneg.mpr hL) hM) ?_
  exact pow_nonneg (mul_nonneg hE (add_nonneg zero_le_one
    (mul_nonneg (inv_nonneg.mpr hL) (by
      unfold ymGaussianComparisonMajorant
      exact mul_nonneg (pow_nonneg (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left (1 : ℝ) _)) _)
        (Real.rpow_nonneg
          (div_nonneg (by positivity) (ymBoltzmannCoercScale_pos g hg K).le) _))))) _

theorem ymSchwingerSeminormPrefactor_le_shellMajorant
    (g : CartanFamily) (hg : isValidCompactSimple g) (K n : ℕ) :
    ymSchwingerSeminormPrefactor g K n ≤ ymSchwingerSeminormShellMajorant g K n := by
  have hm2n := ymBoltzmannMoment_le_shellMajorant g hg K (2 * n)
  have hm2 := ymBoltzmannMoment_le_shellMajorant g hg K 2
  have hmass := ymSmearCurvKernelMass_le_majorant g K
  have hmass0 : 0 ≤ ymSmearCurvKernelMass g K := ymSmearCurvKernelMass_nonneg g K
  have hm2_0 : 0 ≤ ymBoltzmannMoment g K 2 := ymBoltzmannMoment_nonneg g hg K 2
  have hM2 : 0 ≤ ymBoltzmannMomentShellMajorant g K 2 := by
    have hL : 0 ≤ ymPartitionShapeLower (ymDimConn g K) (ymCurvGramScale g K) :=
      (ymPartitionShapeLower_pos _ (ymCurvGramScale_pos g hg K).le).le
    unfold ymBoltzmannMomentShellMajorant ymGaussianComparisonMajorant
    exact mul_nonneg (inv_nonneg.mpr hL)
      (mul_nonneg (pow_nonneg (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left (1 : ℝ) _)) _)
        (Real.rpow_nonneg (div_nonneg (by positivity) (ymBoltzmannCoercScale_pos g hg K).le) _))
  have hE : 0 ≤ ymSmearCurvKernelMassMajorant g K := by
    unfold ymSmearCurvKernelMassMajorant
    refine mul_nonneg (mul_nonneg (by norm_num) (by positivity)) ?_
    exact Finset.sum_nonneg fun α _ => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _
  unfold ymSchwingerSeminormPrefactor ymSchwingerSeminormShellMajorant
  have hbase : ymSmearCurvKernelMass g K * (1 + ymBoltzmannMoment g K 2) ≤
      ymSmearCurvKernelMassMajorant g K * (1 + ymBoltzmannMomentShellMajorant g K 2) := by
    have h1 : 1 + ymBoltzmannMoment g K 2 ≤ 1 + ymBoltzmannMomentShellMajorant g K 2 := by
      simpa [add_comm] using add_le_add_left hm2 1
    exact mul_le_mul hmass h1 (by positivity) hE
  have hpow : (ymSmearCurvKernelMass g K * (1 + ymBoltzmannMoment g K 2)) ^ n ≤
      (ymSmearCurvKernelMassMajorant g K * (1 + ymBoltzmannMomentShellMajorant g K 2)) ^ n :=
    pow_le_pow_left₀ (mul_nonneg hmass0 (by positivity)) hbase n
  have hM2n : 0 ≤ ymBoltzmannMomentShellMajorant g K (2 * n) := by
    have hL : 0 ≤ ymPartitionShapeLower (ymDimConn g K) (ymCurvGramScale g K) :=
      (ymPartitionShapeLower_pos _ (ymCurvGramScale_pos g hg K).le).le
    unfold ymBoltzmannMomentShellMajorant ymGaussianComparisonMajorant
    exact mul_nonneg (inv_nonneg.mpr hL)
      (mul_nonneg (pow_nonneg (le_trans (zero_le_one : (0 : ℝ) ≤ 1) (le_max_left (1 : ℝ) _)) _)
        (Real.rpow_nonneg (div_nonneg (by positivity)
          (ymBoltzmannCoercScale_pos g hg K).le) _))
  exact mul_le_mul hm2n hpow (pow_nonneg (mul_nonneg hmass0 (by positivity)) n) hM2n

/-- Pointwise temperate bound on a Schwartz function.
    Mathlib's `SchwartzMap.seminorm ℂ k 0` controls `‖x‖ ^ k * ‖f x‖`.
    `euclidSchwartz_integral_norm_le` is the integrated form of
    `pow_mul_le_of_le_of_pow_mul_le`, which needs both `seminorm ℂ 0 0`
    and `seminorm ℂ k 0` before the weight `(1 + ‖x‖) ^ (-k)` is legal.
    A single factor `seminorm ℂ k 0` does not dominate `‖f x‖` near `x = 0`. -/
theorem euclidSchwartz_norm_le_integrablePower_weight
    (f : 𝓢(EuclidSpacetime4, ℂ)) (x : EuclidSpacetime4) :
    ‖f x‖ ≤
      2 ^ (volume : Measure EuclidSpacetime4).integrablePower *
        (SchwartzMap.seminorm ℂ 0 0 f +
          SchwartzMap.seminorm ℂ (volume : Measure EuclidSpacetime4).integrablePower 0 f) *
        (1 + ‖x‖) ^
          (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) := by
  have h0 : ‖f x‖ ≤ SchwartzMap.seminorm ℂ 0 0 f :=
    SchwartzMap.norm_le_seminorm ℂ f x
  have hk : ‖x‖ ^ (0 + (volume : Measure EuclidSpacetime4).integrablePower) * ‖f x‖ ≤
      SchwartzMap.seminorm ℂ (volume : Measure EuclidSpacetime4).integrablePower 0 f := by
    simpa [zero_add] using
      SchwartzMap.norm_pow_mul_le_seminorm ℂ f
        (volume : Measure EuclidSpacetime4).integrablePower x
  have hmul := pow_mul_le_of_le_of_pow_mul_le (k := 0)
    (l := (volume : Measure EuclidSpacetime4).integrablePower)
    (norm_nonneg x) (norm_nonneg (f x)) h0 hk
  simpa [pow_zero, one_mul] using hmul

/-- Slot factor `2 ^ k * (seminorm 0 0 + seminorm k 0)` with
    `k = volume.integrablePower`. -/
noncomputable def euclidSchwartzTemperateFactor (f : 𝓢(EuclidSpacetime4, ℂ)) : ℝ :=
  2 ^ (volume : Measure EuclidSpacetime4).integrablePower *
    (SchwartzMap.seminorm ℂ 0 0 f +
      SchwartzMap.seminorm ℂ (volume : Measure EuclidSpacetime4).integrablePower 0 f)

theorem euclidSchwartzTemperateFactor_nonneg (f : 𝓢(EuclidSpacetime4, ℂ)) :
    0 ≤ euclidSchwartzTemperateFactor f := by
  unfold euclidSchwartzTemperateFactor
  exact mul_nonneg (pow_nonneg (by norm_num) _)
    (add_nonneg (euclidSchwartz_seminorm_nonneg 0 0 f)
      (euclidSchwartz_seminorm_nonneg _ 0 f))

private theorem euclidIntegrablePowerWeight_nonneg (x : EuclidSpacetime4) :
    0 ≤ (1 + ‖x‖) ^
      (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) :=
  Real.rpow_nonneg (by positivity) _

private theorem euclidIntegrablePowerWeight_le_one (x : EuclidSpacetime4) :
    (1 + ‖x‖) ^
      (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x])
    (neg_nonpos.mpr (Nat.cast_nonneg _))

private theorem euclidIntegrablePowerWeight_continuous :
    Continuous (fun x : EuclidSpacetime4 =>
      (1 + ‖x‖) ^
        (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ))) := by
  refine Continuous.rpow_const (continuous_const.add continuous_norm) fun x => Or.inl ?_
  exact ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖x‖)

private theorem ymSmearCurvPairTrace_weight_integrable
    (g : CartanFamily) (K : ℕ) (α β : ymPolyIdx (ymDimConn g K)) :
    Integrable (fun x : EuclidSpacetime4 =>
      (1 + ‖x‖) ^
        (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
        ‖ymSmearCurvPairTrace g K α β x‖) := by
  have hint := ymSmearCurvSumTrace_norm_integrable g K α β
  refine hint.mono'
    ((euclidIntegrablePowerWeight_continuous.mul
      (continuous_norm.comp (ymSmearCurvSumTrace_continuous g K α β))).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (euclidIntegrablePowerWeight_nonneg x) (norm_nonneg _))]
  exact mul_le_of_le_one_left (norm_nonneg _) (euclidIntegrablePowerWeight_le_one x)

/-- Weighted curvature-kernel pairing. The factor in front of the weighted mass is
    `euclidSchwartzTemperateFactor f = 2^k * (seminorm ℂ 0 0 + seminorm ℂ k 0)`,
    with `k = volume.integrablePower`, not `SchwartzMap.seminorm ℂ k 0 f` alone. -/
theorem ymSmearBasisPair_weighted_integral_norm_le
    (g : CartanFamily) (K : ℕ) (f : 𝓢(EuclidSpacetime4, ℂ))
    (α β : ymPolyIdx (ymDimConn g K)) :
    ‖∫ x : EuclidSpacetime4, f x * ymSmearCurvPairTrace g K α β x‖ ≤
      euclidSchwartzTemperateFactor f *
        ∫ x : EuclidSpacetime4,
          (1 + ‖x‖) ^
            (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
            ‖ymSmearCurvPairTrace g K α β x‖ := by
  have hdom := (ymSmearCurvPairTrace_weight_integrable g K α β).const_mul
    (euclidSchwartzTemperateFactor f)
  have hpt : ∀ x, ‖f x * ymSmearCurvPairTrace g K α β x‖ ≤
      euclidSchwartzTemperateFactor f *
        ((1 + ‖x‖) ^
          (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
          ‖ymSmearCurvPairTrace g K α β x‖) := by
    intro x
    rw [norm_mul]
    calc ‖f x‖ * ‖ymSmearCurvPairTrace g K α β x‖
        ≤ (euclidSchwartzTemperateFactor f *
            (1 + ‖x‖) ^
              (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ))) *
            ‖ymSmearCurvPairTrace g K α β x‖ := by
          rw [euclidSchwartzTemperateFactor]
          exact mul_le_mul_of_nonneg_right
            (euclidSchwartz_norm_le_integrablePower_weight f x) (norm_nonneg _)
      _ = euclidSchwartzTemperateFactor f *
            ((1 + ‖x‖) ^
              (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
              ‖ymSmearCurvPairTrace g K α β x‖) := by
          rw [euclidSchwartzTemperateFactor]; ring
  have hle := norm_integral_le_of_norm_le hdom (ae_of_all _ hpt)
  rwa [integral_const_mul] at hle

/-- Curvature-kernel mass with the summable weight `(1 + ‖x‖) ^ (-integrablePower)`. -/
noncomputable def ymSmearCurvKernelWeightedMass (g : CartanFamily) (K : ℕ) : ℝ :=
  ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K),
    ∫ x : EuclidSpacetime4,
      (1 + ‖x‖) ^
        (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
        ‖ymSmearCurvPairTrace g K α β x‖

theorem ymSmearCurvKernelWeightedMass_nonneg (g : CartanFamily) (K : ℕ) :
    0 ≤ ymSmearCurvKernelWeightedMass g K := by
  unfold ymSmearCurvKernelWeightedMass
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => mul_nonneg (euclidIntegrablePowerWeight_nonneg _) (norm_nonneg _)

private theorem norm_polyGauss_entry_le
    {Dshell Dα : ℕ} {c : ℝ} {z : EuclidSpacetime4 → ℂ}
    {pr pi : EuclidSpacetime4 → ℝ}
    (hDα : Dα ≤ 2 * Dshell) (hc : (1 : ℝ) / 2 ≤ c)
    (hpr : pr ∈ polySpace Dα) (hpi : pi ∈ polySpace Dα)
    (hre : ∀ x, (z x).re = pr x * gaussExp c x)
    (him : ∀ x, (z x).im = pi x * gaussExp c x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclidSpacetime4,
      ‖z x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ (2 * Dshell) * gaussExp (1 / 2) x := by
  obtain ⟨Cr, hCr, hbr⟩ := polySpace_bound hpr
  obtain ⟨Ci, hCi, hbi⟩ := polySpace_bound hpi
  refine ⟨Cr + Ci, add_nonneg hCr hCi, fun x => ?_⟩
  have hbase : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  have hpow : (1 + ‖x‖ ^ 2) ^ Dα ≤ (1 + ‖x‖ ^ 2) ^ (2 * Dshell) :=
    pow_le_pow_right₀ hbase hDα
  have hg : gaussExp c x ≤ gaussExp (1 / 2) x := by
    unfold gaussExp
    exact Real.exp_le_exp.mpr (by nlinarith [hc, sq_nonneg ‖x‖])
  have hpoly_re : |pr x| * gaussExp c x ≤
      Cr * (1 + ‖x‖ ^ 2) ^ (2 * Dshell) * gaussExp (1 / 2) x := by
    calc |pr x| * gaussExp c x
        ≤ (Cr * (1 + ‖x‖ ^ 2) ^ Dα) * gaussExp c x :=
          mul_le_mul_of_nonneg_right (hbr x) (Real.exp_pos _).le
      _ ≤ (Cr * (1 + ‖x‖ ^ 2) ^ (2 * Dshell)) * gaussExp c x := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow hCr
      _ ≤ (Cr * (1 + ‖x‖ ^ 2) ^ (2 * Dshell)) * gaussExp (1 / 2) x := by
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg hCr (pow_nonneg (by nlinarith [sq_nonneg ‖x‖]) _))
  have hpoly_im : |pi x| * gaussExp c x ≤
      Ci * (1 + ‖x‖ ^ 2) ^ (2 * Dshell) * gaussExp (1 / 2) x := by
    calc |pi x| * gaussExp c x
        ≤ (Ci * (1 + ‖x‖ ^ 2) ^ Dα) * gaussExp c x :=
          mul_le_mul_of_nonneg_right (hbi x) (Real.exp_pos _).le
      _ ≤ (Ci * (1 + ‖x‖ ^ 2) ^ (2 * Dshell)) * gaussExp c x := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left hpow hCi
      _ ≤ (Ci * (1 + ‖x‖ ^ 2) ^ (2 * Dshell)) * gaussExp (1 / 2) x := by
          exact mul_le_mul_of_nonneg_left hg
            (mul_nonneg hCi (pow_nonneg (by nlinarith [sq_nonneg ‖x‖]) _))
  have hnorm : ‖z x‖ ≤ |(z x).re| + |(z x).im| := by
    calc ‖z x‖
        = ‖((z x).re : ℂ) + ((z x).im : ℂ) * Complex.I‖ := by
            congr 1
            exact (Complex.re_add_im (z x)).symm
      _ ≤ ‖((z x).re : ℂ)‖ + ‖((z x).im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(z x).re| + |(z x).im| := by
          simp [Complex.norm_real, Complex.norm_I]
  calc ‖z x‖
      ≤ |(z x).re| + |(z x).im| := hnorm
    _ = |pr x| * gaussExp c x + |pi x| * gaussExp c x := by
        have hgpos : 0 < gaussExp c x := by unfold gaussExp; exact Real.exp_pos _
        rw [hre x, him x, abs_mul, abs_mul]
        simp only [abs_of_pos hgpos]
    _ ≤ (Cr + Ci) * (1 + ‖x‖ ^ 2) ^ (2 * Dshell) * gaussExp (1 / 2) x :=
        (add_le_add hpoly_re hpoly_im).trans (le_of_eq (by ring))

/-- Each curvature-basis matrix entry is `polySpace` of degree at most `2 * ymShellDegree`
    times `exp(-c ‖x‖²)` with `c ∈ {1/2, 1}`, hence dominated by degree `2 * ymShellDegree`
    times `exp(-‖x‖² / 2)`. -/
theorem ymCurvPolyBasis_entry_poly_decay
    (g : CartanFamily) (K : ℕ)
    (α : ymPolyIdx (ymDimConn g K)) (μ ν : Fin 4) (r s : Fin (lieMinRepDim g)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : EuclidSpacetime4,
      ‖ymCurvPolyBasis g K α x μ ν r s‖ ≤
        C * (1 + ‖x‖ ^ 2) ^ (2 * ymShellDegree g K) * gaussExp (1 / 2) x := by
  let D := ymShellDegree g K
  let N := lieMinRepDim g
  let b := stdOrthonormalBasis ℝ
    (YMTransverseSpace (lieMinRepDim g) (ymShellDegree g K))
  cases α with
  | inl i =>
    obtain ⟨qr1, qi1, hqr1, hqi1, heq1⟩ := matPartialDeriv_re_im (b i).val.2.1 μ ν r s
    obtain ⟨qr2, qi2, hqr2, hqi2, heq2⟩ := matPartialDeriv_re_im (b i).val.2.1 ν μ r s
    refine norm_polyGauss_entry_le (Dshell := D) (Dα := D + 1) (c := 1 / 2)
      (z := fun x => ymCurvPolyBasis g K (Sum.inl i) x μ ν r s)
      (pr := qr1 - qr2) (pi := qi1 - qi2)
      ?_ le_rfl ?_ ?_ ?_ ?_
    · have hDpos : 0 < D := ymShellDegree_pos g K
      omega
    · exact (polySpace (D + 1)).sub_mem hqr1 hqr2
    · exact (polySpace (D + 1)).sub_mem hqi1 hqi2
    · intro x
      change (ymLinearCurl (b i).val.1 μ ν x r s).re =
        (qr1 - qr2) x * gaussExp (1 / 2) x
      rw [ymLinearCurl, Matrix.sub_apply, Complex.sub_re, (heq1 x).1, (heq2 x).1]
      simp only [gaussHalf, sub_mul, Pi.sub_apply]
    · intro x
      change (ymLinearCurl (b i).val.1 μ ν x r s).im =
        (qi1 - qi2) x * gaussExp (1 / 2) x
      rw [ymLinearCurl, Matrix.sub_apply, Complex.sub_im, (heq1 x).2, (heq2 x).2]
      simp only [gaussHalf, sub_mul, Pi.sub_apply]
  | inr p =>
    have hmem : ymCurvPolyBasis g K (Sum.inr p) ∈ bQuad2FormSubmodule N D :=
      Submodule.subset_span ⟨p, rfl⟩
    obtain ⟨hre_ex, him_ex⟩ := bQuad2FormSubmodule_re_im hmem μ ν r s
    obtain ⟨pr, hpr, hpre⟩ := hre_ex
    obtain ⟨pi, hpi, hpim⟩ := him_ex
    exact norm_polyGauss_entry_le (Dshell := D) (Dα := D + D) (c := 1)
      (z := fun x => ymCurvPolyBasis g K (Sum.inr p) x μ ν r s)
      (pr := pr) (pi := pi)
      (hDα := by omega) (hc := by norm_num)
      hpr hpi hpre hpim

noncomputable def ymCurvEntryPolyConst (g : CartanFamily) (K : ℕ)
    (α : ymPolyIdx (ymDimConn g K)) (μ ν : Fin 4) (r s : Fin (lieMinRepDim g)) : ℝ :=
  Classical.choose (ymCurvPolyBasis_entry_poly_decay g K α μ ν r s)

theorem ymCurvEntryPolyConst_spec (g : CartanFamily) (K : ℕ)
    (α : ymPolyIdx (ymDimConn g K)) (μ ν : Fin 4) (r s : Fin (lieMinRepDim g)) :
    0 ≤ ymCurvEntryPolyConst g K α μ ν r s ∧ ∀ x : EuclidSpacetime4,
      ‖ymCurvPolyBasis g K α x μ ν r s‖ ≤
        ymCurvEntryPolyConst g K α μ ν r s *
          (1 + ‖x‖ ^ 2) ^ (2 * ymShellDegree g K) * gaussExp (1 / 2) x :=
  Classical.choose_spec (ymCurvPolyBasis_entry_poly_decay g K α μ ν r s)

theorem ymCurvEntryPolyConst_nonneg (g : CartanFamily) (K : ℕ)
    (α : ymPolyIdx (ymDimConn g K)) (μ ν : Fin 4) (r s : Fin (lieMinRepDim g)) :
    0 ≤ ymCurvEntryPolyConst g K α μ ν r s :=
  (ymCurvEntryPolyConst_spec g K α μ ν r s).1

theorem ymCurvEntryPolyConst_le (g : CartanFamily) (K : ℕ)
    (α : ymPolyIdx (ymDimConn g K)) (μ ν : Fin 4) (r s : Fin (lieMinRepDim g))
    (x : EuclidSpacetime4) :
    ‖ymCurvPolyBasis g K α x μ ν r s‖ ≤
      ymCurvEntryPolyConst g K α μ ν r s *
        (1 + ‖x‖ ^ 2) ^ (2 * ymShellDegree g K) * gaussExp (1 / 2) x :=
  (ymCurvEntryPolyConst_spec g K α μ ν r s).2 x

private theorem polyGaussHalf_sq (D : ℕ) (x : EuclidSpacetime4) :
    ((1 + ‖x‖ ^ 2) ^ (2 * D) * gaussExp (1 / 2) x) ^ 2 =
      (1 + ‖x‖ ^ 2) ^ (4 * D) * Real.exp (-(1 : ℝ) * ‖x‖ ^ 2) := by
  rw [mul_pow]
  have hpoly : ((1 + ‖x‖ ^ 2) ^ (2 * D)) ^ 2 = (1 + ‖x‖ ^ 2) ^ (4 * D) := by
    rw [pow_two, ← pow_add]
    congr 1
    omega
  have hg : (gaussExp (1 / 2) x) ^ 2 = Real.exp (-(1 : ℝ) * ‖x‖ ^ 2) := by
    rw [pow_two, gaussHalf_mul_self x]
    unfold gaussExp
    congr 1
  rw [hpoly, hg]

/-- Sum of squares of the `polySpace_bound` constants of one shell's curvature basis. -/
noncomputable def ymCurvEntryPolyConstSqSum (g : CartanFamily) (K : ℕ) : ℝ :=
  ∑ α : ymPolyIdx (ymDimConn g K), ∑ μ : Fin 4, ∑ ν : Fin 4,
    ∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
      (ymCurvEntryPolyConst g K α μ ν r s) ^ 2

theorem ymCurvEntryPolyConstSqSum_nonneg (g : CartanFamily) (K : ℕ) :
    0 ≤ ymCurvEntryPolyConstSqSum g K := by
  unfold ymCurvEntryPolyConstSqSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem ymCurvBasis_hsNormSq_le_polyGauss
    (g : CartanFamily) (K : ℕ) (γ : ymPolyIdx (ymDimConn g K))
    (x : EuclidSpacetime4) (μ ν : Fin 4) :
    hsNormSq (ymCurvPolyBasis g K γ x μ ν) ≤
      (∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
        (ymCurvEntryPolyConst g K γ μ ν r s) ^ 2) *
        ((1 + ‖x‖ ^ 2) ^ (4 * ymShellDegree g K) *
          Real.exp (-(1 : ℝ) * ‖x‖ ^ 2)) := by
  let D := ymShellDegree g K
  let R : ℝ := (1 + ‖x‖ ^ 2) ^ (2 * D) * gaussExp (1 / 2) x
  unfold hsNormSq
  have hterm : ∀ r s, ‖ymCurvPolyBasis g K γ x μ ν r s‖ ^ 2 ≤
      (ymCurvEntryPolyConst g K γ μ ν r s) ^ 2 * R ^ 2 := by
    intro r s
    have hle : ‖ymCurvPolyBasis g K γ x μ ν r s‖ ≤
        ymCurvEntryPolyConst g K γ μ ν r s * R := by
      simpa [R, mul_assoc] using ymCurvEntryPolyConst_le g K γ μ ν r s x
    calc ‖ymCurvPolyBasis g K γ x μ ν r s‖ ^ 2
        ≤ (ymCurvEntryPolyConst g K γ μ ν r s * R) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (ymCurvEntryPolyConst g K γ μ ν r s) ^ 2 * R ^ 2 := by ring
  refine le_trans (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hterm r s) ?_
  simp_rw [← Finset.sum_mul]
  rw [polyGaussHalf_sq D x]

/-- **Weighted curvature-kernel mass growth (`0 sorry`)**:
    `ymSmearCurvKernelWeightedMass g K
      ≤ 2 * (ymDimConn g K + ymDimConn g K ^ 2)
        * ymCurvEntryPolyConstSqSum g K
        * ymGaussianComparisonMajorant 4 (4 * ymShellDegree g K) 1`.
    The gaussian majorant is `(max 1 (2 * (4 * ymShellDegree g K + 1))) ^ (4 * ymShellDegree g K)
      * (2π) ^ 2`. The sum of squares runs over `ymPolyIdx (ymDimConn g K)`, so the
    prefactor still grows with `ymDimConn g K`, and the gaussian moment still grows with
    `ymShellDegree g K`. -/
theorem ymSmearCurvKernelWeightedMass_le (g : CartanFamily) (K : ℕ) :
    ymSmearCurvKernelWeightedMass g K ≤
      2 * ((ymDimConn g K + ymDimConn g K * ymDimConn g K : ℕ) : ℝ) *
        ymCurvEntryPolyConstSqSum g K *
        ymGaussianComparisonMajorant 4 (4 * ymShellDegree g K) 1 := by
  let D := ymShellDegree g K
  let Q : EuclidSpacetime4 → ℝ := fun x =>
    (1 + ‖x‖ ^ 2) ^ (4 * D) * Real.exp (-(1 : ℝ) * ‖x‖ ^ 2)
  let S : ymPolyIdx (ymDimConn g K) → ℝ := fun γ =>
    ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
      (ymCurvEntryPolyConst g K γ μ ν r s) ^ 2
  have hSnn : ∀ γ, 0 ≤ S γ := fun γ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hintQ : Integrable Q := by
    have h := ymGaussianComparison_integrable 4 (4 * D) (by norm_num : (0 : ℝ) < 1)
    simpa [Q, D, EuclidSpacetime4] using h
  have hmajor : ∫ x, Q x ≤ ymGaussianComparisonMajorant 4 (4 * D) 1 := by
    have h := ymGaussianComparisonIntegral_le_majorant 4 (4 * D) (by norm_num : (0 : ℝ) < 1)
    simpa [Q, D, ymGaussianComparisonIntegral, EuclidSpacetime4] using h
  have hpair : ∀ α β,
      ∫ x : EuclidSpacetime4,
        (1 + ‖x‖) ^
          (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
          ‖ymSmearCurvPairTrace g K α β x‖ ≤
        (S α + S β) * ymGaussianComparisonMajorant 4 (4 * D) 1 := by
    intro α β
    have hpt : ∀ x, (1 + ‖x‖) ^
        (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
        ‖ymSmearCurvPairTrace g K α β x‖ ≤ (S α + S β) * Q x := by
      intro x
      have htrace : ‖ymSmearCurvPairTrace g K α β x‖ ≤ (S α + S β) * Q x := by
        refine (ymSmearCurvPairTrace_norm_le_hs g K α β x).trans ?_
        have hμν : ∀ μ ν,
            hsNormSq (ymCurvPolyBasis g K α x μ ν) +
              hsNormSq (ymCurvPolyBasis g K β x μ ν) ≤
              ((∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
                  (ymCurvEntryPolyConst g K α μ ν r s) ^ 2) +
                (∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
                  (ymCurvEntryPolyConst g K β μ ν r s) ^ 2)) * Q x := by
          intro μ ν
          refine (add_le_add
            (ymCurvBasis_hsNormSq_le_polyGauss g K α x μ ν)
            (ymCurvBasis_hsNormSq_le_polyGauss g K β x μ ν)).trans (le_of_eq ?_)
          dsimp [Q, D]
          rw [← add_mul]
        refine le_trans
          (Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => hμν μ ν) ?_
        have hSA : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin (lieMinRepDim g),
            ∑ s : Fin (lieMinRepDim g), (ymCurvEntryPolyConst g K α μ ν r s) ^ 2) = S α := by
          rfl
        have hSB : (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r : Fin (lieMinRepDim g),
            ∑ s : Fin (lieMinRepDim g), (ymCurvEntryPolyConst g K β μ ν r s) ^ 2) = S β := by
          rfl
        calc (∑ μ : Fin 4, ∑ ν : Fin 4,
            ((∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
                (ymCurvEntryPolyConst g K α μ ν r s) ^ 2) +
              (∑ r : Fin (lieMinRepDim g), ∑ s : Fin (lieMinRepDim g),
                (ymCurvEntryPolyConst g K β μ ν r s) ^ 2)) * Q x)
            = (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r, ∑ s,
                (ymCurvEntryPolyConst g K α μ ν r s) ^ 2) * Q x +
              (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ r, ∑ s,
                (ymCurvEntryPolyConst g K β μ ν r s) ^ 2) * Q x := by
              simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
          _ ≤ (S α + S β) * Q x := by
              rw [hSA, hSB, ← add_mul]
      exact le_trans
        (mul_le_of_le_one_left (norm_nonneg _) (euclidIntegrablePowerWeight_le_one x))
        htrace
    have hintW := ymSmearCurvPairTrace_weight_integrable g K α β
    have hintR := hintQ.const_mul (S α + S β)
    have hle := integral_mono hintW hintR hpt
    rw [integral_const_mul] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hmajor (add_nonneg (hSnn α) (hSnn β)))
  have hmass : ymSmearCurvKernelWeightedMass g K ≤
      ∑ α, ∑ β, (S α + S β) * ymGaussianComparisonMajorant 4 (4 * D) 1 := by
    unfold ymSmearCurvKernelWeightedMass
    exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hpair α β
  have hsplit : (∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), (S α + S β)) =
      (∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), S α) +
        (∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), S β) := by
    calc (∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), (S α + S β))
        = ∑ α : ymPolyIdx (ymDimConn g K),
            ((∑ β : ymPolyIdx (ymDimConn g K), S α) +
              (∑ β : ymPolyIdx (ymDimConn g K), S β)) := by
            refine Finset.sum_congr rfl fun _ _ => ?_
            exact Finset.sum_add_distrib
      _ = (∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), S α) +
            (∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), S β) :=
          Finset.sum_add_distrib
  have hcardα : (Fintype.card (ymPolyIdx (ymDimConn g K)) : ℝ) * ∑ α, S α =
      ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), S α := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    symm
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcardβ : (Fintype.card (ymPolyIdx (ymDimConn g K)) : ℝ) *
        ∑ β : ymPolyIdx (ymDimConn g K), S β =
      ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K), S β := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    symm
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsum : ∑ α, ∑ β, (S α + S β) =
      2 * (Fintype.card (ymPolyIdx (ymDimConn g K)) : ℝ) * ∑ α, S α := by
    rw [hsplit, ← hcardα, ← hcardβ]
    ring
  have hSsum : ∑ α, S α = ymCurvEntryPolyConstSqSum g K := by
    unfold ymCurvEntryPolyConstSqSum S
    rfl
  have hcard : (Fintype.card (ymPolyIdx (ymDimConn g K)) : ℝ) =
      ((ymDimConn g K + ymDimConn g K * ymDimConn g K : ℕ) : ℝ) := by
    exact_mod_cast ymPolyIdx_card (ymDimConn g K)
  have hfactor : (∑ α, ∑ β, (S α + S β) * ymGaussianComparisonMajorant 4 (4 * D) 1) =
      (∑ α, ∑ β, (S α + S β)) * ymGaussianComparisonMajorant 4 (4 * D) 1 := by
    simp_rw [← Finset.sum_mul]
  calc ymSmearCurvKernelWeightedMass g K
      ≤ ∑ α, ∑ β, (S α + S β) * ymGaussianComparisonMajorant 4 (4 * D) 1 := hmass
    _ = (∑ α, ∑ β, (S α + S β)) * ymGaussianComparisonMajorant 4 (4 * D) 1 := hfactor
    _ = (2 * (Fintype.card (ymPolyIdx (ymDimConn g K)) : ℝ) * ∑ α, S α) *
          ymGaussianComparisonMajorant 4 (4 * D) 1 := by rw [hsum]
    _ = 2 * ((ymDimConn g K + ymDimConn g K * ymDimConn g K : ℕ) : ℝ) *
          ymCurvEntryPolyConstSqSum g K *
          ymGaussianComparisonMajorant 4 (4 * ymShellDegree g K) 1 := by
        rw [hcard, hSsum]

/-- Raw smear bound with the weighted kernel mass and the temperate factor
    `2^k (seminorm 0 0 + seminorm k 0)`. -/
theorem ymRawSmearCurvature_weighted_seminorm_poly_bound
    (g : CartanFamily) (K : ℕ) (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymRawSmearCurvature g K f c‖ ≤
      ymSmearCurvKernelWeightedMass g K * euclidSchwartzTemperateFactor f *
        (1 + ‖c‖ ^ 2) ^ 2 := by
  rw [ymRawSmearCurvature_expand g K f c]
  have hterm : ∀ α β,
      ‖((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
        (∫ x : EuclidSpacetime4, f x * ymSmearCurvPairTrace g K α β x)‖ ≤
      (∫ x : EuclidSpacetime4,
        (1 + ‖x‖) ^ (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
          ‖ymSmearCurvPairTrace g K α β x‖) *
        euclidSchwartzTemperateFactor f * (1 + ‖c‖ ^ 2) ^ 2 := by
    intro α β
    have hcoeff := ymSmearBasisPair_weighted_integral_norm_le g K f α β
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have habs : |ymCoordPoly α c| * |ymCoordPoly β c| ≤ (1 + ‖c‖ ^ 2) ^ 2 := by
      rw [sq]
      exact mul_le_mul (ymCoordPoly_abs_le α c) (ymCoordPoly_abs_le β c)
        (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 1 + ‖c‖ ^ 2)
    calc |ymCoordPoly α c| * |ymCoordPoly β c| *
          ‖∫ x : EuclidSpacetime4, f x * ymSmearCurvPairTrace g K α β x‖
        ≤ (1 + ‖c‖ ^ 2) ^ 2 *
            (euclidSchwartzTemperateFactor f *
              ∫ x : EuclidSpacetime4,
                (1 + ‖x‖) ^
                  (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
                  ‖ymSmearCurvPairTrace g K α β x‖) :=
          mul_le_mul habs hcoeff (norm_nonneg _)
            (by positivity : (0 : ℝ) ≤ (1 + ‖c‖ ^ 2) ^ 2)
      _ = (∫ x : EuclidSpacetime4,
            (1 + ‖x‖) ^ (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
              ‖ymSmearCurvPairTrace g K α β x‖) *
            euclidSchwartzTemperateFactor f * (1 + ‖c‖ ^ 2) ^ 2 := by ring
  let bound : ymPolyIdx (ymDimConn g K) → ymPolyIdx (ymDimConn g K) → ℝ :=
    fun α β =>
      (∫ x : EuclidSpacetime4,
        (1 + ‖x‖) ^ (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
          ‖ymSmearCurvPairTrace g K α β x‖) *
        euclidSchwartzTemperateFactor f * (1 + ‖c‖ ^ 2) ^ 2
  have hterm' : ∀ α β,
      ‖((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
        (∫ x : EuclidSpacetime4,
          f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
            Matrix.trace (ymCurvPolyBasis g K α x μ ν *
              ymCurvPolyBasis g K β x μ ν))‖ ≤ bound α β := by
    intro α β
    simpa only [bound, ymSmearCurvPairTrace] using hterm α β
  have hsum_le : (∑ α, ∑ β,
      ‖((ymCoordPoly α c * ymCoordPoly β c : ℝ) : ℂ) *
        (∫ x : EuclidSpacetime4,
          f x * ∑ μ : Fin 4, ∑ ν : Fin 4,
            Matrix.trace (ymCurvPolyBasis g K α x μ ν *
              ymCurvPolyBasis g K β x μ ν))‖) ≤ ∑ α, ∑ β, bound α β :=
    Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hterm' α β
  have hsum_eq : (∑ α, ∑ β, bound α β) =
      ymSmearCurvKernelWeightedMass g K * euclidSchwartzTemperateFactor f *
        (1 + ‖c‖ ^ 2) ^ 2 := by
    unfold bound ymSmearCurvKernelWeightedMass
    set s : ℝ := euclidSchwartzTemperateFactor f * (1 + ‖c‖ ^ 2) ^ 2
    have hfac : ∀ α β,
        (∫ x : EuclidSpacetime4,
          (1 + ‖x‖) ^ (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
            ‖ymSmearCurvPairTrace g K α β x‖) *
          euclidSchwartzTemperateFactor f * (1 + ‖c‖ ^ 2) ^ 2 =
        (∫ x : EuclidSpacetime4,
          (1 + ‖x‖) ^ (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) *
            ‖ymSmearCurvPairTrace g K α β x‖) * s :=
      fun _ _ => by dsimp only [s]; ring
    simp_rw [hfac, ← Finset.sum_mul]
    dsimp only [s]
    rw [mul_assoc]
  exact le_trans (norm_sum_le _ _)
    (le_trans (Finset.sum_le_sum fun α _ => norm_sum_le _ _)
      (le_trans hsum_le (le_of_eq hsum_eq)))

theorem ymSmearTadpole_weighted_seminorm_bound
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    ‖ymSmearTadpole g K f‖ ≤
      ymSmearCurvKernelWeightedMass g K * euclidSchwartzTemperateFactor f *
        ymBoltzmannMoment g K 2 := by
  have hZ : 0 < spectralPathPartition (ymActionAt g K) := ymSpectralPartition_pos g hg K
  set mass : ℝ := ymSmearCurvKernelWeightedMass g K
  set semi : ℝ := euclidSchwartzTemperateFactor f
  have hint_poly : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      mass * semi * ((1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c))) :=
    (ymBoltzmannWeight_pow_integrable g hg K 2).const_mul (mass * semi)
  unfold ymSmearTadpole spectralPathExpectation
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg hZ.le]
  have hInt : ‖∫ c, ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
      mass * semi * ∫ c, (1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c) := by
    have hpt : ∀ c, ‖ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
        mass * semi * ((1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c)) := by
      intro c
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖ymRawSmearCurvature g K f c‖ * Real.exp (-ymActionAt g K c)
          ≤ (mass * semi * (1 + ‖c‖ ^ 2) ^ 2) * Real.exp (-ymActionAt g K c) :=
            mul_le_mul_of_nonneg_right
              (ymRawSmearCurvature_weighted_seminorm_poly_bound g K f c)
              (Real.exp_pos _).le
        _ = mass * semi * ((1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c)) := by ring
    have hle := norm_integral_le_of_norm_le hint_poly (ae_of_all _ hpt)
    rwa [integral_const_mul] at hle
  calc (spectralPathPartition (ymActionAt g K))⁻¹ *
        ‖∫ c, ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ)‖
      ≤ (spectralPathPartition (ymActionAt g K))⁻¹ *
          (mass * semi * ∫ c, (1 + ‖c‖ ^ 2) ^ 2 * Real.exp (-ymActionAt g K c)) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hZ.le)
    _ = ymSmearCurvKernelWeightedMass g K * euclidSchwartzTemperateFactor f *
          ymBoltzmannMoment g K 2 := by
        unfold ymBoltzmannMoment
        dsimp only [mass, semi]
        ring

theorem ymSmearCurvature_weighted_seminorm_poly_bound
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymSmearCurvature g K f c‖ ≤
      (ymSmearCurvKernelWeightedMass g K * (1 + ymBoltzmannMoment g K 2)) *
        euclidSchwartzTemperateFactor f * (1 + ‖c‖ ^ 2) ^ 2 := by
  set mass : ℝ := ymSmearCurvKernelWeightedMass g K
  set semi : ℝ := euclidSchwartzTemperateFactor f
  set moment : ℝ := ymBoltzmannMoment g K 2
  set poly : ℝ := (1 + ‖c‖ ^ 2) ^ 2
  have hraw := ymRawSmearCurvature_weighted_seminorm_poly_bound g K f c
  have htad := ymSmearTadpole_weighted_seminorm_bound g hg K f
  have hmass : 0 ≤ mass := ymSmearCurvKernelWeightedMass_nonneg g K
  have hsemi : 0 ≤ semi := euclidSchwartzTemperateFactor_nonneg f
  have hmoment : 0 ≤ moment := ymBoltzmannMoment_nonneg g hg K 2
  have h1 : (1 : ℝ) ≤ poly := by
    dsimp only [poly]
    nlinarith [sq_nonneg ‖c‖]
  unfold ymSmearCurvature
  calc ‖ymRawSmearCurvature g K f c - ymSmearTadpole g K f‖
      ≤ ‖ymRawSmearCurvature g K f c‖ + ‖ymSmearTadpole g K f‖ := norm_sub_le _ _
    _ ≤ mass * semi * poly + mass * semi * moment := by
        dsimp only [mass, semi, moment, poly] at hraw htad ⊢
        exact add_le_add hraw htad
    _ = mass * semi * (poly + moment) := by ring
    _ ≤ mass * semi * (poly + moment * poly) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (le_mul_of_one_le_right hmoment h1))
          (mul_nonneg hmass hsemi)
    _ = (mass * (1 + moment)) * semi * poly := by ring

theorem ymSchwartzObsAt_weighted_seminorm_poly_bound
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (K n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymSchwartzObsAt g K n f c‖ ≤
      (ymSmearCurvKernelWeightedMass g K * (1 + ymBoltzmannMoment g K 2)) ^ n *
        (∏ i : Fin n, euclidSchwartzTemperateFactor (f i)) *
        (1 + ‖c‖ ^ 2) ^ (2 * n) := by
  unfold ymSchwartzObsAt
  rw [norm_prod]
  set A : ℝ := ymSmearCurvKernelWeightedMass g K * (1 + ymBoltzmannMoment g K 2)
  have hprod : (∏ i : Fin n, ‖ymSmearCurvature g K (f i) c‖) ≤
      ∏ i : Fin n, ((A * euclidSchwartzTemperateFactor (f i)) * (1 + ‖c‖ ^ 2) ^ 2) := by
    gcongr with i _
    simpa only [A, mul_assoc] using
      ymSmearCurvature_weighted_seminorm_poly_bound g hg K (f i) c
  refine le_trans hprod (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_assoc]

/-- Shellwise prefactor using the weighted kernel mass. -/
noncomputable def ymSchwingerWeightedSeminormPrefactor (g : CartanFamily) (K n : ℕ) : ℝ :=
  ymBoltzmannMoment g K (2 * n) *
    (ymSmearCurvKernelWeightedMass g K * (1 + ymBoltzmannMoment g K 2)) ^ n

/-- **Weighted shellwise Schwinger bound (`0 sorry`)**:
    `‖ymSpectralSchwinger g K n f‖ ≤ ymSchwingerWeightedSeminormPrefactor g K n *
      ∏ i, 2^k (seminorm ℂ 0 0 (f i) + seminorm ℂ k 0 (f i))`,
    where `k = volume.integrablePower`. -/
theorem ymSpectralSchwinger_weighted_seminorm_moment_bound
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (K n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ‖ymSpectralSchwinger g K n f‖ ≤
      ymSchwingerWeightedSeminormPrefactor g K n *
        ∏ i : Fin n, euclidSchwartzTemperateFactor (f i) := by
  set semiProd : ℝ := ∏ i : Fin n, euclidSchwartzTemperateFactor (f i)
  set pref : ℝ :=
    (ymSmearCurvKernelWeightedMass g K * (1 + ymBoltzmannMoment g K 2)) ^ n
  have hZ : 0 < spectralPathPartition (ymActionAt g K) := ymSpectralPartition_pos g hg K
  have hpoint : ∀ c, ‖ymSchwartzObsAt g K n f c‖ ≤
      pref * semiProd * (1 + ‖c‖ ^ 2) ^ (2 * n) := by
    intro c
    simpa only [pref, semiProd, mul_assoc] using
      ymSchwartzObsAt_weighted_seminorm_poly_bound g hg K n f c
  have hint_poly : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      pref * semiProd *
        ((1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c))) :=
    (ymBoltzmannWeight_pow_integrable g hg K (2 * n)).const_mul (pref * semiProd)
  unfold ymSpectralSchwinger spectralPathExpectation
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg hZ.le]
  have hInt : ‖∫ c, ymSchwartzObsAt g K n f c * (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
      pref * semiProd *
        ∫ c, (1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c) := by
    have hpt : ∀ c, ‖ymSchwartzObsAt g K n f c * (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
        pref * semiProd *
          ((1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c)) := by
      intro c
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖ymSchwartzObsAt g K n f c‖ * Real.exp (-ymActionAt g K c)
          ≤ (pref * semiProd * (1 + ‖c‖ ^ 2) ^ (2 * n)) *
              Real.exp (-ymActionAt g K c) :=
            mul_le_mul_of_nonneg_right (hpoint c) (Real.exp_pos _).le
        _ = pref * semiProd *
              ((1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c)) := by ring
    have hle := norm_integral_le_of_norm_le hint_poly (ae_of_all _ hpt)
    rwa [integral_const_mul] at hle
  calc (spectralPathPartition (ymActionAt g K))⁻¹ *
        ‖∫ c, ymSchwartzObsAt g K n f c * (Real.exp (-ymActionAt g K c) : ℂ)‖
      ≤ (spectralPathPartition (ymActionAt g K))⁻¹ *
          (pref * semiProd *
            ∫ c, (1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c)) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hZ.le)
    _ = ymSchwingerWeightedSeminormPrefactor g K n * semiProd := by
        have hmom : ymBoltzmannMoment g K (2 * n) =
            (spectralPathPartition (ymActionAt g K))⁻¹ *
              ∫ c, (1 + ‖c‖ ^ 2) ^ (2 * n) * Real.exp (-ymActionAt g K c) := rfl
        unfold ymSchwingerWeightedSeminormPrefactor
        rw [hmom]
        dsimp only [pref, semiProd]
        ring

/-- The weighted prefactor is bounded by the poly-Gaussian growth
    `moment_{2n}(K) * (2 * (d + d^2) * Σ C^2 * Gauss(4 D) * (1 + moment_2(K))) ^ n`,
    with `d = ymDimConn g K` and `D = ymShellDegree g K`. -/
theorem ymSchwingerWeightedSeminormPrefactor_le_polyGauss
    (g : CartanFamily) (hg : isValidCompactSimple g) (K n : ℕ) :
    ymSchwingerWeightedSeminormPrefactor g K n ≤
      ymBoltzmannMoment g K (2 * n) *
        ((2 * ((ymDimConn g K + ymDimConn g K * ymDimConn g K : ℕ) : ℝ) *
            ymCurvEntryPolyConstSqSum g K *
            ymGaussianComparisonMajorant 4 (4 * ymShellDegree g K) 1) *
          (1 + ymBoltzmannMoment g K 2)) ^ n := by
  have hmass := ymSmearCurvKernelWeightedMass_le g K
  have hm2 := ymBoltzmannMoment_nonneg g hg K 2
  have hm2n := ymBoltzmannMoment_nonneg g hg K (2 * n)
  set major : ℝ :=
    2 * ((ymDimConn g K + ymDimConn g K * ymDimConn g K : ℕ) : ℝ) *
      ymCurvEntryPolyConstSqSum g K *
      ymGaussianComparisonMajorant 4 (4 * ymShellDegree g K) 1
  have hbase : ymSmearCurvKernelWeightedMass g K * (1 + ymBoltzmannMoment g K 2) ≤
      major * (1 + ymBoltzmannMoment g K 2) :=
    mul_le_mul_of_nonneg_right hmass (by linarith)
  have hpow : (ymSmearCurvKernelWeightedMass g K * (1 + ymBoltzmannMoment g K 2)) ^ n ≤
      (major * (1 + ymBoltzmannMoment g K 2)) ^ n :=
    pow_le_pow_left₀ (mul_nonneg (ymSmearCurvKernelWeightedMass_nonneg g K) (by linarith))
      hbase n
  unfold ymSchwingerWeightedSeminormPrefactor
  exact mul_le_mul_of_nonneg_left hpow hm2n

/-- Integrated Hilbert–Schmidt energy density of the curvature 2-form at coefficient `c`.
    The index set `ymPolyIdx` does not appear: this is `∑_{μ,ν} ‖F_{μν}(A(c))‖²_HS`. -/
noncomputable def ymCurvatureEnergyDensity (g : CartanFamily) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) (x : EuclidSpacetime4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    hsNormSq (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)

theorem ymCurvatureEnergyDensity_nonneg (g : CartanFamily) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) (x : EuclidSpacetime4) :
    0 ≤ ymCurvatureEnergyDensity g K c x := by
  unfold ymCurvatureEnergyDensity
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hsNormSq_nonneg _

/-- Basis expansion of the energy density. Orthonormality of `ymConnEquiv` is the
    input `‖(ymConnEquiv g K).symm c‖ = ‖c‖` already recorded in
    `ymActionAt_coercive_lower`; it is not reproved here. -/
private theorem ymCurvatureEnergyDensity_expand (g : CartanFamily) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    (fun x : EuclidSpacetime4 => ymCurvatureEnergyDensity g K c x) =
      fun x => ∑ α : ymPolyIdx (ymDimConn g K), ∑ β : ymPolyIdx (ymDimConn g K),
        (ymCoordPoly α c * ymCoordPoly β c) *
          (∑ μ : Fin 4, ∑ ν : Fin 4,
            hsMatInner (ymCurvPolyBasis g K α x μ ν) (ymCurvPolyBasis g K β x μ ν)) := by
  ext x
  unfold ymCurvatureEnergyDensity
  simp_rw [← hsMatInner_self, ymCurvature_coord_decomp, hsMatInner_finset_sum_bilin]
  conv_lhs => arg 2; ext μ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext α; arg 2; ext μ; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext α; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm

theorem ymCurvatureEnergyDensity_integrable (g : CartanFamily) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    Integrable (ymCurvatureEnergyDensity g K c) := by
  change Integrable (fun x : EuclidSpacetime4 => ymCurvatureEnergyDensity g K c x)
  rw [ymCurvatureEnergyDensity_expand g K c]
  exact integrable_finset_sum_zm Finset.univ _ fun α _ =>
    integrable_finset_sum_zm Finset.univ _ fun β _ =>
      (integrable_finset_sum_zm Finset.univ _ fun μ _ =>
        integrable_finset_sum_zm Finset.univ _ fun ν _ =>
          ymCurvPolyBasis_pair_int g K α β μ ν).const_mul _

/-- Skew-Hermitian identity `∑_{μ,ν} tr(F_{μν}²) = -∑_{μ,ν} ‖F_{μν}‖²_HS` on the shell. -/
private theorem ymCurvature_sum_trace_eq_neg_hs (g : CartanFamily) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) (x : EuclidSpacetime4) :
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
        ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) =
    - (ymCurvatureEnergyDensity g K c x : ℂ) := by
  have hμν : ∀ μ ν : Fin 4,
      Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
        ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x) =
      - (hsNormSq (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x) : ℂ) :=
    fun μ ν => su_trace_sq_eq_neg_hsNormSq
      (ymCurvature_mem_su ((ymConnEquiv g K).symm c).val.2.1 μ ν x).1
  unfold ymCurvatureEnergyDensity
  simp_rw [hμν, Finset.sum_neg_distrib, ← Complex.ofReal_sum]

/-- **Spatial Cauchy–Schwarz for the raw curvature smear (`0 sorry`)**:
    `‖ymRawSmearCurvature g K f c‖ ≤ euclidSchwartzTemperateFactor f *
      (1 + ∫ ∑_{μ,ν} ‖F_{μν}(A(c))‖²_HS)`.
    The right-hand side does not sum over `ymPolyIdx` and does not multiply by
    `ymDimConn` or `ymShellDegree`. `‖f x‖ ≤ temperateFactor f` uses
    `(1+‖x‖)^{-k} ≤ 1`. -/
theorem ymRawSmearCurvature_le_temperate_energy
    (g : CartanFamily) (K : ℕ) (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymRawSmearCurvature g K f c‖ ≤
      euclidSchwartzTemperateFactor f *
        (1 + ∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          hsNormSq (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) := by
  have henergy_int := ymCurvatureEnergyDensity_integrable g K c
  set ρ : EuclidSpacetime4 → ℝ := ymCurvatureEnergyDensity g K c
  have hρ_nn : ∀ x, 0 ≤ ρ x := ymCurvatureEnergyDensity_nonneg g K c
  have htr : ∀ x, (∑ μ : Fin 4, ∑ ν : Fin 4,
      Matrix.trace (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x *
        ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) = - (ρ x : ℂ) :=
    fun x => ymCurvature_sum_trace_eq_neg_hs g K c x
  unfold ymRawSmearCurvature
  simp_rw [htr]
  set T : ℝ := euclidSchwartzTemperateFactor f
  have hT : 0 ≤ T := euclidSchwartzTemperateFactor_nonneg f
  have hdom : Integrable (fun x : EuclidSpacetime4 => T * ρ x) := henergy_int.const_mul T
  have hpt : ∀ x, ‖f x * (-(ρ x : ℂ))‖ ≤ T * ρ x := by
    intro x
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ_nn x)]
    have hf : ‖f x‖ ≤ T *
        (1 + ‖x‖) ^ (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ)) := by
      simpa [T, euclidSchwartzTemperateFactor] using
        euclidSchwartz_norm_le_integrablePower_weight f x
    have hw := euclidIntegrablePowerWeight_le_one x
    calc ‖f x‖ * ρ x
        ≤ (T * (1 + ‖x‖) ^
            (-((volume : Measure EuclidSpacetime4).integrablePower : ℝ))) * ρ x :=
          mul_le_mul_of_nonneg_right hf (hρ_nn x)
      _ ≤ T * ρ x := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hρ_nn x) hw) hT
  have hle := norm_integral_le_of_norm_le hdom (ae_of_all _ hpt)
  rw [integral_const_mul] at hle
  have hintρ : 0 ≤ ∫ x, ρ x := integral_nonneg hρ_nn
  have hslack : T * ∫ x, ρ x ≤ T * (1 + ∫ x, ρ x) := by
    exact mul_le_mul_of_nonneg_left (by linarith) hT
  simpa [ρ, ymCurvatureEnergyDensity] using hle.trans hslack

/-- `∫ ∑_{μ,ν} ‖F‖²_HS = 2 * ymActionAt / scaleFreeKineticCoeff`, with no `ymDimConn` factor. -/
theorem ymCurvatureEnergy_integral_eq_action
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ∫ x : EuclidSpacetime4, ymCurvatureEnergyDensity g K c x =
      2 * ymActionAt g K c / scaleFreeKineticCoeff g K := by
  have hκ : scaleFreeKineticCoeff g K ≠ 0 :=
    ne_of_gt (scaleFreeKineticCoeff_pos g hg K)
  have hA : ymActionAt g K c =
      (scaleFreeKineticCoeff g K / 2) *
        ∫ x : EuclidSpacetime4, ymCurvatureEnergyDensity g K c x := by
    unfold ymActionAt ymCurvatureEnergyDensity
    rfl
  have hmul :
      (∫ x : EuclidSpacetime4, ymCurvatureEnergyDensity g K c x) *
        scaleFreeKineticCoeff g K =
      2 * ymActionAt g K c := by
    rw [hA]
    ring
  exact (eq_div_iff hκ).2 hmul

/-- Coefficient `1 + 2 S_K(c) / f₀(K)` controlled by the spatial energy bound. -/
noncomputable def ymKineticShift (g : CartanFamily) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) : ℝ :=
  1 + 2 * ymActionAt g K c / scaleFreeKineticCoeff g K

theorem ymRawSmearCurvature_le_temperate_shift
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymRawSmearCurvature g K f c‖ ≤
      euclidSchwartzTemperateFactor f * ymKineticShift g K c := by
  have henergy := ymRawSmearCurvature_le_temperate_energy g K f c
  have heq := ymCurvatureEnergy_integral_eq_action g hg K c
  have hsum : (∫ x : EuclidSpacetime4, ∑ μ : Fin 4, ∑ ν : Fin 4,
      hsNormSq (ymCurvature ((ymConnEquiv g K).symm c).val.1 μ ν x)) =
      ∫ x : EuclidSpacetime4, ymCurvatureEnergyDensity g K c x := by
    simp [ymCurvatureEnergyDensity]
  rw [hsum, heq] at henergy
  simpa [ymKineticShift] using henergy

/-- Normalized moment `⟨(1 + 2 S_K / f₀(K))^n⟩_{S_K}`. -/
noncomputable def ymActionShiftedMoment (g : CartanFamily) (K n : ℕ) : ℝ :=
  (spectralPathPartition (ymActionAt g K))⁻¹ *
    ∫ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
      (ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c)

/-- Pointwise bound `(1 + 2 S / f₀)^n exp(-S) ≤ C(f₀, n) exp(-(a/2) ‖c‖²)`,
    using `ymActionAt_ge_boltzmannCoercScale` only after the spatial estimate. -/
private theorem ymKineticShift_pow_le_halfGaussian
    (g : CartanFamily) (hg : isValidCompactSimple g) (K n : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    (ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c) ≤
      (max (1 : ℝ) (2 / scaleFreeKineticCoeff g K)) ^ n *
        (max (1 : ℝ) (2 * ((n : ℝ) + 1))) ^ n *
        Real.exp (-(ymBoltzmannCoercScale g K / 2) * ‖c‖ ^ 2) := by
  set κ : ℝ := scaleFreeKineticCoeff g K
  set β : ℝ := 2 / κ
  set S : ℝ := ymActionAt g K c
  set a : ℝ := ymBoltzmannCoercScale g K
  have hκ : 0 < κ := scaleFreeKineticCoeff_pos g hg K
  have hβ : 0 ≤ β := div_nonneg (by norm_num) hκ.le
  have hS : 0 ≤ S := ymActionAt_nonneg g hg K c
  have hlow : a * ‖c‖ ^ 2 ≤ S := ymActionAt_ge_boltzmannCoercScale g hg K c
  have hshift : ymKineticShift g K c = 1 + β * S := by
    unfold ymKineticShift
    dsimp only [κ, β, S]
    ring
  rw [hshift]
  have hlin : 1 + β * S ≤ max 1 β * (1 + S) := by
    have hmax1 : (1 : ℝ) ≤ max 1 β := le_max_left _ _
    have hmaxβ : β ≤ max 1 β := le_max_right _ _
    nlinarith
  have hbase : 0 ≤ 1 + β * S := add_nonneg zero_le_one (mul_nonneg hβ hS)
  have hpow : (1 + β * S) ^ n ≤ (max 1 β) ^ n * (1 + S) ^ n := by
    calc (1 + β * S) ^ n
        ≤ (max 1 β * (1 + S)) ^ n := pow_le_pow_left₀ hbase hlin n
      _ = (max 1 β) ^ n * (1 + S) ^ n := mul_pow _ _ _
  have hv : ‖(Real.sqrt S : ℝ)‖ ^ 2 = S := by
    rw [Real.norm_eq_abs, sq_abs, Real.sq_sqrt hS]
  have hpoly := ymGaussianPolyExp_le (V := ℝ) n one_pos (Real.sqrt S)
  rw [hv] at hpoly
  have hpoly' : (1 + S) ^ n * Real.exp (-S) ≤
      (max (1 : ℝ) (2 * ((n : ℝ) + 1))) ^ n * Real.exp (-(S / 2)) := by
    have hL : (1 + S) ^ n * Real.exp (-(1 : ℝ) * S) =
        (1 + S) ^ n * Real.exp (-S) := by
      congr 2
      ring
    have hRcoeff : max (1 : ℝ) (2 * ((n : ℝ) + 1) / 1) =
        max (1 : ℝ) (2 * ((n : ℝ) + 1)) := by
      congr 1
      ring
    have hRexp : Real.exp (-((1 : ℝ) / 2) * S) = Real.exp (-(S / 2)) := by
      congr 1
      ring
    rw [← hL, ← hRcoeff, ← hRexp]
    exact hpoly
  have hexp_half : Real.exp (-(S / 2)) ≤
      Real.exp (-(a / 2) * ‖c‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : (a / 2) * ‖c‖ ^ 2 ≤ S / 2 := by nlinarith [hlow]
    linarith
  calc (1 + β * S) ^ n * Real.exp (-S)
      ≤ ((max 1 β) ^ n * (1 + S) ^ n) * Real.exp (-S) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (max 1 β) ^ n * ((1 + S) ^ n * Real.exp (-S)) := by ring
    _ ≤ (max 1 β) ^ n *
          ((max (1 : ℝ) (2 * ((n : ℝ) + 1))) ^ n * Real.exp (-(S / 2))) :=
        mul_le_mul_of_nonneg_left hpoly'
          (pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) β)) n)
    _ ≤ (max 1 β) ^ n *
          ((max (1 : ℝ) (2 * ((n : ℝ) + 1))) ^ n *
            Real.exp (-(a / 2) * ‖c‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_half
            (pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ)
              (2 * ((n : ℝ) + 1)))) n))
          (pow_nonneg (le_trans zero_le_one (le_max_left (1 : ℝ) β)) n)
    _ = (max 1 β) ^ n * (max (1 : ℝ) (2 * ((n : ℝ) + 1))) ^ n *
          Real.exp (-(a / 2) * ‖c‖ ^ 2) := by ring

theorem ymKineticShift_pow_integrable
    (g : CartanFamily) (hg : isValidCompactSimple g) (K n : ℕ) :
    Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      (ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c)) := by
  have ha := ymBoltzmannCoercScale_pos g hg K
  set C : ℝ :=
    (max (1 : ℝ) (2 / scaleFreeKineticCoeff g K)) ^ n *
      (max (1 : ℝ) (2 * ((n : ℝ) + 1))) ^ n
  have hdom : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      C * Real.exp (-(ymBoltzmannCoercScale g K / 2) * ‖c‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm_space (half_pos ha)).const_mul C
  have hcont : Continuous (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      (ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c)) := by
    unfold ymKineticShift
    exact ((continuous_const.add
      ((continuous_const.mul (ymActionAt_continuous g K)).div_const
        (scaleFreeKineticCoeff g K))).pow n).mul
      (Real.continuous_exp.comp (ymActionAt_continuous g K).neg)
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun c => ?_)
  have hS : 0 ≤ ymActionAt g K c := ymActionAt_nonneg g hg K c
  have hκ : 0 < scaleFreeKineticCoeff g K := scaleFreeKineticCoeff_pos g hg K
  have hshift : 0 ≤ ymKineticShift g K c := by
    unfold ymKineticShift
    exact add_nonneg zero_le_one
      (div_nonneg (mul_nonneg (by norm_num) hS) hκ.le)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hshift n) (Real.exp_pos _).le)]
  simpa [C, mul_assoc] using ymKineticShift_pow_le_halfGaussian g hg K n c

/-- The shifted moment is at most the half-rate Gaussian volume on `ℝ^{ymDimConn}`.
    `ymDimConn g K` remains as the exponent of `(2π / ymBoltzmannCoercScale g K)`.
    `ymShellDegree` does not multiply this majorant; it sits inside
    `ymCurvatureCoercConst` in `ymBoltzmannCoercScale`. -/
theorem ymActionShiftedMoment_le_dimGaussian
    (g : CartanFamily) (hg : isValidCompactSimple g) (K n : ℕ) :
    ymActionShiftedMoment g K n ≤
      (max (1 : ℝ) (2 / scaleFreeKineticCoeff g K)) ^ n *
        (max (1 : ℝ) (2 * ((n : ℝ) + 1))) ^ n *
        (spectralPathPartition (ymActionAt g K))⁻¹ *
        (2 * Real.pi / ymBoltzmannCoercScale g K) ^
          ((ymDimConn g K : ℝ) / 2) := by
  have hZ : 0 < spectralPathPartition (ymActionAt g K) := ymSpectralPartition_pos g hg K
  have ha := ymBoltzmannCoercScale_pos g hg K
  set C : ℝ :=
    (max (1 : ℝ) (2 / scaleFreeKineticCoeff g K)) ^ n *
      (max (1 : ℝ) (2 * ((n : ℝ) + 1))) ^ n
  have hintL := ymKineticShift_pow_integrable g hg K n
  have hintR : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      C * Real.exp (-(ymBoltzmannCoercScale g K / 2) * ‖c‖ ^ 2)) :=
    (integrable_rexp_neg_mul_sq_norm_space (half_pos ha)).const_mul C
  have hle := integral_mono hintL hintR fun c => by
    simpa [C, mul_assoc] using ymKineticShift_pow_le_halfGaussian g hg K n c
  rw [integral_const_mul] at hle
  have hgauss : ∫ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
      Real.exp (-(ymBoltzmannCoercScale g K / 2) * ‖c‖ ^ 2) =
      (2 * Real.pi / ymBoltzmannCoercScale g K) ^ ((ymDimConn g K : ℝ) / 2) := by
    have hraw := GaussianFourier.integral_rexp_neg_mul_sq_norm
      (V := EuclideanSpace ℝ (Fin (ymDimConn g K))) (half_pos ha)
    have hpi : ∫ c : EuclideanSpace ℝ (Fin (ymDimConn g K)),
        Real.exp (-(ymBoltzmannCoercScale g K / 2) * ‖c‖ ^ 2) =
        (Real.pi / (ymBoltzmannCoercScale g K / 2)) ^
          ((ymDimConn g K : ℝ) / 2) := by
      simpa [finrank_euclideanSpace_fin] using hraw
    have hrewrite : Real.pi / (ymBoltzmannCoercScale g K / 2) =
        2 * Real.pi / ymBoltzmannCoercScale g K := by field_simp
    rw [hpi, hrewrite]
  unfold ymActionShiftedMoment
  calc (spectralPathPartition (ymActionAt g K))⁻¹ *
        ∫ c, (ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c)
      ≤ (spectralPathPartition (ymActionAt g K))⁻¹ *
          (C * ∫ c, Real.exp (-(ymBoltzmannCoercScale g K / 2) * ‖c‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hZ.le)
    _ = C * (spectralPathPartition (ymActionAt g K))⁻¹ *
          (2 * Real.pi / ymBoltzmannCoercScale g K) ^ ((ymDimConn g K : ℝ) / 2) := by
        rw [hgauss]
        ring

theorem ymActionShiftedMoment_one_ge_one
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ) :
    1 ≤ ymActionShiftedMoment g K 1 := by
  have hZ : 0 < spectralPathPartition (ymActionAt g K) := ymSpectralPartition_pos g hg K
  have hint0 : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      Real.exp (-ymActionAt g K c)) :=
    (ymActionWeight_integrable_and_partition_pos g hg K).1
  have hint1 := ymKineticShift_pow_integrable g hg K 1
  have hpt : ∀ c, Real.exp (-ymActionAt g K c) ≤
      (ymKineticShift g K c) ^ 1 * Real.exp (-ymActionAt g K c) := by
    intro c
    have h1 : (1 : ℝ) ≤ ymKineticShift g K c := by
      unfold ymKineticShift
      have hS : 0 ≤ ymActionAt g K c := ymActionAt_nonneg g hg K c
      have hκ : 0 < scaleFreeKineticCoeff g K := scaleFreeKineticCoeff_pos g hg K
      have hfrac : 0 ≤ 2 * ymActionAt g K c / scaleFreeKineticCoeff g K :=
        div_nonneg (mul_nonneg (by norm_num) hS) hκ.le
      linarith
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by simpa [pow_one] using h1)
  have hle := integral_mono hint0 hint1 hpt
  unfold ymActionShiftedMoment
  have hcancel : (spectralPathPartition (ymActionAt g K))⁻¹ *
      ∫ c, Real.exp (-ymActionAt g K c) = 1 := by
    rw [show spectralPathPartition (ymActionAt g K) =
      ∫ c, Real.exp (-ymActionAt g K c) from rfl]
    exact inv_mul_cancel₀ (ne_of_gt hZ)
  calc (1 : ℝ)
      = (spectralPathPartition (ymActionAt g K))⁻¹ *
          ∫ c, Real.exp (-ymActionAt g K c) := hcancel.symm
    _ ≤ (spectralPathPartition (ymActionAt g K))⁻¹ *
          ∫ c, (ymKineticShift g K c) ^ 1 * Real.exp (-ymActionAt g K c) :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hZ.le)

theorem ymSmearTadpole_le_temperate_shift
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ)) :
    ‖ymSmearTadpole g K f‖ ≤
      euclidSchwartzTemperateFactor f * ymActionShiftedMoment g K 1 := by
  have hZ : 0 < spectralPathPartition (ymActionAt g K) := ymSpectralPartition_pos g hg K
  set T : ℝ := euclidSchwartzTemperateFactor f
  have hint : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      T * (ymKineticShift g K c * Real.exp (-ymActionAt g K c))) := by
    simpa [pow_one] using
      (ymKineticShift_pow_integrable g hg K 1).const_mul T
  unfold ymSmearTadpole spectralPathExpectation
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg hZ.le]
  have hInt : ‖∫ c, ymRawSmearCurvature g K f c *
      (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
      T * ∫ c, ymKineticShift g K c * Real.exp (-ymActionAt g K c) := by
    have hpt : ∀ c, ‖ymRawSmearCurvature g K f c *
        (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
        T * (ymKineticShift g K c * Real.exp (-ymActionAt g K c)) := by
      intro c
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖ymRawSmearCurvature g K f c‖ * Real.exp (-ymActionAt g K c)
          ≤ (T * ymKineticShift g K c) * Real.exp (-ymActionAt g K c) :=
            mul_le_mul_of_nonneg_right
              (ymRawSmearCurvature_le_temperate_shift g hg K f c) (Real.exp_pos _).le
        _ = T * (ymKineticShift g K c * Real.exp (-ymActionAt g K c)) := by ring
    have hle := norm_integral_le_of_norm_le hint (ae_of_all _ hpt)
    rwa [integral_const_mul] at hle
  have hmom : ymActionShiftedMoment g K 1 =
      (spectralPathPartition (ymActionAt g K))⁻¹ *
        ∫ c, ymKineticShift g K c * Real.exp (-ymActionAt g K c) := by
    unfold ymActionShiftedMoment
    simp [pow_one]
  calc (spectralPathPartition (ymActionAt g K))⁻¹ *
        ‖∫ c, ymRawSmearCurvature g K f c * (Real.exp (-ymActionAt g K c) : ℂ)‖
      ≤ (spectralPathPartition (ymActionAt g K))⁻¹ *
          (T * ∫ c, ymKineticShift g K c * Real.exp (-ymActionAt g K c)) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hZ.le)
    _ = euclidSchwartzTemperateFactor f * ymActionShiftedMoment g K 1 := by
        rw [hmom]
        dsimp only [T]
        ring

theorem ymSmearCurvature_le_temperate_shift
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (f : 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymSmearCurvature g K f c‖ ≤
      euclidSchwartzTemperateFactor f *
        (ymKineticShift g K c + ymActionShiftedMoment g K 1) := by
  have hraw := ymRawSmearCurvature_le_temperate_shift g hg K f c
  have htad := ymSmearTadpole_le_temperate_shift g hg K f
  unfold ymSmearCurvature
  calc ‖ymRawSmearCurvature g K f c - ymSmearTadpole g K f‖
      ≤ ‖ymRawSmearCurvature g K f c‖ + ‖ymSmearTadpole g K f‖ := norm_sub_le _ _
    _ ≤ euclidSchwartzTemperateFactor f * ymKineticShift g K c +
          euclidSchwartzTemperateFactor f * ymActionShiftedMoment g K 1 :=
        add_le_add hraw htad
    _ = euclidSchwartzTemperateFactor f *
          (ymKineticShift g K c + ymActionShiftedMoment g K 1) := by ring

private theorem ymKineticShift_add_moment_le
    (g : CartanFamily) (hg : isValidCompactSimple g) (K : ℕ)
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ymKineticShift g K c + ymActionShiftedMoment g K 1 ≤
      2 * ymActionShiftedMoment g K 1 * ymKineticShift g K c := by
  set α : ℝ := ymKineticShift g K c
  set M : ℝ := ymActionShiftedMoment g K 1
  have hM : 1 ≤ M := ymActionShiftedMoment_one_ge_one g hg K
  have hα : 1 ≤ α := by
    unfold α ymKineticShift
    have hS : 0 ≤ ymActionAt g K c := ymActionAt_nonneg g hg K c
    have hκ : 0 < scaleFreeKineticCoeff g K := scaleFreeKineticCoeff_pos g hg K
    have hfrac : 0 ≤ 2 * ymActionAt g K c / scaleFreeKineticCoeff g K :=
      div_nonneg (mul_nonneg (by norm_num) hS) hκ.le
    linarith
  nlinarith

theorem ymSchwartzObsAt_le_temperate_shift
    (g : CartanFamily) (hg : isValidCompactSimple g) (K n : ℕ)
    (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (c : EuclideanSpace ℝ (Fin (ymDimConn g K))) :
    ‖ymSchwartzObsAt g K n f c‖ ≤
      (∏ i : Fin n, euclidSchwartzTemperateFactor (f i)) *
        (ymKineticShift g K c + ymActionShiftedMoment g K 1) ^ n := by
  unfold ymSchwartzObsAt
  rw [norm_prod]
  set α : ℝ := ymKineticShift g K c + ymActionShiftedMoment g K 1
  have hprod : (∏ i : Fin n, ‖ymSmearCurvature g K (f i) c‖) ≤
      ∏ i : Fin n, (euclidSchwartzTemperateFactor (f i) * α) := by
    gcongr with i _
    simpa [α] using ymSmearCurvature_le_temperate_shift g hg K (f i) c
  refine le_trans hprod (le_of_eq ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Shellwise Schwinger bound by the shifted action moment. The prefactor still depends on `K`
    through `ymActionShiftedMoment g K 1` and `ymActionShiftedMoment g K n`. -/
theorem ymSpectralSchwinger_le_actionShiftedMoment
    (g : CartanFamily) (hg : isValidCompactSimple g) (K n : ℕ)
    (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ‖ymSpectralSchwinger g K n f‖ ≤
      (2 * ymActionShiftedMoment g K 1) ^ n *
        ymActionShiftedMoment g K n *
        ∏ i : Fin n, euclidSchwartzTemperateFactor (f i) := by
  set semiProd : ℝ := ∏ i : Fin n, euclidSchwartzTemperateFactor (f i)
  set M : ℝ := ymActionShiftedMoment g K 1
  have hZ : 0 < spectralPathPartition (ymActionAt g K) := ymSpectralPartition_pos g hg K
  have hsemi : 0 ≤ semiProd :=
    Finset.prod_nonneg fun i _ => euclidSchwartzTemperateFactor_nonneg (f i)
  have hpoint : ∀ c, ‖ymSchwartzObsAt g K n f c‖ ≤
      semiProd * (ymKineticShift g K c + M) ^ n := by
    intro c
    simpa [semiProd, M] using ymSchwartzObsAt_le_temperate_shift g hg K n f c
  have hcompare : ∀ c, (ymKineticShift g K c + M) ^ n ≤
      (2 * M) ^ n * (ymKineticShift g K c) ^ n := by
    intro c
    have hle := ymKineticShift_add_moment_le g hg K c
    have hnn : 0 ≤ ymKineticShift g K c + M := by
      have hα : 0 ≤ ymKineticShift g K c := by
        have h1 : 1 ≤ ymKineticShift g K c := by
          unfold ymKineticShift
          have hS : 0 ≤ ymActionAt g K c := ymActionAt_nonneg g hg K c
          have hκ : 0 < scaleFreeKineticCoeff g K := scaleFreeKineticCoeff_pos g hg K
          have hfrac : 0 ≤ 2 * ymActionAt g K c / scaleFreeKineticCoeff g K :=
            div_nonneg (mul_nonneg (by norm_num) hS) hκ.le
          linarith
        linarith
      have hM0 : 0 ≤ M := by
        have h1 : 1 ≤ M := ymActionShiftedMoment_one_ge_one g hg K
        linarith
      linarith
    calc (ymKineticShift g K c + M) ^ n
        ≤ (2 * M * ymKineticShift g K c) ^ n := pow_le_pow_left₀ hnn hle n
      _ = (2 * M) ^ n * (ymKineticShift g K c) ^ n := mul_pow _ _ _
  have hint_poly : Integrable (fun c : EuclideanSpace ℝ (Fin (ymDimConn g K)) =>
      semiProd * (2 * M) ^ n *
        ((ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c))) :=
    (ymKineticShift_pow_integrable g hg K n).const_mul (semiProd * (2 * M) ^ n)
  unfold ymSpectralSchwinger spectralPathExpectation
  rw [norm_mul, norm_inv, Complex.norm_of_nonneg hZ.le]
  have hInt : ‖∫ c, ymSchwartzObsAt g K n f c *
      (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
      semiProd * (2 * M) ^ n *
        ∫ c, (ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c) := by
    have hpt : ∀ c, ‖ymSchwartzObsAt g K n f c *
        (Real.exp (-ymActionAt g K c) : ℂ)‖ ≤
        semiProd * (2 * M) ^ n *
          ((ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c)) := by
      intro c
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖ymSchwartzObsAt g K n f c‖ * Real.exp (-ymActionAt g K c)
          ≤ (semiProd * (ymKineticShift g K c + M) ^ n) *
              Real.exp (-ymActionAt g K c) :=
            mul_le_mul_of_nonneg_right (hpoint c) (Real.exp_pos _).le
        _ ≤ (semiProd * ((2 * M) ^ n * (ymKineticShift g K c) ^ n)) *
              Real.exp (-ymActionAt g K c) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hcompare c) hsemi) (Real.exp_pos _).le
        _ = semiProd * (2 * M) ^ n *
              ((ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c)) := by ring
    have hle := norm_integral_le_of_norm_le hint_poly (ae_of_all _ hpt)
    rwa [integral_const_mul] at hle
  calc (spectralPathPartition (ymActionAt g K))⁻¹ *
        ‖∫ c, ymSchwartzObsAt g K n f c * (Real.exp (-ymActionAt g K c) : ℂ)‖
      ≤ (spectralPathPartition (ymActionAt g K))⁻¹ *
          (semiProd * (2 * M) ^ n *
            ∫ c, (ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c)) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hZ.le)
    _ = (2 * ymActionShiftedMoment g K 1) ^ n *
          ymActionShiftedMoment g K n * semiProd := by
        have hmom : ymActionShiftedMoment g K n =
            (spectralPathPartition (ymActionAt g K))⁻¹ *
              ∫ c, (ymKineticShift g K c) ^ n * Real.exp (-ymActionAt g K c) := rfl
        rw [hmom]
        dsimp only [M, semiProd]
        ring

/-- Analytic residual on flat `ℝ⁴`.
    Finite shells, the `n ≤ 1` Cauchy sequences, and the `n ≤ 1` translation
    defects are terms. A term of this structure is not constructed. -/
structure YMFlatAnalyticResidual (g : CartanFamily) (hg : isValidCompactSimple g) where
  cauchy_tail : ∀ (m : ℕ) (f : Fin (m + 2) → 𝓢(EuclidSpacetime4, ℂ)),
    ymShellCauchyTail g hg m f
  translation_ge_two : ∀ (m : ℕ) (a : EuclidSpacetime4)
      (f : Fin (m + 2) → 𝓢(EuclidSpacetime4, ℂ)),
    Filter.Tendsto
      (fun K : ℕ =>
        ymSpectralSchwinger g K (m + 2)
          (fun i => euclidSchwartzCLM (.refl ℝ EuclidSpacetime4) a (f i)) -
        ymSpectralSchwinger g K (m + 2) f)
      Filter.atTop (nhds 0)
  rp_defect : ∀ (X : ℂ × PosTimeSchwartz4),
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ K : ℕ, -ε K ≤ (schwingerOSPairing (ymSpectralSchwinger g K) X X).re
  gap : ℝ
  gap_pos : 0 < gap
  time_decay : ∀ (t : ℝ) (ht : 0 < t) (X : ℂ × PosTimeSchwartz4),
    schwingerOSPairing (ymContinuumSchwingerN g) ((1 : ℂ), 0) X = 0 →
      (schwingerOSPairing (ymContinuumSchwingerN g) X
        (X.1, posTimeShiftLM t (le_of_lt ht) X.2)).re ≤
        Real.exp (-t * gap) * (schwingerOSPairing (ymContinuumSchwingerN g) X X).re
  exc_variance :
    0 < (connSchwinger2 (ymContinuumSchwingerN g)
      (thetaConjSchwartz ymExcTest.1) ymExcTest.1).re
  exc_bdd : BddAbove (ymExcQuotSet g)
  ursell_nonzero : ∃ f₁ f₂ f₃ f₄ : 𝓢(EuclidSpacetime4, ℂ),
    ursellCumulant4 (ymContinuumSchwingerN g) f₁ f₂ f₃ f₄ ≠ 0

theorem ymSpectralSchwinger_cauchySeq
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg) :
    ∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
      CauchySeq (fun K : ℕ => ymSpectralSchwinger g K n f)
  | 0, f => (ymSpectralSchwinger_cauchySeq_atMostOne g hg).1 f
  | 1, f => (ymSpectralSchwinger_cauchySeq_atMostOne g hg).2 f
  | m + 2, f =>
    ymSpectralSchwinger_cauchySeq_ge_two_of_tail g hg m f (R.cauchy_tail m f)

/-- Translation defect. `n = 0` and `n = 1` are constant. `n ≥ 2` is `R.translation_ge_two`. -/
theorem ymSpectralSchwinger_translation_defect_tendsto_zero
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg) :
    ∀ (n : ℕ) (a : EuclidSpacetime4) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
      Filter.Tendsto
        (fun K : ℕ =>
          ymSpectralSchwinger g K n
            (fun i => euclidSchwartzCLM (.refl ℝ EuclidSpacetime4) a (f i)) -
          ymSpectralSchwinger g K n f)
        Filter.atTop (nhds 0)
  | 0, _, f => by
    simp_rw [ymSpectralSchwinger_fin0_eq_one g hg _ _, sub_self]
    exact tendsto_const_nhds
  | 1, _, f => by
    simp_rw [ymSpectralSchwinger_fin1_eq_zero g hg _ _, sub_self]
    exact tendsto_const_nhds
  | m + 2, a, f => R.translation_ge_two m a f

-- =====================================================================
-- 11. Continuum transfers. Each one reads `YMFlatAnalyticResidual`.
-- =====================================================================

/-- Convergence of `ymSpectralSchwinger` to `ymContinuumSchwingerN` (`0 sorry` from Cauchy). -/
theorem ymSpectralSchwinger_tendsto
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    Filter.Tendsto (fun K : ℕ => ymSpectralSchwinger g K n f)
      Filter.atTop (nhds (ymContinuumSchwingerN g n f)) := by
  obtain ⟨z, hz⟩ := CompleteSpace.complete (ymSpectralSchwinger_cauchySeq g hg R n f)
  have hz' : Filter.Tendsto (fun K : ℕ => ymSpectralSchwinger g K n f)
      Filter.atTop (nhds z) := hz
  unfold ymContinuumSchwingerN
  rwa [hz'.limUnder_eq]

/-- **Continuum OS0a**: `ymContinuumSchwingerN g 0 ![] = 1` (`0 sorry`). -/
theorem ymContinuum_os0_unit
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg) :
    ymContinuumSchwingerN g 0 ![] = 1 := by
  have ht := ymSpectralSchwinger_tendsto g hg R 0 ![]
  have hc : Filter.Tendsto (fun K : ℕ => ymSpectralSchwinger g K 0 ![])
      Filter.atTop (nhds 1) := by
    simp_rw [ymSpectralSchwinger_os0_unit g hg]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ht hc

/-- **Continuum OS0b (Additivity)** (`0 sorry`). -/
theorem ymContinuum_os0_add_slot
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg)
    (n : ℕ) (i : Fin n) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (g₁ g₂ : 𝓢(EuclidSpacetime4, ℂ)) :
    ymContinuumSchwingerN g n (Function.update f i (g₁ + g₂)) =
      ymContinuumSchwingerN g n (Function.update f i g₁) +
        ymContinuumSchwingerN g n (Function.update f i g₂) := by
  have ht := ymSpectralSchwinger_tendsto g hg R n (Function.update f i (g₁ + g₂))
  have hsum := (ymSpectralSchwinger_tendsto g hg R n (Function.update f i g₁)).add
    (ymSpectralSchwinger_tendsto g hg R n (Function.update f i g₂))
  simp_rw [← ymSpectralSchwinger_os0_add_slot g hg _ n i f g₁ g₂] at hsum
  exact tendsto_nhds_unique ht hsum

/-- **Continuum OS0b (Scalar Multiplication)** (`0 sorry`). -/
theorem ymContinuum_os0_smul_slot
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg)
    (n : ℕ) (i : Fin n) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (a : ℂ) (g₁ : 𝓢(EuclidSpacetime4, ℂ)) :
    ymContinuumSchwingerN g n (Function.update f i (a • g₁)) =
      a * ymContinuumSchwingerN g n (Function.update f i g₁) := by
  have ht := ymSpectralSchwinger_tendsto g hg R n (Function.update f i (a • g₁))
  have hsmul := (ymSpectralSchwinger_tendsto g hg R n (Function.update f i g₁)).const_mul a
  simp_rw [← ymSpectralSchwinger_os0_smul_slot g _ n i f a g₁] at hsmul
  exact tendsto_nhds_unique ht hsmul

/-- **Continuum OS0c (Hermiticity)** (`0 sorry`). -/
theorem ymContinuum_os0_hermitian
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg)
    (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    (starRingEnd ℂ) (ymContinuumSchwingerN g n f) =
      ymContinuumSchwingerN g n (fun i => conjSchwartzCLM (f i)) := by
  have ht1 : Filter.Tendsto (fun K : ℕ => (starRingEnd ℂ) (ymSpectralSchwinger g K n f))
      Filter.atTop (nhds ((starRingEnd ℂ) (ymContinuumSchwingerN g n f))) :=
    (Complex.continuous_conj.tendsto _).comp (ymSpectralSchwinger_tendsto g hg R n f)
  have ht2 := ymSpectralSchwinger_tendsto g hg R n (fun i => conjSchwartzCLM (f i))
  simp_rw [ymSpectralSchwinger_os0_hermitian g _ n f] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- **Continuum `O(4)` Rotational Invariance** derived from finite-`K` `O(4)` invariance (`0 sorry`). -/
theorem ymContinuum_o4_rot_invariant
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (res : YMFlatAnalyticResidual g hg)
    (n : ℕ) (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ymContinuumSchwingerN g n (fun i => euclidSchwartzCLM R 0 (f i)) =
      ymContinuumSchwingerN g n f := by
  have ht1 := ymSpectralSchwinger_tendsto g hg res n (fun i => euclidSchwartzCLM R 0 (f i))
  simp_rw [ymSpectralSchwinger_o4_invariant g _ R n f] at ht1
  exact tendsto_nhds_unique ht1 (ymSpectralSchwinger_tendsto g hg res n f)

/-- **Continuum OS1 (Full `E(4) = ℝ⁴ ⋉ O(4)` Invariance)** (`0 sorry` from `O(4)` + translation defect). -/
theorem ymContinuum_os1_euclid_invariant
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (res : YMFlatAnalyticResidual g hg)
    (n : ℕ) (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (a : EuclidSpacetime4) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ymContinuumSchwingerN g n (fun i => euclidSchwartzCLM R a (f i)) =
      ymContinuumSchwingerN g n f := by
  have hdecomp : (fun i : Fin n => euclidSchwartzCLM R a (f i)) =
      fun i => euclidSchwartzCLM (.refl ℝ EuclidSpacetime4) a
        (euclidSchwartzCLM R 0 (f i)) := by
    ext i x
    simp only [euclidSchwartzCLM_apply, sub_zero]
    rfl
  rw [hdecomp]
  set fR : Fin n → 𝓢(EuclidSpacetime4, ℂ) := fun i => euclidSchwartzCLM R 0 (f i)
  have htrans : ymContinuumSchwingerN g n
      (fun i => euclidSchwartzCLM (.refl ℝ EuclidSpacetime4) a (fR i)) =
      ymContinuumSchwingerN g n fR := by
    have ht1 := ymSpectralSchwinger_tendsto g hg res n
      (fun i => euclidSchwartzCLM (.refl ℝ EuclidSpacetime4) a (fR i))
    have ht2 := ymSpectralSchwinger_tendsto g hg res n fR
    have hdiff := ht1.sub ht2
    have hzero := tendsto_nhds_unique hdiff
      (ymSpectralSchwinger_translation_defect_tendsto_zero g hg res n a fR)
    exact sub_eq_zero.mp hzero
  rw [htrans]
  exact ymContinuum_o4_rot_invariant g hg res n R f

/-- **Continuum OS2 (Reflection Positivity)** (`0 sorry` from vanishing RP defect). -/
theorem ymContinuum_os2_reflection_pos
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg)
    (X : ℂ × PosTimeSchwartz4) :
    0 ≤ (schwingerOSPairing (ymContinuumSchwingerN g) X X).re := by
  obtain ⟨ε, hε0, hlow⟩ := R.rp_defect X
  have hp_tend : Filter.Tendsto
      (fun K : ℕ => (schwingerOSPairing (ymSpectralSchwinger g K) X X).re)
      Filter.atTop (nhds (schwingerOSPairing (ymContinuumSchwingerN g) X X).re) := by
    unfold schwingerOSPairing
    refine (Complex.continuous_re.tendsto _).comp ?_
    refine ((tendsto_const_nhds.add
        ((ymSpectralSchwinger_tendsto g hg R 1 ![X.2.1]).const_mul _)).add
        ((ymSpectralSchwinger_tendsto g hg R 1 ![thetaConjSchwartz X.2.1]).const_mul _)).add
      (ymSpectralSchwinger_tendsto g hg R 2 ![thetaConjSchwartz X.2.1, X.2.1])
  have hneg0 : Filter.Tendsto (fun K : ℕ => -ε K) Filter.atTop (nhds 0) := by
    simpa using hε0.neg
  exact le_of_tendsto_of_tendsto hneg0 hp_tend (Filter.Eventually.of_forall hlow)

/-- **Continuum OS3 (Permutation Symmetry)** (`0 sorry`). -/
theorem ymContinuum_os3_symmetric
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)) :
    ymContinuumSchwingerN g n (f ∘ σ) = ymContinuumSchwingerN g n f := by
  have ht1 := ymSpectralSchwinger_tendsto g hg R n (f ∘ σ)
  simp_rw [ymSpectralSchwinger_os3_symmetric g _ n σ f] at ht1
  exact tendsto_nhds_unique ht1 (ymSpectralSchwinger_tendsto g hg R n f)

/-- **Continuum Short-Time Excited Energy Bound** (`0 sorry` from `ymExcQuotSet_bddAbove`). -/
theorem ymContinuum_excTest_finite_rate
    (g : CartanFamily) (hg : isValidCompactSimple g)
    (R : YMFlatAnalyticResidual g hg)
    (t : ℝ) (ht : 0 < t) :
    let X_exc : ℂ × PosTimeSchwartz4 := (-ymContinuumSchwingerN g 1 ![ymExcTest.1], ymExcTest)
    (schwingerOSPairing (ymContinuumSchwingerN g) X_exc X_exc).re -
      (schwingerOSPairing (ymContinuumSchwingerN g) X_exc
        (X_exc.1, posTimeShiftLM t (le_of_lt ht) X_exc.2)).re ≤
    t * ymExcitedEnergyUpper g := by
  change (schwingerOSPairing (ymContinuumSchwingerN g) (ymExcState g) (ymExcState g)).re -
      (schwingerOSPairing (ymContinuumSchwingerN g) (ymExcState g)
        ((ymExcState g).1, posTimeShiftLM t (le_of_lt ht) (ymExcState g).2)).re ≤
    t * ymExcitedEnergyUpper g
  set num : ℝ :=
    (schwingerOSPairing (ymContinuumSchwingerN g) (ymExcState g) (ymExcState g)).re -
      (schwingerOSPairing (ymContinuumSchwingerN g) (ymExcState g)
        ((ymExcState g).1, posTimeShiftLM t (le_of_lt ht) (ymExcState g).2)).re
  have hmem : num / t ∈ ymExcQuotSet g := ⟨t, ht, rfl⟩
  have hle : num / t ≤ ymExcitedEnergyUpper g :=
    le_csSup R.exc_bdd hmem
  have hmul := (div_le_iff₀ ht).mp hle
  linarith

-- =====================================================================
-- 12. Minimality: the reconstructed mass gap is the rate on `ℝ⁴`
-- =====================================================================

/-- Schwinger record on `ℝ⁴` that the mass-gap reconstruction reads.
    No one-seminorm bound, no mollifier, no `15 / π⁴`, no `a_IR`. -/
structure R4ZeroMode (g : CartanFamily) where
  schwingerN : (n : ℕ) → (Fin n → 𝓢(EuclidSpacetime4, ℂ)) → ℂ
  os0_unit : schwingerN 0 ![] = 1
  os0_add_slot : ∀ (n : ℕ) (i : Fin n) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (g₁ g₂ : 𝓢(EuclidSpacetime4, ℂ)),
    schwingerN n (Function.update f i (g₁ + g₂)) =
      schwingerN n (Function.update f i g₁) + schwingerN n (Function.update f i g₂)
  os0_smul_slot : ∀ (n : ℕ) (i : Fin n) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ))
    (c : ℂ) (g₁ : 𝓢(EuclidSpacetime4, ℂ)),
    schwingerN n (Function.update f i (c • g₁)) = c * schwingerN n (Function.update f i g₁)
  os0_hermitian : ∀ (n : ℕ) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    (starRingEnd ℂ) (schwingerN n f) = schwingerN n (fun i => conjSchwartzCLM (f i))
  os1_euclid_invariant : ∀ (n : ℕ) (R : EuclidSpacetime4 ≃ₗᵢ[ℝ] EuclidSpacetime4)
    (a : EuclidSpacetime4) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    schwingerN n (fun i => euclidSchwartzCLM R a (f i)) = schwingerN n f
  os2_reflection_pos : ∀ X : ℂ × PosTimeSchwartz4,
    0 ≤ (schwingerOSPairing schwingerN X X).re
  os3_symmetric : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : Fin n → 𝓢(EuclidSpacetime4, ℂ)),
    schwingerN n (f ∘ σ) = schwingerN n f
  /-- Positive decay rate along Euclidean time on `ℝ⁴`. -/
  gap : ℝ
  gap_pos : 0 < gap
  os4_exp_clustering : ∀ (t : ℝ) (ht : 0 < t) (X : ℂ × PosTimeSchwartz4),
    schwingerOSPairing schwingerN ((1 : ℂ), 0) X = 0 →
      (schwingerOSPairing schwingerN X (X.1, posTimeShiftLM t (le_of_lt ht) X.2)).re ≤
        Real.exp (-t * gap) * (schwingerOSPairing schwingerN X X).re
  excTest : PosTimeSchwartz4
  excTest_pos_variance :
    0 < (connSchwinger2 schwingerN (thetaConjSchwartz excTest.1) excTest.1).re
  excitedEnergyUpper : ℝ
  excTest_finite_rate : ∀ (t : ℝ) (ht : 0 < t),
    let X_exc : ℂ × PosTimeSchwartz4 := (-schwingerN 1 ![excTest.1], excTest)
    (schwingerOSPairing schwingerN X_exc X_exc).re -
      (schwingerOSPairing schwingerN X_exc
        (X_exc.1, posTimeShiftLM t (le_of_lt ht) X_exc.2)).re ≤
    t * excitedEnergyUpper
  ursell4_nonzero : ∃ f₁ f₂ f₃ f₄ : 𝓢(EuclidSpacetime4, ℂ),
    ursellCumulant4 schwingerN f₁ f₂ f₃ f₄ ≠ 0

/-- The finite-shell transfers plus one analytic residual are an `R4ZeroMode`. -/
noncomputable def YMFlatAnalyticResidual.toR4ZeroMode
    {g : CartanFamily} {hg : isValidCompactSimple g}
    (R : YMFlatAnalyticResidual g hg) : R4ZeroMode g where
  schwingerN := ymContinuumSchwingerN g
  os0_unit := ymContinuum_os0_unit g hg R
  os0_add_slot := ymContinuum_os0_add_slot g hg R
  os0_smul_slot := ymContinuum_os0_smul_slot g hg R
  os0_hermitian := ymContinuum_os0_hermitian g hg R
  os1_euclid_invariant := ymContinuum_os1_euclid_invariant g hg R
  os2_reflection_pos := ymContinuum_os2_reflection_pos g hg R
  os3_symmetric := ymContinuum_os3_symmetric g hg R
  gap := R.gap
  gap_pos := R.gap_pos
  os4_exp_clustering := R.time_decay
  excTest := ymExcTest
  excTest_pos_variance := R.exc_variance
  excitedEnergyUpper := ymExcitedEnergyUpper g
  excTest_finite_rate := ymContinuum_excTest_finite_rate g hg R
  ursell4_nonzero := R.ursell_nonzero

/-- Every faithful package projects onto the `ℝ⁴` record. The projection drops
    `os0_tempered`, the mollifier, and `short_distance_group_pinned_af`. -/
def FaithfulJaffeWittenYMData.toR4ZeroMode {g : CartanFamily}
    (F : FaithfulJaffeWittenYMData g) : R4ZeroMode g where
  schwingerN := F.schwingerN
  os0_unit := F.os0_unit
  os0_add_slot := F.os0_add_slot
  os0_smul_slot := F.os0_smul_slot
  os0_hermitian := F.os0_hermitian
  os1_euclid_invariant := F.os1_euclid_invariant
  os2_reflection_pos := F.os2_reflection_pos
  os3_symmetric := F.os3_symmetric
  gap := F.gap
  gap_pos := lt_of_lt_of_le (mul_pos F.cGap_pos F.lambdaYM_pos) F.gap_lower_bound
  os4_exp_clustering := F.os4_exp_clustering
  excTest := F.excTest
  excTest_pos_variance := F.excTest_pos_variance
  excitedEnergyUpper := F.excitedEnergyUpper
  excTest_finite_rate := F.excTest_finite_rate
  ursell4_nonzero := F.ursell4_nonzero

theorem FaithfulJaffeWittenYMData.toR4ZeroMode_gap {g : CartanFamily}
    (F : FaithfulJaffeWittenYMData g) :
    F.toR4ZeroMode.gap = F.gap := rfl

/-- The reconstructed Wightman mass gap is the clustering rate stored in the package.
    It is not recomputed from `a_IR` or from a short-distance coefficient. -/
theorem reconstructWightman_massGap_eq (g : CartanFamily) (P : OSReflectionPackage) :
    (OSReconstruction.reconstructWightman g P).massGap = P.gap ∧
      0 < (OSReconstruction.reconstructWightman g P).massGap := by
  constructor
  · rfl
  · simpa [OSReconstruction.reconstructWightman] using P.gap_pos

theorem faithful_wightman_massGap_eq_r4_gap (g : CartanFamily)
    (F : FaithfulJaffeWittenYMData g) :
    (OSReconstruction.reconstructWightman g F.toOSReflectionPackage).massGap =
      F.toR4ZeroMode.gap := by
  rw [reconstructWightman_massGap_eq g F.toOSReflectionPackage |>.1,
    FaithfulJaffeWittenYMData.toR4ZeroMode_gap]
  unfold FaithfulJaffeWittenYMData.toOSReflectionPackage
  rfl

/-- Choosing `gap = scaleFreeMassGap g` is a specialization. Reconstruction does not force it. -/
theorem scaleFreeMassGap_specializes (g : CartanFamily) (_hg : isValidCompactSimple g)
    (P : OSReflectionPackage) (h : P.gap = scaleFreeMassGap g) :
    (OSReconstruction.reconstructWightman g P).massGap = scaleFreeMassGap g := by
  rw [(reconstructWightman_massGap_eq g P).1, h]

/-- Two packages with the same clustering rate reconstruct the same mass gap,
    whatever their short-distance data are. -/
theorem massGap_independent_of_excited_data (g : CartanFamily)
    (F G : FaithfulJaffeWittenYMData g) (h : F.gap = G.gap) :
    (OSReconstruction.reconstructWightman g F.toOSReflectionPackage).massGap =
      (OSReconstruction.reconstructWightman g G.toOSReflectionPackage).massGap := by
  rw [(reconstructWightman_massGap_eq g F.toOSReflectionPackage).1,
    (reconstructWightman_massGap_eq g G.toOSReflectionPackage).1]
  unfold FaithfulJaffeWittenYMData.toOSReflectionPackage
  exact h

/-- The continuum facts gathered so far, in one package.
    `limit` holds the scale-free truncation, which is a term, together with the
    uninhabited continuum Schwinger datum: `FaithfulJaffeWittenYMData` pinned to
    `λ = 1` and `scaleFreeMassGap`, and convergence of that truncation's path integrals.
    `flat` holds the curvature-shell facts that are still open: the `n ≥ 2` Cauchy
    tail, the `n ≥ 2` translation defect, the reflection-positivity defect, a
    positive decay rate, positive variance of `ymExcTest`, a bounded excited-energy
    quotient, and a nonzero Ursell cumulant.
    Finite shells, finite-`K` OS0/OS3/`O(4)`, and the `n ≤ 1` Cauchy and translation
    statements are terms and are not fields here.
    `ScaleFreeContinuumSchwingerConvergence.toLimit` is the other spelling of `limit`. -/
structure ContinuumPackages (g : CartanFamily) (hg : isValidCompactSimple g) where
  limit : ScaleFreeContinuumSchwingerLimit g
  flat : YMFlatAnalyticResidual g hg

/-- What `ContinuumPackages.read` returns.
    `canonical` is the lattice-free spectral object.
    `pure4d` is the pure `n = 0` inhabitation on `ℝ⁴`.
    `zeroMode` is the Schwinger record the mass-gap reconstruction reads:
    OS0–OS3, Euclidean invariance, reflection positivity, a positive clustering
    rate, a finite excited-energy bound, and a nonzero four-point cumulant. -/
structure ContinuumReadout (g : CartanFamily) where
  canonical : CanonicalContinuumSpectralYM g
  pure4d : Pure4DZeroModeInhabitation g
  zeroMode : R4ZeroMode g

/-- Read the scale-free limit and the flat residual off one package. -/
noncomputable def ContinuumPackages.read
    {g : CartanFamily} {hg : isValidCompactSimple g}
    (P : ContinuumPackages g hg) : ContinuumReadout g where
  canonical := P.limit.toCanonical
  pure4d := scale_free_continuum_limit_inhabits_pure4d g P.limit
  zeroMode := P.flat.toR4ZeroMode

/-- The extended truncation spelling of the same limit. -/
noncomputable def ContinuumPackages.ofConvergence
    {g : CartanFamily} {hg : isValidCompactSimple g}
    (C : ScaleFreeContinuumSchwingerConvergence g)
    (flat : YMFlatAnalyticResidual g hg) : ContinuumPackages g hg where
  limit := C.toLimit
  flat := flat

end PhysicsTree.Gauge


