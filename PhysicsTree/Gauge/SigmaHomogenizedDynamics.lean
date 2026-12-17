import PhysicsTree.Gauge.SigmaHomogenization
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Coupled gauge-covariant homogenized σ-tower dynamics

A finite weighted ensemble of spatial sites `V` with positive weights `w`
(`∑ w = 1`), symmetric nonnegative couplings `J`, and unitary link matrices
`U x y ∈ U(d)` (`U y x = (U x y)ᴴ`) supports a coupled Hilbert space:
one shared vacuum amplitude plus `N + 1` radial shells of site-color amplitudes.

On each shell `k`, the local σ-tower energy `M_k` commutes with the discrete
gauge-covariant Laplacian `K_U`. Consequently:
1. `K_U` is self-adjoint and nonnegative, with exact covariant Dirichlet form
   `⟨ψ, K_U ψ⟩ = (1/2) ∑ J_{xy} ‖ψ_y - U_{xy} ψ_x‖²`.
2. `H_hom(U) = H_loc + K_U` is strictly gauge-covariant under local `U(d)`
   transformations (`covariantLaplacian_gauge_covariant`, `homHam_gauge_covariant`).
3. Its spectral semigroup `T_t(U) = exp(-t H_hom(U))` satisfies the exact
   pointwise upper comparison `Re ⟨(0, ψ), T_t(U) (0, ψ)⟩ ≤ ∑_k exp(-t M_k) ‖ψ_k‖²`
   against the uncoupled local tower response, uniformly in `(V, w, J, U, d, N)`.
4. `homOSPackage` and `homWightman` construct an `OSReflectionPackage` and
   `WightmanYangMillsMassGap` with strict gap `Δ_σ(g)` for any gauge ensemble.
5. Pure-gauge configurations have a zero mode of `K_U` (exact gap `Δ_σ(g)`),
   while a frustrated 4-site plaquette with holonomy `-1` strictly raises the
   kinetic floor above `0` (`frustrated_plaquette_kinetic_pos`).
6. Conversely, any `Homogenization` whose spectral measures come from a
   symmetric semigroup reconstructs a `WightmanYangMillsMassGap` (`Homogenization.toWightman`).

Scope: this models coupled gauge-covariant kinetic energy commuting with the
radial σ ladder on arbitrary finite weighted ensembles. It does not solve the
interacting nonlinear 4D Yang–Mills continuum limit or non-commuting shell mixing.
-/

namespace PhysicsTree.Gauge.SigmaTower

open PhysicsTree.Core PhysicsTree.Analytic MeasureTheory Filter

noncomputable section

/-- Finite weighted site ensemble with symmetric couplings and unitary gauge links. -/
structure GaugeEnsemble (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (d : ℕ) [NeZero d] where
  w : V → ℝ
  hw_pos : ∀ x, 0 < w x
  hw_sum : ∑ x, w x = 1
  J : V → V → ℝ
  hJ_nonneg : ∀ x y, 0 ≤ J x y
  hJ_symm : ∀ x y, J x y = J y x
  U : V → V → Matrix (Fin d) (Fin d) ℂ
  hU_unitary : ∀ x y, (U x y).conjTranspose * U x y = 1
  hU_rev : ∀ x y, U y x = (U x y).conjTranspose

section Ensemble

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ} [NeZero d]

/-- Single-shell Hilbert space `ℓ²(V × Fin d)` after isometric weight scaling `√(w x)`. -/
abbrev FiberSpace (V : Type) (d : ℕ) : Type :=
  EuclideanSpace ℂ (V × Fin d)

private theorem re_inner_self {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : H) : (inner ℂ x x).re = ‖x‖ ^ 2 :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm

private theorem complex_inner_eq (z w : ℂ) : inner ℂ z w = (starRingEnd ℂ) z * w :=
  RCLike.inner_apply' z w

/-- Unweighted site-color amplitude `ψ_x(a) = w(x)^{-1/2} ψ̃(x, a)`. -/
def siteAmp (E : GaugeEnsemble V d) (φ : FiberSpace V d) (x : V) (a : Fin d) : ℂ :=
  ((Real.sqrt (E.w x))⁻¹ : ℂ) * φ.ofLp (x, a)

/-- Covariant finite difference `(D_U φ)_{xy}(a) = ψ_y(a) - (U_{xy} ψ_x)(a)`. -/
def covDiff (E : GaugeEnsemble V d) (φ : FiberSpace V d) (x y : V) (a : Fin d) : ℂ :=
  siteAmp E φ y a - ∑ b : Fin d, E.U x y a b * siteAmp E φ x b

/-- Discrete gauge-covariant Laplacian on the weighted fiber space. -/
def covariantLaplacian (E : GaugeEnsemble V d) : FiberSpace V d →ₗ[ℂ] FiberSpace V d where
  toFun φ := WithLp.toLp 2 fun p : V × Fin d =>
    ∑ y : V, (E.J p.1 y : ℂ) *
      ((((E.w p.1)⁻¹ : ℝ) : ℂ) * φ.ofLp (p.1, p.2) -
        (((Real.sqrt (E.w p.1) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
          ∑ b : Fin d, E.U y p.1 p.2 b * φ.ofLp (y, b))
  map_add' φ ψ := by
    ext ⟨x, a⟩
    simp only [PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c φ := by
    ext ⟨x, a⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hsum : (∑ b : Fin d, E.U y x a b * (c * φ.ofLp (y, b))) =
        c * ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsum]
    ring

omit [NeZero d] in
private theorem unitary_inner_preserve (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : M.conjTranspose * M = 1) (u v : Fin d → ℂ) :
    ∑ a : Fin d, (starRingEnd ℂ) (∑ b : Fin d, M a b * u b) * (∑ c : Fin d, M a c * v c) =
      ∑ b : Fin d, (starRingEnd ℂ) (u b) * v b := by
  have hexp :
      (∑ a : Fin d, (starRingEnd ℂ) (∑ b : Fin d, M a b * u b) * (∑ c : Fin d, M a c * v c)) =
      ∑ b : Fin d, ∑ c : Fin d,
        (∑ a : Fin d, (starRingEnd ℂ) (M a b) * M a c) * ((starRingEnd ℂ) (u b) * v c) := by
    calc
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            ((starRingEnd ℂ) (M a b) * M a c) * ((starRingEnd ℂ) (u b) * v c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [map_mul]
          ring
      _ = ∑ b : Fin d, ∑ a : Fin d, ∑ c : Fin d,
            ((starRingEnd ℂ) (M a b) * M a c) * ((starRingEnd ℂ) (u b) * v c) := Finset.sum_comm
      _ = ∑ b : Fin d, ∑ c : Fin d, ∑ a : Fin d,
            ((starRingEnd ℂ) (M a b) * M a c) * ((starRingEnd ℂ) (u b) * v c) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
  rw [hexp]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcol (c : Fin d) :
      (∑ a : Fin d, (starRingEnd ℂ) (M a b) * M a c) = if b = c then 1 else 0 := by
    have hentry := congrFun (congrFun hM b) c
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hentry
  simp_rw [hcol]
  rw [Finset.sum_eq_single b]
  · simp
  · intro c _ hcb
    simp [Ne.symm hcb]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

private theorem inv_sqrt_mul_self (E : GaugeEnsemble V d) (x : V) :
    (((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) =
      (((E.w x)⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (E.hw_pos x).le]

private theorem inv_sqrt_mul_inv_sqrt (E : GaugeEnsemble V d) (x y : V) :
    (((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, mul_inv]

/-- Exact polarized Dirichlet-form identity for the gauge-covariant Laplacian. -/
theorem covariantLaplacian_polarized (E : GaugeEnsemble V d) (ψ φ : FiberSpace V d) :
    inner ℂ ψ (covariantLaplacian E φ) =
      (1 / 2 : ℂ) * ∑ x : V, ∑ y : V, (E.J x y : ℂ) *
        ∑ a : Fin d, (starRingEnd ℂ) (covDiff E ψ x y a) * covDiff E φ x y a := by
  have hsamp_eq (f : FiberSpace V d) (x : V) (a : Fin d) :
      siteAmp E f x a = (((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) * f.ofLp (x, a) := by
    unfold siteAmp
    rw [Complex.ofReal_inv]
  have hT1 :
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (siteAmp E ψ y a) * siteAmp E φ y a) =
      ∑ x : V, ∑ y : V, (E.J x y : ℂ) * (((E.w x)⁻¹ : ℝ) : ℂ) *
        ∑ a : Fin d, (starRingEnd ℂ) (ψ.ofLp (x, a)) * φ.ofLp (x, a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [E.hJ_symm y x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsamp_eq, hsamp_eq, map_mul, Complex.conj_ofReal]
    calc
      (E.J x y : ℂ) * ((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.ofLp (x, a)) *
          ((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) * φ.ofLp (x, a)))
          = (E.J x y : ℂ) * (((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ)) *
              ((starRingEnd ℂ) (ψ.ofLp (x, a)) * φ.ofLp (x, a))) := by ring
      _ = _ := by rw [inv_sqrt_mul_self E x]; ring
  have hT2 :
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (∑ b : Fin d, E.U x y a b * siteAmp E ψ x b) *
            (∑ c : Fin d, E.U x y a c * siteAmp E φ x c)) =
      ∑ x : V, ∑ y : V, (E.J x y : ℂ) * (((E.w x)⁻¹ : ℝ) : ℂ) *
        ∑ a : Fin d, (starRingEnd ℂ) (ψ.ofLp (x, a)) * φ.ofLp (x, a) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [unitary_inner_preserve (E.U x y) (E.hU_unitary x y), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsamp_eq, hsamp_eq, map_mul, Complex.conj_ofReal]
    calc
      (E.J x y : ℂ) * ((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.ofLp (x, a)) *
          ((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) * φ.ofLp (x, a)))
          = (E.J x y : ℂ) * (((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ)) *
              ((starRingEnd ℂ) (ψ.ofLp (x, a)) * φ.ofLp (x, a))) := by ring
      _ = _ := by rw [inv_sqrt_mul_self E x]; ring
  have hT3 :
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (siteAmp E ψ y a) *
            (∑ b : Fin d, E.U x y a b * siteAmp E φ x b)) =
      ∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (ψ.ofLp (x, a)) *
            (∑ b : Fin d, E.U y x a b * φ.ofLp (y, b)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [E.hJ_symm y x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsamp_eq ψ x a, map_mul, Complex.conj_ofReal]
    have hinner : (∑ b : Fin d, E.U y x a b * siteAmp E φ y b) =
        (((Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) * ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hsamp_eq φ y b]
      ring
    rw [hinner]
    calc
      (E.J x y : ℂ) * ((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.ofLp (x, a)) *
          ((((Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) * ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b)))
          = (E.J x y : ℂ) * (((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ)) *
              ((starRingEnd ℂ) (ψ.ofLp (x, a)) * ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b))) := by
        ring
      _ = _ := by rw [inv_sqrt_mul_inv_sqrt E x y]; ring
  have hT4 :
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (∑ b : Fin d, E.U x y a b * siteAmp E ψ x b) *
            siteAmp E φ y a) =
      ∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (ψ.ofLp (x, a)) *
            (∑ b : Fin d, E.U y x a b * φ.ofLp (y, b)) := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hadj :
        (∑ a : Fin d, (starRingEnd ℂ) (∑ b : Fin d, E.U x y a b * siteAmp E ψ x b) *
          siteAmp E φ y a) =
        ∑ b : Fin d, (starRingEnd ℂ) (siteAmp E ψ x b) *
          (∑ a : Fin d, E.U y x b a * siteAmp E φ y a) := by
      calc
        _ = ∑ a : Fin d, ∑ b : Fin d,
              (starRingEnd ℂ) (E.U x y a b) * (starRingEnd ℂ) (siteAmp E ψ x b) *
                siteAmp E φ y a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by rw [map_mul]
        _ = ∑ b : Fin d, ∑ a : Fin d,
              (starRingEnd ℂ) (E.U x y a b) * (starRingEnd ℂ) (siteAmp E ψ x b) *
                siteAmp E φ y a := Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hrev : E.U y x b a = (starRingEnd ℂ) (E.U x y a b) := by
            rw [E.hU_rev x y]
            rfl
          rw [hrev]
          ring
    rw [hadj, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsamp_eq ψ x a, map_mul, Complex.conj_ofReal]
    have hinner : (∑ b : Fin d, E.U y x a b * siteAmp E φ y b) =
        (((Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) * ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hsamp_eq φ y b]
      ring
    rw [hinner]
    calc
      (E.J x y : ℂ) * ((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.ofLp (x, a)) *
          ((((Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) * ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b)))
          = (E.J x y : ℂ) * (((((Real.sqrt (E.w x))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ)) *
              ((starRingEnd ℂ) (ψ.ofLp (x, a)) * ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b))) := by
        ring
      _ = _ := by rw [inv_sqrt_mul_inv_sqrt E x y]; ring
  have hRHS_expand :
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (covDiff E ψ x y a) * covDiff E φ x y a) =
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (siteAmp E ψ y a) * siteAmp E φ y a) +
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (∑ b : Fin d, E.U x y a b * siteAmp E ψ x b) *
            (∑ c : Fin d, E.U x y a c * siteAmp E φ x c)) -
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (siteAmp E ψ y a) *
            (∑ b : Fin d, E.U x y a b * siteAmp E φ x b)) -
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (∑ b : Fin d, E.U x y a b * siteAmp E ψ x b) *
            siteAmp E φ y a) := by
    simp only [covDiff, map_sub]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  have hLHS :
      inner ℂ ψ (covariantLaplacian E φ) =
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) * (((E.w x)⁻¹ : ℝ) : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (ψ.ofLp (x, a)) * φ.ofLp (x, a)) -
      (∑ x : V, ∑ y : V, (E.J x y : ℂ) *
          (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
          ∑ a : Fin d, (starRingEnd ℂ) (ψ.ofLp (x, a)) *
            (∑ b : Fin d, E.U y x a b * φ.ofLp (y, b))) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [covariantLaplacian, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      complex_inner_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hstep :
        (∑ a : Fin d, (starRingEnd ℂ) (ψ.ofLp (x, a)) *
          ∑ y : V, (E.J x y : ℂ) *
            ((((E.w x)⁻¹ : ℝ) : ℂ) * φ.ofLp (x, a) -
              (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
                ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b))) =
        ∑ y : V, ∑ a : Fin d,
          ((E.J x y : ℂ) * (((E.w x)⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (ψ.ofLp (x, a)) * φ.ofLp (x, a)) -
           (E.J x y : ℂ) * (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
             ((starRingEnd ℂ) (ψ.ofLp (x, a)) * ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b))) := by
      have hdist (a : Fin d) :
          (starRingEnd ℂ) (ψ.ofLp (x, a)) *
            ∑ y : V, (E.J x y : ℂ) *
              ((((E.w x)⁻¹ : ℝ) : ℂ) * φ.ofLp (x, a) -
                (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
                  ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b)) =
          ∑ y : V,
            ((E.J x y : ℂ) * (((E.w x)⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (ψ.ofLp (x, a)) * φ.ofLp (x, a)) -
             (E.J x y : ℂ) * (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
               ((starRingEnd ℂ) (ψ.ofLp (x, a)) * ∑ b : Fin d, E.U y x a b * φ.ofLp (y, b))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hdist]
      exact Finset.sum_comm
    rw [hstep]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hRHS_expand, hT1, hT2, hT3, hT4, hLHS]
  set S₁ := ∑ x : V, ∑ y : V, (E.J x y : ℂ) * (((E.w x)⁻¹ : ℝ) : ℂ) *
    ∑ a : Fin d, (starRingEnd ℂ) (ψ.ofLp (x, a)) * φ.ofLp (x, a)
  set S₂ := ∑ x : V, ∑ y : V, (E.J x y : ℂ) *
    (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
    ∑ a : Fin d, (starRingEnd ℂ) (ψ.ofLp (x, a)) *
      (∑ b : Fin d, E.U y x a b * φ.ofLp (y, b))
  ring

/-- Exact real covariant Dirichlet energy: `Re ⟨φ, K_U φ⟩ = (1/2) ∑ J_{xy} ‖D_U φ‖² ≥ 0`. -/
theorem covariantLaplacian_dirichlet (E : GaugeEnsemble V d) (φ : FiberSpace V d) :
    (inner ℂ φ (covariantLaplacian E φ)).re =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, E.J x y *
        ∑ a : Fin d, ‖covDiff E φ x y a‖ ^ 2 ∧
    0 ≤ (inner ℂ φ (covariantLaplacian E φ)).re := by
  have hreal :
      inner ℂ φ (covariantLaplacian E φ) =
        (((1 / 2 : ℝ) * ∑ x : V, ∑ y : V, E.J x y *
          ∑ a : Fin d, ‖covDiff E φ x y a‖ ^ 2 : ℝ) : ℂ) := by
    rw [covariantLaplacian_polarized, Complex.ofReal_mul]
    have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [hhalf]
    apply congrArg ((1 / 2 : ℂ) * ·)
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    apply congrArg ((E.J x y : ℂ) * ·)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have hre : (inner ℂ φ (covariantLaplacian E φ)).re =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, E.J x y *
        ∑ a : Fin d, ‖covDiff E φ x y a‖ ^ 2 := by
    rw [hreal, Complex.ofReal_re]
  refine ⟨hre, ?_⟩
  rw [hre]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_)
  exact mul_nonneg (E.hJ_nonneg x y) (Finset.sum_nonneg fun a _ => sq_nonneg _)

/-- `covariantLaplacian E` is self-adjoint (`IsSymmetric`) on `FiberSpace V d`. -/
theorem covariantLaplacian_isSymmetric (E : GaugeEnsemble V d) :
    (covariantLaplacian E).IsSymmetric := by
  intro φ ψ
  have h1 := covariantLaplacian_polarized E ψ φ
  have h2 := covariantLaplacian_polarized E φ ψ
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [← inner_conj_symm (covariantLaplacian E φ) ψ, h1, h2, map_mul, hhalf]
  apply congrArg ((1 / 2 : ℂ) * ·)
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_mul, Complex.conj_ofReal, map_sum]
  apply congrArg ((E.J x y : ℂ) * ·)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, starRingEnd_self_apply, mul_comm]

-- =====================================================================
-- Local `U(d)` gauge transformations and exact gauge covariance
-- =====================================================================

/-- Unitary gauge action on `FiberSpace V d`. -/
def gaugeAct (gLoc : V → Matrix (Fin d) (Fin d) ℂ) :
    FiberSpace V d →ₗ[ℂ] FiberSpace V d where
  toFun φ := WithLp.toLp 2 fun p : V × Fin d =>
    ∑ b : Fin d, gLoc p.1 p.2 b * φ.ofLp (p.1, b)
  map_add' φ ψ := by
    ext ⟨x, a⟩
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    ext ⟨x, a⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring

/-- Gauge-transformed ensemble `(U^g)_{xy} = g_y U_{xy} g_xᴴ`. -/
def gaugeTransformEnsemble (E : GaugeEnsemble V d)
    (gLoc : V → Matrix (Fin d) (Fin d) ℂ)
    (hgL : ∀ x, (gLoc x).conjTranspose * gLoc x = 1)
    (hgR : ∀ x, gLoc x * (gLoc x).conjTranspose = 1) : GaugeEnsemble V d where
  w := E.w
  hw_pos := E.hw_pos
  hw_sum := E.hw_sum
  J := E.J
  hJ_nonneg := E.hJ_nonneg
  hJ_symm := E.hJ_symm
  U := fun x y => gLoc y * E.U x y * (gLoc x).conjTranspose
  hU_unitary := fun x y => by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gLoc y).conjTranspose (gLoc y), hgL y, Matrix.one_mul,
      ← Matrix.mul_assoc (E.U x y).conjTranspose (E.U x y), E.hU_unitary x y, Matrix.one_mul,
      hgR x]
  hU_rev := fun x y => by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, E.hU_rev x y,
      Matrix.mul_assoc]

omit [DecidableEq V] [Nonempty V] [NeZero d] in
theorem gaugeAct_unitary (gLoc : V → Matrix (Fin d) (Fin d) ℂ)
    (hgL : ∀ x, (gLoc x).conjTranspose * gLoc x = 1) (ψ φ : FiberSpace V d) :
    inner ℂ (gaugeAct gLoc ψ) (gaugeAct gLoc φ) = inner ℂ ψ φ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [gaugeAct, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, complex_inner_eq]
  exact unitary_inner_preserve (gLoc x) (hgL x) (fun b => ψ.ofLp (x, b)) (fun c => φ.ofLp (x, c))

/-- Exact local gauge covariance of the discrete covariant Laplacian. -/
theorem covariantLaplacian_gauge_covariant (E : GaugeEnsemble V d)
    (gLoc : V → Matrix (Fin d) (Fin d) ℂ)
    (hgL : ∀ x, (gLoc x).conjTranspose * gLoc x = 1)
    (hgR : ∀ x, gLoc x * (gLoc x).conjTranspose = 1)
    (φ : FiberSpace V d) :
    covariantLaplacian (gaugeTransformEnsemble E gLoc hgL hgR) (gaugeAct gLoc φ) =
      gaugeAct gLoc (covariantLaplacian E φ) := by
  ext ⟨x, a⟩
  simp only [covariantLaplacian, gaugeAct, gaugeTransformEnsemble, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp]
  have hrhs :
      (∑ b : Fin d, gLoc x a b *
        ∑ y : V, (E.J x y : ℂ) * ((((E.w x)⁻¹ : ℝ) : ℂ) * φ.ofLp (x, b) -
          (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
            ∑ c : Fin d, E.U y x b c * φ.ofLp (y, c))) =
      ∑ y : V, ∑ b : Fin d, gLoc x a b *
        ((E.J x y : ℂ) * ((((E.w x)⁻¹ : ℝ) : ℂ) * φ.ofLp (x, b) -
          (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
            ∑ c : Fin d, E.U y x b c * φ.ofLp (y, c))) := by
    have hdist (b : Fin d) :
        gLoc x a b * ∑ y : V, (E.J x y : ℂ) * ((((E.w x)⁻¹ : ℝ) : ℂ) * φ.ofLp (x, b) -
          (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
            ∑ c : Fin d, E.U y x b c * φ.ofLp (y, c)) =
        ∑ y : V, gLoc x a b * ((E.J x y : ℂ) * ((((E.w x)⁻¹ : ℝ) : ℂ) * φ.ofLp (x, b) -
          (((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
            ∑ c : Fin d, E.U y x b c * φ.ofLp (y, c))) := Finset.mul_sum ..
    simp_rw [hdist]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h1 : (E.J x y : ℂ) * ((((E.w x)⁻¹ : ℝ) : ℂ) * ∑ b : Fin d, gLoc x a b * φ.ofLp (x, b)) =
      ∑ b : Fin d, gLoc x a b * ((E.J x y : ℂ) * ((((E.w x)⁻¹ : ℝ) : ℂ) * φ.ofLp (x, b))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hmat :
      (∑ b : Fin d, (gLoc x * E.U y x * (gLoc y).conjTranspose) a b *
          (∑ c : Fin d, gLoc y b c * φ.ofLp (y, c))) =
      ∑ b : Fin d, gLoc x a b * (∑ c : Fin d, E.U y x b c * φ.ofLp (y, c)) := by
    have hmul := congrFun (congrFun (show (gLoc x * E.U y x * (gLoc y).conjTranspose) * gLoc y =
        gLoc x * E.U y x by
      rw [Matrix.mul_assoc (gLoc x * E.U y x), hgL y, Matrix.mul_one]) a)
    calc
      _ = ∑ c : Fin d, ∑ b : Fin d,
            ((gLoc x * E.U y x * (gLoc y).conjTranspose) a b * gLoc y b c) * φ.ofLp (y, c) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ c : Fin d, ((gLoc x * E.U y x * (gLoc y).conjTranspose) * gLoc y) a c *
            φ.ofLp (y, c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ c : Fin d, (gLoc x * E.U y x) a c * φ.ofLp (y, c) := by
        refine Finset.sum_congr rfl fun c _ => by rw [hmul c]
      _ = _ := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 :
      (E.J x y : ℂ) * ((((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
          ∑ b : Fin d, (gLoc x * E.U y x * (gLoc y).conjTranspose) a b *
            ∑ c : Fin d, gLoc y b c * φ.ofLp (y, c)) =
      ∑ b : Fin d, gLoc x a b * ((E.J x y : ℂ) *
          ((((Real.sqrt (E.w x) * Real.sqrt (E.w y))⁻¹ : ℝ) : ℂ) *
            ∑ c : Fin d, E.U y x b c * φ.ofLp (y, c))) := by
    rw [hmat, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [mul_sub, h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

-- =====================================================================
-- Spectral basis of `K_U`, coupled semigroup, and exact tower comparison
-- =====================================================================

private def fiberDim (V : Type) [Fintype V] (d : ℕ) : ℕ :=
  Module.finrank ℂ (FiberSpace V d)

/-- Orthonormal eigenbasis of the self-adjoint gauge-covariant Laplacian `K_U`. -/
def laplacianBasis (E : GaugeEnsemble V d) :
    OrthonormalBasis (Fin (fiberDim V d)) ℂ (FiberSpace V d) :=
  (covariantLaplacian_isSymmetric E).eigenvectorBasis rfl

/-- Real eigenvalues `κ_j ≥ 0` of `K_U`. -/
def laplacianEig (E : GaugeEnsemble V d) (j : Fin (fiberDim V d)) : ℝ :=
  (covariantLaplacian_isSymmetric E).eigenvalues rfl j

private theorem basis_inner_self (E : GaugeEnsemble V d) (j : Fin (fiberDim V d)) :
    inner ℂ (laplacianBasis E j) (laplacianBasis E j) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, (laplacianBasis E).orthonormal.1 j]
  simp

theorem laplacianEig_nonneg (E : GaugeEnsemble V d) (j : Fin (fiberDim V d)) :
    0 ≤ laplacianEig E j := by
  let e := laplacianBasis E j
  have happ : covariantLaplacian E e = ((laplacianEig E j : ℝ) : ℂ) • e :=
    (covariantLaplacian_isSymmetric E).apply_eigenvectorBasis rfl j
  have hre : (inner ℂ e (covariantLaplacian E e)).re = laplacianEig E j := by
    rw [happ, inner_smul_right, basis_inner_self E j, mul_one, Complex.ofReal_re]
  rw [← hre]
  exact (covariantLaplacian_dirichlet E e).2

/-- Full coupled homogenized state space: shared vacuum plus `N + 1` shells of
weighted site-color amplitudes. -/
abbrev HomState (V : Type) (d N : ℕ) : Type :=
  ℂ × (Fin (N + 1) → FiberSpace V d)

def homInner {N : ℕ} (x y : HomState V d N) : ℂ :=
  (starRingEnd ℂ) x.1 * y.1 + ∑ k : Fin (N + 1), inner ℂ (x.2 k) (y.2 k)

/-- Coupled homogenized Hamiltonian `H_hom(U) = H_loc + K_U`. -/
def homHam (g : CartanFamily) (E : GaugeEnsemble V d) (N : ℕ) :
    HomState V d N →ₗ[ℂ] HomState V d N where
  toFun x := (0, fun k =>
    ((sigmaModeMass g k.val : ℝ) : ℂ) • x.2 k + covariantLaplacian E (x.2 k))
  map_add' x y := by
    apply Prod.ext
    · simp
    · funext k
      simp only [Prod.snd_add, Pi.add_apply, smul_add, map_add]
      abel
  map_smul' c x := by
    apply Prod.ext
    · simp
    · funext k
      simp only [Prod.smul_snd, Pi.smul_apply, smul_add, map_smul, RingHom.id_apply]
      rw [smul_comm]

/-- Gauge action on `HomState V d N`, fixing the shared vacuum. -/
def homGaugeAct (gLoc : V → Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    HomState V d N →ₗ[ℂ] HomState V d N where
  toFun x := (x.1, fun k => gaugeAct gLoc (x.2 k))
  map_add' x y := by apply Prod.ext; rfl; funext k; simp [map_add]
  map_smul' c x := by apply Prod.ext; rfl; funext k; simp [map_smul]

theorem homHam_gauge_covariant (g : CartanFamily) (E : GaugeEnsemble V d) (N : ℕ)
    (gLoc : V → Matrix (Fin d) (Fin d) ℂ)
    (hgL : ∀ x, (gLoc x).conjTranspose * gLoc x = 1)
    (hgR : ∀ x, gLoc x * (gLoc x).conjTranspose = 1) (x : HomState V d N) :
    homHam g (gaugeTransformEnsemble E gLoc hgL hgR) N (homGaugeAct gLoc N x) =
      homGaugeAct gLoc N (homHam g E N x) := by
  apply Prod.ext
  · rfl
  · funext k
    simp only [homHam, homGaugeAct, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      covariantLaplacian_gauge_covariant]

/-- Coupled Euclidean semigroup `T_t(U) = exp(-t (H_loc + K_U))` constructed via
the orthonormal eigenbasis of `K_U` (using `[H_loc, K_U] = 0`). -/
def homShift (g : CartanFamily) (E : GaugeEnsemble V d) (N : ℕ) (t : ℝ) :
    HomState V d N →ₗ[ℂ] HomState V d N where
  toFun x := (x.1, fun k =>
    ∑ j : Fin (fiberDim V d),
      (((Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) : ℝ) : ℂ) *
        inner ℂ (laplacianBasis E j) (x.2 k)) • laplacianBasis E j)
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext k
      simp only [Prod.snd_add, Pi.add_apply, inner_add_right, mul_add, add_smul,
        Finset.sum_add_distrib]
  map_smul' c x := by
    apply Prod.ext
    · rfl
    · funext k
      simp only [Prod.smul_snd, Pi.smul_apply, inner_smul_right, RingHom.id_apply, Finset.smul_sum,
        smul_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      ring

private theorem parseval_fiber (E : GaugeEnsemble V d) (φ ψ : FiberSpace V d) :
    inner ℂ φ ψ = ∑ j : Fin (fiberDim V d),
      (starRingEnd ℂ) (inner ℂ (laplacianBasis E j) φ) * inner ℂ (laplacianBasis E j) ψ := by
  conv_lhs => rw [← (laplacianBasis E).sum_repr' φ, ← (laplacianBasis E).sum_repr' ψ]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, basis_inner_self E i, mul_one]
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right,
      (laplacianBasis E).orthonormal.2 hji.symm, mul_zero, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem fiber_shift_inner (g : CartanFamily) (E : GaugeEnsemble V d) {N : ℕ}
    (k : Fin (N + 1)) (t : ℝ) (φ ψ : FiberSpace V d) :
    inner ℂ φ (∑ j : Fin (fiberDim V d),
      (((Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) : ℝ) : ℂ) *
        inner ℂ (laplacianBasis E j) ψ) • laplacianBasis E j) =
      ∑ j : Fin (fiberDim V d),
        ((Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) : ℝ) : ℂ) *
          ((starRingEnd ℂ) (inner ℂ (laplacianBasis E j) φ) * inner ℂ (laplacianBasis E j) ψ) := by
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, ← inner_conj_symm φ (laplacianBasis E j)]
  ring

/-- **Exact uniform spectral gap of the coupled gauge-covariant Hamiltonian**:
`Re ⟨Ψ, H_hom(U) Ψ⟩ ≥ Δ_σ(g) ‖Ψ‖²` for every `Ψ ⊥ Ω`, independently of `(V, w, J, U, d, N)`. -/
theorem homHam_gap (g : CartanFamily) (hg : isValidCompactSimple g)
    (E : GaugeEnsemble V d) (N : ℕ)
    (x : HomState V d N) (hx : homInner ((1 : ℂ), 0) x = 0) :
    sigmaCasimirMassGap g * (homInner x x).re ≤ (homInner x (homHam g E N x)).re := by
  have hx1 : x.1 = 0 := by simpa [homInner] using hx
  unfold homInner homHam
  rw [hx1]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_mul, zero_add, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, re_inner_self]
  have hK := (covariantLaplacian_dirichlet E (x.2 k)).2
  have hM := sigmaModeMass_ge_gap g hg k.val
  have hsq : 0 ≤ ‖x.2 k‖ ^ 2 := sq_nonneg _
  nlinarith

/-- **Exact coupled-vs-local Euclidean comparison**: because `[H_loc, K_U] = 0` and
`K_U ≥ 0`, the coupled gauge-covariant semigroup is bounded pointwise by the
weighted local σ-tower response for EVERY excited state and EVERY `t ≥ 0`. -/
theorem homShift_le_local (g : CartanFamily) (E : GaugeEnsemble V d) (N : ℕ)
    (x : HomState V d N) (hx : x.1 = 0) (t : ℝ) (ht : 0 ≤ t) :
    (homInner x (homShift g E N t x)).re ≤
      ∑ k : Fin (N + 1), Real.exp (-t * sigmaModeMass g k.val) * ‖x.2 k‖ ^ 2 := by
  unfold homInner homShift
  rw [hx]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_mul, zero_add, Complex.re_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [fiber_shift_inner, Complex.re_sum, ← re_inner_self (x.2 k),
    parseval_fiber E (x.2 k) (x.2 k), Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Complex.re_ofReal_mul]
  have hterm : ((starRingEnd ℂ) (inner ℂ (laplacianBasis E j) (x.2 k)) *
      inner ℂ (laplacianBasis E j) (x.2 k)).re = ‖inner ℂ (laplacianBasis E j) (x.2 k)‖ ^ 2 := by
    rw [RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hterm]
  have hexp : Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) ≤
      Real.exp (-t * sigmaModeMass g k.val) := by
    apply Real.exp_le_exp.mpr
    have hκ := laplacianEig_nonneg E j
    nlinarith
  exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)

/-- Exact semigroup laws `T_0 = id` and `T_{s+t} = T_s ∘ T_t`. -/
theorem homShift_zero (g : CartanFamily) (E : GaugeEnsemble V d) (N : ℕ) :
    homShift g E N 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · rfl
  · funext k
    simp only [homShift, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, neg_zero, zero_mul,
      Real.exp_zero, Complex.ofReal_one, one_mul]
    exact (laplacianBasis E).sum_repr' (x.2 k)

theorem homShift_add (g : CartanFamily) (E : GaugeEnsemble V d) (N : ℕ) (s t : ℝ) :
    homShift g E N (s + t) = homShift g E N s * homShift g E N t := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
  apply Prod.ext
  · rfl
  · funext k
    simp only [homShift, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, basis_inner_self E j, mul_one,
        ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have hexp : -(s + t) * (sigmaModeMass g k.val + laplacianEig E j) =
          -s * (sigmaModeMass g k.val + laplacianEig E j) +
            -t * (sigmaModeMass g k.val + laplacianEig E j) := by ring
      rw [hexp]
    · intro i _ hij
      rw [inner_smul_right, (laplacianBasis E).orthonormal.2 hij.symm, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

private def homExcObs (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (d : ℕ) [NeZero d]
    (N : ℕ) : HomState V d N :=
  (0, fun k => if k = 0 then
    WithLp.toLp 2 (fun p : V × Fin d =>
      if p.1 = Classical.arbitrary V ∧ p.2 = 0 then (1 : ℂ) else 0) else 0)

private theorem homExcObs_norm_one (N : ℕ) :
    (homInner (V := V) (d := d) (homExcObs V d N) (homExcObs V d N)).re = 1 := by
  unfold homInner homExcObs
  simp only [map_zero, zero_mul, zero_add, Complex.re_sum]
  rw [Finset.sum_eq_single (0 : Fin (N + 1))]
  · simp only [ite_true, PiLp.inner_apply, Complex.re_sum, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (Classical.arbitrary V)]
    · rw [Finset.sum_eq_single (0 : Fin d)]
      · simp
      · intro a _ ha; simp [ha]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro x _ hx; simp [hx]
    · intro hv; exact absurd (Finset.mem_univ _) hv
  · intro k _ hk; simp [hk]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- **Coupled gauge-covariant `OSReflectionPackage`**: builds a complete OS
package on `HomState V d N` with strict gap `Δ_σ(g)` for any gauge ensemble `E`. -/
def homOSPackage (g : CartanFamily) (hg : isValidCompactSimple g)
    (E : GaugeEnsemble V d) (N : ℕ) : OSReflectionPackage where
  ObsPlus := HomState V d N
  vacObs := ((1 : ℂ), 0)
  osInner := homInner
  os_conj_symm x y := by
    unfold homInner
    rw [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => inner_conj_symm _ _
  os_re_nonneg x := by
    unfold homInner
    rw [Complex.add_re, Complex.re_sum, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun k _ => ?_)
    rw [re_inner_self]
    exact sq_nonneg _
  os_add_left x y z := by
    unfold homInner
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, add_mul, inner_add_left,
      Finset.sum_add_distrib]
    ring
  os_smul_left x y c := by
    unfold homInner
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      inner_smul_left, ← Finset.mul_sum, mul_add]
  os_vac_norm := by
    unfold homInner
    simp
  excObs := homExcObs V d N
  os_exc_orthog := by
    unfold homInner homExcObs
    simp
  os_exc_pos := by
    rw [homExcObs_norm_one]
    exact zero_lt_one
  shiftT := homShift g E N
  shift_vac t _ht := by
    apply Prod.ext
    · rfl
    · funext k
      simp only [homShift, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, inner_zero_right,
        mul_zero, zero_smul, Finset.sum_const_zero]
  shift_contractive t x ht := by
    unfold homInner homShift
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re, Complex.re_sum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
    have hnormL :
        (inner ℂ
          (∑ j : Fin (fiberDim V d),
            (((Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) : ℝ) : ℂ) *
              inner ℂ (laplacianBasis E j) (x.2 k)) • laplacianBasis E j)
          (∑ j : Fin (fiberDim V d),
            (((Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) : ℝ) : ℂ) *
              inner ℂ (laplacianBasis E j) (x.2 k)) • laplacianBasis E j)).re =
        ∑ j : Fin (fiberDim V d),
          Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) ^ 2 *
            ‖inner ℂ (laplacianBasis E j) (x.2 k)‖ ^ 2 := by
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, basis_inner_self E j,
          mul_one, map_mul, Complex.conj_ofReal]
        have hcalc :
            ((Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) : ℝ) : ℂ) *
              (starRingEnd ℂ) (inner ℂ (laplacianBasis E j) (x.2 k)) *
              (((Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) : ℝ) : ℂ) *
                inner ℂ (laplacianBasis E j) (x.2 k)) =
            (((Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) ^ 2 *
              ‖inner ℂ (laplacianBasis E j) (x.2 k)‖ ^ 2) : ℝ) : ℂ) := by
          have hc : (starRingEnd ℂ) (inner ℂ (laplacianBasis E j) (x.2 k)) *
              inner ℂ (laplacianBasis E j) (x.2 k) =
              ((‖inner ℂ (laplacianBasis E j) (x.2 k)‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
          calc
            _ = (((Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) : ℝ) : ℂ) ^ 2) *
                ((starRingEnd ℂ) (inner ℂ (laplacianBasis E j) (x.2 k)) *
                  inner ℂ (laplacianBasis E j) (x.2 k)) := by ring
            _ = _ := by rw [hc, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
        rw [hcalc, Complex.ofReal_re]
      · intro i _ hij
        rw [inner_smul_left, inner_smul_right, (laplacianBasis E).orthonormal.2 hij.symm,
          mul_zero, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hnormR :
        (inner ℂ (x.2 k) (x.2 k)).re =
          ∑ j : Fin (fiberDim V d), ‖inner ℂ (laplacianBasis E j) (x.2 k)‖ ^ 2 := by
      rw [parseval_fiber E (x.2 k) (x.2 k), Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnormL, hnormR]
    refine Finset.sum_le_sum fun j _ => ?_
    have hposE : 0 < sigmaModeMass g k.val + laplacianEig E j := by
      have hm := lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k.val)
      have hκ := laplacianEig_nonneg E j
      linarith
    have hexp_le1 : Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hsq_le1 : Real.exp (-t * (sigmaModeMass g k.val + laplacianEig E j)) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-t * (sigmaModeMass g k.val + laplacianEig E j))]
    nlinarith [sq_nonneg ‖inner ℂ (laplacianBasis E j) (x.2 k)‖]
  gap := sigmaCasimirMassGap g
  gap_pos := sigmaCasimirMassGap_pos g hg
  os_clustering t x ht horth := by
    have hx1 : x.1 = 0 := by simpa [homInner] using horth
    have hle := homShift_le_local g E N x hx1 t ht.le
    have hnorm : (homInner x x).re = ∑ k : Fin (N + 1), ‖x.2 k‖ ^ 2 := by
      unfold homInner
      rw [hx1]
      simp only [map_zero, zero_mul, zero_add, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => re_inner_self (x.2 k)
    rw [hnorm, Finset.mul_sum]
    refine hle.trans (Finset.sum_le_sum fun k _ => ?_)
    have hexp : Real.exp (-t * sigmaModeMass g k.val) ≤ Real.exp (-t * sigmaCasimirMassGap g) :=
      Real.exp_le_exp.mpr (by nlinarith [sigmaModeMass_ge_gap g hg k.val])
    exact mul_le_mul_of_nonneg_right hexp (sq_nonneg _)

/-- Reconstructed Wightman mass-gap Hilbert space for ANY coupled gauge ensemble `E`. -/
def homWightman (g : CartanFamily) (hg : isValidCompactSimple g)
    (E : GaugeEnsemble V d) (N : ℕ) : WightmanYangMillsMassGap g :=
  OSReconstruction.reconstructWightman g (homOSPackage g hg E N)

/-- A pure-gauge connection `U_{xy} = g_y g_xᴴ` admits a covariantly constant
zero mode of `K_U`, so the coupled threshold remains exactly `Δ_σ(g)`. -/
theorem pureGauge_zero_mode (E : GaugeEnsemble V d)
    (gLoc : V → Matrix (Fin d) (Fin d) ℂ)
    (hgL : ∀ x, (gLoc x).conjTranspose * gLoc x = 1)
    (hU : ∀ x y, E.U x y = gLoc y * (gLoc x).conjTranspose)
    (v : Fin d → ℂ) :
    let φ : FiberSpace V d := WithLp.toLp 2 fun p : V × Fin d =>
      ((Real.sqrt (E.w p.1) : ℝ) : ℂ) * ∑ b : Fin d, gLoc p.1 p.2 b * v b
    (inner ℂ φ (covariantLaplacian E φ)).re = 0 := by
  intro φ
  rw [(covariantLaplacian_dirichlet E φ).1]
  have hzero (x y : V) (a : Fin d) : covDiff E φ x y a = 0 := by
    have hsamp (z : V) (c : Fin d) : siteAmp E φ z c = ∑ b : Fin d, gLoc z c b * v b := by
      unfold siteAmp
      simp only [φ]
      have hne : ((Real.sqrt (E.w z) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (E.hw_pos z)).ne'
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    unfold covDiff
    rw [hsamp y a]
    simp_rw [hsamp x, hU x y]
    have hmul :
        (∑ b : Fin d, (gLoc y * (gLoc x).conjTranspose) a b *
            ∑ c : Fin d, gLoc x b c * v c) =
        ∑ c : Fin d, gLoc y a c * v c := by
      have hid := congrFun (congrFun (show (gLoc y * (gLoc x).conjTranspose) * gLoc x = gLoc y by
        rw [Matrix.mul_assoc, hgL x, Matrix.mul_one]) a)
      calc
        _ = ∑ c : Fin d, ∑ b : Fin d,
              ((gLoc y * (gLoc x).conjTranspose) a b * gLoc x b c) * v c := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ c : Fin d, ((gLoc y * (gLoc x).conjTranspose) * gLoc x) a c * v c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
        _ = _ := Finset.sum_congr rfl fun c _ => by rw [hid c]
    rw [hmul, sub_self]
  simp [hzero]

end Ensemble

-- =====================================================================
-- Frustrated plaquette diamagnetic gap lift (nontrivial holonomy `-1`)
-- =====================================================================

/-- On a 4-site loop (`Fin 4`) with three `+1` links and one `-1` link
(holonomy `-1`), the covariant kinetic energy is strictly positive on every
nonzero wavefunction: `Re ⟨φ, K_U φ⟩ ≥ (1/4) ‖φ‖²` (diamagnetic lift). -/
def frustratedPlaquette : GaugeEnsemble (Fin 4) 1 where
  w := fun _ => 1 / 4
  hw_pos := fun _ => by norm_num
  hw_sum := by norm_num [Fin.sum_univ_four]
  J := fun x y =>
    if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
       (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
       (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
       (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) then 1 else 0
  hJ_nonneg := fun x y => by split_ifs <;> norm_num
  hJ_symm := fun x y => by fin_cases x <;> fin_cases y <;> rfl
  U := fun x y =>
    if (x = 3 ∧ y = 0) ∨ (x = 0 ∧ y = 3) then -(1 : Matrix (Fin 1) (Fin 1) ℂ) else 1
  hU_unitary := fun x y => by
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  hU_rev := fun x y => by
    fin_cases x <;> fin_cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

theorem frustrated_plaquette_kinetic_pos (φ : FiberSpace (Fin 4) 1) :
    (1 / 4 : ℝ) * ‖φ‖ ^ 2 ≤
      (inner ℂ φ (covariantLaplacian frustratedPlaquette φ)).re := by
  let a0 := φ.ofLp (0, 0)
  let a1 := φ.ofLp (1, 0)
  let a2 := φ.ofLp (2, 0)
  let a3 := φ.ofLp (3, 0)
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsamp (x : Fin 4) : siteAmp frustratedPlaquette φ x 0 = 2 * φ.ofLp (x, 0) := by
    unfold siteAmp frustratedPlaquette
    simp only [hsqrt]
    norm_num
  have hnorm : ‖φ‖ ^ 2 = ‖a0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2 + ‖a3‖ ^ 2 := by
    rw [← re_inner_self φ, PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four, Fin.sum_univ_one, Complex.add_re,
      complex_inner_eq, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    rfl
  have hdir := (covariantLaplacian_dirichlet frustratedPlaquette φ).1
  have hdir_eval :
      (inner ℂ φ (covariantLaplacian frustratedPlaquette φ)).re =
        4 * (‖a1 - a0‖ ^ 2 + ‖a2 - a1‖ ^ 2 + ‖a3 - a2‖ ^ 2 + ‖a0 + a3‖ ^ 2) := by
    rw [hdir]
    simp only [Fin.sum_univ_four, Fin.sum_univ_one, covDiff, hsamp]
    simp only [frustratedPlaquette]
    norm_num
    have h2 (u v : ℂ) : ‖2 * u - 2 * v‖ ^ 2 = 4 * ‖u - v‖ ^ 2 := by
      rw [show 2 * u - 2 * v = (2 : ℂ) * (u - v) by ring, norm_mul]
      norm_num
      ring
    have h2p (u v : ℂ) : ‖2 * u + 2 * v‖ ^ 2 = 4 * ‖u + v‖ ^ 2 := by
      rw [show 2 * u + 2 * v = (2 : ℂ) * (u + v) by ring, norm_mul]
      norm_num
      ring
    have hsym (u v : ℂ) : ‖u - v‖ ^ 2 = ‖v - u‖ ^ 2 := by rw [norm_sub_rev]
    have hadd (u v : ℂ) : ‖u + v‖ ^ 2 = ‖v + u‖ ^ 2 := by rw [add_comm]
    simp only [h2, h2p]
    rw [hsym a0 a1, hsym a1 a2, hsym a2 a3, hadd a3 a0]
    dsimp only [a0, a1, a2, a3]
    ring
  have h4sq (z₁ z₂ z₃ z₄ : ℂ) :
      ‖z₁ + z₂ + z₃ + z₄‖ ^ 2 ≤ 4 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2) := by
    have htri : ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := by
      calc
        ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁ + z₂ + z₃‖ + ‖z₄‖ := norm_add_le _ _
        _ ≤ (‖z₁ + z₂‖ + ‖z₃‖) + ‖z₄‖ := by linarith [norm_add_le (z₁ + z₂) z₃]
        _ ≤ (‖z₁‖ + ‖z₂‖) + ‖z₃‖ + ‖z₄‖ := by linarith [norm_add_le z₁ z₂]
    have hsq1 : ‖z₁ + z₂ + z₃ + z₄‖ ^ 2 ≤ (‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₄‖),
      sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₄‖), sq_nonneg (‖z₃‖ - ‖z₄‖)]
  set S := ‖a1 - a0‖ ^ 2 + ‖a2 - a1‖ ^ 2 + ‖a3 - a2‖ ^ 2 + ‖a0 + a3‖ ^ 2
  have hb0 : ‖a0‖ ^ 2 ≤ S := by
    have hid : (2 : ℂ) * a0 = (a0 + a3) + (-(a3 - a2)) + (-(a2 - a1)) + (-(a1 - a0)) := by ring
    have h := h4sq (a0 + a3) (-(a3 - a2)) (-(a2 - a1)) (-(a1 - a0))
    rw [← hid, norm_mul, norm_neg, norm_neg, norm_neg] at h
    norm_num at h
    nlinarith
  have hb1 : ‖a1‖ ^ 2 ≤ S := by
    have hid : (2 : ℂ) * a1 = (a1 - a0) + (a0 + a3) + (-(a3 - a2)) + (-(a2 - a1)) := by ring
    have h := h4sq (a1 - a0) (a0 + a3) (-(a3 - a2)) (-(a2 - a1))
    rw [← hid, norm_mul, norm_neg, norm_neg] at h
    norm_num at h
    nlinarith
  have hb2 : ‖a2‖ ^ 2 ≤ S := by
    have hid : (2 : ℂ) * a2 = (a2 - a1) + (a1 - a0) + (a0 + a3) + (-(a3 - a2)) := by ring
    have h := h4sq (a2 - a1) (a1 - a0) (a0 + a3) (-(a3 - a2))
    rw [← hid, norm_mul, norm_neg] at h
    norm_num at h
    nlinarith
  have hb3 : ‖a3‖ ^ 2 ≤ S := by
    have hid : (2 : ℂ) * a3 = (a3 - a2) + (a2 - a1) + (a1 - a0) + (a0 + a3) := by ring
    have h := h4sq (a3 - a2) (a2 - a1) (a1 - a0) (a0 + a3)
    rw [← hid, norm_mul] at h
    norm_num at h
    nlinarith
  rw [hnorm, hdir_eval]
  nlinarith

-- =====================================================================
-- Bridge: `Homogenization` + symmetric semigroup ⇒ `WightmanYangMillsMassGap`
-- =====================================================================

/-- If the spectral measures of a `Homogenization` represent a symmetric
contractive semigroup `T_t` fixing `Ω`, then the homogenized whole yields an
`OSReflectionPackage` and `WightmanYangMillsMassGap` with mass gap `Δ_σ(g)`. -/
def Homogenization.toOSPackage {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {g : CartanFamily} {Ω : H} {μ : H → Measure ℝ}
    (A : Homogenization g Ω μ) (hg : isValidCompactSimple g)
    (T : ℝ → (H →ₗ[ℂ] H))
    (hvac : ∀ t > 0, T t Ω = Ω)
    (hcon : ∀ t > 0, ∀ x : H, ‖T t x‖ ≤ ‖x‖)
    (hrep : ∀ u : H, inner ℂ Ω u = 0 → ∀ t > 0,
      (inner ℂ u (T t u)).re = ∫ E, Real.exp (-t * E) ∂(μ u)) :
    OSReflectionPackage where
  ObsPlus := H
  vacObs := Ω
  osInner := fun x y => inner ℂ x y
  os_conj_symm := fun x y => inner_conj_symm x y
  os_re_nonneg := fun x => by
    rw [re_inner_self]
    exact sq_nonneg _
  os_add_left := fun x y z => inner_add_left x y z
  os_smul_left := fun x y c => inner_smul_left x y c
  os_vac_norm := by
    rw [inner_self_eq_norm_sq_to_K, A.vacuum_unit]
    simp
  excObs := A.excitation.choose
  os_exc_orthog := A.excitation.choose_spec.1
  os_exc_pos := by
    rw [re_inner_self]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr A.excitation.choose_spec.2)
  shiftT := T
  shift_vac := fun t ht => hvac t ht
  shift_contractive := fun t x ht => by
    rw [re_inner_self, re_inner_self]
    exact pow_le_pow_left₀ (norm_nonneg _) (hcon t ht x) 2
  gap := sigmaCasimirMassGap g
  gap_pos := sigmaCasimirMassGap_pos g hg
  os_clustering := fun t x ht horth => by
    rw [hrep x horth t ht, re_inner_self]
    have hgap := (A.gap hg).2 x horth
    have hfin := A.finite x
    have hi := (A.comparison x horth t ht).1
    have hae : ∀ᵐ E ∂(μ x), Real.exp (-t * E) ≤ Real.exp (-t * sigmaCasimirMassGap g) := by
      filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hgap] with E hE
      have hge : sigmaCasimirMassGap g ≤ E := le_of_not_gt (by simpa using hE)
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc
      (∫ E, Real.exp (-t * E) ∂(μ x))
          ≤ ∫ _E, Real.exp (-t * sigmaCasimirMassGap g) ∂(μ x) :=
        integral_mono_ae hi (integrable_const _) hae
      _ = (μ x).real Set.univ * Real.exp (-t * sigmaCasimirMassGap g) := by
        rw [integral_const, smul_eq_mul]
      _ = Real.exp (-t * sigmaCasimirMassGap g) * ‖x‖ ^ 2 := by
        rw [A.mass x, mul_comm]

/-- Reconstructs a `WightmanYangMillsMassGap` directly from a `Homogenization`
coupled to its symmetric semigroup. -/
def Homogenization.toWightman {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {g : CartanFamily} {Ω : H} {μ : H → Measure ℝ}
    (A : Homogenization g Ω μ) (hg : isValidCompactSimple g)
    (T : ℝ → (H →ₗ[ℂ] H))
    (hvac : ∀ t > 0, T t Ω = Ω)
    (hcon : ∀ t > 0, ∀ x : H, ‖T t x‖ ≤ ‖x‖)
    (hrep : ∀ u : H, inner ℂ Ω u = 0 → ∀ t > 0,
      (inner ℂ u (T t u)).re = ∫ E, Real.exp (-t * E) ∂(μ u)) :
    WightmanYangMillsMassGap g :=
  OSReconstruction.reconstructWightman g (A.toOSPackage hg T hvac hcon hrep)

end

end PhysicsTree.Gauge.SigmaTower
