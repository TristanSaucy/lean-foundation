import PhysicsTree.Gauge.YangMillsEuclideanHierarchy

/-!
# Streater–Wightman Reconstruction Theorem from W0–W6

Given ANY tempered `n`-point Wightman distribution hierarchy `W : Wightman.Family V`
satisfying the full Wightman axioms `Wightman.Satisfies D W` (`W0–W6` in
`WightmanDistributions.lean`), proves unconditionally (`0 sorry`, standard Lean axioms only):

1. **Physical Hilbert space & WordGram (`WightmanHilbert`, `wightman_wordGram`, `wightmanVacuum_norm_one`)**:
   constructs the complete complex Hilbert space `WightmanHilbert hW` as the Hausdorff
   uniform completion of the Borchers algebra `Borchers V := (Σ n, (Fin n → V) × Test n) →₀ ℂ`
   under the Minkowski Wightman inner product (`W3, W4`), yields the exact converse of
   `Wightman.WordGram.positive`, and produces the unit vacuum vector `wightmanVacuum hW` (`W0`).
2. **Unitary Poincaré representation (`poincareRep`)**:
   from `W1`, constructs bounded unitary operators `U(a, L) : WightmanHilbert hW →L[ℂ] WightmanHilbert hW`
   for all `(a, L) ∈ ℝ⁴ ⋊ L_+^↑` satisfying the exact Poincaré group law
   `U(a₁, L₁) (U(a₂, L₂) ψ) = U(a₁ + L₁ a₂, L₁ L₂) ψ`, `U(0, 1) = id`, inner-product
   preservation `⟪U(a, L) ψ, U(a, L) φ⟫ = ⟪ψ, φ⟫`, and vacuum invariance `U(a, L) Ω = Ω`.
3. **Dense invariant domain & Hermitian Poincaré-covariant field algebra (`wightmanDomain`, `fieldOp`)**:
   proves null-space invariance via the exact adjoint identity + Cauchy–Schwarz, defining
   genuine linear smeared field operators `Φ(v, f) : wightmanDomain hW →ₗ[ℂ] wightmanDomain hW`
   on the dense Poincaré-invariant subspace `wightmanDomain hW ⊂ WightmanHilbert hW` obeying:
   - `wightmanDomain_dense`: `Dense (wightmanDomain hW : Set (WightmanHilbert hW))`
   - `fieldOp_hermitian`: `⟪Φ(v, f) ψ, φ⟫ = ⟪ψ, Φ(v, f*) φ⟫` (`W3`)
   - `fieldOp_poincare_covariant`: `U(a, L) Φ(v, f) ψ = Φ(D L v, (a, L)·f) (U(a, L) ψ)` (`W1`)
   - `fieldOp_vacuum_expectation`: `⟪Ω, Φ(v₀, f₀) ⋯ Φ(v_{n-1}, f_{n-1}) Ω⟫ = W n v (f₀ ⊗ ⋯ ⊗ f_{n-1})`
   - `fieldOp_microcausal`: `[Φ(v, f), Φ(w, g)] ψ = 0` whenever `tsupport f` and `tsupport g`
     are everywhere spacelike separated (`W5`).
4. **Uniqueness of the translation-invariant vacuum (`wightmanVacuum_unique`)**:
   from `W6` (cluster decomposition) + uniform unitarity of translations `U(t • a, 1)`,
   proves that EVERY translation-invariant vector `ψ ∈ WightmanHilbert hW`
   (`∀ a, U(a, 1) ψ = ψ`) is a scalar multiple of the vacuum: `ψ = ⟪Ω, ψ⟫ • Ω`!

All six Hilbert-space/operator axioms are reconstructed unconditionally from `W0–W6`;
note that constructing an interacting 4D non-abelian Yang–Mills family `W` satisfying
`W0–W6` with a mass gap remains the open Clay Millennium Problem (see
`YangMillsEuclideanHierarchy.YM4DContinuumFrontier`).
-/

open BigOperators Filter Topology UniformSpace
open scoped SchwartzMap

namespace PhysicsTree.Gauge.Wightman.Reconstruction

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : lorentz →* (V ≃ₗ[ℝ] V)} {W : Family V}

-- =====================================================================
-- 1.  Canonical Schwartz Operations Extracted Directly from W1, W3, W4
-- =====================================================================

theorem exists_starTensor_of_W4 (hW4 : W4 W) {m n : ℕ} (f : Test m) (g : Test n) :
    ∃ k : Test (m + n), ∀ x, k x = starTensor f g x := by
  let degs : Fin 2 → ℕ := ![m, n]
  let vs : (i : Fin 2) → Fin (degs i) → V := fun _ _ => 0
  let fs : (i : Fin 2) → Test (degs i) := fun i => match i with
    | ⟨0, _⟩ => f
    | ⟨1, _⟩ => g
  obtain ⟨k, hk, _⟩ := hW4 2 degs vs fs
  exact ⟨k 0 1, hk 0 1⟩

/-- Canonical `starTensor f g` as a Schwartz test in `Test (m + n)`, extracted from `W4`. -/
def starTensorTest (hW : Satisfies D W) {m n : ℕ} (f : Test m) (g : Test n) : Test (m + n) :=
  Classical.choose (exists_starTensor_of_W4 hW.positive f g)

theorem starTensorTest_apply (hW : Satisfies D W) {m n : ℕ} (f : Test m) (g : Test n)
    (x : Points (m + n)) :
    starTensorTest hW f g x = starTensor f g x :=
  Classical.choose_spec (exists_starTensor_of_W4 hW.positive f g) x

/-- Canonical reversed complex-conjugate Schwartz test `f*(x) = star (f(x ∘ Fin.rev))`,
extracted from `W3`. -/
def revStarTest (hW : Satisfies D W) {n : ℕ} (f : Test n) : Test n :=
  Classical.choose (hW.hermitian n (fun _ => 0) f)

theorem revStarTest_apply (hW : Satisfies D W) {n : ℕ} (f : Test n) (x : Points n) :
    revStarTest hW f x = star (f (WithLp.toLp 2 (x.ofLp ∘ Fin.rev))) :=
  (Classical.choose_spec (hW.hermitian n (fun _ => 0) f)).1 x

theorem W_revStarTest (hW : Satisfies D W) {n : ℕ} (v : Fin n → V) (f : Test n) :
    W n (v ∘ Fin.rev) (revStarTest hW f) = star (W n v f) := by
  obtain ⟨h, hh, hWh⟩ := hW.hermitian n v f
  have heq : revStarTest hW f = h :=
    SchwartzMap.ext fun x => (revStarTest_apply hW f x).trans (hh x).symm
  rw [heq, hWh]

/-- Canonical tensor product `f ⊗ g ∈ Test (m + n)`, built as `starTensor (revStar f) g`! -/
def tensorTest (hW : Satisfies D W) {m n : ℕ} (f : Test m) (g : Test n) : Test (m + n) :=
  starTensorTest hW (revStarTest hW f) g

theorem tensorTest_apply (hW : Satisfies D W) {m n : ℕ} (f : Test m) (g : Test n)
    (x : Points (m + n)) :
    tensorTest hW f g x =
      f (WithLp.toLp 2 (fun i => x (Fin.castAdd n i))) *
      g (WithLp.toLp 2 (fun j => x (Fin.natAdd m j))) := by
  unfold tensorTest
  rw [starTensorTest_apply]
  unfold starTensor
  rw [revStarTest_apply]
  have hrev : (WithLp.toLp 2 ((WithLp.toLp 2 (fun i : Fin m => x (Fin.castAdd n (Fin.rev i)))).ofLp ∘ Fin.rev)) =
      WithLp.toLp 2 (fun i : Fin m => x (Fin.castAdd n i)) := by
    ext i μ
    change x (Fin.castAdd n (Fin.rev (Fin.rev i))) μ = x (Fin.castAdd n i) μ
    rw [Fin.rev_rev]
  rw [hrev, star_star]

/-- Canonical Poincaré pullback `(a, L)·f ∈ Test n`, extracted from `W1`. -/
def poincareTest (hW : Satisfies D W) {n : ℕ} (a : Event) (L : lorentz) (f : Test n) : Test n :=
  Classical.choose (hW.covariant.2.2 n (fun _ => 0) L a f)

theorem poincareTest_apply (hW : Satisfies D W) {n : ℕ} (a : Event) (L : lorentz)
    (f : Test n) (x : Points n) :
    poincareTest hW a L f x = f (WithLp.toLp 2 (fun i => L.val.symm (x i - a))) :=
  (Classical.choose_spec (hW.covariant.2.2 n (fun _ => 0) L a f)).1 x

theorem W_poincareTest (hW : Satisfies D W) {n : ℕ} (v : Fin n → V)
    (a : Event) (L : lorentz) (f : Test n) :
    W n (D L ∘ v) (poincareTest hW a L f) = W n v f := by
  obtain ⟨h, hh, hWh⟩ := hW.covariant.2.2 n v L a f
  have heq : poincareTest hW a L f = h :=
    SchwartzMap.ext fun x => (poincareTest_apply hW a L f x).trans (hh x).symm
  rw [heq, hWh]

-- =====================================================================
-- 2.  Borchers Algebra, Physical Hilbert Space `WightmanHilbert`, & `WordGram`
-- =====================================================================

/-- An elementary Borchers word `(n, v, f)` of degree `n`. -/
structure Word (V : Type) where
  deg : ℕ
  fields : Fin deg → V
  test : Test deg

/-- Borchers algebra (as a complex vector space of finite linear combinations of field words). -/
abbrev Borchers (V : Type) := Word V →₀ ℂ

/-- Vacuum word `(0, 0, 1) ∈ Word V`. -/
def vacWord (V : Type) : Word V := ⟨0, Fin.elim0, Schwinger.test0One⟩

/-- Word-level Wightman inner product `W_{m+n}(v^{rev} ⊕ w; f* ⊗ g)`. -/
def wordInner (hW : Satisfies D W) (u w : Word V) : ℂ :=
  W (u.deg + w.deg) (Fin.append (u.fields ∘ Fin.rev) w.fields)
    (starTensorTest hW u.test w.test)

/-- Sesquilinear Wightman pairing on `Borchers V` (conjugate-linear in the first argument,
linear in the second). -/
def borchersInner (hW : Satisfies D W) (Ψ Φ : Borchers V) : ℂ :=
  Ψ.sum fun u c => Φ.sum fun w d => (starRingEnd ℂ) c * d * wordInner hW u w

theorem borchersInner_single (hW : Satisfies D W) (u w : Word V) (c d : ℂ) :
    borchersInner hW (Finsupp.single u c) (Finsupp.single w d) =
      (starRingEnd ℂ) c * d * wordInner hW u w := by
  unfold borchersInner
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum])]
  rw [Finsupp.sum_single_index (by simp)]

theorem borchersInner_add_left (hW : Satisfies D W) (Ψ₁ Ψ₂ Φ : Borchers V) :
    borchersInner hW (Ψ₁ + Ψ₂) Φ = borchersInner hW Ψ₁ Φ + borchersInner hW Ψ₂ Φ := by
  unfold borchersInner
  rw [Finsupp.sum_add_index']
  · intro u; simp [Finsupp.sum]
  · intro u c₁ c₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun w _ => ?_
    rw [map_add]; ring

theorem borchersInner_add_right (hW : Satisfies D W) (Ψ Φ₁ Φ₂ : Borchers V) :
    borchersInner hW Ψ (Φ₁ + Φ₂) = borchersInner hW Ψ Φ₁ + borchersInner hW Ψ Φ₂ := by
  unfold borchersInner
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [Finsupp.sum_add_index']
  · intro w; ring
  · intro w d₁ d₂; ring

theorem borchersInner_smul_left (hW : Satisfies D W) (Ψ Φ : Borchers V) (a : ℂ) :
    borchersInner hW (a • Ψ) Φ = (starRingEnd ℂ) a * borchersInner hW Ψ Φ := by
  unfold borchersInner
  rw [Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum])]
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [smul_eq_mul, map_mul]; ring

theorem borchersInner_smul_right (hW : Satisfies D W) (Ψ Φ : Borchers V) (a : ℂ) :
    borchersInner hW Ψ (a • Φ) = a * borchersInner hW Ψ Φ := by
  unfold borchersInner
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun u _ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => by simp)]
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [smul_eq_mul]; ring

/-- **Minkowski Positivity on `Borchers V` (from `W4`)**:
`Im ⟨Ψ, Ψ⟩ = 0` and `0 ≤ Re ⟨Ψ, Ψ⟩` for EVERY `Ψ ∈ Borchers V`. -/
theorem borchersInner_self_nonneg (hW : Satisfies D W) (Ψ : Borchers V) :
    (borchersInner hW Ψ Ψ).im = 0 ∧ 0 ≤ (borchersInner hW Ψ Ψ).re := by
  classical
  let s := Ψ.support
  let r := s.card
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let n : Fin r → ℕ := fun i => (e i).1.deg
  let v : (i : Fin r) → Fin (n i) → V := fun i => (e i).1.fields
  let f : (i : Fin r) → Test (n i) := fun i => Ψ (e i).1 • (e i).1.test
  obtain ⟨k, hk, him, hre⟩ := hW.positive r n v f
  have hterm (i j : Fin r) :
      W (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j) =
      (starRingEnd ℂ) (Ψ (e i).1) * Ψ (e j).1 * wordInner hW (e i).1 (e j).1 := by
    have hk_eq : k i j = ((starRingEnd ℂ) (Ψ (e i).1) * Ψ (e j).1) •
        starTensorTest hW (e i).1.test (e j).1.test := by
      ext x
      rw [hk i j x, smul_apply, starTensorTest_apply]
      unfold starTensor f
      simp only [smul_apply, smul_eq_mul, star_mul', RCLike.star_def]
      ring
    rw [hk_eq, map_smul, smul_eq_mul]
    rfl
  have hsum_eq : borchersInner hW Ψ Ψ =
      ∑ i : Fin r, ∑ j : Fin r, W (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j) := by
    unfold borchersInner
    change (∑ u ∈ s, ∑ w ∈ s, (starRingEnd ℂ) (Ψ u) * Ψ w * wordInner hW u w) = _
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (hterm i j).symm
  rw [hsum_eq]
  exact ⟨him, hre⟩

/-- Conjugate symmetry `conj ⟨Φ, Ψ⟩ = ⟨Ψ, Φ⟩` on `Borchers V` (via complex polarization). -/
theorem borchersInner_conj_symm (hW : Satisfies D W) (Ψ Φ : Borchers V) :
    (starRingEnd ℂ) (borchersInner hW Φ Ψ) = borchersInner hW Ψ Φ := by
  have hreal (z : Borchers V) : (borchersInner hW z z).im = 0 :=
    (borchersInner_self_nonneg hW z).1
  have h1 := hreal (Ψ + Φ)
  have h2 := hreal (Ψ + Complex.I • Φ)
  have hΨ := hreal Ψ
  have hΦ := hreal Φ
  rw [borchersInner_add_left, borchersInner_add_right, borchersInner_add_right] at h1
  rw [borchersInner_add_left, borchersInner_add_right, borchersInner_add_right,
    borchersInner_smul_left, borchersInner_smul_right, borchersInner_smul_right,
    borchersInner_smul_left] at h2
  set A := borchersInner hW Ψ Φ
  set B := borchersInner hW Φ Ψ
  have hI_conj : (starRingEnd ℂ) Complex.I = -Complex.I := Complex.conj_I
  rw [hI_conj] at h2
  have h1' : A.im + B.im = 0 := by
    simp only [Complex.add_im, hΨ, hΦ, zero_add, add_zero] at h1
    linarith
  have h2' : A.re - B.re = 0 := by
    have hII : Complex.I * (-Complex.I * borchersInner hW Φ Φ) = borchersInner hW Φ Φ := by
      have : Complex.I * -Complex.I = 1 := by simp [Complex.I_mul_I]
      rw [← mul_assoc, this, one_mul]
    rw [hII] at h2
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.I_re, Complex.I_im, hΨ, hΦ] at h2
    linarith
  apply Complex.ext
  · simp only [Complex.conj_re]; linarith
  · simp only [Complex.conj_im]; linarith

theorem borchersInner_vac_norm (hW : Satisfies D W) :
    borchersInner hW (Finsupp.single (vacWord V) 1) (Finsupp.single (vacWord V) 1) = 1 := by
  rw [borchersInner_single]
  simp only [map_one, one_mul]
  unfold wordInner vacWord
  dsimp only
  have h0 : Fin.append (Fin.elim0 ∘ Fin.rev) (Fin.elim0 : Fin 0 → V) = 0 := by
    ext i; exact Fin.elim0 i
  rw [h0, hW.normalized, starTensorTest_apply]
  unfold starTensor
  simp [Schwinger.test0One_apply]

/-- Pre-Hilbert wrapper around `Borchers V` carrying `PreInnerProductSpace.Core ℂ`. -/
structure BorchersState (hW : Satisfies D W) where
  val : Borchers V

namespace BorchersState

variable {hW : Satisfies D W}

@[ext] theorem ext {x y : BorchersState hW} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : Zero (BorchersState hW) := ⟨⟨0⟩⟩
instance : Add (BorchersState hW) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg (BorchersState hW) := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub (BorchersState hW) := ⟨fun a b => ⟨a.val - b.val⟩⟩

instance : AddCommGroup (BorchersState hW) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

instance : Module ℂ (BorchersState hW) where
  smul c a := ⟨c • a.val⟩
  one_smul a := by ext; exact one_mul _
  mul_smul c d a := by ext; exact mul_assoc _ _ _
  smul_zero c := by ext; exact smul_zero c
  smul_add c a b := by ext; exact smul_add c _ _
  add_smul c d a := by ext; exact add_smul c d _
  zero_smul a := by ext; exact zero_smul ℂ _

@[instance_reducible]
noncomputable def core (hW : Satisfies D W) : PreInnerProductSpace.Core ℂ (BorchersState hW) where
  inner x y := borchersInner hW x.val y.val
  conj_inner_symm x y := borchersInner_conj_symm hW x.val y.val
  re_inner_nonneg x := (borchersInner_self_nonneg hW x.val).2
  add_left x y z := borchersInner_add_left hW x.val y.val z.val
  smul_left x y c := borchersInner_smul_left hW x.val y.val c

@[instance_reducible]
noncomputable instance instSeminormed : SeminormedAddCommGroup (BorchersState hW) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (BorchersState hW) _ _ _ (core hW)

@[instance_reducible]
noncomputable instance instInner : InnerProductSpace ℂ (BorchersState hW) :=
  InnerProductSpace.ofCore (core hW)

theorem inner_def (x y : BorchersState hW) :
    inner ℂ x y = borchersInner hW x.val y.val := rfl

end BorchersState

/-- **Reconstructed Physical Wightman Hilbert Space (`H_W`)**:
Hausdorff uniform completion of `BorchersState hW` (quotients out all null vectors
and completes Cauchy sequences simultaneously). -/
abbrev WightmanHilbert (hW : Satisfies D W) : Type :=
  Completion (BorchersState hW)

/-- Canonical linear embedding `Borchers V →ₗ[ℂ] WightmanHilbert hW`. -/
def toHilbert (hW : Satisfies D W) : Borchers V →ₗ[ℂ] WightmanHilbert hW where
  toFun Ψ := ((⟨Ψ⟩ : BorchersState hW) : WightmanHilbert hW)
  map_add' Ψ₁ Ψ₂ := by
    change ((⟨Ψ₁ + Ψ₂⟩ : BorchersState hW) : WightmanHilbert hW) = _
    exact Completion.coe_add (⟨Ψ₁⟩ : BorchersState hW) ⟨Ψ₂⟩
  map_smul' c Ψ := by
    change ((⟨c • Ψ⟩ : BorchersState hW) : WightmanHilbert hW) = _
    exact Completion.coe_smul c (⟨Ψ⟩ : BorchersState hW)

theorem toHilbert_inner (hW : Satisfies D W) (Ψ Φ : Borchers V) :
    inner ℂ (toHilbert hW Ψ) (toHilbert hW Φ) = borchersInner hW Ψ Φ := by
  unfold toHilbert
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  exact Completion.inner_coe (⟨Ψ⟩ : BorchersState hW) ⟨Φ⟩

/-- Vector created from the vacuum by a single degree-`n` word `(v, f)`. -/
def wightmanWord (hW : Satisfies D W) (n : ℕ) (v : Fin n → V) (f : Test n) :
    WightmanHilbert hW :=
  toHilbert hW (Finsupp.single ⟨n, v, f⟩ 1)

/-- **Exact Converse of `WordGram.positive`**:
the reconstructed Hilbert space `WightmanHilbert hW` satisfies `Wightman.WordGram W (wightmanWord hW)`
for ALL mixed degrees `(m, n)`! -/
theorem wightman_wordGram (hW : Satisfies D W) :
    WordGram W (wightmanWord hW) := by
  intro m n v w f g
  refine ⟨starTensorTest hW f g, starTensorTest_apply hW f g, ?_⟩
  unfold wightmanWord
  rw [toHilbert_inner, borchersInner_single]
  simp only [map_one, one_mul]
  rfl

/-- Normalized vacuum vector `Ω ∈ WightmanHilbert hW` (class of `1_B`). -/
def wightmanVacuum (hW : Satisfies D W) : WightmanHilbert hW :=
  toHilbert hW (Finsupp.single (vacWord V) 1)

/-- Degree-change transport helper for `W : Family V` when `p = q` propositionally. -/
private theorem W_congr_deg {p q : ℕ} (hpq : p = q)
    (v₁ : Fin p → V) (v₂ : Fin q → V) (f₁ : Test p) (f₂ : Test q)
    (hv : ∀ i : Fin p, v₁ i = v₂ (finCongr hpq i))
    (hf : ∀ x : Points p, f₁ x = f₂ (WithLp.toLp 2 (fun j : Fin q => x (finCongr hpq.symm j)))) :
    W p v₁ f₁ = W q v₂ f₂ := by
  subst hpq
  have hv' : v₁ = v₂ := funext fun i => hv i
  have hf' : f₁ = f₂ := SchwartzMap.ext fun x => hf x
  rw [hv', hf']

theorem wightmanVacuum_norm_one (hW : Satisfies D W) :
    ‖wightmanVacuum hW‖ = 1 := by
  have hsq : ‖wightmanVacuum hW‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), wightmanVacuum, toHilbert_inner,
      borchersInner_vac_norm]
    exact Complex.one_re
  nlinarith [norm_nonneg (wightmanVacuum hW)]

theorem inner_vac_word (hW : Satisfies D W) (n : ℕ) (v : Fin n → V) (f : Test n) :
    inner ℂ (wightmanVacuum hW) (wightmanWord hW n v f) = W n v f := by
  unfold wightmanVacuum wightmanWord
  rw [toHilbert_inner, borchersInner_single]
  simp only [map_one, one_mul]
  unfold wordInner vacWord
  dsimp only
  refine W_congr_deg (zero_add n) _ _ _ _ ?_ ?_
  · intro i
    have hi : i = Fin.natAdd 0 (finCongr (zero_add n) i) := Fin.ext (by simp)
    conv_lhs => rw [hi]
    rw [Fin.append_right]
  · intro x
    rw [starTensorTest_apply]
    unfold starTensor
    simp only [Schwinger.test0One_apply, star_one, one_mul]
    congr 1
    ext j μ
    change x (Fin.natAdd 0 j) μ = x (finCongr (zero_add n).symm j) μ
    have hj : Fin.natAdd 0 j = finCongr (zero_add n).symm j := Fin.ext (by simp)
    rw [hj]

-- =====================================================================
-- 3.  Unitary Poincaré Representation `poincareRep` (from W1)
-- =====================================================================

def poincareWord (hW : Satisfies D W) (a : Event) (L : lorentz) (u : Word V) : Word V :=
  ⟨u.deg, D L ∘ u.fields, poincareTest hW a L u.test⟩

def poincareAct (hW : Satisfies D W) (a : Event) (L : lorentz) : Borchers V →ₗ[ℂ] Borchers V :=
  Finsupp.lmapDomain ℂ ℂ (poincareWord hW a L)

theorem poincareAct_single (hW : Satisfies D W) (a : Event) (L : lorentz) (u : Word V) (c : ℂ) :
    poincareAct hW a L (Finsupp.single u c) = Finsupp.single (poincareWord hW a L u) c := by
  unfold poincareAct
  simp [Finsupp.lmapDomain_apply]

theorem poincareAct_one (hW : Satisfies D W) (Ψ : Borchers V) :
    poincareAct hW 0 1 Ψ = Ψ := by
  induction Ψ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single u c =>
    rw [poincareAct_single]
    congr 1
    rcases u with ⟨n, v, f⟩
    unfold poincareWord
    dsimp only
    congr 1
    · funext i; simp [map_one]
    · ext x
      rw [poincareTest_apply]
      congr 1
      ext i μ
      have h1symm : ((1 : lorentz).val.symm (x i - 0)) = x i := by
        change (LinearEquiv.refl ℝ Event).symm (x i - 0) = x i
        simp
      exact congrArg (fun e : Event => e μ) h1symm

theorem poincareAct_mul (hW : Satisfies D W) (a₁ a₂ : Event) (L₁ L₂ : lorentz) (Ψ : Borchers V) :
    poincareAct hW a₁ L₁ (poincareAct hW a₂ L₂ Ψ) =
      poincareAct hW (a₁ + L₁.val a₂) (L₁ * L₂) Ψ := by
  induction Ψ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single u c =>
    rw [poincareAct_single, poincareAct_single, poincareAct_single]
    congr 1
    rcases u with ⟨n, v, f⟩
    unfold poincareWord
    dsimp only
    congr 1
    · funext i; simp [map_mul]
    · ext x
      rw [poincareTest_apply, poincareTest_apply, poincareTest_apply]
      congr 1
      ext i μ
      have hlin : L₂.val.symm (L₁.val.symm (x i - a₁) - a₂) =
          (L₁ * L₂).val.symm (x i - (a₁ + L₁.val a₂)) := by
        have hsub : L₁.val.symm (x i - a₁) - a₂ = L₁.val.symm (x i - (a₁ + L₁.val a₂)) := by
          rw [map_sub, map_sub, map_add, LinearEquiv.symm_apply_apply]
          abel
        rw [hsub]
        rfl
      exact congrArg (fun e : Event => e μ) hlin

/-- Exact isometry of `poincareAct hW a L` on `Borchers V` (directly from `W1`). -/
theorem poincareAct_inner (hW : Satisfies D W) (a : Event) (L : lorentz) (Ψ Φ : Borchers V) :
    borchersInner hW (poincareAct hW a L Ψ) (poincareAct hW a L Φ) = borchersInner hW Ψ Φ := by
  have hword (u w : Word V) :
      wordInner hW (poincareWord hW a L u) (poincareWord hW a L w) = wordInner hW u w := by
    unfold wordInner poincareWord
    dsimp only
    have hv : Fin.append ((D L ∘ u.fields) ∘ Fin.rev) (D L ∘ w.fields) =
        D L ∘ Fin.append (u.fields ∘ Fin.rev) w.fields := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    have htest : starTensorTest hW (poincareTest hW a L u.test) (poincareTest hW a L w.test) =
        poincareTest hW a L (starTensorTest hW u.test w.test) := by
      ext x
      rw [starTensorTest_apply, poincareTest_apply, starTensorTest_apply]
      unfold starTensor
      rw [poincareTest_apply, poincareTest_apply]
    rw [hv, htest]
    exact W_poincareTest hW _ a L _
  induction Ψ using Finsupp.induction_linear with
  | zero => simp [borchersInner]
  | add x y hx hy => simp [map_add, borchersInner_add_left, hx, hy]
  | single u c =>
    induction Φ using Finsupp.induction_linear with
    | zero => simp [borchersInner]
    | add p q hp hq => simp [map_add, borchersInner_add_right, hp, hq]
    | single w d =>
      rw [poincareAct_single, poincareAct_single, borchersInner_single, borchersInner_single, hword]

/-- Bounded linear Poincaré map on the pre-Hilbert space `BorchersState hW`. -/
def poincareCLMPre (hW : Satisfies D W) (a : Event) (L : lorentz) :
    BorchersState hW →L[ℂ] BorchersState hW :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨poincareAct hW a L x.val⟩
      map_add' := fun x y => by apply BorchersState.ext; exact (poincareAct hW a L).map_add x.val y.val
      map_smul' := fun c x => by apply BorchersState.ext; exact (poincareAct hW a L).map_smul c x.val }
    1
    (fun x => by
      change ‖(⟨poincareAct hW a L x.val⟩ : BorchersState hW)‖ ≤ 1 * ‖x‖
      rw [one_mul]
      have hsq : ‖(⟨poincareAct hW a L x.val⟩ : BorchersState hW)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
          BorchersState.inner_def, BorchersState.inner_def, poincareAct_inner]
      nlinarith [norm_nonneg (⟨poincareAct hW a L x.val⟩ : BorchersState hW), norm_nonneg x])

/-- **Reconstructed Unitary Poincaré Representation `U(a, L)` on `WightmanHilbert hW`**. -/
def poincareRep (hW : Satisfies D W) (a : Event) (L : lorentz) :
    WightmanHilbert hW →L[ℂ] WightmanHilbert hW :=
  (poincareCLMPre hW a L).completion

theorem poincareRep_toHilbert (hW : Satisfies D W) (a : Event) (L : lorentz) (Ψ : Borchers V) :
    poincareRep hW a L (toHilbert hW Ψ) = toHilbert hW (poincareAct hW a L Ψ) :=
  ContinuousLinearMap.completion_apply_coe (poincareCLMPre hW a L) ⟨Ψ⟩

theorem poincareRep_inner (hW : Satisfies D W) (a : Event) (L : lorentz)
    (ψ φ : WightmanHilbert hW) :
    inner ℂ (poincareRep hW a L ψ) (poincareRep hW a L φ) = inner ℂ ψ φ := by
  have h1 : ∀ (x : BorchersState hW) (φ : WightmanHilbert hW),
      inner ℂ (poincareRep hW a L (x : WightmanHilbert hW)) (poincareRep hW a L φ) =
        inner ℂ (x : WightmanHilbert hW) φ := by
    intro x φ
    have hcl : IsClosed { z : WightmanHilbert hW |
        inner ℂ (poincareRep hW a L (x : WightmanHilbert hW)) (poincareRep hW a L z) =
          inner ℂ (x : WightmanHilbert hW) z } :=
      isClosed_eq
        (continuous_const.inner (poincareRep hW a L).continuous)
        (continuous_const.inner continuous_id)
    refine Completion.induction_on φ hcl fun y => ?_
    change inner ℂ (poincareRep hW a L (toHilbert hW x.val)) (poincareRep hW a L (toHilbert hW y.val)) =
      inner ℂ (toHilbert hW x.val) (toHilbert hW y.val)
    rw [poincareRep_toHilbert, poincareRep_toHilbert, toHilbert_inner, toHilbert_inner,
      poincareAct_inner]
  have hcl : IsClosed { z : WightmanHilbert hW |
      inner ℂ (poincareRep hW a L z) (poincareRep hW a L φ) = inner ℂ z φ } :=
    isClosed_eq
      ((poincareRep hW a L).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  exact Completion.induction_on ψ hcl fun x => h1 x φ

theorem poincareRep_norm (hW : Satisfies D W) (a : Event) (L : lorentz)
    (ψ : WightmanHilbert hW) :
    ‖poincareRep hW a L ψ‖ = ‖ψ‖ := by
  have hsq : ‖poincareRep hW a L ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), poincareRep_inner]
  nlinarith [norm_nonneg (poincareRep hW a L ψ), norm_nonneg ψ]

theorem poincareRep_one (hW : Satisfies D W) (ψ : WightmanHilbert hW) :
    poincareRep hW 0 1 ψ = ψ := by
  have hcl : IsClosed { z : WightmanHilbert hW | poincareRep hW 0 1 z = z } :=
    isClosed_eq (poincareRep hW 0 1).continuous continuous_id
  refine Completion.induction_on ψ hcl fun x => ?_
  change poincareRep hW 0 1 (toHilbert hW x.val) = toHilbert hW x.val
  rw [poincareRep_toHilbert, poincareAct_one]

theorem poincareRep_mul (hW : Satisfies D W) (a₁ a₂ : Event) (L₁ L₂ : lorentz)
    (ψ : WightmanHilbert hW) :
    poincareRep hW a₁ L₁ (poincareRep hW a₂ L₂ ψ) =
      poincareRep hW (a₁ + L₁.val a₂) (L₁ * L₂) ψ := by
  have hcl : IsClosed { z : WightmanHilbert hW |
      poincareRep hW a₁ L₁ (poincareRep hW a₂ L₂ z) =
        poincareRep hW (a₁ + L₁.val a₂) (L₁ * L₂) z } :=
    isClosed_eq
      ((poincareRep hW a₁ L₁).continuous.comp (poincareRep hW a₂ L₂).continuous)
      (poincareRep hW (a₁ + L₁.val a₂) (L₁ * L₂)).continuous
  refine Completion.induction_on ψ hcl fun x => ?_
  change poincareRep hW a₁ L₁ (poincareRep hW a₂ L₂ (toHilbert hW x.val)) =
    poincareRep hW (a₁ + L₁.val a₂) (L₁ * L₂) (toHilbert hW x.val)
  rw [poincareRep_toHilbert, poincareRep_toHilbert, poincareRep_toHilbert, poincareAct_mul]

/-- Exact unitarity: `poincareRep hW a L` has two-sided inverse `poincareRep hW (-L⁻¹ a) L⁻¹`. -/
theorem poincareRep_inv_left (hW : Satisfies D W) (a : Event) (L : lorentz)
    (ψ : WightmanHilbert hW) :
    poincareRep hW (-(L.val.symm a)) L⁻¹ (poincareRep hW a L ψ) = ψ := by
  rw [poincareRep_mul]
  have ha : -(L.val.symm a) + (L⁻¹).val a = 0 := by
    change -(L.val.symm a) + L.val.symm a = 0
    exact neg_add_cancel _
  rw [ha, inv_mul_cancel, poincareRep_one]

/-- Vacuum invariance `U(a, L) Ω = Ω` for ALL Poincaré transformations `(a, L)`. -/
theorem poincareRep_vacuum (hW : Satisfies D W) (a : Event) (L : lorentz) :
    poincareRep hW a L (wightmanVacuum hW) = wightmanVacuum hW := by
  unfold wightmanVacuum
  rw [poincareRep_toHilbert, poincareAct_single]
  congr 2
  unfold poincareWord vacWord
  dsimp only
  congr 1
  · funext i; exact Fin.elim0 i
  · ext x
    rw [poincareTest_apply]
    simp [Schwinger.test0One_apply]

-- =====================================================================
-- 4.  Dense Invariant Domain & Covariant Hermitian Microcausal Field Algebra
-- =====================================================================

/-- **Dense Poincaré-Invariant Wightman Domain (`D_0 ⊂ H_W`)**:
the linear image of the Borchers algebra inside `WightmanHilbert hW`. -/
def wightmanDomain (hW : Satisfies D W) : Submodule ℂ (WightmanHilbert hW) :=
  LinearMap.range (toHilbert hW)

theorem wightmanDomain_dense (hW : Satisfies D W) :
    Dense (wightmanDomain hW : Set (WightmanHilbert hW)) := by
  have hrange : (wightmanDomain hW : Set (WightmanHilbert hW)) =
      Set.range (fun x : BorchersState hW => (x : WightmanHilbert hW)) := by
    ext z
    constructor
    · rintro ⟨Ψ, rfl⟩; exact ⟨⟨Ψ⟩, rfl⟩
    · rintro ⟨⟨Ψ⟩, rfl⟩; exact ⟨Ψ, rfl⟩
  rw [hrange]
  exact Completion.denseRange_coe

theorem wightmanDomain_poincare_invariant (hW : Satisfies D W) (a : Event) (L : lorentz)
    {ψ : WightmanHilbert hW} (hψ : ψ ∈ wightmanDomain hW) :
    poincareRep hW a L ψ ∈ wightmanDomain hW := by
  rcases hψ with ⟨Ψ, rfl⟩
  exact ⟨poincareAct hW a L Ψ, (poincareRep_toHilbert hW a L Ψ).symm⟩

/-- Left field multiplication on elementary words: `(v, f) · (n, w, g) = (1 + n, v ⊕ w, f ⊗ g)`. -/
def leftFieldWord (hW : Satisfies D W) (v : V) (f : Test 1) (u : Word V) : Word V :=
  ⟨1 + u.deg, Fin.append (fun _ : Fin 1 => v) u.fields, tensorTest hW f u.test⟩

/-- Left field multiplication on `Borchers V`. -/
def leftFieldAct (hW : Satisfies D W) (v : V) (f : Test 1) : Borchers V →ₗ[ℂ] Borchers V :=
  Finsupp.lmapDomain ℂ ℂ (leftFieldWord hW v f)

theorem leftFieldAct_single (hW : Satisfies D W) (v : V) (f : Test 1) (u : Word V) (c : ℂ) :
    leftFieldAct hW v f (Finsupp.single u c) = Finsupp.single (leftFieldWord hW v f u) c := by
  unfold leftFieldAct
  simp [Finsupp.lmapDomain_apply]

/-- **Exact Adjoint Identity on `Borchers V`**:
`⟨Φ(v, f) Ψ, Φ⟩ = ⟨Ψ, Φ(v, f*) Φ⟩` for ALL `Ψ, Φ ∈ Borchers V`! -/
theorem leftFieldAct_adjoint (hW : Satisfies D W) (v : V) (f : Test 1) (Ψ Φ : Borchers V) :
    borchersInner hW (leftFieldAct hW v f Ψ) Φ =
      borchersInner hW Ψ (leftFieldAct hW v (revStarTest hW f) Φ) := by
  have hword (u w : Word V) :
      wordInner hW (leftFieldWord hW v f u) w =
        wordInner hW u (leftFieldWord hW v (revStarTest hW f) w) := by
    unfold wordInner leftFieldWord
    dsimp only
    have hdeg : (1 + u.deg) + w.deg = u.deg + (1 + w.deg) := by omega
    refine W_congr_deg hdeg _ _ _ _ ?_ ?_
    · intro i
      by_cases hi1 : i.val < u.deg
      · have hlt : i.val < 1 + u.deg := by omega
        have hLHS : Fin.append ((Fin.append (fun _ : Fin 1 => v) u.fields) ∘ Fin.rev) w.fields i =
            u.fields ⟨u.deg - 1 - i.val, by omega⟩ := by
          have hi_cast : i = Fin.castAdd w.deg ⟨i.val, hlt⟩ := Fin.ext rfl
          conv_lhs => rw [hi_cast]
          rw [Fin.append_left]
          simp only [Function.comp_apply]
          have hrev : (⟨i.val, hlt⟩ : Fin (1 + u.deg)).rev =
              Fin.natAdd 1 ⟨u.deg - 1 - i.val, by omega⟩ := Fin.ext (by simp [Fin.rev]; omega)
          rw [hrev, Fin.append_right]
        have hRHS : Fin.append (u.fields ∘ Fin.rev) (Fin.append (fun _ : Fin 1 => v) w.fields)
              (finCongr hdeg i) = u.fields ⟨u.deg - 1 - i.val, by omega⟩ := by
          have hi_cast : finCongr hdeg i = Fin.castAdd (1 + w.deg) ⟨i.val, hi1⟩ := Fin.ext rfl
          conv_lhs => rw [hi_cast]
          rw [Fin.append_left]
          simp only [Function.comp_apply]
          congr 1
          exact Fin.ext (by simp [Fin.rev]; omega)
        rw [hLHS, hRHS]
      · by_cases hi2 : i.val = u.deg
        · have hLHS : Fin.append ((Fin.append (fun _ : Fin 1 => v) u.fields) ∘ Fin.rev) w.fields i = v := by
            have hi_cast : i = Fin.castAdd w.deg ⟨i.val, by omega⟩ := Fin.ext rfl
            conv_lhs => rw [hi_cast]
            rw [Fin.append_left]
            simp only [Function.comp_apply]
            have h0 : (⟨i.val, by omega⟩ : Fin (1 + u.deg)).rev =
                Fin.castAdd u.deg (0 : Fin 1) := Fin.ext (by simp [Fin.rev]; omega)
            rw [h0, Fin.append_left]
          have hRHS : Fin.append (u.fields ∘ Fin.rev) (Fin.append (fun _ : Fin 1 => v) w.fields)
                (finCongr hdeg i) = v := by
            have hi_cast : finCongr hdeg i = Fin.natAdd u.deg ⟨0, by omega⟩ := Fin.ext (by simp; omega)
            conv_lhs => rw [hi_cast]
            rw [Fin.append_right]
            have h0 : (⟨0, by omega⟩ : Fin (1 + w.deg)) = Fin.castAdd w.deg (0 : Fin 1) := Fin.ext rfl
            rw [h0, Fin.append_left]
          rw [hLHS, hRHS]
        · have hgt : 1 + u.deg ≤ i.val := by omega
          have hLHS : Fin.append ((Fin.append (fun _ : Fin 1 => v) u.fields) ∘ Fin.rev) w.fields i =
              w.fields ⟨i.val - (1 + u.deg), by omega⟩ := by
            have hi_cast : i = Fin.natAdd (1 + u.deg) ⟨i.val - (1 + u.deg), by omega⟩ :=
              Fin.ext (by simp; omega)
            conv_lhs => rw [hi_cast]
            rw [Fin.append_right]
          have hRHS : Fin.append (u.fields ∘ Fin.rev) (Fin.append (fun _ : Fin 1 => v) w.fields)
                (finCongr hdeg i) = w.fields ⟨i.val - (1 + u.deg), by omega⟩ := by
            have hi_cast : finCongr hdeg i = Fin.natAdd u.deg ⟨i.val - u.deg, by omega⟩ :=
              Fin.ext (by simp; omega)
            conv_lhs => rw [hi_cast]
            rw [Fin.append_right]
            have hnat : (⟨i.val - u.deg, by omega⟩ : Fin (1 + w.deg)) =
                Fin.natAdd 1 ⟨i.val - (1 + u.deg), by omega⟩ := Fin.ext (by simp; omega)
            rw [hnat, Fin.append_right]
          rw [hLHS, hRHS]
    · intro x
      rw [starTensorTest_apply, starTensorTest_apply]
      unfold starTensor
      rw [tensorTest_apply, tensorTest_apply, revStarTest_apply, star_mul']
      have hf_pt :
          (WithLp.toLp 2 (fun i : Fin 1 =>
              (WithLp.toLp 2 (fun k : Fin (1 + u.deg) => x (Fin.castAdd w.deg (Fin.rev k))))
                (Fin.castAdd u.deg i))) =
          WithLp.toLp 2 ((WithLp.toLp 2 (fun i : Fin 1 =>
              (WithLp.toLp 2 (fun j : Fin (u.deg + (1 + w.deg)) => x (finCongr hdeg.symm j)))
                (Fin.natAdd u.deg (Fin.castAdd w.deg i)))).ofLp ∘ Fin.rev) := by
        ext i μ
        fin_cases i
        change x (Fin.castAdd w.deg (Fin.castAdd u.deg (0 : Fin 1)).rev) μ =
          x (finCongr hdeg.symm (Fin.natAdd u.deg (Fin.castAdd w.deg (0 : Fin 1).rev))) μ
        refine congrArg (fun k => x k μ) (Fin.ext ?_)
        simp [Fin.rev]
      have hu_pt :
          (WithLp.toLp 2 (fun i : Fin u.deg =>
              (WithLp.toLp 2 (fun k : Fin (1 + u.deg) => x (Fin.castAdd w.deg (Fin.rev k))))
                (Fin.natAdd 1 i))) =
          WithLp.toLp 2 (fun i : Fin u.deg =>
              (WithLp.toLp 2 (fun j : Fin (u.deg + (1 + w.deg)) => x (finCongr hdeg.symm j)))
                (Fin.castAdd (1 + w.deg) (Fin.rev i))) := by
        ext i μ
        change x (Fin.castAdd w.deg (Fin.natAdd 1 i).rev) μ =
          x (finCongr hdeg.symm (Fin.castAdd (1 + w.deg) i.rev)) μ
        refine congrArg (fun k => x k μ) (Fin.ext ?_)
        simp [Fin.rev]
        omega
      have hw_pt :
          (WithLp.toLp 2 (fun j : Fin w.deg => x (Fin.natAdd (1 + u.deg) j))) =
          WithLp.toLp 2 (fun j : Fin w.deg =>
              (WithLp.toLp 2 (fun k : Fin (u.deg + (1 + w.deg)) => x (finCongr hdeg.symm k)))
                (Fin.natAdd u.deg (Fin.natAdd 1 j))) := by
        ext j μ
        change x (Fin.natAdd (1 + u.deg) j) μ =
          x (finCongr hdeg.symm (Fin.natAdd u.deg (Fin.natAdd 1 j))) μ
        refine congrArg (fun k => x k μ) (Fin.ext ?_)
        simp
        omega
      rw [hf_pt, hu_pt, hw_pt]
      ring
  induction Ψ using Finsupp.induction_linear with
  | zero => simp [borchersInner]
  | add x y hx hy => simp [map_add, borchersInner_add_left, hx, hy]
  | single u c =>
    induction Φ using Finsupp.induction_linear with
    | zero => simp [borchersInner]
    | add p q hp hq => simp [map_add, borchersInner_add_right, hp, hq]
    | single w d =>
      rw [leftFieldAct_single, leftFieldAct_single, borchersInner_single, borchersInner_single, hword]

/-- **Null-Space Invariance of Field Multiplication** (via adjoint identity + Cauchy–Schwarz):
if `toHilbert hW Ψ = 0`, then `toHilbert hW (leftFieldAct hW v f Ψ) = 0`! -/
theorem leftFieldAct_null_invariant (hW : Satisfies D W) (v : V) (f : Test 1)
    {Ψ : Borchers V} (hΨ : toHilbert hW Ψ = 0) :
    toHilbert hW (leftFieldAct hW v f Ψ) = 0 := by
  have hnorm0 : ‖toHilbert hW (leftFieldAct hW v f Ψ)‖ = 0 := by
    have hsq : ‖toHilbert hW (leftFieldAct hW v f Ψ)‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), toHilbert_inner, leftFieldAct_adjoint, ← toHilbert_inner,
        hΨ, inner_zero_left, map_zero]
    nlinarith [norm_nonneg (toHilbert hW (leftFieldAct hW v f Ψ))]
  exact norm_eq_zero.mp hnorm0

/-- **Reconstructed Smeared Quantum Field Operator `Φ(v, f)` on `wightmanDomain hW`**:
well-defined linear endomorphism of the dense Poincaré-invariant domain `wightmanDomain hW`! -/
def fieldOp (hW : Satisfies D W) (v : V) (f : Test 1) :
    wightmanDomain hW →ₗ[ℂ] wightmanDomain hW where
  toFun ψ :=
    let Ψ := Classical.choose ψ.2
    ⟨toHilbert hW (leftFieldAct hW v f Ψ), ⟨leftFieldAct hW v f Ψ, rfl⟩⟩
  map_add' ψ₁ ψ₂ := by
    apply Subtype.ext
    change toHilbert hW (leftFieldAct hW v f (Classical.choose (ψ₁ + ψ₂).2)) =
      toHilbert hW (leftFieldAct hW v f (Classical.choose ψ₁.2)) +
      toHilbert hW (leftFieldAct hW v f (Classical.choose ψ₂.2))
    rw [← map_add, ← map_add, ← sub_eq_zero, ← map_sub, ← map_sub]
    apply leftFieldAct_null_invariant hW v f
    rw [map_sub, map_add, Classical.choose_spec (ψ₁ + ψ₂).2,
      Classical.choose_spec ψ₁.2, Classical.choose_spec ψ₂.2]
    exact sub_self _
  map_smul' c ψ := by
    apply Subtype.ext
    change toHilbert hW (leftFieldAct hW v f (Classical.choose (c • ψ).2)) =
      c • toHilbert hW (leftFieldAct hW v f (Classical.choose ψ.2))
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub, ← map_sub]
    apply leftFieldAct_null_invariant hW v f
    rw [map_sub, map_smul, Classical.choose_spec (c • ψ).2, Classical.choose_spec ψ.2]
    exact sub_self _

theorem fieldOp_apply_toHilbert (hW : Satisfies D W) (v : V) (f : Test 1) (Ψ : Borchers V) :
    (fieldOp hW v f ⟨toHilbert hW Ψ, ⟨Ψ, rfl⟩⟩ : WightmanHilbert hW) =
      toHilbert hW (leftFieldAct hW v f Ψ) := by
  change toHilbert hW (leftFieldAct hW v f (Classical.choose (⟨Ψ, rfl⟩ : toHilbert hW Ψ ∈ wightmanDomain hW))) =
    toHilbert hW (leftFieldAct hW v f Ψ)
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  apply leftFieldAct_null_invariant hW v f
  rw [map_sub, Classical.choose_spec (⟨Ψ, rfl⟩ : toHilbert hW Ψ ∈ wightmanDomain hW)]
  exact sub_self _

/-- **Streater–Wightman Hermiticity (`W3`)**:
`⟪Φ(v, f) ψ, φ⟫ = ⟪ψ, Φ(v, f*) φ⟫` for ALL `ψ, φ ∈ wightmanDomain hW`! -/
theorem fieldOp_hermitian (hW : Satisfies D W) (v : V) (f : Test 1)
    (ψ φ : wightmanDomain hW) :
    inner ℂ (fieldOp hW v f ψ : WightmanHilbert hW) (φ : WightmanHilbert hW) =
      inner ℂ (ψ : WightmanHilbert hW) (fieldOp hW v (revStarTest hW f) φ : WightmanHilbert hW) := by
  rcases ψ with ⟨ψ, Ψ, rfl⟩
  rcases φ with ⟨φ, Φ, rfl⟩
  rw [fieldOp_apply_toHilbert, fieldOp_apply_toHilbert, toHilbert_inner, toHilbert_inner,
    leftFieldAct_adjoint]

/-- **Streater–Wightman Poincaré Covariance (`W1`)**:
`U(a, L) Φ(v, f) ψ = Φ(D L v, (a, L)·f) (U(a, L) ψ)` for ALL `ψ ∈ wightmanDomain hW`! -/
theorem fieldOp_poincare_covariant (hW : Satisfies D W) (a : Event) (L : lorentz)
    (v : V) (f : Test 1) (ψ : wightmanDomain hW) :
    poincareRep hW a L (fieldOp hW v f ψ : WightmanHilbert hW) =
      (fieldOp hW (D L v) (poincareTest hW a L f)
        ⟨poincareRep hW a L ψ.1, wightmanDomain_poincare_invariant hW a L ψ.2⟩ :
        WightmanHilbert hW) := by
  rcases ψ with ⟨ψ, Ψ, rfl⟩
  have hdom_eq :
      (⟨poincareRep hW a L (toHilbert hW Ψ), wightmanDomain_poincare_invariant hW a L ⟨Ψ, rfl⟩⟩ :
        wightmanDomain hW) =
      ⟨toHilbert hW (poincareAct hW a L Ψ), ⟨poincareAct hW a L Ψ, rfl⟩⟩ :=
    Subtype.ext (poincareRep_toHilbert hW a L Ψ)
  rw [hdom_eq, fieldOp_apply_toHilbert, fieldOp_apply_toHilbert, poincareRep_toHilbert]
  congr 1
  clear hdom_eq
  induction Ψ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single u c =>
    rw [leftFieldAct_single, poincareAct_single, poincareAct_single, leftFieldAct_single]
    congr 1
    unfold poincareWord leftFieldWord
    dsimp only
    congr 1
    · ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [Fin.append_left]
      · simp [Fin.append_right]
    · ext x
      rw [poincareTest_apply, tensorTest_apply, tensorTest_apply, poincareTest_apply, poincareTest_apply]

/-- Transport a Schwartz test along a propositional degree equality `p = q`. -/
def castTest {p q : ℕ} (hpq : p = q) (f : Test p) : Test q := hpq ▸ f

theorem castTest_apply {p q : ℕ} (hpq : p = q) (f : Test p) (x : Points q) :
    castTest hpq f x = f (WithLp.toLp 2 (fun i : Fin p => x (finCongr hpq i))) := by
  subst hpq
  rfl

/-- Two words whose degrees agree via `hpq : p = q` and whose fields/tests agree under
`finCongr hpq` represent the EXACT same Hilbert vector in `WightmanHilbert hW`. -/
theorem wightmanWord_congr_deg (hW : Satisfies D W) {p q : ℕ} (hpq : p = q)
    (v₁ : Fin p → V) (v₂ : Fin q → V) (f₁ : Test p) (f₂ : Test q)
    (hv : ∀ i : Fin p, v₁ i = v₂ (finCongr hpq i))
    (hf : ∀ x : Points p, f₁ x = f₂ (WithLp.toLp 2 (fun j : Fin q => x (finCongr hpq.symm j)))) :
    wightmanWord hW p v₁ f₁ = wightmanWord hW q v₂ f₂ := by
  subst hpq
  have hv' : v₁ = v₂ := funext hv
  have hf' : f₁ = f₂ := SchwartzMap.ext hf
  rw [hv', hf']

/-- Iterated product of smeared field operators applied to the vacuum:
`Φ(v₀, f₀) ⋯ Φ(v_{n-1}, f_{n-1}) Ω ∈ wightmanDomain hW` and its joint tensor test `f₀ ⊗ ⋯ ⊗ f_{n-1}`. -/
def iterTensorTest (hW : Satisfies D W) : ∀ {n : ℕ}, (Fin n → Test 1) → Test n
  | 0, _ => Schwinger.test0One
  | n + 1, f => castTest (Nat.add_comm 1 n) (tensorTest hW (f 0) (iterTensorTest hW (fun i => f i.succ)))

def iterFieldVac (hW : Satisfies D W) :
    ∀ {n : ℕ}, (Fin n → V) → (Fin n → Test 1) → wightmanDomain hW
  | 0, _, _ => ⟨wightmanVacuum hW, ⟨Finsupp.single (vacWord V) 1, rfl⟩⟩
  | _ + 1, v, f => fieldOp hW (v 0) (f 0) (iterFieldVac hW (fun i => v i.succ) (fun i => f i.succ))

theorem iterFieldVac_eq_word (hW : Satisfies D W) :
    ∀ (n : ℕ) (v : Fin n → V) (f : Fin n → Test 1),
      (iterFieldVac hW v f : WightmanHilbert hW) =
        wightmanWord hW n v (iterTensorTest hW f)
  | 0, v, f => by
    have hv : v = Fin.elim0 := funext fun i => Fin.elim0 i
    subst hv
    rfl
  | n + 1, v, f => by
    have ih := iterFieldVac_eq_word hW n (fun i => v i.succ) (fun i => f i.succ)
    change (fieldOp hW (v 0) (f 0) (iterFieldVac hW (fun i => v i.succ) (fun i => f i.succ)) :
        WightmanHilbert hW) = _
    have hsub : iterFieldVac hW (fun i => v i.succ) (fun i => f i.succ) =
        ⟨toHilbert hW (Finsupp.single ⟨n, fun i => v i.succ, iterTensorTest hW (fun i => f i.succ)⟩ 1),
          ⟨_, rfl⟩⟩ := Subtype.ext ih
    rw [hsub, fieldOp_apply_toHilbert, leftFieldAct_single]
    change wightmanWord hW (1 + n) (Fin.append (fun _ : Fin 1 => v 0) (fun i : Fin n => v i.succ))
        (tensorTest hW (f 0) (iterTensorTest hW (fun i => f i.succ))) =
      wightmanWord hW (n + 1) v (iterTensorTest hW f)
    refine wightmanWord_congr_deg hW (Nat.add_comm 1 n) _ _ _ _ ?_ ?_
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · fin_cases j
        simp only [Fin.append_left]
        rfl
      · simp only [Fin.append_right]
        congr 1
        exact Fin.ext (by simp)
    · intro x
      change tensorTest hW (f 0) (iterTensorTest hW (fun i => f i.succ)) x =
        castTest (Nat.add_comm 1 n) (tensorTest hW (f 0) (iterTensorTest hW (fun i => f i.succ))) _
      rw [castTest_apply]
      congr 1

/-- **Exact Vacuum Expectation Reproduction**:
`⟪Ω, Φ(v₀, f₀) ⋯ Φ(v_{n-1}, f_{n-1}) Ω⟫ = W_n(v; f₀ ⊗ ⋯ ⊗ f_{n-1})`! -/
theorem fieldOp_vacuum_expectation (hW : Satisfies D W)
    (n : ℕ) (v : Fin n → V) (f : Fin n → Test 1) :
    inner ℂ (wightmanVacuum hW) (iterFieldVac hW v f : WightmanHilbert hW) =
      W n v (iterTensorTest hW f) := by
  rw [iterFieldVac_eq_word, inner_vac_word]

/-- **Streater–Wightman Spacelike Microcausality (`W5`)**:
if `tsupport f` and `tsupport g` are everywhere spacelike separated
(`∀ x ∈ tsupport f, ∀ y ∈ tsupport g, q (x 0 - y 0) < 0`), then on ALL of `wightmanDomain hW`:
  `Φ(v, f) (Φ(w, g) ψ) = Φ(w, g) (Φ(v, f) ψ)`! -/
theorem fieldOp_microcausal (hW : Satisfies D W) (v w : V) (f g : Test 1)
    (hsep : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, q (x 0 - y 0) < 0)
    (ψ : wightmanDomain hW) :
    fieldOp hW v f (fieldOp hW w g ψ) = fieldOp hW w g (fieldOp hW v f ψ) := by
  rcases ψ with ⟨ψ, Ψ, rfl⟩
  apply Subtype.ext
  have hL : (fieldOp hW v f (fieldOp hW w g ⟨toHilbert hW Ψ, ⟨Ψ, rfl⟩⟩) : WightmanHilbert hW) =
      toHilbert hW (leftFieldAct hW v f (leftFieldAct hW w g Ψ)) := by
    have h1 : fieldOp hW w g ⟨toHilbert hW Ψ, ⟨Ψ, rfl⟩⟩ =
        ⟨toHilbert hW (leftFieldAct hW w g Ψ), ⟨_, rfl⟩⟩ :=
      Subtype.ext (fieldOp_apply_toHilbert hW w g Ψ)
    rw [h1, fieldOp_apply_toHilbert]
  have hR : (fieldOp hW w g (fieldOp hW v f ⟨toHilbert hW Ψ, ⟨Ψ, rfl⟩⟩) : WightmanHilbert hW) =
      toHilbert hW (leftFieldAct hW w g (leftFieldAct hW v f Ψ)) := by
    have h1 : fieldOp hW v f ⟨toHilbert hW Ψ, ⟨Ψ, rfl⟩⟩ =
        ⟨toHilbert hW (leftFieldAct hW v f Ψ), ⟨_, rfl⟩⟩ :=
      Subtype.ext (fieldOp_apply_toHilbert hW v f Ψ)
    rw [h1, fieldOp_apply_toHilbert]
  rw [hL, hR, ← sub_eq_zero, ← map_sub]
  -- Show `toHilbert hW Δ = 0` by checking `inner ℂ (toHilbert hW Φ) (toHilbert hW Δ) = 0` for all `Φ`,
  -- then specializing to `Φ = Δ`!
  set Δ : Borchers V := leftFieldAct hW v f (leftFieldAct hW w g Ψ) -
      leftFieldAct hW w g (leftFieldAct hW v f Ψ)
  have hpair : ∀ Φ : Borchers V, borchersInner hW Φ Δ = 0 := by
    intro Φ
    have hword (a b : Word V) :
        wordInner hW a (leftFieldWord hW v f (leftFieldWord hW w g b)) =
        wordInner hW a (leftFieldWord hW w g (leftFieldWord hW v f b)) := by
      unfold wordInner leftFieldWord
      dsimp only
      set m := a.deg
      set n := b.deg
      set k := m + (1 + (1 + n))
      let i0 : Fin k := ⟨m, by omega⟩
      let j0 : Fin k := ⟨m + 1, by omega⟩
      have hij : j0.val = i0.val + 1 := rfl
      let F : Test k := starTensorTest hW a.test (tensorTest hW g (tensorTest hW f b.test))
      have hsupp : ∀ x ∈ tsupport F, q (x i0 - x j0) < 0 := by
        intro x hx
        -- Project `x` to index `j0` (in `tsupport f`) and index `i0` (in `tsupport g`).
        let prG : Points k → Points 1 := fun y => WithLp.toLp 2 (fun _ : Fin 1 => y i0)
        let prF : Points k → Points 1 := fun y => WithLp.toLp 2 (fun _ : Fin 1 => y j0)
        have hcontG : Continuous prG := by
          unfold prG
          exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => (continuous_apply i0).comp (PiLp.continuous_ofLp 2 _))
        have hcontF : Continuous prF := by
          unfold prF
          exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => (continuous_apply j0).comp (PiLp.continuous_ofLp 2 _))
        have hmemG : prG x ∈ tsupport g := by
          have hsub : Function.support F ⊆ prG ⁻¹' Function.support g := by
            intro y hy
            simp only [Function.mem_support, ne_eq] at hy
            have hg0 : g (WithLp.toLp 2 (fun _ : Fin 1 => y (Fin.natAdd m (Fin.castAdd (1 + n) 0)))) ≠ 0 := by
              intro h0
              apply hy
              dsimp only [F]
              rw [starTensorTest_apply]
              unfold starTensor
              rw [tensorTest_apply]
              have harg : (WithLp.toLp 2 (fun i : Fin 1 => (WithLp.toLp 2 (fun j : Fin (1 + (1 + n)) => y (Fin.natAdd m j))) (Fin.castAdd (1 + n) i))) =
                  WithLp.toLp 2 (fun _ : Fin 1 => y (Fin.natAdd m (Fin.castAdd (1 + n) 0))) := by
                ext r μ; fin_cases r; rfl
              rw [harg, h0, zero_mul, mul_zero]
            have hidx : Fin.natAdd m (Fin.castAdd (1 + n) (0 : Fin 1)) = i0 := Fin.ext (by simp [i0])
            simpa [Function.mem_support, prG, hidx] using hg0
          exact closure_minimal (hsub.trans (Set.preimage_mono subset_closure))
            (isClosed_closure.preimage hcontG) hx
        have hmemF : prF x ∈ tsupport f := by
          have hsub : Function.support F ⊆ prF ⁻¹' Function.support f := by
            intro y hy
            simp only [Function.mem_support, ne_eq] at hy
            have hf0 : f (WithLp.toLp 2 (fun _ : Fin 1 => y (Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd n 0))))) ≠ 0 := by
              intro h0
              apply hy
              dsimp only [F]
              rw [starTensorTest_apply]
              unfold starTensor
              rw [tensorTest_apply, tensorTest_apply]
              have harg : (WithLp.toLp 2 (fun i : Fin 1 =>
                  (WithLp.toLp 2 (fun j : Fin (1 + n) =>
                    (WithLp.toLp 2 (fun r : Fin (1 + (1 + n)) => y (Fin.natAdd m r))) (Fin.natAdd 1 j))) (Fin.castAdd n i))) =
                  WithLp.toLp 2 (fun _ : Fin 1 => y (Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd n 0)))) := by
                ext r μ; fin_cases r; rfl
              rw [harg, h0, zero_mul, mul_zero, mul_zero]
            have hidx : Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd n (0 : Fin 1))) = j0 :=
              Fin.ext (by simp [j0])
            simpa [Function.mem_support, prF, hidx] using hf0
          exact closure_minimal (hsub.trans (Set.preimage_mono subset_closure))
            (isClosed_closure.preimage hcontF) hx
        have hq := hsep (prF x) hmemF (prG x) hmemG
        have hsym : q (x i0 - x j0) = q (prF x 0 - prG x 0) := by
          change Spacetime.minkowskiSq ((x i0) 0 - (x j0) 0) ((x i0) 1 - (x j0) 1)
              ((x i0) 2 - (x j0) 2) ((x i0) 3 - (x j0) 3) =
            Spacetime.minkowskiSq ((x j0) 0 - (x i0) 0) ((x j0) 1 - (x i0) 1)
              ((x j0) 2 - (x i0) 2) ((x j0) 3 - (x i0) 3)
          unfold Spacetime.minkowskiSq
          ring
        rw [hsym]
        exact hq
      obtain ⟨hswap, hhswap, hW5⟩ := hW.local_commutativity k
        (Fin.append (a.fields ∘ Fin.rev) (Fin.append (fun _ => w) (Fin.append (fun _ => v) b.fields)))
        i0 j0 hij F hsupp
      have hv_eq :
          Fin.append (a.fields ∘ Fin.rev) (Fin.append (fun _ => v) (Fin.append (fun _ => w) b.fields)) =
          (Fin.append (a.fields ∘ Fin.rev) (Fin.append (fun _ => w) (Fin.append (fun _ => v) b.fields))) ∘
            Equiv.swap i0 j0 := by
        ext r
        by_cases hr1 : r = i0
        · subst hr1
          simp only [Function.comp_apply, Equiv.swap_apply_left]
          have h1 : i0 = Fin.natAdd m (Fin.castAdd (1 + n) (0 : Fin 1)) := Fin.ext (by simp [i0])
          have h2 : j0 = Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd n (0 : Fin 1))) := Fin.ext (by simp [j0])
          conv_lhs => rw [h1, Fin.append_right, Fin.append_left]
          conv_rhs => rw [h2, Fin.append_right, Fin.append_right, Fin.append_left]
        · by_cases hr2 : r = j0
          · subst hr2
            simp only [Function.comp_apply, Equiv.swap_apply_right]
            have h1 : j0 = Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd n (0 : Fin 1))) := Fin.ext (by simp [j0])
            have h2 : i0 = Fin.natAdd m (Fin.castAdd (1 + n) (0 : Fin 1)) := Fin.ext (by simp [i0])
            conv_lhs => rw [h1, Fin.append_right, Fin.append_right, Fin.append_left]
            conv_rhs => rw [h2, Fin.append_right, Fin.append_left]
          · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hr1 hr2]
            by_cases hlt : r.val < m
            · have hrc : r = Fin.castAdd (1 + (1 + n)) ⟨r.val, hlt⟩ := Fin.ext rfl
              rw [hrc, Fin.append_left, Fin.append_left]
            · have hgt : m + 2 ≤ r.val := by
                have hne1 : r.val ≠ m := fun h => hr1 (Fin.ext h)
                have hne2 : r.val ≠ m + 1 := fun h => hr2 (Fin.ext h)
                omega
              have hrc : r = Fin.natAdd m (Fin.natAdd 1 (Fin.natAdd 1 ⟨r.val - (m + 2), by omega⟩)) :=
                Fin.ext (by simp; omega)
              rw [hrc, Fin.append_right, Fin.append_right, Fin.append_right,
                Fin.append_right, Fin.append_right, Fin.append_right]
      have hf_eq : starTensorTest hW a.test (tensorTest hW f (tensorTest hW g b.test)) = hswap := by
        ext x
        rw [hhswap x, starTensorTest_apply, starTensorTest_apply]
        unfold starTensor
        rw [tensorTest_apply, tensorTest_apply, tensorTest_apply, tensorTest_apply]
        have ha_pt :
            (WithLp.toLp 2 (fun r : Fin m => x (Fin.castAdd (1 + (1 + n)) (Fin.rev r)))) =
            WithLp.toLp 2 (fun r : Fin m =>
              (WithLp.toLp 2 (x.ofLp ∘ Equiv.swap i0 j0)) (Fin.castAdd (1 + (1 + n)) (Fin.rev r))) := by
          ext r μ
          have hne1 : Fin.castAdd (1 + (1 + n)) (Fin.rev r) ≠ i0 := by
            intro h; have := congrArg Fin.val h; simp [i0] at this; omega
          have hne2 : Fin.castAdd (1 + (1 + n)) (Fin.rev r) ≠ j0 := by
            intro h; have := congrArg Fin.val h; simp [j0] at this; omega
          simp [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        have hf_pt :
            (WithLp.toLp 2 (fun r : Fin 1 =>
              (WithLp.toLp 2 (fun t : Fin (1 + (1 + n)) => x (Fin.natAdd m t))) (Fin.castAdd (1 + n) r))) =
            WithLp.toLp 2 (fun r : Fin 1 =>
              (WithLp.toLp 2 (fun t : Fin (1 + n) =>
                (WithLp.toLp 2 (fun s : Fin (1 + (1 + n)) =>
                  (WithLp.toLp 2 (x.ofLp ∘ Equiv.swap i0 j0)) (Fin.natAdd m s))) (Fin.natAdd 1 t)))
                (Fin.castAdd n r)) := by
          ext r μ; fin_cases r
          have h1 : Fin.natAdd m (Fin.castAdd (1 + n) (0 : Fin 1)) = i0 := Fin.ext (by simp [i0])
          have h2 : Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd n (0 : Fin 1))) = j0 := Fin.ext (by simp [j0])
          change x (Fin.natAdd m (Fin.castAdd (1 + n) 0)) μ =
            x (Equiv.swap i0 j0 (Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd n 0)))) μ
          rw [h1, h2, Equiv.swap_apply_right]
        have hg_pt :
            (WithLp.toLp 2 (fun r : Fin 1 =>
              (WithLp.toLp 2 (fun t : Fin (1 + n) =>
                (WithLp.toLp 2 (fun s : Fin (1 + (1 + n)) => x (Fin.natAdd m s))) (Fin.natAdd 1 t)))
                (Fin.castAdd n r))) =
            WithLp.toLp 2 (fun r : Fin 1 =>
              (WithLp.toLp 2 (fun s : Fin (1 + (1 + n)) =>
                (WithLp.toLp 2 (x.ofLp ∘ Equiv.swap i0 j0)) (Fin.natAdd m s))) (Fin.castAdd (1 + n) r)) := by
          ext r μ; fin_cases r
          have h1 : Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd n (0 : Fin 1))) = j0 := Fin.ext (by simp [j0])
          have h2 : Fin.natAdd m (Fin.castAdd (1 + n) (0 : Fin 1)) = i0 := Fin.ext (by simp [i0])
          change x (Fin.natAdd m (Fin.natAdd 1 (Fin.castAdd n 0))) μ =
            x (Equiv.swap i0 j0 (Fin.natAdd m (Fin.castAdd (1 + n) 0))) μ
          rw [h1, h2, Equiv.swap_apply_left]
        have hb_pt :
            (WithLp.toLp 2 (fun r : Fin n =>
              (WithLp.toLp 2 (fun t : Fin (1 + n) =>
                (WithLp.toLp 2 (fun s : Fin (1 + (1 + n)) => x (Fin.natAdd m s))) (Fin.natAdd 1 t)))
                (Fin.natAdd 1 r))) =
            WithLp.toLp 2 (fun r : Fin n =>
              (WithLp.toLp 2 (fun t : Fin (1 + n) =>
                (WithLp.toLp 2 (fun s : Fin (1 + (1 + n)) =>
                  (WithLp.toLp 2 (x.ofLp ∘ Equiv.swap i0 j0)) (Fin.natAdd m s))) (Fin.natAdd 1 t)))
                (Fin.natAdd 1 r)) := by
          ext r μ
          have hne1 : Fin.natAdd m (Fin.natAdd 1 (Fin.natAdd 1 r)) ≠ i0 := by
            intro h; have := congrArg Fin.val h; simp [i0] at this
          have hne2 : Fin.natAdd m (Fin.natAdd 1 (Fin.natAdd 1 r)) ≠ j0 := by
            intro h; have := congrArg Fin.val h; simp [j0] at this
          change x (Fin.natAdd m (Fin.natAdd 1 (Fin.natAdd 1 r))) μ =
            x (Equiv.swap i0 j0 (Fin.natAdd m (Fin.natAdd 1 (Fin.natAdd 1 r)))) μ
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rw [ha_pt, hf_pt, hg_pt, hb_pt]
        ring
      rw [hv_eq, hf_eq]
      exact hW5
    have heq_in : ∀ (Φ₀ Ψ₀ : Borchers V),
        borchersInner hW Φ₀ (leftFieldAct hW v f (leftFieldAct hW w g Ψ₀)) =
        borchersInner hW Φ₀ (leftFieldAct hW w g (leftFieldAct hW v f Ψ₀)) := by
      intro Φ₀ Ψ₀
      induction Φ₀ using Finsupp.induction_linear with
      | zero => simp [borchersInner]
      | add x y hx hy => simp [borchersInner_add_left, hx, hy]
      | single a ca =>
        induction Ψ₀ using Finsupp.induction_linear with
        | zero => simp [borchersInner]
        | add p q hp hq => simp [map_add, borchersInner_add_right, hp, hq]
        | single b cb =>
          rw [leftFieldAct_single, leftFieldAct_single, leftFieldAct_single, leftFieldAct_single,
            borchersInner_single, borchersInner_single, hword]
    have hsub : borchersInner hW Φ Δ =
        borchersInner hW Φ (leftFieldAct hW v f (leftFieldAct hW w g Ψ)) -
        borchersInner hW Φ (leftFieldAct hW w g (leftFieldAct hW v f Ψ)) := by
      dsimp only [Δ]
      rw [sub_eq_add_neg, borchersInner_add_right, ← neg_one_smul ℂ, borchersInner_smul_right]
      ring
    rw [hsub, heq_in Φ Ψ, sub_self]
  have hnorm0 : ‖toHilbert hW Δ‖ = 0 := by
    have hsq : ‖toHilbert hW Δ‖ ^ 2 = 0 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), toHilbert_inner, hpair Δ, map_zero]
    nlinarith [norm_nonneg (toHilbert hW Δ)]
  exact norm_eq_zero.mp hnorm0

-- =====================================================================
-- 5.  Cluster Decomposition & Uniqueness of the Translation-Invariant Vacuum (W6)
-- =====================================================================

/-- Standard unit spacelike vector `e₁ = (0, 1, 0, 0)` with `q e₁ = -1 < 0`. -/
def unitSpacelike : Event := WithLp.toLp 2 ![0, 1, 0, 0]

theorem unitSpacelike_q_neg : q unitSpacelike < 0 := by
  unfold q unitSpacelike Spacetime.minkowskiSq
  norm_num

/-- **Weak Cluster Convergence on ALL of `WightmanHilbert hW` (from `W6`)**:
for EVERY spacelike vector `a` (`q a < 0`) and ALL vectors `ψ, φ ∈ WightmanHilbert hW`:
  `⟪ψ, U(t • a, 1) φ⟫ → ⟪ψ, Ω⟫ · ⟪Ω, φ⟫` as `t → +∞`! -/
theorem cluster_convergence (hW : Satisfies D W) {a : Event} (ha : q a < 0)
    (ψ φ : WightmanHilbert hW) :
    Tendsto (fun t : ℝ => inner ℂ ψ (poincareRep hW (t • a) 1 φ))
      atTop (nhds (inner ℂ ψ (wightmanVacuum hW) * inner ℂ (wightmanVacuum hW) φ)) := by
  -- Step 1: Prove on elementary words `(u, w)` directly from `W6`.
  have hword (u w : Word V) :
      Tendsto (fun t : ℝ => inner ℂ (toHilbert hW (Finsupp.single u 1))
          (poincareRep hW (t • a) 1 (toHilbert hW (Finsupp.single w 1))))
        atTop
        (nhds (inner ℂ (toHilbert hW (Finsupp.single u 1)) (wightmanVacuum hW) *
               inner ℂ (wightmanVacuum hW) (toHilbert hW (Finsupp.single w 1)))) := by
    obtain ⟨s, h, hs, hh, hlim⟩ := hW.cluster u.deg w.deg (u.fields ∘ Fin.rev) w.fields a ha
      (starTensorTest hW u.test w.test)
    have hlhs (t : ℝ) :
        inner ℂ (toHilbert hW (Finsupp.single u 1))
          (poincareRep hW (t • a) 1 (toHilbert hW (Finsupp.single w 1))) =
        W (u.deg + w.deg) (Fin.append (u.fields ∘ Fin.rev) w.fields)
          (SchwartzMap.compSubConstCLM ℂ (shiftLast u.deg w.deg (t • a))
            (starTensorTest hW u.test w.test)) := by
      rw [poincareRep_toHilbert, poincareAct_single, toHilbert_inner, borchersInner_single]
      simp only [map_one, one_mul]
      unfold wordInner poincareWord
      dsimp only
      have hv1 : D 1 ∘ w.fields = w.fields := by funext i; simp [map_one]
      rw [hv1]
      congr 1
      ext x
      rw [starTensorTest_apply, SchwartzMap.compSubConstCLM_apply, starTensorTest_apply]
      unfold starTensor
      rw [poincareTest_apply]
      have h1 : (WithLp.toLp 2 (fun i : Fin u.deg => x (Fin.castAdd w.deg (Fin.rev i)))) =
          WithLp.toLp 2 (fun i : Fin u.deg => (x - shiftLast u.deg w.deg (t • a)) (Fin.castAdd w.deg (Fin.rev i))) := by
        ext i μ
        change x (Fin.castAdd w.deg (Fin.rev i)) μ =
          x (Fin.castAdd w.deg (Fin.rev i)) μ - (shiftLast u.deg w.deg (t • a)) (Fin.castAdd w.deg (Fin.rev i)) μ
        simp [shiftLast, Fin.append_left]
      have h2 : (WithLp.toLp 2 (fun j : Fin w.deg => (1 : lorentz).val.symm (x (Fin.natAdd u.deg j) - t • a))) =
          WithLp.toLp 2 (fun j : Fin w.deg => (x - shiftLast u.deg w.deg (t • a)) (Fin.natAdd u.deg j)) := by
        ext j μ
        change ((1 : lorentz).val.symm (x (Fin.natAdd u.deg j) - t • a)) μ =
          (x - shiftLast u.deg w.deg (t • a)) (Fin.natAdd u.deg j) μ
        have h1symm : (1 : lorentz).val.symm (x (Fin.natAdd u.deg j) - t • a) =
            x (Fin.natAdd u.deg j) - t • a := rfl
        rw [h1symm]
        change (x (Fin.natAdd u.deg j) - t • a) μ =
          x (Fin.natAdd u.deg j) μ - (shiftLast u.deg w.deg (t • a)) (Fin.natAdd u.deg j) μ
        simp [shiftLast, Fin.append_right]
      rw [h1, h2]
    have hrhs :
        W u.deg (u.fields ∘ Fin.rev) h =
        inner ℂ (toHilbert hW (Finsupp.single u 1)) (wightmanVacuum hW) *
          inner ℂ (wightmanVacuum hW) (toHilbert hW (Finsupp.single w 1)) := by
      have hs_eq (x : Points u.deg) :
          s x = star (u.test (WithLp.toLp 2 (x.ofLp ∘ Fin.rev))) • w.test := by
        ext y
        rw [hs x y, starTensorTest_apply, smul_apply, smul_eq_mul]
        unfold starTensor
        have h1 : (WithLp.toLp 2 (fun i : Fin u.deg =>
            (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)) (Fin.castAdd w.deg (Fin.rev i)))) =
            WithLp.toLp 2 (x.ofLp ∘ Fin.rev) := by
          ext i μ; simp [Fin.append_left]
        have h2 : (WithLp.toLp 2 (fun j : Fin w.deg =>
            (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp)) (Fin.natAdd u.deg j))) = y := by
          ext j μ; simp [Fin.append_right]
        rw [h1, h2]
      have hh_eq : h = W w.deg w.fields w.test • revStarTest hW u.test := by
        ext x
        rw [hh x, hs_eq x, map_smul, smul_eq_mul, smul_apply, smul_eq_mul, revStarTest_apply]
        ring
      rw [hh_eq, map_smul, smul_eq_mul, W_revStarTest]
      have hw_in : inner ℂ (wightmanVacuum hW) (toHilbert hW (Finsupp.single w 1)) =
          W w.deg w.fields w.test := inner_vac_word hW w.deg w.fields w.test
      have hu_in : inner ℂ (toHilbert hW (Finsupp.single u 1)) (wightmanVacuum hW) =
          star (W u.deg u.fields u.test) := by
        rw [← inner_conj_symm, ← RCLike.star_def]
        congr 1
        exact inner_vac_word hW u.deg u.fields u.test
      rw [hw_in, hu_in]
      ring
    simp_rw [hlhs]
    rw [← hrhs]
    exact hlim
  -- Step 2: Extend by bilinearity to all `Ψ, Φ ∈ Borchers V`.
  have hborchers (Ψ Φ : Borchers V) :
      Tendsto (fun t : ℝ => inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (toHilbert hW Φ)))
        atTop
        (nhds (inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
               inner ℂ (wightmanVacuum hW) (toHilbert hW Φ))) := by
    induction Ψ using Finsupp.induction_linear with
    | zero =>
      simp only [map_zero, inner_zero_left, zero_mul]
      exact tendsto_const_nhds
    | add x y hx hy =>
      simp only [map_add, inner_add_left, add_mul]
      exact hx.add hy
    | single u c =>
      induction Φ using Finsupp.induction_linear with
      | zero =>
        simp only [map_zero, inner_zero_right, mul_zero]
        exact tendsto_const_nhds
      | add p q hp hq =>
        simp only [map_add, inner_add_right, mul_add]
        exact hp.add hq
      | single w d =>
        have hc : Finsupp.single u c = c • Finsupp.single u (1 : ℂ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        have hd : Finsupp.single w d = d • Finsupp.single w (1 : ℂ) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [hc, hd]
        simp_rw [map_smul, inner_smul_left, inner_smul_right]
        have hmul_lim := (hword u w).const_mul ((starRingEnd ℂ) c * d)
        have h1 : (fun t : ℝ => (starRingEnd ℂ) c * (d * inner ℂ (toHilbert hW (Finsupp.single u 1))
            (poincareRep hW (t • a) 1 (toHilbert hW (Finsupp.single w 1))))) =
          (fun t : ℝ => ((starRingEnd ℂ) c * d) * inner ℂ (toHilbert hW (Finsupp.single u 1))
            (poincareRep hW (t • a) 1 (toHilbert hW (Finsupp.single w 1)))) := by
          funext t; ring
        have h2 : (starRingEnd ℂ) c * inner ℂ (toHilbert hW (Finsupp.single u 1)) (wightmanVacuum hW) *
            (d * inner ℂ (wightmanVacuum hW) (toHilbert hW (Finsupp.single w 1))) =
          ((starRingEnd ℂ) c * d) *
            (inner ℂ (toHilbert hW (Finsupp.single u 1)) (wightmanVacuum hW) *
             inner ℂ (wightmanVacuum hW) (toHilbert hW (Finsupp.single w 1))) := by ring
        rw [h1, h2]
        exact hmul_lim
  -- Step 3: Extend by `ε/3` approximation to ALL `ψ, φ ∈ WightmanHilbert hW`
  -- using density of `wightmanDomain hW` and uniform isometry `‖U(t • a, 1)‖ = 1`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hvac1 : ‖wightmanVacuum hW‖ = 1 := wightmanVacuum_norm_one hW
  set Mψ : ℝ := ‖ψ‖ + 1
  set Mφ : ℝ := ‖φ‖ + 1
  have hMψ : 0 < Mψ := by positivity
  have hMφ : 0 < Mφ := by positivity
  set δ₁ : ℝ := min 1 (ε / (6 * Mφ))
  set δ₂ : ℝ := min 1 (ε / (6 * (Mψ + 1)))
  have hδ₁ : 0 < δ₁ := lt_min one_pos (by positivity)
  have hδ₂ : 0 < δ₂ := lt_min one_pos (by positivity)
  obtain ⟨ψ', hψ_dist, ⟨Ψ, rfl⟩⟩ := Metric.dense_iff.mp (wightmanDomain_dense hW) ψ δ₁ hδ₁
  obtain ⟨φ', hφ_dist, ⟨Φ, rfl⟩⟩ := Metric.dense_iff.mp (wightmanDomain_dense hW) φ δ₂ hδ₂
  have hψ_norm : ‖ψ - toHilbert hW Ψ‖ < δ₁ := by
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hψ_dist
  have hφ_norm : ‖φ - toHilbert hW Φ‖ < δ₂ := by
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hφ_dist
  have hΨ_le : ‖toHilbert hW Ψ‖ ≤ Mψ := by
    have h1 : ‖toHilbert hW Ψ‖ ≤ ‖ψ‖ + ‖ψ - toHilbert hW Ψ‖ := by
      have := norm_sub_le ψ (ψ - toHilbert hW Ψ)
      simpa using this
    have h2 : δ₁ ≤ 1 := min_le_left _ _
    linarith
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hborchers Ψ Φ) (ε / 3) (by positivity)
  refine ⟨T, fun t ht => ?_⟩
  have hmid : ‖inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (toHilbert hW Φ)) -
      inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
        inner ℂ (wightmanVacuum hW) (toHilbert hW Φ)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hT t ht
  have hterm1 : ‖inner ℂ (ψ - toHilbert hW Ψ) (poincareRep hW (t • a) 1 φ)‖ < ε / 6 := by
    calc
      ‖inner ℂ (ψ - toHilbert hW Ψ) (poincareRep hW (t • a) 1 φ)‖
          ≤ ‖ψ - toHilbert hW Ψ‖ * ‖poincareRep hW (t • a) 1 φ‖ := norm_inner_le_norm _ _
      _ = ‖ψ - toHilbert hW Ψ‖ * ‖φ‖ := by rw [poincareRep_norm]
      _ ≤ ‖ψ - toHilbert hW Ψ‖ * Mφ := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < δ₁ * Mφ := mul_lt_mul_of_pos_right hψ_norm hMφ
      _ ≤ (ε / (6 * Mφ)) * Mφ := mul_le_mul_of_nonneg_right (min_le_right _ _) hMφ.le
      _ = ε / 6 := by field_simp
  have hterm2 : ‖inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (φ - toHilbert hW Φ))‖ < ε / 6 := by
    calc
      ‖inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (φ - toHilbert hW Φ))‖
          ≤ ‖toHilbert hW Ψ‖ * ‖poincareRep hW (t • a) 1 (φ - toHilbert hW Φ)‖ := norm_inner_le_norm _ _
      _ = ‖toHilbert hW Ψ‖ * ‖φ - toHilbert hW Φ‖ := by rw [poincareRep_norm]
      _ ≤ (Mψ + 1) * ‖φ - toHilbert hW Φ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (Mψ + 1) * δ₂ := mul_lt_mul_of_pos_left hφ_norm (by linarith)
      _ ≤ (Mψ + 1) * (ε / (6 * (Mψ + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = ε / 6 := by field_simp
  have hterm3 : ‖inner ℂ (ψ - toHilbert hW Ψ) (wightmanVacuum hW) *
      inner ℂ (wightmanVacuum hW) φ‖ < ε / 6 := by
    rw [norm_mul]
    have hb1 : ‖inner ℂ (ψ - toHilbert hW Ψ) (wightmanVacuum hW)‖ ≤ ‖ψ - toHilbert hW Ψ‖ := by
      calc
        _ ≤ ‖ψ - toHilbert hW Ψ‖ * ‖wightmanVacuum hW‖ := norm_inner_le_norm _ _
        _ = ‖ψ - toHilbert hW Ψ‖ := by rw [hvac1, mul_one]
    have hb2 : ‖inner ℂ (wightmanVacuum hW) φ‖ ≤ Mφ := by
      calc
        _ ≤ ‖wightmanVacuum hW‖ * ‖φ‖ := norm_inner_le_norm _ _
        _ = ‖φ‖ := by rw [hvac1, one_mul]
        _ ≤ Mφ := by linarith
    calc
      ‖inner ℂ (ψ - toHilbert hW Ψ) (wightmanVacuum hW)‖ * ‖inner ℂ (wightmanVacuum hW) φ‖
          ≤ ‖ψ - toHilbert hW Ψ‖ * Mφ := mul_le_mul hb1 hb2 (norm_nonneg _) (norm_nonneg _)
      _ < δ₁ * Mφ := mul_lt_mul_of_pos_right hψ_norm hMφ
      _ ≤ (ε / (6 * Mφ)) * Mφ := mul_le_mul_of_nonneg_right (min_le_right _ _) hMφ.le
      _ = ε / 6 := by field_simp
  have hterm4 : ‖inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
      inner ℂ (wightmanVacuum hW) (φ - toHilbert hW Φ)‖ < ε / 6 := by
    rw [norm_mul]
    have hb1 : ‖inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW)‖ ≤ Mψ + 1 := by
      calc
        _ ≤ ‖toHilbert hW Ψ‖ * ‖wightmanVacuum hW‖ := norm_inner_le_norm _ _
        _ = ‖toHilbert hW Ψ‖ := by rw [hvac1, mul_one]
        _ ≤ Mψ + 1 := by linarith
    have hb2 : ‖inner ℂ (wightmanVacuum hW) (φ - toHilbert hW Φ)‖ ≤ ‖φ - toHilbert hW Φ‖ := by
      calc
        _ ≤ ‖wightmanVacuum hW‖ * ‖φ - toHilbert hW Φ‖ := norm_inner_le_norm _ _
        _ = ‖φ - toHilbert hW Φ‖ := by rw [hvac1, one_mul]
    calc
      ‖inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW)‖ *
          ‖inner ℂ (wightmanVacuum hW) (φ - toHilbert hW Φ)‖
          ≤ (Mψ + 1) * ‖φ - toHilbert hW Φ‖ := mul_le_mul hb1 hb2 (norm_nonneg _) (by linarith)
      _ < (Mψ + 1) * δ₂ := mul_lt_mul_of_pos_left hφ_norm (by linarith)
      _ ≤ (Mψ + 1) * (ε / (6 * (Mψ + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      _ = ε / 6 := by field_simp
  rw [dist_eq_norm]
  have hsplit :
      inner ℂ ψ (poincareRep hW (t • a) 1 φ) -
        inner ℂ ψ (wightmanVacuum hW) * inner ℂ (wightmanVacuum hW) φ =
      inner ℂ (ψ - toHilbert hW Ψ) (poincareRep hW (t • a) 1 φ) +
      inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (φ - toHilbert hW Φ)) +
      (inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (toHilbert hW Φ)) -
        inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
          inner ℂ (wightmanVacuum hW) (toHilbert hW Φ)) -
      inner ℂ (ψ - toHilbert hW Ψ) (wightmanVacuum hW) * inner ℂ (wightmanVacuum hW) φ -
      inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
        inner ℂ (wightmanVacuum hW) (φ - toHilbert hW Φ) := by
    simp only [inner_sub_left, inner_sub_right, map_sub]
    ring
  rw [hsplit]
  calc
    ‖_‖ ≤ ‖inner ℂ (ψ - toHilbert hW Ψ) (poincareRep hW (t • a) 1 φ) +
          inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (φ - toHilbert hW Φ)) +
          (inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (toHilbert hW Φ)) -
            inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
              inner ℂ (wightmanVacuum hW) (toHilbert hW Φ)) -
          inner ℂ (ψ - toHilbert hW Ψ) (wightmanVacuum hW) * inner ℂ (wightmanVacuum hW) φ‖ +
        ‖inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
          inner ℂ (wightmanVacuum hW) (φ - toHilbert hW Φ)‖ := norm_sub_le _ _
    _ ≤ ‖inner ℂ (ψ - toHilbert hW Ψ) (poincareRep hW (t • a) 1 φ) +
          inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (φ - toHilbert hW Φ)) +
          (inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (toHilbert hW Φ)) -
            inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
              inner ℂ (wightmanVacuum hW) (toHilbert hW Φ))‖ +
        ‖inner ℂ (ψ - toHilbert hW Ψ) (wightmanVacuum hW) * inner ℂ (wightmanVacuum hW) φ‖ +
        ‖inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
          inner ℂ (wightmanVacuum hW) (φ - toHilbert hW Φ)‖ := by
        linarith [norm_sub_le (inner ℂ (ψ - toHilbert hW Ψ) (poincareRep hW (t • a) 1 φ) +
          inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (φ - toHilbert hW Φ)) +
          (inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (toHilbert hW Φ)) -
            inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
              inner ℂ (wightmanVacuum hW) (toHilbert hW Φ)))
          (inner ℂ (ψ - toHilbert hW Ψ) (wightmanVacuum hW) * inner ℂ (wightmanVacuum hW) φ)]
    _ ≤ ‖inner ℂ (ψ - toHilbert hW Ψ) (poincareRep hW (t • a) 1 φ)‖ +
        ‖inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (φ - toHilbert hW Φ))‖ +
        ‖inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (toHilbert hW Φ)) -
          inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
            inner ℂ (wightmanVacuum hW) (toHilbert hW Φ)‖ +
        ‖inner ℂ (ψ - toHilbert hW Ψ) (wightmanVacuum hW) * inner ℂ (wightmanVacuum hW) φ‖ +
        ‖inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
          inner ℂ (wightmanVacuum hW) (φ - toHilbert hW Φ)‖ := by
        have htri1 := norm_add_le
          (inner ℂ (ψ - toHilbert hW Ψ) (poincareRep hW (t • a) 1 φ) +
            inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (φ - toHilbert hW Φ)))
          (inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (toHilbert hW Φ)) -
            inner ℂ (toHilbert hW Ψ) (wightmanVacuum hW) *
              inner ℂ (wightmanVacuum hW) (toHilbert hW Φ))
        have htri2 := norm_add_le
          (inner ℂ (ψ - toHilbert hW Ψ) (poincareRep hW (t • a) 1 φ))
          (inner ℂ (toHilbert hW Ψ) (poincareRep hW (t • a) 1 (φ - toHilbert hW Φ)))
        linarith
    _ < ε / 6 + ε / 6 + ε / 3 + ε / 6 + ε / 6 := by linarith
    _ = ε := by ring

/-- **Streater–Wightman Uniqueness of the Translation-Invariant Vacuum (`W6`)**:
every translation-invariant vector `ψ ∈ WightmanHilbert hW` (`∀ a, U(a, 1) ψ = ψ`)
lies in the 1-dimensional vacuum ray `ℂ · Ω` (`ψ = ⟪Ω, ψ⟫ • Ω`)! -/
theorem wightmanVacuum_unique (hW : Satisfies D W) {ψ : WightmanHilbert hW}
    (hinv : ∀ a : Event, poincareRep hW a 1 ψ = ψ) :
    ψ = inner ℂ (wightmanVacuum hW) ψ • wightmanVacuum hW := by
  set φ : WightmanHilbert hW := ψ - inner ℂ (wightmanVacuum hW) ψ • wightmanVacuum hW
  have hφ_inv (a : Event) : poincareRep hW a 1 φ = φ := by
    dsimp only [φ]
    rw [map_sub, map_smul, hinv a, poincareRep_vacuum]
  have hφ_orth : inner ℂ (wightmanVacuum hW) φ = 0 := by
    dsimp only [φ]
    rw [inner_sub_right, inner_smul_right]
    have h1 : inner ℂ (wightmanVacuum hW) (wightmanVacuum hW) = 1 := by
      unfold wightmanVacuum
      rw [toHilbert_inner, borchersInner_vac_norm]
    rw [h1, mul_one, sub_self]
  have hlim := cluster_convergence hW unitSpacelike_q_neg φ φ
  have hconst : (fun t : ℝ => inner ℂ φ (poincareRep hW (t • unitSpacelike) 1 φ)) =
      fun _ => inner ℂ φ φ := by
    funext t; rw [hφ_inv]
  rw [hconst, hφ_orth, mul_zero] at hlim
  have hin0 : inner ℂ φ φ = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hnorm0 : ‖φ‖ = 0 := by
    have hsq : ‖φ‖ ^ 2 = 0 := by rw [norm_sq_eq_re_inner (𝕜 := ℂ), hin0, map_zero]
    nlinarith [norm_nonneg φ]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end

end PhysicsTree.Gauge.Wightman.Reconstruction
