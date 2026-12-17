import PhysicsTree.Gauge.ClaySpecification
import PhysicsTree.Spacetime.Lorentz
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Wightman distribution tests for a multiplet of Hermitian bosonic observables

Numbering: Brennecke, *Introduction to Constructive Quantum Field Theory*, §5,
W1–W6. We call the normalized tempered input to Thm 5.1 W0. The Clay paper
does not prescribe numbers. These are predicates on ONE family, not consequences
of the structure named `WightmanYangMillsMassGap`. In particular `Satisfies`
does not by itself assert nontriviality, a gap, reconstruction, or Yang–Mills dynamics.

`V` labels real linear combinations of field components; the spacetime tests are
complex. Pullbacks and products specified by pointwise equations must exist as
Schwartz tests. The equations determine them uniquely.
-/

namespace PhysicsTree.Gauge.Wightman

open scoped SchwartzMap FourierTransform

noncomputable section

/-- Euclidean norm for the test-function topology only; causality uses `q`. -/
abbrev Event := EuclidSpacetime4
abbrev Points (n : ℕ) := PiLp 2 (fun _ : Fin n => Event)
abbrev Test (n : ℕ) := 𝓢(Points n, ℂ)

def q (x : Event) := Spacetime.minkowskiSq (x 0) (x 1) (x 2) (x 3)
def future (p : Event) : Prop := 0 ≤ p 0 ∧ 0 ≤ q p

/-- Proper orthochronous Lorentz transformations, in coordinates with time first. -/
def lorentz : Subgroup (Event ≃ₗ[ℝ] Event) where
  carrier := {L | LinearEquiv.det L = 1 ∧ (∀ x, q (L x) = q x) ∧
    ∀ x, future (L x) ↔ future x}
  one_mem' := ⟨map_one _, fun _ => rfl, fun _ => Iff.rfl⟩
  mul_mem' := by
    rintro L M ⟨hd, hq, hf⟩ ⟨hd', hq', hf'⟩
    exact ⟨by rw [map_mul, hd, hd', one_mul],
      fun x => (hq (M x)).trans (hq' x), fun x => (hf (M x)).trans (hf' x)⟩
  inv_mem' := by
    rintro L ⟨hd, hq, hf⟩
    refine ⟨by rw [map_inv, hd, inv_one], ?_, ?_⟩
    · intro x
      simpa using (hq (L.symm x)).symm
    · intro x
      simpa using (hf (L.symm x)).symm

-- On linear maps in finite dimension this is the usual matrix topology.
scoped instance : TopologicalSpace lorentz :=
  TopologicalSpace.induced (fun L : lorentz => (L.val : Event → Event)) inferInstance

/-- W0 temperedness is built into the type: continuous on joint Schwartz tests,
not a collection of numbers at points. -/
abbrev Family (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  (n : ℕ) → (Fin n → V) →ₘₗ[ℝ] (Test n →L[ℂ] ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : lorentz →* (V ≃ₗ[ℝ] V)) (W : Family V)

def W0 : Prop := ∀ f : Test 0, W 0 0 f = f 0

/-- Covariance, with `D` acting on field labels. -/
def W1 : Prop :=
  FiniteDimensional ℝ V ∧ (∀ v : V, Continuous (fun L : lorentz => D L v)) ∧
  ∀ (n : ℕ) (v : Fin n → V) (L : lorentz) (a : Event) (f : Test n),
    ∃ h : Test n, (∀ x, h x = f (WithLp.toLp 2 (fun i => L.val.symm (x i - a)))) ∧
      W n (D L ∘ v) h = W n v f

/-- Full momentum variables: total momentum zero, every ordered partial sum
in the closed forward cone. The Fourier pairing below uses the positive sign. -/
def allowedMomenta {n : ℕ} (p : Points n) : Prop :=
  (∑ i, p i) = 0 ∧ ∀ j : Fin n, future (∑ i ∈ Finset.Iic j, p i)

def W2 : Prop :=
  ∀ (n : ℕ) (v : Fin n → V) (f : Test n),
    Disjoint (tsupport f) {p | allowedMomenta p} → W n v (𝓕⁻ f) = 0

/-- Hermiticity reverses both the fields and the test variables. -/
def W3 : Prop :=
  ∀ (n : ℕ) (v : Fin n → V) (f : Test n),
    ∃ h : Test n, (∀ x, h x = star (f (WithLp.toLp 2 (x.ofLp ∘ Fin.rev)))) ∧
      W n (v ∘ Fin.rev) h = star (W n v f)

def starTensor {m n : ℕ} (f : Test m) (h : Test n) (x : Points (m + n)) : ℂ :=
  star (f (WithLp.toLp 2 (fun i => x (Fin.castAdd n (Fin.rev i))))) *
    h (WithLp.toLp 2 (fun j => x (Fin.natAdd m j)))

/-- Positivity for finite sums of arbitrary degrees including the empty word.
This is Minkowski positivity, not Euclidean reflection positivity. -/
def W4 : Prop :=
  ∀ (r : ℕ) (n : Fin r → ℕ) (v : (i : Fin r) → Fin (n i) → V)
      (f : (i : Fin r) → Test (n i)),
    ∃ k : (i j : Fin r) → Test (n i + n j),
      (∀ i j x, k i j x = starTensor (f i) (f j) x) ∧
      let z := ∑ i, ∑ j, W (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j)
      z.im = 0 ∧ 0 ≤ z.re

/-- Local commutativity at spacelike separation in an arbitrary field word. -/
def W5 : Prop :=
  ∀ (n : ℕ) (v : Fin n → V) (i j : Fin n), j.val = i.val + 1 →
    ∀ f : Test n, (∀ x ∈ tsupport f, q (x i - x j) < 0) →
      ∃ h : Test n, (∀ x, h x = f (WithLp.toLp 2 (x.ofLp ∘ Equiv.swap i j))) ∧
        W n (v ∘ Equiv.swap i j) h = W n v f

def shiftLast (m n : ℕ) (a : Event) : Points (m + n) :=
  WithLp.toLp 2 (Fin.append (fun _ : Fin m => 0) (fun _ : Fin n => a))

/-- Cluster decomposition against a joint test. The limiting tensor distribution
acts first on the last `n` variables, then on the first `m`. -/
def W6 : Prop :=
  ∀ (m n : ℕ) (v : Fin m → V) (w : Fin n → V) (a : Event), q a < 0 →
    ∀ f : Test (m + n), ∃ (s : Points m → Test n) (h : Test m),
      (∀ x y, s x y = f (WithLp.toLp 2 (Fin.append x.ofLp y.ofLp))) ∧
      (∀ x, h x = W n w (s x)) ∧
      Filter.Tendsto (fun t : ℝ => W (m + n) (Fin.append v w)
        (SchwartzMap.compSubConstCLM ℂ (shiftLast m n (t • a)) f))
        Filter.atTop (nhds (W m v h))

structure Satisfies : Prop where
  normalized : W0 W
  covariant : W1 D W
  spectrum : W2 W
  hermitian : W3 W
  positive : W4 W
  local_commutativity : W5 W
  cluster : W6 W

/-- The required identification with vectors created from a common vacuum.
The same `word` map must give *all* mixed-degree pairings. -/
def WordGram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (word : ∀ n, (Fin n → V) → Test n → H) : Prop :=
  ∀ m n (v : Fin m → V) (w : Fin n → V) (f : Test m) (h : Test n),
    ∃ k : Test (m + n), (∀ x, k x = starTensor f h x) ∧
      W (m + n) (Fin.append (v ∘ Fin.rev) w) k = inner ℂ (word m v f) (word n w h)

theorem gram_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {m : ℕ} (u : Fin m → H) :
    (∑ i, ∑ j, inner ℂ (u i) (u j)) = ((‖∑ i, u i‖ ^ 2 : ℝ) : ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (∑ i, u i)
  rw [sum_inner] at h
  simpa only [inner_sum, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using h

theorem WordGram.positive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {W : Family V} {word : ∀ n, (Fin n → V) → Test n → H} (h : WordGram W word) :
    W4 W := by
  intro r n v f
  let u (i : Fin r) := word (n i) (v i) (f i)
  choose k hk he using fun i j => h (n i) (n j) (v i) (v j) (f i) (f j)
  refine ⟨k, hk, ?_⟩
  have hsum : (∑ i, ∑ j, W (n i + n j) (Fin.append (v i ∘ Fin.rev) (v j)) (k i j)) =
      ((‖∑ i, u i‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [he] using gram_sum u
  dsimp only
  rw [hsum, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, sq_nonneg _⟩

/-- One necessary test, used to compare a proposed pairing with the hierarchy. -/
theorem W4.square {W : Family V} (h : W4 W) {n : ℕ} (v : Fin n → V) (f : Test n)
    (k : Test (n + n)) (hk : ∀ x, k x = starTensor f f x) :
    0 ≤ (W (n + n) (Fin.append (v ∘ Fin.rev) v) k).re := by
  obtain ⟨K, he, _, hp⟩ := h 1 (fun _ => n) (fun _ => v) (fun _ => f)
  have hK : K 0 0 = k := SchwartzMap.ext fun x => (he 0 0 x).trans (hk x).symm
  simpa only [Fin.sum_univ_one, hK] using hp

end

end PhysicsTree.Gauge.Wightman
