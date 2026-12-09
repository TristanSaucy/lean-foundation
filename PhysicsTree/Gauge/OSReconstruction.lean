/-
  PhysicsTree/Gauge/OSReconstruction.lean
  =======================================

  Tier 1 (Mathlib v4.36.0 — Complete Osterwalder–Schrader to Wightman Mass-Gap Reconstruction).

  Formalizes and proves (`sorry`-free, zero custom axioms) the GNS / Osterwalder–Schrader
  Hilbert-space reconstruction and mass-gap transfer theorem:
    1. Wraps `P.ObsPlus` in a dedicated structure `OSPseudoSpace P` with `@[instance_reducible]`
       `PreInnerProductSpace.Core ℂ`, `SeminormedAddCommGroup`, and `InnerProductSpace ℂ`.
    2. Completes `OSPseudoSpace P` via `OSHilbertSpace P := UniformSpace.Completion (OSPseudoSpace P)`,
       simultaneously quotienting out all zero-norm GNS null vectors and completing Cauchy sequences.
    3. Lifts the contractive Euclidean time-shift semigroup `T_t` (`t > 0`) to `T̂_t : H_phys →L[ℂ] H_phys`,
       lifts exponential clustering `Re ⟪ψ, T̂_t ψ⟫ ≤ exp(-t Δ) ‖ψ‖²` to all of `Ω^⊥ ⊂ H_phys`,
       constructs the Fukushima–Davies Dirichlet submodule `DomH ⊆ H_phys` and energy `E(ψ)`,
       and proves `Δ ‖ψ‖² ≤ E(ψ)` on `DomH ∩ Ω^⊥` (`reconstructWightman`).
-/

import PhysicsTree.Gauge.ClaySpecification
import Mathlib.Analysis.InnerProductSpace.Completion

open UniformSpace

namespace PhysicsTree.Gauge

-- =====================================================================
-- 1.  Osterwalder–Schrader Reflection-Positive Euclidean Semigroup Package
-- =====================================================================

structure OSReflectionPackage where
  ObsPlus : Type
  [addGrp : AddCommGroup ObsPlus]
  [modC : Module ℂ ObsPlus]
  vacObs : ObsPlus
  osInner : ObsPlus → ObsPlus → ℂ
  os_conj_symm : ∀ x y : ObsPlus, (starRingEnd ℂ) (osInner y x) = osInner x y
  os_re_nonneg : ∀ x : ObsPlus, 0 ≤ (osInner x x).re
  os_add_left : ∀ x y z : ObsPlus, osInner (x + y) z = osInner x z + osInner y z
  os_smul_left : ∀ (x y : ObsPlus) (c : ℂ), osInner (c • x) y = (starRingEnd ℂ) c * osInner x y
  os_vac_norm : osInner vacObs vacObs = 1
  excObs : ObsPlus
  os_exc_orthog : osInner vacObs excObs = 0
  os_exc_pos : 0 < (osInner excObs excObs).re
  shiftT : ℝ → (ObsPlus →ₗ[ℂ] ObsPlus)
  shift_vac : ∀ t : ℝ, 0 < t → shiftT t vacObs = vacObs
  shift_contractive : ∀ (t : ℝ) (x : ObsPlus), 0 < t →
    (osInner (shiftT t x) (shiftT t x)).re ≤ (osInner x x).re
  gap : ℝ
  gap_pos : 0 < gap
  os_clustering : ∀ (t : ℝ) (x : ObsPlus), 0 < t → osInner vacObs x = 0 →
    (osInner x (shiftT t x)).re ≤ Real.exp (-t * gap) * (osInner x x).re

attribute [instance] OSReflectionPackage.addGrp OSReflectionPackage.modC

/-- **OS Symmetric Semigroup Log-Convexity Step (Osterwalder–Schrader 1973)**:
    For any symmetric operator `T` (`⟪T x, y⟫ = ⟪x, T y⟫`), `‖T x‖² ≤ ‖x‖ · ‖T (T x)‖`. -/
theorem os_symmetric_semigroup_step {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗ[ℂ] H) (hsym : ∀ x y : H, inner ℂ (T x) y = inner ℂ x (T y)) (x : H) :
    ‖T x‖ ^ 2 ≤ ‖x‖ * ‖T (T x)‖ := by
  have hnorm : (‖T x‖ : ℝ) ^ 2 = RCLike.re (inner ℂ (T x) (T x)) :=
    norm_sq_eq_re_inner (𝕜 := ℂ) (T x)
  rw [hnorm, hsym x (T x)]
  exact le_trans (RCLike.re_le_norm _) (norm_inner_le_norm x (T (T x)))

/-- Dyadic exponent helper `exp2Pred k = 2^(k + 1) - 1` defined without `ℕ`-subtraction. -/
def exp2Pred : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * exp2Pred k + 1

theorem exp2Pred_succ_eq_pow (k : ℕ) : exp2Pred k + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold exp2Pred
    calc
      2 * exp2Pred n + 1 + 1 = 2 * (exp2Pred n + 1) := by ring
      _ = 2 * 2 ^ (n + 1) := by rw [ih]
      _ = 2 ^ (n + 2) := by ring

/-- **Dyadic Symmetric Semigroup Inequality (Osterwalder–Schrader 1973)**:
    For any symmetric semigroup `T_t` (`t > 0`) on a complex pre-inner-product space `H`,
    `‖T_t x‖^{2^{k+1}} ≤ ‖x‖^{2^{k+1}-1} * ‖T_{2^{k+1} t} x‖` for ALL `k : ℕ`! -/
theorem os_dyadic_pow_bound {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : ℝ → (H →ₗ[ℂ] H))
    (hsemi : ∀ (s t : ℝ) (x : H), 0 < s → 0 < t → T (s + t) x = T s (T t x))
    (hsym : ∀ (t : ℝ) (x y : H), 0 < t → inner ℂ (T t x) y = inner ℂ x (T t y))
    (x : H) :
    ∀ (k : ℕ) {t : ℝ}, 0 < t →
      ‖T t x‖ ^ (2 ^ (k + 1)) ≤
        ‖x‖ ^ (exp2Pred k) * ‖T (((2 : ℝ) ^ (k + 1)) * t) x‖ := by
  have hbase : ∀ {s : ℝ}, 0 < s → ‖T s x‖ ^ 2 ≤ ‖x‖ * ‖T (2 * s) x‖ := by
    intro s hs
    have hstep := os_symmetric_semigroup_step (T s) (hsym s · · hs) x
    have h2s : 2 * s = s + s := two_mul s
    rw [h2s, hsemi s s x hs hs]
    exact hstep
  intro k
  induction k with
  | zero =>
    intro t ht
    simpa [exp2Pred] using hbase ht
  | succ n ih =>
    intro t ht
    have h1 := ih ht
    have hsq : (‖T t x‖ ^ (2 ^ (n + 1))) ^ 2 ≤
        (‖x‖ ^ exp2Pred n * ‖T ((2 : ℝ) ^ (n + 1) * t) x‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hlhs : (‖T t x‖ ^ (2 ^ (n + 1))) ^ 2 = ‖T t x‖ ^ (2 ^ (n + 2)) := by
      rw [← pow_mul]
      ring_nf
    rw [hlhs, mul_pow, ← pow_mul, mul_comm (exp2Pred n) 2] at hsq
    set s : ℝ := (2 : ℝ) ^ (n + 1) * t
    have hs_pos : 0 < s := by positivity
    have hstep_s : ‖T s x‖ ^ 2 ≤ ‖x‖ * ‖T (2 * s) x‖ := hbase hs_pos
    have h2s_eq : 2 * s = (2 : ℝ) ^ (n + 2) * t := by
      dsimp only [s]; ring
    rw [h2s_eq] at hstep_s
    have hexp_succ : exp2Pred (n + 1) = 2 * exp2Pred n + 1 := rfl
    calc
      ‖T t x‖ ^ (2 ^ (n + 2))
          ≤ ‖x‖ ^ (2 * exp2Pred n) * ‖T s x‖ ^ 2 := hsq
      _ ≤ ‖x‖ ^ (2 * exp2Pred n) * (‖x‖ * ‖T ((2 : ℝ) ^ (n + 2) * t) x‖) :=
            mul_le_mul_of_nonneg_left hstep_s (by positivity)
      _ = ‖x‖ ^ exp2Pred (n + 1) * ‖T ((2 : ℝ) ^ (n + 2) * t) x‖ := by
            rw [hexp_succ, pow_succ]
            ring

/-- Elementary Bernoulli bound `1 + n * δ ≤ (1 + δ)^n` for `0 ≤ δ`. -/
private theorem bernoulli_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hprod : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexpand : 1 + ((k + 1 : ℕ) : ℝ) * δ ≤ (1 + (k : ℝ) * δ) * (1 + δ) := by
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg δ)]
    exact le_trans hexpand hprod

private theorem succ_le_two_pow_succ (k : ℕ) : k + 1 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
    calc
      n + 2 = (n + 1) + 1 := rfl
      _ ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := Nat.add_le_add ih h1
      _ = 2 ^ (n + 2) := by ring

/-- **Theorem FC-2 — Osterwalder–Schrader Lemma 4.1 (`os_iterated_power_contraction`)**:
    On ANY complex pre-inner-product space `H`, if a semigroup `T_t` (`t > 0`) is symmetric
    and uniformly bounded along forward orbits (`‖T_s x‖ ≤ M`), then **`‖T_t x‖ ≤ ‖x‖`**
    for ALL `t > 0`! -/
theorem os_iterated_power_contraction {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : ℝ → (H →ₗ[ℂ] H))
    (hsemi : ∀ (s t : ℝ) (x : H), 0 < s → 0 < t → T (s + t) x = T s (T t x))
    (hsym : ∀ (t : ℝ) (x y : H), 0 < t → inner ℂ (T t x) y = inner ℂ x (T t y))
    (x : H) {M : ℝ} (_hM_nonneg : 0 ≤ M) (hbdd : ∀ s : ℝ, 0 < s → ‖T s x‖ ≤ M)
    {t : ℝ} (ht : 0 < t) :
    ‖T t x‖ ≤ ‖x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx_pos
  · -- Zero-norm GNS null vector `‖x‖ = 0` stays zero-norm!
    have h0 := os_dyadic_pow_bound T hsemi hsym x 0 ht
    rw [← hx0] at h0 ⊢
    simp only [exp2Pred, pow_one, zero_mul] at h0
    have hle0 : ‖T t x‖ ^ 2 ≤ 0 := h0
    nlinarith [norm_nonneg (T t x)]
  · -- Suppose for contradiction `‖x‖ < ‖T t x‖`
    by_contra hgt
    have hlt : ‖x‖ < ‖T t x‖ := lt_of_not_ge hgt
    set r : ℝ := ‖T t x‖ / ‖x‖
    set δ : ℝ := r - 1
    have hr_gt1 : 1 < r := (one_lt_div hx_pos).mpr hlt
    have hδ_pos : 0 < δ := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((M / ‖x‖) / δ)
    have hdyad := os_dyadic_pow_bound T hsemi hsym x k ht
    have hs_pos : 0 < (2 : ℝ) ^ (k + 1) * t := by positivity
    have hTs_le : ‖T ((2 : ℝ) ^ (k + 1) * t) x‖ ≤ M := hbdd _ hs_pos
    have hmul_x : ‖x‖ * ‖T t x‖ ^ (2 ^ (k + 1)) ≤ ‖x‖ ^ (2 ^ (k + 1)) * M := by
      calc
        ‖x‖ * ‖T t x‖ ^ (2 ^ (k + 1))
            ≤ ‖x‖ * (‖x‖ ^ exp2Pred k * ‖T ((2 : ℝ) ^ (k + 1) * t) x‖) :=
              mul_le_mul_of_nonneg_left hdyad (le_of_lt hx_pos)
        _ ≤ ‖x‖ * (‖x‖ ^ exp2Pred k * M) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hTs_le (by positivity))
                (le_of_lt hx_pos)
        _ = (‖x‖ ^ exp2Pred k * ‖x‖) * M := by ring
        _ = ‖x‖ ^ (exp2Pred k + 1) * M := by rw [← pow_succ]
        _ = ‖x‖ ^ (2 ^ (k + 1)) * M := by rw [exp2Pred_succ_eq_pow k]
    have hxpow_pos : 0 < ‖x‖ ^ (2 ^ (k + 1)) := pow_pos hx_pos _
    have hr_pow_le : r ^ (2 ^ (k + 1)) ≤ M / ‖x‖ := by
      have hr_def : r ^ (2 ^ (k + 1)) = ‖T t x‖ ^ (2 ^ (k + 1)) / ‖x‖ ^ (2 ^ (k + 1)) :=
        div_pow ‖T t x‖ ‖x‖ (2 ^ (k + 1))
      rw [hr_def, div_le_div_iff₀ hxpow_pos hx_pos]
      linarith
    have hr_eq : r = 1 + δ := by dsimp only [δ]; ring
    have hbern : 1 + ((k + 1 : ℕ) : ℝ) * δ ≤ r ^ (2 ^ (k + 1)) := by
      have hb := bernoulli_nonneg (le_of_lt hδ_pos) (2 ^ (k + 1))
      rw [← hr_eq] at hb
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast succ_le_two_pow_succ k
      nlinarith
    have hk_gt : M / ‖x‖ < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
    have hcontra : M / ‖x‖ < 1 + ((k + 1 : ℕ) : ℝ) * δ := by
      push_cast
      linarith
    linarith

-- =====================================================================
-- 2.  GNS Pre-Hilbert Wrapper `OSPseudoSpace` & Completion `OSHilbertSpace`
-- =====================================================================

/-- 1-field wrapper around `P.ObsPlus` preventing accidental definitional unfolding to `P.ObsPlus`. -/
@[ext]
structure OSPseudoSpace (P : OSReflectionPackage) where
  val : P.ObsPlus

namespace OSPseudoSpace

variable (P : OSReflectionPackage)

instance instZero : Zero (OSPseudoSpace P) := ⟨⟨0⟩⟩
instance instAdd : Add (OSPseudoSpace P) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance instNeg : Neg (OSPseudoSpace P) := ⟨fun x => ⟨-x.val⟩⟩
instance instSub : Sub (OSPseudoSpace P) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance instSMulNat : SMul ℕ (OSPseudoSpace P) := ⟨fun n x => ⟨n • x.val⟩⟩
instance instSMulInt : SMul ℤ (OSPseudoSpace P) := ⟨fun n x => ⟨n • x.val⟩⟩
instance instSMulC : SMul ℂ (OSPseudoSpace P) := ⟨fun c x => ⟨c • x.val⟩⟩

instance instAddCommGroup : AddCommGroup (OSPseudoSpace P) where
  add_assoc a b c := by ext; exact add_assoc a.val b.val c.val
  zero_add a := by ext; exact zero_add a.val
  add_zero a := by ext; exact add_zero a.val
  nsmul n a := n • a
  nsmul_zero a := by ext; exact zero_nsmul a.val
  nsmul_succ n a := by ext; exact succ_nsmul a.val n
  zsmul n a := n • a
  zsmul_zero' a := by ext; exact zero_zsmul a.val
  zsmul_succ' n a := by ext; exact SubNegMonoid.zsmul_succ' n a.val
  zsmul_neg' n a := by ext; exact SubNegMonoid.zsmul_neg' n a.val
  neg_add_cancel a := by ext; exact neg_add_cancel a.val
  add_comm a b := by ext; exact add_comm a.val b.val
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg a.val b.val

instance instModule : Module ℂ (OSPseudoSpace P) where
  one_smul a := by ext; exact one_smul ℂ a.val
  mul_smul c d a := by ext; exact mul_smul c d a.val
  smul_zero c := by ext; exact smul_zero c
  smul_add c a b := by ext; exact smul_add c a.val b.val
  add_smul c d a := by ext; exact add_smul c d a.val
  zero_smul a := by ext; exact zero_smul ℂ a.val

@[instance_reducible]
def preInnerCore : PreInnerProductSpace.Core ℂ (OSPseudoSpace P) where
  inner x y := P.osInner x.val y.val
  conj_inner_symm x y := P.os_conj_symm x.val y.val
  re_inner_nonneg x := P.os_re_nonneg x.val
  add_left x y z := P.os_add_left x.val y.val z.val
  smul_left x y c := P.os_smul_left x.val y.val c

@[instance_reducible]
noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup (OSPseudoSpace P) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (OSPseudoSpace P) _ _ _ (preInnerCore P)

@[instance_reducible]
noncomputable instance instInnerProductSpace : InnerProductSpace ℂ (OSPseudoSpace P) :=
  InnerProductSpace.ofCore (preInnerCore P)

theorem inner_def (x y : OSPseudoSpace P) :
    inner ℂ x y = P.osInner x.val y.val := rfl

theorem norm_sq_eq (x : OSPseudoSpace P) :
    ‖x‖ ^ 2 = (P.osInner x.val x.val).re :=
  norm_sq_eq_re_inner (𝕜 := ℂ) x

def shiftLM (t : ℝ) : OSPseudoSpace P →ₗ[ℂ] OSPseudoSpace P where
  toFun x := ⟨P.shiftT t x.val⟩
  map_add' x y := by ext; exact (P.shiftT t).map_add x.val y.val
  map_smul' c x := by ext; exact (P.shiftT t).map_smul c x.val

end OSPseudoSpace

/-- **Reconstructed Physical Wightman Hilbert Space (`H_phys`)**:
    Hausdorff uniform completion of `OSPseudoSpace P`. -/
abbrev OSHilbertSpace (P : OSReflectionPackage) : Type :=
  Completion (OSPseudoSpace P)

namespace OSReconstruction

variable (P : OSReflectionPackage)

noncomputable def physVacuum : OSHilbertSpace P :=
  ((⟨P.vacObs⟩ : OSPseudoSpace P) : OSHilbertSpace P)

theorem physVacuum_norm_one : ‖physVacuum P‖ = 1 := by
  unfold physVacuum
  rw [Completion.norm_coe]
  have hsq : ‖(⟨P.vacObs⟩ : OSPseudoSpace P)‖ ^ 2 = 1 := by
    rw [OSPseudoSpace.norm_sq_eq, P.os_vac_norm, Complex.one_re]
  have hle1 : ‖(⟨P.vacObs⟩ : OSPseudoSpace P)‖ ≤ 1 := by
    have habs : |‖(⟨P.vacObs⟩ : OSPseudoSpace P)‖| ≤ |1| := sq_le_sq.mp (by linarith)
    simpa [abs_of_nonneg (norm_nonneg _)] using habs
  have hge1 : 1 ≤ ‖(⟨P.vacObs⟩ : OSPseudoSpace P)‖ := by
    have habs : |(1 : ℝ)| ≤ |‖(⟨P.vacObs⟩ : OSPseudoSpace P)‖| := sq_le_sq.mp (by linarith)
    simpa [abs_of_nonneg (norm_nonneg _)] using habs
  exact le_antisymm hle1 hge1

noncomputable def physExcited : OSHilbertSpace P :=
  ((⟨P.excObs⟩ : OSPseudoSpace P) : OSHilbertSpace P)

theorem physExcited_orthog_and_nonzero :
    inner ℂ (physVacuum P) (physExcited P) = 0 ∧ physExcited P ≠ 0 := by
  unfold physVacuum physExcited
  rw [Completion.inner_coe, OSPseudoSpace.inner_def, P.os_exc_orthog]
  refine ⟨rfl, ?_⟩
  intro hzero
  have hnorm : ‖((⟨P.excObs⟩ : OSPseudoSpace P) : OSHilbertSpace P)‖ = 0 := by
    rw [hzero, norm_zero]
  rw [Completion.norm_coe] at hnorm
  have hsq : (P.osInner P.excObs P.excObs).re = 0 := by
    have h := OSPseudoSpace.norm_sq_eq P ⟨P.excObs⟩
    dsimp at h
    rw [← h, hnorm]
    ring
  linarith [P.os_exc_pos]

-- =====================================================================
-- 3.  Continuous Lift of the Contractive Euclidean Semigroup `T̂_t`
-- =====================================================================

noncomputable def pseudoShiftCLM (t : ℝ) (ht : 0 < t) :
    OSPseudoSpace P →L[ℂ] OSPseudoSpace P :=
  LinearMap.mkContinuous (OSPseudoSpace.shiftLM P t) 1 fun x => by
    rw [one_mul]
    have hsq : ‖OSPseudoSpace.shiftLM P t x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [OSPseudoSpace.norm_sq_eq, OSPseudoSpace.norm_sq_eq]
      exact P.shift_contractive t x.val ht
    have habs : |‖OSPseudoSpace.shiftLM P t x‖| ≤ |‖x‖| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

noncomputable def physShift (t : ℝ) (ht : 0 < t) :
    OSHilbertSpace P →L[ℂ] OSHilbertSpace P :=
  (pseudoShiftCLM P t ht).completion

theorem physShift_coe (t : ℝ) (ht : 0 < t) (x : OSPseudoSpace P) :
    physShift P t ht (x : OSHilbertSpace P) =
      ((OSPseudoSpace.shiftLM P t x) : OSHilbertSpace P) := by
  unfold physShift
  exact ContinuousLinearMap.completion_apply_coe (pseudoShiftCLM P t ht) x

theorem physShift_vacuum (t : ℝ) (ht : 0 < t) :
    physShift P t ht (physVacuum P) = physVacuum P := by
  unfold physVacuum
  rw [physShift_coe]
  congr 1
  ext
  exact P.shift_vac t ht

theorem physShift_norm_le (t : ℝ) (ht : 0 < t) (ψ : OSHilbertSpace P) :
    ‖physShift P t ht ψ‖ ≤ ‖ψ‖ := by
  have hclosed : IsClosed { z : OSHilbertSpace P | ‖physShift P t ht z‖ ≤ ‖z‖ } :=
    isClosed_le (continuous_norm.comp (physShift P t ht).continuous) continuous_norm
  refine Completion.induction_on ψ hclosed fun x => ?_
  rw [physShift_coe, Completion.norm_coe, Completion.norm_coe]
  have h1 : ‖pseudoShiftCLM P t ht x‖ ≤ 1 * ‖x‖ :=
    (pseudoShiftCLM P t ht).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ zero_le_one _) x
  rw [one_mul] at h1
  exact h1

-- =====================================================================
-- 4.  Vacuum-Orthogonal Projector & Lifted Exponential Clustering on `H_phys`
-- =====================================================================

noncomputable def projVacOrthog (ψ : OSHilbertSpace P) : OSHilbertSpace P :=
  ψ - (inner ℂ (physVacuum P) ψ) • (physVacuum P)

noncomputable def pseudoProjVacOrthog (x : OSPseudoSpace P) : OSPseudoSpace P :=
  x - (P.osInner P.vacObs x.val) • ⟨P.vacObs⟩

theorem projVacOrthog_coe (x : OSPseudoSpace P) :
    projVacOrthog P (x : OSHilbertSpace P) =
      (pseudoProjVacOrthog P x : OSHilbertSpace P) := by
  unfold projVacOrthog physVacuum pseudoProjVacOrthog
  rw [Completion.inner_coe, OSPseudoSpace.inner_def, Completion.coe_sub, Completion.coe_smul]

theorem pseudo_orthog_sub_vac (x : OSPseudoSpace P) :
    P.osInner P.vacObs (pseudoProjVacOrthog P x).val = 0 := by
  unfold pseudoProjVacOrthog
  have hinner_zero : inner ℂ (⟨P.vacObs⟩ : OSPseudoSpace P)
      (x - (inner ℂ (⟨P.vacObs⟩ : OSPseudoSpace P) x) • (⟨P.vacObs⟩ : OSPseudoSpace P)) = 0 := by
    rw [inner_sub_right, inner_smul_right, OSPseudoSpace.inner_def P ⟨P.vacObs⟩ ⟨P.vacObs⟩,
        P.os_vac_norm, mul_one, sub_self]
  exact hinner_zero

theorem physShift_clustering_on_orthog (t : ℝ) (ht : 0 < t) :
    ∀ ψ : OSHilbertSpace P, inner ℂ (physVacuum P) ψ = 0 →
      (inner ℂ ψ (physShift P t ht ψ)).re ≤ Real.exp (-t * P.gap) * ‖ψ‖ ^ 2 := by
  have hall : ∀ ψ : OSHilbertSpace P,
      (inner ℂ (projVacOrthog P ψ) (physShift P t ht (projVacOrthog P ψ))).re ≤
        Real.exp (-t * P.gap) * ‖projVacOrthog P ψ‖ ^ 2 := by
    intro ψ
    have hcont_in : Continuous (fun z : OSHilbertSpace P => inner ℂ (physVacuum P) z) :=
      Completion.Continuous.inner (𝕜 := ℂ) (E := OSPseudoSpace P) continuous_const continuous_id
    have hcont_proj : Continuous (projVacOrthog P) :=
      continuous_id.sub (hcont_in.smul continuous_const)
    have hcont_lhs : Continuous (fun z : OSHilbertSpace P =>
        (inner ℂ (projVacOrthog P z) (physShift P t ht (projVacOrthog P z))).re) :=
      Complex.continuous_re.comp
        (Completion.Continuous.inner (𝕜 := ℂ) (E := OSPseudoSpace P)
          hcont_proj ((physShift P t ht).continuous.comp hcont_proj))
    have hcont_rhs : Continuous (fun z : OSHilbertSpace P =>
        Real.exp (-t * P.gap) * ‖projVacOrthog P z‖ ^ 2) :=
      continuous_const.mul ((continuous_norm.comp hcont_proj).pow 2)
    refine Completion.induction_on ψ (isClosed_le hcont_lhs hcont_rhs) fun x => ?_
    rw [projVacOrthog_coe, physShift_coe, Completion.inner_coe, Completion.norm_coe,
        OSPseudoSpace.inner_def, OSPseudoSpace.norm_sq_eq]
    exact P.os_clustering t _ ht (pseudo_orthog_sub_vac P x)
  intro ψ horth
  have hproj : projVacOrthog P ψ = ψ := by
    unfold projVacOrthog
    rw [horth, zero_smul, sub_zero]
  simpa [hproj] using hall ψ

-- =====================================================================
-- 5.  Fukushima–Davies Semigroup Dirichlet Form & Wightman Mass Gap
-- =====================================================================

noncomputable def dirichletNum (t : ℝ) (ht : 0 < t) (ψ : OSHilbertSpace P) : ℝ :=
  ‖ψ‖ ^ 2 - (inner ℂ ψ (physShift P t ht ψ)).re

theorem dirichletNum_nonneg (t : ℝ) (ht : 0 < t) (ψ : OSHilbertSpace P) :
    0 ≤ dirichletNum P t ht ψ := by
  unfold dirichletNum
  have hre : (inner ℂ ψ (physShift P t ht ψ)).re ≤ ‖inner ℂ ψ (physShift P t ht ψ)‖ :=
    Complex.re_le_norm _
  have hcs : ‖inner ℂ ψ (physShift P t ht ψ)‖ ≤ ‖ψ‖ * ‖physShift P t ht ψ‖ :=
    norm_inner_le_norm ψ (physShift P t ht ψ)
  have hcon : ‖physShift P t ht ψ‖ ≤ ‖ψ‖ := physShift_norm_le P t ht ψ
  have hmul : ‖ψ‖ * ‖physShift P t ht ψ‖ ≤ ‖ψ‖ ^ 2 := by
    calc
      ‖ψ‖ * ‖physShift P t ht ψ‖ ≤ ‖ψ‖ * ‖ψ‖ := mul_le_mul_of_nonneg_left hcon (norm_nonneg ψ)
      _ = ‖ψ‖ ^ 2 := (sq ‖ψ‖).symm
  linarith

theorem dirichletNum_add_le (t : ℝ) (ht : 0 < t) (ψ₁ ψ₂ : OSHilbertSpace P) :
    dirichletNum P t ht (ψ₁ + ψ₂) ≤ 2 * dirichletNum P t ht ψ₁ + 2 * dirichletNum P t ht ψ₂ := by
  have hsub_nonneg : 0 ≤ dirichletNum P t ht (ψ₁ - ψ₂) := dirichletNum_nonneg P t ht (ψ₁ - ψ₂)
  have hpar_norm : ‖ψ₁ + ψ₂‖ ^ 2 + ‖ψ₁ - ψ₂‖ ^ 2 = 2 * ‖ψ₁‖ ^ 2 + 2 * ‖ψ₂‖ ^ 2 := by
    have h := parallelogram_law_with_norm (𝕜 := ℂ) ψ₁ ψ₂
    linarith
  have hpar_inner :
      inner ℂ (ψ₁ + ψ₂) (physShift P t ht (ψ₁ + ψ₂)) +
        inner ℂ (ψ₁ - ψ₂) (physShift P t ht (ψ₁ - ψ₂)) =
      2 * inner ℂ ψ₁ (physShift P t ht ψ₁) + 2 * inner ℂ ψ₂ (physShift P t ht ψ₂) := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have hpar_re := congrArg Complex.re hpar_inner
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hpar_re
  unfold dirichletNum at hsub_nonneg ⊢
  linarith

theorem dirichletNum_smul (t : ℝ) (ht : 0 < t) (c : ℂ) (ψ : OSHilbertSpace P) :
    dirichletNum P t ht (c • ψ) = ‖c‖ ^ 2 * dirichletNum P t ht ψ := by
  unfold dirichletNum
  rw [norm_smul, mul_pow, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  have hre : (((‖c‖ : ℂ) ^ 2 * inner ℂ ψ (physShift P t ht ψ))).re =
      ‖c‖ ^ 2 * (inner ℂ ψ (physShift P t ht ψ)).re := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [hre]
  ring

noncomputable def dirichletDom : Submodule ℂ (OSHilbertSpace P) where
  carrier := { ψ : OSHilbertSpace P |
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ) (ht : 0 < t), dirichletNum P t ht ψ / t ≤ M }
  zero_mem' := by
    refine ⟨0, le_rfl, fun t ht => ?_⟩
    unfold dirichletNum
    rw [norm_zero, map_zero, inner_zero_left, Complex.zero_re]
    norm_num
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨M₁, hM₁, h₁⟩ ⟨M₂, hM₂, h₂⟩
    refine ⟨2 * M₁ + 2 * M₂, by positivity, fun t ht => ?_⟩
    have hnum := dirichletNum_add_le P t ht ψ₁ ψ₂
    have hdiv : dirichletNum P t ht (ψ₁ + ψ₂) / t ≤
        (2 * dirichletNum P t ht ψ₁ + 2 * dirichletNum P t ht ψ₂) / t :=
      div_le_div_of_nonneg_right hnum (le_of_lt ht)
    have hsplit : (2 * dirichletNum P t ht ψ₁ + 2 * dirichletNum P t ht ψ₂) / t =
        2 * (dirichletNum P t ht ψ₁ / t) + 2 * (dirichletNum P t ht ψ₂ / t) := by ring
    linarith [h₁ t ht, h₂ t ht]
  smul_mem' := by
    rintro c ψ ⟨M, hM, h⟩
    refine ⟨‖c‖ ^ 2 * M, by positivity, fun t ht => ?_⟩
    rw [dirichletNum_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h t ht) (sq_nonneg ‖c‖)

private theorem dirichletNum_vacuum_zero (t : ℝ) (ht : 0 < t) :
    dirichletNum P t ht (physVacuum P) = 0 := by
  unfold dirichletNum
  rw [physShift_vacuum P t ht]
  have hself : (inner ℂ (physVacuum P) (physVacuum P)).re = ‖physVacuum P‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (physVacuum P)).symm
  linarith

theorem physVacuum_mem_dom : physVacuum P ∈ dirichletDom P := by
  refine ⟨0, le_rfl, fun t ht => ?_⟩
  rw [dirichletNum_vacuum_zero P t ht, zero_div]

def dirichletQuotSet (ψ : OSHilbertSpace P) : Set ℝ :=
  { r : ℝ | ∃ (t : ℝ) (ht : 0 < t), r = dirichletNum P t ht ψ / t }

theorem dirichletQuotSet_nonempty (ψ : OSHilbertSpace P) :
    (dirichletQuotSet P ψ).Nonempty :=
  ⟨dirichletNum P 1 zero_lt_one ψ / 1, 1, zero_lt_one, rfl⟩

theorem dirichletQuotSet_bddAbove (ψ : dirichletDom P) :
    BddAbove (dirichletQuotSet P ψ.1) := by
  rcases ψ.2 with ⟨M, _, hM⟩
  refine ⟨M, ?_⟩
  rintro r ⟨t, ht, rfl⟩
  exact hM t ht

noncomputable def dirichletEnergy (ψ : dirichletDom P) : ℝ :=
  sSup (dirichletQuotSet P ψ.1)

theorem dirichletEnergy_vacuum :
    dirichletEnergy P ⟨physVacuum P, physVacuum_mem_dom P⟩ = 0 := by
  unfold dirichletEnergy
  apply le_antisymm
  · apply csSup_le (dirichletQuotSet_nonempty P _)
    rintro r ⟨t, ht, rfl⟩
    show dirichletNum P t ht (physVacuum P) / t ≤ 0
    rw [dirichletNum_vacuum_zero P t ht, zero_div]
  · apply le_csSup (dirichletQuotSet_bddAbove P ⟨physVacuum P, physVacuum_mem_dom P⟩)
    refine ⟨1, zero_lt_one, ?_⟩
    show 0 = dirichletNum P 1 zero_lt_one (physVacuum P) / 1
    rw [dirichletNum_vacuum_zero P 1 zero_lt_one, zero_div]

theorem dirichletEnergy_nonneg (ψ : dirichletDom P) :
    0 ≤ dirichletEnergy P ψ := by
  have h1 : 0 ≤ dirichletNum P 1 zero_lt_one ψ.1 / 1 :=
    div_nonneg (dirichletNum_nonneg P 1 zero_lt_one ψ.1) zero_le_one
  exact le_trans h1 (le_csSup (dirichletQuotSet_bddAbove P ψ) ⟨1, zero_lt_one, rfl⟩)

theorem dirichletEnergy_mass_gap (ψ : dirichletDom P)
    (horth : inner ℂ (physVacuum P) ψ.1 = 0) :
    P.gap * ‖ψ.1‖ ^ 2 ≤ dirichletEnergy P ψ := by
  have hE_nonneg : 0 ≤ dirichletEnergy P ψ := dirichletEnergy_nonneg P ψ
  have hbound_all_t : ∀ (t : ℝ), 0 < t →
      (P.gap / (1 + t * P.gap)) * ‖ψ.1‖ ^ 2 ≤ dirichletEnergy P ψ := by
    intro t ht
    have hclus := physShift_clustering_on_orthog P t ht ψ.1 horth
    have hpos_1tg : 0 < 1 + t * P.gap := by nlinarith [P.gap_pos]
    have hexp_ge : 1 + t * P.gap ≤ Real.exp (t * P.gap) := by
      linarith [Real.add_one_le_exp (t * P.gap)]
    have hexp_inv : Real.exp (-t * P.gap) ≤ 1 / (1 + t * P.gap) := by
      have hneg : Real.exp (-t * P.gap) = (Real.exp (t * P.gap))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [hneg, one_div]
      exact inv_anti₀ hpos_1tg hexp_ge
    have h1_sub : (t * P.gap) / (1 + t * P.gap) ≤ 1 - Real.exp (-t * P.gap) := by
      have hident : 1 - 1 / (1 + t * P.gap) = (t * P.gap) / (1 + t * P.gap) := by
        field_simp
        ring
      linarith
    have hnum_ge : ((t * P.gap) / (1 + t * P.gap)) * ‖ψ.1‖ ^ 2 ≤ dirichletNum P t ht ψ.1 := by
      unfold dirichletNum
      have hstep1 : (1 - Real.exp (-t * P.gap)) * ‖ψ.1‖ ^ 2 ≤
          ‖ψ.1‖ ^ 2 - (inner ℂ ψ.1 (physShift P t ht ψ.1)).re := by
        nlinarith
      exact le_trans (mul_le_mul_of_nonneg_right h1_sub (sq_nonneg ‖ψ.1‖)) hstep1
    have hquot_ge : (P.gap / (1 + t * P.gap)) * ‖ψ.1‖ ^ 2 ≤ dirichletNum P t ht ψ.1 / t := by
      have hdiv := div_le_div_of_nonneg_right hnum_ge (le_of_lt ht)
      have hsimp : (((t * P.gap) / (1 + t * P.gap)) * ‖ψ.1‖ ^ 2) / t =
          (P.gap / (1 + t * P.gap)) * ‖ψ.1‖ ^ 2 := by
        have ht0 : t ≠ 0 := ne_of_gt ht
        field_simp
      rwa [hsimp] at hdiv
    exact le_trans hquot_ge (le_csSup (dirichletQuotSet_bddAbove P ψ) ⟨t, ht, rfl⟩)
  by_contra hlt
  have hlt' : dirichletEnergy P ψ < P.gap * ‖ψ.1‖ ^ 2 := lt_of_not_ge hlt
  set E := dirichletEnergy P ψ
  set ε := P.gap * ‖ψ.1‖ ^ 2 - E
  have hε_pos : 0 < ε := by linarith
  let t₀ : ℝ := ε / (2 * P.gap * (E + 1))
  have ht₀_pos : 0 < t₀ := by
    have hden : 0 < 2 * P.gap * (E + 1) := by nlinarith [P.gap_pos, hE_nonneg]
    exact div_pos hε_pos hden
  have h1t₀_pos : 0 < 1 + t₀ * P.gap := by nlinarith [P.gap_pos]
  have hb := hbound_all_t t₀ ht₀_pos
  have hmul : P.gap * ‖ψ.1‖ ^ 2 ≤ E * (1 + t₀ * P.gap) := by
    have h1 : (P.gap * ‖ψ.1‖ ^ 2) / (1 + t₀ * P.gap) ≤ E := by
      convert hb using 1
      ring
    exact (div_le_iff₀ h1t₀_pos).mp h1
  have hEt₀ : E * (t₀ * P.gap) ≤ ε / 2 := by
    have hgp : P.gap ≠ 0 := ne_of_gt P.gap_pos
    have hEp1 : 0 < E + 1 := by linarith
    have hrew : E * (t₀ * P.gap) = (ε * E) / (2 * (E + 1)) := by
      unfold t₀
      field_simp
    rw [hrew, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  linarith

/-- **Main Osterwalder–Schrader to Wightman Mass-Gap Reconstruction Theorem (`sorry`-free!)**. -/
noncomputable def reconstructWightman (g : PhysicsTree.Core.CartanFamily)
    (P : OSReflectionPackage) : WightmanYangMillsMassGap g where
  H_phys := OSHilbertSpace P
  vacuum := physVacuum P
  vacuum_unit := physVacuum_norm_one P
  excited_exists := ⟨physExcited P, (physExcited_orthog_and_nonzero P).1,
                     (physExcited_orthog_and_nonzero P).2⟩
  DomH := dirichletDom P
  vacuum_mem_dom := physVacuum_mem_dom P
  energyExpectation := dirichletEnergy P
  vacuum_zero_energy := dirichletEnergy_vacuum P
  energy_nonneg := dirichletEnergy_nonneg P
  massGap := P.gap
  massGap_pos := P.gap_pos
  spectral_mass_gap := fun ψ horth => dirichletEnergy_mass_gap P ψ horth

end OSReconstruction

end PhysicsTree.Gauge
