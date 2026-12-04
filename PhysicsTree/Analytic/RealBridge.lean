/-
  PhysicsTree/Analytic/RealBridge.lean
  ====================================

  Tier 1 (Mathlib v4.36.0 — Exact Bridge from Zero-Axiom `ZPhi` to `ℝ`).
  Proves:
    1. Real golden constants `phi = (1 + √5)/2`, `psi = (1 - √5)/2`, `phi + psi = 1`,
       `phi * psi = -1`, `phi² = phi + 1`, `1 < phi < 2`, and strict contraction `|psi| = phi⁻¹ < 1`.
    2. Canonical ring homomorphism `zphiToReal : ZPhi → ℝ` preserving `0, 1, +, *` and
       mapping `phiZ ↦ phi`, `psiZ ↦ psi`, recovering real Binet–Lucas `(lucas n : ℝ) = phi^n + psi^n`.
    3. Continuous Möbius twin `μ(x) = 1 + 1/x`: fixed point `μ(phi) = phi` and Banach
       contraction `|μ(x) - μ(y)| ≤ (4/9) |x - y|` on `[3/2, ∞)`.
    4. Real `∅–φ` ultrametric distance `treeDist u v = (phi⁻¹)^{lcpLen u v}` (`0` on diagonal)
       satisfying the strong ultrametric triangle inequality `d(u, w) ≤ max(d(u, v), d(v, w))`.
-/

import Foundation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace PhysicsTree.Analytic

open PhysicsTree.Core

-- =====================================================================
-- 1.  Real Golden Constants `φ` and `ψ` & Contraction `|ψ| = φ⁻¹ < 1`
-- =====================================================================

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def psi : ℝ := (1 - Real.sqrt 5) / 2

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

theorem sqrt5_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (3 : ℝ) := by
  constructor
  · rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem phi_bounds : (1 : ℝ) < phi ∧ phi < (2 : ℝ) := by
  unfold phi
  have ⟨h2, h3⟩ := sqrt5_bounds
  constructor <;> linarith

theorem phi_pos : (0 : ℝ) < phi :=
  lt_trans zero_lt_one phi_bounds.1

theorem phi_ne_zero : phi ≠ 0 :=
  ne_of_gt phi_pos

theorem phi_add_psi : phi + psi = 1 := by
  unfold phi psi
  ring

theorem phi_mul_psi : phi * psi = -1 := by
  unfold phi psi
  have hs := sqrt5_sq
  field_simp
  ring_nf
  rw [hs]
  ring

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  have hs := sqrt5_sq
  field_simp
  ring_nf
  rw [hs]
  ring

theorem psi_sq : psi ^ 2 = psi + 1 := by
  have hpsi : psi = 1 - phi := by linarith [phi_add_psi]
  rw [hpsi]
  linarith [phi_sq]

theorem psi_eq_neg_inv_phi : psi = -(phi⁻¹) := by
  have hne := phi_ne_zero
  apply mul_left_cancel₀ hne
  rw [phi_mul_psi, mul_neg, mul_inv_cancel₀ hne]

theorem abs_psi_eq_inv_phi : |psi| = phi⁻¹ := by
  rw [psi_eq_neg_inv_phi, abs_neg, abs_of_pos (inv_pos.mpr phi_pos)]

/-- **Strict Galois Contraction (`0 < |ψ| < 1` and `0 < ψ² = φ⁻² < 1`)**. -/
theorem psi_strict_contraction :
    (0 : ℝ) < |psi| ∧ |psi| < 1 ∧ psi ^ 2 = (phi⁻¹) ^ 2 ∧ (phi⁻¹) ^ 2 < 1 := by
  have hinv_pos : (0 : ℝ) < phi⁻¹ := inv_pos.mpr phi_pos
  have hinv_lt : phi⁻¹ < 1 := inv_lt_one_of_one_lt₀ phi_bounds.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_psi_eq_inv_phi]; exact hinv_pos
  · rw [abs_psi_eq_inv_phi]; exact hinv_lt
  · rw [psi_eq_neg_inv_phi]; ring
  · nlinarith

-- =====================================================================
-- 2.  Canonical Ring Morphism `zphiToReal : ZPhi → ℝ`
-- =====================================================================

noncomputable def zphiToReal (z : ZPhi) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ) * phi

theorem zphiToReal_zero : zphiToReal zphiZero = 0 := by
  simp [zphiToReal, zphiZero]

theorem zphiToReal_one : zphiToReal zphiOne = 1 := by
  simp [zphiToReal, zphiOne]

theorem zphiToReal_phiZ : zphiToReal phiZ = phi := by
  simp [zphiToReal, phiZ]

theorem zphiToReal_psiZ : zphiToReal psiZ = psi := by
  unfold zphiToReal psiZ
  simp
  linarith [phi_add_psi]

theorem zphiToReal_add (x y : ZPhi) :
    zphiToReal (zphiAdd x y) = zphiToReal x + zphiToReal y := by
  unfold zphiToReal zphiAdd
  push_cast
  ring

theorem zphiToReal_mul (x y : ZPhi) :
    zphiToReal (zphiMul x y) = zphiToReal x * zphiToReal y := by
  unfold zphiToReal zphiMul
  push_cast
  have hsq := phi_sq
  calc
    (x.a : ℝ) * y.a + x.b * y.b + (x.a * y.b + x.b * y.a + x.b * y.b) * phi
        = (x.a : ℝ) * y.a + (x.a * y.b + x.b * y.a) * phi + x.b * y.b * (phi + 1) := by ring
    _ = (x.a : ℝ) * y.a + (x.a * y.b + x.b * y.a) * phi + x.b * y.b * phi ^ 2 := by rw [← hsq]
    _ = ((x.a : ℝ) + x.b * phi) * (y.a + y.b * phi) := by ring

theorem zphiToReal_pow (x : ZPhi) (n : ℕ) :
    zphiToReal (zphiPow x n) = (zphiToReal x) ^ n := by
  induction n with
  | zero =>
    show zphiToReal zphiOne = 1
    exact zphiToReal_one
  | succ k ih =>
    show zphiToReal (zphiMul x (zphiPow x k)) = (zphiToReal x) ^ (k + 1)
    rw [zphiToReal_mul, ih, pow_succ']

/-- Real Binet–Lucas formula `(lucas n : ℝ) = φ^n + ψ^n`, transported directly
    from Tier 0's zero-axiom `binet_lucas_zphi`! -/
theorem real_binet_lucas (n : ℕ) :
    (lucas n : ℝ) = phi ^ n + psi ^ n := by
  have h := congrArg zphiToReal (binet_lucas_zphi n)
  rw [zphiToReal_add, zphiToReal_pow, zphiToReal_pow, zphiToReal_phiZ, zphiToReal_psiZ] at h
  unfold zphiToReal zphiOfInt at h
  rw [lucasZ_eq_ofNat n] at h
  simp at h
  exact h.symm

-- =====================================================================
-- 3.  Continuous Möbius Banach Contraction `μ(x) = 1 + 1/x`
-- =====================================================================

noncomputable def mobiusReal (x : ℝ) : ℝ := 1 + 1 / x

theorem mobiusReal_fixed_phi : mobiusReal phi = phi := by
  unfold mobiusReal
  have hne := phi_ne_zero
  field_simp
  linarith [phi_sq]

/-- Banach contraction of `μ(x) = 1 + 1/x` on `[3/2, ∞)` with rate `4/9 < 1`. -/
theorem mobiusReal_banach_contraction {x y : ℝ}
    (hx : (3 / 2 : ℝ) ≤ x) (hy : (3 / 2 : ℝ) ≤ y) :
    |mobiusReal x - mobiusReal y| ≤ (4 / 9 : ℝ) * |x - y| := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hxy : (9 / 4 : ℝ) ≤ x * y := by nlinarith
  have hdiff : mobiusReal x - mobiusReal y = (y - x) / (x * y) := by
    unfold mobiusReal
    field_simp
    ring
  rw [hdiff, abs_div, abs_sub_comm y x, abs_of_pos (mul_pos hx0 hy0)]
  rw [div_le_iff₀ (mul_pos hx0 hy0)]
  nlinarith [abs_nonneg (x - y)]

-- =====================================================================
-- 4.  Real `∅–φ` Ultrametric Distance (`d(u, w) ≤ max(d(u, v), d(v, w))`)
-- =====================================================================

/-- Real ultrametric distance on `Word` (`0` if equal, `φ^{-lcpLen u v}` if distinct). -/
noncomputable def wordTreeDist (u v : Word) : ℝ :=
  if u = v then 0 else (phi⁻¹) ^ (lcpLen u v)

theorem wordTreeDist_self (u : Word) : wordTreeDist u u = 0 := by
  simp [wordTreeDist]

theorem wordTreeDist_nonneg (u v : Word) : 0 ≤ wordTreeDist u v := by
  unfold wordTreeDist
  split_ifs
  · exact le_rfl
  · exact pow_nonneg (inv_nonneg.mpr (le_of_lt phi_pos)) _

theorem wordTreeDist_symm (u v : Word) : wordTreeDist u v = wordTreeDist v u := by
  unfold wordTreeDist
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := fun h => huv h.symm
    simp only [huv, hvu, ↓reduceIte, lcpLen_symm u v]

private theorem inv_phi_pow_anti {m n : ℕ} (h : m ≤ n) :
    (phi⁻¹) ^ n ≤ (phi⁻¹) ^ m :=
  pow_le_pow_of_le_one (inv_nonneg.mpr (le_of_lt phi_pos))
    (le_of_lt (inv_lt_one_of_one_lt₀ phi_bounds.1)) h

private theorem natMin_eq_min (a b : ℕ) : natMin a b = min a b := by
  induction a generalizing b with
  | zero => simp [natMin]
  | succ k ih =>
    cases b with
    | zero => simp [natMin]
    | succ m =>
      show natMin k m + 1 = min (k + 1) (m + 1)
      rw [ih m, Nat.succ_min_succ]

/-- **Real `∅–φ` Ultrametric Strong Triangle Inequality**:
    `wordTreeDist u w ≤ max (wordTreeDist u v) (wordTreeDist v w)` for ALL words `u, v, w`! -/
theorem wordTreeDist_strong_triangle (u v w : Word) :
    wordTreeDist u w ≤ max (wordTreeDist u v) (wordTreeDist v w) := by
  by_cases huw : u = w
  · rw [huw, wordTreeDist_self]
    exact le_max_of_le_left (wordTreeDist_nonneg w v)
  · by_cases huv : u = v
    · subst huv
      rw [wordTreeDist_self]
      exact le_max_of_le_right le_rfl
    · by_cases hvw : v = w
      · subst hvw
        rw [wordTreeDist_self]
        exact le_max_of_le_left le_rfl
      · unfold wordTreeDist
        simp only [huw, huv, hvw, ↓reduceIte]
        have hlcp : min (lcpLen u v) (lcpLen v w) ≤ lcpLen u w := by
          rw [← natMin_eq_min]
          exact ultrametric_lcp_strong_triangle u v w
        rcases min_cases (lcpLen u v) (lcpLen v w) with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · rw [hmin] at hlcp
          exact le_trans (inv_phi_pow_anti hlcp) (le_max_left _ _)
        · rw [hmin] at hlcp
          exact le_trans (inv_phi_pow_anti hlcp) (le_max_right _ _)

end PhysicsTree.Analytic
