/-
  PhysicsTree/Core/ZPhi.lean
  ==========================

  Tier 0 (Zero-Axiom Constructive Core — No Mathlib).
  Exact golden ring `ℤ[φ]` (`φ² = φ + 1`), Galois involution `ψ = 1 - φ`,
  Binet–Lucas `φ^n + ψ^n = L_n`, and rational Möbius twin `μ(p/q) = (p + q)/p`,
  proved with **zero** Lean kernel axioms.
-/

import PhysicsTree.Core.Sigma

namespace PhysicsTree.Core

-- =====================================================================
-- 0.  Zero-Axiom Signed Nat Helpers on `Int`
-- =====================================================================

private theorem int_neg_neg_ofNat (n : Nat) : -(-(Int.ofNat n)) = Int.ofNat n := by
  cases n <;> rfl

private theorem int_neg_neg_all (x : Int) : -(-x) = x := by
  cases x with
  | ofNat n => exact int_neg_neg_ofNat n
  | negSucc n => rfl

private theorem int_negOne_mul_neg_ofNat (b : Nat) :
    (-1 : Int) * -(Int.ofNat b) = Int.ofNat b := by
  cases b with
  | zero => rfl
  | succ m =>
    show Int.ofNat (1 * (m + 1)) = Int.ofNat (m + 1)
    rw [Nat.one_mul]

private theorem int_one_mul_all (x : Int) : (1 : Int) * x = x := by
  cases x with
  | ofNat n =>
    show Int.ofNat (1 * n) = Int.ofNat n
    rw [Nat.one_mul]
  | negSucc n =>
    show Int.negSucc (1 * n + 0) = Int.negSucc n
    rw [Nat.add_zero, Nat.one_mul]

private theorem int_zero_mul_ofNat (n : Nat) : (0 : Int) * Int.ofNat n = 0 := by
  show Int.ofNat (0 * n) = Int.ofNat 0
  rw [Nat.zero_mul]

private theorem int_zero_add_all (x : Int) : (0 : Int) + x = x := by
  cases x with
  | ofNat n => exact congrArg Int.ofNat (nat_zero_add n)
  | negSucc n => rfl

private theorem int_add_zero_all (x : Int) : x + 0 = x := by
  cases x <;> rfl

private theorem int_ofNat_add_neg_self (n : Nat) :
    Int.ofNat n + -(Int.ofNat n) = 0 := by
  cases n with
  | zero => rfl
  | succ m => exact int_sub_self (m + 1)

/-- Exact evaluation of `1 * (-B) + (-1) * (B + C) + (-1) * (-B) = -(B + C)` for `B, C : Nat`. -/
private theorem int_psi_step_coeff (B C : Nat) :
    (1 : Int) * -(Int.ofNat B) + (-1 : Int) * Int.ofNat (B + C) + (-1 : Int) * -(Int.ofNat B) =
    -(Int.ofNat (B + C)) := by
  rw [int_one_mul_all (-(Int.ofNat B)), int_negOne_mul_neg_ofNat B]
  -- Simplify `(-1) * Int.ofNat (B + C)`
  have hMid : (-1 : Int) * Int.ofNat (B + C) = -(Int.ofNat (B + C)) := by
    cases hBC : B + C with
    | zero => rfl
    | succ m =>
      show Int.negSucc (1 * m + 0) = Int.negSucc m
      rw [Nat.add_zero, Nat.one_mul]
  rw [hMid]
  -- Now prove `(-(Int.ofNat B) + -(Int.ofNat (B + C))) + Int.ofNat B = -(Int.ofNat (B + C))`
  cases B with
  | zero =>
    show (0 + -(Int.ofNat (0 + C))) + 0 = -(Int.ofNat (0 + C))
    rw [int_zero_add_all, int_add_zero_all]
  | succ b =>
    cases hBC : (b + 1) + C with
    | zero =>
      -- impossible since `(b + 1) + C = (b + C) + 1`
      rw [nat_succ_add b C] at hBC
      exact Nat.noConfusion hBC
    | succ m =>
      -- `Int.negSucc b + Int.negSucc m + Int.ofNat (b + 1)`
      -- `= Int.negSucc (b + m + 1) + Int.ofNat (b + 1)`
      -- `= Int.subNatNat (b + 1) (b + m + 2) = Int.negSucc m`!
      show Int.subNatNat (b + 1) (b + m + 1 + 1) = Int.negSucc m
      have hNatSub (k x : Nat) : (k + x + 1 + 1) - (k + 1) = x + 1 := by
        rw [nat_succ_sub_succ (k + x + 1) k]
        show (k + (x + 1)) - (k + 0) = (x + 1) - 0
        exact nat_add_sub_add_left k (x + 1) 0
      rw [int_subNatNat_eq, hNatSub b m]

-- =====================================================================
-- 1.  Exact Golden Ring `ℤ[φ]` (`a + b φ` with `φ² = φ + 1`)
-- =====================================================================

structure ZPhi where
  a : Int
  b : Int
  deriving DecidableEq, Repr, Inhabited

def zphiZero : ZPhi := ⟨0, 0⟩
def zphiOne  : ZPhi := ⟨1, 0⟩
def phiZ     : ZPhi := ⟨0, 1⟩
def psiZ     : ZPhi := ⟨1, -1⟩

def zphiOfInt (n : Int) : ZPhi := ⟨n, 0⟩

def zphiAdd (x y : ZPhi) : ZPhi :=
  ⟨x.a + y.a, x.b + y.b⟩

def zphiNeg (x : ZPhi) : ZPhi :=
  ⟨-x.a, -x.b⟩

def zphiMul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩

def zphiConj (x : ZPhi) : ZPhi :=
  ⟨x.a + x.b, -x.b⟩

def zphiNorm (x : ZPhi) : Int :=
  x.a * x.a + x.a * x.b - x.b * x.b

def zphiPow : ZPhi → Nat → ZPhi
  | _, 0     => zphiOne
  | x, n + 1 => zphiMul x (zphiPow x n)

theorem phiZ_add_psiZ : zphiAdd phiZ psiZ = zphiOne := rfl
theorem phiZ_mul_psiZ : zphiMul phiZ psiZ = ⟨-1, 0⟩ := rfl
theorem phiZ_sq : zphiMul phiZ phiZ = zphiAdd phiZ zphiOne := rfl
theorem psiZ_sq : zphiMul psiZ psiZ = zphiAdd psiZ zphiOne := rfl
theorem zphiConj_phiZ : zphiConj phiZ = psiZ := rfl
theorem zphiConj_psiZ : zphiConj psiZ = phiZ := rfl
theorem zphiNorm_phiZ : zphiNorm phiZ = -1 := rfl
theorem zphiNorm_psiZ : zphiNorm psiZ = -1 := rfl

/-- Exact power formula `φ^{n+1} = F_n + F_{n+1} φ` in `ℤ[φ]` for ALL `n : Nat`. -/
theorem phiZ_pow_fib (n : Nat) :
    zphiPow phiZ (n + 1) = ⟨fibZ n, fibZ (n + 1)⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show zphiMul phiZ (zphiPow phiZ (k + 1)) = ⟨fibZ (k + 1), fibZ (k + 2)⟩
    rw [ih, fibZ_eq_ofNat (k + 2), fibZ_eq_ofNat (k + 1), fibZ_eq_ofNat k]
    unfold phiZ zphiMul
    rw [int_zero_mul_ofNat, int_zero_mul_ofNat, int_one_mul_all, int_one_mul_all,
        int_zero_add_all, int_zero_add_all]
    show ZPhi.mk (Int.ofNat (fib (k + 1))) (Int.ofNat (fib k + fib (k + 1))) =
         ZPhi.mk (Int.ofNat (fib (k + 1))) (Int.ofNat (fib (k + 1) + fib k))
    rw [Nat.add_comm (fib k) (fib (k + 1))]

/-- Exact conjugate power formula `ψ^{n+1} = F_{n+2} - F_{n+1} φ` in `ℤ[φ]` for ALL `n : Nat`. -/
theorem psiZ_pow_fib (n : Nat) :
    zphiPow psiZ (n + 1) = ⟨fibZ (n + 2), -(fibZ (n + 1))⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show zphiMul psiZ (zphiPow psiZ (k + 1)) = ⟨fibZ (k + 3), -(fibZ (k + 2))⟩
    rw [ih, fibZ_eq_ofNat (k + 3), fibZ_eq_ofNat (k + 2), fibZ_eq_ofNat (k + 1)]
    unfold psiZ zphiMul
    have hA : (1 : Int) * Int.ofNat (fib (k + 2)) + (-1 : Int) * -(Int.ofNat (fib (k + 1))) =
              Int.ofNat (fib (k + 2) + fib (k + 1)) := by
      rw [int_one_mul_all, int_negOne_mul_neg_ofNat]
      rfl
    have hB : (1 : Int) * -(Int.ofNat (fib (k + 1))) + (-1 : Int) * Int.ofNat (fib (k + 2)) +
                (-1 : Int) * -(Int.ofNat (fib (k + 1))) =
              -(Int.ofNat (fib (k + 1) + fib k)) :=
      int_psi_step_coeff (fib (k + 1)) (fib k)
    show ZPhi.mk ((1 : Int) * Int.ofNat (fib (k + 2)) + (-1 : Int) * -(Int.ofNat (fib (k + 1))))
                 ((1 : Int) * -(Int.ofNat (fib (k + 1))) + (-1 : Int) * Int.ofNat (fib (k + 2)) +
                  (-1 : Int) * -(Int.ofNat (fib (k + 1)))) =
         ZPhi.mk (Int.ofNat (fib (k + 2) + fib (k + 1))) (-(Int.ofNat (fib (k + 1) + fib k)))
    rw [hA, hB]

/-- **Binet–Lucas Identity in `ℤ[φ]` (`T74` for all `n : Nat`, Zero Axioms)**:
    `φ^n + ψ^n = L_n` identically in the exact ring `ℤ[φ]`. -/
theorem binet_lucas_zphi (n : Nat) :
    zphiAdd (zphiPow phiZ n) (zphiPow psiZ n) = zphiOfInt (lucasZ n) := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [phiZ_pow_fib k, psiZ_pow_fib k, fibZ_eq_ofNat k, fibZ_eq_ofNat (k + 1),
        fibZ_eq_ofNat (k + 2), lucasZ_eq_ofNat (k + 1)]
    unfold zphiAdd zphiOfInt
    show ZPhi.mk (Int.ofNat (fib k + fib (k + 2)))
                 (Int.ofNat (fib (k + 1)) + -(Int.ofNat (fib (k + 1)))) =
         ZPhi.mk (Int.ofNat (lucas (k + 1))) 0
    rw [Nat.add_comm (fib k) (fib (k + 2)), ← lucas_eq_fib_add k,
        int_ofNat_add_neg_self (fib (k + 1))]

-- =====================================================================
-- 2.  Rational Möbius Twin `μ(p/q) = 1 + q/p = (p + q)/p`
-- =====================================================================

structure MobiusState where
  p : Int
  q : Int
  deriving DecidableEq, Repr, Inhabited

def mobiusStep (s : MobiusState) : MobiusState :=
  ⟨s.p + s.q, s.p⟩

def mobiusIter : Nat → MobiusState → MobiusState
  | 0,     s => s
  | n + 1, s => mobiusStep (mobiusIter n s)

def mobiusSeed : MobiusState := ⟨1, 1⟩

theorem mobiusIter_seed (n : Nat) :
    mobiusIter n mobiusSeed = ⟨fibZ (n + 2), fibZ (n + 1)⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show mobiusStep (mobiusIter k mobiusSeed) = ⟨fibZ (k + 3), fibZ (k + 2)⟩
    rw [ih]
    rfl

/-- Minimal polynomial residual `p² - (p q + q²)` relative to `x² - x - 1 = 0`. -/
def goldenResidual (s : MobiusState) : Int :=
  s.p * s.p - (s.p * s.q + s.q * s.q)

theorem mobius_alternating_residual (n : Nat) :
    goldenResidual (mobiusIter n mobiusSeed) = negOnePow (n + 1) := by
  rw [mobiusIter_seed n, fibZ_eq_ofNat (n + 2), fibZ_eq_ofNat (n + 1)]
  unfold goldenResidual
  have hSplit : fib (n + 2) * fib (n + 2) = fib (n + 2) * fib (n + 1) + fib (n + 2) * fib n :=
    Nat.mul_add (fib (n + 2)) (fib (n + 1)) (fib n)
  show Int.ofNat (fib (n + 2) * fib (n + 2)) -
       Int.ofNat (fib (n + 2) * fib (n + 1) + fib (n + 1) * fib (n + 1)) =
       negOnePow (n + 1)
  rw [hSplit, int_sub_add_left (fib (n + 2) * fib (n + 1)) (fib (n + 2) * fib n)
        (fib (n + 1) * fib (n + 1))]
  have hCassini := cassini_fibZ n
  rw [fibZ_eq_ofNat (n + 2), fibZ_eq_ofNat (n + 1), fibZ_eq_ofNat n] at hCassini
  exact hCassini

end PhysicsTree.Core
