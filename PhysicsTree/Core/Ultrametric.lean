/-
  PhysicsTree/Core/Ultrametric.lean
  =================================

  Tier 0 (Zero-Axiom Constructive Core — No Mathlib).
  Formalizes the `∅–φ` ultrametric ancestry tree (`PROLOGUE.md` §3,
  `foundation_theorem.tex` NST.4, `DISCRETE_QM.md` L6).
-/

import PhysicsTree.Core.Sigma

namespace PhysicsTree.Core

-- =====================================================================
-- 1.  Structural Minimum & Shared-Ancestry Depth (`lcpLen`)
-- =====================================================================

def natMin : Nat → Nat → Nat
  | 0,     _     => 0
  | _,     0     => 0
  | a + 1, b + 1 => natMin a b + 1

theorem natMin_zero_left (b : Nat) : natMin 0 b = 0 := rfl

theorem natMin_zero_right (a : Nat) : natMin a 0 = 0 := by
  cases a <;> rfl

theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  induction a generalizing b with
  | zero => exact Nat.zero_le 0
  | succ k ih =>
    cases b with
    | zero => exact Nat.zero_le (k + 1)
    | succ m => exact Nat.succ_le_succ (ih m)

theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ k ih =>
    cases b with
    | zero => exact Nat.le_refl 0
    | succ m => exact Nat.succ_le_succ (ih m)

/-- Depth of shared ancestry (longest common prefix length) using `Bool.cond` (zero axioms). -/
def lcpLen {α : Type} [DecidableEq α] : List α → List α → Nat
  | [],      _       => 0
  | _,       []      => 0
  | x :: xs, y :: ys => cond (decide (x = y)) (lcpLen xs ys + 1) 0

theorem lcpLen_empty_left {α : Type} [DecidableEq α] (ys : List α) :
    lcpLen [] ys = 0 := rfl

theorem lcpLen_empty_right {α : Type} [DecidableEq α] (xs : List α) :
    lcpLen xs [] = 0 := by
  cases xs <;> rfl

theorem lcpLen_cons {α : Type} [DecidableEq α] (x y : α) (xs ys : List α) :
    lcpLen (x :: xs) (y :: ys) = cond (decide (x = y)) (lcpLen xs ys + 1) 0 := rfl

theorem lcpLen_self {α : Type} [DecidableEq α] (xs : List α) :
    lcpLen xs xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    rw [lcpLen_cons, decide_eq_true (rfl : x = x)]
    exact congrArg (· + 1) ih

theorem lcpLen_symm {α : Type} [DecidableEq α] (xs ys : List α) :
    lcpLen xs ys = lcpLen ys xs := by
  induction xs generalizing ys with
  | nil => exact (lcpLen_empty_right ys).symm
  | cons x tl ih =>
    cases ys with
    | nil => rfl
    | cons y ytl =>
      rw [lcpLen_cons, lcpLen_cons]
      match (inferInstance : Decidable (x = y)) with
      | isTrue hxy =>
        rw [decide_eq_true hxy, decide_eq_true hxy.symm]
        exact congrArg (· + 1) (ih ytl)
      | isFalse hxy =>
        have hyx : y ≠ x := fun h => hxy h.symm
        rw [decide_eq_false hxy, decide_eq_false hyx]
        rfl

-- =====================================================================
-- 2.  Strong Ultrametric Valuation Inequality (Zero Axioms)
-- =====================================================================

/-- **Ultrametric Strong Triangle Theorem (Valuation Form, Zero Axioms)**:
      `natMin (lcpLen xs ys) (lcpLen ys zs) ≤ lcpLen xs zs`. -/
theorem ultrametric_lcp_strong_triangle {α : Type} [DecidableEq α]
    (xs ys zs : List α) :
    natMin (lcpLen xs ys) (lcpLen ys zs) ≤ lcpLen xs zs := by
  induction xs generalizing ys zs with
  | nil => exact Nat.zero_le _
  | cons x xtl ih =>
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ytl =>
      cases zs with
      | nil =>
        rw [lcpLen_empty_right, natMin_zero_right]
        exact Nat.zero_le _
      | cons z ztl =>
        rw [lcpLen_cons, lcpLen_cons, lcpLen_cons]
        match (inferInstance : Decidable (x = y)) with
        | isFalse hxy =>
          rw [decide_eq_false hxy]
          exact Nat.zero_le _
        | isTrue hxy =>
          rw [decide_eq_true hxy]
          match (inferInstance : Decidable (y = z)) with
          | isFalse hyz =>
            rw [decide_eq_false hyz]
            show natMin (lcpLen xtl ytl + 1) 0 ≤ cond (decide (x = z)) (lcpLen xtl ztl + 1) 0
            rw [natMin_zero_right]
            exact Nat.zero_le _
          | isTrue hyz =>
            have hxz : x = z := Eq.trans hxy hyz
            rw [decide_eq_true hyz, decide_eq_true hxz]
            exact Nat.succ_le_succ (ih ytl ztl)

-- =====================================================================
-- 3.  Exact Prefix Nesting of the Fibonacci Sturmian Ray `w_0 ⊂ w_1 ⊂ ...`
-- =====================================================================

theorem lcpLen_prefix_append {α : Type} [DecidableEq α] (xs ys : List α) :
    lcpLen xs (xs ++ ys) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    show lcpLen (x :: tl) (x :: (tl ++ ys)) = tl.length + 1
    rw [lcpLen_cons, decide_eq_true (rfl : x = x)]
    exact congrArg (· + 1) ih

/-- Every Fibonacci generation `wOrbit n` is an exact prefix of `wOrbit (n + 1)`,
    so their shared ancestry in the `∅–φ` tree is the full length `F_{n+2}`! -/
theorem wOrbit_ultrametric_coherence (n : Nat) :
    lcpLen (wOrbit n) (wOrbit (n + 1)) = fib (n + 2) := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [wOrbit_concat k, lcpLen_prefix_append, wOrbit_length (k + 1)]

end PhysicsTree.Core
