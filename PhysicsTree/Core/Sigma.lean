/-
  PhysicsTree/Core/Sigma.lean
  ===========================

  Tier 0 (Zero-Axiom Constructive Core — No Mathlib).
  Every definition and theorem in this file compiles without ANY kernel axioms
  (no `Classical.choice`, no `propext`, no `Quot.sound`, no `native_decide`).
-/

import PhysicsTree.Core.Distinction

namespace PhysicsTree.Core

-- =====================================================================
-- 0.  Zero-Axiom Nat, Int, and List Kernel Helpers
-- =====================================================================

theorem nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_succ_add (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]

theorem nat_succ_sub_succ (a b : Nat) : (a + 1) - (b + 1) = a - b := by
  induction b with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.pred ih

theorem nat_sub_self (n : Nat) : n - n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [nat_succ_sub_succ k k]
    exact ih

theorem nat_succ_sub_self (n : Nat) : (n + 1) - n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [nat_succ_sub_succ (k + 1) k]
    exact ih

theorem nat_self_sub_succ (n : Nat) : n - (n + 1) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [nat_succ_sub_succ k (k + 1)]
    exact ih

theorem nat_add_sub_add_left (u x y : Nat) : (u + x) - (u + y) = x - y := by
  induction u with
  | zero => rw [nat_zero_add x, nat_zero_add y]
  | succ k ih =>
    rw [nat_succ_add k x, nat_succ_add k y, nat_succ_sub_succ (k + x) (k + y)]
    exact ih

theorem int_subNatNat_eq (m n : Nat) :
    Int.subNatNat m n =
      match n - m with
      | 0          => Int.ofNat (m - n)
      | Nat.succ k => Int.negSucc k := rfl

theorem nat_zero_sub (m : Nat) : 0 - m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    show (0 - k).pred = 0
    rw [ih]
    rfl

theorem int_ofNat_sub_ofNat (m n : Nat) :
    Int.ofNat m - Int.ofNat n = Int.subNatNat m n := by
  cases n with
  | zero =>
    rw [int_subNatNat_eq, nat_zero_sub m]
    rfl
  | succ _ => rfl

theorem int_sub_self (n : Nat) : Int.ofNat n - Int.ofNat n = 0 := by
  rw [int_ofNat_sub_ofNat, int_subNatNat_eq, nat_sub_self n]
  rfl

theorem int_sub_succ_right (n : Nat) : Int.ofNat (n + 1) - Int.ofNat n = 1 := by
  rw [int_ofNat_sub_ofNat, int_subNatNat_eq, nat_self_sub_succ n, nat_succ_sub_self n]
  rfl

theorem int_sub_succ_left (n : Nat) : Int.ofNat n - Int.ofNat (n + 1) = -1 := by
  rw [int_ofNat_sub_ofNat, int_subNatNat_eq, nat_succ_sub_self n]
  rfl

theorem int_sub_add_left (u x y : Nat) :
    Int.ofNat (u + x) - Int.ofNat (u + y) = Int.ofNat x - Int.ofNat y := by
  rw [int_ofNat_sub_ofNat, int_ofNat_sub_ofNat, int_subNatNat_eq, int_subNatNat_eq,
      nat_add_sub_add_left u y x, nat_add_sub_add_left u x y]

theorem list_append_nil {α : Type} (xs : List α) : xs ++ [] = xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih => exact congrArg (List.cons x) ih

theorem list_append_assoc {α : Type} (xs ys zs : List α) :
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs) := by
  induction xs with
  | nil => rfl
  | cons x tl ih => exact congrArg (List.cons x) ih

theorem list_length_append {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (nat_zero_add ys.length).symm
  | cons _ tl ih =>
    show (tl ++ ys).length + 1 = (tl.length + 1) + ys.length
    rw [ih, Nat.add_right_comm]

def revWord {α : Type} : List α → List α
  | []      => []
  | x :: tl => revWord tl ++ [x]

theorem revWord_append {α : Type} (xs ys : List α) :
    revWord (xs ++ ys) = revWord ys ++ revWord xs := by
  induction xs with
  | nil => exact (list_append_nil (revWord ys)).symm
  | cons x tl ih =>
    show revWord (tl ++ ys) ++ [x] = revWord ys ++ (revWord tl ++ [x])
    rw [ih, list_append_assoc]

-- =====================================================================
-- 1.  Fibonacci & Lucas Sequences (`Nat` and `Int`)
-- =====================================================================

def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib (n + 1) + fib n

def lucas : Nat → Nat
  | 0     => 2
  | 1     => 1
  | n + 2 => lucas (n + 1) + lucas n

def fibZ : Nat → Int
  | 0     => 0
  | 1     => 1
  | n + 2 => fibZ (n + 1) + fibZ n

def lucasZ : Nat → Int
  | 0     => 2
  | 1     => 1
  | n + 2 => lucasZ (n + 1) + lucasZ n

theorem fibZ_eq_ofNat (n : Nat) : fibZ n = Int.ofNat (fib n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) hk1
      show fibZ (k + 1) + fibZ k = Int.ofNat (fib (k + 1) + fib k)
      rw [ih (k + 1) hk1, ih k hk0]
      rfl

theorem lucasZ_eq_ofNat (n : Nat) : lucasZ n = Int.ofNat (lucas n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) hk1
      show lucasZ (k + 1) + lucasZ k = Int.ofNat (lucas (k + 1) + lucas k)
      rw [ih (k + 1) hk1, ih k hk0]
      rfl

theorem fib_pos (n : Nat) : 1 ≤ fib (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    show 1 ≤ fib (k + 1) + fib k
    exact Nat.le_trans ih (Nat.le_add_right (fib (k + 1)) (fib k))

theorem lucas_eq_fib_add (n : Nat) : lucas (n + 1) = fib (n + 2) + fib n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) hk1
      show lucas (k + 2) + lucas (k + 1) = (fib (k + 3) + fib (k + 2)) + (fib (k + 1) + fib k)
      rw [ih (k + 1) hk1, ih k hk0]
      rw [Nat.add_assoc (fib (k + 3)) (fib (k + 1)) (fib (k + 2) + fib k)]
      rw [← Nat.add_assoc (fib (k + 1)) (fib (k + 2)) (fib k)]
      rw [Nat.add_comm (fib (k + 1)) (fib (k + 2))]
      rw [Nat.add_assoc (fib (k + 2)) (fib (k + 1)) (fib k)]
      rw [← Nat.add_assoc (fib (k + 3)) (fib (k + 2)) (fib (k + 1) + fib k)]

theorem lucasZ_eq_fibZ_add (n : Nat) : lucasZ (n + 1) = fibZ (n + 2) + fibZ n := by
  rw [lucasZ_eq_ofNat, fibZ_eq_ofNat, fibZ_eq_ofNat]
  exact congrArg Int.ofNat (lucas_eq_fib_add n)

-- =====================================================================
-- 2.  Combinatorial Substitution `σ : A ↦ AB, B ↦ A`
-- =====================================================================

inductive Letter where
  | A : Letter
  | B : Letter
  deriving DecidableEq, Repr, Inhabited

abbrev Word := List Letter

def sigmaLetter : Letter → Word
  | Letter.A => [Letter.A, Letter.B]
  | Letter.B => [Letter.A]

def sigmaApply : Word → Word
  | []        => []
  | l :: rest => sigmaLetter l ++ sigmaApply rest

def wOrbit : Nat → Word
  | 0     => [Letter.A]
  | n + 1 => sigmaApply (wOrbit n)

def countLetter (target : Letter) : Word → Nat
  | []      => 0
  | x :: tl => (if x == target then 1 else 0) + countLetter target tl

theorem countLetter_append (target : Letter) (u v : Word) :
    countLetter target (u ++ v) = countLetter target u + countLetter target v := by
  induction u with
  | nil => exact (nat_zero_add (countLetter target v)).symm
  | cons x tl ih =>
    show (if x == target then 1 else 0) + countLetter target (tl ++ v) =
         ((if x == target then 1 else 0) + countLetter target tl) + countLetter target v
    rw [ih, Nat.add_assoc]

theorem sigmaApply_append (u v : Word) :
    sigmaApply (u ++ v) = sigmaApply u ++ sigmaApply v := by
  induction u with
  | nil => rfl
  | cons l tl ih =>
    show sigmaLetter l ++ sigmaApply (tl ++ v) = (sigmaLetter l ++ sigmaApply tl) ++ sigmaApply v
    rw [ih, list_append_assoc]

theorem wOrbit_concat (n : Nat) :
    wOrbit (n + 2) = wOrbit (n + 1) ++ wOrbit n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc
      wOrbit (k + 3) = sigmaApply (wOrbit (k + 2)) := rfl
      _ = sigmaApply (wOrbit (k + 1) ++ wOrbit k) := by rw [ih]
      _ = sigmaApply (wOrbit (k + 1)) ++ sigmaApply (wOrbit k) := sigmaApply_append _ _
      _ = wOrbit (k + 2) ++ wOrbit (k + 1) := rfl

theorem wOrbit_length (n : Nat) : (wOrbit n).length = fib (n + 2) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) hk1
      rw [wOrbit_concat k, list_length_append, ih (k + 1) hk1, ih k hk0]
      rfl

theorem wOrbit_countA (n : Nat) : countLetter Letter.A (wOrbit n) = fib (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) hk1
      rw [wOrbit_concat k, countLetter_append, ih (k + 1) hk1, ih k hk0]
      rfl

theorem wOrbit_countB (n : Nat) : countLetter Letter.B (wOrbit n) = fib n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) hk1
      rw [wOrbit_concat k, countLetter_append, ih (k + 1) hk1, ih k hk0]
      rfl

-- =====================================================================
-- 3.  Flip-Flop & Palindrome Symmetry Breaking (All `n : Nat`)
-- =====================================================================

def flipFlopPair : Nat → Word
  | 0     => [Letter.A, Letter.B]
  | 1     => [Letter.B, Letter.A]
  | n + 2 => flipFlopPair n

theorem revWord_flipFlopPair (n : Nat) : revWord (flipFlopPair n) = flipFlopPair (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1))
      exact ih k hk

def centralPal : Nat → Word
  | 0     => []
  | 1     => [Letter.A]
  | n + 2 => centralPal (n + 1) ++ flipFlopPair (n + 1) ++ centralPal n

theorem wOrbit_pal_flipFlop (n : Nat) :
    wOrbit (n + 1) = centralPal n ++ flipFlopPair n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) hk1
      calc
        wOrbit (k + 3) = wOrbit (k + 2) ++ wOrbit (k + 1) := wOrbit_concat (k + 1)
        _ = (centralPal (k + 1) ++ flipFlopPair (k + 1)) ++ (centralPal k ++ flipFlopPair k) := by
          rw [ih (k + 1) hk1, ih k hk0]
        _ = ((centralPal (k + 1) ++ flipFlopPair (k + 1)) ++ centralPal k) ++ flipFlopPair k := by
          rw [list_append_assoc (centralPal (k + 1) ++ flipFlopPair (k + 1)) (centralPal k) (flipFlopPair k)]
        _ = centralPal (k + 2) ++ flipFlopPair (k + 2) := rfl

theorem centralPal_comm (k : Nat) :
    centralPal (k + 2) = centralPal k ++ flipFlopPair (k + 2) ++ centralPal (k + 1) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    calc
      centralPal (m + 3)
          = (centralPal (m + 1) ++ flipFlopPair (m + 1) ++ centralPal m) ++
              flipFlopPair (m + 2) ++ centralPal (m + 1) := rfl
      _ = centralPal (m + 1) ++ flipFlopPair (m + 1) ++
            (centralPal m ++ flipFlopPair (m + 2) ++ centralPal (m + 1)) := by
          rw [list_append_assoc (centralPal (m + 1) ++ flipFlopPair (m + 1)) (centralPal m) (flipFlopPair (m + 2))]
          rw [list_append_assoc (centralPal (m + 1) ++ flipFlopPair (m + 1))
                (centralPal m ++ flipFlopPair (m + 2)) (centralPal (m + 1))]
      _ = centralPal (m + 1) ++ flipFlopPair (m + 3) ++ centralPal (m + 2) := by
          rw [← ih]
          rfl

theorem centralPal_isPalindrome (n : Nat) : revWord (centralPal n) = centralPal n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have hk1 : k + 1 < k + 2 := Nat.lt_succ_self (k + 1)
      have hk0 : k < k + 2 := Nat.lt_trans (Nat.lt_succ_self k) hk1
      calc
        revWord (centralPal (k + 2))
            = revWord ((centralPal (k + 1) ++ flipFlopPair (k + 1)) ++ centralPal k) := rfl
        _ = revWord (centralPal k) ++ revWord (centralPal (k + 1) ++ flipFlopPair (k + 1)) :=
            revWord_append _ _
        _ = revWord (centralPal k) ++ (revWord (flipFlopPair (k + 1)) ++ revWord (centralPal (k + 1))) := by
            rw [revWord_append]
        _ = centralPal k ++ (flipFlopPair (k + 2) ++ centralPal (k + 1)) := by
            rw [ih k hk0, revWord_flipFlopPair (k + 1), ih (k + 1) hk1]
        _ = (centralPal k ++ flipFlopPair (k + 2)) ++ centralPal (k + 1) := by
            rw [← list_append_assoc]
        _ = centralPal (k + 2) := (centralPal_comm k).symm

/-- Reversal fixes the body and moves only the two-letter break.
    The break sits on the right as `flipFlopPair n` and, after reversal,
    on the left as `flipFlopPair (n + 1)`. The body is the same word
    from either end. The tail itself oscillates: `rev(AB) = BA` and
    `rev(BA) = AB`, with period 2. -/
theorem reflection_symmetry_from_break (n : Nat) :
    wOrbit (n + 1) = centralPal n ++ flipFlopPair n ∧
    revWord (centralPal n) = centralPal n ∧
    revWord (flipFlopPair n) = flipFlopPair (n + 1) ∧
    revWord (wOrbit (n + 1)) = flipFlopPair (n + 1) ++ centralPal n := by
  refine ⟨wOrbit_pal_flipFlop n, centralPal_isPalindrome n, revWord_flipFlopPair n, ?_⟩
  rw [wOrbit_pal_flipFlop, revWord_append, revWord_flipFlopPair, centralPal_isPalindrome]

/-- The first splits, written body/tail:
    `A`, `AB`, `A/BA`, `ABA/AB`, `ABAABA/BA`. -/
theorem orbit_split_prefix :
    (wOrbit 0 = [Letter.A]) ∧
    (centralPal 0 = [] ∧ flipFlopPair 0 = [Letter.A, Letter.B]) ∧
    (centralPal 1 = [Letter.A] ∧ flipFlopPair 1 = [Letter.B, Letter.A]) ∧
    (centralPal 2 = [Letter.A, Letter.B, Letter.A] ∧
      flipFlopPair 2 = [Letter.A, Letter.B]) ∧
    (centralPal 3 = [Letter.A, Letter.B, Letter.A, Letter.A, Letter.B, Letter.A] ∧
      flipFlopPair 3 = [Letter.B, Letter.A]) := by
  refine ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · constructor
    · rfl
    · rfl
  · constructor
    · rfl
    · rfl

-- =====================================================================
-- 4.  Vortex Matrix `M_σ = [[1,1],[1,0]]` & Pure-Nat Cassini Identity
-- =====================================================================

structure Mat2Z where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr, Inhabited

def matOneZ : Mat2Z := ⟨1, 0, 0, 1⟩
def matSigmaZ : Mat2Z := ⟨1, 1, 1, 0⟩

def matAddZ (X Y : Mat2Z) : Mat2Z :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩

def matMulZ (X Y : Mat2Z) : Mat2Z :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def matDetZ (M : Mat2Z) : Int := M.a * M.d - M.b * M.c
def matTraceZ (M : Mat2Z) : Int := M.a + M.d

def matPowZ : Mat2Z → Nat → Mat2Z
  | _, 0     => matOneZ
  | M, n + 1 => matMulZ M (matPowZ M n)

def negOnePow : Nat → Int
  | 0     => 1
  | n + 1 => -(negOnePow n)

theorem matPowZ_sigma (n : Nat) :
    matPowZ matSigmaZ (n + 1) = ⟨fibZ (n + 2), fibZ (n + 1), fibZ (n + 1), fibZ n⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show matMulZ matSigmaZ (matPowZ matSigmaZ (k + 1)) =
         ⟨fibZ (k + 3), fibZ (k + 2), fibZ (k + 2), fibZ (k + 1)⟩
    rw [ih, fibZ_eq_ofNat (k + 3), fibZ_eq_ofNat (k + 2), fibZ_eq_ofNat (k + 1), fibZ_eq_ofNat k]
    unfold matSigmaZ matMulZ
    show Mat2Z.mk (Int.ofNat (1 * fib (k + 2) + 1 * fib (k + 1)))
                  (Int.ofNat (1 * fib (k + 1) + 1 * fib k))
                  (Int.ofNat (1 * fib (k + 2) + 0 * fib (k + 1)))
                  (Int.ofNat (1 * fib (k + 1) + 0 * fib k)) =
         Mat2Z.mk (Int.ofNat (fib (k + 2) + fib (k + 1)))
                  (Int.ofNat (fib (k + 1) + fib k))
                  (Int.ofNat (fib (k + 2)))
                  (Int.ofNat (fib (k + 1)))
    rw [Nat.one_mul (fib (k + 2)), Nat.one_mul (fib (k + 1)), Nat.one_mul (fib k),
        Nat.zero_mul (fib (k + 1)), Nat.zero_mul (fib k),
        Nat.add_zero (fib (k + 2)), Nat.add_zero (fib (k + 1))]

theorem trace_matPowZ_sigma (n : Nat) :
    matTraceZ (matPowZ matSigmaZ n) = lucasZ n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [matPowZ_sigma k, lucasZ_eq_fibZ_add k]
    rfl

/-- Pure `Nat` Cassini step A: if `A * C + 1 = B * B` and `A = B + C`, then `(A + B) * B = A * A + 1`. -/
private theorem cassini_step_even_to_odd {A B C : Nat}
    (hdef : A = B + C) (h : A * C + 1 = B * B) :
    (A + B) * B = A * A + 1 := by
  calc
    (A + B) * B = A * B + B * B := nat_add_mul A B B
    _ = A * B + (A * C + 1) := by rw [← h]
    _ = (A * B + A * C) + 1 := (Nat.add_assoc (A * B) (A * C) 1).symm
    _ = A * (B + C) + 1 := by rw [← Nat.mul_add A B C]
    _ = A * A + 1 := by rw [← hdef]

/-- Pure `Nat` Cassini step B: if `D * B = A * A + 1` and `D = A + B`, then `(D + A) * A + 1 = D * D`. -/
private theorem cassini_step_odd_to_even {D A B : Nat}
    (hdef : D = A + B) (h : D * B = A * A + 1) :
    (D + A) * A + 1 = D * D := by
  calc
    (D + A) * A + 1 = (D * A + A * A) + 1 := by rw [nat_add_mul D A A]
    _ = D * A + (A * A + 1) := Nat.add_assoc (D * A) (A * A) 1
    _ = D * A + D * B := by rw [← h]
    _ = D * (A + B) := (Nat.mul_add D A B).symm
    _ = D * D := by rw [← hdef]

/-- Simultaneous `Nat` Cassini + sign theorem (zero axioms):
    returns `fibZ (n + 2) * fibZ n - fibZ (n + 1) * fibZ (n + 1) = negOnePow (n + 1)`
    paired with the exact alternating `Nat` identity! -/
def CassiniNatAt (n : Nat) : Prop :=
  (fib (n + 2) * fib n + 1 = fib (n + 1) * fib (n + 1) ∧ negOnePow (n + 1) = -1) ∨
  (fib (n + 2) * fib n = fib (n + 1) * fib (n + 1) + 1 ∧ negOnePow (n + 1) = 1)

theorem cassiniNatAt_all (n : Nat) : CassiniNatAt n := by
  induction n with
  | zero =>
    exact Or.inl ⟨rfl, rfl⟩
  | succ k ih =>
    cases ih with
    | inl heven =>
      refine Or.inr ⟨?_, ?_⟩
      · exact cassini_step_even_to_odd rfl heven.1
      · show -(negOnePow (k + 1)) = 1
        rw [heven.2]
        rfl
    | inr hodd =>
      refine Or.inl ⟨?_, ?_⟩
      · exact cassini_step_odd_to_even rfl hodd.1
      · show -(negOnePow (k + 1)) = -1
        rw [hodd.2]

theorem cassini_fibZ (n : Nat) :
    fibZ (n + 2) * fibZ n - fibZ (n + 1) * fibZ (n + 1) = negOnePow (n + 1) := by
  rw [fibZ_eq_ofNat (n + 2), fibZ_eq_ofNat (n + 1), fibZ_eq_ofNat n]
  show Int.ofNat (fib (n + 2) * fib n) - Int.ofNat (fib (n + 1) * fib (n + 1)) = negOnePow (n + 1)
  cases cassiniNatAt_all n with
  | inl heven =>
    rw [← heven.1, heven.2]
    exact int_sub_succ_left (fib (n + 2) * fib n)
  | inr hodd =>
    rw [hodd.1, hodd.2]
    exact int_sub_succ_right (fib (n + 1) * fib (n + 1))

theorem det_matPowZ_sigma (n : Nat) :
    matDetZ (matPowZ matSigmaZ n) = negOnePow n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [matPowZ_sigma k]
    exact cassini_fibZ k

end PhysicsTree.Core
