/-
  PhysicsTree/Core/McKay.lean
  ===========================

  Tier 0 (Zero-Axiom Constructive Core — No Mathlib).
  Formalizes the McKay correspondence, binary polyhedral groups, Pisano period lock,
  binary icosahedral group `2I ≅ SL(2, 𝔽_5)`, and affine `Ẽ_8`:
    1. Chiral GUT `C`-menu `C = 15 * k` (`k ∈ {1, 3, 4, 8, 12, 24}` ↔ `{e}, A_2, A_3, D_4, D_5, E_6`)
       and Pisano period theorem `π(9) = 24 = |2T|` (`thm:c-menu-mckay`, `thm:pisano-mckay`).
    2. Constructive enumeration of `2I = SL(2, 𝔽_5)`:
       - Exact group order `|SL(2, 𝔽_5)| = 120` proved by kernel `decide`.
       - Central spinor flip `-I = [[4,0],[0,4]]` (`(-I)² = I`), rotational quotient
         `|I| = |A_5| = 60 = 12 * 5 = dimGSM * F_5` (12 icosahedral vertices × `F_5` stabilizer).
    3. Exact McKay `2I ↔ Ẽ_8` Affine Cartan Null-Vector Theorem:
       - The 9 irreducible representation dimensions of `2I`,
         `d_2I = [1, 2, 3, 4, 5, 6, 4, 2, 3]`, satisfy:
         (a) Burnside sum of squares `∑ d_i² = 120 = |2I|`,
         (b) Coxeter sum of Kac marks `∑ d_i = 30 = h(E_8)` (`rank E_8 = 8 = F_6`, `dim E_8 = 248`),
         (c) Exact null-vector identity `A_{Ẽ_8} · d_2I = 0` (`2 d_i = ∑_{j ~ i} d_j`),
             i.e. tensoring with the 2D spinor rep of `2I` reproduces the `Ẽ_8` graph!
    4. Chiral vs Spatial Dichotomy: `2T ↔ Ẽ_6` (`d_2T = [1,2,3,2,1,2,1]`, `∑ d_i² = 24`,
       `Z(E_6) = ℤ_3` complex chiral reps) closes the SM GUT `C`-menu, while `2I ↔ Ẽ_8`
       (`Z(E_8) = {1}`, self-dual unimodular lattice of rank `F_6 = 8`) governs the
       spatial icosahedral shell and rank-8 geometric ceiling.
-/

import PhysicsTree.Core.Hierarchy

set_option maxRecDepth 4096

namespace PhysicsTree.Core

-- =====================================================================
-- 1.  Chiral GUT `C`-Menu & Pisano Lock `π(9) = 24 = |2T|`
-- =====================================================================

/-- Binary polyhedral subgroup orders in the chiral GUT `C`-menu (`thm:c-menu-mckay`). -/
def cMenuSubgroupOrders : List Nat := [1, 3, 4, 8, 12, 24]

/-- Symmetric square multiplier `dim Sym²(ℂ⁵) = C(6, 2) = 15`. -/
def sym2FiveDim : Nat := 15

def cMenuValues : List Nat :=
  cMenuSubgroupOrders.map (fun k => sym2FiveDim * k)

theorem cMenu_values_eq : cMenuValues = [15, 45, 60, 120, 180, 360] := rfl

/-- Fibonacci modular pair `(F_n mod m, F_{n+1} mod m)` for Pisano period computation. -/
def fibModPair (m : Nat) : Nat → Nat × Nat
  | 0     => (0, 1 % m)
  | n + 1 =>
    let pq := fibModPair m n
    (pq.2, (pq.1 + pq.2) % m)

/-- Checks that `p > 0` is the exact minimal period of `(F_n mod m)` returning to `(0, 1)`. -/
def isExactPisanoPeriod (m p : Nat) : Bool :=
  decide (0 < p) &&
  (fibModPair m p == (0, 1 % m)) &&
  ((List.range (p - 1)).all fun k => fibModPair m (k + 1) != (0, 1 % m))

/-- **Pisano–McKay Theorem (`thm:pisano-mckay`, Zero Axioms)**:
    The exact Pisano period of Fibonacci numbers modulo `9` is `24 = |2T|` (`E_6` binary tetrahedral order). -/
theorem pisano_nine_eq_binary_tetrahedral :
    isExactPisanoPeriod 9 24 = true := by
  decide

-- =====================================================================
-- 2.  Constructive Binary Icosahedral Group `2I = SL(2, 𝔽_5)` (`|2I| = 120`)
-- =====================================================================

/-- `2×2` matrix `[[a, b], [c, d]]` with entries in `𝔽_5 = {0, 1, 2, 3, 4}`. -/
structure Mat2F5 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr, Inhabited

def detMod5 (M : Mat2F5) : Nat :=
  (M.a * M.d + 25 - (M.b * M.c) % 5) % 5

def mulMat2F5 (X Y : Mat2F5) : Mat2F5 :=
  ⟨(X.a * Y.a + X.b * Y.c) % 5,
   (X.a * Y.b + X.b * Y.d) % 5,
   (X.c * Y.a + X.d * Y.c) % 5,
   (X.c * Y.b + X.d * Y.d) % 5⟩

def idMat2F5 : Mat2F5 := ⟨1, 0, 0, 1⟩
def spinorNegIdF5 : Mat2F5 := ⟨4, 0, 0, 4⟩

def f5Vals : List Nat := [0, 1, 2, 3, 4]

def allMat2F5 : List Mat2F5 :=
  f5Vals.flatMap fun a =>
    f5Vals.flatMap fun b =>
      f5Vals.flatMap fun c =>
        f5Vals.map fun d => ⟨a, b, c, d⟩

/-- Explicit enumeration of the binary icosahedral group `2I ≅ SL(2, 𝔽_5)`. -/
def binaryIcosahedral2I : List Mat2F5 :=
  allMat2F5.filter (fun M => detMod5 M == 1)

/-- **Binary Icosahedral Group Order & Spinor Structure Theorem (Zero Axioms)**:
    1. `|allMat2F5| = 625`.
    2. `|2I| = |SL(2, 𝔽_5)| = 120`.
    3. `-I` lies in `2I`, `-I ≠ I`, and `(-I)² = I` (central `ℤ_2` spinor kernel).
    4. Rotational icosahedral quotient order `120 / 2 = 60 = 12 * 5 = dimGSM * F_5`
       (12 icosahedral shell vertices with `F_5 = 5` vertex rotational symmetry). -/
theorem binary_icosahedral_2I_order_and_center :
    allMat2F5.length = 625 ∧
    binaryIcosahedral2I.length = 120 ∧
    binaryIcosahedral2I.contains spinorNegIdF5 = true ∧
    spinorNegIdF5 ≠ idMat2F5 ∧
    mulMat2F5 spinorNegIdF5 spinorNegIdF5 = idMat2F5 ∧
    binaryIcosahedral2I.length = 2 * dimGSM * dimKaluzaKlein :=
  ⟨rfl, rfl, rfl, by decide, rfl, rfl⟩

-- =====================================================================
-- 3.  McKay Correspondence: `2T ↔ Ẽ_6` and `2I ↔ Ẽ_8` Affine Null Vectors
-- =====================================================================

def listSum : List Nat → Nat
  | []      => 0
  | x :: tl => x + listSum tl

def listSumSq : List Nat → Nat
  | []      => 0
  | x :: tl => x * x + listSumSq tl

def dotInt : List Int → List Int → Int
  | [],      _       => 0
  | _,       []      => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

def matVecInt (rows : List (List Int)) (v : List Int) : List Int :=
  rows.map (fun r => dotInt r v)

/-- Irreducible representation dimensions of `2I` ordered along the `Ẽ_8` tree:
    - Arm 3 (length 5, starting at trivial rep `1`): `d_0=1, d_1=2, d_2=3, d_3=4, d_4=5`
    - Central trivalent hub: `d_5=6`
    - Arm 2 (length 2): `d_6=4, d_7=2`
    - Arm 1 (length 1): `d_8=3`. -/
def irrepDims2I : List Nat := [1, 2, 3, 4, 5, 6, 4, 2, 3]

/-- `9×9` Affine `Ẽ_8` Cartan matrix `A_{Ẽ_8} = 2 I_9 - Adj(Γ_{2I})` in node order `0..8`:
    edges `(0-1), (1-2), (2-3), (3-4), (4-5), (5-6), (6-7), (5-8)`. -/
def affineE8Cartan : List (List Int) :=
  [ [ 2, -1,  0,  0,  0,  0,  0,  0,  0],
    [-1,  2, -1,  0,  0,  0,  0,  0,  0],
    [ 0, -1,  2, -1,  0,  0,  0,  0,  0],
    [ 0,  0, -1,  2, -1,  0,  0,  0,  0],
    [ 0,  0,  0, -1,  2, -1,  0,  0,  0],
    [ 0,  0,  0,  0, -1,  2, -1,  0, -1],
    [ 0,  0,  0,  0,  0, -1,  2, -1,  0],
    [ 0,  0,  0,  0,  0,  0, -1,  2,  0],
    [ 0,  0,  0,  0,  0, -1,  0,  0,  2] ]

/-- Irreducible representation dimensions of `2T` (`|2T| = 24`) ordered along `Ẽ_6`:
    central hub `3` (`node 0`) with three arms `(2, 1)` (`1-2`, `3-4`, `5-6`). -/
def irrepDims2T : List Nat := [3, 2, 1, 2, 1, 2, 1]

def affineE6Cartan : List (List Int) :=
  [ [ 2, -1,  0, -1,  0, -1,  0],
    [-1,  2, -1,  0,  0,  0,  0],
    [ 0, -1,  2,  0,  0,  0,  0],
    [-1,  0,  0,  2, -1,  0,  0],
    [ 0,  0,  0, -1,  2,  0,  0],
    [-1,  0,  0,  0,  0,  2, -1],
    [ 0,  0,  0,  0,  0, -1,  2] ]

/-- **McKay `2I ↔ Ẽ_8` and `2T ↔ Ẽ_6` Correspondence Theorem (Zero Axioms)**:
    1. `2I` has `9` irreps (`rank(E_8) + 1 = F_6 + 1 = 9`), `∑ d_i² = 120 = |2I|`,
       `∑ d_i = 30 = h(E_8)` (Coxeter number of `E_8`), `dim(E_8) = F_6 * (30 + 1) = 248`,
       and `A_{Ẽ_8} · d_{2I} = 0` (`d_{2I}` is the exact Kac null-vector of `Ẽ_8`).
    2. `2T` has `7` irreps (`rank(E_6) + 1 = 7`), `∑ d_i² = 24 = |2T| = π(9)`,
       `∑ d_i = 12 = h(E_6) = dimGSM`, and `A_{Ẽ_6} · d_{2T} = 0`.
    3. Determinant / center index (`|Z(E_6)| = 3` chiral complex vs `|Z(E_8)| = 1` self-dual):
       `E_6` has `3` simple-label-`1` outer tips (`count 1 irrepDims2T = 3`), whereas
       `Ẽ_8` has `1` unique tip of label `1` (`count 1 irrepDims2I = 1`, trivial center!). -/
theorem mckay_2I_E8_and_2T_E6_theorem :
    irrepDims2I.length = fib 6 + 1 ∧
    listSumSq irrepDims2I = binaryIcosahedral2I.length ∧
    listSum irrepDims2I = 30 ∧
    fib 6 * (listSum irrepDims2I + 1) = lieDim CartanFamily.E8 ∧
    matVecInt affineE8Cartan (irrepDims2I.map Int.ofNat) = [0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    listSumSq irrepDims2T = 24 ∧
    listSum irrepDims2T = dimGSM ∧
    matVecInt affineE6Cartan (irrepDims2T.map Int.ofNat) = [0, 0, 0, 0, 0, 0, 0] ∧
    (irrepDims2T.filter (· == 1)).length = 3 ∧
    (irrepDims2I.filter (· == 1)).length = 1 := by
  decide

end PhysicsTree.Core
