/-
  PhysicsTree/Core/Closure.lean
  =============================

  Tier 0 (Zero-Axiom Constructive Core — No Mathlib).
  Pulls away the Axiom of Foundation (`PROLOGUE.md` §1, §7 and `foundation_theorem.tex`):
    1. Constructive Zermelo hereditary finite sets (`HSet`: `empty` and `insert x y = {x} ∪ y`)
       with strict rank decrease, proving **ZF Regularity (`Acc memH`) as a zero-axiom theorem**.
    2. Constructive Zeckendorf arithmetic (`zeckIndices`) proving every `n : Nat`
       decomposes into non-consecutive Fibonacci numbers (`zeckIndices_sum`,
       `zeckIndices_admissible`) with zero axioms.
    3. Closure spine (`FFC` -> `NST.1..NST.4` -> `GCT` -> `MCT` -> `ECT / Cogito`).
-/

import PhysicsTree.Core.ZPhi

namespace PhysicsTree.Core

-- =====================================================================
-- 1.  Hereditary Finite Sets: ZF Regularity Proved Without Axioms
-- =====================================================================

/-- Constructive hereditary finite sets via Zermelo adjunction `insert x y = {x} ∪ y`. -/
inductive HSet where
  | empty  : HSet
  | insert : HSet → HSet → HSet
  deriving DecidableEq, Repr, Inhabited

/-- Empty ground `∅` and first dimensional lift `{∅}` (`0d -> 1d`). -/
def emptyHSet : HSet := HSet.empty
def singletonEmptyHSet : HSet := HSet.insert HSet.empty HSet.empty

def natMax : Nat → Nat → Nat
  | 0,     b     => b
  | a,     0     => a
  | a + 1, b + 1 => natMax a b + 1

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    cases b with
    | zero => exact Nat.le_refl (k + 1)
    | succ m => exact Nat.succ_le_succ (ih m)

theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by
  induction a generalizing b with
  | zero => exact Nat.le_refl b
  | succ k ih =>
    cases b with
    | zero => exact Nat.zero_le (k + 1)
    | succ m => exact Nat.succ_le_succ (ih m)

/-- Von Neumann / Zermelo rank of a hereditary finite set. -/
def hsetRank : HSet → Nat
  | HSet.empty      => 0
  | HSet.insert x y => natMax (hsetRank x + 1) (hsetRank y)

/-- Set membership `z ∈_H s`. -/
def memH (z : HSet) : HSet → Prop
  | HSet.empty      => False
  | HSet.insert x y => z = x ∨ memH z y

/-- Strict rank descent: `z ∈_H s → rank(z) < rank(s)`. -/
theorem memH_rank_lt {z s : HSet} (h : memH z s) : hsetRank z < hsetRank s := by
  induction s with
  | empty => exact False.elim h
  | insert x y _ ihy =>
    cases h with
    | inl hzx =>
      rw [hzx]
      exact le_natMax_left (hsetRank x + 1) (hsetRank y)
    | inr hzy =>
      exact Nat.lt_of_lt_of_le (ihy hzy) (le_natMax_right (hsetRank x + 1) (hsetRank y))

private theorem acc_memH_aux (bound : Nat) :
    ∀ s : HSet, hsetRank s ≤ bound → Acc memH s := by
  induction bound with
  | zero =>
    intro s hs
    refine Acc.intro s ?_
    intro z hz
    have hlt : hsetRank z < hsetRank s := memH_rank_lt hz
    exact absurd (Nat.lt_of_lt_of_le hlt hs) (Nat.not_lt_zero _)
  | succ b ih =>
    intro s hs
    refine Acc.intro s ?_
    intro z hz
    have hlt : hsetRank z < hsetRank s := memH_rank_lt hz
    exact ih z (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hs))

/-- **ZF Regularity / Axiom of Foundation as a Zero-Axiom Theorem**. -/
theorem zf_regularity_theorem (s : HSet) : Acc memH s :=
  acc_memH_aux (hsetRank s) s (Nat.le_refl _)

theorem no_self_mem (s : HSet) : ¬ memH s s := by
  intro h
  exact Nat.lt_irrefl (hsetRank s) (memH_rank_lt h)

theorem no_mem_two_cycle (x y : HSet) (hxy : memH x y) (hyx : memH y x) : False :=
  Nat.lt_irrefl (hsetRank x) (Nat.lt_trans (memH_rank_lt hxy) (memH_rank_lt hyx))

-- =====================================================================
-- 2.  Constructive Zeckendorf Representation (`PROLOGUE.md` §5)
-- =====================================================================

def zeckGreedy : Nat → Nat → List Nat
  | 0,     _   => []
  | m + 1, rem =>
    cond (decide (fib (m + 2) ≤ rem))
      ((m + 2) :: zeckGreedy m (rem - fib (m + 2)))
      (zeckGreedy m rem)

theorem zeckGreedy_zero (rem : Nat) : zeckGreedy 0 rem = [] := rfl

theorem zeckGreedy_succ (m rem : Nat) :
    zeckGreedy (m + 1) rem =
      cond (decide (fib (m + 2) ≤ rem))
        ((m + 2) :: zeckGreedy m (rem - fib (m + 2)))
        (zeckGreedy m rem) := rfl

def zeckIndices (n : Nat) : List Nat :=
  zeckGreedy n n

def zeckSum : List Nat → Nat
  | []      => 0
  | i :: tl => fib i + zeckSum tl

def isZeckAdmissible : List Nat → Bool
  | []           => true
  | [i]          => decide (2 ≤ i)
  | i :: j :: tl => decide (j + 2 ≤ i) && isZeckAdmissible (j :: tl)

private theorem nat_add_sub_of_le {a b : Nat} (h : a ≤ b) : a + (b - a) = b := by
  induction a generalizing b with
  | zero => exact nat_zero_add b
  | succ k ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero k)
    | succ m =>
      have hkm : k ≤ m := Nat.le_of_succ_le_succ h
      rw [nat_succ_sub_succ m k, nat_succ_add k (m - k), ih hkm]

private theorem nat_sub_lt_of_lt_add {r a b : Nat} (h : r < a + b) (ha : a ≤ r) :
    r - a < b := by
  have heq : a + (r - a) = r := nat_add_sub_of_le ha
  have hlt : a + (r - a) < a + b := by rw [heq]; exact h
  exact Nat.lt_of_add_lt_add_left hlt

theorem zeckGreedy_sum (k rem : Nat) (hrem : rem < fib (k + 2)) :
    zeckSum (zeckGreedy k rem) = rem := by
  induction k generalizing rem with
  | zero =>
    cases rem with
    | zero => rfl
    | succ r =>
      exact absurd hrem (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le r)))
  | succ m ih =>
    rw [zeckGreedy_succ]
    match (inferInstance : Decidable (fib (m + 2) ≤ rem)) with
    | isTrue hle =>
      rw [decide_eq_true hle]
      have hsub : rem - fib (m + 2) < fib (m + 1) := nat_sub_lt_of_lt_add hrem hle
      have hmono : fib (m + 1) ≤ fib (m + 2) := by
        cases m with
        | zero => decide
        | succ m' => exact Nat.le_add_right (fib (m' + 2)) (fib (m' + 1))
      have hlt : rem - fib (m + 2) < fib (m + 2) := Nat.lt_of_lt_of_le hsub hmono
      show fib (m + 2) + zeckSum (zeckGreedy m (rem - fib (m + 2))) = rem
      rw [ih (rem - fib (m + 2)) hlt]
      exact nat_add_sub_of_le hle
    | isFalse hle =>
      rw [decide_eq_false hle]
      exact ih rem (Nat.lt_of_not_le hle)

theorem nat_lt_fib_plus_two (n : Nat) : n < fib (n + 2) := by
  induction n with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hpos : 1 ≤ fib (m + 2) := fib_pos (m + 1)
      show (m + 1) + 1 < fib (m + 3) + fib (m + 2)
      exact Nat.add_lt_add_of_lt_of_le ih hpos

/-- **Zeckendorf Sum Theorem (All `n : Nat`, Zero Axioms)**. -/
theorem zeckIndices_sum (n : Nat) : zeckSum (zeckIndices n) = n :=
  zeckGreedy_sum n n (nat_lt_fib_plus_two n)

theorem zeckGreedy_head_le (k rem i : Nat) (tl : List Nat)
    (heq : zeckGreedy k rem = i :: tl) : i ≤ k + 1 := by
  induction k generalizing rem i tl with
  | zero =>
    rw [zeckGreedy_zero] at heq
    nomatch heq
  | succ m ih =>
    rw [zeckGreedy_succ] at heq
    match (inferInstance : Decidable (fib (m + 2) ≤ rem)) with
    | isTrue hle =>
      rw [decide_eq_true hle] at heq
      injection heq with hi _
      rw [← hi]
      exact Nat.le_refl (m + 2)
    | isFalse hle =>
      rw [decide_eq_false hle] at heq
      exact Nat.le_trans (ih rem i tl heq) (Nat.le_succ (m + 1))

theorem zeckGreedy_admissible (k rem : Nat) (hrem : rem < fib (k + 2)) :
    isZeckAdmissible (zeckGreedy k rem) = true := by
  induction k using Nat.strongRecOn generalizing rem with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      rw [zeckGreedy_succ]
      match (inferInstance : Decidable (fib 2 ≤ rem)) with
      | isTrue hle => rw [decide_eq_true hle]; rfl
      | isFalse hle => rw [decide_eq_false hle]; rfl
    | m + 2 =>
      rw [zeckGreedy_succ]
      match (inferInstance : Decidable (fib (m + 3) ≤ rem)) with
      | isFalse hle =>
        rw [decide_eq_false hle]
        have hm1_lt : m + 1 < m + 2 := Nat.lt_succ_self (m + 1)
        exact ih (m + 1) hm1_lt rem (Nat.lt_of_not_le hle)
      | isTrue hle =>
        rw [decide_eq_true hle]
        have hsub : rem - fib (m + 3) < fib (m + 2) := nat_sub_lt_of_lt_add hrem hle
        have hnot : ¬ (fib (m + 2) ≤ rem - fib (m + 3)) := Nat.not_le_of_gt hsub
        have hskip : zeckGreedy (m + 1) (rem - fib (m + 3)) = zeckGreedy m (rem - fib (m + 3)) := by
          rw [zeckGreedy_succ, decide_eq_false hnot]
          rfl
        show isZeckAdmissible ((m + 3) :: zeckGreedy (m + 1) (rem - fib (m + 3))) = true
        rw [hskip]
        have hm_lt : m < m + 2 := Nat.lt_trans (Nat.lt_succ_self m) (Nat.lt_succ_self (m + 1))
        have hadm : isZeckAdmissible (zeckGreedy m (rem - fib (m + 3))) = true :=
          ih m hm_lt (rem - fib (m + 3)) hsub
        cases htail : zeckGreedy m (rem - fib (m + 3)) with
        | nil =>
          exact decide_eq_true (Nat.le_add_left 2 (m + 1))
        | cons j jtl =>
          have hj : j ≤ m + 1 := zeckGreedy_head_le m (rem - fib (m + 3)) j jtl htail
          have hgap : j + 2 ≤ m + 3 := Nat.add_le_add_right hj 2
          rw [htail] at hadm
          show (decide (j + 2 ≤ m + 3) && isZeckAdmissible (j :: jtl)) = true
          rw [decide_eq_true hgap, hadm]
          rfl

/-- **Zeckendorf Admissibility Theorem (All `n : Nat`, Zero Axioms)**. -/
theorem zeckIndices_admissible (n : Nat) : isZeckAdmissible (zeckIndices n) = true :=
  zeckGreedy_admissible n n (nat_lt_fib_plus_two n)

-- =====================================================================
-- 3.  VSigma Closure Spine (`FFC` -> `NST` -> `GCT` -> `MCT` -> `ECT`)
-- =====================================================================

def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0,     x => x
  | n + 1, x => iterFn f n (f x)

theorem iterFn_succ_right {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterFn f (n + 1) x = f (iterFn f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ _ ih => exact ih (f x)

inductive VSigma where
  | Word : Nat → VSigma
  | Zeck : Nat → VSigma
  | Berg : Nat → VSigma
  deriving DecidableEq, Repr, Inhabited

def layerRank : VSigma → Nat
  | VSigma.Word n => n
  | VSigma.Zeck n => n
  | VSigma.Berg n => n

def descent : VSigma → VSigma
  | VSigma.Word 0       => VSigma.Word 0
  | VSigma.Word (n + 1) => VSigma.Word n
  | VSigma.Zeck 0       => VSigma.Zeck 0
  | VSigma.Zeck (n + 1) => VSigma.Zeck n
  | VSigma.Berg 0       => VSigma.Berg 0
  | VSigma.Berg (n + 1) => VSigma.Berg n

def isLayerZero : VSigma → Prop
  | VSigma.Word n => n = 0
  | VSigma.Zeck n => n = 0
  | VSigma.Berg n => n = 0

def sigmaStep (y x : VSigma) : Prop :=
  y = descent x ∧ 0 < layerRank x

theorem sigmaStep_rank_lt {y x : VSigma} (h : sigmaStep y x) :
    layerRank y < layerRank x := by
  rcases h with ⟨hy, hpos⟩
  rw [hy]
  cases x with
  | Word n =>
    cases n with
    | zero => exact absurd hpos (Nat.lt_irrefl 0)
    | succ k => exact Nat.lt_succ_self k
  | Zeck n =>
    cases n with
    | zero => exact absurd hpos (Nat.lt_irrefl 0)
    | succ k => exact Nat.lt_succ_self k
  | Berg n =>
    cases n with
    | zero => exact absurd hpos (Nat.lt_irrefl 0)
    | succ k => exact Nat.lt_succ_self k

private theorem acc_sigmaStep_aux (bound : Nat) :
    ∀ x : VSigma, layerRank x ≤ bound → Acc sigmaStep x := by
  induction bound with
  | zero =>
    intro x hx
    refine Acc.intro x ?_
    intro y hy
    have hlt : layerRank y < layerRank x := sigmaStep_rank_lt hy
    exact absurd (Nat.lt_of_lt_of_le hlt hx) (Nat.not_lt_zero _)
  | succ b ih =>
    intro x hx
    refine Acc.intro x ?_
    intro y hy
    have hlt : layerRank y < layerRank x := sigmaStep_rank_lt hy
    exact ih y (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hx))

theorem ffc_wellFounded (x : VSigma) : Acc sigmaStep x :=
  acc_sigmaStep_aux (layerRank x) x (Nat.le_refl _)

theorem iter_descent_word (n : Nat) : iterFn descent n (VSigma.Word n) = VSigma.Word 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem iter_descent_zeck (n : Nat) : iterFn descent n (VSigma.Zeck n) = VSigma.Zeck 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem iter_descent_berg (n : Nat) : iterFn descent n (VSigma.Berg n) = VSigma.Berg 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem nst_sink (x : VSigma) :
    isLayerZero (iterFn descent (layerRank x) x) ∧
    iterFn descent (layerRank x) x = iterFn descent (layerRank x + 1) x := by
  cases x with
  | Word n =>
    show isLayerZero (iterFn descent n (VSigma.Word n)) ∧
         iterFn descent n (VSigma.Word n) = iterFn descent (n + 1) (VSigma.Word n)
    refine ⟨?_, ?_⟩
    · rw [iter_descent_word n]; rfl
    · rw [iterFn_succ_right, iter_descent_word n]; rfl
  | Zeck n =>
    show isLayerZero (iterFn descent n (VSigma.Zeck n)) ∧
         iterFn descent n (VSigma.Zeck n) = iterFn descent (n + 1) (VSigma.Zeck n)
    refine ⟨?_, ?_⟩
    · rw [iter_descent_zeck n]; rfl
    · rw [iterFn_succ_right, iter_descent_zeck n]; rfl
  | Berg n =>
    show isLayerZero (iterFn descent n (VSigma.Berg n)) ∧
         iterFn descent n (VSigma.Berg n) = iterFn descent (n + 1) (VSigma.Berg n)
    refine ⟨?_, ?_⟩
    · rw [iter_descent_berg n]; rfl
    · rw [iterFn_succ_right, iter_descent_berg n]; rfl

theorem length_le_sigmaApply (w : Word) : w.length ≤ (sigmaApply w).length := by
  induction w with
  | nil => exact Nat.le_refl 0
  | cons l tl ih =>
    cases l with
    | A =>
      show tl.length + 1 ≤ (sigmaApply tl).length + 2
      exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_succ _)
    | B =>
      show tl.length + 1 ≤ (sigmaApply tl).length + 1
      exact Nat.succ_le_succ ih

theorem nst_unique_fixed_word (w : Word) : sigmaApply w = w ↔ w = [] := by
  constructor
  · intro h
    cases w with
    | nil => rfl
    | cons l tl =>
      cases l with
      | A =>
        have hlen : (sigmaApply (Letter.A :: tl)).length = (Letter.A :: tl).length :=
          congrArg List.length h
        have hge : tl.length + 2 ≤ (sigmaApply tl).length + 2 :=
          Nat.add_le_add_right (length_le_sigmaApply tl) 2
        have hlt : tl.length + 1 < tl.length + 2 := Nat.lt_succ_self (tl.length + 1)
        have hbad : tl.length + 1 < tl.length + 1 :=
          Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt hge) (Nat.le_of_eq hlen)
        exact absurd hbad (Nat.lt_irrefl _)
      | B =>
        injection h with hhead _
        exact Letter.noConfusion hhead
  · intro h
    rw [h]
    rfl

def vertInd (p v : Nat) : Int := cond (p == v) 1 0

def boundary2TriangleCoeff (v0 v1 v2 p : Nat) : Int :=
  (vertInd p v2 - vertInd p v1)
  - (vertInd p v2 - vertInd p v0)
  + (vertInd p v1 - vertInd p v0)

theorem nst_boundary_sq_zero_triangle (v0 v1 v2 p : Nat) :
    boundary2TriangleCoeff v0 v1 v2 p = 0 := by
  unfold boundary2TriangleCoeff vertInd
  cases (p == v0) <;> cases (p == v1) <;> cases (p == v2) <;> rfl

def edgeInd (a b x y : Nat) : Int := cond (a == x && b == y) 1 0

def boundary2TetraEdgeCoeff (v0 v1 v2 v3 a b : Nat) : Int :=
  (edgeInd a b v2 v3 - edgeInd a b v1 v3 + edgeInd a b v1 v2)
  - (edgeInd a b v2 v3 - edgeInd a b v0 v3 + edgeInd a b v0 v2)
  + (edgeInd a b v1 v3 - edgeInd a b v0 v3 + edgeInd a b v0 v1)
  - (edgeInd a b v1 v2 - edgeInd a b v0 v2 + edgeInd a b v0 v1)

theorem nst_boundary_sq_zero_tetra (v0 v1 v2 v3 a b : Nat) :
    boundary2TetraEdgeCoeff v0 v1 v2 v3 a b = 0 := by
  unfold boundary2TetraEdgeCoeff edgeInd
  generalize (a == v2 && b == v3) = e23
  generalize (a == v1 && b == v3) = e13
  generalize (a == v1 && b == v2) = e12
  generalize (a == v0 && b == v3) = e03
  generalize (a == v0 && b == v2) = e02
  generalize (a == v0 && b == v1) = e01
  cases e23 <;> cases e13 <;> cases e12 <;> cases e03 <;> cases e02 <;> cases e01 <;> rfl

structure PointedDynamics where
  D             : Type
  zero          : D
  succZero      : D
  step          : D → D
  zero_fixed    : step zero = zero
  distinguished : succZero ≠ zero

def canonicalOrbit (P : PointedDynamics) : Nat → P.D
  | 0     => P.succZero
  | n + 1 => P.step (canonicalOrbit P n)

theorem cogito_initial_unique (P : PointedDynamics) (f : Nat → P.D)
    (h0 : f 0 = P.succZero) (hstep : ∀ n : Nat, f (n + 1) = P.step (f n)) :
    ∀ n : Nat, f n = canonicalOrbit P n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    rw [hstep k, ih]
    rfl

theorem meta_closure_ouroboros :
    (∀ s : HSet, Acc memH s) ∧
    (∀ x : VSigma, Acc sigmaStep x) ∧
    (∀ w : Word, sigmaApply w = w ↔ w = []) ∧
    (∀ x : VSigma, isLayerZero (iterFn descent (layerRank x) x)) := by
  refine ⟨zf_regularity_theorem, ffc_wellFounded, nst_unique_fixed_word, ?_⟩
  intro x
  exact (nst_sink x).1

end PhysicsTree.Core
