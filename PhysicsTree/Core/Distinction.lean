/-
  PhysicsTree/Core/Distinction.lean
  =================================

  Tier 0 (Zero-Axiom Constructive Core — No Mathlib).
  Formalizes `PROLOGUE.md` §§1–4:
    1. The empty ground `Void` (`∅`) and the first dimensional lift `∅ ⇝ {∅}`.
    2. Universal subset property of `∅` (ultrametric common floor).
    3. High/Low binary distinction (`Mark`).
    4. Canonical search across all 16 binary `2×2` `{0,1}` rules, proving that
       `M_σ = [[1,1],[1,0]]` is the unique minimal normalized irreducible living rule.
-/

namespace PhysicsTree.Core

-- =====================================================================
-- 1.  Nothing by Proxy, Universal Floor, and the First Lift (0d -> 1d)
-- =====================================================================

/-- Proxy for the undifferentiated empty ground `∅`. -/
abbrev Void : Type := Empty

/-- Proxy for the singleton distinction `{∅}` (`0d -> 1d` lift). -/
abbrev SingletonVoid : Type := Unit

/-- Canonical empty-inclusion map `∅ ↪ S` for any type `S`:
    every structure shares the empty floor at its base (`∅ ⊆ S`). -/
def emptyFloor {α : Type} (v : Void) : α :=
  Empty.elim v

/-- Set-theoretic universal floor: the empty predicate `fun _ => False`
    is a sub-predicate of every predicate `P : α → Prop`. -/
theorem empty_subset_all {α : Type} (P : α → Prop) (x : α) (h : False) : P x :=
  False.elim h

/-- The first dimensional lift `∅ ⇝ {∅}` produces a witnessed inhabitant. -/
def liftedWitness : SingletonVoid := ()

/-- Once `{∅}` is formed, two unequal marks exist: `Low` (`∅`) and `High` (`{∅}`). -/
inductive Mark where
  | Low  : Mark
  | High : Mark
  deriving DecidableEq, Repr, Inhabited

theorem distinction_nonempty : Mark.High ≠ Mark.Low := by
  intro h
  exact Mark.noConfusion h

-- =====================================================================
-- 2.  Canonical Search Over All 16 Binary 2×2 Rules (`PROLOGUE.md` §4)
-- =====================================================================

/-- A binary `2×2` substitution/transition matrix `[[a, b], [c, d]]` over `{0, 1}`. -/
structure BinRule2 where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr, Inhabited

def boolToInt (x : Bool) : Int :=
  if x then 1 else 0

def boolToNat (x : Bool) : Nat :=
  if x then 1 else 0

/-- Determinant `a*d - b*c` of a binary `2×2` rule. -/
def ruleDet (r : BinRule2) : Int :=
  boolToInt r.a * boolToInt r.d - boolToInt r.b * boolToInt r.c

/-- Trace `a + d` of a binary `2×2` rule. -/
def ruleTrace (r : BinRule2) : Nat :=
  boolToNat r.a + boolToNat r.d

/-- Total weight `a + b + c + d` (number of active transitions). -/
def ruleWeight (r : BinRule2) : Nat :=
  boolToNat r.a + boolToNat r.b + boolToNat r.c + boolToNat r.d

/-- Unimodularity (`|det M| = 1`): neither state collapses into oblivion. -/
def isUnimodularRule (r : BinRule2) : Bool :=
  (ruleDet r).natAbs == 1

/-- Irreducibility (`b = 1` and `c = 1`): both symbols communicate (`A ↔ B`),
    excluding diagonal (`[[1,0],[0,1]]`) and triangular decouplings. -/
def isIrreducibleRule (r : BinRule2) : Bool :=
  r.b && r.c

/-- Non-sterile growth (`weight ≥ 3`): excludes bare 2-cycle swap `[[0,1],[1,0]]`. -/
def isGrowingRule (r : BinRule2) : Bool :=
  decide (3 ≤ ruleWeight r)

/-- A living minimal rule is unimodular, irreducible, and growth-generating. -/
def isLivingRule (r : BinRule2) : Bool :=
  isUnimodularRule r && isIrreducibleRule r && isGrowingRule r

/-- High-first canonical orientation (`a ≥ d`, placing the branching state first). -/
def isCanonicalOrientation (r : BinRule2) : Bool :=
  decide (boolToNat r.d ≤ boolToNat r.a)

/-- The bare sterile iterator `[[1,0],[0,1]]`. -/
def bareIteratorRule : BinRule2 := ⟨true, false, false, true⟩

/-- The bare sterile flip `[[0,1],[1,0]]`. -/
def bareFlipRule : BinRule2 := ⟨false, true, true, false⟩

/-- The Fibonacci substitution rule `M_σ = [[1,1],[1,0]]` (`A ↦ AB, B ↦ A`). -/
def sigmaBinRule : BinRule2 := ⟨true, true, true, false⟩

/-- The relabeled twin `[[0,1],[1,1]]` (`B ↦ BA, A ↦ B`). -/
def sigmaMirrorRule : BinRule2 := ⟨false, true, true, true⟩

/-- Complete list of all `2^4 = 16` binary `2×2` matrices. -/
def allBinRules : List BinRule2 :=
  [ ⟨false, false, false, false⟩, ⟨false, false, false, true⟩,
    ⟨false, false, true,  false⟩, ⟨false, false, true,  true⟩,
    ⟨false, true,  false, false⟩, ⟨false, true,  false, true⟩,
    ⟨false, true,  true,  false⟩, ⟨false, true,  true,  true⟩,
    ⟨true,  false, false, false⟩, ⟨true,  false, false, true⟩,
    ⟨true,  false, true,  false⟩, ⟨true,  false, true,  true⟩,
    ⟨true,  true,  false, false⟩, ⟨true,  true,  false, true⟩,
    ⟨true,  true,  true,  false⟩, ⟨true,  true,  true,  true⟩ ]

theorem allBinRules_card : allBinRules.length = 16 := rfl

theorem mem_allBinRules (r : BinRule2) : r ∈ allBinRules := by
  cases r with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Out of all 16 binary `2×2` matrices, only `sigmaMirrorRule` and `sigmaBinRule`
    are unimodular, irreducible, and growth-producing. -/
theorem living_rules_classification :
    allBinRules.filter isLivingRule = [sigmaMirrorRule, sigmaBinRule] := by
  decide

/-- The bare iterator `[[1,0],[0,1]]` is unimodular (`det = 1`) but fails irreducibility and growth. -/
theorem bareIterator_sterile :
    isUnimodularRule bareIteratorRule = true ∧ isLivingRule bareIteratorRule = false := by
  decide

/-- `M_σ = [[1,1],[1,0]]` has determinant `-1` (built-in phase flip) and trace `1`. -/
theorem sigmaBinRule_det_trace :
    ruleDet sigmaBinRule = -1 ∧ ruleTrace sigmaBinRule = 1 := by
  decide

/-- Uniqueness of `M_σ` (`thm:sigma-unique`): `sigmaBinRule` is the unique canonically
    oriented living rule among all `2×2` binary rules. -/
theorem sigmaBinRule_unique (r : BinRule2) :
    (isLivingRule r && isCanonicalOrientation r) = true ↔ r = sigmaBinRule := by
  constructor
  · intro h
    cases r with
    | mk a b c d =>
      cases a <;> cases b <;> cases c <;> cases d <;>
        first
        | rfl
        | exact Bool.noConfusion h
  · intro h
    rw [h]
    rfl

end PhysicsTree.Core
