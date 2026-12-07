/-
  PhysicsTree/Core/IcosianShell.lean

  The regular icosahedron has twelve vertices in `ℤ[φ]³`, the cyclic orbit of
  `(0, ±1, ±φ)`. Each has squared length `2 + φ`. The sum of coordinates, the
  golden-axis projection, lands on the four points `±1 ± φ`.

  The three inverse gauge couplings are the quadratic mirror on `m ∈ {-1, 0, +1}`:
  `p(m) = L₄(1 - m²) - F₃ m`, `q(m) = L₃ m²`, hence `(2, 4)`, `(7, 0)`, `(-2, 4)`.
  The shell and the quadratic share the spine counts `12`, `L₃ = 4`, and `L₄ = 7`.
  The rotational icosahedral cover has order `2 * 12 * 5 = 120`.
-/

import PhysicsTree.Core.Hierarchy

namespace PhysicsTree.Core

abbrev IcosVertex := ZPhi × ZPhi × ZPhi

def zphiSq (x : ZPhi) : ZPhi :=
  zphiMul x x

def icosNormSq (v : IcosVertex) : ZPhi :=
  zphiAdd (zphiAdd (zphiSq v.1) (zphiSq v.2.1)) (zphiSq v.2.2)

/-- Sum of coordinates: the projection onto the golden axis `1 + φ`. -/
def icosGolden (v : IcosVertex) : ZPhi :=
  zphiAdd (zphiAdd v.1 v.2.1) v.2.2

def icosSigns : List Int := [1, -1]

def icosVertices : List IcosVertex :=
  icosSigns.flatMap fun s =>
    icosSigns.flatMap fun t =>
      [ (zphiZero, zphiOfInt s, ⟨0, t⟩),
        (zphiOfInt s, ⟨0, t⟩, zphiZero),
        (⟨0, t⟩, zphiZero, zphiOfInt s) ]

def icosSeed : IcosVertex :=
  (zphiZero, zphiOne, phiZ)

theorem icosSeed_is_vertex :
    icosGolden icosSeed = ⟨1, 1⟩ ∧
    icosNormSq icosSeed = ⟨2, 1⟩ := by
  decide

/-- Every shell vector has length-squared `2 + φ`, and its golden-axis
    projection is one of `±1 ± φ`. There are `dim G_SM = 12` of them. -/
theorem icoshell_golden_axis :
    icosVertices.length = dimGSM ∧
    (icosVertices.all fun v => icosNormSq v == ⟨2, 1⟩) = true ∧
    (icosVertices.all fun v =>
      let s := icosGolden v
      (s == ⟨1, 1⟩ || s == ⟨1, -1⟩ || s == ⟨-1, 1⟩ || s == ⟨-1, -1⟩)) = true ∧
    2 * icosVertices.length * dimKaluzaKlein = 120 := by
  decide

/-- Gauge address on the mirror line. `m = -1, 0, +1` reads `U(1)`, `SU(2)`, `SU(3)`. -/
def gaugeMirrorAddress (m : Int) : Int × Int :=
  (Int.ofNat energyRung * (1 - m * m) - Int.ofNat (fib 3) * m,
   Int.ofNat dimSpacetime * (m * m))

theorem gauge_mirror_three_factors :
    gaugeMirrorAddress (-1) = (Int.ofNat (fib 3), Int.ofNat dimSpacetime) ∧
    gaugeMirrorAddress 0 = (Int.ofNat energyRung, 0) ∧
    gaugeMirrorAddress 1 = (-(Int.ofNat (fib 3)), Int.ofNat dimSpacetime) := by
  decide

/-- Anti-diagonal address `(k, -k) = k(1 - φ)`. -/
def antiDiagonal (k : Nat) : Int × Int :=
  (Int.ofNat k, -(Int.ofNat k))

/-- Down-type generation polynomial `(F₄ g, g(g+1)/2)`. -/
def downAddress (g : Nat) : Int × Int :=
  (Int.ofNat (fib 4 * g), Int.ofNat (g * (g + 1) / 2))

/-- Lepton generation polynomial `(-(g-1)(g-F₅), -(g-1)(g-L₄))`. -/
def leptonAddress (g : Nat) : Int × Int :=
  let d : Int := Int.ofNat g - 1
  (-d * (Int.ofNat g - Int.ofNat (fib 5)),
   -d * (Int.ofNat g - Int.ofNat energyRung))

/-- Up-type generation polynomial `(-F₆ g² + F₉ g - D, 2(g-1)(2g-3))`. -/
def upAddress (g : Nat) : Int × Int :=
  (-(Int.ofNat (fib 6)) * Int.ofNat (g * g) + Int.ofNat (fib 9) * Int.ofNat g
      - Int.ofNat D_atom,
   2 * (Int.ofNat g - 1) * (2 * Int.ofNat g - 3))

/-- `v/m_e` is the top address plus the address of `√2`, `(L₃, -F₃)`. -/
def vevAddress : Int × Int :=
  let (p, q) := upAddress 3
  (p + Int.ofNat dimSpacetime, q - Int.ofNat (fib 3))

/-- Atmospheric splitting, anchored at `N_hier - (L₅ + F₇)`. -/
def nuAtmospheric : Int × Int :=
  (-(Int.ofNat (N_hier - lucas 5 - massRung)), 0)

/-- Solar splitting, anchored at `N_hier - (L₄ + F₆)`, plus one power of `φ`. -/
def nuSolar : Int × Int :=
  (-(Int.ofNat (N_hier - energyRung - fib 6)), 1)

/-- Mass-squared ratio `(-L₃, L₄)`. -/
def nuRatio : Int × Int :=
  (-(Int.ofNat dimSpacetime), Int.ofNat energyRung)

/-- Two leading pairs lie on one branch when both coordinates agree. -/
def sameBranch (a b : Int × Int) : Bool :=
  intEq a.1 b.1 && intEq a.2 b.2

/-- Distance of leading pairs: `0` on one branch, `1` on a root split. -/
def branchDistance (a b : Int × Int) : Nat :=
  cond (sameBranch a b) 0 1

theorem natBeqRefl : ∀ n : Nat, (n == n) = true
  | 0 => rfl
  | n + 1 => natBeqRefl n

theorem intEq_refl : ∀ n : Int, intEq n n = true
  | Int.ofNat n => natBeqRefl n
  | Int.negSucc n => natBeqRefl n

theorem intEq_eq_of_true {a b : Int} (h : intEq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
    | negSucc _ => nomatch h
  | negSucc m =>
    cases b with
    | ofNat _ => nomatch h
    | negSucc n => exact congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)

theorem sameBranch_refl (a : Int × Int) : sameBranch a a = true := by
  unfold sameBranch
  rw [intEq_refl a.1, intEq_refl a.2]
  rfl

theorem sameBranch_eq {a b : Int × Int} (h : sameBranch a b = true) : a = b := by
  unfold sameBranch at h
  have h1 : intEq a.1 b.1 = true := by
    cases h1 : intEq a.1 b.1 with
    | false =>
      rw [h1] at h
      nomatch h
    | true => rfl
  rw [h1] at h
  exact Prod.ext (intEq_eq_of_true h1) (intEq_eq_of_true h)

/-- Leading-pair distance is an ultrametric: a shared branch forces the
    third leg to be no farther than the longer of the other two. -/
theorem branchDistance_strong_triangle (a b c : Int × Int) :
    branchDistance a c ≤ natMax (branchDistance a b) (branchDistance b c) := by
  unfold branchDistance
  cases hac : sameBranch a c with
  | true =>
    exact Nat.zero_le _
  | false =>
    cases hab : sameBranch a b with
    | false =>
      exact le_natMax_left 1 _
    | true =>
      cases hbc : sameBranch b c with
      | false =>
        exact le_natMax_right 0 1
      | true =>
        have : sameBranch a c = true := by
          rw [(sameBranch_eq hab).trans (sameBranch_eq hbc), sameBranch_refl]
        rw [this] at hac
        nomatch hac

/-- Residual count and address anchor.

`A₄` has dimension `24`, rank `4`, and minimal representation `5`, so
`24 * 4 - 5 = 91 = N_hier`. The centralizer count `3² + 2² - 1` equals
`dim G_SM = 12`, and the complement in the adjoint has that same
dimension, matching the icosahedral shell. The three residual factors
carry the gauge-mirror addresses. The neutrino rows are the offsets of
`N_hier`. Distinct leading pairs are at distance `1`, and that distance
satisfies the strong triangle inequality. -/
theorem residual_algebra_address_anchor :
    lieDim (CartanFamily.A 4) = 24 ∧
    lieRank (CartanFamily.A 4) = dimSpacetime ∧
    lieMinRepDim (CartanFamily.A 4) = dimKaluzaKlein ∧
    lieDim (CartanFamily.A 4) * lieRank (CartanFamily.A 4)
      - lieMinRepDim (CartanFamily.A 4) = N_hier ∧
    lieMinRepDim (CartanFamily.A 4) - lieRank (CartanFamily.A 4) = 1 ∧
    (3 * 3 + 2 * 2 - 1) = dimGSM ∧
    lieDim (CartanFamily.A 4) - dimGSM = dimGSM ∧
    icosVertices.length = dimGSM ∧
    gaugeMirrorAddress (-1) = (Int.ofNat (fib 3), Int.ofNat dimSpacetime) ∧
    gaugeMirrorAddress 0 = (Int.ofNat energyRung, 0) ∧
    gaugeMirrorAddress 1 = (-(Int.ofNat (fib 3)), Int.ofNat dimSpacetime) ∧
    branchDistance (gaugeMirrorAddress (-1)) (gaugeMirrorAddress 0) = 1 ∧
    branchDistance (gaugeMirrorAddress 0) (gaugeMirrorAddress 1) = 1 ∧
    branchDistance (gaugeMirrorAddress (-1)) (gaugeMirrorAddress 1) = 1 ∧
    nuAtmospheric = (-(Int.ofNat (N_hier - lucas 5 - massRung)), 0) ∧
    nuSolar = (-(Int.ofNat (N_hier - energyRung - fib 6)), 1) ∧
    nuAtmospheric = (-67, 0) ∧
    nuSolar = (-76, 1) ∧
    branchDistance nuAtmospheric nuSolar = 1 ∧
    ∀ a b c : Int × Int,
      branchDistance a c ≤ natMax (branchDistance a b) (branchDistance b c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    branchDistance_strong_triangle⟩
  all_goals decide

theorem catalogue_addresses_from_rules :
    (downAddress 1 == (3, 1) && downAddress 2 == (6, 3) && downAddress 3 == (9, 6) &&
      leptonAddress 2 == (3, 5) && leptonAddress 3 == (4, 8) &&
      upAddress 1 == (3, 0) && upAddress 2 == (13, 2) && upAddress 3 == (7, 12) &&
      vevAddress == (11, 10) &&
      antiDiagonal dimSpacetime == (4, -4) &&
      antiDiagonal (fib 3) == (2, -2) &&
      antiDiagonal massRung == (13, -13) &&
      antiDiagonal (fib 5) == (5, -5) &&
      nuAtmospheric == (-67, 0) &&
      nuSolar == (-76, 1) &&
      nuRatio == (-4, 7)) = true := by
  decide

end PhysicsTree.Core
