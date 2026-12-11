/-
  PhysicsTree/Gauge/PoincareConnection.lean

  Real-basepoint `2I`-connections inside the forced `ℝ⁴`. Translations by any
  vector of `EuclidSpacetime4` and boosts act by permuting links. Both fix the
  identity connection. A nonzero translation moves a link. The boost with
  velocity `-β` inverts the boost with velocity `β` when `γ² (1 - β²) = 1`.
  Translation and boost obey the semidirect rule.

  This is not an action on `SigmaObsSpace`, and it does not make the plaquette
  trace equal `G`.
-/

import PhysicsTree.Gauge.ConnectionHilbert
import PhysicsTree.Gauge.PoincareJoint

namespace PhysicsTree.Gauge

open PhysicsTree.Core

noncomputable instance : DecidableEq EuclidSpacetime4 := Classical.decEq _

structure RLink where
  base : EuclidSpacetime4
  dir : EuclidSpacetime4

noncomputable instance : DecidableEq RLink := Classical.decEq _

noncomputable abbrev RConn := RLink →₀ ℤ

noncomputable abbrev RealConnectionHilbert := lp (fun (_ : RConn) => ℂ) (2 : ENNReal)

def toCoord (x : EuclidSpacetime4) : Fin 4 → ℝ := fun μ => x μ

def ofCoord (p : Fin 4 → ℝ) : EuclidSpacetime4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm p

theorem ofCoord_toCoord (x : EuclidSpacetime4) : ofCoord (toCoord x) = x := rfl

theorem toCoord_ofCoord (p : Fin 4 → ℝ) : toCoord (ofCoord p) = p := rfl

def translateRLink (a : EuclidSpacetime4) (ℓ : RLink) : RLink where
  base := ℓ.base + a
  dir := ℓ.dir

theorem translateRLink_inverse (a : EuclidSpacetime4) (ℓ : RLink) :
    translateRLink (-a) (translateRLink a ℓ) = ℓ := by
  cases ℓ
  simp [translateRLink, add_assoc, add_neg_cancel]

noncomputable def translateRConn (a : EuclidSpacetime4) (c : RConn) : RConn :=
  c.mapDomain (translateRLink a)

theorem translateRConn_inverse (a : EuclidSpacetime4) (c : RConn) :
    translateRConn (-a) (translateRConn a c) = c := by
  have hfun : translateRLink (-a) ∘ translateRLink a = id := by
    ext ℓ
    exact translateRLink_inverse a ℓ
  rw [translateRConn, translateRConn, ← Finsupp.mapDomain_comp, hfun, Finsupp.mapDomain_id]

theorem translateRConn_zero (a : EuclidSpacetime4) : translateRConn a 0 = 0 := by
  simp [translateRConn]

noncomputable def realConnectionVacuum : RealConnectionHilbert :=
  lp.single (2 : ENNReal) (0 : RConn) (1 : ℂ)

theorem translate_fixes_real_vacuum (a : EuclidSpacetime4) :
    lp.single (2 : ENNReal) (translateRConn a 0) (1 : ℂ) = realConnectionVacuum := by
  simp [translateRConn_zero, realConnectionVacuum]

def realOriginLink : RLink where
  base := 0
  dir := ofCoord (fun μ => if μ = 0 then 1 else 0)

theorem translate_moves_link (a : EuclidSpacetime4) (ha : a ≠ 0) :
    translateRConn a (Finsupp.single realOriginLink 1) ≠ Finsupp.single realOriginLink 1 := by
  intro h
  rw [translateRConn, Finsupp.mapDomain_single] at h
  have hlink : translateRLink a realOriginLink ≠ realOriginLink := by
    intro heq
    apply ha
    have hbase := congrArg RLink.base heq
    simpa [translateRLink, realOriginLink] using hbase
  exact hlink ((Finsupp.single_left_injective (by decide : (1 : ℤ) ≠ 0)) h)

private theorem boost_pair_cancel (γ β x y : ℝ)
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    γ * (γ * (x - β * y) + β * (γ * (y - β * x))) = x := by
  have hpoly :
      γ * (γ * (x - β * y) + β * (γ * (y - β * x))) - x
        = (γ ^ 2 * (1 - β ^ 2) - 1) * x := by ring
  rw [hγ] at hpoly
  linarith

private theorem boost_pair_cancel_swap (γ β x y : ℝ)
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    γ * (γ * (y - β * x) + β * (γ * (x - β * y))) = y := by
  simpa [add_comm, mul_comm β γ, mul_left_comm, mul_assoc] using
    boost_pair_cancel γ β y x hγ

theorem boostAxis_inverse (axis : Fin 3) (γ β : ℝ)
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) (p : Fin 4 → ℝ) :
    boostAxis axis γ (-β) (boostAxis axis γ β p) = p := by
  ext μ
  fin_cases axis <;> fin_cases μ <;>
    simp [boostAxis, boost_pair_cancel γ β, boost_pair_cancel_swap γ β, hγ]

def boostRLink (axis : Fin 3) (γ β : ℝ) (ℓ : RLink) : RLink where
  base := ofCoord (boostAxis axis γ β (toCoord ℓ.base))
  dir := ofCoord (boostAxis axis γ β (toCoord ℓ.dir))

theorem boostRLink_inverse (axis : Fin 3) (γ β : ℝ)
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) (ℓ : RLink) :
    boostRLink axis γ (-β) (boostRLink axis γ β ℓ) = ℓ := by
  cases ℓ
  simp [boostRLink, toCoord_ofCoord, boostAxis_inverse axis γ β hγ, ofCoord_toCoord]

noncomputable def boostRConn (axis : Fin 3) (γ β : ℝ) (c : RConn) : RConn :=
  c.mapDomain (boostRLink axis γ β)

theorem boostRConn_inverse (axis : Fin 3) (γ β : ℝ)
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) (c : RConn) :
    boostRConn axis γ (-β) (boostRConn axis γ β c) = c := by
  have hfun : boostRLink axis γ (-β) ∘ boostRLink axis γ β = id := by
    ext ℓ
    exact boostRLink_inverse axis γ β hγ ℓ
  rw [boostRConn, boostRConn, ← Finsupp.mapDomain_comp, hfun, Finsupp.mapDomain_id]

theorem boostRConn_zero (axis : Fin 3) (γ β : ℝ) : boostRConn axis γ β 0 = 0 := by
  simp [boostRConn]

theorem boost_fixes_real_vacuum (axis : Fin 3) (γ β : ℝ) :
    lp.single (2 : ENNReal) (boostRConn axis γ β 0) (1 : ℂ) = realConnectionVacuum := by
  simp [boostRConn_zero, realConnectionVacuum]

theorem boostAxis_add (axis : Fin 3) (γ β : ℝ) (p q : Fin 4 → ℝ) :
    boostAxis axis γ β (fun μ => p μ + q μ) =
      fun μ => boostAxis axis γ β p μ + boostAxis axis γ β q μ := by
  ext μ
  fin_cases axis <;> fin_cases μ <;> simp [boostAxis] <;> ring

theorem ofCoord_add (p q : Fin 4 → ℝ) :
    ofCoord (fun μ => p μ + q μ) = ofCoord p + ofCoord q := by
  ext μ
  simp [ofCoord]

theorem boost_translate_semidirect (axis : Fin 3) (γ β : ℝ)
    (a : EuclidSpacetime4) (ℓ : RLink) :
    boostRLink axis γ β (translateRLink a ℓ) =
      translateRLink (ofCoord (boostAxis axis γ β (toCoord a)))
        (boostRLink axis γ β ℓ) := by
  cases ℓ with
  | mk base dir =>
      have hadd : toCoord (base + a) = fun μ => toCoord base μ + toCoord a μ := by
        funext μ
        rfl
      simp [boostRLink, translateRLink, hadd, boostAxis_add, ofCoord_add]

noncomputable def realBasisNorm (c : RConn) : ℝ :=
  ‖lp.single (p := (2 : ENNReal)) (E := fun _ : RConn => ℂ) c (1 : ℂ)‖

theorem translate_preserves_basis_norm (a : EuclidSpacetime4) (c : RConn) :
    realBasisNorm (translateRConn a c) = realBasisNorm c := by
  have hp : (0 : ENNReal) < 2 := by norm_num
  have h1 :=
    lp.norm_single (p := (2 : ENNReal)) (E := fun _ : RConn => ℂ) hp
      (translateRConn a c) (1 : ℂ)
  have h2 :=
    lp.norm_single (p := (2 : ENNReal)) (E := fun _ : RConn => ℂ) hp c (1 : ℂ)
  simp [realBasisNorm, h1, h2, norm_one]

theorem boost_preserves_basis_norm (axis : Fin 3) (γ β : ℝ) (c : RConn) :
    realBasisNorm (boostRConn axis γ β c) = realBasisNorm c := by
  have hp : (0 : ENNReal) < 2 := by norm_num
  have h1 :=
    lp.norm_single (p := (2 : ENNReal)) (E := fun _ : RConn => ℂ) hp
      (boostRConn axis γ β c) (1 : ℂ)
  have h2 :=
    lp.norm_single (p := (2 : ENNReal)) (E := fun _ : RConn => ℂ) hp c (1 : ℂ)
  simp [realBasisNorm, h1, h2, norm_one]

def rationalLink (ℓ : QLink) : RLink where
  base := qEmbed ℓ.1
  dir := ofCoord (fun μ => if μ = ℓ.2 then 1 else 0)

end PhysicsTree.Gauge
