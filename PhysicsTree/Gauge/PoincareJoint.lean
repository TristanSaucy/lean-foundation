/-
  PhysicsTree/Gauge/PoincareJoint.lean

  Joint carrier for a Poincaré action. `global` is one `σ`-tower vector.
  `momentum` is a 4-vector attached to it. Time acts by `sigmaShiftLM` on the
  tower and leaves the momentum fixed. A boost along any spatial axis uses the
  same mix and leaves the shell amplitudes fixed. A spatial rotation, given by
  the columns of an orthogonal `3×3` matrix, turns `(p₁, p₂, p₃)` only.
  A translation by `a` multiplies every tower amplitude by `cos(p·a) + i sin(p·a)`
  and leaves `p` fixed. That phase is unitary for `sigmaOSInner` on each
  fixed-momentum fiber. These maps act on `LocalizedTower`, not on
  `WightmanYangMillsMassGap`, which has no momentum slot.

  The product-Dirac unitary group `U(t) = exp(-i t D)` is a time evolution on a
  different index (a cycle site times an `su(5)` adjoint slot). It is not this boost.
-/

import PhysicsTree.Gauge.ClayContinuumClosure
import PhysicsTree.Spacetime.Lorentz

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Spacetime

/-- Continuum `σ`-tower vector together with a local 4-momentum. -/
structure LocalizedTower (N : ℕ) where
  global : SigmaObsSpace N
  momentum : Fin 4 → ℝ

/-- Tower vacuum amplitude `(1, 0)`, at an arbitrary momentum. -/
def towerVacuum (N : ℕ) (p : Fin 4 → ℝ) : LocalizedTower N where
  global := ((1 : ℂ), 0)
  momentum := p

/-- Zero 4-momentum. -/
def zeroMomentum : Fin 4 → ℝ := fun _ => 0

/-- Euclidean time on the tower. The 4-momentum is unchanged. -/
noncomputable def jointTime (g : CartanFamily) (N : ℕ) (t : ℝ)
    (s : LocalizedTower N) : LocalizedTower N where
  global := sigmaShiftLM g N t s.global
  momentum := s.momentum

/-- Boost of a 4-momentum in the `3`-direction. -/
def boostMomentum (γ β : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ =>
    if μ = 0 then γ * (p 0 - β * p 3)
    else if μ = 3 then γ * (p 3 - β * p 0)
    else p μ

/-- Boost on the joint carrier. Shell amplitudes stay put. -/
def jointBoost (N : ℕ) (γ β : ℝ) (s : LocalizedTower N) : LocalizedTower N where
  global := s.global
  momentum := boostMomentum γ β s.momentum

theorem boostMomentum_zero (γ β : ℝ) :
    boostMomentum γ β zeroMomentum = zeroMomentum := by
  ext μ
  fin_cases μ <;> simp [boostMomentum, zeroMomentum]

theorem boostMomentum_preserves_minkowski (γ β : ℝ) (p : Fin 4 → ℝ)
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    minkowskiSq (boostMomentum γ β p 0) (boostMomentum γ β p 1)
        (boostMomentum γ β p 2) (boostMomentum γ β p 3) =
      minkowskiSq (p 0) (p 1) (p 2) (p 3) := by
  have h0 : boostMomentum γ β p 0 = γ * (p 0 - β * p 3) := by simp [boostMomentum]
  have h1 : boostMomentum γ β p 1 = p 1 := by simp [boostMomentum]
  have h2 : boostMomentum γ β p 2 = p 2 := by simp [boostMomentum]
  have h3 : boostMomentum γ β p 3 = γ * (p 3 - β * p 0) := by simp [boostMomentum]
  rw [h0, h1, h2, h3]
  exact minkowski_boost_invariance (p 0) (p 1) (p 2) (p 3) γ β hγ

theorem jointTime_fixes_vacuum (g : CartanFamily) (N : ℕ) (t : ℝ) (p : Fin 4 → ℝ) :
    jointTime g N t (towerVacuum N p) = towerVacuum N p := by
  unfold jointTime towerVacuum
  congr 1
  apply Prod.ext
  · rfl
  · funext k
    simp [sigmaShiftLM]

theorem jointBoost_fixes_zero_momentum (γ β : ℝ) (N : ℕ) (x : SigmaObsSpace N) :
    jointBoost N γ β { global := x, momentum := zeroMomentum } =
      { global := x, momentum := zeroMomentum } := by
  simp [jointBoost, boostMomentum_zero]

theorem jointTime_comm_jointBoost (g : CartanFamily) (N : ℕ) (t γ β : ℝ)
    (s : LocalizedTower N) :
    jointTime g N t (jointBoost N γ β s) = jointBoost N γ β (jointTime g N t s) := by
  rfl

/-- The vacuum at zero momentum is fixed by time and by the boost. -/
theorem rest_vacuum_fixed (g : CartanFamily) (N : ℕ) (t γ β : ℝ) :
    jointTime g N t (towerVacuum N zeroMomentum) = towerVacuum N zeroMomentum ∧
      jointBoost N γ β (towerVacuum N zeroMomentum) = towerVacuum N zeroMomentum := by
  refine ⟨jointTime_fixes_vacuum g N t zeroMomentum, ?_⟩
  simpa [towerVacuum] using
    jointBoost_fixes_zero_momentum γ β N ((1 : ℂ), 0)

/-- `p · a`. -/
def minkowskiDot (p a : Fin 4 → ℝ) : ℝ :=
  p 0 * a 0 + p 1 * a 1 + p 2 * a 2 + p 3 * a 3

/-- Translation phase `cos(p·a) + i sin(p·a)`. -/
noncomputable def translationPhase (p a : Fin 4 → ℝ) : ℂ :=
  (Real.cos (minkowskiDot p a) : ℂ) + (Real.sin (minkowskiDot p a) : ℂ) * Complex.I

def scaleGlobal {N : ℕ} (ω : ℂ) (x : SigmaObsSpace N) : SigmaObsSpace N :=
  (ω * x.1, fun k => ω * x.2 k)

noncomputable def jointTranslate {N : ℕ} (a : Fin 4 → ℝ) (s : LocalizedTower N) :
    LocalizedTower N where
  global := scaleGlobal (translationPhase s.momentum a) s.global
  momentum := s.momentum

theorem minkowskiDot_zero_left (a : Fin 4 → ℝ) : minkowskiDot zeroMomentum a = 0 := by
  simp [minkowskiDot, zeroMomentum]

theorem translationPhase_zero (a : Fin 4 → ℝ) : translationPhase zeroMomentum a = 1 := by
  simp [translationPhase, minkowskiDot_zero_left, Real.cos_zero, Real.sin_zero]

theorem translationPhase_unimodular (p a : Fin 4 → ℝ) :
    starRingEnd ℂ (translationPhase p a) * translationPhase p a = 1 := by
  set θ : ℝ := minkowskiDot p a
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  unfold translationPhase
  have hc : starRingEnd ℂ c = c := by
    simpa only [c] using (Complex.conj_ofReal (Real.cos θ))
  have hs : starRingEnd ℂ s = s := by
    simpa only [s] using (Complex.conj_ofReal (Real.sin θ))
  have hI : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
  have hstar : starRingEnd ℂ (c + s * Complex.I) = c - s * Complex.I := by
    rw [map_add, map_mul, hc, hs, hI, mul_neg, ← sub_eq_add_neg]
  rw [hstar]
  have hmul : (c - s * Complex.I) * (c + s * Complex.I) = c * c - s * s * (Complex.I * Complex.I) := by
    ring
  rw [hmul, Complex.I_mul_I]
  have hcs : c * c + s * s = 1 := by
    rw [show c * c = ((Real.cos θ) ^ 2 : ℂ) by simp only [c, pow_two]]
    rw [show s * s = ((Real.sin θ) ^ 2 : ℂ) by simp only [s, pow_two]]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq]
    simp
  convert hcs using 1
  ring

theorem sigmaOSInner_scale {N : ℕ} (ω : ℂ) (hω : starRingEnd ℂ ω * ω = 1)
    (x y : SigmaObsSpace N) :
    sigmaOSInner (scaleGlobal ω x) (scaleGlobal ω y) = sigmaOSInner x y := by
  unfold sigmaOSInner scaleGlobal
  have hterm (a b : ℂ) :
      starRingEnd ℂ (ω * a) * (ω * b) = starRingEnd ℂ a * b := by
    simp only [map_mul]
    have hcomm :
        (starRingEnd ℂ ω * starRingEnd ℂ a) * (ω * b) =
          (starRingEnd ℂ ω * ω) * (starRingEnd ℂ a * b) := by ring
    rw [hcomm, hω]
    ring
  rw [hterm x.1 y.1]
  refine congrArg (fun z => starRingEnd ℂ x.1 * y.1 + z) ?_
  refine Finset.sum_congr rfl fun k _ => hterm (x.2 k) (y.2 k)

theorem jointTranslate_preserves_inner {N : ℕ} (a : Fin 4 → ℝ)
    (s₁ s₂ : LocalizedTower N) (hp : s₁.momentum = s₂.momentum) :
    sigmaOSInner (jointTranslate a s₁).global (jointTranslate a s₂).global =
      sigmaOSInner s₁.global s₂.global := by
  simp only [jointTranslate]
  rw [hp]
  exact sigmaOSInner_scale _ (translationPhase_unimodular s₂.momentum a) _ _

theorem jointTranslate_fixes_rest_vacuum {N : ℕ} (a : Fin 4 → ℝ) :
    jointTranslate a (towerVacuum N zeroMomentum) = towerVacuum N zeroMomentum := by
  unfold jointTranslate towerVacuum
  rw [translationPhase_zero]
  apply congrArg (fun g => LocalizedTower.mk g zeroMomentum)
  apply Prod.ext
  · simp [scaleGlobal]
  · funext k
    simp [scaleGlobal]

structure IsSpatialRotation (R : Fin 3 → Fin 3 → ℝ) : Prop where
  col00 : ∑ i : Fin 3, R i 0 * R i 0 = 1
  col11 : ∑ i : Fin 3, R i 1 * R i 1 = 1
  col22 : ∑ i : Fin 3, R i 2 * R i 2 = 1
  col01 : ∑ i : Fin 3, R i 0 * R i 1 = 0
  col02 : ∑ i : Fin 3, R i 0 * R i 2 = 0
  col12 : ∑ i : Fin 3, R i 1 * R i 2 = 0

def rotApp (R : Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) (i : Fin 3) : ℝ :=
  R i 0 * p 1 + R i 1 * p 2 + R i 2 * p 3

def rotateMomentum (R : Fin 3 → Fin 3 → ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ =>
    if μ = 0 then p 0
    else if μ = 1 then rotApp R p 0
    else if μ = 2 then rotApp R p 1
    else rotApp R p 2

def jointRotate {N : ℕ} (R : Fin 3 → Fin 3 → ℝ) (s : LocalizedTower N) :
    LocalizedTower N where
  global := s.global
  momentum := rotateMomentum R s.momentum

theorem rotateMomentum_zero (R : Fin 3 → Fin 3 → ℝ) :
    rotateMomentum R zeroMomentum = zeroMomentum := by
  ext μ
  fin_cases μ <;> simp [rotateMomentum, rotApp, zeroMomentum]

theorem rotateMomentum_preserves_minkowski (R : Fin 3 → Fin 3 → ℝ)
    (hR : IsSpatialRotation R) (p : Fin 4 → ℝ) :
    minkowskiSq (rotateMomentum R p 0) (rotateMomentum R p 1)
        (rotateMomentum R p 2) (rotateMomentum R p 3) =
      minkowskiSq (p 0) (p 1) (p 2) (p 3) := by
  have h0 : rotateMomentum R p 0 = p 0 := by simp [rotateMomentum]
  have h1 : rotateMomentum R p 1 = rotApp R p 0 := by simp [rotateMomentum]
  have h2 : rotateMomentum R p 2 = rotApp R p 1 := by simp [rotateMomentum]
  have h3 : rotateMomentum R p 3 = rotApp R p 2 := by simp [rotateMomentum]
  rw [h0, h1, h2, h3, minkowskiSq, minkowskiSq]
  have hsq : (rotApp R p 0) ^ 2 + (rotApp R p 1) ^ 2 + (rotApp R p 2) ^ 2 =
      (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2 := by
    obtain ⟨h00, h11, h22, h01, h02, h12⟩ := hR
    simp only [Fin.sum_univ_three] at h00 h11 h22 h01 h02 h12
    unfold rotApp
    have hpoly :
        (R 0 0 * p 1 + R 0 1 * p 2 + R 0 2 * p 3) ^ 2 +
            (R 1 0 * p 1 + R 1 1 * p 2 + R 1 2 * p 3) ^ 2 +
            (R 2 0 * p 1 + R 2 1 * p 2 + R 2 2 * p 3) ^ 2 -
            ((p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) =
          (R 0 0 * R 0 0 + R 1 0 * R 1 0 + R 2 0 * R 2 0 - 1) * (p 1) ^ 2 +
            (R 0 1 * R 0 1 + R 1 1 * R 1 1 + R 2 1 * R 2 1 - 1) * (p 2) ^ 2 +
            (R 0 2 * R 0 2 + R 1 2 * R 1 2 + R 2 2 * R 2 2 - 1) * (p 3) ^ 2 +
            2 * (R 0 0 * R 0 1 + R 1 0 * R 1 1 + R 2 0 * R 2 1) * (p 1) * (p 2) +
            2 * (R 0 0 * R 0 2 + R 1 0 * R 1 2 + R 2 0 * R 2 2) * (p 1) * (p 3) +
            2 * (R 0 1 * R 0 2 + R 1 1 * R 1 2 + R 2 1 * R 2 2) * (p 2) * (p 3) := by
      ring
    rw [← sub_eq_zero, hpoly, h00, h11, h22, h01, h02, h12]
    ring
  linear_combination -hsq

theorem jointRotate_preserves_inner {N : ℕ} (R : Fin 3 → Fin 3 → ℝ)
    (s₁ s₂ : LocalizedTower N) :
    sigmaOSInner (jointRotate R s₁).global (jointRotate R s₂).global =
      sigmaOSInner s₁.global s₂.global := by
  simp [jointRotate]

theorem jointRotate_fixes_rest_vacuum {N : ℕ} (R : Fin 3 → Fin 3 → ℝ) :
    jointRotate R (towerVacuum N zeroMomentum) = towerVacuum N zeroMomentum := by
  simp [jointRotate, towerVacuum, rotateMomentum_zero]

def boostAxis (axis : Fin 3) (γ β : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun μ =>
    match axis with
    | 0 =>
      if μ = 0 then γ * (p 0 - β * p 1)
      else if μ = 1 then γ * (p 1 - β * p 0)
      else p μ
    | 1 =>
      if μ = 0 then γ * (p 0 - β * p 2)
      else if μ = 2 then γ * (p 2 - β * p 0)
      else p μ
    | 2 =>
      if μ = 0 then γ * (p 0 - β * p 3)
      else if μ = 3 then γ * (p 3 - β * p 0)
      else p μ

def jointBoostAxis {N : ℕ} (axis : Fin 3) (γ β : ℝ) (s : LocalizedTower N) :
    LocalizedTower N where
  global := s.global
  momentum := boostAxis axis γ β s.momentum

theorem boostAxis_zero (axis : Fin 3) (γ β : ℝ) :
    boostAxis axis γ β zeroMomentum = zeroMomentum := by
  fin_cases axis <;> ext μ <;> fin_cases μ <;> simp [boostAxis, zeroMomentum]

theorem boostAxis_preserves_minkowski (axis : Fin 3) (γ β : ℝ) (p : Fin 4 → ℝ)
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    minkowskiSq (boostAxis axis γ β p 0) (boostAxis axis γ β p 1)
        (boostAxis axis γ β p 2) (boostAxis axis γ β p 3) =
      minkowskiSq (p 0) (p 1) (p 2) (p 3) := by
  fin_cases axis
  · simp only [boostAxis, minkowskiSq, ite_true, ite_false]
    calc
      (γ * (p 0 - β * p 1)) ^ 2 - (γ * (p 1 - β * p 0)) ^ 2 - (p 2) ^ 2 - (p 3) ^ 2
          = (γ ^ 2 * (1 - β ^ 2)) * ((p 0) ^ 2 - (p 1) ^ 2) - (p 2) ^ 2 - (p 3) ^ 2 := by ring
      _ = 1 * ((p 0) ^ 2 - (p 1) ^ 2) - (p 2) ^ 2 - (p 3) ^ 2 := by rw [hγ]
      _ = (p 0) ^ 2 - (p 1) ^ 2 - (p 2) ^ 2 - (p 3) ^ 2 := by ring
  · simp only [boostAxis, minkowskiSq, ite_true, ite_false]
    calc
      (γ * (p 0 - β * p 2)) ^ 2 - (p 1) ^ 2 - (γ * (p 2 - β * p 0)) ^ 2 - (p 3) ^ 2
          = (γ ^ 2 * (1 - β ^ 2)) * ((p 0) ^ 2 - (p 2) ^ 2) - (p 1) ^ 2 - (p 3) ^ 2 := by ring
      _ = 1 * ((p 0) ^ 2 - (p 2) ^ 2) - (p 1) ^ 2 - (p 3) ^ 2 := by rw [hγ]
      _ = (p 0) ^ 2 - (p 1) ^ 2 - (p 2) ^ 2 - (p 3) ^ 2 := by ring
  · simp only [boostAxis, minkowskiSq, ite_true, ite_false]
    calc
      (γ * (p 0 - β * p 3)) ^ 2 - (p 1) ^ 2 - (p 2) ^ 2 - (γ * (p 3 - β * p 0)) ^ 2
          = (γ ^ 2 * (1 - β ^ 2)) * ((p 0) ^ 2 - (p 3) ^ 2) - (p 1) ^ 2 - (p 2) ^ 2 := by ring
      _ = 1 * ((p 0) ^ 2 - (p 3) ^ 2) - (p 1) ^ 2 - (p 2) ^ 2 := by rw [hγ]
      _ = (p 0) ^ 2 - (p 1) ^ 2 - (p 2) ^ 2 - (p 3) ^ 2 := by ring

theorem jointBoostAxis_preserves_inner {N : ℕ} (axis : Fin 3) (γ β : ℝ)
    (s₁ s₂ : LocalizedTower N) :
    sigmaOSInner (jointBoostAxis axis γ β s₁).global
        (jointBoostAxis axis γ β s₂).global =
      sigmaOSInner s₁.global s₂.global := by
  simp [jointBoostAxis]

end PhysicsTree.Gauge
