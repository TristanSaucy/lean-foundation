import PhysicsTree.Gauge.SigmaShellScales

/-!
# A local-to-global σ model

A leaf resolves a tower at a point, not the whole theory. A branch takes a
positive average of quadratic observables. We use the stationary weights of the
affine E₈ diagram as one explicit choice, not a uniqueness or cosmology claim.
All results here hold at arbitrary finite nesting depth. The passage to a
continuum and its spectral measures is separate (`SigmaHomogenization`).
-/

namespace PhysicsTree.Gauge.SigmaTower

open PhysicsTree.Core

noncomputable section

namespace McKay

/-- The nine nodes of the *affine* diagram are not the twelve vertices of
the icosahedron. Both counts enter through the order of the spin cover. -/
abbrev Node := Fin 9

def mark (i : Node) : ℕ := irrepDims2I.get i

def adjacent (i j : Node) : ℕ :=
  if (affineE8Cartan.get i).getD j.val 0 = -1 then 1 else 0

theorem neighbor_sum : ∀ i : Node, ∑ j, adjacent i j * mark j = 2 * mark i := by decide

private theorem mark_pos : ∀ i : Node, 0 < mark i := by decide

def weight (i : Node) : ℝ := (mark i : ℝ) ^ 2 / binaryIcosahedral2I.length

def transition (i j : Node) : ℝ :=
  (adjacent i j : ℝ) * mark j / (2 * mark i)

theorem weight_pos (i : Node) : 0 < weight i := by
  rw [weight, sigma_shell_binding.cover.2]
  have := mark_pos i
  positivity

theorem normalized : ∑ i, weight i = 1 := by
  have h : ∑ i, mark i ^ 2 = listSumSq irrepDims2I := by decide
  have h' : ∑ i, (mark i : ℝ) ^ 2 = (120 : ℝ) := by
    exact_mod_cast h.trans (sigma_shell_binding.marks.1.trans sigma_shell_binding.cover.2)
  unfold weight
  rw [← Finset.sum_div, h', sigma_shell_binding.cover.2]
  norm_num

theorem stochastic (i : Node) :
    (∀ j, 0 ≤ transition i j) ∧ ∑ j, transition i j = 1 := by
  have h : ∑ j, (adjacent i j : ℝ) * mark j = 2 * mark i := by
    exact_mod_cast neighbor_sum i
  have := mark_pos i
  unfold transition
  exact ⟨fun j => by positivity, by rw [← Finset.sum_div, h, div_self (by positivity)]⟩

theorem detailed_balance (i j : Node) :
    weight i * transition i j = weight j * transition j i := by
  have hsymm : ∀ a b : Node, adjacent a b = adjacent b a := by decide
  have hi : (0 : ℝ) < mark i := Nat.cast_pos.mpr (mark_pos i)
  have hj : (0 : ℝ) < mark j := Nat.cast_pos.mpr (mark_pos j)
  unfold weight transition
  rw [hsymm i j, sigma_shell_binding.cover.2]
  field_simp

theorem stationary (j : Node) : ∑ i, weight i * transition i j = weight j := by
  simp_rw [detailed_balance _ j, ← Finset.mul_sum, (stochastic j).2, mul_one]

/-- Redistributing the child responses along the diagram preserves the
weighted observation. This says nothing about convergence of the iterates. -/
def step (f : Node → ℝ) (i : Node) : ℝ := ∑ j, transition i j * f j

theorem mean_preserved (f : Node → ℝ) (n : ℕ) :
    ∑ i, weight i * (step^[n] f) i = ∑ i, weight i * f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold step at *
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, stationary]
    exact ih

end McKay

/-- A finite observation of the proposed whole. Cutoffs and locations can
differ between leaves, and a child can itself be a resolved shell. -/
inductive Resolution where
  | point (p : EuclidSpacetime4) (N : ℕ)
  | shell (child : McKay.Node → Resolution)

def Resolution.mean (f : EuclidSpacetime4 → ℕ → ℝ) : Resolution → ℝ
  | .point p N => f p N
  | .shell child => ∑ i, McKay.weight i * (child i).mean f

theorem Resolution.constant (s : Resolution) (c : ℝ) : s.mean (fun _ _ => c) = c := by
  induction s with
  | point => rfl
  | shell child ih =>
    simp_rw [mean, ih, ← Finset.sum_mul, McKay.normalized, one_mul]

/-- An inequality uniform in position and cutoff survives every layer. -/
theorem Resolution.bound (s : Resolution) (f h : EuclidSpacetime4 → ℕ → ℝ) (c : ℝ)
    (hle : ∀ p N, f p N ≤ c * h p N) : s.mean f ≤ c * s.mean h := by
  induction s with
  | point p N => exact hle p N
  | shell child ih =>
    rw [mean, mean, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (ih i) (McKay.weight_pos i).le).trans_eq (mul_left_comm ..)

abbrev Channels := EuclidSpacetime4 → ℕ → ℂ

/-- One scalar vacuum amplitude shared across all points. The excited
channels may depend on both the point and the radial level. -/
def localState (c : ℂ) (a : Channels) (p : EuclidSpacetime4) (N : ℕ) : SigmaObsSpace N :=
  (c, fun k => a p k.val)

def response (g : CartanFamily) (s : Resolution) (c : ℂ) (a : Channels) (t : ℝ) : ℝ :=
  s.mean fun p N =>
    let x := localState c a p N
    (sigmaOSInner x (sigmaShiftLM g N t x)).re

theorem vacuum_response (g : CartanFamily) (s : Resolution) (t : ℝ) :
    response g s 1 0 t = 1 := by
  simpa [response, localState, sigmaOSInner, sigmaShiftLM] using s.constant 1

def firstChannel : Channels := fun _ k => if k = 0 then 1 else 0

/-- This channel saturates the time-decay estimate at every depth. -/
theorem first_response (g : CartanFamily) (s : Resolution) (t : ℝ) :
    response g s 0 firstChannel t = Real.exp (-t * sigmaCasimirMassGap g) := by
  unfold response
  have h (p : EuclidSpacetime4) (N : ℕ) : localState 0 firstChannel p N = sigmaExcObs N := by
    simp [localState, firstChannel, sigmaExcObs, Fin.val_eq_zero_iff]
  simp_rw [h, sigmaExcObs_shift_inner_re, sigmaModeMass_zero]
  exact s.constant _

theorem cc_all_resolutions (g : CartanFamily) (hg : isValidCompactSimple g) (s : Resolution) :
    response g s 0 firstChannel (294 / (pureYMBeta0 g : ℝ)) = cosmoConstantScaleReal :=
  (first_response g s _).trans (cc_first_mode g hg 0).2.1.symm

theorem response_bound (g : CartanFamily) (hg : isValidCompactSimple g)
    (s : Resolution) (a : Channels) (t : ℝ) (ht : 0 < t) :
    response g s 0 a t ≤ Real.exp (-t * sigmaCasimirMassGap g) * response g s 0 a 0 := by
  apply Resolution.bound
  intro p N
  dsimp only
  rw [sigmaShiftLM_zero, LinearMap.id_apply]
  apply (sigmaContinuumOSPackage g hg N).os_clustering t (localState 0 a p N) ht
  exact sigmaOSInner_vacuum_coord (localState 0 a p N)

/-- Merely averaging *independent* vacuum amplitudes to zero would not work:
a sign-changing vacuum section is still fixed and has positive squared norm. -/
theorem independent_vacua (g : CartanFamily) (N : ℕ) :
    ∃ x y : SigmaObsSpace N, x.1 + y.1 = 0 ∧
      0 < (sigmaOSInner x x).re + (sigmaOSInner y y).re ∧
      ∀ t, sigmaShiftLM g N t x = x ∧ sigmaShiftLM g N t y = y := by
  refine ⟨(1, 0), (-1, 0), by simp, by norm_num [sigmaOSInner], ?_⟩
  intro t
  simp [sigmaShiftLM]
  rfl

end

end PhysicsTree.Gauge.SigmaTower
