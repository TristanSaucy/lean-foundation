import PhysicsTree.Gauge.FlatR4LocalOperators
import PhysicsTree.Gauge.McKayGaugeClosure
import PhysicsTree.Gauge.PositiveShortDistance

/-!
# Which proposed correlations come from the σ tower?

The positive shell pairing, the scalar profile, and the field called
`connectedFourPoint` are supplied separately. Test their proposed identifications
on the *same* carrier. These are tests of the given formulas, not additional
axioms and not a no-go result for other constructions of Yang–Mills theory.
-/

namespace PhysicsTree.Gauge.SigmaTower

open PhysicsTree.Core

variable (g : CartanFamily) (hg : isValidCompactSimple g) (N : ℕ)

/-- What the insertion actually produces under the positive-time shift. -/
theorem insertion_pairing (t : ℝ) :
    let v := curvatureEnd (N := N) (1, 0)
    (sigmaOSInner v (sigmaShiftLM g N t v)).re = Real.exp (-t * sigmaCasimirMassGap g) := by
  rw [← sigmaModeMass_zero]
  exact sigmaExcObs_shift_inner_re g N t

theorem insertion_not_symmetric :
    ¬ ∀ x y : SigmaObsSpace N, sigmaOSInner (curvatureEnd x) y = sigmaOSInner x (curvatureEnd y) := by
  intro h
  have he := congrArg Complex.re (h (1, 0) (sigmaExcObs N))
  change (sigmaOSInner (sigmaExcObs N) (sigmaExcObs N)).re = _ at he
  rw [sigmaExcObs_inner_re, sigmaOSInner_vacuum_coord] at he
  exact one_ne_zero he

include hg in
/-- A sample difference vanishes as an operator but has *negative* assigned pairing.
This uses the declared diagonal; point samples are not Schwartz tests. -/
theorem negative_smear :
    ∃ s : FiniteSmear N 2, smearOp s = 0 ∧ (smearTwoPoint g s s).re < 0 := by
  obtain ⟨x, y, hxy⟩ := exists_half_separation
  have hyx : ‖y - x‖ = 1 / 2 := (norm_sub_rev y x).trans hxy
  let s : FiniteSmear N 2 := ⟨![1, -1], ![x, y]⟩
  refine ⟨s, ?_, ?_⟩
  · simp [s, smearOp, Fin.sum_univ_two]
  · simp [s, smearTwoPoint, Fin.sum_univ_two, curvatureCorrelator, hxy, hyx, curvature_at_zero]
    linarith [curvature_half_gt_beta0 g hg]

/-- The two-time reflected quadratic form for coefficients `(1, -1)`.
The reflected distances on the time axis are sums, not differences. -/
def reflectedDifference (G : ℝ → ℝ) (s t : ℝ) : ℝ :=
  G (s + s) - 2 * G (s + t) + G (t + t)

include hg in
/-- Unlike the diagonal test, this uses only strictly separated points, away
from both `r = 0` and the splice at `r = 1`. -/
theorem reflected_difference_neg :
    reflectedDifference (sigmaTowerCurvatureTwoPoint g) (1 / 4) (23 / 32) < 0 := by
  let b := (pureYMBeta0 g : ℝ)
  have hb : 0 < b := Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2
  have h₁ : sigmaTowerCurvatureTwoPoint g (1 / 2) ≤ 1024 * b := by
    rw [curvature_two_point_exact g (by norm_num) (by norm_num)]
    have hl : 1 / 2 ≤ Real.log (1 / (1 / 2)) := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1 <;> norm_num
    have hd : 1 / 1024 ≤ (1 / 2 : ℝ) ^ 8 * Real.log (1 / (1 / 2)) ^ 2 := by
      nlinarith [sq_nonneg (Real.log (1 / (1 / 2)) - 1 / 2)]
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)).mpr
    change b ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hd hb.le]
  have h₂ : 961 * b ≤ sigmaTowerCurvatureTwoPoint g (31 / 32) := by
    rw [curvature_two_point_exact g (by norm_num) (by norm_num)]
    have hpos : 0 < Real.log (1 / (31 / 32)) := Real.log_pos (by norm_num)
    have hl : Real.log (1 / (31 / 32)) ≤ 1 / 31 := by
      refine (Real.log_le_sub_one_of_pos (by norm_num)).trans ?_
      norm_num
    have hd : (31 / 32 : ℝ) ^ 8 * Real.log (1 / (31 / 32)) ^ 2 ≤ 1 / 961 := by
      calc
        _ ≤ 1 * (1 / 31 : ℝ) ^ 2 :=
          mul_le_mul (by norm_num) (pow_le_pow_left₀ hpos.le hl _) (sq_nonneg _) zero_le_one
        _ = _ := by norm_num
    apply (le_div_iff₀ (by positivity)).mpr
    change _ ≤ b
    nlinarith [mul_le_mul_of_nonneg_left hd hb.le]
  unfold reflectedDifference
  rw [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
    show (1 / 4 : ℝ) + 23 / 32 = 31 / 32 by norm_num,
    curvature_profile_tail g (r := 23 / 32 + 23 / 32) (by norm_num)]
  change _ - _ + b < 0
  linarith

include hg in
/-- No positive Hilbert Gram representation of the literal time-reflected profile,
in any dimension. A constant disconnected subtraction cancels from this test. -/
theorem no_reflected_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ℝ → E) (c : ℝ) :
    ¬ ∀ s t : ℝ, 0 < s → 0 < t →
      (inner ℂ (v s) (v t)).re = sigmaTowerCurvatureTwoPoint g (s + t) - c := by
  intro h
  let s : ℝ := 1 / 4
  let t : ℝ := 23 / 32
  have hs : 0 < s := by norm_num [s]
  have ht : 0 < t := by norm_num [t]
  have hp := sq_nonneg ‖v s - v t‖
  rw [norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)] at hp
  change 0 ≤ (inner ℂ (v s) (v s)).re - 2 * (inner ℂ (v s) (v t)).re +
    (inner ℂ (v t) (v t)).re at hp
  rw [h s s hs hs, h s t hs ht, h t t ht ht] at hp
  have hn : reflectedDifference (sigmaTowerCurvatureTwoPoint g) s t < 0 :=
    reflected_difference_neg g hg
  unfold reflectedDifference at hn
  linarith

include hg in
/-- Even if no point field exists, a sequence of positive reflected pairings
of regularized probes cannot converge at the three separated radii of this test.
The probes may live in a different space at each resolution. -/
theorem no_reflected_limit (K : ℕ → ℝ → ℝ → ℝ) (c : ℝ)
    (hp : ∀ n s t, 0 < s → 0 < t → 0 ≤ K n s s - 2 * K n s t + K n t t) :
    ¬ ∀ s t : ℝ, 0 < s → 0 < t →
      Filter.Tendsto (fun n => K n s t) Filter.atTop
        (nhds (sigmaTowerCurvatureTwoPoint g (s + t) - c)) := by
  intro h
  let s : ℝ := 1 / 4
  let t : ℝ := 23 / 32
  have hs : 0 < s := by norm_num [s]
  have ht : 0 < t := by norm_num [t]
  have hl := ((h s s hs hs).sub ((h s t hs ht).const_mul 2)).add (h t t ht ht)
  have hle := ge_of_tendsto hl (Filter.Eventually.of_forall fun n => hp n s t hs ht)
  have hn : reflectedDifference (sigmaTowerCurvatureTwoPoint g) s t < 0 :=
    reflected_difference_neg g hg
  unfold reflectedDifference at hn
  linarith

include hg in
/-- The two proposed operators fail to commute even at distinct equal-time labels.
Commutation on two independent copies is a different assertion. -/
theorem mixed_noncommutation (x y : EuclidSpacetime4) :
    ¬ Commute (stressAt g N ⟨x, 1⟩ 0 0) (flatOp ⟨y⟩) := by
  intro h
  have he := h.eq
  rw [stressAt_00, one_smul, flatOp, energy_mul_curvature, curvature_mul_energy] at he
  have hc := congrArg (fun A : Module.End ℂ (SigmaObsSpace N) => (A (1, 0)).2 0) he
  have hm : (sigmaModeMass g 0 : ℂ) = 0 := by simpa [curvatureEnd] using hc
  rw [sigmaModeMass_zero, Complex.ofReal_eq_zero] at hm
  exact (sigmaCasimirMassGap_pos g hg).ne' hm

theorem spatial_tail :
    Filter.Tendsto (fun r : ℝ => curvatureCorrelator g (spatialShiftVec r) 0)
      Filter.atTop (nhds (pureYMBeta0 g : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  rw [curvatureCorrelator, sub_zero, spatialShiftVec_norm r (zero_le_one.trans hr),
    curvature_profile_tail g hr]

/-- A genuine fourth cumulant multilinear in its arguments vanishes at zero. -/
theorem not_diagonal_four_linear :
    ¬ ∃ A : (Fin 4 → SigmaObsSpace N) →ₘₗ[ℂ] ℂ,
      ∀ x : SigmaObsSpace N,
        (sigmaTowerContinuumOSData g hg N).connectedFourPoint x = A (fun _ => x) := by
  rintro ⟨A, h⟩
  have hz : ((pureYMBeta0 g : ℝ) : ℂ) = A 0 := h 0
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) :=
    Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2
  exact (Complex.ofReal_ne_zero.mpr hb.ne') (hz.trans A.map_zero)

end PhysicsTree.Gauge.SigmaTower
