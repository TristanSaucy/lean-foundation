/-
  PhysicsTree/Gauge/PositiveShortDistance.lean

  `G` is not a positive kernel: `G(0) = b₀(g)` and `G(1/2) > b₀(g)`.

  The positive quadratic form is the shell norm weighted by `b₀(g) exp(-t Δ_σ)`.
  It is nonnegative, its value at `t = 0` has coefficient `b₀(g)`, and it tends
  to `0` as `t → ∞`.

  `screenedCurvature` multiplies the short-distance profile by `exp(-Δ_σ r)`
  and uses that same exponential for `r ≥ 1`. The scaled short-distance limit
  is still `b₀(g)`, and the large-distance tail tends to `0`.
-/

import PhysicsTree.Gauge.SigmaTowerStressOpe

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

private theorem tendsto_mass_atTop (g : CartanFamily) (hg : isValidCompactSimple g) :
    Filter.Tendsto (fun t : ℝ => sigmaCasimirMassGap g * t) Filter.atTop Filter.atTop := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  rw [Filter.tendsto_atTop]
  intro b
  refine Filter.eventually_atTop.mpr ⟨(1 + |b|) / sigmaCasimirMassGap g, fun t ht => ?_⟩
  have hdiv : sigmaCasimirMassGap g * ((1 + |b|) / sigmaCasimirMassGap g) = 1 + |b| := by
    field_simp [hΔ.ne']
  have hmul : sigmaCasimirMassGap g * ((1 + |b|) / sigmaCasimirMassGap g) ≤
      sigmaCasimirMassGap g * t :=
    mul_le_mul_of_nonneg_left ht (le_of_lt hΔ)
  linarith [le_abs_self b]

private theorem tendsto_exp_mass_zero (g : CartanFamily) (hg : isValidCompactSimple g) :
    Filter.Tendsto (fun t : ℝ => Real.exp (-sigmaCasimirMassGap g * t))
      Filter.atTop (nhds 0) := by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_mass_atTop g hg)).congr fun t => ?_
  simp [mul_comm]

theorem curvature_at_zero (g : CartanFamily) :
    sigmaTowerCurvatureTwoPoint g 0 = (pureYMBeta0 g : ℝ) := by
  have hnot : ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < 1) := by
    intro h
    exact lt_irrefl 0 h.1
  simp [sigmaTowerCurvatureTwoPoint, hnot]

theorem curvature_gram_det_neg (g : CartanFamily) (hg : isValidCompactSimple g) :
    sigmaTowerCurvatureTwoPoint g 0 ^ 2 -
        sigmaTowerCurvatureTwoPoint g (1 / 2) ^ 2 < 0 := by
  rw [curvature_at_zero]
  have hgt : (pureYMBeta0 g : ℝ) < sigmaTowerCurvatureTwoPoint g (1 / 2) :=
    curvature_half_gt_beta0 g hg
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) :=
    Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2
  nlinarith

noncomputable def positiveDecayForm (g : CartanFamily) (N : ℕ) (t : ℝ)
    (x : SigmaObsSpace N) : ℝ :=
  (pureYMBeta0 g : ℝ) * Real.exp (-t * sigmaCasimirMassGap g) *
    ∑ k : Fin (N + 1), Complex.normSq (x.2 k)

theorem positiveDecayForm_nonneg (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) (t : ℝ) (x : SigmaObsSpace N) :
    0 ≤ positiveDecayForm g N t x := by
  have hb : (0 : ℝ) ≤ (pureYMBeta0 g : ℝ) := by
    exact le_of_lt (Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2)
  have hΔ : 0 ≤ sigmaCasimirMassGap g := le_of_lt (sigmaCasimirMassGap_pos g hg)
  have hexp : 0 ≤ Real.exp (-t * sigmaCasimirMassGap g) := Real.exp_nonneg _
  have hsum : 0 ≤ ∑ k : Fin (N + 1), Complex.normSq (x.2 k) :=
    Finset.sum_nonneg fun k _ => Complex.normSq_nonneg _
  have hprod : 0 ≤ (pureYMBeta0 g : ℝ) * Real.exp (-t * sigmaCasimirMassGap g) :=
    mul_nonneg hb hexp
  exact mul_nonneg hprod hsum

theorem positiveDecayForm_coeff (g : CartanFamily) (N : ℕ) (x : SigmaObsSpace N) :
    positiveDecayForm g N 0 x =
      (pureYMBeta0 g : ℝ) * ∑ k : Fin (N + 1), Complex.normSq (x.2 k) := by
  simp [positiveDecayForm, Real.exp_zero]

theorem positiveDecayForm_tendsto_zero (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) (x : SigmaObsSpace N) :
    Filter.Tendsto (fun t : ℝ => positiveDecayForm g N t x) Filter.atTop (nhds 0) := by
  have hexp := tendsto_exp_mass_zero g hg
  have hb : Filter.Tendsto (fun _ : ℝ => (pureYMBeta0 g : ℝ)) Filter.atTop
      (nhds (pureYMBeta0 g : ℝ)) := tendsto_const_nhds
  have hs : Filter.Tendsto
      (fun _ : ℝ => ∑ k : Fin (N + 1), Complex.normSq (x.2 k)) Filter.atTop
      (nhds (∑ k : Fin (N + 1), Complex.normSq (x.2 k))) := tendsto_const_nhds
  have hmul := (hb.mul hexp).mul hs
  have h0 : Filter.Tendsto
      (fun t : ℝ => (pureYMBeta0 g : ℝ) * Real.exp (-sigmaCasimirMassGap g * t) *
        ∑ k : Fin (N + 1), Complex.normSq (x.2 k))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hmul
  refine h0.congr fun t => ?_
  simp [positiveDecayForm, mul_comm, mul_left_comm, mul_assoc]

noncomputable def screenedCurvature (g : CartanFamily) (r : ℝ) : ℝ :=
  if 0 < r ∧ r < 1 then
    (pureYMBeta0 g : ℝ) * Real.exp (-sigmaCasimirMassGap g * r) /
      (r ^ 8 * (Real.log (1 / r)) ^ 2)
  else
    (pureYMBeta0 g : ℝ) * Real.exp (-sigmaCasimirMassGap g * |r|)

theorem screenedCurvature_short_exact (g : CartanFamily) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ 8 * (Real.log (1 / r)) ^ 2 * screenedCurvature g r =
      (pureYMBeta0 g : ℝ) * Real.exp (-sigmaCasimirMassGap g * r) := by
  have hlog : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr0).mpr hr1)
  have hden : r ^ 8 * (Real.log (1 / r)) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 8 hr0.ne') (pow_ne_zero 2 hlog.ne')
  unfold screenedCurvature
  rw [if_pos ⟨hr0, hr1⟩]
  field_simp [hden]

theorem screenedCurvature_short_limit (g : CartanFamily) :
    Filter.Tendsto
      (fun r : ℝ => r ^ 8 * (Real.log (1 / r)) ^ 2 * screenedCurvature g r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pureYMBeta0 g : ℝ)) := by
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio 1, isOpen_Iio, Set.mem_Iio.mpr zero_lt_one, ?_⟩
    intro r ⟨hr1, hr0⟩
    exact ⟨hr0, hr1⟩
  have hexp : Filter.Tendsto (fun r : ℝ => Real.exp (-sigmaCasimirMassGap g * r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have harg := (continuous_const_mul (-sigmaCasimirMassGap g)).tendsto (0 : ℝ)
    rw [mul_zero] at harg
    have hwithin := harg.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
    have hcomp := (Real.continuous_exp.tendsto (0 : ℝ)).comp hwithin
    rw [Real.exp_zero] at hcomp
    exact hcomp.congr fun _ => rfl
  have hb : Filter.Tendsto (fun _ : ℝ => (pureYMBeta0 g : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pureYMBeta0 g : ℝ)) := tendsto_const_nhds
  have hscaled : Filter.Tendsto
      (fun r : ℝ => (pureYMBeta0 g : ℝ) * Real.exp (-sigmaCasimirMassGap g * r))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pureYMBeta0 g : ℝ)) := by
    simpa [mul_one] using hb.mul hexp
  refine hscaled.congr' ?_
  filter_upwards [hmem] with r hr
  exact (screenedCurvature_short_exact g hr.1 hr.2).symm

theorem screenedCurvature_tail (g : CartanFamily) {r : ℝ} (hr : 1 ≤ r) :
    screenedCurvature g r =
      (pureYMBeta0 g : ℝ) * Real.exp (-sigmaCasimirMassGap g * r) := by
  have hnot : ¬ (0 < r ∧ r < 1) := fun h => not_lt_of_ge hr h.2
  simp [screenedCurvature, hnot, abs_of_nonneg (le_trans zero_le_one hr)]

theorem screenedCurvature_tail_tendsto_zero (g : CartanFamily) (hg : isValidCompactSimple g) :
    Filter.Tendsto (fun r : ℝ => screenedCurvature g r) Filter.atTop (nhds 0) := by
  have hexp := tendsto_exp_mass_zero g hg
  have htail :
      (fun r : ℝ => (pureYMBeta0 g : ℝ) * Real.exp (-sigmaCasimirMassGap g * r)) =ᶠ[Filter.atTop]
        fun r => screenedCurvature g r := by
    filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    exact (screenedCurvature_tail g hr).symm
  have hb : Filter.Tendsto (fun _ : ℝ => (pureYMBeta0 g : ℝ)) Filter.atTop
      (nhds (pureYMBeta0 g : ℝ)) := tendsto_const_nhds
  have h0 : Filter.Tendsto
      (fun r : ℝ => (pureYMBeta0 g : ℝ) * Real.exp (-sigmaCasimirMassGap g * r))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hb.mul hexp
  exact h0.congr' htail

end PhysicsTree.Gauge
