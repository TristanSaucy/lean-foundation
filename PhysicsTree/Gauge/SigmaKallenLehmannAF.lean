import PhysicsTree.Gauge.FixedPointClosure
import PhysicsTree.Gauge.SigmaTowerFieldTests
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Reflection-positive, exponentially decaying, asymptotically free Källén–Lehmann kernel

`SigmaTower.no_reflected_gram` and `SigmaTower.no_reflected_limit` prove that
the spliced profile `sigmaTowerCurvatureTwoPoint` cannot arise from positive
reflected pairings (or as a pointwise limit of them), because of the artificial
pole near `r → 1⁻` and the constant tail `b₀(g)` for `r ≥ 1`.

Here we prove that positivity, exponential decay at `Δ_σ(g)`, and the exact
short-distance asymptotic-freedom limit `r⁸ (log(1/r))² G(r) → b₀(g)` are
mutually compatible. For every valid compact simple `g`:
  `ρ_AF(g, E) = (b₀(g) / 5040) * E⁷ / (log E)²`   on `(Δ_σ(g), ∞)`
(well-defined and strictly positive since `Δ_σ(g) > 13/4 > e`) defines the
Laplace-represented kernel
  `G_KL(g, r) = ∫_{E > Δ_σ(g)} exp(-r E) ρ_AF(g, E) dE`   (`r > 0`).

We prove without `sorry` or custom axioms:
1. `klAFKernel_pos`: `0 < G_KL(g, r)` for every `r > 0`.
2. `klAFKernel_os2`: exact OS2 time-reflection positivity for every finite
   complex linear combination at positive times `t_i > 0`.
3. `klAFKernel_exp_decay` & `klAFKernel_tendsto_zero`: for all `r ≥ 1`,
   `G_KL(g, r) ≤ exp(-(r - 1) Δ_σ(g)) G_KL(g, 1) → 0`.
4. `klAFKernel_short_distance_af`: exact Jaffe–Witten short-distance limit
   `r⁸ (log(1/r))² G_KL(g, r) → b₀(g)` as `r → 0⁺`.

Scope: this resolves the two-point positivity and tail defects of
`sigmaTowerCurvatureTwoPoint` via a prescribed positive spectral measure.
It does NOT derive this measure from interacting 4D Yang–Mills gauge dynamics
or construct the interacting higher-point (`n ≥ 3`) Schwinger/Wightman hierarchy.
-/

namespace PhysicsTree.Gauge.SigmaTower

open PhysicsTree.Core PhysicsTree.Analytic MeasureTheory Filter

noncomputable section

/-- Every valid compact simple `g` has `e < Δ_σ(g)` (since `13/4 = 3.25 > e`). -/
theorem exp_one_lt_casimir_gap (g : CartanFamily) (hg : isValidCompactSimple g) :
    Real.exp 1 < sigmaCasimirMassGap g := by
  have h1 : Real.exp 1 < (13 / 4 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : ((13 / 4 : ℚ) : ℝ) < sigmaCasimirMassGap g := casimir_gap_gt_mass_ratio g hg
  have hq : ((13 / 4 : ℚ) : ℝ) = (13 / 4 : ℝ) := by norm_num
  linarith

/-- Positive spectral density `ρ_AF(g, E) = (b₀(g) / 5040) * E⁷ / (log E)²`. -/
def afSpectralDensity (g : CartanFamily) (E : ℝ) : ℝ :=
  ((pureYMBeta0 g : ℝ) / 5040) * (E ^ 7 / (Real.log E) ^ 2)

/-- Laplace-represented Källén–Lehmann Euclidean two-point kernel on `(0, ∞)`. -/
def klAFKernel (g : CartanFamily) (r : ℝ) : ℝ :=
  ∫ E in Set.Ioi (sigmaCasimirMassGap g), Real.exp (-r * E) * afSpectralDensity g E

-- =====================================================================
-- Elementary improper integral `∫_{u > 0} exp(-u) u⁷ du = 5040 = 7!`
-- =====================================================================

private def poly7 (u : ℝ) : ℝ :=
  u ^ 7 + 7 * u ^ 6 + 42 * u ^ 5 + 210 * u ^ 4 + 840 * u ^ 3 + 2520 * u ^ 2 + 5040 * u + 5040

private def anti7 (u : ℝ) : ℝ := -Real.exp (-u) * poly7 u

private theorem hasDerivAt_anti7 (u : ℝ) :
    HasDerivAt anti7 (Real.exp (-u) * u ^ 7) u := by
  have hexp : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-u)) u := by
    have h1 : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id' u).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u := h1.exp
    have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-u) * (-1))) u := h2.fun_neg
    convert h3 using 1
    ring
  have hp7 : HasDerivAt (fun x : ℝ => x ^ 7) (7 * u ^ 6) u := by
    simpa using hasDerivAt_pow 7 u
  have hp6 : HasDerivAt (fun x : ℝ => 7 * x ^ 6) (42 * u ^ 5) u := by
    have h := (hasDerivAt_pow 6 u).const_mul (7 : ℝ)
    convert h using 1; ring
  have hp5 : HasDerivAt (fun x : ℝ => 42 * x ^ 5) (210 * u ^ 4) u := by
    have h := (hasDerivAt_pow 5 u).const_mul (42 : ℝ)
    convert h using 1; ring
  have hp4 : HasDerivAt (fun x : ℝ => 210 * x ^ 4) (840 * u ^ 3) u := by
    have h := (hasDerivAt_pow 4 u).const_mul (210 : ℝ)
    convert h using 1; ring
  have hp3 : HasDerivAt (fun x : ℝ => 840 * x ^ 3) (2520 * u ^ 2) u := by
    have h := (hasDerivAt_pow 3 u).const_mul (840 : ℝ)
    convert h using 1; ring
  have hp2 : HasDerivAt (fun x : ℝ => 2520 * x ^ 2) (5040 * u) u := by
    have h := (hasDerivAt_pow 2 u).const_mul (2520 : ℝ)
    convert h using 1; ring
  have hp1 : HasDerivAt (fun x : ℝ => 5040 * x) 5040 u := by
    simpa using (hasDerivAt_id' u).const_mul (5040 : ℝ)
  have hpoly : HasDerivAt poly7
      (7 * u ^ 6 + 42 * u ^ 5 + 210 * u ^ 4 + 840 * u ^ 3 + 2520 * u ^ 2 + 5040 * u + 5040) u := by
    unfold poly7
    have h := ((((((hp7.add hp6).add hp5).add hp4).add hp3).add hp2).add hp1).add
      (hasDerivAt_const u (5040 : ℝ))
    convert h using 1
    ring
  unfold anti7
  have hprod := hexp.mul hpoly
  convert hprod using 1
  unfold poly7
  ring

private theorem tendsto_anti7_zero : Tendsto anti7 atTop (nhds 0) := by
  have hterm (k : ℕ) (c : ℝ) :
      Tendsto (fun u : ℝ => -(c * (u ^ k * Real.exp (-u)))) atTop (nhds 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul c).neg
    simpa using h
  have hsum : Tendsto (fun u : ℝ =>
      -(1 * (u ^ 7 * Real.exp (-u))) + -(7 * (u ^ 6 * Real.exp (-u))) +
      -(42 * (u ^ 5 * Real.exp (-u))) + -(210 * (u ^ 4 * Real.exp (-u))) +
      -(840 * (u ^ 3 * Real.exp (-u))) + -(2520 * (u ^ 2 * Real.exp (-u))) +
      -(5040 * (u ^ 1 * Real.exp (-u))) + -(5040 * (u ^ 0 * Real.exp (-u)))) atTop (nhds 0) := by
    have h := (((((((hterm 7 1).add (hterm 6 7)).add (hterm 5 42)).add (hterm 4 210)).add
      (hterm 3 840)).add (hterm 2 2520)).add (hterm 1 5040)).add (hterm 0 5040)
    simpa using h
  refine hsum.congr fun u => ?_
  unfold anti7 poly7
  ring

private theorem integrableOn_exp_mul_pow7_zero :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ 7) (Set.Ioi 0) := by
  have hcont : Continuous (fun u : ℝ => Real.exp (-u) * u ^ 7) :=
    (Real.continuous_exp.comp continuous_neg).mul (continuous_pow 7)
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (I := 5040) (a := 0) (b := fun n : ℕ => (n : ℝ))
    (l := atTop) ?_ tendsto_natCast_atTop_atTop ?_
  · intro n
    exact hcont.integrableOn_Ioc
  · have hlim : Tendsto (fun n : ℕ => anti7 (n : ℝ) - anti7 0) atTop (nhds (0 - anti7 0)) :=
      (tendsto_anti7_zero.comp tendsto_natCast_atTop_atTop).sub tendsto_const_nhds
    have hval : 0 - anti7 0 = (5040 : ℝ) := by
      unfold anti7 poly7
      norm_num
    rw [hval] at hlim
    refine hlim.congr fun n => ?_
    have hnonneg : ∀ u ∈ Set.uIcc (0 : ℝ) (n : ℝ), 0 ≤ Real.exp (-u) * u ^ 7 := by
      intro u hu
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hu
        exact hu.1
      positivity
    have hnorm_eq : (∫ u in (0 : ℝ)..(n : ℝ), ‖Real.exp (-u) * u ^ 7‖) =
        ∫ u in (0 : ℝ)..(n : ℝ), Real.exp (-u) * u ^ 7 := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      exact Real.norm_of_nonneg (hnonneg u hu)
    rw [hnorm_eq]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_anti7 u)
      (hcont.intervalIntegrable 0 n)).symm

private theorem integral_exp_mul_pow7_eq :
    (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ 7) = 5040 := by
  have hcont : ContinuousWithinAt anti7 (Set.Ici 0) 0 := by
    have hc : Continuous anti7 := by
      unfold anti7 poly7
      fun_prop
    exact hc.continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun u _ => hasDerivAt_anti7 u)
    (fun u hu => by have : 0 < u := hu; positivity)
    tendsto_anti7_zero
  rw [h]
  unfold anti7 poly7
  norm_num

private theorem integrableOn_exp_r_mul_pow7 {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    IntegrableOn (fun E : ℝ => Real.exp (-r * E) * E ^ 7) (Set.Ioi a) := by
  have hsub : IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ 7) (Set.Ioi (r * a)) :=
    integrableOn_exp_mul_pow7_zero.mono_set (Set.Ioi_subset_Ioi (mul_nonneg hr.le ha))
  have hcomp : IntegrableOn (fun E : ℝ => Real.exp (-(r * E)) * (r * E) ^ 7) (Set.Ioi a) := by
    have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (f := fun u : ℝ => Real.exp (-u) * u ^ 7) a hr).mpr hsub
    exact h
  have hscale := hcomp.const_mul (r⁻¹ ^ 7)
  refine hscale.congr (ae_of_all _ fun E => ?_)
  dsimp only
  rw [mul_pow, ← neg_mul]
  have hrne : r ≠ 0 := hr.ne'
  field_simp [hrne]

-- =====================================================================
-- Integrability, positivity, OS2, and exponential decay of `klAFKernel`
-- =====================================================================

theorem afSpectralDensity_pos_and_le (g : CartanFamily) (hg : isValidCompactSimple g)
    {E : ℝ} (hE : sigmaCasimirMassGap g < E) :
    0 < afSpectralDensity g E ∧
    afSpectralDensity g E ≤ ((pureYMBeta0 g : ℝ) / 5040) * E ^ 7 := by
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) :=
    Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2
  have he : Real.exp 1 < E := lt_trans (exp_one_lt_casimir_gap g hg) hE
  have hE_pos : 0 < E := lt_trans (Real.exp_pos 1) he
  have hlog : 1 < Real.log E := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he
  have hlog_sq : 1 < (Real.log E) ^ 2 := by nlinarith
  unfold afSpectralDensity
  refine ⟨by positivity, ?_⟩
  have hdiv : E ^ 7 / (Real.log E) ^ 2 ≤ E ^ 7 :=
    div_le_self (by positivity) hlog_sq.le
  exact mul_le_mul_of_nonneg_left hdiv (by positivity)

theorem integrableOn_klAF (g : CartanFamily) (hg : isValidCompactSimple g)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun E : ℝ => Real.exp (-r * E) * afSpectralDensity g E)
      (Set.Ioi (sigmaCasimirMassGap g)) := by
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) :=
    Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2
  have hdom : IntegrableOn (fun E : ℝ => ((pureYMBeta0 g : ℝ) / 5040) * (Real.exp (-r * E) * E ^ 7))
      (Set.Ioi (sigmaCasimirMassGap g)) :=
    (integrableOn_exp_r_mul_pow7 hr (sigmaCasimirMassGap_pos g hg).le).const_mul _
  have hmeas : AEStronglyMeasurable (fun E : ℝ => Real.exp (-r * E) * afSpectralDensity g E)
      (volume.restrict (Set.Ioi (sigmaCasimirMassGap g))) := by
    have hcont : ContinuousOn (fun E : ℝ => Real.exp (-r * E) * afSpectralDensity g E)
        (Set.Ioi (sigmaCasimirMassGap g)) := by
      unfold afSpectralDensity
      refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul ?_
      refine continuousOn_const.mul ((continuous_pow 7).continuousOn.div ?_ ?_)
      · refine (Real.continuousOn_log.mono ?_).pow 2
        intro E hE
        exact (lt_trans (sigmaCasimirMassGap_pos g hg) hE).ne'
      · intro E hE
        have he : Real.exp 1 < E := lt_trans (exp_one_lt_casimir_gap g hg) hE
        have hlog : 1 < Real.log E := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) he
        exact pow_ne_zero 2 (lt_trans zero_lt_one hlog).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  have ⟨hpos, hle⟩ := afSpectralDensity_pos_and_le g hg hE
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hpos.le)]
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-r * E)).le
  linarith

/-- Strict positivity `0 < G_KL(g, r)` for every `r > 0`. -/
theorem klAFKernel_pos (g : CartanFamily) (hg : isValidCompactSimple g)
    {r : ℝ} (hr : 0 < r) : 0 < klAFKernel g r := by
  let Δ := sigmaCasimirMassGap g
  let a := Δ + 1
  let b := Δ + 2
  have ha_gt : Δ < a := by dsimp [a]; linarith
  have hb_gt : a < b := by dsimp [a, b]; linarith
  have hΔ_pos : 0 < Δ := sigmaCasimirMassGap_pos g hg
  let c₀ : ℝ := Real.exp (-r * b) * (((pureYMBeta0 g : ℝ) / 5040) * (a ^ 7 / (Real.log b) ^ 2))
  have hb_val : (0 : ℝ) < (pureYMBeta0 g : ℝ) :=
    Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2
  have hlog_b : 1 < Real.log b := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_trans (exp_one_lt_casimir_gap g hg) (lt_trans ha_gt hb_gt))
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀, a]
    positivity
  have hsub : Set.Ioc a b ⊆ Set.Ioi Δ := fun E hE => lt_of_lt_of_le ha_gt hE.1.le
  have hint := integrableOn_klAF g hg hr
  have hle1 : ∫ _ in Set.Ioc a b, c₀ ≤ ∫ E in Set.Ioc a b, Real.exp (-r * E) * afSpectralDensity g E := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
      measurableSet_Ioc fun E hE => ?_
    have hE_gt : Δ < E := hsub hE
    have hE_pos : 0 < E := lt_trans hΔ_pos hE_gt
    have hexp : Real.exp (-r * b) ≤ Real.exp (-r * E) :=
      Real.exp_le_exp.mpr (by nlinarith [hE.2])
    have hpow : a ^ 7 ≤ E ^ 7 := pow_le_pow_left₀ (by dsimp [a]; positivity) hE.1.le 7
    have hlogE_pos : 0 < Real.log E := by
      have : 1 < Real.log E := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) (lt_trans (exp_one_lt_casimir_gap g hg) hE_gt)
      linarith
    have hlog_le : Real.log E ≤ Real.log b := Real.log_le_log hE_pos hE.2
    have hlogsq_le : (Real.log E) ^ 2 ≤ (Real.log b) ^ 2 :=
      pow_le_pow_left₀ hlogE_pos.le hlog_le 2
    have hdiv : a ^ 7 / (Real.log b) ^ 2 ≤ E ^ 7 / (Real.log E) ^ 2 := by
      calc
        a ^ 7 / (Real.log b) ^ 2 ≤ E ^ 7 / (Real.log b) ^ 2 :=
          div_le_div_of_nonneg_right hpow (sq_nonneg _)
        _ ≤ E ^ 7 / (Real.log E) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hlogE_pos) hlogsq_le
    have hdens : ((pureYMBeta0 g : ℝ) / 5040) * (a ^ 7 / (Real.log b) ^ 2) ≤ afSpectralDensity g E :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    exact mul_le_mul hexp hdens (by dsimp [a]; positivity) (Real.exp_pos _).le
  have hle2 : ∫ E in Set.Ioc a b, Real.exp (-r * E) * afSpectralDensity g E ≤ klAFKernel g r := by
    unfold klAFKernel
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun E hE => hsub hE)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    exact mul_nonneg (Real.exp_pos _).le (afSpectralDensity_pos_and_le g hg hE).1.le
  have hconst_val : (∫ _ in Set.Ioc a b, c₀) = c₀ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
      show b - a = 1 by dsimp [a, b]; ring, ENNReal.toReal_ofReal zero_le_one, one_mul]
  linarith

private theorem integrable_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun E => ∑ i ∈ s, f i E) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine (h1.add h2).congr (ae_of_all _ fun E => ?_)
    dsimp only
    rw [Finset.sum_insert ha]
    rfl

private theorem integral_sum_finset {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∑ i ∈ s, ∫ E, f i E ∂μ) = ∫ E, (∑ i ∈ s, f i E) ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]
    have hsum_int : Integrable (fun E => ∑ i ∈ s, f i E) μ :=
      integrable_sum_finset s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [← integral_add (hf a (Finset.mem_insert_self a s)) hsum_int]
    refine integral_congr_ae (ae_of_all _ fun E => ?_)
    dsimp only
    rw [Finset.sum_insert ha]

/-- **Exact OS2 time-reflection positivity of `klAFKernel`**:
for every finite sequence of positive times `t_i > 0` and complex weights `c_i`,
the reflected quadratic form is real and nonnegative. -/
theorem klAFKernel_os2 (g : CartanFamily) (hg : isValidCompactSimple g)
    (m : ℕ) (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (c : Fin m → ℂ) :
    (∑ i : Fin m, ∑ j : Fin m,
        (starRingEnd ℂ) (c i) * c j * ((klAFKernel g (t i + t j) : ℝ) : ℂ)).im = 0 ∧
    0 ≤ (∑ i : Fin m, ∑ j : Fin m,
        (starRingEnd ℂ) (c i) * c j * ((klAFKernel g (t i + t j) : ℝ) : ℂ)).re := by
  constructor
  · have hswap :
        (∑ i : Fin m, ∑ j : Fin m,
            ((starRingEnd ℂ) (c i) * c j * ((klAFKernel g (t i + t j) : ℝ) : ℂ)).im) =
        -(∑ i : Fin m, ∑ j : Fin m,
            ((starRingEnd ℂ) (c i) * c j * ((klAFKernel g (t i + t j) : ℝ) : ℂ)).im) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hconj : ((starRingEnd ℂ) (c i) * c j).im = -((starRingEnd ℂ) (c j) * c i).im := by
        have h : (starRingEnd ℂ) ((starRingEnd ℂ) (c j) * c i) = (starRingEnd ℂ) (c i) * c j := by
          rw [map_mul, starRingEnd_self_apply, mul_comm]
        rw [← h, Complex.conj_im]
      rw [add_comm (t i) (t j)]
      have hL : ((starRingEnd ℂ) (c i) * c j * ((klAFKernel g (t j + t i) : ℝ) : ℂ)).im =
          ((starRingEnd ℂ) (c i) * c j).im * klAFKernel g (t j + t i) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      have hR : ((starRingEnd ℂ) (c j) * c i * ((klAFKernel g (t j + t i) : ℝ) : ℂ)).im =
          ((starRingEnd ℂ) (c j) * c i).im * klAFKernel g (t j + t i) := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hL, hR, hconj]
      ring
    simp only [Complex.im_sum]
    linarith
  · have hre_term (i j : Fin m) :
        ((starRingEnd ℂ) (c i) * c j * ((klAFKernel g (t i + t j) : ℝ) : ℂ)).re =
          ((starRingEnd ℂ) (c i) * c j).re * klAFKernel g (t i + t j) := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp_rw [Complex.re_sum, hre_term]
    have hint (i j : Fin m) :
        IntegrableOn (fun E : ℝ => ((starRingEnd ℂ) (c i) * c j).re *
          (Real.exp (-(t i + t j) * E) * afSpectralDensity g E))
          (Set.Ioi (sigmaCasimirMassGap g)) :=
      (integrableOn_klAF g hg (add_pos (ht i) (ht j))).const_mul _
    have hterm (i j : Fin m) :
        ((starRingEnd ℂ) (c i) * c j).re * klAFKernel g (t i + t j) =
        ∫ E in Set.Ioi (sigmaCasimirMassGap g),
          ((starRingEnd ℂ) (c i) * c j).re *
            (Real.exp (-(t i + t j) * E) * afSpectralDensity g E) := by
      unfold klAFKernel
      rw [← integral_const_mul]
    simp_rw [hterm]
    have hj (i : Fin m) :
        (∑ j : Fin m, ∫ E in Set.Ioi (sigmaCasimirMassGap g),
          ((starRingEnd ℂ) (c i) * c j).re *
            (Real.exp (-(t i + t j) * E) * afSpectralDensity g E)) =
        ∫ E in Set.Ioi (sigmaCasimirMassGap g),
          ∑ j : Fin m, ((starRingEnd ℂ) (c i) * c j).re *
            (Real.exp (-(t i + t j) * E) * afSpectralDensity g E) :=
      integral_sum_finset Finset.univ _ fun j _ => hint i j
    simp_rw [hj]
    rw [integral_sum_finset Finset.univ _ fun i _ =>
      integrable_sum_finset Finset.univ _ fun j _ => hint i j]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hpt :
        (∑ i : Fin m, ∑ j : Fin m, ((starRingEnd ℂ) (c i) * c j).re *
            (Real.exp (-(t i + t j) * E) * afSpectralDensity g E)) =
        ‖∑ i : Fin m, c i * ((Real.exp (-t i * E) : ℝ) : ℂ)‖ ^ 2 * afSpectralDensity g E := by
      have hsq :
          ((starRingEnd ℂ) (∑ i : Fin m, c i * ((Real.exp (-t i * E) : ℝ) : ℂ)) *
            (∑ j : Fin m, c j * ((Real.exp (-t j * E) : ℝ) : ℂ))).re =
          ‖∑ i : Fin m, c i * ((Real.exp (-t i * E) : ℝ) : ℂ)‖ ^ 2 := by
        rw [RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [← hsq, map_sum, Finset.sum_mul, Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Complex.re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp : Real.exp (-(t i + t j) * E) = Real.exp (-t i * E) * Real.exp (-t j * E) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp, map_mul, Complex.conj_ofReal]
      have hprod :
          (starRingEnd ℂ) (c i) * ((Real.exp (-t i * E) : ℝ) : ℂ) *
            (c j * ((Real.exp (-t j * E) : ℝ) : ℂ)) =
          ((starRingEnd ℂ) (c i) * c j) *
            (((Real.exp (-t i * E) * Real.exp (-t j * E) : ℝ) : ℂ)) := by
        push_cast; ring
      have hre_prod :
          (((starRingEnd ℂ) (c i) * c j) *
            (((Real.exp (-t i * E) * Real.exp (-t j * E) : ℝ) : ℂ))).re =
          ((starRingEnd ℂ) (c i) * c j).re * (Real.exp (-t i * E) * Real.exp (-t j * E)) := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hprod, hre_prod]
      ring
    rw [hpt]
    exact mul_nonneg (sq_nonneg _) (afSpectralDensity_pos_and_le g hg hE).1.le

/-- **Exponential decay at rate `Δ_σ(g)`**: for every `r ≥ 1`,
`G_KL(g, r) ≤ exp(-(r - 1) Δ_σ(g)) G_KL(g, 1)`. -/
theorem klAFKernel_exp_decay (g : CartanFamily) (hg : isValidCompactSimple g)
    {r : ℝ} (hr : 1 ≤ r) :
    klAFKernel g r ≤ Real.exp (-(r - 1) * sigmaCasimirMassGap g) * klAFKernel g 1 := by
  unfold klAFKernel
  rw [← integral_const_mul]
  refine integral_mono_ae (integrableOn_klAF g hg (lt_of_lt_of_le zero_lt_one hr))
    ((integrableOn_klAF g hg zero_lt_one).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
  have hρ := (afSpectralDensity_pos_and_le g hg hE).1.le
  have hexp : Real.exp (-r * E) ≤ Real.exp (-(r - 1) * sigmaCasimirMassGap g) * Real.exp (-1 * E) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [show sigmaCasimirMassGap g < E from hE])
  calc
    Real.exp (-r * E) * afSpectralDensity g E
        ≤ (Real.exp (-(r - 1) * sigmaCasimirMassGap g) * Real.exp (-1 * E)) * afSpectralDensity g E :=
      mul_le_mul_of_nonneg_right hexp hρ
    _ = Real.exp (-(r - 1) * sigmaCasimirMassGap g) * (Real.exp (-1 * E) * afSpectralDensity g E) := by
      ring

theorem klAFKernel_tendsto_zero (g : CartanFamily) (hg : isValidCompactSimple g) :
    Tendsto (fun r : ℝ => klAFKernel g r) atTop (nhds 0) := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have htop : Tendsto (fun r : ℝ => (r - 1) * sigmaCasimirMassGap g) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const hΔ
  have hbound : Tendsto
      (fun r : ℝ => Real.exp (-(r - 1) * sigmaCasimirMassGap g) * klAFKernel g 1)
      atTop (nhds 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).mul_const (klAFKernel g 1)
    have h0 : (0 : ℝ) * klAFKernel g 1 = 0 := zero_mul _
    rw [h0] at h
    refine h.congr fun r => ?_
    dsimp [Function.comp_def]
    congr 2
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact (klAFKernel_pos g hg (lt_of_lt_of_le zero_lt_one hr)).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact klAFKernel_exp_decay g hg hr

-- =====================================================================
-- Exact Jaffe–Witten short-distance asymptotic-freedom limit (`r → 0⁺`)
-- =====================================================================

/-- **Exact short-distance asymptotic freedom of the reflection-positive kernel**:
`lim_{r → 0⁺} r⁸ (log(1/r))² G_KL(g, r) = b₀(g)`. -/
theorem klAFKernel_short_distance_af (g : CartanFamily) (hg : isValidCompactSimple g) :
    Tendsto (fun r : ℝ => r ^ 8 * (Real.log (1 / r)) ^ 2 * klAFKernel g r)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pureYMBeta0 g : ℝ)) := by
  let Δ := sigmaCasimirMassGap g
  have hΔ_pos : 0 < Δ := sigmaCasimirMassGap_pos g hg
  let r₀ : ℝ := min (1 / 4) (1 / (Δ ^ 2 + 1))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hmem_small : Set.Ioo (0 : ℝ) r₀ ∈ nhdsWithin 0 (Set.Ioi 0) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio r₀, isOpen_Iio, hr₀_pos, fun r ⟨hr1, hr0⟩ => ⟨hr0, hr1⟩⟩
  -- Rescale `u = r E`: for `r > 0`, `r⁸ (log(1/r))² G_KL(g, r) = (b₀ / 5040) * I(r)`
  -- where `I(r) = ∫_{u > r Δ} exp(-u) u⁷ (log(1/r) / log(u/r))² du`.
  let K (r u : ℝ) : ℝ :=
    Real.exp (-u) * u ^ 7 * (Real.log (1 / r) / Real.log (u / r)) ^ 2
  have hrescale : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      r ^ 8 * (Real.log (1 / r)) ^ 2 * klAFKernel g r =
        ((pureYMBeta0 g : ℝ) / 5040) *
          ((∫ u in Set.Ioc (r * Δ) (Real.sqrt r), K r u) +
           (∫ u in Set.Ioi (Real.sqrt r), K r u)) := by
    filter_upwards [hmem_small] with r ⟨hr0, hrr₀⟩
    have hr_lt_quarter : r < 1 / 4 := lt_of_lt_of_le hrr₀ (min_le_left _ _)
    have hr_lt_inv : r < 1 / (Δ ^ 2 + 1) := lt_of_lt_of_le hrr₀ (min_le_right _ _)
    have hrΔ_lt_sqrt : r * Δ < Real.sqrt r := by
      have hsq : (r * Δ) ^ 2 < r := by
        have h1 : r * (Δ ^ 2 + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hr_lt_inv
        nlinarith [sq_pos_of_pos hΔ_pos]
      rw [← Real.sqrt_sq (mul_nonneg hr0.le hΔ_pos.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => Real.exp (-u) * ((u / r) ^ 7 / (Real.log (u / r)) ^ 2)) Δ hr0
    have hkl : klAFKernel g r =
        ((pureYMBeta0 g : ℝ) / 5040) *
          (r⁻¹ * ∫ u in Set.Ioi (r * Δ), Real.exp (-u) * ((u / r) ^ 7 / (Real.log (u / r)) ^ 2)) := by
      unfold klAFKernel afSpectralDensity
      have hrew : (fun E : ℝ => Real.exp (-r * E) * (((pureYMBeta0 g : ℝ) / 5040) * (E ^ 7 / (Real.log E) ^ 2))) =
          fun E => ((pureYMBeta0 g : ℝ) / 5040) * (Real.exp (-(r * E)) * ((r * E / r) ^ 7 / (Real.log (r * E / r)) ^ 2)) := by
        funext E
        rw [mul_div_cancel_left₀ E hr0.ne', neg_mul]
        ring
      rw [hrew, integral_const_mul, hcomp, smul_eq_mul]
    have hmul_in :
        r ^ 8 * (Real.log (1 / r)) ^ 2 *
          (r⁻¹ * ∫ u in Set.Ioi (r * Δ), Real.exp (-u) * ((u / r) ^ 7 / (Real.log (u / r)) ^ 2)) =
        ∫ u in Set.Ioi (r * Δ), K r u := by
      rw [← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only [K]
      rw [div_pow, div_pow]
      have hrne : r ≠ 0 := hr0.ne'
      field_simp [hrne]
    have hIntK : IntegrableOn (K r) (Set.Ioi (r * Δ)) := by
      have hbase := (integrableOn_klAF g hg hr0).const_mul (5040 / (pureYMBeta0 g : ℝ))
      have hsub := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (f := fun u : ℝ => Real.exp (-u) * ((u / r) ^ 7 / (Real.log (u / r)) ^ 2)) Δ hr0).mp
        (hbase.congr (ae_of_all _ fun E => by
          dsimp only
          unfold afSpectralDensity
          have hbne : (pureYMBeta0 g : ℝ) ≠ 0 :=
            (Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2).ne'
          rw [mul_div_cancel_left₀ E hr0.ne', neg_mul]
          field_simp [hbne]))
      have hsc := hsub.const_mul (r ^ 7 * (Real.log (1 / r)) ^ 2)
      refine hsc.congr (ae_of_all _ fun u => ?_)
      dsimp only [K]
      rw [div_pow, div_pow]
      have hrne : r ≠ 0 := hr0.ne'
      field_simp [hrne]
    have hunion : Set.Ioi (r * Δ) = Set.Ioc (r * Δ) (Real.sqrt r) ∪ Set.Ioi (Real.sqrt r) :=
      (Set.Ioc_union_Ioi_eq_Ioi hrΔ_lt_sqrt.le).symm
    have hsplit : (∫ u in Set.Ioi (r * Δ), K r u) =
        (∫ u in Set.Ioc (r * Δ) (Real.sqrt r), K r u) + (∫ u in Set.Ioi (Real.sqrt r), K r u) := by
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hIntK.mono_set (Set.Ioc_subset_Ioi_self))
        (hIntK.mono_set (Set.Ioi_subset_Ioi hrΔ_lt_sqrt.le))]
    rw [hkl, ← mul_assoc, mul_comm (r ^ 8 * (Real.log (1 / r)) ^ 2), mul_assoc, hmul_in, hsplit]
  -- Piece 1: `∫_{u ∈ (r Δ, √r]} K r u → 0` as `r → 0⁺` (bounded by `r² → 0`).
  have hpiece1 : Tendsto (fun r : ℝ => ∫ u in Set.Ioc (r * Δ) (Real.sqrt r), K r u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsq0 : Tendsto (fun r : ℝ => r ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq0 ?_ ?_
    · filter_upwards [hmem_small] with r ⟨hr0, _⟩
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := lt_trans (mul_pos hr0 hΔ_pos) hu.1
      dsimp only [K]
      positivity
    · filter_upwards [hmem_small] with r ⟨hr0, hrr₀⟩
      have hr_lt_quarter : r < 1 / 4 := lt_of_lt_of_le hrr₀ (min_le_left _ _)
      have hr_lt_inv : r < 1 / (Δ ^ 2 + 1) := lt_of_lt_of_le hrr₀ (min_le_right _ _)
      have hrΔ_lt_sqrt : r * Δ < Real.sqrt r := by
        have hsq : (r * Δ) ^ 2 < r := by
          have h1 : r * (Δ ^ 2 + 1) < 1 := (lt_div_iff₀ (by positivity)).mp hr_lt_inv
          nlinarith [sq_pos_of_pos hΔ_pos]
        rw [← Real.sqrt_sq (mul_nonneg hr0.le hΔ_pos.le)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      have hlog_inv_pos : 0 < Real.log (1 / r) :=
        Real.log_pos ((one_lt_div hr0).mpr (by linarith))
      have hlog_inv_le : Real.log (1 / r) ≤ 1 / r := by
        have h := Real.log_le_sub_one_of_pos (div_pos one_pos hr0)
        linarith
      let C : ℝ := (Real.sqrt r) ^ 7 * (Real.log (1 / r)) ^ 2
      have hInt1 : IntegrableOn (K r) (Set.Ioc (r * Δ) (Real.sqrt r)) := by
        refine (integrableOn_const (C := C) (by simp)).mono' ?_ ?_
        · have hcont : ContinuousOn (K r) (Set.Ioc (r * Δ) (Real.sqrt r)) := by
            dsimp only [K]
            refine ((Real.continuous_exp.comp continuous_neg).mul (continuous_pow 7)).continuousOn.mul ?_
            refine (continuousOn_const.div ?_ ?_).pow 2
            · refine Real.continuousOn_log.comp (continuous_id.div_const r).continuousOn ?_
              intro u hu
              exact (div_pos (lt_trans (mul_pos hr0 hΔ_pos) hu.1) hr0).ne'
            · intro u hu
              have hgt : Δ < u / r := (lt_div_iff₀ hr0).mpr (by simpa [mul_comm] using hu.1)
              have he : Real.exp 1 < u / r := lt_trans (exp_one_lt_casimir_gap g hg) hgt
              have hlog : 1 < Real.log (u / r) := by
                rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
              exact (lt_trans zero_lt_one hlog).ne'
          exact hcont.aestronglyMeasurable measurableSet_Ioc
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hu0 : 0 < u := lt_trans (mul_pos hr0 hΔ_pos) hu.1
          have hgt : Δ < u / r := (lt_div_iff₀ hr0).mpr (by simpa [mul_comm] using hu.1)
          have hlog : 1 < Real.log (u / r) := by
            rw [← Real.log_exp 1]
            exact Real.log_lt_log (Real.exp_pos 1) (lt_trans (exp_one_lt_casimir_gap g hg) hgt)
          have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hpow : u ^ 7 ≤ (Real.sqrt r) ^ 7 := pow_le_pow_left₀ hu0.le hu.2 7
          have hdiv : (Real.log (1 / r) / Real.log (u / r)) ^ 2 ≤ (Real.log (1 / r)) ^ 2 := by
            rw [div_pow]
            exact div_le_self (sq_nonneg _) (by nlinarith)
          rw [Real.norm_of_nonneg (by dsimp only [K]; positivity)]
          dsimp only [K, C]
          calc
            Real.exp (-u) * u ^ 7 * (Real.log (1 / r) / Real.log (u / r)) ^ 2
                ≤ 1 * (Real.sqrt r) ^ 7 * (Real.log (1 / r)) ^ 2 := by
              refine mul_le_mul (mul_le_mul hexp hpow (by positivity) zero_le_one) hdiv
                (sq_nonneg _) (by positivity)
            _ = (Real.sqrt r) ^ 7 * (Real.log (1 / r)) ^ 2 := by rw [one_mul]
      have hmono : (∫ u in Set.Ioc (r * Δ) (Real.sqrt r), K r u) ≤ ∫ _ in Set.Ioc (r * Δ) (Real.sqrt r), C := by
        refine setIntegral_mono_on hInt1 (integrableOn_const (by simp)) measurableSet_Ioc fun u hu => ?_
        have hu0 : 0 < u := lt_trans (mul_pos hr0 hΔ_pos) hu.1
        have hgt : Δ < u / r := (lt_div_iff₀ hr0).mpr (by simpa [mul_comm] using hu.1)
        have hlog : 1 < Real.log (u / r) := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) (lt_trans (exp_one_lt_casimir_gap g hg) hgt)
        have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hpow : u ^ 7 ≤ (Real.sqrt r) ^ 7 := pow_le_pow_left₀ hu0.le hu.2 7
        have hdiv : (Real.log (1 / r) / Real.log (u / r)) ^ 2 ≤ (Real.log (1 / r)) ^ 2 := by
          rw [div_pow]
          exact div_le_self (sq_nonneg _) (by nlinarith)
        dsimp only [K, C]
        calc
          Real.exp (-u) * u ^ 7 * (Real.log (1 / r) / Real.log (u / r)) ^ 2
              ≤ 1 * (Real.sqrt r) ^ 7 * (Real.log (1 / r)) ^ 2 :=
            mul_le_mul (mul_le_mul hexp hpow (by positivity) zero_le_one) hdiv
              (sq_nonneg _) (by positivity)
          _ = _ := by rw [one_mul]
      have hvol : (∫ _ in Set.Ioc (r * Δ) (Real.sqrt r), C) ≤ Real.sqrt r * C := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hrΔ_lt_sqrt.le)]
        refine mul_le_mul_of_nonneg_right ?_ (by dsimp [C]; positivity)
        linarith [mul_pos hr0 hΔ_pos]
      have hsq8 : Real.sqrt r * (Real.sqrt r) ^ 7 = r ^ 4 := by
        calc
          Real.sqrt r * (Real.sqrt r) ^ 7 = ((Real.sqrt r) ^ 2) ^ 4 := by ring
          _ = r ^ 4 := by rw [Real.sq_sqrt hr0.le]
      have hC_le : Real.sqrt r * C ≤ r ^ 2 := by
        dsimp only [C]
        rw [← mul_assoc, hsq8]
        have hlog2 : (Real.log (1 / r)) ^ 2 ≤ (1 / r) ^ 2 :=
          pow_le_pow_left₀ hlog_inv_pos.le hlog_inv_le 2
        calc
          r ^ 4 * (Real.log (1 / r)) ^ 2 ≤ r ^ 4 * (1 / r) ^ 2 :=
            mul_le_mul_of_nonneg_left hlog2 (by positivity)
          _ = r ^ 2 := by field_simp [hr0.ne']
      exact (hmono.trans hvol).trans hC_le
  -- Piece 2: Dominated convergence on `Set.Ioi 0` for `1_{u > √r} K r u → exp(-u) u⁷`.
  let F (r u : ℝ) : ℝ := if Real.sqrt r < u then K r u else 0
  have hpiece2_eq : ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∫ u in Set.Ioi (Real.sqrt r), K r u) = ∫ u in Set.Ioi (0 : ℝ), F r u := by
    filter_upwards [hmem_small] with r ⟨hr0, _⟩
    have hsub : Set.Ioi (Real.sqrt r) ⊆ Set.Ioi (0 : ℝ) :=
      Set.Ioi_subset_Ioi (Real.sqrt_nonneg r)
    have hrestr : ∫ u in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioi (Real.sqrt r)) (K r) u =
        ∫ u in Set.Ioi (Real.sqrt r), K r u := by
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr hsub]
    rw [← hrestr]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp [F, Set.indicator, Set.mem_Ioi]
  have hpiece2_lim : Tendsto (fun r : ℝ => ∫ u in Set.Ioi (0 : ℝ), F r u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ 7)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun u : ℝ => 4 * (Real.exp (-u) * u ^ 7)) ?_ ?_
      (integrableOn_exp_mul_pow7_zero.const_mul 4) ?_
    · filter_upwards [hmem_small] with r ⟨hr0, hrr₀⟩
      have hr_lt_quarter : r < 1 / 4 := lt_of_lt_of_le hrr₀ (min_le_left _ _)
      have hcont : ContinuousOn (K r) (Set.Ioi (Real.sqrt r)) := by
        dsimp only [K]
        refine ((Real.continuous_exp.comp continuous_neg).mul (continuous_pow 7)).continuousOn.mul ?_
        refine (continuousOn_const.div ?_ ?_).pow 2
        · refine Real.continuousOn_log.comp (continuous_id.div_const r).continuousOn ?_
          intro u hu
          exact (div_pos (lt_trans (Real.sqrt_pos.mpr hr0) hu) hr0).ne'
        · intro u hu
          have hgt : 2 < u / r := by
            have hsr : Real.sqrt r / r = 1 / Real.sqrt r := by
              have hsne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
              field_simp [hsne, hr0.ne']
              exact Real.sq_sqrt hr0.le
            have h2 : 2 < 1 / Real.sqrt r := by
              rw [lt_div_iff₀ (Real.sqrt_pos.mpr hr0)]
              have : Real.sqrt r < 1 / 2 := by
                rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
                exact Real.sqrt_lt_sqrt hr0.le hr_lt_quarter
              linarith
            calc
              2 < 1 / Real.sqrt r := h2
              _ = Real.sqrt r / r := hsr.symm
              _ < u / r := div_lt_div_of_pos_right hu hr0
          exact (Real.log_pos (by linarith)).ne'
      have hsub : Set.Ioi (Real.sqrt r) ⊆ Set.Ioi (0 : ℝ) :=
        Set.Ioi_subset_Ioi (Real.sqrt_nonneg r)
      have hmeasK : AEStronglyMeasurable (Set.indicator (Set.Ioi (Real.sqrt r)) (K r))
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
        rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_left.mpr hsub]
        exact hcont.aestronglyMeasurable measurableSet_Ioi
      refine hmeasK.congr (ae_of_all _ fun u => ?_)
      simp [F, Set.indicator, Set.mem_Ioi]
    · filter_upwards [hmem_small] with r ⟨hr0, hrr₀⟩
      have hr_lt_quarter : r < 1 / 4 := lt_of_lt_of_le hrr₀ (min_le_left _ _)
      have hlog_inv_pos : 0 < Real.log (1 / r) :=
        Real.log_pos ((one_lt_div hr0).mpr (by linarith))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      dsimp only [F]
      split_ifs with hgt
      · have hratio : Real.log (1 / r) / Real.log (u / r) ≤ 2 := by
          have hhalf : (1 / 2 : ℝ) * Real.log (1 / r) < Real.log (u / r) := by
            have hlog_sqrt : Real.log (1 / Real.sqrt r) = (1 / 2 : ℝ) * Real.log (1 / r) := by
              rw [Real.log_div one_ne_zero (Real.sqrt_pos.mpr hr0).ne',
                Real.log_div one_ne_zero hr0.ne', Real.log_one, Real.log_sqrt hr0.le]
              ring
            have h1 : 1 / Real.sqrt r < u / r := by
              have hsr : 1 / Real.sqrt r = Real.sqrt r / r := by
                have hsne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
                field_simp [hsne, hr0.ne']
                exact (Real.sq_sqrt hr0.le).symm
              rw [hsr]
              exact div_lt_div_of_pos_right hgt hr0
            rw [← hlog_sqrt]
            exact Real.log_lt_log (div_pos one_pos (Real.sqrt_pos.mpr hr0)) h1
          have hlog_ur_pos : 0 < Real.log (u / r) := by linarith
          exact (div_le_iff₀ hlog_ur_pos).mpr (by linarith)
        have hratio_nonneg : 0 ≤ Real.log (1 / r) / Real.log (u / r) := by
          have hgt1 : 1 < u / r := by
            have hsr : Real.sqrt r / r = 1 / Real.sqrt r := by
              have hsne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr0).ne'
              field_simp [hsne, hr0.ne']
              exact Real.sq_sqrt hr0.le
            have h2 : 1 < 1 / Real.sqrt r := by
              rw [lt_div_iff₀ (Real.sqrt_pos.mpr hr0), one_mul]
              rw [← Real.sqrt_one]
              exact Real.sqrt_lt_sqrt hr0.le (by linarith)
            calc
              1 < 1 / Real.sqrt r := h2
              _ = Real.sqrt r / r := hsr.symm
              _ < u / r := div_lt_div_of_pos_right hgt hr0
          exact div_nonneg hlog_inv_pos.le (Real.log_pos hgt1).le
        have hsq : (Real.log (1 / r) / Real.log (u / r)) ^ 2 ≤ 4 := by
          have h := pow_le_pow_left₀ hratio_nonneg hratio 2
          linarith
        rw [Real.norm_of_nonneg (by dsimp only [K]; positivity)]
        dsimp only [K]
        have hbase_nonneg : 0 ≤ Real.exp (-u) * u ^ 7 := by positivity
        nlinarith
      · rw [norm_zero]
        positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hlog_top : Tendsto (fun r : ℝ => Real.log (1 / r))
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have hinv : Tendsto (fun r : ℝ => 1 / r) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
          simpa [one_div] using tendsto_inv_nhdsGT_zero
        exact Real.tendsto_log_atTop.comp hinv
      have hdiv_zero : Tendsto (fun r : ℝ => Real.log u / Real.log (1 / r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_const_nhds.div_atTop hlog_top
      have hdenom : Tendsto (fun r : ℝ => 1 + Real.log u / Real.log (1 / r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using tendsto_const_nhds.add hdiv_zero
      have hquot : Tendsto (fun r : ℝ => (1 / (1 + Real.log u / Real.log (1 / r))) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h1 : Tendsto (fun r : ℝ => (1 : ℝ) / (1 + Real.log u / Real.log (1 / r)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : ℝ) / 1)) :=
          tendsto_const_nhds.div hdenom one_ne_zero
        have h2 := h1.pow 2
        simpa only [div_one, one_pow] using h2
      have hK_lim : Tendsto (fun r : ℝ => Real.exp (-u) * u ^ 7 *
          (1 / (1 + Real.log u / Real.log (1 / r))) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-u) * u ^ 7)) := by
        simpa using tendsto_const_nhds.mul hquot
      refine hK_lim.congr' ?_
      have hmin_pos : (0 : ℝ) < min (u ^ 2) (1 / 2) :=
        lt_min (sq_pos_of_pos hu0) (by norm_num)
      have hmem_u : Set.Ioo (0 : ℝ) (min (u ^ 2) (1 / 2)) ∈ nhdsWithin 0 (Set.Ioi 0) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio (min (u ^ 2) (1 / 2)), isOpen_Iio, Set.mem_Iio.mpr hmin_pos,
          fun r ⟨hr1, hr0⟩ => ⟨hr0, Set.mem_Iio.mp hr1⟩⟩
      filter_upwards [hmem_u] with r ⟨hr0, hru⟩
      have hr_u2 : r < u ^ 2 := lt_of_lt_of_le hru (min_le_left _ _)
      have hr_half : r < 1 / 2 := lt_of_lt_of_le hru (min_le_right _ _)
      have hsqrt_lt : Real.sqrt r < u := by
        rw [← Real.sqrt_sq hu0.le]
        exact Real.sqrt_lt_sqrt hr0.le hr_u2
      have hlog_inv_ne : Real.log (1 / r) ≠ 0 :=
        (Real.log_pos ((one_lt_div hr0).mpr (by linarith))).ne'
      have hlog_split : Real.log (u / r) = Real.log (1 / r) + Real.log u := by
        rw [show u / r = (1 / r) * u by ring, Real.log_mul (div_pos one_pos hr0).ne' hu0.ne']
      dsimp only [F, K]
      rw [ite_eq_left hsqrt_lt, hlog_split]
      congr 1
      have hq : 1 / (1 + Real.log u / Real.log (1 / r)) =
          Real.log (1 / r) / (Real.log (1 / r) + Real.log u) := by
        field_simp [hlog_inv_ne]
      rw [hq]
  have hpiece2 : Tendsto (fun r : ℝ => ∫ u in Set.Ioi (Real.sqrt r), K r u)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 5040) := by
    rw [integral_exp_mul_pow7_eq] at hpiece2_lim
    exact hpiece2_lim.congr' (hpiece2_eq.mono fun _ h => h.symm)
  have htotal : Tendsto (fun r : ℝ =>
      ((pureYMBeta0 g : ℝ) / 5040) *
        ((∫ u in Set.Ioc (r * Δ) (Real.sqrt r), K r u) +
         (∫ u in Set.Ioi (Real.sqrt r), K r u)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (pureYMBeta0 g : ℝ)) := by
    have h := (hpiece1.add hpiece2).const_mul ((pureYMBeta0 g : ℝ) / 5040)
    have hval : ((pureYMBeta0 g : ℝ) / 5040) * (0 + 5040) = (pureYMBeta0 g : ℝ) := by ring
    rwa [hval] at h
  exact htotal.congr' (hrescale.mono fun _ h => h.symm)

end

end PhysicsTree.Gauge.SigmaTower
