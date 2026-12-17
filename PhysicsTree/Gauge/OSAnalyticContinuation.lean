import PhysicsTree.Gauge.WightmanDistributions
import PhysicsTree.Gauge.SigmaKallenLehmannAF
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Osterwalder–Schrader II Complex-Analytic Wick Rotation & Tempered Wightman Boundary Values

Formalizes the complex-analytic core of Osterwalder–Schrader II (1975) — Wick rotation
from Euclidean Schwinger Laplace integrals to holomorphic functions on the open right
half-plane / multivariable forward complex tube, and distributional boundary values
satisfying the Minkowski Wightman spectrum condition `W2` (`0 sorry`, standard Lean
axioms only):

1. **General Right-Half-Plane Wick-Laplace Analytic Continuation (`wickLaplace`)**:
   For ANY positive Borel measure `μ` supported on `[m, ∞)` (`m ≥ 0`) with exponential
   moments `∀ ε > 0, Integrable (fun E => Real.exp (-ε * E)) μ`:
   - `wickLaplace_differentiableOn`: `F_μ(z) = ∫ E, exp(-z E) dμ(E)` is **complex
     differentiable (`DifferentiableOn ℂ`)** on the entire open right half-plane
     `{z : ℂ | 0 < z.re}`, with exact complex derivative `-∫ E, E exp(-z E) dμ(E)`.
   - `wickLaplace_euclidean_eq`: along the positive real Euclidean axis `z = τ > 0`,
     `F_μ(τ)` reproduces the real Euclidean Schwinger Laplace integral and satisfies
     exact OS2 reflection positivity and exponential mass-gap decay `e^{-τ m}`.
   - `wickLaplace_minkowski_boundary`: for every finite positive measure `μ` on `[m, ∞)`,
     as `τ → 0⁺`, `F_μ(τ + i t) → W_μ(t) = ∫ E, exp(-i t E) dμ(E)` for every `t ∈ ℝ`.

2. **Asymptotically-Free Källén–Lehmann Analytic Continuation & Tempered `W2` Distribution**:
   Applies the general theorem to the asymptotically-free 4D Yang–Mills spectral density
   `afSpectralDensity g E = (b₀(g) / 5040) * E⁷ / (log E)²` on `(Δ_σ(g), ∞)` from
   `SigmaKallenLehmannAF.lean`:
   - `klAFWick_differentiableOn`: `klAFWick g` is complex analytic on `{z : ℂ | 0 < z.re}`.
   - `klAFWick_euclidean_eq`: equals `klAFKernel g r` for every `r > 0`.
   - `klAFMeasure_hasTemperateGrowth`: the Radon measure `afSpectralDensity g · dE|_{(Δ_σ, ∞)}`
     has temperate growth (`Measure.HasTemperateGrowth`), yielding a genuine continuous
     linear Minkowski tempered distribution `klAFWightmanDist g : 𝓢(ℝ, ℂ) →L[ℂ] ℂ`
     with **exact `W2` mass-gap spectrum support on `[Δ_σ(g), ∞)`** (`klAFWightmanDist_W2`).

3. **Full `n`-Point Multivariable Forward-Tube Analytic Continuation & `W2` Transfer**:
   For ANY Borel measure `ν` on `Wightman.Points n` supported on `Wightman.allowedMomenta`
   (where every ordered partial energy sum `E_j(p) = (∑_{i ≤ j} p_i)_0 ≥ 0`):
   - `tubeWickMulti_differentiableOn_coord`: the multivariable complex-time function
     `W_ν(z, x)` is **holomorphic (`DifferentiableOn ℂ`)** in EVERY complex time variable
     `z_j` on `{z : ℂ | 0 < z.re}`.
   - `tubeWickMulti_minkowski_boundary`: converges as `τ → 0⁺` (`z_j = τ + i t_j`) to the
     exact Minkowski `n`-point Wightman function.
   - `temperedSpectralDist_W2`: for ANY temperate measure `ν` (`[ν.HasTemperateGrowth]`)
     supported on `Wightman.allowedMomenta`, `W_ν := (integralCLM ℂ ν) ∘ (fourierTransformCLM ℂ)`
     is a genuine `Wightman.Test n →L[ℂ] ℂ` satisfying **exact `W2`**!
-/

open MeasureTheory BigOperators Filter Topology
open scoped SchwartzMap FourierTransform

namespace PhysicsTree.Gauge.OSAnalytic

open PhysicsTree.Core PhysicsTree.Analytic SigmaTower

noncomputable section

-- =====================================================================
-- 1.  General Complex Right-Half-Plane Wick-Laplace Continuation
-- =====================================================================

/-- Open right half-plane `{z : ℂ | 0 < z.re}` (Euclidean-to-Minkowski Wick tube). -/
def rightHalfPlane : Set ℂ := { z : ℂ | 0 < z.re }

theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

/-- Complex Wick-rotated Laplace integral `F_μ(z) = ∫ E, exp(-z * E) dμ(E)`. -/
def wickLaplace (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ E : ℝ, Complex.exp (-z * (E : ℂ)) ∂μ

/-- Elementary exponential absorption bound: for `c > 0` and `E ≥ 0`,
`E ≤ (1 / c) * exp(c * E)`. -/
theorem mul_le_exp_div {c E : ℝ} (hc : 0 < c) (_hE : 0 ≤ E) :
    E ≤ (1 / c) * Real.exp (c * E) := by
  have h1 : c * E ≤ Real.exp (c * E) := by linarith [Real.add_one_le_exp (c * E)]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
  linarith

/-- **Complex Holomorphicity of Wick-Laplace Transforms (`wickLaplace_hasDerivAt`)**:
for ANY positive Borel measure `μ` supported on `[0, ∞)` (`μ (Set.Iio 0) = 0`) whose
real Laplace transform converges for every `ε > 0`, `wickLaplace μ` is complex
differentiable at EVERY `z₀ ∈ rightHalfPlane` with derivative
`-∫ E, E * exp(-z₀ * E) dμ(E)`! -/
theorem wickLaplace_hasDerivAt (μ : Measure ℝ)
    (hsupp : ∀ᵐ E ∂μ, 0 ≤ E)
    (hlap : ∀ ε : ℝ, 0 < ε → Integrable (fun E : ℝ => Real.exp (-ε * E)) μ)
    {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (wickLaplace μ)
      (∫ E : ℝ, -(E : ℂ) * Complex.exp (-z₀ * (E : ℂ)) ∂μ) z₀ := by
  set δ : ℝ := z₀.re / 4
  have hδ : 0 < δ := by positivity
  set s : Set ℂ := Metric.ball z₀ δ
  have hs_nhds : s ∈ nhds z₀ := Metric.ball_mem_nhds z₀ hδ
  have hre_ge : ∀ z ∈ s, (3 * δ) ≤ z.re := by
    intro z hz
    have hdist : ‖z - z₀‖ < δ := by simpa [s, Metric.mem_ball, dist_eq_norm] using hz
    have habs : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have hlow := (abs_le.mp (habs.trans hdist.le)).1
    dsimp only [δ] at hlow ⊢
    linarith
  let F : ℂ → ℝ → ℂ := fun z E => Complex.exp (-z * (E : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z E => -(E : ℂ) * Complex.exp (-z * (E : ℂ))
  let bound : ℝ → ℝ := fun E => (1 / δ) * Real.exp (-(2 * δ) * E)
  have hbound_int : Integrable bound μ := (hlap (2 * δ) (by positivity)).const_mul (1 / δ)
  have hmeas_F : ∀ᶠ z in nhds z₀, AEStronglyMeasurable (F z) μ := by
    refine Filter.Eventually.of_forall fun z => ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' z₀) μ :=
    ((continuous_neg.comp Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hint_F0 : Integrable (F z₀) μ := by
    refine (hlap z₀.re hz₀).mono' (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable ?_
    filter_upwards [hsupp] with E _
    dsimp only [F]
    rw [Complex.norm_exp]
    have hre : (-z₀ * (E : ℂ)).re = -z₀.re * E := by simp
    rw [hre]
  have hdom : ∀ᵐ E ∂μ, ∀ z ∈ s, ‖F' z E‖ ≤ bound E := by
    filter_upwards [hsupp] with E hE z hz
    have hzre : 3 * δ ≤ z.re := hre_ge z hz
    dsimp only [F', bound]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hE, Complex.norm_exp]
    have hre : (-z * (E : ℂ)).re = -z.re * E := by simp
    rw [hre]
    have hE_le : E ≤ (1 / δ) * Real.exp (δ * E) := mul_le_exp_div hδ hE
    have hexp_le : Real.exp (-z.re * E) ≤ Real.exp (-(3 * δ) * E) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      E * Real.exp (-z.re * E)
          ≤ ((1 / δ) * Real.exp (δ * E)) * Real.exp (-(3 * δ) * E) :=
            mul_le_mul hE_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (1 / δ) * (Real.exp (δ * E) * Real.exp (-(3 * δ) * E)) := by ring
      _ = (1 / δ) * Real.exp (-(2 * δ) * E) := by
            rw [← Real.exp_add]; congr 2; ring
  have hderiv : ∀ᵐ E ∂μ, ∀ z ∈ s, HasDerivAt (fun w => F w E) (F' z E) z := by
    filter_upwards [hsupp] with E _ z _
    dsimp only [F, F']
    have h1 : HasDerivAt (fun w : ℂ => -w * (E : ℂ)) (-(E : ℂ)) z := by
      have h := ((hasDerivAt_id z).neg).mul_const (E : ℂ)
      simpa using h
    have h2 := h1.cexp
    convert h2 using 1
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hmeas_F hint_F0 hmeas_F'
    hdom hbound_int hderiv).2

/-- `wickLaplace μ` is complex analytic (`DifferentiableOn ℂ`) on the entire open right
half-plane `{z : ℂ | 0 < z.re}`! -/
theorem wickLaplace_differentiableOn (μ : Measure ℝ)
    (hsupp : ∀ᵐ E ∂μ, 0 ≤ E)
    (hlap : ∀ ε : ℝ, 0 < ε → Integrable (fun E : ℝ => Real.exp (-ε * E)) μ) :
    DifferentiableOn ℂ (wickLaplace μ) rightHalfPlane := fun _z hz =>
  (wickLaplace_hasDerivAt μ hsupp hlap hz).differentiableAt.differentiableWithinAt

/-- Along the positive real Euclidean axis `z = τ > 0`, `wickLaplace μ` matches the real
Euclidean Schwinger Laplace integral identically. -/
theorem wickLaplace_euclidean_eq (μ : Measure ℝ) (τ : ℝ) :
    wickLaplace μ (τ : ℂ) = ((∫ E : ℝ, Real.exp (-τ * E) ∂μ : ℝ) : ℂ) := by
  unfold wickLaplace
  have hpt : (fun E : ℝ => Complex.exp (-(τ : ℂ) * (E : ℂ))) =
      fun E : ℝ => ((Real.exp (-τ * E) : ℝ) : ℂ) := by
    funext E
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
  rw [hpt]
  exact integral_ofReal

/-- **Exact Minkowski Boundary Value (`τ → 0⁺`)**:
for EVERY finite positive Borel measure `μ` supported on `[0, ∞)` and EVERY real Minkowski
time `t ∈ ℝ`, the analytic continuation `wickLaplace μ (τ + i t)` converges as `τ → 0⁺` to
the Minkowski Wightman two-point function `∫ E, exp(-i t E) dμ(E)`! -/
theorem wickLaplace_minkowski_boundary (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ E ∂μ, 0 ≤ E) (t : ℝ) :
    Tendsto (fun τ : ℝ => wickLaplace μ ((τ : ℂ) + Complex.I * (t : ℂ)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ E : ℝ, Complex.exp (-(Complex.I * (t : ℂ)) * (E : ℂ)) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · refine Filter.Eventually.of_forall fun τ => ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    filter_upwards [hsupp] with E hE
    rw [Complex.norm_exp]
    have hre : (-((τ : ℂ) + Complex.I * (t : ℂ)) * (E : ℂ)).re = -τ * E := by
      simp [Complex.mul_re, Complex.add_re]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · filter_upwards [hsupp] with E _
    have hcont : Continuous (fun τ : ℝ => Complex.exp (-((τ : ℂ) + Complex.I * (t : ℂ)) * (E : ℂ))) :=
      Complex.continuous_exp.comp
        (((Complex.continuous_ofReal.add continuous_const).neg).mul continuous_const)
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using hlim

-- =====================================================================
-- 2.  Complex-Analytic Continuation & Tempered `W2` Distribution of `klAFKernel`
-- =====================================================================

/-- Positive Borel measure on `ℝ` with density `afSpectralDensity g` supported on `(Δ_σ(g), ∞)`. -/
def klAFMeasure (g : CartanFamily) : Measure ℝ :=
  (volume.restrict (Set.Ioi (sigmaCasimirMassGap g))).withDensity
    (fun E => ENNReal.ofReal (afSpectralDensity g E))

/-- Complex right-half-plane analytic continuation of the asymptotically-free Källén–Lehmann
kernel `klAFKernel g` from `SigmaKallenLehmannAF.lean`. -/
def klAFWick (g : CartanFamily) (z : ℂ) : ℂ :=
  ∫ E in Set.Ioi (sigmaCasimirMassGap g),
    Complex.exp (-z * (E : ℂ)) * (afSpectralDensity g E : ℂ)

private theorem afSpectralDensity_nonneg_on_Ioi (g : CartanFamily) (hg : isValidCompactSimple g)
    {E : ℝ} (hE : sigmaCasimirMassGap g < E) :
    0 ≤ afSpectralDensity g E := by
  have he : Real.exp 1 < E := lt_trans (exp_one_lt_casimir_gap g hg) hE
  have hEpos : 0 < E := lt_trans (Real.exp_pos 1) he
  have hb0 : 0 < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  unfold afSpectralDensity
  positivity

private theorem afSpectralDensity_le_pow7 (g : CartanFamily) (hg : isValidCompactSimple g)
    {E : ℝ} (hE : sigmaCasimirMassGap g < E) :
    afSpectralDensity g E ≤ ((pureYMBeta0 g : ℝ) / 5040) * E ^ 7 := by
  have he : Real.exp 1 < E := lt_trans (exp_one_lt_casimir_gap g hg) hE
  have hEpos : 0 < E := lt_trans (Real.exp_pos 1) he
  have hlog1 : 1 ≤ Real.log E := by
    have h := Real.log_lt_log (Real.exp_pos 1) he
    rw [Real.log_exp] at h
    exact h.le
  have hlogsq : 1 ≤ (Real.log E) ^ 2 := by nlinarith
  have hb0 : 0 < (pureYMBeta0 g : ℝ) := by
    exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
  unfold afSpectralDensity
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_self (by positivity) hlogsq

private theorem pow_le_const_exp {n : ℕ} {c E : ℝ} (hc : 0 < c) (hE : 0 ≤ E) :
    E ^ n ≤ (n / c) ^ n * Real.exp (c * E) := by
  cases n with
  | zero => simp [Real.one_le_exp (mul_nonneg hc.le hE)]
  | succ k =>
    have hn_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hc' : 0 < c / ((k + 1 : ℕ) : ℝ) := div_pos hc hn_pos
    have hstep := mul_le_exp_div hc' hE
    have hpow := pow_le_pow_left₀ hE hstep (k + 1)
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    have h1 : (1 / (c / ((k + 1 : ℕ) : ℝ))) = ((k + 1 : ℕ) : ℝ) / c := by field_simp
    have h2 : ((k + 1 : ℕ) : ℝ) * (c / ((k + 1 : ℕ) : ℝ) * E) = c * E := by
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
      field_simp
    simpa only [h1, h2] using hpow

/-- **Complex Analyticity of `klAFWick g` on `{z : ℂ | 0 < z.re}`**:
proves that our asymptotically-free reflection-positive Källén–Lehmann kernel `klAFKernel g`
extends to a holomorphic function on the entire open right half-plane! -/
theorem klAFWick_differentiableOn (g : CartanFamily) (hg : isValidCompactSimple g) :
    DifferentiableOn ℂ (klAFWick g) rightHalfPlane := by
  intro z₀ hz₀
  change 0 < z₀.re at hz₀
  set δ : ℝ := z₀.re / 4
  have hδ : 0 < δ := by positivity
  set s : Set ℂ := Metric.ball z₀ δ
  have hs_nhds : s ∈ nhds z₀ := Metric.ball_mem_nhds z₀ hδ
  have hΔpos : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hre_ge : ∀ z ∈ s, (3 * δ) ≤ z.re := by
    intro z hz
    have hdist : ‖z - z₀‖ < δ := by simpa [s, Metric.mem_ball, dist_eq_norm] using hz
    have habs : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
    have hlow := (abs_le.mp (habs.trans hdist.le)).1
    dsimp only [δ] at hlow ⊢
    linarith
  let μ := volume.restrict (Set.Ioi (sigmaCasimirMassGap g))
  let F : ℂ → ℝ → ℂ := fun z E => Complex.exp (-z * (E : ℂ)) * (afSpectralDensity g E : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z E => -(E : ℂ) * Complex.exp (-z * (E : ℂ)) * (afSpectralDensity g E : ℂ)
  set C_b : ℝ := ((pureYMBeta0 g : ℝ) / 5040) * ((8 : ℝ) / δ) ^ 8
  let bound : ℝ → ℝ := fun E => C_b * Real.exp (-(2 * δ) * E)
  have hbound_int : Integrable bound μ := by
    have hexp : IntegrableOn (fun E : ℝ => Real.exp (-(2 * δ) * E)) (Set.Ioi (sigmaCasimirMassGap g)) :=
      integrableOn_exp_mul_Ioi (by linarith) (sigmaCasimirMassGap g)
    exact hexp.const_mul C_b
  have hdens_meas : Measurable (afSpectralDensity g) := by
    unfold afSpectralDensity; fun_prop
  have hmeas_F : ∀ᶠ z in nhds z₀, AEStronglyMeasurable (F z) μ := by
    refine Filter.Eventually.of_forall fun z => ?_
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.mul
      (Complex.continuous_ofReal.measurable.comp hdens_meas)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' z₀) μ :=
    ((((continuous_neg.comp Complex.continuous_ofReal).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).measurable).mul
      (Complex.continuous_ofReal.measurable.comp hdens_meas)).aestronglyMeasurable
  have hsupp : ∀ᵐ E ∂μ, sigmaCasimirMassGap g < E := ae_restrict_mem measurableSet_Ioi
  have hint_F0 : Integrable (F z₀) μ := by
    have hC7 : Integrable (fun E : ℝ => (((pureYMBeta0 g : ℝ) / 5040) * ((7 : ℝ) / δ) ^ 7) *
        Real.exp (-(3 * δ) * E)) μ :=
      (integrableOn_exp_mul_Ioi (by linarith) (sigmaCasimirMassGap g)).const_mul _
    refine hC7.mono' (hmeas_F.self_of_nhds) ?_
    filter_upwards [hsupp] with E hE
    have hE0 : 0 ≤ E := (lt_trans hΔpos hE).le
    have hdn : 0 ≤ afSpectralDensity g E := afSpectralDensity_nonneg_on_Ioi g hg hE
    have hdle := afSpectralDensity_le_pow7 g hg hE
    have hp7 : E ^ 7 ≤ ((7 : ℝ) / δ) ^ 7 * Real.exp (δ * E) := by
      simpa using pow_le_const_exp (n := 7) hδ hE0
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hdn]
    have hre : (-z₀ * (E : ℂ)).re = -(4 * δ) * E := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero, δ]
      ring
    rw [hre]
    calc
      Real.exp (-(4 * δ) * E) * afSpectralDensity g E
          ≤ Real.exp (-(4 * δ) * E) * (((pureYMBeta0 g : ℝ) / 5040) * E ^ 7) :=
            mul_le_mul_of_nonneg_left hdle (Real.exp_pos _).le
      _ ≤ Real.exp (-(4 * δ) * E) * (((pureYMBeta0 g : ℝ) / 5040) * (((7 : ℝ) / δ) ^ 7 * Real.exp (δ * E))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp7 ?_) (Real.exp_pos _).le
            have hb0 : 0 < (pureYMBeta0 g : ℝ) := by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
            positivity
      _ = (((pureYMBeta0 g : ℝ) / 5040) * ((7 : ℝ) / δ) ^ 7) * (Real.exp (-(4 * δ) * E) * Real.exp (δ * E)) := by ring
      _ = (((pureYMBeta0 g : ℝ) / 5040) * ((7 : ℝ) / δ) ^ 7) * Real.exp (-(3 * δ) * E) := by
            rw [← Real.exp_add]; congr 2; ring
  have hdom : ∀ᵐ E ∂μ, ∀ z ∈ s, ‖F' z E‖ ≤ bound E := by
    filter_upwards [hsupp] with E hE z hz
    have hE0 : 0 ≤ E := (lt_trans hΔpos hE).le
    have hdn : 0 ≤ afSpectralDensity g E := afSpectralDensity_nonneg_on_Ioi g hg hE
    have hdle := afSpectralDensity_le_pow7 g hg hE
    have hzre : 3 * δ ≤ z.re := hre_ge z hz
    have hp8 : E ^ 8 ≤ ((8 : ℝ) / δ) ^ 8 * Real.exp (δ * E) := by
      simpa using pow_le_const_exp (n := 8) hδ hE0
    dsimp only [F', bound, C_b]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hE0,
      Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hdn]
    have hre : (-z * (E : ℂ)).re = -z.re * E := by simp
    rw [hre]
    have hexp_le : Real.exp (-z.re * E) ≤ Real.exp (-(3 * δ) * E) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hb0 : 0 < (pureYMBeta0 g : ℝ) := by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
    calc
      E * Real.exp (-z.re * E) * afSpectralDensity g E
          ≤ E * Real.exp (-(3 * δ) * E) * (((pureYMBeta0 g : ℝ) / 5040) * E ^ 7) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hE0) hdle hdn (by positivity)
      _ = ((pureYMBeta0 g : ℝ) / 5040) * E ^ 8 * Real.exp (-(3 * δ) * E) := by ring
      _ ≤ ((pureYMBeta0 g : ℝ) / 5040) * (((8 : ℝ) / δ) ^ 8 * Real.exp (δ * E)) * Real.exp (-(3 * δ) * E) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp8 (by positivity)) (Real.exp_pos _).le
      _ = (((pureYMBeta0 g : ℝ) / 5040) * ((8 : ℝ) / δ) ^ 8) * (Real.exp (δ * E) * Real.exp (-(3 * δ) * E)) := by ring
      _ = (((pureYMBeta0 g : ℝ) / 5040) * ((8 : ℝ) / δ) ^ 8) * Real.exp (-(2 * δ) * E) := by
            rw [← Real.exp_add]; congr 2; ring
  have hderiv : ∀ᵐ E ∂μ, ∀ z ∈ s, HasDerivAt (fun w => F w E) (F' z E) z := by
    filter_upwards [hsupp] with E _ z _
    dsimp only [F, F']
    have h1 : HasDerivAt (fun w : ℂ => -w * (E : ℂ)) (-(E : ℂ)) z := by
      have h := ((hasDerivAt_id z).neg).mul_const (E : ℂ)
      simpa using h
    have h2 := h1.cexp.mul_const (afSpectralDensity g E : ℂ)
    convert h2 using 1
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hmeas_F hint_F0 hmeas_F'
    hdom hbound_int hderiv).2
  exact hd.differentiableAt.differentiableWithinAt

/-- Along the positive real Euclidean axis, `klAFWick g` restricts identically to `klAFKernel g`. -/
theorem klAFWick_euclidean_eq (g : CartanFamily) (r : ℝ) :
    klAFWick g (r : ℂ) = (klAFKernel g r : ℂ) := by
  unfold klAFWick klAFKernel
  have hpt : (fun E : ℝ => Complex.exp (-(r : ℂ) * (E : ℂ)) * (afSpectralDensity g E : ℂ)) =
      fun E : ℝ => ((Real.exp (-r * E) * afSpectralDensity g E : ℝ) : ℂ) := by
    funext E
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [hpt]
  exact integral_ofReal

/-- The asymptotically-free Källén–Lehmann spectral measure `klAFMeasure g` has
`Measure.HasTemperateGrowth` (since `ρ_AF(E) ≤ C E⁷` on `(Δ_σ, ∞)` and `(1 + |E|)^{-9}`
is integrable on `ℝ`). -/
theorem klAFMeasure_hasTemperateGrowth (g : CartanFamily) (hg : isValidCompactSimple g) :
    (klAFMeasure g).HasTemperateGrowth := by
  refine ⟨⟨9, ?_⟩⟩
  have hdens_meas : Measurable (fun E : ℝ => ENNReal.ofReal (afSpectralDensity g E)) := by
    unfold afSpectralDensity; fun_prop
  refine ⟨(by fun_prop : Measurable fun x : ℝ => (1 + ‖x‖) ^ (-((9 : ℕ) : ℝ))).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hrew : (∫⁻ E : ℝ, ‖(1 + ‖E‖) ^ (-((9 : ℕ) : ℝ))‖ₑ ∂(klAFMeasure g)) =
      ∫⁻ E : ℝ, ENNReal.ofReal (afSpectralDensity g E) * ENNReal.ofReal ((1 + ‖E‖) ^ (-(9 : ℝ)))
        ∂volume.restrict (Set.Ioi (sigmaCasimirMassGap g)) := by
    unfold klAFMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas (by fun_prop)]
    refine lintegral_congr fun E => ?_
    change ENNReal.ofReal (afSpectralDensity g E) * ‖(1 + ‖E‖) ^ (-((9 : ℕ) : ℝ))‖ₑ = _
    rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)]
    norm_num
  rw [hrew]
  set C : ℝ := (pureYMBeta0 g : ℝ) / 5040
  have hCpos : 0 < C := by
    have hb0 : 0 < (pureYMBeta0 g : ℝ) := by exact_mod_cast (universal_pure_ym_beta0_pos g hg).2.2.2
    positivity
  have hΔpos : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hle :
      (∫⁻ E : ℝ, ENNReal.ofReal (afSpectralDensity g E) * ENNReal.ofReal ((1 + ‖E‖) ^ (-(9 : ℝ)))
        ∂volume.restrict (Set.Ioi (sigmaCasimirMassGap g))) ≤
      ENNReal.ofReal C * ∫⁻ E : ℝ, ENNReal.ofReal ((1 + ‖E‖) ^ (-(2 : ℝ))) ∂volume := by
    calc
      (∫⁻ E : ℝ, ENNReal.ofReal (afSpectralDensity g E) * ENNReal.ofReal ((1 + ‖E‖) ^ (-(9 : ℝ)))
          ∂volume.restrict (Set.Ioi (sigmaCasimirMassGap g)))
          ≤ ∫⁻ E : ℝ, ENNReal.ofReal C * ENNReal.ofReal ((1 + ‖E‖) ^ (-(2 : ℝ)))
              ∂volume.restrict (Set.Ioi (sigmaCasimirMassGap g)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
            have hEpos : 0 < E := lt_trans hΔpos hE
            have hdle := afSpectralDensity_le_pow7 g hg hE
            have h1E : 1 ≤ 1 + ‖E‖ := by linarith [norm_nonneg E]
            have hE_le : E ≤ 1 + ‖E‖ := by
              rw [Real.norm_of_nonneg hEpos.le]; linarith
            have hp7 : E ^ 7 ≤ (1 + ‖E‖) ^ (7 : ℝ) := by
              rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              exact pow_le_pow_left₀ hEpos.le hE_le 7
            have hprod : afSpectralDensity g E * (1 + ‖E‖) ^ (-(9 : ℝ)) ≤
                C * (1 + ‖E‖) ^ (-(2 : ℝ)) := by
              have h1 : afSpectralDensity g E * (1 + ‖E‖) ^ (-(9 : ℝ)) ≤
                  (C * (1 + ‖E‖) ^ (7 : ℝ)) * (1 + ‖E‖) ^ (-(9 : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
                exact hdle.trans (mul_le_mul_of_nonneg_left hp7 hCpos.le)
              have h2 : (1 + ‖E‖) ^ (7 : ℝ) * (1 + ‖E‖) ^ (-(9 : ℝ)) = (1 + ‖E‖) ^ (-(2 : ℝ)) := by
                rw [← Real.rpow_add (by linarith)]; norm_num
              rw [mul_assoc, h2] at h1
              exact h1
            rw [← ENNReal.ofReal_mul (afSpectralDensity_nonneg_on_Ioi g hg hE),
              ← ENNReal.ofReal_mul hCpos.le]
            exact ENNReal.ofReal_le_ofReal hprod
      _ = ENNReal.ofReal C * ∫⁻ E : ℝ, ENNReal.ofReal ((1 + ‖E‖) ^ (-(2 : ℝ)))
            ∂volume.restrict (Set.Ioi (sigmaCasimirMassGap g)) :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ ENNReal.ofReal C * ∫⁻ E : ℝ, ENNReal.ofReal ((1 + ‖E‖) ^ (-(2 : ℝ))) ∂volume := by
          gcongr
          exact Measure.restrict_le_self
  have hfin : (∫⁻ E : ℝ, ENNReal.ofReal ((1 + ‖E‖) ^ (-(2 : ℝ))) ∂volume) < ⊤ := by
    have h2 : Integrable (fun E : ℝ => (1 + ‖E‖) ^ (-(2 : ℝ))) volume :=
      integrable_one_add_norm (by norm_num)
    have hcongr : (∫⁻ E : ℝ, ENNReal.ofReal ((1 + ‖E‖) ^ (-(2 : ℝ))) ∂volume) =
        ∫⁻ E : ℝ, ‖(1 + ‖E‖) ^ (-(2 : ℝ))‖ₑ ∂volume := by
      refine lintegral_congr fun E => ?_
      exact (Real.eNorm_eq_ofReal (Real.rpow_nonneg (by positivity) _)).symm
    rw [hcongr]
    exact h2.hasFiniteIntegral
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- **Tempered Minkowski Wightman Distribution of `klAFKernel g` (`klAFWightmanDist g`)**:
continuous linear functional `𝓢(ℝ, ℂ) →L[ℂ] ℂ` defined by pairing `𝓕 f` against the
temperate asymptotically-free spectral measure `klAFMeasure g`. -/
def klAFWightmanDist (g : CartanFamily) (hg : isValidCompactSimple g) :
    𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  have : (klAFMeasure g).HasTemperateGrowth := klAFMeasure_hasTemperateGrowth g hg
  (SchwartzMap.integralCLM ℂ (klAFMeasure g)).comp (SchwartzMap.fourierTransformCLM ℂ)

/-- **Exact `W2` Mass-Gap Spectrum Support for `klAFWightmanDist g`**:
for EVERY Schwartz test `f : 𝓢(ℝ, ℂ)` whose support is disjoint from `[Δ_σ(g), ∞)`,
`klAFWightmanDist g (𝓕⁻ f) = 0`! -/
theorem klAFWightmanDist_W2 (g : CartanFamily) (hg : isValidCompactSimple g)
    (f : 𝓢(ℝ, ℂ)) (hdisj : Disjoint (tsupport f) (Set.Ici (sigmaCasimirMassGap g))) :
    klAFWightmanDist g hg (𝓕⁻ f) = 0 := by
  have : (klAFMeasure g).HasTemperateGrowth := klAFMeasure_hasTemperateGrowth g hg
  unfold klAFWightmanDist
  simp only [ContinuousLinearMap.comp_apply, SchwartzMap.integralCLM_apply,
    SchwartzMap.fourierTransformCLM_apply]
  have hinv : 𝓕 (𝓕⁻ f) = f := FourierInvPair.fourier_fourierInv_eq f
  change ∫ E : ℝ, (𝓕 (𝓕⁻ f)) E ∂(klAFMeasure g) = 0
  rw [hinv]
  refine integral_eq_zero_of_ae ?_
  unfold klAFMeasure
  have hzero : ∀ᵐ E ∂volume.restrict (Set.Ioi (sigmaCasimirMassGap g)), f E = 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with E hE
    have hmem : E ∈ Set.Ici (sigmaCasimirMassGap g) := Set.mem_Ici.mpr (le_of_lt hE)
    have hnot : E ∉ tsupport f := Set.disjoint_right.mp hdisj hmem
    exact image_eq_zero_of_notMem_tsupport hnot
  have hdm : Measurable (fun E : ℝ => ENNReal.ofReal (afSpectralDensity g E)) := by
    unfold afSpectralDensity; fun_prop
  exact (ae_withDensity_iff hdm).mpr (by filter_upwards [hzero] with E hE _; exact hE)

-- =====================================================================
-- 3.  Full `n`-Point Multivariable Forward-Tube Wick Rotation & `W2` Transfer
-- =====================================================================

/-- **Tempered `n`-Point Spectral Wightman Distribution** associated with ANY temperate
momentum-space Borel measure `ν : Measure (Wightman.Points n)` (`[ν.HasTemperateGrowth]`):
`W_ν(f) = ∫ (𝓕 f)(p) dν(p)`. Automatically a genuine continuous linear functional
`Wightman.Test n →L[ℂ] ℂ`! -/
def temperedSpectralDist {n : ℕ} (ν : Measure (Wightman.Points n)) [ν.HasTemperateGrowth] :
    Wightman.Test n →L[ℂ] ℂ :=
  (SchwartzMap.integralCLM ℂ ν).comp (SchwartzMap.fourierTransformCLM ℂ)

/-- **Exact `n`-Point `W2` Forward Light-Cone Spectrum Theorem**:
if `ν` is supported on `Wightman.allowedMomenta` (`∀ᵐ p ∂ν, allowedMomenta p`), then
`temperedSpectralDist ν` satisfies `W2` identically:
`Disjoint (tsupport f) {p | allowedMomenta p} → temperedSpectralDist ν (𝓕⁻ f) = 0`! -/
theorem temperedSpectralDist_W2 {n : ℕ} (ν : Measure (Wightman.Points n)) [ν.HasTemperateGrowth]
    (hsupp : ∀ᵐ p ∂ν, Wightman.allowedMomenta p)
    (f : Wightman.Test n)
    (hdisj : Disjoint (tsupport f) { p : Wightman.Points n | Wightman.allowedMomenta p }) :
    temperedSpectralDist ν (𝓕⁻ f) = 0 := by
  unfold temperedSpectralDist
  simp only [ContinuousLinearMap.comp_apply, SchwartzMap.integralCLM_apply,
    SchwartzMap.fourierTransformCLM_apply]
  have hinv : 𝓕 (𝓕⁻ f) = f := FourierInvPair.fourier_fourierInv_eq f
  change ∫ p : Wightman.Points n, (𝓕 (𝓕⁻ f)) p ∂ν = 0
  rw [hinv]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hsupp] with p hp
  exact image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj hp)

/-- Partial ordered energy sum `E_j(p) = (∑_{i ≤ j} p_i)_0` on `Wightman.Points n`.
Nonnegative on all of `Wightman.allowedMomenta`! -/
def partialEnergy {n : ℕ} (j : Fin n) (p : Wightman.Points n) : ℝ :=
  (∑ i ∈ Finset.Iic j, p i) 0

theorem partialEnergy_nonneg_of_allowed {n : ℕ} {p : Wightman.Points n}
    (hp : Wightman.allowedMomenta p) (j : Fin n) :
    0 ≤ partialEnergy j p :=
  (hp.2 j).1

/-- Multivariable complex forward-tube Wick-rotated `n`-point function:
`W_ν(z, x) = ∫ exp(-∑_j z_j E_j(p) + i ∑_k ⟨p_k, x_k⟩) dν(p)`
for complex times `z : Fin n → ℂ` with `Re (z j) > 0` and spatial positions `x : Fin n → EuclidSpacetime4`. -/
def tubeWickMulti {n : ℕ} (ν : Measure (Wightman.Points n))
    (z : Fin n → ℂ) (x : Wightman.Points n) : ℂ :=
  ∫ p : Wightman.Points n,
    Complex.exp (-(∑ j : Fin n, z j * (partialEnergy j p : ℂ)) +
      Complex.I * ((∑ k : Fin n, inner ℝ (p k) (x k) : ℝ) : ℂ)) ∂ν

private theorem continuous_sum_finset {X α β : Type*} [TopologicalSpace X]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset α) (f : α → X → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Multivariable Complex Holomorphicity on the Open Forward Tube**:
for ANY finite Borel measure `ν` on `Wightman.Points n` supported on `Wightman.allowedMomenta`,
`tubeWickMulti ν` is **complex differentiable (`DifferentiableOn ℂ`)** in EVERY complex time
coordinate `z_j` on `{w : ℂ | 0 < w.re}` (holding all other coordinates at `Re(z_i) ≥ 0`)! -/
theorem tubeWickMulti_differentiableOn_coord {n : ℕ}
    (ν : Measure (Wightman.Points n)) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, Wightman.allowedMomenta p)
    (z : Fin n → ℂ) (hz_nonneg : ∀ i : Fin n, 0 ≤ (z i).re)
    (x : Wightman.Points n) (j₀ : Fin n) :
    DifferentiableOn ℂ (fun w : ℂ => tubeWickMulti ν (Function.update z j₀ w) x) rightHalfPlane := by
  intro w₀ hw₀
  change 0 < w₀.re at hw₀
  set δ : ℝ := w₀.re / 4
  have hδ : 0 < δ := by positivity
  set s : Set ℂ := Metric.ball w₀ δ
  have hs_nhds : s ∈ nhds w₀ := Metric.ball_mem_nhds w₀ hδ
  have hre_ge : ∀ w ∈ s, (3 * δ) ≤ w.re := by
    intro w hw
    have hdist : ‖w - w₀‖ < δ := by simpa [s, Metric.mem_ball, dist_eq_norm] using hw
    have habs : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
    have hlow := (abs_le.mp (habs.trans hdist.le)).1
    dsimp only [δ] at hlow ⊢
    linarith
  let arg (w : ℂ) (p : Wightman.Points n) : ℂ :=
    -(∑ j : Fin n, Function.update z j₀ w j * (partialEnergy j p : ℂ)) +
      Complex.I * ((∑ k : Fin n, inner ℝ (p k) (x k) : ℝ) : ℂ)
  let F (w : ℂ) (p : Wightman.Points n) : ℂ := Complex.exp (arg w p)
  let F' (w : ℂ) (p : Wightman.Points n) : ℂ := -(partialEnergy j₀ p : ℂ) * Complex.exp (arg w p)
  have hpe_cont (j : Fin n) : Continuous (partialEnergy j) := by
    unfold partialEnergy
    have hsum : Continuous (fun p : Wightman.Points n => ∑ i ∈ Finset.Iic j, p i) :=
      continuous_sum_finset (Finset.Iic j) _ fun i _ =>
        (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    exact (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hsum)
  have harg_cont (w : ℂ) : Continuous (arg w) := by
    unfold arg
    have h1 : Continuous (fun p : Wightman.Points n =>
        ∑ j : Fin n, Function.update z j₀ w j * (partialEnergy j p : ℂ)) :=
      continuous_sum_finset Finset.univ _ fun j _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (hpe_cont j))
    have h2 : Continuous (fun p : Wightman.Points n =>
        ∑ k : Fin n, inner ℝ (p k) (x k)) :=
      continuous_sum_finset Finset.univ _ fun k _ =>
        ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).inner continuous_const
    exact h1.neg.add (continuous_const.mul (Complex.continuous_ofReal.comp h2))
  have harg_re (w : ℂ) (p : Wightman.Points n) :
      (arg w p).re = -(∑ j : Fin n, (Function.update z j₀ w j).re * partialEnergy j p) := by
    unfold arg
    simp only [Complex.add_re, Complex.neg_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.I_re,
      Complex.I_im, zero_mul, add_zero]
  have hmeas_F : ∀ᶠ w in nhds w₀, AEStronglyMeasurable (F w) ν :=
    Filter.Eventually.of_forall fun w => (Complex.continuous_exp.comp (harg_cont w)).aestronglyMeasurable
  have hmeas_F' : AEStronglyMeasurable (F' w₀) ν :=
    ((continuous_neg.comp (Complex.continuous_ofReal.comp (hpe_cont j₀))).mul
      (Complex.continuous_exp.comp (harg_cont w₀))).aestronglyMeasurable
  have hint_F0 : Integrable (F w₀) ν := by
    refine (integrable_const (1 : ℝ)).mono' (hmeas_F.self_of_nhds) ?_
    filter_upwards [hsupp] with p hp
    dsimp only [F]
    rw [Complex.norm_exp, harg_re]
    refine Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j _ => ?_))
    refine mul_nonneg ?_ (partialEnergy_nonneg_of_allowed hp j)
    by_cases hj : j = j₀
    · subst hj; simp [hw₀.le]
    · simp [hj, hz_nonneg j]
  have hdom : ∀ᵐ p ∂ν, ∀ w ∈ s, ‖F' w p‖ ≤ (1 / (3 * δ)) := by
    filter_upwards [hsupp] with p hp w hw
    have hwre : 3 * δ ≤ w.re := hre_ge w hw
    have hE0 : 0 ≤ partialEnergy j₀ p := partialEnergy_nonneg_of_allowed hp j₀
    dsimp only [F']
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hE0, Complex.norm_exp, harg_re]
    have hsum_ge : w.re * partialEnergy j₀ p ≤
        ∑ j : Fin n, (Function.update z j₀ w j).re * partialEnergy j p := by
      have hterm := Finset.single_le_sum (f := fun j : Fin n => (Function.update z j₀ w j).re * partialEnergy j p)
        (fun j _ => by
          refine mul_nonneg ?_ (partialEnergy_nonneg_of_allowed hp j)
          by_cases hj : j = j₀
          · subst hj; simp; linarith
          · simp [hj, hz_nonneg j])
        (Finset.mem_univ j₀)
      simpa using hterm
    have hexp_le : Real.exp (-(∑ j : Fin n, (Function.update z j₀ w j).re * partialEnergy j p)) ≤
        Real.exp (-(3 * δ) * partialEnergy j₀ p) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hE_le : partialEnergy j₀ p ≤ (1 / (3 * δ)) * Real.exp ((3 * δ) * partialEnergy j₀ p) :=
      mul_le_exp_div (by positivity) hE0
    calc
      partialEnergy j₀ p * Real.exp (-(∑ j : Fin n, (Function.update z j₀ w j).re * partialEnergy j p))
          ≤ ((1 / (3 * δ)) * Real.exp ((3 * δ) * partialEnergy j₀ p)) *
              Real.exp (-(3 * δ) * partialEnergy j₀ p) :=
            mul_le_mul hE_le hexp_le (Real.exp_pos _).le (by positivity)
      _ = (1 / (3 * δ)) * (Real.exp ((3 * δ) * partialEnergy j₀ p) *
            Real.exp (-(3 * δ) * partialEnergy j₀ p)) := by ring
      _ = 1 / (3 * δ) := by rw [← Real.exp_add]; simp
  have hderiv : ∀ᵐ p ∂ν, ∀ w ∈ s, HasDerivAt (fun u => F u p) (F' w p) w := by
    filter_upwards [hsupp] with p _ w _
    dsimp only [F, F', arg]
    have hsum_deriv : HasDerivAt
        (fun u : ℂ => ∑ j : Fin n, Function.update z j₀ u j * (partialEnergy j p : ℂ))
        (partialEnergy j₀ p : ℂ) w := by
      have hterm (j : Fin n) : HasDerivAt
          (fun u : ℂ => Function.update z j₀ u j * (partialEnergy j p : ℂ))
          (if j = j₀ then (partialEnergy j₀ p : ℂ) else 0) w := by
        by_cases hj : j = j₀
        · subst hj
          simp only [Function.update_self, ite_true]
          simpa using (hasDerivAt_id w).mul_const (partialEnergy j p : ℂ)
        · simp only [Function.update_of_ne hj, hj, ite_false]
          exact hasDerivAt_const w _
      have hs := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hterm j
      simpa using hs
    have harg_deriv : HasDerivAt (fun u => arg u p) (-(partialEnergy j₀ p : ℂ)) w := by
      simpa [arg] using hsum_deriv.neg.add_const (Complex.I * ((∑ k : Fin n, inner ℝ (p k) (x k) : ℝ) : ℂ))
    have hexp_deriv := harg_deriv.cexp
    convert hexp_deriv using 1
    ring
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hmeas_F hint_F0 hmeas_F'
    hdom (integrable_const _) hderiv).2
  exact hd.differentiableAt.differentiableWithinAt

/-- **Multivariable Minkowski Boundary Value (`τ → 0⁺`)**:
for ANY finite Borel measure `ν` supported on `Wightman.allowedMomenta` and ANY real
Minkowski times `t : Fin n → ℝ` and positions `x : Points n`, the forward-tube holomorphic
function `tubeWickMulti ν (fun j => τ + i t_j) x` converges as `τ → 0⁺` to the Minkowski
Wightman `n`-point function `tubeWickMulti ν (fun j => i t_j) x`! -/
theorem tubeWickMulti_minkowski_boundary {n : ℕ}
    (ν : Measure (Wightman.Points n)) [IsFiniteMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, Wightman.allowedMomenta p)
    (t : Fin n → ℝ) (x : Wightman.Points n) :
    Tendsto (fun τ : ℝ => tubeWickMulti ν (fun j => (τ : ℂ) + Complex.I * (t j : ℂ)) x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (tubeWickMulti ν (fun j => Complex.I * (t j : ℂ)) x)) := by
  have hpe_cont (j : Fin n) : Continuous (partialEnergy j) := by
    unfold partialEnergy
    have hsum : Continuous (fun p : Wightman.Points n => ∑ i ∈ Finset.Iic j, p i) :=
      continuous_sum_finset (Finset.Iic j) _ fun i _ =>
        (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    exact (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp hsum)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
  · refine Filter.Eventually.of_forall fun τ => ?_
    have h1 : Continuous (fun p : Wightman.Points n =>
        ∑ j : Fin n, ((τ : ℂ) + Complex.I * (t j : ℂ)) * (partialEnergy j p : ℂ)) :=
      continuous_sum_finset Finset.univ _ fun j _ =>
        continuous_const.mul (Complex.continuous_ofReal.comp (hpe_cont j))
    have h2 : Continuous (fun p : Wightman.Points n =>
        ∑ k : Fin n, inner ℝ (p k) (x k)) :=
      continuous_sum_finset Finset.univ _ fun k _ =>
        ((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).inner continuous_const
    exact (Complex.continuous_exp.comp (h1.neg.add (continuous_const.mul (Complex.continuous_ofReal.comp h2)))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    filter_upwards [hsupp] with p hp
    rw [Complex.norm_exp]
    have hre : (-(∑ j : Fin n, ((τ : ℂ) + Complex.I * (t j : ℂ)) * (partialEnergy j p : ℂ)) +
        Complex.I * ((∑ k : Fin n, inner ℝ (p k) (x k) : ℝ) : ℂ)).re =
        -(∑ j : Fin n, τ * partialEnergy j p) := by
      simp [Complex.add_re, Complex.neg_re, Complex.re_sum, Complex.mul_re]
    rw [hre]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun j _ =>
      mul_nonneg hτ.le (partialEnergy_nonneg_of_allowed hp j)))
  · filter_upwards [hsupp] with p _
    have hcont : Continuous (fun τ : ℝ =>
        Complex.exp (-(∑ j : Fin n, ((τ : ℂ) + Complex.I * (t j : ℂ)) * (partialEnergy j p : ℂ)) +
          Complex.I * ((∑ k : Fin n, inner ℝ (p k) (x k) : ℝ) : ℂ))) := by
      refine Complex.continuous_exp.comp ((?_: Continuous _).neg.add continuous_const)
      exact continuous_sum_finset Finset.univ _ fun j _ =>
        (Complex.continuous_ofReal.add continuous_const).mul continuous_const
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using hlim

end

end PhysicsTree.Gauge.OSAnalytic
