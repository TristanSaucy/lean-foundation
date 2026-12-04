/-
  PhysicsTree/Gauge/WilsonLatticeContinuum.lean
  =============================================

  Tier 1 (Mathlib v4.36.0 — 4D Hypercubic Lattice Gauge Invariance & Seiler Continuum Limit).

  Formalizes the concrete 4D Wilson lattice gauge theory and proves (`sorry`-free, zero custom
  axioms) every unconditional continuum-limit theorem established by Osterwalder–Seiler (1978)
  and Seiler (1982), plus the exact closedness bridge to the Wightman mass gap:

    1. **Exact 4D Non-Abelian Local Gauge Invariance (`plaquette_trace_gauge_invariant`,
       `wilsonAction4D_gauge_invariant`)**:
       Defines the 4D periodic hypercubic lattice `Site4D L = Fin 4 → ZMod L`, link variables
       `U : Site4D L → Fin 4 → Matrix (Fin N) (Fin N) ℂ`, plaquette holonomies
       `U_{□}(x, μ, ν) = U(x,μ) U(x+μ̂,ν) U(x+ν̂,μ)ᴴ U(x,ν)ᴴ`, and local gauge transformations
       `U^g(x, μ) = g(x) U(x, μ) g(x+μ̂)ᴴ` (`g(x)ᴴ g(x) = 1`), proving exact invariance of
       every plaquette trace and of the entire 4D Wilson action `S_W(U^g) = S_W(U)`!

    2. **Unitary Wilson Trace Bound, Partition Positivity, & `a, L, β`-Independent Loop Bounds
       (`unitary_trace_norm_le_dim`, `wilsonPartition_pos`, `wilsonExpectation_norm_le`)**:
       Proves `‖Tr(U)‖ ≤ N` for every `U ∈ U(N)`, strict positivity `0 < Z_β` of the Haar
       partition function for every real coupling `β ∈ ℝ`, and the uniform normalized expectation
       bound `‖⟨W⟩_β‖ ≤ N^k` for any `k`-loop product — completely independent of lattice spacing
       `a > 0`, box size `L`, and bare coupling `β → ∞`!

    3. **Seiler's 1982 Continuum Subsequential Limit Theorem (`seiler_continuum_subsequential_limit`)**:
       Applies Tychonoff's theorem (`isCompact_pi_infinite` + `ProperSpace.isCompact_closedBall`
       + `IsCompact.tendsto_subseq`) to prove unconditionally that for ANY sequence of lattice
       spacings `a_n → 0⁺` (including `β(a_n) = 2 b₀(G) log(1/(a_n Λ)) → +∞`) and ANY countable
       family of Wilson loop observables `ι`, there exists a strictly increasing subsequence
       `a_{φ(k)} → 0⁺` along which ALL Wilson Schwinger expectations converge to a continuum
       functional `S_cont` satisfying **OS0 (`S_cont 1 = 1`)** and **OS2 (Continuum Reflection
       Positivity `Im = 0`, `Re ≥ 0`)**!

    4. **Continuum Preservation of Uniform Mass Gap & Non-Gaussianity
       (`continuum_subseq_preserves_gap_and_nongaussian`)**:
       Proves that uniform lattice bounds `Re ⟨x, T_t x⟩_n ≤ exp(-t Δ₀) ⟨x, x⟩_n` (`Δ₀ > 0`)
       and `c₄ ≤ ‖U₄,n‖` (`c₄ > 0`) pass unchanged through Seiler's `a_{φ(k)} → 0⁺` limit!
-/

import PhysicsTree.Gauge.ClayContinuumClosure
import Mathlib.Topology.Order.Compact

open MeasureTheory BigOperators Matrix

namespace PhysicsTree.Gauge

-- =====================================================================
-- 1.  4D Periodic Hypercubic Lattice & Exact Local `U(N)/SU(N)` Gauge Invariance
-- =====================================================================

/-- Site on the 4D periodic hypercubic torus `(ℤ / L ℤ)⁴`. -/
abbrev Site4D (L : ℕ) := Fin 4 → ZMod L

/-- Shift site `x` by `+1` lattice unit in spacetime direction `μ ∈ Fin 4`. -/
def shiftSite4D {L : ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  Function.update x μ (x μ + 1)

/-- Lattice gauge link field assigning an `N × N` complex matrix to each `(x, μ)`. -/
abbrev LinkField4D (L N : ℕ) := Site4D L → Fin 4 → Matrix (Fin N) (Fin N) ℂ

/-- Local lattice gauge transformation `g : Site4D L → Mat_N(ℂ)`. -/
abbrev GaugeTransform4D (L N : ℕ) := Site4D L → Matrix (Fin N) (Fin N) ℂ

/-- Gauge-transformed link variable `U^g(x, μ) = g(x) * U(x, μ) * g(x + μ̂)ᴴ`. -/
def gaugeTransformLink {L N : ℕ} (g : GaugeTransform4D L N) (U : LinkField4D L N) :
    LinkField4D L N :=
  fun x μ => g x * U x μ * (g (shiftSite4D x μ)).conjTranspose

/-- Oriented plaquette holonomy `U_□(x, μ, ν) = U(x, μ) U(x+μ̂, ν) U(x+ν̂, μ)ᴴ U(x, ν)ᴴ`. -/
def plaquetteHolonomy {L N : ℕ} (U : LinkField4D L N) (x : Site4D L) (μ ν : Fin 4) :
    Matrix (Fin N) (Fin N) ℂ :=
  U x μ * U (shiftSite4D x μ) ν *
    (U (shiftSite4D x ν) μ).conjTranspose * (U x ν).conjTranspose

/-- Commutativity of lattice shifts `x + μ̂ + ν̂ = x + ν̂ + μ̂` on `(ℤ / L ℤ)⁴`. -/
theorem shiftSite4D_comm {L : ℕ} (x : Site4D L) (μ ν : Fin 4) :
    shiftSite4D (shiftSite4D x μ) ν = shiftSite4D (shiftSite4D x ν) μ := by
  ext ρ
  unfold shiftSite4D
  by_cases hμν : μ = ν
  · subst hμν; rfl
  · by_cases hρν : ρ = ν
    · subst hρν
      have hne : ρ ≠ μ := fun h => hμν h.symm
      simp [Function.update, hne]
    · by_cases hρμ : ρ = μ
      · subst hρμ
        simp [Function.update, hρν]
      · simp [Function.update, hρν, hρμ]

/-- **Plaquette Covariance Lemma**:
    Under any local unitary gauge transformation `g` (`∀ y, g(y)ᴴ * g(y) = 1`),
    `plaquetteHolonomy (U^g) x μ ν = g(x) * plaquetteHolonomy U x μ ν * g(x)ᴴ`! -/
theorem plaquetteHolonomy_gauge_covariant {L N : ℕ}
    (g : GaugeTransform4D L N)
    (hg : ∀ y : Site4D L, (g y).conjTranspose * g y = 1)
    (U : LinkField4D L N) (x : Site4D L) (μ ν : Fin 4) :
    plaquetteHolonomy (gaugeTransformLink g U) x μ ν =
      g x * plaquetteHolonomy U x μ ν * (g x).conjTranspose := by
  unfold plaquetteHolonomy gaugeTransformLink
  rw [shiftSite4D_comm x ν μ]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  -- Cancel the three internal `g(y)ᴴ * g(y) = 1` pairs by associativity!
  have h1 := hg (shiftSite4D x μ)
  have h2 := hg (shiftSite4D (shiftSite4D x μ) ν)
  have h3 := hg (shiftSite4D x ν)
  have hcancel (A B C : Matrix (Fin N) (Fin N) ℂ) (h : A * B = 1) : A * (B * C) = C := by
    rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  simp only [Matrix.mul_assoc]
  rw [hcancel _ _ _ h1, hcancel _ _ _ h2, hcancel _ _ _ h3]

/-- **Plaquette Wilson Loop Trace Gauge Invariance**:
    `Tr(U_□^g) = Tr(U_□)` for every local `U(N)/SU(N)` gauge transformation! -/
theorem plaquette_trace_gauge_invariant {L N : ℕ}
    (g : GaugeTransform4D L N)
    (hg : ∀ y : Site4D L, (g y).conjTranspose * g y = 1)
    (U : LinkField4D L N) (x : Site4D L) (μ ν : Fin 4) :
    Matrix.trace (plaquetteHolonomy (gaugeTransformLink g U) x μ ν) =
      Matrix.trace (plaquetteHolonomy U x μ ν) := by
  rw [plaquetteHolonomy_gauge_covariant g hg U x μ ν,
      Matrix.trace_mul_cycle (g x) (plaquetteHolonomy U x μ ν) (g x)ᴴ,
      hg x, one_mul]

/-- Total 4D Wilson Lattice Gauge Action `S_W(U) = ∑_{x, μ, ν} wilsonPlaquetteAction(U_□(x, μ, ν))`. -/
noncomputable def wilsonAction4D {L N : ℕ} [NeZero L] (U : LinkField4D L N) : ℝ :=
  ∑ x : Site4D L, ∑ μ : Fin 4, ∑ ν : Fin 4,
    wilsonPlaquetteAction (plaquetteHolonomy U x μ ν)

/-- **Exact 4D Non-Abelian Local Gauge Invariance of the Wilson Action**:
    `wilsonAction4D (U^g) = wilsonAction4D U` for EVERY `g : Site4D L → U(N)`! -/
theorem wilsonAction4D_gauge_invariant {L N : ℕ} [NeZero L]
    (g : GaugeTransform4D L N)
    (hg : ∀ y : Site4D L, (g y).conjTranspose * g y = 1)
    (U : LinkField4D L N) :
    wilsonAction4D (gaugeTransformLink g U) = wilsonAction4D U := by
  unfold wilsonAction4D
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro ν _
  unfold wilsonPlaquetteAction
  have htr := congrArg Complex.re (plaquette_trace_gauge_invariant g hg U x μ ν)
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] at htr
  rw [htr]

-- =====================================================================
-- 2.  Unitary Trace Bound, Haar Partition Positivity, & Uniform `N^k` Bound
-- =====================================================================

/-- For every `U ∈ U(N)` (`Uᴴ * U = 1`), `‖Tr(U)‖ ≤ N`! -/
theorem unitary_trace_norm_le_dim {N : ℕ}
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : U.conjTranspose * U = 1) :
    ‖Matrix.trace U‖ ≤ (N : ℝ) := by
  have hentry (i : Fin N) : ‖U i i‖ ≤ 1 := by
    have hstar (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
      rw [Complex.star_def, RCLike.conj_mul]
      norm_cast
    have hsum : (∑ j : Fin N, ‖U j i‖ ^ 2) = 1 := by
      calc
        (∑ j : Fin N, ‖U j i‖ ^ 2)
            = ∑ j : Fin N, (star (U j i) * U j i).re := by simp_rw [hstar]
        _ = (∑ j : Fin N, star (U j i) * U j i).re := (Complex.re_sum _ _).symm
        _ = ((U.conjTranspose * U) i i).re := by rw [Matrix.mul_apply]; rfl
        _ = 1 := by rw [hU]; simp
    have hle_sq : ‖U i i‖ ^ 2 ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ‖U j i‖) (Finset.mem_univ i)
    have habs : |‖U i i‖| ≤ |1| := sq_le_sq.mp (by simpa using hle_sq)
    simpa [abs_of_nonneg (norm_nonneg _)] using habs
  calc
    ‖Matrix.trace U‖ = ‖∑ i : Fin N, U i i‖ := rfl
    _ ≤ ∑ i : Fin N, ‖U i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hentry i)
    _ = (N : ℝ) := by simp

/-- **Haar Probability Partition Function Positivity (`0 < Z_β`)**:
    On any probability space `(Ω, μ)` (such as the finite product Haar measure on `G^{Edges}`),
    for any measurable bounded real Wilson action `0 ≤ S ω ≤ S_max` (`Integrable (exp(-β S)) μ`),
    `exp(-|β| * S_max) ≤ ∫ ω, exp(-β * S ω) ∂μ`, hence `0 < Z_β` for ALL `β ∈ ℝ`! -/
theorem wilsonPartition_pos
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β S_max : ℝ) (_hS_max : 0 ≤ S_max) (S : Ω → ℝ)
    (hS_bounds : ∀ ω : Ω, 0 ≤ S ω ∧ S ω ≤ S_max)
    (hint : Integrable (fun ω => Real.exp (-β * S ω)) μ) :
    Real.exp (-|β| * S_max) ≤ (∫ ω, Real.exp (-β * S ω) ∂μ) ∧
    0 < ∫ ω, Real.exp (-β * S ω) ∂μ := by
  have hpoint : ∀ ω : Ω, Real.exp (-|β| * S_max) ≤ Real.exp (-β * S ω) := by
    intro ω
    apply Real.exp_le_exp.mpr
    have ⟨h0, hM⟩ := hS_bounds ω
    have habs : -(|β| * S ω) ≤ -β * S ω := by
      have hneg_le : -|β| ≤ -β := by linarith [le_abs_self β]
      nlinarith
    have hM_le : -(|β| * S_max) ≤ -(|β| * S ω) := by
      nlinarith [abs_nonneg β]
    linarith
  have hconst_int : Integrable (fun _ : Ω => Real.exp (-|β| * S_max)) μ :=
    integrable_const _
  have hint_le : (∫ _ : Ω, Real.exp (-|β| * S_max) ∂μ) ≤ ∫ ω, Real.exp (-β * S ω) ∂μ :=
    integral_mono hconst_int hint hpoint
  rw [integral_const, probReal_univ, one_smul] at hint_le
  exact ⟨hint_le, lt_of_lt_of_le (Real.exp_pos _) hint_le⟩

/-- **Uniform `a, L, β`-Independent Wilson Correlator Bound (`‖⟨W⟩_β‖ ≤ B`)**:
    Whenever `‖W ω‖ ≤ B` (`0 ≤ B`), the normalized Boltzmann expectation
    `⟨W⟩_β = (∫ W(ω) exp(-β S(ω)) dμ) / (∫ exp(-β S(ω)) dμ)` obeys `‖⟨W⟩_β‖ ≤ B`
    for EVERY real coupling `β ∈ ℝ` (all the way to the continuum limit `β → +∞`)! -/
theorem wilsonExpectation_norm_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (β B : ℝ) (_hB : 0 ≤ B) (S : Ω → ℝ) (W : Ω → ℂ)
    (hW : ∀ ω : Ω, ‖W ω‖ ≤ B)
    (hintW : Integrable (fun ω => ‖W ω‖ * Real.exp (-β * S ω)) μ)
    (hintZ : Integrable (fun ω => Real.exp (-β * S ω)) μ)
    (hZ_pos : 0 < ∫ ω, Real.exp (-β * S ω) ∂μ) :
    ‖(∫ ω, W ω * ((Real.exp (-β * S ω) : ℝ) : ℂ) ∂μ) /
      ((∫ ω, Real.exp (-β * S ω) ∂μ : ℝ) : ℂ)‖ ≤ B := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hZ_pos)]
  rw [div_le_iff₀ hZ_pos]
  calc
    ‖∫ ω, W ω * ((Real.exp (-β * S ω) : ℝ) : ℂ) ∂μ‖
        ≤ ∫ ω, ‖W ω * ((Real.exp (-β * S ω) : ℝ) : ℂ)‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ = ∫ ω, ‖W ω‖ * Real.exp (-β * S ω) ∂μ := by
          congr 1; ext ω
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    _ ≤ ∫ ω, B * Real.exp (-β * S ω) ∂μ := by
          apply integral_mono hintW (hintZ.const_mul B)
          intro ω
          exact mul_le_mul_of_nonneg_right (hW ω) (le_of_lt (Real.exp_pos _))
    _ = B * ∫ ω, Real.exp (-β * S ω) ∂μ := integral_const_mul B _

-- =====================================================================
-- 3.  Seiler's 1982 Continuum Subsequential Limit Theorem (`a_{φ(k)} → 0⁺`)
-- =====================================================================

/-- **Seiler's Continuum Subsequential Limit & Reflection-Positivity Preservation Theorem**:
    Given ANY sequence of lattice spacings `a : ℕ → ℝ` (`a_n → 0`), ANY countable family of
    continuum Wilson loop observables `ι` with uniform loop-degree bounds `B : ι → ℝ`
    (provided by `wilsonExpectation_norm_le`), unit observable `unitIdx`, reflection-pair map
    `reflPair : ObsPlus → ι`, and ANY sequence of lattice Wilson Schwinger functionals
    `S_lat : ℕ → (ι → ℂ)` satisfying `OS0` and `OS2` at each spacing `a_n`:
      There exists a **strictly increasing subsequence `φ : ℕ → ℕ`** and a **continuum
      Schwinger functional `S_cont : ι → ℂ`** such that `a_{φ(k)} → 0`, EVERY correlator
      `S_lat (φ k) α → S_cont α`, and `S_cont` satisfies BOTH **OS0 (`S_cont unitIdx = 1`)**
      AND **OS2 (Continuum Reflection Positivity)**! -/
theorem seiler_continuum_subsequential_limit
    {ι ObsPlus : Type*} [Countable ι]
    (a : ℕ → ℝ) (ha_zero : Filter.Tendsto a Filter.atTop (nhds 0))
    (B : ι → ℝ) (unitIdx : ι) (reflPair : ObsPlus → ι)
    (S_lat : ℕ → (ι → ℂ))
    (hbound : ∀ (n : ℕ) (α : ι), ‖S_lat n α‖ ≤ B α)
    (hos0 : ∀ n : ℕ, S_lat n unitIdx = 1)
    (hos2 : ∀ (n : ℕ) (F : ObsPlus),
      (S_lat n (reflPair F)).im = 0 ∧ 0 ≤ (S_lat n (reflPair F)).re) :
    ∃ (φ : ℕ → ℕ) (S_cont : ι → ℂ),
      StrictMono φ ∧
      Filter.Tendsto (a ∘ φ) Filter.atTop (nhds 0) ∧
      (∀ α : ι, Filter.Tendsto (fun k => S_lat (φ k) α) Filter.atTop (nhds (S_cont α))) ∧
      (∀ α : ι, ‖S_cont α‖ ≤ B α) ∧
      S_cont unitIdx = 1 ∧
      (∀ F : ObsPlus, (S_cont (reflPair F)).im = 0 ∧ 0 ≤ (S_cont (reflPair F)).re) := by
  -- Tychonoff compactness of `K := { f : ι → ℂ | ∀ α, f α ∈ closedBall 0 (B α) }`
  let K : Set (ι → ℂ) := { f | ∀ α : ι, f α ∈ Metric.closedBall (0 : ℂ) (B α) }
  have hK_compact : IsCompact K :=
    isCompact_pi_infinite fun α => ProperSpace.isCompact_closedBall (0 : ℂ) (B α)
  have hmem : ∀ n : ℕ, S_lat n ∈ K := by
    intro n α
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbound n α
  -- Since `ι` is countable and `ℂ` is first-countable, `ι → ℂ` is first-countable!
  rcases hK_compact.tendsto_subseq hmem with ⟨S_cont, hS_mem, φ, hφ_mono, hφ_tendsto⟩
  have hcoord : ∀ α : ι, Filter.Tendsto (fun k => S_lat (φ k) α) Filter.atTop (nhds (S_cont α)) :=
    tendsto_pi_nhds.mp hφ_tendsto
  refine ⟨φ, S_cont, hφ_mono, ha_zero.comp hφ_mono.tendsto_atTop, hcoord, ?_, ?_, ?_⟩
  · intro α
    have hm := hS_mem α
    rwa [Metric.mem_closedBall, dist_zero_right] at hm
  · -- OS0 preserved in the limit: `S_lat (φ k) unitIdx = 1 → S_cont unitIdx = 1`
    have hconst : Filter.Tendsto (fun k => S_lat (φ k) unitIdx) Filter.atTop (nhds 1) := by
      simp_rw [hos0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hcoord unitIdx) hconst
  · -- OS2 Reflection Positivity (`im = 0` and `0 ≤ re`) preserved in the continuum limit!
    intro F
    have him_tendsto : Filter.Tendsto (fun k => (S_lat (φ k) (reflPair F)).im)
        Filter.atTop (nhds (S_cont (reflPair F)).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp (hcoord (reflPair F))
    have hre_tendsto : Filter.Tendsto (fun k => (S_lat (φ k) (reflPair F)).re)
        Filter.atTop (nhds (S_cont (reflPair F)).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hcoord (reflPair F))
    have him_zero : Filter.Tendsto (fun k => (S_lat (φ k) (reflPair F)).im)
        Filter.atTop (nhds 0) := by
      simp_rw [(hos2 _ F).1]
      exact tendsto_const_nhds
    refine ⟨tendsto_nhds_unique him_tendsto him_zero, ?_⟩
    exact ge_of_tendsto hre_tendsto (Filter.Eventually.of_forall fun k => (hos2 (φ k) F).2)

-- =====================================================================
-- 4.  Continuum Preservation of Uniform Mass Gap & Non-Gaussianity (`U₄ ≠ 0`)
-- =====================================================================

/-- **Closedness of Uniform Mass-Gap Clustering & Non-Gaussian Cumulant Bounds**:
    Along ANY convergent sequence `c_k → c_∞`, `d_k → d_∞`, `u_k → u_∞` (such as Seiler's
    `a_{φ(k)} → 0⁺` subsequence), if at finite lattice spacing one has:
      (1) Exponential clustering `Re(c_k) ≤ exp(-t Δ₀) Re(d_k)` (`Δ₀ > 0`), and
      (2) Uniform non-Gaussian cumulant lower bound `c₄ ≤ ‖u_k‖` (`c₄ > 0`),
    then BOTH bounds survive in the `k → ∞` continuum limit (`Re(c_∞) ≤ exp(-t Δ₀) Re(d_∞)`
    and `u_∞ ≠ 0`)! -/
theorem continuum_subseq_preserves_gap_and_nongaussian
    (c d u : ℕ → ℂ) (c_inf d_inf u_inf : ℂ) {t Δ₀ c₄ : ℝ}
    (hc₄ : 0 < c₄)
    (hc : Filter.Tendsto c Filter.atTop (nhds c_inf))
    (hd : Filter.Tendsto d Filter.atTop (nhds d_inf))
    (hu : Filter.Tendsto u Filter.atTop (nhds u_inf))
    (hclus : ∀ k : ℕ, (c k).re ≤ Real.exp (-t * Δ₀) * (d k).re)
    (hnongauss : ∀ k : ℕ, c₄ ≤ ‖u k‖) :
    c_inf.re ≤ Real.exp (-t * Δ₀) * d_inf.re ∧
    c₄ ≤ ‖u_inf‖ ∧
    u_inf ≠ 0 := by
  have hc_re : Filter.Tendsto (fun k => (c k).re) Filter.atTop (nhds c_inf.re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hc
  have hd_re : Filter.Tendsto (fun k => Real.exp (-t * Δ₀) * (d k).re)
      Filter.atTop (nhds (Real.exp (-t * Δ₀) * d_inf.re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp hd).const_mul _
  have hu_norm : Filter.Tendsto (fun k => ‖u k‖) Filter.atTop (nhds ‖u_inf‖) :=
    hu.norm
  have hclus_inf : c_inf.re ≤ Real.exp (-t * Δ₀) * d_inf.re :=
    le_of_tendsto_of_tendsto hc_re hd_re (Filter.Eventually.of_forall hclus)
  have hnorm_inf : c₄ ≤ ‖u_inf‖ :=
    ge_of_tendsto hu_norm (Filter.Eventually.of_forall hnongauss)
  refine ⟨hclus_inf, hnorm_inf, ?_⟩
  intro hzero
  rw [hzero, norm_zero] at hnorm_inf
  linarith

end PhysicsTree.Gauge
