import PhysicsTree.Gauge.SigmaTowerAveraging

/-!
# A sufficient condition for the local σ gap to survive homogenization

The Hilbert space, vacuum and measures are inputs. In an application the measures
must be the diagonal spectral measures of *one* global time generator. We neither
construct that generator here nor assume its spectral gap. The comparison with
the tower responses, including the normalization at time zero, is a substantive
estimate to be proved for the proposed dynamics.
-/

namespace PhysicsTree.Gauge.SigmaTower

open PhysicsTree.Core MeasureTheory Filter

private theorem below_null (μ : Measure ℝ) (a : ℝ)
    (h : ∀ b < a, μ (Set.Iic b) = 0) : μ (Set.Iio a) = 0 := by
  apply measure_mono_null (t := ⋃ q : {q : ℚ // (q : ℝ) < a}, Set.Iic (q.val : ℝ))
  · intro x hx
    obtain ⟨q, hq, ha⟩ := exists_rat_btwn (show x < a from hx)
    exact Set.mem_iUnion.mpr ⟨⟨q, ha⟩, hq.le⟩
  · exact measure_iUnion_null fun q => h _ q.property

/-- Positive spectral weight below `Δ` would decay too slowly. This includes
continuous spectrum; discreteness or an isolated first eigenvalue is not needed. -/
theorem laplace_excludes_below (μ : Measure ℝ) [IsFiniteMeasure μ] (Δ M : ℝ)
    (h : ∀ t : ℝ, 0 < t → Integrable (fun E => Real.exp (-t * E)) μ ∧
      (∫ E, Real.exp (-t * E) ∂μ) ≤ Real.exp (-t * Δ) * M) :
    μ (Set.Iio Δ) = 0 := by
  apply below_null
  intro b hb
  have htop : Tendsto (fun t : ℝ => t * (Δ - b)) atTop atTop :=
    tendsto_id.atTop_mul_const (sub_pos.mpr hb)
  have hz : Tendsto (fun t : ℝ => Real.exp (-(t * (Δ - b))) * M) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp htop).mul_const M
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply ge_of_tendsto hz
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  obtain ⟨hi, hu⟩ := h t ht
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-t * b))
  calc
    μ.real (Set.Iic b) * Real.exp (-t * b) =
        ∫ _ in Set.Iic b, Real.exp (-t * b) ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ E in Set.Iic b, Real.exp (-t * E) ∂μ :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hi.integrableOn
        measurableSet_Iic fun _ hE => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr ht.le))
    _ ≤ ∫ E, Real.exp (-t * E) ∂μ :=
      setIntegral_le_integral hi (ae_of_all _ fun E => (Real.exp_pos _).le)
    _ ≤ Real.exp (-t * Δ) * M := hu
    _ = _ := by rw [mul_right_comm _ M, ← Real.exp_add]; ring_nf

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A single sequence of spatial samples and linear maps works for all states.
The shared vacuum coordinate is `⟪Ω,u⟫`; the sample maps carry only excitations.
For positive time we need an upper comparison, not equality: the whole may
have extra kinetic energy and need not have a discrete spectrum. -/
structure Homogenization (g : CartanFamily) (Ω : H) (μ : H → Measure ℝ) where
  vacuum_unit : ‖Ω‖ = 1
  vacuum_measure : μ Ω = Measure.dirac 0
  finite : ∀ u, IsFiniteMeasure (μ u)
  mass : ∀ u, (μ u).real Set.univ = ‖u‖ ^ 2
  excitation : ∃ u, inner ℂ Ω u = 0 ∧ u ≠ 0
  resolution : ℕ → Resolution
  sample : ℕ → H →ₗ[ℂ] Channels
  norm_limit : ∀ u, Tendsto
    (fun n => response g (resolution n) (inner ℂ Ω u) (sample n u) 0) atTop (nhds (‖u‖ ^ 2))
  comparison : ∀ u, inner ℂ Ω u = 0 → ∀ t : ℝ, 0 < t →
    Integrable (fun E => Real.exp (-t * E)) (μ u) ∧
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ᶠ n in atTop, (∫ E, Real.exp (-t * E) ∂(μ u)) ≤
        response g (resolution n) 0 (sample n u) t + err n

/-- Gaps on the orthogonal complement. This excludes extra zero modes there. -/
def admissibleGaps (Ω : H) (μ : H → Measure ℝ) : Set ℝ :=
  {d | 0 < d ∧ ∀ u, inner ℂ Ω u = 0 → μ u (Set.Iio d) = 0}

variable {g : CartanFamily} {Ω : H} {μ : H → Measure ℝ}

theorem Homogenization.gap (A : Homogenization g Ω μ) (hg : isValidCompactSimple g) :
    sigmaCasimirMassGap g ∈ admissibleGaps Ω μ := by
  refine ⟨sigmaCasimirMassGap_pos g hg, ?_⟩
  intro u hu
  have := A.finite u
  apply laplace_excludes_below (μ u) _ (‖u‖ ^ 2)
  intro t ht
  obtain ⟨hi, err, he, hbound⟩ := A.comparison u hu t ht
  have hn := A.norm_limit u
  rw [hu] at hn
  have hl := (hn.const_mul (Real.exp (-t * sigmaCasimirMassGap g))).add he
  rw [add_zero] at hl
  refine ⟨hi, ge_of_tendsto hl ?_⟩
  filter_upwards [hbound] with n h
  exact h.trans (add_le_add (response_bound g hg (A.resolution n) (A.sample n u) t ht) le_rfl)

/-- A nonzero excitation gives a finite upper bound on the admissible gaps.
Their supremum is itself admissible; this does not imply a particle at the edge. -/
theorem Homogenization.finite_gap (A : Homogenization g Ω μ) (hg : isValidCompactSimple g) :
    ∃ m : ℝ, sigmaCasimirMassGap g ≤ m ∧ IsGreatest (admissibleGaps Ω μ) m := by
  obtain ⟨u, hu, hne⟩ := A.excitation
  have hits : ∃ n : ℕ, μ u (Set.Iio (n : ℝ)) ≠ 0 := by
    by_contra! hz
    have hempty : μ u Set.univ = 0 := by
      refine measure_mono_null (t := ⋃ n : ℕ, Set.Iio (n : ℝ)) ?_ (measure_iUnion_null hz)
      exact fun x _ => Set.mem_iUnion.mpr (exists_nat_gt x)
    have hr := A.mass u
    rw [measureReal_def, hempty, ENNReal.toReal_zero] at hr
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)).ne hr
  obtain ⟨n, hn⟩ := hits
  have hb : BddAbove (admissibleGaps Ω μ) := by
    refine ⟨n, fun d hd => le_of_not_gt fun hnd => hn ?_⟩
    exact measure_mono_null (Set.Iio_subset_Iio hnd.le) (hd.2 u hu)
  have low := le_csSup hb (A.gap hg)
  refine ⟨sSup (admissibleGaps Ω μ), low, ⟨⟨(sigmaCasimirMassGap_pos g hg).trans_le low, ?_⟩,
    fun _ hd => le_csSup hb hd⟩⟩
  intro v hv
  apply below_null
  intro b hb'
  obtain ⟨d, hd, hbd⟩ := (lt_csSup_iff hb ⟨_, A.gap hg⟩).mp hb'
  exact measure_mono_null (Set.Iic_subset_Iio.mpr hbd) (hd.2 v hv)

end PhysicsTree.Gauge.SigmaTower
