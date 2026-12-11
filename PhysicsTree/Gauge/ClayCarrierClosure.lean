/-
  PhysicsTree/Gauge/ClayCarrierClosure.lean

  Exact closure of the remaining reader gaps on the two carriers that exist.

  `G` and `screenedCurvature` are indefinite. The product of `curvatureEnd` and
  `sigmaEnergyEnd` is the finite table already proved. The shell shift is a
  contraction, not a unitary time translation. Plaquette characters commute
  when their links are disjoint, including a timelike pair. Every plaquette
  value has entries in `{0,1,2,3,4}`. The shell-mass ratio is `φ`, not `2`.
  A rectangular Wilson loop on the identity connection has character `2` for
  every area. Shell masses are strictly increasing, and a boost fixes the
  shell vector.
-/

import PhysicsTree.Gauge.McKayGaugeClosure
import PhysicsTree.Gauge.PoincareConnection
import PhysicsTree.Gauge.PositiveShortDistance

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

noncomputable def screenedRadius (g : CartanFamily) : ℝ :=
  Real.exp (-(sigmaCasimirMassGap g + 1))

theorem screenedRadius_mem (g : CartanFamily) (hg : isValidCompactSimple g) :
    0 < screenedRadius g ∧ screenedRadius g < 1 := by
  have hΔ : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  refine ⟨Real.exp_pos _, ?_⟩
  have hneg : -(sigmaCasimirMassGap g + 1) < 0 := neg_lt_zero.mpr (by linarith)
  have hlt : Real.exp (-(sigmaCasimirMassGap g + 1)) < Real.exp 0 :=
    Real.exp_lt_exp.mpr hneg
  simpa [screenedRadius, Real.exp_zero] using hlt

theorem screened_at_zero (g : CartanFamily) :
    screenedCurvature g 0 = (pureYMBeta0 g : ℝ) := by
  have hnot : ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < 1) := fun h => lt_irrefl 0 h.1
  unfold screenedCurvature
  rw [if_neg hnot]
  simp [abs_zero, Real.exp_zero, mul_one]

theorem screened_exceeds_zero (g : CartanFamily) (hg : isValidCompactSimple g) :
    screenedCurvature g (screenedRadius g) > screenedCurvature g 0 := by
  have hΔpos : 0 < sigmaCasimirMassGap g := sigmaCasimirMassGap_pos g hg
  have hb0_Q : (0 : ℚ) < pureYMBeta0 g := (universal_pure_ym_beta0_pos g hg).2.2.2
  have hb : (0 : ℝ) < (pureYMBeta0 g : ℝ) := Rat.cast_pos.mpr hb0_Q
  let Δ := sigmaCasimirMassGap g
  let r := screenedRadius g
  have hr := screenedRadius_mem g hg
  have hy : (1 : ℝ) < Δ + 1 := by linarith
  let y := Δ + 1
  have hypos : 0 < y := by linarith
  have hr_exp : r = Real.exp (-y) := by
    dsimp only [r, screenedRadius, y, Δ]
  have hlog : Real.log (1 / r) = y := by
    rw [hr_exp, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hpow : (Real.exp (-y)) ^ 8 = Real.exp (-(8 * y)) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hden_eq : r ^ 8 * (Real.log (1 / r)) ^ 2 = y ^ 2 * Real.exp (-(8 * y)) := by
    rw [hlog, hr_exp, hpow]
    ring
  have hy_ne : y ≠ 0 := by linarith
  have hexp_y : y + 1 < Real.exp y := Real.add_one_lt_exp hy_ne
  have hΔexp : Δ < Real.exp y := by linarith
  have hr_small : Δ * r < 1 := by
    rw [hr_exp]
    have hmul : Δ * Real.exp (-y) < Real.exp y * Real.exp (-y) :=
      mul_lt_mul_of_pos_right hΔexp (Real.exp_pos _)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    exact hmul
  have hexp_big : Real.exp (-1) < Real.exp (-(Δ * r)) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hlog_ne : Real.log y ≠ 0 := by
    intro hzero
    have hy1 : y = 1 := by
      rw [← Real.exp_log hypos, hzero, Real.exp_zero]
    linarith
  have hlog_lt : Real.log y < y - 1 := by
    have h := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hypos] at h
    linarith
  have hlin : 1 + 2 * Real.log y < 8 * y := by linarith
  have hexp_poly : Real.exp (1 + 2 * Real.log y) < Real.exp (8 * y) :=
    Real.exp_lt_exp.mpr hlin
  have hsqlog : Real.exp (2 * Real.log y) = y ^ 2 := by
    rw [show (2 : ℝ) * Real.log y = (2 : ℕ) * Real.log y by norm_num, Real.exp_nat_mul,
      Real.exp_log hypos]
  have hpoly_eq : Real.exp (1 + 2 * Real.log y) = Real.exp 1 * y ^ 2 := by
    rw [Real.exp_add, hsqlog]
  have hpoly : Real.exp 1 * y ^ 2 < Real.exp (8 * y) := by
    rw [← hpoly_eq]
    exact hexp_poly
  have hden_lt : y ^ 2 * Real.exp (-(8 * y)) < Real.exp (-1) := by
    have hy2 : y ^ 2 < Real.exp (8 * y) / Real.exp 1 := by
      rw [lt_div_iff₀ (Real.exp_pos _)]
      simpa [mul_comm] using hpoly
    have hmul := mul_lt_mul_of_pos_right hy2 (Real.exp_pos (-(8 * y)))
    have hcancel : Real.exp (8 * y) / Real.exp 1 * Real.exp (-(8 * y)) = Real.exp (-1) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      have hexp : 8 * y + -1 + -(8 * y) = -1 := by ring
      rw [hexp]
    simpa [mul_assoc, hcancel] using hmul
  have hden_pos : 0 < r ^ 8 * (Real.log (1 / r)) ^ 2 := by
    have hlogpos : 0 < Real.log (1 / r) := by rw [hlog]; linarith
    exact mul_pos (pow_pos hr.1 8) (pow_pos hlogpos 2)
  have hnum : r ^ 8 * (Real.log (1 / r)) ^ 2 <
      Real.exp (-sigmaCasimirMassGap g * screenedRadius g) := by
    rw [hden_eq]
    simpa [Δ, r] using lt_trans hden_lt hexp_big
  rw [screened_at_zero, gt_iff_lt]
  unfold screenedCurvature
  rw [if_pos ⟨hr.1, hr.2⟩]
  rw [lt_div_iff₀ hden_pos]
  exact mul_lt_mul_of_pos_left hnum hb

theorem screened_gram_det_neg (g : CartanFamily) (hg : isValidCompactSimple g) :
    screenedCurvature g 0 ^ 2 - screenedCurvature g (screenedRadius g) ^ 2 < 0 := by
  have hgt := screened_exceeds_zero g hg
  have hpos : 0 < screenedCurvature g 0 := by
    rw [screened_at_zero]
    exact Rat.cast_pos.mpr (universal_pure_ym_beta0_pos g hg).2.2.2
  have hsq : screenedCurvature g 0 * screenedCurvature g 0 <
      screenedCurvature g (screenedRadius g) * screenedCurvature g (screenedRadius g) :=
    mul_self_lt_mul_self (le_of_lt hpos) hgt
  rw [sq, sq]
  exact sub_lt_zero.mpr hsq

theorem curvature_energy_products (g : CartanFamily) (N n : ℕ) (hn : 1 ≤ n) :
    curvatureEnd (N := N) * curvatureEnd = 0 ∧
      curvatureEnd * (sigmaEnergyEnd g N) ^ n = 0 ∧
      (sigmaEnergyEnd g N) ^ n * curvatureEnd =
        (((sigmaModeMass g 0 : ℝ) : ℂ) ^ n) • curvatureEnd :=
  ⟨curvatureEnd_sq, curvature_mul_energy_pow g N n hn, energy_pow_curvature g N n⟩

theorem shell_shift_not_unitary (g : CartanFamily) (hg : isValidCompactSimple g)
    (N : ℕ) (t : ℝ) (ht : 0 < t) :
    sigmaShiftLM g N t (sigmaShellVec (0 : Fin (N + 1))) =
        ((Real.exp (-t * sigmaModeMass g 0) : ℝ) : ℂ) • sigmaShellVec 0 ∧
      Real.exp (-t * sigmaModeMass g 0) < 1 ∧
      sigmaOSInner (sigmaShiftLM g N t (sigmaShellVec (0 : Fin (N + 1))))
          (sigmaShiftLM g N t (sigmaShellVec 0)) ≠
        sigmaOSInner (sigmaShellVec (0 : Fin (N + 1))) (sigmaShellVec 0) := by
  have hM : 0 < sigmaModeMass g 0 :=
    lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg 0)
  have hexp_lt : Real.exp (-t * sigmaModeMass g 0) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [ht, hM])
  have hsq_lt : Real.exp (-t * sigmaModeMass g 0) ^ 2 < 1 := by
    have hpos := Real.exp_pos (-t * sigmaModeMass g 0)
    nlinarith
  refine ⟨sigmaShiftLM_on_shell g N t 0, hexp_lt, ?_⟩
  intro heq
  have hleft : sigmaOSInner (sigmaShiftLM g N t (sigmaShellVec (0 : Fin (N + 1))))
        (sigmaShiftLM g N t (sigmaShellVec 0)) =
      ((Real.exp (-t * sigmaModeMass g 0) ^ 2 : ℝ) : ℂ) := by
    rw [sigmaShiftLM_on_shell]
    simp only [sigmaOSInner, sigmaShellVec, Prod.smul_fst, smul_eq_mul, mul_zero, map_zero,
      zero_mul, zero_add, Prod.smul_snd, Pi.smul_apply]
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · have h0 : (0 : Fin (N + 1)) = 0 := rfl
      rw [if_pos h0, mul_one, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
      simp
    · intro j _ hj
      simp [hj]
    · intro hmiss
      exact absurd (Finset.mem_univ (0 : Fin (N + 1))) hmiss
  have hright : sigmaOSInner (sigmaShellVec (0 : Fin (N + 1))) (sigmaShellVec 0) = 1 := by
    simp only [sigmaOSInner, sigmaShellVec, map_zero, zero_mul, zero_add]
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hmiss
      exact absurd (Finset.mem_univ (0 : Fin (N + 1))) hmiss
  rw [hleft, hright] at heq
  have hsq_ne : ((Real.exp (-t * sigmaModeMass g 0) ^ 2 : ℝ) : ℂ) ≠ 1 := by
    exact_mod_cast hsq_lt.ne
  exact hsq_ne heq

theorem link_character_scalar_under_poincare (a : EuclidSpacetime4) (axis : Fin 3)
    (γ β : ℝ) (hγ : γ ^ 2 * (1 - β ^ 2) = 1) (R : Fin 3 → Fin 3 → ℝ)
    (hR : IsSpatialRotation R) (c : RConn) (ℓ : RLink) :
    linkCharacter ((translateRConn a c) (translateRLink a ℓ)) = linkCharacter (c ℓ) ∧
      linkCharacter ((boostRConn axis γ β c) (boostRLink axis γ β ℓ)) =
        linkCharacter (c ℓ) ∧
      linkCharacter ((rotateRConn R c) (rotateRLink R ℓ)) = linkCharacter (c ℓ) :=
  ⟨character_translate a c ℓ, character_boost axis γ β hγ c ℓ, character_rotate R hR c ℓ⟩

def plaquetteLinks (q : Fin 4 → ℚ) (μ ν : Fin 4) : Fin 4 → QLink :=
  fun i =>
    if i = 0 then (q, μ)
    else if i = 1 then (shiftQ q μ, ν)
    else if i = 2 then (shiftQ q ν, μ)
    else (q, ν)

theorem plaquetteHolonomy_bump_outside (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4)
    (ℓ : QLink) (h : ∀ i, ℓ ≠ plaquetteLinks q μ ν i) :
    plaquetteHolonomy (bumpConn ℓ c) q μ ν = plaquetteHolonomy c q μ ν := by
  have h0 := bumpConn_other (q, μ) ℓ c (by simpa [plaquetteLinks] using (h 0).symm)
  have h1 := bumpConn_other (shiftQ q μ, ν) ℓ c (by simpa [plaquetteLinks] using (h 1).symm)
  have h2 := bumpConn_other (shiftQ q ν, μ) ℓ c (by simpa [plaquetteLinks] using (h 2).symm)
  have h3 := bumpConn_other (q, ν) ℓ c (by simpa [plaquetteLinks] using (h 3).symm)
  simp [plaquetteHolonomy, h0, h1, h2, h3]

theorem disjoint_plaquette_bump (c : QConn) (q q' : Fin 4 → ℚ) (μ ν μ' ν' : Fin 4)
    (hdis : ∀ i j, plaquetteLinks q μ ν i ≠ plaquetteLinks q' μ' ν' j)
    (ℓ : QLink) (hℓ : ∃ j, ℓ = plaquetteLinks q' μ' ν' j) :
    plaquetteHolonomy (bumpConn ℓ c) q μ ν = plaquetteHolonomy c q μ ν := by
  apply plaquetteHolonomy_bump_outside
  intro i
  rcases hℓ with ⟨j, rfl⟩
  exact (hdis i j).symm

def originQ : Fin 4 → ℚ := fun _ => 0

def timeShiftQ : Fin 4 → ℚ := fun μ => if μ = 0 then 5 else 0

theorem timeShift_timelike :
    originQ 1 = timeShiftQ 1 ∧ originQ 2 = timeShiftQ 2 ∧ originQ 3 = timeShiftQ 3 ∧
      originQ 0 ≠ timeShiftQ 0 := by
  decide

theorem timelike_plaquettes_disjoint :
    ∀ i j : Fin 4, plaquetteLinks originQ 0 1 i ≠ plaquetteLinks timeShiftQ 2 3 j := by
  intro i j h
  have hdir := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> simp [plaquetteLinks, originQ, timeShiftQ] at hdir

theorem timelike_support_commutes (c : QConn) (ℓ : QLink)
    (hℓ : ∃ j, ℓ = plaquetteLinks timeShiftQ 2 3 j) :
    plaquetteHolonomy (bumpConn ℓ c) originQ 0 1 = plaquetteHolonomy c originQ 0 1 :=
  disjoint_plaquette_bump c originQ timeShiftQ 0 1 2 3 timelike_plaquettes_disjoint ℓ hℓ

theorem mulMat2F5_entries_lt (X Y : Mat2F5) :
    (mulMat2F5 X Y).a < 5 ∧ (mulMat2F5 X Y).b < 5 ∧
      (mulMat2F5 X Y).c < 5 ∧ (mulMat2F5 X Y).d < 5 := by
  simp [mulMat2F5]
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide),
    Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

theorem plaquette_entries_finite (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    (plaquetteHolonomy c q μ ν).a < 5 ∧ (plaquetteHolonomy c q μ ν).b < 5 ∧
      (plaquetteHolonomy c q μ ν).c < 5 ∧ (plaquetteHolonomy c q μ ν).d < 5 ∧
      allMat2F5.length = 625 ∧
      plaquetteHolonomy 0 q μ ν = idMat2F5 ∧
      ((plaquetteHolonomy 0 q μ ν).a : ℤ) + (plaquetteHolonomy 0 q μ ν).d = 2 := by
  have hlt := mulMat2F5_entries_lt
    (mulMat2F5 (mulMat2F5 (linkMatrix (c (q, μ))) (linkMatrix (c (shiftQ q μ, ν))))
      (invMat2F5 (linkMatrix (c (shiftQ q ν, μ)))))
    (invMat2F5 (linkMatrix (c (q, ν))))
  simpa [plaquetteHolonomy] using
    ⟨hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2, binary_icosahedral_2I_order_and_center.1,
      plaquette_vacuum q μ ν, plaquette_vacuum_character q μ ν⟩

theorem shell_mass_ratio (g : CartanFamily) (hg : isValidCompactSimple g) :
    sigmaModeMass g 1 / sigmaModeMass g 0 = phi := by
  have h0 : sigmaModeMass g 0 = sigmaCasimirMassGap g := by
    simp [sigmaModeMass, pow_zero, one_mul]
  have h1 : sigmaModeMass g 1 = phi * sigmaCasimirMassGap g := by
    simp [sigmaModeMass, pow_one]
  rw [h0, h1]
  field_simp [(sigmaCasimirMassGap_pos g hg).ne']

theorem counting_ratio :
    ((excitedConn 2).support.card : ℝ) / ((excitedConn 1).support.card : ℝ) = 2 := by
  rw [excitationCount_excited, excitationCount_excited]
  norm_num

theorem spectra_ratio_distinct (g : CartanFamily) (hg : isValidCompactSimple g) :
    sigmaModeMass g 1 / sigmaModeMass g 0 ≠
      ((excitedConn 2).support.card : ℝ) / ((excitedConn 1).support.card : ℝ) := by
  rw [shell_mass_ratio g hg, counting_ratio]
  exact ne_of_lt phi_bounds.2

def matTrace (M : Mat2F5) : ℤ := (M.a : ℤ) + (M.d : ℤ)

def rectPoint (i j : ℕ) : Fin 4 → ℚ :=
  fun μ => if μ = 0 then (i : ℚ) else if μ = 1 then (j : ℚ) else 0

noncomputable def rectangleFactors (c : QConn) (m n : ℕ) : List Mat2F5 :=
  (List.range m).map (fun i => linkMatrix (c (rectPoint i 0, 0))) ++
    (List.range n).map (fun j => linkMatrix (c (rectPoint m j, 1))) ++
    (List.range m).map (fun i =>
      invMat2F5 (linkMatrix (c (rectPoint (m - 1 - i) n, 0)))) ++
    (List.range n).map (fun j =>
      invMat2F5 (linkMatrix (c (rectPoint 0 (n - 1 - j), 1))))

def foldHolonomy (L : List Mat2F5) : Mat2F5 :=
  L.foldl (fun acc M => mulMat2F5 acc M) idMat2F5

noncomputable def rectangleHolonomy (c : QConn) (m n : ℕ) : Mat2F5 :=
  foldHolonomy (rectangleFactors c m n)

theorem mul_id_id : mulMat2F5 idMat2F5 idMat2F5 = idMat2F5 := by
  decide

theorem inv_id : invMat2F5 idMat2F5 = idMat2F5 := by
  decide

theorem foldHolonomy_ids : ∀ L : List Mat2F5,
    (∀ M ∈ L, M = idMat2F5) → foldHolonomy L = idMat2F5
  | [], _ => rfl
  | M :: L, h => by
      have hM : M = idMat2F5 := h M (List.mem_cons.mpr (Or.inl rfl))
      have htail := foldHolonomy_ids L (fun N hN => h N (List.mem_cons_of_mem _ hN))
      rw [foldHolonomy, List.foldl_cons, hM, mul_id_id]
      exact htail

theorem rectangle_factors_vacuum (m n : ℕ) :
    ∀ M ∈ rectangleFactors 0 m n, M = idMat2F5 := by
  intro M h
  have hlink : ∀ (i j : ℕ) (d : Fin 4),
      linkMatrix ((0 : QConn) (rectPoint i j, d)) = idMat2F5 := by
    intro i j d
    simp [linkMatrix, Finsupp.zero_apply]
  simp only [rectangleFactors] at h
  obtain h | h := List.mem_append.mp h
  obtain h | h := List.mem_append.mp h
  obtain h | h := List.mem_append.mp h
  · rcases List.mem_map.mp h with ⟨i, _, rfl⟩
    exact hlink i 0 0
  · rcases List.mem_map.mp h with ⟨j, _, rfl⟩
    exact hlink m j 1
  · rcases List.mem_map.mp h with ⟨i, _, rfl⟩
    rw [hlink (m - 1 - i) n 0, inv_id]
  · rcases List.mem_map.mp h with ⟨j, _, rfl⟩
    rw [hlink 0 (n - 1 - j) 1, inv_id]

theorem rectangle_vacuum_trace (m n : ℕ) :
    matTrace (rectangleHolonomy 0 m n) = 2 := by
  have hhol : rectangleHolonomy 0 m n = idMat2F5 := by
    simpa [rectangleHolonomy] using foldHolonomy_ids _ (rectangle_factors_vacuum m n)
  simp [matTrace, hhol, idMat2F5]

theorem rectangle_trace_not_area_decay :
    ¬ Filter.Tendsto (fun k : ℕ => (matTrace (rectangleHolonomy 0 k k) : ℝ))
      Filter.atTop (nhds 0) := by
  intro h
  have hconst : Filter.Tendsto (fun _ : ℕ => (2 : ℝ)) Filter.atTop (nhds 0) := by
    refine h.congr fun k => ?_
    simp [rectangle_vacuum_trace k k]
  have h2 : (2 : ℝ) = 0 :=
    tendsto_nhds_unique
      (show Filter.Tendsto (fun _ : ℕ => (2 : ℝ)) Filter.atTop (nhds (2 : ℝ)) from
        tendsto_const_nhds)
      hconst
  exact (by norm_num : (2 : ℝ) ≠ 0) h2

theorem sigmaModeMass_strict_succ (g : CartanFamily) (hg : isValidCompactSimple g) (k : ℕ) :
    sigmaModeMass g k < sigmaModeMass g (k + 1) := by
  rw [sigmaModeMass_succ]
  have hphi : (1 : ℝ) < phi := phi_bounds.1
  have hM : 0 < sigmaModeMass g k :=
    lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg k)
  nlinarith

theorem shell_masses_isolated (g : CartanFamily) (hg : isValidCompactSimple g) :
    sigmaModeMass g 0 = sigmaCasimirMassGap g ∧
      0 < sigmaModeMass g 0 ∧
      sigmaModeMass g 0 < sigmaModeMass g 1 := by
  refine ⟨?_, ?_, sigmaModeMass_strict_succ g hg 0⟩
  · simp [sigmaModeMass, pow_zero, one_mul]
  · exact lt_of_lt_of_le (sigmaCasimirMassGap_pos g hg) (sigmaModeMass_ge_gap g hg 0)

theorem boost_fixes_shell_carrier (N : ℕ) (γ β : ℝ) (s : LocalizedTower N) :
    (jointBoost N γ β s).global = s.global :=
  jointBoost_fixes_shells N γ β s

end PhysicsTree.Gauge
