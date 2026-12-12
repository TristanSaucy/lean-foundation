/-
  PhysicsTree/Gauge/PlaquetteIntegral.lean

  The integral over one plaquette. Each of the four links ranges over the
  binary icosahedral group `2I`, and the action is `Δ_YM` times the defect of
  the plaquette holonomy. The identity holonomy has defect `0`, so its
  Boltzmann weight is `1`.

  `∑ e^{-S} = 120³ (17 + 103 ψ²)` and
  `∑ χ e^{-S} = 120³ (34 + 466 ψ²)`.
  The normalized character is `(34 + 466 ψ²) / (17 + 103 ψ²)`.

  This is the sum over the four links of one plaquette. It is not a sum over
  every finitely supported connection of the infinite lattice.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import PhysicsTree.Gauge.PsiPartition

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic

theorem group2I_nodup : binaryIcosahedral2I.Nodup := by
  decide

def group2I : Finset Mat2F5 :=
  binaryIcosahedral2I.toFinset

theorem mem_group2I {M : Mat2F5} : M ∈ group2I ↔ M ∈ binaryIcosahedral2I := by
  simp [group2I, List.mem_toFinset]

theorem group2I_card : group2I.card = 120 := by
  rw [group2I, List.toFinset_card_of_nodup group2I_nodup]
  exact binary_icosahedral_2I_order_and_center.2.1

theorem id_mem_2I : idMat2F5 ∈ binaryIcosahedral2I := by
  decide

private theorem mul_closed_bool :
    (binaryIcosahedral2I.all fun a =>
      binaryIcosahedral2I.all fun b =>
        binaryIcosahedral2I.contains (mulMat2F5 a b)) = true := by
  native_decide

private theorem inv_closed_bool :
    (binaryIcosahedral2I.all fun a =>
      binaryIcosahedral2I.contains (invMat2F5 a)) = true := by
  native_decide

private theorem mul_inv_bool :
    (binaryIcosahedral2I.all fun a =>
      mulMat2F5 a (invMat2F5 a) == idMat2F5) = true := by
  native_decide

private theorem inv_mul_bool :
    (binaryIcosahedral2I.all fun a =>
      mulMat2F5 (invMat2F5 a) a == idMat2F5) = true := by
  native_decide

private theorem inv_inv_bool :
    (binaryIcosahedral2I.all fun a =>
      invMat2F5 (invMat2F5 a) == a) = true := by
  native_decide

private theorem mul_id_left_bool :
    (binaryIcosahedral2I.all fun a =>
      mulMat2F5 idMat2F5 a == a) = true := by
  native_decide

private theorem mul_assoc_bool :
    (binaryIcosahedral2I.all fun a =>
      binaryIcosahedral2I.all fun b =>
        binaryIcosahedral2I.all fun c =>
          mulMat2F5 (mulMat2F5 a b) c == mulMat2F5 a (mulMat2F5 b c)) = true := by
  native_decide

theorem mul_mem_2I {X Y : Mat2F5} (hX : X ∈ binaryIcosahedral2I) (hY : Y ∈ binaryIcosahedral2I) :
    mulMat2F5 X Y ∈ binaryIcosahedral2I := by
  have h := mul_closed_bool
  rw [List.all_eq_true] at h
  have hX' := h X hX
  rw [List.all_eq_true] at hX'
  have hcontains := hX' Y hY
  simpa [List.elem_iff] using hcontains

theorem inv_mem_2I {M : Mat2F5} (hM : M ∈ binaryIcosahedral2I) :
    invMat2F5 M ∈ binaryIcosahedral2I := by
  have h := inv_closed_bool
  rw [List.all_eq_true] at h
  simpa [List.elem_iff] using h M hM

theorem mul_inv_self_2I {M : Mat2F5} (hM : M ∈ binaryIcosahedral2I) :
    mulMat2F5 M (invMat2F5 M) = idMat2F5 := by
  have h := mul_inv_bool
  rw [List.all_eq_true] at h
  simpa [beq_iff_eq] using h M hM

theorem inv_mul_self_2I {M : Mat2F5} (hM : M ∈ binaryIcosahedral2I) :
    mulMat2F5 (invMat2F5 M) M = idMat2F5 := by
  have h := inv_mul_bool
  rw [List.all_eq_true] at h
  simpa [beq_iff_eq] using h M hM

theorem inv_inv_2I {M : Mat2F5} (hM : M ∈ binaryIcosahedral2I) :
    invMat2F5 (invMat2F5 M) = M := by
  have h := inv_inv_bool
  rw [List.all_eq_true] at h
  simpa [beq_iff_eq] using h M hM

theorem mul_id_left_2I {M : Mat2F5} (hM : M ∈ binaryIcosahedral2I) :
    mulMat2F5 idMat2F5 M = M := by
  have h := mul_id_left_bool
  rw [List.all_eq_true] at h
  simpa [beq_iff_eq] using h M hM

theorem mul_assoc_2I (a b c : Mat2F5)
    (ha : a ∈ binaryIcosahedral2I) (hb : b ∈ binaryIcosahedral2I) (hc : c ∈ binaryIcosahedral2I) :
    mulMat2F5 (mulMat2F5 a b) c = mulMat2F5 a (mulMat2F5 b c) := by
  have h := mul_assoc_bool
  rw [List.all_eq_true] at h
  have ha' := h a ha
  rw [List.all_eq_true] at ha'
  have hb' := ha' b hb
  rw [List.all_eq_true] at hb'
  simpa [beq_iff_eq] using hb' c hc

def plaquetteLinkHol (u1 u2 u3 u4 : Mat2F5) : Mat2F5 :=
  mulMat2F5 (mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u3)) (invMat2F5 u4)

theorem prefix_mem_2I {u1 u2 u3 : Mat2F5}
    (h1 : u1 ∈ binaryIcosahedral2I) (h2 : u2 ∈ binaryIcosahedral2I)
    (h3 : u3 ∈ binaryIcosahedral2I) :
    mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u3) ∈ binaryIcosahedral2I :=
  mul_mem_2I (mul_mem_2I h1 h2) (inv_mem_2I h3)

theorem transport_left_inv {P u : Mat2F5}
    (hP : P ∈ binaryIcosahedral2I) (hu : u ∈ binaryIcosahedral2I) :
    invMat2F5 (mulMat2F5 (invMat2F5 P) (mulMat2F5 P (invMat2F5 u))) = u := by
  have hPu : invMat2F5 u ∈ binaryIcosahedral2I := inv_mem_2I hu
  have hPP : mulMat2F5 (invMat2F5 P) P = idMat2F5 := inv_mul_self_2I hP
  have hassoc :=
    (mul_assoc_2I (invMat2F5 P) P (invMat2F5 u) (inv_mem_2I hP) hP hPu).symm
  rw [hassoc, hPP, mul_id_left_2I hPu, inv_inv_2I hu]

theorem transport_right_inv {P h : Mat2F5}
    (hP : P ∈ binaryIcosahedral2I) (hh : h ∈ binaryIcosahedral2I) :
    mulMat2F5 P (invMat2F5 (invMat2F5 (mulMat2F5 (invMat2F5 P) h))) = h := by
  have hQ : mulMat2F5 (invMat2F5 P) h ∈ binaryIcosahedral2I :=
    mul_mem_2I (inv_mem_2I hP) hh
  rw [inv_inv_2I hQ]
  have hassoc :=
    (mul_assoc_2I P (invMat2F5 P) h hP (inv_mem_2I hP) hh).symm
  rw [hassoc, mul_inv_self_2I hP, mul_id_left_2I hh]

theorem sum_transport (P : Mat2F5) (hP : P ∈ binaryIcosahedral2I) (F : Mat2F5 → ℝ) :
    ∑ u ∈ group2I, F (mulMat2F5 P (invMat2F5 u)) = ∑ h ∈ group2I, F h := by
  refine Finset.sum_nbij'
    (fun u => mulMat2F5 P (invMat2F5 u))
    (fun h => invMat2F5 (mulMat2F5 (invMat2F5 P) h)) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    exact mem_group2I.mpr (mul_mem_2I hP (inv_mem_2I (mem_group2I.mp hu)))
  · intro h hh
    exact mem_group2I.mpr
      (inv_mem_2I (mul_mem_2I (inv_mem_2I hP) (mem_group2I.mp hh)))
  · intro u hu
    exact transport_left_inv hP (mem_group2I.mp hu)
  · intro h hh
    exact transport_right_inv hP (mem_group2I.mp hh)
  · intro _ _
    rfl

theorem sum_holonomy_eq (F : Mat2F5 → ℝ) :
    (∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
        F (plaquetteLinkHol u1 u2 u3 u4)) =
      (group2I.card : ℝ) ^ 3 * ∑ M ∈ group2I, F M := by
  have hinner : ∀ u1 ∈ group2I, ∀ u2 ∈ group2I, ∀ u3 ∈ group2I,
      ∑ u4 ∈ group2I, F (plaquetteLinkHol u1 u2 u3 u4) = ∑ M ∈ group2I, F M := by
    intro u1 hu1 u2 hu2 u3 hu3
    have h1 := mem_group2I.mp hu1
    have h2 := mem_group2I.mp hu2
    have h3 := mem_group2I.mp hu3
    simpa [plaquetteLinkHol] using
      sum_transport (mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u3)) (prefix_mem_2I h1 h2 h3) F
  have hconst :
      (∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
          F (plaquetteLinkHol u1 u2 u3 u4)) =
        ∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, (∑ M ∈ group2I, F M) := by
    refine Finset.sum_congr rfl fun u1 hu1 => ?_
    refine Finset.sum_congr rfl fun u2 hu2 => ?_
    refine Finset.sum_congr rfl fun u3 hu3 => ?_
    exact hinner u1 hu1 u2 hu2 u3 hu3
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_const, nsmul_eq_mul, group2I_card]
  ring

noncomputable def plaquetteBoltzmann (M : Mat2F5) : ℝ :=
  Real.exp (-(plaquetteDefect (matTrace M)) * sigmaLatticeMassGap)

theorem plaquetteBoltzmann_if (M : Mat2F5) :
    plaquetteBoltzmann M = if matTrace M = 2 then 1 else psi ^ 2 := by
  unfold plaquetteBoltzmann
  by_cases h : matTrace M = 2
  · simp [h, plaquetteDefect, Real.exp_zero]
  · simp [h, plaquetteDefect]
    have htrans := ym_sigma_lattice_transfer_mass_gap.2.2.2.1 1
    simpa using htrans.symm

theorem identity_boltzmann : plaquetteBoltzmann idMat2F5 = 1 := by
  simp [plaquetteBoltzmann_if, matTrace, idMat2F5]

private theorem trace_two_countP :
    binaryIcosahedral2I.countP (fun M => matTrace M = 2) = 17 := by
  native_decide

private def natTraceSum (L : List Mat2F5) : ℕ :=
  (L.map (fun M => M.a + M.d)).sum

private theorem trace_list_sum : natTraceSum binaryIcosahedral2I = 500 := by
  unfold natTraceSum
  native_decide

theorem card_trace_two : (group2I.filter (fun M => matTrace M = 2)).card = 17 := by
  rw [group2I, group2I_nodup.card_eq_countP (P := fun M => matTrace M = 2)]
  exact trace_two_countP

private theorem toFinset_sum_trace (L : List Mat2F5) (hL : L.Nodup) :
    ∑ M ∈ L.toFinset, (matTrace M : ℝ) = (natTraceSum L : ℝ) := by
  induction L with
  | nil => simp [natTraceSum, matTrace]
  | cons hd tl ih =>
    rw [List.nodup_cons] at hL
    rw [List.toFinset_cons, Finset.sum_insert (by simpa [List.mem_toFinset] using hL.1),
      ih hL.2]
    have htr : (matTrace hd : ℝ) = (hd.a : ℝ) + hd.d := by
      simp [matTrace]
    rw [htr]
    simp only [natTraceSum, List.map_cons, List.sum_cons]
    push_cast
    ring

theorem trace_sum_group : ∑ M ∈ group2I, (matTrace M : ℝ) = 500 := by
  rw [group2I, toFinset_sum_trace binaryIcosahedral2I group2I_nodup, trace_list_sum]
  norm_num

theorem sum_boltzmann : ∑ M ∈ group2I, plaquetteBoltzmann M = 17 + 103 * psi ^ 2 := by
  simp_rw [plaquetteBoltzmann_if]
  rw [Finset.sum_ite]
  have hnot : (group2I.filter (fun M => ¬ matTrace M = 2)).card = 103 := by
    have hsplit :=
      Finset.card_filter_add_card_filter_not (s := group2I) (fun M => matTrace M = 2)
    rw [card_trace_two, group2I_card] at hsplit
    omega
  rw [Finset.sum_const, Finset.sum_const, card_trace_two, hnot, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem sum_character_boltzmann :
    ∑ M ∈ group2I, (matTrace M : ℝ) * plaquetteBoltzmann M = 34 + 466 * psi ^ 2 := by
  simp_rw [plaquetteBoltzmann_if, mul_ite, mul_one]
  rw [Finset.sum_ite]
  have hflat : ∑ M ∈ group2I.filter (fun M => matTrace M = 2), (matTrace M : ℝ) = 34 := by
    have hconst : ∑ M ∈ group2I.filter (fun M => matTrace M = 2), (matTrace M : ℝ) =
        ∑ M ∈ group2I.filter (fun M => matTrace M = 2), (2 : ℝ) := by
      refine Finset.sum_congr rfl fun M hM => ?_
      have htr : matTrace M = 2 := (Finset.mem_filter.mp hM).2
      simp [htr]
    rw [hconst, Finset.sum_const, card_trace_two, nsmul_eq_mul]
    norm_num
  have hrest : ∑ M ∈ group2I.filter (fun M => ¬ matTrace M = 2),
      (matTrace M : ℝ) * psi ^ 2 = 466 * psi ^ 2 := by
    rw [← Finset.sum_mul]
    have hsplit := Finset.sum_filter_add_sum_filter_not group2I
      (fun M => matTrace M = 2) (fun M => (matTrace M : ℝ))
    have htrace := trace_sum_group
    rw [← hsplit] at htrace
    have hcomp : ∑ M ∈ group2I.filter (fun M => ¬ matTrace M = 2), (matTrace M : ℝ) = 466 := by
      linarith [hflat]
    rw [hcomp]
  rw [hflat, hrest]

noncomputable def plaquettePartition : ℝ :=
  ∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
    plaquetteBoltzmann (plaquetteLinkHol u1 u2 u3 u4)

noncomputable def plaquetteCharacterIntegral : ℝ :=
  ∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
    (matTrace (plaquetteLinkHol u1 u2 u3 u4) : ℝ) *
      plaquetteBoltzmann (plaquetteLinkHol u1 u2 u3 u4)

theorem plaquettePartition_value :
    plaquettePartition = (120 : ℝ) ^ 3 * (17 + 103 * psi ^ 2) := by
  unfold plaquettePartition
  rw [sum_holonomy_eq, sum_boltzmann, group2I_card]
  ring

theorem plaquetteCharacterIntegral_value :
    plaquetteCharacterIntegral = (120 : ℝ) ^ 3 * (34 + 466 * psi ^ 2) := by
  unfold plaquetteCharacterIntegral
  rw [sum_holonomy_eq (fun M => (matTrace M : ℝ) * plaquetteBoltzmann M),
    sum_character_boltzmann, group2I_card]
  ring

theorem plaquette_wilson_expectation :
    plaquetteCharacterIntegral / plaquettePartition =
      (34 + 466 * psi ^ 2) / (17 + 103 * psi ^ 2) := by
  rw [plaquetteCharacterIntegral_value, plaquettePartition_value]
  have hψ : 0 < psi ^ 2 := by
    rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2
  have hden : 17 + 103 * psi ^ 2 ≠ 0 := by
    have hpos : 0 < 17 + 103 * psi ^ 2 := by nlinarith
    exact ne_of_gt hpos
  have hcard : (120 : ℝ) ^ 3 ≠ 0 := by norm_num
  field_simp

end PhysicsTree.Gauge
