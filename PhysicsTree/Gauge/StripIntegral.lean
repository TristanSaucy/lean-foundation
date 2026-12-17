/-
  PhysicsTree/Gauge/StripIntegral.lean

  The one-plaquette weights are a probability measure. Exactly `17 · 120³`
  assignments have action `0`, against `120³` whose holonomy is the identity.
  Disjoint plaquettes multiply, and the character of each one stays the
  one-plaquette ratio.

  A strip of `n` plaquettes shares its vertical links. The plaquette holonomies
  stay independent: the partition sum is `120^(2n+1) (17 + 103 ψ²)^n`, the
  probability that every plaquette is flat is `(17 / (17 + 103 ψ²))^n`, and the
  character of the first plaquette stays the one-plaquette ratio.
-/

import Mathlib.Algebra.BigOperators.Fin
import PhysicsTree.Gauge.PlaquetteIntegral

namespace PhysicsTree.Gauge

open PhysicsTree.Core PhysicsTree.Analytic Fintype

theorem plaquetteBoltzmann_pos (M : Mat2F5) : 0 < plaquetteBoltzmann M := by
  rw [plaquetteBoltzmann_if]
  split_ifs with h
  · norm_num
  · rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2

theorem plaquettePartition_pos : 0 < plaquettePartition := by
  rw [plaquettePartition_value]
  have hψ : 0 < psi ^ 2 := by
    rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2
  have hW : 0 < 17 + 103 * psi ^ 2 := by nlinarith
  have hcard : (0 : ℝ) < (120 : ℝ) ^ 3 := by norm_num
  exact mul_pos hcard hW

theorem normalized_weights_sum_to_one :
    plaquettePartition / plaquettePartition = 1 := by
  rw [plaquettePartition_value]
  have hψ : 0 < psi ^ 2 := by
    rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2
  have hpos : 0 < (120 : ℝ) ^ 3 * (17 + 103 * psi ^ 2) := by nlinarith
  exact div_self (ne_of_gt hpos)

theorem normalized_weight_pos (M : Mat2F5) : 0 < plaquetteBoltzmann M :=
  plaquetteBoltzmann_pos M

theorem mul_id_right_2I {M : Mat2F5} (hM : M ∈ binaryIcosahedral2I) :
    mulMat2F5 M idMat2F5 = M := by
  have h := mul_assoc_2I M (invMat2F5 M) M hM (inv_mem_2I hM) hM
  rw [mul_inv_self_2I hM, inv_mul_self_2I hM, mul_id_left_2I hM] at h
  exact h.symm

theorem hol_eq_id_iff {u1 u2 u3 u4 : Mat2F5}
    (h1 : u1 ∈ binaryIcosahedral2I) (h2 : u2 ∈ binaryIcosahedral2I)
    (h3 : u3 ∈ binaryIcosahedral2I) (h4 : u4 ∈ binaryIcosahedral2I) :
    plaquetteLinkHol u1 u2 u3 u4 = idMat2F5 ↔
      u4 = mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u3) := by
  set P := mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u3)
  have hP : P ∈ binaryIcosahedral2I := prefix_mem_2I h1 h2 h3
  constructor
  · intro h
    have hmul : mulMat2F5 P (invMat2F5 u4) = idMat2F5 := by
      simpa [plaquetteLinkHol] using h
    have hPu : invMat2F5 u4 ∈ binaryIcosahedral2I := inv_mem_2I h4
    have hassoc :=
      (mul_assoc_2I (invMat2F5 P) P (invMat2F5 u4) (inv_mem_2I hP) hP hPu).symm
    have hcancel : invMat2F5 u4 = invMat2F5 P := by
      have hleft := congrArg (fun X => mulMat2F5 (invMat2F5 P) X) hmul
      rw [hassoc, inv_mul_self_2I hP, mul_id_left_2I hPu, mul_id_right_2I (inv_mem_2I hP)] at hleft
      exact hleft
    rw [← inv_inv_2I h4, hcancel, inv_inv_2I hP]
  · intro h
    simpa [plaquetteLinkHol, h] using mul_inv_self_2I hP

theorem identity_assignment_count :
    (∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
        if plaquetteLinkHol u1 u2 u3 u4 = idMat2F5 then (1 : ℝ) else 0) =
      (120 : ℝ) ^ 3 := by
  have hinner : ∀ u1 ∈ group2I, ∀ u2 ∈ group2I, ∀ u3 ∈ group2I,
      ∑ u4 ∈ group2I, (if plaquetteLinkHol u1 u2 u3 u4 = idMat2F5 then (1 : ℝ) else 0) = 1 := by
    intro u1 hu1 u2 hu2 u3 hu3
    let P := mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u3)
    have h1 := mem_group2I.mp hu1
    have h2 := mem_group2I.mp hu2
    have h3 := mem_group2I.mp hu3
    have hP : P ∈ group2I := mem_group2I.mpr (prefix_mem_2I h1 h2 h3)
    have hsum : ∑ u4 ∈ group2I, (if u4 = P then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq' group2I P (fun _ => (1 : ℝ))]
      simp [hP]
    have hpoint : ∀ u4, u4 ∈ group2I →
        (if plaquetteLinkHol u1 u2 u3 u4 = idMat2F5 then (1 : ℝ) else 0) =
          (if u4 = P then (1 : ℝ) else 0) := by
      intro u4 hu4
      have hiff := hol_eq_id_iff h1 h2 h3 (mem_group2I.mp hu4)
      by_cases h : plaquetteLinkHol u1 u2 u3 u4 = idMat2F5
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
    rw [Finset.sum_congr rfl hpoint, hsum]
  have hconst :
      (∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
          if plaquetteLinkHol u1 u2 u3 u4 = idMat2F5 then (1 : ℝ) else 0) =
        ∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun u1 hu1 => ?_
    refine Finset.sum_congr rfl fun u2 hu2 => ?_
    refine Finset.sum_congr rfl fun u3 hu3 => ?_
    exact hinner u1 hu1 u2 hu2 u3 hu3
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_const, nsmul_eq_mul, group2I_card]
  ring

theorem flat_assignment_count :
    (∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
        if matTrace (plaquetteLinkHol u1 u2 u3 u4) = 2 then (1 : ℝ) else 0) =
      (17 : ℝ) * (120 : ℝ) ^ 3 := by
  have hsum := sum_holonomy_eq fun M => if matTrace M = 2 then (1 : ℝ) else 0
  have hfilter : ∑ M ∈ group2I, (if matTrace M = 2 then (1 : ℝ) else 0) = 17 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_trace_two,
      nsmul_eq_mul]
    norm_num
  rw [hsum, hfilter, group2I_card]
  ring

theorem flat_sector_larger :
    (17 : ℝ) * (120 : ℝ) ^ 3 > (120 : ℝ) ^ 3 := by
  norm_num

private theorem psi_sq_unit_strip : 0 < psi ^ 2 ∧ psi ^ 2 < 1 := by
  constructor
  · rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2
  · rw [psi_strict_contraction.2.2.1]
    exact psi_strict_contraction.2.2.2

theorem wilson_expectation_bounds :
    2 * psi ^ 2 < plaquetteCharacterIntegral / plaquettePartition ∧
      (2 : ℝ) < plaquetteCharacterIntegral / plaquettePartition ∧
      plaquetteCharacterIntegral / plaquettePartition < (500 : ℝ) / 120 := by
  rw [plaquette_wilson_expectation]
  have hx := psi_sq_unit_strip
  have hden : 0 < 17 + 103 * psi ^ 2 := by nlinarith
  have habove2 : (2 : ℝ) * (17 + 103 * psi ^ 2) < 34 + 466 * psi ^ 2 := by
    nlinarith
  have hx2 : psi ^ 2 * psi ^ 2 < psi ^ 2 := by nlinarith
  have haboveψ : (2 * psi ^ 2) * (17 + 103 * psi ^ 2) < 34 + 466 * psi ^ 2 := by
    nlinarith
  have hbelow : (34 + 466 * psi ^ 2) * 120 < 500 * (17 + 103 * psi ^ 2) := by
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    exact haboveψ
  · rw [lt_div_iff₀ hden]
    exact habove2
  · rw [div_lt_iff₀ hden]
    linarith

def linkQuad : Finset (Mat2F5 × Mat2F5 × Mat2F5 × Mat2F5) :=
  group2I.product (group2I.product (group2I.product group2I))

def quadHol (q : Mat2F5 × Mat2F5 × Mat2F5 × Mat2F5) : Mat2F5 :=
  plaquetteLinkHol q.1 q.2.1 q.2.2.1 q.2.2.2

noncomputable def quadWeight (q : Mat2F5 × Mat2F5 × Mat2F5 × Mat2F5) : ℝ :=
  plaquetteBoltzmann (quadHol q)

noncomputable def quadCharacter (q : Mat2F5 × Mat2F5 × Mat2F5 × Mat2F5) : ℝ :=
  (matTrace (quadHol q) : ℝ) * quadWeight q

theorem sum_quad_weight :
    ∑ q ∈ linkQuad, quadWeight q = plaquettePartition := by
  simp [linkQuad, quadWeight, quadHol, plaquettePartition, Finset.sum_product]

theorem sum_quad_character :
    ∑ q ∈ linkQuad, quadCharacter q = plaquetteCharacterIntegral := by
  simp [linkQuad, quadCharacter, quadWeight, quadHol, plaquetteCharacterIntegral, Finset.sum_product]

noncomputable def disjointPartition (n : ℕ) : ℝ :=
  ∑ p ∈ piFinset (fun _ : Fin n => linkQuad), ∏ i, quadWeight (p i)

theorem disjointPartition_pow (n : ℕ) :
    disjointPartition n = plaquettePartition ^ n := by
  unfold disjointPartition
  rw [← sum_quad_weight]
  exact (Finset.sum_pow' linkQuad quadWeight n).symm

noncomputable def disjointCharacter (n : ℕ) : ℝ :=
  ∑ p ∈ piFinset (fun _ : Fin (n + 1) => linkQuad),
    (matTrace (quadHol (p 0)) : ℝ) * ∏ i, quadWeight (p i)

theorem disjointCharacter_factors (n : ℕ) :
    disjointCharacter n = plaquetteCharacterIntegral * plaquettePartition ^ n := by
  let f : Fin (n + 1) → (Mat2F5 × Mat2F5 × Mat2F5 × Mat2F5) → ℝ :=
    fun i q => if i = 0 then quadCharacter q else quadWeight q
  have hprod := Finset.prod_univ_sum (fun _ : Fin (n + 1) => linkQuad) f
  have hterm : ∀ i, ∑ q ∈ linkQuad, f i q =
      if i = 0 then plaquetteCharacterIntegral else plaquettePartition := by
    intro i
    by_cases hi : i = 0
    · simp [f, hi, sum_quad_character]
    · simp [f, hi, sum_quad_weight]
  have hmem : (0 : Fin (n + 1)) ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ _
  have hleft : ∏ i : Fin (n + 1), ∑ q ∈ linkQuad, f i q =
      plaquetteCharacterIntegral * plaquettePartition ^ n := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ∑ q ∈ linkQuad, f i q) hmem]
    rw [hterm 0, if_pos rfl]
    have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin (n + 1)), ∑ q ∈ linkQuad, f i q =
        plaquettePartition ^ n := by
      have hcard : (Finset.univ.erase (0 : Fin (n + 1))).card = n := by
        rw [Finset.card_erase_of_mem hmem, Finset.card_univ, Fintype.card_fin]
        omega
      have hpow := Finset.prod_eq_pow_card
        (s := Finset.univ.erase (0 : Fin (n + 1)))
        (f := fun i => ∑ q ∈ linkQuad, f i q)
        (b := plaquettePartition)
        (fun i hi => by
          rw [hterm i, if_neg (Finset.ne_of_mem_erase hi)])
      rw [hcard] at hpow
      exact hpow
    rw [hrest]
  have hright : ∑ p ∈ piFinset (fun _ : Fin (n + 1) => linkQuad), ∏ i, f i (p i) =
      disjointCharacter n := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.prod_univ_succ (fun i => f i (p i))]
    simp [f, quadCharacter, Fin.succ_ne_zero]
    rw [mul_assoc]
    congr 1
    rw [← Fin.prod_univ_succ (fun i => quadWeight (p i))]
  rw [← hprod, hleft] at hright
  exact hright.symm

theorem disjoint_character_ratio (n : ℕ) :
    disjointCharacter n / disjointPartition (n + 1) =
      plaquetteCharacterIntegral / plaquettePartition := by
  rw [disjointCharacter_factors, disjointPartition_pow, plaquetteCharacterIntegral_value,
    plaquettePartition_value]
  have hψ : 0 < psi ^ 2 := by
    rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2
  have hW : (17 + 103 * psi ^ 2) ≠ 0 := ne_of_gt (by nlinarith)
  have h120 : ((120 : ℝ) ^ 3) ≠ 0 := by norm_num
  field_simp [hW, h120]
  ring

theorem sum_over_three (u1 : Mat2F5) (hu1 : u1 ∈ binaryIcosahedral2I) (F : Mat2F5 → ℝ) :
    ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
        F (plaquetteLinkHol u1 u2 u3 u4) =
      (group2I.card : ℝ) ^ 2 * ∑ M ∈ group2I, F M := by
  have hinner : ∀ u2 ∈ group2I, ∀ u3 ∈ group2I,
      ∑ u4 ∈ group2I, F (plaquetteLinkHol u1 u2 u3 u4) = ∑ M ∈ group2I, F M := by
    intro u2 hu2 u3 hu3
    have hP := prefix_mem_2I hu1 (mem_group2I.mp hu2) (mem_group2I.mp hu3)
    simpa [plaquetteLinkHol] using sum_transport _ hP F
  have hconst :
      (∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
          F (plaquetteLinkHol u1 u2 u3 u4)) =
        ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, (∑ M ∈ group2I, F M) := by
    refine Finset.sum_congr rfl fun u2 hu2 => ?_
    refine Finset.sum_congr rfl fun u3 hu3 => ?_
    exact hinner u2 hu2 u3 hu3
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
  ring

theorem sum_v_then_t (u1 : Mat2F5) (hu1 : u1 ∈ binaryIcosahedral2I) (F : Mat2F5 → ℝ) :
    ∑ v ∈ group2I, ∑ t ∈ group2I, ∑ b ∈ group2I,
        F (plaquetteLinkHol u1 t v b) =
      (group2I.card : ℝ) ^ 2 * ∑ M ∈ group2I, F M := by
  have hinner : ∀ v ∈ group2I, ∀ t ∈ group2I,
      ∑ b ∈ group2I, F (plaquetteLinkHol u1 t v b) = ∑ M ∈ group2I, F M := by
    intro v hv t ht
    have hP := prefix_mem_2I hu1 (mem_group2I.mp ht) (mem_group2I.mp hv)
    simpa [plaquetteLinkHol] using sum_transport _ hP F
  have hconst :
      (∑ v ∈ group2I, ∑ t ∈ group2I, ∑ b ∈ group2I, F (plaquetteLinkHol u1 t v b)) =
        ∑ v ∈ group2I, ∑ t ∈ group2I, (∑ M ∈ group2I, F M) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    refine Finset.sum_congr rfl fun t ht => ?_
    exact hinner v hv t ht
  rw [hconst, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
  ring

def appendLink {n : ℕ} (p : Fin n → Mat2F5) (x : Mat2F5) : Fin (n + 1) → Mat2F5 :=
  fun i => if h : (i : ℕ) < n then p ⟨(i : ℕ), h⟩ else x

theorem appendLink_castSucc {n : ℕ} (p : Fin n → Mat2F5) (x : Mat2F5) (j : Fin n) :
    appendLink p x j.castSucc = p j := by
  have hj : (j.castSucc : ℕ) < n := j.isLt
  simp [appendLink, hj]

theorem appendLink_last {n : ℕ} (p : Fin n → Mat2F5) (x : Mat2F5) :
    appendLink p x (Fin.last n) = x := by
  simp [appendLink, Fin.val_last]

theorem appendLink_recover {n : ℕ} (f : Fin (n + 1) → Mat2F5) :
    appendLink (fun j => f j.castSucc) (f (Fin.last n)) = f := by
  funext i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, hj⟩ | hj
  · rw [hj, appendLink_castSucc]
  · rw [hj, appendLink_last]

theorem sum_pi_snoc {n : ℕ} (g : (Fin n → Mat2F5) → Mat2F5 → ℝ) :
    ∑ f ∈ piFinset (fun _ : Fin (n + 1) => group2I),
        g (fun j => f j.castSucc) (f (Fin.last n)) =
      ∑ p ∈ piFinset (fun _ : Fin n => group2I), ∑ a ∈ group2I, g p a := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij'
      (fun f => (fun j => f j.castSucc, f (Fin.last n)))
      (fun q => appendLink q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    refine Finset.mem_product.mpr ?_
    exact ⟨mem_piFinset.mpr fun j => mem_piFinset.mp hf j.castSucc,
      mem_piFinset.mp hf (Fin.last n)⟩
  · intro q hq
    rw [Finset.mem_product] at hq
    rw [mem_piFinset]
    intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, hj⟩ | hj
    · rw [hj, appendLink_castSucc]
      exact mem_piFinset.mp hq.1 j
    · rw [hj, appendLink_last]
      exact hq.2
  · intro f _
    exact appendLink_recover f
  · intro q _
    apply Prod.ext
    · funext j
      exact appendLink_castSucc q.1 q.2 j
    · exact appendLink_last q.1 q.2
  · intro _ _
    rfl

noncomputable def stripFamily (n : ℕ) (f : Fin n → Mat2F5 → ℝ) : ℝ :=
  ∑ V ∈ piFinset (fun _ : Fin (n + 1) => group2I),
    ∑ T ∈ piFinset (fun _ : Fin n => group2I),
      ∑ B ∈ piFinset (fun _ : Fin n => group2I),
        ∏ k : Fin n, f k (plaquetteLinkHol (V k.castSucc) (T k) (V k.succ) (B k))

theorem strip_family_zero (f : Fin 0 → Mat2F5 → ℝ) :
    stripFamily 0 f = 120 := by
  simp [stripFamily, Fin.prod_univ_zero, Finset.sum_const, nsmul_eq_mul,
    card_piFinset_const, group2I_card]

theorem sum_append {n : ℕ} (Φ : (Fin (n + 1) → Mat2F5) → ℝ) :
    ∑ V ∈ piFinset (fun _ : Fin (n + 1) => group2I), Φ V =
      ∑ V0 ∈ piFinset (fun _ : Fin n => group2I), ∑ v ∈ group2I,
        Φ (appendLink V0 v) := by
  have h := sum_pi_snoc (fun V0 v => Φ (appendLink V0 v))
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [appendLink_recover]

theorem family_prod_append (n : ℕ) (f : Fin (n + 1) → Mat2F5 → ℝ)
    (V0 : Fin (n + 1) → Mat2F5) (v : Mat2F5)
    (T0 : Fin n → Mat2F5) (t : Mat2F5)
    (B0 : Fin n → Mat2F5) (b : Mat2F5) :
    (∏ k : Fin (n + 1), f k (plaquetteLinkHol
        ((appendLink V0 v) k.castSucc) ((appendLink T0 t) k)
        ((appendLink V0 v) k.succ) ((appendLink B0 b) k))) =
      (∏ j : Fin n, f j.castSucc (plaquetteLinkHol
          (V0 j.castSucc) (T0 j) (V0 j.succ) (B0 j))) *
        f (Fin.last n) (plaquetteLinkHol (V0 (Fin.last n)) t v b) := by
  rw [Fin.prod_univ_castSucc]
  refine congr_arg₂ (fun x y => x * y) ?_ ?_
  · refine Finset.prod_congr rfl fun j _ => ?_
    apply congrArg (f j.castSucc)
    rw [show appendLink V0 v (j.castSucc).succ = V0 j.succ by
      rw [Fin.succ_castSucc j]
      exact appendLink_castSucc V0 v j.succ]
    simp [appendLink_castSucc]
  · apply congrArg (f (Fin.last n))
    rw [show (Fin.last n).succ = Fin.last (n + 1) from Fin.succ_last n]
    simp [appendLink_castSucc, appendLink_last]

set_option maxRecDepth 4096 in
theorem stripFamily_step (n : ℕ) (f : Fin (n + 1) → Mat2F5 → ℝ) :
    stripFamily (n + 1) f =
      ((group2I.card : ℝ) ^ 2 * ∑ M ∈ group2I, f (Fin.last n) M) *
        stripFamily n (fun j => f j.castSucc) := by
  unfold stripFamily
  rw [sum_append]
  have hTB : ∀ V : Fin (n + 2) → Mat2F5,
      (∑ T ∈ piFinset (fun _ : Fin (n + 1) => group2I),
          ∑ B ∈ piFinset (fun _ : Fin (n + 1) => group2I),
            ∏ k : Fin (n + 1), f k (plaquetteLinkHol (V k.castSucc) (T k)
              (V k.succ) (B k))) =
        ∑ T0 ∈ piFinset (fun _ : Fin n => group2I), ∑ t ∈ group2I,
          ∑ B0 ∈ piFinset (fun _ : Fin n => group2I), ∑ b ∈ group2I,
            ∏ k : Fin (n + 1), f k (plaquetteLinkHol (V k.castSucc)
              ((appendLink T0 t) k) (V k.succ) ((appendLink B0 b) k)) := by
    intro V
    rw [sum_append]
    refine Finset.sum_congr rfl fun _ _ => ?_
    refine Finset.sum_congr rfl fun _ _ => ?_
    exact sum_append _
  simp_rw [hTB, family_prod_append, ← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [← Finset.mul_sum]
  have hlast : ∀ V0 ∈ piFinset (fun _ : Fin (n + 1) => group2I),
      ∑ v ∈ group2I, ∑ t ∈ group2I, ∑ b ∈ group2I,
          f (Fin.last n) (plaquetteLinkHol (V0 (Fin.last n)) t v b) =
        (group2I.card : ℝ) ^ 2 * ∑ M ∈ group2I, f (Fin.last n) M := by
    intro V0 hV
    exact sum_v_then_t (V0 (Fin.last n)) (mem_piFinset.mp hV (Fin.last n))
      (f (Fin.last n))
  have hrew :
      (∑ V0 ∈ piFinset (fun _ : Fin (n + 1) => group2I),
        (∑ T0 ∈ piFinset (fun _ : Fin n => group2I),
          ∑ B0 ∈ piFinset (fun _ : Fin n => group2I),
            ∏ j : Fin n, f j.castSucc (plaquetteLinkHol (V0 j.castSucc) (T0 j)
              (V0 j.succ) (B0 j))) *
          ∑ v ∈ group2I, ∑ t ∈ group2I, ∑ b ∈ group2I,
            f (Fin.last n) (plaquetteLinkHol (V0 (Fin.last n)) t v b)) =
      ∑ V0 ∈ piFinset (fun _ : Fin (n + 1) => group2I),
        (∑ T0 ∈ piFinset (fun _ : Fin n => group2I),
          ∑ B0 ∈ piFinset (fun _ : Fin n => group2I),
            ∏ j : Fin n, f j.castSucc (plaquetteLinkHol (V0 j.castSucc) (T0 j)
              (V0 j.succ) (B0 j))) *
          ((group2I.card : ℝ) ^ 2 * ∑ M ∈ group2I, f (Fin.last n) M) := by
    refine Finset.sum_congr (M := ℝ) rfl fun V0 hV0 => ?_
    rw [hlast V0 hV0]
  rw [hrew, ← Finset.sum_mul, mul_comm]

theorem strip_family (n : ℕ) (f : Fin n → Mat2F5 → ℝ) :
    stripFamily n f =
      (120 : ℝ) ^ (2 * n + 1) * ∏ k : Fin n, ∑ M ∈ group2I, f k M := by
  induction n with
  | zero =>
    simpa [Fin.prod_univ_zero] using strip_family_zero f
  | succ n ih =>
    rw [stripFamily_step, ih, group2I_card, Fin.prod_univ_castSucc]
    ring

noncomputable def stripPartition (n : ℕ) : ℝ :=
  stripFamily n fun _ => plaquetteBoltzmann

noncomputable def stripFlatMass (n : ℕ) : ℝ :=
  stripFamily n fun _ M => if matTrace M = 2 then (1 : ℝ) else 0

theorem stripPartition_value (n : ℕ) :
    stripPartition n = (120 : ℝ) ^ (2 * n + 1) * (17 + 103 * psi ^ 2) ^ n := by
  unfold stripPartition
  rw [strip_family, Finset.prod_congr rfl (fun k _ => sum_boltzmann),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem stripFlatMass_value (n : ℕ) :
    stripFlatMass n = (120 : ℝ) ^ (2 * n + 1) * (17 : ℝ) ^ n := by
  unfold stripFlatMass
  rw [strip_family]
  have hsum : ∀ _ : Fin n, ∑ M ∈ group2I, (if matTrace M = 2 then (1 : ℝ) else 0) = 17 := by
    intro _
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_trace_two,
      nsmul_eq_mul]
    norm_num
  rw [Finset.prod_congr rfl (fun k hk => hsum k), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem strip_flat_probability (n : ℕ) :
    stripFlatMass n / stripPartition n = (17 / (17 + 103 * psi ^ 2)) ^ n := by
  rw [stripFlatMass_value, stripPartition_value, mul_div_mul_left _ _ _, div_pow]
  exact pow_ne_zero _ (by norm_num : (120 : ℝ) ≠ 0)

theorem strip_first_character (n : ℕ) :
    stripFamily (n + 1) (fun k M =>
        if k = 0 then (matTrace M : ℝ) * plaquetteBoltzmann M else plaquetteBoltzmann M) /
      stripPartition (n + 1) =
      plaquetteCharacterIntegral / plaquettePartition := by
  rw [strip_family, stripPartition_value, plaquetteCharacterIntegral_value, plaquettePartition_value]
  have h0 : ∑ M ∈ group2I, (if (0 : Fin (n + 1)) = 0 then
      (matTrace M : ℝ) * plaquetteBoltzmann M else plaquetteBoltzmann M) =
      34 + 466 * psi ^ 2 := by
    simp [sum_character_boltzmann]
  have htail : ∏ i : Fin n, ∑ M ∈ group2I,
      (if i.succ = 0 then (matTrace M : ℝ) * plaquetteBoltzmann M else plaquetteBoltzmann M) =
      (17 + 103 * psi ^ 2) ^ n := by
    have hstep : ∀ i : Fin n, ∑ M ∈ group2I,
        (if i.succ = 0 then (matTrace M : ℝ) * plaquetteBoltzmann M else plaquetteBoltzmann M) =
        17 + 103 * psi ^ 2 := by
      intro i
      have hne : i.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero i
      simp [hne, sum_boltzmann]
    rw [Finset.prod_congr rfl (fun i hi => hstep i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [Fin.prod_univ_succ, h0, htail]
  have hψ : 0 < psi ^ 2 := by
    rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2
  have h120 : (120 : ℝ) ^ 3 ≠ 0 := by norm_num
  have hW : 17 + 103 * psi ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
  field_simp [h120, hW]
  ring

end PhysicsTree.Gauge

