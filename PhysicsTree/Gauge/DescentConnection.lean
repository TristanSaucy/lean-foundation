/-
  PhysicsTree/Gauge/DescentConnection.lean

  The way down from the continuum object. The substitution trace is the weight
  of fiber mode `0`, and that mode is `curvatureEnd`. Sending the fiber radius
  to `0` leaves the composite `ℝ⁴`, which exists because `4` is not Fibonacci:
  `4 = 3 + 1`. The spin cover `2I` uses that same fiber count. Parallel
  transport on the resulting base is a `2I` link, and its curvature is the
  face.

  The identity face is not the character-`2` sector, and its character is not
  the two-point of the operator that survived the fiber limit.

  The same kind of filling closes the golden ring: `φ² = φ + 1` writes a
  product back into `ℤ[φ]`, as `3 + 1` writes `4`. On the face, a `2I`-valued
  gauge multiplies the four links and conjugates the holonomy. A pure gauge,
  the transport `g(x)⁻¹ g(x+μ)`, has identity curvature. This file does not
  take a logarithm of a link.
-/

import PhysicsTree.Gauge.ContinuumConnection
import PhysicsTree.Gauge.ContinuumReduction
import PhysicsTree.Gauge.HolographicClosure
import PhysicsTree.Gauge.McKayGaugeClosure

namespace PhysicsTree.Gauge

open PhysicsTree.Analytic PhysicsTree.Core PhysicsTree.Spacetime

theorem zeckendorf_cover_of_missing_four :
    (∀ n : ℕ, fib n ≠ 4) ∧
      dimSpacetime = dimSpace + dimTime ∧
      zeckIndices dimSpacetime = [4, 2] :=
  ⟨four_not_fibonacci, spacetime_eq_space_add_time.2.2.2.1,
    spacetime_eq_space_add_time.2.2.2.2⟩

theorem spin_cover_uses_fiber :
    binaryIcosahedral2I.length = 2 * icosVertices.length * dimKaluzaKlein :=
  binary_icosahedral_eq_icoshell_cover

theorem surviving_operator_is_substitution_trace (t R : ℝ) {N : ℕ} :
    fiberModeEnd (N := N) t R 0 = curvatureEnd ∧
      phi + psi = fiberWeight t R 0 :=
  ⟨fiberModeEnd_zero t R, (trace_eq_golden_sum_and_fiber_weight t R).2⟩

theorem descent_base_is_composite_r4 :
    dimKaluzaKlein = dimSpacetime + fib 2 ∧
      dimSpacetime = dimSpace + dimTime ∧
      (∀ n : ℕ, fib n ≠ 4) :=
  ⟨fiber_reduction_isolates_r4.1, spacetime_eq_space_add_time.2.2.2.1,
    four_not_fibonacci⟩

theorem golden_boost_moves_coordinates_not_shells (N : ℕ) (s : LocalizedTower N)
    (k0 k1 k2 k3 : ℝ) :
    minkowskiSq (phi * (k0 - Real.sqrt (1 - psi ^ 2) * k3)) k1 k2
        (phi * (k3 - Real.sqrt (1 - psi ^ 2) * k0)) =
      minkowskiSq k0 k1 k2 k3 ∧
      (jointBoost N phi (Real.sqrt (1 - psi ^ 2)) s).global = s.global :=
  ⟨substitution_boost_preserves_minkowski k0 k1 k2 k3, golden_boost_fixes_shells N s⟩

theorem face_is_transport_curvature (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    plaquetteHolonomy c q μ μ = idMat2F5 ∧
      plaquetteHolonomy c q ν μ = invMat2F5 (plaquetteHolonomy c q μ ν) :=
  ⟨plaquette_face_identity c q μ, plaquette_face_inverse c q μ ν⟩

theorem flat_sector_is_not_identity_face :
    (∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
        if plaquetteLinkHol u1 u2 u3 u4 = idMat2F5 then (1 : ℝ) else 0) <
      (∑ u1 ∈ group2I, ∑ u2 ∈ group2I, ∑ u3 ∈ group2I, ∑ u4 ∈ group2I,
        if matTrace (plaquetteLinkHol u1 u2 u3 u4) = 2 then (1 : ℝ) else 0) := by
  rw [identity_assignment_count, flat_assignment_count]
  nlinarith

theorem identity_face_character_ne_surviving_two_point
    (g : CartanFamily) (hg : isValidCompactSimple g) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    ((plaquetteHolonomy 0 q μ ν).a : ℤ) + (plaquetteHolonomy 0 q μ ν).d = 2 ∧
      (2 : ℝ) ≠ sigmaTowerCurvatureTwoPoint g (1 / 2) :=
  ⟨plaquette_vacuum_character q μ ν, wilson_vacuum_coefficient_ne_profile g hg⟩

/-- `φ² = φ + 1` returns a product to the span of `1` and `φ`, as `3 + 1` returns `4`. -/
theorem golden_ring_closes_square :
    zphiMul phiZ phiZ = zphiAdd phiZ zphiOne ∧
      zphiAdd phiZ psiZ = zphiOne ∧
      zphiMul phiZ psiZ = ⟨-1, 0⟩ :=
  ⟨phiZ_sq, phiZ_add_psiZ, phiZ_mul_psiZ⟩

theorem shiftQ_comm (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    shiftQ (shiftQ q μ) ν = shiftQ (shiftQ q ν) μ := by
  funext ρ
  simp only [shiftQ]
  split_ifs <;> ring

/-- Left endpoint `g0`, right endpoint `g1`, original transport `u`. -/
def gaugeTransport (g0 g1 u : Mat2F5) : Mat2F5 :=
  mulMat2F5 (mulMat2F5 (invMat2F5 g0) u) g1

theorem gaugeTransport_mem {g0 g1 u : Mat2F5}
    (hg0 : g0 ∈ binaryIcosahedral2I) (hg1 : g1 ∈ binaryIcosahedral2I)
    (hu : u ∈ binaryIcosahedral2I) :
    gaugeTransport g0 g1 u ∈ binaryIcosahedral2I :=
  mul_mem_2I (mul_mem_2I (inv_mem_2I hg0) hu) hg1

theorem mul_inv_left_cancel {b c : Mat2F5}
    (hb : b ∈ binaryIcosahedral2I) (hc : c ∈ binaryIcosahedral2I) :
    mulMat2F5 b (mulMat2F5 (invMat2F5 b) c) = c := by
  have hib : invMat2F5 b ∈ binaryIcosahedral2I := inv_mem_2I hb
  rw [(mul_assoc_2I b (invMat2F5 b) c hb hib hc).symm, mul_inv_self_2I hb,
    mul_id_left_2I hc]

theorem reassoc_pair {a b c d : Mat2F5}
    (ha : a ∈ binaryIcosahedral2I) (hb : b ∈ binaryIcosahedral2I)
    (hc : c ∈ binaryIcosahedral2I) (hd : d ∈ binaryIcosahedral2I) :
    mulMat2F5 (mulMat2F5 a b) (mulMat2F5 c d) =
      mulMat2F5 (mulMat2F5 a (mulMat2F5 b c)) d := by
  have hbc : mulMat2F5 b c ∈ binaryIcosahedral2I := mul_mem_2I hb hc
  have hcd : mulMat2F5 c d ∈ binaryIcosahedral2I := mul_mem_2I hc hd
  rw [mul_assoc_2I a b (mulMat2F5 c d) ha hb hcd]
  have hmid :
      mulMat2F5 b (mulMat2F5 c d) = mulMat2F5 (mulMat2F5 b c) d :=
    (mul_assoc_2I b c d hb hc hd).symm
  rw [hmid]
  exact (mul_assoc_2I a (mulMat2F5 b c) d ha hbc hd).symm

theorem left_factor_through {g a b c d : Mat2F5}
    (hg : g ∈ binaryIcosahedral2I) (ha : a ∈ binaryIcosahedral2I)
    (hb : b ∈ binaryIcosahedral2I) (hc : c ∈ binaryIcosahedral2I)
    (hd : d ∈ binaryIcosahedral2I) :
    mulMat2F5 (mulMat2F5 (mulMat2F5 (mulMat2F5 g a) b) c) d =
      mulMat2F5 g (mulMat2F5 (mulMat2F5 (mulMat2F5 a b) c) d) := by
  have hga : mulMat2F5 g a ∈ binaryIcosahedral2I := mul_mem_2I hg ha
  have hab : mulMat2F5 a b ∈ binaryIcosahedral2I := mul_mem_2I ha hb
  have habc : mulMat2F5 (mulMat2F5 a b) c ∈ binaryIcosahedral2I := mul_mem_2I hab hc
  rw [mul_assoc_2I g a b hg ha hb]
  rw [mul_assoc_2I g (mulMat2F5 a b) c hg hab hc]
  exact mul_assoc_2I g (mulMat2F5 (mulMat2F5 a b) c) d hg habc hd

theorem inv_gaugeTransport {g0 g1 u : Mat2F5}
    (hg0 : g0 ∈ binaryIcosahedral2I) (hg1 : g1 ∈ binaryIcosahedral2I)
    (hu : u ∈ binaryIcosahedral2I) :
    invMat2F5 (gaugeTransport g0 g1 u) =
      mulMat2F5 (mulMat2F5 (invMat2F5 g1) (invMat2F5 u)) g0 := by
  unfold gaugeTransport
  have hi0 : invMat2F5 g0 ∈ binaryIcosahedral2I := inv_mem_2I hg0
  have hiu : mulMat2F5 (invMat2F5 g0) u ∈ binaryIcosahedral2I := mul_mem_2I hi0 hu
  rw [inv_mul_2I hiu hg1, inv_mul_2I hi0 hu, inv_inv_2I hg0]
  exact (mul_assoc_2I (invMat2F5 g1) (invMat2F5 u) g0
    (inv_mem_2I hg1) (inv_mem_2I hu) hg0).symm

theorem face_gauge_covariance
    {g0 gμ gν gμν u1 u2 u3 u4 : Mat2F5}
    (hg0 : g0 ∈ binaryIcosahedral2I) (hgμ : gμ ∈ binaryIcosahedral2I)
    (hgν : gν ∈ binaryIcosahedral2I) (hgμν : gμν ∈ binaryIcosahedral2I)
    (hu1 : u1 ∈ binaryIcosahedral2I) (hu2 : u2 ∈ binaryIcosahedral2I)
    (hu3 : u3 ∈ binaryIcosahedral2I) (hu4 : u4 ∈ binaryIcosahedral2I) :
    plaquetteLinkHol
        (gaugeTransport g0 gμ u1) (gaugeTransport gμ gμν u2)
        (gaugeTransport gν gμν u3) (gaugeTransport g0 gν u4) =
      mulMat2F5 (mulMat2F5 (invMat2F5 g0) (plaquetteLinkHol u1 u2 u3 u4)) g0 := by
  set t1 := gaugeTransport g0 gμ u1
  set t2 := gaugeTransport gμ gμν u2
  set t3 := gaugeTransport gν gμν u3
  set t4 := gaugeTransport g0 gν u4
  have hi0 : invMat2F5 g0 ∈ binaryIcosahedral2I := inv_mem_2I hg0
  have hiu1 : mulMat2F5 (invMat2F5 g0) u1 ∈ binaryIcosahedral2I := mul_mem_2I hi0 hu1
  have hiu2 : mulMat2F5 (invMat2F5 gμ) u2 ∈ binaryIcosahedral2I :=
    mul_mem_2I (inv_mem_2I hgμ) hu2
  have h12 : mulMat2F5 t1 t2 =
      mulMat2F5 (mulMat2F5 (mulMat2F5 (invMat2F5 g0) u1) u2) gμν := by
    have ht1 : t1 = mulMat2F5 (mulMat2F5 (invMat2F5 g0) u1) gμ := rfl
    have ht2 : t2 = mulMat2F5 (mulMat2F5 (invMat2F5 gμ) u2) gμν := rfl
    rw [ht1, ht2, reassoc_pair hiu1 hgμ hiu2 hgμν, mul_inv_left_cancel hgμ hu2]
  have h123 : mulMat2F5 (mulMat2F5 t1 t2) (invMat2F5 t3) =
      mulMat2F5
        (mulMat2F5 (mulMat2F5 (mulMat2F5 (invMat2F5 g0) u1) u2) (invMat2F5 u3)) gν := by
    have ha : mulMat2F5 (mulMat2F5 (invMat2F5 g0) u1) u2 ∈ binaryIcosahedral2I :=
      mul_mem_2I hiu1 hu2
    have hc : mulMat2F5 (invMat2F5 gμν) (invMat2F5 u3) ∈ binaryIcosahedral2I :=
      mul_mem_2I (inv_mem_2I hgμν) (inv_mem_2I hu3)
    rw [h12, inv_gaugeTransport hgν hgμν hu3, reassoc_pair ha hgμν hc hgν,
      mul_inv_left_cancel hgμν (inv_mem_2I hu3)]
  have h1234 :
      mulMat2F5 (mulMat2F5 (mulMat2F5 t1 t2) (invMat2F5 t3)) (invMat2F5 t4) =
        mulMat2F5
          (mulMat2F5
            (mulMat2F5
              (mulMat2F5 (mulMat2F5 (invMat2F5 g0) u1) u2) (invMat2F5 u3))
            (invMat2F5 u4)) g0 := by
    have ha :
        mulMat2F5 (mulMat2F5 (mulMat2F5 (invMat2F5 g0) u1) u2) (invMat2F5 u3) ∈
          binaryIcosahedral2I :=
      mul_mem_2I (mul_mem_2I hiu1 hu2) (inv_mem_2I hu3)
    have hc : mulMat2F5 (invMat2F5 gν) (invMat2F5 u4) ∈ binaryIcosahedral2I :=
      mul_mem_2I (inv_mem_2I hgν) (inv_mem_2I hu4)
    rw [h123, inv_gaugeTransport hg0 hgν hu4, reassoc_pair ha hgν hc hg0,
      mul_inv_left_cancel hgν (inv_mem_2I hu4)]
  rw [plaquetteLinkHol, plaquetteLinkHol, h1234,
    left_factor_through hi0 hu1 hu2 (inv_mem_2I hu3) (inv_mem_2I hu4)]

theorem identity_face_links :
    plaquetteLinkHol idMat2F5 idMat2F5 idMat2F5 idMat2F5 = idMat2F5 := by
  have hid : idMat2F5 ∈ binaryIcosahedral2I := id_mem_2I
  have hinv : invMat2F5 idMat2F5 = idMat2F5 := by
    have h := inv_mul_self_2I hid
    rwa [mul_id_right_2I (inv_mem_2I hid)] at h
  have h2 : mulMat2F5 idMat2F5 idMat2F5 ∈ binaryIcosahedral2I := mul_mem_2I hid hid
  have h3 : mulMat2F5 (mulMat2F5 idMat2F5 idMat2F5) idMat2F5 ∈ binaryIcosahedral2I :=
    mul_mem_2I h2 hid
  rw [plaquetteLinkHol, hinv, mul_id_right_2I h3, mul_id_right_2I h2, mul_id_right_2I hid]

theorem plaquetteHolonomy_eq_links (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    plaquetteHolonomy c q μ ν =
      plaquetteLinkHol (linkMatrix (c (q, μ))) (linkMatrix (c (shiftQ q μ, ν)))
        (linkMatrix (c (shiftQ q ν, μ))) (linkMatrix (c (q, ν))) := by
  unfold plaquetteHolonomy plaquetteLinkHol
  rfl

theorem connection_face_gauge_covariance
    (g : (Fin 4 → ℚ) → Mat2F5) (hg : ∀ x : Fin 4 → ℚ, g x ∈ binaryIcosahedral2I)
    (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    plaquetteLinkHol
        (gaugeTransport (g q) (g (shiftQ q μ)) (linkMatrix (c (q, μ))))
        (gaugeTransport (g (shiftQ q μ)) (g (shiftQ (shiftQ q μ) ν))
          (linkMatrix (c (shiftQ q μ, ν))))
        (gaugeTransport (g (shiftQ q ν)) (g (shiftQ (shiftQ q ν) μ))
          (linkMatrix (c (shiftQ q ν, μ))))
        (gaugeTransport (g q) (g (shiftQ q ν)) (linkMatrix (c (q, ν)))) =
      mulMat2F5 (mulMat2F5 (invMat2F5 (g q)) (plaquetteHolonomy c q μ ν)) (g q) := by
  have hcomm : g (shiftQ (shiftQ q ν) μ) = g (shiftQ (shiftQ q μ) ν) :=
    congrArg g (shiftQ_comm q ν μ)
  rw [hcomm, plaquetteHolonomy_eq_links]
  exact face_gauge_covariance (hg q) (hg (shiftQ q μ)) (hg (shiftQ q ν))
    (hg (shiftQ (shiftQ q μ) ν))
    (linkMatrix_mem_2I (c (q, μ)))
    (linkMatrix_mem_2I (c (shiftQ q μ, ν)))
    (linkMatrix_mem_2I (c (shiftQ q ν, μ)))
    (linkMatrix_mem_2I (c (q, ν)))

theorem pure_gauge_face_is_identity
    (g : (Fin 4 → ℚ) → Mat2F5) (hg : ∀ x : Fin 4 → ℚ, g x ∈ binaryIcosahedral2I)
    (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    plaquetteLinkHol
        (gaugeTransport (g q) (g (shiftQ q μ)) idMat2F5)
        (gaugeTransport (g (shiftQ q μ)) (g (shiftQ (shiftQ q μ) ν)) idMat2F5)
        (gaugeTransport (g (shiftQ q ν)) (g (shiftQ (shiftQ q ν) μ)) idMat2F5)
        (gaugeTransport (g q) (g (shiftQ q ν)) idMat2F5) =
      idMat2F5 := by
  have hcomm : g (shiftQ (shiftQ q ν) μ) = g (shiftQ (shiftQ q μ) ν) :=
    congrArg g (shiftQ_comm q ν μ)
  rw [hcomm]
  rw [face_gauge_covariance (hg q) (hg (shiftQ q μ)) (hg (shiftQ q ν))
      (hg (shiftQ (shiftQ q μ) ν)) id_mem_2I id_mem_2I id_mem_2I id_mem_2I,
    identity_face_links, mul_id_right_2I (inv_mem_2I (hg q)), inv_mul_self_2I (hg q)]

end PhysicsTree.Gauge
