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
  the transport `g(x)⁻¹ g(x+μ)`, has identity curvature. The six faces of a
  cube, carried back to one corner, multiply to the identity. A face is the
  identity exactly when the two paths around it agree. Opposite edges that
  carry the same value make the face their commutator. The boundary of two
  adjacent faces is the far face, carried back along the near edge, times the
  near face. A strip of faces has the same shape: its boundary is the product
  of the faces, each carried back along the bottom to the base corner. The
  core Möbius step, squared, is a `2I` matrix. Its real ratio approaches `φ`
  by an arbitrarily small defect, while the integer residual stays `±1`.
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

def conjTransport (g p : Mat2F5) : Mat2F5 :=
  mulMat2F5 (mulMat2F5 g p) (invMat2F5 g)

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

def wordProd (ws : List Mat2F5) : Mat2F5 :=
  ws.foldl mulMat2F5 idMat2F5

theorem foldl_mul_mem (acc : Mat2F5) (xs : List Mat2F5)
    (hacc : acc ∈ binaryIcosahedral2I) (hxs : ∀ x ∈ xs, x ∈ binaryIcosahedral2I) :
    List.foldl mulMat2F5 acc xs ∈ binaryIcosahedral2I := by
  induction xs generalizing acc with
  | nil => simpa using hacc
  | cons m ms ih =>
    rw [List.foldl_cons]
    exact ih (mulMat2F5 acc m) (mul_mem_2I hacc (hxs m (List.mem_cons_self)))
      (fun y hy => hxs y (List.mem_cons_of_mem m hy))

theorem foldl_cancel_inv (acc m : Mat2F5) (xs ys : List Mat2F5)
    (hacc : acc ∈ binaryIcosahedral2I) (hm : m ∈ binaryIcosahedral2I)
    (hxs : ∀ x ∈ xs, x ∈ binaryIcosahedral2I) :
    List.foldl mulMat2F5 acc (xs ++ invMat2F5 m :: m :: ys) =
      List.foldl mulMat2F5 acc (xs ++ ys) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.nil_append, List.foldl_cons, List.foldl_cons]
    exact congrArg (fun z => List.foldl mulMat2F5 z ys)
      (by rw [mul_assoc_2I acc (invMat2F5 m) m hacc (inv_mem_2I hm) hm,
           inv_mul_self_2I hm, mul_id_right_2I hacc])
  | cons x xs ih =>
    rw [List.cons_append, List.foldl_cons]
    exact ih (mulMat2F5 acc x) (mul_mem_2I hacc (hxs x (List.mem_cons_self)))
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))

theorem foldl_cancel_self_inv (acc m : Mat2F5) (xs ys : List Mat2F5)
    (hacc : acc ∈ binaryIcosahedral2I) (hm : m ∈ binaryIcosahedral2I)
    (hxs : ∀ x ∈ xs, x ∈ binaryIcosahedral2I) :
    List.foldl mulMat2F5 acc (xs ++ m :: invMat2F5 m :: ys) =
      List.foldl mulMat2F5 acc (xs ++ ys) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.nil_append, List.foldl_cons, List.foldl_cons]
    exact congrArg (fun z => List.foldl mulMat2F5 z ys)
      (by rw [mul_assoc_2I acc m (invMat2F5 m) hacc hm (inv_mem_2I hm),
           mul_inv_self_2I hm, mul_id_right_2I hacc])
  | cons x xs ih =>
    rw [List.cons_append, List.foldl_cons]
    exact ih (mulMat2F5 acc x) (mul_mem_2I hacc (hxs x (List.mem_cons_self)))
      (fun y hy => hxs y (List.mem_cons_of_mem x hy))

theorem wordProd_cancel_inv (m : Mat2F5) (xs ys : List Mat2F5)
    (hm : m ∈ binaryIcosahedral2I) (hxs : ∀ x ∈ xs, x ∈ binaryIcosahedral2I) :
    wordProd (xs ++ invMat2F5 m :: m :: ys) = wordProd (xs ++ ys) := by
  unfold wordProd
  exact foldl_cancel_inv idMat2F5 m xs ys id_mem_2I hm hxs

theorem wordProd_cancel_self_inv (m : Mat2F5) (xs ys : List Mat2F5)
    (hm : m ∈ binaryIcosahedral2I) (hxs : ∀ x ∈ xs, x ∈ binaryIcosahedral2I) :
    wordProd (xs ++ m :: invMat2F5 m :: ys) = wordProd (xs ++ ys) := by
  unfold wordProd
  exact foldl_cancel_self_inv idMat2F5 m xs ys id_mem_2I hm hxs

theorem wordProd_append (xs ys : List Mat2F5) :
    wordProd (xs ++ ys) = List.foldl mulMat2F5 (wordProd xs) ys := by
  rw [wordProd, wordProd, List.foldl_append]

theorem forall_mem_append {xs ys : List Mat2F5}
    (hxs : ∀ x ∈ xs, x ∈ binaryIcosahedral2I) (hys : ∀ y ∈ ys, y ∈ binaryIcosahedral2I) :
    ∀ x ∈ xs ++ ys, x ∈ binaryIcosahedral2I := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hxs x h
  · exact hys x h

theorem foldl_left_mul (p y : Mat2F5) (ys : List Mat2F5)
    (hp : p ∈ binaryIcosahedral2I) (hy : y ∈ binaryIcosahedral2I)
    (hys : ∀ z ∈ ys, z ∈ binaryIcosahedral2I) :
    mulMat2F5 p (List.foldl mulMat2F5 y ys) =
      List.foldl mulMat2F5 (mulMat2F5 p y) ys := by
  induction ys generalizing y with
  | nil =>
    rfl
  | cons z zs ih =>
    have hz : z ∈ binaryIcosahedral2I := hys z List.mem_cons_self
    have hzs : ∀ w ∈ zs, w ∈ binaryIcosahedral2I :=
      fun w hw => hys w (List.mem_cons_of_mem z hw)
    rw [List.foldl_cons, List.foldl_cons]
    have hyz : mulMat2F5 y z ∈ binaryIcosahedral2I := mul_mem_2I hy hz
    have hih := ih (mulMat2F5 y z) hyz hzs
    rw [hih, (mul_assoc_2I p y z hp hy hz).symm]

theorem wordProd_mul (xs ys : List Mat2F5)
    (hxs : ∀ x ∈ xs, x ∈ binaryIcosahedral2I) (hys : ∀ y ∈ ys, y ∈ binaryIcosahedral2I) :
    mulMat2F5 (wordProd xs) (wordProd ys) = wordProd (xs ++ ys) := by
  induction ys with
  | nil =>
    rw [List.append_nil]
    exact mul_id_right_2I (foldl_mul_mem idMat2F5 xs id_mem_2I hxs)
  | cons y ys ih =>
    have hy : y ∈ binaryIcosahedral2I := hys y List.mem_cons_self
    have hys' : ∀ z ∈ ys, z ∈ binaryIcosahedral2I :=
      fun z hz => hys z (List.mem_cons_of_mem y hz)
    have hpx : wordProd xs ∈ binaryIcosahedral2I := foldl_mul_mem idMat2F5 xs id_mem_2I hxs
    rw [wordProd_append]
    have hhead : wordProd (y :: ys) = List.foldl mulMat2F5 y ys := by
      rw [wordProd, List.foldl_cons, mul_id_left_2I hy]
    rw [hhead, List.foldl_cons, foldl_left_mul (wordProd xs) y ys hpx hy hys']

theorem wordProd_singleton (m : Mat2F5) (hm : m ∈ binaryIcosahedral2I) :
    wordProd [m] = m := by
  rw [wordProd, List.foldl_cons, List.foldl_nil, mul_id_left_2I hm]

theorem plaquette_word {u1 u2 u3 u4 : Mat2F5}
    (h1 : u1 ∈ binaryIcosahedral2I) (_h2 : u2 ∈ binaryIcosahedral2I)
    (_h3 : u3 ∈ binaryIcosahedral2I) (_h4 : u4 ∈ binaryIcosahedral2I) :
    plaquetteLinkHol u1 u2 u3 u4 =
      wordProd [u1, u2, invMat2F5 u3, invMat2F5 u4] := by
  rw [wordProd, plaquetteLinkHol, List.foldl_cons, List.foldl_cons, List.foldl_cons,
    List.foldl_cons, List.foldl_nil, mul_id_left_2I h1]

theorem singleton_mem (m : Mat2F5) (hm : m ∈ binaryIcosahedral2I) :
    ∀ x ∈ [m], x ∈ binaryIcosahedral2I := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hm
  · exact (List.not_mem_nil hx).elim

theorem conj_word (g : Mat2F5) (ws : List Mat2F5)
    (hg : g ∈ binaryIcosahedral2I) (hws : ∀ x ∈ ws, x ∈ binaryIcosahedral2I) :
    conjTransport g (wordProd ws) = wordProd ([g] ++ ws ++ [invMat2F5 g]) := by
  have hgi : invMat2F5 g ∈ binaryIcosahedral2I := inv_mem_2I hg
  have hmul : mulMat2F5 (mulMat2F5 g (wordProd ws)) (invMat2F5 g) =
      mulMat2F5 (mulMat2F5 (wordProd [g]) (wordProd ws)) (wordProd [invMat2F5 g]) := by
    rw [wordProd_singleton g hg, wordProd_singleton (invMat2F5 g) hgi]
  rw [conjTransport, hmul, wordProd_mul [g] ws (singleton_mem g hg) hws,
    wordProd_mul ([g] ++ ws) [invMat2F5 g]
      (forall_mem_append (singleton_mem g hg) hws) (singleton_mem (invMat2F5 g) hgi)]

theorem assoc4 (a b c d : Mat2F5)
    (ha : a ∈ binaryIcosahedral2I) (hb : b ∈ binaryIcosahedral2I)
    (hc : c ∈ binaryIcosahedral2I) (hd : d ∈ binaryIcosahedral2I) :
    mulMat2F5 (mulMat2F5 (mulMat2F5 a b) c) d =
      mulMat2F5 a (mulMat2F5 b (mulMat2F5 c d)) := by
  have hab : mulMat2F5 a b ∈ binaryIcosahedral2I := mul_mem_2I ha hb
  have hcd : mulMat2F5 c d ∈ binaryIcosahedral2I := mul_mem_2I hc hd
  rw [mul_assoc_2I (mulMat2F5 a b) c d hab hc hd,
    mul_assoc_2I a b (mulMat2F5 c d) ha hb hcd]

theorem inv_plaquetteLinkHol {u1 u2 u3 u4 : Mat2F5}
    (h1 : u1 ∈ binaryIcosahedral2I) (h2 : u2 ∈ binaryIcosahedral2I)
    (h3 : u3 ∈ binaryIcosahedral2I) (h4 : u4 ∈ binaryIcosahedral2I) :
    invMat2F5 (plaquetteLinkHol u1 u2 u3 u4) = plaquetteLinkHol u4 u3 u2 u1 := by
  unfold plaquetteLinkHol
  have hi2 : invMat2F5 u2 ∈ binaryIcosahedral2I := inv_mem_2I h2
  have hi3 : invMat2F5 u3 ∈ binaryIcosahedral2I := inv_mem_2I h3
  have hi4 : invMat2F5 u4 ∈ binaryIcosahedral2I := inv_mem_2I h4
  have h12 : mulMat2F5 u1 u2 ∈ binaryIcosahedral2I := mul_mem_2I h1 h2
  have h123 : mulMat2F5 (mulMat2F5 u1 u2) (invMat2F5 u3) ∈ binaryIcosahedral2I :=
    mul_mem_2I h12 hi3
  rw [inv_mul_2I h123 hi4, inv_mul_2I h12 hi3, inv_mul_2I h1 h2, inv_inv_2I h4, inv_inv_2I h3]
  exact (assoc4 u4 u3 (invMat2F5 u2) (invMat2F5 u1) h4 h3 hi2 (inv_mem_2I h1)).symm

/-- The ordered product of the six faces of a cube is the identity.
    Faces `(μ,ρ)` at `x+ν`, the opposite of `(μ,ν)` at `x+ρ`, and the opposite
    of `(ν,ρ)` at `x+μ` are carried back along one edge. -/
theorem cube_faces_round_to_identity
    {a b c d e f g h i j k l : Mat2F5}
    (ha : a ∈ binaryIcosahedral2I) (hb : b ∈ binaryIcosahedral2I)
    (hc : c ∈ binaryIcosahedral2I) (hd : d ∈ binaryIcosahedral2I)
    (he : e ∈ binaryIcosahedral2I) (hf : f ∈ binaryIcosahedral2I)
    (hg : g ∈ binaryIcosahedral2I) (hh : h ∈ binaryIcosahedral2I)
    (hi : i ∈ binaryIcosahedral2I) (hj : j ∈ binaryIcosahedral2I)
    (hk : k ∈ binaryIcosahedral2I) (hl : l ∈ binaryIcosahedral2I) :
    mulMat2F5
        (mulMat2F5
          (mulMat2F5
            (mulMat2F5
              (mulMat2F5 (plaquetteLinkHol a d f b)
                (conjTransport b (plaquetteLinkHol f j l g)))
              (plaquetteLinkHol b g i c))
            (conjTransport c (plaquetteLinkHol i l k h)))
          (plaquetteLinkHol c h e a))
        (conjTransport a (plaquetteLinkHol e k j d)) = idMat2F5 := by
  have hIf : invMat2F5 f ∈ binaryIcosahedral2I := inv_mem_2I hf
  have hIb : invMat2F5 b ∈ binaryIcosahedral2I := inv_mem_2I hb
  have hIl : invMat2F5 l ∈ binaryIcosahedral2I := inv_mem_2I hl
  have hIg : invMat2F5 g ∈ binaryIcosahedral2I := inv_mem_2I hg
  have hIi : invMat2F5 i ∈ binaryIcosahedral2I := inv_mem_2I hi
  have hIc : invMat2F5 c ∈ binaryIcosahedral2I := inv_mem_2I hc
  have hIk : invMat2F5 k ∈ binaryIcosahedral2I := inv_mem_2I hk
  have hIh : invMat2F5 h ∈ binaryIcosahedral2I := inv_mem_2I hh
  have hIe : invMat2F5 e ∈ binaryIcosahedral2I := inv_mem_2I he
  have hIa : invMat2F5 a ∈ binaryIcosahedral2I := inv_mem_2I ha
  have hIj : invMat2F5 j ∈ binaryIcosahedral2I := inv_mem_2I hj
  have hId : invMat2F5 d ∈ binaryIcosahedral2I := inv_mem_2I hd
  let w1 : List Mat2F5 := [a, d, invMat2F5 f, invMat2F5 b]
  let w2 : List Mat2F5 := [b, f, j, invMat2F5 l, invMat2F5 g, invMat2F5 b]
  let w3 : List Mat2F5 := [b, g, invMat2F5 i, invMat2F5 c]
  let w4 : List Mat2F5 := [c, i, l, invMat2F5 k, invMat2F5 h, invMat2F5 c]
  let w5 : List Mat2F5 := [c, h, invMat2F5 e, invMat2F5 a]
  let w6 : List Mat2F5 := [a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]
  let w := w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6
  have hw1 : ∀ x ∈ w1, x ∈ binaryIcosahedral2I := by
    intro x hx; simp [w1, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [ha, hd, hIf, hIb]
  have hw2 : ∀ x ∈ w2, x ∈ binaryIcosahedral2I := by
    intro x hx; simp [w2, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hb, hf, hj, hIl, hIg, hIb]
  have hw3 : ∀ x ∈ w3, x ∈ binaryIcosahedral2I := by
    intro x hx; simp [w3, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hb, hg, hIi, hIc]
  have hw4 : ∀ x ∈ w4, x ∈ binaryIcosahedral2I := by
    intro x hx; simp [w4, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hc, hi, hl, hIk, hIh, hIc]
  have hw5 : ∀ x ∈ w5, x ∈ binaryIcosahedral2I := by
    intro x hx; simp [w5, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hc, hh, hIe, hIa]
  have hw6 : ∀ x ∈ w6, x ∈ binaryIcosahedral2I := by
    intro x hx; simp [w6, List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [ha, he, hk, hIj, hId, hIa]
  have hw12 := forall_mem_append hw1 hw2
  have hw123 := forall_mem_append hw12 hw3
  have hw1234 := forall_mem_append hw123 hw4
  have hw12345 := forall_mem_append hw1234 hw5
  have hf2 : ∀ x ∈ [f, j, invMat2F5 l, invMat2F5 g], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hf, hj, hIl, hIg]
  have hf4 : ∀ x ∈ [i, l, invMat2F5 k, invMat2F5 h], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hi, hl, hIk, hIh]
  have hf6 : ∀ x ∈ [e, k, invMat2F5 j, invMat2F5 d], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [he, hk, hIj, hId]
  have hword :
      mulMat2F5
          (mulMat2F5
            (mulMat2F5
              (mulMat2F5
                (mulMat2F5 (plaquetteLinkHol a d f b)
                  (conjTransport b (plaquetteLinkHol f j l g)))
                (plaquetteLinkHol b g i c))
              (conjTransport c (plaquetteLinkHol i l k h)))
            (plaquetteLinkHol c h e a))
          (conjTransport a (plaquetteLinkHol e k j d)) = wordProd w := by
    rw [plaquette_word ha hd hf hb, plaquette_word hf hj hl hg, plaquette_word hb hg hi hc,
      plaquette_word hi hl hk hh, plaquette_word hc hh he ha, plaquette_word he hk hj hd,
      conj_word (g := b) (hg := hb) (hws := hf2),
      conj_word (g := c) (hg := hc) (hws := hf4),
      conj_word (g := a) (hg := ha) (hws := hf6)]
    rw [wordProd_mul [a, d, invMat2F5 f, invMat2F5 b]
          ([b] ++ [f, j, invMat2F5 l, invMat2F5 g] ++ [invMat2F5 b]) hw1 hw2]
    rw [wordProd_mul
          ([a, d, invMat2F5 f, invMat2F5 b] ++
            ([b] ++ [f, j, invMat2F5 l, invMat2F5 g] ++ [invMat2F5 b]))
          [b, g, invMat2F5 i, invMat2F5 c] hw12 hw3]
    rw [wordProd_mul
          (([a, d, invMat2F5 f, invMat2F5 b] ++
              ([b] ++ [f, j, invMat2F5 l, invMat2F5 g] ++ [invMat2F5 b])) ++
            [b, g, invMat2F5 i, invMat2F5 c])
          ([c] ++ [i, l, invMat2F5 k, invMat2F5 h] ++ [invMat2F5 c]) hw123 hw4]
    rw [wordProd_mul
          ((([a, d, invMat2F5 f, invMat2F5 b] ++
                ([b] ++ [f, j, invMat2F5 l, invMat2F5 g] ++ [invMat2F5 b])) ++
              [b, g, invMat2F5 i, invMat2F5 c]) ++
            ([c] ++ [i, l, invMat2F5 k, invMat2F5 h] ++ [invMat2F5 c]))
          [c, h, invMat2F5 e, invMat2F5 a] hw1234 hw5]
    rw [wordProd_mul
          (((([a, d, invMat2F5 f, invMat2F5 b] ++
                  ([b] ++ [f, j, invMat2F5 l, invMat2F5 g] ++ [invMat2F5 b])) ++
                [b, g, invMat2F5 i, invMat2F5 c]) ++
              ([c] ++ [i, l, invMat2F5 k, invMat2F5 h] ++ [invMat2F5 c])) ++
            [c, h, invMat2F5 e, invMat2F5 a])
          ([a] ++ [e, k, invMat2F5 j, invMat2F5 d] ++ [invMat2F5 a]) hw12345 hw6]
    rfl
  have hp0 : ∀ x ∈ [a, d, invMat2F5 f], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl; exacts [ha, hd, hIf]
  have hp1 : ∀ x ∈ [a, d], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl; exacts [ha, hd]
  have hp2 : ∀ x ∈ [a, d, j, invMat2F5 l, invMat2F5 g], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl; exacts [ha, hd, hj, hIl, hIg]
  have hp3 : ∀ x ∈ [a, d, j, invMat2F5 l], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl; exacts [ha, hd, hj, hIl]
  have hp4 : ∀ x ∈ [a, d, j, invMat2F5 l, invMat2F5 i], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl; exacts [ha, hd, hj, hIl, hIi]
  have hp6 : ∀ x ∈ [a, d, j], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl; exacts [ha, hd, hj]
  have hp7 : ∀ x ∈ [a, d, j, invMat2F5 k, invMat2F5 h], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl; exacts [ha, hd, hj, hIk, hIh]
  have hp8 : ∀ x ∈ [a, d, j, invMat2F5 k], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl; exacts [ha, hd, hj, hIk]
  have hp9 : ∀ x ∈ [a, d, j, invMat2F5 k, invMat2F5 e], x ∈ binaryIcosahedral2I := by
    intro x hx; simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl; exacts [ha, hd, hj, hIk, hIe]
  have hp13 : ∀ x ∈ [a], x ∈ binaryIcosahedral2I := singleton_mem a ha
  have hp14 : ∀ x ∈ ([] : List Mat2F5), x ∈ binaryIcosahedral2I := by
    intro x hx; cases hx
  rw [hword]
  dsimp only [w, w1, w2, w3, w4, w5, w6]
  change wordProd ([a, d, invMat2F5 f] ++ invMat2F5 b :: b :: [f, j, invMat2F5 l, invMat2F5 g, invMat2F5 b, b, g, invMat2F5 i, invMat2F5 c, c, i, l, invMat2F5 k, invMat2F5 h, invMat2F5 c, c, h, invMat2F5 e, invMat2F5 a, a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv b [a, d, invMat2F5 f] _ hb hp0]
  change wordProd ([a, d] ++ invMat2F5 f :: f :: [j, invMat2F5 l, invMat2F5 g, invMat2F5 b, b, g, invMat2F5 i, invMat2F5 c, c, i, l, invMat2F5 k, invMat2F5 h, invMat2F5 c, c, h, invMat2F5 e, invMat2F5 a, a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv f [a, d] _ hf hp1]
  change wordProd ([a, d, j, invMat2F5 l, invMat2F5 g] ++ invMat2F5 b :: b :: [g, invMat2F5 i, invMat2F5 c, c, i, l, invMat2F5 k, invMat2F5 h, invMat2F5 c, c, h, invMat2F5 e, invMat2F5 a, a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv b [a, d, j, invMat2F5 l, invMat2F5 g] _ hb hp2]
  change wordProd ([a, d, j, invMat2F5 l] ++ invMat2F5 g :: g :: [invMat2F5 i, invMat2F5 c, c, i, l, invMat2F5 k, invMat2F5 h, invMat2F5 c, c, h, invMat2F5 e, invMat2F5 a, a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv g [a, d, j, invMat2F5 l] _ hg hp3]
  change wordProd ([a, d, j, invMat2F5 l, invMat2F5 i] ++ invMat2F5 c :: c :: [i, l, invMat2F5 k, invMat2F5 h, invMat2F5 c, c, h, invMat2F5 e, invMat2F5 a, a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv c [a, d, j, invMat2F5 l, invMat2F5 i] _ hc hp4]
  change wordProd ([a, d, j, invMat2F5 l] ++ invMat2F5 i :: i :: [l, invMat2F5 k, invMat2F5 h, invMat2F5 c, c, h, invMat2F5 e, invMat2F5 a, a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv i [a, d, j, invMat2F5 l] _ hi hp3]
  change wordProd ([a, d, j] ++ invMat2F5 l :: l :: [invMat2F5 k, invMat2F5 h, invMat2F5 c, c, h, invMat2F5 e, invMat2F5 a, a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv l [a, d, j] _ hl hp6]
  change wordProd ([a, d, j, invMat2F5 k, invMat2F5 h] ++ invMat2F5 c :: c :: [h, invMat2F5 e, invMat2F5 a, a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv c [a, d, j, invMat2F5 k, invMat2F5 h] _ hc hp7]
  change wordProd ([a, d, j, invMat2F5 k] ++ invMat2F5 h :: h :: [invMat2F5 e, invMat2F5 a, a, e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv h [a, d, j, invMat2F5 k] _ hh hp8]
  change wordProd ([a, d, j, invMat2F5 k, invMat2F5 e] ++ invMat2F5 a :: a :: [e, k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv a [a, d, j, invMat2F5 k, invMat2F5 e] _ ha hp9]
  change wordProd ([a, d, j, invMat2F5 k] ++ invMat2F5 e :: e :: [k, invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv e [a, d, j, invMat2F5 k] _ he hp8]
  change wordProd ([a, d, j] ++ invMat2F5 k :: k :: [invMat2F5 j, invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_inv k [a, d, j] _ hk hp6]
  change wordProd ([a, d] ++ j :: invMat2F5 j :: [invMat2F5 d, invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_self_inv j [a, d] _ hj hp1]
  change wordProd ([a] ++ d :: invMat2F5 d :: [invMat2F5 a]) = idMat2F5
  rw [wordProd_cancel_self_inv d [a] _ hd hp13]
  change wordProd ([] ++ a :: invMat2F5 a :: []) = idMat2F5
  rw [wordProd_cancel_self_inv a [] _ ha hp14]
  rfl

/-- The same twelve edges, read from a connection on the forced base. -/
theorem connection_cube_faces_round_to_identity
    (conn : QConn) (q : Fin 4 → ℚ) (μ ν ρ : Fin 4) :
    mulMat2F5
        (mulMat2F5
          (mulMat2F5
            (mulMat2F5
              (mulMat2F5
                (plaquetteLinkHol (linkMatrix (conn (q, μ))) (linkMatrix (conn (shiftQ q μ, ν)))
                  (linkMatrix (conn (shiftQ q ν, μ))) (linkMatrix (conn (q, ν))))
                (conjTransport (linkMatrix (conn (q, ν)))
                  (plaquetteLinkHol (linkMatrix (conn (shiftQ q ν, μ)))
                    (linkMatrix (conn (shiftQ (shiftQ q μ) ν, ρ)))
                    (linkMatrix (conn (shiftQ (shiftQ q ν) ρ, μ)))
                    (linkMatrix (conn (shiftQ q ν, ρ))))))
              (plaquetteLinkHol (linkMatrix (conn (q, ν))) (linkMatrix (conn (shiftQ q ν, ρ)))
                (linkMatrix (conn (shiftQ q ρ, ν))) (linkMatrix (conn (q, ρ)))))
            (conjTransport (linkMatrix (conn (q, ρ)))
              (plaquetteLinkHol (linkMatrix (conn (shiftQ q ρ, ν)))
                (linkMatrix (conn (shiftQ (shiftQ q ν) ρ, μ)))
                (linkMatrix (conn (shiftQ (shiftQ q μ) ρ, ν)))
                (linkMatrix (conn (shiftQ q ρ, μ))))))
          (plaquetteLinkHol (linkMatrix (conn (q, ρ))) (linkMatrix (conn (shiftQ q ρ, μ)))
            (linkMatrix (conn (shiftQ q μ, ρ))) (linkMatrix (conn (q, μ)))))
        (conjTransport (linkMatrix (conn (q, μ)))
          (plaquetteLinkHol (linkMatrix (conn (shiftQ q μ, ρ)))
            (linkMatrix (conn (shiftQ (shiftQ q μ) ρ, ν)))
            (linkMatrix (conn (shiftQ (shiftQ q μ) ν, ρ)))
            (linkMatrix (conn (shiftQ q μ, ν))))) = idMat2F5 :=
  cube_faces_round_to_identity
    (linkMatrix_mem_2I (conn (q, μ)))
    (linkMatrix_mem_2I (conn (q, ν)))
    (linkMatrix_mem_2I (conn (q, ρ)))
    (linkMatrix_mem_2I (conn (shiftQ q μ, ν)))
    (linkMatrix_mem_2I (conn (shiftQ q μ, ρ)))
    (linkMatrix_mem_2I (conn (shiftQ q ν, μ)))
    (linkMatrix_mem_2I (conn (shiftQ q ν, ρ)))
    (linkMatrix_mem_2I (conn (shiftQ q ρ, μ)))
    (linkMatrix_mem_2I (conn (shiftQ q ρ, ν)))
    (linkMatrix_mem_2I (conn (shiftQ (shiftQ q μ) ν, ρ)))
    (linkMatrix_mem_2I (conn (shiftQ (shiftQ q μ) ρ, ν)))
    (linkMatrix_mem_2I (conn (shiftQ (shiftQ q ν) ρ, μ)))

def groupCommutator (u v : Mat2F5) : Mat2F5 :=
  mulMat2F5 (mulMat2F5 (mulMat2F5 u v) (invMat2F5 u)) (invMat2F5 v)

theorem mul_right_inv {a b : Mat2F5}
    (ha : a ∈ binaryIcosahedral2I) (hb : b ∈ binaryIcosahedral2I) :
    mulMat2F5 (mulMat2F5 a b) (invMat2F5 b) = a := by
  rw [mul_assoc_2I a b (invMat2F5 b) ha hb (inv_mem_2I hb), mul_inv_self_2I hb,
    mul_id_right_2I ha]

theorem mul_inv_then_self {a b : Mat2F5}
    (ha : a ∈ binaryIcosahedral2I) (hb : b ∈ binaryIcosahedral2I) :
    mulMat2F5 (mulMat2F5 a (invMat2F5 b)) b = a := by
  rw [mul_assoc_2I a (invMat2F5 b) b ha (inv_mem_2I hb) hb, inv_mul_self_2I hb,
    mul_id_right_2I ha]

/-- The face is the identity exactly when `μ` then `ν` agrees with `ν` then `μ`. -/
theorem flat_face_iff_paths_agree
    {u1 u2 u3 u4 : Mat2F5}
    (h1 : u1 ∈ binaryIcosahedral2I) (h2 : u2 ∈ binaryIcosahedral2I)
    (h3 : u3 ∈ binaryIcosahedral2I) (h4 : u4 ∈ binaryIcosahedral2I) :
    plaquetteLinkHol u1 u2 u3 u4 = idMat2F5 ↔
      mulMat2F5 u1 u2 = mulMat2F5 u4 u3 := by
  rw [hol_eq_id_iff h1 h2 h3 h4]
  constructor
  · intro h
    rw [h, mul_inv_then_self (mul_mem_2I h1 h2) h3]
  · intro h
    have hmul := congrArg (fun X => mulMat2F5 X (invMat2F5 u3)) h
    rw [mul_right_inv h4 h3] at hmul
    exact hmul.symm

theorem constant_face_is_commutator (u v : Mat2F5) :
    plaquetteLinkHol u v u v = groupCommutator u v := rfl

theorem commuting_face_is_identity {u v : Mat2F5}
    (hu : u ∈ binaryIcosahedral2I) (hv : v ∈ binaryIcosahedral2I)
    (hcomm : mulMat2F5 u v = mulMat2F5 v u) :
    groupCommutator u v = idMat2F5 := by
  unfold groupCommutator
  rw [hcomm]
  have hstep : mulMat2F5 (mulMat2F5 v u) (invMat2F5 u) = v := by
    rw [mul_assoc_2I v u (invMat2F5 u) hv hu (inv_mem_2I hu), mul_inv_self_2I hu,
      mul_id_right_2I hv]
  rw [hstep, mul_inv_self_2I hv]

theorem connection_flat_face_iff_paths_agree
    (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    plaquetteHolonomy c q μ ν = idMat2F5 ↔
      mulMat2F5 (linkMatrix (c (q, μ))) (linkMatrix (c (shiftQ q μ, ν))) =
        mulMat2F5 (linkMatrix (c (q, ν))) (linkMatrix (c (shiftQ q ν, μ))) := by
  rw [plaquetteHolonomy_eq_links]
  exact flat_face_iff_paths_agree
    (linkMatrix_mem_2I (c (q, μ)))
    (linkMatrix_mem_2I (c (shiftQ q μ, ν)))
    (linkMatrix_mem_2I (c (shiftQ q ν, μ)))
    (linkMatrix_mem_2I (c (q, ν)))

theorem connection_matched_sides_are_commutator
    (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4)
    (hμ : linkMatrix (c (q, μ)) = linkMatrix (c (shiftQ q ν, μ)))
    (hν : linkMatrix (c (q, ν)) = linkMatrix (c (shiftQ q μ, ν))) :
    plaquetteHolonomy c q μ ν =
      groupCommutator (linkMatrix (c (q, μ))) (linkMatrix (c (q, ν))) := by
  rw [plaquetteHolonomy_eq_links, ← hμ, ← hν]
  rfl

theorem connection_commuting_sides_are_flat
    (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4)
    (hμ : linkMatrix (c (q, μ)) = linkMatrix (c (shiftQ q ν, μ)))
    (hν : linkMatrix (c (q, ν)) = linkMatrix (c (shiftQ q μ, ν)))
    (hcomm : mulMat2F5 (linkMatrix (c (q, μ))) (linkMatrix (c (q, ν))) =
      mulMat2F5 (linkMatrix (c (q, ν))) (linkMatrix (c (q, μ)))) :
    plaquetteHolonomy c q μ ν = idMat2F5 := by
  rw [connection_matched_sides_are_commutator c q μ ν hμ hν]
  exact commuting_face_is_identity
    (linkMatrix_mem_2I (c (q, μ))) (linkMatrix_mem_2I (c (q, ν))) hcomm

theorem inv_then_mul {b c : Mat2F5}
    (hb : b ∈ binaryIcosahedral2I) (hc : c ∈ binaryIcosahedral2I) :
    mulMat2F5 (invMat2F5 b) (mulMat2F5 b c) = c := by
  rw [(mul_assoc_2I (invMat2F5 b) b c (inv_mem_2I hb) hb hc).symm, inv_mul_self_2I hb,
    mul_id_left_2I hc]

/-- The boundary of two adjacent faces is the far face, carried back along the
    near edge, times the near face. -/
theorem two_face_boundary
    {a b f g d top e : Mat2F5}
    (ha : a ∈ binaryIcosahedral2I) (hb : b ∈ binaryIcosahedral2I)
    (hf : f ∈ binaryIcosahedral2I) (hg : g ∈ binaryIcosahedral2I)
    (hd : d ∈ binaryIcosahedral2I) (htop : top ∈ binaryIcosahedral2I)
    (he : e ∈ binaryIcosahedral2I) :
    mulMat2F5 (conjTransport a (plaquetteLinkHol b g d f)) (plaquetteLinkHol a f top e) =
      mulMat2F5
        (mulMat2F5
          (mulMat2F5 (mulMat2F5 (mulMat2F5 a b) g) (invMat2F5 d))
          (invMat2F5 top))
        (invMat2F5 e) := by
  have hbg : mulMat2F5 b g ∈ binaryIcosahedral2I := mul_mem_2I hb hg
  have hxmem : mulMat2F5 (mulMat2F5 b g) (invMat2F5 d) ∈ binaryIcosahedral2I :=
    mul_mem_2I hbg (inv_mem_2I hd)
  have hif : invMat2F5 f ∈ binaryIcosahedral2I := inv_mem_2I hf
  have haf : mulMat2F5 a f ∈ binaryIcosahedral2I := mul_mem_2I ha hf
  have hitop : invMat2F5 top ∈ binaryIcosahedral2I := inv_mem_2I htop
  have hie : invMat2F5 e ∈ binaryIcosahedral2I := inv_mem_2I he
  have hymem : mulMat2F5 (invMat2F5 top) (invMat2F5 e) ∈ binaryIcosahedral2I :=
    mul_mem_2I hitop hie
  set x := mulMat2F5 (mulMat2F5 b g) (invMat2F5 d)
  set y := mulMat2F5 (invMat2F5 top) (invMat2F5 e)
  have hP2 : plaquetteLinkHol b g d f = mulMat2F5 x (invMat2F5 f) := by
    unfold plaquetteLinkHol x
    rfl
  have hP1 : plaquetteLinkHol a f top e = mulMat2F5 (mulMat2F5 a f) y := by
    unfold plaquetteLinkHol y
    exact mul_assoc_2I (mulMat2F5 a f) (invMat2F5 top) (invMat2F5 e) haf hitop hie
  have hmid :
      mulMat2F5 (conjTransport a (mulMat2F5 x (invMat2F5 f)))
          (mulMat2F5 (mulMat2F5 a f) y) =
        mulMat2F5 (mulMat2F5 a x) y := by
    unfold conjTransport
    have haxf :
        mulMat2F5 a (mulMat2F5 x (invMat2F5 f)) =
          mulMat2F5 (mulMat2F5 a x) (invMat2F5 f) :=
      (mul_assoc_2I a x (invMat2F5 f) ha hxmem hif).symm
    rw [haxf]
    have hax : mulMat2F5 a x ∈ binaryIcosahedral2I := mul_mem_2I ha hxmem
    have hleft : mulMat2F5 (mulMat2F5 a x) (invMat2F5 f) ∈ binaryIcosahedral2I :=
      mul_mem_2I hax hif
    have hia : invMat2F5 a ∈ binaryIcosahedral2I := inv_mem_2I ha
    have hright : mulMat2F5 (mulMat2F5 a f) y ∈ binaryIcosahedral2I := mul_mem_2I haf hymem
    rw [mul_assoc_2I (mulMat2F5 (mulMat2F5 a x) (invMat2F5 f)) (invMat2F5 a)
      (mulMat2F5 (mulMat2F5 a f) y) hleft hia hright]
    have hinner :
        mulMat2F5 (invMat2F5 a) (mulMat2F5 (mulMat2F5 a f) y) = mulMat2F5 f y := by
      rw [(mul_assoc_2I (invMat2F5 a) (mulMat2F5 a f) y hia haf hymem).symm,
        inv_then_mul ha hf]
    rw [hinner]
    have hre :=
      reassoc_pair (a := mulMat2F5 a x) (b := invMat2F5 f) (c := f) (d := y) hax hif hf hymem
    rw [hre, inv_mul_self_2I hf, mul_id_right_2I hax]
  rw [hP2, hP1, hmid]
  have hp :
      mulMat2F5 a x =
        mulMat2F5 (mulMat2F5 (mulMat2F5 a b) g) (invMat2F5 d) := by
    unfold x
    rw [(mul_assoc_2I a (mulMat2F5 b g) (invMat2F5 d) ha hbg (inv_mem_2I hd)).symm,
      (mul_assoc_2I a b g ha hb hg).symm]
  rw [hp]
  unfold y
  have hpmem :
      mulMat2F5 (mulMat2F5 (mulMat2F5 a b) g) (invMat2F5 d) ∈ binaryIcosahedral2I :=
    mul_mem_2I (mul_mem_2I (mul_mem_2I ha hb) hg) (inv_mem_2I hd)
  rw [(mul_assoc_2I (mulMat2F5 (mulMat2F5 (mulMat2F5 a b) g) (invMat2F5 d))
      (invMat2F5 top) (invMat2F5 e) hpmem hitop hie).symm]

theorem connection_two_face_boundary (c : QConn) (q : Fin 4 → ℚ) (μ ν : Fin 4) :
    mulMat2F5
        (conjTransport (linkMatrix (c (q, μ))) (plaquetteHolonomy c (shiftQ q μ) μ ν))
        (plaquetteHolonomy c q μ ν) =
      mulMat2F5
        (mulMat2F5
          (mulMat2F5
            (mulMat2F5 (mulMat2F5 (linkMatrix (c (q, μ))) (linkMatrix (c (shiftQ q μ, μ))))
              (linkMatrix (c (shiftQ (shiftQ q μ) μ, ν))))
            (invMat2F5 (linkMatrix (c (shiftQ (shiftQ q μ) ν, μ)))))
          (invMat2F5 (linkMatrix (c (shiftQ q ν, μ)))))
        (invMat2F5 (linkMatrix (c (q, ν)))) := by
  rw [plaquetteHolonomy_eq_links, plaquetteHolonomy_eq_links]
  exact two_face_boundary
    (linkMatrix_mem_2I (c (q, μ)))
    (linkMatrix_mem_2I (c (shiftQ q μ, μ)))
    (linkMatrix_mem_2I (c (shiftQ q μ, ν)))
    (linkMatrix_mem_2I (c (shiftQ (shiftQ q μ) μ, ν)))
    (linkMatrix_mem_2I (c (shiftQ (shiftQ q μ) ν, μ)))
    (linkMatrix_mem_2I (c (shiftQ q ν, μ)))
    (linkMatrix_mem_2I (c (q, ν)))

def openStrip : List Mat2F5 → List Mat2F5 → List Mat2F5 → List Mat2F5
  | [], [], [] => []
  | [b], [t], [f] => [b, f, invMat2F5 t]
  | b :: bs, t :: ts, _f :: fs => b :: openStrip bs ts fs ++ [invMat2F5 t]
  | _, _, _ => []

def stripLoop (v0 : Mat2F5) : List Mat2F5 → List Mat2F5 → List Mat2F5 → Mat2F5
  | [], [], [] => idMat2F5
  | bottom, top, far => wordProd (openStrip bottom top far ++ [invMat2F5 v0])

def faceProduct (v0 : Mat2F5) : List Mat2F5 → List Mat2F5 → List Mat2F5 → Mat2F5
  | [], [], [] => idMat2F5
  | b :: bs, t :: ts, f :: fs =>
      mulMat2F5 (conjTransport b (faceProduct f bs ts fs)) (plaquetteLinkHol b f t v0)
  | _, _, _ => idMat2F5

theorem conj_id {g : Mat2F5} (hg : g ∈ binaryIcosahedral2I) :
    conjTransport g idMat2F5 = idMat2F5 := by
  unfold conjTransport
  rw [mul_id_right_2I hg, mul_inv_self_2I hg]

theorem carry_open_word
    {b t f v0 : Mat2F5} {o : List Mat2F5}
    (hb : b ∈ binaryIcosahedral2I) (ht : t ∈ binaryIcosahedral2I)
    (hf : f ∈ binaryIcosahedral2I) (hv0 : v0 ∈ binaryIcosahedral2I)
    (ho : ∀ x ∈ o, x ∈ binaryIcosahedral2I) :
    wordProd ((b :: o ++ [invMat2F5 t]) ++ [invMat2F5 v0]) =
      mulMat2F5 (conjTransport b (wordProd (o ++ [invMat2F5 f])))
        (plaquetteLinkHol b f t v0) := by
  have hif : invMat2F5 f ∈ binaryIcosahedral2I := inv_mem_2I hf
  have hit : invMat2F5 t ∈ binaryIcosahedral2I := inv_mem_2I ht
  have hiv : invMat2F5 v0 ∈ binaryIcosahedral2I := inv_mem_2I hv0
  have hib : invMat2F5 b ∈ binaryIcosahedral2I := inv_mem_2I hb
  have ho' : ∀ x ∈ o ++ [invMat2F5 f], x ∈ binaryIcosahedral2I :=
    forall_mem_append ho (singleton_mem (invMat2F5 f) hif)
  have hleft : ∀ x ∈ [b] ++ (o ++ [invMat2F5 f]) ++ [invMat2F5 b],
      x ∈ binaryIcosahedral2I :=
    forall_mem_append
      (forall_mem_append (singleton_mem b hb) ho') (singleton_mem (invMat2F5 b) hib)
  have hright : ∀ x ∈ [b, f, invMat2F5 t, invMat2F5 v0], x ∈ binaryIcosahedral2I := by
    intro x hx
    simp [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hb, hf, hit, hiv]
  rw [conj_word b (o ++ [invMat2F5 f]) hb ho', plaquette_word hb hf ht hv0,
    wordProd_mul ([b] ++ (o ++ [invMat2F5 f]) ++ [invMat2F5 b])
      [b, f, invMat2F5 t, invMat2F5 v0] hleft hright]
  symm
  have hshape :
      [b] ++ (o ++ [invMat2F5 f]) ++ [invMat2F5 b] ++ [b, f, invMat2F5 t, invMat2F5 v0] =
        ([b] ++ (o ++ [invMat2F5 f])) ++ invMat2F5 b :: b :: [f, invMat2F5 t, invMat2F5 v0] := by
    simp [List.append_assoc]
  rw [hshape, wordProd_cancel_inv b ([b] ++ (o ++ [invMat2F5 f]))
      [f, invMat2F5 t, invMat2F5 v0] hb (forall_mem_append (singleton_mem b hb) ho')]
  have hshape2 :
      ([b] ++ (o ++ [invMat2F5 f])) ++ [f, invMat2F5 t, invMat2F5 v0] =
        ([b] ++ o) ++ invMat2F5 f :: f :: [invMat2F5 t, invMat2F5 v0] := by
    simp [List.append_assoc]
  rw [hshape2, wordProd_cancel_inv f ([b] ++ o) [invMat2F5 t, invMat2F5 v0] hf
      (forall_mem_append (singleton_mem b hb) ho)]
  simp [List.append_assoc]

theorem openStrip_mem {bs ts fs : List Mat2F5}
    (hbs : ∀ x ∈ bs, x ∈ binaryIcosahedral2I)
    (hts : ∀ x ∈ ts, x ∈ binaryIcosahedral2I)
    (hfs : ∀ x ∈ fs, x ∈ binaryIcosahedral2I)
    (hlenT : ts.length = bs.length) (hlenF : fs.length = bs.length) :
    ∀ x ∈ openStrip bs ts fs, x ∈ binaryIcosahedral2I := by
  induction bs generalizing ts fs with
  | nil =>
    cases ts <;> cases fs <;> simp [openStrip] at hlenT hlenF ⊢
  | cons bHead bTail ih =>
    cases ts with
    | nil => simp at hlenT
    | cons tHead tTail =>
      cases fs with
      | nil => simp at hlenF
      | cons fHead fTail =>
        have hbH : bHead ∈ binaryIcosahedral2I := hbs bHead List.mem_cons_self
        have htH : tHead ∈ binaryIcosahedral2I := hts tHead List.mem_cons_self
        have hfH : fHead ∈ binaryIcosahedral2I := hfs fHead List.mem_cons_self
        have hbTail : ∀ x ∈ bTail, x ∈ binaryIcosahedral2I :=
          fun x hx => hbs x (List.mem_cons_of_mem bHead hx)
        have htTail : ∀ x ∈ tTail, x ∈ binaryIcosahedral2I :=
          fun x hx => hts x (List.mem_cons_of_mem tHead hx)
        have hfTail : ∀ x ∈ fTail, x ∈ binaryIcosahedral2I :=
          fun x hx => hfs x (List.mem_cons_of_mem fHead hx)
        have hlenT' : tTail.length = bTail.length := by simpa using hlenT
        have hlenF' : fTail.length = bTail.length := by simpa using hlenF
        clear hbs hts hfs hlenT hlenF
        cases bTail with
        | nil =>
          cases tTail with
          | nil =>
            cases fTail with
            | nil =>
              intro x hx
              simp [openStrip] at hx
              rcases hx with rfl | rfl | rfl
              · exact hbH
              · exact hfH
              · exact inv_mem_2I htH
            | cons _ _ => simp at hlenF'
          | cons _ _ => simp at hlenT'
        | cons bNext bRest =>
          intro x hx
          have hop : openStrip (bHead :: bNext :: bRest) (tHead :: tTail) (fHead :: fTail) =
              bHead :: openStrip (bNext :: bRest) tTail fTail ++ [invMat2F5 tHead] := rfl
          rw [hop] at hx
          rcases List.mem_append.mp hx with h | h
          · rcases List.mem_cons.mp h with rfl | h
            · exact hbH
            · exact ih hbTail htTail hfTail hlenT' hlenF' x h
          · rcases List.mem_cons.mp h with rfl | hempty
            · exact inv_mem_2I htH
            · exact (List.not_mem_nil hempty).elim

theorem stripLoop_step
    {v0 b t f : Mat2F5} {bs ts fs : List Mat2F5}
    (hv0 : v0 ∈ binaryIcosahedral2I) (hb : b ∈ binaryIcosahedral2I)
    (ht : t ∈ binaryIcosahedral2I) (hf : f ∈ binaryIcosahedral2I)
    (hbs : ∀ x ∈ bs, x ∈ binaryIcosahedral2I)
    (hts : ∀ x ∈ ts, x ∈ binaryIcosahedral2I)
    (hfs : ∀ x ∈ fs, x ∈ binaryIcosahedral2I)
    (hlenT : ts.length = bs.length) (hlenF : fs.length = bs.length) :
    stripLoop v0 (b :: bs) (t :: ts) (f :: fs) =
      mulMat2F5 (conjTransport b (stripLoop f bs ts fs)) (plaquetteLinkHol b f t v0) := by
  cases bs with
  | nil =>
    cases ts with
    | nil =>
      cases fs with
      | nil =>
        simp [stripLoop, openStrip]
        rw [conj_id hb, plaquette_word hb hf ht hv0]
        exact (mul_id_left_2I (foldl_mul_mem idMat2F5 [b, f, invMat2F5 t, invMat2F5 v0]
          id_mem_2I (by
            intro x hx
            simp [List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | rfl
            exacts [hb, hf, inv_mem_2I ht, inv_mem_2I hv0]))).symm
      | cons _ _ => simp at hlenF
    | cons _ _ => simp at hlenT
  | cons b2 bs2 =>
    cases ts with
    | nil => simp at hlenT
    | cons t2 ts2 =>
      cases fs with
      | nil => simp at hlenF
      | cons f2 fs2 =>
        have hbs' : ∀ x ∈ b2 :: bs2, x ∈ binaryIcosahedral2I := hbs
        have hts' : ∀ x ∈ t2 :: ts2, x ∈ binaryIcosahedral2I := hts
        have hfs' : ∀ x ∈ f2 :: fs2, x ∈ binaryIcosahedral2I := hfs
        have hlenT' : (t2 :: ts2).length = (b2 :: bs2).length := hlenT
        have hlenF' : (f2 :: fs2).length = (b2 :: bs2).length := hlenF
        have ho := openStrip_mem hbs' hts' hfs' hlenT' hlenF'
        dsimp only [stripLoop]
        exact carry_open_word hb ht hf hv0 ho

theorem strip_loop_eq_faces
    (v0 : Mat2F5) (bottom top far : List Mat2F5)
    (hv0 : v0 ∈ binaryIcosahedral2I)
    (hb : ∀ x ∈ bottom, x ∈ binaryIcosahedral2I)
    (ht : ∀ x ∈ top, x ∈ binaryIcosahedral2I)
    (hf : ∀ x ∈ far, x ∈ binaryIcosahedral2I)
    (hlenT : top.length = bottom.length) (hlenF : far.length = bottom.length) :
    stripLoop v0 bottom top far = faceProduct v0 bottom top far := by
  induction bottom generalizing v0 top far with
  | nil =>
    cases top with
    | nil =>
      cases far with
      | nil => rfl
      | cons _ _ => simp at hlenF
    | cons _ _ => simp at hlenT
  | cons b bs ih =>
    cases top with
    | nil => simp at hlenT
    | cons t ts =>
      cases far with
      | nil => simp at hlenF
      | cons f fs =>
        have hb' : ∀ x ∈ bs, x ∈ binaryIcosahedral2I :=
          fun x hx => hb x (List.mem_cons_of_mem b hx)
        have ht' : ∀ x ∈ ts, x ∈ binaryIcosahedral2I :=
          fun x hx => ht x (List.mem_cons_of_mem t hx)
        have hf' : ∀ x ∈ fs, x ∈ binaryIcosahedral2I :=
          fun x hx => hf x (List.mem_cons_of_mem f hx)
        have hlenT' : ts.length = bs.length := by simpa using hlenT
        have hlenF' : fs.length = bs.length := by simpa using hlenF
        rw [stripLoop_step hv0 (hb b List.mem_cons_self) (ht t List.mem_cons_self)
            (hf f List.mem_cons_self) hb' ht' hf' hlenT' hlenF',
          ih f ts fs (hf f List.mem_cons_self) hb' ht' hf' hlenT' hlenF']
        rfl

theorem fib_ge_one (n : ℕ) (hn : 1 ≤ n) : 1 ≤ fib n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have h := ih hk
      rw [show fib (k + 2) = fib (k + 1) + fib k from rfl]
      exact le_trans h (Nat.le_add_right _ _)

theorem fib_succ_ge (n : ℕ) (hn : 1 ≤ n) : fib n ≤ fib (n + 1) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [show fib (k + 2) = fib (k + 1) + fib k from rfl]
    exact Nat.le_add_right _ _

theorem fib_ratio_ge_one (n : ℕ) (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (fib (n + 1) : ℝ) / fib n := by
  have hpos : (0 : ℝ) < fib n := by exact_mod_cast fib_ge_one n hn
  rw [one_le_div hpos]
  exact_mod_cast fib_succ_ge n hn

theorem fib_ratio_step (n : ℕ) (hn : 1 ≤ n) :
    (fib (n + 2) : ℝ) / fib (n + 1) =
      mobiusReal ((fib (n + 1) : ℝ) / fib n) := by
  have hn1 : 1 ≤ n + 1 := by omega
  have hpos : (0 : ℝ) < fib n := by exact_mod_cast fib_ge_one n hn
  have hpos1 : (0 : ℝ) < fib (n + 1) := by exact_mod_cast fib_ge_one (n + 1) hn1
  unfold mobiusReal
  field_simp [hpos.ne', hpos1.ne']
  norm_cast

theorem mobiusReal_defect {x : ℝ} (hx : 0 < x) :
    |mobiusReal x - phi| = |x - phi| / (x * phi) := by
  have hxφ : 0 < x * phi := mul_pos hx phi_pos
  have hdiff : mobiusReal x - mobiusReal phi = (phi - x) / (x * phi) := by
    unfold mobiusReal
    field_simp [hx.ne', phi_ne_zero]
    ring
  rw [mobiusReal_fixed_phi] at hdiff
  rw [hdiff, abs_div, abs_of_pos hxφ, abs_sub_comm]

theorem phi_sub_one_eq_inv : phi - 1 = phi⁻¹ := by
  field_simp [phi_ne_zero]
  linarith [phi_sq]

theorem fib_ratio_defect_le (n : ℕ) (hn : 1 ≤ n) :
    |(fib (n + 1) : ℝ) / fib n - phi| ≤ phi⁻¹ ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [fib]
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr phi_bounds.1), phi_sub_one_eq_inv]
  | succ n hn ih =>
    have hr : 0 < (fib (n + 1) : ℝ) / fib n :=
      div_pos (by exact_mod_cast fib_ge_one (n + 1) (by omega))
        (by exact_mod_cast fib_ge_one n hn)
    have hge := fib_ratio_ge_one n hn
    have hEq :
        |(fib (n + 2) : ℝ) / fib (n + 1) - phi| =
          |(fib (n + 1) : ℝ) / fib n - phi| /
            (((fib (n + 1) : ℝ) / fib n) * phi) := by
      rw [fib_ratio_step n hn, mobiusReal_defect hr]
    have hden : phi ≤ ((fib (n + 1) : ℝ) / fib n) * phi := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hge (le_of_lt phi_pos)
    have hdiv :
        |(fib (n + 1) : ℝ) / fib n - phi| / (((fib (n + 1) : ℝ) / fib n) * phi) ≤
          |(fib (n + 1) : ℝ) / fib n - phi| / phi :=
      div_le_div_of_nonneg_left (abs_nonneg _) phi_pos hden
    have hpow :
        |(fib (n + 1) : ℝ) / fib n - phi| / phi ≤ (phi⁻¹ ^ n) / phi :=
      div_le_div_of_nonneg_right ih (le_of_lt phi_pos)
    have hlast : (phi⁻¹ ^ n) / phi = phi⁻¹ ^ (n + 1) := by
      rw [div_eq_mul_inv, ← pow_succ]
    calc
      |(fib (n + 2) : ℝ) / fib (n + 1) - phi|
          = |(fib (n + 1) : ℝ) / fib n - phi| / (((fib (n + 1) : ℝ) / fib n) * phi) := hEq
      _ ≤ |(fib (n + 1) : ℝ) / fib n - phi| / phi := hdiv
      _ ≤ (phi⁻¹ ^ n) / phi := hpow
      _ = phi⁻¹ ^ (n + 1) := hlast

theorem mobius_ratio_arbitrarily_small :
    ∀ ε : ℝ, 0 < ε → ∃ n, 1 ≤ n ∧ |(fib (n + 1) : ℝ) / fib n - phi| < ε := by
  intro ε hε
  have hρ0 : (0 : ℝ) < phi⁻¹ := inv_pos.mpr phi_pos
  have hρ : phi⁻¹ < 1 := inv_lt_one_of_one_lt₀ phi_bounds.1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := ε) (y := phi⁻¹) hε hρ
  refine ⟨max n 1, le_max_right _ _, ?_⟩
  have hle := fib_ratio_defect_le (max n 1) (le_max_right _ _)
  have hpow : phi⁻¹ ^ (max n 1) < ε := by
    have hmono : phi⁻¹ ^ (max n 1) ≤ phi⁻¹ ^ n :=
      pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ) (le_max_left _ _)
    exact lt_of_le_of_lt hmono hn
  exact lt_of_le_of_lt hle hpow

theorem mobius_orbit_misses_fixed_ray (n : ℕ) :
    goldenResidual (mobiusIter n mobiusSeed) = negOnePow (n + 1) ∧
      goldenResidual (mobiusIter n mobiusSeed) ≠ 0 := by
  refine ⟨mobius_alternating_residual n, ?_⟩
  rw [mobius_alternating_residual]
  induction n with
  | zero => decide
  | succ n ih =>
    simpa [negOnePow] using neg_ne_zero.mpr ih

theorem mobius_square_in_2I :
    matPowZ matSigmaZ 2 = ⟨2, 1, 1, 1⟩ ∧
      matDetZ (matPowZ matSigmaZ 2) = 1 ∧
      (⟨2, 1, 1, 1⟩ : Mat2F5) ∈ binaryIcosahedral2I := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matPowZ_sigma 1]
    simp [fibZ]
  · rw [matPowZ_sigma 1]
    simp [fibZ, matDetZ]
  · decide

theorem mobius_square_acts_as_two_steps :
    mobiusIter 2 mobiusSeed = mobiusStep (mobiusStep mobiusSeed) ∧
      mobiusStep (mobiusStep mobiusSeed) = ⟨3, 2⟩ := by
  refine ⟨rfl, ?_⟩
  simp [mobiusStep, mobiusSeed]

end PhysicsTree.Gauge

