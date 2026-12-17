import PhysicsTree.Gauge.SigmaTowerAveraging

/-!
# Exact spectrum and golden gap of the affine E₈ McKay operator

The nine Kac marks give the stationary weights `π_i = d_i² / 120` of the
bipartite Markov step `P_{ij} = A_{ij} d_j / (2 d_i)` on the affine E₈ tree.

Here we verify the complete nine-point spectrum
  `{1, φ/2, 1/2, (φ - 1)/2, 0, -(φ - 1)/2, -1/2, -φ/2, -1}`
using exact `ℤ[φ]` eigenvectors pushed to `ℝ`. Three consequences follow:
1. The raw step `P` has eigenvalue `-1` on the alternating mode and does not
   equilibrate (`raw_bipartite_oscillation`).
2. The Dirichlet form `⟨f, (I - P) f⟩_π = (1/2) ∑ π_i P_{ij} (f_i - f_j)²` has
   exact spectral gap `ψ² / 2 = (2 - φ) / 2` on mean-zero functions, attained on
   the `φ/2` mode (`dirichlet_spectral_gap`, `dirichlet_gap_sharp`).
3. The lazy step `P_lazy = (I + P) / 2` contracts `L²(π)` variance exponentially
   at rate `(1 - ψ² / 4)²` (`lazy_variance_contraction`, `lazy_variance_tendsto_zero`).

This is spectral homogenization on the nine-node McKay shell, not continuum
spatial homogenization on `ℝ⁴`.
-/

namespace PhysicsTree.Gauge.SigmaTower.McKay

open PhysicsTree.Core PhysicsTree.Analytic

noncomputable section

/-- Weighted `L²(π)` inner product on the nine affine E₈ nodes. -/
def piInner (f h : Node → ℝ) : ℝ :=
  ∑ i : Node, weight i * f i * h i

theorem piInner_comm (f h : Node → ℝ) : piInner f h = piInner h f := by
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem piInner_self_nonneg (f : Node → ℝ) : 0 ≤ piInner f f := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hw := (weight_pos i).le
  nlinarith [sq_nonneg (f i)]

theorem piInner_self_eq_zero_iff (f : Node → ℝ) : piInner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hterm : ∀ i : Node, weight i * f i * f i = 0 := by
      have h0 : ∀ i ∈ (Finset.univ : Finset Node), weight i * f i * f i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
          have hw := (weight_pos i).le
          nlinarith [sq_nonneg (f i)]).mp h
      exact fun i => h0 i (Finset.mem_univ i)
    funext i
    have hi : weight i * (f i) ^ 2 = 0 := by
      simpa [sq, mul_assoc] using hterm i
    have hsq : (f i) ^ 2 = 0 := (mul_eq_zero.mp hi).resolve_left (weight_pos i).ne'
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    simp [piInner]

theorem piInner_add_left (f₁ f₂ h : Node → ℝ) :
    piInner (f₁ + f₂) h = piInner f₁ h + piInner f₂ h := by
  simp only [piInner, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem piInner_add_right (f h₁ h₂ : Node → ℝ) :
    piInner f (h₁ + h₂) = piInner f h₁ + piInner f h₂ := by
  rw [piInner_comm, piInner_add_left, piInner_comm h₁ f, piInner_comm h₂ f]

theorem piInner_sub_left (f₁ f₂ h : Node → ℝ) :
    piInner (f₁ - f₂) h = piInner f₁ h - piInner f₂ h := by
  simp only [piInner, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem piInner_smul_left (c : ℝ) (f h : Node → ℝ) :
    piInner (c • f) h = c * piInner f h := by
  simp only [piInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem piInner_smul_right (c : ℝ) (f h : Node → ℝ) :
    piInner f (c • h) = c * piInner f h := by
  rw [piInner_comm, piInner_smul_left, piInner_comm]

theorem piInner_sum_left {ι : Type*} (s : Finset ι) (u : ι → Node → ℝ) (h : Node → ℝ) :
    piInner (∑ a ∈ s, u a) h = ∑ a ∈ s, piInner (u a) h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [piInner]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, piInner_add_left, ih, Finset.sum_insert ha]

theorem piInner_sum_right {ι : Type*} (s : Finset ι) (f : Node → ℝ) (u : ι → Node → ℝ) :
    piInner f (∑ a ∈ s, u a) = ∑ a ∈ s, piInner f (u a) := by
  rw [piInner_comm, piInner_sum_left]
  refine Finset.sum_congr rfl fun a _ => piInner_comm _ _

/-- Detailed balance makes `step` self-adjoint in `L²(π)`. -/
theorem piInner_step_symm (f h : Node → ℝ) :
    piInner f (step h) = piInner (step f) h := by
  simp only [piInner, step, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hdb := detailed_balance i j
  calc
    weight i * f i * (transition i j * h j) = (weight i * transition i j) * (f i * h j) := by ring
    _ = (weight j * transition j i) * (f i * h j) := by rw [hdb]
    _ = weight j * (transition j i * f i) * h j := by ring

/-- Graph Dirichlet form `(1/2) ∑ π_i P_{ij} (f_i - f_j)²`. -/
def dirichletForm (f : Node → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Node, ∑ j : Node, weight i * transition i j * (f i - f j) ^ 2

theorem dirichletForm_eq_piInner (f : Node → ℝ) :
    dirichletForm f = piInner f (f - step f) := by
  have h1 : ∑ i : Node, ∑ j : Node, weight i * transition i j * (f i) ^ 2 = piInner f f := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, (stochastic i).2, one_mul]
    ring
  have h2 : ∑ i : Node, ∑ j : Node, weight i * transition i j * (f j) ^ 2 = piInner f f := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm (i : Node) :
        weight i * transition i j * (f j) ^ 2 = weight j * transition j i * (f j) ^ 2 := by
      rw [detailed_balance i j]
    simp_rw [hterm, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, (stochastic j).2, one_mul]
    ring
  have h3 : ∑ i : Node, ∑ j : Node, weight i * transition i j * (f i * f j) = piInner f (step f) := by
    simp only [piInner, step, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hexp :
      (∑ i : Node, ∑ j : Node, weight i * transition i j * (f i - f j) ^ 2) =
        (∑ i : Node, ∑ j : Node, weight i * transition i j * (f i) ^ 2) +
        (∑ i : Node, ∑ j : Node, weight i * transition i j * (f j) ^ 2) -
        2 * (∑ i : Node, ∑ j : Node, weight i * transition i j * (f i * f j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [dirichletForm, hexp, h1, h2, h3]
  have hsub : piInner f (f - step f) = piInner f f - piInner f (step f) := by
    rw [piInner_comm, piInner_sub_left, piInner_comm f f, piInner_comm (step f) f]
  rw [hsub]
  ring

-- =====================================================================
-- Exact `ℤ[φ]` eigenvectors of the affine `E₈` adjacency matrix `A`
-- =====================================================================

private def bipartNeg (i : Node) (z : ZPhi) : ZPhi :=
  if i.val % 2 = 0 then z else zphiNeg z

private def adjValZ : Fin 9 → ZPhi
  | ⟨0, _⟩ => ⟨2, 0⟩
  | ⟨1, _⟩ => ⟨0, 1⟩
  | ⟨2, _⟩ => ⟨1, 0⟩
  | ⟨3, _⟩ => ⟨-1, 1⟩
  | ⟨4, _⟩ => ⟨0, 0⟩
  | ⟨5, _⟩ => ⟨1, -1⟩
  | ⟨6, _⟩ => ⟨-1, 0⟩
  | ⟨7, _⟩ => ⟨0, -1⟩
  | ⟨8, _⟩ => ⟨-2, 0⟩

private def adjVecPosZ : Fin 5 → List ZPhi
  | ⟨0, _⟩ => [⟨1, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩, ⟨4, 0⟩, ⟨5, 0⟩, ⟨6, 0⟩, ⟨4, 0⟩, ⟨2, 0⟩, ⟨3, 0⟩]
  | ⟨1, _⟩ => [⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩]
  | ⟨2, _⟩ => [⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  | ⟨3, _⟩ => [⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨-1, -1⟩, ⟨1, 1⟩]
  | ⟨4, _⟩ => [⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩]

private def adjVecZ (a : Fin 9) (i : Node) : ZPhi :=
  match a with
  | ⟨0, _⟩ => (adjVecPosZ 0).getD i.val zphiZero
  | ⟨1, _⟩ => (adjVecPosZ 1).getD i.val zphiZero
  | ⟨2, _⟩ => (adjVecPosZ 2).getD i.val zphiZero
  | ⟨3, _⟩ => (adjVecPosZ 3).getD i.val zphiZero
  | ⟨4, _⟩ => (adjVecPosZ 4).getD i.val zphiZero
  | ⟨5, _⟩ => bipartNeg i ((adjVecPosZ 3).getD i.val zphiZero)
  | ⟨6, _⟩ => bipartNeg i ((adjVecPosZ 2).getD i.val zphiZero)
  | ⟨7, _⟩ => bipartNeg i ((adjVecPosZ 1).getD i.val zphiZero)
  | ⟨8, _⟩ => bipartNeg i ((adjVecPosZ 0).getD i.val zphiZero)

private def zphiSumNodes (f : Node → ZPhi) : ZPhi :=
  (List.finRange 9).foldl (fun acc j => zphiAdd acc (f j)) zphiZero

private theorem adj_eigen_Z :
    ∀ (a : Fin 9) (i : Node),
      zphiSumNodes (fun j => if adjacent i j = 1 then adjVecZ a j else zphiZero) =
        zphiMul (adjValZ a) (adjVecZ a i) := by
  decide

private theorem zphiToReal_foldl_add (acc : ZPhi) (xs : List ZPhi) :
    zphiToReal (xs.foldl zphiAdd acc) = zphiToReal acc + (xs.map zphiToReal).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, zphiToReal_add]
    ring

private theorem zphiToReal_sumNodes (f : Node → ZPhi) :
    zphiToReal (zphiSumNodes f) = ∑ j : Node, zphiToReal (f j) := by
  have hfold : zphiSumNodes f = ((List.finRange 9).map f).foldl zphiAdd zphiZero := by
    unfold zphiSumNodes
    rw [List.foldl_map]
  rw [hfold, zphiToReal_foldl_add, zphiToReal_zero, zero_add, List.map_map]
  have hsum : ((List.finRange 9).map (zphiToReal ∘ f)).sum = ∑ j : Node, zphiToReal (f j) := by
    rw [Fin.sum_univ_def]
    rfl
  exact hsum

/-- Exact nine-point spectrum of the affine E₈ Markov operator `step`. -/
def eigenVal (a : Fin 9) : ℝ := zphiToReal (adjValZ a) / 2

/-- Exact nine eigenvectors of `step` in `L²(π)`. -/
def eigenVec (a : Fin 9) (i : Node) : ℝ := zphiToReal (adjVecZ a i) / mark i

theorem eigenVal_values :
    eigenVal 0 = 1 ∧
    eigenVal 1 = phi / 2 ∧
    eigenVal 2 = 1 / 2 ∧
    eigenVal 3 = (phi - 1) / 2 ∧
    eigenVal 4 = 0 ∧
    eigenVal 5 = -(phi - 1) / 2 ∧
    eigenVal 6 = -1 / 2 ∧
    eigenVal 7 = -phi / 2 ∧
    eigenVal 8 = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [eigenVal, adjValZ, zphiToReal] <;> ring

theorem eigenVal_strictAnti : StrictAnti eigenVal := by
  have hphi1 : (1 : ℝ) < phi := phi_bounds.1
  have hphi2 : phi < (2 : ℝ) := phi_bounds.2
  have hstep : ∀ k : Fin 8, eigenVal k.succ < eigenVal k.castSucc := by
    intro k
    fin_cases k <;>
      simp [eigenVal, adjValZ, zphiToReal] <;> linarith
  exact Fin.strictAnti_iff_succ_lt.mpr hstep

theorem eigenVal_injective : Function.Injective eigenVal :=
  eigenVal_strictAnti.injective

theorem eigenVec_zero_eq_one : eigenVec 0 = fun _ => 1 := by
  funext i
  fin_cases i <;> simp [eigenVec, adjVecZ, adjVecPosZ, mark, irrepDims2I, zphiToReal]

theorem step_eigenVec (a : Fin 9) : step (eigenVec a) = eigenVal a • eigenVec a := by
  funext i
  have hmark : ∀ j : Node, (0 : ℝ) < mark j := fun j => by
    have : 0 < mark j := by fin_cases j <;> decide
    exact_mod_cast this
  have hZ := congrArg zphiToReal (adj_eigen_Z a i)
  rw [zphiToReal_sumNodes, zphiToReal_mul] at hZ
  have hterm (j : Node) :
      transition i j * eigenVec a j =
        zphiToReal (if adjacent i j = 1 then adjVecZ a j else zphiZero) / (2 * mark i) := by
    unfold transition eigenVec
    have hadj : adjacent i j = 0 ∨ adjacent i j = 1 := by
      unfold adjacent
      split_ifs <;> simp
    rcases hadj with h0 | h1
    · simp [h0, zphiToReal_zero]
    · simp only [h1, ite_true, Nat.cast_one, one_mul]
      have hmj : (mark j : ℝ) ≠ 0 := (hmark j).ne'
      have hmi : (mark i : ℝ) ≠ 0 := (hmark i).ne'
      field_simp [hmj, hmi]
  calc
    step (eigenVec a) i = ∑ j : Node, transition i j * eigenVec a j := rfl
    _ = ∑ j : Node,
          zphiToReal (if adjacent i j = 1 then adjVecZ a j else zphiZero) / (2 * mark i) :=
      Finset.sum_congr rfl fun j _ => hterm j
    _ = (∑ j : Node, zphiToReal (if adjacent i j = 1 then adjVecZ a j else zphiZero)) /
          (2 * mark i) := (Finset.sum_div ..).symm
    _ = (zphiToReal (adjValZ a) * zphiToReal (adjVecZ a i)) / (2 * mark i) := by rw [hZ]
    _ = (eigenVal a • eigenVec a) i := by
      simp only [Pi.smul_apply, smul_eq_mul, eigenVal, eigenVec]
      ring

theorem piInner_eigenVec_orthog {a b : Fin 9} (hab : a ≠ b) :
    piInner (eigenVec a) (eigenVec b) = 0 := by
  have h1 : piInner (eigenVec a) (step (eigenVec b)) =
      eigenVal b * piInner (eigenVec a) (eigenVec b) := by
    rw [step_eigenVec b, piInner_smul_right]
  have h2 : piInner (step (eigenVec a)) (eigenVec b) =
      eigenVal a * piInner (eigenVec a) (eigenVec b) := by
    rw [step_eigenVec a, piInner_smul_left]
  have heq : (eigenVal a - eigenVal b) * piInner (eigenVec a) (eigenVec b) = 0 := by
    linarith [piInner_step_symm (eigenVec a) (eigenVec b)]
  exact (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr fun h => hab (eigenVal_injective h))

theorem eigenVec_normSq_pos (a : Fin 9) : 0 < piInner (eigenVec a) (eigenVec a) := by
  have h0 : eigenVec a 0 ≠ 0 := by
    have hphi : (0 : ℝ) < phi := phi_pos
    fin_cases a <;>
      simp [eigenVec, adjVecZ, adjVecPosZ, bipartNeg, mark, irrepDims2I, zphiToReal] <;>
      linarith
  have hle : weight 0 * eigenVec a 0 * eigenVec a 0 ≤ piInner (eigenVec a) (eigenVec a) := by
    unfold piInner
    exact Finset.single_le_sum
      (f := fun i : Node => weight i * eigenVec a i * eigenVec a i)
      (fun i _ => by
        have hw := (weight_pos i).le
        nlinarith [sq_nonneg (eigenVec a i)])
      (Finset.mem_univ (0 : Node))
  have hpos : 0 < weight 0 * eigenVec a 0 * eigenVec a 0 := by
    have hw := weight_pos 0
    have hsq : 0 < (eigenVec a 0) ^ 2 := sq_pos_of_ne_zero h0
    nlinarith
  exact lt_of_lt_of_le hpos hle

theorem eigenVec_linearIndependent : LinearIndependent ℝ eigenVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h0 : piInner (eigenVec a) (∑ b : Fin 9, c b • eigenVec b) = 0 := by
    rw [hc]
    simp [piInner]
  rw [piInner_sum_right] at h0
  have hsingle : (∑ b : Fin 9, piInner (eigenVec a) (c b • eigenVec b)) =
      c a * piInner (eigenVec a) (eigenVec a) := by
    rw [Finset.sum_eq_single a]
    · rw [piInner_smul_right]
    · intro b _ hba
      rw [piInner_smul_right, piInner_eigenVec_orthog hba.symm, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hsingle] at h0
  exact (mul_eq_zero.mp h0).resolve_right (eigenVec_normSq_pos a).ne'

/-- Spectral coefficient of `f` along the `a`-th affine E₈ eigenmode. -/
def coeff (f : Node → ℝ) (a : Fin 9) : ℝ :=
  piInner (eigenVec a) f / piInner (eigenVec a) (eigenVec a)

theorem expand_eigenVec (f : Node → ℝ) :
    f = ∑ a : Fin 9, coeff f a • eigenVec a := by
  let L : (Fin 9 → ℝ) →ₗ[ℝ] (Node → ℝ) :=
    { toFun := fun c => ∑ a : Fin 9, c a • eigenVec a
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, smul_smul] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext a
    exact Fintype.linearIndependent_iff.mp eigenVec_linearIndependent c hc a
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨c, hc⟩ := hsurj f
  have hf : f = ∑ a : Fin 9, c a • eigenVec a := hc.symm
  have hcoeff (a : Fin 9) : coeff f a = c a := by
    unfold coeff
    conv_lhs => rw [hf]
    rw [piInner_sum_right]
    rw [Finset.sum_eq_single a]
    · rw [piInner_smul_right]
      exact mul_div_cancel_right₀ _ (eigenVec_normSq_pos a).ne'
    · intro j _ hja
      rw [piInner_smul_right, piInner_eigenVec_orthog hja.symm, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  simp_rw [hcoeff]
  exact hf

theorem parseval (f : Node → ℝ) :
    piInner f f = ∑ a : Fin 9, (coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a) := by
  conv_lhs => rw [expand_eigenVec f]
  rw [piInner_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [piInner_sum_right, Finset.sum_eq_single a]
  · rw [piInner_smul_left, piInner_smul_right]
    ring
  · intro b _ hba
    rw [piInner_smul_left, piInner_smul_right, piInner_eigenVec_orthog hba.symm, mul_zero, mul_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- The stationary `π`-weighted mean of `f`. -/
def piMean (f : Node → ℝ) : ℝ := ∑ i : Node, weight i * f i

/-- The stationary `π`-weighted variance of `f`. -/
def piVar (f : Node → ℝ) : ℝ := piInner (f - fun _ => piMean f) (f - fun _ => piMean f)

theorem coeff_zero_eq_piMean (f : Node → ℝ) : coeff f 0 = piMean f := by
  have hnorm : piInner (eigenVec 0) (eigenVec 0) = 1 := by
    simp [piInner, eigenVec_zero_eq_one, normalized]
  unfold coeff piMean
  rw [hnorm, div_one, eigenVec_zero_eq_one]
  simp [piInner]

theorem piVar_eq_sum (f : Node → ℝ) :
    piVar f = ∑ a ∈ Finset.univ.erase (0 : Fin 9),
      (coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a) := by
  have hdiff : f - (fun _ => piMean f) =
      ∑ a ∈ Finset.univ.erase (0 : Fin 9), coeff f a • eigenVec a := by
    have hex := expand_eigenVec f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 9)), coeff_zero_eq_piMean,
      eigenVec_zero_eq_one] at hex
    funext i
    have hi := congrFun hex i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hi ⊢
    linarith
  unfold piVar
  rw [hdiff, piInner_sum_left]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [piInner_sum_right, Finset.sum_eq_single a]
  · rw [piInner_smul_left, piInner_smul_right]
    ring
  · intro b _ hba
    rw [piInner_smul_left, piInner_smul_right, piInner_eigenVec_orthog hba.symm, mul_zero, mul_zero]
  · intro hna
    exact absurd ha hna

/-- Exact golden spectral gap identity `1 - φ/2 = ψ² / 2`. -/
theorem one_sub_phi_half_eq_psi_sq_half : (1 : ℝ) - phi / 2 = psi ^ 2 / 2 := by
  have hpsi : psi = 1 - phi := by linarith [phi_add_psi]
  rw [hpsi]
  nlinarith [phi_sq]

theorem dirichletForm_eq_sum (f : Node → ℝ) :
    dirichletForm f = ∑ a ∈ Finset.univ.erase (0 : Fin 9),
      (1 - eigenVal a) * (coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a) := by
  rw [dirichletForm_eq_piInner]
  have hstep : step f = ∑ a : Fin 9, (eigenVal a * coeff f a) • eigenVec a := by
    have hex := expand_eigenVec f
    have hlin : ∀ (s : Finset (Fin 9)) (g : Fin 9 → Node → ℝ),
        step (∑ a ∈ s, g a) = ∑ a ∈ s, step (g a) := by
      classical
      intro s g
      induction s using Finset.induction_on with
      | empty => funext i; simp [step]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        funext i
        simp [step, mul_add, Finset.sum_add_distrib]
    have hsmul : ∀ (c : ℝ) (g : Node → ℝ), step (c • g) = c • step g := by
      intro c g
      funext i
      simp [step, Finset.mul_sum, mul_left_comm]
    conv_lhs => rw [hex]
    rw [hlin]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsmul, step_eigenVec, smul_smul, mul_comm]
  have hsub : f - step f = ∑ a : Fin 9, ((1 - eigenVal a) * coeff f a) • eigenVec a := by
    rw [hstep]
    conv_lhs => arg 1; rw [expand_eigenVec f]
    funext i
    simp [Finset.sum_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsub]
  conv_lhs => arg 1; rw [expand_eigenVec f]
  rw [piInner_sum_left]
  have hall : (∑ a : Fin 9, piInner (coeff f a • eigenVec a)
      (∑ b : Fin 9, ((1 - eigenVal b) * coeff f b) • eigenVec b)) =
      ∑ a : Fin 9, (1 - eigenVal a) * (coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [piInner_sum_right, Finset.sum_eq_single a]
    · rw [piInner_smul_left, piInner_smul_right]
      ring
    · intro b _ hba
      rw [piInner_smul_left, piInner_smul_right, piInner_eigenVec_orthog hba.symm,
        mul_zero, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [hall, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 9)), eigenVal_values.1]
  simp

/-- **Affine E₈ Poincaré / spectral-gap inequality**: the exact spectral gap of
`I - P` on the nine-node McKay shell is `ψ² / 2 = (2 - φ) / 2 > 0`. -/
theorem dirichlet_spectral_gap (f : Node → ℝ) :
    (psi ^ 2 / 2) * piVar f ≤ dirichletForm f := by
  rw [piVar_eq_sum, dirichletForm_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have hle : eigenVal a ≤ phi / 2 := by
    have h1 : (1 : Fin 9) ≤ a := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne ha0)
    have hcmp := eigenVal_strictAnti.antitone h1
    rwa [eigenVal_values.2.1] at hcmp
  have hgap : psi ^ 2 / 2 ≤ 1 - eigenVal a := by
    rw [← one_sub_phi_half_eq_psi_sq_half]
    linarith
  have hnonneg : 0 ≤ (coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a) :=
    mul_nonneg (sq_nonneg _) (eigenVec_normSq_pos a).le
  calc
    psi ^ 2 / 2 * ((coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a))
        ≤ (1 - eigenVal a) * ((coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a)) :=
      mul_le_mul_of_nonneg_right hgap hnonneg
    _ = (1 - eigenVal a) * (coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a) := by ring

/-- The spectral gap `ψ² / 2` is attained on the `φ/2` eigenmode `eigenVec 1`. -/
theorem dirichlet_gap_sharp :
    0 < piVar (eigenVec 1) ∧
    dirichletForm (eigenVec 1) = (psi ^ 2 / 2) * piVar (eigenVec 1) := by
  have hmean : piMean (eigenVec 1) = 0 := by
    rw [← coeff_zero_eq_piMean, coeff, piInner_eigenVec_orthog (by decide), zero_div]
  have hvar : piVar (eigenVec 1) = piInner (eigenVec 1) (eigenVec 1) := by
    unfold piVar
    rw [hmean]
    simp [piInner]
  refine ⟨by rw [hvar]; exact eigenVec_normSq_pos 1, ?_⟩
  rw [dirichletForm_eq_piInner, step_eigenVec 1, eigenVal_values.2.1, hvar]
  have hsub : eigenVec 1 - (phi / 2) • eigenVec 1 = (psi ^ 2 / 2) • eigenVec 1 := by
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← one_sub_phi_half_eq_psi_sq_half]
    ring
  rw [hsub, piInner_smul_right]

/-- The raw bipartite step `step` oscillates with period 2 on `eigenVec 8` (`λ = -1`). -/
theorem raw_bipartite_oscillation (n : ℕ) :
    step^[n] (eigenVec 8) = ((-1 : ℝ) ^ n) • eigenVec 8 ∧
    piVar (step^[n] (eigenVec 8)) = piVar (eigenVec 8) ∧
    0 < piVar (eigenVec 8) := by
  have hit : step^[n] (eigenVec 8) = ((-1 : ℝ) ^ n) • eigenVec 8 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hsmul : ∀ (c : ℝ) (g : Node → ℝ), step (c • g) = c • step g := by
        intro c g; funext i; simp [step, Finset.mul_sum, mul_left_comm]
      rw [hsmul, step_eigenVec 8, eigenVal_values.2.2.2.2.2.2.2.2, smul_smul, pow_succ, mul_comm]
  have hmean8 : piMean (eigenVec 8) = 0 := by
    rw [← coeff_zero_eq_piMean, coeff, piInner_eigenVec_orthog (by decide), zero_div]
  have hvar8 : piVar (eigenVec 8) = piInner (eigenVec 8) (eigenVec 8) := by
    unfold piVar
    rw [hmean8]
    simp [piInner]
  refine ⟨hit, ?_, by rw [hvar8]; exact eigenVec_normSq_pos 8⟩
  have hmean_n : piMean (step^[n] (eigenVec 8)) = 0 :=
    (mean_preserved (eigenVec 8) n).trans hmean8
  rw [hvar8]
  unfold piVar
  rw [hmean_n, hit]
  have hsub0 : ((-1 : ℝ) ^ n • eigenVec 8) - (fun _ => (0 : ℝ)) = (-1 : ℝ) ^ n • eigenVec 8 := by
    funext i; simp
  rw [hsub0, piInner_smul_left, piInner_smul_right]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  rw [← mul_assoc, hsq, one_mul]

/-- Lazy affine E₈ redistribution `P_lazy = (I + P) / 2`, which eliminates the
bipartite `-1` oscillation and contracts variance at the golden rate. -/
def lazyStep (f : Node → ℝ) (i : Node) : ℝ := (f i + step f i) / 2

theorem lazyStep_eigenVec (a : Fin 9) :
    lazyStep (eigenVec a) = ((1 + eigenVal a) / 2) • eigenVec a := by
  funext i
  have h := congrFun (step_eigenVec a) i
  simp only [lazyStep, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [h]
  ring

theorem lazyStep_mean_preserved (f : Node → ℝ) (n : ℕ) :
    piMean (lazyStep^[n] f) = piMean f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    set g := lazyStep^[k] f
    have hs : piMean (step g) = piMean g := mean_preserved g 1
    unfold piMean at hs ⊢
    unfold lazyStep
    have hsum : ∑ i : Node, weight i * ((g i + step g i) / 2) =
        (∑ i : Node, weight i * g i + ∑ i : Node, weight i * step g i) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum, hs]
    ring

theorem lazyStep_iterate_expand (f : Node → ℝ) (n : ℕ) :
    lazyStep^[n] f = ∑ a : Fin 9, (((1 + eigenVal a) / 2) ^ n * coeff f a) • eigenVec a := by
  have hlin : ∀ (s : Finset (Fin 9)) (g : Fin 9 → Node → ℝ),
      lazyStep (∑ a ∈ s, g a) = ∑ a ∈ s, lazyStep (g a) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => funext i; simp [lazyStep, step]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      funext i
      simp only [lazyStep, step, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
  have hsmul : ∀ (c : ℝ) (g : Node → ℝ), lazyStep (c • g) = c • lazyStep g := by
    intro c g
    funext i
    simp only [lazyStep, step, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Node, transition i j * (c * g j) = c * ∑ j : Node, transition i j * g j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring
  induction n with
  | zero => simpa using expand_eigenVec f
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hlin]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsmul, lazyStep_eigenVec, smul_smul, pow_succ]
    congr 1
    ring

/-- **Exponential variance contraction of the lazy McKay shell averaging**:
every non-constant mode decays by at least `1 - ψ²/4 ∈ (0, 1)` per step. -/
theorem lazy_variance_contraction (f : Node → ℝ) (n : ℕ) :
    0 < 1 - psi ^ 2 / 4 ∧ 1 - psi ^ 2 / 4 < 1 ∧
    piVar (lazyStep^[n] f) ≤ (1 - psi ^ 2 / 4) ^ (2 * n) * piVar f := by
  have hpsi2_pos : 0 < psi ^ 2 := by
    rw [psi_strict_contraction.2.2.1]
    exact pow_pos (inv_pos.mpr phi_pos) 2
  have hpsi2_lt1 : psi ^ 2 < 1 := by
    rw [psi_strict_contraction.2.2.1]
    exact psi_strict_contraction.2.2.2
  have hrate_pos : 0 < 1 - psi ^ 2 / 4 := by linarith
  have hrate_lt1 : 1 - psi ^ 2 / 4 < 1 := by linarith
  refine ⟨hrate_pos, hrate_lt1, ?_⟩
  have hcoeff (a : Fin 9) :
      coeff (lazyStep^[n] f) a = ((1 + eigenVal a) / 2) ^ n * coeff f a := by
    unfold coeff
    rw [lazyStep_iterate_expand f n, piInner_sum_right, Finset.sum_eq_single a]
    · rw [piInner_smul_right]
      exact mul_div_cancel_right₀ _ (eigenVec_normSq_pos a).ne'
    · intro b _ hba
      rw [piInner_smul_right, piInner_eigenVec_orthog hba.symm, mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [piVar_eq_sum, piVar_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [hcoeff a]
  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
  have hlo : -1 ≤ eigenVal a := by
    have h8 : a ≤ (8 : Fin 9) := Fin.le_last a
    have hcmp := eigenVal_strictAnti.antitone h8
    rwa [eigenVal_values.2.2.2.2.2.2.2.2] at hcmp
  have hhi : eigenVal a ≤ phi / 2 := by
    have h1 : (1 : Fin 9) ≤ a := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne ha0)
    have hcmp := eigenVal_strictAnti.antitone h1
    rwa [eigenVal_values.2.1] at hcmp
  have hnonneg_lam : 0 ≤ (1 + eigenVal a) / 2 := by linarith
  have hle_lam : (1 + eigenVal a) / 2 ≤ 1 - psi ^ 2 / 4 := by
    have := one_sub_phi_half_eq_psi_sq_half
    linarith
  have hpow : (((1 + eigenVal a) / 2) ^ n) ^ 2 ≤ (1 - psi ^ 2 / 4) ^ (2 * n) := by
    rw [← pow_mul, mul_comm n 2]
    exact pow_le_pow_left₀ hnonneg_lam hle_lam (2 * n)
  have hterm_nonneg : 0 ≤ (coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a) :=
    mul_nonneg (sq_nonneg _) (eigenVec_normSq_pos a).le
  calc
    (((1 + eigenVal a) / 2) ^ n * coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a)
        = (((1 + eigenVal a) / 2) ^ n) ^ 2 * ((coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a)) := by
      ring
    _ ≤ (1 - psi ^ 2 / 4) ^ (2 * n) * ((coeff f a) ^ 2 * piInner (eigenVec a) (eigenVec a)) :=
      mul_le_mul_of_nonneg_right hpow hterm_nonneg

theorem lazy_variance_tendsto_zero (f : Node → ℝ) :
    Filter.Tendsto (fun n : ℕ => piVar (lazyStep^[n] f)) Filter.atTop (nhds 0) := by
  have hrate := (lazy_variance_contraction f 0)
  have hsq_nonneg : 0 ≤ (1 - psi ^ 2 / 4) ^ 2 := sq_nonneg _
  have hsq_lt1 : (1 - psi ^ 2 / 4) ^ 2 < 1 := by nlinarith [hrate.1, hrate.2.1]
  have hpow_zero : Filter.Tendsto (fun n : ℕ => ((1 - psi ^ 2 / 4) ^ 2) ^ n * piVar f)
      Filter.atTop (nhds 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hsq_nonneg hsq_lt1).mul_const (piVar f)
  refine squeeze_zero (fun n => piInner_self_nonneg _) (fun n => ?_) hpow_zero
  simpa [pow_mul] using (lazy_variance_contraction f n).2.2

end

end PhysicsTree.Gauge.SigmaTower.McKay
