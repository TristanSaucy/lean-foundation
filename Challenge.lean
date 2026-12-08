/-
  Challenge.lean
  ==============

  The statement of `Foundation.foundation_pulls_away_all_axioms`, maintained
  apart from the proof in `Foundation.lean`. This file is not imported by the
  library. Its proof is `sorry` on purpose: the comparator compares the
  statement, and the frozen bytes are `challenge/foundation.ndjson`.
-/

import PhysicsTree.Core.Distinction
import PhysicsTree.Core.Sigma
import PhysicsTree.Core.ZPhi
import PhysicsTree.Core.Closure
import PhysicsTree.Core.Ultrametric
import PhysicsTree.Core.Hierarchy
import PhysicsTree.Core.McKay
import PhysicsTree.Core.IcosianShell
import PhysicsTree.Core.BlindParticles

namespace Foundation

open PhysicsTree.Core

theorem foundation_pulls_away_all_axioms :
    (Mark.High ≠ Mark.Low) ∧
    (∀ r : BinRule2, (isLivingRule r && isCanonicalOrientation r) = true ↔ r = sigmaBinRule) ∧
    (∀ n : Nat, (wOrbit n).length = fib (n + 2)) ∧
    (∀ n : Nat, wOrbit (n + 1) = centralPal n ++ flipFlopPair n ∧
                revWord (centralPal n) = centralPal n) ∧
    (∀ n : Nat, matTraceZ (matPowZ matSigmaZ n) = lucasZ n ∧
                matDetZ (matPowZ matSigmaZ n) = negOnePow n) ∧
    (∀ n : Nat, zphiAdd (zphiPow phiZ n) (zphiPow psiZ n) = zphiOfInt (lucasZ n) ∧
                goldenResidual (mobiusIter n mobiusSeed) = negOnePow (n + 1)) ∧
    (∀ s : HSet, Acc memH s ∧ ¬ memH s s) ∧
    (∀ n : Nat, zeckSum (zeckIndices n) = n ∧ isZeckAdmissible (zeckIndices n) = true) ∧
    (∀ x : VSigma, Acc sigmaStep x ∧ isLayerZero (iterFn descent (layerRank x) x)) ∧
    (∀ w : Word, sigmaApply w = w ↔ w = []) ∧
    (∀ v0 v1 v2 p : Nat, boundary2TriangleCoeff v0 v1 v2 p = 0) ∧
    (∀ v0 v1 v2 v3 a b : Nat, boundary2TetraEdgeCoeff v0 v1 v2 v3 a b = 0) ∧
    (∀ (P : PointedDynamics) (f : Nat → P.D),
      f 0 = P.succZero → (∀ n : Nat, f (n + 1) = P.step (f n)) → ∀ n : Nat, f n = canonicalOrbit P n) ∧
    (∀ xs ys zs : Word, natMin (lcpLen xs ys) (lcpLen ys zs) ≤ lcpLen xs zs) ∧
    (∀ n : Nat, lcpLen (wOrbit n) (wOrbit (n + 1)) = fib (n + 2)) ∧
    (∀ n : Nat, fib n ≠ 4) ∧
    (dimSpacetime = 4 ∧ dimSpace = 3 ∧ dimTime = 1 ∧ dimSpacetime = dimSpace + dimTime ∧
     zeckIndices dimSpacetime = [4, 2]) ∧
    (energyRung = 7 ∧ massRung = 13 ∧ N_hier = 91 ∧ dimGSM = 12 ∧
     icosaShellDoF = 144 ∧ icosaShellDoF = dimGSM * dimGSM ∧ N_CC = 588 ∧ N_dbl = 183) ∧
    (dimKaluzaKlein = 5 ∧ dimKaluzaKlein = dimSpacetime + dimTime ∧ fib 6 = 8 ∧
     lucas 5 - lucas 3 = energyRung) ∧
    (cartanCatalog.filter (fun g => intEq (gutHierarchyIndex g) (Int.ofNat N_hier)) = [CartanFamily.A 4]) ∧
    (∀ k : Nat, 91 + (k + 6) < (k + 5) * (k + 7) * (k + 5)) ∧
    (isExactPisanoPeriod 9 24 = true) ∧
    (binaryIcosahedral2I.length = 120 ∧
     binaryIcosahedral2I.length = 2 * dimGSM * dimKaluzaKlein) ∧
    (listSumSq irrepDims2I = 120 ∧ listSum irrepDims2I = 30 ∧
     matVecInt affineE8Cartan (irrepDims2I.map Int.ofNat) = [0, 0, 0, 0, 0, 0, 0, 0, 0]) ∧
    (allBlindObs.length + threeStructuralAnchors.length = 45 ∧
     (allBlindObs.all fun id => optTermListEq (predictObsTerms id) (some (goldenObsTerms id))) = true) := sorry

end Foundation
