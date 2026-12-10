/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.KEM.MLKEM.WordOracle

/-!
# Tests for Word-Level ML-KEM Oracles and PPT Simulation

1. Domain checks `isMLKEMGQuery` and `isMLKEMJQuery` accept canonical encoded pairs of expected
   lengths and reject mismatched lengths.
2. `mlkemCacheRep` commutes with `MLKEMRepresents.pure`.
3. `isOraclePPT_mlkemToFoWordAdversary` instantiates cleanly on an efficient `WordPKE` (`kpke`)
   with a trivial `IsOraclePPT` adversary.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open Turing.MultiTapeTM

namespace CslibFrontierTests.Crypto.MLKEMWordOracle

private def trivialPKE : WordPKE where
  msgLen _ := 2
  coinLen _ := 2
  ctLen _ := 4
  keyGen _ := pure ([true], [false])
  encDet _ _ _ r := r ++ [false, false]
  dec _ _ c := some (c.take 2)

example : isMLKEMGQuery trivialPKE (fun _ => 3) 0
    (encMLKEMPair ([true, false], [true, true, false])) = true := by
  dsimp only [isMLKEMGQuery]
  rw [mlkemPairDecoder.decode_enc]
  simp [trivialPKE]

example : isMLKEMGQuery trivialPKE (fun _ => 3) 0
    (encMLKEMPair ([true], [true, true, false])) = false := by
  dsimp only [isMLKEMGQuery]
  rw [mlkemPairDecoder.decode_enc]
  simp [trivialPKE]

example : isMLKEMJQuery trivialPKE (fun _ => 2) 0
    (encMLKEMPair ([true, false], [true, false, true])) = true := by
  dsimp only [isMLKEMJQuery]
  rw [mlkemPairDecoder.decode_enc]
  simp [trivialPKE]

example : isMLKEMJQuery trivialPKE (fun _ => 2) 0
    (encMLKEMPair ([true, false], [true, false, true, false, true])) = false := by
  dsimp only [isMLKEMJQuery]
  rw [mlkemPairDecoder.decode_enc]
  simp [trivialPKE]

example (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) (x : Bool) :
    MLKEMRepresents (mlkemCacheRep trivialPKE hkLen seedLen keyLen n) id
      (pure x) (pure x) :=
  MLKEMRepresents.pure x

example {P : WordPKE} (hP : P.IsEfficient)
    {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encProd encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ}
    (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkey : ComputableInPolyTime keyLen encUnary encUnary)
    {A : ℕ → List Bool → WordOracleComp MLKEMWordOp Bool} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) :=
  isOraclePPT_mlkemToFoWordAdversary hP hH hhk hseed hkey hA

end CslibFrontierTests.Crypto.MLKEMWordOracle
