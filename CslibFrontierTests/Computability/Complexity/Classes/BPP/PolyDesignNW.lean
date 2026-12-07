/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.BPP.PolyDesignNW
import Mathlib.Data.Nat.Prime.Basic

/-!
# Tests for `Classes.BPP.PolyDesignNW`

Concrete evaluation checks and strict `module` client instantiations for the explicit polynomial
Nisan–Wigderson design, generator, overlap tables, next-bit predictor, and polynomial-time
certificates.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.BPP.PolyDesignNW

open Cslib Cslib.BitString Cslib.Complexity Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM

/-! ### Concrete evaluation of `evalPolyMod`, `polyOverlap`, `polyRestrict`, `polyNWGen` -/

example : evalPolyMod 0 2 5 1 = 0 := rfl

-- Over `ZMod 3`, `j = 5 = 2 + 1 * 3` represents `2 + x (mod 3)`.
example : evalPolyMod 3 1 5 0 = 2 := rfl
example : evalPolyMod 3 1 5 1 = 0 := rfl
example : evalPolyMod 3 1 5 2 = 1 := rfl

-- `j = 0` represents `0` and `j = 5` represents `2 + x`, agreeing only at `x = 1`.
example : polyOverlap 3 3 1 5 0 = [1] := rfl
example : polyOverlap 3 3 1 1 0 = [] := rfl

-- Seed with true bits at positions 2 and 7; block `j = 5` reads positions 2, 3, 7.
example :
    let parity : List Bool → Bool := fun w => w.foldl xor false
    let z : List Bool := [false, false, true, false, false, false, false, true, false]
    polyRestrict 3 3 1 5 z = [true, false, true] ∧
      polyNWGen 3 3 1 4 parity z = [false, true, true, false] ∧
      polyBuildTable 3 3 1 5 0 parity z = [false, true] := ⟨rfl, rfl, rfl⟩

/-! ### Agreement between executable primitives and abstract Nisan–Wigderson definitions -/

example (z : Fin 9 → Bool) :
    let parity : List Bool → Bool := fun w => w.foldl xor false
    List.ofFn (generator (polyNWDesign Nat.prime_three (le_refl 3) (by decide : 4 ≤ 3 ^ (1 + 1)))
      (fun u => parity (List.ofFn u)) z) =
      polyNWGen 3 3 1 4 parity (List.ofFn z) :=
  ofFn_generator_polyNWDesign Nat.prime_three (le_refl 3) (by decide) _ z

example : (polyOverlap 3 3 1 5 0).length ≤ 1 :=
  length_polyOverlap_le Nat.prime_three (le_refl 3) (by decide : 6 ≤ 3 ^ (1 + 1))
    (pos := ⟨5, by decide⟩) (j := ⟨0, by decide⟩) (by decide)

example (t : Trial 9 4) (inp : BitString 3) :
    let parity : List Bool → Bool := fun w => w.foldl xor false
    let tables := (List.range t.pos.val).map fun j =>
      polyBuildTable 3 3 1 t.pos.val j parity (List.ofFn t.seed)
    polyPredict 3 3 1 4 t.pos.val tables t.bit (List.ofFn t.pad) parity (List.ofFn inp) =
      trialGuess (polyNWDesign Nat.prime_three (le_refl 3) (by decide : 4 ≤ 3 ^ (1 + 1)))
        (fun u => parity (List.ofFn u)) (fun y => parity (List.ofFn y)) t inp :=
  polyPredict_eq_trialGuess Nat.prime_three (le_refl 3) (by decide) _ _ t inp

/-! ### Polynomial-time certificate instantiations -/

example :
    ComputableInPolyTime (fun z : List Bool => polyRestrict 3 3 1 5 z) encBits encBits := by
  exact computableInPolyTime_polyRestrict (.const 3) (.const 3) (.const 1) (.const 5) .id'

example :
    ComputableInPolyTime (fun p : ℕ => polyOverlap p 3 1 5 0) encUnary (encList encUnary) := by
  exact computableInPolyTime_polyOverlap .id' (.const 3) (.const 1) (.const 5) (.const 0)

end CslibFrontierTests.Computability.Complexity.Classes.BPP.PolyDesignNW
