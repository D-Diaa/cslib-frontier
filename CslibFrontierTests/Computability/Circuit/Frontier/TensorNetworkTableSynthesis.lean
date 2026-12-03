/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TableSynthesis

/-! Smoke tests for trivalent table synthesis, including a table with no exterior ports. -/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

example : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (N : OpenBitNetwork ℕ Empty V E), N.Trivalent ∧ N.volume ≤ 14 ∧ ∀ x, N.contraction x = 7 := by
  simpa using exists_trivalent_table (I := Empty) (fun _ => (7 : ℕ))

private def fourPortTable (x : Bool × Bool → Bool) : ℕ :=
  (x (false, false)).toNat + 2 * (x (false, true)).toNat +
    4 * (x (true, false)).toNat + 8 * (x (true, true)).toNat

-- The table has more than three ports and uses each position with a different weight.
example : ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (N : OpenBitNetwork ℕ (Bool × Bool) V E), N.Trivalent ∧ N.volume ≤ 224 ∧
    ∀ x, N.contraction x = fourPortTable x := by
  simpa [Nat.card_eq_fintype_card] using exists_trivalent_table fourPortTable

end Cslib.Circuits.Frontier.OpenBitNetwork
