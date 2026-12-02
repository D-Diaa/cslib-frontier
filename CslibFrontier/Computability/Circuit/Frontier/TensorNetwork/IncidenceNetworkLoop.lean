/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkIndex
public import CslibFrontier.Computability.Complexity.Classes.CountingSimulation.TruncatedSum

/-!
# The modular loop over incidence networks

The parameters of each call to truncated contraction are fixed by the degree cap, the
number of variables and the sparse system. The loop computes residues modulo `2 ^ (n + 1)`.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.Complexity Finset

/-- The streamed modular sum of the constructed networks on the degree cap, variable count,
and sparse equation list. -/
@[expose] noncomputable def incidenceCount (c : ℕ × ℕ × List (List (List ℕ))) : ℕ :=
  CountingSimulation.truncSum incEntry
    (fun ((K, n, sys), i) => indexedNetwork K n sys i)
    (fun (_, n, _) => 2 ^ (n + 1)) (fun (K, n, _) => arrayCount K n) c

/-- The computed residue lies below the modulus for every sparse input. -/
theorem incidenceCount_lt (K n : ℕ) (sys : List (List (List ℕ))) :
    incidenceCount (K, n, sys) < 2 ^ (n + 1) := by
  rw [incidenceCount, CountingSimulation.truncSum_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

end Cslib.Circuits.Frontier.IncidenceNetwork
