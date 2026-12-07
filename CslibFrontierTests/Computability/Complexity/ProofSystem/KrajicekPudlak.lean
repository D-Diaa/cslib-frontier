/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.ProofSystem.KrajicekPudlak

/-!
# Tests for Krajíček–Pudlák (1989) optimal and p-optimal proof system sufficiency

Concrete finite witnesses exercising:
1. Encoding/decoding roundtrips for `DescBudget` and `cnfDecoder`.
2. Non-emptiness of both `BadDesc` (the trivial 0-tape halting description emitting the satisfiable
   empty CNF `[]` at budget `1`) and `GoodDesc` (at budget `0`, where the machine has not yet
   halted).
3. Client instantiations of `BadDesc_mem_NE`, `exists_isOptimal_UNSAT_of_NE_eq_coNE`,
   `exists_isPOptimal_UNSAT_of_E_eq_NE`, `NoOptimalProofSystem.NE_ne_coNE`, and
   `NoPOptimalProofSystem.E_ne_NE`.
-/

namespace CslibFrontierTests.KrajicekPudlak

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open Cslib.Complexity Cslib.Complexity.ProofSystem

/-! ### 1. Concrete encoding/decoding roundtrips -/

example :
    let trivDesc : Desc := { tapes := 0, q₀ := 0, table := [] }
    let sampleDB : DescBudget := ⟨trivDesc, 1⟩
    descBudgetDecoder.decode (encDescBudget sampleDB) = sampleDB :=
  descBudgetDecoder.decode_enc _

example : cnfDecoder.decode (encCNF ([] : CNF ℕ)) = [] :=
  cnfDecoder.decode_enc []

example : cnfDecoder.decode (encCNF ([[]] : CNF ℕ)) = [[]] :=
  cnfDecoder.decode_enc [[]]

/-! ### 2. Non-vacuity witnesses for `BadDesc` and `GoodDesc` -/

-- `trivDesc` halts in 1 step with output `[] = encCNF []`, which is satisfiable; thus
-- `encDescBudget ⟨trivDesc, 1⟩ ∈ BadDesc`.
example :
    let trivDesc : Desc := { tapes := 0, q₀ := 0, table := [] }
    encDescBudget ⟨trivDesc, 1⟩ ∈ BadDesc := by
  intro trivDesc
  refine ⟨[false, false, false, false], ?_, ?_⟩
  · rw [descBudgetDecoder.decode_enc]; rfl
  · have hrun : runWord trivDesc [] 1 = some [] := by
      simp [runWord, universal, simulate, stepOut, Universal.step, init, trivDesc]
    have hdec : cnfDecoder.decode [] = ([] : CNF ℕ) := cnfDecoder.decode_enc []
    have hmin : min ([false, false, false, false] : List Bool).length 1 = 1 := rfl
    have hunf : undelimit [false, false, false, false] = [] := rfl
    have hsat :
        SAT.verifier (([] : CNF ℕ), dropDelimited [false, false, false, false]) = true := rfl
    have henc : encCNF ([] : CNF ℕ) = [] := rfl
    simp only [badCheck, descBudgetDecoder.decode_enc, hmin, hunf, List.length_nil, Nat.zero_le,
      decide_true, hrun, Option.isSome_some, Option.getD_some, hdec, henc, hsat, Bool.and_self]

-- At budget `0`, `trivDesc` has not yet halted (`init trivDesc` is in state `some 0`), so
-- `runWord trivDesc π 0 = none` for every `π`, placing `encDescBudget ⟨trivDesc, 0⟩ ∈ GoodDesc`.
example :
    let trivDesc : Desc := { tapes := 0, q₀ := 0, table := [] }
    encDescBudget ⟨trivDesc, 0⟩ ∈ GoodDesc := by
  intro trivDesc
  rintro ⟨w, -, hchk⟩
  simp only [badCheck, descBudgetDecoder.decode_enc, Nat.min_zero] at hchk
  have hnone : runWord trivDesc (undelimit w) 0 = none := by
    simp [runWord, universal, simulate, init, trivDesc]
  rw [hnone] at hchk
  simp at hchk

/-! ### 3. Headline Krajíček–Pudlák theorems -/

example : BadDesc ∈ NE encBits :=
  BadDesc_mem_NE

example (h : ∀ A : Set (List Bool), A ∈ NE encBits → Aᶜ ∈ NE encBits) :
    ∃ P : ProofSystem encCNF UNSAT, P.IsOptimal :=
  exists_isOptimal_UNSAT_of_NE_eq_coNE h

example (h : E encBits = NE encBits) :
    ∃ P : ProofSystem encCNF UNSAT, P.IsPOptimal :=
  exists_isPOptimal_UNSAT_of_E_eq_NE h

example (h : NoOptimalProofSystem) :
    ∃ A : Set (List Bool), A ∈ NE encBits ∧ Aᶜ ∉ NE encBits :=
  h.NE_ne_coNE

example (h : NoPOptimalProofSystem) : E encBits ≠ NE encBits :=
  h.E_ne_NE

end CslibFrontierTests.KrajicekPudlak
