/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Machines.AuxPDA.PrefixQuery

/-! # Prefix queries with a live register and an unrelated controller tape -/

set_option linter.privateModule false

namespace CslibFrontierTests.PrefixQuery

open Turing Turing.CountingAuxPDA Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

private abbrev request : List Bool × List Bool := ([true, false], [false])

private abbrev budget (p : List Bool × List Bool) :=
  (encBits p.1).length + Nat.log2 (encBits p.2).length

-- The query returns the physical suffix length. Its answer is ready to read at cell zero,
-- and a stack over a different alphabet and an unselected controller tape survive the run.
example :
    ∃ (k : ℕ) (Q : Type) (tm : MultiTapeTM (k + 1) Bool Q),
      let layout : Fin (k + 1 + 1) ↪ Fin (k + 1 + 1 + 1) := Fin.castSuccEmb
      let pre := frame (encBits request.1)
      let input := encBits request.2
      let cfg : AuxPDA.Cfg (k + 1 + 1 + 1) Bool Nat (InputPrefix.Control Q) input :=
        ⟨embed layout (InputPrefix.config pre (tm.initCfg (pre ++ input)))
          (fun _ _ => some true) (fun _ => 0), [3, 7]⟩
      ∃ t indices out, (prefixQuery tm layout).HaltsWithin t cfg ∧
        (prefixQuery tm layout).runBranch cfg indices = some out ∧
        out.stack = [3, 7] ∧
        out.tapes.workTapePos (layout (Fin.last k).castSucc) = 0 ∧
        out.tapes.workTapes (layout (Fin.last k).castSucc) = tapeOfList (encNat 1) ∧
        out.tapes.workTapeSymbols (Fin.last (k + 1 + 1)) = some true := by
  have hctx : CoversContext encBits encBits budget := .refl _
  obtain ⟨k, Q, _, tm, _, _, _, hquery⟩ :=
    exists_prefixQuery_of_inSpace (· = request) (budget request)
      (budget_inputLength hctx) hctx (fun p hp => hp ▸ by
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  obtain ⟨t, _, h⟩ := hquery request rfl
  let layout : Fin (k + 1 + 1) ↪ Fin (k + 1 + 1 + 1) := Fin.castSuccEmb
  obtain ⟨hclock, ⟨indices, ⟨_, hrun⟩, _⟩⟩ :=
    (h layout (fun _ _ => some true) (fun _ => 0)).2 ([3, 7] : List Nat)
  refine ⟨k, Q, tm, 2 * t, indices, _, hclock, hrun, rfl, ?_, ?_, ?_⟩
  · rw [embed_workTapePos_embed, InputPrefix.config_workTapePos]
    rfl
  · rw [embed_workTapes_embed, InputPrefix.config_workTapes]
    simp only [wordsCfg, Function.update_self]
    rfl
  · simp only [Cfg.workTapeSymbols]
    rw [embed_workTapes_of_notMem_range]
    rintro ⟨i, hi⟩
    exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val hi)

end CslibFrontierTests.PrefixQuery
