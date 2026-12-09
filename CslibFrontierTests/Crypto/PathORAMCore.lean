/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.PostProcess

/-!
# Concrete Witnesses and Boundary Checks for Path ORAM Core

Exercises `Cslib.Crypto.Protocols.ORAM.PathORAM` (`Tree`, `Core`, and `PostProcess`) on small
concrete parameter instances:

1. **Protocol execution (`L = 2, Z = 6, N = 4`):** non-vacuity of `PathORAMInvariant` via
   `initPathORAMState_invariant`, exact 3-step read/write output agreement (`![0, 42, 1]`) via
   `pathORAM_correct`, exact uniform physical access-pattern law via
   `pathORAM_accessPattern_oblivious`, and exact bucket/stash coupling with infinite-bucket ORAM
   via `pathORAM_eq_postProcess_infORAM`.
2. **Rooted-subtree overflow characterization (`L = 1`):** positive witness (`Z = 1, R = 0` with
   leaf loads `2, 2` exceeding capacity `3`) and negative boundary check (`Z = 2, R = 0` with
   zero overflow).
3. **Forced stash overflow (`L = 1, Z = 1, N = 4`):** deterministic positive stash length when
   total tree capacity `3 * Z = 3` is strictly smaller than `N = 4`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PathORAMCore

open Cslib.Probability.PMF (uniformOfFintype)
open Cslib.Crypto.Protocols.ORAM.PathORAM

private def sampleOps : Fin 3 → ORAMOp 4 ℕ :=
  ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩]

private def sampleMem : Fin 4 → ℕ :=
  fun a => a.val

private def samplePosMap : Fin 4 → Fin (2 ^ 2) :=
  fun a => a

/-- Concrete 3-step execution on `L = 2, Z = 6, N = 4`: outputs match `![0, 42, 1]` and
`PathORAMInvariant` holds on the final state. -/
example :
    let res := oramRun (some 6) (initPathORAMState (L := 2) 6 samplePosMap sampleMem)
      sampleOps ![2, 1, 3]
    res.outputs = ![0, 42, 1] ∧
      PathORAMInvariant 6 (evalMem sampleMem sampleOps).finalMem res.finalState := by
  have hcor := pathORAM_correct (initPathORAMState_invariant (L := 2) 6 samplePosMap sampleMem)
    sampleOps ![2, 1, 3]
  refine ⟨?_, hcor.2⟩
  rw [hcor.1]
  decide

/-- Concrete 3-step access-pattern obliviousness on `L = 2, Z = 6, N = 4`. -/
example :
    ((uniformOfFintype (Fin 4 → Fin (2 ^ 2))).bind fun pm =>
      (uniformOfFintype (Fin 3 → Fin (2 ^ 2))).map fun fr =>
        (oramRun (some 6) (initPathORAMState 6 pm sampleMem) sampleOps fr).accesses) =
      uniformOfFintype (Fin 3 → Fin (2 ^ 2)) :=
  pathORAM_accessPattern_oblivious (L := 2)
    (fun pm => (initPathORAMState 6 pm sampleMem).tree)
    (fun pm => (initPathORAMState 6 pm sampleMem).stash)
    sampleOps

/-- Concrete post-processing coupling check on `L = 2, Z = 6, N = 4`: `Z`-Path ORAM and
post-processed infinite-bucket ORAM produce identical accesses, outputs, and stash length `0`. -/
example :
    let zRes := oramRun (some 6) (initPathORAMState (L := 2) 6 samplePosMap sampleMem)
      sampleOps ![2, 1, 3]
    let infRes := oramRun none (initInfState (L := 2) samplePosMap sampleMem)
      sampleOps ![2, 1, 3]
    zRes.accesses = infRes.accesses ∧ zRes.outputs = infRes.outputs ∧
      zRes.finalState.stash.length =
        overflow 6 (fun v => (infRes.finalState.tree v).length) := by
  obtain ⟨hacc, houts, _, _, hstash⟩ :=
    pathORAM_eq_postProcess_infORAM (L := 2) (Z := 6) samplePosMap sampleMem sampleOps ![2, 1, 3]
  exact ⟨hacc, houts, hstash⟩

private lemma overflow_depth1 (Z : ℕ) (c : PathNode 1 → ℕ) :
    overflow Z c =
      (c (rootNode 1) + (c (leftChild (rootNode 1) (by decide)) - Z) +
        (c (rightChild (rootNode 1) (by decide)) - Z)) - Z := by
  have h0 : (rootNode 1).level.val < 1 := by decide
  have hL : ¬ (leftChild (rootNode 1) h0).level.val < 1 := by simp [leftChild, rootNode]
  have hR : ¬ (rightChild (rootNode 1) h0).level.val < 1 := by simp [rightChild, rootNode]
  rw [overflow, subtreeOverflow, WellFounded.Nat.fix_eq]
  simp only [h0, ↓reduceDIte]
  rw [WellFounded.Nat.fix_eq, WellFounded.Nat.fix_eq]
  simp only [hL, hR, ↓reduceDIte]

private def depthOneLeafLoad : PathNode 1 → ℕ :=
  fun v => if v.level.val = 1 then 2 else 0

/-- Positive Lemma 2 witness (`L = 1, Z = 1, R = 0`): leaf loads `2, 2` produce positive overflow
and therefore a rooted subtree of load `> Z * T.card`. -/
example :
    overflow 1 depthOneLeafLoad > 0 ∧
      ∃ T : RootSubtree 1, (∑ v ∈ T.nodes, depthOneLeafLoad v) > 1 * T.card + 0 := by
  have hgt : overflow 1 depthOneLeafLoad > 0 := by
    rw [overflow_depth1]
    decide
  exact ⟨hgt, (postProcess_stash_gt_iff_exists_rootSubtree 1 depthOneLeafLoad 0).mp hgt⟩

/-- Negative Lemma 2 boundary check (`L = 1, Z = 2, R = 0`): leaf loads `2, 2` fit without
overflow, so no rooted subtree exceeds `2 * T.card`. -/
example :
    overflow 2 depthOneLeafLoad = 0 ∧
      ¬ ∃ T : RootSubtree 1, (∑ v ∈ T.nodes, depthOneLeafLoad v) > 2 * T.card + 0 := by
  have hzero : overflow 2 depthOneLeafLoad = 0 := by
    rw [overflow_depth1]
    decide
  refine ⟨hzero, ?_⟩
  rw [← postProcess_stash_gt_iff_exists_rootSubtree]
  omega

/-- Forced stash overflow boundary witness (`L = 1, Z = 1, N = 4`): placing 4 blocks across the
two leaves of a depth-1 capacity-1 tree overflows into the stash with length `1`. -/
example :
    let pm : Fin 4 → Fin (2 ^ 1) := fun a => ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩
    (initPathORAMState (L := 1) 1 pm sampleMem).stash.length = 1 := by
  dsimp only
  rw [initPathORAMState, postProcess_stash_length_eq_overflow 1 _ rfl, overflow_depth1]
  decide

end CslibFrontierTests.Crypto.PathORAMCore
