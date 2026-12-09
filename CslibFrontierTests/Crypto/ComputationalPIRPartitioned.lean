/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned
import CslibFrontier.Tactic.PPT

/-!
# Tests for Partitioned Batch Single-Server cPIR

Non-vacuity witnesses for `CslibFrontier.Crypto.Protocols.PIR.Computational.Partitioned` on a
concrete 3-color partition of `Fin 6` (`color x := ⟨x.val % 3, _⟩`) with whole-fiber download
per color:
- exact 1-scan fiber cardinality (`∑ c, |colorFiber color c| = 6`),
- `partitionDB` and `PartitionedCPIR.toSingleServerCPIR` exact zero-error correctness,
- `IsStatCorrectOn` (`δ = 0`), framed communication bound, uniform strict-PPT batch query
  sampling (`isPPTOn_batchServerQueryWord`), and asymptotic parallel privacy
  (`isCompPrivate_toSingleServerCPIR`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational

private def colorMod3 (x : Fin 6) : Fin 3 := ⟨x.val % 3, Nat.mod_lt _ (by decide)⟩

private noncomputable def trivialColorCPIR (c : Fin 3) :
    SingleServerCPIR (colorFiber colorMod3 c) Bool where
  query _ _ := pure ([], [])
  answer _ D _ := List.ofFn fun j : Fin (Fintype.card (colorFiber colorMod3 c)) =>
    D ((Fintype.equivFin (colorFiber colorMod3 c)).symm j)
  reconstruct _ i _ ans := ans.getD (Fintype.equivFin (colorFiber colorMod3 c) i).val false

private noncomputable def testPartitionedCPIR : PartitionedCPIR 3 (colorFiber colorMod3) Bool where
  proto := trivialColorCPIR

/-- Concrete 3-color witness on `Fin 6`: exact 1-scan work `6`, `partitionDB` zero-error
correctness, framed communication bound, PPT batch query sampling, and `IsCompPrivate`. -/
example (D : Fin 6 → Bool) (idx : (c : Fin 3) → colorFiber colorMod3 c) :
    (∑ c : Fin 3, Fintype.card (colorFiber colorMod3 c) = 6) ∧
    testPartitionedCPIR.toSingleServerCPIR.IsCorrectOn (partitionDB colorMod3 D).toBatchFn ∧
    testPartitionedCPIR.toSingleServerCPIR.IsStatCorrectOn (partitionDB colorMod3 D).toBatchFn
      (fun _ => 0) ∧
    testPartitionedCPIR.toSingleServerCPIR.HasCommBound
      (fun _ => ∑ c : Fin 3, (2 * Fintype.card (colorFiber colorMod3 c) + 2)) ∧
    IsPPTOn encUnary encBits (fun n => batchServerQueryWord testPartitionedCPIR n idx) ∧
    testPartitionedCPIR.toSingleServerCPIR.IsCompPrivate := by
  have hcorr : ∀ c : Fin 3, (testPartitionedCPIR.proto c).IsCorrect := fun c n x i => by
    rw [SingleServerCPIR.run_eq]
    simp [testPartitionedCPIR, trivialColorCPIR, List.getD,
      (Fintype.equivFin (colorFiber colorMod3 c) i).isLt]
  have hstat : ∀ c : Fin 3, (testPartitionedCPIR.proto c).IsStatCorrect 0 := fun c =>
    (hcorr c).isStatCorrect_zero
  have hcomm : ∀ c : Fin 3,
      (testPartitionedCPIR.proto c).HasCommBound (fun _ => Fintype.card (colorFiber colorMod3 c)) :=
    fun c n x i r q hsupp => by
      simp only [testPartitionedCPIR, trivialColorCPIR, ProbComp.eval_pure, PMF.support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨rfl, rfl⟩
      simp [testPartitionedCPIR, trivialColorCPIR]
  have hsq : ∀ c i n, (testPartitionedCPIR.proto c).serverQuery n i = pure [] := fun c i n => by
    rw [SingleServerCPIR.serverQuery_eq]
    simp [testPartitionedCPIR, trivialColorCPIR]
  have hpriv : ∀ c : Fin 3, (testPartitionedCPIR.proto c).IsCompPrivate := fun c i₀ i₁ => by
    simp only [hsq]
    exact ComputationallyIndistinguishable.refl _
  have hppt : ∀ c i, IsPPTOn encUnary encBits
      (fun n => (testPartitionedCPIR.proto c).serverQuery n i) := fun c i => by
    simp only [hsq]
    ppt
  have hstatOn : testPartitionedCPIR.toSingleServerCPIR.IsStatCorrectOn
      (partitionDB colorMod3 D).toBatchFn (fun _ => 0) := by
    simpa using isStatCorrectOn_toSingleServerCPIR testPartitionedCPIR hstat
      (partitionDB colorMod3 D)
  refine ⟨by simpa using partitionedDB_oneScan_work_eq colorMod3,
    isCorrectOn_toSingleServerCPIR testPartitionedCPIR hcorr (partitionDB colorMod3 D),
    hstatOn,
    hasCommBound_toSingleServerCPIR testPartitionedCPIR hcomm,
    isPPTOn_batchServerQueryWord testPartitionedCPIR idx fun c => hppt c (idx c),
    isCompPrivate_toSingleServerCPIR testPartitionedCPIR hpriv hppt⟩
