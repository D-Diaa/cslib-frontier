/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.PIR.Computational.PartitionedSecurity

/-!
# Tests for Two-Hop Adaptive cPIR Composition & LWE Partitioned Instantiation

External-module unconditional 3-color non-vacuity and Cuckoo-contrast witnesses for
`CslibFrontier.Crypto.Protocols.PIR.Computational.PartitionedSecurity`.
-/

namespace CslibFrontierTests.Crypto.ComputationalPIRPartitionedSecurity

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PIR.Computational Cslib.Probability
open scoped BigOperators

/-- Concrete 3-color (`P = 3`) `lwePartitionedCPIR` witness on a 12-block database
(`r = ![2, 2, 2]`, `col = ![2, 2, 2]`, `n = 2`, `w = 8`, `η = 1`, `B = 1`): jointly witnesses
`isCorrect_lwePartitionedCPIR`, exact 1-scan work `12 < 36` against 3-hash Cuckoo replication,
zero batch failure probability, additive wire bound `288`, two-hop adaptive recovery via
`palette2_partitioned_twoHopRun_correct`, and direct plain `twoHopRun_correct` on
`lweBlockMatrixCPIR`. -/
example
    (D₁ D₂ : PartitionedDB 3 (fun c : Fin 3 =>
      Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c)) (Fin (2 ^ 1)))
    (i₁ : (c : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c))
    (nextIdx : (Fin 3 → Fin (2 ^ 1)) →
      (c : Fin 3) → Fin ((![2, 2, 2] : Fin 3 → ℕ) c) × Fin ((![2, 2, 2] : Fin 3 → ℕ) c))
    (flatD₁ flatD₂ : Fin 2 × Fin 2 → Fin (2 ^ 1)) (fi₁ : Fin 2 × Fin 2)
    (flatNext : Fin (2 ^ 1) → Fin 2 × Fin 2) (κ : ℕ) :
    let r : Fin 3 → ℕ := ![2, 2, 2]
    let col : Fin 3 → ℕ := ![2, 2, 2]
    let S := lwePartitionedCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) r col 1
    let P := lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1
    let color : Fin 12 → Fin 3 := fun x => ⟨x.val / 4, by omega⟩
    (ProbComp.eval (batchRun S κ D₁ i₁) = PMF.pure (fun c => D₁ c (i₁ c))) ∧
      (∑ c : Fin 3, r c * col c = 12) ∧
      (∑ c : Fin 3, r c * col c < cuckooReplicationWork 3 12) ∧
      (∑ c : Fin 3, Fintype.card (colorFiber color c) = 12) ∧
      (batchFailureProb S κ D₁ i₁ = 0) ∧
      (∑ c : Fin 3, (col c + r c) * (2 + 1) * 8 = 288) ∧
      (ProbComp.eval (twoHopRun S.toSingleServerCPIR S.toSingleServerCPIR nextIdx κ
          D₁.toBatchFn D₂.toBatchFn i₁) =
        PMF.pure (fun c => D₂ c (nextIdx (fun c₁ => D₁ c₁ (i₁ c₁)) c))) ∧
      (ProbComp.eval (twoHopRun P P flatNext κ flatD₁ flatD₂ fi₁) =
        PMF.pure (flatD₂ (flatNext (flatD₁ fi₁)))) := by
  intro r col S P color
  have hmargin : ∀ c : Fin 3, ∀ _ : ℕ,
      1 < 8 ∧ 2 ^ (1 + 1) * (col c * (2 ^ 1 - 1) * 1) < 2 ^ 8 := fun c _ => by
    fin_cases c <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCorrect_lwePartitionedCPIR hmargin κ D₁ i₁
  · decide
  · exact sum_partition_lt_cuckoo_work (m := fun c => r c * col c) (by decide) (by decide)
      (by decide)
  · simpa [Fintype.card_fin] using partitionedDB_oneScan_work_eq color
  · exact batchFailureProb_eq_zero_of_isCorrect S
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c)) κ D₁ i₁
  · decide
  · exact palette2_partitioned_twoHopRun_correct S S nextIdx
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c))
      (fun c => isCorrect_lweBlockMatrixCPIR (hmargin c)) κ D₁ D₂ i₁
  · exact twoHopRun_correct P P flatNext
      (isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩)
      (isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩) κ flatD₁ flatD₂ fi₁

/-- Concrete `partitionedCPIR_beats_cuckoo_work` witness on `Fin 12` partitioned into 3 equal
4-item color fibers against 3-hash Cuckoo replication (`12 < 36`, exact failure probability `0`). -/
example (D : Fin 12 → Fin (2 ^ 1))
    (idx : (c : Fin 3) → colorFiber (fun x : Fin 12 => (⟨x.val / 4, by omega⟩ : Fin 3)) c)
    (κ : ℕ) :
    let color : Fin 12 → Fin 3 := fun x => ⟨x.val / 4, by omega⟩
    let S : PartitionedCPIR 3 (colorFiber color) (Fin (2 ^ 1)) :=
      { proto := fun c =>
          (lweBlockMatrixCPIR (fun _ => 2) (fun _ => 8) (fun _ => 1) 2 2 1).comap
            (fun x => (⟨(x.val.val % 4) / 2, by omega⟩, ⟨(x.val.val % 4) % 2, by omega⟩))
            (fun tbl p => tbl ⟨⟨c.val * 4 + p.1.val * 2 + p.2.val, by omega⟩, by
              apply Fin.ext; dsimp only [color]; omega⟩)
            id }
    (∑ c : Fin 3, Fintype.card (colorFiber color c) = 12) ∧
      (∑ c : Fin 3, Fintype.card (colorFiber color c) < cuckooReplicationWork 3 12) ∧
      (batchFailureProb S κ (partitionDB color D) idx = 0) := by
  intro color S
  have hcorr : ∀ c : Fin 3, (S.proto c).IsCorrect := fun c =>
    (isCorrect_lweBlockMatrixCPIR fun _ => ⟨by decide, by decide⟩).comap fun tbl x => by
      refine congrArg tbl (Subtype.ext (Fin.ext ?_))
      have hx : x.val.val / 4 = c.val := congrArg Fin.val x.property
      dsimp only
      omega
  have hbeat := partitionedCPIR_beats_cuckoo_work (k := 3) (by decide)
    (by simp [Fintype.card_fin]) color S hcorr
  simpa [Fintype.card_fin] using ⟨hbeat.1, hbeat.2.2.1, hbeat.2.2.2 κ D idx⟩

end CslibFrontierTests.Crypto.ComputationalPIRPartitionedSecurity
