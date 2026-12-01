/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Candidate lookup with a hole and a repeated endpoint

The candidate list is `[some false, none, some false, some true]`. Only the last candidate is
kept. The first occurrence is a representative even though it is dropped, the repetition is
rejected, and a missing ordinal differs from a zero bit of the retained candidate.
-/

namespace CslibFrontierTests.CandidateLookup

open Cslib Cslib.RowCompression Cslib.RowCompression.CandidateRow
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

private def row : CandidateRow (Finset.univ : Finset Bool) (fun _ _ _ => 0) where
  terms _ := 4
  term _ c := match c with
    | 0 | 2 => some false
    | 3 => some true
    | _ => none
  keep _ c := c == 3
  mem _ _ _ _ _ := Finset.mem_univ _
  cover _ _ _ := rfl

private abbrev cap : ℕ → ℕ := fun _ => 2

private theorem cand_zero (c : ℕ) : row.cand cap 0 c = row.term 0 c := by
  simp [cand, oldLen, candPos]

private abbrev RepQuery := Option (ℕ ⊕ ℕ × ℕ)
private abbrev encRepQuery : RepQuery ↪ List Bool := encOption (encSum encNat Proc.encBoundPos)

private theorem valid_space :
    ComputableInSpace (fun c : ℕ => some (.inl c)) encNat encRepQuery
      fun c => (encNat c).length :=
  budget_optionSome (budget_sumInl (budget_id (.refl _)))

private theorem equal_space :
    ComputableInSpace (fun p : ℕ × ℕ => some (.inr p)) Proc.encBoundPos encRepQuery
      fun p => (Proc.encBoundPos p).length :=
  budget_optionSome (budget_sumInr (budget_id (.refl _)))

open Classical in
private noncomputable def repOracle : RepQuery → Nat → Bool × Nat
  | none, s => (true, s)
  | some (.inl c), s => ((row.cand cap 0 c).isSome, s)
  | some (.inr (c, i)), s =>
    (decide (row.cand cap 0 i ≠ none ∧ row.cand cap 0 i = row.cand cap 0 c), s)

open Classical in
private theorem rep_run (c : ℕ) :
    ((repProc none valid_space equal_space).script c).run repOracle 17 =
      (decide (IsRep (row.cand cap 0) c), 17) := by
  refine run_repProc (X := row) (n := cap) (j := 0) none valid_space equal_space rfl rfl ?_
  intro i _
  rw [repOracle, Prod.mk.injEq]
  exact ⟨Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]), rfl⟩

example : ((repProc none valid_space equal_space).script 0).run repOracle 17 = (true, 17) := by
  rw [rep_run]
  simp only [Prod.mk.injEq, and_true, IsRep, cand_zero, decide_eq_true_eq]
  simp [row]

example : ((repProc none valid_space equal_space).script 1).run repOracle 17 = (false, 17) := by
  rw [rep_run]
  simp only [Prod.mk.injEq, and_true, IsRep, cand_zero, decide_eq_false_iff_not]
  simp [row]

example : ((repProc none valid_space equal_space).script 2).run repOracle 17 = (false, 17) := by
  rw [rep_run]
  simp only [Prod.mk.injEq, and_true, decide_eq_false_iff_not]
  intro h
  exact h.2 0 (by decide) (by rw [cand_zero, cand_zero]; rfl)

private theorem keep_space :
    ComputableInSpace (fun c : ℕ => some c) encNat (encOption encNat)
      fun c => (encNat c).length :=
  budget_optionSome (budget_id (.refl _))

private def keepOracle (q : Option ℕ) (s : Nat) : Bool × Nat :=
  (q.elim true (row.keep 0), s)

private theorem bit_run (o bit : ℕ) :
    ((keptBitProc none keep_space).script ((4, o), bit)).run keepOracle 17 =
      ((nthCand 4 (fun c => row.keep 0 c = true) o).map (fun c => c.testBit bit), 17) :=
  run_keptBitProc (X := row) (n := cap) (j := 0) none keep_space o bit rfl (fun _ _ => rfl)

example : ((keptBitProc none keep_space).script ((4, 0), 0)).run keepOracle 17 =
    (some true, 17) := by
  rw [bit_run]
  simp [nthCand, row, List.range_succ]

example : ((keptBitProc none keep_space).script ((4, 0), 2)).run keepOracle 17 =
    (some false, 17) := by
  rw [bit_run]
  simp [nthCand, row, List.range_succ, Nat.testBit]

example : ((keptBitProc none keep_space).script ((4, 1), 0)).run keepOracle 17 = (none, 17) := by
  rw [bit_run]
  simp [nthCand, row, List.range_succ]

example :
    (((keptBitProc none keep_space).script ((4, 0), 2)).run keepOracle 17).1.isSome =
      (row.pos cap 1 0).isSome := by
  refine isSome_run_keptBitProc (X := row) (n := cap) (j := 0)
    none keep_space 0 2 rfl (fun _ _ => rfl) ?_
  intro c _ hk
  have hc : c = 3 := by simpa [row] using hk
  subst c
  simp only [IsRep, cand_zero]
  refine ⟨by decide, fun i hi => ?_⟩
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> decide

end CslibFrontierTests.CandidateLookup
