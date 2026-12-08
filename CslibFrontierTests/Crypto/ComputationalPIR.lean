/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic
import CslibFrontier.Crypto.Protocols.PIR.Computational.Family
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Tests for Single-Server Computational PIR Foundations

Unconditional joint non-vacuity witnesses for `SingleServerCPIR`, `SingleServerCPIRFamily`,
`ChosenIndexAdversaryFamily.IsPPT` on growing `Fin ((n + 1) ^ 2)` index types, and row-major /
one-hot wire helpers, plus a negative correctness check, using plain module imports (no
`import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.PIR.Computational

/-- Trivial whole-database download protocol viewed as a `SingleServerCPIR (Fin n) Bool`. -/
private def trivialDownloadCPIR (n : ℕ) : SingleServerCPIR (Fin n) Bool where
  query _ _ := pure ([], [])
  answer _ x _ := List.ofFn x
  reconstruct _ i _ ans := ans.getD i.val false

/-- Unconditional joint non-vacuity witness for `SingleServerCPIR`: the trivial download
protocol satisfies `IsCorrect`, `IsStatCorrect 0`, `IsCompPrivate`, `IsChosenIndexPrivate`,
and `HasCommBound (fun _ => n)`. -/
example (n : ℕ) :
    let P := trivialDownloadCPIR n
    P.IsCorrect ∧ P.IsStatCorrect 0 ∧ P.IsCompPrivate ∧
      P.IsChosenIndexPrivate (encFinEnum (Fin n)) ∧ P.HasCommBound (fun _ => n) := by
  intro P
  have hcorr : P.IsCorrect := by
    intro k x i
    simp [P, trivialDownloadCPIR, SingleServerCPIR.run, pmf_norm, List.getD_eq_getElem?_getD]
  have hpriv : P.IsChosenIndexPrivate (encFinEnum (Fin n)) :=
    Game.Indistinguishable.refl (fun A k => ProbComp.eval (P.chosenIndexGame A false k)) _
  refine ⟨hcorr, hcorr.isStatCorrect_zero, hpriv.isCompPrivate, hpriv, ?_⟩
  intro k x i r q hsupp
  simp only [P, trivialDownloadCPIR, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hsupp
  rcases hsupp with ⟨rfl, rfl⟩
  simp [P, trivialDownloadCPIR]

/-- Non-vacuity of `SingleServerCPIRFamily.ofSeq` and `ChosenIndexAdversaryFamily.IsPPT` over
growing index types `Fin ((n + 1) ^ 2)`. -/
example :
    let F := SingleServerCPIRFamily.ofSeq fun n => trivialDownloadCPIR ((n + 1) ^ 2)
    let A : ChosenIndexAdversaryFamily (fun n => Fin ((n + 1) ^ 2)) :=
      { choose := fun n =>
          pure ((⟨0, by positivity⟩, ⟨(n + 1) ^ 2 - 1, Nat.sub_lt (by positivity) one_pos⟩), [])
        guess := fun _ _ q => pure (q.headD false) }
    F.IsCorrect ∧ F.HasCommBound (fun n => (n + 1) ^ 2) ∧
      A.IsPPT (fun n => encFinNat ((n + 1) ^ 2)) ∧ ∀ n, 1 ≤ n → 0 ≠ (n + 1) ^ 2 - 1 := by
  intro F A
  have hcorr : F.IsCorrect := SingleServerCPIRFamily.isCorrect_ofSeq fun n k x i => by
    simp [trivialDownloadCPIR, SingleServerCPIR.run, pmf_norm, List.getD_eq_getElem?_getD]
  have hcomm : F.HasCommBound (fun n => (n + 1) ^ 2) :=
    SingleServerCPIRFamily.hasCommBound_ofSeq (Bs := fun n _ => (n + 1) ^ 2)
      fun n k x i r q hsupp => by
      simp only [trivialDownloadCPIR, pmf_norm, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hsupp
      rcases hsupp with ⟨rfl, rfl⟩
      simp [trivialDownloadCPIR]
  refine ⟨hcorr, hcomm, ⟨?_, ?_⟩, fun n hn => by
    have : 4 ≤ (n + 1) ^ 2 := by nlinarith
    omega⟩
  · have hval : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ 2 - 1) encUnary encNat := by
      have heq : (fun n : ℕ => (n + 1) ^ 2 - 1) = fun n => n * (n + 2) := by
        funext n
        exact Nat.sub_eq_of_eq_add (by ring)
      rw [heq]
      realize_ppt
    have _ : ComputableInPolyTime (fun n : ℕ => encNat ((n + 1) ^ 2 - 1)) encUnary encBits :=
      hval.encoding_comp
    unfold Encryption.encChoiceOut
    dsimp only [A]
    have hpure : ∀ n, ((fun ((a, b), st) =>
        ((encFinNat ((n + 1) ^ 2) a, encFinNat ((n + 1) ^ 2) b), st)) <$>
        (pure ((⟨0, by positivity⟩, ⟨(n + 1) ^ 2 - 1, Nat.sub_lt (by positivity) one_pos⟩), []) :
          ProbComp ((Fin ((n + 1) ^ 2) × Fin ((n + 1) ^ 2)) × List Bool))) =
        pure ((encNat 0, encNat ((n + 1) ^ 2 - 1)), []) := fun _ => rfl
    simp only [hpure]
    realize_ppt
  · unfold Encryption.encGuessInput
    dsimp only [A]
    realize_ppt

/-- Concrete check for `oneHotBits`, `oneHotNat`, and row-major `flatToMatrixDb` slicing. -/
example :
    oneHotBits 4 ⟨2, by decide⟩ = [false, false, true, false] ∧
    oneHotNat 4 2 = [false, false, true, false] ∧
    flatToMatrixIdx 3 ⟨5, by decide⟩ = (⟨1, by decide⟩, ⟨2, by decide⟩) := by
  decide

/-- Negative correctness check: a protocol that ignores the answer and always outputs `false` is
not `IsCorrect` on non-empty databases. -/
example :
    ¬ ({ query := fun _ _ => pure ([], [])
         answer := fun _ _ _ => []
         reconstruct := fun _ _ _ _ => false } : SingleServerCPIR (Fin 1) Bool).IsCorrect := by
  intro h
  have h1 := h 0 (fun _ => true) 0
  have := congrArg (fun p : PMF Bool => p false) h1
  simp [SingleServerCPIR.run, pmf_norm] at this
