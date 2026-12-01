/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Tasks
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import Mathlib.Tactic.FinCases

/-!
# Stored row task kinds

The kind of a row task distinguishes the bin, a copy bin with its symbol, and the three kinds
of indexed tasks. Case analysis on that representation uses space linear in the stored kind.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.RowKind

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

private def storedKind (m : ℕ) : RowKind (Fin (m + 1)) ≃ Option (Fin (m + 1) ⊕ Fin 3 × ℕ) where
  toFun
    | .bin => none
    | .copyBin j => some (.inl j)
    | .pilotCorr i => some (.inr (0, i))
    | .corr i => some (.inr (1, i))
    | .score i => some (.inr (2, i))
  invFun
    | none => .bin
    | some (.inl j) => .copyBin j
    | some (.inr (0, i)) => .pilotCorr i
    | some (.inr (1, i)) => .corr i
    | some (.inr (_, i)) => .score i
  left_inv k := by cases k <;> rfl
  right_inv k := by
    rcases k with _ | (j | ⟨tag, i⟩)
    · rfl
    · rfl
    · fin_cases tag <;> rfl

/-- An option tag for bin versus other tasks, then a sum tag for a copy symbol or a framed
three-way kind tag followed by a binary index. The index tags are pilot correction, correction,
and score in that order. -/
noncomputable def encoding (m : ℕ) : RowKind (Fin (m + 1)) ↪ List Bool :=
  (storedKind m).toEmbedding.trans
    (encOption (encSum (encFinite (Fin (m + 1))) (encPair (encFinite (Fin 3)) encNat)))

/-- Dispatch on the stored kind. The bin case is constant, and the copy-bin and indexed cases
use their respective linear-space branches. -/
theorem cases_inSpace {β : Type} {encB : β ↪ List Bool} (m : ℕ) (bin : β)
    {copy : Fin (m + 1) → β} {indexed : Fin 3 × ℕ → β}
    (hc : ComputableInSpace copy (encFinite (Fin (m + 1))) encB
      fun j => (encFinite _ j).length)
    (hi : ComputableInSpace indexed (encPair (encFinite (Fin 3)) encNat) encB
      fun p => (encPair (encFinite (Fin 3)) encNat p).length) :
    ComputableInSpace (fun k => match k with
      | .bin => bin
      | .copyBin j => copy j
      | .pilotCorr i => indexed (0, i)
      | .corr i => indexed (1, i)
      | .score i => indexed (2, i))
      (encoding m) encB fun k => (encoding m k).length :=
  ((optionElim bin (sumElim hc hi)).of_encIn_eq (storedKind m) fun _ => rfl).of_enc_eq
    fun k => by cases k <;> rfl

end Matrix.HierarchyParams.H4RankEnvironment.RowKind
