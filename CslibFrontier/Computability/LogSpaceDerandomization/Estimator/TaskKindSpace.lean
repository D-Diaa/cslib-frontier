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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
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

/-- A bound on the kind depth also bounds its encoded index and tags. -/
theorem length_encoding_le_depth (m rounds : ℕ) (kind : RowKind (Fin (m + 1))) :
    (encoding m kind).length ≤ kind.depth rounds + m + 2 := by
  have htag (t : Fin 3) : (encFinite _ t).length < 3 := by
    simpa using length_encFinite_lt t
  have hcopy (j : Fin (m + 1)) : (encFinite _ j).length ≤ m := by
    have h := length_encFinite_lt j
    simp only [Nat.card_fin] at h
    omega
  cases kind with
  | bin =>
    simp [encoding, storedKind, depth]
  | copyBin j =>
    have h := hcopy j
    simp only [encoding, storedKind, Equiv.toEmbedding_apply, Function.Embedding.trans_apply,
      Equiv.coe_fn_mk, encOption_some, encSum_inl, List.length_cons, depth]
    omega
  | pilotCorr i | corr i | score i =>
    have h := length_encNat_le_self i
    have h0 := htag 0
    have h1 := htag 1
    have h2 := htag 2
    simp only [encoding, storedKind, Equiv.toEmbedding_apply, Function.Embedding.trans_apply,
      Equiv.coe_fn_mk, encOption_some, encSum_inr, List.length_cons, length_encPair, depth]
    omega

/-- Attach the score tag to a computed index within its register budget. -/
theorem budget_score {m : ℕ} {α : Type} {enc : α ↪ List Bool} {S index : α → ℕ}
    (hi : ComputableInSpace index enc encNat S) :
    ComputableInSpace (fun x => (RowKind.score (index x) : RowKind (Fin (m + 1))))
      enc (encoding m) S :=
  (budget_optionSome (budget_sumInr (encB := encFinite (Fin (m + 1)))
    (budget_prod (budget_const (encB := encFinite (Fin 3)) (2 : Fin 3)) hi))).of_enc_eq
    fun _ => rfl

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

/-- Compute the within-stage depth from the tagged kind and its binary index. -/
theorem depth_inSpace (m rounds : ℕ) :
    ComputableInSpace (depth rounds) (encoding m) encNat fun k => (encoding m k).length := by
  let et := encFinite (Fin 3)
  let ei := encPair et encNat
  let indexed (x : Fin 3 × ℕ) :=
    if decide (x.1 = 0) then 13 + 6 * x.2
    else if decide (x.1 = 1) then 16 + 6 * rounds + 2 * x.2 else 10 + 6 * x.2
  have hi := snd et encNat
  have scaled := budget_natMul (budget_const 6) hi
  have tag (i : Fin 3) : ComputableInSpace (fun x : Fin 3 × ℕ => decide (x.1 = i)) ei encBool
      fun x => (ei x).length :=
    budget_finite (fun j => decide (j = i)) (fst et encNat)
  have hc : ComputableInSpace indexed ei encNat fun x => (ei x).length :=
    budget_ite (tag 0) (budget_natAdd (budget_const 13) scaled)
      (budget_ite (tag 1) (budget_natAdd (budget_const (16 + 6 * rounds))
        (budget_natMul (budget_const 2) hi)) (budget_natAdd (budget_const 10) scaled))
  exact (cases_inSpace m 3 (budget_const (20 + 8 * rounds)) hc).of_enc_eq fun k => by
    cases k <;> rfl

private noncomputable abbrev encIndexed : Fin 3 × ℕ ↪ List Bool :=
  encPair (encFinite (Fin 3)) encNat

private def lowerIndexed (m : ℕ) (p : Fin 3 × ℕ) : RowKind (Fin (m + 1)) :=
  if p.1 = 1 then .corr (p.2 - 1) else .pilotCorr (p.2 - 1)

private theorem lowerIndexed_inSpace (m : ℕ) :
    ComputableInSpace (lowerIndexed m) encIndexed (encoding m)
      fun r => (encIndexed r).length := by
  have ht := budget_finite (encC := encFinite (Fin 3))
    (fun t : Fin 3 => if t = 1 then 1 else 0) (fst (encFinite (Fin 3)) encNat)
  have hi := budget_natSub (snd (encFinite (Fin 3)) encNat) (budget_const 1)
  refine (budget_optionSome (budget_sumInr (encB := encFinite (Fin (m + 1)))
    (budget_prod ht hi))).of_enc_eq ?_
  rintro ⟨tag, i⟩
  fin_cases tag <;> rfl

/-- Select the left product kind in space linear in the stored row kind. -/
theorem leftFactor_inSpace (m rounds : ℕ) :
    ComputableInSpace (RowKind.leftFactor (S := Fin (m + 1)) rounds) (encoding m)
      (encOption (encoding m)) fun k => (encoding m k).length := by
  have hi := budget_natEq (snd (encFinite (Fin 3)) encNat) (budget_const 0)
  refine (cases_inSpace m none (budget_const (some (.corr (rounds - 1))))
    (budget_ite hi (budget_const none) (budget_optionSome (lowerIndexed_inSpace m)))).of_enc_eq ?_
  intro k
  cases k with
  | bin | copyBin => rfl
  | pilotCorr i | corr i | score i => cases i <;> rfl

end Matrix.HierarchyParams.H4RankEnvironment.RowKind
