/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTerms
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.TaskKindSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Linear space for the descriptors of the terms of an increment

The descriptor of a number, the exponent, the budget and the word of a descriptor, and the tests of
its difference and of the number of its word are computable within work space linear in the lengths
of their arguments. The words need a budget that covers their number of steps. The number of
symbols is fixed. The numbers of ports and of steps per unit of slack, the slack, the exponent and
the budget of the task are arguments.

## Main definitions

* `encDescKind`, `encDesc`: the encodings of kinds and of descriptors.

## Main results

* `Desc.InRange.length_encDesc_le`: the descriptors of a group of slack `d` have length `O(d)`.
* `budget_descOfNat`: the descriptor of a number.
* `budget_descCount`: the number of descriptors within a budget that covers the slack.
* `budget_descExponent`, `budget_descBudget`, `budget_descSteps`, `budget_descWord`: the exponent,
  the budget, the number of steps and the word of a descriptor.
* `budget_descDiffLt`, `budget_descWordLt`: the tests of the difference and of the word.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.LogSpaceEstimation Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

variable {m : ℕ}

/-! ### Encodings -/

variable (m) in
/-- The encoding of kinds. -/
@[expose] noncomputable def encDescKind : DescKind (Fin (m + 1)) ↪ List Bool := encFinite _

noncomputable section

/-- The encoding of descriptors: the framed sign, kind, biased offset, number of the difference and
ports, then the number of the word. Numbers are binary. -/
enc_structure encDesc : Desc m where
  sign : encBool,
  kind : (encDescKind m),
  offset : encNat,
  diff : encNat,
  left : encNat,
  right : encNat,
  word : encNat

end

/-- **The descriptors of a group of slack `d` have length `O(d)`.** -/
theorem Desc.InRange.length_encDesc_le {D : Desc m} {l N d : ℕ} (h : D.InRange l N d) :
    (encDesc D).length ≤ (80 * l + 6) * d + 4 * N + 2 * kindCount m + 10 := by
  have h₁ : (encBool D.sign).length = 1 := by cases D.sign <;> rfl
  have h₂ : (encDescKind m D.kind).length < kindCount m :=
    (length_encFinite_lt D.kind).trans_eq (by
      rw [Nat.card_congr (kindEquiv m), Nat.card_eq_fintype_card, Fintype.card_fin])
  have h₃ := length_encNat_mono h.offset_lt.le
  have h₃' := length_encNat_le_self (2 * d)
  have h₄ := length_encNat_mono h.diff_lt.le
  have h₄' := length_encNat_le_self d
  have h₅ := length_encNat_mono h.left_lt.le
  have h₆ := length_encNat_mono h.right_lt.le
  have h₆' := length_encNat_le_self N
  have h₇ := length_encNat_le_of_lt_two_pow h.word_lt_two_pow
  simp only [encDesc_apply, encDescFields, length_encPair]
  have : (80 * l + 6) * d = 80 * l * d + 6 * d := by ring
  omega

/-! ### Decoding -/

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

/-- The number of descriptors for fixed walk length per unit slack and fixed port count can be
computed within any workspace bound that covers the slack. -/
theorem budget_descCount (m l N : ℕ) {d : α → ℕ}
    (hd : ComputableInSpace d encIn encNat Bs) (hb : d ≼ Bs) :
    ComputableInSpace (fun x => descCount m l N (d x)) encIn encNat Bs :=
  budget_natMul (budget_const 2) (budget_natMul (budget_const (kindCount m))
    (budget_natMul (budget_natMul (budget_const 2) hd) (budget_natMul hd
      (budget_natMul (budget_const N) (budget_natMul (budget_const N)
        (budget_natPow_constBase 614656 (budget_natMul (budget_const (4 * l)) hd)
          (.const_mul (4 * l) hb)))))))

/-- **The descriptor of a number**, within the budget. -/
theorem budget_descOfNat (m : ℕ) {N d c : α → ℕ} (hN : ComputableInSpace N encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) (hc : ComputableInSpace c encIn encNat Bs) :
    ComputableInSpace (fun x ↦ Desc.ofNat m (N x) (d x) (c x)) encIn encDesc Bs := by
  have h2 := budget_const (encIn := encIn) (Bs := Bs) (encB := encNat) 2
  have h2d := budget_natMul h2 hd
  have h₁ := budget_natDiv hc h2
  have h₂ := budget_natDiv h₁ (budget_const (encB := encNat) (kindCount m))
  have h₃ := budget_natDiv h₂ h2d
  have h₄ := budget_natDiv h₃ hd
  have h₅ := budget_natDiv h₄ hN
  exact encDesc_mk_budget (budget_natEq (budget_natMod hc h2) (budget_const 1))
    (budget_finite (encC := encDescKind m) (fun i ↦ (kindEquiv m).symm i)
      (budget_finMod (kindCount_pos m) h₁))
    (budget_natMod h₂ h2d) (budget_natMod h₃ hd) (budget_natMod h₄ hN) (budget_natMod h₅ hN)
    (budget_natDiv h₅ hN)

/-! ### Exponents, budgets and words -/

private theorem budget_lastBudget {M d a k : α → ℕ} (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) (ha : ComputableInSpace a encIn encNat Bs)
    (hk : ComputableInSpace k encIn encNat Bs) :
    ComputableInSpace (fun x ↦ lastBudget (M x) (d x) 2 (lineOffset (a x) (k x))) encIn encNat
      Bs := by
  have hcut := budget_natAdd (budget_const (encB := encNat) 2) (budget_natMul
    (budget_const (encB := encNat) 8) (budget_natAdd (budget_natSub ha hk) (budget_natSub hk ha)))
  refine (budget_natSub (budget_natSub hM hd) (budget_natSub hcut hd)).of_enc_eq fun x ↦ ?_
  congr 1
  unfold lastBudget scaleCutoff lineOffset
  omega

variable {D : α → Desc m} {a M d l : α → ℕ}

/-- The exponent of the line of a descriptor, within the budget. -/
theorem budget_descExponent (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (D x).exponent (a x) (d x)) encIn encNat Bs :=
  budget_natSub (budget_natAdd ha (encDesc_offset_budget hD)) hd

/-- The test of the difference of a descriptor, within the budget. -/
theorem budget_descDiffLt (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ decide ((D x).diff < slackCount (M x) (lineOffset (a x)) (d x)
      ((D x).exponent (a x) (d x)))) encIn encBool Bs :=
  have hk := budget_descExponent hD ha hd
  budget_natLt (encDesc_diff_budget hD) (budget_natSub (budget_lastBudget hM hd ha hk)
    (budget_lastBudget hM (budget_natMul (budget_const 2) hd) ha hk))

private theorem budget_slackBudget (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ slackBudget (M x) (lineOffset (a x)) (d x)
      ((D x).exponent (a x) (d x)) (D x).diff) encIn encNat Bs :=
  budget_natSub (budget_natSub (budget_lastBudget hM hd ha (budget_descExponent hD ha hd))
    (budget_const 1)) (encDesc_diff_budget hD)

/-- The budget of the table that a descriptor reads, within the budget. -/
theorem budget_descBudget (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace a encIn encNat Bs) (hM : ComputableInSpace M encIn encNat Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (D x).budget (a x) (M x) (d x)) encIn encNat Bs :=
  budget_natAdd (budget_slackBudget hD ha hM hd) (budget_ite (encDesc_sign_budget hD)
    (budget_const 1) (budget_const 0))

/-- The number of steps of the word of a descriptor, within the budget. -/
theorem budget_descSteps (hD : ComputableInSpace D encIn encDesc Bs)
    (hl : ComputableInSpace l encIn encNat Bs) (ha : ComputableInSpace a encIn encNat Bs)
    (hM : ComputableInSpace M encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace (fun x ↦ (D x).steps (l x) (a x) (M x) (d x)) encIn encNat Bs :=
  budget_natMul (budget_const 2) (budget_natMul hl (budget_natSub hM
    (budget_natAdd (budget_slackBudget hD ha hM hd) (budget_const 1))))

/-- The test of the number of the word of a descriptor, within a budget that covers the number of
steps. -/
theorem budget_descWordLt (hD : ComputableInSpace D encIn encDesc Bs)
    (hl : ComputableInSpace l encIn encNat Bs) (ha : ComputableInSpace a encIn encNat Bs)
    (hM : ComputableInSpace M encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs)
    (hb : (fun x ↦ (D x).steps (l x) (a x) (M x) (d x)) ≼ Bs) :
    ComputableInSpace (fun x ↦ decide ((D x).word <
      614656 ^ (D x).steps (l x) (a x) (M x) (d x))) encIn encBool Bs :=
  budget_natLt (encDesc_word_budget hD)
    (budget_natPow_constBase 614656 (budget_descSteps hD hl ha hM hd) hb)

/-- **The word of a descriptor**, within a budget that covers the number of steps. With the wraps
of its letters it is `Desc.letters`. -/
theorem budget_descWord (hD : ComputableInSpace D encIn encDesc Bs)
    (hl : ComputableInSpace l encIn encNat Bs) (ha : ComputableInSpace a encIn encNat Bs)
    (hM : ComputableInSpace M encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs)
    (hb : (fun x ↦ (D x).steps (l x) (a x) (M x) (d x)) ≼ Bs) :
    ComputableInSpace
      (fun x ↦ wordOfNat 3 ((D x).steps (l x) (a x) (M x) (d x)) (D x).word) encIn (encWord 3) Bs :=
  budget_wordOfNat (budget_descSteps hD hl ha hM hd) hb (encDesc_word_budget hD)

private theorem budget_descKindFits {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ}
    [Fact P.Prime] (p : EstimatorParams) {τ : α → RowTask P HP} {D : α → Desc HP.m}
    {d : α → ℕ} (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace (fun x => (τ x).frame.a) encIn encNat Bs)
    (hl : ComputableInSpace (fun x => (τ x).stage) encIn encNat Bs)
    (hκ : ComputableInSpace (fun x => (τ x).kind) encIn (RowKind.encoding HP.m) Bs)
    (hd : ComputableInSpace d encIn encNat Bs) :
    ComputableInSpace
      (fun x => decide ((D x).kind.Fits p (τ x) ((D x).exponent (τ x).frame.a (d x))))
      encIn encBool Bs := by
  have hbin := budget_comp_linear (RowKind.cases_inSpace HP.m true
    (budget_const (encB := encBool) false) (budget_const false)) hκ
  have hcopy := budget_comp_linear (RowKind.cases_inSpace HP.m false
    (budget_const (encB := encBool) true) (budget_const false)) hκ
  have hindexed := budget_natLt (budget_const 0) (snd (encFinite (Fin 3)) encNat)
  have hleft : ComputableInSpace (fun x => (τ x).leftKind.isSome) encIn encBool Bs := by
    refine (budget_comp_linear (RowKind.cases_inSpace HP.m false
      (budget_const true) hindexed) hκ).of_enc_eq fun x => ?_
    cases h : (τ x).kind with
    | bin | copyBin => simp [RowTask.leftKind, h]
    | pilotCorr i | corr i | score i => cases i <;> simp [RowTask.leftKind, h]
  have hk := budget_descExponent hD ha hd
  have hwindow := budget_boolAnd (budget_natLe hk (budget_const p.roof))
    (budget_natLe hl (budget_natAdd hk (budget_const p.pad)))
  have hz := budget_natEq hl (budget_const 0)
  have heqa := budget_natEq hk ha
  have heql := budget_natEq hk hl
  let select : DescKind (Fin (HP.m + 1)) × Bool × Bool × Bool × Bool × Bool × Bool × Bool → Bool
    | (κ, bin, copyBin, left, zero, inRange, atTask, atStage) =>
      match κ with
      | .prep => atTask
      | .direct => !bin && inRange
      | .product => left && inRange
      | .neg => copyBin && atStage
      | .exact => bin && zero && inRange
      | .copy _ _ => bin && !zero && inRange
  refine (budget_finite (encC := encBool) select (budget_prod (encDesc_kind_budget hD)
    (budget_prod hbin (budget_prod hcopy (budget_prod hleft (budget_prod hz
      (budget_prod hwindow (budget_prod heqa heql)))))))).of_enc_eq fun x => ?_
  rw [encBool.injective.eq_iff, Bool.eq_iff_iff, decide_eq_true_eq]
  generalize (D x).kind = κ
  generalize (D x).exponent (τ x).frame.a (d x) = k
  rcases τ x with ⟨F, l, kind, prep⟩
  cases kind
  case' bin => cases l
  case' pilotCorr i => cases i
  case' corr i => cases i
  case' score i => cases i
  all_goals
    cases κ <;>
      simp [select, DescKind.Fits, DescKind.line, lineSet, binRange, lineExponent, RowTask.leftKind,
        and_comm]
  omega

/-- Descriptor admissibility uses a budget covering the slack and the stored arguments.
Clamping the exponent in the word test keeps it in budget even for an invalid difference. -/
theorem budget_descAdmissible {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ}
    [Fact P.Prime] (p : EstimatorParams) {τ : α → RowTask P HP} {D : α → Desc HP.m}
    {M d : α → ℕ} (hD : ComputableInSpace D encIn encDesc Bs)
    (ha : ComputableInSpace (fun x => (τ x).frame.a) encIn encNat Bs)
    (hl : ComputableInSpace (fun x => (τ x).stage) encIn encNat Bs)
    (hκ : ComputableInSpace (fun x => (τ x).kind) encIn (RowKind.encoding HP.m) Bs)
    (hM : ComputableInSpace M encIn encNat Bs) (hd : ComputableInSpace d encIn encNat Bs)
    (hslack : d ≼ Bs) :
    ComputableInSpace (fun x => decide ((D x).Admissible p (τ x) (M x) (d x)))
      encIn encBool Bs := by
  have hoffset := budget_natLe hd (budget_natAdd ha (encDesc_offset_budget hD))
  have hdiff := budget_descDiffLt hD ha hM hd
  have hcap := budget_natMul (budget_const (encB := encNat) (4 * p.walk)) hd
  have hsteps := budget_natMin (budget_descSteps hD (budget_const p.walk) ha hM hd) hcap
  have hpow := budget_natPow_constBase 614656 hsteps
    ((BigOLe.of_le fun _ => min_le_right _ _).trans (.const_mul (4 * p.walk) hslack))
  have hkind := budget_descKindFits p hD ha hl hκ hd
  refine (budget_boolAnd (budget_boolAnd hoffset hkind)
    (budget_boolAnd hdiff (budget_natLt (encDesc_word_budget hD) hpow))).of_enc_eq fun x => ?_
  simp only [Desc.admissible_iff, Bool.decide_and]
  by_cases h : (D x).diff <
      slackCount (M x) (lineOffset (τ x).frame.a) (d x) ((D x).exponent (τ x).frame.a (d x))
  · have hb : (D x).steps p.walk (τ x).frame.a (M x) (d x) ≤ 4 * p.walk * d x :=
      slackSteps_le h
    rw [min_eq_left hb]
  · simp only [h, decide_false, Bool.false_and, Bool.and_false]

end Matrix.HierarchyParams.H4RankEnvironment
