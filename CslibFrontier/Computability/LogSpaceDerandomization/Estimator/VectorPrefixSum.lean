/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefixDigits
public import CslibFrontier.Computability.StreamArithmetic.SumProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.StreamArithmetic.FrameBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flat operand numbers for a vector prefix group

The sum procedure scans a binary operand index. Division and remainder
select the vector line, difference, numbered word and sign. Padding unused
line slots with zero lets the same scan cover detector and reward tasks.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.LogSpaceEstimation NormalizedMoments
open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace
open Finset
open scoped BigOperators

/-- A line number and its signed walk term within a group. -/
structure VecPrefixSlot where
  /-- Index of the line in the scan. -/
  line : ℕ
  /-- The difference, word and sign of that line. -/
  term : VecWalkTerm

/-- Frame the binary line number before the signed walk term. -/
enc_structure encVecPrefixSlot : VecPrefixSlot where
  line : encNat, term : encVecWalkTerm

namespace VecPrefixSlot

/-- The scan order is line, difference, word, then sign. The negative sign is first. -/
def decode (d W i : ℕ) : VecPrefixSlot :=
  let width := d * (W * 2)
  let slot := i % width
  let wordAndSign := slot % (W * 2)
  ⟨i / width, slot / (W * 2), wordAndSign / 2, decide (wordAndSign % 2 = 1)⟩

/-- Decode the flat index within the space budget of the scan. -/
theorem budget_decode {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {d W i : α → ℕ}
    (hd : ComputableInSpace d enc encNat S) (hW : ComputableInSpace W enc encNat S)
    (hi : ComputableInSpace i enc encNat S) :
    ComputableInSpace (fun x => decode (d x) (W x) (i x)) enc encVecPrefixSlot S := by
  let hWb := budget_natMul hW (budget_const 2)
  let hwidth := budget_natMul hd hWb
  let hslot := budget_natMod hi hwidth
  let hpair := budget_natMod hslot hWb
  exact encVecPrefixSlot_mk_budget (budget_natDiv hi hwidth)
    (encVecWalkTerm_mk_budget (budget_natDiv hslot hWb) (budget_natDiv hpair (budget_const 2))
      (budget_natEq (budget_natMod hpair (budget_const 2)) (budget_const 1)))

private def pack {L d W : ℕ} :
    (Fin L × (Fin d × (Fin W × Fin 2))) ≃ Fin (L * (d * (W * 2))) :=
  (Equiv.prodCongr (Equiv.refl _) (
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

private theorem decode_pack {L d W : ℕ} (line : Fin L) (r : Fin d) (w : Fin W)
    (sign : Fin 2) :
    decode d W (pack (line, r, w, sign)).val = ⟨line, r, w, decide (sign.val = 1)⟩ := by
  simp only [decode, pack, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, finProdFinEquiv_val_div, finProdFinEquiv_val_mod]

/-- Summing the decoded slots scans each line, difference, word and sign once. -/
theorem sum_decode {A : Type*} [AddCommMonoid A] (L d W : ℕ) (f : VecPrefixSlot → A) :
    ∑ i ∈ range (L * (d * (W * 2))), f (decode d W i) =
      ∑ line : Fin L, ∑ r : Fin d, ∑ w : Fin W, ∑ sign : Bool, f ⟨line, r, w, sign⟩ := by
  rw [← Fin.sum_univ_eq_sum_range, ← pack.sum_comp]
  simp only [Fintype.sum_prod_type, decode_pack]
  refine sum_congr rfl fun line _ => sum_congr rfl fun r _ => sum_congr rfl fun w _ => ?_
  rw [Fin.sum_univ_two, Fintype.sum_bool]
  simp [add_comm]

end VecPrefixSlot

/-- The number of words reserved per difference, including unused positions. -/
def vecGroupWordCount (walk d : ℕ) : ℕ :=
  letterCount 3 ^ (4 * walk * d)

private theorem budget_vecGroupWordCount {α : Type} {enc : α ↪ List Bool} {S d : α → ℕ}
    (walk : ℕ) (hd : ComputableInSpace d enc encNat S) (hslack : d ≼ S) :
    ComputableInSpace (fun x => vecGroupWordCount walk (d x)) enc encNat S :=
  budget_natPow_constBase (letterCount 3) (budget_natMul (budget_const (4 * walk)) hd)
    (.const_mul (4 * walk) hslack)

/-- The number of operands read by the group sum. -/
def vecGroupCount (lines walk d : ℕ) : ℕ :=
  lines * (d * (vecGroupWordCount walk d * 2))

/-- The selected line, sign and earlier entry of a group operand. -/
structure VecGroupDigitCall where
  /-- Index of the line in the scan. -/
  line : ℕ
  /-- Whether the sign of the walk term is positive. -/
  positive : Bool
  /-- Earlier vector context and digit place. -/
  request : VecLineDigitCall

noncomputable section

/-- Frame the line number and sign before the earlier vector digit request. -/
enc_structure encVecGroupDigitCall : VecGroupDigitCall where
  line : encNat, positive : encBool, request : encVecLineDigitCall

end

/-- Translate a flat operand into its earlier line digit call, or reject it. -/
noncomputable def VecCallData.groupDigitRequest (a : VecCallData)
    (P m walk d x i t : ℕ) : Option VecGroupDigitCall :=
  let slot := VecPrefixSlot.decode d (vecGroupWordCount walk d) i
  (slot.term.digitRequest a P m walk d x t).map fun req => ⟨slot.line, slot.term.positive, req⟩

/-- Decode and translate the flat operand using the shared registers and the slack of its group. -/
theorem VecCallData.budget_groupDigitRequest {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {a : α → VecCallData} {π d x i t : α → ℕ} (m walk : ℕ)
    (ha : ComputableInSpace a enc encVecCallData S) (hP : ComputableInSpace π enc encNat S)
    (hd : ComputableInSpace d enc encNat S) (hx : ComputableInSpace x enc encNat S)
    (hi : ComputableInSpace i enc encNat S) (ht : ComputableInSpace t enc encNat S)
    (hslack : d ≼ S) :
    ComputableInSpace (fun y => (a y).groupDigitRequest (π y) m walk (d y) (x y) (i y) (t y))
      enc (encOption encVecGroupDigitCall) S := by
  let hslot := VecPrefixSlot.budget_decode hd (budget_vecGroupWordCount walk hd hslack) hi
  let hterm := encVecPrefixSlot_term_budget hslot
  let hreq := VecWalkTerm.budget_digitRequest m walk hterm ha hP hd hx ht hslack
  let fallback : VecLineDigitCall := ⟨⟨⟨0, 0, [], 0, .reward⟩, 0, default⟩, 0⟩
  refine (budget_ite (budget_optionIsSome hreq)
    (budget_optionSome (encVecGroupDigitCall_mk_budget (encVecPrefixSlot_line_budget hslot)
      (encVecWalkTerm_positive_budget hterm) (budget_optionGetD fallback hreq)))
    (budget_const none)).of_enc_eq ?_
  intro y
  let slot := VecPrefixSlot.decode (d y) (vecGroupWordCount walk (d y)) (i y)
  cases h : slot.term.digitRequest (a y) (π y) m walk (d y) (x y) (t y) <;>
    dsimp only [slot] at h <;> simp [groupDigitRequest, h]

/-- Every saved group operand descends to an earlier budget by at least the group's slack. -/
theorem VecCallData.groupDigitRequest_clock_add_slack_le (a : VecCallData)
    (P m walk d x i t : ℕ) {b : VecGroupDigitCall}
    (h : a.groupDigitRequest P m walk d x i t = some b) :
    b.request.context.clock + d ≤ a.clock := by
  obtain ⟨req, hreq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact VecWalkTerm.digitRequest_clock_add_slack_le _ _ _ _ _ _ _ _ hreq

/-- A group scan reconstructs the earlier line request from the operand number and
place. It applies the walk sign to each answer and returns zero for an absent request. -/
noncomputable def VecCallData.groupReply {S : Type} (a : VecCallData) (P m walk d x : ℕ)
    (line : VecGroupDigitCall → S → Dig × S) (q : Option (ℕ × ℕ)) (s : S) : Dig × S :=
  match q.bind (fun (i, j) => a.groupDigitRequest P m walk d x i j) with
  | none => (zeroDig, s)
  | some b =>
    let (digit, state) := line b s
    (if b.positive then digit else negDig digit, state)

/-- The operand stream at a flat scan index. The line number is kept separate
from the earlier vector context, which only changes the budget and environment. -/
noncomputable def VecCallData.groupOperand (a : VecCallData) (P m walk d x i : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  (a.groupReply P m walk d x
    (fun b _ => (read b.line b.request.context b.request.place, ())) (some (i, t)) ()).1

private theorem VecCallData.groupOperand_eq (a : VecCallData) (P m walk d x i : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) :
    let slot := VecPrefixSlot.decode d (vecGroupWordCount walk d) i
    a.groupOperand P m walk d x i read t =
      slot.term.digit a P m walk d x (read slot.line) t := by
  intro slot
  cases h : slot.term.digitRequest a P m walk d x t <;>
    dsimp only [slot] at h <;>
    simp [groupOperand, groupReply, groupDigitRequest, VecWalkTerm.digit, slot, h]

open Classical in
/-- The values of the flat operands sum to the group increment in the supplied line unit.
Each earlier line is supplied in that same unit. -/
theorem sum_groupOperand_value {P L : ℕ} [Fact P.Prime]
    {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b env, b + d ≤ M →
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let atSlack δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
      (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
    ∑ i ∈ range (vecGroupCount L walk d),
        streamVal (fun t => (a.groupOperand P HP.m walk d x.val i read t).val) =
      atSlack d - atSlack (2 * d) := by
  intro a atSlack
  let f (slot : VecPrefixSlot) :=
    streamVal fun t => (slot.term.digit a P HP.m walk d x.val (read slot.line) t).val
  let W := letterCount 3 ^ (4 * walk * d)
  simp only [VecCallData.groupOperand_eq]
  change (∑ i ∈ range (L * (d * (W * 2))), f (VecPrefixSlot.decode d W i)) = _
  rw [VecPrefixSlot.sum_decode L d W f]
  simp only [f, VecWalkTerm.digit_value]
  exact sum_vecWalkTerm_value (HP := HP) v M walk d σ x univ Z
    (fun i b => streamVal fun t => (read i b t).val) (fun i _ => hread i)

open Classical in
/-- Each normalized difference contributes at most two under the conditional walk.
Only the number of admitted differences enters the bound, independently of the word count. -/
theorem abs_vectorPrefixIncrement_le {P L : ℕ} [Fact P.Prime]
    {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (hZ : ∀ i m env, |Z i m env x| ≤ 1) :
    let G := v.frame.walk (copyBase P HP) 0
    let atSlack δ := slackPrefix G walk M 2 univ
      (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
    |atSlack d - atSlack (2 * d)| ≤ (2 * L * d : ℕ) := by
  intro G atSlack
  let g (i : Fin L) m := conditionalWalk (v.frame.X (copyBase P HP))
    (v.frame.Y (copyBase P HP) 0) G (fun _ _ => walk * (M - (m + 1)))
    (fun env z y => vecTable (Z i (m + 1)) env z y - vecTable (Z i m) env z y) σ x 0
  have hg (i m) : |g i m| ≤ 2 := by
    refine abs_conditionalWalk_le G _ (by norm_num) (fun env => ?_) σ
    simp only [vecTable, ↓reduceIte]
    exact (abs_sub _ _).trans (by linarith [hZ i (m + 1) env, hZ i m env])
  change |(∑ i : Fin L, ∑ m ∈ range (lastBudget M d 2 0), g i m) -
    ∑ i : Fin L, ∑ m ∈ range (lastBudget M (2 * d) 2 0), g i m| ≤ _
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin L, ∑ r : Fin d, (2 : ℝ) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      rw [sum_slack_eq M (h := fun _ : Unit => 0) d ()]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      split_ifs
      · exact hg _ _
      · norm_num
    _ = _ := by simp; ring

/-- The extra output scale needed for a group of normalized lines. -/
@[expose] def vecGroupScale (lines d : ℕ) : ℕ := (2 * lines * d).size

/-- The group scale fits within the binary width of its flat operand count. -/
theorem vecGroupScale_le_width (lines walk d : ℕ) :
    vecGroupScale lines d ≤ (vecGroupCount lines walk d).size := by
  apply Nat.size_le_size
  have hw : 1 ≤ vecGroupWordCount walk d := one_le_pow₀ (by decide : 1 ≤ letterCount 3)
  calc
    2 * lines * d = lines * (d * (1 * 2)) := by ring
    _ ≤ vecGroupCount lines walk d := by unfold vecGroupCount; gcongr

/-- Use the full binary word count for the residues, but undo all the averaging beyond
the group's output scale. This preserves precision without summing at the word-count scale. -/
def vecGroupPar (lines walk d place : ℕ) : SumDigPar :=
  let count := vecGroupCount lines walk d
  (place, count.size - vecGroupScale lines d, count.size, count)

private theorem vecGroupPar_factor (lines walk d place : ℕ) :
    let c := vecGroupPar lines walk d place
    (2 : ℝ) ^ c.shift / 2 ^ c.width = ((2 : ℝ) ^ vecGroupScale lines d)⁻¹ := by
  intro c
  have h := vecGroupScale_le_width lines walk d
  have he : c.width = c.shift + vecGroupScale lines d := (Nat.sub_add_cancel h).symm
  rw [show (2 : ℝ) ^ c.width = 2 ^ c.shift * (2 : ℝ) ^ vecGroupScale lines d by
    rw [← pow_add, ← he]]
  field_simp

private theorem vecGroupPar_count_le (lines walk d t : ℕ) :
    let c := vecGroupPar lines walk d t
    c.count ≤ 2 ^ c.width :=
  (Nat.size_le.mp (le_refl (vecGroupCount lines walk d).size)).le

/-- Prepare the sum procedure's parameters using the group's slack and the caller's registers. -/
theorem budget_vecGroupPar {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {d t : α → ℕ}
    (lines walk : ℕ) (hd : ComputableInSpace d enc encNat S) (ht : ComputableInSpace t enc encNat S)
    (hslack : d ≼ S) :
    ComputableInSpace (fun x => vecGroupPar lines walk (d x) (t x)) enc encSumDigPar S := by
  let hword := budget_vecGroupWordCount walk hd hslack
  let hcount := budget_natMul (budget_const lines)
    (budget_natMul hd (budget_natMul hword (budget_const 2)))
  let hwidth := budget_comp_linear natSize hcount
  let hscale := budget_comp_linear natSize (budget_natMul (budget_const (2 * lines)) hd)
  exact budget_prod ht (budget_prod (budget_natSub hwidth hscale)
    (budget_prod (budget_comp_linear natSizeUnary hcount) hcount))

/-- The signed digits of the vector prefix increment in its group scale. -/
noncomputable def VecCallData.groupDigits (a : VecCallData) (P m lines walk d x : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  let c := vecGroupPar lines walk d t
  sumDigits (a.groupOperand P m walk d x · read) c.count c.shift c.width t

private theorem vecGroupCount_size_le (lines walk d : ℕ) :
    (vecGroupCount lines walk d).size ≤ (80 * walk + lines + 2) * (d + 1) + 1 := by
  let c := 80 * walk + lines + 2
  suffices h : vecGroupCount lines walk d ≤ 2 ^ (c * (d + 1)) by
    exact (Nat.size_le_size h).trans_eq Nat.size_pow
  calc
    vecGroupCount lines walk d ≤ 2 ^ lines * (2 ^ d * ((2 ^ 20) ^ (4 * walk * d) * 2 ^ 1)) := by
      unfold vecGroupCount vecGroupWordCount
      gcongr
      · exact (Nat.lt_two_pow_self).le
      · exact (Nat.lt_two_pow_self).le
      · decide
      · decide
    _ = 2 ^ (80 * walk * d + (lines + d + 1)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ 2 ^ (c * (d + 1)) := by
      apply Nat.pow_le_pow_right (by decide)
      have hd : d ≤ (lines + 2) * d := by
        simpa only [one_mul] using Nat.mul_le_mul_right d (show 1 ≤ lines + 2 by omega)
      have hc : c * (d + 1) = 80 * walk * d + (lines + 2) * d + c := by dsimp [c]; ring
      rw [hc]
      dsimp [c]
      omega

/-- The residue scan saves a frame linear in the slack. Its requests are in range,
with lookahead bounded by the residue width and lookbehind bounded by the group scale. -/
theorem vecGroupSum_saves {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q)
      (encPair encNat encNat) encQ fun q => (encPair encNat encNat q).length)
    {lines walk d t : ℕ} {z : (sumProc encDig hQ).Z} {req : Option (ℕ × ℕ)}
    (h : (sumProc encDig hQ).Saves (vecGroupPar lines walk d t) z req) :
    ((sumProc encDig hQ).enc z).length ≤ (12 * (80 * walk + lines + 2) + 132) * (d + 1) ∧
      (req = none ∨ ∃ i < vecGroupCount lines walk d, ∃ j, req = some (i, j) ∧
        j ≤ t + ((vecGroupCount lines walk d).size - vecGroupScale lines d) + 4 ∧
        t ≤ j + vecGroupScale lines d + 4) := by
  let N := vecGroupCount lines walk d
  let r := N.size
  have h' : (sumProc encDig hQ).Saves (t, r - vecGroupScale lines d, r, N) z req := h
  have hframe := length_sumProc_le_width encDig hQ h'
  rw [length_encNat_eq_size] at hframe
  have hw : r ≤ (80 * walk + lines + 2) * (d + 1) + 1 := vecGroupCount_size_le lines walk d
  have hc : 132 ≤ 132 * (d + 1) := by
    simpa only [mul_one] using Nat.mul_le_mul_left 132 (Nat.succ_pos d)
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul, Nat.mul_assoc]
    omega
  obtain _ | ⟨i, j⟩ := req
  · exact .inl rfl
  obtain ⟨_, hi, hj, hj'⟩ := length_sumProc_le encDig hQ h'
  change j ≤ t + (r - vecGroupScale lines d) + 4 at hj
  change t + (r - vecGroupScale lines d) ≤ j + r + 4 at hj'
  have hs : vecGroupScale lines d ≤ r := vecGroupScale_le_width lines walk d
  have hwidth : r - vecGroupScale lines d + vecGroupScale lines d = r := Nat.sub_add_cancel hs
  exact .inr ⟨i, hi, j, rfl, hj, by omega⟩

private theorem vecGroupPar_sum_bound {lines walk d t : ℕ} {operand : ℕ → ℕ → Dig}
    (h : |∑ i ∈ range (vecGroupCount lines walk d), streamVal fun j => (operand i j).val| ≤
      (2 : ℝ) ^ vecGroupScale lines d) :
    let c := vecGroupPar lines walk d t
    |(2 : ℝ) ^ c.shift / 2 ^ c.width * ∑ i ∈ range c.count,
      streamVal (fun j => (operand i j).val)| ≤ 1 := by
  intro c
  have he : (2 : ℝ) ^ c.shift / 2 ^ c.width = ((2 : ℝ) ^ vecGroupScale lines d)⁻¹ :=
    vecGroupPar_factor lines walk d t
  rw [he, abs_mul, abs_of_nonneg (by positivity), ← div_eq_inv_mul]
  exact (div_le_one (by positivity)).mpr h

/-- The native group sum asks only for the earlier vector line digits selected by
its operands. If those calls restore the shared cursor, so does the group scan. -/
theorem VecCallData.run_groupDigits {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
      fun q => (encPair encNat encNat q).length)
    {S : Type} (a : VecCallData) (P m lines walk d x t : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (line : VecGroupDigitCall → S → Dig × S) (s : S)
    (hread : ∀ i < vecGroupCount lines walk d, ∀ j b,
      a.groupDigitRequest P m walk d x i j = some b →
        line b s = (read b.line b.request.context b.request.place, s))
    (hnorm : |∑ i ∈ range (vecGroupCount lines walk d),
        streamVal (fun j => (a.groupOperand P m walk d x i read j).val)| ≤
      (2 : ℝ) ^ vecGroupScale lines d) :
    ((sumProc encDig hQ).script (vecGroupPar lines walk d t)).run
        (a.groupReply P m walk d x line) s =
      (a.groupDigits P m lines walk d x read t, s) := by
  refine run_sumProc encDig hQ _ (fun i hi j => ?_) rfl
    (vecGroupPar_count_le lines walk d t) (vecGroupPar_sum_bound (t := t) hnorm)
  cases h : a.groupDigitRequest P m walk d x i j with
  | none => simp [groupReply, groupOperand, h]
  | some b => simp [groupReply, groupOperand, h, hread i hi j b h]

open Classical in
/-- The group's total operand value fits its dyadic scale, and its scaled sum digits
recover exactly the prefix increment. -/
theorem groupDigits_spec {P L : ℕ} [Fact P.Prime]
    {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b env, b + d ≤ M →
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x)
    (hZ : ∀ i m env, |Z i m env x| ≤ 1) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let atSlack δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
      (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
    |∑ i ∈ range (vecGroupCount L walk d),
        streamVal (fun t => (a.groupOperand P HP.m walk d x.val i read t).val)| ≤
        (2 : ℝ) ^ vecGroupScale L d ∧
      (2 : ℝ) ^ vecGroupScale L d * streamVal
        (fun t => (a.groupDigits P HP.m L walk d x.val read t).val) =
          atSlack d - atSlack (2 * d) := by
  intro a atSlack
  let f i := a.groupOperand P HP.m walk d x.val i read
  let c := vecGroupPar L walk d 0
  have hs : (∑ i ∈ range c.count, streamVal (fun t => (f i t).val)) =
      atSlack d - atSlack (2 * d) :=
    sum_groupOperand_value (HP := HP) v M walk d σ x Z read hread
  have hn : |∑ i ∈ range c.count, streamVal (fun t => (f i t).val)| ≤
      (2 : ℝ) ^ vecGroupScale L d := by
    rw [hs]
    refine (abs_vectorPrefixIncrement_le (HP := HP) v M walk d σ x Z hZ).trans ?_
    exact_mod_cast (Nat.size_le.mp (le_refl (2 * L * d).size)).le
  refine ⟨hn, ?_⟩
  change (2 : ℝ) ^ vecGroupScale L d * streamVal
      (fun t => (sumDigits f c.count c.shift c.width t).val) = _
  rw [streamVal_sumDigits f (vecGroupPar_count_le L walk d 0)
    (vecGroupPar_sum_bound (t := 0) hn), vecGroupPar_factor L walk d 0, hs]
  simp

end Matrix.HierarchyParams.H4RankEnvironment
