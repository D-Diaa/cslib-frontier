/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedTable
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionProc
public import CslibFrontier.Computability.StreamArithmetic.NumProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import Mathlib.Tactic.Linarith

/-!
# Operand streams for retaining row candidates

The two input signals of each representative determine its entry size. The threshold takes
the maximum of the old default, the floor and the rank of the sizes of the representatives.
Absent representatives supply zero to the rank. The retention comparison reads the size and
the threshold shifted by half the floor, both in twice the unit of the input streams.

## Main definitions

* `retentionSizeExpr` and `retentionCutoffExpr`: fixed expressions for the comparison operands.
* `RetentionInputDigits`: streams for the input signals and the old default.
* `retentionInputExp`: the exponent of the common unit before retention.
* `retentionFloorDigit`: a digit of the normalized floor when the sensitivity is a power of two.

## Main results

* `RetentionInputDigits.compareSize_value` and `RetentionInputDigits.cutoff_value`: the
  operand streams represent the mathematical size and buffered threshold.
* `RetentionInputDigits.tests_of_retentionProc`: the procedure using these streams meets the
  retention specification of the current group.
* `retentionInput_bounds`: the unit bounds the values of the input signals, default and floor.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The unit of the input row is twice the previous group's clamp range. The previous group's
slack is twice the current slack. The same unit also accommodates the first group. -/
@[expose] def retentionInputExp (b d : ℕ) : ℕ := b + 6 * d + 1

/-- The floor divided by the input unit is a single nonzero bit when the sensitivity is
`(2 ^ ηBits)⁻¹`. -/
def retentionFloorDigit (b ηBits d t : ℕ) : Dig :=
  unitBitDigit (ηBits + 10 * d + retentionInputExp b d) t

/-- The single floor digit is obtained by comparing binary indices in the common register
budget. -/
theorem budget_retentionFloorDigit (b ηBits : ℕ) {α : Type} {enc : α ↪ List Bool}
    {S d t : α → ℕ} (hd : ComputableInSpace d enc encNat S)
    (ht : ComputableInSpace t enc encNat S) :
    ComputableInSpace (fun x => retentionFloorDigit b ηBits (d x) (t x)) enc encDig S := by
  have hu := budget_natSucc (budget_natAdd (budget_const b)
    (budget_natMul (budget_const 6) hd))
  have hplace := budget_natAdd (budget_natAdd (budget_const ηBits)
    (budget_natMul (budget_const 10) hd)) hu
  exact budget_unitBitDigit hplace ht

/-- Multiplying the floor stream by the input unit recovers the dyadic floor of the group. -/
theorem retentionFloorDigit_value (b ηBits g j : ℕ) :
    (2 : ℝ) ^ retentionInputExp b (dyadicSlack g j) *
        streamVal (fun t => (retentionFloorDigit b ηBits (dyadicSlack g j) t).val) =
      dyadicFloor (((2 : ℝ) ^ ηBits)⁻¹) g j := by
  let d := dyadicSlack g j
  let u := retentionInputExp b d
  let place := ηBits + 10 * d + u
  change (2 : ℝ) ^ u * (streamVal fun t => (retentionFloorDigit b ηBits d t).val) =
    ((2 ^ ηBits : ℝ)⁻¹) * (1 / 1024) ^ d
  rw [show (fun t => (retentionFloorDigit b ηBits d t).val) =
    (fun t => (unitBitDigit place t).val) from rfl, streamVal_unitBitDigit]
  dsimp only [place]
  rw [pow_add (2 : ℝ) (ηBits + 10 * d) u, pow_add (2 : ℝ) ηBits (10 * d),
    pow_mul (2 : ℝ) 10 d]
  simp only [one_div, inv_pow]
  norm_num
  field_simp

/-- The common input unit bounds the previous clamped row plus the current increment, the
previous default, and the floor. -/
theorem retentionInput_bounds {ι : Type} {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {M j : ℕ} (b : ℕ) (hj : j < groups M)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1) :
    let U : ℝ := 2 ^ retentionInputExp b (dyadicSlack (groups M) j)
    (∀ y i, |CandidateRow.input mask n K ρ (clampRange b M) Δ j y i| ≤ U) ∧
      |(CandidateRow.state mask n K ρ (clampRange b M) Δ j).defaultValue| ≤ U ∧
      |ρ j| ≤ U := by
  let d := dyadicSlack (groups M) j
  let prev : ℝ := 2 ^ (b + 6 * d)
  let U : ℝ := 2 ^ retentionInputExp b d
  let state := CandidateRow.state mask n K ρ (clampRange b M) Δ j
  have hprev : 0 ≤ prev := by positivity
  have hU : prev + prev = U := by
    change (2 : ℝ) ^ (b + 6 * d) + 2 ^ (b + 6 * d) = 2 ^ (b + 6 * d + 1)
    rw [pow_succ]
    ring
  have hR (k : ℕ) : 0 ≤ clampRange b M k := by unfold clampRange; positivity
  have hstate : (∀ y i, |state.row y i| ≤ prev) ∧ |state.defaultValue| ≤ prev := by
    cases j with
    | zero =>
      refine ⟨fun y i => ?_, ?_⟩ <;> simpa [state, clampedIterate] using hprev
    | succ k =>
      have hscale : clampRange b M k = prev := by
        have hslack : dyadicSlack (groups M) k = 2 * d := dyadicSlack_succ hj
        simp only [clampRange, prev, hslack]
        congr 1
        omega
      refine ⟨?_, ?_⟩
      · intro y i
        rw [← hscale]
        exact abs_clampedIterate_le ⟨0, 0⟩ k (hR k) y i
      · rw [abs_of_nonneg (clampedIterate_default_nonneg le_rfl (fun i _ => hR i)), ← hscale]
        exact clampedIterate_default_le ⟨0, 0⟩ k
  have hΔunit : clampRange b M j ≤ prev := by
    change (2 : ℝ) ^ (b + 3 * d) ≤ 2 ^ (b + 6 * d)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨?_, hstate.2.trans ?_, hρ.trans ?_⟩
  · intro y i
    change |state.row y i + Δ j y i| ≤ U
    exact ((abs_add_le ..).trans
      (add_le_add (hstate.1 y i) ((hΔ y i).trans hΔunit))).trans_eq hU
  · change prev ≤ U
    rw [← hU]
    exact le_add_of_nonneg_right hprev
  · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

private def sizeExpr : NumExpr (Fin 2) :=
  let first : NumExpr (Fin 2) := .leaf 0
  let second : NumExpr (Fin 2) := .leaf 1
  .maximum (.maximum first (.neg first)) (.maximum second (.neg second))

private theorem sizeExpr_valid {a : Fin 2 → ℝ} (h : ∀ i, |a i| ≤ 1) : sizeExpr.Valid a :=
  ⟨⟨h 0, h 0⟩, ⟨h 1, h 1⟩⟩

private theorem sizeExpr_eval (a : Fin 2 → ℝ) : sizeExpr.eval a = entrySize a := by
  simp only [sizeExpr, NumExpr.eval, ← abs_eq_max_neg, entrySize]

/-- The entry size expression. The rank uses the input unit, and the comparison uses twice
that unit. -/
def retentionSizeExpr (half : Bool) : NumExpr (Fin 2) :=
  if half then .add 0 1 sizeExpr (.const 0 1) else sizeExpr

/-- Size reads enter the numeric scheduler at an operation, for either normalization. -/
theorem retentionSizeExpr_nonleaf (half : Bool) :
    (NumNode.main (retentionSizeExpr half)).leaf? = none := by
  cases half <;> rfl

/-- Both size expressions fit a numeric call band with zero outer places. -/
theorem retentionSizeExpr_shape (half : Bool) :
    (retentionSizeExpr half).NoReciprocal ∧ (retentionSizeExpr half).height < 32 := by
  cases half <;> simp [retentionSizeExpr, sizeExpr, NumExpr.NoReciprocal, NumExpr.height]

/-- The normalized threshold inputs. The rank takes the full entry size of each representative. -/
inductive RetentionCutoffInput where
  /-- The old default. -/
  | oldDefault
  /-- The group floor. -/
  | floor
  /-- The zero-padded order statistic of the representative sizes. -/
  | rank
  deriving DecidableEq

/-- The buffered row threshold, in the common input unit. -/
@[expose] def retentionThresholdExpr : NumExpr RetentionCutoffInput :=
  .maximum (.leaf .oldDefault) (.maximum (.leaf .floor) (.leaf .rank))

/-- The comparison cutoff in twice the input unit. It adds half of the floor to the threshold. -/
@[expose] def retentionCutoffExpr : NumExpr RetentionCutoffInput :=
  .add 0 1 retentionThresholdExpr (.add 0 1 (.leaf .floor) (.const 0 1))

/-- The threshold and the buffered cutoff fit numeric call bands with zero outer places. -/
theorem retentionThresholdExpr_shape :
    retentionThresholdExpr.NoReciprocal ∧ retentionThresholdExpr.height < 32 := by
  simp [retentionThresholdExpr, NumExpr.NoReciprocal, NumExpr.height]

theorem retentionCutoffExpr_shape :
    retentionCutoffExpr.NoReciprocal ∧ retentionCutoffExpr.height < 32 := by
  simp [retentionCutoffExpr, retentionThresholdExpr, NumExpr.NoReciprocal, NumExpr.height]

/-- Digits for the input row in a common unit, before taking its order statistics. -/
structure RetentionInputDigits (ι : Type) where
  /-- The two signals of an entry at a row position. -/
  entry : ι → Fin 2 → ℕ → Dig
  /-- The default from the previous group. -/
  oldDefault : ℕ → Dig

/-- Digits of an entry size in twice the unit of its input coordinates. -/
@[expose] noncomputable def halfSizeDigits (coordinate : Fin 2 → ℕ → Dig) (t : ℕ) : Dig :=
  NumCtx.dig coordinate ⟨.main (retentionSizeExpr true), t, 0⟩

namespace RetentionInputDigits

variable {ι : Type} (x : RetentionInputDigits ι)

/-- Digits of a candidate size in the input unit, or zero when it has no representative
position. These are the operands of the rank. -/
@[expose] noncomputable def rankOperand (pos : ℕ → Option ι) (c t : ℕ) : Dig :=
  (pos c).elim zeroDig fun y => NumCtx.dig (x.entry y) ⟨.main (retentionSizeExpr false), t, 0⟩

/-- The cutoff expression reads the old default, floor and order statistic. -/
@[expose] noncomputable def cutoffOperand (floor : ℕ → Dig)
    (pos : ℕ → Option ι) (k count : ℕ) :
    RetentionCutoffInput → ℕ → Dig
  | .oldDefault => x.oldDefault
  | .floor => floor
  | .rank => rankDigits k count (x.rankOperand pos)

/-- The exact threshold in the input unit, shared by retention and the row update. -/
@[expose] noncomputable def thresholdDigits (floor : ℕ → Dig)
    (pos : ℕ → Option ι) (k count t : ℕ) : Dig :=
  NumCtx.dig (x.cutoffOperand floor pos k count) ⟨.main retentionThresholdExpr, t, 0⟩

/-- Digits of a representative's first signal, with zero padding for missing positions. -/
@[expose] noncomputable def firstRankOperand (pos : ℕ → Option ι) (c t : ℕ) : Dig :=
  (pos c).elim zeroDig fun y => x.entry y 0 t

/-- The guarded operand of a group rank. The threshold ranks full sizes, and the default
update ranks first coordinates. -/
@[expose] noncomputable def groupRankOperand (threshold : Bool) (pos : ℕ → Option ι) :
    ℕ → ℕ → Dig :=
  if threshold then x.rankOperand pos else x.firstRankOperand pos

/-- Digits of the cutoff in twice the unit of the input streams. -/
@[expose] noncomputable def cutoff (floor : ℕ → Dig) (pos : ℕ → Option ι)
    (k count t : ℕ) : Dig :=
  NumCtx.dig (x.cutoffOperand floor pos k count) ⟨.main retentionCutoffExpr, t, 0⟩

/-- The buffered retention decision for a numbered candidate in a group. Missing
representatives supply zero and are rejected by the comparison. -/
@[expose] noncomputable def retains (pos : ℕ → Option ι)
    (capacity count b ηBits slack candidate : ℕ) : Bool :=
  retentionDecision (retentionPlace (b + 2) 6 ηBits slack) (pos candidate).isSome
    (fun t => (pos candidate).elim zeroDig fun y => halfSizeDigits (x.entry y) t)
    (x.cutoff (retentionFloorDigit b ηBits slack) pos capacity count)

private theorem scale_entrySize (v : Fin 2 → ℝ) {U : ℝ} (hU : 0 ≤ U) :
    U * entrySize v = entrySize (fun i => U * v i) := by
  simp only [entrySize, mul_max_of_nonneg _ _ hU, abs_mul, abs_of_nonneg hU]

variable {U : ℝ} {w : ι → Fin 2 → ℝ}
  (hU : 0 < U) (hentry : ∀ y i, |streamVal fun t => (x.entry y i t).val| ≤ 1)
  (hw : ∀ y i, U * streamVal (fun t => (x.entry y i t).val) = w y i)

include hU hentry hw in
/-- The comparison size represents the mathematical entry size in twice the input unit. -/
theorem compareSize_value (y : ι) :
    2 * U * streamVal (fun t => (halfSizeDigits (x.entry y) t).val) = entrySize (w y) := by
  have hv : (retentionSizeExpr true).Valid (fun i => streamVal fun t => (x.entry y i t).val) :=
    NumExpr.valid_halfAdd (sizeExpr_valid (hentry y)) (by simp [NumExpr.Valid])
  change 2 * U * (streamVal fun t => (NumCtx.dig (x.entry y)
    ⟨.main (retentionSizeExpr true), t, 0⟩).val) = entrySize (w y)
  rw [NumExpr.streamVal_dig (x := x.entry y) hv]
  simp only [retentionSizeExpr, ↓reduceIte, NumExpr.eval, sizeExpr_eval]
  norm_num
  rw [← mul_assoc (2 * U) (1 / 2 : ℝ), show 2 * U * (1 / 2 : ℝ) = U by ring,
    scale_entrySize _ hU.le]
  simp only [hw]

include hentry in
private theorem rankOperand_value (pos : ℕ → Option ι) (c : ℕ) :
    (streamVal fun t => (x.rankOperand pos c t).val) =
      PosList.guarded pos (fun y => entrySize (fun i => streamVal fun t => (x.entry y i t).val))
        c := by
  unfold rankOperand
  cases hp : pos c with
  | none => simp [PosList.guarded, hp, streamVal, zeroDig]
  | some y =>
    simp only [Option.elim_some, PosList.guarded, hp]
    change (streamVal fun t => (NumCtx.dig (x.entry y) ⟨.main sizeExpr, t, 0⟩).val) = _
    rw [NumExpr.streamVal_dig (x := x.entry y) (sizeExpr_valid (hentry y)), sizeExpr_eval]

include hentry in
/-- Each guarded rank operand is normalized when the input coordinates are normalized. -/
theorem groupRankOperand_norm (threshold : Bool) (pos : ℕ → Option ι) (i : ℕ) :
    |streamVal (fun t => (x.groupRankOperand threshold pos i t).val)| ≤ 1 := by
  cases threshold
  · simp only [groupRankOperand, Bool.false_eq_true, ↓reduceIte]
    cases hp : pos i with
    | none => simp [firstRankOperand, hp, streamVal, zeroDig]
    | some y => simpa only [firstRankOperand, hp, Option.elim_some] using hentry y 0
  · rw [groupRankOperand, ite_eq_left rfl, x.rankOperand_value hentry pos i]
    cases hp : pos i with
    | none => simp [PosList.guarded, hp]
    | some y =>
      simp only [PosList.guarded, hp, Option.elim_some, ← sizeExpr_eval]
      exact NumExpr.abs_eval_le_one (sizeExpr_valid (hentry y))

private theorem rank_stream_spec {U : ℝ} (hU : 0 < U) (k count : ℕ)
    (operand : ℕ → ℕ → Dig) (value : ℕ → ℝ)
    (hnorm : ∀ i < count, |streamVal (fun t => (operand i t).val)| ≤ 1)
    (hval : ∀ i < count, U * streamVal (fun t => (operand i t).val) = value i) :
    |streamVal (fun t => (rankDigits k count operand t).val)| ≤ 1 ∧
      U * streamVal (fun t => (rankDigits k count operand t).val) =
        Finset.kthLargest k (Finset.range count) value := by
  rw [streamVal_rankDigits k count operand hnorm]
  constructor
  · rw [abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le (by norm_num) fun i hi =>
      (abs_le.mp (hnorm i (Finset.mem_range.mp hi))).2
  · rw [← Finset.kthLargest_map_zero (f := (U * ·))
      (fun a b hab => mul_lt_mul_of_pos_left hab hU) (mul_zero U)]
    exact Finset.kthLargest_congr fun i hi => hval i (Finset.mem_range.mp hi)

include hU hentry hw in
private theorem threshold_expr_spec (floor : ℕ → Dig) {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ R : ℕ → ℝ} {j : ℕ}
    (hn : ∀ i, 0 < n i) (hR : ∀ i, 0 ≤ R i) (ht : ∀ i < j, X.Tests n K ρ R i)
    (hw' : w = CandidateRow.input mask n K ρ R Δ j)
    (hz : U * streamVal (fun t => (x.oldDefault t).val) =
      (CandidateRow.state mask n K ρ R Δ j).defaultValue)
    (hfloor : U * streamVal (fun t => (floor t).val) = ρ j)
    (hzBound : |streamVal fun t => (x.oldDefault t).val| ≤ 1)
    (hfloorBound : |streamVal fun t => (floor t).val| ≤ 1) :
    let a o := streamVal fun t => (x.cutoffOperand floor (X.repPos n j) (n j) (X.count n j) o t).val
    retentionThresholdExpr.Valid a ∧
      U * retentionThresholdExpr.eval a = CandidateRow.thresholdAt mask n K ρ R Δ j := by
  intro a
  let pos := X.repPos n j
  obtain ⟨hrankBound, hrank⟩ := rank_stream_spec hU (n j) (X.count n j) (x.rankOperand pos)
    (PosList.guarded pos (entrySize ∘ w))
    (fun i _ => x.groupRankOperand_norm hentry true pos i)
    (fun i _ => by
      rw [x.rankOperand_value hentry pos i]
      cases hp : pos i with
      | none => simp [PosList.guarded, hp]
      | some y =>
        simp only [PosList.guarded, hp, Option.elim_some, Function.comp_apply,
          scale_entrySize _ hU.le, hw])
  refine ⟨⟨hzBound, hfloorBound, hrankBound⟩, ?_⟩
  simp only [retentionThresholdExpr, NumExpr.eval, mul_max_of_nonneg _ _ hU.le]
  change max (U * streamVal (fun t => (x.oldDefault t).val))
    (max (U * streamVal (fun t => (floor t).val))
      (U * streamVal (fun t => (rankDigits (n j) (X.count n j) (x.rankOperand pos) t).val))) = _
  rw [hz, hfloor, hrank, X.threshold_eq hn hR ht, hw']
  rfl

include hU hentry hw in
/-- If the previous group tests are valid, the threshold digits represent the current threshold
in the input unit and have absolute stream value at most one. -/
theorem thresholdDigits_spec (floor : ℕ → Dig) {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ R : ℕ → ℝ} {j : ℕ}
    (hn : ∀ i, 0 < n i) (hR : ∀ i, 0 ≤ R i) (ht : ∀ i < j, X.Tests n K ρ R i)
    (hw' : w = CandidateRow.input mask n K ρ R Δ j)
    (hz : U * streamVal (fun t => (x.oldDefault t).val) =
      (CandidateRow.state mask n K ρ R Δ j).defaultValue)
    (hfloor : U * streamVal (fun t => (floor t).val) = ρ j)
    (hzBound : |streamVal fun t => (x.oldDefault t).val| ≤ 1)
    (hfloorBound : |streamVal fun t => (floor t).val| ≤ 1) :
    let val := streamVal (fun t =>
      (x.thresholdDigits floor (X.repPos n j) (n j) (X.count n j) t).val)
    |val| ≤ 1 ∧ U * val = CandidateRow.thresholdAt mask n K ρ R Δ j := by
  obtain ⟨hvalid, hval⟩ :=
    x.threshold_expr_spec hU hentry hw floor X hn hR ht hw' hz hfloor hzBound hfloorBound
  dsimp only [thresholdDigits]
  rw [NumExpr.streamVal_dig _ hvalid]
  exact ⟨NumExpr.abs_eval_le_one hvalid, hval⟩

include hU hentry hw in
/-- The guarded first-signal rank is normalized and represents the zero-padded order statistic. -/
theorem firstRankDigits_spec (pos : ℕ → Option ι) (k count : ℕ) :
    let val := streamVal (fun t => (rankDigits k count (x.firstRankOperand pos) t).val)
    |val| ≤ 1 ∧ U * val = Finset.kthLargest k (Finset.range count)
      (PosList.guarded pos (fun y => w y 0)) := by
  apply rank_stream_spec hU
  · exact fun i _ => x.groupRankOperand_norm hentry false pos i
  · intro i _
    cases hp : pos i with
    | none => simp [firstRankOperand, PosList.guarded, hp, streamVal, zeroDig]
    | some y => simpa only [firstRankOperand, PosList.guarded, hp, Option.elim_some] using hw y 0

include hU hentry hw in
/-- If earlier groups passed the retention specification, the cutoff stream represents the
current group's threshold plus half its floor, in twice the input unit. -/
theorem cutoff_value (floor : ℕ → Dig) {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ R : ℕ → ℝ} {j : ℕ}
    (hn : ∀ i, 0 < n i) (hR : ∀ i, 0 ≤ R i) (ht : ∀ i < j, X.Tests n K ρ R i)
    (hw' : w = CandidateRow.input mask n K ρ R Δ j)
    (hz : U * streamVal (fun t => (x.oldDefault t).val) =
      (CandidateRow.state mask n K ρ R Δ j).defaultValue)
    (hfloor : U * streamVal (fun t => (floor t).val) = ρ j)
    (hzBound : |streamVal fun t => (x.oldDefault t).val| ≤ 1)
    (hfloorBound : |streamVal fun t => (floor t).val| ≤ 1) :
    2 * U * streamVal (fun t => (x.cutoff floor (X.repPos n j) (n j) (X.count n j) t).val) =
      CandidateRow.thresholdAt mask n K ρ R Δ j + ρ j / 2 := by
  obtain ⟨hvalid, hval⟩ :=
    x.threshold_expr_spec hU hentry hw floor X hn hR ht hw' hz hfloor hzBound hfloorBound
  let operand := x.cutoffOperand floor (X.repPos n j) (n j) (X.count n j)
  let a o := streamVal fun t => (operand o t).val
  have ha : retentionCutoffExpr.Valid a :=
    NumExpr.valid_halfAdd hvalid (NumExpr.valid_halfAdd hfloorBound (by simp [NumExpr.Valid]))
  change 2 * U * streamVal (fun t => (NumCtx.dig operand ⟨.main retentionCutoffExpr, t, 0⟩).val) = _
  rw [NumExpr.streamVal_dig _ ha]
  change 2 * U * retentionCutoffExpr.eval a = _
  calc
    _ = U * retentionThresholdExpr.eval a + (U * a .floor) / 2 := by
      simp only [retentionCutoffExpr, NumExpr.eval, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one,
        zero_div]
      ring
    _ = _ := by
      change U * retentionThresholdExpr.eval a +
        (U * streamVal (fun t => (floor t).val)) / 2 = _
      rw [hval, hfloor]

/-- The retention procedure supplies the group's tests with the estimator's clamp range and
exact dyadic floor. The input digit answers represent the previous clamped row plus the
increment, in the unit `2 ^ retentionInputExp b d`. -/
theorem tests_of_retentionProc {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ}
    (X : CandidateRow mask Δ) {n K : ℕ → ℕ} (b ηBits : ℕ) {M j : ℕ} (hj : j < groups M)
    (hn : ∀ i, 0 < n i) (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j)
    {S : Type} {encQ : Option (ℕ × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
      fun q => (encPair encNat encNat q).length)
    (s : S) (answer : ℕ → (Unit ⊕ Option (ℕ × ℕ)) → S → (Bool ⊕ Dig) × S) :
    let g := groups M
    let d := dyadicSlack g j
    let R := clampRange b M
    let ρ := dyadicFloor (((2 : ℝ) ^ ηBits)⁻¹) g
    let U : ℝ := 2 ^ retentionInputExp b d
    let floor := retentionFloorDigit b ηBits d
    (∀ i < j, X.Tests n K ρ R i) →
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) =
      CandidateRow.input mask n K ρ R Δ j y i) →
    U * streamVal (fun t => (x.oldDefault t).val) =
      (CandidateRow.state mask n K ρ R Δ j).defaultValue →
    (∀ c < X.count n j, answer c (.inl ()) s = (.inl (X.repPos n j c).isSome, s)) →
    (∀ c < X.count n j, ∀ {y}, X.repPos n j c = some y →
      ∀ t ≤ retentionPlace (b + 2) 6 ηBits d,
        answer c (.inr (some (0, t))) s = (.inr (halfSizeDigits (x.entry y) t), s)) →
    (∀ c < X.count n j, (X.repPos n j c).isSome →
      ∀ t ≤ retentionPlace (b + 2) 6 ηBits d,
        answer c (.inr (some (1, t))) s =
          (.inr (x.cutoff floor (X.repPos n j) (n j) (X.count n j) t), s)) →
    (∀ c, (answer c (.inr none) s).2 = s) →
    (∀ c < X.count n j, X.keep j c =
      (((retentionProc encB hQ (b + 2) 6 ηBits).script d).run (answer c) s).1) →
    X.Tests n K ρ R j := by
  intro g d R ρ U floor ht hw hz hrep hsize hcutoff hnoop hkeep
  have hU : 0 < U := by dsimp only [U]; positivity
  have hR (k : ℕ) : 0 ≤ R k := by unfold R clampRange; positivity
  have hρ : |ρ j| ≤ 1 := by
    have hη : ((2 : ℝ) ^ ηBits)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    dsimp only [ρ, dyadicFloor]
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 1 * (1 / 1024 : ℝ) ^ d := mul_le_mul_of_nonneg_right hη (by positivity)
      _ ≤ 1 := by rw [one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨hwBound, hzBound, hρBound⟩ := retentionInput_bounds (mask := mask) (Δ := Δ)
    (n := n) (K := K) (ρ := ρ) b hj hΔ hρ
  have hfloor : U * streamVal (fun t => (floor t).val) = ρ j :=
    retentionFloorDigit_value b ηBits g j
  have hnorm {a y : ℝ} (ha : U * a = y) (hy : |y| ≤ U) : |a| ≤ 1 := by
    rw [← ha, abs_mul, abs_of_pos hU] at hy
    exact (mul_le_mul_iff_right₀ hU).mp (by simpa only [mul_one] using hy)
  have he y i := hnorm (hw y i) (hwBound y i)
  have hunit : 2 * U ≤ (2 : ℝ) ^ ((b + 2) + 6 * d) := by
    change 2 * (2 : ℝ) ^ (b + 6 * d + 1) ≤ 2 ^ (b + 2 + 6 * d)
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  let size c t := (X.repPos n j c).elim zeroDig fun y => halfSizeDigits (x.entry y) t
  have hcut :=
    x.cutoff_value hU he hw floor X hn hR ht rfl hz hfloor (hnorm hz hzBound) (hnorm hfloor hρBound)
  refine retentionProc_tests encB hQ (b + 2) 6 ηBits g j (by positivity) hunit
    (le_of_eq (one_div _)) size (x.cutoff floor (X.repPos n j) (n j) (X.count n j)) s answer
    hcut ?_ hrep ?_ hcutoff hnoop hkeep
  · intro c hc y hy
    simpa only [size, hy, Option.elim_some] using x.compareSize_value hU he hw y
  · intro c hc hsome t ht
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
    simpa only [size, hy, Option.elim_some] using hsize c hc hy t ht

end RetentionInputDigits

end Matrix.HierarchyParams.H4RankEnvironment
