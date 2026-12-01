/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DetectorLineDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MidpointRewardDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ParentRewardDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorEstimateDigits

/-!
# Vector line digits in a common unit

The detector order statistic and the parent reward use unit scale. Delay
their output digits so they share the midpoint reward's row and port scale.
The numbered line selects the parent or midpoint branch and its copy symbol.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams

/-- Select the numbered line and return a digit in unit `2 ^ (c + r)`.
The detector uses the supplied predecessor list and its score streams.
The midpoint is already in this unit, and the other branches enter it by a delay. -/
noncomputable def VecCallData.lineDigit {m : ℕ} (a : VecCallData)
    (P rounds rank count c r x i : ℕ)
    (predecessor : ℕ → ℕ → Option ℕ) (score : ℕ → ℕ → ℕ → Dig)
    (position : RowCallData m → ℕ → Option ℕ) (readRow : RowCallData m → ℕ → ℕ → Dig)
    (readVec : VecCallData → ℕ → ℕ → Dig) (t : ℕ) : Dig :=
  match a.task.kind with
  | .detector d =>
    delayDigit (c + r) (detectorLineDigits (predecessor d) (score d) c rank count) t
  | .reward =>
    let q := VecKind.reward.lineAt m i
    if q.1 then a.midpointRewardDigit P rounds count r q.2 position readRow readVec x t
    else delayDigit (c + r) (a.parentRewardDigit P rounds q.2 readVec x) t

/-- The selected line digit has the same value as its supplied branch, converted to
the common scale. This preserves the value for the parent and detector branches. -/
theorem VecCallData.lineDigit_value {m : ℕ} (a : VecCallData)
    (P rounds rank count c r x i : ℕ)
    (predecessor : ℕ → ℕ → Option ℕ) (score : ℕ → ℕ → ℕ → Dig)
    (position : RowCallData m → ℕ → Option ℕ) (readRow : RowCallData m → ℕ → ℕ → Dig)
    (readVec : VecCallData → ℕ → ℕ → Dig) :
    (2 : ℝ) ^ (c + r) * streamVal (fun t =>
      (a.lineDigit P rounds rank count c r x i predecessor score position readRow readVec t).val) =
      match a.task.kind with
      | .detector d =>
        streamVal (fun t => (detectorLineDigits (predecessor d) (score d) c rank count t).val)
      | .reward =>
        let q := VecKind.reward.lineAt m i
        if q.1 then (2 : ℝ) ^ (c + r) * streamVal (fun t =>
          (a.midpointRewardDigit P rounds count r q.2 position readRow readVec x t).val)
        else streamVal (fun t => (a.parentRewardDigit P rounds q.2 readVec x t).val) := by
  have hdelay (s : ℕ → Dig) :
      (2 : ℝ) ^ (c + r) * streamVal (fun t => (delayDigit (c + r) s t).val) =
        streamVal (fun t => (s t).val) := by
    rw [streamVal_delayDigit, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  cases h : a.task.kind with
  | detector j => simp only [lineDigit, h, hdelay]
  | reward =>
    by_cases hmid : (VecKind.reward.lineAt m i).1 = true
    · simp only [lineDigit, h, ite_eq_left hmid]
    · simp only [lineDigit, h, ite_eq_right hmid, hdelay]

end Matrix.HierarchyParams.H4RankEnvironment
