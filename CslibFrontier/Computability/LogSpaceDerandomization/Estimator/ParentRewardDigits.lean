/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyParentRead
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyPortDigit

/-!
# Digits of the reward at the copy parent

The parent line of a reward first enters through the line's copy symbol.
It reads the preceding reward and the detectors for the copy weight at the
parent, then restores the original cursor through the same symbol. When the
symbol does not match, the line returns zero without requesting a digit.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.VecCallData

open Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Matrix.FourthRootHierarchyParams

/-- At the parent, read the preceding reward and apply the copy weight. Both kinds of
operands use the line's clock and environmental registers. -/
noncomputable def parentRewardAtDigit {m : ℕ} (r : VecCallData) (P rounds : ℕ)
    (i : Fin (m + 1)) (read : VecCallData → ℕ → ℕ → Dig) (z t : ℕ) : Dig :=
  let corr := r.correctionCall P rounds i 0
  copyWeightedDigits (decide (i = 0)) rounds (read (r.parentRewardCall P i) z)
    (fun l => read (corr.sourceDetectorCall l) z) t

/-- Return zero at a source with the wrong symbol; otherwise read the parent line. -/
noncomputable def parentRewardDigit {m : ℕ} (r : VecCallData) (P rounds : ℕ)
    (i : Fin (m + 1)) (read : VecCallData → ℕ → ℕ → Dig) (x t : ℕ) : Dig :=
  let move := copyEnter m i x
  if move.1 then r.parentRewardAtDigit P rounds i read move.2 t else zeroDig

private theorem parentReward_rejected {P : ℕ} {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (i : Fin (HP.m + 1)) (x : ZMod P) (hi : HierarchyBase.symbol HP x ≠ i) :
    copyEnter HP.m i x.val = (false, x.val) := by
  rw [copyEnter, ite_eq_right]
  exact fun h => hi (Fin.ext h)

open Classical in
/-- The guarded parent digit stream is the reward's line with no midpoint sum. The only
vector replies used in the proof are at the parent and at the line's clock. -/
theorem parentRewardDigit_value {P : ℕ} [Fact P.Prime] (E : Estimates P concreteParams)
    (v : VecTask P) (M : ℕ) (σ : Environment P 3) (x : ZMod P)
    (i : Fin (concreteParams.m + 1)) (read : VecCallData → ℕ → ℕ → Dig)
    (hkind : v.kind = .reward) (hE : E.Shaped)
    (hread : HierarchyBase.symbol concreteParams x = i →
      ∀ w : VecTask P, (streamVal (fun t =>
        (read ⟨.ofTask w, M, ofEnv σ⟩ (HierarchyBase.parent concreteParams x).val t).val)) =
          E.vec w σ (HierarchyBase.parent concreteParams x)) :
    let r : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    (streamVal fun t => (r.parentRewardDigit P concreteParams.k i read x.val t).val) =
      v.line E.row E.vec (v.weights E.vec) (false, i) σ x := by
  intro r
  let z := HierarchyBase.parent concreteParams x
  rw [VecTask.line, hkind]
  by_cases hi : HierarchyBase.symbol concreteParams x = i
  · have he := (copyEnter_eq_true_iff i x z).mpr ⟨hi, rfl⟩
    simp only [hi, ↓reduceIte, parentRewardDigit, he, parentRewardAtDigit]
    let V l := E.vec (sourceDetector (v.corrFrame i) (v.stage - 1) l)
    let w := read (r.parentRewardCall P i) z.val
    let d l := read ((r.correctionCall P concreteParams.k i 0).sourceDetectorCall l) z.val
    have hw : (streamVal fun t => (w t).val) = E.vec (v.same i) σ z := by
      unfold w
      rw [parentRewardCall_ofTask]
      exact hread hi _
    have hwBound : |streamVal (fun t => (w t).val)| ≤ 1 := by
      obtain ⟨hn, hu⟩ := hE.vec (v.same i) σ z
      rw [hw, abs_of_nonneg hn]
      exact hu
    have hd (l : ℕ) :
        (streamVal fun t => (d l t).val) = V l σ z ∧ |V l σ z| ≤ 1 := by
      have hw₁ : (streamVal fun t => (d l t).val) = V l σ z := by
        unfold d
        rw [correctionCall_ofTask, RowCallData.sourceDetectorCall_ofTask]
        exact hread hi _
      obtain ⟨hn, hu⟩ := hE.vec (sourceDetector (v.corrFrame i) (v.stage - 1) l) σ z
      exact ⟨hw₁, by simpa only [V, abs_of_nonneg hn] using hu⟩
    have hs := copyWeightedDigits_value i σ z V w d (U := 1) (v := E.vec (v.same i) σ z)
      (by simpa only [one_mul] using hw) hwBound (fun _ l _ => hd l)
    simpa only [one_mul, w, d, z, V, VecTask.weights, Bool.false_eq_true, ↓reduceIte] using hs
  · simp [hi, parentRewardDigit, parentReward_rejected i x hi, streamVal, zeroDig]

/-- Run the reversible parent read using the digit procedure at the parent cursor.
On a rejected symbol the digit callback is unconstrained. -/
theorem run_parentRewardDigit {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (r : VecCallData) (rounds : ℕ) (i : Fin (HP.m + 1)) (read : VecCallData → ℕ → ℕ → Dig)
    (x : ZMod P) (t : ℕ) (readDigit : ℕ → Dig × ℕ)
    (hr : HierarchyBase.symbol HP x = i →
      let z := (HierarchyBase.parent HP x).val
      readDigit z = (r.parentRewardAtDigit P rounds i read z t, z)) :
    (CopyParentRead.proc.script ()).run
      (CopyParentRead.oracle (copyEnter HP.m i) readDigit (fun z => (copyComplete HP.m P i z).2))
      x.val = (r.parentRewardDigit P rounds i read x.val t, x.val) := by
  by_cases hi : HierarchyBase.symbol HP x = i
  · have he := (copyEnter_eq_true_iff i x (HierarchyBase.parent HP x)).mpr ⟨hi, rfl⟩
    rw [CopyParentRead.run_proc_of_copy i x hi readDigit (congrArg Prod.snd (hr hi))]
    simp only [parentRewardDigit, he, ↓reduceIte, hr hi]
  · simp [CopyParentRead.run_proc, parentRewardDigit, parentReward_rejected i x hi]

end Matrix.HierarchyParams.H4RankEnvironment.VecCallData
