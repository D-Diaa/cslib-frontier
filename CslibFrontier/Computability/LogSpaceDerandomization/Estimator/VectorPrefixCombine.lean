/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefixSum
public import CslibFrontier.Computability.StreamArithmetic.ShiftClipProc
import CslibFrontier.Computability.StreamArithmetic.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize

/-!
# Vector prefix digits and the final clamp

Group increments have different output scales. Delay each stream to a common
dyadic unit and sum the aligned streams. The final shift and clamp then give
the vector estimate in unit scale. The common unit depends on the number of
groups and their bounds, with the original line unit applied at the clamp.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.LogSpaceEstimation Cslib.RowCompression NormalizedMoments
open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace
open Finset Matrix.FourthRootHierarchyParams
open scoped BigOperators

/-- The extra output scale for the sum of all groups when the lines have unit bound. -/
def vecPrefixScale (lines M : ℕ) : ℕ :=
  (groups M * (2 * lines * (M + 1))).size

/-- The group operand aligned to the common scale of the prefix. -/
noncomputable def VecCallData.prefixOperand (a : VecCallData) (P m lines walk x j : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  let d := dyadicSlack (groups a.clock) j
  delayDigit (vecPrefixScale lines a.clock - vecGroupScale lines d)
    (a.groupDigits P m lines walk d x read) t

/-- Use one operand per slack group and sum at their common scale. -/
def vecPrefixPar (M t : ℕ) : SumDigPar :=
  let count := groups M
  (t, count.size, count.size, count)

/-- The prefix sum parameters are computed in the budget of the caller's registers. -/
theorem budget_vecPrefixPar {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {M t : α → ℕ}
    (hM : ComputableInSpace M enc encNat S) (ht : ComputableInSpace t enc encNat S) :
    ComputableInSpace (fun x => vecPrefixPar (M x) (t x)) enc encSumDigPar S := by
  let hcount := budget_natSucc (budget_comp_linear natLogTwo hM)
  exact budget_prod ht (budget_prod (budget_comp_linear natSize hcount)
    (budget_prod (budget_comp_linear natSizeUnary hcount) hcount))

/-- The full prefix, scaled by the line unit and the common prefix scale. -/
noncomputable def VecCallData.prefixDigits (a : VecCallData) (P m lines walk x : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  let c := vecPrefixPar a.clock t
  sumDigits (a.prefixOperand P m lines walk x · read) c.count c.shift c.width t

private theorem prefixCount_le (M : ℕ) : groups M ≤ 2 ^ (groups M).size :=
  (Nat.size_le.mp (le_refl (groups M).size)).le

/-- Run the bounded-residue sum on the group streams after aligning their scales. -/
theorem VecCallData.run_prefixDigits {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q)
      (encPair encNat encNat) encQ fun q => (encPair encNat encNat q).length)
    {S : Type} (a : VecCallData) (P m lines walk x t : ℕ)
    (read : ℕ → VecCallData → ℕ → Dig) (oracle : Option (ℕ × ℕ) → S → Dig × S) (s : S)
    (hread : ∀ i < groups a.clock, ∀ j,
      oracle (some (i, j)) s = (a.prefixOperand P m lines walk x i read j, s))
    (hnoop : (oracle none s).2 = s)
    (hnorm : |∑ i ∈ range (groups a.clock),
      streamVal (fun j => (a.prefixOperand P m lines walk x i read j).val)| ≤ 1) :
    ((sumProc encDig hQ).script (vecPrefixPar a.clock t)).run oracle s =
      (a.prefixDigits P m lines walk x read t, s) := by
  refine run_sumProc encDig hQ _ hread hnoop (prefixCount_le a.clock) ?_
  change |((2 : ℝ) ^ (groups a.clock).size / 2 ^ (groups a.clock).size) * _| ≤ 1
  rwa [div_self (by positivity), one_mul]

private theorem scale_group_le (lines M j : ℕ) :
    vecGroupScale lines (dyadicSlack (groups M) j) ≤ vecPrefixScale lines M := by
  apply Nat.size_le_size
  calc
    2 * lines * dyadicSlack (groups M) j ≤ 2 * lines * (M + 1) :=
      Nat.mul_le_mul_left _ (dyadicSlack_groups_le M j)
    _ = 1 * (2 * lines * (M + 1)) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by simp [groups])

open Classical in
/-- The aligned operands have total value in the signed unit interval. Removing their
common scale recovers the full prefix of the normalized lines. -/
theorem prefixDigits_spec {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ)
    (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b, b < M → ∀ env,
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x)
    (hZ : ∀ i m env, |Z i m env x| ≤ 1) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    |∑ j ∈ range (groups M),
        streamVal (fun t => (a.prefixOperand P HP.m L walk x.val j read t).val)| ≤ 1 ∧
      (2 : ℝ) ^ vecPrefixScale L M * streamVal
        (fun t => (a.prefixDigits P HP.m L walk x.val read t).val) =
          slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
            (fun _ => 0) (fun i b => vecTable (Z i b)) 1 σ x 0 := by
  intro a
  let R : ℝ := 2 ^ vecPrefixScale L M
  have hR : 0 < R := by dsimp [R]; positivity
  let f j := a.prefixOperand P HP.m L walk x.val j read
  let atSlack δ := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
    (fun _ => 0) (fun i b => vecTable (Z i b)) δ σ x 0
  let increment j := let d := dyadicSlack (groups M) j; atSlack d - atSlack (2 * d)
  have hf (j : ℕ) : R * streamVal (fun t => (f j t).val) = increment j := by
    let d := dyadicSlack (groups M) j
    let s := vecGroupScale L d
    let e := vecPrefixScale L M - s
    let y := a.groupDigits P HP.m L walk d x.val read
    have hu : (2 : ℝ) ^ (e + s) = R := by
      rw [Nat.sub_add_cancel (scale_group_le L M j)]
    change R * streamVal (fun t => (delayDigit e y t).val) = _
    rw [streamVal_delayDigit, ← hu, pow_add]
    have hinv : (2 : ℝ) ^ e * (2 : ℝ) ^ s * ((2 : ℝ) ^ e)⁻¹ = (2 : ℝ) ^ s := by
      rw [mul_comm _ ((2 : ℝ) ^ s), mul_assoc]
      simp
    rw [← mul_assoc, hinv]
    exact (groupDigits_spec (HP := HP) v M walk d σ x Z read (fun i b env hb =>
      hread i b (by have := dyadicSlack_pos (groups M) j; omega) env) hZ).2
  have hs : R * (∑ j ∈ range (groups M), streamVal (fun t => (f j t).val)) =
      ∑ j ∈ range (groups M), increment j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => hf j
  have hn : |∑ j ∈ range (groups M), streamVal (fun t => (f j t).val)| ≤ 1 := by
    refine (mul_le_mul_iff_right₀ hR).mp ?_
    rw [mul_one]
    have hscaled := congrArg abs hs
    rw [abs_mul, abs_of_pos hR] at hscaled
    rw [hscaled]
    calc
      _ ≤ ∑ j ∈ range (groups M), (2 * (L : ℝ) * (M + 1)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        refine (abs_vectorPrefixIncrement_le (HP := HP) v M walk
          (dyadicSlack (groups M) j) σ x Z hZ).trans ?_
        push_cast
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast dyadicSlack_groups_le M j)
          (by positivity)
      _ ≤ R := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        dsimp only [R, vecPrefixScale]
        exact_mod_cast (Nat.size_le.mp (le_refl (groups M * (2 * L * (M + 1))).size)).le
  refine ⟨hn, ?_⟩
  change R * streamVal (fun t =>
    (sumDigits f (groups M) (groups M).size (groups M).size t).val) = atSlack 1
  rw [streamVal_sumDigits f (prefixCount_le M) (by simpa using hn),
    div_self (by positivity), one_mul, hs]
  exact sum_dyadic_slack_differences M atSlack
    (slackPrefix_eq_zero (v.frame.walk (copyBase P HP) 0) walk M univ _ _
      (groups_slack M).le σ x 0)

open Classical in
private theorem slackPrefix_vecTable_mul {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (v : VecTask P)
    (M walk d : ℕ) (σ : Environment P 3) (x : ZMod P) (U : ℝ)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ) :
    slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ (fun _ => 0)
      (fun i b => vecTable (fun env z => U * Z i b env z)) d σ x 0 =
      U * slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ (fun _ => 0)
        (fun i b => vecTable (Z i b)) d σ x 0 := by
  simp only [slackPrefix, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  have he :
      (fun env z w => vecTable (fun τ u => U * Z i (b + 1) τ u) env z w -
        vecTable (fun τ u => U * Z i b τ u) env z w) =
      U • (fun env z w => vecTable (Z i (b + 1)) env z w - vecTable (Z i b) env z w) := by
    funext env z w
    by_cases hw : w = 0 <;> simp [vecTable, hw, mul_sub]
  rw [he, conditionalWalk_smul]

/-- Restore the line and prefix scales and clamp the resulting vector entry to `[0, 1]`. -/
noncomputable def VecCallData.estimateDigits (a : VecCallData)
    (P m lines walk lineScale x : ℕ) (read : ℕ → VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  let inputDigit := shiftClipDigit (lineScale + vecPrefixScale lines a.clock)
    (a.prefixDigits P m lines walk x read)
  let expr : NumExpr Unit := .maximum (.const 0 1) (.leaf ())
  NumCtx.dig (fun _ => inputDigit) ⟨.main expr, t, 0⟩

open Classical in
/-- The digit stream equals the vector estimate for the original line unit. The reads
are the lines divided by `2 ^ lineScale`; each such normalized line has magnitude at most one. -/
theorem estimateDigits_value {P L : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (v : VecTask P) (M walk lineScale : ℕ) (σ : Environment P 3) (x : ZMod P)
    (Z : Fin L → ℕ → Environment P 3 → ZMod P → ℝ) (read : ℕ → VecCallData → ℕ → Dig)
    (hread : ∀ (i : Fin L) b, b < M → ∀ env,
      (streamVal fun t => (read i ⟨.ofTask v, b, ofEnv env⟩ t).val) = Z i b env x)
    (hZ : ∀ i m env, |Z i m env x| ≤ 1) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    (streamVal fun t => (a.estimateDigits P HP.m L walk lineScale x.val read t).val) =
      vecEstimate v.frame (copyBase P HP) walk M univ
        (fun i b env z => (2 : ℝ) ^ lineScale * Z i b env z) σ x := by
  intro a
  let y := a.prefixDigits P HP.m L walk x.val read
  let s := lineScale + vecPrefixScale L M
  let U : ℝ := 2 ^ lineScale
  let V := slackPrefix (v.frame.walk (copyBase P HP) 0) walk M 2 univ
    (fun _ => 0) (fun i b => vecTable (Z i b)) 1 σ x 0
  have hy : (2 : ℝ) ^ s * streamVal (fun t => (y t).val) = U * V := by
    rw [pow_add, mul_assoc]
    exact congrArg (U * ·) (prefixDigits_spec (HP := HP) v M walk σ x Z read hread hZ).2
  have hclip := shiftClipDigit_value_mul s (R := 1) (input := y) zero_le_one
    (by simpa only [one_mul] using hy)
  rw [one_mul] at hclip
  let f (_ : Unit) := shiftClipDigit s y
  let expr : NumExpr Unit := .maximum (.const 0 1) (.leaf ())
  have hb : |streamVal (fun t => (shiftClipDigit s y t).val)| ≤ 1 := by
    rw [shiftClipDigit_value]
    exact abs_shiftClipVal_le_one _ _
  have hv : expr.Valid (fun i => streamVal fun t => (f i t).val) := ⟨⟨by decide, by decide⟩, hb⟩
  change (streamVal fun t => (NumCtx.dig f ⟨.main expr, t, 0⟩).val) = _
  rw [NumExpr.streamVal_dig _ hv, vecEstimate, slackPrefix_vecTable_mul]
  simp only [expr, NumExpr.eval, Nat.cast_zero, Nat.cast_one, zero_div]
  change max (0 : ℝ) (streamVal fun t => (shiftClipDigit s y t).val) =
    max 0 (min 1 (U * V))
  rw [hclip, ← max_assoc, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]

end Matrix.HierarchyParams.H4RankEnvironment
