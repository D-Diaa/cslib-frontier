/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorPrefix
public import CslibFrontier.Computability.StreamArithmetic.NumProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Digit requests of a vector walk term

The dyadic walk coefficient delays the digit stream by eight places per
step. A term before that place or outside the admitted walk range returns
zero without reading an earlier digit. Otherwise the earlier context and
shifted place fit the register budget.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace
open Finset
open scoped BigOperators

/-- An earlier context and the requested place of its line digit. -/
structure VecLineDigitCall where
  /-- Storage for the earlier vector task, budget and environment. -/
  context : VecCallData
  /-- Place in the earlier line's digit stream. -/
  place : ℕ

noncomputable section

/-- Frame the earlier call before the binary digit place. -/
enc_structure encVecLineDigitCall : VecLineDigitCall where
  context : encVecCallData, place : encNat

end

/-- The earlier digit needed at a given place. The outer line index and cursor are inherited. -/
noncomputable def VecWalkTerm.digitRequest (q : VecWalkTerm) (a : VecCallData)
    (P m walk d x t : ℕ) : Option VecLineDigitCall :=
  let delay := 8 * q.steps walk a.clock d
  if t < delay then none
  else (q.visit a P m walk d x).map fun b => ⟨b, t - delay⟩

/-- Construct the earlier digit request in the same register budget as the walk term. -/
theorem VecWalkTerm.budget_digitRequest {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → VecWalkTerm} {a : α → VecCallData} {π d x t : α → ℕ} (m walk : ℕ)
    (hq : ComputableInSpace q enc encVecWalkTerm S) (ha : ComputableInSpace a enc encVecCallData S)
    (hP : ComputableInSpace π enc encNat S) (hd : ComputableInSpace d enc encNat S)
    (hx : ComputableInSpace x enc encNat S) (ht : ComputableInSpace t enc encNat S)
    (hslack : d ≼ S) :
    ComputableInSpace (fun y => (q y).digitRequest (a y) (π y) m walk (d y) (x y) (t y))
      enc (encOption encVecLineDigitCall) S := by
  let hn := VecWalkTerm.budget_steps walk hq (encVecCallData_clock_budget ha) hd
  let hdelay := budget_natMul (budget_const 8) hn
  let hvisit := VecWalkTerm.budget_visit m walk hq ha hP hd hx hslack
  let hcontext := budget_optionGetD (⟨⟨0, 0, [], 0, .reward⟩, 0, default⟩ : VecCallData) hvisit
  let hplace := budget_natSub ht hdelay
  refine (budget_ite (budget_natLt ht hdelay) (budget_const none)
    (budget_ite (budget_optionIsSome hvisit)
      (budget_optionSome (encVecLineDigitCall_mk_budget hcontext hplace))
      (budget_const none))).of_enc_eq ?_
  intro y
  cases h : (q y).visit (a y) (π y) m walk (d y) (x y) <;> simp [digitRequest, h]

/-- Every digit request inherits the group's budget separation. -/
theorem VecWalkTerm.digitRequest_clock_add_slack_le (q : VecWalkTerm) (a : VecCallData)
    (P m walk d x t : ℕ) {b : VecLineDigitCall}
    (h : q.digitRequest a P m walk d x t = some b) : b.context.clock + d ≤ a.clock := by
  unfold digitRequest at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨c, hc, hb⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := hb
    exact q.visit_clock_add_slack_le a c P m walk d x hc

/-- The vector walk digit is the earlier digit with its walk sign, or zero without a request. -/
noncomputable def VecWalkTerm.digit (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (read : VecCallData → ℕ → Dig) (t : ℕ) : Dig :=
  (q.digitRequest a P m walk d x t).elim zeroDig fun b =>
    if q.positive then read b.context b.place else negDig (read b.context b.place)

private theorem streamVal_delay (s : ℕ) (x : ℕ → Dig) :
    (streamVal fun t => (if t < s then zeroDig else x (t - s)).val) =
      ((2 : ℝ) ^ s)⁻¹ * streamVal (fun t => (x t).val) := by
  let y (t : ℕ) := if t < s then zeroDig else x (t - s)
  have hzero : (∑ j ∈ range s, ((y j).val : ℝ) / (2 : ℝ) ^ j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    simp [y, mem_range.mp hj, zeroDig]
  unfold streamVal
  change (∑' t, ((y t).val : ℝ) / (2 : ℝ) ^ t) = _
  rw [← (isSignedStream_val y).summable.sum_add_tsum_nat_add s, hzero, zero_add, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have h : ¬ j + s < s := by omega
  simp only [y, h, ↓reduceIte, Nat.add_sub_cancel]
  rw [pow_add, ← div_div, div_eq_mul_inv _ ((2 : ℝ) ^ s), mul_comm]

/-- The output digits represent the signed, walk-weighted value of the earlier line. -/
theorem VecWalkTerm.digit_value (q : VecWalkTerm) (a : VecCallData) (P m walk d x : ℕ)
    (read : VecCallData → ℕ → Dig) :
    (streamVal fun t => (q.digit a P m walk d x read t).val) =
      q.value a P m walk d x (fun b => streamVal fun t => (read b t).val) := by
  cases h : q.visit a P m walk d x with
  | none => simp [digit, digitRequest, value, h, streamVal, zeroDig]
  | some b =>
    let s := 8 * q.steps walk a.clock d
    let y t := if q.positive then read b t else negDig (read b t)
    have hform : (fun t => (q.digit a P m walk d x read t).val) =
        fun t => (if t < s then zeroDig else y (t - s)).val := by
      funext t
      by_cases ht : t < 8 * q.steps walk a.clock d <;>
        simp [digit, digitRequest, h, ht, s, y]
    rw [hform, streamVal_delay s y]
    cases hp : q.positive <;>
      simp [value, h, s, y, hp, streamVal_negDig]

end Matrix.HierarchyParams.H4RankEnvironment
