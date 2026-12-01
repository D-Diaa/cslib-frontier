/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyParentRead
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CopyPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductPortDigit
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ProductVisit
public import CslibFrontier.Computability.StreamArithmetic.SumProc

/-!
# Digits of the correction sum in a reward line

A correction port whose midpoint is retained contributes its value times the
preceding reward at that midpoint, with the midpoint scale. Every other port
contributes zero. The sum retains a dyadic output unit that covers the number
of ports and the unit of an individual row port.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.SignedDigitStream Cslib.StreamArithmetic
open Finset Matrix.FourthRootHierarchyParams Turing.MultiTapeTM
open scoped BigOperators

/-- Sum products over the correction ports. The accepted position is the midpoint
of a present port that passes the terminal mask. The output unit is the input row
unit multiplied by `2 ^ r`. -/
noncomputable def midpointRewardSumDigits (P l N r : ℕ) (position : ℕ → Option ℕ)
    (row reward : ℕ → ℕ → Dig) (t : ℕ) : Dig :=
  sumDigits (fun i j => (position i).elim zeroDig fun z =>
    midpointProductDigits P l (row i) (reward z) j) N 0 r t

open Classical in
private theorem sum_filter_ports {P N : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (Q : PortSystem B E N)
    (τ : RowTask P HP) {M : ℕ} (hcover : Q.CoversRowsAt M) (σ : Environment P 3)
    (x : ZMod P) (s : Finset (ZMod P)) (reward : ZMod P → ℝ) :
    ∑ i : Fin N, ((Q.pos τ M σ x i).filter (fun z => decide (z ∈ s))).elim 0
      (fun z => Q.val τ M σ x i * reward z) =
    ∑ z ∈ s, (E M).row τ σ x z * reward z := by
  have hrow := Q.sparse_row τ hcover σ x
  have h (z : ZMod P) : (E M).row τ σ x z * reward z =
      ∑ i : Fin N, if Q.pos τ M σ x i = some z then Q.val τ M σ x i * reward z else 0 := by
    rw [hrow z, sum_mul]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  simp only [h, sum_comm (s := s)]
  refine sum_congr rfl fun i _ => ?_
  cases Q.pos τ M σ x i with
  | none => simp
  | some z => by_cases hz : z ∈ s <;> simp [Option.filter, sum_ite_eq, hz]

open Classical in
/-- The digits represent the correction sum called by the midpoint branch of a reward.
The positions agree with the accepted correction ports and the earlier row and vector
digits are read at the corresponding parent and midpoint cursors. -/
theorem midpointRewardSumDigits_spec {P N : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {B : HierarchyBase HP}
    {E : ℕ → Estimates P HP} (Q : PortSystem B E N) (v : VecTask P) (M c r : ℕ)
    (σ : Environment P 3) (x : ZMod P) (i : Fin (HP.m + 1))
    (hcover : Q.CoversRowsAt M) (hE : (E M).Shaped) (hN : N ≤ 2 ^ r)
    (hcap : tableCap HP ≤ (2 : ℝ) ^ c)
    (position : ℕ → Option ℕ) (row reward : ℕ → ℕ → Dig) :
    let τ := v.corr i
    let l := v.stage - 1
    let s : Finset (ZMod P) := {z | τ.frame.Y (copyBase P HP) l σ z}
    (∀ p : Fin N, position p.val =
      ((Q.pos τ M σ x p).filter (fun z => decide (z ∈ s))).map ZMod.val) →
    (∀ p : Fin N, (2 : ℝ) ^ c * streamVal (fun t => (row p.val t).val) = Q.val τ M σ x p) →
    (∀ z : ZMod P, (streamVal fun t => (reward z.val t).val) = (E M).vec v.next σ z) →
    let value := streamVal fun t => (midpointRewardSumDigits P l N r position row reward t).val
    value ∈ Set.Icc (0 : ℝ) 1 ∧
      (2 : ℝ) ^ (c + r) * value =
        midScale P l * ∑ z ∈ s, (E M).row τ σ x z * (E M).vec v.next σ z := by
  intro τ l s hp hrow hre
  let U : ℝ := 2 ^ c
  have hU : 0 < U := by dsimp [U]; positivity
  let pos p := (Q.pos τ M σ x p).filter (fun z => decide (z ∈ s))
  let a p := streamVal fun t => (row (p : Fin N).val t).val
  let W z := (E M).vec v.next σ z
  let digits j t := (position j).elim zeroDig fun z =>
    midpointProductDigits P l (row j) (reward z) t
  let value p := (pos p).elim 0 fun z => midScale P l * (a p * W z)
  have ha (p : Fin N) : a p ∈ Set.Icc (0 : ℝ) 1 := by
    obtain ⟨hn, hu⟩ := Q.val_mem hE τ σ x p
    have hv : U * a p = Q.val τ M σ x p := hrow p
    constructor
    · exact nonneg_of_mul_nonneg_right (by rwa [hv]) hU
    · apply (mul_le_mul_iff_left₀ hU).mp
      rw [mul_comm (a p) U, hv, one_mul]
      exact hu.trans hcap
  have hmem (p : Fin N) : value p ∈ Set.Icc (0 : ℝ) 1 := by
    cases hz : pos p with
    | none => exact ⟨by simp [value, hz], by simp [value, hz]⟩
    | some z =>
      simp only [value, hz, Option.elim_some]
      have hw := hE.vec v.next σ z
      have hmid := midScale_mem (P := P) l
      refine ⟨mul_nonneg hmid.1 (mul_nonneg (ha p).1 hw.1), ?_⟩
      exact (mul_le_of_le_one_left (mul_nonneg (ha p).1 hw.1) hmid.2).trans
        ((mul_le_of_le_one_right (ha p).1 hw.2).trans (ha p).2)
  have hdigit (p : Fin N) : (streamVal fun t => (digits p.val t).val) = value p := by
    have hpos : position p.val = (pos p).map ZMod.val := hp p
    have hab : |a p| ≤ 1 := by rw [abs_of_nonneg (ha p).1]; exact (ha p).2
    cases hz : pos p with
    | none => simp [digits, hpos, hz, value, streamVal, zeroDig]
    | some z =>
      have hw := hE.vec v.next σ z
      have hb : |W z| ≤ 1 := by rw [abs_of_nonneg hw.1]; exact hw.2
      simpa only [digits, hpos, hz, Option.map_some, Option.elim_some, value] using
        (midpointProductDigits_value P l (row p.val) (reward z.val) rfl (hre z) hab hb)
  have hsum :
      ∑ j ∈ range N, streamVal (fun t => (digits j t).val) = ∑ p : Fin N, value p := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => streamVal fun t => (digits j t).val)]
    exact sum_congr rfl fun p _ => hdigit p
  have hsumMem :
      (2 : ℝ) ^ 0 / 2 ^ r * (∑ j ∈ range N, streamVal (fun t => (digits j t).val)) ∈
        Set.Icc 0 1 := by
    rw [hsum, pow_zero, one_div]
    refine ⟨mul_nonneg (by positivity) (sum_nonneg fun p _ => (hmem p).1), ?_⟩
    calc
      ((2 : ℝ) ^ r)⁻¹ * ∑ p : Fin N, value p ≤
          ((2 : ℝ) ^ r)⁻¹ * ∑ _p : Fin N, (1 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => (hmem p).2) (by positivity)
      _ ≤ 1 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [← div_eq_inv_mul, div_le_one (by positivity)]
        exact_mod_cast hN
  have hs := streamVal_sumDigits digits hN (by rw [abs_of_nonneg hsumMem.1]; exact hsumMem.2)
  change (streamVal fun t => (sumDigits digits N 0 r t).val) ∈ Set.Icc 0 1 ∧
    (2 : ℝ) ^ (c + r) * (streamVal fun t => (sumDigits digits N 0 r t).val) = _
  rw [hs]
  refine ⟨hsumMem, ?_⟩
  rw [hsum, pow_zero, one_div, pow_add, ← mul_assoc, mul_assoc U,
    mul_inv_cancel₀ (by positivity), mul_one, mul_sum]
  calc
    ∑ p : Fin N, U * value p =
        midScale P l * ∑ p : Fin N, (pos p).elim 0 (fun z => Q.val τ M σ x p * W z) := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      cases hz : pos p with
      | none => simp [value, hz]
      | some z =>
        simp only [value, hz, Option.elim_some]
        have hv : U * a p = Q.val τ M σ x p := hrow p
        rw [← hv]
        ring
    _ = _ := congrArg (midScale P l * ·) (sum_filter_ports Q τ hcover σ x s W)

noncomputable section

local instance midpointRewardDigitFintype : Fintype Dig := Fintype.ofFinite Dig

/-- A midpoint operand reads the preceding reward at an admitted correction port, then uses
the incoming port token to return to the parent. Failed moves and rejected masks require
no vector digit. The same visit with a Boolean reply tests whether the port contributes. -/
theorem VecCallData.run_midpointRewardOperand {m K : ℕ} {S : Type} (a : VecCallData)
    (P rounds : ℕ) (i : Fin (m + 1)) (port t : ℕ) (cursor : S → ℕ)
    (position : RowCallData m → ℕ → Option ℕ) (readVec : VecCallData → ℕ → ℕ → Dig)
    (forward : RowCallData m → S → Option (Fin K × S)) (back : RowCallData m → Fin K → S → S)
    (read : VecCallData → ℕ → S → Dig × S) (s : S) :
    let child := a.correctionCall P rounds i port
    ((forward child s).map (fun (_, z) => cursor z) = position child (cursor s)) →
    (∀ {token z}, forward child s = some (token, z) → child.acceptsMidpoint P (cursor z) →
      read a.midpointRewardCall t z = (readVec a.midpointRewardCall (cursor z) t, z)) →
    (∀ {token z}, forward child s = some (token, z) → back child token z = s) →
    ((ProductVisit.proc K zeroDig).script ()).run
      (ProductVisit.oracle (fun _ => true) (forward child)
        (fun z => child.acceptsMidpoint P (cursor z)) (read a.midpointRewardCall t)
        (back child)) s =
      (((position child (cursor s)).filter (child.acceptsMidpoint P)).elim zeroDig
        (fun z => readVec a.midpointRewardCall z t), s) := by
  intro child hf hr hb
  exact ProductVisit.run_portRead zeroDig _ cursor (forward child) (child.acceptsMidpoint P)
    (fun z => readVec a.midpointRewardCall z t) (read a.midpointRewardCall t)
    (back child) s hf hr hb

end

/-- Read the midpoint reward line at its parent cursor. The correction's terminal mask
filters the port positions, and the copy weight uses detectors at the parent. -/
noncomputable def VecCallData.midpointRewardAtDigit {m : ℕ} (a : VecCallData) (P rounds N r : ℕ)
    (i : Fin (m + 1)) (position : RowCallData m → ℕ → Option ℕ)
    (readRow : RowCallData m → ℕ → ℕ → Dig)
    (readVec : VecCallData → ℕ → ℕ → Dig)
    (x t : ℕ) : Dig :=
  let child j := a.correctionCall P rounds i j
  let l := a.task.stage - 1
  let accepted j := (position (child j) x).filter ((child j).acceptsMidpoint P)
  let value := midpointRewardSumDigits P l N r accepted (fun j => readRow (child j) x)
    (readVec a.midpointRewardCall)
  copyWeightedDigits (decide (i = 0)) rounds value
    (fun j => readVec ((child 0).sourceDetectorCall j) x) t

/-- A source that passes the copy symbol test reads the midpoint line at its parent. -/
noncomputable def VecCallData.midpointRewardDigit {m : ℕ} (a : VecCallData) (P rounds N r : ℕ)
    (i : Fin (m + 1)) (position : RowCallData m → ℕ → Option ℕ)
    (readRow : RowCallData m → ℕ → ℕ → Dig) (readVec : VecCallData → ℕ → ℕ → Dig)
    (x t : ℕ) : Dig :=
  CopyParentRead.digit i
    (fun z => a.midpointRewardAtDigit P rounds N r i position readRow readVec z t) x

/-- Run the midpoint line using the restoring copy move around the parent digit procedure. -/
theorem VecCallData.run_midpointRewardDigit {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8}
    (a : VecCallData) (rounds N r : ℕ) (i : Fin (HP.m + 1))
    (position : RowCallData HP.m → ℕ → Option ℕ) (readRow : RowCallData HP.m → ℕ → ℕ → Dig)
    (readVec : VecCallData → ℕ → ℕ → Dig)
    (x : ZMod P) (t : ℕ) (readDigit : ℕ → Dig × ℕ)
    (hr : HierarchyBase.symbol HP x = i →
      let z := (HierarchyBase.parent HP x).val
      readDigit z = (a.midpointRewardAtDigit P rounds N r i position readRow readVec z t, z)) :
    ((CopyParentRead.proc zeroDig).script ()).run
      (CopyParentRead.oracle (copyEnter HP.m i) readDigit (fun z => (copyComplete HP.m P i z).2))
      x.val = (a.midpointRewardDigit P rounds N r i position readRow readVec x.val t, x.val) :=
  CopyParentRead.run_digit i x _ readDigit hr

open Classical in
/-- The arithmetic at the parent represents the midpoint line on a matching source.
The output unit is the row unit times the power of two covering the port count. -/
theorem VecCallData.midpointRewardDigit_value {P N : ℕ} [Fact P.Prime]
    {B : HierarchyBase concreteParams} {E : ℕ → Estimates P concreteParams}
    (Q : PortSystem B E N) (v : VecTask P) (M c r : ℕ) (σ : Environment P 3) (x : ZMod P)
    (i : Fin (concreteParams.m + 1)) (hkind : v.kind = .reward)
    (hi : HierarchyBase.symbol concreteParams x = i)
    (hcover : Q.CoversRowsAt M) (hE : (E M).Shaped) (hN : N ≤ 2 ^ r)
    (hcap : tableCap concreteParams ≤ (2 : ℝ) ^ c)
    (position : RowCallData concreteParams.m → ℕ → Option ℕ)
    (readRow : RowCallData concreteParams.m → ℕ → ℕ → Dig)
    (readVec : VecCallData → ℕ → ℕ → Dig) :
    let a : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    let u := HierarchyBase.parent concreteParams x
    let τ := v.corr i
    (∀ p : Fin N, position (a.correctionCall P concreteParams.k i p.val) u.val =
      (Q.pos τ M σ u p).map ZMod.val) →
    (∀ p : Fin N, (2 : ℝ) ^ c * streamVal (fun t =>
      (readRow (a.correctionCall P concreteParams.k i p.val) u.val t).val) = Q.val τ M σ u p) →
    (∀ (w : VecTask P) (z : ZMod P),
      (streamVal fun t => (readVec ⟨.ofTask w, M, ofEnv σ⟩ z.val t).val) =
        (E M).vec w σ z) →
    (2 : ℝ) ^ (c + r) * streamVal (fun t =>
      (a.midpointRewardDigit P concreteParams.k N r i position readRow readVec x.val t).val) =
      v.line (E M).row (E M).vec (v.weights (E M).vec) (true, i) σ x := by
  intro a u τ hp hrow hv
  let child j := a.correctionCall P concreteParams.k i j
  let l := v.stage - 1
  let s : Finset (ZMod P) := {z | τ.frame.Y (copyBase P concreteParams) l σ z}
  let accepted j := (position (child j) u.val).filter ((child j).acceptsMidpoint P)
  have ha (p : Fin N) : accepted p.val =
      ((Q.pos τ M σ u p).filter (fun z => decide (z ∈ s))).map ZMod.val := by
    have hc : child p.val = ⟨.ofTask τ, M, ofEnv σ, p.val⟩ :=
      VecCallData.correctionCall_ofTask v M p.val i σ
    have hpos : position (child p.val) u.val = (Q.pos τ M σ u p).map ZMod.val := hp p
    unfold accepted
    rw [hpos, hc]
    cases Q.pos τ M σ u p with
    | none => rfl
    | some z =>
      let q : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, p.val⟩
      change (some z.val).filter (q.acceptsMidpoint P) = _
      have hfit : q.acceptsMidpoint P z.val = true ↔ z ∈ s := by
        have hτ : τ.stage = l := rfl
        simpa only [hτ, s, mem_filter, mem_univ, true_and] using
          RowCallData.acceptsMidpoint_ofTask τ σ z M p.val
      have hf : q.acceptsMidpoint P z.val = decide (z ∈ s) := by
        by_cases h : z ∈ s
        · rw [decide_eq_true h]
          exact hfit.mpr h
        · rw [decide_eq_false h]
          exact Bool.eq_false_iff.mpr (fun hz => h (hfit.mp hz))
      simp [Option.filter, hf]
  let R j := readRow (child j) u.val
  let V := readVec a.midpointRewardCall
  have hv' (z : ZMod P) : (streamVal fun t => (V z.val t).val) = (E M).vec v.next σ z := by
    unfold V
    rw [VecCallData.midpointRewardCall_ofTask]
    exact hv v.next z
  obtain ⟨hvalue, hsum⟩ :=
    midpointRewardSumDigits_spec Q v M c r σ u i hcover hE hN hcap accepted R V ha hrow hv'
  let W j := (E M).vec (sourceDetector (v.corrFrame i) l j)
  let D j := readVec ((child 0).sourceDetectorCall j) u.val
  have hd (j : ℕ) : (streamVal fun t => (D j t).val) = W j σ u ∧ |W j σ u| ≤ 1 := by
    have h : (streamVal fun t => (D j t).val) = W j σ u := by
      unfold D child
      rw [VecCallData.correctionCall_ofTask, RowCallData.sourceDetectorCall_ofTask]
      exact hv _ u
    obtain ⟨hn, hu⟩ := hE.vec (sourceDetector (v.corrFrame i) l j) σ u
    exact ⟨h, by simpa only [W, abs_of_nonneg hn] using hu⟩
  have hnorm :
      |streamVal (fun t => (midpointRewardSumDigits P l N r accepted R V t).val)| ≤ 1 := by
    rw [abs_of_nonneg hvalue.1]
    exact hvalue.2
  have h := copyWeightedDigits_value i σ u W _ D hsum hnorm (fun _ j _ => hd j)
  rw [VecTask.line, hkind, ite_eq_left hi]
  have hstage : a.task.stage - 1 = l := rfl
  have he := (copyEnter_eq_true_iff i x u).mpr ⟨hi, rfl⟩
  simp only [VecCallData.midpointRewardDigit, CopyParentRead.digit, he, ↓reduceIte,
    VecCallData.midpointRewardAtDigit, hstage, VecTask.weights]
  exact h

end Matrix.HierarchyParams.H4RankEnvironment
