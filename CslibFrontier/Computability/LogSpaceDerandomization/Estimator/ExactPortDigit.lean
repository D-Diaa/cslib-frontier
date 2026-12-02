/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactMoveSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
public import CslibFrontier.Computability.StreamArithmetic.NumProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Digits at stage-zero ports

A paired time-layer port has multiplicity at most two. An entry of weight one has value
one in bin zero. An entry of weight one half has value eight in bin one. After scaling
by the common dyadic unit, each nonzero value is represented by a single bit. The port
lookup keeps the machine input read-only.

* `Cslib.Complexity.PairedTimeLayerFamily.exactPortDigit_inSpace` certifies the lookup.
* `Cslib.Complexity.PairedTimeLayerFamily.budget_exactDescriptorDigit` certifies the value
  operand obtained from a binary descriptor number.
* `Cslib.Complexity.PairedTimeLayerFamily.exactPortDigit_value` identifies its stream
  with the value of an exact descriptor that reaches its endpoint.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

private theorem binFn_halfNat (HP : FourthRootHierarchyParams 16 1 16 32 8)
    (k n : ℕ) (hn : n ≤ 2) :
    binFn HP k (fun _ => 1) (((n : ℝ) / 2) / rate k) =
      if k = 0 ∧ n = 2 then 1 else if k = 1 ∧ n = 1 then 8 else 0 := by
  have hn' : (n : ℝ) ≤ 2 := by exact_mod_cast hn
  have hcap : (n : ℝ) / 2 ≤ entryCap HP := by linarith [one_le_entryCap HP]
  have h₀ : rate 0 = 1 := by norm_num [rate_eq_source_grid]
  have h₁ : rate 1 = 1 / 16 := by norm_num [rate_eq_source_grid]
  have hswitch {j : ℕ} (hj : 1 ≤ j) :
      binSwitch ((1 / 2 : ℝ) / rate j) = 1 :=
    binSwitch_one ((one_le_div (rate_pos j)).mpr
      ((rate_antitone hj).trans (by rw [h₁]; norm_num)))
  have hone (j : ℕ) : binSwitch (1 / rate j) = 1 :=
    binSwitch_one ((one_le_div (rate_pos j)).mpr ((rate_antitone (Nat.zero_le j)).trans_eq h₀))
  apply (mul_left_cancel₀ (rate_pos k).ne')
  rw [rate_mul_binFn HP (by positivity) hcap]
  have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp
  · rcases k with _ | _ | k
    · norm_num [binWeight, h₀, binSwitch_zero (le_refl (1 / 2 : ℝ))]
    · norm_num [binWeight, h₀, h₁, binSwitch_one (by norm_num : (1 : ℝ) ≤ 8),
        binSwitch_zero (le_refl (1 / 2 : ℝ))]
    · have h := hswitch (j := k + 1) (by omega)
      have h' := hswitch (j := k + 1 + 1) (by omega)
      simp only [one_div] at h h'
      simp [binWeight, one_div, h, h']
  · cases k with
    | zero => norm_num [binWeight, h₀, binSwitch_one (le_refl (1 : ℝ))]
    | succ k =>
      have h := hone k
      have h' := hone (k + 1)
      simp only [one_div] at h h'
      simp [binWeight, one_div, h, h']

/-- The digit of a stage-zero bin in units of `2 ^ c`, determined by bin and multiplicity. -/
def exactBinDigit (c k n t : ℕ) : Dig :=
  if k = 0 ∧ n = 2 then unitBitDigit c t
  else if k = 1 ∧ n = 1 then unitBitDigit (c - 3) t else zeroDig

/-- The digit lookup uses binary comparisons and subtraction in the given workspace. -/
theorem budget_exactBinDigit (c : ℕ) {α : Type} {enc : α ↪ List Bool} {S k n t : α → ℕ}
    (hk : ComputableInSpace k enc encNat S) (hn : ComputableInSpace n enc encNat S)
    (ht : ComputableInSpace t enc encNat S) :
    ComputableInSpace (fun x => exactBinDigit c (k x) (n x) (t x)) enc encDig S := by
  have hzero := budget_boolAnd (budget_natEq hk (budget_const 0))
    (budget_natEq hn (budget_const 2))
  have hone := budget_boolAnd (budget_natEq hk (budget_const 1))
    (budget_natEq hn (budget_const 1))
  refine (budget_ite hzero (budget_unitBitDigit (budget_const c) ht)
    (budget_ite hone (budget_unitBitDigit (budget_const (c - 3)) ht)
      (budget_const zeroDig))).of_enc_eq fun x => ?_
  simp [exactBinDigit]

/-- The digit stream, multiplied by its common unit, recovers the bin value. -/
theorem exactBinDigit_value (HP : FourthRootHierarchyParams 16 1 16 32 8)
    {c k n : ℕ} (hc : 3 ≤ c) (hn : n ≤ 2) :
    (2 : ℝ) ^ c * streamVal (fun t => (exactBinDigit c k n t).val) =
      binFn HP k (fun _ => 1) (((n : ℝ) / 2) / rate k) := by
  rw [binFn_halfNat HP k n hn]
  by_cases h₀ : k = 0 ∧ n = 2
  · simp_rw [exactBinDigit, ite_eq_left h₀, streamVal_unitBitDigit]
    exact mul_inv_cancel₀ (show (2 : ℝ) ^ c ≠ 0 by positivity)
  by_cases h₁ : k = 1 ∧ n = 1
  · simp_rw [exactBinDigit, ite_eq_right h₀, ite_eq_left h₁, streamVal_unitBitDigit]
    have hpow : (2 : ℝ) ^ c = 2 ^ 3 * 2 ^ (c - 3) := by
      rw [← pow_add, show 3 + (c - 3) = c by omega]
    rw [hpow, mul_assoc, mul_inv_cancel₀ (show (2 : ℝ) ^ (c - 3) ≠ 0 by positivity), mul_one]
    norm_num
  · simp [exactBinDigit, h₀, h₁, zeroDig, streamVal]

/-- The arguments of a stage-zero digit lookup apart from the read-only input. -/
structure ExactPortDigitQuery where
  /-- The source vertex. -/
  vertex : ℕ
  /-- The outgoing port. -/
  port : ℕ
  /-- The bin exponent. -/
  bin : ℕ
  /-- The requested digit place. -/
  place : ℕ

/-- Binary vertex, port, bin and digit place, in that order, with all but the last framed. -/
enc_structure encExactPortDigitQuery : ExactPortDigitQuery logspace where
  vertex : encNat, port : encNat, bin : encNat, place : encNat

end Matrix.HierarchyParams.H4RankEnvironment

namespace Cslib.Complexity.PairedTimeLayerFamily

open Matrix.HierarchyParams.H4RankEnvironment
open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace Cslib.Probability

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)

/-- The digit of a bin of an outgoing port of the first matrix. -/
def exactPortDigit (a : α) (c : ℕ) (q : ExactPortDigitQuery) : Dig :=
  exactBinDigit c q.bin (F.outCount a q.vertex q.port) q.place

/-- The port digit uses workspace linear in the registers and logarithmic in the input length. -/
theorem exactPortDigit_inSpace (c : ℕ) :
    ComputableInSpace (fun (q, a) => F.exactPortDigit a c q)
      (encPair encExactPortDigitQuery enc) encDig
      fun (q, a) => (encExactPortDigitQuery q).length + Nat.log2 (enc a).length := by
  have hfst := ComputableInLogSpace.fst encExactPortDigitQuery enc
  have hregs := hfst.inSpace_context (.of_le fun _ => Nat.le_add_right _ _)
  have hquery := ((encExactPortDigitQuery_vertex_logSpace.comp hfst).pair
    (encExactPortDigitQuery_port_logSpace.comp hfst)).pair
    (ComputableInLogSpace.snd encExactPortDigitQuery enc)
  have hcount := F.outCount_inSpace.comp_logSpace_context
    (S := fun a => Nat.log2 (enc a).length) hquery (.of_le_linear 3 2 fun x => by
      have hv := encExactPortDigitQuery_vertex_length_le x.1
      have hp := encExactPortDigitQuery_port_length_le x.1
      simp only [length_encPair, Function.comp_apply]
      omega) (fun _ => le_rfl)
  exact budget_exactBinDigit c (encExactPortDigitQuery_bin_budget hregs) hcount
    (encExactPortDigitQuery_place_budget hregs)

/-- A binary descriptor number supplies an exact-line value digit within a budget that covers
the stored registers and logarithmic space in the read-only input length. The caller checks
the descriptor kind and endpoint comparison. -/
theorem budget_exactDescriptorDigit (m N c : ℕ) {ρ : Type} {encR : ρ ↪ List Bool}
    {S cursor slack rowExponent number place : ρ × α → ℕ}
    (hcover : CoversContext encR enc S)
    (hcursor : ComputableInSpace cursor (encPair encR enc) encNat S)
    (hslack : ComputableInSpace slack (encPair encR enc) encNat S)
    (hexponent : ComputableInSpace rowExponent (encPair encR enc) encNat S)
    (hnumber : ComputableInSpace number (encPair encR enc) encNat S)
    (hplace : ComputableInSpace place (encPair encR enc) encNat S) :
    ComputableInSpace (fun x =>
      let D := Desc.ofNat m N (slack x) (number x)
      F.exactPortDigit x.2 c ⟨cursor x, D.left % N, D.exponent (rowExponent x) (slack x),
        place x⟩) (encPair encR enc) encDig S := by
  have hD := budget_descOfNat m (budget_const N) hslack hnumber
  have hport := budget_natMod (encDesc_left_budget hD) (budget_const N)
  have hbin := budget_descExponent hD hexponent hslack
  exact budget_let (S := fun a => Nat.log2 (enc a).length)
    (encExactPortDigitQuery_mk_budget hcursor hport hbin hplace)
    (F.exactPortDigit_inSpace c) hcover
    (BigOLe.trans (.of_le fun _ => Nat.le_add_left _ _) hcover)

open Classical in
/-- A contributing exact descriptor reads the value of the stage-zero bin at its source port. -/
theorem exactPortDigit_value {HP : Matrix.FourthRootHierarchyParams 16 1 16 32 8}
    {a : α} {P N M d c : ℕ} [Fact P.Prime] [NeZero N]
    {E : ℕ → Estimates P HP} (Q : PortSystem (F.hierarchyBase HP a) E N)
    (hP : (F.hierarchyBase HP a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (D : Desc HP.m) (p : EstimatorParams) (τ : RowTask P HP) (σ : Environment P 3)
    {x y : ZMod P} (hc : 3 ≤ c) (hk : D.kind = .exact)
    (hpos : D.pos Q p τ M d σ x = some y) :
    (2 : ℝ) ^ c * streamVal (fun t =>
      (F.exactPortDigit a c ⟨x.val, (D.ports N).1.val, D.exponent τ.frame.a d, t⟩).val) =
      Q.termVal τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ)
        x (D.ports N) := by
  unfold Desc.pos at hpos
  split at hpos
  · obtain ⟨hpt, -⟩ := Option.filter_eq_some_iff.mp hpos
    simp only [Desc.line, hk, DescKind.line, PortSystem.termPt, PortSystem.linePt] at hpt
    split at hpt
    · cases hpt
    · obtain ⟨hport, -⟩ := Option.filter_eq_some_iff.mp hpt
      unfold PortSystem.single at hport
      split at hport
      · have he := F.stage_basePort (HP := HP) hP ((hbase x (D.ports N).1).symm.trans hport)
        simp only [Desc.line, hk, DescKind.line, PortSystem.termVal, PortSystem.lineVal,
          hport, Option.elim_some, he, exactPortDigit]
        exact exactBinDigit_value HP hc (F.outCount_le_two ..)
      · cases hport
  · cases hpos

end Cslib.Complexity.PairedTimeLayerFamily
