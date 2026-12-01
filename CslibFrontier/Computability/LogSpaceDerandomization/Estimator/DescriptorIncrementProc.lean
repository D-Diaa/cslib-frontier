/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
public import CslibFrontier.Computability.StreamArithmetic.NumProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Summing descriptors for a group of an estimator row

To obtain an increment at a position, the digit procedure asks for each descriptor's
contribution at that position. The descriptor oracle supplies zero when the term does not end
there. All streams are in the current group's clamp unit, so there is no net scaling in the sum.

## Main results

* `run_descriptorIncrementProc`: computing the sum preserves the shared state.
* `descriptorIncrementDigit_value`: the output stream represents the group's increment.
* `descriptorIncrementProc_saves`: the frame length and digit lookahead are linear in the slack.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib.RowCompression NormalizedMoments Cslib.SignedDigitStream Cslib.StreamArithmetic
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

/-- The reconstructed parameters for an increment at a fixed row position and signal. -/
structure DescriptorIncrementQuery where
  /-- The slack of the group. -/
  slack : ℕ
  /-- The place of the digit. -/
  place : ℕ

/-- Frame unary group slack followed by the binary digit place. -/
enc_structure encDescriptorIncrementQuery : DescriptorIncrementQuery where
  slack : encUnary, place : encNat

/-- An empty request, or the binary descriptor number and binary digit place. -/
abbrev encDescriptorDigitRequest : Option (ℕ × ℕ) ↪ List Bool := encOption (encPair encNat encNat)

/-- A width for the sum residue that covers the logarithm of the descriptor count. -/
def descriptorSumWidth (m l N d : ℕ) : ℕ := (80 * l + 2 * N + kindCount m + 2) * (d + 1)

private theorem descCount_le_width (m l N d : ℕ) : descCount m l N d ≤
    2 ^ descriptorSumWidth m l N d := by
  simpa only [descriptorSumWidth, Nat.mul_succ] using descCount_le m l N d

private def sumParams (m l N : ℕ) (q : DescriptorIncrementQuery) : SumDigPar :=
  (q.place, descriptorSumWidth m l N q.slack, descriptorSumWidth m l N q.slack,
    descCount m l N q.slack)

private theorem sumParams_space (m l N : ℕ) :
    ComputableInSpace (sumParams m l N) encDescriptorIncrementQuery encSumDigPar
      fun q => (encDescriptorIncrementQuery q).length := by
  let base := budget_id (enc := encDescriptorIncrementQuery) (BigOLe.refl _)
  have hu := encDescriptorIncrementQuery_slack_budget base
  have hd := budget_unaryToNat hu
  have hdb : (fun q : DescriptorIncrementQuery => q.slack) ≼
      fun q => (encDescriptorIncrementQuery q).length := by
    simpa only [encUnary_apply, List.length_replicate] using hu.length_le
  let c := 80 * l + 2 * N + kindCount m + 2
  have hr := budget_natMul (budget_const c) (budget_natSucc hd)
  have hrb : (fun q : DescriptorIncrementQuery => descriptorSumWidth m l N q.slack) ≼
      fun q => (encDescriptorIncrementQuery q).length :=
    .const_mul c (.add hdb (.const 1 _))
  have hru : ComputableInSpace (fun q => descriptorSumWidth m l N q.slack)
      encDescriptorIncrementQuery encUnary fun q => (encDescriptorIncrementQuery q).length :=
    budget_comp (g := fun n : ℕ => n) (of_inO ComputableInO.natToUnary) hr hrb
  exact budget_prod (encDescriptorIncrementQuery_place_budget base) (budget_prod hr
    (budget_prod hru (budget_descCount m l N hd hdb)))

private theorem some_space :
    ComputableInSpace (some : ℕ × ℕ → Option (ℕ × ℕ)) (encPair encNat encNat)
      encDescriptorDigitRequest fun q => (encPair encNat encNat q).length :=
  budget_optionSome (budget_id (.refl _))

/-- Sum the contribution digits of the descriptors below the group's count. -/
noncomputable def descriptorIncrementProc (m l N : ℕ) :
    Proc encDescriptorIncrementQuery encDescriptorDigitRequest encDig encDig :=
  (sumProc encDig some_space).comap (sumParams m l N) (sumParams_space m l N)

/-- The digit of the sum of the contributions, in the same unit as its operands. -/
def descriptorIncrementDigit (m l N d : ℕ) (term : ℕ → ℕ → Dig) (t : ℕ) : Dig :=
  let r := descriptorSumWidth m l N d
  sumDigits term (descCount m l N d) r r t

/-- The sum procedure computes the increment digit when the aggregate is in the unit range.
Only descriptor numbers below the count need answers. -/
theorem run_descriptorIncrementProc (m l N : ℕ) (q : DescriptorIncrementQuery)
    (term : ℕ → ℕ → Dig) {S : Type} (oracle : Option (ℕ × ℕ) → S → Dig × S) (s : S)
    (hterm : ∀ i < descCount m l N q.slack, ∀ t, oracle (some (i, t)) s = (term i t, s))
    (hn : (oracle none s).2 = s)
    (hnorm : |∑ i ∈ range (descCount m l N q.slack), streamVal (fun t => (term i t).val)| ≤ 1) :
    ((descriptorIncrementProc m l N).script q).run oracle s =
      (descriptorIncrementDigit m l N q.slack term q.place, s) := by
  rw [descriptorIncrementProc, Proc.script_comap]
  refine run_sumProc encDig some_space (sumParams m l N q) hterm hn (descCount_le_width ..) ?_
  simpa [sumParams, div_self (by positivity : (2 : ℝ) ^ descriptorSumWidth m l N q.slack ≠ 0)]
    using hnorm

private theorem descriptorIncrementDigit_sum (m l N d : ℕ) (term : ℕ → ℕ → Dig)
    (hnorm : |∑ i ∈ range (descCount m l N d), streamVal (fun t => (term i t).val)| ≤ 1) :
    (streamVal fun t => (descriptorIncrementDigit m l N d term t).val) =
      ∑ i ∈ range (descCount m l N d), streamVal (fun t => (term i t).val) := by
  have h : (2 : ℝ) ^ descriptorSumWidth m l N d ≠ 0 := by positivity
  simpa only [descriptorIncrementDigit, div_self h, one_mul] using
    streamVal_sumDigits term (descCount_le_width m l N d) (v := descriptorSumWidth m l N d)
      (by simpa only [div_self h, one_mul] using hnorm)

open Classical in
/-- If each descriptor stream represents its contribution at `y`, the sum stream represents the
increment in the group's clamp unit. The normalization follows from the actual increment bound. -/
theorem descriptorIncrementDigit_value {HP : FourthRootHierarchyParams 16 1 16 32 8}
    {P N : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase HP} {E : ℕ → Estimates P HP}
    (ports : PortSystem B E N) (p : EstimatorParams) (τ : RowTask P HP) {M j b : ℕ}
    (σ : Environment P 3) (x y : ZMod P) (ν : Fin 2) (term : ℕ → ℕ → Dig)
    (hcover : ∀ {m}, m < M → ports.CoversRowsAt m) (hj : j < groups M)
    (hb : 32 * (scaleCount HP + 1) * lineCap HP ≤ 2 ^ b) (hζ0 : 0 ≤ p.ζ) (hζ : p.ζ ≤ 1)
    (hE : ∀ m, (E m).Shaped) :
    let d := dyadicSlack (groups M) j
    let count := descCount HP.m p.walk N d
    let U := clampRange b M j
    (∀ i < count, U * streamVal (fun t => (term i t).val) =
      if descPos ports p τ M σ x j i = some y then descVal ports p τ M σ x j i ν else 0) →
    |∑ i ∈ range count, streamVal (fun t => (term i t).val)| ≤ 1 ∧
      U * streamVal (fun t => (descriptorIncrementDigit HP.m p.walk N d term t).val) =
        rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
          (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν := by
  intro d count U hterm
  have hsum : U * (∑ i ∈ range count, streamVal (fun t => (term i t).val)) =
      rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x j y ν := by
    have hs := sparse_rowIncrement ports p τ σ x hcover hj ν y
    dsimp only at hs
    rw [hs, Fin.sum_univ_eq_sum_range (fun i =>
        if descPos ports p τ M σ x j i = some y then descVal ports p τ M σ x j i ν else 0) count,
      mul_sum]
    exact sum_congr rfl fun i hi => hterm i (mem_range.mp hi)
  have hbound := abs_taskRowIncrement_le_clampRange (B := B) hb hζ0 hζ hE τ σ x y hj ν
  have hU : 0 < U := by unfold U clampRange; positivity
  have hnorm : |∑ i ∈ range count, streamVal (fun t => (term i t).val)| ≤ 1 := by
    rw [← hsum, abs_mul, abs_of_pos hU] at hbound
    exact (mul_le_mul_iff_right₀ hU).mp (by simpa only [mul_one] using hbound)
  have hv := descriptorIncrementDigit_sum HP.m p.walk N d term hnorm
  exact ⟨hnorm, (congrArg (U * ·) hv).trans hsum⟩

/-- The sum uses a frame of length linear in the group slack plus one. Each nonempty
request gives a descriptor in range and a place at most the sum width plus four beyond the
output place. It can go at most four places below the output place. -/
theorem descriptorIncrementProc_saves (m l N : ℕ) :
    ∃ C : ℕ, ∀ {q : DescriptorIncrementQuery} {z : (descriptorIncrementProc m l N).Z}
      {req : Option (ℕ × ℕ)}, (descriptorIncrementProc m l N).Saves q z req →
      ((descriptorIncrementProc m l N).enc z).length ≤ C * (q.slack + 1) ∧
        (req = none ∨ ∃ i < descCount m l N q.slack, ∃ t,
          req = some (i, t) ∧ t ≤ q.place + descriptorSumWidth m l N q.slack + 4 ∧
            q.place ≤ t + 4) := by
  let c := 80 * l + 2 * N + kindCount m + 2
  refine ⟨12 * c + 122, fun {q z req} h => ?_⟩
  let r := descriptorSumWidth m l N q.slack
  let count := descCount m l N q.slack
  have h' : (sumProc encDig some_space).Saves (q.place, r, r, count) z req := h
  have hcount : (encNat count).length ≤ r + 1 :=
    length_encNat_le_of_lt_two_pow ((descCount_le_width m l N q.slack).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r)))
  have hlen := length_sumProc_le_width encDig some_space h'
  have hsize : 12 * r + 122 ≤ (12 * c + 122) * (q.slack + 1) := by
    change 12 * (c * (q.slack + 1)) + 122 ≤ (12 * c + 122) * (q.slack + 1)
    rw [← Nat.mul_assoc, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 122 (Nat.succ_pos q.slack)) _
  have hframe : ((descriptorIncrementProc m l N).enc z).length ≤ 12 * r + 122 := by
    change ((sumProc encDig some_space).enc z).length ≤ _
    exact hlen.trans (by omega)
  refine ⟨hframe.trans hsize, ?_⟩
  obtain _ | ⟨i, t⟩ := req
  · exact .inl rfl
  obtain ⟨-, hi, ht, ht'⟩ := length_sumProc_le encDig some_space h'
  change q.place + r ≤ t + r + 4 at ht'
  exact .inr ⟨i, hi, t, rfl, ht, by omega⟩

end Matrix.HierarchyParams.H4RankEnvironment
