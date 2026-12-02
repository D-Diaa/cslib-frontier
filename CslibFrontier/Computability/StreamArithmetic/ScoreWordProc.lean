/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.PrefixProc
public import CslibFrontier.Computability.StreamArithmetic.ScoreRank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Assemble a score word from its least significant digit

For an output place `t`, request digits in the order `t + 4, …, 0`. The requests store
the offset from `t + 4`. After `i` digits, the assembler stores the sum of those digits
shifted into the nonnegative alphabet, and the next weight `2 ^ i`. Thus the saved frame
at a digit request is linear in its offset. One assembly step can be reversed given the
digit it read.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 11.3, Lemma 11.7 (23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream Finset

/-- The accumulated shifted digits and the weight of the next digit. -/
structure ScoreSuffix where
  /-- The next binary weight. -/
  weight : ℕ
  /-- The sum of the shifted digits already read, at their binary weights. -/
  word : ℕ

/-- Frame the binary weight before the binary shifted word. -/
enc_structure encScoreSuffix : ScoreSuffix where
  weight : encNat, word : encNat

/-- The empty score suffix. -/
def ScoreSuffix.empty : ScoreSuffix := ⟨1, 0⟩

/-- Add the digit at the next binary weight and double the weight. -/
def ScoreSuffix.step (r : ScoreSuffix) (d : Dig) : ScoreSuffix :=
  ⟨2 * r.weight, r.word + r.weight * digNat d⟩

/-- Adding a digit doubles the weight. -/
theorem ScoreSuffix.step_weight (r : ScoreSuffix) (d : Dig) : (r.step d).weight = 2 * r.weight := by
  simp [ScoreSuffix.step]

/-- Adding a digit adds its shifted value at the current weight. -/
theorem ScoreSuffix.step_word (r : ScoreSuffix) (d : Dig) :
    (r.step d).word = r.word + r.weight * digNat d := by
  simp [ScoreSuffix.step]

/-- Recover the preceding state for a given digit, rejecting an inconsistent state. -/
def ScoreSuffix.unstep (r : ScoreSuffix) (d : Dig) : Option ScoreSuffix :=
  let w := r.weight / 2
  let amount := w * digNat d
  if r.weight % 2 = 0 && amount ≤ r.word then some ⟨w, r.word - amount⟩ else none

/-- The step and its inverse characterize the same edge with the given digit. -/
theorem ScoreSuffix.unstep_eq_some {r s : ScoreSuffix} (d : Dig) :
    r.unstep d = some s ↔ s.step d = r := by
  cases r
  cases s
  simp only [unstep, step, Bool.and_eq_true, decide_eq_true_eq]
  split_ifs with h
  · simp only [Option.some.injEq, ScoreSuffix.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨by omega, Nat.sub_add_cancel h.2⟩
    · rintro ⟨rfl, rfl⟩
      simp
  · constructor
    · simp
    · rintro ⟨rfl, rfl⟩
      exact (h (by simp)).elim

/-- Remove the digit shift and clip the rounded result. At the end of assembly the weight is
`2 ^ (t + 5)`, so dividing it by 32 recovers the upper clip at place `t`. -/
@[expose] def ScoreSuffix.finish (r : ScoreSuffix) : ℕ :=
  min (r.weight / 32) ((r.word - 6 * (r.weight - 1)) / 16)

section Space

variable {α : Type} {enc : α ↪ List Bool} {B : α → ℕ}
  {r : α → ScoreSuffix} {d : α → Dig}

/-- Assemble one digit in the common register budget. -/
theorem ScoreSuffix.budget_step (hr : ComputableInSpace r enc encScoreSuffix B)
    (hd : ComputableInSpace d enc (encFinite Dig) B) :
    ComputableInSpace (fun a => (r a).step (d a)) enc encScoreSuffix B := by
  have hw := encScoreSuffix_weight_budget hr
  exact encScoreSuffix_mk_budget (budget_natMul (budget_const 2) hw)
    (budget_natAdd (encScoreSuffix_word_budget hr)
      (budget_natMul hw (budget_finite digNat hd)))

/-- Recover a candidate predecessor of an assembly step in the same budget. -/
theorem ScoreSuffix.budget_unstep (hr : ComputableInSpace r enc encScoreSuffix B)
    (hd : ComputableInSpace d enc (encFinite Dig) B) :
    ComputableInSpace (fun a => (r a).unstep (d a)) enc (encOption encScoreSuffix) B := by
  have hw := encScoreSuffix_weight_budget hr
  have hword := encScoreSuffix_word_budget hr
  have half := budget_natDiv hw (budget_const 2)
  have amount := budget_natMul half (budget_finite digNat hd)
  exact budget_ite (budget_boolAnd
    (budget_natEq (budget_natMod hw (budget_const 2)) (budget_const 0))
    (budget_natLe amount hword))
    (budget_optionSome (encScoreSuffix_mk_budget half (budget_natSub hword amount)))
    (budget_const none)

/-- Round and clip the assembled word in the common register budget. -/
theorem ScoreSuffix.budget_finish (hr : ComputableInSpace r enc encScoreSuffix B) :
    ComputableInSpace (fun a => (r a).finish) enc encNat B := by
  have hw := encScoreSuffix_weight_budget hr
  exact budget_natMin (budget_natDiv hw (budget_const 32))
    (budget_natDiv (budget_natSub (encScoreSuffix_word_budget hr)
      (budget_natMul (budget_const 6) (budget_natSub hw (budget_const 1)))) (budget_const 16))

end Space

private abbrev encScoreSuffixRound :=
  Turing.MultiTapeTM.encRound encNat encScoreSuffix encNat

private noncomputable def scoreSuffixRound :
    Proc encScoreSuffixRound (encOption encNat) (encFinite Dig) encScoreSuffix := by
  refine Proc.ask (fun (_, _, i) => some i) (fun ((_, r, _), d) => r.step d) ?_ ?_
  · exact budget_optionSome (snd encNat (encPair encScoreSuffix encNat)).snd'
  · have hp := fst encScoreSuffixRound (encFinite Dig)
    have hd := snd encScoreSuffixRound (encFinite Dig)
    exact ScoreSuffix.budget_step hp.snd'.fst' hd

/-- At offset `i` the weight is `2^i` and the shifted sum fits the digits read so far. -/
abbrev ScoreSuffix.Valid (i : ℕ) (r : ScoreSuffix) : Prop :=
  r.weight = 2 ^ i ∧ r.word + 12 ≤ 12 * 2 ^ i

/-- Adding a digit preserves the offset and shifted-sum bounds. -/
theorem ScoreSuffix.valid_step {i : ℕ} {r : ScoreSuffix} (hr : r.Valid i) (d : Dig) :
    (r.step d).Valid (i + 1) := by
  obtain ⟨hw, hsum⟩ := hr
  refine ⟨by simp only [step, hw, pow_succ'], ?_⟩
  have hd := Nat.mul_le_mul_left (2 ^ i) (digNat_le d)
  simp only [step, hw, pow_succ']
  omega

private noncomputable def scoreSuffixProc :
    Proc encNat (encOption encNat) (encFinite Dig) encScoreSuffix :=
  scoreSuffixRound.forRange none (fun _ => ScoreSuffix.empty) (fun _ => 0) (fun t => t + 5)
    (budget_const _) (budget_const 0) (budget_natAdd (budget_id (.refl _)) (budget_const 5))
    (fun _ => ScoreSuffix.Valid) (fun _ => by simp [ScoreSuffix.Valid, ScoreSuffix.empty])
    (fun _ _ _ _ _ _ hr h => by
      obtain ⟨d, rfl⟩ := h
      exact ScoreSuffix.valid_step hr d)

/-- Assemble the rounded score word at place `t`. A request `some i` reads digit
`t + 4 - i`, and `none` resumes the assembler. -/
noncomputable def scoreWordProc : Proc encNat (encOption encNat) (encFinite Dig) encNat :=
  scoreSuffixProc.map (fun x => x.2.finish)
    (ScoreSuffix.budget_finish (snd encNat encScoreSuffix))

private theorem scoreSuffix_fold (x : ℕ → Dig) (K n : ℕ) :
    (List.range' 0 n).foldl (fun r i => r.step (x (K - i))) ScoreSuffix.empty =
      ⟨2 ^ n, ∑ i ∈ range n, 2 ^ i * digNat (x (K - i))⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      sum_range_succ, pow_succ']
    simp only [one_mul, zero_add, ScoreSuffix.step]

private theorem shiftPrefix_eq_sum (x : ℕ → Dig) (K : ℕ) :
    shiftPrefix x (K + 1) = ∑ i ∈ range (K + 1), 2 ^ (K - i) * digNat (x i) := by
  induction K with
  | zero => simp [shiftPrefix]
  | succ K ih =>
    rw [shiftPrefix, ih, mul_sum]
    conv_rhs => rw [sum_range_succ]
    simp only [Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have h : K + 1 - i = (K - i) + 1 := by have := mem_range.mp hi; omega
    rw [h, pow_succ', mul_assoc]

/-- Rounding the sum of all shifted digits produces the score word at place `t`. -/
theorem ScoreSuffix.finish_eq_scoreWord (x : ℕ → Dig) (t : ℕ) :
    (⟨2 ^ (t + 5), ∑ i ∈ range (t + 5), 2 ^ i * digNat (x (t + 4 - i))⟩ : ScoreSuffix).finish =
      scoreWord x t := by
  let K := t + 4
  have hsum : ∑ i ∈ range (K + 1), 2 ^ i * digNat (x (K - i)) = shiftPrefix x (K + 1) := by
    rw [shiftPrefix_eq_sum, ← sum_range_reflect _ (K + 1)]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [Nat.add_sub_cancel, show K - (K - i) = i by omega]
  have hp := shiftPrefix_cast x K
  have hweight : (1 : ℕ) ≤ 2 ^ (t + 5) := Nat.one_le_pow _ _ (by decide)
  have hb : (2 : ℕ) ^ (t + 5) / 32 = 2 ^ t := by rw [pow_add]; simp
  change min (2 ^ (t + 5) / 32)
    (((∑ i ∈ range (K + 1), 2 ^ i * digNat (x (K - i))) - 6 * (2 ^ (t + 5) - 1)) / 16) = _
  rw [hsum, hb, scoreWord]
  congr 1
  have hp' : ((shiftPrefix x (K + 1) : ℕ) : ℤ) =
      intPrefix (fun j => (x j).val) K + (↑(6 * ((2 : ℕ) ^ (t + 5) - 1)) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hweight, Nat.cast_pow]
    exact hp
  have he : (↑(shiftPrefix x (K + 1)) : ℤ) - ↑(6 * ((2 : ℕ) ^ (t + 5) - 1)) =
      intPrefix (fun j => (x j).val) K := sub_eq_iff_eq_add.mpr hp'
  rw [← Int.toNat_sub (shiftPrefix x (K + 1)) (6 * ((2 : ℕ) ^ (t + 5) - 1)), he]
  change (intPrefix (fun j => (x j).val) K).toNat / 16 =
    (intPrefix (fun j => (x j).val) K / 16).toNat
  omega

/-- The assembler returns the rounded score and preserves any state the digit reads preserve. -/
theorem run_scoreWordProc {S : Type} (x : ℕ → Dig) (t : ℕ)
    (oracle : Option ℕ → S → Dig × S) (s : S)
    (hread : ∀ i ≤ t + 4, oracle (some i) s = (x (t + 4 - i), s))
    (hnoop : (oracle none s).2 = s) :
    (scoreWordProc.script t).run oracle s = (scoreWord x t, s) := by
  have hrun : (scoreSuffixProc.script t).run oracle s =
      (⟨2 ^ (t + 5), ∑ i ∈ range (t + 5), 2 ^ i * digNat (x (t + 4 - i))⟩, s) := by
    rw [scoreSuffixProc, Proc.run_forRange (g := fun (r : ScoreSuffix) i =>
      r.step (x (t + 4 - i))) hnoop]
    · exact congrArg (·, s) (scoreSuffix_fold x (t + 4) (t + 5))
    · intro r i _ hi
      simp only [scoreSuffixRound, Proc.run_ask, hread i (by omega)]
  rw [scoreWordProc, Proc.script_map, Script.run_bind, hrun, Script.run_ret]
  exact congrArg (·, s) (ScoreSuffix.finish_eq_scoreWord x t)

private theorem ScoreSuffix.length_enc_le {i : ℕ} {r : ScoreSuffix} (hr : r.Valid i) :
    (encScoreSuffix r).length ≤ 3 * i + 8 := by
  have hw : r.weight < 2 ^ (i + 1) := by
    rw [hr.1, pow_succ']
    have := Nat.two_pow_pos i
    omega
  have hword : r.word < 2 ^ (i + 4) := by
    rw [pow_add]
    have := hr.2
    omega
  have h₁ : (encNat r.weight).length ≤ i + 1 := length_encNat_eq_size _ ▸ Nat.size_le.mpr hw
  have h₂ : (encNat r.word).length ≤ i + 4 := length_encNat_eq_size _ ▸ Nat.size_le.mpr hword
  simp only [encScoreSuffix_apply, encScoreSuffixFields, length_encPair]
  omega

/-- Saved state and request size are linear in the offset from the least significant place. -/
theorem scoreWordProc_saves {t : ℕ} {z : scoreWordProc.Z} {q : Option ℕ}
    (h : scoreWordProc.Saves t z q) :
    ∃ i ≤ t + 4, (q = none ∨ q = some i) ∧
      (scoreWordProc.enc z).length + (encOption encNat q).length + 1 ≤ 40 * (i + 1) := by
  change scoreSuffixProc.Saves t z q at h
  unfold scoreSuffixProc at h
  obtain ⟨r, i, _, hi, hr, hq⟩ := Proc.saves_forRange_cases h
  have hlen := ScoreSuffix.length_enc_le hr
  have hindex := length_encNat_le_self i
  refine ⟨i, by omega, ?_⟩
  rcases hq with ⟨rfl, hz⟩ | ⟨w, hw, hz⟩
  · refine ⟨Or.inl rfl, ?_⟩
    have hframe : (scoreWordProc.enc z).length =
        4 * (encScoreSuffix r).length + 2 * (encNat i).length + 4 := hz
    rw [hframe, encOption_none, List.length_nil]
    omega
  · have hq : q = some i := hw
    have hzero : (scoreSuffixRound.enc w).length = 0 := rfl
    have hframe : (scoreWordProc.enc z).length =
        4 * (encScoreSuffix r).length + 2 * (encNat i).length +
          (scoreSuffixRound.enc w).length + 5 := hz
    refine ⟨Or.inr hq, ?_⟩
    rw [hq, hframe, hzero, encOption_some, List.length_cons]
    omega

end Cslib.StreamArithmetic
