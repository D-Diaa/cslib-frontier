/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.RankProc
public import CslibFrontier.Computability.StreamArithmetic.RecipDigit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeUnaryPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The digits of a long sum

A digit of a scaled sum of at most `2 ^ r` streams depends on the last `r + 8` places of the
operands up to its own place. So it is computed in one frame of `O(r)` bits, with places near the
place of the digit.

## Main definitions

* `Cslib.StreamArithmetic.sumApprox`: the approximations of a scaled sum.
* `Cslib.StreamArithmetic.sumProc`: the procedure of a digit.

## Main results

* `Cslib.StreamArithmetic.sumApprox_isScaledApprox`: the value of the approximations.
* `Cslib.StreamArithmetic.run_sumProc`: the digits of the procedure.
* `Cslib.StreamArithmetic.streamVal_sumDigits`: the value of the output digits.
* `Cslib.StreamArithmetic.length_sumProc_le`: the length of its saved frames.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream Finset

/-! ### Approximations -/

/-- The approximation of `2 ^ (t + v - r)` times the sum of the first `N` streams. -/
@[expose] def sumApprox (x : ℕ → ℕ → Dig) (N v r t : ℕ) : ℤ :=
  (∑ i ∈ range N, pre x i (t + v + 4)) / 2 ^ (r + 4)

theorem sumApprox_isScaledApprox (x : ℕ → ℕ → Dig) {N v r : ℕ} (hN : N ≤ 2 ^ r) :
    IsScaledApprox (2 ^ v / 2 ^ r * ∑ i ∈ range N, streamVal fun j => (x i j).val)
      (sumApprox x N v r) := by
  intro t
  have hpow : (0 : ℝ) < 2 ^ (r + 4) := by positivity
  set A := ∑ i ∈ range N, pre x i (t + v + 4) with hAdef
  set V := ∑ i ∈ range N, streamVal fun j => (x i j).val with hV
  have hA : |(A : ℝ) - 2 ^ (t + v + 4) * V| ≤ 6 * N := by
    rw [hAdef, hV, Int.cast_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h (i : ℕ) : |((pre x i (t + v + 4) : ℤ) : ℝ) -
        2 ^ (t + v + 4) * streamVal fun j => (x i j).val| ≤ 6 := by
      have h := abs_streamVal_sub_streamPrefix_le (isSignedStream_val (x i)) (t + v + 4)
      rw [streamPrefix_eq_intPrefix_div] at h
      have hp : (0 : ℝ) < 2 ^ (t + v + 4) := by positivity
      rw [abs_sub_comm] at h
      rw [pre]
      have h' : |(intPrefix (fun j => (x i j).val) (t + v + 4) : ℝ) / 2 ^ (t + v + 4) -
        streamVal fun j => (x i j).val| * 2 ^ (t + v + 4) ≤ 6 / 2 ^ (t + v + 4) *
          2 ^ (t + v + 4) := mul_le_mul_of_nonneg_right h hp.le
      rw [div_mul_cancel₀ _ hp.ne'] at h'
      refine le_trans (le_of_eq ?_) h'
      rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne', mul_comm]
    calc _ ≤ ∑ i ∈ range N, (6 : ℝ) := sum_le_sum fun i _ => h i
      _ = 6 * N := by simp [mul_comm]
  have hNr : (N : ℝ) ≤ 2 ^ r := by exact_mod_cast hN
  have hdiv : (2 : ℝ) ^ t * (2 ^ v / 2 ^ r * V) = 2 ^ (t + v + 4) * V / 2 ^ (r + 4) := by
    rw [pow_add, pow_add, pow_add]
    field_simp
  have hfl : |((A / 2 ^ (r + 4) : ℤ) : ℝ) - (A : ℝ) / 2 ^ (r + 4)| ≤ 1 := by
    have h₁ := Int.emod_add_mul_ediv A (2 ^ (r + 4))
    have h₂ := Int.emod_nonneg A (show (2 ^ (r + 4) : ℤ) ≠ 0 by positivity)
    have h₃ := Int.emod_lt_of_pos A (show (0 : ℤ) < 2 ^ (r + 4) by positivity)
    have h₁' : ((A % 2 ^ (r + 4) : ℤ) : ℝ) + 2 ^ (r + 4) * ((A / 2 ^ (r + 4) : ℤ) : ℝ) = A := by
      exact_mod_cast h₁
    have h₂' : (0 : ℝ) ≤ ((A % 2 ^ (r + 4) : ℤ) : ℝ) := by exact_mod_cast h₂
    have h₃' : ((A % 2 ^ (r + 4) : ℤ) : ℝ) < 2 ^ (r + 4) := by exact_mod_cast h₃
    rw [← h₁', add_div, mul_div_cancel_left₀ _ hpow.ne', abs_le]
    have h₄ := div_nonneg h₂' hpow.le
    have h₅ := (div_lt_one hpow).2 h₃'
    constructor <;> linarith
  rw [sumApprox, ← hAdef, hdiv]
  have hq : |(A : ℝ) / 2 ^ (r + 4) - 2 ^ (t + v + 4) * V / 2 ^ (r + 4)| ≤ 6 / 16 := by
    rw [← sub_div, abs_div, abs_of_pos hpow, div_le_iff₀ hpow]
    refine hA.trans ?_
    rw [pow_add]
    linarith
  have := abs_sub_le ((A / 2 ^ (r + 4) : ℤ) : ℝ) ((A : ℝ) / 2 ^ (r + 4))
    (2 ^ (t + v + 4) * V / 2 ^ (r + 4))
  linarith

/-- The signed digits of the scaled sum of the first `N` operands. -/
def sumDigits (x : ℕ → ℕ → Dig) (N v r t : ℕ) : Dig :=
  toDig (diffDigit (sumApprox x N v r) t)

/-- The output digits represent the scaled sum whenever it lies in the unit range. -/
theorem streamVal_sumDigits (x : ℕ → ℕ → Dig) {N v r : ℕ} (hN : N ≤ 2 ^ r)
    (hv : |(2 : ℝ) ^ v / 2 ^ r * ∑ i ∈ range N, streamVal (fun j => (x i j).val)| ≤ 1) :
    (streamVal fun t => (sumDigits x N v r t).val) =
      (2 : ℝ) ^ v / 2 ^ r * ∑ i ∈ range N, streamVal (fun j => (x i j).val) :=
  streamVal_toDig_diffDigit hv (sumApprox_isScaledApprox x hN)

/-! ### The residue of a sum of prefixes -/

/-- Add a digit to a residue. -/
@[expose] def addDig (M a : ℕ) (d : Dig) : ℕ := (a + (6 * M - 6) + digNat d) % M

theorem addDig_cast {M : ℕ} (hM : 0 < M) (a : ℕ) (d : Dig) :
    (addDig M a d : ℤ) = ((a : ℤ) + d.val) % M := by
  have h6 : 6 ≤ 6 * M := by omega
  rw [addDig]
  push_cast [Nat.cast_sub h6]
  rw [digNat_cast]
  rw [show (a : ℤ) + (6 * M - 6) + (d.val + 6) = a + d.val + M * 6 by ring,
    Int.add_mul_emod_self_left]

/-- The residue after a place. -/
@[expose] def placeRes (x : ℕ → ℕ → Dig) (N M K a m : ℕ) : ℕ :=
  (List.range' 0 (N - 0)).foldl (fun a i => addDig M a (x i (K - m))) (2 * a % M)

theorem placeRes_cast (x : ℕ → ℕ → Dig) {N M : ℕ} (hM : 0 < M) (K a m : ℕ) :
    (placeRes x N M K a m : ℤ) = (2 * a + ∑ i ∈ range N, (x i (K - m)).val) % M := by
  have h (n : ℕ) : (((List.range' 0 n).foldl (fun a i => addDig M a (x i (K - m))) (2 * a % M) :
      ℕ) : ℤ) = (2 * a + ∑ i ∈ range n, (x i (K - m)).val) % M := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
        addDig_cast hM, ih, sum_range_succ, Int.emod_add_emod, ← add_assoc]
      simp
  exact h _

/-- The residue of the sum of the prefixes. -/
@[expose] def sumRes (x : ℕ → ℕ → Dig) (N M w K : ℕ) : ℕ :=
  (List.range (min (K + 1) w)).reverse.foldl (placeRes x N M K) 0

theorem sumRes_cast (x : ℕ → ℕ → Dig) (N w K : ℕ) :
    (sumRes x N (2 ^ w) w K : ℤ) = (∑ i ∈ range N, pre x i K) % 2 ^ w := by
  have hM : 0 < 2 ^ w := by positivity
  set m := min (K + 1) w with hm
  have hmK : m ≤ K + 1 := min_le_left _ _
  -- the sum of the prefixes, with the empty prefix
  let Q : ℕ → ℤ := fun n => ∑ i ∈ range N, ∑ j ∈ range n, (x i j).val * 2 ^ (n - 1 - j)
  have hQ (n : ℕ) : Q (n + 1) = 2 * Q n + ∑ i ∈ range N, (x i n).val := by
    simp only [Q, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, add_left_inj]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ]
    ring
  have hfin : Q (K + 1) = ∑ i ∈ range N, pre x i K := by
    simp only [Q, pre, intPrefix, Nat.add_sub_cancel]
  have h (n : ℕ) (hn : n ≤ m) : (((((List.range m).reverse.take n).foldl
      (placeRes x N (2 ^ w) K) 0 : ℕ) : ℤ) + 2 ^ n * Q (K + 1 - m)) % 2 ^ w =
        Q (K + 1 - m + n) % 2 ^ w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.take_add_one, List.foldl_append, List.getElem?_reverse (by simpa using hn),
        List.length_range, List.getElem?_range (by omega), Option.toList_some, List.foldl_cons,
        List.foldl_nil, placeRes_cast x hM, ← add_assoc, hQ]
      have ih' := ih (by omega)
      rw [show K - (m - 1 - n) = K + 1 - m + n by omega]
      generalize (((List.range m).reverse.take n).foldl (placeRes x N (2 ^ w) K) 0) = a at ih' ⊢
      push_cast
      rw [Int.emod_add_emod, pow_succ, show 2 * (a : ℤ) + ∑ i ∈ range N, (x i (K + 1 - m + n)).val +
        2 ^ n * 2 * Q (K + 1 - m) = 2 * (a + 2 ^ n * Q (K + 1 - m)) +
          ∑ i ∈ range N, (x i (K + 1 - m + n)).val by ring, Int.add_emod, Int.mul_emod, ih',
        ← Int.mul_emod, ← Int.add_emod]
  have h' := h m le_rfl
  rw [List.take_of_length_le (by simp), Nat.sub_add_cancel hmK, hfin] at h'
  rw [sumRes, ← hm, ← h']
  set a := (List.range m).reverse.foldl (placeRes x N (2 ^ w) K) 0 with ha
  have hlt : a < 2 ^ w := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [ha, h0]; exact hM
    · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [ha, hm', List.range_succ_eq_map, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      have := placeRes_cast x (N := N) hM K
        ((List.map Nat.succ (List.range m')).reverse.foldl (placeRes x N (2 ^ w) K) 0) 0
      have hb := Int.emod_lt_of_pos (2 * (((List.map Nat.succ (List.range m')).reverse.foldl
        (placeRes x N (2 ^ w) K) 0 : ℕ) : ℤ) + ∑ i ∈ range N, (x i (K - 0)).val)
          (show (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) by exact_mod_cast hM)
      rw [← this] at hb
      exact_mod_cast hb
  have ha' : (a : ℤ) % 2 ^ w = a := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)
  rcases Nat.lt_or_ge (K + 1) w with hK | hK
  · have h0 : Q (K + 1 - m) = 0 := by
      rw [show K + 1 - m = 0 by omega]; simp [Q]
    rw [h0, mul_zero, add_zero, ha']
  · rw [show m = w by omega, Int.add_mul_emod_self_left, ha']

private theorem emod_mul_ediv (A : ℤ) {b : ℤ} (hb : 0 < b) (c : ℤ) :
    A % (b * c) / b = A / b % c := by
  rw [Int.emod_def, show A - b * c * (A / (b * c)) = A + b * (-(c * (A / (b * c)))) by ring,
    Int.add_mul_ediv_left _ _ hb.ne', Int.emod_def, Int.ediv_ediv_of_nonneg hb.le]
  ring

/-! ### The procedure -/

section Proc

variable {encQ : Option (ℕ × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
    fun q => (encPair encNat encNat q).length)

/-- The parameters: the place, the width and the number of the operands. -/
abbrev SumPar : Type := ℕ × ℕ × ℕ

/-- The residue width of a sum at one place. -/
abbrev SumPar.width : SumPar → ℕ := fun (_, r, _) => r

/-- The number of streams in the sum at one place. -/
abbrev SumPar.count : SumPar → ℕ := fun (_, _, n) => n

abbrev encSumPar : SumPar ↪ List Bool := encPair encNat (encPair encUnary encNat)

/-- The modulus of a width. -/
@[expose] def sumMod (c : SumPar) : ℕ := 2 ^ (c.width + 8)

theorem sumMod_pos (c : SumPar) : 0 < sumMod c := by unfold sumMod; positivity

theorem sumMod_space : ComputableInSpace sumMod encSumPar encNat fun c => (encSumPar c).length := by
  have hr := (snd encNat (encPair encUnary encNat)).fst'
  refine budget_twoPow (budget_natAdd (budget_unaryToNat hr) (budget_const 8)) ?_
  refine .of_le_linear 1 8 fun c => ?_
  have h : (encSumPar c).length = 2 * (encNat c.1).length + 1 +
    (encPair encUnary encNat c.2).length := length_encPair _
  have h' : (encPair encUnary encNat c.2).length =
      2 * (encUnary c.2.1).length + 1 + (encNat c.2.2).length := length_encPair _
  rw [encUnary_apply, List.length_replicate] at h'
  change c.2.1 + 8 ≤ _
  omega

/-- The parameters of a round: those of the place, with the residue before it and its distance, and
the residue and the operand. -/
noncomputable abbrev encSumRound : (SumPar × ℕ × ℕ) × ℕ × ℕ ↪ List Bool :=
  encPair (encPair encSumPar (encPair encNat encNat)) (encPair encNat encNat)

/-- A round: read a digit of an operand. -/
noncomputable def sumRound : Proc encSumRound encQ encB encNat :=
  Proc.ask (fun ((c, _, distance), _, i) => some (i, c.1 - distance))
    (fun (((c, _, _), a, _), digit) => addDig (sumMod c) a digit)
    (by
      have hx := fst (encPair encSumPar (encPair encNat encNat)) (encPair encNat encNat)
      have hy := snd (encPair encSumPar (encPair encNat encNat)) (encPair encNat encNat)
      exact budget_comp_linear hQ (budget_prod hy.snd'
        (budget_natSub hx.fst'.fst' hx.snd'.snd')))
    (by
      have hx := fst encSumRound encB
      have hM := budget_comp_linear sumMod_space hx.fst'.fst'
      exact budget_natMod (budget_natAdd (budget_natAdd hx.snd'.fst' (budget_natSub (budget_natMul
        (budget_const 6) hM) (budget_const 6)))
        (budget_finite digNat (snd encSumRound encB))) hM)

/-- The residue after a place, from that before it. -/
noncomputable def placeProc :
    Proc (encPair encSumPar (encPair encNat encNat)) encQ encB encNat :=
  (sumRound encB hQ).forRange none (fun (c, a, _) => 2 * a % sumMod c) (fun _ => 0)
    (fun x => x.1.count)
    (by
      have hx := fst encSumPar (encPair encNat encNat)
      exact budget_natMod (budget_natMul (budget_const 2) (snd _ _).fst')
        (budget_comp_linear sumMod_space hx))
    (budget_const 0) (fst encSumPar (encPair encNat encNat)).snd'.snd'
    (fun x _ r => r < sumMod x.1) (fun x => Nat.mod_lt _ (sumMod_pos _))
    (fun x r i r' _ _ _ hr' => by
      obtain ⟨d, rfl⟩ := hr'
      exact Nat.mod_lt _ (sumMod_pos _))

theorem res_placeProc {x : SumPar × ℕ × ℕ} {r : ℕ} (h : (placeProc encB hQ).Res x r) :
    r < sumMod x.1 := h

/-- The number of places that a residue depends on. -/
@[expose] def sumWin (c : SumPar) : ℕ := min (c.1 + 1) (c.width + 8)

theorem sumWin_space : ComputableInSpace sumWin encSumPar encNat fun c => (encSumPar c).length :=
  budget_natMin (budget_natAdd (fst _ _) (budget_const 1))
    (budget_natAdd (budget_unaryToNat (snd encNat (encPair encUnary encNat)).fst')
      (budget_const 8))

/-- The residue of the sum of the prefixes. -/
noncomputable def sumResProc : Proc encSumPar encQ encB encNat :=
  (placeProc encB hQ).forDown none (fun _ => 0) sumWin (budget_const 0) sumWin_space
    (fun x _ r => r < sumMod x) sumMod_pos
    (fun x r i r' _ _ hr' => res_placeProc encB hQ (x := (x, r, i)) (r := r') hr')

variable {σ : Type} {oracle : Option (ℕ × ℕ) → σ → Dig × σ} {s : σ} {x : ℕ → ℕ → Dig}

theorem run_sumResProc (c : SumPar) (hx : ∀ i < c.count, ∀ j, oracle (some (i, j)) s = (x i j, s))
    (hn : (oracle none s).2 = s) :
    ((sumResProc encB hQ).script c).run oracle s =
      (sumRes x c.count (sumMod c) (c.width + 8) c.1, s) := by
  rw [sumResProc, Proc.run_forDown (g := placeRes x c.count (sumMod c) c.1) hn c]
  · rfl
  · intro r m _
    rw [placeProc, Proc.run_forRange (g := fun a i => addDig (sumMod c) a (x i (c.1 - m))) hn]
    · rfl
    · intro r i _ hi
      simp only [sumRound, Proc.ask, Script.run_ask, Script.run_ret, hx i hi]

theorem length_sumResProc_le {c : SumPar} {z : (sumResProc encB hQ).Z} {i j : ℕ}
    (h : (sumResProc encB hQ).Saves c z (some (i, j))) :
    ((sumResProc encB hQ).enc z).length ≤ 10 * c.width + 2 * (encNat c.count).length + 100 ∧
      i < c.count ∧ j ≤ c.1 ∧ c.1 ≤ j + (c.width + 7) := by
  obtain ⟨a, m, z', hm, ha, h, hz⟩ := Proc.saves_forDown h (by simp)
  obtain ⟨a', i', z'', -, hi, ha', h, hz'⟩ := Proc.saves_forRange h (by simp)
  have hz₂ : ((placeProc encB hQ).enc z').length =
    4 * (encNat a').length + 2 * (encNat i').length + ((sumRound encB hQ).enc z'').length + 5 := hz'
  have h' : some (i, j) = some (i', c.1 - m) := h
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  obtain ⟨rfl, rfl⟩ := h'
  have hlen {a : ℕ} (ha : a < sumMod c) : (encNat a).length ≤ c.width + 8 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.2 ha
  have h₁ := hlen ha
  have h₂ := hlen ha'
  have hm' : m < min (c.1 + 1) (c.width + 8) := hm
  have h₃ := length_encNat_le_self m
  have hi' : i < c.count := hi
  have h₄ := length_encNat_mono hi'.le
  have h₅ : ((sumRound encB hQ).enc z'').length = 0 := rfl
  refine ⟨hz.le.trans ?_, hi', ?_, ?_⟩ <;> omega

theorem res_sumResProc {c : SumPar} {r : ℕ} (h : (sumResProc encB hQ).Res c r) : r < sumMod c := h

/-- The parameters of a digit: the place, the shift, the width and the number of the operands. -/
abbrev SumDigPar : Type := ℕ × ℕ × ℕ × ℕ

/-- The left shift before averaging the operands. -/
abbrev SumDigPar.shift : SumDigPar → ℕ := fun (_, v, _, _) => v

/-- The residue width of the scaled sum. -/
abbrev SumDigPar.width : SumDigPar → ℕ := fun (_, _, r, _) => r

/-- The number of operands of the scaled sum. -/
abbrev SumDigPar.count : SumDigPar → ℕ := fun (_, _, _, n) => n

abbrev encSumDigPar : SumDigPar ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encUnary encNat))

/-- The residue of the approximation. -/
noncomputable def sumDigRes : Proc encSumDigPar encQ encB encNat :=
  ((sumResProc encB hQ).comap (fun (t, v, r, n) => (t + v + 4, r, n)) (by
      have hc := snd encNat (encPair encNat (encPair encUnary encNat))
      exact budget_prod (budget_natAdd (budget_natAdd (fst _ _) hc.fst') (budget_const 4))
        hc.snd')).map (fun (c, a) => a / 2 ^ (c.width + 4)) (by
      have hc := fst encSumDigPar encNat
      have hr := budget_unaryToNat hc.snd'.snd'.fst'
      refine budget_natDiv (snd _ _) (budget_twoPow (budget_natAdd hr (budget_const 4)) ?_)
      refine .of_le_linear 1 4 fun c => ?_
      have h₀ : (encPair encSumDigPar encNat c).length =
        2 * (encSumDigPar c.1).length + 1 + (encNat c.2).length := length_encPair _
      have h₁ : (encSumDigPar c.1).length = 2 * (encNat c.1.1).length + 1 +
        (encPair encNat (encPair encUnary encNat) c.1.2).length := length_encPair _
      have h₂ : (encPair encNat (encPair encUnary encNat) c.1.2).length =
        2 * (encNat c.1.2.1).length + 1 + (encPair encUnary encNat c.1.2.2).length :=
          length_encPair _
      have h₃ : (encPair encUnary encNat c.1.2.2).length =
        2 * (encUnary c.1.2.2.1).length + 1 + (encNat c.1.2.2.2).length := length_encPair _
      rw [encUnary_apply, List.length_replicate] at h₃
      change c.1.2.2.1 + 4 ≤ _
      omega)

/-- **The procedure of a digit of a scaled sum.** -/
noncomputable def sumProc : Proc encSumDigPar encQ encB encB :=
  diffProc (fun c => c.1) (fun c => (c.1 - 1, c.2)) (fst _ _)
    (budget_prod (budget_natSub (fst _ _) (budget_const 1)) (snd _ _))
    (sumDigRes encB hQ) (sumDigRes encB hQ) none

section Run

include oracle s x in
theorem run_sumDigRes (c : SumDigPar)
    (hx : ∀ i < c.count, ∀ j, oracle (some (i, j)) s = (x i j, s))
    (hn : (oracle none s).2 = s) :
    ∃ r : ℕ, ((sumDigRes encB hQ).script c).run oracle s = (r, s) ∧
      (r : ℤ) = sumApprox x c.count c.shift c.width c.1 % 16 := by
  refine ⟨_, by rw [sumDigRes, Proc.script_map, Script.run_bind, Script.run_ret, Proc.script_comap,
    run_sumResProc encB hQ (c.1 + c.shift + 4, (c.width, c.count)) hx hn], ?_⟩
  rw [sumApprox]
  dsimp only
  push_cast
  rw [show sumMod (c.1 + c.shift + 4, (c.width, c.count)) = 2 ^ (c.width + 8) by rfl, sumRes_cast]
  rw [show (2 : ℤ) ^ (c.width + 8) = 2 ^ (c.width + 4) * 16 by
    rw [show c.width + 8 = (c.width + 4) + 4 by omega, pow_add]; norm_num]
  exact emod_mul_ediv _ (by positivity) 16

/-- **The digits of the procedure** are those of the approximations of the sum. -/
theorem run_sumProc (c : SumDigPar)
    (hx : ∀ i < c.count, ∀ j, oracle (some (i, j)) s = (x i j, s)) (hn : (oracle none s).2 = s)
    (hN : c.count ≤ 2 ^ c.width)
    (hv : |(2 : ℝ) ^ c.shift / 2 ^ c.width *
      ∑ i ∈ range c.count, streamVal fun j => (x i j).val| ≤ 1) :
    ((sumProc encB hQ).script c).run oracle s =
      (sumDigits x c.count c.shift c.width c.1, s) := by
  obtain ⟨r, hr, hr'⟩ := run_sumDigRes encB hQ c hx hn
  obtain ⟨r₁, hr₁, hr₁'⟩ := run_sumDigRes encB hQ (c.1 - 1, c.2) hx hn
  exact run_diffProc hn hv (sumApprox_isScaledApprox x hN) c hr hr' hr₁ hr₁'

end Run

/-- **The length of a saved frame** is linear in the width, and the places that are asked are near
that of the digit. -/
theorem length_sumProc_le {c : SumDigPar} {z : (sumProc encB hQ).Z} {i j : ℕ}
    (h : (sumProc encB hQ).Saves c z (some (i, j))) :
    ((sumProc encB hQ).enc z).length ≤ 10 * c.width + 2 * (encNat c.count).length + 120 ∧
      i < c.count ∧ j ≤ c.1 + c.shift + 4 ∧ c.1 + c.shift ≤ j + c.width + 4 := by
  have hres {c : SumDigPar} {z : (sumDigRes encB hQ).Z}
      (h : (sumDigRes encB hQ).Saves c z (some (i, j))) :
      ((sumResProc encB hQ).enc z).length ≤ 10 * c.width + 2 * (encNat c.count).length + 100 ∧
        i < c.count ∧ j ≤ c.1 + c.shift + 4 ∧ c.1 + c.shift + 4 ≤ j + (c.width + 7) :=
    length_sumResProc_le encB hQ (c := (c.1 + c.shift + 4, c.width, c.count)) (z := z) h
  have henc : ∀ z : (sumDigRes encB hQ).Z,
    ((sumDigRes encB hQ).enc z).length = ((sumResProc encB hQ).enc z).length := fun _ => rfl
  rcases saves_diffProc h (by simp) with ⟨z', h, hz⟩ | ⟨r, z', hr, h, hz⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hres h
    rw [henc] at hz
    refine ⟨hz.le.trans ?_, h₂, ?_, ?_⟩ <;> omega
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hres h
    have hl : (encNat r).length ≤ 4 := by
      obtain ⟨r₀, hr₀, rfl⟩ := hr
      have hr₀' : r₀ < 2 ^ (c.width + 8) := hr₀
      rw [length_encNat_eq_size]
      refine Nat.size_le.2 (Nat.div_lt_of_lt_mul (hr₀'.trans_eq ?_))
      rw [← pow_add]
    rw [henc] at hz
    change ((sumResProc encB hQ).enc z').length ≤
      10 * c.width + 2 * (encNat c.count).length + 100 at h₁
    change j ≤ c.1 - 1 + c.shift + 4 at h₃
    change c.1 - 1 + c.shift + 4 ≤ j + (c.width + 7) at h₄
    refine ⟨hz.le.trans ?_, h₂, ?_, ?_⟩ <;> omega

end Proc

end Cslib.StreamArithmetic
