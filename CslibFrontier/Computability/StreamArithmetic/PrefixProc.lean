/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.Automata
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Prefixes of a stream as a procedure

The integer prefix of a stream through a place, as a word. The frame that is saved at a request
holds the prefix read so far. So it is linear in the requested place, which is short for a stream
whose first half only is read.

## Main definitions

* `Cslib.StreamArithmetic.prefixProc`: the procedure.

## Main results

* `Cslib.StreamArithmetic.run_prefixProc`: the prefix, shifted to a natural number.
* `Cslib.StreamArithmetic.length_prefixProc_le`: the length of its saved frames.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

/-- The digit shifted to a natural number. -/
@[expose] def digNat (d : Dig) : ℕ := (d.val + 6).toNat

theorem digNat_cast (d : Dig) : (digNat d : ℤ) = d.val + 6 :=
  Int.toNat_of_nonneg (by have := d.property.1; omega)

theorem digNat_le (d : Dig) : digNat d ≤ 12 := by
  have h := digNat_cast d
  have := d.property.2
  omega

/-- The prefix of the shifted digits before a place. -/
@[expose] def shiftPrefix (x : ℕ → Dig) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * shiftPrefix x k + digNat (x k)

theorem shiftPrefix_cast (x : ℕ → Dig) (K : ℕ) : (shiftPrefix x (K + 1) : ℤ) =
    intPrefix (fun j => (x j).val) K + 6 * (2 ^ (K + 1) - 1) := by
  induction K with
  | zero => simp [shiftPrefix, intPrefix_zero, digNat_cast]
  | succ K ih =>
    rw [shiftPrefix, intPrefix_succ]
    push_cast
    rw [ih, digNat_cast]
    ring

variable {encQ : Option ℕ ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun j : ℕ => some j) encNat encQ fun j => (encNat j).length)

/-- A round: read a digit. -/
noncomputable def prefixRound :
    Proc (encPair encNat (encPair encNat encNat)) encQ encB encNat :=
  Proc.ask (fun (_, _, place) => some place) (fun ((_, acc, _), digit) => 2 * acc + digNat digit)
    (budget_comp_linear hQ (snd _ _).snd')
    (budget_natAdd (budget_natMul (budget_const 2) (fst _ _).snd'.fst')
      (budget_finite digNat (snd _ _)))

/-- **The prefix through the place `K`.** -/
noncomputable def prefixProc : Proc encNat encQ encB encNat :=
  (prefixRound encB hQ).forRange none (fun _ => 0) (fun _ => 0) (fun K => K + 1) (budget_const 0)
    (budget_const 0)
    (budget_natAdd (budget_id (.refl _)) (budget_const 1))
    (fun _ i r => r + 12 ≤ 12 * 2 ^ i) (fun _ => by norm_num)
    (fun _ r i r' _ _ hr hr' => by
      obtain ⟨d, rfl⟩ := hr'
      have hd := digNat_le d
      have : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
      dsimp only
      omega)

/-- **The procedure computes the prefix.** -/
theorem run_prefixProc {σ : Type} {oracle : Option ℕ → σ → Dig × σ} {s : σ} {x : ℕ → Dig}
    (K : ℕ) (hx : ∀ j ≤ K, oracle (some j) s = (x j, s)) (hn : (oracle none s).2 = s) :
    ((prefixProc encB hQ).script K).run oracle s = (shiftPrefix x (K + 1), s) := by
  rw [prefixProc, Proc.run_forRange (g := fun r i => 2 * r + digNat (x i)) hn K fun r i _ hi => by
    have hi' : i ≤ K := Nat.lt_succ_iff.mp hi
    simp only [prefixRound, Proc.ask, Script.run_ask, Script.run_ret, hx i hi']]
  refine Prod.ext ?_ rfl
  have h (n : ℕ) : (List.range' 0 n).foldl (fun r i => 2 * r + digNat (x i)) 0 =
      shiftPrefix x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, shiftPrefix,
        show 0 + 1 * n = n by omega]
  exact h _

/-- The saved frame is linear in the current digit place. A suspended request
is either a digit at that place or the no-op between two rounds. -/
theorem prefixProc_saves {K : ℕ} {z : (prefixProc encB hQ).Z} {q : Option ℕ}
    (h : (prefixProc encB hQ).Saves K z q) :
    ∃ i ≤ K, (q = none ∨ q = some i) ∧ ((prefixProc encB hQ).enc z).length ≤ 6 * i + 40 := by
  obtain ⟨r, i, -, hi, hr, h⟩ := Proc.saves_forRange_cases h
  have hr' : r < 2 ^ (i + 4) := by
    have h₁ : r + 12 ≤ 12 * 2 ^ i := hr
    rw [pow_add]
    omega
  have h₁ : (encNat r).length ≤ i + 4 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.2 hr'
  have h₂ := length_encNat_le_self i
  refine ⟨i, by omega, ?_⟩
  rcases h with ⟨hq, hz⟩ | ⟨z', hq, hz⟩
  · exact ⟨.inl hq, hz.le.trans (by omega)⟩
  · have h₃ : ((prefixRound encB hQ).enc z').length = 0 := rfl
    exact ⟨.inr hq, hz.le.trans (by omega)⟩

/-- The length of the saved frames is linear in the requested place. -/
theorem length_prefixProc_le {K : ℕ} {z : (prefixProc encB hQ).Z} {j : ℕ}
    (h : (prefixProc encB hQ).Saves K z (some j)) :
    ((prefixProc encB hQ).enc z).length ≤ 6 * j + 40 := by
  obtain ⟨i, -, hq, hlen⟩ := prefixProc_saves encB hQ h
  rcases hq with hnone | hsome
  · contradiction
  · exact (Option.some.inj hsome).symm ▸ hlen

end Cslib.StreamArithmetic
