/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.AutomatonProc
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Automata for averages, maxima and minima

The automata read signed digits. Their digits are those of the approximations of
`Cslib.SignedDigitStream`, so they form a stream with the exact value.

## Main definitions

* `Cslib.StreamArithmetic.Dig`: signed digits.
* `Cslib.StreamArithmetic.avgAut`, `Cslib.StreamArithmetic.maxAut`,
  `Cslib.StreamArithmetic.minAut`: the automata.

## Main results

* `Cslib.StreamArithmetic.avgAut_spec`, `Cslib.StreamArithmetic.maxAut_spec`,
  `Cslib.StreamArithmetic.minAut_spec`: their values.
-/

public section

namespace Cslib.StreamArithmetic

open Cslib.SignedDigitStream

/-- Signed digits. -/
abbrev Dig : Type := {d : ℤ // d ∈ Set.Icc (-6 : ℤ) 6}

instance : Finite Dig := (Set.finite_Icc (-6 : ℤ) 6).to_subtype

/-- The digit of an integer, clipped. -/
@[expose] def toDig (d : ℤ) : Dig :=
  ⟨max (-6) (min 6 d), le_max_left _ _, max_le (by decide) (min_le_left _ _)⟩

theorem toDig_val {d : ℤ} (h : IsSignedDigit d) : (toDig d).val = d := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  simp only [toDig]
  omega

theorem isSignedStream_val (x : ℕ → Dig) : IsSignedStream fun j => (x j).val := fun j =>
  abs_le.2 (x j).property

/-- The clipped type of a signed digit preserves the value of the digits of a scaled
approximation. -/
theorem streamVal_toDig_diffDigit {z : ℝ} {N : ℕ → ℤ} (hz : |z| ≤ 1) (hN : IsScaledApprox z N) :
    (streamVal fun t => (toDig (diffDigit N t)).val) = z := by
  have h : (fun t => (toDig (diffDigit N t)).val) = diffDigit N :=
    funext fun t => toDig_val (diffDigit_isSignedStream hz hN t)
  rw [h, streamVal_diffDigit hz hN]

namespace DigitAutomaton

variable {n : ℕ} {D X : Type} (A : DigitAutomaton n D X)

/-- An automaton whose outputs are the residues of a scaled approximation. -/
theorem digit_eq_diffDigit {x : Fin n → ℕ → D} {z : ℝ} {N : ℕ → ℤ} (hz : |z| ≤ 1)
    (hN : IsScaledApprox z N) (h : ∀ s, A.out (A.state x (s + 5)) = N s % 16) (t : ℕ) :
    A.digit x t = diffDigit N t := by
  rw [← decodeDiffResidue_eq_diffDigit (q := 4) le_rfl hz hN t]
  rcases t with _ | t
  · simp only [digit, decodeDiffResidue, h]
    rfl
  · simp only [digit, decodeDiffResidue, h, Nat.add_sub_cancel]
    rfl

/-- The digits of such an automaton are a stream of the value. -/
theorem stream_spec {x : Fin n → ℕ → D} {z : ℝ} {N : ℕ → ℤ} (hz : |z| ≤ 1)
    (hN : IsScaledApprox z N) (h : ∀ s, A.out (A.state x (s + 5)) = N s % 16) :
    (∀ t, (toDig (A.digit x t)).val = A.digit x t) ∧ streamVal (A.digit x) = z := by
  have hd := funext (A.digit_eq_diffDigit hz hN h)
  refine ⟨fun t => toDig_val ?_, ?_⟩
  · rw [hd]; exact diffDigit_isSignedStream hz hN t
  · rw [hd]; exact streamVal_diffDigit hz hN

end DigitAutomaton

/-- The residue of the prefix through a place. -/
theorem cast_intPrefix_succ {M : ℕ} (x : ℕ → ℤ) (K : ℕ) :
    ((intPrefix x (K + 1) : ℤ) : ZMod M) =
      2 * ((intPrefix x K : ℤ) : ZMod M) + (x (K + 1) : ℤ) := by
  rw [intPrefix_succ]; push_cast; ring

/-- The automaton of averages. -/
@[expose] def avgAut : DigitAutomaton 2 Dig (ZMod 512 × ZMod 512) where
  init := (0, 0)
  step s d := (2 * s.1 + ((d 0).val : ℤ), 2 * s.2 + ((d 1).val : ℤ))
  out s := ((s.1 + s.2).val / 32 : ℕ)

theorem avgAut_state (x : Fin 2 → ℕ → Dig) (K : ℕ) : avgAut.state x (K + 1) =
    (((intPrefix (fun j => (x 0 j).val) K : ℤ) : ZMod 512),
      ((intPrefix (fun j => (x 1 j).val) K : ℤ) : ZMod 512)) := by
  induction K with
  | zero => simp [DigitAutomaton.state, avgAut, intPrefix_zero]
  | succ K ih =>
    rw [DigitAutomaton.state, ih, cast_intPrefix_succ, cast_intPrefix_succ]
    rfl

/-- **The average of two streams.** -/
theorem avgAut_spec (x : Fin 2 → ℕ → Dig) (hx : ∀ i, |streamVal fun j => (x i j).val| ≤ 1) :
    (∀ t, (toDig (avgAut.digit x t)).val = avgAut.digit x t) ∧ streamVal (avgAut.digit x) =
      ((streamVal fun j => (x 0 j).val) + streamVal fun j => (x 1 j).val) / 2 := by
  refine avgAut.stream_spec ?_ (pairAvgApprox_isScaledApprox (isSignedStream_val _)
    (isSignedStream_val _)) fun s => ?_
  · have h0 := abs_le.1 (hx 0)
    have h1 := abs_le.1 (hx 1)
    rw [abs_le]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · rw [show s + 5 = (s + 4) + 1 by omega, avgAut_state, pairAvgApprox]
    simp only [avgAut]
    rw [Int.natCast_ediv, ← Int.cast_add, ZMod.val_intCast]
    push_cast
    omega

/-- The states of the comparison of two streams. -/
abbrev Cmp : Type := {c : ℤ // c ∈ Set.Icc (-13 : ℤ) 13}

instance : Finite Cmp := (Set.finite_Icc (-13 : ℤ) 13).to_subtype

/-- The automaton that selects one of two streams by their comparison. -/
@[expose] def selAut (sel : ℤ → Bool) : DigitAutomaton 2 Dig (Cmp × ZMod 256 × ZMod 256) where
  init := (⟨0, by decide⟩, 0, 0)
  step := fun (current, first, second) d =>
    (⟨cmpStep current ((d 0).val - (d 1).val), cmpStep_mem_Icc _ _⟩,
      2 * first + ((d 0).val : ℤ), 2 * second + ((d 1).val : ℤ))
  out := fun (current, first, second) => ((if sel current then first else second).val / 16 : ℕ)

theorem selAut_state (sel : ℤ → Bool) (x : Fin 2 → ℕ → Dig) (K : ℕ) :
    ((selAut sel).state x (K + 1)).1.val =
      cmpPrefix (fun j => (x 0 j).val) (fun j => (x 1 j).val) K ∧
    ((selAut sel).state x (K + 1)).2 = (((intPrefix (fun j => (x 0 j).val) K : ℤ) : ZMod 256),
      ((intPrefix (fun j => (x 1 j).val) K : ℤ) : ZMod 256)) := by
  induction K with
  | zero => simp [DigitAutomaton.state, selAut, intPrefix_zero, cmpPrefix]
  | succ K ih =>
    rw [DigitAutomaton.state, cast_intPrefix_succ, cast_intPrefix_succ, cmpPrefix, ← ih.1]
    refine ⟨rfl, ?_⟩
    simp only [selAut] at ih ⊢
    have hfirst := congrArg Prod.fst ih.2
    have hsecond := congrArg Prod.snd ih.2
    dsimp only at hfirst hsecond
    rw [hfirst, hsecond]

theorem selAut_out (sel : ℤ → Bool) (x : Fin 2 → ℕ → Dig) (K : ℕ) :
    (selAut sel).out ((selAut sel).state x (K + 1)) =
      (if sel (cmpPrefix (fun j => (x 0 j).val) (fun j => (x 1 j).val) K) then
        intPrefix (fun j => (x 0 j).val) K else intPrefix (fun j => (x 1 j).val) K) / 16 % 16 := by
  obtain ⟨h₁, h₂⟩ := selAut_state sel x K
  rw [show (selAut sel).out ((selAut sel).state x (K + 1)) =
    ((if sel ((selAut sel).state x (K + 1)).1.val then ((selAut sel).state x (K + 1)).2.1 else
      ((selAut sel).state x (K + 1)).2.2).val / 16 : ℕ) from rfl, h₁, h₂]
  split_ifs <;> rw [Int.natCast_ediv, ZMod.val_intCast] <;> push_cast <;> omega

/-- The automaton of maxima. -/
@[expose] def maxAut : DigitAutomaton 2 Dig (Cmp × ZMod 256 × ZMod 256) :=
  selAut fun c => decide (0 ≤ c)

/-- The automaton of minima. -/
@[expose] def minAut : DigitAutomaton 2 Dig (Cmp × ZMod 256 × ZMod 256) :=
  selAut fun c => decide (c ≤ 0)

/-- **The maximum of two streams.** -/
theorem maxAut_spec (x : Fin 2 → ℕ → Dig) (hx : ∀ i, |streamVal fun j => (x i j).val| ≤ 1) :
    (∀ t, (toDig (maxAut.digit x t)).val = maxAut.digit x t) ∧ streamVal (maxAut.digit x) =
      max (streamVal fun j => (x 0 j).val) (streamVal fun j => (x 1 j).val) := by
  refine maxAut.stream_spec (abs_max_le_max_abs_abs.trans (max_le (hx 0) (hx 1)))
    (maxApprox_isScaledApprox (isSignedStream_val _) (isSignedStream_val _)) fun s => ?_
  rw [maxAut, show s + 5 = (s + 4) + 1 by omega, selAut_out, maxApprox]
  simp only [decide_eq_true_eq]

/-- **The minimum of two streams.** -/
theorem minAut_spec (x : Fin 2 → ℕ → Dig) (hx : ∀ i, |streamVal fun j => (x i j).val| ≤ 1) :
    (∀ t, (toDig (minAut.digit x t)).val = minAut.digit x t) ∧ streamVal (minAut.digit x) =
      min (streamVal fun j => (x 0 j).val) (streamVal fun j => (x 1 j).val) := by
  refine minAut.stream_spec (abs_min_le_max_abs_abs.trans (max_le (hx 0) (hx 1)))
    (minApprox_isScaledApprox (isSignedStream_val _) (isSignedStream_val _)) fun s => ?_
  rw [minAut, show s + 5 = (s + 4) + 1 by omega, selAut_out, minApprox]
  simp only [decide_eq_true_eq]

end Cslib.StreamArithmetic
