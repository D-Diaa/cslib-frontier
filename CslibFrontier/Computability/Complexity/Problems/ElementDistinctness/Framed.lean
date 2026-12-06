/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.OfFnGetD

/-!
# Element distinctness as a language of framed binary records

`framedLanguage` parses a binary word into records with the standard list framing and accepts
when those records are distinct. Each payload bit `b` is written as `true, b`, and `false`
terminates a record. On an incomplete final frame, the total parser `frames` closes that frame.
This convention defines a language on every binary word, including malformed encodings.

The language is in `P`, with no bound on the number or lengths of its records. Encoding `m`
records of `k` bits uses exactly `m * (2 * k + 1)` bits. On these encodings membership is the
existing Boolean function `elementDistinctness m k`; the encoding is a projection using only
input bits and the two Boolean constants. These facts let a circuit lower bound for fixed-width
element distinctness transfer to one language, while accounting for the framing overhead.

## Main definitions

* `Cslib.Complexity.ElementDistinctness.framedLanguage`: binary words whose parsed records are
  distinct.
* `Cslib.Complexity.ElementDistinctness.encodeBlocks`: the standard framing of the consecutive
  equal-width blocks of a bit string.

## Main results

* `Cslib.Complexity.ElementDistinctness.framedLanguage_mem_P`: a uniform polynomial-time decider.
* `Cslib.Complexity.ElementDistinctness.encodeBlocks_mem_framedLanguage_iff`: agreement with the
  Boolean circuit function.
* `Cslib.Complexity.ElementDistinctness.exists_encodeBlocks_projection`: framing only inserts
  constants and copies input bits.
-/

public section

namespace Cslib.Complexity.ElementDistinctness

open Turing.MultiTapeTM Circuits.Boolean

/-- Binary words whose records under the standard total frame parser are pairwise distinct.
An incomplete final frame is closed, as in `Turing.MultiTapeTM.frames`. -/
@[expose] def framedLanguage : Set (List Bool) := {word | (frames word).Nodup}

/-- Framed element distinctness is in `P` on raw input bits. The decider parses its input and
uses the certified duplicate-erasure algorithm; no record-count or value restriction is imposed. -/
theorem framedLanguage_mem_P : framedLanguage ∈ P encBits :=
  ⟨fun word => decide (frames word).Nodup,
    ComputableInPolyTime.decide_nodup_bits computableInPolyTime_frames,
    fun _ => decide_eq_true_iff.symm⟩

/-- Encode consecutive `k`-bit blocks in index order: each bit has a preceding `true`, and
each block ends with `false`. -/
@[expose] def encodeBlocks {m k : ℕ} (x : BitString (m * k)) : List Bool :=
  encList encBits (List.ofFn fun i : Fin m => List.ofFn (BitString.block x i))

/-- Framing `m` records of `k` bits adds one marker per bit and one terminator per record. -/
@[simp] theorem length_encodeBlocks {m k : ℕ} (x : BitString (m * k)) :
    (encodeBlocks x).length = m * (2 * k + 1) := by
  simp [encodeBlocks, length_encList, List.map_ofFn, List.sum_ofFn]

/-- The framed language agrees with the existing circuit function on every equal-width list,
including empty lists and zero-width records. -/
theorem encodeBlocks_mem_framedLanguage_iff {m k : ℕ} (x : BitString (m * k)) :
    encodeBlocks x ∈ framedLanguage ↔ elementDistinctness m k x = true := by
  simp only [framedLanguage, Set.mem_setOf_eq, encodeBlocks, frames_encList, List.map_ofFn,
    Function.comp_def, encBits_apply, List.nodup_ofFn, elementDistinctness, decide_eq_true_eq]
  exact Function.Injective.of_comp_iff List.ofFn_injective _

private def projectionList (m k : ℕ) : List (Fin (m * k) ⊕ Bool) :=
  (List.ofFn fun i : Fin m =>
    (List.ofFn fun j : Fin k =>
      [Sum.inr true, Sum.inl (finProdFinEquiv (i, j))]).flatten ++ [Sum.inr false]).flatten

private theorem map_projectionList {m k : ℕ} (x : BitString (m * k)) :
    (projectionList m k).map (Sum.elim x id) = encodeBlocks x := by
  simp [projectionList, encodeBlocks, encList, delimit_eq, List.map_flatten,
    List.ofFn_eq_map, List.flatten_eq_flatMap, List.flatMap_map, Function.comp_def]

/-- The fixed-width framing map is a projection: every encoded coordinate is a Boolean constant
or an input coordinate. Its output length includes all markers and record terminators. -/
theorem exists_encodeBlocks_projection (m k : ℕ) :
    ∃ ρ : Fin (m * (2 * k + 1)) → Fin (m * k) ⊕ Bool,
      ∀ x : BitString (m * k), List.ofFn (fun i => (ρ i).elim x id) = encodeBlocks x := by
  have hl : (projectionList m k).length = m * (2 * k + 1) := by
    have h := congrArg List.length (map_projectionList (m := m) (k := k) (fun _ => false))
    simpa only [List.length_map, length_encodeBlocks] using h
  refine ⟨fun i => (projectionList m k).getD i (.inr false), fun x => ?_⟩
  rw [List.ofFn_getD_eq_map_of_length (Sum.elim x id) (.inr false) hl]
  exact map_projectionList x

end Cslib.Complexity.ElementDistinctness
