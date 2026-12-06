/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P.WordRAM
public import CslibFrontier.Algorithms.WordRAM.ElementDistinctness
public import CslibFrontier.Computability.Complexity.Classes.ParityP
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import Cslib.Computability.Circuit.Full
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.NoPortsVolume
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import Mathlib.Tactic.Linarith

/-!
# Element-distinctness languages in `P` and a conditional circuit bound

The instances are lists of naturals whose entries are below their length, encoded as framed lists
of binary naturals. Membership in `P` follows from the linear-time word-RAM decider
`Cslib.Algorithms.WordRAM.ElementDistinctness.decider`
(`Cslib.Algorithms.WordRAM.ElementDistinctness.uniformLinearTime_nodup`) through the simulation of
the word RAM by multi-tape Turing machines (`Cslib.WordRAM.UniformPolynomialTime.mem_P`). No
Turing machine specific to this problem is constructed: the instance's word list is its own
underlying list, and its size is its length.

The decider uses a table of flags indexed by the entries, which is why the entries are bounded by
the length [Cormen et al., Section 11.1][CLRS2009].

The ordinary binary language `Cslib.Complexity.ElementDistinctness.framedLanguage` instead
allows records of arbitrary lengths and values. Each payload bit is preceded by `true`, and
`false` terminates a record. The total parser closes incomplete final frames. The certified
frame parser and duplicate-erasure algorithm prove membership in `P` on all binary words.

Framing `m` records of `k` bits uses exactly `m * (2 * k + 1)` bits and is a projection of
flat element distinctness, costing at most two shared constant gates. Hence a superlinear
flat circuit bound transfers to this one language at lengths `m * (4 * Nat.clog 2 m + 1)`.
The final theorem applies the native no-ports branch of the argument for
[OpenAI2026MatrixExponentNineFourths, Theorem 2.2]. It is conditional on the absence of ports;
the unconditional source result remains open in #8448. The bound is along the displayed
lengths, not at every sufficiently large raw input length.

## Main definitions

* `Cslib.Algorithms.WordRAM.ElementDistinctness.inputEncoding`: framed lists of binary naturals.
* `Cslib.Complexity.ElementDistinctness.framedLanguage`: binary words with distinct framed records.
* `Cslib.Complexity.ElementDistinctness.encodeBlocks`: framing consecutive equal-width blocks.

## Main results

* `Cslib.Algorithms.WordRAM.ElementDistinctness.nodup_mem_P`: bounded-natural-list
  membership in `P`.
* `Cslib.Complexity.ElementDistinctness.framedLanguage_mem_P`: binary-language membership in `P`.
* `Cslib.Complexity.ElementDistinctness.exists_encodeBlocks_projection`: framing is a projection.
* `Cslib.Circuits.Boolean.ElementDistinctness.complexity_elementDistinctness_le_framed`:
  the two-gate circuit reduction.
* `Cslib.Circuits.Boolean.ElementDistinctness.framed_mem_ParityP_and_superlinear_of_not_hasPorts`:
  parity-class membership and the conditional no-ports bound for one language.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to
  Algorithms*][CLRS2009]
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ElementDistinctness

open Cslib.WordRAM Turing.MultiTapeTM

/-- Instances as framed lists of binary naturals. -/
def inputEncoding : Input ↪ List Bool :=
  (Function.Embedding.subtype _).trans (encList encNat)

/-- **Element distinctness is in `P`**, for lists of naturals whose entries are below their
length. The decider is the word-RAM program `decider`, simulated by a multi-tape machine. -/
theorem nodup_mem_P : {l : Input | l.val.Nodup} ∈ Cslib.Complexity.P inputEncoding :=
  uniformLinearTime_nodup.polynomialTime.mem_P checkedOp_polyTime
    (PolyBounded.self.mono fun l => length_le_length_encList encNat l.val) (.of_eq fun _ => rfl)

end Cslib.Algorithms.WordRAM.ElementDistinctness

namespace Cslib.Complexity.ElementDistinctness

open Turing.MultiTapeTM Circuits.Boolean

/-- Binary words whose records under the standard total frame parser are pairwise distinct.
An incomplete final frame is closed, as in `Turing.MultiTapeTM.frames`. -/
def framedLanguage : Language Bool := {word | (frames word).Nodup}

/-- Framed element distinctness is in `P` on raw input bits. The decider parses its input and
uses the certified duplicate-erasure algorithm; no record-count or value restriction is imposed. -/
theorem framedLanguage_mem_P : framedLanguage ∈ P encBits :=
  ⟨fun word => decide (frames word).Nodup,
    ComputableInPolyTime.decide_nodup_bits computableInPolyTime_frames,
    fun word => by
      change (frames word).Nodup ↔ decide (frames word).Nodup = true
      exact decide_eq_true_iff.symm⟩

/-- Encode consecutive `k`-bit blocks in index order: each bit has a preceding `true`, and
each block ends with `false`. -/
def encodeBlocks {m k : ℕ} (x : BitString (m * k)) : List Bool :=
  encList encBits (List.ofFn fun i : Fin m => List.ofFn (BitString.block x i))

/-- Framing `m` records of `k` bits adds one marker per bit and one terminator per record. -/
@[simp] theorem length_encodeBlocks {m k : ℕ} (x : BitString (m * k)) :
    (encodeBlocks x).length = m * (2 * k + 1) := by
  simp [encodeBlocks, length_encList, List.map_ofFn, List.sum_ofFn]

/-- The framed language agrees with the existing circuit function on every equal-width list,
including empty lists and zero-width records. -/
theorem encodeBlocks_mem_framedLanguage_iff {m k : ℕ} (x : BitString (m * k)) :
    encodeBlocks x ∈ framedLanguage ↔ elementDistinctness m k x = true := by
  change (frames (encodeBlocks x)).Nodup ↔ elementDistinctness m k x = true
  simp only [encodeBlocks, frames_encList, List.map_ofFn, Function.comp_def, encBits_apply,
    List.nodup_ofFn, elementDistinctness, decide_eq_true_eq]
  exact Function.Injective.of_comp_iff List.ofFn_injective _

private def projectionList (m k : ℕ) : List (Fin (m * k) ⊕ Bool) :=
  (List.ofFn fun i : Fin m =>
    (List.ofFn fun j : Fin k =>
      [Sum.inr true, Sum.inl (finProdFinEquiv (i, j))]).flatten ++ [Sum.inr false]).flatten

private theorem map_projectionList {m k : ℕ} (x : BitString (m * k)) :
    (projectionList m k).map (Sum.elim x id) = encodeBlocks x := by
  simp [projectionList, encodeBlocks, encList, delimit_eq, List.map_flatMap,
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

namespace Cslib.Circuits.Boolean.ElementDistinctness

open Filter
open Complexity.ElementDistinctness (framedLanguage encodeBlocks)

/-- The fixed-width flat distinctness function is a projection of one slice of the framed
language. The only extra gates are the two shared Boolean constants. -/
theorem complexity_elementDistinctness_le_framed (m k : ℕ) :
    complexity (fullInterpretation (k := 2)) (single (elementDistinctness m k)) ≤
      complexity (fullInterpretation (k := 2))
        (single (framedLanguage.slice (m * (2 * k + 1)))) + 2 := by
  obtain ⟨ρ, hρ⟩ := Complexity.ElementDistinctness.exists_encodeBlocks_projection m k
  obtain ⟨F, hF, sF⟩ :=
    (Synthesis.full_const (k := 2) (s := inputs (m * k)) false).exists_circuit
  obtain ⟨T, hT, sT⟩ :=
    (Synthesis.full_const (k := 2) (s := inputs (m * k)) true).exists_circuit
  let K := F.append T
  have hK (x : BitString (m * k)) (b : Bool) : K.eval fullInterpretation x (constIndex b) = b := by
    simp only [K, Circuit.eval_append, hF x, hT x]
    cases b <;> rfl
  have hcost : complexity (fullInterpretation (k := 2)) (substitute ρ) ≤ 2 := by
    apply (complexity_le_of_computes (projectionCircuit K ρ)
      (eval_projectionCircuit K ρ hK)).trans
    simpa only [size_projectionCircuit, K, Circuit.size_append] using Nat.add_le_add sF sT
  have hslice : (fun x => framedLanguage.slice (m * (2 * k + 1)) (substitute ρ x)) =
      elementDistinctness m k := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff,
      show List.ofFn (substitute ρ x) = encodeBlocks x from hρ x]
    exact Complexity.ElementDistinctness.encodeBlocks_mem_framedLanguage_iff x
  have h := complexity_comp_le (I := fullInterpretation (k := 2))
    (substitute ρ) (single (framedLanguage.slice (m * (2 * k + 1))))
  change complexity (fullInterpretation (k := 2))
    (single (fun x => framedLanguage.slice (m * (2 * k + 1)) (substitute ρ x))) ≤ _ at h
  rw [hslice] at h
  omega

/-- If flat distinctness at width `2 * Nat.clog 2 m` beats every linear gate budget, its framed
language beats every linear budget at the corresponding raw input lengths. Framing at most
triples the length for `m > 1`; its constant gate overhead is absorbed by superlinearity. -/
theorem eventually_framed_complexity_of_superlinear
    (hflat : ∀ A : ℝ, ∀ᶠ m : ℕ in atTop,
      A * (m * (2 * Nat.clog 2 m) : ℕ) <
        complexity (fullInterpretation (k := 2))
          (single (elementDistinctness m (2 * Nat.clog 2 m))))
    (A : ℝ) :
    ∀ᶠ m : ℕ in atTop, A * (m * (2 * (2 * Nat.clog 2 m) + 1) : ℕ) <
      complexity (fullInterpretation (k := 2))
        (single (framedLanguage.slice (m * (2 * (2 * Nat.clog 2 m) + 1)))) := by
  filter_upwards [hflat (3 * max A 0 + 2), eventually_gt_atTop 1] with m hm hm1
  let k := 2 * Nat.clog 2 m
  let N := m * k
  let L := m * (2 * k + 1)
  let S := complexity (fullInterpretation (k := 2)) (single (elementDistinctness m k))
  let T := complexity (fullInterpretation (k := 2)) (single (framedLanguage.slice L))
  have hk : 0 < k := Nat.mul_pos (by decide) (Nat.clog_pos (by decide) hm1)
  have hN : 0 < N := Nat.mul_pos (by omega) hk
  have hlength : L ≤ 3 * N := by
    have h := Nat.mul_le_mul_left m (show 2 * k + 1 ≤ 3 * k by omega)
    dsimp [L, N]
    nlinarith
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN
  have hlength' : (L : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hlength
  have hred : (S : ℝ) ≤ T + 2 := by
    exact_mod_cast complexity_elementDistinctness_le_framed m k
  have hA := mul_le_mul_of_nonneg_right (le_max_left A 0) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  have hscaled := mul_le_mul_of_nonneg_left hlength' (le_max_right A 0)
  change (3 * max A 0 + 2) * (N : ℝ) < S at hm
  change A * (L : ℝ) < T
  nlinarith

/-- Conditional no-ports endpoint: framed distinctness is in `ParityP`, and, if the field has
no ports, its full-binary-basis circuit complexity beats every linear budget along the framed
input lengths. The hypothesis is a branch of the source proof, not an assumption of the
published unconditional lower bound; its complementary branch remains open in #8448. -/
theorem framed_mem_ParityP_and_superlinear_of_not_hasPorts (K : Type) [Field K]
    (hno : ¬PartyTensor.HasPorts K) :
    framedLanguage ∈ Complexity.ParityP Turing.MultiTapeTM.encBits ∧
      ∀ A : ℝ, ∀ᶠ m : ℕ in atTop,
        A * (m * (2 * (2 * Nat.clog 2 m) + 1) : ℕ) <
          complexity (fullInterpretation (k := 2))
            (single (framedLanguage.slice (m * (2 * (2 * Nat.clog 2 m) + 1)))) := by
  refine ⟨Complexity.P_subset_ParityP Complexity.ElementDistinctness.framedLanguage_mem_P,
    eventually_framed_complexity_of_superlinear ?_⟩
  exact eventually_gt_mul_of_log_power (ε := 1 / 4) (c := 1 / 128)
    (by norm_num) (by norm_num) (eventually_complexity_of_not_hasPorts K hno (by norm_num))

end Cslib.Circuits.Boolean.ElementDistinctness
