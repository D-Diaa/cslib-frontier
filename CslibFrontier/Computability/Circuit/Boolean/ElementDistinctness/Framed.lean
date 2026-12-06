/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.ElementDistinctness.Framed
public import CslibFrontier.Computability.Complexity.Classes.ParityP
public import Cslib.Computability.Circuit.Full
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SpectralPorts
import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.NoPortsVolume
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import Mathlib.Tactic.Linarith

/-!
# Circuit lower bounds for the framed distinctness language

The framed distinctness language is an ordinary language of binary words in `P`, hence in
`ParityP`. Its equal-width instances contain the flat element-distinctness function as a
projection. The framing uses `m * (2 * k + 1)` input bits for `m` records of `k` bits, and the
projection costs at most two shared constant gates over the full binary Boolean basis.

This module transfers superlinear bounds for the flat function to the actual input lengths
`m * (4 * Nat.clog 2 m + 1)` of that one language. It then applies the native no-ports branch
of the argument for [OpenAI2026MatrixExponentNineFourths, Theorem 2.2]. The lower bound remains
conditional on the absence of ports. The unconditional finite-field volume theorem stays open
in #8448; the encoding does not establish its other branch. Bounds hold along the displayed
lengths, not at every sufficiently large raw input length.

## Main results

* `complexity_elementDistinctness_le_framed`: the two-gate projection bound.
* `eventually_framed_complexity_of_superlinear`: framing preserves superlinearity.
* `framed_mem_ParityP_and_superlinear_of_not_hasPorts`: the no-ports bound and uniform
  parity-counting membership for the same language.
-/

public section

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
    cases b <;> simp [K, constIndex, Circuit.eval_append, hF x, hT x, single]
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
