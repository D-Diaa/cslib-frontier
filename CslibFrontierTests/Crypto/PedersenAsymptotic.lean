/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Asymptotic

/-!
# Checked instances for asymptotic Pedersen VSS binding

Unconditional non-vacuity and negative boundary tests for
`CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Pedersen.Asymptotic` over the order-11
Schnorr subgroup `Cslib.Crypto.schnorrGroups` (`p = 23`, `q = 11`, `g = 2`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen

/-! ### Non-vacuity witness on `schnorrGroups` (`p = 23`, `q = 11`, `g = 2`, `β = 3`) -/

example :
    ∃ (d : schnorrGroups.Desc) (params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5))
      (e : Equivocation (ZMod (schnorrGroups.order d)) (schnorrGroups.Carrier d) (Fin 5)
        params.threshold),
      e.Valid params (schnorrGroups.generator d)
        ((3 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d) ∧
      (encodeEquivocation schnorrGroups d params e).Valid schnorrGroups d params.threshold
        ((3 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d) ∧
      IsPPTOn schnorrGroups.encDiscreteLogInput encBits
        (fun input =>
          vssToDLWord schnorrGroups
            (fun _ _ => pure { commitments := [], first := [], second := [] })
            input.1 input.2) ∧
      (∀ (setup : ℕ → PMF schnorrGroups.Desc) (n : ℕ),
        Game.succProbability
          (bindingGame schnorrGroups setup (fun _ => params.threshold)
            (fun _ _ => pure { commitments := [], first := [], second := [] }) n) ≤
        Game.succProbability
          (schnorrGroups.discreteLogGame setup
            (vssToDLWord schnorrGroups
              (fun _ _ => pure { commitments := [], first := [], second := [] })) n)) := by
  let d : schnorrGroups.Desc := ⟨(23, 11, 2), {
    prime_modulus := by decide
    prime_order := by decide
    one_lt_generator := by decide
    generator_lt := by decide
    generator_pow := by decide
  }⟩
  let params11 : Shamir.Params (ZMod 11) (Fin 5) := {
    threshold := 2
    threshold_lt_card := by decide
    point := fun i => ((i.val + 1 : ℕ) : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)
    point_nonzero := by
      intro i
      fin_cases i <;> decide
  }
  let params : Shamir.Params (ZMod (schnorrGroups.order d)) (Fin 5) := params11
  let e : Equivocation (ZMod (schnorrGroups.order d)) (schnorrGroups.Carrier d) (Fin 5)
      params.threshold := equivocation params (3 : ZMod (schnorrGroups.order d))
  have hβ : (3 : ZMod (schnorrGroups.order d)) ≠ 0 := by
    change (3 : ZMod 11) ≠ 0
    decide
  have hvalid : e.Valid params (schnorrGroups.generator d)
      ((3 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d) :=
    equivocation_valid params (schnorrGroups.generator d) hβ
  have hconst : IsPPTOn schnorrGroups.encDiscreteLogInput encWordEquivocation
      (fun _ => pure ({ commitments := [], first := [], second := [] } : WordEquivocation)) :=
    (ComputableInPolyTime.const _).isPPTOn
  exact ⟨d, params, e, hvalid, encodeEquivocation_valid schnorrGroups d params hvalid,
    isPPTOn_vssToDLWord schnorrGroups hconst,
    fun setup n => succProbability_bindingGame_le_discreteLogGame schnorrGroups setup _ _ n⟩

/-! ### Negative boundary test: duplicate node mod `q` fails `WordEquivocation.Valid` -/

example :
    ∃ (d : schnorrGroups.Desc) (e : WordEquivocation),
      e.first.length = 2 ∧ e.second.length = 2 ∧
      ¬ e.Valid schnorrGroups d 1 (schnorrGroups.generator d) := by
  let d : schnorrGroups.Desc := ⟨(23, 11, 2), {
    prime_modulus := by decide
    prime_order := by decide
    one_lt_generator := by decide
    generator_lt := by decide
    generator_pow := by decide
  }⟩
  let sDup : WordShare := { node := 1, value := 0, blinding := 0 }
  let sCong : WordShare := { node := 12, value := 0, blinding := 0 }
  let e : WordEquivocation := {
    commitments := List.ofFn fun (_ : Fin 2) => schnorrGroups.encode d 0
    first := [sDup, sCong]
    second := [sDup, sCong]
  }
  refine ⟨d, e, rfl, rfl, fun h => ?_⟩
  rcases h.1 with ⟨_, _, ⟨_, hnodup, _⟩, _⟩
  simp only [e, sDup, sCong, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton]
    at hnodup
  exact hnodup.1 (by change (1 : ZMod 11) = (12 : ZMod 11); decide)

/-! ### Zero-node boundary witness: node `0` is admitted by `wordOpeningVerifies` -/

example :
    ∃ (d : schnorrGroups.Desc),
      wordOpeningVerifies schnorrGroups d 1 (schnorrGroups.generator d) (fun _ => 0)
        [{ node := 0, value := 0, blinding := 0 }, { node := 1, value := 0, blinding := 0 }] := by
  let d : schnorrGroups.Desc := ⟨(23, 11, 2), {
    prime_modulus := by decide
    prime_order := by decide
    one_lt_generator := by decide
    generator_lt := by decide
    generator_pow := by decide
  }⟩
  refine ⟨d, by decide, ?_, ?_⟩
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true]
    change (0 : ZMod 11) ≠ (1 : ZMod 11)
    decide
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [Shamir.Feldman.evalCommit]
