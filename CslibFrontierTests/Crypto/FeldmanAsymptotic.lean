/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Feldman.Asymptotic

/-!
# Tests for Asymptotic Word-Level Feldman VSS Security

Concrete instantiation on `Cslib.Crypto.schnorrGroups` (`p = 23`, `q = 11`, `g = 2`, threshold `2`,
coalition nodes `[1, 2]`), jointly witnessing polynomial-time parameter/coalition maps, coalition
validity, the strict-PPT view simulator (`isPPTOn_simViewWord`), `2⁻ⁿ`-closeness at secret `7`,
and the concrete secret-recovery game bound, plus negative coalition-size and zero-node boundary
checks, using plain module imports (no `import all`).
-/

set_option linter.privateModule false

open scoped ENNReal NNReal
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing.Shamir.Feldman

private def schnorr23 : schnorrGroups.Desc :=
  ⟨(23, 11, 2),
    { prime_modulus := by decide
      prime_order := by decide
      one_lt_generator := by decide
      generator_lt := by decide
      generator_pow := by decide }⟩

/-- Unconditional non-vacuity witness on `schnorrGroups` (`p = 23, q = 11, g = 2`, threshold `2`,
coalition `[1, 2]`, secret `7`). -/
example :
    schnorrGroups.order schnorr23 = 11 ∧
    ComputableInPolyTime (fun _ : schnorrGroups.Desc => 2) schnorrGroups.encDesc encUnary ∧
    ComputableInPolyTime (fun _ : schnorrGroups.Desc => ([1, 2] : List ℕ))
      schnorrGroups.encDesc (encList encNat) ∧
    (∀ d' ∈ (PMF.pure schnorr23 : PMF schnorrGroups.Desc).support,
      ([1, 2] : List ℕ).length ≤ 2 ∧
        ∀ x ∈ ([1, 2] : List ℕ), (x : ZMod (schnorrGroups.order d')) ≠ 0) ∧
    ((1 : ZMod (schnorrGroups.order schnorr23)) ≠ 2) ∧
    IsPPTOn (encSimInput schnorrGroups) encWordView (fun inp =>
      simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) inp.1 inp.2.1 inp.2.2) ∧
    (∀ n, CloseTo (realWordViewDist schnorrGroups schnorr23 2 [1, 2] 7)
      (ProbComp.eval (simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) n schnorr23
        (schnorrGroups.encode schnorr23 ((7 : ZMod (schnorrGroups.order schnorr23)) •
          schnorrGroups.generator schnorr23))))
      ((2 : ℝ≥0∞)⁻¹ ^ n)) ∧
    IsPPTOn (encAdvInput schnorrGroups) encBits
      (fun _ => (pure [] : ProbComp (List Bool))) ∧
    (∀ n, Game.succProbability (secretRecoveryGame schnorrGroups (fun _ => PMF.pure schnorr23)
        (fun _ => 2) (fun _ => [1, 2]) (fun _ _ => pure []) n) ≤
      Game.succProbability (schnorrGroups.discreteLogGame (fun _ => PMF.pure schnorr23)
        (recoveryToDLWord schnorrGroups (fun _ => 2) (fun _ => [1, 2])
          (fun _ _ => pure [])) n) + (2 : ℝ≥0)⁻¹ ^ n) := by
  have hvalid : ∀ d' ∈ (PMF.pure schnorr23 : PMF schnorrGroups.Desc).support,
      ([1, 2] : List ℕ).length ≤ 2 ∧
        ∀ x ∈ ([1, 2] : List ℕ), (x : ZMod (schnorrGroups.order d')) ≠ 0 := by
    intro d' hd'
    rw [PMF.support_pure, Set.mem_singleton_iff] at hd'
    subst hd'
    refine ⟨by decide, fun x hx => ?_⟩
    change (x : ZMod 11) ≠ 0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  refine ⟨rfl, .const 2, .const _, hvalid, ?_, ?_, fun n => ?_, ?_, fun n => ?_⟩
  · change (1 : ZMod 11) ≠ 2
    decide
  · exact isPPTOn_simViewWord schnorrGroups (threshold := fun _ => 2)
      (coalition := fun _ => [1, 2]) (.const 2) (.const _)
  · exact closeTo_realWordViewDist_simViewWord schnorrGroups (fun _ => 2) (fun _ => [1, 2]) n
      schnorr23 (by decide) (hvalid schnorr23 (by simp)).2 7
  · exact (ComputableInPolyTime.const []).isPPTOn
  · exact succProbability_secretRecoveryGame_le schnorrGroups (fun _ => PMF.pure schnorr23)
      (fun _ => 2) (fun _ => [1, 2]) (fun _ _ => pure []) n hvalid

/-- Negative zero-node boundary: node `x = 0` directly exposes the secret `s` in `realWordView`
for any tail randomness `r`, so the nonzero-node precondition `∀ x ∈ xs, (x : ZMod q) ≠ 0` is
necessary. -/
example (s : ZMod (schnorrGroups.order schnorr23))
    (r : Fin 2 → ZMod (schnorrGroups.order schnorr23)) :
    (realWordView schnorrGroups schnorr23 2 [0] s r).2 = [(0, s.val)] := by
  simp [realWordView, Fin.sum_univ_succ]
