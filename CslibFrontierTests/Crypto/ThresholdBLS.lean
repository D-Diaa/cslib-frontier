/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Threshold.BLS
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontierTests.Crypto.Pairing
import Mathlib.Data.Fin.VecNotation

/-!
# Checked instances for threshold BLS signatures

Concrete non-vacuity and negative authorized-coalition forgery witnesses for
`CslibFrontier.Crypto.Protocols.Threshold.BLS` over `CslibFrontierTests.Crypto.Pairing.primePairing`
at `p = 11`, `Party = Fin 5`, threshold `t = 2`, using plain module imports (no `import all`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.BLS
open CslibFrontierTests.Crypto.Pairing

/-- Non-vacuity witness on `primePairing` over `ZMod 11` (`Party = Fin 5`, `t = 2`, points
`1, 2, 3, 4, 5`, authorized coalitions `S₁ = {0, 1, 2}` and `S₂ = {2, 3, 4}`, corrupt coalition
`I = {0, 1}`): exercises `verifyPartial_honest`, `aggregateSig_honest`,
`aggregateSig_eq_of_verifyPartial`, `aggregateSig_eq_of_verifyPartial_two`,
`simPartialSig_eq_partialSign`, `threshBLSEufCmaGame_eq_single`, and
`succProbability_threshBLSEufCmaGame_le_coCdh`. -/
example :
    ∃ (d : primePairing.G₀.Desc),
      letI : Fact (primePairing.G₀.order d).Prime := ⟨primePairing.G₀.prime_order d⟩
      ∃ (params : Shamir.Params (ZMod (primePairing.G₀.order d)) (Fin 5))
        (r : Shamir.Randomness params)
        (s : ZMod (primePairing.G₀.order d))
        (h : primePairing.G₀.Carrier d)
        (S₁ S₂ I : Finset (Fin 5))
        (hI : I.card ≤ params.threshold),
      primePairing.G₀.order d = 11 ∧
      (∀ i : Fin 5,
        verifyPartial (primePairing.pair d) (primePairing.G₁.generator d)
          (Shamir.Feldman.evalCommit
            (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s) (params.point i))
          h (partialSign (Shamir.share params r s i) h)) ∧
      aggregateSig params S₁ (fun i : S₁ => partialSign (Shamir.share params r s i.val) h) =
        s • h ∧
      aggregateSig params S₂ (fun i : S₂ => partialSign (Shamir.share params r s i.val) h) =
        s • h ∧
      (∀ i : Fin 5,
        simPartialSig params I h (s • h) (fun l : I => Shamir.share params r s l.val) i =
          partialSign (Shamir.share params r s i) h) ∧
      (∀ [Fintype (primePairing.G₀.Carrier d)]
          (A : ThreshBLSForger primePairing d params I),
        threshBLSEufCmaGame primePairing d params I A =
          ROMSignature.eufCmaGame (primePairing.blsTypedROMScheme d)
            (threshToSingleBLSForger primePairing d params I hI A)) := by
  let d : primePairing.G₀.Desc := ⟨11, by decide⟩
  have hnz11 : ∀ i : Fin 5, (i.val + 1 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let params : Shamir.Params (ZMod (primePairing.G₀.order d)) (Fin 5) :=
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => (i.val + 1 : ZMod 11)
      point_injective := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | cases hij
      point_nonzero := hnz11 }
  let r : Shamir.Randomness params := ![(3 : ZMod 11), (5 : ZMod 11)]
  let s : ZMod (primePairing.G₀.order d) := (7 : ZMod 11)
  let h : primePairing.G₀.Carrier d := (4 : ZMod 11)
  let S₁ : Finset (Fin 5) := {0, 1, 2}
  let S₂ : Finset (Fin 5) := {2, 3, 4}
  let I : Finset (Fin 5) := {0, 1}
  have hS₁ : Shamir.authorized params S₁ := by
    change 2 + 1 ≤ ({0, 1, 2} : Finset (Fin 5)).card; decide
  have hS₂ : Shamir.authorized params S₂ := by
    change 2 + 1 ≤ ({2, 3, 4} : Finset (Fin 5)).card; decide
  have hI : I.card ≤ params.threshold := by
    change ({0, 1} : Finset (Fin 5)).card ≤ 2; decide
  have hIge : params.threshold ≤ I.card := by
    change 2 ≤ ({0, 1} : Finset (Fin 5)).card; decide
  have hnd : ∀ σ : primePairing.G₀.Carrier d,
      primePairing.pair d σ (primePairing.G₁.generator d) = 0 → σ = 0 := fun σ h0 =>
    primePairing.pair_right_generator_injective d
      (by dsimp only; rw [h0, map_zero, LinearMap.zero_apply])
  have hhonest : ∀ i : Fin 5,
      verifyPartial (primePairing.pair d) (primePairing.G₁.generator d)
        (Shamir.Feldman.evalCommit
          (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s) (params.point i))
        h (partialSign (Shamir.share params r s i) h) :=
    fun i => verifyPartial_honest (primePairing.pair d) (primePairing.G₁.generator d) params r s i h
  have h1 := aggregateSig_eq_of_verifyPartial hnd params
    (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s)
    (Shamir.Feldman.commit_zero ..) hS₁ h _ (fun i => hhonest i.val)
  have h12 := aggregateSig_eq_of_verifyPartial_two hnd params
    (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s)
    hS₁ hS₂ h _ _ (fun i => hhonest i.val) (fun i => hhonest i.val)
  exact ⟨d, params, r, s, h, S₁, S₂, I, hI, rfl, hhonest, h1, h12.symm.trans h1,
    fun i => simPartialSig_eq_partialSign params hIge h r s i,
    fun A => threshBLSEufCmaGame_eq_single primePairing d params I hI A⟩

/-- Negative boundary witness: when `|I| = t + 1` (authorized coalition `{0, 1, 2}` for `t = 2`),
the adversary aggregates its own secret shares on an unqueried message `[]` with `0` partial-
signing queries and achieves `Game.succProbability (threshBLSEufCmaGame ...) = 1`. -/
example :
    ∃ (d : primePairing.G₀.Desc)
      (params : Shamir.Params (ZMod (primePairing.G₀.order d)) (Fin 5))
      (I : Finset (Fin 5))
      (A : ThreshBLSForger primePairing d params I),
      I.card = params.threshold + 1 ∧
      A.CallBounded 0 1 ∧
      ∀ [Fintype (primePairing.G₀.Carrier d)],
        threshBLSEufCmaGame primePairing d params I A = PMF.pure true := by
  let d : primePairing.G₀.Desc := ⟨11, by decide⟩
  have hnz11 : ∀ i : Fin 5, (i.val + 1 : ZMod 11) ≠ 0 := by decide
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let params : Shamir.Params (ZMod (primePairing.G₀.order d)) (Fin 5) :=
    { threshold := 2
      threshold_lt_card := by decide
      point := fun i => (i.val + 1 : ZMod 11)
      point_injective := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | cases hij
      point_nonzero := hnz11 }
  let I : Finset (Fin 5) := {0, 1, 2}
  have hIcard : I.card = params.threshold + 1 := by
    change ({0, 1, 2} : Finset (Fin 5)).card = 2 + 1; decide
  have hIauth : Shamir.authorized params I := hIcard.ge
  let S := ROMSignature.ForgerSpec (Fin 5 × List Bool) (List Bool)
    (primePairing.G₀.Carrier d) (primePairing.G₀.Carrier d)
  let A : ThreshBLSForger primePairing d params I :=
    { Coins := Unit
      coins := PMF.pure ()
      forge := fun view _ => do
        let h ← OracleComp.query (spec := S) (.inr [])
        return ([], aggregateSig params I fun i : I => partialSign (view.2 i) h) }
  have hbd : A.CallBounded 0 1 := fun _ _ =>
    ⟨((IsCostBounded.query (spec := S) (.inr [])).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by simp [ROMSignature.signingCost]),
     ((IsCostBounded.query (spec := S) (.inr [])).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by simp [ROMSignature.hashCost])⟩
  refine ⟨d, params, I, A, hIcard, hbd, ?_⟩
  intro _
  unfold threshBLSEufCmaGame
  simp only [A, PairingGroupFamily.blsTypedROMScheme, interpret_bind, interpret_query,
    interpret_pure, interpret_map, StateT.run_bind, StateT.run_pure, StateT.run_map,
    threshBLSHandler]
  dsimp only [StateT.run]
  simp only [Bind.bind, Pure.pure, Functor.map, Function.comp_apply, PMF.bind_bind, PMF.pure_bind,
    List.contains_nil, Bool.not_false, Bool.and_true]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hval, cache'⟩ hres => ?_).trans
    (PMF.bind_const _ _)
  have hhit := ROMSignature.run_oracle_of_lookup_eq_some
    ((@RandomOracle.mem_support_memoize_lookup (List Bool) (primePairing.G₀.Carrier d)
      instBEqOfDecidableEq _ _ ([] : List Bool) _ _ _ hres).1)
  change ((ROMSignature.oracle (primePairing.G₀.Carrier d) ([] : List Bool)).run cache').bind _ = _
  rw [hhit, PMF.pure_bind]
  congr 1
  simp only [decide_eq_true_eq]
  rw [aggregateSig_honest params r α hIauth hval, Shamir.Feldman.commit_zero,
    LinearMap.map_smul₂, map_smul]
