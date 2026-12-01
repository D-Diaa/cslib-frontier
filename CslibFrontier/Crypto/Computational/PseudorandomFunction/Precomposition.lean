/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Probability.PMF.Bind

/-!
# Pseudorandom functions under injective precomposition

A polynomial-time injection into the query domain of a secure word PRF preserves
pseudorandomness. The proof specializes the hash-then-PRF reduction to a public map.
Injectivity rules out the collision term in the ideal game.

## Main results

* `Cslib.Crypto.PseudorandomFunctionOver.precompose_injective`: the fixed-width
  query-domain case of injective precomposition, a step toward [BonehShoup2023],
  Version 0.6, Theorem 6.10, §6.8, printed p. 239.
-/

public section

namespace Cslib.Crypto.PRF

open Probability Probability.PMF Turing.MultiTapeTM
open scoped ENNReal NNReal

private noncomputable def precomposeReduction (outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    (A : OracleDistinguisher) : OracleDistinguisher :=
  hashThenPRFWordReduction (fun _ => 0) outLen valid (fun n _ => encode n) A

private theorem isQueryBounded_precomposeReduction (outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    {A : OracleDistinguisher} {n Q : ℕ} {aux : List Bool} (hQ : (A n aux).IsQueryBounded Q) :
    (precomposeReduction outLen valid encode A n aux).IsQueryBounded Q :=
  isQueryBounded_hashThenPRFWordReduction (fun _ => 0) outLen valid (fun n _ => encode n) hQ

private theorem isOraclePPT_precomposeReduction {outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encPair encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encPair encUnary encBits) encBits)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (precomposeReduction outLen valid encode A) :=
  isOraclePPT_hashThenPRFWordReduction (.const 0) houtLen hvalid
    (hencode.comp ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).prod
      (ComputableInPolyTime.snd encUnary (encPair encBits encBits)).snd')) hA

private theorem eval_precomposeReduction_real {inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool)
    (hencode : ∀ n msg, valid n msg = true → (encode n msg).length = inLen n)
    (hF : ∀ key query, query.length = inLen key.length →
      (F key query).length = outLen key.length)
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGame inLen F (precomposeReduction outLen valid encode A) n) =
      ProbComp.eval (prfRealGameOn valid (fun k msg => F k (encode k.length msg)) A n) := by
  rw [precomposeReduction, eval_prfRealGame_hashThenPRFWordReduction
    valid (fun n _ => encode n) F (fun n _ msg _ hmsg => hencode n msg hmsg) hF]
  simp only [hashThenPRFWordRealGame, prfRealGameOn, ProbComp.eval_bind,
    BitString.eval_sampleList, BitString.uniformList_zero, PMF.pure_bind]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun key hk => ?_
  have hkey := BitString.length_of_mem_support_uniformList hk
  simp only [prfOracleOn, hashThenPRF, hkey]

private theorem eval_precomposeReduction_ideal {inLen outLen : ℕ → ℕ}
    (valid : ℕ → List Bool → Bool) (encode : ℕ → List Bool → List Bool)
    (hencode : ∀ n msg, valid n msg = true → (encode n msg).length = inLen n)
    (hinjective : ∀ n, Set.InjOn (encode n) {msg | valid n msg = true})
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGame inLen outLen (precomposeReduction outLen valid encode A) n) =
      ProbComp.eval (prfIdealGameOn valid outLen A n) := by
  have hnever (ms : List (List Bool)) (key : BitString 0) :
      ¬ (∃ m ∈ ms, ∃ m' ∈ ms, m ≠ m' ∧ valid n m = true ∧ valid n m' = true ∧
        hashThenPRFWordHash (fun _ => 0) inLen (fun t _ => encode t) n n key m =
          hashThenPRFWordHash (fun _ => 0) inLen (fun t _ => encode t) n n key m') := by
    rintro ⟨m, _, m', _, hne, hm, hm', heq⟩
    apply hne (hinjective n hm hm' ?_)
    simpa only [hashThenPRFWordHash, BitString.ofFn_ofList (hencode n m hm),
      BitString.ofFn_ofList (hencode n m' hm')] using congrArg List.ofFn heq
  have hzero :
      UHF.multiQueryGame (fun k => pure k) (fun k _ => valid k)
        (hashThenPRFWordHash (fun _ => 0) inLen (fun t _ => encode t))
        (fun p => hashThenPRFWordIdealQueries outLen valid A (p.1, [])) n true = 0 := by
    simp [UHF.multiQueryGame, Game.withSetup_pure, ProbComp.eval_bind, hnever]
  have h := advantage_prfIdealGame_hashThenPRFWordReduction_le
    (keyLen := fun _ => 0) (outLen := outLen) valid (fun t _ => encode t)
    (fun t _ msg _ hmsg => hencode t msg hmsg) A n
  rw [hzero, Game.advantage_eq_nndist] at h
  rw [prfIdealGameOn, ProbComp.eval_map]
  change ProbComp.eval (prfIdealGame inLen outLen (precomposeReduction outLen valid encode A) n) =
    (ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst
  exact nndist_eq_zero.mp (by simpa [precomposeReduction] using h)

private theorem precompose_secure {inLen outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver inLen outLen F)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encPair encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encPair encUnary encBits) encBits)
    (hwidth : ∀ n msg, valid n msg = true → (encode n msg).length = inLen n)
    (hinjective : ∀ n, Set.InjOn (encode n) {msg | valid n msg = true}) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (prfRealGameOn valid (fun k msg => F k (encode k.length msg)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n)) (IsOraclePPT encBool) := by
  intro A hA
  have hB := isOraclePPT_precomposeReduction (hF.outLen_polyTime hinLen) hvalid hencode hA
  refine negligible_of_le (hF.secure _ hB) fun n => ?_
  simp only [eval_precomposeReduction_real valid encode F hwidth hF.length_eq A n,
    eval_precomposeReduction_ideal valid encode hwidth hinjective A n, le_refl]

/-- Fixed-width query-domain step toward Theorem 6.10 ([BonehShoup2023], v0.6, §6.8,
printed p. 239). The theorem in the book allows a variable-length target domain.
A polynomial-time injection from an efficiently recognized word domain to the PRF's
fixed-width query domain preserves pseudorandomness. The explicit strict oracle-PPT
reduction forwards at most one query per input query. Invalid queries receive empty
replies in both games and repeats receive consistent replies. -/
theorem _root_.Cslib.Crypto.PseudorandomFunctionOver.precompose_injective {inLen outLen : ℕ → ℕ}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {F : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver inLen outLen F)
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (hvalid : ComputableInPolyTime (fun p => valid p.1 p.2) (encPair encUnary encBits) encBool)
    (hencode : ComputableInPolyTime (fun p => encode p.1 p.2) (encPair encUnary encBits) encBits)
    (hwidth : ∀ n msg, valid n msg = true → (encode n msg).length = inLen n)
    (hinjective : ∀ n, Set.InjOn (encode n) {msg | valid n msg = true}) :
    PseudorandomFunctionOn valid outLen (fun k msg => F k (encode k.length msg)) where
  polyTime := hF.polyTime.comp
    ((ComputableInPolyTime.fst encBits encBits).prod (hencode.comp
      ((ComputableInPolyTime.fst encBits encBits).length_bits_comp.prod
        (ComputableInPolyTime.snd encBits encBits))))
  length_eq k msg hmsg := hF.length_eq k (encode k.length msg) (hwidth k.length msg hmsg)
  secure := precompose_secure hF hinLen hvalid hencode hwidth hinjective

end Cslib.Crypto.PRF
