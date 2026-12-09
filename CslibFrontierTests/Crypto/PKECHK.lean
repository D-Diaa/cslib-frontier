/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.PKE.TagCHK
import CslibFrontier.Probability.PMF.Uniform

/-!
# Checked witnesses for the Canetti–Halevi–Katz transform

Exercises `TagPKE`, `StrongOTS`, and `TagPKE.cca2_of_selTag_and_strongOTS` on concrete trivial
instances: for a trivial tag scheme (`encrypt` outputs `()`) and a non-verifying one-time
signature (`verify` returns `false`), every forger has `sEUF1Adv = 0`, every selective-tag adversary
has `selTagAdvantage = 0`, and the CHK bound gives `cca2Advantage ≤ 0 + 0 < 1`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Probability
open scoped NNReal

private abbrev constTagPKE : TagPKE where
  PK := Unit
  SK := Unit
  Tag := Bool
  Ct := Unit
  keyGen := pure ((), ())
  encrypt _ _ _ := pure ()
  decrypt _ _ _ _ := none

private abbrev unforgeableOTS : StrongOTS Unit where
  VK := Bool
  SK := Unit
  Sig := Unit
  gen := pure (false, ())
  sign _ _ := pure ()
  verify _ _ _ := false

private def trivAdv : CCA2Adversary Unit (Bool × Unit × Unit) where
  St := Unit
  init _ _ := pure ()
  query _ := pure ((false, (), ()), ())
  answer _ _ := ()
  guess _ := pure false
  numQueries := 1

private theorem unforgeableOTS_sEUF1Adv_eq_zero (F : unforgeableOTS.SEUF1Forger) :
    unforgeableOTS.sEUF1Adv F = 0 := by
  simp only [StrongOTS.sEUF1Adv, Experiment.succProbability, StrongOTS.sEUF1Game, unforgeableOTS,
    ProbComp.eval_bind, ProbComp.eval_pure, Bool.false_and, PMF.bind_const]
  simp [Game.succProbability]

private theorem constTagPKE_selTagAdvantage_eq_zero (A : constTagPKE.SelTagAdversary) :
    constTagPKE.selTagAdvantage A = 0 := by
  simp only [TagPKE.selTagAdvantage, Game.guessingAdvantage, TagPKE.selTagGame, constTagPKE,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
  have hcoin : ∀ st : A.St, ∀ tag : Bool,
      ((Cslib.Probability.PMF.uniformOfFintype Bool).bind fun μ =>
        (ProbComp.eval (A.guess st () (constTagPKE.restrictedDec () () tag))).bind fun μ' =>
          PMF.pure (μ' == μ)) =
        Cslib.Probability.PMF.uniformOfFintype Bool := fun st tag => by
    rw [PMF.bind_comm]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun μ' => ?_)) (PMF.bind_const _ _)
    cases μ'
    · exact (Cslib.Probability.PMF.uniformOfFintype_bind_bijective
        (Function.Involutive.bijective Bool.not_not)
        fun a => by cases a <;> rfl).trans (PMF.bind_pure _)
    · exact (Cslib.Probability.PMF.uniformOfFintype_bind_bijective
        Function.bijective_id fun a => by cases a <;> rfl).trans (PMF.bind_pure _)
  have hconst : (ProbComp.eval A.commit).bind (fun c =>
      (ProbComp.eval (A.attack c.2 () (constTagPKE.restrictedDec () () c.1))).bind fun st =>
        (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun μ =>
          (ProbComp.eval (A.guess st () (constTagPKE.restrictedDec () () c.1))).bind fun μ' =>
            PMF.pure (μ' == μ)) =
      Cslib.Probability.PMF.uniformOfFintype Bool := by
    simp only [hcoin, PMF.bind_const]
  rw [hconst, Game.advantage_self]

/-- Invalid signatures are always rejected by `cca2Decrypt`, and `cca2ToForger` wins with
probability `0` against `unforgeableOTS`. -/
example (c : Bool × Unit × Unit) :
    constTagPKE.cca2Decrypt (OTS := unforgeableOTS) id () () c = none ∧
      unforgeableOTS.sEUF1Adv (constTagPKE.cca2ToForger id trivAdv) = 0 :=
  ⟨rfl, unforgeableOTS_sEUF1Adv_eq_zero _⟩

/-- On `constTagPKE` with `unforgeableOTS`, `cca2_of_selTag_and_strongOTS` yields a concrete bound
strictly below `1`. -/
example :
    constTagPKE.selTagAdvantage (constTagPKE.cca2ToSelTag (OTS := unforgeableOTS) id trivAdv) = 0 ∧
      (constTagPKE.cca2Advantage (OTS := unforgeableOTS) id trivAdv : ℝ) < 1 := by
  have hsel := constTagPKE_selTagAdvantage_eq_zero
    (constTagPKE.cca2ToSelTag (OTS := unforgeableOTS) id trivAdv)
  have hbound : constTagPKE.cca2Advantage (OTS := unforgeableOTS) id trivAdv ≤ 0 := by
    calc constTagPKE.cca2Advantage (OTS := unforgeableOTS) id trivAdv
        ≤ constTagPKE.selTagAdvantage
              (constTagPKE.cca2ToSelTag (OTS := unforgeableOTS) id trivAdv) +
            unforgeableOTS.sEUF1Adv (constTagPKE.cca2ToForger id trivAdv) :=
          constTagPKE.cca2_of_selTag_and_strongOTS (OTS := unforgeableOTS)
            id Function.injective_id trivAdv
      _ = 0 := by
          rw [hsel, unforgeableOTS_sEUF1Adv_eq_zero]
          norm_num
  exact ⟨hsel, (NNReal.coe_le_coe.mpr hbound).trans_lt (by norm_num)⟩
