/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.RandomOracle
public import CslibFrontier.Languages.Probabilistic.RandomPermutation
public import CslibFrontier.Languages.Probabilistic.UntilBad

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Indifferentiability Framework and Single-Stage Composition

This module defines the indifferentiability framework between a real construction `(C^P, P)` built
from an ideal primitive `P` and an ideal functionality with a stateful simulator `(F, S^F)`,
together with the single-stage game composition inequality and shared probabilistic tools used in
Merkle–Damgård indifferentiability proofs (after [MaurerRennerHolenstein2004]).

## Scope

* **Citation status (unregistered framework step):** `[MaurerRennerHolenstein2004]` is cited as
  background from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not
  inspected locally, so no internal theorem, section, or page locators or `CslibFrontierResults/`
  registrations are claimed here.

## Main definitions

* `Cslib.Crypto.IndiffSpec`: the disjoint sum `(fun _ : HQuery => HDigest) ⊕ₒ
  (fun _ : PQuery => PResp)` of the public hash interface and the underlying primitive interface.
* `Cslib.Crypto.IndiffOracle`: a stateful probabilistic oracle with an initial state distribution,
  unifying eager finite primitives (`indiffEagerUniformFunc`, `indiffEagerUniformPerm`) and lazy
  infinite-domain random oracles (`indiffLazyUniformRO`).
* `Cslib.Crypto.IndiffConstruction`, `Cslib.Crypto.IndiffSimulator`,
  `Cslib.Crypto.IndiffDistinguisher`: constructions, stateful simulators querying `F`, and adaptive
  distinguishers with private randomness.
* `Cslib.Crypto.indiffRealGame`, `Cslib.Crypto.indiffIdealGame`, `Cslib.Crypto.indiffAdvantage`:
  real and ideal execution games and the indifferentiability distinguishing advantage.
* `Cslib.Crypto.IndiffSingleStageGame`, `Cslib.Crypto.distinguisherOf`: single-stage
  cryptographic games and the canonical distinguisher wrapper.

## Main results

* `Cslib.Crypto.indiff_composition`: single-stage composition inequality — for any single-stage
  game `G` and adversary `A`, the real-vs-ideal game probability gap is bounded by
  `indiffAdvantage C P F S (distinguisherOf G A)`.
* `Cslib.Crypto.indiff_toOuterMeasure_bad_quad_le`, `Cslib.Crypto.indiff_foldl_bad_quad_le`:
  quadratic bad-event accumulation `Q * (2 * size s + Q) * δ`.
* `Cslib.Crypto.indiff_abs_sub_le_of_good_le`,
  `Cslib.Crypto.indiff_toOuterMeasure_good_le_of_weighted`:
  two-sided distinguishing bound via one-sided weighted consistency, with extension bounds for
  random functions (`Cslib.Crypto.indiff_one_le_card_pow_mul_extFuncs`) and random permutations
  (`Cslib.Crypto.indiff_one_le_card_pow_mul_extPerms`).

## References

* [U. Maurer, R. Renner, and C. Holenstein, *Indifferentiability, Impossibility Results on
  Reductions, and Applications to the Random Oracle
  Methodology*][MaurerRennerHolenstein2004].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability
open scoped ENNReal

/-! ### Indifferentiability interfaces, oracles, constructions, and simulators -/

/-- The combined oracle specification exposed to an indifferentiability distinguisher: left
queries (`HQuery → HDigest`) address the hash interface (`C^P` or `F`), while right queries
(`PQuery → PResp`) address the primitive interface (`P` or `S^F`). -/
abbrev IndiffSpec (HQuery HDigest PQuery PResp : Type) : OracleSpec (HQuery ⊕ PQuery) :=
  (fun _ : HQuery => HDigest) ⊕ₒ (fun _ : PQuery => PResp)

/-- A stateful probabilistic oracle with an initial state distribution, covering both eagerly
sampled finite ideal primitives and lazily sampled random oracles on infinite domains. -/
structure IndiffOracle (Query Resp : Type) where
  /-- Internal state carrier. -/
  State : Type
  /-- Distribution of the initial state. -/
  init : PMF State
  /-- Stateful query handler. -/
  answer : Query → StateT State PMF Resp

/-- An oracle construction `C` answering each hash query in `HQuery` via queries to a primitive
`PQuery → PResp`. -/
abbrev IndiffConstruction (HQuery HDigest PQuery PResp : Type) :=
  HQuery → OracleComp (fun _ : PQuery => PResp) HDigest

/-- A stateful probabilistic simulator `S` answering primitive queries in `PQuery` with oracle
access to the ideal functionality `F : HQuery → HDigest`. -/
structure IndiffSimulator (HQuery HDigest PQuery PResp : Type) where
  /-- Internal simulator state. -/
  State : Type
  /-- Initial simulator state. -/
  init : State
  /-- Stateful simulator handler with private coins and oracle access to `F`. -/
  sim : PQuery → StateT State (ProbOracleComp (fun _ : HQuery => HDigest)) PResp

/-- An adaptive indifferentiability distinguisher with private randomness querying `IndiffSpec`. -/
abbrev IndiffDistinguisher (HQuery HDigest PQuery PResp : Type) :=
  ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) Bool

/-- Query the left (hash / ideal functionality) interface of `IndiffSpec`. -/
@[expose] def indiffQueryH {HQuery HDigest PQuery PResp : Type} (x : HQuery) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) HDigest :=
  ProbOracleComp.query (spec := IndiffSpec HQuery HDigest PQuery PResp) (Sum.inl x)

/-- Query the right (primitive / simulator) interface of `IndiffSpec`. -/
@[expose] def indiffQueryP {HQuery HDigest PQuery PResp : Type} (p : PQuery) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) PResp :=
  ProbOracleComp.query (spec := IndiffSpec HQuery HDigest PQuery PResp) (Sum.inr p)

/-- Query budget predicate for a simulator: every call `S.sim p s` makes at most `qS` queries to
the ideal functionality `F` (ignoring private coin draws). -/
@[expose] def IndiffSimulator.QueryBounded {HQuery HDigest PQuery PResp : Type}
    (S : IndiffSimulator HQuery HDigest PQuery PResp) (qS : ℕ) : Prop :=
  ∀ p s, IsCostBounded (fun q : ℕ ⊕ HQuery => match q with | .inl _ => 0 | .inr _ => 1)
    (S.sim p s) qS

/-- Query budget predicate on a distinguisher's external calls (`HQuery ⊕ PQuery`), assigning zero
cost to private uniform draws. -/
@[expose] def IndiffDistinguisher.CostBounded {HQuery HDigest PQuery PResp : Type}
    (cost : HQuery ⊕ PQuery → ℕ)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) (Q : ℕ) : Prop :=
  IsCostBounded (fun q : ℕ ⊕ (HQuery ⊕ PQuery) => match q with | .inl _ => 0 | .inr e => cost e) D Q

/-! ### Standard ideal oracles -/

/-- Eagerly sampled ideal primitive drawn from `μ` and answered deterministically by `eval`. -/
@[expose] noncomputable def indiffEagerOracle {Impl Query Resp : Type}
    (μ : PMF Impl) (eval : Impl → Query → Resp) : IndiffOracle Query Resp where
  State := Impl
  init := μ
  answer q impl := PMF.pure (eval impl q, impl)

/-- Eagerly sampled uniformly random function `f : Query → Resp`. -/
@[expose] noncomputable def indiffEagerUniformFunc (Query Resp : Type)
    [Fintype Query] [DecidableEq Query] [Fintype Resp] [Nonempty Resp] :
    IndiffOracle Query Resp :=
  indiffEagerOracle (PMF.uniformOfFintype (Query → Resp)) (fun f q => f q)

/-- Eagerly sampled bidirectional uniformly random permutation `(π, π⁻¹)` on `α`. -/
@[expose] noncomputable def indiffEagerUniformPerm (α : Type)
    [Fintype α] [DecidableEq α] : IndiffOracle (RandomPermutation.PermQuery α) α :=
  indiffEagerOracle (PMF.uniformOfFintype (Equiv.Perm α)) RandomPermutation.evalPerm

/-- Lazily sampled uniformly random oracle `F : Query → Resp` (valid on infinite `Query`). -/
@[expose] noncomputable def indiffLazyUniformRO (Query Resp : Type)
    [DecidableEq Query] [Fintype Resp] [Nonempty Resp] : IndiffOracle Query Resp where
  State := RandomOracle.Cache (fun _ : Query => Resp)
  init := PMF.pure (fun _ => none)
  answer := RandomOracle.answer (fun _ => PMF.uniformOfFintype Resp)

/-! ### Real and ideal indifferentiability games -/

/-- Stateful handler for the real world `(C^P, P)` on state `P.State`. -/
@[expose] noncomputable def indiffRealHandler {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp) :
    (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT P.State PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (sumHandler (fun x => interpret P.answer (C x)) P.answer)

/-- Real indifferentiability game: run distinguisher `D` against `(C^P, P)`. -/
@[expose] noncomputable def indiffRealGame {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  P.init.bind fun s₀ => ((interpret (indiffRealHandler C P) D).run s₀).map Prod.fst

/-- Run `D` against a fixed deterministic primitive `eval` in the real world. -/
@[expose] noncomputable def indiffRealFixed {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (eval : PQuery → PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  interpret (sumHandler ProbComp.unifOracle
    (sumHandler (fun x => interpret (fun p => PMF.pure (eval p)) (C x))
      (fun p => PMF.pure (eval p)))) D

/-- On an eager ideal primitive `indiffEagerOracle μ eval`, `indiffRealGame` samples `impl ← μ`
and evaluates `D` deterministically against `eval impl`. -/
theorem indiffRealGame_eagerOracle {Impl HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (μ : PMF Impl) (eval : Impl → PQuery → PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) :
    indiffRealGame C (indiffEagerOracle μ eval) D =
      μ.bind (fun impl => indiffRealFixed C (eval impl) D) := by
  unfold indiffRealGame indiffRealFixed
  dsimp only [indiffEagerOracle]
  congr 1
  funext impl
  let h : (q : ℕ ⊕ (HQuery ⊕ PQuery)) → Impl →
      PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
    fun q s => sumHandler ProbComp.unifOracle
      (sumHandler (fun x => interpret (fun p => PMF.pure (eval s p)) (C x))
        (fun p => PMF.pure (eval s p))) q
  have hro : indiffRealHandler C (indiffEagerOracle μ eval) =
      fun q (s : Impl) => (fun a => (a, s)) <$> h q s := by
    funext q s
    rcases q with n | (x | p)
    · simp only [indiffRealHandler, h, StateT.lift, bind_pure_comp]; rfl
    · have h1 := run_interpret_readOnly (fun p (s : Impl) => PMF.pure (eval s p)) (C x) s
      have h2 : (fun (p : PQuery) (s : Impl) => (fun a => (a, s)) <$> PMF.pure (eval s p)) =
          (fun p (s : Impl) => PMF.pure (eval s p, s)) := by
        funext p s
        exact PMF.pure_map _ _
      rw [h2] at h1
      exact h1
    · exact (PMF.pure_map (fun a => (a, s)) (eval s p)).symm
  have hrun := run_interpret_readOnly h D impl
  have hstep : (interpret (indiffRealHandler C (indiffEagerOracle μ eval)) D).run impl =
      (fun a => (a, impl)) <$> interpret (fun q => h q impl) D :=
    (congrArg (fun f => (interpret (m := StateT Impl PMF) f D).run impl) hro).trans hrun
  change ((interpret (indiffRealHandler C (indiffEagerOracle μ eval)) D).run impl).map Prod.fst = _
  rw [hstep]
  change ((interpret (fun q => h q impl) D).map (·, impl)).map Prod.fst = _
  rw [PMF.map_comp]
  exact PMF.map_id _

/-- Stateful handler for the ideal world `(F, S^F)` on joint state `F.State × S.State`. -/
@[expose] noncomputable def indiffIdealHandler {HQuery HDigest PQuery PResp : Type}
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp) :
    (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT (F.State × S.State) PMF
        (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q) :=
  sumHandler (fun n => StateT.lift (ProbComp.unifOracle n))
    (sumHandler
      (fun x st => (F.answer x st.1).map fun (y, f') => (y, (f', st.2)))
      (fun p st =>
        ((interpret (sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) F.answer)
          (S.sim p st.2)).run st.1).map fun ((r, s'), f') => (r, (f', s'))))

/-- Ideal indifferentiability game: run distinguisher `D` against `(F, S^F)`. -/
@[expose] noncomputable def indiffIdealGame {HQuery HDigest PQuery PResp : Type}
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : PMF Bool :=
  F.init.bind fun f₀ =>
    ((interpret (indiffIdealHandler F S) D).run (f₀, S.init)).map Prod.fst

/-- Indifferentiability distinguishing advantage `|Pr[Real = true] - Pr[Ideal = true]|`. -/
@[expose] noncomputable def indiffAdvantage {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) : ℝ :=
  |(indiffRealGame C P D true).toReal - (indiffIdealGame F S D true).toReal|

/-- Every indifferentiability advantage is at most `1`. -/
theorem indiffAdvantage_le_one {HQuery HDigest PQuery PResp : Type}
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp)
    (D : IndiffDistinguisher HQuery HDigest PQuery PResp) :
    indiffAdvantage C P F S D ≤ 1 := by
  unfold indiffAdvantage
  have h1 : (indiffRealGame C P D true).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have h2 : (indiffIdealGame F S D true).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ _)
  have h1' : 0 ≤ (indiffRealGame C P D true).toReal := ENNReal.toReal_nonneg
  have h2' : 0 ≤ (indiffIdealGame F S D true).toReal := ENNReal.toReal_nonneg
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-! ### MRH '04 Single-Stage Game Composition Theorem -/

/-- A single-stage cryptographic game (after [MaurerRennerHolenstein2004]) interacting with a
single adversary:
the challenger only accesses the hash interface `HQuery → HDigest` (plus private coins), exposes
an interactive challenger oracle `ChallSpec` to the adversary, and decides win/loss at the end. -/
structure IndiffSingleStageGame (HQuery HDigest : Type) where
  /-- Challenger oracle query type. -/
  ChallQ : Type
  /-- Challenger oracle response specification. -/
  ChallSpec : OracleSpec ChallQ
  /-- Challenge input handed to the adversary. -/
  In : Type
  /-- Output returned by the adversary. -/
  Out : Type
  /-- Internal challenger state. -/
  State : Type
  /-- Initial setup generating `(inp, st)` using only private coins and the hash oracle. -/
  setup : ProbOracleComp (fun _ : HQuery => HDigest) (In × State)
  /-- Stateful challenger oracle answering `ChallSpec` using only private coins and hash calls. -/
  chalAnswer :
    (q : ChallQ) → StateT State (ProbOracleComp (fun _ : HQuery => HDigest)) (ChallSpec q)
  /-- Final verification predicate using only private coins and the hash oracle. -/
  verify : State → Out → ProbOracleComp (fun _ : HQuery => HDigest) Bool

/-- An adversary for a single-stage game `G`, given oracle access to `G`'s challenger interface
together with both interfaces of `IndiffSpec`. -/
abbrev IndiffGameAdversary {HQuery HDigest : Type}
    (G : IndiffSingleStageGame HQuery HDigest) (PQuery PResp : Type) :=
  G.In → ProbOracleComp (G.ChallSpec ⊕ₒ IndiffSpec HQuery HDigest PQuery PResp) G.Out

/-- Embed a hash-only probabilistic program into a program over `IndiffSpec`. -/
@[expose] def indiffLiftH {HQuery HDigest PQuery PResp α : Type}
    (prog : ProbOracleComp (fun _ : HQuery => HDigest) α) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) α :=
  interpret (sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
    (fun x => indiffQueryH x)) prog

/-- The canonical single-stage distinguisher `distinguisherOf G A`: executes `G.setup`, runs
adversary
`A` while simulating `G.chalAnswer` internally via `H`-queries, and outputs `G.verify`. -/
@[expose] def distinguisherOf {HQuery HDigest PQuery PResp : Type}
    (G : IndiffSingleStageGame HQuery HDigest)
    (A : IndiffGameAdversary G PQuery PResp) :
    ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp) Bool := do
  let (inp, st₀) ← indiffLiftH G.setup
  let (out, st₁) ←
    (interpret
      (m := StateT G.State (ProbOracleComp (IndiffSpec HQuery HDigest PQuery PResp)))
      (sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
        (sumHandler
          (fun q st => indiffLiftH (G.chalAnswer q st))
          (fun e => StateT.lift (ProbOracleComp.query e))))
      (A inp)).run st₀
  indiffLiftH (G.verify st₁ out)

/-- Execute a single-stage game `G` with adversary `A` against an arbitrary stateful oracle
handler `oracle` for `IndiffSpec` starting from state distribution `init`. -/
@[expose] noncomputable def indiffRunSingleStage {HQuery HDigest PQuery PResp σ : Type}
    (G : IndiffSingleStageGame HQuery HDigest)
    (A : IndiffGameAdversary G PQuery PResp)
    (init : PMF σ)
    (oracle : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q)) : PMF Bool :=
  let hashOracle : (q : ℕ ⊕ HQuery) → StateT σ PMF (probOracleSpec (fun _ : HQuery => HDigest) q) :=
    sumHandler (fun n => oracle (.inl n)) (fun x => oracle (.inr (.inl x)))
  let advOracle : (q : ℕ ⊕ (G.ChallQ ⊕ (HQuery ⊕ PQuery))) →
      StateT (G.State × σ) PMF
        (probOracleSpec (G.ChallSpec ⊕ₒ IndiffSpec HQuery HDigest PQuery PResp) q) :=
    sumHandler
      (fun n st => (oracle (.inl n) st.2).map fun (a, s') => (a, (st.1, s')))
      (sumHandler
        (fun q st =>
          ((interpret hashOracle (G.chalAnswer q st.1)).run st.2).map
            fun ((a, g'), s') => (a, (g', s')))
        (fun e st => (oracle (.inr e) st.2).map fun (a, s') => (a, (st.1, s'))))
  init.bind fun s₀ => do
    let ((inp, g₀), s₁) ← (interpret hashOracle G.setup).run s₀
    let (out, (g₁, s₂)) ← (interpret advOracle (A inp)).run (g₀, s₁)
    let (res, _) ← (interpret hashOracle (G.verify g₁ out)).run s₂
    PMF.pure res

/-- Interpreting `indiffLiftH prog` against `oracle` equals interpreting `prog` directly against
the hash-only restriction of `oracle`. -/
private theorem run_interpret_indiffLiftH {HQuery HDigest PQuery PResp α σ : Type}
    (oracle : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q))
    (prog : ProbOracleComp (fun _ : HQuery => HDigest) α) (s : σ) :
    (interpret oracle (indiffLiftH prog)).run s =
      (interpret (sumHandler (fun n => oracle (.inl n)) (fun x => oracle (.inr (.inl x))))
        prog).run s := by
  unfold indiffLiftH
  rw [interpret_interpret]
  congr 2
  funext q
  cases q with
  | inl n =>
    change interpret oracle (ProbOracleComp.sample (ProbComp.unifFin n)) = oracle (.inl n)
    rw [ProbOracleComp.sample, ProbComp.unifFin, OracleComp.substitute_query, interpret_query]
  | inr x =>
    change interpret oracle (indiffQueryH x) = oracle (.inr (.inl x))
    rw [indiffQueryH, ProbOracleComp.query, interpret_query]

/-- Running `G` with `A` against any stateful handler `oracle` has the exact same distribution
as running `distinguisherOf G A` against `oracle`. -/
theorem indiffRunSingleStage_eq_distinguisherOf {HQuery HDigest PQuery PResp σ : Type}
    (G : IndiffSingleStageGame HQuery HDigest)
    (A : IndiffGameAdversary G PQuery PResp)
    (init : PMF σ)
    (oracle : (q : ℕ ⊕ (HQuery ⊕ PQuery)) →
      StateT σ PMF (probOracleSpec (IndiffSpec HQuery HDigest PQuery PResp) q)) :
    indiffRunSingleStage G A init oracle =
      init.bind fun s₀ => ((interpret oracle (distinguisherOf G A)).run s₀).map Prod.fst := by
  unfold indiffRunSingleStage distinguisherOf
  dsimp only
  congr 1
  funext s₀
  simp only [run_interpret_bind, PMF.monad_bind_eq_bind, run_interpret_indiffLiftH, PMF.map_bind]
  refine congrArg _ (funext fun p => ?_)
  rcases p with ⟨⟨inp, g₀⟩, s₁⟩
  rw [run_interpret_run_interpret]
  have hstep :
      (fun q (st : G.State × σ) =>
        (fun x : (_ × G.State) × σ => (x.1.1, x.1.2, x.2)) <$>
          (interpret oracle
            ((sumHandler
              (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
              (sumHandler (fun q st => indiffLiftH (G.chalAnswer q st))
                (fun e => StateT.lift (ProbOracleComp.query e))) q).run st.1)).run st.2) =
      sumHandler (m := StateT (G.State × σ) PMF)
        (fun n st => (oracle (.inl n) st.2).map fun (a, s') => (a, (st.1, s')))
        (sumHandler (m := StateT (G.State × σ) PMF)
          (fun q st =>
            ((interpret (sumHandler (fun n => oracle (.inl n))
              (fun x => oracle (.inr (.inl x)))) (G.chalAnswer q st.1)).run st.2).map
              fun ((a, g'), s') => (a, (g', s')))
          (fun e st => (oracle (.inr e) st.2).map fun (a, s') => (a, (st.1, s')))) := by
    funext q ⟨g, s⟩
    rcases q with n | (q | e)
    · change (((interpret oracle (ProbOracleComp.sample (ProbComp.unifFin n) >>=
          fun a => pure (a, g))).run s).map _) = _
      rw [run_interpret_bind, ProbOracleComp.sample, ProbComp.unifFin,
        OracleComp.substitute_query, run_interpret_query]
      simp only [run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.pure_map]
      rfl
    · exact congrArg (PMF.map _) (run_interpret_indiffLiftH oracle (G.chalAnswer q g) s)
    · change (((interpret oracle (ProbOracleComp.query e >>=
          fun a => pure (a, g))).run s).map _) = _
      rw [run_interpret_bind, ProbOracleComp.query, run_interpret_query]
      simp only [run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.map_bind, PMF.pure_map]
      rfl
  rw [hstep]
  change _ = (PMF.map _ _).bind _
  rw [PMF.bind_map]
  rfl

/-- Single-stage game composition inequality (step after [MaurerRennerHolenstein2004];
unregistered): for any single-stage game `G` and adversary `A`, replacing the ideal functionality
and simulator `(F, S^F)` with `(C^P, P)` changes the winning probability of `A` in `G` by at most
`indiffAdvantage C P F S (distinguisherOf G A)`. -/
theorem indiff_composition {HQuery HDigest PQuery PResp : Type}
    (G : IndiffSingleStageGame HQuery HDigest)
    (A : IndiffGameAdversary G PQuery PResp)
    (C : IndiffConstruction HQuery HDigest PQuery PResp)
    (P : IndiffOracle PQuery PResp)
    (F : IndiffOracle HQuery HDigest)
    (S : IndiffSimulator HQuery HDigest PQuery PResp) :
    |(indiffRunSingleStage G A P.init (indiffRealHandler C P) true).toReal -
        (indiffRunSingleStage G A (F.init.map (·, S.init)) (indiffIdealHandler F S) true).toReal| ≤
      indiffAdvantage C P F S (distinguisherOf G A) := by
  rw [indiffRunSingleStage_eq_distinguisherOf, indiffRunSingleStage_eq_distinguisherOf]
  have hideal :
      (F.init.map (·, S.init)).bind
        (fun s₀ => ((interpret (indiffIdealHandler F S) (distinguisherOf G A)).run s₀).map
          Prod.fst) =
      indiffIdealGame F S (distinguisherOf G A) := by
    simp [indiffIdealGame, PMF.bind_map, Function.comp_def]
  rw [hideal]
  exact le_rfl

/-! ### Shared quadratic bad-event and weighted-consistency lemmas -/

/-- Quadratic bad-event accumulation: if each call of cost `c = cost q` from a good state `s`
triggers `bad` with probability at most `c * (2 * size s + c) * δ` and increases `size` by at most
`c` on good transitions, then a `cost`-bounded program with budget `Q` triggers `bad` with
probability at most `Q * (2 * size s + Q) * δ`. Starting at `size s = 0` yields `Q² * δ`,
corresponding to `∑_{t=0}^{Q-1} (2t + 1) = Q²`. -/
theorem indiff_toOuterMeasure_bad_quad_le {ι σ α : Type} {spec : ι → Type}
    {handler : (q : ι) → StateT σ PMF (spec q)} {bad : σ → Prop}
    (cost : ι → ℕ) (size : σ → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ q s, ¬bad s →
      (handler q s).toOuterMeasure {x | bad x.2} ≤ (cost q * (2 * size s + cost q) : ℕ) * δ)
    (hgrow : ∀ q s, ¬bad s → ∀ x ∈ (handler q s).support, ¬bad x.2 →
      size x.2 ≤ size s + cost q)
    {program : OracleComp spec α} {Q : ℕ} (hQ : IsCostBounded cost program Q)
    {s : σ} (hs : ¬bad s) :
    ((interpret handler program).run s).toOuterMeasure {x | bad x.2} ≤
      (Q * (2 * size s + Q) : ℕ) * δ := by
  induction hQ generalizing s with
  | pure a Q =>
    simp only [run_interpret_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, ite_eq_right (show (a, s) ∉ {x : α × σ | bad x.2} from hs)]
    exact zero_le
  | liftBind q cont a _ ih =>
    simp only [run_interpret_bind, run_interpret_query, Probability.PMF.monad_bind_eq_bind]
    set M : ℕ := a * (2 * (size s + cost q) + a)
    have halg : cost q * (2 * size s + cost q) + M =
        (a + cost q) * (2 * size s + (a + cost q)) := by
      dsimp only [M]; ring
    calc _ ≤ (handler q s).toOuterMeasure {x | bad x.2} + (M : ℝ≥0∞) * δ :=
          Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
            (ih y.1 hy).trans (by
              simp only [M]
              gcongr
              exact hgrow q s hs y hmem hy)
      _ ≤ (cost q * (2 * size s + cost q) : ℕ) * δ + (M : ℝ≥0∞) * δ :=
          add_le_add (hstep q s hs) le_rfl
      _ = ((a + cost q) * (2 * size s + (a + cost q)) : ℕ) * δ := by
          rw [← add_mul, ← Nat.cast_add, halg]

/-- Unit-step specialization of `indiff_toOuterMeasure_bad_quad_le` for sequentially executing a
list of `k` steps (e.g. iterating compression or sponge absorption over a list of blocks). -/
theorem indiff_foldl_bad_quad_le {α σ : Type}
    (step : α → StateT σ PMF Unit) (bad : σ → Prop)
    (size : σ → ℕ) (δ : ℝ≥0∞)
    (hstep : ∀ a s, ¬bad s →
      (step a s).toOuterMeasure {x | bad x.2} ≤ (2 * size s + 1 : ℕ) * δ)
    (hgrow : ∀ a s, ¬bad s → ∀ x ∈ (step a s).support, ¬bad x.2 → size x.2 ≤ size s + 1)
    (xs : List α) (s : σ) (hs : ¬bad s) :
    ((xs.foldlM (fun _ a => step a) ()).run s).toOuterMeasure {x | bad x.2} ≤
      (xs.length * (2 * size s + xs.length) : ℕ) * δ := by
  induction xs generalizing s with
  | nil =>
    simp only [List.foldlM_nil, StateT.run_pure, Probability.PMF.monad_pure_eq_pure,
      PMF.toOuterMeasure_pure_apply, ite_eq_right (show ((), s) ∉ {x : Unit × σ | bad x.2} from hs)]
    exact zero_le
  | cons a rest ih =>
    simp only [List.foldlM_cons, StateT.run_bind, Probability.PMF.monad_bind_eq_bind,
      List.length_cons]
    set M : ℕ := rest.length * (2 * (size s + 1) + rest.length)
    have halg : (2 * size s + 1) + M = (rest.length + 1) * (2 * size s + (rest.length + 1)) := by
      dsimp only [M]; ring
    calc _ ≤ (step a s).toOuterMeasure {x | bad x.2} + (M : ℝ≥0∞) * δ :=
          Probability.PMF.toOuterMeasure_bind_le_add _ _ _ _ _ fun y hmem hy =>
            (ih y.2 hy).trans (by
              simp only [M]
              gcongr
              exact hgrow a s hs y hmem hy)
      _ ≤ (2 * size s + 1 : ℕ) * δ + (M : ℝ≥0∞) * δ := add_le_add (hstep a s hs) le_rfl
      _ = ((rest.length + 1) * (2 * size s + (rest.length + 1)) : ℕ) * δ := by
          rw [← add_mul, ← Nat.cast_add, halg]

/-- Two-sided distinguishing bound from a one-sided good-event dominance: if `pCoupled` has first
marginal `pIdeal` and satisfies `Pr[out = b ∧ ¬bad] ≤ pReal b` for both `b : Bool`, then
`|pReal true - pIdeal true| ≤ Pr[bad]`. -/
theorem indiff_abs_sub_le_of_good_le {σ : Type}
    (pReal pIdeal : PMF Bool) (pCoupled : PMF (Bool × σ)) (bad : σ → Prop)
    (hmarg : pCoupled.map Prod.fst = pIdeal)
    (hdom : ∀ b : Bool, pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤ pReal b) :
    |(pReal true).toReal - (pIdeal true).toReal| ≤
      (pCoupled.toOuterMeasure {x | bad x.2}).toReal := by
  have hbound (b : Bool) : pIdeal b ≤ pReal b + pCoupled.toOuterMeasure {x | bad x.2} := by
    have heq : pIdeal b = pCoupled.toOuterMeasure {x | x.1 = b} := by
      rw [← hmarg, PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun ⟨b', s⟩ => ?_
      by_cases h : b = b' <;> simp [h, eq_comm]
    rw [heq]
    calc pCoupled.toOuterMeasure {x | x.1 = b}
        ≤ pCoupled.toOuterMeasure ({x | x.1 = b ∧ ¬bad x.2} ∪ {x | bad x.2}) :=
          MeasureTheory.measure_mono fun x hx => by
            by_cases hb : bad x.2
            · exact Or.inr hb
            · exact Or.inl ⟨hx, hb⟩
      _ ≤ pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} +
            pCoupled.toOuterMeasure {x | bad x.2} :=
          MeasureTheory.measure_union_le _ _
      _ ≤ pReal b + pCoupled.toOuterMeasure {x | bad x.2} :=
          add_le_add (hdom b) le_rfl
  have hbadNe : pCoupled.toOuterMeasure {x | bad x.2} ≠ ⊤ :=
    Probability.PMF.toOuterMeasure_ne_top _ _
  have hT := ENNReal.toReal_le_add (hbound true) (PMF.apply_ne_top _ _) hbadNe
  have hF := ENNReal.toReal_le_add (hbound false) (PMF.apply_ne_top _ _) hbadNe
  have hsum (p : PMF Bool) : (p true).toReal + (p false).toReal = 1 := by
    have h1 : p true + p false = 1 := by simpa [tsum_bool] using p.tsum_coe
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h2
    exact h2
  have hr := hsum pReal
  have hi := hsum pIdeal
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

open scoped Classical in
/-- One-sided good-event dominance from weighted pointwise consistency over a random primitive
`μ : PMF ι`: if every good supported state `s` has extension probability at least `(w s)⁻¹`
and for every `f : ι` the weighted sum over good `f`-consistent states is at most `realRun f b`,
then `Pr[out = b ∧ ¬bad] ≤ (μ.bind realRun) b`. -/
theorem indiff_toOuterMeasure_good_le_of_weighted {ι σ : Type}
    (μ : PMF ι) (realRun : ι → PMF Bool) (pCoupled : PMF (Bool × σ))
    (bad : σ → Prop) (agrees : ι → σ → Prop) (w : σ → ℝ≥0∞)
    (hext : ∀ b s, (b, s) ∈ pCoupled.support → ¬bad s →
      1 ≤ w s * μ.toOuterMeasure {f | agrees f s})
    (hpoint : ∀ f b,
      (∑' s : σ, if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) ≤ realRun f b)
    (b : Bool) :
    pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} ≤ (μ.bind realRun) b := by
  have h1 : pCoupled.toOuterMeasure {x | x.1 = b ∧ ¬bad x.2} =
      ∑' s : σ, if ¬bad s then pCoupled (b, s) else 0 := by
    rw [PMF.toOuterMeasure_apply, tsum_prod']
    rw [tsum_eq_single b]
    · refine tsum_congr fun s => ?_
      by_cases hs : bad s <;> simp [hs]
    · intro b' hb'
      exact tsum_eq_zero_iff.mpr fun s => by simp [hb']
  rw [h1, PMF.bind_apply]
  calc ∑' s : σ, (if ¬bad s then pCoupled (b, s) else 0)
      ≤ ∑' s : σ, ∑' f : ι,
          μ f * (if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) := by
        refine tsum_le_tsum fun s => ?_
        by_cases hs : bad s
        · simp [hs]
        · simp only [hs, not_false_eq_true, ↓reduceIte]
          by_cases hsupp : (b, s) ∈ pCoupled.support
          · have hle := hext b s hsupp hs
            rw [PMF.toOuterMeasure_apply] at hle
            calc pCoupled (b, s)
                = pCoupled (b, s) * 1 := (mul_one _).symm
              _ ≤ pCoupled (b, s) * (w s * ∑' f : ι, Set.indicator {f | agrees f s} (⇑μ) f) :=
                  mul_le_mul_of_nonneg_left hle zero_le
              _ = ∑' f : ι, μ f * (if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) := by
                  rw [← mul_assoc, ← ENNReal.tsum_mul_left]
                  refine tsum_congr fun f => ?_
                  by_cases hf : agrees f s <;> simp [hs, hf, mul_comm]
              _ = ∑' f : ι, μ f * (if True ∧ agrees f s then pCoupled (b, s) * w s else 0) := by
                  simp [hs]
          · have hz : pCoupled (b, s) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hsupp
            simp [hz]
    _ = ∑' f : ι, μ f * ∑' s : σ,
          (if ¬bad s ∧ agrees f s then pCoupled (b, s) * w s else 0) := by
        rw [tsum_comm]
        exact tsum_congr fun f => ENNReal.tsum_mul_left
    _ ≤ ∑' f : ι, μ f * realRun f b :=
        tsum_le_tsum fun f => mul_le_mul_of_nonneg_left (hpoint f b) zero_le

/-! ### Extension counting for random functions and random permutations -/

/-- Exact extension count for a key-distinct partial function table `T : List (α × β)`. -/
theorem indiff_card_extFuncs {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (T : List (α × β))
    (hnodup : T.Pairwise (fun a b => a.1 ≠ b.1)) :
    Fintype.card (α → β) =
      (Fintype.card β) ^ T.length *
        (Finset.univ.filter fun f : α → β => ∀ p ∈ T, f p.1 = p.2).card := by
  induction T with
  | nil => simp
  | cons p rest ih =>
    rcases List.pairwise_cons.mp hnodup with ⟨hfresh, hrest⟩
    have hstep :
        (Finset.univ.filter fun f : α → β => ∀ q ∈ rest, f q.1 = q.2).card =
          Fintype.card β *
            (Finset.univ.filter fun f : α → β => ∀ q ∈ p :: rest, f q.1 = q.2).card := by
      have hmaps : ∀ f ∈ Finset.univ.filter (fun f : α → β => ∀ q ∈ rest, f q.1 = q.2),
          f p.1 ∈ (Finset.univ : Finset β) := fun _ _ => Finset.mem_univ _
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      have hfiber (y : β) :
          {f ∈ Finset.univ.filter (fun f : α → β => ∀ q ∈ rest, f q.1 = q.2) | f p.1 = y}.card =
          (Finset.univ.filter fun f : α → β => ∀ q ∈ p :: rest, f q.1 = q.2).card := by
        refine Finset.card_bij (fun f _ => Function.update f p.1 p.2) ?_ ?_ ?_
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hf ⊢
          rintro q (rfl | hq)
          · simp
          · rw [Function.update_of_ne (Ne.symm (hfresh q hq))]
            exact hf.1 q hq
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
          funext x
          by_cases hx : x = p.1
          · rw [hx, hf₁.2, hf₂.2]
          · have := congrFun heq x
            simpa [Function.update_of_ne hx] using this
        · intro g hg
          refine ⟨Function.update g p.1 y, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hg ⊢
            exact ⟨fun q hq => by
              rw [Function.update_of_ne (Ne.symm (hfresh q hq))]
              exact hg q (Or.inr hq), by simp⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons] at hg
            funext x
            by_cases hx : x = p.1
            · simp [hx, hg p (Or.inl rfl)]
            · simp [Function.update_of_ne hx]
      rw [Finset.sum_congr rfl fun y _ => hfiber y, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    rw [ih hrest, hstep, List.length_cons, pow_succ]
    ring

/-- Extension count inequality for a partial bijection cache `T : RandomPermutation.Cache α`
with pairwise-distinct keys and values: `N! ≤ N ^ |T| * (extPerms T).card`. -/
theorem indiff_card_extPerms_mul_le {α : Type} [Fintype α] [DecidableEq α]
    (T : RandomPermutation.Cache α)
    (hp1 : T.Pairwise (fun a b => a.1 ≠ b.1)) (hp2 : T.Pairwise (fun a b => a.2 ≠ b.2)) :
    Fintype.card (Equiv.Perm α) ≤
      (Fintype.card α) ^ T.length * (RandomPermutation.extPerms T).card := by
  induction T with
  | nil => simp [RandomPermutation.extPerms_nil]
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    rcases List.pairwise_cons.mp hp1 with ⟨hx', hrest1⟩
    rcases List.pairwise_cons.mp hp2 with ⟨hy', hrest2⟩
    have hx : rest.lookup x = none :=
      RandomPermutation.lookup_eq_none_iff.mpr fun e he => Ne.symm (hx' e he)
    have hy : y ∈ RandomPermutation.unusedRange rest := by
      simp only [RandomPermutation.unusedRange, Finset.mem_filter, Finset.mem_univ, true_and]
      exact RandomPermutation.invLookup_eq_none_iff.mpr fun e he => Ne.symm (hy' e he)
    have hstep := RandomPermutation.card_extPerms_eq_card_unusedRange_mul hx hy
    have hcard : (RandomPermutation.unusedRange rest).card ≤ Fintype.card α :=
      (Finset.card_le_univ _).trans_eq (Finset.card_univ)
    calc Fintype.card (Equiv.Perm α)
        ≤ (Fintype.card α) ^ rest.length * (RandomPermutation.extPerms rest).card :=
          ih hrest1 hrest2
      _ = (Fintype.card α) ^ rest.length *
            ((RandomPermutation.unusedRange rest).card *
              (RandomPermutation.extPerms ((x, y) :: rest)).card) := by rw [hstep]
      _ ≤ (Fintype.card α) ^ rest.length *
            (Fintype.card α * (RandomPermutation.extPerms ((x, y) :: rest)).card) := by
          gcongr
      _ = (Fintype.card α) ^ ((x, y) :: rest).length *
            (RandomPermutation.extPerms ((x, y) :: rest)).card := by
          simp [pow_succ]; ring

/-- Extension probability lower bound for `PMF.uniformOfFintype (α → β)` on a key-distinct table
`T`: `1 ≤ |β|^{|T|} * Pr_{f ← U}[f agrees with T]`. -/
theorem indiff_one_le_card_pow_mul_extFuncs {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [Nonempty β]
    (T : List (α × β)) (hnodup : T.Pairwise (fun a b => a.1 ≠ b.1)) :
    (1 : ℝ≥0∞) ≤
      ((Fintype.card β : ℝ≥0∞) ^ T.length) *
        (PMF.uniformOfFintype (α → β)).toOuterMeasure {f | ∀ p ∈ T, f p.1 = p.2} := by
  classical
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hcard := indiff_card_extFuncs T hnodup
  have hne : (Fintype.card (α → β) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card (α → β) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hfilt : (Finset.univ.filter fun x : α → β => x ∈ {f : α → β | ∀ p ∈ T, f p.1 = p.2}) =
      Finset.univ.filter fun f : α → β => ∀ p ∈ T, f p.1 = p.2 := by
    ext f; simp
  rw [hfilt]
  have hcast : ((Fintype.card (α → β) : ℕ) : ℝ≥0∞) =
      (Fintype.card β : ℝ≥0∞) ^ T.length *
        ((Finset.univ.filter fun f : α → β => ∀ p ∈ T, f p.1 = p.2).card : ℝ≥0∞) := by
    exact_mod_cast hcard
  rw [← mul_assoc, ← hcast, ENNReal.mul_inv_cancel hne htop]

/-- Extension probability lower bound for `PMF.uniformOfFintype (Equiv.Perm α)` on a partial
bijection `T`: `1 ≤ |α|^{|T|} * Pr_{π ← Perm α}[π agrees with T]`. -/
theorem indiff_one_le_card_pow_mul_extPerms {α : Type} [Fintype α] [DecidableEq α]
    (T : RandomPermutation.Cache α)
    (hp1 : T.Pairwise (fun a b => a.1 ≠ b.1)) (hp2 : T.Pairwise (fun a b => a.2 ≠ b.2)) :
    (1 : ℝ≥0∞) ≤
      ((Fintype.card α : ℝ≥0∞) ^ T.length) *
        (PMF.uniformOfFintype (Equiv.Perm α)).toOuterMeasure
          {π | RandomPermutation.AgreesWith T π} := by
  classical
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
  have hfilt :
      (Finset.univ.filter fun x : Equiv.Perm α => x ∈ {π | RandomPermutation.AgreesWith T π}) =
        RandomPermutation.extPerms T := by
    ext π
    simp [RandomPermutation.mem_extPerms_iff]
  rw [hfilt]
  have hne : (Fintype.card (Equiv.Perm α) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htop : (Fintype.card (Equiv.Perm α) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hle : (Fintype.card (Equiv.Perm α) : ℝ≥0∞) ≤
      (Fintype.card α : ℝ≥0∞) ^ T.length * ((RandomPermutation.extPerms T).card : ℝ≥0∞) := by
    exact_mod_cast indiff_card_extPerms_mul_le T hp1 hp2
  calc (1 : ℝ≥0∞) = (Fintype.card (Equiv.Perm α) : ℝ≥0∞) * (Fintype.card (Equiv.Perm α) : ℝ≥0∞)⁻¹ :=
        (ENNReal.mul_inv_cancel hne htop).symm
    _ ≤ ((Fintype.card α : ℝ≥0∞) ^ T.length * ((RandomPermutation.extPerms T).card : ℝ≥0∞)) *
          (Fintype.card (Equiv.Perm α) : ℝ≥0∞)⁻¹ := mul_le_mul_of_nonneg_right hle zero_le
    _ = _ := by rw [mul_assoc]

end Cslib.Crypto
