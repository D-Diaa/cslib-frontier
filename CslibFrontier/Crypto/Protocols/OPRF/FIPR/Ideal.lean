/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Composition.HybridGame

/-!
# Ideal Oblivious Pseudorandom Function Functionalities and Sequential Reductions

Ideal two-party functionalities for oblivious pseudorandom functions (OPRFs) in the static
semi-honest MPC framework of `CslibFrontier.Crypto.Protocols.MPC`, motivated by
[FreedmanIshaiPinkasReingold2005]:

1. **Single-query, batched shared-key, and multi-key OPRF worlds** (`oprfSpec`, `batchOPRFSpec`,
   `multiKeyOPRFSpec` and their deterministic functionalities and memoryless oracle worlds): party
   `0` (sender) holds a key `k : K` (or vector `Fin n → K`), party `1` (receiver) holds an input
   `x : X` (or vector `Fin t → X`), party `0` receives `()`, and party `1` learns `F k x` (or the
   vector of evaluations).
2. **Sequential reductions** (`seqBatchOPRF`, `seqMultiKeyOPRF`): realize `t`-batched shared-key
   OPRF and `n`-instance independent-key OPRF from `t` (respectively `n`) sequential calls to
   `oprfSpec K X Y`, with exact execution laws and exact zero-error semi-honest privacy across all
   four static coalitions `I : Finset (Fin 2)`.

## Scope and modeling boundaries

All results in this module are exact `PMF` distributional identities in the static semi-honest
model of `CslibFrontier.Crypto.Protocols.MPC` against arbitrary unbounded distinguishers, with
unrestricted `ProbComp` simulators (no `IsPPTOn` efficiency certificates).

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.oprfSpec`, `Cslib.Crypto.Protocols.OPRF.FIPR.oprfAnswer`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfFunctionality`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfWorld`: single-query ideal OPRF specification, outputs,
  functionality, and oracle world.
* `Cslib.Crypto.Protocols.OPRF.FIPR.batchOPRFSpec`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.batchOPRFAnswer`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.batchOPRFFunctionality`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.batchOPRFWorld`: `t`-batched shared-key OPRF specification,
  outputs, functionality, and oracle world.
* `Cslib.Crypto.Protocols.OPRF.FIPR.multiKeyOPRFSpec`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.multiKeyOPRFAnswer`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.multiKeyOPRFFunctionality`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.multiKeyOPRFWorld`: `n`-instance independent-key OPRF
  specification, outputs, functionality, and oracle world.
* `Cslib.Crypto.Protocols.OPRF.FIPR.seqOPRFSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.seqOPRFSteps`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.seqOPRFReceived`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfVecAnswerOfRounds`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.oprfVecRoundAnswers`: sequential `oprfSpec` call combinators.
* `Cslib.Crypto.Protocols.OPRF.FIPR.seqBatchOPRF`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.seqBatchOPRFSim`: sequential `t`-call realization of
  `batchOPRFFunctionality` and its all-coalition simulator.
* `Cslib.Crypto.Protocols.OPRF.FIPR.seqMultiKeyOPRF`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.seqMultiKeyOPRFSim`: sequential `n`-call realization of
  `multiKeyOPRFFunctionality` and its all-coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.oracleRounds_seqOPRFSchedule`: static oracle-round count of
  `seqOPRFSchedule t K X Y`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.evalWith_seqBatchOPRF`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_seqBatchOPRF`: exact execution law
  and zero-error semi-honest privacy of `seqBatchOPRF` across all coalitions.
* `Cslib.Crypto.Protocols.OPRF.FIPR.evalWith_seqMultiKeyOPRF`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.perfectSemiHonestPrivate_seqMultiKeyOPRF`: exact execution law
  and zero-error semi-honest privacy of `seqMultiKeyOPRF` across all coalitions.

## References

* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto.Protocols.MPC Cslib.Probability

/-! ### Ideal OPRF specifications and functionalities -/

/-- Two-party ideal oracle specification for single-query OPRF evaluation. -/
@[expose, reducible] def oprfSpec (K X Y : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases K (fun _ => X)
  Answer _ := Fin.cases Unit (fun _ => Y)

/-- Deterministic outputs of the ideal single-query OPRF functionality for `F : K → X → Y`. -/
@[expose] def oprfAnswer {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (oprfSpec K X Y).Query () i) :
    (i : Fin 2) → (oprfSpec K X Y).Answer () i :=
  Fin.cases (motive := fun i => (oprfSpec K X Y).Answer () i) () (fun _ => F (x 0) (x 1))

/-- Ideal two-party functionality for single-query OPRF evaluation of `F`. -/
@[expose] def oprfFunctionality {K X Y : Type} (F : K → X → Y) :
    Functionality 2 ((oprfSpec K X Y).Query ()) ((oprfSpec K X Y).Answer ()) :=
  Functionality.ofDeterministic (oprfAnswer F)

/-- Ideal memoryless oracle world of `oprfSpec K X Y` realizing `F`. -/
@[expose] def oprfWorld {K X Y : Type} (F : K → X → Y) : MultiOracleWorld (oprfSpec K X Y) :=
  fun _ => oprfFunctionality F

/-- Two-party ideal oracle specification for `t`-batched shared-key OPRF evaluation. -/
@[expose, reducible] def batchOPRFSpec (t : ℕ) (K X Y : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases K (fun _ => Fin t → X)
  Answer _ := Fin.cases Unit (fun _ => Fin t → Y)

/-- Deterministic outputs of the ideal `t`-batched shared-key OPRF functionality. -/
@[expose] def batchOPRFAnswer {t : ℕ} {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (batchOPRFSpec t K X Y).Query () i) :
    (i : Fin 2) → (batchOPRFSpec t K X Y).Answer () i :=
  Fin.cases (motive := fun i => (batchOPRFSpec t K X Y).Answer () i) ()
    (fun _ j => F (x 0) (x 1 j))

/-- Ideal two-party functionality for `t`-batched shared-key OPRF evaluation. -/
@[expose] def batchOPRFFunctionality {t : ℕ} {K X Y : Type} (F : K → X → Y) :
    Functionality 2 ((batchOPRFSpec t K X Y).Query ()) ((batchOPRFSpec t K X Y).Answer ()) :=
  Functionality.ofDeterministic (batchOPRFAnswer (t := t) F)

/-- Ideal memoryless oracle world of `batchOPRFSpec t K X Y` realizing `F`. -/
@[expose] def batchOPRFWorld {t : ℕ} {K X Y : Type} (F : K → X → Y) :
    MultiOracleWorld (batchOPRFSpec t K X Y) :=
  fun _ => batchOPRFFunctionality F

/-- Two-party ideal oracle specification for `n`-instance independent-key OPRF evaluation. -/
@[expose, reducible] def multiKeyOPRFSpec (n : ℕ) (K X Y : Type) : MultiOracleSpec where
  Op := Unit
  arity _ := 2
  Query _ := Fin.cases (Fin n → K) (fun _ => Fin n → X)
  Answer _ := Fin.cases Unit (fun _ => Fin n → Y)

/-- Deterministic outputs of the ideal `n`-instance independent-key OPRF functionality. -/
@[expose] def multiKeyOPRFAnswer {n : ℕ} {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (multiKeyOPRFSpec n K X Y).Query () i) :
    (i : Fin 2) → (multiKeyOPRFSpec n K X Y).Answer () i :=
  Fin.cases (motive := fun i => (multiKeyOPRFSpec n K X Y).Answer () i) ()
    (fun _ j => F (x 0 j) (x 1 j))

/-- Ideal two-party functionality for `n`-instance independent-key OPRF evaluation. -/
@[expose] def multiKeyOPRFFunctionality {n : ℕ} {K X Y : Type} (F : K → X → Y) :
    Functionality 2 ((multiKeyOPRFSpec n K X Y).Query ())
      ((multiKeyOPRFSpec n K X Y).Answer ()) :=
  Functionality.ofDeterministic (multiKeyOPRFAnswer (n := n) F)

/-- Ideal memoryless oracle world of `multiKeyOPRFSpec n K X Y` realizing `F`. -/
@[expose] def multiKeyOPRFWorld {n : ℕ} {K X Y : Type} (F : K → X → Y) :
    MultiOracleWorld (multiKeyOPRFSpec n K X Y) :=
  fun _ => multiKeyOPRFFunctionality F

/-! ### Sequential batch and multi-key OPRF realizations -/

/-- Schedule of `t` sequential single-query OPRF oracle calls between party `0` and party `1`. -/
abbrev seqOPRFSchedule (t : ℕ) (K X Y : Type) : Schedule 2 (oprfSpec K X Y) :=
  List.replicate t (.oracle () (Function.Embedding.refl (Fin 2)))

/-- Static oracle-round count of `seqOPRFSchedule t K X Y`. -/
theorem oracleRounds_seqOPRFSchedule (t : ℕ) (K X Y : Type) :
    (seqOPRFSchedule t K X Y).oracleRounds = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change Schedule.oracleRounds (List.replicate (t + 1) _) = t + 1
    rw [List.replicate_succ, Schedule.oracleRounds, ih, add_comm]

/-- `t` sequential single-query OPRF steps driven by `query` and finalized by `output`. -/
@[expose] def seqOPRFSteps {K X Y : Type} {Out : Fin 2 → Type} :
    (t : ℕ) → {State : Fin 2 → Type} →
    (Fin t → (s : Fin 2) → State s → (oprfSpec K X Y).Query () s) →
    ((s : Fin 2) → State s → (Fin t → (oprfSpec K X Y).Answer () s) → Out s) →
    Steps State Out (seqOPRFSchedule t K X Y)
  | 0, _, _, output => .done fun s st => output s st Fin.elim0
  | t + 1, _, query, output =>
    Steps.oracle (spec := oprfSpec K X Y) (op := ()) (parties := Function.Embedding.refl (Fin 2))
      (fun s st => query 0 s st)
      (seqOPRFSteps t (fun j s st => query j.succ s st.1)
        fun s st ans => output s st.1 (Fin.cons (st.2 s rfl) ans))

/-- Received transcript of party `i` along `seqOPRFSchedule t K X Y`. -/
@[expose] def seqOPRFReceived {K X Y : Type} : (t : ℕ) → (i : Fin 2) →
    (Fin t → (oprfSpec K X Y).Answer () i) → (seqOPRFSchedule t K X Y).Received i
  | 0, _, _ => ()
  | t + 1, i, ans =>
    (fun s hs => (show s = i from hs) ▸ ans 0, seqOPRFReceived t i fun j => ans j.succ)

private theorem evalWith_seqOPRFSteps {K X Y : Type} {Out : Fin 2 → Type} (F : K → X → Y)
    (t : ℕ) {State : Fin 2 → Type}
    (query : Fin t → (s : Fin 2) → State s → (oprfSpec K X Y).Query () s)
    (output : (s : Fin 2) → State s → (Fin t → (oprfSpec K X Y).Answer () s) → Out s)
    (st : (i : Fin 2) → State i) :
    (seqOPRFSteps t query output).evalWith (oprfWorld F) st =
      PMF.pure fun i => seqOPRFReceived t i fun j =>
        oprfAnswer F (fun s => query j s (st s)) i := by
  induction t generalizing State with
  | zero => rfl
  | succ t ih =>
    rw [seqOPRFSteps, Steps.evalWith_oracle]
    simp only [oprfWorld, oprfFunctionality, Functionality.ofDeterministic, ProbComp.eval_pure,
      PMF.pure_bind, ih, PMF.pure_map]
    refine congrArg PMF.pure (funext fun i => Prod.ext (funext fun s => funext fun hs => ?_) rfl)
    subst hs
    rfl

private theorem outputAt_seqOPRFSteps {K X Y : Type} {Out : Fin 2 → Type}
    (t : ℕ) {State : Fin 2 → Type}
    (query : Fin t → (s : Fin 2) → State s → (oprfSpec K X Y).Query () s)
    (output : (s : Fin 2) → State s → (Fin t → (oprfSpec K X Y).Answer () s) → Out s)
    (i : Fin 2) (st : State i) (ans : Fin t → (oprfSpec K X Y).Answer () i) :
    (seqOPRFSteps t query output).outputAt i st (seqOPRFReceived t i ans) = output i st ans := by
  induction t generalizing State with
  | zero => exact congrArg (output i st) (funext fun j => j.elim0)
  | succ t ih =>
    rw [seqOPRFSteps, seqOPRFReceived, Steps.outputAt, ih]
    exact congrArg (output i st) (Fin.cons_self_tail ans)

/-- Assemble a `t`-vector OPRF answer from `t` single-query answers. -/
@[expose] def oprfVecAnswerOfRounds {t : ℕ} {K X Y : Type} (s : Fin 2) :
    (Fin t → (oprfSpec K X Y).Answer () s) → (batchOPRFSpec t K X Y).Answer () s :=
  Fin.cases (motive := fun s => (Fin t → (oprfSpec K X Y).Answer () s) →
      (batchOPRFSpec t K X Y).Answer () s) (fun _ => ()) (fun _ ans => ans) s

/-- Unpack per-round `oprfSpec` answers from a `t`-vector OPRF output. -/
@[expose] def oprfVecRoundAnswers {t : ℕ} {K X Y : Type} (s : Fin 2) :
    (batchOPRFSpec t K X Y).Answer () s → Fin t → (oprfSpec K X Y).Answer () s :=
  Fin.cases (motive := fun s => (batchOPRFSpec t K X Y).Answer () s →
      Fin t → (oprfSpec K X Y).Answer () s) (fun _ _ => ()) (fun _ y => y) s

private theorem evalWith_seqOPRFVec {t : ℕ} {K X Y : Type} {In : Fin 2 → Type} (F : K → X → Y)
    (query : Fin t → (s : Fin 2) → In s × Unit → (oprfSpec K X Y).Query () s)
    (ans : ((i : Fin 2) → In i) → (i : Fin 2) → (batchOPRFSpec t K X Y).Answer () i)
    (hq : ∀ x i, (fun j => oprfAnswer F (fun s => query j s (x s, ())) i) =
      oprfVecRoundAnswers i (ans x i)) (x : (i : Fin 2) → In i) :
    ({ sampleCoins := fun _ => pure (),
       steps := seqOPRFSteps t query (fun s _ a => oprfVecAnswerOfRounds s a) :
       Protocol 2 (oprfSpec K X Y) (seqOPRFSchedule t K X Y) In (fun _ => Unit)
         ((batchOPRFSpec t K X Y).Answer ()) }).evalWith (oprfWorld F) x =
      PMF.pure
        (fun i => ⟨x i, (), seqOPRFReceived t i (oprfVecRoundAnswers i (ans x i))⟩, ans x) := by
  rw [Protocol.evalWith_eq, ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [evalWith_seqOPRFSteps, PMF.pure_map, hq]
  exact congrArg PMF.pure (Prod.ext rfl (funext fun i =>
    (outputAt_seqOPRFSteps t _ _ i _ _).trans (by induction i using Fin.cases <;> rfl)))

/-- Realize `t`-batched shared-key OPRF by `t` sequential calls to `oprfSpec K X Y`. -/
@[expose] def seqBatchOPRF (t : ℕ) (K X Y : Type) :
    Protocol 2 (oprfSpec K X Y) (seqOPRFSchedule t K X Y) ((batchOPRFSpec t K X Y).Query ())
      (fun _ => Unit) ((batchOPRFSpec t K X Y).Answer ()) where
  sampleCoins _ := pure ()
  steps := seqOPRFSteps t (fun j s => Fin.cases (motive := fun s =>
      (batchOPRFSpec t K X Y).Query () s × Unit → (oprfSpec K X Y).Query () s)
      (fun st => st.1) (fun _ st => st.1 j) s) (fun s _ ans => oprfVecAnswerOfRounds s ans)

/-- Exact all-coalition simulator for `seqBatchOPRF`. -/
@[expose] def seqBatchOPRFSim (t : ℕ) (K X Y : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqOPRFSchedule t K X Y) ((batchOPRFSpec t K X Y).Query ())
      (fun _ => Unit) ((batchOPRFSpec t K X Y).Answer ()) I :=
  fun x y => pure fun i => ⟨x i, (), seqOPRFReceived t i.val (oprfVecRoundAnswers i.val (y i))⟩

/-- Exact execution law of `seqBatchOPRF t K X Y` in `oprfWorld F`. -/
theorem evalWith_seqBatchOPRF (t : ℕ) {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (batchOPRFSpec t K X Y).Query () i) :
    (seqBatchOPRF t K X Y).evalWith (oprfWorld F) x =
      PMF.pure (fun i => ⟨x i, (), seqOPRFReceived t i
        (oprfVecRoundAnswers i (batchOPRFAnswer (t := t) F x i))⟩,
        batchOPRFAnswer (t := t) F x) :=
  evalWith_seqOPRFVec F _ (batchOPRFAnswer F)
    (fun _ i => by induction i using Fin.cases with | zero => rfl | succ i => fin_cases i; rfl) x

/-- Exact zero-error semi-honest privacy of `seqBatchOPRF` in `oprfWorld F` across all static
coalitions `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_seqBatchOPRF (t : ℕ) {K X Y : Type} (F : K → X → Y) :
    PerfectSemiHonestPrivate (seqBatchOPRF t K X Y) (oprfWorld F)
      (batchOPRFFunctionality (t := t) F) (seqBatchOPRFSim t K X Y) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, evalWith_seqBatchOPRF]
  simp only [batchOPRFFunctionality, Functionality.ofDeterministic, seqBatchOPRFSim,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map]
  rfl

/-- Realize `n`-instance independent-key OPRF by `n` sequential calls to `oprfSpec K X Y`. -/
@[expose] def seqMultiKeyOPRF (n : ℕ) (K X Y : Type) :
    Protocol 2 (oprfSpec K X Y) (seqOPRFSchedule n K X Y) ((multiKeyOPRFSpec n K X Y).Query ())
      (fun _ => Unit) ((multiKeyOPRFSpec n K X Y).Answer ()) where
  sampleCoins _ := pure ()
  steps := seqOPRFSteps n (fun j s => Fin.cases (motive := fun s =>
      (multiKeyOPRFSpec n K X Y).Query () s × Unit → (oprfSpec K X Y).Query () s)
      (fun st => st.1 j) (fun _ st => st.1 j) s) (fun s _ ans => oprfVecAnswerOfRounds s ans)

/-- Exact all-coalition simulator for `seqMultiKeyOPRF`. -/
@[expose] def seqMultiKeyOPRFSim (n : ℕ) (K X Y : Type) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqOPRFSchedule n K X Y) ((multiKeyOPRFSpec n K X Y).Query ())
      (fun _ => Unit) ((multiKeyOPRFSpec n K X Y).Answer ()) I :=
  fun x y => pure fun i => ⟨x i, (), seqOPRFReceived n i.val (oprfVecRoundAnswers i.val (y i))⟩

/-- Exact execution law of `seqMultiKeyOPRF n K X Y` in `oprfWorld F`. -/
theorem evalWith_seqMultiKeyOPRF (n : ℕ) {K X Y : Type} (F : K → X → Y)
    (x : (i : Fin 2) → (multiKeyOPRFSpec n K X Y).Query () i) :
    (seqMultiKeyOPRF n K X Y).evalWith (oprfWorld F) x =
      PMF.pure (fun i => ⟨x i, (), seqOPRFReceived n i
        (oprfVecRoundAnswers i (multiKeyOPRFAnswer (n := n) F x i))⟩,
        multiKeyOPRFAnswer (n := n) F x) :=
  evalWith_seqOPRFVec F _ (multiKeyOPRFAnswer F)
    (fun _ i => by induction i using Fin.cases with | zero => rfl | succ i => fin_cases i; rfl) x

/-- Exact zero-error semi-honest privacy of `seqMultiKeyOPRF` in `oprfWorld F` across all static
coalitions `I : Finset (Fin 2)`. -/
theorem perfectSemiHonestPrivate_seqMultiKeyOPRF (n : ℕ) {K X Y : Type} (F : K → X → Y) :
    PerfectSemiHonestPrivate (seqMultiKeyOPRF n K X Y) (oprfWorld F)
      (multiKeyOPRFFunctionality (n := n) F) (seqMultiKeyOPRFSim n K X Y) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, evalWith_seqMultiKeyOPRF]
  simp only [multiKeyOPRFFunctionality, Functionality.ofDeterministic, seqMultiKeyOPRFSim,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map, Prod.map]
  rfl

end Cslib.Crypto.Protocols.OPRF.FIPR
