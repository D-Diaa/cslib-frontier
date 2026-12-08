/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Active SPDZ Online-Phase Simulation with Abort

Extends `CslibFrontier.Crypto.Protocols.MPC.SPDZCircuit` from passive honest-opening privacy to
active simulation with abort against static-corruption dishonest-majority coalitions
`I ≠ Finset.univ` (`|I| ≤ m - 1`) in the authenticated-preprocessing hybrid
([DamgardPastroSmartZakarias2012], [DamgardKellerLarraiaPastroSchollSmart2013]).

## Model and scope

* **Authenticated preprocessing (`sampleAuthShare`):** samples a uniform global MAC key
  `alpha ← U(ZMod q)` with uniform additive key shares `keyShares`, fresh additive value and MAC
  shares for each circuit input `x i` (`delta = 0`), and fresh authenticated Beaver triples via
  `sampleCircuitTriples`.
* **Active additive-error adversary (`AuthCircuitActiveAdversary`):** chooses static additive
  opening errors `mulShifts` on every multiplication gate's opened mask pair `(d_g, e_g)` and
  `outShifts` on every opened circuit output, plus a **transcript-and-weight-adaptive** additive
  shift `deltaShift` on the corrupt parties' `MACCheck` residual sum (allowed to depend on the
  corrupt key shares, corrupt input shares, corrupt triple shares, all `m` parties' honest
  multiplication-mask shares `mulMsgs`, corrupt output shares, and the public `MACCheck` weights).
* **Batch `MACCheck` acceptance:** checks `(∑ i, checkResidual (checkIn i)) + deltaShift = 0` on
  `circuitPartyCheckInput`, directly reusing `sum_checkResidual_add_eq_zero_iff` and
  `eval_macCheckSoundnessGame_le` (the commit-then-open transport of `macCheckProtocol`, individual
  honest residuals, and honest output-opening shares are abstracted out of `AuthCircuitActiveView`).

## Main definitions

* `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitActiveTranscript`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitActiveAdversary`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.AuthCircuitActiveView`: corrupt pre-check transcript, active
  additive-error adversary, and full active view with optional honest output (`none` = abort).
* `Cslib.Crypto.Protocols.MPC.SPDZ.sampleAuthShare`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzActiveReal`,
  `Cslib.Crypto.Protocols.MPC.SPDZ.spdzActiveSim`: authenticated input sampler, real active SPDZ
  online execution, and ideal-world simulator with abort (given only `y = C.eval x` and `adv`).

## Main results

* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_spdzActiveReal_eq_sim_of_zero_shifts`: when
  `mulShifts = 0` and `outShifts = 0`, real and simulated distributions are identical (zero error,
  for every `[NeZero q]`).
* `Cslib.Crypto.Protocols.MPC.SPDZ.eval_spdzActiveSim_eq_map_abort_of_ne_zero`: when any opening
  shift is nonzero, the ideal distribution equals the real distribution with `outcome` replaced by
  `none`.
* `Cslib.Crypto.Protocols.MPC.SPDZ.toOuterMeasure_spdzActiveReal_accept_le`: when any opening
  shift is nonzero and `q` is prime, acceptance probability is at most `2 / q`, independent of
  circuit size.
* `Cslib.Crypto.Protocols.MPC.SPDZ.spdzActiveReal_closeTo_sim`: statistical distance (`CloseTo`)
  between real execution and ideal execution with abort is at most `2 / q`.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.SPDZ

open scoped BigOperators ENNReal
open Cslib Cslib.Circuits Cslib.Probability

/-- Pre-`MACCheck` online transcript visible to coalition `I`: corrupt additive shares of the
global MAC key `alpha`, corrupt authenticated input shares, and the online circuit trace
(`corruptTriples`, all `m` parties' honest multiplication-mask shares `mulMsgs`, and
`corruptOutputs`). -/
@[ext] structure AuthCircuitActiveTranscript {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Corrupted parties' additive shares of the global MAC key `alpha`. -/
  corruptKeyShares : I → ZMod q
  /-- Corrupted parties' authenticated input shares. -/
  corruptInputs : Fin inCount → CorruptAuthShare I q
  /-- Corrupted triple shares, all parties' honest mask-opening shares, and corrupt outputs. -/
  trace : AuthCircuitOnlineTrace C I

/-- Active additive-error adversary for SPDZ online evaluation of `C` corrupting coalition `I`:
static additive errors `mulShifts` / `outShifts` on opened masks and outputs, and an adaptive
residual shift `deltaShift` that may depend on the full corrupt transcript and public `MACCheck`
weights. -/
structure AuthCircuitActiveAdversary {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Static additive errors added to each multiplication gate's opened mask pair `(d_g, e_g)`. -/
  mulShifts : ProgramMulGate C.program → ZMod q × ZMod q
  /-- Static additive errors added to each opened circuit output. -/
  outShifts : Fin outCount → ZMod q
  /-- Residual shift added to the `MACCheck` residual sum, adaptive in transcript and weights. -/
  deltaShift : AuthCircuitActiveTranscript C I → (Fin (circuitBatchLen C) → ZMod q) → ZMod q

/-- Full joint view of the active SPDZ online execution: the corrupt pre-check transcript, the
uniform public `MACCheck` weights, and the honest parties' outcome (`some y` on accept, `none` on
abort). -/
@[ext] structure AuthCircuitActiveView {q inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {m : ℕ} (I : Finset (Fin m)) where
  /-- Corrupt pre-check online transcript. -/
  transcript : AuthCircuitActiveTranscript C I
  /-- Uniform public weights used in batch `MACCheck`. -/
  macWeights : Fin (circuitBatchLen C) → ZMod q
  /-- Honest parties' output (`none` on abort). -/
  outcome : Option (Fin outCount → ZMod q)

/-- Replace the honest parties' outcome with an abort (`none`). -/
@[expose] def AuthCircuitActiveView.abort {q m inCount outCount : ℕ}
    {C : Circuit (arithSignature (ZMod q)) inCount outCount} {I : Finset (Fin m)}
    (v : AuthCircuitActiveView C I) : AuthCircuitActiveView C I :=
  { v with outcome := none }

/-- Sample a fresh uniform authenticated sharing of scalar `s` under MAC key `alpha` (`delta = 0`).
-/
@[expose] noncomputable def sampleAuthShare (q m : ℕ) [NeZero q] (alpha s : ZMod q) :
    ProbComp (AuthShare q m) := do
  let valShares ← ProbComp.sampleAdditiveShares m s
  let macShares ← ProbComp.sampleAdditiveShares m (alpha * s)
  return ⟨0, valShares, macShares⟩

private noncomputable def sampleSimAuthShare (q m : ℕ) [NeZero q] (I : Finset (Fin m)) :
    ProbComp (CorruptAuthShare I q) := do
  let valShares ← ProbComp.uniform (I → ZMod q)
  let macShares ← ProbComp.uniform (I → ZMod q)
  return ⟨0, valShares, macShares⟩

private theorem mem_support_sampleAuthShare {q m : ℕ} [NeZero q] [NeZero m]
    (alpha s : ZMod q) {a : AuthShare q m}
    (ha : a ∈ (ProbComp.eval (sampleAuthShare q m alpha s)).support) :
    a.Valid alpha ∧ a.secret = s ∧ a.delta = 0 := by
  supp_cases ha [sampleAuthShare, ProbComp.mem_support_sampleAdditiveShares_iff] with
    ⟨v, hv, g, hg, rfl⟩
  refine ⟨?_, hv, rfl⟩
  simp [AuthShare.Valid, AuthShare.macSum, AuthShare.secret, hv, hg]

private theorem map_ofAuthShare_sampleAuthShare {q m : ℕ} [NeZero q] [NeZero m]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha s : ZMod q) :
    (ProbComp.eval (sampleAuthShare q m alpha s)).map (CorruptAuthShare.ofAuthShare I) =
      ProbComp.eval (sampleSimAuthShare q m I) := by
  have hstep (t : ZMod q) {α : Type} (f : (I → ZMod q) → PMF α) :
      (ProbComp.eval (ProbComp.sampleAdditiveShares m t)).bind (fun x => f (I.restrict x)) =
        (PMF.uniformOfFintype (I → ZMod q)).bind f := by
    rw [← ProbComp.eval_restrict_sampleAdditiveShares I hI t, PMF.bind_map]
    rfl
  simp only [sampleAuthShare, sampleSimAuthShare, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map, CorruptAuthShare.ofAuthShare]
  rw [hstep s (fun v => (ProbComp.eval (ProbComp.sampleAdditiveShares m (alpha * s))).bind fun g =>
    PMF.pure ({ delta := 0, valShares := v, macShares := I.restrict g } : CorruptAuthShare I q))]
  refine congrArg (PMF.bind _) (funext fun v => ?_)
  exact hstep (alpha * s)
    (fun g => PMF.pure ({ delta := 0, valShares := v, macShares := g } : CorruptAuthShare I q))

/-- Canonical batch error vector induced by `(mulShifts, outShifts)` (independent of inputs and
triples). -/
private noncomputable def shiftBatchError {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) : Fin (circuitBatchLen C) → ZMod q :=
  let zeroShare : AuthShare q m := ⟨0, 0, 0⟩
  let zeroTriple : AuthTriple q m := ⟨zeroShare, zeroShare, zeroShare⟩
  circuitBatchError (evalAuthCircuitWith C (fun _ => zeroShare) (fun _ => zeroTriple)
    mulShifts outShifts)

private theorem shiftBatchError_eq_circuitBatchError {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (inputs : Fin inCount → AuthShare q m)
    (triples : ProgramMulGate C.program → AuthTriple q m)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) :
    circuitBatchError (evalAuthCircuitWith C inputs triples mulShifts outShifts) =
      shiftBatchError (m := m) C mulShifts outShifts :=
  circuitBatchError_congr C inputs _ triples _ mulShifts outShifts

private theorem shiftBatchError_eq_zero_iff {q m inCount outCount : ℕ}
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q) :
    shiftBatchError (m := m) C mulShifts outShifts = 0 ↔
      mulShifts = (fun _ => (0, 0)) ∧ outShifts = (fun _ => 0) :=
  circuitBatchError_eq_zero_iff C _ _ mulShifts outShifts

private noncomputable def spdzActiveSimTranscript {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m))
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    ProbComp (AuthCircuitActiveTranscript C I) := do
  let corruptKeyShares ← ProbComp.uniform (I → ZMod q)
  let corruptInputs ← ProbComp.sampleEach fun (_ : Fin inCount) => sampleSimAuthShare q m I
  let trace ← spdzOnlineTraceSimWith C I corruptInputs mulShifts
  return { corruptKeyShares, corruptInputs, trace }

private theorem map_realTranscript_eq_sim {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (alpha : ZMod q)
    (x : Fin inCount → ZMod q)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q) :
    ProbComp.eval (do
      let keyShares ← ProbComp.sampleAdditiveShares m alpha
      let inputs ← ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i)
      let triples ← sampleCircuitTriples q m C alpha
      return ({
        corruptKeyShares := I.restrict keyShares
        corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
        trace := authCircuitOnlineTraceOf C I inputs triples mulShifts
      } : AuthCircuitActiveTranscript C I)) =
      ProbComp.eval (spdzActiveSimTranscript C I mulShifts) := by
  have hkey : ∀ {α : Type} (f : (I → ZMod q) → PMF α),
      (ProbComp.eval (ProbComp.sampleAdditiveShares m alpha)).bind (fun k => f (I.restrict k)) =
        (PMF.uniformOfFintype (I → ZMod q)).bind f := fun f => by
    rw [← ProbComp.eval_restrict_sampleAdditiveShares I hI alpha, PMF.bind_map]
    rfl
  have hinp :
      (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).map
          (fun inputs i => CorruptAuthShare.ofAuthShare I (inputs i)) =
        ProbComp.eval (ProbComp.sampleEach fun (_ : Fin inCount) => sampleSimAuthShare q m I) := by
    simp only [ProbComp.eval_sampleEach]
    rw [← PMF.pi_map]
    congr 1
    funext i
    exact map_ofAuthShare_sampleAuthShare I hI alpha (x i)
  simp only [spdzActiveSimTranscript, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [hkey (fun kI =>
    (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).bind
      fun inputs =>
      (ProbComp.eval (sampleCircuitTriples q m C alpha)).bind fun triples =>
        PMF.pure ({
          corruptKeyShares := kI
          corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
          trace := authCircuitOnlineTraceOf C I inputs triples mulShifts
        } : AuthCircuitActiveTranscript C I))]
  refine congrArg (PMF.bind _) (funext fun kI => ?_)
  have htr : ∀ inputs : Fin inCount → AuthShare q m,
      (ProbComp.eval (sampleCircuitTriples q m C alpha)).bind
          (fun triples => PMF.pure ({
            corruptKeyShares := kI
            corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
            trace := authCircuitOnlineTraceOf C I inputs triples mulShifts
          } : AuthCircuitActiveTranscript C I)) =
        (ProbComp.eval (spdzOnlineTraceSimWith C I
          (fun i => CorruptAuthShare.ofAuthShare I (inputs i)) mulShifts)).map
          (fun trace => { corruptKeyShares := kI
                          corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
                          trace := trace }) := by
    intro inputs
    rw [← map_authCircuitOnlineTraceOf_eq_simWith C I hI alpha inputs mulShifts, PMF.map_comp]
    rfl
  simp_rw [htr]
  change (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).bind
      ((fun ci => (ProbComp.eval (spdzOnlineTraceSimWith C I ci mulShifts)).map
        fun trace => ({ corruptKeyShares := kI, corruptInputs := ci, trace } :
          AuthCircuitActiveTranscript C I)) ∘
        fun inputs i => CorruptAuthShare.ofAuthShare I (inputs i)) = _
  rw [← PMF.bind_map, hinp]
  rfl

/-- Real active SPDZ online execution for circuit `C`, coalition `I`, private inputs `x`, and
active additive-error adversary `adv`, in the authenticated-preprocessing hybrid. -/
@[expose] noncomputable def spdzActiveReal {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitActiveAdversary C I) : ProbComp (AuthCircuitActiveView C I) := do
  let alpha ← ProbComp.uniform (ZMod q)
  let keyShares ← ProbComp.sampleAdditiveShares m alpha
  let inputs ← ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i)
  let triples ← sampleCircuitTriples q m C alpha
  let weights ← ProbComp.uniform (Fin (circuitBatchLen C) → ZMod q)
  let res := evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts
  let tr : AuthCircuitActiveTranscript C I :=
    { corruptKeyShares := I.restrict keyShares
      corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
      trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts }
  let checkIn := circuitPartyCheckInput res keyShares weights
  let ok := decide ((∑ i : Fin m, checkResidual (checkIn i)) + adv.deltaShift tr weights = 0)
  return {
    transcript := tr
    macWeights := weights
    outcome := if ok then some res.openedOutputs else none }

/-- Ideal-world SPDZ simulator with abort for coalition `I`: given ONLY the ideal circuit output
`y` and `adv` (no access to honest inputs `x` or the MAC key `alpha`), simulates the transcript and
weights, delivering `some y` iff all opening shifts vanish and `adv.deltaShift tr weights = 0`, and
aborting (`none`) otherwise. -/
noncomputable def spdzActiveSim {q m inCount outCount : ℕ} [NeZero q]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (y : Fin outCount → ZMod q)
    (adv : AuthCircuitActiveAdversary C I) : ProbComp (AuthCircuitActiveView C I) := do
  let tr ← spdzActiveSimTranscript C I adv.mulShifts
  let weights ← ProbComp.uniform (Fin (circuitBatchLen C) → ZMod q)
  let ok := decide (shiftBatchError (m := m) C adv.mulShifts adv.outShifts = 0 ∧
    adv.deltaShift tr weights = 0)
  return {
    transcript := tr
    macWeights := weights
    outcome := if ok then some y else none }

private theorem real_ok_iff_on_support {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    {alpha : ZMod q} {keyShares : Fin m → ZMod q}
    {inputs : Fin inCount → AuthShare q m}
    {triples : ProgramMulGate C.program → AuthTriple q m}
    (x : Fin inCount → ZMod q)
    (mulShifts : ProgramMulGate C.program → ZMod q × ZMod q)
    (outShifts : Fin outCount → ZMod q)
    (weights : Fin (circuitBatchLen C) → ZMod q)
    (deltaOpen : ZMod q)
    (hk : keyShares ∈ (ProbComp.eval (ProbComp.sampleAdditiveShares m alpha)).support)
    (hi : inputs ∈ (ProbComp.eval (ProbComp.sampleEach fun i =>
      sampleAuthShare q m alpha (x i))).support)
    (ht : triples ∈ (ProbComp.eval (sampleCircuitTriples q m C alpha)).support) :
    let res := evalAuthCircuitWith C inputs triples mulShifts outShifts
    ((∑ i : Fin m, checkResidual (circuitPartyCheckInput res keyShares weights i)) +
        deltaOpen = 0) ↔
      alpha * linearCombAddHom (shiftBatchError (m := m) C mulShifts outShifts) weights =
        deltaOpen := by
  have hkey : (∑ i : Fin m, keyShares i) = alpha :=
    (ProbComp.mem_support_sampleAdditiveShares_iff alpha keyShares).mp hk
  have hinputs : ∀ i, (inputs i).Valid alpha := fun i => by
    simp only [ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at hi
    exact (mem_support_sampleAuthShare alpha (x i) (hi i)).1
  have htriples : ∀ g, (triples g).Valid alpha := fun g =>
    mem_support_sampleCircuitTriples_valid C alpha ht g
  have hauth := circuitPartyCheckInput_authenticFor C inputs triples mulShifts outShifts
    keyShares weights hinputs htriples hkey
  dsimp only at hauth ⊢
  rw [sum_checkResidual_add_eq_zero_iff hauth deltaOpen]
  have herr : (fun l => (circuitBatchOpened
      (evalAuthCircuitWith C inputs triples mulShifts outShifts) l).value -
      (circuitBatchShares
        (evalAuthCircuitWith C inputs triples mulShifts outShifts) l).secret) =
      shiftBatchError (m := m) C mulShifts outShifts := by
    rw [← shiftBatchError_eq_circuitBatchError C inputs triples mulShifts outShifts]
    exact funext fun l => (circuitBatchError_apply _ l).symm
  rw [herr]

/-- **Exact simulation when opening shifts vanish:** if `adv.mulShifts = 0` and
`adv.outShifts = 0`, `spdzActiveReal` and `spdzActiveSim` induce the exact same distribution
(zero statistical distance, for every `[NeZero q]`). -/
theorem eval_spdzActiveReal_eq_sim_of_zero_shifts {q m inCount outCount : ℕ} [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitActiveAdversary C I)
    (hmul : adv.mulShifts = fun _ => (0, 0)) (hout : adv.outShifts = fun _ => 0) :
    ProbComp.eval (spdzActiveReal C I x adv) =
      ProbComp.eval (spdzActiveSim C I
        (C.eval (arithInterpretation (ZMod q)) x) adv) := by
  have herr0 : shiftBatchError (m := m) C adv.mulShifts adv.outShifts = 0 :=
    (shiftBatchError_eq_zero_iff C adv.mulShifts adv.outShifts).mpr ⟨hmul, hout⟩
  have hstep : ∀ alpha : ZMod q,
      (ProbComp.eval (ProbComp.sampleAdditiveShares m alpha)).bind (fun keyShares =>
        (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).bind
          (fun inputs =>
            (ProbComp.eval (sampleCircuitTriples q m C alpha)).bind (fun triples =>
              (PMF.uniformOfFintype (Fin (circuitBatchLen C) → ZMod q)).map (fun weights =>
                let res := evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts
                let tr : AuthCircuitActiveTranscript C I :=
                  { corruptKeyShares := I.restrict keyShares
                    corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
                    trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts }
                let ok := decide ((∑ i : Fin m, checkResidual
                  (circuitPartyCheckInput res keyShares weights i)) +
                    adv.deltaShift tr weights = 0)
                ({ transcript := tr, macWeights := weights,
                   outcome := if ok then some res.openedOutputs else none } :
                  AuthCircuitActiveView C I))))) =
      ProbComp.eval (spdzActiveSim C I (C.eval (arithInterpretation (ZMod q)) x) adv) := by
    intro alpha
    simp only [spdzActiveSim, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
    rw [← map_realTranscript_eq_sim C I hI alpha x adv.mulShifts]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keyShares hk =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun inputs hi =>
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun triples ht => ?_
    refine PMF.map_congr_on_support _ _ _ fun weights _ => ?_
    have hsec : (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts).openedOutputs =
        C.eval (arithInterpretation (ZMod q)) x := by
      have hinpSec : (fun i => (inputs i).secret) = x := funext fun i => by
        simp only [ProbComp.eval_sampleEach, PMF.mem_support_pi_iff] at hi
        exact (mem_support_sampleAuthShare alpha (x i) (hi i)).2.1
      have htrMul : ∀ g, (triples g).c.secret = (triples g).a.secret * (triples g).b.secret :=
        fun g => (mem_support_sampleCircuitTriples_valid C alpha ht g).2.2.2
      funext j
      rw [hmul, hout]
      simpa [evalAuthCircuit, hinpSec] using
        (evalAuthCircuit_secret C inputs triples htrMul).2.2.1 j
    let tr : AuthCircuitActiveTranscript C I :=
      { corruptKeyShares := I.restrict keyShares
        corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
        trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts }
    have hok := real_ok_iff_on_support C x adv.mulShifts adv.outShifts weights
      (adv.deltaShift tr weights) hk hi ht
    have hl0 : linearCombAddHom (0 : Fin (circuitBatchLen C) → ZMod q) weights = 0 := by simp
    dsimp only at hok
    rw [herr0, hl0, mul_zero] at hok
    have hok' := hok.trans eq_comm
    dsimp only [tr] at hok'
    simp only [herr0, true_and, hsec, decide_eq_decide.mpr hok']
  simp only [spdzActiveReal, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  change (PMF.uniformOfFintype (ZMod q)).bind (fun alpha => _) = _
  simp_rw [show ∀ (p : PMF (Fin (circuitBatchLen C) → ZMod q))
      (f : (Fin (circuitBatchLen C) → ZMod q) → AuthCircuitActiveView C I),
      p.bind (fun w => PMF.pure (f w)) = p.map f from fun _ _ => rfl]
  simp_rw [hstep]
  exact PMF.bind_const _ _

/-- When any opening shift is nonzero, `spdzActiveSim` equals `spdzActiveReal` with its outcome
replaced by `none` (abort). -/
theorem eval_spdzActiveSim_eq_map_abort_of_ne_zero {q m inCount outCount : ℕ}
    [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ)
    (x : Fin inCount → ZMod q) (y : Fin outCount → ZMod q)
    (adv : AuthCircuitActiveAdversary C I)
    (hne : adv.mulShifts ≠ (fun _ => (0, 0)) ∨ adv.outShifts ≠ (fun _ => 0)) :
    ProbComp.eval (spdzActiveSim C I y adv) =
      (ProbComp.eval (spdzActiveReal C I x adv)).map AuthCircuitActiveView.abort := by
  have herr : shiftBatchError (m := m) C adv.mulShifts adv.outShifts ≠ 0 := fun h0 => by
    rcases (shiftBatchError_eq_zero_iff C adv.mulShifts adv.outShifts).mp h0 with ⟨hm, ho⟩
    exact hne.elim (fun h => h hm) (fun h => h ho)
  have hreal : ∀ alpha : ZMod q,
      (ProbComp.eval (ProbComp.sampleAdditiveShares m alpha)).bind (fun keyShares =>
        (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).bind
          (fun inputs =>
            (ProbComp.eval (sampleCircuitTriples q m C alpha)).bind (fun triples =>
              (PMF.uniformOfFintype (Fin (circuitBatchLen C) → ZMod q)).map (fun weights =>
                ({ transcript :=
                    { corruptKeyShares := I.restrict keyShares
                      corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
                      trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts }
                   macWeights := weights
                   outcome := none } : AuthCircuitActiveView C I))))) =
      (ProbComp.eval (spdzActiveSimTranscript C I adv.mulShifts)).bind (fun tr =>
        (PMF.uniformOfFintype (Fin (circuitBatchLen C) → ZMod q)).map (fun weights =>
          ({ transcript := tr, macWeights := weights, outcome := none } :
            AuthCircuitActiveView C I))) := by
    intro alpha
    rw [← map_realTranscript_eq_sim C I hI alpha x adv.mulShifts]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  symm
  simp only [spdzActiveReal, spdzActiveSim, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, AuthCircuitActiveView.abort, herr, false_and,
    decide_false, Bool.false_eq_true, ↓reduceIte]
  simp_rw [show ∀ (p : PMF (Fin (circuitBatchLen C) → ZMod q))
      (f : (Fin (circuitBatchLen C) → ZMod q) → AuthCircuitActiveView C I),
      p.bind (fun w => PMF.pure (f w)) = p.map f from fun _ _ => rfl]
  simp_rw [hreal]
  exact PMF.bind_const _ _

private theorem map_isSome_spdzActiveReal {q m inCount outCount : ℕ}
    [NeZero q] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitActiveAdversary C I) :
    (ProbComp.eval (spdzActiveReal C I x adv)).map (fun v => v.outcome.isSome) =
      (ProbComp.eval (spdzActiveSimTranscript C I adv.mulShifts)).bind fun tr =>
        ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
          (shiftBatchError (m := m) C adv.mulShifts adv.outShifts) (adv.deltaShift tr)) := by
  let err := shiftBatchError (m := m) C adv.mulShifts adv.outShifts
  have hinner : ∀ alpha : ZMod q,
      (ProbComp.eval (ProbComp.sampleAdditiveShares m alpha)).bind (fun keyShares =>
        (ProbComp.eval (ProbComp.sampleEach fun i => sampleAuthShare q m alpha (x i))).bind
          (fun inputs =>
            (ProbComp.eval (sampleCircuitTriples q m C alpha)).bind (fun triples =>
              (PMF.uniformOfFintype (Fin (circuitBatchLen C) → ZMod q)).bind (fun weights =>
                PMF.pure ((if decide ((∑ i : Fin m, checkResidual (circuitPartyCheckInput
                    (evalAuthCircuitWith C inputs triples adv.mulShifts adv.outShifts)
                    keyShares weights i)) + adv.deltaShift
                    { corruptKeyShares := I.restrict keyShares
                      corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
                      trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts }
                    weights = 0)
                  then some (evalAuthCircuitWith C inputs triples adv.mulShifts
                    adv.outShifts).openedOutputs
                  else none).isSome))))) =
      (ProbComp.eval (spdzActiveSimTranscript C I adv.mulShifts)).bind (fun tr =>
        (PMF.uniformOfFintype (Fin (circuitBatchLen C) → ZMod q)).bind (fun weights =>
          PMF.pure (decide (alpha * linearCombAddHom err weights =
            adv.deltaShift tr weights)))) := by
    intro alpha
    rw [← map_realTranscript_eq_sim C I hI alpha x adv.mulShifts]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun keyShares hk =>
      Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun inputs hi =>
        Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun triples ht =>
          Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun weights _ => ?_
    let tr : AuthCircuitActiveTranscript C I :=
      { corruptKeyShares := I.restrict keyShares
        corruptInputs := fun i => CorruptAuthShare.ofAuthShare I (inputs i)
        trace := authCircuitOnlineTraceOf C I inputs triples adv.mulShifts }
    have hok := real_ok_iff_on_support C x adv.mulShifts adv.outShifts weights
      (adv.deltaShift tr weights) hk hi ht
    dsimp only at hok
    by_cases h : alpha * linearCombAddHom err weights = adv.deltaShift tr weights
    · simp only [tr, hok.mpr h, h, decide_true, ↓reduceIte, Option.isSome_some]
    · simp only [tr, mt hok.mp h, h, decide_false, Bool.false_eq_true, ↓reduceIte,
        Option.isSome_none]
  simp only [spdzActiveReal, macCheckSoundnessGame, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure, PMF.map_bind, PMF.pure_map]
  simp_rw [hinner]
  pmf_swap

/-- Active `MACCheck` soundness inside the full online execution (extending
`eval_macCheckSoundnessGame_le` to a transcript-and-weight-adaptive residual shift): for prime `q`,
proper coalition `I ≠ Finset.univ`, and any adversary with at least one nonzero opening shift, the
real execution accepts with probability at most `2 / q`. -/
theorem toOuterMeasure_spdzActiveReal_accept_le {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitActiveAdversary C I)
    (hne : adv.mulShifts ≠ (fun _ => (0, 0)) ∨ adv.outShifts ≠ (fun _ => 0)) :
    (ProbComp.eval (spdzActiveReal C I x adv)).toOuterMeasure {v | v.outcome.isSome} ≤
      2 / (q : ℝ≥0∞) := by
  have herr : shiftBatchError (m := m) C adv.mulShifts adv.outShifts ≠ 0 := fun h0 => by
    rcases (shiftBatchError_eq_zero_iff C adv.mulShifts adv.outShifts).mp h0 with ⟨hm, ho⟩
    exact hne.elim (fun h => h hm) (fun h => h ho)
  have hmeas :
      (ProbComp.eval (spdzActiveReal C I x adv)).toOuterMeasure {v | v.outcome.isSome} =
        ((ProbComp.eval (spdzActiveReal C I x adv)).map (fun v => v.outcome.isSome)) true := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hmeas, map_isSome_spdzActiveReal C I hI x adv, PMF.bind_apply]
  calc ∑' tr, (ProbComp.eval (spdzActiveSimTranscript C I adv.mulShifts)) tr *
        (ProbComp.eval (macCheckSoundnessGame q (circuitBatchLen C)
          (shiftBatchError (m := m) C adv.mulShifts adv.outShifts)
          (adv.deltaShift tr))) true
      ≤ ∑' tr, (ProbComp.eval (spdzActiveSimTranscript C I adv.mulShifts)) tr *
        (2 / (q : ℝ≥0∞)) :=
        tsum_le_tsum fun tr => mul_le_mul_right
          (eval_macCheckSoundnessGame_le herr (adv.deltaShift tr)) _
    _ = 2 / (q : ℝ≥0∞) := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Active SPDZ online-phase simulation with abort in the authenticated-preprocessing hybrid
(intermediate static-opening-shift step toward full adaptive active security of
[DamgardPastroSmartZakarias2012] / [DamgardKellerLarraiaPastroSchollSmart2013]): for every prime
`q`, number of parties `m ≥ 1`, arithmetic circuit `C`, proper coalition `I ≠ Finset.univ`, inputs
`x`, and active additive-error adversary `adv` (with static opening shifts and a
transcript-and-weight-adaptive `MACCheck` residual shift), the real execution view is within
statistical distance `2 / q` of `spdzActiveSim` running only on `C.eval x` and `adv`. -/
theorem spdzActiveReal_closeTo_sim {q m inCount outCount : ℕ}
    [Fact (Nat.Prime q)] [NeZero m]
    (C : Circuit (arithSignature (ZMod q)) inCount outCount)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : Fin inCount → ZMod q)
    (adv : AuthCircuitActiveAdversary C I) :
    CloseTo (ProbComp.eval (spdzActiveReal C I x adv))
      (ProbComp.eval (spdzActiveSim C I
        (C.eval (arithInterpretation (ZMod q)) x) adv))
      (2 / (q : ℝ≥0∞)) := by
  by_cases hzero : adv.mulShifts = (fun _ => (0, 0)) ∧ adv.outShifts = (fun _ => 0)
  · rw [eval_spdzActiveReal_eq_sim_of_zero_shifts C I hI x adv hzero.1 hzero.2]
    exact (CloseTo.refl _).mono zero_le
  · have hne : adv.mulShifts ≠ (fun _ => (0, 0)) ∨ adv.outShifts ≠ (fun _ => 0) :=
      not_and_or.mp hzero
    rw [eval_spdzActiveSim_eq_map_abort_of_ne_zero C I hI x _ adv hne]
    refine (CloseTo.of_le_off_event {v | v.outcome.isSome} fun v hv => ?_).mono
      (toOuterMeasure_spdzActiveReal_accept_le C I hI x adv hne)
    classical
    have hnone : v.outcome = none := Option.not_isSome_iff_eq_none.mp hv
    have hab : v.abort = v := by
      cases v
      simp_all [AuthCircuitActiveView.abort]
    rw [PMF.map_apply]
    refine le_trans ?_ (le_tsum (fun w => if v = w.abort then
      (ProbComp.eval (spdzActiveReal C I x adv)) w else 0) v)
    simp [hab]

end Cslib.Crypto.Protocols.MPC.SPDZ
