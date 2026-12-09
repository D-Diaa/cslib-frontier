/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.Composition
public import CslibFrontier.Crypto.Protocols.MPC.OT1N

import CslibFrontier.Languages.Probabilistic.Norm

/-!
# $\mathrm{OT}_1^2$-Hybrid and Group-OT-Hybrid GMW Composition Bridge

Composes the $\mathrm{OT}_1^4$-hybrid Goldreich–Micali–Wigderson (GMW) Boolean-circuit protocols in
`CslibFrontier.Crypto.Protocols.MPC.Composition` (`gmwOT14Protocol`, `gmwOT14RandomizedProtocol`)
with the 3-call $\mathrm{OT}_1^4$-from-$\mathrm{OT}_1^2$ reduction `bcrOT1NProtocol 2 Bool`
(`CslibFrontier.Crypto.Protocols.MPC.OT1N`, motivated by [BrassardCrepeauRobert1987]) and a
1-call domain-embedding OT reduction (`mappedOT`, `bitOTOfGroupOT`) (relates to #1212):

1. **Domain-embedding OT reduction** (`mappedOT`, `mappedOTSim`,
   `perfectSemiHonestPrivate_mappedOT`, `bitToGroup`, `groupToBit`, `bitOTOfGroupOT`,
   `bitOTOfGroupOTSim`, `perfectSemiHonestPrivate_bitOTOfGroupOT`): reduces `otFunctionality M` to
   one call to `otSpec G` along any split injection `enc : M → G` with left inverse `dec : G → M`,
   specializing to `Bool ↪ G` via `false ↦ 0`, `true ↦ g` whenever `g ≠ 0`.
2. **Proper-coalition composition and oracle-round counts**
   (`PerfectSemiHonestPrivateProper.compose`, `Schedule.oracleRounds_append`,
   `Schedule.oracleRounds_map_embed`, `Schedule.oracleRounds_compose_const`): lifts
   `PerfectSemiHonestPrivateProper` through all-coalition subprotocols and tracks exact OT call
   counts under `Schedule.compose`.
3. **$\mathrm{OT}_1^2$-hybrid and group-OT-hybrid GMW** (`gmwOT12Protocol`,
   `gmwOT12RandomizedProtocol`, `gmwGroupOTProtocol`, `gmwGroupOTRandomizedProtocol`): exact
   perfect semi-honest privacy in `otWorld Bool` and `otWorld G` for deterministic circuits
   (all static coalitions `I`) and randomized circuits (all proper static coalitions
   `I ≠ Finset.univ`), together with exact OT round counts (`oracleRounds_gmwOT12Schedule`,
   `oracleRounds_gmwGroupOTSchedule`).

## Scope and modeling boundaries

Following `CslibFrontier.Crypto.Protocols.MPC.Composition`, these results establish exact `PMF`
distributional equality with unrestricted `ProbComp` simulators (no `IsPPTOn` efficiency
certificates), and the randomized-circuit theorems use the proper-coalition quantifier
`I ≠ Finset.univ` (`PerfectSemiHonestPrivateProper`). Plain-model DDH-OT and Rabin-OT compositions
build on top of this bridge in follow-up modules.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.mappedOT`, `Cslib.Crypto.Protocols.MPC.mappedOTSim`,
  `Cslib.Crypto.Protocols.MPC.bitToGroup`, `Cslib.Crypto.Protocols.MPC.groupToBit`,
  `Cslib.Crypto.Protocols.MPC.bitOTOfGroupOT`, `Cslib.Crypto.Protocols.MPC.bitOTOfGroupOTSim`
* `Cslib.Crypto.Protocols.MPC.randomizedCircuitFunctionality`
* `Cslib.Crypto.Protocols.MPC.gmwOT12Schedule`,
  `Cslib.Crypto.Protocols.MPC.gmwGroupOTSchedule`
* `Cslib.Crypto.Protocols.MPC.gmwOT12Protocol`, `Cslib.Crypto.Protocols.MPC.gmwOT12Sim`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12RandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwOT12RandomizedSim`,
  `Cslib.Crypto.Protocols.MPC.gmwGroupOTProtocol`, `Cslib.Crypto.Protocols.MPC.gmwGroupOTSim`,
  `Cslib.Crypto.Protocols.MPC.gmwGroupOTRandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwGroupOTRandomizedSim`

## Main results

* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_mappedOT`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_bitOTOfGroupOT`
* `Cslib.Crypto.Protocols.MPC.PerfectSemiHonestPrivateProper.compose`
* `Cslib.Crypto.Protocols.MPC.Schedule.oracleRounds_compose_const`
* `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_gmwOT12`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivateProper_gmwOT12Randomized`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivate_gmwGroupOT`,
  `Cslib.Crypto.Protocols.MPC.perfectSemiHonestPrivateProper_gmwGroupOTRandomized`
* `Cslib.Crypto.Protocols.MPC.oracleRounds_gmwOT12Schedule`,
  `Cslib.Crypto.Protocols.MPC.oracleRounds_gmwGroupOTSchedule`

## References

* [G. Brassard, C. Crépeau, and J.-M. Robert, *All-or-nothing disclosure of
  secrets*][BrassardCrepeauRobert1987], CRYPTO '86, LNCS 263, 1987 (motivating the linear-masking
  $\mathrm{OT}_1^4$-from-$\mathrm{OT}_1^2$ reduction).
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004, Sections 7.3 and 7.5 (for the $\mathrm{OT}_1^4$-hybrid GMW
  composition in `CslibFrontier.Crypto.Protocols.MPC.Composition`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits

/-! ### Domain-Embedding Oblivious Transfer Reduction -/

private def mappedOTQuery {M G : Type} (enc : M → G) (_ : Fin 1) (s : Fin 2) :
    OTIn M s × Unit → OTIn G s :=
  Fin.cases (motive := fun s => OTIn M s × Unit → OTIn G s)
    (fun ⟨(m₀, m₁), _⟩ => (enc m₀, enc m₁)) (fun _ ⟨b, _⟩ => b) s

private def mappedOTOutput {M G : Type} (dec : G → M) (s : Fin 2) :
    OTIn M s × Unit → (Fin 1 → OTOut G s) → OTOut M s :=
  Fin.cases (motive := fun s => OTIn M s × Unit → (Fin 1 → OTOut G s) → OTOut M s)
    (fun _ _ => ()) (fun _ _ ans => dec (ans 0)) s

private def mappedOTOutEnc {M G : Type} (enc : M → G) :
    (i : Fin 2) → OTOut M i → OTOut G i :=
  Fin.cases (motive := fun i => OTOut M i → OTOut G i) (fun _ => ()) (fun _ y => enc y)

/-- Domain-embedding reduction realizing `otFunctionality M` from one call to `otSpec G`, with zero
coins and zero extra messages. -/
def mappedOT {M G : Type} (enc : M → G) (dec : G → M) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule 1 G) (OTIn M) (fun _ => Unit) (OTOut M) where
  sampleCoins _ := pure ()
  steps := seqOTSteps 1 (mappedOTQuery enc) (mappedOTOutput dec)

/-- Uniform all-coalition simulator for `mappedOT enc dec`. -/
def mappedOTSim {M G : Type} (enc : M → G) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn M) (fun _ => Unit) (OTOut M) I :=
  fun xI yI => pure fun i =>
    ⟨xI i, (), seqOTReceived 1 i.val fun _ => mappedOTOutEnc enc i.val (yI i)⟩

private theorem otOutputs_mappedOTQuery {M G : Type} (enc : M → G)
    (x : (i : Fin 2) → OTIn M i) (i : Fin 2) :
    otOutputs (fun s => mappedOTQuery enc 0 s (x s, ())) i =
      mappedOTOutEnc enc i (otOutputs x i) := by
  fin_cases i
  · rfl
  · let b : Bool := x 1
    change (if b then enc (x 0).2 else enc (x 0).1) = enc (if b then (x 0).2 else (x 0).1)
    cases b <;> rfl

private theorem evalWith_mappedOT {M G : Type} (enc : M → G) (dec : G → M)
    (hinv : Function.LeftInverse dec enc) (x : (i : Fin 2) → OTIn M i) :
    (mappedOT enc dec).evalWith (otWorld G) x =
      PMF.pure
        (fun i => ⟨x i, (), seqOTReceived 1 i fun _ => mappedOTOutEnc enc i (otOutputs x i)⟩,
          otOutputs x) := by
  rw [Protocol.evalWith_eq]
  have hpi : ProbComp.eval (OracleComp.pi (mappedOT enc dec).sampleCoins) =
      PMF.pure (fun _ : Fin 2 => ()) := by
    simp only [mappedOT, ProbComp.eval_pi]
    ext c
    obtain rfl : c = fun _ : Fin 2 => () := funext fun i => by cases c i; rfl
    simp [PMF.pi_apply]
  rw [hpi, PMF.pure_bind]
  dsimp only [mappedOT]
  rw [evalWith_seqOTSteps, PMF.pure_map]
  congr 1
  refine Prod.ext ?_ ?_
  · funext i
    simp only [PartyView.mk.injEq, true_and]
    congr 1
    funext j
    fin_cases j
    exact otOutputs_mappedOTQuery enc x i
  · funext i
    dsimp only [Protocol.outputOfView]
    rw [outputAt_seqOTSteps]
    fin_cases i
    · rfl
    · change dec (otOutputs (fun s => mappedOTQuery enc 0 s (x s, ())) 1) = otOutputs x 1
      rw [otOutputs_mappedOTQuery enc x 1]
      exact hinv (otOutputs x 1)

/-- Perfect semi-honest privacy of `mappedOT enc dec` for any split injection `enc : M → G` with
left inverse `dec : G → M`. -/
theorem perfectSemiHonestPrivate_mappedOT {M G : Type} (enc : M → G) (dec : G → M)
    (hinv : Function.LeftInverse dec enc) :
    PerfectSemiHonestPrivate (mappedOT enc dec) (otWorld G) (otFunctionality M)
      (mappedOTSim enc) := by
  intro I x
  rw [eval_idealJoint, Protocol.realJoint, evalWith_mappedOT enc dec hinv x]
  simp only [otFunctionality, Functionality.ofDeterministic, mappedOTSim, ProbComp.eval_pure,
    PMF.pure_bind, PMF.pure_map, Prod.map]
  rfl

/-- Embed a Boolean bit into a type with `0` by `false ↦ 0` and `true ↦ g`. -/
@[expose] def bitToGroup {G : Type} [Zero G] (g : G) (b : Bool) : G :=
  if b then g else 0

/-- Decode a group element back to a Boolean bit by testing equality with `g`. -/
@[expose] def groupToBit {G : Type} [DecidableEq G] (g : G) (y : G) : Bool :=
  decide (y = g)

/-- Whenever `g ≠ 0`, `groupToBit g` is a left inverse of `bitToGroup g`. -/
theorem groupToBit_leftInverse {G : Type} [Zero G] [DecidableEq G] {g : G} (hg : g ≠ 0) :
    Function.LeftInverse (groupToBit g) (bitToGroup g) := by
  intro b
  cases b <;> simp [bitToGroup, groupToBit, hg.symm]

/-- 1-out-of-2 bit OT realized from a single call to `otSpec G` via `bitToGroup g` and
`groupToBit g`. -/
def bitOTOfGroupOT {G : Type} [Zero G] [DecidableEq G] (g : G) :
    Protocol 2 (otSpec G) (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit) (OTOut Bool) :=
  mappedOT (bitToGroup g) (groupToBit g)

/-- All-coalition simulator for `bitOTOfGroupOT g`. -/
def bitOTOfGroupOTSim {G : Type} [Zero G] (g : G) (I : Finset (Fin 2)) :
    CoalitionSimulator (seqBatchOTSchedule 1 G) (OTIn Bool) (fun _ => Unit) (OTOut Bool) I :=
  mappedOTSim (bitToGroup g) I

/-- Whenever `g ≠ 0`, `bitOTOfGroupOT g` perfectly computes `otWorld Bool ()` in `otWorld G`. -/
theorem perfectSemiHonestPrivate_bitOTOfGroupOT {G : Type} [Zero G] [DecidableEq G] {g : G}
    (hg : g ≠ 0) :
    PerfectSemiHonestPrivate (bitOTOfGroupOT g) (otWorld G) (otWorld Bool ())
      (bitOTOfGroupOTSim g) :=
  perfectSemiHonestPrivate_mappedOT (bitToGroup g) (groupToBit g) (groupToBit_leftInverse hg)

/-! ### Proper-Coalition Composition and Oracle-Round Counts -/

/-- Composing a proper-coalition perfectly private outer protocol `P` with all-coalition perfectly
private subprotocols `Sub` yields a proper-coalition perfectly private composed protocol. -/
theorem PerfectSemiHonestPrivateProper.compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    {In Coins₁ Out : Fin m → Type} {Coins₂ : (op : spec₁.Op) → Fin (spec₁.arity op) → Type}
    {P : Protocol m spec₁ sc₁ In Coins₁ Out} {W₁ : MultiOracleWorld spec₁}
    {W₂ : MultiOracleWorld spec₂} {f : Functionality m In Out}
    {S₁ : (I : Finset (Fin m)) → CoalitionSimulator sc₁ In Coins₁ Out I}
    {Sub : (op : spec₁.Op) →
      Protocol (spec₁.arity op) spec₂ (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op)}
    {S₂ : (op : spec₁.Op) → (J : Finset (Fin (spec₁.arity op))) →
      CoalitionSimulator (sc₂ op) (spec₁.Query op) (Coins₂ op) (spec₁.Answer op) J}
    (hP : PerfectSemiHonestPrivateProper P W₁ f S₁)
    (hSub : ∀ op, PerfectSemiHonestPrivate (Sub op) W₂ (W₁ op) (S₂ op)) :
    PerfectSemiHonestPrivateProper (P.compose Sub) W₂ f (fun I => composeSim P (S₁ I) S₂) := by
  intro I hI x
  rw [Protocol.realJoint_compose hSub I x, ← hP I hI x]
  simp [idealJoint, composeSim, pmf_norm, Function.comp_def]

/-- `Schedule.oracleRounds` distributes over schedule concatenation. -/
theorem Schedule.oracleRounds_append {m : ℕ} {spec : MultiOracleSpec}
    (sc₁ sc₂ : Schedule m spec) :
    Schedule.oracleRounds (sc₁ ++ sc₂) = sc₁.oracleRounds + sc₂.oracleRounds := by
  induction sc₁ with
  | nil => simp [Schedule.oracleRounds]
  | cons r _ ih => cases r <;> simp [Schedule.oracleRounds, ih, Nat.add_right_comm]

/-- Lifting a schedule via `Round.embed parties` preserves `Schedule.oracleRounds`. -/
theorem Schedule.oracleRounds_map_embed {k m : ℕ} {spec : MultiOracleSpec}
    (parties : Fin k ↪ Fin m) (sc : Schedule k spec) :
    Schedule.oracleRounds (sc.map (Round.embed parties)) = sc.oracleRounds := by
  induction sc with
  | nil => rfl
  | cons r _ ih => cases r <;> simp [Round.embed, Schedule.oracleRounds, ih]

/-- Composing a schedule `sc₁` with subschedules `sc₂` each having `c` oracle rounds multiplies
the oracle round count by `c`. -/
theorem Schedule.oracleRounds_compose_const {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    (sc₁ : Schedule m spec₁) (sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂)
    (c : ℕ) (hc : ∀ op, (sc₂ op).oracleRounds = c) :
    (Schedule.compose sc₂ sc₁).oracleRounds = c * sc₁.oracleRounds := by
  induction sc₁ with
  | nil => simp [Schedule.oracleRounds]
  | cons r _ ih =>
    cases r with
    | message _ _ _ => simpa [Schedule.compose, Schedule.oracleRounds] using ih
    | oracle op _ =>
      rw [Schedule.compose, Schedule.oracleRounds_append, Schedule.oracleRounds_map_embed,
        hc op, ih]
      simp only [Schedule.oracleRounds]
      ring

/-! ### $\mathrm{OT}_1^2$-Hybrid and Group-OT-Hybrid GMW -/

/-- Randomized `m`-party Boolean circuit functionality computed by `C` on uniform `coins`-bit
randomness. -/
noncomputable abbrev randomizedCircuitFunctionality (m coins n k : ℕ)
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    Functionality m (fun _ => BitString n) (fun _ => BitString k) :=
  randomizedFunctionality coins fun r x i =>
    Cslib.BitString.block (C.eval Boolean.interpretation
      (Fin.append ((Cslib.BitString.blocksEquiv (α := Bool) (m := m) (k := n)).symm x) r)) i

/-- Schedule of `gmwOT12Protocol m n k C` in the `otSpec Bool`-hybrid model. -/
abbrev gmwOT12Schedule (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) : Schedule m (otSpec Bool) :=
  Schedule.compose (fun _ => seqBatchOTSchedule 3 Bool)
    (Schedule.compose (fun _ => twoPartyMulSchedule)
      (Schedule.compose (fun _ => multiPartyMulSchedule m) (gmwCircuitSchedule m n k C)))

/-- Schedule of `gmwGroupOTProtocol g m n k C` in the `otSpec G`-hybrid model. -/
abbrev gmwGroupOTSchedule (G : Type) (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) : Schedule m (otSpec G) :=
  Schedule.compose (fun _ => seqBatchOTSchedule 1 G) (gmwOT12Schedule m n k C)

/-- `gmwOT12Schedule` makes three `otSpec Bool` calls per `ot14Spec` call of `gmwOT14Protocol`. -/
theorem oracleRounds_gmwOT12Schedule (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    (gmwOT12Schedule m n k C).oracleRounds =
      3 * (Schedule.compose (fun _ => twoPartyMulSchedule)
        (Schedule.compose (fun _ => multiPartyMulSchedule m)
          (gmwCircuitSchedule m n k C))).oracleRounds :=
  Schedule.oracleRounds_compose_const _ _ 3 fun _ => oracleRounds_seqBatchOTSchedule 3 Bool

/-- `gmwGroupOTSchedule` makes the same number of `otSpec G` calls as `gmwOT12Schedule`. -/
theorem oracleRounds_gmwGroupOTSchedule (G : Type) (m n k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    (gmwGroupOTSchedule G m n k C).oracleRounds = (gmwOT12Schedule m n k C).oracleRounds := by
  simpa only [gmwGroupOTSchedule, one_mul] using
    Schedule.oracleRounds_compose_const (gmwOT12Schedule m n k C)
      (fun _ => seqBatchOTSchedule 1 G) 1 fun _ => oracleRounds_seqBatchOTSchedule 1 G

private theorem perfectSemiHonestPrivate_bcrOT14 :
    PerfectSemiHonestPrivate (bcrOT1NProtocol 2 Bool) (otWorld Bool) (ot14World ())
      (bcrOT1NSim 2 Bool) := by
  have heq : ot1NFunctionality 4 Bool = ot14World () := by
    funext q
    simp only [ot1NFunctionality, Functionality.ofDeterministic, ot14World]
    congr 1
  simpa only [heq] using perfectSemiHonestPrivate_bcrOT1N 2 Bool

/-- Deterministic `m`-party $\mathrm{OT}_1^2$-hybrid GMW protocol obtained by replacing each
`ot14Spec` call of `gmwOT14Protocol` with `bcrOT1NProtocol 2 Bool`. -/
@[expose] noncomputable def gmwOT12Protocol (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwOT14Protocol m n k C).compose (fun _ => bcrOT1NProtocol 2 Bool)

/-- Composed coalition simulator for `gmwOT12Protocol m n k C`. -/
@[expose] noncomputable def gmwOT12Sim (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT14Protocol m n k C) (gmwOT14Sim m n k C I) (fun _ => bcrOT1NSim 2 Bool)

/-- Perfect semi-honest privacy of `gmwOT12Protocol` in `otWorld Bool` against every static
coalition `I` (unrestricted `ProbComp` simulator). -/
theorem perfectSemiHonestPrivate_gmwOT12 (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :
    PerfectSemiHonestPrivate (gmwOT12Protocol m n k C) (otWorld Bool)
      (Functionality.ofDeterministic (circuitFunctionality m n k C)) (gmwOT12Sim m n k C) :=
  (perfectSemiHonestPrivate_gmwOT14 m n k C).compose fun _ => perfectSemiHonestPrivate_bcrOT14

/-- Randomized `m`-party $\mathrm{OT}_1^2$-hybrid GMW protocol obtained by replacing each
`ot14Spec` call of `gmwOT14RandomizedProtocol` with `bcrOT1NProtocol 2 Bool`. -/
@[expose] noncomputable def gmwOT12RandomizedProtocol (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwOT14RandomizedProtocol m coins n k C).compose (fun _ => bcrOT1NProtocol 2 Bool)

/-- Composed coalition simulator for `gmwOT12RandomizedProtocol m coins n k C`. -/
@[expose] noncomputable def gmwOT12RandomizedSim (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT14RandomizedProtocol m coins n k C)
    (gmwOT14RandomizedSim m coins n k C I) (fun _ => bcrOT1NSim 2 Bool)

/-- Perfect semi-honest privacy of `gmwOT12RandomizedProtocol` in `otWorld Bool` against every
proper static coalition `I ≠ Finset.univ` (unrestricted `ProbComp` simulator). -/
theorem perfectSemiHonestPrivateProper_gmwOT12Randomized (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    PerfectSemiHonestPrivateProper (gmwOT12RandomizedProtocol m coins n k C) (otWorld Bool)
      (randomizedCircuitFunctionality m coins n k C) (gmwOT12RandomizedSim m coins n k C) :=
  PerfectSemiHonestPrivateProper.compose
    (perfectSemiHonestPrivateProper_gmwOT14Randomized m coins n k C) fun _ =>
      perfectSemiHonestPrivate_bcrOT14

/-- Deterministic `m`-party group-OT-hybrid GMW protocol over `G` with distinguished element `g`. -/
@[expose] noncomputable def gmwGroupOTProtocol {G : Type} [Zero G] [DecidableEq G] (g : G)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwOT12Protocol m n k C).compose (fun _ => bitOTOfGroupOT g)

/-- Composed coalition simulator for `gmwGroupOTProtocol g m n k C`. -/
@[expose] noncomputable def gmwGroupOTSim {G : Type} [Zero G] (g : G) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT12Protocol m n k C) (gmwOT12Sim m n k C I)
    (fun _ => bitOTOfGroupOTSim (G := G) g)

/-- Whenever `g ≠ 0`, `gmwGroupOTProtocol` is perfectly private in `otWorld G` against every static
coalition `I` (unrestricted `ProbComp` simulator). -/
theorem perfectSemiHonestPrivate_gmwGroupOT {G : Type} [Zero G] [DecidableEq G] {g : G}
    (hg : g ≠ 0) (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) :
    PerfectSemiHonestPrivate (gmwGroupOTProtocol g m n k C) (otWorld G)
      (Functionality.ofDeterministic (circuitFunctionality m n k C)) (gmwGroupOTSim g m n k C) :=
  (perfectSemiHonestPrivate_gmwOT12 m n k C).compose
    (fun _ => perfectSemiHonestPrivate_bitOTOfGroupOT hg)

/-- Randomized `m`-party group-OT-hybrid GMW protocol over `G` with distinguished element `g`. -/
@[expose] noncomputable def gmwGroupOTRandomizedProtocol {G : Type} [Zero G] [DecidableEq G]
    (g : G) (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwOT12RandomizedProtocol m coins n k C).compose (fun _ => bitOTOfGroupOT g)

/-- Composed coalition simulator for `gmwGroupOTRandomizedProtocol g m coins n k C`. -/
@[expose] noncomputable def gmwGroupOTRandomizedSim {G : Type} [Zero G] (g : G) (m coins n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwOT12RandomizedProtocol m coins n k C)
    (gmwOT12RandomizedSim m coins n k C I) (fun _ => bitOTOfGroupOTSim (G := G) g)

/-- Whenever `g ≠ 0`, `gmwGroupOTRandomizedProtocol` is perfectly private in `otWorld G` against
every proper static coalition `I ≠ Finset.univ` (unrestricted `ProbComp` simulator). -/
theorem perfectSemiHonestPrivateProper_gmwGroupOTRandomized {G : Type} [Zero G] [DecidableEq G]
    {g : G} (hg : g ≠ 0) (m coins n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * k)) :
    PerfectSemiHonestPrivateProper (gmwGroupOTRandomizedProtocol g m coins n k C) (otWorld G)
      (randomizedCircuitFunctionality m coins n k C) (gmwGroupOTRandomizedSim g m coins n k C) :=
  PerfectSemiHonestPrivateProper.compose
    (perfectSemiHonestPrivateProper_gmwOT12Randomized m coins n k C)
    (fun _ => perfectSemiHonestPrivate_bitOTOfGroupOT hg)

end Cslib.Crypto.Protocols.MPC
