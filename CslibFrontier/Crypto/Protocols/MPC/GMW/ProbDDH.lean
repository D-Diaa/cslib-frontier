/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Plain-Model Fair-Coin `PrimeOrderGroupFamily` DDH-OT Composition for GMW

Concrete setup-averaged fair-coin reduction step toward #1212 (and #5293 for efficiency
certification): composes the group-OT-hybrid GMW protocols
(`gmwGroupOTProtocol`, `gmwGroupOTRandomizedProtocol`,
`CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge`) with the fair-coin bit-string DDH oblivious
transfer protocol `F.ddhOTProbProtocol nSec d` of a `PrimeOrderGroupFamily` `F`
(`CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators`,
`CslibFrontier.Crypto.Protocols.MPC.MaskedOT.DDHProb`) in `noOracleWorld`:

1. **All-4-coalition fair-coin DDH-OT simulator dispatcher (`ddhOTProbSimAll`)**: dispatches
   between `F.ddhOTReceiverSimProb`, `F.ddhOTSenderSimProb`, `F.ddhOTFullSimProb`, and
   `SimulatorFamily.empty F.ddhOTProbFamily`, proving exact real-vs-ideal equality for
   `J ∈ {∅, Finset.univ}` (`idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne`) and pointwise
   statistical sender privacy `≤ 2 / 2 ^ n` (`semiHonestAdvantage_ddhOTProb_sender_le`).
2. **Setup-averaged composition bound (`advantage_bind_compose_ddhOTProb_le`)**: for any family of
   `otSpec (F.Carrier d)`-hybrid protocols over `Schedule.compose (fun _ => seqBatchOTSchedule 1 _)
   sc₀` composed with `F.ddhOTProbProtocol nSec d`, bounds the setup-averaged semi-honest
   advantage by the sum over `receiverOracleRounds I sc₀` of the `F.ddhRealGame` vs
   `F.ddhRandomGame` advantages of `F.roundEnvToDDHDistinguisher` plus
   `|senderOracleRounds I sc₀| * (2 / 2 ^ nSec) + |receiverOracleRounds I sc₀| * (14 / 2 ^ nSec)`.
3. **Plain-model fair-coin DDH-GMW (`gmwDDHOTProbProtocol`, `gmwDDHOTProbRandomizedProtocol`)**:
   instantiates the bound for deterministic Boolean circuits (all static coalitions `I`) and
   randomized Boolean circuits (all proper static coalitions `I ≠ Finset.univ`), together with the
   unconditional statistical bound and `Negligible` corollary when `receiverOracleRounds = ∅`
   (`advantage_gmwDDHOTProb_of_receiverRounds_empty`,
   `negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`, `advantage_gmwDDHOTProb_empty`).

## Scope and modeling boundaries

This module proves concrete setup-averaged black-box reduction steps (`noOracleWorld`) holding
unconditionally for arbitrary unbounded distinguishers `D` with unrestricted `ProbComp` simulators
and no `IsPPTOn` efficiency certificate for `composeRoundEnvProg` (tracked under #1212, #5293,
and #6045; not computational PPT completeness or `ProtocolFamily.SemiHonestSecure`). The only
asymptotic `Negligible` theorem here (`negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`)
covers the unconditional statistical `receiverOracleRounds = ∅` case where no DDH assumption or PPT
certificate is needed.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.senderOracleRounds`: oracle round indices with sub-coalition `{0}`.
* `Cslib.Crypto.Protocols.MPC.ddhOTProbSimAll`: all-4-coalition fair-coin DDH-OT simulator
  dispatcher.
* `Cslib.Crypto.Protocols.MPC.setupSemiHonestAdvantage`: setup-averaged semi-honest advantage for a
  descriptor-indexed protocol family against a descriptor-indexed distinguisher.
* `Cslib.Crypto.Protocols.MPC.ddhOTProbRoundEnvProg`: programmatic `j`-th hybrid round environment
  for composing an `otSpec (F.Carrier d)`-hybrid protocol family with `F.ddhOTProbProtocol`.
* `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbSim`: deterministic plain-model fair-coin DDH-GMW
  protocol and simulator.
* `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbRandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwDDHOTProbRandomizedSim`: randomized plain-model fair-coin DDH-GMW
  protocol and simulator.

## Main results

* `Cslib.Crypto.Protocols.MPC.idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne`: exact equality for
  `J ∉ {{0}, {1}}`.
* `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_ddhOTProb_sender_le`: pointwise `2 / 2 ^ n`
  statistical sender privacy for `F.ddhOTProbProtocol n d`.
* `Cslib.Crypto.Protocols.MPC.advantage_bind_compose_ddhOTProb_le`: general setup-averaged
  fair-coin DDH-OT composition bound.
* `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_le`,
  `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProbRandomized_le`: concrete setup-averaged
  reduction bounds for deterministic and randomized fair-coin DDH-GMW.
* `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty`,
  `Cslib.Crypto.Protocols.MPC.advantage_gmwDDHOTProb_empty`: unconditional statistical sender-only
  and empty-coalition bounds.

## References

Background references motivating the semi-honest GMW framework and fair-coin DDH oblivious
transfer (no primary-source theorem/section locators are claimed for this original composition
step):

* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 23.5.7 (for the fair-coin DDH oblivious transfer in
  `CslibFrontier.Crypto.Protocols.MPC.DDHOT.Simulators`).
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits
open Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

/-! ### Static Sender/Receiver Round Indexing under `seqBatchOTSchedule 1` -/

/-- Oracle round indices `j < sc.oracleRounds` whose sub-coalition is `{0}` (corrupted sender). -/
@[expose] def senderOracleRounds {m : ℕ} {G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec G)) : Finset ℕ :=
  (Finset.range sc.oracleRounds).filter fun j => nthOracleSubCoalition I sc j = some {0}

private theorem nthOracleSubCoalition_compose_one {m : ℕ} {M G : Type} (I : Finset (Fin m))
    (sc : Schedule m (otSpec M)) (j : ℕ) :
    nthOracleSubCoalition I (Schedule.compose (fun _ => seqBatchOTSchedule 1 G) sc) j =
      nthOracleSubCoalition I sc j := by
  induction sc generalizing j with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | message s r T => exact ih j
    | oracle op parties =>
      cases j with
      | zero =>
        simp only [Schedule.compose, seqBatchOTSchedule, List.replicate_succ, List.replicate_zero,
          List.map_cons, List.map_nil, List.singleton_append, Round.embed, nthOracleSubCoalition,
          subCoalition, Function.Embedding.trans_apply, Function.Embedding.refl_apply]
      | succ j' => exact ih j'

private theorem nthOracleSubCoalition_empty_ne_singleton {m : ℕ} {G : Type}
    (sc : Schedule m (otSpec G)) (j : ℕ) (p : Fin 2) :
    nthOracleSubCoalition (∅ : Finset (Fin m)) sc j ≠ some {p} := by
  induction sc generalizing j with
  | nil => simp [nthOracleSubCoalition]
  | cons step rest ih =>
    cases step with
    | message _ _ _ => exact ih j
    | oracle _ parties =>
      cases j with
      | zero =>
        simp only [nthOracleSubCoalition, ne_eq, Option.some.injEq]
        intro h
        have hp : p ∈ subCoalition parties (∅ : Finset (Fin m)) := by
          rw [h]
          exact Finset.mem_singleton_self p
        simp [subCoalition] at hp
      | succ j' => exact ih j'

/-- When `I = ∅`, no oracle round has corrupted receiver `{1}`. -/
theorem receiverOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    receiverOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  simp [receiverOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-- When `I = ∅`, no oracle round has corrupted sender `{0}`. -/
theorem senderOracleRounds_empty {m : ℕ} {G : Type} (sc : Schedule m (otSpec G)) :
    senderOracleRounds (∅ : Finset (Fin m)) sc = ∅ := by
  simp [senderOracleRounds, nthOracleSubCoalition_empty_ne_singleton]

/-! ### All-4-Coalition Fair-Coin DDH-OT Simulator Dispatcher -/

private theorem fin2_eq_empty_of_ne {J : Finset (Fin 2)}
    (h1 : J ≠ {1}) (h0 : J ≠ {0}) (hu : J ≠ Finset.univ) : J = ∅ := by
  revert J
  decide

/-- All-4-coalition simulator dispatcher for fair-coin `F.ddhOTProbProtocol n d`, reusing
`ddhOTReceiverSimProb`, `ddhOTSenderSimProb`, `ddhOTFullSimProb`, and `SimulatorFamily.empty`. -/
noncomputable def ddhOTProbSimAll (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (J : Finset (Fin 2)) :
    CoalitionSimulator (ddhOTSchedule (F.Carrier d)) (OTIn (F.Carrier d))
      (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (OTOut (F.Carrier d)) J :=
  if h1 : J = {1} then h1 ▸ F.ddhOTReceiverSimProb n d
  else if h0 : J = {0} then h0 ▸ F.ddhOTSenderSimProb n d
  else if hu : J = Finset.univ then hu ▸ F.ddhOTFullSimProb n d
  else (fin2_eq_empty_of_ne h1 h0 hu) ▸ SimulatorFamily.empty F.ddhOTProbFamily n d

/-- Receiver-coalition branch of `ddhOTProbSimAll`. -/
@[simp] theorem ddhOTProbSimAll_receiver (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ddhOTProbSimAll F n d {1} = F.ddhOTReceiverSimProb n d := by
  simp [ddhOTProbSimAll]

/-- Sender-coalition branch of `ddhOTProbSimAll`. -/
@[simp] theorem ddhOTProbSimAll_sender (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ddhOTProbSimAll F n d {0} = F.ddhOTSenderSimProb n d := by
  simp [ddhOTProbSimAll, show ({0} : Finset (Fin 2)) ≠ {1} by decide]

/-- Full-coalition branch of `ddhOTProbSimAll`. -/
@[simp] theorem ddhOTProbSimAll_univ (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ddhOTProbSimAll F n d Finset.univ = F.ddhOTFullSimProb n d := by
  simp [ddhOTProbSimAll, show (Finset.univ : Finset (Fin 2)) ≠ {1} by decide,
    show (Finset.univ : Finset (Fin 2)) ≠ {0} by decide]

/-- Empty-coalition branch of `ddhOTProbSimAll`. -/
@[simp] theorem ddhOTProbSimAll_empty (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ddhOTProbSimAll F n d ∅ = SimulatorFamily.empty F.ddhOTProbFamily n d := by
  simp [ddhOTProbSimAll, show (∅ : Finset (Fin 2)) ≠ {1} by decide,
    show (∅ : Finset (Fin 2)) ≠ {0} by decide,
    show (∅ : Finset (Fin 2)) ≠ Finset.univ by decide]

/-- For every coalition `J ∉ {{0}, {1}}`, `ddhOTProbSimAll F n d J` reproduces the real joint
distribution of `F.ddhOTProbProtocol n d` identically. -/
theorem idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {J : Finset (Fin 2)} (h1 : J ≠ {1}) (h0 : J ≠ {0})
    (x : (i : Fin 2) → OTIn (F.Carrier d) i) :
    ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) J (ddhOTProbSimAll F n d J) x) =
      (F.ddhOTProbProtocol n d).realJoint noOracleWorld J x := by
  by_cases hu : J = Finset.univ
  · subst hu
    rw [ddhOTProbSimAll_univ]
    exact F.idealJoint_ddhOTProb_univ n d x
  · obtain rfl : J = ∅ := fin2_eq_empty_of_ne h1 h0 hu
    rw [ddhOTProbSimAll_empty]
    exact F.idealJoint_ddhOTProb_empty n d x

/-- Pointwise statistical sender privacy of `F.ddhOTProbProtocol n d` (`≤ 2 / 2 ^ n`), derived
directly from `F.advantage_ddhOTProbSenderGame_le`. -/
theorem semiHonestAdvantage_ddhOTProb_sender_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (x : (i : Fin 2) → OTIn (F.Carrier d) i)
    (D : ((i : ({0} : Finset (Fin 2))) →
        PartyView (OTIn (F.Carrier d)) (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (ddhOTSchedule (F.Carrier d)) i) ×
      ((i : Fin 2) → OTOut (F.Carrier d) i) → ProbComp Bool) :
    semiHonestAdvantage (F.ddhOTProbProtocol n d) noOracleWorld (otFunctionality (F.Carrier d))
      {0} (F.ddhOTSenderSimProb n d) x D ≤ 2 / 2 ^ n := by
  classical
  let Z : Environment F.ddhOTProbFamily {0} :=
    { choose := fun _ d' =>
        if h : d' = d then pure ⟨h ▸ x, []⟩
        else pure ⟨Fin.cases (motive := fun i => OTIn (F.Carrier d') i)
          (0, 0) (fun _ => false), []⟩
      guess := fun _ d' _ r =>
        if h : d' = d then D (h ▸ r) else pure false }
  have h := F.advantage_ddhOTProbSenderGame_le (fun _ => PMF.pure d) Z n
  rw [Game.advantage_comm] at h
  simpa only [ProtocolFamily.realGame, ProtocolFamily.idealGame,
    PrimeOrderGroupFamily.ddhOTProbFamily, semiHonestAdvantage, Z, pmf_norm, ↓reduceDIte] using h

private theorem advantage_ddhOTProb_sender_round (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {J : Finset (Fin 2)} (hJ : J = {0}) (query : (s : Fin 2) → OTIn (F.Carrier d) s)
    (guess : ((s : J) → PartyView (OTIn (F.Carrier d))
        (DDHOTCoinsWith DDHOTSenderBitCoins (List Bool)) (ddhOTSchedule (F.Carrier d)) s) ×
      ((s : Fin 2) → OTOut (F.Carrier d) s) → ProbComp Bool) :
    Game.advantage
      ((ProbComp.eval (idealJoint (otFunctionality (F.Carrier d)) J
        (ddhOTProbSimAll F n d J) query)).bind fun r => ProbComp.eval (guess r))
      (((F.ddhOTProbProtocol n d).realJoint noOracleWorld J query).bind fun r =>
        ProbComp.eval (guess r)) ≤ 2 / 2 ^ n := by
  subst hJ
  simpa only [semiHonestAdvantage, ProbComp.eval_bind, ddhOTProbSimAll_sender] using
    semiHonestAdvantage_ddhOTProb_sender_le F n d query guess

/-! ### Setup-Averaged Fair-Coin DDH-OT Composition -/

private theorem sum_receiver_sender_eq_range {m : ℕ} {G : Type} (I : Finset (Fin m))
    (sc₀ : Schedule m (otSpec G)) (ddh : ℕ → ℝ≥0) (cS cR : ℝ≥0) :
    (∑ j ∈ receiverOracleRounds I sc₀, ddh j) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * cS +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * cR =
      ∑ j ∈ Finset.range sc₀.oracleRounds,
        (if nthOracleSubCoalition I sc₀ j = some {1} then ddh j + cR
        else if nthOracleSubCoalition I sc₀ j = some {0} then cS else 0) := by
  have hdisj : ∀ j ∈ Finset.range sc₀.oracleRounds,
      (if nthOracleSubCoalition I sc₀ j = some {1} then ddh j + cR
      else if nthOracleSubCoalition I sc₀ j = some {0} then cS else 0) =
      (if nthOracleSubCoalition I sc₀ j = some {1} then ddh j else 0) +
      (if nthOracleSubCoalition I sc₀ j = some {0} then cS else 0) +
      (if nthOracleSubCoalition I sc₀ j = some {1} then cR else 0) := fun j _ => by
    by_cases h1 : nthOracleSubCoalition I sc₀ j = some {1} <;>
      by_cases h0 : nthOracleSubCoalition I sc₀ j = some {0} <;> simp [h1, h0]
  rw [Finset.sum_congr rfl hdisj, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [receiverOracleRounds, senderOracleRounds, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]

/-- Setup-averaged semi-honest advantage for a descriptor-indexed protocol family `P` and coalition
simulator family `S` against a descriptor-indexed distinguisher `D`. -/
@[expose] noncomputable def setupSemiHonestAdvantage {Desc : Type*} {m : ℕ}
    {spec : Desc → MultiOracleSpec} {sc : (d : Desc) → Schedule m (spec d)}
    {In : Fin m → Type} {Coins : Desc → Fin m → Type} {Out : Fin m → Type}
    (setup : PMF Desc)
    (P : (d : Desc) → Protocol m (spec d) (sc d) In (Coins d) Out)
    (W : (d : Desc) → MultiOracleWorld (spec d)) (f : Functionality m In Out)
    (I : Finset (Fin m))
    (S : (d : Desc) → CoalitionSimulator (sc d) In (Coins d) Out I)
    (x : Desc → (i : Fin m) → In i)
    (D : (d : Desc) → ((i : I) → PartyView In (Coins d) (sc d) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (setup.bind fun d => (ProbComp.eval (idealJoint f I (S d) (x d))).bind fun r =>
      ProbComp.eval (D d r))
    (setup.bind fun d => ((P d).realJoint (W d) I (x d)).bind fun r => ProbComp.eval (D d r))

/-- Programmatic `j`-th hybrid round environment for composing a family `P` of
`otSpec (F.Carrier d)`-hybrid protocols with `F.ddhOTProbProtocol`. -/
@[expose] noncomputable def ddhOTProbRoundEnvProg (F : PrimeOrderGroupFamily)
    {m : ℕ} {sc₁ : (d : F.Desc) → Schedule m (otSpec (F.Carrier d))}
    {In : Fin m → Type} {Coins₁ : F.Desc → Fin m → Type} {Out : Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d)) (sc₁ d) In (Coins₁ d) Out)
    (I : Finset (Fin m)) (x : (n : ℕ) → F.Desc → (i : Fin m) → In i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc₁ d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc₁ d)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool)
    (j n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (F.Carrier d))
      (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))) :=
  composeRoundEnvProg (P d) (otWorld (F.Carrier d))
    (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
    (fun _ => ddhOTProbSimAll F n d) I (x n d) (D n d) j

/-- General setup-averaged concrete bound for composing any family of `otSpec (F.Carrier d)`-hybrid
protocols `P d` over `Schedule.compose (fun _ => seqBatchOTSchedule 1 _) sc₀` with
`F.ddhOTProbProtocol nSec d`. -/
theorem advantage_bind_compose_ddhOTProb_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec : ℕ)
    {m : ℕ} {sc₀ : Schedule m (otSpec Bool)}
    {In : Fin m → Type} {Coins₁ : F.Desc → Fin m → Type} {Out : Fin m → Type}
    (P : (d : F.Desc) → Protocol m (otSpec (F.Carrier d))
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out)
    (f : Functionality m In Out)
    (S₁ : (d : F.Desc) → (I : Finset (Fin m)) → CoalitionSimulator
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀) In (Coins₁ d) Out I)
    (I : Finset (Fin m)) (x : (n : ℕ) → F.Desc → (i : Fin m) → In i)
    (hP : ∀ d, ProbComp.eval (idealJoint f I (S₁ d I) (x nSec d)) =
      (P d).realJoint (otWorld (F.Carrier d)) I (x nSec d))
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : I) → PartyView In
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀)) i) ×
      ((i : Fin m) → Out i) → ProbComp Bool) :
    setupSemiHonestAdvantage (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d I) (fun _ => ddhOTProbSimAll F nSec d)) (x nSec)
        (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher (ddhOTProbRoundEnvProg F P I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) := by
  unfold setupSemiHonestAdvantage
  let E := ddhOTProbRoundEnvProg F P I x D
  let env (j : ℕ) (d : F.Desc) := composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
    (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => ddhOTProbSimAll F nSec d)
    I (x nSec d) (D nSec d) j
  have hN : ∀ d : F.Desc,
      (Schedule.compose (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) sc₀).oracleRounds ≤
        sc₀.oracleRounds := fun d => le_of_eq <| by
    simpa [one_mul] using Schedule.oracleRounds_compose_const sc₀
      (fun _ => seqBatchOTSchedule 1 (F.Carrier d)) 1
      (fun _ => oracleRounds_seqBatchOTSchedule 1 (F.Carrier d))
  have hcomp := advantage_bind_compose_le_add_sum_roundGame
    (p := (setup nSec).map Sum.inr) (P := P) (W₁ := fun d => otWorld (F.Carrier d))
    (W₂ := fun _ => noOracleWorld) (f := fun _ => f) (S₁ := S₁)
    (Sub := fun d _ => F.ddhOTProbProtocol nSec d) (S₂ := fun d _ => ddhOTProbSimAll F nSec d)
    (I := fun _ => I) (x := fun d => x nSec d) (D := fun d => D nSec d)
    (N := sc₀.oracleRounds) (hN := hN)
  simp only [PMF.bind_map, Function.comp_def, Sum.elim_inr, hP, Game.advantage_self,
    zero_add] at hcomp
  refine hcomp.trans ?_
  rw [sum_receiver_sender_eq_range]
  refine Finset.sum_le_sum fun j _ => ?_
  have heval : ∀ d, ProbComp.eval (E j nSec d) = env j d := fun d =>
    eval_composeRoundEnvProg (P d) (otWorld (F.Carrier d)) noOracleWorld
      (fun _ => F.ddhOTProbProtocol nSec d)
      (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg noOracleWorld J q)
      (fun _ => ddhOTProbSimAll F nSec d) I (x nSec d) (D nSec d) j
  have hcoal : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support →
      nthOracleSubCoalition I sc₀ j = some c.coalition := fun d c hc => by
    have h1 := mem_support_composeRoundEnv_coalition_eq (P d) (otWorld (F.Carrier d)) noOracleWorld
      (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => ddhOTProbSimAll F nSec d)
      I (x nSec d) (D nSec d) j (heval d ▸ hc)
    rwa [nthOracleSubCoalition_compose_one] at h1
  by_cases hrecv : nthOracleSubCoalition I sc₀ j = some {1}
  · simp only [hrecv, ↓reduceIte]
    have hE1 : ∀ d c, Sum.inr c ∈ (ProbComp.eval (E j nSec d)).support → c.coalition = {1} :=
      fun d c hc => Option.some.inj ((hcoal d c hc).symm.trans hrecv)
    simpa only [heval] using F.advantage_bind_roundGame_ddhOTProb_le setup nSec
      (fun d => ddhOTProbSimAll F nSec d) (fun d => ddhOTProbSimAll_receiver F nSec d) (E j) hE1
  · by_cases hsend : nthOracleSubCoalition I sc₀ j = some {0}
    · simp only [hsend, ↓reduceIte]
      peel_binds d r
      cases r with
      | inl b => simp [roundGame]
      | inr c =>
        simp only [roundGame, Sum.elim_inr, otWorld]
        exact advantage_ddhOTProb_sender_round F nSec d
          (Option.some.inj ((hcoal d c (heval d ▸ r_mem)).symm.trans hsend)) c.query c.guess
    · simp only [hrecv, hsend, ↓reduceIte]
      peel_binds d r
      cases r with
      | inl b => simp [roundGame]
      | inr c =>
        have hcc := hcoal d c (heval d ▸ r_mem)
        simp only [roundGame, Sum.elim_inr, otWorld]
        rw [idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne F nSec d
          (fun h1 => hrecv (hcc.trans (congrArg some h1)))
          (fun h0 => hsend (hcc.trans (congrArg some h0))) c.query, Game.advantage_self]

/-! ### Plain-Model Fair-Coin DDH-GMW Instantiations -/

section ProbDDH

variable (F : PrimeOrderGroupFamily)

/-- Deterministic plain-model fair-coin DDH-GMW protocol over a `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def gmwDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) :=
  (gmwGroupOTProtocol (F.generator d) m n k C).compose (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed coalition simulator for `gmwDDHOTProbProtocol` (unrestricted `ProbComp` simulator). -/
@[expose] noncomputable def gmwDDHOTProbSim (nSec : ℕ) (d : F.Desc) (m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTProtocol (F.generator d) m n k C)
    (gmwGroupOTSim (F.generator d) m n k C I) (fun _ => ddhOTProbSimAll F nSec d)

/-- Concrete setup-averaged fair-coin DDH reduction bound for deterministic plain-model GMW
(`noOracleWorld`, unrestricted `ProbComp` simulator `gmwDDHOTProbSim`, no `IsPPTOn` claim;
step toward #1212 and #5293). -/
theorem advantage_gmwDDHOTProb_le (setup : ℕ → PMF F.Desc) (nSec m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n) :
    let sc₀ := gmwOT12Schedule m n k C
    ∀ D, setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (.ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F (fun d => gmwGroupOTProtocol (F.generator d) m n k C)
                I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F (fun d => gmwGroupOTProtocol (F.generator d) m n k C)
                I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  fun D => advantage_bind_compose_ddhOTProb_le F setup nSec
    (fun d => gmwGroupOTProtocol (F.generator d) m n k C) _
    (fun d => gmwGroupOTSim (F.generator d) m n k C) I x
    (fun d => perfectSemiHonestPrivate_gmwGroupOT (F.generator_ne_zero d) m n k C I (x nSec d)) D

/-- Unconditional statistical bound when no OT round has corrupted receiver `{1}`: with no DDH
assumption and against arbitrary unbounded distinguishers, the setup-averaged advantage is at most
`|senderOracleRounds I sc₀| * (2 / 2 ^ nSec)`. -/
theorem advantage_gmwDDHOTProb_of_receiverRounds_empty (setup : ℕ → PMF F.Desc) (nSec m n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hno : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : F.Desc → (i : Fin m) → BitString n) :
    ∀ D, setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (.ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) x D ≤
      ((senderOracleRounds I (gmwOT12Schedule m n k C)).card : ℝ≥0) * (2 / 2 ^ nSec) :=
  fun D => by
    simpa only [hno, Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_add,
      add_zero] using
      advantage_gmwDDHOTProb_le F setup nSec m n k C I (fun _ => x) (fun _ => D)

/-- Unconditional statistical negligibility in `nSec` whenever `receiverOracleRounds = ∅`
(no DDH assumption, unbounded distinguishers, fixed circuit `C`). -/
theorem negligible_advantage_gmwDDHOTProb_of_receiverRounds_empty (setup : ℕ → PMF F.Desc)
    (m n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n) (m * k)) (I : Finset (Fin m))
    (hno : receiverOracleRounds I (gmwOT12Schedule m n k C) = ∅)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n) :
    ∀ D : ℕ → _, Negligible fun nSec =>
        setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
          (fun _ => noOracleWorld) (.ofDeterministic (circuitFunctionality m n k C)) I
          (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) := by
  intro D
  have hle : ∀ nSec, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbProtocol F nSec d m n k C) (fun _ => noOracleWorld)
        (.ofDeterministic (circuitFunctionality m n k C)) I
        (fun d => gmwDDHOTProbSim F nSec d m n k C I) (x nSec) (D nSec) ≤
      (((senderOracleRounds I (gmwOT12Schedule m n k C)).card * 2 : ℕ) : ℝ≥0) / 2 ^ nSec :=
    fun nSec => by
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
        advantage_gmwDDHOTProb_of_receiverRounds_empty F setup nSec m n k C I hno (x nSec)
          (D nSec)
  negligible using hle

/-- Exact zero setup-averaged advantage for the empty coalition `I = ∅`. -/
theorem advantage_gmwDDHOTProb_empty (setup : ℕ → PMF F.Desc) (nSec m n k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * k))
    (x : F.Desc → (i : Fin m) → BitString n) :
    ∀ D, setupSemiHonestAdvantage (setup nSec) (fun d => gmwDDHOTProbProtocol F nSec d m n k C)
        (fun _ => noOracleWorld) (.ofDeterministic (circuitFunctionality m n k C)) ∅
        (fun d => gmwDDHOTProbSim F nSec d m n k C ∅) x D = 0 := by
  intro D
  have h := advantage_gmwDDHOTProb_of_receiverRounds_empty F setup nSec m n k C ∅
    (receiverOracleRounds_empty _) x D
  rw [senderOracleRounds_empty] at h
  exact nonpos_iff_eq_zero.mp (by simpa only [Finset.card_empty, Nat.cast_zero, zero_mul] using h)

/-- Randomized plain-model fair-coin DDH-GMW protocol over a `PrimeOrderGroupFamily`. -/
@[expose] noncomputable def gmwDDHOTProbRandomizedProtocol (nSec : ℕ) (d : F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k)) :=
  (gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C).compose
    (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed coalition simulator for `gmwDDHOTProbRandomizedProtocol` (unrestricted `ProbComp`
simulator). -/
@[expose] noncomputable def gmwDDHOTProbRandomizedSim (nSec : ℕ) (d : F.Desc)
    (m coins n k : ℕ) [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    (I : Finset (Fin m)) :=
  composeSim (gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
    (gmwGroupOTRandomizedSim (F.generator d) m coins n k C I) (fun _ => ddhOTProbSimAll F nSec d)

/-- Concrete setup-averaged fair-coin DDH reduction bound for randomized plain-model GMW and every
proper static coalition `I ≠ Finset.univ` (`noOracleWorld`, unrestricted `ProbComp` simulator
`gmwDDHOTProbRandomizedSim`, no `IsPPTOn` claim; step toward #1212 and #5293). -/
theorem advantage_gmwDDHOTProbRandomized_le (setup : ℕ → PMF F.Desc) (nSec m coins n k : ℕ)
    [NeZero m] (C : Circuit Boolean.signature (m * n + coins) (m * k))
    {I : Finset (Fin m)} (hI : I ≠ Finset.univ)
    (x : (nSec : ℕ) → F.Desc → (i : Fin m) → BitString n) :
    let sc₀ := gmwOT12Schedule m (n + coins) k (C.comp (xorPreludeCircuit m n coins))
    ∀ D, setupSemiHonestAdvantage (setup nSec)
        (fun d => gmwDDHOTProbRandomizedProtocol F nSec d m coins n k C)
        (fun _ => noOracleWorld) (randomizedCircuitFunctionality m coins n k C) I
        (fun d => gmwDDHOTProbRandomizedSim F nSec d m coins n k C I) (x nSec) (D nSec) ≤
      (∑ j ∈ receiverOracleRounds I sc₀,
        Game.advantage
          (F.ddhRealGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F
                (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
                I x D j)) nSec)
          (F.ddhRandomGame setup
            (F.roundEnvToDDHDistinguisher
              (ddhOTProbRoundEnvProg F
                (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C)
                I x D j)) nSec)) +
        ((senderOracleRounds I sc₀).card : ℝ≥0) * (2 / 2 ^ nSec) +
        ((receiverOracleRounds I sc₀).card : ℝ≥0) * (14 / 2 ^ nSec) :=
  fun D => advantage_bind_compose_ddhOTProb_le F setup nSec
    (fun d => gmwGroupOTRandomizedProtocol (F.generator d) m coins n k C) _
    (fun d => gmwGroupOTRandomizedSim (F.generator d) m coins n k C) I x
    (fun d => perfectSemiHonestPrivateProper_gmwGroupOTRandomized (F.generator_ne_zero d)
      m coins n k C I hI (x nSec d)) D

end ProbDDH

end Cslib.Crypto.Protocols.MPC
