/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible

/-!
# Plain-Model DDH-OT Instantiations of the FIPR (2005) OPRF

Composes the group-OT-hybrid OPRF protocol `fiprOPRFGroupOTProtocol`
(`CslibFrontier.Crypto.Protocols.OPRF.FIPR.Protocol`, motivated by
[FreedmanIshaiPinkasReingold2005]) with the Naor–Pinkas DDH oblivious transfer protocols
(`ddhOTProtocol` and `PrimeOrderGroupFamily.ddhOTProbProtocol`, motivated by [NaorPinkas2001] and
reusing `CslibFrontier.Crypto.Protocols.MPC.GMW.FixedDDH` and
`CslibFrontier.Crypto.Protocols.MPC.GMW.ProbDDH`) in the plain model (`noOracleWorld`):

1. **Static reflexive-oracle tracking** (`AllReflOracleRounds`): characterizes schedules whose
   oracle rounds all preserve party indices (`(parties s).1 = s.1`), pinning every hop's
   sub-coalition to `some I` (`nthOracleSubCoalition_of_allReflOracleRounds`) and identifying
   `receiverOracleRounds I sc` with `Finset.range sc.oracleRounds` iff `I = {1}`.
2. **Fixed-group plain-model DDH-OPRF** (`fiprOPRFDDHOTProtocol`, `fiprOPRFDDHOTSim`): proves
   exact zero advantage for `I ≠ {1}` (`semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver`)
   and exact uniform-hop hybrid equality `semiHonestAdvantage = (L * B) * ddhAdvantage`
   (`semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage`) via `fixedDDHOTHybridDistinguisher`.
3. **Fair-coin `PrimeOrderGroupFamily` plain-model DDH-OPRF** (`fiprOPRFDDHOTProbProtocol`,
   `fiprOPRFDDHOTProbSim`): establishes a general descriptor-dependent setup-averaged composition
   bound `advantage_bind_compose_ddhOTProb_refl_le` (via `setupSemiHonestAdvantageDep`), concrete
   four-coalition bounds (`advantage_fiprOPRFDDHOTProb_le`,
   `advantage_fiprOPRFDDHOTProb_eq_zero_of_ne`, `advantage_fiprOPRFDDHOTProb_sender_le`), and
   unconditional statistical negligibility for all non-receiver coalitions `I ≠ {1}` under
   polynomially bounded schedules (`negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver`).

## Scope and modeling boundaries

* **Concrete reductions vs. receiver-side asymptotic DDH security.** All concrete bounds here hold
  unconditionally for arbitrary unbounded distinguishers `D` with unrestricted `ProbComp`
  simulators and no `IsPPTOn` efficiency certificate for `composeRoundEnvProg` (tracked under
  #5293 and #6045). Because `fiprOPRFBatchProtocol` draws exact uniform `(ZMod q)ˣ` blinding coins
  (non-dyadic when `q - 1` is not a power of two), the only asymptotic `Negligible` theorem in
  this module is the unconditional statistical non-receiver bound
  `negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver` (`I ≠ {1}`), which needs no DDH
  assumption or PPT certificate.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.AllReflOracleRounds`: predicate for schedules whose oracle
  rounds preserve party slot indices.
* `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTSim`: plain-model fixed-group DDH-OT FIPR OPRF
  protocol and all-coalition simulator.
* `Cslib.Crypto.Protocols.OPRF.FIPR.setupSemiHonestAdvantageDep`: descriptor-dependent
  setup-averaged semi-honest advantage generalizing `setupSemiHonestAdvantage` to `d`-dependent
  input and output types.
* `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTProbProtocol`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.fiprOPRFDDHOTProbSim`: plain-model fair-coin
  `PrimeOrderGroupFamily` DDH-OT FIPR OPRF protocol and all-coalition simulator.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.allReflOracleRounds_replicate_refl`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.allReflOracleRounds_compose`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.allReflOracleRounds_fiprBatchOTSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.allReflOracleRounds_fiprOPRFGroupOTSchedule`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.nthOracleSubCoalition_of_allReflOracleRounds`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.receiverOracleRounds_of_allReflOracleRounds`: closure and
  sub-coalition characterization of `AllReflOracleRounds`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage`: exact
  zero non-receiver privacy and exact `(L * B) * ddhAdvantage` hybrid equality in the fixed-group
  plain model.
* `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_bind_compose_ddhOTProb_refl_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_fiprOPRFDDHOTProb_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_fiprOPRFDDHOTProb_eq_zero_of_ne`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.advantage_fiprOPRFDDHOTProb_sender_le`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver`:
  setup-averaged concrete four-coalition bounds and unconditional statistical negligibility for
  `I ≠ {1}`.

## References

* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
* [M. Naor and B. Pinkas, *Efficient Oblivious Transfer Protocols*][NaorPinkas2001], SODA 2001,
  SIAM, 2001, pp. 448–457.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Composition
open Cslib.Probability
open scoped NNReal

/-! ### Static reflexive-oracle tracking -/

/-- A schedule whose oracle rounds all preserve slot indices (`(parties s).val = s.val`). -/
@[expose] def AllReflOracleRounds {m : ℕ} {spec : MultiOracleSpec} (sc : Schedule m spec) : Prop :=
  ∀ r ∈ sc, ∀ (op : spec.Op) (parties : Fin (spec.arity op) ↪ Fin m),
    r = .oracle op parties → ∀ s : Fin (spec.arity op), (parties s).val = s.val

/-- `AllReflOracleRounds` holds for `List.replicate k (.oracle op parties)` when `parties`
preserves slot indices. -/
theorem allReflOracleRounds_replicate_refl {m : ℕ} {spec : MultiOracleSpec} (k : ℕ) (op : spec.Op)
    (parties : Fin (spec.arity op) ↪ Fin m) (hp : ∀ s, (parties s).val = s.val) :
    AllReflOracleRounds (List.replicate k (Round.oracle op parties)) := by
  intro r hr op' parties' heq s
  rw [List.eq_of_mem_replicate hr] at heq
  cases heq
  exact hp s

/-- `AllReflOracleRounds` is preserved by `Schedule.compose`. -/
theorem allReflOracleRounds_compose {m : ℕ} {spec₁ spec₂ : MultiOracleSpec}
    {sc₁ : Schedule m spec₁} {sc₂ : (op : spec₁.Op) → Schedule (spec₁.arity op) spec₂}
    (h₁ : AllReflOracleRounds sc₁) (h₂ : ∀ op, AllReflOracleRounds (sc₂ op)) :
    AllReflOracleRounds (Schedule.compose sc₂ sc₁) := by
  induction sc₁ with
  | nil => intro r hr; cases hr
  | cons r rs ih =>
    have hrest : AllReflOracleRounds rs := fun r' hr' => h₁ r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message sender receiver Msg =>
      intro r' hr' op' parties heq
      rcases List.mem_cons.mp hr' with rfl | hmem
      · cases heq
      · exact ih hrest r' hmem op' parties heq
    | oracle op parties =>
      have hp := h₁ (.oracle op parties) List.mem_cons_self op parties rfl
      intro r' hr' op' parties' heq s
      rcases List.mem_append.mp hr' with hmem | hmem
      · rcases List.mem_map.mp hmem with ⟨r₀, hr₀, rfl⟩
        cases r₀ with
        | message _ _ _ => cases heq
        | oracle op₀ parties₀ =>
          cases heq
          change (parties (parties₀ s)).val = s.val
          rw [hp (parties₀ s)]
          exact h₂ op _ hr₀ _ _ rfl s
      · exact ih hrest r' hmem op' parties' heq s

/-- `AllReflOracleRounds` holds for `fiprBatchOTSchedule G q L`. -/
theorem allReflOracleRounds_fiprBatchOTSchedule (G : Type) (q L : ℕ) :
    AllReflOracleRounds (fiprBatchOTSchedule G q L) := by
  intro r hr op parties heq s
  rcases List.mem_cons.mp hr with rfl | hr'
  · cases heq
    rfl
  · rcases List.mem_cons.mp hr' with rfl | hr''
    · cases heq
    · cases hr''

/-- `AllReflOracleRounds` holds for `fiprOPRFGroupOTSchedule G q L B`. -/
theorem allReflOracleRounds_fiprOPRFGroupOTSchedule (G : Type) (q L B : ℕ) :
    AllReflOracleRounds (fiprOPRFGroupOTSchedule G q L B) :=
  allReflOracleRounds_compose
    (allReflOracleRounds_compose (allReflOracleRounds_fiprBatchOTSchedule G q L)
      (fun _ => allReflOracleRounds_replicate_refl (spec := otSpec (ZMod q)ˣ) L ()
        (Function.Embedding.refl (Fin 2)) (fun _ => rfl)))
    (fun _ => allReflOracleRounds_replicate_refl (spec := otSpec G) B ()
      (Function.Embedding.refl (Fin 2)) (fun _ => rfl))

/-- Under `AllReflOracleRounds`, every `otSpec G` oracle round `j < sc.oracleRounds` has static
sub-coalition `some I`. -/
theorem nthOracleSubCoalition_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) (j : ℕ) :
    nthOracleSubCoalition I sc j = if j < sc.oracleRounds then some I else none := by
  induction sc generalizing j with
  | nil => simp [nthOracleSubCoalition, Schedule.oracleRounds]
  | cons r rs ih =>
    have hrest : AllReflOracleRounds rs := fun r' hr' => hrefl r' (List.mem_cons_of_mem _ hr')
    cases r with
    | message sender receiver Msg =>
      rw [nthOracleSubCoalition, Schedule.oracleRounds]
      exact ih hrest j
    | oracle op parties =>
      have hp : parties = Function.Embedding.refl (Fin 2) :=
        Function.Embedding.ext fun s => Fin.ext
          (hrefl (.oracle op parties) List.mem_cons_self op parties rfl s)
      subst hp
      cases j with
      | zero =>
        simp only [nthOracleSubCoalition, Schedule.oracleRounds, Nat.zero_lt_succ, ↓reduceIte]
        congr 1
        ext s
        simp [subCoalition]
      | succ j =>
        simp only [nthOracleSubCoalition, Schedule.oracleRounds, Nat.succ_lt_succ_iff]
        exact ih hrest j

/-- Under `AllReflOracleRounds`, `receiverOracleRounds I sc` is `Finset.range sc.oracleRounds` when
`I = {1}` and `∅` otherwise. -/
theorem receiverOracleRounds_of_allReflOracleRounds {G : Type} {sc : Schedule 2 (otSpec G)}
    (hrefl : AllReflOracleRounds sc) (I : Finset (Fin 2)) :
    receiverOracleRounds I sc = if I = {1} then Finset.range sc.oracleRounds else ∅ := by
  ext j
  simp only [receiverOracleRounds, Finset.mem_filter, Finset.mem_range]
  by_cases hI : I = {1}
  · simp [hI, nthOracleSubCoalition_of_allReflOracleRounds hrefl]
  · simp only [hI, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
    intro hj
    rw [nthOracleSubCoalition_of_allReflOracleRounds hrefl, ite_eq_left hj]
    exact fun h => hI (Option.some.inj h)

/-! ### Plain-model fixed-group DDH-OT FIPR OPRF -/

section FixedDDHOPRF

variable {G : Type} [AddCommGroup G] [DecidableEq G] (g : G) (q L B : ℕ)
  [NeZero q] [Module (ZMod q) G]

/-- Plain-model fixed-group FIPR OPRF composed with Naor–Pinkas `ddhOTProtocol g q`. -/
@[expose] noncomputable def fiprOPRFDDHOTProtocol :=
  (fiprOPRFGroupOTProtocol g q L B).compose (fun _ => ddhOTProtocol g q)

/-- Composed all-coalition simulator for `fiprOPRFDDHOTProtocol`. -/
@[expose] noncomputable def fiprOPRFDDHOTSim (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFGroupOTProtocol g q L B) (fiprOPRFGroupOTSim g q L B I)
    (fun _ => ddhOTSimAll g q)

/-- Exact zero-error plain-model privacy of `fiprOPRFDDHOTProtocol` for every non-receiver
coalition `I ≠ {1}`. -/
theorem semiHonestAdvantage_fiprOPRFDDHOT_eq_zero_of_ne_receiver
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) {I : Finset (Fin 2)}
    (hI : I ≠ {1}) (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i) :
    ∀ D, semiHonestAdvantage (fiprOPRFDDHOTProtocol g q L B) noOracleWorld
      (oprfFunctionality (nrUnitEval g)) I (fiprOPRFDDHOTSim g q L B I) x D = 0 := by
  intro D
  have hle := semiHonestAdvantage_compose_ddhOT_le_sum (g := g) (q := q) hgen
    (fiprOPRFGroupOTProtocol g q L B) (oprfFunctionality (nrUnitEval g))
    (fiprOPRFGroupOTSim g q L B) I x (perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq I x) D
  rw [receiverOracleRounds_of_allReflOracleRounds
    (allReflOracleRounds_fiprOPRFGroupOTSchedule G q L B) I, ite_eq_right hI,
    Finset.sum_empty] at hle
  exact le_antisymm hle zero_le

/-- Exact fixed-group plain-model DDH-OPRF uniform-hop hybrid reduction step
(`= (L * B) * ddhAdvantage` via `fixedDDHOTHybridDistinguisher`, concrete per-instance bound with
unrestricted `ProbComp` simulator and no efficiency certificate). -/
theorem semiHonestAdvantage_fiprOPRFDDHOT_eq_mul_ddhAdvantage
    (hg : g ≠ 0) (hq : q ≤ 2 ^ B) (hgen : ∀ y : G, ∃ k : ZMod q, k • g = y) (I : Finset (Fin 2))
    (x : (i : Fin 2) → (oprfSpec (NRUnitKey q L) (BitString L) G).Query () i) :
    ∀ D, semiHonestAdvantage (fiprOPRFDDHOTProtocol g q L B) noOracleWorld
        (oprfFunctionality (nrUnitEval g)) I (fiprOPRFDDHOTSim g q L B I) x D =
      ((L * B : ℕ) : ℝ≥0) * ddhAdvantage q g
        (fixedDDHOTHybridDistinguisher g q (fiprOPRFGroupOTProtocol g q L B) I x D) := by
  intro D
  unfold fiprOPRFDDHOTProtocol fiprOPRFDDHOTSim
  rw [semiHonestAdvantage_compose_ddhOT_eq_mul_ddhAdvantage (g := g) (q := q) hgen
    (fiprOPRFGroupOTProtocol g q L B) (oprfFunctionality (nrUnitEval g)) I
    (fiprOPRFGroupOTSim g q L B I) x (perfectSemiHonestPrivate_fiprOPRFGroupOT hg hq I x) D]
  exact congrArg (fun n : ℕ => (n : ℝ≥0) * _) (oracleRounds_fiprOPRFGroupOTSchedule G q L B)

end FixedDDHOPRF

/-! ### Descriptor-dependent setup-averaged fair-coin DDH-OT composition -/

/-- Setup-averaged distinguishing advantage allowing `spec`, `In`, `Coins`, and `Out` to depend on
the setup descriptor `d`. -/
@[expose] noncomputable def setupSemiHonestAdvantageDep {Desc : Type*} {m : ℕ}
    {spec : Desc → MultiOracleSpec} {sc : (d : Desc) → Schedule m (spec d)}
    {In Coins Out : Desc → Fin m → Type} (setup : PMF Desc)
    (P : (d : Desc) → Protocol m (spec d) (sc d) (In d) (Coins d) (Out d))
    (W : (d : Desc) → MultiOracleWorld (spec d))
    (f : (d : Desc) → Functionality m (In d) (Out d)) (I : Finset (Fin m))
    (S : (d : Desc) → CoalitionSimulator (sc d) (In d) (Coins d) (Out d) I)
    (x : (d : Desc) → (i : Fin m) → In d i)
    (D : (d : Desc) → ((i : I) → PartyView (In d) (Coins d) (sc d) i) ×
      ((i : Fin m) → Out d i) → ProbComp Bool) : ℝ≥0 :=
  Game.advantage
    (setup.bind fun d =>
      (ProbComp.eval (idealJoint (f d) I (S d) (x d))).bind fun r => ProbComp.eval (D d r))
    (setup.bind fun d => ((P d).realJoint (W d) I (x d)).bind fun r => ProbComp.eval (D d r))

/-- General `d`-dependent setup-averaged composition bound with fair-coin `F.ddhOTProbProtocol`
for any 2-party `otSpec (F.Carrier d)`-hybrid protocol family `P d` whose oracle rounds satisfy
`AllReflOracleRounds` with count `≤ R`, parameterized by any programmatic round-environment family
`E` whose evaluation matches `composeRoundEnv` at `nSec` (e.g., `composeRoundEnvProg`). -/
theorem advantage_bind_compose_ddhOTProb_refl_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (nSec R : ℕ)
    {sc : (d : F.Desc) → Schedule 2 (otSpec (F.Carrier d))}
    {In Coins₁ Out : F.Desc → Fin 2 → Type}
    (P : (d : F.Desc) → Protocol 2 (otSpec (F.Carrier d)) (sc d) (In d) (Coins₁ d) (Out d))
    (f : (d : F.Desc) → Functionality 2 (In d) (Out d))
    (S₁ : (d : F.Desc) → (I : Finset (Fin 2)) →
      CoalitionSimulator (sc d) (In d) (Coins₁ d) (Out d) I)
    (hR : ∀ d, (sc d).oracleRounds ≤ R) (hrefl : ∀ d, AllReflOracleRounds (sc d))
    (I : Finset (Fin 2)) (x : (d : F.Desc) → (i : Fin 2) → In d i)
    (D : (d : F.Desc) →
      ((i : I) → PartyView (In d)
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Coins₁ d) (sc d))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d)) (sc d)) i) ×
      ((i : Fin 2) → Out d i) → ProbComp Bool)
    (E : ℕ → (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge
      (spec₁ := otSpec (F.Carrier d)) (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))))
    (heval : ∀ j d, ProbComp.eval (E j nSec d) =
      composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
        (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
        I (x d) (D d) j) :
    setupSemiHonestAdvantageDep (setup nSec)
        (fun d => (P d).compose fun _ => F.ddhOTProbProtocol nSec d) (fun _ => noOracleWorld) f I
        (fun d => composeSim (P d) (S₁ d I) (fun _ => F.ddhOTProbSimAll nSec d))
        x D ≤
      setupSemiHonestAdvantageDep (setup nSec) P (fun d => otWorld (F.Carrier d)) f I
          (fun d => S₁ d I) x
          (fun d => composeDistinguisher (P d) (fun _ => F.ddhOTProbSimAll nSec d)
            I (x d) (D d)) +
        if I = {1} then
          (∑ j ∈ Finset.range R,
            Game.advantage
              (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher (E j)) nSec)
              (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher (E j)) nSec)) +
            (R : ℝ≥0) * (14 / 2 ^ nSec)
        else if I = {0} then (R : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  let env (j : ℕ) (d : F.Desc) := composeRoundEnv (P d) (otWorld (F.Carrier d)) noOracleWorld
    (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
    I (x d) (D d) j
  have hcomp := advantage_bind_compose_le_add_sum_roundGame
    (p := (setup nSec).map Sum.inr) (P := P) (W₁ := fun d => otWorld (F.Carrier d))
    (W₂ := fun _ => noOracleWorld) (f := f) (S₁ := S₁)
    (Sub := fun d _ => F.ddhOTProbProtocol nSec d) (S₂ := fun d _ => F.ddhOTProbSimAll nSec d)
    (I := fun _ => I) (x := x) (D := D) (N := R) (hN := hR)
  simp only [PMF.bind_map, Function.comp_def, Sum.elim_inr] at hcomp
  refine hcomp.trans (add_le_add_right ?_ _)
  have hcoal (j : ℕ) (d : F.Desc) (c) (hc : Sum.inr c ∈ (env j d).support) :
      c.coalition = I := by
    have h1 := mem_support_composeRoundEnv_coalition_eq (P d) (otWorld (F.Carrier d)) noOracleWorld
      (fun _ => F.ddhOTProbProtocol nSec d) (fun _ => F.ddhOTProbSimAll nSec d)
      I (x d) (D d) j hc
    rw [nthOracleSubCoalition_of_allReflOracleRounds (hrefl d)] at h1
    split_ifs at h1 with hj
    exact (Option.some.inj h1).symm
  by_cases h1 : I = {1}
  · rw [ite_eq_left h1, show (∑ j ∈ Finset.range R,
        Game.advantage (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher (E j)) nSec)
          (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher (E j)) nSec)) +
        (R : ℝ≥0) * (14 / 2 ^ nSec) = ∑ j ∈ Finset.range R,
        (Game.advantage (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher (E j)) nSec)
          (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher (E j)) nSec) + 14 / 2 ^ nSec) by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    refine Finset.sum_le_sum fun j _ => ?_
    have heval' (d : F.Desc) : ProbComp.eval (E j nSec d) = env j d := heval j d
    simpa only [heval'] using F.advantage_bind_roundGame_ddhOTProb_le setup nSec
      (fun d => F.ddhOTProbSimAll nSec d) (fun d => F.ddhOTProbSimAll_receiver nSec d) (E j)
      (fun d c hc => (hcoal j d c (heval' d ▸ hc)).trans h1)
  · by_cases h0 : I = {0}
    · rw [ite_eq_right h1, ite_eq_left h0,
        show (R : ℝ≥0) * (2 / 2 ^ nSec) = ∑ _j ∈ Finset.range R, (2 / 2 ^ nSec : ℝ≥0) by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
      refine Finset.sum_le_sum fun j _ => ?_
      peel_binds d r
      cases r with
      | inl b => simp [roundGame]
      | inr c =>
        rcases c with ⟨op, J, q, guess⟩
        obtain rfl : J = {0} := (hcoal j d ⟨op, J, q, guess⟩ r_mem).trans h0
        simpa only [roundGame, Sum.elim_inr, otWorld, semiHonestAdvantage, ProbComp.eval_bind,
          F.ddhOTProbSimAll_sender] using F.semiHonestAdvantage_ddhOTProb_sender_le nSec d q guess
    · rw [ite_eq_right h1, ite_eq_right h0]
      refine (Finset.sum_le_sum (g := fun _ => (0 : ℝ≥0)) fun j _ => ?_).trans_eq (by simp)
      peel_binds d r
      cases r with
      | inl b => simp [roundGame]
      | inr c =>
        have hcc := hcoal j d c r_mem
        simpa only [roundGame, Sum.elim_inr, otWorld,
          F.idealJoint_ddhOTProbSimAll_eq_realJoint_of_ne nSec d
            (hcc ▸ h1) (hcc ▸ h0) c.query] using (Game.advantage_self _).le

section ProbDDHOPRF

variable (F : PrimeOrderGroupFamily)

/-- Plain-model fair-coin `PrimeOrderGroupFamily` FIPR OPRF over `F.ddhOTProbProtocol`. -/
@[expose] noncomputable def fiprOPRFDDHOTProbProtocol (nSec : ℕ) (d : F.Desc) (L B : ℕ) :=
  (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B).compose
    (fun _ => F.ddhOTProbProtocol nSec d)

/-- Composed all-coalition simulator for `fiprOPRFDDHOTProbProtocol`. -/
@[expose] noncomputable def fiprOPRFDDHOTProbSim (nSec : ℕ) (d : F.Desc) (L B : ℕ)
    (I : Finset (Fin 2)) :=
  composeSim (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
    (fiprOPRFGroupOTSim (F.generator d) (F.order d) L B I) (fun _ => F.ddhOTProbSimAll nSec d)

/-- Concrete setup-averaged four-coalition bound for `fiprOPRFDDHOTProbProtocol`
(`noOracleWorld`, unrestricted `ProbComp` simulator `fiprOPRFDDHOTProbSim`, no `IsPPTOn` claim),
parameterized by any round-environment family `E` matching `composeRoundEnv` at `nSec`. -/
theorem advantage_fiprOPRFDDHOTProb_le (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B) (I : Finset (Fin 2))
    (x : (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i)
    (D : (d : F.Desc) →
      ((i : I) → PartyView
        ((oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query ())
        (Schedule.ComposedCoins (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))
          (Schedule.ComposedCoins (fun _ _ => Unit)
            (Schedule.ComposedCoins (fun _ _ => Unit) (FIPRCoins (F.order d) L)
              (fiprBatchOTSchedule (F.Carrier d) (F.order d) L))
            (Schedule.compose (fun _ => seqBatchOTSchedule L (ZMod (F.order d))ˣ)
              (fiprBatchOTSchedule (F.Carrier d) (F.order d) L)))
          (fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) L B))
        (Schedule.compose (fun _ => ddhOTSchedule (F.Carrier d))
          (fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) L B)) i) ×
      ((i : Fin 2) →
        (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Answer () i) →
      ProbComp Bool)
    (E : ℕ → (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge
      (spec₁ := otSpec (F.Carrier d)) (fun _ => ddhOTSchedule (F.Carrier d))
      (fun _ => DDHOTCoinsWith DDHOTSenderBitCoins (List Bool))))
    (heval : ∀ j d, ProbComp.eval (E j nSec d) =
      composeRoundEnv (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
        (otWorld (F.Carrier d)) noOracleWorld (fun _ => F.ddhOTProbProtocol nSec d)
        (fun _ => F.ddhOTProbSimAll nSec d) I (x d) (D d) j) :
    setupSemiHonestAdvantageDep (setup nSec) (fun d => fiprOPRFDDHOTProbProtocol F nSec d L B)
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprOPRFDDHOTProbSim F nSec d L B I) x D ≤
      if I = {1} then
        (∑ j ∈ Finset.range (L * B),
          Game.advantage
            (F.ddhRealGame setup (F.roundEnvToDDHDistinguisher (E j)) nSec)
            (F.ddhRandomGame setup (F.roundEnvToDDHDistinguisher (E j)) nSec)) +
          ((L * B : ℕ) : ℝ≥0) * (14 / 2 ^ nSec)
      else if I = {0} then ((L * B : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) else 0 := by
  have hgen := advantage_bind_compose_ddhOTProb_refl_le F setup nSec (L * B)
    (fun d => fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
    (fun d => oprfFunctionality (nrUnitEval (F.generator d)))
    (fun d => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B)
    (fun d => le_of_eq (oracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) L B))
    (fun d => allReflOracleRounds_fiprOPRFGroupOTSchedule (F.Carrier d) (F.order d) L B)
    I x D E heval
  have houter : setupSemiHonestAdvantageDep (setup nSec)
      (fun d => fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
      (fun d => otWorld (F.Carrier d)) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
      (fun d => fiprOPRFGroupOTSim (F.generator d) (F.order d) L B I) x
      (fun d => composeDistinguisher (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
        (fun _ => F.ddhOTProbSimAll nSec d) I (x d) (D d)) = 0 := by
    unfold setupSemiHonestAdvantageDep
    rw [PMF.bind_congr_on_support (setup nSec) _ _ fun d hd => by
      rw [perfectSemiHonestPrivate_fiprOPRFGroupOT (F.generator_ne_zero d) (hB d hd) I (x d)],
      Game.advantage_self]
  unfold fiprOPRFDDHOTProbProtocol fiprOPRFDDHOTProbSim
  simpa only [houter, zero_add] using hgen

/-- Exact `= 0` setup-averaged advantage of `fiprOPRFDDHOTProbProtocol` for
`I ∈ {∅, Finset.univ}`. -/
theorem advantage_fiprOPRFDDHOTProb_eq_zero_of_ne (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B) {I : Finset (Fin 2)}
    (h1 : I ≠ {1}) (h0 : I ≠ {0})
    (x : (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i) :
    ∀ D, setupSemiHonestAdvantageDep (setup nSec) (fun d => fiprOPRFDDHOTProbProtocol F nSec d L B)
      (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
      (fun d => fiprOPRFDDHOTProbSim F nSec d L B I) x D = 0 := by
  intro D
  have hle := advantage_fiprOPRFDDHOTProb_le F setup nSec L B hB I x D
    (fun j n d => composeRoundEnvProg (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
      (otWorld (F.Carrier d))
      (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
      (fun _ => F.ddhOTProbSimAll n d) I (x d) (D d) j)
    (fun j d => eval_composeRoundEnvProg _ _ _ _
      (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg _ J q) _ _ _ _ _)
  rw [ite_eq_right h1, ite_eq_right h0] at hle
  exact le_antisymm hle zero_le

/-- Unconditional statistical sender privacy of `fiprOPRFDDHOTProbProtocol`. -/
theorem advantage_fiprOPRFDDHOTProb_sender_le (setup : ℕ → PMF F.Desc) (nSec L B : ℕ)
    (hB : ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B)
    (x : (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)).Query () i) :
    ∀ D, setupSemiHonestAdvantageDep (setup nSec) (fun d => fiprOPRFDDHOTProbProtocol F nSec d L B)
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) {0}
        (fun d => fiprOPRFDDHOTProbSim F nSec d L B {0}) x D ≤
      ((L * B : ℕ) : ℝ≥0) * (2 / 2 ^ nSec) := by
  intro D
  have hle := advantage_fiprOPRFDDHOTProb_le F setup nSec L B hB {0} x D
    (fun j n d => composeRoundEnvProg (fiprOPRFGroupOTProtocol (F.generator d) (F.order d) L B)
      (otWorld (F.Carrier d))
      (fun _ J q => (F.ddhOTProbProtocol n d).realJointProg noOracleWorld J q)
      (fun _ => F.ddhOTProbSimAll n d) {0} (x d) (D d) j)
    (fun j d => eval_composeRoundEnvProg _ _ _ _
      (fun _ J q => (F.ddhOTProbProtocol nSec d).eval_realJointProg _ J q) _ _ _ _ _)
  rw [ite_eq_right (by decide : ({0} : Finset (Fin 2)) ≠ {1}), ite_eq_left rfl] at hle
  exact hle

/-- Unconditional statistical asymptotic security of `fiprOPRFDDHOTProbProtocol` for every
non-receiver coalition `I ≠ {1}` and polynomially bounded schedules `L B : ℕ → ℕ` with
`F.order d ≤ 2 ^ B nSec` on `(setup nSec).support` (no DDH assumption, unbounded distinguishers,
unrestricted `ProbComp` simulator). -/
theorem negligible_advantage_fiprOPRFDDHOTProb_of_ne_receiver (setup : ℕ → PMF F.Desc)
    (L B : ℕ → ℕ) (hL : PolynomiallyBounded L) (hB_poly : PolynomiallyBounded B)
    (hB : ∀ nSec, ∀ d ∈ (setup nSec).support, F.order d ≤ 2 ^ B nSec) {I : Finset (Fin 2)}
    (hI : I ≠ {1})
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) →
      (oprfSpec (NRUnitKey (F.order d) (L n)) (BitString (L n)) (F.Carrier d)).Query () i) :
    ∀ D : (n : ℕ) → _, Negligible fun nSec =>
      setupSemiHonestAdvantageDep (setup nSec)
        (fun d => fiprOPRFDDHOTProbProtocol F nSec d (L nSec) (B nSec))
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprOPRFDDHOTProbSim F nSec d (L nSec) (B nSec) I) (x nSec) (D nSec) := by
  intro D
  have hle : ∀ nSec, setupSemiHonestAdvantageDep (setup nSec)
        (fun d => fiprOPRFDDHOTProbProtocol F nSec d (L nSec) (B nSec))
        (fun _ => noOracleWorld) (fun d => oprfFunctionality (nrUnitEval (F.generator d))) I
        (fun d => fiprOPRFDDHOTProbSim F nSec d (L nSec) (B nSec) I) (x nSec) (D nSec) ≤
      (((L nSec * B nSec * 2 : ℕ) : ℝ≥0)) / 2 ^ nSec := fun nSec => by
    by_cases h0 : I = {0}
    · subst h0
      exact (advantage_fiprOPRFDDHOTProb_sender_le F setup nSec (L nSec) (B nSec) (hB nSec)
        (x nSec) (D nSec)).trans_eq (by push_cast; ring)
    · rw [advantage_fiprOPRFDDHOTProb_eq_zero_of_ne F setup nSec (L nSec) (B nSec) (hB nSec)
        hI h0 (x nSec) (D nSec)]
      exact zero_le
  negligible using hle

end ProbDDHOPRF

end Cslib.Crypto.Protocols.OPRF.FIPR
