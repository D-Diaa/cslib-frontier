/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.NIZK.CRS
public import CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# The Naor–Yung double-encryption transform

The Naor–Yung transform [NaorYung1990] turns a public-key encryption scheme `E` secure against
chosen-plaintext attacks into one secure against non-adaptive chosen-ciphertext attacks. A public
key holds two independent public keys `pk₀, pk₁` of `E` and a reference string of a NIZK proof
system `N`. Encryption encrypts the message under both keys with independent coins and proves that
the two ciphertexts encrypt the same message. Decryption checks the proof and decrypts the first
ciphertext with `sk₀`.

`cca1Experiment` is the non-adaptive chosen-ciphertext experiment of the scheme: the adversary
queries a decryption oracle, then chooses two messages, and guesses from the challenge without
further queries. `cca1On_advantage_le` bounds its advantage by six hops with no factor in the
number of decryption queries:

* zero knowledge replaces the reference string and the challenge proof by simulated ones;
* chosen-plaintext security of `E` under `pk₁` switches the second challenge ciphertext;
* the decryption oracle switches from `sk₀` to `sk₁`; the runs differ only after a query that
  verifies but decrypts differently under the two keys, and such a query is a false statement with
  an accepting proof, so this hop costs the reference-string indistinguishability and adaptive
  soundness advantages;
* chosen-plaintext security of `E` under `pk₀` switches the first challenge ciphertext;
* the oracle switches back, and zero knowledge restores the real proof.

The decryption-oracle switch uses the difference lemma
`Cslib.ProbOracleComp.IdenticalUntilBad.bind_apply_le` with a state that records the first bad
query, so its error is the probability that some query is bad, not a sum over queries.

## Main definitions

* `Cslib.Crypto.Protocols.NaorYung.scheme`: the Naor–Yung public-key encryption scheme.
* `Cslib.Crypto.Protocols.NaorYung.Adversary`, `Cslib.Crypto.Protocols.NaorYung.cca1Experiment`,
  `Cslib.Crypto.Protocols.NaorYung.cca1Advantage`: the non-adaptive chosen-ciphertext experiment.
* `Cslib.Crypto.Protocols.NaorYung.zkAdversary`, `Cslib.Crypto.Protocols.NaorYung.cpaAdversary`,
  `Cslib.Crypto.Protocols.NaorYung.soundnessAdversary`,
  `Cslib.Crypto.Protocols.NaorYung.crsDistinguisher`: the reductions.

## Main results

* `Cslib.Crypto.Protocols.NaorYung.scheme_correct`: correctness from perfect correctness of `E`
  and perfect completeness of `N`.
* `Cslib.Crypto.Protocols.NaorYung.eval_soundnessExperiment_eq`: under perfect correctness of
  `E`, the soundness experiment is the reference-string distinguisher on an honest reference
  string.
* `Cslib.Crypto.Protocols.NaorYung.cca1On_advantage_le`,
  `Cslib.Crypto.Protocols.NaorYung.cca1_advantage_le`: the six-hop bound.

## References

* [M. Naor and M. Yung, *Public-key cryptosystems provably secure against chosen ciphertext
  attacks*][NaorYung1990].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.NaorYung

open Probability
open scoped NNReal ENNReal

variable {PK SK M R C CRS Trap Pi σ : Type}

/-- The equal-plaintext relation: `(m, r₀, r₁)` witnesses that `(c₀, c₁)` encrypts `m` under
`(pk₀, pk₁)` with coins `r₀` and `r₁`. -/
def EqualRel (E : ExplicitCoinPKE PK SK M R C) : M × R × R → PK × PK × C × C → Prop
  | (m, r₀, r₁), (pk₀, pk₁, c₀, c₁) => c₀ = E.encDet pk₀ m r₀ ∧ c₁ = E.encDet pk₁ m r₁

/-- Decryption with the key stored in `sk = (sk', pk₀, pk₁, crs)`: check the proof, then decrypt the
first ciphertext (or the second if `useSecond`) with `sk'`. -/
def decryptWith (E : ExplicitCoinPKE PK SK M R C)
    (N : CRSNIZK CRS Trap (PK × PK × C × C) (M × R × R) Pi) (useSecond : Bool)
    (sk : SK × PK × PK × CRS) (ct : C × C × Pi) : Option M :=
  let (sk', pk₀, pk₁, crs) := sk
  let (c₀, c₁, π) := ct
  if N.verify crs (pk₀, pk₁, c₀, c₁) π then E.dec sk' (if useSecond then c₁ else c₀) else none

/-- The Naor–Yung scheme [NaorYung1990]: two key pairs of `E` and an honest reference string of
`N`; encryption under both public keys with a proof of plaintext equality; decryption with `sk₀`
after checking the proof. -/
def scheme (E : ExplicitCoinPKE PK SK M R C)
    (N : CRSNIZK CRS Trap (PK × PK × C × C) (M × R × R) Pi) :
    PKE (PK × PK × CRS) (SK × PK × PK × CRS) M (C × C × Pi) where
  keyGen := do
    let k₀ ← E.keyGen
    let k₁ ← E.keyGen
    let crs ← N.setup
    return ((k₀.1, k₁.1, crs), (k₀.2, k₀.1, k₁.1, crs))
  encrypt pk m := do
    let (pk₀, pk₁, crs) := pk
    let r₀ ← E.sampleCoins
    let r₁ ← E.sampleCoins
    let π ← N.prove crs (pk₀, pk₁, E.encDet pk₀ m r₀, E.encDet pk₁ m r₁) (m, r₀, r₁)
    return (E.encDet pk₀ m r₀, E.encDet pk₁ m r₁, π)
  decrypt := decryptWith E N false

/-- **Correctness of the Naor–Yung scheme**: if `E` decrypts every encryption under a generated key
pair and `N` is perfectly complete for `EqualRel E`, the scheme is correct. -/
theorem scheme_correct (E : ExplicitCoinPKE PK SK M R C)
    (N : CRSNIZK CRS Trap (PK × PK × C × C) (M × R × R) Pi)
    (hE : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m r,
      E.dec keys.2 (E.encDet keys.1 m r) = some m)
    (hN : N.Complete (EqualRel E)) : (scheme E N).Correct := by
  intro keys hkeys m ct hct
  simp only [scheme] at hkeys hct
  supp_cases hkeys with ⟨k₀, hk₀, k₁, -, crs, hcrs, rfl⟩
  supp_cases hct with ⟨r₀, -, r₁, -, π, hπ, rfl⟩
  simp only [scheme, decryptWith, hN crs hcrs _ _ ⟨rfl, rfl⟩ π hπ, ↓reduceIte, Bool.false_eq_true]
  exact hE k₀ hk₀ m r₀

/-- A non-adaptive chosen-ciphertext adversary against `scheme E N`: it chooses a message pair and
a state with access to a decryption oracle, then guesses from the challenge with no oracle. -/
structure Adversary (PK C CRS Pi M σ : Type) where
  /-- Receive the public key and choose a message pair and a state, querying decryption. -/
  choose : PK × PK × CRS → ProbOracleComp (fun _ : C × C × Pi => Option M) (MessagePair M × σ)
  /-- Receive the state and the challenge ciphertext and output a guess. -/
  guess : σ → C × C × Pi → ProbComp Bool

/-- A message pair is admissible for the Naor–Yung public key when it is admissible for both
component public keys. -/
def validBoth (valid : PK → M → M → Bool) (pk : PK × PK × CRS) (pair : MessagePair M) : Bool :=
  let (pk₀, pk₁, _) := pk
  valid pk₀ pair.msg₀ pair.msg₁ && valid pk₁ pair.msg₀ pair.msg₁

section Experiments

variable (valid : PK → M → M → Bool) (E : ExplicitCoinPKE PK SK M R C)
  (N : CRSNIZK CRS Trap (PK × PK × C × C) (M × R × R) Pi) (A : Adversary PK C CRS Pi M σ)

/-- The non-adaptive chosen-ciphertext experiment of `scheme E N` with admissibility predicate
`valid`: the adversary queries the decryption oracle, chooses a pair, and on an admissible pair
guesses from an encryption of the message selected by `b`. -/
def cca1Experiment (b : Bool) : Experiment := do
  let keys ← (scheme E N).keyGen
  let choice ← ProbOracleComp.run (A.choose keys.1) fun ct =>
    pure ((scheme E N).decrypt keys.2 ct)
  if validBoth valid keys.1 choice.1 then
    let ct ← (scheme E N).encrypt keys.1 (choice.1.select b)
    A.guess choice.2 ct
  else
    return false

/-- The non-adaptive chosen-ciphertext advantage of `A` against `scheme E N`. -/
noncomputable def cca1Advantage : ℝ≥0 :=
  Experiment.advantage (cca1Experiment valid E N A false) (cca1Experiment valid E N A true)

/-- The zero-knowledge distinguisher of the first and last hops: it plays the experiment with the
given reference string up to the challenge, submits the challenge statement and witness, and
finishes the experiment with the received proof. -/
def zkAdversary (b : Bool) :
    TwoStage CRS ((PK × PK × C × C) × (M × R × R)) Pi Bool (Bool × σ × C × C) where
  choose crs := do
    let k₀ ← E.keyGen
    let k₁ ← E.keyGen
    let choice ← ProbOracleComp.run (A.choose (k₀.1, k₁.1, crs)) fun ct =>
      pure (decryptWith E N false (k₀.2, k₀.1, k₁.1, crs) ct)
    let r₀ ← E.sampleCoins
    let r₁ ← E.sampleCoins
    let c₀ := E.encDet k₀.1 (choice.1.select b) r₀
    let c₁ := E.encDet k₁.1 (choice.1.select b) r₁
    return (((k₀.1, k₁.1, c₀, c₁), (choice.1.select b, r₀, r₁)),
      (validBoth valid (k₀.1, k₁.1, crs) choice.1, choice.2, c₀, c₁))
  guess := fun (ok, st, c₀, c₁) π => if ok then A.guess st (c₀, c₁, π) else return false

/-- The chosen-plaintext adversary against `E`: with `useFirst = false` the challenge key plays
`pk₁` and the decryption oracle uses `sk₀`; with `useFirst = true` it plays `pk₀` and the oracle
uses `sk₁`. It generates the other key pair and a simulated reference string itself. -/
def cpaAdversary (useFirst : Bool) :
    TwoStage PK (MessagePair M) C Bool (Bool × σ × (PK × PK × CRS) × Trap × C) where
  choose pkc := do
    let ko ← E.keyGen
    let ct ← N.simSetup
    let pk : PK × PK × CRS := if useFirst then (pkc, ko.1, ct.1) else (ko.1, pkc, ct.1)
    let choice ← ProbOracleComp.run (A.choose pk) fun c =>
      pure (decryptWith E N useFirst (ko.2, pk) c)
    let ro ← E.sampleCoins
    return (choice.1, (valid ko.1 choice.1.msg₀ choice.1.msg₁, choice.2, pk, ct.2,
      E.encDet ko.1 (choice.1.select useFirst) ro))
  guess := fun (ok, st, (pk₀, pk₁, crs), trap, co) cc => do
    let c₀ := if useFirst then cc else co
    let c₁ := if useFirst then co else cc
    if ok then
      let π ← N.simProve crs trap (pk₀, pk₁, c₀, c₁)
      A.guess st (c₀, c₁, π)
    else
      return false

/-- A decryption query is bad when its proof verifies but the two ciphertexts decrypt differently
under `sk₀` and `sk₁`. -/
def badQuery [DecidableEq M] (k₀ k₁ : PK × SK) (crs : CRS) (ct : C × C × Pi) : Bool :=
  let (c₀, c₁, π) := ct
  N.verify crs (k₀.1, k₁.1, c₀, c₁) π && decide (E.dec k₀.2 c₀ ≠ E.dec k₁.2 c₁)

/-- The decryption oracle with `sk₀` that also records the first bad query. -/
def recordingOracle [DecidableEq M] (k₀ k₁ : PK × SK) (crs : CRS) (ct : C × C × Pi) :
    StateT (Option (C × C × Pi)) ProbComp (Option M) := fun s =>
  pure (decryptWith E N false (k₀.2, k₀.1, k₁.1, crs) ct,
    s.or (if badQuery E N k₀ k₁ crs ct then some ct else none))

/-- The soundness adversary: given a reference string, it generates both key pairs, runs the
adversary's first stage with the `sk₀` oracle, and outputs the statement and proof of the first bad
query, if any. -/
def soundnessAdversary [DecidableEq M] (crs : CRS) : ProbComp (Option ((PK × PK × C × C) × Pi)) :=
  do
  let k₀ ← E.keyGen
  let k₁ ← E.keyGen
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (recordingOracle E N k₀ k₁ crs)) (A.choose (k₀.1, k₁.1, crs))).run none
  return out.2.map fun (c₀, c₁, π) => ((k₀.1, k₁.1, c₀, c₁), π)

/-- The reference-string distinguisher: whether the soundness adversary finds a bad query. -/
def crsDistinguisher [DecidableEq M] (crs : CRS) : Experiment :=
  Option.isSome <$> soundnessAdversary E N A crs

end Experiments

/-! ### Deterministic oracles that agree until a bad query -/

section UntilBad

variable {Q Ans α : Type}

/-- The deterministic oracle `o` with a state that records the first query satisfying `isBad`. -/
private noncomputable def recorder (o : Q → Ans) (isBad : Q → Bool) (q : Q) :
    StateT (Option Q) PMF Ans :=
  fun s => PMF.pure (o q, s.or (if isBad q then some q else none))

private theorem eval_run_eq_map_runWith (o : Q → Ans) (isBad : Q → Bool)
    (prog : ProbOracleComp (fun _ : Q => Ans) α) :
    ProbComp.eval (ProbOracleComp.run prog fun q => pure (o q)) =
      (ProbOracleComp.runWith (recorder o isBad) prog none).map Prod.fst := by
  rw [ProbOracleComp.runWith_map_fst_of_reply (recorder o isBad) (fun q => PMF.pure (o q))
    (fun q s => by simp [recorder]) prog none, OracleComp.evalWith_eq_interpret,
    ProbOracleComp.interpret_pure_eq_eval_run]

private theorem identicalUntilBad_recorder (o₁ o₂ : Q → Ans) (isBad : Q → Bool)
    (hagree : ∀ q, isBad q = false → o₁ q = o₂ q) :
    ProbOracleComp.IdenticalUntilBad (recorder o₁ isBad) (recorder o₂ isBad)
      (fun s => s.isSome) := by
  refine ProbOracleComp.identicalUntilBad_iff.mpr ⟨fun q s hs a s' hs' => ?_, ?_, ?_⟩
  · cases s with
    | some _ => simp at hs
    | none =>
      cases hb : isBad q
      · simp [recorder, hb, hagree q hb]
      · have hne : ∀ o : Q → Ans, (a, s') ≠ (o q, some q) := fun o h => by
          obtain ⟨-, rfl⟩ := Prod.mk.inj h
          simp at hs'
        simp [recorder, hb, PMF.pure_apply, hne o₁, hne o₂]
  all_goals
    rintro q (_ | _) hs x hx
    · simp at hs
    · simp only [recorder, Option.some_or, PMF.support_pure, Set.mem_singleton_iff] at hx
      simp [hx]

/-- Two deterministic oracles that agree on every query that is not bad give runs whose
continuations differ by at most the probability that the first run makes a bad query. -/
private theorem eval_run_bind_le (o₁ o₂ : Q → Ans) (isBad : Q → Bool)
    (hagree : ∀ q, isBad q = false → o₁ q = o₂ q)
    (prog : ProbOracleComp (fun _ : Q => Ans) α) (next : α → Game) :
    (ProbComp.eval (ProbOracleComp.run prog fun q => pure (o₁ q))).bind next true ≤
        (ProbComp.eval (ProbOracleComp.run prog fun q => pure (o₂ q))).bind next true +
          ((ProbOracleComp.runWith (recorder o₁ isBad) prog none).map fun x => x.2.isSome) true ∧
      (ProbComp.eval (ProbOracleComp.run prog fun q => pure (o₂ q))).bind next true ≤
        (ProbComp.eval (ProbOracleComp.run prog fun q => pure (o₁ q))).bind next true +
          ((ProbOracleComp.runWith (recorder o₁ isBad) prog none).map fun x => x.2.isSome) true :=
    by
  have hiub := identicalUntilBad_recorder o₁ o₂ isBad hagree
  have h₁ := hiub.bind_apply_le prog none (fun x => next x.1) true
  have h₂ := hiub.symm.bind_apply_le prog none (fun x => next x.1) true
  rw [← hiub.bad_eq] at h₂
  rw [← Cslib.Probability.PMF.map_apply_eq_toOuterMeasure] at h₁ h₂
  simp only [eval_run_eq_map_runWith _ isBad, PMF.bind_map, Function.comp_def]
  exact ⟨h₁, h₂⟩

/-- A query recorded by `recorder` is bad. -/
private theorem isBad_of_mem_support_runWith_recorder (o : Q → Ans) (isBad : Q → Bool)
    (prog : ProbOracleComp (fun _ : Q => Ans) α) {y : α × Option Q}
    (hy : y ∈ (ProbOracleComp.runWith (recorder o isBad) prog none).support) {q : Q}
    (hq : y.2 = some q) : isBad q = true := by
  rw [ProbOracleComp.runWith_eq_run_interpret] at hy
  refine ProbOracleComp.run_interpret_invariant (recorder o isBad)
    (fun s => ∀ q, s = some q → isBad q = true) (fun q' s hs a s' hmem => ?_) prog none
    (by simp) y.1 y.2 hy q hq
  simp only [recorder, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  obtain ⟨-, rfl⟩ := hmem
  intro q₀ hq₀
  cases s with
  | some s => exact hs q₀ hq₀
  | none =>
    by_cases hb : isBad q' = true
    · simp only [hb, Option.none_or, ↓reduceIte, Option.some.injEq] at hq₀
      exact hq₀ ▸ hb
    · simp [hb] at hq₀

end UntilBad

/-! ### The six hops -/

private theorem pmf_bind_comm2 {α β γ δ : Type} (a : PMF α) (b : PMF β) (c : PMF γ)
    (f : α → β → γ → PMF δ) :
    (a.bind fun x => b.bind fun y => c.bind fun z => f x y z) =
      c.bind fun z => a.bind fun x => b.bind fun y => f x y z := by
  rw [← PMF.bind_comm a c]
  congr 1; funext x
  exact PMF.bind_comm b c (f x)

section Security

variable (valid : PK → M → M → Bool) (E : ExplicitCoinPKE PK SK M R C)
  (N : CRSNIZK CRS Trap (PK × PK × C × C) (M × R × R) Pi) (A : Adversary PK C CRS Pi M σ)

/-- The hybrid experiments: a simulated reference string and proof, the decryption oracle with
`sk₀` or (`useSecond`) `sk₁`, and the challenge ciphertexts encrypting the messages selected by
`b₀` and `b₁`. -/
private def hybrid (useSecond b₀ b₁ : Bool) : Experiment := do
  let k₀ ← E.keyGen
  let k₁ ← E.keyGen
  let ct ← N.simSetup
  let choice ← ProbOracleComp.run (A.choose (k₀.1, k₁.1, ct.1)) fun c =>
    pure (decryptWith E N useSecond (if useSecond then k₁.2 else k₀.2, k₀.1, k₁.1, ct.1) c)
  if validBoth valid (k₀.1, k₁.1, ct.1) choice.1 then
    let r₀ ← E.sampleCoins
    let r₁ ← E.sampleCoins
    let c₀ := E.encDet k₀.1 (choice.1.select b₀) r₀
    let c₁ := E.encDet k₁.1 (choice.1.select b₁) r₁
    let π ← N.simProve ct.1 ct.2 (k₀.1, k₁.1, c₀, c₁)
    A.guess choice.2 (c₀, c₁, π)
  else
    return false

private theorem eval_cca1Experiment_eq_zkReal (b : Bool) :
    ProbComp.eval (cca1Experiment valid E N A b) =
      ProbComp.eval (N.zkRealExperiment (zkAdversary valid E N A b)) := by
  simp only [cca1Experiment, CRSNIZK.zkRealExperiment, zkAdversary, scheme, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [pmf_bind_comm2]
  congr 1; funext crs; congr 1; funext k₀; congr 1; funext k₁; congr 1; funext choice
  cases validBoth valid (k₀.1, k₁.1, crs) choice.1 <;>
    simp [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

private theorem eval_hybrid_eq_zkSim (b : Bool) :
    ProbComp.eval (hybrid valid E N A false b b) =
      ProbComp.eval (N.zkSimExperiment (zkAdversary valid E N A b)) := by
  simp only [hybrid, CRSNIZK.zkSimExperiment, zkAdversary, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [pmf_bind_comm2]
  congr 1; funext ct; congr 1; funext k₀; congr 1; funext k₁; congr 1; funext choice
  cases validBoth valid (k₀.1, k₁.1, ct.1) choice.1 <;>
    simp [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_const]

private theorem eval_hybrid_eq_cpa_second (b : Bool) :
    ProbComp.eval (hybrid valid E N A false false b) =
      ProbComp.eval (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A false) b) := by
  simp only [hybrid, PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE,
    ExplicitCoinPKE.encrypt, cpaAdversary, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm (ProbComp.eval E.keyGen) (ProbComp.eval E.keyGen)]
  congr 1; funext k₁; congr 1; funext k₀; congr 1; funext ct; congr 1; funext choice
  rcases Bool.eq_false_or_eq_true (valid k₀.1 choice.1.msg₀ choice.1.msg₁) with h₀ | h₀ <;>
    rcases Bool.eq_false_or_eq_true (valid k₁.1 choice.1.msg₀ choice.1.msg₁) with h₁ | h₁ <;>
    simp only [validBoth, h₀, h₁, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]

private theorem eval_hybrid_eq_cpa_first (b : Bool) :
    ProbComp.eval (hybrid valid E N A true b true) =
      ProbComp.eval (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A true) b) := by
  simp only [hybrid, PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE,
    ExplicitCoinPKE.encrypt, cpaAdversary, ↓reduceIte, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext k₀; congr 1; funext k₁; congr 1; funext ct; congr 1; funext choice
  rcases Bool.eq_false_or_eq_true (valid k₀.1 choice.1.msg₀ choice.1.msg₁) with h₀ | h₀ <;>
    rcases Bool.eq_false_or_eq_true (valid k₁.1 choice.1.msg₀ choice.1.msg₁) with h₁ | h₁ <;>
    simp only [validBoth, h₀, h₁, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_const]
  exact PMF.bind_comm _ _ _

/-- Under perfect correctness of `E`, the soundness adversary wins exactly when it finds a bad
query: a recorded query verifies and decrypts differently under the two keys, so its statement is
false. The soundness experiment is the reference-string distinguisher run on an honest reference
string. -/
theorem eval_soundnessExperiment_eq [DecidableEq M]
    (hE : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m r,
      E.dec keys.2 (E.encDet keys.1 m r) = some m) :
    ProbComp.eval (N.soundnessExperiment (EqualRel E) (soundnessAdversary E N A)) =
      ProbComp.eval (N.setup >>= crsDistinguisher E N A) := by
  classical
  simp only [CRSNIZK.soundnessExperiment, crsDistinguisher, soundnessAdversary,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
  congr 1; funext crs
  refine Probability.PMF.bind_congr_on_support _ _ _ fun k₀ hk₀ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun y hy => ?_
  have hh : (fun q state => ProbComp.eval (recordingOracle E N k₀ k₁ crs q state)) =
      recorder (fun c => decryptWith E N false (k₀.2, k₀.1, k₁.1, crs) c)
        (badQuery E N k₀ k₁ crs) := by
    funext q state
    simp [recordingOracle, recorder, ProbComp.eval_pure]
  rw [hh] at hy
  rw [PMF.pure_map]
  rcases hy₂ : y.2 with _ | ct
  · rfl
  · have hbad := isBad_of_mem_support_runWith_recorder _ _ _ hy hy₂
    simp only [badQuery, Bool.and_eq_true, decide_eq_true_eq] at hbad
    simp only [Option.map_some, Option.isSome_some, hbad.1, Bool.true_and]
    congr 1
    simp only [decide_eq_true_eq]
    rintro ⟨⟨m, r₀, r₁⟩, h₀, h₁⟩
    exact hbad.2 (by rw [h₀, h₁, hE k₀ hk₀ m r₀, hE k₁ hk₁ m r₁])

private theorem advantage_hybrid_switch [DecidableEq M]
    (hE : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m r,
      E.dec keys.2 (E.encDet keys.1 m r) = some m) (b₀ b₁ : Bool) :
    Experiment.advantage (hybrid valid E N A false b₀ b₁) (hybrid valid E N A true b₀ b₁) ≤
      N.crsAdvantage (crsDistinguisher E N A) +
        Experiment.succProbability
          (N.soundnessExperiment (EqualRel E) (soundnessAdversary E N A)) := by
  let μ : PMF ((PK × SK) × (PK × SK) × (CRS × Trap)) :=
    (ProbComp.eval E.keyGen).bind fun k₀ => (ProbComp.eval E.keyGen).bind fun k₁ =>
      (ProbComp.eval N.simSetup).bind fun ct => PMF.pure (k₀, k₁, ct)
  let oracle (u : Bool) (x : (PK × SK) × (PK × SK) × (CRS × Trap)) (c : C × C × Pi) : Option M :=
    decryptWith E N u (if u then x.2.1.2 else x.1.2, x.1.1, x.2.1.1, x.2.2.1) c
  let next (x : (PK × SK) × (PK × SK) × (CRS × Trap)) (choice : MessagePair M × σ) : Game :=
    ProbComp.eval (if validBoth valid (x.1.1, x.2.1.1, x.2.2.1) choice.1 then do
      let r₀ ← E.sampleCoins
      let r₁ ← E.sampleCoins
      let c₀ := E.encDet x.1.1 (choice.1.select b₀) r₀
      let c₁ := E.encDet x.2.1.1 (choice.1.select b₁) r₁
      let π ← N.simProve x.2.2.1 x.2.2.2 (x.1.1, x.2.1.1, c₀, c₁)
      A.guess choice.2 (c₀, c₁, π)
    else return false)
  have hG : ∀ u, ProbComp.eval (hybrid valid E N A u b₀ b₁) = μ.bind fun x =>
      (ProbComp.eval (ProbOracleComp.run (A.choose (x.1.1, x.2.1.1, x.2.2.1))
        fun c => pure (oracle u x c))).bind (next x) := fun u => by
    simp [hybrid, μ, oracle, next, ProbComp.eval_bind, PMF.bind_bind]
  let err (x : (PK × SK) × (PK × SK) × (CRS × Trap)) : Game :=
    (ProbOracleComp.runWith (recorder (oracle false x) (badQuery E N x.1 x.2.1 x.2.2.1))
      (A.choose (x.1.1, x.2.1.1, x.2.2.1)) none).map fun y => y.2.isSome
  have hbound := Game.advantage_bind_le_succProbability_bind μ _ _ err fun x =>
    eval_run_bind_le (oracle false x) (oracle true x) (badQuery E N x.1 x.2.1 x.2.2.1)
      (fun q hq => by
        simp only [badQuery, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hq
        simp only [oracle, decryptWith]
        rcases hq with h | h <;> simp [h])
      (A.choose (x.1.1, x.2.1.1, x.2.2.1)) (next x)
  rw [Experiment.advantage, hG false, hG true]
  refine hbound.trans ?_
  have hErr : μ.bind err =
      ProbComp.eval ((Prod.fst <$> N.simSetup) >>= crsDistinguisher E N A) := by
    simp only [μ, err, crsDistinguisher, soundnessAdversary, pmf_norm,
      ProbOracleComp.eval_run_interpret_eq_runWith]
    rw [pmf_bind_comm2]
    congr 1; funext ct; congr 1; funext k₀; congr 1; funext k₁
    have hh : (fun q state => ProbComp.eval (recordingOracle E N k₀ k₁ ct.1 q state)) =
        recorder (oracle false (k₀, k₁, ct)) (badQuery E N k₀ k₁ ct.1) := by
      funext q state
      simp [recordingOracle, recorder, oracle, ProbComp.eval_pure]
    simp only [hh, Option.isSome_map]
    rfl
  rw [hErr]
  have htri := Game.advantage_triangle
    (ProbComp.eval ((Prod.fst <$> N.simSetup) >>= crsDistinguisher E N A))
    (ProbComp.eval (N.setup >>= crsDistinguisher E N A)) (PMF.pure false)
  rw [Game.advantage_pure_false, Game.advantage_pure_false,
    Game.advantage_comm (ProbComp.eval ((Prod.fst <$> N.simSetup) >>= _))] at htri
  simpa only [CRSNIZK.crsAdvantage, distAdvantage, Experiment.advantage,
    Experiment.succProbability, eval_soundnessExperiment_eq E N A hE] using htri

/-- **Non-adaptive chosen-ciphertext security of the Naor–Yung scheme** [NaorYung1990]: for every
admissibility predicate `valid`, the advantage of `A` is at most two zero-knowledge advantages,
two chosen-plaintext advantages against `E`, and twice the sum of the reference-string
indistinguishability and adaptive soundness advantages. There is no factor in the number of
decryption queries. -/
theorem cca1On_advantage_le [DecidableEq M]
    (hE : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m r,
      E.dec keys.2 (E.encDet keys.1 m r) = some m) :
    cca1Advantage valid E N A ≤
      N.zkAdvantage (zkAdversary valid E N A false) +
      Experiment.advantage (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A false) false)
        (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A false) true) +
      2 * (N.crsAdvantage (crsDistinguisher E N A) +
        Experiment.succProbability
          (N.soundnessExperiment (EqualRel E) (soundnessAdversary E N A))) +
      Experiment.advantage (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A true) false)
        (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A true) true) +
      N.zkAdvantage (zkAdversary valid E N A true) := by
  have h23 := advantage_hybrid_switch valid E N A hE false true
  have h45 := (Game.advantage_comm _ _).trans_le (advantage_hybrid_switch valid E N A hE true true)
  have h01 : Game.advantage (ProbComp.eval (cca1Experiment valid E N A false))
      (ProbComp.eval (hybrid valid E N A false false false)) =
        N.zkAdvantage (zkAdversary valid E N A false) := by
    rw [eval_cca1Experiment_eq_zkReal, eval_hybrid_eq_zkSim]; rfl
  have h12 : Game.advantage (ProbComp.eval (hybrid valid E N A false false false))
      (ProbComp.eval (hybrid valid E N A false false true)) =
        Experiment.advantage (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A false) false)
          (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A false) true) := by
    rw [eval_hybrid_eq_cpa_second, eval_hybrid_eq_cpa_second]
  have h34 : Game.advantage (ProbComp.eval (hybrid valid E N A true false true))
      (ProbComp.eval (hybrid valid E N A true true true)) =
        Experiment.advantage (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A true) false)
          (E.toPKE.cpaExperiment valid (cpaAdversary valid E N A true) true) := by
    rw [eval_hybrid_eq_cpa_first, eval_hybrid_eq_cpa_first]
  have h56 : Game.advantage (ProbComp.eval (hybrid valid E N A false true true))
      (ProbComp.eval (cca1Experiment valid E N A true)) =
        N.zkAdvantage (zkAdversary valid E N A true) := by
    rw [Game.advantage_comm, eval_cca1Experiment_eq_zkReal, eval_hybrid_eq_zkSim]; rfl
  change Game.advantage (ProbComp.eval (cca1Experiment valid E N A false))
    (ProbComp.eval (cca1Experiment valid E N A true)) ≤ _
  game_trans [ProbComp.eval (hybrid valid E N A false false false),
    ProbComp.eval (hybrid valid E N A false false true),
    ProbComp.eval (hybrid valid E N A true false true),
    ProbComp.eval (hybrid valid E N A true true true),
    ProbComp.eval (hybrid valid E N A false true true)]
    using [h01.le, h12.le, h23, h34.le, h45, h56.le]

/-- **Non-adaptive chosen-ciphertext security of the Naor–Yung scheme**, with every message pair
admissible: the bound of `cca1On_advantage_le` with chosen-plaintext advantages
`ExplicitCoinPKE.cpaAdvantage`. -/
theorem cca1_advantage_le [DecidableEq M]
    (hE : ∀ keys ∈ (ProbComp.eval E.keyGen).support, ∀ m r,
      E.dec keys.2 (E.encDet keys.1 m r) = some m) :
    cca1Advantage (fun _ _ _ => true) E N A ≤
      N.zkAdvantage (zkAdversary (fun _ _ _ => true) E N A false) +
      E.cpaAdvantage (cpaAdversary (fun _ _ _ => true) E N A false) +
      2 * (N.crsAdvantage (crsDistinguisher E N A) +
        Experiment.succProbability
          (N.soundnessExperiment (EqualRel E) (soundnessAdversary E N A))) +
      E.cpaAdvantage (cpaAdversary (fun _ _ _ => true) E N A true) +
      N.zkAdvantage (zkAdversary (fun _ _ _ => true) E N A true) :=
  cca1On_advantage_le (fun _ _ _ => true) E N A hE

end Security

end Cslib.Crypto.Protocols.NaorYung
