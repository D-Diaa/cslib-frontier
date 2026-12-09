/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
public import CslibFrontier.Crypto.Computational.Encryption.CCA.NonAdaptive
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Word
public import CslibFrontier.Crypto.Protocols.PKE.NaorYung
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# The word-level Naor–Yung transform

This module instantiates the Naor–Yung transform `Cslib.Crypto.Protocols.NaorYung.scheme` over a
word-level explicit-coin public-key encryption family
`Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE`
and a word-level NIZK family `Cslib.Crypto.Protocols.WordCRSNIZK`, and lifts the six-hop bound to
asymptotic non-adaptive chosen-ciphertext security `Cslib.Crypto.Encryption.INDCCA1On`.

Keys, ciphertexts, statements and witnesses are tuples of words packed by `pack3` and `pack4`,
which frame all but the last component with `Cslib.Encoding.delimit`.

The NIZK must only be zero knowledge and sound, not simulation sound. `malleable_not_indcca2On`
shows that this is the boundary of the transform: prepending a dummy bit to every proof, which the
verifier ignores, preserves zero knowledge and soundness, so the transformed scheme is still
`INDCCA1On`, but flipping that bit in the challenge gives a different valid ciphertext of the same
message, which breaks `INDCCA2On` with one decryption query after the challenge.

## Main definitions

* `Cslib.Crypto.Protocols.NaorYung.wordKeyGen`, `Cslib.Crypto.Protocols.NaorYung.wordEncrypt`,
  `Cslib.Crypto.Protocols.NaorYung.wordDecrypt`: the word-level Naor–Yung scheme.
* `Cslib.Crypto.Protocols.NaorYung.padBitNIZK`: a NIZK family with a dummy leading proof bit.

## Main results

* `Cslib.Crypto.Protocols.NaorYung.word_correct`: correctness at every parameter.
* `Cslib.Crypto.Protocols.NaorYung.word_indcca1On`: IND-CPA security of the word family, and zero
  knowledge and adaptive soundness of the NIZK family, imply `INDCCA1On`.
* `Cslib.Crypto.Protocols.NaorYung.malleable_not_indcca2On`: with `padBitNIZK`, the scheme is
  `INDCCA1On` but not `INDCCA2On`.

## References

* [M. Naor and M. Yung, *Public-key cryptosystems provably secure against chosen ciphertext
  attacks*][NaorYung1990].
* [A. Sahai, *Non-malleable non-interactive zero knowledge and adaptive chosen-ciphertext
  security*][Sahai1999].
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.NaorYung

open Probability Turing.MultiTapeTM FujisakiOkamoto
open Cslib.Encoding (delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)

/-! ### Packing tuples of words -/

/-- The word of a triple of words: the first two are framed. -/
def pack3 (a b c : List Bool) : List Bool := delimit a ++ delimit b ++ c

/-- The triple of words read from a word; `unpack3 (pack3 a b c) = (a, b, c)`. -/
def unpack3 (w : List Bool) : List Bool × List Bool × List Bool :=
  (undelimit w, undelimit (dropDelimited w), dropDelimited (dropDelimited w))

@[simp] theorem unpack3_pack3 (a b c : List Bool) : unpack3 (pack3 a b c) = (a, b, c) := by
  simp [pack3, unpack3, List.append_assoc, undelimit_delimit_append, dropDelimited_delimit_append]

/-- The word of a quadruple of words: the first three are framed. -/
def pack4 (a b c d : List Bool) : List Bool := delimit a ++ pack3 b c d

/-- The quadruple of words read from a word; `unpack4 (pack4 a b c d) = (a, b, c, d)`. -/
def unpack4 (w : List Bool) : List Bool × List Bool × List Bool × List Bool :=
  (undelimit w, unpack3 (dropDelimited w))

@[simp] theorem unpack4_pack4 (a b c d : List Bool) :
    unpack4 (pack4 a b c d) = (a, b, c, d) := by
  simp [pack4, unpack4, undelimit_delimit_append, dropDelimited_delimit_append]

/-! ### The word-level scheme -/

variable (P : WordPKE) (N : WordCRSNIZK)

/-- The word-level equal-plaintext relation at parameter `n`: the witness `pack3 m r₀ r₁` shows
that the statement `pack4 pk₀ pk₁ c₀ c₁` has `c₀ = encDet n pk₀ m r₀` and
`c₁ = encDet n pk₁ m r₁`. -/
def wordRel (n : ℕ) (w x : List Bool) : Prop :=
  let (pk₀, pk₁, c₀, c₁) := unpack4 x
  let (m, r₀, r₁) := unpack3 w
  c₀ = P.encDet n pk₀ m r₀ ∧ c₁ = P.encDet n pk₁ m r₁

/-- Word-level key generation: two key pairs of `P` and an honest reference string; the public key
is `pack3 pk₀ pk₁ crs` and the secret key is `pack4 sk₀ pk₀ pk₁ crs`. -/
def wordKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let k₀ ← P.keyGen n
  let k₁ ← P.keyGen n
  let crs ← (N n).setup
  return (pack3 k₀.1 k₁.1 crs, pack4 k₀.2 k₀.1 k₁.1 crs)

/-- Word-level encryption: encrypt under both public keys with uniform coins and prove plaintext
equality; the ciphertext is `pack3 c₀ c₁ π`. -/
noncomputable def wordEncrypt (n : ℕ) (pk m : List Bool) : ProbComp (List Bool) := do
  let (pk₀, pk₁, crs) := unpack3 pk
  let r₀ ← BitString.sampleList (P.coinLen n)
  let r₁ ← BitString.sampleList (P.coinLen n)
  let c₀ := P.encDet n pk₀ m r₀
  let c₁ := P.encDet n pk₁ m r₁
  let π ← (N n).prove crs (pack4 pk₀ pk₁ c₀ c₁) (pack3 m r₀ r₁)
  return pack3 c₀ c₁ π

/-- Word-level decryption with the key stored in `sk`: check the proof, then decrypt the first
ciphertext (or the second if `useSecond`). -/
def wordDecryptWith (useSecond : Bool) (n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  let (sk', pk₀, pk₁, crs) := unpack4 sk
  let (c₀, c₁, π) := unpack3 ct
  if (N n).verify crs (pack4 pk₀ pk₁ c₀ c₁) π then P.dec n sk' (if useSecond then c₁ else c₀)
  else none

/-- Word-level decryption with `sk₀`. -/
abbrev wordDecrypt : ℕ → List Bool → List Bool → Option (List Bool) := wordDecryptWith P N false

/-- A challenge pair is admissible for the word-level public key when it is admissible for both
component public keys. -/
def wordValid (valid : ℕ → List Bool → List Bool → List Bool → Bool) (n : ℕ)
    (pk m₀ m₁ : List Bool) : Bool :=
  let (pk₀, pk₁, _) := unpack3 pk
  valid n pk₀ m₀ m₁ && valid n pk₁ m₀ m₁

/-- **Correctness of the word-level Naor–Yung scheme** at every parameter, from perfect
correctness of `P` on generated keys and perfect completeness of `N` for `wordRel P`. -/
theorem word_correct
    (hP : ∀ n, ∀ keys ∈ (ProbComp.eval (P.keyGen n)).support, ∀ m r,
      P.dec n keys.2 (P.encDet n keys.1 m r) = some m)
    (hN : N.Complete (wordRel P)) (n : ℕ) :
    (PKE.mk (wordKeyGen P N n) (wordEncrypt P N n) (wordDecrypt P N n)).Correct := by
  intro keys hkeys m ct hct
  simp only [wordKeyGen, wordEncrypt] at hkeys hct
  supp_cases hkeys with ⟨k₀, hk₀, k₁, -, crs, hcrs, rfl⟩
  supp_cases hct with ⟨r₀, -, r₁, -, π, hπ, rfl⟩
  simp only [unpack3_pack3] at hπ
  simp only [wordDecrypt, wordDecryptWith, unpack4_pack4, unpack3_pack3,
    hN n crs hcrs _ _ (by simp [wordRel]) π hπ, ↓reduceIte, Bool.false_eq_true]
  exact hP n k₀ hk₀ m r₀

/-! ### Efficiency of the word-level algorithms -/

variable {P N}

@[local fun_prop] private theorem computableInPolyTime_unpack3 :
    ComputableInPolyTime unpack3 encBits (encProd encBits (encProd encBits encBits)) := by
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [unpack3]

@[local fun_prop] private theorem computableInPolyTime_unpack4 :
    ComputableInPolyTime unpack4 encBits
      (encProd encBits (encProd encBits (encProd encBits encBits))) := by
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [unpack4]

@[local fun_prop] private theorem computableInPolyTime_pack3 {α : Type} {enc : α ↪ List Bool}
    {a b c : α → List Bool} (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits) (hc : ComputableInPolyTime c enc encBits) :
    ComputableInPolyTime (fun x => pack3 (a x) (b x) (c x)) enc encBits := by
  have := ComputableInPolyTime.delimit
  realize_ppt [pack3]

@[local fun_prop] private theorem computableInPolyTime_pack4 {α : Type} {enc : α ↪ List Bool}
    {a b c d : α → List Bool} (ha : ComputableInPolyTime a enc encBits)
    (hb : ComputableInPolyTime b enc encBits) (hc : ComputableInPolyTime c enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun x => pack4 (a x) (b x) (c x) (d x)) enc encBits := by
  have := ComputableInPolyTime.delimit
  realize_ppt [pack4]

private theorem computableInPolyTime_wordDecryptWith (hP : P.IsEfficient) (hN : N.IsPPT)
    (useSecond : Bool) :
    ComputableInPolyTime (fun (n, sk, ct) => wordDecryptWith P N useSecond n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have := hP.dec
  have := hN.verify
  realize_ppt [wordDecryptWith]

/-! ### The concrete scheme and adversary at one parameter -/

variable (P N)

/-- The explicit-coin scheme of `P` at parameter `n`, with uniform coins and raw decryption. -/
private noncomputable def pkeAt (n : ℕ) :
    ExplicitCoinPKE (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := P.keyGen n
  sampleCoins := BitString.sampleList (P.coinLen n)
  encDet := P.encDet n
  dec := P.dec n

/-- The NIZK of `N` at parameter `n` on tuple statements and witnesses, packed into words. -/
private def nizkAt (n : ℕ) :
    CRSNIZK (List Bool) (List Bool) (List Bool × List Bool × List Bool × List Bool)
      (List Bool × List Bool × List Bool) (List Bool) where
  setup := (N n).setup
  prove crs x w := (N n).prove crs (pack4 x.1 x.2.1 x.2.2.1 x.2.2.2) (pack3 w.1 w.2.1 w.2.2)
  verify crs x π := (N n).verify crs (pack4 x.1 x.2.1 x.2.2.1 x.2.2.2) π
  simSetup := (N n).simSetup
  simProve crs trap x := (N n).simProve crs trap (pack4 x.1 x.2.1 x.2.2.1 x.2.2.2)

/-- The guessing stage of a word adversary, run with an oracle that answers every query with the
empty word. For an adversary whose guessing stage makes no query, this is its guessing stage. -/
private def wordGuess (A : Encryption.WordCCA2Adversary) (n : ℕ) (st ct : List Bool) :
    ProbComp Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (Encryption.cca2Phase2Oracle encBits (fun _ _ _ => none) n [] ct))
    (A.guess n st ct)).run ()

/-- A word adversary as a concrete adversary at parameter `n`: decryption queries are unpacked and
replies encoded with `encSilentOption`. -/
private def concreteAdversary (A : Encryption.WordCCA2Adversary) (n : ℕ) :
    Adversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  choose pk := (fun c : Encryption.ChoiceOut (List Bool) => (⟨c.1.1, c.1.2⟩, c.2)) <$>
    ProbOracleComp.simulate
      (fun q => encSilentOption encBits <$>
        ProbOracleComp.query
          (spec := fun _ : List Bool × List Bool × List Bool => Option (List Bool))
          (unpack3 q.2))
      (A.choose n (pack3 pk.1 pk.2.1 pk.2.2))
  guess st ct := wordGuess A n st (pack3 ct.1 ct.2.1 ct.2.2)

/-- Phase 1 of `A` with the decryption oracle `wordDecryptWith P N useSecond n sk`. -/
private def wordRun (useSecond : Bool) (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (pk sk : List Bool) : ProbComp (Encryption.ChoiceOut (List Bool)) :=
  ProbOracleComp.run (A.choose n pk) fun q =>
    pure (encSilentOption encBits (wordDecryptWith P N useSecond n sk q.2))

private theorem run_concreteAdversary_choose (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (useSecond : Bool) (sk' pk₀ pk₁ crs : List Bool) :
    ProbOracleComp.run ((concreteAdversary A n).choose (pk₀, pk₁, crs)) (fun c =>
        pure (decryptWith (pkeAt P n) (nizkAt N n) useSecond (sk', pk₀, pk₁, crs) c)) =
      (fun c : Encryption.ChoiceOut (List Bool) => (⟨c.1.1, c.1.2⟩, c.2)) <$>
        wordRun P N useSecond A n (pack3 pk₀ pk₁ crs) (pack4 sk' pk₀ pk₁ crs) := by
  simp only [concreteAdversary, wordRun, ProbOracleComp.run_map, ProbOracleComp.run_simulate,
    ProbOracleComp.run_query, map_pure]
  congr 2
  funext q
  simp only [decryptWith, wordDecryptWith, pkeAt, nizkAt, unpack4_pack4]
  rfl

private theorem wordRun_eq_phase1 (useSecond : Bool) (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (pk sk : List Bool) :
    (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.cca2Phase1Oracle encBits (wordDecryptWith P N useSecond) n sk))
        (A.choose n pk)).run () =
      (·, ()) <$> wordRun P N useSecond A n pk sk :=
  ProbOracleComp.runState_lift (A.choose n pk)
    (fun q => pure (encSilentOption encBits (wordDecryptWith P N useSecond n sk q.2))) ()

private theorem phase2_eq_wordGuess (A : Encryption.WordCCA2Adversary)
    (hA0 : ∀ n st ct, (A.guess n st ct).IsQueryBounded 0) (n : ℕ) (sk st ct : List Bool) :
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.cca2Phase2Oracle encBits (wordDecrypt P N) n sk ct)) (A.guess n st ct)).run () =
      wordGuess A n st ct := by
  unfold wordGuess
  rw [OracleComp.QueriesSatisfy.interpret_congr (hA0 n st ct).queriesSatisfy_false
    (handler' := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (Encryption.cca2Phase2Oracle encBits (fun _ _ _ => none) n [] ct))
    (fun q hq => by cases q <;> simp_all)]

private theorem eval_cca2GameOn_eq (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (hA0 : ∀ n st ct, (A.guess n st ct).IsQueryBounded 0)
    (b : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.cca2GameOn (wordValid valid) encBits (wordKeyGen P N)
        (wordEncrypt P N) (wordDecrypt P N) A b n) =
      ProbComp.eval
        (cca1Experiment (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n) b) := by
  simp only [Encryption.cca2GameOn, cca1Experiment, wordKeyGen, scheme, wordEncrypt,
    wordRun_eq_phase1, unpack3_pack3, run_concreteAdversary_choose, pmf_norm]
  simp only [pkeAt, nizkAt]
  congr 1; funext k₀; congr 1; funext k₁; congr 1; funext crs; congr 1; funext out
  simp only [wordValid, validBoth, unpack3_pack3, Encryption.ChoiceOut.msg₀,
    Encryption.ChoiceOut.msg₁, Encryption.ChoiceOut.state, concreteAdversary, bind_pure_comp,
    phase2_eq_wordGuess P N A hA0, Encryption.ChoiceOut.msgs]
  cases b <;> split <;> simp [ProbComp.eval_bind, MessagePair.select]

/-! ### Word-level reductions -/

/-- The word-level zero-knowledge distinguisher: `zkAdversary` at parameter `n`, with its state
packed into a word. -/
private noncomputable def wordZKAdversary (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (b : Bool) (n : ℕ) :
    TwoStage (List Bool) (List Bool × List Bool) (List Bool) Bool (List Bool) where
  choose crs := do
    let k₀ ← P.keyGen n
    let k₁ ← P.keyGen n
    let out ← wordRun P N false A n (pack3 k₀.1 k₁.1 crs) (pack4 k₀.2 k₀.1 k₁.1 crs)
    let r₀ ← BitString.sampleList (P.coinLen n)
    let r₁ ← BitString.sampleList (P.coinLen n)
    let m := if b then out.1.2 else out.1.1
    return ((pack4 k₀.1 k₁.1 (P.encDet n k₀.1 m r₀) (P.encDet n k₁.1 m r₁), pack3 m r₀ r₁),
      pack4 (if valid n k₀.1 out.1.1 out.1.2 && valid n k₁.1 out.1.1 out.1.2 then [true] else [])
        out.2 (P.encDet n k₀.1 m r₀) (P.encDet n k₁.1 m r₁))
  guess st π :=
    if (unpack4 st).1 = [true] then
      wordGuess A n (unpack4 st).2.1 (pack3 (unpack4 st).2.2.1 (unpack4 st).2.2.2 π)
    else return false

private theorem eval_wordZK_eq (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (b : Bool) (n : ℕ) :
    ProbComp.eval ((N n).zkRealExperiment (wordZKAdversary P N valid A b n)) =
        ProbComp.eval ((nizkAt N n).zkRealExperiment
          (zkAdversary (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n) b)) ∧
      ProbComp.eval ((N n).zkSimExperiment (wordZKAdversary P N valid A b n)) =
        ProbComp.eval ((nizkAt N n).zkSimExperiment
          (zkAdversary (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n) b)) := by
  constructor <;>
  · simp only [CRSNIZK.zkRealExperiment, CRSNIZK.zkSimExperiment, wordZKAdversary, zkAdversary,
      run_concreteAdversary_choose, pmf_norm]
    simp only [pkeAt, nizkAt, unpack4_pack4]
    congr 1; funext crs; congr 1; funext k₀; congr 1; funext k₁; congr 1; funext out
    cases b <;>
      by_cases hv : (valid n k₀.1 out.1.1 out.1.2 && valid n k₁.1 out.1.1 out.1.2) = true <;>
      simp [hv, MessagePair.select, concreteAdversary, validBoth]

private theorem wordZKAdversary_valid (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (b : Bool) (n : ℕ) :
    CRSNIZK.ValidZKAdversary (wordRel P n) (wordZKAdversary P N valid A b n) := by
  intro crs x w st hp
  simp only [wordZKAdversary] at hp
  supp_cases hp with ⟨k₀, -, k₁, -, out, -, r₀, -, r₁, -, ⟨rfl, rfl⟩, -⟩
  simp [wordRel]

/-- The word-level chosen-plaintext adversary: `cpaAdversary` at parameter `n`, with its state
packed into a word. -/
private noncomputable def wordCPAAdversary (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (useFirst : Bool) : Encryption.WordAdversary where
  choose n pkc := do
    let ko ← P.keyGen n
    let ct ← (N n).simSetup
    let pk₀ := if useFirst then pkc else ko.1
    let pk₁ := if useFirst then ko.1 else pkc
    let out ← wordRun P N useFirst A n (pack3 pk₀ pk₁ ct.1) (pack4 ko.2 pk₀ pk₁ ct.1)
    let ro ← BitString.sampleList (P.coinLen n)
    return (out.1, pack3 (pack3 (if valid n ko.1 out.1.1 out.1.2 then [true] else []) out.2
      (P.encDet n ko.1 (if useFirst then out.1.2 else out.1.1) ro)) (pack3 pk₀ pk₁ ct.1) ct.2)
  guess n st cc := do
    let c₀ := if useFirst then cc else (unpack3 (unpack3 st).1).2.2
    let c₁ := if useFirst then (unpack3 (unpack3 st).1).2.2 else cc
    if (unpack3 (unpack3 st).1).1 = [true] then
      let π ← (N n).simProve (unpack3 (unpack3 st).2.1).2.2 (unpack3 st).2.2
        (pack4 (unpack3 (unpack3 st).2.1).1 (unpack3 (unpack3 st).2.1).2.1 c₀ c₁)
      wordGuess A n (unpack3 (unpack3 st).1).2.1 (pack3 c₀ c₁ π)
    else
      return false

private theorem eval_wordCPA_eq (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (useFirst b : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.gameOn valid P.keyGen P.encrypt
        (wordCPAAdversary P N valid A useFirst) b n) =
      ProbComp.eval ((pkeAt P n).toPKE.cpaExperiment (valid n)
        (cpaAdversary (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n) useFirst) b) := by
  cases useFirst <;>
  · simp only [Encryption.gameOn, PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE,
      ExplicitCoinPKE.encrypt, WordPKE.encrypt, wordCPAAdversary, cpaAdversary, ↓reduceIte,
      Bool.false_eq_true, run_concreteAdversary_choose, pmf_norm]
    simp only [pkeAt, nizkAt, unpack3_pack3, Encryption.ChoiceOut.msg₀,
      Encryption.ChoiceOut.msg₁, Encryption.ChoiceOut.msgs]
    congr 1; funext kc; congr 1; funext ko; congr 1; funext ct; congr 1; funext out
    cases b <;> by_cases hc : valid n kc.1 out.1.1 out.1.2 = true <;>
      by_cases ho : valid n ko.1 out.1.1 out.1.2 = true <;>
      simp [hc, ho, MessagePair.select, concreteAdversary]

/-- An unpacked decryption query is bad when its proof verifies but the two ciphertexts decrypt
differently under `sk₀` and `sk₁`. -/
private def wordBad (n : ℕ) (k₀ k₁ : List Bool × List Bool) (crs : List Bool)
    (c : List Bool × List Bool × List Bool) : Bool :=
  (N n).verify crs (pack4 k₀.1 k₁.1 c.1 c.2.1) c.2.2 &&
    decide (P.dec n k₀.2 c.1 ≠ P.dec n k₁.2 c.2.1)

/-- The decryption oracle with `sk₀` that records the first bad query, unpacked. -/
private def wordRecordingOracle (n : ℕ) (k₀ k₁ : List Bool × List Bool) (crs : List Bool)
    (q : Unit × List Bool) :
    StateT (Option (List Bool × List Bool × List Bool)) ProbComp (List Bool) := fun s =>
  pure (encSilentOption encBits (wordDecryptWith P N false n (pack4 k₀.2 k₀.1 k₁.1 crs) q.2),
    match s with
    | some c => some c
    | none => if wordBad P N n k₀ k₁ crs (unpack3 q.2) then some (unpack3 q.2) else none)

/-- Phase 1 of `A` with `wordRecordingOracle`, from the empty record. -/
private def wordRecordingRun (A : Encryption.WordCCA2Adversary) (n : ℕ) (crs : List Bool)
    (k₀ k₁ : List Bool × List Bool) :
    ProbComp (Encryption.ChoiceOut (List Bool) × Option (List Bool × List Bool × List Bool)) :=
  (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
    (wordRecordingOracle P N n k₀ k₁ crs)) (A.choose n (pack3 k₀.1 k₁.1 crs))).run none

/-- The word-level soundness prover: `soundnessAdversary` at parameter `n`. -/
private def wordSoundness (A : Encryption.WordCCA2Adversary) (n : ℕ) (crs : List Bool) :
    ProbComp (Option (List Bool × List Bool)) := do
  let k₀ ← P.keyGen n
  let k₁ ← P.keyGen n
  let out ← wordRecordingRun P N A n crs k₀ k₁
  return out.2.map fun c => (pack4 k₀.1 k₁.1 c.1 c.2.1, c.2.2)

/-- The word-level reference-string distinguisher: whether `wordSoundness` finds a bad query. -/
private def wordCRS (A : Encryption.WordCCA2Adversary) (n : ℕ) (crs : List Bool) : Experiment :=
  Option.isSome <$> wordSoundness P N A n crs

private theorem run_recordingOracle_concreteAdversary (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (k₀ k₁ : List Bool × List Bool) (crs : List Bool) :
    (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (recordingOracle (pkeAt P n) (nizkAt N n) k₀ k₁ crs))
        ((concreteAdversary A n).choose (k₀.1, k₁.1, crs))).run none =
      (fun p : Encryption.ChoiceOut (List Bool) × _ => ((⟨p.1.1.1, p.1.1.2⟩, p.1.2), p.2)) <$>
        (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (wordRecordingOracle P N n k₀ k₁ crs)) (A.choose n (pack3 k₀.1 k₁.1 crs))).run none := by
  simp only [concreteAdversary, OracleComp.interpret_map, ProbOracleComp.interpret_simulate,
    StateT.run_map]
  congr 3
  funext q
  rcases q with m | q
  · rfl
  · funext s
    change (encSilentOption encBits <$> recordingOracle (pkeAt P n) (nizkAt N n) k₀ k₁ crs
      (unpack3 q.2)) s = wordRecordingOracle P N n k₀ k₁ crs q s
    simp only [wordRecordingOracle, wordDecryptWith, wordBad, pkeAt, nizkAt, unpack4_pack4]
    cases s <;> rfl

private theorem eval_wordSoundness_eq (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (crs : List Bool) :
    ProbComp.eval (wordSoundness P N A n crs) =
      (ProbComp.eval (soundnessAdversary (pkeAt P n) (nizkAt N n) (concreteAdversary A n) crs)).map
        (Option.map fun p => (pack4 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2, p.2)) := by
  simp only [wordSoundness, wordRecordingRun, soundnessAdversary,
    run_recordingOracle_concreteAdversary,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.map_bind, PMF.bind_map]
  simp only [pkeAt]
  congr 1; funext k₀; congr 1; funext k₁; congr 1; funext out
  rcases out with ⟨_, _ | c⟩ <;> simp

private theorem exists_wordRel_pack4_iff (n : ℕ) (a b c d : List Bool) :
    (∃ w, wordRel P n w (pack4 a b c d)) ↔ ∃ w, EqualRel (pkeAt P n) w (a, b, c, d) := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨unpack3 w, by simpa [wordRel, EqualRel, pkeAt] using hw⟩
  · rintro ⟨⟨m, r₀, r₁⟩, h⟩
    exact ⟨pack3 m r₀ r₁, by simpa [wordRel, EqualRel, pkeAt] using h⟩

private theorem eval_wordSoundnessExperiment_eq (A : Encryption.WordCCA2Adversary) (n : ℕ) :
    ProbComp.eval ((N n).soundnessExperiment (wordRel P n) (wordSoundness P N A n)) =
      ProbComp.eval ((nizkAt N n).soundnessExperiment (EqualRel (pkeAt P n))
        (soundnessAdversary (pkeAt P n) (nizkAt N n) (concreteAdversary A n))) := by
  classical
  simp only [CRSNIZK.soundnessExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
    eval_wordSoundness_eq, PMF.bind_map]
  congr 1; funext crs; congr 1; funext out
  rcases out with _ | ⟨⟨a, b, c, d⟩, π⟩
  · rfl
  · simp only [Function.comp_apply, Option.map_some]
    congr 2
    exact decide_eq_decide.mpr (not_congr (exists_wordRel_pack4_iff P n a b c d))

private theorem crsAdvantage_wordCRS_eq (A : Encryption.WordCCA2Adversary) (n : ℕ) :
    (N n).crsAdvantage (wordCRS P N A n) =
      (nizkAt N n).crsAdvantage
        (crsDistinguisher (pkeAt P n) (nizkAt N n) (concreteAdversary A n)) := by
  have h : ∀ crs, ProbComp.eval (wordCRS P N A n crs) =
      ProbComp.eval (crsDistinguisher (pkeAt P n) (nizkAt N n) (concreteAdversary A n) crs) :=
    fun crs => by
      simp only [wordCRS, crsDistinguisher, ProbComp.eval_map, eval_wordSoundness_eq, PMF.map_comp]
      congr 1; funext x; cases x <;> rfl
  simp only [CRSNIZK.crsAdvantage, distAdvantage, Experiment.advantage, ProbComp.eval_bind, h]
  rfl

/-! ### Efficiency of the word-level reductions -/

variable {P N}

private theorem isPPTOn_wordRun (hP : P.IsEfficient) (hN : N.IsPPT)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) (useSecond : Bool) :
    IsPPTOn encKeyPairInput (Encryption.encChoiceOut encBits)
      (fun (n, pk, sk) => wordRun P N useSecond A n pk sk) := by
  have h := (Encryption.isPPTOn_run_cca2Phase1Oracle
    (computableInPolyTime_wordDecryptWith hP hN useSecond) hA).map
      (ComputableInPolyTime.fst (Encryption.encChoiceOut encBits) (encFinEnum Unit))
  refine h.congr fun ⟨n, pk, sk⟩ => ?_
  simp [wordRun_eq_phase1]

private theorem isPPTOn_wordGuess {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn Encryption.encGuessInput encBool (fun (n, st, ct) => wordGuess A n st ct) :=
  ((Encryption.isPPTOn_run_cca2Phase2Oracle (encOut := encBits)
    (decrypt := fun _ _ _ => (none : Option (List Bool))) (.const none) hA).preprocess
      (prepare := fun p : ℕ × List Bool × List Bool => (p.1, ([] : List Bool), p.2.1, p.2.2))
      (by fun_prop)).map (ComputableInPolyTime.fst encBool (encFinEnum Unit))

private theorem isPPT_wordZKAdversary (hP : P.IsEfficient) (hN : N.IsPPT)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encBits) encBool)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) (b : Bool) :
    TwoStage.IsPPT encBits (encProd encBits encBits) encBits encBool encBits
      (wordZKAdversary P N valid A b) := by
  have := isPPTOn_wordRun hP hN hA false
  have := isPPTOn_wordGuess hA
  have := hP.keyGen
  have := hP.encDet
  have := hP.coinLen
  constructor
  · realize_ppt [wordZKAdversary]
  · realize_ppt [wordZKAdversary]

private theorem isPPT_wordCPAAdversary (hP : P.IsEfficient) (hN : N.IsPPT)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encBits) encBool)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) (useFirst : Bool) :
    (wordCPAAdversary P N valid A useFirst).IsPPT := by
  have := isPPTOn_wordRun hP hN hA useFirst
  have := isPPTOn_wordGuess hA
  have := hP.keyGen
  have := hP.encDet
  have := hP.coinLen
  have := hN.simSetup
  have := hN.simProve
  constructor
  · realize_ppt [wordCPAAdversary]
  · realize_ppt [wordCPAAdversary]

private theorem isPPTOn_wordSoundness (hP : P.IsEfficient) (hN : N.IsPPT)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary encBits) (encSilentOption (encProd encBits encBits))
      (fun (n, crs) => wordSoundness P N A n crs) := by
  have hRun : IsPPTOn (encProd encUnary (encProd encBits (encProd (encProd encBits encBits)
      (encProd encBits encBits)))) (encProd (Encryption.encChoiceOut encBits)
        (encSilentOption (encProd encBits (encProd encBits encBits))))
      (fun p : ℕ × List Bool × (List Bool × List Bool) × (List Bool × List Bool) =>
        wordRecordingRun P N A p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    have := hP.dec
    have := hN.verify
    have := computableInPolyTime_wordDecryptWith hP hN false
    have h := hA.choose.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
      (input := encProd encUnary (encProd encBits (encProd (encProd encBits encBits)
        (encProd encBits encBits))))
      (stateEncoding := encSilentOption (encProd encBits (encProd encBits encBits)))
      (handler := fun p => wordRecordingOracle P N p.1 p.2.2.1 p.2.2.2 p.2.1)
      (prepare := fun p => (p.1, pack3 p.2.2.1.1 p.2.2.2.1 p.2.1)) (initial := fun _ => none)
      (resources := fun p w =>
        (encSilentOption encBits (wordDecryptWith P N false p.1
          (pack4 p.2.2.1.2 p.2.2.1.1 p.2.2.2.1 p.2.1) w)).length +
          (encSilentOption (encProd encBits (encProd encBits encBits)) (some (unpack3 w))).length)
      (by realize_ppt) (by realize_ppt [wordRecordingOracle, wordBad]) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt) (fun a req state _ result hresult => by
        simp only [wordRecordingOracle, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hresult
        subst hresult
        refine ⟨trivial, Nat.le_add_right _ _, ?_⟩
        cases state <;> dsimp only [Option.none_or, Option.some_or] <;>
          first | (split_ifs <;> simp) | simp)
    exact h.congr fun _ => rfl
  have := hP.keyGen
  realize_ppt [wordSoundness]

private theorem isPPTOn_wordCRS (hP : P.IsEfficient) (hN : N.IsPPT)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary encBits) encBool (fun (n, crs) => wordCRS P N A n crs) := by
  have := isPPTOn_wordSoundness hP hN hA
  realize_ppt [wordCRS]

/-! ### Asymptotic security -/

/-- **Non-adaptive chosen-ciphertext security of the word-level Naor–Yung scheme**
[NaorYung1990]: if the word family `P` is efficient, perfectly correct and IND-CPA secure, and the
NIZK family `N` is efficient, zero knowledge and adaptively sound for `wordRel P`, the scheme is
`INDCCA1On` for challenge pairs in the message space of `P`. Reference-string indistinguishability,
which the proof also uses, follows from zero knowledge (`WordCRSNIZK.IsZK.isCRSIndist`) by
submitting an encryption of the empty message under a generated key. -/
theorem word_indcca1On (hP : P.IsEfficient)
    (hcorr : ∀ n, ∀ keys ∈ (ProbComp.eval (P.keyGen n)).support, ∀ m r,
      P.dec n keys.2 (P.encDet n keys.1 m r) = some m)
    (hN : N.IsPPT) (hCPA : P.INDCPA) (hZK : N.IsZK (wordRel P)) (hSnd : N.IsSound (wordRel P)) :
    Encryption.INDCCA1On (wordValid P.IsMessagePair) encBits encBits (wordKeyGen P N)
      (wordEncrypt P N) (wordDecrypt P N) := by
  have := hP.keyGen
  have := hP.encDet
  have := hP.coinLen
  have hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => P.IsMessagePair n pk m₀ m₁)
      (Encryption.encChallengePairInput encBits) encBool := by
    have := hP.msgLen
    realize_ppt [WordPKE.IsMessagePair]
  have hCRS : N.IsCRSIndist := hZK.isCRSIndist
    (fun n => do
      let k ← P.keyGen n
      let r ← BitString.sampleList (P.coinLen n)
      return (pack4 k.1 k.1 (P.encDet n k.1 [] r) (P.encDet n k.1 [] r), pack3 [] r r))
    (by realize_ppt) (fun n p hp => by supp_cases hp; simp [wordRel])
  set valid := P.IsMessagePair
  rintro A ⟨hA, hA0⟩
  have hzk := fun b => hZK (wordZKAdversary P N valid A b)
    (isPPT_wordZKAdversary hP hN hvalid hA b) (wordZKAdversary_valid P N valid A b)
  have hcpa := fun u => hCPA (wordCPAAdversary P N valid A u)
    (isPPT_wordCPAAdversary hP hN hvalid hA u)
  have hcrs := hCRS (wordCRS P N A) (isPPTOn_wordCRS hP hN hA)
  have hsnd := hSnd (wordSoundness P N A) (isPPTOn_wordSoundness hP hN hA)
  refine negligible_of_le (((((hzk false).add (hcpa false)).add
    ((hcrs.add hsnd).add (hcrs.add hsnd))).add (hcpa true)).add (hzk true)) fun n => ?_
  have h := cca1On_advantage_le (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n)
    (hcorr n)
  simp only [cca1Advantage, Experiment.advantage, ← eval_cca2GameOn_eq P N valid A hA0,
    CRSNIZK.zkAdvantage, ← (eval_wordZK_eq P N valid A _ n).1, ← (eval_wordZK_eq P N valid A _ n).2,
    ← eval_wordCPA_eq P N valid A, ← crsAdvantage_wordCRS_eq P N A n,
    Experiment.succProbability, ← eval_wordSoundnessExperiment_eq P N A n] at h
  simpa only [Pi.add_apply, CRSNIZK.zkAdvantage, Experiment.advantage, Experiment.succProbability,
    two_mul] using h

/-! ### Zero knowledge and soundness do not give chosen-ciphertext security after the challenge -/

variable (N)

/-- The NIZK family `N` with a dummy leading bit on every proof: proofs are `false :: π`, and the
verifier ignores the leading bit of a nonempty proof. -/
noncomputable def padBitNIZK : WordCRSNIZK := fun n =>
  { setup := (N n).setup
    prove crs x w := (false :: ·) <$> (N n).prove crs x w
    verify crs x π := !(π == []) && (N n).verify crs x π.tail
    simSetup := (N n).simSetup
    simProve crs trap x := (false :: ·) <$> (N n).simProve crs trap x }

/-- Flip the dummy leading bit of the proof of a word-level ciphertext to `true`. -/
def maulFlipProofBit (ct : List Bool) : List Bool :=
  let (c₀, c₁, π) := unpack3 ct
  pack3 c₀ c₁ (true :: π.tail)

variable {N}

private theorem padBitNIZK_isPPT (hN : N.IsPPT) : (padBitNIZK N).IsPPT := by
  have := hN.setup
  have := hN.prove
  have := hN.verify
  have := hN.simSetup
  have := hN.simProve
  exact ⟨by realize_ppt [padBitNIZK], by realize_ppt [padBitNIZK], by realize_ppt [padBitNIZK],
    by realize_ppt [padBitNIZK], by realize_ppt [padBitNIZK]⟩

private theorem padBitNIZK_isZK {Rel : ℕ → List Bool → List Bool → Prop} (hZK : N.IsZK Rel) :
    (padBitNIZK N).IsZK Rel := by
  intro D hD hDvalid
  let D' : ℕ → TwoStage (List Bool) (List Bool × List Bool) (List Bool) Bool (List Bool) :=
    fun n => { choose := (D n).choose, guess := fun st π => (D n).guess st (false :: π) }
  have hD' : TwoStage.IsPPT encBits (encProd encBits encBits) encBits encBool encBits D' := by
    have := hD.choose
    have := hD.guess
    exact ⟨by realize_ppt [D'], by realize_ppt [D']⟩
  simpa [CRSNIZK.zkAdvantage, CRSNIZK.zkRealExperiment, CRSNIZK.zkSimExperiment, padBitNIZK, D',
    ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_map, Function.comp_def] using
    hZK D' hD' hDvalid

private theorem padBitNIZK_isSound {Rel : ℕ → List Bool → List Bool → Prop}
    (hSnd : N.IsSound Rel) : (padBitNIZK N).IsSound Rel := by
  intro B hB
  let strip : Option (List Bool × List Bool) → Option (List Bool × List Bool) := fun r =>
    match r with
    | none => none
    | some p => if p.2 = [] then none else some (p.1, p.2.tail)
  have hB' : IsPPTOn (encProd encUnary encBits) (encSilentOption (encProd encBits encBits))
      (fun (n, crs) => strip <$> B n crs) := by
    realize_ppt [strip]
  refine negligible_of_le (hSnd (fun n crs => strip <$> B n crs) hB') fun n =>
    le_of_eq (congrArg Game.succProbability ?_)
  classical
  simp only [CRSNIZK.soundnessExperiment, padBitNIZK, ProbComp.eval_bind, ProbComp.eval_map,
    ProbComp.eval_pure, PMF.bind_map]
  congr 1; funext crs; congr 1; funext r
  rcases r with _ | ⟨x, _ | ⟨a, π⟩⟩ <;> simp [strip]

/-- **The Naor–Yung transform with a malleable NIZK** [NaorYung1990], [Sahai1999]: with
`padBitNIZK N`, the word-level scheme is still `INDCCA1On`, but flipping the dummy proof bit of the
challenge gives a different valid encryption of the same message, so one decryption query after the
challenge breaks `INDCCA2On`. Chosen-ciphertext security after the challenge needs a stronger NIZK,
such as a simulation-sound one. -/
theorem malleable_not_indcca2On (hP : P.IsEfficient)
    (hcorr : ∀ n, ∀ keys ∈ (ProbComp.eval (P.keyGen n)).support, ∀ m r,
      P.dec n keys.2 (P.encDet n keys.1 m r) = some m)
    (hN : N.IsPPT) (hNcomp : N.Complete (wordRel P)) (hCPA : P.INDCPA)
    (hZK : N.IsZK (wordRel P)) (hSnd : N.IsSound (wordRel P))
    (msg₀ msg₁ : ℕ → List Bool → List Bool)
    (hmsg₀ : ComputableInPolyTime (fun (n, pk) => msg₀ n pk) (encProd encUnary encBits) encBits)
    (hmsg₁ : ComputableInPolyTime (fun (n, pk) => msg₁ n pk) (encProd encUnary encBits) encBits)
    (hadm : ∀ n, ∀ keys ∈ (ProbComp.eval (wordKeyGen P (padBitNIZK N) n)).support,
      wordValid P.IsMessagePair n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true)
    (hne : ∀ n, ∀ keys ∈ (ProbComp.eval (wordKeyGen P (padBitNIZK N) n)).support,
      msg₀ n keys.1 ≠ msg₁ n keys.1) :
    Encryption.INDCCA1On (wordValid P.IsMessagePair) encBits encBits (wordKeyGen P (padBitNIZK N))
        (wordEncrypt P (padBitNIZK N)) (wordDecrypt P (padBitNIZK N)) ∧
      ¬Encryption.INDCCA2On (wordValid P.IsMessagePair) encBits encBits
        (wordKeyGen P (padBitNIZK N))
        (wordEncrypt P (padBitNIZK N)) (wordDecrypt P (padBitNIZK N)) := by
  refine ⟨word_indcca1On (N := padBitNIZK N) hP hcorr (padBitNIZK_isPPT hN) hCPA
    (padBitNIZK_isZK hZK) (padBitNIZK_isSound hSnd),
    Encryption.not_indcca2On_of_maulAdversary (msg₀ := msg₀) (msg₁ := msg₁)
      (maul := fun _ _ ct => maulFlipProofBit ct)
      (target := fun n pk => encSilentOption encBits (some (msg₁ n pk)))
      hmsg₀ hmsg₁ (by realize_ppt [maulFlipProofBit]) (by realize_ppt) hadm ?_⟩
  intro n bit keys hkeys ct hct
  have hkeys' := hkeys
  simp only [wordKeyGen, wordEncrypt, padBitNIZK] at hkeys hct
  supp_cases hkeys with ⟨k₀, hk₀, k₁, hk₁, crs, hcrs, rfl⟩
  simp only [unpack3_pack3] at hct
  supp_cases hct with ⟨r₀, -, r₁, -, _, ⟨π, hπ, rfl⟩, rfl⟩
  set m := if bit then msg₁ n (pack3 k₀.1 k₁.1 crs) else msg₀ n (pack3 k₀.1 k₁.1 crs)
  have hvis := hNcomp n crs hcrs _ _ (by simp [wordRel]) π hπ
  refine ⟨fun heq => by
    have h := congrArg (fun w => (unpack3 w).2.2) heq
    simp [maulFlipProofBit] at h, ?_⟩
  have hdec : wordDecrypt P (padBitNIZK N) n (pack4 k₀.2 k₀.1 k₁.1 crs)
      (maulFlipProofBit (pack3 (P.encDet n k₀.1 m r₀) (P.encDet n k₁.1 m r₁) (false :: π))) =
        some m := by
    simp only [wordDecryptWith, maulFlipProofBit, padBitNIZK, unpack4_pack4, unpack3_pack3,
      List.tail_cons, hvis, ↓reduceIte, Bool.false_eq_true]
    exact hcorr n k₀ hk₀ m r₀
  rw [hdec, (encSilentOption encBits).injective.eq_iff, Option.some.injEq]
  cases bit
  · simpa [m] using hne n _ hkeys'
  · simp [m]

end Cslib.Crypto.Protocols.NaorYung
