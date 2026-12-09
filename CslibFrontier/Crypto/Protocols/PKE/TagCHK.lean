/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game.Experiment

/-!
# Tag-based encryption, selective-tag CCA, and the Canetti–Halevi–Katz transform

This module formalizes tag-based public-key bit encryption (`TagPKE`), strong one-time signatures
(`StrongOTS`), and the Canetti–Halevi–Katz transform ([CanettiHaleviKatz2004];
[MicciancioPeikert2012], Section 6.2), tracked as the IND-CCA2 layer for the Micciancio–Peikert
trapdoor encryption scheme in #13172.

Given a tag-based scheme `S`, a strong one-time signature scheme `OTS` over `S.Ct`, and an
injective tag encoding `encodeVK : OTS.VK → S.Tag`, `TagPKE.cca2Encrypt` samples a fresh one-time
key pair `(vk, sk_ots)`, encrypts `μ` under tag `encodeVK vk`, and signs the ciphertext body;
`TagPKE.cca2Decrypt` checks the signature before decrypting. The main theorem
`TagPKE.cca2_of_selTag_and_strongOTS` bounds the post-challenge IND-CCA2 advantage of any
`CCA2Adversary` by the selective-tag CCA advantage of `TagPKE.cca2ToSelTag` plus the strong
one-time forging advantage of `TagPKE.cca2ToForger`.

## Main definitions

* `Cslib.Crypto.Protocols.TagPKE`: tag-based public-key bit encryption.
* `Cslib.Crypto.Protocols.TagPKE.selTagGame`, `Cslib.Crypto.Protocols.TagPKE.selTagAdvantage`:
  selective-tag chosen-ciphertext game and advantage.
* `Cslib.Crypto.Protocols.StrongOTS`: one-time signature scheme, with `SEUF1Forger`, `sEUF1Game`,
  and `sEUF1Adv`.
* `Cslib.Crypto.Protocols.CCA2Adversary`: adaptive post-challenge chosen-ciphertext adversary.
* `Cslib.Crypto.Protocols.TagPKE.cca2Encrypt`, `Cslib.Crypto.Protocols.TagPKE.cca2Decrypt`,
  `Cslib.Crypto.Protocols.TagPKE.cca2Game`, `Cslib.Crypto.Protocols.TagPKE.cca2Advantage`: the
  CHK transform and its IND-CCA2 game and advantage.
* `Cslib.Crypto.Protocols.TagPKE.cca2ToSelTag`, `Cslib.Crypto.Protocols.TagPKE.cca2ToForger`:
  the explicit selective-tag and strong-OTS reductions.

## Main results

* `Cslib.Crypto.Protocols.TagPKE.cca2_of_selTag_and_strongOTS`: concrete CHK security step
  ([CanettiHaleviKatz2004]; [MicciancioPeikert2012], Section 6.2) bounding `cca2Advantage` by
  `selTagAdvantage (cca2ToSelTag ...) + sEUF1Adv (cca2ToForger ...)`.

## Scope

* All definitions and bounds are concrete at fixed schemes over `ProbComp` and `Experiment`. In the
  selective-tag game the adversary receives the tag-restricted decryption oracle as a function in
  both phases; in the IND-CCA2 game the challenge ciphertext is delivered first (`init`) and all
  `numQueries` decryption queries are adaptive post-challenge queries.
* `cca2ToSelTag` and `cca2ToForger` are concrete typed reductions with no `IsPPT` / efficiency
  certificates (#5293), and no asymptotic statement is made.

## References

* [R. Canetti, S. Halevi, J. Katz, *Chosen-Ciphertext Security from Identity-Based
  Encryption*][CanettiHaleviKatz2004].
* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Section 6.2.
-/

public section

namespace Cslib.Crypto.Protocols

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Tag-based public-key encryption and selective-tag CCA -/

/-- A tag-based public-key encryption scheme for one-bit messages. -/
structure TagPKE where
  /-- Public keys. -/
  PK : Type
  /-- Secret keys. -/
  SK : Type
  /-- Tags. -/
  Tag : Type
  /-- Ciphertext bodies (the tag is transmitted separately). -/
  Ct : Type
  /-- Key generation. -/
  keyGen : ProbComp (PK × SK)
  /-- Encryption of a bit under a tag. -/
  encrypt : PK → Tag → Bool → ProbComp Ct
  /-- Deterministic decryption under a tag. -/
  decrypt : SK → PK → Tag → Ct → Option Bool

namespace TagPKE

variable (S : TagPKE)

open Classical in
/-- The decryption oracle of the selective-tag game: it refuses the committed tag. -/
@[expose] noncomputable def restrictedDec (sk : S.SK) (pk : S.PK) (tag : S.Tag) :
    S.Tag → S.Ct → Option Bool :=
  fun u ct => if u = tag then none else S.decrypt sk pk u ct

/-- A selective-tag (weak) chosen-ciphertext adversary: it commits to the challenge tag before
seeing the public key, and receives the tag-restricted decryption oracle in both phases. -/
structure SelTagAdversary where
  /-- Adversary state. -/
  St : Type
  /-- Commit to the challenge tag. -/
  commit : ProbComp (S.Tag × St)
  /-- First phase, with the public key and the restricted decryption oracle. -/
  attack : St → S.PK → (S.Tag → S.Ct → Option Bool) → ProbComp St
  /-- Second phase: guess the bit from the challenge, still with the restricted oracle. -/
  guess : St → S.Ct → (S.Tag → S.Ct → Option Bool) → ProbComp Bool

/-- The selective-tag CCA experiment: outputs whether the adversary guessed the hidden bit. -/
@[expose] noncomputable def selTagGame (A : S.SelTagAdversary) : Experiment := do
  let c ← A.commit
  let k ← S.keyGen
  let st ← A.attack c.2 k.1 (S.restrictedDec k.2 k.1 c.1)
  let μ ← ProbComp.uniform Bool
  let ct ← S.encrypt k.1 c.1 μ
  let μ' ← A.guess st ct (S.restrictedDec k.2 k.1 c.1)
  return (μ' == μ)

/-- Selective-tag CCA advantage: distance of the success probability from `1 / 2`. -/
@[expose] noncomputable def selTagAdvantage (A : S.SelTagAdversary) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (S.selTagGame A))

end TagPKE

/-! ### Strong one-time signatures -/

/-- A one-time signature scheme on messages of type `Msg`. -/
structure StrongOTS (Msg : Type) where
  /-- Verification keys. -/
  VK : Type
  /-- Signing keys. -/
  SK : Type
  /-- Signatures. -/
  Sig : Type
  /-- Key generation. -/
  gen : ProbComp (VK × SK)
  /-- Signing. -/
  sign : SK → Msg → ProbComp Sig
  /-- Deterministic verification. -/
  verify : VK → Msg → Sig → Bool

namespace StrongOTS

variable {Msg : Type} (OTS : StrongOTS Msg)

/-- A strong one-time forger: it sees the verification key, asks for one signature, and must
output a valid message–signature pair different from the one it received. -/
structure SEUF1Forger where
  /-- Forger state. -/
  St : Type
  /-- Choose the message to be signed. -/
  choose : OTS.VK → ProbComp (Msg × St)
  /-- Output a forgery. -/
  forge : St → OTS.Sig → ProbComp (Msg × OTS.Sig)

open Classical in
/-- The strong one-time unforgeability experiment. -/
@[expose] noncomputable def sEUF1Game (F : OTS.SEUF1Forger) : Experiment := do
  let k ← OTS.gen
  let m ← F.choose k.1
  let σ ← OTS.sign k.2 m.1
  let f ← F.forge m.2 σ
  return (OTS.verify k.1 f.1 f.2 && decide (f ≠ (m.1, σ)))

/-- The strong one-time forging advantage. -/
@[expose] noncomputable def sEUF1Adv (F : OTS.SEUF1Forger) : ℝ≥0 :=
  Experiment.succProbability (OTS.sEUF1Game F)

end StrongOTS

/-! ### Identical-until-bad helper for adaptive query logs -/

private theorem pmf_untilBad {α : Type} (p q : PMF α) (bad : α → Bool)
    (hpq : ∀ x, bad x = false → p x = q x) (g : α → PMF Bool) :
    p.bind g true ≤ q.bind g true + (q.bind fun x => PMF.pure (bad x)) true ∧
      q.bind g true ≤ p.bind g true + (q.bind fun x => PMF.pure (bad x)) true := by
  have hle : ∀ p q : PMF α, (∀ x, bad x = false → p x = q x) →
      p.bind g true ≤ q.bind g true + (p.bind fun x => PMF.pure (bad x)) true := by
    intro p q hpq
    rw [PMF.bind_apply, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    cases h : bad x
    · simp [hpq x h]
    · simpa [h] using le_add_left (mul_le_of_le_one_right zero_le (PMF.coe_le_one (g x) true))
  have hb : ∀ r : PMF α,
      (r.bind fun x => PMF.pure (bad x)) true = ∑' x, if bad x = true then r x else 0 :=
    fun r => by rw [PMF.bind_apply]; exact tsum_congr fun x => by cases bad x <;> simp
  have split : ∀ r : PMF α, (∑' x, if bad x = true then r x else 0) +
      ∑' x, (if bad x = true then 0 else r x) = 1 := fun r => by
    rw [← tsum_add, ← r.tsum_coe]; exact tsum_congr fun x => by split_ifs <;> simp
  have hgood : (∑' x, if bad x = true then 0 else p x) = ∑' x, if bad x = true then 0 else q x :=
    tsum_congr fun x => by by_cases h : bad x = true <;> simp [h, hpq x]
  have hne : (∑' x, if bad x = true then 0 else q x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (split q ▸ le_add_self)
  have hmass : (p.bind fun x => PMF.pure (bad x)) true = (q.bind fun x => PMF.pure (bad x)) true
    := by rw [hb, hb]; exact (ENNReal.add_left_inj hne).1 ((hgood ▸ split p).trans (split q).symm)
  exact ⟨(hle p q hpq).trans_eq (by rw [hmass]), hle q p fun x hx => (hpq x hx).symm⟩

/-! ### Adaptive post-challenge CCA2 adversary -/

/-- An adaptive chosen-ciphertext adversary against a bit-encryption scheme with public keys
`PK` and ciphertexts `C`. The CCA2 game delivers the challenge first (`init`); the adversary then
makes `numQueries` adaptive decryption queries, all after the challenge (`query`/`answer`), and
guesses. -/
structure CCA2Adversary (PK C : Type) where
  /-- Adversary state. -/
  St : Type
  /-- Receive the public key and the challenge ciphertext. -/
  init : PK → C → ProbComp St
  /-- Produce the next decryption query. -/
  query : St → ProbComp (C × St)
  /-- Absorb the oracle's answer. -/
  answer : St → Option Bool → St
  /-- Guess the hidden bit. -/
  guess : St → ProbComp Bool
  /-- Number of decryption queries. -/
  numQueries : ℕ

namespace CCA2Adversary

variable {PK C : Type} (A : CCA2Adversary PK C)

/-- Run `k` adaptive queries against the oracle `O`, returning the final state and the log of
queries (most recent first). -/
@[expose] def runQueries (O : C → Option Bool) : ℕ → A.St → List C → ProbComp (A.St × List C)
  | 0, st, log => pure (st, log)
  | k + 1, st, log => do
    let r ← A.query st
    runQueries O k (A.answer r.2 (O r.1)) (r.1 :: log)

private theorem mem_log_of_mem_support (O : C → Option Bool) : ∀ (k : ℕ) (st : A.St)
    (log : List C) (x : A.St × List C), x ∈ (ProbComp.eval (A.runQueries O k st log)).support →
      ∀ c ∈ log, c ∈ x.2
  | 0, st, log, x, hx, c, hc => by
    simp only [runQueries, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hx
    exact hx ▸ hc
  | k + 1, st, log, x, hx, c, hc => by
    simp only [runQueries, ProbComp.eval_bind, PMF.support_bind, Set.mem_iUnion] at hx
    obtain ⟨r, -, hr⟩ := hx
    exact mem_log_of_mem_support O k _ _ x hr c (List.mem_cons_of_mem _ hc)

private theorem eval_runQueries_eq (O O' : C → Option Bool) (bad : C → Bool)
    (h : ∀ c, bad c = false → O c = O' c) : ∀ (k : ℕ) (st : A.St) (log : List C)
    (x : A.St × List C), x.2.any bad = false →
      ProbComp.eval (A.runQueries O k st log) x = ProbComp.eval (A.runQueries O' k st log) x
  | 0, st, log, x, _ => rfl
  | k + 1, st, log, x, hx => by
    simp only [runQueries, ProbComp.eval_bind, PMF.bind_apply]
    refine tsum_congr fun r => ?_
    cases hb : bad r.1
    · rw [h _ hb, eval_runQueries_eq O O' bad h k _ _ x hx]
    · have h0 : ∀ O'' : C → Option Bool,
          ProbComp.eval (A.runQueries O'' k (A.answer r.2 (O'' r.1)) (r.1 :: log)) x = 0 :=
        fun O'' => (PMF.apply_eq_zero_iff _ _).2 fun hm => by
          have := mem_log_of_mem_support A O'' k _ _ x hm r.1 List.mem_cons_self
          simp only [List.any_eq_false] at hx
          exact hx _ this hb
      rw [h0 O, h0 O']

private theorem runQueries_untilBad (O O' : C → Option Bool) (bad : C → Bool)
    (h : ∀ c, bad c = false → O c = O' c) (k : ℕ) (st : A.St) (log : List C)
    (g : A.St × List C → PMF Bool) :
    let p := ProbComp.eval (A.runQueries O k st log)
    let q := ProbComp.eval (A.runQueries O' k st log)
    p.bind g true ≤ q.bind g true + (q.bind fun r => PMF.pure (r.2.any bad)) true ∧
      q.bind g true ≤ p.bind g true + (q.bind fun r => PMF.pure (r.2.any bad)) true :=
  pmf_untilBad _ _ _ (eval_runQueries_eq A O O' bad h k st log) g

end CCA2Adversary

/-! ### The Canetti–Halevi–Katz transform -/

namespace TagPKE

variable (S : TagPKE) {OTS : StrongOTS S.Ct} (encodeVK : OTS.VK → S.Tag)

/-- CHK encryption: sample a one-time key pair, encrypt under `encodeVK vk`, and sign the
ciphertext body. -/
@[expose] noncomputable def cca2Encrypt (pk : S.PK) (μ : Bool) :
    ProbComp (OTS.VK × S.Ct × OTS.Sig) := do
  let k ← OTS.gen
  let ct ← S.encrypt pk (encodeVK k.1) μ
  let σ ← OTS.sign k.2 ct
  return (k.1, ct, σ)

/-- CHK decryption: reject invalid signatures, otherwise decrypt under `encodeVK vk`. -/
@[expose] def cca2Decrypt (sk : S.SK) (pk : S.PK) (c : OTS.VK × S.Ct × OTS.Sig) :
    Option Bool :=
  let (vk, ct, σ) := c
  if OTS.verify vk ct σ then S.decrypt sk pk (encodeVK vk) ct else none

open Classical in
/-- The IND-CCA2 experiment for the CHK scheme. The challenge is delivered first, then the
adversary makes `numQueries` adaptive post-challenge queries to a decryption oracle that refuses
only the challenge itself. -/
@[expose] noncomputable def cca2Game (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    Experiment := do
  let k ← S.keyGen
  let μ ← ProbComp.uniform Bool
  let c ← S.cca2Encrypt encodeVK k.1 μ
  let st ← A.init k.1 c
  let r ← A.runQueries (fun c' => if c' = c then none else S.cca2Decrypt encodeVK k.2 k.1 c')
    A.numQueries st []
  let μ' ← A.guess r.1
  return (μ' == μ)

/-- IND-CCA2 advantage of the CHK scheme. -/
@[expose] noncomputable def cca2Advantage (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (S.cca2Game encodeVK A))

open Classical in
private noncomputable def simOracle (vk : OTS.VK) (O : S.Tag → S.Ct → Option Bool)
    (c : OTS.VK × S.Ct × OTS.Sig) : Option Bool :=
  let (vk', ct, σ) := c
  if vk' = vk then none else if OTS.verify vk' ct σ then O (encodeVK vk') ct else none

/-- The selective-tag adversary built from a CCA2 adversary: it commits to `encodeVK vk*` for a
fresh one-time key pair, records `pk`, and in the guess phase signs the challenge body and runs
the CCA2 adversary against the `vk*`-refusing oracle. -/
noncomputable def cca2ToSelTag (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    S.SelTagAdversary where
  St := (OTS.VK × OTS.SK) × Option S.PK
  commit := do
    let k ← OTS.gen
    return (encodeVK k.1, (k, none))
  attack st pk _ := return (st.1, some pk)
  guess st ct O := match st with
    | (_, none) => return false
    | ((vk, sk), some pk) => do
      let σ ← OTS.sign sk ct
      let s ← A.init pk (vk, ct, σ)
      let r ← A.runQueries (S.simOracle encodeVK vk O) A.numQueries s []
      A.guess r.1

open Classical in
private noncomputable def isBad (c c' : OTS.VK × S.Ct × OTS.Sig) : Bool :=
  decide (c'.1 = c.1 ∧ OTS.verify c'.1 c'.2.1 c'.2.2 = true ∧ c' ≠ c)

private noncomputable def firstBad (c : OTS.VK × S.Ct × OTS.Sig)
    (log : List (OTS.VK × S.Ct × OTS.Sig)) : S.Ct × OTS.Sig :=
  match log.find? (isBad (S := S) c) with
  | some c' => (c'.2.1, c'.2.2)
  | none => (c.2.1, c.2.2)

/-- The strong one-time forger built from a CCA2 adversary: it generates PKE keys, encrypts a
random bit under `encodeVK vk*`, asks for a signature on the ciphertext body, runs the adversary
against the oracle refusing `vk*`, and outputs the first valid forgery under `vk*` (or the
challenge pair if none). -/
noncomputable def cca2ToForger (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    OTS.SEUF1Forger where
  St := (S.PK × S.SK) × OTS.VK × S.Ct
  choose vk := do
    let k ← S.keyGen
    let μ ← ProbComp.uniform Bool
    let ct ← S.encrypt k.1 (encodeVK vk) μ
    return (ct, (k, vk, ct))
  forge st σ := do
    let ((pk, sk), vk, ct) := st
    let c := (vk, ct, σ)
    let s ← A.init pk c
    let r ← A.runQueries (S.simOracle encodeVK vk (S.decrypt sk pk))
      A.numQueries s []
    return firstBad (S := S) c r.2

open Classical in
private noncomputable def cca2Game1 (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    Experiment := do
  let k ← S.keyGen
  let μ ← ProbComp.uniform Bool
  let c ← S.cca2Encrypt encodeVK k.1 μ
  let st ← A.init k.1 c
  let r ← A.runQueries (S.simOracle encodeVK c.1 (S.decrypt k.2 k.1)) A.numQueries st []
  let μ' ← A.guess r.1
  return (μ' == μ)

private noncomputable def cca2BadGame (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    Experiment := do
  let k ← S.keyGen
  let μ ← ProbComp.uniform Bool
  let c ← S.cca2Encrypt encodeVK k.1 μ
  let st ← A.init k.1 c
  let r ← A.runQueries (S.simOracle encodeVK c.1 (S.decrypt k.2 k.1)) A.numQueries st []
  return r.2.any (isBad (S := S) c)

open Classical in
private theorem oracle_eq_of_not_isBad (sk : S.SK) (pk : S.PK) (c c' : OTS.VK × S.Ct × OTS.Sig)
    (h : isBad (S := S) c c' = false) :
    (if c' = c then none else S.cca2Decrypt encodeVK sk pk c') =
      S.simOracle encodeVK c.1 (S.decrypt sk pk) c' := by
  simp only [isBad, decide_eq_false_iff_not, not_and, not_not] at h
  unfold simOracle cca2Decrypt
  by_cases h1 : c' = c
  · simp [h1]
  · by_cases h2 : c'.1 = c.1
    · have h3 : OTS.verify c.1 c'.2.1 c'.2.2 = false := by
        rw [← h2]; by_contra h3; exact h1 (h h2 (by simpa using h3))
      simp [h1, h2, h3]
    · simp [h1, h2]

private theorem advantage_game_game1_le (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    Game.advantage (ProbComp.eval (S.cca2Game encodeVK A))
        (ProbComp.eval (S.cca2Game1 encodeVK A)) ≤
      Experiment.succProbability (S.cca2BadGame encodeVK A) := by
  have hpt : (ProbComp.eval (S.cca2Game encodeVK A)) true ≤
        (ProbComp.eval (S.cca2Game1 encodeVK A)) true +
          (ProbComp.eval (S.cca2BadGame encodeVK A)) true ∧
      (ProbComp.eval (S.cca2Game1 encodeVK A)) true ≤
        (ProbComp.eval (S.cca2Game encodeVK A)) true +
          (ProbComp.eval (S.cca2BadGame encodeVK A)) true := by
    simp only [cca2Game, cca2Game1, cca2BadGame, ProbComp.eval_bind, ProbComp.eval_pure]
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun k => ?_
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun μ => ?_
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun c => ?_
    refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun st => ?_
    exact A.runQueries_untilBad _ _ (isBad (S := S) c)
      (S.oracle_eq_of_not_isBad encodeVK k.2 k.1 c) _ st [] _
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top _ _) hpt.1 hpt.2
  exact NNReal.coe_le_coe.mp (by simpa only [Game.coe_succProbability] using hadv)

open Classical in
private theorem firstBad_wins (vk : OTS.VK) (ct : S.Ct) (σ : OTS.Sig)
    (log : List (OTS.VK × S.Ct × OTS.Sig)) :
    (OTS.verify vk (firstBad (S := S) (vk, ct, σ) log).1
      (firstBad (S := S) (vk, ct, σ) log).2 &&
        decide (firstBad (S := S) (vk, ct, σ) log ≠ (ct, σ))) =
      log.any (isBad (S := S) (vk, ct, σ)) := by
  unfold firstBad
  cases h : log.find? (isBad (S := S) (vk, ct, σ)) with
  | none =>
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.and_false]
    exact (List.any_eq_false.2 fun x hx => by simpa using List.find?_eq_none.1 h x hx).symm
  | some c' =>
    have hb := List.find?_some h
    rw [List.any_eq_true.2 ⟨c', List.mem_of_find?_eq_some h, hb⟩]
    simp only [isBad, decide_eq_true_eq] at hb
    obtain ⟨h1, h2, h3⟩ := hb
    obtain ⟨v, m, σ'⟩ := c'
    simp only at h1 h2 h3 ⊢
    subst h1
    simpa [h2, imp_iff_not_or] using h3

private theorem eval_cca2BadGame (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    ProbComp.eval (S.cca2BadGame encodeVK A) =
      ProbComp.eval (OTS.sEUF1Game (S.cca2ToForger encodeVK A)) := by
  simp only [cca2BadGame, StrongOTS.sEUF1Game, cca2ToForger, cca2Encrypt, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, firstBad_wins]
  simp only [PMF.bind_comm (ProbComp.uniform Bool).eval OTS.gen.eval]
  rw [PMF.bind_comm S.keyGen.eval OTS.gen.eval]

private theorem simOracle_restrictedDec (henc : Function.Injective encodeVK) (sk : S.SK)
    (pk : S.PK) (vk : OTS.VK) :
    S.simOracle encodeVK vk (S.restrictedDec sk pk (encodeVK vk)) =
      S.simOracle encodeVK vk (S.decrypt sk pk) := by
  funext c
  unfold simOracle restrictedDec
  by_cases h : c.1 = vk <;> simp [h, henc.eq_iff]

private theorem eval_cca2Game1 (henc : Function.Injective encodeVK)
    (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    ProbComp.eval (S.cca2Game1 encodeVK A) =
      ProbComp.eval (S.selTagGame (S.cca2ToSelTag encodeVK A)) := by
  simp only [cca2Game1, selTagGame, cca2ToSelTag, cca2Encrypt, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, S.simOracle_restrictedDec encodeVK henc]
  simp only [PMF.bind_comm (ProbComp.uniform Bool).eval OTS.gen.eval]
  rw [PMF.bind_comm S.keyGen.eval OTS.gen.eval]

/-- Concrete Canetti–Halevi–Katz transform ([CanettiHaleviKatz2004]; [MicciancioPeikert2012],
Section 6.2; concrete step with uncertified reductions, #5293): selective-tag CCA security and a
strong one-time signature scheme give post-challenge IND-CCA2 security when `encodeVK` is
injective. -/
theorem cca2_of_selTag_and_strongOTS (henc : Function.Injective encodeVK)
    (A : CCA2Adversary S.PK (OTS.VK × S.Ct × OTS.Sig)) :
    S.cca2Advantage encodeVK A ≤
      S.selTagAdvantage (S.cca2ToSelTag encodeVK A) +
        OTS.sEUF1Adv (S.cca2ToForger encodeVK A) := by
  have h1 := S.advantage_game_game1_le encodeVK A
  rw [Experiment.succProbability, S.eval_cca2BadGame] at h1
  unfold cca2Advantage selTagAdvantage
  rw [← S.eval_cca2Game1 encodeVK henc]
  exact (Game.advantage_triangle _ (ProbComp.eval (S.cca2Game1 encodeVK A)) _).trans
    ((add_le_add h1 le_rfl).trans_eq (add_comm _ _))

end TagPKE

end Cslib.Crypto.Protocols
