/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Signature.Scheme
import CslibFrontier.Crypto.Game.UntilBad
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Tag-based encryption, selective-tag CCA, and the Canetti–Halevi–Katz transform

This module formalizes tag-based public-key bit encryption (`TagPKE`), full two-phase adaptive
chosen-ciphertext security for bit encryption (`BitCCA2Adversary`), and the Canetti–Halevi–Katz /
Kiltz transform from selective-tag chosen-ciphertext security plus a strong one-time signature
scheme (`Cslib.Crypto.Signature.Scheme`) to IND-CCA2 security ([CanettiHaleviKatz2004], Section
3.1, Theorem 1; [Kiltz2006], Section 3, Theorem 1; used for lattice trapdoor encryption in
[MicciancioPeikert2012], Section 6.3, Theorem 6.3, numbering following IACR ePrint 2011/501),
tracked as the IND-CCA2 layer for Micciancio–Peikert encryption in #13172.

Canetti, Halevi, and Katz ([CanettiHaleviKatz2004], Section 3.1, Theorem 1) formulated this
transform from selective-ID identity-based encryption; Kiltz ([Kiltz2006], Section 3, Theorem 1)
abstracted it to tag-based encryption (`TagPKE`), which is the interface formalized here.

Given a tag-based scheme `S : TagPKE PK SK Tag Ct`, a signature scheme
`OTS : Signature.Scheme VK OTSK Ct Sig`, and an injective tag encoding `encodeVK : VK → Tag`,
`TagPKE.cca2Encrypt` samples a fresh one-time key pair `(vk, sk_ots)`, encrypts `μ` under tag
`encodeVK vk`, and signs the ciphertext body to produce a `CHKCiphertext`; `TagPKE.cca2Decrypt`
checks the signature before decrypting (`TagPKE.cca2_correct`). The main theorem
`TagPKE.cca2_of_selTag_and_strongOTS` is a concrete intermediate step toward the cited theorem
(#5293, #13172): it bounds the full two-phase IND-CCA2 advantage of any `BitCCA2Adversary` by the
selective-tag CCA advantage of `TagPKE.cca2ToSelTag` plus the one-time strong forging probability
of `TagPKE.cca2ToForger` in `Signature.Scheme.oneTimeSufCmaExperiment`.

## Main definitions

* `Cslib.Crypto.Protocols.TagPKE`: tag-based public-key bit encryption.
* `Cslib.Crypto.Protocols.TagPKE.Correct`: every honestly encrypted bit decrypts to itself under
  every tag.
* `Cslib.Crypto.Protocols.TagPKE.restrictedDec`: tag-restricted decryption oracle refusing the
  committed tag.
* `Cslib.Crypto.Protocols.TagPKE.SelTagAdversary`: two-phase selective-tag chosen-ciphertext
  adversary with `ProbOracleComp` decryption-oracle access.
* `Cslib.Crypto.Protocols.TagPKE.selTagGame`, `Cslib.Crypto.Protocols.TagPKE.selTagAdvantage`:
  selective-tag chosen-ciphertext game and advantage.
* `Cslib.Crypto.Protocols.CHKCiphertext`: CHK ciphertext record `(vk, ct, sig)`.
* `Cslib.Crypto.Protocols.BitCCA2Adversary`: full two-phase adaptive chosen-ciphertext adversary
  for bit encryption with `ProbOracleComp` decryption-oracle access in both phases.
* `Cslib.Crypto.Protocols.TagPKE.cca2Encrypt`, `Cslib.Crypto.Protocols.TagPKE.cca2Decrypt`,
  `Cslib.Crypto.Protocols.TagPKE.cca2Game`, `Cslib.Crypto.Protocols.TagPKE.cca2Advantage`: the
  CHK transform and its two-phase IND-CCA2 game and advantage.
* `Cslib.Crypto.Protocols.TagPKE.cca2ToSelTag`, `Cslib.Crypto.Protocols.TagPKE.cca2ToForger`:
  the explicit `@[expose]` selective-tag and one-time strong-forgery reductions.

## Main results

* `Cslib.Crypto.Protocols.TagPKE.cca2_correct`: decryption correctness of the CHK transform from
  `TagPKE.Correct` and `Signature.Scheme.Correct`.
* `Cslib.Crypto.Protocols.TagPKE.cca2_of_selTag_and_strongOTS`: concrete intermediate step toward
  the CHK / Kiltz IND-CCA2 theorem ([CanettiHaleviKatz2004], Section 3.1, Theorem 1; [Kiltz2006],
  Section 3, Theorem 1; [MicciancioPeikert2012], Section 6.3, Theorem 6.3), bounding
  `cca2Advantage` by `selTagAdvantage (cca2ToSelTag ...) + (OTS.oneTimeSufCmaExperiment
  (cca2ToForger ...)).succProbability`.

## Scope

* All definitions and bounds are concrete at fixed schemes over `ProbComp`, `ProbOracleComp`, and
  `Experiment`, specialized to one-bit messages (`Bool`). Both `SelTagAdversary` and
  `BitCCA2Adversary` make arbitrary adaptive `ProbOracleComp` decryption queries before and after
  the challenge.
* `cca2ToSelTag` and `cca2ToForger` are concrete typed reductions with no `IsPPT` / efficiency
  certificates (#5293, #13172), and no asymptotic family security theorem is stated.

## References

* [R. Canetti, S. Halevi, J. Katz, *Chosen-Ciphertext Security from Identity-Based
  Encryption*][CanettiHaleviKatz2004], EUROCRYPT 2004, LNCS 3027, pp. 207–222, Section 3.1,
  Theorem 1.
* [E. Kiltz, *Chosen-Ciphertext Security from Tag-Based Encryption*][Kiltz2006], TCC 2006, LNCS
  3876, pp. 581–600, Section 3, Theorem 1.
* [D. Micciancio, C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster,
  Smaller*][MicciancioPeikert2012], Section 6.3, Theorem 6.3 (numbering following IACR ePrint
  2011/501).
-/

public section

namespace Cslib.Crypto.Protocols

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Tag-based public-key encryption and selective-tag CCA -/

/-- A tag-based public-key encryption scheme for one-bit messages ([Kiltz2006], Section 3) with
public keys `PK`, secret keys `SK`, tags `Tag`, and ciphertext bodies `Ct`. -/
structure TagPKE (PK SK Tag Ct : Type) where
  /-- Key generation. -/
  keyGen : ProbComp (PK × SK)
  /-- Encryption of a bit under a tag. -/
  encrypt : PK → Tag → Bool → ProbComp Ct
  /-- Deterministic decryption under a tag. -/
  decrypt : SK → PK → Tag → Ct → Option Bool

namespace TagPKE

variable {PK SK Tag Ct : Type}

/-- A tag-based scheme is correct when decryption recovers every honestly encrypted bit under
every tag, mirroring `Cslib.Crypto.PKE.Correct`. -/
@[expose] def Correct (S : TagPKE PK SK Tag Ct) : Prop :=
  ∀ keys ∈ (ProbComp.eval S.keyGen).support, ∀ tag μ,
    ∀ ct ∈ (ProbComp.eval (S.encrypt keys.1 tag μ)).support,
      S.decrypt keys.2 keys.1 tag ct = some μ

/-- The decryption oracle of the selective-tag game: it refuses queries on the committed `tag`. -/
@[expose] def restrictedDec [DecidableEq Tag] (S : TagPKE PK SK Tag Ct) (sk : SK) (pk : PK)
    (tag : Tag) (q : Tag × Ct) : Option Bool :=
  if q.1 = tag then none else S.decrypt sk pk q.1 q.2

/-- A two-phase selective-tag (weak) chosen-ciphertext adversary ([Kiltz2006], Section 3): it
commits to the challenge tag before seeing the public key, and accesses the tag-restricted
decryption oracle via `ProbOracleComp` in both phases. -/
structure SelTagAdversary (PK Tag Ct : Type) where
  /-- Adversary state carried across phases. -/
  St : Type
  /-- Commit to the challenge tag before seeing `pk`. -/
  commit : ProbComp (Tag × St)
  /-- Phase 1: given saved state and `pk`, query the tag-restricted decryption oracle. -/
  phase1 : St → PK → ProbOracleComp (fun _ : Tag × Ct => Option Bool) St
  /-- Phase 2: given state and challenge body, query the restricted oracle and guess the bit. -/
  phase2 : St → Ct → ProbOracleComp (fun _ : Tag × Ct => Option Bool) Bool

/-- The selective-tag CCA experiment: outputs whether the adversary guessed the hidden bit. -/
@[expose] noncomputable def selTagGame [DecidableEq Tag] (S : TagPKE PK SK Tag Ct)
    (A : SelTagAdversary PK Tag Ct) : Experiment := do
  let (tag, st0) ← A.commit
  let (pk, sk) ← S.keyGen
  let decO : Tag × Ct → ProbComp (Option Bool) := fun q => pure (S.restrictedDec sk pk tag q)
  let st1 ← (A.phase1 st0 pk).run decO
  let μ ← ProbComp.uniform Bool
  let ct ← S.encrypt pk tag μ
  let μ' ← (A.phase2 st1 ct).run decO
  return (μ' == μ)

/-- Selective-tag CCA advantage: distance of the bit-guessing probability from `1 / 2`. -/
@[expose] noncomputable def selTagAdvantage [DecidableEq Tag] (S : TagPKE PK SK Tag Ct)
    (A : SelTagAdversary PK Tag Ct) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (S.selTagGame A))

end TagPKE

/-! ### CHK ciphertexts and two-phase bit IND-CCA2 adversaries -/

/-- A Canetti–Halevi–Katz ciphertext ([CanettiHaleviKatz2004], Section 3.1; [Kiltz2006], Section 3)
consisting of a fresh one-time verification key, the underlying tag-based ciphertext body, and a
one-time signature on that body. -/
structure CHKCiphertext (VK Ct Sig : Type) where
  /-- Fresh one-time verification key. -/
  vk : VK
  /-- Underlying tag-based ciphertext body encrypted under `encodeVK vk`. -/
  ct : Ct
  /-- One-time signature authenticating `ct` under `vk`. -/
  sig : Sig
  deriving DecidableEq

/-- A full two-phase adaptive chosen-ciphertext adversary for bit encryption with public keys `PK`
and ciphertexts `C`: `phase1` queries the full decryption oracle before the challenge, and `phase2`
receives the challenge ciphertext and queries the decryption oracle refusing only the challenge. -/
structure BitCCA2Adversary (PK C : Type) where
  /-- Adversary state carried from Phase 1 to Phase 2. -/
  St : Type
  /-- Phase 1 (pre-challenge): given `pk`, make adaptive decryption queries. -/
  phase1 : PK → ProbOracleComp (fun _ : C => Option Bool) St
  /-- Phase 2 (post-challenge): given state and challenge ciphertext, make adaptive decryption
  queries (excluding the challenge) and guess the hidden bit. -/
  phase2 : St → C → ProbOracleComp (fun _ : C => Option Bool) Bool

/-! ### The Canetti–Halevi–Katz / Kiltz transform -/

namespace TagPKE

variable {PK SK Tag Ct VK OTSK Sig : Type}

/-- CHK encryption: sample a fresh one-time signature key pair, encrypt `μ` under `encodeVK vk`,
and sign the ciphertext body. -/
@[expose] def cca2Encrypt (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (pk : PK) (μ : Bool) : ProbComp (CHKCiphertext VK Ct Sig) := do
  let (vk, skOts) ← OTS.keyGen
  let ct ← S.encrypt pk (encodeVK vk) μ
  let σ ← OTS.sign skOts ct
  return ⟨vk, ct, σ⟩

/-- CHK decryption: reject invalid signatures, otherwise decrypt under `encodeVK c.vk`. -/
@[expose] def cca2Decrypt (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (sk : SK) (pk : PK) (c : CHKCiphertext VK Ct Sig) : Option Bool :=
  if OTS.verify c.vk c.ct c.sig then S.decrypt sk pk (encodeVK c.vk) c.ct else none

/-- **CHK decryption correctness**: when the tag-based encryption scheme `S` and the signature
scheme `OTS` are both correct, `cca2Decrypt` recovers every honestly encrypted bit. -/
theorem cca2_correct {S : TagPKE PK SK Tag Ct} {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (hS : S.Correct) (hOTS : OTS.Correct)
    {keys : PK × SK} (hkeys : keys ∈ (ProbComp.eval S.keyGen).support) (μ : Bool)
    {c : CHKCiphertext VK Ct Sig}
    (hc : c ∈ (ProbComp.eval (S.cca2Encrypt (OTS := OTS) encodeVK keys.1 μ)).support) :
    S.cca2Decrypt (OTS := OTS) encodeVK keys.2 keys.1 c = some μ := by
  unfold cca2Encrypt at hc
  supp_cases hc
  rename_i kOts hkOts ct hct σ hσ
  simp only [cca2Decrypt, hOTS kOts hkOts ct σ hσ, ↓reduceIte]
  exact hS keys hkeys (encodeVK kOts.1) μ ct hct

/-- The full two-phase IND-CCA2 experiment for the CHK transform: Phase 1 queries the full
decryption oracle, the challenger encrypts a uniform hidden bit `μ`, and Phase 2 queries the
decryption oracle refusing only the challenge ciphertext `c`. -/
@[expose] noncomputable def cca2Game [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) : Experiment := do
  let (pk, sk) ← S.keyGen
  let st1 ← (A.phase1 pk).run fun c' => pure (S.cca2Decrypt (OTS := OTS) encodeVK sk pk c')
  let μ ← ProbComp.uniform Bool
  let c ← S.cca2Encrypt (OTS := OTS) encodeVK pk μ
  let μ' ← (A.phase2 st1 c).run fun c' =>
    pure (if c' = c then none else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c')
  return (μ' == μ)

/-- Two-phase IND-CCA2 advantage of the CHK scheme. -/
@[expose] noncomputable def cca2Advantage [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (S.cca2Game (OTS := OTS) encodeVK A))

/-- The selective-tag adversary built from a two-phase CCA2 adversary: it commits to `encodeVK vk`
for a fresh one-time key pair `(vk, skOts)`, simulates Phase 1 against the tag-restricted oracle
while refusing `vk`, and in Phase 2 signs the challenge body and simulates Phase 2. -/
@[expose] def cca2ToSelTag [DecidableEq VK]
    {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    SelTagAdversary PK Tag Ct where
  St := (VK × OTSK) × Option A.St
  commit := do
    let kOts ← OTS.keyGen
    return (encodeVK kOts.1, (kOts, none))
  phase1 st pk := do
    let ((vk, skOts), _) := st
    let simO : CHKCiphertext VK Ct Sig →
        ProbOracleComp (fun _ : Tag × Ct => Option Bool) (Option Bool) := fun c =>
      if c.vk = vk then pure none
      else if OTS.verify c.vk c.ct c.sig then ProbOracleComp.query (encodeVK c.vk, c.ct)
      else pure none
    let st1 ← ProbOracleComp.simulate simO (A.phase1 pk)
    return ((vk, skOts), some st1)
  phase2 st ct := match st with
    | (_, none) => pure false
    | ((vk, skOts), some st1) => do
      let σ ← ProbOracleComp.sample (OTS.sign skOts ct)
      let simO : CHKCiphertext VK Ct Sig →
          ProbOracleComp (fun _ : Tag × Ct => Option Bool) (Option Bool) := fun c =>
        if c.vk = vk then pure none
        else if OTS.verify c.vk c.ct c.sig then ProbOracleComp.query (encodeVK c.vk, c.ct)
        else pure none
      ProbOracleComp.simulate simO (A.phase2 st1 ⟨vk, ct, σ⟩)

/-- The one-time strong forger built from a two-phase CCA2 adversary: it samples `(pk, sk)` and
runs Phase 1 while refusing `vk`; if Phase 1 submits a valid signature under `vk`, it outputs that
forgery immediately with zero signing queries; otherwise it encrypts a uniform bit under
`encodeVK vk`, queries the signing oracle once on the challenge body, runs Phase 2 while refusing
`vk`, and outputs the first valid non-challenge forgery under `vk` (or the challenge pair if none).
-/
@[expose] noncomputable def cca2ToForger [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    Signature.Forger VK Ct Sig := fun vk => do
  let (pk, sk) ← ProbOracleComp.sample S.keyGen
  let simO : CHKCiphertext VK Ct Sig → Option Bool := fun c =>
    if c.vk = vk then none
    else if OTS.verify c.vk c.ct c.sig then S.decrypt sk pk (encodeVK c.vk) c.ct
    else none
  let latch (bad : CHKCiphertext VK Ct Sig → Bool) (c : CHKCiphertext VK Ct Sig) :
      StateT (Option (Ct × Sig)) ProbComp (Option Bool) := fun found =>
    pure (simO c, match found with
      | some pair => some pair
      | none => if bad c then some (c.ct, c.sig) else none)
  let bad1 : CHKCiphertext VK Ct Sig → Bool := fun c' =>
    decide (c'.vk = vk ∧ OTS.verify vk c'.ct c'.sig = true)
  let (st1, hit1) ← ProbOracleComp.sample (((A.phase1 pk).runState (latch bad1)).run none)
  match hit1 with
  | some pair => return pair
  | none =>
    let μ ← ProbOracleComp.sample (ProbComp.uniform Bool)
    let ct ← ProbOracleComp.sample (S.encrypt pk (encodeVK vk) μ)
    let σ ← ProbOracleComp.query ct
    let c : CHKCiphertext VK Ct Sig := ⟨vk, ct, σ⟩
    let bad2 : CHKCiphertext VK Ct Sig → Bool := fun c' =>
      decide (c'.vk = c.vk ∧ OTS.verify c.vk c'.ct c'.sig = true ∧ c' ≠ c)
    let (_, hit2) ← ProbOracleComp.sample (((A.phase2 st1 c).runState (latch bad2)).run none)
    match hit2 with
    | some pair => return pair
    | none => return (ct, σ)

/-! ### Proof of `cca2_of_selTag_and_strongOTS` -/

private def simOracle [DecidableEq VK] (S : TagPKE PK SK Tag Ct)
    (OTS : Signature.Scheme VK OTSK Ct Sig) (encodeVK : VK → Tag) (vk : VK) (sk : SK) (pk : PK)
    (c : CHKCiphertext VK Ct Sig) : Option Bool :=
  if c.vk = vk then none
  else if OTS.verify c.vk c.ct c.sig then S.decrypt sk pk (encodeVK c.vk) c.ct
  else none

private def isBadPhase1 [DecidableEq VK] (OTS : Signature.Scheme VK OTSK Ct Sig) (vk : VK)
    (c' : CHKCiphertext VK Ct Sig) : Bool :=
  decide (c'.vk = vk ∧ OTS.verify vk c'.ct c'.sig = true)

private def isBadPhase2 [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (OTS : Signature.Scheme VK OTSK Ct Sig) (c c' : CHKCiphertext VK Ct Sig) : Bool :=
  decide (c'.vk = c.vk ∧ OTS.verify c.vk c'.ct c'.sig = true ∧ c' ≠ c)

private def latchOracle (O : CHKCiphertext VK Ct Sig → Option Bool)
    (bad : CHKCiphertext VK Ct Sig → Bool) (c : CHKCiphertext VK Ct Sig) :
    StateT (Option (Ct × Sig)) ProbComp (Option Bool) := fun found =>
  pure (O c, match found with
    | some pair => some pair
    | none => if bad c then some (c.ct, c.sig) else none)

private noncomputable def flaggedHandler (O : CHKCiphertext VK Ct Sig → Option Bool)
    (bad : CHKCiphertext VK Ct Sig → Bool) :
    CHKCiphertext VK Ct Sig → StateT (Unit × Bool) PMF (Option Bool) :=
  OracleComp.withBadFlag fun c () => PMF.pure (O c, ((), bad c))

private theorem flaggedHandler_identicalUntilBad
    (O₁ O₂ : CHKCiphertext VK Ct Sig → Option Bool) (bad : CHKCiphertext VK Ct Sig → Bool)
    (hagree : ∀ c, bad c = false → O₁ c = O₂ c) :
    ProbOracleComp.IdenticalUntilBad (flaggedHandler O₁ bad) (flaggedHandler O₂ bad)
      OracleComp.FlagBad :=
  ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun c () a () => by
    cases hb : bad c
    · simp [hagree c hb]
    · simp

private theorem runWith_flaggedHandler_map_fst {α : Type}
    (O : CHKCiphertext VK Ct Sig → Option Bool) (bad : CHKCiphertext VK Ct Sig → Bool)
    (prog : ProbOracleComp (fun _ : CHKCiphertext VK Ct Sig => Option Bool) α) :
    (ProbOracleComp.runWith (flaggedHandler O bad) prog ((), false)).map Prod.fst =
      ProbComp.eval (prog.run fun c => pure (O c)) := by
  have hdrop := ProbOracleComp.runWith_withBadFlag_map_fst
    (fun c () => PMF.pure (O c, ((), bad c))) (fun c () => PMF.pure (O c, ()))
    (fun _ () => by simp [PMF.map]) prog () false
  have hro := ProbOracleComp.runWith_readOnly (fun c (_ : Unit) => PMF.pure (O c)) prog ()
  have hpure : (fun c (s : Unit) => (PMF.pure (O c)).map (·, s)) =
      fun c (_ : Unit) => PMF.pure (O c, ()) := by
    funext c s
    simp [PMF.map]
  calc (ProbOracleComp.runWith (flaggedHandler O bad) prog ((), false)).map Prod.fst
      = ((ProbOracleComp.runWith (flaggedHandler O bad) prog ((), false)).map
          (Prod.map id Prod.fst)).map Prod.fst := by rw [PMF.map_comp]; rfl
    _ = (ProbOracleComp.runWith (fun c () => PMF.pure (O c, ())) prog ()).map Prod.fst := by
          unfold flaggedHandler; rw [hdrop]
    _ = (ProbOracleComp.runWith (fun c s => (PMF.pure (O c)).map (·, s)) prog ()).map Prod.fst := by
          rw [hpure]
    _ = ProbComp.eval (prog.run fun c => pure (O c)) := by
          have hfst : Prod.fst ∘ (fun x : α => (x, ())) = id := rfl
          rw [hro, PMF.map_comp, hfst, PMF.map_id, OracleComp.evalWith_eq_interpret]
          exact ProbOracleComp.interpret_pure_eq_eval_run prog O

private theorem eval_runState_latchOracle_map {α : Type}
    (O : CHKCiphertext VK Ct Sig → Option Bool) (bad : CHKCiphertext VK Ct Sig → Bool)
    (prog : ProbOracleComp (fun _ : CHKCiphertext VK Ct Sig => Option Bool) α) :
    (ProbComp.eval ((prog.runState (latchOracle O bad)).run none)).map
        (fun x => (x.1, ((), x.2.isSome))) =
      ProbOracleComp.runWith (flaggedHandler O bad) prog ((), false) := by
  rw [ProbOracleComp.eval_runState]
  refine ProbOracleComp.runWith_map_state _ _ (fun opt => ((), opt.isSome)) (fun c opt => ?_)
    prog none
  cases opt with
  | none =>
    cases hb : bad c <;>
      simp [latchOracle, flaggedHandler, OracleComp.withBadFlag, hb, ProbComp.eval_pure, PMF.map]
  | some pair =>
    simp [latchOracle, flaggedHandler, OracleComp.withBadFlag, ProbComp.eval_pure, PMF.map]

private theorem latchOracle_invariant {α : Type}
    (O : CHKCiphertext VK Ct Sig → Option Bool) (bad : CHKCiphertext VK Ct Sig → Bool)
    (prog : ProbOracleComp (fun _ : CHKCiphertext VK Ct Sig => Option Bool) α)
    {a : α} {pair : Ct × Sig}
    (hmem : (a, some pair) ∈
      (ProbComp.eval ((prog.runState (latchOracle O bad)).run none)).support) :
    ∃ c, c.ct = pair.1 ∧ c.sig = pair.2 ∧ bad c = true := by
  rw [ProbOracleComp.eval_runState] at hmem
  have hinv := ProbOracleComp.runWith_invariant (fun c s => ProbComp.eval (latchOracle O bad c s))
    (fun opt => ∀ p, opt = some p → ∃ c, c.ct = p.1 ∧ c.sig = p.2 ∧ bad c = true)
    (fun c opt hopt r opt' hr => by
      simp only [latchOracle, ProbComp.eval_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hr
      intro p hp
      cases opt with
      | some q => exact hopt p (hr.2.symm.trans hp)
      | none =>
        cases hb : bad c
        · simp [hb, hp] at hr
        · simp only [hb, ↓reduceIte, hp, Option.some.injEq] at hr
          exact ⟨c, (congrArg Prod.fst hr.2).symm, (congrArg Prod.snd hr.2).symm, hb⟩)
    prog none (fun _ h => nomatch h) a (some pair) hmem
  exact hinv pair rfl

private theorem twoPhase_untilBad_le {α : Type}
    (p₁ p₂ : PMF (α × (Unit × Bool)))
    (hgood : ∀ a, p₁ (a, ((), false)) = p₂ (a, ((), false)))
    (hbad : p₁.toOuterMeasure {x | x.2.2 = true} = p₂.toOuterMeasure {x | x.2.2 = true})
    (cont₁ cont₂ err₂ : α → Game)
    (hcont : ∀ a, cont₁ a true ≤ cont₂ a true + err₂ a true) :
    (p₁.bind fun x => cont₁ x.1) true ≤
      (p₂.bind fun x => cont₂ x.1) true +
        (p₂.bind fun x => if x.2.2 then PMF.pure true else err₂ x.1) true := by
  have hbad_sum : (∑' x : α × (Unit × Bool), if x.2.2 = true then p₁ x else 0) =
      ∑' x : α × (Unit × Bool), if x.2.2 = true then p₂ x else 0 := by
    have hto (p : PMF (α × (Unit × Bool))) :
        (∑' x : α × (Unit × Bool), if x.2.2 = true then p x else 0) =
          p.toOuterMeasure {x | x.2.2 = true} := by
      rw [PMF.toOuterMeasure_apply]
      exact tsum_congr fun ⟨a, (), b⟩ => by cases b <;> simp
    rw [hto p₁, hto p₂, hbad]
  have hsplit : ∀ (f : α × (Unit × Bool) → ℝ≥0∞),
      (∑' x, f x) = (∑' x, if x.2.2 = true then f x else 0) +
        ∑' x, if x.2.2 = false then f x else 0 := fun f => by
    rw [← tsum_add]
    exact tsum_congr fun ⟨a, (), b⟩ => by cases b <;> simp
  simp only [PMF.bind_apply]
  rw [hsplit (fun x => p₁ x * cont₁ x.1 true)]
  have hT : (∑' x : α × (Unit × Bool), if x.2.2 = true then p₁ x * cont₁ x.1 true else 0) ≤
      ∑' x : α × (Unit × Bool), if x.2.2 = true then p₂ x else 0 := by
    rw [← hbad_sum]
    refine tsum_le_tsum fun x => ?_
    split_ifs
    · exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
    · exact le_rfl
  have hF : (∑' x : α × (Unit × Bool), if x.2.2 = false then p₁ x * cont₁ x.1 true else 0) ≤
      (∑' x : α × (Unit × Bool), p₂ x * cont₂ x.1 true) +
        ∑' x : α × (Unit × Bool), if x.2.2 = false then p₂ x * err₂ x.1 true else 0 := by
    rw [← tsum_add]
    refine tsum_le_tsum fun ⟨a, (), b⟩ => ?_
    cases b with
    | true => simp
    | false =>
      simp only [↓reduceIte, hgood a, ← mul_add]
      exact mul_le_mul_of_nonneg_left (hcont a) zero_le
  have hErr : (∑' x : α × (Unit × Bool), if x.2.2 = true then p₂ x else 0) +
        (∑' x : α × (Unit × Bool), if x.2.2 = false then p₂ x * err₂ x.1 true else 0) =
      ∑' x : α × (Unit × Bool), p₂ x * (if x.2.2 = true then PMF.pure true else err₂ x.1) true := by
    rw [← tsum_add]
    exact tsum_congr fun ⟨a, (), b⟩ => by cases b <;> simp
  calc _ ≤ (∑' x, if x.2.2 = true then p₂ x else 0) +
          ((∑' x, p₂ x * cont₂ x.1 true) +
            ∑' x, if x.2.2 = false then p₂ x * err₂ x.1 true else 0) := add_le_add hT hF
    _ = (∑' x, p₂ x * cont₂ x.1 true) +
          ((∑' x, if x.2.2 = true then p₂ x else 0) +
            ∑' x, if x.2.2 = false then p₂ x * err₂ x.1 true else 0) := by ac_rfl
    _ = _ := by rw [hErr]

private theorem twoPhase_untilBad {α : Type}
    (p₁ p₂ : PMF (α × (Unit × Bool)))
    (hgood : ∀ a, p₁ (a, ((), false)) = p₂ (a, ((), false)))
    (hbad : p₁.toOuterMeasure {x | x.2.2 = true} = p₂.toOuterMeasure {x | x.2.2 = true})
    (cont₁ cont₂ err₂ : α → Game)
    (hcont : ∀ a, cont₁ a true ≤ cont₂ a true + err₂ a true ∧
      cont₂ a true ≤ cont₁ a true + err₂ a true) :
    (p₁.bind fun x => cont₁ x.1) true ≤
      (p₂.bind fun x => cont₂ x.1) true +
        (p₂.bind fun x => if x.2.2 then PMF.pure true else err₂ x.1) true ∧
    (p₂.bind fun x => cont₂ x.1) true ≤
      (p₁.bind fun x => cont₁ x.1) true +
        (p₂.bind fun x => if x.2.2 then PMF.pure true else err₂ x.1) true := by
  have herr_eq : (p₁.bind fun x => if x.2.2 then PMF.pure true else err₂ x.1) true =
      (p₂.bind fun x => if x.2.2 then PMF.pure true else err₂ x.1) true := by
    have hsplit (p : PMF (α × (Unit × Bool))) :
        (p.bind fun x => if x.2.2 then PMF.pure true else err₂ x.1) true =
        p.toOuterMeasure {x | x.2.2 = true} +
          ∑' x : α × (Unit × Bool), if x.2.2 = false then p x * err₂ x.1 true else 0 := by
      rw [PMF.bind_apply, PMF.toOuterMeasure_apply, ← tsum_add]
      exact tsum_congr fun ⟨a, (), b⟩ => by cases b <;> simp
    rw [hsplit, hsplit, hbad]
    exact congrArg (_ + ·) (tsum_congr fun ⟨a, (), b⟩ => by cases b <;> simp [hgood a])
  exact ⟨twoPhase_untilBad_le p₁ p₂ hgood hbad cont₁ cont₂ err₂ fun a => (hcont a).1,
    (twoPhase_untilBad_le p₂ p₁ (fun a => (hgood a).symm) hbad.symm cont₂ cont₁ err₂
      fun a => (hcont a).2).trans_eq (congrArg (_ + ·) herr_eq)⟩

private theorem phase1_agree_of_not_bad [DecidableEq VK] (S : TagPKE PK SK Tag Ct)
    {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag)
    (vk : VK) (sk : SK) (pk : PK) (c' : CHKCiphertext VK Ct Sig)
    (h : isBadPhase1 OTS vk c' = false) :
    S.cca2Decrypt (OTS := OTS) encodeVK sk pk c' = simOracle S OTS encodeVK vk sk pk c' := by
  simp only [isBadPhase1, decide_eq_false_iff_not, not_and] at h
  unfold cca2Decrypt simOracle
  by_cases hvk : c'.vk = vk
  · have hv : OTS.verify vk c'.ct c'.sig = false := by
      cases hv' : OTS.verify vk c'.ct c'.sig
      · rfl
      · exact False.elim (h hvk hv')
    simp [hvk, hv]
  · simp [hvk]

private theorem phase2_agree_of_not_bad [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig} (encodeVK : VK → Tag)
    (sk : SK) (pk : PK) (c c' : CHKCiphertext VK Ct Sig)
    (h : isBadPhase2 OTS c c' = false) :
    (if c' = c then none else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c') =
      simOracle S OTS encodeVK c.vk sk pk c' := by
  simp only [isBadPhase2, decide_eq_false_iff_not, not_and, not_not] at h
  unfold cca2Decrypt simOracle
  by_cases h1 : c' = c
  · simp [h1]
  · by_cases h2 : c'.vk = c.vk
    · have hv : OTS.verify c.vk c'.ct c'.sig = false := by
        cases hv' : OTS.verify c.vk c'.ct c'.sig
        · rfl
        · exact False.elim (h1 (h h2 hv'))
      simp [h1, h2, hv]
    · simp [h1, h2]

private noncomputable def cca2Game1 [DecidableEq VK]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) : Experiment := do
  let (vk, skOts) ← OTS.keyGen
  let (pk, sk) ← S.keyGen
  let simO := fun c => pure (simOracle S OTS encodeVK vk sk pk c)
  let st1 ← (A.phase1 pk).run simO
  let μ ← ProbComp.uniform Bool
  let ct ← S.encrypt pk (encodeVK vk) μ
  let σ ← OTS.sign skOts ct
  let μ' ← (A.phase2 st1 ⟨vk, ct, σ⟩).run simO
  return (μ' == μ)

private noncomputable def cca2BadGame [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) : Game :=
  (ProbComp.eval OTS.keyGen).bind fun ⟨vk, skOts⟩ =>
  (ProbComp.eval S.keyGen).bind fun ⟨pk, sk⟩ =>
  let simO := simOracle S OTS encodeVK vk sk pk
  (ProbOracleComp.runWith (flaggedHandler simO (isBadPhase1 OTS vk)) (A.phase1 pk) ((), false)).bind
    fun ⟨st1, ⟨(), b1⟩⟩ =>
      if b1 then PMF.pure true
      else
        (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
        (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
        (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
          (ProbOracleComp.runWith (flaggedHandler simO (isBadPhase2 OTS ⟨vk, ct, σ⟩))
            (A.phase2 st1 ⟨vk, ct, σ⟩) ((), false)).map fun x => x.2.2

private theorem eval_cca2Game_comm [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    ProbComp.eval (S.cca2Game (OTS := OTS) encodeVK A) =
      (ProbComp.eval OTS.keyGen).bind fun ⟨vk, skOts⟩ =>
      (ProbComp.eval S.keyGen).bind fun ⟨pk, sk⟩ =>
      (ProbComp.eval ((A.phase1 pk).run fun c' =>
        pure (S.cca2Decrypt (OTS := OTS) encodeVK sk pk c'))).bind fun st1 =>
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
      (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
      (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
      (ProbComp.eval ((A.phase2 st1 ⟨vk, ct, σ⟩).run fun c' =>
        pure (if c' = ⟨vk, ct, σ⟩ then none
          else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c'))).bind fun μ' =>
      PMF.pure (μ' == μ) := by
  simp only [cca2Game, cca2Encrypt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  conv_lhs =>
    arg 2; ext k
    arg 2; ext st1
    rw [PMF.bind_comm (ProbComp.eval (ProbComp.uniform Bool)) (ProbComp.eval OTS.keyGen)]
  conv_lhs =>
    arg 2; ext k
    rw [PMF.bind_comm _ (ProbComp.eval OTS.keyGen)]
  rw [PMF.bind_comm (ProbComp.eval S.keyGen) (ProbComp.eval OTS.keyGen)]

private theorem phase2_untilBad [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig))
    (vk : VK) (skOts : OTSK) (pk : PK) (sk : SK) (st1 : A.St) :
    let simO := simOracle S OTS encodeVK vk sk pk
    let realP2 : Game :=
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
      (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
      (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
      (ProbComp.eval ((A.phase2 st1 ⟨vk, ct, σ⟩).run fun c' =>
        pure (if c' = ⟨vk, ct, σ⟩ then none
          else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c'))).bind fun μ' => PMF.pure (μ' == μ)
    let simP2 : Game :=
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
      (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
      (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
      (ProbComp.eval ((A.phase2 st1 ⟨vk, ct, σ⟩).run fun c' => pure (simO c'))).bind fun μ' =>
        PMF.pure (μ' == μ)
    let errP2 : Game :=
      (ProbComp.eval (ProbComp.uniform Bool)).bind fun μ =>
      (ProbComp.eval (S.encrypt pk (encodeVK vk) μ)).bind fun ct =>
      (ProbComp.eval (OTS.sign skOts ct)).bind fun σ =>
      (ProbOracleComp.runWith (flaggedHandler simO (isBadPhase2 OTS ⟨vk, ct, σ⟩))
        (A.phase2 st1 ⟨vk, ct, σ⟩) ((), false)).map fun x => x.2.2
    realP2 true ≤ simP2 true + errP2 true ∧ simP2 true ≤ realP2 true + errP2 true := by
  refine Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun μ =>
    Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun ct =>
    Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun σ => ?_
  let c : CHKCiphertext VK Ct Sig := ⟨vk, ct, σ⟩
  let realO := fun c' => if c' = c then none else S.cca2Decrypt (OTS := OTS) encodeVK sk pk c'
  let simO := simOracle S OTS encodeVK vk sk pk
  have h2 := flaggedHandler_identicalUntilBad realO simO (isBadPhase2 OTS c)
    (S.phase2_agree_of_not_bad encodeVK sk pk c)
  have hrun (O : CHKCiphertext VK Ct Sig → Option Bool) :
      (ProbComp.eval ((A.phase2 st1 c).run fun c' => pure (O c'))).bind
        (fun μ' => PMF.pure (μ' == μ)) =
      (ProbOracleComp.runWith (flaggedHandler O (isBadPhase2 OTS c)) (A.phase2 st1 c)
        ((), false)).bind fun x => PMF.pure (x.1 == μ) := by
    rw [← runWith_flaggedHandler_map_fst O (isBadPhase2 OTS c), PMF.bind_map]; rfl
  have hm : ((ProbOracleComp.runWith (flaggedHandler simO (isBadPhase2 OTS c)) (A.phase2 st1 c)
      ((), false)).map fun x => x.2.2) true =
      (ProbOracleComp.runWith (flaggedHandler simO (isBadPhase2 OTS c)) (A.phase2 st1 c)
        ((), false)).toOuterMeasure {x | OracleComp.FlagBad x.2} := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hrun realO, hrun simO, hm]
  exact ⟨h2.bad_eq (A.phase2 st1 c) ((), false) ▸ h2.bind_apply_le _ _ _ true,
    h2.symm.bind_apply_le _ _ _ true⟩

private theorem advantage_game_game1_le [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    Game.advantage (ProbComp.eval (S.cca2Game (OTS := OTS) encodeVK A))
        (ProbComp.eval (S.cca2Game1 (OTS := OTS) encodeVK A)) ≤
      Game.succProbability (S.cca2BadGame (OTS := OTS) encodeVK A) := by
  rw [S.eval_cca2Game_comm encodeVK A]
  simp only [cca2Game1, cca2BadGame, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Game.advantage_bind_le_succProbability_bind _ _ _ _ fun ⟨vk, skOts⟩ =>
    Game.bind_apply_le_add_bind_apply _ _ _ _ _ fun ⟨pk, sk⟩ => ?_
  dsimp only
  let real1 := fun c' => S.cca2Decrypt (OTS := OTS) encodeVK sk pk c'
  let simO := simOracle S OTS encodeVK vk sk pk
  have h1 := flaggedHandler_identicalUntilBad real1 simO (isBadPhase1 OTS vk)
    (S.phase1_agree_of_not_bad encodeVK vk sk pk)
  rw [← runWith_flaggedHandler_map_fst real1 (isBadPhase1 OTS vk),
    ← runWith_flaggedHandler_map_fst simO (isBadPhase1 OTS vk), PMF.bind_map, PMF.bind_map]
  exact twoPhase_untilBad _ _
    (fun a => h1.run_apply (A.phase1 pk) ((), false) a ((), false) (by simp [OracleComp.FlagBad]))
    (h1.bad_eq (A.phase1 pk) ((), false)) _ _ _
    (fun st1 => S.phase2_untilBad (OTS := OTS) encodeVK A vk skOts pk sk st1)

private theorem eval_cca2BadGame_eq_forger [DecidableEq VK] [DecidableEq Ct] [DecidableEq Sig]
    [Inhabited Sig] (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    S.cca2BadGame (OTS := OTS) encodeVK A =
      ProbComp.eval (OTS.oneTimeSufCmaExperiment (S.cca2ToForger (OTS := OTS) encodeVK A)) := by
  rw [Signature.Scheme.oneTimeSufCmaExperiment, eval_forgeExperiment_eq]
  simp only [cca2BadGame, cca2ToForger, ProbOracleComp.runLogWith, ProbOracleComp.runState_bind,
    ProbOracleComp.runState_sample, StateT.run_bind, StateT.run_lift, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨vk, skOts⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ _ => ?_
  dsimp only
  let simO := simOracle S OTS encodeVK vk sk pk
  rw [← eval_runState_latchOracle_map simO (isBadPhase1 OTS vk) (A.phase1 pk), PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨st1, hit1⟩ hhit1 => ?_
  cases hit1 with
  | some pair =>
    obtain ⟨c, hct, hsig, hbad⟩ :=
      latchOracle_invariant simO (isBadPhase1 OTS vk) (A.phase1 pk) hhit1
    simp only [isBadPhase1, decide_eq_true_eq] at hbad
    simp [Function.comp_def, Option.isSome, ProbOracleComp.runState_pure, StateT.run_pure,
      ProbComp.eval_pure, PMF.map, freshPair, ← hct, ← hsig, hbad.2]
  | none =>
    simp only [Function.comp_def, Option.isSome, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_query,
      StateT.run_bind, StateT.run_lift, ProbOracleComp.logOracle_run, Signer.oneTime_nil,
      Signer.ofSign_apply, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun μ _ =>
      PMF.bind_congr_on_support _ _ _ fun ct _ =>
      PMF.bind_congr_on_support _ _ _ fun σ _ => ?_
    let c : CHKCiphertext VK Ct Sig := ⟨vk, ct, σ⟩
    rw [← eval_runState_latchOracle_map simO (isBadPhase2 OTS c) (A.phase2 st1 c), PMF.map_comp]
    simp only [PMF.map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, hit2⟩ hhit2 => ?_
    cases hit2 with
    | some pair =>
      obtain ⟨c', hct', hsig', hbad⟩ :=
        latchOracle_invariant simO (isBadPhase2 OTS c) (A.phase2 st1 c) hhit2
      simp only [isBadPhase2, decide_eq_true_eq] at hbad
      obtain ⟨hvk, hv, hne⟩ := hbad
      have hpair : pair ≠ (ct, σ) := fun heq => hne (by
        cases c'
        cases pair
        simp only [Prod.mk.injEq] at heq
        simp only [c] at hvk hct' hsig' ⊢
        simp [hvk, hct', hsig', heq.1, heq.2])
      simp [c, Option.isSome, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
        freshPair, ← hct', ← hsig', hv, hpair]
    | none =>
      simp [Option.isSome, ProbOracleComp.runState_pure, StateT.run_pure, ProbComp.eval_pure,
        freshPair]

private theorem run_simTagOracle [DecidableEq Tag] [DecidableEq VK]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (henc : Function.Injective encodeVK)
    (vk : VK) (sk : SK) (pk : PK) (c : CHKCiphertext VK Ct Sig) :
    (if c.vk = vk then pure none
      else if OTS.verify c.vk c.ct c.sig then ProbOracleComp.query (encodeVK c.vk, c.ct)
      else pure none : ProbOracleComp (fun _ : Tag × Ct => Option Bool) (Option Bool)).run
        (fun q => pure (S.restrictedDec sk pk (encodeVK vk) q)) =
      pure (simOracle S OTS encodeVK vk sk pk c) := by
  unfold simOracle restrictedDec
  by_cases hvk : c.vk = vk
  · simp [hvk]
  · by_cases hv : OTS.verify c.vk c.ct c.sig = true
    · simp [hvk, hv, henc.eq_iff]
    · simp [hvk, hv]

private theorem eval_cca2Game1 [DecidableEq Tag] [DecidableEq VK]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (henc : Function.Injective encodeVK)
    (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    ProbComp.eval (S.cca2Game1 (OTS := OTS) encodeVK A) =
      ProbComp.eval (S.selTagGame (cca2ToSelTag (OTS := OTS) encodeVK A)) := by
  simp only [cca2Game1, selTagGame, cca2ToSelTag, ProbOracleComp.run_bind,
    ProbOracleComp.run_pure, ProbOracleComp.run_sample, ProbOracleComp.run_simulate,
    S.run_simTagOracle encodeVK henc, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
    PMF.pure_bind]

/-- Concrete intermediate step toward the Canetti–Halevi–Katz / Kiltz tag-based IND-CCA2 theorem
([CanettiHaleviKatz2004], Section 3.1, Theorem 1, EUROCRYPT 2004, LNCS 3027, pp. 207–222;
[Kiltz2006], Section 3, Theorem 1, TCC 2006, LNCS 3876, pp. 581–600; applied to lattice trapdoor
encryption in [MicciancioPeikert2012], Section 6.3, Theorem 6.3, IACR ePrint 2011/501); this is
not the full asymptotic cited theorem because `cca2ToSelTag` and `cca2ToForger` are concrete
uncertified reductions without `IsPPT` certificates (#5293, #13172). For any two-phase bit-CCA2
adversary `A` and injective tag encoding `encodeVK`, the CHK IND-CCA2 advantage is at most the
selective-tag CCA advantage of `cca2ToSelTag` plus the one-time strong forging probability of
`cca2ToForger`. -/
theorem cca2_of_selTag_and_strongOTS [DecidableEq Tag] [DecidableEq VK] [DecidableEq Ct]
    [DecidableEq Sig] [Inhabited Sig]
    (S : TagPKE PK SK Tag Ct) {OTS : Signature.Scheme VK OTSK Ct Sig}
    (encodeVK : VK → Tag) (henc : Function.Injective encodeVK)
    (A : BitCCA2Adversary PK (CHKCiphertext VK Ct Sig)) :
    S.cca2Advantage (OTS := OTS) encodeVK A ≤
      S.selTagAdvantage (cca2ToSelTag (OTS := OTS) encodeVK A) +
        (OTS.oneTimeSufCmaExperiment (S.cca2ToForger (OTS := OTS) encodeVK A)).succProbability := by
  have h1 := S.advantage_game_game1_le (OTS := OTS) encodeVK A
  rw [S.eval_cca2BadGame_eq_forger encodeVK A] at h1
  unfold cca2Advantage selTagAdvantage
  rw [← S.eval_cca2Game1 encodeVK henc]
  exact (Game.advantage_triangle _ (ProbComp.eval (S.cca2Game1 (OTS := OTS) encodeVK A)) _).trans
    ((add_le_add h1 le_rfl).trans_eq (add_comm _ _))

end TagPKE

end Cslib.Crypto.Protocols
