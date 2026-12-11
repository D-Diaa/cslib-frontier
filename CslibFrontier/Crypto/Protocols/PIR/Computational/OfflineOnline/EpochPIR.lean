/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.Core
public import CslibFrontier.Crypto.Protocols.PIR.Computational.OfflineOnline.WireCodec
public import CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.Security

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Ring

/-!
# Stateful `d`-Query EpochPIR Instantiation of `OfflineOnlineCPIR`

Instantiates the unified `OfflineOnlineCPIR` interface (tracked under `#12909`) with the stateful
bounded-epoch EpochPIR protocol [AkhavanMahdaviPatelSeoYeo2026EpochPIR] of
`CslibFrontier.Crypto.Protocols.PIR.Computational.EpochPIR.{Core,Security}`:

* **CRS**: uniform public SimplePIR matrix `A : Matrix (Fin d) (Fin d) (ZMod q)` (`d = 2 ^ m`).
* **Client setup upload** (once per epoch): the row-selector evaluation key `ek`, the
  coefficient-expansion keys `ksks`, and the packed secret ciphertext `ct_s`, serialized by the
  exact fixed-width codec `encodeEpochSetup` (`epochSetupUploadBits` bits).
* **Server preprocessing / DB hint**: the server decodes the setup upload, precomputes the hint
  table `H = D * A` and all homomorphic hint products `W b k`, and sends `hintWire = []`
  (**`HasHintBound 0`**: the database-dependent hint never leaves the server).
* **Online rounds** (`k = 0, …, d - 1`): the client sends the rotated-secret column query
  `c_k = A * (X^k s) + E[:, k] + Δ e_j` together with a `RowSelector` query
  (`epochUploadBits` bits), and the server answers with one `RowSelector` response
  (`epochDownloadBits` bits); both parties advance a shared epoch counter.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.RowSelectorWireCodec`,
  `cmuxRowSelectorWireCodec`: fixed-width row-selector wire codecs (`ekBits = 0`,
  `queryBits = (v + 1) * 4 * ℓ * d' * clog 2 Q`, `respBits = d' * (clog 2 qA + clog 2 qB)` for
  `cmuxRowSelector`).
* `Cslib.Crypto.Protocols.PIR.Computational.EpochPIRScheme`: parameters and pluggable samplers.
* `EpochPIRScheme.encodeEpochSetup`, `decodeEpochSetup`, `encodeEpochQuery`, `decodeEpochQuery`,
  `encodeEpochAnswer`, `decodeEpochAnswer`: exact round-tripping wire codecs.
* `EpochPIRScheme.toOfflineOnline`: the stateful EpochPIR `OfflineOnlineCPIR` protocol.
* `EpochPIRScheme.epochStrategy`, `EpochPIRScheme.epochDistinguisher`: canonical decoding of
  `OfflineOnlineCPIR` adversaries into EpochPIR adversaries.

## Main results

* `EpochPIRScheme.hasSetupUploadBound`, `hasHintBound`, `hasUploadBound`, `hasDownloadBound`,
  `totalComm_le`: exact wire bounds; the once-per-epoch setup upload amortizes over `d` queries.
* `EpochPIRScheme.isCorrectForOn`, `EpochPIRScheme.isCorrect`,
  `EpochPIRScheme.isCorrectFor_epoch`: exact multi-query correctness via
  `epochPIR_compose_correct` (per-database and global noise budgets).
* `EpochPIRScheme.multiQueryAdvantage_eq`: the `OfflineOnlineCPIR` multi-query advantage over
  one full epoch equals the `epochPIRRealView` advantage of the decoded adversary **exactly**.
* `EpochPIRScheme.adaptive_privacy_le`: zero-`d`-factor adaptive privacy bound
  `Row.oracleQueryAdv + 2 * ModuleLWE.advantage + circAdv_expand` inherited from
  `epochPIR_compose_adaptive_privacy_le`.

## Scope and modeling boundaries

* **Security model**: honest-but-curious server observing `(A, setupUploadWire, queryWires)`
  for one epoch of `d = 2 ^ m` adaptive queries; correctness holds for any number of queries
  (rotated secrets are reused cyclically), but privacy is only claimed for one epoch.
* **Pluggable samplers**: the secret, error, and key/ciphertext samplers are parameters;
  correctness assumes their support properties (`EpochPIRScheme.CorrectParams`), and privacy uses
  their exact laws (`ProbComp.eval`).
* **Original formalization**: wire codecs, packaging, and the exact adversary decoding are
  original; no internal theorem numbers from [AkhavanMahdaviPatelSeoYeo2026EpochPIR] are claimed.

## References

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *EpochPIR: Low Amortized Communication
  PIR at Near-Optimal Throughput*][AkhavanMahdaviPatelSeoYeo2026EpochPIR], Cryptology ePrint
  Archive, Paper 2026/3025, 2026.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CoeffExpansion Cslib.Probability
open scoped BigOperators _root_.Matrix NNReal

/-! ### 1. Row-Selector Wire Codecs -/

/-- Fixed-width wire codecs for the evaluation key, per-query message, and response of a pluggable
`RowSelector` (`ekBits = ek.bits`, `queryBits = query.bits`, `respBits = resp.bits`). -/
structure RowSelectorWireCodec {d' Q p B : ℕ} (Row : RowSelector d' Q p B) where
  /-- Evaluation-key codec (`encodeEK = ek.encode`, `decodeEK = ek.decode`). -/
  ek : FixedWireCodec Row.EvalKey
  /-- Row-query codec (`encodeQuery = query.encode`, `decodeQuery = query.decode`). -/
  query : FixedWireCodec Row.Query
  /-- Row-response codec (`encodeResp = resp.encode`, `decodeResp = resp.decode`). -/
  resp : FixedWireCodec Row.Resp

/-- Concrete wire codecs for `cmuxRowSelector`: empty evaluation key, `v + 1` RGSW ciphertexts per
query, and one asymmetric modulus-switched RLWE ciphertext per response. -/
@[expose] def cmuxRowSelectorWireCodec (m' v Q p bDec ℓ qA qB : ℕ) [NeZero Q] [NeZero qA]
    [NeZero qB] (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m'))) :
    RowSelectorWireCodec (cmuxRowSelector m' v Q p bDec ℓ qA qB zSamp eSamp) where
  ek := FixedWireCodec.unit
  query := ((FixedWireCodec.rgsw (2 ^ m') Q ℓ).pi v).prod (FixedWireCodec.rgsw (2 ^ m') Q ℓ)
  resp := FixedWireCodec.asymRLWECt (2 ^ m') qA qB

/-- Exact bit counts of `cmuxRowSelectorWireCodec`. -/
theorem cmuxRowSelectorWireCodec_bits (m' v Q p bDec ℓ qA qB : ℕ) [NeZero Q] [NeZero qA]
    [NeZero qB] (zSamp eSamp : ProbComp (Negacyclic ℤ (2 ^ m'))) :
    (cmuxRowSelectorWireCodec m' v Q p bDec ℓ qA qB zSamp eSamp).ek.bits = 0 ∧
      (cmuxRowSelectorWireCodec m' v Q p bDec ℓ qA qB zSamp eSamp).query.bits =
        (v + 1) * 4 * ℓ * 2 ^ m' * Nat.clog 2 Q ∧
      (cmuxRowSelectorWireCodec m' v Q p bDec ℓ qA qB zSamp eSamp).resp.bits =
        2 ^ m' * (Nat.clog 2 qA + Nat.clog 2 qB) := by
  refine ⟨rfl, ?_, FixedWireCodec.bits_asymRLWECt _ _ _⟩
  change (((FixedWireCodec.rgsw (2 ^ m') Q ℓ).pi v).prod
    (FixedWireCodec.rgsw (2 ^ m') Q ℓ)).bits = _
  simp only [FixedWireCodec.bits_prod, FixedWireCodec.bits_pi, FixedWireCodec.bits_rgsw]
  ring

/-- Zero-padded copy `s_pad ∈ Negacyclic (ZMod q') (2 ^ m')` of `s ∈ Negacyclic (ZMod q) (2 ^ m)`
(coefficient `i < 2 ^ m` is `(s.coeffs i).val mod q'`, higher coefficients are `0`). -/
@[expose] def epochPadSecret {q : ℕ} (m m' q' : ℕ) (s : Negacyclic (ZMod q) (2 ^ m)) :
    Negacyclic (ZMod q') (2 ^ m') :=
  Negacyclic.ofCoeffs fun i =>
    if h : i.val < 2 ^ m then ((s.coeffs ⟨i.val, h⟩).val : ZMod q') else 0

/-! ### 2. Parameters, Wire Codecs, and the `OfflineOnlineCPIR` Protocol -/

/-- Parameters and pluggable samplers of the stateful EpochPIR `OfflineOnlineCPIR` instantiation
over databases `Fin (2 ^ v) × Fin (2 ^ m') × Fin (2 ^ m) → ZMod p`. -/
structure EpochPIRScheme where
  /-- Epoch exponent `m` (`d = 2 ^ m` queries, columns, and LWE dimension). -/
  m : ℕ
  /-- Row-ring exponent `m'` (`d' = 2 ^ m'`). -/
  m' : ℕ
  /-- Block exponent `v` (`B = 2 ^ v` row blocks). -/
  v : ℕ
  /-- RLWE ciphertext modulus `Q`. -/
  Q : ℕ
  /-- SimplePIR column modulus `q`. -/
  q : ℕ
  /-- Hint rounding exponent `r` (`q' = q / 2 ^ r`). -/
  r : ℕ
  /-- Plaintext modulus `p`. -/
  p : ℕ
  /-- Gadget bit-width for key switching. -/
  bDec : ℕ
  /-- Gadget length for key switching. -/
  ℓ : ℕ
  /-- Coefficient-expansion compatibility `m ≤ m'`. -/
  hm : m ≤ m'
  /-- Pluggable row selector. -/
  Row : RowSelector (2 ^ m') Q p (2 ^ v)
  /-- Fixed-width wire codecs of the row selector. -/
  codec : RowSelectorWireCodec Row
  /-- Epoch secret sampler over `ZMod q`. -/
  secretSamp : ProbComp (Negacyclic (ZMod q) (2 ^ m))
  /-- Column error sampler: entry `E r k` is the row-`r` error of the `k`-th epoch query. -/
  errSamp : ProbComp (Fin (2 ^ m) → Fin (2 ^ m) → ZMod q)
  /-- Expansion-key and packed-secret ciphertext sampler under the row-selector RLWE secret. -/
  kskAndCtSamp : Negacyclic (ZMod Q) (2 ^ m') → Negacyclic (ZMod q) (2 ^ m) →
    ProbComp (ExpandKey m m' Q ℓ × Ciphertext (2 ^ m') Q)

namespace EpochPIRScheme

variable (S : EpochPIRScheme)

/-- Once-per-epoch client setup message `(ek, ksks, ct_s)`. -/
structure SetupMsg where
  /-- Row-selector evaluation key. -/
  ek : S.Row.EvalKey
  /-- Coefficient-expansion keys. -/
  ksks : ExpandKey S.m S.m' S.Q S.ℓ
  /-- Packed secret ciphertext. -/
  ctS : Ciphertext (2 ^ S.m') S.Q

/-- Client offline setup state: row-selector keys, epoch secret, and epoch column errors. -/
structure ClientSetup where
  /-- Row-selector secret key. -/
  sk : S.Row.SecretKey
  /-- Row-selector evaluation key. -/
  ek : S.Row.EvalKey
  /-- Epoch secret. -/
  secret : Negacyclic (ZMod S.q) (2 ^ S.m)
  /-- Epoch column errors (`err r k` for query `k`). -/
  err : Fin (2 ^ S.m) → Fin (2 ^ S.m) → ZMod S.q

/-- Client online state: setup state, public matrix, and epoch query counter. -/
structure ClientSt where
  /-- Offline setup state. -/
  setup : S.ClientSetup
  /-- Public SimplePIR matrix. -/
  crs : _root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q)
  /-- Number of queries issued so far. -/
  counter : ℕ

/-- Server state: evaluation key, precomputed hint products, and epoch query counter. -/
structure ServerSt where
  /-- Row-selector evaluation key. -/
  ek : S.Row.EvalKey
  /-- Precomputed homomorphic hint products `W b k`. -/
  hints : Fin (2 ^ S.v) → Fin (2 ^ S.m) → Ciphertext (2 ^ S.m') S.Q
  /-- Number of queries answered so far. -/
  counter : ℕ

/-- Plaintext scaling factor `Δ = ⌊q / p⌋` in `ZMod q`. -/
@[expose] def delta : ZMod S.q := ((S.q / S.p : ℕ) : ZMod S.q)

/-- Fixed-width codec for the once-per-epoch setup upload `(ek, ksks, ct_s)`. -/
@[expose] def setupCodec [NeZero S.Q] : FixedWireCodec S.SetupMsg :=
  (S.codec.ek.prod ((FixedWireCodec.expandKey S.m S.m' S.Q S.ℓ).prod
    (FixedWireCodec.ciphertext (2 ^ S.m') S.Q))).map
    ⟨fun ⟨ek, ksks, ctS⟩ => ⟨ek, ksks, ctS⟩, fun ⟨ek, ksks, ctS⟩ => (ek, ksks, ctS),
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩

/-- Fixed-width codec for one online query `(c_k, rq_k)`. -/
@[expose] def queryCodec [NeZero S.q] : FixedWireCodec ((Fin (2 ^ S.m) → ZMod S.q) × S.Row.Query) :=
  ((FixedWireCodec.zmod S.q).pi (2 ^ S.m)).prod S.codec.query

/-- Exact setup-upload encoder. -/
@[expose] def encodeEpochSetup [NeZero S.Q] (x : S.SetupMsg) : List Bool :=
  S.setupCodec.encode x

/-- Setup-upload decoder. -/
@[expose] def decodeEpochSetup [NeZero S.Q] (w : List Bool) : S.SetupMsg :=
  S.setupCodec.decode w

/-- Exact online query encoder. -/
@[expose] def encodeEpochQuery [NeZero S.q] (x : (Fin (2 ^ S.m) → ZMod S.q) × S.Row.Query) :
    List Bool :=
  S.queryCodec.encode x

/-- Online query decoder. -/
@[expose] def decodeEpochQuery [NeZero S.q] (w : List Bool) :
    (Fin (2 ^ S.m) → ZMod S.q) × S.Row.Query :=
  S.queryCodec.decode w

/-- Exact online answer encoder. -/
@[expose] def encodeEpochAnswer (x : S.Row.Resp) : List Bool := S.codec.resp.encode x

/-- Online answer decoder. -/
@[expose] def decodeEpochAnswer (w : List Bool) : S.Row.Resp := S.codec.resp.decode w

/-- Setup-upload bit length `ekBits + (m * ℓ + 1) * 2 * 2 ^ m' * clog 2 Q`. -/
@[expose] def epochSetupUploadBits : ℕ :=
  S.codec.ek.bits + (S.m * S.ℓ + 1) * 2 * 2 ^ S.m' * Nat.clog 2 S.Q

/-- Online upload bit length `2 ^ m * clog 2 q + queryBits`. -/
@[expose] def epochUploadBits : ℕ := 2 ^ S.m * Nat.clog 2 S.q + S.codec.query.bits

/-- Online download bit length `respBits`. -/
@[expose] def epochDownloadBits : ℕ := S.codec.resp.bits

@[simp] theorem decodeEpochSetup_encode [NeZero S.Q] (x : S.SetupMsg) :
    S.decodeEpochSetup (S.encodeEpochSetup x) = x := S.setupCodec.decode_encode x

@[simp] theorem decodeEpochQuery_encode [NeZero S.q]
    (x : (Fin (2 ^ S.m) → ZMod S.q) × S.Row.Query) :
    S.decodeEpochQuery (S.encodeEpochQuery x) = x := S.queryCodec.decode_encode x

@[simp] theorem decodeEpochAnswer_encode (x : S.Row.Resp) :
    S.decodeEpochAnswer (S.encodeEpochAnswer x) = x := S.codec.resp.decode_encode x

theorem length_encodeEpochSetup [NeZero S.Q] (x : S.SetupMsg) :
    (S.encodeEpochSetup x).length = S.epochSetupUploadBits := by
  rw [encodeEpochSetup, S.setupCodec.length_encode]
  simp only [setupCodec, FixedWireCodec.bits_map, FixedWireCodec.bits_prod,
    FixedWireCodec.bits_expandKey,
    FixedWireCodec.bits_ciphertext, epochSetupUploadBits]
  ring

theorem length_encodeEpochQuery [NeZero S.q] (x : (Fin (2 ^ S.m) → ZMod S.q) × S.Row.Query) :
    (S.encodeEpochQuery x).length = S.epochUploadBits := by
  rw [encodeEpochQuery, S.queryCodec.length_encode]
  simp only [queryCodec, FixedWireCodec.bits_prod, FixedWireCodec.bits_pi,
    FixedWireCodec.bits_zmod, epochUploadBits]

theorem length_encodeEpochAnswer (x : S.Row.Resp) :
    (S.encodeEpochAnswer x).length = S.epochDownloadBits :=
  S.codec.resp.length_encode x

/-- The `k`-th rotated-secret column query `A * (X^k s) + E[:, k] + Δ e_j`. -/
@[expose] def colQuery (A : _root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q))
    (s : Negacyclic (ZMod S.q) (2 ^ S.m)) (E : Fin (2 ^ S.m) → Fin (2 ^ S.m) → ZMod S.q)
    (k j : Fin (2 ^ S.m)) : Fin (2 ^ S.m) → ZMod S.q :=
  (fun r => (A *ᵥ epochSecret s k) r + E r k) + S.delta • Pi.single j 1

/-- SimplePIR hint table `H b i = D[b, i, :] * A` over `ZMod q`. -/
@[expose] def hintTable (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (A : _root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q)) :
    Fin (2 ^ S.v) → Fin (2 ^ S.m') → Fin (2 ^ S.m) → ZMod S.q :=
  fun b i => (fun t => ((D (b, i, t)).val : ZMod S.q)) ᵥ* A

/-- SimplePIR column answer `ans b i = D[b, i, :] ⬝ c`. -/
@[expose] def colAnswer (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (c : Fin (2 ^ S.m) → ZMod S.q) : Fin (2 ^ S.v) → Fin (2 ^ S.m') → ZMod S.q :=
  fun b i => (fun t => ((D (b, i, t)).val : ZMod S.q)) ⬝ᵥ c

/-- Server-precomputed homomorphic hint products `W b k`. -/
@[expose] def serverHints (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (A : _root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q))
    (ksks : ExpandKey S.m S.m' S.Q S.ℓ) (ct_s : Ciphertext (2 ^ S.m') S.Q) :
    Fin (2 ^ S.v) → Fin (2 ^ S.m) → Ciphertext (2 ^ S.m') S.Q :=
  fun b k => hintProduct (pow_ne_zero S.m (by decide)) (expand S.hm S.bDec ksks ct_s)
    (roundHint S.r S.q (S.hintTable D A)) b k

/-- Epoch slot `k mod 2 ^ m` of the shared query counter `k`. -/
@[expose] def epochIdx (k : ℕ) : Fin (2 ^ S.m) := ⟨k % 2 ^ S.m, Nat.mod_lt _ (Nat.two_pow_pos S.m)⟩

/-- **Stateful EpochPIR `OfflineOnlineCPIR` protocol**: once-per-epoch setup upload of
`(ek, ksks, ct_s)`, zero offline hint (the server keeps `H` and `W`), and one rotated-secret column
query plus one `RowSelector` query per online round, with client and server epoch counters. -/
@[expose] noncomputable def toOfflineOnline [NeZero S.Q] [NeZero S.q] :
    OfflineOnlineCPIR (Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m)) (ZMod S.p) where
  CRS _ := _root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q)
  ClientSetupState _ := S.ClientSetup
  ServerState _ := S.ServerSt
  ClientState _ := S.ClientSt
  QueryState _ := Unit
  sampleCRS _ := ProbComp.uniform (_root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q))
  clientSetup _ _ := do
    let ske ← S.Row.keyGen
    let s ← S.secretSamp
    let kc ← S.kskAndCtSamp (S.Row.rlweSecret ske.1) s
    let E ← S.errSamp
    return (⟨ske.1, ske.2, s, E⟩, S.encodeEpochSetup ⟨ske.2, kc.1, kc.2⟩)
  serverPreprocess _ D A setupWire :=
    pure (⟨(S.decodeEpochSetup setupWire).ek, S.serverHints D A (S.decodeEpochSetup setupWire).ksks
      (S.decodeEpochSetup setupWire).ctS, 0⟩, [])
  clientInit _ cst0 A _ := ⟨cst0, A, 0⟩
  query _ cst idx := do
    let rq ← S.Row.query cst.setup.sk cst.setup.ek ((Equiv.prodAssoc _ _ _).symm idx).1
    return (⟨cst.setup, cst.crs, cst.counter + 1⟩, (), S.encodeEpochQuery
      (S.colQuery cst.crs cst.setup.secret cst.setup.err (S.epochIdx cst.counter)
        ((Equiv.prodAssoc _ _ _).symm idx).2, rq))
  answer _ D sst qWord :=
    (⟨sst.ek, sst.hints, sst.counter + 1⟩, S.encodeEpochAnswer (S.Row.select sst.ek
      (S.decodeEpochQuery qWord).2 fun b => colSelect
        (roundAns S.r S.q (S.colAnswer D (S.decodeEpochQuery qWord).1) b)
        (sst.hints b (S.epochIdx sst.counter))))
  reconstruct _ idx cst _ aWord :=
    S.Row.decode cst.setup.sk ((Equiv.prodAssoc _ _ _).symm idx).1 (S.decodeEpochAnswer aWord)

variable [NeZero S.Q] [NeZero S.q]

private theorem clientSetup_eq (κ : ℕ) (A : S.toOfflineOnline.CRS κ) :
    S.toOfflineOnline.clientSetup κ A = (do
      let ske ← S.Row.keyGen
      let s ← S.secretSamp
      let kc ← S.kskAndCtSamp (S.Row.rlweSecret ske.1) s
      let E ← S.errSamp
      return (⟨ske.1, ske.2, s, E⟩, S.encodeEpochSetup ⟨ske.2, kc.1, kc.2⟩)) := rfl

/-! ### 3. Concrete Wire Communication Bounds -/

/-- The setup upload has exactly `epochSetupUploadBits` bits. -/
theorem hasSetupUploadBound :
    S.toOfflineOnline.HasSetupUploadBound (fun _ => S.epochSetupUploadBits) := by
  intro κ crs cst0 setupWire _ hsetup
  rw [clientSetup_eq] at hsetup
  supp_cases hsetup with ⟨ske, _, s, _, kc, _, E, _, rfl, rfl⟩
  exact (S.length_encodeEpochSetup _).le

/-- `toOfflineOnline` sends `0` offline hint bits (`H` and `W` stay on the server). -/
theorem hasHintBound : S.toOfflineOnline.HasHintBound 0 := by
  intro κ D crs cst0 setupWire sst0 hintWire _ _ hhint
  simp only [toOfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hhint
  simp [(Prod.mk.inj (Set.mem_singleton_iff.mp hhint)).2]

private theorem wireBounds (Q : ℕ) :
    S.toOfflineOnline.HasUploadBound Q (fun _ => S.epochUploadBits) ∧
      S.toOfflineOnline.HasDownloadBound Q (fun _ => S.epochDownloadBits) := by
  have htrace : ∀ κ D (is : Fin Q → Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m))
      (tr : ExecutionTrace S.toOfflineOnline κ Q),
      tr ∈ (ProbComp.eval (S.toOfflineOnline.runTrace κ D Q is)).support →
      ∀ k : Fin Q, (tr.queryWires k).length ≤ S.epochUploadBits ∧
        (tr.answerWires k).length ≤ S.epochDownloadBits := by
    intro κ D is tr htr
    simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
    supp_cases htr with ⟨A, _, r1, _, r2, _, st, hst, rfl⟩
    have hb := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_wireBounds
      (B_up := S.epochUploadBits) (B_down := S.epochDownloadBits)
      (fun _ _ _ _ _ _ _ qW hq => by
        simp only [toOfflineOnline] at hq
        supp_cases hq with ⟨rq, _, rfl, rfl, rfl⟩
        exact ⟨(S.length_encodeEpochQuery _).le, (S.length_encodeEpochAnswer _).le⟩)
      Q le_rfl st hst
    exact fun k => ⟨hb.1 k, hb.2 k⟩
  exact ⟨fun κ D is tr htr k => (htrace κ D is tr htr k).1,
    fun κ D is tr htr k => (htrace κ D is tr htr k).2⟩

/-- Every online query wire has exactly `epochUploadBits` bits (for any number of queries `Q`, in
particular `Q = 2 ^ m`). -/
theorem hasUploadBound (Q : ℕ) :
    S.toOfflineOnline.HasUploadBound Q (fun _ => S.epochUploadBits) := (S.wireBounds Q).1

/-- Every online answer wire has exactly `epochDownloadBits` bits. -/
theorem hasDownloadBound (Q : ℕ) :
    S.toOfflineOnline.HasDownloadBound Q (fun _ => S.epochDownloadBits) := (S.wireBounds Q).2

/-- **Amortized epoch communication**: a full epoch of `2 ^ m` queries costs at most
`epochSetupUploadBits + 2 ^ m * (epochUploadBits + epochDownloadBits)` bits, so the once-per-epoch
setup upload contributes only `epochSetupUploadBits / 2 ^ m` bits per query. -/
theorem totalComm_le (κ : ℕ) (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (is : Fin (2 ^ S.m) → Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m))
    (tr : ExecutionTrace S.toOfflineOnline κ (2 ^ S.m))
    (htr : tr ∈ (ProbComp.eval (S.toOfflineOnline.runTrace κ D (2 ^ S.m) is)).support) :
    tr.totalComm ≤
      S.epochSetupUploadBits + 2 ^ S.m * (S.epochUploadBits + S.epochDownloadBits) := by
  simpa using OfflineOnlineCPIR.totalComm_le_of_bounds S.hasSetupUploadBound S.hasHintBound
    (S.hasUploadBound (2 ^ S.m)) (S.hasDownloadBound (2 ^ S.m)) κ D is tr htr

/-! ### 4. Exact Multi-Query Correctness -/

omit [NeZero S.Q] [NeZero S.q] in
/-- Sampler-support and noise-budget hypotheses for correctness of `toOfflineOnline`, matching the
hypotheses of `epochPIR_compose_correct` (with worst-case `‖s‖₁ ≤ 2 ^ m * B_s`). -/
structure CorrectParams (B_s B_ksk B_0 B_De B_in : ℕ) : Prop where
  /-- Odd ciphertext modulus `Q`. -/
  Q_odd : Odd S.Q
  /-- Gadget covers `Q`. -/
  Q_dec : S.Q ≤ 2 ^ (S.ℓ * S.bDec)
  /-- `2 ^ r ∣ q`. -/
  r_dvd : 2 ^ S.r ∣ S.q
  /-- `2 ≤ p`. -/
  p_two : 2 ≤ S.p
  /-- `p ∣ q / 2 ^ r`. -/
  p_dvd : S.p ∣ S.q / 2 ^ S.r
  /-- `Q mod q' < p`. -/
  Q_rem : S.Q % (S.q / 2 ^ S.r) < S.p
  /-- Secret coefficients fit below `q'`. -/
  s_lt : B_s < S.q / 2 ^ S.r
  /-- Row-selector noise tolerance. -/
  row : S.Row.CorrectWithNoiseBound B_in
  /-- Supported secrets have coefficient representatives at most `B_s`. -/
  secret : ∀ s ∈ (ProbComp.eval S.secretSamp).support, ∀ j, (s.coeffs j).val ≤ B_s
  /-- Supported expansion keys are valid and `ct_s` encrypts the padded secret. -/
  ksk : ∀ z s, ∀ x ∈ (ProbComp.eval (S.kskAndCtSamp z s)).support,
    IsExpandKey S.hm S.bDec z x.1 B_ksk ∧ ∃ e_0 : Negacyclic ℤ (2 ^ S.m'),
      x.2.phase z = queryScale (S.q / 2 ^ S.r) S.Q S.m •
        castPoly (q := S.Q) (BFV.plainLift (epochPadSecret S.m S.m' (S.q / 2 ^ S.r) s)) +
          castPoly e_0 ∧ ∀ i, |e_0.coeffs i| ≤ B_0
  /-- Hint-rounding budget. -/
  eta_le : hintRoundingNoiseBound S.r B_De (2 ^ S.m * B_s) ≤ (S.q / 2 ^ S.r) / S.p
  /-- Column-selector noise fits the row-selector tolerance. -/
  noise_le : colSelectNoiseBound (S.q / 2 ^ S.r) S.Q
    (hintRoundingNoiseBound S.r B_De (2 ^ S.m * B_s))
    (hintProductNoiseBound (2 ^ S.m) (2 ^ S.m') (S.q / 2 ^ S.r) S.Q B_s
      (2 ^ S.m * B_0 + (2 ^ S.m - 1) * (S.ℓ * 2 ^ S.m' * (2 ^ S.bDec - 1) * B_ksk))) ≤ B_in

omit [NeZero S.Q] [NeZero S.q] in
private theorem colAnswer_colQuery (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (A : _root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q))
    (s : Negacyclic (ZMod S.q) (2 ^ S.m)) (E : Fin (2 ^ S.m) → Fin (2 ^ S.m) → ZMod S.q)
    (k j : Fin (2 ^ S.m)) :
    S.colAnswer D (S.colQuery A s E k j) = fun b i =>
      S.hintTable D A b i ⬝ᵥ epochSecret s k +
        ∑ t : Fin (2 ^ S.m), ((D (b, i, t)).val : ZMod S.q) * E t k +
        ((S.q / S.p : ℕ) : ZMod S.q) * ((D (b, i, j)).val : ZMod S.q) := by
  funext b i
  change (fun t => ((D (b, i, t)).val : ZMod S.q)) ⬝ᵥ
    (A *ᵥ epochSecret s k + (fun r => E r k) + S.delta • Pi.single j 1) = _
  rw [dotProduct_add, dotProduct_add, Matrix.dotProduct_mulVec, dotProduct_smul, dotProduct_single,
    smul_eq_mul, mul_one]
  rfl

omit [NeZero S.Q] [NeZero S.q] in
private theorem hintRoundingNoiseBound_mono (r B_De : ℕ) {a b : ℕ} (h : a ≤ b) :
    hintRoundingNoiseBound r B_De a ≤ hintRoundingNoiseBound r B_De b := by
  unfold hintRoundingNoiseBound
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

omit [NeZero S.Q] [NeZero S.q] in
private theorem colSelectNoiseBound_mono (q' Q B_W : ℕ) {a b : ℕ} (h : a ≤ b) :
    colSelectNoiseBound q' Q a B_W ≤ colSelectNoiseBound q' Q b B_W := by
  unfold colSelectNoiseBound
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) _

/-- One supported online round reconstructs `D idx` (via `epochPIR_compose_correct`). -/
private theorem step_correct {B_s B_ksk B_0 B_De B_in : ℕ}
    (hS : S.CorrectParams B_s B_ksk B_0 B_De B_in)
    (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (sk : S.Row.SecretKey) (ek : S.Row.EvalKey)
    (hsk : (sk, ek) ∈ (ProbComp.eval S.Row.keyGen).support)
    (s : Negacyclic (ZMod S.q) (2 ^ S.m)) (hs : s ∈ (ProbComp.eval S.secretSamp).support)
    (ksks : ExpandKey S.m S.m' S.Q S.ℓ) (ct_s : Ciphertext (2 ^ S.m') S.Q)
    (hkc : (ksks, ct_s) ∈ (ProbComp.eval (S.kskAndCtSamp (S.Row.rlweSecret sk) s)).support)
    (E : Fin (2 ^ S.m) → Fin (2 ^ S.m) → ZMod S.q)
    (hDe : ∀ (k : Fin (2 ^ S.m)) b i,
      |∑ t : Fin (2 ^ S.m), ((D (b, i, t)).val : ℤ) * (E t k).valMinAbs| ≤ B_De)
    (A : _root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q)) (k : Fin (2 ^ S.m))
    (bl : Fin (2 ^ S.v) × Fin (2 ^ S.m')) (j : Fin (2 ^ S.m)) (rq : S.Row.Query)
    (hrq : rq ∈ (ProbComp.eval (S.Row.query sk ek bl)).support) :
    S.Row.decode sk bl (S.Row.select ek rq fun b => colSelect
      (roundAns S.r S.q (S.colAnswer D (S.colQuery A s E k j)) b)
      (S.serverHints D A ksks ct_s b k)) = D (bl.1, bl.2, j) := by
  have : NeZero S.p := ⟨by have := hS.p_two; omega⟩
  have : NeZero (S.q / 2 ^ S.r) := ⟨by have := hS.s_lt; omega⟩
  obtain ⟨hksk, e_0, hct, he0⟩ := hS.ksk _ s _ hkc
  let s_int : Negacyclic ℤ (2 ^ S.m) := Negacyclic.ofCoeffs fun j => ((s.coeffs j).val : ℤ)
  have hs_cast : castPoly (q := S.q) s_int = s := by
    ext j; simp [s_int]
  have hs_bd : ∀ j, |s_int.coeffs j| ≤ B_s := fun j => by
    simp only [s_int, Nat.abs_cast]
    exact_mod_cast hS.secret s hs j
  have hl1 : ∑ t : Fin (2 ^ S.m), (s_int.coeffs t).natAbs ≤ 2 ^ S.m * B_s := by
    calc ∑ t : Fin (2 ^ S.m), (s_int.coeffs t).natAbs ≤ ∑ _t : Fin (2 ^ S.m), B_s :=
          Finset.sum_le_sum fun t _ => hS.secret s hs t
      _ = 2 ^ S.m * B_s := by simp
  have hmatch : ∀ j : Fin (2 ^ S.m),
      ((castPoly (q := S.Q) (BFV.plainLift (epochPadSecret S.m S.m' (S.q / 2 ^ S.r) s))).coeffs
        (Fin.castLE (Nat.pow_le_pow_right (by decide) S.hm) j) : ZMod S.Q) =
        (s_int.coeffs j : ZMod S.Q) := fun j => by
    have hlt : (s.coeffs j).val < S.q / 2 ^ S.r := lt_of_le_of_lt (hS.secret s hs j) hS.s_lt
    simp only [coeffs_mapPoly, Int.coe_castRingHom, BFV.coeffs_plainLift, epochPadSecret,
      Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt, s_int]
  have hcor := epochPIR_compose_correct S.hm hS.Q_odd hS.Q_dec hS.r_dvd hS.p_two hS.p_dvd hS.Q_rem
    S.Row hS.row sk ek hsk s_int hs_bd (epochPadSecret S.m S.m' (S.q / 2 ^ S.r) s)
    (fun i hi => by simp [epochPadSecret, Nat.not_lt.mpr hi]) hmatch ksks hksk ct_s e_0 hct he0
    (fun b i t => D (b, i, t)) (S.hintTable D A) k bl.1 bl.2 j
    (fun t => (E t k).valMinAbs) (hDe k)
    ((hintRoundingNoiseBound_mono _ _ hl1).trans hS.eta_le)
    ((colSelectNoiseBound_mono _ _ _ (hintRoundingNoiseBound_mono _ _ hl1)).trans hS.noise_le)
    rq hrq
  rw [S.colAnswer_colQuery, ← hs_cast]
  simpa only [ZMod.coe_valMinAbs, serverHints, Prod.mk.eta] using hcor

/-- **Per-database multi-query correctness**: under `CorrectParams` and a per-database row-error
budget `B_De`, every supported `Q`-query execution reconstructs every queried entry exactly. -/
theorem isCorrectForOn {B_s B_ksk B_0 B_De B_in : ℕ} (hS : S.CorrectParams B_s B_ksk B_0 B_De B_in)
    (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (hDe : ∀ E ∈ (ProbComp.eval S.errSamp).support, ∀ (k : Fin (2 ^ S.m)) b i,
      |∑ t : Fin (2 ^ S.m), ((D (b, i, t)).val : ℤ) * (E t k).valMinAbs| ≤ B_De) (Q : ℕ) :
    S.toOfflineOnline.IsCorrectForOn D Q := by
  intro κ is
  rw [OfflineOnlineCPIR.runQueries, ProbComp.eval_map]
  refine Cslib.Probability.PMF.map_eq_pure_iff.mpr fun tr htr => ?_
  simp only [OfflineOnlineCPIR.runTrace, OfflineOnlineCPIR.runAdaptiveTrace] at htr
  supp_cases htr with ⟨A, _, r1, hr1, r2, hr2, st, hst, rfl⟩
  rw [clientSetup_eq] at hr1
  supp_cases hr1 with ⟨ske, hske, s, hs, kc, hkc, E, hE, rfl⟩
  simp only [toOfflineOnline, ProbComp.eval_pure, PMF.support_pure] at hr2
  rcases Set.mem_singleton_iff.mp hr2 with rfl
  have hinv := OfflineOnlineCPIR.mem_support_runAdaptiveLoop_invariant
    (P := S.toOfflineOnline)
    (Inv := fun k cst sst => cst = ⟨⟨ske.1, ske.2, s, E⟩, A, k⟩ ∧
      sst = ⟨ske.2, S.serverHints D A kc.1 kc.2, k⟩)
    ⟨rfl, congrArg (fun x : S.SetupMsg => (⟨x.ek, S.serverHints D A x.ksks x.ctS, 0⟩ : S.ServerSt))
      (S.decodeEpochSetup_encode _)⟩
    (fun k hk cst sst qs ⟨hcst, hsst⟩ cst' qst qW hq => by
      rcases hcst with rfl
      rcases hsst with rfl
      simp only [toOfflineOnline] at hq
      supp_cases hq with ⟨rq, hrq, rfl, rfl, rfl⟩
      dsimp only [toOfflineOnline]
      refine ⟨⟨rfl, rfl⟩, ?_⟩
      rw [decodeEpochAnswer_encode, decodeEpochQuery_encode]
      exact S.step_correct hS D ske.1 ske.2 hske s hs kc.1 kc.2 hkc E (hDe E hE) A _ _ _ rq hrq)
    _ le_rfl st hst
  funext k
  simpa [AdaptiveQueryStrategy.ofStatic] using hinv.2 k

omit [NeZero S.Q] [NeZero S.q] in
private theorem abs_sum_val_mul_le {n p B_e : ℕ} [NeZero p] (x : Fin n → ZMod p) (e : Fin n → ℤ)
    (he : ∀ t, |e t| ≤ B_e) : |∑ t, ((x t).val : ℤ) * e t| ≤ (n * (p - 1) * B_e : ℕ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ t, |((x t).val : ℤ) * e t| ≤ ((p - 1 : ℕ) : ℤ) * B_e := fun t => by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast Nat.le_sub_one_of_lt (ZMod.val_lt (x t))) (he t)
      (abs_nonneg _) (Int.natCast_nonneg _)
  refine (Finset.sum_le_sum fun t _ => hterm t).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Global unbounded-query correctness** under the worst-case row-error budget
`B_De = 2 ^ m * (p - 1) * B_e` for column errors bounded by `B_e`. -/
theorem isCorrect {B_s B_ksk B_0 B_e B_in : ℕ}
    (hS : S.CorrectParams B_s B_ksk B_0 (2 ^ S.m * (S.p - 1) * B_e) B_in)
    (hE : ∀ E ∈ (ProbComp.eval S.errSamp).support, ∀ t k, |(E t k).valMinAbs| ≤ B_e) :
    S.toOfflineOnline.IsCorrect := by
  have : NeZero S.p := ⟨by have := hS.p_two; omega⟩
  intro Q κ D is
  exact S.isCorrectForOn hS D (fun E hEm k b i =>
    abs_sum_val_mul_le (fun t => D (b, i, t)) (fun t => (E t k).valMinAbs)
      fun t => hE E hEm t k) Q κ is

/-- **Full-epoch correctness** `IsCorrectFor (2 ^ m)`. -/
theorem isCorrectFor_epoch {B_s B_ksk B_0 B_e B_in : ℕ}
    (hS : S.CorrectParams B_s B_ksk B_0 (2 ^ S.m * (S.p - 1) * B_e) B_in)
    (hE : ∀ E ∈ (ProbComp.eval S.errSamp).support, ∀ t k, |(E t k).valMinAbs| ≤ B_e) :
    S.toOfflineOnline.IsCorrectFor (2 ^ S.m) :=
  S.isCorrect hS hE (2 ^ S.m)

/-! ### 5. Exact Adversary Decoding and Zero-`d`-Factor Adaptive Privacy -/

/-- Canonical decoding of an `OfflineOnlineCPIR` adaptive strategy into an
`EpochPIRAdaptiveStrategy`: re-encode the public context and prior queries as wires. -/
@[expose] def epochStrategy {κ : ℕ} (strat : AdaptiveQueryStrategy S.toOfflineOnline κ (2 ^ S.m)) :
    EpochPIRAdaptiveStrategy (2 ^ S.m') S.Q S.p S.q (2 ^ S.m) (2 ^ S.m) (2 ^ S.v) S.Row
      S.m S.m' S.ℓ where
  choose k := fun ⟨ek, ksks, ctS, A⟩ pref => (Equiv.prodAssoc _ _ _).symm
    (strat.choose k A (S.encodeEpochSetup ⟨ek, ksks, ctS⟩) (fun i => S.encodeEpochQuery (pref i)))

/-- Canonical lift of an `OfflineOnlineCPIR` server-view distinguisher to an EpochPIR
distinguisher. -/
@[expose] def epochDistinguisher {κ : ℕ}
    (Adv : S.toOfflineOnline.CRS κ × List Bool × (Fin (2 ^ S.m) → List Bool) → ProbComp Bool) :
    S.Row.EvalKey → ExpandKey S.m S.m' S.Q S.ℓ → Ciphertext (2 ^ S.m') S.Q →
      _root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q) →
      (Fin (2 ^ S.m) → (Fin (2 ^ S.m) → ZMod S.q) × S.Row.Query) → ProbComp Bool :=
  fun ek ksks ct_s A tr =>
    Adv (A, S.encodeEpochSetup ⟨ek, ksks, ct_s⟩, fun k => S.encodeEpochQuery (tr k))

private theorem eval_runQueryLoop {κ : ℕ}
    (strat : AdaptiveQueryStrategy S.toOfflineOnline κ (2 ^ S.m))
    (sk : S.Row.SecretKey) (ek : S.Row.EvalKey) (s : Negacyclic (ZMod S.q) (2 ^ S.m))
    (E : Fin (2 ^ S.m) → Fin (2 ^ S.m) → ZMod S.q) (ksks : ExpandKey S.m S.m' S.Q S.ℓ)
    (ct_s : Ciphertext (2 ^ S.m') S.Q) (A : S.toOfflineOnline.CRS κ) :
    ∀ (t : ℕ) (ht : t ≤ 2 ^ S.m),
      ProbComp.eval (S.toOfflineOnline.runQueryLoop κ A (S.encodeEpochSetup ⟨ek, ksks, ct_s⟩)
          (S.toOfflineOnline.clientInit κ
            (⟨sk, ek, s, E⟩ : S.toOfflineOnline.ClientSetupState κ) A []) strat t ht) =
        (ProbComp.eval (adaptivePrefixLoop S.delta
          (fun k (_ : Unit) _ pref => ((S.epochStrategy strat).choose k (ek, ksks, ct_s, A) pref).2)
          (fun k (_ : Unit) _ pref =>
            S.Row.query sk ek ((S.epochStrategy strat).choose k (ek, ksks, ct_s, A) pref).1)
          A () t ht (fun j r => (A *ᵥ epochSecret s (Fin.castLE ht j)) r +
            E r (Fin.castLE ht j)))).map
          (fun tr => ((⟨⟨sk, ek, s, E⟩, A, t⟩, fun i => S.encodeEpochQuery (tr i)) :
            S.toOfflineOnline.ClientState κ × (Fin t → List Bool)))
  | 0, _ => by
    simp only [OfflineOnlineCPIR.runQueryLoop, adaptivePrefixLoop, pmf_norm]
    exact congrArg PMF.pure (Prod.ext rfl (funext fun i => i.elim0))
  | t + 1, ht => by
    have ih := eval_runQueryLoop strat sk ek s E ksks ct_s A t (Nat.le_of_succ_le ht)
    have hidx : S.epochIdx t = Fin.castLE ht (Fin.last t) := Fin.ext (Nat.mod_eq_of_lt ht)
    simp only [OfflineOnlineCPIR.runQueryLoop, adaptivePrefixLoop, pmf_norm, ih]
    refine congrArg (PMF.bind _) (funext fun pref => ?_)
    simp only [toOfflineOnline, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun rq => congrArg PMF.pure ?_)
    refine Prod.ext rfl (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, colQuery, epochStrategy, hidx, Equiv.prodAssoc_symm_apply]
    · simp only [Fin.snoc_castSucc]

/-- **Exact shared-distribution identity**: the `OfflineOnlineCPIR` server view of one full epoch,
fed to `Adv`, is exactly the real EpochPIR experiment `epochPIRRealView` against the decoded
strategy and distinguisher. -/
theorem eval_multiQueryServerView_bind {κ : ℕ}
    (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (strat : AdaptiveQueryStrategy S.toOfflineOnline κ (2 ^ S.m))
    (Adv : S.toOfflineOnline.CRS κ × List Bool × (Fin (2 ^ S.m) → List Bool) → ProbComp Bool) :
    (ProbComp.eval (S.toOfflineOnline.multiQueryServerView κ D (2 ^ S.m) strat)).bind
        (fun v => ProbComp.eval (Adv v)) =
      epochPIRRealView S.Row S.kskAndCtSamp (ProbComp.eval S.secretSamp)
        (ProbComp.eval S.errSamp) S.delta (S.epochStrategy strat) (S.epochDistinguisher Adv) := by
  have h1 : ProbComp.eval (S.toOfflineOnline.sampleCRS κ) =
      PMF.uniformOfFintype (_root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q)) :=
    ProbComp.eval_uniform (_root_.Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) (ZMod S.q))
  have h2 : ∀ A, ProbComp.eval (S.toOfflineOnline.clientSetup κ A) =
      (ProbComp.eval S.Row.keyGen).bind fun ske => (ProbComp.eval S.secretSamp).bind fun s =>
        (ProbComp.eval (S.kskAndCtSamp (S.Row.rlweSecret ske.1) s)).bind fun kc =>
          (ProbComp.eval S.errSamp).bind fun E =>
            PMF.pure ((⟨ske.1, ske.2, s, E⟩, S.encodeEpochSetup ⟨ske.2, kc.1, kc.2⟩) :
              S.toOfflineOnline.ClientSetupState κ × List Bool) := fun A => by
    rw [clientSetup_eq]
    simp only [pmf_norm]
  have h3 : ∀ A w, ProbComp.eval (S.toOfflineOnline.serverPreprocess κ D A w) =
      PMF.pure ((⟨(S.decodeEpochSetup w).ek, S.serverHints D A (S.decodeEpochSetup w).ksks
        (S.decodeEpochSetup w).ctS, 0⟩, []) : S.toOfflineOnline.ServerState κ × List Bool) :=
    fun _ _ => ProbComp.eval_pure _
  rw [OfflineOnlineCPIR.eval_multiQueryServerView]
  simp only [pmf_norm, h1, h2, h3, eval_runQueryLoop, Fin.castLE_refl]
  unfold epochPIRRealView expandCircWithRowGame
  simp only [↓reduceIte, epochDistinguisher, pmf_norm]
  pmf_swap

/-- **Exact advantage identity (`multiQueryAdvantage` = `epochPIRRealView` advantage)** over one
full epoch of `2 ^ m` adaptive queries. -/
theorem multiQueryAdvantage_eq {κ : ℕ}
    (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (strat₀ strat₁ : AdaptiveQueryStrategy S.toOfflineOnline κ (2 ^ S.m))
    (Adv : S.toOfflineOnline.CRS κ × List Bool × (Fin (2 ^ S.m) → List Bool) → ProbComp Bool) :
    S.toOfflineOnline.multiQueryAdvantage κ D (2 ^ S.m) strat₀ strat₁ Adv =
      Game.advantage
        (epochPIRRealView S.Row S.kskAndCtSamp (ProbComp.eval S.secretSamp)
          (ProbComp.eval S.errSamp) S.delta (S.epochStrategy strat₀) (S.epochDistinguisher Adv))
        (epochPIRRealView S.Row S.kskAndCtSamp (ProbComp.eval S.secretSamp)
          (ProbComp.eval S.errSamp) S.delta (S.epochStrategy strat₁)
          (S.epochDistinguisher Adv)) := by
  unfold OfflineOnlineCPIR.multiQueryAdvantage
  rw [S.eval_multiQueryServerView_bind, S.eval_multiQueryServerView_bind]

/-- **Zero-`d`-factor adaptive epoch privacy**: for `negacyclicRev`-invariant secrets, the
multi-query advantage of any adaptive strategy pair over one full epoch is at most
`Row.oracleQueryAdv + 2 * ModuleLWE.advantage + circAdv_expand`, with no factor `d` loss. -/
theorem adaptive_privacy_le (hrev : NegacyclicRevInvariant (ProbComp.eval S.secretSamp)) {κ : ℕ}
    (D : Fin (2 ^ S.v) × Fin (2 ^ S.m') × Fin (2 ^ S.m) → ZMod S.p)
    (strat₀ strat₁ : AdaptiveQueryStrategy S.toOfflineOnline κ (2 ^ S.m))
    (Adv : S.toOfflineOnline.CRS κ × List Bool × (Fin (2 ^ S.m) → List Bool) → ProbComp Bool) :
    let circAdv_expand :=
      Game.advantage
        (expandCircWithRowGame S.Row S.kskAndCtSamp (ProbComp.eval S.secretSamp)
          (ProbComp.eval S.errSamp) S.delta true (S.epochStrategy strat₀)
          (S.epochDistinguisher Adv))
        (expandCircWithRowGame S.Row S.kskAndCtSamp (ProbComp.eval S.secretSamp)
          (ProbComp.eval S.errSamp) S.delta false (S.epochStrategy strat₀)
          (S.epochDistinguisher Adv)) +
      Game.advantage
        (expandCircWithRowGame S.Row S.kskAndCtSamp (ProbComp.eval S.secretSamp)
          (ProbComp.eval S.errSamp) S.delta false (S.epochStrategy strat₁)
          (S.epochDistinguisher Adv))
        (expandCircWithRowGame S.Row S.kskAndCtSamp (ProbComp.eval S.secretSamp)
          (ProbComp.eval S.errSamp) S.delta true (S.epochStrategy strat₁)
          (S.epochDistinguisher Adv))
    ∃ D_lwe : _root_.Matrix (Fin (2 ^ S.m)) (Fin 1) (Fin (2 ^ S.m) → ZMod S.q) →
        (Fin (2 ^ S.m) → Fin (2 ^ S.m) → ZMod S.q) → ProbComp Bool,
      ∃ D_row : S.Row.EvalKey → EpochPIRPubCtx S.m S.m' S.Q (2 ^ S.m) (2 ^ S.m) S.q S.ℓ →
          (Fin (2 ^ S.m) → S.Row.Query) → ProbComp Bool,
        ∃ chooseRow₀ chooseRow₁ : (k : Fin (2 ^ S.m)) → S.Row.EvalKey →
            EpochPIRPubCtx S.m S.m' S.Q (2 ^ S.m) (2 ^ S.m) S.q S.ℓ → (Fin k.val → S.Row.Query) →
            Fin (2 ^ S.v) × Fin (2 ^ S.m'),
          S.toOfflineOnline.multiQueryAdvantage κ D (2 ^ S.m) strat₀ strat₁ Adv ≤
            S.Row.oracleQueryAdv (epochPIRPubDist S.m S.m' S.Q (2 ^ S.m) (2 ^ S.m) S.q S.ℓ)
                EpochPIRPubCtx.cols chooseRow₀ chooseRow₁ D_row +
              2 * ModuleLWE.advantage ((ProbComp.eval S.secretSamp).map fun s _ => s.coeffs)
                (ProbComp.eval S.errSamp) D_lwe +
              circAdv_expand := by
  intro circAdv_expand
  rw [S.multiQueryAdvantage_eq]
  exact epochPIR_compose_adaptive_privacy_le S.Row S.kskAndCtSamp hrev (ProbComp.eval S.errSamp)
    S.delta (S.epochStrategy strat₀) (S.epochStrategy strat₁) (S.epochDistinguisher Adv)

end EpochPIRScheme

end Cslib.Crypto.Protocols.PIR.Computational
