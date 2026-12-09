/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.OPRF.FIPR.PSIAsymptotic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-Level PPT Receiver Security for OPRF-Based PSI from `F.DDH` Alone

Constructs an `IsOraclePPT` word adversary (`psiWordAdversary`) for arbitrary polynomial-time word
inputs `xw` and uniform strict-PPT word distinguishers `Dw`, discharging `OraclePSITestMatch` in
`negligible_oprfPSI_hybrid_of_DDH_of_oracle` (`PSIAsymptotic.lean`) so OPRF-hybrid receiver privacy
follows from `F.DDH setup` with no unproved oracle-PPT or PRF-advantage hypotheses:

1. **Structured word view (`PSIWords`, `encPSIWords`, `psiReceiverWords`)**: documented record
   capturing the receiver inputs, OPRF evaluations, sorted deduplicated tags, sender set size, and
   sorted deduplicated intersection words, with an injective `enc_structure` bit encoding and
   injective view map `psiReceiverWords_injective`.
2. **Word adversary and test match (`psiWordsOf`, `psiQueryAll`, `psiWordAdversary`,
   `oraclePSITestMatch_psiWordAdversary`)**: queries `F.naorReingoldWordOracle d fn` on receiver
   and sender words (bounded by `psiEncodeBound F (F.encDesc d)` from
   `PrimeOrderGroupFamily.exists_length_encode_le`), reconstructs `PSIWords` via
   sorting/deduplication/filtering, and matches `D n d` on `oprfPSIReceiverJoint`.
3. **Uniform PPT certificate & DDH security (`isOraclePPT_psiWordAdversary`,
   `negligible_oprfPSI_hybrid_of_DDH`)**: certifies `psiWordAdversary` under `IsOraclePPT encBool`,
   yielding asymptotic receiver privacy of `oprfPSIProtocol` from `F.DDH setup` alone.

## Scope and modeling boundaries

* **Word-level receiver privacy (`I = {1}`).** Combined with
  `negligible_oprfPSI_hybrid_of_DDH_of_oracle` for `I ≠ {1}` (`PSIAsymptotic.lean`), this
  establishes full 4-coalition asymptotic security of `oprfPSIProtocol` in `batchOPRFWorld` from
  `F.DDH setup` alone (ideal uniform `NRUnitKey` sampling tracked under #5293).
* **No unverified internal PDF locators.** Background references cite already-registered
  bibliography keys without claiming internal section/theorem numbers.

## Main definitions

* `Cslib.Crypto.Protocols.OPRF.FIPR.PSIWords`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.encPSIWords`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.encPSIWordInputs`: structured receiver view/output word
  record and framed bit encodings.
* `Cslib.Crypto.Protocols.OPRF.FIPR.canonWords`: lexicographically sorted, duplicate-free word
  listing.
* `Cslib.Crypto.Protocols.OPRF.FIPR.PSIReceiverView`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.psiReceiverWords`: lossless encoding of the receiver coalition
  view and outputs.
* `Cslib.Crypto.Protocols.OPRF.FIPR.psiWordInput`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.psiWordDistinguisher`: decoded PSI inputs and induced
  receiver distinguisher.
* `Cslib.Crypto.Protocols.OPRF.FIPR.psiWordsOf`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.psiQueryAll`,
  `Cslib.Crypto.Protocols.OPRF.FIPR.psiWordAdversary`: word-oracle adversary simulating the
  receiver view.

## Main results

* `Cslib.Crypto.Protocols.OPRF.FIPR.psiReceiverWords_injective`: injectivity of `psiReceiverWords`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.oraclePSITestMatch_psiWordAdversary`: exact distributional
  match with the OPRF-PSI receiver test.
* `Cslib.Crypto.Protocols.OPRF.FIPR.isOraclePPT_psiWordAdversary`: `IsOraclePPT encBool`
  certificate for `psiWordAdversary`.
* `Cslib.Crypto.Protocols.OPRF.FIPR.negligible_oprfPSI_hybrid_of_DDH`: asymptotic OPRF-hybrid
  receiver privacy from `F.DDH setup` alone for word-level PPT inputs and distinguishers.

## References

* [M. J. Freedman, Y. Ishai, B. Pinkas, and O. Reingold, *Keyword Search and Oblivious
  Pseudorandom Functions*][FreedmanIshaiPinkasReingold2005], TCC 2005, LNCS 3378, Springer, 2005,
  pp. 303–324.
* [M. Naor and O. Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*][NaorReingold2004], Journal of the ACM 51(2), 2004, pp. 231–262.
-/

public section

namespace Cslib.Crypto.Protocols.OPRF.FIPR

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.MPC Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

section Family

variable (F : PrimeOrderGroupFamily)

/-! ### Canonical word listings -/

/-- Lexicographically sorted, duplicate-free listing of a list of words. -/
@[expose] def canonWords (l : List (List Bool)) : List (List Bool) :=
  (l.eraseDupsBy fun a b => decide (a = b)).insertionSort (· ≤ ·)

/-- `canonWords l` is the sorted listing of the finite set of entries of `l`. -/
theorem canonWords_eq_sort (l : List (List Bool)) : canonWords l = l.toFinset.sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (Finset.pairwise_sort _ _)
    ((List.perm_insertionSort _ _).trans ((List.perm_ext_iff_of_nodup
      (List.nodup_eraseDupsBy_eq l) (Finset.sort_nodup _ _)).2 fun a => ?_))
  simp [List.mem_eraseDupsBy_eq, Finset.mem_sort]

private theorem ofFn_getD_eq_map {β : Type} {k : ℕ} (l : List (List Bool)) (hl : l.length = k)
    (g : List Bool → β) : List.ofFn (fun j : Fin k => g (l.getD j [])) = l.map g := by
  subst hl
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getD_eq_getElem?_getD]

private theorem map_fst_filter_zip_map (l t : List (List Bool)) (e : List Bool → List Bool) :
    ((l.zip (l.map e)).filter fun p => decide (p.2 ∈ t)).map Prod.fst =
      l.filter fun a => decide (e a ∈ t) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : e a ∈ t <;> simp [h, ih]

private theorem length_eraseDupsBy_eq_card (l : List (List Bool)) :
    (l.eraseDupsBy fun a b => decide (a = b)).length = l.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_eraseDupsBy_eq l)]
  congr 1; ext a; simp [List.mem_eraseDupsBy_eq]

private theorem singletonView_apply_self {m : ℕ} {spec : MultiOracleSpec}
    {sc : Schedule m spec} {In Coins : Fin m → Type} {i : Fin m}
    (v : PartyView In Coins sc i) : singletonView v ⟨i, Finset.mem_singleton_self i⟩ = v := rfl

private theorem ofList_injOn {m : ℕ} (l : List (List Bool)) (hl : ∀ a ∈ l, a.length = m) :
    Set.InjOn (BitString.ofList m) (l.toFinset : Set (List Bool)) := fun a ha b hb hab => by
  simp only [Finset.mem_coe, List.mem_toFinset] at ha hb
  rw [← BitString.ofFn_ofList (hl a ha), ← BitString.ofFn_ofList (hl b hb), hab]

/-! ### Word encoding of the receiver view -/

/-- Word-encoded receiver view and outputs of `oprfPSIProtocol`. -/
structure PSIWords where
  /-- Receiver input words. -/
  receiverWords : List (List Bool)
  /-- Encoded OPRF evaluations on the receiver words. -/
  evalWords : List (List Bool)
  /-- Lexicographically sorted, duplicate-free encoded sender tags. -/
  tagWords : List (List Bool)
  /-- Sender set cardinality reported in the transcript message. -/
  senderSize : ℕ
  /-- Lexicographically sorted, duplicate-free receiver intersection output words. -/
  outputWords : List (List Bool)
  /-- Sender set cardinality reported in the receiver's output. -/
  outputSize : ℕ
  deriving DecidableEq

/-- Framed bit encoding of the pair `(senderWords, receiverWords)` of word-list inputs. -/
abbrev encPSIWordInputs : (List (List Bool) × List (List Bool)) ↪ List Bool :=
  encProd (encList encBits) (encList encBits)

/-- Framed bit encoding of `PSIWords`. -/
enc_structure encPSIWords : PSIWords where
  receiverWords : (encList encBits),
  evalWords : (encList encBits),
  tagWords : (encList encBits),
  senderSize : encUnary,
  outputWords : (encList encBits),
  outputSize : encUnary

/-- Receiver-coalition view and output tuple of `oprfPSIProtocol` over the group of `d`. -/
@[expose, reducible] def PSIReceiverView (d : F.Desc) (L mY : ℕ) : Type :=
  ((i : ({1} : Finset (Fin 2))) → PartyView (PSIIn (BitString L) mY)
    (oprfPSICoins (NRUnitKey (F.order d) L))
    (oprfPSISchedule mY (NRUnitKey (F.order d) L) (BitString L) (F.Carrier d)) i) ×
  ((i : Fin 2) → PSIOut (BitString L) i)

/-- Oracle evaluations received by the PSI receiver in round 1. -/
abbrev psiRecvOracle {K X G : Type} {mY : ℕ}
    (v : PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1) : Fin mY → G :=
  v.received.1 1 rfl

/-- Round-2 sender message component received by the PSI receiver. -/
abbrev psiRecvMsg {K X G : Type} {mY : ℕ}
    (v : PartyView (PSIIn X mY) (oprfPSICoins K) (oprfPSISchedule mY K X G) 1) :=
  v.received.2.1

/-- **Lossless word encoding of the receiver view** (`psiReceiverWords_injective`): receiver words,
encoded OPRF evaluations, sorted encoded tag set with size, and sorted output set with size. -/
@[expose] def psiReceiverWords (d : F.Desc) {L mY : ℕ} (r : PSIReceiverView F d L mY) :
    PSIWords :=
  let v := r.1 ⟨1, Finset.mem_singleton_self 1⟩
  let msg := psiRecvMsg v rfl
  let out := r.2 1
  { receiverWords := List.ofFn fun j => List.ofFn (v.input j)
    evalWords := List.ofFn fun j => F.encode d (psiRecvOracle v j)
    tagWords := (msg.1.image (F.encode d)).sort (· ≤ ·)
    senderSize := msg.2
    outputWords := (out.1.image List.ofFn).sort (· ≤ ·)
    outputSize := out.2 }

/-- The receiver-view word encoding `psiReceiverWords` is injective. -/
theorem psiReceiverWords_injective (d : F.Desc) (L mY : ℕ) :
    Function.Injective (psiReceiverWords F d (L := L) (mY := mY)) := by
  intro r r' h
  have h1 : (fun j => List.ofFn ((r.1 ⟨1, Finset.mem_singleton_self 1⟩).input j)) =
      (fun j => List.ofFn ((r'.1 ⟨1, Finset.mem_singleton_self 1⟩).input j)) :=
    List.ofFn_injective (congrArg PSIWords.receiverWords h)
  have h2 : (fun j => F.encode d ((r.1 ⟨1, Finset.mem_singleton_self 1⟩).received.1 1 rfl j)) =
      (fun j => F.encode d ((r'.1 ⟨1, Finset.mem_singleton_self 1⟩).received.1 1 rfl j)) :=
    List.ofFn_injective (congrArg PSIWords.evalWords h)
  have h3 := congrArg PSIWords.tagWords h
  have h4 := congrArg PSIWords.senderSize h
  have h5 := congrArg PSIWords.outputWords h
  have h6 := congrArg PSIWords.outputSize h
  have hsort {α : Type} [DecidableEq α] {e : α → List Bool} (he : Function.Injective e)
      {s t : Finset α} (hst : (s.image e).sort (· ≤ ·) = (t.image e).sort (· ≤ ·)) : s = t := by
    have := congrArg List.toFinset hst
    rw [Finset.sort_toFinset, Finset.sort_toFinset] at this
    exact Finset.image_injective he this
  have hv : r.1 ⟨1, Finset.mem_singleton_self 1⟩ = r'.1 ⟨1, Finset.mem_singleton_self 1⟩ := by
    apply PartyView.ext
    · funext j; exact List.ofFn_injective (congrFun h1 j)
    · rfl
    · refine Prod.ext (Round.received_oracle_ext fun s hs => ?_)
        (Prod.ext (Round.received_message_ext fun hr => ?_) rfl)
      · obtain rfl : s = 1 := hs
        funext j; exact F.encode_injective d (congrFun h2 j)
      · exact Prod.ext (hsort (F.encode_injective d) h3) h4
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · obtain ⟨i, hi⟩ := i
    obtain rfl := Finset.mem_singleton.mp hi
    exact hv
  · fin_cases i
    · rfl
    · exact Prod.ext (hsort List.ofFn_injective h5) h6

/-! ### Word-level inputs, distinguisher, and oracle adversary -/

variable (L mY : ℕ → ℕ) (xw : ℕ → List Bool → List (List Bool) × List (List Bool))

/-- Typed PSI inputs decoded from the word inputs `xw n (F.encDesc d)`: the sender set is the
finset of decoded sender words, and receiver slot `j` decodes the `j`-th receiver word. -/
@[expose] def psiWordInput (n : ℕ) (d : F.Desc) : (i : Fin 2) → PSIIn (BitString (L n)) (mY n) i
  | ⟨0, _⟩ => ((xw n (F.encDesc d)).1.map (BitString.ofList (L n))).toFinset
  | ⟨1, _⟩ => fun j => BitString.ofList (L n) ((xw n (F.encDesc d)).2.getD j [])

/-- Typed receiver distinguisher running a word distinguisher `Dw` on the security parameter, the
encoded group description, and the receiver-view words. -/
@[expose] def psiWordDistinguisher (Dw : ℕ × List Bool × PSIWords → ProbComp Bool) (n : ℕ)
    (d : F.Desc) :
    ((i : ({1} : Finset (Fin 2))) →
      PartyView (PSIIn (BitString (L n)) (mY n))
        (oprfPSICoins (NRUnitKey (F.order d) (L n)))
        (oprfPSISchedule (mY n) (NRUnitKey (F.order d) (L n))
          (BitString (L n)) (F.Carrier d)) i) ×
    ((i : Fin 2) → PSIOut (BitString (L n)) i) → ProbComp Bool :=
  fun r => Dw (n, F.encDesc d, psiReceiverWords F d r)

/-- Receiver-view words computed from word inputs `xs`, receiver evaluation words `ev`, and sender
tag words `tg`. -/
@[expose] def psiWordsOf (xs : List (List Bool) × List (List Bool))
    (ev tg : List (List Bool)) : PSIWords :=
  let nX := (xs.1.eraseDupsBy fun a b => decide (a = b)).length
  { receiverWords := xs.2
    evalWords := ev
    tagWords := canonWords tg
    senderSize := nX
    outputWords := canonWords (((xs.2.zip ev).filter fun p => decide (p.2 ∈ tg)).map Prod.fst)
    outputSize := nX }

/-- Polynomial bound on the encoding length of group elements from
`PrimeOrderGroupFamily.exists_length_encode_le`. -/
noncomputable def psiEncodeBound (w : List Bool) : ℕ :=
  F.exists_length_encode_le.choose *
    (w.length + 1) ^ F.exists_length_encode_le.choose_spec.choose

/-- One oracle round on a list of words, keeping `psiEncodeBound F w` bits of each reply. -/
@[expose] noncomputable def psiQueryAll (w : List Bool) (l : List (List Bool)) :
    WordOracleComp Unit (List (List Bool)) :=
  l.mapM fun a => List.take (psiEncodeBound F w) <$>
    ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), a)

/-- **Word-level oracle adversary.** On `(n, w)`, queries the word oracle on receiver and sender
words of `xw n w`, builds the receiver-view words with `psiWordsOf`, and runs `Dw`. -/
@[expose] noncomputable def psiWordAdversary (Dw : ℕ × List Bool × PSIWords → ProbComp Bool) :
    OracleDistinguisher := fun n w => do
  let ev ← psiQueryAll F w (xw n w).2
  let tg ← psiQueryAll F w (xw n w).1
  ProbOracleComp.sample (Dw (n, w, psiWordsOf (xw n w) ev tg))

/-- Against `F.naorReingoldWordOracle d fn`, querying words of declared width `m` returns the
encoded evaluations of `fn` in full. -/
theorem interpret_psiQueryAll (d : F.Desc) {m : ℕ} (fn : BitString m → F.Carrier d)
    (l : List (List Bool)) (hl : ∀ a ∈ l, a.length = m) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun request =>
        PMF.pure (F.naorReingoldWordOracle d fn request.2)) (psiQueryAll F (F.encDesc d) l) =
      PMF.pure (l.map fun a => F.encode d (fn (BitString.ofList m a))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hb := List.take_of_length_le
      (F.exists_length_encode_le.choose_spec.choose_spec d (fn (BitString.ofList m a)))
    simp only [psiQueryAll, List.mapM_cons, OracleComp.interpret_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, PrimeOrderGroupFamily.naorReingoldWordOracle,
      hl a List.mem_cons_self, ↓reduceIte] at ih ⊢
    rw [ih fun b hb => hl b (List.mem_cons_of_mem _ hb)]
    simp [psiEncodeBound, hb]

/-- **The word adversary computes the PSI receiver test.** If every input word of
`xw n (F.encDesc d)` has length `L n` and there are exactly `mY n` receiver words, then
`psiWordAdversary F xw Dw` run against `F.naorReingoldWordOracle d fn` has the exact distribution
of `psiWordDistinguisher F L mY Dw n d` on `oprfPSIReceiverJoint`. -/
theorem oraclePSITestMatch_psiWordAdversary (Dw : ℕ × List Bool × PSIWords → ProbComp Bool)
    (hlen : ∀ n d, ∀ a ∈ (xw n (F.encDesc d)).1 ++ (xw n (F.encDesc d)).2, a.length = L n)
    (hrecv : ∀ n d, (xw n (F.encDesc d)).2.length = mY n) :
    OraclePSITestMatch F L mY (psiWordInput F L mY xw) (psiWordDistinguisher F L mY Dw)
      (psiWordAdversary F xw Dw) := by
  intro n d fn
  have h1 : ∀ a ∈ (xw n (F.encDesc d)).1, a.length = L n :=
    fun a ha => hlen n d a (List.mem_append_left _ ha)
  have h2 : ∀ a ∈ (xw n (F.encDesc d)).2, a.length = L n :=
    fun a ha => hlen n d a (List.mem_append_right _ ha)
  simp only [psiWordAdversary, OracleComp.interpret_bind]
  rw [interpret_psiQueryAll F d fn _ h2, interpret_psiQueryAll F d fn _ h1]
  simp only [Probability.PMF.monad_bind_eq_bind, PMF.pure_bind]
  rw [ProbOracleComp.interpret_sample, ← OracleComp.evalWith_eq_interpret]
  simp only [psiWordDistinguisher]
  refine congrArg (fun z => ProbComp.eval (Dw (n, F.encDesc d, z))) ?_
  set xs := xw n (F.encDesc d) with hxs
  set e : List Bool → List Bool := fun a => F.encode d (fn (BitString.ofList (L n) a)) with he
  have hys : List.ofFn (fun j : Fin (mY n) => List.ofFn (psiWordInput F L mY xw n d 1 j)) =
      xs.2 := by
    refine (ofFn_getD_eq_map xs.2 (hrecv n d)
      (fun a => List.ofFn (BitString.ofList (L n) a))).trans ?_
    exact (List.map_congr_left fun a ha => BitString.ofFn_ofList (h2 a ha)).trans (List.map_id _)
  have hcard : (xs.1.eraseDupsBy fun a b => decide (a = b)).length =
      (psiWordInput F L mY xw n d 0).card := by
    simp only [length_eraseDupsBy_eq_card, psiWordInput, List.toFinset_map]
    exact (Finset.card_image_of_injOn (ofList_injOn _ h1)).symm
  simp only [psiReceiverWords, psiWordsOf, PSIWords.mk.injEq, oprfPSIReceiverJoint,
    singletonView_apply_self, psiRecvOracle, psiRecvMsg, oprfPSIReceived, Round.deliverMessage,
    Round.deliverOracle, oprfPSIOutputs, oprfPSIReceiverOut]
  refine ⟨hys.symm, ?_, ?_, hcard, ?_, hcard⟩
  · exact (ofFn_getD_eq_map _ (hrecv n d) e).symm
  · rw [canonWords_eq_sort]
    congr 1
    simp only [psiWordInput, List.toFinset_map, Finset.image_image, Function.comp_def]
    rfl
  · rw [canonWords_eq_sort, map_fst_filter_zip_map]
    congr 1
    ext a
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_image,
      List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ha, b, hb, hbe⟩
      rw [← hys, List.mem_ofFn] at ha
      obtain ⟨j, rfl⟩ := ha
      refine ⟨_, ⟨j, ⟨BitString.ofList (L n) b, ?_, ?_⟩, rfl⟩, rfl⟩
      · simp only [psiWordInput, List.mem_toFinset, List.mem_map]
        exact ⟨b, hb, rfl⟩
      · have := F.encode_injective d hbe
        simpa only [BitString.ofList_ofFn] using this
    · rintro ⟨_, ⟨j, ⟨c, hc, hcj⟩, rfl⟩, rfl⟩
      refine ⟨hys ▸ List.mem_ofFn.2 ⟨j, rfl⟩, ?_⟩
      simp only [psiWordInput, List.mem_toFinset, List.mem_map] at hc
      obtain ⟨b, hb, rfl⟩ := hc
      refine ⟨b, hb, ?_⟩
      change F.encode d (fn _) = F.encode d (fn _)
      rw [BitString.ofList_ofFn, hcj]

/-! ### Polynomial-time certificates -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-- `canonWords` of a polynomial-time list of words is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_canonWords {l : γ → List (List Bool)}
    (hl : ComputableInPolyTime l enc (encList encBits)) :
    ComputableInPolyTime (fun z => canonWords (l z)) enc (encList encBits) :=
  ComputableInPolyTime.insertionSortWithInput (r := fun _ a b => a ≤ b)
    (ComputableInPolyTime.eraseDupsByWithInput hl (by realize_ppt))
    (ComputableInPolyTime.bits_lex_le.comp
      ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _)))

/-- `psiWordsOf` of polynomial-time arguments is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_psiWordsOf {xs : γ → List (List Bool) × List (List Bool)}
    {ev tg : γ → List (List Bool)}
    (hxs : ComputableInPolyTime xs enc encPSIWordInputs)
    (hev : ComputableInPolyTime ev enc (encList encBits))
    (htg : ComputableInPolyTime tg enc (encList encBits)) :
    ComputableInPolyTime (fun z => psiWordsOf (xs z) (ev z) (tg z)) enc encPSIWords := by
  realize_ppt [psiWordsOf]

end PolyTime

/-- The encoding-length bound `psiEncodeBound F` is computable in unary in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_psiEncodeBound :
    ComputableInPolyTime (psiEncodeBound F) encBits encUnary := by
  realize_ppt [psiEncodeBound]

/-- **`psiWordAdversary` is uniform oracle PPT** whenever the word inputs `xw` are polynomial-time
computable and the word distinguisher `Dw` is uniform strict PPT. -/
theorem isOraclePPT_psiWordAdversary (Dw : ℕ × List Bool × PSIWords → ProbComp Bool)
    (hxw : ComputableInPolyTime (fun p : ℕ × List Bool => xw p.1 p.2) (encProd encUnary encBits)
      encPSIWordInputs)
    (hDw : IsPPTOn (encProd encUnary (encProd encBits encPSIWords)) encBool Dw) :
    IsOraclePPT encBool (psiWordAdversary F xw Dw) := by
  have hlim : ComputableInPolyTime (fun p : ℕ × List Bool => psiEncodeBound F p.2)
      (encProd encUnary encBits) encUnary := by realize_ppt
  have hq1 : IsOraclePPTOn (Operation := Unit) (encProd encUnary encBits) (encList encBits)
      (fun p => psiQueryAll F p.2 (xw p.1 p.2).2) :=
    IsOraclePPTOn.mapM_query_take () (by realize_ppt) hlim
  have hq2 : IsOraclePPTOn (Operation := Unit) (encProd (encProd encUnary encBits)
      (encList encBits)) (encList encBits) (fun q => psiQueryAll F q.1.2 (xw q.1.1 q.1.2).1) :=
    IsOraclePPTOn.mapM_query_take () (by realize_ppt) (by realize_ppt)
  have hlast : IsOraclePPTOn (Operation := Unit)
      (encProd (encProd (encProd encUnary encBits) (encList encBits)) (encList encBits)) encBool
      (fun z => ProbOracleComp.sample (Dw (z.1.1.1, z.1.1.2,
        psiWordsOf (xw z.1.1.1 z.1.1.2) z.1.2 z.2))) :=
    (hDw.preprocess (by realize_ppt)).isOraclePPTOn
  exact IsOraclePPTOn.isOraclePPT (hq1.bind_with (hq2.bind_with hlast))

/-- **OPRF-hybrid PSI receiver privacy from `F.DDH setup` alone for word-level PPT tests.** For a
polynomial-time input length `L`, polynomially bounded receiver and sender sizes `mY` and `maxX`,
polynomial-time word inputs `xw` (each word of length `L n`, `mY n` receiver words, at most
`maxX n` sender words), and any uniform strict PPT word distinguisher `Dw` on `PSIWords`, the
setup-averaged receiver advantage of `oprfPSIProtocol` is negligible. -/
theorem negligible_oprfPSI_hybrid_of_DDH {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup)
    {maxX : ℕ → ℕ} (hL : ComputableInPolyTime L encUnary encUnary)
    (hmY : PolynomiallyBounded mY) (hmaxX : PolynomiallyBounded maxX)
    (hxw : ComputableInPolyTime (fun p : ℕ × List Bool => xw p.1 p.2) (encProd encUnary encBits)
      encPSIWordInputs)
    (hlen : ∀ n d, ∀ a ∈ (xw n (F.encDesc d)).1 ++ (xw n (F.encDesc d)).2, a.length = L n)
    (hrecv : ∀ n d, (xw n (F.encDesc d)).2.length = mY n)
    (hx : ∀ n, ∀ d ∈ (setup n).support, (xw n (F.encDesc d)).1.length ≤ maxX n)
    (Dw : ℕ × List Bool × PSIWords → ProbComp Bool)
    (hDw : IsPPTOn (encProd encUnary (encProd encBits encPSIWords)) encBool Dw) :
    Negligible fun n => setupSemiHonestAdvantage (setup n)
      (fun d => oprfPSIProtocol (F.generator d) (F.order d) (L n) (mY n))
      (fun d => batchOPRFWorld (nrUnitEval (F.generator d))) (fun _ => psiFunctionality) {1}
      (fun d => oprfPSISim (F.generator d) (F.order d) (L n) (mY n) {1})
      (psiWordInput F L mY xw n) (psiWordDistinguisher F L mY Dw n) :=
  negligible_oprfPSI_hybrid_of_DDH_of_oracle F hDDH hL hmY hmaxX {1} (psiWordInput F L mY xw)
    (fun n d hd => (List.toFinset_card_le _).trans ((List.length_map _).trans_le (hx n d hd)))
    (psiWordDistinguisher F L mY Dw) fun _ => ⟨psiWordAdversary F xw Dw,
      isOraclePPT_psiWordAdversary F xw Dw hxw hDw,
      oraclePSITestMatch_psiWordAdversary F L mY xw Dw hlen hrecv⟩

end Family

end Cslib.Crypto.Protocols.OPRF.FIPR
