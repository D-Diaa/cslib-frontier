/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Defs
import CslibFrontier.Crypto.Protocols.SSP.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# UC Public-Key Encryption: Hybrid Machine, Endpoints, and Profiles

This module defines the scheme companion predicates (`WordPKEScheme.validPair`,
`WordPKEScheme.Correct`, `WordPKEScheme.LeakagePPT`), the deferred hybrid machine
`hybridMachine E split`, its two exact zero-error endpoint equalities, and the computational UC
profiles (`PKECut`, `pkeSourceProfile`, `pkeTargetProfile`) for realizing `fpke` (the
`cslib-frontier` single-session, pull-port variant of plain $\mathcal{F}_{\mathrm{pke}}$; see
`CslibFrontier.Crypto.Protocols.UC.Functionality.PKE` for observable differences from Canetti and
Herzog 2011, Appendix B.2, Figure 14) with `pkeProtocol E` under static corruptions
([Canetti2020], Section 7.2, p. 28:74).

`pkeSourceProfile` imposes no extra predicate on the adversary: every strict-PPT adversary `A` is
eligible. For each `(A, C)`, when the decryptor is corrupted (`(0 : Fin 2) ∈ C`, i.e., `C = {0}` or
`C = {0, 1}`), every strict-PPT environment `Z` is admitted unconditionally (PR A's
`eval_exec_pkeProtocol_of_mem` gives exact zero advantage without extra reply bounds). When the
decryptor is honest (`(0 : Fin 2) ∉ C`, i.e., `C = ∅` or `C = {1}`), `pkeSourceProfile` restricts
to strict-PPT testers `Z` satisfying both `Computational.AdversaryCap` (for absorbing `A` into `Z`)
and `PKECut` (one unary-PPT-computable cap on supported replies of that absorbed tester, uniform
over all hybrid splits), tracked for lifting in #5293. No implication to or from [Canetti2020]'s
cumulative-import ITM runtime model (Definition 6) is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.WordPKEScheme.validPair`,
  `Cslib.Crypto.Protocols.UC.WordPKEScheme.Correct`,
  `Cslib.Crypto.Protocols.UC.WordPKEScheme.LeakagePPT`: challenge-pair admissibility, supported
  decryption correctness, and leakage efficiency/consistency companions for `WordPKEScheme`.
* `Cslib.Crypto.Protocols.UC.pkeExecWire`: lowered word interface for absorbed UC PKE testers.
* `Cslib.Crypto.Protocols.UC.HybridReady0`, `Cslib.Crypto.Protocols.UC.HybridPKEState`,
  `Cslib.Crypto.Protocols.UC.hybridMachine`, `Cslib.Crypto.Protocols.UC.hybridOracle`: deferred
  hybrid protocol machine and its routed step oracle.
* `Cslib.Crypto.Protocols.UC.PKECut`, `Cslib.Crypto.Protocols.UC.pkeSourceProfile`,
  `Cslib.Crypto.Protocols.UC.pkeTargetProfile`: computational UC profiles for `pkeProtocol E`.

## Main results

* `Cslib.Crypto.Protocols.UC.WordPKEScheme.validPair_dummy`: `(m, E.dummy n m)` is admissible
  whenever `E.validMsg n m = true` and `E.LeakagePPT`.
* `Cslib.Crypto.Protocols.UC.eval_run_hybridMachine_zero`: exact equality of `pkeProtocol E` and
  `hybridMachine E 0` under `E.Correct` (combining lazy-coin alignment with table consistency).
* `Cslib.Crypto.Protocols.UC.eval_run_hybridMachine_eq_runWith_lowerWith`: lowering a typed
  execution of `hybridMachine E split` under `RepliesFitOn` preserves the exact output law.
* `Cslib.Crypto.Protocols.UC.eval_run_hybridMachine_eq_ideal_of_lowerWith_queryBounded`: exact
  equality of `hybridMachine E split` and `fpke` + `pkeSim E` when `(0 : Fin 2) ∉ C`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Scheme admissibility, correctness, and leakage predicates -/

/-- Challenge-pair admissibility induced by `(E.validMsg, E.dummy)`: both messages are valid and
share the same leakage representative `E.dummy`. -/
@[expose] def WordPKEScheme.validPair (E : WordPKEScheme) (n : ℕ) (_pk m₀ m₁ : List Bool) : Bool :=
  E.validMsg n m₀ && E.validMsg n m₁ && (E.dummy n m₀ == E.dummy n m₁)

/-- Perfect decryption correctness of `E` on all supported key pairs, valid messages, and supported
honest-key ciphertexts. -/
@[expose] def WordPKEScheme.Correct (E : WordPKEScheme) : Prop :=
  ∀ n, ∀ keys ∈ (ProbComp.eval (E.keyGen n)).support,
    ∀ m, E.validMsg n m = true →
      ∀ c ∈ (ProbComp.eval (E.encrypt n keys.1 m)).support,
        E.decrypt n keys.2 c = some m

/-- Polynomial-time computability and self-consistency of a `WordPKEScheme`'s message validity
predicate `validMsg` and leakage representative `dummy`. -/
structure WordPKEScheme.LeakagePPT (E : WordPKEScheme) : Prop where
  /-- `E.validMsg` is computable in polynomial time on `(n, m)`. -/
  validMsg : ComputableInPolyTime (fun p : ℕ × List Bool => E.validMsg p.1 p.2)
    (encPair encUnary encBits) encBool
  /-- `E.dummy` is computable in polynomial time on `(n, m)`. -/
  dummy : ComputableInPolyTime (fun p : ℕ × List Bool => E.dummy p.1 p.2)
    (encPair encUnary encBits) encBits
  /-- `E.dummy` maps valid messages to valid messages. -/
  dummy_valid : ∀ n m, E.validMsg n m = true → E.validMsg n (E.dummy n m) = true
  /-- `E.dummy` is idempotent on valid messages. -/
  dummy_idem : ∀ n m, E.validMsg n m = true → E.dummy n (E.dummy n m) = E.dummy n m

/-- Every valid message `m` forms an admissible challenge pair `(m, E.dummy n m)` under
`E.validPair`. -/
theorem WordPKEScheme.validPair_dummy {E : WordPKEScheme} (hLeak : E.LeakagePPT)
    {n : ℕ} (pk : List Bool) {m : List Bool} (hm : E.validMsg n m = true) :
    E.validPair n pk m (E.dummy n m) = true := by
  simp only [WordPKEScheme.validPair, hm, hLeak.dummy_valid n m hm, hLeak.dummy_idem n m hm,
    beq_self_eq_true, Bool.and_self]

/-! ### Execution word interface and hybrid protocol machine -/

/-- Lowered word interface for the absorbed real execution (honest party ports plus routed real
network port). -/
abbrev pkeExecWire : WordInterface (execSpec 2 PKEInput PKEOutput
    (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) :=
  WordInterface.exec pkePartyPort pkeRealNetPort

/-- Ready decryptor output slot in `hybridMachine`. Carrying the queried ciphertext `c` in the
`plaintext` branch lets the `split = 0` simulation map directly to `RealReady0.decrypt c`. -/
inductive HybridReady0 : Type
  /-- Public key ready for retrieval via `.poll`. -/
  | publicKey (pk : List Bool)
  /-- Recorded ciphertext whose plaintext is read from `HybridPKEState.table` on `.poll`. -/
  | decryptTable (c : List Bool)
  /-- Unrecorded ciphertext `c` together with its delivered decryption result `m?`. -/
  | plaintext (c : List Bool) (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Private state of `hybridMachine E split`. -/
structure HybridPKEState : Type where
  /-- Generated key pair `(pk, sk)`, installed upon `.deliver0` of `.keyGen`. -/
  keys : Option (List Bool × List Bool) := none
  /-- Pending decryptor request awaiting `.deliver0`. -/
  pending0 : Option PKEPending0 := none
  /-- Delivered decryptor result readable via `.poll`. -/
  ready0 : Option HybridReady0 := none
  /-- Pending encryption request `(pk', m)` awaiting `.deliver1`. -/
  pending1 : Option (List Bool × List Bool) := none
  /-- Delivered encryptor output readable via `.poll`. -/
  ready1 : Option PKEOutput := none
  /-- First-write-wins table recording `(c, m)` for honest-key encryptions. -/
  table : List (List Bool × List Bool) := []
  /-- Number of honest-key encryptions delivered so far. -/
  encCount : ℕ := 0
  deriving DecidableEq, Repr

/-- Hybrid protocol machine interpolating between `pkeProtocol E` (`split = 0`) and `fpke` +
`pkeSim E` (`split` above the query count, for `(0 : Fin 2) ∉ C`). Coin draws are deferred to
`.deliver0` and `.deliver1`; the first `split` honest-key encryptions encrypt `E.dummy κ m` while
recording the real plaintext `m` in `table`, and later honest-key encryptions encrypt `m`. -/
@[expose] def hybridMachine (E : WordPKEScheme) (split : ℕ) :
    Protocol 2 PKEInput PKEOutput PKENetQ Unit :=
  fun κ _ =>
  { State := HybridPKEState
    init := pure {}
    handle := fun q s =>
      match q with
      | .inl (i, x) =>
        if i = 0 then
          match x with
          | .keyGen => pure (none, if s.keys.isNone && s.pending0.isNone then
              { s with pending0 := some .keyGen } else s)
          | .decrypt c => pure (none, if s.keys.isSome && s.pending0.isNone then
              { s with pending0 := some (.decrypt c) } else s)
          | .poll => match s.ready0 with
            | none => pure (none, s)
            | some (.publicKey pk) => pure (some (.publicKey pk), s)
            | some (.decryptTable c) => pure (some (.plaintext (s.table.lookup c)), s)
            | some (.plaintext _ m?) => pure (some (.plaintext m?), s)
          | .encrypt _ _ => pure (none, s)
        else
          match x with
          | .encrypt pk' m => pure (none, if s.pending1.isNone && E.validMsg κ m then
              { s with pending1 := some (pk', m) } else s)
          | .poll => pure (s.ready1, s)
          | _ => pure (none, s)
      | .inr .deliver0 =>
        match s.pending0 with
        | some .keyGen => do
          let keys ← ProbOracleComp.sample (E.keyGen κ)
          pure ((), { s with
            keys := some keys, pending0 := none, ready0 := some (.publicKey keys.1) })
        | some (.decrypt c) =>
          let r0' :=
            if (s.table.lookup c).isSome then HybridReady0.decryptTable c
            else HybridReady0.plaintext c (s.keys.elim none fun ks => E.decrypt κ ks.2 c)
          pure ((), { s with pending0 := none, ready0 := some r0' })
        | none => pure ((), s)
      | .inr .deliver1 =>
        match s.pending1 with
        | some (pk', m) =>
          if s.keys.map Prod.fst == some pk' then do
            let msg := if s.encCount < split then E.dummy κ m else m
            let c ← ProbOracleComp.sample (E.encrypt κ pk' msg)
            pure ((), { s with
              pending1 := none, ready1 := some (.ciphertext c)
              table := insertTableIfAbsent s.table c m, encCount := s.encCount + 1 })
          else do
            let c ← ProbOracleComp.sample (E.encrypt κ pk' m)
            pure ((), { s with pending1 := none, ready1 := some (.ciphertext c) })
        | none => pure ((), s) }

/-- Semantic stateful step oracle of `corruptRouter C (hybridMachine E split κ C)`. -/
@[expose] noncomputable def hybridOracle (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2)) :
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) → StateT HybridPKEState PMF
      (execSpec 2 PKEInput PKEOutput
        (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) q) :=
  fun q s => Machine.closeEval (((corruptRouter C (hybridMachine E split κ C)).handle q).run s)

/-! ### Computational UC profiles -/

/-- Reachable reply cap across all `hybridMachine E split` executions of `absorbAdversary C A Z`.
Discharged via `RepliesFitOn.of_global` for reply-bounded schemes or step-by-step via
`RepliesFitOn.query` for concrete environments. -/
@[expose] def PKECut (E : WordPKEScheme) {Q R : Type}
    (A : ExecAdversary 2 PKEInput PKEOutput PKENetQ Unit Q R)
    (C : Finset (Fin 2)) (Z : Environment 2 PKEInput PKEOutput Q R) : Prop :=
  ∃ L : EnvParam → ℕ, ComputableInPolyTime L encEnvParam encUnary ∧
    ∀ (e : EnvParam) (split : ℕ),
      ∀ s0 ∈ (hybridMachine E split e.secParam C).init.eval.support,
        RepliesFitOn (corruptRouter C (hybridMachine E split e.secParam C))
          WordInterface.empty pkeExecWire e.replyBound (L e) (fun q => q.1.elim)
          (absorbAdversary C A Z e.secParam e.aux) s0 ()

/-- Real-world computational UC profile for `pkeProtocol E`. Every strict-PPT adversary `A` is
eligible (no extra restriction on `A`). When `(0 : Fin 2) ∈ C`, every strict-PPT environment `Z` is
admitted unconditionally. When `(0 : Fin 2) ∉ C`, `Z` is restricted to strict-PPT testers satisfying
both `Computational.AdversaryCap` (for absorbing `A` into `Z`) and `PKECut` (one
unary-PPT-computable cap on supported replies uniform over all hybrid splits; tracked in #5293). -/
@[expose] def pkeSourceProfile (E : WordPKEScheme) {Q R : Type} (control : WordPort Q R) :
    Computational.Profile 2 PKEInput PKEOutput PKENetQ Unit Q R where
  network := pkeRealNetPort
  adversary _ := True
  tester A C Z :=
    (0 : Fin 2) ∉ C →
      Computational.AdversaryCap pkePartyPort pkeRealNetPort control A C Z ∧ PKECut E A C Z

/-- Ideal-world computational UC profile for `fpke`: unconstrained beyond strict PPT of the
simulator and environment. -/
@[expose] def pkeTargetProfile (Q R : Type) :
    Computational.Profile 2 PKEInput PKEOutput PKEBackQ PKEBackR Q R where
  network := pkeIdealNetPort
  adversary _ := True
  tester _ _ _ := True

/-! ### Shared `corruptRouter` preservation and evaluation helpers -/

private theorem eval_run_eq_runWith_of_pure_init {ι α : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (s0 : M.State) (hinit : M.init.eval = PMF.pure s0)
    (prog : ProbOracleComp E α) :
    (M.run prog).eval =
      (ProbOracleComp.runWith (fun q s => Machine.closeEval ((M.handle q).run s)) prog s0).map
        Prod.fst := by
  rw [SSP.eval_run_eq_runWith, hinit]
  exact PMF.pure_bind _ _

private theorem hybridMachine_party_support_cases {E : WordPKEScheme} {split κ : ℕ}
    {C : Finset (Fin 2)} {i : Fin 2} {x : PKEInput} {s t : HybridPKEState}
    {a : Option PKEOutput}
    (ht : (a, t) ∈ (Machine.closeEval (((hybridMachine E split κ C).handle (.inl (i, x))).run
      s)).support) :
    t = s ∨
    (s.keys = none ∧ s.pending0 = none ∧ t = { s with pending0 := some .keyGen }) ∨
    (∃ c, s.keys.isSome = true ∧ s.pending0 = none ∧
      t = { s with pending0 := some (.decrypt c) }) ∨
    (∃ pk' m, s.pending1 = none ∧ E.validMsg κ m = true ∧
      t = { s with pending1 := some (pk', m) }) := by
  rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases x with
    | keyGen =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [↓reduceIte] at ht
      split_ifs at ht with hc
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        obtain ⟨hk, hp⟩ := Bool.and_eq_true_iff.mp hc
        exact Or.inr (Or.inl ⟨Option.isNone_iff_eq_none.mp hk,
          Option.isNone_iff_eq_none.mp hp, rfl⟩)
      · exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
    | decrypt c =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [↓reduceIte] at ht
      split_ifs at ht with hc
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        obtain ⟨hk, hp⟩ := Bool.and_eq_true_iff.mp hc
        exact Or.inr (Or.inr (Or.inl ⟨c, hk, Option.isNone_iff_eq_none.mp hp, rfl⟩))
      · exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
    | poll =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [↓reduceIte] at ht
      rcases r0 with _ | (_ | _ | _) <;>
        exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
    | encrypt _ _ =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [↓reduceIte] at ht
      exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
  · cases x with
    | encrypt pk' m =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [one_ne_zero, ↓reduceIte] at ht
      split_ifs at ht with hc
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
        obtain ⟨hp, hv⟩ := Bool.and_eq_true_iff.mp hc
        exact Or.inr (Or.inr (Or.inr ⟨pk', m, Option.isNone_iff_eq_none.mp hp, hv, rfl⟩))
      · exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2
    | keyGen | decrypt _ | poll =>
      dsimp only [hybridMachine, StateT.run] at ht; simp only [one_ne_zero, ↓reduceIte] at ht
      exact Or.inl (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2

private theorem routed_rel_of_protocol (C : Finset (Fin 2))
    (P : Machine OracleSpec.empty (protocolSpec 2 PKEInput PKEOutput PKENetQ Unit))
    (R : P.State → P.State → Prop) (hrefl : ∀ s, R s s)
    (hprot : ∀ (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (s : P.State) (a) (t : P.State),
      (a, t) ∈ (Machine.closeEval ((P.handle q).run s)).support → R s t)
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (s : P.State) (a) (t : P.State)
    (ht : (a, t) ∈ (Machine.closeEval (((corruptRouter C P).handle q).run s)).support) :
    R s t := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi] at ht
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hrefl s
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi] at ht
      exact hprot (.inl (i, x)) s a t ht
  · by_cases hi : i ∈ C
    · rw [closeEval_corruptRouter_inr_inl_mem C P hi] at ht
      obtain ⟨⟨r, u⟩, hu, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
      exact (Prod.mk.inj hEq).2 ▸ hprot (.inl (i, x)) s r u hu
    · simp only [corruptRouter_handle_inr_inl_of_notMem C _ hi] at ht
      exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hrefl s
  · rw [closeEval_corruptRouter_inr_inr C P] at ht
    obtain ⟨⟨r, u⟩, hu, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    exact (Prod.mk.inj hEq).2 ▸ hprot (.inr nq) s r u hu

private abbrev PKEExecSpec :=
  execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)

private theorem eval_run_hybrid_eq (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    {α : Type} (prog : ProbOracleComp PKEExecSpec α) :
    ((corruptRouter C (hybridMachine E split κ C)).run prog).eval =
      (ProbOracleComp.runWith (hybridOracle E split κ C) prog {}).map Prod.fst :=
  eval_run_eq_runWith_of_pure_init (corruptRouter C (hybridMachine E split κ C)) {}
    (by simp [corruptRouter, hybridMachine]) prog

/-! ### Endpoint 1: `pkeProtocol E` equals `hybridMachine E 0` under `E.Correct` -/

private def toRealReady0 : Option HybridReady0 → Option RealReady0
  | none => none
  | some (.publicKey _) => some .keyReady
  | some (.decryptTable c) => some (.decrypt c)
  | some (.plaintext c _) => some (.decrypt c)

private noncomputable def hybridPending0Dist (E : WordPKEScheme) (κ : ℕ) :
    Option PKEPending0 → PMF (Option RealPending0)
  | none => PMF.pure none
  | some .keyGen => (E.keyGen κ).eval.map (fun ks => some (.keyGen ks))
  | some (.decrypt c) => PMF.pure (some (.decrypt c))

private noncomputable def hybridPending1Dist (E : WordPKEScheme) (κ : ℕ) :
    Option (List Bool × List Bool) → PMF (Option (List Bool))
  | none => PMF.pure none
  | some (pk', m) => (E.encrypt κ pk' m).eval.map some

private noncomputable def relateHybridToReal (E : WordPKEScheme) (κ : ℕ) (h : HybridPKEState) :
    PMF RealPKEState :=
  (hybridPending0Dist E κ h.pending0).bind fun p0 =>
    (hybridPending1Dist E κ h.pending1).map fun p1 =>
      ⟨h.keys, p0, toRealReady0 h.ready0, p1, h.ready1⟩

private structure Hybrid0Inv (E : WordPKEScheme) (κ : ℕ) (h : HybridPKEState) : Prop where
  keys_supp : ∀ ks, h.keys = some ks → ks ∈ (E.keyGen κ).eval.support
  p0_keyGen : h.pending0 = some .keyGen → h.keys = none
  p0_decrypt : ∀ c, h.pending0 = some (.decrypt c) → h.keys.isSome = true
  r0_pk : ∀ pk, h.ready0 = some (.publicKey pk) → h.keys.map Prod.fst = some pk
  r0_table : ∀ c, h.ready0 = some (.decryptTable c) → (h.table.lookup c).isSome = true
  r0_plain : ∀ c m?, h.ready0 = some (.plaintext c m?) →
    ∃ ks, h.keys = some ks ∧ E.decrypt κ ks.2 c = m?
  p1_valid : ∀ pk' m, h.pending1 = some (pk', m) → E.validMsg κ m = true
  table_corr : ∀ c m, h.table.lookup c = some m →
    ∃ ks, h.keys = some ks ∧ E.decrypt κ ks.2 c = some m

private theorem hybrid0Inv_protocol_preserve {E : WordPKEScheme} (hCorr : E.Correct) (κ : ℕ)
    (C : Finset (Fin 2)) (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (s : HybridPKEState)
    (hs : Hybrid0Inv E κ s) (a : protocolSpec 2 PKEInput PKEOutput PKENetQ Unit q)
    (t : HybridPKEState)
    (ht : (a, t) ∈ (Machine.closeEval (((hybridMachine E 0 κ C).handle q).run s)).support) :
    Hybrid0Inv E κ t := by
  rcases q with ⟨i, x⟩ | (_ | _)
  · rcases hybridMachine_party_support_cases ht with
      rfl | ⟨hk, _, rfl⟩ | ⟨c, hk, _, rfl⟩ | ⟨pk', m, _, hv, rfl⟩
    · exact hs
    · exact { hs with p0_keyGen := fun _ => hk, p0_decrypt := fun _ h => (by cases h) }
    · exact { hs with p0_keyGen := fun h => (by cases h), p0_decrypt := fun _ _ => hk }
    · exact { hs with p1_valid := fun _ _ h => (by cases h; exact hv) }
  · rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    dsimp only [hybridMachine, StateT.run] at ht
    rcases p0 with _ | (_ | c)
    · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hs
    · obtain ⟨ks, hks, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
      rw [Machine.closeEval_sample] at hks
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
      have hnone : keys = none := hs.p0_keyGen rfl
      exact ⟨fun _ h => (by cases h; exact hks), fun h => (by cases h), fun _ h => (by cases h),
        fun _ h => (by cases h; rfl), fun _ h => (by cases h), fun _ _ h => (by cases h),
        hs.p1_valid, fun c m hlu => by
          obtain ⟨_, h, _⟩ := hs.table_corr c m hlu; rw [hnone] at h; cases h⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)
      obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (hs.p0_decrypt c rfl)
      dsimp only at hks; subst hks
      exact { hs with
        p0_keyGen := fun h => (by cases h)
        p0_decrypt := fun _ h => (by cases h)
        r0_pk := fun _ h => by dsimp only at h; split_ifs at h <;> cases h
        r0_table := fun _ h => by dsimp only at h; split_ifs at h with hlu <;> cases h; exact hlu
        r0_plain := fun _ _ h => by
          dsimp only at h; split_ifs at h <;> cases h; exact ⟨ks, rfl, rfl⟩ }
  · rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    rcases p1 with _ | ⟨pk', m⟩ <;> dsimp only [hybridMachine, StateT.run] at ht
    · exact (Prod.mk.inj (Machine.mem_support_closeEval_pure.mp ht)).2 ▸ hs
    · by_cases hmatch : (keys.map Prod.fst == some pk') = true
      · simp only [hmatch, ↓reduceIte, Nat.not_lt_zero] at ht
        obtain ⟨c, hc, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
        rw [Machine.closeEval_sample] at hc
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
        have hmap : keys.map Prod.fst = some pk' := eq_of_beq hmatch
        rcases keys with _ | ks; · cases hmap
        simp only [Option.map_some, Option.some.injEq] at hmap
        have hdec := hCorr κ ks (hs.keys_supp ks rfl) m (hs.p1_valid pk' m rfl) c (hmap ▸ hc)
        refine { hs with
          p1_valid := fun _ _ h => by cases h
          r0_table := fun c0 hr => by
            obtain ⟨m0, hm0⟩ := Option.isSome_iff_exists.mp (hs.r0_table c0 hr)
            simp [lookup_insertTableIfAbsent_of_some hm0]
          table_corr := fun c0 m0 hlu => ?_ }
        unfold insertTableIfAbsent at hlu; split_ifs at hlu
        · exact hs.table_corr c0 m0 hlu
        · dsimp only [List.lookup] at hlu
          cases heq : (c0 == c) with
          | true => rw [heq] at hlu; cases hlu; exact ⟨ks, rfl, (eq_of_beq heq : c0 = c) ▸ hdec⟩
          | false => rw [heq] at hlu; exact hs.table_corr c0 m0 hlu
      · simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at ht
        obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp ht
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
        exact { hs with p1_valid := fun _ _ h => by cases h }

private theorem hybrid0_to_real_protocol_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ PKENetQ) (s : HybridPKEState) (hs : Hybrid0Inv E κ s) :
    (Machine.closeEval (((hybridMachine E 0 κ C).handle q).run s)).bind
      (fun p => (relateHybridToReal E κ p.2).map (p.1, ·)) =
      (relateHybridToReal E κ s).bind
        (fun r => Machine.closeEval (((pkeProtocol E κ C).handle q).run r)) := by
  rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
  rcases q with ⟨i, x⟩ | (_ | _)
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · cases x with
      | keyGen =>
        cases keys <;> rcases p0 with _ | (_ | c)
        · simp only [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist,
            StateT.run, Option.isNone_none, Bool.and_true, ↓reduceIte, Machine.closeEval_pure,
            Machine.closeEval_bind, Machine.closeEval_sample, PMF.map, PMF.pure_bind,
            PMF.bind_bind, Function.comp_def]
          exact PMF.bind_comm _ _ _
        all_goals
          simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, StateT.run,
            PMF.map]
      | decrypt c =>
        cases keys <;> rcases p0 with _ | (_ | _) <;>
          simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, StateT.run,
            PMF.map]
      | poll =>
        rcases r0 with _ | (pk | c | ⟨c, m?⟩)
        · simp [hybridMachine, pkeProtocol, relateHybridToReal, toRealReady0, StateT.run, PMF.map]
        · have hpk : (keys.map Prod.fst).map PKEOutput.publicKey = some (.publicKey pk) := by
            rw [hs.r0_pk pk rfl]; rfl
          simp only [hybridMachine, pkeProtocol, relateHybridToReal, toRealReady0, StateT.run,
            ↓reduceIte, hpk, Machine.closeEval_pure, PMF.pure_bind, PMF.map, PMF.bind_bind,
            Function.comp_def]
        · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hs.r0_table c rfl)
          obtain ⟨ks, rfl, hdec⟩ := hs.table_corr c m hm
          simp [hybridMachine, pkeProtocol, relateHybridToReal, toRealReady0, StateT.run, hm,
            hdec, PMF.map]
        · obtain ⟨ks, rfl, hdec⟩ := hs.r0_plain c m? rfl
          simp [hybridMachine, pkeProtocol, relateHybridToReal, toRealReady0, StateT.run, hdec,
            PMF.map]
      | encrypt _ _ =>
        simp [hybridMachine, pkeProtocol, relateHybridToReal, StateT.run, PMF.map]
    · cases x with
      | encrypt pk' m =>
        cases p1 <;> cases hv : E.validMsg κ m <;>
          simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending1Dist, StateT.run,
            hv, PMF.map, Function.comp_def]
      | poll | keyGen | decrypt _ =>
        simp [hybridMachine, pkeProtocol, relateHybridToReal, StateT.run, PMF.map]
  · rcases p0 with _ | (_ | c)
    · simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, StateT.run, PMF.map]
    · simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, toRealReady0,
        StateT.run, PMF.map]
    · simp only [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending0Dist, StateT.run]
      split_ifs <;> simp [toRealReady0, PMF.map]
  · rcases p1 with _ | ⟨pk', m⟩
    · simp [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending1Dist, StateT.run, PMF.map]
    · simp only [hybridMachine, pkeProtocol, relateHybridToReal, hybridPending1Dist, StateT.run,
        Nat.not_lt_zero, ↓reduceIte]
      split_ifs <;>
        (simp only [Machine.closeEval_bind, Machine.closeEval_sample, Machine.closeEval_pure,
           PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
         exact PMF.bind_comm _ _ _)

private theorem hybrid0_to_real_step (E : WordPKEScheme) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (s : HybridPKEState)
    (hs : Hybrid0Inv E κ s) :
    (hybridOracle E 0 κ C q s).bind (fun p => (relateHybridToReal E κ p.2).map (p.1, ·)) =
      (relateHybridToReal E κ s).bind
        (fun r => Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle q).run r)) := by
  have hwrap : ∀ {α β : Type} (f : α → β) (μ : PMF (α × HybridPKEState))
      (ν : RealPKEState → PMF (α × RealPKEState)),
      μ.bind (fun p => (relateHybridToReal E κ p.2).map (p.1, ·)) =
        (relateHybridToReal E κ s).bind ν →
      (μ.map fun p => (f p.1, p.2)).bind (fun p => (relateHybridToReal E κ p.2).map (p.1, ·)) =
        (relateHybridToReal E κ s).bind fun r => (ν r).map fun p => (f p.1, p.2) := by
    intro α β f μ ν h
    have hm := congrArg (PMF.map fun p : α × RealPKEState => (f p.1, p.2)) h
    simpa only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def] using hm
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · simp only [hybridOracle, corruptRouter_handle_inl_of_mem C _ hi]
      change (Machine.closeEval (pure (none, s))).bind _ =
        (relateHybridToReal E κ s).bind fun r => Machine.closeEval (pure (none, r))
      simp only [Machine.closeEval_pure, PMF.map, Function.comp_def]; exact PMF.pure_bind _ _
    · simp only [hybridOracle, corruptRouter_handle_inl_of_notMem C _ hi]
      exact hybrid0_to_real_protocol_step E κ C (.inl (i, x)) s hs
  · by_cases hi : i ∈ C
    · rw [show hybridOracle E 0 κ C (.inr (.inl (i, x))) s = _ from
        closeEval_corruptRouter_inr_inl_mem C (hybridMachine E 0 κ C) hi x s]
      refine (hwrap (Sum.inl (β := Unit)) _ _
        (hybrid0_to_real_protocol_step E κ C (.inl (i, x)) s hs)).trans
        (congrArg (PMF.bind _) (funext fun r =>
          (closeEval_corruptRouter_inr_inl_mem C (pkeProtocol E κ C) hi x r).symm))
    · simp only [hybridOracle, corruptRouter_handle_inr_inl_of_notMem C _ hi]
      change (Machine.closeEval (pure (Sum.inl (β := Unit) none, s))).bind _ =
        (relateHybridToReal E κ s).bind fun r =>
          Machine.closeEval (pure (Sum.inl (β := Unit) none, r))
      simp only [Machine.closeEval_pure, PMF.map, Function.comp_def]; exact PMF.pure_bind _ _
  · rw [show hybridOracle E 0 κ C (.inr (.inr nq)) s = _ from
      closeEval_corruptRouter_inr_inr C (hybridMachine E 0 κ C) nq s]
    refine (hwrap (Sum.inr (α := Option PKEOutput)) _ _
      (hybrid0_to_real_protocol_step E κ C (.inr nq) s hs)).trans
      (congrArg (PMF.bind _) (funext fun r =>
        (closeEval_corruptRouter_inr_inr C (pkeProtocol E κ C) nq r).symm))

/-- Exact endpoint equality at `split = 0`: under `E.Correct`, running any program against
`corruptRouter C (pkeProtocol E κ C)` yields the exact same output distribution as running it
against `corruptRouter C (hybridMachine E 0 κ C)`. -/
theorem eval_run_hybridMachine_zero {E : WordPKEScheme} (hCorr : E.Correct) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) α) :
    ((corruptRouter C (pkeProtocol E κ C)).run prog).eval =
      ((corruptRouter C (hybridMachine E 0 κ C)).run prog).eval := by
  let oReal : (q : _) → StateT RealPKEState PMF _ := fun q s =>
    Machine.closeEval (((corruptRouter C (pkeProtocol E κ C)).handle q).run s)
  have hreal : ((corruptRouter C (pkeProtocol E κ C)).run prog).eval =
      (ProbOracleComp.runWith oReal prog ⟨none, none, none, none, none⟩).map Prod.fst :=
    eval_run_eq_runWith_of_pure_init (corruptRouter C (pkeProtocol E κ C))
      ⟨none, none, none, none, none⟩ (by simp [corruptRouter, pkeProtocol]) prog
  rw [hreal, eval_run_hybrid_eq]
  have hinv0 : Hybrid0Inv E κ {} :=
    ⟨fun _ h => (by cases h), fun h => (by cases h), fun _ h => (by cases h),
      fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h),
      fun _ _ h => (by cases h), fun _ _ h => (by simp [List.lookup] at h)⟩
  have hpres : ∀ q s, Hybrid0Inv E κ s → ∀ a t,
      (a, t) ∈ (hybridOracle E 0 κ C q s).support → Hybrid0Inv E κ t := fun q s hs a t ht =>
    routed_rel_of_protocol C (hybridMachine E 0 κ C)
      (fun u v => Hybrid0Inv E κ u → Hybrid0Inv E κ v) (fun _ h => h)
      (fun pq u r v hv hu => hybrid0Inv_protocol_preserve hCorr κ C pq u hu r v hv) q s a t ht hs
  have hsim := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_simulation_of_invariant
    (hybridOracle E 0 κ C) oReal (relateHybridToReal E κ) (Hybrid0Inv E κ) hpres
    (hybrid0_to_real_step E κ C) prog {} hinv0)
  have hrel0 : relateHybridToReal E κ {} = PMF.pure ⟨none, none, none, none, none⟩ := by
    simp [relateHybridToReal, hybridPending0Dist, hybridPending1Dist, toRealReady0]
  rw [hrel0, PMF.pure_bind] at hsim
  exact (by simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_const] using hsim : _ = _).symm

/-! ### Lowering helper under `RepliesFitOn` -/

private theorem runWith_lowerWith_empty {α : Type} (b : ℕ)
    (prog : ProbOracleComp OracleSpec.empty α) :
    ProbOracleComp.runWith
        (fun q : WordInterface.empty.Channel × List Bool => q.1.elim)
        (ProbOracleComp.lowerWith WordInterface.empty b prog) () =
      (Machine.closeEval prog).map (·, ()) := by
  induction prog using OracleComp.induction with
  | pure a =>
    change ProbOracleComp.runWith _ (pure a) () = (Machine.closeEval (pure a)).map (·, ())
    rw [ProbOracleComp.runWith_pure, Machine.closeEval_pure, PMF.pure_map]
  | query_bind q cont ih =>
    rcases q with k | q
    · change ProbOracleComp.runWith _
          (ProbOracleComp.lowerWith WordInterface.empty b
            (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)) () =
        (Machine.closeEval (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)).map (·, ())
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.runWith_sample_bind, Machine.closeEval_bind, Machine.closeEval_sample,
        PMF.map_bind]
      exact congrArg _ (funext ih)
    · exact q.elim

private theorem runWith_encodeOracle_lowerWith_of_repliesFit
    {ιE α : Type} {E : ιE → Type} (m : Machine OracleSpec.empty E) (iE : WordInterface E)
    (b L : ℕ) (prog : ProbOracleComp E α) (s0 : m.State) (u : Unit)
    (hfit : RepliesFitOn m WordInterface.empty iE b L (fun q => q.1.elim) prog s0 u) :
    ProbOracleComp.runWith (iE.encodeOracle fun q s => Machine.closeEval ((m.handle q).run s))
        (prog.lowerWith iE L) s0 =
      ProbOracleComp.runWith (fun q s => Machine.closeEval ((m.handle q).run s)) prog s0 := by
  induction hfit with
  | pure a st _ => simp [ProbOracleComp.lowerWith]
  | @coin k cont st _ _ ih =>
    have hk : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ ιE) cont =
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) := rfl
    rw [hk, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
      ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
    exact congrArg _ (funext ih)
  | @query q cont st u fits _ ih =>
    cases u
    have hq : PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ ιE) cont =
        (ProbOracleComp.query q >>= cont) := rfl
    rw [hq, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      WordInterface.lowerQuery, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, iE.encodeOracle_apply, iE.decodeQuery_request,
      PMF.map_comp, PMF.bind_map, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
    have hmem : (x, ()) ∈ (ProbOracleComp.runWith
        (fun r : WordInterface.empty.Channel × List Bool => r.1.elim)
        (ProbOracleComp.lowerWith WordInterface.empty b ((m.handle q).run st)) ()).support := by
      rw [runWith_lowerWith_empty]
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
    have hlen : (iE.reply q x.1).length ≤ L := fits (x, ()) hmem
    simp only [Function.comp_def, Prod.map, id_eq, List.take_of_length_le hlen,
      iE.decodeReply_reply]
    exact ih (x, ()) hmem

/-- Lowering a typed execution against `hybridMachine E split` with a `RepliesFitOn` reply cap `L`
preserves the exact output distribution. -/
theorem eval_run_hybridMachine_eq_runWith_lowerWith (E : WordPKEScheme) (split κ : ℕ)
    (C : Finset (Fin 2)) (b L : ℕ) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 PKEInput PKEOutput (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit))
      α)
    (hfit : RepliesFitOn (corruptRouter C (hybridMachine E split κ C))
      WordInterface.empty pkeExecWire b L (fun q => q.1.elim) prog {} ()) :
    ((corruptRouter C (hybridMachine E split κ C)).run prog).eval =
      (ProbOracleComp.runWith (pkeExecWire.encodeOracle (hybridOracle E split κ C))
        (prog.lowerWith pkeExecWire L) {}).map Prod.fst := by
  rw [eval_run_hybrid_eq]
  exact congrArg (PMF.map Prod.fst)
    (runWith_encodeOracle_lowerWith_of_repliesFit
      (corruptRouter C (hybridMachine E split κ C)) pkeExecWire b L prog {} () hfit).symm

/-! ### Endpoint 2: `hybridMachine E split` equals `fpke` + `pkeSim E` (`0 ∉ C`) -/

private def toPKEReady0 : HybridReady0 → PKEReady0
  | .publicKey pk => .publicKey pk
  | .decryptTable c => .decryptTable c
  | .plaintext _ m? => .plaintext m?

private def hybridToIdeal (κ : ℕ) (h : HybridPKEState) :
    Option (List Bool × List Bool) × PKEState :=
  (h.keys,
    { secParam := κ, decryptorCorrupt := false, pk := h.keys.map Prod.fst
      pending0 := h.pending0, ready0 := h.ready0.map toPKEReady0
      pending1 := h.pending1, ready1 := h.ready1, table := h.table })

private def hybridKeyGenInv (h : HybridPKEState) : Prop :=
  h.pending0 = some .keyGen → h.keys = none

private theorem hybridStep_count_and_inv (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (s : HybridPKEState)
    (hs : hybridKeyGenInv s) (a) (t : HybridPKEState)
    (ht : (a, t) ∈ (hybridOracle E split κ C q s).support) :
    hybridKeyGenInv t ∧ t.encCount ≤ s.encCount + 1 := by
  refine routed_rel_of_protocol C (hybridMachine E split κ C)
    (fun u v => hybridKeyGenInv u → hybridKeyGenInv v ∧ v.encCount ≤ u.encCount + 1)
    (fun u hu => ⟨hu, Nat.le_succ _⟩) (fun pq u r v hv hu => ?_) q s a t ht hs
  rcases pq with ⟨i, x⟩ | (_ | _)
  · rcases hybridMachine_party_support_cases hv with
      rfl | ⟨hk, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · exact ⟨hu, Nat.le_succ _⟩
    · exact ⟨fun _ => hk, Nat.le_succ _⟩
    · exact ⟨fun h => (by cases h), Nat.le_succ _⟩
    · exact ⟨hu, Nat.le_succ _⟩
  · rcases u with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    rcases p0 with _ | (_ | _) <;> dsimp only [hybridMachine, StateT.run] at hv
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hv)
      exact ⟨hu, Nat.le_succ _⟩
    · obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp hv
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
      exact ⟨fun h => (by cases h), Nat.le_succ _⟩
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hv)
      exact ⟨fun h => (by cases h), Nat.le_succ _⟩
  · rcases u with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    rcases p1 with _ | ⟨pk', m⟩ <;> dsimp only [hybridMachine, StateT.run] at hv
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hv)
      exact ⟨hu, Nat.le_succ _⟩
    · by_cases hmatch : (keys.map Prod.fst == some pk') = true <;>
        (simp only [hmatch, ↓reduceIte] at hv
         obtain ⟨_, _, hEq⟩ := Machine.mem_support_closeEval_bind.mp hv
         obtain ⟨_, rfl⟩ := Prod.mk.inj (Machine.mem_support_closeEval_pure.mp hEq)
         exact ⟨hu, by simp⟩)

private theorem hybrid_party_to_ideal (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : PKEInput) (s : HybridPKEState) :
    (Machine.closeEval (((hybridMachine E split κ C).handle (.inl (i, x))).run s)).map
      (fun p => (p.1, hybridToIdeal κ p.2)) =
      (((fpke E.validMsg E.dummy).onInput i x (hybridToIdeal κ s).2).eval).map
        (fun p => (p.1, s.keys, p.2)) := by
  rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
  fin_cases i
  · cases x with
    | keyGen => cases keys <;> cases p0 <;> simp [hybridMachine, fpke, hybridToIdeal, StateT.run]
    | decrypt _ => cases keys <;> cases p0 <;> simp [hybridMachine, fpke, hybridToIdeal, StateT.run]
    | poll => rcases r0 with _ | (_ | _ | _) <;>
        simp [hybridMachine, fpke, hybridToIdeal, toPKEReady0, StateT.run]
    | encrypt _ _ => simp [hybridMachine, fpke, hybridToIdeal, StateT.run]
  · cases x with
    | encrypt _ m => cases p1 <;> cases hv : E.validMsg κ m <;>
        simp [hybridMachine, fpke, hybridToIdeal, StateT.run, hv]
    | poll | keyGen | decrypt _ => simp [hybridMachine, fpke, hybridToIdeal, StateT.run]

private theorem hybrid_to_ideal_step (E : WordPKEScheme) (split κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × PKEInput) ⊕ RoutedNetQ 2 PKEInput PKENetQ) (s : HybridPKEState)
    (hinv : hybridKeyGenInv s) (hlt : s.encCount < split) :
    (hybridOracle E split κ C q s).map (fun p => (p.1, hybridToIdeal κ p.2)) =
      Machine.closeEval (((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).handle
        q).run (hybridToIdeal κ s)) := by
  let F := (fpke E.validMsg E.dummy).toProtocol
  let oF : RoutedNetQ 2 PKEInput PKEBackQ → StateT PKEState PMF (RoutedNetR PKEOutput PKEBackR) :=
    fun nq t => Machine.closeEval (((corruptRouter C (F κ C)).handle (.inr nq)).run t)
  have hback : ∀ bq t, oF (.inr bq) t =
      ((fpke E.validMsg E.dummy).onBackdoor bq t).eval.map (fun p => (Sum.inr p.1, p.2)) :=
    fun bq t => (closeEval_corruptRouter_inr_inr C (F κ C) bq t).trans (by
      simp only [F, IdealFunctionality.toProtocol, StateT.run, Machine.closeEval_sample]; rfl)
  have hExecInr : ∀ nq,
      Machine.closeEval (((execMachine F (pkeSim E) κ C).handle (.inr nq)).run
        (hybridToIdeal κ s)) =
      (ProbOracleComp.runWith oF (((pkeSim E κ C).handle nq).run s.keys)
        (hybridToIdeal κ s).2).map fun x => (x.1.1, x.1.2, x.2) := fun nq => by
    have h := congrArg Machine.closeEval
      (execMachine_handle_inr F (pkeSim E) κ C nq (hybridToIdeal κ s))
    rw [h, Machine.closeEval_map, closeEval_runFrom_liftNet]
    rfl
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | nq⟩
  · by_cases hi : i ∈ C
    · rw [execMachine_handle_inl_of_mem F (pkeSim E) κ C hi x]
      simp only [hybridOracle, corruptRouter_handle_inl_of_mem C _ hi]
      exact by
        change (Machine.closeEval (pure (none, s))).map _ =
          Machine.closeEval (pure (none, hybridToIdeal κ s))
        simp [Machine.closeEval_pure]
    · have hL : hybridOracle E split κ C (.inl (i, x)) s =
          Machine.closeEval (((hybridMachine E split κ C).handle (.inl (i, x))).run s) := by
        simp only [hybridOracle, corruptRouter_handle_inl_of_notMem C _ hi]; rfl
      rw [hL, execMachine_handle_inl_of_notMem F (pkeSim E) κ C hi x (hybridToIdeal κ s),
        Machine.closeEval_map]
      simp only [F, IdealFunctionality.toProtocol, StateT.run, Machine.closeEval_sample]
      exact hybrid_party_to_ideal E split κ C i x s
  · rw [hExecInr (.inl (i, x))]
    by_cases hi : i ∈ C
    · set μ : PMF (Option PKEOutput × PKEState) :=
        ((fpke E.validMsg E.dummy).onInput i x (hybridToIdeal κ s).2).eval
      have hparty : oF (.inl (i, x)) (hybridToIdeal κ s).2 = μ.map (fun p => (.inl p.1, p.2)) :=
        (closeEval_corruptRouter_inr_inl_mem C (F κ C) hi x _).trans (by
          simp only [F, IdealFunctionality.toProtocol, StateT.run, Machine.closeEval_sample]; rfl)
      set ν : PMF (Option PKEOutput × HybridPKEState) :=
        Machine.closeEval (((hybridMachine E split κ C).handle (.inl (i, x))).run s)
      have hR : (ProbOracleComp.runWith oF (((pkeSim E κ C).handle (.inl (i, x))).run s.keys)
          (hybridToIdeal κ s).2).map (fun x => (x.1.1, x.1.2, x.2)) =
          μ.map (fun p => (Sum.inl (β := Unit) p.1, s.keys, p.2)) := by
        dsimp only [pkeSim, queryNet, StateT.run]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hparty, PMF.bind_map,
          PMF.map_bind]
        simp only [Function.comp_def, ProbOracleComp.runWith_pure, PMF.pure_map]
        exact (PMF.bind_pure_comp _ _).symm
      rw [hR]
      have hL : hybridOracle E split κ C (.inr (.inl (i, x))) s =
          ν.map (fun p => (Sum.inl (β := Unit) p.1, p.2)) :=
        closeEval_corruptRouter_inr_inl_mem C (hybridMachine E split κ C) hi x s
      refine (congrArg (PMF.map fun p : RoutedNetR PKEOutput Unit × HybridPKEState =>
        (p.1, hybridToIdeal κ p.2)) hL).trans ?_
      have hp : ν.map (fun p => (p.1, hybridToIdeal κ p.2)) =
          μ.map (fun p => (p.1, s.keys, p.2)) := hybrid_party_to_ideal E split κ C i x s
      have hp' := congrArg (PMF.map fun p : Option PKEOutput × (Option (List Bool × List Bool) ×
          PKEState) => (Sum.inl (β := Unit) p.1, p.2)) hp
      rw [PMF.map_comp, PMF.map_comp] at hp'; exact (PMF.map_comp _ _ _).trans hp'
    · have hrej : oF (.inl (i, x)) (hybridToIdeal κ s).2 =
          PMF.pure (.inl none, (hybridToIdeal κ s).2) := by
        simp only [oF, corruptRouter_handle_inr_inl_of_notMem C _ hi]
        exact Machine.closeEval_pure _
      have hL : hybridOracle E split κ C (.inr (.inl (i, x))) s = PMF.pure (.inl none, s) := by
        simp only [hybridOracle, corruptRouter_handle_inr_inl_of_notMem C _ hi]
        exact Machine.closeEval_pure _
      rw [hL]; dsimp only [pkeSim, queryNet, StateT.run]
      simp only [PMF.pure_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hrej,
        PMF.pure_bind, ProbOracleComp.runWith_pure]; rfl
  · rw [hExecInr (.inr nq)]
    refine (congrArg (PMF.map fun p : RoutedNetR PKEOutput Unit × HybridPKEState =>
      (p.1, hybridToIdeal κ p.2))
      (closeEval_corruptRouter_inr_inr C (hybridMachine E split κ C) nq s)).trans ?_
    rcases s with ⟨keys, p0, r0, p1, r1, tbl, cnt⟩
    cases nq with
    | deliver0 =>
      dsimp only [pkeSim, queryNet, StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hback]
      rcases p0 with _ | (_ | c)
      · simp [hybridMachine, fpke, hybridToIdeal]
      · have hk : keys = none := hinv rfl; subst hk
        simp only [hybridMachine, fpke, hybridToIdeal, toPKEReady0,
          ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_sample, ProbOracleComp.runWith_query, hback, Option.isNone_none,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_none,
          ProbOracleComp.runWith_pure, Machine.closeEval_bind, Machine.closeEval_sample,
          Machine.closeEval_pure, PMF.map_bind, PMF.bind_map, Function.comp_def, Option.map_some]
      · cases hlu : (tbl.lookup c).isSome <;> cases keys <;>
          simp [hybridMachine, fpke, hybridToIdeal, toPKEReady0, hlu, hback]
    | deliver1 =>
      dsimp only [pkeSim, queryNet, StateT.run]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hback]
      rcases p1 with _ | ⟨pk', m⟩
      · simp [hybridMachine, fpke, hybridToIdeal]
      · cases hmatch : (keys.map Prod.fst == some pk')
        · have hne : keys.map Prod.fst ≠ some pk' := by
            intro h; simp [h] at hmatch
          simp [hybridMachine, fpke, hybridToIdeal, hmatch, hne, hback,
            ProbOracleComp.runWith_sample, PMF.map, PMF.bind_bind, Function.comp_def]
        · have heq : keys.map Prod.fst = some pk' := eq_of_beq hmatch
          simp [hybridMachine, fpke, hybridToIdeal, heq, hlt, hback,
            ProbOracleComp.runWith_sample, PMF.map, PMF.bind_bind, Function.comp_def]

private theorem runWith_hybrid_eq_ideal_aux (E : WordPKEScheme) (split κ : ℕ)
    (C : Finset (Fin 2)) (b L : ℕ) {α : Type} (prog : ProbOracleComp PKEExecSpec α)
    (s0 : (corruptRouter C (hybridMachine E split κ C)).State) (u : Unit)
    (hfit : RepliesFitOn (corruptRouter C (hybridMachine E split κ C))
      WordInterface.empty pkeExecWire b L (fun q => q.1.elim) prog s0 u) :
    ∀ rem, (prog.lowerWith pkeExecWire L).IsQueryBounded rem →
      hybridKeyGenInv s0 → (s0 : HybridPKEState).encCount + rem ≤ split →
      let oH : (q : _) → StateT (corruptRouter C (hybridMachine E split κ C)).State PMF _ :=
        fun q st => Machine.closeEval
          (((corruptRouter C (hybridMachine E split κ C)).handle q).run st)
      let oI : (q : _) → StateT (Option (List Bool × List Bool) × PKEState) PMF _ :=
        fun q st => Machine.closeEval
          (((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).handle q).run st)
      let f : (corruptRouter C (hybridMachine E split κ C)).State →
          Option (List Bool × List Bool) × PKEState := hybridToIdeal κ
      (ProbOracleComp.runWith oH prog s0).map (fun p => (p.1, f p.2)) =
        ProbOracleComp.runWith oI prog (f s0) := by
  induction hfit with
  | pure a st _ =>
    intro _ _ _ _ oH oI f
    change (ProbOracleComp.runWith oH (pure a) st).map _ = ProbOracleComp.runWith oI (pure a) (f st)
    rw [ProbOracleComp.runWith_pure, ProbOracleComp.runWith_pure, PMF.pure_map]
  | @coin k cont st _ _ ih =>
    intro rem hqb hinv hle oH oI f
    have hqb' : ∀ a : Fin (k + 1), ((cont a).lowerWith pkeExecWire L).IsQueryBounded rem := by
      have hsim : ProbOracleComp.lowerWith pkeExecWire L
            (PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ _) cont) =
          PFunctor.FreeM.liftBind (Sum.inl k) (fun a => (cont a).lowerWith pkeExecWire L) := rfl
      rw [hsim] at hqb
      intro a; simpa only [Sum.elim_inl, Nat.sub_zero] using
        ((OracleComp.IsCostBounded.liftBind_iff (q := Sum.inl k)).mp hqb).2 a
    change (ProbOracleComp.runWith oH (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) st).map
        _ = ProbOracleComp.runWith oI (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont) (f st)
    rw [ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun a => ih a rem (hqb' a) hinv hle)
  | @query q cont st u fits _ ih =>
    cases u; intro rem hqb hinv hle oH oI f
    rw [show PFunctor.FreeM.liftBind (Sum.inr q : ℕ ⊕ _) cont = ProbOracleComp.query q >>= cont
        from rfl, ProbOracleComp.lowerWith, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, WordInterface.lowerQuery, map_eq_bind_pure_comp,
      bind_assoc] at hqb
    have hqb0 := (OracleComp.IsCostBounded.liftBind_iff
      (q := Sum.inr (pkeExecWire.channel q, pkeExecWire.request q))).mp hqb
    have hrem1 : 1 ≤ rem := hqb0.1
    have hstep : (oH q st).map (fun p => (p.1, f p.2)) = oI q (f st) :=
      hybrid_to_ideal_step E split κ C q st hinv (by omega)
    change (ProbOracleComp.runWith oH (ProbOracleComp.query q >>= cont) st).map _ =
      ProbOracleComp.runWith oI (ProbOracleComp.query q >>= cont) (f st)
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ← hstep, PMF.map_bind, PMF.bind_map]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨r, s1⟩ hmem => ?_
    have hmem' : ((r, s1), ()) ∈ (ProbOracleComp.runWith
        (fun x : WordInterface.empty.Channel × List Bool => x.1.elim)
        (ProbOracleComp.lowerWith WordInterface.empty b
          (((corruptRouter C (hybridMachine E split κ C)).handle q).run st)) ()).support :=
      runWith_lowerWith_empty b _ ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨(r, s1), hmem, rfl⟩
    have hcont : ((cont r).lowerWith pkeExecWire L).IsQueryBounded (rem - 1) := by
      have hw := hqb0.2 (pkeExecWire.reply q r)
      have hw' : ((PFunctor.FreeM.map (List.take L) (pure (pkeExecWire.reply q r))).bind fun x =>
          ProbOracleComp.simulate (pkeExecWire.lowerQuery L) (cont (pkeExecWire.decodeReply q x))) =
          (cont r).lowerWith pkeExecWire L := by
        change ProbOracleComp.simulate (pkeExecWire.lowerQuery L)
          (cont (pkeExecWire.decodeReply q (List.take L (pkeExecWire.reply q r)))) = _
        rw [List.take_of_length_le (fits ((r, s1), ()) hmem'), pkeExecWire.decodeReply_reply]; rfl
      simp only [Function.comp_def, pure_bind, Sum.elim_inr] at hw
      exact hw' ▸ hw
    obtain ⟨hinv1, hcnt1⟩ := hybridStep_count_and_inv E split κ C q st hinv r s1 hmem
    exact ih ((r, s1), ()) hmem' (rem - 1) hcont hinv1 (by dsimp only; omega)

/-- Exact endpoint equality at the query bound `split`: when decryptor `0 : Fin 2` is honest
(`0 ∉ C`), replies fit `L`, and the lowered program issues at most `split` external queries,
`hybridMachine E split` matches the ideal execution of `fpke` with `pkeSim E`. -/
theorem eval_run_hybridMachine_eq_ideal_of_lowerWith_queryBounded (E : WordPKEScheme)
    (split κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (b L : ℕ) {α : Type}
    (prog : ProbOracleComp (execSpec 2 PKEInput PKEOutput
      (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit)) α)
    (hfit : RepliesFitOn (corruptRouter C (hybridMachine E split κ C))
      WordInterface.empty pkeExecWire b L (fun q => q.1.elim) prog {} ())
    (hqb : (prog.lowerWith pkeExecWire L).IsQueryBounded split) :
    ((corruptRouter C (hybridMachine E split κ C)).run prog).eval =
      ((execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).run prog).eval := by
  have hinit : (execMachine (fpke E.validMsg E.dummy).toProtocol (pkeSim E) κ C).init.eval =
      PMF.pure (hybridToIdeal κ {}) := by
    simp [execMachine, Machine.comp, Machine.liftRight, corruptRouter,
      IdealFunctionality.toProtocol, fpke, liftAdversary, pkeSim, h0, hybridToIdeal]
  rw [eval_run_hybrid_eq, eval_run_eq_runWith_of_pure_init _ (hybridToIdeal κ {}) hinit]
  have h := congrArg (PMF.map Prod.fst) (runWith_hybrid_eq_ideal_aux E split κ C b L prog {} () hfit
    split hqb (fun h => by cases h) (by simp))
  rw [PMF.map_comp] at h; exact h

end Cslib.Crypto.Protocols.UC
