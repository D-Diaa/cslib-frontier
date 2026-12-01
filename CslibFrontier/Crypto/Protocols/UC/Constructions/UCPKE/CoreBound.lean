/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Replay
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.EncLen

/-!
# UC Public-Key Encryption: Core State-Growth Bounds and Semantic Agreement

This module proves the reachable field-length invariant (`CoreBound`), internal additive
encoded-length state growth bounds for `coreExecStep`, and exact semantic evaluation agreement
between `coreExecStep` (defined in
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.CoreStep`) and the core hybrid oracle.

## Main definitions

* `Cslib.Crypto.Protocols.UC.CoreBound`: field-length invariant on `CorePKEState`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

/-! ### Reachable field invariant and additive state growth -/

private theorem mem_of_lookup_some {tbl : List (List Bool × List Bool)} {k v : List Bool}
    (h : tbl.lookup k = some v) : (k, v) ∈ tbl := by
  induction tbl with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    dsimp only [List.lookup] at h
    cases heq : (k == hd.1) with
    | true =>
      rw [heq] at h; cases h; rcases hd with ⟨k', v'⟩
      have : k = k' := eq_of_beq heq; subst this; exact List.mem_cons_self
    | false => rw [heq] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Length invariant on `CorePKEState` bounding pending requests and table values by `inCap` and
delivered output slots by `outCap`. -/
structure CoreBound (inCap outCap : ℕ) (s : CorePKEState) : Prop where
  /-- Pending decryption ciphertexts have length `≤ inCap`. -/
  p0_dec : ∀ c, s.pending0 = some (.decrypt c) → c.length ≤ inCap
  /-- Pending encryption public keys and messages have length `≤ inCap`. -/
  p1_len : ∀ pk' m, s.pending1 = some (pk', m) → pk'.length ≤ inCap ∧ m.length ≤ inCap
  /-- Stored plaintext entries in `table` have length `≤ inCap`. -/
  tbl_val : ∀ entry ∈ s.table, entry.2.length ≤ inCap
  /-- Encoded `ready0` has length `≤ outCap`. -/
  r0_len : (encOption encPKEReady0 s.ready0).length ≤ outCap
  /-- Encoded `ready1` has length `≤ outCap`. -/
  r1_len : (encOption pkeInputPort.reply s.ready1).length ≤ outCap

private theorem coreBound_of_encCore (s : CorePKEState) :
    CoreBound (encCorePKEState s).length (encCorePKEState s).length s := by
  have hL := length_encCorePKEState s
  refine ⟨fun c hc => ?_, fun pk' m hp => ?_, fun e he => ?_, by omega, by omega⟩
  · have : (encOption encPKEPending0 s.pending0).length = c.length + 2 := by
      rw [hc]; change (true :: true :: c).length = c.length + 2; simp
    omega
  · have h1 : pk'.length ≤ (encOption (encPair encBits encBits) s.pending1).length := by
      rw [hp]; enc_len
    have h2 : m.length ≤ (encOption (encPair encBits encBits) s.pending1).length := by
      rw [hp]; enc_len
    omega
  · exact (length_snd_le_encPKETable he).trans (by omega)

private theorem length_encCore_growth {s s' : CorePKEState} {inCap outCap encCap : ℕ}
    (hs' : CoreBound inCap outCap s') (hcnt : s'.encCount ≤ s.encCount + 1)
    (htbl : (encPKETable s'.table).length ≤ (encPKETable s.table).length + encCap) :
    (encCorePKEState s').length ≤ (encCorePKEState s).length +
      (8 * inCap + 4 * outCap + encCap + 30) := by
  have h1 := length_encCorePKEState s; have h2 := length_encCorePKEState s'
  have hki : (encBool s'.keyInstalled).length = 1 := by cases s'.keyInstalled <;> rfl
  have hp0 : (encOption encPKEPending0 s'.pending0).length ≤ inCap + 3 := by
    rcases h : s'.pending0 with _ | (_ | c)
    · change ([] : List Bool).length ≤ _; simp
    · change [true, false].length ≤ _; simp
    · have hc := hs'.p0_dec c h
      change (true :: true :: c).length ≤ _; simp; omega
  have hp1 : (encOption (encPair encBits encBits) s'.pending1).length ≤ 3 * inCap + 3 := by
    rcases h : s'.pending1 with _ | ⟨pk', m⟩
    · change ([] : List Bool).length ≤ _; simp
    · obtain ⟨hpk, hm⟩ := hs'.p1_len pk' m h
      have : (encOption (encPair encBits encBits) (some (pk', m))).length =
          (encPair encBits encBits (pk', m)).length + 1 := rfl
      rw [this, length_encPair]; simp only [encBits_apply]; omega
  have hr0 := hs'.r0_len; have hr1 := hs'.r1_len; omega

private theorem length_encOption_ready0_pk (w : List Bool) :
    (encOption encPKEReady0 (some (.publicKey w))).length = w.length + 2 := by
  change (true :: false :: w).length = _; simp

private theorem length_encOption_ready0_tab (w : List Bool) :
    (encOption encPKEReady0 (some (.decryptTable w))).length = w.length + 3 := by
  change (true :: true :: false :: w).length = _; simp

private theorem length_encOption_ready0_pl (m? : Option (List Bool)) :
    (encOption encPKEReady0 (some (.plaintext m?))).length = (encOption encBits m?).length + 3 := by
  change (true :: true :: true :: encOption encBits m?).length = _; simp

private theorem length_encOption_reply_ct (c : List Bool) :
    (encOption pkeInputPort.reply (some (.ciphertext c))).length = c.length + 3 := by
  change (true :: true :: false :: c).length = _; simp

private theorem length_encPKETable_insert (tbl : List (List Bool × List Bool))
    (c m : List Bool) :
    (encPKETable (insertTableIfAbsent tbl c m)).length ≤
      (encPKETable tbl).length + (4 * c.length + 2 * m.length + 5) := by
  unfold insertTableIfAbsent; split_ifs
  · omega
  · simp only [encPKETable, encList_cons, List.length_append, length_frame, length_encPair,
      encBits_apply]
    omega

private theorem coreBound_setReady0 {inC outC : ℕ} {s : CorePKEState} (hs : CoreBound inC outC s)
    (r0' : PKEReady0) (ki' : Bool) (hr0' : (encOption encPKEReady0 (some r0')).length ≤ outC) :
    let s' : CorePKEState :=
      { s with keyInstalled := ki', pending0 := none, ready0 := some r0' }
    CoreBound inC outC s' ∧ pkeAckWord.length ≤ outC + inC + 20 ∧
      (encCorePKEState s').length ≤ (encCorePKEState s).length + (10 * inC + 8 * outC + 40) := by
  have hAckLen : pkeAckWord.length = 1 := rfl
  have hs' : CoreBound inC outC
      { s with keyInstalled := ki', pending0 := none, ready0 := some r0' } :=
    { p0_dec := fun _ h => (by cases h)
      p1_len := hs.p1_len
      tbl_val := hs.tbl_val
      r0_len := hr0'
      r1_len := hs.r1_len }
  exact ⟨hs', by omega,
    (length_encCore_growth (s := s) (encCap := 0) hs' (Nat.le_succ _) (by simp)).trans (by omega)⟩

private theorem corePartyStep_bound {inC outC : ℕ} {s : CorePKEState} (hs : CoreBound inC outC s)
    (validMsg : List Bool → Bool) (i : Fin 2) (x : PKEInput)
    (hxlen : (pkeInputPort.query x).length ≤ inC) :
    let p := corePartyStep validMsg i x s
    CoreBound inC outC p.2 ∧ (pkePartyPort.reply p.1).length ≤ outC + inC + 10 ∧
      p.2.encCount = s.encCount ∧ p.2.table = s.table := by
  have hNoneLen : (pkePartyPort.reply none).length = 0 := rfl
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · cases x with
    | keyGen =>
      simp only [corePartyStep, ↓reduceIte]; split_ifs
      · exact ⟨{ hs with p0_dec := fun _ h => (by cases h) }, by rw [hNoneLen]; omega, rfl, rfl⟩
      · exact ⟨hs, by rw [hNoneLen]; omega, rfl, rfl⟩
    | decrypt c =>
      have hc : c.length ≤ inC := by
        have : (pkeInputPort.query (.decrypt c)).length = c.length + 3 := by
          change (true :: true :: false :: c).length = _; simp
        omega
      simp only [corePartyStep, ↓reduceIte]; split_ifs
      · exact ⟨{ hs with p0_dec := fun _ h => (by cases h; exact hc) },
          by rw [hNoneLen]; omega, rfl, rfl⟩
      · exact ⟨hs, by rw [hNoneLen]; omega, rfl, rfl⟩
    | encrypt _ _ =>
      exact ⟨hs, by dsimp only [corePartyStep]; simp only [↓reduceIte]; rw [hNoneLen]; omega,
        rfl, rfl⟩
    | poll =>
      simp only [corePartyStep, ↓reduceIte]
      rcases hr : s.ready0 with _ | (pk0 | c0 | m?)
      · exact ⟨hs, by dsimp only; rw [hNoneLen]; omega, rfl, rfl⟩
      · have hr0 := hs.r0_len; rw [hr, length_encOption_ready0_pk] at hr0
        have hl : (pkePartyPort.reply (some (.publicKey pk0))).length = pk0.length + 2 := by
          change (true :: false :: pk0).length = _; simp
        exact ⟨hs, by dsimp only; omega, rfl, rfl⟩
      · rcases hlu : s.table.lookup c0 with _ | m0
        · have hl : (pkePartyPort.reply (some (.plaintext none))).length = 3 := rfl
          exact ⟨hs, by dsimp only; rw [hlu]; omega, rfl, rfl⟩
        · have hm0 : m0.length ≤ inC := hs.tbl_val (c0, m0) (mem_of_lookup_some hlu)
          have hl : (pkePartyPort.reply (some (.plaintext (some m0)))).length = m0.length + 4 := by
            change (true :: true :: true :: true :: m0).length = _; simp
          exact ⟨hs, by dsimp only; rw [hlu]; omega, rfl, rfl⟩
      · have hr0 := hs.r0_len; rw [hr, length_encOption_ready0_pl] at hr0
        have hl : (pkePartyPort.reply (some (.plaintext m?))).length =
            (encOption encBits m?).length + 3 := by
          change (true :: true :: true :: encOption encBits m?).length = _; simp
        exact ⟨hs, by dsimp only; omega, rfl, rfl⟩
  · cases x with
    | encrypt pk' m =>
      have hpm : pk'.length ≤ inC ∧ m.length ≤ inC := by
        have h1 : (pkeInputPort.query (.encrypt pk' m)).length =
            (encPair encBits encBits (pk', m)).length + 2 := rfl
        rw [length_encPair] at h1; simp only [encBits_apply] at h1; omega
      simp only [corePartyStep, one_ne_zero, ↓reduceIte]; split_ifs
      · exact ⟨{ hs with p1_len := fun _ _ h => (by cases h; exact hpm) },
          by rw [hNoneLen]; omega, rfl, rfl⟩
      · exact ⟨hs, by rw [hNoneLen]; omega, rfl, rfl⟩
    | poll =>
      have hr1 := hs.r1_len
      exact ⟨hs, by dsimp only [corePartyStep]; simp only [one_ne_zero, ↓reduceIte]
                    exact hr1.trans (by omega), rfl, rfl⟩
    | keyGen | decrypt _ =>
      exact ⟨hs, by dsimp only [corePartyStep]; simp only [one_ne_zero, ↓reduceIte]
                    rw [hNoneLen]; omega, rfl, rfl⟩

private theorem coreDeliver0_bound {decBound : ℕ → List Bool → ℕ} {κ inC outC : ℕ}
    {pk : List Bool} {s : CorePKEState} (hs : CoreBound inC outC s)
    (hpk : pk.length + 2 ≤ outC) (hct : inC + 3 ≤ outC) (hnone : 3 ≤ outC)
    (hdec : ∀ c, c.length ≤ inC → ∀ w : List Bool,
      (encOption encBits ((Decoder.option Decoder.bits).decode
        (List.take (decBound κ c) w))).length + 3 ≤ outC)
    {res : List Bool × CorePKEState}
    (hres : res ∈ OracleComp.support (coreDeliver0 decBound κ pk s)) :
    CoreBound inC outC res.2 ∧ res.1.length ≤ outC + inC + 20 ∧
      (encCorePKEState res.2).length ≤ (encCorePKEState s).length + (10 * inC + 8 * outC + 40) := by
  have hAckLen : pkeAckWord.length = 1 := rfl
  unfold coreDeliver0 at hres
  rcases hp : s.pending0 with _ | (_ | c)
  · rw [hp] at hres; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨hs, by dsimp only; omega, by dsimp only; omega⟩
  · rw [hp] at hres; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact coreBound_setReady0 hs (.publicKey pk) true
      (by rw [length_encOption_ready0_pk]; exact hpk)
  · rw [hp] at hres; dsimp only at hres; have hc : c.length ≤ inC := hs.p0_dec c hp
    split_ifs at hres with hhit hki
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact coreBound_setReady0 hs (.decryptTable c) s.keyInstalled
        (by rw [length_encOption_ready0_tab]; omega)
    · rw [OracleComp.mem_supportWith_map_iff] at hres; rcases hres with ⟨u, hu, rfl⟩
      rw [OracleComp.mem_supportWith_map_iff] at hu; rcases hu with ⟨w, _, rfl⟩
      exact coreBound_setReady0 hs (.plaintext _) s.keyInstalled
        (by rw [length_encOption_ready0_pl]; exact hdec c hc w)
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact coreBound_setReady0 hs (.plaintext none) s.keyInstalled
        (by rw [length_encOption_ready0_pl]; change ([] : List Bool).length + 3 ≤ _; simp; omega)

private theorem coreDeliver1_bound {E : WordPKEScheme} {κ inC outC : ℕ} {pk : List Bool}
    {useDummy : Bool} {s : CorePKEState} (hs : CoreBound inC outC s)
    (henc : ∀ pk' m msg c, pk'.length ≤ inC → m.length ≤ inC →
      (msg = m ∨ msg = E.dummy κ m) → c ∈ (E.encrypt κ pk' msg).eval.support → c.length + 3 ≤ outC)
    {res : List Bool × CorePKEState}
    (hres : res ∈ OracleComp.support (coreDeliver1 E κ pk useDummy s)) :
    CoreBound inC outC res.2 ∧ res.1.length ≤ outC + inC + 20 ∧
      (encCorePKEState res.2).length ≤ (encCorePKEState s).length + (10 * inC + 8 * outC + 40) := by
  have hAckLen : pkeAckWord.length = 1 := rfl
  unfold coreDeliver1 at hres
  rcases hp : s.pending1 with _ | ⟨pk', m⟩
  · rw [hp] at hres; obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact ⟨hs, by dsimp only; omega, by dsimp only; omega⟩
  · rw [hp] at hres; dsimp only at hres; obtain ⟨hpk', hm⟩ := hs.p1_len pk' m hp
    by_cases hhon : (s.keyInstalled && (pk == pk')) = true
    · simp only [hhon, ↓reduceIte] at hres
      rw [OracleComp.mem_supportWith_map_iff] at hres; rcases hres with ⟨c, hc, rfl⟩
      rw [← OracleComp.support, ProbOracleComp.support_sample] at hc
      have hcl := henc pk' m _ c hpk' hm (by cases useDummy <;> simp) hc
      let s' : CorePKEState := { s with
        pending1 := none, ready1 := some (.ciphertext c)
        table := insertTableIfAbsent s.table c m, encCount := s.encCount + 1 }
      have hs' : CoreBound inC outC s' :=
        { hs with p1_len := fun _ _ h => by cases h
                  tbl_val := fun e he => by
                    dsimp only [s'] at he; unfold insertTableIfAbsent at he; split_ifs at he
                    · exact hs.tbl_val e he
                    · rcases List.mem_cons.mp he with rfl | ht
                      · exact hm
                      · exact hs.tbl_val e ht
                  r1_len := by dsimp only [s']; rw [length_encOption_reply_ct]; exact hcl }
      have htblLen : (encPKETable s'.table).length ≤
          (encPKETable s.table).length + (4 * outC + 2 * inC + 5) :=
        (length_encPKETable_insert s.table c m).trans (by omega)
      exact ⟨hs', by dsimp only; omega, (length_encCore_growth hs' le_rfl htblLen).trans (by omega)⟩
    · simp only [hhon, Bool.false_eq_true, ↓reduceIte] at hres
      rw [OracleComp.mem_supportWith_map_iff] at hres; rcases hres with ⟨c, hc, rfl⟩
      rw [← OracleComp.support, ProbOracleComp.support_sample] at hc
      have hcl := henc pk' m m c hpk' hm (Or.inl rfl) hc
      let s' : CorePKEState := { s with pending1 := none, ready1 := some (.ciphertext c) }
      have hs' : CoreBound inC outC s' :=
        { hs with p1_len := fun _ _ h => by cases h
                  r1_len := by dsimp only [s']; rw [length_encOption_reply_ct]; exact hcl }
      exact ⟨hs', by dsimp only; omega,
        (length_encCore_growth (s := s) (encCap := 0) hs' (Nat.le_succ _)
          (by dsimp only [s']; simp)).trans (by omega)⟩

private theorem corePartyWordStep_bound {E : WordPKEScheme} {C : Finset (Fin 2)}
    {κ inC outC : ℕ} {req : pkeExecWire.Channel × List Bool} {s : CorePKEState}
    (hs : CoreBound inC outC s)
    (hpLen : (pkePartyPort.query (pkePartyPort.queryDecoder.decode req.2)).length ≤ inC)
    (hnLen : (pkeRealNetPort.query (pkeRealNetPort.queryDecoder.decode req.2)).length ≤ inC) :
    let res := corePartyWordStep E C κ req s
    CoreBound inC outC res.2 ∧ res.1.length ≤ outC + inC + 20 ∧
      (encCorePKEState res.2).length ≤ (encCorePKEState s).length + (10 * inC + 8 * outC + 40) := by
  have hAckLen : pkeAckWord.length = 1 := rfl
  rcases req with ⟨ch, w⟩; rcases pkeChan_eq ch with rfl | rfl
  · dsimp only [corePartyWordStep]; set q := pkePartyPort.queryDecoder.decode w
    have hqLen : (pkeInputPort.query q.2).length ≤ inC := by
      have h1 : (pkeInputPort.query q.2).length ≤ (pkePartyPort.query q).length := by
        simp only [pkePartyPort, WordPort.party]; enc_len
      exact h1.trans hpLen
    split_ifs
    · exact ⟨hs, by change ([] : List Bool).length ≤ _; simp, by dsimp only; omega⟩
    · obtain ⟨hb, hr, hc, ht⟩ := corePartyStep_bound hs (E.validMsg κ) q.1 q.2 hqLen
      exact ⟨hb, by dsimp only; omega,
        (length_encCore_growth (s := s) (encCap := 0) hb (by omega) (by rw [ht]; simp)).trans
          (by omega)⟩
  · dsimp only [corePartyWordStep]
    cases hq : pkeRealNetPort.queryDecoder.decode w with
    | inr _ => exact ⟨hs, by dsimp only; omega, by dsimp only; omega⟩
    | inl q =>
      dsimp only
      have hqLen : (pkeInputPort.query q.2).length ≤ inC := by
        rw [hq] at hnLen
        have h1 : (pkeInputPort.query q.2).length ≤ (pkeRealNetPort.query (.inl q)).length := by
          simp only [pkeRealNetPort, WordPort.sum, pkePartyPort, WordPort.party]; enc_len
        exact h1.trans hnLen
      split_ifs
      · obtain ⟨hb, hr, hc, ht⟩ := corePartyStep_bound hs (E.validMsg κ) q.1 q.2 hqLen
        have hr' : (pkeRealNetPort.reply (.inl (corePartyStep (E.validMsg κ)
            q.1 q.2 s).1)).length =
            (pkePartyPort.reply (corePartyStep (E.validMsg κ) q.1 q.2 s).1).length + 1 := rfl
        exact ⟨hb, by dsimp only; omega,
          (length_encCore_growth (s := s) (encCap := 0) hb (by omega) (by rw [ht]; simp)).trans
            (by omega)⟩
      · exact ⟨hs, by change [false].length ≤ _; simp, by dsimp only; omega⟩

private theorem coreExecStep_bound_and_growth {E : WordPKEScheme} (hPPT : E.IsPPT)
    (hLeak : E.LeakagePPT) (C : Finset (Fin 2)) {decBound : ℕ → List Bool → ℕ}
    (hdecB : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary) :
    ∃ (inPoly : ℕ → ℕ) (outPoly : ℕ → ℕ → ℕ → ℕ),
      PolynomiallyBounded inPoly ∧
      PolyBounded (fun (⟨⟨κ, pkL⟩, inC⟩ : (ℕ × ℕ) × ℕ) => κ + pkL + inC)
        (fun ⟨⟨κ, pkL⟩, inC⟩ => outPoly κ pkL inC) ∧
      ∀ (κ : ℕ) (pk : List Bool) (useDummy : Bool) (cap inC outC : ℕ)
        (req : pkeExecWire.Channel × List Bool) (s : CorePKEState),
        req.2.length ≤ cap → inPoly cap ≤ inC → outPoly κ pk.length inC ≤ outC →
        CoreBound inC outC s →
        ∀ res ∈ OracleComp.support (coreExecStep E C decBound κ pk useDummy req s),
          CoreBound inC outC res.2 ∧ res.1.length ≤ outC + inC + 20 ∧
          (encCorePKEState res.2).length ≤ (encCorePKEState s).length +
            (10 * inC + 8 * outC + 40) := by
  obtain ⟨cp, dp, hcp⟩ :=
    pkePartyPort.queryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cn, dn, hcn⟩ :=
    pkeRealNetPort.queryDecoder.computableInPolyTime.polyBounded_length.exists_le
  obtain ⟨cdm, ddm, hcdm⟩ := hLeak.dummy.polyBounded_length.exists_le
  obtain ⟨ce, de, hce⟩ := hPPT.encrypt.length_le
  obtain ⟨cdb, ddb, hcdb⟩ := hdecB.polyBounded_length.exists_le
  obtain ⟨cdo, ddo, hcdo⟩ :=
    (Decoder.option Decoder.bits).computableInPolyTime.polyBounded_length.exists_le
  let inPoly (cap : ℕ) : ℕ := cp * (cap + 1) ^ dp + cn * (cap + 1) ^ dn
  let dumCap (κ inC : ℕ) : ℕ := inC + cdm * (2 * κ + inC + 3) ^ ddm
  let encCap (κ inC : ℕ) : ℕ := ce * (2 * κ + 2 * inC + dumCap κ inC + 4) ^ de
  let decCap (κ inC : ℕ) : ℕ := cdo * (cdb * (2 * κ + inC + 3) ^ ddb + 1) ^ ddo
  let outPoly (κ pkL inC : ℕ) : ℕ := pkL + inC + encCap κ inC + decCap κ inC + 20
  refine ⟨inPoly, outPoly, by dsimp only [inPoly]; fun_prop, ?_, ?_⟩
  · have hpb : PolynomiallyBounded (fun n => outPoly n n n) := by
      dsimp only [outPoly, encCap, dumCap, decCap]; fun_prop
    refine (PolyBounded.of_polynomiallyBounded_comp hpb PolyBounded.self).mono fun ⟨⟨a, b⟩, c⟩ => ?_
    dsimp only [outPoly, encCap, dumCap, decCap]; gcongr <;> omega
  · intro κ pk useDummy cap inC outC req s hreq hin hout hs res hres
    unfold coreExecStep at hres; split_ifs at hres with hd0 hd1
    · refine coreDeliver0_bound hs (by dsimp only [outPoly] at hout; omega)
        (by dsimp only [outPoly] at hout; omega) (by dsimp only [outPoly] at hout; omega)
        (fun c hc w => ?_) hres
      have hdb : decBound κ c ≤ cdb * (2 * κ + inC + 3) ^ ddb := by
        have h0 := hcdb (κ, c)
        simp only [encUnary_apply, List.length_replicate, length_encPair, encBits_apply] at h0
        exact h0.trans (Nat.mul_le_mul_left cdb (Nat.pow_le_pow_left (by omega) ddb))
      have hwt : (List.take (decBound κ c) w).length ≤ decBound κ c := List.length_take_le _ _
      have hdo : (encOption encBits ((Decoder.option Decoder.bits).decode
          (List.take (decBound κ c) w))).length ≤ decCap κ inC := by
        have h0 := hcdo (List.take (decBound κ c) w); simp only [encBits_apply] at h0
        exact h0.trans (Nat.mul_le_mul_left cdo (Nat.pow_le_pow_left (by omega) ddo))
      dsimp only [outPoly] at hout; omega
    · refine coreDeliver1_bound hs (fun pk' m msg c hpk' hm hmsg hc => ?_) hres
      have hml : msg.length ≤ dumCap κ inC := by
        rcases hmsg with rfl | rfl
        · dsimp only [dumCap]; omega
        · have h0 := hcdm (κ, m)
          simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at h0
          have h1 : (E.dummy κ m).length ≤ cdm * (2 * κ + inC + 3) ^ ddm :=
            h0.trans (Nat.mul_le_mul_left cdm (Nat.pow_le_pow_left (by omega) ddm))
          dsimp only [dumCap]; omega
      have h0 := hce (κ, pk', msg) c hc
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at h0
      have hcl : c.length ≤ encCap κ inC :=
        h0.trans (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by omega) de))
      dsimp only [outPoly] at hout; omega
    · obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      have hpLen : (pkePartyPort.query (pkePartyPort.queryDecoder.decode req.2)).length ≤ inC := by
        have h0 := hcp req.2; simp only [encBits_apply] at h0
        have h2 : cp * (req.2.length + 1) ^ dp ≤ inPoly cap :=
          (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left (by omega) dp)).trans (Nat.le_add_right _ _)
        exact h0.trans (h2.trans hin)
      have hnLen :
          (pkeRealNetPort.query (pkeRealNetPort.queryDecoder.decode req.2)).length ≤ inC := by
        have h0 := hcn req.2; simp only [encBits_apply] at h0
        have h2 : cn * (req.2.length + 1) ^ dn ≤ inPoly cap :=
          (Nat.mul_le_mul_left cn (Nat.pow_le_pow_left (by omega) dn)).trans (Nat.le_add_left _ _)
        exact h0.trans (h2.trans hin)
      exact corePartyWordStep_bound hs hpLen hnLen

/-! ### Semantic evaluation helpers -/

private theorem eval_run_interpret_probComp {Op Store α : Type}
    (ext : Op × List Bool → StateT Store ProbComp (List Bool))
    (prog : WordOracleComp Op α) (s : Store) :
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) ext) prog).run s) =
      ProbOracleComp.runWith (fun q t => ProbComp.eval ((ext q).run t)) prog s := by
  let h := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) ext
  induction prog using OracleComp.induction generalizing s with
  | pure a => rfl
  | query_bind q cont ih =>
    rcases q with m | q
    · change ProbComp.eval (ProbComp.unifFin m >>= fun a => (OracleComp.interpret h (cont a)).run s)
        = ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont) s
      rw [ProbComp.eval_bind, ProbOracleComp.runWith_sample_bind]
      exact congrArg _ (funext fun a => ih a s)
    · change ProbComp.eval ((ext q).run s >>= fun p => (OracleComp.interpret h (cont p.1)).run p.2)
        = ProbOracleComp.runWith _
            (ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool) q >>= cont) s
      rw [ProbComp.eval_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
      exact congrArg _ (funext fun ⟨r, t⟩ => ih r t)

private theorem eval_coreExecStep (E : WordPKEScheme) (C : Finset (Fin 2))
    (decBound : ℕ → List Bool → ℕ) (κ : ℕ) (keys : List Bool × List Bool)
    (ext : Unit × List Bool → StateT Unit ProbComp (List Bool))
    (useDummy : Bool) (split : ℕ) (req : pkeExecWire.Channel × List Bool) (s : CorePKEState)
    (hdum : s.keyInstalled = true → ∀ pk' m, s.pending1 = some (pk', m) → keys.1 = pk' →
      useDummy = decide (s.encCount < split))
    (hext : ∀ c, s.pending0 = some (.decrypt c) → (s.table.lookup c).isSome = false →
      s.keyInstalled = true →
      ProbComp.eval ((ext ((), c)).run ()) =
        PMF.pure (encOption encBits (E.decrypt κ keys.2 c), ()))
    (hdb : ∀ c, (encOption encBits (E.decrypt κ keys.2 c)).length ≤ decBound κ c) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) ext)
      (coreExecStep E C decBound κ keys.1 useDummy req s)).run ())).map Prod.fst =
      pkeExecWire.encodeOracle (coreHybridOracle E split κ C keys) req s := by
  rw [eval_run_interpret_probComp]
  rcases req with ⟨ch, w⟩
  rw [WordInterface.encodeOracle_apply]
  rcases pkeChan_eq ch with rfl | rfl
  · change _ = (coreHybridOracle E split κ C keys
      (Sum.inl (pkePartyPort.queryDecoder.decode w)) s).map fun p =>
      (pkePartyPort.reply p.1, p.2)
    unfold coreExecStep isDeliverReq corePartyWordStep coreHybridOracle coreProtocolStep
    simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [pkeEmptyPartyWord]
  · change _ = (coreHybridOracle E split κ C keys
      (Sum.inr (pkeRealNetPort.queryDecoder.decode w)) s).map fun p =>
      (pkeRealNetPort.reply p.1, p.2)
    cases hq : pkeRealNetPort.queryDecoder.decode w with
    | inl q =>
      unfold coreExecStep isDeliverReq corePartyWordStep coreHybridOracle coreProtocolStep
      simp only [hq, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> simp [pkeEmptyNetPartyWord]
    | inr nq => cases nq with
      | deliver0 =>
        unfold coreExecStep isDeliverReq coreDeliver0 coreHybridOracle coreProtocolStep
        simp only [hq, pkeNetQEquiv, Equiv.coe_fn_mk, beq_self_eq_true, ↓reduceIte]
        rcases hp : s.pending0 with _ | (_ | c)
        · simp [pkeAckWord]
        · simp [pkeAckWord]
        · cases hlu : (s.table.lookup c).isSome with
          | true => simp [pkeAckWord, hlu]
          | false => cases hki : s.keyInstalled with
            | false => simp [pkeAckWord, hlu]
            | true =>
              simp only [hlu, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
                ProbOracleComp.runWith_query, hext c hp hlu hki, PMF.pure_map, Prod.map, id_eq,
                List.take_of_length_le (hdb c), (Decoder.option Decoder.bits).decode_enc]
              rfl
      | deliver1 =>
        unfold coreExecStep isDeliverReq coreDeliver1 coreHybridOracle coreProtocolStep
        have hbf : (true == false) = false := rfl
        simp only [hq, pkeNetQEquiv, Equiv.coe_fn_mk, hbf, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte]
        rcases hp : s.pending1 with _ | ⟨pk', m⟩
        · simp [pkeAckWord]
        · by_cases hhon : (s.keyInstalled && (keys.1 == pk')) = true
          · obtain ⟨hki, hpk⟩ := Bool.and_eq_true_iff.mp hhon; have heq := eq_of_beq hpk
            simp only [hhon, ↓reduceIte, hdum hki pk' m hp heq, decide_eq_true_eq,
              ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp]
            rfl
          · simp only [hhon, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_sample, PMF.map_comp]
            rfl

end Cslib.Crypto.Protocols.UC
