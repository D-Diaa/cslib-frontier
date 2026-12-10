/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenIBE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Probabilistic.OracleSimulation
import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Tactic.PolyTime

/-!
# Efficiency of the Boneh–Boyen `BB₁` selective-identity reduction

The Decision BDH distinguisher `bb1SelectiveToDBDH` of the selective-identity security reduction
of `BB₁` ([BonehBoyen2004], Theorem 4.1; [BonehShoup2023], Section 15.6) runs the selective
adversary's message and guessing stages against the simulated key oracle `bb1SimHandler`. This
module shows that it is a uniform strict PPT distinguisher whenever the adversary is uniform strict
(oracle) PPT and the `G_T` membership test is polynomial-time.

The simulated oracle answers each key query with one `sampleExp` draw and a fixed number of encoded
group operations, so its replies are polynomially bounded in the simulator data and the query; it
logs every queried word, adding storage linear in the query. These are the local bounds required by
efficient stateful oracle substitution (`Cslib.Probability.IsOraclePPTOn.run_interpret_preprocess`).

## Main results

* `computableInPolyTime_isCanonicalIdWord`: canonical identity words are decidable in polynomial
  time.
* `isPPT_bb1SelectiveToDBDH`: the Decision BDH reduction of `BB₁` is uniform strict PPT.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.6.1–15.6.2.
-/

public section

namespace Cslib.Crypto.BonehBoyenIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- Canonical identity words are decidable in polynomial time. -/
theorem computableInPolyTime_isCanonicalIdWord :
    ComputableInPolyTime (fun p : ℕ × List Bool => isCanonicalIdWord p.1 p.2)
      (encProd encNat encBits) encBool := by
  unfold isCanonicalIdWord
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) (encProd encNat encBits) encBits :=
    by fun_prop
  have hv : ComputableInPolyTime (fun p : ℕ × List Bool => ofBits p.2)
      (encProd encNat encBits) encNat := ComputableInPolyTime.bitsToNat.comp hw
  have he : ComputableInPolyTime (fun p : ℕ × List Bool => encNat (ofBits p.2))
      (encProd encNat encBits) encBits := ComputableInPolyTime.natBits.comp hv
  exact ComputableInPolyTime.bool_and' (he.beq hw)
    (ComputableInPolyTime.binary_lt' hv (by fun_prop))

variable (P : PairingGroupFamily)

/-- The simulated secret key word is computable in polynomial time. -/
private theorem computableInPolyTime_bb1SimKeyWord :
    ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ => bb1SimKeyWord P x.1 x.2.1 x.2.2)
      (encProd (encBB1SimCaller P) (encProd encBits encNat)) encBits := by
  let E := encProd (encBB1SimCaller P) (encProd encBits encNat)
  have hd : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ => x.1.groupParameters)
      E P.G₀.encDesc := by fun_prop
  have hq : ComputableInPolyTime
      (fun x : BB1SimCaller P × List Bool × ℕ => P.G₀.order x.1.groupParameters) E encNat :=
    PrimeOrderGroupFamily.computableInPolyTime_order_comp hd
  have hw : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ => ofBits x.2.1)
      E encNat := ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have ht : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ => ofBits x.1.target)
      E encNat := ComputableInPolyTime.bitsToNat.comp (by fun_prop)
  have hdiff : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ =>
      bb1DiffNat (P.G₀.order x.1.groupParameters) x.2.1 x.1.target) E encNat :=
    .binary_mod' (.binary_add' (.binary_mod' hw hq) (.binary_sub' hq (.binary_mod' ht hq))) hq
  have hinv : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ =>
      bb1InvNat (P.G₀.order x.1.groupParameters) x.2.1 x.1.target) E encNat :=
    PrimeOrderGroupFamily.computableInPolyTime_extractNat hd hw (.const 1) ht (.const 0)
  have hg₀ := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hd
  have hbase := PrimeOrderGroupFamily.computableInPolyTime_add_comp hd
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hdiff
      (by fun_prop : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ =>
        x.1.leftZero) E encBits))
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd
      (by fun_prop : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ =>
        x.1.blind) E encNat) hg₀)
  have hr : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ => x.2.2) E encNat := by
    fun_prop
  have hv : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ => x.1.rightZero)
      E encBits := by fun_prop
  have hb : ComputableInPolyTime (fun x : BB1SimCaller P × List Bool × ℕ => x.1.blind)
      E encNat := by fun_prop
  have h₀ := PrimeOrderGroupFamily.computableInPolyTime_add_comp hd
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hr hbase)
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd
      (.binary_sub' hq (.binary_mod' (.binary_mul' hb hinv) hq)) hv)
  have h₁ := PrimeOrderGroupFamily.computableInPolyTime_add_comp hd
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd hr hg₀)
    (PrimeOrderGroupFamily.computableInPolyTime_smul_comp hd
      (.binary_sub' hq (.binary_mod' hinv hq)) hv)
  exact ((hd.prod (h₀.prod h₁)) : ComputableInPolyTime _ E (encBB1SK P)).of_enc_eq fun _ => rfl

/-- The reply of the simulated key oracle to the word `w`, without the log. -/
private noncomputable def bb1SimReply (c : BB1SimCaller P) (w : List Bool) :
    ProbComp (List Bool) :=
  if isCanonicalIdWord (P.G₀.order c.groupParameters) w && !(w == c.target) then
    (fun r => bb1SimKeyWord P c w r) <$> P.G₀.sampleExp c.secParam c.groupParameters
  else pure []

private theorem bb1SimHandler_eq (c : BB1SimCaller P) (request : Unit × List Bool)
    (log : List (List Bool)) :
    bb1SimHandler P c request log =
      (fun r => (r, request.2 :: log)) <$> bb1SimReply P c request.2 := by
  unfold bb1SimHandler bb1SimReply
  split <;> simp

private theorem isPPTOn_bb1SimReply :
    IsPPTOn (encProd (encBB1SimCaller P) encBits) encBits
      (fun p : BB1SimCaller P × List Bool => bb1SimReply P p.1 p.2) := by
  let E := encProd (encBB1SimCaller P) encBits
  have hd : ComputableInPolyTime (fun p : BB1SimCaller P × List Bool => p.1.groupParameters)
      E P.G₀.encDesc := by fun_prop
  have hw : ComputableInPolyTime (fun p : BB1SimCaller P × List Bool => p.2) E encBits := by
    fun_prop
  have hcond : ComputableInPolyTime (fun p : BB1SimCaller P × List Bool =>
      isCanonicalIdWord (P.G₀.order p.1.groupParameters) p.2 && !(p.2 == p.1.target))
      E encBool :=
    .bool_and' (computableInPolyTime_isCanonicalIdWord.comp
      ((PrimeOrderGroupFamily.computableInPolyTime_order_comp hd).prod hw))
      (ComputableInPolyTime.bool_not.comp (hw.beq (by fun_prop)))
  have hsample : IsPPTOn E encNat (fun p : BB1SimCaller P × List Bool =>
      P.G₀.sampleExp p.1.secParam p.1.groupParameters) :=
    P.G₀.isPPTOn_sampleExp (by fun_prop) hd
  have hshuffle : ComputableInPolyTime
      (fun x : (BB1SimCaller P × List Bool) × ℕ => (x.1.1, x.1.2, x.2))
      (encProd E encNat) (encProd (encBB1SimCaller P) (encProd encBits encNat)) :=
    (ComputableInPolyTime.fst _ _).fst'.prod
      ((ComputableInPolyTime.fst _ _).snd'.prod (ComputableInPolyTime.snd _ _))
  have hkey : ComputableInPolyTime
      (fun x : (BB1SimCaller P × List Bool) × ℕ => bb1SimKeyWord P x.1.1 x.1.2 x.2)
      (encProd E encNat) encBits := by
    have h := (computableInPolyTime_bb1SimKeyWord P).comp hshuffle
    exact h
  have hyes := hsample.map_with (f := fun p r => bb1SimKeyWord P p.1 p.2 r) hkey
  have hno : IsPPTOn E encBits (fun _ : BB1SimCaller P × List Bool => (pure [] : ProbComp _)) :=
    (ComputableInPolyTime.const []).isPPTOn
  have h := IsPPTOn.cond hcond hyes hno
  unfold bb1SimReply
  exact h

/-- Input `(caller, (state, word), log)` of a stage run against the simulated key oracle. -/
private abbrev encBB1RunInput :
    BB1SimCaller P × (List Bool × List Bool) × List (List Bool) ↪ List Bool :=
  encProd (encBB1SimCaller P) (encProd (encProd encBits encBits) (encList encBits))

/-- Running an oracle-PPT stage on `(n, state, word)` against the simulated key oracle from the
log `log` is uniform strict PPT. -/
private theorem isPPTOn_bb1SimHandler :
    IsPPTOn
      (encProd (encBB1RunInput P)
        (encProd (encProd (encFinEnum Unit) encBits) (encList encBits)))
      (encProd encBits (encList encBits))
      (fun ⟨caller, request, log⟩ => bb1SimHandler P
        (caller : BB1SimCaller P × (List Bool × List Bool) × List (List Bool)).1 request log) := by
  let H := encProd (encBB1RunInput P)
    (encProd (encProd (encFinEnum Unit) encBits) (encList encBits))
  have hprep : ComputableInPolyTime
      (fun x : (BB1SimCaller P × (List Bool × List Bool) × List (List Bool)) ×
        (Unit × List Bool) × List (List Bool) => (x.1.1, x.2.1.2))
      H (encProd (encBB1SimCaller P) encBits) :=
    (ComputableInPolyTime.fst _ _).fst'.prod (ComputableInPolyTime.snd _ _).fst'.snd'
  have hpost : ComputableInPolyTime
      (fun y : ((BB1SimCaller P × (List Bool × List Bool) × List (List Bool)) ×
        (Unit × List Bool) × List (List Bool)) × List Bool => (y.2, y.1.2.1.2 :: y.1.2.2))
      (encProd H encBits) (encProd encBits (encList encBits)) :=
    (ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.cons'
      (ComputableInPolyTime.fst _ _).snd'.fst'.snd' (ComputableInPolyTime.fst _ _).snd'.snd')
  have hmapped := ((isPPTOn_bb1SimReply P).preprocess hprep).map_with
    (f := fun x r => (r, x.2.1.2 :: x.2.2)) hpost
  exact hmapped.congr fun ⟨_, _, _⟩ => by dsimp only; rw [bb1SimHandler_eq]

private theorem isPPTOn_run_bb1SimHandler {β : Type} {output : β ↪ List Bool}
    {program : ℕ × List Bool × List Bool → WordOracleComp Unit β}
    (hprogram : IsOraclePPTOn (encProd encUnary (encProd encBits encBits)) output program) :
    IsPPTOn (encBB1RunInput P) (encProd output (encList encBits))
      (fun a : BB1SimCaller P × (List Bool × List Bool) × List (List Bool) =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (bb1SimHandler P a.1))
            (program (a.1.secParam, a.2.1.1, a.2.1.2))).run a.2.2) := by
  obtain ⟨cR, dR, hR⟩ := (isPPTOn_bb1SimReply P).length_le
  let resources (a : BB1SimCaller P × (List Bool × List Bool) × List (List Bool))
      (w : List Bool) : ℕ :=
    cR * ((encProd (encBB1SimCaller P) encBits (a.1, w)).length + 1) ^ dR + 2 * w.length + 2
  have hresources : ComputableInPolyTime (fun pair => resources pair.1 pair.2)
      (encProd (encBB1RunInput P) encBits) encUnary := by
    open Turing.MultiTapeTM.ComputableInPolyTime in
    have hpair : ComputableInPolyTime
        (fun pair : (BB1SimCaller P × (List Bool × List Bool) × List (List Bool)) × List Bool =>
          (pair.1.1, pair.2)) (encProd (encBB1RunInput P) encBits)
          (encProd (encBB1SimCaller P) encBits) :=
      (fst _ _).fst'.prod (snd _ _)
    have hlen := (encoding_length (encProd (encBB1SimCaller P) encBits)).comp hpair
    have hw := length_bits.comp (snd (encBB1RunInput P) encBits)
    exact unary_add' (unary_add' (unary_mul' (const cR)
      ((unary_pow dR).comp (unary_add' hlen (const 1)))) (unary_mul' (const 2) hw)) (const 2)
  have hprepare : ComputableInPolyTime
      (fun a : BB1SimCaller P × (List Bool × List Bool) × List (List Bool) =>
        (a.1.secParam, a.2.1.1, a.2.1.2))
      (encBB1RunInput P) (encProd encUnary (encProd encBits encBits)) := by fun_prop
  have hinitial : ComputableInPolyTime
      (fun a : BB1SimCaller P × (List Bool × List Bool) × List (List Bool) => a.2.2)
      (encBB1RunInput P) (encList encBits) := (ComputableInPolyTime.snd _ _).snd'
  have hpreserve : ∀ (a : BB1SimCaller P × (List Bool × List Bool) × List (List Bool))
      (request : Unit × List Bool) (log : List (List Bool)), True →
      ∀ result ∈ (ProbComp.eval (bb1SimHandler P a.1 request log)).support,
        True ∧ result.1.length ≤ resources a request.2 ∧
        (encList encBits result.2).length ≤ (encList encBits log).length +
          resources a request.2 := by
    intro a request log _ result hresult
    rw [bb1SimHandler_eq, ProbComp.eval_map, PMF.mem_support_map_iff] at hresult
    obtain ⟨r, hr, rfl⟩ := hresult
    have hrlen := hR (a.1, request.2) r hr
    simp only [encBits_apply] at hrlen
    refine ⟨trivial, by dsimp only [resources]; lia, ?_⟩
    dsimp only [resources]
    simp only [encList_cons, List.length_append, length_delimit, encBits_apply]
    lia
  have hrun := hprogram.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (handler := fun a => bb1SimHandler P a.1) (resources := resources) hprepare
    (isPPTOn_bb1SimHandler P) hinitial (fun _ _ => True) (fun _ => trivial) hresources
  exact hrun hpreserve

/-! ### The reduction, stage by stage -/

/-- The flat word layout `(n, d, u₀, u₁, v₀, w₁, z)` of a Decision BDH input. -/
private abbrev BB1Word : Type :=
  ℕ × P.G₀.Desc × List Bool × List Bool × List Bool × List Bool × List Bool

/-- The state `((input, (id*, state)), δ)` after drawing the target and the blinding exponent. -/
private abbrev BB1Drawn : Type :=
  (BB1Word P × (List Bool × List Bool)) × ℕ

/-- The state after the message stage: the drawn data and `(((m₀, m₁), state), log)`. -/
private abbrev BB1Chosen : Type :=
  BB1Drawn P × (((List Bool × List Bool) × List Bool) × List (List Bool))

/-- Encoding of `BB1Drawn`. -/
private abbrev encBB1Drawn : BB1Drawn P ↪ List Bool :=
  encProd (encProd P.encWordDBDHInput (encProd encBits encBits)) encNat

/-- Encoding of `BB1Chosen`. -/
private abbrev encBB1Chosen : BB1Chosen P ↪ List Bool :=
  encProd (encBB1Drawn P) (encProd (Encryption.encChoiceOut encBits) (encList encBits))

/-- The simulator data of the drawn state. -/
private def bb1CallerOf (q : BB1Drawn P) : BB1SimCaller P :=
  ⟨q.1.1.1, q.1.1.2.1, q.1.1.2.2.1, q.1.1.2.2.2.2.1, q.2, q.1.2.1⟩

/-- The guessing stage of `bb1SelectiveToDBDH` on words. -/
private noncomputable def bb1GuessStage (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (s : BB1Chosen P) :
    ProbComp Bool :=
  if isElemT (s.1.1.1.2.1, s.2.1.1.1) && isElemT (s.1.1.1.2.1, s.2.1.1.2) then do
    let out₂ ← (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (bb1SimHandler P (bb1CallerOf P s.1)))
      (A.guess s.1.1.1.1 s.2.1.2 (bb1SimCTWord P s.1.1.1.2.1 s.1.1.1.2.2.2.2.2.1
        s.1.1.1.2.2.2.2.2.2 (if bit then s.2.1.1.2 else s.2.1.1.1) s.1.2))).run s.2.2
    return out₂.1 && !(out₂.2.contains s.1.1.2.1)
  else return false

private theorem computableInPolyTime_bb1CallerOf :
    ComputableInPolyTime (bb1CallerOf P) (encBB1Drawn P) (encBB1SimCaller P) := by
  have hx : ComputableInPolyTime (fun q : BB1Drawn P => q.1.1) (encBB1Drawn P)
      P.encWordDBDHInput := (ComputableInPolyTime.fst _ _).fst'
  exact (encBB1SimCaller_mk_polyTime P hx.fst' hx.snd'.fst' hx.snd'.snd'.fst'
    hx.snd'.snd'.snd'.snd'.fst' (ComputableInPolyTime.snd _ _)
    (ComputableInPolyTime.fst _ _).snd'.fst').of_enc_eq fun _ => rfl

private theorem isPPTOn_bb1GuessStage {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    IsPPTOn (encBB1Chosen P) encBool (bb1GuessStage P isElemT A bit) := by
  let E := encBB1Chosen P
  have hq : ComputableInPolyTime (fun s : BB1Chosen P => s.1) E (encBB1Drawn P) :=
    ComputableInPolyTime.fst _ _
  have hX : ComputableInPolyTime (fun s : BB1Chosen P => s.1.1.1) E P.encWordDBDHInput :=
    hq.fst'.fst'
  have hd : ComputableInPolyTime (fun s : BB1Chosen P => s.1.1.1.2.1) E P.G₀.encDesc :=
    hX.snd'.fst'
  have hc : ComputableInPolyTime (fun s : BB1Chosen P => s.2.1) E
      (Encryption.encChoiceOut encBits) :=
    (ComputableInPolyTime.snd _ _).fst'
  have hm₀ : ComputableInPolyTime (fun s : BB1Chosen P => s.2.1.1.1) E encBits := hc.fst'.fst'
  have hm₁ : ComputableInPolyTime (fun s : BB1Chosen P => s.2.1.1.2) E encBits := hc.fst'.snd'
  have hcond : ComputableInPolyTime (fun s : BB1Chosen P =>
      isElemT (s.1.1.1.2.1, s.2.1.1.1) && isElemT (s.1.1.1.2.1, s.2.1.1.2)) E encBool :=
    .bool_and' (hT.comp (hd.prod hm₀)) (hT.comp (hd.prod hm₁))
  have hmsg : ComputableInPolyTime (fun s : BB1Chosen P =>
      if bit then s.2.1.1.2 else s.2.1.1.1) E encBits := by
    cases bit
    · exact hm₀
    · exact hm₁
  have hw₁ : ComputableInPolyTime (fun s : BB1Chosen P => s.1.1.1.2.2.2.2.2.1) E encBits :=
    hX.snd'.snd'.snd'.snd'.snd'.fst'
  have hz : ComputableInPolyTime (fun s : BB1Chosen P => s.1.1.1.2.2.2.2.2.2) E encBits :=
    hX.snd'.snd'.snd'.snd'.snd'.snd'
  have hδ : ComputableInPolyTime (fun s : BB1Chosen P => s.1.2) E encNat := hq.snd'
  have hct : ComputableInPolyTime (fun s : BB1Chosen P => bb1SimCTWord P s.1.1.1.2.1
      s.1.1.1.2.2.2.2.2.1 s.1.1.1.2.2.2.2.2.2 (if bit then s.2.1.1.2 else s.2.1.1.1) s.1.2)
      E encBits := by
    have h := (hw₁.prod ((P.G₁.computableInPolyTime_smul.comp (hd.prod (hδ.prod hw₁))).prod
      (P.GT.computableInPolyTime_add.comp (hd.prod (hz.prod hmsg)))) :
      ComputableInPolyTime _ E encBB1CT).of_enc_eq (encD := encBits) fun _ => rfl
    exact h
  have hprep : ComputableInPolyTime (fun s : BB1Chosen P =>
      (bb1CallerOf P s.1, (s.2.1.2, bb1SimCTWord P s.1.1.1.2.1 s.1.1.1.2.2.2.2.2.1
        s.1.1.1.2.2.2.2.2.2 (if bit then s.2.1.1.2 else s.2.1.1.1) s.1.2), s.2.2))
      E (encBB1RunInput P) :=
    ((computableInPolyTime_bb1CallerOf P).comp hq).prod ((hc.snd'.prod hct).prod
      (ComputableInPolyTime.snd _ _).snd')
  have hrun := (isPPTOn_run_bb1SimHandler P hA.guess).preprocess hprep
  have hpost : ComputableInPolyTime
      (fun pair : BB1Chosen P × (Bool × List (List Bool)) =>
        pair.2.1 && !(pair.2.2.contains pair.1.1.1.2.1))
      (encProd E (encProd encBool (encList encBits))) encBool :=
    .bool_and' (ComputableInPolyTime.snd _ _).fst'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.contains
        (ComputableInPolyTime.snd _ _).snd' (ComputableInPolyTime.fst _ _).fst'.fst'.snd'.fst'))
  have hyes := hrun.bind_with
    (second := fun s out₂ => pure (out₂.1 && !(out₂.2.contains s.1.1.2.1))) hpost.isPPTOn
  have hno : IsPPTOn E encBool (fun _ : BB1Chosen P => (pure false : ProbComp Bool)) :=
    (ComputableInPolyTime.const false).isPPTOn
  have h := IsPPTOn.cond hcond hyes hno
  exact h.congr fun _ => rfl

/-- The message and guessing stages of `bb1SelectiveToDBDH` on words, after drawing `δ`. -/
private noncomputable def bb1ChooseStage (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (q : BB1Drawn P) :
    ProbComp Bool := do
  let out₁ ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (bb1SimHandler P (bb1CallerOf P q)))
    (A.choose q.1.1.1 q.1.2.2
      (bb1SimMPKWord P q.1.1.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2.1 q.2 q.1.2.1))).run []
  bb1GuessStage P isElemT A bit (q, out₁)

/-- `bb1SelectiveToDBDH` on words, after drawing the target. -/
private noncomputable def bb1TargetStage (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool)
    (p : BB1Word P × (List Bool × List Bool)) : ProbComp Bool :=
  if isCanonicalIdWord (P.G₀.order p.1.2.1) p.2.1 then do
    let δ ← P.G₀.sampleExp p.1.1 p.1.2.1
    bb1ChooseStage P isElemT A bit (p, δ)
  else return false

/-- `bb1SelectiveToDBDH` on the flat word layout of its input. -/
private noncomputable def bb1WordReduction (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (X : BB1Word P) :
    ProbComp Bool := do
  let t ← A.target X.1
  bb1TargetStage P isElemT A bit (X, t)

private theorem isPPTOn_bb1ChooseStage {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    IsPPTOn (encBB1Drawn P) encBool (bb1ChooseStage P isElemT A bit) := by
  let E := encBB1Drawn P
  have hX : ComputableInPolyTime (fun q : BB1Drawn P => q.1.1) E P.encWordDBDHInput :=
    (ComputableInPolyTime.fst _ _).fst'
  have hd : ComputableInPolyTime (fun q : BB1Drawn P => q.1.1.2.1) E P.G₀.encDesc :=
    hX.snd'.fst'
  have hu₁ : ComputableInPolyTime (fun q : BB1Drawn P => q.1.1.2.2.2.1) E encBits :=
    hX.snd'.snd'.snd'.fst'
  have hv₀ : ComputableInPolyTime (fun q : BB1Drawn P => q.1.1.2.2.2.2.1) E encBits :=
    hX.snd'.snd'.snd'.snd'.fst'
  have hδ : ComputableInPolyTime (fun q : BB1Drawn P => q.2) E encNat :=
    ComputableInPolyTime.snd _ _
  have ht : ComputableInPolyTime (fun q : BB1Drawn P => q.1.2.1) E encBits :=
    (ComputableInPolyTime.fst _ _).snd'.fst'
  have hstate : ComputableInPolyTime (fun q : BB1Drawn P => q.1.2.2) E encBits :=
    (ComputableInPolyTime.fst _ _).snd'.snd'
  have hord := PrimeOrderGroupFamily.computableInPolyTime_order_comp hd
  have hneg : ComputableInPolyTime (fun q : BB1Drawn P =>
      P.G₀.order q.1.1.2.1 - ofBits q.1.2.1 % P.G₀.order q.1.1.2.1) E encNat :=
    .binary_sub' hord (.binary_mod' (ComputableInPolyTime.bitsToNat.comp ht) hord)
  have hgen₁ := PrimeOrderGroupFamily.Companion.computableInPolyTime_encode_generator P.G₁ hd
  have hmpk : ComputableInPolyTime (fun q : BB1Drawn P =>
      bb1SimMPKWord P q.1.1.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2.1 q.2 q.1.2.1) E encBits := by
    have h := (hd.prod (hu₁.prod ((P.G₁.computableInPolyTime_add.comp (hd.prod
      ((P.G₁.computableInPolyTime_smul.comp (hd.prod (hneg.prod hu₁))).prod
        (P.G₁.computableInPolyTime_smul.comp (hd.prod (hδ.prod hgen₁)))))).prod
      (P.computableInPolyTime_pairEncoded.comp (hd.prod (hv₀.prod hu₁))))) :
      ComputableInPolyTime _ E (encBB1MPK P)).of_enc_eq (encD := encBits) fun _ => rfl
    exact h
  have hprep : ComputableInPolyTime (fun q : BB1Drawn P =>
      (bb1CallerOf P q, (q.1.2.2,
        bb1SimMPKWord P q.1.1.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2.1 q.2 q.1.2.1),
        ([] : List (List Bool)))) E (encBB1RunInput P) :=
    (computableInPolyTime_bb1CallerOf P).prod ((hstate.prod hmpk).prod
      (ComputableInPolyTime.const []))
  have hrun := (isPPTOn_run_bb1SimHandler P hA.choose).preprocess hprep
  have h := hrun.bind_with (second := fun q out₁ => bb1GuessStage P isElemT A bit (q, out₁))
    (isPPTOn_bb1GuessStage P hT hA bit)
  exact h.congr fun _ => rfl

private theorem isPPTOn_bb1TargetStage {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    IsPPTOn (encProd P.encWordDBDHInput (encProd encBits encBits)) encBool
      (bb1TargetStage P isElemT A bit) := by
  let E := encProd P.encWordDBDHInput (encProd encBits encBits)
  have hX : ComputableInPolyTime (fun p : BB1Word P × (List Bool × List Bool) => p.1) E
      P.encWordDBDHInput := ComputableInPolyTime.fst _ _
  have hd : ComputableInPolyTime (fun p : BB1Word P × (List Bool × List Bool) => p.1.2.1) E
      P.G₀.encDesc := hX.snd'.fst'
  have hn : ComputableInPolyTime (fun p : BB1Word P × (List Bool × List Bool) => p.1.1) E
      encUnary := hX.fst'
  have ht : ComputableInPolyTime (fun p : BB1Word P × (List Bool × List Bool) => p.2.1) E
      encBits := (ComputableInPolyTime.snd _ _).fst'
  have hcond : ComputableInPolyTime (fun p : BB1Word P × (List Bool × List Bool) =>
      isCanonicalIdWord (P.G₀.order p.1.2.1) p.2.1) E encBool :=
    computableInPolyTime_isCanonicalIdWord.comp
      ((PrimeOrderGroupFamily.computableInPolyTime_order_comp hd).prod ht)
  have hsample := P.G₀.isPPTOn_sampleExp hn hd
  have hyes := hsample.bind_with (second := fun p δ => bb1ChooseStage P isElemT A bit (p, δ))
    (isPPTOn_bb1ChooseStage P hT hA bit)
  have hno : IsPPTOn E encBool
      (fun _ : BB1Word P × (List Bool × List Bool) => (pure false : ProbComp Bool)) :=
    (ComputableInPolyTime.const false).isPPTOn
  have h := IsPPTOn.cond hcond hyes hno
  exact h.congr fun _ => rfl

private theorem isPPTOn_bb1WordReduction {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    IsPPTOn P.encWordDBDHInput encBool (bb1WordReduction P isElemT A bit) := by
  have hn : ComputableInPolyTime (fun X : BB1Word P => X.1) P.encWordDBDHInput encUnary :=
    ComputableInPolyTime.fst _ _
  have htarget := hA.target.preprocess hn
  have h := htarget.bind_with (second := fun X t => bb1TargetStage P isElemT A bit (X, t))
    (isPPTOn_bb1TargetStage P hT hA bit)
  exact h.congr fun _ => rfl

/-- **The Decision BDH reduction of `BB₁` is efficient** ([BonehBoyen2004]): for a
polynomial-time `G_T` membership test `isElemT` and a uniform strict (oracle) PPT selective
adversary `A`, the distinguisher `bb1SelectiveToDBDH P isElemT A bit` is uniform strict PPT. -/
theorem isPPT_bb1SelectiveToDBDH {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    (bb1SelectiveToDBDH P isElemT A bit).IsPPT := by
  have hmap : ComputableInPolyTime (fun x : P.DBDHInput =>
      ((x.secParam, x.groupParameters, P.G₀.encode _ x.leftZero, P.G₁.encode _ x.leftOne,
        P.G₀.encode _ x.rightZero, P.G₁.encode _ x.thirdOne,
        P.GT.encode _ x.candidateTarget) : BB1Word P))
      P.encDBDHInput P.encWordDBDHInput :=
    (ComputableInPolyTime.id' (encIn := P.encDBDHInput)).of_enc_eq fun x =>
      (P.encDBDHInput_apply x).symm
  have h := (isPPTOn_bb1WordReduction P hT hA bit).preprocess hmap
  exact h.congr fun _ => rfl

end Cslib.Crypto.BonehBoyenIBE
