/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Crypto.Computational.GGM.Security
public import CslibFrontier.Crypto.Computational.LWR
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Foundations.Data.ZMod.ModulusSwitch
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LWR Almost Key-Homomorphism, Random-Oracle PRF, and GGM PRF

This module formalizes three pseudorandom-function constructions from Learning With Rounding:

1. **Almost key-homomorphism** ([BonehLewiMontgomeryRaghunathan2013]): coordinatewise nearest
   rounding satisfies `⌊(p/q) · ⟨a, s₁⟩⌉ + ⌊(p/q) · ⟨a, s₂⟩⌉ - ⌊(p/q) · ⟨a, s₁ + s₂⟩⌉ ∈
   {-1, 0, 1}` modulo `p` (`lwr_modulusSwitch_almostAdd`, `lwr_almostKeyHomomorphic`).
2. **Random-oracle PRF security** ([BonehLewiMontgomeryRaghunathan2013],
   [BanerjeePeikertRosen2012]): for the keyed function `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉` on
   `inLen κ`-bit queries in the random-oracle model, `lwrRomWordDistinguisher` reduces every
   uniform strict oracle-PPT adversary making at most `Q κ` queries to `Q κ`-sample rank-`d κ`
   decision Module-LWR (`n = 1`), yielding both the concrete advantage bound
   (`lwrRomWordPRF_advantage_le`) and asymptotic security
   (`lwrRomWordPRF_secure_of_decisionModuleLWRWith`).
3. **Standard-model GGM PRF from fixed-matrix binary-secret LWR** ([GGM1986], Sections 3.2–3.3,
   Theorem 3; [BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 8): bit-packing
   `lwrPRG m q wp A` gives a deterministic polynomial-time length-doubling generator
   (`computableInPolyTime_lwrPRG`) whose GGM tree is a `PseudorandomFunction` under
   `FixedMatrixBinaryLWR` (`lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`).

## Main definitions

* `Cslib.Crypto.LWRRomAdversary`, `Cslib.Crypto.lwrRomWordOracle`,
  `Cslib.Crypto.lwrRomWordRealGame`, `Cslib.Crypto.lwrRomWordIdealGame`: word-level two-oracle
  (`H` on `false`, `O` on `true`) random-oracle PRF games for `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉`.
* `Cslib.Crypto.lwrRomWordDistinguisher`: uniform strict PPT `Q`-sample Module-LWR (`n = 1`)
  reduction lazily allocating slots to fresh random-oracle queries.
* `Cslib.Crypto.lwrBinarySecret`, `Cslib.Crypto.lwrPRGVec`, `Cslib.Crypto.lwrPackModPow2Vec`,
  `Cslib.Crypto.lwrPRG`, `Cslib.Crypto.lwrPRGOutputDist`: binary-secret LWR generator and its output
  distribution.
* `Cslib.Crypto.FixedMatrixBinaryLWR`: fixed-matrix binary-secret LWR pseudorandom-generator
  hardness assumption (`novel to this library`).

## Main results

* `Cslib.Crypto.lwr_modulusSwitch_almostAdd`, `Cslib.Crypto.lwr_almostKeyHomomorphic`: BLMR '13
  almost key-homomorphism over `ZMod p`.
* `Cslib.Crypto.isPPT_lwrRomWordDistinguisher`: uniform strict PPT certification of
  `lwrRomWordDistinguisher`.
* `Cslib.Crypto.lwrRomWordPRF_advantage_le`,
  `Cslib.Crypto.lwrRomWordPRF_secure_of_decisionModuleLWRWith`: concrete and asymptotic ROM PRF
  security from `DecisionModuleLWRWith`.
* `Cslib.Crypto.computableInPolyTime_lwrPRG`,
  `Cslib.Crypto.lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`:
  polynomial-time evaluation and GGM adaptive PRF security of `lwrPRG`.

## Deviations from [BanerjeePeikertRosen2012] and [BonehLewiMontgomeryRaghunathan2013]

* For `lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR`, `[BanerjeePeikertRosen2012]` Eq. (1.6)
  (printed p. 7 / PDF p. 8) defines `G_A(s) = ⌊A^t · s⌉_p` for a fresh random matrix `A`, whereas
  `FixedMatrixBinaryLWR` hardcodes a fixed polynomial-time computable matrix family `A κ` in
  `lwrPRG` so the deterministic generator depends only on the `κ`-bit seed; this fixed-matrix
  variant is therefore marked `novel to this library`.
* For the ROM PRF, queries are fixed-width `inLen κ`-bit words with `encList encNat` / `encNat`
  wire encodings (`lwrRomWordOracle`), rejecting malformed words with `[]`.

## References

* [A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and
  Lattices*][BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 (PDF p. 8) and Section 3,
  Definition 3.1, printed p. 11 (PDF p. 12 in the September 29, 2011 version).
* [D. Boneh, K. Lewi, H. Montgomery, A. Raghunathan, *Key Homomorphic PRFs and Their
  Applications*][BonehLewiMontgomeryRaghunathan2013].
* [O. Goldreich, S. Goldwasser, S. Micali, *How to Construct Random Functions*][GGM1986],
  Sections 3.2–3.3, Theorem 3.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal

/-! ### 1. BLMR '13 Almost Key-Homomorphism -/

section AlmostKeyHomomorphism

private theorem lwrRound_add_sub_mem (u v : ℚ) :
    round u + round v - round (u + v) ∈ ({(-1 : ℤ), 0, 1} : Set ℤ) := by
  have hu := abs_le.mp (abs_sub_round u)
  have hv := abs_le.mp (abs_sub_round v)
  have huv := abs_le.mp (abs_sub_round (u + v))
  set k : ℤ := round u + round v - round (u + v)
  have hkQ : (k : ℚ) = ((u + v) - round (u + v)) - (u - round u) - (v - round v) := by
    simp only [k]
    push_cast
    ring
  have h1 : (-2 : ℤ) < k := by exact_mod_cast (by linarith : (-2 : ℚ) < k)
  have h2 : k < (2 : ℤ) := by exact_mod_cast (by linarith : (k : ℚ) < 2)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Coordinatewise almost-additivity of `ZMod.modulusSwitch`: the rounding discrepancy lies in
`{-1, 0, 1} ⊆ ZMod p` ([BonehLewiMontgomeryRaghunathan2013]). -/
theorem lwr_modulusSwitch_almostAdd {q p : ℕ} (hq : q ≠ 0) (x y : ZMod q) :
    (ZMod.modulusSwitch p x + ZMod.modulusSwitch p y - ZMod.modulusSwitch p (x + y) : ZMod p) ∈
      ({(-1 : ZMod p), 0, 1} : Set (ZMod p)) := by
  rw [← ZMod.coe_valMinAbs x, ← ZMod.coe_valMinAbs y, ← Int.cast_add,
    ZMod.modulusSwitch_intCast hq, ZMod.modulusSwitch_intCast hq, ZMod.modulusSwitch_intCast hq]
  set a : ℤ := x.valMinAbs
  set b : ℤ := y.valMinAbs
  rw [show (p : ℚ) / q * ((a + b : ℤ) : ℚ) = (p : ℚ) / q * a + (p : ℚ) / q * b by
      push_cast; ring,
    ← Int.cast_add, ← Int.cast_sub]
  have hmem := lwrRound_add_sub_mem ((p : ℚ) / q * a) ((p : ℚ) / q * b)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
  rcases hmem with h | h | h <;> simp [h]

/-- **BLMR '13 Almost Key-Homomorphism** ([BonehLewiMontgomeryRaghunathan2013]): for all
`s₁, s₂, a : Fin d → ZMod q` (`q ≠ 0`),
`⌊(p/q) · ⟨a, s₁⟩⌉ + ⌊(p/q) · ⟨a, s₂⟩⌉ - ⌊(p/q) · ⟨a, s₁ + s₂⟩⌉ ∈ {-1, 0, 1} ⊆ ZMod p`. -/
theorem lwr_almostKeyHomomorphic {d q p : ℕ} (hq : q ≠ 0) (s₁ s₂ a : Fin d → ZMod q) :
    (ZMod.modulusSwitch p (a ⬝ᵥ s₁) + ZMod.modulusSwitch p (a ⬝ᵥ s₂) -
      ZMod.modulusSwitch p (a ⬝ᵥ (s₁ + s₂)) : ZMod p) ∈
      ({(-1 : ZMod p), 0, 1} : Set (ZMod p)) := by
  rw [dotProduct_add]
  exact lwr_modulusSwitch_almostAdd hq (a ⬝ᵥ s₁) (a ⬝ᵥ s₂)

end AlmostKeyHomomorphism

/-! ### 2. BLMR '13 Random-Oracle PRF Security -/

section ROMPRF

/-- Adaptive word-level adversary with a unary security parameter, auxiliary word, and two channels:
`false` queries the random oracle `H(x)` and `true` queries the keyed/ideal oracle `O(x)`. -/
abbrev LWRRomAdversary : Type := ℕ → List Bool → WordOracleComp Bool Bool

/-- Word-level two-oracle interface for `H : BitString inLen → Fin d → ZMod q` (on channel `false`)
and `O : BitString inLen → ZMod p` (on channel `true`). Valid queries are `inLen`-bit words;
malformed queries receive `[]`. -/
@[expose] def lwrRomWordOracle (inLen d q p : ℕ) (H : BitString inLen → Fin d → ZMod q)
    (O : BitString inLen → ZMod p) : Bool × List Bool → List Bool
  | (false, x) =>
    if x.length = inLen then
      encList encNat (List.ofFn fun j => (H (BitString.ofList inLen x) j).val)
    else []
  | (true, x) =>
    if x.length = inLen then encNat (O (BitString.ofList inLen x)).val else []

/-- Real ROM PRF game for `F_s(x) = ZMod.modulusSwitch (p κ) (H x ⬝ᵥ s)` on `inLen κ`-bit inputs
([BonehLewiMontgomeryRaghunathan2013]). -/
@[expose] noncomputable def lwrRomWordRealGame (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ) : Game :=
  (secretLaw κ).bind fun s =>
    (PMF.uniformOfFintype (BitString (inLen κ) → Fin (d κ) → ZMod (q κ))).bind fun H =>
      ProbComp.eval ((A κ []).run fun req =>
        pure (lwrRomWordOracle (inLen κ) (d κ) (q κ) (p κ) H
          (fun x => ZMod.modulusSwitch (p κ) (H x ⬝ᵥ s)) req))

/-- Ideal ROM PRF game: independent uniform random oracle `H` and uniform random function `F`
([BonehLewiMontgomeryRaghunathan2013]). -/
@[expose] noncomputable def lwrRomWordIdealGame (d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    [∀ κ, NeZero (p κ)] (A : LWRRomAdversary) (κ : ℕ) : Game :=
  (PMF.uniformOfFintype (BitString (inLen κ) → Fin (d κ) → ZMod (q κ))).bind fun H =>
    (PMF.uniformOfFintype (BitString (inLen κ) → ZMod (p κ))).bind fun F =>
      ProbComp.eval ((A κ []).run fun req =>
        pure (lwrRomWordOracle (inLen κ) (d κ) (q κ) (p κ) H F req))

private def lwrRomWordCacheStep (inLen : ℕ) (rows : List (List ℕ)) (flat : List ℕ)
    (req : Bool × List Bool) (cache : List (List Bool × ℕ)) :
    List Bool × List (List Bool × ℕ) :=
  if req.2.length == inLen then
    match cache.lookup req.2 with
    | some slot =>
      (if req.1 then encNat (flat.getD slot 0) else encList encNat (rows.getD slot []), cache)
    | none =>
      let slot := cache.length
      if slot < flat.length then
        (if req.1 then encNat (flat.getD slot 0) else encList encNat (rows.getD slot []),
          (req.2, slot) :: cache)
      else ([], cache)
  else ([], cache)

/-- Module-LWR (`n = 1`) distinguisher lazily allocating sequential sample slots in `(rows, flat)`
to fresh random-oracle queries of `A`. -/
def lwrRomWordDistinguisher (Q d q p inLen : ℕ → ℕ) (A : LWRRomAdversary) :
    ModuleLWR.Distinguisher Q d (fun _ => 1) q p :=
  fun κ mat b =>
    let pair := ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (mat, b))
    let rows := (Decoder.list (Decoder.list Decoder.nat)).decode pair.1
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
        (fun req cache => pure (lwrRomWordCacheStep (inLen κ) rows pair.2 req cache)))
      (A κ [])).run []

private theorem length_le_encList_nat (l : List ℕ) : l.length ≤ (encList encNat l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, encList_cons, List.length_append, length_delimit]
    omega

private theorem length_flat_le_encInput {Q d q p : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    [∀ κ, NeZero (p κ)] (x : ModuleLWR.Input Q d (fun _ => 1) q p) :
    (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).2.length ≤
      (ModuleLWR.encInput Q d (fun _ => 1) q p x).length := by
  have hdec : (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).2 =
      List.ofFn fun c : Fin (Q x.secParam * 1) => (flattenPolyVec x.target c).val := by
    rw [ModuleLWR.encodeSample, ModuleLWE.sampleDecoder.decode_enc]
  have h1 := length_le_encList_nat
    (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).2
  have h2 : (encList encNat (List.ofFn fun c : Fin (Q x.secParam * 1) =>
        (flattenPolyVec x.target c).val)).length ≤
      (ModuleLWR.encodeSample (x.matrix, x.target)).length := by
    simp only [ModuleLWR.encodeSample, encProd, encBits, id_eq, Function.Embedding.coe_refl,
      Function.Embedding.coeFn_mk, List.length_append]
    omega
  have h3 : (ModuleLWR.encodeSample (x.matrix, x.target)).length ≤
      (ModuleLWR.encInput Q d (fun _ => 1) q p x).length := by
    simp only [ModuleLWR.encInput, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      ModuleLWR.Input.words, encProd, encBits, id_eq, Function.Embedding.coe_refl,
      List.length_append]
    omega
  rw [hdec] at h1 ⊢
  omega

private theorem lwrRomWordDistinguisher_entry_le
    {Q d q p : ℕ → ℕ} [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (inLen : ℕ → ℕ) (x : ModuleLWR.Input Q d (fun _ => 1) q p)
    (req : Bool × List Bool) (cache : List (List Bool × ℕ))
    {res : List Bool × List (List Bool × ℕ)}
    (hres : res = lwrRomWordCacheStep (inLen x.secParam)
      ((Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).1)
      (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).2
      req cache) :
    res.2 = cache ∨ ∃ entry,
      res.2 = entry :: cache ∧
        (encProd encBits encUnary entry).length ≤
          2 * req.2.length + (ModuleLWR.encInput Q d (fun _ => 1) q p x).length + 4 := by
  subst hres
  dsimp only [lwrRomWordCacheStep]
  by_cases hlen : (req.2.length == inLen x.secParam) = true
  · simp only [hlen, ↓reduceIte]
    rcases cache.lookup req.2 with _ | slot
    · by_cases hslot : cache.length < (ModuleLWE.sampleDecoder.decode
          (ModuleLWR.encodeSample (x.matrix, x.target))).2.length
      · simp only [hslot, ↓reduceIte]
        refine Or.inr ⟨(req.2, cache.length), rfl, ?_⟩
        have hflat := length_flat_le_encInput x
        have hlenEntry : (encProd encBits encUnary (req.2, cache.length)).length =
            2 * req.2.length + 1 + cache.length := by
          simp only [encProd, encBits, encUnary_apply, id_eq, Function.Embedding.coe_refl,
            Function.Embedding.coeFn_mk, List.length_append, length_delimit, List.length_replicate]
        omega
      · simp [hslot]
    · simp
  · simp [hlen]

/-- Every uniform strict oracle-PPT adversary induces a uniform strict PPT `ModuleLWR` (`n = 1`)
distinguisher `lwrRomWordDistinguisher`. -/
theorem isPPT_lwrRomWordDistinguisher (Q d q p inLen : ℕ → ℕ)
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    {A : LWRRomAdversary} (hA : IsOraclePPT encBool A) :
    (lwrRomWordDistinguisher Q d q p inLen A).IsPPT := by
  let encCaller := ModuleLWR.encInput Q d (fun _ => 1) q p
  let encCache := encList (encProd encBits encUnary)
  have hwords : ComputableInPolyTime ModuleLWR.Input.words encCaller (encProd encUnary encBits) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hκ : ComputableInPolyTime ModuleLWR.Input.secParam encCaller encUnary := hwords.fst'
  have hpair : ComputableInPolyTime (fun x : ModuleLWR.Input Q d (fun _ => 1) q p =>
      ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target)))
      encCaller (encProd encBits (encList encNat)) :=
    (Decoder.computableInPolyTime ModuleLWE.sampleDecoder).comp hwords.snd'
  have hrows : ComputableInPolyTime (fun x : ModuleLWR.Input Q d (fun _ => 1) q p =>
      (Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).1)
      encCaller (encList (encList encNat)) :=
    (Decoder.computableInPolyTime (Decoder.list (Decoder.list Decoder.nat))).comp hpair.fst'
  let encCall := encHandlerCall encCaller encBool encCache
  have hstepPoly : ComputableInPolyTime
      (fun u : ModuleLWR.Input Q d (fun _ => 1) q p × (Bool × List Bool) ×
          List (List Bool × ℕ) =>
        lwrRomWordCacheStep (inLen u.1.secParam)
          ((Decoder.list (Decoder.list Decoder.nat)).decode
            (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (u.1.matrix, u.1.target))).1)
          (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (u.1.matrix, u.1.target))).2
          u.2.1 u.2.2)
      encCall (encProd encBits encCache) := by
    have _ := hκ
    have _ := hinLen
    have _ := hrows
    have _ := hpair.snd'
    realize_ppt [lwrRomWordCacheStep]
  exact (IsOraclePPTOn.run_interpret_preprocess_of_cons_le
    (input := encCaller) (operationEncoding := encBool)
    (entryEncoding := encProd encBits encUnary)
    (prepare := fun x => (x.secParam, []))
    (initial := fun _ => ([] : List (List Bool × ℕ)))
    (entryBound := fun x w => 2 * w.length + (encCaller x).length + 4)
    (handler := fun x req cache => pure (lwrRomWordCacheStep (inLen x.secParam)
      ((Decoder.list (Decoder.list Decoder.nat)).decode
        (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).1)
      (ModuleLWE.sampleDecoder.decode (ModuleLWR.encodeSample (x.matrix, x.target))).2
      req cache))
    hA.on (hκ.prod (ComputableInPolyTime.const [])) hstepPoly.isPPTOn
      (ComputableInPolyTime.const [])
    (by growth_poly) (fun x req cache res hres =>
      lwrRomWordDistinguisher_entry_le inLen x req cache
        (by simpa only [ProbComp.eval_pure, PMF.mem_support_pure_iff] using hres))).map
    (ComputableInPolyTime.fst _ _)

private abbrev LWRRomSpec (X : Type) (d q p : ℕ) : X ⊕ X → Type :=
  Sum.rec (motive := fun _ => Type) (fun _ => Fin d → ZMod q) (fun _ => ZMod p)

private def lwrAllocOracle {X V : Type} [DecidableEq X] {Q : ℕ}
    (defaultV : V) (samples : Fin Q → V) (x : X) :
    StateT (ℕ × (X → Option (Fin Q))) ProbComp V := fun st =>
  match st.2 x with
  | some i => pure (samples i, st)
  | none =>
    if h : st.1 < Q then
      pure (samples ⟨st.1, h⟩, (st.1 + 1, Function.update st.2 x (some ⟨st.1, h⟩)))
    else pure (defaultV, st)

private def lwrRomLift {X : Type} {d q p : ℕ} {α : Type}
    (A : ProbOracleComp (LWRRomSpec X d q p) α) :
    ProbOracleComp (fun _ : X => (Fin d → ZMod q) × ZMod p) α :=
  ProbOracleComp.simulate (fun
    | Sum.inl x => (fun pair : (Fin d → ZMod q) × ZMod p => pair.1) <$> ProbOracleComp.query x
    | Sum.inr x => (fun pair : (Fin d → ZMod q) × ZMod p => pair.2) <$> ProbOracleComp.query x) A

private def lwrWordToTyped (inLen d q p : ℕ) :
    Bool × List Bool → ProbOracleComp (LWRRomSpec (BitString inLen) d q p) (List Bool)
  | (false, x) =>
    if x.length = inLen then
      (fun v : Fin d → ZMod q => encList encNat (List.ofFn fun j => (v j).val)) <$>
        ProbOracleComp.query (Sum.inl (BitString.ofList inLen x))
    else pure []
  | (true, x) =>
    if x.length = inLen then
      (fun y : ZMod p => encNat y.val) <$>
        ProbOracleComp.query (Sum.inr (BitString.ofList inLen x))
    else pure []

private theorem isQueryBounded_simulate_lwrWordToTyped {inLen d q p : ℕ}
    {prog : WordOracleComp Bool Bool} {Q : ℕ} (hQ : prog.IsQueryBounded Q) :
    (ProbOracleComp.simulate (lwrWordToTyped inLen d q p) prog).IsQueryBounded Q := by
  rw [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine hQ.interpret ?_
  rintro (n | ⟨b, x⟩)
  · exact ProbOracleComp.IsQueryBounded.sample _
  · cases b <;> simp only [lwrWordToTyped] <;> split_ifs
    · exact (OracleComp.IsCostBounded.query
          (spec := probOracleSpec (LWRRomSpec (BitString inLen) d q p))
          (Sum.inr (Sum.inl (BitString.ofList inLen x)))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 1
    · exact (OracleComp.IsCostBounded.query
          (spec := probOracleSpec (LWRRomSpec (BitString inLen) d q p))
          (Sum.inr (Sum.inr (BitString.ofList inLen x)))).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ 1

private theorem lwrRomLift_isQueryBounded {X : Type} {d q p Q : ℕ}
    {A : ProbOracleComp (LWRRomSpec X d q p) Bool} (hQ : A.IsQueryBounded Q) :
    (lwrRomLift A).IsQueryBounded Q := by
  rw [lwrRomLift, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  refine hQ.interpret ?_
  rintro (n | (x | x))
  · exact ProbOracleComp.IsQueryBounded.sample _
  · simpa using ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : X => (Fin d → ZMod q) × ZMod p) x
  · simpa using ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : X => (Fin d → ZMod q) × ZMod p) x

private noncomputable def lwrCompleteFrom {Q : ℕ} {V : Type} [Finite V]
    (dist : PMF V) (k : ℕ) (pre : Fin Q → V) : PMF (Fin Q → V) :=
  PMF.pi fun i : Fin Q => if i.val < k then PMF.pure (pre i) else dist

private theorem lwrCompleteFrom_update {Q : ℕ} {V : Type}
    (dist : PMF V) {k : ℕ} (hkt : k < Q) (pre : Fin Q → V) (v : V) :
    Function.update (fun i : Fin Q => if i.val < k then PMF.pure (pre i) else dist)
      ⟨k, hkt⟩ (PMF.pure v) =
    fun i : Fin Q =>
      if i.val < k + 1 then PMF.pure (Function.update pre ⟨k, hkt⟩ v i) else dist := by
  funext i
  by_cases hij : i = ⟨k, hkt⟩
  · subst hij
    simp
  · have : i.val ≠ k := fun h => hij (Fin.ext h)
    simp [Function.update_of_ne hij, show (i.val < k + 1) ↔ (i.val < k) by omega]

private theorem lwrAlloc_cache_update {X V : Type} [DecidableEq X] {Q k : ℕ}
    (hkt : k < Q) {idx : X → Option (Fin Q)} (hdom : ∀ y i, idx y = some i → i.val < k)
    (pre : Fin Q → V) (x : X) (v : V) :
    (fun y => (Function.update idx x (some ⟨k, hkt⟩) y).map (Function.update pre ⟨k, hkt⟩ v)) =
      Function.update (fun y => (idx y).map pre) x (some v) := by
  funext y
  by_cases hyx : y = x
  · subst hyx
    simp
  · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
    cases hiy : idx y with
    | none => rfl
    | some i =>
      have hij : i ≠ ⟨k, hkt⟩ := fun h => by
        have := hdom y i hiy
        rw [h] at this
        exact lt_irrefl k this
      simp [Function.update_of_ne hij]

private theorem lwrAlloc_bind_some {X V α : Type} [DecidableEq X] [Finite V] {Q k : ℕ}
    (defaultV : V) (dist : PMF V) (idx : X → Option (Fin Q)) (pre : Fin Q → V)
    {x : X} {i : Fin Q} (hix : idx x = some i) (hik : i.val < k)
    (F : (Fin Q → V) → V × (ℕ × (X → Option (Fin Q))) → PMF α) :
    (lwrCompleteFrom dist k pre).bind (fun samples =>
      (ProbComp.eval (lwrAllocOracle defaultV samples x (k, idx))).bind (F samples)) =
      (lwrCompleteFrom dist k pre).bind (fun samples => F samples (pre i, k, idx)) := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun samples => ?_
  by_cases hs : samples ∈ (lwrCompleteFrom dist k pre).support
  · have hsi : samples i = pre i := by
      simpa [lwrCompleteFrom, hik] using (PMF.mem_support_pi_iff _ _).mp hs i
    simp [lwrAllocOracle, hix, hsi]
  · simp [(PMF.apply_eq_zero_iff _ _).mpr hs]

private theorem lwrAlloc_eq_lazy {X V α : Type} [DecidableEq X] [Finite V] {Q : ℕ}
    (defaultV : V) (dist : PMF V) {prog : ProbOracleComp (fun _ : X => V) α} {rem : ℕ}
    (hrem : prog.IsQueryBounded rem) :
    ∀ (k : ℕ) (idx : X → Option (Fin Q)) (pre : Fin Q → V),
      k + rem ≤ Q → (∀ x i, idx x = some i → i.val < k) →
      (lwrCompleteFrom dist k pre).bind (fun samples =>
          (ProbOracleComp.runWith (fun x st => ProbComp.eval (lwrAllocOracle defaultV samples x st))
            prog (k, idx)).map Prod.fst) =
        (ProbOracleComp.runWith (RandomOracle.answer fun _ => dist) prog
          (fun x => (idx x).map pre)).map Prod.fst := by
  let runA (samples : Fin Q → V) (p : ProbOracleComp (fun _ : X => V) α) st : PMF α :=
    (ProbOracleComp.runWith (fun x s => ProbComp.eval (lwrAllocOracle defaultV samples x s))
      p st).map Prod.fst
  induction hrem with
  | pure a _ =>
    intro k idx pre _ _
    simp [ProbOracleComp.runWith_pure, PMF.bind_const]
  | liftBind q cont n _ ih =>
    intro k idx pre hk hdom
    cases q with
    | inl m =>
      simp only [(ProbOracleComp.sample_unifFin m).symm, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbComp.eval_unifFin, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      rw [PMF.bind_comm]
      exact congrArg (PMF.bind _) (funext fun r => ih r k idx pre (by simp at hk; omega) hdom)
    | inr x =>
      have hq : (OracleComp.query (Sum.inr x) : ProbOracleComp (fun _ : X => V) V) =
          ProbOracleComp.query x := rfl
      simp only [hq, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
      cases hix : idx x with
      | some i =>
        rw [lwrAlloc_bind_some defaultV dist idx pre hix (hdom x i hix)
            (fun samples res => runA samples (cont res.1) res.2),
          ih (pre i) k idx pre (by simp at hk; omega) hdom]
        simp [RandomOracle.answer, hix]
      | none =>
        have hkt : k < Q := by simp at hk; omega
        let j : Fin Q := ⟨k, hkt⟩
        rw [show (lwrCompleteFrom dist k pre).bind (fun s =>
              (ProbComp.eval (lwrAllocOracle defaultV s x (k, idx))).bind fun res =>
                runA s (cont res.1) res.2) =
              (lwrCompleteFrom dist k pre).bind (fun s =>
                runA s (cont (s j)) (k + 1, Function.update idx x (some j))) from
            congrArg (PMF.bind _) (funext fun s => by simp [runA, lwrAllocOracle, hix, hkt, j]),
          lwrCompleteFrom, ← PMF.bind_pi_update (F := fun v s =>
            runA s (cont v) (k + 1, Function.update idx x (some j))) _ j]
        simp only [j, lt_self_iff_false, ite_false, RandomOracle.answer, hix, Option.map_none,
          PMF.bind_map, Function.comp_def]
        refine congrArg (PMF.bind dist) (funext fun v => ?_)
        rw [lwrCompleteFrom_update dist hkt pre v, ← lwrAlloc_cache_update hkt hdom pre x v]
        refine ih v (k + 1) _ (Function.update pre ⟨k, hkt⟩ v)
          (by simp at hk; omega) fun y i hy => ?_
        by_cases hyx : y = x
        · subst hyx
          simp only [Function.update_self, Option.some.injEq] at hy
          subst hy
          simp
        · rw [Function.update_of_ne hyx] at hy
          exact Nat.lt_succ_of_lt (hdom y i hy)

private theorem lwrRom_alloc_eq_eager {X : Type} [Fintype X] [DecidableEq X] {Q d q p : ℕ}
    [NeZero q] [NeZero p] (A : ProbOracleComp (LWRRomSpec X d q p) Bool) (hQ : A.IsQueryBounded Q)
    (dist : PMF ((Fin d → ZMod q) × ZMod p)) :
    (PMF.pi fun _ : Fin Q => dist).bind (fun samples =>
      ProbComp.eval (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (lwrAllocOracle (0, 0) samples)) (lwrRomLift A)).run (0, fun _ => none))) =
    (PMF.pi fun _ : X => dist).bind (fun table =>
      ProbComp.eval (A.run fun
        | Sum.inl x => pure (table x).1
        | Sum.inr x => pure (table x).2)) := by
  have h1 := lwrAlloc_eq_lazy (X := X) (Q := Q) ((0 : Fin d → ZMod q), (0 : ZMod p)) dist
    (lwrRomLift_isQueryBounded hQ) 0 (fun _ => none) (fun _ => (0, 0))
    (by omega) (fun _ _ h => by simp at h)
  simp only [lwrCompleteFrom, Nat.not_lt_zero, ite_false, Option.map_none] at h1
  simp only [ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith]
  rw [h1, ← RandomOracle.interpret_prob_eq_lazy (fun _ : X => dist) (lwrRomLift A)]
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  have hpure : (fun x => PMF.pure (table x)) = (fun x => ProbComp.eval (pure (table x))) := rfl
  rw [hpure, ← ProbOracleComp.eval_run, lwrRomLift, ProbOracleComp.run_simulate]
  congr 2
  funext r
  cases r <;> simp

private theorem decode_encodeMatrix_one_getD {Q d q : ℕ}
    (mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q)) (slot : ℕ) (hslot : slot < Q) :
    ((Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix mat)).getD slot [] =
      List.ofFn fun j : Fin d => (mat ⟨slot, hslot⟩ j 0).val := by
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc]
  have hsl : slot < Q * 1 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hsl, dite_true, Option.getD_some]
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hj' : j < d := by simpa using hj
  have hi : (⟨slot, hsl⟩ : Fin (Q * 1)) = finProdFinEquiv (⟨slot, hslot⟩, 0) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  have hjFin : (⟨j, by omega⟩ : Fin (d * 1)) = finProdFinEquiv (⟨j, hj'⟩, 0) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  simp [hi, hjFin, expandModuleMatrix_apply, rotMatrix]

private theorem flatten_one_getD {Q p : ℕ}
    (b : Fin Q → Fin 1 → ZMod p) (slot : ℕ) (hslot : slot < Q) :
    (List.ofFn fun c : Fin (Q * 1) => (flattenPolyVec b c).val).getD slot 0 =
      (b ⟨slot, hslot⟩ 0).val := by
  have hsl : slot < Q * 1 := by omega
  have hc : (⟨slot, hsl⟩ : Fin (Q * 1)) = finProdFinEquiv (⟨slot, hslot⟩, 0) :=
    Fin.ext (by simp [finProdFinEquiv_apply_val])
  simp [List.getD_eq_getElem?_getD, hslot, hc, flattenPolyVec_apply]

private theorem lwrRomLift_wordToTyped_false {inLen d q p : ℕ} {req : List Bool}
    (hlen : req.length = inLen) :
    lwrRomLift (lwrWordToTyped inLen d q p (false, req)) =
      (fun pair : (Fin d → ZMod q) × ZMod p =>
          encList encNat (List.ofFn fun j => (pair.1 j).val)) <$>
        ProbOracleComp.query (BitString.ofList inLen req) := by
  dsimp only [lwrRomLift, lwrWordToTyped]
  simp only [hlen, ↓reduceIte]
  rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  dsimp only
  rw [Functor.map_map]

private theorem lwrRomLift_wordToTyped_true {inLen d q p : ℕ} {req : List Bool}
    (hlen : req.length = inLen) :
    lwrRomLift (lwrWordToTyped inLen d q p (true, req)) =
      (fun pair : (Fin d → ZMod q) × ZMod p => encNat pair.2.val) <$>
        ProbOracleComp.query (BitString.ofList inLen req) := by
  dsimp only [lwrRomLift, lwrWordToTyped]
  simp only [hlen, ↓reduceIte]
  rw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  dsimp only
  rw [Functor.map_map]

private theorem lwrRomLift_wordToTyped_invalid {inLen d q p : ℕ} {op : Bool} {req : List Bool}
    (hlen : req.length ≠ inLen) :
    lwrRomLift (lwrWordToTyped inLen d q p (op, req)) = pure [] := by
  cases op <;> simp [lwrRomLift, lwrWordToTyped, hlen]

private theorem lwrRomLift_simulate_query_bind {inLen d q p : ℕ} (op : Bool) (req : List Bool)
    (cont : List Bool → WordOracleComp Bool Bool) :
    lwrRomLift (ProbOracleComp.simulate (lwrWordToTyped inLen d q p)
        (ProbOracleComp.query (op, req) >>= cont)) =
      (lwrRomLift (lwrWordToTyped inLen d q p (op, req))) >>= fun r =>
        lwrRomLift (ProbOracleComp.simulate (lwrWordToTyped inLen d q p) (cont r)) := by
  simp only [lwrRomLift, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query]

private theorem lwrRomWordCache_reply_eq {Q d q p : ℕ}
    (mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q)) (b : Fin Q → Fin 1 → ZMod p)
    (op : Bool) (slot : ℕ) (hslot : slot < Q) :
    let rows := (Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix mat)
    let flat := List.ofFn fun c : Fin (Q * 1) => (flattenPolyVec b c).val
    (if op then encNat (flat.getD slot 0) else encList encNat (rows.getD slot [])) =
      (if op then encNat (b ⟨slot, hslot⟩ 0).val
        else encList encNat (List.ofFn fun j => (mat ⟨slot, hslot⟩ j 0).val)) := by
  cases op
  · dsimp only
    rw [decode_encodeMatrix_one_getD mat slot hslot]
    rfl
  · dsimp only
    rw [flatten_one_getD b slot hslot]
    rfl

private theorem lwrRomWordCache_inv1_cons {inLen : ℕ} {req : List Bool}
    {cache : List (List Bool × ℕ)} (hlen : req.length = inLen)
    (hinv1 : ∀ x s, cache.lookup x = some s → x.length = inLen ∧ s < cache.length) :
    ∀ x s, ((req, cache.length) :: cache).lookup x = some s →
      x.length = inLen ∧ s < cache.length + 1 := by
  intro x s hx
  simp only [List.lookup_cons] at hx
  cases hxr : (x == req) <;> simp only [hxr] at hx
  · exact ⟨(hinv1 x s hx).1, Nat.lt_succ_of_lt (hinv1 x s hx).2⟩
  · simp only [Option.some.injEq] at hx
    subst hx
    exact ⟨(beq_iff_eq.mp hxr) ▸ hlen, by simp⟩

private theorem lwrRomWordCache_inv2_cons {inLen Q : ℕ} {req : List Bool}
    {cache : List (List Bool × ℕ)} {idx : BitString inLen → Option (Fin Q)}
    (hlen : req.length = inLen) (hslotQ : cache.length < Q)
    (hinv2 : ∀ y : BitString inLen, idx y =
      (cache.lookup (List.ofFn y)).bind fun s =>
        if h : s < Q then some ⟨s, h⟩ else none) :
    let y := BitString.ofList inLen req
    ∀ z : BitString inLen, Function.update idx y (some ⟨cache.length, hslotQ⟩) z =
      (((req, cache.length) :: cache).lookup (List.ofFn z)).bind fun s =>
        if h : s < Q then some ⟨s, h⟩ else none := by
  intro y z
  simp only [List.lookup_cons]
  by_cases hz : z = y
  · subst hz
    simp [y, BitString.ofFn_ofList hlen, hslotQ]
  · have hne : (List.ofFn z == req) = false := beq_false_of_ne fun heq => hz <| by
      simpa only [BitString.ofList_ofFn] using congrArg (BitString.ofList inLen) heq
    simp [Function.update_of_ne hz, hne, hinv2 z]

private theorem lwrRomLift_wordToTyped_query {inLen d q p : ℕ} {op : Bool} {req : List Bool}
    (hlen : req.length = inLen) :
    lwrRomLift (lwrWordToTyped inLen d q p (op, req)) =
      (fun pair : (Fin d → ZMod q) × ZMod p =>
        if op then encNat pair.2.val
        else encList encNat (List.ofFn fun j => (pair.1 j).val)) <$>
        ProbOracleComp.query (BitString.ofList inLen req) := by
  cases op
  · exact lwrRomLift_wordToTyped_false hlen
  · exact lwrRomLift_wordToTyped_true hlen

private theorem lwrRomWordCache_eq_alloc {inLen Q d q p : ℕ}
    (mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q)) (b : Fin Q → Fin 1 → ZMod p)
    {prog : WordOracleComp Bool Bool} {rem : ℕ} (hrem : prog.IsQueryBounded rem) :
    let rows := (Decoder.list (Decoder.list Decoder.nat)).decode (ModuleSIS.encodeMatrix mat)
    let flat := List.ofFn fun c : Fin (Q * 1) => (flattenPolyVec b c).val
    let samples : Fin Q → (Fin d → ZMod q) × ZMod p := fun i => (fun j => mat i j 0, b i 0)
    ∀ (cache : List (List Bool × ℕ)) (idx : BitString inLen → Option (Fin Q)),
      cache.length + rem ≤ Q →
      (∀ x s, cache.lookup x = some s → x.length = inLen ∧ s < cache.length) →
      (∀ y : BitString inLen, idx y =
        (cache.lookup (List.ofFn y)).bind fun s =>
          if h : s < Q then some ⟨s, h⟩ else none) →
      (ProbOracleComp.runWith (fun req st => PMF.pure (lwrRomWordCacheStep inLen rows flat req st))
        prog cache).map Prod.fst =
      (ProbOracleComp.runWith (fun x st =>
          ProbComp.eval (lwrAllocOracle (0, 0) samples x st))
        (lwrRomLift (ProbOracleComp.simulate (lwrWordToTyped inLen d q p) prog))
        (cache.length, idx)).map Prod.fst := by
  intro rows flat samples
  have hflatLen : flat.length = Q := by simp [flat]
  induction hrem with
  | pure a _ => intro cache idx _ _ _; simp [ProbOracleComp.runWith_pure, lwrRomLift]
  | liftBind req cont n _ ih =>
    intro cache idx hk hinv1 hinv2
    cases req with
    | inl m =>
      simp only [(ProbOracleComp.sample_unifFin m).symm, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, lwrRomLift, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_sample, ProbComp.eval_unifFin, PMF.map_bind, PMF.bind_map,
        Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun r =>
        ih r cache idx (by simp at hk; omega) hinv1 hinv2)
    | inr request =>
      rcases request with ⟨op, req⟩
      have hq : (OracleComp.query (Sum.inr (op, req)) : WordOracleComp Bool (List Bool)) =
          ProbOracleComp.query (op, req) := rfl
      rw [hq]
      conv_lhs => rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.pure_bind]
      conv_rhs => rw [lwrRomLift_simulate_query_bind]
      by_cases hlen : req.length = inLen
      · let y := BitString.ofList inLen req
        conv_rhs => rw [lwrRomLift_wordToTyped_query hlen, ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
        cases hlook : cache.lookup req with
        | some slot =>
          have hslotQ : slot < Q := by have := (hinv1 req slot hlook).2; simp at hk; omega
          have hidx : idx y = some ⟨slot, hslotQ⟩ := by
            rw [hinv2 y, BitString.ofFn_ofList hlen, hlook]; simp [hslotQ]
          have hstep : lwrRomWordCacheStep inLen rows flat (op, req) cache =
              (if op then encNat (samples ⟨slot, hslotQ⟩).2.val
                else encList encNat (List.ofFn fun j => ((samples ⟨slot, hslotQ⟩).1 j).val),
                cache) := by
            simp only [lwrRomWordCacheStep, beq_iff_eq, hlen, ite_true, hlook, samples]
            dsimp only [rows, flat]
            rw [lwrRomWordCache_reply_eq mat b op slot hslotQ]
          have hstepR : ProbComp.eval (lwrAllocOracle (0, 0) samples y (cache.length, idx)) =
              PMF.pure (samples ⟨slot, hslotQ⟩, cache.length, idx) := by
            simp only [lwrAllocOracle, hidx, ProbComp.eval_pure]
          rw [hstep, hstepR]
          simp only [PMF.bind_map, PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq]
          exact ih _ cache idx (by simp at hk; omega) hinv1 hinv2
        | none =>
          have hslotQ : cache.length < Q := by simp at hk; omega
          have hidx : idx y = none := by rw [hinv2 y, BitString.ofFn_ofList hlen, hlook]; rfl
          let j : Fin Q := ⟨cache.length, hslotQ⟩
          have hstep : lwrRomWordCacheStep inLen rows flat (op, req) cache =
              (if op then encNat (samples j).2.val
                else encList encNat (List.ofFn fun j_1 => ((samples j).1 j_1).val),
                (req, cache.length) :: cache) := by
            simp only [lwrRomWordCacheStep, beq_iff_eq, hlen, ite_true, hlook, hflatLen, hslotQ,
              samples]
            dsimp only [rows, flat]
            rw [lwrRomWordCache_reply_eq mat b op cache.length hslotQ]
          have hstepR : ProbComp.eval (lwrAllocOracle (0, 0) samples y (cache.length, idx)) =
              PMF.pure (samples j, (cache.length + 1, Function.update idx y (some j))) := by
            simp only [lwrAllocOracle, hidx, hslotQ, dite_true, ProbComp.eval_pure, j]
          rw [hstep, hstepR]
          simp only [PMF.bind_map, PMF.pure_bind, Function.comp_def, Prod.map_apply, id_eq]
          simpa only [List.length_cons] using ih _ ((req, cache.length) :: cache)
            (Function.update idx y (some j)) (by simp only [List.length_cons]; simp at hk; omega)
            (lwrRomWordCache_inv1_cons hlen hinv1) (lwrRomWordCache_inv2_cons hlen hslotQ hinv2)
      · have hstep : lwrRomWordCacheStep inLen rows flat (op, req) cache = ([], cache) := by
          simp only [lwrRomWordCacheStep, beq_false_of_ne hlen, Bool.false_eq_true, ite_false]
        conv_rhs => rw [lwrRomLift_wordToTyped_invalid hlen, pure_bind]
        rw [hstep]
        exact ih _ cache idx (by simp at hk; omega) hinv1 hinv2

private theorem moduleSISMap_one_dotProduct {m d q : ℕ}
    (mat : Matrix (Fin m) (Fin d) (Fin 1 → ZMod q)) (s : Fin d → ZMod q) (i : Fin m) :
    moduleSISMap mat (fun j _ => s j) i 0 = (fun j => mat i j 0) ⬝ᵥ s := by
  simp [moduleSISMap, negacyclicMul, rotMatrix, Matrix.mulVec, dotProduct]

private theorem lwrRomWordPRF_eq_lwr_core {Q d q p inLen : ℕ} [NeZero q] [NeZero p]
    {A : LWRRomAdversary} {κ : ℕ} (hQ : (A κ []).IsQueryBounded Q)
    (dist : PMF ((Fin d → ZMod q) × ZMod p)) :
    (PMF.pi fun _ : Fin Q => dist).bind (fun samples =>
      let mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) := fun i j _ => (samples i).1 j
      let b : Fin Q → Fin 1 → ZMod p := fun i _ => (samples i).2
      let pair := ModuleLWE.sampleDecoder.decode
        (ModuleLWR.encodeSample (m := Q) (d := d) (n := 1) (q := q) (p := p) (mat, b))
      let rows := (Decoder.list (Decoder.list Decoder.nat)).decode pair.1
      ProbComp.eval (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (fun req cache => pure (lwrRomWordCacheStep inLen rows pair.2 req cache)))
        (A κ [])).run [])) =
    (PMF.pi fun _ : BitString inLen => dist).bind (fun table =>
      ProbComp.eval ((A κ []).run fun req =>
        pure (lwrRomWordOracle inLen d q p
          (fun x => (table x).1) (fun x => (table x).2) req))) := by
  let typedA := ProbOracleComp.simulate (lwrWordToTyped inLen d q p) (A κ [])
  have htypedQ : typedA.IsQueryBounded Q := isQueryBounded_simulate_lwrWordToTyped hQ
  have halloc := lwrRom_alloc_eq_eager typedA htypedQ dist
  have hcache (samples : Fin Q → (Fin d → ZMod q) × ZMod p) :
      let mat : Matrix (Fin Q) (Fin d) (Fin 1 → ZMod q) := fun i j _ => (samples i).1 j
      let b : Fin Q → Fin 1 → ZMod p := fun i _ => (samples i).2
      let pair := ModuleLWE.sampleDecoder.decode
        (ModuleLWR.encodeSample (m := Q) (d := d) (n := 1) (q := q) (p := p) (mat, b))
      let rows := (Decoder.list (Decoder.list Decoder.nat)).decode pair.1
      ProbComp.eval (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (fun req cache => pure (lwrRomWordCacheStep inLen rows pair.2 req cache)))
        (A κ [])).run []) =
      ProbComp.eval (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n))
          (lwrAllocOracle (0, 0) samples)) (lwrRomLift typedA)).run (0, fun _ => none)) := by
    intro mat b pair rows
    simp only [ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith, ProbComp.eval_pure]
    have hdec : pair =
        (ModuleSIS.encodeMatrix (d := Q) (k := d) (n := 1) (q := q) mat,
          List.ofFn fun c : Fin (Q * 1) => (flattenPolyVec b c).val) := by
      dsimp only [pair]
      rw [ModuleLWR.encodeSample, ModuleLWE.sampleDecoder.decode_enc]
    dsimp only [rows]
    rw [hdec]
    simpa only [List.length_nil] using
      lwrRomWordCache_eq_alloc (inLen := inLen) (mat := mat) (b := b) hQ [] (fun _ => none)
        (by simp) (fun _ _ h => by simp at h) (fun _ => rfl)
  rw [congrArg (PMF.bind _) (funext hcache), halloc]
  refine congrArg (PMF.bind _) (funext fun table => ?_)
  have hpure : (fun x =>
      pure (lwrRomWordOracle inLen d q p (fun x => (table x).1) (fun x => (table x).2) x) :
        Bool × List Bool → ProbComp (List Bool)) =
      fun req => (lwrWordToTyped inLen d q p req).run fun
        | Sum.inl x => pure (table x).1
        | Sum.inr x => pure (table x).2 := by
    funext ⟨op, x⟩
    cases op <;> by_cases hx : x.length = inLen
    · dsimp only [lwrRomWordOracle, lwrWordToTyped]
      simp only [hx, ite_true]
      rw [ProbOracleComp.run_map, ProbOracleComp.run_query]
      simp
    · simp [lwrRomWordOracle, lwrWordToTyped, hx]
    · dsimp only [lwrRomWordOracle, lwrWordToTyped]
      simp only [hx, ite_true]
      rw [ProbOracleComp.run_map, ProbOracleComp.run_query]
      simp
    · simp [lwrRomWordOracle, lwrWordToTyped, hx]
  dsimp only [typedA]
  rw [hpure, ← ProbOracleComp.run_simulate]
  congr 2
  funext x
  cases x <;> rfl

/-- Real-world game identity equating `lwrRomWordRealGame` with `ModuleLWR.realGame` for
`lwrRomWordDistinguisher`. -/
theorem lwrRomWordRealGame_eq (Q d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ)
    (hQ : (A κ []).IsQueryBounded (Q κ)) :
    lwrRomWordRealGame d q p inLen secretLaw A κ =
      ModuleLWR.realGame (p κ) ((secretLaw κ).map fun s j _ => s j)
        (lwrRomWordDistinguisher Q d q p inLen A κ) := by
  simp only [lwrRomWordRealGame, ModuleLWR.realGame, PMF.bind_map, ProbComp.eval_bind,
    ProbComp.eval_uniform]
  refine congrArg (PMF.bind (secretLaw κ)) (funext fun s => ?_)
  let f (a : Fin (d κ) → ZMod (q κ)) : (Fin (d κ) → ZMod (q κ)) × ZMod (p κ) :=
    (a, ZMod.modulusSwitch (p κ) (a ⬝ᵥ s))
  have hb := lwrRomWordPRF_eq_lwr_core (Q := Q κ) (d := d κ) (q := q κ) (p := p κ)
    (inLen := inLen κ) hQ ((PMF.uniformOfFintype (Fin (d κ) → ZMod (q κ))).map f)
  rw [PMF.pi_map, PMF.pi_uniformOfFintype, PMF.pi_map, PMF.pi_uniformOfFintype,
    PMF.bind_map, PMF.bind_map] at hb
  simp only [Function.comp_def] at hb ⊢
  rw [← hb]
  let eM : Matrix (Fin (Q κ)) (Fin (d κ)) (Fin 1 → ZMod (q κ)) ≃
      (Fin (Q κ) → Fin (d κ) → ZMod (q κ)) :=
    ⟨fun M i j => M i j 0, fun M i j _ => M i j,
      fun M => funext fun i => funext fun j => funext fun k => by rw [Fin.eq_zero k],
      fun _ => rfl⟩
  rw [← PMF.uniformOfFintype_map_equiv eM, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun M => ?_)
  have hM1 : (fun i j _ => (f (eM M i)).1 j) = M :=
    funext fun i => funext fun j => funext fun k => by rw [Fin.eq_zero k]; rfl
  have hM2 : (fun i _ => (f (eM M i)).2) = ModuleLWR.sample (p κ) M (fun j _ => s j) := by
    ext i k
    rw [Fin.eq_zero k]
    change ZMod.modulusSwitch (p κ) (eM M i ⬝ᵥ s) =
      ZMod.modulusSwitch (p κ) (moduleSISMap M (fun j _ => s j) i 0)
    rw [moduleSISMap_one_dotProduct]
    rfl
  dsimp only [lwrRomWordDistinguisher]
  simp only [Function.comp_apply, hM1, hM2]

/-- Ideal-world game identity equating `lwrRomWordIdealGame` with `ModuleLWR.randomGame` for
`lwrRomWordDistinguisher`. -/
theorem lwrRomWordIdealGame_eq (Q d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (A : LWRRomAdversary) (κ : ℕ) (hQ : (A κ []).IsQueryBounded (Q κ)) :
    lwrRomWordIdealGame d q p inLen A κ =
      ModuleLWR.randomGame (p κ) (lwrRomWordDistinguisher Q d q p inLen A κ) := by
  have hb := lwrRomWordPRF_eq_lwr_core (Q := Q κ) (d := d κ) (q := q κ) (p := p κ)
    (inLen := inLen κ) hQ
    (PMF.uniformOfFintype ((Fin (d κ) → ZMod (q κ)) × ZMod (p κ)))
  rw [PMF.pi_uniformOfFintype, PMF.pi_uniformOfFintype] at hb
  let eX : ((BitString (inLen κ) → Fin (d κ) → ZMod (q κ)) ×
        (BitString (inLen κ) → ZMod (p κ))) ≃
      (BitString (inLen κ) → (Fin (d κ) → ZMod (q κ)) × ZMod (p κ)) :=
    ⟨fun u x => (u.1 x, u.2 x), fun t => (fun x => (t x).1, fun x => (t x).2),
      fun _ => rfl, fun _ => rfl⟩
  let eQ : (Matrix (Fin (Q κ)) (Fin (d κ)) (Fin 1 → ZMod (q κ)) ×
        (Fin (Q κ) → Fin 1 → ZMod (p κ))) ≃
      (Fin (Q κ) → (Fin (d κ) → ZMod (q κ)) × ZMod (p κ)) :=
    ⟨fun u i => (fun j => u.1 i j 0, u.2 i 0),
      fun t => (fun i j _ => (t i).1 j, fun i _ => (t i).2),
      fun u => Prod.ext
        (funext fun i => funext fun j => funext fun k => by rw [Fin.eq_zero k])
        (funext fun i => funext fun k => by rw [Fin.eq_zero k]),
      fun _ => rfl⟩
  rw [← PMF.uniformOfFintype_map_equiv eX, PMF.bind_map, ← PMF.uniformOfFintype_prod,
    ← PMF.uniformOfFintype_map_equiv eQ, PMF.bind_map, ← PMF.uniformOfFintype_prod] at hb
  refine (?_ : _ = _).trans (hb.symm.trans ?_)
  · rw [lwrRomWordIdealGame, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, eX, Equiv.coe_fn_mk]
  · rw [PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, ModuleLWR.randomGame, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    refine congrArg (PMF.bind _) (funext fun M => congrArg (PMF.bind _) (funext fun v => ?_))
    have h1 : (fun i j (_ : Fin 1) => (eQ (M, v) i).1 j) = M :=
      funext fun i => funext fun j => funext fun k => by rw [Fin.eq_zero k]; rfl
    have h2 : (fun i (_ : Fin 1) => (eQ (M, v) i).2) = v :=
      funext fun i => funext fun k => by rw [Fin.eq_zero k]; rfl
    simp only [lwrRomWordDistinguisher, h1, h2]

/-- **Concrete BLMR '13 ROM PRF security from `Q`-sample Module-LWR (`n = 1`)**
([BonehLewiMontgomeryRaghunathan2013]): any word-level adversary `A` making at most `Q κ` oracle
queries has ROM PRF advantage against `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉` equal to (hence bounded by) the
advantage of `lwrRomWordDistinguisher` against `Q κ`-sample Module-LWR (`n = 1`). -/
theorem lwrRomWordPRF_advantage_le (Q d q p inLen : ℕ → ℕ) [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))) (A : LWRRomAdversary) (κ : ℕ)
    (hQ : (A κ []).IsQueryBounded (Q κ)) :
    Game.advantage (lwrRomWordRealGame d q p inLen secretLaw A κ)
        (lwrRomWordIdealGame d q p inLen A κ) ≤
      ModuleLWR.advantage (p κ) ((secretLaw κ).map fun s j _ => s j)
        (lwrRomWordDistinguisher Q d q p inLen A κ) := by
  rw [ModuleLWR.advantage, lwrRomWordRealGame_eq Q d q p inLen secretLaw A κ hQ,
    lwrRomWordIdealGame_eq Q d q p inLen A κ hQ]

/-- **Asymptotic BLMR '13 ROM PRF security from `DecisionModuleLWRWith`**
([BonehLewiMontgomeryRaghunathan2013]; [BanerjeePeikertRosen2012], Section 3, Definition 3.1,
printed p. 11 / PDF p. 12): for any polynomial-time input-width schedule `inLen`, if
`DecisionModuleLWRWith` holds at rank `d` (`n = 1`) for every polynomial sample count `m`, then no
uniform strict oracle-PPT adversary distinguishes `F_s(x) = ⌊(p/q) · ⟨H(x), s⟩⌉` from a random
function in the random-oracle model. -/
theorem lwrRomWordPRF_secure_of_decisionModuleLWRWith {d q p inLen : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ))}
    (hlwr : ∀ {m : ℕ → ℕ}, DecisionModuleLWRWith m d (fun _ => 1) q p
      (fun κ => (secretLaw κ).map fun s j _ => s j))
    (hinLen : ComputableInPolyTime inLen encUnary encUnary) :
    Game.Indistinguishable
      (lwrRomWordRealGame d q p inLen secretLaw)
      (lwrRomWordIdealGame d q p inLen)
      (IsOraclePPT encBool) := by
  intro A hA
  obtain ⟨c, e, hbounds⟩ := hA.query_bounds
  let Q : ℕ → ℕ := fun κ => c * (κ + 2) ^ e
  have hQ : ∀ κ, (A κ []).IsQueryBounded (Q κ) := fun κ => by
    simpa [Q] using (hbounds κ []).1
  exact negligible_of_le
    (hlwr _ (isPPT_lwrRomWordDistinguisher Q d q p inLen hinLen hA))
    (fun κ => lwrRomWordPRF_advantage_le Q d q p inLen secretLaw A κ (hQ κ))

end ROMPRF

/-! ### 3. Standard-Model Adaptive PRF via GGM on the Binary-Secret LWR PRG -/

section GGMPRF

/-- Interpret a bit string `seed : List Bool` as a binary LWR secret vector in `(ZMod q)^κ`. -/
@[expose] def lwrBinarySecret (q : ℕ) (seed : List Bool) : Fin seed.length → ZMod q :=
  fun j => if seed[j] then 1 else 0

/-- Algebraic LWR PRG output `s ↦ (i ↦ ZMod.modulusSwitch (2 ^ wp κ) (A κ i ⬝ᵥ s))`
([BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 8). -/
@[expose] def lwrPRGVec (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) :
    Fin (m seed.length) → ZMod (2 ^ wp seed.length) := fun i =>
  ZMod.modulusSwitch (2 ^ wp seed.length) (A seed.length i ⬝ᵥ lwrBinarySecret (q seed.length) seed)

/-- Bit-pack a vector in `(ZMod (2 ^ wp))^m` into `m * wp` bits via `BitString.lowBits`. -/
@[expose] def lwrPackModPow2Vec {m : ℕ} (wp : ℕ) (v : Fin m → ZMod (2 ^ wp)) : List Bool :=
  (List.ofFn fun i => BitString.lowBits wp (v i).val).flatten

/-- Bit-level LWR PRG obtained by packing `lwrPRGVec m q wp A seed` into `2 * seed.length` bits
([BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 8). -/
@[expose] def lwrPRG (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) : List Bool :=
  lwrPackModPow2Vec (wp seed.length) (lwrPRGVec m q wp A seed)

/-- Output distribution of the algebraic LWR PRG on a uniform binary seed in `{0, 1}^κ`. -/
@[expose] noncomputable def lwrPRGOutputDist (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ) :
    PMF (Fin (m κ) → ZMod (2 ^ wp κ)) :=
  (PMF.uniformOfFintype (Fin κ → Bool)).map fun s i =>
    ZMod.modulusSwitch (2 ^ wp κ) (A κ i ⬝ᵥ fun j => if s j then 1 else 0)

/-- The bit-packed LWR PRG doubles the seed length when `m κ * wp κ = 2 * κ`. -/
theorem length_lwrPRG {m q wp : ℕ → ℕ}
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ) (seed : List Bool) :
    (lwrPRG m q wp A seed).length = 2 * seed.length := by
  simp only [lwrPRG, lwrPackModPow2Vec, List.length_flatten, List.map_ofFn, Function.comp_def,
    BitString.length_lowBits, List.sum_ofFn, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, hmwp]

private theorem map_lowBits_uniform (wp : ℕ) :
    (PMF.uniformOfFintype (ZMod (2 ^ wp))).map (fun x => BitString.lowBits wp x.val) =
      BitString.uniformList wp := by
  let f : ZMod (2 ^ wp) → (Fin wp → Bool) := fun x j => x.val.testBit j.val
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun x y h => ZMod.val_injective (2 ^ wp) <| Nat.eq_of_testBit_eq fun k => by
        by_cases hk : k < wp
        · exact congrFun h ⟨k, hk⟩
        · have hle : 2 ^ wp ≤ 2 ^ k := Nat.pow_le_pow_right two_pos (by omega)
          rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le hle),
            Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le hle)],
      by simp [ZMod.card]⟩
  rw [show (fun x : ZMod (2 ^ wp) => BitString.lowBits wp x.val) =
      List.ofFn ∘ Equiv.ofBijective f hbij from funext fun x => BitString.lowBits_eq_ofFn wp x.val,
    ← PMF.map_comp, PMF.uniformOfFintype_map_equiv]
  rfl

/-- Packing a uniform vector in `(ZMod (2 ^ wp))^m` gives `BitString.uniformList (m * wp)`. -/
theorem map_lwrPackModPow2Vec_uniform (m wp : ℕ) :
    (PMF.uniformOfFintype (Fin m → ZMod (2 ^ wp))).map (lwrPackModPow2Vec wp) =
      BitString.uniformList (m * wp) := by
  induction m with
  | zero => simp [lwrPackModPow2Vec, PMF.map, Function.comp_def]
  | succ m ih =>
    rw [show (m + 1) * wp = wp + m * wp by ring, BitString.uniformList_add,
      ← PMF.pi_uniformOfFintype, PMF.pi_fin_succ, PMF.map_bind, ← map_lowBits_uniform wp,
      PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun hd => ?_)
    simp only [PMF.map_comp, PMF.pi_uniformOfFintype, ← ih, Function.comp_def]
    exact congrArg (PMF.map · _) (funext fun tl => by simp [lwrPackModPow2Vec, List.ofFn_succ])

/-- The generator ensemble of `lwrPRG` is the bit-packed pushforward of `lwrPRGOutputDist`. -/
theorem generatorEnsemble_lwrPRG (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (κ : ℕ) :
    generatorEnsemble (lwrPRG m q wp A) κ =
      (lwrPRGOutputDist m q wp A κ).map (lwrPackModPow2Vec (wp κ)) := by
  simp only [generatorEnsemble, BitString.uniformList, lwrPRGOutputDist, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun s => ?_)
  have hstep : ∀ (seed : List Bool) (h : seed.length = κ),
      lwrPRG m q wp A seed = lwrPackModPow2Vec (wp κ) fun i =>
        ZMod.modulusSwitch (2 ^ wp κ)
          (A κ i ⬝ᵥ fun j : Fin κ => if seed[j.val]'(by omega) then 1 else 0) := by
    intro seed h
    subst h
    rfl
  rw [Function.comp_apply, Function.comp_apply, hstep (List.ofFn s) List.length_ofFn]
  congr 1
  funext i
  congr 1
  exact Finset.sum_congr rfl fun j _ => by simp

private def lwrPRGWord (q wp : ℕ → ℕ) (rows : ℕ → List (List ℕ)) (seed : List Bool) : List Bool :=
  (rows seed.length).flatMap fun row =>
    BitString.lowBits (wp seed.length)
      (ZMod.modulusSwitchResidue (q seed.length) (2 ^ wp seed.length)
        (Int.ofNat ((row.zip seed).map fun p => if p.2 then p.1 else 0).sum))

private theorem lwrPRG_eq_lwrPRGWord {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) (seed : List Bool) :
    lwrPRG m q wp A seed = lwrPRGWord q wp
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val) seed := by
  rw [lwrPRG, lwrPackModPow2Vec, lwrPRGWord, List.flatten_eq_flatMap, List.ofFn_eq_map,
    List.flatMap_map, List.ofFn_eq_map, List.flatMap_map]
  refine List.flatMap_congr fun i _ => ?_
  dsimp only [Function.comp_apply, id_eq, lwrPRGVec]
  rw [ZMod.modulusSwitchResidue_eq_val (NeZero.pos (q seed.length)) (by positivity)]
  congr 3
  rw [show ((List.ofFn fun j : Fin seed.length => (A seed.length i j).val).zip seed).map
        (fun p => if p.2 then p.1 else 0) =
      List.ofFn fun j : Fin seed.length => if seed[j] then (A seed.length i j).val else 0 by
      apply List.ext_getElem (by simp)
      intro k hk _
      simp only [List.length_map, List.length_zip, List.length_ofFn, min_self] at hk
      simp [List.getElem_zip],
    List.sum_ofFn, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_sum]
  exact Finset.sum_congr rfl fun (j : Fin seed.length) _ => by
    cases h : seed[j] <;> simp [lwrBinarySecret, h]

private theorem computableInPolyTime_lwrPRGWord {q wp : ℕ → ℕ} {rows : ℕ → List (List ℕ)}
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hrows : ComputableInPolyTime rows encUnary (encList (encList encNat))) :
    ComputableInPolyTime (lwrPRGWord q wp rows) encBits encBits := by
  let E := encProd encBits (encList encNat)
  have hlen := ComputableInPolyTime.length_bits
  have hs := ComputableInPolyTime.fst encBits (encList encNat)
  have hrows' : ComputableInPolyTime (fun seed : List Bool => rows seed.length)
      encBits (encList (encList encNat)) := by simpa only [Function.comp_def] using hrows.comp hlen
  have hmask : ComputableInPolyTime (fun p : ℕ × Bool => if p.2 then p.1 else 0)
      (encProd encNat encBool) encNat :=
    (ComputableInPolyTime.snd encNat encBool).ite' (ComputableInPolyTime.fst encNat encBool)
      (ComputableInPolyTime.const 0)
  have hzip : ComputableInPolyTime (fun z : List Bool × List ℕ => z.2.zip z.1)
      E (encList (encProd encNat encBool)) := by
    simpa only [Function.comp_def] using (ComputableInPolyTime.zip encNat encBool).comp
      ((ComputableInPolyTime.snd encBits (encList encNat)).prod
        (ComputableInPolyTime.bitsToList.comp hs))
  have hsumZ : ComputableInPolyTime
      (fun z : List Bool × List ℕ =>
        Int.ofNat ((z.2.zip z.1).map fun p => if p.2 then p.1 else 0).sum) E encIntBin := by
    simpa only [Function.comp_def, Int.ofNat_eq_natCast] using
      ComputableInPolyTime.intBin_natCast.comp
        (ComputableInPolyTime.binary_sum.comp ((ComputableInPolyTime.map hmask).comp hzip))
  have hl : ComputableInPolyTime (fun z : List Bool × List ℕ => z.1.length) E encUnary := by
    simpa only [Function.comp_def] using hlen.comp hs
  have hq' : ComputableInPolyTime (fun z : List Bool × List ℕ => q z.1.length) E encNat := by
    simpa only [Function.comp_def] using hq.comp hl
  have hwp' : ComputableInPolyTime (fun z : List Bool × List ℕ => wp z.1.length) E encUnary := by
    simpa only [Function.comp_def] using hwp.comp hl
  have hp' : ComputableInPolyTime (fun z : List Bool × List ℕ => 2 ^ wp z.1.length) E encNat := by
    simpa only [Function.comp_def] using ComputableInPolyTime.binary_two_pow.comp hwp'
  have hres : ComputableInPolyTime
      (fun z : List Bool × List ℕ => ZMod.modulusSwitchResidue (q z.1.length) (2 ^ wp z.1.length)
        (Int.ofNat ((z.2.zip z.1).map fun p => if p.2 then p.1 else 0).sum)) E encNat := by
    simpa only [Function.comp_def] using
      ComputableInPolyTime.modulusSwitchResidue.comp ((hq'.prod hp').prod hsumZ)
  exact ComputableInPolyTime.flatMapToBitsWithInput hrows' (ComputableInPolyTime.bitsLow hwp' hres)

/-- Evaluating `lwrPRG m q wp A` is deterministic polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_lwrPRG {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary (encList (encList encNat))) :
    ComputableInPolyTime (lwrPRG m q wp A) encBits encBits :=
  (computableInPolyTime_lwrPRGWord hq hwp hA).of_enc_eq fun seed =>
    congrArg encBits (lwrPRG_eq_lwrPRGWord A seed)

/-- Fixed-matrix binary-secret LWR pseudorandom-generator hardness assumption (novel to this
library; closest source: [BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 8): for
uniform binary secrets `s ∈ {0, 1}^κ`, `lwrPRGOutputDist m q wp A κ` is computationally
indistinguishable from uniform over `(ZMod (2^{wp κ}))^{m κ}` (encoded via `encList encNat`). -/
@[expose] def FixedMatrixBinaryLWR (m q wp : ℕ → ℕ)
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ))) : Prop :=
  ComputationallyIndistinguishable
    (fun κ => (lwrPRGOutputDist m q wp A κ).map fun v =>
      encList encNat (List.ofFn fun i => (v i).val))
    (fun κ => (PMF.uniformOfFintype (Fin (m κ) → ZMod (2 ^ wp κ))).map fun v =>
      encList encNat (List.ofFn fun i => (v i).val))

/-- Fixed-matrix binary-secret LWR GGM instantiation step under `FixedMatrixBinaryLWR`: whenever
`m * wp = 2κ`, `q, wp, A` are polynomial-time computable, and `FixedMatrixBinaryLWR m q wp A`
holds, instantiating the GGM construction ([GGM1986]) with `lwrPRG` (patterned on
[BanerjeePeikertRosen2012], Eq. (1.6), printed p. 7 / PDF p. 8) yields a `PseudorandomFunction`. -/
theorem lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR
    {m q wp : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)))
    (hq : ComputableInPolyTime q encUnary encNat) (hwp : ComputableInPolyTime wp encUnary encUnary)
    (hmwp : ∀ κ, m κ * wp κ = 2 * κ)
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary (encList (encList encNat)))
    (hprg : FixedMatrixBinaryLWR m q wp A) :
    PseudorandomFunction (GGM.eval (lwrPRG m q wp A)) := by
  let pack (κ : ℕ) (w : List Bool) : List Bool :=
    ((Decoder.list Decoder.nat).decode w).flatMap (BitString.lowBits (wp κ))
  have hpack : ComputableInPolyTime (fun p : ℕ × List Bool => pack p.1 p.2)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.flatMapToBitsWithInput
      ((Decoder.list Decoder.nat).computableInPolyTime.comp
        (ComputableInPolyTime.snd encUnary encBits))
      (ComputableInPolyTime.bitsLow
        (hwp.comp ((ComputableInPolyTime.fst encUnary encBits).comp
          (ComputableInPolyTime.fst (encProd encUnary encBits) encNat)))
        (ComputableInPolyTime.snd (encProd encUnary encBits) encNat))
  have hmap (κ : ℕ) (μ : PMF (Fin (m κ) → ZMod (2 ^ wp κ))) :
      (μ.map fun v => encList encNat (List.ofFn fun i => (v i).val)).map (pack κ) =
        μ.map (lwrPackModPow2Vec (wp κ)) := by
    rw [PMF.map_comp]
    refine congrArg (PMF.map · μ) (funext fun v => ?_)
    simp only [Function.comp_apply, pack, Decoder.decode_enc, lwrPackModPow2Vec,
      List.flatten_eq_flatMap, List.ofFn_eq_map, List.flatMap_map]
    rfl
  have hind := hprg.map (f := pack) hpack
  simp only [hmap, ← generatorEnsemble_lwrPRG, map_lwrPackModPow2Vec_uniform, hmwp] at hind
  exact GGM.pseudorandomFunction_of_indistinguishable
    (computableInPolyTime_lwrPRG A hq hwp hA) (length_lwrPRG A hmwp) hind

end GGMPRF

end Cslib.Crypto
