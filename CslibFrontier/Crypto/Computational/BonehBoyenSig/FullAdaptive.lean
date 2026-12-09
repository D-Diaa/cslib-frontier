/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig.FullSim
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.RunLogAgree
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Adaptive `sEUF-CMA` and `EUF-CMA` security reduction for Full Boneh–Boyen signatures

Fixed-group adaptive strong (`sEUF-CMA`) and existential (`EUF-CMA`) chosen-message-attack
security reductions from Full Boneh–Boyen signatures (`Cslib.Crypto.BonehBoyenSig`) to the
`d`-Strong Diffie–Hellman (`d`-SDH) game (`sdhGame` over `KZGSRS P desc d`) for every adaptive
`qₛ`-query forger (`qₛ + 1 ≤ d`), after Boneh–Boyen (EUROCRYPT 2004 / J. Cryptology 2008).

## Scope

This module is a fixed-group intermediate step toward full Boneh–Boyen security (`#5739`, `#5293`),
not a source-registered formalization (no primary-source PDF of Boneh–Boyen 2004/2008 was inspected
locally, so no internal theorem/section/page locators are asserted):
- The games `fullSufCmaGame`, `fullEufCmaGame`, `fullType1Game`, and `fullType2Game` operate at a
  fixed pairing-group descriptor `desc : P.G₀.Desc` of prime order `q = P.G₀.order desc`, drawing
  `γ ←$ (ZMod q)ˣ`, `x ←$ ZMod q`, and `y ←$ (ZMod q)ˣ`, and answering every adaptive signing query
  with `BonehBoyenSig.fullSignProb` (`ValidSalt`, so every oracle signature passes `fullVerify`).
- The Type-1 (`fullType1ToSDH`) and Type-2 (`fullType2ToSDH`) reductions are explicit `PMF`
  programs without word-level `IsPPT` / `IsOraclePPT` certificates; lifting these reductions to
  asymptotic word-level strict-PPT security under `QSDHHard` remains open (`#5739`, `#5293`).
- Queries hitting `x + mᵢ = 0` are routed to `fullType2ToSDH` (yielding an immediate SDH witness
  with probability `1`), so all bounds hold even against computationally unbounded `qₛ`-query
  adaptive forgers.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.FullPublicKey`, `Cslib.Crypto.BonehBoyenSig.FullAdaptiveForger`:
  Full Boneh–Boyen public key `(g₀', g₁', u, v)` and adaptive signing-oracle forger type.
* `Cslib.Crypto.BonehBoyenSig.fullSufCmaGame`, `Cslib.Crypto.BonehBoyenSig.fullEufCmaGame`,
  `Cslib.Crypto.BonehBoyenSig.fullType1Game`, `Cslib.Crypto.BonehBoyenSig.fullType2Game`:
  adaptive `sEUF-CMA`, `EUF-CMA`, Type-1, and Type-2 forgery games using `fullSignProb`.
* `Cslib.Crypto.BonehBoyenSig.fullType1ToSDH`, `Cslib.Crypto.BonehBoyenSig.fullType2ToSDH`:
  fixed-group Type-1 and Type-2 `d`-SDH reductions over `KZGSRS P desc d`.

## Main results

* `Cslib.Crypto.BonehBoyenSig.succProbability_fullEufCmaGame_le_fullSufCmaGame`: `sEUF-CMA`
  dominates `EUF-CMA`.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaGame_le_add`: Type-1 / Type-2 dichotomy
  `succProb(fullSufCmaGame) ≤ succProb(fullType1Game) + succProb(fullType2Game)`.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullType1Game_le_sdh`: adaptive Type-1 reduction
  bound `succProb(fullType1Game) ≤ succProb(sdhGame ... (fullType1ToSDH ...)) + qₛ / (q - 1)`.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullType2Game_le_sdh`: adaptive Type-2 reduction
  bound `succProb(fullType2Game) ≤ succProb(sdhGame ... (fullType2ToSDH ...)) + (2 * qₛ) / q`.
* `Cslib.Crypto.BonehBoyenSig.succProbability_fullSufCmaGame_le_sdh`,
  `Cslib.Crypto.BonehBoyenSig.succProbability_fullEufCmaGame_le_sdh`: combined adaptive `sEUF-CMA`
  and `EUF-CMA` `d`-SDH bounds for every `qₛ`-query adaptive forger (`qₛ + 1 ≤ d`).

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73; expanded version in *Journal of Cryptology* 21(2), pp. 149–177, 2008.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023] (context for pairing-based signatures; `#5739`).
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Finset Cslib Cslib.Crypto Cslib.Crypto.Protocols.KZG Cslib.Probability
open scoped BigOperators ENNReal NNReal

/-! ### Public key, adaptive forger, games, and reductions -/

section Definitions

/-- Re-randomized Full Boneh–Boyen public key `(g₀', g₁', u, v)` over `P` at descriptor `desc`. -/
@[ext]
structure FullPublicKey (P : PairingGroupFamily) (desc : P.G₀.Desc) where
  /-- Re-randomized base generator `g₀' = γ • g₀` in `G₀`. -/
  g₀' : P.G₀.Carrier desc
  /-- Re-randomized base generator `g₁' = γ • g₁` in `G₁`. -/
  g₁' : P.G₁.Carrier desc
  /-- First public key component `u = x • g₁'`. -/
  u : P.G₁.Carrier desc
  /-- Second public key component `v = y • g₁'`. -/
  v : P.G₁.Carrier desc

/-- Adaptive chosen-message-attack forger against Full Boneh–Boyen: receives a `FullPublicKey`,
queries a signing oracle `ZMod q → FullSig G₀ q` adaptively, and outputs `(m*, s*)`. -/
abbrev FullAdaptiveForger (P : PairingGroupFamily) (desc : P.G₀.Desc) : Type :=
  FullPublicKey P desc →
    ProbOracleComp
      (fun _ : ZMod (P.G₀.order desc) => FullSig (P.G₀.Carrier desc) (P.G₀.order desc))
      (ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc))

private abbrev FullLog (P : PairingGroupFamily) (desc : P.G₀.Desc) : Type :=
  List (ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc))

private def mkFullPK (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) : FullPublicKey P desc :=
  let g₁' := (γ : ZMod (P.G₀.order desc)) • P.G₁.generator desc
  ⟨(γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc, g₁', x • g₁',
    (y : ZMod (P.G₀.order desc)) • g₁'⟩

private def fullKeyVerify (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) (m : ZMod (P.G₀.order desc))
    (s : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) : Prop :=
  let pk := mkFullPK P desc γ x y
  fullVerify (P.pair desc) pk.g₀' pk.g₁' pk.u pk.v m s

private def isT1Win (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ)
    (out : ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc))
    (log : FullLog P desc) : Prop :=
  (∀ p ∈ log, x + p.1 ≠ 0) ∧
    fullKeyVerify P desc γ x y out.1 out.2 ∧
    out ∉ log ∧
    ∃ p ∈ log, out.1 + (y : ZMod (P.G₀.order desc)) * out.2.salt =
      p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt

private def isT2Win (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ)
    (out : ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc))
    (log : FullLog P desc) : Prop :=
  (∃ p ∈ log, x + p.1 = 0) ∨
    (fullKeyVerify P desc γ x y out.1 out.2 ∧
      ∀ p ∈ log, out.1 + (y : ZMod (P.G₀.order desc)) * out.2.salt ≠
        p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt)

private def isT2TapeWin (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (γ : (ZMod (P.G₀.order desc))ˣ) (x : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) (ws : List (ZMod (P.G₀.order desc)))
    (out : ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc))
    (log : FullLog P desc) : Prop :=
  (∃ p ∈ log, x + p.1 = 0) ∨
    (fullKeyVerify P desc γ x y out.1 out.2 ∧
      out.1 + (y : ZMod (P.G₀.order desc)) * out.2.salt ∉ ws)

private noncomputable def type1SimStep {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (srs : KZGSRS P desc d) (S : Finset (ZMod (P.G₀.order desc)))
    (x : ZMod (P.G₀.order desc)) (μ w : (ZMod (P.G₀.order desc))ˣ)
    (m : ZMod (P.G₀.order desc)) (l : FullLog P desc) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc) × FullLog P desc) :=
  let s : FullSig (P.G₀.Carrier desc) (P.G₀.order desc) :=
    if x + m = 0 then ⟨0, 0⟩
    else
      let r := (x + m) * (w : ZMod (P.G₀.order desc))⁻¹
      ⟨r⁻¹ • simSig srs S (μ : ZMod (P.G₀.order desc)) (w : ZMod (P.G₀.order desc)), r⟩
  PMF.pure (s, l ++ [(m, s)])

private noncomputable def type2SimStep {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    (srs : KZGSRS P desc d) (S : Finset (ZMod (P.G₀.order desc)))
    (y μ : (ZMod (P.G₀.order desc))ˣ) (w m : ZMod (P.G₀.order desc)) (l : FullLog P desc) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc) × FullLog P desc) :=
  let s : FullSig (P.G₀.Carrier desc) (P.G₀.order desc) :=
    ⟨simSig srs S (μ : ZMod (P.G₀.order desc)) w, (w - m) * (y : ZMod (P.G₀.order desc))⁻¹⟩
  PMF.pure (s, l ++ [(m, s)])

variable (P : PairingGroupFamily) (desc : P.G₀.Desc)

/-- Adaptive **strong** existential unforgeability game (`sEUF-CMA`) for Full Boneh–Boyen:
draws `γ ←$ (ZMod q)ˣ`, `x ←$ ZMod q`, `y ←$ (ZMod q)ˣ`, answers every adaptive signing query via
`BonehBoyenSig.fullSignProb`, and accepts a verifying pair `(m*, s*)` not present in the log. -/
@[expose] noncomputable def fullSufCmaGame (A : FullAdaptiveForger P desc) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun x =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
        let g₀' := (γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc
        let g₁' := (γ : ZMod (P.G₀.order desc)) • P.G₁.generator desc
        (ProbComp.eval ((A ⟨g₀', g₁', x • g₁', (y : ZMod (P.G₀.order desc)) • g₁'⟩).runLog
          fun m => fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero)).bind
          fun ⟨⟨mStar, sStar⟩, log⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide (fullVerify (P.pair desc) g₀' g₁' (x • g₁')
              ((y : ZMod (P.G₀.order desc)) • g₁') mStar sStar ∧ (mStar, sStar) ∉ log))

/-- Adaptive **existential** unforgeability game (`EUF-CMA`) for Full Boneh–Boyen: as
`fullSufCmaGame`, requiring message freshness `m* ∉ log.map Prod.fst`. -/
@[expose] noncomputable def fullEufCmaGame (A : FullAdaptiveForger P desc) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun x =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
        let g₀' := (γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc
        let g₁' := (γ : ZMod (P.G₀.order desc)) • P.G₁.generator desc
        (ProbComp.eval ((A ⟨g₀', g₁', x • g₁', (y : ZMod (P.G₀.order desc)) • g₁'⟩).runLog
          fun m => fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero)).bind
          fun ⟨⟨mStar, sStar⟩, log⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide (fullVerify (P.pair desc) g₀' g₁' (x • g₁')
              ((y : ZMod (P.G₀.order desc)) • g₁') mStar sStar ∧
              mStar ∉ log.map Prod.fst))

/-- Adaptive Type-1 forgery game for Full Boneh–Boyen: as `fullSufCmaGame`, accepting when no query
hits `x + mᵢ = 0` and the valid fresh forgery `(m*, s*)` collides in exponent
`m* + y * s*.salt = mᵢ + y * sᵢ.salt` with some logged query. -/
@[expose] noncomputable def fullType1Game (A : FullAdaptiveForger P desc) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun x =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
        let g₀' := (γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc
        let g₁' := (γ : ZMod (P.G₀.order desc)) • P.G₁.generator desc
        (ProbComp.eval ((A ⟨g₀', g₁', x • g₁', (y : ZMod (P.G₀.order desc)) • g₁'⟩).runLog
          fun m => fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero)).bind
          fun ⟨⟨mStar, sStar⟩, log⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide ((∀ p ∈ log, x + p.1 ≠ 0) ∧
              fullVerify (P.pair desc) g₀' g₁' (x • g₁')
                ((y : ZMod (P.G₀.order desc)) • g₁') mStar sStar ∧
              (mStar, sStar) ∉ log ∧
              ∃ p ∈ log, mStar + (y : ZMod (P.G₀.order desc)) * sStar.salt =
                p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt))

/-- Adaptive Type-2 forgery game for Full Boneh–Boyen: as `fullSufCmaGame`, accepting when either
some query hits `x + mᵢ = 0` or the valid forgery `(m*, s*)` has exponent `m* + y * s*.salt`
distinct from every logged query's exponent `mᵢ + y * sᵢ.salt`. -/
@[expose] noncomputable def fullType2Game (A : FullAdaptiveForger P desc) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun x =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
        let g₀' := (γ : ZMod (P.G₀.order desc)) • P.G₀.generator desc
        let g₁' := (γ : ZMod (P.G₀.order desc)) • P.G₁.generator desc
        (ProbComp.eval ((A ⟨g₀', g₁', x • g₁', (y : ZMod (P.G₀.order desc)) • g₁'⟩).runLog
          fun m => fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero)).bind
          fun ⟨⟨mStar, sStar⟩, log⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide ((∃ p ∈ log, x + p.1 = 0) ∨
              (fullVerify (P.pair desc) g₀' g₁' (x • g₁')
                ((y : ZMod (P.G₀.order desc)) • g₁') mStar sStar ∧
              ∀ p ∈ log, mStar + (y : ZMod (P.G₀.order desc)) * sStar.salt ≠
                p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt)))

/-- Fixed-group **Type-1 `d`-SDH reduction** for Full Boneh–Boyen (intermediate step without
word-level `IsPPT` certificate; `#5739`, `#5293`): embeds `α` in `y`, draws known `x ←$ ZMod q`,
`μ ←$ (ZMod q)ˣ`, and `qₛ` uniform units `ws`, answers queries with `x + m ≠ 0` via
`r = (x + m) * w⁻¹` and `σ = r⁻¹ • simSig`, and recovers `α` via `fullType1Extract` from any
Type-1 exponent collision. -/
noncomputable def fullType1ToSDH (d qₛ : ℕ) (A : FullAdaptiveForger P desc)
    (srs : KZGSRS P desc d) : PMF (ZMod (P.G₀.order desc) × P.G₀.Carrier desc) :=
  letI := Classical.decEq (P.G₁.Carrier desc)
  if srs.g1Tau = 0 then PMF.pure (1, srs.g0Pow 0)
  else
    ((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) qₛ).map List.ofFn).bind fun ws =>
      let wVals := ws.map (Units.val : (ZMod (P.G₀.order desc))ˣ → ZMod (P.G₀.order desc))
      match wVals.find? fun w => decide (srs.g1Tau + w • P.G₁.generator desc = 0) with
      | some w => PMF.pure (1 + w, srs.g0Pow 0)
      | none =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun x =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun μ =>
            let S := wVals.toFinset
            let g₀' := simG₀ srs S (μ : ZMod (P.G₀.order desc))
            let g₁' := simG₁ srs S (μ : ZMod (P.G₀.order desc))
            (ProbOracleComp.runWith
              (OracleComp.withSampleList (1 : (ZMod (P.G₀.order desc))ˣ)
                (type1SimStep srs S x μ))
              (A ⟨g₀', g₁', x • g₁', simVK srs S (μ : ZMod (P.G₀.order desc))⟩)
              ([], ws)).bind fun ⟨⟨mStar, sStar⟩, log, _⟩ =>
              match log.find? fun ⟨mᵢ, sᵢ⟩ =>
                decide (sStar.salt ≠ sᵢ.salt ∧
                  (recoverY mᵢ sᵢ.salt mStar sStar.salt) • P.G₁.generator desc = srs.g1Tau) with
              | some ⟨mᵢ, sᵢ⟩ => PMF.pure (fullType1Extract srs mᵢ sᵢ.salt mStar sStar.salt)
              | none => PMF.pure (0, 0)

/-- Fixed-group **Type-2 `d`-SDH reduction** for Full Boneh–Boyen (intermediate step without
word-level `IsPPT` certificate; `#5739`, `#5293`): embeds `α` in `x`, draws known `y ←$ (ZMod q)ˣ`,
`μ ←$ (ZMod q)ˣ`, and `qₛ` uniform scalars `ws`, answers query `mᵢ` via `rᵢ = (wᵢ - mᵢ) * y⁻¹`,
catches any root hit `α + wᵢ = 0` or query hit `α + mᵢ = 0` with probability `1`, and otherwise
extracts via `fullType2Extract`. -/
noncomputable def fullType2ToSDH (d qₛ : ℕ) (A : FullAdaptiveForger P desc)
    (srs : KZGSRS P desc d) : PMF (ZMod (P.G₀.order desc) × P.G₀.Carrier desc) :=
  letI := Classical.decEq (P.G₁.Carrier desc)
  ((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) qₛ).map List.ofFn).bind fun ws =>
    match ws.find? fun w => decide (srs.g1Tau + w • P.G₁.generator desc = 0) with
    | some w => PMF.pure (1 + w, srs.g0Pow 0)
    | none =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun μ =>
          let S := ws.toFinset
          let g₀' := simG₀ srs S (μ : ZMod (P.G₀.order desc))
          let g₁' := simG₁ srs S (μ : ZMod (P.G₀.order desc))
          (ProbOracleComp.runWith
            (OracleComp.withSampleList (0 : ZMod (P.G₀.order desc))
              (type2SimStep srs S y μ))
            (A ⟨g₀', g₁', simVK srs S (μ : ZMod (P.G₀.order desc)),
              (y : ZMod (P.G₀.order desc)) • g₁'⟩)
            ([], ws)).bind fun ⟨⟨mStar, sStar⟩, log, _⟩ =>
            match log.find? fun ⟨mᵢ, _⟩ => decide (srs.g1Tau + mᵢ • P.G₁.generator desc = 0) with
            | some ⟨mᵢ, _⟩ => PMF.pure (1 + mᵢ, srs.g0Pow 0)
            | none => PMF.pure (fullType2Extract srs S (μ : ZMod (P.G₀.order desc))
                (y : ZMod (P.G₀.order desc)) mStar sStar)

end Definitions

/-! ### Shared oracle, `CloseTo`, and presampling helpers -/

section Helpers

private noncomputable def runLogPMF {Q R α : Type} (O : Q → PMF R)
    (prog : ProbOracleComp (fun _ : Q => R) α) : PMF (α × List (Q × R)) :=
  ProbOracleComp.runWith (fun q l => (O q).map fun r => (r, l ++ [(q, r)])) prog []

private theorem eval_runLog_eq_runLogPMF {Q R α : Type} (O : Q → ProbComp R)
    (prog : ProbOracleComp (fun _ : Q => R) α) :
    ProbComp.eval (prog.runLog O) = runLogPMF (fun q => ProbComp.eval (O q)) prog := by
  rw [ProbOracleComp.runLog, ProbOracleComp.eval_runState, runLogPMF]
  congr 1
  funext q l
  simp [ProbComp.eval_map]

private theorem pure_decide_le {P Q : Prop} {iP : Decidable P} {iQ : Decidable Q} (h : P → Q) :
    (PMF.pure (@decide P iP)) true ≤ (PMF.pure (@decide Q iQ)) true := by
  simp only [PMF.pure_apply]
  by_cases hp : P <;> simp [hp, h]

private theorem pure_decide_le_add {P Q R : Prop} {iP : Decidable P} {iQ : Decidable Q}
    {iR : Decidable R} (h : P → Q ∨ R) :
    (PMF.pure (@decide P iP)) true ≤
      (PMF.pure (@decide Q iQ)) true + (PMF.pure (@decide R iR)) true := by
  simp only [PMF.pure_apply]
  by_cases hp : P
  · rcases h hp with hq | hr
    · simp [hp, hq]
    · simp [hp, hr]
  · simp [hp]

private theorem succProb_le_add_div_of_mass {g₁ g₂ : Game} {a b : ℕ} (hb : 0 < b)
    (hmass : g₁ true ≤ g₂ true + (a : ℝ≥0∞) / (b : ℝ≥0∞)) :
    Game.succProbability g₁ ≤ Game.succProbability g₂ + (a : ℝ≥0) / (b : ℝ≥0) := by
  have : NeZero b := ⟨hb.ne'⟩
  ennreal_to_nnreal [Game.succProbability] using hmass

private theorem bind_units_le_mulRight {q : ℕ} [Fact q.Prime] (u : (ZMod q)ˣ)
    (f g : (ZMod q)ˣ → Game) (h : ∀ μ, f (μ * u) true ≤ g μ true) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind f) true ≤
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind g) true := by
  have hrel : (PMF.uniformOfFintype (ZMod q)ˣ).bind f =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun μ => f (μ * u) := by
    relabel_uniform (Equiv.mulRight u) with μ
  rw [hrel]
  exact PMF.bind_apply_mono_on_support _ true fun μ _ => h μ

private theorem bind_bind_hoist {α β γ δ : Type*} (μ₁ : PMF α) (μ₂ : PMF β) (μ₃ : PMF γ)
    (f : α → β → γ → PMF δ) :
    (μ₁.bind fun a => μ₂.bind fun b => μ₃.bind fun c => f a b c) =
      μ₃.bind fun c => μ₁.bind fun a => μ₂.bind fun b => f a b c := by
  pmf_swap

private theorem srs_find_none_props {P : PairingGroupFamily} {desc : P.G₀.Desc} {d qₛ : ℕ}
    {α : ZMod (P.G₀.order desc)} {wVals : List (ZMod (P.G₀.order desc))}
    (hlen : wVals.length = qₛ) (hq : qₛ + 1 ≤ d) {iD : DecidableEq (P.G₁.Carrier desc)}
    (hfind : wVals.find? (fun w => @decide _ (iD ((KZGSRS.setup P desc d α).g1Tau +
      w • P.G₁.generator desc) 0)) = none) :
    wVals.toFinset.card + 1 ≤ d ∧ ∀ w ∈ wVals.toFinset, α + w ≠ 0 := by
  refine ⟨Nat.add_le_add_right ((List.toFinset_card_le _).trans (by omega)) 1 |>.trans hq, ?_⟩
  intro w hw h0
  have hnp : ¬ (KZGSRS.setup P desc d α).g1Tau + w • P.G₁.generator desc = 0 := by
    simpa using List.find?_eq_none.mp hfind w (List.mem_toFinset.mp hw)
  exact hnp ((setup_root_iff P desc d α w).mpr h0)

private theorem closeTo_apply_true {α : Type*} {μ ν : PMF α} {ε : ℝ≥0∞}
    (h : CloseTo μ ν ε) (f : α → Bool) :
    (μ.bind fun a => PMF.pure (f a)) true ≤ (ν.bind fun a => PMF.pure (f a)) true + ε := by
  have hmass (ρ : PMF α) :
      (ρ.bind fun a => PMF.pure (f a)) true = ρ.toOuterMeasure {a | f a = true} := by
    change (ρ.map f) true = _
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    rfl
  simpa only [hmass] using h {a | f a = true}

private theorem closeTo_runLog_of_step {Q R α : Type} (O₁ O₂ : Q → PMF R) (ε : ℝ≥0∞)
    (hstep : ∀ q, CloseTo (O₁ q) (O₂ q) ε)
    {prog : ProbOracleComp (fun _ : Q => R) α} {n : ℕ} (hn : prog.IsQueryBounded n) :
    CloseTo (runLogPMF O₁ prog) (runLogPMF O₂ prog) ((n : ℝ≥0∞) * ε) := by
  have h := OracleComp.closeTo_run_interpret_simulation
    (cost := Sum.elim (fun _ => 0) (fun _ => 1))
    (oracle := OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
      fun q l => (O₁ q).map fun r => (r, l ++ [(q, r)]))
    (oracle' := OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
      fun q l => (O₂ q).map fun r => (r, l ++ [(q, r)]))
    (relate := PMF.pure) (ε := ε)
    (fun q st => by
      cases q with
      | inl k =>
        simp only [Sum.elim_inl, Nat.cast_zero, zero_mul, PMF.pure_bind, PMF.pure_map,
          Prod.mk.eta, PMF.bind_pure]
        exact CloseTo.refl _
      | inr q =>
        simpa only [Sum.elim_inr, Nat.cast_one, one_mul, PMF.pure_bind, PMF.pure_map, PMF.map_id,
          Prod.mk.eta, PMF.bind_pure] using (hstep q).map fun r => (r, st ++ [(q, r)]))
    prog hn []
  simpa only [runLogPMF, ProbOracleComp.runWith_eq_run_interpret, PMF.pure_bind, PMF.pure_map,
    Prod.mk.eta, PMF.bind_pure] using h

private theorem fullGame_le_saltOracle {P : PairingGroupFamily} {desc : P.G₀.Desc} {qₛ : ℕ}
    {A : FullAdaptiveForger P desc} (hA : ∀ pk, (A pk).IsQueryBounded qₛ)
    (O' : P.G₀.Carrier desc → ZMod (P.G₀.order desc) → (ZMod (P.G₀.order desc))ˣ →
      ZMod (P.G₀.order desc) → PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
    (ε : ℝ≥0∞)
    (hclose : ∀ g₀' x (y : (ZMod (P.G₀.order desc))ˣ) m,
      CloseTo (ProbComp.eval (fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero))
        (O' g₀' x y m) ε)
    (win : (ZMod (P.G₀.order desc))ˣ → ZMod (P.G₀.order desc) → (ZMod (P.G₀.order desc))ˣ →
      ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc) →
      FullLog P desc → Prop) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
          let pk := mkFullPK P desc γ x y
          (ProbComp.eval ((A pk).runLog fun m =>
            fullSignProb pk.g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero)).bind
            fun ⟨out, log⟩ =>
              letI := Classical.propDecidable
              PMF.pure (decide (win γ x y out log))) true ≤
    ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
          let pk := mkFullPK P desc γ x y
          (runLogPMF (O' pk.g₀' x y) (A pk)).bind fun ⟨out, log⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide (win γ x y out log))) true + (qₛ : ℝ≥0∞) * ε := by
  refine PMF.bind_apply_le_add_const_on_support _ true fun γ _ =>
    PMF.bind_apply_le_add_const_on_support _ true fun x _ =>
      PMF.bind_apply_le_add_const_on_support _ true fun y _ => ?_
  dsimp only
  rw [eval_runLog_eq_runLogPMF]
  exact closeTo_apply_true (closeTo_runLog_of_step _ _ ε
    (fun m => hclose (mkFullPK P desc γ x y).g₀' x y m) (hA _)) _

private theorem runWith_withSampleList_congr {Q R V S α : Type}
    (fb : V) (O₁ O₂ : V → Q → StateT S PMF R) (P : V → Prop)
    (h : ∀ v, P v → O₁ v = O₂ v) {p : ProbOracleComp (fun _ : Q => R) α} {k : ℕ}
    (hp : p.IsQueryBounded k) (s : S) (tp : List V)
    (htl : k ≤ tp.length) (hsub : ∀ v ∈ tp, P v) :
    ProbOracleComp.runWith (OracleComp.withSampleList fb O₁) p (s, tp) =
      ProbOracleComp.runWith (OracleComp.withSampleList fb O₂) p (s, tp) := by
  induction hp generalizing s tp with
  | pure _ _ => rfl
  | liftBind q cont _ _ ih =>
    cases q with
    | inl _ =>
      simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, pmf_norm]
      refine congrArg (PMF.bind _) (funext fun b => ?_)
      simpa only [ProbOracleComp.runWith_eq_run_interpret] using ih b s tp htl hsub
    | inr q' =>
      cases tp with
      | nil => simp at htl
      | cons v rest =>
        simp only [ProbOracleComp.runWith_eq_run_interpret, OracleComp.run_interpret_bind,
          OracleComp.run_interpret_query, OracleComp.sumHandler, OracleComp.withSampleList,
          List.headD_cons, List.tail_cons, h v (hsub v (List.mem_cons_self ..)), pmf_norm]
        refine congrArg (PMF.bind _) (funext fun p => ?_)
        simpa only [ProbOracleComp.runWith_eq_run_interpret] using
          ih p.1 p.2 rest (by simp at htl; omega) fun w hw => hsub w (List.mem_cons_of_mem v hw)

private theorem runWith_withSampleList_eq_online_suffix {Q R V S α : Type}
    (source : PMF V) (fallback : V) (oracle : V → Q → StateT S PMF R)
    {prog : ProbOracleComp (fun _ : Q => R) α} {k : ℕ}
    (hq : prog.IsQueryBounded k) (s : S) (used : List V) :
    ((PMF.iid source k).map List.ofFn).bind (fun tape =>
      (ProbOracleComp.runWith (OracleComp.withSampleList fallback oracle) prog (s, tape)).map
        fun x => (x.1, x.2.1, used ++ tape)) =
      (ProbOracleComp.runWith (fun (q : Q) (st : S × List V) =>
        source.bind fun v =>
          (oracle v q st.1).map fun p => (p.1, (p.2, st.2 ++ [v]))) prog (s, used)).bind fun x =>
        ((PMF.iid source (k + used.length - x.2.2.length)).map List.ofFn).map
          fun rem => (x.1, x.2.1, x.2.2 ++ rem) := by
  induction hq generalizing s used with
  | pure a n =>
    simp only [ProbOracleComp.runWith_eq_run_interpret, interp_norm, PMF.monad_pure_eq_pure,
      PMF.pure_map, PMF.pure_bind]
    rw [Nat.add_sub_cancel]
    simp only [pmf_norm]
    exact PMF.bind_pure_comp _ _
  | liftBind q cont n _ ih =>
    cases q with
    | inl k' =>
      simp only [Sum.elim_inl, Nat.add_zero, ProbOracleComp.runWith_eq_run_interpret, interp_norm,
        pmf_norm]
      pmf_swap with b
      simpa only [ProbOracleComp.runWith_eq_run_interpret, pmf_norm] using ih b s used
    | inr q =>
      simp only [Sum.elim_inr, PMF.iid, ProbOracleComp.runWith_eq_run_interpret,
        OracleComp.run_interpret_bind, OracleComp.run_interpret_query, OracleComp.sumHandler,
        OracleComp.withSampleList, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        List.headD_cons, List.tail_cons, pmf_norm]
      refine congrArg (PMF.bind source) (funext fun v => ?_)
      pmf_swap with p
      have hlen : n + (used ++ [v]).length = (n + 1) + used.length := by
        simp
        omega
      have hih := ih p.1 p.2 (used ++ [v])
      rw [hlen] at hih
      simpa only [ProbOracleComp.runWith_eq_run_interpret, List.append_assoc,
        List.singleton_append, pmf_norm] using hih

private theorem mem_ofFn_iid_uniform_le {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F]
    (wStar : F) (m : ℕ) :
    ((PMF.iid (PMF.uniformOfFintype F) m).bind fun f =>
      PMF.pure (decide (wStar ∈ List.ofFn f))) true ≤
      (m : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  induction m with
  | zero => simp [PMF.iid, PMF.pure_apply]
  | succ m ih =>
    simp only [PMF.iid, pmf_norm, Nat.cast_add, Nat.cast_one, ENNReal.add_div]
    have h1 : ((PMF.uniformOfFintype F).bind fun v => PMF.pure (decide (wStar = v))) true =
        1 / (Fintype.card F : ℝ≥0∞) := by
      rw [PMF.bind_apply, tsum_eq_single wStar (fun v hv => by simp [Ne.symm hv, PMF.pure_apply])]
      simp [PMF.uniformOfFintype_apply, PMF.pure_apply, one_div]
    rw [add_comm ((m : ℝ≥0∞) / _), ← h1]
    refine PMF.bind_apply_le_add_const_on_support _ true fun v _ => ?_
    by_cases hv : wStar = v
    · simp only [hv, decide_true, PMF.pure_apply, ↓reduceIte]
      exact (PMF.coe_le_one _ true).trans le_self_add
    · simpa [hv, PMF.pure_apply, List.ofFn_succ] using ih

private theorem uniform_units_bind_le_zmod {q : ℕ} [Fact q.Prime] (f : ZMod q → Game)
    (h0 : f 0 true = 1) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun u => f (u : ZMod q)) true ≤
      ((PMF.uniformOfFintype (ZMod q)).bind f) true := by
  have hp : q.Prime := Fact.out
  have hcardU : Fintype.card (ZMod q)ˣ = q - 1 := by rw [Fintype.card_units, ZMod.card]
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply, hcardU, ZMod.card]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)),
    h0]
  have hsumEq : ∑ x ∈ Finset.univ.erase (0 : ZMod q), f x true =
      ∑ u : (ZMod q)ˣ, f (u : ZMod q) true :=
    Finset.sum_nbij' (fun x => if h : x ≠ 0 then Units.mk0 x h else 1) (fun u => (u : ZMod q))
      (fun _ _ => Finset.mem_univ _)
      (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun x hx => by simp [(Finset.mem_erase.mp hx).1])
      (fun u _ => by ext; simp [u.ne_zero])
      (fun x hx => by simp [(Finset.mem_erase.mp hx).1])
  rw [hsumEq]
  set S : ℝ≥0∞ := ∑ u : (ZMod q)ˣ, f (u : ZMod q) true
  have hSle : S ≤ ((q - 1 : ℕ) : ℝ≥0∞) :=
    (Finset.sum_le_sum fun u _ => PMF.coe_le_one _ true).trans_eq (by simp [hcardU])
  have hq1 : ((q - 1 : ℕ) : ℝ≥0∞) + 1 = (q : ℝ≥0∞) := by
    exact_mod_cast Nat.sub_add_cancel hp.one_lt.le
  rw [← ENNReal.div_eq_inv_mul, ← ENNReal.div_eq_inv_mul,
    ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hp.one_lt).ne'))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ← hq1, mul_add, mul_one, add_mul, one_mul, add_comm ((q - 1 : ℕ) : ℝ≥0∞)]
  exact add_le_add le_rfl hSle

private theorem le_pure_decide_sdh_root {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}
    {α w : ZMod (P.G₀.order desc)} (p : Game)
    (h : (KZGSRS.setup P desc d α).g1Tau + w • P.G₁.generator desc = 0) :
    p true ≤ (letI := Classical.propDecidable
      PMF.pure (decide (IsSDHSolution P desc α (1 + w, (KZGSRS.setup P desc d α).g0Pow 0)))) true :=
  by
  have hsol : IsSDHSolution P desc α (1 + w, (KZGSRS.setup P desc d α).g0Pow 0) := by
    simpa [KZGSRS.setup] using isSDHSolution_of_root P desc ((setup_root_iff P desc d α w).mp h)
  classical
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hsol, ↓reduceIte]
  exact PMF.coe_le_one p true

private theorem closeTo_fullSignProb_units {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (g₀' : P.G₀.Carrier desc) (x : ZMod (P.G₀.order desc)) (y : (ZMod (P.G₀.order desc))ˣ)
    (m : ZMod (P.G₀.order desc)) :
    CloseTo (ProbComp.eval (fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).map fun r : (ZMod (P.G₀.order desc))ˣ =>
        fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m (r : ZMod (P.G₀.order desc)))
      (((P.G₀.order desc - 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  let bad : Set (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :=
    {fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m 0}
  refine (CloseTo.of_le_off_event bad fun s hs => ?_).mono ?_
  · by_cases hmem : s ∈ (ProbComp.eval
        (fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero)).support
    · obtain ⟨hsalt, hsig⟩ := (mem_support_fullSignProb_iff g₀' y.ne_zero s).mp hmem
      have hr0 : s.salt ≠ 0 := fun h0 => hs (by simpa [bad, h0] using hsig)
      rw [hsig, eval_fullSignProb_apply_mem g₀' y.ne_zero hsalt, PMF.map_apply,
        tsum_eq_single (Units.mk0 s.salt hr0)]
      · simp [PMF.uniformOfFintype_apply, Fintype.card_units, ZMod.card]
      · intro a ha
        have hne' : fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m s.salt ≠
            fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m (a : ZMod (P.G₀.order desc)) :=
          fun h => ha (Units.ext (congrArg FullSig.salt h).symm)
        simp [hne']
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem]
      exact zero_le
  · rw [PMF.toOuterMeasure_apply_singleton]
    by_cases h0 : x + m + (y : ZMod (P.G₀.order desc)) * 0 ≠ 0
    · rw [eval_fullSignProb_apply_mem g₀' y.ne_zero h0]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr fun hm =>
        h0 ((mem_support_fullSignProb_iff g₀' y.ne_zero _).mp hm).1]
      exact zero_le

private theorem closeTo_fullSignProb_uniform {P : PairingGroupFamily} {desc : P.G₀.Desc}
    (g₀' : P.G₀.Carrier desc) (x : ZMod (P.G₀.order desc)) (y : (ZMod (P.G₀.order desc))ˣ)
    (m : ZMod (P.G₀.order desc)) :
    CloseTo (ProbComp.eval (fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero))
      ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map
        (fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m))
      ((P.G₀.order desc : ℝ≥0∞)⁻¹) := by
  let r₀ : ZMod (P.G₀.order desc) := -(x + m) * (y : ZMod (P.G₀.order desc))⁻¹
  let bad : Set (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :=
    {fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m r₀}
  refine (CloseTo.of_le_off_event (μ := (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map
      (fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m))
      (ν := ProbComp.eval (fullSignProb g₀' x (y : ZMod (P.G₀.order desc)) m y.ne_zero))
      bad fun s hs => ?_).symm.mono ?_
  · by_cases hmem : s ∈ ((PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map
        (fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m)).support
    · obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      have hne : x + m + (y : ZMod (P.G₀.order desc)) * r ≠ 0 := fun h0 => by
        have hr : r = r₀ := (eq_mul_inv_iff_mul_eq₀ y.ne_zero).mpr
          (by rw [mul_comm]; exact eq_neg_of_add_eq_zero_right h0)
        exact hs (Set.mem_singleton_iff.mpr (congrArg (fullSignVal g₀' x _ m) hr))
      rw [eval_fullSignProb_apply_mem g₀' y.ne_zero hne, PMF.map_apply, tsum_eq_single r]
      · simp only [↓reduceIte, PMF.uniformOfFintype_apply, ZMod.card]
        exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.sub_le _ _))
      · intro r' hr'
        have hne' : fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m r ≠
            fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m r' :=
          fun h => hr' (congrArg FullSig.salt h).symm
        simp [hne']
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem]
      exact zero_le
  · rw [PMF.toOuterMeasure_apply_singleton, PMF.map_apply, tsum_eq_single r₀]
    · simp [PMF.uniformOfFintype_apply, ZMod.card]
    · intro r' hr'
      have hne' : fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m r₀ ≠
          fullSignVal g₀' x (y : ZMod (P.G₀.order desc)) m r' :=
        fun h => hr' (congrArg FullSig.salt h).symm
      simp [hne']

end Helpers

/-! ### Type-1 and Type-2 adaptive reductions -/

section Type1AndType2

variable (P : PairingGroupFamily) (desc : P.G₀.Desc)

private noncomputable def type1SaltOracle (g₀' : P.G₀.Carrier desc) (x : ZMod (P.G₀.order desc))
    (α : (ZMod (P.G₀.order desc))ˣ) (m : ZMod (P.G₀.order desc)) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).map fun r : (ZMod (P.G₀.order desc))ˣ =>
    fullSignVal g₀' x (α : ZMod (P.G₀.order desc)) m (r : ZMod (P.G₀.order desc))

private noncomputable def type1TapeStep (g₀' : P.G₀.Carrier desc) (x : ZMod (P.G₀.order desc))
    (α : (ZMod (P.G₀.order desc))ˣ) (w : (ZMod (P.G₀.order desc))ˣ) (m : ZMod (P.G₀.order desc))
    (l : FullLog P desc) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc) × FullLog P desc) :=
  let s : FullSig (P.G₀.Carrier desc) (P.G₀.order desc) :=
    if x + m = 0 then ⟨0, 0⟩
    else fullSignVal g₀' x (α : ZMod (P.G₀.order desc)) m
      ((x + m) * (w : ZMod (P.G₀.order desc))⁻¹)
  PMF.pure (s, l ++ [(m, s)])

private noncomputable def type2SaltOracle (g₀' : P.G₀.Carrier desc) (α : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) (m : ZMod (P.G₀.order desc)) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).map
    (fullSignVal g₀' α (y : ZMod (P.G₀.order desc)) m)

private noncomputable def type2TapeStep (g₀' : P.G₀.Carrier desc) (α : ZMod (P.G₀.order desc))
    (y : (ZMod (P.G₀.order desc))ˣ) (w m : ZMod (P.G₀.order desc)) (l : FullLog P desc) :
    PMF (FullSig (P.G₀.Carrier desc) (P.G₀.order desc) × FullLog P desc) :=
  let s := fullSignVal g₀' α (y : ZMod (P.G₀.order desc)) m
    ((w - m) * (y : ZMod (P.G₀.order desc))⁻¹)
  PMF.pure (s, l ++ [(m, s)])

private theorem type1_presample_eq {qₛ : ℕ} {A : FullAdaptiveForger P desc}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) (γ : (ZMod (P.G₀.order desc))ˣ)
    (x : ZMod (P.G₀.order desc)) (α : (ZMod (P.G₀.order desc))ˣ) :
    let pk := mkFullPK P desc γ x α
    ((runLogPMF (type1SaltOracle P desc pk.g₀' x α) (A pk)).bind fun ⟨out, log⟩ =>
      letI := Classical.propDecidable
      PMF.pure (decide (isT1Win P desc γ x α out log))) true =
    (((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) qₛ).map List.ofFn).bind fun ws =>
      (ProbOracleComp.runWith
        (OracleComp.withSampleList (1 : (ZMod (P.G₀.order desc))ˣ)
          (type1TapeStep P desc pk.g₀' x α)) (A pk) ([], ws)).bind fun ⟨out, log, _⟩ =>
        letI := Classical.propDecidable
        PMF.pure (decide (isT1Win P desc γ x α out log))) true := by
  classical
  intro pk
  let O₁ : ZMod (P.G₀.order desc) → ProbComp (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :=
    fun m => do
      let r ← ProbComp.uniform (ZMod (P.G₀.order desc))ˣ
      pure (fullSignVal pk.g₀' x (α : ZMod (P.G₀.order desc)) m (r : ZMod (P.G₀.order desc)))
  let O₂ : ZMod (P.G₀.order desc) → ProbComp (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :=
    fun m => do
      let w ← ProbComp.uniform (ZMod (P.G₀.order desc))ˣ
      pure (if x + m = 0 then ⟨0, 0⟩
        else fullSignVal pk.g₀' x (α : ZMod (P.G₀.order desc)) m
          ((x + m) * (w : ZMod (P.G₀.order desc))⁻¹))
  have hagree : ∀ m, ¬ (x + m = 0) → ProbComp.eval (O₁ m) = ProbComp.eval (O₂ m) := by
    intro m hm
    simp only [O₁, O₂, hm, ↓reduceIte, pmf_norm, ProbComp.eval_uniform]
    relabel_uniform ((Equiv.inv _).trans (Equiv.mulLeft (Units.mk0 (x + m) hm))) with w
    congr 2
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp [hm, w.ne_zero]
  have hlogEq : ((ProbComp.eval ((A pk).runLog O₁)).bind fun ⟨out, log⟩ =>
      PMF.pure (decide (isT1Win P desc γ x α out log))) true =
    ((ProbComp.eval ((A pk).runLog O₂)).bind fun ⟨out, log⟩ =>
      PMF.pure (decide (isT1Win P desc γ x α out log))) true := by
    simp only [PMF.bind_apply]
    refine tsum_congr fun ⟨out, log⟩ => ?_
    by_cases hgood : ∀ p ∈ log, x + p.1 ≠ 0
    · rw [ProbOracleComp.eval_runLog_apply_eq_of_agree hagree (A pk) hgood]
    · have hnt : ¬ isT1Win P desc γ x α out log := fun hw => hgood hw.1
      simp [hnt, PMF.pure_apply]
  have hO₁ : ProbComp.eval ((A pk).runLog O₁) =
      runLogPMF (type1SaltOracle P desc pk.g₀' x α) (A pk) := by
    rw [eval_runLog_eq_runLogPMF]
    congr 1
    funext m
    simp only [O₁, type1SaltOracle, pmf_norm, ProbComp.eval_uniform]
    exact PMF.bind_pure_comp _ _
  have hO₂ : ProbComp.eval ((A pk).runLog O₂) =
      ((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) qₛ).map List.ofFn).bind fun ws =>
        (ProbOracleComp.runWith
          (OracleComp.withSampleList (1 : (ZMod (P.G₀.order desc))ˣ)
            (type1TapeStep P desc pk.g₀' x α)) (A pk) ([], ws)).map fun z => (z.1, z.2.1) := by
    have hpres := (hA pk).run_interpret_presample
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) (1 : (ZMod (P.G₀.order desc))ˣ)
      (type1TapeStep P desc pk.g₀' x α) []
    rw [eval_runLog_eq_runLogPMF, runLogPMF, ProbOracleComp.runWith_eq_run_interpret,
      show (fun q l => (ProbComp.eval (O₂ q)).map fun r => (r, l ++ [(q, r)])) =
        fun q l => (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun w =>
          type1TapeStep P desc pk.g₀' x α w q l from by
        funext q l
        simp only [O₂, type1TapeStep, pmf_norm, ProbComp.eval_uniform]]
    simpa only [ProbOracleComp.runWith_eq_run_interpret] using hpres.symm
  rw [← hO₁, hlogEq, hO₂, PMF.bind_bind]
  simp only [PMF.bind_map]
  rfl

private theorem type1TapeStep_log_inv (g₀' : P.G₀.Carrier desc) (x : ZMod (P.G₀.order desc))
    (α : (ZMod (P.G₀.order desc))ˣ) (prog : ProbOracleComp
      (fun _ : ZMod (P.G₀.order desc) => FullSig (P.G₀.Carrier desc) (P.G₀.order desc))
      (ZMod (P.G₀.order desc) × FullSig (P.G₀.Carrier desc) (P.G₀.order desc)))
    (ws : List (ZMod (P.G₀.order desc))ˣ) {out log rem}
    (hz : (out, log, rem) ∈ (ProbOracleComp.runWith
      (OracleComp.withSampleList (1 : (ZMod (P.G₀.order desc))ˣ)
        (type1TapeStep P desc g₀' x α)) prog ([], ws)).support) :
    ∀ c ∈ log, x + c.1 ≠ 0 →
      c.2 = fullSignVal g₀' x (α : ZMod (P.G₀.order desc)) c.1 c.2.salt :=
  ProbOracleComp.runWith_invariant _ (fun st =>
      ∀ c ∈ st.1, x + c.1 ≠ 0 → c.2 = fullSignVal g₀' x (α : ZMod (P.G₀.order desc)) c.1 c.2.salt)
    (fun q st hinv a st' hmem => by
      simp only [OracleComp.withSampleList, type1TapeStep, PMF.monad_map_eq_map,
        PMF.pure_map] at hmem
      supp_cases hmem
      intro c hc hxc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hinv c h1 hxc
      · obtain rfl := List.mem_singleton.mp h2
        simp only [hxc, ↓reduceIte, fullSignVal])
    prog ([], ws) (by simp) out (log, rem) hz

private theorem type1_tape_le_sdh {d qₛ : ℕ} (hq : qₛ + 1 ≤ d) {A : FullAdaptiveForger P desc}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) (α : (ZMod (P.G₀.order desc))ˣ) :
    (((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ) qₛ).map List.ofFn).bind fun ws =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun x =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
          let pk := mkFullPK P desc γ x α
          (ProbOracleComp.runWith
            (OracleComp.withSampleList (1 : (ZMod (P.G₀.order desc))ˣ)
              (type1TapeStep P desc pk.g₀' x α)) (A pk) ([], ws)).bind fun ⟨out, log, _⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide (isT1Win P desc γ x α out log))) true ≤
    ((fullType1ToSDH P desc d qₛ A (KZGSRS.setup P desc d (α : ZMod (P.G₀.order desc)))).bind
      fun sol => letI := Classical.propDecidable
        PMF.pure (decide (IsSDHSolution P desc (α : ZMod (P.G₀.order desc)) sol))) true := by
  classical
  set srs := KZGSRS.setup P desc d (α : ZMod (P.G₀.order desc))
  have htau : srs.g1Tau ≠ 0 := smul_ne_zero α.ne_zero (P.G₁.generator_ne_zero desc)
  simp only [fullType1ToSDH, htau, ↓reduceIte, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ true fun ws hws => ?_
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hws
  set wVals := (List.ofFn f).map (Units.val : (ZMod (P.G₀.order desc))ˣ → ZMod (P.G₀.order desc))
  split
  · rename_i w hfind
    rw [PMF.pure_bind]
    exact le_pure_decide_sdh_root _ (by simpa using List.find?_some hfind)
  · rename_i hfind
    obtain ⟨hS, hnoRoot⟩ := srs_find_none_props (by simp [wVals]) hq hfind
    set S := wVals.toFinset
    let uUnit : (ZMod (P.G₀.order desc))ˣ := Units.mk0 _ (eval_shiftedProdPoly_ne_zero hnoRoot)
    simp only [PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ true fun x _ =>
      bind_units_le_mulRight uUnit _ _ fun μ => ?_
    let pkSim : FullPublicKey P desc :=
      ⟨simG₀ srs S μ, simG₁ srs S μ, x • simG₁ srs S μ, simVK srs S μ⟩
    have hpk : mkFullPK P desc (μ * uUnit) x α = pkSim := by
      ext <;> simp [mkFullPK, pkSim, srs, uUnit,
        simG₀_setup _ (by omega : S.card ≤ d),
        simG₁_setup _ (by omega : S.card ≤ d), simVK_setup _ hS]
    have hcongr := runWith_withSampleList_congr (1 : (ZMod (P.G₀.order desc))ˣ)
      (type1TapeStep P desc pkSim.g₀' x α) (type1SimStep srs S x μ)
      (fun w : (ZMod (P.G₀.order desc))ˣ => (w : ZMod (P.G₀.order desc)) ∈ S)
      (fun w hw => funext fun m => funext fun l => by
        by_cases hxm : x + m = 0 <;> simp only [type1TapeStep, type1SimStep, pkSim, hxm, ↓reduceIte]
        rw [← fullType1SimSig_setup (P := P) (desc := desc) (d := d)
          (α : ZMod (P.G₀.order desc)) x (by omega : S.card ≤ d)
          (μ : ZMod (P.G₀.order desc)) (m := m) hw w.ne_zero (hnoRoot _ hw)])
      (hA pkSim) [] (List.ofFn f) (by simp)
      (fun w hw => List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))
    simp only [hpk]
    rw [hcongr]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, sStar⟩, log, rem⟩ hz => ?_
    have hls := type1TapeStep_log_inv P desc pkSim.g₀' x α (A pkSim) (List.ofFn f) (hcongr ▸ hz)
    split
    · rename_i mᵢ sᵢ hfl
      rw [PMF.pure_bind]
      have hp := List.find?_some hfl
      simp only [decide_eq_true_eq] at hp
      have hαeq := P.G₁.toFamily.smul_generator_injective desc hp.2
      refine pure_decide_le fun _ => ?_
      simpa [fullType1Extract, hαeq, srs, KZGSRS.setup, sub_eq_add_neg] using
        isSDHSolution_of_root P desc (α := (α : ZMod _)) (m := -(α : ZMod _)) (add_neg_cancel _)
    · rename_i hfl
      rw [PMF.pure_bind]
      refine pure_decide_le fun ⟨hnoX, hver, hfresh, ⟨mᵢ, sᵢ⟩, hp, hcoll⟩ => False.elim ?_
      have hsᵢ := hls (mᵢ, sᵢ) hp (hnoX _ hp)
      rw [← congrArg FullPublicKey.g₀' hpk] at hsᵢ
      obtain ⟨hrne, hαeq⟩ := recoverY_eq_of_fullVerify_collision α.ne_zero
        (Units.ne_zero (μ * uUnit)) hsᵢ hver (fun heq => hfresh (heq ▸ hp)) hcoll
      have hnp : ¬ (sStar.salt ≠ sᵢ.salt ∧
          (recoverY mᵢ sᵢ.salt mStar sStar.salt) • P.G₁.generator desc = srs.g1Tau) := by
        simpa using List.find?_eq_none.mp hfl (mᵢ, sᵢ) hp
      exact hnp ⟨hrne, hαeq ▸ rfl⟩

/-- **Adaptive Type-1 `d`-SDH reduction** for Full Boneh–Boyen (fixed-group intermediate step
toward `#5739`, `#5293`): every `qₛ`-query adaptive forger (`qₛ + 1 ≤ d`) wins `fullType1Game`
with probability at most `succProb(sdhGame ... (fullType1ToSDH ...)) + qₛ / (q - 1)`. -/
theorem succProbability_fullType1Game_le_sdh {d qₛ : ℕ} (hq : qₛ + 1 ≤ d)
    {A : FullAdaptiveForger P desc} (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fullType1Game P desc A) ≤
      Game.succProbability (sdhGame P desc d (fullType1ToSDH P desc d qₛ A)) +
        (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0) := by
  classical
  refine succProb_le_add_div_of_mass (Nat.sub_pos_of_lt (P.G₀.prime_order desc).one_lt) ?_
  rw [div_eq_mul_inv]
  refine (fullGame_le_saltOracle hA (type1SaltOracle P desc) _
    (closeTo_fullSignProb_units (P := P) (desc := desc)) (isT1Win P desc)).trans
    (add_le_add ?_ le_rfl)
  pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ)
  refine (PMF.bind_apply_mono_on_support _ true fun α _ => ?_).trans
    (uniform_units_bind_le_zmod (fun α =>
      (fullType1ToSDH P desc d qₛ A (KZGSRS.setup P desc d α)).bind fun sol =>
        PMF.pure (decide (IsSDHSolution P desc α sol))) ?_)
  · pmf_hoist (PMF.uniformOfFintype (ZMod (P.G₀.order desc)))
    refine (PMF.bind_apply_mono_on_support _ true fun x _ =>
      PMF.bind_apply_mono_on_support _ true fun γ _ =>
        (type1_presample_eq P desc hA γ x α).le).trans ?_
    rw [bind_bind_hoist]
    exact type1_tape_le_sdh P desc hq hA α
  · simp only [fullType1ToSDH, KZGSRS.setup, zero_smul, ↓reduceIte, PMF.pure_bind,
      PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, Fin.val_zero, pow_zero, one_smul]
    exact ite_eq_left_iff.mpr fun h =>
      (h (by simpa using isSDHSolution_of_root P desc (α := 0) (m := 0) (by simp))).elim

private theorem type2_presample_split {qₛ : ℕ} {A : FullAdaptiveForger P desc}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) (γ : (ZMod (P.G₀.order desc))ˣ)
    (α : ZMod (P.G₀.order desc)) (y : (ZMod (P.G₀.order desc))ˣ) :
    let pk := mkFullPK P desc γ α y
    ((runLogPMF (type2SaltOracle P desc pk.g₀' α y) (A pk)).bind fun ⟨out, log⟩ =>
      letI := Classical.propDecidable
      PMF.pure (decide (isT2Win P desc γ α y out log))) true ≤
    (((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) qₛ).map List.ofFn).bind fun ws =>
      (ProbOracleComp.runWith
        (OracleComp.withSampleList (0 : ZMod (P.G₀.order desc))
          (type2TapeStep P desc pk.g₀' α y)) (A pk) ([], ws)).bind fun ⟨out, log, _⟩ =>
        letI := Classical.propDecidable
        PMF.pure (decide (isT2TapeWin P desc γ α y ws out log))) true +
      (qₛ : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) := by
  classical
  intro pk
  let onOracle : ZMod (P.G₀.order desc) →
      StateT (FullLog P desc × List (ZMod (P.G₀.order desc))) PMF
        (FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) := fun q st =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun w =>
      (type2TapeStep P desc pk.g₀' α y w q st.1).map fun p => (p.1, (p.2, st.2 ++ [w]))
  let μOn := ProbOracleComp.runWith onOracle (A pk) ([], [])
  have hforget : μOn.map (fun x => (x.1, x.2.1)) =
      runLogPMF (type2SaltOracle P desc pk.g₀' α y) (A pk) := by
    refine ProbOracleComp.runWith_map_state onOracle _ Prod.fst (fun m st => ?_) (A pk) ([], [])
    simp only [onOracle, type2TapeStep, type2SaltOracle, pmf_norm]
    relabel_uniform ((Equiv.subRight m).trans
      (Equiv.mulRight₀ (y : ZMod (P.G₀.order desc))⁻¹ (inv_ne_zero y.ne_zero))) with w
  have hlog_inv : ∀ z ∈ μOn.support,
      ∀ w ∈ z.2.2, ∃ c ∈ z.2.1, c.1 + (y : ZMod (P.G₀.order desc)) * c.2.salt = w :=
    fun z hz => ProbOracleComp.runWith_invariant onOracle
      (fun st => ∀ w ∈ st.2, ∃ c ∈ st.1, c.1 + (y : ZMod (P.G₀.order desc)) * c.2.salt = w)
      (fun q st hinv a st' hm => by
        simp only [onOracle, type2TapeStep, PMF.pure_map] at hm
        supp_cases hm
        intro w' hw'
        rcases List.mem_append.mp hw' with h1 | h2
        · obtain ⟨c, hc, heq⟩ := hinv w' h1
          exact ⟨c, List.mem_append_left _ hc, heq⟩
        · obtain rfl := List.mem_singleton.mp h2
          refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          simp only [fullSignVal]
          field_simp [y.ne_zero]
          ring)
      (A pk) ([], []) (by simp) z.1 z.2 hz
  have hpres := runWith_withSampleList_eq_online_suffix
    (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) (0 : ZMod (P.G₀.order desc))
    (type2TapeStep P desc pk.g₀' α y) (hA pk) [] []
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at hpres
  have hR := congrArg (fun ν => ν.bind fun ⟨out, log, ws⟩ =>
    PMF.pure (decide (isT2TapeWin P desc γ α y ws out log))) hpres
  simp only [pmf_norm] at hR
  rw [← hforget]
  simp only [pmf_norm]
  rw [hR]
  refine PMF.bind_apply_le_add_const_on_support μOn true fun ⟨out, log, used⟩ hz => ?_
  by_cases hwin : isT2Win P desc γ α y out log
  · simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hwin, ↓reduceIte]
    rcases hwin with hbx | ⟨hv, hfr⟩
    · simp [isT2TapeWin, hbx, PMF.pure_apply]
    · have hnu : out.1 + (y : ZMod (P.G₀.order desc)) * out.2.salt ∉ used := fun hin =>
        let ⟨c, hc, heq⟩ := hlog_inv _ hz _ hin
        hfr c hc heq.symm
      rw [show (1 : ℝ≥0∞) = ((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc)))
          (qₛ - used.length)).bind fun _ => PMF.pure true) true by simp [PMF.pure_apply]]
      refine (PMF.bind_apply_le_add_on_support _ true fun rem _ => pure_decide_le_add (P := True)
        fun _ => by_cases (fun hmr : out.1 + (y : ZMod _) * out.2.salt ∈ List.ofFn rem =>
          Or.inr hmr) fun hmr => Or.inl (Or.inr ⟨hv, by simp [hnu, hmr]⟩)).trans
        (add_le_add le_rfl ((mem_ofFn_iid_uniform_le _ _).trans ?_))
      rw [ZMod.card]
      exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.sub_le qₛ _)) _
  · simp [hwin, PMF.pure_apply]

private theorem type2_tape_le_sdh {d qₛ : ℕ} (hq : qₛ + 1 ≤ d) {A : FullAdaptiveForger P desc}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) (α : ZMod (P.G₀.order desc)) :
    (((PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order desc))) qₛ).map List.ofFn).bind fun ws =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun y =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ).bind fun γ =>
          let pk := mkFullPK P desc γ α y
          (ProbOracleComp.runWith
            (OracleComp.withSampleList (0 : ZMod (P.G₀.order desc))
              (type2TapeStep P desc pk.g₀' α y)) (A pk) ([], ws)).bind fun ⟨out, log, _⟩ =>
            letI := Classical.propDecidable
            PMF.pure (decide (isT2TapeWin P desc γ α y ws out log))) true ≤
    ((fullType2ToSDH P desc d qₛ A (KZGSRS.setup P desc d α)).bind fun sol =>
      letI := Classical.propDecidable
      PMF.pure (decide (IsSDHSolution P desc α sol))) true := by
  classical
  set srs := KZGSRS.setup P desc d α
  simp only [fullType2ToSDH, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ true fun ws hws => ?_
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hws
  split
  · rename_i w hfind
    rw [PMF.pure_bind]
    exact le_pure_decide_sdh_root _ (by simpa using List.find?_some hfind)
  · rename_i hfind
    obtain ⟨hS, hnoRoot⟩ := srs_find_none_props (by simp) hq hfind
    let uUnit : (ZMod (P.G₀.order desc))ˣ := Units.mk0 _ (eval_shiftedProdPoly_ne_zero hnoRoot)
    simp only [PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ true fun y _ =>
      bind_units_le_mulRight uUnit _ _ fun μ => ?_
    let pkSim : FullPublicKey P desc :=
      ⟨simG₀ srs (List.ofFn f).toFinset (μ : ZMod (P.G₀.order desc)),
        simG₁ srs (List.ofFn f).toFinset (μ : ZMod (P.G₀.order desc)),
        simVK srs (List.ofFn f).toFinset (μ : ZMod (P.G₀.order desc)),
        (y : ZMod (P.G₀.order desc)) •
          simG₁ srs (List.ofFn f).toFinset (μ : ZMod (P.G₀.order desc))⟩
    have hpk : mkFullPK P desc (μ * uUnit) α y = pkSim := by
      ext <;> simp [mkFullPK, pkSim, srs, uUnit,
        simG₀_setup _ (by omega : (List.ofFn f).toFinset.card ≤ d),
        simG₁_setup _ (by omega : (List.ofFn f).toFinset.card ≤ d), simVK_setup _ hS]
    simp only [hpk]
    rw [runWith_withSampleList_congr (0 : ZMod (P.G₀.order desc))
      (type2TapeStep P desc pkSim.g₀' α y) (type2SimStep srs (List.ofFn f).toFinset y μ)
      (· ∈ (List.ofFn f).toFinset)
      (fun w hw => funext fun m => funext fun l => by
        simp only [type2TapeStep, type2SimStep, pkSim]
        rw [← fullType2SimSig_setup (P := P) (desc := desc) (d := d) α y.ne_zero
          (by omega : (List.ofFn f).toFinset.card ≤ d) (μ : ZMod (P.G₀.order desc))
          (m := m) hw (hnoRoot w hw)])
      (hA pkSim) [] (List.ofFn f) (by simp) (fun _ hw => List.mem_toFinset.mpr hw)]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, sStar⟩, log, _⟩ _ => ?_
    split
    · rename_i mᵢ sᵢ hfl
      rw [PMF.pure_bind]
      exact le_pure_decide_sdh_root _ (by simpa using List.find?_some hfl)
    · rename_i hfl
      rw [PMF.pure_bind]
      refine pure_decide_le fun h₁ => ?_
      rcases h₁ with ⟨⟨mᵢ, sᵢ⟩, hp, hp0⟩ | ⟨hver, hfr⟩
      · have hnp : ¬ srs.g1Tau + mᵢ • P.G₁.generator desc = 0 := by
          simpa using List.find?_eq_none.mp hfl (mᵢ, sᵢ) hp
        exact (hnp ((setup_root_iff P desc d α mᵢ).mpr hp0)).elim
      · exact isSDHSolution_fullType2Extract (P := P) (desc := desc) (d := d)
          α (y : ZMod (P.G₀.order desc)) hS hnoRoot μ.ne_zero
          (by simpa [List.mem_toFinset] using hfr) (by simpa only [fullKeyVerify, hpk] using hver)

/-- **Adaptive Type-2 `d`-SDH reduction** for Full Boneh–Boyen (fixed-group intermediate step
toward `#5739`, `#5293`): every `qₛ`-query adaptive forger (`qₛ + 1 ≤ d`) wins `fullType2Game`
with probability at most `succProb(sdhGame ... (fullType2ToSDH ...)) + (2 * qₛ) / q`. -/
theorem succProbability_fullType2Game_le_sdh {d qₛ : ℕ} (hq : qₛ + 1 ≤ d)
    {A : FullAdaptiveForger P desc} (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fullType2Game P desc A) ≤
      Game.succProbability (sdhGame P desc d (fullType2ToSDH P desc d qₛ A)) +
        ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  classical
  refine succProb_le_add_div_of_mass (P.G₀.prime_order desc).pos ?_
  have hhop := fullGame_le_saltOracle hA (type2SaltOracle P desc) _
    (closeTo_fullSignProb_uniform (P := P) (desc := desc)) (isT2Win P desc)
  rw [← div_eq_mul_inv] at hhop
  rw [show ((2 * qₛ : ℕ) : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) =
      (qₛ : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) + (qₛ : ℝ≥0∞) / (P.G₀.order desc : ℝ≥0∞) by
    rw [← ENNReal.add_div]
    congr 1
    push_cast
    ring, ← add_assoc]
  refine hhop.trans (add_le_add ?_ le_rfl)
  pmf_hoist (PMF.uniformOfFintype (ZMod (P.G₀.order desc)))
  refine PMF.bind_apply_le_add_const_on_support _ true fun α _ => ?_
  pmf_hoist (occ := 2) (PMF.uniformOfFintype (ZMod (P.G₀.order desc))ˣ)
  refine (PMF.bind_apply_le_add_const_on_support _ true fun y _ =>
    PMF.bind_apply_le_add_const_on_support _ true fun γ _ =>
      type2_presample_split P desc hA γ α y).trans ?_
  rw [bind_bind_hoist]
  exact add_le_add (type2_tape_le_sdh P desc hq hA α) le_rfl

end Type1AndType2

/-! ### Combined `sEUF-CMA` and `EUF-CMA` bounds -/

section CombinedBounds

variable (P : PairingGroupFamily) (desc : P.G₀.Desc)

/-- Strong `sEUF-CMA` dominates existential `EUF-CMA` for Full Boneh–Boyen. -/
theorem succProbability_fullEufCmaGame_le_fullSufCmaGame (A : FullAdaptiveForger P desc) :
    Game.succProbability (fullEufCmaGame P desc A) ≤
      Game.succProbability (fullSufCmaGame P desc A) := by
  refine Game.succProbability_mono ?_
  unfold fullEufCmaGame fullSufCmaGame
  refine PMF.bind_apply_mono_on_support _ true fun _ _ =>
    PMF.bind_apply_mono_on_support _ true fun _ _ =>
    PMF.bind_apply_mono_on_support _ true fun _ _ =>
    PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, sStar⟩, log⟩ _ => ?_
  exact pure_decide_le fun ⟨hv, hfresh⟩ =>
    ⟨hv, fun hmem => hfresh (List.mem_map.mpr ⟨(mStar, sStar), hmem, rfl⟩)⟩

/-- **Type-1 / Type-2 dichotomy** for Full Boneh–Boyen: every valid fresh `sEUF-CMA` forgery
triggers either the Type-1 collision event or the Type-2 fresh-exponent / root-hit event. -/
theorem succProbability_fullSufCmaGame_le_add (A : FullAdaptiveForger P desc) :
    Game.succProbability (fullSufCmaGame P desc A) ≤
      Game.succProbability (fullType1Game P desc A) +
        Game.succProbability (fullType2Game P desc A) := by
  have hmass : (fullSufCmaGame P desc A) true ≤
      (fullType1Game P desc A) true + (fullType2Game P desc A) true := by
    unfold fullSufCmaGame fullType1Game fullType2Game
    simp only [PMF.bind_apply, ← tsum_add, ← mul_add]
    refine tsum_le_tsum fun γ => mul_le_mul' le_rfl (tsum_le_tsum fun x => mul_le_mul' le_rfl
      (tsum_le_tsum fun y => mul_le_mul' le_rfl (tsum_le_tsum fun ⟨⟨mStar, sStar⟩, log⟩ =>
        mul_le_mul' le_rfl (pure_decide_le_add fun ⟨hv, hfr⟩ => ?_))))
    by_cases hx0 : ∃ p ∈ log, x + p.1 = 0
    · exact Or.inr (Or.inl hx0)
    · have hnx0 : ∀ p ∈ log, x + p.1 ≠ 0 := fun p hp h0 => hx0 ⟨p, hp, h0⟩
      by_cases hcol : ∃ p ∈ log,
          mStar + (y : ZMod (P.G₀.order desc)) * sStar.salt =
            p.1 + (y : ZMod (P.G₀.order desc)) * p.2.salt
      · exact Or.inl ⟨hnx0, hv, hfr, hcol⟩
      · exact Or.inr (Or.inr ⟨hv, fun p hp h => hcol ⟨p, hp, h⟩⟩)
  ennreal_to_nnreal [Game.succProbability] using hmass

/-- **Adaptive `sEUF-CMA` reduction for Full Boneh–Boyen** (fixed-group intermediate step toward
`#5739` and `#5293`; word-level strict-PPT certification under `QSDHHard` remains open): for every
adaptive forger `A` making at most `qₛ` signing queries (`qₛ + 1 ≤ d`),
`succProb(fullSufCmaGame) ≤ succProb(sdhGame (fullType1ToSDH)) + succProb(sdhGame (fullType2ToSDH))
+ qₛ / (q - 1) + (2 * qₛ) / q`. -/
theorem succProbability_fullSufCmaGame_le_sdh {d qₛ : ℕ} (hq : qₛ + 1 ≤ d)
    {A : FullAdaptiveForger P desc} (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fullSufCmaGame P desc A) ≤
      Game.succProbability (sdhGame P desc d (fullType1ToSDH P desc d qₛ A)) +
        Game.succProbability (sdhGame P desc d (fullType2ToSDH P desc d qₛ A)) +
        (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0) +
        ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) := by
  have h1 := succProbability_fullType1Game_le_sdh P desc hq hA
  have h2 := succProbability_fullType2Game_le_sdh P desc hq hA
  calc
    Game.succProbability (fullSufCmaGame P desc A)
      ≤ Game.succProbability (fullType1Game P desc A) +
          Game.succProbability (fullType2Game P desc A) :=
        succProbability_fullSufCmaGame_le_add P desc A
    _ ≤ (Game.succProbability (sdhGame P desc d (fullType1ToSDH P desc d qₛ A)) +
          (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0)) +
        (Game.succProbability (sdhGame P desc d (fullType2ToSDH P desc d qₛ A)) +
          ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0)) := add_le_add h1 h2
    _ = _ := by ring

/-- **Adaptive `EUF-CMA` reduction for Full Boneh–Boyen** (fixed-group intermediate step toward
`#5739` and `#5293`; word-level strict-PPT certification under `QSDHHard` remains open): for every
adaptive forger `A` making at most `qₛ` signing queries (`qₛ + 1 ≤ d`),
`succProb(fullEufCmaGame) ≤ succProb(sdhGame (fullType1ToSDH)) + succProb(sdhGame (fullType2ToSDH))
+ qₛ / (q - 1) + (2 * qₛ) / q`. -/
theorem succProbability_fullEufCmaGame_le_sdh {d qₛ : ℕ} (hq : qₛ + 1 ≤ d)
    {A : FullAdaptiveForger P desc} (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fullEufCmaGame P desc A) ≤
      Game.succProbability (sdhGame P desc d (fullType1ToSDH P desc d qₛ A)) +
        Game.succProbability (sdhGame P desc d (fullType2ToSDH P desc d qₛ A)) +
        (qₛ : ℝ≥0) / ((P.G₀.order desc - 1 : ℕ) : ℝ≥0) +
        ((2 * qₛ : ℕ) : ℝ≥0) / (P.G₀.order desc : ℝ≥0) :=
  (succProbability_fullEufCmaGame_le_fullSufCmaGame P desc A).trans
    (succProbability_fullSufCmaGame_le_sdh P desc hq hA)

end CombinedBounds

end Cslib.Crypto.BonehBoyenSig
