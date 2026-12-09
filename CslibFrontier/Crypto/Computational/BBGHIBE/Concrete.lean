/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.BBGHIBE
public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Fixed-group selective-ID concrete reduction step for BBG '05 from asymmetric `ℓ`-BDHE

This module defines the fixed-group asymmetric (Type-3) Decision `ℓ`-Bilinear Diffie–Hellman
Exponent (`ℓ`-BDHE) experiments (`lbdheRealExperiment`, `lbdheRandomExperiment`,
`lbdheAdvantage`), the fixed-group typed selective-ID IND-sID-CPA experiment
(`bbgSelectiveExperiment`, `bbgSelectiveGame`, `bbgSelectiveAdv`), and the exact fixed-group
selective-ID simulator and reduction step (`bbgSimDistinguisher`,
`bbgSelectiveAdv_le_lbdheAdvantage`), after [BonehBoyenGoh2005].

## Scope and honest security caveats

This module provides a **fixed-group pointwise distributional reduction step** (not an asymptotic
IND-sID-CPA theorem or a source-registered `CslibFrontierResults/` formalization; the published
EUROCRYPT 2005 PDF was not inspected locally, so no internal section, theorem, or page locators
are asserted):
- `bbgSelectiveAdv_le_lbdheAdvantage` is a concrete fixed-group advantage bound over arbitrary
  unencoded `TargetState` and `GuessState` types with exact uniform exponent sampling in
  `ZMod (P.G₀.order d)` (`#4088`, `#5285`, `#5293`). It makes no asymptotic `ℓ`-BDHE hardness
  assumption and proves no word-level `IsPPT` certificate for `bbgSimDistinguisher`.
- Written additively over an asymmetric (Type-3) pairing `G₀ × G₁ → G_T`, using only `α¹, …, α^ℓ`
  in `G₁` and `α¹, …, α^ℓ, α^(ℓ + 2), …, α^(2ℓ)` in `G₀`.
- Produces one distinguisher per challenge bit (`false` / `true`) instead of flipping an internal
  challenge bit, giving a direct sum bound via the triangle inequality.
- Requires `0 < ℓ` so that `α • g₀` and `α • g₁` appear in the `ℓ`-BDHE tuple.

## Main definitions

* `Cslib.Crypto.BBGHIBE.lbdheY0Low`, `.lbdheY0High`, `.lbdheY1Low`: the `ℓ`-BDHE group powers
  `α¹, …, α^ℓ` in `G₀` and `G₁`, and `α^(ℓ + 2), …, α^(2ℓ)` in `G₀`.
* `Cslib.Crypto.BBGHIBE.lbdheRealExperiment`, `.lbdheRandomExperiment`, `.lbdheAdvantage`:
  fixed-group asymmetric Decision `ℓ`-BDHE experiments and distinguishing advantage.
* `Cslib.Crypto.BBGHIBE.bbgKeySpec`, `.BBGSelectiveChoice`, `.BBGSelectiveAdversary`,
  `.bbgRealKeyOracle`, `.bbgSelectiveExperiment`, `.bbgSelectiveGame`, `.bbgSelectiveAdv`:
  fixed-group typed selective-ID IND-sID-CPA game.
* `Cslib.Crypto.BBGHIBE.bbgSimDistinguisher`: fixed-group selective-ID-to-`ℓ`-BDHE distinguisher
  reduction.

## Main results

* `Cslib.Crypto.BBGHIBE.eval_lbdheReal_bbgSimDistinguisher`: exact `PMF` equality between the real
  `ℓ`-BDHE world and `bbgSelectiveGame`.
* `Cslib.Crypto.BBGHIBE.eval_lbdheRandom_bbgSimDistinguisher_eq`: exact `PMF` equality between
  `b = false` and `b = true` in the random `ℓ`-BDHE world.
* `Cslib.Crypto.BBGHIBE.bbgSelectiveAdv_le_lbdheAdvantage`: fixed-group concrete bound
  `bbgSelectiveAdv P d ℓ A ≤ lbdheAdvantage ... (sim false) + lbdheAdvantage ... (sim true)`.

## References

* [D. Boneh, X. Boyen, and E.-J. Goh, *Hierarchical Identity Based Encryption with Constant Size
  Ciphertext*][BonehBoyenGoh2005], EUROCRYPT 2005, LNCS 3494, pp. 440–456.
-/

public section

namespace Cslib.Crypto.BBGHIBE

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal Cslib.Probability.PMF

section LBDHE

variable (P : PairingGroupFamily)

/-! ### Fixed-group asymmetric Decision `ℓ`-BDHE experiments -/

/-- Low `G₀` powers `i ↦ α ^ (i + 1) • g₀` for `i : Fin ℓ` (exponents `1, …, ℓ`). -/
@[expose] def lbdheY0Low (d : P.G₀.Desc) (ℓ : ℕ) (α : ZMod (P.G₀.order d)) :
    Fin ℓ → P.G₀.Carrier d :=
  fun i => α ^ (i.val + 1) • P.G₀.generator d

/-- High `G₀` powers `i ↦ α ^ (ℓ + 2 + i) • g₀` for `i : Fin (ℓ - 1)` (exponents
`ℓ + 2, …, 2ℓ`, omitting the target exponent `ℓ + 1`). -/
@[expose] def lbdheY0High (d : P.G₀.Desc) (ℓ : ℕ) (α : ZMod (P.G₀.order d)) :
    Fin (ℓ - 1) → P.G₀.Carrier d :=
  fun i => α ^ (ℓ + 2 + i.val) • P.G₀.generator d

/-- Low `G₁` powers `i ↦ α ^ (i + 1) • g₁` for `i : Fin ℓ` (exponents `1, …, ℓ`). No `G₁` powers
above `ℓ` are required by the Type-3 BBG '05 reduction. -/
@[expose] def lbdheY1Low (d : P.G₀.Desc) (ℓ : ℕ) (α : ZMod (P.G₀.order d)) :
    Fin ℓ → P.G₁.Carrier d :=
  fun i => α ^ (i.val + 1) • P.G₁.generator d

/-- Real world of the fixed-group asymmetric Decision `ℓ`-BDHE experiment: draw uniform
`α, s : ZMod q` and pass the tuple with `Z = (s * α ^ (ℓ + 1)) • g_T`. -/
@[expose] noncomputable def lbdheRealExperiment (d : P.G₀.Desc) (ℓ : ℕ)
    (D : (Fin ℓ → P.G₀.Carrier d) → (Fin (ℓ - 1) → P.G₀.Carrier d) →
      (Fin ℓ → P.G₁.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d → ProbComp Bool) :
    Experiment := do
  let α ← ProbComp.uniform (ZMod (P.G₀.order d))
  let s ← ProbComp.uniform (ZMod (P.G₀.order d))
  D (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (lbdheY1Low P d ℓ α)
    (s • P.G₁.generator d) ((s * α ^ (ℓ + 1)) • P.GT.generator d)

/-- Random world of the fixed-group asymmetric Decision `ℓ`-BDHE experiment: draw uniform
`α, s, z : ZMod q` and pass the tuple with independent `Z = z • g_T`. -/
@[expose] noncomputable def lbdheRandomExperiment (d : P.G₀.Desc) (ℓ : ℕ)
    (D : (Fin ℓ → P.G₀.Carrier d) → (Fin (ℓ - 1) → P.G₀.Carrier d) →
      (Fin ℓ → P.G₁.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d → ProbComp Bool) :
    Experiment := do
  let α ← ProbComp.uniform (ZMod (P.G₀.order d))
  let s ← ProbComp.uniform (ZMod (P.G₀.order d))
  let z ← ProbComp.uniform (ZMod (P.G₀.order d))
  D (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (lbdheY1Low P d ℓ α)
    (s • P.G₁.generator d) (z • P.GT.generator d)

/-- Fixed-group asymmetric Decision `ℓ`-BDHE distinguishing advantage of `D`. -/
@[expose] noncomputable def lbdheAdvantage (d : P.G₀.Desc) (ℓ : ℕ)
    (D : (Fin ℓ → P.G₀.Carrier d) → (Fin (ℓ - 1) → P.G₀.Carrier d) →
      (Fin ℓ → P.G₁.Carrier d) → P.G₁.Carrier d → P.GT.Carrier d → ProbComp Bool) : ℝ≥0 :=
  Experiment.advantage (lbdheRealExperiment P d ℓ D) (lbdheRandomExperiment P d ℓ D)

/-! ### Fixed-group typed selective-ID IND-sID-CPA game -/

/-- Oracle specification for BBG '05 key extraction: takes an identity `ID` and returns `some sk`
for valid non-prefix queries or `none` when rejected. -/
abbrev bbgKeySpec (d : P.G₀.Desc) : List (ZMod (P.G₀.order d)) → Type :=
  fun _ => Option (BBGSK P d)

/-- Challenge message pair `(m₀, m₁)` and saved state returned by the first selective-ID stage. -/
@[ext]
structure BBGSelectiveChoice (d : P.G₀.Desc) (GuessState : Type) where
  /-- First challenge plaintext in `G_T`. -/
  m₀ : P.GT.Carrier d
  /-- Second challenge plaintext in `G_T`. -/
  m₁ : P.GT.Carrier d
  /-- State passed to the guessing stage. -/
  state : GuessState

/-- A fixed-group typed selective-ID IND-sID-CPA adversary against BBG '05 over group `d` and max
depth `ℓ`. -/
structure BBGSelectiveAdversary (d : P.G₀.Desc) (ℓ : ℕ) where
  /-- State saved between the target-commitment stage and the challenge-selection stage. -/
  TargetState : Type
  /-- State saved between the challenge-selection stage and the guessing stage. -/
  GuessState : Type
  /-- Commit to the target identity `ID*` before seeing `mpk`. -/
  target : ProbComp (List (ZMod (P.G₀.order d)) × TargetState)
  /-- Given `TargetState` and `mpk`, interact with the key oracle and output challenge plaintexts
  and saved state. -/
  choose : TargetState → BBGMPK P d ℓ →
    ProbOracleComp (bbgKeySpec P d) (BBGSelectiveChoice P d GuessState)
  /-- Given `GuessState` and challenge ciphertext `CT*`, interact with the key oracle and output a
  guess bit `b'`. -/
  guess : GuessState → BBGCT P d → ProbOracleComp (bbgKeySpec P d) Bool

/-- Honest logging key-extraction oracle in the selective-ID game: answers valid identities that
are **not** prefixes of `targetID`, logs answered queries, and returns `none` otherwise. -/
@[expose] noncomputable def bbgRealKeyOracle (d : P.G₀.Desc) (ℓ : ℕ) (msk : BBGMSK P d ℓ)
    (targetID ID : List (ZMod (P.G₀.order d))) :
    StateT (List (List (ZMod (P.G₀.order d)))) ProbComp (Option (BBGSK P d)) :=
  fun log =>
    if bbgValidIDBool ℓ ID && !decide (ID <+: targetID) then do
      let sk ← (bbgTypedHIBE P d ℓ).keyGen msk ID
      return (some sk, ID :: log)
    else
      return (none, log)

/-- The fixed-group typed selective-ID IND-sID-CPA experiment for challenge bit `b`. Returns
`false` if the adversary commits to an invalid target identity. -/
@[expose] noncomputable def bbgSelectiveExperiment (d : P.G₀.Desc) (ℓ : ℕ)
    (A : BBGSelectiveAdversary P d ℓ) (b : Bool) : Experiment := do
  let ⟨targetID, st₀⟩ ← A.target
  if bbgValidIDBool ℓ targetID then do
    let ⟨mpk, msk⟩ ← (bbgTypedHIBE P d ℓ).setup
    let oracle := bbgRealKeyOracle P d ℓ msk targetID
    let ⟨choice, log₁⟩ ← (ProbOracleComp.runState (A.choose st₀ mpk) oracle).run []
    let ct ← (bbgTypedHIBE P d ℓ).encrypt mpk targetID (if b then choice.m₁ else choice.m₀)
    let ⟨b', _log₂⟩ ← (ProbOracleComp.runState (A.guess choice.state ct) oracle).run log₁
    return b'
  else
    return false

/-- The law (`Game`) of `bbgSelectiveExperiment`. -/
@[expose] noncomputable def bbgSelectiveGame (d : P.G₀.Desc) (ℓ : ℕ)
    (A : BBGSelectiveAdversary P d ℓ) (b : Bool) : Game :=
  ProbComp.eval (bbgSelectiveExperiment P d ℓ A b)

/-- The selective-ID IND-sID-CPA distinguishing advantage of `A` over fixed group `d`. -/
@[expose] noncomputable def bbgSelectiveAdv (d : P.G₀.Desc) (ℓ : ℕ)
    (A : BBGSelectiveAdversary P d ℓ) : ℝ≥0 :=
  Game.advantage (bbgSelectiveGame P d ℓ A false) (bbgSelectiveGame P d ℓ A true)

/-! ### Selective-ID simulator and exact fixed-group reduction to `ℓ`-BDHE -/

private def bbgFirstDiffIdx {q : ℕ} (ID targetID : List (ZMod q)) : Option ℕ :=
  (List.range ID.length).find? fun j => decide (ID.getD j 0 ≠ targetID.getD j 0)

private theorem bbgFirstDiffIdx_some_of_not_prefix {q ℓ : ℕ}
    {ID targetID : List (ZMod q)} (hID : BBGValidID ℓ ID) (hnp : ¬ (ID <+: targetID)) :
    ∃ j, bbgFirstDiffIdx ID targetID = some j ∧ j < ID.length ∧
      ID.getD j 0 ≠ targetID.getD j 0 := by
  cases hfind : bbgFirstDiffIdx ID targetID with
  | some j =>
    exact ⟨j, rfl, List.mem_range.mp (List.mem_of_find?_eq_some hfind),
      by simpa using List.find?_some hfind⟩
  | none =>
    exfalso
    have heq (j : ℕ) (hj : j < ID.length) : ID.getD j 0 = targetID.getD j 0 := by
      simpa using List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
    by_cases hlen : ID.length ≤ targetID.length
    · refine hnp ⟨targetID.drop ID.length, List.ext_getElem (by simp [hlen]) fun i hi _ => ?_⟩
      by_cases h : i < ID.length
      · simpa [List.getElem_append_left h, List.getD_eq_getElem?_getD, h,
          lt_of_lt_of_le h hlen] using heq i h
      · simp [List.getElem_append_right (Nat.le_of_not_lt h),
          Nat.add_sub_cancel' (Nat.le_of_not_lt h)]
    · have htlt : targetID.length < ID.length := Nat.lt_of_not_le hlen
      exact hID.2 ID[targetID.length] (List.getElem_mem htlt) (by
        simpa [List.getD_eq_getElem?_getD, htlt, List.getElem?_eq_none le_rfl] using
          heq targetID.length htlt)

private def bbgLbdhePow₀ {d : P.G₀.Desc} {ℓ : ℕ}
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d) (e : ℕ) :
    P.G₀.Carrier d :=
  if h₁ : 1 ≤ e ∧ e ≤ ℓ then
    y₀Low ⟨e - 1, by omega⟩
  else if h₂ : ℓ + 2 ≤ e ∧ e ≤ 2 * ℓ then
    y₀High ⟨e - (ℓ + 2), by omega⟩
  else
    0

private theorem bbgLbdhePow₀_real {d : P.G₀.Desc} {ℓ : ℕ} (α : ZMod (P.G₀.order d)) {e : ℕ}
    (hlo : 1 ≤ e) (hhi : e ≤ 2 * ℓ) (hne : e ≠ ℓ + 1) :
    bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) e = α ^ e • P.G₀.generator d := by
  unfold bbgLbdhePow₀ lbdheY0Low lbdheY0High
  by_cases h : e ≤ ℓ
  · have h1 : 1 ≤ e ∧ e ≤ ℓ := ⟨hlo, h⟩
    simp only [h1, and_self, ↓reduceDIte, Nat.sub_add_cancel hlo]
  · have h1 : ¬ (1 ≤ e ∧ e ≤ ℓ) := by omega
    have h2 : ℓ + 2 ≤ e ∧ e ≤ 2 * ℓ := ⟨by omega, hhi⟩
    simp only [h1, ↓reduceDIte, h2, and_self, show ℓ + 2 + (e - (ℓ + 2)) = e by omega]

private def bbgImplicitMSK {d : P.G₀.Desc} {ℓ : ℕ}
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) : BBGMSK P d ℓ where
  α := α
  β := α ^ ℓ + β'
  δ := δ' - ∑ i : Fin ℓ, bbgPadID ℓ targetID i * α ^ (ℓ - i.val)
  h i := γ i + α ^ (ℓ - i.val)

private def bbgSimMPK {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₁Low : Fin ℓ → P.G₁.Carrier d)
    (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) : BBGMPK P d ℓ where
  u₁ := y₁Low ⟨0, hℓ⟩
  h₀Zero := δ' • P.G₀.generator d -
    ∑ i : Fin ℓ, bbgPadID ℓ targetID i • y₀Low ⟨ℓ - 1 - i.val, by omega⟩
  hsZero i := γ i • P.G₀.generator d + y₀Low ⟨ℓ - 1 - i.val, by omega⟩
  h₀One := δ' • P.G₁.generator d -
    ∑ i : Fin ℓ, bbgPadID ℓ targetID i • y₁Low ⟨ℓ - 1 - i.val, by omega⟩
  hsOne i := γ i • P.G₁.generator d + y₁Low ⟨ℓ - 1 - i.val, by omega⟩
  T := P.pair d (y₀Low ⟨ℓ - 1, by omega⟩ + β' • P.G₀.generator d) (y₁Low ⟨0, hℓ⟩)

private def bbgSimCT {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (sG₁ : P.G₁.Carrier d) (Z : P.GT.Carrier d)
    (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) (m : P.GT.Carrier d) : BBGCT P d where
  c₀ := sG₁
  c₁ := (δ' + ∑ i : Fin ℓ, bbgPadID ℓ targetID i * γ i) • sG₁
  c₂ := Z + β' • P.pair d (y₀Low ⟨0, hℓ⟩) sG₁ + m

private def bbgSimKeyAt {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d)
    (mpk : BBGMPK P d ℓ) (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) (j : ℕ) (hj : j < ℓ)
    (r' : ZMod (P.G₀.order d)) : BBGSK P d :=
  let Δ : Fin ℓ → ZMod (P.G₀.order d) := fun i => bbgPadID ℓ ID i - bbgPadID ℓ targetID i
  let jFin : Fin ℓ := ⟨j, hj⟩
  let inv := (Δ jFin)⁻¹
  let C := δ' + ∑ i : Fin ℓ, bbgPadID ℓ ID i * γ i
  let yj := y₀Low jFin
  let cross : P.G₀.Carrier d :=
    ∑ i ∈ Finset.univ.erase jFin,
      (inv * Δ i) • bbgLbdhePow₀ P y₀Low y₀High (ℓ - i.val + j + 1)
  { a₀ := β' • y₀Low ⟨0, hℓ⟩ + r' • bbgHash₀ P mpk ID - (inv * C) • yj - cross
    a₁ := r' • P.G₀.generator d - inv • yj
    bs := (List.range (ℓ - ID.length)).map fun m =>
      if hm : ID.length + m < ℓ then
        let kFin : Fin ℓ := ⟨ID.length + m, hm⟩
        r' • mpk.hsZero kFin - (inv * γ kFin) • yj -
          inv • bbgLbdhePow₀ P y₀Low y₀High (ℓ - (ID.length + m) + j + 1)
      else 0 }

private def bbgSimKey {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d)
    (mpk : BBGMPK P d ℓ) (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) (r' : ZMod (P.G₀.order d)) : BBGSK P d :=
  match bbgFirstDiffIdx ID targetID with
  | some j =>
    if hj : j < ℓ then
      bbgSimKeyAt P hℓ y₀Low y₀High mpk β' δ' γ targetID ID j hj r'
    else ⟨0, 0, []⟩
  | none => ⟨0, 0, []⟩

private noncomputable def bbgSimKeyOracle {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d)
    (mpk : BBGMPK P d ℓ) (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) :
    StateT (List (List (ZMod (P.G₀.order d)))) ProbComp (Option (BBGSK P d)) :=
  fun log =>
    if bbgValidIDBool ℓ ID && !decide (ID <+: targetID) then do
      let r' ← ProbComp.uniform (ZMod (P.G₀.order d))
      return (some (bbgSimKey P hℓ y₀Low y₀High mpk β' δ' γ targetID ID r'), ID :: log)
    else
      return (none, log)

/-- The fixed-group Decision `ℓ`-BDHE distinguisher simulating `bbgSelectiveExperiment` for
challenge bit `b`. -/
noncomputable def bbgSimDistinguisher (d : P.G₀.Desc) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (A : BBGSelectiveAdversary P d ℓ) (b : Bool)
    (y₀Low : Fin ℓ → P.G₀.Carrier d) (y₀High : Fin (ℓ - 1) → P.G₀.Carrier d)
    (y₁Low : Fin ℓ → P.G₁.Carrier d) (sG₁ : P.G₁.Carrier d) (Z : P.GT.Carrier d) :
    ProbComp Bool := do
  let ⟨targetID, st₀⟩ ← A.target
  if bbgValidIDBool ℓ targetID then do
    let β' ← ProbComp.uniform (ZMod (P.G₀.order d))
    let δ' ← ProbComp.uniform (ZMod (P.G₀.order d))
    let γ ← ProbComp.uniform (Fin ℓ → ZMod (P.G₀.order d))
    let mpk := bbgSimMPK P hℓ y₀Low y₁Low β' δ' γ targetID
    let oracle := bbgSimKeyOracle P hℓ y₀Low y₀High mpk β' δ' γ targetID
    let ⟨choice, log₁⟩ ← (ProbOracleComp.runState (A.choose st₀ mpk) oracle).run []
    let ct := bbgSimCT P hℓ y₀Low sG₁ Z β' δ' γ targetID (if b then choice.m₁ else choice.m₀)
    let ⟨b', _log₂⟩ ← (ProbOracleComp.runState (A.guess choice.state ct) oracle).run log₁
    return b'
  else
    return false

/-! #### Perfect simulation in the real world and hiding in the random world -/

private theorem bbgSimMPK_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) :
    bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID =
      bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID) := by
  have hexp (i : Fin ℓ) : ℓ - 1 - i.val + 1 = ℓ - i.val := by omega
  have hℓexp : ℓ - 1 + 1 = ℓ := by omega
  unfold bbgSimMPK bbgMPKOf bbgImplicitMSK lbdheY0Low lbdheY1Low
  congr 1
  · simp
  · rw [sub_smul, Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [hexp i, smul_smul]
  · funext i
    simp [hexp i, add_smul]
  · rw [sub_smul, Finset.sum_smul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [hexp i, smul_smul]
  · funext i
    simp [hexp i, add_smul]
  · simp only [hℓexp, zero_add, pow_one, ← add_smul, P.pair_smul_generator_smul_generator]
    exact congrArg (· • P.GT.generator d) (by ring)

private theorem bbgIdSum_implicit {d : P.G₀.Desc} {ℓ : ℕ}
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) (hID : ID.length ≤ ℓ) :
    let msk := bbgImplicitMSK P α β' δ' γ targetID
    bbgIdSum msk.δ msk.h ID =
      (δ' + ∑ i : Fin ℓ, bbgPadID ℓ ID i * γ i) +
        ∑ i : Fin ℓ, (bbgPadID ℓ ID i - bbgPadID ℓ targetID i) * α ^ (ℓ - i.val) := by
  dsimp only [bbgImplicitMSK]
  rw [bbgIdSum_eq_sum_padID _ _ _ hID]
  simp only [mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

private theorem bbgSimCT_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α s β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) (ht : targetID.length ≤ ℓ)
    (m : P.GT.Carrier d) :
    bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d)
        ((s * α ^ (ℓ + 1)) • P.GT.generator d) β' δ' γ targetID m =
      bbgCiphertext P (bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID)) targetID s m := by
  have hsum : bbgIdSum (bbgImplicitMSK P α β' δ' γ targetID).δ
      (bbgImplicitMSK P α β' δ' γ targetID).h targetID =
      δ' + ∑ i : Fin ℓ, bbgPadID ℓ targetID i * γ i := by
    rw [bbgIdSum_implicit P α β' δ' γ targetID targetID ht]
    simp
  refine BBGCT.ext rfl ?_ ?_
  · simp only [bbgSimCT, bbgCiphertext, bbgHash₁_mpkOf, hsum, smul_smul, mul_comm]
  · simp only [bbgSimCT, bbgCiphertext, lbdheY0Low, zero_add, pow_one,
      P.pair_smul_generator_smul_generator, bbgMPKOf, bbgImplicitMSK, smul_smul, ← add_smul]
    congr 1
    exact congrArg (· • P.GT.generator d) (by ring)

private theorem bbgSimKeyAt_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) (hID : ID.length ≤ ℓ)
    (j : ℕ) (hj : j < ID.length)
    (hdiff : ID.getD j 0 ≠ targetID.getD j 0) (r' : ZMod (P.G₀.order d)) :
    let hjℓ : j < ℓ := lt_of_lt_of_le hj hID
    let msk := bbgImplicitMSK P α β' δ' γ targetID
    let inv := (ID.getD j 0 - targetID.getD j 0)⁻¹
    bbgSimKeyAt P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
        (bbgMPKOf P msk) β' δ' γ targetID ID j hjℓ r' =
      bbgSecretKey P msk ID (r' - inv * α ^ (j + 1)) := by
  intro hjℓ msk inv
  set Δ : Fin ℓ → ZMod (P.G₀.order d) := fun i => bbgPadID ℓ ID i - bbgPadID ℓ targetID i
  have hinvΔ : inv * Δ ⟨j, hjℓ⟩ = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hdiff)
  have hinv_eq : (bbgPadID ℓ ID ⟨j, hjℓ⟩ - bbgPadID ℓ targetID ⟨j, hjℓ⟩)⁻¹ = inv := rfl
  have hpow (k : ℕ) : α ^ (j + 1) * α ^ (ℓ - k) = α ^ (ℓ - k + j + 1) := by
    rw [← pow_add]
    exact congrArg (α ^ ·) (by omega)
  refine BBGSK.ext ?_ ?_ ?_
  · dsimp only [bbgSimKeyAt, bbgSecretKey]
    rw [bbgHash₀_mpkOf, hinv_eq]
    have hcross : (∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin ℓ), (inv * Δ i) •
        bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (ℓ - i.val + j + 1)) =
        (∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin ℓ), (inv * Δ i) * α ^ (ℓ - i.val + j + 1)) •
          P.G₀.generator d := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hvne : i.val ≠ j := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      rw [bbgLbdhePow₀_real P α (by omega) (by omega) (by omega), smul_smul]
    change _ - ∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin ℓ), (inv * Δ i) •
        bbgLbdhePow₀ P (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (ℓ - i.val + j + 1) = _
    rw [hcross]
    simp only [lbdheY0Low, zero_add, pow_one, smul_smul, ← add_smul, ← sub_smul]
    congr 1
    have hmulsum : inv * α ^ (j + 1) * (∑ i : Fin ℓ, Δ i * α ^ (ℓ - i.val)) =
        α ^ (ℓ + 1) + ∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin ℓ),
          (inv * Δ i) * α ^ (ℓ - i.val + j + 1) := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hjℓ⟩ : Fin ℓ))]
      congr 1
      · calc inv * α ^ (j + 1) * (Δ ⟨j, hjℓ⟩ * α ^ (ℓ - j))
            = inv * Δ ⟨j, hjℓ⟩ * (α ^ (j + 1) * α ^ (ℓ - j)) := by ring
          _ = α ^ (ℓ + 1) := by rw [hinvΔ, hpow j, one_mul, Nat.sub_add_cancel (le_of_lt hjℓ)]
      · exact Finset.sum_congr rfl fun i _ => by rw [← hpow i.val]; ring
    have hterm : inv * α ^ (j + 1) * bbgIdSum msk.δ msk.h ID =
        inv * (δ' + ∑ i : Fin ℓ, bbgPadID ℓ ID i * γ i) * α ^ (j + 1) + α ^ (ℓ + 1) +
          ∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin ℓ), (inv * Δ i) * α ^ (ℓ - i.val + j + 1) := by
      rw [bbgIdSum_implicit P α β' δ' γ targetID ID hID, mul_add]
      exact (congrArg (_ + ·) hmulsum).trans (by ring)
    rw [show msk.α * msk.β + (r' - inv * α ^ (j + 1)) * bbgIdSum msk.δ msk.h ID =
        α ^ (ℓ + 1) + β' * α + r' * bbgIdSum msk.δ msk.h ID -
          inv * α ^ (j + 1) * bbgIdSum msk.δ msk.h ID by dsimp only [msk, bbgImplicitMSK]; ring,
      hterm]
    ring
  · simp only [bbgSimKeyAt, bbgSecretKey, lbdheY0Low, hinv_eq, smul_smul, ← sub_smul]
  · dsimp only [bbgSimKeyAt, bbgSecretKey, bbgMPKOf]
    rw [hinv_eq]
    refine List.map_congr_left fun m hm => ?_
    have hkm : ID.length + m < ℓ := by
      have := List.mem_range.mp hm
      omega
    simp only [hkm, ↓reduceDIte]
    rw [bbgLbdhePow₀_real P α (by omega) (by omega) (by omega)]
    simp only [lbdheY0Low, smul_smul, ← sub_smul]
    refine congrArg (· • P.G₀.generator d) ?_
    dsimp only [msk, bbgImplicitMSK]
    rw [← hpow (ID.length + m)]
    ring

private theorem eval_bbgSimKeyOracle_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d)))
    (log : List (List (ZMod (P.G₀.order d)))) :
    ProbComp.eval (bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α)
        (bbgMPKOf P (bbgImplicitMSK P α β' δ' γ targetID)) β' δ' γ targetID ID log) =
      ProbComp.eval (bbgRealKeyOracle P d ℓ
        (bbgImplicitMSK P α β' δ' γ targetID) targetID ID log) := by
  unfold bbgSimKeyOracle bbgRealKeyOracle
  by_cases hcond : (bbgValidIDBool ℓ ID && !decide (ID <+: targetID)) = true
  · simp only [hcond, ↓reduceIte, bbgTypedHIBE, pmf_norm, ProbComp.eval_uniform]
    have ⟨hvb, hnpb⟩ := Bool.and_eq_true_iff.mp hcond
    have hID : BBGValidID ℓ ID := bbgValidIDBool_eq_true_iff.mp hvb
    have hnp : ¬ (ID <+: targetID) := by simpa using hnpb
    obtain ⟨j, hfind, hjlt, hdiff⟩ := bbgFirstDiffIdx_some_of_not_prefix hID hnp
    have hjℓ : j < ℓ := lt_of_lt_of_le hjlt hID.1
    let shift : ZMod (P.G₀.order d) := (ID.getD j 0 - targetID.getD j 0)⁻¹ * α ^ (j + 1)
    relabel_uniform (Equiv.subRight shift) with r'
    simp only [bbgSimKey, hfind, hjℓ, ↓reduceDIte, Equiv.subRight_apply]
    rw [bbgSimKeyAt_eq P hℓ α β' δ' γ targetID ID hID.1 j hjlt hdiff r']
  · simp [hcond]

/-- **Perfect simulation in the real `ℓ`-BDHE world**: `lbdheRealExperiment` on
`bbgSimDistinguisher P d ℓ hℓ A b` has the **exact same `PMF`** as `bbgSelectiveGame P d ℓ A b`. -/
theorem eval_lbdheReal_bbgSimDistinguisher (d : P.G₀.Desc) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (A : BBGSelectiveAdversary P d ℓ) (b : Bool) :
    ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A b)) =
      bbgSelectiveGame P d ℓ A b := by
  unfold lbdheRealExperiment bbgSimDistinguisher bbgSelectiveGame bbgSelectiveExperiment
  simp only [pmf_norm, ProbComp.eval_uniform]
  pmf_hoist (ProbComp.eval A.target)
  refine congrArg _ (funext fun ⟨targetID, st₀⟩ => ?_)
  by_cases ht : bbgValidIDBool ℓ targetID = true
  · simp only [ht, ↓reduceIte, bbgTypedHIBE, pmf_norm, ProbComp.eval_uniform]
    have htlen : targetID.length ≤ ℓ := (bbgValidIDBool_eq_true_iff.mp ht).1
    refine congrArg _ (funext fun α => ?_)
    let eβ : ZMod (P.G₀.order d) ≃ ZMod (P.G₀.order d) := Equiv.addLeft (α ^ ℓ)
    let eδ : ZMod (P.G₀.order d) ≃ ZMod (P.G₀.order d) :=
      Equiv.subRight (∑ i : Fin ℓ, bbgPadID ℓ targetID i * α ^ (ℓ - i.val))
    let eγ : (Fin ℓ → ZMod (P.G₀.order d)) ≃ (Fin ℓ → ZMod (P.G₀.order d)) :=
      Equiv.addRight (fun i => α ^ (ℓ - i.val))
    let mpkSim (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d)) :=
      bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID
    let orSim (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d)) :=
      bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (mpkSim β' δ' γ)
        β' δ' γ targetID
    let realRun (s β δ : ZMod (P.G₀.order d)) (h : Fin ℓ → ZMod (P.G₀.order d)) : PMF Bool :=
      let msk : BBGMSK P d ℓ := ⟨α, β, δ, h⟩
      (ProbComp.eval ((ProbOracleComp.runState (A.choose st₀ (bbgMPKOf P msk))
          (bbgRealKeyOracle P d ℓ msk targetID)).run [])).bind fun ⟨choice, log₁⟩ =>
        (ProbComp.eval ((ProbOracleComp.runState
            (A.guess choice.state (bbgCiphertext P (bbgMPKOf P msk) targetID s
              (if b then choice.m₁ else choice.m₀)))
            (bbgRealKeyOracle P d ℓ msk targetID)).run log₁)).bind fun ⟨b', _⟩ => PMF.pure b'
    have hinner (s β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d)) :
        ((ProbComp.eval ((ProbOracleComp.runState (A.choose st₀ (mpkSim β' δ' γ))
            (orSim β' δ' γ)).run [])).bind fun ⟨choice, log₁⟩ =>
          (ProbComp.eval ((ProbOracleComp.runState
              (A.guess choice.state (bbgSimCT P hℓ (lbdheY0Low P d ℓ α) (s • P.G₁.generator d)
                ((s * α ^ (ℓ + 1)) • P.GT.generator d) β' δ' γ targetID
                (if b then choice.m₁ else choice.m₀)))
              (orSim β' δ' γ)).run log₁)).bind fun ⟨b', _⟩ => PMF.pure b') =
        realRun s (eβ β') (eδ δ') (eγ γ) := by
      have hor : (fun ID log => ProbComp.eval (orSim β' δ' γ ID log)) =
          (fun ID log => ProbComp.eval (bbgRealKeyOracle P d ℓ
            (bbgImplicitMSK P α β' δ' γ targetID) targetID ID log)) :=
        funext₂ fun ID log => by
          simpa only [orSim, mpkSim, bbgSimMPK_eq] using
            eval_bbgSimKeyOracle_eq P hℓ α β' δ' γ targetID ID log
      simp only [realRun, mpkSim, bbgSimMPK_eq P hℓ α β' δ' γ targetID,
        bbgSimCT_eq P hℓ α s β' δ' γ targetID htlen, ProbOracleComp.eval_runState, hor]
      rfl
    refine (congrArg _ (funext fun s => congrArg _ (funext fun β' =>
        congrArg _ (funext fun δ' => congrArg _ (funext fun γ => hinner s β' δ' γ))))).trans ?_
    trans ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
            (PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind fun h => realRun s β δ h)
    · refine congrArg _ (funext fun s => ?_)
      relabel_uniform eβ with β
      relabel_uniform eδ with δ
      relabel_uniform eγ with h
    · dsimp only [realRun]
      pmf_swap
  · simp only [ht, Bool.false_eq_true, ↓reduceIte, pmf_norm, PMF.bind_const]

/-- **Perfect hiding in the random `ℓ`-BDHE world**: when `Z = z • g_T` is uniform, `Z + m_b` is
uniform in `G_T` independent of `b`, so `bbgSimDistinguisher ... false` and `... true` have the
exact same `PMF`. -/
theorem eval_lbdheRandom_bbgSimDistinguisher_eq (d : P.G₀.Desc) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (A : BBGSelectiveAdversary P d ℓ) :
    ProbComp.eval (lbdheRandomExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false)) =
      ProbComp.eval (lbdheRandomExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true)) := by
  unfold lbdheRandomExperiment bbgSimDistinguisher
  simp only [pmf_norm, ProbComp.eval_uniform]
  pmf_hoist (ProbComp.eval A.target)
  refine congrArg _ (funext fun ⟨targetID, st₀⟩ => ?_)
  by_cases ht : bbgValidIDBool ℓ targetID = true
  · simp only [ht, ↓reduceIte, pmf_norm, ProbComp.eval_uniform]
    refine congrArg _ (funext fun α => congrArg _ (funext fun s => ?_))
    let mpkOf (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d)) :=
      bbgSimMPK P hℓ (lbdheY0Low P d ℓ α) (lbdheY1Low P d ℓ α) β' δ' γ targetID
    let orOf (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d)) :=
      bbgSimKeyOracle P hℓ (lbdheY0Low P d ℓ α) (lbdheY0High P d ℓ α) (mpkOf β' δ' γ)
        β' δ' γ targetID
    let runGuess (β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
        (st₁ : A.GuessState) (log₁ : List (List (ZMod (P.G₀.order d)))) (c₂ : P.GT.Carrier d) :
        PMF Bool :=
      (ProbComp.eval ((ProbOracleComp.runState
          (A.guess st₁ ⟨s • P.G₁.generator d,
            (δ' + ∑ i : Fin ℓ, bbgPadID ℓ targetID i * γ i) • (s • P.G₁.generator d), c₂⟩)
          (orOf β' δ' γ)).run log₁)).bind fun ⟨b', _⟩ => PMF.pure b'
    have hmove (pick : BBGSelectiveChoice P d A.GuessState → P.GT.Carrier d) :
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β' =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ' =>
              (PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind fun γ =>
                (ProbComp.eval ((ProbOracleComp.runState
                    (A.choose st₀ (mpkOf β' δ' γ)) (orOf β' δ' γ)).run [])).bind
                  fun ⟨choice, log₁⟩ =>
                  runGuess β' δ' γ choice.state log₁ (z • P.GT.generator d +
                    β' • P.pair d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) (s • P.G₁.generator d) +
                    pick choice)) =
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β' =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ' =>
            (PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind fun γ =>
              (ProbComp.eval ((ProbOracleComp.runState
                  (A.choose st₀ (mpkOf β' δ' γ)) (orOf β' δ' γ)).run [])).bind
                fun ⟨choice, log₁⟩ =>
                (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
                  runGuess β' δ' γ choice.state log₁ (z • P.GT.generator d +
                    β' • P.pair d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) (s • P.G₁.generator d) +
                    pick choice)) := by
      pmf_swap
    simp only [bbgSimCT, Bool.false_eq_true, ↓reduceIte]
    rw [hmove (·.m₀), hmove (·.m₁)]
    refine congrArg _ (funext fun β' => congrArg _ (funext fun δ' =>
      congrArg _ (funext fun γ => congrArg _ (funext fun ⟨choice, log₁⟩ => ?_))))
    have hshift (m : P.GT.Carrier d) :
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
          runGuess β' δ' γ choice.state log₁ (z • P.GT.generator d +
            β' • P.pair d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) (s • P.G₁.generator d) + m)) =
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
          runGuess β' δ' γ choice.state log₁ (z • P.GT.generator d)) := by
      obtain ⟨c₀, hc₀⟩ := P.GT.toFamily.smul_generator_surjective d
        (β' • P.pair d (lbdheY0Low P d ℓ α ⟨0, hℓ⟩) (s • P.G₁.generator d) + m)
      relabel_uniform (Equiv.addRight c₀) with z
      rw [add_assoc, ← hc₀, ← add_smul]
      rfl
    dsimp only
    rw [hshift choice.m₀, hshift choice.m₁]
  · simp [ht]

/-- **Fixed-group selective-ID concrete reduction step** (intermediate step toward
[BonehBoyenGoh2005]; word-level `IsPPT` certification and asymptotic IND-sID-CPA are tracked in
`#4088`, `#5285`, `#5293`, and `#5739`): over any fixed group `d` and depth `0 < ℓ`, the
selective-ID IND-sID-CPA advantage of any typed adversary `A` is bounded by the sum of the two
fixed-group asymmetric Decision `ℓ`-BDHE advantages of `bbgSimDistinguisher P d ℓ hℓ A false` and
`bbgSimDistinguisher P d ℓ hℓ A true`. -/
theorem bbgSelectiveAdv_le_lbdheAdvantage (d : P.G₀.Desc) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (A : BBGSelectiveAdversary P d ℓ) :
    bbgSelectiveAdv P d ℓ A ≤
      lbdheAdvantage P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false) +
        lbdheAdvantage P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true) := by
  rw [bbgSelectiveAdv,
    ← eval_lbdheReal_bbgSimDistinguisher P d ℓ hℓ A false,
    ← eval_lbdheReal_bbgSimDistinguisher P d ℓ hℓ A true]
  calc Game.advantage
        (ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false)))
        (ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true)))
      ≤ Game.advantage
          (ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false)))
          (ProbComp.eval (lbdheRandomExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false))) +
        Game.advantage
          (ProbComp.eval (lbdheRandomExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false)))
          (ProbComp.eval (lbdheRealExperiment P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true))) :=
        Game.advantage_triangle _ _ _
    _ = lbdheAdvantage P d ℓ (bbgSimDistinguisher P d ℓ hℓ A false) +
        lbdheAdvantage P d ℓ (bbgSimDistinguisher P d ℓ hℓ A true) := by
        congr 1
        rw [eval_lbdheRandom_bbgSimDistinguisher_eq P d ℓ hℓ A, Game.advantage_comm]
        rfl

end LBDHE

end Cslib.Crypto.BBGHIBE
