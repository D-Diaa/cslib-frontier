/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Pairing.BGLS
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontierTests.Crypto.Pairing

/-!
# Tests for BGLS aggregate signatures

Ordinary `module` client checks for `CslibFrontier.Crypto.Computational.Pairing.BGLS` over
`ZMod 11` and the shared `primePairing` / `d7` fixture: honest aggregation, incremental append,
permutation invariance, uniqueness and mismatched-length rejection, algebraic and probability-one
typed-ROM rogue-key attacks, strictness of `koskAdmissible` over single-occurrence KOSK (repeating
`pk*` on an already-signed message), rejection of uncertified co-signers and two fresh occurrences
of `pk*`, and a `(1, 1)`-query `KoskForger` exercising signing-query logging in `koskGame`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.BGLSAggregate

open Cslib Cslib.Crypto Cslib.Crypto.BGLS Cslib.Probability
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open CslibFrontierTests.Crypto.PrimeFieldGroups CslibFrontierTests.Crypto.Pairing

/-- Self-pairing `e(x, y) = x * y` on `ZMod 11`. -/
private abbrev e11 : ZMod 11 →ₗ[ZMod 11] ZMod 11 →ₗ[ZMod 11] ZMod 11 :=
  LinearMap.mul (ZMod 11) (ZMod 11)

private instance : Fact d7.val.Prime := ⟨d7.property⟩

/-- Honest 3-signer aggregation, incremental append, permutation invariance, tampered-signature
and unequal-length rejection, and uniqueness over `ZMod 11`. -/
example :
    let sks : List (ZMod 11) := [2, 3, 7]
    let pks := sks.map (· • (1 : ZMod 11))
    let hs : List (ZMod 11) := [4, 5, 6]
    let σ := (List.zipWith (· • ·) sks hs).sum
    verify e11 1 pks hs σ ∧
      verify e11 1 (pks ++ [5]) (hs ++ [8]) (σ + (5 : ZMod 11) • 8) ∧
      verify e11 1 [7, 2, 3] [6, 4, 5] σ ∧
      ¬ verify e11 1 pks hs (σ + 1) ∧
      ¬ verify e11 1 pks [4, 5] σ := by
  intro sks pks hs σ
  have hhon : verify e11 1 pks hs σ := verify_sum_honest e11 1 rfl
  have hsingle : verify e11 1 [5] [8] ((5 : ZMod 11) • 8) := by decide
  have hperm : (pks.zip hs).Perm ([7, 2, 3].zip [6, 4, 5]) := by decide
  refine ⟨hhon, verify_append hhon hsingle,
    (verify_perm e11 1 (pks₁ := pks) (hs₁ := hs) (pks₂ := [7, 2, 3]) (hs₂ := [6, 4, 5]) σ
      rfl rfl hperm).mp hhon, by decide, by decide⟩

/-- Non-degenerate algebraic rogue-key forgery (`pk₁ = 3`, `β = 5`, `pk₂ = 2 ≠ 0`, `pk₂ ≠ 3`,
`h = 4`, `σ = 9 ≠ 0`) and `β = 0` cancellation (`pk₂ = -3`, `σ = 0`), plus the probability-one
zero-query typed-ROM rogue-key attack on `primePairing` at `d7`. -/
example :
    let pk₂ : ZMod 11 := (5 : ZMod 11) • 1 - 3
    pk₂ ≠ 0 ∧ pk₂ ≠ 3 ∧ verify e11 1 [3, pk₂] [4, 4] ((5 : ZMod 11) • 4) ∧
      verify e11 1 [3, -3] [4, 4] 0 ∧
      (rogueKeyForger primePairing d7).CallBounded 0 0 ∧
      Game.succProbability (unrestrictedGame primePairing d7 (rogueKeyForger primePairing d7)) =
        1 := by
  exact ⟨by decide, by decide, rogueKey_attack e11 1 3 4 5,
    by simpa using rogueKey_attack e11 1 3 4 0,
    callBounded_rogueKeyForger primePairing d7,
    succProbability_unrestrictedGame_rogueKeyForger_eq_one primePairing d7⟩

/-- Boundary witnesses for `koskAdmissible` on `primePairing` at `d7`:
1. Strictness over single-occurrence KOSK: `pk = 3` repeats on signed `[false]` and fresh `[true]`,
   so `pks.count pk = 2 ≠ 1` yet `koskAdmissible = true` (and `asigFresh = true`).
2. Rejects an uncertified non-challenge key (`sk = none` for `pk' = 4 ≠ 3`).
3. Rejects two fresh occurrences of `pk = 3` (`countP = 2 ≠ 1`).
4. Accepts a single-occurrence certified fresh forgery via `koskAdmissible_of_count_one`. -/
example :
    let pk : primePairing.G₁.Carrier d7 := (3 : ZMod 7)
    let pks : List (primePairing.G₁.Carrier d7) := [(3 : ZMod 7), 3, 4]
    let ms : List (List Bool) := [[false], [true], [false, true]]
    let sks : List (Option (ZMod (primePairing.G₀.order d7))) := [none, none, some 4]
    let signed : List (List Bool) := [[false]]
    koskAdmissible primePairing d7 pk pks ms sks signed = true ∧
      pks.count pk = 2 ∧
      AggregateSignature.asigFresh pk pks ms signed = true ∧
      koskAdmissible primePairing d7 pk pks ms [none, none, none] signed = false ∧
      koskAdmissible primePairing d7 pk pks ms sks [] = false ∧
      koskAdmissible primePairing d7 pk [(3 : ZMod 7), 4] [[true], [false]] [none, some 4]
        signed = true := by
  intro pk pks ms sks signed
  have hadm : koskAdmissible primePairing d7 pk pks ms sks signed = true := by
    simp only [koskAdmissible, pk, pks, ms, sks, signed]
    decide
  have hfr : AggregateSignature.asigFresh pk pks ms signed = true := by
    convert asigFresh_of_koskAdmissible primePairing d7 hadm
  refine ⟨hadm, by decide, hfr, ?_, ?_, ?_⟩
  · simp only [koskAdmissible, pk, pks, ms, signed]
    decide
  · simp only [koskAdmissible, pk, pks, ms, sks]
    decide
  · exact koskAdmissible_of_count_one primePairing d7 rfl (by decide)
      (by simp only [pk]; decide) (by decide)

/-- Concrete `(1, 1)`-query `KoskForger` that signs `[false]`, hashes `[true]`, and replays the
already-signed message `[false]` on both entries alongside a certified co-signer `sk = 2` (so
`countP = 0` for every challenge key `pk`). -/
private noncomputable def replayKoskForger (P : PairingGroupFamily) (d : P.G₀.Desc) :
    KoskForger P d where
  Coins := Unit
  coins := PMF.pure ()
  forge pk _ := do
    let s ← OracleComp.query (.inl [false])
    let _ ← OracleComp.query (.inr [true])
    return ⟨[pk, (2 : ZMod (P.G₀.order d)) • P.G₁.generator d], [[false], [false]],
      [none, some 2], s + (2 : ZMod (P.G₀.order d)) • s⟩

/-- Exercising signing-query logging (`koskGame = 0` on a replayed message), `koskToSingleForger`
query overhead `(1, 1) → (1, 1 + 3)`, and both `succProbability_koskGame_le_single` and
`succProbability_koskGame_le_coCdh` on `primePairing` at `d7` with `N = 3`. -/
example :
    let A := replayKoskForger primePairing d7
    A.CallBounded 1 1 ∧
      (koskToSingleForger primePairing d7 3 A).CallBounded 1 (1 + 3) ∧
      koskGame primePairing d7 3 A true = 0 ∧
      Game.succProbability (koskGame primePairing d7 3 A) ≤
        Game.succProbability
          (eufCmaGame (primePairing.blsTypedROMScheme d7)
            (koskToSingleForger primePairing d7 3 A)) ∧
      (Game.succProbability (koskGame primePairing d7 3 A) : ℝ) ≤
        2.72 * ((1 : ℕ) + 1 : ℝ) * (Game.succProbability (do
          let α ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
          let β ← PMF.uniformOfFintype (ZMod (primePairing.G₀.order d7))
          let z ← primePairing.blsBankedReduction d7
            (koskToSingleForger primePairing d7 3 A) (1 + (1 + 3) + 1)
            ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
            (α • primePairing.G₀.generator d7) (α • primePairing.G₁.generator d7)
            (β • primePairing.G₀.generator d7)
          return decide (z = (α * β) • primePairing.G₀.generator d7)) : ℝ) := by
  have hgen : ∀ (P : PairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)],
      let A := replayKoskForger P d
      A.CallBounded 1 1 ∧
        (koskToSingleForger P d 3 A).CallBounded 1 (1 + 3) ∧
        koskGame P d 3 A true = 0 ∧
        Game.succProbability (koskGame P d 3 A) ≤
          Game.succProbability
            (eufCmaGame (P.blsTypedROMScheme d) (koskToSingleForger P d 3 A)) ∧
        (Game.succProbability (koskGame P d 3 A) : ℝ) ≤
          2.72 * ((1 : ℕ) + 1 : ℝ) * (Game.succProbability (do
            let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
            let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
            let z ← P.blsBankedReduction d (koskToSingleForger P d 3 A) (1 + (1 + 3) + 1)
              ((PMF.uniformOfFintype (Fin (1 + 1))).map fun i => decide (i.val = 0))
              (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
            return decide (z = (α * β) • P.G₀.generator d)) : ℝ) := by
    intro P d _ A
    have hcb : A.CallBounded 1 1 := fun _ _ =>
      ⟨((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind
        fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide),
       ((OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inl [false])).bind
        fun _ => (OracleComp.IsCostBounded.query (spec := ForgerSpec _ _ _ _) (Sum.inr [true])).bind
        fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by decide)⟩
    have hzero : koskGame P d 3 A true = 0 := by
      by_contra hne
      have hmem : true ∈ (koskGame P d 3 A).support := (PMF.mem_support_iff _ _).mpr hne
      rw [koskGame_eq] at hmem
      simp only [A, replayKoskForger, interp_norm, handler, StateT.run] at hmem
      simp [Bind.bind, Pure.pure, StateT.bind, StateT.pure, koskAdmissible] at hmem
    exact ⟨hcb, callBounded_koskToSingleForger P d 3 hcb, hzero,
      succProbability_koskGame_le_single P d 3 A,
      succProbability_koskGame_le_coCdh P d 3 A hcb⟩
  have hdec : ∀ (a b : ZMod d7.val),
      @decide (a = b) (primePairing.G₀.instDecidableEqCarrier d7 a b) =
        @decide (a = b) (ZMod.decidableEq d7.val a b) :=
    fun _ _ => congrArg (@decide _) (Subsingleton.elim _ _)
  simpa only [hdec] using hgen primePairing d7

end CslibFrontierTests.Crypto.BGLSAggregate
