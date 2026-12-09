/-
Copyright (c) 2026 D-Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: D-Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.BatchVerify
import CslibFrontier.Probability.LinearCombination
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.UniformRelabel

/-!
# 1-Corrupted Active Simulation for Replicated 3PC Multiplication with Batch Verification

This module proves 1-corrupted active simulation with abort for 1-round 3-party replicated secret
sharing (RSS) multiplication paired with post-execution batched verification (`batchMulVerify` from
`CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.BatchVerify`), motivated by
[FurukawaLindellNofWeinstein2017], [ArakiBarakFurukawaLichterLindellNofOharaWatzmanWeinstein2017],
and [ChidaGenkinHamadaIkarashiKikuchiLindellNof2018].

Against any single actively corrupted (possibly rushing, adaptive) party `c : Fin 3` running an
arbitrary strategy `adv : Mal3Adversary M F`:

1. **Exact real/ideal simulation (`malicious3PC_sim_equiv`):** the real joint distribution
   `malicious3PCReal` of `c`'s complete transcript view, extracted effective additive errors
   `(e, e_dot)`, and every party's acceptance bit equals `malicious3PCSim`, which receives only
   `c`'s replicated input views `(partyHold (a m) c, partyHold (b m) c)` and never inspects the
   honest parties' hidden shares `a m (c + 2), b m (c + 2)`.
2. **Active security with abort (`malicious3PC_active_cheat_prob_le`):** over any finite field `F`,
   the probability that `adv` injects any nonzero multiplication error (`∃ m, e_m ≠ 0`) while an
   honest party `j ≠ c` accepts is at most `1 / Fintype.card F`.
3. **Honest completeness (`malicious3PC_honest_complete`):** under `mal3HonestAdversary c`, all
   extracted errors vanish and every party accepts with probability `1`.

## Scope

* Motivated by [FurukawaLindellNofWeinstein2017],
  [ArakiBarakFurukawaLichterLindellNofOharaWatzmanWeinstein2017], and
  [ChidaGenkinHamadaIkarashiKikuchiLindellNof2018], presented as a standalone active-security model
  and exact-`PMF` simulation proof rather than a source-indexed formalization of specific cited
  theorems (proceedings PDFs were not inspected firsthand; no internal section or theorem numbers
  are claimed).
* Models a single fixed batch of `M` multiplications with explicit uniform zero-sharings, uniform
  mask shares `a'`, and an explicit uniform challenge `r : Fin M → F`, rather than full reactive
  arithmetic-circuit composition or PRG-derived correlated randomness.
* The security model is standalone (`Mal3ExecOutcome`, `malicious3PCReal`, `malicious3PCSim`),
  extending the additive-error and `batchMulVerifyActive` primitives from
  `CslibFrontier.Crypto.Protocols.MPC.Replicated3PC.BatchVerify`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.Mal3Stage1View`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.Mal3Adversary`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.Mal3ExecOutcome`: active adversary view, strategy,
  and joint real/ideal execution outcome.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.Mal3RealRand`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.Mal3SimRand`: structured randomness spaces for the real
  execution and the 1-corrupted ideal simulator.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.malicious3PCRealDet`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.malicious3PCReal`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.malicious3PCSimDet`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.malicious3PCSim`,
  `Cslib.Crypto.Protocols.MPC.Replicated3PC.mal3HonestAdversary`: real execution, ideal simulator,
  and honest party strategy.

## Main results

* `Cslib.Crypto.Protocols.MPC.Replicated3PC.malicious3PC_sim_equiv`: exact distributional equality
  between the real 1-corrupted execution and the simulator receiving only `c`'s input views.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.malicious3PC_active_cheat_prob_le`: active cheating
  probability bound `≤ 1 / Fintype.card F` against any rushing adaptive adversary.
* `Cslib.Crypto.Protocols.MPC.Replicated3PC.malicious3PC_honest_complete`: probability-1 honest
  completeness with zero extracted errors.

## References

* [J. Furukawa, Y. Lindell, A. Nof, O. Weinstein, *High-Throughput Secure Three-Party Computation
  for Malicious Adversaries and an Honest Majority*][FurukawaLindellNofWeinstein2017],
  EUROCRYPT 2017, LNCS 10211, pp. 225–255 (background motivation).
* [T. Araki, A. Barak, J. Furukawa, T. Lichter, Y. Lindell, A. Nof, K. Ohara, A. Watzman,
  O. Weinstein, *Optimized Honest-Majority MPC for Malicious Adversaries — Breaking the
  1 Billion-Gate Per Second
  Barrier*][ArakiBarakFurukawaLichterLindellNofOharaWatzmanWeinstein2017], IEEE S&P 2017,
  pp. 843–862 (background motivation).
* [K. Chida, D. Genkin, K. Hamada, D. Ikarashi, R. Kikuchi, Y. Lindell, A. Nof, *Fast Large-Scale
  Honest-Majority MPC for Malicious Adversaries*][ChidaGenkinHamadaIkarashiKikuchiLindellNof2018],
  CRYPTO 2018, LNCS 10993, pp. 34–64 (background motivation).
-/

public section

namespace Cslib.Crypto.Protocols.MPC.Replicated3PC

open Cslib.Probability
open scoped BigOperators ENNReal

/-- Corrupted party `c`'s Stage-1 view (inputs, local zero-shares, and shares received from
`c + 1` in the multiplication and dot-product round). -/
@[ext] structure Mal3Stage1View (M : ℕ) (F : Type*) where
  /-- Party `c`'s replicated input shares of `a`. -/
  aView : Fin M → F × F
  /-- Party `c`'s replicated input shares of `b`. -/
  bView : Fin M → F × F
  /-- Party `c`'s replicated shares of the masking vector `a'`. -/
  a'View : Fin M → F × F
  /-- Party `c`'s additive zero-shares `α_m c` for the `M` multiplications. -/
  αView : Fin M → F
  /-- Party `c`'s additive zero-share `α' c` for the masking dot-product. -/
  α'View : F
  /-- Multiplication shares `c_m (c + 1)` received by `c` from honest party `c + 1`. -/
  zNext : Fin M → F
  /-- Masking dot-product share `c' (c + 1)` received by `c` from honest party `c + 1`. -/
  z'Next : F

/-- Arbitrary (possibly rushing, adaptive) active adversary corrupting a single party `c : Fin 3`.
-/
structure Mal3Adversary (M : ℕ) (F : Type*) where
  /-- Stage-1 outgoing multiplication shares sent by `c` to `c + 2`. -/
  mulMsg : Mal3Stage1View M F → Fin M → F
  /-- Stage-1 outgoing masking dot-product share sent by `c` to `c + 2`. -/
  dotMsg : Mal3Stage1View M F → F
  /-- Stage-2 `rss3OpenVerify` opening messages for `ρ_m` sent by `c`, given `(v1, r, ρMissing)`.
  -/
  openRhoMsg : Mal3Stage1View M F → (Fin M → F) → (Fin M → F) → Fin M → Fin 3 → F
  /-- Stage-3 `rss3OpenVerify` opening messages for `T` sent by `c`, given Stage-1/2 view and the
  optional `T`-shares received from `c + 1` and `c + 2`. -/
  openTMsg : Mal3Stage1View M F → (Fin M → F) → (Fin M → F) →
    Option F → Option F → Fin 3 → F

/-- Joint execution outcome recording the corrupted party's full transcript view, the extracted
additive multiplication and dot-product errors, and every party's final acceptance bit. -/
@[ext] structure Mal3ExecOutcome (M : ℕ) (F : Type*) where
  /-- Corrupted party `c`'s Stage-1 view. -/
  stage1 : Mal3Stage1View M F
  /-- Public random verification challenge `r : Fin M → F`. -/
  challenge : Fin M → F
  /-- Honest missing shares `ρ_m (c + 2)` received by `c` in Stage 2. -/
  rhoMissing : Fin M → F
  /-- Optional missing share `T (c + 2)` received by `c` from `c + 1` in Stage 3. -/
  tFromNext : Option F
  /-- Optional missing share `T (c + 2)` received by `c` from `c + 2` in Stage 3. -/
  tFromPrev : Option F
  /-- Extracted effective additive multiplication errors `e_m = reconstruct c_m - a_m * b_m`. -/
  extractedMulErr : Fin M → F
  /-- Extracted effective additive dot-product error `e_dot`. -/
  extractedDotErr : F
  /-- Final acceptance bit of each party `j : Fin 3` (`false` on abort or `T ≠ 0`). -/
  honestAccepted : Fin 3 → Bool

/-- Randomness sampled in the real execution: party `c`'s mask and zero-share views, the public
challenge `r`, and the honest parties' hidden mask and zero-share components. -/
@[ext] structure Mal3RealRand (M : ℕ) (F : Type*) where
  /-- Party `c`'s replicated shares of the masking vector `a'`. -/
  a'View : Fin M → F × F
  /-- Party `c`'s additive zero-shares `α_m c` for the `M` multiplications. -/
  αView : Fin M → F
  /-- Party `c`'s additive zero-share `α' c` for the masking dot-product. -/
  α'View : F
  /-- Public random verification challenge `r : Fin M → F`. -/
  challenge : Fin M → F
  /-- Honest party `c + 1`'s additive zero-shares `α_m (c + 1)` for the `M` multiplications. -/
  αNext : Fin M → F
  /-- Honest hidden shares `a' m (c + 2)` of the masking vector `a'`. -/
  a'Hidden : Fin M → F
  /-- Honest party `c + 1`'s additive zero-share `α' (c + 1)` for the masking dot-product. -/
  α'Next : F

/-- Randomness sampled by the 1-corrupted ideal simulator: party `c`'s mask and zero-share views,
the public challenge `r`, and uniformly simulated incoming shares `(zNext, rhoMissing, z'Next)`. -/
@[ext] structure Mal3SimRand (M : ℕ) (F : Type*) where
  /-- Party `c`'s replicated shares of the masking vector `a'`. -/
  a'View : Fin M → F × F
  /-- Party `c`'s additive zero-shares `α_m c` for the `M` multiplications. -/
  αView : Fin M → F
  /-- Party `c`'s additive zero-share `α' c` for the masking dot-product. -/
  α'View : F
  /-- Public random verification challenge `r : Fin M → F`. -/
  challenge : Fin M → F
  /-- Simulated incoming multiplication shares `c_m (c + 1)`. -/
  zNext : Fin M → F
  /-- Simulated incoming masked opening shares `ρ_m (c + 2)`. -/
  rhoMissing : Fin M → F
  /-- Simulated incoming masking dot-product share `c' (c + 1)`. -/
  z'Next : F

instance {M : ℕ} {F : Type*} [Nonempty F] : Nonempty (Mal3RealRand M F) :=
  let ⟨x⟩ := ‹Nonempty F›
  ⟨⟨fun _ => (x, x), fun _ => x, x, fun _ => x, fun _ => x, fun _ => x, x⟩⟩

instance {M : ℕ} {F : Type*} [Nonempty F] : Nonempty (Mal3SimRand M F) :=
  let ⟨x⟩ := ‹Nonempty F›
  ⟨⟨fun _ => (x, x), fun _ => x, x, fun _ => x, fun _ => x, fun _ => x, x⟩⟩

noncomputable instance {M : ℕ} {F : Type*} [Fintype F] : Fintype (Mal3RealRand M F) :=
  Fintype.ofEquiv
    ((Fin M → F × F) × (Fin M → F) × F × (Fin M → F) × (Fin M → F) × (Fin M → F) × F)
    { toFun
        | (a'View, αView, α'View, challenge, αNext, a'Hidden, α'Next) =>
          ⟨a'View, αView, α'View, challenge, αNext, a'Hidden, α'Next⟩
      invFun ω := (ω.a'View, ω.αView, ω.α'View, ω.challenge, ω.αNext, ω.a'Hidden, ω.α'Next)
      left_inv _ := rfl
      right_inv _ := rfl }

noncomputable instance {M : ℕ} {F : Type*} [Fintype F] : Fintype (Mal3SimRand M F) :=
  Fintype.ofEquiv
    ((Fin M → F × F) × (Fin M → F) × F × (Fin M → F) × (Fin M → F) × (Fin M → F) × F)
    { toFun
        | (a'View, αView, α'View, challenge, zNext, rhoMissing, z'Next) =>
          ⟨a'View, αView, α'View, challenge, zNext, rhoMissing, z'Next⟩
      invFun ω := (ω.a'View, ω.αView, ω.α'View, ω.challenge, ω.zNext, ω.rhoMissing, ω.z'Next)
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Deterministic real execution of 1-round 3PC RSS multiplication, masking dot-product, and
`batchMulVerifyActive` against active adversary `adv` corrupting party `c : Fin 3`. -/
@[expose] def malicious3PCRealDet {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b : Fin M → RSS3Share F) (c : Fin 3) (adv : Mal3Adversary M F)
    (ω : Mal3RealRand M F) : Mal3ExecOutcome M F :=
  let r := ω.challenge
  let a' : Fin M → RSS3Share F := fun m => rss3OfPartyHold c (ω.a'View m) (ω.a'Hidden m)
  let α : Fin M → RSS3Share F := fun m => rss3ZeroOfPair c (ω.αView m, ω.αNext m)
  let α' : RSS3Share F := rss3ZeroOfPair c (ω.α'View, ω.α'Next)
  let zNext : Fin M → F := fun m => rss3MulLocal (a m) (b m) (α m) (c + 1)
  let z'Next : F := rss3DotProd a' b α' (c + 1)
  let v1 : Mal3Stage1View M F :=
    ⟨fun m => partyHold (a m) c, fun m => partyHold (b m) c,
      ω.a'View, ω.αView, ω.α'View, zNext, z'Next⟩
  let advMul : Fin M → F := adv.mulMsg v1
  let advDot : F := adv.dotMsg v1
  let cShare : Fin M → RSS3Share F := fun m => rss3MulActive (a m) (b m) (α m) c (advMul m)
  let c'Share : RSS3Share F := rss3DotProdActive a' b α' c advDot
  let ρShare := batchMulRhoShare a a' r
  let ρMissing : Fin M → F := fun m => ρShare m (c + 2)
  let advOpenRho := adv.openRhoMsg v1 r ρMissing
  let rhoOk (j : Fin 3) : Bool :=
    decide (∀ m : Fin M, (rss3OpenVerifyActive (ρShare m) c (advOpenRho m) j).isSome)
  let tShare := batchMulTShare b cShare c'Share r (batchMulRho a a' r)
  let tFromNext : Option F := if rhoOk (c + 1) then some (tShare (c + 2)) else none
  let tFromPrev : Option F := if rhoOk (c + 2) then some (tShare (c + 2)) else none
  let advOpenT := adv.openTMsg v1 r ρMissing tFromNext tFromPrev
  { stage1 := v1
    challenge := r
    rhoMissing := ρMissing
    tFromNext := tFromNext
    tFromPrev := tFromPrev
    extractedMulErr := fun m => mulErr (a m) (b m) (cShare m)
    extractedDotErr := dotErr a' b c'Share
    honestAccepted := fun j =>
      batchMulVerifyActive a b cShare a' c'Share r c advOpenRho advOpenT j }

/-- Real execution distribution of active 3PC multiplication and `batchMulVerifyActive` over fresh
uniform masks `a'`, uniform zero-sharings `(α, α')`, and uniform challenge `r`. -/
@[expose] noncomputable def malicious3PCReal {M : ℕ} {F : Type} [CommRing F] [Fintype F]
    [DecidableEq F] (a b : Fin M → RSS3Share F) (c : Fin 3) (adv : Mal3Adversary M F) :
    PMF (Mal3ExecOutcome M F) :=
  (PMF.uniformOfFintype (Mal3RealRand M F)).map (malicious3PCRealDet a b c adv)

/-- Deterministic 1-corrupted active simulator: receives only `c`'s input views `(aView, bView)`
(never the honest parties' hidden shares `a m (c + 2), b m (c + 2)`), extracts `(e, e_dot)` from
`c`'s Stage-1 messages, synthesizes `T (c + 2)` from `(r, e, e_dot)`, and aborts iff
`rss3OpenVerifyActive` fails or `T ≠ 0`. -/
@[expose] def malicious3PCSimDet {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (aView bView : Fin M → F × F) (c : Fin 3) (adv : Mal3Adversary M F)
    (ω : Mal3SimRand M F) : Mal3ExecOutcome M F :=
  let r := ω.challenge
  let v1 : Mal3Stage1View M F :=
    ⟨aView, bView, ω.a'View, ω.αView, ω.α'View, ω.zNext, ω.z'Next⟩
  let advMul : Fin M → F := adv.mulMsg v1
  let advDot : F := adv.dotMsg v1
  let e : Fin M → F := fun m => advMul m - rss3MulLocalOfHold (aView m) (bView m) (ω.αView m)
  let eDot : F := advDot - (rss3DotProdLocal ω.a'View bView + ω.α'View)
  let advOpenRho := adv.openRhoMsg v1 r ω.rhoMissing
  let ρC : Fin M → F := fun m => r m * (aView m).1 - (ω.a'View m).1
  let ρC1 : Fin M → F := fun m => r m * (aView m).2 - (ω.a'View m).2
  let ρVal : Fin M → F := fun m => ρC m + ρC1 m + ω.rhoMissing m
  let rhoOkNext : Bool := decide (∀ m : Fin M, advOpenRho m (c + 1) = ρC m)
  let rhoOkPrev : Bool := decide (∀ m : Fin M, advOpenRho m (c + 2) = ρC1 m)
  let tVal : F := (∑ m, r m * e m) - eDot
  let tC : F := (∑ m, r m * advMul m) - advDot - ∑ m, ρVal m * (bView m).1
  let tC1 : F := (∑ m, r m * ω.zNext m) - ω.z'Next - ∑ m, ρVal m * (bView m).2
  let tMissing : F := tVal - tC - tC1
  let tFromNext : Option F := if rhoOkNext then some tMissing else none
  let tFromPrev : Option F := if rhoOkPrev then some tMissing else none
  let advOpenT := adv.openTMsg v1 r ω.rhoMissing tFromNext tFromPrev
  let acc (j : Fin 3) : Bool :=
    if j = c then decide (tVal = 0)
    else if j = c + 1 then rhoOkNext && decide (advOpenT (c + 1) = tC) && decide (tVal = 0)
    else rhoOkPrev && decide (advOpenT (c + 2) = tC1) && decide (tVal = 0)
  { stage1 := v1
    challenge := r
    rhoMissing := ω.rhoMissing
    tFromNext := tFromNext
    tFromPrev := tFromPrev
    extractedMulErr := e
    extractedDotErr := eDot
    honestAccepted := acc }

/-- Ideal 1-corrupted active simulator distribution (independent of honest hidden shares). -/
@[expose] noncomputable def malicious3PCSim {M : ℕ} {F : Type} [CommRing F] [Fintype F]
    [DecidableEq F] (aView bView : Fin M → F × F) (c : Fin 3) (adv : Mal3Adversary M F) :
    PMF (Mal3ExecOutcome M F) :=
  (PMF.uniformOfFintype (Mal3SimRand M F)).map (malicious3PCSimDet aView bView c adv)

private def mal3RandEquiv {M : ℕ} {F : Type*} [CommRing F]
    (a b : Fin M → RSS3Share F) (c : Fin 3) :
    Mal3RealRand M F ≃ Mal3SimRand M F where
  toFun ω :=
    let a' : Fin M → RSS3Share F := fun m => rss3OfPartyHold c (ω.a'View m) (ω.a'Hidden m)
    { a'View := ω.a'View
      αView := ω.αView
      α'View := ω.α'View
      challenge := ω.challenge
      zNext := fun m =>
        rss3MulLocalOfHold (partyHold (a m) (c + 1)) (partyHold (b m) (c + 1)) (ω.αNext m)
      rhoMissing := fun m => ω.challenge m * a m (c + 2) - ω.a'Hidden m
      z'Next := rss3DotProdLocal (fun m => partyHold (a' m) (c + 1))
        (fun m => partyHold (b m) (c + 1)) + ω.α'Next }
  invFun ω :=
    let a'Hidden : Fin M → F := fun m => ω.challenge m * a m (c + 2) - ω.rhoMissing m
    let a' : Fin M → RSS3Share F := fun m => rss3OfPartyHold c (ω.a'View m) (a'Hidden m)
    { a'View := ω.a'View
      αView := ω.αView
      α'View := ω.α'View
      challenge := ω.challenge
      αNext := fun m =>
        ω.zNext m - rss3MulLocalOfHold (partyHold (a m) (c + 1)) (partyHold (b m) (c + 1)) 0
      a'Hidden := a'Hidden
      α'Next := ω.z'Next - rss3DotProdLocal (fun m => partyHold (a' m) (c + 1))
        (fun m => partyHold (b m) (c + 1)) }
  left_inv ω := by
    have hHid : ∀ m, ω.challenge m * a m (c + 2) -
        (ω.challenge m * a m (c + 2) - ω.a'Hidden m) = ω.a'Hidden m := fun m => by ring
    ext1
    · rfl
    · rfl
    · rfl
    · rfl
    · funext m
      dsimp only [rss3MulLocalOfHold]
      ring
    · exact funext hHid
    · dsimp only
      simp_rw [hHid]
      ring
  right_inv ω := by
    ext1
    · rfl
    · rfl
    · rfl
    · rfl
    · funext m
      dsimp only [rss3MulLocalOfHold]
      ring
    · funext m
      dsimp only
      ring
    · dsimp only
      ring

private theorem rss3MulLocal_zeroOfPair_next {R : Type*} [Ring R]
    (a b : RSS3Share R) (c : Fin 3) (p : R × R) :
    rss3MulLocal a b (rss3ZeroOfPair c p) (c + 1) =
      rss3MulLocalOfHold (partyHold a (c + 1)) (partyHold b (c + 1)) p.2 := by
  simp [rss3MulLocal, rss3ZeroOfPair]

private theorem rss3DotProd_zeroOfPair_next {M : ℕ} {R : Type*} [Ring R]
    (a' b : Fin M → RSS3Share R) (c : Fin 3) (p : R × R) :
    rss3DotProd a' b (rss3ZeroOfPair c p) (c + 1) =
      rss3DotProdLocal (fun m => partyHold (a' m) (c + 1))
        (fun m => partyHold (b m) (c + 1)) + p.2 := by
  simp [rss3DotProd, rss3ZeroOfPair]

private theorem batchMulRhoShare_ofPartyHold_self {M : ℕ} {F : Type*} [Ring F]
    (a : Fin M → RSS3Share F) (a'View : Fin M → F × F) (a'Hidden r : Fin M → F)
    (c : Fin 3) (m : Fin M) :
    batchMulRhoShare a (fun k => rss3OfPartyHold c (a'View k) (a'Hidden k)) r m c =
      r m * (partyHold (a m) c).1 - (a'View m).1 := by
  simp [batchMulRhoShare, partyHold]

private theorem batchMulRhoShare_ofPartyHold_next {M : ℕ} {F : Type*} [Ring F]
    (a : Fin M → RSS3Share F) (a'View : Fin M → F × F) (a'Hidden r : Fin M → F)
    (c : Fin 3) (m : Fin M) :
    batchMulRhoShare a (fun k => rss3OfPartyHold c (a'View k) (a'Hidden k)) r m (c + 1) =
      r m * (partyHold (a m) c).2 - (a'View m).2 := by
  simp [batchMulRhoShare, partyHold]

private theorem batchMulRhoShare_ofPartyHold_prev {M : ℕ} {F : Type*} [Ring F]
    (a : Fin M → RSS3Share F) (a'View : Fin M → F × F) (a'Hidden r : Fin M → F)
    (c : Fin 3) (m : Fin M) :
    batchMulRhoShare a (fun k => rss3OfPartyHold c (a'View k) (a'Hidden k)) r m (c + 2) =
      r m * a m (c + 2) - a'Hidden m := by
  simp [batchMulRhoShare]

private theorem batchMulTShare_active_self_next {M : ℕ} {F : Type*} [CommRing F]
    (a b : Fin M → RSS3Share F) (c : Fin 3) (ω : Mal3RealRand M F)
    (advMul : Fin M → F) (advDot : F) :
    let r := ω.challenge
    let a' m := rss3OfPartyHold c (ω.a'View m) (ω.a'Hidden m)
    let α m := rss3ZeroOfPair c (ω.αView m, ω.αNext m)
    let α' := rss3ZeroOfPair c (ω.α'View, ω.α'Next)
    let cShare m := rss3MulActive (a m) (b m) (α m) c (advMul m)
    let c'Share := rss3DotProdActive a' b α' c advDot
    let ρVal m := (r m * (partyHold (a m) c).1 - (ω.a'View m).1) +
      (r m * (partyHold (a m) c).2 - (ω.a'View m).2) + (r m * a m (c + 2) - ω.a'Hidden m)
    let zNext m :=
      rss3MulLocalOfHold (partyHold (a m) (c + 1)) (partyHold (b m) (c + 1)) (ω.αNext m)
    let z'Next := rss3DotProdLocal (fun m => partyHold (a' m) (c + 1))
      (fun m => partyHold (b m) (c + 1)) + ω.α'Next
    batchMulTShare b cShare c'Share r (batchMulRho a a' r) c =
      (∑ m, r m * advMul m) - advDot - ∑ m, ρVal m * (partyHold (b m) c).1 ∧
    batchMulTShare b cShare c'Share r (batchMulRho a a' r) (c + 1) =
      (∑ m, r m * zNext m) - z'Next - ∑ m, ρVal m * (partyHold (b m) c).2 := by
  have hc1 : c + 1 ≠ c := by fin_cases c <;> decide
  have hρVal (m : Fin M) :
      batchMulRho a (fun k => rss3OfPartyHold c (ω.a'View k) (ω.a'Hidden k)) ω.challenge m =
      (ω.challenge m * (partyHold (a m) c).1 - (ω.a'View m).1) +
      (ω.challenge m * (partyHold (a m) c).2 - (ω.a'View m).2) +
      (ω.challenge m * a m (c + 2) - ω.a'Hidden m) := by
    rw [batchMulRho_eq_from _ _ _ c m, partyHold_rss3OfPartyHold, batchMulRhoShare_ofPartyHold_prev]
  constructor
  · simp only [batchMulTShare, rss3MulActive, rss3DotProdActive, Function.update_self, hρVal,
      partyHold]
  · simp only [batchMulTShare, rss3MulActive, rss3DotProdActive, Function.update_of_ne hc1,
      rss3MulLocal_zeroOfPair_next, rss3DotProd_zeroOfPair_next, hρVal, partyHold]

private theorem decide_rhoOpen_eq {M : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    (a a' : Fin M → RSS3Share F) (r : Fin M → F) (c : Fin 3)
    (advOpenRho : Fin M → Fin 3 → F) {j : Fin 3} (hj : j ≠ c)
    (target : Fin M → F) (htarget : ∀ m, batchMulRhoShare a a' r m (j + 2) = target m) :
    decide (∀ m : Fin M, (rss3OpenVerifyActive (batchMulRhoShare a a' r m) c
      (advOpenRho m) j).isSome) = decide (∀ m : Fin M, advOpenRho m j = target m) := by
  congr 1
  exact propext <| forall_congr' fun m => by
    rw [rss3OpenVerifyActive_isSome_iff _ c _ hj, htarget m]

private theorem malicious3PCRealDet_eq_simDet {M : ℕ} {F : Type*} [CommRing F] [DecidableEq F]
    (a b : Fin M → RSS3Share F) (c : Fin 3) (adv : Mal3Adversary M F) (ω : Mal3RealRand M F) :
    malicious3PCRealDet a b c adv ω =
      malicious3PCSimDet (fun m => partyHold (a m) c) (fun m => partyHold (b m) c) c adv
        (mal3RandEquiv a b c ω) := by
  dsimp only [malicious3PCRealDet, malicious3PCSimDet, mal3RandEquiv, Equiv.coe_fn_mk]
  have ⟨hc1, hc2, hc21, h12, h22⟩ : c + 1 ≠ c ∧ c + 2 ≠ c ∧ c + 2 ≠ c + 1 ∧
      (c + 1) + 2 = c ∧ (c + 2) + 2 = c + 1 := by fin_cases c <;> decide
  simp_rw [rss3MulLocal_zeroOfPair_next, rss3DotProd_zeroOfPair_next,
    batchMulRhoShare_ofPartyHold_prev]
  set r := ω.challenge
  set a' : Fin M → RSS3Share F := fun m => rss3OfPartyHold c (ω.a'View m) (ω.a'Hidden m)
  set α : Fin M → RSS3Share F := fun m => rss3ZeroOfPair c (ω.αView m, ω.αNext m)
  set α' : RSS3Share F := rss3ZeroOfPair c (ω.α'View, ω.α'Next)
  set ρMissing : Fin M → F := fun m => r m * a m (c + 2) - ω.a'Hidden m
  set v1 : Mal3Stage1View M F :=
    ⟨fun m => partyHold (a m) c, fun m => partyHold (b m) c, ω.a'View, ω.αView, ω.α'View,
      fun m => rss3MulLocalOfHold (partyHold (a m) (c + 1)) (partyHold (b m) (c + 1)) (ω.αNext m),
      rss3DotProdLocal (fun m => partyHold (a' m) (c + 1)) (fun m => partyHold (b m) (c + 1)) +
        ω.α'Next⟩
  set cShare : Fin M → RSS3Share F := fun m => rss3MulActive (a m) (b m) (α m) c (adv.mulMsg v1 m)
  set c'Share : RSS3Share F := rss3DotProdActive a' b α' c (adv.dotMsg v1)
  have hMulErr (m : Fin M) : mulErr (a m) (b m) (cShare m) =
      adv.mulMsg v1 m - rss3MulLocalOfHold (partyHold (a m) c) (partyHold (b m) c) (ω.αView m) := by
    rw [mulErr_rss3MulActive (a m) (b m) (α m) (reconstruct_rss3ZeroOfPair c _) c]
    simp [α, rss3ZeroOfPair]
  have hDotErr : dotErr a' b c'Share =
      adv.dotMsg v1 - (rss3DotProdLocal ω.a'View (fun m => partyHold (b m) c) + ω.α'View) := by
    rw [dotErr_rss3DotProdActive a' b α' (reconstruct_rss3ZeroOfPair c _) c]
    simp [a', α', rss3ZeroOfPair]
  have hTVal : batchMulT a b cShare a' c'Share r =
      (∑ m, r m * (adv.mulMsg v1 m -
        rss3MulLocalOfHold (partyHold (a m) c) (partyHold (b m) c) (ω.αView m))) -
      (adv.dotMsg v1 - (rss3DotProdLocal ω.a'View (fun m => partyHold (b m) c) + ω.α'View)) := by
    rw [batchMulVerify_T_eq, hDotErr]
    simp_rw [hMulErr]
  have ⟨htC, htC1⟩ := batchMulTShare_active_self_next a b c ω (adv.mulMsg v1) (adv.dotMsg v1)
  have hRhoOkNext := decide_rhoOpen_eq a a' r c (adv.openRhoMsg v1 r ρMissing) hc1 _
    fun m => by rw [h12, batchMulRhoShare_ofPartyHold_self]
  have hRhoOkPrev := decide_rhoOpen_eq a a' r c (adv.openRhoMsg v1 r ρMissing) hc2 _
    fun m => by rw [h22, batchMulRhoShare_ofPartyHold_next]
  have htMissing := batchMulTShare_prev_eq a b cShare a' c'Share r c
  refine Mal3ExecOutcome.ext rfl rfl rfl ?_ ?_ (funext hMulErr) hDotErr ?_
  · rw [hRhoOkNext, htMissing, hTVal, htC, htC1]
  · rw [hRhoOkPrev, htMissing, hTVal, htC, htC1]
  · funext j
    dsimp only
    rw [hRhoOkNext, hRhoOkPrev, htMissing]
    rcases (by fin_cases c <;> fin_cases j <;> decide : j = c ∨ j = c + 1 ∨ j = c + 2) with
      rfl | rfl | rfl
    · rw [batchMulVerifyActive_at_self, hTVal]
      simp only [↓reduceIte]
    · rw [batchMulVerifyActive_at_honest _ _ _ _ _ _ _ _ _ hc1, h12, hTVal, htC, htC1]
      simp only [a', batchMulRhoShare_ofPartyHold_self, hc1, ↓reduceIte]
      rfl
    · rw [batchMulVerifyActive_at_honest _ _ _ _ _ _ _ _ _ hc2, h22, hTVal, htC, htC1]
      simp only [a', batchMulRhoShare_ofPartyHold_next, hc2, hc21, ↓reduceIte]
      rfl

/-- **1-Corrupted Active Simulation Equivalence (`malicious3PC_sim_equiv`)**: against any single
actively corrupted (possibly rushing, adaptive) party `c : Fin 3`, the real joint distribution of
`c`'s complete transcript view, extracted additive errors `(e, e_dot)`, and every party's
acceptance bit equals the ideal simulator `malicious3PCSim`, which takes only `c`'s input views
`(aView, bView)` and never sees the honest parties' hidden shares `a m (c + 2), b m (c + 2)`. -/
theorem malicious3PC_sim_equiv {M : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    (a b : Fin M → RSS3Share F) (c : Fin 3) (adv : Mal3Adversary M F) :
    malicious3PCReal a b c adv =
      malicious3PCSim (fun m => partyHold (a m) c) (fun m => partyHold (b m) c) c adv := by
  unfold malicious3PCReal malicious3PCSim
  relabel_uniform (mal3RandEquiv a b c) with ω
  exact malicious3PCRealDet_eq_simDet a b c adv ω

private structure Mal3SimNonChallenge (M : ℕ) (F : Type*) where
  a'View : Fin M → F × F
  αView : Fin M → F
  α'View : F
  zNext : Fin M → F
  rhoMissing : Fin M → F
  z'Next : F

private def mal3SimNonChallengeEquivTuple (M : ℕ) (F : Type*) :
    Mal3SimNonChallenge M F ≃
      (Fin M → F × F) × (Fin M → F) × F × (Fin M → F) × (Fin M → F) × F where
  toFun s := (s.a'View, s.αView, s.α'View, s.zNext, s.rhoMissing, s.z'Next)
  invFun
    | (a'View, αView, α'View, zNext, rhoMissing, z'Next) =>
      ⟨a'View, αView, α'View, zNext, rhoMissing, z'Next⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance {M : ℕ} {F : Type*} [Nonempty F] : Nonempty (Mal3SimNonChallenge M F) :=
  let ⟨x⟩ := ‹Nonempty F›
  ⟨⟨fun _ => (x, x), fun _ => x, x, fun _ => x, fun _ => x, x⟩⟩

private noncomputable instance {M : ℕ} {F : Type*} [Fintype F] :
    Fintype (Mal3SimNonChallenge M F) :=
  Fintype.ofEquiv _ (mal3SimNonChallengeEquivTuple M F).symm

private def mal3SplitChallengeEquiv (M : ℕ) (F : Type*) :
    (Mal3SimNonChallenge M F × (Fin M → F)) ≃ Mal3SimRand M F where
  toFun p :=
    { a'View := p.1.a'View
      αView := p.1.αView
      α'View := p.1.α'View
      challenge := p.2
      zNext := p.1.zNext
      rhoMissing := p.1.rhoMissing
      z'Next := p.1.z'Next }
  invFun ω := (⟨ω.a'View, ω.αView, ω.α'View, ω.zNext, ω.rhoMissing, ω.z'Next⟩, ω.challenge)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Active Security with Abort (Cheating Probability Bound)**: in the real execution against any
single actively corrupted party `c : Fin 3` running an arbitrary rushing adaptive strategy `adv`,
the probability that `adv` both injects a nonzero multiplication error (`∃ m, e_m ≠ 0`) and causes
honest party `j ≠ c` to accept is at most `1 / Fintype.card F`. -/
theorem malicious3PC_active_cheat_prob_le {M : ℕ} {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (a b : Fin M → RSS3Share F) (c : Fin 3) (adv : Mal3Adversary M F)
    {j : Fin 3} (hj : j ≠ c) :
    (malicious3PCReal a b c adv).toOuterMeasure
        {o | (∃ m, o.extractedMulErr m ≠ 0) ∧ o.honestAccepted j = true} ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  rw [malicious3PC_sim_equiv a b c adv, malicious3PCSim]
  let aView := fun m => partyHold (a m) c
  let bView := fun m => partyHold (b m) c
  let E : Set (Mal3ExecOutcome M F) :=
    {o | (∃ m, o.extractedMulErr m ≠ 0) ∧ o.honestAccepted j = true}
  have hdist :
      (PMF.uniformOfFintype (Mal3SimRand M F)).map (malicious3PCSimDet aView bView c adv) =
      (PMF.uniformOfFintype (Mal3SimNonChallenge M F)).bind fun s =>
        (PMF.uniformOfFintype (Fin M → F)).map fun r =>
          malicious3PCSimDet aView bView c adv (mal3SplitChallengeEquiv M F (s, r)) := by
    relabel_uniform (mal3SplitChallengeEquiv M F).symm
  rw [hdist]
  refine Probability.PMF.toOuterMeasure_bind_le _ _ E fun s => ?_
  let v1 : Mal3Stage1View M F :=
    ⟨aView, bView, s.a'View, s.αView, s.α'View, s.zNext, s.z'Next⟩
  let e : Fin M → F :=
    fun m => adv.mulMsg v1 m - rss3MulLocalOfHold (aView m) (bView m) (s.αView m)
  let eDot : F := adv.dotMsg v1 - (rss3DotProdLocal s.a'View bView + s.α'View)
  rw [PMF.toOuterMeasure_map_apply]
  by_cases herr : ∃ m₀ : Fin M, e m₀ ≠ 0
  · obtain ⟨m₀, hm₀⟩ := herr
    have hsub : (fun r => malicious3PCSimDet aView bView c adv
        (mal3SplitChallengeEquiv M F (s, r))) ⁻¹' E ⊆
        {r : Fin M → F | ∑ m, r m * e m = eDot} := by
      intro r hr
      have hacc : (malicious3PCSimDet aView bView c adv
          (mal3SplitChallengeEquiv M F (s, r))).honestAccepted j = true := hr.2
      simp only [malicious3PCSimDet, mal3SplitChallengeEquiv, Equiv.coe_fn_mk,
        hj, ↓reduceIte] at hacc
      split_ifs at hacc <;>
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
          simpa [e, eDot, v1, sub_eq_zero] using hacc.2
    exact ((PMF.uniformOfFintype (Fin M → F)).toOuterMeasure.mono hsub).trans_eq
      (toOuterMeasure_uniform_linearComb_eq hm₀ eDot)
  · have hempty : (fun r => malicious3PCSimDet aView bView c adv
        (mal3SplitChallengeEquiv M F (s, r))) ⁻¹' E = ∅ := by
      ext r
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun hr => herr hr.1
    simp [hempty]

/-- Honest strategy for party `c` in `malicious3PCReal`: forwards true local multiplication,
dot-product, and `rss3OpenVerifyActive` opening shares. -/
@[expose] def mal3HonestAdversary {M : ℕ} {F : Type*} [CommRing F] (c : Fin 3) :
    Mal3Adversary M F where
  mulMsg v1 m := rss3MulLocalOfHold (v1.aView m) (v1.bView m) (v1.αView m)
  dotMsg v1 := rss3DotProdLocal v1.a'View v1.bView + v1.α'View
  openRhoMsg v1 r _ m j :=
    if j = c + 1 then r m * (v1.aView m).1 - (v1.a'View m).1
    else r m * (v1.aView m).2 - (v1.a'View m).2
  openTMsg v1 r ρMissing _ _ j :=
    let advMul m := rss3MulLocalOfHold (v1.aView m) (v1.bView m) (v1.αView m)
    let advDot := rss3DotProdLocal v1.a'View v1.bView + v1.α'View
    let ρVal m := (r m * (v1.aView m).1 - (v1.a'View m).1) +
      (r m * (v1.aView m).2 - (v1.a'View m).2) + ρMissing m
    if j = c + 1 then (∑ m, r m * advMul m) - advDot - ∑ m, ρVal m * (v1.bView m).1
    else (∑ m, r m * v1.zNext m) - v1.z'Next - ∑ m, ρVal m * (v1.bView m).2

/-- **Honest Completeness of the Full Protocol**: when party `c` runs `mal3HonestAdversary`,
extracted errors vanish and every party `j : Fin 3` accepts with probability `1`. -/
theorem malicious3PC_honest_complete {M : ℕ} {F : Type} [CommRing F] [Fintype F] [DecidableEq F]
    (a b : Fin M → RSS3Share F) (c : Fin 3) :
    (malicious3PCReal a b c (mal3HonestAdversary c)).map
        (fun o => (o.extractedMulErr, o.extractedDotErr, o.honestAccepted)) =
      PMF.pure (fun _ => 0, 0, fun _ => true) := by
  rw [malicious3PC_sim_equiv, malicious3PCSim, PMF.map_comp]
  have hconst : (fun o => (o.extractedMulErr, o.extractedDotErr, o.honestAccepted)) ∘
      malicious3PCSimDet (fun m => partyHold (a m) c) (fun m => partyHold (b m) c) c
        (mal3HonestAdversary c) = Function.const _ (fun _ => 0, 0, fun _ => true) := by
    funext ω
    have hc12 : c + 2 ≠ c + 1 := by fin_cases c <;> decide
    simp only [Function.comp_apply, Function.const_apply, malicious3PCSimDet, mal3HonestAdversary,
      sub_self, mul_zero, Finset.sum_const_zero, ↓reduceIte, hc12, decide_true]
    refine Prod.ext (funext fun _ => rfl) (Prod.ext rfl (funext fun j => ?_))
    dsimp only
    split_ifs <;> simp
  rw [hconst, PMF.map_const]

end Cslib.Crypto.Protocols.MPC.Replicated3PC
