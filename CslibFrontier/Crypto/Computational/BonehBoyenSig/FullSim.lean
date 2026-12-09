/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenSig
public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.KZG
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polynomial-rebased `d`-SDH simulation and extraction for Full Boneh–Boyen signatures

Algebraic simulation and `d`-SDH extraction primitives supporting the fixed-group adaptive
`sEUF-CMA` / `EUF-CMA` reduction for Full Boneh–Boyen signatures
(`CslibFrontier.Crypto.Computational.BonehBoyenSig.FullAdaptive`, a step toward `#5739` and
`#5293`).

This module builds directly on:
- `Cslib.Crypto.BonehBoyenSig` (`FullSig`, `fullSignVal`, `fullVerify`, `weakSignVal`, `recoverY`,
  `eq_fullSignVal_of_fullVerify`, `not_fullVerify_of_linear_eq_zero`), and
- `Cslib.Crypto.Protocols.KZG` (`KZGSRS`, `KZGSRS.setup`, `kzgCommit`, `kzgCommitG1`,
  `kzgQuotient`, `kzgQuotient_mul_X_sub_C`, `kzgQuotient_natDegree_le`).

## Scope

This module provides fixed-group algebraic `d`-SDH definitions and exact simulation/extraction
identities over `PairingGroupFamily` at a fixed group descriptor `desc : P.G₀.Desc`. Word-level
strict-PPT certification of the resulting adaptive reductions under `QSDHHard` remains open
(`#5739`, `#5293`). No primary-source section or theorem locators from Boneh–Boyen (EUROCRYPT 2004 /
J. Cryptology 2008) were checked locally against a PDF.

## Main definitions

* `Cslib.Crypto.BonehBoyenSig.IsSDHSolution`, `Cslib.Crypto.BonehBoyenSig.sdhGame`: fixed-group
  `d`-SDH solution predicate and game over `KZGSRS P desc d`.
* `Cslib.Crypto.BonehBoyenSig.shiftedProdPoly`: shifted monic product polynomial
  `∏ m ∈ S, (X + C m)`.
* `Cslib.Crypto.BonehBoyenSig.simG₀`, `Cslib.Crypto.BonehBoyenSig.simG₁`,
  `Cslib.Crypto.BonehBoyenSig.simVK`, `Cslib.Crypto.BonehBoyenSig.simSig`: SRS-based re-based
  generators, verification key, and precomputed weak signatures.
* `Cslib.Crypto.BonehBoyenSig.fullType1Extract`, `Cslib.Crypto.BonehBoyenSig.fullType2Extract`:
  algebraic Type-1 (collision `recoverY`) and Type-2 (`kzgQuotient`) SDH extractors.

## Main results

* `Cslib.Crypto.BonehBoyenSig.simG₀_setup`, `Cslib.Crypto.BonehBoyenSig.simG₁_setup`,
  `Cslib.Crypto.BonehBoyenSig.simVK_setup`, `Cslib.Crypto.BonehBoyenSig.simSig_setup`: exact
  evaluation of the polynomial-rebased SRS elements on `KZGSRS.setup`.
* `Cslib.Crypto.BonehBoyenSig.fullType1SimSig_setup`,
  `Cslib.Crypto.BonehBoyenSig.fullType2SimSig_setup`: exact Full Boneh–Boyen signing simulation
  identities for Type-1 (`y = α`) and Type-2 (`x = α`) embeddings.
* `Cslib.Crypto.BonehBoyenSig.isSDHSolution_of_root`,
  `Cslib.Crypto.BonehBoyenSig.isSDHSolution_fullType1Extract`,
  `Cslib.Crypto.BonehBoyenSig.recoverY_eq_of_fullVerify_collision`,
  `Cslib.Crypto.BonehBoyenSig.isSDHSolution_fullType2Extract`: exact algebraic `d`-SDH extraction
  from a root hit, a Type-1 collision, or a fresh Type-2 forgery.

## References

* Dan Boneh and Xavier Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73; expanded version in *Journal of Cryptology* 21(2), pp. 149–177, 2008.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023] (context for pairing-based signatures; `#5739`).
-/

public section

namespace Cslib.Crypto.BonehBoyenSig

open Polynomial Finset Cslib.Crypto Cslib.Crypto.Protocols.KZG Cslib.Probability
open scoped BigOperators

/-! ### Fixed-group `d`-SDH game over `KZGSRS` -/

section SDHGame

variable (P : PairingGroupFamily) (desc : P.G₀.Desc)

/-- Exact fixed-group SDH solution predicate: `α + sol.1 ≠ 0` and
`sol.2 = (α + sol.1)⁻¹ • P.G₀.generator desc`. -/
@[expose] def IsSDHSolution (α : ZMod (P.G₀.order desc))
    (sol : ZMod (P.G₀.order desc) × P.G₀.Carrier desc) : Prop :=
  α + sol.1 ≠ 0 ∧ sol.2 = (α + sol.1)⁻¹ • P.G₀.generator desc

/-- Fixed-group `d`-SDH game over `KZGSRS P desc d`: draw uniform `α : ZMod q` (including `α = 0`,
matching `qsdhGame`), hand `KZGSRS.setup P desc d α` to `A`, and accept iff `A` outputs an exact
SDH solution. -/
@[expose] noncomputable def sdhGame (d : ℕ)
    (A : KZGSRS P desc d → PMF (ZMod (P.G₀.order desc) × P.G₀.Carrier desc)) : Game :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order desc))).bind fun α =>
    (A (KZGSRS.setup P desc d α)).bind fun sol =>
      letI := Classical.propDecidable
      PMF.pure (decide (IsSDHSolution P desc α sol))

/-- Trivial SDH solution `(1 + m, g₀)` whenever a known scalar `m` satisfies `α + m = 0`. -/
theorem isSDHSolution_of_root {α m : ZMod (P.G₀.order desc)} (hroot : α + m = 0) :
    IsSDHSolution P desc α (1 + m, P.G₀.generator desc) := by
  have h1 : α + (1 + m) = 1 := by linear_combination hroot
  exact ⟨by rw [h1]; exact one_ne_zero, by rw [h1, inv_one, one_smul]⟩

/-- Detecting `α + m = 0` directly from `KZGSRS.setup P desc d α` without knowing `α`. -/
theorem setup_root_iff (d : ℕ) (α m : ZMod (P.G₀.order desc)) :
    (KZGSRS.setup P desc d α).g1Tau + m • P.G₁.generator desc = 0 ↔ α + m = 0 := by
  simp only [KZGSRS.setup, ← add_smul, smul_eq_zero, P.G₁.generator_ne_zero desc, or_false]

/-- Non-degeneracy of `P.pair desc` is preserved under nonzero scalar re-basing `(c • g₀, c • g₁)`.
-/
theorem pair_rebased_ne_zero {c : ZMod (P.G₀.order desc)} (hc : c ≠ 0) :
    P.pair desc (c • P.G₀.generator desc) (c • P.G₁.generator desc) ≠ 0 := by
  rw [P.pair_smul_generator_smul_generator, smul_ne_zero_iff]
  exact ⟨mul_ne_zero hc hc, P.GT.generator_ne_zero desc⟩

/-- Left non-degeneracy of `P.pair desc` is preserved under nonzero scalar re-basing `c • g₁`. -/
theorem pair_left_nondeg_rebased {c : ZMod (P.G₀.order desc)} (hc : c ≠ 0) :
    ∀ a : P.G₀.Carrier desc, P.pair desc a (c • P.G₁.generator desc) = 0 → a = 0 := by
  intro a ha
  rw [map_smul, smul_eq_zero] at ha
  exact P.pair_right_generator_injective desc
    ((ha.resolve_left hc).trans (by simp only [map_zero, LinearMap.zero_apply]))

end SDHGame

/-! ### Shifted monic product polynomial -/

section ShiftedProdPoly

variable {F : Type*} [Field F]

/-- Shifted monic product polynomial `f_S(X) = ∏ m ∈ S, (X + C m)`. -/
@[expose] noncomputable def shiftedProdPoly (S : Finset F) : Polynomial F :=
  ∏ m ∈ S, (Polynomial.X + Polynomial.C m)

/-- `shiftedProdPoly S` has degree `S.card`. -/
theorem natDegree_shiftedProdPoly (S : Finset F) : (shiftedProdPoly S).natDegree = S.card := by
  unfold shiftedProdPoly
  rw [natDegree_prod_of_monic _ _ fun m _ => monic_X_add_C m]
  simp

/-- Pointwise evaluation of `shiftedProdPoly S`. -/
theorem eval_shiftedProdPoly (S : Finset F) (x : F) :
    (shiftedProdPoly S).eval x = ∏ m ∈ S, (x + m) := by
  simp [shiftedProdPoly, eval_prod]

/-- `shiftedProdPoly S` is nonzero at `x` whenever `x + m ≠ 0` for all `m ∈ S`. -/
theorem eval_shiftedProdPoly_ne_zero {S : Finset F} {x : F} (hx : ∀ m ∈ S, x + m ≠ 0) :
    (shiftedProdPoly S).eval x ≠ 0 := by
  rw [eval_shiftedProdPoly]
  exact Finset.prod_ne_zero_iff.mpr hx

/-- `shiftedProdPoly S` is nonzero at `-c` whenever `c ∉ S`. -/
theorem eval_shiftedProdPoly_neg_ne_zero {S : Finset F} {c : F} (hc : c ∉ S) :
    (shiftedProdPoly S).eval (-c) ≠ 0 :=
  eval_shiftedProdPoly_ne_zero fun m hm h0 =>
    hc ((show m = c by linear_combination h0) ▸ hm)

/-- Removing `m ∈ S` factors `X + C m` out of `shiftedProdPoly S`. -/
theorem shiftedProdPoly_erase_mul [DecidableEq F] {S : Finset F} {m : F} (hm : m ∈ S) :
    shiftedProdPoly (S.erase m) * (Polynomial.X + Polynomial.C m) = shiftedProdPoly S := by
  unfold shiftedProdPoly
  rw [mul_comm, Finset.mul_prod_erase S (fun x => Polynomial.X + Polynomial.C x) hm]

/-- Degree bound for `shiftedProdPoly (S.erase m)`. -/
theorem natDegree_shiftedProdPoly_erase_le [DecidableEq F] (S : Finset F) (m : F) :
    (shiftedProdPoly (S.erase m)).natDegree ≤ S.card := by
  rw [natDegree_shiftedProdPoly]
  exact Finset.card_erase_le

/-- Degree bound for `X * shiftedProdPoly S`. -/
theorem natDegree_X_mul_shiftedProdPoly_le (S : Finset F) :
    (Polynomial.X * shiftedProdPoly S).natDegree ≤ S.card + 1 := by
  have h := natDegree_shiftedProdPoly S
  compute_degree
  omega

end ShiftedProdPoly

/-! ### SRS-based simulation and algebraic Type-1 / Type-2 extraction -/

section SimAndExtraction

variable {P : PairingGroupFamily} {desc : P.G₀.Desc} {d : ℕ}

/-- Re-based `G₀` generator `μ • kzgCommit srs (shiftedProdPoly S)`. -/
@[expose] noncomputable def simG₀ (srs : KZGSRS P desc d)
    (S : Finset (ZMod (P.G₀.order desc))) (μ : ZMod (P.G₀.order desc)) : P.G₀.Carrier desc :=
  μ • kzgCommit srs (shiftedProdPoly S)

/-- Re-based `G₁` generator `μ • kzgCommitG1 srs (shiftedProdPoly S)`. -/
@[expose] noncomputable def simG₁ (srs : KZGSRS P desc d)
    (S : Finset (ZMod (P.G₀.order desc))) (μ : ZMod (P.G₀.order desc)) : P.G₁.Carrier desc :=
  μ • kzgCommitG1 srs (shiftedProdPoly S)

/-- Re-based verification key `μ • kzgCommitG1 srs (X * shiftedProdPoly S)`. -/
@[expose] noncomputable def simVK (srs : KZGSRS P desc d)
    (S : Finset (ZMod (P.G₀.order desc))) (μ : ZMod (P.G₀.order desc)) : P.G₁.Carrier desc :=
  μ • kzgCommitG1 srs (Polynomial.X * shiftedProdPoly S)

/-- Precomputed weak signature on `m ∈ S`: `μ • kzgCommit srs (shiftedProdPoly (S.erase m))`. -/
@[expose] noncomputable def simSig (srs : KZGSRS P desc d)
    (S : Finset (ZMod (P.G₀.order desc))) (μ m : ZMod (P.G₀.order desc)) : P.G₀.Carrier desc :=
  μ • kzgCommit srs (shiftedProdPoly (S.erase m))

/-- On `KZGSRS.setup P desc d α`, `simG₀` equals `(μ * (shiftedProdPoly S).eval α) • g₀`. -/
theorem simG₀_setup (α : ZMod (P.G₀.order desc)) {S : Finset (ZMod (P.G₀.order desc))}
    (hS : S.card ≤ d) (μ : ZMod (P.G₀.order desc)) :
    simG₀ (KZGSRS.setup P desc d α) S μ =
      (μ * (shiftedProdPoly S).eval α) • P.G₀.generator desc := by
  unfold simG₀
  rw [kzgCommit_setup (by rwa [natDegree_shiftedProdPoly]), smul_smul]

/-- On `KZGSRS.setup P desc d α`, `simG₁` equals `(μ * (shiftedProdPoly S).eval α) • g₁`. -/
theorem simG₁_setup (α : ZMod (P.G₀.order desc)) {S : Finset (ZMod (P.G₀.order desc))}
    (hS : S.card ≤ d) (μ : ZMod (P.G₀.order desc)) :
    simG₁ (KZGSRS.setup P desc d α) S μ =
      (μ * (shiftedProdPoly S).eval α) • P.G₁.generator desc := by
  unfold simG₁
  rw [kzgCommitG1_setup (by rwa [natDegree_shiftedProdPoly]), smul_smul]

/-- On `KZGSRS.setup P desc d α`, `simVK` equals `α • simG₁` whenever `S.card + 1 ≤ d`. -/
theorem simVK_setup (α : ZMod (P.G₀.order desc)) {S : Finset (ZMod (P.G₀.order desc))}
    (hS : S.card + 1 ≤ d) (μ : ZMod (P.G₀.order desc)) :
    simVK (KZGSRS.setup P desc d α) S μ = α • simG₁ (KZGSRS.setup P desc d α) S μ := by
  unfold simVK
  rw [kzgCommitG1_setup ((natDegree_X_mul_shiftedProdPoly_le S).trans hS),
    simG₁_setup α (by omega) μ, eval_mul, eval_X, smul_smul, smul_smul]
  congr 1
  ring

/-- On `KZGSRS.setup P desc d α`, `simSig` equals `weakSignVal (simG₀ ...) α m` for every `m ∈ S`
with `α + m ≠ 0`. -/
theorem simSig_setup (α : ZMod (P.G₀.order desc)) {S : Finset (ZMod (P.G₀.order desc))}
    (hS : S.card ≤ d) (μ : ZMod (P.G₀.order desc)) {m : ZMod (P.G₀.order desc)}
    (hm : m ∈ S) (hαm : α + m ≠ 0) :
    simSig (KZGSRS.setup P desc d α) S μ m =
      weakSignVal (simG₀ (KZGSRS.setup P desc d α) S μ) α m := by
  unfold simSig weakSignVal
  rw [kzgCommit_setup ((natDegree_shiftedProdPoly_erase_le S m).trans hS),
    simG₀_setup α hS μ, smul_smul, smul_smul]
  congr 1
  have hev := congrArg (Polynomial.eval α) (shiftedProdPoly_erase_mul hm)
  simp only [eval_mul, eval_add, eval_X, eval_C] at hev
  apply mul_right_cancel₀ hαm
  calc
    μ * (shiftedProdPoly (S.erase m)).eval α * (α + m)
      = μ * ((shiftedProdPoly (S.erase m)).eval α * (α + m)) := by ring
    _ = μ * (shiftedProdPoly S).eval α := by rw [hev]
    _ = (α + m)⁻¹ * (μ * (shiftedProdPoly S).eval α) * (α + m) := by field_simp [hαm]

/-- **Type-1 signing simulation identity**: embedding `α` in `y`, given `w ∈ S` (`w ≠ 0`,
`α + w ≠ 0`) and `r = (x + m) * w⁻¹`, `⟨r⁻¹ • simSig ..., r⟩ = fullSignVal (simG₀ ...) x α m r`.
-/
theorem fullType1SimSig_setup (α x : ZMod (P.G₀.order desc))
    {S : Finset (ZMod (P.G₀.order desc))} (hS : S.card ≤ d) (μ : ZMod (P.G₀.order desc))
    {w m : ZMod (P.G₀.order desc)} (hw : w ∈ S) (hw0 : w ≠ 0) (hαw : α + w ≠ 0) :
    let srs := KZGSRS.setup P desc d α
    let r := (x + m) * w⁻¹
    (⟨r⁻¹ • simSig srs S μ w, r⟩ : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) =
      fullSignVal (simG₀ srs S μ) x α m r := by
  dsimp only
  rw [simSig_setup α hS μ hw hαw]
  unfold fullSignVal weakSignVal
  rw [smul_smul]
  congr 2
  have hden : x + m + α * ((x + m) * w⁻¹) = (α + w) * ((x + m) * w⁻¹) := by
    field_simp [hw0]
    ring
  rw [hden, mul_inv_rev (α + w) ((x + m) * w⁻¹)]

/-- **Type-2 signing simulation identity**: embedding `α` in `x`, given `y ≠ 0`, `w ∈ S`
(`α + w ≠ 0`), and `r = (w - m) * y⁻¹`, `⟨simSig ..., r⟩ = fullSignVal (simG₀ ...) α y m r`. -/
theorem fullType2SimSig_setup (α : ZMod (P.G₀.order desc))
    {y : ZMod (P.G₀.order desc)} (hy : y ≠ 0) {S : Finset (ZMod (P.G₀.order desc))}
    (hS : S.card ≤ d) (μ : ZMod (P.G₀.order desc)) {w m : ZMod (P.G₀.order desc)}
    (hw : w ∈ S) (hαw : α + w ≠ 0) :
    let srs := KZGSRS.setup P desc d α
    let r := (w - m) * y⁻¹
    (⟨simSig srs S μ w, r⟩ : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) =
      fullSignVal (simG₀ srs S μ) α y m r := by
  dsimp only
  have hden : α + m + y * ((w - m) * y⁻¹) = α + w := by
    field_simp [hy]
    ring
  rw [simSig_setup α hS μ hw hαw]
  unfold fullSignVal weakSignVal
  congr 2
  rw [hden]

/-- Type-1 SDH extractor reusing `BonehBoyenSig.recoverY`: recovers `α = recoverY mᵢ rᵢ mStar rStar`
from a collision `mStar + α * rStar = mᵢ + α * rᵢ` (`mStar ≠ mᵢ`) and returns
`(1 - recoverY mᵢ rᵢ mStar rStar, srs.g0Pow 0)`. -/
@[expose] def fullType1Extract (srs : KZGSRS P desc d)
    (mᵢ rᵢ mStar rStar : ZMod (P.G₀.order desc)) :
    ZMod (P.G₀.order desc) × P.G₀.Carrier desc :=
  (1 - recoverY mᵢ rᵢ mStar rStar, srs.g0Pow 0)

/-- **Exact algebraic Type-1 extraction**: any collision `mStar + α * rStar = mᵢ + α * rᵢ` with
`mStar ≠ mᵢ` forces `rStar ≠ rᵢ`, recovers `recoverY mᵢ rᵢ mStar rStar = α`, and produces an exact
`IsSDHSolution` via `fullType1Extract`. -/
theorem isSDHSolution_fullType1Extract (α : ZMod (P.G₀.order desc))
    {mᵢ rᵢ mStar rStar : ZMod (P.G₀.order desc)} (hne : mStar ≠ mᵢ)
    (hcoll : mStar + α * rStar = mᵢ + α * rᵢ) :
    rStar ≠ rᵢ ∧ recoverY mᵢ rᵢ mStar rStar = α ∧
      IsSDHSolution P desc α (fullType1Extract (KZGSRS.setup P desc d α) mᵢ rᵢ mStar rStar) := by
  have hmne : mᵢ - mStar ≠ 0 := sub_ne_zero.mpr hne.symm
  have hrel : α * (rᵢ - rStar) = -(mᵢ - mStar) := by linear_combination -hcoll
  have hrne : rᵢ - rStar ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrel
    exact hmne (neg_eq_zero.mp hrel.symm)
  have hα : recoverY mᵢ rᵢ mStar rStar = α := by
    unfold recoverY
    rw [← hrel, mul_assoc, mul_inv_cancel₀ hrne, mul_one]
  refine ⟨(sub_ne_zero.mp hrne).symm, hα, ?_⟩
  unfold fullType1Extract
  rw [hα]
  have h1 : α + (1 - α) = 1 := by ring
  exact ⟨by rw [h1]; exact one_ne_zero, by simp [KZGSRS.setup, h1]⟩

/-- **Type-1 freshness-to-collision extraction**: any valid fresh Full Boneh–Boyen pair
`(mStar, sStar) ≠ (mᵢ, sᵢ)` colliding in exponent `mStar + α * sStar.salt = mᵢ + α * sᵢ.salt`
against an honest signature `sᵢ = fullSignVal (c • g₀) x α mᵢ sᵢ.salt` (with `α ≠ 0`, `c ≠ 0`)
forces `sStar.salt ≠ sᵢ.salt` and `recoverY mᵢ sᵢ.salt mStar sStar.salt = α`. -/
theorem recoverY_eq_of_fullVerify_collision {α x c : ZMod (P.G₀.order desc)}
    (hα : α ≠ 0) (hc : c ≠ 0) {mᵢ mStar : ZMod (P.G₀.order desc)}
    {sᵢ sStar : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)}
    (hsᵢ : sᵢ = fullSignVal (c • P.G₀.generator desc) x α mᵢ sᵢ.salt)
    (hver : fullVerify (P.pair desc) (c • P.G₀.generator desc) (c • P.G₁.generator desc)
      (x • (c • P.G₁.generator desc)) (α • (c • P.G₁.generator desc)) mStar sStar)
    (hnePair : (mStar, sStar) ≠ (mᵢ, sᵢ))
    (hcoll : mStar + α * sStar.salt = mᵢ + α * sᵢ.salt) :
    sStar.salt ≠ sᵢ.salt ∧ recoverY mᵢ sᵢ.salt mStar sStar.salt = α := by
  have hmne : mStar ≠ mᵢ := fun hmeq => by
    have hreq : sStar.salt = sᵢ.salt := sub_eq_zero.mp
      ((mul_eq_zero.mp (show α * (sStar.salt - sᵢ.salt) = 0 by
        linear_combination hcoll - hmeq)).resolve_left hα)
    have hne : x + mStar + α * sStar.salt ≠ 0 := fun h0 =>
      not_fullVerify_of_linear_eq_zero (P.pair desc) _ _
        (pair_rebased_ne_zero P desc hc) h0 hver
    have hsEq := eq_fullSignVal_of_fullVerify (P.pair desc) _ _
      (pair_left_nondeg_rebased P desc hc) hne hver
    exact hnePair (Prod.ext hmeq (by rw [hsEq, hsᵢ, hmeq, hreq]))
  obtain ⟨hrne, hαeq, _⟩ := isSDHSolution_fullType1Extract (P := P) (desc := desc) (d := 0)
    α hmne hcoll
  exact ⟨hrne, hαeq⟩

/-- Type-2 SDH extractor reusing `KZG.kzgQuotient`: given `srs`, committed set `S`, unit scalar
`μ`, known key `y`, and fresh forgery `(mStar, sStar)`, divides `shiftedProdPoly S` by
`X + C (mStar + y * sStar.salt)` and extracts the SDH witness. -/
@[expose] noncomputable def fullType2Extract (srs : KZGSRS P desc d)
    (S : Finset (ZMod (P.G₀.order desc))) (μ y mStar : ZMod (P.G₀.order desc))
    (sStar : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)) :
    ZMod (P.G₀.order desc) × P.G₀.Carrier desc :=
  let c := mStar + y * sStar.salt
  let f := shiftedProdPoly S
  (c, (f.eval (-c))⁻¹ • (μ⁻¹ • sStar.sig - kzgCommit srs (kzgQuotient f (-c))))

/-- **Exact algebraic Type-2 extraction**: any valid Full Boneh–Boyen forgery `(mStar, sStar)` with
`mStar + y * sStar.salt ∉ S` under `(simG₀, simG₁, simVK, y • simG₁)` yields an exact
`IsSDHSolution` via `fullType2Extract`. -/
theorem isSDHSolution_fullType2Extract (α y : ZMod (P.G₀.order desc))
    {S : Finset (ZMod (P.G₀.order desc))} (hS : S.card + 1 ≤ d)
    (hnoRoot : ∀ w ∈ S, α + w ≠ 0) {μ : ZMod (P.G₀.order desc)} (hμ : μ ≠ 0)
    {mStar : ZMod (P.G₀.order desc)} {sStar : FullSig (P.G₀.Carrier desc) (P.G₀.order desc)}
    (hfresh : mStar + y * sStar.salt ∉ S)
    (hver : fullVerify (P.pair desc) (simG₀ (KZGSRS.setup P desc d α) S μ)
      (simG₁ (KZGSRS.setup P desc d α) S μ) (simVK (KZGSRS.setup P desc d α) S μ)
      (y • simG₁ (KZGSRS.setup P desc d α) S μ) mStar sStar) :
    IsSDHSolution P desc α
      (fullType2Extract (KZGSRS.setup P desc d α) S μ y mStar sStar) := by
  set f := shiftedProdPoly S
  set c := mStar + y * sStar.salt
  have hfdeg : f.natDegree ≤ d := by
    rw [natDegree_shiftedProdPoly]
    omega
  have hfα : f.eval α ≠ 0 := eval_shiftedProdPoly_ne_zero hnoRoot
  have hrem : f.eval (-c) ≠ 0 := eval_shiftedProdPoly_neg_ne_zero hfresh
  have hscale : μ * f.eval α ≠ 0 := mul_ne_zero hμ hfα
  rw [simVK_setup α hS μ, simG₀_setup α (by omega) μ, simG₁_setup α (by omega) μ] at hver
  have hne : α + mStar + y * sStar.salt ≠ 0 := fun h0 =>
    not_fullVerify_of_linear_eq_zero (P.pair desc) _ _
      (pair_rebased_ne_zero P desc hscale) h0 hver
  have hsig := congrArg FullSig.sig (eq_fullSignVal_of_fullVerify (P.pair desc) _ _
    (pair_left_nondeg_rebased P desc hscale) hne hver)
  have hαc : α + c ≠ 0 := by rwa [← add_assoc]
  have hqev : (kzgQuotient f (-c)).eval α * (α + c) = f.eval α - f.eval (-c) := by
    have hmul := congrArg (Polynomial.eval α) (kzgQuotient_mul_X_sub_C f (-c))
    simpa only [eval_mul, eval_sub, eval_X, eval_C, sub_neg_eq_add] using hmul
  refine ⟨hαc, ?_⟩
  dsimp only [fullType2Extract]
  rw [hsig, fullSignVal, add_assoc]
  change (f.eval (-c))⁻¹ • (μ⁻¹ • ((α + c)⁻¹ • ((μ * f.eval α) • P.G₀.generator desc)) -
      kzgCommit (KZGSRS.setup P desc d α) (kzgQuotient f (-c))) =
    (α + c)⁻¹ • P.G₀.generator desc
  rw [kzgCommit_setup (kzgQuotient_natDegree_le hfdeg)]
  simp only [smul_smul, ← sub_smul]
  congr 1
  apply mul_right_cancel₀ hαc
  apply mul_left_cancel₀ hrem
  calc
    f.eval (-c) * ((f.eval (-c))⁻¹ *
        (μ⁻¹ * ((α + c)⁻¹ * (μ * f.eval α)) - (kzgQuotient f (-c)).eval α) * (α + c))
      = (f.eval (-c) * (f.eval (-c))⁻¹) * ((μ⁻¹ * μ) * ((α + c)⁻¹ * (α + c)) * f.eval α -
          (kzgQuotient f (-c)).eval α * (α + c)) := by ring
    _ = 1 * (1 * 1 * f.eval α - (f.eval α - f.eval (-c))) := by
        rw [mul_inv_cancel₀ hrem, inv_mul_cancel₀ hμ, inv_mul_cancel₀ hαc, hqev]
    _ = f.eval (-c) * ((α + c)⁻¹ * (α + c)) := by
        rw [inv_mul_cancel₀ hαc]
        ring

end SimAndExtraction

end Cslib.Crypto.BonehBoyenSig
