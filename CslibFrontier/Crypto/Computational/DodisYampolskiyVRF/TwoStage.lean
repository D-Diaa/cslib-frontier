/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF
public import CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.QDBDHI
public import CslibFrontier.Crypto.Primitives.VRF
public import Mathlib.Algebra.Polynomial.Basic
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Dodis–Yampolskiy VRF: Two-Stage Selective and Adaptive `q`-DBDHI Steps

This module complements `CslibFrontier.Crypto.Computational.DodisYampolskiyVRF` and
`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.QDBDHI` by instantiating the canonical
`Cslib.Crypto.VRF` interface (`CslibFrontier.Crypto.Primitives.VRF`) for the randomized-base
asymmetric Dodis–Yampolskiy VRF (`dyVRF`, `dyVRFOn`) and proving **fixed-group typed two-stage**
selective and adaptive pseudorandomness bounds (allowing evaluation oracle queries both **before**
and **after** receiving the challenge output `y*`) against `PairingGroupFamily.qDbdhiRealGame` and
`PairingGroupFamily.qDbdhiRandomGame`.

## Relation to `DodisYampolskiyVRF.Security`

`CslibFrontier.Crypto.Computational.DodisYampolskiyVRF.Security` proves an asymptotic word-level
strict-PPT security theorem (`QDBDHI.dyVrfPreChallengeSecure`) restricted to pre-challenge-only
adversaries (`VRFAdversary.guess` receives no evaluation oracle). This module reuses the exact same
algebraic core (`DodisYampolskiyVRF.Params`), randomized-base key structure (`g₀' = r • g₀`,
fixed `g₁ = P.G₁.generator d`), and asymmetric `QDBDHI` experiments (`qDbdhiRealGame`,
`qDbdhiRandomGame`), and covers full **two-stage** (pre- and post-challenge oracle) selective and
adaptive distinguishers (`VRF.SelectiveAdversary`, `VRF.AdaptiveAdversary`).

**Scope:** `dySelectiveToQDBDHI` and `dyAdaptiveToQDBDHI` are uncertified fixed-group typed
`QDBDHIDistinguisher` reductions without word-level `IsPPT` certificates; word-level strict-PPT
certification for full post-challenge-oracle VRF adversaries remains open in #5293. Accordingly,
this module does not register a `CslibFrontierResults/` entry.

## Main definitions

* `Cslib.Crypto.DodisYampolskiyVRF.DYPublicKey`, `Cslib.Crypto.DodisYampolskiyVRF.DYSecretKey`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVRF`, `Cslib.Crypto.DodisYampolskiyVRF.dyVRFOn`:
  randomized-base Dodis–Yampolskiy VRF packaged as a `Cslib.Crypto.VRF` directly over
  `DodisYampolskiyVRF.Params`.
* `Cslib.Crypto.DodisYampolskiyVRF.dyPoly`, `Cslib.Crypto.DodisYampolskiyVRF.dyQueryPoly`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyChallengeQuot`: degree-`Q` shifted reduction polynomials over
  any field `F`.
* `Cslib.Crypto.DodisYampolskiyVRF.fintypeGT`,
  `Cslib.Crypto.DodisYampolskiyVRF.evalPowersG₀`,
  `Cslib.Crypto.DodisYampolskiyVRF.dySelectiveToQDBDHI`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyAdaptiveToQDBDHI`: uncertified fixed-group typed `Q`-DBDHI
  reductions for two-stage selective and adaptive VRF distinguishers.

## Main results

* `Cslib.Crypto.DodisYampolskiyVRF.dyVRF_completeOn`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVRFOn_completeOn`: completeness via
  `Params.verify_eval_proof`.
* `Cslib.Crypto.DodisYampolskiyVRF.dyVRF_stronglyUniqueOn`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVRF_uniqueOn`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVRFOn_stronglyUniqueOn`,
  `Cslib.Crypto.DodisYampolskiyVRF.dyVRFOn_uniqueOn`: unconditional strong and output uniqueness
  for all nonzero `pk.base ≠ 0` (even maliciously chosen `pk.key`) via `Params.verify_unique`.
* `Cslib.Crypto.DodisYampolskiyVRF.dy_challenge_identity`: exact degree-`Q` linear polynomial
  division identity `p(α) + f(0) * α⁻¹ = f(α) * α⁻¹`.
* `Cslib.Crypto.DodisYampolskiyVRF.dyVRF_selective_pr_of_qDBDHI`: fixed-group typed selective
  pseudorandomness bound against `qDbdhiRealGame` / `qDbdhiRandomGame` (with `2 * |D| / q`
  statistical term).
* `Cslib.Crypto.DodisYampolskiyVRF.dyVRF_adaptive_pr_of_polyDomain`: fixed-group typed two-stage
  adaptive pseudorandomness bound on any nonempty finite domain `D` with `|D| ≤ Q + 1` (loss
  factor `|D|`).

## References

* [Y. Dodis and A. Yampolskiy, *A Verifiable Random Function with Short Proofs and
  Keys*][DodisYampolskiy2005], PKC 2005, pp. 416–431.
* S. Micali, M. O. Rabin, and S. P. Vadhan, *Verifiable Random Functions*, FOCS 1999,
  pp. 120–130.
-/

public section

namespace Cslib.Crypto.DodisYampolskiyVRF

open Cslib Cslib.Crypto Cslib.Crypto.PairingGroupFamily Cslib.Probability Polynomial Finset
open scoped BigOperators ENNReal NNReal

/-! ### `Cslib.Crypto.VRF` instantiation over `DodisYampolskiyVRF.Params` -/

section DYConstruction

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Public key for the randomized-base asymmetric Dodis–Yampolskiy VRF: a key-specific base
generator `base = r • g₀ ∈ G₀` and public key element `key = s • g₁ ∈ G₁` (matching
`DodisYampolskiyVRF.Params` with fixed `g₂ = P.G₁.generator d`). -/
@[ext] structure DYPublicKey where
  /-- Key-specific base generator `r • g₀ ∈ G₀`. -/
  base : P.G₀.Carrier d
  /-- Public key element `s • g₁ ∈ G₁`. -/
  key : P.G₁.Carrier d

/-- Secret key for the randomized-base asymmetric Dodis–Yampolskiy VRF. -/
@[ext] structure DYSecretKey where
  /-- Key-specific base generator `r • g₀ ∈ G₀`. -/
  base : P.G₀.Carrier d
  /-- Secret exponent `s ∈ ZMod q`. -/
  secret : ZMod (P.G₀.order d)

/-- The randomized-base asymmetric Dodis–Yampolskiy VRF packaged as a canonical `Cslib.Crypto.VRF`
over `ZMod q`, delegating `eval` and `verify` directly to `DodisYampolskiyVRF.Params`. -/
@[expose] noncomputable def dyVRF :
    VRF (DYPublicKey P d) (DYSecretKey P d) (ZMod (P.G₀.order d))
      (P.GT.Carrier d) (P.G₀.Carrier d) where
  keyGen := do
    let r ← $ᵗ (ZMod (P.G₀.order d))ˣ
    let s ← $ᵗ ZMod (P.G₀.order d)
    let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
    pure (⟨g₀', s • P.G₁.generator d⟩, ⟨g₀', s⟩)
  eval sk x :=
    let params : Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) :=
      ⟨P.pair d, sk.base, P.G₁.generator d⟩
    (params.eval sk.secret x, params.proof sk.secret x)
  verify pk x y π :=
    let params : Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) :=
      ⟨P.pair d, pk.base, P.G₁.generator d⟩
    decide (params.verify pk.key x y π)

/-- The randomized-base Dodis–Yampolskiy VRF restricted to a finite domain
`D : Finset (ZMod q)`. -/
@[expose] noncomputable def dyVRFOn (D : Finset (ZMod (P.G₀.order d))) :
    VRF (DYPublicKey P d) (DYSecretKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d) where
  keyGen := (dyVRF P d).keyGen
  eval sk x := (dyVRF P d).eval sk x.val
  verify pk x y π := (dyVRF P d).verify pk x.val y π

/-- Completeness of `dyVRF` on all key pairs from `keyGen` and all inputs `x` with `s + x ≠ 0`,
delegating to `Params.verify_eval_proof`. -/
theorem dyVRF_completeOn :
    (dyVRF P d).CompleteOn (fun sk x => sk.secret + x ≠ 0) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pk sk hsupp x hx
  simp only [dyVRF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hsupp
  supp_cases hsupp
  simp only [dyVRF, decide_eq_true_eq]
  exact Params.verify_eval_proof ⟨P.pair d, _, P.G₁.generator d⟩ hx

/-- Completeness of `dyVRFOn P d D` on all inputs `x : D` with `sk.secret + x.val ≠ 0`. -/
theorem dyVRFOn_completeOn (D : Finset (ZMod (P.G₀.order d))) :
    (dyVRFOn P d D).CompleteOn (fun sk x => sk.secret + x.val ≠ 0) :=
  fun pk sk hsupp x hx => dyVRF_completeOn P d pk sk hsupp x.val hx

/-- **Unconditional strong uniqueness** of `dyVRF`: for every public key with nonzero base
`pk.base ≠ 0` (regardless of how `pk.key` was chosen) and every input `x`, both output `y` and
proof `π` are uniquely determined, delegating to `Params.verify_unique`. -/
theorem dyVRF_stronglyUniqueOn :
    (dyVRF P d).StronglyUniqueOn (fun pk => pk.base ≠ 0) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro pk hg₀ x y₁ y₂ π₁ π₂ h₁ h₂
  simp only [dyVRF, decide_eq_true_eq] at h₁ h₂
  obtain ⟨s₀, hs₀⟩ := P.G₁.toFamily.smul_generator_surjective d pk.key
  let s : ZMod (P.G₀.order d) := s₀
  let params : Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) :=
    ⟨P.pair d, pk.base, P.G₁.generator d⟩
  have hnd : params.LeftNondegenerate := fun _ ha =>
    P.pair_right_generator_injective d (by simpa only [params, map_zero, LinearMap.zero_apply]
      using ha)
  have htarget : params.target ≠ 0 := fun h => hg₀ <| P.pair_right_generator_injective d <| by
    simpa only [params, Params.target, map_zero, LinearMap.zero_apply] using h
  have hpk : params.pk s = pk.key := hs₀
  exact params.verify_unique hnd htarget s x (hpk.symm ▸ h₁) (hpk.symm ▸ h₂)

/-- Unconditional output uniqueness of `dyVRF` for all nonzero base generators `pk.base ≠ 0`. -/
theorem dyVRF_uniqueOn : (dyVRF P d).UniqueOn (fun pk => pk.base ≠ 0) :=
  (dyVRF_stronglyUniqueOn P d).uniqueOn

/-- Unconditional strong uniqueness of `dyVRFOn P d D` for all `pk.base ≠ 0`. -/
theorem dyVRFOn_stronglyUniqueOn (D : Finset (ZMod (P.G₀.order d))) :
    (dyVRFOn P d D).StronglyUniqueOn (fun pk => pk.base ≠ 0) :=
  fun pk hpk x => dyVRF_stronglyUniqueOn P d pk hpk x.val

/-- Unconditional output uniqueness of `dyVRFOn P d D` for all `pk.base ≠ 0`. -/
theorem dyVRFOn_uniqueOn (D : Finset (ZMod (P.G₀.order d))) :
    (dyVRFOn P d D).UniqueOn (fun pk => pk.base ≠ 0) :=
  (dyVRFOn_stronglyUniqueOn P d D).uniqueOn

end DYConstruction

/-! ### Degree-`Q` shifted polynomial-division algebra -/

section DYPolynomialAlgebra

variable {F : Type*} [Field F] [DecidableEq F]

private theorem monic_X_add_C {K : Type*} [Field K] (c : K) :
    (Polynomial.X + Polynomial.C c).Monic := by
  simpa [sub_neg_eq_add] using Polynomial.monic_X_sub_C (-c)

/-- Shifted vanishing polynomial `f(X) = ∏_{x ∈ D \ {x*}} (X + (x - x*))`. -/
noncomputable def dyPoly (D : Finset F) (xStar : F) : Polynomial F :=
  ∏ x ∈ D.erase xStar, (Polynomial.X + Polynomial.C (x - xStar))

/-- Query quotient polynomial `f(X) / (X + (x - x*))` over `(D \ {x*}) \ {x}`. -/
noncomputable def dyQueryPoly (D : Finset F) (xStar x : F) : Polynomial F :=
  ∏ y ∈ (D.erase xStar).erase x, (Polynomial.X + Polynomial.C (y - xStar))

/-- Challenge quotient polynomial `p(X) = (f(X) - f(0)) / X` via `Polynomial.divX`. -/
noncomputable def dyChallengeQuot (D : Finset F) (xStar : F) : Polynomial F :=
  (dyPoly D xStar).divX

/-- Degree bound `(dyPoly D xStar).natDegree ≤ Q` whenever `xStar ∈ D` and `D.card ≤ Q + 1`. -/
theorem natDegree_dyPoly_le {D : Finset F} {xStar : F} {Q : ℕ}
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    (dyPoly D xStar).natDegree ≤ Q := by
  unfold dyPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun x _ => monic_X_add_C (x - xStar))]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem hxStar]
  omega

/-- Degree bound `(dyQueryPoly D xStar x).natDegree ≤ Q`. -/
theorem natDegree_dyQueryPoly_le {D : Finset F} {xStar : F} {Q : ℕ} (x : F)
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    (dyQueryPoly D xStar x).natDegree ≤ Q := by
  unfold dyQueryPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun y _ => monic_X_add_C (y - xStar))]
  simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
  finset_card

/-- Degree bound `(dyChallengeQuot D xStar).natDegree ≤ Q`. -/
theorem natDegree_dyChallengeQuot_le {D : Finset F} {xStar : F} {Q : ℕ}
    (hxStar : xStar ∈ D) (hD : D.card ≤ Q + 1) :
    (dyChallengeQuot D xStar).natDegree ≤ Q :=
  Polynomial.natDegree_divX_le.trans (natDegree_dyPoly_le hxStar hD)

/-- Evaluation formula for `dyPoly D xStar`. -/
theorem eval_dyPoly (D : Finset F) (xStar α : F) :
    (dyPoly D xStar).eval α = ∏ x ∈ D.erase xStar, (α + (x - xStar)) := by
  simp [dyPoly, Polynomial.eval_prod]

/-- The constant term `f(0)` of `dyPoly D xStar` is always nonzero. -/
theorem eval_dyPoly_zero_ne_zero (D : Finset F) (xStar : F) :
    (dyPoly D xStar).eval 0 ≠ 0 := by
  rw [eval_dyPoly]
  refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
  rw [zero_add]
  exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hx)

/-- `dyPoly D xStar` is nonzero at every `α` outside the bad shift set `D.image (xStar - ·)`. -/
theorem eval_dyPoly_ne_zero_of_not_mem {D : Finset F} {xStar α : F}
    (hα : α ∉ D.image (fun x => xStar - x)) :
    (dyPoly D xStar).eval α ≠ 0 := by
  rw [eval_dyPoly]
  refine Finset.prod_ne_zero_iff.mpr fun x hx => ?_
  intro h0
  apply hα
  refine Finset.mem_image.mpr ⟨x, Finset.mem_of_mem_erase hx, ?_⟩
  linear_combination -h0

/-- Pointwise evaluation identity for `dyQueryPoly`: when `α - x* + x ≠ 0`,
`(dyQueryPoly D x* x).eval α = (α - x* + x)⁻¹ * (dyPoly D x*).eval α`. -/
theorem eval_dyQueryPoly {D : Finset F} {xStar x α : F}
    (hx : x ∈ D.erase xStar) (hne : α - xStar + x ≠ 0) :
    (dyQueryPoly D xStar x).eval α = (α - xStar + x)⁻¹ * (dyPoly D xStar).eval α := by
  have hfac : (Polynomial.X + Polynomial.C (x - xStar)) * dyQueryPoly D xStar x =
      dyPoly D xStar :=
    Finset.mul_prod_erase (D.erase xStar) (fun y => Polynomial.X + Polynomial.C (y - xStar)) hx
  have hev := congrArg (Polynomial.eval α) hfac
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hev
  have hlin : α + (x - xStar) = α - xStar + x := by ring
  rw [hlin] at hev
  apply mul_left_cancel₀ hne
  rw [hev, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- **Exact degree-`Q` algebraic challenge identity** (Dodis–Yampolskiy '05): for every `α ≠ 0`,
`(dyChallengeQuot D x*).eval α + (dyPoly D x*).eval 0 * α⁻¹ = (dyPoly D x*).eval α * α⁻¹`. -/
theorem dy_challenge_identity (D : Finset F) (xStar : F) {α : F} (hα : α ≠ 0) :
    (dyChallengeQuot D xStar).eval α + (dyPoly D xStar).eval 0 * α⁻¹ =
      (dyPoly D xStar).eval α * α⁻¹ := by
  have hev := congrArg (Polynomial.eval α) (Polynomial.X_mul_divX_add (dyPoly D xStar))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.coeff_zero_eq_eval_zero] at hev
  apply mul_right_cancel₀ hα
  calc ((dyChallengeQuot D xStar).eval α + (dyPoly D xStar).eval 0 * α⁻¹) * α
      = α * (dyPoly D xStar).divX.eval α + (dyPoly D xStar).eval 0 * (α⁻¹ * α) := by
          simp only [dyChallengeQuot]
          ring
    _ = (dyPoly D xStar).eval α := by rw [inv_mul_cancel₀ hα, mul_one, hev]
    _ = (dyPoly D xStar).eval α * (α⁻¹ * α) := by rw [inv_mul_cancel₀ hα, mul_one]
    _ = (dyPoly D xStar).eval α * α⁻¹ * α := by ring

end DYPolynomialAlgebra

/-! ### Fixed-group typed two-stage selective and adaptive `Q`-DBDHI reductions -/

section DYSecurity

/-- Non-instance `Fintype` witness on `P.GT.Carrier d`, matching `ZMod (P.G₀.order d)` via
`P.GT.toFamily.smul_generator_bijective d`. -/
@[instance_reducible]
noncomputable def fintypeGT (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Fintype (P.GT.Carrier d) :=
  Fintype.ofBijective _ (P.GT.toFamily.smul_generator_bijective d)

/-- Evaluate a polynomial `f` in the exponent of `G₀` from a list of powers
`powers₀ = [g₀, α • g₀, ..., α^Q • g₀]`. -/
@[expose] noncomputable def evalPowersG₀ (P : PairingGroupFamily) (d : P.G₀.Desc)
    (powers₀ : List (P.G₀.Carrier d)) (f : Polynomial (ZMod (P.G₀.order d))) :
    P.G₀.Carrier d :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i • powers₀.getD i 0

private theorem evalPowersG₀_ofFn (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (α : ZMod (P.G₀.order d)) {f : Polynomial (ZMod (P.G₀.order d))} (hf : f.natDegree ≤ Q) :
    evalPowersG₀ P d (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d) f =
      f.eval α • P.G₀.generator d := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  unfold evalPowersG₀
  rw [Polynomial.eval_eq_sum_range, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiQ : i < Q + 1 := by
    rw [Finset.mem_range] at hi
    omega
  rw [List.getD_ofFn_of_lt _ hiQ 0, smul_smul]

/-- Uncertified fixed-group typed two-stage selective VRF-to-`Q`-DBDHI reduction (reusing
`PairingGroupFamily.QDBDHIDistinguisher` with `powers₀` in `G₀` and a single `α • g₁` in `G₁`):
answers both pre- and post-challenge queries `x ∈ D \ {x*}` via `dyQueryPoly` and synthesizes the
challenge via `dyChallengeQuot` and `Z`. Word-level `IsPPT` certification is tracked in #5293. -/
@[expose] noncomputable def dySelectiveToQDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    P.QDBDHIDistinguisher :=
  fun _ d' powers₀ u₁ Z =>
    letI : DecidableEq P.G₀.Desc := Function.Injective.decidableEq P.G₀.encDesc.injective
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    if h : d' = d then
      let powers : List (P.G₀.Carrier d) := h ▸ powers₀
      let u : P.G₁.Carrier d := h ▸ u₁
      let z : P.GT.Carrier d := h ▸ Z
      do
        let μ ← ProbComp.uniform (ZMod (P.G₀.order d))ˣ
        let f := dyPoly D xStar.val
        let p := dyChallengeQuot D xStar.val
        let c₀ := f.eval 0
        let g₀' := (μ : ZMod (P.G₀.order d)) • evalPowersG₀ P d powers f
        let pk' : DYPublicKey P d := ⟨g₀', u - xStar.val • P.G₁.generator d⟩
        let yStar := (μ : ZMod (P.G₀.order d)) •
          (P.pair d (evalPowersG₀ P d powers p) (P.G₁.generator d) + c₀ • z)
        let oracle : {x : D // x ≠ xStar} → ProbComp (P.GT.Carrier d × P.G₀.Carrier d) :=
          fun ⟨⟨x, _⟩, _⟩ =>
            let π := (μ : ZMod (P.G₀.order d)) •
              evalPowersG₀ P d powers (dyQueryPoly D xStar.val x)
            pure (P.pair d π (P.G₁.generator d), π)
        VRF.runWithout xStar oracle (A pk' yStar)
    else pure false

/-- Uncertified fixed-group typed two-stage adaptive VRF-to-`Q`-DBDHI reduction on a finite
nonempty domain `D`: guesses `x* ←$ D` uniformly and runs `dySelectiveToQDBDHI`. Word-level `IsPPT`
certification is tracked in #5293. -/
@[expose] noncomputable def dyAdaptiveToQDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d))) (hDne : D.Nonempty)
    (A : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    P.QDBDHIDistinguisher :=
  letI : Nonempty D := Finset.nonempty_coe_sort.mpr hDne
  fun n d' powers₀ u₁ Z => do
    let xStar ← ProbComp.uniform D
    dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A) n d' powers₀ u₁ Z

private theorem sim_oracle_eq (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    {α : ZMod (P.G₀.order d)} (hα : α ∉ D.image (fun x => xStar.val - x))
    (μ : (ZMod (P.G₀.order d))ˣ) :
    letI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let powers₀ := List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d
    let g₀' := ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval α) • P.G₀.generator d
    (fun x : {x : D // x ≠ xStar} =>
      (pure ((dyVRFOn P d D).eval ⟨g₀', α - xStar.val⟩ x.val) :
        ProbComp (P.GT.Carrier d × P.G₀.Carrier d))) =
    (fun ⟨⟨x, _⟩, _⟩ =>
      let π := (μ : ZMod (P.G₀.order d)) •
        evalPowersG₀ P d powers₀ (dyQueryPoly D xStar.val x)
      pure (P.pair d π (P.G₁.generator d), π)) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  funext ⟨⟨x, hxD⟩, hxne⟩
  have hxErase : x ∈ D.erase xStar.val :=
    Finset.mem_erase.mpr ⟨fun h => hxne (Subtype.ext h), hxD⟩
  have hdenom : α - xStar.val + x ≠ 0 := fun h0 =>
    hα (Finset.mem_image.mpr ⟨x, hxD, by linear_combination -h0⟩)
  have hπ :
      (μ : ZMod (P.G₀.order d)) •
          evalPowersG₀ P d (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
            (dyQueryPoly D xStar.val x) =
        (α - xStar.val + x)⁻¹ •
          (((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval α) • P.G₀.generator d) := by
    rw [evalPowersG₀_ofFn P d α (natDegree_dyQueryPoly_le x xStar.property hD),
      eval_dyQueryPoly hxErase hdenom, smul_smul, smul_smul]
    congr 1
    ring
  simp only [dyVRFOn, dyVRF, Params.eval, Params.proof, Params.target, hπ, LinearMap.map_smul₂]

private theorem sim_pk_eq (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (α : ZMod (P.G₀.order d)) (μ : (ZMod (P.G₀.order d))ˣ) :
    let powers₀ := List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d
    (⟨(μ : ZMod (P.G₀.order d)) • evalPowersG₀ P d powers₀ (dyPoly D xStar.val),
      α • P.G₁.generator d - xStar.val • P.G₁.generator d⟩ : DYPublicKey P d) =
    ⟨((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval α) • P.G₀.generator d,
      (α - xStar.val) • P.G₁.generator d⟩ := by
  congr 1
  · rw [evalPowersG₀_ofFn P d α (natDegree_dyPoly_le xStar.property hD), smul_smul]
  · exact (sub_smul _ _ _).symm

private theorem eval_dySelectiveReal_eq_qDBDHIReal_at (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    {α : ZMod (P.G₀.order d)} (hα : α ∉ D.image (fun x => xStar.val - x)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind (fun r =>
      let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
      let pk' : DYPublicKey P d := ⟨g₀', (α - xStar.val) • P.G₁.generator d⟩
      let sk' : DYSecretKey P d := ⟨g₀', α - xStar.val⟩
      ProbComp.eval (VRF.runWithout xStar
        (fun x => pure ((dyVRFOn P d D).eval sk' x.val))
        (A pk' ((dyVRFOn P d D).eval sk' xStar).1))) =
    ProbComp.eval (dySelectiveToQDBDHI P d D xStar A 0 d
      (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
      (α • P.G₁.generator d) (α⁻¹ • P.GT.generator d)) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hα_ne : α ≠ 0 := fun h0 =>
    hα (Finset.mem_image.mpr ⟨xStar.val, xStar.property, by rw [sub_self, h0]⟩)
  let fUnit : (ZMod (P.G₀.order d))ˣ :=
    Units.mk0 ((dyPoly D xStar.val).eval α) (eval_dyPoly_ne_zero_of_not_mem hα)
  simp only [dySelectiveToQDBDHI, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_uniform]
  relabel_uniform ← Equiv.mulRight fUnit with μ
  simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_mk0, fUnit]
  have hyStar :
      (μ : ZMod (P.G₀.order d)) •
        (P.pair d (evalPowersG₀ P d
            (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
            (dyChallengeQuot D xStar.val)) (P.G₁.generator d) +
          (dyPoly D xStar.val).eval 0 • (α⁻¹ • P.GT.generator d)) =
      ((dyVRFOn P d D).eval
        ⟨((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval α) • P.G₀.generator d,
          α - xStar.val⟩ xStar).1 := by
    rw [evalPowersG₀_ofFn P d α (natDegree_dyChallengeQuot_le xStar.property hD),
      LinearMap.map_smul₂, P.pair_generator, smul_smul, ← add_smul, smul_smul,
      dy_challenge_identity D xStar.val hα_ne]
    simp only [dyVRFOn, dyVRF, Params.eval, Params.target, LinearMap.map_smul₂, P.pair_generator,
      smul_smul, sub_add_cancel]
    congr 1
    ring
  rw [← sim_oracle_eq P d D xStar hD hα μ, sim_pk_eq P d D xStar hD α μ, hyStar]

private theorem eval_dySelectiveRand_eq_qDBDHIRand_at (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    {α : ZMod (P.G₀.order d)} (hα : α ∉ D.image (fun x => xStar.val - x)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind (fun r =>
      let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
      let pk' : DYPublicKey P d := ⟨g₀', (α - xStar.val) • P.G₁.generator d⟩
      let sk' : DYSecretKey P d := ⟨g₀', α - xStar.val⟩
      (PMF.uniformOfFintype (P.GT.Carrier d)).bind fun yStar =>
        ProbComp.eval (VRF.runWithout xStar
          (fun x => pure ((dyVRFOn P d D).eval sk' x.val))
          (A pk' yStar))) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun δ =>
      ProbComp.eval (dySelectiveToQDBDHI P d D xStar A 0 d
        (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
        (α • P.G₁.generator d) (δ • P.GT.generator d))) := by
  let _ : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let fUnit : (ZMod (P.G₀.order d))ˣ :=
    Units.mk0 ((dyPoly D xStar.val).eval α) (eval_dyPoly_ne_zero_of_not_mem hα)
  simp only [dySelectiveToQDBDHI, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_uniform]
  conv_rhs => rw [PMF.bind_comm]
  relabel_uniform ← Equiv.mulRight fUnit with μ
  simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_mk0, fUnit]
  rw [← sim_oracle_eq P d D xStar hD hα μ, sim_pk_eq P d D xStar hD α μ]
  let a : ZMod (P.G₀.order d) := (μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.val).eval 0
  have ha_ne : a ≠ 0 := mul_ne_zero μ.ne_zero (eval_dyPoly_zero_ne_zero D xStar.val)
  let b : ZMod (P.G₀.order d) := (μ : ZMod (P.G₀.order d)) * (dyChallengeQuot D xStar.val).eval α
  let aff : ZMod (P.G₀.order d) ≃ P.GT.Carrier d :=
    ((Equiv.mulLeft₀ a ha_ne).trans (Equiv.addLeft b)).trans
      (Equiv.ofBijective _ (P.GT.toFamily.smul_generator_bijective d))
  relabel_uniform ← aff with δ
  have hyδ :
      (μ : ZMod (P.G₀.order d)) •
        (P.pair d (evalPowersG₀ P d
            (List.ofFn fun i : Fin (Q + 1) => (α ^ i.val) • P.G₀.generator d)
            (dyChallengeQuot D xStar.val)) (P.G₁.generator d) +
          (dyPoly D xStar.val).eval 0 • (δ • P.GT.generator d)) =
      aff δ := by
    rw [evalPowersG₀_ofFn P d α (natDegree_dyChallengeQuot_le xStar.property hD),
      LinearMap.map_smul₂, P.pair_generator, smul_smul, ← add_smul, smul_smul]
    simp only [aff, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.mulLeft₀_apply,
      Equiv.coe_addLeft, a, b]
    congr 1
    ring
  rw [hyδ]

private theorem selectiveGame_dyVRFOn_shift (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (isRandom : Bool)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    (dyVRFOn P d D).selectiveGame isRandom xStar A =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun r =>
          let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
          let pk' : DYPublicKey P d := ⟨g₀', (α - xStar.val) • P.G₁.generator d⟩
          let sk' : DYSecretKey P d := ⟨g₀', α - xStar.val⟩
          (if isRandom then PMF.uniformOfFintype (P.GT.Carrier d)
            else PMF.pure ((dyVRFOn P d D).eval sk' xStar).1).bind fun yStar =>
            ProbComp.eval (VRF.runWithout xStar
              (fun x => pure ((dyVRFOn P d D).eval sk' x.val)) (A pk' yStar)) := by
  cases isRandom <;> (
    simp only [VRF.selectiveGame, VRF.selectiveExperiment, dyVRFOn, dyVRF, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    rw [PMF.bind_comm]
    exact (PMF.uniformOfFintype_bind_equiv (Equiv.subRight xStar.val) _).symm)

private theorem advantage_dySelective_qDBDHI_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (hD : D.card ≤ Q + 1) (isRandom : Bool)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    Game.advantage
        ((dyVRFOn P d D).selectiveGame isRandom xStar A)
        (if isRandom then
          P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A) 0
        else
          P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dySelectiveToQDBDHI P d D xStar A) 0) ≤
      (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
  let bad : Finset (ZMod (P.G₀.order d)) := D.image (fun x => xStar.val - x)
  have hcard : (bad.card : ℝ≥0) / (Fintype.card (ZMod (P.G₀.order d)) : ℝ≥0) ≤
      (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
    rw [ZMod.card]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (Nat.cast_nonneg _)
  rw [selectiveGame_dyVRFOn_shift]
  cases isRandom with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, qDbdhiRealGame,
      PMF.monad_bind_eq_bind]
    exact (Game.advantage_bind_uniformOfFintype_of_notMem_le bad _ _ fun α hα =>
      eval_dySelectiveReal_eq_qDBDHIReal_at P d D xStar hD A hα).trans hcard
  | true =>
    simp only [↓reduceIte, qDbdhiRandomGame, PMF.monad_bind_eq_bind, PMF.pure_bind]
    exact (Game.advantage_bind_uniformOfFintype_of_notMem_le bad _ _ fun α hα =>
      eval_dySelectiveRand_eq_qDBDHIRand_at P d D xStar hD A hα).trans hcard

private theorem advantage_le_two_hop {g₁ g₂ h₁ h₂ : Game} {c : ℝ≥0}
    (hleft : Game.advantage g₁ h₁ ≤ c) (hright : Game.advantage g₂ h₂ ≤ c) :
    Game.advantage g₁ g₂ ≤ Game.advantage h₁ h₂ + 2 * c := by
  have htri : Game.advantage g₁ g₂ ≤ c + Game.advantage h₁ h₂ + c := by
    game_trans using [hleft, le_rfl, hright]
  exact htri.trans_eq (by ring)

/-- **Intermediate fixed-group typed step (selective Dodis–Yampolskiy VRF pseudorandomness to
asymmetric `Q`-DBDHI)** (after [DodisYampolskiy2005]): not an asymptotic word-level security
theorem (`dySelectiveToQDBDHI` lacks a word-level `IsPPT` certificate; tracked in #5293). For any
finite domain `D` with `|D| ≤ Q + 1`, target `x* ∈ D`, and selective distinguisher `A`,
`selectiveAdvantage ≤ qDbdhiAdvantage + 2 * |D| / q`. -/
theorem dyVRF_selective_pr_of_qDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    (dyVRFOn P d D).selectiveAdvantage xStar A ≤
      Game.advantage
        (P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
          (dySelectiveToQDBDHI P d D xStar A) 0)
        (P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
          (dySelectiveToQDBDHI P d D xStar A) 0) +
        2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
  have h1 := advantage_dySelective_qDBDHI_le P d D xStar hD false A
  have h2 := advantage_dySelective_qDBDHI_le P d D xStar hD true A
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  simp only [↓reduceIte] at h2
  exact (advantage_le_two_hop h1 h2).trans_eq (by ring)

/-- **Intermediate fixed-group typed step (two-stage adaptive Dodis–Yampolskiy VRF pseudorandomness
on finite domains to asymmetric `Q`-DBDHI)** (after [DodisYampolskiy2005]): not an asymptotic
word-level security theorem (`dyAdaptiveToQDBDHI` lacks a word-level `IsPPT` certificate; tracked
in #5293). Covers full two-stage adaptive distinguishers making both pre- and post-challenge
evaluation oracle queries, with factor-`|D|` loss on any nonempty `D` with `|D| ≤ Q + 1`. -/
theorem dyVRF_adaptive_pr_of_polyDomain (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.GT.Carrier d)] {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (hDne : D.Nonempty)
    (hD : D.card ≤ Q + 1)
    (A : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    (dyVRFOn P d D).adaptiveAdvantage A ≤
      (D.card : ℝ≥0) *
        (Game.advantage
          (P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A) 0)
          (P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A) 0) +
          2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0)) := by
  let _ : Nonempty D := Finset.nonempty_coe_sort.mpr hDne
  have hhop : ∀ isRandom : Bool,
      Game.advantage
        ((PMF.uniformOfFintype D).bind fun xStar =>
          (dyVRFOn P d D).selectiveGame isRandom xStar (VRF.adaptiveToSelective xStar A))
        (if isRandom then
          P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A) 0
        else
          P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A) 0) ≤
      (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
    intro isRandom
    have hcomm :
        (if isRandom then
          P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A) 0
        else
          P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
            (dyAdaptiveToQDBDHI P d D hDne A) 0) =
        (PMF.uniformOfFintype D).bind fun xStar =>
          if isRandom then
            P.qDbdhiRandomGame (fun _ => Q) (fun _ => PMF.pure d)
              (dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A)) 0
          else
            P.qDbdhiRealGame (fun _ => Q) (fun _ => PMF.pure d)
              (dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A)) 0 := by
      cases isRandom <;> (
        simp only [Bool.false_eq_true, ↓reduceIte, qDbdhiRealGame, qDbdhiRandomGame,
          dyAdaptiveToQDBDHI, PMF.monad_bind_eq_bind, PMF.pure_bind, ProbComp.eval_bind,
          ProbComp.eval_uniform]
        pmf_swap)
    rw [hcomm]
    exact Game.advantage_bind_le_nnreal (PMF.uniformOfFintype D) _ _ fun xStar =>
      advantage_dySelective_qDBDHI_le P d D xStar hD isRandom (VRF.adaptiveToSelective xStar A)
  have h1 := hhop false
  have h2 := hhop true
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  simp only [↓reduceIte] at h2
  rw [VRF.adaptiveAdvantage_eq_card_mul_avg_selective, Fintype.card_coe]
  exact mul_le_mul_of_nonneg_left ((advantage_le_two_hop h1 h2).trans_eq (by ring))
    (Nat.cast_nonneg _)

end DYSecurity

end Cslib.Crypto.DodisYampolskiyVRF
