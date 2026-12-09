/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.Plookup
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import CslibFrontier.Probability.PMF.PolynomialAgreement
import CslibFrontier.Tactic.NatDegree

/-!
# Plookup Multiplicative-Subgroup Polynomial IOP

Standalone algebraic and information-theoretic multiplicative-subgroup Polynomial IOP layer on top
of `CslibFrontier.Crypto.Protocols.Plookup` (following the subgroup grand-product technique of
[GabizonWilliamson2020]):

Over a field `F` with a primitive `(d + 2)`-th root of unity `ω` generating the subgroup
`H = {ω ^ k | k : Fin (d + 2)}` (whose vanishing polynomial `Lagrange.nodal` equals
`X ^ (d + 2) - 1`, `nodal_plookupSubgroup`), a witness `f : Fin (d + 1) → F`, lookup table
`t : Fin (d + 2) → F`, and merged sorted vector `s : Fin ((d + 1) + d + 2) → F` split into two
overlapping halves `(h₁, h₂)` are encoded by degree-`≤ d + 1` Lagrange interpolants on `H`,
together with the grand-product accumulator `plookupGrandProd`:

1. **Completeness (`plookupIOP_complete`)**: whenever `∀ i, f i ∈ Set.range t`, there exists a
   merged vector `s` whose interpolants satisfy all four Plookup subgroup identities
   (`PlookupSubgroupCheck`) and exact quotient divisibility `plookupQuotPoly * (X^(d+2) - 1) =
   plookupAggPoly` for all `(β, γ, v)` with nonzero denominators.
2. **Unconditional grand-product soundness (`plookupIOP_evalEq_of_subgroupCheck`)**: any five
   polynomials `(fPoly, tPoly, h₁Poly, h₂Poly, zPoly)` satisfying `PlookupSubgroupCheck` force
   `plookupEvalLHS fVal tVal β γ = plookupEvalRHS (plookupGlueS h₁Val h₂Val) β γ` on the subgroup
   evaluation vectors with no nonzero-denominator hypothesis (via `prod_eq_of_grandProd_step`).
3. **Challenge-soundness bounds**:
   * Aggregation soundness (`toOuterMeasure_plookupAgg_dvd_le`): if `PlookupSubgroupCheck` fails,
     then `X ^ (d + 2) - 1 ∣ plookupAggPoly` holds with probability at most `3 / |F|` over uniform
     `v : F`.
   * Quotient-check soundness (`toOuterMeasure_plookupQuot_eval_eq_le`): if
     `plookupAggPoly ≠ qPoly * (X ^ (d + 2) - 1)` (with both sides of degree `≤ maxDeg`), the
     evaluation check at uniform `ζ : F` passes with probability at most `maxDeg / |F|`.

## Scope

This module is a standalone algebraic and information-theoretic Polynomial IOP building block; no
primary-source section or page locators or `register_result` entry are claimed. Key model
boundaries:

* `plookupIOP_complete` takes fixed witness length `n = d + 1` matching subgroup size `d + 2` (with
  `Fin.snoc f 0` padding on the last subgroup node) and assumes nonzero denominators for honest
  grand-product construction; `plookupIOP_evalEq_of_subgroupCheck` requires no denominator guard.
* `toOuterMeasure_plookupAgg_dvd_le` and `toOuterMeasure_plookupQuot_eval_eq_le` are non-adaptive
  in the prover polynomials (fixed before sampling `v` or `ζ`).
* Polynomial commitment compilation (KZG), uniform PPT efficiency, and zero-knowledge blinding are
  out of scope for this module.

## Main definitions

* `Cslib.Crypto.Protocols.Plookup.plookupNodes`,
  `Cslib.Crypto.Protocols.Plookup.plookupSubgroup`: subgroup nodes `k ↦ ω ^ k` and `Finset` `H`.
* `Cslib.Crypto.Protocols.Plookup.plookupSplitH₁`,
  `Cslib.Crypto.Protocols.Plookup.plookupSplitH₂`,
  `Cslib.Crypto.Protocols.Plookup.plookupGlueS`: overlapping half-splitting and gluing of merged
  vectors.
* `Cslib.Crypto.Protocols.Plookup.plookupNum`,
  `Cslib.Crypto.Protocols.Plookup.plookupDen`,
  `Cslib.Crypto.Protocols.Plookup.plookupGrandProd`: per-step grand-product factors and
  accumulator.
* `Cslib.Crypto.Protocols.Plookup.plookupInterp`,
  `Cslib.Crypto.Protocols.Plookup.plookupIdentity₁`,
  `Cslib.Crypto.Protocols.Plookup.plookupIdentity₂`,
  `Cslib.Crypto.Protocols.Plookup.plookupIdentity₃`,
  `Cslib.Crypto.Protocols.Plookup.plookupIdentity₄`,
  `Cslib.Crypto.Protocols.Plookup.plookupAggPoly`,
  `Cslib.Crypto.Protocols.Plookup.plookupQuotPoly`,
  `Cslib.Crypto.Protocols.Plookup.PlookupSubgroupCheck`: subgroup Lagrange interpolants, the four
  Plookup subgroup identities, random-power aggregation, and quotient polynomial.

## Main results

* `Cslib.Crypto.Protocols.Plookup.nodal_plookupSubgroup`: the subgroup vanishing polynomial
  `Lagrange.nodal` equals `X ^ (d + 2) - 1`.
* `Cslib.Crypto.Protocols.Plookup.prod_eq_of_grandProd_step`: unconditional grand-product
  soundness (`z 0 = 1`, `z last = 1`, `z k * num k = z (k+1) * den k` implies `∏ num = ∏ den`).
* `Cslib.Crypto.Protocols.Plookup.natDegree_plookupAggPoly_le`,
  `Cslib.Crypto.Protocols.Plookup.natDegree_plookupQuotPoly_le`: degree bounds `≤ 3 * d + 4` and
  `≤ 2 * d + 2`.
* `Cslib.Crypto.Protocols.Plookup.plookupIOP_complete`: completeness of the subgroup Polynomial IOP.
* `Cslib.Crypto.Protocols.Plookup.plookupIOP_evalEq_of_subgroupCheck`: unconditional soundness of
  the subgroup check.
* `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_plookupAgg_dvd_le`,
  `Cslib.Crypto.Protocols.Plookup.toOuterMeasure_plookupQuot_eval_eq_le`: aggregation (`3 / |F|`)
  and quotient-evaluation (`maxDeg / |F|`) soundness bounds.

## References

Background references motivating the multiplicative-subgroup Plookup IOP (primary-source text was
not inspected for theorem/section locators):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
-/

public section

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Finset Cslib Cslib.Probability
open scoped BigOperators ENNReal

section SubgroupIOP

variable {F : Type*} [Field F]

/-- The `d + 2` evaluation nodes `k ↦ ω ^ k` of the multiplicative subgroup `H` generated by `ω`. -/
@[expose] def plookupNodes (d : ℕ) (ω : F) : Fin (d + 2) → F :=
  fun k => ω ^ k.val

@[simp]
theorem plookupNodes_apply (d : ℕ) (ω : F) (k : Fin (d + 2)) :
    plookupNodes d ω k = ω ^ k.val := rfl

/-- For a primitive `(d + 2)`-th root of unity `ω`, the `d + 2` subgroup nodes are distinct. -/
theorem plookupNodes_injective {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) :
    Function.Injective (plookupNodes d ω) := fun i j hij =>
  Fin.ext (hω.pow_inj i.isLt j.isLt hij)

/-- The finite multiplicative subgroup `H = {ω ^ k | k : Fin (d + 2)}` as a `Finset F`. -/
@[expose] def plookupSubgroup [DecidableEq F] (d : ℕ) (ω : F) : Finset F :=
  Finset.univ.image (plookupNodes d ω)

/-- Cardinality of `plookupSubgroup d ω` is `d + 2`. -/
theorem card_plookupSubgroup [DecidableEq F] {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) :
    (plookupSubgroup d ω).card = d + 2 := by
  rw [plookupSubgroup, Finset.card_image_of_injective _ (plookupNodes_injective hω),
    Finset.card_univ, Fintype.card_fin]

private theorem monic_X_pow_sub_one (d : ℕ) : (X ^ (d + 2) - (1 : F[X])).Monic := by
  rw [← C_1]
  exact monic_X_pow_sub_C 1 (by omega)

private theorem natDegree_X_pow_sub_one (d : ℕ) : (X ^ (d + 2) - (1 : F[X])).natDegree = d + 2 := by
  rw [← C_1]
  exact natDegree_X_pow_sub_C (a := (1 : F))

private theorem nodal_sub_isUnit {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) :
    Set.Pairwise (Finset.univ : Finset (Fin (d + 2)))
      fun i j => IsUnit (plookupNodes d ω i - plookupNodes d ω j) :=
  fun _ _ _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h =>
    hij (plookupNodes_injective hω h))

/-- The vanishing polynomial `Lagrange.nodal Finset.univ (plookupNodes d ω)` of the subgroup
`H = {ω ^ k | k : Fin (d + 2)}` equals `X ^ (d + 2) - 1`. -/
theorem nodal_plookupSubgroup {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) :
    Lagrange.nodal Finset.univ (plookupNodes d ω) = X ^ (d + 2) - 1 := by
  have hdvd : Lagrange.nodal Finset.univ (plookupNodes d ω) ∣ X ^ (d + 2) - 1 := by
    rw [Lagrange.nodal_dvd_iff_eval_eq_zero (nodal_sub_isUnit hω)]
    intro k _
    simp only [plookupNodes, eval_sub, eval_pow, eval_X, eval_one]
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hm1 : (Lagrange.nodal Finset.univ (plookupNodes d ω)).Monic :=
    Lagrange.nodal_monic
  have hm2 := monic_X_pow_sub_one (F := F) d
  have hq_ne : q ≠ 0 := fun h0 => hm2.ne_zero (by rw [hq, h0, mul_zero])
  have hq_deg : q.natDegree = 0 := by
    have hmul := hm1.natDegree_mul' hq_ne
    rw [← hq, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin,
      natDegree_X_pow_sub_one] at hmul
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [hm2.leadingCoeff, leadingCoeff_mul, hm1.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq_one : q = 1 := by
    rw [eq_C_of_natDegree_eq_zero hq_deg]
    simpa [leadingCoeff, hq_deg] using congrArg C hq_lc
  rw [hq_one, mul_one] at hq
  exact hq.symm

/-- First overlapping half `h₁ : Fin (d + 2) → F` of a merged vector
`s : Fin ((d + 1) + d + 2) → F`, containing indices `0 .. d + 1`. -/
@[expose] def plookupSplitH₁ {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) : Fin (d + 2) → F :=
  fun k => s ⟨k.val, by omega⟩

/-- Second overlapping half `h₂ : Fin (d + 2) → F` of a merged vector
`s : Fin ((d + 1) + d + 2) → F`, containing indices `d + 1 .. 2 * d + 2`. -/
@[expose] def plookupSplitH₂ {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) : Fin (d + 2) → F :=
  fun k => s ⟨d + 1 + k.val, by omega⟩

omit [Field F] in
/-- Overlap identity `h₁ (Fin.last (d + 1)) = h₂ 0`. -/
theorem plookupSplitH₁_last_eq_H₂_zero {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) :
    plookupSplitH₁ s (Fin.last (d + 1)) = plookupSplitH₂ s 0 := by
  simp [plookupSplitH₁, plookupSplitH₂]

/-- Glue two vectors `h₁, h₂ : Fin (d + 2) → F` (overlapping at `h₁ (Fin.last (d + 1)) = h₂ 0`)
into a merged vector `Fin ((d + 1) + d + 2) → F`. -/
@[expose] def plookupGlueS {d : ℕ} (h₁ h₂ : Fin (d + 2) → F) : Fin ((d + 1) + d + 2) → F :=
  fun k => if _ : k.val ≤ d + 1 then h₁ ⟨k.val, by omega⟩ else h₂ ⟨k.val - (d + 1), by omega⟩

/-- Per-step Plookup grand-product numerator at index `k : Fin (d + 1)`. -/
@[expose] def plookupNum {d : ℕ} (f : Fin (d + 1) → F) (t : Fin (d + 2) → F) (β γ : F)
    (k : Fin (d + 1)) : F :=
  (1 + β) * (γ + f k) * (γ * (1 + β) + t k.castSucc + β * t k.succ)

/-- Per-step Plookup grand-product denominator at index `k : Fin (d + 1)`. -/
@[expose] def plookupDen {d : ℕ} (h₁ h₂ : Fin (d + 2) → F) (β γ : F) (k : Fin (d + 1)) : F :=
  (γ * (1 + β) + h₁ k.castSucc + β * h₁ k.succ) *
    (γ * (1 + β) + h₂ k.castSucc + β * h₂ k.succ)

/-- Product of all `d + 1` Plookup numerators equals `plookupEvalLHS f t β γ`. -/
theorem prod_plookupNum_eq_evalLHS {d : ℕ} (f : Fin (d + 1) → F) (t : Fin (d + 2) → F) (β γ : F) :
    ∏ k : Fin (d + 1), plookupNum f t β γ k = plookupEvalLHS f t β γ := by
  unfold plookupNum plookupEvalLHS
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp

/-- Product of all `d + 1` Plookup denominators for `(h₁, h₂)` equals
`plookupEvalRHS (plookupGlueS h₁ h₂)` whenever `h₁ (Fin.last (d + 1)) = h₂ 0`. -/
theorem prod_plookupDen_eq_evalRHS_glue {d : ℕ} {h₁ h₂ : Fin (d + 2) → F}
    (hoverlap : h₁ (Fin.last (d + 1)) = h₂ 0) (β γ : F) :
    ∏ k : Fin (d + 1), plookupDen h₁ h₂ β γ k = plookupEvalRHS (plookupGlueS h₁ h₂) β γ := by
  unfold plookupDen plookupEvalRHS
  rw [Finset.prod_mul_distrib]
  have heq : (d + 1) + (d + 1) = (d + 1) + d + 1 := by omega
  conv_rhs => rw [← Equiv.prod_comp (finCongr heq), Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : plookupGlueS h₁ h₂ (finCongr heq (Fin.castAdd (d + 1) k)).castSucc = h₁ k.castSucc :=
      by simp [plookupGlueS, show k.val ≤ d + 1 by omega]; rfl
    have h2 : plookupGlueS h₁ h₂ (finCongr heq (Fin.castAdd (d + 1) k)).succ = h₁ k.succ :=
      by simp [plookupGlueS, show k.val + 1 ≤ d + 1 by omega]; rfl
    rw [h1, h2]
  · refine Finset.prod_congr rfl fun k _ => ?_
    have h1 : plookupGlueS h₁ h₂ (finCongr heq (Fin.natAdd (d + 1) k)).castSucc = h₂ k.castSucc :=
      by
        unfold plookupGlueS
        simp only [Fin.val_castSucc, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
        split_ifs with hle
        · have hk0 : k.val = 0 := by omega
          have hf1 : (⟨d + 1 + k.val, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
            Fin.ext (by simp [hk0])
          have hf2 : k.castSucc = (0 : Fin (d + 2)) := Fin.ext (by simp [hk0])
          rw [hf1, hf2, hoverlap]
        · congr 1
          exact Fin.ext (by simp)
    have h2 : plookupGlueS h₁ h₂ (finCongr heq (Fin.natAdd (d + 1) k)).succ = h₂ k.succ := by
      unfold plookupGlueS
      simp only [Fin.val_succ, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      split_ifs with hle
      · omega
      · congr 1
        exact Fin.ext (by simp; omega)
    rw [h1, h2]

/-- Product of all `d + 1` Plookup denominators for `(plookupSplitH₁ s, plookupSplitH₂ s)` equals
`plookupEvalRHS s β γ`. -/
theorem prod_plookupDen_split_eq_evalRHS {d : ℕ} (s : Fin ((d + 1) + d + 2) → F) (β γ : F) :
    ∏ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k =
      plookupEvalRHS s β γ := by
  rw [prod_plookupDen_eq_evalRHS_glue (plookupSplitH₁_last_eq_H₂_zero s) β γ]
  congr 1
  funext k
  unfold plookupGlueS plookupSplitH₁ plookupSplitH₂
  split_ifs with hk
  · rfl
  · congr 1
    exact Fin.ext (by simp only []; omega)

/-- The Plookup grand-product accumulator `Z : Fin (d + 2) → F`: `Z 0 = 1` and
`Z (k + 1) = Z k * plookupNum k / plookupDen k`. -/
@[expose] def plookupGrandProd {d : ℕ} (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F) (β γ : F)
    (m : Fin (d + 2)) : F :=
  (∏ k : Fin (d + 1), if k.val < m.val then plookupNum f t β γ k else 1) /
    (∏ k : Fin (d + 1), if k.val < m.val then plookupDen h₁ h₂ β γ k else 1)

/-- `plookupGrandProd` starts at `1`. -/
theorem plookupGrandProd_zero {d : ℕ} (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F)
    (β γ : F) : plookupGrandProd f t h₁ h₂ β γ 0 = 1 := by
  simp [plookupGrandProd]

private theorem prod_prefix_succ {d : ℕ} (g : Fin (d + 1) → F) (k : Fin (d + 1)) :
    (∏ i : Fin (d + 1), if i.val < k.succ.val then g i else 1) =
      (∏ i : Fin (d + 1), if i.val < k.castSucc.val then g i else 1) * g k := by
  have hsplit : (Finset.univ.filter fun i : Fin (d + 1) => i.val < k.succ.val) =
      insert k (Finset.univ.filter fun i : Fin (d + 1) => i.val < k.castSucc.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]
    omega
  rw [← Finset.prod_filter, ← Finset.prod_filter, hsplit, Finset.prod_insert (by simp), mul_comm]

/-- One-step multiplicative recurrence for `plookupGrandProd` whenever denominators are nonzero. -/
theorem plookupGrandProd_step {d : ℕ} (f : Fin (d + 1) → F) (t h₁ h₂ : Fin (d + 2) → F)
    (β γ : F) (hden : ∀ i : Fin (d + 1), plookupDen h₁ h₂ β γ i ≠ 0) (k : Fin (d + 1)) :
    plookupGrandProd f t h₁ h₂ β γ k.castSucc * plookupNum f t β γ k =
      plookupGrandProd f t h₁ h₂ β γ k.succ * plookupDen h₁ h₂ β γ k := by
  unfold plookupGrandProd
  rw [prod_prefix_succ (plookupNum f t β γ) k, prod_prefix_succ (plookupDen h₁ h₂ β γ) k]
  have hd1 :
      (∏ i : Fin (d + 1), if i.val < k.castSucc.val then plookupDen h₁ h₂ β γ i else 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by split_ifs; exacts [hden i, one_ne_zero]
  field_simp [hd1, hden k]

/-- Terminal value of `plookupGrandProd` is `1` whenever the numerator and denominator products
agree and denominators are nonzero. -/
theorem plookupGrandProd_last {d : ℕ} (f : Fin (d + 1) → F) (t : Fin (d + 2) → F)
    (s : Fin ((d + 1) + d + 2) → F) (β γ : F)
    (heq : plookupEvalLHS f t β γ = plookupEvalRHS s β γ)
    (hden : ∀ i : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ i ≠ 0) :
    plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ (Fin.last (d + 1)) = 1 := by
  unfold plookupGrandProd
  have hlt : ∀ k : Fin (d + 1), k.val < (Fin.last (d + 1) : Fin (d + 2)).val := fun k => k.isLt
  simp only [hlt, ↓reduceIte, prod_plookupNum_eq_evalLHS, prod_plookupDen_split_eq_evalRHS]
  have hne : plookupEvalRHS s β γ ≠ 0 := by
    rw [← prod_plookupDen_split_eq_evalRHS]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hden i
  rw [heq, div_self hne]

private theorem prod_num_eq_zero_of_exists_zero {d : ℕ} {z : Fin (d + 2) → F}
    {num den : Fin (d + 1) → F} (hz0 : z 0 = 1)
    (hstep : ∀ k : Fin (d + 1), z k.castSucc * num k = z k.succ * den k)
    {m₀ : Fin (d + 2)} (hm₀ : z m₀ = 0) :
    ∏ k : Fin (d + 1), num k = 0 := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < d + 2, z ⟨m, hm⟩ = 0 := ⟨m₀.val, m₀.isLt, hm₀⟩
  let j := Nat.find hex
  obtain ⟨hj_lt, hj_z⟩ := Nat.find_spec hex
  have hj_pos : 0 < j := by
    by_contra h0
    have heq : (⟨j, hj_lt⟩ : Fin (d + 2)) = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    rw [heq] at hj_z
    exact one_ne_zero (hz0.symm.trans hj_z)
  let k : Fin (d + 1) := ⟨j - 1, by omega⟩
  have hk_prev : z k.castSucc ≠ 0 := fun hz =>
    Nat.find_min hex (show j - 1 < j by omega) ⟨by omega, hz⟩
  have hk_curr : z k.succ = 0 := by
    have heq : k.succ = ⟨j, hj_lt⟩ := Fin.ext (by simp [k]; omega)
    rw [heq]
    exact hj_z
  have hmul := hstep k
  rw [hk_curr, zero_mul] at hmul
  exact Finset.prod_eq_zero (Finset.mem_univ k) ((mul_eq_zero.mp hmul).resolve_left hk_prev)

private theorem prod_den_eq_zero_of_exists_zero {d : ℕ} {z : Fin (d + 2) → F}
    {num den : Fin (d + 1) → F} (hzL : z (Fin.last (d + 1)) = 1)
    (hstep : ∀ k : Fin (d + 1), z k.castSucc * num k = z k.succ * den k)
    {m₀ : Fin (d + 2)} (hm₀ : z m₀ = 0) :
    ∏ k : Fin (d + 1), den k = 0 := by
  classical
  have hex : ∃ r : ℕ, ∃ hr : r < d + 2, z ⟨d + 1 - r, by omega⟩ = 0 :=
    ⟨d + 1 - m₀.val, by omega, by
      have heq : (⟨d + 1 - (d + 1 - m₀.val), by omega⟩ : Fin (d + 2)) = m₀ :=
        Fin.ext (by simp only []; omega)
      rw [heq]
      exact hm₀⟩
  let r := Nat.find hex
  obtain ⟨hr_lt, hr_z⟩ := Nat.find_spec hex
  have hr_pos : 0 < r := by
    by_contra h0
    have heq : (⟨d + 1 - r, by omega⟩ : Fin (d + 2)) = Fin.last (d + 1) :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    rw [heq] at hr_z
    exact one_ne_zero (hzL.symm.trans hr_z)
  let k : Fin (d + 1) := ⟨d + 1 - r, by omega⟩
  have hk_next : z k.succ ≠ 0 := fun hz =>
    Nat.find_min hex (show r - 1 < r by omega)
      ⟨by omega, by
        have heq : (⟨d + 1 - (r - 1), by omega⟩ : Fin (d + 2)) = k.succ :=
          Fin.ext (by simp only [Fin.val_succ, k]; omega)
        rw [heq]
        exact hz⟩
  have hmul := hstep k
  have hk_curr : z k.castSucc = 0 := hr_z
  rw [hk_curr, zero_mul] at hmul
  exact Finset.prod_eq_zero (Finset.mem_univ k) ((mul_eq_zero.mp hmul.symm).resolve_left hk_next)

/-- **Unconditional grand-product soundness**: any vector `z : Fin (d + 2) → F` with `z 0 = 1`,
`z (Fin.last (d + 1)) = 1`, and `z k * num k = z (k + 1) * den k` forces `∏ num = ∏ den` with
no nonzero-denominator hypothesis. -/
theorem prod_eq_of_grandProd_step {d : ℕ} {z : Fin (d + 2) → F} {num den : Fin (d + 1) → F}
    (hz0 : z 0 = 1) (hzL : z (Fin.last (d + 1)) = 1)
    (hstep : ∀ k : Fin (d + 1), z k.castSucc * num k = z k.succ * den k) :
    ∏ k : Fin (d + 1), num k = ∏ k : Fin (d + 1), den k := by
  by_cases hnz : ∀ m : Fin (d + 2), z m ≠ 0
  · have hprod : (∏ k : Fin (d + 1), z k.castSucc) * (∏ k : Fin (d + 1), num k) =
        (∏ k : Fin (d + 1), z k.succ) * (∏ k : Fin (d + 1), den k) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ => hstep k
    have hz_eq : (∏ k : Fin (d + 1), z k.castSucc) = ∏ k : Fin (d + 1), z k.succ := by
      have h1 := Fin.prod_univ_castSucc z
      have h2 := Fin.prod_univ_succ z
      rw [hzL, mul_one] at h1
      rw [hz0, one_mul] at h2
      exact h1.symm.trans h2
    rw [hz_eq] at hprod
    exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr fun k _ => hnz k.succ) hprod
  · push Not at hnz
    obtain ⟨m₀, hm₀⟩ := hnz
    rw [prod_num_eq_zero_of_exists_zero hz0 hstep hm₀,
      prod_den_eq_zero_of_exists_zero hzL hstep hm₀]

/-- Lagrange interpolant of `vals : Fin (d + 2) → F` on the multiplicative subgroup
`{ω ^ k | k : Fin (d + 2)}`. -/
@[expose] noncomputable def plookupInterp (d : ℕ) (ω : F) (vals : Fin (d + 2) → F) : F[X] :=
  Lagrange.interpolate Finset.univ (plookupNodes d ω) vals

/-- `plookupInterp d ω vals` agrees with `vals` on every subgroup point `ω ^ k`. -/
theorem eval_plookupInterp {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    (vals : Fin (d + 2) → F) (k : Fin (d + 2)) :
    (plookupInterp d ω vals).eval (ω ^ k.val) = vals k :=
  Lagrange.eval_interpolate_at_node vals
    (plookupNodes_injective hω).injOn (Finset.mem_univ k)

/-- Degree bound `(plookupInterp d ω vals).natDegree ≤ d + 1`. -/
theorem natDegree_plookupInterp_le {d : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω (d + 2)) (vals : Fin (d + 2) → F) :
    (plookupInterp d ω vals).natDegree ≤ d + 1 := by
  unfold plookupInterp
  have h := Lagrange.degree_interpolate_le (s := Finset.univ) vals
    (plookupNodes_injective hω).injOn
  have hcard : (Finset.univ : Finset (Fin (d + 2))).card = d + 2 := by simp
  rw [hcard] at h
  exact natDegree_le_of_degree_le (by simpa using h)

/-- Subgroup identity (1): `L_0(X) * (Z(X) - 1)` (enforcing `Z(ω^0) = 1`). -/
@[expose] noncomputable def plookupIdentity₁ (d : ℕ) (ω : F) (zPoly : F[X]) : F[X] :=
  Lagrange.basis Finset.univ (plookupNodes d ω) 0 * (zPoly - 1)

/-- Subgroup identity (2): `(X - ω^{d+1})` times the grand-product transition discrepancy
(enforcing `Z(ω^k) * num_k = Z(ω^{k+1}) * den_k` for all `k : Fin (d + 1)`). -/
@[expose] noncomputable def plookupIdentity₂ (d : ℕ) (ω β γ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) : F[X] :=
  let shiftX : F[X] := C ω * X
  (X - C (ω ^ (d + 1))) *
    (zPoly * C (1 + β) * (C γ + fPoly) *
        (C (γ * (1 + β)) + tPoly + C β * tPoly.comp shiftX) -
      zPoly.comp shiftX *
        (C (γ * (1 + β)) + h₁Poly + C β * h₁Poly.comp shiftX) *
        (C (γ * (1 + β)) + h₂Poly + C β * h₂Poly.comp shiftX))

/-- Subgroup identity (3): `L_{last}(X) * (h₁(X) - h₂(ω X))` (enforcing `h₁(ω^{d+1}) = h₂(1)`). -/
@[expose] noncomputable def plookupIdentity₃ (d : ℕ) (ω : F) (h₁Poly h₂Poly : F[X]) : F[X] :=
  Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) *
    (h₁Poly - h₂Poly.comp (C ω * X))

/-- Subgroup identity (4): `L_{last}(X) * (Z(X) - 1)` (enforcing `Z(ω^{d+1}) = 1`). -/
@[expose] noncomputable def plookupIdentity₄ (d : ℕ) (ω : F) (zPoly : F[X]) : F[X] :=
  Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1)) * (zPoly - 1)

/-- Combined Plookup subgroup polynomial aggregated with powers of challenge `v : F`. -/
@[expose] noncomputable def plookupAggPoly (d : ℕ) (ω β γ v : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) : F[X] :=
  plookupIdentity₁ d ω zPoly +
    C v * plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly +
    C (v ^ 2) * plookupIdentity₃ d ω h₁Poly h₂Poly +
    C (v ^ 3) * plookupIdentity₄ d ω zPoly

/-- Pointwise evaluation formula for `plookupAggPoly`. -/
theorem eval_plookupAggPoly (d : ℕ) (ω β γ v ζ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) :
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
      (Lagrange.basis Finset.univ (plookupNodes d ω) 0).eval ζ * (zPoly.eval ζ - 1) +
        v * ((ζ - ω ^ (d + 1)) *
          (zPoly.eval ζ * (1 + β) * (γ + fPoly.eval ζ) *
              (γ * (1 + β) + tPoly.eval ζ + β * tPoly.eval (ω * ζ)) -
            zPoly.eval (ω * ζ) *
              (γ * (1 + β) + h₁Poly.eval ζ + β * h₁Poly.eval (ω * ζ)) *
              (γ * (1 + β) + h₂Poly.eval ζ + β * h₂Poly.eval (ω * ζ)))) +
        v ^ 2 * ((Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1))).eval ζ *
          (h₁Poly.eval ζ - h₂Poly.eval (ω * ζ))) +
        v ^ 3 * ((Lagrange.basis Finset.univ (plookupNodes d ω) (Fin.last (d + 1))).eval ζ *
          (zPoly.eval ζ - 1)) := by
  simp only [plookupAggPoly, plookupIdentity₁, plookupIdentity₂, plookupIdentity₃,
    plookupIdentity₄, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_comp]

/-- Quotient polynomial `plookupAggPoly /ₘ (X ^ (d + 2) - 1)` for the subgroup IOP. -/
@[expose] noncomputable def plookupQuotPoly (d : ℕ) (ω β γ v : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) : F[X] :=
  plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly /ₘ (X ^ (d + 2) - 1)

/-- The Plookup polynomial IOP subgroup check: all four Plookup identities are divisible by the
subgroup vanishing polynomial `X ^ (d + 2) - 1`. -/
@[expose] def PlookupSubgroupCheck (d : ℕ) (ω β γ : F)
    (fPoly tPoly h₁Poly h₂Poly zPoly : F[X]) : Prop :=
  (X ^ (d + 2) - 1 ∣ plookupIdentity₁ d ω zPoly) ∧
    (X ^ (d + 2) - 1 ∣ plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) ∧
    (X ^ (d + 2) - 1 ∣ plookupIdentity₃ d ω h₁Poly h₂Poly) ∧
    (X ^ (d + 2) - 1 ∣ plookupIdentity₄ d ω zPoly)

private theorem dvd_X_pow_sub_one_iff_eval_zero {d : ℕ} {ω : F}
    (hω : IsPrimitiveRoot ω (d + 2)) (P : F[X]) :
    (X ^ (d + 2) - 1 ∣ P) ↔ ∀ k : Fin (d + 2), P.eval (ω ^ k.val) = 0 := by
  rw [← nodal_plookupSubgroup hω, Lagrange.nodal_dvd_iff_eval_eq_zero (nodal_sub_isUnit hω)]
  simp only [Finset.mem_univ, forall_const, plookupNodes_apply]

private theorem natDegree_comp_C_mul_X_le (ω : F) (p : F[X]) :
    (p.comp (C ω * X)).natDegree ≤ p.natDegree := by
  refine natDegree_comp_le.trans ?_
  have hdeg : (C ω * X).natDegree ≤ 1 := by nat_degree
  exact (Nat.mul_le_mul_left _ hdeg).trans (by simp)

/-- Degree bound for the aggregated subgroup polynomial when each witness polynomial has degree
at most `d + 1`: `(plookupAggPoly ...).natDegree ≤ 3 * d + 4`. -/
theorem natDegree_plookupAggPoly_le {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) (β γ v : F)
    {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hf : fPoly.natDegree ≤ d + 1) (ht : tPoly.natDegree ≤ d + 1)
    (hh₁ : h₁Poly.natDegree ≤ d + 1) (hh₂ : h₂Poly.natDegree ≤ d + 1)
    (hz : zPoly.natDegree ≤ d + 1) :
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ 3 * d + 4 := by
  have hbasis : ∀ j : Fin (d + 2),
      (Lagrange.basis Finset.univ (plookupNodes d ω) j).natDegree ≤ d + 1 := fun j => by
    have hd := Lagrange.degree_basis (plookupNodes_injective hω).injOn (Finset.mem_univ j)
    have hcard : (Finset.univ : Finset (Fin (d + 2))).card = d + 2 := by simp
    rw [hcard] at hd
    exact natDegree_le_of_degree_le (by simpa using hd.le)
  have h0 := hbasis 0
  have hL := hbasis (Fin.last (d + 1))
  have ht' : (tPoly.comp (C ω * X)).natDegree ≤ d + 1 :=
    (natDegree_comp_C_mul_X_le ω tPoly).trans ht
  have hh₁' : (h₁Poly.comp (C ω * X)).natDegree ≤ d + 1 :=
    (natDegree_comp_C_mul_X_le ω h₁Poly).trans hh₁
  have hh₂' : (h₂Poly.comp (C ω * X)).natDegree ≤ d + 1 :=
    (natDegree_comp_C_mul_X_le ω h₂Poly).trans hh₂
  have hz' : (zPoly.comp (C ω * X)).natDegree ≤ d + 1 :=
    (natDegree_comp_C_mul_X_le ω zPoly).trans hz
  unfold plookupAggPoly plookupIdentity₁ plookupIdentity₂ plookupIdentity₃ plookupIdentity₄
  nat_degree

/-- Degree bound for the subgroup quotient polynomial: `(plookupQuotPoly ...).natDegree ≤ 2 * d + 2`
whenever each witness polynomial has degree at most `d + 1`. -/
theorem natDegree_plookupQuotPoly_le {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2)) (β γ v : F)
    {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hf : fPoly.natDegree ≤ d + 1) (ht : tPoly.natDegree ≤ d + 1)
    (hh₁ : h₁Poly.natDegree ≤ d + 1) (hh₂ : h₂Poly.natDegree ≤ d + 1)
    (hz : zPoly.natDegree ≤ d + 1) :
    (plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ 2 * d + 2 := by
  unfold plookupQuotPoly
  rw [natDegree_divByMonic _ (monic_X_pow_sub_one d), natDegree_X_pow_sub_one]
  have hagg := natDegree_plookupAggPoly_le hω β γ v hf ht hh₁ hh₂ hz
  omega

/-- Exact divisibility identity for `plookupQuotPoly` whenever `PlookupSubgroupCheck` holds. -/
theorem plookupQuotPoly_mul_vanishing {d : ℕ} {ω β γ v : F}
    {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly * (X ^ (d + 2) - 1) =
      plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly := by
  rcases hchk with ⟨h1, h2, h3, h4⟩
  have hdvd : X ^ (d + 2) - 1 ∣ plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly :=
    dvd_add (dvd_add (dvd_add h1 (dvd_mul_of_dvd_right h2 _))
      (dvd_mul_of_dvd_right h3 _)) (dvd_mul_of_dvd_right h4 _)
  have hmod : plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly %ₘ (X ^ (d + 2) - 1) = 0 :=
    (modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one d)).mpr hdvd
  have hdiv := modByMonic_add_div
    (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly) (X ^ (d + 2) - 1)
  rw [hmod, zero_add, mul_comm] at hdiv
  exact hdiv

private theorem plookupIdentity₂_complete {d : ℕ} {ω β γ : F} (hω : IsPrimitiveRoot ω (d + 2))
    {f : Fin (d + 1) → F} {t : Fin (d + 2) → F} {s : Fin ((d + 1) + d + 2) → F}
    (hden : ∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) :
    X ^ (d + 2) - 1 ∣
      plookupIdentity₂ d ω β γ
        (plookupInterp d ω (Fin.snoc f 0)) (plookupInterp d ω t)
        (plookupInterp d ω (plookupSplitH₁ s)) (plookupInterp d ω (plookupSplitH₂ s))
        (plookupInterp d ω (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)) := by
  rw [dvd_X_pow_sub_one_iff_eval_zero hω]
  intro k
  unfold plookupIdentity₂
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_comp]
  by_cases hlast : k = Fin.last (d + 1)
  · subst hlast
    simp
  · have hklt : k.val < d + 1 := by
      have := k.isLt
      have hne : k.val ≠ d + 1 := fun h => hlast (Fin.ext h)
      omega
    let k' : Fin (d + 1) := ⟨k.val, hklt⟩
    have hk_eq : k = k'.castSucc := Fin.ext rfl
    have hshift : ω * ω ^ k.val = ω ^ k'.succ.val := by rw [← pow_succ', Fin.val_succ]
    rw [hshift, hk_eq]
    simp only [eval_plookupInterp hω, Fin.snoc_castSucc]
    have hstep := plookupGrandProd_step f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ hden k'
    unfold plookupNum plookupDen at hstep
    have hzero :
        plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k'.castSucc *
            (1 + β) * (γ + f k') *
            (γ * (1 + β) + t k'.castSucc + β * t k'.succ) -
          plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k'.succ *
            (γ * (1 + β) + plookupSplitH₁ s k'.castSucc + β * plookupSplitH₁ s k'.succ) *
            (γ * (1 + β) + plookupSplitH₂ s k'.castSucc + β * plookupSplitH₂ s k'.succ) = 0 := by
      linear_combination hstep
    rw [hzero, mul_zero]

/-- **Plookup subgroup Polynomial IOP completeness**: whenever every entry of
`f : Fin (d + 1) → F` lies in `Set.range t` (for `t : Fin (d + 2) → F`) and `ω` is a primitive
`(d + 2)`-th root of unity, there exists a merged sorted vector `s : Fin ((d + 1) + d + 2) → F`
whose Lagrange-interpolated polynomials and grand-product accumulator `Z` satisfy all four Plookup
subgroup identities and exact quotient divisibility for all `(β, γ, v)` with nonzero
denominators. -/
theorem plookupIOP_complete {d : ℕ} {ω : F} (hω : IsPrimitiveRoot ω (d + 2))
    {f : Fin (d + 1) → F} {t : Fin (d + 2) → F} (hf : ∀ i : Fin (d + 1), f i ∈ Set.range t) :
    ∃ s : Fin ((d + 1) + d + 2) → F,
      ∀ (β γ v : F),
        (∀ k : Fin (d + 1), plookupDen (plookupSplitH₁ s) (plookupSplitH₂ s) β γ k ≠ 0) →
        let fPoly := plookupInterp d ω (Fin.snoc f 0)
        let tPoly := plookupInterp d ω t
        let h₁Poly := plookupInterp d ω (plookupSplitH₁ s)
        let h₂Poly := plookupInterp d ω (plookupSplitH₂ s)
        let zPoly := plookupInterp d ω
          (plookupGrandProd f t (plookupSplitH₁ s) (plookupSplitH₂ s) β γ)
        PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly ∧
          plookupQuotPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly * (X ^ (d + 2) - 1) =
            plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly := by
  obtain ⟨s, hs⟩ := exists_plookup_polyIdentity_of_subset hf
  refine ⟨s, fun β γ v hden => ?_⟩
  intro fPoly tPoly h₁Poly h₂Poly zPoly
  have hevalEq : plookupEvalLHS f t β γ = plookupEvalRHS s β γ := by
    rw [← eval₂_plookupLHS, ← eval₂_plookupRHS, hs]
  have hl_ne : ∀ (i k : Fin (d + 2)), i ≠ k →
      (Lagrange.basis Finset.univ (plookupNodes d ω) i).eval (ω ^ k.val) = 0 := fun i k hik =>
    Lagrange.eval_basis_of_ne (v := plookupNodes d ω) hik (Finset.mem_univ k)
  have hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly := by
    refine ⟨?_, plookupIdentity₂_complete hω hden, ?_, ?_⟩
    · rw [dvd_X_pow_sub_one_iff_eval_zero hω]
      intro k
      unfold plookupIdentity₁
      rw [eval_mul, eval_sub, eval_one, eval_plookupInterp hω]
      by_cases hk : k = 0
      · subst hk
        rw [plookupGrandProd_zero, sub_self, mul_zero]
      · rw [hl_ne 0 k (Ne.symm hk), zero_mul]
    · rw [dvd_X_pow_sub_one_iff_eval_zero hω]
      intro k
      unfold plookupIdentity₃
      rw [eval_mul, eval_sub, eval_comp, eval_mul, eval_C, eval_X]
      by_cases hlast : k = Fin.last (d + 1)
      · subst hlast
        have hwrap : ω * ω ^ (Fin.last (d + 1) : Fin (d + 2)).val = ω ^ (0 : Fin (d + 2)).val := by
          simpa [← pow_succ'] using hω.pow_eq_one
        rw [hwrap]
        simp only [h₁Poly, h₂Poly, eval_plookupInterp hω, plookupSplitH₁_last_eq_H₂_zero,
          sub_self, mul_zero]
      · rw [hl_ne (Fin.last (d + 1)) k (Ne.symm hlast), zero_mul]
    · rw [dvd_X_pow_sub_one_iff_eval_zero hω]
      intro k
      unfold plookupIdentity₄
      rw [eval_mul, eval_sub, eval_one, eval_plookupInterp hω]
      by_cases hlast : k = Fin.last (d + 1)
      · subst hlast
        rw [plookupGrandProd_last f t s β γ hevalEq hden, sub_self, mul_zero]
      · rw [hl_ne (Fin.last (d + 1)) k (Ne.symm hlast), zero_mul]
  exact ⟨hchk, plookupQuotPoly_mul_vanishing hchk⟩

/-- **Unconditional subgroup IOP grand-product soundness**: if any five polynomials
`(fPoly, tPoly, h₁Poly, h₂Poly, zPoly)` satisfy `PlookupSubgroupCheck d ω β γ`, then the
induced subgroup evaluation vectors satisfy
`plookupEvalLHS fVal tVal β γ = plookupEvalRHS (plookupGlueS h₁Val h₂Val) β γ` without needing any
nonzero-denominator assumption. -/
theorem plookupIOP_evalEq_of_subgroupCheck {d : ℕ} {ω β γ : F}
    (hω : IsPrimitiveRoot ω (d + 2)) {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hchk : PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    let fVal : Fin (d + 1) → F := fun k => fPoly.eval (ω ^ k.val)
    let tVal : Fin (d + 2) → F := fun k => tPoly.eval (ω ^ k.val)
    let h₁Val : Fin (d + 2) → F := fun k => h₁Poly.eval (ω ^ k.val)
    let h₂Val : Fin (d + 2) → F := fun k => h₂Poly.eval (ω ^ k.val)
    plookupEvalLHS fVal tVal β γ = plookupEvalRHS (plookupGlueS h₁Val h₂Val) β γ := by
  intro fVal tVal h₁Val h₂Val
  rcases hchk with ⟨h1, h2, h3, h4⟩
  rw [dvd_X_pow_sub_one_iff_eval_zero hω] at h1 h2 h3 h4
  have hl_self : ∀ j : Fin (d + 2),
      (Lagrange.basis Finset.univ (plookupNodes d ω) j).eval (ω ^ j.val) = 1 := fun j =>
    Lagrange.eval_basis_self (plookupNodes_injective hω).injOn (Finset.mem_univ j)
  have hz0 : zPoly.eval (ω ^ (0 : Fin (d + 2)).val) = 1 := by
    have h0 := h1 0
    simp only [plookupIdentity₁, eval_mul, eval_sub, eval_one, hl_self 0, one_mul,
      sub_eq_zero] at h0
    exact h0
  have hzL : zPoly.eval (ω ^ (Fin.last (d + 1) : Fin (d + 2)).val) = 1 := by
    have hL := h4 (Fin.last (d + 1))
    simp only [plookupIdentity₄, eval_mul, eval_sub, eval_one, hl_self (Fin.last (d + 1)),
      one_mul, sub_eq_zero] at hL
    exact hL
  have hoverlap : h₁Val (Fin.last (d + 1)) = h₂Val 0 := by
    have hL := h3 (Fin.last (d + 1))
    have hwrap : ω * ω ^ (Fin.last (d + 1) : Fin (d + 2)).val = ω ^ (0 : Fin (d + 2)).val := by
      simpa [← pow_succ'] using hω.pow_eq_one
    simp only [plookupIdentity₃, eval_mul, eval_sub, eval_comp, eval_C, eval_X,
      hl_self (Fin.last (d + 1)), one_mul, hwrap, sub_eq_zero] at hL
    exact hL
  have hstep : ∀ k : Fin (d + 1),
      zPoly.eval (ω ^ k.castSucc.val) * plookupNum fVal tVal β γ k =
        zPoly.eval (ω ^ k.succ.val) * plookupDen h₁Val h₂Val β γ k := fun k => by
    have hk := h2 k.castSucc
    unfold plookupIdentity₂ at hk
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_comp] at hk
    have hne : ω ^ k.castSucc.val - ω ^ (d + 1) ≠ 0 := fun h0 => by
      have h1 := hω.pow_inj k.castSucc.isLt (by omega : d + 1 < d + 2) (sub_eq_zero.mp h0)
      exact Nat.ne_of_lt k.isLt (by simpa [Fin.val_castSucc] using h1)
    have hzero := (mul_eq_zero.mp hk).resolve_left hne
    have hshift : ω * ω ^ k.castSucc.val = ω ^ k.succ.val := by
      rw [← pow_succ', Fin.val_castSucc, Fin.val_succ]
    rw [hshift] at hzero
    unfold plookupNum plookupDen
    dsimp only [fVal, tVal, h₁Val, h₂Val]
    simp only [Fin.val_castSucc] at hzero ⊢
    linear_combination hzero
  rw [← prod_plookupNum_eq_evalLHS, ← prod_plookupDen_eq_evalRHS_glue hoverlap]
  exact prod_eq_of_grandProd_step (z := fun m : Fin (d + 2) => zPoly.eval (ω ^ m.val)) hz0 hzL hstep

/-- **Subgroup aggregation soundness**: if `PlookupSubgroupCheck` fails (at least one of the four
identities does not vanish on `H`), then the random-power linear combination `plookupAggPoly` is
divisible by `X ^ (d + 2) - 1` with probability at most `3 / |F|` over uniform `v : F`. -/
theorem toOuterMeasure_plookupAgg_dvd_le [Fintype F] {d : ℕ} {ω β γ : F}
    (hω : IsPrimitiveRoot ω (d + 2)) {fPoly tPoly h₁Poly h₂Poly zPoly : F[X]}
    (hbad : ¬ PlookupSubgroupCheck d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {v : F | X ^ (d + 2) - 1 ∣
          plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly} ≤
      (3 : ℝ≥0∞) / Fintype.card F := by
  have hex : ∃ k : Fin (d + 2),
      (plookupIdentity₁ d ω zPoly).eval (ω ^ k.val) ≠ 0 ∨
      (plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly).eval (ω ^ k.val) ≠ 0 ∨
      (plookupIdentity₃ d ω h₁Poly h₂Poly).eval (ω ^ k.val) ≠ 0 ∨
      (plookupIdentity₄ d ω zPoly).eval (ω ^ k.val) ≠ 0 := by
    by_contra h
    push Not at h
    exact hbad ⟨(dvd_X_pow_sub_one_iff_eval_zero hω _).mpr fun k => (h k).1,
      (dvd_X_pow_sub_one_iff_eval_zero hω _).mpr fun k => (h k).2.1,
      (dvd_X_pow_sub_one_iff_eval_zero hω _).mpr fun k => (h k).2.2.1,
      (dvd_X_pow_sub_one_iff_eval_zero hω _).mpr fun k => (h k).2.2.2⟩
  obtain ⟨k, hk⟩ := hex
  let c0 := (plookupIdentity₁ d ω zPoly).eval (ω ^ k.val)
  let c1 := (plookupIdentity₂ d ω β γ fPoly tPoly h₁Poly h₂Poly zPoly).eval (ω ^ k.val)
  let c2 := (plookupIdentity₃ d ω h₁Poly h₂Poly).eval (ω ^ k.val)
  let c3 := (plookupIdentity₄ d ω zPoly).eval (ω ^ k.val)
  let R : F[X] := C c0 + C c1 * X + C c2 * X ^ 2 + C c3 * X ^ 3
  have hR_ne : R ≠ 0 := fun h0 => by
    have hc : ∀ j, R.coeff j = 0 := fun j => by rw [h0, coeff_zero]
    rcases hk with h | h | h | h
    · exact h (by simpa [R, coeff_C, coeff_X] using hc 0)
    · exact h (by simpa [R, coeff_C, coeff_X] using hc 1)
    · exact h (by simpa [R, coeff_C, coeff_X] using hc 2)
    · exact h (by simpa [R, coeff_C, coeff_X] using hc 3)
  have hR_deg : R.natDegree ≤ 3 := by
    dsimp only [R]
    nat_degree
  simpa using PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq (p := R) (q := 0) (d := 3)
    hR_ne hR_deg (by simp)
    (S := {v : F | X ^ (d + 2) - 1 ∣
      plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly})
    fun v hv => by
      have hev := (dvd_X_pow_sub_one_iff_eval_zero hω _).mp hv k
      simp only [plookupAggPoly, eval_add, eval_mul, eval_C] at hev
      simp only [R, eval_add, eval_mul, eval_C, eval_X, eval_pow, eval_zero]
      linear_combination hev

/-- **Subgroup quotient-check soundness at a random point `ζ : F`**: whenever
`plookupAggPoly ≠ qPoly * (X ^ (d + 2) - 1)` (in particular whenever `X ^ (d + 2) - 1` does not
divide `plookupAggPoly`), the evaluation check
`plookupAggPoly(ζ) = qPoly(ζ) * (ζ ^ (d + 2) - 1)` holds with probability at most `maxDeg / |F|`. -/
theorem toOuterMeasure_plookupQuot_eval_eq_le [Fintype F] {d maxDeg : ℕ}
    {ω β γ v : F} {fPoly tPoly h₁Poly h₂Poly zPoly qPoly : F[X]}
    (hne : plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly ≠
      qPoly * (X ^ (d + 2) - 1))
    (hdegL : (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).natDegree ≤ maxDeg)
    (hdegR : (qPoly * (X ^ (d + 2) - 1)).natDegree ≤ maxDeg) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {ζ : F | (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
          qPoly.eval ζ * (ζ ^ (d + 2) - 1)} ≤
      (maxDeg : ℝ≥0∞) / Fintype.card F :=
  PMF.toOuterMeasure_uniformOfFintype_le_of_eval_eq
    (p := plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly)
    (q := qPoly * (X ^ (d + 2) - 1)) (d := maxDeg) hne hdegL hdegR
    (S := {ζ : F | (plookupAggPoly d ω β γ v fPoly tPoly h₁Poly h₂Poly zPoly).eval ζ =
      qPoly.eval ζ * (ζ ^ (d + 2) - 1)})
    fun ζ hζ => by simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using hζ

end SubgroupIOP

end Cslib.Crypto.Protocols.Plookup
