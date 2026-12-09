/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.Plookup.SubgroupIOP
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for Plookup Bivariate Core and Multiplicative-Subgroup Polynomial IOP

External-module non-vacuity and sharpness witnesses for `CslibFrontier.Crypto.Protocols.Plookup`
and `CslibFrontier.Crypto.Protocols.Plookup.SubgroupIOP`:

1. Sharpness of the `|t| ≥ 2` guard on `ZMod 7`: a length-1 table `t = ![0]` has `0` consecutive
   pairs, so the naive length-1 Plookup identity holds for `f = ![5]` and `s = ![5, 5]` even though
   `5 ∉ Set.range t`.
2. Concrete `< 1` regime witness over `ZMod 13` with `d = 1`, `n = 2`, primitive 3rd root of unity
   `ω = 3` (`3 ^ 3 = 1`), table `t = ![1, 3, 5]`, valid witness `f = ![3, 1]`, merged vector
   `s = ![1, 1, 3, 3, 5]`, and invalid witness `fBad = ![2, 1]`: jointly certifies
   `plookup_polyIdentity_iff`, `plookupIOP_complete`, `plookupIOP_evalEq_of_subgroupCheck`,
   `toOuterMeasure_plookupEval_eq_le` (`8 / 13 < 1`), `toOuterMeasure_plookupAgg_dvd_le`
   (`3 / 13 < 1`), and `toOuterMeasure_plookupQuot_eval_eq_le` (`7 / 13 < 1`).
-/

open Polynomial Finset Cslib Cslib.Probability Cslib.Crypto.Protocols.Plookup
open scoped BigOperators ENNReal

/-- Sharpness of the `|t| ≥ 2` guard: for a length-1 table `t = ![0] : Fin 1 → ZMod 7`, there are
`0` consecutive table pairs, so the naive length-1 Plookup identity holds for `f = ![5]` and
`s = ![5, 5]` even though `5 ∉ Set.range t`. -/
example :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let f : Fin 1 → ZMod 7 := ![5]
    let t : Fin 1 → ZMod 7 := ![0]
    let s : Fin 2 → ZMod 7 := ![5, 5]
    (C (1 + X)) ^ 1 *
        (∏ i : Fin 1, (X + C (C (f i)))) *
        (∏ _j : Fin 0, (1 : (ZMod 7)[X][X])) =
      (∏ k : Fin 1, plookupPairPoly (s k.castSucc) (s k.succ)) ∧
      ∃ i : Fin 1, f i ∉ Set.range t := by
  intro _ f t s
  refine ⟨?_, 0, ?_⟩
  · simp only [pow_one, Fin.prod_univ_one, Fin.prod_univ_zero, mul_one, f, s,
      plookupPairPoly, map_add, map_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rintro ⟨j, hj⟩
    fin_cases j
    exact absurd hj (by decide)

/-- Concrete `< 1` regime witness over `ZMod 13` with `d = 1`, primitive 3rd root `ω = 3`,
table `t = ![1, 3, 5]`, valid witness `f = ![3, 1]`, merged vector `s = ![1, 1, 3, 3, 5]`,
and invalid witness `fBad = ![2, 1]`. -/
example :
    let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    let t : Fin 3 → ZMod 13 := ![1, 3, 5]
    let f : Fin 2 → ZMod 13 := ![3, 1]
    let s : Fin 5 → ZMod 13 := ![1, 1, 3, 3, 5]
    let fBad : Fin 2 → ZMod 13 := ![2, 1]
    IsPrimitiveRoot (3 : ZMod 13) 3 ∧
      plookupLHS f t = plookupRHS (n := 2) (d := 1) s ∧
      (∀ i : Fin 2, f i ∈ Set.range t) ∧
      ((PMF.uniformOfFintype (ZMod 13 × ZMod 13)).toOuterMeasure
          {p : ZMod 13 × ZMod 13 |
            plookupEvalLHS fBad t p.1 p.2 = plookupEvalRHS (n := 2) (d := 1) s p.1 p.2} ≤
        (8 : ℝ≥0∞) / 13 ∧ (8 : ℝ≥0∞) / 13 < 1) ∧
      (∃ s' : Fin 5 → ZMod 13,
        ∀ β γ : ZMod 13,
          (∀ k : Fin 2, plookupDen (plookupSplitH₁ s') (plookupSplitH₂ s') β γ k ≠ 0) →
          let fPoly := plookupInterp 1 (3 : ZMod 13) (Fin.snoc f 0)
          let tPoly := plookupInterp 1 (3 : ZMod 13) t
          let h₁Poly := plookupInterp 1 (3 : ZMod 13) (plookupSplitH₁ s')
          let h₂Poly := plookupInterp 1 (3 : ZMod 13) (plookupSplitH₂ s')
          let zPoly := plookupInterp 1 (3 : ZMod 13)
            (plookupGrandProd f t (plookupSplitH₁ s') (plookupSplitH₂ s') β γ)
          PlookupSubgroupCheck 1 (3 : ZMod 13) β γ fPoly tPoly h₁Poly h₂Poly zPoly ∧
            plookupEvalLHS (fun k : Fin 2 => fPoly.eval ((3 : ZMod 13) ^ k.val))
              (fun k : Fin 3 => tPoly.eval ((3 : ZMod 13) ^ k.val)) β γ =
            plookupEvalRHS
              (plookupGlueS (fun k : Fin 3 => h₁Poly.eval ((3 : ZMod 13) ^ k.val))
                (fun k : Fin 3 => h₂Poly.eval ((3 : ZMod 13) ^ k.val))) β γ) ∧
      ((PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
          {v : ZMod 13 | X ^ 3 - 1 ∣
            plookupAggPoly 1 (3 : ZMod 13) 0 0 v 0 0 0 0 0} ≤
        (3 : ℝ≥0∞) / 13 ∧ (3 : ℝ≥0∞) / 13 < 1) ∧
      ((PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
          {ζ : ZMod 13 |
            (plookupAggPoly 1 (3 : ZMod 13) 0 0 0 0 0 0 0 0).eval ζ =
              (0 : (ZMod 13)[X]).eval ζ * (ζ ^ 3 - 1)} ≤
        (7 : ℝ≥0∞) / 13 ∧ (7 : ℝ≥0∞) / 13 < 1) := by
  intro _ t f s fBad
  have hω : IsPrimitiveRoot (3 : ZMod 13) 3 :=
    IsPrimitiveRoot.mk_of_lt (3 : ZMod 13) (by decide) (by decide) fun l hl1 hl2 => by
      interval_cases l <;> decide
  have hf : ∀ i : Fin 2, f i ∈ Set.range t := fun i => by
    fin_cases i
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  have hid : plookupLHS f t = plookupRHS (n := 2) (d := 1) s := by
    simp only [plookupLHS, plookupRHS, plookupPairPoly, Fin.prod_univ_succ, Fin.prod_univ_zero,
      mul_one, f, t, s, Fin.castSucc_zero, Fin.castSucc_succ, Matrix.cons_val_zero,
      Matrix.cons_val_succ, map_add, map_one]
    ring
  have hbad : ∃ i : Fin 2, fBad i ∉ Set.range t := ⟨0, by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)⟩
  obtain ⟨s', hs'⟩ := plookupIOP_complete hω hf
  have hchk0 : ¬ PlookupSubgroupCheck 1 (3 : ZMod 13) 0 0 0 0 0 0 0 := fun hchk => by
    rcases hchk with ⟨h1, _, _, _⟩
    have hdiv : Lagrange.nodal Finset.univ (plookupNodes 1 (3 : ZMod 13)) ∣
        plookupIdentity₁ 1 (3 : ZMod 13) 0 := by
      rwa [nodal_plookupSubgroup hω]
    have hev := (Lagrange.nodal_dvd_iff_eval_eq_zero (fun _ _ _ _ hij =>
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h =>
        hij (plookupNodes_injective hω h)))).mp hdiv 0 (Finset.mem_univ 0)
    have hl0 : (Lagrange.basis Finset.univ (plookupNodes 1 (3 : ZMod 13)) 0).eval
        (plookupNodes 1 (3 : ZMod 13) 0) = 1 :=
      Lagrange.eval_basis_self (plookupNodes_injective hω).injOn (Finset.mem_univ 0)
    rw [plookupIdentity₁, eval_mul, eval_sub, eval_zero, eval_one, hl0, one_mul, zero_sub,
      neg_eq_zero] at hev
    exact one_ne_zero hev
  have hagg_ne : plookupAggPoly 1 (3 : ZMod 13) 0 0 0 0 0 0 0 0 ≠ 0 * (X ^ 3 - 1) := fun h0 => by
    have hev := congrArg (eval (plookupNodes 1 (3 : ZMod 13) 0)) h0
    have hl0 : (Lagrange.basis Finset.univ (plookupNodes 1 (3 : ZMod 13)) 0).eval
        (plookupNodes 1 (3 : ZMod 13) 0) = 1 :=
      Lagrange.eval_basis_self (plookupNodes_injective hω).injOn (Finset.mem_univ 0)
    rw [eval_plookupAggPoly, zero_mul, eval_zero] at hev
    simp only [hl0, eval_zero, zero_sub, mul_neg, mul_one, zero_mul, neg_zero, add_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), neg_eq_zero] at hev
    exact one_ne_zero hev
  have hagg_deg : (plookupAggPoly 1 (3 : ZMod 13) 0 0 0 0 0 0 0 0).natDegree ≤ 7 :=
    natDegree_plookupAggPoly_le hω 0 0 0 (by simp) (by simp) (by simp) (by simp) (by simp)
  have hlt13 : ∀ k : ℕ, k < 13 → ((k : ℝ≥0∞) / 13 < 1) := fun k hk => by
    rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
    exact_mod_cast hk
  have hsz : (PMF.uniformOfFintype (ZMod 13 × ZMod 13)).toOuterMeasure
      {p : ZMod 13 × ZMod 13 |
        plookupEvalLHS fBad t p.1 p.2 = plookupEvalRHS (n := 2) (d := 1) s p.1 p.2} ≤
      (8 : ℝ≥0∞) / 13 := by
    simpa only [ZMod.card, Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat] using
      toOuterMeasure_plookupEval_eq_le hbad s
  have hagg : (PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
      {v : ZMod 13 | X ^ 3 - 1 ∣ plookupAggPoly 1 (3 : ZMod 13) 0 0 v 0 0 0 0 0} ≤
      (3 : ℝ≥0∞) / 13 := by
    simpa only [ZMod.card, Nat.cast_ofNat] using toOuterMeasure_plookupAgg_dvd_le hω hchk0
  have hquot : (PMF.uniformOfFintype (ZMod 13)).toOuterMeasure
      {ζ : ZMod 13 |
        (plookupAggPoly 1 (3 : ZMod 13) 0 0 0 0 0 0 0 0).eval ζ =
          (0 : (ZMod 13)[X]).eval ζ * (ζ ^ 3 - 1)} ≤ (7 : ℝ≥0∞) / 13 := by
    simpa only [ZMod.card, Nat.cast_ofNat] using
      toOuterMeasure_plookupQuot_eval_eq_le (maxDeg := 7) hagg_ne hagg_deg (by simp)
  exact ⟨hω, hid, hf,
    ⟨hsz, hlt13 8 (by decide)⟩,
    ⟨s', fun β γ hden => ⟨(hs' β γ 0 hden).1,
      plookupIOP_evalEq_of_subgroupCheck hω (hs' β γ 0 hden).1⟩⟩,
    ⟨hagg, hlt13 3 (by decide)⟩,
    ⟨hquot, hlt13 7 (by decide)⟩⟩
