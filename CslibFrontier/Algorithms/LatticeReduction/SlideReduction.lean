/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.SlideReductionLift
import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Tactic.LinarithCast

/-!
# Gama–Nguyen and Aggarwal–Li–Nguyen slide reduction

This module formalizes blockwise slide reduction and its structural SVP/HSVP approximation bounds
and algorithmic convergence following [AggarwalLiNguyenStephensDavidowitz2019] (reviewing and
generalizing Gama and Nguyen, STOC 2008). See `SlideReductionBlocks` for Hermite's constant,
projected blocks `projBlock`, reversed dual bases `revDualFamily`, Fact 2.1, and Lemma 2.2, and
see `SlideReductionLift` for `blockLift`, `IsBlockUpdate`, `slideDetPotential`, `IsDualSwapStep`,
and `slideSwapCount_le`.

Note on dual reduction: in `[AggarwalLiNguyenStephensDavidowitz2019]` (§2.3, p. 8), the full
`δ`-DSVP-reduced predicate additionally bundles `1/3`-LLL-reducedness of the dual block solely to
bound intermediate bit-sizes; all geometric approximation guarantees and potential-decrease bounds
use only the dual-SVP condition `IsDualSVPReduced`, which we keep separate here (see `IsReduced` /
`IsSizeReduced` in `Reduced.lean` for LLL/size reduction).

## Main definitions

* `Cslib.Algorithms.LatticeReduction.IsPrimalBlockSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsDualBlockReduced`,
  `Cslib.Algorithms.LatticeReduction.IsSlideReduced`: Gama–Nguyen blockwise `δ`-slide reduction
  (§2.3, Appendix A).
* `Cslib.Algorithms.LatticeReduction.IsSmallSlideReduced`: generalized `(δ, k)`-slide reduction for
  `n = k + q ≤ 2k` (§3, Definition 3.1).
* `Cslib.Algorithms.LatticeReduction.IsGenSlideReduced`: generalized `(δ, k)`-slide reduction for
  `n = pk + q ≥ 2k` (§4, Definition 4.1).
* `Cslib.Algorithms.LatticeReduction.BlockSVPOracle`,
  `Cslib.Algorithms.LatticeReduction.slideReduce`,
  `Cslib.Algorithms.LatticeReduction.exactBlockSVPOracle`: block-SVP oracle specification,
  iterative slide-reduction algorithm, and existence of exact rank-`k` block oracles.

## Main results

* `Cslib.Algorithms.LatticeReduction.IsSlideReduced.norm_gramSchmidt_chain`,
  `Cslib.Algorithms.LatticeReduction.IsSlideReduced.blockDet_chain`,
  `Cslib.Algorithms.LatticeReduction.IsSlideReduced.isHSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsSlideReduced.isSVPReduced`: telescopic Gram–Schmidt and
  block-determinant chains, Hermite-factor bound `(δ² γ_k)^{(n-1)/(2(k-1))}`, and SVP
  approximation factor `δ (δ² γ_k)^{(n-k)/(k-1)}` (Gama–Nguyen Theorem 1; Theorem A.1).
* `Cslib.Algorithms.LatticeReduction.IsSmallSlideReduced.minimum_projBlock_le`: sublinear SVP
  approximation bound for `k + 2 ≤ n ≤ 2k` (Theorem 3.2).
* `Cslib.Algorithms.LatticeReduction.IsGenSlideReduced.isHSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsGenSlideReduced.isSVPReduced_of_lt`: generalized HSVP and
  gap-SVP bounds for `n = pk + q ≥ 2k` (Theorem 4.2, eqs. (5)–(6)).
* `Cslib.Algorithms.LatticeReduction.slideSwapCount_le`,
  `Cslib.Algorithms.LatticeReduction.slideReduce_isSlideReduced_of_integral`,
  `Cslib.Algorithms.LatticeReduction.slideReduce_exists_isSlideReduced`: polynomial dual-swap count
  and slide-reduction termination guarantees for integral-Gram and arbitrary real lattices.
* `Cslib.Algorithms.LatticeReduction.mordell_inequality_dvd`,
  `Cslib.Algorithms.LatticeReduction.mordell_inequality`: Mordell's inequality
  `γ_n ≤ γ_k^{(n-1)/(k-1)}` for `2 ≤ k ≤ n` (§4, p. 14).

## References

* [D. Aggarwal, J. Li, P. Q. Nguyen, and N. Stephens-Davidowitz, *Slide Reduction,
  Revisited—Filling the Gaps in SVP Approximation*][AggarwalLiNguyenStephensDavidowitz2019]
-/

public section

namespace Cslib.Algorithms.LatticeReduction

open InnerProductSpace Module ZLattice
open scoped RealInnerProductSpace

/-! ### 4. Slide reduction predicates and structural SVP/HSVP approximation theorems -/

section SlideReductionStruct

private theorem eta_sq_eq (δ : ℝ) (_hδ : 0 ≤ δ) {k : ℕ} (hk : 0 < k) :
    (δ * Real.sqrt (hermiteConstant k)) ^ 2 = δ ^ 2 * hermiteConstant k := by
  rw [mul_pow, Real.sq_sqrt (hermiteConstant_pos hk).le]

private theorem eta_rpow_two (δ : ℝ) (hδ : 0 ≤ δ) {k : ℕ} (hk : 0 < k) (x : ℝ) :
    (δ * Real.sqrt (hermiteConstant k)) ^ (2 * x) = (δ ^ 2 * hermiteConstant k) ^ x := by
  rw [Real.rpow_mul (mul_nonneg hδ (Real.sqrt_nonneg _)), Real.rpow_two, eta_sq_eq δ hδ hk]

private theorem one_le_delta_sq_mul_hermite {δ : ℝ} (hδ : 1 ≤ δ) {k : ℕ} (hk : 0 < k) :
    1 ≤ δ ^ 2 * hermiteConstant k := by
  have h1 : (1 : ℝ) ≤ δ ^ 2 := one_le_pow₀ hδ
  exact one_le_mul_of_one_le_of_one_le h1 (one_le_hermiteConstant hk)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family `b : Fin n → E` has `δ`-SVP-reduced primal blocks of size `k` if every contiguous
projected block `B_{[i*k .. (i+1)*k)}` (`0 < k`) is `δ`-SVP-reduced. -/
@[expose] def IsPrimalBlockSVPReduced (k : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop :=
  ∀ i : ℕ, 0 < k → (hi : (i + 1) * k ≤ n) →
    IsSVPReduced δ (projBlock b (i * k) k (by rw [Nat.add_one_mul] at hi; omega))

/-- A family `b : Fin n → E` has `δ`-dual-SVP-reduced dual blocks of size `k` if every shifted
projected block `B_{[i*k+1 .. (i+1)*k+1)}` (`0 < k`) is `δ`-dual-SVP-reduced. -/
@[expose] def IsDualBlockReduced (k : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop :=
  ∀ i : ℕ, 0 < k → (hi : (i + 1) * k + 1 ≤ n) →
    IsDualSVPReduced δ (projBlock b (i * k + 1) k (by rw [Nat.add_one_mul] at hi; omega))

/-- Gama–Nguyen blockwise `(δ, k)`-slide reduction (`[AggarwalLiNguyenStephensDavidowitz2019]`,
§2.3 and Appendix A): `b : Fin n → E` is `ℝ`-linearly independent, every primal block
`B_{[ik..(i+1)k)}` is `δ`-SVP-reduced, and every dual block `B_{[ik+1..(i+1)k+1)}` is
`δ`-dual-SVP-reduced. -/
structure IsSlideReduced (k : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop where
  /-- The basis vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ b
  /-- All primal blocks `B_{[ik..(i+1)k)}` are `δ`-SVP-reduced. -/
  primalBlocks : IsPrimalBlockSVPReduced k δ b
  /-- All dual blocks `B_{[ik+1..(i+1)k+1)}` are `δ`-dual-SVP-reduced. -/
  dualBlocks : IsDualBlockReduced k δ b

theorem IsSlideReduced.one_le {k : ℕ} {δ : ℝ} {n : ℕ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 0 < k) (hkn : k ≤ n) : 1 ≤ δ :=
  (hb.primalBlocks 0 hk (by simpa using hkn)).one_le
    (linearIndependent_projBlock hb.linearIndependent _)

theorem IsSlideReduced.pos {k : ℕ} {δ : ℝ} {n : ℕ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 0 < k) (hkn : k ≤ n) : 0 < δ :=
  lt_of_lt_of_le zero_lt_one (hb.one_le hk hkn)

theorem IsSlideReduced.mono {k : ℕ} {δ δ' : ℝ} {n : ℕ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hδ : δ ≤ δ') : IsSlideReduced k δ' b :=
  { linearIndependent := hb.linearIndependent
    primalBlocks := fun i hk hi => (hb.primalBlocks i hk hi).mono hδ
    dualBlocks := fun i hk hi => (hb.dualBlocks i hk hi).mono hδ }

private theorem projBlock_congr_eq {n a₁ a₂ l : ℕ} (b : Fin n → E) (ha : a₁ = a₂)
    (h₁ : a₁ + l ≤ n) (h₂ : a₂ + l ≤ n) :
    projBlock b a₁ l h₁ = projBlock b a₂ l h₂ := by
  subst ha
  rfl

/-- Dropping the first `k`-block preserves `IsSlideReduced k δ`. -/
theorem IsSlideReduced.tail {k m n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hkm : k + m ≤ n) :
    IsSlideReduced k δ (projBlock b k m hkm) := by
  refine ⟨linearIndependent_projBlock hb.linearIndependent hkm, ?_, ?_⟩
  · intro i hk hi
    rw [projBlock_projBlock b hkm (by nlinarith),
      projBlock_congr_eq b (show k + i * k = (i + 1) * k by ring) (by nlinarith) (by nlinarith)]
    exact hb.primalBlocks (i + 1) hk (by nlinarith)
  · intro i hk hi
    rw [projBlock_projBlock b hkm (by nlinarith),
      projBlock_congr_eq b (show k + (i * k + 1) = (i + 1) * k + 1 by ring)
        (by nlinarith) (by nlinarith)]
    exact hb.dualBlocks (i + 1) hk (by nlinarith)

/-- Shifting by `d` into a `(p * k)`-suffix whose shifted blocks satisfy primal SVP and dual DSVP
reduction yields `IsSlideReduced k δ (projBlock b d (p * k) _)`. -/
theorem isSlideReduced_projBlock_of_shift {k d p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hdp : d + p * k ≤ n)
    (hp : ∀ i : ℕ, 0 < k → (hi : i < p) →
      IsSVPReduced δ (projBlock b (d + i * k) k
        (by have := Nat.mul_le_mul_right k hi; rw [Nat.add_one_mul] at this; omega)))
    (hd : ∀ i : ℕ, (hk0 : 0 < k) → (hi : i + 1 < p) →
      IsDualSVPReduced δ (projBlock b (d + i * k + 1) k
        (by
          have := Nat.mul_le_mul_right k hi
          rw [Nat.add_one_mul, Nat.add_one_mul] at this
          omega))) :
    IsSlideReduced k δ (projBlock b d (p * k) hdp) := by
  refine ⟨linearIndependent_projBlock hli hdp, ?_, ?_⟩
  · intro i hk hi
    have hi' : i * k + k ≤ p * k := by rw [← Nat.add_one_mul]; exact hi
    have hip : i < p := Nat.lt_of_mul_lt_mul_right (show i * k < p * k by omega)
    rw [projBlock_projBlock b hdp hi']
    exact hp i hk hip
  · intro i hk hi
    have hi' : i * k + k + 1 ≤ p * k := by rw [Nat.add_one_mul] at hi; exact hi
    have hip : i + 1 < p :=
      Nat.lt_of_mul_lt_mul_right (show (i + 1) * k < p * k by omega)
    rw [projBlock_projBlock b hdp (by omega),
      projBlock_congr_eq b (show d + (i * k + 1) = d + i * k + 1 by ring)
        (by omega) (by omega)]
    exact hd i hk hip

/-- Any prefix `B_{[0..k+1)}` of a `δ`-slide-reduced family (`k ≥ 1`) is
`δ · √(γ_k)`-twin-reduced. -/
theorem IsSlideReduced.twinReduced_head {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 0 < k) (hkn : k + 1 ≤ n) :
    IsTwinReduced (δ * Real.sqrt (hermiteConstant k)) (projBlock b 0 (k + 1) (by omega)) := by
  have hδ : 0 ≤ δ := (hb.pos hk (by omega)).le
  refine ⟨linearIndependent_projBlock hb.linearIndependent (by omega), ?_, ?_⟩
  · rw [projBlock_projBlock b (by omega) (by omega),
      projBlock_congr_eq b (show 0 + 0 = 0 * k by omega) (by omega) (by omega)]
    exact (hb.primalBlocks 0 hk
      (by simp only [zero_add, one_mul]; exact Nat.le_of_succ_le hkn)).isHSVPReduced hδ
      (linearIndependent_projBlock hb.linearIndependent _)
  · rw [projBlock_projBlock b (by omega) (by omega),
      projBlock_congr_eq b (show 0 + 1 = 0 * k + 1 by omega) (by omega) (by omega)]
    exact (hb.dualBlocks 0 hk (by simpa using hkn)).isDualHSVPReduced hδ

/-- Single-block Gram–Schmidt bound: `‖b 0‖ ≤ (δ² γ_k)^{k/(k-1)} · ‖b*_k‖`. -/
theorem IsSlideReduced.norm_zero_le_gramSchmidt {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    ‖b ⟨0, by omega⟩‖ ≤
      (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
        ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ := by
  have hk0 : 0 < k := by omega
  have hδ : 0 ≤ δ := (hb.pos hk0 (by omega)).le
  have htw := (hb.twinReduced_head hk0 hkn).norm_zero_le hk
  have hb0 : projBlock b 0 (k + 1) (by omega) 0 = b ⟨0, by omega⟩ := by
    rw [projBlock_zero]; rfl
  have hgs : gramSchmidt ℝ (projBlock b 0 (k + 1) (by omega)) ⟨k, Nat.lt_succ_self k⟩ =
      gramSchmidt ℝ b ⟨k, by omega⟩ := by
    rw [gramSchmidt_projBlock]
    simp
  rw [hb0, hgs, show 2 * (k : ℝ) / ((k : ℝ) - 1) = 2 * ((k : ℝ) / ((k : ℝ) - 1)) by ring,
    eta_rpow_two δ hδ hk0] at htw
  exact htw

/-- Telescopic Gram–Schmidt norm ratio (`Theorem A.1`, eq. (7)):
`‖b 0‖ ≤ (δ² γ_k)^{(ik)/(k-1)} · ‖b*_{ik}‖` whenever `i * k < n`. -/
theorem IsSlideReduced.norm_gramSchmidt_chain {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) :
    ∀ {i : ℕ} (hi : i * k < n),
      ‖b ⟨0, Nat.zero_lt_of_lt hi⟩‖ ≤
        (δ ^ 2 * hermiteConstant k) ^ (((i * k : ℕ) : ℝ) / ((k : ℝ) - 1)) *
          ‖gramSchmidt ℝ b ⟨i * k, hi⟩‖ := by
  intro i
  induction i generalizing n b with
  | zero =>
    intro hi
    have hi0 : 0 < n := by simpa using hi
    have hfin : (⟨0 * k, hi⟩ : Fin n) = ⟨0, hi0⟩ := Fin.ext (Nat.zero_mul k)
    rw [hfin, gramSchmidt_mk_zero b hi0, show ((0 * k : ℕ) : ℝ) / ((k : ℝ) - 1) = 0 by simp,
      Real.rpow_zero, one_mul]
  | succ i ih =>
    intro hi
    have hki : k + i * k < n := by rw [add_comm, ← Nat.add_one_mul]; exact hi
    have hkn : k + 1 ≤ n := by omega
    have h1 := hb.norm_zero_le_gramSchmidt hk hkn
    have htail := ih (hb.tail (m := n - k) (by omega)) (by omega : i * k < n - k)
    have hgs0 : projBlock b k (n - k) (by omega) ⟨0, by omega⟩ =
        gramSchmidt ℝ b ⟨k, by omega⟩ := by
      rw [← gramSchmidt_mk_zero (projBlock b k (n - k) (by omega)) (by omega),
        gramSchmidt_projBlock]
      simp
    have hgsi : gramSchmidt ℝ (projBlock b k (n - k) (by omega)) ⟨i * k, by omega⟩ =
        gramSchmidt ℝ b ⟨(i + 1) * k, hi⟩ := by
      rw [gramSchmidt_projBlock]
      congr 1
      ext
      simp only
      ring
    rw [hgs0, hgsi] at htail
    have hk0 : 0 < k := by omega
    have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
      lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite (hb.one_le hk0 (by omega)) hk0)
    calc ‖b ⟨0, Nat.zero_lt_of_lt hi⟩‖
        ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
            ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ := h1
      _ ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
            ((δ ^ 2 * hermiteConstant k) ^ (((i * k : ℕ) : ℝ) / ((k : ℝ) - 1)) *
              ‖gramSchmidt ℝ b ⟨(i + 1) * k, hi⟩‖) := by
          gcongr
      _ = (δ ^ 2 * hermiteConstant k) ^ ((((i + 1) * k : ℕ) : ℝ) / ((k : ℝ) - 1)) *
            ‖gramSchmidt ℝ b ⟨(i + 1) * k, hi⟩‖ := by
          rw [← mul_assoc, ← Real.rpow_add h1pos]
          congr 2
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring

/-- **Theorem A.1, Eq. (7)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (p. 18): for a projected
suffix `B_{[d..d+m)}` that is `(δ, k)`-slide-reduced (`k ≥ 2`),
`‖b*_d‖ ≤ (δ² γ_k)^{(ik)/(k-1)} · ‖b*_{d+ik}‖`. -/
theorem norm_gramSchmidt_projBlock_chain {k d m n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hdm : d + m ≤ n) (hb : IsSlideReduced k δ (projBlock b d m hdm)) (hk : 2 ≤ k)
    {i : ℕ} (hi : i * k < m) :
    ‖gramSchmidt ℝ b ⟨d, by omega⟩‖ ≤
      (δ ^ 2 * hermiteConstant k) ^ (((i * k : ℕ) : ℝ) / ((k : ℝ) - 1)) *
        ‖gramSchmidt ℝ b ⟨d + i * k, by omega⟩‖ := by
  have hc := hb.norm_gramSchmidt_chain hk hi
  have h0 : projBlock b d m hdm ⟨0, Nat.zero_lt_of_lt hi⟩ = gramSchmidt ℝ b ⟨d, by omega⟩ := by
    rw [← gramSchmidt_mk_zero (projBlock b d m hdm) (Nat.zero_lt_of_lt hi), gramSchmidt_projBlock]
    simp
  have hi' : gramSchmidt ℝ (projBlock b d m hdm) ⟨i * k, hi⟩ =
      gramSchmidt ℝ b ⟨d + i * k, by omega⟩ := by
    rw [gramSchmidt_projBlock]
  rwa [h0, hi'] at hc

private theorem blockDet_step_zero_mid {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (h2k : 2 * k ≤ n) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (k - 1) (by omega)))) ≤
        (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / 2) *
          ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ ^ (k - 1) ∧
      ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ ^ k ≤
        (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / 2) *
          ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b k k (by omega)))) := by
  have hk0 : 0 < k := by omega
  have hδ : 0 ≤ δ := (hb.pos hk0 (by omega)).le
  have htw := twinReduced_pow_bounds (hb.twinReduced_head hk0 (by omega)) hk
  have heta : (δ * Real.sqrt (hermiteConstant k)) ^ k =
      (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast (δ * _)]
    conv_lhs => rw [show (k : ℝ) = 2 * ((k : ℝ) / 2) by ring]
    rw [eta_rpow_two δ hδ hk0]
  have hmid :
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (k - 1) (by omega)))) ≤
        (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / 2) *
          ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ ^ (k - 1) := by
    have h2' := htw.2
    rw [projBlock_projBlock b (by omega) (by omega),
      projBlock_congr_eq b (show 0 + 1 = 1 by omega) (by omega) (by omega)] at h2'
    have hgs : gramSchmidt ℝ (projBlock b 0 (k + 1) (by omega)) ⟨k, Nat.lt_succ_self k⟩ =
        gramSchmidt ℝ b ⟨k, by omega⟩ := by
      rw [gramSchmidt_projBlock]; simp
    rwa [hgs, heta] at h2'
  have htail_hsvp := (hb.primalBlocks 1 hk0 (by omega)).isHSVPReduced hδ
    (linearIndependent_projBlock hb.linearIndependent (a := 1 * k) (l := k) (by omega))
  have htail_gs : projBlock b (1 * k) k (by omega) ⟨0, hk0⟩ = gramSchmidt ℝ b ⟨k, by omega⟩ := by
    rw [← gramSchmidt_mk_zero (projBlock b (1 * k) k (by omega)) hk0, gramSchmidt_projBlock]
    simp
  have htail_pow := isHSVPReduced_pow_le hk0 htail_hsvp _ htail_gs
  have htail_eq :
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b (1 * k) k (by omega)))) =
        ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b k k (by omega)))) :=
    latticeDet_span_projBlock_congr b (one_mul k) rfl (by omega) (by omega)
  rw [htail_eq, heta] at htail_pow
  exact ⟨hmid, htail_pow⟩

private theorem blockDet_step_zero {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (h2k : 2 * k ≤ n) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega)))) ≤
      (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
        ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b k k (by omega)))) := by
  have hk0 : 0 < k := by omega
  have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
    lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite (hb.one_le hk0 (by omega)) hk0)
  have hdet0 : ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega)))) =
      ‖b ⟨0, by omega⟩‖ *
        ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (k - 1) (by omega)))) := by
    have hsplit := latticeDet_span_projBlock_congr b (a₁ := 0) (a₂ := 0)
      (l₁ := k) (l₂ := 1 + (k - 1)) rfl (by omega) (by omega) (by omega)
    have hadd := latticeDet_span_projBlock_add hb.linearIndependent (a := 0) (l₁ := 1) (l₂ := k - 1)
      (by omega)
    have h01 : ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 1 (by omega)))) =
        ‖b ⟨0, by omega⟩‖ := by
      rw [latticeDet_span_projBlock hb.linearIndependent, Fin.prod_univ_one]
      simp only [Fin.val_zero, add_zero]
      rw [show (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (by omega)⟩ : Fin n) =
        ⟨0, by omega⟩ from rfl, gramSchmidt_mk_zero b (by omega)]
    have hR := latticeDet_span_projBlock_congr b (a₁ := 0 + 1) (a₂ := 1)
      (l₁ := k - 1) (l₂ := k - 1) (zero_add 1) rfl (by omega) (by omega)
    rw [hsplit, hadd, h01, hR]
  obtain ⟨hmid, htail_pow⟩ := blockDet_step_zero_mid hb hk h2k
  have hb0 := hb.norm_zero_le_gramSchmidt hk (by omega)
  have hgs_nn : 0 ≤ ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ := norm_nonneg _
  have hpow_mul : ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ * ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ ^ (k - 1) =
      ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ ^ k := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk0]
  have hk1 : (k : ℝ) - 1 ≠ 0 := by cast_linarith
  calc ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega))))
      = ‖b ⟨0, by omega⟩‖ *
          ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 1 (k - 1) (by omega)))) :=
        hdet0
    _ ≤ ((δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
            ‖gramSchmidt ℝ b ⟨k, by omega⟩‖) *
          ((δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / 2) *
            ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ ^ (k - 1)) :=
        mul_le_mul hb0 hmid (ZLattice.latticeDet_nonneg _)
          (mul_nonneg (Real.rpow_nonneg h1pos.le _) hgs_nn)
    _ = (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
          (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / 2) *
          ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ ^ k := by
        rw [← hpow_mul]; ring
    _ ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
          (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / 2) *
          ((δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / 2) *
            ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b k k (by omega))))) :=
        mul_le_mul_of_nonneg_left htail_pow
          (mul_nonneg (Real.rpow_nonneg h1pos.le _) (Real.rpow_nonneg h1pos.le _))
    _ = (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
          ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b k k (by omega)))) := by
        rw [← mul_assoc, ← Real.rpow_add h1pos, ← Real.rpow_add h1pos]
        congr 2
        field_simp [hk1]
        ring

/-- Single-step block determinant ratio: `det(B_{[i*k..(i+1)*k)}) ≤ (δ² γ_k)^{k²/(k-1)} ·
det(B_{[(i+1)*k..(i+2)*k)})`. -/
theorem IsSlideReduced.blockDet_step {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) {i : ℕ} (hi : (i + 2) * k ≤ n) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b (i * k) k (by nlinarith)))) ≤
      (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
        ZLattice.latticeDet
          (Submodule.span ℤ (Set.range (projBlock b ((i + 1) * k) k (by nlinarith)))) := by
  have hik2 : i * k + 2 * k ≤ n := by rw [← Nat.add_mul]; exact hi
  have hik_le : i * k ≤ n := by omega
  have hsh : IsSlideReduced k δ (projBlock b (i * k) (n - i * k) (by omega)) := by
    refine ⟨linearIndependent_projBlock hb.linearIndependent _, ?_, ?_⟩
    · intro j hk0 hj
      have hj' : j * k + k ≤ n - i * k := by rw [← Nat.add_one_mul]; exact hj
      have h1' : (i + j + 1) * k ≤ n := by rw [Nat.add_one_mul, Nat.add_mul]; omega
      rw [projBlock_projBlock b (by omega) hj',
        projBlock_congr_eq b (show i * k + j * k = (i + j) * k by ring)
          (by omega) (by rw [Nat.add_mul]; omega)]
      exact hb.primalBlocks (i + j) hk0 h1'
    · intro j hk0 hj
      have hj' : j * k + 1 + k ≤ n - i * k := by rw [Nat.add_one_mul] at hj; omega
      have h1' : (i + j + 1) * k + 1 ≤ n := by rw [Nat.add_one_mul, Nat.add_mul]; omega
      rw [projBlock_projBlock b (by omega) hj',
        projBlock_congr_eq b (show i * k + (j * k + 1) = (i + j) * k + 1 by ring)
          (by omega) (by rw [Nat.add_mul]; omega)]
      exact hb.dualBlocks (i + j) hk0 h1'
  have hstep := blockDet_step_zero hsh hk (by omega)
  rw [projBlock_projBlock b (by omega) (by omega),
    projBlock_congr_eq b (show i * k + 0 = i * k by ring) (by omega) (by nlinarith),
    projBlock_projBlock b (by omega) (by omega),
    projBlock_congr_eq b (show i * k + k = (i + 1) * k by ring)
      (by omega) (by nlinarith)] at hstep
  exact hstep

/-- Telescopic block-determinant ratio (`Gama–Nguyen Theorem 1`): for `i ≤ j` with `(j+1)k ≤ n`,
`det(B_{[ik..(i+1)k)}) ≤ (δ² γ_k)^{(j-i)k²/(k-1)} · det(B_{[jk..(j+1)k)})`. -/
theorem IsSlideReduced.blockDet_chain {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) {i j : ℕ} (hij : i ≤ j)
    (hj : (j + 1) * k ≤ n) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b (i * k) k (by nlinarith)))) ≤
      (δ ^ 2 * hermiteConstant k) ^ (((j - i : ℕ) : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
        ZLattice.latticeDet
          (Submodule.span ℤ (Set.range (projBlock b (j * k) k (by nlinarith)))) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    have hk0 : 0 < k := by omega
    have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
      lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite (hb.one_le hk0 (by nlinarith)) hk0)
    have hstep := hb.blockDet_step hk (i := i) (by nlinarith)
    have ihstep := ih (i := i + 1) (by nlinarith) (by nlinarith)
    have hcongr := latticeDet_span_projBlock_congr b
      (a₁ := (i + 1 + t) * k) (a₂ := (i + (t + 1)) * k) (l₁ := k) (l₂ := k)
      (by ring_nf) rfl (by nlinarith) (by nlinarith)
    calc ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b (i * k) k (by nlinarith))))
        ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
            ZLattice.latticeDet
              (Submodule.span ℤ (Set.range (projBlock b ((i + 1) * k) k (by nlinarith)))) := hstep
      _ ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
            ((δ ^ 2 * hermiteConstant k) ^ ((t : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
              ZLattice.latticeDet
                (Submodule.span ℤ
                  (Set.range (projBlock b ((i + 1 + t) * k) k (by nlinarith))))) := by
          gcongr
      _ = (δ ^ 2 * hermiteConstant k) ^ (((t + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
            ZLattice.latticeDet
              (Submodule.span ℤ
                (Set.range (projBlock b ((i + (t + 1)) * k) k (by nlinarith)))) := by
          rw [← mul_assoc, ← Real.rpow_add h1pos, hcongr]
          congr 2
          rw [Nat.cast_add, Nat.cast_one]
          ring

/-- **Gama–Nguyen Theorem 1 / Theorem A.1, Eq. (8)** (`[AggarwalLiNguyenStephensDavidowitz2019]`,
p. 18): every `(δ, k)`-slide-reduced basis of dimension `n = p * k` (`k ≥ 2`, `p ≥ 1`) satisfies the
Hermite-factor bound `‖b 0‖ ≤ (δ² γ_k)^{(n-1)/(2(k-1))} · det(B)^{1/n}`. -/
theorem IsSlideReduced.isHSVPReduced {k p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : n = p * k) :
    IsHSVPReduced ((δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - 1) / (2 * ((k : ℝ) - 1)))) b := by
  induction p generalizing n b with
  | zero => omega
  | succ p ih =>
    have hk0 : 0 < k := by omega
    have hk1 : (k : ℝ) - 1 ≠ 0 := by cast_linarith
    have hδ : 0 ≤ δ := (hb.pos hk0 (by nlinarith)).le
    have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
      lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite (hb.one_le hk0 (by nlinarith)) hk0)
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · have hnk : n = k := by nlinarith
      subst hnk
      have hp0' := (hb.primalBlocks 0 hk0 (by simp)).isHSVPReduced hδ
        (linearIndependent_projBlock hb.linearIndependent (a := 0 * n) (l := n) (by simp))
      rw [projBlock_congr_eq b (zero_mul n) (by simp) (by simp), projBlock_zero_self] at hp0'
      have heq : δ * Real.sqrt (hermiteConstant n) =
          (δ ^ 2 * hermiteConstant n) ^ (((n : ℝ) - 1) / (2 * ((n : ℝ) - 1))) := by
        rw [show ((n : ℝ) - 1) / (2 * ((n : ℝ) - 1)) = (1 : ℝ) / 2 by field_simp [hk1],
          ← eta_rpow_two δ hδ hk0 ((1 : ℝ) / 2), mul_one_div_cancel two_ne_zero, Real.rpow_one]
      rwa [heq] at hp0'
    · let η := (δ ^ 2 * hermiteConstant k) ^ (1 / (2 * ((k : ℝ) - 1)))
      have hη : 0 ≤ η := Real.rpow_nonneg h1pos.le _
      have hp1_base := (hb.primalBlocks 0 hk0 (by nlinarith)).isHSVPReduced hδ
        (linearIndependent_projBlock hb.linearIndependent (a := 0 * k) (l := k) (by nlinarith))
      rw [projBlock_congr_eq b (zero_mul k) (by nlinarith) (by nlinarith)] at hp1_base
      have hp1_exp : η ^ ((k : ℝ) - 1) = δ * Real.sqrt (hermiteConstant k) := by
        dsimp [η]
        rw [← Real.rpow_mul h1pos.le,
          show 1 / (2 * ((k : ℝ) - 1)) * ((k : ℝ) - 1) = (1 : ℝ) / 2 by field_simp [hk1],
          ← eta_rpow_two δ hδ hk0 ((1 : ℝ) / 2), mul_one_div_cancel two_ne_zero, Real.rpow_one]
      have hkn : k ≤ n := by rw [hn, Nat.add_one_mul]; omega
      have hp2 := ih (hb.tail (m := n - k) (by omega)) hp0 (by rw [hn, Nat.succ_mul]; omega)
      have hp2_exp : η ^ (((n - k : ℕ) : ℝ) - 1) =
          (δ ^ 2 * hermiteConstant k) ^ ((((n - k : ℕ) : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
        dsimp [η]
        rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div]
      have hgap := hb.norm_zero_le_gramSchmidt hk (by nlinarith)
      have hgap_exp : η ^ (2 * k) = (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
        dsimp [η]
        rw [← Real.rpow_natCast η (2 * k), ← Real.rpow_mul h1pos.le]
        congr 1
        rw [Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hk1]
      have hgl := gluing_hsvp hb.linearIndependent hk0 (by nlinarith : k < n) hη
        (hp1_exp ▸ hp1_base) (hp2_exp ▸ hp2) (hgap_exp ▸ hgap)
      have hres_exp : η ^ ((n : ℝ) - 1) =
          (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
        dsimp [η]
        rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div]
      rwa [hres_exp] at hgl

/-- **Gama–Nguyen Theorem 1 / Theorem A.1, Eq. (9)** (`[AggarwalLiNguyenStephensDavidowitz2019]`,
p. 18): every `(δ, k)`-slide-reduced basis of dimension `n = p * k` (`k ≥ 2`, `p ≥ 1`) satisfies the
SVP approximation bound `‖b 0‖ ≤ δ · (δ² γ_k)^{(n-k)/(k-1)} · λ₁(L)`. -/
theorem IsSlideReduced.isSVPReduced {k p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : n = p * k) :
    IsSVPReduced (δ * (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1))) b := by
  induction p generalizing n b with
  | zero => omega
  | succ p ih =>
    have hk0 : 0 < k := by omega
    have h1le := one_le_delta_sq_mul_hermite (hb.one_le hk0 (by nlinarith)) hk0
    have h1pos : 0 < δ ^ 2 * hermiteConstant k := lt_of_lt_of_le zero_lt_one h1le
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · have hnk : n = k := by nlinarith
      subst hnk
      have hp0' := hb.primalBlocks 0 hk0 (by simp)
      rw [projBlock_congr_eq b (zero_mul n) (by simp) (by simp), projBlock_zero_self] at hp0'
      simpa [sub_self, zero_div, Real.rpow_zero, mul_one] using hp0'
    · by_cases hlt : ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
          ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k (by nlinarith))))
      · have hkn : k ≤ n := by rw [hn, Nat.add_one_mul]; omega
        have htail := ih (hb.tail (m := n - k) (by omega)) hp0 (by rw [hn, Nat.succ_mul]; omega)
        have hgap := hb.norm_zero_le_gramSchmidt hk (by nlinarith)
        have hgl := gluing_svp hb.linearIndependent hk0 (by nlinarith : k < n) htail hgap hlt
        have hexp : (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
              (δ * (δ ^ 2 * hermiteConstant k) ^ ((((n - k : ℕ) : ℝ) - k) / ((k : ℝ) - 1))) =
            δ * (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1)) := by
          rw [mul_left_comm, ← Real.rpow_add h1pos]
          congr 2
          rw [Nat.cast_sub (by nlinarith)]
          ring
        rwa [hexp] at hgl
      · have hle := not_lt.1 hlt
        obtain ⟨_, h0⟩ := hb.primalBlocks 0 hk0 (by nlinarith)
        rw [projBlock_congr_eq b (zero_mul k) (by nlinarith) (by nlinarith)] at h0
        have h0' : ‖b ⟨0, by nlinarith⟩‖ ≤
            δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
          have hb0_eq : projBlock b 0 k (by nlinarith) ⟨0, hk0⟩ = b ⟨0, by nlinarith⟩ := by
            rw [projBlock_zero]; rfl
          rw [hb0_eq] at h0
          exact h0.trans (mul_le_mul_of_nonneg_left hle (hb.pos hk0 (by nlinarith)).le)
        refine ⟨by nlinarith, h0'.trans ?_⟩
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hb.pos hk0 (by nlinarith)).le
        have hpow_ge : 1 ≤ (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1)) := by
          have hkn' : k ≤ n := by nlinarith
          exact Real.one_le_rpow h1le (div_nonneg (by cast_linarith) (by cast_linarith))
        exact le_mul_of_one_le_left (ZLattice.minimum_nonneg _) hpow_ge

/-- Monotonic relaxation of the SVP approximation bound to exponent `(n - 1) / (k - 1)`. -/
theorem IsSlideReduced.isSVPReduced_coarse {k p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : n = p * k) :
    IsSVPReduced (δ * (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - 1) / ((k : ℝ) - 1))) b := by
  have hk0 : 0 < k := by omega
  have h1le := one_le_delta_sq_mul_hermite (hb.one_le hk0 (by nlinarith)) hk0
  have hδ0 : 0 ≤ δ := (hb.pos hk0 (by nlinarith)).le
  have hexp : (((n : ℝ) - k) / ((k : ℝ) - 1)) ≤ (((n : ℝ) - 1) / ((k : ℝ) - 1)) :=
    div_le_div_of_nonneg_right (by cast_linarith) (by cast_linarith)
  exact (hb.isSVPReduced hk hp hn).mono
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1le hexp) hδ0)

/-- **Theorem A.1, Eq. (8)** (`[AggarwalLiNguyenStephensDavidowitz2019]`, p. 18) for a slide-reduced
projected suffix `B_{[d..d+p*k)}`. -/
theorem theoremA1_hsvp {k p d n : ℕ} {δ : ℝ} {b : Fin n → E} (hdp : d + p * k ≤ n)
    (hb : IsSlideReduced k δ (projBlock b d (p * k) hdp)) (hk : 2 ≤ k) (hp : 1 ≤ p) :
    IsHSVPReduced ((δ ^ 2 * hermiteConstant k) ^ ((((p * k : ℕ) : ℝ) - 1) / (2 * ((k : ℝ) - 1))))
      (projBlock b d (p * k) hdp) :=
  hb.isHSVPReduced hk hp rfl

/-- **Theorem A.1, Eq. (9)** (`[AggarwalLiNguyenStephensDavidowitz2019]`, p. 18) for a slide-reduced
projected suffix `B_{[d..d+p*k)}`. -/
theorem theoremA1_svp {k p d n : ℕ} {δ : ℝ} {b : Fin n → E} (hdp : d + p * k ≤ n)
    (hb : IsSlideReduced k δ (projBlock b d (p * k) hdp)) (hk : 2 ≤ k) (hp : 1 ≤ p) :
    IsSVPReduced (δ * (δ ^ 2 * hermiteConstant k) ^ ((((p * k : ℕ) : ℝ) - k) / ((k : ℝ) - 1)))
      (projBlock b d (p * k) hdp) :=
  hb.isSVPReduced hk hp rfl

/-- Generalized `(δ, k)`-slide reduction for `n = k + q` with `2 ≤ q ≤ k`
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §3, Definition 3.1, p. 11). -/
structure IsSmallSlideReduced (k q : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop where
  /-- The basis vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ b
  /-- The overlap parameter `q = n - k` is at least `2`. -/
  hq : 2 ≤ q
  /-- The rank `n = k + q` satisfies `n ≤ 2k`. -/
  hqk : q ≤ k
  /-- Rank decomposition `n = k + q`. -/
  hn : n = k + q
  /-- `B_{[0..q)}` is `δ`-SVP-reduced. -/
  primalZero : IsSVPReduced δ (projBlock b 0 q (by omega))
  /-- `B_{[i..n)}` is `δ`-SVP-reduced for `q ≤ i ≤ max (k - 1) q`. -/
  primalTail : ∀ i : ℕ, (hiq : q ≤ i) → (him : i ≤ max (k - 1) q) →
    IsSVPReduced δ (projBlock b i (n - i)
      (by have : i ≤ k := le_trans him (max_le (Nat.sub_le k 1) hqk); omega))
  /-- `B_{[1..q+1)}` is `δ`-dual-SVP-reduced. -/
  dual : IsDualSVPReduced δ (projBlock b 1 q (by omega))

private theorem IsSmallSlideReduced.one_le {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b) : 1 ≤ δ :=
  hb.primalZero.one_le (linearIndependent_projBlock hb.linearIndependent (by have := hb.hn; omega))

private theorem smallSlide_twinReduced {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b) :
    IsTwinReduced (δ * Real.sqrt (hermiteConstant q))
      (projBlock b 0 (q + 1) (by have := hb.hq; have := hb.hqk; have := hb.hn; omega)) := by
  have hq := hb.hq
  have hqk := hb.hqk
  have hn := hb.hn
  have hq0 : 0 < q := by omega
  have hδ : 0 ≤ δ := le_trans zero_le_one hb.one_le
  refine ⟨linearIndependent_projBlock hb.linearIndependent (by omega), ?_, ?_⟩
  · rw [projBlock_projBlock b (by omega) (by omega),
      projBlock_congr_eq b (zero_add 0) (by omega) (by omega)]
    exact hb.primalZero.isHSVPReduced hδ (linearIndependent_projBlock hb.linearIndependent _)
  · rw [projBlock_projBlock b (by omega) (by omega),
      projBlock_congr_eq b (zero_add 1) (by omega) (by omega)]
    exact hb.dual.isDualHSVPReduced hδ

private theorem smallSlide_case_gap {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b) (i : ℕ) (hiq : q ≤ i) (himax : i ≤ max (k - 1) q)
    (hgt : δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
      ‖gramSchmidt ℝ b ⟨i, by
        have := le_trans himax (max_le (Nat.sub_le k 1) hb.hqk)
        have := hb.hq; have := hb.hn; omega⟩‖) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k
        (by have := hb.hqk; have := hb.hn; omega)))) =
      ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  have hq := hb.hq
  have hqk := hb.hqk
  have hn := hb.hn
  have hn0 : 0 < n := by omega
  have hik : i ≤ k := le_trans himax (max_le (Nat.sub_le k 1) hqk)
  have hin : i < n := by omega
  have hmin_le : ZLattice.minimum (Submodule.span ℤ (Set.range b)) ≤
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega)))) := by
    obtain ⟨u, hu_mem, hu0, hu_norm⟩ :=
      exists_shortest_vector_span
        (linearIndependent_projBlock hb.linearIndependent (a := 0) (l := k) (by omega)) (by omega)
    rw [← hu_norm]
    refine ZLattice.minimum_le_norm ?_ hu0
    have hsub : Submodule.span ℤ (Set.range (projBlock b 0 k (by omega))) ≤
        Submodule.span ℤ (Set.range b) := by
      refine Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_
      rw [← hj, projBlock_zero b (by omega)]
      exact Submodule.subset_span ⟨Fin.castLE (by omega) j, rfl⟩
    exact hsub hu_mem
  refine le_antisymm ?_ hmin_le
  obtain ⟨u, hu_mem, hu0, hu_min⟩ := exists_shortest_vector_span hb.linearIndependent hn0
  by_contra! hnot
  have hnot_i : u ∉ Submodule.span ℤ (Set.range (projBlock b 0 i (by omega))) := by
    intro hmem
    have hsub : Submodule.span ℤ (Set.range (projBlock b 0 i (by omega))) ≤
        Submodule.span ℤ (Set.range (projBlock b 0 k (by omega))) := by
      refine Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_
      rw [← hj, projBlock_zero b (by omega), projBlock_zero b (by omega)]
      exact Submodule.subset_span ⟨Fin.castLE hik j, by simp⟩
    exact hnot.not_ge (hu_min ▸ ZLattice.minimum_le_norm (hsub hmem) hu0)
  have hπ0 := projVec_ne_zero_of_not_mem_prefix hb.linearIndependent hin hu_mem hnot_i
  have hπmem := projVec_mem_span_tail hin.le hu_mem
  obtain ⟨hni, hδle⟩ := hb.primalTail i hiq himax
  have hgs_eq : projBlock b i (n - i) (by omega) ⟨0, hni⟩ = gramSchmidt ℝ b ⟨i, hin⟩ := by
    rw [← gramSchmidt_mk_zero (projBlock b i (n - i) (by omega)) hni, gramSchmidt_projBlock]
    simp
  rw [hgs_eq] at hδle
  have hδpos : 0 ≤ δ := le_trans zero_le_one hb.one_le
  have hcontr : ‖gramSchmidt ℝ b ⟨i, hin⟩‖ ≤
      δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) :=
    hδle.trans (mul_le_mul_of_nonneg_left
      ((ZLattice.minimum_le_norm hπmem hπ0).trans ((norm_projVec_le b i u).trans_eq hu_min)) hδpos)
  exact hgt.not_ge hcontr

private theorem smallSlide_latticeDet_head_le {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b)
    (hle_q : ‖gramSchmidt ℝ b ⟨q, by have := hb.hq; have := hb.hqk; have := hb.hn; omega⟩‖ ≤
      δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 q
        (by have := hb.hqk; have := hb.hn; omega)))) ≤
      (δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) *
        (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ q := by
  have hq : 2 ≤ q := hb.hq
  have hqk : q ≤ k := hb.hqk
  have hn : n = k + q := hb.hn
  have hq0 : 0 < q := by omega
  have hδ : 0 ≤ δ := le_trans zero_le_one hb.one_le
  have hq1pos : 0 < δ ^ 2 * hermiteConstant q :=
    lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite hb.one_le hq0)
  have htw := (smallSlide_twinReduced hb).latticeDet_rpow_bounds hq
  have hdet_eq :
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 (q + 1) (by omega)))) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 q (by omega)))) *
        ‖gramSchmidt ℝ b ⟨q, by omega⟩‖ := by
    have hadd := latticeDet_span_projBlock_add hb.linearIndependent (a := 0) (l₁ := q) (l₂ := 1)
      (by omega)
    have hlast : ZLattice.latticeDet
        (Submodule.span ℤ (Set.range (projBlock b (0 + q) 1 (by omega)))) =
        ‖gramSchmidt ℝ b ⟨q, by omega⟩‖ := by
      rw [latticeDet_span_projBlock hb.linearIndependent, Fin.prod_univ_one]
      simp
    rw [hadd, hlast]
  have hgs_pos : 0 < ‖gramSchmidt ℝ b ⟨q, by omega⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ hb.linearIndependent)
  have hgs_eq : gramSchmidt ℝ (projBlock b 0 (q + 1) (by omega)) ⟨q, Nat.lt_succ_self q⟩ =
      gramSchmidt ℝ b ⟨q, by omega⟩ := by
    rw [gramSchmidt_projBlock]; simp
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (ZLattice.latticeDet_nonneg _) _) htw.2 (q + 1)
  rw [rpow_inv_pow_cancel (ZLattice.latticeDet_nonneg _) (Nat.succ_pos q), hdet_eq, hgs_eq, mul_pow,
    show ‖gramSchmidt ℝ b ⟨q, by omega⟩‖ ^ (q + 1) =
      ‖gramSchmidt ℝ b ⟨q, by omega⟩‖ ^ q * ‖gramSchmidt ℝ b ⟨q, by omega⟩‖ by rw [pow_succ],
    ← mul_assoc] at hpow
  have hdet_q := le_of_mul_le_mul_right hpow hgs_pos
  have hq1 : (q : ℝ) - 1 ≠ 0 := by cast_linarith
  have heta : ((δ * Real.sqrt (hermiteConstant q)) ^ ((q : ℝ) / ((q : ℝ) - 1))) ^ (q + 1) =
      (δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) := by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (mul_nonneg hδ (Real.sqrt_nonneg _)),
      show (q : ℝ) / ((q : ℝ) - 1) * ((q + 1 : ℕ) : ℝ) =
        2 * ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) by
        rw [Nat.cast_add_one]; field_simp [hq1],
      eta_rpow_two δ hδ hq0]
  rw [heta] at hdet_q
  calc ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 q (by omega))))
      ≤ (δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) *
          ‖gramSchmidt ℝ b ⟨q, by omega⟩‖ ^ q := hdet_q
    _ ≤ (δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) *
          (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ q := by
        gcongr

private theorem smallSlide_comb_det_le {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b)
    (hle : ∀ i : ℕ, (hiq : q ≤ i) → (him : i ≤ max (k - 1) q) →
      ‖gramSchmidt ℝ b ⟨i, by
        have := le_trans him (max_le (Nat.sub_le k 1) hb.hqk)
        have := hb.hq; have := hb.hn; omega⟩‖ ≤
        δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) :
    ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k
        (by have := hb.hqk; have := hb.hn; omega)))) ≤
      (δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) *
        (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ k := by
  have hq : 2 ≤ q := hb.hq
  have hqk : q ≤ k := hb.hqk
  have hn : n = k + q := hb.hn
  have hδ : 0 ≤ δ := le_trans zero_le_one hb.one_le
  have hdet_k : ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega)))) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 q (by omega)))) *
        ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b q (k - q) (by omega)))) := by
    have hs := latticeDet_span_projBlock_congr b (a₁ := 0) (a₂ := 0) (l₁ := k) (l₂ := q + (k - q))
      rfl (by omega) (by omega) (by omega)
    have ha := latticeDet_span_projBlock_add hb.linearIndependent (a := 0) (l₁ := q) (l₂ := k - q)
      (by omega)
    have hr := latticeDet_span_projBlock_congr b (a₁ := 0 + q) (a₂ := q) (l₁ := k - q) (l₂ := k - q)
      (zero_add q) rfl (by omega) (by omega)
    rw [hs, ha, hr]
  have htail_le :
      ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b q (k - q) (by omega)))) ≤
      (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ (k - q) := by
    rw [latticeDet_span_projBlock hb.linearIndependent]
    calc ∏ j : Fin (k - q), ‖gramSchmidt ℝ b ⟨q + j, by omega⟩‖
        ≤ ∏ _j : Fin (k - q), (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
          exact hle (q + j) (by omega) (le_max_of_le_left (by omega))
      _ = (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ (k - q) := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hhead_le := smallSlide_latticeDet_head_le hb (hle q le_rfl (le_max_right _ _))
  have hlam_nn : 0 ≤ δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) :=
    mul_nonneg hδ (ZLattice.minimum_nonneg _)
  have hbase_nn : 0 ≤ δ ^ 2 * hermiteConstant q :=
    (lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite hb.one_le (by omega))).le
  rw [hdet_k]
  calc ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 q (by omega)))) *
        ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b q (k - q) (by omega))))
      ≤ ((δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) *
          (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ q) *
        (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ (k - q) :=
        mul_le_mul hhead_le htail_le (ZLattice.latticeDet_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hbase_nn _) (pow_nonneg hlam_nn _))
    _ = (δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) *
          (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ k := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hqk]

private theorem smallSlide_case_det {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b)
    (hle : ∀ i : ℕ, (hiq : q ≤ i) → (him : i ≤ max (k - 1) q) →
      ‖gramSchmidt ℝ b ⟨i, by
        have := le_trans him (max_le (Nat.sub_le k 1) hb.hqk)
        have := hb.hq; have := hb.hn; omega⟩‖ ≤
        δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k
        (by have := hb.hqk; have := hb.hn; omega)))) ≤
      δ * Real.sqrt (hermiteConstant k) *
        (δ ^ 2 * hermiteConstant q) ^
          ((((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k))) *
        ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  have hq : 2 ≤ q := hb.hq
  have hqk : q ≤ k := hb.hqk
  have hn : n = k + q := hb.hn
  have hk0 : 0 < k := by omega
  have hδ : 0 ≤ δ := le_trans zero_le_one hb.one_le
  have hlam_nn : 0 ≤ δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) :=
    mul_nonneg hδ (ZLattice.minimum_nonneg _)
  have hbase_nn : 0 ≤ δ ^ 2 * hermiteConstant q :=
    (lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite hb.one_le (by omega))).le
  have hcomb := smallSlide_comb_det_le hb hle
  have hmin_k := minimum_le_sqrt_hermiteConstant_mul_latticeDet hk0
    (linearIndependent_projBlock hb.linearIndependent (a := 0) (l := k) (by omega))
  have hrpow := Real.rpow_le_rpow (ZLattice.latticeDet_nonneg _) hcomb
    (inv_nonneg.2 (Nat.cast_nonneg k))
  have hq_nn : 0 ≤ (δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) :=
    Real.rpow_nonneg hbase_nn _
  rw [Real.mul_rpow hq_nn (pow_nonneg hlam_nn _), ← Real.rpow_mul hbase_nn,
    ← Real.rpow_natCast (δ * _) k, ← Real.rpow_mul hlam_nn,
    mul_inv_cancel₀ (by exact_mod_cast hk0.ne'), Real.rpow_one] at hrpow
  have hexp_eq : (q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1)) * (k : ℝ)⁻¹ =
      (((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k)) := by
    have hnk : (n : ℝ) - k = q := by rw [hn, Nat.cast_add]; ring
    have hq1 : (q : ℝ) - 1 ≠ 0 := by cast_linarith
    have hk1' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    rw [hnk]
    field_simp [hq1, hk1']
  rw [hexp_eq] at hrpow
  calc ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega))))
      ≤ Real.sqrt (hermiteConstant k) *
          ZLattice.latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega)))) ^
            ((k : ℝ)⁻¹) := hmin_k
    _ ≤ Real.sqrt (hermiteConstant k) *
          ((δ ^ 2 * hermiteConstant q) ^
              ((((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k))) *
            (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)))) := by
        gcongr
    _ = δ * Real.sqrt (hermiteConstant k) *
          (δ ^ 2 * hermiteConstant q) ^
            ((((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k))) *
          ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by ring

/-- **Theorem 3.2** of `[AggarwalLiNguyenStephensDavidowitz2019]` (p. 11): if `b : Fin n → E` with
`n = k + q` (`2 ≤ q ≤ k`) is `(δ, k)`-slide-reduced (`IsSmallSlideReduced k q δ b`), then
`λ₁(B_{[0..k)}) ≤ δ √(γ_k) (δ² γ_q)^{((q+1)/(q-1))·((n-k)/(2k))} λ₁(B)`. -/
theorem IsSmallSlideReduced.minimum_projBlock_le {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k
        (by have := hb.hqk; have := hb.hn; omega)))) ≤
      δ * Real.sqrt (hermiteConstant k) *
        (δ ^ 2 * hermiteConstant q) ^
          ((((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k))) *
        ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  by_cases hgap : ∃ i : ℕ, ∃ (_ : q ≤ i) (him : i ≤ max (k - 1) q),
      δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
        ‖gramSchmidt ℝ b ⟨i, by
          have := le_trans him (max_le (Nat.sub_le k 1) hb.hqk)
          have := hb.hq; have := hb.hn; omega⟩‖
  · obtain ⟨i, hiq, himax, hgt⟩ := hgap
    rw [smallSlide_case_gap hb i hiq himax hgt]
    have hq0 : 0 < q := by have := hb.hq; omega
    have hk0 : 0 < k := by have := hb.hqk; omega
    have h1le_k : 1 ≤ δ * Real.sqrt (hermiteConstant k) :=
      one_le_mul_of_one_le_of_one_le hb.one_le (Real.one_le_sqrt.2 (one_le_hermiteConstant hk0))
    have h1le_q : 1 ≤ (δ ^ 2 * hermiteConstant q) ^
        ((((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k))) := by
      have hq' : 2 ≤ q := hb.hq
      have hkn' : k ≤ n := by have := hb.hn; omega
      exact Real.one_le_rpow (one_le_delta_sq_mul_hermite hb.one_le hq0)
        (mul_nonneg (div_nonneg (by positivity) (by cast_linarith))
          (div_nonneg (by cast_linarith) (by positivity)))
    exact le_mul_of_one_le_left (ZLattice.minimum_nonneg _)
      (one_le_mul_of_one_le_of_one_le h1le_k h1le_q)
  · push Not at hgap
    exact smallSlide_case_det hb hgap

/-- Generalized `(δ, k)`-slide reduction for `n = p * k + q ≥ 2k` (`2 ≤ k, p`, `q < k`)
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §4, Definition 4.1, p. 14). -/
structure IsGenSlideReduced (k q p : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop where
  /-- The basis vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ b
  /-- Block size `k ≥ 2`. -/
  hk : 2 ≤ k
  /-- Block count `p ≥ 2` (`n ≥ 2k`). -/
  hp : 2 ≤ p
  /-- Remainder `0 ≤ q < k`. -/
  hq : q < k
  /-- Rank decomposition `n = p * k + q`. -/
  hn : n = p * k + q
  /-- Primal Mordell condition on `B_{[0..k+q)}`. -/
  mordellPrimal : IsHSVPReduced
    ((δ ^ 2 * hermiteConstant k) ^ (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))))
    (projBlock b 0 (k + q) (by nlinarith))
  /-- Dual Mordell condition on `B_{[1..k+q+1)}`. -/
  mordellDual : IsDualHSVPReduced
    ((δ ^ 2 * hermiteConstant k) ^ (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))))
    (projBlock b 1 (k + q) (by nlinarith))
  /-- Primal `δ`-SVP blocks `B_{[i*k+q .. (i+1)*k+q)}` for `1 ≤ i ≤ p - 1`. -/
  primalBlocks : ∀ i : ℕ, 1 ≤ i → (hi : i * k + q + k ≤ n) →
    IsSVPReduced δ (projBlock b (i * k + q) k (by omega))
  /-- Dual `δ`-dual-SVP blocks `B_{[i*k+q+1 .. (i+1)*k+q+1)}` for `1 ≤ i ≤ p - 2`. -/
  dualBlocks : ∀ i : ℕ, 1 ≤ i → (hi : i * k + q + 1 + k ≤ n) →
    IsDualSVPReduced δ (projBlock b (i * k + q + 1) k (by omega))

private theorem sub_one_mul_add {p k : ℕ} (hp : 1 ≤ p) : (p - 1) * k + k = p * k := by
  rw [← Nat.add_one_mul, Nat.sub_add_cancel hp]

private theorem projBlock_isHSVPReduced_congr {n a l₁ l₂ : ℕ} {c : ℝ} {b : Fin n → E}
    (hl : l₁ = l₂) (h₁ : a + l₁ ≤ n) (h₂ : a + l₂ ≤ n) :
    IsHSVPReduced c (projBlock b a l₁ h₁) → IsHSVPReduced c (projBlock b a l₂ h₂) := by
  subst hl; exact id

private theorem projBlock_isSVPReduced_congr {n a l₁ l₂ : ℕ} {c : ℝ} {b : Fin n → E}
    (hl : l₁ = l₂) (h₁ : a + l₁ ≤ n) (h₂ : a + l₂ ≤ n) :
    IsSVPReduced c (projBlock b a l₁ h₁) → IsSVPReduced c (projBlock b a l₂ h₂) := by
  subst hl; exact id

private theorem IsGenSlideReduced.tail_slideReduced {k q p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsGenSlideReduced k q p δ b) :
    IsSlideReduced k δ (projBlock b (k + q) ((p - 1) * k)
      (by
        have h := sub_one_mul_add (k := k) (le_trans (by decide) hb.hp)
        have := hb.hn
        omega)) := by
  have hk := hb.hk
  have hp := hb.hp
  have hq := hb.hq
  have hn := hb.hn
  have hmul := sub_one_mul_add (k := k) (le_trans (by decide) hp)
  have hdp : (k + q) + (p - 1) * k ≤ n := by omega
  refine isSlideReduced_projBlock_of_shift hb.linearIndependent hdp ?_ ?_
  · intro i _ hi
    have hi1 : (i + 1) * k ≤ (p - 1) * k := Nat.mul_le_mul_right k hi
    have hik : (i + 1) * k + q + k ≤ n := by omega
    have h1 : (k + q) + i * k + k ≤ n := by
      have ha : (i + 1) * k = i * k + k := Nat.add_one_mul i k
      omega
    rw [projBlock_congr_eq b (a₁ := (k + q) + i * k) (a₂ := (i + 1) * k + q) (l := k)
      (by ring) h1 hik]
    exact hb.primalBlocks (i + 1) (by omega) hik
  · intro i _ hi
    have hi1 : (i + 1) * k + k ≤ (p - 1) * k := by
      have h := Nat.mul_le_mul_right k hi
      rwa [Nat.add_one_mul] at h
    have hik : (i + 1) * k + q + 1 + k ≤ n := by omega
    have h1 : (k + q) + i * k + 1 + k ≤ n := by
      have ha : (i + 1) * k = i * k + k := Nat.add_one_mul i k
      omega
    rw [projBlock_congr_eq b (a₁ := (k + q) + i * k + 1) (a₂ := (i + 1) * k + q + 1) (l := k)
      (by ring) h1 hik]
    exact hb.dualBlocks (i + 1) (by omega) hik

private theorem IsGenSlideReduced.head_gap {k q p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsGenSlideReduced k q p δ b) :
    ‖b ⟨0, by have := hb.hk; have := hb.hp; have := hb.hn; nlinarith⟩‖ ≤
      (δ ^ 2 * hermiteConstant k) ^ (((k + q : ℕ) : ℝ) / ((k : ℝ) - 1)) *
        ‖gramSchmidt ℝ b ⟨k + q,
          by have := hb.hk; have := hb.hp; have := hb.hq; have := hb.hn; nlinarith⟩‖ := by
  have hk := hb.hk
  have hp := hb.hp
  have hq := hb.hq
  have hn := hb.hn
  have hd : 2 ≤ k + q := by omega
  have hdn : k + q + 1 ≤ n := by nlinarith
  have htw : IsTwinReduced
      ((δ ^ 2 * hermiteConstant k) ^ (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))))
      (projBlock b 0 (k + q + 1) (by omega)) := by
    refine ⟨linearIndependent_projBlock hb.linearIndependent (by omega), ?_, ?_⟩
    · rw [projBlock_projBlock b (by omega) (by omega),
        projBlock_congr_eq b (zero_add 0) (by omega) (by omega)]
      exact hb.mordellPrimal
    · rw [projBlock_projBlock b (by omega) (by omega),
        projBlock_congr_eq b (zero_add 1) (by omega) (by omega)]
      exact hb.mordellDual
  have hnorm := htw.norm_zero_le hd
  have hb0 : projBlock b 0 (k + q + 1) (by omega) 0 = b ⟨0, by nlinarith⟩ := by
    rw [projBlock_zero]; rfl
  have hgs :
      gramSchmidt ℝ (projBlock b 0 (k + q + 1) (by omega)) ⟨k + q, Nat.lt_succ_self (k + q)⟩ =
      gramSchmidt ℝ b ⟨k + q, by nlinarith⟩ := by
    rw [gramSchmidt_projBlock]; simp
  rw [hb0, hgs] at hnorm
  have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
    lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite
      ((hb.primalBlocks 1 le_rfl (by nlinarith)).one_le
        (linearIndependent_projBlock hb.linearIndependent _)) (by omega))
  have hk1 : (k : ℝ) - 1 ≠ 0 := by cast_linarith
  have hd1 : ((k + q : ℝ) - 1) ≠ 0 := by cast_linarith [show 2 ≤ k + q from hd]
  rw [← Real.rpow_mul h1pos.le] at hnorm
  have hexp : (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))) *
        (2 * ((k + q : ℕ) : ℝ) / (((k + q : ℕ) : ℝ) - 1)) =
      ((k + q : ℕ) : ℝ) / ((k : ℝ) - 1) := by
    rw [Nat.cast_add]
    field_simp [hk1, hd1]
  rwa [hexp] at hnorm

/-- **Theorem 4.2, Eq. (5)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (p. 14): every
generalized `(δ, k)`-slide-reduced basis of rank `n = pk + q ≥ 2k` is
`(δ² γ_k)^{(n-1)/(2(k-1))}`-HSVP-reduced. -/
theorem IsGenSlideReduced.isHSVPReduced {k q p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsGenSlideReduced k q p δ b) :
    IsHSVPReduced ((δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - 1) / (2 * ((k : ℝ) - 1)))) b := by
  have hk := hb.hk
  have hp := hb.hp
  have hq := hb.hq
  have hn := hb.hn
  have hk0 : 0 < k := by omega
  have h1le := one_le_delta_sq_mul_hermite
    ((hb.primalBlocks 1 le_rfl (by nlinarith)).one_le
      (linearIndependent_projBlock hb.linearIndependent _)) hk0
  have h1pos : 0 < δ ^ 2 * hermiteConstant k := lt_of_lt_of_le zero_lt_one h1le
  let η := (δ ^ 2 * hermiteConstant k) ^ (1 / (2 * ((k : ℝ) - 1)))
  have hη : 0 ≤ η := Real.rpow_nonneg h1pos.le _
  have htail := hb.tail_slideReduced.isHSVPReduced hk (by omega : 1 ≤ p - 1) rfl
  have hmul := sub_one_mul_add (k := k) (le_trans (by decide) hp)
  have hsub_len : (p - 1) * k = n - (k + q) := by omega
  have htail' : IsHSVPReduced (η ^ (((n - (k + q) : ℕ) : ℝ) - 1))
      (projBlock b (k + q) (n - (k + q)) (by omega)) := by
    refine projBlock_isHSVPReduced_congr hsub_len (by omega) (by omega) ?_
    have hexp2 : η ^ (((n - (k + q) : ℕ) : ℝ) - 1) =
        (δ ^ 2 * hermiteConstant k) ^
          (((((p - 1) * k : ℕ) : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
      dsimp [η]
      rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div, ← hsub_len]
    rwa [hexp2]
  have hp1' : IsHSVPReduced (η ^ ((k + q : ℝ) - 1)) (projBlock b 0 (k + q) (by nlinarith)) := by
    have hexp1 : η ^ ((k + q : ℝ) - 1) =
        (δ ^ 2 * hermiteConstant k) ^ (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
      dsimp [η]
      rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div]
    rw [hexp1]
    exact hb.mordellPrimal
  have hgap' : ‖b ⟨0, by nlinarith⟩‖ ≤ η ^ (2 * (k + q)) *
      ‖gramSchmidt ℝ b ⟨k + q, by nlinarith⟩‖ := by
    have hk1 : (k : ℝ) - 1 ≠ 0 := by cast_linarith
    have hexpg : η ^ (2 * (k + q)) =
        (δ ^ 2 * hermiteConstant k) ^ (((k + q : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
      dsimp [η]
      rw [← Real.rpow_natCast η _, ← Real.rpow_mul h1pos.le]
      congr 1
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
      field_simp [hk1]
    rw [hexpg]
    exact hb.head_gap
  have hgl := gluing_hsvp hb.linearIndependent (by omega : 0 < k + q) (by nlinarith : k + q < n)
    hη (by simpa [Nat.cast_add] using hp1') htail' hgap'
  have hexpf : η ^ ((n : ℝ) - 1) =
      (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
    dsimp [η]
    rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div]
  rwa [hexpf] at hgl

/-- **Theorem 4.2, Eq. (6)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (p. 14): for a
generalized `(δ, k)`-slide-reduced basis of rank `n = pk + q ≥ 2k`, when `λ₁(B) < λ₁(B_{[0..k+q)})`,
`b` is `δ (δ² γ_k)^{(n-k)/(k-1)}`-SVP-reduced. -/
theorem IsGenSlideReduced.isSVPReduced_of_lt {k q p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsGenSlideReduced k q p δ b)
    (hlt : ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 (k + q)
        (by have := hb.hk; have := hb.hp; have := hb.hn; nlinarith))))) :
    IsSVPReduced (δ * (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1))) b := by
  have hk := hb.hk
  have hp := hb.hp
  have hq := hb.hq
  have hn := hb.hn
  have hk0 : 0 < k := by omega
  have h1le := one_le_delta_sq_mul_hermite
    ((hb.primalBlocks 1 le_rfl (by nlinarith)).one_le
      (linearIndependent_projBlock hb.linearIndependent _)) hk0
  have h1pos : 0 < δ ^ 2 * hermiteConstant k := lt_of_lt_of_le zero_lt_one h1le
  have hmul := sub_one_mul_add (k := k) (le_trans (by decide) hp)
  have hsub_len : (p - 1) * k = n - (k + q) := by omega
  have htail := hb.tail_slideReduced.isSVPReduced hk (by omega : 1 ≤ p - 1) rfl
  have htail' : IsSVPReduced (δ * (δ ^ 2 * hermiteConstant k) ^
        ((((n - (k + q) : ℕ) : ℝ) - k) / ((k : ℝ) - 1)))
      (projBlock b (k + q) (n - (k + q)) (by omega)) := by
    refine projBlock_isSVPReduced_congr hsub_len (by omega) (by omega) ?_
    rw [← hsub_len]
    exact htail
  have hgl := gluing_svp hb.linearIndependent (by omega : 0 < k + q) (by nlinarith : k + q < n)
    htail' hb.head_gap hlt
  have hexp : (δ ^ 2 * hermiteConstant k) ^ (((k + q : ℕ) : ℝ) / ((k : ℝ) - 1)) *
        (δ * (δ ^ 2 * hermiteConstant k) ^ ((((n - (k + q) : ℕ) : ℝ) - k) / ((k : ℝ) - 1))) =
      δ * (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1)) := by
    rw [mul_left_comm, ← Real.rpow_add h1pos]
    congr 2
    rw [Nat.cast_add, Nat.cast_sub (by nlinarith), Nat.cast_add]
    ring
  rwa [hexp] at hgl

end SlideReductionStruct

/-! ### 5. Blockwise slide-reduction algorithm, oracle construction, and Mordell's inequality -/

section SlideReductionAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `δ`-SVP oracle on rank-`k` lattices in `E`: given an `ℝ`-linearly independent family
`u : Fin k → E`, returns an `ℝ`-linearly independent `δ`-SVP-reduced basis of `span ℤ (range u)`.
-/
structure BlockSVPOracle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (δ : ℝ) where
  /-- Returns a `δ`-SVP-reduced basis of the lattice spanned by `u`. -/
  solve : {u : Fin k → E} → LinearIndependent ℝ u → (Fin k → E)
  /-- The returned family is `ℝ`-linearly independent. -/
  li : ∀ {u : Fin k → E} (hu : LinearIndependent ℝ u), LinearIndependent ℝ (solve hu)
  /-- The returned family spans the same integer lattice as `u`. -/
  span_eq : ∀ {u : Fin k → E} (hu : LinearIndependent ℝ u),
    Submodule.span ℤ (Set.range (solve hu)) = Submodule.span ℤ (Set.range u)
  /-- The returned family is `δ`-SVP-reduced. -/
  svpReduced : ∀ {u : Fin k → E} (hu : LinearIndependent ℝ u), IsSVPReduced δ (solve hu)

private noncomputable def primalSolve {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    (i : ℕ) {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (hi : (i + 1) * k ≤ n) :
    Fin n → E :=
  blockLift b (i * k) k (by rw [Nat.add_one_mul] at hi; omega)
    (oracle.solve (linearIndependent_projBlock hli (by rw [Nat.add_one_mul] at hi; omega)))

private theorem isBlockUpdate_primalSolve {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    (i : ℕ) {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (hi : (i + 1) * k ≤ n) :
    IsBlockUpdate (i * k) k b (primalSolve oracle i b hli hi) :=
  isBlockUpdate_blockLift hli (i * k) k _ _ (oracle.li _) (oracle.span_eq _)

private theorem isSVPReduced_primalSolve {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    (i : ℕ) {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (hi : (i + 1) * k ≤ n) :
    IsSVPReduced δ (projBlock (primalSolve oracle i b hli hi) (i * k) k
      (by rw [Nat.add_one_mul] at hi; omega)) := by
  have ha : i * k + k ≤ n := by rw [Nat.add_one_mul] at hi; omega
  have hmem : ∀ j : Fin k, oracle.solve (linearIndependent_projBlock hli ha) j ∈
      Submodule.span ℤ (Set.range (projBlock b (i * k) k ha)) := fun j =>
    (oracle.span_eq _) ▸ Submodule.subset_span ⟨j, rfl⟩
  rw [primalSolve, projBlock_blockLift b (i * k) k ha _ hmem]
  exact oracle.svpReduced _

private noncomputable def primalSweepAux {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) :
    ℕ → { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      slideDetPotential k c = slideDetPotential k b }
  | 0 => ⟨b, hli, rfl, rfl⟩
  | m + 1 =>
    let prev := primalSweepAux oracle b hli m
    if hm : (m + 1) * k ≤ n then
      let c := primalSolve oracle m prev.val prev.property.1 hm
      have hupd := isBlockUpdate_primalSolve oracle m prev.val prev.property.1 hm
      ⟨c, hupd.li, hupd.span_eq.trans prev.property.2.1,
        (hupd.slideDetPotential_eq_of_primal prev.property.1).trans prev.property.2.2⟩
    else prev

private theorem primalSweepAux_primal {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (m : ℕ) :
    ∀ i < m, 0 < k → (hi : (i + 1) * k ≤ n) →
      IsSVPReduced δ (projBlock (primalSweepAux oracle b hli m).val (i * k) k
        (by rw [Nat.add_one_mul] at hi; omega)) := by
  induction m with
  | zero => intro i hi0; omega
  | succ m ih =>
    intro i him hk hi
    dsimp only [primalSweepAux]
    by_cases hm : (m + 1) * k ≤ n
    · simp only [hm, ↓reduceDIte]
      have hupd := isBlockUpdate_primalSolve oracle m
        (primalSweepAux oracle b hli m).val (primalSweepAux oracle b hli m).property.1 hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 him with hlt | rfl
      · rw [hupd.projBlock_eq_of_primal_before hlt hi]
        exact ih i hlt hk hi
      · exact isSVPReduced_primalSolve oracle i _ _ hi
    · simp only [hm, ↓reduceDIte]
      rcases Nat.lt_succ_iff_lt_or_eq.1 him with hlt | rfl
      · exact ih i hlt hk hi
      · exact absurd hi hm

private noncomputable def dualSolve {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ) (θ : ℝ)
    (i : ℕ) {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (hi : (i + 1) * k + 1 ≤ n) :
    Fin n → E :=
  open Classical in
  if IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k (by rw [Nat.add_one_mul] at hi; omega))
  then b
  else
    let ha : i * k + 1 + k ≤ n := by rw [Nat.add_one_mul] at hi; omega
    let hli_u : LinearIndependent ℝ (projBlock b (i * k + 1) k ha) :=
      linearIndependent_projBlock hli ha
    blockLift b (i * k + 1) k ha (revDualFamily (oracle.li (linearIndependent_revDualFamily hli_u)))

private theorem dualSolve_props {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ)
    (oracle : BlockSVPOracle E k δ) (i : ℕ) {n : ℕ} (b : Fin n → E)
    (hli : LinearIndependent ℝ b) (hi : (i + 1) * k + 1 ≤ n) :
    LinearIndependent ℝ (dualSolve oracle θ i b hli hi) ∧
      Submodule.span ℤ (Set.range (dualSolve oracle θ i b hli hi)) =
        Submodule.span ℤ (Set.range b) ∧
      slideDetPotential k (dualSolve oracle θ i b hli hi) ≤ slideDetPotential k b ∧
      (IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
          (by rw [Nat.add_one_mul] at hi; omega)) → dualSolve oracle θ i b hli hi = b) ∧
      (¬ IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
          (by rw [Nat.add_one_mul] at hi; omega)) →
        slideDetPotential k (dualSolve oracle θ i b hli hi) < θ⁻¹ * slideDetPotential k b) := by
  classical
  have ha : i * k + 1 + k ≤ n := by rw [Nat.add_one_mul] at hi; omega
  by_cases hred : IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k ha)
  · rw [dualSolve]
    split_ifs with h
    · exact ⟨hli, rfl, le_rfl, fun _ => rfl, fun h' => absurd hred h'⟩
    · exact absurd hred h
  · rw [dualSolve]
    split_ifs with h
    · exact absurd h hred
    let u := projBlock b (i * k + 1) k ha
    let hli_u : LinearIndependent ℝ u := linearIndependent_projBlock hli ha
    let hw_li := oracle.li (linearIndependent_revDualFamily hli_u)
    let c_proj := revDualFamily hw_li
    have hc_span : Submodule.span ℤ (Set.range c_proj) = Submodule.span ℤ (Set.range u) := by
      have hrw := span_revDualFamily_eq_of_span_eq hw_li (linearIndependent_revDualFamily hli_u)
        (oracle.span_eq (linearIndependent_revDualFamily hli_u))
      rwa [revDualFamily_revDualFamily hli_u] at hrw
    have hupd := isBlockUpdate_blockLift hli (i * k + 1) k ha c_proj
      (linearIndependent_revDualFamily hw_li) hc_span
    have hc_mem : ∀ j : Fin k, c_proj j ∈ Submodule.span ℤ (Set.range u) := fun j =>
      hc_span ▸ Submodule.subset_span ⟨j, rfl⟩
    have hpb : projBlock (blockLift b (i * k + 1) k ha c_proj) (i * k + 1) k ha = c_proj :=
      projBlock_blockLift b (i * k + 1) k ha c_proj hc_mem
    have hdual_c : IsDualSVPReduced δ
        (projBlock (blockLift b (i * k + 1) k ha c_proj) (i * k + 1) k ha) := by
      rw [hpb]
      refine ⟨linearIndependent_revDualFamily hw_li, ?_⟩
      rw [revDualFamily_revDualFamily hw_li]
      exact oracle.svpReduced _
    have hstep := dualSwapStep_of_blockUpdate hli hk hθ hδ hi hupd
      (by rw [hpb]; exact hc_span) hdual_c hred
    have hlt := hstep.slideDetPotential_lt hli hk
    have hle : slideDetPotential k (blockLift b (i * k + 1) k ha c_proj) ≤
        slideDetPotential k b := by
      have hinv : θ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hθ.le
      have hpot := slideDetPotential_pos k hli
      exact hlt.le.trans (mul_le_of_le_one_left hpot.le hinv)
    exact ⟨hupd.li, hupd.span_eq, hle, fun h => absurd h hred, fun _ => hlt⟩

private noncomputable def dualSweepAux {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ)
    (hδ : 0 < δ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b : Fin n → E)
    (hli : LinearIndependent ℝ b) :
    ℕ → { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      slideDetPotential k c ≤ slideDetPotential k b }
  | 0 => ⟨b, hli, rfl, le_rfl⟩
  | m + 1 =>
    let prev := dualSweepAux hk hθ hδ oracle b hli m
    if hm : (m + 1) * k + 1 ≤ n then
      let c := dualSolve oracle θ m prev.val prev.property.1 hm
      have hp := dualSolve_props hk hθ hδ oracle m prev.val prev.property.1 hm
      ⟨c, hp.1, hp.2.1.trans prev.property.2.1, hp.2.2.1.trans prev.property.2.2⟩
    else prev

private theorem dualSweepAux_eq_of_forall {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ)
    (hδ : 0 < δ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b : Fin n → E)
    (hli : LinearIndependent ℝ b) (m : ℕ)
    (hred : ∀ i < m, (hi : (i + 1) * k + 1 ≤ n) →
      IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
        (by rw [Nat.add_one_mul] at hi; omega))) :
    (dualSweepAux hk hθ hδ oracle b hli m).val = b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hprev := ih fun i hi => hred i (Nat.lt_succ_of_lt hi)
    dsimp only [dualSweepAux]
    by_cases hm : (m + 1) * k + 1 ≤ n
    · simp only [hm, ↓reduceDIte]
      have hp := dualSolve_props hk hθ hδ oracle m _
        (dualSweepAux hk hθ hδ oracle b hli m).property.1 hm
      have hred_m : IsDualSVPReduced (θ * δ)
          (projBlock (dualSweepAux hk hθ hδ oracle b hli m).val (m * k + 1) k
            (by rw [Nat.add_one_mul] at hm; omega)) := by
        simpa [hprev] using hred m (Nat.lt_succ_self m) hm
      exact (hp.2.2.2.1 hred_m).trans hprev
    · simp only [hm, ↓reduceDIte]
      exact hprev

private theorem dualSweepAux_lt_of_exists {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ)
    (hδ : 0 < δ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b : Fin n → E)
    (hli : LinearIndependent ℝ b) (m : ℕ)
    (hex : ∃ i < m, ∃ (hi : (i + 1) * k + 1 ≤ n),
      ¬ IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
        (by rw [Nat.add_one_mul] at hi; omega))) :
    slideDetPotential k (dualSweepAux hk hθ hδ oracle b hli m).val <
      θ⁻¹ * slideDetPotential k b := by
  induction m with
  | zero =>
    obtain ⟨i, hi, _⟩ := hex
    omega
  | succ m ih =>
    dsimp only [dualSweepAux]
    by_cases hprev : ∃ i < m, ∃ (hi : (i + 1) * k + 1 ≤ n),
        ¬ IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
          (by rw [Nat.add_one_mul] at hi; omega))
    · have hih := ih hprev
      by_cases hm : (m + 1) * k + 1 ≤ n
      · simp only [hm, ↓reduceDIte]
        have hp := dualSolve_props hk hθ hδ oracle m _
          (dualSweepAux hk hθ hδ oracle b hli m).property.1 hm
        exact hp.2.2.1.trans_lt hih
      · simp only [hm, ↓reduceDIte]
        exact hih
    · have hforall : ∀ i < m, (hi : (i + 1) * k + 1 ≤ n) →
          IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
            (by rw [Nat.add_one_mul] at hi; omega)) := by
        intro i him hi
        by_contra hnot
        exact hprev ⟨i, him, hi, hnot⟩
      obtain ⟨i, him, hm_i, hnot_i⟩ := hex
      have him_eq : i = m := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 him with hlt | rfl
        · exact absurd (hforall i hlt hm_i) hnot_i
        · rfl
      subst him_eq
      simp only [hm_i, ↓reduceDIte]
      have hpeq := dualSweepAux_eq_of_forall hk hθ hδ oracle b hli i hforall
      have hp := dualSolve_props hk hθ hδ oracle i _
        (dualSweepAux hk hθ hδ oracle b hli i).property.1 hm_i
      have hnot_prev : ¬ IsDualSVPReduced (θ * δ)
          (projBlock (dualSweepAux hk hθ hδ oracle b hli i).val (i * k + 1) k
            (by rw [Nat.add_one_mul] at hm_i; omega)) := by
        simpa [hpeq] using hnot_i
      simpa [hpeq] using hp.2.2.2.2 hnot_prev

private noncomputable def slideInit {k : ℕ} (hk : 0 < k) {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) :
    { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      IsPrimalBlockSVPReduced k δ c } :=
  let s := primalSweepAux oracle b hli (n / k)
  ⟨s.val, s.property.1, s.property.2.1, fun i _ hi => by
    have hil : i < n / k :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self i) ((Nat.le_div_iff_mul_le hk).2 hi)
    exact primalSweepAux_primal oracle b hli (n / k) i hil hk hi⟩

private theorem slideInit_pot_eq {k : ℕ} (hk : 0 < k) {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) :
    slideDetPotential k (slideInit hk oracle b hli).val = slideDetPotential k b :=
  (primalSweepAux oracle b hli (n / k)).property.2.2

private noncomputable def slideRound {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ)
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (s : { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b₀) ∧
      IsPrimalBlockSVPReduced k δ c }) :
    { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b₀) ∧
      IsPrimalBlockSVPReduced k δ c } :=
  open Classical in
  if IsDualBlockReduced k (θ * δ) s.val then s
  else
    let sd := dualSweepAux hk hθ hδ oracle s.val s.property.1 (n / k)
    let sp := slideInit hk oracle sd.val sd.property.1
    ⟨sp.val, sp.property.1, sp.property.2.1.trans (sd.property.2.1.trans s.property.2.1),
      sp.property.2.2⟩

/-- `T` rounds of Gama–Nguyen blockwise slide reduction using a `δ`-SVP rank-`k` oracle `oracle`
and slack `θ > 1` (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3 & §4.1). -/
noncomputable def slideReduce {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ)
    (hδ : 0 < δ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) : Fin n → E :=
  (Nat.iterate (slideRound hk hθ hδ oracle b₀) T (slideInit hk oracle b₀ hli)).val

/-- `slideReduce` preserves `ℝ`-linear independence for any round count `T`. -/
theorem slideReduce_li {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ)
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) :
    LinearIndependent ℝ (slideReduce hk hθ hδ oracle b₀ hli T) := by
  unfold slideReduce
  exact (Nat.iterate (slideRound hk hθ hδ oracle b₀) T (slideInit hk oracle b₀ hli)).property.1

/-- `slideReduce` preserves the generated lattice `span ℤ (range b₀)` for any round count `T`. -/
theorem slideReduce_span_eq {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ)
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) :
    Submodule.span ℤ (Set.range (slideReduce hk hθ hδ oracle b₀ hli T)) =
      Submodule.span ℤ (Set.range b₀) := by
  unfold slideReduce
  exact (Nat.iterate (slideRound hk hθ hδ oracle b₀) T (slideInit hk oracle b₀ hli)).property.2.1

private theorem slideReduce_primal {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ)
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) :
    IsPrimalBlockSVPReduced k δ (slideReduce hk hθ hδ oracle b₀ hli T) := by
  unfold slideReduce
  exact (Nat.iterate (slideRound hk hθ hδ oracle b₀) T (slideInit hk oracle b₀ hli)).property.2.2

private theorem slideReduce_succ_of_dual {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ)
    (hδ : 0 < δ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ)
    (hred : IsDualBlockReduced k (θ * δ) (slideReduce hk hθ hδ oracle b₀ hli T)) :
    slideReduce hk hθ hδ oracle b₀ hli (T + 1) =
      slideReduce hk hθ hδ oracle b₀ hli T := by
  rw [slideReduce, Function.iterate_succ_apply', slideRound]
  split_ifs with h
  · rfl
  · exact absurd hred h

private theorem slideReduce_round_dichotomy {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 < θ)
    (hδ : 0 < δ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) :
    IsDualBlockReduced k (θ * δ) (slideReduce hk hθ hδ oracle b₀ hli T) ∨
      slideDetPotential k (slideReduce hk hθ hδ oracle b₀ hli T) * θ ^ T ≤
        slideDetPotential k b₀ := by
  classical
  induction T with
  | zero =>
    right
    rw [slideReduce, Function.iterate_zero_apply, pow_zero, mul_one]
    exact (slideInit_pot_eq hk oracle b₀ hli).le
  | succ T ih =>
    rcases ih with hred | hpot
    · left
      rw [slideReduce_succ_of_dual hk hθ hδ oracle b₀ hli T hred]
      exact hred
    · by_cases hred : IsDualBlockReduced k (θ * δ) (slideReduce hk hθ hδ oracle b₀ hli T)
      · left
        rw [slideReduce_succ_of_dual hk hθ hδ oracle b₀ hli T hred]
        exact hred
      · right
        have hex : ∃ i < n / k, ∃ (hi : (i + 1) * k + 1 ≤ n),
            ¬ IsDualSVPReduced (θ * δ)
              (projBlock (slideReduce hk hθ hδ oracle b₀ hli T) (i * k + 1) k
                (by rw [Nat.add_one_mul] at hi; omega)) := by
          have hex0 : ∃ i, ∃ (hi : (i + 1) * k + 1 ≤ n),
              ¬ IsDualSVPReduced (θ * δ)
                (projBlock (slideReduce hk hθ hδ oracle b₀ hli T) (i * k + 1) k
                  (by rw [Nat.add_one_mul] at hi; omega)) := by
            by_contra hno
            exact hred fun i _ hi => by
              by_contra hni
              exact hno ⟨i, hi, hni⟩
          obtain ⟨i, hi, hni⟩ := hex0
          have hik : i.succ * k ≤ n := by
            have : (i + 1) * k ≤ n := by omega
            simpa [Nat.succ_eq_add_one] using this
          exact ⟨i, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) ((Nat.le_div_iff_mul_le hk).2 hik),
            hi, hni⟩
        have hlt_dual := dualSweepAux_lt_of_exists hk hθ hδ oracle
          (slideReduce hk hθ hδ oracle b₀ hli T) (slideReduce_li hk hθ hδ oracle b₀ hli T)
          (n / k) hex
        have heq_pot : slideDetPotential k (slideReduce hk hθ hδ oracle b₀ hli (T + 1)) =
            slideDetPotential k
              (dualSweepAux hk hθ hδ oracle (slideReduce hk hθ hδ oracle b₀ hli T)
                (slideReduce_li hk hθ hδ oracle b₀ hli T) (n / k)).val := by
          rw [slideReduce, Function.iterate_succ_apply', slideRound]
          split_ifs with h
          · exact absurd h hred
          · exact slideInit_pot_eq hk oracle _ _
        have hθ0 : 0 < θ := by linarith
        have hmul : slideDetPotential k (slideReduce hk hθ hδ oracle b₀ hli (T + 1)) * θ ≤
            slideDetPotential k (slideReduce hk hθ hδ oracle b₀ hli T) := by
          rw [← heq_pot, inv_mul_eq_div, lt_div_iff₀ hθ0] at hlt_dual
          exact hlt_dual.le
        calc slideDetPotential k (slideReduce hk hθ hδ oracle b₀ hli (T + 1)) * θ ^ (T + 1)
            = slideDetPotential k (slideReduce hk hθ hδ oracle b₀ hli (T + 1)) * θ * θ ^ T := by
              rw [pow_succ]
              ring
          _ ≤ slideDetPotential k (slideReduce hk hθ hδ oracle b₀ hli T) * θ ^ T :=
              mul_le_mul_of_nonneg_right hmul (pow_nonneg hθ0.le T)
          _ ≤ slideDetPotential k b₀ := hpot

private theorem slideReduce_isSlideReduced_of_pot_lt {k : ℕ} (hk : 0 < k) {θ δ L_pot : ℝ}
    (hθ : 1 < θ) (hδ : 0 < δ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ)
    (hL_low : L_pot ≤ slideDetPotential k (slideReduce hk hθ hδ oracle b₀ hli T))
    (hT : slideDetPotential k b₀ < L_pot * θ ^ T) :
    IsSlideReduced k (θ * δ) (slideReduce hk hθ hδ oracle b₀ hli T) := by
  have hdual : IsDualBlockReduced k (θ * δ) (slideReduce hk hθ hδ oracle b₀ hli T) := by
    rcases slideReduce_round_dichotomy hk hθ hδ oracle b₀ hli T with h | hpot
    · exact h
    · exfalso
      have hθ0 : 0 ≤ θ ^ T := pow_nonneg (by linarith : 0 ≤ θ) T
      have hcontra : L_pot * θ ^ T ≤ slideDetPotential k b₀ :=
        (mul_le_mul_of_nonneg_right hL_low hθ0).trans hpot
      linarith
  exact
    { linearIndependent := slideReduce_li hk hθ hδ oracle b₀ hli T
      primalBlocks := fun i hk0 hi =>
        ((slideReduce_primal hk hθ hδ oracle b₀ hli T i hk0 hi).mono
          (le_mul_of_one_le_left hδ.le hθ.le))
      dualBlocks := hdual }

/-- **Polynomial round complexity on integral-Gram lattices**
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8; §4.1, p. 15): running `slideReduce` for
`T > (k · (⌊n/k⌋(⌊n/k⌋ + 1)/2)) * log B / (2 * log θ)` rounds from an integral-Gram basis `b₀`
with `‖b₀ j‖² ≤ B` produces a `(θ * δ, k)`-slide-reduced basis of `span ℤ (range b₀)`. -/
theorem slideReduce_isSlideReduced_of_integral {k : ℕ} (hk : 0 < k) {θ δ B : ℝ}
    (hθ : 1 < θ) (hδ : 0 < δ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (hint : HasIntegralGram b₀)
    (hB : ∀ j : Fin n, ‖b₀ j‖ ^ 2 ≤ B) (T : ℕ)
    (hT : ((k * ((n / k) * (n / k + 1) / 2) : ℕ) : ℝ) * Real.log B / (2 * Real.log θ) < T) :
    IsSlideReduced k (θ * δ) (slideReduce hk hθ hδ oracle b₀ hli T) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact
      { linearIndependent := slideReduce_li hk hθ hδ oracle b₀ hli T
        primalBlocks := fun i hk0 hi => by
          have : 1 ≤ (i + 1) * k := Nat.mul_pos (Nat.succ_pos i) hk0
          omega
        dualBlocks := fun i _ hi => by omega }
  · have hBpos : 0 < B :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (hli.ne_zero ⟨0, hn0⟩))) (hB ⟨0, hn0⟩)
    have hθ0 : 0 < θ := by linarith
    have h2log : 0 < 2 * Real.log θ := mul_pos zero_lt_two (Real.log_pos hθ)
    have hlog := (div_lt_iff₀ h2log).1 hT
    have hlog' : Real.log (B ^ (k * ((n / k) * (n / k + 1) / 2))) < Real.log (θ ^ (2 * T)) := by
      rw [Real.log_pow, Real.log_pow]
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hlog ⊢
      linarith
    have hpow := (Real.log_lt_log_iff (pow_pos hBpos _) (pow_pos hθ0 _)).1 hlog'
    have hsq_lt : slideDetPotential k b₀ ^ 2 < (θ ^ T) ^ 2 := by
      calc slideDetPotential k b₀ ^ 2
          ≤ B ^ (k * ((n / k) * (n / k + 1) / 2)) := slideDetPotential_sq_le k hB
        _ < θ ^ (2 * T) := hpow
        _ = (θ ^ T) ^ 2 := by rw [mul_comm 2 T, pow_mul]
    have hpot_lt : slideDetPotential k b₀ < 1 * θ ^ T := by
      rw [one_mul]
      have habs := sq_lt_sq.1 hsq_lt
      rwa [abs_of_pos (slideDetPotential_pos k hli), abs_of_nonneg (pow_nonneg hθ0.le T)] at habs
    have hintT : HasIntegralGram (slideReduce hk hθ hδ oracle b₀ hli T) :=
      hint.of_span_le fun j =>
        (slideReduce_span_eq hk hθ hδ oracle b₀ hli T) ▸ Submodule.subset_span ⟨j, rfl⟩
    exact slideReduce_isSlideReduced_of_pot_lt hk hθ hδ oracle b₀ hli T
      (one_le_slideDetPotential k (slideReduce_li hk hθ hδ oracle b₀ hli T) hintT) hpot_lt

/-- Termination of `slideReduce` on arbitrary finite-dimensional real lattices via
`minNormalizedDet`. -/
theorem slideReduce_exists_isSlideReduced [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k)
    {θ δ : ℝ} (hθ : 1 < θ) (hδ : 0 < δ) (oracle : BlockSVPOracle E k δ) {n : ℕ}
    (b₀ : Fin n → E) (hli : LinearIndependent ℝ b₀) :
    ∃ T : ℕ, IsSlideReduced k (θ * δ) (slideReduce hk hθ hδ oracle b₀ hli T) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact ⟨0,
      { linearIndependent := slideReduce_li hk hθ hδ oracle b₀ hli 0
        primalBlocks := fun i hk0 hi => by
          have : 1 ≤ (i + 1) * k := Nat.mul_pos (Nat.succ_pos i) hk0
          omega
        dualBlocks := fun i _ hi => by omega }⟩
  · let L_pot := ∏ i ∈ Finset.Icc 1 (n / k),
      ZLattice.minNormalizedDet (Submodule.span ℤ (Set.range b₀)) ^ (i * k)
    have hL_pos : 0 < L_pot := prod_minNormalizedDet_pos k hli hn0
    obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (slideDetPotential k b₀ / L_pot) hθ
    have hT' : slideDetPotential k b₀ < L_pot * θ ^ T := by
      rw [div_lt_iff₀ hL_pos, mul_comm] at hT
      exact hT
    exact ⟨T, slideReduce_isSlideReduced_of_pot_lt hk hθ hδ oracle b₀ hli T
      (slideDetPotential_ge_minNormalizedDet k (slideReduce_li hk hθ hδ oracle b₀ hli T)
        (slideReduce_span_eq hk hθ hδ oracle b₀ hli T)) hT'⟩

open Classical in
private noncomputable def exactBlockSVPAux (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k)
    {u : Fin k → E} (hli : LinearIndependent ℝ u) :
    { w : Fin k → E // LinearIndependent ℝ w ∧
      Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range u) ∧
      IsSVPReduced 1 w } :=
  let N := Submodule.span ℤ (Set.range u)
  let v₁ := Classical.choose (exists_shortest_vector_span hli hk)
  let hv₁ := Classical.choose_spec (exists_shortest_vector_span hli hk)
  let S := Submodule.span ℤ {v₁}
  letI : DiscreteTopology N := ZLattice.discreteTopology_span_int hli
  have hSN : IsSaturated S N := by
    have hinf := Cslib.ForMathlib.ZLattice.inf_span_singleton_eq_of_minimum N hv₁.1 hv₁.2.1 hv₁.2.2
    refine ⟨Submodule.span_le.2 (Set.singleton_subset_iff.2 hv₁.1), fun x hx hxsp => ?_⟩
    have hle : Submodule.span ℝ (S : Set E) ≤ ℝ ∙ v₁ := Submodule.span_le.2 fun y hy => by
      obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ (m : ℝ) (Submodule.mem_span_singleton_self v₁)
    have hmem : x ∈ N ⊓ (ℝ ∙ v₁).restrictScalars ℤ := ⟨hx, hle hxsp⟩
    change x ∈ ℤ ∙ Classical.choose (exists_shortest_vector_span hli hk)
    rwa [← hinf]
  have h1_li : LinearIndependent ℝ (fun _ : Fin 1 => v₁) :=
    linearIndependent_unique_iff.2 hv₁.2.1
  have h1_sp : Submodule.span ℤ (Set.range fun _ : Fin 1 => v₁) = S := by
    simp [S, Set.range_const]
  let ext := Cslib.ForMathlib.ZLattice.exists_basis_extend_of_isSaturated
    hSN (fun _ : Fin 1 => v₁) h1_li h1_sp
  let k₂ := Classical.choose ext
  let c := Classical.choose (Classical.choose_spec ext)
  have hc := Classical.choose_spec (Classical.choose_spec ext)
  have hrk : Module.finrank ℤ N = k := by
    rw [Module.finrank_eq_card_basis (Basis.span (hli.restrict_scalars' ℤ)), Fintype.card_fin]
  have hk_sum : 1 + k₂ = k := hc.1.trans hrk
  let w : Fin k → E := fun i => Fin.append (fun _ : Fin 1 => v₁) c (finCongr hk_sum.symm i)
  have hw_sp : Submodule.span ℤ (Set.range w) = N := by
    change Submodule.span ℤ (Set.range ((Fin.append (fun _ : Fin 1 => v₁) c) ∘
      finCongr hk_sum.symm)) = N
    rw [Set.range_comp, (finCongr hk_sum.symm).range_eq_univ, Set.image_univ]
    exact hc.2.2.1
  ⟨w, hc.2.1.comp _ (finCongr hk_sum.symm).injective, hw_sp, hk, by
    have hidx : finCongr hk_sum.symm ⟨0, hk⟩ = Fin.castAdd k₂ (0 : Fin 1) := Fin.ext rfl
    rw [show w ⟨0, hk⟩ = Fin.append (fun _ : Fin 1 => v₁) c (finCongr hk_sum.symm ⟨0, hk⟩) from rfl,
      hidx, Fin.append_left, hw_sp, one_mul]
    exact hv₁.2.2.le⟩

/-- Every finite-dimensional real inner product space admits an exact (`1`-SVP) rank-`k` block
oracle for every `k > 0`, obtained by extending a shortest nonzero vector to a `ℤ`-basis via
`exists_basis_extend_of_isSaturated`. -/
noncomputable def exactBlockSVPOracle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k) : BlockSVPOracle E k 1 where
  solve hu := (exactBlockSVPAux E hk hu).val
  li hu := (exactBlockSVPAux E hk hu).property.1
  span_eq hu := (exactBlockSVPAux E hk hu).property.2.1
  svpReduced hu := (exactBlockSVPAux E hk hu).property.2.2

private theorem le_rpow_of_forall_one_lt_sq {a b e : ℝ} (hb : 0 < b) (he : 0 ≤ e)
    (h : ∀ θ : ℝ, 1 < θ → a ≤ (θ ^ 2 * b) ^ e) : a ≤ b ^ e := by
  rcases eq_or_lt_of_le he with rfl | he0
  · simpa using h 2 one_lt_two
  · by_contra hnot
    have hlt : b ^ e < a := lt_of_not_ge hnot
    have hbe_pos : 0 < b ^ e := Real.rpow_pos_of_pos hb e
    have h1_lt : 1 < a / b ^ e := (one_lt_div hbe_pos).2 hlt
    have hexp_pos : 0 < 1 / (2 * e) := div_pos zero_lt_one (mul_pos zero_lt_two he0)
    let r := (a / b ^ e) ^ (1 / (2 * e))
    have hr1 : 1 < r :=
      (Real.one_rpow (1 / (2 * e))) ▸ Real.rpow_lt_rpow zero_le_one h1_lt hexp_pos
    let θ := (1 + r) / 2
    have hθ1 : 1 < θ := by
      dsimp [θ]
      linarith
    have hθr : θ < r := by
      dsimp [θ]
      linarith
    have hpow_lt : θ ^ (2 * e) < r ^ (2 * e) :=
      Real.rpow_lt_rpow (by linarith) hθr (mul_pos zero_lt_two he0)
    have hr_pow : r ^ (2 * e) = a / b ^ e := by
      dsimp [r]
      rw [← Real.rpow_mul (by positivity),
        show 1 / (2 * e) * (2 * e) = 1 by field_simp [he0.ne'], Real.rpow_one]
    have hθ_eq : (θ ^ 2 * b) ^ e = θ ^ (2 * e) * b ^ e := by
      rw [Real.mul_rpow (by positivity) hb.le, ← Real.rpow_natCast θ 2,
        ← Real.rpow_mul (by linarith), Nat.cast_ofNat, mul_comm 2 e]
    have hcontra : a < a := by
      calc a ≤ (θ ^ 2 * b) ^ e := h θ hθ1
        _ = θ ^ (2 * e) * b ^ e := hθ_eq
        _ < (a / b ^ e) * b ^ e := mul_lt_mul_of_pos_right (hpow_lt.trans_eq hr_pow) hbe_pos
        _ = a := div_mul_cancel₀ a hbe_pos.ne'
    exact lt_irrefl a hcontra

private theorem exists_basis_isZLattice {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Fin n → EuclideanSpace ℝ (Fin n),
      LinearIndependent ℝ b ∧ Submodule.span ℤ (Set.range b) = L := by
  obtain ⟨b, hb_li, hb_sp⟩ := ZLattice.exists_basis_of_discrete L
  have hdim : Module.finrank ℝ (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n)))) = n := by
    rw [IsZLattice.span_top (K := ℝ) (L := L), finrank_top, finrank_euclideanSpace_fin]
  refine ⟨fun i => b (finCongr hdim.symm i), hb_li.comp _ (finCongr hdim.symm).injective, ?_⟩
  change Submodule.span ℤ (Set.range (b ∘ finCongr hdim.symm)) = L
  rw [Set.range_comp, (finCongr hdim.symm).range_eq_univ, Set.image_univ]
  exact hb_sp

private theorem ratio_le_of_norm_zero_le {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 0 < n) {b : Fin n → EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ b)
    (hsp : Submodule.span ℤ (Set.range b) = L) {C : ℝ}
    (hb0 : ‖b ⟨0, hn⟩‖ ≤ C * ZLattice.latticeDet L ^ (((n : ℕ) : ℝ)⁻¹)) :
    ZLattice.minimum L ^ 2 /
        ZLattice.covolume L MeasureTheory.volume ^ ((2 : ℝ) / n) ≤ C ^ 2 := by
  have hmem : b ⟨0, hn⟩ ∈ L := hsp ▸ Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
  have hmin : ZLattice.minimum L ≤ ‖b ⟨0, hn⟩‖ :=
    ZLattice.minimum_le_norm hmem (hli.ne_zero ⟨0, hn⟩)
  have hdet_pos : 0 < ZLattice.latticeDet L := ZLattice.latticeDet_pos L
  have hsq : ZLattice.minimum L ^ 2 ≤ C ^ 2 * ZLattice.latticeDet L ^ ((2 : ℝ) / n) := by
    have h1 := pow_le_pow_left₀ (ZLattice.minimum_nonneg L) (hmin.trans hb0) 2
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdet_pos.le, Nat.cast_ofNat,
      inv_mul_eq_div] at h1
    exact h1
  rw [← ZLattice.latticeDet_eq_covolume L]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hdet_pos _)).2 hsq

/-- **Blockwise Mordell's inequality** via slide reduction
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §4, p. 14): for `k ≥ 2` and `p ≥ 1`,
`γ_{p k} ≤ γ_k^{(p k - 1) / (k - 1)}`. -/
theorem mordell_inequality_dvd {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) :
    hermiteConstant (p * k) ≤ hermiteConstant k ^ (((p * k : ℝ) - 1) / ((k : ℝ) - 1)) := by
  have hk0 : 0 < k := by omega
  have hpk0 : 0 < p * k := Nat.mul_pos hp hk0
  have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hexp_nn : 0 ≤ (((p * k : ℕ) : ℝ) - 1) / ((k : ℝ) - 1) := by
    have h1 : (1 : ℝ) ≤ (p * k : ℕ) := by exact_mod_cast hpk0
    exact div_nonneg (by linarith) (by linarith)
  refine hermiteConstant_le_of_forall hpk0 fun L _ _ => ?_
  obtain ⟨b₀, hli₀, hsp₀⟩ := exists_basis_isZLattice L
  let oracle := exactBlockSVPOracle (EuclideanSpace ℝ (Fin (p * k))) hk0
  have hstep : ∀ θ : ℝ, 1 < θ →
      ZLattice.minimum L ^ 2 /
          ZLattice.covolume L MeasureTheory.volume ^ ((2 : ℝ) / ((p * k : ℕ) : ℝ)) ≤
        (θ ^ 2 * hermiteConstant k) ^ ((((p * k : ℕ) : ℝ) - 1) / ((k : ℝ) - 1)) := by
    intro θ hθ
    obtain ⟨T, hb⟩ := slideReduce_exists_isSlideReduced hk0 hθ one_pos oracle b₀ hli₀
    have hb_sp : Submodule.span ℤ (Set.range (slideReduce hk0 hθ one_pos oracle b₀ hli₀ T)) =
        L :=
      (slideReduce_span_eq hk0 hθ one_pos oracle b₀ hli₀ T).trans hsp₀
    have hsvp := hb.isHSVPReduced hk hp rfl
    rw [mul_one] at hb hsvp
    obtain ⟨_, hnorm⟩ := hsvp
    rw [hb_sp] at hnorm
    have hbase_nn : 0 ≤ θ ^ 2 * hermiteConstant k :=
      mul_nonneg (sq_nonneg θ) (hermiteConstant_pos hk0).le
    have hC := ratio_le_of_norm_zero_le L hpk0 hb.linearIndependent hb_sp hnorm
    have hsq :
        ((θ ^ 2 * hermiteConstant k) ^ ((((p * k : ℕ) : ℝ) - 1) / (2 * ((k : ℝ) - 1)))) ^ 2 =
          (θ ^ 2 * hermiteConstant k) ^ ((((p * k : ℕ) : ℝ) - 1) / ((k : ℝ) - 1)) := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hbase_nn, Nat.cast_ofNat]
      congr 1
      field_simp [hk1]
    exact hC.trans_eq hsq
  have hres := le_rpow_of_forall_one_lt_sq (hermiteConstant_pos hk0) hexp_nn hstep
  simpa only [Nat.cast_mul] using hres

/-- One-step Mordell inequality (`γ_{d + 1} ≤ γ_d^{d / (d - 1)}` for `d ≥ 2`), obtained from
`slideReduce` with `k = d` and `Fact 2.1` (`IsTwinReduced.latticeDet_rpow_bounds`). -/
theorem mordell_inequality_succ {d : ℕ} (hd : 2 ≤ d) :
    hermiteConstant (d + 1) ≤ hermiteConstant d ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_nn : 0 ≤ (d : ℝ) / ((d : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg d) (by linarith)
  refine hermiteConstant_le_of_forall (Nat.succ_pos d) fun L _ _ => ?_
  obtain ⟨b₀, hli₀, hsp₀⟩ := exists_basis_isZLattice L
  refine le_rpow_of_forall_one_lt_sq (hermiteConstant_pos hd0) hexp_nn fun θ hθ => ?_
  let oracle := exactBlockSVPOracle (EuclideanSpace ℝ (Fin (d + 1))) hd0
  obtain ⟨T, hb⟩ := slideReduce_exists_isSlideReduced hd0 hθ one_pos oracle b₀ hli₀
  have hb_sp : Submodule.span ℤ (Set.range (slideReduce hd0 hθ one_pos oracle b₀ hli₀ T)) = L :=
    (slideReduce_span_eq hd0 hθ one_pos oracle b₀ hli₀ T).trans hsp₀
  rw [mul_one] at hb
  have hθ0 : 0 ≤ θ := by linarith
  have hpr : IsHSVPReduced (θ * Real.sqrt (hermiteConstant d))
      (projBlock (slideReduce hd0 hθ one_pos oracle b₀ hli₀ T) 0 d (by omega)) := by
    have hp0 := (hb.primalBlocks 0 hd0 (by omega)).isHSVPReduced hθ0
      (linearIndependent_projBlock hb.linearIndependent _)
    rwa [projBlock_congr_eq _ (zero_mul d) (by omega) (by omega)] at hp0
  have hdu : IsDualHSVPReduced (θ * Real.sqrt (hermiteConstant d))
      (projBlock (slideReduce hd0 hθ one_pos oracle b₀ hli₀ T) 1 d (by omega)) := by
    have hd0' := (hb.dualBlocks 0 hd0 (by omega)).isDualHSVPReduced hθ0
    rwa [projBlock_congr_eq _ (by omega : 0 * d + 1 = 1) (by omega) (by omega)] at hd0'
  have htwin : IsTwinReduced (θ * Real.sqrt (hermiteConstant d))
      (slideReduce hd0 hθ one_pos oracle b₀ hli₀ T) :=
    ⟨hb.linearIndependent, hpr, hdu⟩
  have hlow := (htwin.latticeDet_rpow_bounds hd).1
  rw [hb_sp] at hlow
  have hbase_pos : 0 < θ * Real.sqrt (hermiteConstant d) :=
    mul_pos (by linarith) (Real.sqrt_pos.2 (hermiteConstant_pos hd0))
  have hnorm : ‖slideReduce hd0 hθ one_pos oracle b₀ hli₀ T ⟨0, Nat.succ_pos d⟩‖ ≤
      (θ * Real.sqrt (hermiteConstant d)) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
        ZLattice.latticeDet L ^ (((d + 1 : ℕ) : ℝ)⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_left hlow
      (Real.rpow_nonneg hbase_pos.le ((d : ℝ) / ((d : ℝ) - 1)))
    rw [← mul_assoc, ← Real.rpow_add hbase_pos,
      show (d : ℝ) / ((d : ℝ) - 1) + -(d : ℝ) / ((d : ℝ) - 1) = 0 by ring,
      Real.rpow_zero, one_mul] at hmul
    exact hmul
  have hC := ratio_le_of_norm_zero_le L (Nat.succ_pos d) hb.linearIndependent hb_sp hnorm
  have hsq : ((θ * Real.sqrt (hermiteConstant d)) ^ ((d : ℝ) / ((d : ℝ) - 1))) ^ 2 =
      (θ ^ 2 * hermiteConstant d) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hbase_pos.le, Nat.cast_ofNat,
      mul_comm _ 2, ← eta_rpow_two θ hθ0 hd0]
  exact hC.trans_eq hsq

/-- **Mordell's inequality** (`[AggarwalLiNguyenStephensDavidowitz2019]`, §4, p. 14):
for all `2 ≤ k ≤ n`, `γ_n ≤ γ_k^{(n - 1) / (k - 1)}`. -/
theorem mordell_inequality {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    hermiteConstant n ≤ hermiteConstant k ^ (((n : ℝ) - 1) / ((k : ℝ) - 1)) := by
  have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  induction n, hkn using Nat.le_induction with
  | base =>
    simp [div_self hk1]
  | succ m hkm ih =>
    have hm2 : 2 ≤ m := hk.trans hkm
    have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hpow_nn : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) := div_nonneg (Nat.cast_nonneg m) (by linarith)
    calc hermiteConstant (m + 1)
        ≤ hermiteConstant m ^ ((m : ℝ) / ((m : ℝ) - 1)) := mordell_inequality_succ hm2
      _ ≤ (hermiteConstant k ^ (((m : ℝ) - 1) / ((k : ℝ) - 1))) ^ ((m : ℝ) / ((m : ℝ) - 1)) :=
          Real.rpow_le_rpow (hermiteConstant_pos (by omega)).le ih hpow_nn
      _ = hermiteConstant k ^ (((((m + 1 : ℕ) : ℝ) - 1) / ((k : ℝ) - 1))) := by
          rw [← Real.rpow_mul (hermiteConstant_pos (by omega)).le]
          congr 1
          rw [Nat.cast_succ]
          field_simp [hm1, hk1]
          ring

end SlideReductionAlgorithm

/-! ### 6. Concrete non-vacuity and counterexample checks -/

section SlideReductionExamples

private lemma isSVPReduced_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l : ℕ} (hl : 0 < l) {u : Fin l → E} (hu : Orthonormal ℝ u) :
    IsSVPReduced 1 u := by
  have hL : Submodule.span ℤ (Set.range u) ≠ ⊥ := fun h0 => hu.linearIndependent.ne_zero ⟨0, hl⟩ <|
    (Submodule.mem_bot ℤ).1 (h0 ▸ Submodule.subset_span ⟨⟨0, hl⟩, rfl⟩)
  refine ⟨hl, ?_⟩
  rw [hu.1 ⟨0, hl⟩, one_mul]
  exact (ZLattice.le_minimum_iff hL).2 fun _ hv hv0 => orthonormal_norm_ge_one hu hv hv0

private lemma isDualSVPReduced_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l : ℕ} (hl : 0 < l) {u : Fin l → E} (hu : Orthonormal ℝ u) :
    IsDualSVPReduced 1 u := by
  have hli := hu.linearIndependent
  have hsp_eq : Submodule.span ℤ (Set.range (revDualFamily hli)) =
      Submodule.span ℤ (Set.range u) := by
    refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_le.2 fun x hx => ?_)
    · obtain ⟨i, rfl⟩ := hx
      have hmem := (mem_span_revDualFamily_iff hli).1 (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem.1
      have hr_int : ∀ j : Fin l, ∃ z : ℤ, r j = (z : ℝ) := fun j => by
        obtain ⟨z, hz⟩ := hmem.2 (u j) (Submodule.subset_span ⟨j, rfl⟩)
        refine ⟨z, ?_⟩
        rw [← hz, ← hr, sum_inner, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu.1 j, one_pow, mul_one]
        · intro t _ htj
          rw [real_inner_smul_left, hu.2 htj, mul_zero]
      choose z hz using hr_int
      rw [← hr]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [hz j, Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · obtain ⟨j, rfl⟩ := hx
      refine (mem_span_revDualFamily_iff hli).2 ⟨Submodule.subset_span ⟨j, rfl⟩, fun y hy => ?_⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
      refine ⟨c j, ?_⟩
      simp_rw [← Int.cast_smul_eq_zsmul ℝ, inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [real_inner_self_eq_norm_sq, hu.1 j, one_pow, mul_one]
      · intro t _ htj
        rw [hu.2 htj.symm, mul_zero]
  have hL : Submodule.span ℤ (Set.range u) ≠ ⊥ := fun h0 => hli.ne_zero ⟨0, hl⟩ <|
    (Submodule.mem_bot ℤ).1 (h0 ▸ Submodule.subset_span ⟨⟨0, hl⟩, rfl⟩)
  refine ⟨hli, hl, ?_⟩
  rw [hsp_eq, norm_revDualFamily_zero hl hli, one_mul]
  have hgs : gramSchmidt ℝ u ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ =
      u ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩ := by
    refine (eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_).symm
    · rw [sub_self]
      exact Submodule.zero_mem _
    · have hsub : Submodule.span ℝ (u '' Set.Iio ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩) ≤
          (ℝ ∙ u ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩)ᗮ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨j, hj, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal]
        intro z hz
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
        rw [real_inner_smul_left, hu.2 (Fin.ne_of_lt (Set.mem_Iio.1 hj)).symm, mul_zero]
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [real_inner_comm]
      exact hsub hy _ (Submodule.mem_span_singleton_self _)
  rw [hgs, hu.1 ⟨l - 1, Nat.sub_lt hl zero_lt_one⟩, inv_one]
  exact (ZLattice.le_minimum_iff hL).2 fun _ hv hv0 => orthonormal_norm_ge_one hu hv hv0

private example :
    IsSlideReduced 2 1 (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  refine
    { linearIndependent := e.orthonormal.linearIndependent
      primalBlocks := fun i hk hi => by
        have hblk : Orthonormal ℝ (projBlock e (i * 2) 2 (by omega)) := by
          rw [projBlock_orthonormal e.orthonormal]
          exact e.orthonormal.comp _ fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)
        exact isSVPReduced_of_orthonormal hk hblk
      dualBlocks := fun i hk hi => by
        have hblk : Orthonormal ℝ (projBlock e (i * 2 + 1) 2 (by omega)) := by
          rw [projBlock_orthonormal e.orthonormal]
          exact e.orthonormal.comp _ fun _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h)
        exact isDualSVPReduced_of_orthonormal hk hblk }

private example :
    let s : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i =>
      (if i = 0 then (2 : ℝ) else 1) • EuclideanSpace.basisFun (Fin 4) ℝ i
    ¬ IsSVPReduced 1 s ∧ ¬ IsSlideReduced 2 1 s := by
  intro s
  have hs0_norm : ‖s 0‖ = 2 := by
    have hnorm : ‖(EuclideanSpace.basisFun (Fin 4) ℝ) 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 0
    simp only [s, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      hnorm, mul_one]
  have hs1_norm : ‖s 1‖ = 1 := by
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have hnorm : ‖(EuclideanSpace.basisFun (Fin 4) ℝ) 1‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 1
    simp only [s, h10, ↓reduceIte, one_smul, hnorm]
  have hs1_ne : s 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hs1_norm]; norm_num)
  have hmin : ZLattice.minimum (Submodule.span ℤ (Set.range s)) ≤ 1 :=
    (ZLattice.minimum_le_norm (L := Submodule.span ℤ (Set.range s))
      (Submodule.subset_span ⟨(1 : Fin 4), rfl⟩) hs1_ne).trans_eq hs1_norm
  refine ⟨fun ⟨h0, hle⟩ => by
    rw [show (⟨0, h0⟩ : Fin 4) = 0 from Fin.ext rfl] at hle
    linarith, fun hslide => ?_⟩
  have hp0 := hslide.primalBlocks 0 (by decide) (by decide)
  rw [projBlock_congr_eq s (zero_mul 2) (by decide) (by decide),
    projBlock_zero s (by decide)] at hp0
  let s2 : Fin 2 → EuclideanSpace ℝ (Fin 4) := s ∘ Fin.castLE (by decide : 2 ≤ 4)
  change IsSVPReduced 1 s2 at hp0
  obtain ⟨h0', hle⟩ := hp0
  have hs0' : ‖s2 ⟨0, h0'⟩‖ = 2 := by
    have h0eq : s2 ⟨0, h0'⟩ = s 0 := congrArg s (Fin.ext rfl)
    rw [h0eq, hs0_norm]
  have hs1_mem : s 1 ∈ Submodule.span ℤ (Set.range s2) :=
    Submodule.subset_span ⟨(1 : Fin 2), congrArg s (Fin.ext rfl)⟩
  have hmin2 : ZLattice.minimum (Submodule.span ℤ (Set.range s2)) ≤ 1 :=
    (ZLattice.minimum_le_norm (L := Submodule.span ℤ (Set.range s2)) hs1_mem hs1_ne).trans_eq
      hs1_norm
  linarith

end SlideReductionExamples

end Cslib.Algorithms.LatticeReduction
