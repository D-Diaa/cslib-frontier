/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Crypto.Computational.SIS.SelfTargetFork
public import CslibFrontier.Foundations.Algebra.Negacyclic

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BDLOP Lattice Commitments and Zero-Knowledge Opening / Relation Proofs

This module formalizes the structured-lattice commitment scheme of Baum, Damgård, Lyubashevsky,
Oechsner, and Peikert ([BaumDLOP2018], SCN 2018) over the negacyclic polynomial ring
`R_q = ℤ_q[X] / (X^d + 1)`, together with its computational binding reduction to Module-SIS,
its computational hiding reduction to decision Module-LWE in systematic key form, its
Fiat–Shamir-with-aborts opening proofs ([Lyubashevsky2009], [Lyubashevsky2012]) and random-oracle
self-target forking bound, and its zero-knowledge proofs for linear and multiplicative relations
(`m₃ = m₁ * m₂`) across committed polynomials.

Compared to `Cslib.Crypto.Commitment.Scheme`, BDLOP uses **relaxed openings** `(f_bar, r, m)`
with an invertible relaxation factor `bdlopCastPoly f_bar` in `Negacyclic (ZMod q) d` and fixed
shortness bounds `(B_f, B_open)`, so relaxed binding is proved directly against `ModuleSIS` rather
than exact `Scheme.bindingExperiment`.

## Main definitions

* `Cslib.Crypto.bdlopCastPoly`, `Cslib.Crypto.castPolyVec`, `Cslib.Crypto.polyScale`:
  coefficientwise reduction into `Negacyclic (ZMod q) d` and polynomial-vector scaling over
  `R[X] / (X^d + 1)`.
* `Cslib.Crypto.BDLOPKey`, `Cslib.Crypto.BDLOPCommitment`, `Cslib.Crypto.bdlopCommit`,
  `Cslib.Crypto.IsBDLOPRelaxedOpening`: BDLOP commitment keys, commitments
  `com = (A₁ · r, A₂ · r + m)`, and relaxed openings `(f_bar, r, m)` guarded by
  `IsUnit (bdlopCastPoly f_bar)`.
* `Cslib.Crypto.bdlopSystematicKey`, `Cslib.Crypto.bdlopHidingGame`,
  `Cslib.Crypto.bdlopUniformGame`, `Cslib.Crypto.bdlopHidingDistinguisher`,
  `Cslib.Crypto.bdlopHidingXorDistinguisher`: systematic BDLOP keys
  `A₁ = [I | 0 | A'₁]`, `A₂ = [0 | I | A'₂]` and hiding games/distinguishers.
* `Cslib.Crypto.bdlopOpeningCommit`, `Cslib.Crypto.bdlopOpeningRespond`,
  `Cslib.Crypto.BDLOPOpeningVerify`, `Cslib.Crypto.BDLOPHiddenOpeningVerify`: Fiat–Shamir-with-
  aborts opening protocols (known-message and hidden-message variants).
* `Cslib.Crypto.bdlopAugmentedMatrix`: augmented matrix `[A₁ | -t₁]` embedding Fiat–Shamir
  opening verification into `ModuleSIS.SelfTarget`.
* `Cslib.Crypto.BDLOPLinCommit`, `Cslib.Crypto.BDLOPLinVerify`, `Cslib.Crypto.BDLOPMulCommit`,
  `Cslib.Crypto.BDLOPMulResponse`, `Cslib.Crypto.BDLOPMulVerify`: zero-knowledge protocols for
  linear relations `m₃ = α * m₁ + β * m₂ + γ` and multiplicative relations `m₃ = m₁ * m₂`.

## Main results

* `Cslib.Crypto.bdlop_binding_of_moduleSIS`: any two valid relaxed openings `(f₁, r₁, m₁)` and
  `(f₂, r₂, m₂)` of the same commitment with `m₁ ≠ m₂` and invertible `bdlopCastPoly f₁`,
  `bdlopCastPoly f₂` in `Negacyclic (ZMod q) d` yield a `ModuleSIS.IsSolution`
  `z = f₂ * r₁ - f₁ * r₂` with `‖z‖_∞ ≤ 2 * d * B_f * B_open`.
* `Cslib.Crypto.bdlop_hiding_of_moduleLWE`: in systematic key form, the hiding distinguishing
  advantage between any two messages `m₀, m₁` is at most `2 * ModuleLWE.advantage`.
* `Cslib.Crypto.bdlop_openingProof_complete`, `Cslib.Crypto.bdlop_openingProof_specialSound`,
  `Cslib.Crypto.bdlop_hiddenOpeningProof_specialSound`,
  `Cslib.Crypto.bdlop_fiatShamir_opening_fork_le`: completeness, 2-challenge relaxed-opening
  extraction guarded by `IsUnit (bdlopCastPoly (c₁ - c₂))`, and ROM self-target forking bound.
* `Cslib.Crypto.bdlop_linProof_complete`, `Cslib.Crypto.bdlop_linProof_relaxedSound`:
  2-challenge complete and relaxed-sound linear relation proof.
* `Cslib.Crypto.bdlop_mulProof_complete`, `Cslib.Crypto.bdlop_mulProof_extractOpenings`,
  `Cslib.Crypto.bdlop_mulProof_relaxedSound`: completeness for `m₃ = m₁ * m₂`, 2-challenge relaxed
  opening extraction, and 3-challenge multiplicative extraction (yielding either relaxed openings
  satisfying `m₃ = m₁ * m₂` or a `ModuleSIS.IsSolution` for `key.A₁`; degree-2 checks over
  arbitrary `R_q` messages with two prover-chosen masks `(v₀, v₁)` require three
  pairwise-invertible challenges).

## References

* [C. Baum, I. Damgård, V. Lyubashevsky, S. Oechsner, and C. Peikert, *More Efficient Commitments
  from Structured Lattice Assumptions*][BaumDLOP2018], SCN 2018.
* [V. Lyubashevsky, *Fiat-Shamir with Aborts: Applications to Lattice and Factoring-Based
  Signatures*][Lyubashevsky2009], ASIACRYPT 2009.
* [V. Lyubashevsky, *Lattice Signatures without Trapdoors*][Lyubashevsky2012], EUROCRYPT 2012.
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Probability
open scoped _root_.Matrix ENNReal NNReal

/-! ### Negacyclic Ring Casts and Polynomial-Vector Scaling -/

/-- Reduce an integer coefficient vector `f : Fin d → ℤ` modulo `q` into the negacyclic ring
`Negacyclic (ZMod q) d`. -/
@[expose] def bdlopCastPoly {d q : ℕ} (f : Fin d → ℤ) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun i => (f i : ZMod q)

/-- Reduce a vector of integer polynomials `r : Fin k → Fin d → ℤ` coefficientwise modulo `q`. -/
@[expose] def castPolyVec {k d q : ℕ} (r : Fin k → Fin d → ℤ) : Fin k → Fin d → ZMod q :=
  fun j i => (r j i : ZMod q)

/-- Scale a module polynomial vector `r : Fin k → Fin d → R` coordinatewise by a polynomial
`f : Fin d → R` using negacyclic multiplication `negacyclicMul`. -/
@[expose] def polyScale {k d : ℕ} {R : Type*} [Ring R]
    (f : Fin d → R) (r : Fin k → Fin d → R) : Fin k → Fin d → R :=
  fun j => negacyclicMul f (r j)

/-- Coefficientwise reduction of `0` is `0` in `Negacyclic (ZMod q) d`. -/
@[simp] theorem bdlopCastPoly_zero {d q : ℕ} : bdlopCastPoly (d := d) (q := q) 0 = 0 := by
  ext i
  simp [bdlopCastPoly]

/-- Coefficientwise reduction preserves addition into `Negacyclic (ZMod q) d`. -/
@[simp] theorem bdlopCastPoly_add {d q : ℕ} (a b : Fin d → ℤ) :
    bdlopCastPoly (q := q) (a + b) = bdlopCastPoly a + bdlopCastPoly b := by
  ext i
  simp [bdlopCastPoly]

/-- Coefficientwise reduction preserves negation into `Negacyclic (ZMod q) d`. -/
@[simp] theorem bdlopCastPoly_neg {d q : ℕ} (a : Fin d → ℤ) :
    bdlopCastPoly (q := q) (-a) = -bdlopCastPoly a := by
  ext i
  simp [bdlopCastPoly]

/-- Coefficientwise reduction preserves subtraction into `Negacyclic (ZMod q) d`. -/
@[simp] theorem bdlopCastPoly_sub {d q : ℕ} (a b : Fin d → ℤ) :
    bdlopCastPoly (q := q) (a - b) = bdlopCastPoly a - bdlopCastPoly b := by
  ext i
  simp [bdlopCastPoly]

/-- Coefficientwise reduction preserves the constant polynomial `1`. -/
@[simp] theorem bdlopCastPoly_coeffs_one {d q : ℕ} :
    bdlopCastPoly (q := q) (1 : Negacyclic ℤ d).coeffs = 1 := by
  ext i
  simp only [bdlopCastPoly, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_one]
  split_ifs <;> simp

/-- Coefficientwise reduction preserves negacyclic multiplication. -/
theorem bdlopCastPoly_negacyclicMul {d q : ℕ} (a b : Fin d → ℤ) :
    bdlopCastPoly (q := q) (negacyclicMul a b) = bdlopCastPoly a * bdlopCastPoly b := by
  ext i
  have h := congrFun (map_negacyclicMul (Int.castRingHom (ZMod q)) a b) i
  simpa [bdlopCastPoly, Function.comp_def] using h

/-- `castPolyVec` maps `0` to `0`. -/
@[simp] theorem castPolyVec_zero {k d q : ℕ} : castPolyVec (k := k) (d := d) (q := q) 0 = 0 := by
  funext j i
  simp [castPolyVec]

/-- `castPolyVec` preserves addition. -/
@[simp] theorem castPolyVec_add {k d q : ℕ} (a b : Fin k → Fin d → ℤ) :
    castPolyVec (q := q) (a + b) = castPolyVec a + castPolyVec b := by
  funext j i
  simp [castPolyVec]

/-- `castPolyVec` preserves subtraction. -/
@[simp] theorem castPolyVec_sub {k d q : ℕ} (a b : Fin k → Fin d → ℤ) :
    castPolyVec (q := q) (a - b) = castPolyVec a - castPolyVec b := by
  funext j i
  simp [castPolyVec]

/-- `castPolyVec` commutes with `polyScale`. -/
theorem castPolyVec_polyScale {k d q : ℕ} (f : Fin d → ℤ) (r : Fin k → Fin d → ℤ) :
    castPolyVec (q := q) (polyScale f r) =
      polyScale (bdlopCastPoly (q := q) f).coeffs (castPolyVec r) := by
  funext j i
  exact congrFun (map_negacyclicMul (Int.castRingHom (ZMod q)) f (r j)) i

/-- Scaling by the constant polynomial `1` is the identity. -/
@[simp] theorem polyScale_one {k d : ℕ} {R : Type*} [Ring R] (r : Fin k → Fin d → R) :
    polyScale (1 : Negacyclic R d).coeffs r = r := by
  funext j
  exact Negacyclic.one_negacyclicMul (r j)

/-- Scaling by `0` gives `0`. -/
@[simp] theorem polyScale_zero_left {k d : ℕ} {R : Type*} [Ring R] (r : Fin k → Fin d → R) :
    polyScale 0 r = 0 := by
  funext j
  exact zero_negacyclicMul (r j)

/-- Scaling `0` gives `0`. -/
@[simp] theorem polyScale_zero_right {k d : ℕ} {R : Type*} [Ring R] (f : Fin d → R) :
    polyScale f (0 : Fin k → Fin d → R) = 0 := by
  funext j
  exact negacyclicMul_zero f

/-- `polyScale` distributes over addition on the left. -/
theorem polyScale_add_left {k d : ℕ} {R : Type*} [Ring R]
    (a b : Fin d → R) (r : Fin k → Fin d → R) :
    polyScale (a + b) r = polyScale a r + polyScale b r := by
  funext j
  exact add_negacyclicMul a b (r j)

/-- `polyScale` distributes over subtraction on the left. -/
theorem polyScale_sub_left {k d : ℕ} {R : Type*} [Ring R]
    (a b : Fin d → R) (r : Fin k → Fin d → R) :
    polyScale (a - b) r = polyScale a r - polyScale b r := by
  funext j
  exact sub_negacyclicMul a b (r j)

/-- `polyScale` distributes over addition on the right. -/
theorem polyScale_add_right {k d : ℕ} {R : Type*} [Ring R]
    (f : Fin d → R) (r s : Fin k → Fin d → R) :
    polyScale f (r + s) = polyScale f r + polyScale f s := by
  funext j
  exact negacyclicMul_add f (r j) (s j)

/-- `polyScale` distributes over subtraction on the right. -/
theorem polyScale_sub_right {k d : ℕ} {R : Type*} [Ring R]
    (f : Fin d → R) (r s : Fin k → Fin d → R) :
    polyScale f (r - s) = polyScale f r - polyScale f s := by
  funext j
  exact negacyclicMul_sub f (r j) (s j)

/-- Nested `polyScale` commutes over a commutative ring. -/
theorem polyScale_comm_apply {k d : ℕ} {R : Type*} [CommRing R]
    (a b : Fin d → R) (r : Fin k → Fin d → R) :
    polyScale a (polyScale b r) = polyScale b (polyScale a r) := by
  funext j
  simp only [polyScale, ← negacyclicMul_assoc, negacyclicMul_comm a b]

/-- `moduleSISMap` commutes with subtraction. -/
theorem moduleSISMap_sub {n_b k d q : ℕ}
    (A : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (y z : Fin k → Fin d → ZMod q) :
    moduleSISMap A (y - z) = moduleSISMap A y - moduleSISMap A z := by
  funext i
  simp only [moduleSISMap, Pi.sub_apply, negacyclicMul_sub, Finset.sum_sub_distrib]

/-- `moduleSISMap` is `R_q`-linear with respect to `polyScale`. -/
theorem moduleSISMap_polyScale {n_b k d q : ℕ}
    (A : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (f : Fin d → ZMod q) (r : Fin k → Fin d → ZMod q) :
    moduleSISMap A (polyScale f r) = polyScale f (moduleSISMap A r) := by
  funext i
  simp only [moduleSISMap, polyScale, negacyclicMul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← negacyclicMul_assoc, negacyclicMul_comm (A i j) f, negacyclicMul_assoc]

/-- Left cancellation of `polyScale` by a unit in `Negacyclic (ZMod q) d`. -/
theorem eq_of_polyScale_eq_of_isUnit {k d q : ℕ} {f : Fin d → ZMod q}
    (hf : IsUnit (Negacyclic.ofCoeffs f)) {u v : Fin k → Fin d → ZMod q}
    (h : polyScale f u = polyScale f v) : u = v := by
  obtain ⟨u₀, hu₀⟩ := hf
  funext j
  have hj : Negacyclic.ofCoeffs f * Negacyclic.ofCoeffs (u j) =
      Negacyclic.ofCoeffs f * Negacyclic.ofCoeffs (v j) := by
    simpa only [polyScale, Negacyclic.ofCoeffs_negacyclicMul] using
      congrArg Negacyclic.ofCoeffs (congrFun h j)
  rw [← hu₀] at hj
  have hmul := congrArg (fun x => (↑u₀⁻¹ : Negacyclic (ZMod q) d) * x) hj
  simp only [← mul_assoc, Units.inv_mul, one_mul] at hmul
  simpa only [Negacyclic.coeffs_ofCoeffs] using congrArg Negacyclic.coeffs hmul

/-! ### BDLOP Key, Commitment, and Relaxed Opening -/

/-- A BDLOP commitment key over `ℤ_q[X] / (X^d + 1)` consists of a binding matrix
`A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q)` and a message-hiding matrix
`A₂ : Matrix (Fin l) (Fin k) (Fin d → ZMod q)`. -/
@[ext]
structure BDLOPKey (d q n_b l k : ℕ) where
  /-- Binding matrix `A₁ ∈ R_q^{n_b × k}`. -/
  A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q)
  /-- Message matrix `A₂ ∈ R_q^{l × k}`. -/
  A₂ : Matrix (Fin l) (Fin k) (Fin d → ZMod q)

/-- A BDLOP commitment `(t₁, t₂) ∈ R_q^{n_b} × R_q^l`. -/
abbrev BDLOPCommitment (d q n_b l : ℕ) :=
  (Fin n_b → Fin d → ZMod q) × (Fin l → Fin d → ZMod q)

/-- Compute the BDLOP commitment `bdlopCommit key r m = (A₁ · r, A₂ · r + m)` over
`ℤ_q[X] / (X^d + 1)`. -/
@[expose] def bdlopCommit {d q n_b l k : ℕ} (key : BDLOPKey d q n_b l k)
    (r : Fin k → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q) : BDLOPCommitment d q n_b l :=
  (moduleSISMap key.A₁ r, moduleSISMap key.A₂ r + m)

/-- A relaxed (weak) BDLOP opening `(f_bar, r, m)` of commitment `com` with bounds `(B_f, B_open)`:
the relaxation factor `bdlopCastPoly f_bar` is a unit in `Negacyclic (ZMod q) d`, `‖f_bar‖_∞ ≤ B_f`,
`‖r‖_∞ ≤ B_open`, `A₁ · r = f_bar · com.1`, and `A₂ · r + f_bar · m = f_bar · com.2`. -/
@[expose] def IsBDLOPRelaxedOpening {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (f_bar : Fin d → ℤ) (r : Fin k → Fin d → ℤ) (m : Fin l → Fin d → ZMod q)
    (B_f B_open : ℕ) : Prop :=
  IsUnit (bdlopCastPoly (q := q) f_bar) ∧
  (∀ i, |f_bar i| ≤ B_f) ∧
  (∀ j i, |r j i| ≤ B_open) ∧
  moduleSISMap key.A₁ (castPolyVec r) = polyScale (bdlopCastPoly (q := q) f_bar).coeffs com.1 ∧
  moduleSISMap key.A₂ (castPolyVec r) + polyScale (bdlopCastPoly (q := q) f_bar).coeffs m =
    polyScale (bdlopCastPoly (q := q) f_bar).coeffs com.2

/-- Every honest BDLOP commitment with short integer randomness `‖r‖_∞ ≤ B_open` admits a relaxed
opening with unit relaxation factor `f_bar = 1`. -/
theorem bdlopCommit_isBDLOPRelaxedOpening {d q n_b l k B_f B_open : ℕ}
    (key : BDLOPKey d q n_b l k) (r : Fin k → Fin d → ℤ) (m : Fin l → Fin d → ZMod q)
    (hBf : 1 ≤ B_f) (hr : ∀ j i, |r j i| ≤ B_open) :
    IsBDLOPRelaxedOpening key (bdlopCommit key (castPolyVec r) m)
      (1 : Negacyclic ℤ d).coeffs r m B_f B_open := by
  refine ⟨by rw [bdlopCastPoly_coeffs_one]; exact isUnit_one, fun i => ?_, hr, ?_, ?_⟩
  · simp only [Negacyclic.coeffs_one]
    split_ifs <;> simp
    omega
  · simp [bdlopCommit, bdlopCastPoly_coeffs_one]
  · simp [bdlopCommit, bdlopCastPoly_coeffs_one]

/-! ### Computational Binding from Module-SIS -/

/-- Core binding extraction under explicit unit guards `hf₁ : IsUnit (bdlopCastPoly f₁)` and
`hf₂ : IsUnit (bdlopCastPoly f₂)`: two relaxed opening equations for the same commitment with
distinct messages `m₁ ≠ m₂` produce a `ModuleSIS.IsSolution` `z = f₂ · r₁ - f₁ · r₂` for
`key.A₁` of infinity norm at most `2 * d * B_f * B_open`. -/
theorem bdlop_binding_of_isUnit {d q n_b l k B_f B_open : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {f₁ f₂ : Fin d → ℤ} {r₁ r₂ : Fin k → Fin d → ℤ} {m₁ m₂ : Fin l → Fin d → ZMod q}
    (hf₁ : IsUnit (bdlopCastPoly (q := q) f₁)) (hf₂ : IsUnit (bdlopCastPoly (q := q) f₂))
    (hbf₁ : ∀ i, |f₁ i| ≤ B_f) (hbf₂ : ∀ i, |f₂ i| ≤ B_f)
    (hbr₁ : ∀ j i, |r₁ j i| ≤ B_open) (hbr₂ : ∀ j i, |r₂ j i| ≤ B_open)
    (hA1₁ :
      moduleSISMap key.A₁ (castPolyVec r₁) = polyScale (bdlopCastPoly (q := q) f₁).coeffs com.1)
    (hA1₂ :
      moduleSISMap key.A₁ (castPolyVec r₂) = polyScale (bdlopCastPoly (q := q) f₂).coeffs com.1)
    (hA2₁ : moduleSISMap key.A₂ (castPolyVec r₁) + polyScale (bdlopCastPoly (q := q) f₁).coeffs m₁ =
      polyScale (bdlopCastPoly (q := q) f₁).coeffs com.2)
    (hA2₂ : moduleSISMap key.A₂ (castPolyVec r₂) + polyScale (bdlopCastPoly (q := q) f₂).coeffs m₂ =
      polyScale (bdlopCastPoly (q := q) f₂).coeffs com.2)
    (hm : m₁ ≠ m₂) :
    ModuleSIS.IsSolution key.A₁ (2 * d * B_f * B_open) (polyScale f₂ r₁ - polyScale f₁ r₂) := by
  let z : Fin k → Fin d → ℤ := polyScale f₂ r₁ - polyScale f₁ r₂
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hcast : polyScale (bdlopCastPoly (q := q) f₂).coeffs (castPolyVec r₁) =
        polyScale (bdlopCastPoly (q := q) f₁).coeffs (castPolyVec r₂) := by
      have h0 : castPolyVec (q := q) (polyScale f₂ r₁ - polyScale f₁ r₂) = 0 := by
        rw [hz]
        exact castPolyVec_zero
      rw [castPolyVec_sub, castPolyVec_polyScale, castPolyVec_polyScale] at h0
      exact sub_eq_zero.mp h0
    have hmap :
        polyScale (bdlopCastPoly (q := q) f₂).coeffs (moduleSISMap key.A₂ (castPolyVec r₁)) =
        polyScale (bdlopCastPoly (q := q) f₁).coeffs (moduleSISMap key.A₂ (castPolyVec r₂)) := by
      rw [← moduleSISMap_polyScale, ← moduleSISMap_polyScale, hcast]
    have h1 := congrArg (polyScale (bdlopCastPoly (q := q) f₂).coeffs) hA2₁
    have h2 := congrArg (polyScale (bdlopCastPoly (q := q) f₁).coeffs) hA2₂
    simp only [polyScale_add_right] at h1 h2
    rw [polyScale_comm_apply (bdlopCastPoly (q := q) f₂).coeffs
        (bdlopCastPoly (q := q) f₁).coeffs com.2,
      ← h2, hmap] at h1
    have hprod : polyScale (bdlopCastPoly (q := q) f₂).coeffs
          (polyScale (bdlopCastPoly (q := q) f₁).coeffs m₁) =
        polyScale (bdlopCastPoly (q := q) f₂).coeffs
          (polyScale (bdlopCastPoly (q := q) f₁).coeffs m₂) := by
      rw [polyScale_comm_apply (bdlopCastPoly (q := q) f₂).coeffs
        (bdlopCastPoly (q := q) f₁).coeffs m₂]
      exact add_left_cancel h1
    have hmid := eq_of_polyScale_eq_of_isUnit (by simpa using hf₂) hprod
    exact hm (eq_of_polyScale_eq_of_isUnit (by simpa using hf₁) hmid)
  · intro j i
    change |negacyclicMul f₂ (r₁ j) i - negacyclicMul f₁ (r₂ j) i| ≤ _
    calc |negacyclicMul f₂ (r₁ j) i - negacyclicMul f₁ (r₂ j) i|
        ≤ |negacyclicMul f₂ (r₁ j) i| + |negacyclicMul f₁ (r₂ j) i| := abs_sub _ _
      _ ≤ (d : ℤ) * B_f * B_open + (d : ℤ) * B_f * B_open :=
          add_le_add (abs_negacyclicMul_le hbf₂ (hbr₁ j) i) (abs_negacyclicMul_le hbf₁ (hbr₂ j) i)
      _ = ((2 * d * B_f * B_open : ℕ) : ℤ) := by push_cast; ring
  · change moduleSISMap key.A₁ (castPolyVec z) = 0
    rw [castPolyVec_sub, castPolyVec_polyScale, castPolyVec_polyScale,
      moduleSISMap_sub, moduleSISMap_polyScale, moduleSISMap_polyScale, hA1₁, hA1₂,
      polyScale_comm_apply, sub_self]

/-- **BDLOP Relaxed-Opening Binding from Module-SIS** ([BaumDLOP2018]):
any two valid relaxed openings `(f₁, r₁, m₁)` and `(f₂, r₂, m₂)` of the same commitment with
`m₁ ≠ m₂` yield an explicit `ModuleSIS.IsSolution` `z = f₂ · r₁ - f₁ · r₂` for `key.A₁` with
infinity norm at most `2 * d * B_f * B_open`. -/
theorem bdlop_binding_of_moduleSIS {d q n_b l k B_f B_open : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {f₁ f₂ : Fin d → ℤ} {r₁ r₂ : Fin k → Fin d → ℤ} {m₁ m₂ : Fin l → Fin d → ZMod q}
    (h₁ : IsBDLOPRelaxedOpening key com f₁ r₁ m₁ B_f B_open)
    (h₂ : IsBDLOPRelaxedOpening key com f₂ r₂ m₂ B_f B_open)
    (hm : m₁ ≠ m₂) :
    ModuleSIS.IsSolution key.A₁ (2 * d * B_f * B_open) (polyScale f₂ r₁ - polyScale f₁ r₂) :=
  bdlop_binding_of_isUnit key com h₁.1 h₂.1 h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1
    h₁.2.2.2.1 h₂.2.2.2.1 h₁.2.2.2.2 h₂.2.2.2.2 hm

/-- Output of a BDLOP relaxed-binding adversary: a commitment together with two candidate relaxed
openings `(f₁, r₁, m₁)` and `(f₂, r₂, m₂)`. -/
abbrev BDLOPBindingOutput (d q n_b l k : ℕ) :=
  BDLOPCommitment d q n_b l ×
    ((Fin d → ℤ) × (Fin k → Fin d → ℤ) × (Fin l → Fin d → ZMod q)) ×
    ((Fin d → ℤ) × (Fin k → Fin d → ℤ) × (Fin l → Fin d → ZMod q))

/-- The fixed-instance BDLOP relaxed-binding experiment: draw uniform `A₁, A₂`, run `𝒜`, and
check whether `𝒜` produced two valid relaxed openings of the same commitment to distinct
messages. -/
@[expose] noncomputable def bdlopBindingExperiment (q : ℕ) [NeZero q] {d n_b l k : ℕ}
    (B_f B_open : ℕ) (𝒜 : BDLOPKey d q n_b l k → ProbComp (BDLOPBindingOutput d q n_b l k)) :
    ProbComp Bool := do
  let A₁ ← ProbComp.uniform (Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
  let A₂ ← ProbComp.uniform (Matrix (Fin l) (Fin k) (Fin d → ZMod q))
  let ⟨com, ⟨f₁, r₁, m₁⟩, ⟨f₂, r₂, m₂⟩⟩ ← 𝒜 ⟨A₁, A₂⟩
  return @decide
    (IsBDLOPRelaxedOpening ⟨A₁, A₂⟩ com f₁ r₁ m₁ B_f B_open ∧
     IsBDLOPRelaxedOpening ⟨A₁, A₂⟩ com f₂ r₂ m₂ B_f B_open ∧ m₁ ≠ m₂) (Classical.propDecidable _)

/-- Module-SIS solver reduced from a BDLOP binding adversary `𝒜`: sample `A₂` uniformly, run
`𝒜 ⟨A₁, A₂⟩`, and output `f₂ · r₁ - f₁ · r₂`. -/
@[expose] noncomputable def bdlopBindingToSIS (q : ℕ) [NeZero q] {d n_b l k : ℕ}
    (𝒜 : BDLOPKey d q n_b l k → ProbComp (BDLOPBindingOutput d q n_b l k))
    (A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q)) : ProbComp (Fin k → Fin d → ℤ) := do
  let A₂ ← ProbComp.uniform (Matrix (Fin l) (Fin k) (Fin d → ZMod q))
  let ⟨_, ⟨f₁, r₁, _⟩, ⟨f₂, r₂, _⟩⟩ ← 𝒜 ⟨A₁, A₂⟩
  return polyScale f₂ r₁ - polyScale f₁ r₂

/-- Every BDLOP relaxed-binding adversary's success probability is bounded by the `ModuleSIS`
advantage of `bdlopBindingToSIS` at norm bound `2 * d * B_f * B_open`. -/
theorem bdlop_bindingAdvantage_le_moduleSIS (q : ℕ) [NeZero q] {d n_b l k : ℕ}
    (B_f B_open : ℕ) (𝒜 : BDLOPKey d q n_b l k → ProbComp (BDLOPBindingOutput d q n_b l k)) :
    Game.succProbability (ProbComp.eval (bdlopBindingExperiment q B_f B_open 𝒜)) ≤
      moduleSISAdvantage q (2 * d * B_f * B_open) (bdlopBindingToSIS q 𝒜) := by
  change (ProbComp.eval (bdlopBindingExperiment q B_f B_open 𝒜) true).toNNReal ≤
    (ProbComp.eval (moduleSISExperiment q (2 * d * B_f * B_open) (bdlopBindingToSIS q 𝒜))
      true).toNNReal
  refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [bdlopBindingExperiment, moduleSISExperiment, bdlopBindingToSIS, pmf_norm]
  refine tsum_le_tsum fun A₁ => mul_le_mul_of_nonneg_left ?_ bot_le
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun A₂ => mul_le_mul_of_nonneg_left ?_ bot_le
  refine tsum_le_tsum fun out => mul_le_mul_of_nonneg_left ?_ bot_le
  rcases out with ⟨com, ⟨f₁, r₁, m₁⟩, ⟨f₂, r₂, m₂⟩⟩
  by_cases h : IsBDLOPRelaxedOpening ⟨A₁, A₂⟩ com f₁ r₁ m₁ B_f B_open ∧
      IsBDLOPRelaxedOpening ⟨A₁, A₂⟩ com f₂ r₂ m₂ B_f B_open ∧ m₁ ≠ m₂
  · have hsol := bdlop_binding_of_moduleSIS ⟨A₁, A₂⟩ com h.1 h.2.1 h.2.2
    simp [h, hsol]
  · simp [h]

/-! ### Computational Hiding from Decision Module-LWE -/

/-- Build a systematic BDLOP key `A₁ = [I_{n_b} | 0 | A'₁]`, `A₂ = [0 | I_l | A'₂]` from a
single stacked `(n_b + l) × k_s` Module-LWE matrix `A'`. -/
@[expose] def bdlopSystematicKey {d q n_b l k_s : ℕ}
    (A' : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q)) :
    BDLOPKey d q n_b l (n_b + l + k_s) where
  A₁ := Matrix.of fun i j =>
    Fin.addCases
      (fun j₁ => Fin.addCases
        (fun j₁₁ => if i = j₁₁ then (1 : Negacyclic (ZMod q) d).coeffs else 0)
        (fun _ => 0) j₁)
      (fun j₂ => A' (Fin.castAdd l i) j₂) j
  A₂ := Matrix.of fun i j =>
    Fin.addCases
      (fun j₁ => Fin.addCases
        (fun _ => 0)
        (fun j₁₂ => if i = j₁₂ then (1 : Negacyclic (ZMod q) d).coeffs else 0) j₁)
      (fun j₂ => A' (Fin.natAdd n_b i) j₂) j

/-- Split a stacked `(n_b + l)`-vector into its top `n_b` and bottom `l` parts and shift the
bottom part by `+ m`. -/
@[expose] def splitShiftVec {d q n_b l : ℕ} (m : Fin l → Fin d → ZMod q)
    (b : Fin (n_b + l) → Fin d → ZMod q) : BDLOPCommitment d q n_b l :=
  (fun i => b (Fin.castAdd l i), (fun i => b (Fin.natAdd n_b i)) + m)

/-- Equivalence witnessing that `splitShiftVec m` is a bijection on residue polynomial vectors. -/
@[expose] def splitShiftEquiv {d q n_b l : ℕ} (m : Fin l → Fin d → ZMod q) :
    (Fin (n_b + l) → Fin d → ZMod q) ≃ BDLOPCommitment d q n_b l where
  toFun := splitShiftVec m
  invFun p := Fin.append p.1 (p.2 - m)
  left_inv b := by
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp [splitShiftVec, Fin.append_left]
    · simp [splitShiftVec, Fin.append_right]
  right_inv p := by
    rcases p with ⟨t₁, t₂⟩
    ext i x
    · simp [splitShiftVec, Fin.append_left]
    · simp [splitShiftVec, Fin.append_right]

/-- Structural Module-LWE identity for systematic BDLOP commitments: committing with randomness
`Fin.append e s` under `bdlopSystematicKey A'` equals splitting and shifting
`ModuleLWE.sample A' s e`. -/
theorem bdlopCommit_systematicKey {d q n_b l k_s : ℕ}
    (A' : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (e : Fin (n_b + l) → Fin d → ZMod q)
    (s : Fin k_s → Fin d → ZMod q)
    (m : Fin l → Fin d → ZMod q) :
    bdlopCommit (bdlopSystematicKey A') (Fin.append e s) m =
      splitShiftVec m (ModuleLWE.sample A' s e) := by
  ext i x
  · simp only [bdlopCommit, splitShiftVec, ModuleLWE.sample, moduleSISMap, bdlopSystematicKey,
      Matrix.of_apply, Pi.add_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Fin.append_left, Fin.append_right, zero_negacyclicMul, Finset.sum_const_zero, add_zero]
    have hdiag : (∑ j : Fin n_b, negacyclicMul
        (if i = j then (1 : Negacyclic (ZMod q) d).coeffs else 0) (e (Fin.castAdd l j))) =
        e (Fin.castAdd l i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdiag, add_comm]
  · simp only [bdlopCommit, splitShiftVec, ModuleLWE.sample, moduleSISMap, bdlopSystematicKey,
      Matrix.of_apply, Pi.add_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
      Fin.append_left, Fin.append_right, zero_negacyclicMul, Finset.sum_const_zero, zero_add]
    have hdiag : (∑ j : Fin l, negacyclicMul
        (if i = j then (1 : Negacyclic (ZMod q) d).coeffs else 0) (e (Fin.natAdd n_b j))) =
        e (Fin.natAdd n_b i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdiag]
    abel

/-- The real BDLOP hiding game for message `m` under a uniform systematic key and randomness
`Fin.append e s` with `s ← secretLaw` and `e ← errorLaw`. -/
@[expose] noncomputable def bdlopHidingGame {d q n_b l k_s : ℕ} [NeZero q]
    (secretLaw : PMF (Fin k_s → Fin d → ZMod q))
    (errorLaw : PMF (Fin (n_b + l) → Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + l + k_s) → BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game := do
  let A' ← PMF.uniformOfFintype (Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
  let s ← secretLaw
  let e ← errorLaw
  ProbComp.eval (D (bdlopSystematicKey A') (bdlopCommit (bdlopSystematicKey A') (Fin.append e s) m))

/-- The ideal (message-independent) hiding game giving `D` a uniform commitment under a uniform
systematic key. -/
@[expose] noncomputable def bdlopUniformGame {d q n_b l k_s : ℕ} [NeZero q]
    (D : BDLOPKey d q n_b l (n_b + l + k_s) → BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game := do
  let A' ← PMF.uniformOfFintype (Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
  let com ← PMF.uniformOfFintype (BDLOPCommitment d q n_b l)
  ProbComp.eval (D (bdlopSystematicKey A') com)

/-- Module-LWE distinguisher induced by a fixed message `m` and BDLOP hiding distinguisher `D`. -/
@[expose] def bdlopHidingDistinguisher {d q n_b l k_s : ℕ}
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + l + k_s) → BDLOPCommitment d q n_b l → ProbComp Bool)
    (A' : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (b : Fin (n_b + l) → Fin d → ZMod q) : ProbComp Bool :=
  D (bdlopSystematicKey A') (splitShiftVec m b)

/-- Single randomized Module-LWE distinguisher for the hidden-bit BDLOP hiding game between
`m₀` and `m₁`: samples a uniform bit `bit`, embeds `if bit then m₁ else m₀`, and returns
`guess ^^ bit`. -/
@[expose] noncomputable def bdlopHidingXorDistinguisher {d q n_b l k_s : ℕ}
    (m₀ m₁ : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + l + k_s) → BDLOPCommitment d q n_b l → ProbComp Bool)
    (A' : Matrix (Fin (n_b + l)) (Fin k_s) (Fin d → ZMod q))
    (b : Fin (n_b + l) → Fin d → ZMod q) : ProbComp Bool := do
  let bit ← ProbComp.uniform Bool
  let guess ← bdlopHidingDistinguisher (if bit then m₁ else m₀) D A' b
  return guess ^^ bit

/-- The real hiding game for `m` is identically `ModuleLWE.realGame` for
`bdlopHidingDistinguisher m D`. -/
theorem bdlopHidingGame_eq_moduleLWE_realGame {d q n_b l k_s : ℕ} [NeZero q]
    (secretLaw : PMF (Fin k_s → Fin d → ZMod q))
    (errorLaw : PMF (Fin (n_b + l) → Fin d → ZMod q))
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + l + k_s) → BDLOPCommitment d q n_b l → ProbComp Bool) :
    bdlopHidingGame secretLaw errorLaw m D =
      ModuleLWE.realGame secretLaw errorLaw (bdlopHidingDistinguisher m D) := by
  rw [ModuleLWE.realGame_eq_uniform_bind]
  simp only [bdlopHidingGame, bdlopHidingDistinguisher, bdlopCommit_systematicKey,
    PMF.monad_bind_eq_bind]

/-- The ideal uniform game is identically `ModuleLWE.randomGame` for
`bdlopHidingDistinguisher m D`, independent of `m`. -/
theorem bdlopUniformGame_eq_moduleLWE_randomGame {d q n_b l k_s : ℕ} [NeZero q]
    (m : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + l + k_s) → BDLOPCommitment d q n_b l → ProbComp Bool) :
    bdlopUniformGame D =
      ModuleLWE.randomGame (bdlopHidingDistinguisher m D) := by
  have hunif :
      (PMF.uniformOfFintype (Fin (n_b + l) → Fin d → ZMod q)).map (splitShiftEquiv m) =
        PMF.uniformOfFintype (BDLOPCommitment d q n_b l) := by
    relabel_uniform (splitShiftEquiv m)
  simp only [bdlopUniformGame, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment,
    bdlopHidingDistinguisher, PMF.monad_bind_eq_bind]
  refine congrArg _ (funext fun A' => ?_)
  rw [← hunif, PMF.bind_map]
  rfl

/-- Two-distinguisher triangle bound: the hiding advantage between `m₀` and `m₁` is at most the
sum of the `ModuleLWE.advantage` of `bdlopHidingDistinguisher m₀ D` and
`bdlopHidingDistinguisher m₁ D`. -/
theorem bdlop_hiding_of_moduleLWE_add {d q n_b l k_s : ℕ} [NeZero q]
    (secretLaw : PMF (Fin k_s → Fin d → ZMod q))
    (errorLaw : PMF (Fin (n_b + l) → Fin d → ZMod q))
    (m₀ m₁ : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + l + k_s) → BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game.advantage (bdlopHidingGame secretLaw errorLaw m₀ D)
        (bdlopHidingGame secretLaw errorLaw m₁ D) ≤
      ModuleLWE.advantage secretLaw errorLaw (bdlopHidingDistinguisher m₀ D) +
      ModuleLWE.advantage secretLaw errorLaw (bdlopHidingDistinguisher m₁ D) := by
  have h0 : Game.advantage (bdlopHidingGame secretLaw errorLaw m₀ D) (bdlopUniformGame D) =
      ModuleLWE.advantage secretLaw errorLaw (bdlopHidingDistinguisher m₀ D) := by
    rw [bdlopHidingGame_eq_moduleLWE_realGame, bdlopUniformGame_eq_moduleLWE_randomGame m₀,
      ModuleLWE.advantage]
  have h1 : Game.advantage (bdlopUniformGame D) (bdlopHidingGame secretLaw errorLaw m₁ D) =
      ModuleLWE.advantage secretLaw errorLaw (bdlopHidingDistinguisher m₁ D) := by
    rw [Game.advantage_comm, bdlopHidingGame_eq_moduleLWE_realGame,
      bdlopUniformGame_eq_moduleLWE_randomGame m₁, ModuleLWE.advantage]
  rw [← h0, ← h1]
  exact Game.advantage_triangle _ (bdlopUniformGame D) _

/-- **BDLOP Computational Hiding from Decision Module-LWE** ([BaumDLOP2018]):
in systematic key form, the hiding advantage between any two messages `m₀, m₁` is at most
`2 * ModuleLWE.advantage` against the single hidden-bit distinguisher
`bdlopHidingXorDistinguisher m₀ m₁ D`. -/
theorem bdlop_hiding_of_moduleLWE {d q n_b l k_s : ℕ} [NeZero q]
    (secretLaw : PMF (Fin k_s → Fin d → ZMod q))
    (errorLaw : PMF (Fin (n_b + l) → Fin d → ZMod q))
    (m₀ m₁ : Fin l → Fin d → ZMod q)
    (D : BDLOPKey d q n_b l (n_b + l + k_s) → BDLOPCommitment d q n_b l → ProbComp Bool) :
    Game.advantage (bdlopHidingGame secretLaw errorLaw m₀ D)
        (bdlopHidingGame secretLaw errorLaw m₁ D) ≤
      2 * ModuleLWE.advantage secretLaw errorLaw (bdlopHidingXorDistinguisher m₀ m₁ D) := by
  let g₀ : Bool → Game := fun bit =>
    bdlopHidingGame secretLaw errorLaw (if bit then m₁ else m₀) D
  let g₁ : Bool → Game := fun _ => bdlopUniformGame D
  have hreal :
      ((PMF.uniformOfFintype Bool).bind fun bit =>
          (g₀ bit).map (fun guess => guess ^^ bit)) =
        ModuleLWE.realGame secretLaw errorLaw (bdlopHidingXorDistinguisher m₀ m₁ D) := by
    have h0 : ∀ bit : Bool, g₀ bit =
        ModuleLWE.realGame secretLaw errorLaw
          (bdlopHidingDistinguisher (if bit then m₁ else m₀) D) :=
      fun bit => bdlopHidingGame_eq_moduleLWE_realGame secretLaw errorLaw _ D
    simp only [h0, ModuleLWE.realGame_eq_uniform_bind, bdlopHidingXorDistinguisher, pmf_norm,
      ProbComp.eval_uniform]
    pmf_swap
  have hrand :
      ((PMF.uniformOfFintype Bool).bind fun bit =>
          (g₁ bit).map (fun guess => guess ^^ bit)) =
        ModuleLWE.randomGame (bdlopHidingXorDistinguisher m₀ m₁ D) := by
    have h1 : ∀ bit : Bool, g₁ bit =
        ModuleLWE.randomGame (bdlopHidingDistinguisher (if bit then m₁ else m₀) D) :=
      fun bit => bdlopUniformGame_eq_moduleLWE_randomGame _ D
    simp only [h1, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment,
      bdlopHidingXorDistinguisher, pmf_norm, ProbComp.eval_uniform]
    pmf_swap
  have hbound := Game.advantage_le_two_mul_uniform_bool_xor g₀ g₁
  have hzero : Game.advantage (g₁ false) (g₁ true) = 0 := Game.advantage_self _
  rw [hreal, hrand, hzero, add_zero] at hbound
  simpa only [g₀, Bool.false_eq_true, ↓reduceIte, ModuleLWE.advantage] using hbound

/-! ### Fiat–Shamir-with-Aborts Opening Proof and Self-Target ROM Forking -/

/-- First prover message of the BDLOP opening proof: `w = (A₁ · y, A₂ · y)`. -/
@[expose] def bdlopOpeningCommit {d q n_b l k : ℕ} (key : BDLOPKey d q n_b l k)
    (y : Fin k → Fin d → ℤ) : BDLOPCommitment d q n_b l :=
  (moduleSISMap key.A₁ (castPolyVec y), moduleSISMap key.A₂ (castPolyVec y))

/-- Prover response of the BDLOP opening proof (Fiat–Shamir with aborts): `z = y + c · r`. -/
@[expose] def bdlopOpeningRespond {d k : ℕ} (y r : Fin k → Fin d → ℤ) (c : Fin d → ℤ) :
    Fin k → Fin d → ℤ :=
  y + polyScale c r

/-- Verifier acceptance predicate for the BDLOP opening proof of commitment `com` to message `m`
with response norm bound `B_z`. -/
@[expose] def BDLOPOpeningVerify {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (m : Fin l → Fin d → ZMod q) (B_z : ℕ)
    (w : BDLOPCommitment d q n_b l) (c : Fin d → ℤ) (z : Fin k → Fin d → ℤ) : Prop :=
  (∀ j i, |z j i| ≤ B_z) ∧
  moduleSISMap key.A₁ (castPolyVec z) = w.1 + polyScale (bdlopCastPoly (q := q) c).coeffs com.1 ∧
  moduleSISMap key.A₂ (castPolyVec z) + polyScale (bdlopCastPoly (q := q) c).coeffs m =
    w.2 + polyScale (bdlopCastPoly (q := q) c).coeffs com.2

/-- **Completeness of the BDLOP Opening Proof**: for any honest commitment
`com = bdlopCommit key (castPolyVec r) m`, mask `y`, and challenge `c` whose response
`z = y + c · r` passes the abort norm check `‖z‖_∞ ≤ B_z`, the verifier accepts. -/
theorem bdlop_openingProof_complete {d q n_b l k B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (r y : Fin k → Fin d → ℤ)
    (m : Fin l → Fin d → ZMod q) (c : Fin d → ℤ)
    (hz : ∀ j i, |bdlopOpeningRespond y r c j i| ≤ B_z) :
    BDLOPOpeningVerify key (bdlopCommit key (castPolyVec r) m) m B_z
      (bdlopOpeningCommit key y) c (bdlopOpeningRespond y r c) := by
  refine ⟨hz, ?_, ?_⟩
  · simp only [bdlopOpeningRespond, bdlopOpeningCommit, bdlopCommit,
      castPolyVec_add, castPolyVec_polyScale, moduleSISMap_add, moduleSISMap_polyScale]
  · simp only [bdlopOpeningRespond, bdlopOpeningCommit, bdlopCommit,
      castPolyVec_add, castPolyVec_polyScale, moduleSISMap_add, moduleSISMap_polyScale,
      polyScale_add_right, add_assoc]

/-- Norm-bound completeness corollary: if `‖y‖_∞ ≤ B_y`, `‖c‖_∞ ≤ B_c`, `‖r‖_∞ ≤ B_r`, and
`B_y + d * B_c * B_r ≤ B_z`, then the honest response never violates `B_z` and the verifier
accepts. -/
theorem bdlop_openingProof_complete_of_bounds {d q n_b l k B_y B_c B_r B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (r y : Fin k → Fin d → ℤ)
    (m : Fin l → Fin d → ZMod q) (c : Fin d → ℤ)
    (hy : ∀ j i, |y j i| ≤ B_y) (hc : ∀ i, |c i| ≤ B_c) (hr : ∀ j i, |r j i| ≤ B_r)
    (hB : B_y + d * B_c * B_r ≤ B_z) :
    BDLOPOpeningVerify key (bdlopCommit key (castPolyVec r) m) m B_z
      (bdlopOpeningCommit key y) c (bdlopOpeningRespond y r c) := by
  refine bdlop_openingProof_complete key r y m c fun j i => ?_
  change |y j i + negacyclicMul c (r j) i| ≤ B_z
  calc |y j i + negacyclicMul c (r j) i|
      ≤ |y j i| + |negacyclicMul c (r j) i| := abs_add_le _ _
    _ ≤ (B_y : ℤ) + (d : ℤ) * B_c * B_r := add_le_add (hy j i) (abs_negacyclicMul_le hc (hr j) i)
    _ ≤ B_z := by exact_mod_cast hB

private theorem bdlop_diff_relaxed_core {d q n_b l k B_c B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (w₁ : Fin n_b → Fin d → ZMod q) (m : Fin l → Fin d → ZMod q)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (bdlopCastPoly (q := q) (c₁ - c₂)))
    (hb₁ : ∀ j i, |z₁ j i| ≤ B_z) (hb₂ : ∀ j i, |z₂ j i| ≤ B_z)
    (hA₁ : moduleSISMap key.A₁ (castPolyVec z₁) =
      w₁ + polyScale (bdlopCastPoly (q := q) c₁).coeffs com.1)
    (hA₂ : moduleSISMap key.A₁ (castPolyVec z₂) =
      w₁ + polyScale (bdlopCastPoly (q := q) c₂).coeffs com.1)
    (hmsg : moduleSISMap key.A₂ (castPolyVec (z₁ - z₂)) +
        polyScale (bdlopCastPoly (q := q) (c₁ - c₂)).coeffs m =
      polyScale (bdlopCastPoly (q := q) (c₁ - c₂)).coeffs com.2) :
    IsBDLOPRelaxedOpening key com (c₁ - c₂) (z₁ - z₂) m (2 * B_c) (2 * B_z) := by
  refine ⟨hunit, fun i => ?_, fun j i => ?_, ?_, hmsg⟩
  · calc |c₁ i - c₂ i|
        ≤ |c₁ i| + |c₂ i| := abs_sub _ _
      _ ≤ (B_c : ℤ) + B_c := add_le_add (hc₁ i) (hc₂ i)
      _ = ((2 * B_c : ℕ) : ℤ) := by push_cast; ring
  · calc |z₁ j i - z₂ j i|
        ≤ |z₁ j i| + |z₂ j i| := abs_sub _ _
      _ ≤ (B_z : ℤ) + B_z := add_le_add (hb₁ j i) (hb₂ j i)
      _ = ((2 * B_z : ℕ) : ℤ) := by push_cast; ring
  · rw [castPolyVec_sub, moduleSISMap_sub, hA₁, hA₂, bdlopCastPoly_sub, Negacyclic.coeffs_sub,
      polyScale_sub_left]
    abel

/-- **2-Special Soundness of the BDLOP Opening Proof**: from any two accepting transcripts
`(w, c₁, z₁)` and `(w, c₂, z₂)` with common first message `w` and invertible challenge difference
`IsUnit (bdlopCastPoly (c₁ - c₂))` in `Negacyclic (ZMod q) d`, the difference
`(c₁ - c₂, z₁ - z₂, m)` is a valid relaxed opening of `com` with bounds `(2 * B_c, 2 * B_z)`. -/
theorem bdlop_openingProof_specialSound {d q n_b l k B_c B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (m : Fin l → Fin d → ZMod q) (w : BDLOPCommitment d q n_b l)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (bdlopCastPoly (q := q) (c₁ - c₂)))
    (h₁ : BDLOPOpeningVerify key com m B_z w c₁ z₁)
    (h₂ : BDLOPOpeningVerify key com m B_z w c₂ z₂) :
    IsBDLOPRelaxedOpening key com (c₁ - c₂) (z₁ - z₂) m (2 * B_c) (2 * B_z) := by
  refine bdlop_diff_relaxed_core key com w.1 m hc₁ hc₂ hunit h₁.1 h₂.1 h₁.2.1 h₂.2.1 ?_
  have hsub :
      (moduleSISMap key.A₂ (castPolyVec z₁) + polyScale (bdlopCastPoly (q := q) c₁).coeffs m) -
      (moduleSISMap key.A₂ (castPolyVec z₂) + polyScale (bdlopCastPoly (q := q) c₂).coeffs m) =
      (w.2 + polyScale (bdlopCastPoly (q := q) c₁).coeffs com.2) -
      (w.2 + polyScale (bdlopCastPoly (q := q) c₂).coeffs com.2) := by
    rw [h₁.2.2, h₂.2.2]
  rw [castPolyVec_sub, moduleSISMap_sub, bdlopCastPoly_sub, Negacyclic.coeffs_sub,
    polyScale_sub_left, polyScale_sub_left]
  have hlhs :
      moduleSISMap key.A₂ (castPolyVec z₁) - moduleSISMap key.A₂ (castPolyVec z₂) +
        (polyScale (bdlopCastPoly (q := q) c₁).coeffs m -
          polyScale (bdlopCastPoly (q := q) c₂).coeffs m) =
      (moduleSISMap key.A₂ (castPolyVec z₁) + polyScale (bdlopCastPoly (q := q) c₁).coeffs m) -
        (moduleSISMap key.A₂ (castPolyVec z₂) +
          polyScale (bdlopCastPoly (q := q) c₂).coeffs m) := by
    abel
  rw [hlhs, hsub]
  abel

/-- Hidden-message opening verifier ([BaumDLOP2018]): checks only the binding equation
`A₁ · z = w₁ + c · com.1` and short response `‖z‖_∞ ≤ B_z`, keeping the committed message `m`
hidden. -/
@[expose] def BDLOPHiddenOpeningVerify {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l) (B_z : ℕ)
    (w₁ : Fin n_b → Fin d → ZMod q) (c : Fin d → ℤ) (z : Fin k → Fin d → ℤ) : Prop :=
  (∀ j i, |z j i| ≤ B_z) ∧
  moduleSISMap key.A₁ (castPolyVec z) = w₁ + polyScale (bdlopCastPoly (q := q) c).coeffs com.1

/-- Extract the unique message `m = com.2 - f⁻¹ · (A₂ · r)` determined by a unit relaxation
factor `f` and opening vector `r`. -/
@[expose] noncomputable def extractRelaxedMsg {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {f : Fin d → ℤ} (hf : IsUnit (bdlopCastPoly (q := q) f)) (r : Fin k → Fin d → ℤ) :
    Fin l → Fin d → ZMod q :=
  fun i =>
    (Negacyclic.ofCoeffs (com.2 i) -
      (hf.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) *
        Negacyclic.ofCoeffs (moduleSISMap key.A₂ (castPolyVec r) i)).coeffs

/-- The message extracted by `extractRelaxedMsg` satisfies the second BDLOP relaxed-opening
equation `A₂ · r + f · m = f · com.2`. -/
theorem extractRelaxedMsg_spec {d q n_b l k : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {f : Fin d → ℤ} (hf : IsUnit (bdlopCastPoly (q := q) f)) (r : Fin k → Fin d → ℤ) :
    moduleSISMap key.A₂ (castPolyVec r) +
        polyScale (bdlopCastPoly (q := q) f).coeffs (extractRelaxedMsg key com hf r) =
      polyScale (bdlopCastPoly (q := q) f).coeffs com.2 := by
  funext i
  suffices h :
      Negacyclic.ofCoeffs
          ((moduleSISMap key.A₂ (castPolyVec r) +
            polyScale (bdlopCastPoly (q := q) f).coeffs (extractRelaxedMsg key com hf r)) i) =
        Negacyclic.ofCoeffs (polyScale (bdlopCastPoly (q := q) f).coeffs com.2 i) by
    simpa only [Negacyclic.coeffs_ofCoeffs] using congrArg Negacyclic.coeffs h
  have hinv : bdlopCastPoly (q := q) f * (↑hf.unit⁻¹ : Negacyclic (ZMod q) d) = 1 := by
    have hmul : (↑hf.unit : Negacyclic (ZMod q) d) * ↑hf.unit⁻¹ = 1 := Units.mul_inv hf.unit
    rwa [hf.unit_spec] at hmul
  change Negacyclic.ofCoeffs (moduleSISMap key.A₂ (castPolyVec r) i) +
      bdlopCastPoly (q := q) f *
        (Negacyclic.ofCoeffs (com.2 i) -
          (↑hf.unit⁻¹ : Negacyclic (ZMod q) d) *
            Negacyclic.ofCoeffs (moduleSISMap key.A₂ (castPolyVec r) i)) =
    bdlopCastPoly (q := q) f * Negacyclic.ofCoeffs (com.2 i)
  rw [mul_sub, ← mul_assoc, hinv, one_mul]
  abel

/-- **2-Special Soundness for Hidden-Message Opening Proofs**: from two accepting transcripts
`(w₁, c₁, z₁)` and `(w₁, c₂, z₂)` with `IsUnit (bdlopCastPoly (c₁ - c₂))`, `extractRelaxedMsg`
recovers a hidden message `m` giving a valid relaxed opening of `com`. -/
theorem bdlop_hiddenOpeningProof_specialSound {d q n_b l k B_c B_z : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    (w₁ : Fin n_b → Fin d → ZMod q)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (bdlopCastPoly (q := q) (c₁ - c₂)))
    (h₁ : BDLOPHiddenOpeningVerify key com B_z w₁ c₁ z₁)
    (h₂ : BDLOPHiddenOpeningVerify key com B_z w₁ c₂ z₂) :
    IsBDLOPRelaxedOpening key com (c₁ - c₂) (z₁ - z₂)
      (extractRelaxedMsg key com hunit (z₁ - z₂)) (2 * B_c) (2 * B_z) :=
  bdlop_diff_relaxed_core key com w₁ _ hc₁ hc₂ hunit h₁.1 h₂.1 h₁.2 h₂.2
    (extractRelaxedMsg_spec key com hunit (z₁ - z₂))

/-- Augmented Module-SIS matrix `[A₁ | -t₁]` embedding the Fiat–Shamir opening check
`w₁ = A₁ · z - c · t₁` into `ModuleSIS.SelfTarget.product`. -/
@[expose] def bdlopAugmentedMatrix {d q n_b k : ℕ}
    (A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (t₁ : Fin n_b → Fin d → ZMod q) :
    Matrix (Fin n_b) (Fin (k + 1)) (Fin d → ZMod q) :=
  Matrix.of fun i => Fin.snoc (A₁ i) (-t₁ i)

/-- Applying `moduleSISMap` to `bdlopAugmentedMatrix A₁ t₁` and `Fin.snoc z c` computes
`A₁ · z - c · t₁`. -/
theorem moduleSISMap_bdlopAugmentedMatrix {d q n_b k : ℕ}
    (A₁ : Matrix (Fin n_b) (Fin k) (Fin d → ZMod q))
    (t₁ : Fin n_b → Fin d → ZMod q)
    (z : Fin k → Fin d → ZMod q) (c : Fin d → ZMod q) :
    moduleSISMap (bdlopAugmentedMatrix A₁ t₁) (Fin.snoc z c) =
      moduleSISMap A₁ z - polyScale c t₁ := by
  funext i
  simp only [moduleSISMap, bdlopAugmentedMatrix, Matrix.of_apply, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Pi.sub_apply, polyScale, neg_negacyclicMul,
    negacyclicMul_comm (t₁ i) c, sub_eq_add_neg]

/-- Any `ModuleSIS.IsSolution` `w` of `bdlopAugmentedMatrix key.A₁ com.1` whose last coordinate
`f = w (Fin.last k)` reduces to a unit in `Negacyclic (ZMod q) d` yields a valid BDLOP relaxed
opening `(f, Fin.init w, extractRelaxedMsg ...)` of `com`. -/
theorem bdlop_relaxedOpening_of_augmentedSolution {d q n_b l k β : ℕ}
    (key : BDLOPKey d q n_b l k) (com : BDLOPCommitment d q n_b l)
    {w : Fin (k + 1) → Fin d → ℤ}
    (hsol : ModuleSIS.IsSolution (bdlopAugmentedMatrix key.A₁ com.1) β w)
    (hunit : IsUnit (bdlopCastPoly (q := q) (w (Fin.last k)))) :
    IsBDLOPRelaxedOpening key com (w (Fin.last k)) (Fin.init w)
      (extractRelaxedMsg key com hunit (Fin.init w)) β β := by
  refine ⟨hunit, fun i => hsol.2.1 (Fin.last k) i, fun j i => hsol.2.1 j.castSucc i, ?_,
    extractRelaxedMsg_spec key com hunit (Fin.init w)⟩
  have hsnoc : castPolyVec (q := q) w =
      Fin.snoc (castPolyVec (q := q) (Fin.init w))
        (bdlopCastPoly (q := q) (w (Fin.last k))).coeffs := by
    funext j i
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.snoc_last]
      rfl
    · simp only [Fin.snoc_castSucc]
      rfl
  have hzero : moduleSISMap (bdlopAugmentedMatrix key.A₁ com.1) (castPolyVec (q := q) w) = 0 :=
    hsol.2.2
  rw [hsnoc, moduleSISMap_bdlopAugmentedMatrix] at hzero
  exact sub_eq_zero.mp hzero

/-- Pushforward of a distribution over BDLOP `(key, com)` pairs to augmented matrices
`[key.A₁ | -com.1]`. -/
@[expose] noncomputable def bdlopAugmentedLaw {d q n_b l k : ℕ}
    (instances : PMF (BDLOPKey d q n_b l k × BDLOPCommitment d q n_b l)) :
    PMF (Matrix (Fin n_b) (Fin (k + 1)) (Fin d → ZMod q)) :=
  instances.map fun ⟨key, com⟩ => bdlopAugmentedMatrix key.A₁ com.1

/-- **Random-Oracle Forking Bound for Fiat–Shamir BDLOP Openings**: instancing
`ModuleSIS.SelfTarget.success_le_fork` on `bdlopAugmentedLaw instances` bounds a `Q`-query
ROM opening prover's acceptance probability by `(Q + 1) / |C|` plus the square-root forking loss
to a `ModuleSIS.IsSolution` of radius `2 * radius` on `[A₁ | -com.1]`. -/
theorem bdlop_fiatShamir_opening_fork_le {d q n_b l k radius Q : ℕ}
    {C Coins : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (encode : C ↪ (Fin d → ZMod q))
    (instances : PMF (BDLOPKey d q n_b l k × BDLOPCommitment d q n_b l))
    (coins : PMF Coins)
    (adv : ModuleSIS.SelfTarget.Adversary n_b k d q C Coins)
    (hQ : ∀ A s, (adv A s).IsQueryBounded Q)
    (fallback : C := Classical.arbitrary C) :
    (((bdlopAugmentedLaw instances).bind
        (ModuleSIS.SelfTarget.game (some ∘ encode) radius coins adv)) true).toReal ≤
      (Q + 1 : ℕ) / (Fintype.card C : ℝ) + Real.sqrt ((Q + 1 : ℕ) *
        (((bdlopAugmentedLaw instances).bind fun A =>
          (ModuleSIS.SelfTarget.reductionLaw fallback (some ∘ encode) radius Q coins adv A).map
            fun w => decide (ModuleSIS.IsSolution A (2 * radius) w)) true).toReal) :=
  ModuleSIS.SelfTarget.success_le_fork encode radius Q
    (bdlopAugmentedLaw instances) coins adv hQ fallback

/-! ### Linear and Multiplicative Relation Proofs across Commitments -/

/-- Extract the single message polynomial of a rank-`1` BDLOP commitment as an element of
`Negacyclic (ZMod q) d`. -/
@[expose] def bdlopMsgPoly {d q : ℕ} (v : Fin 1 → Fin d → ZMod q) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs (v 0)

/-- Evaluate the single-row message inner product `a₂ · z` in `Negacyclic (ZMod q) d`. -/
@[expose] def bdlopA₂Dot {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k) (z : Fin k → Fin d → ℤ) :
    Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs (moduleSISMap key.A₂ (castPolyVec z) 0)

/-- Masked message evaluation `f(c, z) = c · t₂ - a₂ · z` in `Negacyclic (ZMod q) d`. -/
@[expose] def bdlopMaskedEval {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com : BDLOPCommitment d q n_b 1) (c : Fin d → ℤ) (z : Fin k → Fin d → ℤ) :
    Negacyclic (ZMod q) d :=
  bdlopCastPoly c * bdlopMsgPoly com.2 - bdlopA₂Dot key z

private theorem bdlopA₂Dot_add {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (y z : Fin k → Fin d → ℤ) :
    bdlopA₂Dot key (y + z) = bdlopA₂Dot key y + bdlopA₂Dot key z := by
  ext i
  simp [bdlopA₂Dot, castPolyVec_add, moduleSISMap_add]

private theorem bdlopA₂Dot_sub {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (y z : Fin k → Fin d → ℤ) :
    bdlopA₂Dot key (y - z) = bdlopA₂Dot key y - bdlopA₂Dot key z := by
  ext i
  simp [bdlopA₂Dot, castPolyVec_sub, moduleSISMap_sub]

private theorem bdlopA₂Dot_polyScale {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (c : Fin d → ℤ) (r : Fin k → Fin d → ℤ) :
    bdlopA₂Dot key (polyScale c r) = bdlopCastPoly c * bdlopA₂Dot key r := by
  ext i
  simp [bdlopA₂Dot, castPolyVec_polyScale, moduleSISMap_polyScale, polyScale]

private theorem bdlopMaskedEval_honest {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (r y : Fin k → Fin d → ℤ) (m : Negacyclic (ZMod q) d) (c : Fin d → ℤ) :
    bdlopMaskedEval key (bdlopCommit key (castPolyVec r) (fun _ => m.coeffs)) c
        (bdlopOpeningRespond y r c) =
      bdlopCastPoly c * m - bdlopA₂Dot key y := by
  have hmsg : bdlopMsgPoly (bdlopCommit key (castPolyVec r) (fun _ => m.coeffs)).2 =
      bdlopA₂Dot key r + m := by
    ext i
    simp [bdlopMsgPoly, bdlopCommit, bdlopA₂Dot]
  rw [bdlopMaskedEval, hmsg, bdlopOpeningRespond, bdlopA₂Dot_add, bdlopA₂Dot_polyScale]
  ring

private theorem bdlopMaskedEval_sub_eq_mul_extracted {d q n_b k : ℕ}
    (key : BDLOPKey d q n_b 1 k) (com : BDLOPCommitment d q n_b 1)
    {c₁ c₂ : Fin d → ℤ} {z₁ z₂ : Fin k → Fin d → ℤ}
    (hunit : IsUnit (bdlopCastPoly (q := q) (c₁ - c₂))) :
    bdlopMaskedEval key com c₁ z₁ - bdlopMaskedEval key com c₂ z₂ =
      (bdlopCastPoly c₁ - bdlopCastPoly c₂) *
        bdlopMsgPoly (extractRelaxedMsg key com hunit (z₁ - z₂)) := by
  have hu : (hunit.unit : Negacyclic (ZMod q) d) = bdlopCastPoly c₁ - bdlopCastPoly c₂ := by
    rw [hunit.unit_spec, bdlopCastPoly_sub]
  have hmsg : bdlopMsgPoly (extractRelaxedMsg key com hunit (z₁ - z₂)) =
      bdlopMsgPoly com.2 - (hunit.unit⁻¹ : (Negacyclic (ZMod q) d)ˣ) *
        bdlopA₂Dot key (z₁ - z₂) := by
    ext i
    simp [bdlopMsgPoly, extractRelaxedMsg, bdlopA₂Dot]
  rw [bdlopMaskedEval, bdlopMaskedEval, hmsg, mul_sub, ← hu, ← mul_assoc, Units.mul_inv,
    one_mul, hu, sub_mul, bdlopA₂Dot_sub]
  ring

/-- Shared response triple `(z₁, z₂, z₃)` for three-commitment BDLOP relation proofs. -/
structure BDLOPTripleResponse (d k : ℕ) where
  /-- Opening response for `com₁`. -/
  z₁ : Fin k → Fin d → ℤ
  /-- Opening response for `com₂`. -/
  z₂ : Fin k → Fin d → ℤ
  /-- Opening response for `com₃`. -/
  z₃ : Fin k → Fin d → ℤ

/-- Compute the honest response triple `zᵢ = yᵢ + c · rᵢ`. -/
@[expose] def bdlopTripleRespond {d k : ℕ} (y₁ y₂ y₃ r₁ r₂ r₃ : Fin k → Fin d → ℤ)
    (c : Fin d → ℤ) : BDLOPTripleResponse d k where
  z₁ := bdlopOpeningRespond y₁ r₁ c
  z₂ := bdlopOpeningRespond y₂ r₂ c
  z₃ := bdlopOpeningRespond y₃ r₃ c

/-! #### Linear Relation Proof (`m₃ = α * m₁ + β * m₂ + γ`) -/

/-- First prover message for the BDLOP linear-relation proof `m₃ = α * m₁ + β * m₂ + γ` across
three commitments `(com₁, com₂, com₃)`. -/
structure BDLOPLinCommit (d q n_b : ℕ) where
  /-- Binding mask `w₁ = A₁ · y₁`. -/
  w₁ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₂ = A₁ · y₂`. -/
  w₂ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₃ = A₁ · y₃`. -/
  w₃ : Fin n_b → Fin d → ZMod q
  /-- Linear combination of `a₂ · yᵢ` canceling the mask terms in the `t₂` check. -/
  v : Negacyclic (ZMod q) d

/-- Honest first prover message for the linear relation `m₃ = α * m₁ + β * m₂ + γ`. -/
@[expose] def bdlopLinCommit {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (α β : Negacyclic (ZMod q) d) (y₁ y₂ y₃ : Fin k → Fin d → ℤ) : BDLOPLinCommit d q n_b where
  w₁ := moduleSISMap key.A₁ (castPolyVec y₁)
  w₂ := moduleSISMap key.A₁ (castPolyVec y₂)
  w₃ := moduleSISMap key.A₁ (castPolyVec y₃)
  v := bdlopA₂Dot key y₃ - α * bdlopA₂Dot key y₁ - β * bdlopA₂Dot key y₂

/-- Verifier predicate for the BDLOP linear-relation proof `m₃ = α * m₁ + β * m₂ + γ`. -/
@[expose] def BDLOPLinVerify {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1)
    (α β γ : Negacyclic (ZMod q) d) (B_z : ℕ)
    (msg : BDLOPLinCommit d q n_b) (c : Fin d → ℤ) (resp : BDLOPTripleResponse d k) : Prop :=
  BDLOPHiddenOpeningVerify key com₁ B_z msg.w₁ c resp.z₁ ∧
  BDLOPHiddenOpeningVerify key com₂ B_z msg.w₂ c resp.z₂ ∧
  BDLOPHiddenOpeningVerify key com₃ B_z msg.w₃ c resp.z₃ ∧
  α * bdlopMaskedEval key com₁ c resp.z₁ + β * bdlopMaskedEval key com₂ c resp.z₂ -
      bdlopMaskedEval key com₃ c resp.z₃ + bdlopCastPoly c * γ = msg.v

/-- **Completeness of the BDLOP Linear-Relation Proof** (`m₃ = α * m₁ + β * m₂ + γ`). -/
theorem bdlop_linProof_complete {d q n_b k B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (r₁ r₂ r₃ y₁ y₂ y₃ : Fin k → Fin d → ℤ)
    (m₁ m₂ m₃ α β γ : Negacyclic (ZMod q) d) (c : Fin d → ℤ)
    (hrel : m₃ = α * m₁ + β * m₂ + γ)
    (hz₁ : ∀ j i, |bdlopOpeningRespond y₁ r₁ c j i| ≤ B_z)
    (hz₂ : ∀ j i, |bdlopOpeningRespond y₂ r₂ c j i| ≤ B_z)
    (hz₃ : ∀ j i, |bdlopOpeningRespond y₃ r₃ c j i| ≤ B_z) :
    BDLOPLinVerify key
      (bdlopCommit key (castPolyVec r₁) (fun _ => m₁.coeffs))
      (bdlopCommit key (castPolyVec r₂) (fun _ => m₂.coeffs))
      (bdlopCommit key (castPolyVec r₃) (fun _ => m₃.coeffs))
      α β γ B_z (bdlopLinCommit key α β y₁ y₂ y₃) c
      (bdlopTripleRespond y₁ y₂ y₃ r₁ r₂ r₃ c) := by
  refine ⟨⟨hz₁, ?_⟩, ⟨hz₂, ?_⟩, ⟨hz₃, ?_⟩, ?_⟩
  · simp [bdlopTripleRespond, bdlopOpeningRespond, bdlopLinCommit, bdlopCommit,
      castPolyVec_add, castPolyVec_polyScale, moduleSISMap_add, moduleSISMap_polyScale]
  · simp [bdlopTripleRespond, bdlopOpeningRespond, bdlopLinCommit, bdlopCommit,
      castPolyVec_add, castPolyVec_polyScale, moduleSISMap_add, moduleSISMap_polyScale]
  · simp [bdlopTripleRespond, bdlopOpeningRespond, bdlopLinCommit, bdlopCommit,
      castPolyVec_add, castPolyVec_polyScale, moduleSISMap_add, moduleSISMap_polyScale]
  · simp only [bdlopTripleRespond, bdlopMaskedEval_honest, bdlopLinCommit, hrel]
    ring

/-- **2-Challenge Relaxed Soundness of the BDLOP Linear-Relation Proof**: from two accepting
transcripts with `IsUnit (bdlopCastPoly (c₁ - c₂))`, we extract valid relaxed openings of
`(com₁, com₂, com₃)` whose messages satisfy `m₃ = α * m₁ + β * m₂ + γ`. -/
theorem bdlop_linProof_relaxedSound {d q n_b k B_c B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1)
    (α β γ : Negacyclic (ZMod q) d) (msg : BDLOPLinCommit d q n_b)
    {c₁ c₂ : Fin d → ℤ} {resp₁ resp₂ : BDLOPTripleResponse d k}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (bdlopCastPoly (q := q) (c₁ - c₂)))
    (h₁ : BDLOPLinVerify key com₁ com₂ com₃ α β γ B_z msg c₁ resp₁)
    (h₂ : BDLOPLinVerify key com₁ com₂ com₃ α β γ B_z msg c₂ resp₂) :
    let m₁ := extractRelaxedMsg key com₁ hunit (resp₁.z₁ - resp₂.z₁)
    let m₂ := extractRelaxedMsg key com₂ hunit (resp₁.z₂ - resp₂.z₂)
    let m₃ := extractRelaxedMsg key com₃ hunit (resp₁.z₃ - resp₂.z₃)
    IsBDLOPRelaxedOpening key com₁ (c₁ - c₂) (resp₁.z₁ - resp₂.z₁) m₁ (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₂ (c₁ - c₂) (resp₁.z₂ - resp₂.z₂) m₂ (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₃ (c₁ - c₂) (resp₁.z₃ - resp₂.z₃) m₃ (2 * B_c) (2 * B_z) ∧
    bdlopMsgPoly m₃ = α * bdlopMsgPoly m₁ + β * bdlopMsgPoly m₂ + γ := by
  refine ⟨bdlop_hiddenOpeningProof_specialSound key com₁ msg.w₁ hc₁ hc₂ hunit h₁.1 h₂.1,
    bdlop_hiddenOpeningProof_specialSound key com₂ msg.w₂ hc₁ hc₂ hunit h₁.2.1 h₂.2.1,
    bdlop_hiddenOpeningProof_specialSound key com₃ msg.w₃ hc₁ hc₂ hunit h₁.2.2.1 h₂.2.2.1, ?_⟩
  have hsub :
      (bdlopCastPoly (q := q) c₁ - bdlopCastPoly c₂) *
        (α * bdlopMsgPoly (extractRelaxedMsg key com₁ hunit (resp₁.z₁ - resp₂.z₁)) +
         β * bdlopMsgPoly (extractRelaxedMsg key com₂ hunit (resp₁.z₂ - resp₂.z₂)) + γ -
         bdlopMsgPoly (extractRelaxedMsg key com₃ hunit (resp₁.z₃ - resp₂.z₃))) = 0 := by
    have he1 := bdlopMaskedEval_sub_eq_mul_extracted key com₁ (z₁ := resp₁.z₁) (z₂ := resp₂.z₁)
      hunit
    have he2 := bdlopMaskedEval_sub_eq_mul_extracted key com₂ (z₁ := resp₁.z₂) (z₂ := resp₂.z₂)
      hunit
    have he3 := bdlopMaskedEval_sub_eq_mul_extracted key com₃ (z₁ := resp₁.z₃) (z₂ := resp₂.z₃)
      hunit
    linear_combination h₁.2.2.2 - h₂.2.2.2 - α * he1 - β * he2 + he3
  have hu : IsUnit (bdlopCastPoly (q := q) c₁ - bdlopCastPoly c₂) := by rwa [← bdlopCastPoly_sub]
  have hzero :
      α * bdlopMsgPoly (extractRelaxedMsg key com₁ hunit (resp₁.z₁ - resp₂.z₁)) +
      β * bdlopMsgPoly (extractRelaxedMsg key com₂ hunit (resp₁.z₂ - resp₂.z₂)) + γ -
      bdlopMsgPoly (extractRelaxedMsg key com₃ hunit (resp₁.z₃ - resp₂.z₃)) = 0 := by
    obtain ⟨u, hu'⟩ := hu
    rw [← hu'] at hsub
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using
      congrArg (fun x => (↑u⁻¹ : Negacyclic (ZMod q) d) * x) hsub
  exact (sub_eq_zero.mp hzero).symm

/-! #### Multiplicative Relation Proof (`m₃ = m₁ * m₂`) -/

/-- First prover message for the BDLOP multiplicative-relation proof `m₃ = m₁ * m₂` across three
commitments `(com₁, com₂, com₃)`. -/
structure BDLOPMulCommit (d q n_b : ℕ) where
  /-- Binding mask `w₁ = A₁ · y₁`. -/
  w₁ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₂ = A₁ · y₂`. -/
  w₂ : Fin n_b → Fin d → ZMod q
  /-- Binding mask `w₃ = A₁ · y₃`. -/
  w₃ : Fin n_b → Fin d → ZMod q
  /-- Degree-0 mask term `v₀ = (a₂ · y₁) * (a₂ · y₂)`. -/
  v₀ : Negacyclic (ZMod q) d
  /-- Degree-1 cross term `v₁ = a₂ · y₃ - m₁ * (a₂ · y₂) - m₂ * (a₂ · y₁)`. -/
  v₁ : Negacyclic (ZMod q) d

/-- Honest first prover message for the BDLOP multiplicative-relation proof `m₃ = m₁ * m₂`. -/
@[expose] def bdlopMulCommit {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (m₁ m₂ : Negacyclic (ZMod q) d) (y₁ y₂ y₃ : Fin k → Fin d → ℤ) : BDLOPMulCommit d q n_b where
  w₁ := moduleSISMap key.A₁ (castPolyVec y₁)
  w₂ := moduleSISMap key.A₁ (castPolyVec y₂)
  w₃ := moduleSISMap key.A₁ (castPolyVec y₃)
  v₀ := bdlopA₂Dot key y₁ * bdlopA₂Dot key y₂
  v₁ := bdlopA₂Dot key y₃ - m₁ * bdlopA₂Dot key y₂ - m₂ * bdlopA₂Dot key y₁

/-- Verifier predicate for the BDLOP multiplicative-relation proof `m₃ = m₁ * m₂`: checks all
three hidden-message opening equations and the quadratic `t₂`-combination check
`f₁(c) * f₂(c) - c * f₃(c) = v₀ + c * v₁`. -/
@[expose] def BDLOPMulVerify {d q n_b k : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (B_z : ℕ)
    (msg : BDLOPMulCommit d q n_b) (c : Fin d → ℤ) (resp : BDLOPTripleResponse d k) : Prop :=
  BDLOPHiddenOpeningVerify key com₁ B_z msg.w₁ c resp.z₁ ∧
  BDLOPHiddenOpeningVerify key com₂ B_z msg.w₂ c resp.z₂ ∧
  BDLOPHiddenOpeningVerify key com₃ B_z msg.w₃ c resp.z₃ ∧
  bdlopMaskedEval key com₁ c resp.z₁ * bdlopMaskedEval key com₂ c resp.z₂ -
      bdlopCastPoly c * bdlopMaskedEval key com₃ c resp.z₃ =
    msg.v₀ + bdlopCastPoly c * msg.v₁

/-- **Completeness of the BDLOP Multiplicative-Relation Proof**: for any honest commitments to
`m₁, m₂, m₃` with `m₃ = m₁ * m₂` and non-aborting responses `zᵢ = yᵢ + c · rᵢ`, the verifier
accepts. -/
theorem bdlop_mulProof_complete {d q n_b k B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (r₁ r₂ r₃ y₁ y₂ y₃ : Fin k → Fin d → ℤ)
    (m₁ m₂ m₃ : Negacyclic (ZMod q) d) (c : Fin d → ℤ)
    (hmul : m₃ = m₁ * m₂)
    (hz₁ : ∀ j i, |bdlopOpeningRespond y₁ r₁ c j i| ≤ B_z)
    (hz₂ : ∀ j i, |bdlopOpeningRespond y₂ r₂ c j i| ≤ B_z)
    (hz₃ : ∀ j i, |bdlopOpeningRespond y₃ r₃ c j i| ≤ B_z) :
    BDLOPMulVerify key
      (bdlopCommit key (castPolyVec r₁) (fun _ => m₁.coeffs))
      (bdlopCommit key (castPolyVec r₂) (fun _ => m₂.coeffs))
      (bdlopCommit key (castPolyVec r₃) (fun _ => m₃.coeffs))
      B_z (bdlopMulCommit key m₁ m₂ y₁ y₂ y₃) c
      (bdlopTripleRespond y₁ y₂ y₃ r₁ r₂ r₃ c) := by
  refine ⟨⟨hz₁, ?_⟩, ⟨hz₂, ?_⟩, ⟨hz₃, ?_⟩, ?_⟩
  · simp [bdlopTripleRespond, bdlopOpeningRespond, bdlopMulCommit, bdlopCommit,
      castPolyVec_add, castPolyVec_polyScale, moduleSISMap_add, moduleSISMap_polyScale]
  · simp [bdlopTripleRespond, bdlopOpeningRespond, bdlopMulCommit, bdlopCommit,
      castPolyVec_add, castPolyVec_polyScale, moduleSISMap_add, moduleSISMap_polyScale]
  · simp [bdlopTripleRespond, bdlopOpeningRespond, bdlopMulCommit, bdlopCommit,
      castPolyVec_add, castPolyVec_polyScale, moduleSISMap_add, moduleSISMap_polyScale]
  · simp only [bdlopTripleRespond, bdlopMaskedEval_honest, bdlopMulCommit, hmul]
    ring

/-- **2-Challenge Opening Extraction for the Multiplicative Proof**: from any two accepting
transcripts with `IsUnit (bdlopCastPoly (c₁ - c₂))`, valid relaxed openings are extracted for all
three commitments `(com₁, com₂, com₃)`. -/
theorem bdlop_mulProof_extractOpenings {d q n_b k B_c B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (msg : BDLOPMulCommit d q n_b)
    {c₁ c₂ : Fin d → ℤ} {resp₁ resp₂ : BDLOPTripleResponse d k}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c)
    (hunit : IsUnit (bdlopCastPoly (q := q) (c₁ - c₂)))
    (h₁ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₁ resp₁)
    (h₂ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₂ resp₂) :
    IsBDLOPRelaxedOpening key com₁ (c₁ - c₂) (resp₁.z₁ - resp₂.z₁)
      (extractRelaxedMsg key com₁ hunit (resp₁.z₁ - resp₂.z₁)) (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₂ (c₁ - c₂) (resp₁.z₂ - resp₂.z₂)
      (extractRelaxedMsg key com₂ hunit (resp₁.z₂ - resp₂.z₂)) (2 * B_c) (2 * B_z) ∧
    IsBDLOPRelaxedOpening key com₃ (c₁ - c₂) (resp₁.z₃ - resp₂.z₃)
      (extractRelaxedMsg key com₃ hunit (resp₁.z₃ - resp₂.z₃)) (2 * B_c) (2 * B_z) :=
  ⟨bdlop_hiddenOpeningProof_specialSound key com₁ msg.w₁ hc₁ hc₂ hunit h₁.1 h₂.1,
   bdlop_hiddenOpeningProof_specialSound key com₂ msg.w₂ hc₁ hc₂ hunit h₁.2.1 h₂.2.1,
   bdlop_hiddenOpeningProof_specialSound key com₃ msg.w₃ hc₁ hc₂ hunit h₁.2.2.1 h₂.2.2.1⟩

private theorem quadratic_eq_zero_of_three_units {R : Type*} [CommRing R]
    {x₁ x₂ x₃ A B C : R}
    (hu₁₂ : IsUnit (x₁ - x₂)) (hu₁₃ : IsUnit (x₁ - x₃)) (hu₂₃ : IsUnit (x₂ - x₃))
    (h₁ : x₁ ^ 2 * A + x₁ * B + C = 0)
    (h₂ : x₂ ^ 2 * A + x₂ * B + C = 0)
    (h₃ : x₃ ^ 2 * A + x₃ * B + C = 0) : A = 0 := by
  have cancel : ∀ {u a : R}, IsUnit u → u * a = 0 → a = 0 := by
    intro u a ⟨v, hv⟩ h
    rw [← hv] at h
    simpa only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] using
      congrArg (fun t => (↑v⁻¹ : R) * t) h
  have h12 : (x₁ + x₂) * A + B = 0 := cancel hu₁₂ (by linear_combination h₁ - h₂)
  have h13 : (x₁ + x₃) * A + B = 0 := cancel hu₁₃ (by linear_combination h₁ - h₃)
  exact cancel hu₂₃ (by linear_combination h12 - h13)

private theorem bdlopMaskedEval_affine {d q n_b k : ℕ}
    (key : BDLOPKey d q n_b 1 k) (com : BDLOPCommitment d q n_b 1)
    {c₁ c : Fin d → ℤ} {z₁ z : Fin k → Fin d → ℤ}
    {m : Fin 1 → Fin d → ZMod q}
    (hunit : IsUnit (bdlopCastPoly (q := q) (c₁ - c)))
    (hm : m = extractRelaxedMsg key com hunit (z₁ - z)) :
    bdlopMaskedEval key com c z =
      bdlopCastPoly c * bdlopMsgPoly m -
        (bdlopCastPoly c₁ * bdlopMsgPoly m - bdlopMaskedEval key com c₁ z₁) := by
  have hd := bdlopMaskedEval_sub_eq_mul_extracted key com (z₁ := z₁) (z₂ := z) hunit
  rw [← hm] at hd
  linear_combination -hd

private theorem bdlop_mulProof_rel_eq {d q n_b k B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (msg : BDLOPMulCommit d q n_b)
    {c₁ c₂ c₃ : Fin d → ℤ} {resp₁ resp₂ resp₃ : BDLOPTripleResponse d k}
    (hu₁₂ : IsUnit (bdlopCastPoly (q := q) (c₁ - c₂)))
    (hu₁₃ : IsUnit (bdlopCastPoly (q := q) (c₁ - c₃)))
    (hu₂₃ : IsUnit (bdlopCastPoly (q := q) (c₂ - c₃)))
    (h₁ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₁ resp₁)
    (h₂ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₂ resp₂)
    (h₃ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₃ resp₃)
    (hm₁ : extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁) =
      extractRelaxedMsg key com₁ hu₁₃ (resp₁.z₁ - resp₃.z₁))
    (hm₂ : extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂) =
      extractRelaxedMsg key com₂ hu₁₃ (resp₁.z₂ - resp₃.z₂))
    (hm₃ : extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃) =
      extractRelaxedMsg key com₃ hu₁₃ (resp₁.z₃ - resp₃.z₃)) :
    bdlopMsgPoly (extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃)) =
      bdlopMsgPoly (extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁)) *
        bdlopMsgPoly (extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂)) := by
  let m₁ := extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁)
  let m₂ := extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂)
  let m₃ := extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃)
  let u₁ := bdlopCastPoly (q := q) c₁ * bdlopMsgPoly m₁ - bdlopMaskedEval key com₁ c₁ resp₁.z₁
  let u₂ := bdlopCastPoly (q := q) c₁ * bdlopMsgPoly m₂ - bdlopMaskedEval key com₂ c₁ resp₁.z₂
  let u₃ := bdlopCastPoly (q := q) c₁ * bdlopMsgPoly m₃ - bdlopMaskedEval key com₃ c₁ resp₁.z₃
  have he12 := bdlopMaskedEval_affine key com₁ hu₁₂ (rfl : m₁ = _)
  have he22 := bdlopMaskedEval_affine key com₂ hu₁₂ (rfl : m₂ = _)
  have he32 := bdlopMaskedEval_affine key com₃ hu₁₂ (rfl : m₃ = _)
  have he13 := bdlopMaskedEval_affine key com₁ hu₁₃ hm₁
  have he23 := bdlopMaskedEval_affine key com₂ hu₁₃ hm₂
  have he33 := bdlopMaskedEval_affine key com₃ hu₁₃ hm₃
  have hq : bdlopMsgPoly m₁ * bdlopMsgPoly m₂ - bdlopMsgPoly m₃ = 0 :=
    quadratic_eq_zero_of_three_units
      (x₁ := bdlopCastPoly (q := q) c₁) (x₂ := bdlopCastPoly (q := q) c₂)
      (x₃ := bdlopCastPoly (q := q) c₃)
      (B := u₃ - bdlopMsgPoly m₁ * u₂ - bdlopMsgPoly m₂ * u₁ - msg.v₁) (C := u₁ * u₂ - msg.v₀)
      (by rwa [← bdlopCastPoly_sub]) (by rwa [← bdlopCastPoly_sub]) (by rwa [← bdlopCastPoly_sub])
      (by have hv := h₁.2.2.2; dsimp only [u₁, u₂, u₃] at *; linear_combination hv)
      (by have hv := h₂.2.2.2; rw [he12, he22, he32] at hv; linear_combination hv)
      (by have hv := h₃.2.2.2; rw [he13, he23, he33] at hv; linear_combination hv)
  exact (sub_eq_zero.mp hq).symm

/-- **Relaxed Soundness of the BDLOP Multiplicative-Relation Proof**: from three accepting
transcripts at challenges `c₁, c₂, c₃` with pairwise invertible differences
`IsUnit (bdlopCastPoly (c₁ - c₂))`, `IsUnit (bdlopCastPoly (c₁ - c₃))`, and
`IsUnit (bdlopCastPoly (c₂ - c₃))`, we extract EITHER valid relaxed openings for
`(com₁, com₂, com₃)` whose messages satisfy `m₃ = m₁ * m₂`, OR a `ModuleSIS.IsSolution` for
`key.A₁` of infinity norm at most `8 * d * B_c * B_z` (when the `(c₁, c₂)` and `(c₁, c₃)`
openings disagree on some commitment). -/
theorem bdlop_mulProof_relaxedSound {d q n_b k B_c B_z : ℕ} (key : BDLOPKey d q n_b 1 k)
    (com₁ com₂ com₃ : BDLOPCommitment d q n_b 1) (msg : BDLOPMulCommit d q n_b)
    {c₁ c₂ c₃ : Fin d → ℤ} {resp₁ resp₂ resp₃ : BDLOPTripleResponse d k}
    (hc₁ : ∀ i, |c₁ i| ≤ B_c) (hc₂ : ∀ i, |c₂ i| ≤ B_c) (hc₃ : ∀ i, |c₃ i| ≤ B_c)
    (hu₁₂ : IsUnit (bdlopCastPoly (q := q) (c₁ - c₂)))
    (hu₁₃ : IsUnit (bdlopCastPoly (q := q) (c₁ - c₃)))
    (hu₂₃ : IsUnit (bdlopCastPoly (q := q) (c₂ - c₃)))
    (h₁ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₁ resp₁)
    (h₂ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₂ resp₂)
    (h₃ : BDLOPMulVerify key com₁ com₂ com₃ B_z msg c₃ resp₃) :
    (let m₁ := extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁)
     let m₂ := extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂)
     let m₃ := extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃)
     IsBDLOPRelaxedOpening key com₁ (c₁ - c₂) (resp₁.z₁ - resp₂.z₁) m₁ (2 * B_c) (2 * B_z) ∧
     IsBDLOPRelaxedOpening key com₂ (c₁ - c₂) (resp₁.z₂ - resp₂.z₂) m₂ (2 * B_c) (2 * B_z) ∧
     IsBDLOPRelaxedOpening key com₃ (c₁ - c₂) (resp₁.z₃ - resp₂.z₃) m₃ (2 * B_c) (2 * B_z) ∧
     bdlopMsgPoly m₃ = bdlopMsgPoly m₁ * bdlopMsgPoly m₂) ∨
    (∃ z, ModuleSIS.IsSolution key.A₁ (8 * d * B_c * B_z) z) := by
  have ho₁₂ := bdlop_mulProof_extractOpenings key com₁ com₂ com₃ msg hc₁ hc₂ hu₁₂ h₁ h₂
  have ho₁₃ := bdlop_mulProof_extractOpenings key com₁ com₂ com₃ msg hc₁ hc₃ hu₁₃ h₁ h₃
  have hnorm : 2 * d * (2 * B_c) * (2 * B_z) = 8 * d * B_c * B_z := by ring
  by_cases hm₁ : extractRelaxedMsg key com₁ hu₁₂ (resp₁.z₁ - resp₂.z₁) =
      extractRelaxedMsg key com₁ hu₁₃ (resp₁.z₁ - resp₃.z₁)
  · by_cases hm₂ : extractRelaxedMsg key com₂ hu₁₂ (resp₁.z₂ - resp₂.z₂) =
        extractRelaxedMsg key com₂ hu₁₃ (resp₁.z₂ - resp₃.z₂)
    · by_cases hm₃ : extractRelaxedMsg key com₃ hu₁₂ (resp₁.z₃ - resp₂.z₃) =
          extractRelaxedMsg key com₃ hu₁₃ (resp₁.z₃ - resp₃.z₃)
      · exact Or.inl ⟨ho₁₂.1, ho₁₂.2.1, ho₁₂.2.2,
          bdlop_mulProof_rel_eq key com₁ com₂ com₃ msg hu₁₂ hu₁₃ hu₂₃ h₁ h₂ h₃ hm₁ hm₂ hm₃⟩
      · exact Or.inr ⟨_, hnorm ▸ bdlop_binding_of_moduleSIS key com₃ ho₁₂.2.2 ho₁₃.2.2 hm₃⟩
    · exact Or.inr ⟨_, hnorm ▸ bdlop_binding_of_moduleSIS key com₂ ho₁₂.2.1 ho₁₃.2.1 hm₂⟩
  · exact Or.inr ⟨_, hnorm ▸ bdlop_binding_of_moduleSIS key com₁ ho₁₂.1 ho₁₃.1 hm₁⟩

end Cslib.Crypto
