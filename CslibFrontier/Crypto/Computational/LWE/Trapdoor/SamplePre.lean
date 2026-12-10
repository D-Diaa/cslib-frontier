/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.SampleD
public import CslibFrontier.Crypto.Computational.LWE.DualRegev
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic

import CslibFrontier.Foundations.Probability.Gaussian.DiscreteTail
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Interval

/-!
# GPV `SamplePre`, Full-Rank Micciancio–Peikert Kernel Basis, and `DualRegev.GPVTrapdoor`

This module builds the preimage sampler `SamplePre` customarily attributed to
[GentryPeikertVaikuntanathan2008] (§§4–5) on top of `Cslib.Algorithms.LatticeReduction.sampleD`,
constructs the full-rank kernel basis `S_A` customarily attributed to [MicciancioPeikert2012]
(§§4–5, Lemma 5.3) extending `Cslib.Crypto.LWE.Trapdoor.extendedGadgetBasis`, proves the support
guard showing untrimmed `SamplePre` cannot satisfy worst-case
`DualRegev.GPVTrapdoor.SamplesShortPreimages`, and constructs both the rejection-truncated
`gpvSamplePreBounded` (`PMF`) and quantized `gpvMPTrapdoor` (`DualRegev.GPVTrapdoor`, returning
`ProbComp`) satisfying `SamplesShortPreimages bound`. (Bibliographic metadata only was checked for
those sources in this pass; full source PDFs were not inspected locally.)

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.gpvKernelLattice`: the `q`-ary kernel lattice
  `Λ_q^⊥(A) ⊂ EuclideanSpace ℝ (Fin m)` for `q = 2 ^ w`.
* `Cslib.Crypto.LWE.Trapdoor.GPVKernelBasis`: a full-rank integer basis of `gpvKernelLattice A`.
* `Cslib.Crypto.LWE.Trapdoor.gpvMPFullBasis`: full-rank kernel basis `S_A` for
  Micciancio–Peikert tagged matrices.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePre`: `SamplePre` sampler returning `PMF (Fin m → ℤ)`.
* `Cslib.Crypto.LWE.Trapdoor.gpvCosetGaussian`: exact coset discrete Gaussian `D_{Λ_q^u(A), s}` on
  `t + Λ_q^⊥(A)`.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePreBounded`: rejection-truncated `gpvSamplePre` conditioned on
  `∀ i, (e i).natAbs ≤ bound`.
* `Cslib.Crypto.LWE.Trapdoor.gpvQuantizePMF`: finite-support `PMF → ProbComp` quantizer with
  explicit `CloseTo` error `S.card / N`.
* `Cslib.Crypto.LWE.Trapdoor.gpvMPTrapdoor`: concrete `Cslib.Crypto.DualRegev.GPVTrapdoor` backed by
  `sampleMatrix`/`sampleTrapdoorMatrix` and quantized bounded `SamplePre`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePre_syndrome_eq`: every sampled preimage satisfies
  `castVector w e ᵥ* A = u`.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePre_closeTo_cosetGaussian`: `gpvSamplePre` is within
  `((1 + ε) / (1 - ε)) ^ m - 1` of `D_{Λ_q^u(A), s}`.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePre_tail_le`: explicit Euclidean tail bound via
  `ZLattice.discreteGaussian_norm_ge_le`.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePre_not_bounded`: guard showing untrimmed `gpvSamplePre`
  violates worst-case `|e i| ≤ bound` for `m > 0`.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePreBounded_closeTo_samplePre`: conditioning on the bounded box
  moves `gpvSamplePre` by at most the discarded tail probability (reusing
  `Cslib.Probability.closeTo_self_filter_of_le`).
* `Cslib.Crypto.LWE.Trapdoor.gpvMPTrapdoor_samplesShortPreimages`: proves
  `gpvMPTrapdoor.SamplesShortPreimages bound` for `max 1 (n * w * η_R) ≤ bound`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for hard lattices and new
  cryptographic constructions*][GentryPeikertVaikuntanathan2008]
* [D. Micciancio and C. Peikert, *Trapdoors for lattices: simpler, tighter, faster,
  smaller*][MicciancioPeikert2012]
-/

public section

noncomputable section

open scoped ENNReal BigOperators Matrix
open InnerProductSpace ProbabilityTheory Cslib Cslib.Algorithms.LatticeReduction
open Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev

namespace Cslib.Crypto.LWE.Trapdoor

/-! ### Euclidean integer embedding and `q`-ary kernel lattice -/

section KernelLattice

/-- Embed an integer vector `Fin m → ℤ` into `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def gpvIntToEuclid {m : ℕ} (v : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

/-- Floor-round a real vector in `EuclideanSpace ℝ (Fin m)` coordinatewise to `Fin m → ℤ`. -/
@[expose] def gpvEuclidToInt {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : Fin m → ℤ :=
  fun i => Int.floor (WithLp.ofLp x i)

/-- Left-inverse roundtrip from `gpvIntToEuclid` through `gpvEuclidToInt`. -/
@[simp] theorem gpvEuclidToInt_intToEuclid {m : ℕ} (v : Fin m → ℤ) :
    gpvEuclidToInt (gpvIntToEuclid v) = v := by
  funext i
  exact Int.floor_intCast (v i)

@[simp] private theorem gpvIntToEuclid_zero {m : ℕ} : gpvIntToEuclid (0 : Fin m → ℤ) = 0 := by
  ext i
  simp [gpvIntToEuclid]

@[simp] private theorem gpvIntToEuclid_add {m : ℕ} (u v : Fin m → ℤ) :
    gpvIntToEuclid (u + v) = gpvIntToEuclid u + gpvIntToEuclid v := by
  ext i
  simp [gpvIntToEuclid]

@[simp] private theorem gpvIntToEuclid_sub {m : ℕ} (u v : Fin m → ℤ) :
    gpvIntToEuclid (u - v) = gpvIntToEuclid u - gpvIntToEuclid v := by
  ext i
  simp [gpvIntToEuclid]

private theorem gpvIntToEuclid_zsmul {m : ℕ} (k : ℤ) (v : Fin m → ℤ) :
    gpvIntToEuclid (k • v) = k • gpvIntToEuclid v := by
  ext i
  simp [gpvIntToEuclid]

private def gpvIntToEuclidLinear (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin m) where
  toFun := gpvIntToEuclid
  map_add' := gpvIntToEuclid_add
  map_smul' := gpvIntToEuclid_zsmul

/-- `castVector w` is additive. -/
theorem gpvCastVector_add {m w : ℕ} (u v : Fin m → ℤ) :
    castVector w (u + v) = castVector w u + castVector w v := by
  funext i
  simp [castVector]

private theorem gpvCastVector_neg {m w : ℕ} (v : Fin m → ℤ) :
    castVector w (-v) = -castVector w v := by
  funext i
  simp [castVector]

private theorem gpvCastVector_zsmul {m w : ℕ} (k : ℤ) (v : Fin m → ℤ) :
    castVector w (k • v) = (k : ZMod (2 ^ w)) • castVector w v := by
  funext i
  simp [castVector]

private def gpvKernelIntSubmodule {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    Submodule ℤ (Fin m → ℤ) where
  carrier := {v | castVector w v ᵥ* A = 0}
  zero_mem' := by
    have h0 : castVector w (0 : Fin m → ℤ) = 0 := funext fun _ => by simp [castVector]
    rw [Set.mem_ofPred_eq, h0, Matrix.zero_vecMul]
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, gpvCastVector_add, Matrix.add_vecMul, ha, hb, add_zero]
  smul_mem' k {a} ha := by
    rw [Set.mem_ofPred_eq, gpvCastVector_zsmul, Matrix.smul_vecMul, ha, smul_zero]

/-- The `q`-ary kernel lattice `Λ_q^⊥(A) ⊂ EuclideanSpace ℝ (Fin m)` for `q = 2 ^ w`. -/
def gpvKernelLattice {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  (gpvKernelIntSubmodule A).map (gpvIntToEuclidLinear m)

/-- Membership in `gpvKernelLattice A` characterizes embedded integer kernel vectors. -/
theorem gpvMem_kernelLattice_iff {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ gpvKernelLattice A ↔ ∃ v : Fin m → ℤ, castVector w v ᵥ* A = 0 ∧ gpvIntToEuclid v = x := by
  simp [gpvKernelLattice, gpvKernelIntSubmodule, gpvIntToEuclidLinear]

private theorem gpvIntToEuclid_euclidToInt_of_mem {n m w : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ gpvKernelLattice A) :
    gpvIntToEuclid (gpvEuclidToInt x) = x := by
  obtain ⟨v, _, rfl⟩ := (gpvMem_kernelLattice_iff A x).mp hx
  rw [gpvEuclidToInt_intToEuclid]

private theorem gpvCastVector_euclidToInt_vecMul {n m w : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ gpvKernelLattice A) :
    castVector w (gpvEuclidToInt x) ᵥ* A = 0 := by
  obtain ⟨v, hv, rfl⟩ := (gpvMem_kernelLattice_iff A x).mp hx
  rwa [gpvEuclidToInt_intToEuclid]

private theorem gpvOne_le_norm_intToEuclid {m : ℕ} {v : Fin m → ℤ} (hv : v ≠ 0) :
    (1 : ℝ) ≤ ‖gpvIntToEuclid v‖ := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hle : |(v i : ℝ)| ≤ ‖gpvIntToEuclid v‖ := by
    simpa only [gpvIntToEuclid, Real.norm_eq_abs] using
      PiLp.norm_apply_le (gpvIntToEuclid v) i
  exact h1.trans hle

/-- The `q`-ary kernel lattice `gpvKernelLattice A` has the discrete topology. -/
theorem gpvKernelLattice_discreteTopology {n m w : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    DiscreteTopology (gpvKernelLattice A) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  have hball : Metric.ball x 1 = {x} := by
    ext y
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hlt => ?_, fun h => h ▸ by simp⟩
    by_contra hne
    have hsub : (y : EuclideanSpace ℝ (Fin m)) - (x : EuclideanSpace ℝ (Fin m)) ∈
        gpvKernelLattice A := Submodule.sub_mem _ y.property x.property
    obtain ⟨v, _, hv⟩ := (gpvMem_kernelLattice_iff A _).mp hsub
    have hvne : v ≠ 0 := fun h0 => hne (Subtype.ext (sub_eq_zero.mp (by rw [← hv, h0,
      gpvIntToEuclid_zero])))
    have h1 := gpvOne_le_norm_intToEuclid hvne
    have hdist : dist y x = ‖gpvIntToEuclid v‖ := by
      change ‖(y : EuclideanSpace ℝ (Fin m)) - (x : EuclideanSpace ℝ (Fin m))‖ = _
      rw [hv]
    linarith
  rw [← hball]
  exact Metric.isOpen_ball

/-- A full-rank integer basis of the `q`-ary kernel lattice `gpvKernelLattice A`. -/
structure GPVKernelBasis {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) where
  /-- Basis vectors in `EuclideanSpace ℝ (Fin m)`. -/
  vecs : Fin m → EuclideanSpace ℝ (Fin m)
  /-- Real linear independence of the basis vectors. -/
  linearIndependent : LinearIndependent ℝ vecs
  /-- Exact `ℤ`-span equality with `gpvKernelLattice A`. -/
  span_eq : Submodule.span ℤ (Set.range vecs) = gpvKernelLattice A

end KernelLattice

/-! ### Full-rank Micciancio–Peikert kernel basis -/

section MPBasis

private theorem gpvScalarBasis_prefix_dvd (w : ℕ) {z : Fin w → ℤ} (hz : InScalarKernel w z)
    (j : Fin w) :
    ((2 : ℤ) ^ (j.val + 1)) ∣ ∑ i : Fin w, if i ≤ j then (2 : ℤ) ^ i.val * z i else 0 := by
  have htot : ((2 : ℤ) ^ w) ∣ ∑ i : Fin w, (2 : ℤ) ^ i.val * z i := by
    have h0 : ((∑ i : Fin w, (2 : ℤ) ^ i.val * z i : ℤ) : ZMod (2 ^ w)) = 0 := by
      simpa only [InScalarKernel, dotProduct, gadgetVector_apply, Function.comp_apply,
        Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hz
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ w)).mp h0
  have hpow : ((2 : ℤ) ^ (j.val + 1)) ∣ (2 : ℤ) ^ w := pow_dvd_pow (2 : ℤ) j.isLt
  have htail : ((2 : ℤ) ^ (j.val + 1)) ∣
      ∑ i : Fin w, if ¬(i ≤ j) then (2 : ℤ) ^ i.val * z i else 0 := by
    refine Finset.dvd_sum fun i _ => ?_
    split_ifs with hi
    · exact dvd_zero _
    · exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (Nat.succ_le_of_lt (not_le.mp hi))) _
  have hsplit :
      (∑ i : Fin w, if i ≤ j then (2 : ℤ) ^ i.val * z i else 0) +
        (∑ i : Fin w, if ¬(i ≤ j) then (2 : ℤ) ^ i.val * z i else 0) =
      ∑ i : Fin w, (2 : ℤ) ^ i.val * z i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  exact (dvd_add_left htail).mp (hsplit ▸ hpow.trans htot)

private theorem gpvScalarBasis_row_eval (w : ℕ) (x : Fin w → ℤ) (i : Fin w) :
    (scalarBasis w *ᵥ x) i =
      if hi : i.val = 0 then 2 * x i else 2 * x i - x ⟨i.val - 1, by omega⟩ := by
  simp only [Matrix.mulVec, dotProduct, scalarBasis]
  split_ifs with hi0
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have h1 : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      have h2 : i.val ≠ j.val + 1 := by omega
      simp [h1, h2]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  · let prev : Fin w := ⟨i.val - 1, by omega⟩
    have hne : i ≠ prev := Fin.ne_of_val_ne (by dsimp [prev]; omega)
    rw [Finset.sum_eq_add i prev hne]
    · have h2 : i.val = prev.val + 1 := by dsimp [prev]; omega
      simp [h2]
      ring
    · intro j _ ⟨hji, hjprev⟩
      have h1 : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
      have h2 : i.val ≠ j.val + 1 := fun h => hjprev (Fin.ext (by dsimp [prev]; omega))
      simp [h1, h2]
    · intro h
      exact (h (Finset.mem_univ i)).elim
    · intro h
      exact (h (Finset.mem_univ prev)).elim

private theorem gpvScalarBasis_generates (w : ℕ) {z : Fin w → ℤ} (hz : InScalarKernel w z) :
    ∃ x : Fin w → ℤ, scalarBasis w *ᵥ x = z := by
  let S : Fin w → ℤ := fun j => ∑ i : Fin w, if i ≤ j then (2 : ℤ) ^ i.val * z i else 0
  let x : Fin w → ℤ := fun j => S j / (2 : ℤ) ^ (j.val + 1)
  have hx (j : Fin w) : (2 : ℤ) ^ (j.val + 1) * x j = S j :=
    Int.mul_ediv_cancel' (gpvScalarBasis_prefix_dvd w hz j)
  refine ⟨x, funext fun i => ?_⟩
  rw [gpvScalarBasis_row_eval]
  split_ifs with hi0
  · have hSi : S i = z i := by
      simp only [S]
      rw [Finset.sum_eq_single i]
      · simp [hi0]
      · intro j _ hji
        exact ite_eq_right fun hle => hji (Fin.ext (by have := hle; omega))
      · intro h
        exact (h (Finset.mem_univ i)).elim
    simpa [hi0, hSi] using hx i
  · let prev : Fin w := ⟨i.val - 1, by omega⟩
    have hSdiff : S i - S prev = (2 : ℤ) ^ i.val * z i := by
      simp only [S, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i]
      · have hnot : ¬(i ≤ prev) := fun h => by
          have : i.val ≤ i.val - 1 := h
          omega
        simp [hnot]
      · intro j _ hji
        have hne' : j.val ≠ i.val := fun h => hji (Fin.ext h)
        have hiff : j ≤ i ↔ j ≤ prev := by
          change j.val ≤ i.val ↔ j.val ≤ i.val - 1
          omega
        by_cases hj : j ≤ prev <;> simp [hiff, hj]
      · intro h
        exact (h (Finset.mem_univ i)).elim
    have hprev_eq : (2 : ℤ) ^ i.val * x prev = S prev := by
      simpa only [prev, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] using hx prev
    have hi_eq : (2 : ℤ) ^ i.val * (2 * x i) = S i := by
      have h := hx i
      rw [pow_succ] at h
      linarith
    exact mul_left_cancel₀ (pow_ne_zero i.val (by norm_num : (2 : ℤ) ≠ 0)) (by linarith)

private theorem gpvGadgetBasis_generates {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℕ)
    {z : ι × Fin w → ℤ} (hz : InKernelLattice (gadgetMatrix (ι := ι) w) z) :
    ∃ x : ι × Fin w → ℤ, gadgetBasis w *ᵥ x = z := by
  have hblock (i : ι) : InScalarKernel w (fun j => z (i, j)) := by
    have hi := congrFun hz i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, gadgetMatrix_apply, ite_mul,
      zero_mul, Function.comp_apply, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i
      (fun r _ hri => Finset.sum_eq_zero fun _ _ => by simp [hri.symm])
      (fun h => (h (Finset.mem_univ i)).elim)] at hi
    simpa only [InScalarKernel, dotProduct, gadgetVector_apply, Function.comp_apply,
      ↓reduceIte] using hi
  choose xb hxb using fun i => gpvScalarBasis_generates w (hblock i)
  refine ⟨fun p => xb p.1 p.2, funext fun ⟨i, j⟩ => ?_⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, gadgetBasis_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single i
    (fun r _ hri => Finset.sum_eq_zero fun _ _ => by simp [hri.symm])
    (fun h => (h (Finset.mem_univ i)).elim)]
  simpa only [↓reduceIte, Matrix.mulVec, dotProduct] using congrFun (hxb i) j

private theorem gpvScalarBasis_mulVec_real_eq_zero (w : ℕ) {u : Fin w → ℝ}
    (hu : (scalarBasis w).map (Int.cast : ℤ → ℝ) *ᵥ u = 0) : u = 0 := by
  have hstrong : ∀ k : ℕ, (hk : k < w) → u ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hrow := congrFun hu ⟨k, hk⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, scalarBasis, Pi.zero_apply] at hrow
      have hsum : (∑ j : Fin w, ((if k = j.val then (2 : ℤ)
          else if k = j.val + 1 then -1 else 0 : ℤ) : ℝ) * u j) = 2 * u ⟨k, hk⟩ := by
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hjk
          have hne : k ≠ j.val := fun h => hjk (Fin.ext h.symm)
          by_cases hprev : k = j.val + 1
          · have hj0 : u j = 0 := by
              simpa [Fin.eta] using ih j.val (by omega) j.isLt
            simp [hprev, hj0]
          · simp [hne, hprev]
        · intro h
          exact (h (Finset.mem_univ _)).elim
      rw [hsum] at hrow
      linarith
  exact funext fun j => hstrong j.val j.isLt

private def gpvMPIndexEquiv (n mbar w : ℕ) :
    Fin (mbar + n * w) ≃ Fin mbar ⊕ (Fin n × Fin w) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)

/-- Convert a Micciancio–Peikert matrix `Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2^w))`
into `DualRegev` orientation `Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2^w))`. -/
def gpvMPToDualRegevMatrix {n mbar w : ℕ}
    (A : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))) :
    Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)) :=
  fun i j => A j (gpvMPIndexEquiv n mbar w i)

private theorem gpvCastVector_vecMul_mpToDual {n mbar w : ℕ}
    (A : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))
    (x : Fin (mbar + n * w) → ℤ) :
    castVector w x ᵥ* gpvMPToDualRegevMatrix A =
      A *ᵥ (Int.cast ∘ (x ∘ (gpvMPIndexEquiv n mbar w).symm)) := by
  funext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, castVector, gpvMPToDualRegevMatrix,
    Function.comp_apply]
  rw [← (gpvMPIndexEquiv n mbar w).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

private def gpvMPBlockBasis {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    Matrix (Fin mbar ⊕ (Fin n × Fin w)) (Fin mbar ⊕ (Fin n × Fin w)) ℤ :=
  let W := gadgetDecompMatrix w (-(Hinv * Abar))
  Matrix.fromBlocks (1 + R * W) (R * gadgetBasis w) W (gadgetBasis w)

private theorem gpvMPBlockBasis_eq_mul {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    gpvMPBlockBasis Abar R Hinv =
      Matrix.fromBlocks (1 : Matrix (Fin mbar) (Fin mbar) ℤ) R 0 1 *
        Matrix.fromBlocks 1 0 (gadgetDecompMatrix w (-(Hinv * Abar))) (gadgetBasis w) := by
  rw [gpvMPBlockBasis, Matrix.fromBlocks_multiply]
  simp

private theorem gpvTaggedMatrix_mul_mpBlockBasis {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1) :
    taggedMatrix w Abar R H * (gpvMPBlockBasis Abar R Hinv).map (Int.cast : ℤ → ZMod (2 ^ w)) =
      0 := by
  let W := gadgetDecompMatrix w (-(Hinv * Abar))
  have h1 : (gpvMPBlockBasis Abar R Hinv).map (Int.cast : ℤ → ZMod (2 ^ w)) =
      Matrix.fromCols
        (Matrix.fromRows
          ((1 : Matrix (Fin mbar) (Fin mbar) (ZMod (2 ^ w))) + (R * W).map Int.cast)
          (W.map Int.cast))
        ((extendedGadgetBasis w R).map Int.cast) := by
    ext k c
    cases k <;> cases c <;>
      simp [gpvMPBlockBasis, extendedGadgetBasis_eq_fromRows, W, Matrix.one_apply]
  rw [h1, Matrix.mul_fromCols]
  have hleft : taggedMatrix w Abar R H *
      Matrix.fromRows
        ((1 : Matrix (Fin mbar) (Fin mbar) (ZMod (2 ^ w))) + (R * W).map Int.cast)
        (W.map Int.cast) = 0 := by
    have hRW : (R * W).map (Int.cast : ℤ → ZMod (2 ^ w)) = R.map Int.cast * W.map Int.cast :=
      Matrix.ext fun i j => RingHom.map_matrix_mul R W i j (Int.castRingHom _)
    rw [taggedMatrix, Matrix.fromCols_mul_fromRows, hRW, Matrix.mul_add, Matrix.mul_one,
      taggedRightBlock, Matrix.sub_mul, Matrix.mul_assoc,
      gadgetMatrix_mul_gadgetDecompMatrix, Matrix.mul_neg, ← Matrix.mul_assoc H Hinv, hH,
      Matrix.one_mul, Matrix.mul_assoc Abar]
    abel
  rw [hleft, taggedMatrix_mul_extendedGadgetBasis]
  ext i c
  cases c <;> simp

private theorem gpvMPBlockBasis_generates {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1) (hH' : Hinv * H = 1)
    {x : Fin mbar ⊕ (Fin n × Fin w) → ℤ}
    (hx : InKernelLattice (taggedMatrix w Abar R H) x) :
    ∃ c : Fin mbar ⊕ (Fin n × Fin w) → ℤ, gpvMPBlockBasis Abar R Hinv *ᵥ c = x := by
  let W := gadgetDecompMatrix w (-(Hinv * Abar))
  let x₁ : Fin mbar → ℤ := x ∘ Sum.inl
  let x₂ : Fin n × Fin w → ℤ := x ∘ Sum.inr
  let y₁ : Fin mbar → ℤ := x₁ - R *ᵥ x₂
  let y₂ : Fin n × Fin w → ℤ := x₂ - W *ᵥ y₁
  have hkerG : InKernelLattice (gadgetMatrix w) y₂ := by
    have hx' : Abar *ᵥ (Int.cast ∘ x₁) +
        (H * gadgetMatrix w - Abar * R.map Int.cast) *ᵥ (Int.cast ∘ x₂) = 0 := by
      simpa only [InKernelLattice, taggedMatrix, taggedRightBlock, Matrix.fromCols_mulVec,
        Function.comp_assoc] using hx
    have hRx : (Int.cast ∘ (R *ᵥ x₂) : Fin mbar → ZMod (2 ^ w)) =
        R.map Int.cast *ᵥ (Int.cast ∘ x₂) :=
      funext (RingHom.map_mulVec (Int.castRingHom _) R x₂)
    have hWy : (Int.cast ∘ (W *ᵥ y₁) : Fin n × Fin w → ZMod (2 ^ w)) =
        W.map Int.cast *ᵥ (Int.cast ∘ y₁) :=
      funext (RingHom.map_mulVec (Int.castRingHom _) W y₁)
    have hy₁ : (Int.cast ∘ y₁ : Fin mbar → ZMod (2 ^ w)) =
        (Int.cast ∘ x₁) - R.map Int.cast *ᵥ (Int.cast ∘ x₂) := by
      funext j
      simp [y₁, ← hRx]
    have hHy₂ : H *ᵥ (gadgetMatrix w *ᵥ (Int.cast ∘ y₂)) = 0 := by
      have hy₂ : (Int.cast ∘ y₂ : Fin n × Fin w → ZMod (2 ^ w)) =
          (Int.cast ∘ x₂) - W.map Int.cast *ᵥ (Int.cast ∘ y₁) := by
        funext p
        simp [y₂, ← hWy]
      rw [hy₂, Matrix.mulVec_sub, Matrix.mulVec_mulVec, gadgetMatrix_mul_gadgetDecompMatrix,
        Matrix.mulVec_sub, Matrix.mulVec_mulVec (Int.cast ∘ y₁) H (-(Hinv * Abar)),
        Matrix.mul_neg, ← Matrix.mul_assoc H Hinv, hH, Matrix.one_mul, Matrix.neg_mulVec,
        sub_neg_eq_add, hy₁, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [Matrix.sub_mulVec] at hx'
      rw [← hx']
      abel
    unfold InKernelLattice
    calc gadgetMatrix w *ᵥ (Int.cast ∘ y₂)
        = (Hinv * H) *ᵥ (gadgetMatrix w *ᵥ (Int.cast ∘ y₂)) := by rw [hH', Matrix.one_mulVec]
      _ = Hinv *ᵥ (H *ᵥ (gadgetMatrix w *ᵥ (Int.cast ∘ y₂))) := by
          rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hHy₂, Matrix.mulVec_zero]
  obtain ⟨c₂, hc₂⟩ := gpvGadgetBasis_generates w hkerG
  refine ⟨Sum.elim y₁ c₂, ?_⟩
  rw [gpvMPBlockBasis_eq_mul, ← Matrix.mulVec_mulVec]
  have hmid : Matrix.fromBlocks (1 : Matrix (Fin mbar) (Fin mbar) ℤ) 0 W (gadgetBasis w) *ᵥ
      Sum.elim y₁ c₂ = Sum.elim y₁ x₂ := by
    rw [Matrix.fromBlocks_mulVec]
    simp [hc₂, y₂]
  rw [hmid, Matrix.fromBlocks_mulVec]
  ext k
  cases k with
  | inl j => simp [y₁, x₁]
  | inr p => simp [x₂]

private theorem gpvMPBlockBasis_mulVec_real_eq_zero {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    {u : Fin mbar ⊕ (Fin n × Fin w) → ℝ}
    (hu : (gpvMPBlockBasis Abar R Hinv).map (Int.cast : ℤ → ℝ) *ᵥ u = 0) : u = 0 := by
  let W := gadgetDecompMatrix w (-(Hinv * Abar))
  let U : Matrix (Fin mbar ⊕ (Fin n × Fin w)) (Fin mbar ⊕ (Fin n × Fin w)) ℝ :=
    Matrix.fromBlocks 1 (R.map Int.cast) 0 1
  let Uinv : Matrix (Fin mbar ⊕ (Fin n × Fin w)) (Fin mbar ⊕ (Fin n × Fin w)) ℝ :=
    Matrix.fromBlocks 1 (-(R.map Int.cast)) 0 1
  let L : Matrix (Fin mbar ⊕ (Fin n × Fin w)) (Fin mbar ⊕ (Fin n × Fin w)) ℝ :=
    Matrix.fromBlocks 1 0 (W.map Int.cast) ((gadgetBasis w).map Int.cast)
  have hfac : (gpvMPBlockBasis Abar R Hinv).map (Int.cast : ℤ → ℝ) = U * L := by
    have hRW : (R * W).map (Int.cast : ℤ → ℝ) = R.map Int.cast * W.map Int.cast :=
      Matrix.ext fun i j => RingHom.map_matrix_mul R W i j (Int.castRingHom ℝ)
    have hRS : (R * gadgetBasis w).map (Int.cast : ℤ → ℝ) =
        R.map Int.cast * (gadgetBasis w).map Int.cast :=
      Matrix.ext fun i j => RingHom.map_matrix_mul R (gadgetBasis w) i j (Int.castRingHom ℝ)
    rw [show U * L = Matrix.fromBlocks (1 + R.map Int.cast * W.map Int.cast)
        (R.map Int.cast * (gadgetBasis w).map Int.cast) (W.map Int.cast)
        ((gadgetBasis w).map Int.cast) by
      simp [U, L, Matrix.fromBlocks_multiply]]
    ext a b
    cases a <;> cases b <;>
      simp [gpvMPBlockBasis, W, ← hRW, ← hRS, Matrix.one_apply]
  have hUL : Uinv * U = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp
  have hLu : L *ᵥ u = 0 := by
    calc L *ᵥ u = (Uinv * U) *ᵥ (L *ᵥ u) := by rw [hUL, Matrix.one_mulVec]
      _ = Uinv *ᵥ ((U * L) *ᵥ u) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [← hfac, hu, Matrix.mulVec_zero]
  have hu₁ : u ∘ Sum.inl = 0 := by
    funext j
    have h := congrFun hLu (Sum.inl j)
    simpa [L, Matrix.fromBlocks_mulVec] using h
  have hu₂ : (gadgetBasis w).map (Int.cast : ℤ → ℝ) *ᵥ (u ∘ Sum.inr) = 0 := by
    funext p
    have h := congrFun hLu (Sum.inr p)
    simpa [L, Matrix.fromBlocks_mulVec, hu₁] using h
  have hu₂0 : u ∘ Sum.inr = 0 := by
    funext ⟨i, j⟩
    have hbi : (scalarBasis w).map (Int.cast : ℤ → ℝ) *ᵥ (fun k => u (Sum.inr (i, k))) = 0 := by
      funext r
      have h := congrFun hu₂ (i, r)
      simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, gadgetBasis_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq] using h
    exact congrFun (gpvScalarBasis_mulVec_real_eq_zero w hbi) j
  funext k
  cases k with
  | inl j => exact congrFun hu₁ j
  | inr p => exact congrFun hu₂0 p

private theorem gpvMPFullBasis_linearIndependent {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    LinearIndependent ℝ (fun j => gpvIntToEuclid fun i =>
      gpvMPBlockBasis Abar R Hinv (gpvMPIndexEquiv n mbar w i) (gpvMPIndexEquiv n mbar w j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let u : Fin mbar ⊕ (Fin n × Fin w) → ℝ := g ∘ (gpvMPIndexEquiv n mbar w).symm
  have hu : (gpvMPBlockBasis Abar R Hinv).map (Int.cast : ℤ → ℝ) *ᵥ u = 0 := by
    funext a
    have ha := congrArg (fun x : EuclideanSpace ℝ (Fin (mbar + n * w)) =>
      WithLp.ofLp x ((gpvMPIndexEquiv n mbar w).symm a)) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply, gpvIntToEuclid,
      Equiv.apply_symm_apply] at ha
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, u, Function.comp_apply, Pi.zero_apply]
    rw [← (gpvMPIndexEquiv n mbar w).sum_comp]
    simpa only [Equiv.symm_apply_apply, mul_comm] using ha
  have hu0 := gpvMPBlockBasis_mulVec_real_eq_zero Abar R Hinv hu
  simpa [u] using congrFun hu0 (gpvMPIndexEquiv n mbar w j)

private theorem gpvMPFullBasis_span_eq {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1) (hH' : Hinv * H = 1) :
    Submodule.span ℤ (Set.range (fun j => gpvIntToEuclid fun i =>
      gpvMPBlockBasis Abar R Hinv (gpvMPIndexEquiv n mbar w i) (gpvMPIndexEquiv n mbar w j))) =
      gpvKernelLattice (gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine (gpvMem_kernelLattice_iff _ _).mpr
      ⟨fun i => gpvMPBlockBasis Abar R Hinv (gpvMPIndexEquiv n mbar w i)
        (gpvMPIndexEquiv n mbar w j), ?_, rfl⟩
    rw [gpvCastVector_vecMul_mpToDual]
    funext r
    have h := congrFun (congrFun (gpvTaggedMatrix_mul_mpBlockBasis Abar R hH) r)
      (gpvMPIndexEquiv n mbar w j)
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Function.comp_apply, Equiv.apply_symm_apply, Matrix.zero_apply, Pi.zero_apply] using h
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := (gpvMem_kernelLattice_iff _ x).mp hx
    rw [gpvCastVector_vecMul_mpToDual] at hv
    obtain ⟨c, hc⟩ := gpvMPBlockBasis_generates Abar R hH hH' hv
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c ∘ gpvMPIndexEquiv n mbar w, ?_⟩
    ext i
    have hi := congrFun hc (gpvMPIndexEquiv n mbar w i)
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Equiv.symm_apply_apply] at hi
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      zsmul_eq_mul, gpvIntToEuclid, Function.comp_apply]
    rw [← hi, ← (gpvMPIndexEquiv n mbar w).sum_comp]
    push_cast
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Full-rank `GPVKernelBasis` for the `DualRegev`-oriented Micciancio–Peikert tagged matrix
`gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)`. -/
def gpvMPFullBasis {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1) (hH' : Hinv * H = 1) :
    GPVKernelBasis (gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)) where
  vecs := fun j =>
    gpvIntToEuclid fun i =>
      gpvMPBlockBasis Abar R Hinv (gpvMPIndexEquiv n mbar w i) (gpvMPIndexEquiv n mbar w j)
  linearIndependent := gpvMPFullBasis_linearIndependent Abar R Hinv
  span_eq := gpvMPFullBasis_span_eq Abar R hH hH'

/-- Deterministic Micciancio–Peikert syndrome inversion transported to `DualRegev` index type
`Fin (mbar + n * w)`. -/
def gpvMPInvertSyndrome {n mbar w : ℕ}
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (u : Fin n → ZMod (2 ^ w)) : Fin (mbar + n * w) → ℤ :=
  fun i => invertSyndrome w Hinv R u (gpvMPIndexEquiv n mbar w i)

private theorem gpvCastVector_mpInvertSyndrome_vecMul {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (u : Fin n → ZMod (2 ^ w)) :
    castVector w (gpvMPInvertSyndrome Hinv R u) ᵥ*
        gpvMPToDualRegevMatrix (taggedMatrix w Abar R H) = u := by
  rw [gpvCastVector_vecMul_mpToDual]
  have hcomp : gpvMPInvertSyndrome Hinv R u ∘ (gpvMPIndexEquiv n mbar w).symm =
      invertSyndrome w Hinv R u := by
    funext k
    simp [gpvMPInvertSyndrome]
  rw [hcomp]
  exact taggedMatrix_mulVec_invertSyndrome w Abar R hH u

private theorem gpvNatAbs_mpInvertSyndrome_le {n mbar w B_R : ℕ}
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ B_R)
    (u : Fin n → ZMod (2 ^ w)) (i : Fin (mbar + n * w)) :
    (gpvMPInvertSyndrome Hinv R u i).natAbs ≤ max 1 (n * w * B_R) := by
  unfold gpvMPInvertSyndrome
  cases hk : gpvMPIndexEquiv n mbar w i with
  | inl j =>
    have h := natAbs_invertSyndrome_inl_le w Hinv R u j B_R (fun p => hR j p)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans (le_max_right _ _)
  | inr p =>
    exact (natAbs_invertSyndrome_inr_le w Hinv R u p).trans (le_max_left _ _)

end MPBasis

/-! ### `SamplePre`, coset discrete Gaussian, tails, and support guard -/

section SamplePreCore

variable {n m w : ℕ}

/-- GPV `SamplePre`: given a basis `T` of `gpvKernelLattice A`, width `s > 0`, and any preimage `t`
of `u`, sample `v ← sampleD T.vecs T.linearIndependent s hs (-gpvIntToEuclid t)` and return
`t + gpvEuclidToInt v.val`. -/
def gpvSamplePre {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) : PMF (Fin m → ℤ) :=
  (sampleD T.vecs T.linearIndependent s hs (-gpvIntToEuclid t)).map
    fun (v : Submodule.span ℤ (Set.range T.vecs)) => t + gpvEuclidToInt v.val

/-- Exact coset discrete Gaussian `D_{Λ_q^u(A), s}` on `t + Λ_q^⊥(A)`. -/
@[expose] def gpvCosetGaussian (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) : PMF (Fin m → ℤ) :=
  letI : DiscreteTopology (gpvKernelLattice A) := gpvKernelLattice_discreteTopology A
  (ZLattice.discreteGaussian (gpvKernelLattice A) s hs (-gpvIntToEuclid t)).map
    fun (v : gpvKernelLattice A) => t + gpvEuclidToInt v.val

/-- Pointwise probability mass of `gpvCosetGaussian` on any coset element `e`. -/
theorem gpvCosetGaussian_apply {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (s : ℝ) (hs : 0 < s) (t e : Fin m → ℤ) (he : castVector w e ᵥ* A = castVector w t ᵥ* A) :
    gpvCosetGaussian A s hs t e =
      ENNReal.ofReal (gaussianWeight s (gpvIntToEuclid e)) /
        ENNReal.ofReal (ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t)) := by
  classical
  let : DiscreteTopology (gpvKernelLattice A) := gpvKernelLattice_discreteTopology A
  have hmem : gpvIntToEuclid (e - t) ∈ gpvKernelLattice A := by
    refine (gpvMem_kernelLattice_iff A _).mpr ⟨e - t, ?_, rfl⟩
    rw [sub_eq_add_neg, gpvCastVector_add, gpvCastVector_neg, Matrix.add_vecMul, Matrix.neg_vecMul,
      he, add_neg_cancel]
  let v₀ : gpvKernelLattice A := ⟨gpvIntToEuclid (e - t), hmem⟩
  rw [gpvCosetGaussian, PMF.map_apply, tsum_eq_single v₀]
  · have hsum : t + gpvEuclidToInt v₀.val = e := by
      simp only [v₀, gpvEuclidToInt_intToEuclid, add_sub_cancel]
    rw [ite_eq_left hsum.symm, ZLattice.discreteGaussian_apply]
    have harg : v₀.val - -gpvIntToEuclid t = gpvIntToEuclid e := by simp [v₀]
    rw [harg]
  · intro v hv
    refine ite_eq_right fun hEq => hv (Subtype.ext ?_)
    have hdec : gpvEuclidToInt v.val = e - t := eq_sub_of_add_eq' hEq.symm
    rw [← gpvIntToEuclid_euclidToInt_of_mem v.property, hdec]

/-- `gpvCosetGaussian` depends only on the syndrome `castVector w t ᵥ* A`, not on the choice of
representative `t`. -/
theorem gpvCosetGaussian_eq_of_syndrome_eq {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (s : ℝ) (hs : 0 < s) {t₁ t₂ : Fin m → ℤ}
    (ht : castVector w t₁ ᵥ* A = castVector w t₂ ᵥ* A) :
    gpvCosetGaussian A s hs t₁ = gpvCosetGaussian A s hs t₂ := by
  let : DiscreteTopology (gpvKernelLattice A) := gpvKernelLattice_discreteTopology A
  have hdiff : gpvIntToEuclid (t₁ - t₂) ∈ gpvKernelLattice A := by
    refine (gpvMem_kernelLattice_iff A _).mpr ⟨t₁ - t₂, ?_, rfl⟩
    rw [sub_eq_add_neg, gpvCastVector_add, gpvCastVector_neg, Matrix.add_vecMul, Matrix.neg_vecMul,
      ht, add_neg_cancel]
  have hmass : ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t₁) =
      ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t₂) := by
    have hshift : -gpvIntToEuclid t₂ = -gpvIntToEuclid t₁ +
        ((⟨gpvIntToEuclid (t₁ - t₂), hdiff⟩ : gpvKernelLattice A) : EuclideanSpace ℝ (Fin m)) := by
      simp only [gpvIntToEuclid_sub]
      abel
    rw [hshift, ZLattice.gaussianMass_add]
  ext e
  by_cases he : castVector w e ᵥ* A = castVector w t₁ ᵥ* A
  · rw [gpvCosetGaussian_apply s hs t₁ e he, gpvCosetGaussian_apply s hs t₂ e (he.trans ht), hmass]
  · have hzero (t : Fin m → ℤ) (hneq : castVector w e ᵥ* A ≠ castVector w t ᵥ* A) :
        gpvCosetGaussian A s hs t e = 0 := by
      classical
      rw [gpvCosetGaussian, PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun v => ite_eq_right fun hEq => hneq ?_
      rw [hEq, gpvCastVector_add, Matrix.add_vecMul, gpvCastVector_euclidToInt_vecMul v.property,
        add_zero]
    rw [hzero t₁ he, hzero t₂ (ht ▸ he)]

/-- Every preimage sampled by `gpvSamplePre` satisfies `castVector w e ᵥ* A = u` unconditionally. -/
theorem gpvSamplePre_syndrome_eq {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) {t : Fin m → ℤ} {u : Fin n → ZMod (2 ^ w)}
    (ht : castVector w t ᵥ* A = u) {e : Fin m → ℤ}
    (he : e ∈ (gpvSamplePre T s hs t).support) :
    castVector w e ᵥ* A = u := by
  supp_cases he [gpvSamplePre] with ⟨v, _, rfl⟩
  have hv : v.val ∈ gpvKernelLattice A := T.span_eq ▸ v.property
  rw [gpvCastVector_add, Matrix.add_vecMul, ht, gpvCastVector_euclidToInt_vecMul hv, add_zero]

/-- `gpvSamplePre` is within statistical distance `((1 + ε) / (1 - ε)) ^ m - 1` of the coset
discrete Gaussian `gpvCosetGaussian A s hs t`. -/
theorem gpvSamplePre_closeTo_cosetGaussian {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin m, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ T.vecs i‖)
    (t : Fin m → ℤ) :
    CloseTo (gpvSamplePre T s hs t) (gpvCosetGaussian A s hs t)
      (ENNReal.ofReal (((1 + ε) / (1 - ε)) ^ m - 1)) := by
  let : DiscreteTopology (Submodule.span ℤ (Set.range T.vecs)) :=
    spanInt_discreteTopology T.linearIndependent
  let : DiscreteTopology (gpvKernelLattice A) := gpvKernelLattice_discreteTopology A
  have hD := sampleD_closeTo_discreteGaussian T.vecs T.linearIndependent s hs ε hε0 hε1 hη
    (-gpvIntToEuclid t)
  have hcast :
      (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range T.vecs)) s hs (-gpvIntToEuclid t)).map
        (fun (v : Submodule.span ℤ (Set.range T.vecs)) => t + gpvEuclidToInt v.val) =
      gpvCosetGaussian A s hs t := by
    let eSub : Submodule.span ℤ (Set.range T.vecs) ≃ gpvKernelLattice A :=
      { toFun := fun v => ⟨v.val, T.span_eq ▸ v.property⟩
        invFun := fun v => ⟨v.val, T.span_eq.symm ▸ v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hmap :
        (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range T.vecs)) s hs
          (-gpvIntToEuclid t)).map eSub =
        ZLattice.discreteGaussian (gpvKernelLattice A) s hs (-gpvIntToEuclid t) := by
      classical
      have hmass : ZLattice.gaussianMass (Submodule.span ℤ (Set.range T.vecs)) s
          (-gpvIntToEuclid t) =
          ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t) := by
        unfold ZLattice.gaussianMass
        exact eSub.tsum_eq fun z => gaussianWeight s (z.val - -gpvIntToEuclid t)
      ext z
      rw [PMF.map_apply, tsum_eq_single (eSub.symm z)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, ZLattice.discreteGaussian_apply, hmass]
        rfl
      · intro v hv
        exact ite_eq_right fun hEq => hv (eSub.injective (by simpa using hEq.symm))
    rw [gpvCosetGaussian, ← hmap, PMF.map_comp]
    rfl
  rw [gpvSamplePre, ← hcast]
  exact hD.map _

/-- Explicit Euclidean tail bound for `gpvCosetGaussian` via
`ZLattice.discreteGaussian_norm_ge_le`. -/
theorem gpvCosetGaussian_tail_le {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (s : ℝ) (hs : 0 < s) (tw : ℝ) (hst : s < tw) (t : Fin m → ℤ) (R : ℝ) (hR : 0 ≤ R) :
    (gpvCosetGaussian A s hs t).toOuterMeasure {e : Fin m → ℤ | R ≤ ‖gpvIntToEuclid e‖} ≤
      ENNReal.ofReal (Real.exp (-Real.pi * (1 / s ^ 2 - 1 / tw ^ 2) * R ^ 2) *
        (ZLattice.gaussianMass (gpvKernelLattice A) tw (-gpvIntToEuclid t) /
          ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t))) := by
  let : DiscreteTopology (gpvKernelLattice A) := gpvKernelLattice_discreteTopology A
  rw [gpvCosetGaussian, PMF.toOuterMeasure_map_apply]
  have hpre : (fun (v : gpvKernelLattice A) => t + gpvEuclidToInt v.val) ⁻¹'
      {e | R ≤ ‖gpvIntToEuclid e‖} =
      {v : gpvKernelLattice A | R ≤ ‖v.val - -gpvIntToEuclid t‖} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, gpvIntToEuclid_add,
      gpvIntToEuclid_euclidToInt_of_mem v.property, sub_neg_eq_add, add_comm]
  rw [hpre]
  exact ZLattice.discreteGaussian_norm_ge_le (gpvKernelLattice A) s hs tw hst (-gpvIntToEuclid t)
    R hR

/-- Explicit Euclidean tail bound for `gpvSamplePre` combining `gpvSamplePre_closeTo_cosetGaussian`
and `gpvCosetGaussian_tail_le`. -/
theorem gpvSamplePre_tail_le {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (tw : ℝ) (hst : s < tw)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin m, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ T.vecs i‖)
    (t : Fin m → ℤ) (R : ℝ) (hR : 0 ≤ R) :
    (gpvSamplePre T s hs t).toOuterMeasure {e : Fin m → ℤ | R ≤ ‖gpvIntToEuclid e‖} ≤
      ENNReal.ofReal (Real.exp (-Real.pi * (1 / s ^ 2 - 1 / tw ^ 2) * R ^ 2) *
        (ZLattice.gaussianMass (gpvKernelLattice A) tw (-gpvIntToEuclid t) /
          ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t))) +
        ENNReal.ofReal (((1 + ε) / (1 - ε)) ^ m - 1) :=
  ((gpvSamplePre_closeTo_cosetGaussian T s hs ε hε0 hε1 hη t)
    {e | R ≤ ‖gpvIntToEuclid e‖}).trans
    (add_le_add (gpvCosetGaussian_tail_le s hs tw hst t R hR) le_rfl)

/-- Support of untrimmed `gpvSamplePre` is the entire coset `{e | castVector w e ᵥ* A = u}`. -/
theorem gpvSamplePre_support_eq_coset {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) :
    (gpvSamplePre T s hs t).support =
      {e : Fin m → ℤ | castVector w e ᵥ* A = castVector w t ᵥ* A} := by
  ext e
  refine ⟨fun he => gpvSamplePre_syndrome_eq T s hs rfl he, fun he => ?_⟩
  have hmem : gpvIntToEuclid (e - t) ∈ Submodule.span ℤ (Set.range T.vecs) := by
    rw [T.span_eq]
    refine (gpvMem_kernelLattice_iff A _).mpr ⟨e - t, ?_, rfl⟩
    rw [sub_eq_add_neg, gpvCastVector_add, gpvCastVector_neg, Matrix.add_vecMul, Matrix.neg_vecMul,
      he, add_neg_cancel]
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨gpvIntToEuclid (e - t), hmem⟩, ?_, ?_⟩
  · rw [sampleD_support]
    trivial
  · simp only [gpvEuclidToInt_intToEuclid, add_sub_cancel]

/-- **Critical Guard**: for `m > 0`, untrimmed `gpvSamplePre` never satisfies a worst-case
infinity-norm bound `∀ e ∈ support, ∀ i, (e i).natAbs ≤ bound`, because its support is the entire
infinite coset `t + Λ_q^⊥(A)`. -/
theorem gpvSamplePre_not_bounded {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} (hm : 0 < m)
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) (bound : ℕ) :
    ¬ ∀ e ∈ (gpvSamplePre T s hs t).support, ∀ i, (e i).natAbs ≤ bound := by
  intro hall
  let i₀ : Fin m := ⟨0, hm⟩
  let k : ℤ := (bound + (t i₀).natAbs + 1 : ℕ)
  let e : Fin m → ℤ := fun i => if i = i₀ then t i₀ + k * (2 ^ w : ℤ) else t i
  have hsyn : castVector w e ᵥ* A = castVector w t ᵥ* A := by
    have hcast : castVector w e = castVector w t := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        have hq : ((2 ^ w : ℤ) : ZMod (2 ^ w)) = 0 := by
          exact_mod_cast CharP.cast_eq_zero (ZMod (2 ^ w)) (2 ^ w)
        simp [castVector, e, hq]
      · simp [castVector, e, hi]
    rw [hcast]
  have hmem : e ∈ (gpvSamplePre T s hs t).support := by
    rw [gpvSamplePre_support_eq_coset]
    exact hsyn
  have hle := hall e hmem i₀
  have hqpos : (1 : ℤ) ≤ (2 ^ w : ℤ) := mod_cast Nat.one_le_two_pow
  have hgt : (bound : ℤ) < e i₀ := by
    simp only [e, ↓reduceIte]
    have ht_le : -((t i₀).natAbs : ℤ) ≤ t i₀ := by omega
    have hk : (bound : ℤ) + (t i₀).natAbs + 1 ≤ k * (2 ^ w : ℤ) := by
      have : (bound : ℤ) + (t i₀).natAbs + 1 = k := by simp [k]
      nlinarith
    linarith
  have hnat : (bound : ℤ) < ((e i₀).natAbs : ℤ) :=
    hgt.trans_le (le_trans (le_abs_self _) (Int.natCast_natAbs _).symm.le)
  omega

end SamplePreCore

/-! ### Rejection-truncated `SamplePreBounded`, quantization to `ProbComp`, and `GPVTrapdoor` -/

section BoundedAndTrapdoor

/-- Rejection-truncated `SamplePre` conditioned on `∀ i, (e i).natAbs ≤ bound`. -/
def gpvSamplePreBounded {n m w : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) (bound : ℕ)
    (ht : ∀ i, (t i).natAbs ≤ bound) : PMF (Fin m → ℤ) :=
  (gpvSamplePre T s hs t).filter {e | ∀ i, (e i).natAbs ≤ bound}
    ⟨t, ht, by rw [gpvSamplePre_support_eq_coset]; rfl⟩

/-- Every output of `gpvSamplePreBounded` satisfies both the syndrome equation and the entrywise
bound `|e i| ≤ bound`. -/
theorem gpvSamplePreBounded_support {n m w : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) {t : Fin m → ℤ} {u : Fin n → ZMod (2 ^ w)}
    (hu : castVector w t ᵥ* A = u) (bound : ℕ) (ht : ∀ i, (t i).natAbs ≤ bound)
    {e : Fin m → ℤ} (he : e ∈ (gpvSamplePreBounded T s hs t bound ht).support) :
    castVector w e ᵥ* A = u ∧ ∀ i, (e i).natAbs ≤ bound := by
  supp_cases he [gpvSamplePreBounded, PMF.mem_support_filter_iff] with ⟨hbd, hsupp⟩
  exact ⟨gpvSamplePre_syndrome_eq T s hs hu hsupp, hbd⟩

/-- `gpvSamplePreBounded` is within the discarded tail probability (hence `≤ 2 * tailProb`) of
untrimmed `gpvSamplePre`. -/
theorem gpvSamplePreBounded_closeTo_samplePre {n m w : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) (bound : ℕ)
    (ht : ∀ i, (t i).natAbs ≤ bound) :
    CloseTo (gpvSamplePre T s hs t) (gpvSamplePreBounded T s hs t bound ht)
      ((gpvSamplePre T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ) :=
  closeTo_self_filter_of_le _ _ _ le_rfl

/-- Factor-of-two form of `gpvSamplePreBounded_closeTo_samplePre` matching `2 * tailProb`. -/
theorem gpvSamplePreBounded_closeTo_two_mul_tail {n m w : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) (bound : ℕ)
    (ht : ∀ i, (t i).natAbs ≤ bound) :
    CloseTo (gpvSamplePre T s hs t) (gpvSamplePreBounded T s hs t bound ht)
      (2 * (gpvSamplePre T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ) :=
  (gpvSamplePreBounded_closeTo_samplePre T s hs t bound ht).mono
    (le_mul_of_one_le_left zero_le (by norm_num))

/-- Finite box `{e : Fin m → ℤ | ∀ i, (e i).natAbs ≤ bound}` as a `Finset`. -/
@[expose] def gpvBoundedBoxFinset (m bound : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ : Fin m => Finset.Icc (-(bound : ℤ)) (bound : ℤ)

/-- Membership in `gpvBoundedBoxFinset m bound` characterizes coordinatewise `natAbs ≤ bound`. -/
@[simp] theorem gpvMem_boundedBoxFinset_iff {m bound : ℕ} (e : Fin m → ℤ) :
    e ∈ gpvBoundedBoxFinset m bound ↔ ∀ i, (e i).natAbs ≤ bound := by
  simp only [gpvBoundedBoxFinset, Fintype.mem_piFinset, Finset.mem_Icc]
  exact forall_congr' fun i => by omega

private theorem gpvCard_boundedBoxFinset (m bound : ℕ) :
    (gpvBoundedBoxFinset m bound).card = (2 * bound + 1) ^ m := by
  simp only [gpvBoundedBoxFinset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

private def gpvBoundedPreimageFinset {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (bound : ℕ) (u : Fin n → ZMod (2 ^ w)) : Finset (Fin m → ℤ) :=
  (gpvBoundedBoxFinset m bound).filter fun e => castVector w e ᵥ* A = u

@[simp] private theorem gpvMem_boundedPreimageFinset_iff {n m w : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (bound : ℕ) (u : Fin n → ZMod (2 ^ w))
    (e : Fin m → ℤ) :
    e ∈ gpvBoundedPreimageFinset A bound u ↔
      (∀ i, (e i).natAbs ≤ bound) ∧ castVector w e ᵥ* A = u := by
  simp [gpvBoundedPreimageFinset]

private def gpvQuantWeight {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (x₀ : α) (N : ℕ) (x : α) : ℕ :=
  ⌊(p x).toReal * N⌋₊ + if x = x₀ then N - ∑ y ∈ S, ⌊(p y).toReal * N⌋₊ else 0

private theorem gpvSum_floor_le {α : Type} (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (N : ℕ) :
    ∑ y ∈ S, ⌊(p y).toReal * N⌋₊ ≤ N := by
  have hsum_real : ∑ y ∈ S, (p y).toReal = 1 := by
    have htsum : ∑' y : α, (p y).toReal = 1 := by
      have hcoe := p.tsum_coe
      ennreal_to_real at hcoe
      exact hcoe
    rw [← htsum, tsum_eq_sum]
    intro y hy
    have h0 : p y = 0 := (p.apply_eq_zero_iff y).mpr fun hsupp => hy (hp hsupp)
    simp [h0]
  have hreal : (∑ y ∈ S, (⌊(p y).toReal * N⌋₊ : ℝ)) ≤ N := by
    calc ∑ y ∈ S, (⌊(p y).toReal * N⌋₊ : ℝ)
        ≤ ∑ y ∈ S, (p y).toReal * N :=
          Finset.sum_le_sum fun y _ =>
            Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg N))
      _ = (∑ y ∈ S, (p y).toReal) * N := (Finset.sum_mul _ _ _).symm
      _ = N := by rw [hsum_real, one_mul]
  exact_mod_cast hreal

private theorem gpvSum_quantWeight {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) :
    ∑ y ∈ S, gpvQuantWeight S p x₀ N y = N := by
  have hle := gpvSum_floor_le S p hp N
  simp only [gpvQuantWeight, Finset.sum_add_distrib, Finset.sum_ite_eq', hx₀, ↓reduceIte]
  omega

private def gpvQuantTable {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (x₀ : α) (N : ℕ) : List α :=
  S.toList.flatMap fun x => List.replicate (gpvQuantWeight S p x₀ N x) x

private theorem gpvQuantTable_length {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) :
    (gpvQuantTable S p x₀ N).length = N := by
  rw [gpvQuantTable, List.length_flatMap]
  simp only [List.length_replicate]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  exact gpvSum_quantWeight S p hp x₀ hx₀ N

private theorem gpvQuantTable_count {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (x₀ : α) (N : ℕ) (x : α) :
    (gpvQuantTable S p x₀ N).count x = if x ∈ S then gpvQuantWeight S p x₀ N x else 0 := by
  rw [gpvQuantTable, List.count_flatMap]
  have hmap : S.toList.map (List.count x ∘ fun y => List.replicate (gpvQuantWeight S p x₀ N y) y) =
      S.toList.map (fun y => if y = x then gpvQuantWeight S p x₀ N y else 0) := by
    refine List.map_congr_left fun y _ => ?_
    dsimp only [Function.comp_def]
    by_cases h : y = x <;> simp [List.count_replicate, h]
  rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  change (∑ y ∈ S, if y = x then gpvQuantWeight S p x₀ N y else 0) = _
  simp

private theorem gpvCard_filter_getElem {α : Type} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter fun i : Fin l.length => x = l[i.val]).card = l.count x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Finset.card_filter]
    change (∑ i : Fin (t.length + 1), if x = (a :: t)[i.val] then 1 else 0) = _
    rw [Fin.sum_univ_succ, List.count_cons, ← ih, Finset.card_filter]
    by_cases h : a = x
    · subst h
      simp
      omega
    · simp [h, Ne.symm h]

/-- Quantize any finitely supported `PMF` into a `ProbComp` using one `ProbComp.unifFin (N - 1)`
lookup table of length `N`. Every supported output lies in `S`. -/
def gpvQuantizePMF {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) (hN : 0 < N) :
    ProbComp α :=
  (fun i : Fin (N - 1 + 1) =>
    (gpvQuantTable S p x₀ N)[i.val]'(by
      rw [gpvQuantTable_length S p hp x₀ hx₀ N]
      omega)) <$> ProbComp.unifFin (N - 1)

private theorem gpvEval_quantizePMF_apply {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) (hN : 0 < N) (x : α) :
    ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN) x =
      (if x ∈ S then (gpvQuantWeight S p x₀ N x : ℝ≥0∞) else 0) / (N : ℝ≥0∞) := by
  classical
  let tbl := gpvQuantTable S p x₀ N
  have hlen : tbl.length = N := gpvQuantTable_length S p hp x₀ hx₀ N
  rw [gpvQuantizePMF, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hN]
  have hsum : (∑ i : Fin tbl.length, if x = tbl[i.val] then (N : ℝ≥0∞)⁻¹ else 0) =
      (tbl.count x : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, gpvCard_filter_getElem]
  have hfin : (∑ i : Fin (N - 1 + 1),
      if x = tbl[i.val]'(by omega) then (N : ℝ≥0∞)⁻¹ else 0) =
      (tbl.count x : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    rw [← hsum]
    refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => rfl
  rw [hfin, div_eq_mul_inv, gpvQuantTable_count]
  split_ifs <;> simp

/-- Every output of `gpvQuantizePMF` belongs to `S`. -/
theorem gpvSupport_quantizePMF_subset {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) (hN : 0 < N) :
    (ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN)).support ⊆ (S : Set α) := by
  intro x hx
  by_contra hnot
  have h0 : ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN) x = 0 := by
    rw [gpvEval_quantizePMF_apply, ite_eq_right (show x ∉ S from hnot), ENNReal.zero_div]
  exact ((PMF.mem_support_iff _ _).mp hx) h0

/-- Statistical closeness of `gpvQuantizePMF` to `p`: at most `S.card / N`. -/
theorem gpvCloseTo_quantizePMF {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) (hN : 0 < N) :
    CloseTo p (ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN))
      (ENNReal.ofReal ((S.card : ℝ) / (N : ℝ))) := by
  rw [closeTo_iff_tsum_tsub_le]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm (x : α) :
      p x - ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN) x ≤
        if x ∈ S then ENNReal.ofReal (1 / (N : ℝ)) else 0 := by
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, gpvEval_quantizePMF_apply, ite_eq_left hx]
      have hfl : (p x).toReal * N - 1 ≤ (gpvQuantWeight S p x₀ N x : ℝ) := by
        have h1 := Nat.lt_floor_add_one ((p x).toReal * N)
        have h2 : ⌊(p x).toReal * N⌋₊ ≤ gpvQuantWeight S p x₀ N x := Nat.le_add_right _ _
        cast_linarith
      have hdiv : (p x).toReal - (gpvQuantWeight S p x₀ N x : ℝ) / N ≤ 1 / N := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
        linarith
      have hqeq : (gpvQuantWeight S p x₀ N x : ℝ≥0∞) / (N : ℝ≥0∞) =
          ENNReal.ofReal ((gpvQuantWeight S p x₀ N x : ℝ) / N) := by
        rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), hqeq,
        ← ENNReal.ofReal_sub _ (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
      exact ENNReal.ofReal_le_ofReal hdiv
    · rw [ite_eq_right hx]
      have h0 : p x = 0 := (p.apply_eq_zero_iff x).mpr fun hsupp => hx (hp hsupp)
      simp [h0]
  calc ∑' x, (p x - ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN) x)
      ≤ ∑' x, (if x ∈ S then ENNReal.ofReal (1 / (N : ℝ)) else 0) := tsum_le_tsum hterm
    _ = ∑ x ∈ S, ENNReal.ofReal (1 / (N : ℝ)) := by
        rw [tsum_eq_sum (s := S) (fun x hx => ite_eq_right hx)]
        exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
    _ = ENNReal.ofReal ((S.card : ℝ) / (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]

/-- Trapdoor data for the concrete Micciancio–Peikert `GPVTrapdoor`: the left block `Abar` and
short matrix `R`. -/
abbrev GPVMPTrapdoorData (n mbar w : ℕ) :=
  Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)) × Matrix (Fin mbar) (Fin n × Fin w) ℤ

/-- Concrete `DualRegev.GPVTrapdoor` backed by `sampleMatrix`, `sampleTrapdoorMatrix`,
full-rank basis `gpvMPFullBasis`, rejection-truncated `gpvSamplePreBounded`, and `gpvQuantizePMF`
at precision `N > 0`. -/
def gpvMPTrapdoor (n mbar w η_R bound N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) :
    DualRegev.GPVTrapdoor n (mbar + n * w) w (GPVMPTrapdoorData n mbar w) where
  trapGen := do
    let Abar ← LWE.sampleMatrix n mbar w
    let R ← sampleTrapdoorMatrix mbar n w η_R
    return (gpvMPToDualRegevMatrix (untaggedMatrix w Abar R), (Abar, R))
  samplePre := fun ⟨Abar, R⟩ u =>
    let A := gpvMPToDualRegevMatrix (untaggedMatrix w Abar R)
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u
    if ht : ∀ i, (t i).natAbs ≤ bound then
      let T := gpvMPFullBasis Abar R (mul_one _) (mul_one _)
      let p := gpvSamplePreBounded T s hs t bound ht
      let S := gpvBoundedPreimageFinset A bound u
      have hu : castVector w t ᵥ* A = u :=
        gpvCastVector_mpInvertSyndrome_vecMul Abar R (mul_one _) u
      gpvQuantizePMF S p
        (fun e he => (gpvMem_boundedPreimageFinset_iff A bound u e).mpr
          (And.symm (gpvSamplePreBounded_support T s hs hu bound ht he)))
        t ((gpvMem_boundedPreimageFinset_iff A bound u t).mpr ⟨ht, hu⟩) N hN
    else
      pure t

/-- **Upgrading `DualRegev.GPVTrapdoor`**: whenever `max 1 (n * w * η_R) ≤ bound`, the concrete
quantized-Gaussian sampler `gpvMPTrapdoor` satisfies worst-case
`DualRegev.GPVTrapdoor.SamplesShortPreimages bound`. -/
theorem gpvMPTrapdoor_samplesShortPreimages (n mbar w η_R bound N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) (hbound : max 1 (n * w * η_R) ≤ bound) :
    (gpvMPTrapdoor n mbar w η_R bound N hN s hs).SamplesShortPreimages bound := by
  intro keys hkeys u e he
  supp_cases hkeys [gpvMPTrapdoor, LWE.eval_sampleMatrix, mem_support_sampleTrapdoorMatrix_iff] with
    ⟨Abar, R, hR, rfl⟩
  have ht : ∀ i, (gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u i).natAbs ≤
      bound := fun i => (gpvNatAbs_mpInvertSyndrome_le 1 R hR u i).trans hbound
  dsimp only [gpvMPTrapdoor] at he
  rw [dite_eq_left ht] at he
  have hmem := gpvSupport_quantizePMF_subset _ _ _ _ _ N hN he
  exact And.symm ((gpvMem_boundedPreimageFinset_iff _ bound u e).mp hmem)

/-- Closeness of `gpvMPTrapdoor.samplePre` to the exact coset discrete Gaussian
`gpvCosetGaussian`, decomposing into quantization error `(2 * bound + 1) ^ m / N`, truncation tail
error, and `SampleD` smoothing error. -/
theorem gpvMPTrapdoor_samplePre_closeTo_cosetGaussian (n mbar w η_R bound N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) (hbound : max 1 (n * w * η_R) ≤ bound)
    {A : Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))}
    {Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))}
    {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hkeys : (A, (Abar, R)) ∈
      (ProbComp.eval (gpvMPTrapdoor n mbar w η_R bound N hN s hs).trapGen).support)
    (u : Fin n → ZMod (2 ^ w)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin (mbar + n * w), ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ (gpvMPFullBasis Abar R (mul_one _) (mul_one _)).vecs i‖) :
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u
    let T := gpvMPFullBasis Abar R (mul_one _) (mul_one _)
    CloseTo (ProbComp.eval ((gpvMPTrapdoor n mbar w η_R bound N hN s hs).samplePre (Abar, R) u))
      (gpvCosetGaussian A s hs t)
      (ENNReal.ofReal (((2 * bound + 1 : ℕ) ^ (mbar + n * w) : ℝ) / (N : ℝ)) +
        (gpvSamplePre T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ +
        ENNReal.ofReal (((1 + ε) / (1 - ε)) ^ (mbar + n * w) - 1)) := by
  supp_cases hkeys [gpvMPTrapdoor, LWE.eval_sampleMatrix, mem_support_sampleTrapdoorMatrix_iff] with
    ⟨Abar', R', hR, hA, hAbar, hR_eq⟩
  subst hA
  subst hAbar
  subst hR_eq
  intro t T
  have ht : ∀ i, (gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u i).natAbs ≤
      bound := fun i => (gpvNatAbs_mpInvertSyndrome_le 1 R hR u i).trans hbound
  have hcard : ((gpvBoundedPreimageFinset
      (gpvMPToDualRegevMatrix (untaggedMatrix w Abar R)) bound u).card : ℝ) ≤
      ((2 * bound + 1 : ℕ) ^ (mbar + n * w) : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (gpvCard_boundedBoxFinset _ _)
  have hquant : CloseTo
      (ProbComp.eval ((gpvMPTrapdoor n mbar w η_R bound N hN s hs).samplePre (Abar, R) u))
      (gpvSamplePreBounded T s hs t bound ht)
      (ENNReal.ofReal (((2 * bound + 1 : ℕ) ^ (mbar + n * w) : ℝ) / (N : ℝ))) := by
    dsimp only [gpvMPTrapdoor]
    rw [dite_eq_left ht]
    refine (gpvCloseTo_quantizePMF _ _ _ _ _ N hN).symm.mono ?_
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg N))
  have hfilt := (gpvSamplePreBounded_closeTo_samplePre T s hs t bound ht).symm
  have hcos : CloseTo (gpvSamplePre T s hs t)
      (gpvCosetGaussian (gpvMPToDualRegevMatrix (untaggedMatrix w Abar R)) s hs t)
      (ENNReal.ofReal (((1 + ε) / (1 - ε)) ^ (mbar + n * w) - 1)) :=
    gpvSamplePre_closeTo_cosetGaussian T s hs ε hε0 hε1 hη t
  game_trans [gpvSamplePreBounded T s hs t bound ht, gpvSamplePre T s hs t]
    using [hquant, hfilt, hcos]

end BoundedAndTrapdoor

end Cslib.Crypto.LWE.Trapdoor
