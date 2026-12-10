/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation

import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Polynomial Noise Smudging (Flooding) over `Negacyclic ℤ d`

Formalizes 1-dimensional integer smudging (`intUniformPMF`) and `d`-dimensional negacyclic
polynomial noise smudging (`polyUniformPMF`) for threshold Ring-LWE decryption:

* `intUniformPMF B`: uniform distribution on `[-B, B] = Finset.Icc (-B : ℤ) B` (size `2 * B + 1`).
* `polyUniformPMF d B`: `d` independent draws from `intUniformPMF B` assembled into
  `Negacyclic ℤ d`.
* `intUniform_shift_closeTo`, `intUniform_shift_tvDist_le`, `intUniform_shift_dist_le`:
  shifting `intUniformPMF B` by any `δ : ℤ` incurs statistical distance `≤ |δ| / (2 * B + 1)`.
* `polySmudging_closeTo`, `polySmudging_sub_closeTo`, `polySmudging_dist_le`,
  `polySmudging_castPoly_dist_le`: shifting `polyUniformPMF d B_sm` by `± e` with `‖e‖_∞ ≤ B_e`
  incurs statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`.

## References

Background reference for noise smudging in threshold FHE (primary article PDF not locally
inspected for internal section or theorem locators):

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Uniform distribution on the symmetric integer interval `[-B, B] = Finset.Icc (-B : ℤ) B`
of cardinality `2 * B + 1`. -/
@[expose] noncomputable def intUniformPMF (B : ℕ) : PMF ℤ :=
  PMF.uniformOfFinset (Finset.Icc (-(B : ℤ)) B) (Finset.nonempty_Icc.mpr (by omega))

/-- Uniform distribution on the integer polynomial box `[-B, B]^d ⊆ Negacyclic ℤ d`, sampled as
`d` independent draws from `intUniformPMF B`. -/
@[expose] noncomputable def polyUniformPMF (d B : ℕ) : PMF (Negacyclic ℤ d) :=
  (PMF.iid (intUniformPMF B) d).map Negacyclic.ofCoeffs

private theorem card_intBox1D (B : ℕ) :
    (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
  rw [Int.card_Icc]
  omega

/-- Explicit pointwise probability mass of `intUniformPMF B`. -/
theorem intUniformPMF_apply (B : ℕ) (x : ℤ) :
    intUniformPMF B x =
      if x ∈ Finset.Icc (-(B : ℤ)) B then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [intUniformPMF, PMF.uniformOfFinset_apply, card_intBox1D]
  split_ifs <;> rfl

/-- Support characterization of `intUniformPMF B`: `x ∈ supp ↔ |x| ≤ B`. -/
theorem mem_support_intUniformPMF (B : ℕ) (x : ℤ) :
    x ∈ (intUniformPMF B).support ↔ |x| ≤ (B : ℤ) := by
  rw [intUniformPMF, PMF.mem_support_uniformOfFinset_iff, Finset.mem_Icc, abs_le]

/-- Support characterization of `polyUniformPMF d B`: `p ∈ supp ↔ ∀ i, |p.coeffs i| ≤ B`. -/
theorem mem_support_polyUniformPMF (d B : ℕ) (p : Negacyclic ℤ d) :
    p ∈ (polyUniformPMF d B).support ↔ ∀ i : Fin d, |p.coeffs i| ≤ (B : ℤ) := by
  simp only [polyUniformPMF, PMF.mem_support_map_iff, ← PMF.piFin_const,
    PMF.mem_support_piFin_iff, mem_support_intUniformPMF]
  refine ⟨?_, fun h => ⟨p.coeffs, h, rfl⟩⟩
  rintro ⟨v, hv, rfl⟩ i
  exact hv i

private theorem map_add_intUniformPMF_apply (B : ℕ) (δ x : ℤ) :
    ((intUniformPMF B).map (· + δ)) x = intUniformPMF B (x - δ) := by
  rw [PMF.map_apply, tsum_eq_single (x - δ)]
  · simp
  · intro y hy
    exact ite_eq_right fun h => hy (by omega)

private theorem card_filter_shift_le (B : ℕ) (δ : ℤ) :
    ((Finset.Icc (-(B : ℤ)) B).filter fun x => x - δ ∉ Finset.Icc (-(B : ℤ)) B).card ≤
      δ.natAbs := by
  rcases le_or_gt 0 δ with hδ | hδ
  · have hsub : (Finset.Icc (-(B : ℤ)) B).filter (fun x => x - δ ∉ Finset.Icc (-(B : ℤ)) B) ⊆
        Finset.Ico (-(B : ℤ)) (-(B : ℤ) + δ) := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and_or, not_le, Finset.mem_Ico] at hx ⊢
      omega
    exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ico]; omega)
  · have hsub : (Finset.Icc (-(B : ℤ)) B).filter (fun x => x - δ ∉ Finset.Icc (-(B : ℤ)) B) ⊆
        Finset.Ioc ((B : ℤ) + δ) (B : ℤ) := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and_or, not_le, Finset.mem_Ioc] at hx ⊢
      omega
    exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ioc]; omega)

/-- 1D integer smudging (`CloseTo`): shifting `intUniformPMF B` by `δ : ℤ` incurs statistical
distance at most `|δ| / (2 * B + 1)`. -/
theorem intUniform_shift_closeTo (B : ℕ) (δ : ℤ) :
    CloseTo (intUniformPMF B) ((intUniformPMF B).map (· + δ))
      (ENNReal.ofReal ((|δ| : ℝ) / (2 * (B : ℝ) + 1))) := by
  rw [closeTo_iff_tsum_tsub_le]
  let S : Finset ℤ := Finset.Icc (-(B : ℤ)) B
  let D : Finset ℤ := S.filter fun x => x - δ ∉ S
  have hpt (x : ℤ) :
      intUniformPMF B x - ((intUniformPMF B).map (· + δ)) x =
        if x ∈ D then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    rw [map_add_intUniformPMF_apply, intUniformPMF_apply, intUniformPMF_apply]
    change (if x ∈ S then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) -
        (if x - δ ∈ S then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      if x ∈ D then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0
    by_cases hx : x ∈ S <;> by_cases hxd : x - δ ∈ S <;>
      simp only [D, Finset.mem_filter, hx, hxd, and_self, and_true, and_false, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, tsub_self, tsub_zero, zero_tsub]
  have htsum :
      ∑' x : ℤ, (intUniformPMF B x - ((intUniformPMF B).map (· + δ)) x) =
        (D.card : ℝ≥0∞) * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp_rw [hpt]
    rw [tsum_eq_sum (s := D) (fun x hx => by simp [hx])]
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
  rw [htsum]
  have hcard : (D.card : ℝ≥0∞) ≤ (δ.natAbs : ℝ≥0∞) := Nat.cast_le.mpr (card_filter_shift_le B δ)
  have hle : (D.card : ℝ≥0∞) * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
      (δ.natAbs : ℝ≥0∞) * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
  refine hle.trans_eq ?_
  have hden : (0 : ℝ) < 2 * (B : ℝ) + 1 := by positivity
  rw [ENNReal.ofReal_div_of_pos hden, div_eq_mul_inv]
  congr 1
  · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]
  · rw [← ENNReal.ofReal_natCast (2 * B + 1)]
    push_cast
    rfl

/-- 1D integer smudging (total variation): half the Mathlib `tvDist` between `intUniformPMF B`
and its shift by `δ` is at most `|δ| / (2 * B + 1)`. -/
theorem intUniform_shift_tvDist_le (B : ℕ) (δ : ℤ) :
    MeasureTheory.tvDist (intUniformPMF B).toMeasure
        ((intUniformPMF B).map (· + δ)).toMeasure / 2 ≤
      (|δ| : ℝ) / (2 * (B : ℝ) + 1) := by
  have hnn : (0 : ℝ) ≤ (|δ| : ℝ) / (2 * (B : ℝ) + 1) := by positivity
  have h := (closeTo_ofReal_iff_tvDist_le hnn).mp (intUniform_shift_closeTo B δ)
  linarith

/-- 1D integer smudging (`dist` on any finite postprocessing): pushing `intUniformPMF B` and
its `δ`-shift through any map into a `Fintype` incurs statistical distance `≤ |δ| / (2 * B + 1)`. -/
theorem intUniform_shift_dist_le {β : Type*} [Fintype β] (B : ℕ) (δ : ℤ) (f : ℤ → β) :
    dist ((intUniformPMF B).map f) (((intUniformPMF B).map (· + δ)).map f) ≤
      (|δ| : ℝ) / (2 * (B : ℝ) + 1) :=
  (closeTo_ofReal_iff_dist_le (by positivity)).mp ((intUniform_shift_closeTo B δ).map f)

/-- Polynomial smudging (`CloseTo`): for any `e : Negacyclic ℤ d` with `‖e‖_∞ ≤ B_e`,
shifting `polyUniformPMF d B_sm` by `+ e` incurs statistical distance at most
`(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem polySmudging_closeTo {d B_e B_sm : ℕ} (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    CloseTo (polyUniformPMF d B_sm) ((polyUniformPMF d B_sm).map (· + e))
      (ENNReal.ofReal (((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1))) := by
  have hcoord : ∀ j : Fin d,
      CloseTo (intUniformPMF B_sm) ((intUniformPMF B_sm).map (· + e.coeffs j))
        (ENNReal.ofReal ((B_e : ℝ) / (2 * (B_sm : ℝ) + 1))) := fun j =>
    (intUniform_shift_closeTo B_sm (e.coeffs j)).mono <|
      ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_right
        (by exact_mod_cast he j) (by positivity)
  have hmap := (CloseTo.piFin hcoord).map Negacyclic.ofCoeffs
  have hlhs : (PMF.piFin fun _ : Fin d => intUniformPMF B_sm).map Negacyclic.ofCoeffs =
      polyUniformPMF d B_sm := by
    rw [PMF.piFin_const]
    rfl
  have hrhs :
      (PMF.piFin fun j : Fin d => (intUniformPMF B_sm).map (· + e.coeffs j)).map
          Negacyclic.ofCoeffs =
        (polyUniformPMF d B_sm).map (· + e) := by
    rw [PMF.piFin_map, PMF.map_comp, polyUniformPMF, PMF.map_comp, PMF.piFin_const]
    congr 1
  rw [hlhs, hrhs] at hmap
  refine hmap.mono (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), mul_div_assoc]

/-- Polynomial smudging with subtraction (`CloseTo`): shifting `polyUniformPMF d B_sm` by `- e`
has the same statistical distance bound `(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem polySmudging_sub_closeTo {d B_e B_sm : ℕ} (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    CloseTo (polyUniformPMF d B_sm) ((polyUniformPMF d B_sm).map (· - e))
      (ENNReal.ofReal (((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1))) := by
  have hneg : ∀ i : Fin d, |(-e).coeffs i| ≤ (B_e : ℤ) := fun i => by
    simpa [Negacyclic.coeffs_neg, abs_neg] using he i
  have hsub : (fun x : Negacyclic ℤ d => x - e) = (fun x => x + (-e)) :=
    funext fun x => sub_eq_add_neg x e
  rw [hsub]
  exact polySmudging_closeTo (-e) hneg

/-- Polynomial smudging (`dist` on any finite postprocessing): pushing `polyUniformPMF d B_sm`
and its `e`-shift through any map `f : Negacyclic ℤ d → β` into a `Fintype` satisfies
`dist ≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem polySmudging_dist_le {β : Type*} [Fintype β] {d B_e B_sm : ℕ} (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) (f : Negacyclic ℤ d → β) :
    dist ((polyUniformPMF d B_sm).map f) (((polyUniformPMF d B_sm).map (· + e)).map f) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  (closeTo_ofReal_iff_dist_le (by positivity)).mp ((polySmudging_closeTo e he).map f)

/-- Modular polynomial smudging: pushing `polyUniformPMF d B_sm` and its `e`-shift modulo `q`
via `castPoly` incurs statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem polySmudging_castPoly_dist_le {d q B_e B_sm : ℕ} [NeZero q] (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    dist ((polyUniformPMF d B_sm).map (castPoly (q := q)))
        (((polyUniformPMF d B_sm).map (· + e)).map (castPoly (q := q))) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  polySmudging_dist_le e he (castPoly (q := q))

end Cslib.Crypto.RLWE.ThresholdFHE
