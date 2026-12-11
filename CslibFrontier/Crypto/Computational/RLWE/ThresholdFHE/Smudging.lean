/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.StatisticalDistance.BoxSmudging

import CslibFrontier.Probability.PMF.Pointwise
import Mathlib.Tactic.Positivity

/-!
# Polynomial Noise Smudging (Flooding) over `Negacyclic ℤ d`

Formalizes `d`-dimensional negacyclic polynomial noise smudging (`polyUniformPMF`) as a thin
wrapper over the shared uniform box sampler `Cslib.Probability.sampleBox`:

* `polyUniformPMF d B`: `(ProbComp.eval (sampleBox (Fin d) B)).map Negacyclic.ofCoeffs`.
* `polyUniformPMF_apply`, `polyUniformPMF_eq_iid`, `mem_support_polyUniformPMF`: coefficientwise
  i.i.d. uniform distribution on `[-B, B]` and support characterization `∀ i, |p.coeffs i| ≤ B`.
* `polySmudging_closeTo`, `polySmudging_sub_closeTo`: shifting `polyUniformPMF d B_sm` by `± e`
  with `‖e‖_∞ ≤ B_e` incurs statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`.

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

/-- Uniform distribution on the integer polynomial box `[-B, B]^d ⊆ Negacyclic ℤ d`, wrapping
`Cslib.Probability.sampleBox (Fin d) B`. -/
@[expose] noncomputable def polyUniformPMF (d B : ℕ) : PMF (Negacyclic ℤ d) :=
  (ProbComp.eval (sampleBox (Fin d) B)).map Negacyclic.ofCoeffs

/-- Explicit pointwise probability mass of `polyUniformPMF d B`: uniform over `[-B, B]^d`. -/
theorem polyUniformPMF_apply (d B : ℕ) (p : Negacyclic ℤ d) :
    polyUniformPMF d B p =
      if ∀ i : Fin d, |p.coeffs i| ≤ (B : ℤ) then (((2 * B + 1 : ℕ) ^ d : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [polyUniformPMF, PMF.map_apply_eq_of_unique _ (a₀ := p.coeffs) rfl
      (fun _ _ h => congrArg Negacyclic.coeffs h),
    eval_sampleBox_apply, Fintype.card_fin]
  split_ifs <;> rfl

/-- Pushing `polyUniformPMF d B` to coefficient vectors equals `d` independent draws of the
1-dimensional uniform `[-B, B]` distribution `(ProbComp.eval (sampleBox Unit B)).map (· ())`. -/
theorem polyUniformPMF_eq_iid (d B : ℕ) :
    (polyUniformPMF d B).map Negacyclic.coeffs =
      PMF.iid ((ProbComp.eval (sampleBox Unit B)).map (· ())) d := by
  ext v
  rw [PMF.map_apply_eq_of_unique _ (a₀ := Negacyclic.ofCoeffs v) rfl
      (fun _ _ h => congrArg Negacyclic.ofCoeffs h),
    polyUniformPMF_apply, PMF.iid_apply]
  by_cases hv : ∀ i : Fin d, |v i| ≤ (B : ℤ)
  · have h1 : ∀ i : Fin d,
        ((ProbComp.eval (sampleBox Unit B)).map (· ())) (v i) =
          ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun i => by
      rw [PMF.map_apply_eq_of_unique _ (a₀ := fun _ => v i) rfl
          (fun f _ hf => funext fun _ => hf),
        eval_sampleBox_apply]
      simp [hv i]
    simp only [hv, forall_true_iff, ↓reduceIte, h1, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.inv_pow, Nat.cast_pow]
  · simp only [hv, ↓reduceIte]
    obtain ⟨i, hi⟩ := not_forall.mp hv
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    rw [PMF.map_apply_eq_of_unique _ (a₀ := fun _ => v i) rfl
        (fun f _ hf => funext fun _ => hf),
      eval_sampleBox_apply]
    simp [hi]

/-- Support characterization of `polyUniformPMF d B`: `p ∈ supp ↔ ∀ i, |p.coeffs i| ≤ B`. -/
theorem mem_support_polyUniformPMF (d B : ℕ) (p : Negacyclic ℤ d) :
    p ∈ (polyUniformPMF d B).support ↔ ∀ i : Fin d, |p.coeffs i| ≤ (B : ℤ) := by
  rw [_root_.PMF.mem_support_iff, polyUniformPMF_apply]
  split_ifs with hp
  · exact iff_of_true (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hp
  · simp [hp]

/-- Polynomial smudging (`CloseTo`): for any `e : Negacyclic ℤ d` with `‖e‖_∞ ≤ B_e`,
shifting `polyUniformPMF d B_sm` by `+ e` incurs statistical distance at most
`(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem polySmudging_closeTo {d B_e B_sm : ℕ} (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    CloseTo (polyUniformPMF d B_sm) ((polyUniformPMF d B_sm).map (· + e))
      (ENNReal.ofReal (((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1))) := by
  have h := (smudging_closeTo B_sm e.coeffs (T := B_e) fun i => by
      have := abs_le.mp (he i)
      omega).symm.map
    Negacyclic.ofCoeffs
  have hrhs : ((ProbComp.eval (sampleBox (Fin d) B_sm)).map (· + e.coeffs)).map
      Negacyclic.ofCoeffs = (polyUniformPMF d B_sm).map (· + e) := by
    rw [polyUniformPMF, _root_.PMF.map_comp, _root_.PMF.map_comp]
    rfl
  rw [hrhs] at h
  refine h.mono (le_of_eq ?_)
  rw [Fintype.card_fin, ENNReal.coe_div (by positivity), ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  · rw [ENNReal.coe_natCast, ← Nat.cast_mul, ENNReal.ofReal_natCast]
  · rw [show (2 * (B_sm : ℝ≥0) + 1 : ℝ≥0) = ((2 * B_sm + 1 : ℕ) : ℝ≥0) by push_cast; rfl,
      show (2 * (B_sm : ℝ) + 1 : ℝ) = ((2 * B_sm + 1 : ℕ) : ℝ) by push_cast; rfl,
      ENNReal.coe_natCast, ENNReal.ofReal_natCast]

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

end Cslib.Crypto.RLWE.ThresholdFHE
