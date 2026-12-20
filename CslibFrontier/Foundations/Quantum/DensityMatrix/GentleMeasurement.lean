/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Normalize
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Tactic.SumRing

/-!
# Gentle Measurement Lemma and Quantum Union Bound

This module establishes the finite-dimensional trace-distance disturbance bounds for gentle
quantum measurements and sequential quantum hypothesis testing:

1. **Exact rank-2 trace-norm identity (`traceNorm_pureState_sub_pureState`):** for any two
   vectors `u, v : EuclideanSpace ℂ ι` (not necessarily unit),
   `‖|u⟩⟨u| - |v⟩⟨v|‖₁ = √((‖u‖² + ‖v‖²)² - 4 |⟨u, v⟩|²)`.
2. **Gentle Measurement Lemma (`traceNorm_sub_sqrt_mul_sqrt_le`,
   `traceDistance_postMeasurement_le`):** sharpening Winter's original `√(8ε)` (`2√(2ε)`) bound
   [Winter1999], the unnormalized bound `‖ρ - S ρ S‖₁ ≤ 2 √ε` (`S = √Λ`, [OgawaNagaoka2007]) holds
   for any density matrix `ρ` and POVM effect `0 ≤ Λ ≤ 1` with `Re Tr(Λ ρ) ≥ 1 - ε`, and whenever
   `Re Tr(Λ ρ) > 0`, the normalized post-measurement density matrix
   `ρ' = normalizeDensity (S ρ S)` satisfies `traceDistance ρ ρ' ≤ √ε` (`‖ρ - ρ'‖₁ ≤ 2 √ε`),
   refining both [Winter1999] and [OgawaNagaoka2007]. The normalized bound `√ε` is attained with
   exact equality on a single qubit (`ρ = |0⟩⟨0|`, `Λ = |+⟩⟨+|`, `ε = 1 / 2`), whereas the
   unnormalized constant `2 √ε` is asymptotically sharp as `ε → 0⁺` (for a pure qubit state and
   rank-1 projector of overlap `1 - ε`, `‖ρ - Λ ρ Λ‖₁ = √(4ε - 3ε²) < 2 √ε` for all `ε > 0`, with
   ratio `→ 1`).
3. **Quadratically sharp general-POVM and projective Quantum Union Bounds
   (`quantumUnionBound_sqrt_le`, `quantumUnionBound_le`, `quantumUnionBound_projector_le`):**
   strengthening [Aaronson2006] (where the naive iterative gentle-measurement union bound scales
   linearly in `√εᵢ`) and generalizing Gao's projective bound [Gao2015] to arbitrary POVM effects
   `0 ≤ Λ ≤ 1` via `CFC.sqrt`, for any density matrix `ρ` and any list `Λs` of POVM effects (not
   necessarily commuting or projective), setting `M = (Λs.map CFC.sqrt).prod` (right-to-left
   `List.prod` composition: the last element acts first and the head acts last, while the failure
   sum on the right-hand side is permutation-invariant),
   `1 - Re Tr(M ρ Mᴴ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - √Λ) ρ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ)`.
   For orthogonal projectors `P` (`Pᴴ = P`, `P * P = P`), `√P = P`, recovering [Gao2015]:
   `1 - Re Tr(Ps.prod * ρ * Ps.prodᴴ) ≤ 4 ∑_{P ∈ Ps} Re Tr((1 - P) ρ)`. The proof proceeds via
   a pure-vector telescoping identity that simultaneously controls post-measurement vector drift
   (`norm_sub_prod_sqrt_mulVec_sq_add_half_le`).

4. **Sequential Gentle Measurement Composition and Post-Selection (`postMeasureSeq`,
   `seqAcceptProb`, `traceDistance_postMeasureSeq_le_sum`,
   `traceDistance_postMeasureSeq_le_of_initial`, `postSelectSeq_rounds_le`):**
   extending the single-step Gentle Measurement Lemma to sequential left-to-right two-outcome
   measurements `postMeasureSeq`:
   - adaptive cumulative drift `traceDistance ρ (postMeasureSeq Λs ρ) ≤ ∑ t, √(ε t)`
     (and `≤ ∑ t, 2 √(1 - Re Tr(Λ_t ρ_t))`, [Aaronson2006], [Aaronson2018]);
   - non-adaptive Quantum Union Bound acceptance and trace-distance disturbance
     `1 - 2 M √ε ≤ 1 - 4 M ε ≤ seqAcceptProb Λs ρ` and
     `traceDistance ρ (postMeasureSeq Λs ρ) ≤ (√2 + 2) √S ≤ 4 √(M ε)` ([Aaronson2018],
     Lemma 12, p. 13);
   - maximally-mixed post-selection lower bound and iteration cap `T ≤ log(2 |ι|) / η`
     ([Aaronson2018], §5, pp. 17–18).

## Scope

This module covers finite-dimensional gentle measurement disturbance bounds, sequential gentle
composition, and quantum union / post-selection bounds for general POVM effects and orthogonal
projectors. Infinite-dimensional von Neumann algebras and adaptive binary-search tomography
algorithms live downstream.

## Main results

* `Cslib.Quantum.traceNorm_pureState_sub_pureState`: exact trace norm of `|u⟩⟨u| - |v⟩⟨v|`.
* `Cslib.Quantum.traceNorm_sub_sqrt_mul_sqrt_le`: unnormalized Gentle Measurement Lemma
  (`≤ 2 √ε`, asymptotically sharp as `ε → 0⁺`).
* `Cslib.Quantum.isDensityMatrix_postMeasurement`: normalized post-measurement state is a
  density matrix whenever `0 < Re Tr(Λ ρ)`.
* `Cslib.Quantum.traceDistance_postMeasurement_le`: normalized sharp Gentle Measurement Lemma
  (`traceDistance ≤ √ε`, attained on a single qubit).
* `Cslib.Quantum.norm_sub_prod_sqrt_mulVec_sq_add_half_le`: simultaneous pure-vector drift and
  failure-probability telescoping bound.
* `Cslib.Quantum.quantumUnionBound_sqrt_le`, `Cslib.Quantum.quantumUnionBound_le`,
  `Cslib.Quantum.quantumUnionBound_projector_le`: Gao's quadratically sharp Quantum Union Bound
  for general POVMs and orthogonal projectors.
* `Cslib.Quantum.postMeasureStep`, `Cslib.Quantum.seqKraus`, `Cslib.Quantum.postMeasureSeq`,
  `Cslib.Quantum.seqAcceptProb`: sequential two-outcome POVM post-measurement state and joint
  acceptance probability.
* `Cslib.Quantum.traceDistance_postMeasureSeq_le_sum`,
  `Cslib.Quantum.traceDistance_postMeasureSeq_le_sum_two_sqrt`: adaptive sequential gentle
  composition bounds.
* `Cslib.Quantum.seqAcceptProb_ge_one_sub_two_mul_sqrt`,
  `Cslib.Quantum.traceDistance_postMeasureSeq_le_of_initial`,
  `Cslib.Quantum.traceDistance_postMeasureSeq_le_of_gentleThreshold`: Aaronson (2018) Lemma 12
  sequential acceptance and trace-distance disturbance bounds.
* `Cslib.Quantum.seqAcceptProb_invCard_smul_one_ge`, `Cslib.Quantum.postSelectSeq_rounds_le`:
  post-selection maximally-mixed lower bound and iteration cap.

## References

* [S. Aaronson, *QMA/qpoly Is Contained in PSPACE/poly: De-Merlinizing Quantum
  Protocols*][Aaronson2006].
* [S. Aaronson, *Shadow Tomography of Quantum States*][Aaronson2018].
* [J. Gao, *Quantum Union Bounds for Sequential Projective Measurements*][Gao2015].
* [T. Ogawa, H. Nagaoka, *Making Good Codes for Classical--Quantum Channel Coding via Quantum
  Hypothesis Testing*][OgawaNagaoka2007].
* [A. Winter, *Coding Theorem and Strong Converse for Quantum Channels*][Winter1999].
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped MatrixOrder ComplexOrder

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Helper lemmas for Hermitian spectral calculus and `CFC.sqrt` -/

private theorem trace_eq_sum_eigenvalues_re {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H.trace.re = ∑ i : ι, hH.eigenvalues i := by
  simpa [Complex.re_sum] using congrArg Complex.re hH.trace_eq_sum_eigenvalues

private theorem traceNorm_pureState (u : EuclideanSpace ℂ ι) :
    (pureState u).traceNorm = ‖u‖ ^ 2 := by
  rw [(posSemidef_pureState u).traceNorm_eq_trace_re, trace_pureState]
  norm_cast

private theorem posSemidef_one_sub_sqrt {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    (1 - CFC.sqrt Λ).PosSemidef := by
  rw [← Matrix.le_iff, CFC.sqrt_eq_real_sqrt Λ hΛ.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero),
    ← cfc_const_one ℝ Λ (ha := hΛ.isHermitian.isSelfAdjoint)]
  refine hΛ.isHermitian.cfc_le_cfc_iff.mpr fun i => ?_
  have hle : hΛ.isHermitian.eigenvalues i ≤ 1 :=
    hΛ.isHermitian.le_smul_one_iff_eigenvalues_le.mp
      (by simpa [one_smul, Matrix.le_iff] using hΛ1) i
  exact (Real.sqrt_le_sqrt hle).trans_eq Real.sqrt_one

private theorem posSemidef_sqrt_sub_self {Λ : Matrix ι ι ℂ}
    (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    (CFC.sqrt Λ - Λ).PosSemidef := by
  rw [← Matrix.le_iff, CFC.sqrt_eq_real_sqrt Λ hΛ.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
  conv_lhs => rw [← cfc_id ℝ Λ (ha := hΛ.isHermitian.isSelfAdjoint)]
  refine hΛ.isHermitian.cfc_le_cfc_iff.mpr fun i => ?_
  have hnn := hΛ.eigenvalues_nonneg i
  have hle : hΛ.isHermitian.eigenvalues i ≤ 1 :=
    hΛ.isHermitian.le_smul_one_iff_eigenvalues_le.mp
      (by simpa [one_smul, Matrix.le_iff] using hΛ1) i
  conv_lhs => rw [id, ← Real.sqrt_mul_self hnn]
  exact Real.sqrt_le_sqrt (by nlinarith)

private theorem sqrt_four_mul (x : ℝ) : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-! ### Section 1: Exact rank-2 trace-norm identity -/

private theorem traceNorm_two_by_two_rank2 (r w : ℝ) (α : ℂ) :
    let a00 : ℂ := ((r ^ 2 - ‖α‖ ^ 2 : ℝ) : ℂ)
    let a01 : ℂ := -(α * (w : ℂ))
    let a10 : ℂ := -(star α * (w : ℂ))
    let a11 : ℂ := -((w ^ 2 : ℝ) : ℂ)
    (!![a00, a01; a10, a11] : Matrix (Fin 2) (Fin 2) ℂ).traceNorm =
      Real.sqrt ((r ^ 2 + (‖α‖ ^ 2 + w ^ 2)) ^ 2 - 4 * (r ^ 2 * ‖α‖ ^ 2)) := by
  intro a00 a01 a10 a11
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![a00, a01; a10, a11]
  have hA_herm : A.IsHermitian := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [A, a00, a01, a10, a11]
  rw [hA_herm.traceNorm_eq_sum_abs_eigenvalues, Fin.sum_univ_two]
  set l0 : ℝ := hA_herm.eigenvalues 0
  set l1 : ℝ := hA_herm.eigenvalues 1
  have hsum : l0 + l1 = r ^ 2 - (‖α‖ ^ 2 + w ^ 2) := by
    have htr := trace_eq_sum_eigenvalues_re hA_herm
    rw [Fin.sum_univ_two] at htr
    rw [← htr, show A.trace = a00 + a11 by simp [A, Matrix.trace, Fin.sum_univ_two]]
    simp only [a00, a11, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    ring
  have hsq : l0 ^ 2 + l1 ^ 2 = (r ^ 2 - ‖α‖ ^ 2) ^ 2 + 2 * ‖α‖ ^ 2 * w ^ 2 + w ^ 4 := by
    have htr2 : (A * A).trace.re = ∑ i, hA_herm.eigenvalues i ^ 2 :=
      hA_herm.re_trace_mul_self_eq_sum_eigenvalues_sq
    rw [Fin.sum_univ_two] at htr2
    rw [← htr2, show (A * A).trace = a00 * a00 + a01 * a10 + (a10 * a01 + a11 * a11) by
      simp [A, Matrix.trace, Fin.sum_univ_two]]
    have hα_re : (α * star α).re = ‖α‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h01 : (a01 * a10).re = ‖α‖ ^ 2 * w ^ 2 := by
      have : a01 * a10 = (α * star α) * ((w ^ 2 : ℝ) : ℂ) := by
        simp only [a01, a10]; push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hα_re]
    have h00 : (a00 * a00).re = (r ^ 2 - ‖α‖ ^ 2) ^ 2 := by
      simp only [a00, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    have h11 : (a11 * a11).re = w ^ 4 := by
      simp only [a11, neg_mul_neg, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    simp only [Complex.add_re, h00, h01, mul_comm a10 a01, h11]
    ring
  have hprod_le : l0 * l1 ≤ 0 := by nlinarith [hsum, hsq, sq_nonneg r, sq_nonneg w]
  have habs_sq : (|l0| + |l1|) ^ 2 = (r ^ 2 + (‖α‖ ^ 2 + w ^ 2)) ^ 2 - 4 * (r ^ 2 * ‖α‖ ^ 2) := by
    have hprod_abs : |l0| * |l1| = -(l0 * l1) := by rw [← abs_mul, abs_of_nonpos hprod_le]
    calc (|l0| + |l1|) ^ 2 = l0 ^ 2 + l1 ^ 2 - 2 * (l0 * l1) := by
          rw [add_sq, sq_abs, sq_abs, mul_assoc, hprod_abs]; ring
      _ = 2 * (l0 ^ 2 + l1 ^ 2) - (l0 + l1) ^ 2 := by ring
      _ = (r ^ 2 + (‖α‖ ^ 2 + w ^ 2)) ^ 2 - 4 * (r ^ 2 * ‖α‖ ^ 2) := by rw [hsq, hsum]; ring
  rw [← habs_sq, Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))]

omit [DecidableEq ι] in
private theorem isometry_orthonormal_pair {e₀ e₁ : EuclideanSpace ℂ ι}
    (h0 : ‖e₀‖ = 1) (h1 : ‖e₁‖ = 1) (h01 : inner ℂ e₀ e₁ = 0) :
    let V : Matrix ι (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then e₀.ofLp i else e₁.ofLp i
    Vᴴ * V = 1 := by
  intro V
  have hdot : ∀ x y : EuclideanSpace ℂ ι,
      ∑ i : ι, starRingEnd ℂ (x.ofLp i) * y.ofLp i = inner ℂ x y := fun x y => by
    have h := EuclideanSpace.inner_eq_star_dotProduct x y
    simpa [dotProduct, mul_comm] using h.symm
  ext a b
  rw [Matrix.mul_apply]
  fin_cases a <;> fin_cases b
  · simp [V, conjTranspose_apply, hdot, inner_self_eq_norm_sq_to_K, h0]
  · simpa [V, conjTranspose_apply, hdot] using h01
  · have h10 : inner ℂ e₁ e₀ = 0 := by rw [← inner_conj_symm, h01, map_zero]
    simpa [V, conjTranspose_apply, hdot] using h10
  · simp [V, conjTranspose_apply, hdot, inner_self_eq_norm_sq_to_K, h1]

omit [Fintype ι] [DecidableEq ι] in
private theorem pureState_sub_eq_isometry_conj {u v e₀ e₁ : EuclideanSpace ℂ ι} {r w : ℝ} {α : ℂ}
    (hu : u = (r : ℂ) • e₀) (hv : v = α • e₀ + (w : ℂ) • e₁) :
    let V : Matrix ι (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then e₀.ofLp i else e₁.ofLp i
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      !![((r ^ 2 - ‖α‖ ^ 2 : ℝ) : ℂ), -(α * (w : ℂ));
         -(star α * (w : ℂ)), -((w ^ 2 : ℝ) : ℂ)]
    pureState u - pureState v = V * A * Vᴴ := by
  intro V A
  ext i j
  rw [Matrix.sub_apply, pureState_apply, pureState_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, V, A, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hui : u.ofLp i = (r : ℂ) * e₀.ofLp i := by simpa using congrArg (·.ofLp i) hu
  have huj : u.ofLp j = (r : ℂ) * e₀.ofLp j := by simpa using congrArg (·.ofLp j) hu
  have hvi : v.ofLp i = α * e₀.ofLp i + (w : ℂ) * e₁.ofLp i := by
    simpa using congrArg (·.ofLp i) hv
  have hvj : v.ofLp j = α * e₀.ofLp j + (w : ℂ) * e₁.ofLp j := by
    simpa using congrArg (·.ofLp j) hv
  have hαmul : α * starRingEnd ℂ α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hui, huj, hvi, hvj]
  simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast at hαmul ⊢
  linear_combination -(e₀.ofLp i * starRingEnd ℂ (e₀.ofLp j)) * hαmul

private theorem traceNorm_pureState_sub_collinear {u v e₀ : EuclideanSpace ℂ ι} {α : ℂ}
    (he₀ : ‖e₀‖ = 1) (hu : u = ((‖u‖ : ℝ) : ℂ) • e₀) (hv : v = α • e₀)
    (hα_norm : ‖u‖ * ‖α‖ = ‖inner ℂ u v‖) (hnorm_v : ‖v‖ ^ 2 = ‖α‖ ^ 2) :
    (pureState u - pureState v).traceNorm =
      Real.sqrt ((‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 - 4 * ‖inner ℂ u v‖ ^ 2) := by
  have hpu : pureState u = ((‖u‖ ^ 2 : ℝ) : ℂ) • pureState e₀ := by
    conv_lhs => rw [hu]
    rw [pureState_smul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [Complex.norm_real]
  have hpv : pureState v = ((‖v‖ ^ 2 : ℝ) : ℂ) • pureState e₀ := by
    conv_lhs => rw [hv]
    rw [pureState_smul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_v]
  have hdiff : pureState u - pureState v = ((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) • pureState e₀ := by
    rw [hpu, hpv, ← sub_smul]; push_cast; rfl
  rw [hdiff, traceNorm_smul, traceNorm_pureState e₀, he₀, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  congr 1
  have h4 : ‖inner ℂ u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by rw [← hα_norm, mul_pow, hnorm_v]
  rw [h4]; ring

/-- Exact trace norm of the difference of two (not necessarily normalized) rank-1 operators
`|u⟩⟨u| - |v⟩⟨v|`:
`‖|u⟩⟨u| - |v⟩⟨v|‖₁ = √((‖u‖² + ‖v‖²)² - 4 |⟨u, v⟩|²)`. -/
theorem traceNorm_pureState_sub_pureState (u v : EuclideanSpace ℂ ι) :
    (pureState u - pureState v).traceNorm =
      Real.sqrt ((‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 - 4 * ‖inner ℂ u v‖ ^ 2) := by
  by_cases hu : u = 0
  · subst hu
    have h0 : pureState (0 : EuclideanSpace ℂ ι) = 0 := by ext i j; simp [pureState_apply]
    rw [h0, zero_sub, traceNorm_neg, traceNorm_pureState v]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      inner_zero_left, mul_zero, sub_zero, Real.sqrt_sq (sq_nonneg _)]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e₀ : EuclideanSpace ℂ ι := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ (ne_of_gt hu_pos)]
  have hu_eq : u = ((‖u‖ : ℝ) : ℂ) • e₀ := by
    simp only [e₀, smul_smul]
    rw [show ((‖u‖ : ℝ) : ℂ) * ((‖u‖⁻¹ : ℝ) : ℂ) = 1 from by
      exact_mod_cast mul_inv_cancel₀ (ne_of_gt hu_pos), one_smul]
  let α : ℂ := inner ℂ e₀ v
  have hα_norm : ‖u‖ * ‖α‖ = ‖inner ℂ u v‖ := by
    have hinner : inner ℂ u v = ((‖u‖ : ℝ) : ℂ) * α := by
      conv_lhs => rw [hu_eq]; rw [inner_smul_left]; simp [α]
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u)]
  let w : EuclideanSpace ℂ ι := v - α • e₀
  have hw_perp : inner ℂ e₀ w = 0 := by
    simp only [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₀_norm]; simp [α]
  have hpyth : ‖v‖ ^ 2 = ‖α‖ ^ 2 + ‖w‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (α • e₀) w
    rw [show α • e₀ + w = v by simp [w], inner_smul_left, hw_perp, mul_zero, RCLike.zero_re,
      norm_smul, he₀_norm, mul_one] at h
    linarith
  by_cases hw : w = 0
  · exact traceNorm_pureState_sub_collinear he₀_norm hu_eq (sub_eq_zero.mp hw) hα_norm
      (by rw [hpyth, hw, norm_zero]; ring)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let e₁ : EuclideanSpace ℂ ι := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, norm_smul, inv_mul_cancel₀ (ne_of_gt hw_pos)]
  have he01 : inner ℂ e₀ e₁ = 0 := by dsimp only [e₁]; rw [inner_smul_right, hw_perp, mul_zero]
  have hv_eq : v = α • e₀ + ((‖w‖ : ℝ) : ℂ) • e₁ := by
    have hw_eq : w = ((‖w‖ : ℝ) : ℂ) • e₁ := by
      simp only [e₁, smul_smul]
      rw [show ((‖w‖ : ℝ) : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) = 1 from by
        exact_mod_cast mul_inv_cancel₀ (ne_of_gt hw_pos), one_smul]
    simp [w, ← hw_eq]
  rw [pureState_sub_eq_isometry_conj hu_eq hv_eq,
    traceNorm_isometry_conj (isometry_orthonormal_pair he₀_norm he₁_norm he01),
    traceNorm_two_by_two_rank2 ‖u‖ ‖w‖ α, ← hpyth, ← mul_pow, hα_norm]

/-! ### Section 2: Winter / Ogawa–Nagaoka Gentle Measurement Lemma -/

private noncomputable def canonicalPurification (A : Matrix ι ι ℂ) :
    EuclideanSpace ℂ (ι × ι) :=
  WithLp.toLp 2 (fun p : ι × ι => A p.1 p.2)

omit [DecidableEq ι] in
private theorem partialTraceRight_canonicalPurification (A : Matrix ι ι ℂ) :
    partialTraceRight (pureState (canonicalPurification A)) = A * Aᴴ :=
  partialTraceRight_pureState_eq_coefficients (canonicalPurification A)

omit [DecidableEq ι] in
private theorem inner_canonicalPurification (A B : Matrix ι ι ℂ) :
    inner ℂ (canonicalPurification A) (canonicalPurification B) = (Aᴴ * B).trace :=
  inner_eq_trace_coefficients (canonicalPurification A) (canonicalPurification B)

omit [DecidableEq ι] in
private theorem norm_sq_canonicalPurification (A : Matrix ι ι ℂ) :
    ‖canonicalPurification A‖ ^ 2 = (Aᴴ * A).trace.re := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) (canonicalPurification A)
  simpa only [RCLike.re_to_complex, inner_canonicalPurification] using h

private theorem gentle_purification_identities {ρ Λ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    let Φ := canonicalPurification (CFC.sqrt ρ)
    let Ψ := canonicalPurification (CFC.sqrt Λ * CFC.sqrt ρ)
    partialTraceRight (pureState Φ) = ρ ∧
      partialTraceRight (pureState Ψ) = CFC.sqrt Λ * ρ * CFC.sqrt Λ ∧
      ‖Φ‖ ^ 2 = 1 ∧
      ‖Ψ‖ ^ 2 = (Λ * ρ).trace.re ∧
      inner ℂ Φ Ψ = (CFC.sqrt Λ * ρ).trace ∧
      (Λ * ρ).trace.re ≤ (CFC.sqrt Λ * ρ).trace.re := by
  let R := CFC.sqrt ρ
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hR_herm : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  let S := CFC.sqrt Λ
  have hSS : S * S = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian.eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [partialTraceRight_canonicalPurification, hR_herm, hRR]
  · rw [partialTraceRight_canonicalPurification, conjTranspose_mul, hR_herm, hS_herm,
      Matrix.mul_assoc, ← Matrix.mul_assoc R R S, hRR, ← Matrix.mul_assoc]
  · rw [norm_sq_canonicalPurification, hR_herm, hRR, hρ.trace_eq_one, Complex.one_re]
  · rw [norm_sq_canonicalPurification, conjTranspose_mul, hR_herm, hS_herm]
    have htr : (R * S * (S * R)).trace = (Λ * ρ).trace := by
      calc (R * S * (S * R)).trace = (R * (S * S * R)).trace := by simp only [Matrix.mul_assoc]
        _ = (S * S * R * R).trace := by rw [trace_mul_comm, Matrix.mul_assoc]
        _ = (Λ * ρ).trace := by rw [hSS, Matrix.mul_assoc, hRR]
    rw [htr]
  · rw [inner_canonicalPurification, hR_herm]
    calc (R * (S * R)).trace = (S * R * R).trace := by rw [trace_mul_comm]
      _ = (S * ρ).trace := by rw [Matrix.mul_assoc, hRR]
  · have h1 : 0 ≤ ((CFC.sqrt Λ - Λ) * ρ).trace.re :=
      (posSemidef_sqrt_sub_self hΛ hΛ1).re_trace_mul_nonneg hρ.posSemidef
    rw [sub_mul, trace_sub, Complex.sub_re] at h1
    linarith

/-- **Unnormalized Gentle Measurement Lemma** [OgawaNagaoka2007]: sharpening [Winter1999]
(`√(8ε)`), for any density matrix `ρ` and any POVM effect `0 ≤ Λ ≤ 1` with
`1 - ε ≤ Re Tr(Λ ρ)`, the unnormalized post-measurement operator `√Λ · ρ · √Λ` satisfies
`‖ρ - √Λ · ρ · √Λ‖₁ ≤ 2 √ε`. -/
theorem traceNorm_sub_sqrt_mul_sqrt_le {ρ Λ : Matrix ι ι ℂ} {ε : ℝ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef)
    (hε : 1 - ε ≤ (Λ * ρ).trace.re) :
    (ρ - CFC.sqrt Λ * ρ * CFC.sqrt Λ).traceNorm ≤ 2 * Real.sqrt ε := by
  let Φ := canonicalPurification (CFC.sqrt ρ)
  let Ψ := canonicalPurification (CFC.sqrt Λ * CFC.sqrt ρ)
  obtain ⟨hptΦ, hptΨ, hnormΦ, hnormΨ, hinner, ht_le_S⟩ :=
    gentle_purification_identities hρ hΛ hΛ1
  set t : ℝ := (Λ * ρ).trace.re
  have ht_nonneg : 0 ≤ t := hΛ.re_trace_mul_nonneg hρ.posSemidef
  have ht_le_one : t ≤ 1 := by
    have h1 : 0 ≤ ((1 - Λ) * ρ).trace.re := hΛ1.re_trace_mul_nonneg hρ.posSemidef
    rw [sub_mul, Matrix.one_mul, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re] at h1
    linarith
  have ht_le_norm : t ≤ ‖inner ℂ Φ Ψ‖ := by
    rw [hinner]
    exact ht_le_S.trans (Complex.re_le_norm _)
  have hsub_pt : partialTraceRight (pureState Φ - pureState Ψ) =
      ρ - CFC.sqrt Λ * ρ * CFC.sqrt Λ := by
    ext i j
    rw [Matrix.sub_apply, partialTraceRight_apply]
    simp only [Matrix.sub_apply]
    rw [Finset.sum_sub_distrib, ← partialTraceRight_apply, ← partialTraceRight_apply, hptΦ, hptΨ]
  have hstep1 : (ρ - CFC.sqrt Λ * ρ * CFC.sqrt Λ).traceNorm ≤
      (pureState Φ - pureState Ψ).traceNorm := by
    rw [← hsub_pt]
    exact traceNorm_partialTraceRight_le (pureState Φ - pureState Ψ)
  rw [traceNorm_pureState_sub_pureState, hnormΦ, hnormΨ] at hstep1
  have hsq_le : (1 + t) ^ 2 - 4 * ‖inner ℂ Φ Ψ‖ ^ 2 ≤ 4 * ε := by
    have h4 : t ^ 2 ≤ ‖inner ℂ Φ Ψ‖ ^ 2 := by nlinarith
    have hpoly : (1 + t) ^ 2 - 4 * t ^ 2 ≤ 4 * (1 - t) := by nlinarith
    linarith
  exact hstep1.trans ((Real.sqrt_le_sqrt hsq_le).trans_eq (sqrt_four_mul ε))

-- Keep `[DecidableEq ι]` uniformly with `traceDistance_postMeasurement_le` so `CFC.sqrt Λ`
-- synthesizes the same instance without `open scoped Classical in`.
set_option linter.unusedDecidableInType false in
/-- Whenever `0 < Re Tr(Λ ρ)`, the normalized post-measurement state
`normalizeDensity (√Λ · ρ · √Λ)` is a density matrix. -/
theorem isDensityMatrix_postMeasurement {ρ Λ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (ht : 0 < (Λ * ρ).trace.re) :
    IsDensityMatrix (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) := by
  let S := CFC.sqrt Λ
  have hS_pos : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)
  have hS_herm : Sᴴ = S := hS_pos.isHermitian.eq
  have hSS : S * S = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have hpos : (S * ρ * S).PosSemidef := by
    simpa only [hS_herm] using hρ.posSemidef.mul_mul_conjTranspose_same S
  have htr : (S * ρ * S).trace = (Λ * ρ).trace := by
    calc (S * ρ * S).trace = (S * (S * ρ)).trace := trace_mul_comm (S * ρ) S
      _ = (Λ * ρ).trace := by rw [← Matrix.mul_assoc, hSS]
  exact isDensityMatrix_normalizeDensity hpos (by rwa [htr])

/-- **Normalized Gentle Measurement Lemma**: refining [Winter1999] and [OgawaNagaoka2007] via
canonical purification, for any density matrix `ρ` and any POVM effect `0 ≤ Λ ≤ 1` with
`0 < Re Tr(Λ ρ)` and `1 - ε ≤ Re Tr(Λ ρ)`, the normalized post-measurement state
`ρ' = normalizeDensity (√Λ · ρ · √Λ)` satisfies `traceDistance ρ ρ' ≤ √ε`. -/
theorem traceDistance_postMeasurement_le {ρ Λ : Matrix ι ι ℂ} {ε : ℝ}
    (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef)
    (ht : 0 < (Λ * ρ).trace.re) (hε : 1 - ε ≤ (Λ * ρ).trace.re) :
    traceDistance ρ (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) ≤ Real.sqrt ε := by
  let Φ := canonicalPurification (CFC.sqrt ρ)
  let Ψ := canonicalPurification (CFC.sqrt Λ * CFC.sqrt ρ)
  obtain ⟨hptΦ, hptΨ, hnormΦ, hnormΨ, hinnerΨ, ht_le_S⟩ :=
    gentle_purification_identities hρ hΛ hΛ1
  set t : ℝ := (Λ * ρ).trace.re
  have htr_S : (CFC.sqrt Λ * ρ * CFC.sqrt Λ).trace.re = t := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg]
  let r : ℝ := (Real.sqrt t)⁻¹
  let Ψ' : EuclideanSpace ℂ (ι × ι) := r • Ψ
  have hptΨ' : partialTraceRight (pureState Ψ') =
      normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ) := by
    have hsmul : pureState Ψ' = t⁻¹ • pureState Ψ := by
      rw [pureState_real_smul, show r ^ 2 = t⁻¹ by rw [inv_pow, Real.sq_sqrt ht.le]]
    rw [hsmul, normalizeDensity_apply, htr_S, ← hptΨ]
    ext i j
    simp only [Ψ, partialTraceRight_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  have hnormΨ' : ‖Ψ'‖ ^ 2 = 1 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt ht.le, hnormΨ]
    exact inv_mul_cancel₀ (ne_of_gt ht)
  have hsqrt_le_norm : Real.sqrt t ≤ ‖inner ℂ Φ Ψ'‖ := by
    have hinner : inner ℂ Φ Ψ' = (r : ℂ) * (CFC.sqrt Λ * ρ).trace := by
      rw [show Ψ' = (r : ℂ) • Ψ from (Complex.coe_smul r Ψ).symm, inner_smul_right, hinnerΨ]
    rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg t))]
    have hre : t ≤ ‖(CFC.sqrt Λ * ρ).trace‖ := ht_le_S.trans (Complex.re_le_norm _)
    calc Real.sqrt t = r * (Real.sqrt t * Real.sqrt t) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr ht)), one_mul]
      _ = r * t := by rw [Real.mul_self_sqrt ht.le]
      _ ≤ r * ‖(CFC.sqrt Λ * ρ).trace‖ :=
          mul_le_mul_of_nonneg_left hre (inv_nonneg.mpr (Real.sqrt_nonneg t))
  have hstep : traceDistance ρ (normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)) ≤
      traceDistance (pureState Φ) (pureState Ψ') := by
    have h := traceDistance_partialTraceRight_le (pureState Φ) (pureState Ψ')
    rwa [hptΦ, hptΨ'] at h
  refine hstep.trans ?_
  unfold traceDistance
  rw [traceNorm_pureState_sub_pureState, hnormΦ, hnormΨ']
  have ht_le_sq : t ≤ ‖inner ℂ Φ Ψ'‖ ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg t) hsqrt_le_norm
    rwa [Real.mul_self_sqrt ht.le, ← sq] at h
  have hsq_le : (1 + 1) ^ 2 - 4 * ‖inner ℂ Φ Ψ'‖ ^ 2 ≤ 4 * ε := by linarith
  calc Real.sqrt ((1 + 1) ^ 2 - 4 * ‖inner ℂ Φ Ψ'‖ ^ 2) / 2
      ≤ Real.sqrt (4 * ε) / 2 :=
        div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsq_le) (by norm_num)
    _ = Real.sqrt ε := by rw [sqrt_four_mul]; ring

/-! ### Section 3: Gao's Quadratically Sharp General-POVM & Projective Quantum Union Bound -/

omit [DecidableEq ι] in
private theorem inner_mulVec_of_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℂ ι) :
    inner ℂ (WithLp.toLp 2 (A.mulVec u.ofLp)) v =
      inner ℂ u (WithLp.toLp 2 (A.mulVec v.ofLp)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm (v := v.ofLp),
    dotProduct_comm (w := star u.ofLp), star_mulVec, hA.eq, dotProduct_mulVec]

omit [DecidableEq ι] in
private theorem trace_mul_pureState_eq_inner (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (A * pureState ψ).trace = inner ℂ ψ (WithLp.toLp 2 (A.mulVec ψ.ofLp)) := by
  rw [trace_mul_pureState, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

omit [DecidableEq ι] in
private theorem re_inner_mulVec_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℂ ι) :
    0 ≤ (inner ℂ u (WithLp.toLp 2 (A.mulVec u.ofLp))).re := by
  rw [← trace_mul_pureState_eq_inner A u]
  exact hA.re_trace_mul_nonneg (posSemidef_pureState u)

omit [DecidableEq ι] in
private theorem norm_sq_mulVec_of_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℂ ι) :
    ‖WithLp.toLp 2 (A.mulVec x.ofLp)‖ ^ 2 =
      (inner ℂ x (WithLp.toLp 2 ((A * A).mulVec x.ofLp))).re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, inner_mulVec_of_hermitian hA x]
  congr 2
  ext i
  simp [mulVec_mulVec]

private theorem gao_one_step_ident {Λ : Matrix ι ι ℂ} (hΛ : Λ.PosSemidef)
    (ψ φ : EuclideanSpace ℂ ι) :
    let S := CFC.sqrt Λ
    let R := 1 - S
    let Q := 1 - Λ
    let φ' : EuclideanSpace ℂ ι := WithLp.toLp 2 (S.mulVec φ.ofLp)
    ‖ψ - φ'‖ ^ 2 - ‖ψ - φ‖ ^ 2 =
        2 * (inner ℂ ψ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re -
          (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re ∧
      ‖φ‖ ^ 2 - ‖φ'‖ ^ 2 = (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re := by
  intro S R Q φ'
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian
  have hR_herm : R.IsHermitian := isHermitian_one.sub hS_herm
  have hSS : S * S = Λ := CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg
  have h2R : (2 : ℂ) • R - R * R = Q := by
    simp only [R, Q, mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, hSS, two_smul]
    abel
  let Rφ : EuclideanSpace ℂ ι := WithLp.toLp 2 (R.mulVec φ.ofLp)
  have hdiff : ψ - φ' = (ψ - φ) + Rφ := by
    ext i
    change ψ.ofLp i - (S.mulVec φ.ofLp) i = (ψ.ofLp i - φ.ofLp i) + (R.mulVec φ.ofLp) i
    simp only [R, sub_mulVec, one_mulVec, Pi.sub_apply]
    ring
  have hstep_norm : ‖ψ - φ'‖ ^ 2 - ‖ψ - φ‖ ^ 2 = 2 * (inner ℂ (ψ - φ) Rφ).re + ‖Rφ‖ ^ 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (ψ - φ) Rφ
    rw [← hdiff, RCLike.re_to_complex] at h
    linarith
  have hdrop : ‖φ‖ ^ 2 - ‖φ'‖ ^ 2 = (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) φ, RCLike.re_to_complex,
      norm_sq_mulVec_of_hermitian hS_herm φ, hSS, ← Complex.sub_re, ← inner_sub_right]
    congr 2
    ext i
    simp [Q, sub_mulVec, one_mulVec]
  refine ⟨?_, hdrop⟩
  rw [hstep_norm, inner_sub_left, Complex.sub_re, norm_sq_mulVec_of_hermitian hR_herm φ]
  have h2R_re : 2 * (inner ℂ φ Rφ).re -
      (inner ℂ φ (WithLp.toLp 2 ((R * R).mulVec φ.ofLp))).re =
      (inner ℂ φ (WithLp.toLp 2 (Q.mulVec φ.ofLp))).re := by
    have hvec : (2 : ℂ) • Rφ - WithLp.toLp 2 ((R * R).mulVec φ.ofLp) =
        WithLp.toLp 2 (Q.mulVec φ.ofLp) := by
      ext i
      rw [← h2R]
      simp [Rφ, sub_mulVec, smul_mulVec]
    rw [← hvec, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re]
    norm_num
  linarith

omit [DecidableEq ι] in
private theorem gao_one_step_young {R : Matrix ι ι ℂ} (hR : R.PosSemidef)
    (ψ φ : EuclideanSpace ℂ ι) :
    2 * (inner ℂ ψ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re ≤
      2 * (inner ℂ ψ (WithLp.toLp 2 (R.mulVec ψ.ofLp))).re +
        (1 / 2 : ℝ) * (inner ℂ φ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re := by
  classical
  let SR := CFC.sqrt R
  have hSR_herm : SR.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hSR_sq : SR * SR = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  let u : EuclideanSpace ℂ ι := WithLp.toLp 2 (SR.mulVec ψ.ofLp)
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (SR.mulVec φ.ofLp)
  have huv : inner ℂ u v = inner ℂ ψ (WithLp.toLp 2 (R.mulVec φ.ofLp)) := by
    rw [inner_mulVec_of_hermitian hSR_herm ψ v]
    congr 1
    ext i
    simp [v, mulVec_mulVec, hSR_sq]
  have hu_sq : ‖u‖ ^ 2 = (inner ℂ ψ (WithLp.toLp 2 (R.mulVec ψ.ofLp))).re := by
    rw [norm_sq_mulVec_of_hermitian hSR_herm ψ, hSR_sq]
  have hv_sq : ‖v‖ ^ 2 = (inner ℂ φ (WithLp.toLp 2 (R.mulVec φ.ofLp))).re := by
    rw [norm_sq_mulVec_of_hermitian hSR_herm φ, hSR_sq]
  have hnn : (0 : ℝ) ≤ ‖((Real.sqrt 2 : ℝ) : ℂ) • u - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • v‖ ^ 2 :=
    sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    inner_smul_left, inner_smul_right, RCLike.re_to_complex] at hnn
  have hcoeff : starRingEnd ℂ ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.conj_ofReal]
    exact_mod_cast mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)))
  rw [← mul_assoc, hcoeff, one_mul, huv, hu_sq, hv_sq] at hnn
  linarith

private theorem gao_one_step {Λ : Matrix ι ι ℂ} (hΛ : Λ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef)
    (ψ φ : EuclideanSpace ℂ ι) :
    let φ' : EuclideanSpace ℂ ι := WithLp.toLp 2 ((CFC.sqrt Λ).mulVec φ.ofLp)
    ‖ψ - φ'‖ ^ 2 - ‖ψ - φ‖ ^ 2 + (1 / 2 : ℝ) * (‖φ‖ ^ 2 - ‖φ'‖ ^ 2) ≤
      2 * (inner ℂ ψ (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec ψ.ofLp))).re := by
  intro φ'
  obtain ⟨hident, hdrop⟩ := gao_one_step_ident hΛ ψ φ
  have hcs := gao_one_step_young (posSemidef_one_sub_sqrt hΛ hΛ1) ψ φ
  have hR_le_Q : (inner ℂ φ (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec φ.ofLp))).re ≤
      (inner ℂ φ (WithLp.toLp 2 ((1 - Λ).mulVec φ.ofLp))).re := by
    have hQR_pos : ((1 - Λ) - (1 - CFC.sqrt Λ)).PosSemidef := by
      have : (1 - Λ) - (1 - CFC.sqrt Λ) = CFC.sqrt Λ - Λ := by abel
      rw [this]; exact posSemidef_sqrt_sub_self hΛ hΛ1
    have hnn := re_inner_mulVec_nonneg hQR_pos φ
    have hvec : WithLp.toLp 2 (((1 - Λ) - (1 - CFC.sqrt Λ)).mulVec φ.ofLp) =
        WithLp.toLp 2 ((1 - Λ).mulVec φ.ofLp) -
          WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec φ.ofLp) := by
      apply PiLp.ext; intro i; simp [sub_mulVec]
    rw [hvec, inner_sub_right, Complex.sub_re] at hnn
    linarith
  linarith

/-- **Pure-vector telescoping bound for sequential POVM measurements**: generalizing the
projective telescoping step of [Gao2015] to arbitrary POVM effects `0 ≤ Λ ≤ 1` via `CFC.sqrt`, for
any list `Λs` of POVM effects and any vector `ψ`, setting `ψ_out = (Λs.map CFC.sqrt).prod *ᵥ ψ`
(with right-to-left `List.prod` order: the last effect acts first and the head acts last, while
the right-hand sum is permutation-invariant),
`‖ψ - ψ_out‖² + (1/2)(‖ψ‖² - ‖ψ_out‖²) ≤ 2 ∑_{Λ ∈ Λs} Re ⟨ψ, (1 - √Λ) ψ⟩`. -/
theorem norm_sub_prod_sqrt_mulVec_sq_add_half_le (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) (ψ : EuclideanSpace ℂ ι) :
    let ψ_out : EuclideanSpace ℂ ι :=
      WithLp.toLp 2 (((Λs.map CFC.sqrt).prod).mulVec ψ.ofLp)
    ‖ψ - ψ_out‖ ^ 2 + (1 / 2 : ℝ) * (‖ψ‖ ^ 2 - ‖ψ_out‖ ^ 2) ≤
      2 * (Λs.map fun Λ =>
        (inner ℂ ψ (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec ψ.ofLp))).re).sum := by
  induction Λs with
  | nil => simp [one_mulVec]
  | cons Λ rest ih =>
    dsimp only
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    have hrest := ih fun M hM => hΛs M (List.mem_cons_of_mem Λ hM)
    dsimp only at hrest
    let φ : EuclideanSpace ℂ ι := WithLp.toLp 2 (((rest.map CFC.sqrt).prod).mulVec ψ.ofLp)
    let φ' : EuclideanSpace ℂ ι := WithLp.toLp 2 ((CFC.sqrt Λ).mulVec φ.ofLp)
    have hφ'_eq : WithLp.toLp 2 ((((Λ :: rest).map CFC.sqrt).prod).mulVec ψ.ofLp) = φ' := by
      apply PiLp.ext; intro i
      simp [φ', φ, List.map_cons, List.prod_cons, mulVec_mulVec]
    have hstep := gao_one_step hΛ.1 hΛ.2 ψ φ
    dsimp only at hstep
    rw [hφ'_eq]
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem re_trace_mul_density_mul_conjTranspose {A ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    let hH := hρ.posSemidef.isHermitian
    (A * ρ * Aᴴ).trace.re =
      ∑ i : ι, hH.eigenvalues i * ‖WithLp.toLp 2 (A.mulVec (hH.eigenvectorBasis i).ofLp)‖ ^ 2 := by
  intro hH
  conv_lhs => rw [hermitian_eq_sum_pureState hH]
  rw [Finset.mul_sum, Finset.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_pureState_mul_conjTranspose, trace_pureState]
  norm_cast

private theorem sum_re_trace_one_sub_sqrt_eq {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) :
    let hH := hρ.posSemidef.isHermitian
    (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum =
      ∑ i : ι, hH.eigenvalues i * (Λs.map fun Λ =>
        (inner ℂ (hH.eigenvectorBasis i)
          (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (hH.eigenvectorBasis i).ofLp))).re).sum := by
  intro hH
  have hterm : ∀ Λ : Matrix ι ι ℂ, ((1 - CFC.sqrt Λ) * ρ).trace.re =
      ∑ i : ι, hH.eigenvalues i * (inner ℂ (hH.eigenvectorBasis i)
        (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (hH.eigenvectorBasis i).ofLp))).re := fun Λ => by
    conv_lhs => rw [hermitian_eq_sum_pureState hH]
    rw [Finset.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, trace_mul_pureState_eq_inner]
  induction Λs with
  | nil => simp
  | cons Λ rest ih =>
    simp only [List.map_cons, List.sum_cons, hterm Λ]
    sum_ring [ih]

private theorem sum_re_trace_one_sub_sqrt_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum ≤
      (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  induction Λs with
  | nil => simp
  | cons Λ rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    have hle : ((1 - CFC.sqrt Λ) * ρ).trace.re ≤ ((1 - Λ) * ρ).trace.re := by
      have hnn : 0 ≤ ((CFC.sqrt Λ - Λ) * ρ).trace.re :=
        (posSemidef_sqrt_sub_self hΛ.1 hΛ.2).re_trace_mul_nonneg hρ.posSemidef
      have hsub : (1 - Λ) * ρ - (1 - CFC.sqrt Λ) * ρ = (CFC.sqrt Λ - Λ) * ρ := by
        rw [← sub_mul]; congr 1; abel
      rw [← hsub, trace_sub, Complex.sub_re] at hnn
      linarith
    exact add_le_add hle (ih fun M hM => hΛs M (List.mem_cons_of_mem Λ hM))

/-- **Quadratically sharp General-POVM Quantum Union Bound (square-root form)**: generalizing the
projective bound [Gao2015] to arbitrary POVM effects `0 ≤ Λ ≤ 1` via `CFC.sqrt`, for any density
matrix `ρ` and any list `Λs` of POVM effects, setting `M = (Λs.map CFC.sqrt).prod` (right-to-left
`List.prod` order; the failure sum on the right-hand side is permutation-invariant),
`1 - Re Tr(M ρ Mᴴ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - √Λ) ρ)`. -/
theorem quantumUnionBound_sqrt_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    let M := (Λs.map CFC.sqrt).prod
    1 - (M * ρ * Mᴴ).trace.re ≤
      4 * (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum := by
  intro M
  let hH := hρ.posSemidef.isHermitian
  let v : ι → EuclideanSpace ℂ ι := fun i => hH.eigenvectorBasis i
  have hsum_e : ∑ i : ι, hH.eigenvalues i = 1 := by
    rw [← trace_eq_sum_eigenvalues_re hH, hρ.trace_eq_one, Complex.one_re]
  have hLHS : 1 - (M * ρ * Mᴴ).trace.re =
      ∑ i : ι, hH.eigenvalues i * (‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2) := by
    have hMρ := re_trace_mul_density_mul_conjTranspose (A := M) hρ
    sum_ring [hMρ, v, hH.eigenvectorBasis.orthonormal.1, one_pow, mul_sub, mul_one, hsum_e]
  rw [hLHS, sum_re_trace_one_sub_sqrt_eq hρ Λs, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hpure := norm_sub_prod_sqrt_mulVec_sq_add_half_le Λs hΛs (v i)
  have hbound : ‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2 ≤
      4 * (Λs.map fun Λ =>
        (inner ℂ (v i) (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (v i).ofLp))).re).sum := by
    nlinarith [sq_nonneg ‖v i - WithLp.toLp 2 (M.mulVec (v i).ofLp)‖]
  linarith [mul_le_mul_of_nonneg_left hbound (hρ.posSemidef.eigenvalues_nonneg i)]

/-- **Quadratically sharp General-POVM Quantum Union Bound**: strengthening [Aaronson2006] and
generalizing [Gao2015] from orthogonal projectors to arbitrary POVM effects `0 ≤ Λ ≤ 1` via
`CFC.sqrt`, for any density matrix `ρ` and any list `Λs` of POVM effects, setting
`M = (Λs.map CFC.sqrt).prod` (right-to-left `List.prod` order: the last element acts first and the
head acts last, while the right-hand sum is permutation-invariant),
`1 - Re Tr(M ρ Mᴴ) ≤ 4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ)`. -/
theorem quantumUnionBound_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    let M := (Λs.map CFC.sqrt).prod
    1 - (M * ρ * Mᴴ).trace.re ≤
      4 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  have h1 := quantumUnionBound_sqrt_le hρ Λs hΛs
  have h2 := sum_re_trace_one_sub_sqrt_le hρ Λs hΛs
  linarith

/-- **Projective Quantum Union Bound** [Gao2015]: for any density matrix `ρ` and any list `Ps` of
orthogonal projectors (`Pᴴ = P`, `P * P = P`), where `Ps.prod` composes operators right-to-left
(the last projector acts first and the head acts last, while the failure sum is
permutation-invariant), `1 - Re Tr(Ps.prod * ρ * Ps.prodᴴ) ≤ 4 ∑_{P ∈ Ps} Re Tr((1 - P) ρ)`. -/
theorem quantumUnionBound_projector_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Ps : List (Matrix ι ι ℂ)) (hPs : ∀ P ∈ Ps, P.IsHermitian ∧ P * P = P) :
    1 - (Ps.prod * ρ * Ps.prodᴴ).trace.re ≤
      4 * (Ps.map fun P => ((1 - P) * ρ).trace.re).sum := by
  have hpos : ∀ P ∈ Ps, P.PosSemidef ∧ (1 - P).PosSemidef := fun P hP => by
    obtain ⟨hH, hidem⟩ := hPs P hP
    refine ⟨?_, ?_⟩
    · have : P = Pᴴ * P := by rw [hH.eq, hidem]
      rw [this]; exact posSemidef_conjTranspose_mul_self P
    · have h1H : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hH.eq]
      have : 1 - P = (1 - P)ᴴ * (1 - P) := by
        rw [h1H, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hidem]
        abel
      rw [this]; exact posSemidef_conjTranspose_mul_self (1 - P)
  have hmap : Ps.map CFC.sqrt = Ps := by
    induction Ps with
    | nil => rfl
    | cons P rest ih =>
      simp only [List.map_cons]
      have hP := hPs P (List.mem_cons_self ..)
      have hP_pos := (hpos P (List.mem_cons_self ..)).1
      rw [CFC.sqrt_unique hP.2 hP_pos.nonneg,
        ih (fun Q hQ => hPs Q (List.mem_cons_of_mem P hQ))
          (fun Q hQ => hpos Q (List.mem_cons_of_mem P hQ))]
  have h := quantumUnionBound_le hρ Ps hpos
  simpa only [hmap] using h

/-! ### Section 4: Sequential Gentle-Measurement Composition and Post-Selection -/

/-- Normalized post-measurement state `normalizeDensity (√Λ · ρ · √Λ)` after observing acceptance
for a two-outcome POVM effect `0 ≤ Λ ≤ 1`. -/
noncomputable def postMeasureStep (Λ ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ)

/-- Equation specification for `postMeasureStep`. -/
@[simp] theorem postMeasureStep_eq (Λ ρ : Matrix ι ι ℂ) :
    postMeasureStep Λ ρ = normalizeDensity (CFC.sqrt Λ * ρ * CFC.sqrt Λ) := by rfl

/-- Ordered Kraus product `(Λs.reverse.map CFC.sqrt).prod` applying `Λs` from left (head) to
right (last). -/
noncomputable def seqKraus (Λs : List (Matrix ι ι ℂ)) : Matrix ι ι ℂ :=
  (Λs.reverse.map CFC.sqrt).prod

/-- `seqKraus` on the empty list is the identity matrix. -/
@[simp] theorem seqKraus_nil : seqKraus ([] : List (Matrix ι ι ℂ)) = 1 := by
  simp [seqKraus]

/-- Left-to-right composition law for `seqKraus`: `Λ` acts first, then `rest`. -/
theorem seqKraus_cons (Λ : Matrix ι ι ℂ) (rest : List (Matrix ι ι ℂ)) :
    seqKraus (Λ :: rest) = seqKraus rest * CFC.sqrt Λ := by
  simp [seqKraus]

/-- Normalized state after sequentially post-selecting on acceptance of each POVM effect in `Λs`
from left to right. -/
noncomputable def postMeasureSeq (Λs : List (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Λs.foldl (fun σ Λ => postMeasureStep Λ σ) ρ

/-- Base case of `postMeasureSeq`. -/
@[simp] theorem postMeasureSeq_nil (ρ : Matrix ι ι ℂ) :
    postMeasureSeq [] ρ = ρ := by rfl

/-- Inductive step of `postMeasureSeq`. -/
theorem postMeasureSeq_cons (Λ : Matrix ι ι ℂ) (rest : List (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) :
    postMeasureSeq (Λ :: rest) ρ = postMeasureSeq rest (postMeasureStep Λ ρ) := by rfl

/-- Concatenation composition law for `postMeasureSeq`. -/
theorem postMeasureSeq_append (Λs₁ Λs₂ : List (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) :
    postMeasureSeq (Λs₁ ++ Λs₂) ρ = postMeasureSeq Λs₂ (postMeasureSeq Λs₁ ρ) :=
  List.foldl_append

/-- Joint probability `Re Tr(M ρ Mᴴ)` that every measurement in `Λs` accepts in sequence on `ρ`. -/
noncomputable def seqAcceptProb (Λs : List (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) : ℝ :=
  (seqKraus Λs * ρ * (seqKraus Λs)ᴴ).trace.re

/-- Joint acceptance probability on an empty sequence is `Re Tr(ρ)`. -/
@[simp] theorem seqAcceptProb_nil (ρ : Matrix ι ι ℂ) :
    seqAcceptProb [] ρ = ρ.trace.re := by
  simp [seqAcceptProb]

/-- Joint acceptance probability is nonnegative for every positive semidefinite operator. -/
theorem seqAcceptProb_nonneg {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (Λs : List (Matrix ι ι ℂ)) :
    0 ≤ seqAcceptProb Λs ρ :=
  (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same (seqKraus Λs)).trace_nonneg).1

omit [DecidableEq ι] in
private theorem trace_mul_density_mul_of_sq_eq {S Λ ρ : Matrix ι ι ℂ} (hS : S * S = Λ) :
    (S * ρ * S).trace = (Λ * ρ).trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hS]

omit [DecidableEq ι] in
private theorem posSemidef_herm_mul_density_mul_herm {S ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hS : Sᴴ = S) : (S * ρ * S).PosSemidef := by
  simpa only [hS] using hρ.mul_mul_conjTranspose_same S

/-- Chain rule for `seqAcceptProb`:
`seqAcceptProb (Λ :: rest) ρ = Tr(Λ ρ) * seqAcceptProb rest (postMeasureStep Λ ρ)`. -/
theorem seqAcceptProb_cons {ρ Λ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hΛ : Λ.PosSemidef)
    (rest : List (Matrix ι ι ℂ)) :
    seqAcceptProb (Λ :: rest) ρ =
      (Λ * ρ).trace.re * seqAcceptProb rest (postMeasureStep Λ ρ) := by
  let B := CFC.sqrt Λ * ρ * CFC.sqrt Λ
  have hS_herm : (CFC.sqrt Λ)ᴴ = CFC.sqrt Λ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian.eq
  have hB_psd : B.PosSemidef := posSemidef_herm_mul_density_mul_herm hρ hS_herm
  have hB_tr : B.trace.re = (Λ * ρ).trace.re := congrArg Complex.re
    (trace_mul_density_mul_of_sq_eq (CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg))
  have hB_eq : B = (Λ * ρ).trace.re • postMeasureStep Λ ρ := by
    rw [postMeasureStep_eq, ← hB_tr]
    exact (trace_smul_normalizeDensity hB_psd).symm
  have hmul : seqKraus (Λ :: rest) * ρ * (seqKraus (Λ :: rest))ᴴ =
      (Λ * ρ).trace.re • (seqKraus rest * postMeasureStep Λ ρ * (seqKraus rest)ᴴ) := by
    rw [seqKraus_cons, conjTranspose_mul, hS_herm]
    calc (seqKraus rest * CFC.sqrt Λ) * ρ * (CFC.sqrt Λ * (seqKraus rest)ᴴ)
        = seqKraus rest * B * (seqKraus rest)ᴴ := by simp only [B, Matrix.mul_assoc]
      _ = (Λ * ρ).trace.re • (seqKraus rest * postMeasureStep Λ ρ * (seqKraus rest)ᴴ) := by
          conv_lhs => rw [hB_eq]
          rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [seqAcceptProb, hmul, trace_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rfl

private theorem re_trace_effect_mul_le_trace {Λ ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (hΛ1 : (1 - Λ).PosSemidef) :
    (Λ * ρ).trace.re ≤ ρ.trace.re := by
  have hnn : 0 ≤ ((1 - Λ) * ρ).trace.re := hΛ1.re_trace_mul_nonneg hρ
  rw [sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re] at hnn
  linarith

/-- `seqAcceptProb Λs ρ ≤ Re Tr(ρ)` for any positive semidefinite operator `ρ` and POVM sequence. -/
theorem seqAcceptProb_le_trace {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    seqAcceptProb Λs ρ ≤ ρ.trace.re := by
  induction Λs generalizing ρ with
  | nil => simp
  | cons Λ rest ih =>
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    rw [seqAcceptProb_cons hρ hΛ.1 rest]
    have ht_nn : 0 ≤ (Λ * ρ).trace.re := hΛ.1.re_trace_mul_nonneg hρ
    rcases ht_nn.eq_or_lt with ht0 | ht_pos
    · rw [← ht0, zero_mul]
      exact (Complex.nonneg_iff.mp hρ.trace_nonneg).1
    · have hS_herm : (CFC.sqrt Λ)ᴴ = CFC.sqrt Λ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian.eq
      have hB_tr : (CFC.sqrt Λ * ρ * CFC.sqrt Λ).trace.re = (Λ * ρ).trace.re := congrArg Complex.re
        (trace_mul_density_mul_of_sq_eq (CFC.sqrt_mul_sqrt_self Λ hΛ.1.nonneg))
      have hstep : IsDensityMatrix (postMeasureStep Λ ρ) := by
        rw [postMeasureStep_eq]
        exact isDensityMatrix_normalizeDensity (posSemidef_herm_mul_density_mul_herm hρ hS_herm)
          (hB_tr ▸ ht_pos)
      have ih' := ih hstep.posSemidef fun M hM => hΛs M (List.mem_cons_of_mem Λ hM)
      rw [hstep.trace_eq_one, Complex.one_re] at ih'
      calc (Λ * ρ).trace.re * seqAcceptProb rest (postMeasureStep Λ ρ)
          ≤ (Λ * ρ).trace.re * 1 := mul_le_mul_of_nonneg_left ih' ht_nn
        _ ≤ ρ.trace.re := by rw [mul_one]; exact re_trace_effect_mul_le_trace hρ hΛ.2

/-- Joint sequential acceptance probability is at most `1` on any density matrix. -/
theorem seqAcceptProb_le_one {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    seqAcceptProb Λs ρ ≤ 1 := by
  have h := seqAcceptProb_le_trace hρ.posSemidef Λs hΛs
  rwa [hρ.trace_eq_one, Complex.one_re] at h

/-- Whenever `0 < seqAcceptProb Λs ρ`, iterative step-by-step normalization `postMeasureSeq Λs ρ`
equals `normalizeDensity (seqKraus Λs * ρ * (seqKraus Λs)ᴴ)`. -/
theorem postMeasureSeq_eq_normalizeDensity {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef)
    (hpos : 0 < seqAcceptProb Λs ρ) :
    postMeasureSeq Λs ρ = normalizeDensity (seqKraus Λs * ρ * (seqKraus Λs)ᴴ) := by
  induction Λs generalizing ρ with
  | nil =>
    rw [postMeasureSeq_nil, seqKraus_nil, Matrix.one_mul, conjTranspose_one, Matrix.mul_one,
      normalizeDensity_apply, hρ.trace_eq_one, Complex.one_re, inv_one, one_smul]
  | cons Λ rest ih =>
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    rw [seqAcceptProb_cons hρ.posSemidef hΛ rest] at hpos
    have ht_nn : 0 ≤ (Λ * ρ).trace.re := hΛ.re_trace_mul_nonneg hρ.posSemidef
    have hstep_pos : 0 < (Λ * ρ).trace.re := by
      by_contra hle
      have ht0 : (Λ * ρ).trace.re = 0 := le_antisymm (not_lt.mp hle) ht_nn
      rw [ht0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hrest_pos : 0 < seqAcceptProb rest (postMeasureStep Λ ρ) :=
      pos_of_mul_pos_right hpos ht_nn
    have hstep_dm : IsDensityMatrix (postMeasureStep Λ ρ) :=
      isDensityMatrix_postMeasurement hρ hΛ hstep_pos
    rw [postMeasureSeq_cons, ih hstep_dm (fun M hM => hΛs M (List.mem_cons_of_mem Λ hM)) hrest_pos]
    have hS_herm : (CFC.sqrt Λ)ᴴ = CFC.sqrt Λ :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Λ)).isHermitian.eq
    have htr_B : (CFC.sqrt Λ * ρ * CFC.sqrt Λ).trace.re = (Λ * ρ).trace.re := congrArg Complex.re
      (trace_mul_density_mul_of_sq_eq (CFC.sqrt_mul_sqrt_self Λ hΛ.nonneg))
    have hsc : seqKraus rest * postMeasureStep Λ ρ * (seqKraus rest)ᴴ =
        (Λ * ρ).trace.re⁻¹ • (seqKraus (Λ :: rest) * ρ * (seqKraus (Λ :: rest))ᴴ) := by
      rw [postMeasureStep_eq, normalizeDensity_apply, htr_B, seqKraus_cons, conjTranspose_mul,
        hS_herm, Matrix.mul_smul, Matrix.smul_mul]
      simp only [Matrix.mul_assoc]
    rw [hsc, normalizeDensity_smul (inv_ne_zero hstep_pos.ne')]

/-- Whenever `0 < seqAcceptProb Λs ρ`, `postMeasureSeq Λs ρ` is a valid density matrix. -/
theorem isDensityMatrix_postMeasureSeq {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef)
    (hpos : 0 < seqAcceptProb Λs ρ) :
    IsDensityMatrix (postMeasureSeq Λs ρ) := by
  rw [postMeasureSeq_eq_normalizeDensity hρ Λs hΛs hpos]
  exact isDensityMatrix_normalizeDensity
    (hρ.posSemidef.mul_mul_conjTranspose_same (seqKraus Λs)) hpos

/-- **Adaptive Sequential Gentle Measurement Composition** ([Aaronson2006], [Aaronson2018] §3):
if along the trajectory `ρ_i = postMeasureSeq (Λs.take i) ρ`, each POVM effect `0 ≤ Λs[i] ≤ 1`
satisfies `0 < Re Tr(Λs[i] ρ_i)` and `1 - ε i ≤ Re Tr(Λs[i] ρ_i)`, then `postMeasureSeq Λs ρ` is a
density matrix within trace distance `∑ i, √(ε i)` of `ρ`, and joint acceptance probability is at
least `1 - ∑ i, ε i`. -/
theorem traceDistance_postMeasureSeq_le_sum {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    (ε : Fin Λs.length → ℝ)
    (hstep : ∀ i : Fin Λs.length,
      0 < (Λs[i] * postMeasureSeq (Λs.take i) ρ).trace.re ∧
        1 - ε i ≤ (Λs[i] * postMeasureSeq (Λs.take i) ρ).trace.re) :
    IsDensityMatrix (postMeasureSeq Λs ρ) ∧
      traceDistance ρ (postMeasureSeq Λs ρ) ≤ ∑ i : Fin Λs.length, Real.sqrt (ε i) ∧
      1 - ∑ i : Fin Λs.length, ε i ≤ seqAcceptProb Λs ρ := by
  induction Λs generalizing ρ with
  | nil =>
    refine ⟨hρ, ?_, ?_⟩
    · simp [traceDistance]
    · simp [hρ.trace_eq_one]
  | cons Λ rest ih =>
    have hΛ := hΛs Λ (List.mem_cons_self ..)
    have h0 := hstep 0
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, List.take_zero,
      postMeasureSeq_nil] at h0
    let ρ₁ := postMeasureStep Λ ρ
    have hρ₁ : IsDensityMatrix ρ₁ := isDensityMatrix_postMeasurement hρ hΛ.1 h0.1
    have hd₁ : traceDistance ρ ρ₁ ≤ Real.sqrt (ε 0) :=
      traceDistance_postMeasurement_le hρ hΛ.1 hΛ.2 h0.1 h0.2
    have hrest_step : ∀ j : Fin rest.length,
        0 < (rest[j] * postMeasureSeq (rest.take j) ρ₁).trace.re ∧
          1 - ε j.succ ≤ (rest[j] * postMeasureSeq (rest.take j) ρ₁).trace.re := fun j => by
      simpa only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, List.take_succ_cons,
        postMeasureSeq_cons] using hstep j.succ
    obtain ⟨hρ_fin, hd_rest, hp_rest⟩ :=
      ih hρ₁ (fun M hM => hΛs M (List.mem_cons_of_mem Λ hM)) (fun j => ε j.succ) hrest_step
    have hsum_sqrt : ∑ i : Fin (Λ :: rest).length, Real.sqrt (ε i) =
        Real.sqrt (ε 0) + ∑ j : Fin rest.length, Real.sqrt (ε j.succ) := Fin.sum_univ_succ _
    have hsum_eps : ∑ i : Fin (Λ :: rest).length, ε i =
        ε 0 + ∑ j : Fin rest.length, ε j.succ := Fin.sum_univ_succ _
    refine ⟨hρ_fin, ?_, ?_⟩
    · rw [postMeasureSeq_cons, hsum_sqrt]
      exact (traceDistance_triangle ρ ρ₁ (postMeasureSeq rest ρ₁)).trans (add_le_add hd₁ hd_rest)
    · rw [seqAcceptProb_cons hρ.posSemidef hΛ.1 rest, hsum_eps]
      have hp1_le : (Λ * ρ).trace.re ≤ 1 := by
        simpa only [hρ.trace_eq_one, Complex.one_re] using
          re_trace_effect_mul_le_trace hρ.posSemidef hΛ.2
      have hp2_le : seqAcceptProb rest ρ₁ ≤ 1 :=
        seqAcceptProb_le_one hρ₁ rest (fun M hM => hΛs M (List.mem_cons_of_mem Λ hM))
      have hmul : (Λ * ρ).trace.re * (1 - seqAcceptProb rest ρ₁) ≤
          1 - seqAcceptProb rest ρ₁ :=
        mul_le_of_le_one_left (sub_nonneg.mpr hp2_le) hp1_le
      linarith

/-- Explicit `2 √(1 - Re Tr(Λ_t ρ_t))` sequential trace-distance disturbance corollary
([Aaronson2018], §3): under positive intermediate acceptance traces along `Λs`,
`traceDistance ρ (postMeasureSeq Λs ρ) ≤ ∑ i, 2 * Real.sqrt (1 - Re Tr(Λs[i] ρ_i))`. -/
theorem traceDistance_postMeasureSeq_le_sum_two_sqrt {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    (hpos : ∀ i : Fin Λs.length, 0 < (Λs[i] * postMeasureSeq (Λs.take i) ρ).trace.re) :
    traceDistance ρ (postMeasureSeq Λs ρ) ≤
      ∑ i : Fin Λs.length,
        2 * Real.sqrt (1 - (Λs[i] * postMeasureSeq (Λs.take i) ρ).trace.re) := by
  let ε : Fin Λs.length → ℝ := fun i => 1 - (Λs[i] * postMeasureSeq (Λs.take i) ρ).trace.re
  have hbound := (traceDistance_postMeasureSeq_le_sum hρ Λs hΛs ε
    fun i => ⟨hpos i, by simp [ε]⟩).2.1
  refine hbound.trans (Finset.sum_le_sum fun i _ => ?_)
  linarith [Real.sqrt_nonneg (ε i)]

/-- **Quantum Union Bound on `seqAcceptProb`** ([Gao2015], [Aaronson2018] Lemma 12, p. 13):
for any density matrix `ρ` and POVM effects `Λs`,
`1 - 4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ) ≤ seqAcceptProb Λs ρ`. -/
theorem seqAcceptProb_ge_one_sub_four_sum {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    1 - 4 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum ≤ seqAcceptProb Λs ρ := by
  have h := quantumUnionBound_le hρ Λs.reverse fun Λ hΛ => hΛs Λ (List.mem_reverse.mp hΛ)
  have hsum : (Λs.reverse.map fun Λ => ((1 - Λ) * ρ).trace.re).sum =
      (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
    rw [List.map_reverse, List.sum_reverse]
  rw [hsum] at h
  change 1 - seqAcceptProb Λs ρ ≤ _ at h
  linarith

private theorem sum_re_trace_one_sub_le_mul {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) {ε : ℝ} (hε : ∀ Λ ∈ Λs, 1 - ε ≤ (Λ * ρ).trace.re) :
    (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum ≤ (Λs.length : ℝ) * ε := by
  have hle : ∀ x ∈ Λs.map fun Λ => ((1 - Λ) * ρ).trace.re, x ≤ ε := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨Λ, hΛ, rfl⟩
    rw [sub_mul, Matrix.one_mul, trace_sub, hρ.trace_eq_one, Complex.sub_re, Complex.one_re]
    linarith [hε Λ hΛ]
  simpa only [List.length_map, nsmul_eq_mul] using List.sum_le_length_nsmul _ ε hle

/-- Uniform-`ε` Quantum Union Bound on `seqAcceptProb`: if `1 - ε ≤ Re Tr(Λ ρ)` for all `Λ ∈ Λs`,
then `1 - 4 * Λs.length * ε ≤ seqAcceptProb Λs ρ`. -/
theorem seqAcceptProb_ge_one_sub_four_mul {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    {ε : ℝ} (hε : ∀ Λ ∈ Λs, 1 - ε ≤ (Λ * ρ).trace.re) :
    1 - 4 * (Λs.length : ℝ) * ε ≤ seqAcceptProb Λs ρ := by
  have hsum := sum_re_trace_one_sub_le_mul hρ Λs hε
  linarith [seqAcceptProb_ge_one_sub_four_sum hρ Λs hΛs]

/-- Aaronson (2018) Lemma 12 (`p. 13`) `1 - 2 M √ε` acceptance lower bound: for any nonempty list
`Λs` of POVM effects with `1 - ε ≤ Re Tr(Λ ρ)` (`0 ≤ ε`),
`1 - 2 * Λs.length * √ε ≤ seqAcceptProb Λs ρ`. -/
theorem seqAcceptProb_ge_one_sub_two_mul_sqrt {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hne : Λs ≠ [])
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε : ∀ Λ ∈ Λs, 1 - ε ≤ (Λ * ρ).trace.re) :
    1 - 2 * (Λs.length : ℝ) * Real.sqrt ε ≤ seqAcceptProb Λs ρ := by
  have hM : (1 : ℝ) ≤ Λs.length := by exact_mod_cast List.length_pos_of_ne_nil hne
  rcases le_total ε (1 / 4) with hsmall | hlarge
  · have hmul : 2 * ε ≤ Real.sqrt ε := by
      rw [Real.le_sqrt (by positivity) hε_nn]
      nlinarith
    have h4 := seqAcceptProb_ge_one_sub_four_mul hρ Λs hΛs hε
    have hle : 4 * (Λs.length : ℝ) * ε ≤ 2 * (Λs.length : ℝ) * Real.sqrt ε := by nlinarith
    linarith
  · have hsq : (1 / 2 : ℝ) ≤ Real.sqrt ε := by
      rw [Real.le_sqrt (by norm_num) hε_nn]
      linarith
    have hneg : 1 - 2 * (Λs.length : ℝ) * Real.sqrt ε ≤ 0 := by nlinarith
    exact hneg.trans (seqAcceptProb_nonneg hρ.posSemidef Λs)

open scoped Classical in
omit [DecidableEq ι] in
private theorem norm_sq_canonicalPurification_mul_of_sq_eq {A R ρ : Matrix ι ι ℂ}
    (hR_herm : Rᴴ = R) (hRR : R * R = ρ) :
    ‖canonicalPurification (A * R)‖ ^ 2 = (A * ρ * Aᴴ).trace.re := by
  rw [norm_sq_canonicalPurification, conjTranspose_mul, hR_herm, Matrix.mul_assoc]
  have htr : (R * (Aᴴ * (A * R))).trace = (A * ρ * Aᴴ).trace := by
    calc (R * (Aᴴ * (A * R))).trace = (Aᴴ * (A * R) * R).trace := trace_mul_comm _ _
      _ = (Aᴴ * (A * ρ)).trace := by simp only [Matrix.mul_assoc, hRR]
      _ = (A * ρ * Aᴴ).trace := trace_mul_comm _ _
  rw [htr]

private theorem norm_sq_canonicalPurification_sub_seqKraus_le {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    let M := seqKraus Λs
    ‖canonicalPurification (CFC.sqrt ρ) - canonicalPurification (M * CFC.sqrt ρ)‖ ^ 2 ≤
      2 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  intro M
  let hH := hρ.posSemidef.isHermitian
  let v : ι → EuclideanSpace ℂ ι := fun i => hH.eigenvectorBasis i
  have hR_herm : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hRR : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hexpand : ‖canonicalPurification (CFC.sqrt ρ) - canonicalPurification (M * CFC.sqrt ρ)‖ ^ 2 =
      ∑ i : ι, hH.eigenvalues i * ‖v i - WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2 := by
    rw [show canonicalPurification (CFC.sqrt ρ) - canonicalPurification (M * CFC.sqrt ρ) =
          canonicalPurification ((1 - M) * CFC.sqrt ρ) from by
        ext p; simp [canonicalPurification, sub_mul],
      norm_sq_canonicalPurification_mul_of_sq_eq hR_herm hRR,
      re_trace_mul_density_mul_conjTranspose (A := 1 - M) hρ]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 3; ext k; simp [v, sub_mulVec, one_mulVec]
  have hsum_e : ∑ i : ι, hH.eigenvalues i = 1 := by
    rw [← trace_eq_sum_eigenvalues_re hH, hρ.trace_eq_one, Complex.one_re]
  have hacc : 1 - seqAcceptProb Λs ρ =
      ∑ i : ι, hH.eigenvalues i * (‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2) := by
    have hMρ := re_trace_mul_density_mul_conjTranspose (A := M) hρ
    change 1 - (M * ρ * Mᴴ).trace.re = _
    sum_ring [hMρ, v, hH.eigenvectorBasis.orthonormal.1, one_pow, mul_sub, mul_one, hsum_e]
  have hterm (i : ι) := mul_le_mul_of_nonneg_left
    (show ‖v i - WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2 +
        (1 / 2 : ℝ) * (‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2) ≤
      2 * (Λs.reverse.map fun Λ =>
        (inner ℂ (v i) (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (v i).ofLp))).re).sum from
      norm_sub_prod_sqrt_mulVec_sq_add_half_le Λs.reverse
        (fun Λ hΛ => hΛs Λ (List.mem_reverse.mp hΛ)) (v i))
    (hρ.posSemidef.eigenvalues_nonneg i)
  have hpure_sum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  simp only [mul_add] at hpure_sum
  have hhalf : ∑ i : ι, hH.eigenvalues i *
      ((1 / 2 : ℝ) * (‖v i‖ ^ 2 - ‖WithLp.toLp 2 (M.mulVec (v i).ofLp)‖ ^ 2)) =
      (1 / 2 : ℝ) * (1 - seqAcceptProb Λs ρ) := by
    rw [hacc, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  have htwo : ∑ i : ι, hH.eigenvalues i * (2 * (Λs.reverse.map fun Λ =>
      (inner ℂ (v i) (WithLp.toLp 2 ((1 - CFC.sqrt Λ).mulVec (v i).ofLp))).re).sum) =
      2 * (Λs.map fun Λ => ((1 - CFC.sqrt Λ) * ρ).trace.re).sum := by
    rw [← List.sum_reverse, ← List.map_reverse, sum_re_trace_one_sub_sqrt_eq hρ Λs.reverse,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_add_distrib, ← hexpand, hhalf, htwo] at hpure_sum
  linarith [sum_re_trace_one_sub_sqrt_le hρ Λs hΛs, seqAcceptProb_le_one hρ Λs hΛs]

/-- Pure-state trace distance is bounded above by the Euclidean norm difference `‖Φ - Ψ‖`. -/
theorem traceDistance_pureState_le_norm_sub {Φ Ψ : EuclideanSpace ℂ ι}
    (hΦ : ‖Φ‖ ^ 2 = 1) (hΨ : ‖Ψ‖ ^ 2 = 1) :
    traceDistance (pureState Φ) (pureState Ψ) ≤ ‖Φ - Ψ‖ := by
  have hΦ1 : ‖Φ‖ = 1 := (sq_eq_one_iff.mp hΦ).resolve_right (by linarith [norm_nonneg Φ])
  have hΨ1 : ‖Ψ‖ = 1 := (sq_eq_one_iff.mp hΨ).resolve_right (by linarith [norm_nonneg Ψ])
  have hcs : ‖inner ℂ Φ Ψ‖ ≤ 1 := by simpa [hΦ1, hΨ1] using norm_inner_le_norm Φ Ψ
  have hnorm_sq : ‖Φ - Ψ‖ ^ 2 = 2 - 2 * (inner ℂ Φ Ψ).re := by
    have h := norm_sub_sq (𝕜 := ℂ) Φ Ψ
    rw [RCLike.re_to_complex, hΦ1, hΨ1] at h
    linarith
  have hinner_sq : 1 - ‖inner ℂ Φ Ψ‖ ^ 2 ≤ ‖Φ - Ψ‖ ^ 2 := by
    nlinarith [sq_nonneg (1 - ‖inner ℂ Φ Ψ‖), Complex.re_le_norm (inner ℂ Φ Ψ)]
  unfold traceDistance
  rw [traceNorm_pureState_sub_pureState, hΦ, hΨ]
  calc Real.sqrt ((1 + 1) ^ 2 - 4 * ‖inner ℂ Φ Ψ‖ ^ 2) / 2
      = Real.sqrt (((1 + 1) ^ 2 - 4 * ‖inner ℂ Φ Ψ‖ ^ 2) / 4) := by
        rw [Real.sqrt_div (by nlinarith [hcs, norm_nonneg (inner ℂ Φ Ψ)]),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ ‖Φ - Ψ‖ := Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by linarith⟩

/-- **Quadratically Sharp Sequential Gentle Measurement Bound** ([Aaronson2018], Lemma 12, p. 13):
for any density matrix `ρ`, any list `Λs` of POVM effects `0 ≤ Λ ≤ 1`, and
`S = ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ)`, whenever `0 < seqAcceptProb Λs ρ`, the conditioned state
satisfies `traceDistance ρ (postMeasureSeq Λs ρ) ≤ (√2 + 2) * √S` (hence `≤ 4 * √S`). -/
theorem traceDistance_postMeasureSeq_le_of_initial {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    (hpos : 0 < seqAcceptProb Λs ρ) :
    traceDistance ρ (postMeasureSeq Λs ρ) ≤
      (Real.sqrt 2 + 2) * Real.sqrt (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  let M := seqKraus Λs
  let R := CFC.sqrt ρ
  let Φ := canonicalPurification R
  let Ψ := canonicalPurification (M * R)
  let p := seqAcceptProb Λs ρ
  let S := (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum
  have hR_herm : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hptΦ : partialTraceRight (pureState Φ) = ρ := by
    rw [partialTraceRight_canonicalPurification, hR_herm, hRR]
  have hptΨ : partialTraceRight (pureState Ψ) = M * ρ * Mᴴ := by
    rw [partialTraceRight_canonicalPurification, conjTranspose_mul, hR_herm, Matrix.mul_assoc,
      ← Matrix.mul_assoc R R Mᴴ, hRR, ← Matrix.mul_assoc]
  have hnormΦ : ‖Φ‖ ^ 2 = 1 := by
    rw [norm_sq_canonicalPurification, hR_herm, hRR, hρ.trace_eq_one, Complex.one_re]
  have hnormΨ : ‖Ψ‖ ^ 2 = p := by
    simpa [Ψ, R, p, seqAcceptProb] using norm_sq_canonicalPurification_mul_of_sq_eq hR_herm hRR
  have hΨ_norm : ‖Ψ‖ = Real.sqrt p := by rw [← hnormΨ, Real.sqrt_sq (norm_nonneg Ψ)]
  let Ψ' : EuclideanSpace ℂ (ι × ι) := ‖Ψ‖⁻¹ • Ψ
  have hptΨ' : partialTraceRight (pureState Ψ') = postMeasureSeq Λs ρ := by
    rw [postMeasureSeq_eq_normalizeDensity hρ Λs (fun Λ hΛ => (hΛs Λ hΛ).1) hpos]
    exact (normalizeDensity_partialTraceRight_pureState Ψ).symm.trans
      (congrArg normalizeDensity hptΨ)
  have hnormΨ'1 : ‖Ψ'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (by rw [hΨ_norm]; exact (Real.sqrt_pos.mpr hpos).ne')]
  have hdist1 : ‖Φ - Ψ‖ ≤ Real.sqrt 2 * Real.sqrt S := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.le_sqrt_of_sq_le (norm_sq_canonicalPurification_sub_seqKraus_le hρ Λs hΛs)
  have hdist2 : ‖Ψ - Ψ'‖ ≤ 2 * Real.sqrt S := by
    have hΨ_eq : Ψ = Real.sqrt p • Ψ' := by
      dsimp only [Ψ']
      rw [← hΨ_norm, smul_smul,
        mul_inv_cancel₀ (by rw [hΨ_norm]; exact (Real.sqrt_pos.mpr hpos).ne'), one_smul]
    have hsqrt_le : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr (seqAcceptProb_le_one hρ Λs hΛs)
    have hnorm_diff : ‖Ψ - Ψ'‖ = 1 - Real.sqrt p := by
      calc ‖Ψ - Ψ'‖ = ‖(Real.sqrt p - 1) • Ψ'‖ := by rw [sub_smul, one_smul, hΨ_eq]
        _ = 1 - Real.sqrt p := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hsqrt_le),
            hnormΨ'1, mul_one, neg_sub]
    have hsq_le : (1 - Real.sqrt p) ^ 2 ≤ 4 * S := by
      have hqub : 1 - p ≤ 4 * S := by linarith [seqAcceptProb_ge_one_sub_four_sum hρ Λs hΛs]
      nlinarith [Real.sqrt_nonneg p, Real.sq_sqrt hpos.le, hsqrt_le]
    rw [hnorm_diff, show 2 * Real.sqrt S = Real.sqrt (4 * S) from (sqrt_four_mul S).symm]
    exact Real.le_sqrt_of_sq_le hsq_le
  have hpt_step := traceDistance_partialTraceRight_le (pureState Φ) (pureState Ψ')
  rw [hptΦ, hptΨ'] at hpt_step
  exact hpt_step.trans <|
    (traceDistance_pureState_le_norm_sub hnormΦ (by rw [hnormΨ'1, one_pow])).trans
      (by linarith [norm_sub_le_norm_sub_add_norm_sub Φ Ψ Ψ'])

/-- Gentle-threshold version of Aaronson (2018) Lemma 12 (`p. 13`): whenever
`4 ∑_{Λ ∈ Λs} Re Tr((1 - Λ) ρ) < 1`, sequential post-selection succeeds with strictly positive
probability `1 - 4 S ≤ seqAcceptProb Λs ρ`, yields a valid density matrix `postMeasureSeq Λs ρ`,
and satisfies `traceDistance ρ (postMeasureSeq Λs ρ) ≤ 4 √S`. -/
theorem traceDistance_postMeasureSeq_le_of_gentleThreshold {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    (hgentle : 4 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum < 1) :
    0 < seqAcceptProb Λs ρ ∧
      IsDensityMatrix (postMeasureSeq Λs ρ) ∧
      1 - 4 * (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum ≤ seqAcceptProb Λs ρ ∧
      traceDistance ρ (postMeasureSeq Λs ρ) ≤
        4 * Real.sqrt (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum := by
  have hprob := seqAcceptProb_ge_one_sub_four_sum hρ Λs hΛs
  have hpos : 0 < seqAcceptProb Λs ρ := by linarith
  have hdm := isDensityMatrix_postMeasureSeq hρ Λs (fun Λ hΛ => (hΛs Λ hΛ).1) hpos
  have htd := traceDistance_postMeasureSeq_le_of_initial hρ Λs hΛs hpos
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have htd4 : traceDistance ρ (postMeasureSeq Λs ρ) ≤
      4 * Real.sqrt (Λs.map fun Λ => ((1 - Λ) * ρ).trace.re).sum :=
    htd.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  exact ⟨hpos, hdm, hprob, htd4⟩

/-- Uniform-`ε` gentle-threshold form of Aaronson (2018) Lemma 12 (`p. 13`): if every `Λ ∈ Λs`
accepts `ρ` with probability at least `1 - ε` and `4 * Λs.length * ε < 1`, then sequential
post-selection succeeds with probability at least `1 - 4 * Λs.length * ε` and disturbs `ρ` in
trace distance by at most `4 * √(Λs.length * ε)`. -/
theorem traceDistance_postMeasureSeq_le_of_uniform_gentle {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (Λs : List (Matrix ι ι ℂ))
    (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    {ε : ℝ} (hε : ∀ Λ ∈ Λs, 1 - ε ≤ (Λ * ρ).trace.re)
    (hgentle : 4 * (Λs.length : ℝ) * ε < 1) :
    0 < seqAcceptProb Λs ρ ∧
      IsDensityMatrix (postMeasureSeq Λs ρ) ∧
      1 - 4 * (Λs.length : ℝ) * ε ≤ seqAcceptProb Λs ρ ∧
      traceDistance ρ (postMeasureSeq Λs ρ) ≤ 4 * Real.sqrt ((Λs.length : ℝ) * ε) := by
  have hsum := sum_re_trace_one_sub_le_mul hρ Λs hε
  obtain ⟨hpos, hdm, hprob, htd⟩ := traceDistance_postMeasureSeq_le_of_gentleThreshold hρ Λs hΛs
    (by linarith)
  exact ⟨hpos, hdm, by linarith, htd.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum)
    (by norm_num))⟩

/-! ### Post-selection maximally-mixed lower bound and iteration cap (Aaronson 2018 §5) -/

/-- **Maximally-mixed post-selection lower bound** ([Aaronson2018], §5, p. 18): for any density
matrix `ρ` on `ℂ^ι` and any sequence `Λs` of measurements, running `Λs` sequentially on
`(|ι|⁻¹) • 1` accepts with probability at least `|ι|⁻¹ * seqAcceptProb Λs ρ`. -/
theorem seqAcceptProb_invCard_smul_one_ge {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) :
    (Fintype.card ι : ℝ)⁻¹ * seqAcceptProb Λs ρ ≤
      seqAcceptProb Λs ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) := by
  have h1ρ : ((1 : Matrix ι ι ℂ) - ρ).PosSemidef := isDensityMatrix_posSemidef_one_sub hρ
  have hnonneg : 0 ≤ seqAcceptProb Λs (1 - ρ) := seqAcceptProb_nonneg h1ρ Λs
  have hadd : seqAcceptProb Λs (1 : Matrix ι ι ℂ) =
      seqAcceptProb Λs ρ + seqAcceptProb Λs (1 - ρ) := by
    simp only [seqAcceptProb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, trace_sub,
      Complex.sub_re]
    ring
  have hle1 : seqAcceptProb Λs ρ ≤ seqAcceptProb Λs (1 : Matrix ι ι ℂ) := by linarith
  have hsmul : seqAcceptProb Λs ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) =
      (Fintype.card ι : ℝ)⁻¹ * seqAcceptProb Λs (1 : Matrix ι ι ℂ) := by
    simp only [seqAcceptProb, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  rw [hsmul]
  exact mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Post-selection iteration cap** ([Aaronson2018], §5, pp. 17–18): if a sequence `Λs` of length
`T` reduces the maximally-mixed acceptance probability by at least `(1 - η)` per step (`0 < η ≤ 1`),
so `seqAcceptProb Λs (|ι|⁻¹ • 1) ≤ (1 - η) ^ T`, while on a target state `ρ` each `Λ ∈ Λs` fails
with probability at most `γ` satisfying `4 * T * γ ≤ 1 / 2`, then
`T ≤ Real.log (2 * Fintype.card ι) / η`. -/
theorem postSelectSeq_rounds_le {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (Λs : List (Matrix ι ι ℂ)) (hΛs : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    {η γ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hupper : seqAcceptProb Λs ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) ≤
      (1 - η) ^ Λs.length)
    (hγ : ∀ Λ ∈ Λs, 1 - γ ≤ (Λ * ρ).trace.re)
    (hbound : 4 * (Λs.length : ℝ) * γ ≤ 1 / 2) :
    (Λs.length : ℝ) ≤ Real.log (2 * (Fintype.card ι : ℝ)) / η := by
  have : Nonempty ι := nonempty_of_isDensityMatrix hρ
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hreal : (1 / 2 : ℝ) ≤ seqAcceptProb Λs ρ := by
    linarith [seqAcceptProb_ge_one_sub_four_mul hρ Λs hΛs hγ]
  have hlow : (2 * (Fintype.card ι : ℝ))⁻¹ ≤
      seqAcceptProb Λs ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) := by
    have hinv := seqAcceptProb_invCard_smul_one_ge hρ Λs
    calc (2 * (Fintype.card ι : ℝ))⁻¹ = (Fintype.card ι : ℝ)⁻¹ * (1 / 2 : ℝ) := by ring
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * seqAcceptProb Λs ρ :=
        mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hd.le)
      _ ≤ _ := hinv
  have hexp_step : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hexp_pow : (1 - η) ^ Λs.length ≤ Real.exp (-(η * Λs.length)) := by
    calc (1 - η) ^ Λs.length ≤ (Real.exp (-η)) ^ Λs.length :=
          pow_le_pow_left₀ (by linarith) hexp_step Λs.length
      _ = Real.exp (-(η * Λs.length)) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hcomb : (2 * (Fintype.card ι : ℝ))⁻¹ ≤ Real.exp (-(η * Λs.length)) :=
    hlow.trans (hupper.trans hexp_pow)
  have hlog := Real.log_le_log (inv_pos.mpr (by positivity)) hcomb
  rw [Real.log_inv, Real.log_exp] at hlog
  exact (le_div_iff₀ hη).mpr (by linarith)

end

end Cslib.Quantum
