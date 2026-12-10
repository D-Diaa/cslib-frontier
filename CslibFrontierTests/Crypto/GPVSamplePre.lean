/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LatticeReduction.SampleD
import CslibFrontier.Crypto.Computational.LWE.Trapdoor.SamplePre
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for Klein–GPV `SampleD` and Micciancio–Peikert `SamplePre`

Exercises:
* Exact 1-D discrete Gaussian identity `sampleD_eq_discreteGaussian_one` on `ℤ ⊂ ℝ`;
* Concrete `gpvMPTrapdoor` instantiation (`n = 1`, `mbar = 1`, `w = 2`) satisfying
  `DualRegev.GPVTrapdoor.SamplesShortPreimages 2`;
* Asymmetric non-zero matrix (`n = 1`, `mbar = 2`, `w = 2`) witness for `gpvMPToDualRegevMatrix`
  and `gpvMPInvertSyndrome`;
* Support guard `gpvSamplePre_not_bounded` showing untrimmed `gpvSamplePre` cannot satisfy any
  worst-case infinity-norm bound;
* Non-vacuous `gpvSamplePre_closeTo_cosetGaussian` (`< 1 / 4`) and decomposed
  `gpvMPTrapdoor_samplePre_closeTo_cosetGaussian` (`N = 512`, `ε = 1 / 16`, quantization +
  smoothing error `< 3 / 5 < 1`).
-/

set_option linter.privateModule false

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto Cslib.Crypto.LWE.Trapdoor
open Cslib.Probability
open scoped _root_.Matrix

section

/-- In dimension `n = 1`, on the standard basis `B = (1) : Fin 1 → ℝ` of `ℤ ⊂ ℝ`, `sampleD`
coincides identically with `ZLattice.discreteGaussian` at every positive width and center. -/
theorem witness_gpv_sampleD_1d (s : ℝ) (hs : 0 < s) (c : ℝ) :
    let B : Fin 1 → ℝ := fun _ => 1
    let hB : LinearIndependent ℝ B :=
      Fintype.linearIndependent_iff.mpr fun g hg i => by
        fin_cases i
        simpa [B] using hg
    letI : DiscreteTopology (Submodule.span ℤ (Set.range B)) :=
      spanInt_discreteTopology hB
    sampleD B hB s hs c =
      ZLattice.discreteGaussian (Submodule.span ℤ (Set.range B)) s hs c := by
  intro B hB
  let : DiscreteTopology (Submodule.span ℤ (Set.range B)) :=
    spanInt_discreteTopology hB
  exact sampleD_eq_discreteGaussian_one B hB s hs c

/-- Concrete `gpvMPTrapdoor` (`n = 1, mbar = 1, w = 2, η_R = 1, bound = 2, N = 512`) satisfies
`SamplesShortPreimages 2`. -/
example (s : ℝ) (hs : 0 < s) :
    (gpvMPTrapdoor 1 1 2 1 2 512 (by decide) s hs).SamplesShortPreimages 2 :=
  gpvMPTrapdoor_samplesShortPreimages 1 1 2 1 2 512 (by decide) s hs (by decide)

/-- Asymmetric non-zero matrix witness (`n = 1`, `mbar = 2`, `w = 2`): verifies
`gpvMPToDualRegevMatrix` column-to-row orientation (`4 × 1`) and `gpvMPInvertSyndrome`. -/
example :
    let Abar : Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 2)) := Matrix.of ![![1, 3]]
    let R : Matrix (Fin 2) (Fin 1 × Fin 2) ℤ := fun j p =>
      if j.val = 0 ∧ p.2.val = 0 then 1 else if j.val = 1 ∧ p.2.val = 1 then -1 else 0
    let A := gpvMPToDualRegevMatrix (untaggedMatrix 2 Abar R)
    let u : Fin 1 → ZMod (2 ^ 2) := ![3]
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))) R u
    A 0 0 = 1 ∧ A 1 0 = 3 ∧ DualRegev.castVector 2 t ᵥ* A = u ∧ ∀ i, (t i).natAbs ≤ 2 := by
  intro Abar R A u t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [A, gpvMPToDualRegevMatrix, untaggedMatrix, taggedMatrix, Abar]
    decide
  · simp only [A, gpvMPToDualRegevMatrix, untaggedMatrix, taggedMatrix, Abar]
    decide
  · funext j
    fin_cases j
    simp only [A, t, Abar, R, u, DualRegev.castVector, gpvMPToDualRegevMatrix, gpvMPInvertSyndrome,
      untaggedMatrix, taggedMatrix, taggedRightBlock, invertSyndrome, Matrix.vecMul, dotProduct]
    decide
  · intro i
    fin_cases i <;>
      simp only [t, R, u, gpvMPInvertSyndrome, invertSyndrome] <;> decide

/-- Guard witness: untrimmed `gpvSamplePre` over the full-rank kernel basis `gpvMPFullBasis`
never satisfies any worst-case coordinatewise bound `bound`. -/
example (s : ℝ) (hs : 0 < s) (t : Fin 3 → ℤ) (bound : ℕ) :
    ¬ ∀ e ∈ (gpvSamplePre (gpvMPFullBasis (n := 1) (mbar := 1) (w := 2) 0 0
        (mul_one _) (mul_one _)) s hs t).support, ∀ i, (e i).natAbs ≤ bound :=
  gpvSamplePre_not_bounded (by decide) _ s hs t bound

/-- Non-vacuous `gpvSamplePre_closeTo_cosetGaussian` witness with instantiated basis and smoothing
width on `ℤ² ⊂ ℝ²` (`q = 4`, `A = 0`, `ε = 1 / 16`, total distance `< 1 / 4 < 1`). -/
example :
    let A : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2)) := 0
    let vecs : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j => EuclideanSpace.single j (1 : ℝ)
    have hli : LinearIndependent ℝ vecs := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x j) hg
      fin_cases j <;> simpa [vecs] using h
    have hspan : Submodule.span ℤ (Set.range vecs) = gpvKernelLattice A := by
      ext x
      rw [mem_gpvKernelLattice_iff, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun ⟨c, hc⟩ => ⟨c, by simp [A], ?_⟩, fun ⟨v, _, hv⟩ => ⟨v, ?_⟩⟩
      · rw [← hc]
        ext i
        fin_cases i <;> simp [vecs, gpvIntToEuclid, Fin.sum_univ_two]
      · rw [← hv]
        ext i
        fin_cases i <;> simp [vecs, gpvIntToEuclid, Fin.sum_univ_two]
    let T : GPVKernelBasis A := ⟨vecs, hli, hspan⟩
    let s : ℝ := max 1 (ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16))
    have hs : 0 < s := by positivity
    CloseTo (gpvSamplePre T s hs 0) (gpvCosetGaussian A s hs 0) (ENNReal.ofReal (1 / 4)) := by
  intro A vecs hli hspan T s hs
  have hη : ∀ i : Fin 2, ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤
      s / ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ := fun i => by
    have hnorm : ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ ≤ 1 := by
      refine (InnerProductSpace.norm_gramSchmidt_le ℝ T.vecs i).trans ?_
      simp [T, vecs]
    have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
      norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i T.linearIndependent)
    calc ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤ s := le_max_right _ _
      _ = s / 1 := (div_one s).symm
      _ ≤ s / ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
          div_le_div_of_nonneg_left hs.le hpos hnorm
  refine (gpvSamplePre_closeTo_cosetGaussian T s hs (1 / 16) (by norm_num) (by norm_num) hη 0).mono
    (ENNReal.ofReal_le_ofReal ?_)
  norm_num

/-- Non-vacuous decomposed closeness witness for `gpvMPTrapdoor.samplePre` against
`gpvCosetGaussian` (`bound = 2`, `N = 512`, `ε = 1 / 16`, sum of quantization and
smoothing bounds `< 3 / 5 < 1`). -/
example (s : ℝ) (hs : 0 < s)
    {A : Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2))}
    {Abar : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))}
    {R : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ}
    (hkeys : (A, ⟨Abar, R⟩) ∈
      (ProbComp.eval (gpvMPTrapdoor 1 1 2 1 2 512 (by decide) s hs).trapGen).support)
    (u : Fin 1 → ZMod (2 ^ 2))
    (hη : ∀ i : Fin (1 + 1 * 2), ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤
      s / ‖InnerProductSpace.gramSchmidt ℝ
        (gpvMPFullBasis Abar R (mul_one _) (mul_one _)).vecs i‖) :
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))) R u
    let T := gpvMPFullBasis Abar R (mul_one _) (mul_one _)
    CloseTo (ProbComp.eval ((gpvMPTrapdoor 1 1 2 1 2 512 (by decide) s hs).samplePre ⟨Abar, R⟩ u))
      (gpvCosetGaussian A s hs t)
      (ENNReal.ofReal (((2 * 2 + 1 : ℕ) ^ (1 + 1 * 2) : ℝ) / (512 : ℝ)) +
        (gpvSamplePre T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ 2}ᶜ +
        ENNReal.ofReal (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2))) ∧
      (((2 * 2 + 1 : ℕ) ^ (1 + 1 * 2) : ℝ) / (512 : ℝ) +
        (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2)) < 3 / 5) := by
  refine ⟨gpvMPTrapdoor_samplePre_closeTo_cosetGaussian 1 1 2 1 2 512 (by decide) s hs (by decide)
    hkeys u (1 / 16) (by norm_num) (by norm_num) hη, ?_⟩
  norm_num

end
