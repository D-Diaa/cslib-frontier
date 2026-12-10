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
* Support guard `gpvSamplePre_not_bounded` showing untrimmed `gpvSamplePre` cannot satisfy any
  worst-case infinity-norm bound;
* Quantizer support and closeness (`gpvSupport_quantizePMF_subset`, `gpvCloseTo_quantizePMF`) and
  decomposed coset-Gaussian closeness (`gpvMPTrapdoor_samplePre_closeTo_cosetGaussian`).
-/

set_option linter.privateModule false

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto.LWE.Trapdoor Cslib.Probability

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

/-- Concrete `gpvMPTrapdoor` (`n = 1, mbar = 1, w = 2, η_R = 1, bound = 2, N = 16`) satisfies
`SamplesShortPreimages 2`. -/
example (s : ℝ) (hs : 0 < s) :
    (gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs).SamplesShortPreimages 2 :=
  gpvMPTrapdoor_samplesShortPreimages 1 1 2 1 2 16 (by decide) s hs (by decide)

/-- Guard witness: untrimmed `gpvSamplePre` over the full-rank kernel basis `gpvMPFullBasis`
never satisfies any worst-case coordinatewise bound `bound`. -/
example (s : ℝ) (hs : 0 < s) (t : Fin 3 → ℤ) (bound : ℕ) :
    ¬ ∀ e ∈ (gpvSamplePre (gpvMPFullBasis (n := 1) (mbar := 1) (w := 2) 0 0
        (mul_one _) (mul_one _)) s hs t).support, ∀ i, (e i).natAbs ≤ bound :=
  gpvSamplePre_not_bounded (by decide) _ s hs t bound

/-- Finite quantizer witness on `{0, 1} : Finset (Fin 2)` with `N = 8`: quantized support stays
within `{0, 1}` and total-variation closeness bound `(2 : ℝ) / 8` holds. -/
example :
    let S : Finset (Fin 2) := {0, 1}
    let p : PMF (Fin 2) := PMF.pure 0
    have hp : p.support ⊆ (S : Set (Fin 2)) := by
      intro x hx
      simp only [p, PMF.support_pure, Set.mem_singleton_iff] at hx
      simp [S, hx]
    (ProbComp.eval (gpvQuantizePMF S p hp 0 (by simp [S]) 8 (by decide))).support ⊆
        (S : Set (Fin 2)) ∧
      CloseTo p (ProbComp.eval (gpvQuantizePMF S p hp 0 (by simp [S]) 8 (by decide)))
        (ENNReal.ofReal ((S.card : ℝ) / (8 : ℝ))) := by
  intro S p hp
  exact ⟨gpvSupport_quantizePMF_subset S p hp 0 (by simp [S]) 8 (by decide),
    gpvCloseTo_quantizePMF S p hp 0 (by simp [S]) 8 (by decide)⟩

/-- Concrete decomposed closeness witness for `gpvMPTrapdoor.samplePre` against
`gpvCosetGaussian`. -/
example (s : ℝ) (hs : 0 < s)
    {A : Matrix (Fin (1 + 1 * 2)) (Fin 1) (ZMod (2 ^ 2))}
    {Abar : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))}
    {R : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ}
    (hkeys : (A, (Abar, R)) ∈
      (ProbComp.eval (gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs).trapGen).support)
    (u : Fin 1 → ZMod (2 ^ 2)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin (1 + 1 * 2), ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖InnerProductSpace.gramSchmidt ℝ
        (gpvMPFullBasis Abar R (mul_one _) (mul_one _)).vecs i‖) :
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))) R u
    let T := gpvMPFullBasis Abar R (mul_one _) (mul_one _)
    CloseTo (ProbComp.eval ((gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs).samplePre (Abar, R) u))
      (gpvCosetGaussian A s hs t)
      (ENNReal.ofReal (((2 * 2 + 1 : ℕ) ^ (1 + 1 * 2) : ℝ) / (16 : ℝ)) +
        (gpvSamplePre T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ 2}ᶜ +
        ENNReal.ofReal (((1 + ε) / (1 - ε)) ^ (1 + 1 * 2) - 1)) :=
  gpvMPTrapdoor_samplePre_closeTo_cosetGaussian 1 1 2 1 2 16 (by decide) s hs (by decide)
    hkeys u ε hε0 hε1 hη

end
