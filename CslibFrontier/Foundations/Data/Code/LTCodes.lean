/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Basic
public import CslibFrontier.Foundations.Data.Code.LTCodes.Bounds -- shake: keep
public import CslibFrontier.Foundations.Data.Code.LTCodes.Concentration
public import CslibFrontier.Foundations.Data.Code.LTCodes.Coupling
public import CslibFrontier.Foundations.Data.Code.LTCodes.Coverage -- shake: keep
public import CslibFrontier.Foundations.Data.Code.LTCodes.Ensemble
public import CslibFrontier.Foundations.Data.Code.LTCodes.Peeling
public import CslibFrontier.Foundations.Data.Code.LTCodes.Recovery

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import Mathlib.Tactic.Linarith

/-!
# LT Codes: Robust Soliton Distribution and Peeling Decoder Recovery

This hub module re-exports the formalization of Luby Transform (LT) codes [Luby2002] and
establishes the end-to-end Robust Soliton peeling-decoder recovery theorems
(`lt_robustSoliton_recovery`, `lt_robustSoliton_recovery_peel`):

1. **Ideal and Robust Soliton Distributions** (`Basic`, `Bounds`): normalization, overhead bound
   (`robustSoliton_overhead_le`), expected degree bounds (`expectedDegree_robustSoliton_le_log`),
   and Phase 1A/1B/2 release and coverage lower bounds.
2. **Bipartite Peeling Decoder** (`Peeling`): `ltEncode`, `ltPeel`, soundness (`ltPeel_sound`),
   completeness (`ltPeel_complete_iff_ripple_nonempty`), and canonical stopping-set characterization
   (`ltPeelComplete_iff_no_stoppingSet`).
3. **Ensemble, Deferred-Decision Coupling, and Recovery** (`Ensemble`, `Coupling`, `Coverage`,
   `Concentration`, `Recovery`): `ltGraphPMF`, `abstractRipplePMF`, exact coupling
   (`ltGraphPMF_peelFail_eq_abstractRippleFail`), and combined recovery
   (`lt_robustSoliton_recovery`, `lt_robustSoliton_recovery_peel`).

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators ENNReal

/-- **Robust Soliton LT Code Recovery**: drawing `N ≥ β * K` i.i.d. coded symbols from
`robustSolitonPMF` with uniform neighbor subsets yields a bipartite graph `G` on which `ltPeel`
fails to recover all `K` input symbols with probability at most `δ` [Luby2002]. -/
theorem lt_robustSoliton_recovery {K N : ℕ} {R δ : ℝ}
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) (hR8 : 8 ≤ R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    ((ltGraphPMF N (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {G | ¬ ltPeelComplete G}).toReal ≤ δ := by
  rw [ltGraphPMF_peelFail_eq_abstractRippleFail hK]
  set L_final := ⌊R / (4 * Real.log (R / δ))⌋₊
  set P := abstractRipplePMF N hK (robustSolitonPMF hK hδ hδR)
  let Ev : Fin 2 → Set (RippleState K) := fun i =>
    match i with
    | ⟨0, _⟩ => {fin | ∃ s : Fin K, s.val ≤ K - L_final ∧ ¬ (fin.histRipple s).Nonempty}
    | ⟨1, _⟩ => {fin | ∃ s : Fin K, K - L_final < s.val ∧ ¬ (fin.histRipple s).Nonempty}
  have hsub : {fin : RippleState K | ∃ s : Fin K, ¬ (fin.histRipple s).Nonempty} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin 2)), Ev i := by
    intro fin ⟨s, hs⟩
    by_cases hle : s.val ≤ K - L_final
    · exact Set.mem_biUnion (Finset.mem_univ (0 : Fin 2)) ⟨s, hle, hs⟩
    · exact Set.mem_biUnion (Finset.mem_univ (1 : Fin 2)) ⟨s, lt_of_not_ge hle, hs⟩
  have hsplit : (P.toOuterMeasure {fin | ∃ s : Fin K, ¬ (fin.histRipple s).Nonempty}).toReal ≤
      (P.toOuterMeasure (Ev 0)).toReal + (P.toOuterMeasure (Ev 1)).toReal := by
    have hle := (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
      (P.toOuterMeasure.mono hsub)).trans
      (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ Ev)
    rwa [Fin.sum_univ_two] at hle
  have hEarly :=
    abstractRippleFail_early_le (N := N) hK hδ hδR hR8 hlog hRK_log hR_quad hR_lad hN
  have hLate :=
    abstractRippleFail_late_le (N := N) hK hδ hδR hR8 hlog hRK_log hR_lad hN
  dsimp only at hEarly hLate
  linarith

/-- **Robust Soliton LT Code Recovery (Explicit Peeling Decoder Form)**: over any additive
group `[AddCommGroup F]` and input message `x : Fin K → F`, the random Robust Soliton LT code
recovers the exact input vector `x` via `ltPeel (ltEncode G x)` with failure probability at most
`δ` [Luby2002]. -/
theorem lt_robustSoliton_recovery_peel {K N : ℕ} {R δ : ℝ} {F : Type*} [AddCommGroup F]
    (x : Fin K → F)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hδR : δ < R) (hR8 : 8 ≤ R)
    (hlog : 8 ≤ Real.log (R / δ)) (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hR_quad : 20000 * (K : ℝ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R ^ 2)
    (hR_lad : 400000 * Real.log (R / δ) * Real.log (4 * (K : ℝ) ^ 2 / δ) ≤ R)
    (hN : robustSolitonNorm K R δ * (K : ℝ) ≤ (N : ℝ)) :
    ((ltGraphPMF N (robustSolitonPMF hK hδ hδR)).toOuterMeasure
      {G | ¬ ∀ i : Fin K, (ltPeel (ltEncode G x)).recovered i = some (x i)}).toReal ≤ δ := by
  have heq : {G : Fin N → Finset (Fin K) |
        ¬ ∀ i : Fin K, (ltPeel (ltEncode G x)).recovered i = some (x i)} =
      {G | ¬ ltPeelComplete G} := by
    ext G
    simp only [Set.mem_ofPred_eq, not_iff_not]
    rw [← ltPeel_all_isSome_iff_ltPeelComplete G x]
    refine ⟨fun h i => by rw [h i]; rfl, fun h i => ?_⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i)
    rw [hv, ltPeel_sound G x hv]
  rw [heq]
  exact lt_robustSoliton_recovery hK hδ hδR hR8 hlog hRK_log hR_quad hR_lad hN

end Cslib.Code.LTCodes
