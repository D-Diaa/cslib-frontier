/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTerms
public import CslibFrontier.Computability.LogSpaceDerandomization.RowCompression.CandidateRow

/-!
# Candidates for an estimator row from numbered terms

`descriptorCandidateRow` uses the endpoints of numbered descriptors to enumerate the candidates
added by each group of the compressed row. The rank mask contains every endpoint, and the
increment vanishes wherever no descriptor ends. The candidate test is supplied separately.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability Cslib.RowCompression NormalizedMoments

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
  {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]

open Classical in
/-- The numbered terms give the candidates of an estimator row, for a supplied retention test. -/
@[expose] noncomputable def descriptorCandidateRow (Q : PortSystem B E N) (p : EstimatorParams)
    (τ : RowTask P HP) (M : ℕ) (σ : Environment P 3) (x : ZMod P) (keep : ℕ → ℕ → Bool) :
    CandidateRow {y | τ.frame.Y (copyBase P HP) τ.frame.a σ y}
      (rowIncrement τ.frame (copyBase P HP) p.walk p.ζ (lineSet p.roof p.pad τ)
        (lineOf B p.roof E τ) (prepEst E τ) M σ x) where
  terms j := descCount HP.m p.walk N (dyadicSlack (groups M) j)
  term j := descPos Q p τ M σ x j
  keep := keep
  mem j e y _ h := mem_filter.mpr ⟨mem_univ _, retained_of_descPos (j := j) h⟩
  cover j y h := by
    by_cases hj : j < groups M
    · exact rowIncrement_eq_zero Q p τ σ x hj y h
    · have hpos : 0 < groups M := Nat.succ_pos _
      have hj₀ : j ≠ 0 := by omega
      have hnow : dyadicSlack (groups M) j = 1 := by
        rw [dyadicSlack, show groups M - (j + 1) = 0 by omega, pow_zero]
      have hprev : dyadicSlack (groups M) (j - 1) = 1 := by
        rw [dyadicSlack, show groups M - ((j - 1) + 1) = 0 by omega, pow_zero]
      funext ν
      simp only [rowIncrement, prefixIncrement, hj₀, ↓reduceIte, hnow, hprev, sub_self,
        Pi.zero_apply]

end Matrix.HierarchyParams.H4RankEnvironment
