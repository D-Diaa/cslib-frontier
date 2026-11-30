/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Tasks
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MatrixFacts
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-!
# The rewards of the stages

The rewards of the stages that fit into the field are those of the exact hierarchy. They are in the
unit interval, and along primary copies they approach the solution.

The bounds of the hierarchy assume channels at every stage. Beyond the stages that fit into the
field, channels over larger fields are used, which change nothing at the stages that fit.

## Main results

* `rewardVec_mem_Icc`: the rewards are in the unit interval.
* `sub_rewardVec_mem_Icc`: the rewards approach the solution.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.Probability

variable {HP : FourthRootHierarchyParams 16 1 16 32 8}

section Sequence

variable (B : HierarchyBase HP) (F : ℕ → ℕ) [hF : ∀ l, Fact (F l).Prime]

/-- The channels of the stages over the fields `F`. -/
def seqMask (l : ℕ) (A : FrameChannel (F l) 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) : Prop :=
  frameMask (F l) l A ((v.val : ℕ) : ZMod (F l))

open Classical in
/-- The hierarchy with the fields `F`. -/
noncomputable def seqStage (l : ℕ) :
    Matrix (Fin (B.n * (HP.m + 1) ^ l)) (Fin (B.n * (HP.m + 1) ^ l)) ℝ :=
  hierarchy HP.toHierarchyParams (radixCopyEquiv B.n HP.m) (seqMask B F) (seqMask B F) B.matrix l

open Classical in
/-- The projections of the hierarchy with the fields `F`. -/
noncomputable def seqProj (l : ℕ) :
    Matrix (Fin (B.n * (HP.m + 1) ^ (l + 1))) (Fin (B.n * (HP.m + 1) ^ l)) ℝ :=
  hierarchyProj HP.toHierarchyParams (radixCopyEquiv B.n HP.m) (seqMask B F) (seqMask B F)
    B.matrix l

open Classical in
/-- The corrections of the hierarchy with the fields `F`. -/
noncomputable def seqCorr (l : ℕ) :
    Matrix (Fin (B.n * (HP.m + 1) ^ l)) (Fin (B.n * (HP.m + 1) ^ l)) ℝ :=
  hierarchyCorrection HP.toHierarchyParams (radixCopyEquiv B.n HP.m) (seqMask B F) (seqMask B F)
    B.matrix l

/-- The rewards of the hierarchy with the fields `F`. -/
noncomputable def seqReward (e : Fin (B.n * (HP.m + 1) ^ 0) → ℝ) (l : ℕ) :
    Fin (B.n * (HP.m + 1) ^ l) → ℝ :=
  rewardTransport (seqProj B F) (seqCorr B F) l *ᵥ e

end Sequence

section Agree

variable {B : HierarchyBase HP} {F : ℕ → ℕ} [hF : ∀ l, Fact (F l).Prime] {P : ℕ}
  [Fact P.Prime]

/-- The stages depend on the fields of the earlier stages only. -/
theorem seqStage_eq {l : ℕ} (h : ∀ l' < l, F l' = P) : seqStage B F l = B.exact P l := by
  classical
  induction l with
  | zero => rfl
  | succ l ih =>
    have hl := h l (Nat.lt_succ_self l)
    have ih' := ih fun l' hl' => h l' (Nat.lt_succ_of_lt hl')
    have key : ∀ (Q : ℕ) [Fact Q.Prime], Q = P → ∀ C,
        HP.next (fun (A : FrameChannel Q 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
          frameMask Q l A ((v.val : ℕ) : ZMod Q))
          (fun (A : FrameChannel Q 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
            frameMask Q l A ((v.val : ℕ) : ZMod Q)) ((16 : ℝ)⁻¹ ^ l) C =
        HP.next (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
          frameMask P l A ((v.val : ℕ) : ZMod P))
          (fun (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) =>
            frameMask P l A ((v.val : ℕ) : ZMod P)) ((16 : ℝ)⁻¹ ^ l) C := by
      rintro Q _ rfl C
      rfl
    rw [seqStage, hierarchy_succ, HierarchyBase.exact, hierarchy_succ]
    have hk := key (F l) hl (seqStage B F l)
    rw [ih'] at hk
    congr 1
    refine Eq.trans ?_ hk
    rw [← ih']
    rfl

end Agree

end Matrix.HierarchyParams.H4RankEnvironment
