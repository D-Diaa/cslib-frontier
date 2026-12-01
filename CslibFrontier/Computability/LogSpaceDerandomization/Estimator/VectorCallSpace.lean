/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Stored vector calls of the estimator

Vector calls store the role, mask exponent, suffix, stage and vector kind separately from
their clock and environment. The source detector of a reconstructed copy row uses its
source role and suffix at the child stage, in the same environment and at the same clock.

## Main results

* `RowCallData.sourceDetectorCall_ofTask`: agreement with the semantic source detector.
* `RowCallData.budget_sourceDetectorCall`: reconstruction in the common register budget.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.Probability Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

private def vecKindEquiv : VecKind ≃ Option ℕ where
  toFun
    | .reward => none
    | .detector i => some i
  invFun
    | none => .reward
    | some i => .detector i
  left_inv k := by cases k <;> rfl
  right_inv k := by cases k <;> rfl

/-- The absent tag for a reward vector, or a present tag followed by a binary detector index. -/
def encVecKind : VecKind ↪ List Bool := vecKindEquiv.toEmbedding.trans (encOption encNat)

/-- The fields of a vector task, with natural representatives for the suffix. -/
structure VecTaskData where
  /-- The role of the source cursor. -/
  role : Fin 3
  /-- The exponent of the source mask. -/
  u : ℕ
  /-- The stored suffix of the vertex. -/
  ss : List ℕ
  /-- The hierarchy stage. -/
  stage : ℕ
  /-- The detector index or reward tag. -/
  kind : VecKind

noncomputable section

/-- Frame the role, binary mask exponent, framed binary suffix, binary stage and vector kind. -/
enc_structure encVecTaskData : VecTaskData where
  role : (encRole 3), u : encNat, ss : (encList encNat), stage : encNat, kind : encVecKind

/-- Store a semantic task using the natural representatives of its suffix symbols. -/
def VecTaskData.ofTask {P : ℕ} (v : VecTask P) : VecTaskData :=
  ⟨v.role, v.u, v.ss.map ZMod.val, v.stage, v.kind⟩

/-- The reconstructed arguments of a vector digit request. The cursor and place are inherited. -/
structure VecCallData where
  /-- The vector task. -/
  task : VecTaskData
  /-- The table budget of the request. -/
  clock : ℕ
  /-- The environment for the vector. -/
  environment : EnvData 3

/-- Frame the task and binary clock before the environment. -/
enc_structure encVecCallData : VecCallData where
  task : encVecTaskData, clock : encNat, environment : (encEnvData 3)

/-- Use the source of the row at its own stage and retain the clock and environment. -/
def RowCallData.sourceDetectorCall {m : ℕ} (r : RowCallData m) (i : ℕ) : VecCallData where
  task := ⟨r.task.frame.source, r.task.stage, r.task.frame.ss, r.task.stage, .detector i⟩
  clock := r.clock
  environment := r.environment

/-- The reconstructed call stores precisely the source detector of the row's frame and stage. -/
theorem RowCallData.sourceDetectorCall_ofTask
    {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]
    (τ : RowTask P HP) (clock port i : ℕ) (σ : Environment P 3) :
    (⟨.ofTask τ, clock, ofEnv σ, port⟩ : RowCallData HP.m).sourceDetectorCall i =
      ⟨.ofTask (sourceDetector τ.frame τ.stage i), clock, ofEnv σ⟩ := by
  simp only [sourceDetectorCall, VecTaskData.ofTask, sourceDetector, RowTaskData.ofTask,
    RowFrameData.ofFrame]

/-- Reconstruct the detector within the current register budget. -/
theorem RowCallData.budget_sourceDetectorCall {m : ℕ} {α : Type} {enc : α ↪ List Bool}
    {S i : α → ℕ} {r : α → RowCallData m}
    (hr : ComputableInSpace r enc encRowCallData S) (hi : ComputableInSpace i enc encNat S) :
    ComputableInSpace (fun x => (r x).sourceDetectorCall (i x)) enc encVecCallData S := by
  have ht := encRowCallData_task_budget hr
  have hf := encRowTaskData_frame_budget ht
  have hl := encRowTaskData_stage_budget ht
  have hk : ComputableInSpace (fun x => VecKind.detector (i x)) enc encVecKind S :=
    (budget_optionSome hi).of_enc_eq fun _ => rfl
  exact encVecCallData_mk_budget
    (encVecTaskData_mk_budget (encRowFrameData_source_budget hf) hl (encRowFrameData_ss_budget hf)
      hl hk) (encRowCallData_clock_budget hr) (encRowCallData_environment_budget hr)

end

end Matrix.HierarchyParams.H4RankEnvironment
