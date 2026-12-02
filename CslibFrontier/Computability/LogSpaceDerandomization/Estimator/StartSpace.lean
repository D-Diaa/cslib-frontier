/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DecisionSpace
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.VectorCallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Pi

/-!
# Initial registers for the estimator

The root query uses the input's field modulus, descriptor roof and primary start cursor. Its
vector call uses the reward task, the root clock and the represented environment. The registers
can be computed in space linear in the encoded environment and logarithmic in the input.
-/

public section

open Matrix Matrix.HierarchyParams Matrix.HierarchyParams.H4RankEnvironment
  Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

namespace Cslib.Complexity.PairedTimeLayerFamily

/-- The shared registers and vector call at entry to the estimator. -/
structure StartRegisters where
  /-- The prime modulus of the field. -/
  modulus : ℕ
  /-- The common upper bound on the estimator's descriptor exponents. -/
  roof : ℕ
  /-- The reward task with its clock and environment. -/
  call : VecCallData
  /-- The primary copy of the input's start vertex. -/
  cursor : ℕ

noncomputable section

/-- Frame the binary modulus, binary roof and vector call before the binary cursor. -/
enc_structure encStartRegisters : StartRegisters where
  modulus : encNat, roof : encNat, call : encVecCallData, cursor : encNat

private def decodeEnvironment (code : List ℕ) : EnvData 3 :=
  fun j => (fun i => code.getD (8 * j.val + i.val) 0,
    fun i => code.getD (8 * j.val + 4 + i.val) 0)

private theorem decodeEnvironment_of_code {P : ℕ} (σ : Environment P 3) :
    decodeEnvironment (environmentCode σ) = ofEnv σ := by
  funext j
  exact Prod.ext (funext fun i => getD_environmentCode_column σ j i)
    (funext fun i => getD_environmentCode_frame σ j i)

private theorem decodeEnvironment_inSpace :
    ComputableInSpace decodeEnvironment (encList encNat) (encEnvData 3)
      fun code => (encList encNat code).length := by
  refine pi_linear fun j => budget_prod (pi_linear fun i => ?_) (pi_linear fun i => ?_)
  · exact budget_getD (budget_id (.refl _)) (budget_const (8 * j.val + i.val))
  · exact budget_getD (budget_id (.refl _)) (budget_const (8 * j.val + 4 + i.val))

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc)
  (HP : FourthRootHierarchyParams 16 1 16 32 8) (c : StartParams)

/-- Construct the root registers from an environment code and the original input. Missing
environment coordinates default to zero. -/
def startRegisters (input : List ℕ × α) : StartRegisters :=
  let a := input.2
  let L := F.logSize a
  ⟨F.modulus c a, (1 + c.budget) * L,
    ⟨⟨0, L, [], L, .reward⟩, 8 * c.budget * L, decodeEnvironment input.1⟩,
    F.startCopy HP a⟩

/-- On a represented environment, the registers give the modulus, roof, task, clock,
environment and cursor used by `startEstimate`. -/
theorem startRegisters_of_code (a : α) (σ : Environment (F.modulus c a) 3) :
    F.startRegisters HP c (environmentCode σ, a) =
      ⟨F.modulus c a, (c.toParams (F.logSize a)).roof,
        ⟨VecTaskData.ofTask (startTask (F.modulus c a) (F.logSize a)),
          8 * c.budget * F.logSize a, ofEnv σ⟩,
        F.startCopy HP a⟩ := by
  simp only [startRegisters, decodeEnvironment_of_code, StartParams.toParams, VecTaskData.ofTask,
    startTask, List.map_nil]

/-- The root registers are computed with the original input read-only. -/
theorem startRegisters_inSpace :
    ComputableInSpace (F.startRegisters HP c) (encPair (encList encNat) enc) encStartRegisters
      fun input => (encList encNat input.1).length + Nat.log2 (enc input.2).length := by
  have hinput : ∀ {f : α → ℕ},
      ComputableInSpace f enc encNat (fun a => Nat.log2 (enc a).length) →
      ComputableInSpace (fun input : List ℕ × α => f input.2) (encPair (encList encNat) enc) encNat
        (fun input => (encList encNat input.1).length + Nat.log2 (enc input.2).length) :=
    fun hf => budget_ofInput hf (.refl _) (.of_le fun _ => Nat.le_add_left _ _)
  have hL := hinput F.logSize_inSpace
  have henv := budget_comp_linear decodeEnvironment_inSpace
    (budget_registers (encR := encList encNat) (encA := enc) (.refl _))
  exact encStartRegisters_mk_budget (hinput (F.modulus_inSpace c))
    (budget_natMul (budget_const (1 + c.budget)) hL)
    (encVecCallData_mk_budget
      (encVecTaskData_mk_budget (budget_const 0) hL (budget_const []) hL
        (budget_const VecKind.reward))
      (budget_natMul (budget_const (8 * c.budget)) hL) henv)
    (hinput (F.startCopy_inSpace HP))

end

end Cslib.Complexity.PairedTimeLayerFamily
