/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorVisitSpace

/-! # Stored estimator frames -/

open Matrix.HierarchyParams.H4RankEnvironment

private def copy : RowTaskData 3 :=
  (⟨⟨0, 1, 0, 4, 4, [1], [0]⟩, 2, .bin, false⟩ : RowTaskData 3).copy 3 2 3 2

-- The symbol is reduced modulo the field size and inserted before the existing suffix.
example : copy.frame.ss = [0, 1] ∧ copy.frame.st = [2, 0] ∧
    copy.stage = 1 ∧ copy.frame.a = 2 ∧ copy.frame.t = 4 := by decide

private def frame : RowFrameData := ⟨0, 1, 1, 1, 1, [], []⟩

private def env : EnvData 3 :=
  fun role => (fun _ => if role = 1 then 2 else 0, fun _ => 1)

-- The empty word fits the retained source even though the terminal lies outside its mask.
example : frame.sourceFits 3 3 [] env 0 = true ∧
    frame.terminalFits 3 3 1 [] env 0 = false := by decide

-- The exact line still uses the row's narrower mask when its own exponent is zero.
example : frame.terminalFits 3 3 0 [] env 0 = true ∧
    frame.exactTarget 3 3 0 env 0 = false := by decide

-- Both factors meet at role 2. Only the original external endpoints keep their suffixes.
example :
    let τ : RowTaskData 3 := ⟨⟨0, 1, 1, 4, 4, [1], [0]⟩, 2, .bin, false⟩
    let l := τ.left (.corr 0)
    let r := τ.right 1
    l.frame.terminal = 2 ∧ r.frame.source = 2 ∧ l.frame.a = r.frame.u ∧
      l.frame.ss = [1] ∧ l.frame.st = [] ∧ r.frame.ss = [] ∧ r.frame.st = [0] ∧
      r.frame.t = 4 := by decide

-- Correction zero has no left factor. A score uses the preceding pilot correction.
example :
    let τ : RowTaskData 3 := ⟨frame, 2, .corr 0, false⟩
    (τ.resolveLeft 3).isNone = true ∧
      (({ τ with kind := .score 2 } : RowTaskData 3).resolveLeft 3).map (fun left =>
        match left.kind with
        | .pilotCorr i => i
        | _ => 0) = some 1 := by decide
