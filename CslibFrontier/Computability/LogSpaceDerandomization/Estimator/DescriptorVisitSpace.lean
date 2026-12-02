/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorTerms
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowTaskSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Environment tests for visiting a descriptor

The source and spectators can be checked before the visit. The terminal check uses the cursor
at the visited endpoint. The environment is moved without reading either cursor.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.RowFrameData

open Cslib Cslib.Probability NormalizedMoments
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace

private def endpointFits (P m k : ℕ) (role : Fin 3) (suffix : List ℕ)
    (w : List (Letter 3)) (σ : EnvData 3) (v : ℕ) : Bool :=
  let L := sideData P k
  let id := identifierData P (modData P (m + 1)) suffix v
  retainsData P L id (σ role) && fitsData P L role id (w.map Letter.wrapped) (σ role)

/-- Test the source and spectators of a word in the stored environment. -/
def sourceFits (F : RowFrameData) (P m : ℕ) (w : List (Letter 3)) (σ : EnvData 3)
    (x : ℕ) : Bool :=
  endpointFits P m F.u F.source F.ss w σ x &&
    restFitsData P F.source F.terminal (w.map Letter.wrapped) σ

/-- Test the visited endpoint in the stored environment. -/
def terminalFits (F : RowFrameData) (P m b : ℕ) (w : List (Letter 3)) (σ : EnvData 3)
    (y : ℕ) : Bool :=
  endpointFits P m b F.terminal F.st w σ y

/-- Test the target of an exact line, at the larger of the row and line exponents. -/
@[expose] def exactTarget (F : RowFrameData) (P m k : ℕ) (σ : EnvData 3) (y : ℕ) : Bool :=
  F.terminalFits P m (max F.a k) [] σ y

/-- Move a stored environment by the word at the given terminal exponent. -/
def move (F : RowFrameData) (P b : ℕ) (w : List (Letter 3)) (σ : EnvData 3) : EnvData 3 :=
  pairMoveData P F.source F.terminal (sideData P F.u) (sideData P b) (w.map Letter.wrapped) σ

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]

/-- Moving stored data from a field environment preserves its canonical representation. -/
theorem move_ofEnv (F : RowFrameData) (b : ℕ) (w : List (Letter 3)) (σ : Environment P 3) :
    F.move P b w (ofEnv σ) = ofEnv
      (pairMove F.source F.terminal (side P F.u) (side P b) (w.map Letter.wrapped) σ) := by
  rw [move, sideData_eq_side, sideData_eq_side, pairMoveData_ofEnv]

private theorem endpointFits_ofEnv (k : ℕ) (role : Fin 3) (ss : List (ZMod P))
    (w : List (Letter 3)) (σ : Environment P 3) (v : ZMod P) :
    endpointFits P HP.m k role (ss.map ZMod.val) w (ofEnv σ) v.val = true ↔
      retainedMask role (side P k) (copyBase P HP) ss σ v ∧
        ChannelFits (side P k) role (CopyPadding.identifier (copyBase P HP) ss v)
          (w.map Letter.wrapped) (σ role) := by
  rw [endpointFits, Bool.and_eq_true, ← val_copyBase (P := P) (HP := HP),
    retainsData_identifierData, sideData_eq_side, identifierData_val]
  exact and_congr_right fun _ => fitsData_ofChannel ..

/-- The stored source test agrees with the source and spectator conditions of a descriptor. -/
theorem sourceFits_ofFrame (F : RowFrame P 3) (w : List (Letter 3)) (σ : Environment P 3)
    (x : ZMod P) :
    (ofFrame F).sourceFits P HP.m w (ofEnv σ) x.val = true ↔
      F.SourceFits (copyBase P HP) (w.map Letter.wrapped) σ x := by
  simp only [sourceFits, Bool.and_eq_true, ofFrame]
  rw [endpointFits_ofEnv (HP := HP), restFitsData, decide_eq_true_eq, RowFrame.SourceFits,
    RowFrame.X, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  simpa only [ofEnv, ZMod.val_zero] using
    (fitsData_ofChannel P j (0 : ZMod P) (w.map Letter.wrapped) (σ j))

/-- The stored terminal test agrees with the terminal condition of a descriptor. -/
theorem terminalFits_ofFrame (F : RowFrame P 3) (b : ℕ) (w : List (Letter 3))
    (σ : Environment P 3) (y : ZMod P) :
    (ofFrame F).terminalFits P HP.m b w (ofEnv σ) y.val = true ↔
      F.TerminalFits (copyBase P HP) b (w.map Letter.wrapped) σ y :=
  endpointFits_ofEnv (HP := HP) b F.terminal F.st w σ y

/-- The runtime target test uses the same mask as the exact line. -/
theorem exactTarget_ofFrame (F : RowFrame P 3) (k : ℕ) (σ : Environment P 3) (y : ZMod P) :
    (ofFrame F).exactTarget P HP.m k (ofEnv σ) y.val = true ↔
      F.Y (copyBase P HP) (max F.a k) σ y := by
  rw [exactTarget, terminalFits_ofFrame (HP := HP)]
  simp [ofFrame, RowFrame.TerminalFits, ChannelFits]

/-- Moving a stored environment agrees with the descriptor's environment move. -/
theorem move_ofFrame (F : RowFrame P 3) (b : ℕ) (w : List (Letter 3)) (σ : Environment P 3) :
    (ofFrame F).move P b w (ofEnv σ) = ofEnv (F.move b (w.map Letter.wrapped) σ) := by
  rw [move_ofEnv]
  rfl

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
  {F : α → RowFrameData} {π b v : α → ℕ} {w : α → List (Letter 3)} {σ : α → EnvData 3}

private theorem budget_endpointFits (m : ℕ) {j : α → Fin 3} {ss : α → List ℕ}
    (hP : ComputableInSpace π enc encNat S) (hb : ComputableInSpace b enc encNat S)
    (hj : ComputableInSpace j enc (encRole 3) S)
    (hs : ComputableInSpace ss enc (encList encNat) S)
    (hw : ComputableInSpace w enc (encWord 3) S)
    (hσ : ComputableInSpace σ enc (encEnvData 3) S)
    (hv : ComputableInSpace v enc encNat S) :
    ComputableInSpace (fun x => endpointFits (π x) m (b x) (j x) (ss x) (w x) (σ x) (v x))
      enc encBool S := by
  have hL := budget_sideData hP hb
  have hid := budget_identifierData hP (budget_modData hP (budget_const (m + 1))) hs hv
  have hc := budget_channel hj hσ
  exact budget_boolAnd (budget_retainsData hP hL hid hc) (budget_fitsData hP hL hid hj hw hc)

/-- Testing the source and spectators stays within the common register budget. -/
theorem budget_sourceFits (m : ℕ) (hF : ComputableInSpace F enc encRowFrameData S)
    (hP : ComputableInSpace π enc encNat S) (hw : ComputableInSpace w enc (encWord 3) S)
    (hσ : ComputableInSpace σ enc (encEnvData 3) S) (hv : ComputableInSpace v enc encNat S) :
    ComputableInSpace (fun x => (F x).sourceFits (π x) m (w x) (σ x) (v x)) enc encBool S :=
  let hs := encRowFrameData_source_budget hF
  budget_boolAnd (budget_endpointFits m hP (encRowFrameData_u_budget hF) hs
    (encRowFrameData_ss_budget hF) hw hσ hv)
    (budget_restFitsData hP hs (encRowFrameData_terminal_budget hF) hw hσ)

/-- Testing the visited endpoint stays within the common register budget. -/
theorem budget_terminalFits (m : ℕ) (hF : ComputableInSpace F enc encRowFrameData S)
    (hP : ComputableInSpace π enc encNat S) (hb : ComputableInSpace b enc encNat S)
    (hw : ComputableInSpace w enc (encWord 3) S) (hσ : ComputableInSpace σ enc (encEnvData 3) S)
    (hv : ComputableInSpace v enc encNat S) :
    ComputableInSpace (fun x => (F x).terminalFits (π x) m (b x) (w x) (σ x) (v x)) enc encBool S :=
  budget_endpointFits m hP hb (encRowFrameData_terminal_budget hF) (encRowFrameData_st_budget hF)
    hw hσ hv

/-- The target test used in either direction of an exact move fits the common register budget. -/
theorem budget_exactTarget (m : ℕ) (hF : ComputableInSpace F enc encRowFrameData S)
    (hP : ComputableInSpace π enc encNat S) (hb : ComputableInSpace b enc encNat S)
    (hσ : ComputableInSpace σ enc (encEnvData 3) S) (hv : ComputableInSpace v enc encNat S) :
    ComputableInSpace (fun x => (F x).exactTarget (π x) m (b x) (σ x) (v x)) enc encBool S :=
  budget_terminalFits m hF hP (budget_childUsage hF hb) (budget_const []) hσ hv

/-- Moving the stored environment stays within the common register budget. -/
theorem budget_move (hF : ComputableInSpace F enc encRowFrameData S)
    (hP : ComputableInSpace π enc encNat S) (hb : ComputableInSpace b enc encNat S)
    (hw : ComputableInSpace w enc (encWord 3) S) (hσ : ComputableInSpace σ enc (encEnvData 3) S) :
    ComputableInSpace (fun x => (F x).move (π x) (b x) (w x) (σ x)) enc (encEnvData 3) S :=
  budget_pairMoveData hP (encRowFrameData_source_budget hF) (encRowFrameData_terminal_budget hF)
    (budget_sideData hP (encRowFrameData_u_budget hF)) (budget_sideData hP hb) hw hσ

end Matrix.HierarchyParams.H4RankEnvironment.RowFrameData
