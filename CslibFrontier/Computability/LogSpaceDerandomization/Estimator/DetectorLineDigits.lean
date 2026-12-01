/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ColumnGateDigits
public import CslibFrontier.Computability.StreamArithmetic.ShiftClipProc

/-!
# Digits of a detector line

A detector line reads an order statistic of the score column. Before
comparison, each score leaves the port-value unit and enters the vector's
unit interval. This shift is exact because a score table is bounded by one.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib Cslib.Probability Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic
open Matrix.FourthRootHierarchyParams Turing.MultiTapeTM

variable {HP : FourthRootHierarchyParams 16 1 16 32 8} {P : ℕ} [Fact P.Prime]

private theorem rowEst_score_mem (p : EstimatorParams) (B : HierarchyBase HP)
    (R : ℕ → Estimates P HP) (M i : ℕ) (v : VecTask P) (σ : Environment P 3) (x y : ZMod P) :
    rowEst p B R M (v.score i) σ x y ∈ Set.Icc 0 1 := by
  let τ := v.score (HP := HP) i
  have hn : τ.detectors.isSome = false := rfl
  by_cases ho : Open p.A M τ.rank τ.frame.a τ.frame.u
  · rw [rowEst, ite_eq_left ho, hn]
    simp only [preTable, VecTask.score, RowTask.masked, Bool.false_eq_true, false_and,
      ↓reduceIte, mul_one, taskTable, rowTable, taskFn]
    exact ⟨mul_nonneg (HP.ϕ_nonneg _) (HP.ρ_nonneg _),
      (mul_le_of_le_one_left (HP.ρ_nonneg _) (HP.ϕ_le_one _)).trans (HP.ρ_le_one _)⟩
  · rw [rowEst, ite_eq_right ho]
    exact ⟨le_rfl, zero_le_one⟩

/-- The rank of the score column after converting the row digits to the vector unit. -/
noncomputable def detectorLineDigits {V : Type} (pos : ℕ → Option V) (read : V → ℕ → Dig)
    (c k count t : ℕ) : Dig :=
  columnRankDigits pos (fun x => shiftClipDigit c (read x)) k count t

noncomputable section

local instance : Fintype Dig := Fintype.ofFinite Dig

/-- Read a predecessor score through the shift and clamp, then restore the target cursor.
An absent rank operand is answered locally. -/
def detectorLineReply {S : Type} {K : ℕ} (c : ℕ)
    (down : ℕ → S → Option (Fin K × S)) (score : ℕ → S → Dig × S) (up : Fin K → S → S)
    (q : Option (ℕ × ℕ)) (s : S) : Dig × S :=
  match q with
  | none => (zeroDig, s)
  | some (i, j) =>
    let scaled (z : S) := (shiftClipProc.script (j, c)).run
      (fun p state => p.elim (zeroDig, state) fun b => score b state) z
    ((ProductVisit.proc K zeroDig).script ()).run
      (ProductVisit.oracle (fun _ => true) (down i) (fun _ => true) scaled up) s

/-- The detector rank procedure returns the specified digit when the predecessor callbacks
implement the list and the row reads restore their source cursor. -/
theorem run_detectorLineDigits {V S : Type} {K : ℕ} {encQ : Option (ℕ × ℕ) ↪ List Bool}
    (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
      fun q => (encPair encNat encNat q).length)
    (pos : ℕ → Option V) (read : V → ℕ → Dig) (c k count t : ℕ) (cursor : S → V)
    (down : ℕ → S → Option (Fin K × S)) (score : ℕ → S → Dig × S) (up : Fin K → S → S)
    (s : S) (hdown : ∀ i, (down i s).map (fun (_, z) => cursor z) = pos i)
    (hscore : ∀ j z, score j z = (read (cursor z) j, z))
    (hup : ∀ {i token z}, down i s = some (token, z) → up token z = s) :
    ((rankProc encDig hQ k).script (t, count)).run (detectorLineReply c down score up) s =
      (detectorLineDigits pos read c k count t, s) := by
  unfold detectorLineDigits
  refine run_columnRankDigits hQ pos (fun x => shiftClipDigit c (read x)) k count t
    (detectorLineReply c down score up) s ?_ rfl ?_
  · intro i j
    apply run_columnScoreDigits pos (fun x => shiftClipDigit c (read x)) cursor
      down _ up i j s (hdown i) _ hup
    intro z
    exact run_shiftClipProc j c (fun b _ => hscore b z) rfl
  · intro x
    rw [shiftClipDigit_value]
    exact abs_shiftClipVal_le_one _ _

end

open Classical in
/-- The order statistic of the listed estimates equals the detector line. The list
covers each nonzero score in the retained source mask, and each score stream uses
the row unit `2 ^ c`. -/
theorem detectorLineDigits_value (B : HierarchyBase HP) (p : EstimatorParams)
    (R : ℕ → Estimates P HP) (M i c : ℕ) (v : VecTask P) (σ : Environment P 3) (y : ZMod P)
    (hkind : v.kind = .detector i) {pos : ℕ → Option (ZMod P)} {count : ℕ}
    (read : ZMod P → ℕ → Dig) (q : Bool × Fin (HP.m + 1)) :
    let score x := rowEst p B R M (v.score i) σ x y
    PosList {x | v.scoreFrame.X (copyBase P HP) σ x} 0
      (fun x => defaultEntry (score x)) count pos →
    (∀ x, (2 : ℝ) ^ c * streamVal (fun t => (read x t).val) = score x) →
    (streamVal fun t => (detectorLineDigits pos read c HP.J count t).val) =
      v.line (rowEst p B R M) (R M).vec (v.weights (R M).vec) q σ y := by
  intro score hpos hread
  rw [VecTask.line, hkind]
  refine columnRankDigits_value _ HP.J_pos hpos (rowEst_score_mem p B R M i v σ · y) ?_
  intro x
  have hx := rowEst_score_mem p B R M i v σ x y
  have hs := shiftClipDigit_value_mul c (R := 1) (input := read x) zero_le_one
    (by simpa only [one_mul] using hread x)
  rw [one_mul, min_eq_right hx.2, max_eq_right (by linarith [hx.1])] at hs
  exact hs

end Matrix.HierarchyParams.H4RankEnvironment
