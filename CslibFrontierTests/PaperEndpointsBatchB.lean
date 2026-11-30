/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

import CslibFrontier.Cryptanalysis.AddXNORRuns
import CslibFrontier.GameTheory.FairDivision.MMSCodes
import CslibFrontier.GameTheory.FairDivision.MMSChores
import CslibFrontier.GameTheory.FairDivision.MMSAsymptotic
import CslibFrontier.Cryptanalysis.AddXNOR
import CslibFrontier.GameTheory.FairDivision.MMSImpossibility
import Mathlib.Tactic.NormNum

/-! # Regression clients for the fair division and Add/XNOR results -/

open Cslib.FairDivision.MMSImpossibility

-- This concrete allocation attains minimum utility 20, so the bound is sharp.
example : let a : Cslib.FairDivision.MMSImpossibility.Allocation :=
    ![0, 0, 0, 1, 0, 1, 2, 2, 2, 3, 3]
    (fun i => value (agentType i) (bundle a i)) = ![22, 20, 20, 24] := by decide

-- A threshold above 21 fails for every four-way partition, not just the witnesses.
example : ¬ Guarantees true 22 := by
  rw [guarantees_iff]
  decide

open Cslib.Cryptanalysis.AddXNOR

-- Width 5, five operands and four operations; actual full-word average is 3 / 16.
example : averageCorrelation 3 4 = 3 / 16 := by
  rw [averageCorrelation_eq]
  norm_num

-- At width 2 and one operator the exact correlation is 3 / 4.
example : averageCorrelation 0 1 = 3 / 4 := by
  rw [averageCorrelation_eq]
  norm_num

-- Actual full-width addition carries into bit 1; XNOR has its usual word semantics.
example : step false (1#5) (1#5) = 2#5 ∧ step true (1#5) (1#5) = 31#5 := by decide

-- Fixed operators, arbitrary high bits: a length-two addition run annihilates correlation.
example (h : ℕ) : fixedCorrelation h (runs [2, 7]) = 0 := by
  rw [fixedCorrelation_runs]
  norm_num [runFactor, Function.iterate_succ_apply']

-- Signed factors may be negative, unlike an absolute correlation statistic.
example (h : ℕ) : fixedCorrelation h (runs [3, 1]) = -1 / 8 := by
  rw [fixedCorrelation_runs]
  norm_num [runFactor, Function.iterate_succ_apply']

open Cslib.FairDivision.MMSAsymptotic

-- Source parameter k=8, 110 dummy goods: 128 agents and 168 actual items.
example : Fintype.card (Good 8 110) = 168 := by rw [card_goods]

-- A matched pair and a mismatched pair are genuinely distinguished by the model.
example :
    lowWeight 8 (Sum.inl 3) + lowWeight 8 (Sum.inr (Sum.inl 3)) = 1088 ∧
    lowWeight 8 (Sum.inl 3) + lowWeight 8 (Sum.inr (Sum.inl 4)) ≠ 1088 := by decide

-- The parameterized integer valuations and costs are strictly positive on all items.
example (S : Finset (Fin 16)) (g : Good 8 110) :
    0 < goodsValue 8 110 S g ∧ 0 < choreCost 8 110 S g :=
  ⟨goodsValue_pos _ _ (by decide) S g, choreCost_pos _ _ (by decide) S g⟩

-- Source chores instance: the first source partition attains maximum cost 93.
example : let a : Cslib.FairDivision.MMSImpossibility.Allocation :=
    ![0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3]
    (fun i => Cslib.FairDivision.MMSChores.cost (agentType i) (bundle a i)) =
      ![90, 90, 93, 81] := by decide

-- A chores MMS cost cap below 90 is impossible for every complete partition.
example : ¬ Cslib.FairDivision.MMSChores.Caps true 89 := by
  rw [Cslib.FairDivision.MMSChores.caps_iff]
  decide

-- An actual source type (four one-bits out of eight) has exact MMS in both senses.
example (t : ℤ) :
    (Cslib.FairDivision.MMSAsymptotic.Guarantees 8 110 {1, 3, 5, 7, 8, 10, 12, 14} t ↔
      t ≤ 104448) ∧
    (Cslib.FairDivision.MMSAsymptotic.Caps 8 110 {1, 3, 5, 7, 8, 10, 12, 14} t ↔
      104448 ≤ t) := by
  constructor
  · exact Cslib.FairDivision.MMSAsymptotic.guarantees_iff 8 110 _ (by decide) (by decide) t
  · exact Cslib.FairDivision.MMSAsymptotic.caps_iff 8 110 _ (by decide) (by decide) t

-- Z has T-H, not 3T/4; the distinction matters for k greater than one.
example : weight 8 110 (Sum.inr (Sum.inl 0)) = 33728 := by decide

-- The codeword-to-label API discharges the weight invariant for an actual balanced word.
example (t : ℤ) :
    Cslib.FairDivision.MMSAsymptotic.Guarantees 8 110
      (labelSet (fun h => decide (h.val < 4))) t ↔ t ≤ 104448 :=
  balanced_guarantees_iff 110 _ (by decide) (by decide) t

-- The balanced encoder really doubles Hamming distance, including opposite words.
example : Cslib.FairDivision.MMSCodes.balance ![false, true, false] =
    ![false, true, false, true, false, true] := by decide

example : hammingDist
    (Cslib.FairDivision.MMSCodes.balance ![false, true, false])
    (Cslib.FairDivision.MMSCodes.balance ![true, false, true]) = 6 := by decide

-- A full population, rather than an assumed codebook, has a quantified item budget.
example : Fintype.card (Good 1088 63358) = 70976 := by rw [card_goods]
