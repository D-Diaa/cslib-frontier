/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RetentionDigits
public import CslibFrontier.Computability.StreamArithmetic.ShiftClipProc

/-!
# Digits of a compressed row's new default

The default uses the same threshold as retention and an order statistic of the
representatives' first signals. The arithmetic expression computes one quarter of
the result in the input unit, so even three times the threshold fits at an
intermediate node. Shift and clamp then give the digits in the current group unit.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic

/-- The streams needed to update the default of a compression group. -/
inductive DefaultDigitInput where
  /-- The old default in the input unit. -/
  | oldDefault
  /-- The exact threshold, before adding the retention comparison's buffer. -/
  | threshold
  /-- The zero-padded rank of the first signals. -/
  | firstRank
  deriving DecidableEq

/-- The default formula in four times the input unit. -/
@[expose] def defaultQuarterExpr : NumExpr DefaultDigitInput :=
  let u : NumExpr DefaultDigitInput := .leaf .threshold
  let z := NumExpr.maximum (.leaf .oldDefault) (.leaf .firstRank)
  .maximum (.mul (.const 1 4) u) (.minimum (.mul (.const 1 4) z) (.mul (.const 3 4) u))

/-- The expression fits a numeric call band with zero outer places. -/
theorem defaultQuarterExpr_shape :
    defaultQuarterExpr.NoReciprocal ∧ defaultQuarterExpr.height < 32 := by
  simp [defaultQuarterExpr, NumExpr.NoReciprocal, NumExpr.height]

namespace RetentionInputDigits

variable {ι : Type} (x : RetentionInputDigits ι)

/-- The leaf streams of the default expression. -/
@[expose] noncomputable def defaultOperand (floor : ℕ → Dig)
    (pos : ℕ → Option ι) (n K count : ℕ) :
    DefaultDigitInput → ℕ → Dig
  | .oldDefault => x.oldDefault
  | .threshold => x.thresholdDigits floor pos n count
  | .firstRank => rankDigits K count (x.firstRankOperand pos)

/-- The unclamped default in four times the input unit. The entry update uses these
digits before clamping the next state. -/
@[expose] noncomputable def defaultQuarterDigits (floor : ℕ → Dig)
    (pos : ℕ → Option ι) (n K count t : ℕ) :
    Dig :=
  NumCtx.dig (x.defaultOperand floor pos n K count) ⟨.main defaultQuarterExpr, t, 0⟩

/-- The new default in the clamp unit. The shift accounts for both the change of unit and the
quarter factor used for intermediate values. -/
@[expose]
noncomputable def clampedDefaultDigits (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count d : ℕ) :
    ℕ → Dig :=
  shiftClipDigit (3 * d + 3) (x.defaultQuarterDigits floor pos n K count)

/-- The default expression gives the unclamped next default from the representatives
certified by the earlier retention tests. -/
theorem defaultQuarterDigits_spec (floor : ℕ → Dig)
    {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {M j : ℕ} (b : ℕ)
    (hj : j < groups M) (hn : ∀ i, 0 < n i) (hK : ∀ i, 0 < K i)
    (ht : ∀ i < j, X.Tests n K ρ (clampRange b M) i)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1) :
    let d := dyadicSlack (groups M) j
    let U : ℝ := 2 ^ retentionInputExp b d
    let R := clampRange b M
    let w := CandidateRow.input mask n K ρ R Δ j
    let z := (CandidateRow.state mask n K ρ R Δ j).defaultValue
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) = w y i) →
    U * streamVal (fun t => (x.oldDefault t).val) = z →
    U * streamVal (fun t => (floor t).val) = ρ j →
    let value := streamVal (fun t =>
      (x.defaultQuarterDigits floor (X.repPos n j) (n j) (K j) (X.count n j) t).val)
    |value| ≤ 1 ∧ 4 * U * value = newDefault mask (n j) (K j) (ρ j) z w := by
  intro d U R w z hw hz hfloor
  have hU : 0 < U := by dsimp only [U]; positivity
  have hR (i : ℕ) : 0 ≤ R i := by unfold R clampRange; positivity
  obtain ⟨hwB, hzB, hfloorB⟩ := retentionInput_bounds (mask := mask) (n := n) (K := K) b hj hΔ hρ
  have hnorm {v r : ℝ} (h : U * v = r) (hb : |r| ≤ U) : |v| ≤ 1 := by
    rw [← h, abs_mul, abs_of_pos hU] at hb
    exact (mul_le_mul_iff_right₀ hU).mp (by simpa only [one_mul, mul_comm U] using hb)
  have he y i := hnorm (hw y i) (hwB y i)
  have hz1 := hnorm hz hzB
  have hf1 := hnorm hfloor hfloorB
  obtain ⟨hu1, hth⟩ :=
    x.thresholdDigits_spec hU he hw floor X hn hR ht rfl hz hfloor hz1 hf1
  obtain ⟨hK1, hfirst⟩ := x.firstRankDigits_spec hU he hw (X.repPos n j) (K j) (X.count n j)
  let operand := x.defaultOperand floor (X.repPos n j) (n j) (K j) (X.count n j)
  let a o := streamVal fun t => (operand o t).val
  have hquarterConst : (NumExpr.const 1 4).Valid a := ⟨by decide, by decide⟩
  have hlargeConst : (NumExpr.const 3 4).Valid a := ⟨by decide, by decide⟩
  have hvalid : defaultQuarterExpr.Valid a :=
    ⟨⟨hquarterConst, hu1⟩, ⟨⟨hquarterConst, hz1, hK1⟩, ⟨hlargeConst, hu1⟩⟩⟩
  let u := CandidateRow.thresholdAt mask n K ρ R Δ j
  let first := Finset.kthLargest (K j) (Finset.range (X.count n j))
    (PosList.guarded (X.repPos n j) (fun y => w y 0))
  let next := max u (min (max z first) (3 * u))
  have hcalc : 4 * U * defaultQuarterExpr.eval a = next := by
    simp only [defaultQuarterExpr, NumExpr.eval, Nat.cast_one, Nat.cast_ofNat]
    have hpos : 0 ≤ 4 * U := by positivity
    rw [mul_max_of_nonneg _ _ hpos, mul_min_of_nonneg _ _ hpos]
    have hquarter (v : ℝ) : 4 * U * (1 / 4 * v) = U * v := by ring
    rw [hquarter, hquarter, mul_max_of_nonneg _ _ hU.le,
      show 4 * U * (3 / 4 * a .threshold) = 3 * (U * a .threshold) by ring]
    change max _ (min (max _ _) _) = _
    rw [show U * a .threshold = u from hth, show U * a .oldDefault = z from hz,
      show U * a .firstRank = first from hfirst]
  have hnext : newDefault mask (n j) (K j) (ρ j) z w = next :=
    (X.posList_reps (X.posList hn hR j ht)).newDefault_eq
      (clampedIterate_default_nonneg le_rfl (fun i _ => hR i)) (hK j)
  dsimp only [defaultQuarterDigits]
  rw [NumExpr.streamVal_dig _ hvalid]
  exact ⟨NumExpr.abs_eval_le_one hvalid, hcalc.trans hnext.symm⟩

/-- The default digit stream gives precisely the default of the next clamped state. -/
theorem clampedDefaultDigits_value (floor : ℕ → Dig)
    {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {M j : ℕ} (b : ℕ)
    (hj : j < groups M) (hn : ∀ i, 0 < n i) (hK : ∀ i, 0 < K i)
    (ht : ∀ i < j, X.Tests n K ρ (clampRange b M) i)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1) :
    let d := dyadicSlack (groups M) j
    let U : ℝ := 2 ^ retentionInputExp b d
    let R := clampRange b M
    let w := CandidateRow.input mask n K ρ R Δ j
    let z := (CandidateRow.state mask n K ρ R Δ j).defaultValue
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) = w y i) →
    U * streamVal (fun t => (x.oldDefault t).val) = z →
    U * streamVal (fun t => (floor t).val) = ρ j →
    R j * streamVal (fun t =>
      (x.clampedDefaultDigits floor (X.repPos n j) (n j) (K j) (X.count n j) d t).val) =
        (CandidateRow.state mask n K ρ R Δ (j + 1)).defaultValue := by
  intro d U R w z hw hz hfloor
  have hR : 0 ≤ R j := by unfold R clampRange; positivity
  have hpow : R j * (2 : ℝ) ^ (3 * d + 3) = 4 * U := by
    change (2 : ℝ) ^ (b + 3 * d) * 2 ^ (3 * d + 3) = 4 * 2 ^ (b + 6 * d + 1)
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← pow_add, ← pow_add]
    congr 1
    omega
  let quarter := x.defaultQuarterDigits floor (X.repPos n j) (n j) (K j) (X.count n j)
  let next := newDefault mask (n j) (K j) (ρ j) z w
  have hquarter : R j * (2 : ℝ) ^ (3 * d + 3) * streamVal (fun t => (quarter t).val) = next := by
    rw [hpow]
    exact (x.defaultQuarterDigits_spec floor X b hj hn hK ht hΔ hρ hw hz hfloor).2
  have h := shiftClipDigit_value_mul (input := quarter) _ hR hquarter
  have hnext : 0 ≤ next := newDefault_nonneg
  rw [max_eq_right (le_min (by linarith) (by linarith))] at h
  change _ = min (R j) next
  exact h

open Turing.MultiTapeTM in
/-- The shift procedure reads the quarter-default digits and returns a digit of the clamped
default with the caller's state restored. -/
theorem run_clampedDefaultDigits (floor : ℕ → Dig) (pos : ℕ → Option ι)
    (n K count d t : ℕ) {σ : Type} {oracle : Option ℕ → σ → Dig × σ} {s : σ}
    (hread : ∀ j ≤ t + 3 * d + 7, oracle (some j) s =
      (x.defaultQuarterDigits floor pos n K count j, s))
    (hnoop : (oracle none s).2 = s) :
    (shiftClipProc.script (t, 3 * d + 3)).run oracle s =
      (x.clampedDefaultDigits floor pos n K count d t, s) :=
  run_shiftClipProc t (3 * d + 3) (fun j hj => hread j (by omega)) hnoop

end RetentionInputDigits

end Matrix.HierarchyParams.H4RankEnvironment
