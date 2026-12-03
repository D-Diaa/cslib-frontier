/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ClampedDefault

/-!
# Digits of an updated entry of a compressed row

The entry update uses the exact threshold and the default before clamping. The same
expression computes either coordinate by receiving zero as the default's second signal.
A fixed factor of sixty-four keeps the intermediates normalized. The shift-and-clamp
procedure converts the result to the next state's unit.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.RowCompression Cslib.SignedDigitStream Cslib.StreamArithmetic

/-- The streams for one compression update. -/
inductive EntryUpdateInput where
  /-- Half the entry size, in the input unit. -/
  | halfSize
  /-- The exact threshold in the input unit. -/
  | threshold
  /-- The requested coordinate in the input unit. -/
  | coordinate
  /-- The requested coordinate of the next default, in four times the input unit. -/
  | quarterDefault
  deriving DecidableEq

/-- One entry update in sixty-four times the input unit. -/
@[expose] def entryUpdateExpr : NumExpr EntryUpdateInput :=
  let excess := NumExpr.maximum (.add 0 1 (.leaf .halfSize) (.neg (.leaf .threshold))) (.const 0 1)
  let rad := NumExpr.mul (.const 7 8) excess
  let def32 := NumExpr.mul (.const 1 8) (.leaf .quarterDefault)
  let disp := NumExpr.add 0 1 (.mul (.const 1 16) (.leaf .coordinate))
    (.neg (.mul (.const 1 4) (.leaf .quarterDefault)))
  .add 0 1 (.maximum (.neg rad) (.minimum disp rad)) def32

/-- The expression fits a numeric call band with zero outer places. -/
theorem entryUpdateExpr_shape :
    entryUpdateExpr.NoReciprocal ∧ entryUpdateExpr.height < 32 := by
  simp [entryUpdateExpr, NumExpr.NoReciprocal, NumExpr.height]

private theorem entryUpdateExpr_valid (a : EntryUpdateInput → ℝ)
    (h : ∀ i, |a i| ≤ 1) : entryUpdateExpr.Valid a := by
  have hexcess := NumExpr.valid_halfAdd (a := a) (x := .leaf .halfSize)
    (y := .neg (.leaf .threshold)) (h .halfSize) (h .threshold)
  have hc : ∀ p q : ℕ, p ≤ q → 0 < q → (NumExpr.const p q).Valid a := fun _ _ hp hq => ⟨hp, hq⟩
  have hrad : (NumExpr.mul (.const 7 8)
      (.maximum (.add 0 1 (.leaf .halfSize) (.neg (.leaf .threshold))) (.const 0 1))).Valid a :=
    ⟨hc 7 8 (by decide) (by decide), hexcess, hc 0 1 (by decide) (by decide)⟩
  have hdisp := NumExpr.valid_halfAdd (a := a)
    (x := .mul (.const 1 16) (.leaf .coordinate))
    (y := .neg (.mul (.const 1 4) (.leaf .quarterDefault)))
    ⟨hc 1 16 (by decide) (by decide), h .coordinate⟩
    ⟨hc 1 4 (by decide) (by decide), h .quarterDefault⟩
  exact NumExpr.valid_halfAdd (a := a) ⟨hrad, hdisp, hrad⟩
    ⟨hc 1 8 (by decide) (by decide), h .quarterDefault⟩

private theorem entryUpdateExpr_value (a : EntryUpdateInput → ℝ) {U u z : ℝ}
    (hU : 0 ≤ U) (w : Fin 2 → ℝ) (ν : Fin 2)
    (hsize : 2 * U * a .halfSize = entrySize w) (hthreshold : U * a .threshold = u)
    (hcoord : U * a .coordinate = w ν) (hdefault : 4 * U * a .quarterDefault = defaultEntry z ν) :
    64 * U * entryUpdateExpr.eval a = updateEntry u z w ν := by
  let rad := (7 / 8 : ℝ) * max (1 / 2 * (a .halfSize - a .threshold)) 0
  let disp := (a .coordinate / 16 - a .quarterDefault / 4) / 2
  let def32 := a .quarterDefault / 8
  let clipped := max (-rad) (min disp rad)
  have heval : entryUpdateExpr.eval a = (clipped + def32) / 2 := by
    simp only [entryUpdateExpr, NumExpr.eval, pow_zero, pow_one, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_div, rad, disp, def32, clipped, sub_eq_add_neg]
    ring_nf
  have hrad : 32 * U * rad = radius u w := by
    dsimp only [rad]
    rw [radius, ← mul_assoc, show 32 * U * (7 / 8) = 7 * (4 * U) by ring, mul_assoc,
      mul_max_of_nonneg _ _ (by positivity), mul_zero, ← mul_assoc (4 * U),
      show 4 * U * (1 / 2) = 2 * U by ring, mul_sub, hsize, mul_assoc, hthreshold]
  have hdisp : 32 * U * disp = w ν - defaultEntry z ν := by
    dsimp only [disp]
    calc
      _ = U * a .coordinate - 4 * U * a .quarterDefault := by ring
      _ = _ := by rw [hcoord, hdefault]
  have hdef32 : 32 * U * def32 = defaultEntry z ν := by
    dsimp only [def32]
    rw [show 32 * U * (a .quarterDefault / 8) = 4 * U * a .quarterDefault by ring, hdefault]
  have hpos : 0 ≤ 32 * U := by positivity
  rw [heval, show 64 * U * ((clipped + def32) / 2) = 32 * U * clipped + 32 * U * def32 by ring]
  dsimp only [clipped]
  rw [mul_max_of_nonneg _ _ hpos, mul_min_of_nonneg _ _ hpos, mul_neg,
    hrad, hdisp, hdef32, updateEntry, add_comm]

namespace RetentionInputDigits

variable {ι : Type} (x : RetentionInputDigits ι)

/-- Streams for a coordinate of the update before clamping. -/
@[expose] noncomputable def entryUpdateOperand (floor : ℕ → Dig)
    (pos : ℕ → Option ι) (n K count : ℕ)
    (coordinate : Fin 2 → ℕ → Dig) (ν : Fin 2) : EntryUpdateInput → ℕ → Dig
  | .halfSize => halfSizeDigits coordinate
  | .threshold => x.thresholdDigits floor pos n count
  | .coordinate => coordinate ν
  | .quarterDefault =>
    if ν = 0 then x.defaultQuarterDigits floor pos n K count else fun _ => zeroDig

/-- The arithmetic digit read by the shift procedure. -/
@[expose]
noncomputable def entryUpdateDigits (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count : ℕ)
    (y : ι) (ν : Fin 2) (t : ℕ) : Dig :=
  NumCtx.dig (x.entryUpdateOperand floor pos n K count (x.entry y) ν)
    ⟨.main entryUpdateExpr, t, 0⟩

/-- The updated coordinate in the group's clamp unit. -/
@[expose]
noncomputable def clampedEntryDigits (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count d : ℕ)
    (y : ι) (ν : Fin 2) : ℕ → Dig :=
  shiftClipDigit (3 * d + 7) (x.entryUpdateDigits floor pos n K count y ν)

/-- The digit stream, after clamping, agrees with the next compression state. -/
theorem clampedEntryDigits_value (floor : ℕ → Dig)
    {mask : Finset ι} {Δ : ℕ → ι → Fin 2 → ℝ} (X : CandidateRow mask Δ)
    {n K : ℕ → ℕ} {ρ : ℕ → ℝ} {M j : ℕ} (b : ℕ)
    (hj : j < groups M) (hn : ∀ i, 0 < n i) (hK : ∀ i, 0 < K i)
    (ht : ∀ i < j, X.Tests n K ρ (clampRange b M) i)
    (hΔ : ∀ y i, |Δ j y i| ≤ clampRange b M j) (hρ : |ρ j| ≤ 1)
    (y : ι) (ν : Fin 2) :
    let d := dyadicSlack (groups M) j
    let U : ℝ := 2 ^ retentionInputExp b d
    let R := clampRange b M
    let w := CandidateRow.input mask n K ρ R Δ j
    let z := (CandidateRow.state mask n K ρ R Δ j).defaultValue
    (∀ y i, U * streamVal (fun t => (x.entry y i t).val) = w y i) →
    U * streamVal (fun t => (x.oldDefault t).val) = z →
    U * streamVal (fun t => (floor t).val) = ρ j →
    R j * streamVal (fun t =>
      (x.clampedEntryDigits floor (X.repPos n j) (n j) (K j) (X.count n j) d y ν t).val) =
        (CandidateRow.state mask n K ρ R Δ (j + 1)).row y ν := by
  intro d U R w z hw hz hfloor
  have hU : 0 < U := by dsimp only [U]; positivity
  have hR (i : ℕ) : 0 ≤ R i := by unfold R clampRange; positivity
  obtain ⟨hwB, hzB, hfloorB⟩ := retentionInput_bounds (mask := mask) (n := n) (K := K) b hj hΔ hρ
  have hnorm {unit v r : ℝ} (hu : 0 < unit) (h : unit * v = r) (hb : |r| ≤ unit) : |v| ≤ 1 := by
    rw [← h, abs_mul, abs_of_pos hu] at hb
    exact (mul_le_mul_iff_right₀ hu).mp (by simpa only [one_mul, mul_comm unit] using hb)
  have he y i := hnorm hU (hw y i) (hwB y i)
  obtain ⟨hu1, hthreshold⟩ := x.thresholdDigits_spec hU he hw floor X hn hR ht rfl hz hfloor
    (hnorm hU hz hzB) (hnorm hU hfloor hfloorB)
  obtain ⟨hd1, hdefault⟩ := x.defaultQuarterDigits_spec floor X b hj hn hK ht hΔ hρ hw hz hfloor
  have hsize := x.compareSize_value hU he hw y
  have hs1 := hnorm (unit := 2 * U) (by positivity) hsize (by
    rw [abs_of_nonneg (entrySize_nonneg _), entrySize]
    exact (max_le (hwB y 0) (hwB y 1)).trans (by linarith))
  let operand := x.entryUpdateOperand floor (X.repPos n j) (n j) (K j) (X.count n j) (x.entry y) ν
  let a i := streamVal fun t => (operand i t).val
  let next := newDefault mask (n j) (K j) (ρ j) z w
  have hdef : |a .quarterDefault| ≤ 1 ∧ 4 * U * a .quarterDefault = defaultEntry next ν := by
    dsimp only [a, operand, entryUpdateOperand]
    by_cases h : ν = 0
    · simpa only [h, ↓reduceIte, defaultEntry, next] using And.intro hd1 hdefault
    · simp [h, defaultEntry, zeroDig, streamVal]
  have hv : entryUpdateExpr.Valid a := entryUpdateExpr_valid a fun i => by
    cases i
    · exact hs1
    · exact hu1
    · exact he y ν
    · exact hdef.1
  let str := x.entryUpdateDigits floor (X.repPos n j) (n j) (K j) (X.count n j) y ν
  have hpow : R j * (2 : ℝ) ^ (3 * d + 7) = 64 * U := by
    change (2 : ℝ) ^ (b + 3 * d) * 2 ^ (3 * d + 7) = 64 * 2 ^ (b + 6 * d + 1)
    rw [show (64 : ℝ) = 2 ^ (6 : ℕ) by norm_num, ← pow_add, ← pow_add]
    congr 1
    omega
  have hscaled : R j * (2 : ℝ) ^ (3 * d + 7) * streamVal (fun t => (str t).val) =
      update mask (n j) (K j) (ρ j) z w y ν := by
    rw [hpow]
    change 64 * U * streamVal (fun t => (NumCtx.dig operand ⟨.main entryUpdateExpr, t, 0⟩).val) = _
    rw [NumExpr.streamVal_dig _ hv]
    exact entryUpdateExpr_value a hU.le (w y) ν hsize hthreshold (hw y ν) hdef.2
  exact shiftClipDigit_value_mul (input := str) _ (hR j) hscaled

open Turing.MultiTapeTM in
/-- The shift procedure reads the update expression's digits and returns the clamped coordinate
with the caller's state restored. -/
theorem run_clampedEntryDigits (floor : ℕ → Dig) (pos : ℕ → Option ι) (n K count d t : ℕ)
    (y : ι) (ν : Fin 2) {σ : Type} {oracle : Option ℕ → σ → Dig × σ} {s : σ}
    (hread : ∀ j ≤ t + 3 * d + 11, oracle (some j) s =
      (x.entryUpdateDigits floor pos n K count y ν j, s))
    (hnoop : (oracle none s).2 = s) :
    (shiftClipProc.script (t, 3 * d + 7)).run oracle s =
      (x.clampedEntryDigits floor pos n K count d y ν t, s) :=
  run_shiftClipProc t (3 * d + 7) (fun j hj => hread j (by omega)) hnoop

end RetentionInputDigits

end Matrix.HierarchyParams.H4RankEnvironment
