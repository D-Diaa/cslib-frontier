/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorSpace
public import CslibFrontier.Computability.StreamArithmetic.NumProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow

/-!
# The coefficient of a descriptor as digits

The magnitude of a descriptor's coefficient accounts for its line scale or preparation
scale, the averaging over its walk, and the change of unit from the port value to the
increment. The grid-mass ratio is computed from two integer sides, and the remaining
factors are powers of two. The sign of a contribution is handled separately.

## Main results

* `midScaleDigit_value` and `budget_midScaleDigit`: the factor of a product midpoint.
* `descriptorScaleDigit_space`: the coefficient digit is a native arithmetic leaf.
* `budget_numberedDescriptorScaleDigit`: compute that digit from the descriptor number and
  the row and group registers.
* `descriptorScaleDigit_value`: the output stream agrees with the coefficient in the
  increment unit, for an admissible descriptor.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Cslib.StreamArithmetic Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInSpace

/-- The local arithmetic inputs for the magnitude of a descriptor's coefficient. -/
structure DescriptorScaleQuery where
  /-- The modulus. -/
  modulus : ℕ
  /-- The row's exponent in the hierarchy. -/
  rowExponent : ℕ
  /-- The exponent of the descriptor's line. -/
  lineExponent : ℕ
  /-- The slack of the descriptor's group. -/
  slack : ℕ
  /-- The number of steps of the descriptor's walk. -/
  steps : ℕ
  /-- Whether the descriptor reads the preparation. -/
  prep : Bool
  /-- The place of the digit. -/
  place : ℕ

/-- A binary modulus, unary exponents, slack and walk length, a preparation tag,
and a unary digit place. -/
enc_structure encDescriptorScaleQuery : DescriptorScaleQuery where
  modulus : encNat, rowExponent : encUnary, lineExponent : encUnary, slack : encUnary,
  steps : encUnary, prep : encBool, place : encUnary

/-- Reconstruct the arithmetic inputs from a descriptor, its task and the digit place. -/
def Desc.scaleQuery {m : ℕ} (D : Desc m) (P a walk M d t : ℕ) : DescriptorScaleQuery where
  modulus := P
  rowExponent := a
  lineExponent := D.exponent a d
  slack := d
  steps := D.steps walk a M d
  prep := (D.line a d).isNone
  place := t

private def numerator (q : DescriptorScaleQuery) : ℕ :=
  if q.prep then 1
  else sideData q.modulus q.rowExponent ^ 4 * 2 ^ (4 * (q.rowExponent - q.lineExponent))

private def denominator (ζBits margin : ℕ) (q : DescriptorScaleQuery) : ℕ :=
  let shift := 4 + margin + 3 * q.slack + 8 * q.steps
  if q.prep then 2 ^ (shift + ζBits)
  else sideData q.modulus (max q.rowExponent q.lineExponent) ^ 4 *
    2 ^ (shift + 4 * (q.lineExponent - q.rowExponent))

/-- The digit of the absolute coefficient. If port values are scaled by `2 ^ c`, use the
clamp exponent constant `c + 4 + margin`. Preparation has scale `(2 ^ ζBits)⁻¹`. -/
def descriptorScaleDigit (ζBits margin : ℕ) (q : DescriptorScaleQuery) : Dig :=
  constDig (numerator q) (denominator ζBits margin q) q.place

/-- The normalized rational coefficient digit is computable within the length of the local
registers. Only the modulus needs binary arithmetic on field-sized numbers. -/
theorem descriptorScaleDigit_space (ζBits margin : ℕ) :
    ComputableInSpace (descriptorScaleDigit ζBits margin) encDescriptorScaleQuery encDig
      fun x => (encDescriptorScaleQuery x).length := by
  let base := budget_id (enc := encDescriptorScaleQuery) (BigOLe.refl _)
  have hP := encDescriptorScaleQuery_modulus_budget base
  have haU := encDescriptorScaleQuery_rowExponent_budget base
  have hkU := encDescriptorScaleQuery_lineExponent_budget base
  have hdU := encDescriptorScaleQuery_slack_budget base
  have hsU := encDescriptorScaleQuery_steps_budget base
  have htU := encDescriptorScaleQuery_place_budget base
  have ha := budget_unaryToNat haU
  have hk := budget_unaryToNat hkU
  have hd := budget_unaryToNat hdU
  have hs := budget_unaryToNat hsU
  have hab : (fun q : DescriptorScaleQuery => q.rowExponent) ≼
      fun q => (encDescriptorScaleQuery q).length := by
    simpa only [encUnary_apply, List.length_replicate] using haU.length_le
  have hkb : (fun q : DescriptorScaleQuery => q.lineExponent) ≼
      fun q => (encDescriptorScaleQuery q).length := by
    simpa only [encUnary_apply, List.length_replicate] using hkU.length_le
  have hdb : (fun q : DescriptorScaleQuery => q.slack) ≼
      fun q => (encDescriptorScaleQuery q).length := by
    simpa only [encUnary_apply, List.length_replicate] using hdU.length_le
  have hsb : (fun q : DescriptorScaleQuery => q.steps) ≼
      fun q => (encDescriptorScaleQuery q).length := by
    simpa only [encUnary_apply, List.length_replicate] using hsU.length_le
  have ho₀ := budget_natMul (budget_const 4) (budget_natSub ha hk)
  have ho₁ := budget_natMul (budget_const 4) (budget_natSub hk ha)
  have ho₀b : (fun q : DescriptorScaleQuery => 4 * (q.rowExponent - q.lineExponent)) ≼
      fun q => (encDescriptorScaleQuery q).length :=
    .const_mul 4 (.trans (.of_le fun _ => Nat.sub_le ..) hab)
  have ho₁b : (fun q : DescriptorScaleQuery => 4 * (q.lineExponent - q.rowExponent)) ≼
      fun q => (encDescriptorScaleQuery q).length :=
    .const_mul 4 (.trans (.of_le fun _ => Nat.sub_le ..) hkb)
  have hshift := budget_natAdd (budget_natAdd (budget_const (4 + margin))
    (budget_natMul (budget_const 3) hd)) (budget_natMul (budget_const 8) hs)
  have hshiftb : (fun q : DescriptorScaleQuery => 4 + margin + 3 * q.slack + 8 * q.steps) ≼
      fun q => (encDescriptorScaleQuery q).length :=
    .add (.add (.const (4 + margin) _) (.const_mul 3 hdb)) (.const_mul 8 hsb)
  have hmax : ComputableInSpace (fun q => max q.rowExponent q.lineExponent)
      encDescriptorScaleQuery encNat fun q => (encDescriptorScaleQuery q).length := by
    refine (budget_ite (budget_natLe ha hk) hk ha).of_enc_eq fun q => ?_
    by_cases h : q.rowExponent ≤ q.lineExponent
    · simp [h]
    · simp [h, max_eq_left (le_of_not_ge h)]
  have hprep := encDescriptorScaleQuery_prep_budget base
  have htop : ComputableInSpace numerator encDescriptorScaleQuery encNat
      fun q => (encDescriptorScaleQuery q).length :=
    budget_ite hprep (budget_const 1)
      (budget_natMul (budget_natPow (budget_sideData hP ha) 4) (budget_twoPow ho₀ ho₀b))
  have hbot : ComputableInSpace (denominator ζBits margin) encDescriptorScaleQuery encNat
      fun q => (encDescriptorScaleQuery q).length :=
    budget_ite hprep (budget_twoPow (budget_natAdd hshift (budget_const ζBits))
        (.add hshiftb (.const ζBits _)))
      (budget_natMul (budget_natPow (budget_sideData hP hmax) 4)
        (budget_twoPow (budget_natAdd hshift ho₁) (.add hshiftb ho₁b)))
  exact budget_constDig htop hbot (budget_unaryToNat htU)
    (by simpa only [encUnary_apply, List.length_replicate] using htU.length_le)

/-- Compute the descriptor's coefficient digit in the common register budget. The unary clock
bounds the walk length, and the unary slack bounds the biased offset. The binary frame exponent
and digit place need bounds on their values for the conversion to unary. -/
private theorem budget_descriptorScaleDigit {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {m : ℕ} (walk ζBits margin : ℕ) {D : α → Desc m} {P a M d t : α → ℕ}
    (hD : ComputableInSpace D enc encDesc S)
    (hP : ComputableInSpace P enc encNat S) (ha : ComputableInSpace a enc encNat S)
    (hM : ComputableInSpace M enc encUnary S) (hd : ComputableInSpace d enc encUnary S)
    (ht : ComputableInSpace t enc encNat S) (haSize : a ≼ S) (htSize : t ≼ S)
    (hoffset : ∀ x, (D x).offset ≤ 2 * d x) :
    ComputableInSpace
      (fun x => descriptorScaleDigit ζBits margin
        ((D x).scaleQuery (P x) (a x) walk (M x) (d x) (t x))) enc encDig S := by
  have hdSize : d ≼ S := by
    simpa only [encUnary_apply, List.length_replicate] using hd.length_le
  have hMSize : M ≼ S := by
    simpa only [encUnary_apply, List.length_replicate] using hM.length_le
  have hk := budget_descExponent hD ha (budget_unaryToNat hd)
  have hkSize : (fun x => (D x).exponent (a x) (d x)) ≼ S := by
    refine (BigOLe.of_le (v := fun x => a x + 2 * d x) fun x => ?_).trans
      (haSize.add (.const_mul 2 hdSize))
    exact (Nat.sub_le ..).trans (Nat.add_le_add_left (hoffset x) _)
  have hsteps := budget_descSteps hD (budget_const walk) ha (budget_unaryToNat hM)
    (budget_unaryToNat hd)
  have hstepsSize : (fun x => (D x).steps walk (a x) (M x) (d x)) ≼ S := by
    refine (BigOLe.of_le (v := fun x => 2 * (walk * M x)) fun x => ?_).trans
      (.const_mul 2 (.const_mul walk hMSize))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have hprep : ComputableInSpace (fun x => ((D x).line (a x) (d x)).isNone) enc encBool S :=
    (budget_finite (encC := encBool) (fun κ : DescKind (Fin (m + 1)) => (κ.line 0).isNone)
      (encDesc_kind_budget hD)).of_enc_eq fun x => by
        simp only [Desc.line]
        generalize (D x).kind = κ
        cases κ <;> rfl
  have toUnary : ComputableInSpace id encNat encUnary id := of_inO ComputableInO.natToUnary
  exact budget_comp_linear (descriptorScaleDigit_space ζBits margin)
    (encDescriptorScaleQuery_mk_budget hP (budget_comp (g := id) toUnary ha haSize)
      (budget_comp (g := id) toUnary hk hkSize) hd
      (budget_comp (g := id) toUnary hsteps hstepsSize) hprep
      (budget_comp (g := id) toUnary ht htSize))

/-- Decode the binary descriptor number in a positive-slack group and compute its coefficient
digit. Decoding bounds the biased offset by twice the slack. Only the binary digit place and
frame exponent need separate value bounds. -/
theorem budget_numberedDescriptorScaleDigit {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    (m N walk ζBits margin : ℕ) {i P a M d t : α → ℕ}
    (hi : ComputableInSpace i enc encNat S)
    (hP : ComputableInSpace P enc encNat S) (ha : ComputableInSpace a enc encNat S)
    (hM : ComputableInSpace M enc encUnary S) (hd : ComputableInSpace d enc encUnary S)
    (ht : ComputableInSpace t enc encNat S) (haSize : a ≼ S) (htSize : t ≼ S)
    (hpos : ∀ x, 0 < d x) :
    ComputableInSpace
      (fun x => descriptorScaleDigit ζBits margin
        ((Desc.ofNat m N (d x) (i x)).scaleQuery (P x) (a x) walk (M x) (d x) (t x)))
      enc encDig S :=
  budget_descriptorScaleDigit walk ζBits margin
    (budget_descOfNat m (budget_const N) (budget_unaryToNat hd) hi)
    hP ha hM hd ht haSize htSize fun x => (Nat.mod_lt _ (by have := hpos x; omega)).le

private theorem rate_div_ratio (a k : ℕ) :
    rate k / rate a = (2 : ℝ) ^ (4 * (a - k)) / 2 ^ (4 * (k - a)) := by
  simp only [rate, inv_pow, ← pow_mul, Nat.mul_comm _ 4]
  have h : 4 * a + 4 * (k - a) = 4 * k + 4 * (a - k) := by omega
  field_simp
  rw [← pow_add, ← pow_add, h]

private theorem lineScale_ratio {P : ℕ} [Fact P.Prime] (a k : ℕ) :
    lineScale P a k =
      ((sideData P a : ℝ) ^ 4 * 2 ^ (4 * (a - k))) /
        ((sideData P (max a k) : ℝ) ^ 4 * 2 ^ (4 * (k - a))) := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hmax : (0 : ℝ) < side P (max a k) := by
    exact_mod_cast side_pos P (max a k) (Fact.out : P.Prime).pos
  rw [lineScale, rate_div_ratio, gridMass, gridMass, sideData_eq_side, sideData_eq_side]
  field_simp

private theorem denominator_pos (ζBits margin : ℕ) (q : DescriptorScaleQuery)
    (hP : 0 < q.modulus) : 0 < denominator ζBits margin q := by
  unfold denominator
  split
  · positivity
  · exact Nat.mul_pos (pow_pos (by rw [sideData_eq_side]; exact side_pos _ _ hP) _) (by positivity)

/-- The scale stream gives the line or preparation magnitude divided by the walk's averaging
factor and the ratio of the two units. No digit of the port value is needed here. -/
theorem descriptorScaleDigit_value {P : ℕ} [Fact P.Prime]
    {HP : FourthRootHierarchyParams 16 1 16 32 8} (τ : RowTask P HP) (p : EstimatorParams)
    (ζBits margin : ℕ) (D : Desc HP.m) {M d : ℕ} (hD : D.Admissible p τ M d)
    (hζ : p.ζ = ((2 : ℝ) ^ ζBits)⁻¹) :
    let S := streamVal fun t => (descriptorScaleDigit ζBits margin
      (D.scaleQuery P τ.frame.a p.walk M d t)).val
    S = |termCoef p.ζ τ (D.exponent τ.frame.a d) (D.line τ.frame.a d)| /
      (2 : ℝ) ^ (4 + margin + 3 * d + 8 * D.steps p.walk τ.frame.a M d) ∧ |S| ≤ 1 := by
  let q := D.scaleQuery P τ.frame.a p.walk M d 0
  let u := 4 + margin + 3 * d + 8 * D.steps p.walk τ.frame.a M d
  let k := D.exponent τ.frame.a d
  let L := D.line τ.frame.a d
  have hpos : 0 < denominator ζBits margin q := denominator_pos _ _ _ (Fact.out : P.Prime).pos
  have hratio : (numerator q : ℝ) / denominator ζBits margin q =
      |termCoef p.ζ τ k L| / (2 : ℝ) ^ u := by
    have hprep : q.prep = L.isNone := rfl
    cases hL : L with
    | none =>
      simp only [numerator, denominator, hprep, hL, Option.isNone_none, ↓reduceIte]
      push_cast
      change (1 : ℝ) / (2 : ℝ) ^ (u + ζBits) = |p.ζ| / (2 : ℝ) ^ u
      rw [hζ, abs_of_nonneg (by positivity), ← one_div, div_div, ← pow_add, add_comm ζBits u]
    | some ix =>
      have hs : |lineSign ix| = 1 := by cases ix <;> norm_num [lineSign]
      simp only [numerator, denominator, hprep, hL, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte]
      push_cast
      change ((sideData P τ.frame.a : ℝ) ^ 4 * 2 ^ (4 * (τ.frame.a - k))) /
        ((sideData P (max τ.frame.a k) : ℝ) ^ 4 * 2 ^ (u + 4 * (k - τ.frame.a))) =
        |lineSign ix * lineScale P τ.frame.a k| / (2 : ℝ) ^ u
      rw [abs_mul, hs, one_mul, abs_of_nonneg (lineScale_nonneg _ _), lineScale_ratio,
        div_div, pow_add]
      congr 1
      ring
  have hζ0 : 0 ≤ p.ζ := by rw [hζ]; positivity
  have hζ1 : p.ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcoeff := abs_termCoef_le τ L hD.lineOffset_lt.le hζ0 hζ1
  have hu : 16 * (2 : ℝ) ^ d ≤ 2 ^ u := by
    have hu' : d + 4 ≤ u := by dsimp only [u]; omega
    calc 16 * (2 : ℝ) ^ d = 2 ^ (d + 4) := by rw [pow_add]; norm_num; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hu'
  have hnum : numerator q ≤ denominator ζBits margin q := by
    have hp : (0 : ℝ) < denominator ζBits margin q := by exact_mod_cast hpos
    have hh : (numerator q : ℝ) ≤ denominator ζBits margin q :=
      (div_le_one hp).1 (hratio ▸ (div_le_one (by positivity)).2 (hcoeff.trans hu))
    exact_mod_cast hh
  have hv := streamVal_constDig hnum hpos
  have hn : |(numerator q : ℝ) / denominator ζBits margin q| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hnum
  exact ⟨hv.trans hratio, hv ▸ hn⟩

/-- A digit of the midpoint factor of a product, as the fourth power of the ratio of the
modulus to its rounded side multiplied by the power of two. -/
def midScaleDigit (P l t : ℕ) : Dig :=
  constDig (P ^ 4) ((2 ^ l * sideData P l) ^ 4) t

/-- The midpoint factor is a native arithmetic leaf when the budget covers the exponent
and digit place. -/
theorem budget_midScaleDigit {α : Type} {enc : α ↪ List Bool} {S P l t : α → ℕ}
    (hP : ComputableInSpace P enc encNat S) (hl : ComputableInSpace l enc encNat S)
    (ht : ComputableInSpace t enc encNat S) (hlb : l ≼ S) (htb : t ≼ S) :
    ComputableInSpace (fun x => midScaleDigit (P x) (l x) (t x)) enc encDig S :=
  budget_constDig (budget_natPow hP 4)
    (budget_natPow (budget_natMul (budget_twoPow hl hlb) (budget_sideData hP hl)) 4) ht htb

/-- The midpoint digit stream represents the factor used by the product line. -/
theorem midScaleDigit_value (P l : ℕ) [Fact P.Prime] :
    (streamVal fun t => (midScaleDigit P l t).val) = midScale P l := by
  have hP := (Fact.out : P.Prime).pos
  have hside : 0 < sideData P l := by rw [sideData_eq_side]; exact side_pos _ _ hP
  have hden : 0 < ((2 : ℕ) ^ l * sideData P l) ^ 4 := by positivity
  have hden' : (0 : ℝ) < (((2 : ℕ) ^ l * sideData P l) ^ 4 : ℕ) := by exact_mod_cast hden
  have heq : ((P ^ 4 : ℕ) : ℝ) / ((((2 : ℕ) ^ l * sideData P l) ^ 4 : ℕ) : ℝ) = midScale P l := by
    rw [midScale, rate, gridMass, sideData_eq_side]
    have hp : (0 : ℝ) < P := by exact_mod_cast hP
    have hl : (0 : ℝ) < side P l := by exact_mod_cast side_pos P l hP
    push_cast
    field_simp
  have hnum' : ((P ^ 4 : ℕ) : ℝ) ≤ ((((2 : ℕ) ^ l * sideData P l) ^ 4 : ℕ) : ℝ) :=
    (div_le_one hden').mp (heq ▸ (midScale_mem (P := P) l).2)
  have hnum : P ^ 4 ≤ ((2 : ℕ) ^ l * sideData P l) ^ 4 := by exact_mod_cast hnum'
  exact (streamVal_constDig hnum hden).trans heq

end Matrix.HierarchyParams.H4RankEnvironment
