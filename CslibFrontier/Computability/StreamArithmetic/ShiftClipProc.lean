/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.NumProc
import CslibFrontier.Computability.StreamArithmetic.RecipDigit
import CslibFrontier.Computability.StreamArithmetic.Primitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow

/-!
# Shift and clamp a digit stream in native space

For a nonnegative shift, the two clip bounds in input units are single bits. A scan
compares the input prefix with both bounds and keeps an eight-bit residue. It stores
the countdown from the last place rather than the absolute digit place. Two scans
give the consecutive approximation residues used for one difference digit.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

/-- Binary digit place followed by binary nonnegative shift. -/
abbrev encShiftClipPar : ℕ × ℕ ↪ List Bool := encPair encNat encNat

private abbrev ClipState : Type := Cmp × Cmp × ZMod 256

private noncomputable abbrev encClipState : ClipState ↪ List Bool := encFinite _

private noncomputable abbrev encClipRound :
    (ℕ × ℕ) × ClipState × ℕ ↪ List Bool := encRound encShiftClipPar encClipState encNat

private def clipInit : ClipState := (⟨0, by decide⟩, ⟨0, by decide⟩, 0)

private def clipStep (atBound : Bool) (state : ClipState) (digit : Dig) : ClipState :=
  let (high, low, residue) := state
  let bit : ℤ := if atBound then 1 else 0
  (⟨cmpStep high.val (digit.val - bit), cmpStep_mem_Icc _ _⟩,
    ⟨cmpStep low.val (digit.val + bit), cmpStep_mem_Icc _ _⟩,
    2 * residue + (digit.val : ZMod 256))

private def clipLast (q : ℕ × ℕ) : ℕ := q.1 + q.2 + 4

private theorem budget_clipLast {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {q : α → ℕ × ℕ} (h : ComputableInSpace q enc encShiftClipPar S) :
    ComputableInSpace (fun x => clipLast (q x)) enc encNat S :=
  budget_natAdd (budget_natAdd h.fst' h.snd') (budget_const 4)

private theorem budget_clipStep {α : Type} {enc : α ↪ List Bool} {S : α → ℕ}
    {flag : α → Bool} {r : α → ClipState} {d : α → Dig}
    (hf : ComputableInSpace flag enc encBool S) (hr : ComputableInSpace r enc encClipState S)
    (hd : ComputableInSpace d enc encDig S) :
    ComputableInSpace (fun x => clipStep (flag x) (r x) (d x)) enc encClipState S :=
  budget_finite (encC := encClipState) (fun ((b, r), d) => clipStep b r d)
    (budget_prod (budget_prod hf hr) hd)

private theorem clipRound_reply_space :
    ComputableInSpace (fun ((q, r, offset), d) =>
      clipStep (decide (clipLast q - offset = q.2)) r d)
      (encPair encClipRound encDig) encClipState
      fun x => (encPair encClipRound encDig x).length := by
  have h := fst encClipRound encDig
  have ha := budget_natSub (budget_clipLast h.fst') h.snd'.snd'
  have hb := budget_natEq ha h.fst'.snd'
  exact budget_clipStep hb h.snd'.fst' (snd encClipRound encDig)

private noncomputable def clipRound :
    Proc encClipRound (encOption encNat) encDig encClipState :=
  Proc.ask (fun (q, _, offset) => some (clipLast q - offset))
    (fun ((q, r, offset), d) => clipStep (decide (clipLast q - offset = q.2)) r d)
    (budget_optionSome (budget_natSub (budget_clipLast (fst _ _)) (snd _ _).snd'))
    clipRound_reply_space

private noncomputable def clipScan :
    Proc encShiftClipPar (encOption encNat) encDig encClipState :=
  clipRound.forDown none (fun _ => clipInit) (fun q => clipLast q + 1) (budget_const _)
    (budget_natAdd (budget_clipLast (budget_id (.refl _))) (budget_const 1))
    (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial)

private def clipPrefix (v : ℕ) (x : ℕ → Dig) : ℕ → ClipState
  | 0 => clipInit
  | j + 1 => clipStep (decide (j = v)) (clipPrefix v x j) (x j)

private theorem run_clipScan {σ : Type} {oracle : Option ℕ → σ → Dig × σ} {s : σ}
    {x : ℕ → Dig} (q : ℕ × ℕ)
    (hx : ∀ j ≤ clipLast q, oracle (some j) s = (x j, s)) (hn : (oracle none s).2 = s) :
    (clipScan.script q).run oracle s = (clipPrefix q.2 x (clipLast q + 1), s) := by
  rw [clipScan, Proc.run_forDown (g := fun r i =>
    clipStep (decide (clipLast q - i = q.2)) r (x (clipLast q - i))) hn q (by
      intro r i _
      rw [clipRound, Proc.run_ask, hx _ (Nat.sub_le _ _)])]
  refine Prod.ext ?_ rfl
  let step (r : ClipState) (i : ℕ) :=
    clipStep (decide (clipLast q - i = q.2)) r (x (clipLast q - i))
  have h (n : ℕ) (hn : n ≤ clipLast q + 1) :
      ((List.range (clipLast q + 1)).reverse.take n).foldl step clipInit =
        clipPrefix q.2 x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.take_add_one, List.foldl_append, List.getElem?_reverse (by simpa using hn),
        List.length_range, List.getElem?_range (by omega), Option.toList_some, List.foldl_cons,
        List.foldl_nil, ih (by omega), clipPrefix]
      dsimp only [step]
      rw [show clipLast q - (clipLast q + 1 - 1 - n) = n by omega]
  rw [← h _ le_rfl, List.take_of_length_le (by simp)]

private def clipBound (v : ℕ) (j : ℕ) : ℤ := if j = v then 1 else 0

private theorem clipPrefix_spec (v : ℕ) (x : ℕ → Dig) (j : ℕ) :
    (clipPrefix v x (j + 1)).1.val = cmpPrefix (fun k => (x k).val) (clipBound v) j ∧
    (clipPrefix v x (j + 1)).2.1.val = cmpPrefix (fun k => (x k).val) (fun k => -clipBound v k) j ∧
    (clipPrefix v x (j + 1)).2.2 = ((intPrefix (fun k => (x k).val) j : ℤ) : ZMod 256) := by
  induction j with
  | zero =>
    simp [clipPrefix, clipInit, clipStep, cmpPrefix, intPrefix_zero, clipBound, sub_neg_eq_add]
  | succ j ih =>
    obtain ⟨hhi, hlo, hr⟩ := ih
    have hstep : clipPrefix v x (j + 1 + 1) =
        clipStep (decide (j + 1 = v)) (clipPrefix v x (j + 1)) (x (j + 1)) := rfl
    simp only [hstep, cast_intPrefix_succ]
    generalize clipPrefix v x (j + 1) = state at hhi hlo hr ⊢
    obtain ⟨high, low, residue⟩ := state
    change high.val = _ at hhi
    change low.val = _ at hlo
    change residue = _ at hr
    simp only [clipStep, decide_eq_true_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [cmpPrefix, ← hhi]
      rfl
    · rw [cmpPrefix, ← hlo, sub_neg_eq_add]
      rfl
    · rw [hr]

private def clipPos (t : ℕ) : ℕ := if t < 4 then 2 ^ min t 4 else 0

private theorem clipPos_le (t : ℕ) : clipPos t ≤ 8 := by
  unfold clipPos
  split_ifs with h
  · interval_cases t <;> decide
  · decide

private def clipAnswer (t : ℕ) (r : ClipState) : ℕ :=
  if 0 ≤ r.1.val then clipPos t
  else if r.2.1.val ≤ 0 then (16 - clipPos t) % 16 else r.2.2.val / 16

private theorem clipAnswer_lt (t : ℕ) (r : ClipState) : clipAnswer t r < 16 := by
  obtain ⟨a, b, d⟩ := r
  have hd := ZMod.val_lt d
  have hp := clipPos_le t
  change (if 0 ≤ a.val then clipPos t else if b.val ≤ 0 then (16 - clipPos t) % 16
    else d.val / 16) < 16
  split_ifs <;> omega

private theorem budget_clipAnswer {α : Type} {enc : α ↪ List Bool} {S t : α → ℕ}
    {r : α → ClipState} (ht : ComputableInSpace t enc encNat S)
    (hr : ComputableInSpace r enc encClipState S) :
    ComputableInSpace (fun x => clipAnswer (t x) (r x)) enc encNat S := by
  have hsmall := budget_natMin ht (budget_const 4)
  have hp := budget_twoPow hsmall (.of_le_linear 0 4 fun x => by simp)
  have hpos : ComputableInSpace (fun x => clipPos (t x)) enc encNat S := by
    refine (budget_ite (budget_natLt ht (budget_const 4)) hp (budget_const 0)).of_enc_eq ?_
    intro x
    simp [clipPos]
  have hi := budget_finite (encC := encBool) (fun (r : ClipState) => decide (0 ≤ r.1.val)) hr
  have hlo := budget_finite (encC := encBool) (fun (r : ClipState) => decide (r.2.1.val ≤ 0)) hr
  have hwindow := budget_finite (encC := encNat) (fun (r : ClipState) => r.2.2.val / 16) hr
  refine (budget_ite hi hpos (budget_ite hlo (budget_natMod
    (budget_natSub (budget_const 16) hpos) (budget_const 16)) hwindow)).of_enc_eq fun x => ?_
  simp [clipAnswer]

private theorem clipAnswer_spec (q : ℕ × ℕ) (x : ℕ → Dig) :
    (clipAnswer q.1 (clipPrefix q.2 x (clipLast q + 1)) : ℤ) =
      shiftClipApprox (q.2 : ℤ) (fun j => (x j).val) q.1 % 16 := by
  let K := clipLast q
  let B : ℤ := 2 ^ (q.1 + 4)
  let a := intPrefix (fun j => (x j).val) K
  have hK : ((q.1 : ℤ) + (q.2 : ℤ) + 4).toNat = K := by
    change ((q.1 : ℤ) + (q.2 : ℤ) + (4 : ℤ)).toNat = q.1 + q.2 + 4
    omega
  have hbound : intPrefix (clipBound q.2) K = B := by
    have hstream : clipBound q.2 = clipBoundStream (q.1 + 4) K := by
      have hle : q.1 + 4 ≤ K := by dsimp [K, clipLast]; omega
      have hsub : K - (q.1 + 4) = q.2 := by dsimp [K, clipLast]; omega
      funext j
      simp only [clipBound, clipBoundStream, hle, ↓reduceIte, hsub]
    rw [hstream, intPrefix_clipBoundStream_eq (by omega) (by dsimp [K, clipLast]; omega)]
  have hsigned : IsSignedStream (clipBound q.2) := by
    intro j
    unfold clipBound IsSignedDigit
    split_ifs <;> norm_num
  have hn : ¬ (q.1 : ℤ) + (q.2 : ℤ) + 4 < 0 := not_lt.mpr (by positivity)
  obtain ⟨hhigh, hlow, hres⟩ := clipPrefix_spec q.2 x K
  change ((clipAnswer q.1 (clipPrefix q.2 x (K + 1))) : ℤ) = _
  simp only [clipAnswer, hhigh, hlow, hres, cmpPrefix_nonneg_iff (isSignedStream_val x) hsigned K,
    cmpPrefix_nonpos_iff (isSignedStream_val x) hsigned.neg K, intPrefix_neg_eq, hbound,
    shiftClipApprox, ite_eq_right hn, hK]
  change ((if B ≤ a then clipPos q.1 else if a ≤ -B then (16 - clipPos q.1) % 16
    else (a : ZMod 256).val / 16 : ℕ) : ℤ) = (max (-B) (min B a)) / 16 % 16
  have hpos : (clipPos q.1 : ℤ) = posClipRes q.1 := by
    by_cases h : q.1 < 4
    · simp [clipPos, posClipRes, h, min_eq_left h.le]
    · simp [clipPos, posClipRes, h]
  have hpos' : (clipPos q.1 : ℤ) = (B / 16) % 16 := hpos.trans (posClipRes_eq q.1)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  split_ifs with hi lo
  · rw [min_eq_left hi, max_eq_right (neg_le_self hB)]
    exact hpos'
  · rw [min_eq_right (not_le.mp hi).le, max_eq_left lo]
    have hq : B / 16 = (2 : ℤ) ^ q.1 := by
      dsimp only [B]
      rw [pow_add]
      omega
    have hnq : -B / 16 = -((2 : ℤ) ^ q.1) := by
      dsimp only [B]
      rw [pow_add]
      omega
    rw [Int.natCast_emod, Int.natCast_sub (by have := clipPos_le q.1; omega),
      hpos', hq, hnq]
    omega
  · rw [min_eq_right (not_le.mp hi).le, max_eq_right (lt_of_not_ge lo).le]
    rw [Int.natCast_ediv, ZMod.val_intCast]
    push_cast
    simpa only [Nat.reduceAdd, Int.reducePow] using (ediv_two_pow_emod_eq a 4 4).symm

private noncomputable def clipResidue : Proc encShiftClipPar (encOption encNat) encDig encNat :=
  clipScan.map (fun x => clipAnswer x.1.1 x.2)
    (budget_clipAnswer (fst encShiftClipPar encClipState).fst' (snd _ _))

/-- A nonnegative shift followed by clipping to the unit interval with sign. The requests
are digit places and an empty request for control flow. -/
noncomputable def shiftClipProc : Proc encShiftClipPar (encOption encNat) encDig encDig :=
  diffProc Prod.fst (fun (t, v) => (t - 1, v)) (fst _ _)
    (budget_prod (budget_natSub (fst _ _) (budget_const 1)) (snd _ _)) clipResidue clipResidue none

/-- Delay a digit stream by prefixing zeros. -/
@[expose] def delayDigit (s : ℕ) (x : ℕ → Dig) (t : ℕ) : Dig :=
  if t < s then zeroDig else x (t - s)

/-- Prefixing zeros divides the stream's value by the corresponding power of two. -/
theorem streamVal_delayDigit (s : ℕ) (x : ℕ → Dig) :
    (streamVal fun t => (delayDigit s x t).val) =
      ((2 : ℝ) ^ s)⁻¹ * streamVal (fun t => (x t).val) := by
  let y (t : ℕ) := if t < s then zeroDig else x (t - s)
  have hzero : (∑ j ∈ Finset.range s, ((y j).val : ℝ) / (2 : ℝ) ^ j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [y, Finset.mem_range.mp hj, zeroDig]
  unfold streamVal
  change (∑' t, ((y t).val : ℝ) / (2 : ℝ) ^ t) = _
  rw [← (isSignedStream_val y).summable.sum_add_tsum_nat_add s, hzero, zero_add, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have h : ¬ j + s < s := by omega
  simp only [y, h, ↓reduceIte, Nat.add_sub_cancel]
  rw [pow_add, ← div_div, div_eq_mul_inv _ ((2 : ℝ) ^ s), mul_comm]

/-- The digits of a shifted and clipped stream. -/
def shiftClipDigit (v : ℕ) (x : ℕ → Dig) (t : ℕ) : Dig :=
  toDig (diffDigit (shiftClipApprox (v : ℤ) fun j => (x j).val) t)

/-- Shifting and clamping the zero stream gives zero at every digit place. -/
theorem shiftClipDigit_zero (v t : ℕ) :
    shiftClipDigit v (fun _ => zeroDig) t = zeroDig := by
  have h (i : ℕ) : shiftClipApprox (v : ℤ) (fun _ => zeroDig.val) i = 0 := by
    have hpow : 0 ≤ (2 : ℤ) ^ (i + 4) := by positivity
    simp [shiftClipApprox, intPrefix, zeroDig, hpow]
  have hzero : shiftClipApprox (v : ℤ) (fun _ => zeroDig.val) = fun _ => 0 :=
    funext h
  rw [shiftClipDigit, hzero]
  cases t <;> rfl

private theorem run_clipResidue {σ : Type} {oracle : Option ℕ → σ → Dig × σ} {s : σ}
    {x : ℕ → Dig} (q : ℕ × ℕ)
    (hx : ∀ j ≤ clipLast q, oracle (some j) s = (x j, s)) (hn : (oracle none s).2 = s) :
    (clipResidue.script q).run oracle s =
      (clipAnswer q.1 (clipPrefix q.2 x (clipLast q + 1)), s) := by
  rw [clipResidue, Proc.script_map, Script.run_bind, run_clipScan q hx hn, Script.run_ret]

/-- The procedure asks only through place `t + v + 4` and restores the shared state when
its digit requests do. -/
theorem run_shiftClipProc {σ : Type} {oracle : Option ℕ → σ → Dig × σ} {s : σ}
    {x : ℕ → Dig} (t v : ℕ)
    (hx : ∀ j ≤ t + v + 4, oracle (some j) s = (x j, s)) (hn : (oracle none s).2 = s) :
    (shiftClipProc.script (t, v)).run oracle s = (shiftClipDigit v x t, s) := by
  apply run_diffProc hn (abs_shiftClipVal_le_one (v : ℤ) _)
    (shiftClipApprox_isScaledApprox (v : ℤ) (isSignedStream_val x)) (t, v)
    (run_clipResidue (t, v) hx hn) (clipAnswer_spec (t, v) x)
  · exact run_clipResidue (t - 1, v) (fun j hj => hx j (by
      change j ≤ t - 1 + v + 4 at hj
      omega)) hn
  · exact clipAnswer_spec (t - 1, v) x

/-- The output stream represents the input scaled by `2 ^ v` and clipped to `[-1, 1]`. -/
theorem shiftClipDigit_value (v : ℕ) (x : ℕ → Dig) :
    (streamVal fun t => (shiftClipDigit v x t).val) =
      shiftClipVal (v : ℤ) (streamVal fun j => (x j).val) :=
  streamVal_toDig_diffDigit (abs_shiftClipVal_le_one (v : ℤ) _)
    (shiftClipApprox_isScaledApprox (v : ℤ) (isSignedStream_val x))

/-- Scale the clipped stream back to an arbitrary nonnegative output unit. -/
theorem shiftClipDigit_value_mul {R x : ℝ} (v : ℕ) {input : ℕ → Dig} (hR : 0 ≤ R)
    (hx : R * (2 : ℝ) ^ v * streamVal (fun t => (input t).val) = x) :
    R * streamVal (fun t => (shiftClipDigit v input t).val) = max (-R) (min R x) := by
  rw [shiftClipDigit_value, shiftClipVal, zpow_natCast,
    mul_max_of_nonneg _ _ hR, mul_min_of_nonneg _ _ hR, mul_neg, mul_one, ← mul_assoc, hx]

private theorem clipResidue_frame {q : ℕ × ℕ} {z : clipResidue.Z} {j : ℕ}
    (h : clipResidue.Saves q z (some j)) :
    j ≤ clipLast q ∧ (clipResidue.enc z).length ≤
      2 * (clipLast q - j) + (4 * Nat.card ClipState + 5) := by
  change clipScan.Saves q z (some j) at h
  obtain ⟨r, offset, z', ho, -, hrequest, hframe⟩ := Proc.saves_forDown h (by simp)
  have heq : some j = some (clipLast q - offset) := hrequest
  have hoff := Option.some.inj heq
  have hr : (encClipState r).length ≤ Nat.card ClipState := (length_encFinite_lt _).le
  have hz : (clipRound.enc z').length = 0 := rfl
  change (clipResidue.enc z).length = _ at hframe
  have hlen := length_encNat_le_self offset
  exact ⟨by omega, by omega⟩

private theorem clipResidue_result_lt {q : ℕ × ℕ} {r : ℕ} (h : clipResidue.Res q r) :
    r < 16 := by
  obtain ⟨s, -, rfl⟩ := h
  exact clipAnswer_lt q.1 s

/-- A digit request is within the lookahead bound. The saved frame is at most a constant
plus twice the distance from that upper bound to the requested place. -/
theorem shiftClipProc_frame :
    ∃ C : ℕ, ∀ {t v j : ℕ} {z : shiftClipProc.Z},
      shiftClipProc.Saves (t, v) z (some j) →
        j ≤ t + v + 4 ∧ (shiftClipProc.enc z).length ≤ 2 * (t + v + 4 - j) + C := by
  refine ⟨4 * Nat.card ClipState + 40, fun {t v j z} h => ?_⟩
  rcases saves_diffProc h (by simp) with ⟨z', hz, hlen⟩ | ⟨r, z', hr, hz, hlen⟩
  · obtain ⟨hj, hf⟩ := clipResidue_frame hz
    change j ≤ t + v + 4 at hj
    change _ ≤ 2 * (t + v + 4 - j) + _ at hf
    change (shiftClipProc.enc z).length = _ at hlen
    exact ⟨hj, by omega⟩
  · obtain ⟨hj, hf⟩ := clipResidue_frame hz
    change j ≤ t - 1 + v + 4 at hj
    change _ ≤ 2 * (t - 1 + v + 4 - j) + _ at hf
    change (shiftClipProc.enc z).length = _ at hlen
    have hr := clipResidue_result_lt hr
    have hbits := length_encNat_le_self r
    exact ⟨by omega, by omega⟩

private theorem clipResidue_frame_none {q : ℕ × ℕ} {z : clipResidue.Z}
    (h : clipResidue.Saves q z none) :
    (clipResidue.enc z).length ≤ 2 * clipLast q + (4 * Nat.card ClipState + 4) := by
  change clipScan.Saves q z none at h
  obtain ⟨r, offset, ho, -, hframe | ⟨_, hrequest, _⟩⟩ := Proc.saves_forDown_cases h
  · have hr : (encClipState r).length ≤ Nat.card ClipState := (length_encFinite_lt _).le
    have hlen := length_encNat_le_self offset
    have hz : (clipResidue.enc z).length = _ := hframe.2
    omega
  · change none = some (clipLast q - offset) at hrequest
    cases hrequest

/-- An empty request is a control step and saves at most linear space in the place and shift. -/
theorem shiftClipProc_frame_none :
    ∃ C : ℕ, ∀ {t v : ℕ} {z : shiftClipProc.Z}, shiftClipProc.Saves (t, v) z none →
      (shiftClipProc.enc z).length ≤ 2 * (t + v + 4) + C := by
  refine ⟨4 * Nat.card ClipState + 40, fun {t v z} h => ?_⟩
  rcases saves_diffProc_cases h with ⟨z', hz, hlen⟩ | ⟨r, hr, hmid | ⟨z', hz, hlen⟩⟩
  · have hf := clipResidue_frame_none hz
    change _ ≤ 2 * (t + v + 4) + _ at hf
    change (shiftClipProc.enc z).length = _ at hlen
    omega
  · have hr := clipResidue_result_lt hr
    have hbits := length_encNat_le_self r
    have hlen : (shiftClipProc.enc z).length = _ := hmid.2
    omega
  · have hr := clipResidue_result_lt hr
    have hbits := length_encNat_le_self r
    change clipResidue.Saves (t - 1, v) z' none at hz
    have hf := clipResidue_frame_none hz
    change _ ≤ 2 * (t - 1 + v + 4) + _ at hf
    change (shiftClipProc.enc z).length = 2 * (encNat r).length +
      (clipResidue.enc z').length + 3 at hlen
    omega

end Cslib.StreamArithmetic
