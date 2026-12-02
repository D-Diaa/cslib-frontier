/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.PrefixProc
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.Reciprocal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The coefficients of a reciprocal as procedures

The reciprocal of a stream is `α + β * e`, where `α` and `β` are rational functions of an early
prefix and `e` is the rest of the stream (`Cslib.SignedDigitStream.recip64Stream`). The digits of
`α` and `β` are computed from the prefix. The other parts are averages and products.

## Main definitions

* `Cslib.StreamArithmetic.alphaProc`, `Cslib.StreamArithmetic.betaProc`: the procedures.

## Main results

* `Cslib.StreamArithmetic.run_alphaProc`, `Cslib.StreamArithmetic.run_betaProc`: their digits.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

/-- The digit of a difference of natural numbers. -/
@[expose] def natDig (u v : ℕ) : Dig := toDig ((u : ℤ) - v)

theorem natDig_eq (u v : ℕ) : natDig u v =
    toDig (((⟨min 12 (u + 6 - v) % 13, Nat.mod_lt _ (by norm_num)⟩ : Fin 13).val : ℤ) - 6) := by
  apply Subtype.ext
  simp only [natDig, toDig]
  omega

section Budget

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {encB : Dig ↪ List Bool}

theorem budget_natDig {u v : α → ℕ} (hu : ComputableInSpace u enc encNat S)
    (hv : ComputableInSpace v enc encNat S) :
    ComputableInSpace (fun x => natDig (u x) (v x)) enc encB S := by
  have h := budget_finMod (w := 13) (by norm_num)
    (budget_natMin (budget_const 12) (budget_natSub (budget_natAdd hu (budget_const 6)) hv))
  exact (budget_finite (fun i : Fin 13 => toDig ((i.val : ℤ) - 6)) h).of_enc_eq fun x => by
    rw [natDig_eq]

end Budget

/-- The numerator of the early prefix. -/
@[expose] def recipNum (s w : ℕ) : ℕ := w - 6 * (2 ^ (recipCutoff s + 1) - 1)

/-- The scaled approximation of the constant coefficient. -/
@[expose] def alphaApprox (s w t : ℕ) : ℕ :=
  2 ^ t * 2 ^ recipCutoff s / (64 * recipNum s w)

/-- The scaled approximation of the negated linear coefficient, rounded up. -/
@[expose] def betaApprox (s w t : ℕ) : ℕ :=
  (2 ^ t * 2 ^ (2 * recipCutoff s) + 64 * recipNum s w ^ 2 - 1) / (64 * recipNum s w ^ 2)

/-- The digit of the constant coefficient. -/
@[expose] def alphaDig (s t w : ℕ) : Dig :=
  natDig (alphaApprox s w t) (if t = 0 then 0 else 2 * alphaApprox s w (t - 1))

/-- The digit of the linear coefficient. -/
@[expose] def betaDig (s t w : ℕ) : Dig :=
  natDig (if t = 0 then 0 else 2 * betaApprox s w (t - 1)) (betaApprox s w t)

section Correct

variable {x : ℕ → ℤ} {s w : ℕ}
  (hw : (w : ℤ) = intPrefix x (recipCutoff s) + 6 * (2 ^ (recipCutoff s + 1) - 1))
  (hpos : 0 < intPrefix x (recipCutoff s))
include hw hpos

theorem recipNum_cast : (recipNum s w : ℤ) = intPrefix x (recipCutoff s) := by
  have h2 : 1 ≤ 2 ^ (recipCutoff s + 1) := Nat.one_le_two_pow
  have hle : 6 * (2 ^ (recipCutoff s + 1) - 1) ≤ w := by
    zify [h2]
    linarith
  rw [recipNum, Nat.cast_sub hle]
  push_cast [Nat.cast_sub h2]
  linarith

theorem alphaApprox_cast (t : ℕ) : (alphaApprox s w t : ℤ) = ratApprox (recipAlpha x s) t := by
  have hn := recipNum_cast hw hpos
  have hp : (0 : ℚ) < intPrefix x (recipCutoff s) := by exact_mod_cast hpos
  rw [ratApprox, alphaApprox, recipAlpha, recipPrefixRat]
  push_cast
  rw [hn]
  rw [show (2 : ℚ) ^ t * (1 / (64 * ((intPrefix x (recipCutoff s) : ℚ) / 2 ^ recipCutoff s))) =
    (((2 ^ t * 2 ^ recipCutoff s : ℤ) : ℚ) / ((64 * intPrefix x (recipCutoff s) : ℤ) : ℚ)) by
      push_cast; field_simp]
  rw [show ((64 * intPrefix x (recipCutoff s) : ℤ) : ℚ) =
    ((64 * recipNum s w : ℕ) : ℚ) by rw [← hn]; push_cast; rfl, Rat.floor_intCast_div_natCast]
  push_cast
  rw [hn]

theorem betaApprox_cast (t : ℕ) : -(betaApprox s w t : ℤ) = ratApprox (recipBeta x s) t := by
  have hn := recipNum_cast hw hpos
  have hp : (0 : ℚ) < intPrefix x (recipCutoff s) := by exact_mod_cast hpos
  have hN : 0 < recipNum s w := by
    have : (0 : ℤ) < recipNum s w := hn ▸ hpos
    exact_mod_cast this
  have hd : 0 < 64 * recipNum s w ^ 2 := by positivity
  rw [ratApprox, recipBeta, recipPrefixRat]
  rw [show (2 : ℚ) ^ t * (-1 / (64 * ((intPrefix x (recipCutoff s) : ℚ) / 2 ^ recipCutoff s) ^ 2)) =
    (((-(2 ^ t * 2 ^ (2 * recipCutoff s)) : ℤ) : ℚ) / ((64 * recipNum s w ^ 2 : ℕ) : ℚ)) by
      push_cast
      rw [show (recipNum s w : ℚ) = (intPrefix x (recipCutoff s) : ℚ) by exact_mod_cast hn]
      field_simp
      ring, Rat.floor_intCast_div_natCast]
  have hb : (betaApprox s w t : ℤ) =
      (((2 ^ t * 2 ^ (2 * recipCutoff s) : ℕ) : ℤ) + ((64 * recipNum s w ^ 2 : ℕ) : ℤ) - 1) /
        ((64 * recipNum s w ^ 2 : ℕ) : ℤ) := by
    rw [betaApprox, Int.natCast_ediv, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [hb]
  generalize (64 * recipNum s w ^ 2 : ℕ) = d at *
  rw [show (-(2 ^ t * 2 ^ (2 * recipCutoff s)) : ℤ) =
    -((2 ^ t * 2 ^ (2 * recipCutoff s) : ℕ) : ℤ) by push_cast; ring]
  generalize (2 ^ t * 2 ^ (2 * recipCutoff s) : ℕ) = a
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have h₁ := Int.emod_add_mul_ediv ((a : ℤ) + d - 1) d
  have h₂ := Int.emod_nonneg ((a : ℤ) + d - 1) hd'.ne'
  have h₃ := Int.emod_lt_of_pos ((a : ℤ) + d - 1) hd'
  refine ((Int.ediv_emod_unique hd').2 ⟨?_, ?_, ?_⟩ :
    -(a : ℤ) / d = -(((a : ℤ) + d - 1) / d) ∧ -(a : ℤ) % d =
      d - 1 - ((a : ℤ) + d - 1) % d).1.symm
  · rw [mul_neg]; linarith
  · linarith
  · linarith

theorem alphaDig_val (t : ℕ) (hr : |recipAlpha x s| ≤ 1) :
    (alphaDig s t w).val = ratStream (recipAlpha x s) t := by
  have h := ratStream_isSignedStream hr t
  rw [alphaDig, natDig, ← toDig_val h]
  congr 2
  rcases t with _ | t
  · simp [ratStream, diffDigit, ← alphaApprox_cast hw hpos]
  · simp [ratStream, diffDigit, ← alphaApprox_cast hw hpos]

theorem betaDig_val (t : ℕ) (hr : |recipBeta x s| ≤ 1) :
    (betaDig s t w).val = ratStream (recipBeta x s) t := by
  have h := ratStream_isSignedStream hr t
  rw [betaDig, natDig, ← toDig_val h]
  congr 2
  rcases t with _ | t
  · simp [ratStream, diffDigit, ← betaApprox_cast hw hpos]
  · simp [ratStream, diffDigit, ← betaApprox_cast hw hpos]
    ring

end Correct

/-! ### The procedures -/

section Proc

variable {encQ : Option ℕ ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun j : ℕ => some j) encNat encQ fun j => (encNat j).length)

section Budget

variable {α : Type} {enc : α ↪ List Bool} {S s w t : α → ℕ}

theorem budget_cutoff (hs : ComputableInSpace s enc encUnary S) :
    ComputableInSpace (fun x => recipCutoff (s x)) enc encNat S ∧
      (fun x => recipCutoff (s x)) ≼ S ∧ s ≼ S := by
  have hb : s ≼ S := by simpa [BigOLe] using hs.length_le
  exact ⟨budget_natAdd (budget_natDiv (budget_unaryToNat hs) (budget_const 2)) (budget_const 7),
    BigOLe.trans (.of_le_linear 1 7 fun x => by simp only [recipCutoff]; omega) hb, hb⟩

theorem budget_recipNum (hs : ComputableInSpace s enc encUnary S)
    (hw : ComputableInSpace w enc encNat S) :
    ComputableInSpace (fun x => recipNum (s x) (w x)) enc encNat S := by
  obtain ⟨hk, hb, -⟩ := budget_cutoff hs
  exact budget_natSub hw (budget_natMul (budget_const 6) (budget_natSub
    (budget_twoPow (budget_natAdd hk (budget_const 1))
      (BigOLe.trans (.of_le_linear 1 1 fun x => by omega) hb)) (budget_const 1)))

theorem budget_alphaDig (hs : ComputableInSpace s enc encUnary S)
    (ht : ComputableInSpace t enc encUnary S) (hw : ComputableInSpace w enc encNat S) :
    ComputableInSpace (fun x => alphaDig (s x) (t x) (w x)) enc encB S := by
  obtain ⟨hk, hb, -⟩ := budget_cutoff hs
  have htn := budget_unaryToNat ht
  have htb : t ≼ S := by simpa [BigOLe] using ht.length_le
  have hn := budget_natMul (budget_const 64) (budget_recipNum hs hw)
  have happ {u : α → ℕ} (hu : ComputableInSpace u enc encNat S) (hub : u ≼ S) :
      ComputableInSpace (fun x => alphaApprox (s x) (w x) (u x)) enc encNat S :=
    budget_natDiv (budget_natMul (budget_twoPow hu hub) (budget_twoPow hk hb)) hn
  have hpred := budget_natSub htn (budget_const 1)
  have hzero := budget_natIsZero htn
  refine (budget_natDig (encB := encB) (happ htn htb) (budget_ite hzero (budget_const 0)
    (budget_natMul (budget_const 2) (happ hpred
      (BigOLe.trans (.of_le fun x => Nat.sub_le _ _) htb))))).of_enc_eq fun x => ?_
  simp only [alphaDig, decide_eq_true_eq]

theorem budget_betaDig (hs : ComputableInSpace s enc encUnary S)
    (ht : ComputableInSpace t enc encUnary S) (hw : ComputableInSpace w enc encNat S) :
    ComputableInSpace (fun x => betaDig (s x) (t x) (w x)) enc encB S := by
  obtain ⟨hk, hb, -⟩ := budget_cutoff hs
  have htn := budget_unaryToNat ht
  have htb : t ≼ S := by simpa [BigOLe] using ht.length_le
  have hn := budget_natMul (budget_const 64) (budget_natPow (budget_recipNum hs hw) 2)
  have h2 := budget_twoPow (budget_natMul (budget_const 2) hk)
    (BigOLe.trans (.of_le_linear 2 0 fun x => by omega) hb)
  have happ {u : α → ℕ} (hu : ComputableInSpace u enc encNat S) (hub : u ≼ S) :
      ComputableInSpace (fun x => betaApprox (s x) (w x) (u x)) enc encNat S :=
    budget_natDiv (budget_natSub (budget_natAdd (budget_natMul (budget_twoPow hu hub) h2) hn)
      (budget_const 1)) hn
  have hpred := budget_natSub htn (budget_const 1)
  have hzero := budget_natIsZero htn
  refine (budget_natDig (encB := encB) (budget_ite hzero (budget_const 0)
    (budget_natMul (budget_const 2) (happ hpred
      (BigOLe.trans (.of_le fun x => Nat.sub_le _ _) htb)))) (happ htn htb)).of_enc_eq fun x => ?_
  simp only [betaDig, decide_eq_true_eq]

end Budget

/-- The procedure of a digit of the constant coefficient. -/
noncomputable def alphaProc : Proc (encPair encUnary encUnary) encQ encB encB :=
  ((prefixProc encB hQ).comap (encP' := encPair encUnary encUnary) (fun x => recipCutoff x.1)
    (budget_cutoff (fst _ _)).1).map (fun ((k, t), acc) => alphaDig k t acc)
      (budget_alphaDig encB (fst _ _).fst' (fst _ _).snd' (snd _ _))

/-- The procedure of a digit of the linear coefficient. -/
noncomputable def betaProc : Proc (encPair encUnary encUnary) encQ encB encB :=
  ((prefixProc encB hQ).comap (encP' := encPair encUnary encUnary) (fun x => recipCutoff x.1)
    (budget_cutoff (fst _ _)).1).map (fun ((k, t), acc) => betaDig k t acc)
      (budget_betaDig encB (fst _ _).fst' (fst _ _).snd' (snd _ _))

section Run

variable {σ : Type} {oracle : Option ℕ → σ → Dig × σ} {s : σ} {x : ℕ → Dig}
  (hx : ∀ j, oracle (some j) s = (x j, s)) (hn : (oracle none s).2 = s)
include hx hn

/-- **The procedure of the constant coefficient.** -/
theorem run_alphaProc (k t : ℕ) (hpos : 0 < intPrefix (fun j => (x j).val) (recipCutoff k))
    (hr : |recipAlpha (fun j => (x j).val) k| ≤ 1) :
    ((alphaProc encB hQ).script (k, t)).run oracle s =
      (toDig (ratStream (recipAlpha (fun j => (x j).val) k) t), s) := by
  rw [alphaProc, Proc.script_map, Script.run_bind, Script.run_ret, Proc.script_comap,
    run_prefixProc encB hQ _ (fun j _ => hx j) hn]
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [toDig_val (ratStream_isSignedStream hr t)]
  exact alphaDig_val (shiftPrefix_cast x _) hpos t hr

/-- **The procedure of the linear coefficient.** -/
theorem run_betaProc (k t : ℕ) (hpos : 0 < intPrefix (fun j => (x j).val) (recipCutoff k))
    (hr : |recipBeta (fun j => (x j).val) k| ≤ 1) :
    ((betaProc encB hQ).script (k, t)).run oracle s =
      (toDig (ratStream (recipBeta (fun j => (x j).val) k) t), s) := by
  rw [betaProc, Proc.script_map, Script.run_bind, Script.run_ret, Proc.script_comap,
    run_prefixProc encB hQ _ (fun j _ => hx j) hn]
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [toDig_val (ratStream_isSignedStream hr t)]
  exact betaDig_val (shiftPrefix_cast x _) hpos t hr

end Run

/-- The frames of the coefficients are short compared to the distance to the place `k`. -/
theorem length_alphaProc_le {k t : ℕ} {z : (alphaProc encB hQ).Z} {j : ℕ}
    (h : (alphaProc encB hQ).Saves (k, t) z (some j)) :
    ((alphaProc encB hQ).enc z).length ≤ 6 * j + 40 :=
  length_prefixProc_le encB hQ (K := recipCutoff k) h

theorem length_betaProc_le {k t : ℕ} {z : (betaProc encB hQ).Z} {j : ℕ}
    (h : (betaProc encB hQ).Saves (k, t) z (some j)) :
    ((betaProc encB hQ).enc z).length ≤ 6 * j + 40 :=
  length_prefixProc_le encB hQ (K := recipCutoff k) h

end Proc

/-! ### The residue of a prefix -/

section Scan

variable {encQ : Option ℕ ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun j : ℕ => some j) encNat encQ fun j => (encNat j).length)

/-- A round of a scan: read the digit at the distance `i` to the place `K`. -/
noncomputable def scanRound :
    Proc (encPair encNat (encPair encNat encNat)) encQ encB encNat :=
  Proc.ask (fun (place, _, distance) => some (place - distance))
    (fun ((_, acc, _), digit) => (2 * acc + digNat digit) % 2048)
    (budget_comp_linear hQ (budget_natSub (fst _ _) (snd _ _).snd'))
    (budget_natMod (budget_natAdd (budget_natMul (budget_const 2) (fst _ _).snd'.fst')
      (budget_finite digNat (snd _ _))) (budget_const 2048))

/-- **The residue of the shifted prefix through the place `K`**, modulo `2 ^ 11`. It reads the last
eleven places only. -/
noncomputable def scanProc : Proc encNat encQ encB encNat :=
  (scanRound encB hQ).forDown none (fun _ => 0) (fun K => min (K + 1) 11) (budget_const 0)
    (budget_natMin (budget_natAdd (budget_id (.refl _)) (budget_const 1)) (budget_const 11))
    (fun _ _ r => r < 2048) (fun _ => by norm_num)
    (fun _ r i r' _ _ hr' => by
      obtain ⟨d, rfl⟩ := hr'
      exact Nat.mod_lt _ (by norm_num))

theorem res_scanProc {K r : ℕ} (h : (scanProc encB hQ).Res K r) : r < 2048 := h

theorem run_scanProc {σ : Type} {oracle : Option ℕ → σ → Dig × σ} {s : σ} {x : ℕ → Dig}
    (hx : ∀ j, oracle (some j) s = (x j, s)) (hn : (oracle none s).2 = s) (K : ℕ) :
    ((scanProc encB hQ).script K).run oracle s = (shiftPrefix x (K + 1) % 2048, s) := by
  rw [scanProc, Proc.run_forDown (g := fun r i => (2 * r + digNat (x (K - i))) % 2048) hn K
    fun r i _ => by simp only [scanRound, Proc.ask, Script.run_ask, Script.run_ret, hx]]
  refine Prod.ext ?_ rfl
  set m := min (K + 1) 11 with hm
  have hmK : m ≤ K + 1 := min_le_left _ _
  have h (n : ℕ) (hnm : n ≤ m) : (((List.range m).reverse.take n).foldl
      (fun r i => (2 * r + digNat (x (K - i))) % 2048) 0 +
        2 ^ n * shiftPrefix x (K + 1 - m)) % 2048 = shiftPrefix x (K + 1 - m + n) % 2048 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.take_add_one, List.foldl_append, List.getElem?_reverse (by simpa using hnm),
        List.length_range, List.getElem?_range (by omega), Option.toList_some, List.foldl_cons,
        List.foldl_nil, ← add_assoc, shiftPrefix,
        show K - (m - 1 - n) = K + 1 - m + n by omega, pow_succ]
      have ih' := ih (by omega)
      have hmul : 2 ^ n * 2 * shiftPrefix x (K + 1 - m) =
        2 * (2 ^ n * shiftPrefix x (K + 1 - m)) := by ring
      omega
  have h' := h m le_rfl
  rw [List.take_of_length_le (by simp), Nat.sub_add_cancel hmK] at h'
  have hlt : (List.range m).reverse.foldl
      (fun r i => (2 * r + digNat (x (K - i))) % 2048) 0 < 2048 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hm', List.range_succ_eq_map, List.reverse_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      exact Nat.mod_lt _ (by norm_num)
  rcases Nat.lt_or_ge (K + 1) 11 with hK | hK
  · have : K + 1 - m = 0 := by omega
    rw [this, shiftPrefix, mul_zero, add_zero, Nat.mod_eq_of_lt hlt] at h'
    exact h'
  · have h11 : m = 11 := by omega
    rw [h11] at h' hlt ⊢
    omega

/-- Every suspended residue scan frame has constant length, including idle requests. -/
theorem length_scanProc_frame_le {K : ℕ} {z : (scanProc encB hQ).Z} {q : Option ℕ}
    (h : (scanProc encB hQ).Saves K z q) : ((scanProc encB hQ).enc z).length ≤ 80 := by
  obtain ⟨r, i, hi, hr, hz⟩ := Proc.saves_forDown_cases h
  have hr' : r < 2 ^ 11 := hr
  have h₁ : (encNat r).length ≤ 11 := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.2 (by simpa using hr')
  have h₂ := length_encNat_le_self i
  have hi' : i < min (K + 1) 11 := hi
  rcases hz with ⟨-, hz⟩ | ⟨z', -, hz⟩
  · refine hz.le.trans ?_
    omega
  · have h₃ : ((scanRound encB hQ).enc z').length = 0 := rfl
    refine hz.le.trans ?_
    omega

/-- A residue scan reads only the last eleven places of its prefix. -/
theorem length_scanProc_le {K : ℕ} {z : (scanProc encB hQ).Z} {j : ℕ}
    (h : (scanProc encB hQ).Saves K z (some j)) :
    ((scanProc encB hQ).enc z).length ≤ 80 ∧ j ≤ K ∧ K ≤ j + 10 := by
  obtain ⟨_, i, _, hi, _, hr, _⟩ := Proc.saves_forDown h (by simp)
  have he : j = K - i := Option.some.inj hr
  have hi' : i < min (K + 1) 11 := hi
  exact ⟨length_scanProc_frame_le encB hQ h, by omega, by omega⟩

end Scan

end Cslib.StreamArithmetic
