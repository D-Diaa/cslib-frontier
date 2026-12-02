/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.StreamArithmetic.RecipDigit
public import CslibFrontier.Computability.StreamArithmetic.MulProc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure

/-!
# The rank of indexed streams as a procedure

The operands are streams with the indices below a bound. Two of them are compared by the automaton
`Cslib.SignedDigitStream.cmpStep` on their prefixes. A frame holds indices, a count, the state of
the comparison and a distance. The rank is supplied as a binary parameter and can
be reconstructed by the caller when resuming a saved frame.

## Main definitions

* `Cslib.StreamArithmetic.cmpProc`: the comparison of two operands.
* `Cslib.StreamArithmetic.rankProc`: a digit of the zero-padded rank.

## Main results

* `Cslib.StreamArithmetic.run_cmpProc`: the comparison of the prefixes.
* `Cslib.StreamArithmetic.run_rankProc`: the rank digit with the oracle state restored.
* `Cslib.StreamArithmetic.length_rankProc_le`: the frame length and the request bounds.
-/

public section

namespace Cslib.StreamArithmetic

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpace Cslib.SignedDigitStream

/-- The digit zero. -/
@[expose] def zeroDig : Dig := ⟨0, by decide⟩

/-- The stream of an index; no index is the stream zero. -/
@[expose] def optStream (x : ℕ → ℕ → Dig) : Option ℕ → ℕ → Dig
  | none, _ => zeroDig
  | some i, j => x i j

/-- The prefix of an operand. -/
@[expose] def pre (x : ℕ → ℕ → Dig) (i K : ℕ) : ℤ := intPrefix (fun j => (x i j).val) K

section Cmp

variable {encQ : Option (ℕ × ℕ) ↪ List Bool} (encB : Dig ↪ List Bool)
  (hQ : ComputableInSpace (fun q : ℕ × ℕ => some q) (encPair encNat encNat) encQ
    fun q => (encPair encNat encNat q).length)

/-- The parameters of a comparison: the last place and the two indices. -/
abbrev CmpPar : Type := ℕ × Option ℕ × Option ℕ

abbrev encCmpPar : CmpPar ↪ List Bool :=
  encPair encNat (encPair (encOption encNat) (encOption encNat))

/-- The request of a digit of an operand. -/
@[expose] def askOpt (a : Option ℕ) (j : ℕ) : Option (ℕ × ℕ) := a.map fun i => (i, j)

/-- The digit of an operand, from the answer. -/
@[expose] def optDig (a : Option ℕ) (d : Dig) : Dig := if a.isSome then d else zeroDig

section Budget

variable {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {a : α → Option ℕ} {j : α → ℕ} {d : α → Dig}

include hQ in
theorem budget_askOpt (ha : ComputableInSpace a enc (encOption encNat) S)
    (hj : ComputableInSpace j enc encNat S) :
    ComputableInSpace (fun x => askOpt (a x) (j x)) enc encQ S := by
  have h := optionElimSnd (encP := encNat) (encA := encNat) (encE := encQ)
    (f := fun _ => none) (g := fun q : ℕ × ℕ => some (q.2, q.1)) (budget_const none)
    (budget_comp_linear hQ (budget_prod (snd encNat encNat) (fst encNat encNat)))
  refine (budget_comp_linear h (budget_prod hj ha)).of_enc_eq fun x => ?_
  dsimp only
  rcases a x with _ | i <;> rfl

theorem budget_optDig (ha : ComputableInSpace a enc (encOption encNat) S)
    (hd : ComputableInSpace d enc encB S) :
    ComputableInSpace (fun x => optDig (a x) (d x)) enc encB S :=
  (budget_ite (budget_optionIsSome ha) hd (budget_const zeroDig)).of_enc_eq fun _ => rfl

end Budget

/-- The parameters of a round. -/
noncomputable abbrev encCmpRound : CmpPar × Cmp × ℕ ↪ List Bool :=
  encPair encCmpPar (encPair (encFinite Cmp) encNat)

/-- The request of the first operand. -/
@[expose] def cmpAsk₁ : CmpPar × Cmp × ℕ → Option (ℕ × ℕ)
  | ((place, first, _), _, offset) => askOpt first (place - offset)

/-- The request of the second operand. -/
@[expose] def cmpAsk₂ : CmpPar × Cmp × ℕ → Option (ℕ × ℕ)
  | ((place, _, second), _, offset) => askOpt second (place - offset)

/-- The state after two digits. -/
def cmpFin : (Cmp × Dig) × Dig → Cmp
  | ((current, first), second) =>
    ⟨cmpStep current (first.val - second.val), cmpStep_mem_Icc _ _⟩

theorem cmpFin_val (q : (Cmp × Dig) × Dig) :
    let ((current, first), second) := q
    (cmpFin q).val = cmpStep current (first.val - second.val) := by rfl

/-- The state after both digits. -/
@[expose] def cmpNext : (CmpPar × Cmp × ℕ) → Dig → Dig → Cmp
  | (_, current, _), first, second => cmpFin ((current, first), second)

include hQ in
theorem cmpAsk_space : ComputableInSpace cmpAsk₁ encCmpRound encQ
      (fun c => (encCmpRound c).length) ∧
    ComputableInSpace cmpAsk₂ encCmpRound encQ (fun c => (encCmpRound c).length) := by
  have hc : ComputableInSpace (fun c : CmpPar × Cmp × ℕ => c.1) encCmpRound encCmpPar
    (fun c => (encCmpRound c).length) := fst _ _
  have hm : ComputableInSpace (fun c : CmpPar × Cmp × ℕ => c.2.2) encCmpRound encNat
    (fun c => (encCmpRound c).length) := (snd encCmpPar (encPair (encFinite Cmp) encNat)).snd'
  exact ⟨budget_askOpt hQ hc.snd'.fst' (budget_natSub hc.fst' hm),
    budget_askOpt hQ hc.snd'.snd' (budget_natSub hc.fst' hm)⟩

theorem cmpDig_space : ComputableInSpace
    (fun (((_, first, _), _, _), answer) => optDig first answer)
    (encPair encCmpRound encB) encB fun q => (encPair encCmpRound encB q).length := by
  have hc : ComputableInSpace (fun q : (CmpPar × Cmp × ℕ) × Dig => q.1) (encPair encCmpRound encB)
    encCmpRound fun q => (encPair encCmpRound encB q).length := fst _ _
  exact budget_optDig encB hc.fst'.snd'.fst' (snd encCmpRound encB)

theorem cmpNext_space : ComputableInSpace
    (fun ((((_, _, second), current, _), first), answer) =>
      cmpFin ((current, first), optDig second answer))
    (encPair (encPair encCmpRound encB) encB) (encFinite Cmp)
      fun q => (encPair (encPair encCmpRound encB) encB q).length := by
  have hq : ComputableInSpace (fun q : ((CmpPar × Cmp × ℕ) × Dig) × Dig => q.1)
    (encPair (encPair encCmpRound encB) encB) (encPair encCmpRound encB)
      fun q => (encPair (encPair encCmpRound encB) encB q).length := fst _ _
  have hc := hq.fst'
  have hd := hq.snd'
  have hd' := budget_optDig encB hc.fst'.snd'.snd' (snd (encPair encCmpRound encB) encB)
  have hs := hc.snd'.fst'
  refine (budget_finite (encC := encFinite Cmp) cmpFin
    (budget_prod (budget_prod hs hd) hd')).of_enc_eq ?_
  rintro ⟨⟨⟨⟨_, _, _⟩, _, _⟩, _⟩, _⟩
  rfl

/-- A round of a comparison: read a digit of both operands. -/
noncomputable def cmpRound : Proc encCmpRound encQ encB (encFinite Cmp) :=
  (Proc.ask (encR := encB) cmpAsk₁ (fun (((_, first, _), _, _), answer) => optDig first answer)
    (cmpAsk_space hQ).1 (cmpDig_space encB)).seq
    (Proc.ask (encP := encPair encCmpRound encB) (fun q => cmpAsk₂ q.1)
      (fun ((((_, _, second), current, _), first), answer) =>
        cmpFin ((current, first), optDig second answer))
      (budget_comp_linear (cmpAsk_space hQ).2 (fst encCmpRound encB)) (cmpNext_space encB)) none

/-- **The comparison of two operands** by their prefixes through the place `K`. -/
noncomputable def cmpProc : Proc encCmpPar encQ encB (encFinite Cmp) :=
  (cmpRound encB hQ).forDown none (fun _ => ⟨0, by decide⟩) (fun x => x.1 + 1) (budget_const _)
    (budget_natAdd (fst _ _) (budget_const 1)) (fun _ _ _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ _ _ => trivial)

variable {σ : Type} {oracle : Option (ℕ × ℕ) → σ → Dig × σ} {s : σ} {x : ℕ → ℕ → Dig}

theorem run_cmpRound {c : CmpPar × Cmp × ℕ}
    (hx : let ((place, first, second), _, offset) := c
      ∀ i, first = some i ∨ second = some i →
        oracle (some (i, place - offset)) s = (x i (place - offset), s))
    (hn : (oracle none s).2 = s) :
    let ((place, first, second), current, offset) := c
    ((cmpRound encB hQ).script c).run oracle s =
      (⟨cmpStep current ((optStream x first (place - offset)).val -
        (optStream x second (place - offset)).val), cmpStep_mem_Icc _ _⟩, s) := by
  change ((cmpRound encB hQ).script c).run oracle s =
    (⟨cmpStep c.2.1 ((optStream x c.1.2.1 (c.1.1 - c.2.2)).val -
      (optStream x c.1.2.2 (c.1.1 - c.2.2)).val), cmpStep_mem_Icc _ _⟩, s)
  let j := c.1.1 - c.2.2
  have hask (a : Option ℕ) (ha : ∀ i, a = some i → c.1.2.1 = some i ∨ c.1.2.2 = some i) :
      (oracle (askOpt a j) s).2 = s ∧ optDig a (oracle (askOpt a j) s).1 = optStream x a j := by
    rcases a with _ | i
    · exact ⟨hn, rfl⟩
    · have h : oracle (some (i, j)) s = (x i j, s) := hx i (ha i rfl)
      simp only [askOpt, Option.map_some, h, optDig, Option.isSome_some, ↓reduceIte, optStream,
        and_self]
  obtain ⟨h₁, h₁'⟩ := hask c.1.2.1 (fun i h => .inl h)
  obtain ⟨h₂, h₂'⟩ := hask c.1.2.2 (fun i h => .inr h)
  have hfst : ((Proc.ask (encR := encB) cmpAsk₁
      (fun (((_, first, _), _, _), answer) => optDig first answer)
      (cmpAsk_space hQ).1 (cmpDig_space encB)).script c).run oracle s =
        (optStream x c.1.2.1 (c.1.1 - c.2.2), s) := by
    rw [Proc.run_ask]
    exact Prod.ext h₁' h₁
  rw [cmpRound, Proc.script_seq, Proc.run_seqScript _ _ hfst hn, Proc.run_ask]
  refine Prod.ext (Subtype.ext ?_) h₂
  change (cmpFin ((c.2.1, _), optDig c.1.2.2 (oracle (askOpt c.1.2.2 (c.1.1 - c.2.2)) s).1)).val = _
  rw [h₂', cmpFin_val]

/-- **The procedure compares the prefixes.** -/
theorem run_cmpProc {c : CmpPar}
    (hx : let (place, first, second) := c
      ∀ i j, j ≤ place → first = some i ∨ second = some i →
        oracle (some (i, j)) s = (x i j, s))
    (hn : (oracle none s).2 = s) :
    let (place, first, second) := c
    ((cmpProc encB hQ).script c).run oracle s =
      (⟨cmpPrefix (fun j => (optStream x first j).val) (fun j => (optStream x second j).val) place,
        cmpPrefix_mem_Icc _ _ _⟩, s) := by
  change ((cmpProc encB hQ).script c).run oracle s =
    (⟨cmpPrefix (fun j => (optStream x c.2.1 j).val) (fun j => (optStream x c.2.2 j).val) c.1,
      cmpPrefix_mem_Icc _ _ _⟩, s)
  rw [cmpProc, Proc.run_forDown hn c fun r i _ =>
    run_cmpRound encB hQ (c := (c, r, i)) (fun k hk => hx k _ (Nat.sub_le _ _) hk) hn]
  refine Prod.ext (Subtype.ext ?_) rfl
  have h (n : ℕ) (hn : n ≤ c.1 + 1) : (((List.range (c.1 + 1)).reverse.take n).foldl
      (fun (r : Cmp) i => (⟨cmpStep r ((optStream x c.2.1 (c.1 - i)).val -
        (optStream x c.2.2 (c.1 - i)).val), cmpStep_mem_Icc _ _⟩ : Cmp)) ⟨0, by decide⟩).val =
      if n = 0 then 0 else cmpPrefix (fun j => (optStream x c.2.1 j).val)
        (fun j => (optStream x c.2.2 j).val) (n - 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.take_add_one, List.foldl_append, List.getElem?_reverse (by simpa using hn),
        List.length_range, List.getElem?_range (by omega), Option.toList_some, List.foldl_cons,
        List.foldl_nil]
      dsimp only
      rw [ih (by omega), show c.1 - (c.1 + 1 - 1 - n) = n by omega]
      rcases n with _ | n
      · simp [cmpPrefix]
      · simp [cmpPrefix]
  have h' := h (c.1 + 1) le_rfl
  rw [List.take_of_length_le (by simp)] at h'
  simpa using h'

/-! ### Selection -/

/-- The parameters of a count: the last place, the number of operands and an operand. -/
abbrev CntPar : Type := (ℕ × ℕ) × ℕ

abbrev encCntPar : CntPar ↪ List Bool := encPair (encPair encNat encNat) encNat

/-- A round of a count. -/
noncomputable def cntRound : Proc (encPair encCntPar (encPair encNat encNat)) encQ encB encNat :=
  ((cmpProc encB hQ).comap (encP' := encPair encCntPar (encPair encNat encNat))
    (fun (((place, _), operand), _, current) => (place, some current, some operand)) (by
      have hx := fst encCntPar (encPair encNat encNat)
      have hy := snd encCntPar (encPair encNat encNat)
      exact budget_prod hx.fst'.fst' (budget_prod (budget_optionSome hy.snd')
        (budget_optionSome hx.snd')))).map
    (fun ((_, count, _), comparison) => if 0 ≤ comparison.val then count + 1 else count) (by
      have hx := (fst (encPair encCntPar (encPair encNat encNat)) (encFinite Cmp)).snd'.fst'
      have hc := snd (encPair encCntPar (encPair encNat encNat)) (encFinite Cmp)
      refine (budget_ite (budget_finite (encC := encBool) (fun c : Cmp => decide (0 ≤ c.val)) hc)
        (budget_natAdd hx (budget_const 1)) hx).of_enc_eq fun x => ?_
      simp only [decide_eq_true_eq])

/-- The number of operands with a prefix at least that of a given one. -/
noncomputable def cntProc : Proc encCntPar encQ encB encNat :=
  (cntRound encB hQ).forRange none (fun _ => 0) (fun _ => 0)
    (fun ((_, count), _) => count) (budget_const 0)
    (budget_const 0) (fst _ _).snd' (fun _ i r => r ≤ i) (fun _ => le_rfl)
    (fun _ r i r' _ _ hr hr' => by
      obtain ⟨c, -, rfl⟩ := hr'
      dsimp only
      split_ifs <;> omega)

/-- Parameters of a rank scan across indexed operands. -/
structure RankPar where
  /-- The requested digit place, or the last prefix place during selection. -/
  place : ℕ
  /-- The number of indexed operands. -/
  count : ℕ
  /-- The zero-padded order statistic to select. -/
  rank : ℕ

/-- Binary place, count and rank, with the place and count individually delimited. -/
enc_structure encRankPar : RankPar where
  place : encNat, count : encNat, rank : encNat

/-- The delimited rank parameters and delimited optional best index followed by the candidate
index. Both indices are binary, and the optional index carries a presence tag. -/
abbrev encSelRound : RankPar × Option ℕ × ℕ ↪ List Bool :=
  encRound encRankPar (encOption encNat) encNat

/-- The new selection: the operand, if it has the rank and a larger prefix. -/
@[expose] def select (k : ℕ) (b : Option ℕ) (i cnt : ℕ) (c : Cmp) : Option ℕ :=
  if k ≤ cnt ∧ 0 < c.val then some i else b

/-- A round of the selection: count, and compare with the selected operand. -/
noncomputable def selRound : Proc encSelRound encQ encB (encOption encNat) :=
  ((cntProc encB hQ).comap (encP' := encSelRound)
    (fun (par, _, i) => ((par.place, par.count), i)) (by
      have hp := fst encRankPar (encPair (encOption encNat) encNat)
      exact budget_prod (budget_prod (encRankPar_place_budget hp) (encRankPar_count_budget hp))
        (snd encRankPar (encPair (encOption encNat) encNat)).snd')).seq
    (((cmpProc encB hQ).comap (encP' := encPair encSelRound encNat)
      (fun ((par, best, i), _) => (par.place, some i, best)) (by
        have hx := fst encSelRound encNat
        exact budget_prod (encRankPar_place_budget hx.fst') (budget_prod
          (budget_optionSome hx.snd'.snd') hx.snd'.fst'))).map
      (fun (((par, best, i), count), comparison) => select par.rank best i count comparison) (by
        have hx := fst (encPair encSelRound encNat) (encFinite Cmp)
        have hc := snd (encPair encSelRound encNat) (encFinite Cmp)
        have hk := encRankPar_rank_budget hx.fst'.fst'
        refine (budget_ite (budget_boolAnd (budget_natLe hk hx.snd')
          (budget_finite (encC := encBool) (fun c : Cmp => decide (0 < c.val)) hc))
          (budget_optionSome hx.fst'.snd'.snd') hx.fst'.snd'.fst').of_enc_eq fun x => ?_
        simp only [select, Bool.and_eq_true, decide_eq_true_eq])) none

/-- **The selection of an operand at the supplied rank.** -/
noncomputable def selProc : Proc encRankPar encQ encB (encOption encNat) :=
  (selRound encB hQ).forRange none (fun _ => none) (fun _ => 0) RankPar.count (budget_const none)
    (budget_const 0) (encRankPar_count_budget (budget_id (.refl _)))
    (fun _ i r => ∀ b, r = some b → b < i) (fun _ _ h => by simp at h)
    (fun _ r i r' _ _ hr hr' b hb => by
      obtain ⟨cnt, -, c, -, rfl⟩ := hr'
      simp only [select] at hb
      split_ifs at hb
      · simp only [Option.some.injEq] at hb; omega
      · have := hr b hb; omega)

section Run

variable (hx : ∀ i j, oracle (some (i, j)) s = (x i j, s)) (hn : (oracle none s).2 = s)
include hx hn

theorem run_cntProc (K n i : ℕ) : ((cntProc encB hQ).script ((K, n), i)).run oracle s =
    (((Finset.range n).filter fun j => pre x i K ≤ pre x j K).card, s) := by
  have hround (r j : ℕ) : ((cntRound encB hQ).script (((K, n), i), r, j)).run oracle s =
      (if pre x i K ≤ pre x j K then r + 1 else r, s) := by
    rw [cntRound, Proc.script_map, Script.run_bind, Script.run_ret, Proc.script_comap,
      run_cmpProc encB hQ (c := (K, some j, some i)) (fun i j _ _ => hx i j) hn]
    refine Prod.ext ?_ rfl
    simp only [optStream, cmpPrefix_nonneg_iff (isSignedStream_val _) (isSignedStream_val _), pre]
    congr
  rw [cntProc, Proc.run_forRange hn _ fun r i _ _ => hround r i]
  refine Prod.ext ?_ rfl
  have h (m : ℕ) : (List.range' 0 m).foldl (fun r j => if pre x i K ≤ pre x j K then r + 1 else r)
    0 =
      ((Finset.range m).filter fun j => pre x i K ≤ pre x j K).card := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.range_add_one, Finset.filter_insert, show 0 + 1 * m = m by omega]
      split_ifs with hm
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
  exact h n

/-- **The selected operand has the rank `k`**: its prefix is the `k`-th largest one, or zero. -/
theorem run_selProc (k K n : ℕ) : ∃ b : Option ℕ, (∀ i, b = some i → i < n) ∧
    ((selProc encB hQ).script ⟨K, n, k⟩).run oracle s = (b, s) ∧
      intPrefix (fun j => (optStream x b j).val) K =
        Finset.kthLargest k (Finset.range n) fun i => pre x i K := by
  have hzero : intPrefix (fun j => (optStream x none j).val) K = 0 := by
    simp [intPrefix, optStream, zeroDig]
  let cnt (i : ℕ) : ℕ := ((Finset.range n).filter fun j => pre x i K ≤ pre x j K).card
  let g (b : Option ℕ) (i : ℕ) : Option ℕ :=
    if k ≤ cnt i ∧ intPrefix (fun j => (optStream x b j).val) K < pre x i K then some i else b
  have hround (b : Option ℕ) (i : ℕ) : ((selRound encB hQ).script (⟨K, n, k⟩, b, i)).run oracle s =
      (g b i, s) := by
    have hc := run_cntProc encB hQ hx hn K n i
    rw [selRound, Proc.script_seq, Proc.run_seqScript (r := cnt i) (s' := s) _ _
      (by rw [Proc.script_comap]; exact hc) hn, Proc.script_map,
      Script.run_bind, Script.run_ret, Proc.script_comap,
      run_cmpProc encB hQ (c := (K, some i, b)) (fun i j _ _ => hx i j) hn]
    refine Prod.ext ?_ rfl
    simp only [select, g, cnt]
    congr 1
    rw [cmpPrefix_pos_iff (isSignedStream_val _) (isSignedStream_val _),
      streamPrefix_eq_intPrefix_div, streamPrefix_eq_intPrefix_div,
      div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ K), Int.cast_lt]
    rfl
  have hfold (m : ℕ) : ((List.range' 0 m).foldl g none = none ∨
      ∃ i, (List.range' 0 m).foldl g none = some i ∧ i < m ∧ k ≤ cnt i) ∧
      0 ≤ intPrefix (fun j => (optStream x ((List.range' 0 m).foldl g none) j).val) K ∧
      ∀ i < m, k ≤ cnt i → pre x i K ≤
        intPrefix (fun j => (optStream x ((List.range' 0 m).foldl g none) j).val) K := by
    induction m with
    | zero => exact ⟨.inl rfl, hzero.ge, by simp⟩
    | succ m ih =>
      rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
        show 0 + 1 * m = m by omega]
      generalize (List.range' 0 m).foldl g none = b at ih ⊢
      obtain ⟨h₁, h₂, h₃⟩ := ih
      by_cases hg : k ≤ cnt m ∧ intPrefix (fun j => (optStream x b j).val) K < pre x m K
      · rw [show g b m = some m from ite_eq_left hg]
        refine ⟨.inr ⟨m, rfl, by omega, hg.1⟩, ?_, fun i hi hk => ?_⟩
        · exact h₂.trans hg.2.le
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact (h₃ i hi hk).trans hg.2.le
          · exact le_rfl
      · rw [show g b m = b from ite_eq_right hg]
        refine ⟨?_, h₂, fun i hi hk => ?_⟩
        · rcases h₁ with h | ⟨i, h, hi, hk⟩
          · exact .inl h
          · exact .inr ⟨i, h, by omega, hk⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · exact h₃ i hi hk
          · exact not_lt.1 fun h => hg ⟨hk, h⟩
  obtain ⟨h₁, h₂, h₃⟩ := hfold n
  refine ⟨(List.range' 0 n).foldl g none, ?_, ?_, ?_⟩
  · intro i hi
    rcases h₁ with h | ⟨i', h, hi', -⟩
    · rw [h] at hi; simp at hi
    · rw [h] at hi
      simp only [Option.some.injEq] at hi
      omega
  · rw [selProc, Proc.run_forRange hn _ fun r i _ _ => hround r i]
    rfl
  · refine le_antisymm ?_ ?_
    · rcases h₁ with h | ⟨i, h, hi, hk⟩
      · rw [h, hzero]; exact Finset.kthLargest_nonneg
      · rw [h]
        refine Finset.le_max' _ (pre x i K) (Finset.mem_insert_of_mem (Finset.mem_image.2
          ⟨i, ?_, rfl⟩))
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hk⟩
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact h₂
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
        obtain ⟨hi, hk⟩ := Finset.mem_filter.1 hi
        exact h₃ i (Finset.mem_range.1 hi) hk

end Run

/-! ### The digits of a rank -/

/-- The delimited rank parameters followed by the tagged optional binary index to scan. -/
abbrev encPick : RankPar × Option ℕ ↪ List Bool :=
  encPair encRankPar (encOption encNat)

/-- The request of a digit of the selected operand. -/
@[expose] def pickAsk : (RankPar × Option ℕ) × Option ℕ → Option (ℕ × ℕ)
  | ((_, selected), place) => place.elim none fun j => askOpt selected j

include hQ in
theorem pickAsk_space : ComputableInSpace pickAsk (encPair encPick (encOption encNat)) encQ
    fun x => (encPair encPick (encOption encNat) x).length := by
  have h : ComputableInSpace (fun q : (RankPar × Option ℕ) × ℕ => askOpt q.1.2 q.2)
      (encPair encPick encNat) encQ fun q => (encPair encPick encNat q).length :=
    budget_askOpt hQ (fst encPick encNat).snd' (snd encPick encNat)
  exact optionElimSnd (f := fun _ => none) (budget_const none) h

private noncomputable def pickScan : Proc encPick encQ encB encNat :=
  (((scanProc encB some_space).comap (encP' := encPick) (fun (par, _) => par.place + 4)
    (budget_natAdd (encRankPar_place_budget (fst encRankPar (encOption encNat)))
      (budget_const 4))).mapAsk pickAsk (pickAsk_space hQ))

/-- The residue of the prefix of the selected operand, through four places more. -/
noncomputable def pickRes : Proc encPick encQ encB encNat :=
  (pickScan encB hQ).map
    (fun ((par, selected), residue) =>
      if selected.isSome then unshift (par.place + 4) residue % 256 / 16 else 0) (by
      have hx := fst encPick encNat
      have ht := budget_natAdd (encRankPar_place_budget hx.fst') (budget_const 4)
      exact budget_ite (budget_optionIsSome hx.snd') (budget_natDiv
        (budget_natMod (budget_unshift ht (snd encPick encNat)) (budget_const 256))
        (budget_const 16)) (budget_const 0))

/-- The residue of the approximation of a rank. -/
noncomputable def rankRes : Proc encRankPar encQ encB encNat :=
  ((selProc encB hQ).comap (fun q => { q with place := q.place + 4 }) (by
    have h := budget_id (enc := encRankPar) (.refl _)
    exact encRankPar_mk_budget (budget_natAdd (encRankPar_place_budget h) (budget_const 4))
      (encRankPar_count_budget h) (encRankPar_rank_budget h))).seq (pickRes encB hQ) none

/-- **The digits of a rank** at the supplied place, operand count and binary rank. -/
noncomputable def rankProc : Proc encRankPar encQ encB encB :=
  diffProc RankPar.place (fun q => { q with place := q.place - 1 })
    (encRankPar_place_budget (budget_id (.refl _))) (by
      have h := budget_id (enc := encRankPar) (.refl _)
      exact encRankPar_mk_budget (budget_natSub (encRankPar_place_budget h) (budget_const 1))
        (encRankPar_count_budget h) (encRankPar_rank_budget h)) (rankRes encB hQ)
    (rankRes encB hQ) none

/-- The rank's signed-digit stream, computed one digit at a time by `rankProc`. -/
@[expose] noncomputable def rankDigits (k n : ℕ) (x : ℕ → ℕ → Dig) (t : ℕ) : Dig :=
  toDig (diffDigit (zeroPaddedRankApprox k (Finset.range n) fun i j => (x i j).val) t)

/-- The stream of rank digits represents the zero-padded order statistic for normalized
operand streams. -/
theorem streamVal_rankDigits (k n : ℕ) (x : ℕ → ℕ → Dig)
    (hx : ∀ i < n, |streamVal fun t => (x i t).val| ≤ 1) :
    (streamVal fun t => (rankDigits k n x t).val) =
      Finset.kthLargest k (Finset.range n) (fun i => streamVal fun t => (x i t).val) := by
  have hbound : |Finset.kthLargest k (Finset.range n)
      (fun i => streamVal fun t => (x i t).val)| ≤ 1 := by
    rw [abs_of_nonneg Finset.kthLargest_nonneg]
    exact Finset.kthLargest_le (by norm_num) fun i hi =>
      (abs_le.mp (hx i (Finset.mem_range.mp hi))).2
  exact streamVal_toDig_diffDigit hbound
    (zeroPaddedRankApprox_isScaledApprox k _ fun i _ => isSignedStream_val (x i))

section RunRank

variable (hx : ∀ i j, oracle (some (i, j)) s = (x i j, s)) (hn : (oracle none s).2 = s)
include hx hn

theorem run_rankRes (k t n : ℕ) : ∃ r : ℕ,
    ((rankRes encB hQ).script ⟨t, n, k⟩).run oracle s = (r, s) ∧
      (r : ℤ) = zeroPaddedRankApprox k (Finset.range n) (fun i j => (x i j).val) t % 16 := by
  obtain ⟨b, -, hb, hrank⟩ := run_selProc encB hQ hx hn k (t + 4) n
  have hrank' : zeroPaddedRankApprox k (Finset.range n) (fun i j => (x i j).val) t =
      intPrefix (fun j => (optStream x b j).val) (t + 4) / 16 := by
    rw [zeroPaddedRankApprox, hrank]
    rfl
  let q : RankPar := ⟨t, n, k⟩
  let y (j : ℕ) : Dig := b.elim (oracle none s).1 (fun i => x i j)
  have hy (j : ℕ) : oracle (pickAsk ((q, b), some j)) s = (y j, s) := by
    cases b with
    | none => exact Prod.ext rfl hn
    | some i => exact hx i j
  have hscan : ((pickScan encB hQ).script (q, b)).run oracle s =
      (shiftPrefix y (t + 4 + 1) % 2048, s) := by
    change (((scanProc encB some_space).script (t + 4)).mapAsk (fun j => pickAsk ((q, b), j))).run
      oracle s = _
    rw [Proc.run_mapAsk _ _ (fun _ _ => rfl)]
    exact run_scanProc encB some_space hy hn (t + 4)
  change ∃ r : ℕ, ((rankRes encB hQ).script q).run oracle s = (r, s) ∧ _
  rw [hrank', rankRes, Proc.script_seq, Proc.run_seqScript (r := b) _ _
    (by rw [Proc.script_comap]; exact hb) hn, pickRes, Proc.script_map, Script.run_bind,
    hscan, Script.run_ret]
  refine ⟨_, rfl, ?_⟩
  cases b with
  | none => simp [intPrefix, optStream, zeroDig]
  | some i =>
    change ((unshift (t + 4) (shiftPrefix (x i) (t + 4 + 1) % 2048) % 256 / 16 : ℕ) : ℤ) =
      intPrefix (fun j => (x i j).val) (t + 4) / 16 % 16
    push_cast
    rw [unshift_cast]
    omega

/-- **The procedure computes the digits of the rank.** -/
theorem run_rankProc (k t n : ℕ)
    (hv : |Finset.kthLargest k (Finset.range n) fun i => streamVal fun j => (x i j).val| ≤ 1) :
    ((rankProc encB hQ).script ⟨t, n, k⟩).run oracle s = (rankDigits k n x t, s) := by
  obtain ⟨r, hr, hr'⟩ := run_rankRes encB hQ hx hn k t n
  obtain ⟨r₁, hr₁, hr₁'⟩ := run_rankRes encB hQ hx hn k (t - 1) n
  exact run_diffProc (p := rankRes encB hQ) (p' := rankRes encB hQ) (place := RankPar.place)
    (pred := fun q => { q with place := q.place - 1 }) hn hv
    (zeroPaddedRankApprox_isScaledApprox k _ fun i _ => isSignedStream_val (x i))
    ⟨t, n, k⟩ hr hr' hr₁ hr₁'

end RunRank

/-! ### The saved frames -/

section Saves

private theorem length_cmpRound_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b)
    (z : (cmpRound encB hQ).Z) : ((cmpRound encB hQ).enc z).length ≤ 2 * b + 3 := by
  rcases z with z | ⟨d, o⟩
  · change Unit at z
    change (encSum encUnit (encPair encB (encOption encUnit)) (Sum.inl z)).length ≤ _
    rw [encSum_inl, List.length_cons]
    have : (encUnit z).length = 0 := rfl
    omega
  · change (encSum encUnit (encPair encB (encOption encUnit)) (Sum.inr (d, o))).length ≤ _
    rw [encSum_inr, List.length_cons, length_encPair]
    change Option Unit at o
    have hlen : (encOption encUnit o).length ≤ 1 := by
      cases o with
      | none => exact Nat.zero_le _
      | some _ => exact Nat.le_refl _
    have := hB d
    dsimp only
    omega

/-- The length of the frames of a comparison is logarithmic in the distance to the last place. -/
theorem length_cmpProc_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {c : CmpPar}
    {z : (cmpProc encB hQ).Z} {i j : ℕ} (h : (cmpProc encB hQ).Saves c z (some (i, j))) :
    let (place, first, second) := c
    ((cmpProc encB hQ).enc z).length ≤
        2 * (encNat (place - j)).length + 4 * Nat.card Cmp + 2 * b + 20 ∧ j ≤ place ∧
      (first = some i ∨ second = some i) := by
  change ((cmpProc encB hQ).enc z).length ≤
      2 * (encNat (c.1 - j)).length + 4 * Nat.card Cmp + 2 * b + 20 ∧ j ≤ c.1 ∧
    (c.2.1 = some i ∨ c.2.2 = some i)
  obtain ⟨r, m, z', hm, -, h, hz⟩ := Proc.saves_forDown h (by simp)
  have hr := length_encFinite_lt r
  have hm' : m < c.1 + 1 := hm
  have hask {a : Option ℕ} {p : ℕ} (h : some (i, j) = askOpt a p) : a = some i ∧ j = p := by
    rcases a with _ | a
    · simp [askOpt] at h
    · simp only [askOpt, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [h.1], h.2⟩
  have hz' : ((cmpRound encB hQ).enc z').length ≤ 2 * b + 3 ∧ j = c.1 - m ∧
      (c.2.1 = some i ∨ c.2.2 = some i) := by
    refine ⟨length_cmpRound_le encB hQ hB z', ?_⟩
    rcases z' with z' | ⟨d, o⟩
    · obtain ⟨h₁, h₂⟩ := hask (show some (i, j) = askOpt c.2.1 (c.1 - m) from h)
      exact ⟨h₂, .inl h₁⟩
    · obtain ⟨-, ⟨-, h⟩ | ⟨z'', hz'', h⟩⟩ := h
      · exact absurd h (by simp)
      · obtain rfl : o = some z'' := hz''
        obtain ⟨h₁, h₂⟩ := hask (show some (i, j) = askOpt c.2.2 (c.1 - m) from h)
        exact ⟨h₂, .inr h₁⟩
  obtain ⟨h₁, rfl, h₃⟩ := hz'
  refine ⟨hz.le.trans ?_, Nat.sub_le _ _, h₃⟩
  rw [show c.1 - (c.1 - m) = m by omega]
  omega

/-- Every saved comparison frame fits in a bound logarithmic in the comparison place, including
the frames at no-op requests between rounds and operands. -/
theorem length_cmpProc_frame_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {c : CmpPar}
    {z : (cmpProc encB hQ).Z} {q : Option (ℕ × ℕ)} (h : (cmpProc encB hQ).Saves c z q) :
    ((cmpProc encB hQ).enc z).length ≤
      2 * (encNat c.1).length + 4 * Nat.card Cmp + 2 * b + 20 := by
  obtain ⟨r, i, hi, -, hcase⟩ := Proc.saves_forDown_cases h
  have hr := length_encFinite_lt r
  have hi' : (encNat i).length ≤ (encNat c.1).length := length_encNat_mono (Nat.le_of_lt_succ hi)
  rcases hcase with ⟨_, hlen⟩ | ⟨z', _, hlen⟩
  · change ((cmpProc encB hQ).enc z).length = _ at hlen
    omega
  · change ((cmpProc encB hQ).enc z).length = _ at hlen
    have hz' := length_cmpRound_le encB hQ hB z'
    omega

theorem length_encNat_mono {m n : ℕ} (h : m ≤ n) : (encNat m).length ≤ (encNat n).length := by
  rw [length_encNat_eq_size, length_encNat_eq_size]
  exact Nat.size_le_size h

/-- The length of the frames of a count. -/
theorem length_cntProc_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {c : CntPar}
    {z : (cntProc encB hQ).Z} {i j : ℕ} (h : (cntProc encB hQ).Saves c z (some (i, j))) :
    let ((place, count), candidate) := c
    ((cntProc encB hQ).enc z).length ≤ 6 * (encNat count).length +
        2 * (encNat (place - j)).length + 4 * Nat.card Cmp + 2 * b + 30 ∧ j ≤ place ∧
      (i < count ∨ i = candidate) := by
  change ((cntProc encB hQ).enc z).length ≤ 6 * (encNat c.1.2).length +
      2 * (encNat (c.1.1 - j)).length + 4 * Nat.card Cmp + 2 * b + 30 ∧ j ≤ c.1.1 ∧
    (i < c.1.2 ∨ i = c.2)
  obtain ⟨r, m, z', -, hm, hr, h, hz⟩ := Proc.saves_forRange h (by simp)
  have hm' : m < c.1.2 := hm
  have hr' : r ≤ m := hr
  obtain ⟨h₁, h₂, h₃⟩ := length_cmpProc_le encB hQ hB (c := (c.1.1, some m, some c.2)) h
  have hl₁ := length_encNat_mono (show r ≤ c.1.2 by omega)
  have hl₂ := length_encNat_mono (show m ≤ c.1.2 by omega)
  refine ⟨hz.le.trans ?_, h₂, ?_⟩
  · have h₁' : ((cntRound encB hQ).enc z').length ≤ _ := h₁
    omega
  · simp only [Option.some.injEq] at h₃
    omega

/-- The length of the frames of a selection. -/
theorem length_selProc_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {c : RankPar}
    {z : (selProc encB hQ).Z} {i j : ℕ} (h : (selProc encB hQ).Saves c z (some (i, j))) :
    ((selProc encB hQ).enc z).length ≤ 16 * (encNat c.count).length +
        2 * (encNat (c.place - j)).length + 4 * Nat.card Cmp + 2 * b + 60 ∧
      j ≤ c.place ∧ i < c.count := by
  obtain ⟨r, m, z', -, hm, hr, h, hz⟩ := Proc.saves_forRange h (by simp)
  have hm' : m < c.count := hm
  have hr' : ∀ i, r = some i → i < m := hr
  have hl₂ := length_encNat_mono (show m ≤ c.count by omega)
  have hlr : (encOption encNat r).length ≤ (encNat c.count).length + 1 := by
    rcases r with _ | i
    · simp
    · have := length_encNat_mono (show i ≤ c.count by have := hr' i rfl; omega)
      simpa using this
  have hz' : ((selRound encB hQ).enc z').length ≤ 8 * (encNat c.count).length +
      2 * (encNat (c.place - j)).length + 4 * Nat.card Cmp + 2 * b + 35 ∧
      j ≤ c.place ∧ i < c.count := by
    have henc₁ : ∀ z : (cntProc encB hQ).Z, (encSum (cntProc encB hQ).enc (encPair encNat
        (encOption (cmpProc encB hQ).enc)) (Sum.inl z)).length =
          ((cntProc encB hQ).enc z).length + 1 := fun z => by
      rw [encSum_inl, List.length_cons]
    have henc₂ : ∀ (r : ℕ) (z : (cmpProc encB hQ).Z), (encSum (cntProc encB hQ).enc (encPair encNat
        (encOption (cmpProc encB hQ).enc)) (Sum.inr (r, some z))).length =
          2 * (encNat r).length + ((cmpProc encB hQ).enc z).length + 3 := fun r z => by
      rw [encSum_inr, List.length_cons, length_encPair, encOption_some, List.length_cons]
      dsimp only
      omega
    rcases z' with z' | ⟨cnt, o⟩
    · obtain ⟨h₁, h₂, h₃⟩ := length_cntProc_le encB hQ hB (c := ((c.place, c.count), m)) (z := z') h
      refine ⟨(henc₁ z').le.trans ?_, h₂, by omega⟩
      omega
    · obtain ⟨hcnt, ⟨-, h⟩ | ⟨z'', hz'', h⟩⟩ := h
      · exact absurd h (by simp)
      · obtain rfl : o = some z'' := hz''
        obtain ⟨h₁, h₂, h₃⟩ := length_cmpProc_le encB hQ hB (c := (c.place, some m, r)) (z := z'') h
        have hcnt' : cnt ≤ max 0 c.count := hcnt
        have hlc := length_encNat_mono (show cnt ≤ c.count by omega)
        refine ⟨(henc₂ cnt z'').le.trans ?_, h₂, ?_⟩
        · omega
        · rcases h₃ with h₃ | h₃
          · simp only [Option.some.injEq] at h₃; omega
          · have := hr' i h₃; omega
  refine ⟨hz.le.trans ?_, hz'.2.1, hz'.2.2⟩
  have := hz'.1
  omega

/-- The length of the frames of the residue of a rank. -/
theorem length_rankRes_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {c : RankPar}
    {z : (rankRes encB hQ).Z} {i j : ℕ} (h : (rankRes encB hQ).Saves c z (some (i, j))) :
    ((rankRes encB hQ).enc z).length ≤ 16 * (encNat c.count).length +
        2 * (encNat (c.place + 4 - j)).length + 4 * Nat.card Cmp + 2 * b + 200 ∧ j ≤ c.place + 4 ∧
      i < c.count := by
  have henc₁ : ∀ z : (selProc encB hQ).Z, (encSum (selProc encB hQ).enc (encPair
      (encOption encNat) (encOption (scanProc encB some_space).enc)) (Sum.inl z)).length =
        ((selProc encB hQ).enc z).length + 1 := fun z => by
    rw [encSum_inl, List.length_cons]
  have henc₂ : ∀ (r : Option ℕ) (z : (scanProc encB some_space).Z),
      (encSum (selProc encB hQ).enc (encPair (encOption encNat)
        (encOption (scanProc encB some_space).enc)) (Sum.inr (r, some z))).length =
        2 * (encOption encNat r).length + ((scanProc encB some_space).enc z).length + 3 :=
    fun r z => by
      rw [encSum_inr, List.length_cons, length_encPair, encOption_some, List.length_cons]
      dsimp only
      omega
  rcases z with z | ⟨r, o⟩
  · obtain ⟨h₁, h₂, h₃⟩ :=
      length_selProc_le encB hQ hB (c := { c with place := c.place + 4 }) (z := z) h
    dsimp only at h₁ h₂ h₃
    refine ⟨(henc₁ z).le.trans ?_, h₂, h₃⟩
    omega
  · obtain ⟨hr, ⟨-, h⟩ | ⟨z, hz, h⟩⟩ := h
    · exact absurd h (by simp)
    · obtain rfl : o = some z := hz
      obtain ⟨q, hq, hq'⟩ : ∃ q, (scanProc encB some_space).Saves (c.place + 4) z q ∧
        some (i, j) = pickAsk ((c, r), q) := h
      rcases r with _ | r
      · rcases q with _ | q <;> simp [pickAsk, askOpt] at hq'
      · rcases q with _ | q
        · simp [pickAsk] at hq'
        · have h' : i = r ∧ j = q := by simpa [pickAsk, askOpt] using hq'
          obtain ⟨rfl, rfl⟩ := h'
          obtain ⟨h₁, h₂, -⟩ := length_scanProc_le encB some_space hq
          have hlt : i < max 0 c.count := hr i rfl
          have hl := length_encNat_mono (show i ≤ c.count by omega)
          refine ⟨(henc₂ (some i) z).le.trans ?_, h₂, by omega⟩
          rw [encOption_some, List.length_cons]
          omega

private theorem rankRes_result_lt {c : RankPar} {r : ℕ}
    (h : (rankRes encB hQ).Res c r) : r < 2 ^ 4 := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  dsimp only
  split_ifs <;> omega

/-- **The length of the frames that a rank saves** at a request: linear in the length of the number
of operands and logarithmic in the distance of the places. -/
theorem length_rankProc_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b) {c : RankPar}
    {z : (rankProc encB hQ).Z} {i j : ℕ} (h : (rankProc encB hQ).Saves c z (some (i, j))) :
    ((rankProc encB hQ).enc z).length ≤ 16 * (encNat c.count).length +
        2 * (encNat (c.place + 4 - j)).length + 4 * Nat.card Cmp + 2 * b + 250 ∧ j ≤ c.place + 4 ∧
      i < c.count := by
  rcases saves_diffProc h (by simp) with ⟨z', h, hz⟩ | ⟨r, z', hr, h, hz⟩
  · obtain ⟨h₁, h₂, h₃⟩ := length_rankRes_le encB hQ hB (c := c) (z := z') h
    refine ⟨hz.le.trans ?_, h₂, h₃⟩
    omega
  · obtain ⟨h₁, h₂, h₃⟩ :=
      length_rankRes_le encB hQ hB (c := { c with place := c.place - 1 }) (z := z') h
    dsimp only at h₁ h₂ h₃
    have hrl := length_encNat_le_of_lt (rankRes_result_lt encB hQ hr)
    have hl := length_encNat_mono (show c.place - 1 + 4 - j ≤ c.place + 4 - j by omega)
    refine ⟨hz.le.trans ?_, by omega, h₃⟩
    omega

private theorem length_cntProc_frame_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b)
    {c : CntPar} {z : (cntProc encB hQ).Z} {q : Option (ℕ × ℕ)}
    (h : (cntProc encB hQ).Saves c z q) :
    let ((place, count), _) := c
    ((cntProc encB hQ).enc z).length ≤
      6 * (encNat count).length + 2 * (encNat place).length + 4 * Nat.card Cmp + 2 * b + 30 := by
  rcases c with ⟨⟨place, count⟩, operand⟩
  change ((cntProc encB hQ).enc z).length ≤ _
  obtain ⟨r, i, _, hi, hr, hcase⟩ := Proc.saves_forRange_cases h
  have hi' : i < count := hi
  have hr' : r ≤ i := hr
  have hcount := length_encNat_mono hi'.le
  have hresult := length_encNat_mono (hr'.trans hi'.le)
  rcases hcase with ⟨_, hz⟩ | ⟨z', hz', hz⟩
  · change ((cntProc encB hQ).enc z).length =
      4 * (encNat r).length + 2 * (encNat i).length + 4 at hz
    omega
  · have hcmp := length_cmpProc_frame_le encB hQ hB
      (c := (place, some i, some operand)) (z := z') hz'
    change ((cntRound encB hQ).enc z').length ≤
      2 * (encNat place).length + 4 * Nat.card Cmp + 2 * b + 20 at hcmp
    change ((cntProc encB hQ).enc z).length = 4 * (encNat r).length +
      2 * (encNat i).length + ((cntRound encB hQ).enc z').length + 5 at hz
    omega

private theorem length_selProc_frame_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b)
    {c : RankPar} {z : (selProc encB hQ).Z} {q : Option (ℕ × ℕ)}
    (h : (selProc encB hQ).Saves c z q) :
    ((selProc encB hQ).enc z).length ≤ 16 * (encNat c.count).length +
      2 * (encNat c.place).length + 4 * Nat.card Cmp + 2 * b + 60 := by
  obtain ⟨r, i, _, hi, hr, hcase⟩ := Proc.saves_forRange_cases h
  have hi' : i < c.count := hi
  have hr' : ∀ j, r = some j → j < i := hr
  have hcount := length_encNat_mono hi'.le
  have hresult : (encOption encNat r).length ≤ (encNat c.count).length + 1 := by
    cases r with
    | none => exact Nat.zero_le _
    | some j =>
      have hj := length_encNat_mono ((hr' j rfl).le.trans hi'.le)
      simpa only [encOption_some, List.length_cons] using Nat.succ_le_succ hj
  rcases hcase with ⟨_, hz⟩ | ⟨z', hz', hz⟩
  · change ((selProc encB hQ).enc z).length = _ at hz
    omega
  · have hround : ((selRound encB hQ).enc z').length ≤ 8 * (encNat c.count).length +
        2 * (encNat c.place).length + 4 * Nat.card Cmp + 2 * b + 35 := by
      rcases Proc.saves_seq hz' with ⟨a, ha, he⟩ | ⟨cnt, hcnt, he⟩
      · have hb := length_cntProc_frame_le encB hQ hB (c := ((c.place, c.count), i)) ha
        change ((selRound encB hQ).enc z').length =
          ((cntProc encB hQ).enc a).length + 1 at he
        dsimp only at hb
        omega
      · have hcnt' : cnt ≤ max 0 c.count := hcnt
        have hcntLen := length_encNat_mono (show cnt ≤ c.count by omega)
        rcases he with ⟨_, he⟩ | ⟨a, ha, he⟩
        · change ((selRound encB hQ).enc z').length = _ at he
          omega
        · have hb := length_cmpProc_frame_le encB hQ hB (c := (c.place, some i, r)) ha
          change ((selRound encB hQ).enc z').length =
            2 * (encNat cnt).length + ((cmpProc encB hQ).enc a).length + 3 at he
          dsimp only at hb
          omega
    change ((selProc encB hQ).enc z).length = _ at hz
    omega

private theorem length_rankRes_frame_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b)
    {c : RankPar} {z : (rankRes encB hQ).Z} {q : Option (ℕ × ℕ)}
    (h : (rankRes encB hQ).Saves c z q) :
    ((rankRes encB hQ).enc z).length ≤ 16 * (encNat c.count).length +
      2 * (encNat (c.place + 4)).length + 4 * Nat.card Cmp + 2 * b + 200 := by
  rcases Proc.saves_seq h with ⟨a, ha, he⟩ | ⟨r, hr, he⟩
  · have hb := length_selProc_frame_le encB hQ hB (c := { c with place := c.place + 4 }) ha
    change ((rankRes encB hQ).enc z).length = ((selProc encB hQ).enc a).length + 1 at he
    dsimp only at hb
    omega
  · have hresult : (encOption encNat r).length ≤ (encNat c.count).length + 1 := by
      cases r with
      | none => exact Nat.zero_le _
      | some i =>
        have hi : ∀ j, some i = some j → j < max 0 c.count := hr
        have hi' := length_encNat_mono (show i ≤ c.count by have := hi i rfl; omega)
        simpa only [encOption_some, List.length_cons] using Nat.succ_le_succ hi'
    rcases he with ⟨_, he⟩ | ⟨a, ha, he⟩
    · change ((rankRes encB hQ).enc z).length = _ at he
      omega
    · obtain ⟨j, hj, _⟩ : ∃ j, (scanProc encB some_space).Saves (c.place + 4) a j ∧
          q = pickAsk ((c, r), j) := ha
      have hb := length_scanProc_frame_le encB some_space hj
      change ((rankRes encB hQ).enc z).length = 2 * (encOption encNat r).length +
        ((scanProc encB some_space).enc a).length + 3 at he
      omega

/-- All rank frames have a uniform bound in the binary count and place, including the
administrative idle requests between scans. -/
theorem length_rankProc_frame_le {b : ℕ} (hB : ∀ d : Dig, (encB d).length ≤ b)
    {c : RankPar} {z : (rankProc encB hQ).Z} {q : Option (ℕ × ℕ)}
    (h : (rankProc encB hQ).Saves c z q) :
    ((rankProc encB hQ).enc z).length ≤ 16 * (encNat c.count).length +
      2 * (encNat (c.place + 4)).length + 4 * Nat.card Cmp + 2 * b + 250 := by
  rcases saves_diffProc_cases h with ⟨a, ha, he⟩ | ⟨r, hr, he⟩
  · have hb := length_rankRes_frame_le encB hQ hB ha
    change ((rankProc encB hQ).enc z).length = ((rankRes encB hQ).enc a).length + 1 at he
    omega
  · have hrLen := length_encNat_le_of_lt (rankRes_result_lt encB hQ hr)
    rcases he with ⟨_, he⟩ | ⟨a, ha, he⟩
    · change ((rankProc encB hQ).enc z).length = 2 * (encNat r).length + 2 at he
      omega
    · have hb := length_rankRes_frame_le encB hQ hB (c := { c with place := c.place - 1 }) ha
      have hp := length_encNat_mono (show c.place - 1 + 4 ≤ c.place + 4 by omega)
      change ((rankProc encB hQ).enc z).length =
        2 * (encNat r).length + ((rankRes encB hQ).enc a).length + 3 at he
      dsimp only at hb
      omega

end Saves

end Cmp

end Cslib.StreamArithmetic
