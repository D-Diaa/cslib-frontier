/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.AppendOutput
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WriteTaggedCells
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.Column
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.MultiPass
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import Mathlib.Tactic.FinCases

/-!
# Appending work-tape transcript rows

The row writer extends a valid time-ordered transcript from its current frontier. The same
physical layout is read by the native replay machine one selected column at a time.
A polynomial-time word routine encodes a row from its width, guessed reads, and matching
work actions. It runs only on the current row parameters.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open Cslib.Encoding ComputableInPolyTime

/-- The data needed to encode one physical transcript row. -/
public structure RowRequest where
  /-- The width in physical cells allotted to each symbol. -/
  width : ℕ
  /-- The guessed observations, in work-tape order. -/
  reads : List (Option ℕ)
  /-- The response from the transition lookup. -/
  response : Option Act

/-- The unary width, unary optional reads, and optional lookup response. -/
enc_structure eRowRequest : RowRequest where
  width : encUnary, reads : (encList eSym), response : (encSilentOption eAct)

private abbrev eSlotRequest : ℕ × Option ℕ ↪ List Bool := encProd encUnary eSym

private def taggedSlot (r : ℕ × Option ℕ) : List Bool :=
  (List.range r.1).flatMap fun j => peekWord ((eSym r.2)[j]?)

private theorem taggedSlot_eq (w : ℕ) (v : Option ℕ) :
    taggedSlot (w, v) = tagCells (List.ofFn (fun j : Fin w => (eSym v)[j.val]?)) := by
  simp only [taggedSlot, tagCells, List.ofFn_eq_map, List.flatMap_map]
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]

private theorem taggedSlot_polyTime : ComputableInPolyTime taggedSlot eSlotRequest encBits := by
  have hw := range.comp (fst encUnary eSym)
  have hv : ComputableInPolyTime (fun v => eSym v) eSym encBits := of_eq fun _ => rfl
  have hword := (hv.comp (snd encUnary eSym)).comp (fst eSlotRequest encUnary)
  have hindex := snd eSlotRequest encUnary
  have hpeek : ComputableInPolyTime peekWord (encSilentOption encBool) encBits := of_finite _
  exact flatMapToBitsWithInput hw (hpeek.comp (bitsGetElem? hword hindex))

private abbrev eEntryArgs : Option ℕ × TapeAct ↪ List Bool := encProd eSym eTA
private abbrev eEntryRequest : ℕ × Option ℕ × TapeAct ↪ List Bool := encProd encUnary eEntryArgs

private def taggedEntry (width : ℕ) (entry : Option ℕ × TapeAct) : List Bool :=
  let (report, write, direction) := entry
  peekWord (some write.isSome) ++ peekWord ((encSign direction).head?) ++
    taggedSlot (width, report) ++ taggedSlot (width, write.getD none)

private theorem taggedEntry_eq (w : ℕ) (v : Option ℕ) (a : TapeAct) :
    taggedEntry w (v, a) = tagCells (entryCells w v a) := by
  cases a
  simp [taggedEntry, taggedSlot_eq, entryCells, tagCells, List.append_assoc]

private theorem taggedEntry_polyTime :
    ComputableInPolyTime (fun r : ℕ × (Option ℕ × TapeAct) => taggedEntry r.1 r.2)
      eEntryRequest encBits := by
  let width := fst encUnary eEntryArgs
  let fields := snd encUnary eEntryArgs
  have hreport := (fst eSym eTA).comp fields
  have haction := (snd eSym eTA).comp fields
  have hwrite := (fst (encSilentOption eSym) encSign).comp haction
  have hdir := (snd (encSilentOption eSym) encSign).comp haction
  have hflag : ComputableInPolyTime (fun b => peekWord (some b)) encBool encBits := of_finite _
  have hmove : ComputableInPolyTime (fun d => peekWord ((encSign d).head?)) encSign encBits :=
    of_finite _
  have hread := taggedSlot_polyTime.comp (width.prod hreport)
  have hvalue := taggedSlot_polyTime.comp (width.prod (optionGetDWithInput hwrite (const none)))
  exact bitsAppend (bitsAppend (bitsAppend (hflag.comp (optionIsSome hwrite)) (hmove.comp hdir))
    hread) hvalue

/-- Encode the matched read and action fields of a row in tape order. A controller checks
that both lists have the expected arity before storing the result. -/
public def taggedRowWord (r : RowRequest) : List Bool :=
  (r.reads.zip (r.response.elim [] Act.workTapes)).flatMap (taggedEntry r.width)

/-- The encoder is polynomial in the local request size, independent of the number of earlier
rows or the length of the simulated input. -/
public theorem taggedRowWord_polyTime : ComputableInPolyTime taggedRowWord eRowRequest encBits := by
  have hactions := optionElimWithInput (body := fun (_ : RowRequest) a => a.workTapes)
    eRowRequest_response_deg.computableInPolyTime (const [])
    (eAct_workTapes_deg.computableInPolyTime.comp (snd eRowRequest eAct))
  have hentries := (zip eSym eTA).comp (eRowRequest_reads_deg.computableInPolyTime.prod hactions)
  have hwidth := eRowRequest_width_deg.computableInPolyTime.comp (fst eRowRequest eEntryArgs)
  exact flatMapToBitsWithInput hentries
    (taggedEntry_polyTime.comp (hwidth.prod (snd eRowRequest eEntryArgs)))

/-- The nonblank flag for a lookup response whose work actions match the number of reads. -/
@[expose] public def rowActionFlag (r : RowRequest) : List Bool :=
  r.response.elim [] fun action =>
    flagWord (action.workTapes.length == r.reads.length)

/-- The flag is computed from the current row request. It distinguishes a valid action on
zero tapes from a missing response. -/
public theorem rowActionFlag_polyTime : ComputableInPolyTime rowActionFlag eRowRequest encBits := by
  have hreads := (length_list eSym).comp
    (eRowRequest_reads_deg.computableInPolyTime.comp (fst eRowRequest eAct))
  have hactions := (length_list eTA).comp
    (eAct_workTapes_deg.computableInPolyTime.comp (snd eRowRequest eAct))
  exact optionElimWithInput eRowRequest_response_deg.computableInPolyTime (const [])
    (linear_flagWord.computableInPolyTime.comp (beq hactions hreads))

/-- A nonblank flag supplies a matched response and the arity equality needed by the writer. -/
public theorem rowActionFlag_ne_nil_iff (r : RowRequest) : rowActionFlag r ≠ [] ↔
    ∃ action, r.response = some action ∧ action.workTapes.length = r.reads.length := by
  cases h : r.response with
  | none => simp [rowActionFlag, h]
  | some action => simp [rowActionFlag, h, flagWord]

/-- For a row of the expected arity, the word routine produces exactly the writer's
canonical encoding. -/
public theorem taggedRowWord_of_row {k : ℕ} (w : ℕ) (row : WorkTranscriptRow k) (action : Act)
    (ha : action.workTapes = List.ofFn row.action) :
    taggedRowWord ⟨w, List.ofFn row.read, some action⟩ = tagCells (rowCells w row) := by
  have hzip : (List.ofFn row.read).zip (List.ofFn row.action) =
      (List.finRange k).map (fun i => (row.read i, row.action i)) := by
    rw [← List.ofFn_eq_map]
    apply List.ext_getElem (by simp)
    intro j hj _
    simp [List.getElem_zip]
  simp only [taggedRowWord, Option.elim_some, ha, hzip, List.flatMap_map, rowCells,
    tagCells, List.flatMap_assoc]
  apply List.flatMap_congr
  intro i _
  exact taggedEntry_eq w (row.read i) (row.action i)

/-- A row request for a selected action is bounded solely by the description when its
width, number of reads, and read symbols fit the description. -/
public theorem length_rowRequest_le (d : Desc) (w : ℕ) (reads : List (Option ℕ))
    {entry : Key × Act} (hentry : entry ∈ d.table) (hw : w ≤ descLen d + 2)
    (hr : reads.length ≤ d.tapes) (hread : ∀ o ∈ reads, o.getD 0 ≤ descLen d + 1) :
    (eRowRequest ⟨w, reads, some entry.2⟩).length + 1 ≤ 12 * (descLen d + 1) ^ 2 := by
  have ha := length_act_le hentry
  have hreads := (length_cells_le hread).trans
    (Nat.mul_le_mul_right _ (hr.trans (tapes_le d)))
  simp only [eRowRequest_apply, length_encProd, encUnary_apply, List.length_replicate,
    encSilentOption_some, List.length_cons]
  nlinarith

private def packTapes (i : Fin 3) : Fin 3 ↪ Fin 5 :=
  threeTapes (Fin.castAdd 2 i) 3 4
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (fun h => by have he := congrArg Fin.val h; have hi := i.isLt; simp at he; omega)
    (by decide)

/-- Pack unary width, encoded reads, and the optional response into one request.
The last two registers are initially blank. -/
public noncomputable def prepareRowRequest :=
  (appendWorkField true (packTapes 0)).seq
    ((appendWorkField true (packTapes 1)).seq (appendWorkField false (packTapes 2)))

/-- The three local source words, the blank scratch tape, and the packed prefix. -/
@[expose] public def rowRequestWords (r : RowRequest) (packed : List Bool) : Fin 5 → List Bool :=
  ![encUnary r.width, encList eSym r.reads, encSilentOption eAct r.response, [], packed]

private theorem rowRequestWords_update (r : RowRequest) (v w : List Bool) :
    Function.update (rowRequestWords r v) 4 w = rowRequestWords r w := by
  funext j
  fin_cases j <;> simp [rowRequestWords]

private theorem prepareRowPart_run (r : RowRequest) (x v : List Bool) (p : ℕ)
    (framed : Bool) (i : Fin 3) :
    let field := rowRequestWords r [] (Fin.castAdd 2 i)
    let written := if framed then delimit field else field
    TransformsWordsAt (appendWorkField framed (packTapes i)) x p p (rowRequestWords r v)
      (rowRequestWords r (v ++ written)) []
      (4 * field.length + 2 * v.length + written.length + 15)
      (2 * field.length + 3 * v.length + 2 * written.length + 24) := by
  dsimp only
  let field := rowRequestWords r [] (Fin.castAdd 2 i)
  let written := if framed then delimit field else field
  have hpart : rowRequestWords r v (packTapes i 0) = field := by
    change rowRequestWords r v (Fin.castAdd 2 i) = _
    fin_cases i <;> rfl
  have h := appendWorkField_run framed (packTapes i) x p (rowRequestWords r v) rfl
  change TransformsWordsAt _ _ _ _ _ _ _
    (4 * (rowRequestWords r v (packTapes i 0)).length + 2 * v.length + _ + 15)
    (2 * (rowRequestWords r v (packTapes i 0)).length + 3 * v.length + 2 * _ + 24) at h
  rw [hpart] at h
  change TransformsWordsAt _ _ _ _ _ (Function.update (rowRequestWords r v) 4 (v ++ written))
    _ _ _ at h
  rwa [rowRequestWords_update] at h

/-- Packing costs linear time and workspace in the request, irrespective of how much of
the simulated computation has already been recorded. -/
public theorem prepareRowRequest_run (r : RowRequest) (x : List Bool) (p : ℕ) :
    let word := eRowRequest r
    TransformsWordsAt prepareRowRequest x p p (rowRequestWords r []) (rowRequestWords r word) []
      (100 * (word.length + 1)) (100 * (word.length + 1)) := by
  let width := encUnary r.width
  let reads := encList eSym r.reads
  let action := encSilentOption eAct r.response
  let p₀ := delimit width
  let p₁ := p₀ ++ delimit reads
  have hp : p₁ ++ action = eRowRequest r := by
    simp only [p₁, p₀, List.append_assoc]
    rfl
  have h₀ := prepareRowPart_run r x [] p true 0
  have h₁ := prepareRowPart_run r x p₀ p true 1
  have h₂ := prepareRowPart_run r x p₁ p false 2
  change TransformsWordsAt _ _ _ _ _ (rowRequestWords r (p₁ ++ action)) [] _ _ at h₂
  rw [hp] at h₂
  have hlen := congrArg List.length hp
  simp only [p₀, p₁, List.length_append, length_delimit] at hlen
  refine (h₀.seq (h₁.seq h₂)).mono ?_ ?_
  · change (4 * width.length + 2 * ([] : List Bool).length + p₀.length + 15) +
      ((4 * reads.length + 2 * p₀.length + (delimit reads).length + 15) +
        (4 * action.length + 2 * p₁.length + action.length + 15)) ≤ _
    simp only [p₀, p₁, List.length_nil, List.length_append, length_delimit]
    omega
  · change (2 * width.length + 3 * ([] : List Bool).length + 2 * p₀.length + 24) +
      ((2 * reads.length + 3 * p₀.length + 2 * (delimit reads).length + 24) +
        (2 * action.length + 3 * p₁.length + 2 * action.length + 24)) ≤ _
    simp only [p₀, p₁, List.length_nil, List.length_append, length_delimit]
    omega

/-- A fixed native machine packs the local width, guessed reads, and lookup response,
then encodes and appends one row to the transcript. The writer reads the encoder's output
register and starts its destination head at the end of the earlier rows.
The bound charges the request and new row, and it is independent of the earlier transcript. -/
public theorem exists_encodeAndWriteRow :
    ∃ scratch factor degree : ℕ,
      ∀ {K : ℕ} (fields : Fin 5 ↪ Fin K) (registers : Fin (scratch + 3) ↪ Fin K)
        (writer : Fin 2 ↪ Fin K),
        registers (Fin.natAdd (scratch + 1) (0 : Fin 2)) = fields 4 →
        writer 0 = registers ((Fin.last scratch).castAdd 2) →
        writer 1 ≠ fields 4 →
        ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State),
          ∀ {k w : ℕ} {input : List Bool} (c : Cfg K Bool Unit input)
            (start : ℤ) (rows : List (WorkTranscriptRow k)) (row : WorkTranscriptRow k)
            (action : Act),
            action.workTapes = List.ofFn row.action →
            let request : RowRequest := ⟨w, List.ofFn row.read, some action⟩
            let word := rowCells w row
            let encoded := eRowRequest request
            let cost := factor * (encoded.length + 1) ^ degree
            (∀ i, c.workTapes (fields i) = tapeOfList (rowRequestWords request [] i)) →
            (∀ i, c.workTapePos (fields i) = 0) →
            (∀ i, c.workTapes (registers i) = tapeOfList []) →
            (∀ i, c.workTapePos (registers i) = 0) →
            RowsAt w (c.workTapes (writer 1)) start rows →
            c.workTapePos (writer 1) = entryPos w 0 (rows.length * k) start →
            let packed := Function.update c.workTapes (fields 4) (tapeOfList encoded)
            let tapes := Function.update (Function.update packed (writer 0)
              (tapeOfList (tagCells word))) (writer 1)
              (CopyBlock.writeBlock (c.workTapes (writer 1)) (c.workTapePos (writer 1))
                (fun z => word[z.toNat]?.getD none) word.length)
            let heads := Function.update (Function.update c.workTapePos (writer 0)
              (2 * word.length : ℤ)) (writer 1) (entryPos w 0 ((rows ++ [row]).length * k) start)
            RunsBetween tm c { c with workTapes := tapes, workTapePos := heads }
              (100 * (encoded.length + 1) + cost + 4 * word.length + 7)
              (100 * (encoded.length + 1) + cost + 2 * encoded.length + 8 * word.length +
                3 * scratch + 22 + 3 * K) ∧
            RowsAt w (tapes (writer 1)) start (rows ++ [row]) := by
  obtain ⟨s, C, D, hexists⟩ := taggedRowWord_polyTime.exists_runsBetween_onWords true
  refine ⟨s, C, D, fun {K} fields registers writer hpack hsource hdest => ?_⟩
  obtain ⟨State, hState, encoder, hencoder⟩ := hexists registers
  refine ⟨_, inferInstance, (prepareRowRequest.extendTapes fields).seq
    (encoder.seq (writeTaggedCells.extendTapes writer)), ?_⟩
  intro k w input c start rows row action ha request word encoded cost hfields hfieldHeads
    hblank hheads hrows hpos
  let tagged := tagCells word
  let prepared := { c with
    workTapes := Function.update c.workTapes (fields 4) (tapeOfList encoded) }
  let mid := { prepared with
    workTapes := Function.update prepared.workTapes (writer 0) (tapeOfList tagged) }
  have hp := prepareRowRequest_run request input c.inputPos.val
  dsimp only at hp
  rw [← rowRequestWords_update request [] encoded] at hp
  have hprepare := TransformsWordsAt.runsBetween_update fields c hp hfields hfieldHeads
  have hwords (i : Fin (s + 3)) :
      prepared.workTapes (registers i) = tapeOfList (onWordsRegisters s encoded i) := by
    change Function.update c.workTapes (fields 4) (tapeOfList encoded) (registers i) = _
    rw [← hpack]
    by_cases hi : i = Fin.natAdd (s + 1) (0 : Fin 2)
    · subst i
      simp [onWordsRegisters]
    · simp [onWordsRegisters, hi, registers.injective.ne hi, hblank]
  have heq : encBits (taggedRowWord request) = tagged := taggedRowWord_of_row w row action ha
  have hencode := hencoder prepared request hwords hheads
  rw [heq, ← hsource] at hencode
  have hzero : c.workTapePos (writer 0) = 0 := hsource ▸ hheads _
  have hsrc (i : ℕ) : mid.workTapes (writer 0) (mid.workTapePos (writer 0) + i) = tagged[i]? := by
    change Function.update prepared.workTapes (writer 0) (tapeOfList tagged) (writer 0)
      (c.workTapePos (writer 0) + i) = _
    rw [Function.update_self, hzero, zero_add, tapeOfList_ofNat]
  have hwrite := WriteTaggedCells.runsBetween_extendTapes writer mid word hsrc
  have hhead : c.workTapePos (writer 1) + word.length =
      entryPos w 0 ((rows ++ [row]).length * k) start := by
    change c.workTapePos (writer 1) + (rowCells w row).length = _
    rw [hpos, length_rowCells, List.length_append, List.length_singleton]
    simp only [entryPos, Nat.cast_zero, add_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
    ring
  have hkeep : mid.workTapes (writer 1) = c.workTapes (writer 1) := by
    change Function.update prepared.workTapes (writer 0) (tapeOfList tagged) (writer 1) = _
    rw [Function.update_of_ne (writer.injective.ne (by decide : (1 : Fin 2) ≠ 0))]
    exact Function.update_of_ne hdest _ _
  have hcompose := hencode.seq hwrite
  change RunsBetween _ _ { mid with
    workTapes := Function.update mid.workTapes (writer 1) (CopyBlock.writeBlock
      (mid.workTapes (writer 1)) (c.workTapePos (writer 1)) (fun z => word[z.toNat]?.getD none)
      word.length)
    workTapePos := Function.update (Function.update c.workTapePos (writer 0)
      (c.workTapePos (writer 0) + 2 * word.length)) (writer 1)
      (c.workTapePos (writer 1) + word.length) } _ _ at hcompose
  rw [hkeep, hzero, zero_add, hhead] at hcompose
  have htag : tagged.length = 2 * word.length := length_tagCells _
  have hpackSpace : K - 5 ≤ K := Nat.sub_le _ _
  have hspace : K - (s + 3) ≤ K := Nat.sub_le _ _
  have hwriter : K - 2 ≤ K := Nat.sub_le _ _
  constructor
  · refine (hprepare.seq hcompose).mono ?_ ?_
    · change 100 * (encoded.length + 1) + (cost + tagged.length + 6 + (2 * word.length + 1)) ≤ _
      omega
    · change (100 * (encoded.length + 1) + (K - 5)) +
        (cost + 2 * encoded.length + 2 * tagged.length + 3 * s + 18 + (K - (s + 3)) +
          (4 * word.length + 4 + (K - 2))) ≤ _
      omega
  · rw [Function.update_self, hpos]
    exact hrows.writeRow row

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
