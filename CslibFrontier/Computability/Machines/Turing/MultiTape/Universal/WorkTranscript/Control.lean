/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendCursor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.InputHead

/-!
# Transition lookup for a transcript control pass

The control pass has the current state, a bounded observation from the physical input
cursor, and the guessed work-symbol vector. Its transition request contains only the
description and these local values. In particular it contains neither the input word
nor the work-tape contents accumulated during the run.
-/

namespace Turing.MultiTapeTM.Universal.WorkTranscriptRow

open ComputableInO

/-- A request contains the framed description followed by the transition key. -/
public abbrev eLookupRequest : Desc × Key ↪ List Bool := encProd eDesc eKey

/-- The selected action, if a transition matches the local observations. -/
@[expose] public def lookupAction (r : Desc × Key) : Option Act :=
  (r.1.table.find? (·.1 = r.2)).map Prod.snd

/-- The capped input symbol selects the same transition as the original input symbol. -/
public theorem lookupAction_clip (d : Desc) (q : ℕ) (input : Option ℕ)
    (work : List (Option ℕ)) :
    lookupAction (d, ⟨q, input.map (min (descLen d + 1)), work⟩) =
      lookupAction (d, ⟨q, input, work⟩) :=
  congrArg (Option.map Prod.snd) (find?_clip d q work input (descLen d + 1) (Nat.lt_succ_self _))

private theorem lookupAction_inO :
    ComputableInO lookupAction eLookupRequest (encOption eAct)
      (fun r => ((eLookupRequest r).length + 1) ^ 3) (fun r => (eLookupRequest r).length) := by
  have hk := (ComputableInDegree.snd eDesc eKey).inO_one
  have ht := eDesc_table_inO.comp_linear (ComputableInDegree.fst eDesc eKey).inO_one
  have hmap := optionMap_linear (ComputableInDegree.snd eKey eAct)
  refine (hmap.comp_linear (find_inO hk ht)).mono 10 (fun r => ?_) (fun r => ?_)
  all_goals
    dsimp only [Function.comp_apply]
    have hd : (eDesc r.1).length ≤ (eLookupRequest r).length :=
      length_le_encProd_left eDesc eKey r
    have hk : (eKey r.2).length ≤ (eLookupRequest r).length :=
      length_le_encProd_right eDesc eKey r
    have ht := (eDesc_table_length_le r.1).trans hd
    have hn := (table_le r.1).trans hd
    generalize (eLookupRequest r).length = n at *
  · have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add_right hn 1)
      (Nat.add_le_add_right ht 1))
      (show (encList (encProd eKey eAct) r.1.table).length +
        (eKey r.2).length + 1 ≤ 2 * (n + 1) by omega)
    have hcube := Nat.le_self_pow (a := n + 1) (n := 3) (by decide)
    nlinarith [hm]
  · omega

/-- If the active state and guessed reads fit the description, the packed request length is
bounded by the description alone. The guess count is limited to the declared tape count. -/
public theorem length_lookupRequest_le (d : Desc) (q : ℕ) (inp : Option ℕ)
    (work : List (Option ℕ))
    (hq : q ≤ descLen d) (hi : inp.getD 0 ≤ descLen d + 1)
    (hn : work.length ≤ d.tapes) (hw : ∀ o ∈ work, o.getD 0 ≤ descLen d + 1) :
    (eLookupRequest (d, ⟨q, inp, work⟩)).length + 1 ≤ 8 * (descLen d + 1) ^ 2 := by
  have hni := length_eSym_le hi
  have hn' := hn.trans (tapes_le d)
  have hc := (length_cells_le hw).trans (Nat.mul_le_mul_right _ hn')
  simp only [eLookupRequest, length_encProd, eKey_apply, encUnary_apply,
    List.length_replicate, descLen] at *
  nlinarith

/-- The packed request is on the input tape of the word subroutine. Its other selected
work tapes are blank. -/
@[expose] public def lookupRegisters (scratch : ℕ) (r : Desc × Key) :
    Fin (scratch + 3) → List Bool :=
  Function.update (fun _ => []) (Fin.natAdd (scratch + 1) (0 : Fin 2)) (eLookupRequest r)

/-- A fixed native lookup works on embedded work registers. The input cursor, work-head
positions and unselected tapes stay where they started. Only the response register changes.
When the read vector is bounded by the description, so are the time and space of the lookup,
regardless of the input word's length or the already accumulated transcript. -/
public theorem exists_lookupAction :
    ∃ scratch, ∀ {K : ℕ} (registers : Fin (scratch + 3) ↪ Fin K),
      ∃ (State : Type) (_ : Finite State) (tm : MultiTapeTM K Bool State) (C : ℕ),
        ∀ (d : Desc) (q : ℕ) (inp : Option ℕ) (work : List (Option ℕ))
          {x : List Bool} (c : Cfg K Bool Unit x),
          q ≤ descLen d → work.length ≤ d.tapes →
          (∀ o ∈ work, o.getD 0 ≤ descLen d + 1) →
          (∀ i, c.workTapes (registers i) = tapeOfList (lookupRegisters scratch
            (d, ⟨q, inp.map (min (descLen d + 1)), work⟩) i)) →
          (∀ i, c.workTapePos (registers i) = 0) →
          let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
          let size := 8 * (descLen d + 1) ^ 2
          RunsBetween tm c
            { c with
              workTapes := Function.update c.workTapes (registers ((Fin.last scratch).castAdd 2))
                (tapeOfList response) }
            (C * (size ^ 3 + size + 1) + 6) ((3 * C + 2) * size + 3 * scratch + 18 + K) := by
  obtain ⟨b, ⟨k, State, _, tm, htm⟩, hsize⟩ := Internal.NormalForm.inO lookupAction_inO
  let body := (tm.onWords true).freezeInput
  refine ⟨k, fun {K} e => ⟨_, inferInstance, body.extendTapes e, b, ?_⟩⟩
  intro d q inp work x c hq hn hw hwords hhead
  let clipped := inp.map (min (descLen d + 1))
  let r : Desc × Key := (d, ⟨q, clipped, work⟩)
  let response := encOption eAct (lookupAction (d, ⟨q, inp, work⟩))
  let out := (Fin.last k).castAdd 2
  let tapes := Function.update c.workTapes (e out) (tapeOfList response)
  have heq : encOption eAct (lookupAction r) = response := by
    exact congrArg (encOption eAct) (lookupAction_clip d q inp work)
  have hcall := (((htm r).onWords true).words
    (fun _ => rfl) (fun _ _ _ h => h)).freezeInput x c.inputPos
  change TransformsWordsAt body x _ _ (lookupRegisters k r)
    (Function.update (lookupRegisters k r) out (encOption eAct (lookupAction r))) [] _ _ at hcall
  rw [heq] at hcall
  have hout (i : Fin (k + 3)) :
      tapes (e i) = tapeOfList (Function.update (lookupRegisters k r) out response i) := by
    by_cases h : i = out
    · subst i
      simp [tapes]
    · simp [tapes, Function.update_of_ne h, Function.update_of_ne (e.injective.ne h),
        hwords i, r, clipped]
  have hframe (i : Fin K) (hi : i ∉ Set.range e) : tapes i = c.workTapes i :=
    Function.update_of_ne (fun h => hi ⟨out, h.symm⟩) _ _
  obtain ⟨pos, hp, hrun⟩ :=
    hcall.runsBetween_extendTapes e c rfl hwords hhead hout hframe
  have hp' : pos = c.inputPos := Fin.ext hp
  subst pos
  rw [List.append_nil] at hrun
  have hclip : clipped.getD 0 ≤ descLen d + 1 := by
    cases inp with
    | none => exact Nat.zero_le _
    | some a => exact Nat.min_le_left _ _
  have hrequest := length_lookupRequest_le d q clipped work hq hclip hn hw
  change (eLookupRequest r).length + 1 ≤ _ at hrequest
  have hresp : response.length ≤ b * ((eLookupRequest r).length + 1) := by
    rw [← heq]
    exact hsize r
  let size := 8 * (descLen d + 1) ^ 2
  change _ ≤ size at hrequest
  have hp := Nat.pow_le_pow_left hrequest 3
  have hlen : (eLookupRequest r).length ≤ size := (Nat.le_succ _).trans hrequest
  have hlarge := Nat.mul_le_mul_left b hrequest
  have hsmall := hresp.trans hlarge
  refine hrun.mono ?_ ?_
  · have hh := Nat.mul_le_mul_left b (Nat.add_le_add_right hp 1)
    have h := Nat.add_le_add_right (Nat.add_le_add hh hsmall) 6
    convert h using 1
    ring
  · have h := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hlarge (Nat.mul_le_mul_left 2 hlen))
        (Nat.mul_le_mul_left 2 hsmall))
      (show 3 * k + 18 + (K - (k + 3)) ≤ 3 * k + 18 + K from Nat.add_le_add_left
        (Nat.sub_le _ _) _)
    change b * ((eLookupRequest r).length + 1) + 2 * (eLookupRequest r).length +
      2 * response.length + 3 * k + 18 + (K - (k + 3)) ≤
        (3 * b + 2) * size + 3 * k + 18 + K
    rw [show (3 * b + 2) * size = b * size + 2 * size + 2 * (b * size) by ring]
    omega

end Turing.MultiTapeTM.Universal.WorkTranscriptRow
