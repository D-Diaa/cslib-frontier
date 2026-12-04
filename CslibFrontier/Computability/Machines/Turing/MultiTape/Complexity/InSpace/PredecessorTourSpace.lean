/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.PredecessorTour
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunPropFinite

/-!
# Workspace for predecessor-tour control

The control step reads the phase, counters and current node, then produces the next frame and
request or returns an answer. Its workspace is linear in the stored input when the candidate
operations and the graph's request and answer functions have linear-workspace certificates.

## Main results

* `actWithCandidates_inSpace` composes the control step's workspace certificate from these
  operations.
-/

public section

namespace Turing.MultiTapeTM.Tour

open ComputableInSpace

/-- Recover a node from a tour reply in space linear in the encoded reply. -/
theorem answerNode_inSpace {κ : Type} (encK : κ ↪ List Bool) :
    let encReply := encOption (encOption (encSum encNat encK))
    ComputableInSpace answerNode encReply (encOption encK) fun x => (encReply x).length := by
  have hn := sumElim (encA := encNat) (budget_const none)
    (budget_optionSome (budget_id (enc := encK) (.refl _)))
  refine (optionElim none (optionElim none hn)).of_enc_eq ?_
  rintro (_ | (_ | (_ | _))) <;> rfl

/-- Recoding a tour candidate preserves the linear view budget. -/
theorem mapSub_inSpace {I J : Type} {encI : I ↪ List Bool} {encJ : J ↪ List Bool}
    {f : I → J} (hf : ComputableInSpace f encI encJ fun i => (encI i).length) :
    ComputableInSpace (Tour.mapSub f) (Tour.encSub encI) (Tour.encSub encJ)
      fun s => (Tour.encSub encI s).length := by
  have hi := budget_comp_linear hf (snd encUnit encI)
  have hask := Tour.budget_subCandidate (budget_const false) hi
  have hgot := Tour.budget_subCandidate (budget_const true) hi
  have h := Tour.subCases_inSpace (encA := encUnit) (encB := Tour.encSub encJ)
    (budget_const Tour.Sub.enter) (budget_const Tour.Sub.exit) (budget_const Tour.Sub.up) hask hgot
  refine (budget_comp_linear h (budget_prod (budget_const ()) (budget_id (.refl _)))).of_enc_eq ?_
  intro s
  cases s <;> rfl

private theorem phaseCases_inSpace {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {out outBack tally tallyBack : α → β} {chk chkBack back : α × Bool → β}
    (ho : ComputableInSpace out encA encB fun x => (encA x).length)
    (hob : ComputableInSpace outBack encA encB fun x => (encA x).length)
    (hc : ComputableInSpace chk (encPair encA encBool) encB
      fun x => (encPair encA encBool x).length)
    (hcb : ComputableInSpace chkBack (encPair encA encBool) encB
      fun x => (encPair encA encBool x).length)
    (hb : ComputableInSpace back (encPair encA encBool) encB
      fun x => (encPair encA encBool x).length)
    (ht : ComputableInSpace tally encA encB fun x => (encA x).length)
    (htb : ComputableInSpace tallyBack encA encB fun x => (encA x).length) :
    ComputableInSpace (fun (x, ph) => match ph with
      | Phase.out => out x
      | .outBack => outBack x
      | .chk b => chk (x, b)
      | .chkBack b => chkBack (x, b)
      | .back b => back (x, b)
      | .tally => tally x
      | .tallyBack => tallyBack x)
      (encPair encA encPhase) encB fun x => (encPair encA encPhase x).length := by
  have hp := fst encA encUnit
  have h := encPhase_elim_inSpace (budget_comp_linear ho hp) (budget_comp_linear hob hp)
    hc hcb hb (budget_comp_linear ht hp) (budget_comp_linear htb hp)
  refine (h.of_enc_eq ?_).weaken ⟨8, ?_⟩
  · rintro ⟨x, ph⟩
    cases ph <;> rfl
  · rintro ⟨x, ph⟩
    cases ph <;>
      simp only [encPhase_elim, encPhase_toSum, Sum.elim_inl, Sum.elim_inr, encPhase_apply,
        encSum_inl, encSum_inr, length_encPair, List.length_cons] <;> omega

private theorem direction_inSpace :
    ComputableInSpace Phase.fwd encPhase encBool fun x => (encPhase x).length := by
  have h := phaseCases_inSpace (encA := encUnit) (encB := encBool)
    (budget_const true) (budget_const false) (budget_const false) (budget_const true)
    (budget_const false) (budget_const false) (budget_const true)
  exact (budget_comp_linear h (budget_prod (budget_const ()) (budget_id (.refl _)))).of_enc_eq
    fun ph => by cases ph <;> rfl

section Ends

variable {κ ι φ β : Type} (t : Control κ ι φ β)
  {encK : κ ↪ List Bool} {encI : ι ↪ List Bool} {encB : β ↪ List Bool}

/-- The binary count bound is framed before the saved tour frame. -/
private abbrev encEndInput (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :=
  encPair encNat (encFrame encK encI)

/-- A tag followed by either a resumed frame or the answer. -/
private abbrev encEndOutput (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) (encB : β ↪ List Bool) :=
  encSum (encFrame encK encI) encB

private theorem stop_inSpace
    (hout : ComputableInSpace t.out (encOption (encSum encNat encK)) encB
      fun x => (encOption (encSum encNat encK) x).length) :
    ComputableInSpace (fun (K, f) => t.stop K f) (encEndInput encK encI)
      (encEndOutput encK encI encB) fun x => (encEndInput encK encI x).length := by
  let ef := encFrame encK encI
  let ec := encEndInput encK encI
  let eo := encEndOutput encK encI encB
  have hK := fst encNat ef
  have hf := snd encNat ef
  have hflag := snd ec encBool
  have hpair := fst ec encBool
  have go (ph : (ℕ × Frame κ ι) × Bool → Phase)
      (hh : ComputableInSpace ph (encPair ec encBool) encPhase
        fun x => (encPair ec encBool x).length) :
      ComputableInSpace (fun (v, b) => Sum.inl { v.2 with ph := ph (v, b), ctr := v.1 + 1 })
        (encPair ec encBool) eo fun x => (encPair ec encBool x).length := by
    have hg := budget_comp_linear hf hpair
    exact budget_sumInl (encFrame_mk_budget encK encI hh (budget_natSucc
      (budget_comp_linear hK hpair)) (encFrame_tok_budget encK encI hg)
      (encFrame_node_budget encK encI hg) (encFrame_sub_budget encK encI hg))
  have hstart (ph : Phase) := budget_sumInl (encC := encB) (encFrame_mk_budget encK encI
    (budget_const ph) (budget_natSucc hK) (encFrame_tok_budget encK encI hf)
    (encFrame_node_budget encK encI hf) (encFrame_sub_budget encK encI hf))
  have hback := budget_sumInr (encB := ef) (budget_comp_linear hout (budget_optionSome
    (budget_sumInr (encB := encNat) (encFrame_node_budget encK encI
      (budget_comp_linear hf hpair)))))
  have hstep := phaseCases_inSpace (hstart .outBack) (budget_const (.inr (t.out none)))
    (go _ (encPhase_chkBack_inSpace hflag)) (budget_const (.inr (t.out none)))
    (budget_ite hflag hback (budget_const (.inr (t.out none))))
    (hstart .tallyBack) (budget_const (.inr (t.out none)))
  have h := budget_comp_linear hstep
    (budget_prod (budget_id (.refl _)) (encFrame_ph_budget encK encI hf))
  refine h.of_enc_eq ?_
  rintro ⟨K, f⟩
  rcases f with ⟨_|_|b|b|b|_|_, ctr, tok, node, sub⟩ <;> try rfl
  cases b <;> rfl

private theorem finish_inSpace
    (hout : ComputableInSpace t.out (encOption (encSum encNat encK)) encB
      fun x => (encOption (encSum encNat encK) x).length)
    (hfinal : ComputableInSpace t.final encK encBool fun x => (encK x).length) :
    ComputableInSpace (fun (K, f) => t.finish K f) (encEndInput encK encI)
      (encEndOutput encK encI encB) fun x => (encEndInput encK encI x).length := by
  let ef := encFrame encK encI
  let ec := encEndInput encK encI
  have hf := snd encNat ef
  have hlim := budget_natSucc (fst encNat ef)
  have htok := encFrame_tok_budget encK encI hf
  have hctr := encFrame_ctr_budget encK encI hf
  have hnode := encFrame_node_budget encK encI hf
  have hfirst := budget_sumInl (encC := encB) (encFrame_mk_budget encK encI
    (budget_const (.chk false)) hlim (budget_natSub hlim hctr) hnode (budget_const .enter))
  have hbeg (b : Bool) := budget_sumInl (encC := encB) (encFrame_mk_budget encK encI
    (budget_const (.back b)) (budget_natSucc htok) htok hnode (budget_const .enter))
  have hno := budget_const (encIn := ec) (encB := encEndOutput encK encI encB)
    (Bs := fun x => (ec x).length) (.inr (t.out none))
  have hreport {n : ℕ × Frame κ ι → ℕ}
      (hn : ComputableInSpace n ec encNat fun x => (ec x).length) :=
    budget_sumInr (encB := ef) (budget_comp_linear hout
      (budget_optionSome (budget_sumInl (encC := encK) hn)))
  have hyes := hreport htok
  have hcheckFalse := budget_ite (budget_comp_linear hfinal hnode) hyes (hbeg false)
  have hcheckTrue := budget_ite (budget_natLt (budget_natAdd htok hctr) hlim) (hbeg true) hno
  have hp := fst ec encBool
  have hb := snd ec encBool
  have hcase := phaseCases_inSpace hfirst hno
    (budget_ite hb (budget_comp_linear hcheckTrue hp) (budget_comp_linear hcheckFalse hp))
    (budget_ite hb (budget_comp_linear hno hp) (budget_comp_linear (hbeg false) hp))
    (budget_comp_linear hno hp) (hreport (budget_natSub hlim hctr)) (hreport (fst encNat ef))
  have h := budget_comp_linear hcase
    (budget_prod (budget_id (.refl _)) (encFrame_ph_budget encK encI hf))
  refine h.of_enc_eq ?_
  rintro ⟨K, f⟩
  rcases f with ⟨_|_|b|b|b|_|_, ctr, tok, node, sub⟩ <;> try rfl
  all_goals cases b <;> simp [Control.finish]

end Ends

section Step

variable {κ ι φ β Par : Type} (t : Control κ ι φ β)
  {encP : Par ↪ List Bool} {encK : κ ↪ List Bool} {encI : ι ↪ List Bool}
  {encQ : φ ↪ List Bool} {encB : β ↪ List Bool}

private theorem budget_resumingFrame {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {f : α → Frame κ ι} {node : α → κ} {sub : α → Sub ι}
    (hf : ComputableInSpace f encA (encFrame encK encI) S)
    (hn : ComputableInSpace node encA encK S) (hs : ComputableInSpace sub encA (encSub encI) S) :
    ComputableInSpace (fun x => { f x with node := node x, sub := sub x })
      encA (encFrame encK encI) S :=
  encFrame_mk_budget encK encI (encFrame_ph_budget encK encI hf) (encFrame_ctr_budget encK encI hf)
    (encFrame_tok_budget encK encI hf) hn hs

private theorem budget_mapEnd {α : Type} {encA : α ↪ List Bool} {S : α → ℕ}
    {f : α → Frame κ ι ⊕ β}
    (hf : ComputableInSpace f encA (encEndOutput encK encI encB) S) :
    ComputableInSpace (fun x => (f x).map (·, t.nop) id)
      encA (encViewOutput (encFrame encK encI) encQ encB) S :=
  budget_comp_linear (sumElim
    (budget_sumInl (encC := encB) (budget_prod (budget_id (.refl _)) (budget_const t.nop)))
    (budget_sumInr (budget_id (.refl _)))) hf

/-- Frame the parameters and direction before the node whose candidates to enumerate. -/
abbrev encFirstInput (encP : Par ↪ List Bool) (encK : κ ↪ List Bool) :=
  encPair encP (encPair encBool encK)

/-- Frame the parameters, direction and node before the current candidate. -/
abbrev encNextInput (encP : Par ↪ List Bool) (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) :=
  encPair encP (encPair encBool (encPair encK encI))

/-- Frame the node and candidate before the optional answer. -/
abbrev encGotInput (encK : κ ↪ List Bool) (encI : ι ↪ List Bool) (encB : β ↪ List Bool) :=
  encPair encK (encPair encI (encOption encB))

variable (K : Par → ℕ) (first : Par → Bool → κ → Sub ι) (next : Par → Bool → κ → ι → Sub ι)

private theorem ask_got_inSpace
    (hask : ComputableInSpace (fun (node, i) => t.ask node i) (encPair encK encI) encQ
      fun x => (encPair encK encI x).length)
    (hgot : ComputableInSpace (fun (node, i, o) => t.got node i o)
      (encGotInput encK encI encB) (encOption encK) fun x => (encGotInput encK encI encB x).length)
    (hnext : ComputableInSpace (fun (p, b, node, i) => next p b node i)
      (encNextInput encP encK encI) (encSub encI) fun x => (encNextInput encP encK encI x).length) :
    let ei := encPair (encViewInput encP (encFrame encK encI) encB) encI
    let eo := encViewOutput (encFrame encK encI) encQ encB
    (ComputableInSpace (fun ((_, f, _), i) => .inl ({ f with sub := .got i }, t.ask f.node i))
        ei eo fun x => (ei x).length) ∧
      (ComputableInSpace (fun ((p, f, o), i) => match t.got f.node i o with
        | some node => .inl ({ f with node, sub := .enter }, t.nop)
        | none => .inl ({ f with sub := next p f.ph.fwd f.node i }, t.nop))
        ei eo fun x => (ei x).length) := by
  let ef := encFrame encK encI
  let ev := encViewInput encP ef encB
  let ei := encPair ev encI
  have hv := fst ev encI
  have hi := snd ev encI
  have hpar := hv.fst'
  have hf := hv.snd'.fst'
  have ho := hv.snd'.snd'
  have hn := encFrame_node_budget encK encI hf
  have hdir := budget_comp_linear direction_inSpace (encFrame_ph_budget encK encI hf)
  have hnew := budget_comp_linear hnext (budget_prod hpar (budget_prod hdir (budget_prod hn hi)))
  have hrequest := budget_comp_linear hask (budget_prod hn hi)
  have hnone := budget_sumInl (encC := encB) (budget_prod (budget_resumingFrame hf hn hnew)
    (budget_const (encB := encQ) t.nop))
  have hs := fst ei encK
  have hsome := budget_sumInl (encC := encB) (budget_prod
    (budget_resumingFrame (budget_comp_linear hf hs) (snd ei encK) (budget_const .enter))
    (budget_const (encB := encQ) t.nop))
  have hans := budget_comp_linear hgot (budget_prod hn (budget_prod hi ho))
  refine ⟨?_, ?_⟩
  · exact budget_sumInl (budget_prod
      (budget_resumingFrame hf hn (budget_subCandidate (budget_const true) hi)) hrequest)
  · refine (budget_comp_linear (optionElimSnd hnone hsome)
      (budget_prod (budget_id (.refl _)) hans)).of_enc_eq ?_
    rintro ⟨⟨p, f, o⟩, i⟩
    dsimp only [Prod.fst, Prod.snd]
    cases t.got f.node i o <;> rfl

private theorem up_inSpace (idx : Par → κ → ι)
    (hK : ComputableInSpace K encP encNat fun x => (encP x).length)
    (hout : ComputableInSpace t.out (encOption (encSum encNat encK)) encB
      fun x => (encOption (encSum encNat encK) x).length)
    (hfinal : ComputableInSpace t.final encK encBool fun x => (encK x).length)
    (hidx : ComputableInSpace (fun (p, k) => idx p k) (encPair encP encK) encI
      fun x => (encPair encP encK x).length)
    (hgotUp : ComputableInSpace (fun (node, o) => t.gotUp node o)
      (encPair encK (encOption encB)) (encOption encK)
      fun x => (encPair encK (encOption encB) x).length)
    (hnext : ComputableInSpace (fun (p, b, node, i) => next p b node i)
      (encNextInput encP encK encI) (encSub encI) fun x => (encNextInput encP encK encI x).length) :
    let ei := encViewInput encP (encFrame encK encI) encB
    ComputableInSpace (fun (p, f, o) => match t.gotUp f.node o with
      | some node => .inl ({ f with node, sub := next p f.ph.fwd node (idx p f.node) }, t.nop)
      | none => (t.finish (K p) f).map (·, t.nop) id)
      ei (encViewOutput (encFrame encK encI) encQ encB) fun x => (ei x).length := by
  let ef := encFrame encK encI
  let er := encPair ef (encOption encB)
  let ei := encViewInput encP ef encB
  have hv := snd encP er
  have hf := hv.fst'
  have hn := encFrame_node_budget encK encI hf
  have ha := budget_comp_linear hgotUp (budget_prod hn hv.snd')
  have hp := fst encP er
  have hfinish := budget_comp_linear (finish_inSpace t hout hfinal)
    (budget_prod (budget_comp_linear hK hp) hf)
  have hctx := fst ei encK
  have hpar := budget_comp_linear hp hctx
  have hsaved := budget_comp_linear hf hctx
  have hdir := budget_comp_linear direction_inSpace (encFrame_ph_budget encK encI hsaved)
  have hindex := budget_comp_linear hidx
    (budget_prod hpar (encFrame_node_budget encK encI hsaved))
  have hnode := snd ei encK
  have hsub := budget_comp_linear hnext
    (budget_prod hpar (budget_prod hdir (budget_prod hnode hindex)))
  have hsome := budget_sumInl (encC := encB)
    (budget_prod (budget_resumingFrame hsaved hnode hsub) (budget_const (encB := encQ) t.nop))
  have hnone := budget_mapEnd (encQ := encQ) t hfinish
  refine (budget_comp_linear (optionElimSnd hnone hsome)
    (budget_prod (budget_id (.refl _)) ha)).of_enc_eq ?_
  rintro ⟨p, f, o⟩
  dsimp only [Prod.fst, Prod.snd]
  cases t.gotUp f.node o <;> rfl

/-- The indexed tour step uses space linear in its encoded parameter, frame and optional answer.
The predecessor index may use the parameter. Graph edges are handled by requests. -/
theorem actWithCandidates_inSpace (idx : Par → κ → ι)
    (hK : ComputableInSpace K encP encNat fun x => (encP x).length)
    (hfirst : ComputableInSpace (fun (p, b, node) => first p b node)
      (encFirstInput encP encK) (encSub encI) fun x => (encFirstInput encP encK x).length)
    (hnext : ComputableInSpace (fun (p, b, node, i) => next p b node i)
      (encNextInput encP encK encI) (encSub encI) fun x => (encNextInput encP encK encI x).length)
    (hmark : ComputableInSpace t.mark encK encBool fun x => (encK x).length)
    (hfinal : ComputableInSpace t.final encK encBool fun x => (encK x).length)
    (hout : ComputableInSpace t.out (encOption (encSum encNat encK)) encB
      fun x => (encOption (encSum encNat encK) x).length)
    (hidx : ComputableInSpace (fun (p, k) => idx p k) (encPair encP encK) encI
      fun x => (encPair encP encK x).length)
    (hask : ComputableInSpace (fun (node, i) => t.ask node i) (encPair encK encI) encQ
      fun x => (encPair encK encI x).length)
    (hgot : ComputableInSpace (fun (node, i, o) => t.got node i o)
      (encGotInput encK encI encB) (encOption encK) fun x => (encGotInput encK encI encB x).length)
    (haskUp : ComputableInSpace t.askUp encK encQ fun x => (encK x).length)
    (hgotUp : ComputableInSpace (fun (node, o) => t.gotUp node o)
      (encPair encK (encOption encB)) (encOption encK)
      fun x => (encPair encK (encOption encB) x).length) :
    ComputableInSpace (fun (p, f, o) =>
      { t with idx := idx p }.actWithCandidates (first p) (next p) (K p) f o)
      (encViewInput encP (encFrame encK encI) encB)
      (encViewOutput (encFrame encK encI) encQ encB)
      fun x => (encViewInput encP (encFrame encK encI) encB x).length := by
  let ef := encFrame encK encI
  let er := encPair ef (encOption encB)
  let ei := encViewInput encP ef encB
  have hp := fst encP er
  have hf := (snd encP er).fst'
  have hphase := encFrame_ph_budget encK encI hf
  have hctr := encFrame_ctr_budget encK encI hf
  have hnode := encFrame_node_budget encK encI hf
  have hdir := budget_comp_linear direction_inSpace hphase
  have hcand := budget_comp_linear hfirst (budget_prod hp (budget_prod hdir hnode))
  have hdecr := encFrame_mk_budget encK encI hphase (budget_natSub hctr (budget_const 1))
    (encFrame_tok_budget encK encI hf) hnode (budget_const .exit)
  have henter := budget_sumInl (encC := encB) (budget_prod
    (budget_ite (budget_comp_linear hmark hnode) hdecr (budget_resumingFrame hf hnode hcand))
    (budget_const (encB := encQ) t.nop))
  have hstop := budget_comp_linear (stop_inSpace t hout) (budget_prod (budget_comp_linear hK hp) hf)
  have hstep := budget_sumInl (encC := encB)
    (budget_prod (budget_resumingFrame hf hnode (budget_const .up))
      (budget_comp_linear haskUp hnode))
  have hexit := budget_ite (budget_natIsZero hctr) (budget_mapEnd (encQ := encQ) t hstop) hstep
  obtain ⟨has, hgo⟩ := ask_got_inSpace t next hask hgot hnext
  have hup := up_inSpace (encQ := encQ) t K next idx hK hout hfinal hidx hgotUp hnext
  have h := budget_comp_linear (subCases_inSpace henter hexit hup has hgo)
    (budget_prod (budget_id (enc := ei) (.refl _)) (encFrame_sub_budget encK encI hf))
  refine h.of_enc_eq ?_
  rintro ⟨p, ⟨ph, ctr, tok, node, sub⟩, o⟩
  cases sub with
  | enter => cases hmark : t.mark node <;> simp [Control.actWithCandidates, hmark]
  | ask i => rfl
  | got i => cases hgot : t.got node i o <;> simp [Control.actWithCandidates, hgot]
  | exit => simp [Control.actWithCandidates, Control.stop]
  | up => cases hgotUp : t.gotUp node o <;> simp [Control.actWithCandidates, hgotUp, Control.finish]

end Step

end Turing.MultiTapeTM.Tour
