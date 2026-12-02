/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Proc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp

/-!
# Procedures without scripts

A procedure with a script ends for any answers to its requests. A search, for instance of the tree
of a configuration, ends for the right answers only. It is a *raw* procedure: frames and the answer
on a frame, with the relation of its runs for given answers.

## Main definitions

* `Turing.MultiTapeTM.RawProc`: raw procedures.
* `Turing.MultiTapeTM.RawProc.RunsTo`: the runs of a raw procedure.
* `Turing.MultiTapeTM.Proc.raw`: a procedure, without its script.

## Main results

* `Turing.MultiTapeTM.Proc.runsTo_raw`: the run of the script.
* `Turing.MultiTapeTM.RawProc.RunsTo.congr`: runs depend on the answers that occur.
* `Turing.MultiTapeTM.RawProc.RunsTo.comap`: runs using decoded parameters.
* `Turing.MultiTapeTM.RawProc.RunsTo.mapAsk`: translating requests preserves the corresponding runs.
* `Turing.MultiTapeTM.RawProc.RunsTo.recode`: translating replies and results preserves the run.
* `Turing.MultiTapeTM.RawProc.RunsTo.calls`: the runs of a body that follows a raw procedure.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace

/-- A procedure with parameters `Par`, requests `Q`, answers `β` and results `R`, without a
script. -/
structure RawProc {Par Q β R : Type} (encP : Par ↪ List Bool) (encQ : Q ↪ List Bool)
    (encB : β ↪ List Bool) (encR : R ↪ List Bool) where
  /-- The frames. -/
  Z : Type
  /-- The encoding of the frames. -/
  enc : Z ↪ List Bool
  /-- The first frame. -/
  start : Par → Z
  /-- The answer on a frame and a returned value. -/
  view : Par × (Z × Option β) → (Z × Q) ⊕ R
  /-- The frames that may be saved at a request. -/
  Saves : Par → Z → Q → Prop
  start_space : ComputableInSpace start encP enc fun p => (encP p).length
  view_space : ComputableInSpace view (encProcViewInput encP enc encB)
    (encProcViewOutput enc encQ encR) fun p => (encProcViewInput encP enc encB p).length

variable {Par Q β R σ : Type} {encP : Par ↪ List Bool} {encQ : Q ↪ List Bool}
  {encB : β ↪ List Bool} {encR : R ↪ List Bool}

/-- A procedure, without its script. -/
@[expose] def Proc.raw (p : Proc encP encQ encB encR) : RawProc encP encQ encB encR where
  Z := p.Z
  enc := p.enc
  start := p.start
  view := p.view
  Saves := p.Saves
  start_space := p.start_space
  view_space := p.view_space

namespace RawProc

/-- Supply a raw procedure with parameters decoded from another representation. -/
@[expose] def comap {Par' : Type} {encP' : Par' ↪ List Bool} (k : RawProc encP encQ encB encR)
    (f : Par' → Par) (hf : ComputableInSpace f encP' encP fun x => (encP' x).length) :
    RawProc encP' encQ encB encR where
  Z := k.Z
  enc := k.enc
  start x := k.start (f x)
  view x := k.view (f x.1, x.2)
  Saves x := k.Saves (f x)
  start_space := budget_comp_linear k.start_space hf
  view_space := Proc.comap_view_space k.view_space hf

/-- Translate requests into the interpreter's request type using the current parameters. -/
@[expose] def mapAsk {Q' : Type} {encQ' : Q' ↪ List Bool} (k : RawProc encP encQ encB encR)
    (f : Par × Q → Q')
    (hf : ComputableInSpace f (encPair encP encQ) encQ' fun x => (encPair encP encQ x).length) :
    RawProc encP encQ' encB encR where
  Z := k.Z
  enc := k.enc
  start := k.start
  view x := (k.view x).map (Prod.map id fun q => f (x.1, q)) id
  Saves p z q' := ∃ q, k.Saves p z q ∧ q' = f (p, q)
  start_space := k.start_space
  view_space := Proc.mapAsk_view_space k.view_space hf

/-- Decode the interpreter's replies and encode the procedure's result. Requests and
suspended frames keep their original types and encodings. -/
@[expose] def recode {β' R' : Type} {encB' : β' ↪ List Bool} {encR' : R' ↪ List Bool}
    (k : RawProc encP encQ encB encR) (decode : β' → β) (encode : R → R')
    (hd : ComputableInSpace decode encB' encB fun b => (encB' b).length)
    (he : ComputableInSpace encode encR encR' fun r => (encR r).length) :
    RawProc encP encQ encB' encR' where
  Z := k.Z
  enc := k.enc
  start := k.start
  view := fun (p, z, reply) => (k.view (p, z, reply.map decode)).map id encode
  Saves := k.Saves
  start_space := k.start_space
  view_space := by
    have hpar := fst encP (encPair k.enc (encOption encB'))
    have hrest := snd encP (encPair k.enc (encOption encB'))
    have hdecode := budget_comp_linear (optionElim none (budget_optionSome hd)) hrest.snd'
    have hv := budget_comp_linear k.view_space (budget_prod hpar (budget_prod hrest.fst' hdecode))
    have hencode := sumElim
      (budget_sumInl (encC := encR') (budget_id (.refl fun z => (encPair k.enc encQ z).length)))
      (budget_sumInr (encB := encPair k.enc encQ) he)
    refine (budget_comp_linear hencode hv).of_enc_eq ?_
    rintro ⟨p, z, o⟩
    have h : o.map decode = o.elim none (fun b => some (decode b)) := by cases o <;> rfl
    change (encProcViewOutput k.enc encQ encR')
        ((k.view (p, z, o.map decode)).map id encode) =
      (encProcViewOutput k.enc encQ encR')
        ((k.view (p, z, o.elim none (fun b => some (decode b)))).elim Sum.inl (Sum.inr ∘ encode))
    rw [h]
    cases k.view (p, z, o.elim none (fun b => some (decode b))) <;> rfl

/-- The answer of a procedure that may not have started. -/
@[expose] def again (k : RawProc encP encQ encB encR) (x : Par) (z : Option k.Z) (o : Option β) :
    (k.Z × Q) ⊕ R :=
  z.elim (k.view (x, (k.start x, none))) fun z => k.view (x, (z, o))

theorem again_eq (k : RawProc encP encQ encB encR) (x : Par) (z : Option k.Z) (o : Option β) :
    again k x z o = k.view (x, z.elim (k.start x, none) fun z => (z, o)) := by
  cases z <;> rfl

theorem again_space (k : RawProc encP encQ encB encR) :
    ComputableInSpace (fun p : (Par × Option β) × Option k.Z => again k p.1.1 p.2 p.1.2)
      (encPair (encPair encP (encOption encB)) (encOption k.enc)) (encSum (encPair k.enc encQ) encR)
      fun p => (encPair (encPair encP (encOption encB)) (encOption k.enc) p).length := by
  have hx := fst encP (encOption encB)
  have h₁ := budget_comp_linear k.view_space (budget_prod hx
    (budget_prod (budget_comp_linear k.start_space hx) (budget_const none)))
  have hp := fst (encPair encP (encOption encB)) k.enc
  have h₂ := budget_comp_linear k.view_space (budget_prod hp.fst'
    (budget_prod (snd (encPair encP (encOption encB)) k.enc) hp.snd'))
  exact optionElimSnd h₁ h₂

variable (k : RawProc encP encQ encB encR)

/-- The runs of a raw procedure from a frame, a returned value and a state, if `oracle` answers the
requests. -/
inductive RunsTo (x : Par) (oracle : Q → σ → β × σ) : k.Z × Option β → σ → R × σ → Prop
  /-- A result. -/
  | ret {c : k.Z × Option β} {s : σ} {r : R} : k.view (x, c) = .inr r → RunsTo x oracle c s (r, s)
  /-- A request. -/
  | ask {c : k.Z × Option β} {s : σ} {z : k.Z} {q : Q} {t : R × σ} : k.view (x, c) = .inl (z, q) →
    k.Saves x z q → RunsTo x oracle (z, some (oracle q s).1) (oracle q s).2 t →
    RunsTo x oracle c s t

variable {k} {x : Par} {oracle oracle' : Q → σ → β × σ} {c : k.Z × Option β} {s : σ} {t t' : R × σ}

/-- Runs are deterministic. -/
theorem RunsTo.unique (h : k.RunsTo x oracle c s t) (h' : k.RunsTo x oracle c s t') : t = t' := by
  induction h with
  | ret hv =>
    cases h' with
    | ret hv' => rw [hv] at hv'; rw [Sum.inr.inj hv']
    | ask hv' => rw [hv] at hv'; simp at hv'
  | ask hv _ _ ih =>
    cases h' with
    | ret hv' => rw [hv] at hv'; simp at hv'
    | ask hv' _ h =>
      rw [hv] at hv'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj hv')
      exact ih h

/-- Runs depend on the answers that occur only, at states that satisfy an invariant. -/
theorem RunsTo.congr {Inv : σ → Prop} (h : k.RunsTo x oracle c s t)
    (ho : ∀ z q s, k.Saves x z q → Inv s → oracle q s = oracle' q s ∧ Inv (oracle q s).2)
    (hs : Inv s) : k.RunsTo x oracle' c s t ∧ Inv t.2 := by
  induction h with
  | ret hv => exact ⟨.ret hv, hs⟩
  | ask hv hS _ ih =>
    obtain ⟨h₁, h₂⟩ := ho _ _ _ hS hs
    obtain ⟨h₃, h₄⟩ := ih h₂
    exact ⟨.ask hv hS (h₁ ▸ h₃), h₄⟩

/-- Decoding the parameters of a call preserves the raw procedure's run. -/
theorem RunsTo.comap {Par' : Type} {encP' : Par' ↪ List Bool} {x' : Par'} {f : Par' → Par}
    (hf : ComputableInSpace f encP' encP fun x => (encP' x).length)
    (h : k.RunsTo (f x') oracle c s t) :
    (k.comap f hf).RunsTo x' oracle c s t := by
  induction h with
  | ret hv => exact .ret hv
  | ask hv hs _ ih => exact .ask hv hs ih

/-- A run with the translated oracle is a run of the translated procedure. -/
theorem RunsTo.mapAsk {Q' : Type} {encQ' : Q' ↪ List Bool} {oracle' : Q' → σ → β × σ}
    {f : Par × Q → Q'}
    (hf : ComputableInSpace f (encPair encP encQ) encQ' fun x => (encPair encP encQ x).length)
    (h : k.RunsTo x (fun q => oracle' (f (x, q))) c s t) :
    (k.mapAsk f hf).RunsTo x oracle' c s t := by
  induction h with
  | @ret c s r hv =>
    refine .ret ?_
    change (k.view (x, c)).map (Prod.map id fun q => f (x, q)) id = .inr r
    rw [hv]
    rfl
  | @ask c s z q t hv hs _ ih =>
    refine RunsTo.ask (k := k.mapAsk f hf) (z := z) (q := f (x, q)) ?_ ⟨q, hs, rfl⟩ ih
    change (k.view (x, c)).map (Prod.map id fun r => f (x, r)) id = .inl (z, f (x, q))
    rw [hv]
    rfl

/-- A run has the same requests and shared states when the interpreter sends encoded replies. -/
theorem RunsTo.recode {β' R' : Type} {encB' : β' ↪ List Bool} {encR' : R' ↪ List Bool}
    {decode : β' → β} {encode : R → R'} (send : β → β')
    (hd : ComputableInSpace decode encB' encB fun b => (encB' b).length)
    (he : ComputableInSpace encode encR encR' fun r => (encR r).length)
    (hround : Function.LeftInverse decode send) (h : k.RunsTo x oracle c s t) :
    (k.recode decode encode hd he).RunsTo x
      (fun q s => (send (oracle q s).1, (oracle q s).2)) (c.1, c.2.map send) s
      (encode t.1, t.2) := by
  have hop (a : Option β) : (a.map send).map decode = a := by
    cases a with
    | none => rfl
    | some b => exact congrArg some (hround b)
  induction h with
  | @ret c s r hv =>
    apply RunsTo.ret
    change (k.view (x, c.1, (c.2.map send).map decode)).map id encode = .inr (encode r)
    rw [hop]
    exact congrArg (fun z => z.map id encode) hv
  | @ask c s z q t hv hs _ ih =>
    refine RunsTo.ask (k := k.recode decode encode hd he) (z := z) (q := q) ?_ hs ih
    change (k.view (x, c.1, (c.2.map send).map decode)).map id encode = .inl (z, q)
    rw [hop]
    exact congrArg (fun z => z.map id encode) hv

variable {α φ : Type} {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
  {encF : φ ↪ List Bool} {encS : σ ↪ List Bool} {a : α} {W n : ℕ} {l : List φ}

/-- **A body that answers like a raw procedure has its runs.** The first control `c₀` is answered
like the frame `c`. Above the waiting frames `l` the body answers on the frames `frame z` like the
procedure, without a change of the state, and requests are answered by the runs of their frames.
The final answer and the child runs satisfy the same answer predicate. -/
theorem RunsTo.calls {k : RawProc encP encQ encB encB} {frame : k.Z → φ} {child : Q → φ}
    {Inv : σ → Prop} {c : k.Z × Option β} {t : β × σ} (h : k.RunsTo x oracle c s t)
    {c₀ : φ × Option β} (h₀ : ∀ s, Inv s → body (((c₀, l), s), a) =
      ((k.view (x, c)).map (fun q => (frame q.1, child q.2)) id, s))
    (hbody : ∀ (c : k.Z × Option β) s, Inv s → body ((((frame c.1, c.2), l), s), a) =
      ((k.view (x, c)).map (fun q => (frame q.1, child q.2)) id, s))
    (hlen₀ : (encF c₀.1).length ≤ W) (hlen : ∀ z q, k.Saves x z q → (encF (frame z)).length ≤ W)
    (hS : ∀ s, Inv s → (encS s).length ≤ W)
    (AnswerOk : β → Prop := fun _ => True)
    (hchild : ∀ z q s, k.Saves x z q → Inv s → Inv (oracle q s).2 ∧
      ∃ n₁, (encF (frame z)).length + 1 + n₁ ≤ n ∧
        Calls body encF encS a W (frame z :: l) ((child q, none), s) n₁ (oracle q s) AnswerOk)
    (hs : Inv s) (hanswer : AnswerOk t.1) :
    Calls body encF encS a W l (c₀, s) n t AnswerOk := by
  induction h generalizing c₀ with
  | ret hr => exact .ret (by rw [h₀ _ hs, hr]; rfl) hlen₀ (hS _ hs) hanswer
  | ask hv hok _ ih =>
    obtain ⟨hs', n₁, hn₁, hrun⟩ := hchild _ _ _ hok hs
    exact .call (by rw [h₀ _ hs, hv]; rfl) hlen₀ (hS _ hs) hrun
      (ih (hbody (_, some _)) (hlen _ _ hok) hs' hanswer) hn₁ le_rfl

end RawProc

/-- **The run of a procedure** is that of its script. -/
theorem Proc.runsTo_raw (p : Proc encP encQ encB encR) (x : Par) (oracle : Q → σ → β × σ) (s : σ) :
    p.raw.RunsTo x oracle (p.start x, none) s ((p.script x).run oracle s) := by
  have h {q : Script Q β R} {c : p.Z × Option β}
      (hf : Script.Follows (fun c => p.view (x, c)) (p.Saves x) q c) (s : σ) :
      p.raw.RunsTo x oracle c s (q.run oracle s) := by
    induction q generalizing c s with
    | pure r => exact .ret hf
    | liftBind q next ih =>
      obtain ⟨z, hz, hok, hnext⟩ := hf
      exact .ask hz hok (ih _ (hnext _) _)
  exact h (p.follows x) s

end Turing.MultiTapeTM
