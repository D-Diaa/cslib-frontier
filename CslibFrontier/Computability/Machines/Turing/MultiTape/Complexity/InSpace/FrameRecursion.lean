/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.SharedRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Cases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Sum

/-!
# Recursion with readable waiting frames

A recursion over a shared state, as in
`Turing.MultiTapeTM.ComputableInSpace.recWithState`, in which the body also reads the frames that
wait for a value. A callee can so recompute the parameters of its call, or of a call further up,
from the frames of its ancestors. They need not be passed or stored.

The correctness of a run is a derivation and not a potential with a value and a rank for every
intermediate frame: `Turing.MultiTapeTM.Runs` says that control returns a value and a state, and
that it needs at most a given space. Derivations compose, for a sequence of calls or a loop, and
hold for all waiting frames above which the body behaves in the same way.

## Main definitions

* `Turing.MultiTapeTM.Runs`: the runs of a body.

## Main results

* `Turing.MultiTapeTM.Runs.unique`: a run determines its result.
* `Turing.MultiTapeTM.ComputableInSpace.recWithRuns`: the value and the final state of a recursion
  with readable waiting frames, within the space of its runs.
-/

public section

namespace Turing.MultiTapeTM

open ComputableInSpace CallStack

variable {α φ β σ : Type}

section Runs

variable (body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ)
  (T : (((φ × Option β) × List φ) × σ) × α → ℕ) (encF : φ ↪ List Bool) (encB : β ↪ List Bool)
  (encS : σ ↪ List Bool) (a : α)

/-- `Runs body T encF encB encS a l c n r`: above the waiting frames `l`, control with the frame,
the returned value and the state `c` returns the value and the state `r`. The space of every
step, the frames above `l` included, is at most `n` plus the cost of `l`. -/
inductive Runs : List φ → (φ × Option β) × σ → ℕ → β × σ → Prop
  /-- The body returns a value. -/
  | ret {l : List φ} {c : φ × Option β} {s s' : σ} {v : β} {n : ℕ} :
    body (((c, l), s), a) = (.inr v, s') →
    T (((c, l), s), a) ≤ n + cost encF l →
    (encPair (encPair encF (encOption encB)) encS (c, s)).length ≤ n + cost encF l →
    Runs l (c, s) n (v, s')
  /-- The body calls `child`, and `saved` resumes with its value. -/
  | call {l : List φ} {c : φ × Option β} {s s' : σ} {saved child : φ} {n n₁ n₂ : ℕ}
      {r₁ r₂ : β × σ} :
    body (((c, l), s), a) = (.inl (saved, child), s') →
    T (((c, l), s), a) ≤ n + cost encF l →
    (encPair (encPair encF (encOption encB)) encS (c, s)).length ≤ n + cost encF l →
    Runs (saved :: l) ((child, none), s') n₁ r₁ → Runs l ((saved, some r₁.1), r₁.2) n₂ r₂ →
    (encF saved).length + 1 + n₁ ≤ n → n₂ ≤ n → Runs l (c, s) n r₂

variable {body T encF encB encS a}

namespace Runs

/-- A run fits in any larger space. -/
theorem mono {l : List φ} {c : (φ × Option β) × σ} {n n' : ℕ} {r : β × σ}
    (h : Runs body T encF encB encS a l c n r) (hn : n ≤ n') :
    Runs body T encF encB encS a l c n' r := by
  cases h with
  | ret hb hT hc => exact .ret hb (by omega) (by omega)
  | call hb hT hc h₁ h₂ hn₁ hn₂ => exact .call hb (by omega) (by omega) h₁ h₂ (by omega) (by omega)

/-- A run determines its result. -/
theorem unique {l : List φ} {c : (φ × Option β) × σ} {n n' : ℕ} {r r' : β × σ}
    (h : Runs body T encF encB encS a l c n r) (h' : Runs body T encF encB encS a l c n' r') :
    r = r' := by
  induction h generalizing n' r' with
  | ret hb =>
    cases h' with
    | ret hb' => rw [hb] at hb'; simp only [Prod.mk.injEq, Sum.inr.injEq] at hb' ⊢; exact hb'
    | call hb' => simp [hb] at hb'
  | call hb _ _ _ _ _ _ ih₁ ih₂ =>
    cases h' with
    | ret hb' => simp [hb] at hb'
    | call hb' _ _ h₁' h₂' =>
      rw [hb] at hb'
      simp only [Prod.mk.injEq, Sum.inl.injEq] at hb'
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb'
      obtain rfl := ih₁ h₁'
      exact ih₂ h₂'

end Runs

end Runs

namespace FrameRecursion

variable (body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ)

/-- The result of control after at most `k` nested or successive steps. -/
private def eval (a : α) : ℕ → List φ → (φ × Option β) × σ → Option (β × σ)
  | 0, _, _ => none
  | k + 1, l, (c, s) =>
    match body (((c, l), s), a) with
    | (.inr v, s') => some (v, s')
    | (.inl (saved, child), s') =>
      (eval a k (saved :: l) ((child, none), s')).bind fun r =>
        eval a k l ((saved, some r.1), r.2)

private theorem eval_succ {a : α} {k : ℕ} {l : List φ} {c : (φ × Option β) × σ} {r : β × σ}
    (h : eval body a k l c = some r) : eval body a (k + 1) l c = some r := by
  induction k generalizing l c r with
  | zero => simp [eval] at h
  | succ k ih =>
    obtain ⟨c, s⟩ := c
    rw [eval] at h ⊢
    rcases hb : body (((c, l), s), a) with ⟨⟨saved, child⟩ | v, s'⟩
    · simp only [hb, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨r₁, h₁, h₂⟩ := h
      exact ⟨r₁, ih h₁, ih h₂⟩
    · simpa only [hb] using h

private theorem eval_mono {a : α} {k k' : ℕ} (hk : k ≤ k') {l : List φ}
    {c : (φ × Option β) × σ} {r : β × σ} (h : eval body a k l c = some r) :
    eval body a k' l c = some r := by
  induction hk with
  | refl => exact h
  | step _ ih => exact eval_succ body ih

variable {body}

private theorem exists_eval {T : (((φ × Option β) × List φ) × σ) × α → ℕ} {encF : φ ↪ List Bool}
    {encB : β ↪ List Bool} {encS : σ ↪ List Bool} {a : α} {l : List φ} {c : (φ × Option β) × σ}
    {n : ℕ} {r : β × σ} (h : Runs body T encF encB encS a l c n r) :
    ∃ k, eval body a k l c = some r := by
  induction h with
  | ret hb => exact ⟨1, by simp [eval, hb]⟩
  | call hb _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁
    obtain ⟨k₂, h₂⟩ := ih₂
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp only [eval, hb]
    rw [eval_mono body (le_max_left k₁ k₂) h₁]
    exact eval_mono body (le_max_right k₁ k₂) h₂

/-! ### The body over a shared state -/

/-- The control of the underlying recursion: a frame that has been called, or a mark, the returned
value, and the state with the waiting frames. -/
private abbrev Marked (φ β σ : Type) : Type := (Option φ × Option β) × σ × List φ

/-- The frame in control, the returned value, the waiting frames and the state. A mark stands for
the innermost waiting frame. -/
private def unmark (d : φ) (x : Marked φ β σ) : ((φ × Option β) × List φ) × σ :=
  (((x.1.1.getD (x.2.2.headD d), x.1.2), if x.1.1.isSome then x.2.2 else x.2.2.tail), x.2.1)

/-- Answer a call by a mark, and keep the saved frame with the state. -/
private def mark (q : (((φ × φ) ⊕ β) × σ) × List φ) :
    ((Option φ × Option φ) ⊕ β) × σ × List φ :=
  q.1.1.elim (fun c => (.inl (none, some c.2), q.1.2, c.1 :: q.2)) fun v => (.inr v, q.1.2, q.2)

private def markedBody (d : φ) (body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ)
    (p : Marked φ β σ × α) : ((Option φ × Option φ) ⊕ β) × σ × List φ :=
  mark (body (unmark d p.1, p.2), (unmark d p.1).1.2)

section Space

variable (encF : φ ↪ List Bool) (encB : β ↪ List Bool) (encS : σ ↪ List Bool)

private abbrev encMarked : Marked φ β σ ↪ List Bool :=
  encPair (encPair (encOption encF) (encOption encB)) (encPair encS (encList encF))

private abbrev encPlain : ((φ × Option β) × List φ) × σ ↪ List Bool :=
  encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS

private theorem listTail_inLogSpace : ComputableInLogSpace (List.tail (α := φ)) (encList encF)
    (encList encF) :=
  .of_dropFrame fun l => by
    rcases l with _ | ⟨f, l⟩
    · simp [encList_nil]
    · simp [encList_cons]

private theorem unmark_inLogSpace (d : φ) :
    ComputableInLogSpace (unmark (β := β) (σ := σ) d) (encMarked encF encB encS)
      (encPlain encF encB encS) := by
  have h₁ := ComputableInLogSpace.fst (encPair (encOption encF) (encOption encB))
    (encPair encS (encList encF))
  have h₂ := ComputableInLogSpace.snd (encPair (encOption encF) (encOption encB))
    (encPair encS (encList encF))
  have hf := h₁.fst'
  have hl := h₂.snd'
  have hsome : ComputableInLogSpace (fun x : Marked φ β σ => x.1.1.isNone)
      (encMarked encF encB encS) encBool :=
    (ComputableInLogSpace.of_isEmpty (encIn := encOption encF) (f := Option.isNone)
      fun o => by cases o <;> simp).comp' hf
  refine (ComputableInLogSpace.ite hsome
    (.pair (.pair (.pair ((ComputableInLogSpace.listHeadD d).comp' hl) h₁.snd')
      ((listTail_inLogSpace encF).comp' hl)) h₂.fst')
    (.pair (.pair (.pair ((ComputableInLogSpace.optionGetD d).comp' hf) h₁.snd') hl)
      h₂.fst')).congr ?_
  rintro ⟨⟨_ | f, o⟩, s, l⟩ <;> rfl

private theorem mark_inSpace :
    ComputableInSpace (mark (φ := φ) (β := β) (σ := σ))
      (encPair (encPair (encSum (encPair encF encF) encB) encS) (encList encF))
      (encPair (encSum (encPair (encOption encF) (encOption encF)) encB)
        (encPair encS (encList encF)))
      fun q =>
        (encPair (encPair (encSum (encPair encF encF) encB) encS) (encList encF) q).length := by
  have h₁ := fst (encPair (encSum (encPair encF encF) encB) encS) (encList encF)
  have h₂ := snd (encPair (encSum (encPair encF encF) encB) encS) (encList encF)
  have hcall : ComputableInSpace
      (fun p : (φ × φ) × σ × List φ => ((.inl (none, some p.1.2) :
        (Option φ × Option φ) ⊕ β), p.2.1, p.1.1 :: p.2.2))
      (encPair (encPair encF encF) (encPair encS (encList encF)))
      (encPair (encSum (encPair (encOption encF) (encOption encF)) encB)
        (encPair encS (encList encF)))
      fun p => (encPair (encPair encF encF) (encPair encS (encList encF)) p).length := by
    have hc := fst (encPair encF encF) (encPair encS (encList encF))
    have hs := snd (encPair encF encF) (encPair encS (encList encF))
    exact budget_prod (budget_sumInl (budget_prod (budget_const none)
      (budget_optionSome hc.snd'))) (budget_prod hs.fst' (budget_cons hc.fst' hs.snd'))
  have hret : ComputableInSpace
      (fun p : β × σ × List φ => ((.inr p.1 : (Option φ × Option φ) ⊕ β), p.2.1, p.2.2))
      (encPair encB (encPair encS (encList encF)))
      (encPair (encSum (encPair (encOption encF) (encOption encF)) encB)
        (encPair encS (encList encF)))
      fun p => (encPair encB (encPair encS (encList encF)) p).length := by
    have hv := fst encB (encPair encS (encList encF))
    have hs := snd encB (encPair encS (encList encF))
    exact budget_prod (budget_sumInr hv) (budget_prod hs.fst' hs.snd')
  exact (budget_comp_linear (sumElimFst hcall hret)
    (budget_prod h₁.fst' (budget_prod h₁.snd' h₂))).of_enc_eq fun q => by
      rcases q with ⟨⟨_ | _, _⟩, _⟩ <;> rfl

variable {encF encB encS} {encA : α ↪ List Bool}

private theorem markedBody_inSpace (d : φ)
    {T : (((φ × Option β) × List φ) × σ) × α → ℕ}
    (hbody : ComputableInSpace body (encPair (encPlain encF encB encS) encA)
      (encPair (encSum (encPair encF encF) encB) encS) T) :
    ComputableInSpace (markedBody d body) (encPair (encMarked encF encB encS) encA)
      (encPair (encSum (encPair (encOption encF) (encOption encF)) encB)
        (encPair encS (encList encF)))
      fun p => T (unmark d p.1, p.2) + (encMarked encF encB encS p.1).length +
        Nat.log2 (encA p.2).length := by
  set Bs : Marked φ β σ × α → ℕ := fun p => T (unmark d p.1, p.2) +
    (encMarked encF encB encS p.1).length + Nat.log2 (encA p.2).length
  have hctx : CoversContext (encMarked encF encB encS) encA Bs :=
    .of_le fun p => by dsimp only [Bs]; omega
  have hun := unmark_inLogSpace encF encB encS (β := β) (σ := σ) d
  have hb : ComputableInSpace (fun p : Marked φ β σ × α => body (unmark d p.1, p.2))
      (encPair (encMarked encF encB encS) encA) (encPair (encSum (encPair encF encF) encB) encS)
      Bs :=
    budget_subst (f := fun p => unmark d p.1) hbody (hun.comp' (.fst _ encA)) hctx
      (.of_le fun p => by dsimp only [Bs]; omega)
  have hl : ComputableInSpace (fun p : Marked φ β σ × α => (unmark d p.1).1.2)
      (encPair (encMarked encF encB encS) encA) (encList encF) Bs := by
    have hr := budget_registers hctx
    refine (budget_ite (budget_optionIsSome hr.fst'.fst') hr.snd'.snd'
      (budget_tail hr.snd'.snd')).of_enc_eq fun p => rfl
  exact (budget_comp_linear (mark_inSpace encF encB encS) (budget_prod hb hl)).of_enc_eq
    fun _ => rfl

end Space

section Correct

variable {T : (((φ × Option β) × List φ) × σ) × α → ℕ} {encF : φ ↪ List Bool}
  {encB : β ↪ List Bool} {encS : σ ↪ List Bool}

variable (body) in
/-- The steps after which control returns. -/
private noncomputable def steps (a : α) (l : List φ) (c : (φ × Option β) × σ) : ℕ :=
  sInf {k | (eval body a k l c).isSome}

variable (body T encF encB encS) in
/-- The space of a run. -/
private noncomputable def space (a : α) (l : List φ) (c : (φ × Option β) × σ) : ℕ :=
  sInf {n | ∃ r, Runs body T encF encB encS a l c n r}

variable (body) in
/-- The result of a run, or `r₀`. -/
private noncomputable def result (r₀ : β × σ) (a : α) (l : List φ) (c : (φ × Option β) × σ) :
    β × σ :=
  (eval body a (steps body a l c) l c).getD r₀

private theorem eval_steps {a : α} {l : List φ} {c : (φ × Option β) × σ} {n : ℕ} {r : β × σ}
    (h : Runs body T encF encB encS a l c n r) :
    eval body a (steps body a l c) l c = some r := by
  obtain ⟨k, hk⟩ := exists_eval h
  have hne : {k | (eval body a k l c).isSome}.Nonempty := ⟨k, by simp [hk]⟩
  obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 (Nat.sInf_mem hne)
  have h₁ := eval_mono body (le_max_left _ k) hr'
  have h₂ := eval_mono body (le_max_right (sInf {k | (eval body a k l c).isSome}) k) hk
  rw [h₁] at h₂
  exact hr'.trans h₂

private theorem result_eq {r₀ : β × σ} {a : α} {l : List φ} {c : (φ × Option β) × σ} {n : ℕ}
    {r : β × σ} (h : Runs body T encF encB encS a l c n r) : result body r₀ a l c = r := by
  rw [result, eval_steps h, Option.getD_some]

private theorem runs_space {a : α} {l : List φ} {c : (φ × Option β) × σ} {n : ℕ} {r : β × σ}
    (h : Runs body T encF encB encS a l c n r) :
    Runs body T encF encB encS a l c (space body T encF encB encS a l c) r := by
  obtain ⟨r', h'⟩ := Nat.sInf_mem (s := {n | ∃ r, Runs body T encF encB encS a l c n r}) ⟨n, r, h⟩
  exact h'.unique h ▸ h'

private theorem space_le {a : α} {l : List φ} {c : (φ × Option β) × σ} {n : ℕ} {r : β × σ}
    (h : Runs body T encF encB encS a l c n r) : space body T encF encB encS a l c ≤ n :=
  Nat.sInf_le ⟨r, h⟩

private theorem markedBody_call {d : φ} {a : α} {x : Marked φ β σ} {saved child : Option φ}
    {w : σ × List φ} (h : markedBody d body (x, a) = (.inl (saved, child), w)) :
    ∃ f g s', body (unmark d x, a) = (.inl (f, g), s') ∧ saved = none ∧ child = some g ∧
      w = (s', f :: (unmark d x).1.2) := by
  rcases hb : body (unmark d x, a) with ⟨⟨f, g⟩ | v, s'⟩
  · simp only [markedBody, hb, mark, Sum.elim_inl, Prod.mk.injEq, Sum.inl.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨f, g, s', rfl, rfl, rfl, rfl⟩
  · simp [markedBody, hb, mark] at h

variable (body T encF encB encS) in
/-- The frames of the underlying recursion that occur, within the space `B`. -/
private def Occurs (d : φ) (a : α) (B : ℕ) (x : Marked φ β σ) : Prop :=
  cost encF x.2.2 ≤ B ∧
    ∃ n r, Runs body T encF encB encS a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2) n r ∧
      cost encF (unmark d x).1.2 + n ≤ B

private theorem Occurs.call {d : φ} {a : α} {B : ℕ} {x : Marked φ β σ} {f g : φ} {s' : σ}
    (h : Occurs body T encF encB encS d a B x) (hb : body (unmark d x, a) = (.inl (f, g), s')) :
    ∃ n₁ n₂ r₁ r, Runs body T encF encB encS a (f :: (unmark d x).1.2) ((g, none), s') n₁ r₁ ∧
      Runs body T encF encB encS a (unmark d x).1.2 ((f, some r₁.1), r₁.2) n₂ r ∧
      Runs body T encF encB encS a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2)
        (space body T encF encB encS a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2)) r ∧
      (encF f).length + 1 + n₁ ≤
        space body T encF encB encS a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2) ∧
      n₂ ≤ space body T encF encB encS a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2) ∧
      cost encF (unmark d x).1.2 +
        space body T encF encB encS a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2) ≤ B := by
  obtain ⟨-, n, r, hr, hB⟩ := h
  have hle := space_le hr
  have hs := runs_space hr
  generalize unmark d x = u at *
  obtain ⟨⟨c, l⟩, s⟩ := u
  dsimp only at *
  generalize space body T encF encB encS a l (c, s) = m at *
  have hs' := hs
  cases hs with
  | ret hb' => simp [hb] at hb'
  | call hb' _ _ h₁ h₂ hn₁ hn₂ =>
    rw [hb] at hb'
    simp only [Prod.mk.injEq, Sum.inl.injEq] at hb'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb'
    exact ⟨_, _, _, _, h₁, h₂, hs', hn₁, hn₂, by omega⟩

private theorem Occurs.length_le {d : φ} {a : α} {B : ℕ} {x : Marked φ β σ}
    (h : Occurs body T encF encB encS d a B x) :
    T (unmark d x, a) ≤ B ∧ (encMarked encF encB encS x).length ≤ 30 * B + 30 := by
  obtain ⟨hl, n, r, hr, hB⟩ := h
  have hfit : T (unmark d x, a) ≤ B ∧ (encPair (encPair encF (encOption encB)) encS
      ((unmark d x).1.1, (unmark d x).2)).length ≤ B := by
    generalize unmark d x = u at *
    obtain ⟨⟨c, l⟩, s⟩ := u
    dsimp only at *
    cases hr with
    | ret _ h₁ h₂ => exact ⟨by omega, by omega⟩
    | call _ h₁ h₂ => exact ⟨by omega, by omega⟩
  refine ⟨hfit.1, ?_⟩
  have h₁ := hfit.2
  have h₂ := CallStack.length_encList_le encF x.2.2
  obtain ⟨⟨_ | f, o⟩, s, l⟩ := x <;>
    simp only [unmark, length_encPair, Option.getD_none, Option.getD_some, encOption_none,
      encOption_some, List.length_nil, List.length_cons] at * <;> omega

/-- A call takes fewer steps in the callee and in the resumed frame. -/
private theorem steps_lt {a : α} {l : List φ} {c : φ × Option β} {s s' : σ} {saved child : φ}
    {n n₁ n₂ : ℕ} {r r₁ r₂ : β × σ} (hb : body (((c, l), s), a) = (.inl (saved, child), s'))
    (h : Runs body T encF encB encS a l (c, s) n r)
    (h₁ : Runs body T encF encB encS a (saved :: l) ((child, none), s') n₁ r₁)
    (h₂ : Runs body T encF encB encS a l ((saved, some r₁.1), r₁.2) n₂ r₂) :
    steps body a (saved :: l) ((child, none), s') < steps body a l (c, s) ∧
      steps body a l ((saved, some r₁.1), r₁.2) < steps body a l (c, s) := by
  have he := eval_steps h
  rcases hk : steps body a l (c, s) with _ | k
  · rw [hk] at he
    simp [eval] at he
  · rw [hk] at he
    simp only [eval, hb, Option.bind_eq_some_iff] at he
    obtain ⟨r', he₁, he₂⟩ := he
    obtain rfl : r' = r₁ := by
      obtain ⟨k', hk'⟩ := exists_eval h₁
      have h₃ := eval_mono body (le_max_left k k') he₁
      rw [eval_mono body (le_max_right k k') hk', Option.some.injEq] at h₃
      exact h₃.symm
    exact ⟨Nat.lt_succ_of_le (Nat.sInf_le (by simp [he₁])),
      Nat.lt_succ_of_le (Nat.sInf_le (by simp [he₂]))⟩

end Correct

end FrameRecursion

namespace ComputableInSpace

open FrameRecursion

variable {encA : α ↪ List Bool} {encF : φ ↪ List Bool} {encB : β ↪ List Bool}
  {encS : σ ↪ List Bool}

/-- **Recursion with readable waiting frames.** The body takes a frame, the value that a call has
just returned to it, if any, the waiting frames, the innermost first, the shared state and the
input. It answers `(.inl (saved, child), s)` to call the frame `child` on the state `s` and resume
the frame `saved`, or `(.inr v, s)` to return `v` and leave the state `s`. Let the body be
computable within a budget `T`, and on every input `a` let the first frame run within the space
`B a`. Then the value and the final state are computable within space `O(S + B + log n)` on inputs
of length `n`. The constant does not depend on the depth of the recursion. -/
theorem recWithRuns {body : (((φ × Option β) × List φ) × σ) × α → ((φ × φ) ⊕ β) × σ}
    {init : α → φ × σ} {f : α → β × σ} {S B : α → ℕ}
    {T : (((φ × Option β) × List φ) × σ) × α → ℕ}
    (hinit : ComputableInSpace init encA (encPair encF encS) S)
    (hbody : ComputableInSpace body
      (encPair (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encA)
      (encPair (encSum (encPair encF encF) encB) encS) T)
    (h : ∀ a, Runs body T encF encB encS a [] (((init a).1, none), (init a).2) (B a) (f a)) :
    ComputableInSpace f encA (encPair encB encS)
      fun a => S a + B a + Nat.log2 (encA a).length := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
  · exact (hinit.of_enc_eq (encC := encPair encB encS) fun a => isEmptyElim a).mono_le
      fun a => isEmptyElim a
  let d : φ := (init a₀).1
  let W (a : α) : ℕ := 31 * B a + 30 + Nat.log2 (encA a).length
  have hinit' : ComputableInSpace (fun a => (some (init a).1, (init a).2, ([] : List φ))) encA
      (encPair (encOption encF) (encPair encS (encList encF))) S :=
    budget_prod (budget_optionSome hinit.fst') (budget_prod hinit.snd' (budget_const []))
  have hrec := recWithState
    (fun a x => ((result body (f a₀) a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2)).1,
      (result body (f a₀) a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2)).2,
      (unmark d x).1.2))
    (fun a x => steps body a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2))
    (fun a x => W a +
      2 * space body T encF encB encS a (unmark d x).1.2 ((unmark d x).1.1, (unmark d x).2))
    (fun a => Occurs body T encF encB encS d a (B a))
    (B := fun a => W a + 2 * B a) hinit' (markedBody_inSpace d hbody) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ((hrec.fst'.prod hrec.snd'.fst').weaken ⟨200, fun a => ?_⟩).of_enc_eq fun a => ?_
    · dsimp only [W]; omega
    · dsimp only [unmark]
      simp [result_eq (h a)]
  · exact fun a => ⟨by simp, B a, f a, h a, by simp [unmark]⟩
  · intro a x saved child w hx hb
    obtain ⟨g, k, s', hb', rfl, rfl, rfl⟩ := markedBody_call hb
    obtain ⟨n₁, n₂, r₁, r, h₁, h₂, hr, hn₁, hn₂, hB⟩ := hx.call hb'
    have hval : result body (f a₀) a (g :: (unmark d x).1.2) ((k, none), s') = r₁ := result_eq h₁
    obtain ⟨hs₁, hs₂⟩ := steps_lt hb' hr h₁ h₂
    dsimp only
    rw [show unmark d ((some k, none), s', g :: (unmark d x).1.2) =
      (((k, none), g :: (unmark d x).1.2), s') from rfl]
    dsimp only
    rw [hval]
    refine ⟨⟨?_, n₁, r₁, h₁, ?_⟩, ⟨?_, n₂, r, h₂, ?_⟩, hs₁, hs₂, ?_⟩
    · dsimp only; rw [cost_cons]; omega
    · change cost encF (g :: (unmark d x).1.2) + n₁ ≤ B a
      rw [cost_cons]; omega
    · dsimp only; rw [cost_cons]; omega
    · change cost encF (unmark d x).1.2 + n₂ ≤ B a
      omega
    · rw [result_eq hr]
      rw [show unmark d ((none, some r₁.1), r₁.2, g :: (unmark d x).1.2) =
        (((g, some r₁.1), (unmark d x).1.2), r₁.2) from rfl]
      dsimp only
      rw [result_eq h₂]
  · intro a x saved child w hx hb
    obtain ⟨g, k, s', hb', rfl, rfl, rfl⟩ := markedBody_call hb
    obtain ⟨n₁, n₂, r₁, r, h₁, h₂, hr, hn₁, hn₂, hB⟩ := hx.call hb'
    have hval : result body (f a₀) a (g :: (unmark d x).1.2) ((k, none), s') = r₁ := result_eq h₁
    dsimp only
    rw [show unmark d ((some k, none), s', g :: (unmark d x).1.2) =
      (((k, none), g :: (unmark d x).1.2), s') from rfl]
    dsimp only
    rw [hval]
    rw [show unmark d ((none, some r₁.1), r₁.2, g :: (unmark d x).1.2) =
      (((g, some r₁.1), (unmark d x).1.2), r₁.2) from rfl]
    dsimp only
    have hs₁ := space_le h₁
    have hs₂ := space_le h₂
    simp only [encOption_none, List.length_nil]
    constructor <;> omega
  · intro a x v w hx hb
    obtain ⟨-, n, r, hr, hB⟩ := hx
    rw [result_eq hr]
    rcases hb' : body (unmark d x, a) with ⟨⟨g, k⟩ | v', s'⟩
    · simp [markedBody, hb', mark] at hb
    · simp only [markedBody, hb', mark, Sum.elim_inr, Prod.mk.injEq, Sum.inr.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have : r = (v', s') := by
        generalize unmark d x = u at *
        obtain ⟨⟨c, l⟩, s⟩ := u
        cases hr with
        | ret h₁ =>
          rw [hb'] at h₁
          simp only [Prod.mk.injEq, Sum.inr.injEq] at h₁
          obtain ⟨rfl, rfl⟩ := h₁
          rfl
        | call h₁ => simp [hb'] at h₁
      rw [this]
  · intro a x hx
    obtain ⟨h₁, h₂⟩ := hx.length_le
    dsimp only [W]
    omega
  · intro a x hx
    obtain ⟨h₁, h₂⟩ := hx.length_le
    change (encMarked encF encB encS x).length ≤ _
    dsimp only [W]
    omega
  · intro a
    have := space_le (h a)
    dsimp only [unmark]
    simp only [Option.getD_some, Option.isSome_some, ↓reduceIte]
    omega

end ComputableInSpace

end Turing.MultiTapeTM
