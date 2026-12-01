/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FrameRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words

/-!
# Recursion over a shared state

A recursive procedure whose calls all work on one shared state, such as borrowed memory or a
cursor. The body is a function of a frame, of the value that a call has just returned to the
frame, if any, of the shared state and of the read-only input. It answers with a call or a
returned value, and with the new state:

`body : ((φ × Option β) × σ) × α → ((φ × φ) ⊕ β) × σ`.

`Turing.MultiTapeTM.ComputableInSpace.recWithState` runs such a body on a stack of frames. A
waiting frame does not hold the state, so the space is that of the frames saved along one chain
of calls plus that of the state, once: a potential `need` charges a saved frame and a constant at
each call, and covers the budget of the body and the length of the frame in control with the
state. It is the case of `Turing.MultiTapeTM.ComputableInSpace.recWithRuns` in which the body does
not read the waiting frames.

## Main results

* `Turing.MultiTapeTM.ComputableInSpace.recWithState`: the value and the final state of a
  recursion over a shared state, within the space of the deepest chain of saved frames.
-/

public section

namespace Turing.MultiTapeTM.ComputableInSpace

variable {α φ β σ : Type} {encA : α ↪ List Bool} {encF : φ ↪ List Bool}
  {encB : β ↪ List Bool} {encS : σ ↪ List Bool}

/-- **Recursion over a shared state.** The body takes a frame, the value that a call has just
returned to it, if any, the shared state and the input. It answers `(.inl (saved, child), s)` to
call the frame `child` on the state `s` and resume the frame `saved` with the value and the state
that the call returns, or `(.inr v, s)` to return `v` and leave the state `s`. Let the body be
computable within a budget `T`, and on every input let

* `Reach` hold of the frames and states that occur, starting from `init a`;
* `val` be the value and the final state of a reachable frame;
* `rank` decrease from a calling frame to its callee and to its resumption;
* `need` be at least the budget of the body on a reachable frame and the length of that frame
  with the state, and for a calling frame at least its saved frame, one more unit and the need of
  the callee, and at least the need of its resumption.

Then the value and the final state of the first frame are computable within space
`O(S + B + log n)` on inputs of length `n`, where `B a` bounds the need of that frame. The saved
frame at a call is charged without the state, and the constant does not depend on the depth of
the recursion. -/
theorem recWithState {body : ((φ × Option β) × σ) × α → ((φ × φ) ⊕ β) × σ} {init : α → φ × σ}
    {S B : α → ℕ} {T : ((φ × Option β) × σ) × α → ℕ}
    (val : α → (φ × Option β) × σ → β × σ) (rank need : α → (φ × Option β) × σ → ℕ)
    (Reach : α → (φ × Option β) × σ → Prop)
    (hinit : ComputableInSpace init encA (encPair encF encS) S)
    (hbody : ComputableInSpace body
      (encPair (encPair (encPair encF (encOption encB)) encS) encA)
      (encPair (encSum (encPair encF encF) encB) encS) T)
    (hstart : ∀ a, Reach a (((init a).1, none), (init a).2))
    (hcall : ∀ a c saved child s, Reach a c → body (c, a) = (.inl (saved, child), s) →
      let r := val a ((child, none), s)
      Reach a ((child, none), s) ∧ Reach a ((saved, some r.1), r.2) ∧
      rank a ((child, none), s) < rank a c ∧ rank a ((saved, some r.1), r.2) < rank a c ∧
      val a c = val a ((saved, some r.1), r.2))
    (hspace : ∀ a c saved child s, Reach a c → body (c, a) = (.inl (saved, child), s) →
      let r := val a ((child, none), s)
      (encF saved).length + 1 + need a ((child, none), s) ≤ need a c ∧
      need a ((saved, some r.1), r.2) ≤ need a c)
    (hret : ∀ a c v s, Reach a c → body (c, a) = (.inr v, s) → val a c = (v, s))
    (hneed : ∀ a c, Reach a c → T (c, a) ≤ need a c)
    (hlength : ∀ a c, Reach a c →
      (encPair (encPair encF (encOption encB)) encS c).length ≤ need a c)
    (hB : ∀ a, need a (((init a).1, none), (init a).2) ≤ B a) :
    ComputableInSpace (fun a => val a (((init a).1, none), (init a).2)) encA
      (encPair encB encS) fun a => S a + B a + Nat.log2 (encA a).length := by
  have hproj : ComputableInLogSpace
      (fun p : (((φ × Option β) × List φ) × σ) × α => ((p.1.1.1, p.1.2), p.2))
      (encPair (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encA)
      (encPair (encPair (encPair encF (encOption encB)) encS) encA) := by
    fun_prop
  -- the body ignores the waiting frames, and pays the logarithm of their length
  have hlog (a : α) (c : φ × Option β) (l : List φ) (s : σ) : Nat.log2
      (encPair (encPair (encPair (encPair encF (encOption encB)) (encList encF)) encS) encA
        (((c, l), s), a)).length ≤ (encPair (encPair encF (encOption encB)) encS (c, s)).length +
          CallStack.cost encF l + Nat.log2 (encA a).length + 20 := by
    have hl := CallStack.length_encList_le encF l
    have hn : 2 * (2 * (2 * (encPair encF (encOption encB) c).length + 1 +
        (encList encF l).length) + 1 + (encS s).length) + 1 + (encA a).length ≤
        2 ^ 4 * ((encPair (encPair encF (encOption encB)) encS (c, s)).length +
          CallStack.cost encF l + 1) + (encA a).length := by
      simp only [length_encPair]
      omega
    rw [length_encPair, length_encPair, length_encPair]
    dsimp only
    generalize (encPair (encPair encF (encOption encB)) encS (c, s)).length +
      CallStack.cost encF l = z at *
    have hz : z + 1 ≤ 2 ^ z := Nat.lt_two_pow_self
    have ha := Nat.lt_log2_self (n := (encA a).length)
    have h₁ : 2 ^ z ≤ 2 ^ (z + Nat.log2 (encA a).length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h₂ : 2 ^ (Nat.log2 (encA a).length + 1) ≤ 2 ^ (z + Nat.log2 (encA a).length + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h₃ : 2 ^ (z + Nat.log2 (encA a).length + 20) =
        2 ^ 20 * 2 ^ (z + Nat.log2 (encA a).length) := by ring
    rw [pow_succ] at h₂
    refine Nat.le_of_lt_succ (Nat.lt_succ_of_lt ?_)
    rw [Nat.log2_lt (by omega)]
    omega
  have hruns (a : α) (N : ℕ) : ∀ c l, rank a c = N → Reach a c →
      Runs (fun p => body ((p.1.1.1, p.1.2), p.2))
        (fun p => T ((p.1.1.1, p.1.2), p.2) + Nat.log2 (encPair (encPair (encPair (encPair encF
          (encOption encB)) (encList encF)) encS) encA p).length) encF encB encS a l c
        (2 * need a c + Nat.log2 (encA a).length + 20) (val a c) := by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      rintro ⟨c, s⟩ l rfl hR
      have hT := hneed a _ hR
      have hc := hlength a _ hR
      have hx := hlog a c l s
      rcases hb : body ((c, s), a) with ⟨⟨saved, child⟩ | v, s'⟩
      · obtain ⟨h₁, h₂, hr₁, hr₂, hval⟩ := hcall a _ _ _ _ hR hb
        obtain ⟨hn₁, hn₂⟩ := hspace a _ _ _ _ hR hb
        rw [hval]
        exact .call hb (by dsimp only; omega) (by omega) (ih _ hr₁ _ _ rfl h₁)
          (ih _ hr₂ _ _ rfl h₂) (by omega) (by omega)
      · rw [hret a _ _ _ hR hb]
        exact .ret hb (by dsimp only; omega) (by omega)
  refine (recWithRuns hinit (hbody.comp_logSpace hproj)
    (fun a => hruns a _ _ [] rfl (hstart a))).weaken ⟨30, fun a => ?_⟩
  have := hB a
  dsimp only
  omega

end Turing.MultiTapeTM.ComputableInSpace
