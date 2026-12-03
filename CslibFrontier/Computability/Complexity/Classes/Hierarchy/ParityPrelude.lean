/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ParityBudget
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WorkTranscript.VerifiedRound
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OnWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import Mathlib.Tactic.FinCases

/-!
# Loading the parity diagonal's work words

Load the unary certificate length and round fuel, the decoded verifier's lookup and
replay templates, and the framed diagonal input. Each register uses the same deterministic
input, with shared scratch tapes restored between writes. All heads finish at their origins.
-/

namespace Cslib.Complexity.Diagonal

open Encoding (encProd delimit undelimit)
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal WorkTranscriptRow

variable {K g s f r a m o : ℕ} {layout : TranscriptRoundTapes K g s f r a m o}

private noncomputable def fixedWord (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (i : Fin K) (d : Desc) : List Bool := by
  classical
  exact
    if i = layout.read.guess 0 then encUnary (2 * d.tapes)
    else if i = layout.read.append.key 0 then eDesc d
    else if i = layout.read.append.key 1 then encUnary d.q₀
    else if i = layout.read.append.sample 1 then peekWord none
    else if i = layout.read.append.request 0 then encUnary (descLen d + 2)
    else if i = timed.clock 3 then [true]
    else if h : i ∈ Set.range reserve then verdictReserveWords (descLen d + 2) d.tapes h.choose
    else []

private theorem computableInPolyTime_fixedWord (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (i : Fin K) :
    ComputableInPolyTime (fixedWord timed reserve i) eDesc encBits := by
  classical
  have ht : ComputableInPolyTime Desc.tapes eDesc encUnary := by fun_prop
  have hq : ComputableInPolyTime Desc.q₀ eDesc encUnary := by fun_prop
  unfold fixedWord
  split
  · apply ComputableInPolyTime.encoding_comp (output := encUnary)
    fun_prop
  split
  · exact ComputableInPolyTime.of_eq fun _ => rfl
  split
  · exact hq.encoding_comp
  split
  · exact ComputableInPolyTime.const (peekWord none)
  split
  · exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.encoding_length eDesc)
      (ComputableInPolyTime.const 2)).encoding_comp
  split
  · exact ComputableInPolyTime.const [true]
  split
  · exact computableInPolyTime_verdictReserveWord _
  · exact ComputableInPolyTime.const []

private def parityDesc (x : List Bool) : Desc :=
  decodeDesc (if shortDesc (undelimit x) then undelimit (undelimit x) else [])

private def fuel (bound overhead : ℕ → ℕ) (x : List Bool) : ℕ :=
  bound x.length / (overhead (undelimit x).length + 1)

/-- The diagonal verifier's work words before placing the left boundary markers.
The six extra words hold the certificate length, its marker and guess destination,
the framed input, its marker, and the flag recording the short-description test. -/
public noncomputable def parityWorkWords (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) (bound overhead : ℕ → ℕ) (x : List Bool) :
    Fin (K + 6) → List Bool :=
  Fin.append
    (fun i => if i = timed.clock 2 then encUnary (fuel bound overhead x)
      else fixedWord timed reserve i (parityDesc x))
    ![encUnary (fuel bound overhead x / ((undelimit x).length + 1)), [], [], delimit x, [],
      if shortDesc (undelimit x) then [true] else []]

/-- Load the diagonal work words in time and space linear in input length plus the
original clock. The scratch tapes finish blank, and the deterministic loader emits no bits. -/
public theorem exists_loadParityWorkWords (timed : TimedRoundTapes layout)
    (reserve : Fin 10 ↪ Fin K) {bound overhead : ℕ → ℕ}
    (hbound : TimeConstructible bound) (hover : ComputableInPolyTime overhead encNat encNat) :
    ∃ (scratch C : ℕ) (Q : Type) (_ : Finite Q)
      (tm : MultiTapeTM ((K + 6) + scratch) Bool Q),
      ∀ x : List Bool,
        let B := x.length + bound x.length + 1
        TransformsTapes tm (fun input ws => input = x ∧ ws = fun _ => [])
          (fun _ _ ws out => ws = Fin.append (parityWorkWords timed reserve bound overhead x)
            (fun _ => []) ∧ out = []) (C * B) (C * B) := by
  let B (x : List Bool) := x.length + bound x.length
  have hbudgets := computableInO_parityBudgets hbound hover
  have hread : ComputableInO encUnary encUnary encBits (fun n => (encUnary n).length)
      (fun n => (encUnary n).length) := ComputableInO.of_eq fun _ => rfl
  have hshort : ComputableInO (fun x : List Bool => shortDesc (undelimit x)) encBits encBool
      List.length List.length := by
    refine (computableInO_shortDesc.comp ComputableInO.undelimit).mono 2 ?_ ?_ <;> intro x
    all_goals
      have hl := length_undelimit_le x
      change x.length + (undelimit x).length ≤ 2 * (x.length + 1)
      omega
  have hflag := hshort.ite (ComputableInO.constZero (encMid := encBits) [true])
    (ComputableInO.constZero ([] : List Bool))
  simp only [ite_self, encBits_apply, Nat.add_zero] at hflag
  have charge {w : List Bool → List Bool}
      (h : ComputableInO w encBits encBits List.length List.length) :
      ComputableInO w encBits encBits B B :=
    h.mono 1 (fun x => by dsimp [B]; omega) (fun x => by dsimp [B]; omega)
  have hblank : ComputableInO (fun _ : List Bool => []) encBits encBits B B :=
    charge ((ComputableInO.constZero []).mono 1 (fun x => by simp) (fun _ => Nat.zero_le _))
  have hw (i : Fin (K + 6)) :
      ComputableInO (fun x => parityWorkWords timed reserve bound overhead x i)
        encBits encBits B B := by
    induction i using Fin.addCases with
    | left i =>
      simp only [parityWorkWords, Fin.append_left]
      split
      · exact hread.comp_linear hbudgets.snd'
      · exact charge (computableInO_shortEnvelope
          ((computableInPolyTime_fixedWord timed reserve i).comp computableInPolyTime_decodeDesc))
    | right i =>
      simp only [parityWorkWords, Fin.append_right]
      fin_cases i
      · exact hread.comp_linear hbudgets.fst'
      · exact hblank
      · exact hblank
      · exact charge (ComputableInO.id' (encMid := encBits)).delimit'
      · exact hblank
      · apply charge
        exact hflag.mono 2 (fun x => by omega) (fun x => by omega)
  exact ComputableInO.exists_loadWorkWords hw

end Cslib.Complexity.Diagonal
