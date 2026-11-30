/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.OccurrenceInitialization
public import CslibFrontier.Computability.PolyTime.CSP.SortMetadataRuns
import CslibFrontier.Computability.PolyTime.CSP.Atom
import CslibFrontier.Computability.PolyTime.CSP.Vars
import CslibFrontier.Computability.PolyTime.CSP.StateSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD

/-!
# Native occurrence initialization and its actual closing caller

Actual scope/port list lengths fund fresh ranges and numeric atom tables. Prefix State
bounds retain source relation payload and bound every fresh name/table index by actual
occurrence counts. No polynomial-output bound is iterated. The immediate caller executes
one initializer and the checked metadata sorter/all-runs program. Its assignment theorem
recovers ORIGINAL variables by metadata representatives AFTER the actual collapse map;
unused original names explicitly receive false. No source problem/reduction or full #3091
hardness/recognition endpoint is advertised here.
-/

public section

namespace Cslib.Complexity.CSP.CrossInsertion

open Cslib.Logic.PL Cslib.Logic.PL.CSP OrderedBoundary Graph Turing.MultiTapeTM Cslib.BitString
open Cslib.AdjacentSortTrace

variable {Rel : Type}

private def initializationBudgetParameter (encRel : Rel ↪ List Bool) (F : CSP Rel ℕ) : ℕ :=
  2 * (encCSP encRel encNat F).length + F.vars.length + 3

private theorem budget_poly (encRel : Rel ↪ List Bool) :
    PolyBounded (fun F => (encCSP encRel encNat F).length)
      (initializationBudgetParameter encRel) := by
  have hM := (computableInPolyTime_length_vars encRel encNat).polyBounded
  exact (((PolyBounded.const 2).mul PolyBounded.self).add hM).add (.const 3)

private theorem prefix_size (encRel : Rel ↪ List Bool) (F G : CSP Rel ℕ) (hG : G <+: F) :
    (encState encRel (initializeOccurrences G)).length ≤
      64 * (4 * initializationBudgetParameter encRel F + 1) ^ 3 := by
  let N := initializationBudgetParameter encRel F
  let I := initializeOccurrences G
  have hi := fields_initializeOccurrences G
  have hM : G.vars.length ≤ F.vars.length := (hG.flatMap Constraint.scope).length_le
  have hE : (encCSP encRel encNat G).length ≤ (encCSP encRel encNat F).length := by
    change (G.flatMap (frame ∘ encConstraint encRel encNat)).length ≤
      (F.flatMap (frame ∘ encConstraint encRel encNat)).length
    exact (hG.flatMap _).length_le
  let S : State Rel := ⟨G, [], ⟨[]⟩⟩
  have hS : (encState encRel S).length ≤ N := by
    dsimp only [N, initializationBudgetParameter, S]
    enc_len [encState_apply, encStateFields, encRotationCertificate_apply,
      encRotationCertificateFields]
  have hs := State.component_size_le_encoding encRel S
  have hN : G.vars.length ≤ N := by dsimp only [N, initializationBudgetParameter]; omega
  have hrel : I.body.map Constraint.rel = G.map Constraint.rel := by
    have hl : I.body.length = G.length := hi.1
    apply List.ext_getElem (by simp only [List.length_map, hl])
    intro i h1 h2
    simp only [List.getElem_map]
    rw [hi.2.2.2.2.2.2.2 ⟨i, by simpa using h2⟩]
  apply State.encoding_length_le encRel I (4 * N)
  · rw [hi.1]; exact hs.1.trans (by omega)
  · rw [hi.2.2.2.1,← CSP.vars_length_eq_occurrences]; omega
  · rw [hi.2.1, List.length_range]; omega
  · rw [hi.2.2.2.2.2.1]; omega
  · rw [hrel]; exact hs.2.2.2.1.trans (by omega)
  · intro z hz
    have hm : z ∈ List.range G.vars.length := by
      have hv : I.body.vars = I.ports := hi.2.2.1
      have hp : I.ports = List.range G.vars.length := hi.2.1
      simpa only [hv, hp, List.mem_append, or_self] using hz
    have hb := List.mem_range.mp hm
    exact (Nat.size_le_self z).trans (by omega)
  · intro v hv
    have hb := hi.2.2.2.2.2.2.1 v hv
    exact (Nat.size_le_self v).trans (by omega)

/-- The raw initializer is plain polynomial time on EVERY CSP and arbitrary encoded Rel.
Scope lengths, not arity queries or binary source-label magnitudes, fund the whole fold. -/
theorem computableInPolyTime_initializeOccurrences (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime initializeOccurrences (encCSP encRel encNat) (encState encRel) := by
  let input := encPair (encState encRel) (encConstraint encRel encNat)
  have hI := ComputableInPolyTime.fst (encState encRel) (encConstraint encRel encNat)
  have hc := ComputableInPolyTime.snd (encState encRel) (encConstraint encRel encNat)
  have hscope := encConstraint_scope_polyTime hc
  have hn := (ComputableInPolyTime.length_list encNat).comp hscope
  have hm := (ComputableInPolyTime.length_list encNat).comp (encState_ports_polyTime encRel hI)
  have hindices := ComputableInPolyTime.unary_range' hn
  have hnames : ComputableInPolyTime
      (fun p : State Rel × Constraint Rel ℕ => List.range' p.1.ports.length p.2.scope.length)
      input (encList encNat) := by
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun p i => p.1.ports.length + i) hindices
      (ComputableInPolyTime.binary_add'
        ((ComputableInPolyTime.unary_to_binary.comp hm).comp
          (ComputableInPolyTime.fst input encUnary))
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd input encUnary)))
    simpa only [input, List.range'_eq_map_range, Function.comp_def] using hmap
  have hb := encState_body_polyTime encRel hI
  have hp := encState_ports_polyTime encRel hI
  have hr := encState_rotation_polyTime encRel hI
  have hrow := encConstraint_mk_polyTime (encConstraint_rel_polyTime hc) hnames
  have hbody := ComputableInPolyTime.listAppend' hb
    (ComputableInPolyTime.cons' hrow (ComputableInPolyTime.const []))
  have hports := ComputableInPolyTime.listAppend' hp hnames
  have hM : ComputableInPolyTime
      (fun p : State Rel × Constraint Rel ℕ => p.1.body.occurrences.length) input encUnary := by
    simpa only [CSP.vars_length_eq_occurrences, Function.comp_def] using
      (computableInPolyTime_length_vars encRel encNat).comp hb
  have htable := computableInPolyTime_appendRawCertificate hM hm hn hn hr
    (computableInPolyTime_numericAtomBoundaryCertificate.comp hn)
  have hstep := encState_mk_polyTime encRel hbody hports htable
  have hbound : PolyBounded (fun F => (encCSP encRel encNat F).length)
      (fun F => 64 * (4 * initializationBudgetParameter encRel F + 1) ^ 3) :=
    (PolyBounded.const 64).mul
      ((((PolyBounded.const 4).mul (budget_poly encRel)).add (.const 1)).pow 3)
  exact (ComputableInPolyTime.foldl_spec
    (encA := encConstraint encRel encNat) (encL := encCSP encRel encNat)
    ComputableInPolyTime.id' (ComputableInPolyTime.const (⟨[], [], ⟨[]⟩⟩ : State Rel)) hstep
    (fun _ consumed I => I = initializeOccurrences consumed) (fun _ => rfl)
    (fun _ consumed I c _ hI => by
      rw [hI]
      simp only [initializeOccurrences, List.foldl_append, List.foldl_cons, List.foldl_nil]) hbound
    (fun F consumed I hp hI => by rw [hI]; exact prefix_size encRel F consumed hp)).1

variable {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
variable (g : PPGadget ar sem cross) (w : GadgetWitness g)

/-- Execute one initializer, then the checked sorter/all-runs program on ORIGINAL metadata.
This is the actual caller; no assembly, sort trace, port map or target certificate is input. -/
@[expose] def sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) : State Rel :=
  sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars

private theorem aligned (F : CSP Rel ℕ) :
    F.vars.length = (initializeOccurrences F).ports.length := by
  rw [(fields_initializeOccurrences F).2.1, List.length_range]

/-- Full acceptance and the literal empty-boundary BODY checker are derived for every raw
formula, independently of its arity/semantics. Malformed arity is still rejected syntactically. -/
theorem accepted_sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) :
    let K := sortAndCloseInitializedOccurrences g w F
    K.Accepted ∧ K.ports = [] ∧ verifyRotationCertificate K.body K.rotation = true := by
  have hi := (fields_initializeOccurrences F).2.2.2.2.1
  exact ⟨accepted_sortAndCloseMetadataRuns g w _ _ hi,
    (components_sortAndCloseMetadataRuns g w _ _ (aligned F)).2.2.1,
    body_accepted_sortAndCloseMetadataRuns g w _ _ (aligned F) hi⟩

/-- Raw arity iff holds even when the semantics accepts a malformed scope. -/
theorem wellFormed_sortAndCloseInitializedOccurrences_iff (F : CSP Rel ℕ) :
    (sortAndCloseInitializedOccurrences g w F).body.WellFormed ar ↔ F.WellFormed ar :=
  (wellFormed_sortAndCloseMetadataRuns_iff g w _ _).trans
    (wellFormed_initializeOccurrences_iff ar F)

/-- The number of CROSS insertions is bounded by the number of unordered pairs
of input occurrences. Each insertion adds one copy of the gadget body. The final
table has two entries per output occurrence, including for nullary scopes. -/
theorem components_sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) :
    let T := (compute F.vars).requests.length
    let K := sortAndCloseInitializedOccurrences g w F
    T ≤ F.vars.length.choose 2 ∧
      K.body.length = F.length + T * g.body.length ∧
      K.body.occurrences.length = F.occurrences.length + T * g.body.occurrences.length ∧
      K.ports = [] ∧ K.rotation.successor.length = 2 * K.body.occurrences.length := by
  have hi := fields_initializeOccurrences F
  have hc := components_sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars (aligned F)
  refine ⟨(components_compute F.vars).2.1, hc.1.trans (by rw [hi.1]),
    hc.2.1.trans (by rw [hi.2.2.2.1]), hc.2.2.1, ?_⟩
  by_cases hn : F.vars = []
  · rw [sortAndCloseInitializedOccurrences, hn,
      sortAndCloseMetadataRuns_eq_self g w _ [] (Or.inr rfl)]
    rw [hi.2.2.2.2.2.1,← CSP.vars_length_eq_occurrences, hi.2.2.1, hi.2.1, List.length_range, hn]
    rfl
  · exact (hc.2.2.2.2.2 hn).1

private theorem read_initialized_port (F : CSP Rel ℕ) (η : ℕ → Bool) (k : ℕ)
    (hk : k < F.vars.length) :
    ((initializeOccurrences F).ports.map η).getD k false = η k := by
  rw [(fields_initializeOccurrences F).2.1,
    List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hk),
    List.getElem_map, List.getElem_range]

/-- ONE satisfying final assignment recovers an ORIGINAL source valuation by first
metadata occurrence after the actual changing collapse and tag lift. Unused original
names receive false, rather than being read at an unjustified reserved target label. -/
theorem recover_sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) (τ : ℕ → Bool)
    (ht : (sortAndCloseInitializedOccurrences g w F).body.eval sem τ = true) :
    let I := initializeOccurrences F
    let R := compute F.vars
    let J := sortBoundaryMetadata g w I F.vars
    let sorted := R.sortedKeys
    let states := fun s => (fun K : State Rel => closeFirstMetadataRun K
      (sorted.drop (sorted.length - K.ports.length)))^[s] J
    let Phi := (List.range sorted.length).foldl (fun f s => fun z =>
      let remaining := sorted.drop (sorted.length - (states s).ports.length)
      if f z ∈ (states s).ports.take (remaining.takeWhile
        (fun b => decide (b = remaining.headD 0))).length
      then (states s).ports.headD 0 else f z) id
    let η := fun k => τ (Phi (2 ^ R.requests.length * k))
    F.eval sem (fun v => if v ∈ F.vars then η (F.vars.idxOf v) else false) = true := by
  have h := recover_sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars
    (aligned F) τ ht
  apply recover_initializeOccurrences sem F _ h.1
  intro i j hi hj he
  have hv := h.2.2 i j hi hj he
  simpa only [read_initialized_port F _ i hi, read_initialized_port F _ j hj] using hv

/-- Every satisfying source assignment forwards via its live occurrence projection.
EVERY old FRESH name has the checked tag extension; outside the fresh range that projection
is false. This does not promise preservation at all original binary variable labels. -/
theorem forward_sortAndCloseInitializedOccurrences (F : CSP Rel ℕ) (σ : ℕ → Bool)
    (hs : F.eval sem σ = true) :
    ∃ τ : ℕ → Bool, (sortAndCloseInitializedOccurrences g w F).body.eval sem τ = true ∧
      ∀ k, τ (2 ^ (compute F.vars).requests.length * k) =
        if k < F.vars.length then σ (F.vars.getD k 0) else false := by
  let η := fun k => if k < F.vars.length then σ (F.vars.getD k 0) else false
  have hi := forward_initializeOccurrences sem F σ hs
  apply forward_sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars (aligned F) η hi
  intro i j hi hj he
  simp only [read_initialized_port F _ i hi, read_initialized_port F _ j hj,
    η, ite_eq_left hi, ite_eq_left hj, he]

/-- Raw satisfiability iff for the actual initialized/sorted/closed body. Source arity is
separate and preserved exactly; no many-one/source-problem theorem is claimed here. -/
theorem satisfiable_sortAndCloseInitializedOccurrences_iff (F : CSP Rel ℕ) :
    (sortAndCloseInitializedOccurrences g w F).body.Satisfiable sem ↔ F.Satisfiable sem := by
  constructor
  · rintro ⟨τ, ht⟩
    exact ⟨_, recover_sortAndCloseInitializedOccurrences g w F τ ht⟩
  · rintro ⟨σ, hs⟩
    obtain ⟨τ, ht, _⟩ := forward_sortAndCloseInitializedOccurrences g w F σ hs
    exact ⟨τ, ht⟩

/-- Fixed composition of the actual initializer, original metadata extraction and checked
sort/all-runs caller is plain polynomial time for every raw CSP and encoded Rel. -/
theorem computableInPolyTime_sortAndCloseInitializedOccurrences (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (sortAndCloseInitializedOccurrences g w)
      (encCSP encRel encNat) (encState encRel) := by
  have hinput := (computableInPolyTime_initializeOccurrences encRel).prod
    (computableInPolyTime_vars encRel encNat)
  have hcompiled := (computableInPolyTime_sortAndCloseMetadataRuns g w encRel).comp hinput
  have heq : sortAndCloseInitializedOccurrences g w =
      fun F => sortAndCloseMetadataRuns g w (initializeOccurrences F) F.vars := by
    funext F
    rfl
  rw [heq]
  simpa only [Function.comp_def] using hcompiled

end Cslib.Complexity.CSP.CrossInsertion
