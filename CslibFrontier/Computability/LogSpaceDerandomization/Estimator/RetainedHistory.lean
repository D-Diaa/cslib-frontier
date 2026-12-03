/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ForwardTerminal

/-!
# Descriptor witnesses for retained histories

A successful lookup in the final retained list identifies the descriptor that first
supplied the position. Its natural-number endpoint, evaluated using agreeing lower
port lookups, is the endpoint of the retained entry.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal

open Cslib Cslib.Complexity Cslib.Probability Cslib.RowCompression NormalizedMoments
open Turing.MultiTapeTM Matrix.FourthRootHierarchyParams

noncomputable section

variable {α : Type} {enc : α ↪ List Bool} {P N K : ℕ} [Fact P.Prime] [NeZero N]
  {F : PairedTimeLayerFamily enc} {a : α} {E : ℕ → Estimates P concreteParams}

private theorem descriptorFinalAddress
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M b : ℕ)
    (σ : Environment P 3) (x : ZMod P) (ordinal : ℕ)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k) (keep : ℕ → ℕ → Bool) :
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    let n := compatibleCapacity concreteParams.K (groups M)
    let j := groups M - 1
    let value := X.pos n (groups M) ordinal
    let address := TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M keep
      j ordinal
    (∀ k < groups M, X.Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) k) →
    value = address.bind (fun f => X.term (j - f.groupLag) f.descriptor) ∧
      value.isSome = address.isSome := by
  intro X n j value address htests
  have hgroups : 0 < groups M := Nat.succ_pos _
  have hj : j < groups M := by dsimp only [j]; omega
  have hlast : j + 1 = groups M := by dsimp only [j]; omega
  have hrep k (hk : k ≤ j) c (hc : c < X.count n k) (hkeep : X.keep k c = true) :
      IsRep (X.cand n k) c := by
    obtain ⟨z, hz, _⟩ := (htests k (hk.trans_lt hj)).sound c hc hkeep
    by_contra hn
    simp [CandidateRow.repPos, hn] at hz
  have h := TerminalFrame.resolveKept_term concreteParams.m p.walk concreteParams.K N M X
    (j := j) (fun _ _ => rfl) hrep ordinal
  rw [hlast] at h
  exact h

/-- A successful final retained lookup resolves to an enumerated descriptor at its original
producing group. The descriptor's exact move or recursive visit returns the same target. -/
theorem descriptor_of_retainedLookup
    (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
    (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
    (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
    (p : EstimatorParams) (τ : RowTask P concreteParams) (M b : ℕ)
    (σ : Environment P 3) (x y : ZMod P) (ordinal : ℕ)
    (hcover : ∀ {k}, k < M → Q.CoversRowsAt k)
    (keep : ℕ → ℕ → Bool) (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
    (hlookup : ∀ j < groups M, Q.PositionReadAgrees M (dyadicSlack (groups M) j) lookup) :
    let q := (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, ordinal⟩).query
    let X := descriptorCandidateRow Q p τ M hcover σ x keep
    let n := compatibleCapacity concreteParams.K (groups M)
    (∀ j < groups M, X.Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    X.pos n (groups M) ordinal = some y →
    ∃ f ∈ TerminalFrame.candidates concreteParams.m p.walk N q,
      TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M keep
        q.producingGroup ordinal = some f ∧
      let d := f.slack q
      let D := Desc.ofNat concreteParams.m N d f.descriptor
      if D.kind = .exact then
        ∃ port, D.exactVisit F a p (.ofTask τ) N M d P (ofEnv σ) x.val = (some port, y.val)
      else D.recursiveVisit p (.ofTask τ) concreteParams.k N M d P (ofEnv σ) lookup x.val =
        some y.val := by
  intro q X n htests hpos
  let j := groups M - 1
  have hj : j < groups M := by
    have hg : 0 < groups M := Nat.succ_pos _
    dsimp only [j]
    omega
  have hselected := (descriptorFinalAddress Q p τ M b σ x ordinal hcover keep htests).1
  change X.pos n (groups M) ordinal = _ at hselected
  rw [hselected] at hpos
  obtain ⟨f, hf, hterm⟩ := Option.bind_eq_some_iff.mp hpos
  have hmem : f ∈ TerminalFrame.candidates concreteParams.m p.walk N q :=
    TerminalFrame.resolveKept_mem_candidates concreteParams.m p.walk concreteParams.K N keep hf
  let d := f.slack q
  let D := Desc.ofNat concreteParams.m N d f.descriptor
  have hval : D.pos Q p τ M d σ x = some y := hterm
  have hreads : Q.PositionReadAgrees M d lookup :=
    hlookup (j - f.groupLag) ((Nat.sub_le _ _).trans_lt hj)
  have he := D.encodedEndpoint_eq_pos Q hP hbase p τ σ x lookup hreads
  rw [hval, Option.map_some] at he
  exact ⟨f, hmem, hf,
    (D.encodedEndpoint_eq_some_iff (F := F) (a := a) p (.ofTask τ) N M d P (ofEnv σ)
      x.val y.val lookup).mp he⟩

section RetainedLookup

variable (Q : PortSystem (F.hierarchyBase concreteParams a) E N)
  (hP : (F.hierarchyBase concreteParams a).size 0 ≤ P)
  (hbase : ∀ x q, Q.base x q = F.basePort a P x q.val)
  (p : EstimatorParams) (b : ℕ) (hcover : ∀ M, Q.CoversRowsAt M)
  (keep : Context concreteParams.m → ℕ → ℕ → ℕ → Bool)
  (lookup : RowCallData concreteParams.m → ℕ → Option ℕ)
  (left : RowCallData concreteParams.m → ℕ → Option (Fin K × ℕ))
  (hleft : ∀ row x, (left row x).map Prod.snd = lookup row x)
  (hlookup : ∀ M j, j < groups M →
    Q.PositionReadAgrees M (dyadicSlack (groups M) j) lookup)
  (hrows : ∀ (call : RowCallData concreteParams.m) (x y : ℕ), lookup call x = some y →
    ∃ (τ : RowTask P concreteParams) (σ : Environment P 3) (z w : ZMod P) (M ordinal : ℕ),
      call = ⟨.ofTask τ, M, ofEnv σ, ordinal⟩ ∧ x = z.val ∧ y = w.val ∧
      let owner : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
      let X := descriptorCandidateRow Q p τ M (fun {k} _ => hcover k) σ z (keep owner z.val)
      let n := compatibleCapacity concreteParams.K (groups M)
      (∀ j < groups M, X.Tests n (fun _ => concreteParams.K)
        (dyadicFloor p.η (groups M)) (clampRange b M) j) ∧
      X.pos n (groups M) ordinal = some w)

include Q hP hbase b hcover hleft hlookup hrows

/-- If successful encoded reads return positions of the retained lists, they reconstruct
exact origins whose checked terminal returns reach those positions. The lower read must
agree with the same mathematical port system, including missing ports. -/
theorem exists_resolvesOrigin_of_retainedLookup
    (call : RowCallData concreteParams.m) {x y : ℕ} (h : lookup call x = some y) :
    let owner : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
    let select (parent : Context concreteParams.m) (source : ℕ) :=
      parent.query.bind fun q => TerminalFrame.resolveKept concreteParams.m p.walk
        concreteParams.K N q.budget (keep parent source) q.producingGroup q.ordinal
    ∃ (o : ExactOrigin) (u v port : ℕ),
      ResolvesOrigin F a p concreteParams.k N left select owner x o u v port ∧
      TerminalFrame.completionEndpoint p concreteParams.k N owner o.stack v = some y := by
  intro owner select
  let base : Context concreteParams.m := ⟨P, p.roof, none⟩
  refine exists_resolvesOrigin_of_lookup p concreteParams.k N F a base lookup left select hleft
    ?_ call h
  intro c source target hsuccess
  obtain ⟨τ, σ, z, w, M, ord, rfl, rfl, rfl, htests, hpos⟩ := hrows c source target hsuccess
  let parent : Context concreteParams.m :=
    ⟨P, p.roof, some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, ord⟩)⟩
  obtain ⟨f, hf, hselected, hvisit⟩ :=
    descriptor_of_retainedLookup Q hP hbase p τ M b σ z w ord (fun {k} _ => hcover k)
      (keep parent z.val) lookup (hlookup M) htests hpos
  refine ⟨z.val_lt, w.val_lt, f, hf, ?_, ?_⟩
  · have hq : parent.query = some (Row.ofCall ⟨.ofTask τ, M, ofEnv σ, ord⟩).query :=
      Context.query_of_row rfl
    change select parent z.val = some f
    simp only [select, hq, Option.bind_some]
    exact hselected
  · exact hvisit

/-- A successful lookup in an agreeing retained list determines exactly one completion mark
for the source and retained ordinal. Every lookup contributing to the same column can use
one common root ordinal for the traversal. -/
theorem existsUnique_complete_mark_of_retainedLookup
    (back : RowCallData concreteParams.m → Fin K → ℕ → Option ℕ)
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    (call : RowCallData concreteParams.m) {x y : ℕ} (h : lookup call x = some y)
    (columnOrdinal : ℕ) (forward : Bool) :
    let owner : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
    let q := (Row.ofCall call).query
    let ordinal (parent : Context concreteParams.m) (f : TerminalFrame) (source : ℕ) :=
      parent.query.bind fun q => TerminalFrame.keptOrdinal concreteParams.m p.walk
        concreteParams.K N q.budget (keep parent source) q.producingGroup f
    let root := owner.withOrdinal columnOrdinal
    let g := SourceTour.retainedGraph p concreteParams.k N root left back F a ordinal
    ∃! k : SourceTour.Node K,
      (x, k) ∈ g.marks forward (2 * TerminalFrame.stackClock p concreteParams.k N root [] + 3)
        (y, .motion (.complete [])) ∧
      SourceTour.retainedAddress k = TerminalFrame.resolveKept concreteParams.m p.walk
        concreteParams.K N q.budget (keep owner x) q.producingGroup q.ordinal := by
  intro owner q ordinal root g
  dsimp only [g, root]
  rw [SourceTour.retainedGraph_withOrdinal, TerminalFrame.stackClock_nil_withOrdinal]
  have hq : owner.query = some q := Context.query_of_row rfl
  have horigin := exists_resolvesOrigin_of_retainedLookup Q hP hbase p b hcover keep lookup
    left hleft hlookup hrows call h
  have hmark := (SourceTour.existsUnique_complete_mark_iff p concreteParams.k N owner left back
    F a inverse concreteParams.K keep x y forward).mp horigin
  simpa only [hq, Option.bind_some] using hmark

/-- A completion mark at the selected address of an agreeing retained list reaches the
endpoint returned by that lookup. A selected address cannot represent a hole. -/
theorem retainedLookup_eq_of_complete_mark
    (back : RowCallData concreteParams.m → Fin K → ℕ → Option ℕ)
    (inverse : ∀ row x y i, left row x = some (i, y) ↔ back row i y = some x)
    (τ : RowTask P concreteParams) (σ : Environment P 3) (M port : ℕ)
    (x : ZMod P) (y columnOrdinal : ℕ) (forward : Bool) (k : SourceTour.Node K)
    (f : TerminalFrame) :
    let call : RowCallData concreteParams.m := ⟨.ofTask τ, M, ofEnv σ, port⟩
    let owner : Context concreteParams.m := ⟨P, p.roof, some (Row.ofCall call)⟩
    let q := (Row.ofCall call).query
    let root := owner.withOrdinal columnOrdinal
    let X := descriptorCandidateRow Q p τ M (fun {j} _ => hcover j) σ x (keep owner x.val)
    let n := compatibleCapacity concreteParams.K (groups M)
    let ordinal (parent : Context concreteParams.m) (descriptor : TerminalFrame) (source : ℕ) :=
      parent.query.bind fun q => TerminalFrame.keptOrdinal concreteParams.m p.walk
        concreteParams.K N q.budget (keep parent source) q.producingGroup descriptor
    let g := SourceTour.retainedGraph p concreteParams.k N root left back F a ordinal
    (∀ j < groups M, X.Tests n (fun _ => concreteParams.K)
      (dyadicFloor p.η (groups M)) (clampRange b M) j) →
    lookup call x.val = (X.pos n (groups M) port).map ZMod.val →
    TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N q.budget
      (keep owner x.val) q.producingGroup port = some f →
    SourceTour.retainedAddress k = some f →
    (x.val, k) ∈ g.marks forward (2 * TerminalFrame.stackClock p concreteParams.k N root [] + 3)
      (y, .motion (.complete [])) → lookup call x.val = some y := by
  intro call owner q root X n ordinal g htest hlookup' hf hk hm
  have h := (descriptorFinalAddress Q p τ M b σ x port (fun {j} _ => hcover j)
    (keep owner x.val) htest).2
  change (X.pos n (groups M) port).isSome = _ at h
  rw [show TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N M
    (keep owner x.val) (groups M - 1) port = some f from hf, Option.isSome_some] at h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp h
  have hval : lookup call x.val = some z.val := by rw [hlookup', hz, Option.map_some]
  obtain ⟨l, ⟨hl, hla⟩, _⟩ := existsUnique_complete_mark_of_retainedLookup Q hP hbase p b
    hcover keep lookup left hleft hlookup hrows back inverse call hval columnOrdinal forward
  have hq : owner.query = some q := Context.query_of_row rfl
  dsimp only [g, root] at hm hl
  simp only [SourceTour.retainedGraph_withOrdinal, TerminalFrame.stackClock_nil_withOrdinal]
    at hm hl
  have hf' : TerminalFrame.resolveKept concreteParams.m p.walk concreteParams.K N q.budget
      (keep owner x.val) q.producingGroup q.ordinal = some f := hf
  have he := SourceTour.eq_complete_marks_of_selectedAddress p concreteParams.k N owner
    left back F a inverse concreteParams.K keep forward hm
    (by simpa only [hq, Option.bind_some, hf'] using hk) hl
    (by simpa only [hq, Option.bind_some] using hla)
  exact hval.trans (congrArg (fun r : ℕ × SourceTour.Node K => some r.1) he.symm)

end RetainedLookup

end
end Matrix.HierarchyParams.H4RankEnvironment.ForwardTerminal
