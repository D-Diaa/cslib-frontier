/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.ExactMoveSpace
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.PredecessorTour
import Mathlib.Data.List.Nodup

/-!
# The exact branch of the estimator descriptor tour

The tour uses a numbered descriptor at a start, and the same number and an incoming port at
the intermediate node after an exact move. Every successful exact descriptor ends at the
same control node. The exact leaf requests reconstruct the descriptor using the row's slack.
The cursor changes only in the leaves and is shared by the search.

## Main results

* `DescriptorTour.exactTour_sound` proves that the predecessors undo the steps and preserve the
  bounds on the descriptor, port and shared cursor.
* `DescriptorTour.exactTour_oracle` relates the exact leaf requests and their answers to the graph,
  including preservation of the cursor on rejection.
* `DescriptorTour.exactTour_below` bounds the predecessor tree by three levels.
* `DescriptorTour.exactTour_step_iff_pos` identifies the exact starting edges using the descriptor
  endpoint in the row.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment.DescriptorTour

open Cslib.Complexity Cslib.Probability Cslib.LogSpaceEstimation Turing.MultiTapeTM

/-- Only the descriptor number and the inverse token are saved as node data. -/
inductive Node where
  /-- Start at a numbered descriptor. -/
  | start (index : ℕ)
  /-- An exact descriptor reached its endpoint through this incoming port. -/
  | exact (index incoming : ℕ)
  /-- The common terminal node at an accepted endpoint. -/
  | done

/-- The inverse leaf has one candidate. At the common end, a candidate specifies the
descriptor and its incoming port. -/
inductive Candidate where
  /-- Invert the exact move. -/
  | source
  /-- Recover the intermediate node with a particular inverse token. -/
  | exact (index incoming : ℕ)
  deriving DecidableEq

/-- A request for an exact leaf, or for resumption with the same cursor. -/
inductive Request where
  /-- Resume without moving. -/
  | nop
  /-- Visit a numbered descriptor. -/
  | exactVisit (index : ℕ)
  /-- Reverse a numbered descriptor with its incoming port. -/
  | exactUnvisit (index incoming : ℕ)

/-- An answer is a rejection, a leaf port or start ordinal, or a start node. -/
abbrev Answer := Option (ℕ ⊕ Node)

variable {α : Type} {enc : α ↪ List Bool} (F : PairedTimeLayerFamily enc) (a : α)
  {m : ℕ} (p : EstimatorParams) (τ : RowTaskData m) (N M d P : ℕ) (σ : EnvData 3)

private noncomputable def visit (index x : ℕ) : Option ℕ × ℕ :=
  (Desc.ofNat m N d index).exactVisit F a p τ N M d P σ x

private noncomputable def unvisit (index q y : ℕ) : Option ℕ × ℕ :=
  (Desc.ofNat m N d index).exactUnvisit F a p τ N M d P σ y q

private def nodeAnswer (k : ℕ → Node) : Option Answer → Option Node
  | some (some (.inl q)) => some (k q)
  | _ => none

private def moveResult (k : ℕ → Node) (r : Option ℕ × ℕ) : Option (ℕ × Node) :=
  r.1.map fun q => (r.2, k q)

private theorem moveResult_eq_some {k : ℕ → Node} {r : Option ℕ × ℕ} {y : ℕ} {n : Node} :
    moveResult k r = some (y, n) ↔ ∃ q, r = (some q, y) ∧ k q = n := by
  simp only [moveResult, Option.map_eq_some_iff, Prod.ext_iff, and_assoc]

private theorem moveResult_eq_none {k : ℕ → Node} {r : Option ℕ × ℕ} :
    moveResult k r = none ↔ r.1 = none :=
  Option.map_eq_none_iff

private theorem nodeAnswer_move (k : ℕ → Node) (r : Option ℕ × ℕ) :
    (nodeAnswer k (some (r.1.map Sum.inl))).map (r.2, ·) = moveResult k r := by
  cases r with
  | mk port cursor => cases port <;> rfl

/-- The exact leaf interpreter uses the shared cursor and reconstructs its descriptor from
the request index. -/
noncomputable def exactOracle : Request → ℕ → Answer × ℕ
  | .nop, x => (none, x)
  | .exactVisit i, x =>
    let r := visit F a p τ N M d P σ i x
    (r.1.map Sum.inl, r.2)
  | .exactUnvisit i q, y =>
    let r := unvisit F a p τ N M d P σ i q y
    (r.1.map Sum.inl, r.2)

/-- The bounds on the data in a node of the exact descriptor tour. -/
@[expose] def Legal (count dIn : ℕ) : Node → Prop
  | .start i => i < count
  | .exact i q => i < count ∧ q < dIn
  | .done => True

/-- The exact descriptor graph for one group. The starts are the group's descriptor numbers.
Each successful start moves to an intermediate node that carries the incoming port,
then drops both the descriptor number and the port at the common end. -/
noncomputable def exactTour : Tour ℕ Node Candidate Request Answer where
  step
    | (x, .start i) => moveResult (.exact i) (visit F a p τ N M d P σ i x)
    | (y, .exact _ _) => some (y, .done)
    | (_, .done) => none
  pre
    | (y, .exact i q), .source => moveResult (fun _ => .start i) (unvisit F a p τ N M d P σ i q y)
    | (y, .done), .exact i q => some (y, .exact i q)
    | _, _ => none
  cands
    | .start _ => []
    | .exact _ _ => [.source]
    | .done => (((List.range (descCount m p.walk N d)).product (List.range F.dIn)).map
        fun (i, q) => .exact i q)
  idx
    | .exact i q => .exact i q
    | _ => .source
  mark
    | .start _ => true
    | _ => false
  final
    | .done => true
    | _ => false
  out r := r
  nop := .nop
  ask
    | .exact i q, .source => .exactUnvisit i q
    | _, _ => .nop
  got
    | .exact i _, .source, r => nodeAnswer (fun _ => .start i) r
    | .done, .exact i q, _ => some (.exact i q)
    | _, _, _ => none
  askUp
    | .start i => .exactVisit i
    | _ => .nop
  gotUp
    | .start i, r => nodeAnswer (.exact i) r
    | .exact _ _, _ => some .done
    | .done, _ => none

private theorem mem_exactCandidates {i q : ℕ} :
    Candidate.exact i q ∈
      ((List.range (descCount m p.walk N d)).product (List.range F.dIn)).map
        (fun (j, r) => Candidate.exact j r) ↔
      i < descCount m p.walk N d ∧ q < F.dIn := by
  simp [and_assoc]

private theorem unvisit_eq_some_iff {i q y port x : ℕ} :
    unvisit F a p τ N M d P σ i q y = (some port, x) ↔
      visit F a p τ N M d P σ i x = (some q, y) ∧ port = (Desc.ofNat m N d i).left % N :=
  (Desc.ofNat m N d i).exactUnvisit_eq_some_iff F a p τ N M d P σ

private theorem pre_exact_eq_some {x y i q : ℕ} {c : Candidate} {k : Node} :
    (exactTour F a p τ N M d P σ).pre (y, .exact i q) c = some (x, k) ↔
      c = .source ∧ k = .start i ∧ visit F a p τ N M d P σ i x = (some q, y) := by
  cases c with
  | source =>
    simp [exactTour, moveResult_eq_some, unvisit_eq_some_iff, eq_comm (a := Node.start i), and_comm]
  | exact _ _ => simp [exactTour]

private theorem visit_eq_some_bounds {i x q y : ℕ}
    (h : visit F a p τ N M d P σ i x = (some q, y)) :
    x < F.dim a ∧ y < F.dim a ∧ q < F.dIn := by
  have he := (Desc.ofNat m N d i).exactVisit_outPort F a p τ N M d P σ x h
  obtain ⟨hx, -, hy, hq⟩ := F.bounds_of_outPortNat_eq_some a he
  exact ⟨hx, hy, hq⟩

/-- The exact graph uses the correct index for each predecessor and preserves legal nodes
and field representatives. -/
theorem exactTour_sound (hP : F.dim a ≤ P) :
    (exactTour F a p τ N M d P σ).Sound
      (Legal (descCount m p.walk N d) F.dIn) (· < P) where
  step_eq := by
    rintro ⟨y, i | ⟨i, q⟩ | _⟩ ⟨x, k⟩ c _ _ hc he
    · simp [exactTour] at hc
    · obtain ⟨rfl, rfl, hv⟩ := (pre_exact_eq_some F a p τ N M d P σ).mp he
      exact ⟨moveResult_eq_some.mpr ⟨q, hv, rfl⟩, rfl⟩
    · cases c with
      | source => simp [exactTour] at he
      | exact i q =>
        simp only [exactTour, Option.some.injEq] at he
        cases he
        exact ⟨rfl, rfl⟩
  pre_eq := by
    rintro ⟨y, k⟩ ⟨x, i | ⟨i, q⟩ | _⟩ hl _ he
    · obtain ⟨q, hv, rfl⟩ := moveResult_eq_some.mp he
      exact ⟨by simp [exactTour], (pre_exact_eq_some F a p τ N M d P σ).mpr ⟨rfl, rfl, hv⟩⟩
    · simp only [exactTour, Option.some.injEq] at he
      cases he
      exact ⟨(mem_exactCandidates F p N d).mpr hl, rfl⟩
    · simp [exactTour] at he
  pre_legal := by
    rintro ⟨y, i | ⟨i, q⟩ | _⟩ ⟨x, k⟩ c hl hy hc he
    · simp [exactTour] at hc
    · obtain ⟨_, rfl, hv⟩ := (pre_exact_eq_some F a p τ N M d P σ).mp he
      exact ⟨hl.1, (visit_eq_some_bounds F a p τ N M d P σ hv).1.trans_le hP⟩
    · cases c with
      | source => simp [exactTour] at he
      | exact i q =>
        simp only [exactTour, Option.some.injEq] at he
        cases he
        exact ⟨(mem_exactCandidates F p N d).mp hc, hy⟩
  step_legal := by
    rintro ⟨y, k⟩ ⟨x, i | ⟨i, q⟩ | _⟩ hl hx he
    · obtain ⟨q, hv, rfl⟩ := moveResult_eq_some.mp he
      obtain ⟨-, hy, hq⟩ := visit_eq_some_bounds F a p τ N M d P σ hv
      exact ⟨⟨hl, hq⟩, hy.trans_le hP⟩
    · simp only [exactTour, Option.some.injEq] at he
      cases he
      exact ⟨trivial, hx⟩
    · simp [exactTour] at he
  nodup := by
    rintro (i | ⟨i, q⟩ | _) <;> simp only [exactTour]
    · exact List.nodup_nil
    · exact List.nodup_singleton _
    · apply (List.nodup_range.product List.nodup_range).map
      rintro ⟨i, q⟩ ⟨j, r⟩ h
      cases h
      rfl
  mark_cands := by
    rintro (i | ⟨i, q⟩ | _) h <;> simp_all [exactTour]

/-- Interpreting each of the exact requests realizes the predecessor and step of the graph.
The leaf leaves the cursor in place if its move is rejected. -/
theorem exactTour_oracle :
    (exactTour F a p τ N M d P σ).Oracle
      (Legal (descCount m p.walk N d) F.dIn) (· < P) (exactOracle F a p τ N M d P σ) where
  nop _ := rfl
  ask := by
    intro k c y _ hc _
    rcases k with i | ⟨i, q⟩ | _
    · simp [exactTour] at hc
    · obtain rfl : c = .source := by simpa [exactTour] using hc
      refine ⟨nodeAnswer_move _ _, fun h => ?_⟩
      exact congrArg Prod.snd ((Desc.ofNat m N d i).exactUnvisit_of_none F a p τ N M d P σ y q
        (moveResult_eq_none.mp h))
    · cases c with
      | source => simp [exactTour] at hc
      | exact i q => simp [exactTour, exactOracle]
  askUp := by
    intro k x _ _
    rcases k with i | ⟨i, q⟩ | _
    · refine ⟨nodeAnswer_move _ _, fun h => ?_⟩
      exact congrArg Prod.snd ((Desc.ofNat m N d i).exactVisit_of_none F a p τ N M d P σ x
        (moveResult_eq_none.mp h))
    · simp [exactTour, exactOracle]
    · simp [exactTour, exactOracle]

/-- The common end, intermediate exact node, and start give at most three levels. -/
theorem exactTour_below (s : ℕ × Node) :
    (exactTour F a p τ N M d P σ).Below 3 s := by
  let t := exactTour F a p τ N M d P σ
  have hexact (n y i q : ℕ) : t.Below (n + 2) (y, .exact i q) := by
    refine Or.inr fun c _ (x, k) he => ?_
    obtain ⟨_, rfl, _⟩ := (pre_exact_eq_some F a p τ N M d P σ).mp he
    exact Or.inl rfl
  rcases s with ⟨x, i | ⟨i, q⟩ | _⟩
  · exact Or.inl rfl
  · exact hexact 1 x i q
  · refine Or.inr fun c _ y he => ?_
    cases c with
    | source => simp [exactTour] at he
    | exact i q =>
      simp only [exactTour, Option.some.injEq] at he
      cases he
      exact hexact 0 x i q

variable {HP : FourthRootHierarchyParams 16 1 16 32 8}
  {P : ℕ} [Fact P.Prime] {B : HierarchyBase HP} {E : ℕ → Estimates P HP} {N : ℕ} [NeZero N]
  (Q : PortSystem B E N) (τ : RowTask P HP) (M d : ℕ) (σ : Environment P 3)

/-- A numbered exact descriptor starts an edge at precisely its mathematical endpoint,
and the intermediate node retains the incoming port for that edge. -/
theorem exactTour_step_iff_pos (i : ℕ) (x y : ZMod P) (hP : F.dim a ≤ P)
    (hkind : (Desc.ofNat HP.m N d i).kind = .exact)
    (hb : ∀ x q, Q.base x q = F.basePort a P x q.val) :
    (Desc.ofNat HP.m N d i).pos Q p τ M d σ x = some y ↔
      ∃ q, (exactTour F a p (.ofTask τ) N M d P (ofEnv σ)).step (x.val, .start i) =
        some (y.val, .exact i q) := by
  rw [(Desc.ofNat HP.m N d i).exactVisit_eq_some_iff F a hkind p Q τ M d σ x y hP (hb _ _)]
  simp only [exactTour, moveResult_eq_some, Node.exact.injEq, true_and]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, q, hq, rfl⟩
  · rintro ⟨q, _, hq, rfl⟩
    exact ⟨_, hq⟩

end Matrix.HierarchyParams.H4RankEnvironment.DescriptorTour
