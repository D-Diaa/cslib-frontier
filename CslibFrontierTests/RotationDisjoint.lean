/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.DisjointGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeEndJoin
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexJoinGenus
import CslibFrontier.Computability.Complexity.Problems.Graph.SeparatorSide

/-! Exact disjoint blocks include sparse names, loops, repeated declarations and empty blocks. -/

namespace CslibFrontierTests.RotationDisjoint

open Cslib.Complexity Graph.RotationSystem

private abbrev G : Graph := ⟨[1000, 100000, 7, 9, 9], [(1000, 100000), (7, 7)]⟩
private abbrev c : Graph.RotationCertificate := ⟨[0, 1, 3, 2]⟩
private noncomputable def r : Graph.RotationSystem G :=
  Graph.RotationCertificate.decode G c (by decide)

private theorem genus : r.NumericalGenusZero :=
  (Graph.RotationCertificate.verifyEuler_eq_true_iff (by decide :
    Graph.RotationCertificate.verifyRotation G c = true)).mp (by decide)

-- Two copies with equal old names occupy disjoint parity-tagged blocks, without deduplication.
example : (G.disjointUnion G).vertices =
    [2000, 200000, 14, 18, 18, 2001, 200001, 15, 19, 19] := rfl

example : (G.disjointUnion G).edges =
    [(2000, 200000), (14, 14), (2001, 200001), (15, 15)] := rfl

example : Graph.RotationCertificate.ofRotation (r.disjointUnion r) =
    ⟨[0, 1, 3, 2, 4, 5, 7, 6]⟩ := by decide +kernel

example : (r.disjointUnion r).NumericalGenusZero :=
  numericalGenusZero_disjointUnion r r (by decide) (by decide) genus genus

example : Graph.RotationCertificate.verifyGenusZero (G.disjointUnion G)
    ⟨[0, 1, 3, 2, 4, 5, 7, 6]⟩ = true := by decide

-- The same loop end is carried to its own occurrence in each tagged copy.
example :
    (r.disjointUnion r).sourceTail (Graph.disjointDartEquiv G G (.inl (1, false))) =
      [Graph.disjointDartEquiv G G (.inl (1, true))] ∧
    (r.disjointUnion r).sourceTail (Graph.disjointDartEquiv G G (.inr (1, false))) =
      [Graph.disjointDartEquiv G G (.inr (1, true))] := by
  have indexInjective : Function.Injective (Graph.Dart.index (G := G)) :=
    fun _ _ h => (Graph.Dart.indexEquiv G).injective (Fin.ext h)
  have tail : r.sourceTail (1, false) = [(1, true)] := by
    apply List.map_injective_iff.mpr indexInjective
    rw [r.sourceTail_map_index (by decide), show Graph.RotationCertificate.ofRotation r = c by
      decide +kernel]
    decide
  rw [r.sourceTail_disjointUnion_inl, r.sourceTail_disjointUnion_inr, tail]
  exact ⟨rfl, rfl⟩

private abbrev h : Graph.Dart (G.disjointUnion G) :=
  Graph.disjointDartEquiv G G (Sum.inl (0, false))
private abbrev k : Graph.Dart (G.disjointUnion G) :=
  Graph.disjointDartEquiv G G (Sum.inr (0, false))

private theorem different : ¬ Graph.RotationCertificate.SameComponent
    (G.disjointUnion G) h.vertex k.vertex := by
  rw [sameComponent_disjointUnion_iff (by decide) (by decide)]
  exact not_false

-- The join's different-component premise is derived from the actual disjoint coordinates.
example : ((r.disjointUnion r).mergeVertices h k (by decide)).NumericalGenusZero :=
  numericalGenusZero_mergeVertices_of_not_sameComponent _
    (Graph.endpoints_declared_disjointUnion G G (by decide) (by decide))
    (numericalGenusZero_disjointUnion r r (by decide) (by decide) genus genus)
    h k (by decide) different

example : Graph.RotationCertificate.ofRotation
    ((r.disjointUnion r).mergeVertices h k (by decide)) =
      ⟨[4, 1, 3, 2, 0, 5, 7, 6]⟩ := by decide +kernel

example : Graph.RotationCertificate.verifyGenusZero (mergeGraph h k)
    ⟨[4, 1, 3, 2, 0, 5, 7, 6]⟩ = true := by decide

-- A marker join removes only the right copy of the bridge, even when old labels
-- coincide. Both ends of an untouched loop keep their original successor.
example : ∃ (K : Graph) (t : Graph.RotationSystem K)
    (lift : Graph.Dart K ↪ Graph.Dart G ⊕ Graph.Dart G),
    t.NumericalGenusZero ∧ Sum.inr ((0, false) : Graph.Dart G) ∉ Set.range lift ∧
      ∃ d : Graph.Dart K, lift d = .inr (1, false) ∧
        lift (t.rotate d) = .inr (1, true) := by
  obtain ⟨K, t, lift, _, _, _, hz, _, _, cover, interior, _, _, _, _⟩ :=
    r.exists_numericalGenusZero_glueDisjointMarkerEdges r (by decide) (by decide) genus genus
      (0, false) (0, false) (by decide) (by decide)
  obtain ⟨d, hd⟩ := (cover (.inr (1, false))).mpr (by decide)
  have step := interior d (by rw [hd]; decide)
  have loop : r.rotate (1, false) = (1, true) := by decide +kernel
  refine ⟨K, t, lift, hz, fun hm => ((cover _).mp hm).1 rfl, d, hd, ?_⟩
  simpa only [hd, Sum.map_inr, loop] using step

-- The two ends of one loop still share a vertex, and the equally named loop in
-- another piece is a different vertex after gluing.
example : ∃ (K : Graph) (lift : Graph.Dart K ↪ Σ _ : Fin 2, Graph.Dart G)
    (d e f : Graph.Dart K),
    lift d = ⟨0, (1, false)⟩ ∧ lift e = ⟨0, (1, true)⟩ ∧ lift f = ⟨1, (1, false)⟩ ∧
      d.vertex = e.vertex ∧ d.vertex ≠ f.vertex := by
  obtain ⟨K, _, lift, u, _, _, _, cover, ends, _, fiber, _, _, _, _⟩ :=
    exists_numericalGenusZero_glueMarkerList (fun _ : Fin 2 => G) (fun _ => r)
      (fun _ => (0, false)) (fun _ => by decide) (fun _ => genus) (fun _ => by decide)
      0 [1] (by decide)
  obtain ⟨d, hd⟩ := (cover ⟨0, (1, false)⟩).mpr (by decide)
  obtain ⟨e, he⟩ := (cover ⟨0, (1, true)⟩).mpr (by decide)
  obtain ⟨f, hf⟩ := (cover ⟨1, (1, false)⟩).mpr (by decide)
  have front : d.vertex ≠ u.vertex := fun h => by
    have h' := (ends d).1.mp h
    rw [hd] at h'
    contradiction
  have back : d.vertex ≠ u.reverse.vertex := fun h => by
    have h' := (ends d).2.mp h
    rw [hd] at h'
    contradiction
  exact ⟨K, lift, d, e, f, hd, he, hf, (fiber d e front back).mpr (by rw [hd, he]; decide),
    fun h => by
      have h' := (fiber d f front back).mp h
      rw [hd, hf] at h'
      contradiction⟩

-- Parallel terminal edges have distinct pieces, even when their endpoint labels agree.
example :
    let H : Graph := ⟨[0, 1], [(0, 1), (0, 1)]⟩
    let v : {w : ℕ // w ≠ 0} := ⟨1, by decide⟩
    let e := H.separatorPieceDartEquiv 0 v (by decide)
    (e.symm (0, false)).1.val = .inr 0 ∧ (e.symm (1, false)).1.val = .inr 1 := by
  intro H v e
  have piece (j : Fin H.edges.length) (hends : ∀ tag : Bool,
      (Graph.Dart.vertex (G := H) (j, tag) = 0 ∨ Graph.Dart.vertex (G := H) (j, tag) = v.val)) :
      (e.symm (j, false)).1.val = .inr j := by
    let p : ↥(H.separatorPieces 0 v) :=
      ⟨.inr j, (H.mem_separatorPieces_edge 0 v j).mpr hends⟩
    let d : {d : Graph.Dart H // d.1 ∈ H.separatorPieceEdges 0 v p.val} :=
      ⟨(j, false), Finset.mem_singleton_self j⟩
    have h : e ⟨p, d⟩ = (j, false) := rfl
    rw [← h, e.symm_apply_apply]
  exact ⟨piece 0 (by decide), piece 1 (by decide)⟩

private def emptyRotation : Graph.RotationSystem (⟨[99, 99], []⟩ : Graph) where
  rotate := Equiv.refl _
  sameCycle_iff d := Fin.elim0 d.1

private theorem emptyGenus : emptyRotation.NumericalGenusZero := by
  apply (emptyRotation.numericalGenusZero_iff_component_cards (by decide)).mpr
  intro d
  exact Fin.elim0 d.1

example : (emptyRotation.disjointUnion r).NumericalGenusZero :=
  numericalGenusZero_disjointUnion _ _ (by decide) (by decide) emptyGenus genus

example : Graph.RotationCertificate.ofRotation (emptyRotation.disjointUnion r) =
    ⟨[0, 1, 3, 2]⟩ := by decide +kernel

example : (r.disjointUnion emptyRotation).NumericalGenusZero :=
  numericalGenusZero_disjointUnion _ _ (by decide) (by decide) genus emptyGenus

end CslibFrontierTests.RotationDisjoint
