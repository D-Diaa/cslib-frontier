/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.PathMarker
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
public import CslibFrontier.Computability.Complexity.Problems.Graph.SeparatorSide
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SeparatingPairOrder
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeEndJoin
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.SeparatorJoin
import Mathlib.Tactic.FinCases

/-!
# Smaller polygonal drawings at a separating pair

A path through a different interior supplies a marker edge to one side. Both of its
terminal edge occurrences are omitted from the side, so the augmented drawing is smaller.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal

/-- Draw one separator side with a simple marker whose rays come from two darts into
a disjoint interior. An induced path connects their inner ends. The marker consumes
one edge, and the two distinct terminal edges of the path lie outside the retained side,
giving a strict edge-count decrease. The smaller drawing satisfies the same regularity,
incidence, and parity conditions. Its realized rotation reads the original outgoing
directions of the retained darts and the two chosen marker darts. At either marker
endpoint, the lift covers exactly the side darts once the marker itself is omitted. -/
theorem HasRegularContacts.exists_smaller_separatorSide {G : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) {marked : ℕ → Prop} (heven : D.EvenCrossings marked)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (hopposite : ∀ w, Function.Injective fun d : {d : Dart G // d.vertex = w} =>
      d.val.reverse.vertex)
    (a b : Dart G) (hab : a.vertex ≠ b.vertex) (S : Finset ℕ) {T : Set ℕ}
    (hS : a.vertex ∉ S ∧ b.vertex ∉ S) (hT : a.vertex ∉ T ∧ b.vertex ∉ T)
    (hdisj : Disjoint (S : Set ℕ) T)
    (ha : a.reverse.vertex ∈ T) (hb : b.reverse.vertex ∈ T)
    (hreach : (G.toSimpleGraph.induce T).Reachable ⟨a.reverse.vertex, ha⟩ ⟨b.reverse.vertex, hb⟩) :
    let H := G.separatorSide a.vertex b.vertex S
    let J : Graph := ⟨H.vertices, (a.vertex, b.vertex) :: H.edges⟩
    J.edges.length < G.edges.length ∧
    ∃ (A : PolygonalDrawing J) (r : RotationSystem J) (lift : Dart J ↪ Dart G),
      (∀ w ∈ J.incidenceVertices, w ∈ J.vertices) ∧
      A.vertex = D.vertex ∧
      (∀ e : Fin H.edges.length, A.route e.succ =
        D.route (G.separatorSideEdgeEquiv a.vertex b.vertex S e).val) ∧
      (∀ e, (A.route e).IsSimple) ∧ A.HasRegularContacts ∧ A.EvenCrossings marked ∧
      Set.InjOn A.vertex {w | w ∈ J.vertices} ∧
      (∀ w, Function.Injective fun d : {d : Dart J // d.vertex = w} => d.val.reverse.vertex) ∧
      A.Realizes r ∧ (∀ tag, lift (0, tag) = if tag then b else a) ∧
      (∀ (e : Fin H.edges.length) tag,
        lift (e.succ, tag) = ((G.separatorSideEdgeEquiv a.vertex b.vertex S e).val, tag)) ∧
      (∀ d, (lift d).vertex = d.vertex ∧ A.direction d = D.direction (lift d)) ∧
      ∀ (tag : Bool) (d : Dart G),
        d.vertex = Dart.vertex (G := J) (0, tag) ∧
          d.1 ∈ G.separatorSideEdges a.vertex b.vertex S ↔
          ∃ x : Dart J, x.vertex = (Dart.vertex (G := J) (0, tag)) ∧
            x ≠ (0, tag) ∧ lift x = d := by
  intro H J
  let u := a.vertex
  let v := b.vertex
  let keep := G.separatorSideEdges u v S
  let index := G.separatorSideEdgeEquiv u v S
  let edges : Fin H.edges.length ↪ Fin G.edges.length :=
    index.toEmbedding.trans (Function.Embedding.subtype _)
  have hEnd (e : Fin H.edges.length) (tag : Bool) :
      Dart.vertex (G := G) (edges e, tag) = Dart.vertex (G := H) (e, tag) :=
    G.vertex_separatorSideEdgeEquiv u v S e tag
  have hnot (w : ℕ) (hw : w ∈ T) : ¬(w ∈ S ∨ w = u ∨ w = v) := by
    rintro (h | rfl | rfl)
    · exact Set.disjoint_left.mp hdisj h hw
    · exact hT.1 hw
    · exact hT.2 hw
  have heOut (d : Dart G) (hd : d.vertex ∈ T) : d.1 ∉ keep :=
    fun h => hnot _ hd (((G.mem_separatorSideEdges u v S d.1).mp h).2 d.2)
  have hne : a.1 ≠ b.1 := by
    intro h
    rcases Dart.eq_or_eq_reverse_of_edge_eq (d := b) (e := a) h.symm with hb' | hb'
    · exact hab (congrArg Dart.vertex hb'.symm)
    · exact hT.2 (hb'.symm ▸ ha)
  have hca : a.1 ∉ keep := heOut a.reverse ha
  have hcb : b.1 ∉ keep := heOut b.reverse hb
  have hcab : a.1 ∉ insert b.1 keep := fun h =>
    (Finset.mem_insert.mp h).elim hne hca
  have hcount := (insert a.1 (insert b.1 keep)).card_le_univ
  rw [Finset.card_insert_of_notMem hcab, Finset.card_insert_of_notMem hcb,
    Fintype.card_fin] at hcount
  have hsmall : J.edges.length < G.edges.length := by
    change (List.ofFn (fun i : Fin keep.card => G.edges[keep.orderEmbOfFin rfl i])).length + 1 < _
    rw [List.length_ofFn]
    omega
  obtain ⟨n, path, inner, hstart, hfinish, hfrom, hto, heInj, hiInj, hin⟩ :=
    Dart.exists_path_of_induced_reachable a b hT.1 hT.2
      (fun h => hab (congrArg Dart.vertex h)) ha hb hreach
  have hinT (i : Fin n) : inner i ∈ T := (hin i).choose
  let site : Fin (n + 1 + 1) → ℕ := Fin.cons u (Fin.snoc inner v)
  have hu : site 0 = u := rfl
  have hv : site (Fin.last (n + 1)) = v := by simp [site]
  have hfull_inj : Function.Injective site := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i, he⟩
      revert he
      refine Fin.lastCases ?_ (fun k he => ?_) i
      · rw [Fin.snoc_last]
        exact hab.symm
      · rw [Fin.snoc_castSucc] at he
        apply hT.1
        change u ∈ T
        rw [← he]
        exact hinT k
    · apply Fin.snoc_injective_of_injective hiInj
      rintro ⟨i, he⟩
      apply hT.2
      change v ∈ T
      rw [← he]
      exact hinT i
  have fromSite (i : Fin (n + 1)) : (path i).vertex = site i.castSucc := by
    rw [hfrom i]
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · simp only [site, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc, Fin.cases_succ]
  have toSite (i : Fin (n + 1)) : (path i).reverse.vertex = site i.succ := by
    rw [hto i]
    change Fin.lastCases (motive := fun _ => ℕ) v inner i =
      Fin.snoc (α := fun _ => ℕ) inner v i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [Fin.lastCases_last, Fin.snoc_last]
    · rw [Fin.lastCases_castSucc, Fin.snoc_castSucc]
  have hAway (i : Fin (n + 1 + 1)) (hi : site i ∈ H.vertices) :
      i = 0 ∨ i = Fin.last (n + 1) := by
    have hw := ((G.mem_separatorSide_vertices u v S _).mp hi).2
    revert hw
    refine Fin.cases (fun _ => .inl rfl) (fun j => ?_) i
    refine Fin.lastCases (fun _ => .inr (Fin.succ_last _)) (fun k hk => ?_) j
    exact (hnot _ (hinT k) (by simpa only [site, Fin.cons_succ, Fin.snoc_castSucc] using hk)).elim
  have hpathOut (i : Fin (n + 1)) : (path i).1 ∉ keep := by
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [hstart]
      exact hca
    · apply heOut (path k.succ)
      rw [hfrom]
      exact hinT k
  have hNo (e : Fin H.edges.length) (h : ∃ tag, Dart.vertex (G := H) (e, tag) = site 0)
      (tag : Bool) : Dart.vertex (G := H) (e, tag) ≠ site (Fin.last (n + 1)) := by
    obtain ⟨t, he⟩ := h
    intro hd
    rw [← hEnd, hu] at he
    rw [← hEnd, hv] at hd
    have heS := ((G.mem_separatorSideEdges u v S (edges e)).mp (index e).property).1
    have hNu (z : ℕ) (hz : z = u) : z ∉ S := hz.symm ▸ hS.1
    have hNv (z : ℕ) (hz : z = v) : z ∉ S := hz.symm ▸ hS.2
    cases t <;> cases tag
    · exact hab (he.symm.trans hd)
    · exact heS.elim (hNu _ he) (hNv _ hd)
    · exact heS.elim (hNv _ hd) (hNu _ he)
    · exact hab (he.symm.trans hd)
  have hU : site 0 ∈ H.vertices := (G.mem_separatorSide_vertices u v S _).mpr
    ⟨RotationSystem.vertex_mem hG a, .inr (.inl rfl)⟩
  have hV : site (Fin.last (n + 1)) ∈ H.vertices := by
    rw [hv, G.mem_separatorSide_vertices]
    exact ⟨RotationSystem.vertex_mem hG b, .inr (.inr rfl)⟩
  have hdraw := hD.exists_even_path_marker heven edges hEnd
    (G.separatorSide_endpoints_declared u v S hG)
    (fun w hw => ((G.mem_separatorSide_vertices u v S w).mp hw).1)
    path heInj site hfull_inj fromSite toSite hU hV hAway (fun i e he => hpathOut i (by
      rw [he]
      exact (index e).property)) hNo
  rw [hu, hv] at hdraw
  obtain ⟨A, hdecl, hvertex, hroute, hsim, hreg, hgerm, hEven⟩ := hdraw
  have hsimpleA : ∀ e, (A.route e).IsSimple :=
    Fin.cases hsim (fun e => hroute e ▸ hsimple (edges e))
  have hret (e : Fin H.edges.length) (tag : Bool) :
      Dart.vertex (G := J) (e.succ, tag) = Dart.vertex (G := G) (edges e, tag) := (hEnd e tag).symm
  have hmark (tag : Bool) :
      Dart.vertex (G := J) (0, tag) = (if tag then b else a).vertex := by
    cases tag <;> rfl
  let liftDart (d : Dart J) : Dart G :=
    Fin.cases (fun tag => if tag then b else a) (fun e tag => (edges e, tag)) d.1 d.2
  have hOut (tag : Bool) (e : Fin H.edges.length) : (liftDart (0, tag)).1 ≠ edges e := by
    cases tag
    · intro he
      apply hca
      rw [show a.1 = edges e from he]
      exact (index e).property
    · intro he
      apply hcb
      rw [show b.1 = edges e from he]
      exact (index e).property
  have hLift : Function.Injective liftDart := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨f, rfl⟩
    · cases x <;> cases y
      · rfl
      · exact (hne (congrArg Prod.fst h)).elim
      · exact (hne (congrArg Prod.fst h.symm)).elim
      · rfl
    · exact (hOut x f (congrArg Prod.fst h)).elim
    · exact (hOut y e (congrArg Prod.fst h.symm)).elim
    · change ((edges e, x) : Dart G) = (edges f, y) at h
      have htag : x = y := congrArg Prod.snd h
      exact Prod.ext (congrArg Fin.succ (edges.injective (congrArg Prod.fst h))) htag
  rw [hu, hv] at hNo
  have hMixed (e : Fin H.edges.length) (x y : Bool)
      (h : Dart.vertex (G := J) (0, x) = Dart.vertex (G := J) (e.succ, y))
      (hr : Dart.vertex (G := J) (0, !x) = Dart.vertex (G := J) (e.succ, !y)) : False := by
    cases x
    · exact hNo e ⟨y, h.symm⟩ (!y) hr.symm
    · exact hNo e ⟨!y, hr.symm⟩ y h.symm
  have hOpp (d f : Dart J) (h : d.vertex = f.vertex)
      (hr : d.reverse.vertex = f.reverse.vertex) : d = f := by
    rcases d with ⟨i, x⟩
    rcases f with ⟨j, y⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨f, rfl⟩
    · cases x <;> cases y
      · rfl
      · exact (hab h).elim
      · exact (hab h.symm).elim
      · rfl
    · exact (hMixed f x y h hr).elim
    · exact (hMixed e y x h.symm hr.symm).elim
    · have h' := (hret e x).symm.trans (h.trans (hret f y))
      have hr' := (hret e (!x)).symm.trans (hr.trans (hret f (!y)))
      exact hLift (congrArg Subtype.val (hopposite _ (a₁ := ⟨(edges e, x), rfl⟩)
        (a₂ := ⟨(edges f, y), h'.symm⟩) hr'))
  let r := A.rotationOfDirections (hreg.directions_injective hsimpleA)
  have hReal : A.Realizes r := A.realizes_rotationOfDirections
    (fun d => (hsimpleA d.1).germ_ne_zero d.2) (hreg.directions_injective hsimpleA)
  refine ⟨hsmall, A, r, ⟨liftDart, hLift⟩, hdecl, hvertex, hroute, hsimpleA, hreg, hEven,
    ?_, fun _ d f he => Subtype.ext (hOpp d.val f.val (d.property.trans f.property.symm) he),
    hReal, fun _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro w hw z hz he
    rw [hvertex] at he
    exact hvertices ((G.mem_separatorSide_vertices u v S w).mp hw).1
      ((G.mem_separatorSide_vertices u v S z).mp hz).1 he
  · rintro ⟨i, tag⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩
    · refine ⟨(hmark tag).symm, ?_⟩
      obtain ⟨c, hc, he⟩ := hgerm tag
      change (↑((A.route 0).germ tag).arg : Real.Angle) =
        ↑(D.germ (if tag then b else a)).arg
      simp only [he, hstart, hfinish, apply_ite D.germ, Complex.real_smul,
        Complex.arg_ofReal_mul hc]
    · refine ⟨(hret e tag).symm, ?_⟩
      change (↑((A.route e.succ).germ tag).arg : Real.Angle) =
        ↑((D.route (edges e)).germ tag).arg
      rw [hroute]
  · intro tag d
    constructor
    · rintro ⟨hd, hdC⟩
      let e := index.symm ⟨d.1, hdC⟩
      have he : edges e = d.1 := congrArg Subtype.val (index.apply_symm_apply _)
      refine ⟨(e.succ, d.2), ?_, ?_, ?_⟩
      · rw [hret, he]
        exact hd
      · exact fun h => Fin.succ_ne_zero e (congrArg Prod.fst h)
      · change (edges e, d.2) = d
        rw [he]
    · rintro ⟨⟨i, t⟩, hv, hne, rfl⟩
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩
      · cases tag <;> cases t
        · exact (hne rfl).elim
        · exact (hab hv.symm).elim
        · exact (hab hv).elim
        · exact (hne rfl).elim
      · exact ⟨(hret e t).symm.trans hv, (index e).property⟩

/-- Construct the smaller drawing for one actual component, using a path through a
different component containing a declared vertex to supply the marker. -/
theorem HasRegularContacts.exists_smaller_separatorComponent {G : Graph} {D : PolygonalDrawing G}
    (hD : D.HasRegularContacts) {marked : ℕ → Prop} (heven : D.EvenCrossings marked)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (hopposite : ∀ w, Function.Injective fun d : {d : Dart G // d.vertex = w} =>
      d.val.reverse.vertex)
    (hconn : (G.toSimpleGraph.induce (↑G.vertices.toFinset : Set ℕ)).IsVertexConnected 2)
    {u : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (C E : ((G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}).ConnectedComponent)
    (hCE : C ≠ E) (hE : ∃ x ∈ E.supp, x.val.val ∈ G.vertices) :
    let S := G.separatorComponentVertices u v C
    let H := G.separatorSide u v.val S
    let J : Graph := ⟨H.vertices, (u, v.val) :: H.edges⟩
    J.edges.length < G.edges.length ∧
    ∃ a b : Dart G, a.vertex = u ∧ b.vertex = v.val ∧
      a.reverse.vertex ∈ Subtype.val '' (Subtype.val '' E.supp) ∧
      b.reverse.vertex ∈ Subtype.val '' (Subtype.val '' E.supp) ∧
      ∃ (A : PolygonalDrawing J) (r : RotationSystem J) (lift : Dart J ↪ Dart G),
        (∀ w ∈ J.incidenceVertices, w ∈ J.vertices) ∧ A.vertex = D.vertex ∧
        (∀ e : Fin H.edges.length, A.route e.succ =
          D.route (G.separatorSideEdgeEquiv u v.val S e).val) ∧
        (∀ e, (A.route e).IsSimple) ∧ A.HasRegularContacts ∧ A.EvenCrossings marked ∧
        Set.InjOn A.vertex {w | w ∈ J.vertices} ∧
        (∀ w, Function.Injective fun d : {d : Dart J // d.vertex = w} => d.val.reverse.vertex) ∧
        A.Realizes r ∧ (∀ tag, lift (0, tag) = if tag then b else a) ∧
        (∀ (e : Fin H.edges.length) tag,
          lift (e.succ, tag) = ((G.separatorSideEdgeEquiv u v.val S e).val, tag)) ∧
        (∀ d, (lift d).vertex = d.vertex ∧ A.direction d = D.direction (lift d)) ∧
        ∀ (tag : Bool) (d : Dart G),
          d.vertex = Dart.vertex (G := J) (0, tag) ∧ d.1 ∈ G.separatorSideEdges u v.val S ↔
            ∃ x : Dart J, x.vertex = Dart.vertex (G := J) (0, tag) ∧
              x ≠ (0, tag) ∧ lift x = d := by
  intro S H J
  obtain ⟨a, b, ha, hb, haE, hbE⟩ := Dart.exists_into_separating_component hconn v hu hv E hE
  let K := (G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}
  let projection : K →g G.toSimpleGraph := ⟨fun w => w.val.val, fun h => h⟩
  let T := projection '' E.supp
  have hTproj : T = Subtype.val '' (Subtype.val '' E.supp) := by
    rw [Set.image_image]
    rfl
  have havoid (F : K.ConnectedComponent) :
      u ∉ Subtype.val '' (Subtype.val '' F.supp) ∧
        v.val ∉ Subtype.val '' (Subtype.val '' F.supp) :=
    ⟨fun ⟨w, _, he⟩ => w.property he, fun ⟨_, ⟨w, _, rfl⟩, he⟩ =>
      w.property (Subtype.ext he)⟩
  have haT : a.reverse.vertex ∈ T := hTproj.symm ▸ haE
  have hbT : b.reverse.vertex ∈ T := hTproj.symm ▸ hbE
  have hT : a.vertex ∉ T ∧ b.vertex ∉ T := by
    rw [ha, hb, hTproj]
    exact havoid E
  have hS : a.vertex ∉ S ∧ b.vertex ∉ S := by
    rw [ha, hb]
    exact ⟨fun h => (havoid C).1 ((mem_separatorComponentVertices v C _).mp h).2,
      fun h => (havoid C).2 ((mem_separatorComponentVertices v C _).mp h).2⟩
  have hdisj : Disjoint (S : Set ℕ) T := by
    apply Set.disjoint_left.mpr
    rintro w hw ⟨q, hq, rfl⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hpq⟩ := ((mem_separatorComponentVertices v C _).mp hw).2
    have h : p = q := Subtype.ext (Subtype.ext hpq)
    exact Set.disjoint_left.mp
      (SimpleGraph.pairwise_disjoint_supp_connectedComponent K hCE) (h ▸ hp) hq
  have hab : a.vertex ≠ b.vertex := by rw [ha, hb]; exact v.property.symm
  have hreach := E.reachable_induce_image projection haT hbT
  have draw := hD.exists_smaller_separatorSide heven hsimple hvertices hG hopposite a b hab S
    hS hT hdisj haT hbT hreach
  rw [ha, hb] at draw
  exact ⟨draw.1, a, b, ha, hb, haE, hbE, draw.2⟩

/-- Read the nonmarker darts of a smaller separator drawing in the original graph.
Changing the smaller rotation away from marked vertices preserves its marked terminal
blocks and its marked interior successors. These are the local agreements needed
when the smaller rotations are joined along their markers. -/
theorem HasRegularContacts.exists_separatorComponent_payload {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G} {marked : ℕ → Prop}
    (hD : D.HasRegularContacts) (hsimple : ∀ e, (D.route e).IsSimple) (hR : D.Realizes r)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices) (heven : D.EvenCrossings marked)
    (hconn : (G.toSimpleGraph.induce (↑G.vertices.toFinset : Set ℕ)).IsVertexConnected 2)
    {u : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (C : ((G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}).ConnectedComponent) :
    let S := G.separatorComponentVertices u v C
    let H := G.separatorSide u v.val S
    let J : Graph := ⟨H.vertices, (u, v.val) :: H.edges⟩
    let edges := G.separatorSideEdges u v.val S
    ∀ {A : PolygonalDrawing J} {s t : RotationSystem J}, A.Realizes s →
      (∀ d, marked d.vertex → t.rotate d = s.rotate d) →
      ∀ lift : Dart J ↪ Dart G,
      (∀ (e : Fin H.edges.length) tag,
        lift (e.succ, tag) = ((G.separatorSideEdgeEquiv u v.val S e).val, tag)) →
      (∀ d, (lift d).vertex = d.vertex ∧ A.direction d = D.direction (lift d)) →
      (∀ (tag : Bool) (d : Dart G),
        d.vertex = Dart.vertex (G := J) (0, tag) ∧ d.1 ∈ edges ↔
          ∃ x : Dart J, x.vertex = Dart.vertex (G := J) (0, tag) ∧
            x ≠ (0, tag) ∧ lift x = d) →
      ∃ payload : {d : Dart J // d.1 ≠ 0} ≃ {d : Dart G // d.1 ∈ edges},
        (∀ d, (payload d).val.vertex = d.val.vertex) ∧
        (∀ d, (payload ⟨d.val.reverse, d.property⟩).val = (payload d).val.reverse) ∧
        (∀ (tag : Bool) (o : Dart G), o.vertex = Dart.vertex (G := J) (0, tag) →
          o.1 ∉ edges → marked o.vertex →
          ((t.sourceTail (0, tag)).filterMap fun d =>
            if h : d.1 ≠ 0 then some (payload ⟨d, h⟩).val else none) =
            (r.sourceTail o).filter (fun d => decide (d.1 ∈ edges))) ∧
        ∀ d : {d : Dart J // d.1 ≠ 0}, marked d.val.vertex →
          d.val.vertex ≠ u → d.val.vertex ≠ v.val →
          ∃ h : (t.rotate d.val).1 ≠ 0,
            (payload ⟨t.rotate d.val, h⟩).val = r.rotate (payload d).val := by
  intro S H J edges A s t hA hrot lift hret hlift hcover
  let index := G.separatorSideEdgeEquiv u v.val S
  have edge_mem (d : Dart J) (hd : d.1 ≠ 0) : (lift d).1 ∈ edges := by
    rcases d with ⟨i, b⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩
    · exact (hd rfl).elim
    · rw [hret]
      exact (index e).property
  let pack (d : {d : Dart J // d.1 ≠ 0}) : {d : Dart G // d.1 ∈ edges} :=
    ⟨lift d.val, edge_mem d.val d.property⟩
  have pack_inj : Function.Injective pack := fun d e h =>
    Subtype.ext (lift.injective (congrArg Subtype.val h))
  have pack_surj : Function.Surjective pack := by
    rintro ⟨⟨i, b⟩, hi⟩
    let e := index.symm ⟨i, hi⟩
    have he : (index e).val = i := congrArg Subtype.val (index.apply_symm_apply _)
    refine ⟨⟨(e.succ, b), Fin.succ_ne_zero e⟩, Subtype.ext ?_⟩
    change lift (e.succ, b) = (i, b)
    rw [hret, he]
  let payload := Equiv.ofBijective pack ⟨pack_inj, pack_surj⟩
  have marker_vertex (tag : Bool) :
      Dart.vertex (G := J) (0, tag) = if tag then v.val else u := by cases tag <;> rfl
  have marker_ne (tag : Bool) : (Dart.vertex (G := J) (0, tag)) ≠
      (Dart.reverse (G := J) (0, tag)).vertex := by
    cases tag
    · exact v.property.symm
    · exact v.property
  have marker_free (d : Dart J) (tag : Bool) (hm : d.vertex = Dart.vertex (G := J) (0, tag))
      (hd : d ≠ (0, tag)) : d.1 ≠ 0 := by
    intro h
    rcases Dart.eq_or_eq_reverse_of_edge_eq (e := ((0, tag) : Dart J)) h with h | h
    · exact hd h
    · exact marker_ne tag (hm.symm.trans (congrArg Dart.vertex h))
  refine ⟨payload, fun d => (hlift d.val).1, ?_, ?_, ?_⟩
  · rintro ⟨⟨i, b⟩, hi⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨e, rfl⟩
    · exact (hi rfl).elim
    · change lift (e.succ, !b) = (lift (e.succ, b)).reverse
      rw [hret, hret]; rfl
  · intro tag o ho hout hmarked
    let m : Dart J := (0, tag)
    have hlocal (d : Dart J) (hd : d.vertex = m.vertex) : s.rotate d = t.rotate d :=
      (hrot d ((hd.trans ho.symm) ▸ hmarked)).symm
    have htail : t.sourceTail m = s.sourceTail m := by
      have h := s.sourceTail_eq_map_of_semiconj t (Function.Embedding.refl _) m hlocal
      change t.sourceTail m = (s.sourceTail m).map id at h
      simpa only [List.map_id] using h
    have hmap : ((t.sourceTail m).filterMap fun d =>
        if h : d.1 ≠ 0 then some (payload ⟨d, h⟩).val else none) =
        (t.sourceTail m).map lift := by
      apply List.filterMap_eq_map_iff_forall_eq_some.mpr
      intro d hd
      obtain ⟨hv, hn⟩ := (t.mem_sourceTail_iff m d).mp hd
      exact dite_eq_left (marker_free d tag hv hn)
    have hz : m.vertex = u ∨ m.vertex = v.val := by
      cases tag
      · exact Or.inl rfl
      · exact Or.inr rfl
    change ((t.sourceTail m).filterMap _) = _
    rw [hmap, htail]
    exact hD.separatorSide_tail_eq hsimple hR hvertices hG heven hconn
      v hu hv C hA lift hlift m o hz (ho ▸ hmarked) ho hout (hcover tag)
  · intro d hm hdu hdv
    have hfiber (e : Dart J) : e.vertex = d.val.vertex ↔
        (lift e).vertex = (lift d.val).vertex := by rw [(hlift e).1, (hlift d.val).1]
    have cover (e : Dart G) (he : e.vertex = (lift d.val).vertex) : e ∈ Set.range lift := by
      have hv := ((G.mem_separatorSideEdges u v.val S _).mp (pack d).property).2 (lift d.val).2
      rw [(hlift d.val).1] at hv
      have hmem : e.vertex ∈ S := ((he.trans (hlift d.val).1).symm ▸ hv.resolve_right
        (fun h => h.elim hdu hdv))
      have he' : e.1 ∈ edges := (mem_separatorSideEdges_component v C hG e.1).mpr (by
        rcases e with ⟨_, _ | _⟩
        · exact Or.inl hmem
        · exact Or.inr hmem)
      obtain ⟨a, ha⟩ := pack_surj ⟨e, he'⟩
      exact ⟨a.val, congrArg Subtype.val ha⟩
    have ha : (t.rotate d.val).1 ≠ 0 := by
      intro h
      have he : t.rotate d.val = (0, (t.rotate d.val).2) := Prod.ext h rfl
      have hv' := (congrArg Dart.vertex he).symm.trans (t.vertex_rotate d.val)
      rw [marker_vertex] at hv'
      by_cases htag : (t.rotate d.val).2 = true
      · rw [ite_eq_left htag] at hv'
        exact hdv hv'.symm
      · rw [ite_eq_right htag] at hv'
        exact hdu hv'.symm
    refine ⟨ha, ?_⟩
    change lift (t.rotate d.val) = r.rotate (lift d.val)
    rw [hrot d.val hm]
    exact hA.rotate_eq_of_embedding hR lift d.val hfiber cover (fun e _ => (hlift e).2.symm)

private structure MarkedSeparatorPiece {G : Graph} (r : RotationSystem G) (marked : ℕ → Prop)
    {u : ℕ} (v : {w : ℕ // w ≠ u}) (edges : Finset (Fin G.edges.length)) where
  graph : Graph
  rotation : RotationSystem graph
  marker : Dart graph
  declared : ∀ w ∈ graph.incidenceVertices, w ∈ graph.vertices
  genus : rotation.NumericalGenusZero
  front : marker.vertex = u
  back : marker.reverse.vertex = v.val
  payload : {d : Dart graph // d.1 ≠ marker.1} ≃ {d : Dart G // d.1 ∈ edges}
  vertex : ∀ d, (payload d).val.vertex = d.val.vertex
  reverse : ∀ d, (payload ⟨d.val.reverse, d.property⟩).val = (payload d).val.reverse
  tail : ∀ (tag : Bool) (o : Dart G), o.vertex = (if tag then v.val else u) →
    o.1 ∉ edges → marked o.vertex →
    (rotation.sourceTail (if tag then marker.reverse else marker)).filterMap
      (fun d => if h : d.1 ≠ marker.1 then some (payload ⟨d, h⟩).val else none) =
      (r.sourceTail o).filter (fun d => decide (d.1 ∈ edges))
  interior : ∀ d, marked d.val.vertex → d.val.vertex ≠ u → d.val.vertex ≠ v.val →
    ∃ h : (rotation.rotate d.val).1 ≠ marker.1,
      (payload ⟨rotation.rotate d.val, h⟩).val = r.rotate (payload d).val

private abbrev separatorBigon (u v : ℕ) : Graph := ⟨[u, v], [(u, v), (u, v)]⟩

private theorem separatorBigon_vertex (u v : ℕ) (d : Dart (separatorBigon u v)) :
    d.vertex = if d.2 then v else u := by
  rcases d with ⟨i, b⟩
  change Fin 2 at i
  fin_cases i <;> cases b <;> rfl

private theorem separatorBigon_declared (u v : ℕ) :
    ∀ w ∈ (separatorBigon u v).incidenceVertices, w ∈ (separatorBigon u v).vertices := by
  intro w h
  change w ∈ [u, v, u, v] at h
  change w ∈ [u, v]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

private theorem exists_direct_separatorPiece {G : Graph} (r : RotationSystem G)
    (marked : ℕ → Prop) {u : ℕ} (v : {w : ℕ // w ≠ u}) (a : Dart G)
    (ha : a.vertex = u) (hb : a.reverse.vertex = v.val) :
    Nonempty (MarkedSeparatorPiece r marked v {a.1}) := by
  let H := separatorBigon u v.val
  let B := separatorBigon 0 1
  let c : RotationCertificate := ⟨[2, 3, 0, 1]⟩
  let rb := c.decode B (by decide)
  let e : Dart B ≃ Dart H := Equiv.refl (Fin 2 × Bool)
  have labels (d f : Dart B) : (e d).vertex = (e f).vertex ↔ d.vertex = f.vertex := by
    rw [separatorBigon_vertex u v.val (e d), separatorBigon_vertex u v.val (e f),
      separatorBigon_vertex 0 1 d, separatorBigon_vertex 0 1 f]
    change (if d.2 then v.val else u) = (if f.2 then v.val else u) ↔
      (if d.2 then 1 else 0) = (if f.2 then 1 else 0)
    cases d.2 <;> cases f.2 <;> simp [v.property, v.property.symm]
  let t := rb.transport e labels
  have hz : t.NumericalGenusZero := rb.numericalGenusZero_transport e labels (fun _ => rfl)
    (separatorBigon_declared 0 1) (separatorBigon_declared u v.val)
    ((RotationCertificate.verifyEuler_eq_true_iff (by decide :
      RotationCertificate.verifyRotation B c = true)).mp (by decide))
  let m : Dart H := (0, false)
  let readPayload (d : {d : Dart H // d.1 ≠ m.1}) : {d : Dart G // d.1 ∈ ({a.1} : Finset _)} :=
    ⟨if d.val.2 then a.reverse else a, by split <;> exact Finset.mem_singleton_self _⟩
  have kept (d : {d : Dart H // d.1 ≠ m.1}) : d.val.1 = 1 := by
    apply Fin.ext
    have hlt : d.val.1.val < 2 := d.val.1.isLt
    have hn : d.val.1.val ≠ 0 := fun h => d.property (Fin.ext h)
    change d.val.1.val = 1
    omega
  have ane : a ≠ a.reverse := fun h => v.property (hb.symm.trans
    ((congrArg Dart.vertex h).symm.trans ha))
  have tinj : Function.Injective readPayload := by
    intro d f he
    apply Subtype.ext
    refine Prod.ext ((kept d).trans (kept f).symm) ?_
    have hh := congrArg Subtype.val he
    change (if d.val.2 then a.reverse else a) = (if f.val.2 then a.reverse else a) at hh
    cases hd : d.val.2 <;> cases hf : f.val.2 <;>
      simp [hd, hf, ane, Ne.symm ane] at hh ⊢
  have tsurj : Function.Surjective readPayload := by
    rintro ⟨d, hd⟩
    rcases Dart.eq_or_eq_reverse_of_edge_eq (Finset.mem_singleton.mp hd) with h | h
    · exact ⟨⟨(1, false), by change (1 : Fin 2) ≠ 0; decide⟩, Subtype.ext h.symm⟩
    · exact ⟨⟨(1, true), by change (1 : Fin 2) ≠ 0; decide⟩, Subtype.ext h.symm⟩
  let payload := Equiv.ofBijective readPayload ⟨tinj, tsurj⟩
  refine ⟨⟨H, t, m, separatorBigon_declared u v.val, hz, rfl, rfl, payload, ?_, ?_, ?_, ?_⟩⟩
  · intro d
    change (readPayload d).val.vertex = d.val.vertex
    rw [separatorBigon_vertex]
    change (if d.val.2 then a.reverse else a).vertex = _
    cases hd : d.val.2
    · exact ha
    · exact hb
  · intro d
    change (if !d.val.2 then a.reverse else a) =
      Dart.reverse (if d.val.2 then a.reverse else a)
    cases d.val.2
    · rfl
    · exact (Dart.reverse_reverse a).symm
  · intro tag o ho hout _
    let root : Dart H := if tag then m.reverse else m
    let d : Dart H := (1, tag)
    have hr : root = (0, tag) := by cases tag <;> rfl
    have htail : t.sourceTail root = [d] := by
      have hmem (x : Dart H) : x ∈ t.sourceTail root ↔ x = d := by
        rw [t.mem_sourceTail_iff, hr, separatorBigon_vertex, separatorBigon_vertex]
        constructor
        · rintro ⟨hv, hn⟩
          have htag : x.2 = tag := by
            cases hx : x.2 <;> cases tag <;> simp [hx, v.property, v.property.symm] at hv ⊢
          have hi : x.1 ≠ 0 := fun h => hn (Prod.ext h htag)
          exact Prod.ext (kept ⟨x, hi⟩) htag
        · rintro rfl
          exact ⟨rfl, fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h)⟩
      have hn := (t.formPerm_map_sourceTail (separatorBigon_declared u v.val)
        root id (by intro _ _ _ _ h; exact h)).1
      rw [List.map_id, List.nodup_cons] at hn
      apply List.perm_singleton.mp
      exact (List.perm_ext_iff_of_nodup hn.2 (by simp)).mpr
        (fun x => (hmem x).trans List.mem_singleton.symm)
    let old : Dart G := if tag then a.reverse else a
    have old_edge : old.1 ∈ ({a.1} : Finset (Fin G.edges.length)) := by
      cases tag
      · exact Finset.mem_singleton_self _
      · exact Finset.mem_singleton_self _
    have old_vertex : old.vertex = o.vertex := by
      cases tag
      · exact ha.trans ho.symm
      · exact hb.trans ho.symm
    have hfilter (x : Dart G) :
        x ∈ (r.sourceTail o).filter (fun d => decide (d.1 ∈ ({a.1} : Finset _))) ↔ x = old := by
      rw [List.mem_filter, r.mem_sourceTail_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨hv, _⟩, he⟩
        rcases Dart.eq_or_eq_reverse_of_edge_eq (Finset.mem_singleton.mp he) with h | h
        · cases tag
          · exact h
          · exact (v.property (ho.symm.trans (hv.symm.trans
              ((congrArg Dart.vertex h).trans ha)))).elim
        · cases tag
          · exact (v.property ((hb.symm.trans (congrArg Dart.vertex h).symm).trans
              (hv.trans ho))).elim
          · exact h
      · rintro rfl
        exact ⟨⟨old_vertex, fun h => hout (h ▸ old_edge)⟩, old_edge⟩
    have hn := (r.sourceTailEquiv o).symm.injective
    have nodup : (r.sourceTail o).Nodup := by
      apply List.nodup_ofFn.mpr
      exact fun _ _ h => hn (Subtype.ext h)
    have hs : (r.sourceTail o).filter (fun d => decide (d.1 ∈ ({a.1} : Finset _))) = [old] :=
      List.perm_singleton.mp ((List.perm_ext_iff_of_nodup (nodup.filter _) (by simp)).mpr
        (fun x => (hfilter x).trans List.mem_singleton.symm))
    change (t.sourceTail root).filterMap _ = _
    rw [htail, hs]
    have hd : d.1 ≠ m.1 := by change (1 : Fin 2) ≠ 0; decide
    simp only [List.filterMap_cons, dite_eq_left hd, List.filterMap_nil]
    rfl
  · intro d _ hu hv
    rw [separatorBigon_vertex] at hu hv
    cases hd : d.val.2
    · rw [hd] at hu
      exact (hu rfl).elim
    · rw [hd] at hv
      exact (hv rfl).elim

/-- The two-vertex separator step for an even-crossing drawing. Two distinct declared
components after deletion supply exterior paths for all component markers. Applying
the smaller-drawing induction premise and joining the resulting pieces gives a
genus-zero rotation on the original graph with every marked successor preserved. -/
theorem HasRegularContacts.exists_numericalGenusZero_of_separatingPair {G : Graph}
    {D : PolygonalDrawing G} (hD : D.HasRegularContacts) {r : RotationSystem G}
    (hR : D.Realizes r) (hsimple : ∀ i, (D.route i).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ w ∈ G.incidenceVertices, w ∈ G.vertices)
    (hopposite : ∀ w, Function.Injective fun d : {d : Dart G // d.vertex = w} =>
      d.val.reverse.vertex)
    {marked : ℕ → Prop} (heven : D.EvenCrossings marked)
    (hconn : (G.toSimpleGraph.induce (↑G.vertices.toFinset : Set ℕ)).IsVertexConnected 2)
    {u : ℕ} (v : {w : ℕ // w ≠ u}) (hu : u ∈ G.vertices) (hv : v.val ∈ G.vertices)
    (C E : ((G.toSimpleGraph.induce {w | w ≠ u}).induce {w | w ≠ v}).ConnectedComponent)
    (hCE : C ≠ E) (hC : ∃ x ∈ C.supp, x.val.val ∈ G.vertices)
    (hE : ∃ x ∈ E.supp, x.val.val ∈ G.vertices)
    (ih : ∀ {H : Graph}, H.edges.length < G.edges.length →
      ∀ {A : PolygonalDrawing H} {s : RotationSystem H} {m : ℕ → Prop},
        A.HasRegularContacts → A.Realizes s → (∀ i, (A.route i).IsSimple) →
        Set.InjOn A.vertex {w | w ∈ H.vertices} →
        (∀ w ∈ H.incidenceVertices, w ∈ H.vertices) →
        (∀ w, Function.Injective fun d : {d : Dart H // d.vertex = w} => d.val.reverse.vertex) →
        A.EvenCrossings m → ∃ t : RotationSystem H, t.NumericalGenusZero ∧
          ∀ d, m d.vertex → t.rotate d = s.rotate d) :
    ∃ t : RotationSystem G, t.NumericalGenusZero ∧
      ∀ d, marked d.vertex → t.rotate d = r.rotate d := by
  classical
  let I := ↥(G.separatorPieces u v)
  let edges (i : I) := G.separatorPieceEdges u v i.val
  let root : I := ⟨.inl C, (G.mem_separatorPieces_component u v C).mpr hC⟩
  let other : I := ⟨.inl E, (G.mem_separatorPieces_component u v E).mpr hE⟩
  have hother : other ≠ root := fun h => hCE ((Sum.inl.inj (congrArg Subtype.val h)).symm)
  have localPiece (i : I) : Nonempty (MarkedSeparatorPiece r marked v (edges i)) := by
    rcases i with ⟨F | j, hi⟩
    · obtain ⟨T, hFT, hT⟩ : ∃ T, F ≠ T ∧ ∃ x ∈ T.supp, x.val.val ∈ G.vertices := by
        by_cases h : F = C
        · exact ⟨E, fun he => hCE (h.symm.trans he), hE⟩
        · exact ⟨C, h, hC⟩
      obtain ⟨hsmall, _, _, _, _, _, _, A, s, lift, hdecl, _, _, hS, hreg,
        hpar, hverts, hopp, hA, _, hret, hlift, hcover⟩ :=
        hD.exists_smaller_separatorComponent heven hsimple hvertices hG hopposite hconn
          v hu hv F T hFT hT
      obtain ⟨t, ht, hmark⟩ := ih hsmall hreg hA hS hverts hdecl hopp hpar
      obtain ⟨p, hvertex, hrev, htail, hint⟩ :=
        hD.exists_separatorComponent_payload hsimple hR hvertices hG heven hconn
          v hu hv F hA hmark lift hret hlift hcover
      refine ⟨⟨_, t, (0, false), hdecl, ht, rfl, rfl, p, hvertex, hrev, ?_, hint⟩⟩
      intro tag o ho hout hm
      cases tag
      · exact htail false o ho hout hm
      · exact htail true o ho hout hm
    · obtain ⟨a, b, ha, hb, haMem, _, hrev⟩ :=
        exists_darts_separatorPiece v hG hconn hD.reverse_vertex_ne hu hv (.inr j) hi
      change b = a.reverse at hrev
      subst b
      change a.1 ∈ ({j} : Finset (Fin G.edges.length)) at haMem
      change Nonempty (MarkedSeparatorPiece r marked v {j})
      rw [← Finset.mem_singleton.mp haMem]
      exact exists_direct_separatorPiece r marked v a ha hb
  let piece (i : I) := Classical.choice (localPiece i)
  obtain ⟨a, b, order, ports, hn, hm, forward, backward⟩ :=
    hD.exists_separatorPiece_order hsimple hR hvertices hG heven hconn v hu hv root
  have notMem (i j : I) (hne : i ≠ j) {d : Dart G} (hd : d.1 ∈ edges i) :
      d.1 ∉ edges j := fun hm =>
    Finset.disjoint_left.mp (disjoint_separatorPieceEdges v hG i.property j.property
      (fun h => hne (Subtype.ext h))) hd hm
  have nodup : (root :: order).Nodup := List.nodup_cons.mpr ⟨fun h => (hm root).mp h rfl, hn⟩
  have all (i : I) : i ∈ root :: order :=
    List.mem_cons.mpr ((eq_or_ne i root).imp id (hm i).mpr)
  let read (i : I) (d : Dart (piece i).graph) : Option (Dart G) :=
    if h : d.1 ≠ (piece i).marker.1 then some ((piece i).payload ⟨d, h⟩).val else none
  let frontPiece (i : I) := ((piece i).rotation.sourceTail (piece i).marker).filterMap (read i)
  let backPiece (i : I) :=
    ((piece i).rotation.sourceTail (piece i).marker.reverse).filterMap (read i)
  obtain ⟨t, ht, hfront, hback, hinterior⟩ :=
    RotationSystem.exists_numericalGenusZero_glueSeparatorPieces v hG
      (fun i => (piece i).graph) (fun i => (piece i).rotation) (fun i => (piece i).marker)
      (fun i => (piece i).declared) (fun i => (piece i).genus)
      (fun i => ⟨(piece i).front, (piece i).back⟩) (fun i => (piece i).payload)
      (fun i => (piece i).vertex) (fun i => (piece i).reverse) root order nodup all
  let block (o : Dart G) (i : I) := (r.sourceTail o).filter fun d => decide (d.1 ∈ edges i)
  have hF (i : I) (o : Dart G) (ho : o.vertex = u) (hout : o.1 ∉ edges i) (h : marked u) :
      frontPiece i = block o i := (piece i).tail false o ho hout (ho.symm ▸ h)
  have hB (i : I) (o : Dart G) (ho : o.vertex = v.val) (hout : o.1 ∉ edges i) (h : marked v.val) :
      backPiece i = block o i := (piece i).tail true o ho hout (ho.symm ▸ h)
  have otherF : (a other).1 ∉ edges root := notMem other root hother (ports other).2.2.1
  have otherB : (b other).1 ∉ edges root := notMem other root hother (ports other).2.2.2
  refine ⟨t, ht, fun d hd => ?_⟩
  by_cases hdu : d.vertex = u
  · have hmarked := hdu ▸ hd
    have htail : order.flatMap frontPiece = order.flatMap (block (a root)) := by
      apply List.flatMap_congr
      intro i hi
      exact hF i (a root) (ports root).1
        (notMem root i ((hm i).mp hi).symm (ports root).2.2.1) hmarked
    have h := hfront d hdu
    change ((root :: order).flatMap frontPiece).formPerm d = _ at h
    rw [List.flatMap_cons, hF root (a other) (ports other).1 otherF hmarked, htail] at h
    exact h.symm.trans ((forward hmarked (a other) (ports other).1 otherF).2 d hdu)
  by_cases hdv : d.vertex = v.val
  · have hmarked := hdv ▸ hd
    have htail : order.reverse.flatMap backPiece = order.reverse.flatMap (block (b root)) := by
      apply List.flatMap_congr
      intro i hi
      exact hB i (b root) (ports root).2.1
        (notMem root i ((hm i).mp (List.mem_reverse.mp hi)).symm (ports root).2.2.2) hmarked
    have h := hback d hdv
    change ((root :: order).reverse.flatMap backPiece).formPerm d = _ at h
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton,
      hB root (b other) (ports other).2.1 otherB hmarked, htail] at h
    exact h.symm.trans ((backward hmarked (b other) (ports other).2.1 otherB).2 d hdv)
  · obtain ⟨p, ⟨hp, hpd⟩, _⟩ := existsUnique_separatorPiece_of_edge v hG d.1
    let i : I := ⟨p, hp⟩
    let x := (piece i).payload.symm ⟨d, hpd⟩
    have hx : ((piece i).payload x).val = d :=
      congrArg Subtype.val ((piece i).payload.apply_symm_apply _)
    have hvertex : d.vertex = x.val.vertex := by
      rw [← hx]
      exact (piece i).vertex x
    obtain ⟨_, h₁⟩ := hinterior i x (hvertex.symm.trans_ne hdu) (hvertex.symm.trans_ne hdv)
    obtain ⟨_, h₂⟩ := (piece i).interior x (hvertex ▸ hd)
      (hvertex.symm.trans_ne hdu) (hvertex.symm.trans_ne hdv)
    rw [hx] at h₁ h₂
    exact h₁.trans h₂

end Cslib.Complexity.Graph.PolygonalDrawing
