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

end Cslib.Complexity.Graph.PolygonalDrawing
