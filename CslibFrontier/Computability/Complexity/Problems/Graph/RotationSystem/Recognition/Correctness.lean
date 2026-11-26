/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.RecoveryInvariants
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.HananiTutte
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.EmbeddingNecessity
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceMovePerturbation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.SplitFeasibility
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.SubdivisionContraction
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CertificateLookup
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import Mathlib.Data.List.GetD

/-!
# Correctness of the fixed-rotation query

Accepted parity equations yield a regular independently even drawing of the indexed
subdivision. Hanani–Tutte preserves the rotation at every prescribed center. Contracting the
subdivision gives a genus-zero rotation satisfying the original complete clockwise orders.
The query criterion also proves that the finite recovery scan completes every feasible
input and that its assembled certificate passes both executable guards.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open PolygonalDrawing

private theorem reference_next {I : FixedRotationInput} (hI : Valid I)
    {D : PolygonalDrawing (subdivisionGraph I)} {r : RotationSystem (subdivisionGraph I)}
    (hr : D.Realizes r) (hdir : ∀ d, D.direction d = (referenceDrawing I).direction d)
    {v : ℕ} {word : List ℕ} (hw : I.orders.getD v none = some word)
    (i : ℕ) (hi : i < word.length) (a : Dart I.graph) (ha : a.index = word.getD i 0) :
    ∃ b : Dart I.graph, b.index = nextInWord word i ∧
      r.rotate (subdivisionDart I a) = subdivisionDart I b := by
  classical
  let j := if i + 1 < word.length then i + 1 else 0
  have hj : j < word.length := by dsimp only [j]; split <;> omega
  have hbmem : word[j] ∈ word := List.getElem_mem hj
  have hbound := (mem_fiber.mp ((hI.2.2.2 v word hw).2 _ |>.mp hbmem)).1
  let b : Dart I.graph := (Dart.indexEquiv I.graph).symm ⟨word[j], hbound⟩
  have hb : b.index = word[j] :=
    congrArg Fin.val ((Dart.indexEquiv I.graph).apply_symm_apply ⟨word[j], hbound⟩)
  have ham : a.index ∈ word := by rw [ha, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hbm : b.index ∈ word := hb.symm ▸ hbmem
  have hav := fixedWord_dart_vertex hI hw ham
  have hdecl : ∀ w ∈ I.graph.incidenceVertices, w ∈ I.graph.vertices :=
    fun w hw => hI.1 ▸ List.mem_range.mpr (hI.2.1 w hw)
  have hvlt : v < I.graph.vertices.length := by
    rw [← hav]
    exact List.mem_range.mp (hI.1 ▸ RotationSystem.vertex_mem hdecl a)
  let J := subdivisionDart I
  let lift := subdivisionDartEquiv I v hvlt
  have center (d : Dart I.graph) (hd : d.index ∈ word) : (J d).vertex = v :=
    (subdivisionDart_endpoints I d).1.trans (fixedWord_dart_vertex hI hw hd)
  have same (d e : Dart I.graph) (hd : d.index ∈ word) (he : e.index ∈ word) :
      (J d).vertex = (J e).vertex := (center d hd).trans (center e he).symm
  have inj (d e : Dart I.graph) (hd : d.index ∈ word) (he : e.index ∈ word)
      (h : J d = J e) : d = e := by
    have h' : lift ⟨d, fixedWord_dart_vertex hI hw hd⟩ =
        lift ⟨e, fixedWord_dart_vertex hI hw he⟩ := by
      apply Subtype.ext
      simpa only [lift, subdivisionDartEquiv_apply_val] using h
    exact congrArg Subtype.val (lift.injective h')
  let c := (lift.symm ⟨r.rotate (J a), (r.vertex_rotate _).trans (center a ham)⟩).val
  have hc : J c = r.rotate (J a) := subdivisionDart_subdivisionDartEquiv_symm I v hvlt _
  have hcv : c.vertex = v :=
    (lift.symm ⟨r.rotate (J a), (r.vertex_rotate _).trans (center a ham)⟩).property
  have hcm : c.index ∈ word :=
    ((hI.2.2.2 v word hw).2 _).mpr (hcv ▸ index_mem_fiber c)
  have idxA : word.idxOf a.index = i := by
    rw [ha, List.getD_eq_getElem _ _ hi, (hI.2.2.2 v word hw).1.idxOf_getElem _ hi]
  have idxB : word.idxOf b.index = j := hb ▸ (hI.2.2.2 v word hw).1.idxOf_getElem _ hj
  have idxC := List.idxOf_lt_length_of_mem hcm
  refine ⟨b, hb.trans (List.getD_eq_getElem _ _ hj).symm, ?_⟩
  by_cases heq : c = b
  · exact hc.symm.trans (congrArg J heq)
  have idxCB : word.idxOf c.index ≠ word.idxOf b.index := by
    intro h
    exact heq ((Dart.indexEquiv I.graph).injective (Fin.ext ((List.idxOf_inj hcm).mp h)))
  have hab : a ≠ b := by
    intro h
    rw [h, idxB] at idxA
    dsimp only [j] at idxA
    split at idxA <;> omega
  have hca : c ≠ a := by
    intro h
    have hfix : r.rotate (J a) = J a := hc.symm.trans (congrArg J h)
    have hf := r.pow_rotationDistance (J a) (J b) (same a b ham hbm)
    rw [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hfix] at hf
    exact hab (inj a b ham hbm hf)
  have hdist : r.rotationDistance (J a) (J c) = 1 := by
    rw [hc, r.rotationDistance_rotate_of_ne _ _ rfl (fun h => hca (inj c a hcm ham (hc.trans h))),
      r.rotationDistance_self, zero_add]
  have hpos := r.rotationDistance_pos_of_ne (J a) (J b) (same a b ham hbm)
    (fun h => hab (inj a b ham hbm h.symm))
  have hne := (r.rotationDistance_eq_iff_eq (J a) (J c) (J b)
    (same a c ham hcm) (same a b ham hbm)).not.mpr (fun h => heq (inj c b hcm hbm h))
  have hint : J c ∈ r.rotationInterval (J a) (J b) := by
    apply (r.mem_rotationInterval_iff_lt_distance (J a) (J c) (J b)
      (same a c ham hcm) (same a b ham hbm)
      (fun h => hca (inj a c ham hcm h).symm)
      (fun h => heq (inj c b hcm hbm h)) (fun h => hab (inj a b ham hbm h))).mpr
    omega
  have hang := (hr.clockwise (J a) (J c) (J b) (same a c ham hcm) (same c b hcm hbm)
    (fun h => hca (inj a c ham hcm h).symm) (fun h => heq (inj c b hcm hbm h))
    (fun h => hab (inj a b ham hbm h))).mpr hint
  simp only [hdir] at hang
  have hord := (referenceDrawing_fixedWord_clockwise_iff hI hw ham hcm hbm
    (Ne.symm hca) heq hab).mp hang
  rw [idxA, idxB] at hord
  dsimp only [j] at hord
  split at hord <;> omega

/-- The native parity query accepts precisely the valid listed graphs admitting a genus-zero
rotation with every prescribed indexed word. Subdividing each indexed occurrence twice
allows the input to include loops, parallel edges and isolated vertices. -/
theorem query_eq_true_iff_feasible (I : FixedRotationInput) :
    query I = true ↔ Valid I ∧ Feasible I := by
  constructor
  · intro hquery
    have hI := ((query_eq_true_iff I).mp hquery).1
    refine ⟨hI, ?_⟩
    obtain ⟨D, r, hV, _, hdir, hreg, hsimple, hR, heven⟩ :=
      exists_independently_even_reference_drawing hquery
    have hopp (v : ℕ) : Function.Injective fun d : {d : Dart (subdivisionGraph I) //
        d.vertex = v} => d.val.reverse.vertex := by
      intro d f he
      have hv : d.val.vertex = f.val.vertex := d.property.trans f.property.symm
      change d.val.reverse.vertex = f.val.reverse.vertex at he
      have hi := subdivisionGraph_edge_injective hI (a₁ := d.val.1) (a₂ := f.val.1)
        ((Dart.sym2_vertex_reverse d.val).symm.trans (by rw [hv, he, Dart.sym2_vertex_reverse]))
      rcases Dart.eq_or_eq_reverse_of_edge_eq hi with h | h
      · exact Subtype.ext h
      · exact (hreg.reverse_vertex_ne f.val ((congrArg Dart.vertex h).symm.trans hv)).elim
    obtain ⟨E, s, hE, hS, hagree⟩ := hreg.exists_embedding_of_evenCrossings hR hsimple
      (hV.symm ▸ referenceDrawing_vertices_injective hI) (subdivisionGraph_endpoints_declared hI)
      hopp heven
    obtain ⟨F, hF, _, _, hgerm⟩ := exists_contracted_subdivision_embedding hI hE
    have hdecl : ∀ w ∈ I.graph.incidenceVertices, w ∈ I.graph.vertices :=
      fun w hw => hI.1 ▸ List.mem_range.mpr (hI.2.1 w hw)
    let J : Dart I.graph ↪ Dart (subdivisionGraph I) :=
      ⟨subdivisionDart I, by
        intro a b he
        apply Prod.ext
        · simpa only [subdivisionEdgeIndex_subdivisionDart] using
            (congrArg (fun d => (subdivisionEdgeIndex I d.1).original) he)
        · exact congrArg (fun d : Dart (subdivisionGraph I) => d.2) he⟩
    have center (d : Dart I.graph) : (J d).vertex = d.vertex := (subdivisionDart_endpoints I d).1
    have transfer (a : Dart I.graph) : J (hF.rotation.rotate a) = s.rotate (J a) := by
      apply hF.realizes_rotation.rotate_eq_of_embedding hS J a
      · intro d
        rw [center, center]
      · intro d hd
        have ha : a.vertex < I.graph.vertices.length :=
          List.mem_range.mp (hI.1 ▸ RotationSystem.vertex_mem hdecl a)
        have hda : d.vertex = a.vertex := hd.trans (center a)
        exact ⟨(subdivisionDartEquiv I a.vertex ha).symm ⟨d, hda⟩ |>.val,
          subdivisionDart_subdivisionDartEquiv_symm I _ ha _⟩
      · intro d _
        exact congrArg (fun z : ℂ => (z.arg : Real.Angle)) (hgerm d).symm
    refine ⟨hF.rotation, hF.numericalGenusZero hdecl hF.realizes_rotation, ?_⟩
    intro v word hw i hi a ha
    obtain ⟨b, hb, hnext⟩ := reference_next hI hR hdir hw i hi a ha
    have ha' : a.index ∈ word := ha.symm ▸ List.getD_eq_getElem _ 0 hi ▸ List.getElem_mem hi
    have hmark : (I.orders.getD (J a).vertex none).isSome = true := by
      rw [center, fixedWord_dart_vertex hI hw ha', hw]
      rfl
    have hrot := (transfer a).trans ((hagree _ hmark).trans hnext)
    exact (congrArg Dart.index (J.injective hrot)).trans hb
  · rintro ⟨hI, r, hr, hfixed⟩
    have hdecl : ∀ w ∈ I.graph.incidenceVertices, w ∈ I.graph.vertices :=
      fun w hw => hI.1 ▸ List.mem_range.mpr (hI.2.1 w hw)
    obtain ⟨D, hD, hR⟩ := r.exists_polygonalDrawing hdecl hr
    exact query_eq_true_of_rotation_embedding hI hD hR hfixed

/-- At a free vertex, a nonempty extendible prefix with darts still available admits a
successful native append query. The candidate selected by the scan again extends to a
genus-zero rotation satisfying all previously prescribed vertex orders. -/
theorem nextCandidate_exists_of_consecutive {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} (hv : v < I.graph.vertices.length) (hfree : I.orders.getD v none = none)
    {block : List ℕ} (hne : block ≠ []) (hnd : block.Nodup)
    (hb : ∀ d ∈ block, d ∈ fiber I.graph v) (hremaining : ∃ d, d ∈ remaining I v block)
    (h : ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧ Realizes I r ∧ Consecutive r block) :
    ∃ d, nextCandidate I v block = some d ∧ d ∈ remaining I v block ∧
      ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧
        Realizes I r ∧ Consecutive r (block ++ [d]) := by
  obtain ⟨r, hr, hR, hcon⟩ := h
  obtain ⟨e, he⟩ := hremaining
  obtain ⟨d, hd, hnew, hc⟩ := hcon.exists_append hne hnd hb ⟨e, mem_remaining.mp he⟩
  have append_mem {a : ℕ} (ha : a ∈ remaining I v block) :
      ∀ q ∈ block ++ [a], q ∈ fiber I.graph v := by
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact hb q hq
    · exact (List.mem_singleton.mp hq).symm ▸ (mem_remaining.mp ha).1
  have append_nodup {a : ℕ} (ha : a ∈ remaining I v block) : (block ++ [a]).Nodup := by
    simpa using hnd.concat (mem_remaining.mp ha).2
  have append_nonempty (a : ℕ) : block ++ [a] ≠ [] := by simp
  have hmem : d ∈ remaining I v block := mem_remaining.mpr ⟨hd, hnew⟩
  have hquery : query (split I v (block ++ [d])) = true :=
    (query_eq_true_iff_feasible _).mpr
      ⟨valid_split hI hv hfree (append_nodup hmem) (append_mem hmem),
        (feasible_split_iff hI hv hfree (append_nonempty d) (append_nodup hmem)
          (append_mem hmem)).mpr ⟨r, hr, hR, hc⟩⟩
  cases ha : nextCandidate I v block with
  | none => exact (List.find?_eq_none.mp ha d hmem hquery).elim
  | some a =>
    obtain ⟨haMem, haQuery⟩ := nextCandidate_some ha
    exact ⟨a, rfl, haMem,
      (feasible_split_iff hI hv hfree (append_nonempty a) (append_nodup haMem)
        (append_mem haMem)).mp ((query_eq_true_iff_feasible _).mp haQuery).2⟩

/-- Recovery at a free vertex of a valid feasible input completes a consecutive word
in a genus-zero rotation satisfying the old prescribed orders. -/
theorem recoverWord_exists_of_feasible {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} (hv : v < I.graph.vertices.length) (hfree : I.orders.getD v none = none)
    (hf : Feasible I) :
    ∃ word, recoverWord I v = some word ∧
      ∃ r : RotationSystem I.graph, r.NumericalGenusZero ∧ Realizes I r ∧ Consecutive r word := by
  let darts := fiber I.graph v
  obtain ⟨r, hr, hreal⟩ := hf
  by_cases he : darts = []
  · refine ⟨[], ?_, r, hr, hreal, ?_⟩
    · simp [recoverWord, show fiber I.graph v = [] from he]
    · intro i hi
      simp at hi
  let initial := [darts.headD 0]
  have hhead : darts.headD 0 ∈ darts := by
    cases hd : darts with
    | nil => exact (he hd).elim
    | cons a as => simp
  have hiter (k : ℕ) (hk : k ≤ darts.length - 1) :
      ∃ word, (advance I v)^[k] (some initial) = some word ∧
        word.Nodup ∧ word.length = k + 1 ∧ (∀ d ∈ word, d ∈ darts) ∧
        ∃ t : RotationSystem I.graph, t.NumericalGenusZero ∧ Realizes I t ∧ Consecutive t word := by
    induction k with
    | zero =>
      exact ⟨initial, rfl, by simp [initial], rfl, by simpa [initial] using hhead,
        r, hr, hreal, consecutive_singleton r _⟩
    | succ k ih =>
      obtain ⟨word, hw, hn, hl, hm, ht⟩ := ih (by omega)
      have hne : word ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hremain : ∃ d, d ∈ remaining I v word := by
        by_contra! h
        have hsub : darts ⊆ word := by
          intro d hd
          by_contra hnmem
          exact h d (mem_remaining.mpr ⟨hd, hnmem⟩)
        have hle := (nodup_fiber I.graph v).length_le_of_subset hsub
        change darts.length ≤ word.length at hle
        omega
      obtain ⟨d, hd, hdmem, hs⟩ :=
        nextCandidate_exists_of_consecutive hI hv hfree hne hn hm hremain ht
      have hstep : advance I v (some word) = some (word ++ [d]) := by
        simp [advance, List.ne_nil_of_mem hdmem, hd]
      obtain ⟨hn', hm', _, _⟩ := advance_invariant hstep hn hm
      refine ⟨word ++ [d], ?_, hn', ?_, hm', hs⟩
      · rw [Function.iterate_succ_apply', hw, hstep]
      · simp [hl]
  obtain ⟨word, hw, _, _, _, hs⟩ := hiter (darts.length - 1) le_rfl
  exact ⟨word, by
    simpa only [recoverWord, darts, List.isEmpty_eq_false_iff.mpr he, Bool.false_eq_true,
      ite_false, initial] using hw, hs⟩

private theorem getD_prescribe_self {I : FixedRotationInput} {v : ℕ} (hv : v < I.orders.length)
    (word : List ℕ) : (prescribe I v word).orders.getD v none = some word := by
  rw [List.getD_eq_getElem _ _ (by simpa only [length_prescribe_orders] using hv)]
  simp [prescribe]

private theorem completeVertex_exists {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} (hv : v < I.graph.vertices.length) (hf : Feasible I) :
    ∃ J, completeVertex (some I) v = some J ∧ Valid J ∧ Feasible J ∧
      (J.orders.getD v none).isSome = true := by
  cases horder : I.orders.getD v none with
  | some word =>
    refine ⟨I, ?_, hI, hf, by rw [horder]; rfl⟩
    rw [completeVertex, Option.elim_some, horder]
    rfl
  | none =>
    obtain ⟨word, hw, r, hg, hr, hc⟩ := recoverWord_exists_of_feasible hI hv horder hf
    obtain ⟨hnd, hword⟩ := recoverWord_enumerates hw
    have hwidth : v < I.orders.length := by rwa [hI.2.2.1]
    have hself := getD_prescribe_self hwidth word
    refine ⟨prescribe I v word, ?_,
      ⟨hI.1, hI.2.1, (length_prescribe_orders ..).trans hI.2.2.1, ?_⟩,
      ⟨r, hg, ?_⟩, by rw [hself]; rfl⟩
    · rw [completeVertex, Option.elim_some, horder]
      change (recoverWord I v).elim none (fun word => some (prescribe I v word)) = _
      rw [hw]
      rfl
    · intro u w hu
      by_cases huv : u = v
      · subst u
        rw [hself] at hu
        obtain rfl := Option.some.inj hu
        exact ⟨hnd, hword⟩
      · rw [getD_prescribe_other _ _ _ _ huv] at hu
        exact hI.2.2.2 u w hu
    · intro u w hu i hi d hd
      by_cases huv : u = v
      · subst u
        rw [hself] at hu
        obtain rfl := Option.some.inj hu
        exact hc.index_rotate_eq_nextInWord hnd hword i hi d hd
      · rw [getD_prescribe_other _ _ _ _ huv] at hu
        exact hr u w hu i hi d hd

/-- Recovery on a valid feasible graph fills every order without losing validity, feasibility
or any previously prescribed word. -/
theorem recoverOrders_exists_of_feasible {I : FixedRotationInput} (hI : Valid I)
    (hf : Feasible I) :
    ∃ J, recoverOrders I = some J ∧ J.graph = I.graph ∧ Valid J ∧ Feasible J ∧
      PreservesOrders I J ∧
      ∀ v < J.graph.vertices.length, (J.orders.getD v none).isSome = true := by
  have loop (vertices : List ℕ) (hvertices : ∀ v ∈ vertices, v < I.graph.vertices.length) :
      ∃ J, vertices.foldl completeVertex (some I) = some J ∧ J.graph = I.graph ∧
        Valid J ∧ Feasible J ∧ PreservesOrders I J ∧
        ∀ v ∈ vertices, (J.orders.getD v none).isSome = true := by
    induction vertices using List.reverseRecOn with
    | nil => exact ⟨I, rfl, rfl, hI, hf, fun _ _ h => h, by simp⟩
    | append_singleton vertices v ih =>
      obtain ⟨J, hj, hg, hjv, hjf, hp, hfilled⟩ :=
        ih fun u hu => hvertices u (List.mem_append_left _ hu)
      have hv : v < J.graph.vertices.length :=
        hg.symm ▸ hvertices v (List.mem_append_right _ (List.mem_singleton_self v))
      obtain ⟨K, hk, hkv, hkf, hvfilled⟩ := completeVertex_exists hjv hv hjf
      have hkg := (completeVertex_some hk).1
      have hpres := completeVertex_preserves hk
      refine ⟨K, by simp only [List.foldl_append, hj, List.foldl_cons, List.foldl_nil, hk],
        hkg.trans hg, hkv, hkf, fun u w hu => hpres u w (hp u w hu), ?_⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · cases hs : J.orders.getD u none with
        | none =>
          have h := hfilled u hu
          rw [hs] at h
          contradiction
        | some w => rw [hpres u w hs]; rfl
      · exact (List.mem_singleton.mp hu).symm ▸ hvfilled
  obtain ⟨J, hj, hg, hjv, hjf, hp, hfilled⟩ := loop (List.range I.graph.vertices.length)
    (fun _ hv => List.mem_range.mp hv)
  exact ⟨J, hj, hg, hjv, hjf, hp, fun v hv => hfilled v (List.mem_range.mpr (hg ▸ hv))⟩

private theorem certificate_eq_ofRotation {I : FixedRotationInput} (hI : Valid I)
    {r : RotationSystem I.graph} (hr : Realizes I r)
    (hfilled : ∀ v < I.graph.vertices.length, (I.orders.getD v none).isSome = true) :
    certificate I = RotationCertificate.ofRotation r := by
  symm
  apply (RotationCertificate.ofRotation_eq_iff r _).mpr
  refine ⟨length_certificate I, fun d => ?_⟩
  have hdecl : ∀ v ∈ I.graph.incidenceVertices, v ∈ I.graph.vertices :=
    fun v hv => hI.1 ▸ List.mem_range.mpr (hI.2.1 v hv)
  have hv : d.vertex < I.graph.vertices.length :=
    List.mem_range.mp (hI.1 ▸ RotationSystem.vertex_mem hdecl d)
  obtain ⟨word, hw⟩ := Option.isSome_iff_exists.mp (hfilled d.vertex hv)
  have hm := (hI.2.2.2 _ _ hw).2 d.index |>.mpr (index_mem_fiber d)
  have hi := List.idxOf_lt_length_of_mem hm
  have hd : d.index < 2 * I.graph.edges.length := (Dart.indexEquiv I.graph d).isLt
  rw [List.getD_eq_getElem _ _ (by rw [length_certificate]; exact hd)]
  simp only [certificate, List.getElem_map, List.getElem_range]
  rw [Dart.vertex_index d, hw]
  simp only [Option.getD_some]
  exact (hr _ _ hw _ hi d
    (by rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi])).symm

private theorem verifyFixed_ofRotation {I J : FixedRotationInput} (hJ : Valid J)
    {r : RotationSystem J.graph} (hr : Realizes J r) (hpres : PreservesOrders I J) :
    verifyFixed I (RotationCertificate.ofRotation r) = true := by
  apply List.all_eq_true.mpr
  intro order ho
  cases order with
  | none => rfl
  | some word =>
    obtain ⟨v, hv, hget⟩ := List.mem_iff_getElem.mp ho
    have hJword : J.orders.getD v none = some word :=
      hpres _ _ ((List.getD_eq_getElem _ _ hv).trans hget)
    apply List.all_eq_true.mpr
    intro entry he
    obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp he)
    have hem : entry.1 ∈ word := heq ▸ List.getElem_mem hi
    have hbound := (mem_fiber.mp ((hJ.2.2.2 _ _ hJword).2 _ |>.mp hem)).1
    let d := (Dart.indexEquiv J.graph).symm ⟨entry.1, hbound⟩
    have hdi : d.index = entry.1 :=
      congrArg Fin.val ((Dart.indexEquiv J.graph).apply_symm_apply _)
    apply decide_eq_true
    rw [← hdi, RotationCertificate.getD_ofRotation]
    exact hr _ _ hJword _ hi d (hdi.trans (heq.symm.trans (List.getD_eq_getElem _ _ hi).symm))

/-- The existing recovery program returns a certificate exactly on valid feasible inputs.
The numerical genus and original cyclic-order guards both pass on the recovered table. -/
theorem recover_exists_iff (I : FixedRotationInput) :
    (∃ c, recover I = some c) ↔ Valid I ∧ Feasible I := by
  constructor
  · rintro ⟨c, hc⟩
    have hq : query I = true := by
      by_cases hq : query I = true
      · exact hq
      · simp [recover, hq] at hc
    exact ⟨((query_eq_true_iff_feasible _).mp hq).1, recover_feasible hc⟩
  · rintro ⟨hI, hf⟩
    obtain ⟨J, hj, hg, hJ, ⟨r, hz, hr⟩, hp, hfilled⟩ := recoverOrders_exists_of_feasible hI hf
    have hcert := certificate_eq_ofRotation hJ hr hfilled
    have hdecl : ∀ v ∈ J.graph.incidenceVertices, v ∈ J.graph.vertices :=
      fun v hv => hJ.1 ▸ List.mem_range.mpr (hJ.2.1 v hv)
    have hgenus : RotationCertificate.verifyGenusZero I.graph (certificate J) = true := by
      rw [← hg, hcert]
      refine (RotationCertificate.verifyGenusZero_eq_true_iff _ _).mpr
        ⟨RotationCertificate.verifyRotation_ofRotation r hdecl, ?_⟩
      rwa [RotationCertificate.decode_ofRotation]
    have hfixed : verifyFixed I (certificate J) = true :=
      hcert.symm ▸ verifyFixed_ofRotation hJ hr hp
    refine ⟨certificate J, ?_⟩
    simp [recover, (query_eq_true_iff_feasible _).mpr ⟨hI, hf⟩, hj, hgenus, hfixed]

end Cslib.Complexity.Graph.RotationRecognition
