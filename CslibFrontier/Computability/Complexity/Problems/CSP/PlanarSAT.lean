/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSAT.Tractable
public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Primal.ContinuousFaces
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.Recovery
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.CSPCorrectness
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem.Recognition.Recovery

/-!
# Ordered polygonal Boolean CSP on the ordinary encoding

The incidence graph must have a polygonal embedding whose clockwise constraint order
agrees with the input argument order. The decision problem uses the existing framed CSP
encoding with binary variable names. The deciders recover a numerical rotation from the
constraint list and reject when recognition fails. They retain repeated argument positions
and nullary constraints in the ordinary CSP semantics and check exact arities.

The membership theorems also characterize the same language by polygonal or continuous
scope-face drawings, including auxiliary edges and shared boundary edges.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.BitString Turing.MultiTapeTM
open Graph.RotationRecognition

/-- Satisfiable exact-arity Boolean CSPs whose indexed incidence multigraph has a polygonal
embedding preserving cyclic argument order. The input is the bare constraint list. -/
@[expose] def OrderedPolygonalCSPSAT {Rel : Type} (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) : Set (CSP Rel ℕ) :=
  {F | (∃ (D : Graph.PolygonalDrawing (CSP.incidenceGraph F)) (hD : D.IsEmbedding),
    CSP.RespectsArgumentOrder hD.rotation) ∧ F ∈ CSPSAT arity sem}

namespace OrderedPolygonalCSPSAT

variable {Rel : Type}

private theorem exists_embedding_iff_exists_rotation (F : CSP Rel ℕ) :
    (∃ (D : Graph.PolygonalDrawing (CSP.incidenceGraph F)) (hD : D.IsEmbedding),
      CSP.RespectsArgumentOrder hD.rotation) ↔
    ∃ r : Graph.RotationSystem (CSP.incidenceGraph F),
      r.NumericalGenusZero ∧ CSP.RespectsArgumentOrder r := by
  constructor
  · rintro ⟨D, hD, ho⟩
    exact ⟨hD.rotation, hD.numericalGenusZero (CSP.incidenceVertices_declared F)
      hD.realizes_rotation, ho⟩
  · rintro ⟨r, hz, ho⟩
    obtain ⟨D, hD, hr⟩ := r.exists_polygonalDrawing (CSP.incidenceVertices_declared F) hz
    exact ⟨D, hD, fun o => (hD.realizes_rotation.rotate_eq hr _).trans (ho o)⟩

/-- The native language on bare CSP input is exactly ordinary CSP satisfiability restricted
to instances with polygonal scope-face drawings. -/
theorem mem_iff_scopeFaceDrawing (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) :
    F ∈ OrderedPolygonalCSPSAT arity sem ↔
      CSP.AdmitsScopeFaceDrawing F ∧ F ∈ CSPSAT arity sem :=
  ((exists_embedding_iff_exists_rotation F).trans
    (CSP.admitsScopeFaceDrawing_iff_ordered_incidence F).symm).and Iff.rfl

/-- The bare language is also ordinary satisfiability with a continuous scope-face drawing
on exactly the occurring variables. The graph and its marked faces are existential witnesses. -/
theorem mem_iff_continuousScopeFaceDrawing (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (F : CSP Rel ℕ) :
    F ∈ OrderedPolygonalCSPSAT arity sem ↔
      Nonempty (CSP.DeclaredContinuousScopeFaceDrawing F F.vars.toFinset) ∧
        F ∈ CSPSAT arity sem :=
  (mem_iff_scopeFaceDrawing arity sem F).trans
    (((CSP.admitsContinuousScopeFaceDrawing_iff F).symm.trans
      (CSP.admitsContinuousScopeFaceDrawing_iff_declared F
        (fun _ hv => List.mem_toFinset.mpr hv))).and Iff.rfl)

/-- Membership on the ordinary CSP encoding is equivalent to successful recovery together
with ordinary CSP satisfiability. Recovery depends only on the scopes. -/
theorem mem_iff_recover (arity : Rel → ℕ) (sem : Rel → List Bool → Bool) (F : CSP Rel ℕ) :
    F ∈ OrderedPolygonalCSPSAT arity sem ↔ (recoverCSP F).isSome = true ∧
      F ∈ CSPSAT arity sem := by
  exact ((exists_embedding_iff_exists_rotation F).trans
    ((recoverCSP_exists_iff F).symm.trans Option.isSome_iff_exists.symm)).and Iff.rfl

/-- The ordinary binary CSP encoding gives native NP membership for every fixed finite
language, using polynomial-time ordered incidence recognition as a guard. -/
theorem mem_NP [Finite Rel] (encRel : Rel ↪ List Bool) (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) :
    OrderedPolygonalCSPSAT arity sem ∈ NP (encCSP encRel encNat) :=
  mem_NP_of_guard (recoverCSP_polyTime encRel encNat).optionIsSome
    (CSPSAT.mem_NP encRel arity sem) (mem_iff_recover arity sem)

private theorem mem_P_of_rotation (encRel : Rel ↪ List Bool) {arity : Rel → ℕ}
    {sem : Rel → List Bool → Bool}
    (h : RotationCSPSAT arity sem ∈ P (CSP.encRotationInstance encRel)) :
    OrderedPolygonalCSPSAT arity sem ∈ P (encCSP encRel encNat) := by
  obtain ⟨solve, hs, hc⟩ := h
  refine ⟨fun F => (recoverCSP F).elim false (fun c => solve ⟨F, c⟩), ?_, fun F => ?_⟩
  · have hpair := CSP.encRotationInstance_mk_polyTime encRel
      (ComputableInPolyTime.fst (encCSP encRel encNat) Graph.encRotationCertificate)
      (ComputableInPolyTime.snd (encCSP encRel encNat) Graph.encRotationCertificate)
    exact ComputableInPolyTime.optionElimWithInput (recoverCSP_polyTime encRel encNat)
      (.const false) (hs.comp hpair)
  · change F ∈ OrderedPolygonalCSPSAT arity sem ↔
      (recoverCSP F).elim false (fun c => solve ⟨F, c⟩) = true
    rw [mem_iff_recover]
    cases he : recoverCSP F with
    | none => simp
    | some c =>
      rw [Option.elim_some, ← hc ⟨F, c⟩]
      have hv := recoverCSP_sound he
      exact ⟨fun ⟨_, hw, hsat⟩ => ⟨hw, hv, hsat⟩,
        fun ⟨hw, _, hsat⟩ => ⟨rfl, hw, hsat⟩⟩

/-- The six ordinary Schaefer cases are in native P on bare CSP instances with ordered
polygonal incidence planarity checked on every input. -/
theorem mem_P_of_hasSchaeferPolymorphism [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h : HasSchaeferPolymorphism arity sem) :
    OrderedPolygonalCSPSAT arity sem ∈ P (encCSP encRel encNat) :=
  mem_P_of_rotation encRel (RotationCSPSAT.mem_P_of_hasSchaeferPolymorphism encRel arity sem h)

/-- When every nonempty relation is self-complementary with an even-delta-matroid cyclic
difference, the ordinary encoded problem with ordered polygonal planarity is in native P. -/
theorem mem_P_of_cyclicDifference [Finite Rel] (encRel : Rel ↪ List Bool)
    (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (hself : ∀ r, (booleanRelation arity sem r).Nonempty →
      IsSelfComplementary (booleanRelation arity sem r))
    (hdelta : ∀ r, (booleanRelation arity sem r).Nonempty →
      IsEvenDeltaMatroid (cyclicDifferenceRelation (booleanRelation arity sem r))) :
    OrderedPolygonalCSPSAT arity sem ∈ P (encCSP encRel encNat) :=
  mem_P_of_rotation encRel (RotationCSPSAT.mem_P_of_cyclicDifference encRel arity sem hself hdelta)

end OrderedPolygonalCSPSAT

end Cslib.Complexity
