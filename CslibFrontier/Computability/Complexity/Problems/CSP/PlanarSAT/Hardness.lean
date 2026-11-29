/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.PlanarSAT
import CslibFrontier.Computability.Complexity.Problems.CSP.RotationHardness
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.CSPCorrectness

/-!
# Ordered polygonal CSP hardness without common complement

The supplied-rotation hardness reduction transfers to bare CSP instances. Erasing a valid
certificate preserves membership. An invalid certificate maps to a fixed malformed scope,
so a bad supplied certificate for a satisfiable instance cannot turn a no into a yes.
This bridge supplies the branch outside the six Schaefer cases and common complement.
The common-complement hardness branch requires the separate native CROSS compiler.
-/

public section

namespace Cslib.Complexity.OrderedPolygonalCSPSAT

open Cslib.Logic.PL Cslib.Logic.PL.CSP Turing.MultiTapeTM Graph.RotationRecognition

variable {Rel : Type}

private theorem mem_iff_of_verified {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    (I : CSP.RotationInstance Rel)
    (hc : CSP.verifyRotationCertificate I.constraints I.rotation = true) :
    I ∈ RotationCSPSAT arity sem ↔ I.constraints ∈ OrderedPolygonalCSPSAT arity sem := by
  rw [mem_iff_recover]
  obtain ⟨hv, hz, ho⟩ :=
    (CSP.verifyRotationCertificate_eq_true_iff I.constraints I.rotation).mp hc
  have hr : (recoverCSP I.constraints).isSome = true :=
    Option.isSome_iff_exists.mpr ((recoverCSP_exists_iff _).mpr
      ⟨Graph.RotationCertificate.decode _ _ hv, hz, ho⟩)
  exact ⟨fun ⟨hw, _, hs⟩ => ⟨hr, hw, hs⟩, fun ⟨_, hw, hs⟩ => ⟨hw, hc, hs⟩⟩

private theorem guardedConstraints_polyTime (encRel : Rel ↪ List Bool) (bad : CSP Rel ℕ) :
    ComputableInPolyTime (fun I : CSP.RotationInstance Rel =>
      if CSP.verifyRotationCertificate I.constraints I.rotation then I.constraints else bad)
      (CSP.encRotationInstance encRel) (encCSP encRel encNat) := by
  have hid := ComputableInPolyTime.id' (encIn := CSP.encRotationInstance encRel)
  have hconstraints := CSP.encRotationInstance_constraints_polyTime encRel hid
  have hpair : ComputableInPolyTime
      (fun I : CSP.RotationInstance Rel => (I.constraints, I.rotation))
      (CSP.encRotationInstance encRel) (CSP.encCSPRotationCertificate encRel encNat) :=
    hconstraints.prod (CSP.encRotationInstance_rotation_polyTime encRel hid)
  have hcheck := (CSP.computableInPolyTime_verifyRotationCertificate encRel encNat).comp hpair
  exact ComputableInPolyTime.ite' (encC := encBool) hcheck hconstraints
    (ComputableInPolyTime.const bad)

private theorem rotation_reduces (encRel : Rel ↪ List Bool) (arity : Rel → ℕ)
    (sem : Rel → List Bool → Bool) (r₀ : Rel) :
    PolyTimeReducible (CSP.encRotationInstance encRel) (encCSP encRel encNat)
      (RotationCSPSAT arity sem) (OrderedPolygonalCSPSAT arity sem) := by
  let bad : CSP Rel ℕ := [⟨r₀, List.replicate (arity r₀ + 1) 0⟩]
  have hbad : ¬ bad.WellFormed arity := by
    intro hw
    have hlen := hw ⟨r₀, List.replicate (arity r₀ + 1) 0⟩ (List.mem_singleton_self _)
    change (List.replicate (arity r₀ + 1) (0 : ℕ)).length = arity r₀ at hlen
    rw [List.length_replicate] at hlen
    omega
  let check (I : CSP.RotationInstance Rel) := CSP.verifyRotationCertificate I.constraints I.rotation
  refine ⟨fun I => if check I then I.constraints else bad,
    guardedConstraints_polyTime encRel bad, fun I => ?_⟩
  change I ∈ RotationCSPSAT arity sem ↔
    (if check I then I.constraints else bad) ∈ OrderedPolygonalCSPSAT arity sem
  by_cases hc : check I = true
  · rw [ite_eq_left hc]
    exact mem_iff_of_verified I hc
  · rw [ite_eq_right hc]
    exact ⟨fun ⟨_, h, _⟩ => (hc h).elim, fun ⟨_, h, _⟩ => (hbad h).elim⟩

/-- For a fixed finite language outside the six Schaefer cases and common complement,
ordered polygonal CSP is NP-complete on the ordinary encoding with binary variable names. -/
theorem npComplete_of_not_hasSchaeferPolymorphism_of_not_hasComplement [Finite Rel]
    (encRel : Rel ↪ List Bool) (arity : Rel → ℕ) (sem : Rel → List Bool → Bool)
    (h : ¬ HasSchaeferPolymorphism arity sem)
    (hn : ¬ HasPolymorphism arity sem (fun a : Fin 1 → Bool => !(a 0))) :
    NPComplete (encCSP encRel encNat) (OrderedPolygonalCSPSAT arity sem) := by
  classical
  have hRel : Nonempty Rel := by
    by_contra he
    exact h (Or.inl (fun r => (he ⟨r⟩).elim))
  obtain ⟨r₀⟩ := hRel
  exact ⟨mem_NP encRel arity sem,
    (RotationCSPSAT.npHard_of_not_hasSchaeferPolymorphism_of_not_hasComplement
      encRel arity sem h hn).trans (rotation_reduces encRel arity sem r₀)⟩

end Cslib.Complexity.OrderedPolygonalCSPSAT
