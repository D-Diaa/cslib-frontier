/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.AbiteboulVianu.Ordered

/-!
# Tests for ordered `FO(PFP) = PSPACE` and ordered `FO(LFP) = FO(PFP) ↔ P = PSPACE`

Exercises `SubLang`, `subLangVocab`, `pfpFormRels`, `liftPFP`, `mapLHom_liftPFP`,
`PFP.mapLHom`, `PFP.wellFormed_lfp_mapLHom`, `Ordered.pfpDefinable_iff_encodedLanguage_mem_PSPACE`,
and `Ordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE` on concrete instances.
-/

public section

open FirstOrder Language Cslib.Logic Cslib.Logic.FO Cslib.Complexity Turing.MultiTapeTM

namespace CslibFrontierTests.Computability.Complexity.AbiteboulVianu.Ordered

/-- Concrete relational language with a single unary relation symbol. -/
@[expose] def unaryLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Unit
    | _ => PEmpty

instance : unaryLang.IsRelational := fun _ => ⟨PEmpty.elim⟩

/-- Empty vocabulary for `Language.empty`. -/
@[expose] def emptyVocab : Vocabulary Language.empty where
  count := 0
  symbol := Equiv.equivOfIsEmpty _ _

/-- `subLangVocab` preserves symbol count and arity for a concrete singleton list of relations. -/
theorem subLangVocab_singleton_arity :
    (subLangVocab (L := unaryLang) [⟨1, ()⟩]).count = 1 ∧
      (subLangVocab (L := unaryLang) [⟨1, ()⟩]).arity ⟨0, Nat.zero_lt_one⟩ = 1 :=
  ⟨rfl, rfl⟩

/-- `pfpFormRels` collects relations inside a PFP formula and `mapLHom_liftPFP` round-trips it. -/
theorem mapLHom_liftPFP_roundtrip :
    let φ : PFP.Formula unaryLang [] (Fin 1) :=
      .ofFO (Relations.formula (L := unaryLang) (n := 1) () (fun _ => .var 0))
    let syms := pfpFormRels (L := unaryLang) (fun r => some r) φ
    let φ' := liftPFP (L := unaryLang) (L₁ := SubLang syms) (L₂ := unaryLang) (syms := syms)
      (fun f => PEmpty.elim f) (fun r => some r) (fun r => .inl r)
      (fun _ _ h => by cases h; rfl) id φ (fun _ hs => hs)
    syms = [⟨1, ()⟩] ∧ PFP.mapLHom (subLangHom syms) φ' = φ :=
  ⟨rfl, mapLHom_liftPFP (subLangHom _) _ _ _ (fun _ _ h => by cases h; rfl) id
    (fun f => PEmpty.elim f) (fun _ _ _ h₁ h₂ => by cases h₁; exact h₂)
    (fun _ _ h => by cases h) _ _⟩

/-- `PFP.mapLHom` preserves `LFP.policy` well-formedness on a concrete sentence. -/
theorem wellFormed_lfp_mapLHom_top :
    (PFP.mapLHom (LHom.id Language.empty)
      (.ofFO (⊤ : Language.empty.Formula Empty) : PFP.Formula Language.empty [] Empty)).wellFormed
      LFP.policy = true := by
  rw [PFP.wellFormed_lfp_mapLHom]
  rfl

/-- Concrete instantiation of ordered `FO(PFP) = PSPACE` on the trivial empty-language query. -/
theorem empty_univ_query_mem_PSPACE :
    Ordered.Query.encodedLanguage (Set.univ : Ordered.Query Language.empty) emptyVocab ∈
      PSPACE encStructure :=
  (Ordered.pfpDefinable_iff_encodedLanguage_mem_PSPACE emptyVocab Set.univ).mp
    ⟨.ofFO ⊤, fun _ => by simp⟩

/-- Concrete instantiation of the ordered collapse equivalence: assuming `P = PSPACE`, every
ordered `FO(PFP)`-definable query is `FO(LFP)`-definable. -/
theorem pfp_implies_lfp_of_P_eq_PSPACE (hEq : P encBits = PSPACE encBits)
    (K : Ordered.Query unaryLang) (hK : Ordered.PFPDefinable K) :
    Ordered.LFPDefinable K :=
  ((Ordered.forall_lfpDefinable_iff_pfpDefinable_iff_P_eq_PSPACE.mpr hEq) unaryLang K).mpr hK

end CslibFrontierTests.Computability.Complexity.AbiteboulVianu.Ordered
