/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Protocols.NovaFolding
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Concrete and Boundary Tests for Nova IVC and Relaxed R1CS Folding

Concrete `ZMod 17` witnesses and boundary checks exercising
`CslibFrontier.Crypto.Protocols.NovaFolding`:
1. Satisfying two standard cubic R1CS instances (`x₀ = w₀³`) with nonzero cross-term
   `T = ![16, 12]`, folding completeness at challenges `1, 2, 3`, and Vandermonde extraction
   recovering `(W₁, W₂, T, 4)`.
2. Two-step IVC folding invariant from the trivial base accumulator yielding `u = 5`, `E ≠ 0`, and
   agreement with `novaIVCVerifierFold`.
3. Collision witness on `gW` exercising the `Sum.inr` discrete-log extraction branch of
   `novaExtractThreeChallenge`.
4. Free `ZMod 17`-module (`Fin 5 → ZMod 17`) instantiation witnessing
   `∀ rel, ¬ IsNontrivialDLRelation` non-vacuously and firing
   `nova_fold_interactive_soundness_le` on an unsatisfiable target.
-/

@[expose] public section

namespace CslibFrontierTests.Crypto.NovaFolding

open Cslib.Crypto.Protocols.NovaFolding Cslib.Probability
open scoped ENNReal

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Concrete R1CS over `ZMod 17` (`m = 2, l = 1, n = 2`) encoding `x₀ = w₀³` via `w₀ * w₀ = w₁`
and `w₀ * w₁ = x₀`. -/
def exR1CS17 : R1CSInstance (ZMod 17) 2 1 2 where
  A := ![![0, 0, 1, 0], ![0, 0, 1, 0]]
  B := ![![0, 0, 1, 0], ![0, 0, 0, 1]]
  C := ![![0, 0, 0, 1], ![0, 1, 0, 0]]

/-- Concrete commitment key over `ZMod 17`. -/
def exKey17 : NovaCommitmentKey 17 (ZMod 17) 2 2 where
  gW := ![1, 3]
  gE := ![5, 7]
  h := 11

/-- First concrete public input `x₁ = ![8]`. -/
def exX₁ : Fin 1 → ZMod 17 := ![8]

/-- First concrete witness `W₁ = ![2, 4]`. -/
def exW₁ : Fin 2 → ZMod 17 := ![2, 4]

/-- Second concrete public input `x₂ = ![10]` (`3^3 = 27 ≡ 10 (mod 17)`). -/
def exX₂ : Fin 1 → ZMod 17 := ![10]

/-- Second concrete witness `W₂ = ![3, 9]`. -/
def exW₂ : Fin 2 → ZMod 17 := ![3, 9]

theorem ex_sat_standard₁ : exR1CS17.IsSatisfied exX₁ exW₁ := by
  unfold R1CSInstance.IsSatisfied exR1CS17 exX₁ exW₁ assembleZ
  decide

theorem ex_sat_standard₂ : exR1CS17.IsSatisfied exX₂ exW₂ := by
  unfold R1CSInstance.IsSatisfied exR1CS17 exX₂ exW₂ assembleZ
  decide

theorem ex_crossTerm_ne_zero :
    novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂ = ![16, 12] ∧
      novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂ ≠ 0 := by
  refine ⟨?_, ?_⟩
  · unfold novaCrossTerm exR1CS17 exX₁ exW₁ exX₂ exW₂ assembleZ
    decide
  · unfold novaCrossTerm exR1CS17 exX₁ exW₁ exX₂ exW₂ assembleZ
    decide

theorem novaFold_zmod17_complete_and_extract :
    let U₁ : CommittedRelaxedR1CS 17 (ZMod 17) 2 1 :=
      toCommittedRelaxed (vecPedersen exKey17.gW exKey17.h exW₁ 2) exX₁
    let U₂ : CommittedRelaxedR1CS 17 (ZMod 17) 2 1 :=
      toCommittedRelaxed (vecPedersen exKey17.gW exKey17.h exW₂ 5) exX₂
    let W₁ : RelaxedR1CSWitness 17 2 2 := toRelaxedWitness exW₁ 2
    let W₂ : RelaxedR1CSWitness 17 2 2 := toRelaxedWitness exW₂ 5
    let T := novaCrossTerm exR1CS17 U₁.u U₁.x W₁.W U₂.u U₂.x W₂.W
    let commT := vecPedersen exKey17.gE exKey17.h T 4
    let W'₀ := novaFoldWitness W₁ W₂ T 4 1
    let W'₁ := novaFoldWitness W₁ W₂ T 4 2
    let W'₂ := novaFoldWitness W₁ W₂ T 4 3
    (novaFoldInstance U₁ U₂ commT 1).IsSatisfied exR1CS17 exKey17 W'₀ ∧
      (novaFoldInstance U₁ U₂ commT 2).IsSatisfied exR1CS17 exKey17 W'₁ ∧
      (novaFoldInstance U₁ U₂ commT 3).IsSatisfied exR1CS17 exKey17 W'₂ ∧
      novaExtractThreeChallenge (1 : ZMod 17) 2 3 W'₀ W'₁ W'₂ = Sum.inl (W₁, W₂, T, 4) ∧
      T = ![16, 12] := by
  have hU₁ : (toCommittedRelaxed (m := 2) (vecPedersen exKey17.gW exKey17.h exW₁ 2)
      exX₁).IsSatisfied exR1CS17 exKey17 (toRelaxedWitness (m := 2) exW₁ 2) :=
    (isSatisfied_toCommittedRelaxed_iff exR1CS17 exKey17 _ exX₁ exW₁ 2).mpr ⟨rfl, ex_sat_standard₁⟩
  have hU₂ : (toCommittedRelaxed (m := 2) (vecPedersen exKey17.gW exKey17.h exW₂ 5)
      exX₂).IsSatisfied exR1CS17 exKey17 (toRelaxedWitness (m := 2) exW₂ 5) :=
    (isSatisfied_toCommittedRelaxed_iff exR1CS17 exKey17 _ exX₂ exW₂ 5).mpr ⟨rfl, ex_sat_standard₂⟩
  exact ⟨nova_fold_complete exR1CS17 exKey17 _ _ _ _ hU₁ hU₂ 4 1,
    nova_fold_complete exR1CS17 exKey17 _ _ _ _ hU₁ hU₂ 4 2,
    nova_fold_complete exR1CS17 exKey17 _ _ _ _ hU₁ hU₂ 4 3,
    novaExtractThreeChallenge_novaFoldWitness
      (by decide : (1 : ZMod 17) ≠ 2) (by decide) (by decide) _ _ _ _,
    ex_crossTerm_ne_zero.1⟩

theorem novaIVC_zmod17_twoStep_witness :
    let steps : List (NovaIVCStep 17 1 2) := [⟨exX₁, exW₁, 2, 1, 2⟩, ⟨exX₂, exW₂, 5, 4, 3⟩]
    let init := (novaTrivialInstance (q := 17) (G := ZMod 17) (m := 2) (l := 1),
      novaTrivialWitness (q := 17) (m := 2) (n := 2))
    let final := novaIVCFold exR1CS17 exKey17 init steps
    final.1.IsSatisfied exR1CS17 exKey17 final.2 ∧
      final.1 = novaIVCVerifierFold novaTrivialInstance
        (novaIVCProverTranscript exR1CS17 exKey17 init steps) ∧
      final.1.u = 5 ∧ final.2.E ≠ 0 := by
  let steps : List (NovaIVCStep 17 1 2) := [⟨exX₁, exW₁, 2, 1, 2⟩, ⟨exX₂, exW₂, 5, 4, 3⟩]
  have hsteps : ∀ st ∈ steps, exR1CS17.IsSatisfied st.x st.W := by
    intro st hst
    simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact ex_sat_standard₁
    · exact ex_sat_standard₂
  have hvals : (novaIVCFold exR1CS17 exKey17 (novaTrivialInstance, novaTrivialWitness)
      steps).1.u = 5 ∧
      (novaIVCFold exR1CS17 exKey17 (novaTrivialInstance, novaTrivialWitness)
        steps).2.E ≠ 0 := by
    unfold novaIVCFold novaIVCFoldStep novaFoldInstance novaFoldWitness toCommittedRelaxed
      toRelaxedWitness novaTrivialInstance novaTrivialWitness novaCrossTerm exR1CS17 exKey17
      exX₁ exW₁ exX₂ exW₂ assembleZ vecPedersen
    decide
  exact ⟨nova_ivc_from_trivial_invariant exR1CS17 exKey17 steps hsteps,
    novaIVCFold_fst_eq_verifierFold exR1CS17 exKey17 _ steps, hvals.1, hvals.2⟩

theorem novaFold_zmod17_dlRelation_witness :
    let W₁ : RelaxedR1CSWitness 17 2 2 := toRelaxedWitness exW₁ 2
    let W₂ : RelaxedR1CSWitness 17 2 2 := toRelaxedWitness exW₂ 5
    let T := novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂
    let W'₀ := novaFoldWitness W₁ W₂ T 4 1
    let W'₁ := novaFoldWitness W₁ W₂ T 4 2
    let W'₂_cheat : RelaxedR1CSWitness 17 2 2 :=
      { novaFoldWitness W₁ W₂ T 4 3 with
        W := (novaFoldWitness W₁ W₂ T 4 3).W + ![11, 0]
        rW := (novaFoldWitness W₁ W₂ T 4 3).rW + 16 }
    ∃ rel : DLRelation 17 2 2,
      novaExtractThreeChallenge (1 : ZMod 17) 2 3 W'₀ W'₁ W'₂_cheat = Sum.inr rel ∧
      IsNontrivialDLRelation exKey17 rel ∧ rel.aW ≠ 0 := by
  dsimp only
  have hW_eq : novaExtractW (1 : ZMod 17) 2
      (novaFoldWitness (toRelaxedWitness (m := 2) exW₁ 2) (toRelaxedWitness (m := 2) exW₂ 5)
        (novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂) 4 1)
      (novaFoldWitness (toRelaxedWitness (m := 2) exW₁ 2) (toRelaxedWitness (m := 2) exW₂ 5)
        (novaCrossTerm exR1CS17 1 exX₁ exW₁ 1 exX₂ exW₂) 4 2) =
      ((exW₁, 2), (exW₂, 5)) := by
    have hinv : (2 - 1 : ZMod 17) = 1 := by decide
    simp only [novaExtractW, vandermonde2Inv, novaFoldWitness, toRelaxedWitness, hinv, div_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    refine Prod.ext (Prod.ext ?_ (by ring)) (Prod.ext ?_ (by ring))
    · ext i; fin_cases i <;> simp <;> ring
    · ext i; fin_cases i <;> simp <;> ring
  refine ⟨⟨-![11, 0], 0, -16⟩, ?_, ⟨by unfold exKey17; decide, Or.inl (by decide)⟩, by decide⟩
  unfold novaExtractThreeChallenge
  rw [hW_eq]
  have hne : ¬ (exW₁ + (3 : ZMod 17) • exW₂ = exW₁ + (3 : ZMod 17) • exW₂ + ![11, 0]) := by
    unfold exW₁ exW₂; decide
  simp only [novaFoldWitness, toRelaxedWitness, hne, ↓reduceIte, sub_add_cancel_left]

/-- Standard-basis commitment key in the rank-5 free `ZMod 17`-module `Fin 5 → ZMod 17`. -/
def freeKey17 : NovaCommitmentKey 17 (Fin 5 → ZMod 17) 2 2 where
  gW i := Pi.single ⟨i.val, by omega⟩ 1
  gE j := Pi.single ⟨2 + j.val, by omega⟩ 1
  h := Pi.single 4 1

theorem freeKey17_no_nontrivial_dl :
    ∀ rel : DLRelation 17 2 2, ¬ IsNontrivialDLRelation freeKey17 rel := by
  intro rel ⟨hzero, hne⟩
  have h0 := congr_fun hzero 0
  have h1 := congr_fun hzero 1
  have h2 := congr_fun hzero 2
  have h3 := congr_fun hzero 3
  have h4 := congr_fun hzero 4
  simp only [freeKey17, Fin.sum_univ_two, Fin.isValue, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, Pi.zero_apply] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  have haW : rel.aW = 0 := funext fun i => by fin_cases i <;> assumption
  have haE : rel.aE = 0 := funext fun j => by fin_cases j <;> assumption
  rcases hne with h | h | h
  · exact h haW
  · exact h haE
  · exact h h4

theorem novaFold_zmod17_freeModule_interactive_soundness :
    let U₁ : CommittedRelaxedR1CS 17 (Fin 5 → ZMod 17) 2 1 :=
      toCommittedRelaxed (vecPedersen freeKey17.gW freeKey17.h exW₁ 2) exX₁
    let U_bad : CommittedRelaxedR1CS 17 (Fin 5 → ZMod 17) 2 1 :=
      toCommittedRelaxed
        (vecPedersen freeKey17.gW freeKey17.h (![1, 1] : Fin 2 → ZMod 17) (0 : ZMod 17))
        (![5] : Fin 1 → ZMod 17)
    ∀ (commT : Fin 5 → ZMod 17) (P : ZMod 17 → RelaxedR1CSWitness 17 2 2),
      ((PMF.uniformOfFintype (ZMod 17)).map fun r =>
          decide ((novaFoldInstance U₁ U_bad commT r).IsSatisfied exR1CS17 freeKey17 (P r))) true ≤
        (2 : ENNReal) / 17 := by
  intro U₁ U_bad commT P
  refine nova_fold_interactive_soundness_le exR1CS17 freeKey17 U₁ U_bad commT
    (Or.inr ?_) freeKey17_no_nontrivial_dl P
  rintro ⟨W_bad, hE, hW, hR⟩
  have hE0 : W_bad.E = 0 := by
    have hE' : (∑ j : Fin 2, W_bad.E j • freeKey17.gE j) + W_bad.rE • freeKey17.h = 0 := by
      simpa [U_bad, toCommittedRelaxed, vecPedersen] using hE
    ext j
    have hj := congr_fun hE' ⟨2 + j.val, by omega⟩
    fin_cases j <;> simpa [freeKey17, Fin.sum_univ_two] using hj
  have hWval : W_bad.W = (![1, 1] : Fin 2 → ZMod 17) := by
    have hW' : (∑ i : Fin 2, W_bad.W i • freeKey17.gW i) + W_bad.rW • freeKey17.h =
        vecPedersen freeKey17.gW freeKey17.h (![1, 1] : Fin 2 → ZMod 17) (0 : ZMod 17) := hW
    ext i
    have hi := congr_fun hW' ⟨i.val, by omega⟩
    fin_cases i <;> simpa [freeKey17, vecPedersen, Fin.sum_univ_two] using hi
  simp only [RelaxedR1CS.IsSatisfied, U_bad, toCommittedRelaxed, hE0, hWval,
    one_smul, add_zero] at hR
  have hrow1 := congr_fun hR 1
  revert hrow1
  unfold exR1CS17 assembleZ
  decide

end CslibFrontierTests.Crypto.NovaFolding
