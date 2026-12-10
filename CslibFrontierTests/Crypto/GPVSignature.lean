/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GPVSignature
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Checked witnesses for GPV salted hash-and-sign signatures

Exercises:
* Completeness `gpvSig_correct` of `gpvSigScheme` instantiated with `gpvMPTrapdoor`;
* Concrete Euclidean norm bound `gpvSIS_norm_le` for a nontrivial `SIS.IsSolution`;
* A concrete `(n = 1, m = 4, w = 2, bound = 3, lam = 4)` trapdoor, bounded preimage
  distribution, and `(1, 1)`-call-bounded ROM forger exercising `gpv_euf_cma_to_sis` with every
  statistical hypothesis (`hT`, `hD`, `hcall`, `hkey`, `hpre`, `hsyn`, `hpmax`) discharged by proof
  and total additive error proved strictly `< 1`.
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.GPVSignature Cslib.Crypto.LWE.Trapdoor
open Cslib.Crypto.DualRegev Cslib.Crypto.Protocols Cslib.Probability
open scoped ENNReal NNReal

private noncomputable def testMPTrapdoor (s : ℝ) (hs : 0 < s) :
    DualRegev.GPVTrapdoor 1 (1 + 1 * 2) 2 (GPVMPTrapdoorData 1 1 2) :=
  gpvMPTrapdoor 1 1 2 1 2 16 (by decide) s hs

private theorem testMPTrapdoor_short (s : ℝ) (hs : 0 < s) :
    (testMPTrapdoor s hs).SamplesShortPreimages 2 :=
  gpvMPTrapdoor_samplesShortPreimages 1 1 2 1 2 16 (by decide) s hs (by decide)

private theorem witness_gpvSig_correct (s : ℝ) (hs : 0 < s) :
    (gpvSigScheme (testMPTrapdoor s hs) Unit 2 2).Correct :=
  gpvSig_correct (testMPTrapdoor s hs) (testMPTrapdoor_short s hs)

private theorem witness_sis_norm_le :
    let A : Matrix (Fin 1) (Fin 3) (ZMod (2 ^ 2)) := Matrix.of ![![1, 1, 1]]
    let z : Fin 3 → ℤ := ![2, -2, 0]
    SIS.IsSolution A (2 * 2) z ∧ ‖gpvIntToEuclid z‖ ≤ 2 * (Real.sqrt 3 * (2 : ℕ)) := by
  intro A z
  have hsol : SIS.IsSolution A (2 * 2) z := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      simp [z] at h0
    · intro i
      fin_cases i <;> decide
    · funext j
      fin_cases j
      simp [Matrix.mulVec, dotProduct, A, z, Fin.sum_univ_three]
  exact ⟨hsol, gpvSIS_norm_le (w := 2) hsol⟩

private def pickUnitRow (A : _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2))) : Fin 4 :=
  if A 0 0 = 1 ∨ A 0 0 = 3 then 0
  else if A 1 0 = 1 ∨ A 1 0 = 3 then 1
  else if A 2 0 = 1 ∨ A 2 0 = 3 then 2
  else 3

private theorem pickUnitRow_sq (A : _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)))
    (hhas : ∃ i, A i 0 = 1 ∨ A i 0 = 3) :
    A (pickUnitRow A) 0 * A (pickUnitRow A) 0 = 1 := by
  obtain ⟨i, hi⟩ := hhas
  have h : A (pickUnitRow A) 0 = 1 ∨ A (pickUnitRow A) 0 = 3 := by
    unfold pickUnitRow
    split_ifs <;> first | assumption | (fin_cases i <;> simp_all)
  rcases h with h | h <;> rw [h] <;> decide

private def concreteRepair (A : _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2))) :
    _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)) :=
  if ∃ i, A i 0 = 1 ∨ A i 0 = 3 then A else fun i j => if i = 0 then 1 else A i j

private theorem concreteRepair_hasUnit (A : _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2))) :
    ∃ i, concreteRepair A i 0 = 1 ∨ concreteRepair A i 0 = 3 := by
  by_cases h : ∃ i, A i 0 = 1 ∨ A i 0 = 3
  · simp [concreteRepair, h]
  · exact ⟨0, Or.inl (by simp [concreteRepair, h])⟩

private def concreteFill (A : _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)))
    (u : Fin 1 → ZMod (2 ^ 2)) (v : Fin 4 → ZMod (2 ^ 2)) : Fin 4 → ZMod (2 ^ 2) :=
  let i₀ := pickUnitRow A
  let rest := ∑ i ∈ Finset.univ.erase i₀, v i * A i 0
  Function.update v i₀ (A i₀ 0 * (u 0 - rest))

private def concreteIntOf (v : Fin 4 → ZMod (2 ^ 2)) : Fin 4 → ℤ :=
  fun i => ((v i).val : ℤ)

private theorem concreteIntOf_injective : Function.Injective concreteIntOf := by
  intro v₁ v₂ h
  funext i
  exact ZMod.val_injective _ (Nat.cast_injective (congrFun h i))

private theorem concreteFill_syndrome (A : _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)))
    (hhas : ∃ i, A i 0 = 1 ∨ A i 0 = 3) (u : Fin 1 → ZMod (2 ^ 2))
    (v : Fin 4 → ZMod (2 ^ 2)) :
    gpvSyndromeOf A (concreteIntOf (concreteFill A u v)) = u := by
  have hsq := pickUnitRow_sq A hhas
  funext j
  fin_cases j
  simp only [Fin.zero_eta, Fin.isValue]
  set i₀ := pickUnitRow A
  set rest := ∑ i ∈ Finset.univ.erase i₀, v i * A i 0
  have hcast : castVector 2 (concreteIntOf (concreteFill A u v)) = concreteFill A u v := by
    funext i
    simp [castVector, concreteIntOf]
  rw [gpvSyndromeOf, hcast, _root_.Matrix.vecMul, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ (fun i => concreteFill A u v i * A i 0)
    (Finset.mem_univ i₀)]
  have hsum : (∑ i ∈ Finset.univ.erase i₀, concreteFill A u v i * A i 0) = rest := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [concreteFill, i₀, Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hsum]
  simp only [concreteFill, i₀, rest, Function.update_self]
  linear_combination (u 0 - rest) * hsq

private noncomputable def concreteTrapdoor :
    GPVTrapdoor 1 4 2 (_root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2))) where
  trapGen := do
    let A ← LWE.sampleMatrix 4 1 2
    return (concreteRepair A, concreteRepair A)
  samplePre A u := do
    let v ← LWE.sampleVector 4 2
    return concreteIntOf (concreteFill A u v)

private theorem concreteTrapdoor_short :
    concreteTrapdoor.SamplesShortPreimages 3 := by
  intro keys hkeys u e he
  supp_cases hkeys [concreteTrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
  supp_cases he [concreteTrapdoor, LWE.eval_sampleVector] with ⟨v, -, rfl⟩
  refine ⟨?_, fun i => ?_⟩
  · simpa [gpvSyndromeOf] using concreteFill_syndrome _ (concreteRepair_hasUnit A) u v
  · have hlt : (concreteFill (concreteRepair A) u v i).val < 4 := ZMod.val_lt _
    simp only [concreteIntOf]
    omega

private noncomputable def concreteD : PMF (Fin 4 → ℤ) :=
  (PMF.uniformOfFintype (Fin 4 → ZMod (2 ^ 2))).map concreteIntOf

private theorem concreteD_bounded :
    ∀ e ∈ concreteD.support, ∀ i, (e i).natAbs ≤ 3 := by
  intro e he i
  supp_cases he [concreteD] with ⟨v, -, rfl⟩
  have hv : (v i).val < 4 := ZMod.val_lt (v i)
  simp only [concreteIntOf]
  omega

private theorem concreteJoint_eq (A : _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)))
    (hhas : ∃ i, A i 0 = 1 ∨ A i 0 = 3) :
    gpvJointDist concreteD A =
      (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2))).bind fun u =>
        (ProbComp.eval (concreteTrapdoor.samplePre A u)).map (u, ·) := by
  have hsq := pickUnitRow_sq A hhas
  let i₀ := pickUnitRow A
  let ψ :
      ((Fin 1 → ZMod (2 ^ 2)) × (Fin 4 → ZMod (2 ^ 2))) ≃
        ((Fin 1 → ZMod (2 ^ 2)) × (Fin 4 → ZMod (2 ^ 2))) :=
    { toFun := fun p => (fun _ => p.2 i₀, concreteFill A p.1 p.2)
      invFun := fun q => (fun _ => ∑ i, q.2 i * A i 0, Function.update q.2 i₀ (q.1 0))
      left_inv := fun ⟨u, v⟩ => by
        ext j
        · fin_cases j
          simpa [gpvSyndromeOf, castVector, concreteIntOf, _root_.Matrix.vecMul, dotProduct] using
            congrFun (concreteFill_syndrome A hhas u v) 0
        · simp only [concreteFill, i₀]
          by_cases hj : j = i₀
          · subst hj
            simp
          · simp
      right_inv := fun ⟨x, w⟩ => by
        ext j
        · fin_cases j
          simp [i₀]
        · by_cases hj : j = i₀
          · subst hj
            have hsum :
                (∑ i ∈ Finset.univ.erase i₀, Function.update w i₀ (x 0) i * A i 0) =
                  ∑ i ∈ Finset.univ.erase i₀, w i * A i 0 :=
              Finset.sum_congr rfl fun i hi => by
                rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
            simp only [concreteFill, i₀, Function.update_self, hsum]
            rw [← Finset.add_sum_erase Finset.univ (fun i => w i * A i 0) (Finset.mem_univ i₀)]
            linear_combination w i₀ * hsq
          · simp [concreteFill, i₀, hj] }
  symm
  calc
    (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2))).bind (fun u =>
        (ProbComp.eval (concreteTrapdoor.samplePre A u)).map (u, ·))
      = (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2))).bind (fun u =>
          (PMF.uniformOfFintype (Fin 4 → ZMod (2 ^ 2))).map fun w =>
            (u, concreteIntOf (concreteFill A u w))) := by
          congr 1
          funext u
          simp [concreteTrapdoor, LWE.eval_sampleVector, PMF.map_comp, Function.comp_def]
    _ = (PMF.uniformOfFintype ((Fin 1 → ZMod (2 ^ 2)) × (Fin 4 → ZMod (2 ^ 2)))).map
          (fun p => (p.1, concreteIntOf (concreteFill A p.1 p.2))) :=
          PMF.uniformOfFintype_bind_map _
    _ = ((PMF.uniformOfFintype ((Fin 1 → ZMod (2 ^ 2)) × (Fin 4 → ZMod (2 ^ 2)))).map ψ).map
          (fun q => (gpvSyndromeOf A (concreteIntOf q.2), concreteIntOf q.2)) := by
          rw [PMF.map_comp]
          congr 1
          funext p
          exact Prod.ext (concreteFill_syndrome A hhas p.1 p.2).symm rfl
    _ = (PMF.uniformOfFintype ((Fin 1 → ZMod (2 ^ 2)) × (Fin 4 → ZMod (2 ^ 2)))).map
          (fun q => (gpvSyndromeOf A (concreteIntOf q.2), concreteIntOf q.2)) := by
          rw [PMF.uniformOfFintype_map_equiv]
    _ = ((PMF.uniformOfFintype ((Fin 1 → ZMod (2 ^ 2)) × (Fin 4 → ZMod (2 ^ 2)))).map
          Prod.snd).map (fun v => (gpvSyndromeOf A (concreteIntOf v), concreteIntOf v)) := by
          rw [PMF.map_comp]
          rfl
    _ = gpvJointDist concreteD A := by
          rw [PMF.uniformOfFintype_prod_map_snd]
          simp [gpvJointDist, concreteD, PMF.map_comp, Function.comp_def]

private noncomputable def sampleConcreteForger :
    ROMSignature.Forger (_root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2))) (Fin 2)
      (GPVSig 4 4) (Fin 2 × GPVSalt 4) (Fin 1 → ZMod (2 ^ 2)) where
  Coins := Unit
  coins := pure ()
  forge _ _ := do
    let _ ← OracleComp.query
      (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 4 4)
        (Fin 1 → ZMod (2 ^ 2)))
      (Sum.inl 0)
    let _ ← OracleComp.query
      (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 4 4)
        (Fin 1 → ZMod (2 ^ 2)))
      (Sum.inr (1, fun _ => false))
    return (1, (fun _ => false, fun i => if i.val = 0 then 1 else 0))

private theorem sampleConcreteForger_callBounded :
    sampleConcreteForger.CallBounded 1 1 := by
  intro _ _
  refine ⟨?_, ?_⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [ROMSignature.signingCost], fun _ =>
        OracleComp.IsCostBounded.liftBind_iff.mpr
          ⟨by simp [ROMSignature.signingCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩⟩
  · refine OracleComp.IsCostBounded.liftBind_iff.mpr
      ⟨by simp [ROMSignature.hashCost], fun _ =>
        OracleComp.IsCostBounded.liftBind_iff.mpr
          ⟨by simp [ROMSignature.hashCost], fun _ => OracleComp.IsCostBounded.pure _ 0⟩⟩

private noncomputable def concreteBadSet :
    Finset (_root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2))) :=
  Finset.univ.filter fun A => ¬ ∃ i, A i 0 = 1 ∨ A i 0 = 3

private theorem concreteTrapdoor_hkey :
    CloseTo ((ProbComp.eval concreteTrapdoor.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)))) (1 / 16 : ℝ≥0) := by
  let badEquiv :
      {A : _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)) // A ∈ concreteBadSet} ≃
        (Fin 4 → Bool) :=
    { toFun := fun ⟨A, _⟩ i => decide (A i 0 = 0)
      invFun := fun b =>
        ⟨fun i _ => if b i then 0 else 2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨i, hi⟩ => by
            cases hbi : b i <;> simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hi <;>
              rcases hi with h | h <;> exact absurd h (by decide)⟩⟩
      left_inv := fun ⟨A, hA⟩ => Subtype.ext (funext fun i => funext fun j => by
        fin_cases j
        have hnot : ¬ (A i 0 = 1 ∨ A i 0 = 3) :=
          fun h => (Finset.mem_filter.mp hA).2 ⟨i, h⟩
        have hcases : ∀ z : ZMod (2 ^ 2), z = 0 ∨ z = 2 ∨ z = 1 ∨ z = 3 := by decide
        rcases hcases (A i 0) with h0 | h2 | h1 | h3
        · simp [h0]
        · simp [h2, (by decide : (2 : ZMod 4) ≠ 0)]
        · exact absurd (Or.inl h1) hnot
        · exact absurd (Or.inr h3) hnot)
      right_inv := fun b => funext fun i => by
        cases hbi : b i
        · simp only [hbi, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          decide
        · simp only [hbi, ↓reduceIte, decide_true] }
  have hbad_card : concreteBadSet.card = 16 := by
    rw [← Fintype.card_coe, Fintype.card_congr badEquiv, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    norm_num
  refine Game.closeTo_iff_forall_advantage_map_le.mpr fun f => ?_
  have hL : ((ProbComp.eval concreteTrapdoor.trapGen).map Prod.fst).map f =
      (PMF.uniformOfFintype (_root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)))).bind fun A =>
        PMF.pure (f (concreteRepair A)) := by
    simp only [concreteTrapdoor, ProbComp.eval_bind, ProbComp.eval_pure, LWE.eval_sampleMatrix,
      PMF.map_bind, PMF.pure_map]
  have hR : (PMF.uniformOfFintype (_root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)))).map f =
      (PMF.uniformOfFintype (_root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2)))).bind fun A =>
        PMF.pure (f A) :=
    (PMF.bind_pure_comp f _).symm
  rw [hL, hR]
  refine (Game.advantage_bind_uniformOfFintype_of_notMem_le concreteBadSet
    (fun A => PMF.pure (f (concreteRepair A))) (fun A => PMF.pure (f A)) fun A hnot => ?_).trans_eq
      (by
        have hcard : Fintype.card (_root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2))) = 256 := by
          rw [Fintype.card_congr Matrix.of.symm]
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          norm_num
        rw [hbad_card, hcard]
        norm_num)
  have hhas : ∃ i, A i 0 = 1 ∨ A i 0 = 3 := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  simp [concreteRepair, hhas]

private theorem concreteSyndrome_eq_uniform (A : _root_.Matrix (Fin 4) (Fin 1) (ZMod (2 ^ 2))) :
    gpvSyndromeDist concreteD (concreteRepair A) =
      PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)) := by
  rw [gpvSyndromeDist, concreteJoint_eq _ (concreteRepair_hasUnit A), PMF.map_bind]
  calc
    (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2))).bind (fun u =>
        ((ProbComp.eval (concreteTrapdoor.samplePre (concreteRepair A) u)).map
          (u, ·)).map Prod.fst)
      = (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2))).bind PMF.pure := by
          congr 1 with u : 1
          rw [PMF.map_comp]
          exact PMF.map_const _ _
    _ = PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)) := PMF.bind_pure _

private theorem concreteD_hpmax :
    ∀ keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support, ∀ u e,
      gpvCondPre concreteD keys.1 u e ≤ ((1 / 64 : ℝ≥0) : ℝ≥0∞) := by
  intro keys hkeys u e
  supp_cases hkeys [concreteTrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
  set A' := concreteRepair A
  have hsyn_eq := concreteSyndrome_eq_uniform A
  have hu_supp : u ∈ ((gpvJointDist concreteD A').map Prod.fst).support := by
    change u ∈ (gpvSyndromeDist concreteD A').support
    rw [hsyn_eq]
    exact PMF.mem_support_uniformOfFintype u
  rw [gpvCondPre, PMF.conditionalSnd_apply _ u hu_supp]
  have hden : ((gpvJointDist concreteD A').map Prod.fst) u = (4 : ℝ≥0∞)⁻¹ := by
    change gpvSyndromeDist concreteD A' u = _
    rw [hsyn_eq, PMF.uniformOfFintype_apply]
    have hc : Fintype.card (Fin 1 → ZMod (2 ^ 2)) = 4 := by simp [ZMod.card]
    rw [hc]
    norm_num
  have hnum : gpvJointDist concreteD A' (u, e) ≤ (256 : ℝ≥0∞)⁻¹ := by
    simp only [gpvJointDist, concreteD, PMF.map_comp, Function.comp_def, PMF.map_apply,
      PMF.uniformOfFintype_apply]
    have hcard : Fintype.card (Fin 4 → ZMod (2 ^ 2)) = 256 := by simp [ZMod.card]
    rw [hcard]
    by_cases hpre_ex : ∃ v, (gpvSyndromeOf A' (concreteIntOf v), concreteIntOf v) = (u, e)
    · obtain ⟨v, hv⟩ := hpre_ex
      rw [tsum_eq_single v]
      · simp [hv]
      · intro v' hv'
        rw [ite_eq_right_iff]
        intro heq
        exact False.elim (hv' (concreteIntOf_injective (congrArg Prod.snd (hv.trans heq).symm)))
    · push Not at hpre_ex
      simp [fun v => (hpre_ex v).symm]
  rw [hden, div_eq_mul_inv, inv_inv]
  calc gpvJointDist concreteD A' (u, e) * 4 ≤ (256 : ℝ≥0∞)⁻¹ * 4 := mul_le_mul' hnum le_rfl
    _ = ((64 : ℝ≥0∞)⁻¹ * (4 : ℝ≥0∞)⁻¹) * 4 := by
        rw [show (256 : ℝ≥0∞) = 64 * 4 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    _ = ((1 / 64 : ℝ≥0) : ℝ≥0∞) := by
        rw [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one,
          ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_ofNat, one_div]

private theorem witness_concrete_euf_cma_to_sis :
    Game.succProbability (ROMSignature.eufCmaGame
      (gpvSigScheme concreteTrapdoor (Fin 2) 4 3) sampleConcreteForger) ≤
      gpvSisProb 3 concreteD sampleConcreteForger + (7 / 16 : ℝ≥0) ∧
      (7 / 16 : ℝ≥0) < 1 := by
  have hpre : ∀ keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support, ∀ u,
      CloseTo (ProbComp.eval (concreteTrapdoor.samplePre keys.2 u))
        (gpvCondPre concreteD keys.1 u) 0 := by
    intro keys hkeys u
    supp_cases hkeys [concreteTrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
    have heq : ProbComp.eval (concreteTrapdoor.samplePre (concreteRepair A) u) =
        gpvCondPre concreteD (concreteRepair A) u := by
      rw [gpvCondPre, concreteJoint_eq _ (concreteRepair_hasUnit A)]
      exact (PMF.conditionalSnd_bind_pair (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
        (fun u' => ProbComp.eval (concreteTrapdoor.samplePre (concreteRepair A) u')) u
        (PMF.mem_support_uniformOfFintype u)).symm
    rw [heq]
    exact CloseTo.refl _
  have hsyn : ∀ keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 2)))
        (gpvSyndromeDist concreteD keys.1) 0 := by
    intro keys hkeys
    supp_cases hkeys [concreteTrapdoor, LWE.eval_sampleMatrix] with ⟨A, -, rfl⟩
    rw [concreteSyndrome_eq_uniform A]
    exact CloseTo.refl _
  have hbound :=
    gpv_euf_cma_to_sis concreteTrapdoor concreteTrapdoor_short concreteD concreteD_bounded
      sampleConcreteForger sampleConcreteForger_callBounded concreteTrapdoor_hkey hpre hsyn
      concreteD_hpmax
  have hnum_eq :
      (1 / 16 : ℝ≥0) + ((1 : ℕ) : ℝ≥0) * 0 + ((1 + 1 : ℕ) : ℝ≥0) * 0 +
        ((1 * (1 + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 4 +
        max (1 / 64 : ℝ≥0) ((2 : ℝ≥0) ^ (2 * 1))⁻¹ = (7 / 16 : ℝ≥0) := by
    rw [max_eq_right (by rw [← NNReal.coe_le_coe]; push_cast; norm_num), ← NNReal.coe_inj]
    push_cast
    norm_num
  refine ⟨hbound.trans_eq ?_, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num⟩
  rw [add_assoc (gpvSisProb 3 concreteD sampleConcreteForger),
    add_assoc (gpvSisProb 3 concreteD sampleConcreteForger),
    add_assoc (gpvSisProb 3 concreteD sampleConcreteForger),
    add_assoc (gpvSisProb 3 concreteD sampleConcreteForger), hnum_eq]
