/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.GPVSignature
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases

/-!
# Checked witnesses for idealized GPV salted hash-and-sign signatures

Exercises:
* Concrete Euclidean norm bound `gpvSIS_norm_le` for a nontrivial `SIS.IsSolution` in the
  non-trivial SIS regime `2 * bound < 2 ^ w` (and refutation of the trivial `2 ^ w` vector);
* Completeness `gpvSigSchemeIdeal_correct` of `gpvSigSchemeIdeal` instantiated with
  `concreteTrapdoor`;
* A concrete `(n = 1, m = 6, w = 3, bound = 3, lam = 4)` trapdoor (`2 * bound = 6 < 8 = 2 ^ w`),
  bounded preimage distribution `concreteD` with uniform syndrome (`ε_pre = ε_syn = 0`), and a
  `(1, 1)`-call-bounded `ROMSignature.Forger` making one signing query (`0 : Fin 2`) and one
  hash query (`1 : Fin 2`) and winning `eufCmaGame` with probability `1`, forcing
  `2 / 3 ≤ gpvSisProb 3 concreteD sampleConcreteForger` with total additive error `< 1 / 3 < 1`;
* Ordinary-import unfolding of `@[expose]` definitions `gpvSisProb` and `gpvSisSolver`
  (`witness_gpvSisProb_unfold`).
-/

set_option linter.privateModule false

open Cslib Cslib.Crypto Cslib.Crypto.GPVSignature
open Cslib.Crypto.DualRegev Cslib.Crypto.Protocols Cslib.Probability
open scoped ENNReal NNReal

private theorem witness_sis_norm_le :
    let A : Matrix (Fin 1) (Fin 3) (ZMod (2 ^ 3)) := Matrix.of ![![1, 1, 1]]
    let z : Fin 3 → ℤ := ![2, -2, 0]
    SIS.IsSolution A (2 * 2) z ∧
      ¬ SIS.IsSolution A (2 * 2) (Pi.single 0 ((2 ^ 3 : ℕ) : ℤ)) ∧
      ‖WithLp.toLp 2 (fun i => (z i : ℝ))‖ ≤ 2 * (Real.sqrt 3 * (2 : ℕ)) := by
  intro A z
  have hne : z ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [z] at h0
  have hinf : ∀ i, |z i| ≤ (2 * 2 : ℕ) := by
    intro i
    fin_cases i <;> decide
  have hker : InKernelLattice A z := by
    ext i
    fin_cases i
    simp [A, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hsol : SIS.IsSolution A (2 * 2) z := ⟨hne, hinf, hker⟩
  have htriv : ¬ SIS.IsSolution A (2 * 2) (Pi.single 0 ((2 ^ 3 : ℕ) : ℤ)) := by
    intro h
    have h0 := h.2.1 0
    simp at h0
  exact ⟨hsol, htriv, gpvSIS_norm_le (w := 3) hsol⟩

private def concreteIntOf (v : Fin 6 → Fin 4) : Fin 6 → ℤ :=
  fun i => (v i : ℤ)

private theorem concreteIntOf_bounded (v : Fin 6 → Fin 4) (i : Fin 6) :
    (concreteIntOf v i).natAbs ≤ 3 := by
  simp only [concreteIntOf]
  omega

private theorem concreteIntOf_injective : Function.Injective concreteIntOf := by
  intro v₁ v₂ h
  funext i
  have hi := congr_fun h i
  simp only [concreteIntOf] at hi
  exact Fin.ext (by omega)

private noncomputable def concreteD : PMF (Fin 6 → ℤ) :=
  (PMF.uniformOfFintype (Fin 6 → Fin 4)).map concreteIntOf

private theorem concreteD_bounded : ∀ e ∈ concreteD.support, ∀ i, (e i).natAbs ≤ 3 := by
  intro e he i
  obtain ⟨v, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp he
  exact concreteIntOf_bounded v i

private def concreteGood (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) : Prop :=
  (∃ i : Fin 6, (A i 0).val % 2 = 1) ∧ (∃ j : Fin 6, A j 0 ≠ 0 ∧ (A j 0).val % 2 = 0)

private instance : DecidablePred concreteGood := fun A =>
  inferInstanceAs (Decidable ((∃ i : Fin 6, (A i 0).val % 2 = 1) ∧
    (∃ j : Fin 6, A j 0 ≠ 0 ∧ (A j 0).val % 2 = 0)))

private def fixedGoodA : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) :=
  Matrix.of ![![1], ![2], ![0], ![0], ![0], ![0]]

private theorem fixedGoodA_good : concreteGood fixedGoodA := by
  decide

private def pickGoodA (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :
    Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) :=
  if concreteGood A then A else fixedGoodA

private theorem pickGoodA_good (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :
    concreteGood (pickGoodA A) := by
  unfold pickGoodA
  split_ifs with h
  · exact h
  · exact fixedGoodA_good

private theorem card_pair_syndrome_param (a₀ : ZMod (2 ^ 3)) (ha₀ : a₀.val % 2 = 1)
    (a₁ : ZMod (2 ^ 3)) (ha₁_ne : a₁ ≠ 0) (ha₁_even : a₁.val % 2 = 0) (c : ZMod (2 ^ 3)) :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      (p.1.val : ZMod (2 ^ 3)) * a₀ + (p.2.val : ZMod (2 ^ 3)) * a₁ = c).card = 2 := by
  have h : ∀ a₀ a₁ c : ZMod (2 ^ 3),
      a₀.val % 2 = 1 → a₁ ≠ 0 → a₁.val % 2 = 0 →
      (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        (p.1.val : ZMod (2 ^ 3)) * a₀ + (p.2.val : ZMod (2 ^ 3)) * a₁ = c).card = 2 := by
    decide +kernel
  exact h a₀ a₁ c ha₀ ha₁_ne ha₁_even

private def concreteSumEquiv {i₀ i₁ : Fin 6} (hi₀₁ : i₀ ≠ i₁) :
    Fin 2 ⊕ {i : Fin 6 // i ≠ i₀ ∧ i ≠ i₁} ≃ Fin 6 where
  toFun
    | .inl 0 => i₀
    | .inl 1 => i₁
    | .inr j => j.val
  invFun i :=
    if h0 : i = i₀ then .inl 0 else if h1 : i = i₁ then .inl 1 else .inr ⟨i, h0, h1⟩
  left_inv := by
    rintro (k | j)
    · fin_cases k <;> simp [hi₀₁.symm]
    · simp [j.property.1, j.property.2]
  right_inv i := by
    by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁ <;> simp [h0, h1, hi₀₁.symm]

private def concreteVecEquiv {i₀ i₁ : Fin 6} (hi₀₁ : i₀ ≠ i₁) :
    (Fin 6 → Fin 4) ≃ (Fin 4 × Fin 4) × ({i : Fin 6 // i ≠ i₀ ∧ i ≠ i₁} → Fin 4) where
  toFun v := ((v i₀, v i₁), fun j => v j.val)
  invFun
    | ⟨⟨a, b⟩, r⟩, i =>
      if h0 : i = i₀ then a else if h1 : i = i₁ then b else r ⟨i, h0, h1⟩
  left_inv v := funext fun i => by
    by_cases h0 : i = i₀ <;> by_cases h1 : i = i₁ <;> simp [h0, h1, hi₀₁.symm]
  right_inv
    | ⟨⟨_, _⟩, _⟩ =>
      Prod.ext (Prod.ext (by simp) (by simp [hi₀₁.symm]))
        (funext fun j => by simp [j.property.1, j.property.2])

private theorem concreteSyndrome_sum_split {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    {i₀ i₁ : Fin 6} (hi₀₁ : i₀ ≠ i₁) (v : Fin 6 → Fin 4) :
    (gpvSyndromeOf A (concreteIntOf v)) 0 =
      ((v i₀).val : ZMod (2 ^ 3)) * A i₀ 0 + ((v i₁).val : ZMod (2 ^ 3)) * A i₁ 0 +
        ∑ j : {i : Fin 6 // i ≠ i₀ ∧ i ≠ i₁},
          ((v j.val).val : ZMod (2 ^ 3)) * A j.val 0 := by
  let eSum := concreteSumEquiv hi₀₁
  simp only [gpvSyndromeOf, castVector, concreteIntOf, Matrix.vecMul, dotProduct,
    Int.cast_natCast]
  rw [← Fintype.sum_equiv eSum
    (fun s => (((v (eSum s)).val : ℕ) : ZMod (2 ^ 3)) * A (eSum s) 0)
    (fun i => (((v i).val : ℕ) : ZMod (2 ^ 3)) * A i 0) (fun _ => rfl)]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [eSum, concreteSumEquiv, add_assoc]

private theorem concreteSyndrome_fiber_card {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) (u : Fin 1 → ZMod (2 ^ 3)) :
    (Finset.univ.filter fun v : Fin 6 → Fin 4 =>
      gpvSyndromeOf A (concreteIntOf v) = u).card = 512 := by
  classical
  obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁_ne, hi₁_even⟩⟩ := hA
  have hi₀₁ : i₀ ≠ i₁ := by
    rintro rfl
    omega
  let rest := {i : Fin 6 // i ≠ i₀ ∧ i ≠ i₁}
  have hcard_rest : Fintype.card rest = 4 := by
    have hc := Fintype.card_congr (concreteSumEquiv hi₀₁)
    simp only [Fintype.card_sum, Fintype.card_fin] at hc
    change 2 + Fintype.card rest = 6 at hc
    omega
  let eVec := concreteVecEquiv hi₀₁
  let tgt : (rest → Fin 4) → ZMod (2 ^ 3) := fun r =>
    u 0 - ∑ j : rest, ((r j).val : ZMod (2 ^ 3)) * A j.val 0
  let qFib : (Fin 4 × Fin 4) × (rest → Fin 4) → Prop := fun x =>
    (x.1.1.val : ZMod (2 ^ 3)) * A i₀ 0 + (x.1.2.val : ZMod (2 ^ 3)) * A i₁ 0 = tgt x.2
  have hiff (v : Fin 6 → Fin 4) :
      gpvSyndromeOf A (concreteIntOf v) = u ↔ qFib (eVec v) := by
    rw [funext_iff, Fin.forall_fin_one, concreteSyndrome_sum_split hi₀₁ v]
    simp only [qFib, eVec, concreteVecEquiv, tgt, Equiv.coe_fn_mk, eq_sub_iff_add_eq]
    rfl
  let eFib1 :
      {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} ≃
        {x : (Fin 4 × Fin 4) × (rest → Fin 4) // qFib x} :=
    eVec.subtypeEquiv hiff
  let eFib2 :
      {x : (Fin 4 × Fin 4) × (rest → Fin 4) // qFib x} ≃
        Σ r : rest → Fin 4, {p : Fin 4 × Fin 4 //
          (p.1.val : ZMod (2 ^ 3)) * A i₀ 0 + (p.2.val : ZMod (2 ^ 3)) * A i₁ 0 = tgt r} :=
    { toFun := fun x => ⟨x.val.2, ⟨x.val.1, x.property⟩⟩
      invFun := fun ⟨r, p⟩ => ⟨(p.val, r), p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr (eFib1.trans eFib2), Fintype.card_sigma]
  have hpair (r : rest → Fin 4) :
      Fintype.card {p : Fin 4 × Fin 4 //
        (p.1.val : ZMod (2 ^ 3)) * A i₀ 0 + (p.2.val : ZMod (2 ^ 3)) * A i₁ 0 = tgt r} = 2 := by
    rw [Fintype.card_subtype]
    exact card_pair_syndrome_param (A i₀ 0) hi₀ (A i₁ 0) hi₁_ne hi₁_even (tgt r)
  simp only [hpair, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
    Fintype.card_fin, hcard_rest]
  norm_num

private theorem concreteGood_surjective {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) (u : Fin 1 → ZMod (2 ^ 3)) :
    Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} := by
  have hcard := concreteSyndrome_fiber_card hA u
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun v : Fin 6 → Fin 4 =>
      gpvSyndromeOf A (concreteIntOf v) = u).card)
  exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩⟩

private theorem concreteSyndrome_eq_uniform {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) :
    gpvSyndromeDist concreteD A = PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 3)) := by
  have hmap : gpvSyndromeDist concreteD A =
      (PMF.uniformOfFintype (Fin 6 → Fin 4)).map fun v => gpvSyndromeOf A (concreteIntOf v) := by
    simp only [gpvSyndromeDist, gpvJointDist, concreteD, PMF.map_comp]
    rfl
  rw [hmap]
  ext u
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (((Finset.univ.filter fun v : Fin 6 → Fin 4 =>
      u = gpvSyndromeOf A (concreteIntOf v)).card : ℕ) : ℝ≥0∞) = 512 := by
    rw [show (Finset.univ.filter fun v : Fin 6 → Fin 4 =>
        u = gpvSyndromeOf A (concreteIntOf v)).card = 512 from by
      simpa only [eq_comm] using concreteSyndrome_fiber_card hA u]
    norm_num
  have hcard4 : (Fintype.card (Fin 6 → Fin 4) : ℝ≥0∞) = 4096 := by norm_num
  have hcard8 : (Fintype.card (Fin 1 → ZMod (2 ^ 3)) : ℝ≥0∞) = 8 := by simp [ZMod.card]
  rw [hfilt, hcard4, hcard8]
  rw [show (4096 : ℝ≥0∞) = 512 * 8 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

open Classical in
private noncomputable def concreteTrapdoor :
    DualRegev.GPVTrapdoor 1 6 3 {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) // concreteGood A} where
  trapGen := do
    let A ← ProbComp.uniform (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))
    let A' := pickGoodA A
    return (A', ⟨A', pickGoodA_good A⟩)
  samplePre := fun ⟨A, hA⟩ u =>
    have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} :=
      concreteGood_surjective hA u
    (fun v : {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} =>
        concreteIntOf v.val) <$>
      ProbComp.uniform {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u}

private theorem concreteTrapdoor_trapGen_good
    {keys : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) ×
      {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) // concreteGood A}}
    (hkeys : keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support) :
    keys.2.val = keys.1 ∧ concreteGood keys.1 := by
  simp only [concreteTrapdoor, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨A, _, rfl⟩ := hkeys
  exact ⟨rfl, pickGoodA_good A⟩

private theorem concreteTrapdoor_short : concreteTrapdoor.SamplesShortPreimages 3 := by
  intro keys hkeys u e he
  obtain ⟨hEq, hgood⟩ := concreteTrapdoor_trapGen_good hkeys
  rcases keys with ⟨A, ⟨A', hA'⟩⟩
  simp only at hEq
  subst hEq
  have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf A' (concreteIntOf v) = u} :=
    concreteGood_surjective hA' u
  simp only [concreteTrapdoor, ProbComp.eval_map, ProbComp.eval_uniform,
    PMF.mem_support_map_iff] at he
  obtain ⟨v, _, rfl⟩ := he
  exact ⟨v.property, fun i => concreteIntOf_bounded v.val i⟩

private theorem witness_gpvSig_correct :
    (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3).Correct :=
  gpvSigSchemeIdeal_correct concreteTrapdoor concreteTrapdoor_short

private theorem concreteCondPre_apply {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) (u : Fin 1 → ZMod (2 ^ 3)) (e : Fin 6 → ℤ) :
    gpvCondPre concreteD A u e =
      if ∃ v : Fin 6 → Fin 4, concreteIntOf v = e ∧ gpvSyndromeOf A e = u then
        (512 : ℝ≥0∞)⁻¹
      else 0 := by
  have hu : u ∈ (gpvSyndromeDist concreteD A).support := by
    rw [concreteSyndrome_eq_uniform hA]
    exact PMF.mem_support_uniformOfFintype u
  rw [gpvCondPre, PMF.conditionalSnd_apply (gpvJointDist concreteD A) u hu]
  change (gpvJointDist concreteD A) (u, e) / (gpvSyndromeDist concreteD A) u = _
  rw [concreteSyndrome_eq_uniform hA, PMF.uniformOfFintype_apply]
  have hjoint : gpvJointDist concreteD A =
      (PMF.uniformOfFintype (Fin 6 → Fin 4)).map fun v =>
        (gpvSyndromeOf A (concreteIntOf v), concreteIntOf v) := by
    simp only [gpvJointDist, concreteD, PMF.map_comp]
    rfl
  rw [hjoint, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply]
  have hcard4 : (Fintype.card (Fin 6 → Fin 4) : ℝ≥0∞) = 4096 := by norm_num
  have hcard8 : (Fintype.card (Fin 1 → ZMod (2 ^ 3)) : ℝ≥0∞) = 8 := by simp [ZMod.card]
  rw [hcard4, hcard8]
  by_cases h : ∃ v : Fin 6 → Fin 4, concreteIntOf v = e ∧ gpvSyndromeOf A e = u
  · simp only [h, ↓reduceIte]
    obtain ⟨v₀, rfl, hsyn⟩ := h
    rw [Finset.sum_eq_single v₀]
    · simp only [hsyn, ↓reduceIte, div_eq_mul_inv, inv_inv]
      rw [show (4096 : ℝ≥0∞) = 8 * 512 by norm_num,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        mul_comm (8 : ℝ≥0∞)⁻¹, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
        mul_one]
    · intro v _ hne
      have hne' : concreteIntOf v₀ ≠ concreteIntOf v :=
        concreteIntOf_injective.ne hne.symm
      simp [hne']
    · intro hmem
      exact (hmem (Finset.mem_univ v₀)).elim
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    · simp
    · intro v _
      by_cases heq : (u, e) = (gpvSyndromeOf A (concreteIntOf v), concreteIntOf v)
      · obtain ⟨hu_eq, he_eq⟩ := Prod.mk.inj heq
        exact (h ⟨v, he_eq.symm, by rw [he_eq, ← hu_eq]⟩).elim
      · simp [heq]

open Classical in
private theorem concreteSamplePre_apply {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) (u : Fin 1 → ZMod (2 ^ 3)) (e : Fin 6 → ℤ) :
    ProbComp.eval (concreteTrapdoor.samplePre ⟨A, hA⟩ u) e =
      if ∃ v : Fin 6 → Fin 4, concreteIntOf v = e ∧ gpvSyndromeOf A e = u then
        (512 : ℝ≥0∞)⁻¹
      else 0 := by
  have : Nonempty {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} :=
    concreteGood_surjective hA u
  dsimp only [concreteTrapdoor]
  rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_apply, tsum_fintype]
  have hcard : Fintype.card {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} = 512 := by
    rw [Fintype.card_subtype]
    convert concreteSyndrome_fiber_card hA u
  simp only [PMF.uniformOfFintype_apply, hcard]
  by_cases h : ∃ v : Fin 6 → Fin 4, concreteIntOf v = e ∧ gpvSyndromeOf A e = u
  · simp only [h, ↓reduceIte]
    obtain ⟨v₀, rfl, hsyn⟩ := h
    let v₀' : {v : Fin 6 → Fin 4 // gpvSyndromeOf A (concreteIntOf v) = u} := ⟨v₀, hsyn⟩
    rw [Finset.sum_eq_single v₀']
    · simp [v₀']
    · intro v _ hne
      have hne' : concreteIntOf v₀'.val ≠ concreteIntOf v.val :=
        concreteIntOf_injective.ne (fun heq => hne (Subtype.ext heq.symm))
      simp [v₀', hne']
    · intro hmem
      exact (hmem (Finset.mem_univ v₀')).elim
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases heq : e = concreteIntOf v.val
    · exact (h ⟨v.val, heq.symm, heq ▸ v.property⟩).elim
    · simp [heq]

open Classical in
private theorem concrete_hpre
    {keys : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) ×
      {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) // concreteGood A}}
    (hkeys : keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support)
    (u : Fin 1 → ZMod (2 ^ 3)) :
    CloseTo (ProbComp.eval (concreteTrapdoor.samplePre keys.2 u))
      (gpvCondPre concreteD keys.1 u) 0 := by
  obtain ⟨hEq, _⟩ := concreteTrapdoor_trapGen_good hkeys
  rcases keys with ⟨A, ⟨A', hA'⟩⟩
  simp only at hEq
  subst hEq
  have heq :
      ProbComp.eval (concreteTrapdoor.samplePre ⟨A', hA'⟩ u) = gpvCondPre concreteD A' u := by
    ext e
    rw [concreteSamplePre_apply hA', concreteCondPre_apply hA']
  rw [heq]
  exact CloseTo.refl _

private theorem concreteD_hpmax
    {keys : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) ×
      {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)) // concreteGood A}}
    (hkeys : keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support)
    (u : Fin 1 → ZMod (2 ^ 3)) (e : Fin 6 → ℤ) :
    gpvCondPre concreteD keys.1 u e ≤ (((512 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨_, hgood⟩ := concreteTrapdoor_trapGen_good hkeys
  rw [concreteCondPre_apply hgood]
  split_ifs <;> simp [ENNReal.coe_inv]

private def concreteBadSet : Finset (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :=
  Finset.univ.filter fun A => ¬ concreteGood A

private theorem concreteBadSet_card_le : concreteBadSet.card ≤ 19721 := by
  let badNoOdd : Finset (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :=
    Finset.univ.filter fun A => ∀ i, (A i 0).val % 2 ≠ 1
  let badNoEven : Finset (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) :=
    Finset.univ.filter fun A => ∀ i, ¬ (A i 0 ≠ 0 ∧ (A i 0).val % 2 = 0)
  have hsub : concreteBadSet ⊆ badNoOdd ∪ badNoEven := by
    intro A hA
    have hnot : ¬ ((∃ i : Fin 6, (A i 0).val % 2 = 1) ∧
        (∃ j : Fin 6, A j 0 ≠ 0 ∧ (A j 0).val % 2 = 0)) :=
      (Finset.mem_filter.mp hA).2
    rw [not_and_or, not_exists, not_exists] at hnot
    rcases hnot with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ A, h⟩)
  have hnoOdd : badNoOdd.card ≤ 4096 := by
    have h4 : Fintype.card {z : ZMod (2 ^ 3) // z.val % 2 ≠ 1} = 4 := by decide
    let f : ↥badNoOdd → Fin 6 → {z : ZMod (2 ^ 3) // z.val % 2 ≠ 1} :=
      fun A i => ⟨A.val i 0, (Finset.mem_filter.mp A.property).2 i⟩
    have hinj : Function.Injective f := fun A B hAB => Subtype.ext <| by
      ext i j
      fin_cases j
      exact congrArg Subtype.val (congr_fun hAB i)
    calc badNoOdd.card = Fintype.card ↥badNoOdd := (Fintype.card_coe badNoOdd).symm
      _ ≤ Fintype.card (Fin 6 → {z : ZMod (2 ^ 3) // z.val % 2 ≠ 1}) :=
          Fintype.card_le_of_injective f hinj
      _ = 4096 := by
          rw [Fintype.card_fun, Fintype.card_fin, h4]
          norm_num
  have hnoEven : badNoEven.card ≤ 15625 := by
    have h5 : Fintype.card {z : ZMod (2 ^ 3) // ¬ (z ≠ 0 ∧ z.val % 2 = 0)} = 5 := by decide
    let f : ↥badNoEven → Fin 6 → {z : ZMod (2 ^ 3) // ¬ (z ≠ 0 ∧ z.val % 2 = 0)} :=
      fun A i => ⟨A.val i 0, (Finset.mem_filter.mp A.property).2 i⟩
    have hinj : Function.Injective f := fun A B hAB => Subtype.ext <| by
      ext i j
      fin_cases j
      exact congrArg Subtype.val (congr_fun hAB i)
    calc badNoEven.card = Fintype.card ↥badNoEven := (Fintype.card_coe badNoEven).symm
      _ ≤ Fintype.card (Fin 6 → {z : ZMod (2 ^ 3) // ¬ (z ≠ 0 ∧ z.val % 2 = 0)}) :=
          Fintype.card_le_of_injective f hinj
      _ = 15625 := by
          rw [Fintype.card_fun, Fintype.card_fin, h5]
          norm_num
  calc concreteBadSet.card ≤ (badNoOdd ∪ badNoEven).card := Finset.card_le_card hsub
    _ ≤ badNoOdd.card + badNoEven.card := Finset.card_union_le _ _
    _ ≤ 19721 := by omega

private theorem concreteTrapdoor_hkey :
    CloseTo ((ProbComp.eval concreteTrapdoor.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))))
      ((19721 / 262144 : ℝ≥0) : ℝ≥0∞) := by
  have hfst : (ProbComp.eval concreteTrapdoor.trapGen).map Prod.fst =
      (PMF.uniformOfFintype (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))).map pickGoodA := by
    simp only [concreteTrapdoor, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbComp.eval_uniform, PMF.map_bind, PMF.pure_map]
    rfl
  rw [hfst, ENNReal.coe_div (by norm_num), Game.closeTo_iff_forall_coe_advantage_map_le]
  intro f
  rw [← ENNReal.coe_div (by norm_num), ENNReal.coe_le_coe]
  have hagree : ∀ A, A ∉ concreteBadSet →
      PMF.pure (f (pickGoodA A)) = PMF.pure (f A) := by
    intro A hA
    have hgood : concreteGood A := by
      by_contra hneg
      exact hA (Finset.mem_filter.mpr ⟨Finset.mem_univ A, hneg⟩)
    simp [pickGoodA, hgood]
  have hadv := Game.advantage_bind_uniformOfFintype_of_notMem_le concreteBadSet
    (fun A => PMF.pure (f (pickGoodA A))) (fun A => PMF.pure (f A)) hagree
  have hL : ((PMF.uniformOfFintype (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))).map pickGoodA).map f =
      (PMF.uniformOfFintype _).bind fun A => PMF.pure (f (pickGoodA A)) := by
    rw [PMF.map_comp]
    rfl
  have hR : (PMF.uniformOfFintype (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))).map f =
      (PMF.uniformOfFintype _).bind fun A => PMF.pure (f A) := rfl
  rw [← hL, ← hR] at hadv
  have hcard : (Fintype.card (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) : ℝ≥0) = 262144 := by
    rw [Fintype.card_congr
      (Matrix.of (α := ZMod (2 ^ 3)) (m := Fin 6) (n := Fin 1)).symm,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
    norm_num
  refine hadv.trans ?_
  rw [hcard]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr concreteBadSet_card_le) zero_le

open Classical in
private noncomputable def concreteSolve (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))
    (u : Fin 1 → ZMod (2 ^ 3)) : Fin 6 → ℤ :=
  if hA : concreteGood A then
    concreteIntOf (Classical.choice (concreteGood_surjective hA u)).val
  else 0

private theorem concreteSolve_syndrome {A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))}
    (hA : concreteGood A) (u : Fin 1 → ZMod (2 ^ 3)) :
    gpvSyndromeOf A (concreteSolve A u) = u := by
  simp only [concreteSolve, hA, ↓reduceDIte]
  exact (Classical.choice (concreteGood_surjective hA u)).property

private theorem concreteSolve_bounded (A : Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3)))
    (u : Fin 1 → ZMod (2 ^ 3)) (i : Fin 6) :
    (concreteSolve A u i).natAbs ≤ 3 := by
  by_cases hA : concreteGood A
  · simp only [concreteSolve, hA, ↓reduceDIte]
    exact concreteIntOf_bounded _ i
  · simp [concreteSolve, hA]

private noncomputable def sampleConcreteForger :
    ROMSignature.Forger (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) (Fin 2) (GPVSig 6 4)
      (Fin 2 × GPVSalt 4) (Fin 1 → ZMod (2 ^ 3)) where
  Coins := Unit
  coins := PMF.pure ()
  forge A _ := do
    let _ ← OracleComp.query
      (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 6 4)
        (Fin 1 → ZMod (2 ^ 3)))
      (.inl (0 : Fin 2))
    let u ← OracleComp.query
      (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 6 4)
        (Fin 1 → ZMod (2 ^ 3)))
      (.inr ((1 : Fin 2), fun _ => false))
    return (1, (fun _ => false, concreteSolve A u))

private theorem sampleConcreteForger_callBounded : sampleConcreteForger.CallBounded 1 1 := by
  intro A _
  dsimp only [sampleConcreteForger]
  let q₁ : Fin 2 ⊕ Fin 2 × GPVSalt 4 := .inl 0
  let q₂ : Fin 2 ⊕ Fin 2 × GPVSalt 4 := .inr ((1 : Fin 2), fun _ => false)
  constructor
  · refine ((OracleComp.IsCostBounded.query
        (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 6 4)
          (Fin 1 → ZMod (2 ^ 3)))
        (cost := ROMSignature.signingCost) q₁).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query
          (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 6 4)
            (Fin 1 → ZMod (2 ^ 3)))
          (cost := ROMSignature.signingCost) q₂)).mono
      (by simp [ROMSignature.signingCost, q₁, q₂])
  · refine ((OracleComp.IsCostBounded.query
        (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 6 4)
          (Fin 1 → ZMod (2 ^ 3)))
        (cost := ROMSignature.hashCost) q₁).bind fun _ =>
      (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (OracleComp.IsCostBounded.query
          (spec := ROMSignature.ForgerSpec (Fin 2) (Fin 2 × GPVSalt 4) (GPVSig 6 4)
            (Fin 1 → ZMod (2 ^ 3)))
          (cost := ROMSignature.hashCost) q₂)).mono
      (by simp [ROMSignature.hashCost, q₁, q₂])

private theorem mem_support_eufCmaGame_sampleConcreteForger {b : Bool}
    (hb : b ∈ (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
      sampleConcreteForger).support) : b = true := by
  unfold ROMSignature.eufCmaGame at hb
  simp only [gpvSigSchemeIdeal, sampleConcreteForger, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.pure_bind] at hb
  supp_cases hb with ⟨keys, hkeys, forged, hforged, verified, hverified, rfl⟩
  have hgood : concreteGood keys.1 := (concreteTrapdoor_trapGen_good hkeys).2
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure] at hforged
  supp_cases hforged with ⟨⟨_sig0, st1⟩, hq1, ⟨u, st2⟩, hq2, rfl⟩
  supp_cases hq1 [ROMSignature.handler] with ⟨coins0, _, signed0, _, heq1⟩
  obtain ⟨_, rfl⟩ := heq1
  supp_cases hq2 [ROMSignature.handler] with ⟨ans, hans, heq2⟩
  obtain ⟨rfl, rfl⟩ := heq2
  have hlookup : ans.2.lookup ((1 : Fin 2), fun _ : Fin 4 => false) = some ans.1 := by
    cases hloc : signed0.2.lookup ((1 : Fin 2), fun _ : Fin 4 => false) <;>
      supp_cases hans [ROMSignature.oracle, memoize, hloc]
    · simp
    · exact hloc
  simp only [OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
    OracleComp.run_interpret_pure, ROMSignature.oracle, memoize, hlookup,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind,
    PMF.mem_support_pure_iff] at hverified
  subst hverified
  simp [concreteSolve_syndrome hgood, concreteSolve_bounded]

private theorem sampleConcreteForger_succProbability_eq_one :
    Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
      sampleConcreteForger) = 1 := by
  let g := ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
    sampleConcreteForger
  have hfalse : g false = 0 :=
    (PMF.apply_eq_zero_iff g false).mpr fun h =>
      Bool.false_ne_true (mem_support_eufCmaGame_sampleConcreteForger h)
  have hsum := PMF.apply_true_add_apply_false g
  rw [hfalse, add_zero] at hsum
  simp [Game.succProbability, g, hsum]

private theorem witness_concrete_euf_cma_to_sis :
    2 * 3 < 2 ^ 3 ∧
      (∀ A : Matrix (Fin 1) (Fin 6) (ZMod (2 ^ 3)),
        ¬ SIS.IsSolution A (2 * 3) (Pi.single 0 ((2 ^ 3 : ℕ) : ℤ))) ∧
      (1 : ℝ≥0) / 3 <
        Game.succProbability
          (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
            sampleConcreteForger) ∧
      (1 : ℝ≥0) / 3 < (1 : ℝ≥0) ∧
      (2 : ℝ≥0) / 3 ≤ gpvSisProb 3 concreteD sampleConcreteForger ∧
      Game.succProbability
        (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
          sampleConcreteForger) ≤
        gpvSisProb 3 concreteD sampleConcreteForger + (1 : ℝ≥0) / 3 := by
  have htriv : ∀ A : Matrix (Fin 1) (Fin 6) (ZMod (2 ^ 3)),
      ¬ SIS.IsSolution A (2 * 3) (Pi.single 0 ((2 ^ 3 : ℕ) : ℤ)) := fun A h => by
    have h0 := h.2.1 0
    simp at h0
  have hsyn : ∀ keys ∈ (ProbComp.eval concreteTrapdoor.trapGen).support,
      CloseTo (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ 3)))
        (gpvSyndromeDist concreteD keys.1) 0 := fun _ hkeys => by
    rw [concreteSyndrome_eq_uniform (concreteTrapdoor_trapGen_good hkeys).2]
    exact CloseTo.refl _
  have hred := gpv_ideal_euf_cma_to_sis (n := 1) (m := 6) (w := 3) (lam := 4) (bound := 3)
    (q_s := 1) (q_h := 1) (p_max := (512 : ℝ≥0)⁻¹) concreteTrapdoor concreteTrapdoor_short
    concreteD concreteD_bounded sampleConcreteForger sampleConcreteForger_callBounded
    concreteTrapdoor_hkey (fun _ hkeys u => concrete_hpre hkeys u) hsyn
    (fun _ hkeys u e => concreteD_hpmax hkeys u e)
  have hmax : ((512 : ℝ≥0)⁻¹ : ℝ≥0) ≤ ((2 : ℝ≥0) ^ (3 * 1))⁻¹ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have herr : (19721 / 262144 : ℝ≥0) + ((1 : ℕ) : ℝ≥0) * 0 + ((1 + 1 : ℕ) : ℝ≥0) * 0 +
      ((1 * (1 + 1) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ 4 +
      max ((512 : ℝ≥0)⁻¹) ((2 : ℝ≥0) ^ (3 * 1))⁻¹ ≤ (1 : ℝ≥0) / 3 := by
    rw [max_eq_right hmax, ← NNReal.coe_le_coe]
    push_cast
    norm_num
  have hbound :
      Game.succProbability (ROMSignature.eufCmaGame (gpvSigSchemeIdeal concreteTrapdoor (Fin 2) 4 3)
        sampleConcreteForger) ≤
      gpvSisProb 3 concreteD sampleConcreteForger + (1 : ℝ≥0) / 3 :=
    le_trans (by simpa only [add_assoc] using hred) (add_le_add le_rfl herr)
  have hsucc := sampleConcreteForger_succProbability_eq_one
  have hsis : (2 : ℝ≥0) / 3 ≤ gpvSisProb 3 concreteD sampleConcreteForger := by
    have hb' := hbound
    rw [hsucc, ← NNReal.coe_le_coe] at hb'
    rw [← NNReal.coe_le_coe]
    push_cast at hb' ⊢
    linarith
  refine ⟨by decide, htriv, ?_, by norm_num, hsis, hbound⟩
  rw [hsucc]
  norm_num

private theorem witness_gpvSisProb_unfold :
    (2 : ℝ≥0) / 3 ≤
      Game.succProbability (do
        let A_sis ← PMF.uniformOfFintype (Matrix (Fin 1) (Fin 6) (ZMod (2 ^ 3)))
        let z ← gpvSisSolver concreteD sampleConcreteForger A_sis
        return decide (SIS.IsSolution A_sis (2 * 3) z)) ∧
      (∀ A_sis : Matrix (Fin 1) (Fin 6) (ZMod (2 ^ 3)),
        let zeroForger : ROMSignature.Forger (Matrix (Fin 6) (Fin 1) (ZMod (2 ^ 3))) (Fin 2)
            (GPVSig 6 4) (Fin 2 × GPVSalt 4) (Fin 1 → ZMod (2 ^ 3)) :=
          { Coins := Unit, coins := PMF.pure (),
            forge := fun _ _ => pure (0, (fun _ => false, 0)) }
        gpvSisSolver concreteD zeroForger A_sis = PMF.pure 0) := by
  have hprob := witness_concrete_euf_cma_to_sis.2.2.2.2.1
  unfold gpvSisProb at hprob
  refine ⟨hprob, fun A_sis => ?_⟩
  unfold gpvSisSolver
  simp [List.lookup]
