/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.SlideReductionBlocks
import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet

/-!
# Unimodular block lifts and prefix Gram-determinant invariants

This module proves the equivalence between `gramPrefixDet` and squared prefix `latticeDet`,
defines the unimodular block-lift operator `blockLift` and its specification `IsBlockUpdate`, and
establishes determinant-invariance, determinant-potential (`slideDetPotential`, `slidePotential`),
and polynomial dual-swap step bounds (`slideSwapCount_le`) used by blockwise slide reduction.

## Main definitions

* `Cslib.Algorithms.LatticeReduction.blockLift`: unimodular lift of a projected block basis.
* `Cslib.Algorithms.LatticeReduction.IsBlockUpdate`: invariant specification for in-place block
  updates on `[a .. a + l)`.
* `Cslib.Algorithms.LatticeReduction.slideDetPotential`,
  `Cslib.Algorithms.LatticeReduction.slidePotential`: determinant potentials (§2.3, §4).
* `Cslib.Algorithms.LatticeReduction.IsDualSwapStep`,
  `Cslib.Algorithms.LatticeReduction.slideSwapCount`: dual swap steps and step counter.

## Main results

* `Cslib.Algorithms.LatticeReduction.IsBlockUpdate.gramPrefixDet_eq_of_le`,
  `Cslib.Algorithms.LatticeReduction.IsBlockUpdate.gramPrefixDet_eq_of_ge`: prefix Gram-determinant
  preservation outside `[a .. a + l)`.
* `Cslib.Algorithms.LatticeReduction.slideDetPotential_ge_minNormalizedDet`: arbitrary-lattice
  positive lower bound via `minNormalizedDet`.
* `Cslib.Algorithms.LatticeReduction.dualSwapStep_of_blockUpdate`,
  `Cslib.Algorithms.LatticeReduction.IsDualSwapStep.slideDetPotential_lt`,
  `Cslib.Algorithms.LatticeReduction.slideSwapCount_le`: strict potential decrease and polynomial
  dual-swap step bound (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8).
-/

public section

namespace Cslib.Algorithms.LatticeReduction

open InnerProductSpace Module ZLattice
open scoped RealInnerProductSpace

section BlockLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Prefix Gram determinant equals squared lattice determinant of the prefix sublattice. -/
theorem gramPrefixDet_eq_latticeDet_sq {n m : ℕ} {b : Fin n → E}
    (hb : LinearIndependent ℝ b) (hm : m ≤ n) :
    gramPrefixDet b m =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range fun j : Fin m => b ⟨j, by omega⟩)) ^ 2 := by
  have hcongr : (fun j : Fin m => b ⟨j, by omega⟩) = projBlock b 0 m (by omega) :=
    (projBlock_zero b (show 0 + m ≤ n by omega)).symm
  rw [hcongr, latticeDet_span_projBlock hb, ← Finset.prod_pow, gramPrefixDet]
  refine Finset.prod_bij (fun (j : Fin n) hj => ⟨(j : ℕ), (Finset.mem_filter.1 hj).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun j _ => ⟨⟨j, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    fun j _ => congrArg (fun x => ‖gramSchmidt ℝ b x‖ ^ 2) (Fin.ext (by simp))

/-- Square root of prefix Gram determinant equals prefix sublattice determinant. -/
theorem sqrt_gramPrefixDet_eq_latticeDet {n m : ℕ} {b : Fin n → E}
    (hb : LinearIndependent ℝ b) (hm : m ≤ n) :
    Real.sqrt (gramPrefixDet b m) =
      ZLattice.latticeDet (Submodule.span ℤ (Set.range fun j : Fin m => b ⟨j, by omega⟩)) := by
  rw [gramPrefixDet_eq_latticeDet_sq hb hm, Real.sqrt_sq (ZLattice.latticeDet_nonneg _)]

open Classical in
private noncomputable def blockLiftVec {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E) (j : Fin l) : E :=
  if hm : c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha)) then
    let z := Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm)
    ∑ t : Fin l, z t • b ⟨a + t, by omega⟩
  else b ⟨a + j, by omega⟩

/-- Lifts a basis `c_proj` of the projected block `B_{[a..a+l)}` back to the ambient `Fin n → E`
by keeping indices outside `[a .. a + l)` fixed and rewriting `b_[a..a+l)` using the integer
coefficients expressing `c_proj` in terms of `projBlock b a l ha`. -/
noncomputable def blockLift {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E) : Fin n → E :=
  fun idx =>
    if _ : a ≤ (idx : ℕ) ∧ (idx : ℕ) < a + l then
      blockLiftVec b a l ha c_proj ⟨(idx : ℕ) - a, by omega⟩
    else b idx

/-- Specification of an in-place unimodular block update on `[a .. a + l)`: indices outside
`[a .. a + l)` stay fixed, the `(a + l)`-prefix `ℤ`-span stays invariant, and linear independence is
preserved. -/
structure IsBlockUpdate (a l : ℕ) {n : ℕ} (b c : Fin n → E) : Prop where
  /-- Bounds check for the updated slice. -/
  ha : a + l ≤ n
  /-- Updated ambient basis remains `ℝ`-linearly independent. -/
  li : LinearIndependent ℝ c
  /-- Entries outside `[a .. a + l)` are untouched. -/
  outside : ∀ j : Fin n, (j : ℕ) < a ∨ a + l ≤ (j : ℕ) → c j = b j
  /-- The prefix integer span `span ℤ (c_[0..a+l))` equals `span ℤ (b_[0..a+l))`. -/
  span_prefix_eq :
    Submodule.span ℤ (Set.range fun j : Fin (a + l) => c ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin (a + l) => b ⟨j, by omega⟩)

theorem blockLift_outside {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E) {j : Fin n} (hj : (j : ℕ) < a ∨ a + l ≤ (j : ℕ)) :
    blockLift b a l ha c_proj j = b j := by
  have hnot : ¬ (a ≤ (j : ℕ) ∧ (j : ℕ) < a + l) := by omega
  simp [blockLift, hnot]

private theorem blockLift_add_eq {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E) (j : Fin l)
    (hm : c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha))) :
    blockLift b a l ha c_proj ⟨a + j, by omega⟩ =
      ∑ t : Fin l,
        (Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm) t) •
          b ⟨a + t, by omega⟩ := by
  classical
  have h1 : a ≤ a + (j : ℕ) ∧ a + (j : ℕ) < a + l := by omega
  have hj' : (⟨a + (j : ℕ) - a, by omega⟩ : Fin l) = j := Fin.ext (by simp)
  dsimp only [blockLift]
  rw [dite_eq_left h1, hj']
  dsimp only [blockLiftVec]
  rw [dite_eq_left hm]

private theorem span_prefix_blockLift_eq {n : ℕ} (b : Fin n → E) (a l : ℕ)
    (ha : a + l ≤ n) (c_proj : Fin l → E) :
    Submodule.span ℤ (Set.range fun j : Fin a => blockLift b a l ha c_proj ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin a => b ⟨j, by omega⟩) := by
  have hpre : (fun j : Fin a => blockLift b a l ha c_proj ⟨j, by omega⟩) =
      fun j : Fin a => b ⟨j, by omega⟩ :=
    funext fun j => blockLift_outside b a l ha c_proj (Or.inl j.isLt)
  rw [hpre]

/-- Projecting `blockLift b a l ha c_proj` onto `[a .. a + l)` recovers `c_proj` exactly. -/
theorem projBlock_blockLift {n : ℕ} (b : Fin n → E) (a l : ℕ) (ha : a + l ≤ n)
    (c_proj : Fin l → E)
    (hmem : ∀ j : Fin l, c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha))) :
    projBlock (blockLift b a l ha c_proj) a l ha = c_proj := by
  classical
  ext j
  have hm := hmem j
  rw [projBlock_eq_projVec, blockLift_add_eq b a l ha c_proj j hm,
    projVec_congr_span (by omega) (span_prefix_blockLift_eq b a l ha c_proj),
    projVec_sum]
  calc ∑ t : Fin l, projVec b a
          (Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm) t •
            b ⟨a + t, by omega⟩)
      = ∑ t : Fin l,
          Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm) t •
            projBlock b a l ha t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [projVec_zsmul, projBlock_eq_projVec]
    _ = c_proj j := Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℤ).1 hm)

private theorem blockLift_block_span_eq {n : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (a l : ℕ) (ha : a + l ≤ n) (c_proj : Fin l → E)
    (hspan : Submodule.span ℤ (Set.range c_proj) =
      Submodule.span ℤ (Set.range (projBlock b a l ha))) :
    Submodule.span ℤ (Set.range fun j : Fin l => blockLift b a l ha c_proj ⟨a + j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin l => b ⟨a + j, by omega⟩) := by
  classical
  have hmem : ∀ j : Fin l, c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha)) := fun j =>
    hspan ▸ Submodule.subset_span ⟨j, rfl⟩
  let z : Fin l → Fin l → ℤ := fun j =>
    Classical.choose ((Submodule.mem_span_range_iff_exists_fun ℤ).1 (hmem j))
  have hz_eq : ∀ j : Fin l, c_proj j = ∑ t : Fin l, z j t • projBlock b a l ha t := fun j =>
    (Classical.choose_spec ((Submodule.mem_span_range_iff_exists_fun ℤ).1 (hmem j))).symm
  refine le_antisymm (Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_)
    (Submodule.span_le.2 fun _ ⟨m, hm⟩ => ?_)
  · rw [← hj]; dsimp only
    rw [blockLift_add_eq b a l ha c_proj j (hmem j)]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · rw [← hm]; dsimp only
    have hum : projBlock b a l ha m ∈ Submodule.span ℤ (Set.range c_proj) :=
      hspan.symm ▸ Submodule.subset_span ⟨m, rfl⟩
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hum
    have hlin : ∑ t : Fin l, ((∑ j : Fin l, w j * z j t : ℤ) : ℝ) • projBlock b a l ha t =
        ∑ t : Fin l, (if t = m then (1 : ℝ) else 0) • projBlock b a l ha t := by
      simp only [ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      calc ∑ t : Fin l, ((∑ j : Fin l, w j * z j t : ℤ) : ℝ) • projBlock b a l ha t
          = ∑ j : Fin l, w j • ∑ t : Fin l, z j t • projBlock b a l ha t := by
            simp_rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_sum, Int.cast_mul, Finset.sum_smul,
              Finset.smul_sum, mul_smul]
            exact Finset.sum_comm
        _ = ∑ j : Fin l, w j • c_proj j :=
            Finset.sum_congr rfl fun j _ => by rw [hz_eq j]
        _ = projBlock b a l ha m := hw
    have hu_li : LinearIndependent ℝ (projBlock b a l ha) := linearIndependent_projBlock hli ha
    have hcoef : ∀ t : Fin l, (∑ j : Fin l, w j * z j t : ℤ) = if t = m then 1 else 0 :=
      fun t => by
        have hsub := Fintype.linearIndependent_iff.1 hu_li
          (fun t => ((∑ j : Fin l, w j * z j t : ℤ) : ℝ) - if t = m then 1 else 0)
          (by simp_rw [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]; exact hlin) t
        rw [sub_eq_zero] at hsub
        by_cases htm : t = m
        · subst htm; simp only [↓reduceIte] at hsub ⊢; exact_mod_cast hsub
        · simp only [htm, ↓reduceIte] at hsub ⊢; exact_mod_cast hsub
    have hsum_b : ∑ j : Fin l, w j • blockLift b a l ha c_proj ⟨a + j, by omega⟩ =
        b ⟨a + m, by omega⟩ := by
      calc ∑ j : Fin l, w j • blockLift b a l ha c_proj ⟨a + j, by omega⟩
          = ∑ j : Fin l, w j • ∑ t : Fin l, z j t • b ⟨a + t, by omega⟩ :=
            Finset.sum_congr rfl fun j _ => by rw [blockLift_add_eq b a l ha c_proj j (hmem j)]
        _ = ∑ t : Fin l, (∑ j : Fin l, w j * z j t) • b ⟨a + t, by omega⟩ := by
            simp_rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_sum, Int.cast_mul, Finset.sum_smul,
              Finset.smul_sum, mul_smul]
            exact Finset.sum_comm
        _ = ∑ t : Fin l, (if t = m then (1 : ℤ) else 0) • b ⟨a + t, by omega⟩ :=
            Finset.sum_congr rfl fun t _ => by rw [hcoef t]
        _ = b ⟨a + m, by omega⟩ := by
            trans ∑ t : Fin l, if t = m then b ⟨a + t, by omega⟩ else 0
            · refine Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
            · simp
    rw [← hsum_b]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

omit [InnerProductSpace ℝ E] in
private theorem sum_filter_prefix_eq {k n : ℕ} (hk : k ≤ n) (f : Fin n → E) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), f i =
      ∑ i : Fin k, f ⟨i, by omega⟩ :=
  Finset.sum_bij (fun i hi => ⟨(i : ℕ), (Finset.mem_filter.1 hi).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun i _ => ⟨⟨i, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    fun _ _ => rfl

private theorem blockLift_coeff_ge_zero {n : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (a l : ℕ) (ha : a + l ≤ n) (c_proj : Fin l → E)
    (hc_prefix : Submodule.span ℤ (Set.range fun j : Fin (a + l) =>
        blockLift b a l ha c_proj ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin (a + l) => b ⟨j, by omega⟩))
    {g : Fin n → ℝ} (hg : ∑ i : Fin n, g i • blockLift b a l ha c_proj i = 0)
    (i : Fin n) (hi : a + l ≤ (i : ℕ)) : g i = 0 := by
  let c := blockLift b a l ha c_proj
  have hleR : Submodule.span ℤ (Set.range fun j : Fin (a + l) => b ⟨j, by omega⟩) ≤
      (Submodule.span ℝ (Set.range fun j : Fin (a + l) => b ⟨j, by omega⟩)).restrictScalars ℤ :=
    Submodule.span_le.2 fun _ ⟨j, hj⟩ => hj ▸ Submodule.subset_span ⟨j, rfl⟩
  have hprefix_in : ∑ j : Fin (a + l), g ⟨j, by omega⟩ • c ⟨j, by omega⟩ ∈
      Submodule.span ℝ (Set.range fun j : Fin (a + l) => b ⟨j, by omega⟩) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (hleR (hc_prefix ▸ Submodule.subset_span ⟨j, rfl⟩))
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hprefix_in
  have hsplit : ∑ k : Fin n, g k • c k =
      ∑ j : Fin n, (if h : (j : ℕ) < a + l then f ⟨(j : ℕ), h⟩ else g j) • b j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < a + l),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (k : ℕ) < a + l)]
    congr 1
    · rw [sum_filter_prefix_eq ha (fun k => g k • c k), ← hf,
        sum_filter_prefix_eq ha
          (fun j => (if h : (j : ℕ) < a + l then f ⟨(j : ℕ), h⟩ else g j) • b j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (j : ℕ) < a + l := j.isLt
      simp only [hj, ↓reduceDIte]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : a + l ≤ (k : ℕ) := not_lt.1 (Finset.mem_filter.1 hk).2
      have hknot : ¬ (k : ℕ) < a + l := not_lt.2 hk'
      change g k • blockLift b a l ha c_proj k =
        (if h : (k : ℕ) < a + l then f ⟨(k : ℕ), h⟩ else g k) • b k
      rw [blockLift_outside b a l ha c_proj (Or.inr hk'), dite_eq_right hknot]
  have hco := Fintype.linearIndependent_iff.1 hli _ (hsplit.symm.trans hg) i
  simpa [not_lt.2 hi] using hco

private theorem blockLift_coeff_mid_zero {n : ℕ} {b : Fin n → E}
    (a l : ℕ) (ha : a + l ≤ n) (c_proj : Fin l → E) (hc_li : LinearIndependent ℝ c_proj)
    (hc_mem : ∀ j : Fin l, c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha)))
    {g : Fin n → ℝ}
    (hpref0 : ∑ i : Fin (a + l), g ⟨i, by omega⟩ • blockLift b a l ha c_proj ⟨i, by omega⟩ = 0)
    (j : Fin l) : g ⟨a + j, by omega⟩ = 0 := by
  let c := blockLift b a l ha c_proj
  have hP0 := congrArg (projVec b a) hpref0
  have h0 : projVec b a (0 : E) = 0 := by
    have hsm := projVec_smul b a (0 : ℝ) (0 : E)
    simpa using hsm
  rw [projVec_sum, h0] at hP0
  have hpart : ∑ i : Fin (a + l), projVec b a (g ⟨i, by omega⟩ • c ⟨i, by omega⟩) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (a + l) => a ≤ (i : ℕ)),
        projVec b a (g ⟨i, by omega⟩ • c ⟨i, by omega⟩) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (a + l) => a ≤ (i : ℕ))]
    have hlt0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (a + l) => ¬ a ≤ (i : ℕ)),
        projVec b a (g ⟨i, by omega⟩ • c ⟨i, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hlt : (i : ℕ) < a := not_le.1 (Finset.mem_filter.1 hi).2
        have hin : (i : ℕ) < n := by have := i.isLt; omega
        rw [projVec_smul, show c ⟨(i : ℕ), hin⟩ = b ⟨(i : ℕ), hin⟩ from
          blockLift_outside b a l ha c_proj (Or.inl (by simpa using hlt)),
          projVec_eq_zero_of_lt b (by simpa using hlt), smul_zero]
    rw [hlt0, add_zero]
  have hsum_mid : ∑ t : Fin l, g ⟨a + t, by omega⟩ • c_proj t = 0 := by
    rw [← hP0, hpart]
    refine Finset.sum_bij (s := Finset.univ)
      (t := Finset.univ.filter fun i : Fin (a + l) => a ≤ (i : ℕ))
      (fun (t : Fin l) _ => (⟨a + (t : ℕ), by omega⟩ : Fin (a + l)))
      (fun t _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_add_right a (t : ℕ)⟩)
      (fun _ _ _ _ h => Fin.ext (by simpa [Fin.ext_iff] using h))
      (fun i hi => by
        have h1 := i.isLt
        have h2 := (Finset.mem_filter.1 hi).2
        exact ⟨⟨(i : ℕ) - a, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.add_sub_of_le h2)⟩)
      fun t _ => ?_
    rw [projVec_smul]
    congr 1
    have hpb := congrFun (projBlock_blockLift b a l ha c_proj hc_mem) t
    rw [projBlock_eq_projVec,
      projVec_congr_span (by omega) (span_prefix_blockLift_eq b a l ha c_proj)] at hpb
    exact hpb.symm
  exact Fintype.linearIndependent_iff.1 hc_li _ hsum_mid j

private theorem blockLift_coeff_lt_zero {n : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (a l : ℕ) (ha : a + l ≤ n) (c_proj : Fin l → E) {g : Fin n → ℝ}
    (hpref0 : ∑ i : Fin (a + l), g ⟨i, by omega⟩ • blockLift b a l ha c_proj ⟨i, by omega⟩ = 0)
    (hmid : ∀ j : Fin l, g ⟨a + j, by omega⟩ = 0) (i : Fin a) : g ⟨i, by omega⟩ = 0 := by
  let c := blockLift b a l ha c_proj
  have hf1 := hpref0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (a + l) => (k : ℕ) < a)]
    at hf1
  have hm0 : ∑ k ∈ Finset.univ.filter (fun k : Fin (a + l) => ¬ (k : ℕ) < a),
      g ⟨k, by omega⟩ • c ⟨k, by omega⟩ = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hle := not_lt.1 (Finset.mem_filter.1 hk).2
      have hk' : (⟨(k : ℕ), by omega⟩ : Fin n) = ⟨a + ((k : ℕ) - a), by omega⟩ :=
        Fin.ext (Nat.add_sub_of_le hle).symm
      rw [hk', hmid ⟨(k : ℕ) - a, by omega⟩, zero_smul]
  rw [hm0, add_zero, sum_filter_prefix_eq (Nat.le_add_right a l)] at hf1
  have hsum_low : ∑ j : Fin n, (if _ : (j : ℕ) < a then g j else 0) • b j = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => (j : ℕ) < a)]
    have hrest0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ (j : ℕ) < a),
        (if _ : (j : ℕ) < a then g j else 0) • b j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        simp only [Finset.mem_filter.1 hj |>.2, ↓reduceDIte, zero_smul]
    rw [hrest0, add_zero, sum_filter_prefix_eq (by omega : a ≤ n), ← hf1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) < a := j.isLt
    simp only [hj, ↓reduceDIte]
    change g ⟨(j : ℕ), by omega⟩ • b ⟨(j : ℕ), by omega⟩ =
      g ⟨(j : ℕ), by omega⟩ • blockLift b a l ha c_proj ⟨(j : ℕ), by omega⟩
    rw [blockLift_outside b a l ha c_proj (Or.inl hj)]
  simpa [i.isLt] using Fintype.linearIndependent_iff.1 hli _ hsum_low ⟨i, by omega⟩

private theorem blockLift_linearIndependent {n : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (a l : ℕ) (ha : a + l ≤ n) (c_proj : Fin l → E)
    (hc_li : LinearIndependent ℝ c_proj)
    (hc_mem : ∀ j : Fin l, c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha)))
    (hc_prefix : Submodule.span ℤ (Set.range fun j : Fin (a + l) =>
        blockLift b a l ha c_proj ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin (a + l) => b ⟨j, by omega⟩)) :
    LinearIndependent ℝ (blockLift b a l ha c_proj) := by
  let c := blockLift b a l ha c_proj
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hge := blockLift_coeff_ge_zero hli a l ha c_proj hc_prefix hg
  have hpref0 : ∑ i : Fin (a + l), g ⟨i, by omega⟩ • c ⟨i, by omega⟩ = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => (i : ℕ) < a + l)] at hg
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < a + l), g i • c i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hge i (not_lt.1 (Finset.mem_filter.1 hi).2), zero_smul]
    rwa [h0, add_zero, sum_filter_prefix_eq ha] at hg
  have hmid := blockLift_coeff_mid_zero a l ha c_proj hc_li hc_mem hpref0
  have hlow := blockLift_coeff_lt_zero hli a l ha c_proj hpref0 hmid
  intro idx
  by_cases h1 : (idx : ℕ) < a
  · exact hlow ⟨idx, h1⟩
  · by_cases h2 : (idx : ℕ) < a + l
    · have hidx : idx = ⟨a + ((idx : ℕ) - a), by omega⟩ :=
        Fin.ext (Nat.add_sub_of_le (not_lt.1 h1)).symm
      rw [hidx]; exact hmid ⟨(idx : ℕ) - a, by omega⟩
    · exact hge idx (not_lt.1 h2)

/-- Lifting any `ℝ`-linearly independent `ℤ`-basis `c_proj` of `B_{[a..a+l)}` yields a valid
`IsBlockUpdate a l`. -/
theorem isBlockUpdate_blockLift {n : ℕ} {b : Fin n → E} (hli : LinearIndependent ℝ b)
    (a l : ℕ) (ha : a + l ≤ n) (c_proj : Fin l → E) (hc_li : LinearIndependent ℝ c_proj)
    (hc_span : Submodule.span ℤ (Set.range c_proj) =
      Submodule.span ℤ (Set.range (projBlock b a l ha))) :
    IsBlockUpdate a l b (blockLift b a l ha c_proj) := by
  let c := blockLift b a l ha c_proj
  have hblk := blockLift_block_span_eq hli a l ha c_proj hc_span
  have hpre : Submodule.span ℤ (Set.range fun j : Fin (a + l) => c ⟨j, by omega⟩) =
      Submodule.span ℤ (Set.range fun j : Fin (a + l) => b ⟨j, by omega⟩) := by
    refine le_antisymm (Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_)
      (Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_)
    · rw [← hj]; dsimp only [c]
      by_cases hlt : (j : ℕ) < a
      · rw [blockLift_outside b a l ha c_proj (Or.inl hlt)]
        exact Submodule.subset_span ⟨j, rfl⟩
      · have hle : a ≤ (j : ℕ) := not_lt.1 hlt
        have hmem : c ⟨a + ((j : ℕ) - a), by omega⟩ ∈
            Submodule.span ℤ (Set.range fun t : Fin l => b ⟨a + t, by omega⟩) :=
          hblk ▸ Submodule.subset_span ⟨⟨(j : ℕ) - a, by omega⟩, rfl⟩
        have hsub : Submodule.span ℤ (Set.range fun t : Fin l => b ⟨a + t, by omega⟩) ≤
            Submodule.span ℤ (Set.range fun t : Fin (a + l) => b ⟨t, by omega⟩) :=
          Submodule.span_le.2 fun _ ⟨t, ht⟩ => ht ▸ Submodule.subset_span ⟨⟨a + t, by omega⟩, rfl⟩
        have hj' : (⟨(j : ℕ), by omega⟩ : Fin n) = ⟨a + ((j : ℕ) - a), by omega⟩ :=
          Fin.ext (Nat.add_sub_of_le hle).symm
        rw [hj']
        exact hsub hmem
    · rw [← hj]; dsimp only
      by_cases hlt : (j : ℕ) < a
      · have hceq : c ⟨(j : ℕ), by omega⟩ = b ⟨(j : ℕ), by omega⟩ :=
          blockLift_outside b a l ha c_proj (Or.inl hlt)
        rw [← hceq]; exact Submodule.subset_span ⟨j, rfl⟩
      · have hle : a ≤ (j : ℕ) := not_lt.1 hlt
        have hmem : b ⟨a + ((j : ℕ) - a), by omega⟩ ∈
            Submodule.span ℤ (Set.range fun t : Fin l => c ⟨a + t, by omega⟩) :=
          hblk.symm ▸ Submodule.subset_span ⟨⟨(j : ℕ) - a, by omega⟩, rfl⟩
        have hsub : Submodule.span ℤ (Set.range fun t : Fin l => c ⟨a + t, by omega⟩) ≤
            Submodule.span ℤ (Set.range fun t : Fin (a + l) => c ⟨t, by omega⟩) :=
          Submodule.span_le.2 fun _ ⟨t, ht⟩ => ht ▸ Submodule.subset_span ⟨⟨a + t, by omega⟩, rfl⟩
        have hj' : (⟨(j : ℕ), by omega⟩ : Fin n) = ⟨a + ((j : ℕ) - a), by omega⟩ :=
          Fin.ext (Nat.add_sub_of_le hle).symm
        rw [hj']
        exact hsub hmem
  have hc_mem : ∀ j : Fin l, c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b a l ha)) :=
    fun j => hc_span ▸ Submodule.subset_span ⟨j, rfl⟩
  exact ⟨ha, blockLift_linearIndependent hli a l ha c_proj hc_li hc_mem hpre,
    fun j hj => blockLift_outside b a l ha c_proj hj, hpre⟩

/-- A block update preserves the integer span of the full basis. -/
theorem IsBlockUpdate.span_eq {a l n : ℕ} {b c : Fin n → E} (h : IsBlockUpdate a l b c) :
    Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) := by
  have hha := h.ha
  refine le_antisymm (Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_)
    (Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_)
  · rw [← hj]
    by_cases hlt : (j : ℕ) < a + l
    · have hsub : Submodule.span ℤ (Set.range fun t : Fin (a + l) => b ⟨t, by omega⟩) ≤
          Submodule.span ℤ (Set.range b) :=
        Submodule.span_le.2 fun _ ⟨t, ht⟩ => ht ▸ Submodule.subset_span ⟨⟨t, by omega⟩, rfl⟩
      exact hsub (h.span_prefix_eq ▸ Submodule.subset_span ⟨⟨j, hlt⟩, rfl⟩)
    · rw [h.outside j (Or.inr (not_lt.1 hlt))]
      exact Submodule.subset_span ⟨j, rfl⟩
  · rw [← hj]
    by_cases hlt : (j : ℕ) < a + l
    · have hsub : Submodule.span ℤ (Set.range fun t : Fin (a + l) => c ⟨t, by omega⟩) ≤
          Submodule.span ℤ (Set.range c) :=
        Submodule.span_le.2 fun _ ⟨t, ht⟩ => ht ▸ Submodule.subset_span ⟨⟨t, by omega⟩, rfl⟩
      exact hsub (h.span_prefix_eq.symm ▸ Submodule.subset_span ⟨⟨j, hlt⟩, rfl⟩)
    · rw [← h.outside j (Or.inr (not_lt.1 hlt))]
      exact Submodule.subset_span ⟨j, rfl⟩

/-- A block update preserves integral inner products. -/
theorem HasIntegralGram.of_isBlockUpdate {a l n : ℕ} {b c : Fin n → E}
    (hb : HasIntegralGram b) (h : IsBlockUpdate a l b c) : HasIntegralGram c :=
  hb.of_span_le fun j => h.span_eq ▸ Submodule.subset_span ⟨j, rfl⟩

/-- A block update leaves prefix Gram determinants `dₘ` unchanged for `m ≤ a`. -/
theorem IsBlockUpdate.gramPrefixDet_eq_of_le {a l n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate a l b c) {m : ℕ} (hm : m ≤ a) :
    gramPrefixDet c m = gramPrefixDet b m := by
  refine Finset.prod_congr rfl fun j hj => ?_
  have hgs : gramSchmidt ℝ c j = gramSchmidt ℝ b j :=
    gramSchmidt_congr_Iic fun i hi => h.outside i
      (Or.inl (lt_of_le_of_lt (Fin.le_def.1 hi) ((Finset.mem_filter.1 hj).2.trans_le hm)))
  rw [hgs]

/-- A block update leaves prefix Gram determinants `dₘ` unchanged for `a + l ≤ m ≤ n`. -/
theorem IsBlockUpdate.gramPrefixDet_eq_of_ge {a l n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate a l b c) (hb : LinearIndependent ℝ b) {m : ℕ} (hma : a + l ≤ m)
    (hmn : m ≤ n) :
    gramPrefixDet c m = gramPrefixDet b m := by
  have hha := h.ha
  rw [gramPrefixDet_eq_latticeDet_sq h.li hmn, gramPrefixDet_eq_latticeDet_sq hb hmn]
  congr 2
  refine le_antisymm (Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_)
    (Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_)
  · rw [← hj]; dsimp only
    by_cases hlt : (j : ℕ) < a + l
    · have hsub : Submodule.span ℤ (Set.range fun t : Fin (a + l) => b ⟨t, by omega⟩) ≤
          Submodule.span ℤ (Set.range fun t : Fin m => b ⟨t, by omega⟩) :=
        Submodule.span_le.2 fun _ ⟨t, ht⟩ => ht ▸ Submodule.subset_span ⟨⟨t, by omega⟩, rfl⟩
      exact hsub (h.span_prefix_eq ▸ Submodule.subset_span ⟨⟨j, hlt⟩, rfl⟩)
    · rw [h.outside ⟨(j : ℕ), by omega⟩ (Or.inr (not_lt.1 hlt))]
      exact Submodule.subset_span ⟨j, rfl⟩
  · rw [← hj]; dsimp only
    by_cases hlt : (j : ℕ) < a + l
    · have hsub : Submodule.span ℤ (Set.range fun t : Fin (a + l) => c ⟨t, by omega⟩) ≤
          Submodule.span ℤ (Set.range fun t : Fin m => c ⟨t, by omega⟩) :=
        Submodule.span_le.2 fun _ ⟨t, ht⟩ => ht ▸ Submodule.subset_span ⟨⟨t, by omega⟩, rfl⟩
      exact hsub (h.span_prefix_eq.symm ▸ Submodule.subset_span ⟨⟨j, hlt⟩, rfl⟩)
    · rw [← h.outside ⟨(j : ℕ), by omega⟩ (Or.inr (not_lt.1 hlt))]
      exact Submodule.subset_span ⟨j, rfl⟩

/-- A primal block update at `i * k` leaves all earlier primal projected blocks `j < i`
unchanged. -/
theorem IsBlockUpdate.projBlock_eq_of_primal_before {k i j n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate (i * k) k b c) (hji : j < i) (hj : (j + 1) * k ≤ n) :
    projBlock c (j * k) k (by rw [Nat.add_one_mul] at hj; omega) =
      projBlock b (j * k) k (by rw [Nat.add_one_mul] at hj; omega) := by
  have hjk : (j + 1) * k ≤ i * k := Nat.mul_le_mul_right k hji
  have hjk' : j * k + k ≤ i * k := by rw [← Nat.add_one_mul]; exact hjk
  have hjn : j * k + k ≤ n := by rw [Nat.add_one_mul] at hj; omega
  refine projBlock_congr_of_span hjn ?_ ?_
  · have hpre : (fun r : Fin (j * k) => c ⟨(r : ℕ), by have := r.isLt; omega⟩) =
        fun r : Fin (j * k) => b ⟨(r : ℕ), by have := r.isLt; omega⟩ :=
      funext fun r => by
        have := r.isLt
        exact h.outside ⟨(r : ℕ), by omega⟩ (Or.inl (by simp; omega))
    rw [hpre]
  · intro t
    have ht := t.isLt
    exact h.outside _ (Or.inl (by simp; omega))

/-- A dual block update at `j * k + 1` leaves all later dual projected blocks `i > j`
unchanged. -/
theorem IsBlockUpdate.projBlock_eq_of_dual_before {k j i n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate (j * k + 1) k b c) (hji : j < i) (hi : (i + 1) * k + 1 ≤ n) :
    projBlock c (i * k + 1) k (by rw [Nat.add_one_mul] at hi; omega) =
      projBlock b (i * k + 1) k (by rw [Nat.add_one_mul] at hi; omega) := by
  have hha := h.ha
  have hle : j * k + k + 1 ≤ i * k + 1 := by
    have : (j + 1) * k ≤ i * k := Nat.mul_le_mul_right k hji
    rw [Nat.add_one_mul] at this
    omega
  have ha' : j * k + 1 + k ≤ i * k + 1 := by omega
  have hik : i * k + 1 + k ≤ n := by rw [Nat.add_one_mul] at hi; omega
  refine projBlock_congr_of_span hik ?_ ?_
  · refine le_antisymm (Submodule.span_le.2 fun _ ⟨r, hr⟩ => ?_)
      (Submodule.span_le.2 fun _ ⟨r, hr⟩ => ?_)
    · rw [← hr]; dsimp only
      by_cases hlt : (r : ℕ) < j * k + 1 + k
      · have hsub : Submodule.span ℤ (Set.range fun s : Fin (j * k + 1 + k) =>
              b ⟨s, by omega⟩) ≤
            Submodule.span ℤ (Set.range fun s : Fin (i * k + 1) =>
              b ⟨s, by omega⟩) :=
          Submodule.span_le.2 fun _ ⟨s, hs⟩ => hs ▸ Submodule.subset_span ⟨⟨s, by omega⟩, rfl⟩
        exact hsub (h.span_prefix_eq ▸ Submodule.subset_span ⟨⟨r, hlt⟩, rfl⟩)
      · rw [h.outside ⟨(r : ℕ), by omega⟩ (Or.inr (not_lt.1 hlt))]
        exact Submodule.subset_span ⟨r, rfl⟩
    · rw [← hr]; dsimp only
      by_cases hlt : (r : ℕ) < j * k + 1 + k
      · have hsub : Submodule.span ℤ (Set.range fun s : Fin (j * k + 1 + k) =>
              c ⟨s, by omega⟩) ≤
            Submodule.span ℤ (Set.range fun s : Fin (i * k + 1) =>
              c ⟨s, by omega⟩) :=
          Submodule.span_le.2 fun _ ⟨s, hs⟩ => hs ▸ Submodule.subset_span ⟨⟨s, by omega⟩, rfl⟩
        exact hsub (h.span_prefix_eq.symm ▸ Submodule.subset_span ⟨⟨r, hlt⟩, rfl⟩)
      · rw [← h.outside ⟨(r : ℕ), by omega⟩ (Or.inr (not_lt.1 hlt))]
        exact Submodule.subset_span ⟨r, rfl⟩
  · intro t
    have ht := t.isLt
    exact h.outside _ (Or.inr (by simp; omega))

end BlockLift

/-! ### Determinant potentials and dual-swap step bounds -/

section SlideReductionPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sum_Icc_one_mul_two (p : ℕ) : 2 * ∑ i ∈ Finset.Icc 1 p, i = p * (p + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hset : Finset.Icc 1 (p + 1) = insert (p + 1) (Finset.Icc 1 p) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hset, Finset.sum_insert (by simp), mul_add, ih]
    ring

private theorem sum_Icc_one_eq (p : ℕ) : ∑ i ∈ Finset.Icc 1 p, i = p * (p + 1) / 2 := by
  rw [← sum_Icc_one_mul_two p, Nat.mul_div_cancel_left _ zero_lt_two]

/-- Determinant potential `Π_{i=1}^{⌊n/k⌋} det(B_{[0..i*k)})`
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8). -/
@[expose] noncomputable def slideDetPotential (k : ℕ) {n : ℕ} (b : Fin n → E) : ℝ :=
  ∏ i ∈ Finset.Icc 1 (n / k), Real.sqrt (gramPrefixDet b (i * k))

/-- Squared Gram-prefix potential `Π_{i ∈ [1, p)} d_{i*k+q}` for generalized slide reduction
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §4, p. 15). -/
@[expose] noncomputable def slidePotential (k q p : ℕ) {n : ℕ} (b : Fin n → E) : ℝ :=
  ∏ i ∈ Finset.Ico 1 p, gramPrefixDet b (i * k + q)

/-- The determinant potential is positive for any linearly independent basis. -/
theorem slideDetPotential_pos (k : ℕ) {n : ℕ} {b : Fin n → E} (hb : LinearIndependent ℝ b) :
    0 < slideDetPotential k b :=
  Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (gramPrefixDet_pos hb _)

/-- The generalized slide potential is positive for any linearly independent basis. -/
theorem slidePotential_pos (k q p : ℕ) {n : ℕ} {b : Fin n → E} (hb : LinearIndependent ℝ b) :
    0 < slidePotential k q p b :=
  Finset.prod_pos fun _ _ => gramPrefixDet_pos hb _

/-- Squaring `slideDetPotential` yields the product of prefix Gram determinants `d_{i*k}`. -/
theorem slideDetPotential_sq (k : ℕ) {n : ℕ} (b : Fin n → E) :
    slideDetPotential k b ^ 2 = ∏ i ∈ Finset.Icc 1 (n / k), gramPrefixDet b (i * k) := by
  rw [slideDetPotential, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt ?_
  exact Finset.prod_nonneg fun _ _ => sq_nonneg _

/-- For an integral-Gram linearly independent basis, `1 ≤ slideDetPotential k b`. -/
theorem one_le_slideDetPotential (k : ℕ) {n : ℕ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hint : HasIntegralGram b) :
    1 ≤ slideDetPotential k b := by
  refine Finset.one_le_prod₀ fun i hi => Real.one_le_sqrt.2 ?_
  have hik : i * k ≤ n :=
    (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hi).2).trans (Nat.div_mul_le_self n k)
  exact one_le_gramPrefixDet hli hint hik

/-- Norm upper bound on the squared determinant potential:
`(slideDetPotential k b)² ≤ B^{k · (⌊n/k⌋(⌊n/k⌋ + 1)/2)}`. -/
theorem slideDetPotential_sq_le (k : ℕ) {n : ℕ} {b : Fin n → E} {B : ℝ}
    (hB : ∀ j : Fin n, ‖b j‖ ^ 2 ≤ B) :
    slideDetPotential k b ^ 2 ≤ B ^ (k * ((n / k) * (n / k + 1) / 2)) := by
  rw [slideDetPotential_sq]
  calc ∏ i ∈ Finset.Icc 1 (n / k), gramPrefixDet b (i * k)
      ≤ ∏ i ∈ Finset.Icc 1 (n / k), B ^ (i * k) := by
        refine Finset.prod_le_prod₀
          (fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _) fun i hi => ?_
        have hik : i * k ≤ n :=
          (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hi).2).trans (Nat.div_mul_le_self n k)
        exact gramPrefixDet_le hB hik
    _ = B ^ ∑ i ∈ Finset.Icc 1 (n / k), i * k := by rw [Finset.prod_pow_eq_pow_sum]
    _ = B ^ (k * ((n / k) * (n / k + 1) / 2)) := by
        rw [← Finset.sum_mul, sum_Icc_one_eq, mul_comm]

/-- Arbitrary-lattice positive lower bound on `slideDetPotential` via `minNormalizedDet L`. -/
theorem slideDetPotential_ge_minNormalizedDet (k : ℕ) {n : ℕ} {b₀ b : Fin n → E}
    (hb : LinearIndependent ℝ b)
    (hsp : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range b₀)) :
    ∏ i ∈ Finset.Icc 1 (n / k),
        ZLattice.minNormalizedDet (Submodule.span ℤ (Set.range b₀)) ^ (i * k) ≤
      slideDetPotential k b := by
  let L := Submodule.span ℤ (Set.range b₀)
  refine Finset.prod_le_prod₀
    (fun i _ => pow_nonneg (ZLattice.minNormalizedDet_nonneg L) (i * k)) fun i hi => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exfalso
    simp only [Nat.div_zero, Finset.mem_Icc] at hi
    omega
  · have hi0 : 0 < i * k := Nat.mul_pos (Finset.mem_Icc.1 hi).1 hk0
    have hik : i * k ≤ n :=
      (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hi).2).trans (Nat.div_mul_le_self n k)
    let U := Submodule.span ℤ (Set.range fun j : Fin (i * k) => b ⟨j, by omega⟩)
    have hUle : U ≤ L := Submodule.span_le.2 fun _ ⟨j, hj⟩ => by
      rw [← hj]
      change b ⟨(j : ℕ), by omega⟩ ∈ Submodule.span ℤ (Set.range b₀)
      rw [← hsp]
      exact Submodule.subset_span ⟨⟨(j : ℕ), by omega⟩, rfl⟩
    have hUne : U ≠ ⊥ := fun hbot => hb.ne_zero ⟨0, by omega⟩ <| by
      have hmem : b ⟨0, by omega⟩ ∈ (⊥ : Submodule ℤ E) := by
        rw [← hbot]
        exact Submodule.subset_span ⟨⟨0, hi0⟩, rfl⟩
      exact (Submodule.mem_bot ℤ).1 hmem
    have hU_li : LinearIndependent ℝ (fun j : Fin (i * k) => b ⟨j, by omega⟩) :=
      hb.comp (Fin.castLE hik) (Fin.castLE_injective hik)
    have hrk : Module.finrank ℤ U = i * k := by
      rw [Module.finrank_eq_card_basis (Basis.span (hU_li.restrict_scalars' ℤ)), Fintype.card_fin]
    have hmin_nd := ZLattice.minNormalizedDet_le_normalizedDet hUle hUne
    have hpow := pow_le_pow_left₀ (ZLattice.minNormalizedDet_nonneg L) hmin_nd (i * k)
    have hnd_pow : ZLattice.normalizedDet U ^ (i * k) = ZLattice.latticeDet U := by
      rw [← hrk]
      exact ZLattice.normalizedDet_pow_finrank (hrk ▸ hi0)
    rw [hnd_pow] at hpow
    rwa [sqrt_gramPrefixDet_eq_latticeDet hb hik]

/-- Lower bound on the product of `minNormalizedDet` powers when `0 < n`. -/
theorem prod_minNormalizedDet_pos [FiniteDimensional ℝ E] (k : ℕ) {n : ℕ} {b₀ : Fin n → E}
    (hb₀ : LinearIndependent ℝ b₀) (hn : 0 < n) :
    0 < ∏ i ∈ Finset.Icc 1 (n / k),
      ZLattice.minNormalizedDet (Submodule.span ℤ (Set.range b₀)) ^ (i * k) := by
  let L := Submodule.span ℤ (Set.range b₀)
  have : DiscreteTopology L := ZLattice.discreteTopology_span_int hb₀
  have hL : L ≠ ⊥ := fun hbot => hb₀.ne_zero ⟨0, hn⟩ <|
    (Submodule.mem_bot ℤ).1 (hbot ▸ Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩)
  exact Finset.prod_pos fun _ _ => pow_pos (ZLattice.minNormalizedDet_pos hL) _

/-- A primal block update leaves `slideDetPotential k` invariant. -/
theorem IsBlockUpdate.slideDetPotential_eq_of_primal {k i n : ℕ} {b c : Fin n → E}
    (h : IsBlockUpdate (i * k) k b c) (hb : LinearIndependent ℝ b) :
    slideDetPotential k c = slideDetPotential k b := by
  refine Finset.prod_congr rfl fun j hj => congrArg Real.sqrt ?_
  have hjn : j * k ≤ n :=
    (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hj).2).trans (Nat.div_mul_le_self n k)
  rcases le_or_gt j i with hle | hlt
  · exact h.gramPrefixDet_eq_of_le (Nat.mul_le_mul_right k hle)
  · have hge : i * k + k ≤ j * k := by
      have : i + 1 ≤ j := hlt
      simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k this
    exact h.gramPrefixDet_eq_of_ge hb hge hjn

/-- A dual swap step with slack factor `θ`: a dual block update on `[i*k+1 .. (i+1)*k+1)` that
strictly shrinks `det(B_{[0..(i+1)*k)})` by a factor `< θ⁻¹`. -/
@[expose] def IsDualSwapStep (k : ℕ) (θ : ℝ) {n : ℕ} (b c : Fin n → E) : Prop :=
  ∃ i : ℕ, ∃ _ : (i + 1) * k + 1 ≤ n,
    IsBlockUpdate (i * k + 1) k b c ∧
    Real.sqrt (gramPrefixDet c ((i + 1) * k)) <
      θ⁻¹ * Real.sqrt (gramPrefixDet b ((i + 1) * k))

/-- A dual swap step strictly decreases `slideDetPotential k` by a factor `< θ⁻¹`. -/
theorem IsDualSwapStep.slideDetPotential_lt {k n : ℕ} {θ : ℝ} {b c : Fin n → E}
    (h : IsDualSwapStep k θ b c) (hb : LinearIndependent ℝ b) (hk : 0 < k) :
    slideDetPotential k c < θ⁻¹ * slideDetPotential k b := by
  obtain ⟨i, hi, hupd, hlt⟩ := h
  have himem : i + 1 ∈ Finset.Icc 1 (n / k) := Finset.mem_Icc.2
    ⟨Nat.succ_pos i, (Nat.le_div_iff_mul_le hk).2 (by omega)⟩
  have hrest :
      ∏ j ∈ (Finset.Icc 1 (n / k)).erase (i + 1), Real.sqrt (gramPrefixDet c (j * k)) =
        ∏ j ∈ (Finset.Icc 1 (n / k)).erase (i + 1), Real.sqrt (gramPrefixDet b (j * k)) := by
    refine Finset.prod_congr rfl fun j hj => congrArg Real.sqrt ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hj
    have hjn : j * k ≤ n :=
      (Nat.mul_le_mul_right k (Finset.mem_Icc.1 hmem).2).trans (Nat.div_mul_le_self n k)
    rcases lt_or_gt_of_ne hne with hlt_j | hgt_j
    · have hle : j * k ≤ i * k + 1 := by
        have : j ≤ i := Nat.lt_succ_iff.1 hlt_j
        exact (Nat.mul_le_mul_right k this).trans (Nat.le_succ _)
      exact hupd.gramPrefixDet_eq_of_le hle
    · have hge : i * k + 1 + k ≤ j * k := by
        have h1 : i + 2 ≤ j := hgt_j
        have h2 : (i + 2) * k ≤ j * k := Nat.mul_le_mul_right k h1
        have h3 : i * k + 2 * k = (i + 2) * k := by ring
        omega
      exact hupd.gramPrefixDet_eq_of_ge hb hge hjn
  rw [slideDetPotential, slideDetPotential, ← Finset.mul_prod_erase _ _ himem,
    ← Finset.mul_prod_erase _ _ himem, hrest, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hlt
    (Finset.prod_pos fun _ _ => Real.sqrt_pos.2 (gramPrefixDet_pos hb _))

private theorem dual_gramSchmidt_lt_of_blockUpdate {k i n : ℕ} {θ δ : ℝ} {b c : Fin n → E}
    (hb : LinearIndependent ℝ b) (hk : 0 < k) (hθ : 1 < θ) (_hδ : 0 < δ)
    (hi : (i + 1) * k + 1 ≤ n) (hcli : LinearIndependent ℝ c)
    (hspan : Submodule.span ℤ (Set.range (projBlock c (i * k + 1) k
        (by rw [Nat.add_one_mul] at hi; omega))) =
      Submodule.span ℤ (Set.range (projBlock b (i * k + 1) k
        (by rw [Nat.add_one_mul] at hi; omega))))
    (hdual_c : IsDualSVPReduced δ (projBlock c (i * k + 1) k
      (by rw [Nat.add_one_mul] at hi; omega)))
    (hnot_b : ¬ IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
      (by rw [Nat.add_one_mul] at hi; omega))) :
    θ * ‖gramSchmidt ℝ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ <
      ‖gramSchmidt ℝ c ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ := by
  have hli_b := linearIndependent_projBlock hb (a := i * k + 1) (l := k)
    (by rw [Nat.add_one_mul] at hi; omega)
  have hli_c := linearIndependent_projBlock hcli (a := i * k + 1) (l := k)
    (by rw [Nat.add_one_mul] at hi; omega)
  have hlam_eq : ZLattice.minimum (Submodule.span ℤ (Set.range (revDualFamily hli_c))) =
      ZLattice.minimum (Submodule.span ℤ (Set.range (revDualFamily hli_b))) := by
    rw [span_revDualFamily_eq_of_span_eq hli_c hli_b hspan]
  obtain ⟨_, _, h_c⟩ := hdual_c
  have h_b : (θ * δ) * ZLattice.minimum (Submodule.span ℤ (Set.range (revDualFamily hli_b))) <
      ‖revDualFamily hli_b ⟨0, hk⟩‖ := by
    by_contra! hle
    exact hnot_b ⟨hli_b, hk, hle⟩
  have hc_lt : θ * ‖revDualFamily hli_c ⟨0, hk⟩‖ < ‖revDualFamily hli_b ⟨0, hk⟩‖ :=
    calc θ * ‖revDualFamily hli_c ⟨0, hk⟩‖
        ≤ θ * (δ * ZLattice.minimum (Submodule.span ℤ (Set.range (revDualFamily hli_c)))) :=
          mul_le_mul_of_nonneg_left h_c (by linarith)
      _ = (θ * δ) * ZLattice.minimum (Submodule.span ℤ (Set.range (revDualFamily hli_b))) := by
          rw [hlam_eq, mul_assoc]
      _ < ‖revDualFamily hli_b ⟨0, hk⟩‖ := h_b
  have hnb : ‖revDualFamily hli_b ⟨0, hk⟩‖ =
      ‖gramSchmidt ℝ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖⁻¹ := by
    rw [norm_revDualFamily_zero hk hli_b, gramSchmidt_projBlock]
    exact congrArg (fun idx : Fin n => ‖gramSchmidt ℝ b idx‖⁻¹)
      (Fin.ext (by simp [Nat.add_one_mul]; omega))
  have hnc : ‖revDualFamily hli_c ⟨0, hk⟩‖ =
      ‖gramSchmidt ℝ c ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖⁻¹ := by
    rw [norm_revDualFamily_zero hk hli_c, gramSchmidt_projBlock]
    exact congrArg (fun idx : Fin n => ‖gramSchmidt ℝ c idx‖⁻¹)
      (Fin.ext (by simp [Nat.add_one_mul]; omega))
  rw [hnb, hnc] at hc_lt
  have hgs_b : 0 < ‖gramSchmidt ℝ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ hb)
  have hgs_c : 0 < ‖gramSchmidt ℝ c ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ hcli)
  have hmul1 : θ < ‖gramSchmidt ℝ c ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ *
      ‖gramSchmidt ℝ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖⁻¹ := by
    have := mul_lt_mul_of_pos_left hc_lt hgs_c
    rwa [mul_left_comm, mul_inv_cancel₀ hgs_c.ne', mul_one] at this
  have hmul2 := mul_lt_mul_of_pos_right hmul1 hgs_b
  rwa [mul_assoc, inv_mul_cancel₀ hgs_b.ne', mul_one] at hmul2

/-- A dual block update that replaces a `(θ * δ)`-DSVP-violating dual block with a `δ`-DSVP-reduced
dual block is an `IsDualSwapStep k θ`. -/
theorem dualSwapStep_of_blockUpdate {k i n : ℕ} {θ δ : ℝ} {b c : Fin n → E}
    (hb : LinearIndependent ℝ b) (hk : 0 < k) (hθ : 1 < θ) (hδ : 0 < δ)
    (hi : (i + 1) * k + 1 ≤ n) (hc : IsBlockUpdate (i * k + 1) k b c)
    (hspan : Submodule.span ℤ (Set.range (projBlock c (i * k + 1) k
        (by rw [Nat.add_one_mul] at hi; omega))) =
      Submodule.span ℤ (Set.range (projBlock b (i * k + 1) k
        (by rw [Nat.add_one_mul] at hi; omega))))
    (hdual_c : IsDualSVPReduced δ (projBlock c (i * k + 1) k
      (by rw [Nat.add_one_mul] at hi; omega)))
    (hnot_b : ¬ IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
      (by rw [Nat.add_one_mul] at hi; omega))) :
    IsDualSwapStep k θ b c := by
  refine ⟨i, hi, hc, ?_⟩
  have hgs_lt := dual_gramSchmidt_lt_of_blockUpdate hb hk hθ hδ hi hc.li hspan hdual_c hnot_b
  have hgs_b : 0 < ‖gramSchmidt ℝ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ hb)
  have hgs_c : 0 < ‖gramSchmidt ℝ c ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ :=
    norm_pos_iff.2 (gramSchmidt_ne_zero _ hc.li)
  have hd_eq : gramPrefixDet c ((i + 1) * k + 1) = gramPrefixDet b ((i + 1) * k + 1) :=
    hc.gramPrefixDet_eq_of_ge hb (by rw [Nat.add_one_mul]; omega) hi
  have hsq_eq :
      Real.sqrt (gramPrefixDet c ((i + 1) * k)) *
          ‖gramSchmidt ℝ c ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ =
        Real.sqrt (gramPrefixDet b ((i + 1) * k)) *
          ‖gramSchmidt ℝ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ := by
    have hsqrt := congrArg Real.sqrt hd_eq
    rwa [gramPrefixDet_succ c ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩,
      gramPrefixDet_succ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩,
      Real.sqrt_mul (gramPrefixDet_pos hc.li _).le, Real.sqrt_sq hgs_c.le,
      Real.sqrt_mul (gramPrefixDet_pos hb _).le, Real.sqrt_sq hgs_b.le] at hsqrt
  have hθ0 : 0 < θ := by linarith
  calc Real.sqrt (gramPrefixDet c ((i + 1) * k))
      = Real.sqrt (gramPrefixDet b ((i + 1) * k)) *
          ‖gramSchmidt ℝ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ /
            ‖gramSchmidt ℝ c ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ :=
          eq_div_of_mul_eq hgs_c.ne' hsq_eq
    _ < Real.sqrt (gramPrefixDet b ((i + 1) * k)) *
          ‖gramSchmidt ℝ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖ /
            (θ * ‖gramSchmidt ℝ b ⟨(i + 1) * k, by rw [Nat.add_one_mul] at hi; omega⟩‖) := by
          refine div_lt_div_of_pos_left ?_ (mul_pos hθ0 hgs_b) hgs_lt
          exact mul_pos (Real.sqrt_pos.2 (gramPrefixDet_pos hb _)) hgs_b
    _ = θ⁻¹ * Real.sqrt (gramPrefixDet b ((i + 1) * k)) := by
          field_simp [hθ0.ne', hgs_b.ne']

/-- A single step of a slide-reduction run: either a strict dual swap step `IsDualSwapStep k θ`
or a span- and linear-independence-preserving step that does not increase `slideDetPotential k`. -/
@[expose] def IsSlideStep (k : ℕ) (θ : ℝ) {n : ℕ} (b c : Fin n → E) : Prop :=
  IsDualSwapStep k θ b c ∨
    (LinearIndependent ℝ c ∧ Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      slideDetPotential k c ≤ slideDetPotential k b)

open Classical in
/-- The number of dual swap steps among the first `T` steps of a slide-reduction run `b`. -/
noncomputable def slideSwapCount (k : ℕ) (θ : ℝ) {n : ℕ} (b : ℕ → Fin n → E) (T : ℕ) : ℕ :=
  ((Finset.range T).filter fun t => IsDualSwapStep k θ (b t) (b (t + 1))).card

theorem slideSwapCount_succ (k : ℕ) (θ : ℝ) {n : ℕ} (b : ℕ → Fin n → E) (T : ℕ)
    [Decidable (IsDualSwapStep k θ (b T) (b (T + 1)))] :
    slideSwapCount k θ b (T + 1) =
      slideSwapCount k θ b T + if IsDualSwapStep k θ (b T) (b (T + 1)) then 1 else 0 := by
  classical
  simp only [slideSwapCount, Finset.card_filter, Finset.sum_range_succ]
  split_ifs <;> rfl

private theorem slide_run_invariant {k n : ℕ} (hk : 0 < k) {θ : ℝ} (hθ : 1 < θ)
    {b : ℕ → Fin n → E} (hli : LinearIndependent ℝ (b 0))
    (T : ℕ) (hstep : ∀ t < T, IsSlideStep k θ (b t) (b (t + 1))) :
    LinearIndependent ℝ (b T) ∧
      Submodule.span ℤ (Set.range (b T)) = Submodule.span ℤ (Set.range (b 0)) ∧
      slideDetPotential k (b T) * θ ^ slideSwapCount k θ b T ≤ slideDetPotential k (b 0) := by
  classical
  induction T with
  | zero => exact ⟨hli, rfl, by simp [slideSwapCount]⟩
  | succ T ih =>
    obtain ⟨hliT, hspT, hpotT⟩ := ih fun t ht => hstep t (Nat.lt_succ_of_lt ht)
    rw [slideSwapCount_succ]
    have hθ0 : 0 < θ := by linarith
    by_cases hs : IsDualSwapStep k θ (b T) (b (T + 1))
    · simp only [hs, ↓reduceIte, pow_succ]
      have hp := hs.slideDetPotential_lt hliT hk
      obtain ⟨_, _, hupd, _⟩ := hs
      refine ⟨hupd.li, hupd.span_eq.trans hspT, ?_⟩
      have hlt : slideDetPotential k (b (T + 1)) * θ ≤ slideDetPotential k (b T) := by
        rw [inv_mul_eq_div, lt_div_iff₀ hθ0] at hp
        exact hp.le
      calc slideDetPotential k (b (T + 1)) * (θ ^ slideSwapCount k θ b T * θ)
          = slideDetPotential k (b (T + 1)) * θ * θ ^ slideSwapCount k θ b T := by ring
        _ ≤ slideDetPotential k (b T) * θ ^ slideSwapCount k θ b T :=
            mul_le_mul_of_nonneg_right hlt (pow_nonneg hθ0.le _)
        _ ≤ slideDetPotential k (b 0) := hpotT
    · obtain ⟨hlic, hspc, hle⟩ := (hstep T (Nat.lt_succ_self T)).resolve_left hs
      simp only [hs, ↓reduceIte, add_zero]
      refine ⟨hlic, hspc.trans hspT, ?_⟩
      calc slideDetPotential k (b (T + 1)) * θ ^ slideSwapCount k θ b T
          ≤ slideDetPotential k (b T) * θ ^ slideSwapCount k θ b T :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg hθ0.le _)
        _ ≤ slideDetPotential k (b 0) := hpotT

/-- Polynomial exponential-form bound on dual swap steps: along any run of `T` slide-reduction steps
from an integral-Gram linearly independent `b 0` with `‖b 0 j‖² ≤ B`,
`θ ^ (2 * slideSwapCount k θ b T) ≤ B ^ (k * ((n / k) * (n / k + 1) / 2))`. -/
theorem theta_pow_slideSwapCount_le {k n : ℕ} (hk : 0 < k) {θ B : ℝ} (hθ : 1 < θ)
    {b : ℕ → Fin n → E} (hli : LinearIndependent ℝ (b 0)) (hint : HasIntegralGram (b 0))
    (hB : ∀ j : Fin n, ‖b 0 j‖ ^ 2 ≤ B) (T : ℕ)
    (hstep : ∀ t < T, IsSlideStep k θ (b t) (b (t + 1))) :
    θ ^ (2 * slideSwapCount k θ b T) ≤ B ^ (k * ((n / k) * (n / k + 1) / 2)) := by
  obtain ⟨hliT, hspT, hpotT⟩ := slide_run_invariant hk hθ hli T hstep
  have hintT : HasIntegralGram (b T) :=
    hint.of_span_le fun j => hspT ▸ Submodule.subset_span ⟨j, rfl⟩
  have hθ0 : 0 ≤ θ := by linarith
  have hpow : θ ^ slideSwapCount k θ b T ≤ slideDetPotential k (b 0) :=
    (le_mul_of_one_le_left (pow_nonneg hθ0 _) (one_le_slideDetPotential k hliT hintT)).trans hpotT
  have hsq := pow_le_pow_left₀ (pow_nonneg hθ0 _) hpow 2
  rw [← pow_mul, mul_comm _ 2] at hsq
  exact hsq.trans (slideDetPotential_sq_le k hB)

/-- Polynomial bound on the number of dual swap steps (`[AggarwalLiNguyenStephensDavidowitz2019]`,
§2.3, p. 8): at most `(k · (⌊n/k⌋(⌊n/k⌋ + 1)/2)) * log B / (2 * log θ)` dual swap steps occur
along any slide-reduction run from an integral-Gram basis `b 0` with `‖b 0 j‖² ≤ B`. -/
theorem slideSwapCount_le {k n : ℕ} (hk : 0 < k) {θ B : ℝ} (hθ : 1 < θ)
    {b : ℕ → Fin n → E} (hli : LinearIndependent ℝ (b 0)) (hint : HasIntegralGram (b 0))
    (hB : ∀ j : Fin n, ‖b 0 j‖ ^ 2 ≤ B) (T : ℕ)
    (hstep : ∀ t < T, IsSlideStep k θ (b t) (b (t + 1))) :
    (slideSwapCount k θ b T : ℝ) ≤
      ((k * ((n / k) * (n / k + 1) / 2) : ℕ) : ℝ) * Real.log B / (2 * Real.log θ) := by
  have hlog := Real.log_le_log (pow_pos (by linarith : 0 < θ) _)
    (theta_pow_slideSwapCount_le hk hθ hli hint hB T hstep)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow] at hlog
  rw [show (2 : ℝ) * (slideSwapCount k θ b T : ℝ) * Real.log θ =
    (slideSwapCount k θ b T : ℝ) * (2 * Real.log θ) by ring] at hlog
  exact (le_div_iff₀ (mul_pos zero_lt_two (Real.log_pos hθ))).2 hlog

end SlideReductionPotential

end Cslib.Algorithms.LatticeReduction
